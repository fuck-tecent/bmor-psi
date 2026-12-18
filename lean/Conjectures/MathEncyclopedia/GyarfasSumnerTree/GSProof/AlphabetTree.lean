import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Ordered
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Short

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph
namespace AlphabetTree

variable {d h k : ℕ}

 

theorem breadth (d h : ℕ) :
    ∃ t : Addr d h → ℕ, Function.Injective t ∧
      ∀ x y, x.val.length < y.val.length → t y < t x := by
  classical
  let := Fintype.ofFinite (Addr d h)
  let N := Fintype.card (Addr d h)
  let idx := Fintype.equivFin (Addr d h)
  let t := fun x : Addr d h => (h - x.val.length) * N + (idx x).val
  have ord (x y : Addr d h) (dep : x.val.length < y.val.length) : t y < t x := by
    have inx := x.property
    have iny := y.property
    have high := Nat.mul_le_mul_right N (show h-y.val.length+1 ≤ h-x.val.length by omega)
    have low : (idx y).val < N := (idx y).isLt
    rw [Nat.succ_mul] at high
    unfold t
    omega
  refine ⟨t,?_,ord⟩
  intro x y eq
  rcases lt_trichotomy x.val.length y.val.length with lt|len|gt
  · exact ((ord x y lt).ne eq.symm).elim
  · unfold t at eq
    rw [len] at eq
    exact idx.injective (Fin.ext (Nat.add_left_cancel eq))
  · exact ((ord y x gt).ne eq).elim

 

structure Lab (d h : ℕ) where
  t : Addr d h → ℕ
  inj : Function.Injective t
  ord : ∀ x y, x.val.length < y.val.length → t y < t x
  P : Addr d h → List ℕ
  nil : ∀ x, x.val = [] → P x = []
  cons : ∀ x y, (∃ i, x.val = i :: y.val) → P x = t x :: P y

theorem existsLab (d h : ℕ) : Nonempty (Lab d h) := by
  obtain ⟨t,inj,ord⟩ := breadth d h
  let path : (L : List (Fin d)) → L.length ≤ h → List ℕ :=
    List.rec (motive := fun L : List (Fin d) => L.length ≤ h → List ℕ)
      (fun _ => []) (fun i _ p hL => t ⟨i::_,hL⟩ :: p (by simp at hL;omega))
  refine ⟨t,inj,ord,fun x => path x.val x.property,?_,?_⟩
  · rintro ⟨L,hL⟩ h
    change L = [] at h
    subst L
    rfl
  · rintro ⟨L,hL⟩ ⟨K,hK⟩ ⟨i,hi⟩
    change L = i::K at hi
    subst L
    rfl

 

theorem cut (P Q : List ℕ)
    (coh : ∀ i L U M V, P = L ++ i::U → Q = M ++ i::V → U = V) :
    ∃ U V S, P = U ++ S ∧ Q = V ++ S ∧ U.Disjoint V := by
  induction P with
  | nil => exact ⟨[],Q,[],rfl,by simp,by simp⟩
  | cons i P ih =>
    by_cases mem : i ∈ Q
    · obtain ⟨V,S,eq⟩ := List.append_of_mem mem
      have ps := coh i [] P V S rfl eq
      exact ⟨[],V,i::S,by simp [ps],eq,by simp⟩
    obtain ⟨U,V,S,pu,qv,dis⟩ := ih (fun j L A M B h1 h2 =>
      coh j (i::L) A M B (by simp [h1]) h2)
    exact ⟨i::U,V,S,by simp [pu],qv,List.disjoint_cons_left.mpr
      ⟨fun hi => mem (qv.symm ▸ List.mem_append_left S hi),dis⟩⟩

 
theorem undo (a : O18Alphabet k h) (P Q S : List ℕ)
    (ip : O18Inc (P ++ S)) (iq : O18Inc (Q ++ S)) :
    a.G.Adj (a.v (Q ++ S)) (a.v (P ++ S)) ↔ a.G.Adj (a.v Q) (a.v P) := by
  induction S using List.reverseRecOn with
  | nil => simp
  | append_singleton S e ih =>
    rw [← List.append_assoc] at ip iq
    rw [← List.append_assoc,← List.append_assoc,← a.append _ _ iq,← a.append _ _ ip,
      ← a.shiftAdj _ _ _ iq ip]
    exact ih (List.pairwise_append.mp ip).1 (List.pairwise_append.mp iq).1

namespace Lab
variable (L : Lab d h)

theorem length (x : Addr d h) : (L.P x).length = x.val.length := by
  rcases x with ⟨u,hu⟩
  induction u with
  | nil => rw [L.nil _ rfl]; rfl
  | cons i u ih =>
    let y : Addr d h := ⟨u, by simp at hu;omega⟩
    rw [L.cons _ y ⟨i,rfl⟩,List.length_cons,ih y.property]
    rfl

theorem head (x : Addr d h) : L.P x = [] ∨ ∃ y : Addr d h,
    (∃ i, x.val = i :: y.val) ∧ L.P x = L.t x :: L.P y := by
  rcases x with ⟨_|⟨i,u⟩,hu⟩
  · exact Or.inl (L.nil _ rfl)
  let y : Addr d h := ⟨u, by simp at hu;omega⟩
  exact Or.inr ⟨y,⟨i,rfl⟩,L.cons _ y ⟨i,rfl⟩⟩

theorem prop (x : Addr d h) :
    O18Inc (L.P x) ∧ ∀ i ∈ L.P x, L.t x ≤ i := by
  rcases x with ⟨u,hu⟩
  induction u with
  | nil => rw [L.nil _ rfl]; simp [O18Inc]
  | cons i u ih =>
    let x : Addr d h := ⟨i::u,hu⟩
    let y : Addr d h := ⟨u, by simp at hu;omega⟩
    have lt := L.ord y x (Nat.lt_succ_self _)
    have lower (j) (hj : j ∈ L.P y) : L.t x < j := lt.trans_le ((ih y.property).2 j hj)
    rw [L.cons _ y ⟨i,rfl⟩]
    refine ⟨List.pairwise_cons.mpr ⟨lower,(ih y.property).1⟩,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact le_rfl
    · exact (lower j mem).le

theorem hit (x : Addr d h) (i : ℕ) (U V : List ℕ) (he : L.P x = U ++ i :: V) :
    ∃ y : Addr d h, L.t y = i ∧ L.P y = i :: V := by
  induction U generalizing x with
  | nil =>
    rcases L.head x with nil|⟨y,_,hy⟩
    · simp [nil] at he
    exact ⟨x,(List.cons.inj (hy.symm.trans he)).1,he⟩
  | cons j U ih =>
    rcases L.head x with nil|⟨y,_,hy⟩
    · simp [nil] at he
    exact ih y (List.cons.inj (hy.symm.trans he)).2

theorem strip (x y : Addr d h) :
    ∃ U V S, L.P x = U ++ S ∧ L.P y = V ++ S ∧ U.Disjoint V := by
  apply cut
  intro i A U B V px py
  obtain ⟨u,hu,eu⟩ := L.hit _ _ _ _ px
  obtain ⟨v,hv,ev⟩ := L.hit _ _ _ _ py
  obtain rfl := L.inj (hu.trans hv.symm)
  exact (List.cons.inj (eu.symm.trans ev)).2

theorem limit : ∃ N : ℕ, ∀ x, ∀ i ∈ L.P x, i < N := by
  classical
  let := Fintype.ofFinite (Addr d h)
  refine ⟨Finset.univ.sup L.t + 1,?_⟩
  intro x i hi
  obtain ⟨U,V,eq⟩ := List.append_of_mem hi
  obtain ⟨y,rfl,_⟩ := L.hit _ _ _ _ eq
  exact Nat.lt_succ_of_le (Finset.le_sup (f := L.t) (Finset.mem_univ y))

theorem distinct (a : O18Alphabet k h) :
    Function.Injective (fun x => a.v (L.P x)) := by
  intro x y eq
  change a.v (L.P x) = a.v (L.P y) at eq
  have ip := (L.prop x).1
  have iq := (L.prop y).1
  have border (i : ℕ) (P : List ℕ) (inc : O18Inc (i::P)) :
      a.v [] ≠ a.v (i::P) := by
    intro eq
    obtain ⟨e,he,hp,hq⟩ := o18Extension [] (i::P) (List.Pairwise.nil) inc (i+1)
    have same : a.v [e] = a.v (i::(P ++ [e])) := by
      change a.v ([] ++ [e]) = a.v ((i::P) ++ [e])
      rw [← a.append _ _ hp,← a.append _ _ hq,eq]
    have ie := a.distinct e i [] _ hp hq same
    omega
  rcases L.head x with ex|⟨u,_,ex⟩ <;> rcases L.head y with ey|⟨v,_,ey⟩ <;>
    rw [ex,ey] at eq
  · have nx := L.length x
    have ny := L.length y
    rw [ex] at nx
    rw [ey] at ny
    exact Subtype.ext ((List.length_eq_zero_iff.mp nx.symm).trans
      (List.length_eq_zero_iff.mp ny.symm).symm)
  · rw [ey] at iq
    exact (border _ _ iq eq).elim
  · rw [ex] at ip
    exact (border _ _ ip eq.symm).elim
  · rw [ex] at ip
    rw [ey] at iq
    exact L.inj (a.distinct _ _ _ _ ip iq eq)

theorem sorted {x y : Addr d h} (xy : L.t x < L.t y) :
    ∃ U, L.P x = L.t x :: U ∧ O18Inc (L.t x :: L.P y) := by
  have len : y.val.length ≤ x.val.length := le_of_not_gt fun lt => xy.asymm (L.ord x y lt)
  rcases L.head x with nil|⟨u,_,head⟩
  · have eq := L.length x
    rw [nil,List.length_nil] at eq
    have he : x = y := Subtype.ext ((List.length_eq_zero_iff.mp eq.symm).trans
      (List.length_eq_zero_iff.mp (by omega : y.val.length = 0)).symm)
    exact (xy.ne (congrArg L.t he)).elim
  exact ⟨_,head,List.pairwise_cons.mpr
    ⟨fun i hi => xy.trans_le ((L.prop y).2 i hi),(L.prop y).1⟩⟩

theorem adjacent (a : O18Alphabet k h) {x y : Addr d h} (ch : ∃ i, x.val = i :: y.val) :
    a.G.Adj (a.v (L.P y)) (a.v (L.P x)) := by
  have inc := (L.prop x).1
  rw [L.cons x y ch] at inc ⊢
  rw [← a.cons _ _ inc]
  exact a.arrow _ _ inc

end Lab

 

abbrev Unwanted (a : O18Alphabet k h) : Prop :=
  ∃ i U Q, O18Inc (i::U) ∧ O18Inc (i::Q) ∧ U.Disjoint Q ∧
    (U=[] → ∃ q, Q=[q]) ∧ U.length ≤ h ∧ Q.length ≤ h ∧ a.G.Adj (a.v Q) (a.v (i::U))

namespace Lab
variable (L : Lab d h)

 

theorem parent (a : O18Alphabet k h) (none : ¬ Unwanted a) {x y : Addr d h}
    (xy : L.t x < L.t y) (adj : a.G.Adj (a.v (L.P y)) (a.v (L.P x))) :
    ∃ i, x.val = i :: y.val := by
  by_contra fail
  apply none
  have len : y.val.length ≤ x.val.length := le_of_not_gt fun lt => xy.asymm (L.ord x y lt)
  have strict : ∀ i, L.P x ≠ i :: L.P y := by
    intro i eq
    rcases L.head x with nil|⟨z,ch,head⟩
    · simp [nil] at eq
    have yz : z = y := L.distinct a (congrArg a.v (List.cons.inj (head.symm.trans eq)).2)
    exact fail (yz ▸ ch)
  obtain ⟨P,Q,S,px,py,dis⟩ := L.strip x y
  have lp := L.length x
  have lq := L.length y
  rw [px,List.length_append] at lp
  rw [py,List.length_append] at lq
  have ip := (L.prop x).1
  have iq := (L.prop y).1
  rw [px] at ip adj
  rw [py] at iq adj
  have ed := (undo a P Q S ip iq).mp adj
  cases P with
  | nil =>
    rw [List.length_nil] at lp
    have eq := List.length_eq_zero_iff.mp (by omega : Q.length = 0)
    exact (ed.ne (congrArg a.v eq)).elim
  | cons i U =>
    rw [List.length_cons] at lp
    have ix : i = L.t x := by
      obtain ⟨_,head,_⟩ := L.sorted xy
      exact (List.cons.inj (px.symm.trans head)).1
    have less (j : ℕ) (hj : j ∈ Q) : i < j := by
      rw [ix]
      exact xy.trans_le ((L.prop y).2 j (py.symm ▸ List.mem_append_left S hj))
    have bx := x.property
    have by' := y.property
    refine ⟨i,U,Q,(List.pairwise_append.mp ip).1,List.pairwise_cons.mpr
      ⟨less,(List.pairwise_append.mp iq).1⟩,(List.disjoint_cons_left.mp dis).2,
      ?_,by omega,by omega,ed⟩
    intro en
    rw [en,List.length_nil] at lp
    apply List.length_eq_one_iff.mp
    have pos : Q ≠ [] := by
      intro eq
      apply strict i
      simp [px,py,en,eq]
    have := List.length_pos_of_ne_nil pos
    omega

theorem full (a : O18Alphabet k h) (none : ¬ Unwanted a) :
    ∀ x y, a.G.Adj (a.v (L.P x)) (a.v (L.P y)) ↔ (Full d h).Adj x y := by
  intro x y
  constructor
  · intro adj
    rcases lt_trichotomy (L.t x) (L.t y) with lt|eq|gt
    · exact Or.inl (L.parent a none lt adj.symm)
    · exact (adj.ne (congrArg (fun v => a.v (L.P v)) (L.inj eq))).elim
    · exact Or.inr (L.parent a none gt adj)
  · rintro (ch|ch)
    · exact (L.adjacent a ch).symm
    · exact L.adjacent a ch

end Lab
end AlphabetTree
open AlphabetTree

theorem o18Tree {d h k : ℕ} (a : O18Alphabet k h) (free : ¬ Full d h ⊴ a.G) :
    Unwanted a := by
  by_contra none
  obtain ⟨L⟩ := existsLab d h
  apply free
  exact ⟨⟨⟨fun x => a.v (L.P x),L.distinct a⟩,L.full a none _ _⟩⟩

namespace AlphabetTree
variable {d h k N : ℕ} {V : Type}

 

theorem Lab.real (L : Lab d h) (a : O18Alphabet k h) (none : ¬ Unwanted a)
    (limit : ∀ x, ∀ i ∈ L.P x, i < N) (v : List ℕ → V) (R : V → V → Prop)
    (eq : ∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < N) → (∀ i ∈ Q, i < N) →
      (v P = v Q ↔ a.v P = a.v Q))
    (adj : ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
      (∀ j ∈ i::U, j < N) → (∀ j ∈ Q, j < N) →
      (R (v Q) (v (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U)))) :
    Function.Injective (fun x => v (L.P x)) ∧
    ∀ x y, L.t x < L.t y → (R (v (L.P y)) (v (L.P x)) ↔ (Full d h).Adj y x) := by
  refine ⟨fun x y he => L.distinct a ((eq _ _ (L.prop x).1 (L.prop y).1
    (limit x) (limit y)).mp he),?_⟩
  intro x y lt
  obtain ⟨U,hx,inc⟩ := L.sorted lt
  rw [← L.full a none,hx]
  exact adj _ _ _ (hx ▸ (L.prop x).1) inc (hx ▸ limit x) (limit y)

end AlphabetTree

 

theorem o18RealTree {W : Type} {T : SimpleGraph W} {d h k : ℕ}
    (embed : T ⊴ Full d h) (a : O18Alphabet k h)
    (realize : ∀ N, ∃ (g : Graph) (v : List ℕ → g.V), (¬ T ⊴ g.G) ∧
      (∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < N) → (∀ i ∈ Q, i < N) →
        (v P = v Q ↔ a.v P = a.v Q)) ∧
      ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
        (∀ j ∈ i::U, j < N) → (∀ j ∈ Q, j < N) →
        (g.G.Adj (v Q) (v (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U)))) :
    Unwanted a := by
  by_contra none
  obtain ⟨L⟩ := existsLab d h
  obtain ⟨N,limit⟩ := L.limit
  obtain ⟨g,v,free,eq,adj⟩ := realize N
  obtain ⟨inj,rel⟩ := L.real a none limit v g.G.Adj eq adj
  apply free
  apply embed.trans
  refine ⟨⟨⟨fun x => v (L.P x),inj⟩,?_⟩⟩
  intro x y
  change g.G.Adj (v (L.P x)) (v (L.P y)) ↔ _
  rcases lt_trichotomy (L.t x) (L.t y) with lt|same|gt
  · rw [adj_comm,rel x y lt,adj_comm]
  · obtain rfl := L.inj same
    simp
  · exact rel y x gt

 


theorem a18Tree {W : Type} {T : SimpleGraph W} {d h k : ℕ}
    (embed : T ⊴ Full d h) (a : O18Alphabet (k+1) h)
    (realize : ∀ N, ∃ (f : Frame T k) (e : Bool) (g : List ℕ → f.g.V),
      (∀ P Q, O18Inc P → O18Inc Q → (∀ i ∈ P, i < N) → (∀ i ∈ Q, i < N) →
        (g P = g Q ↔ a.v P = a.v Q)) ∧
      ∀ i U Q, O18Inc (i::U) → O18Inc (i::Q) →
        (∀ j ∈ i::U, j < N) → (∀ j ∈ Q, j < N) →
        (f.dir e (g Q) (g (i::U)) ↔ a.G.Adj (a.v Q) (a.v (i::U)))) :
    Unwanted a := by
  by_contra none
  let b := d+k+3
  obtain ⟨m,thin⟩ := Thinning.pairs (Prop × Prop × Prop × Prop × Prop) b h
  obtain ⟨L⟩ := existsLab m h
  obtain ⟨N,limit⟩ := L.limit
  obtain ⟨f,e,g,eq,adj⟩ := realize N
  obtain ⟨inj,rel⟩ := L.real a none limit g (f.dir e) eq adj
  let p := fun x => g (L.P x)
  have priv (x y : Addr m h) (dep : x.val.length+1 = y.val.length) :
      f.dir e (p x) (p y) ↔ ∃ i, y.val = i :: x.val := by
    change f.dir e (g (L.P x)) (g (L.P y)) ↔ _
    rw [rel y x (L.ord x y (by omega))]
    refine ⟨fun xy => xy.resolve_left ?_,Or.inr⟩
    rintro ⟨i,hi⟩
    rw [hi,List.length_cons] at dep
    omega
  obtain ⟨q,depth,_,reg⟩ := thin m le_rfl (fun x y => tag f (p x) (p y))
  let t := p ∘ q
  have edge : ∀ x y, x.val.length+1 = y.val.length →
      (f.dir e (t x) (t y) ↔ ∃ i, y.val = i :: x.val) :=
    HeightProof.inherited q depth p priv
  have step (x y : Addr b h) (ch : ∃ i, y.val = i :: x.val) : f.dir e (t x) (t y) := by
    obtain ⟨i,hi⟩ := ch
    exact (edge _ _ (by rw [hi,List.length_cons])).mpr ⟨i,hi⟩
  have ti : Function.Injective t := inj.comp q.injective
  obtain ⟨_,classification⟩ := classify f e t (by unfold b;omega) (by unfold b;omega)
    step (fun _ _ _ he => ti he) reg
  have forward (x y : Addr b h) (ch : ∃ i, y.val = i :: x.val) : f.g.G.Adj (t x) (t y) :=
    f.arrowSub ((f.adj_iff_dir e _ _).mpr (Or.inl (step x y ch)))
  apply f.free
  apply embed.trans
  apply (HeightProof.extend (h := h) (show d ≤ b by unfold b;omega)).trans
  refine ⟨⟨⟨t,ti⟩,?_⟩⟩
  intro x y
  constructor
  · intro xy
    rcases classification x y xy with ⟨dep,u⟩|⟨dep,u⟩
    · exact Or.inr ((edge _ _ dep).mp u)
    · exact Or.inl ((edge _ _ dep).mp u)
  · rintro (ch|ch)
    · exact (forward _ _ ch).symm
    · exact forward _ _ ch

end GS

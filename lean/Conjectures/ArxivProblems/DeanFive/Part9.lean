import Conjectures.ArxivProblems.DeanFive.Part8

/-
Copyright 2026 AkiRA-COM-FP and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Original proof https://github.com/lefttosolve2/open-math-agents/blob/fe4bee13eff805303eeb4f012289d67b732cf65b/proofs/Arxiv.2605.02731.dean_conjecture.variants.five.lean
Original contribution https://github.com/lefttosolve2/open-math-agents/pull/4803
Adapted for the frozen Dean k=5 statement and Mathlib 4.36.
The proof was split into modules. The cycle-length definition is included locally.
-/

section M9
namespace DeanK5
open SimpleGraph
variable {V : Type}
inductive Ck0
  | t1
  | t2
  | t3
  deriving DecidableEq
def Ck0.rank : Ck0→ ℕ
  | .t1=>1
  | .t2=>2
  | .t3=>3
theorem Ck0.rank_injective : Function.Injective Ck0.rank:=by
  intro a b h
  cases a <;> cases b <;> first|rfl|exact absurd h (by decide)
def CliqueIn (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a∈A,∀ b∈A,a≠b→ G.Adj a b
def IndepIn (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a∈A,∀ b∈A,¬ G.Adj a b
def Cs0 (G : SimpleGraph V) (x : V) : Ck0→ Finset V→ Finset V→ Prop
  | .t1,S,T=>S=∅∧2≤ T.card∧(∀ t∈T,G.Adj x t)∧CliqueIn G T
  | .t2,S,T=>S.card=2∧2≤ T.card∧(∀ s∈S,G.Adj x s)∧IndepIn G S ∧
      CliqueIn G T∧∀ s∈S,∀ t∈T,G.Adj s t
  | .t3,S,T=>S.card+1≤ T.card∧2≤ T.card∧(∀ t∈T,G.Adj x t)∧IndepIn G S ∧
      IndepIn G T∧∀ s∈S,∀ t∈T,G.Adj s t
structure Cc0 (G : SimpleGraph V) (x y : V) where
  kind : Ck0
  S : Finset V
  T : Finset V
  x_ne_y : x≠y
  x_notMem_S : x∉S
  x_notMem_T : x∉T
  y_notMem_S : y∉S
  y_notMem_T : y∉T
  disj : Disjoint S T
  shape : Cs0 G x kind S T
namespace Cc0
variable {G : SimpleGraph V} {x y : V}
def verts [DecidableEq V] (H : Cc0 G x y) : Finset V:=insert x (H.S∪H.T)
def ell (H : Cc0 G x y) : ℕ :=
  match H.kind with
  | .t1=>H.T.card - 1
  | .t2=>H.T.card
  | .t3=>H.S.card
theorem shape1 (H : Cc0 G x y) (hk : H.kind=.t1) :
    H.S=∅∧2≤ H.T.card∧(∀ t∈H.T,G.Adj x t)∧CliqueIn G H.T:=by
  have h:=H.shape
  rw [hk] at h
  exact h
theorem shape2 (H : Cc0 G x y) (hk : H.kind=.t2) :
    H.S.card=2∧2≤ H.T.card∧(∀ s∈H.S,G.Adj x s)∧IndepIn G H.S ∧
      CliqueIn G H.T∧∀ s∈H.S,∀ t∈H.T,G.Adj s t:=by
  have h:=H.shape
  rw [hk] at h
  exact h
theorem shape3 (H : Cc0 G x y) (hk : H.kind=.t3) :
    H.S.card+1≤ H.T.card∧2≤ H.T.card∧(∀ t∈H.T,G.Adj x t)∧IndepIn G H.S ∧
      IndepIn G H.T∧∀ s∈H.S,∀ t∈H.T,G.Adj s t:=by
  have h:=H.shape
  rw [hk] at h
  exact h
theorem ell_t1 (H : Cc0 G x y) (hk : H.kind=.t1) : H.ell=H.T.card - 1:=by
  unfold ell
  rw [hk]
theorem ell_t2 (H : Cc0 G x y) (hk : H.kind=.t2) : H.ell=H.T.card:=by
  unfold ell
  rw [hk]
theorem ell_t3 (H : Cc0 G x y) (hk : H.kind=.t3) : H.ell=H.S.card:=by
  unfold ell
  rw [hk]
theorem ell_le_card [Fintype V] (H : Cc0 G x y) : H.ell≤ Fintype.card V:=by
  have h1:=Finset.card_le_univ H.S
  have h2:=Finset.card_le_univ H.T
  unfold ell
  split <;> omega
theorem two_le_T (H : Cc0 G x y) : 2≤ H.T.card:=by
  cases hk : H.kind
  exacts [(H.shape1 hk).2.1,(H.shape2 hk).2.1,(H.shape3 hk).2.1]
section Verts
variable [DecidableEq V]
theorem x_mem_verts (H : Cc0 G x y) : x∈H.verts:=Finset.mem_insert_self _ _
theorem S_subset_verts (H : Cc0 G x y) : H.S⊆H.verts:=fun _ h =>
  Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
theorem T_subset_verts (H : Cc0 G x y) : H.T⊆H.verts:=fun _ h =>
  Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
theorem y_notMem_verts (H : Cc0 G x y) : y∉H.verts:=by
  simp only [verts,Finset.mem_insert,Finset.mem_union,not_or]
  exact ⟨H.x_ne_y.symm,H.y_notMem_S,H.y_notMem_T⟩
theorem mem_verts {H : Cc0 G x y} {v : V} : v∈H.verts↔v=x∨v∈H.S∨v∈H.T:=by
  simp [verts]
end Verts
end Cc0
section Constructors
variable {G : SimpleGraph V} {x y : V}
theorem CliqueIn.mono {A B : Finset V} (h : CliqueIn G B) (hAB : A⊆B) : CliqueIn G A :=
  fun a ha b hb=>h a (hAB ha) b (hAB hb)
theorem IndepIn.mono {A B : Finset V} (h : IndepIn G B) (hAB : A⊆B) : IndepIn G A :=
  fun a ha b hb=>h a (hAB ha) b (hAB hb)
theorem qq8 {A B : Finset V} (h : ∀ a∈A,∀ b∈B,G.Adj a b) : Disjoint A B :=
  Finset.disjoint_left.mpr fun a ha hb=>G.irrefl (h a ha a hb)
theorem qa0 {A : Finset V} {a b : V} (ha : a∈A) (hb : b∉A) : a≠b :=
  fun h=>hb (h ▸ ha)
def Cc0.mk1 (hxy : x≠y) (T : Finset V) (hT : 2≤ T.card) (hxT : ∀ t∈T,G.Adj x t)
    (hK : CliqueIn G T) (hyT : y∉T) : Cc0 G x y where
  kind:=.t1
  S:=∅
  T:=T
  x_ne_y:=hxy
  x_notMem_S:=Finset.notMem_empty x
  x_notMem_T:=fun h=>G.irrefl (hxT x h)
  y_notMem_S:=Finset.notMem_empty y
  y_notMem_T:=hyT
  disj:=Finset.disjoint_empty_left T
  shape:=⟨rfl,hT,hxT,hK⟩
def Cc0.mk2 (hxy : x≠y) (S T : Finset V) (hS : S.card=2) (hT : 2≤ T.card)
    (hxS : ∀ s∈S,G.Adj x s) (hIS : IndepIn G S) (hKT : CliqueIn G T)
    (hST : ∀ s∈S,∀ t∈T,G.Adj s t) (hxT : x∉T) (hyS : y∉S) (hyT : y∉T) :
    Cc0 G x y where
  kind:=.t2
  S:=S
  T:=T
  x_ne_y:=hxy
  x_notMem_S:=fun h=>G.irrefl (hxS x h)
  x_notMem_T:=hxT
  y_notMem_S:=hyS
  y_notMem_T:=hyT
  disj:=qq8 hST
  shape:=⟨hS,hT,hxS,hIS,hKT,hST⟩
def Cc0.mk3 (hxy : x≠y) (S T : Finset V) (hc : S.card+1≤ T.card) (hT : 2≤ T.card)
    (hxT : ∀ t∈T,G.Adj x t) (hIS : IndepIn G S) (hIT : IndepIn G T)
    (hST : ∀ s∈S,∀ t∈T,G.Adj s t) (hxS : x∉S) (hyS : y∉S) (hyT : y∉T) :
    Cc0 G x y where
  kind:=.t3
  S:=S
  T:=T
  x_ne_y:=hxy
  x_notMem_S:=hxS
  x_notMem_T:=fun h=>G.irrefl (hxT x h)
  y_notMem_S:=hyS
  y_notMem_T:=hyT
  disj:=qq8 hST
  shape:=⟨hc,hT,hxT,hIS,hIT,hST⟩
@[simp] theorem Cc0.mk1_kind {hxy : x≠y} {T : Finset V} {hT hxT hK hyT} :
    (Cc0.mk1 (G:=G) hxy T hT hxT hK hyT).kind=.t1:=rfl
@[simp] theorem Cc0.mk2_kind {hxy : x≠y} {S T : Finset V} {hS hT hxS hIS hKT hST hxT hyS hyT} :
    (Cc0.mk2 (G:=G) hxy S T hS hT hxS hIS hKT hST hxT hyS hyT).kind=.t2:=rfl
@[simp] theorem Cc0.mk3_kind {hxy : x≠y} {S T : Finset V} {hc hT hxT hIS hIT hST hxS hyS hyT} :
    (Cc0.mk3 (G:=G) hxy S T hc hT hxT hIS hIT hST hxS hyS hyT).kind=.t3:=rfl
theorem Cc0.mk1_ell {hxy : x≠y} {T : Finset V} {hT hxT hK hyT} :
    (Cc0.mk1 (G:=G) hxy T hT hxT hK hyT).ell=T.card - 1:=rfl
theorem Cc0.mk2_ell {hxy : x≠y} {S T : Finset V} {hS hT hxS hIS hKT hST hxT hyS hyT} :
    (Cc0.mk2 (G:=G) hxy S T hS hT hxS hIS hKT hST hxT hyS hyT).ell=T.card:=rfl
theorem Cc0.mk3_ell {hxy : x≠y} {S T : Finset V} {hc hT hxT hIS hIT hST hxS hyS hyT} :
    (Cc0.mk3 (G:=G) hxy S T hc hT hxT hIS hIT hST hxS hyS hyT).ell=S.card:=rfl
theorem Cc0.mk3_T {hxy : x≠y} {S T : Finset V} {hc hT hxT hIS hIT hST hxS hyS hyT} :
    (Cc0.mk3 (G:=G) hxy S T hc hT hxT hIS hIT hST hxS hyS hyT).T=T:=rfl
def Cc0.sub3 (H : Cc0 G x y) (hk : H.kind=.t3) (S' T' : Finset V) (hS : S'⊆H.S)
    (hT : T'⊆H.T) (hc : S'.card+1≤ T'.card) (h2 : 2≤ T'.card) : Cc0 G x y :=
  have h:=H.shape3 hk
  Cc0.mk3 H.x_ne_y S' T' hc h2 (fun t ht=>h.2.2.1 t (hT ht)) (h.2.2.2.1.mono hS)
    (h.2.2.2.2.1.mono hT) (fun s hs t ht=>h.2.2.2.2.2 s (hS hs) t (hT ht))
    (fun h'=>H.x_notMem_S (hS h')) (fun h'=>H.y_notMem_S (hS h'))
    (fun h'=>H.y_notMem_T (hT h'))
variable [DecidableEq V]
theorem qa9' {P : V→ Prop} {a : V} {A : Finset V} (ha : P a) (hA : ∀ c∈A,P c) :
    ∀ c∈insert a A,P c:=fun c hc=>by
  rcases Finset.mem_insert.mp hc with rfl|hc
  exacts [ha,hA c hc]
theorem qb0 {P : V→ Prop} {a b : V} (ha : P a) (hb : P b) :
    ∀ c∈({a,b} : Finset V),P c :=
  qa9' ha fun _ hc=>(Finset.mem_singleton.mp hc) ▸ hb
theorem qa2' {a c : V} {A : Finset V} (h₁ : c≠a) (h₂ : c∉A) : c∉insert a A:=by
  simp [h₁,h₂]
theorem qf5 {a b c : V} (ha : c≠a) (hb : c≠b) : c∉({a,b} : Finset V):=by
  simp [ha,hb]
theorem qo7 {a b : V} (h : G.Adj a b) : CliqueIn G {a,b} :=
  qb0 (qb0 (fun h'=>absurd rfl h') fun _=>h)
    (qb0 (fun _=>h.symm) fun h'=>absurd rfl h')
theorem qai9 {a b : V} (h : ¬ G.Adj a b) : IndepIn G {a,b} :=
  qb0 (qb0 (G.irrefl) h) (qb0 (fun h'=>h h'.symm) G.irrefl)
theorem IndepIn.insert {A : Finset V} {a : V} (hA : IndepIn G A) (ha : ∀ c∈A,¬ G.Adj a c) :
    IndepIn G (insert a A) :=
  qa9' (qa9' G.irrefl ha)
    fun c hc=>qa9' (fun h=>ha c hc h.symm) (hA c hc)
end Constructors
section PathsIn
variable {G : SimpleGraph V}
def Pi0 (G : SimpleGraph V) (A : Finset V) (u v : V) (n : ℕ) : Prop :=
  ∃ p : G.Walk u v,p.IsPath∧p.length=n∧∀ c∈p.support,c∈A
theorem Pi0.mono {A B : Finset V} {u v : V} {n : ℕ} (h : Pi0 G A u v n) (hAB : A⊆B) :
    Pi0 G B u v n:=by
  obtain ⟨p,hp,hl,hs⟩:=h
  exact ⟨p,hp,hl,fun c hc=>hAB (hs c hc)⟩
theorem Pi0.len {A : Finset V} {u v : V} {n m : ℕ} (h : Pi0 G A u v n) (e : n=m) :
    Pi0 G A u v m :=
  e ▸ h
theorem Pi0.nil {A : Finset V} {u : V} (hu : u∈A) : Pi0 G A u u 0 :=
  ⟨Walk.nil,Walk.IsPath.nil,rfl,fun c hc=>by
    rw [Walk.support_nil,List.mem_singleton] at hc
    exact hc ▸ hu⟩
variable [DecidableEq V]
theorem Pi0.cons {A : Finset V} {u w v : V} {n : ℕ} (h : G.Adj u w) (hp : Pi0 G A w v n)
    (hu : u∉A) : Pi0 G (insert u A) u v (n+1):=by
  obtain ⟨p,hp,hl,hs⟩:=hp
  refine ⟨Walk.cons h p,(Walk.cons_isPath_iff h p).mpr ⟨hp,fun hm=>hu (hs u hm)⟩,
    by rw [Walk.length_cons,hl],fun c hc=>?_⟩
  rw [Walk.support_cons,List.mem_cons] at hc
  rcases hc with rfl|hc
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (hs c hc)
theorem Pi0.concat {A : Finset V} {u w v : V} {n : ℕ} (hp : Pi0 G A u w n)
    (h : G.Adj w v) (hv : v∉A) : Pi0 G (insert v A) u v (n+1):=by
  obtain ⟨p,hp,hl,hs⟩:=hp
  refine ⟨p.concat h,hp.concat (fun hm=>hv (hs v hm)) h,by rw [Walk.length_concat,hl],
    fun c hc=>?_⟩
  rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hc
  rcases hc with hc|rfl
  · exact Finset.mem_insert_of_mem (hs c hc)
  · exact Finset.mem_insert_self _ _
theorem Pi0.edge {u v : V} (h : G.Adj u v) : Pi0 G {u,v} u v 1 :=
  (Pi0.nil (Finset.mem_singleton_self v)).cons h (by simpa using h.ne)
theorem CliqueIn.insert {K : Finset V} {a : V} (hK : CliqueIn G K) (ha : ∀ t∈K,G.Adj a t) :
    CliqueIn G (insert a K):=by
  intro u hu v hv huv
  rw [Finset.mem_insert] at hu hv
  rcases hu with rfl|hu <;> rcases hv with rfl|hv
  · exact absurd rfl huv
  · exact ha v hv
  · exact (ha u hu).symm
  · exact hK u hu v hv huv
theorem qg9 : ∀ (j : ℕ) (K : Finset V),CliqueIn G K→ ∀ u∈K,∀ v∈K,u≠v →
    1≤ j→ j+1≤ K.card→ Pi0 G K u v j
  | 0,_,_,_,_,_,_,_,h,_=>absurd h (by norm_num)
  | 1,K,hK,u,hu,v,hv,huv,_,_ =>
    (Pi0.edge (hK u hu v hv huv)).mono (by
      intro c hc
      rw [Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl
      exacts [hu,hv])
  | j+2,K,hK,u,hu,v,hv,huv,_,hc=>by
    obtain ⟨w,hw,hwuv⟩:=Finset.exists_mem_notMem_of_card_lt_card (s:={u,v}) (t:=K)
      (lt_of_le_of_lt Finset.card_le_two (by omega))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hwuv
    have hp:=qg9 (j+1) (K.erase u) (hK.mono (Finset.erase_subset u K)) w
      (Finset.mem_erase.mpr ⟨hwuv.1,hw⟩) v (Finset.mem_erase.mpr ⟨huv.symm,hv⟩) hwuv.2
      (by omega) (by rw [Finset.card_erase_of_mem hu];omega)
    refine ((hp.cons (hK u hu w hw (Ne.symm hwuv.1)) (Finset.notMem_erase u K)).mono ?_).len rfl
    rw [Finset.insert_erase hu]
theorem qk4 : ∀ (m : ℕ) (A B : Finset V),(∀ a∈A,∀ b∈B,G.Adj b a) →
    ∀ a∈A,∀ b∈B,m+1≤ A.card→ m+1≤ B.card→ Pi0 G (A∪B) b a (2*m+1)
  | 0,A,B,hAB,a,ha,b,hb,_,_ =>
    (Pi0.edge (hAB a ha b hb)).mono (by
      intro c hc
      rw [Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl
      exacts [Finset.mem_union_right _ hb,Finset.mem_union_left _ ha])
  | m+1,A,B,hAB,a,ha,b,hb,hA,hB=>by
    obtain ⟨a',ha',ha'a⟩:=Finset.exists_mem_ne (by omega : 1 < A.card) a
    obtain ⟨b',hb',hb'b⟩:=Finset.exists_mem_ne (by omega : 1 < B.card) b
    have hp:=qk4 m (A.erase a') (B.erase b) (fun c hc d hd =>
      hAB c (Finset.mem_of_mem_erase hc) d (Finset.mem_of_mem_erase hd)) a
      (Finset.mem_erase.mpr ⟨ha'a.symm,ha⟩) b' (Finset.mem_erase.mpr ⟨hb'b,hb'⟩)
      (by rw [Finset.card_erase_of_mem ha'];omega) (by rw [Finset.card_erase_of_mem hb];omega)
    have h1 : a'∉A.erase a'∪B.erase b:=by
      rw [Finset.mem_union,not_or]
      exact ⟨Finset.notMem_erase a' A,
        fun h=>G.irrefl (hAB a' ha' a' (Finset.mem_of_mem_erase h))⟩
    have h2 : b∉insert a' (A.erase a'∪B.erase b):=by
      rw [Finset.mem_insert,Finset.mem_union,not_or,not_or]
      refine ⟨fun h=>?_,fun h=>G.irrefl (hAB b (Finset.mem_of_mem_erase h) b hb),
        Finset.notMem_erase b B⟩
      subst h
      exact G.irrefl (hAB _ ha' _ hb)
    refine (((hp.cons (hAB a' ha' b' hb').symm h1).cons (hAB a' ha' b hb) h2).mono ?_).len
      (by ring)
    intro c hc
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_erase] at hc
    rcases hc with rfl|rfl|⟨-,hc⟩|⟨-,hc⟩
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ ha'
    · exact Finset.mem_union_left _ hc
    · exact Finset.mem_union_right _ hc
theorem qx5 (m : ℕ) {A B : Finset V} (hAB : ∀ a∈A,∀ b∈B,G.Adj b a)
    {b b' : V} (hb : b∈B) (hb' : b'∈B) (hne : b≠b') (hA : m+1≤ A.card)
    (hB : m+2≤ B.card) : Pi0 G (A∪B) b b' (2*m+2):=by
  obtain ⟨a,ha⟩:=Finset.card_pos.mp (by omega : 0 < A.card)
  have hp:=qk4 m A (B.erase b') (fun c hc d hd =>
    hAB c hc d (Finset.mem_of_mem_erase hd)) a ha b (Finset.mem_erase.mpr ⟨hne,hb⟩) hA
    (by rw [Finset.card_erase_of_mem hb'];omega)
  have h1 : b'∉A∪B.erase b':=by
    rw [Finset.mem_union,not_or]
    exact ⟨fun h=>G.irrefl (hAB b' h b' hb'),Finset.notMem_erase b' B⟩
  refine ((hp.concat (hAB a ha b' hb').symm h1).mono ?_).len rfl
  intro c hc
  simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_erase] at hc
  rcases hc with rfl|hc|⟨-,hc⟩
  · exact Finset.mem_union_right _ hb'
  · exact Finset.mem_union_left _ hc
  · exact Finset.mem_union_right _ hc
end PathsIn
section CorePaths
variable {G : SimpleGraph V} [DecidableEq V] {x y : V}
theorem Cc0.subset_verts {H : Cc0 G x y} {A : Finset V}
    (h : ∀ c∈A,c=x∨c∈H.S∨c∈H.T) : A⊆H.verts :=
  fun c hc=>Cc0.mem_verts.mpr (h c hc)
theorem qx1 (H : Cc0 G x y) (hk : H.kind=.t1) {t : V} (ht : t∈H.T) :
    ∀ j∈Finset.Icc 1 (H.ell+1),Pi0 G H.verts x t j:=by
  intro j hj
  rw [Finset.mem_Icc,H.ell_t1 hk] at hj
  obtain ⟨hS,hT,hxT,hK⟩:=H.shape1 hk
  refine (qg9 j _ (hK.insert hxT) x (Finset.mem_insert_self _ _) t
    (Finset.mem_insert_of_mem ht) (fun h=>H.x_notMem_T (h ▸ ht)) hj.1 ?_).mono ?_
  · rw [Finset.card_insert_of_notMem H.x_notMem_T]
    omega
  · intro c hc
    rw [Cc0.verts,hS,Finset.empty_union]
    exact hc
theorem ql6 (H : Cc0 G x y) (hk : H.kind=.t2) {t : V} (ht : t∈H.T) :
    ∀ j∈Finset.Icc 2 (H.ell+2),Pi0 G H.verts x t j:=by
  intro j hj
  rw [Finset.mem_Icc,H.ell_t2 hk] at hj
  obtain ⟨hS,hT,hxS,-,hKT,hST⟩:=H.shape2 hk
  obtain ⟨s₁,hs₁,s₂,hs₂,hne⟩:=Finset.one_lt_card.mp (by omega : 1 < H.S.card)
  have hs₂T : s₂∉H.T:=Finset.disjoint_left.mp H.disj hs₂
  have hs₁K : s₁∉insert s₂ H.T:=by
    rw [Finset.mem_insert,not_or]
    exact ⟨hne,Finset.disjoint_left.mp H.disj hs₁⟩
  have hxK : x∉insert s₁ (insert s₂ H.T):=by
    simp only [Finset.mem_insert,not_or]
    exact ⟨(hxS s₁ hs₁).ne,(hxS s₂ hs₂).ne,H.x_notMem_T⟩
  have hsub : insert x (insert s₁ (insert s₂ H.T))⊆H.verts:=Cc0.subset_verts fun c hc=>by
    simp only [Finset.mem_insert] at hc
    rcases hc with rfl|rfl|rfl|hc
    exacts [Or.inl rfl,Or.inr (Or.inl hs₁),Or.inr (Or.inl hs₂),Or.inr (Or.inr hc)]
  rcases Nat.lt_or_ge j 3 with hj3|hj3
  · exact ((((Pi0.nil (Finset.mem_insert_of_mem ht)).cons (hST s₁ hs₁ t ht) hs₁K).cons
      (hxS s₁ hs₁) hxK).mono hsub).len (by omega)
  · obtain ⟨t',ht',ht't⟩:=Finset.exists_mem_ne (by omega : 1 < H.T.card) t
    have hp:=qg9 (j - 2) _ (hKT.insert (hST s₂ hs₂)) t' (Finset.mem_insert_of_mem ht')
      t (Finset.mem_insert_of_mem ht) ht't (by omega)
      (by rw [Finset.card_insert_of_notMem hs₂T];omega)
    exact (((hp.cons (hST s₁ hs₁ t' ht') hs₁K).cons (hxS s₁ hs₁) hxK).mono hsub).len (by omega)
theorem qh8 (H : Cc0 G x y) (hk : H.kind=.t2) {s : V} (hs : s∈H.S) :
    ∀ j∈insert 1 (Finset.Icc 3 (H.ell+2)),Pi0 G H.verts x s j:=by
  intro j hj
  obtain ⟨hS,hT,hxS,-,hKT,hST⟩:=H.shape2 hk
  rw [Finset.mem_insert,Finset.mem_Icc,H.ell_t2 hk] at hj
  rcases hj with rfl|hj
  · refine (Pi0.edge (hxS s hs)).mono (Cc0.subset_verts fun c hc=>?_)
    rw [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl
    exacts [Or.inl rfl,Or.inr (Or.inl hs)]
  obtain ⟨s',hs',hs's⟩:=Finset.exists_mem_ne (by omega : 1 < H.S.card) s
  obtain ⟨t',ht'⟩:=Finset.card_pos.mp (by omega : 0 < H.T.card)
  have hsT : s∉H.T:=Finset.disjoint_left.mp H.disj hs
  have hs'K : s'∉insert s H.T:=by
    rw [Finset.mem_insert,not_or]
    exact ⟨hs's,Finset.disjoint_left.mp H.disj hs'⟩
  have hxK : x∉insert s' (insert s H.T):=by
    simp only [Finset.mem_insert,not_or]
    exact ⟨(hxS s' hs').ne,(hxS s hs).ne,H.x_notMem_T⟩
  have hsub : insert x (insert s' (insert s H.T))⊆H.verts:=Cc0.subset_verts fun c hc=>by
    simp only [Finset.mem_insert] at hc
    rcases hc with rfl|rfl|rfl|hc
    exacts [Or.inl rfl,Or.inr (Or.inl hs'),Or.inr (Or.inl hs),Or.inr (Or.inr hc)]
  have hp:=qg9 (j - 2) _ (hKT.insert (hST s hs)) t' (Finset.mem_insert_of_mem ht') s
    (Finset.mem_insert_self _ _) (fun h=>hsT (h ▸ ht')) (by omega)
    (by rw [Finset.card_insert_of_notMem hsT];omega)
  exact (((hp.cons (hST s' hs' t' ht') hs'K).cons (hxS s' hs') hxK).mono hsub).len (by omega)
theorem ql4 (H : Cc0 G x y) (hk : H.kind=.t3) {A : Finset V}
    (hA : A⊆H.T) (hcard : H.ell+1≤ A.card) {t : V} (ht : t∈A) (i : Fin (H.ell+1)) :
    Pi0 G (insert x (H.S∪A)) x t (1+2*i.val):=by
  obtain ⟨-,-,hxT,-,-,hST⟩:=H.shape3 hk
  have hi:=i.isLt
  have hAB : ∀ a∈A,∀ b∈insert x H.S,G.Adj b a:=by
    intro a ha b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact hxT a (hA ha)
    · exact hST b hb a (hA ha)
  have hB : (insert x H.S).card=H.ell+1:=by
    rw [Finset.card_insert_of_notMem H.x_notMem_S,H.ell_t3 hk]
  refine ((qk4 i.val A _ hAB t ht x (Finset.mem_insert_self _ _) (by omega)
    (by omega)).mono ?_).len (by ring)
  intro c hc
  simp only [Finset.mem_union,Finset.mem_insert] at hc ⊢
  tauto
theorem ql5 (H : Cc0 G x y) (hk : H.kind=.t3) {t : V} (ht : t∈H.T) :
    ∀ i : Fin (H.ell+1),Pi0 G H.verts x t (1+2*i.val):=fun i =>
  ql4 H hk subset_rfl (by have:=(H.shape3 hk).1;rw [H.ell_t3 hk];omega) ht i
theorem qaj3 (H : Cc0 G x y) (hk : H.kind=.t3) {t t' : V} (ht : t∈H.T)
    (ht' : t'∈H.T) (hne : t≠t') (hc : H.ell+2≤ H.T.card) :
    ∀ i : Fin (H.ell+1),Pi0 G (H.verts.erase t') x t (1+2*i.val):=by
  intro i
  refine (ql4 H hk (Finset.erase_subset t' H.T)
    (by rw [Finset.card_erase_of_mem ht'];omega) (Finset.mem_erase.mpr ⟨hne,ht⟩) i).mono ?_
  intro c hc
  rw [Finset.mem_erase]
  simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_erase] at hc
  rcases hc with rfl|hcS|⟨hct,hcT⟩
  · exact ⟨fun h=>H.x_notMem_T (h ▸ ht'),H.x_mem_verts⟩
  · exact ⟨fun h=>Finset.disjoint_left.mp H.disj hcS (h ▸ ht'),H.S_subset_verts hcS⟩
  · exact ⟨hct,H.T_subset_verts hcT⟩
theorem qr0 (H : Cc0 G x y) (hk : H.kind=.t3) {s t₀ : V} (hs : s∈H.S)
    (ht₀ : t₀∈H.T) : ∀ i : Fin H.ell,Pi0 G (H.verts.erase t₀) x s (2+2*i.val):=by
  intro i
  obtain ⟨hc,-,hxT,-,-,hST⟩:=H.shape3 hk
  have hl:=H.ell_t3 hk
  have hi:=i.isLt
  have hAB : ∀ a∈H.T.erase t₀,∀ b∈insert x H.S,G.Adj b a:=by
    intro a ha b hb
    rcases Finset.mem_insert.mp hb with rfl|hb
    · exact hxT a (Finset.mem_of_mem_erase ha)
    · exact hST b hb a (Finset.mem_of_mem_erase ha)
  have hB : (insert x H.S).card=H.ell+1:=by
    rw [Finset.card_insert_of_notMem H.x_notMem_S,hl]
  have hA : (H.T.erase t₀).card=H.T.card - 1:=Finset.card_erase_of_mem ht₀
  refine ((qx5 i.val hAB (Finset.mem_insert_self x H.S)
    (Finset.mem_insert_of_mem hs) (fun h=>H.x_notMem_S (h ▸ hs)) (by omega)
    (by omega)).mono ?_).len (by ring)
  intro c hc
  rw [Finset.mem_erase]
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_erase] at hc
  rcases hc with ⟨hct,hcT⟩|rfl|hcS
  · exact ⟨hct,H.T_subset_verts hcT⟩
  · exact ⟨fun h=>H.x_notMem_T (h ▸ ht₀),H.x_mem_verts⟩
  · exact ⟨fun h=>Finset.disjoint_left.mp H.disj hcS (h ▸ ht₀),H.S_subset_verts hcS⟩
theorem qah5 (H : Cc0 G x y) {t : V} (ht : t∈H.T) :
    ∃ a d : ℕ,1≤ a∧(d=1∨d=2) ∧
      ∀ i : Fin (H.ell+1),Pi0 G H.verts x t (a+i.val*d):=by
  cases hk : H.kind
  · refine ⟨1,1,le_rfl,Or.inl rfl,fun i=>?_⟩
    have hi:=i.isLt
    exact qx1 H hk ht _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  · refine ⟨2,1,by norm_num,Or.inl rfl,fun i=>?_⟩
    have hi:=i.isLt
    exact ql6 H hk ht _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  · exact ⟨1,2,le_rfl,Or.inr rfl,fun i=>(ql5 H hk ht i).len (by ring)⟩
theorem qah6 (H : Cc0 G x y) {s : V} (hs : s∈H.S) :
    ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
      ∀ i : Fin H.ell,Pi0 G H.verts x s (a+i.val*d):=by
  cases hk : H.kind
  · rw [(H.shape1 hk).1] at hs
    exact absurd hs (Finset.notMem_empty s)
  · refine ⟨3,1,by norm_num,Or.inl rfl,fun i=>?_⟩
    have hi:=i.isLt
    exact qh8 H hk hs _
      (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))
  · obtain ⟨t₀,ht₀⟩:=Finset.card_pos.mp (by have:=H.two_le_T;omega : 0 < H.T.card)
    exact ⟨2,2,le_rfl,Or.inr rfl,fun i =>
      ((qr0 H hk hs ht₀ i).mono (Finset.erase_subset _ _)).len (by ring)⟩
end CorePaths
section Fact3
variable {G : SimpleGraph V} {x y : V}
theorem qj9 {A : Finset V} {r : V} {n a d : ℕ} (hd : d=1∨d=2)
    (hP : ∀ i : Fin n,Pi0 G A x r (a+i.val*d)) {Q : G.Walk r y} (hQ : Q.IsPath)
    (hQA : ∀ c∈Q.support,c∈A→ c=r) (ha : 2≤ a+Q.length) : Adm0 G x y n:=by
  refine ⟨a+Q.length,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl,hs⟩:=hP i
  obtain ⟨h1,h2,-⟩:=qa3 hp hQ fun c hc1 hc2=>hQA c hc2 (hs c hc1)
  exact ⟨p.append Q,h1,by rw [h2,hl];ring⟩
variable [DecidableEq V]
theorem qu5 (H : Cc0 G x y) {q : ℕ} (hq : ¬ Adm0 G x y q) {r : V}
    (hr : r∈H.T) {Q : G.Walk r y} (hQ : Q.IsPath) (hQA : ∀ c∈Q.support,c∈H.verts→ c=r)
    (hQl : 1≤ Q.length) : H.ell+2≤ q:=by
  by_contra hlt
  obtain ⟨a,d,ha,hd,hP⟩:=qah5 H hr
  exact hq (qc0 (by omega) (qj9 hd hP hQ hQA (by omega)))
theorem qak8 (H : Cc0 G x y) {q : ℕ} (hq : ¬ Adm0 G x y q) {r : V}
    (hr : r∈H.S) {Q : G.Walk r y} (hQ : Q.IsPath) (hQA : ∀ c∈Q.support,c∈H.verts→ c=r)
    (hQl : 1≤ Q.length) : H.ell+1≤ q:=by
  by_contra hlt
  obtain ⟨a,d,ha,hd,hP⟩:=qah6 H hr
  exact hq (qc0 (by omega) (qj9 hd hP hQ hQA (by omega)))
variable [Fintype V]
theorem qah3 {A : Finset V} {c t : V} (hc : Rc0 G Aᶜ y c) (ht : t∈A)
    (hct : G.Adj c t) :
    ∃ Q : G.Walk t y,Q.IsPath∧(∀ v∈Q.support,v∈A→ v=t)∧1≤ Q.length:=by
  obtain ⟨w,hw⟩:=hc
  obtain ⟨p,hp,hps,-⟩:=qz1 w
  have hout : ∀ v∈p.reverse.support,v∉A:=fun v hv =>
    Finset.mem_compl.mp (hw v (hps (by simpa using hv)))
  refine ⟨Walk.cons hct.symm p.reverse,
    (Walk.cons_isPath_iff _ _).mpr ⟨hp.reverse,fun h=>hout t h ht⟩,fun v hv hvA=>?_,
    by simp⟩
  rw [Walk.support_cons,List.mem_cons] at hv
  rcases hv with rfl|hv
  · rfl
  · exact absurd hvA (hout v hv)
theorem qac6 (hG : Kc0 G 2) {A : Finset V} {u : V} (hx : x∈A) (hy : y∉A)
    (hu : u∈A) (hux : u≠x) :
    ∃ r∈A,r≠x∧∃ Q : G.Walk r y,Q.IsPath∧(∀ v∈Q.support,v∈A→ v=r) ∧
      1≤ Q.length:=by
  obtain ⟨-,hl⟩:=kConn_two_iff.mp hG
  have hyx : y≠x:=fun h=>hy (h ▸ hx)
  obtain ⟨w,hw⟩:=hl x y (by simp [hyx]) u (by simp [hux])
  obtain ⟨p,hp,hps,-⟩:=qz1 w
  obtain ⟨r,hr,q,hqs,hqA,hqp⟩:=qe9 (G:=G) (·∈A) p hu
  have hrx : r≠x:=fun h =>
    Finset.notMem_erase x _ (h ▸ hw r (hps (hqs r q.end_mem_support)))
  refine ⟨r,hr,hrx,q.reverse,(hqp hp).reverse,
    fun v hv hvA=>hqA v (by simpa using hv) hvA,?_⟩
  have:=qd2 q (fun h=>hy (h ▸ hr))
  rw [Walk.length_reverse]
  omega
theorem qak9 (hG : Kc0 G 2) (H : Cc0 G x y) {q : ℕ}
    (hq : ¬ Adm0 G x y q) : H.ell+1≤ q:=by
  obtain ⟨t,ht⟩:=Finset.card_pos.mp (by have:=H.two_le_T;omega : 0 < H.T.card)
  obtain ⟨r,hr,hrx,Q,hQ,hQA,hQl⟩:=qac6 hG H.x_mem_verts H.y_notMem_verts
    (H.T_subset_verts ht) (fun h=>H.x_notMem_T (h ▸ ht))
  rcases Cc0.mem_verts.mp hr with h|h|h
  · exact absurd h hrx
  · exact qak8 H hq h hQ hQA hQl
  · have:=qu5 H hq h hQ hQA hQl
    omega
theorem qj7 (H : Cc0 G x y) {q : ℕ} (hq : ¬ Adm0 G x y q) {c t : V}
    (hc : Rc0 G H.vertsᶜ y c) (ht : t∈H.T) (hct : G.Adj c t) : H.ell+2≤ q:=by
  obtain ⟨Q,hQ,hQA,hQl⟩:=qah3 hc (H.T_subset_verts ht) hct
  exact qu5 H hq ht hQ hQA hQl
theorem qt1 (hG : Kc0 G 2) (H : Cc0 G x y) (hk : H.kind=.t1) {q : ℕ}
    (hq : ¬ Adm0 G x y q) : H.ell+2≤ q:=by
  obtain ⟨t,ht⟩:=Finset.card_pos.mp (by have:=H.two_le_T;omega : 0 < H.T.card)
  obtain ⟨r,hr,hrx,Q,hQ,hQA,hQl⟩:=qac6 hG H.x_mem_verts H.y_notMem_verts
    (H.T_subset_verts ht) (fun h=>H.x_notMem_T (h ▸ ht))
  rcases Cc0.mem_verts.mp hr with h|h|h
  · exact absurd h hrx
  · rw [(H.shape1 hk).1] at h
    exact absurd h (Finset.notMem_empty r)
  · exact qu5 H hq h hQ hQA hQl
end Fact3
section Selection
def qr6 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (z : Option V) (a b : V) :
    Prop :=
  G.degree a≤ G.degree b ∧
    (G.degree a=G.degree b→ ∀ w,z=some w→ G.dist a w≤ G.dist b w)
variable {G : SimpleGraph V} {x y : V}
def Ibc0 (H : Cc0 G x y) : Prop :=
  (∀ H' : Cc0 G x y,H.kind.rank≤ H'.kind.rank) ∧
    ∀ H' : Cc0 G x y,H'.kind=H.kind →
      H'.ell≤ H.ell∧(H'.ell=H.ell→ H'.T.card≤ H.T.card)
def Ioc0 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (z : Option V)
    (H : Cc0 G x y) : Prop :=
  Ibc0 H∧(∀ H' : Cc0 G y x,H.kind.rank≤ H'.kind.rank) ∧
    ∀ H' : Cc0 G y x,H'.kind.rank=H.kind.rank→ qr6 G z x y
theorem Ibc0.ell_ge {H : Cc0 G x y} (hH : Ibc0 H) (H' : Cc0 G x y)
    (hk : H'.kind=H.kind) : H'.ell≤ H.ell :=
  (hH.2 H' hk).1
theorem Ibc0.rank_ge {H : Cc0 G x y} (hH : Ibc0 H) {k : Ck0}
    (hk : H.kind=k) (H' : Cc0 G x y) : k.rank≤ H'.kind.rank :=
  hk ▸ hH.1 H'
theorem qn9 {P : ℕ→ Prop} (B : ℕ) (hP : ∃ n,P n) (hB : ∀ n,P n→ n≤ B) :
    ∃ n,P n∧∀ m,P m→ m≤ n:=by
  classical
  obtain ⟨n,hn⟩:=hP
  exact ⟨Nat.findGreatest P B,Nat.findGreatest_spec (hB n hn) hn,
    fun m hm=>Nat.le_findGreatest (hB m hm) hm⟩
theorem qu4 [Fintype V] (k : Ck0) (h : ∃ H : Cc0 G x y,H.kind=k) :
    ∃ H : Cc0 G x y,H.kind=k∧∀ H' : Cc0 G x y,H'.kind=k →
      H'.ell≤ H.ell∧(H'.ell=H.ell→ H'.T.card≤ H.T.card):=by
  obtain ⟨m,⟨H₁,hk₁,hm₁⟩,hmax⟩ :=
    qn9 (P:=fun m=>∃ H : Cc0 G x y,H.kind=k∧H.ell=m)
      (Fintype.card V) (h.elim fun H hH=>⟨H.ell,H,hH,rfl⟩)
      (fun m ⟨H,_,hm⟩=>hm ▸ H.ell_le_card)
  obtain ⟨n,⟨H,hk,hm,hn⟩,hnmax⟩ :=
    qn9 (P:=fun n=>∃ H : Cc0 G x y,H.kind=k∧H.ell=m∧H.T.card=n)
      (Fintype.card V) ⟨_,H₁,hk₁,hm₁,rfl⟩ (fun n ⟨H,_,_,hn⟩=>hn ▸ Finset.card_le_univ _)
  refine ⟨H,hk,fun H' hk'=>⟨?_,fun he=>?_⟩⟩
  · rw [hm]
    exact hmax _ ⟨H',hk',rfl⟩
  · rw [hn]
    exact hnmax _ ⟨H',hk',he.trans hm,rfl⟩
variable [Fintype V] [DecidableRel G.Adj]
theorem qaa3 (z : Option V) (a b : V) : qr6 G z a b∨qr6 G z b a:=by
  rcases lt_trichotomy (G.degree a) (G.degree b) with h|h|h
  · exact Or.inl ⟨h.le,fun e=>absurd e h.ne⟩
  · cases z with
    | none=>exact Or.inl ⟨h.le,fun _ w hw=>by cases hw⟩
    | some w =>
      rcases le_total (G.dist a w) (G.dist b w) with h'|h'
      · exact Or.inl ⟨h.le,fun _ w' hw'=>by cases hw';exact h'⟩
      · exact Or.inr ⟨h.ge,fun _ w' hw'=>by cases hw';exact h'⟩
  · exact Or.inr ⟨h.le,fun e=>absurd e h.ne⟩
theorem qu3 [DecidableEq V] (hG : Kc0 G 2) (hxy : x≠y) (hadj : ¬ G.Adj x y) :
    Nonempty (Cc0 G x y):=by
  by_cases h : ∃ t∈G.neighborFinset x,∃ t'∈G.neighborFinset x,G.Adj t t'
  · obtain ⟨t,ht,t',ht',htt'⟩:=h
    rw [mem_neighborFinset] at ht ht'
    exact ⟨Cc0.mk1 hxy {t,t'} (Finset.card_pair htt'.ne).ge (qb0 ht ht')
      (qo7 htt') (qf5 (fun h=>hadj (h ▸ ht)) (fun h=>hadj (h ▸ ht')))⟩
  · simp only [not_exists,not_and] at h
    have hd:=qe8 hG x
    rw [← card_neighborFinset_eq_degree] at hd
    exact ⟨Cc0.mk3 hxy ∅ (G.neighborFinset x) (by rw [Finset.card_empty];omega) hd
      (fun t ht=>(mem_neighborFinset _ _ _).mp ht) (fun a ha=>absurd ha (Finset.notMem_empty a))
      h (fun s hs=>absurd hs (Finset.notMem_empty s)) (Finset.notMem_empty x)
      (Finset.notMem_empty y) (fun hy=>hadj ((mem_neighborFinset _ _ _).mp hy))⟩
theorem qj0 (z : Option V) (r₀ : ℕ) (h₁ : ∀ H : Cc0 G x y,r₀≤ H.kind.rank)
    (h₂ : ∀ H : Cc0 G y x,r₀≤ H.kind.rank) (H₀ : Cc0 G x y) (hH₀ : H₀.kind.rank=r₀)
    (hpref : ∀ H' : Cc0 G y x,H'.kind.rank=r₀→ qr6 G z x y) :
    ∃ H : Cc0 G x y,Ioc0 G x y z H:=by
  obtain ⟨H,hk,hbest⟩:=qu4 H₀.kind ⟨H₀,rfl⟩
  have hr : H.kind.rank=r₀:=by rw [hk,hH₀]
  refine ⟨H,⟨fun H'=>hr ▸ h₁ H',fun H' hk'=>hbest H' (hk'.trans hk)⟩,fun H'=>hr ▸ h₂ H',
    fun H' hH'=>hpref H' (hH'.trans hr)⟩
theorem qu2 [DecidableEq V] (hG : Kc0 G 2) (hxy : x≠y) (hadj : ¬ G.Adj x y)
    (z : Option V) :
    (∃ H : Cc0 G x y,Ioc0 G x y z H) ∨
      ∃ H : Cc0 G y x,Ioc0 G y x z H:=by
  classical
  obtain ⟨H₁⟩:=qu3 hG hxy hadj
  have hP : ∃ r,(∃ H : Cc0 G x y,H.kind.rank=r)∨∃ H : Cc0 G y x,H.kind.rank=r :=
    ⟨_,Or.inl ⟨H₁,rfl⟩⟩
  have hm₁ : ∀ H : Cc0 G x y,Nat.find hP≤ H.kind.rank:=fun H =>
    Nat.find_min' hP (Or.inl ⟨H,rfl⟩)
  have hm₂ : ∀ H : Cc0 G y x,Nat.find hP≤ H.kind.rank:=fun H =>
    Nat.find_min' hP (Or.inr ⟨H,rfl⟩)
  by_cases hB : ∃ H : Cc0 G y x,H.kind.rank=Nat.find hP
  · obtain ⟨H₂,hH₂⟩:=hB
    by_cases hA : ∃ H : Cc0 G x y,H.kind.rank=Nat.find hP
    · obtain ⟨H₀,hH₀⟩:=hA
      rcases qaa3 (G:=G) z x y with h|h
      · exact Or.inl (qj0 z _ hm₁ hm₂ H₀ hH₀ fun _ _=>h)
      · exact Or.inr (qj0 z _ hm₂ hm₁ H₂ hH₂ fun _ _=>h)
    · exact Or.inr (qj0 z _ hm₂ hm₁ H₂ hH₂ fun H' hH'=>absurd ⟨H',hH'⟩ hA)
  · obtain ⟨H₀,hH₀⟩:=(Nat.find_spec hP).resolve_right hB
    exact Or.inl (qj0 z _ hm₁ hm₂ H₀ hH₀ fun H' hH'=>absurd ⟨H',hH'⟩ hB)
end Selection
section Claim33
variable {G : SimpleGraph V} {x y : V}
theorem qe1 [DecidableRel G.Adj] {T : Finset V} {v : V}
    (h : 0 < (T.filter (G.Adj v)).card) : ∃ t∈T,G.Adj v t:=by
  obtain ⟨t,ht⟩:=Finset.card_pos.mp h
  exact ⟨t,(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩
variable [DecidableEq V]
theorem qg7 (hmin : ∀ H' : Cc0 G x y,2≤ H'.kind.rank) (hxy : x≠y) {v t : V}
    (hxv : G.Adj x v) (hxt : G.Adj x t) (hvt : G.Adj v t) (hvy : v≠y) (hty : t≠y) : False :=
  absurd (hmin (Cc0.mk1 hxy {v,t} (Finset.card_pair hvt.ne).ge (qb0 hxv hxt)
    (qo7 hvt) (qf5 hvy.symm hty.symm))) (by simp [Ck0.rank])
theorem qab5 (hmin : ∀ H' : Cc0 G x y,3≤ H'.kind.rank) (hxy : x≠y)
    {v s t₁ t₂ : V} (h12 : t₁≠t₂) (hn12 : ¬ G.Adj t₁ t₂) (hx₁ : G.Adj x t₁) (hx₂ : G.Adj x t₂)
    (hv₁ : G.Adj v t₁) (hv₂ : G.Adj v t₂) (hs₁ : G.Adj s t₁) (hs₂ : G.Adj s t₂) (hvs : G.Adj v s)
    (hxv : x≠v) (hxs : x≠s) (hvy : v≠y) (hsy : s≠y) (h1y : t₁≠y) (h2y : t₂≠y) :
    False :=
  absurd (hmin (Cc0.mk2 hxy {t₁,t₂} {v,s} (Finset.card_pair h12)
    (Finset.card_pair hvs.ne).ge (qb0 hx₁ hx₂) (qai9 hn12) (qo7 hvs)
    (qb0 (qb0 hv₁.symm hs₁.symm) (qb0 hv₂.symm hs₂.symm))
    (qf5 hxv hxs) (qf5 h1y.symm h2y.symm) (qf5 hvy.symm hsy.symm)))
    (by simp [Ck0.rank])
variable [DecidableRel G.Adj]
theorem qt4 (hmin : ∀ H' : Cc0 G x y,3≤ H'.kind.rank) {H : Cc0 G x y}
    (hk : H.kind=.t3) {v : V} (hv : v∉H.verts) (hvy : v≠y)
    (h2 : 2≤ (H.T.filter (G.Adj v)).card) : ∀ s∈H.S,¬ G.Adj v s:=by
  intro s hs hvs
  obtain ⟨-,-,hxT,-,hIT,hST⟩:=H.shape3 hk
  obtain ⟨t₁,ht₁,t₂,ht₂,h12⟩:=Finset.one_lt_card.mp (by omega :
    1 < (H.T.filter (G.Adj v)).card)
  rw [Finset.mem_filter] at ht₁ ht₂
  exact qab5 hmin H.x_ne_y h12 (hIT _ ht₁.1 _ ht₂.1) (hxT _ ht₁.1) (hxT _ ht₂.1)
    ht₁.2 ht₂.2 (hST s hs _ ht₁.1) (hST s hs _ ht₂.1) hvs (qa0 H.x_mem_verts hv)
    (qa0 hs H.x_notMem_S).symm hvy (qa0 hs H.y_notMem_S)
    (qa0 ht₁.1 H.y_notMem_T) (qa0 ht₂.1 H.y_notMem_T)
variable [Fintype V]
theorem qv0 (H : Cc0 G x y) (v : V) :
    (G.neighborFinset v∩H.verts).card ≤
      (if G.Adj v x then 1 else 0)+(H.S.filter (G.Adj v)).card+(H.T.filter (G.Adj v)).card:=by
  have e : G.neighborFinset v∩H.verts=(insert x (H.S∪H.T)).filter (G.Adj v):=by
    ext c
    simp [Cc0.verts,and_comm]
  rw [e,Finset.filter_insert,Finset.filter_union]
  have:=Finset.card_union_le (H.S.filter (G.Adj v)) (H.T.filter (G.Adj v))
  split_ifs
  · have:=Finset.card_insert_le x (H.S.filter (G.Adj v)∪H.T.filter (G.Adj v))
    omega
  · omega
theorem qw6 {H : Cc0 G x y} (hk : H.kind=.t3) {v : V}
    (h1 : G.Adj v x→ ∀ t∈H.T,¬ G.Adj v t)
    (h2 : 2≤ (H.T.filter (G.Adj v)).card→ ∀ s∈H.S,¬ G.Adj v s)
    (h3 : (H.T.filter (G.Adj v)).card≤ H.S.card+1)
    (h4 : G.Adj v x→ ¬ ∀ s∈H.S,G.Adj v s) :
    (G.neighborFinset v∩H.verts).card≤ H.ell+1 ∧
      ((G.neighborFinset v∩H.verts).card=H.ell+1→ ¬ G.Adj v x ∧
        ((H.S.filter (G.Adj v)).card=0∧(H.T.filter (G.Adj v)).card=H.ell+1 ∨
          (H.T.filter (G.Adj v)).card=1∧(H.S.filter (G.Adj v)).card=H.ell)):=by
  have hl:=H.ell_t3 hk
  have hc:=qv0 H v
  have hSf:=Finset.card_filter_le H.S (G.Adj v)
  by_cases hvx : G.Adj v x
  · rw [ite_eq_left hvx,Finset.card_filter_eq_zero_iff.mpr (h1 hvx)] at hc
    have hlt : (H.S.filter (G.Adj v)).card < H.S.card :=
      lt_of_le_of_ne hSf fun he=>h4 hvx (Finset.card_filter_eq_iff.mp he)
    exact ⟨by omega,fun he=>absurd he (by omega)⟩
  · rw [ite_eq_right hvx] at hc
    by_cases h2T : 2≤ (H.T.filter (G.Adj v)).card
    · have h0:=Finset.card_filter_eq_zero_iff.mpr (h2 h2T)
      exact ⟨by omega,fun he=>⟨hvx,Or.inl ⟨h0,by omega⟩⟩⟩
    · exact ⟨by omega,fun he=>⟨hvx,Or.inr ⟨by omega,by omega⟩⟩⟩
theorem qad0 {H : Cc0 G x y} (hH : Ibc0 H) (hk : H.kind=.t1) {v : V}
    (hv : v∉H.verts) (hvy : v≠y) :
    (G.neighborFinset v∩H.verts).card≤ H.ell+1 ∧
      ((G.neighborFinset v∩H.verts).card=H.ell+1→ ∃ t∈H.T,G.Adj v t):=by
  obtain ⟨hS,hT,hxT,hK⟩:=H.shape1 hk
  have hl:=H.ell_t1 hk
  have hc:=qv0 H v
  rw [hS,Finset.filter_empty,Finset.card_empty] at hc
  have hvT : v∉H.T:=fun h=>hv (H.T_subset_verts h)
  have hTf:=Finset.card_filter_le H.T (G.Adj v)
  refine ⟨?_,fun he=>qe1 ?_⟩
  · by_contra hlt
    have hvx : G.Adj v x:=by
      by_contra h
      rw [ite_eq_right h] at hc
      omega
    rw [ite_eq_left hvx] at hc
    have hall : ∀ t∈H.T,G.Adj v t:=Finset.card_filter_eq_iff.mp (by omega)
    have:=hH.ell_ge (Cc0.mk1 H.x_ne_y (insert v H.T)
      (by rw [Finset.card_insert_of_notMem hvT];omega) (qa9' hvx.symm hxT)
      (hK.insert hall) (qa2' hvy.symm H.y_notMem_T)) (by simp [hk])
    rw [Cc0.mk1_ell,Finset.card_insert_of_notMem hvT] at this
    omega
  · split_ifs at hc <;> omega
theorem qac9 {H : Cc0 G x y} (hH : Ibc0 H) (hk : H.kind=.t2) {v : V}
    (hv : v∉H.verts) (hvy : v≠y) :
    (G.neighborFinset v∩H.verts).card≤ H.ell+1 ∧
      ((G.neighborFinset v∩H.verts).card=H.ell+1→ ∃ t∈H.T,G.Adj v t):=by
  obtain ⟨hS2,hT,hxS,hIS,hKT,hST⟩:=H.shape2 hk
  have hl:=H.ell_t2 hk
  have hc:=qv0 H v
  have hvT : v∉H.T:=fun h=>hv (H.T_subset_verts h)
  have hSf:=Finset.card_filter_le H.S (G.Adj v)
  have hTf:=Finset.card_filter_le H.T (G.Adj v)
  have hx0 : G.Adj v x→ (H.S.filter (G.Adj v)).card=0:=fun hvx =>
    Finset.card_filter_eq_zero_iff.mpr fun s hs hvs=>qg7 (hH.rank_ge hk) H.x_ne_y
      hvx.symm (hxS s hs) hvs hvy (qa0 hs H.y_notMem_S)
  refine ⟨?_,fun he=>qe1 ?_⟩
  · by_contra hlt
    by_cases hvx : G.Adj v x
    · rw [ite_eq_left hvx,hx0 hvx] at hc
      omega
    rw [ite_eq_right hvx] at hc
    have hallS : ∀ s∈H.S,G.Adj v s:=Finset.card_filter_eq_iff.mp (by omega)
    have hallT : ∀ t∈H.T,G.Adj v t:=Finset.card_filter_eq_iff.mp (by omega)
    have:=hH.ell_ge (Cc0.mk2 H.x_ne_y H.S (insert v H.T) hS2
      (by rw [Finset.card_insert_of_notMem hvT];omega) hxS hIS (hKT.insert hallT)
      (fun s hs=>qa9' (hallS s hs).symm (hST s hs))
      (qa2' (qa0 H.x_mem_verts hv) H.x_notMem_T) H.y_notMem_S
      (qa2' hvy.symm H.y_notMem_T)) (by simp [hk])
    rw [Cc0.mk2_ell,Finset.card_insert_of_notMem hvT] at this
    omega
  · by_contra h0
    by_cases hvx : G.Adj v x
    · rw [ite_eq_left hvx,hx0 hvx] at hc
      omega
    · rw [ite_eq_right hvx] at hc
      omega
theorem qac8 {H : Cc0 G x y} (hH : Ibc0 H) (hk : H.kind=.t3) {v : V}
    (hv : v∉H.verts) (hvy : v≠y) :
    (G.neighborFinset v∩H.verts).card≤ H.ell+1 ∧
      ((G.neighborFinset v∩H.verts).card=H.ell+1→ ¬ G.Adj v x ∧
        ((H.S.filter (G.Adj v)).card=0∧(H.T.filter (G.Adj v)).card=H.ell+1 ∨
          (H.T.filter (G.Adj v)).card=1∧(H.S.filter (G.Adj v)).card=H.ell)):=by
  obtain ⟨hc3,hT2,hxT,hIS,hIT,hST⟩:=H.shape3 hk
  have hmin : ∀ H' : Cc0 G x y,3≤ H'.kind.rank:=hH.rank_ge hk
  have hxv : x≠v:=qa0 H.x_mem_verts hv
  have hvS : v∉H.S:=fun h=>hv (H.S_subset_verts h)
  have hvT : v∉H.T:=fun h=>hv (H.T_subset_verts h)
  have h1 : G.Adj v x→ ∀ t∈H.T,¬ G.Adj v t:=fun hvx t ht hvt =>
    qg7 (fun H'=>le_trans (by norm_num) (hmin H')) H.x_ne_y hvx.symm (hxT t ht) hvt
      hvy (qa0 ht H.y_notMem_T)
  have h2:=qt4 hmin hk hv hvy
  refine qw6 hk h1 h2 ?_ ?_
  · by_contra hlt
    have:=hH.ell_ge (Cc0.mk3 H.x_ne_y (insert v H.S) (H.T.filter (G.Adj v))
      (by rw [Finset.card_insert_of_notMem hvS];omega) (by omega)
      (fun t ht=>hxT t (Finset.mem_filter.mp ht).1) (hIS.insert (h2 (by omega)))
      (hIT.mono (Finset.filter_subset _ _))
      (qa9' (fun t ht=>(Finset.mem_filter.mp ht).2)
        fun s hs t ht=>hST s hs t (Finset.mem_filter.mp ht).1)
      (qa2' hxv H.x_notMem_S) (qa2' hvy.symm H.y_notMem_S)
      (fun h=>H.y_notMem_T (Finset.mem_filter.mp h).1)) (by simp [hk])
    rw [Cc0.mk3_ell,Finset.card_insert_of_notMem hvS,H.ell_t3 hk] at this
    omega
  · intro hvx hall
    have:=hH.2 (Cc0.mk3 H.x_ne_y H.S (insert v H.T)
      (by rw [Finset.card_insert_of_notMem hvT];omega)
      (by rw [Finset.card_insert_of_notMem hvT];omega) (qa9' hvx.symm hxT)
      hIS (hIT.insert (h1 hvx)) (fun s hs=>qa9' (hall s hs).symm (hST s hs))
      H.x_notMem_S H.y_notMem_S (qa2' hvy.symm H.y_notMem_T)) (by simp [hk])
    rw [Cc0.mk3_ell,Cc0.mk3_T,Finset.card_insert_of_notMem hvT,H.ell_t3 hk] at this
    have:=this.2 rfl
    omega
theorem ql7 {H : Cc0 G x y} (hH : Ibc0 H) {v : V} (hv : v∉H.verts)
    (hvy : v≠y) :
    (G.neighborFinset v∩H.verts).card≤ H.ell+1 ∧
      ((G.neighborFinset v∩H.verts).card=H.ell+1→ ∃ t∈H.T,G.Adj v t):=by
  cases hk : H.kind
  · exact qad0 hH hk hv hvy
  · exact qac9 hH hk hv hvy
  · obtain ⟨h1,h2⟩:=qac8 hH hk hv hvy
    refine ⟨h1,fun he=>qe1 ?_⟩
    rcases (h2 he).2 with ⟨-,h⟩|⟨h,-⟩ <;> omega
end Claim33
section Flat
variable {G : SimpleGraph V} {x y : V} [DecidableEq V]
def Ifo0 (H Hf : Cc0 G x y) (t₀ : V) : Prop :=
  H.kind=.t3∧t₀∈H.T∧Hf.kind=.t3∧Hf.T=H.T.erase t₀ ∧
    ((H.T.card=H.S.card+1∧∃ s₀∈H.S,Hf.S=H.S.erase s₀) ∨
      (H.S.card+2≤ H.T.card∧Hf.S=H.S))
theorem qak6 (H : Cc0 G x y) (hk : H.kind=.t3) {t₀ : V} (ht₀ : t₀∈H.T)
    (h3 : 3≤ H.T.card) : ∃ Hf : Cc0 G x y,Ifo0 H Hf t₀:=by
  have hc:=(H.shape3 hk).1
  have hTe : (H.T.erase t₀).card=H.T.card - 1:=Finset.card_erase_of_mem ht₀
  by_cases hM : H.T.card=H.S.card+1
  · obtain ⟨s₀,hs₀⟩:=Finset.card_pos.mp (by omega : 0 < H.S.card)
    have hSe : (H.S.erase s₀).card=H.S.card - 1:=Finset.card_erase_of_mem hs₀
    exact ⟨H.sub3 hk (H.S.erase s₀) (H.T.erase t₀) (Finset.erase_subset _ _)
      (Finset.erase_subset _ _) (by omega) (by omega),hk,ht₀,rfl,rfl,
      Or.inl ⟨hM,s₀,hs₀,rfl⟩⟩
  · exact ⟨H.sub3 hk H.S (H.T.erase t₀) subset_rfl (Finset.erase_subset _ _) (by omega)
      (by omega),hk,ht₀,rfl,rfl,Or.inr ⟨by omega,rfl⟩⟩
theorem Ifo0.S_subset {H Hf : Cc0 G x y} {t₀ : V} (hf : Ifo0 H Hf t₀) :
    Hf.S⊆H.S:=by
  rcases hf.2.2.2.2 with ⟨-,s₀,-,hS⟩|⟨-,hS⟩
  · rw [hS]
    exact Finset.erase_subset _ _
  · exact hS.subset
theorem Ifo0.T_subset {H Hf : Cc0 G x y} {t₀ : V} (hf : Ifo0 H Hf t₀) :
    Hf.T⊆H.T:=by
  rw [hf.2.2.2.1]
  exact Finset.erase_subset _ _
theorem Ifo0.verts_subset {H Hf : Cc0 G x y} {t₀ : V} (hf : Ifo0 H Hf t₀) :
    Hf.verts⊆H.verts :=
  Finset.insert_subset_insert x (Finset.union_subset_union hf.S_subset hf.T_subset)
theorem Ifo0.t₀_notMem {H Hf : Cc0 G x y} {t₀ : V} (hf : Ifo0 H Hf t₀) :
    t₀∉Hf.verts:=by
  rw [Cc0.mem_verts,hf.2.2.2.1]
  rintro (h|h|h)
  · exact H.x_notMem_T (h ▸ hf.2.1)
  · exact Finset.disjoint_left.mp H.disj (hf.S_subset h) hf.2.1
  · exact Finset.notMem_erase t₀ _ h
theorem Ifo0.ell {H Hf : Cc0 G x y} {t₀ : V} (hf : Ifo0 H Hf t₀) :
    Hf.T.card+1=H.T.card∧((H.T.card=H.ell+1∧Hf.ell+1=H.ell) ∨
      (H.ell+2≤ H.T.card∧Hf.ell=H.ell)):=by
  obtain ⟨hk,ht₀,hfk,hfT,hfS⟩:=hf
  have hT:=Finset.card_pos.mpr ⟨t₀,ht₀⟩
  rw [H.ell_t3 hk,Hf.ell_t3 hfk,hfT,Finset.card_erase_of_mem ht₀]
  refine ⟨by omega,?_⟩
  rcases hfS with ⟨hTS,s₀,hs₀,hS⟩|⟨hTS,hS⟩
  · have:=Finset.card_pos.mpr ⟨s₀,hs₀⟩
    rw [hS,Finset.card_erase_of_mem hs₀]
    exact Or.inl ⟨hTS,by omega⟩
  · rw [hS]
    exact Or.inr ⟨hTS,rfl⟩
variable [Fintype V] [DecidableRel G.Adj]
def Ft0 (z : Option V) (H : Cc0 G x y) (t₀ : V) : Prop :=
  H.kind=.t3∧3≤ H.T.card∧(∀ c,Rc0 G H.vertsᶜ y c→ c=y) ∧
    G.neighborFinset x=H.T∧G.neighborFinset y=H.T∧t₀∈H.T ∧
    ∃ d d₀,Rc0 G H.vertsᶜ d d₀∧G.Adj d₀ t₀∧d≠y∧z≠some d
theorem qp4 {z : Option V} {H : Cc0 G x y} {t₀ : V}
    (htr : Ft0 z H t₀) : ∃ Hf : Cc0 G x y,Ifo0 H Hf t₀ :=
  qak6 H htr.1 htr.2.2.2.2.2.1 htr.2.1
theorem qac3 {H Hf : Cc0 G x y} {t₀ : V} (hH : Ibc0 H)
    (hNx : G.neighborFinset x=H.T) (hf : Ifo0 H Hf t₀) {v : V} (hv : v∉Hf.verts)
    (hvy : v≠y) (hvt : v≠t₀) :
    (G.neighborFinset v∩Hf.verts).card≤ Hf.ell+1 ∧
      ((G.neighborFinset v∩Hf.verts).card=Hf.ell+1→ ∃ t∈Hf.T,G.Adj v t):=by
  have hTsub:=hf.T_subset
  obtain ⟨hk,ht₀,hfk,hfT,hfS⟩:=hf
  obtain ⟨hc3,hT2,hxT,hIS,hIT,hST⟩:=H.shape3 hk
  have hmin : ∀ H' : Cc0 G x y,3≤ H'.kind.rank:=hH.rank_ge hk
  have hvx : ¬ G.Adj v x:=by
    intro h
    have hvT : v∈H.T:=by
      rw [← hNx]
      exact (mem_neighborFinset _ _ _).mpr h.symm
    refine hv (Hf.T_subset_verts ?_)
    rw [hfT]
    exact Finset.mem_erase.mpr ⟨hvt,hvT⟩
  have h2:=qt4 hmin hfk hv hvy
  have hTf:=Finset.card_filter_le Hf.T (G.Adj v)
  have hTe : Hf.T.card=H.T.card - 1:=by rw [hfT,Finset.card_erase_of_mem ht₀]
  have h3 : (Hf.T.filter (G.Adj v)).card≤ Hf.S.card+1:=by
    rcases hfS with ⟨hTS,s₀,hs₀,hS⟩|⟨hTS,hS⟩
    · have:=Finset.card_pos.mpr ⟨s₀,hs₀⟩
      rw [hS,Finset.card_erase_of_mem hs₀]
      omega
    · by_contra hlt
      rw [hS] at hlt
      have hvS : v∉H.S:=fun h=>hv (Hf.S_subset_verts (by rw [hS];exact h))
      have h2' : ∀ s∈H.S,¬ G.Adj v s:=by
        rw [← hS]
        exact h2 (by omega)
      have:=hH.ell_ge (Cc0.mk3 H.x_ne_y (insert v H.S) (Hf.T.filter (G.Adj v))
        (by rw [Finset.card_insert_of_notMem hvS];omega) (by omega)
        (fun t ht=>hxT t (hTsub (Finset.mem_filter.mp ht).1)) (hIS.insert h2')
        (hIT.mono ((Finset.filter_subset _ _).trans hTsub))
        (qa9' (fun t ht=>(Finset.mem_filter.mp ht).2) fun s hs t ht =>
          hST s hs t (hTsub (Finset.mem_filter.mp ht).1))
        (qa2' (qa0 Hf.x_mem_verts hv) H.x_notMem_S)
        (qa2' hvy.symm H.y_notMem_S)
        (fun h=>H.y_notMem_T (hTsub (Finset.mem_filter.mp h).1))) (by simp [hk])
      rw [Cc0.mk3_ell,Finset.card_insert_of_notMem hvS,H.ell_t3 hk] at this
      omega
  have key:=qw6 hfk (fun h=>absurd h hvx) h2 h3 (fun h=>absurd h hvx)
  refine ⟨key.1,fun he=>qe1 ?_⟩
  rcases (key.2 he).2 with ⟨-,h⟩|⟨h,-⟩ <;> omega
theorem qs0 {z : Option V} {H Hf : Cc0 G x y} {t₀ : V}
    (htr : Ft0 z H t₀) (hf : Ifo0 H Hf t₀) (hyz : ∀ w,z=some w→ ¬ G.Adj y w) :
    ∃ a b : V,a≠b∧a≠y∧b≠y∧z≠some a∧z≠some b ∧
      Rc0 G Hf.vertsᶜ y a∧Rc0 G Hf.vertsᶜ y b:=by
  obtain ⟨-,-,-,-,hNy,ht₀,d,d₀,hd,hd₀,hdy,hdz⟩:=htr
  have hcompl : H.vertsᶜ⊆Hf.vertsᶜ:=Finset.compl_subset_compl.mpr hf.verts_subset
  have ht₀f : t₀∈Hf.vertsᶜ:=Finset.mem_compl.mpr hf.t₀_notMem
  have hyt₀ : G.Adj y t₀:=by
    rw [← mem_neighborFinset,hNy]
    exact ht₀
  have hr₀ : Rc0 G Hf.vertsᶜ y t₀ :=
    Rc0.adj (Finset.mem_compl.mpr Hf.y_notMem_verts) ht₀f hyt₀
  refine ⟨t₀,d,qa0 (H.T_subset_verts ht₀) (Finset.mem_compl.mp hd.left_mem),
    qa0 ht₀ H.y_notMem_T,hdy,fun h=>hyz t₀ h hyt₀,hdz,hr₀,?_⟩
  exact (hr₀.trans (Rc0.adj ht₀f (hcompl hd.right_mem) hd₀.symm)).trans (hd.mono hcompl).symm
end Flat
end DeanK5
end M9

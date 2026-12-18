import Mathlib

/-
Copyright 2026 AkiRA-COM-FP and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Original proof https://github.com/lefttosolve2/open-math-agents/blob/fe4bee13eff805303eeb4f012289d67b732cf65b/proofs/Arxiv.2605.02731.dean_conjecture.variants.five.lean
Original contribution https://github.com/lefttosolve2/open-math-agents/pull/4803
Adapted for the frozen Dean k=5 statement and Mathlib 4.36.
The proof was split into modules. The cycle-length definition is included locally.
-/

namespace SimpleGraph

def cycleLengths {V : Type} (G : SimpleGraph V) : Set ℕ :=
  {n | ∃ v : V, ∃ w : G.Walk v v, w.IsCycle ∧ w.length = n}

end SimpleGraph

section M0
namespace DeanK5
open SimpleGraph
def Kc0 {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧
    ∀ S : Finset V,S.card < k →
      (G.induce ((S : Set V)ᶜ)).Connected
def Rt0 {V : Type} [Fintype V] (G : SimpleGraph V) (x y : V) : Prop :=
  x≠y∧Kc0 (G ⊔ SimpleGraph.edge x y) 2
def Adm0 {V : Type} (G : SimpleGraph V) (x y : V) (q : ℕ) : Prop :=
  ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
    ∀ i : Fin q,∃ p : G.Walk x y,p.IsPath∧p.length=a+i.val*d
def qal2 {V : Type} (G : SimpleGraph V) (x y : V) (q : ℕ) : Prop :=
  ∃ a d : ℕ,1≤ a∧(d=1∨d=2) ∧
    ∀ i : Fin q,∃ p : G.Walk x y,p.IsPath∧p.length=a+i.val*d
def COY4 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) (z : Option V) (q : ℕ),
    1≤ q→ q≤ 4→ Rt0 G x y →
    (∃ v : V,v≠x∧v≠y∧z≠some v) →
    (∀ v : V,v≠x→ v≠y→ z≠some v→ q+1≤ G.degree v) →
    Adm0 G x y q
def Nf0 {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v : V,∀ w : G.Walk v v,w.IsCycle→ ¬ 5∣w.length
variable {V W : Type} {G : SimpleGraph V}
theorem qf7 {v : V} {w : G.Walk v v} (hw : w.IsCycle) :
    w.length∈G.cycleLengths :=
  ⟨v,w,hw,rfl⟩
theorem noFive_iff_cycleLengths : Nf0 G↔∀ m∈G.cycleLengths,¬ 5∣m:=by
  constructor
  · rintro h m ⟨v,w,hw,rfl⟩
    exact h v w hw
  · intro h v w hw
    exact h _ (qf7 hw)
theorem qaf7 {H : SimpleGraph W} (f : H →g G) (hf : Function.Injective f)
    (hG : Nf0 G) : Nf0 H:=by
  intro v w hw
  have h:=hG (f v) (w.map f) ((Walk.isCycle_map_iff_of_injective hf).mpr hw)
  rwa [Walk.length_map] at h
theorem qaa4 {H : SimpleGraph W} (f : H ↪g G) (hG : Nf0 G) : Nf0 H :=
  qaf7 f.toHom f.injective hG
theorem qaq7 {H : SimpleGraph V} (h : H≤ G) (hG : Nf0 G) : Nf0 H :=
  qaf7 (SimpleGraph.Hom.ofLE h) (fun _ _ hab=>hab) hG
theorem qk1 (s : Set V) (hG : Nf0 G) : Nf0 (G.induce s) :=
  qaa4 (SimpleGraph.Embedding.induce s) hG
theorem qb8 {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : (p.map f).IsPath :=
  (Walk.isPath_map_iff_of_injective hf).mpr hp
theorem qan9 {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) : (p.map f).IsCycle :=
  (Walk.isCycle_map_iff_of_injective hf).mpr hp
theorem qao0 {H : SimpleGraph W} (f : G →g H) {u v : V} (p : G.Walk u v) :
    (p.map f).length=p.length :=
  Walk.length_map f p
theorem qan8 {H : SimpleGraph W} (f : G →g H) {u v : V} (p : G.Walk u v) :
    (p.map f).support=p.support.map f :=
  Walk.support_map f p
theorem qd3 (s : Set V) {u v : s} {p : (G.induce s).Walk u v}
    (hp : p.IsPath) :
    ∃ q : G.Walk u v,q.IsPath∧q.length=p.length ∧
      q.support=p.support.map Subtype.val∧∀ a∈q.support,a∈s:=by
  let e : G.induce s ↪g G:=SimpleGraph.Embedding.induce s
  obtain ⟨q,hq,hl,hs⟩ : ∃ q : G.Walk u v,q.IsPath∧q.length=p.length ∧
      q.support=p.support.map Subtype.val :=
    ⟨p.map e.toHom,qb8 _ e.injective hp,Walk.length_map _ _,
      Walk.support_map _ _⟩
  refine ⟨q,hq,hl,hs,fun a ha=>?_⟩
  rw [hs,List.mem_map] at ha
  obtain ⟨b,-,rfl⟩:=ha
  exact b.property
theorem qaj7 (s : Set V) {u v : V} {q : G.Walk u v} (hq : q.IsPath)
    (hs : ∀ a∈q.support,a∈s) :
    (q.induce s hs).IsPath∧(q.induce s hs).length=q.length:=by
  have h:=Walk.map_induce q hs
  refine ⟨Walk.IsPath.of_map (f:=(SimpleGraph.Embedding.induce s).toHom) ?_,?_⟩
  · rw [h]
    exact hq
  · exact (Walk.length_map _ _).symm.trans (congrArg Walk.length h)
theorem qy4 {u v : V} (h : G.Reachable u v) : ∃ p : G.Walk u v,p.IsPath :=
  h.exists_isPath
theorem qz1 {u v : V} (w : G.Walk u v) :
    ∃ p : G.Walk u v,p.IsPath∧p.support⊆w.support∧p.length≤ w.length:=by
  classical
  exact ⟨w.bypass,w.bypass_isPath,w.support_bypass_subset_support,
    w.length_bypass_le_length⟩
theorem qo4 [Fintype V] {x y : V} (h : Rt0 G x y) : Rt0 G y x:=by
  obtain ⟨hne,hk⟩:=h
  refine ⟨hne.symm,?_⟩
  rwa [SimpleGraph.edge_comm]
theorem qn4 {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    u∉p.support.tail∧p.support.tail.Nodup:=by
  have h:=hp.support_nodup
  rw [← Walk.cons_tail_support] at h
  exact List.nodup_cons.mp h
theorem qd0 {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    u∉p.support.tail :=
  (qn4 hp).1
theorem qg5 {u v w : V} {p : G.Walk u v} (hw : w∈p.support)
    (hu : w≠u) (hv : w≠v) : w∈p.support.tail.dropLast:=by
  cases p with
  | nil =>
    rw [Walk.support_nil,List.mem_singleton] at hw
    exact absurd hw hu
  | cons h p' =>
    rw [Walk.support_cons,List.mem_cons] at hw
    rw [Walk.support_cons,List.tail_cons]
    rcases hw with rfl|hw
    · exact absurd rfl hu
    · rw [← Walk.dropLast_support_concat,List.mem_append,List.mem_singleton] at hw
      exact hw.resolve_right hv
theorem qa3 {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath) (hpq : ∀ a,a∈p.support→ a∈q.support→ a=v) :
    (p.append q).IsPath∧(p.append q).length=p.length+q.length ∧
      (p.append q).support=p.support ++ q.support.tail:=by
  refine ⟨?_,Walk.length_append p q,Walk.support_append p q⟩
  rw [Walk.isPath_def,Walk.support_append,List.nodup_append']
  refine ⟨hp.support_nodup,(qn4 hq).2,?_⟩
  intro a ha hb
  have hav:=hpq a ha (List.mem_of_mem_tail hb)
  subst hav
  exact qd0 hq hb
theorem qf0 {u v w : V} (h : G.Adj u v) {p : G.Walk v w}
    (hp : p.IsPath) (hu : u∉p.support) :
    (Walk.cons h p).IsPath∧(Walk.cons h p).length=p.length+1 :=
  ⟨(Walk.cons_isPath_iff h p).mpr ⟨hp,hu⟩,Walk.length_cons h p⟩
theorem qn6 {u v w : V} {p : G.Walk u v} (hp : p.IsPath)
    (h : G.Adj v w) (hw : w∉p.support) :
    (p.concat h).IsPath∧(p.concat h).length=p.length+1 :=
  ⟨hp.concat hw h,Walk.length_concat p h⟩
theorem qn1 {x y : V} {p q : G.Walk x y} (hp : p.IsPath) (hq : q.IsPath)
    (hint : ∀ v,v∈p.support→ v∈q.support→ v=x∨v=y)
    (hlen : 3≤ p.length+q.length) :
    (p.append q.reverse).IsCycle∧p.length+q.length∈G.cycleLengths:=by
  have hc : (p.append q.reverse).IsCycle:=by
    refine hp.isCycle_append hq.reverse ?_ ?_
    · intro v hv1 hv2
      have hv2' : v∈q.support:=by
        have h:=List.mem_of_mem_tail hv2
        rwa [Walk.support_reverse,List.mem_reverse] at h
      rcases hint v (List.mem_of_mem_tail hv1) hv2' with rfl|rfl
      · exact qd0 hp hv1
      · exact qd0 hq.reverse hv2
    · rw [Walk.length_reverse]
      omega
  refine ⟨hc,?_⟩
  have h:=qf7 hc
  rwa [Walk.length_append,Walk.length_reverse] at h
theorem qah4 {x y : V} {p q : G.Walk x y} (hp : p.IsPath)
    (hq : q.IsPath) (hd : List.Disjoint p.support.tail.dropLast q.support.tail.dropLast)
    (hlen : 3≤ p.length+q.length) :
    (p.append q.reverse).IsCycle∧p.length+q.length∈G.cycleLengths:=by
  refine qn1 hp hq (fun v hv1 hv2=>?_) hlen
  by_contra hne
  obtain ⟨hx,hy⟩:=not_or.mp hne
  exact hd (qg5 hv1 hx hy) (qg5 hv2 hx hy)
theorem qc4 (hG : Nf0 G) {x y : V} {p q : G.Walk x y} (hp : p.IsPath)
    (hq : q.IsPath) (hint : ∀ v,v∈p.support→ v∈q.support→ v=x∨v=y)
    (hlen : 3≤ p.length+q.length) : ¬ 5∣p.length+q.length :=
  noFive_iff_cycleLengths.mp hG _ (qn1 hp hq hint hlen).2
theorem qq4 {d : ℕ} (hd : d=1∨d=2) (a : ℕ) :
    ∃ i : Fin 5,5∣a+i.val*d:=by
  rcases hd with rfl|rfl
  · exact ⟨⟨(5 - a % 5) % 5,by omega⟩,by dsimp only;omega⟩
  · exact ⟨⟨(5 - a % 5)*3 % 5,by omega⟩,by dsimp only;omega⟩
theorem qai8 {p q d₁ d₂ : ℕ} (hp : 1≤ p) (hq : 1≤ q)
    (hd₁ : d₁=1∨d₁=2) (hd₂ : d₂=1∨d₂=2) :
    ∃ d : ℕ,(d=1∨d=2)∧∀ k : ℕ,k < p+q - 1 →
      ∃ i j : ℕ,i < p∧j < q∧i*d₁+j*d₂=k*d:=by
  rcases hd₁ with rfl|rfl <;> rcases hd₂ with rfl|rfl
  · refine ⟨1,Or.inl rfl,fun k hk=>?_⟩
    by_cases h : k < p
    · exact ⟨k,0,h,hq,by omega⟩
    · exact ⟨p - 1,k - (p - 1),by omega,by omega,by omega⟩
  · by_cases hp1 : p=1
    · subst hp1
      exact ⟨2,Or.inr rfl,fun k hk=>⟨0,k,by omega,by omega,by omega⟩⟩
    · refine ⟨1,Or.inl rfl,fun k hk=>?_⟩
      by_cases h : k / 2 < q
      · exact ⟨k % 2,k / 2,by omega,h,by omega⟩
      · exact ⟨k - 2*(q - 1),q - 1,by omega,by omega,by omega⟩
  · by_cases hq1 : q=1
    · subst hq1
      exact ⟨2,Or.inr rfl,fun k hk=>⟨k,0,by omega,by omega,by omega⟩⟩
    · refine ⟨1,Or.inl rfl,fun k hk=>?_⟩
      by_cases h : k / 2 < p
      · exact ⟨k / 2,k % 2,h,by omega,by omega⟩
      · exact ⟨p - 1,k - 2*(p - 1),by omega,by omega,by omega⟩
  · refine ⟨2,Or.inr rfl,fun k hk=>?_⟩
    by_cases h : k < p
    · exact ⟨k,0,h,hq,by omega⟩
    · exact ⟨p - 1,k - (p - 1),by omega,by omega,by omega⟩
theorem qi9 {p q d₁ d₂ : ℕ} (hp : 1≤ p) (hq : 1≤ q)
    (hd₁ : d₁=1∨d₁=2) (hd₂ : d₂=1∨d₂=2) (a₁ a₂ : ℕ) :
    ∃ a d : ℕ,a₁+a₂≤ a∧(d=1∨d=2) ∧
      ∀ k : Fin (p+q - 1),∃ (i : Fin p) (j : Fin q),
        (a₁+i.val*d₁)+(a₂+j.val*d₂)=a+k.val*d:=by
  obtain ⟨d,hd,h⟩:=qai8 hp hq hd₁ hd₂
  refine ⟨a₁+a₂,d,le_rfl,hd,fun k=>?_⟩
  obtain ⟨i,j,hi,hj,hij⟩:=h k.val k.isLt
  exact ⟨⟨i,hi⟩,⟨j,hj⟩,by dsimp only;omega⟩
theorem qi3 {p q d₁ d₂ : ℕ} (hp : 1≤ p) (hq : 1≤ q) (hpq : 6≤ p+q)
    (hd₁ : d₁=1∨d₁=2) (hd₂ : d₂=1∨d₂=2) (a₁ a₂ b : ℕ) :
    ∃ (i : Fin p) (j : Fin q),5∣(a₁+i.val*d₁)+(a₂+j.val*d₂)+b:=by
  obtain ⟨a,d,-,hd,h⟩:=qi9 hp hq hd₁ hd₂ a₁ a₂
  obtain ⟨k,hk⟩:=qq4 hd (a+b)
  obtain ⟨i,j,hij⟩:=h ⟨k.val,by omega⟩
  refine ⟨i,j,?_⟩
  rw [hij]
  show 5∣a+k.val*d+b
  omega
theorem qk5 {p q d₁ d₂ : ℕ} (hp : 2≤ p) (hq : 2≤ q)
    (hd₁ : d₁=1∨d₁=2) (hd₂ : d₂=1∨d₂=2) (hne : d₁≠d₂)
    (hlarge : 5≤ p+2*q - 2∨5≤ 2*p+q - 2) (a₁ a₂ b : ℕ) :
    ∃ (i : Fin p) (j : Fin q),5∣(a₁+i.val*d₁)+(a₂+j.val*d₂)+b:=by
  have h5 : 5≤ p+q:=by omega
  obtain ⟨k,hk⟩:=qq4 (Or.inl rfl) (a₁+a₂+b)
  have hk5:=k.isLt
  rcases hd₁ with rfl|rfl <;> rcases hd₂ with rfl|rfl
  · exact absurd rfl hne
  · by_cases h : k.val / 2 < q
    · exact ⟨⟨k.val % 2,by omega⟩,⟨k.val / 2,h⟩,by dsimp only;omega⟩
    · exact ⟨⟨k.val - 2*(q - 1),by omega⟩,⟨q - 1,by omega⟩,by dsimp only;omega⟩
  · by_cases h : k.val / 2 < p
    · exact ⟨⟨k.val / 2,h⟩,⟨k.val % 2,by omega⟩,by dsimp only;omega⟩
    · exact ⟨⟨p - 1,by omega⟩,⟨k.val - 2*(p - 1),by omega⟩,by dsimp only;omega⟩
  · exact absurd rfl hne
theorem qg4 {d : ℕ} (hd : d=1∨d=2) (a b : ℕ) :
    Function.Injective (fun i : Fin 3=>(a+i.val*d+b) % 5):=by
  intro i j h
  have h' : (a+i.val*d+b) % 5=(a+j.val*d+b) % 5:=h
  have hi:=i.isLt
  have hj:=j.isLt
  apply Fin.ext
  rcases hd with rfl|rfl <;> omega
theorem qn0 (f g : Fin 3→ ℕ) (b : ℕ)
    (hf : Function.Injective (fun i=>f i % 5))
    (hg : Function.Injective (fun j=>g j % 5)) :
    ∃ i j : Fin 3,5∣f i+g j+b:=by
  have hg' : Function.Injective (fun j=>(5 - (g j+b) % 5) % 5):=by
    intro j j' h
    have h' : (5 - (g j+b) % 5) % 5=(5 - (g j'+b) % 5) % 5:=h
    apply hg
    show g j % 5=g j' % 5
    omega
  have hA : (Finset.univ.image (fun i=>f i % 5)).card=3:=by
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]
  have hB : (Finset.univ.image (fun j=>(5 - (g j+b) % 5) % 5)).card=3:=by
    rw [Finset.card_image_of_injective _ hg',Finset.card_univ,Fintype.card_fin]
  have hsub : Finset.univ.image (fun i=>f i % 5) ∪
      Finset.univ.image (fun j=>(5 - (g j+b) % 5) % 5)⊆Finset.range 5:=by
    intro r hr
    simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hr
    rw [Finset.mem_range]
    rcases hr with ⟨i,rfl⟩|⟨j,rfl⟩ <;> omega
  have hne : (Finset.univ.image (fun i=>f i % 5) ∩
      Finset.univ.image (fun j=>(5 - (g j+b) % 5) % 5)).Nonempty:=by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1:=Finset.card_union_add_card_inter (Finset.univ.image (fun i=>f i % 5))
      (Finset.univ.image (fun j=>(5 - (g j+b) % 5) % 5))
    have h2:=Finset.card_le_card hsub
    rw [h,Finset.card_empty,hA,hB] at h1
    rw [Finset.card_range] at h2
    omega
  obtain ⟨r,hr⟩:=hne
  simp only [Finset.mem_inter,Finset.mem_image,Finset.mem_univ,true_and] at hr
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩:=hr
  exact ⟨i,j,by omega⟩
theorem qt8 (f g : Fin 3→ ℕ)
    (hf : Function.Injective (fun i=>f i % 5))
    (hg : Function.Injective (fun j=>g j % 5)) :
    ∃ i j : Fin 3,5∣f i+g j:=by
  simpa using qn0 f g 0 hf hg
theorem qe0 (hG : Nf0 G) {x y : V}
    {p q a₁ a₂ d₁ d₂ b : ℕ} (hp : 1≤ p) (hq : 1≤ q) (hpq : 6≤ p+q)
    (hd₁ : d₁=1∨d₁=2) (hd₂ : d₂=1∨d₂=2)
    (P : Fin p→ G.Walk x y) (Q : Fin q→ G.Walk x y)
    (hP : ∀ i,(P i).IsPath∧(P i).length=a₁+i.val*d₁)
    (hQ : ∀ j,(Q j).IsPath∧(Q j).length=a₂+j.val*d₂+b)
    (hint : ∀ i j v,v∈(P i).support→ v∈(Q j).support→ v=x∨v=y)
    (hlen : ∀ i j,3≤ (P i).length+(Q j).length) : False:=by
  obtain ⟨i,j,h⟩:=qi3 hp hq hpq hd₁ hd₂ a₁ a₂ b
  apply qc4 hG (hP i).1 (hQ j).1 (hint i j) (hlen i j)
  rw [(hP i).2,(hQ j).2]
  omega
theorem qad2 (hG : Nf0 G) {x y : V}
    {p q a₁ a₂ d₁ d₂ b : ℕ} (hp : 2≤ p) (hq : 2≤ q) (hpq : 5≤ p+q)
    (hd₁ : d₁=1∨d₁=2) (hd₂ : d₂=1∨d₂=2) (hne : d₁≠d₂)
    (P : Fin p→ G.Walk x y) (Q : Fin q→ G.Walk x y)
    (hP : ∀ i,(P i).IsPath∧(P i).length=a₁+i.val*d₁)
    (hQ : ∀ j,(Q j).IsPath∧(Q j).length=a₂+j.val*d₂+b)
    (hint : ∀ i j v,v∈(P i).support→ v∈(Q j).support→ v=x∨v=y)
    (hlen : ∀ i j,3≤ (P i).length+(Q j).length) : False:=by
  obtain ⟨i,j,h⟩ :=
    qk5 hp hq hd₁ hd₂ hne (Or.inl (by omega)) a₁ a₂ b
  apply qc4 hG (hP i).1 (hQ j).1 (hint i j) (hlen i j)
  rw [(hP i).2,(hQ j).2]
  omega
theorem qe4 (hG : Nf0 G) {x y : V}
    (f g : Fin 3→ G.Walk x y) (hf : ∀ i,(f i).IsPath) (hg : ∀ j,(g j).IsPath)
    (hint : ∀ i j v,v∈(f i).support→ v∈(g j).support→ v=x∨v=y)
    (hlen : ∀ i j,3≤ (f i).length+(g j).length)
    (hfi : Function.Injective (fun i=>(f i).length % 5))
    (hgi : Function.Injective (fun j=>(g j).length % 5)) : False:=by
  obtain ⟨i,j,h⟩ :=
    qt8 (fun i=>(f i).length) (fun j=>(g j).length) hfi hgi
  exact qc4 hG (hf i) (hg j) (hint i j) (hlen i j) h
theorem qan6 {x y : V} {q : ℕ} (h : Adm0 G x y q) :
    ∃ a d : ℕ,2≤ a∧(d=1∨d=2)∧∃ P : Fin q→ G.Walk x y,
      ∀ i,(P i).IsPath∧(P i).length=a+i.val*d:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  choose P hP1 hP2 using hP
  exact ⟨a,d,ha,hd,P,fun i=>⟨hP1 i,hP2 i⟩⟩
theorem qg1 {x y : V} {q : ℕ} (h : Adm0 G x y q) :
    Adm0 G y x q:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl⟩:=hP i
  exact ⟨p.reverse,hp.reverse,by rw [Walk.length_reverse,hl]⟩
theorem qc0 {x y : V} {q q' : ℕ} (hq : q'≤ q) (h : Adm0 G x y q) :
    Adm0 G x y q':=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  exact ⟨a,d,ha,hd,fun i=>hP (Fin.castLE hq i)⟩
theorem qj2 {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    {x y : V} {q : ℕ} (h : Adm0 G x y q) : Adm0 H (f x) (f y) q:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl⟩:=hP i
  exact ⟨p.map f,qb8 f hf hp,by rw [Walk.length_map,hl]⟩
theorem qp2 {H : SimpleGraph V} (hle : H≤ G) {x y : V} {q : ℕ}
    (h : Adm0 H x y q) : Adm0 G x y q :=
  qj2 (SimpleGraph.Hom.ofLE hle) (fun _ _ hab=>hab) h
theorem qae8 {x y : V} {q : ℕ} (h : Adm0 G x y q) :
    qal2 G x y q:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  exact ⟨a,d,by omega,hd,hP⟩
end DeanK5
end M0

import Conjectures.ArxivProblems.DeanFive.Part7

/-
Copyright 2026 AkiRA-COM-FP and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Original proof https://github.com/lefttosolve2/open-math-agents/blob/fe4bee13eff805303eeb4f012289d67b732cf65b/proofs/Arxiv.2605.02731.dean_conjecture.variants.five.lean
Original contribution https://github.com/lefttosolve2/open-math-agents/pull/4803
Adapted for the frozen Dean k=5 statement and Mathlib 4.36.
The proof was split into modules. The cycle-length definition is included locally.
-/

section M8
namespace DeanK5
open SimpleGraph
def Ch0 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) (z : Option V) (q : ℕ) : Prop :=
  1≤ q∧Rt0 G x y ∧
  (∃ v : V,v≠x∧v≠y∧z≠some v) ∧
  (∀ v : V,v≠x→ v≠y→ z≠some v→ q+1≤ G.degree v)
def Cb0 (N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) (z : Option V) (q : ℕ),
    q≤ 4→ Fintype.card V+G.edgeFinset.card < N →
    Ch0 G x y z q→ Adm0 G x y q
def Ca0 (q N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (z : Option V),Fintype.card V+G.edgeFinset.card < N →
    Ch0 G x y z q→ Adm0 G x y q
theorem Ca0.mono {q N M : ℕ} (h : Ca0 q N) (hM : M≤ N) : Ca0 q M:=by
  intro V _ _ G _ x y z hlt hH
  exact h V G x y z (by omega) hH
theorem Cb0.toAt {N q : ℕ} (h : Cb0 N) (hq : q≤ 4) : Ca0 q N:=by
  intro V _ _ G _ x y z hlt hH
  exact h V G x y z q hq hlt hH
variable {V W : Type}
theorem qu8 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} {z : Option V} {q : ℕ} (h : Ch0 G x y z q) : Ch0 G y x z q :=
  ⟨h.1,qo4 h.2.1,h.2.2.1.imp fun _ hv=>⟨hv.2.1,hv.1,hv.2.2⟩,
    fun v h1 h2 h3=>h.2.2.2 v h2 h1 h3⟩
namespace Cb
section Generic
variable {G : SimpleGraph V}
theorem qh0 {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (f : W→ V) (hf : Function.Injective f) (hadj : ∀ a b,H.Adj a b→ G.Adj (f a) (f b)) :
    H.edgeFinset.card≤ G.edgeFinset.card:=by
  refine Finset.card_le_card_of_injOn (Sym2.map f) (fun e he=>?_)
    (Sym2.map.injective hf).injOn
  revert he
  refine Sym2.ind (fun a b=>?_) e
  intro he
  simp only [Finset.mem_coe,mem_edgeFinset,mem_edgeSet] at he ⊢
  exact hadj a b he
theorem card_edge_le_of_proj {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (π : V→ W) (h : ∀ a b,H.Adj a b→ ∃ u v,G.Adj u v∧π u=a∧π v=b) :
    H.edgeFinset.card≤ G.edgeFinset.card:=by
  classical
  refine le_trans (Finset.card_le_card fun e he=>?_)
    (Finset.card_image_le (s:=G.edgeFinset) (f:=Sym2.map π))
  revert he
  refine Sym2.ind (fun a b=>?_) e
  intro he
  rw [mem_edgeFinset,mem_edgeSet] at he
  obtain ⟨u,v,huv,rfl,rfl⟩:=h a b he
  exact Finset.mem_image.mpr ⟨s(u,v),by rwa [mem_edgeFinset,mem_edgeSet],rfl⟩
theorem qj6 {H : SimpleGraph W} {v : V} {w : W} [Fintype (G.neighborSet v)]
    [Fintype (H.neighborSet w)] (g : V→ W) (hg : ∀ u,G.Adj v u→ H.Adj w (g u))
    (hinj : ∀ u₁ u₂,G.Adj v u₁→ G.Adj v u₂→ g u₁=g u₂→ u₁=u₂) :
    G.degree v≤ H.degree w:=by
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn g (fun u hu=>?_) (fun u₁ h₁ u₂ h₂ h=>?_)
  · simp only [Finset.mem_coe,mem_neighborFinset] at hu ⊢
    exact hg u hu
  · simp only [Finset.mem_coe,mem_neighborFinset] at h₁ h₂
    exact hinj u₁ u₂ h₁ h₂ h
theorem qo9 [DecidableEq V] (s : Finset V) {u : V} (hu : u∈s)
    (hcl : ∀ w,G.Adj u w→ w∈s) [Fintype (G.neighborSet u)]
    [Fintype ((G.induce (s : Set V)).neighborSet ⟨u,hu⟩)] :
    G.degree u≤ (G.induce (s : Set V)).degree ⟨u,hu⟩ :=
  qj6 (fun w=>if h : w∈s then ⟨w,h⟩ else ⟨u,hu⟩)
    (fun w hw=>by simp only [dite_eq_left (hcl w hw)];exact hw)
    (fun w₁ w₂ h₁ h₂ h=>by
      simp only [dite_eq_left (hcl w₁ h₁),dite_eq_left (hcl w₂ h₂),Subtype.mk.injEq] at h
      exact h)
theorem qs9 {a b v : V} [Fintype (G.neighborSet v)]
    [Fintype ((de0 G a b).neighborSet v)] (hva : v≠a) (hvb : v≠b) :
    G.degree v≤ (de0 G a b).degree v :=
  qj6 id (fun w hw=>by
    simp only [de0,sdiff_adj,edge_adj,id]
    refine ⟨hw,?_⟩
    rintro ⟨⟨h,-⟩|⟨h,-⟩,-⟩
    exacts [hva h,hvb h]) (fun _ _ _ _ h=>h)
theorem qj8 {a b : V} [Fintype G.edgeSet] [Fintype (de0 G a b).edgeSet]
    (h : G.Adj a b) : (de0 G a b).edgeFinset.card < G.edgeFinset.card:=by
  refine Finset.card_lt_card (edgeFinset_ssubset_edgeFinset.mpr
    (lt_of_le_of_ne sdiff_le fun he=>?_))
  have h' : (de0 G a b).Adj a b:=by rw [he];exact h
  simp [de0,edge_adj,h.ne] at h'
theorem qaa6 [Fintype V] [DecidableEq V] {H : SimpleGraph V} (hle : G≤ H)
    {k : ℕ} (h : Kc0 G k) : Kc0 H k:=by
  obtain ⟨hk,hl⟩:=kConn_iff_linked.mp h
  exact kConn_iff_linked.mpr ⟨hk,fun S hS=>(hl S hS).mono_graph hle⟩
theorem card_lt_of_notMem [Fintype V] {s : Finset V} {a : V} (h : a∉s) :
    s.card < Fintype.card V:=by
  rw [← Finset.card_univ]
  exact Finset.card_lt_card ⟨Finset.subset_univ _,fun h'=>h (h' (Finset.mem_univ a))⟩
theorem exists_pull {ι : W→ V} (hι : Function.Injective ι) (z : Option V) :
    ∃ z' : Option W,∀ w,z'=some w↔z=some (ι w):=by
  by_cases h : ∃ w,z=some (ι w)
  · obtain ⟨w₀,hw₀⟩:=h
    refine ⟨some w₀,fun w=>⟨fun h'=>?_,fun h'=>?_⟩⟩
    · rw [Option.some.inj h'] at hw₀
      exact hw₀
    · rw [hw₀,Option.some.injEq] at h'
      rw [hι h']
  · exact ⟨none,fun w=>⟨fun h'=>absurd h' (by simp),fun h'=>absurd ⟨w,h'⟩ h⟩⟩
theorem map_some_iff {o : Option W} {a : W} : o.map some=some (some a)↔o=some a:=by
  cases o <;> simp
theorem qaj1 [Fintype V] [DecidableEq V] (z : Option V) (a b c : V)
    (h : 4 < Fintype.card V) : ∃ v,v≠a∧v≠b∧v≠c∧z≠some v:=by
  have key : ∀ s : Finset V,s.card≤ 4→ ∃ v,v∉s:=fun s hs=>by
    obtain ⟨v,-,hv⟩:=Finset.exists_mem_notMem_of_card_lt_card (s:=s) (t:=Finset.univ)
      (by rw [Finset.card_univ];omega)
    exact ⟨v,hv⟩
  cases z with
  | none =>
    obtain ⟨v,hv⟩:=key {a,b,c} (Finset.card_le_three.trans (by norm_num))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
    exact ⟨v,hv.1,hv.2.1,hv.2.2,by simp⟩
  | some w =>
    obtain ⟨v,hv⟩:=key {a,b,c,w} Finset.card_le_four
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
    exact ⟨v,hv.1,hv.2.1,hv.2.2.1,fun h=>hv.2.2.2 (Option.some.inj h).symm⟩
theorem qr5 {a b u w : V} (h : (G ⊔ edge a b).Adj u w)
    (hn : ¬ (u=a∧w=b∨u=b∧w=a)) : G.Adj u w:=by
  rw [sup_adj,edge_adj] at h
  exact h.resolve_right fun h'=>hn h'.1
theorem exists_adj_ne [Fintype V] [DecidableEq V] (hK : Kc0 G 2) (u b : V) :
    ∃ w,G.Adj u w∧w≠b:=by
  classical
  have h:=qe8 hK u
  rw [← card_neighborFinset_eq_degree] at h
  obtain ⟨w,hw,hwb⟩:=Finset.exists_mem_ne (by omega : 1 < (G.neighborFinset u).card) b
  exact ⟨w,(mem_neighborFinset _ _ _).mp hw,hwb⟩
theorem qr3 [Fintype V] [DecidableEq V] (hK : Kc0 G 2) {w r u : V} {R : Finset V}
    (hr : r∈R) (hu : u∉R) (hrw : r≠w) (huw : u≠w) :
    ∃ c∈R,∃ d,d∉R∧d≠w∧G.Adj c d:=by
  obtain ⟨p,hp⟩:=(kConn_two_iff.mp hK).2 w r (by simp [hrw]) u (by simp [huw])
  obtain ⟨d,hd,h1,h2⟩:=p.exists_boundary_dart (R : Set V) hr hu
  exact ⟨d.fst,h1,d.snd,h2,
    Finset.ne_of_mem_erase (hp _ (p.dart_snd_mem_support_of_mem_darts hd)),d.adj⟩
theorem qal1 (t : Finset V) {u : V} (hu : u∈t) :
    ∃ R⊆t,u∈R∧(∀ a∈R,∀ d,G.Adj a d→ d∈R∨d∉t)∧Lk0 G R:=by
  obtain ⟨R,hRt,huR,hcl,hr⟩:=qg2 (G:=G) t hu
  have hcl' : ∀ a∈R,∀ d,G.Adj a d→ d∈R∨d∉t:=fun a ha d hd=>by
    by_cases hdt : d∈t
    · exact Or.inl (hcl a ha d hdt hd)
    · exact Or.inr hdt
  refine ⟨R,hRt,huR,hcl',qa4 u fun v hv=>?_⟩
  obtain ⟨p,hp⟩:=hr v hv
  exact ⟨p,qb9 (D:=(·∉t)) hcl' p huR fun a ha h=>h (hp a ha)⟩
theorem qe6 [DecidableEq V] {D : Finset V} {t c : V} (hl : Lk0 G D) (hc : c∈D)
    (h : G.Adj t c) : Lk0 G (insert t D):=by
  refine qa4 t fun v hv=>?_
  rcases Finset.mem_insert.mp hv with rfl|hv
  · exact Rc0.refl (Finset.mem_insert_self _ _)
  · exact (Rc0.adj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hc) h).trans
      ((hl c hc v hv).mono (Finset.subset_insert _ _))
theorem adj_of_linked {C : Finset V} {y c : V} (hl : Lk0 G C) (hy : y∈C) (hc : c∈C)
    (hcy : c≠y) : ∃ w∈C,G.Adj y w:=by
  obtain ⟨p,hp⟩:=hl y hy c hc
  cases p with
  | nil=>exact absurd rfl hcy
  | cons h p=>exact ⟨_,hp _ (by simp),h⟩
theorem qah9 {x y : V} {P₁ P₂ : G.Walk x y} (h₁ : P₁.IsPath) (h₂ : P₂.IsPath)
    (hl : 2≤ P₁.length) (hd : P₂.length=P₁.length+1∨P₂.length=P₁.length+2) :
    Adm0 G x y 2:=by
  refine ⟨P₁.length,P₂.length - P₁.length,hl,by omega,fun i=>?_⟩
  rcases qa8 i with rfl|rfl
  · exact ⟨P₁,h₁,by rw [show ((0 : Fin 2) : ℕ)=0 from rfl];omega⟩
  · exact ⟨P₂,h₂,by rw [show ((1 : Fin 2) : ℕ)=1 from rfl];omega⟩
end Generic
section Calls
variable {G : SimpleGraph V}
def qan7 (G : SimpleGraph V) (s : Finset V) (x y : V) (q : ℕ) : Prop :=
  ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
    ∀ i : Fin q,∃ p : G.Walk x y,p.IsPath∧p.length=a+i.val*d∧∀ v∈p.support,v∈s
theorem qm2 {s : Finset V} {x y : V} {q : ℕ} (h : qan7 G s x y q) :
    Adm0 G x y q:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  exact ⟨a,d,ha,hd,fun i=>(hP i).elim fun p hp=>⟨p,hp.1,hp.2.1⟩⟩
theorem qr4 {s : Finset V} {x r y : V} {q : ℕ} (h : qan7 G s x r q) (Q : G.Walk r y)
    (hQ : Q.IsPath) (hQs : ∀ a∈Q.support,a∈s→ a=r) : Adm0 G x y q:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  refine ⟨a+Q.length,d,by omega,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl,hs⟩:=hP i
  obtain ⟨hpath,hlen,-⟩:=qa3 hp hQ fun b hb hb'=>hQs b hb' (hs b hb)
  exact ⟨p.append Q,hpath,by rw [hlen,hl];ring⟩
theorem induce_call {q N : ℕ} (ih : Ca0 q N) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (s : Finset V) {x r : V} (hx : x∈s) (hr : r∈s) (z : Option V) (hq : 1≤ q)
    (hR : Rt0 (G.induce (s : Set V)) ⟨x,hx⟩ ⟨r,hr⟩) (hN : s.card+G.edgeFinset.card < N)
    (hdeg : ∀ u∈s,u≠x→ u≠r→ z≠some u →
      q+1≤ G.degree u∧∀ w,G.Adj u w→ w∈s)
    (hwit : ∃ u∈s,u≠x∧u≠r∧z≠some u) : qan7 G s x r q:=by
  classical
  obtain ⟨z',hz'⟩:=exists_pull (W:=↥(s : Set V)) Subtype.val_injective z
  have hmeas : Fintype.card (s : Set V)+(G.induce (s : Set V)).edgeFinset.card < N:=by
    have h1 : Fintype.card (s : Set V)=s.card:=by simp
    have h2:=qh0 (G:=G) (H:=G.induce (s : Set V)) Subtype.val
      Subtype.val_injective fun _ _ h=>h
    omega
  have hwit' : ∃ u : (s : Set V),u≠⟨x,hx⟩∧u≠⟨r,hr⟩∧z'≠some u:=by
    obtain ⟨u,hu,hux,hur,huz⟩:=hwit
    exact ⟨⟨u,hu⟩,fun h=>hux (congrArg Subtype.val h),fun h=>hur (congrArg Subtype.val h),
      fun h=>huz ((hz' _).mp h)⟩
  have hdeg' : ∀ u : (s : Set V),u≠⟨x,hx⟩→ u≠⟨r,hr⟩→ z'≠some u →
      q+1≤ (G.induce (s : Set V)).degree u:=by
    intro u hux hur huz
    obtain ⟨hd,hcl⟩:=hdeg u.1 u.2 (fun h=>hux (Subtype.ext h)) (fun h=>hur (Subtype.ext h))
      (fun h=>huz ((hz' u).mpr h))
    exact hd.trans (qo9 s u.2 hcl)
  obtain ⟨a,d,ha,hd,hP⟩ :=
    ih _ (G.induce (s : Set V)) ⟨x,hx⟩ ⟨r,hr⟩ z' hmeas ⟨hq,hR,hwit',hdeg'⟩
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl⟩:=hP i
  obtain ⟨p',hp',hl',-,hs⟩:=qd3 (G:=G) (s : Set V) hp
  exact ⟨p',hp',hl'.trans hl,fun v hv=>hs v hv⟩
theorem rooted_adjoin [Fintype V] [DecidableEq V] {A : Finset V} (Z : Finset (A : Set V)) {r : V}
    (hr : r∈A) (hcard : 2≤ A.card) (hA : Lk0 G A)
    (hcut : ∀ w∈A,∀ v∈A.erase w,∃ c∈A.erase w,
      (c=r∨∃ h : c∈A,(⟨c,h⟩ : (A : Set V))∈Z)∧Rc0 G (A.erase w) c v) :
    Rt0 (av0 (G.induce (A : Set V)) Z) none (some ⟨r,hr⟩):=by
  classical
  obtain ⟨g,hg⟩ : ∃ g : V→ Option (A : Set V),∀ w (h : w∈A),g w=some ⟨w,h⟩ :=
    ⟨fun w=>if h : w∈A then some ⟨w,h⟩ else none,fun w h=>dite_eq_left h⟩
  have hproj : ∀ (t : Finset V) (T : Finset (Option (A : Set V))) (u v : V),t⊆A →
      (∀ a∈t,g a∈T)→ Rc0 G t u v →
      Rc0 (av0 (G.induce (A : Set V)) Z ⊔ edge none (some ⟨r,hr⟩)) T (g u) (g v) :=
    fun t T u v htA hT h=>h.proj g (fun a ha b hb hab=>Or.inr (Or.inl (by
      rw [hg a (htA ha),hg b (htA hb)];exact hab))) hT
  have hcA : Fintype.card (A : Set V)=A.card:=by simp
  refine ⟨by simp,kConn_two_iff.mpr ⟨by rw [Fintype.card_option,hcA];omega,fun w=>?_⟩⟩
  cases w with
  | none =>
    refine qa4 (some ⟨r,hr⟩) fun v hv=>?_
    obtain ⟨v,rfl⟩:=Option.ne_none_iff_exists'.mp (Finset.ne_of_mem_erase hv)
    have h:=hproj A (Finset.univ.erase none) r v.1 subset_rfl (fun a ha=>by simp [hg a ha])
      (hA r hr v.1 v.2)
    rwa [hg r hr,hg v.1 v.2] at h
  | some w =>
    refine qa4 none fun v hv=>?_
    cases v with
    | none=>exact Rc0.refl (by simp)
    | some v =>
      have hvw : v.1∈A.erase w.1:=Finset.mem_erase.mpr
        ⟨fun h=>Finset.ne_of_mem_erase hv (congrArg some (Subtype.ext h)),v.2⟩
      obtain ⟨c,hc,hcz,hcv⟩:=hcut w.1 w.2 v.1 hvw
      have hcA:=Finset.mem_of_mem_erase hc
      have hT : ∀ a∈A.erase w.1,g a∈Finset.univ.erase (some w):=fun a ha=>by
        rw [hg a (Finset.mem_of_mem_erase ha)]
        refine Finset.mem_erase.mpr ⟨fun h=>Finset.ne_of_mem_erase ha ?_,Finset.mem_univ _⟩
        exact congrArg Subtype.val (Option.some.inj h)
      have h2:=hproj _ _ c v.1 (Finset.erase_subset _ _) hT hcv
      rw [hg v.1 v.2] at h2
      have hcT:=hT c hc
      rw [hg c hcA] at h2 hcT
      refine Rc0.trans (Rc0.adj (by simp) hcT ?_) h2
      rcases hcz with hcr|⟨h,hcZ⟩
      · exact Or.inr (by simp [edge_adj,hcr])
      · exact Or.inl hcZ
theorem qae0 {q N : ℕ} (ih : Ca0 q N) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (A K : Finset V) {r : V} (hr : r∈A) (z : Option V) (hq : 1≤ q)
    (hKA : ∀ k∈K,k∉A) (hA : Lk0 G A) (hcard : 2≤ A.card)
    (hcut : ∀ w∈A,∀ R⊆A.erase w,R.Nonempty →
      (∀ c∈R,∀ d∈A.erase w,G.Adj c d→ d∈R)→ ∃ c∈R,c=r∨∃ k∈K,G.Adj c k)
    (hN : A.card+1+G.edgeFinset.card < N)
    (hdeg : ∀ u∈A,u≠r→ z≠some u→ q+1≤ G.degree u ∧
      (∀ w,G.Adj u w→ w∈A∨w∈K)∧∀ k₁∈K,∀ k₂∈K,G.Adj u k₁→ G.Adj u k₂→ k₁=k₂)
    (hwit : ∃ u∈A,u≠r∧z≠some u) :
    ∃ a d : ℕ,2≤ a∧(d=1∨d=2)∧∀ i : Fin q,∃ k∈K,∃ p : G.Walk k r,
      p.IsPath∧p.length=a+i.val*d∧∀ v∈p.support.tail,v∈A:=by
  classical
  obtain ⟨Z,hZ⟩ : ∃ Z : Finset (A : Set V),∀ a,a∈Z↔∃ k∈K,G.Adj a.1 k :=
    ⟨Finset.univ.filter fun a=>∃ k∈K,G.Adj a.1 k,fun a=>by simp⟩
  obtain ⟨g,hg,hg'⟩ : ∃ g : V→ Option (A : Set V),(∀ w (h : w∈A),g w=some ⟨w,h⟩) ∧
      ∀ w,w∉A→ g w=none :=
    ⟨fun w=>if h : w∈A then some ⟨w,h⟩ else none,fun w h=>dite_eq_left h,fun w h=>dite_eq_right h⟩
  have hroot:=rooted_adjoin (G:=G) Z hr hcard hA fun w hw v hv=>by
    obtain ⟨R,hRs,hvR,hRcl,hRr⟩:=qg2 (G:=G) (A.erase w) hv
    obtain ⟨c,hc,hcz⟩:=hcut w hw R hRs ⟨v,hvR⟩ hRcl
    refine ⟨c,hRs hc,?_,(hRr c hc).symm⟩
    rcases hcz with h|⟨k,hk,hck⟩
    · exact Or.inl h
    · exact Or.inr ⟨Finset.mem_of_mem_erase (hRs hc),(hZ _).mpr ⟨k,hk,hck⟩⟩
  obtain ⟨z',hz'⟩:=exists_pull (W:=↥(A : Set V)) Subtype.val_injective z
  have hmeas : Fintype.card (Option (A : Set V)) +
      (av0 (G.induce (A : Set V)) Z).edgeFinset.card < N:=by
    have h1 : Fintype.card (A : Set V)=A.card:=by simp
    have h2:=card_edge_le_of_proj (G:=G) (H:=av0 (G.induce (A : Set V)) Z) g
      fun a b hab=>by
        cases a with
        | none =>
          cases b with
          | none=>exact absurd hab adjoin_not_adj_none
          | some b =>
            obtain ⟨k,hk,hbk⟩:=(hZ b).mp hab
            exact ⟨k,b.1,hbk.symm,hg' k (hKA k hk),hg b.1 b.2⟩
        | some a =>
          cases b with
          | none =>
            obtain ⟨k,hk,hak⟩:=(hZ a).mp hab
            exact ⟨a.1,k,hak,hg a.1 a.2,hg' k (hKA k hk)⟩
          | some b=>exact ⟨a.1,b.1,hab,hg a.1 a.2,hg b.1 b.2⟩
    rw [Fintype.card_option,h1]
    omega
  have hwit' : ∃ o : Option (A : Set V),o≠none∧o≠some ⟨r,hr⟩∧z'.map some≠some o:=by
    obtain ⟨u,hu,hur,huz⟩:=hwit
    exact ⟨some ⟨u,hu⟩,by simp,fun h=>hur (by simpa using h),
      fun h=>huz ((hz' _).mp (map_some_iff.mp h))⟩
  have hdeg' : ∀ o : Option (A : Set V),o≠none→ o≠some ⟨r,hr⟩→ z'.map some≠some o →
      q+1≤ (av0 (G.induce (A : Set V)) Z).degree o:=by
    intro o hon hor hoz
    cases o with
    | none=>exact absurd rfl hon
    | some u =>
      obtain ⟨hd,hcl,huniq⟩:=hdeg u.1 u.2 (fun h=>hor (congrArg some (Subtype.ext h)))
        fun h=>hoz (map_some_iff.mpr ((hz' u).mpr h))
      refine hd.trans (qj6 g (fun w hw=>?_) fun w₁ w₂ h₁ h₂ h=>?_)
      · by_cases hwA : w∈A
        · rw [hg w hwA]
          exact hw
        · rw [hg' w hwA]
          exact (hZ u).mpr ⟨w,(hcl w hw).resolve_left hwA,hw⟩
      · by_cases h₁A : w₁∈A <;> by_cases h₂A : w₂∈A
        · rw [hg _ h₁A,hg _ h₂A] at h
          simpa using h
        · rw [hg _ h₁A,hg' _ h₂A] at h
          exact absurd h (by simp)
        · rw [hg' _ h₁A,hg _ h₂A] at h
          exact absurd h (by simp)
        · exact huniq w₁ ((hcl w₁ h₁).resolve_left h₁A) w₂ ((hcl w₂ h₂).resolve_left h₂A) h₁ h₂
  obtain ⟨a,d,ha,hd,hP⟩:=ih _ (av0 (G.induce (A : Set V)) Z) none
    (some ⟨r,hr⟩) (z'.map some) hmeas ⟨hq,hroot,hwit',hdeg'⟩
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl⟩:=hP i
  obtain ⟨c,hc,m,hm,hml,-⟩:=qf4 hp
  obtain ⟨k,hk,hck⟩:=(hZ c).mp hc
  obtain ⟨m',hm',hml',-,hms⟩:=qd3 (G:=G) (A : Set V) hm
  refine ⟨k,hk,Walk.cons hck.symm m',
    (Walk.cons_isPath_iff _ _).mpr ⟨hm',fun h=>hKA k hk (hms k h)⟩,?_,fun v hv=>?_⟩
  · rw [Walk.length_cons,hml',← hml,hl]
  · rw [Walk.support_cons,List.tail_cons] at hv
    exact hms v hv
theorem qq1 [Fintype V] [DecidableEq V] (hK : Kc0 G 2) {R : Finset V} {x v : V}
    (hxv : x≠v) (hxR : x∉R) (hvR : v∉R)
    (hcl : ∀ c∈R,∀ w,G.Adj c w→ w∈R∨w=x∨w=v) (hc : 2 < Rᶜ.card) :
    Rt0 (G.induce ((Rᶜ : Finset V) : Set V)) ⟨x,Finset.mem_compl.mpr hxR⟩
      ⟨v,Finset.mem_compl.mpr hvR⟩:=by
  obtain ⟨-,hl⟩:=kConn_two_iff.mp hK
  refine qb4 hxv hc (fun w hw=>?_) _ _
  obtain ⟨ρ,hρR,hρw,hρxv⟩ : ∃ ρ,ρ∉R∧ρ≠w∧(ρ=x∨ρ=v):=by
    by_cases h : w=x
    · exact ⟨v,hvR,fun h'=>hxv (h ▸ h').symm,Or.inr rfl⟩
    · exact ⟨x,hxR,Ne.symm h,Or.inl rfl⟩
  have hedge : ∀ b,(b=x∨b=v)→ ρ=b∨(G ⊔ edge x v).Adj ρ b:=fun b hb=>by
    by_cases h : ρ=b
    · exact Or.inl h
    · refine Or.inr (Or.inr ?_)
      rw [edge_adj]
      refine ⟨?_,h⟩
      rcases hρxv with h1|h1 <;> rcases hb with h2|h2
      · exact absurd (h1.trans h2.symm) h
      · exact Or.inl ⟨h1,h2⟩
      · exact Or.inr ⟨h1,h2⟩
      · exact absurd (h1.trans h2.symm) h
  intro u hu u' hu'
  have hm : ∀ a,a∈Rᶜ.erase w→ a∈Finset.univ.erase w:=fun a ha =>
    Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase ha,Finset.mem_univ a⟩
  have h:=(hl w u (hm u hu) u' (hm u' hu')).proj (H:=G ⊔ edge x v) (t:=Rᶜ.erase w)
    (fun a=>if a∈R then ρ else a) (fun a _ b _ hab=>?_) (fun a ha=>?_)
  · have hu1 : u∉R:=Finset.mem_compl.mp (Finset.mem_of_mem_erase hu)
    have hu2 : u'∉R:=Finset.mem_compl.mp (Finset.mem_of_mem_erase hu')
    simp only [ite_eq_right hu1,ite_eq_right hu2] at h
    exact h
  · by_cases haR : a∈R <;> by_cases hbR : b∈R
    · left
      simp [haR,hbR]
    · rw [ite_eq_left haR,ite_eq_right hbR]
      exact hedge b ((hcl a haR b hab).resolve_left hbR)
    · rw [ite_eq_right haR,ite_eq_left hbR]
      exact (hedge a ((hcl b hbR a hab.symm).resolve_left haR)).imp Eq.symm fun h=>h.symm
    · rw [ite_eq_right haR,ite_eq_right hbR]
      exact Or.inr (Or.inl hab)
  · split_ifs with h'
    · exact Finset.mem_erase.mpr ⟨hρw,Finset.mem_compl.mpr hρR⟩
    · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase ha,Finset.mem_compl.mpr h'⟩
end Calls
section Normalise
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
  {z : Option V} {q : ℕ}
theorem qq3 (ih : Ca0 q (Fintype.card V+G.edgeFinset.card))
    (hH : Ch0 G x y z q) (hf : ¬ Adm0 G x y q) : ¬ G.Adj x y:=by
  intro hxy
  classical
  have hlt:=qj8 (G:=G) hxy
  exact hf (qp2 (show de0 G x y≤ G from sdiff_le)
    (ih V (de0 G x y) x y z (by omega) ⟨hH.1,rooted_delEdge_iff.mpr hH.2.1,hH.2.2.1,
      fun v h1 h2 h3=>(hH.2.2.2 v h1 h2 h3).trans (qs9 h1 h2)⟩))
theorem qal7 {N : ℕ} (ih : Ca0 q N) (hq : 1≤ q) {b : V} {Cx Cy : Finset V}
    (hdeg : ∀ v,v≠x→ v≠y→ z≠some v→ q+1≤ G.degree v)
    (hxC : x∈Cx) (hyC : y∈Cy) (hbCy : b∉Cy) (hdisj : Disjoint Cx Cy)
    (hclx : ∀ c∈Cx,∀ w,G.Adj c w→ w∈Cx∨w=b)
    (hcly : ∀ c∈Cy,∀ w,G.Adj c w→ w∈Cy∨w=b) (hly : Lk0 G Cy)
    (hconn : G.Connected)
    (hrx : ∀ h₁ h₂,Rt0 (G.induce ((insert b Cx : Finset V) : Set V)) ⟨x,h₁⟩ ⟨b,h₂⟩)
    (hN : (insert b Cx).card+G.edgeFinset.card < N) {v : V} (hv : v∈Cx) (hvx : v≠x)
    (hvb : v≠b) (hvz : z≠some v) : Adm0 G x y q:=by
  have hxs : x∈insert b Cx:=Finset.mem_insert_of_mem hxC
  have hbs : b∈insert b Cx:=Finset.mem_insert_self b Cx
  have hdeg' : ∀ u∈insert b Cx,u≠x→ u≠b→ z≠some u →
      q+1≤ G.degree u∧∀ w,G.Adj u w→ w∈insert b Cx:=fun u hu hux hub huz=>by
    have huC:=(Finset.mem_insert.mp hu).resolve_left hub
    refine ⟨hdeg u hux (fun h=>Finset.disjoint_left.mp hdisj huC (h ▸ hyC)) huz,
      fun w hw=>?_⟩
    rcases hclx u huC w hw with h|h
    · exact Finset.mem_insert_of_mem h
    · exact h ▸ hbs
  have hA:=induce_call ih (insert b Cx) hxs hbs z hq (hrx hxs hbs) hN hdeg'
    ⟨v,Finset.mem_insert_of_mem hv,hvx,hvb,hvz⟩
  obtain ⟨c,hc,b',hb',hcb⟩:=ql8 hconn ⟨y,hyC⟩
    ⟨b,Finset.mem_singleton_self b⟩ (Finset.disjoint_singleton_right.mpr hbCy)
    fun c hc w hw=>(hcly c hc w hw).imp_right Finset.mem_singleton.mpr
  rw [Finset.mem_singleton.mp hb'] at hcb
  obtain ⟨p,hp⟩:=qe6 hly hc hcb.symm b (Finset.mem_insert_self _ _) y
    (Finset.mem_insert_of_mem hyC)
  refine qr4 hA p.bypass p.bypass_isPath fun a ha has=>?_
  rcases Finset.mem_insert.mp (hp a (p.support_bypass_subset_support ha)) with h|h
  · exact h
  · rcases Finset.mem_insert.mp has with h'|h'
    · exact h'
    · exact absurd h (Finset.disjoint_left.mp hdisj h')
theorem qaf4 (ih : Ca0 q (Fintype.card V+G.edgeFinset.card))
    (hH : Ch0 G x y z q) (hf : ¬ Adm0 G x y q) (h5 : 5≤ Fintype.card V) :
    Kc0 G 2:=by
  by_contra h2
  obtain ⟨b,hb⟩:=qh7 (by omega) h2
  obtain ⟨hbx,hby,Cx,Cy,hxC,hyC,hbCx,hbCy,hdisj,hcov,hclx,hcly,hlx,hly,hrx,hry⟩ :=
    qm4 hH.2.1 hb
  obtain ⟨v,hvx,hvy,hvb,hvz⟩:=qaj1 z x y b (by omega)
  have hconn:=qu9 hH.2.1
  have hyx : y∉insert b Cx:=by
    rw [Finset.mem_insert,not_or]
    exact ⟨Ne.symm hby,fun h=>Finset.disjoint_left.mp hdisj h hyC⟩
  have hxy : x∉insert b Cy:=by
    rw [Finset.mem_insert,not_or]
    exact ⟨Ne.symm hbx,fun h=>Finset.disjoint_right.mp hdisj h hxC⟩
  have h1:=card_lt_of_notMem hyx
  have h2:=card_lt_of_notMem hxy
  rcases hcov v hvb with hv|hv
  · exact hf (qal7 ih hH.1 hH.2.2.2 hxC hyC hbCy hdisj hclx hcly hly hconn
      (hrx.resolve_left fun h=>hvx (Finset.mem_singleton.mp (h ▸ hv))) (by omega) hv hvx hvb
      hvz)
  · exact hf (qg1 (qal7 ih hH.1 (fun u h1 h2 h3=>hH.2.2.2 u h2 h1 h3) hyC hxC
      hbCx hdisj.symm hcly hclx hlx hconn
      (fun h₁ h₂=>qo4
        ((hry.resolve_left fun h=>hvy (Finset.mem_singleton.mp (h ▸ hv))) h₂ h₁))
      (by omega) hv hvy hvb hvz))
end Normalise
theorem qan0 {q N : ℕ} (ih : Ca0 q N) (hq : 1≤ q) (n : ℕ) :
    ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (x e y : W),Fintype.card W≤ n→ Fintype.card W+H.edgeFinset.card < N →
      Rt0 H x e→ y≠x→ y≠e→ ¬ H.Adj x y →
      (∀ v,v≠x→ v≠y→ v≠e→ q+1≤ H.degree v) →
      (∃ v,v≠x∧v≠y∧v≠e)→ Adm0 H x y q:=by
  induction n with
  | zero =>
    intro W _ _ H _ x e y hc
    exact absurd (Fintype.card_pos_iff.mpr ⟨x⟩) (by omega)
  | succ n ihn =>
    intro W _ _ H _ x e y hc hN hR hyx hye hxy hdeg hwit
    classical
    by_cases hRy : Rt0 H x y
    · exact ih W H x y (some e) hN ⟨hq,hRy,
        hwit.imp fun v ⟨h1,h2,h3⟩=>⟨h1,h2,fun h=>h3 (Option.some.inj h).symm⟩,
        fun v h1 h2 h3=>hdeg v h1 h2 fun h=>h3 (h ▸ rfl)⟩
    obtain ⟨c,hc'⟩:=qh7 hR.2.1 fun h=>hRy ⟨hyx.symm,h⟩
    have hcH : qar6 H c:=by
      obtain ⟨u,v,hu,hv,hp⟩:=hc'
      exact ⟨u,v,hu,hv,fun p=>by simpa using hp (p.mapLe le_sup_left)⟩
    obtain ⟨hcx,hce,Cx,Ce,hxC,heC,hcCx,hcCe,hdisj,hcov,hclx,-,hlx,hle,hrx,-⟩ :=
      qm4 hR hcH
    have hsub : ∀ C : Finset W,c∉C→ C⊆Finset.univ.erase c:=fun C hC b hb =>
      Finset.mem_erase.mpr ⟨fun h=>hC (h ▸ hb),Finset.mem_univ b⟩
    have hyCe : y∉Ce:=by
      intro hy
      obtain ⟨u,v,hu,hv,hp⟩:=hc'
      have hto : ∀ a,a≠c→ Rc0 (H ⊔ edge x y) (Finset.univ.erase c) a x:=fun a ha=>by
        rcases hcov a ha with h|h
        · exact ((hlx a h x hxC).mono (hsub _ hcCx)).mono_graph le_sup_left
        · refine (((hle a h y hy).mono (hsub _ hcCe)).mono_graph le_sup_left).trans ?_
          exact Rc0.adj (hsub _ hcCe hy) (hsub _ hcCx hxC) (Or.inr (by simp [edge_adj,hyx]))
      obtain ⟨p,hp'⟩:=(hto u hu).trans (hto v hv).symm
      exact Finset.notMem_erase c _ (hp' c (hp p))
    have heCx : e∉Cx:=fun h=>Finset.disjoint_left.mp hdisj h heC
    have hes : e∉insert c Cx:=by simp [Ne.symm hce,heCx]
    have hscard:=card_lt_of_notMem hes
    have hcs : c∈insert c Cx:=Finset.mem_insert_self c Cx
    have hxs : x∈insert c Cx:=Finset.mem_insert_of_mem hxC
    have hcl : ∀ u∈insert c Cx,u≠c→ ∀ w,H.Adj u w→ w∈insert c Cx :=
      fun u hu huc w hw=>by
        rcases hclx u ((Finset.mem_insert.mp hu).resolve_left huc) w hw with h|h
        · exact Finset.mem_insert_of_mem h
        · exact h ▸ hcs
    have hdC : ∀ u∈insert c Cx,u≠c→ u≠e:=fun u hu huc h =>
      heCx (h ▸ (Finset.mem_insert.mp hu).resolve_left huc)
    have hmeas : (insert c Cx).card+H.edgeFinset.card < N:=by omega
    by_cases hyc : y=c
    · subst hyc
      obtain ⟨w,hw,hwe⟩:=exists_adj_ne hR.2 x e
      have hxw : H.Adj x w:=qr5 hw (by rintro (⟨-,h⟩|⟨h,-⟩);exacts [hwe h,hR.1 h])
      have hwy : w≠y:=fun h=>hxy (h ▸ hxw)
      have hwC : w∈Cx:=(hclx x hxC w hxw).resolve_right hwy
      have hrx':=hrx.resolve_left fun h=>H.ne_of_adj hxw
        (Finset.mem_singleton.mp (h ▸ hwC)).symm
      exact qm2 (induce_call ih (insert y Cx) hxs hcs none hq (hrx' hxs hcs) hmeas
        (fun u hu hux huy _=>⟨hdeg u hux huy (hdC u hu huy),hcl u hu huy⟩)
        ⟨w,Finset.mem_insert_of_mem hwC,(H.ne_of_adj hxw).symm,hwy,by simp⟩)
    · have hyC : y∈Cx:=(hcov y hyc).resolve_right hyCe
      have hys : y∈insert c Cx:=Finset.mem_insert_of_mem hyC
      obtain ⟨w,hw,hwc⟩:=exists_adj_ne hR.2 y c
      have hyw : H.Adj y w:=qr5 hw (by rintro (⟨h,-⟩|⟨h,-⟩);exacts [hyx h,hye h])
      have hwC : w∈Cx:=(hclx y hyC w hyw).resolve_right hwc
      have hrx':=hrx.resolve_left fun h=>hyx (Finset.mem_singleton.mp (h ▸ hyC))
      have h1 : Fintype.card ((insert c Cx : Finset W) : Set W)=(insert c Cx).card:=by
        simp
      have h2:=qh0 (G:=H)
        (H:=H.induce ((insert c Cx : Finset W) : Set W)) Subtype.val
        Subtype.val_injective fun _ _ h=>h
      have hA:=ihn _ (H.induce ((insert c Cx : Finset W) : Set W)) ⟨x,hxs⟩ ⟨c,hcs⟩ ⟨y,hys⟩
        (by omega) (by omega)
        (hrx' hxs hcs) (fun h=>hyx (congrArg Subtype.val h))
        (fun h=>hyc (congrArg Subtype.val h)) hxy
        (fun v hvx hvy hvc=>(hdeg v.1 (fun h=>hvx (Subtype.ext h))
          (fun h=>hvy (Subtype.ext h)) (hdC v.1 v.2 fun h=>hvc (Subtype.ext h))).trans
          (qo9 _ v.2 (hcl v.1 v.2 fun h=>hvc (Subtype.ext h))))
        ⟨⟨w,Finset.mem_insert_of_mem hwC⟩,
          fun h=>hxy (by
            have h' : w=x:=congrArg Subtype.val h
            rw [h'] at hyw
            exact hyw.symm),
          fun h=>H.ne_of_adj hyw (congrArg Subtype.val h).symm,
          fun h=>hwc (congrArg Subtype.val h)⟩
      exact qj2 (Embedding.induce (G:=H) _).toHom
        (Embedding.induce (G:=H) _).injective hA
section Normalise2
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
  {z : Option V} {q : ℕ}
theorem qh4 (ih : Ca0 q (Fintype.card V+G.edgeFinset.card))
    (hH : Ch0 G x y z q) (hf : ¬ Adm0 G x y q) (hK : Kc0 G 2) (hxy : ¬ G.Adj x y)
    {zv : V} (hz : z=some zv) (hzx : zv≠x) (hzy : zv≠y) : ¬ G.Adj x zv:=by
  intro hxz
  classical
  have hR : Rt0 (de0 G x zv) x zv :=
    rooted_delEdge_iff.mpr ⟨hzx.symm,qaa6 le_sup_left hK⟩
  have hlt:=qj8 (G:=G) hxz
  have hdeg : ∀ v,v≠x→ v≠y→ v≠zv→ q+1≤ (de0 G x zv).degree v :=
    fun v h1 h2 h3=>(hH.2.2.2 v h1 h2 (by rw [hz];exact fun h=>h3 (Option.some.inj h).symm)).trans
      (qs9 h1 h3)
  have hwit : ∃ v,v≠x∧v≠y∧v≠zv:=by
    obtain ⟨v,h1,h2,h3⟩:=hH.2.2.1
    exact ⟨v,h1,h2,fun h=>h3 (by rw [hz,h])⟩
  exact hf (qp2 (show de0 G x zv≤ G from sdiff_le)
    (qan0 ih hH.1 _ V (de0 G x zv) x zv y le_rfl (by omega) hR hH.2.1.1.symm
      hzy.symm (fun h=>hxy ((show de0 G x zv≤ G from sdiff_le) h)) hdeg hwit))
end Normalise2
section Routes
variable {G : SimpleGraph V} {x y : V}
theorem qar2 [Fintype V] [DecidableEq V] (hK : Kc0 G 2) (hne : x≠y)
    (hxy : ¬ G.Adj x y) {a b : V} (ha : G.Adj x a) (hb : G.Adj x b) (hab : G.Adj a b) : Adm0 G x y 2:=by
  obtain ⟨p,hp⟩:=(kConn_two_iff.mp hK).2 x y (by simp [hne.symm]) a
    (by simp [(G.ne_of_adj ha).symm])
  obtain ⟨r,hr,Q,hQs,hQS,hQp⟩ :=
    qe9 (fun t=>t=a∨t=b) p.bypass (Or.inl rfl)
  have hQ:=hQp p.bypass_isPath
  have hxQ : x∉Q.support:=fun h =>
    Finset.notMem_erase x _ (hp x (p.support_bypass_subset_support (hQs x h)))
  have hxr : G.Adj x r:=by rcases hr with h|h <;> rw [h] <;> assumption
  obtain ⟨s,hxs,hsr,hsQ⟩ : ∃ s,G.Adj x s∧G.Adj s r∧s∉Q.support:=by
    rcases hr with h|h
    · exact ⟨b,hb,by rw [h];exact hab.symm,
        fun h'=>G.ne_of_adj hab ((hQS b h' (Or.inr rfl)).trans h).symm⟩
    · exact ⟨a,ha,by rw [h];exact hab,
        fun h'=>G.ne_of_adj hab ((hQS a h' (Or.inl rfl)).trans h)⟩
  have hl:=qd2 Q fun h=>hxy (by rw [h];exact hxr)
  refine qah9 (P₁:=Walk.cons hxr Q.reverse)
    (P₂:=Walk.cons hxs (Walk.cons hsr Q.reverse)) ?_ ?_ (by simp;omega) (Or.inl (by simp))
  · exact (Walk.cons_isPath_iff _ _).mpr ⟨hQ.reverse,by simpa using hxQ⟩
  · refine (Walk.cons_isPath_iff _ _).mpr
      ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hQ.reverse,by simpa using hsQ⟩,?_⟩
    simp [hxQ,G.ne_of_adj hxs]
theorem qal5 {t t' v c : V} {P : G.Walk c y} (hP : P.IsPath) (hxt : G.Adj x t)
    (hxt' : G.Adj x t') (hvt : G.Adj v t) (hvt' : G.Adj v t') (htc : G.Adj t c) (htt' : t≠t')
    (hvx : v≠x) (hout : ∀ a∈P.support,a≠x∧a≠t∧a≠t'∧a≠v) :
    Adm0 G x y 2:=by
  have hx : x∉P.support:=fun h=>(hout x h).1 rfl
  have ht : t∉P.support:=fun h=>(hout t h).2.1 rfl
  have ht' : t'∉P.support:=fun h=>(hout t' h).2.2.1 rfl
  have hv : v∉P.support:=fun h=>(hout v h).2.2.2 rfl
  have h1:=G.ne_of_adj hxt
  have h2:=G.ne_of_adj hxt'
  have h3:=G.ne_of_adj hvt
  have h4:=G.ne_of_adj hvt'
  refine qah9 (P₁:=Walk.cons hxt (Walk.cons htc P))
    (P₂:=Walk.cons hxt' (Walk.cons hvt'.symm (Walk.cons hvt (Walk.cons htc P)))) ?_ ?_
    (by simp) (Or.inr (by simp only [Walk.length_cons]))
  · simp [Walk.cons_isPath_iff,hP,hx,ht,h1]
  · simp [Walk.cons_isPath_iff,hP,hx,ht,ht',hv,h1,h2,h3,h4.symm,htt'.symm,hvx.symm]
end Routes
section Small2
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
  {z : Option V}
theorem qar8 (ih : Ca0 2 (Fintype.card V+G.edgeFinset.card)) (hH : Ch0 G x y z 2)
    (hK : Kc0 G 2) (hxy : ¬ G.Adj x y)
    (hz : ∀ zv,z=some zv→ zv≠x→ zv≠y→ ¬ G.Adj x zv) {v t₁ t₂ : V} (hvx : v≠x)
    (hvy : v≠y) (h₁ : G.Adj x t₁) (h₂ : G.Adj x t₂) (h₁₂ : t₁≠t₂) (hv₁ : G.Adj v t₁)
    (hv₂ : G.Adj v t₂) : Adm0 G x y 2:=by
  have hyt : ∀ t,G.Adj x t→ y≠t:=fun t ht h=>hxy (by rw [h];exact ht)
  have hyB : y∈({x,t₁,t₂,v} : Finset V)ᶜ:=by
    simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨hH.2.1.1.symm,hyt t₁ h₁,hyt t₂ h₂,hvy.symm⟩
  obtain ⟨R,hRB,hyR,hRcl,hRl⟩:=qal1 (G:=G) _ hyB
  have hnot : ∀ b,(b=x∨b=t₁∨b=t₂∨b=v)→ b∉R:=fun b hb h=>by
    have:=Finset.mem_compl.mp (hRB h)
    simp only [Finset.mem_insert,Finset.mem_singleton] at this
    exact this hb
  have hout : ∀ c∈R,∀ w,G.Adj c w→ w∈R∨w=x∨w=t₁∨w=t₂∨w=v :=
    fun c hc w hw=>by
      rcases hRcl c hc w hw with h|h
      · exact Or.inl h
      · simp only [Finset.mem_compl,not_not,Finset.mem_insert,Finset.mem_singleton] at h
        exact Or.inr h
  have hpath : ∀ c∈R,∃ P : G.Walk c y,P.IsPath∧∀ a∈P.support,a∈R:=fun c hc=>by
    obtain ⟨p,hp⟩:=hRl c hc y hyR
    exact ⟨p.bypass,p.bypass_isPath,fun a ha=>hp a (p.support_bypass_subset_support ha)⟩
  by_cases hat : ∃ c∈R,G.Adj c t₁∨G.Adj c t₂
  · obtain ⟨c,hc,hct⟩:=hat
    obtain ⟨P,hP,hPR⟩:=hpath c hc
    have hPo : ∀ a∈P.support,a≠x∧a≠t₁∧a≠t₂∧a≠v:=fun a ha =>
      ⟨fun h=>hnot a (Or.inl h) (hPR a ha),fun h=>hnot a (Or.inr (Or.inl h)) (hPR a ha),
        fun h=>hnot a (Or.inr (Or.inr (Or.inl h))) (hPR a ha),
        fun h=>hnot a (Or.inr (Or.inr (Or.inr h))) (hPR a ha)⟩
    rcases hct with h|h
    · exact qal5 hP h₁ h₂ hv₁ hv₂ h.symm h₁₂ hvx hPo
    · exact qal5 hP h₂ h₁ hv₂ hv₁ h.symm h₁₂.symm hvx fun a ha =>
        ⟨(hPo a ha).1,(hPo a ha).2.2.1,(hPo a ha).2.1,(hPo a ha).2.2.2⟩
  replace hat : ∀ c∈R,¬ G.Adj c t₁∧¬ G.Adj c t₂:=fun c hc =>
    not_or.mp fun h=>hat ⟨c,hc,h⟩
  have hcl : ∀ c∈R,∀ w,G.Adj c w→ w∈R∨w=x∨w=v:=fun c hc w hw=>by
    rcases hout c hc w hw with h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd (h ▸ hw) (hat c hc).1
    · exact absurd (h ▸ hw) (hat c hc).2
    · exact Or.inr (Or.inr h)
  have hxR:=hnot x (Or.inl rfl)
  have hvR:=hnot v (Or.inr (Or.inr (Or.inr rfl)))
  have ht₁R:=hnot t₁ (Or.inr (Or.inl rfl))
  have hc3 : 2 < Rᶜ.card:=Finset.two_lt_card_iff.mpr ⟨x,v,t₁,Finset.mem_compl.mpr hxR,
    Finset.mem_compl.mpr hvR,Finset.mem_compl.mpr ht₁R,hvx.symm,G.ne_of_adj h₁,
    G.ne_of_adj hv₁⟩
  have hRc : Rᶜ.card < Fintype.card V:=card_lt_of_notMem (Finset.notMem_compl.mpr hyR)
  have hA:=induce_call ih Rᶜ (Finset.mem_compl.mpr hxR) (Finset.mem_compl.mpr hvR) z
    (by norm_num) (qq1 hK hvx.symm hxR hvR hcl hc3) (by omega)
    (fun u hu hux huv huz=>⟨hH.2.2.2 u hux (fun h=>Finset.mem_compl.mp hu (h ▸ hyR)) huz,
      fun w hw=>Finset.mem_compl.mpr fun hwR=>by
        rcases hcl w hwR u hw.symm with h|h|h
        · exact Finset.mem_compl.mp hu h
        · exact hux h
        · exact huv h⟩)
    ⟨t₁,Finset.mem_compl.mpr ht₁R,(G.ne_of_adj h₁).symm,(G.ne_of_adj hv₁).symm,
      fun h=>hz t₁ h (G.ne_of_adj h₁).symm (hyt t₁ h₁).symm h₁⟩
  obtain ⟨c,hc,d,hdR,hdx,hcd⟩ :=
    qr3 hK hyR ht₁R hH.2.1.1.symm (G.ne_of_adj h₁).symm
  have hdv : d=v:=((hcl c hc d hcd).resolve_left hdR).resolve_left hdx
  rw [hdv] at hcd
  obtain ⟨P,hP,hPR⟩:=hpath c hc
  refine qr4 hA (Walk.cons hcd.symm P)
    ((Walk.cons_isPath_iff _ _).mpr ⟨hP,fun h=>hvR (hPR v h)⟩) fun a ha has=>?_
  rw [Walk.support_cons,List.mem_cons] at ha
  rcases ha with h|h
  · exact h
  · exact absurd (hPR a h) (Finset.mem_compl.mp has)
theorem qaq0 (hH : Ch0 G x y z 2) (h4 : Fintype.card V=4) : Adm0 G x y 2:=by
  obtain ⟨-,⟨hne,hK⟩,⟨u,hux,huy,huz⟩,hdeg⟩:=hH
  have hall : ∀ w,w≠u→ G.Adj u w:=by
    have he : G.neighborFinset u=Finset.univ.erase u:=Finset.eq_of_subset_of_card_le
      (fun w hw=>Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((mem_neighborFinset _ _ _).mp hw)).symm,Finset.mem_univ w⟩)
      (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u),Finset.card_univ,h4,
          card_neighborFinset_eq_degree]
        have:=hdeg u hux huy huz
        omega)
    intro w hw
    rw [← mem_neighborFinset,he]
    exact Finset.mem_erase.mpr ⟨hw,Finset.mem_univ w⟩
  obtain ⟨v,-,hv⟩:=Finset.exists_mem_notMem_of_card_lt_card (s:={x,y,u})
    (t:=Finset.univ) (by rw [Finset.card_univ,h4];exact Finset.card_le_three.trans_lt (by norm_num))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
  obtain ⟨hvx,hvy,hvu⟩:=hv
  have huniv : ∀ w,w=x∨w=y∨w=u∨w=v:=by
    have h : ({x,y,u,v} : Finset V)=Finset.univ:=Finset.eq_univ_of_card _ (by
      rw [h4,Finset.card_insert_of_notMem (by simp [hne,Ne.symm hux,Ne.symm hvx]),
        Finset.card_insert_of_notMem (by simp [Ne.symm huy,Ne.symm hvy]),
        Finset.card_pair (Ne.symm hvu)])
    intro w
    have hw:=Finset.mem_univ w
    rw [← h] at hw
    simpa using hw
  obtain ⟨w,hw,hwu⟩:=exists_adj_ne hK v u
  have hvw : G.Adj v w:=qr5 hw (by rintro (⟨h,-⟩|⟨h,-⟩);exacts [hvx h,hvy h])
  have hxu : G.Adj x u:=(hall x (Ne.symm hux)).symm
  have huy' : G.Adj u y:=hall y (Ne.symm huy)
  have huv : G.Adj u v:=hall v hvu
  have hP₁ : (Walk.cons hxu (Walk.cons huy' Walk.nil)).IsPath:=by
    simp [Walk.cons_isPath_iff,hne,Ne.symm hux,huy]
  rcases huniv w with h|h|h|h
  · rw [h] at hvw
    refine qah9 hP₁ (P₂:=Walk.cons hvw.symm (Walk.cons huv.symm (Walk.cons huy' Walk.nil)))
      ?_ (by simp) (Or.inl (by simp))
    simp [Walk.cons_isPath_iff,hne,Ne.symm hux,huy,hvy,hvu,Ne.symm hvx]
  · rw [h] at hvw
    refine qah9 hP₁ (P₂:=Walk.cons hxu (Walk.cons huv (Walk.cons hvw Walk.nil)))
      ?_ (by simp) (Or.inl (by simp))
    simp [Walk.cons_isPath_iff,hne,Ne.symm hux,huy,hvy,Ne.symm hvu,Ne.symm hvx]
  · exact absurd h hwu
  · exact absurd (h ▸ hvw) (G.irrefl)
theorem qao7 (ih : Ca0 2 (Fintype.card V+G.edgeFinset.card)) (hH : Ch0 G x y z 2)
    (hf : ¬ Adm0 G x y 2) (hK : Kc0 G 2) (hxy : ¬ G.Adj x y)
    (hz : ∀ zv,z=some zv→ zv≠x→ zv≠y→ ¬ G.Adj x zv∧¬ G.Adj y zv)
    (hdxy : G.degree x≤ G.degree y) : False:=by
  have hne : x≠y:=hH.2.1.1
  have hdeg3:=hH.2.2.2
  have htri : ∀ a b,G.Adj x a→ G.Adj x b→ ¬ G.Adj a b:=fun a b ha hb hab =>
    hf (qar2 hK hne hxy ha hb hab)
  have hsq : ∀ v t₁ t₂,v≠x→ v≠y→ G.Adj x t₁→ G.Adj x t₂→ G.Adj v t₁→ G.Adj v t₂ →
      t₁=t₂:=fun v t₁ t₂ hvx hvy h₁ h₂ hv₁ hv₂=>by
    by_contra h₁₂
    exact hf (qar8 ih hH hK hxy (fun zv h h' h''=>(hz zv h h' h'').1) hvx hvy h₁ h₂ h₁₂
      hv₁ hv₂)
  obtain ⟨T,hT⟩ : ∃ T : Finset V,T=G.neighborFinset x:=⟨_,rfl⟩
  have hmT : ∀ t,t∈T↔G.Adj x t:=fun t=>by rw [hT,mem_neighborFinset]
  have hTc : T.card=G.degree x:=by rw [hT,card_neighborFinset_eq_degree]
  have hT2 : 2≤ T.card:=by rw [hTc];exact qe8 hK x
  have hxT : x∉T:=fun h=>G.irrefl ((hmT x).mp h)
  have hyT : y∉T:=fun h=>hxy ((hmT y).mp h)
  have hTne : ∀ t∈T,t≠x∧t≠y:=fun t ht =>
    ⟨fun h=>hxT (h ▸ ht),fun h=>hyT (h ▸ ht)⟩
  have hzT : ∀ t∈T,z≠some t:=fun t ht h =>
    (hz t h (hTne t ht).1 (hTne t ht).2).1 ((hmT t).mp ht)
  have hcardT : (insert x T).card=T.card+1:=Finset.card_insert_of_notMem hxT
  have hle:=Finset.card_le_univ (insert x T)
  have hyB : y∈(insert x T)ᶜ:=by
    rw [Finset.mem_compl,Finset.mem_insert,not_or]
    exact ⟨hne.symm,hyT⟩
  obtain ⟨C,hCB,hyC,hCcl,hCl⟩:=qal1 (G:=G) _ hyB
  have hCx : ∀ c∈C,c≠x∧c∉T:=fun c hc=>by
    have:=Finset.mem_compl.mp (hCB hc)
    rw [Finset.mem_insert,not_or] at this
    exact this
  have hCout : ∀ c∈C,∀ w,G.Adj c w→ w∈C∨w∈T:=fun c hc w hw=>by
    rcases hCcl c hc w hw with h|h
    · exact Or.inl h
    · rw [Finset.mem_compl,not_not,Finset.mem_insert] at h
      rcases h with h|h
      · exact absurd ((hmT c).mpr (h ▸ hw).symm) (hCx c hc).2
      · exact Or.inr h
  by_cases hCy : C={y}
  ·
    have hNy : ∀ w,G.Adj y w→ w∈T:=fun w hw=>(hCout y hyC w hw).resolve_left fun h=>by
      rw [hCy,Finset.mem_singleton] at h
      exact G.ne_of_adj hw h.symm
    have hNeq : G.neighborFinset y=T:=Finset.eq_of_subset_of_card_le
      (fun w hw=>hNy w ((mem_neighborFinset _ _ _).mp hw))
      (by rw [hTc,card_neighborFinset_eq_degree];exact hdxy)
    have hTy : ∀ t∈T,G.Adj y t:=fun t ht=>(mem_neighborFinset _ _ _).mp (hNeq ▸ ht)
    obtain ⟨t₀,ht₀⟩ : T.Nonempty:=Finset.card_pos.mp (by omega)
    obtain ⟨u₀,hu₀,hu₀n⟩:=Finset.exists_mem_notMem_of_card_lt_card (s:={x,y})
      (t:=G.neighborFinset t₀) (by
        rw [card_neighborFinset_eq_degree]
        have:=hdeg3 t₀ (hTne t₀ ht₀).1 (hTne t₀ ht₀).2 (hzT t₀ ht₀)
        exact Finset.card_le_two.trans_lt (by omega))
    rw [mem_neighborFinset] at hu₀
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hu₀n
    have hu₀T : u₀∉T:=fun h=>htri t₀ u₀ ((hmT _).mp ht₀) ((hmT _).mp h) hu₀
    obtain ⟨U,hU⟩ : ∃ U : Finset V,U=(insert y (insert x T))ᶜ:=⟨_,rfl⟩
    have hmU : ∀ w,w∈U↔w≠y∧w≠x∧w∉T:=fun w=>by
      rw [hU,Finset.mem_compl,Finset.mem_insert,Finset.mem_insert,not_or,not_or]
    have hu₀U : u₀∈U:=(hmU u₀).mpr ⟨hu₀n.2,hu₀n.1,hu₀T⟩
    have hUT : ∀ w∈U,∀ t,G.Adj w t→ t∈U∨t∈T:=fun w hw t hwt=>by
      by_cases htU : t∈U
      · exact Or.inl htU
      · right
        rw [hmU] at htU hw
        by_contra htT
        by_cases hty : t=y
        · exact hw.2.2 (hNy w (hty ▸ hwt).symm)
        · by_cases htx : t=x
          · exact hw.2.2 ((hmT w).mpr (htx ▸ hwt).symm)
          · exact htU ⟨hty,htx,htT⟩
    obtain ⟨u₁,hu₁U,hu₁z⟩ : ∃ u∈U,z≠some u:=by
      by_contra hno'
      have hno : ∀ u∈U,z=some u:=fun u hu=>by_contra fun h=>hno' ⟨u,hu,h⟩
      have hz₀:=hno u₀ hu₀U
      have hin : ∀ w,G.Adj u₀ w→ w∈T:=fun w hw=>by
        rcases hUT u₀ hu₀U w hw with h|h
        · exact absurd (Option.some.inj ((hno w h).symm.trans hz₀)) (G.ne_of_adj hw).symm
        · exact h
      obtain ⟨w₁,hw₁,w₂,hw₂,h12⟩:=Finset.one_lt_card.mp (by
        rw [card_neighborFinset_eq_degree]
        have:=qe8 hK u₀
        omega : 1 < (G.neighborFinset u₀).card)
      rw [mem_neighborFinset] at hw₁ hw₂
      exact h12 (hsq u₀ w₁ w₂ ((hmU u₀).mp hu₀U).2.1 ((hmU u₀).mp hu₀U).1
        ((hmT _).mp (hin w₁ hw₁)) ((hmT _).mp (hin w₂ hw₂)) hw₁ hw₂)
    obtain ⟨D,hDU,hu₁D,hDcl,hDl⟩:=qal1 (G:=G) U hu₁U
    have hDn : ∀ d∈D,d≠y∧d≠x∧d∉T:=fun d hd=>(hmU d).mp (hDU hd)
    have hDout : ∀ d∈D,∀ w,G.Adj d w→ w∈D∨w∈T:=fun d hd w hw=>by
      rcases hDcl d hd w hw with h|h
      · exact Or.inl h
      · exact Or.inr ((hUT d (hDU hd) w hw).resolve_left h)
    have hxD : x∉D:=fun h=>(hDn x h).2.1 rfl
    have hyD : y∉D:=fun h=>(hDn y h).1 rfl
    obtain ⟨c,hc,t,htD,-,hct⟩:=qr3 hK hu₁D hyD (hDn u₁ hu₁D).2.1 hne.symm
    have htT : t∈T:=(hDout c hc t hct).resolve_left htD
    have hcardU : D.card+2 < Fintype.card V:=by
      have h1 : D.card≤ U.card:=Finset.card_le_card hDU
      have h2 : U.card=Fintype.card V - (insert y (insert x T)).card:=by
        rw [hU,Finset.card_compl]
      have h3 : (insert y (insert x T)).card=T.card+2:=by
        rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert,not_or];exact ⟨hne.symm,hyT⟩),
          hcardT]
      have h4:=Finset.card_le_univ (insert y (insert x T))
      omega
    obtain ⟨a,d,ha,hd,hP⟩:=qae0 ih (insert t D) (T.erase t)
      (Finset.mem_insert_self t D) z (by norm_num)
      (fun k hk hkA=>by
        rcases Finset.mem_insert.mp hkA with h|h
        · exact Finset.ne_of_mem_erase hk h
        · exact (hDn k h).2.2 (Finset.mem_of_mem_erase hk))
      (qe6 hDl hc hct.symm)
      (by rw [Finset.card_insert_of_notMem htD];have:=Finset.card_pos.mpr ⟨u₁,hu₁D⟩;omega)
      (fun w hw R hRs ⟨r,hr⟩ hRcl=>by
        by_cases htR : t∈R
        · exact ⟨t,htR,Or.inl rfl⟩
        have hRD : ∀ a∈R,a∈D:=fun a ha=>by
          rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase (hRs ha)) with h|h
          · exact absurd (h ▸ ha) htR
          · exact h
        have hxw : x≠w:=fun h=>by
          rcases Finset.mem_insert.mp (h ▸ hw) with h'|h'
          · exact hxT (h' ▸ htT)
          · exact hxD h'
        obtain ⟨c₁,hc₁,d₁,hd₁R,hd₁w,hcd₁⟩:=qr3 hK hr (u:=x)
          (fun h=>hxD (hRD x h)) (Finset.ne_of_mem_erase (hRs hr)) hxw
        refine ⟨c₁,hc₁,Or.inr ⟨d₁,?_,hcd₁⟩⟩
        rcases hDout c₁ (hRD c₁ hc₁) d₁ hcd₁ with h|h
        · exact absurd (hRcl c₁ hc₁ d₁ (Finset.mem_erase.mpr ⟨hd₁w,Finset.mem_insert_of_mem h⟩)
            hcd₁) hd₁R
        · refine Finset.mem_erase.mpr ⟨fun h'=>hd₁R (hRcl c₁ hc₁ d₁
            (Finset.mem_erase.mpr ⟨hd₁w,h' ▸ Finset.mem_insert_self t D⟩) hcd₁),h⟩)
      (by rw [Finset.card_insert_of_notMem htD];omega)
      (fun u hu hut huz=>by
        have huD:=(Finset.mem_insert.mp hu).resolve_left hut
        refine ⟨hdeg3 u (hDn u huD).2.1 (hDn u huD).1 huz,fun w hw=>?_,
          fun k₁ hk₁ k₂ hk₂ h₁ h₂=>hsq u k₁ k₂ (hDn u huD).2.1 (hDn u huD).1
            ((hmT _).mp (Finset.mem_of_mem_erase hk₁)) ((hmT _).mp (Finset.mem_of_mem_erase hk₂))
            h₁ h₂⟩
        rcases hDout u huD w hw with h|h
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · by_cases hwt : w=t
          · exact Or.inl (hwt ▸ Finset.mem_insert_self t D)
          · exact Or.inr (Finset.mem_erase.mpr ⟨hwt,h⟩))
      ⟨u₁,Finset.mem_insert_of_mem hu₁D,fun h=>htD (h ▸ hu₁D),hu₁z⟩
    refine hf ⟨a+2,d,by omega,hd,fun i=>?_⟩
    obtain ⟨k,hk,p,hp,hl,hs⟩:=hP i
    have hkT:=Finset.mem_of_mem_erase hk
    have hnot : ∀ b,b=x∨b=y→ b∉p.support:=fun b hb h=>by
      rw [← Walk.cons_tail_support,List.mem_cons] at h
      have hbT : b∉T:=by rcases hb with rfl|rfl <;> assumption
      rcases h with h|h
      · exact hbT (h ▸ hkT)
      · rcases Finset.mem_insert.mp (hs b h) with h'|h'
        · exact hbT (h' ▸ htT)
        · rcases hb with rfl|rfl
          exacts [hxD h',hyD h']
    have hxp : x∉(p.concat (hTy t htT).symm).support:=by
      rw [Walk.support_concat,List.mem_append,List.mem_singleton,not_or]
      exact ⟨hnot x (Or.inl rfl),hne⟩
    exact ⟨Walk.cons ((hmT k).mp hkT) (p.concat (hTy t htT).symm),
      (Walk.cons_isPath_iff _ _).mpr ⟨hp.concat (hnot y (Or.inr rfl)) _,hxp⟩,
      by rw [Walk.length_cons,Walk.length_concat,hl];ring⟩
  obtain ⟨c₀,hc₀,hc₀y⟩ : ∃ c∈C,c≠y:=by
    by_contra hno'
    have hno : ∀ c∈C,c=y:=fun c hc=>by_contra fun h=>hno' ⟨c,hc,h⟩
    exact hCy (Finset.eq_singleton_iff_unique_mem.mpr ⟨hyC,hno⟩)
  obtain ⟨c,hc,hyc⟩:=adj_of_linked hCl hyC hc₀ hc₀y
  have hCc : C.card≤ (insert x T)ᶜ.card:=Finset.card_le_card hCB
  rw [Finset.card_compl] at hCc
  obtain ⟨a,d,ha,hd,hP⟩:=qae0 ih C T hyC z (by norm_num)
    (fun k hk hkC=>(hCx k hkC).2 hk) hCl
    (Finset.one_lt_card.mpr ⟨y,hyC,c,hc,G.ne_of_adj hyc⟩)
    (fun w hw R hRs ⟨r,hr⟩ hRcl=>by
      obtain ⟨c',hc',d',hdR,hdw,hcd⟩:=qr3 hK hr (u:=x)
        (fun h=>(hCx x (Finset.mem_of_mem_erase (hRs h))).1 rfl)
        (Finset.ne_of_mem_erase (hRs hr)) (hCx w hw).1.symm
      refine ⟨c',hc',Or.inr ⟨d',?_,hcd⟩⟩
      rcases hCout c' (Finset.mem_of_mem_erase (hRs hc')) d' hcd with h|h
      · exact absurd (hRcl c' hc' d' (Finset.mem_erase.mpr ⟨hdw,h⟩) hcd) hdR
      · exact h)
    (by omega)
    (fun u hu huy huz=>⟨hdeg3 u (hCx u hu).1 huy huz,hCout u hu,
      fun k₁ hk₁ k₂ hk₂ h₁ h₂=>hsq u k₁ k₂ (hCx u hu).1 huy ((hmT _).mp hk₁)
        ((hmT _).mp hk₂) h₁ h₂⟩)
    ⟨c,hc,(G.ne_of_adj hyc).symm,fun h=>(hz c h (hCx c hc).1 (G.ne_of_adj hyc).symm).2 hyc⟩
  refine hf ⟨a+1,d,by omega,hd,fun i=>?_⟩
  obtain ⟨k,hk,p,hp,hl,hs⟩:=hP i
  have hxp : x∉p.support:=by
    rw [← Walk.cons_tail_support,List.mem_cons,not_or]
    exact ⟨fun h=>hxT (h ▸ hk),fun h=>(hCx x (hs x h)).1 rfl⟩
  exact ⟨Walk.cons ((hmT k).mp hk) p,(Walk.cons_isPath_iff _ _).mpr ⟨hp,hxp⟩,
    by rw [Walk.length_cons,hl];ring⟩
end Small2
theorem qap7 : ∀ N,Ca0 2 N:=by
  intro N
  induction N with
  | zero =>
    intro V _ _ G _ x y z h
    exact absurd h (Nat.not_lt_zero _)
  | succ n ihn =>
    intro V _ _ G _ x y z hlt hH
    have ih : Ca0 2 (Fintype.card V+G.edgeFinset.card):=ihn.mono (by omega)
    by_contra hf
    obtain ⟨u,hux,huy,huz⟩:=hH.2.2.1
    have h4 : 4≤ Fintype.card V:=by
      have:=hH.2.2.2 u hux huy huz
      have:=G.degree_lt_card_verts u
      omega
    rcases Nat.lt_or_ge (Fintype.card V) 5 with h5|h5
    · exact hf (qaq0 hH (by omega))
    have hxy:=qq3 ih hH hf
    have hK:=qaf4 ih hH hf h5
    have hH':=qu8 hH
    have hf' : ¬ Adm0 G y x 2:=fun h=>hf (qg1 h)
    have hxz : ∀ zv,z=some zv→ zv≠x→ zv≠y→ ¬ G.Adj x zv :=
      fun zv h1 h2 h3=>qh4 ih hH hf hK hxy h1 h2 h3
    have hyz : ∀ zv,z=some zv→ zv≠x→ zv≠y→ ¬ G.Adj y zv :=
      fun zv h1 h2 h3=>qh4 ih hH' hf' hK (fun h=>hxy h.symm) h1 h3 h2
    rcases le_total (G.degree x) (G.degree y) with hd|hd
    · exact qao7 ih hH hf hK hxy (fun zv h1 h2 h3=>⟨hxz zv h1 h2 h3,hyz zv h1 h2 h3⟩) hd
    · exact qao7 ih hH' hf' hK (fun h=>hxy h.symm)
        (fun zv h1 h2 h3=>⟨hyz zv h1 h3 h2,hxz zv h1 h3 h2⟩) hd
end Cb
section Exported
open Cb
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
  {z : Option V} {q : ℕ}
theorem qas1 (h : Ch0 G x y z 1) : Adm0 G x y 1:=by
  obtain ⟨-,⟨hne,hK⟩,-,-⟩:=h
  obtain ⟨t,ht,hty⟩:=exists_adj_ne hK x y
  have hxt : G.Adj x t:=qr5 ht (by rintro (⟨-,h⟩|⟨h,-⟩);exacts [hty h,hne h])
  obtain ⟨p,hp⟩:=qe3 (Or.inl (Finset.notMem_erase x _))
    ((kConn_two_iff.mp hK).2 x t (by simp [(G.ne_of_adj hxt).symm]) y (by simp [hne.symm]))
  have hx : x∉p.bypass.support:=fun h' =>
    Finset.notMem_erase x _ (hp x (p.support_bypass_subset_support h'))
  have hl:=qd2 p.bypass hty
  refine ⟨p.bypass.length+1,1,by omega,Or.inl rfl,fun i=>⟨Walk.cons hxt p.bypass,
    (Walk.cons_isPath_iff _ _).mpr ⟨p.bypass_isPath,hx⟩,?_⟩⟩
  have:=i.2
  rw [Walk.length_cons]
  omega
theorem qas0 (h : Ch0 G x y z 2) : Adm0 G x y 2 :=
  qap7 _ V G x y z (Nat.lt_succ_self _) h
theorem qb6 (_ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q) : 3≤ q:=by
  by_contra h
  rcases (by have:=hHyp.1;omega : q=1∨q=2) with rfl|rfl
  · exact hfail (qas1 hHyp)
  · exact hfail (qas0 hHyp)
theorem qy8 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q) :
    5≤ Fintype.card V:=by
  have h3:=qb6 ih hHyp hq4 hfail
  obtain ⟨v,h1,h2,h3'⟩:=hHyp.2.2.1
  have:=hHyp.2.2.2 v h1 h2 h3'
  have:=G.degree_lt_card_verts v
  omega
theorem qb3 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q) : ¬ G.Adj x y :=
  qq3 (ih.toAt hq4) hHyp hfail
theorem qb7 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q) : Kc0 G 2 :=
  qaf4 (ih.toAt hq4) hHyp hfail (qy8 ih hHyp hq4 hfail)
theorem qm6 (_ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (_hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q) :
    Ch0 G y x z q∧¬ Adm0 G y x q :=
  ⟨qu8 hHyp,fun h=>hfail (qg1 h)⟩
theorem qf3 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q) (zv : V)
    (hz : z=some zv) (hzx : zv≠x) (hzy : zv≠y) : ¬ G.Adj x zv :=
  qh4 (ih.toAt hq4) hHyp hfail (qb7 ih hHyp hq4 hfail)
    (qb3 ih hHyp hq4 hfail) hz hzx hzy
theorem qd5 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q) (zv : V)
    (hz : z=some zv) (hzx : zv≠x) (hzy : zv≠y) : ¬ G.Adj y zv :=
  qh4 (ih.toAt hq4) (qu8 hHyp) (fun h=>hfail (qg1 h))
    (qb7 ih hHyp hq4 hfail) (fun h=>qb3 ih hHyp hq4 hfail h.symm)
    hz hzy hzx
theorem qam2 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q) :
    ¬ G.Adj x y∧∀ zv,z=some zv→ zv≠x→ zv≠y→ ¬ G.Adj x zv∧¬ G.Adj y zv :=
  ⟨qb3 ih hHyp hq4 hfail,fun zv hz hzx hzy =>
    ⟨qf3 ih hHyp hq4 hfail zv hz hzx hzy,
      qd5 ih hHyp hq4 hfail zv hz hzx hzy⟩⟩
end Exported
end DeanK5
end M8

import Conjectures.ArxivProblems.DeanFive.Part1

/-
Copyright 2026 AkiRA-COM-FP and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Original proof https://github.com/lefttosolve2/open-math-agents/blob/fe4bee13eff805303eeb4f012289d67b732cf65b/proofs/Arxiv.2605.02731.dean_conjecture.variants.five.lean
Original contribution https://github.com/lefttosolve2/open-math-agents/pull/4803
Adapted for the frozen Dean k=5 statement and Mathlib 4.36.
The proof was split into modules. The cycle-length definition is included locally.
-/

section M2
namespace DeanK5
open SimpleGraph
variable {V W : Type}
section Rc0
variable {G : SimpleGraph V}
def Rc0 (G : SimpleGraph V) (t : Finset V) (u v : V) : Prop :=
  ∃ p : G.Walk u v,∀ a∈p.support,a∈t
def Lk0 (G : SimpleGraph V) (t : Finset V) : Prop :=
  ∀ u∈t,∀ v∈t,Rc0 G t u v
theorem Rc0.refl {t : Finset V} {u : V} (hu : u∈t) : Rc0 G t u u :=
  ⟨Walk.nil,fun a ha=>by rw [Walk.mem_support_nil_iff] at ha;exact ha ▸ hu⟩
theorem Rc0.symm {t : Finset V} {u v : V} (h : Rc0 G t u v) : Rc0 G t v u:=by
  obtain ⟨p,hp⟩:=h
  exact ⟨p.reverse,fun a ha=>hp a (by simpa using ha)⟩
theorem Rc0.trans {t : Finset V} {u v w : V} (h₁ : Rc0 G t u v) (h₂ : Rc0 G t v w) :
    Rc0 G t u w:=by
  obtain ⟨p,hp⟩:=h₁
  obtain ⟨q,hq⟩:=h₂
  refine ⟨p.append q,fun a ha=>?_⟩
  rcases (Walk.mem_support_append_iff p q).mp ha with ha|ha
  exacts [hp a ha,hq a ha]
theorem Rc0.adj {t : Finset V} {u v : V} (hu : u∈t) (hv : v∈t) (h : G.Adj u v) :
    Rc0 G t u v :=
  ⟨Walk.cons h Walk.nil,fun a ha=>by
    simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl|rfl <;> assumption⟩
theorem Rc0.mono {s t : Finset V} {u v : V} (hst : s⊆t) (h : Rc0 G s u v) :
    Rc0 G t u v:=by
  obtain ⟨p,hp⟩:=h
  exact ⟨p,fun a ha=>hst (hp a ha)⟩
theorem Rc0.left_mem {t : Finset V} {u v : V} (h : Rc0 G t u v) : u∈t :=
  h.elim fun p hp=>hp u p.start_mem_support
theorem Rc0.right_mem {t : Finset V} {u v : V} (h : Rc0 G t u v) : v∈t :=
  h.elim fun p hp=>hp v p.end_mem_support
theorem qai3 {H : SimpleGraph W} (f : V→ W) {u v : V} (p : G.Walk u v)
    (hf : ∀ a∈p.support,∀ b∈p.support,G.Adj a b→ f a=f b∨H.Adj (f a) (f b)) :
    ∃ q : H.Walk (f u) (f v),∀ c∈q.support,∃ a∈p.support,f a=c:=by
  induction p with
  | nil=>exact ⟨Walk.nil,fun c hc =>
      ⟨_,Walk.start_mem_support _,(Walk.mem_support_nil_iff.mp hc).symm⟩⟩
  | @cons a b w h p ih =>
    obtain ⟨q,hq⟩:=ih fun x hx y hy hxy=>hf x (by simp [hx]) y (by simp [hy]) hxy
    have hq' : ∀ c∈q.support,∃ x∈(Walk.cons h p).support,f x=c:=fun c hc=>by
      obtain ⟨x,hx,rfl⟩:=hq c hc
      exact ⟨x,by simp [hx],rfl⟩
    rcases hf a (by simp) b (by simp) h with he|he
    · exact ⟨q.copy he.symm rfl,fun c hc=>hq' c (by simpa using hc)⟩
    · refine ⟨Walk.cons he q,fun c hc=>?_⟩
      rw [Walk.support_cons,List.mem_cons] at hc
      rcases hc with rfl|hc
      exacts [⟨a,by simp,rfl⟩,hq' c hc]
theorem Rc0.proj {H : SimpleGraph W} (f : V→ W) {s : Finset V}
    {t : Finset W} {u v : V}
    (hf : ∀ a∈s,∀ b∈s,G.Adj a b→ f a=f b∨H.Adj (f a) (f b))
    (hst : ∀ a∈s,f a∈t) (h : Rc0 G s u v) : Rc0 H t (f u) (f v):=by
  obtain ⟨p,hp⟩:=h
  obtain ⟨q,hq⟩:=qai3 (H:=H) f p fun a ha b hb=>hf a (hp a ha) b (hp b hb)
  refine ⟨q,fun c hc=>?_⟩
  obtain ⟨a,ha,rfl⟩:=hq c hc
  exact hst a (hp a ha)
theorem Rc0.map {H : SimpleGraph W} (f : G →g H) {s : Finset V}
    {t : Finset W} {u v : V} (hst : ∀ a∈s,f a∈t) (h : Rc0 G s u v) :
    Rc0 H t (f u) (f v) :=
  h.proj f (fun _ _ _ _ hab=>Or.inr (f.map_adj hab)) hst
theorem Rc0.mono_graph {H : SimpleGraph V} (hle : G≤ H) {t : Finset V} {u v : V}
    (h : Rc0 G t u v) : Rc0 H t u v:=by
  obtain ⟨p,hp⟩:=h
  exact ⟨p.mapLe hle,fun a ha=>hp a (by simpa using ha)⟩
theorem qa4 {t : Finset V} (c : V) (h : ∀ v∈t,Rc0 G t c v) : Lk0 G t :=
  fun u hu v hv=>(h u hu).symm.trans (h v hv)
theorem Lk0.mono_graph {H : SimpleGraph V} (hle : G≤ H) {t : Finset V}
    (h : Lk0 G t) : Lk0 H t :=
  fun u hu v hv=>(h u hu v hv).mono_graph hle
theorem qg2 (t : Finset V) {u : V} (hu : u∈t) :
    ∃ R⊆t,u∈R∧(∀ a∈R,∀ d∈t,G.Adj a d→ d∈R)∧∀ a∈R,Rc0 G t u a:=by
  classical
  refine ⟨t.filter (Rc0 G t u),Finset.filter_subset _ _,
    Finset.mem_filter.mpr ⟨hu,Rc0.refl hu⟩,fun a ha d hd had=>?_,
    fun a ha=>(Finset.mem_filter.mp ha).2⟩
  have ha':=Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hd,ha'.2.trans (Rc0.adj ha'.1 hd had)⟩
theorem qg6 {t : Finset V} (h : ¬ Lk0 G t) :
    ∃ R⊆t,R.Nonempty∧(∃ v∈t,v∉R)∧∀ a∈R,∀ d∈t,G.Adj a d→ d∈R:=by
  simp only [Lk0,not_forall] at h
  obtain ⟨u,hu,v,hv,huv⟩:=h
  obtain ⟨R,hRt,huR,hcl,hreach⟩:=qg2 (G:=G) t hu
  exact ⟨R,hRt,⟨u,huR⟩,⟨v,hv,fun hvR=>huv (hreach v hvR)⟩,hcl⟩
theorem qb9 {C : Finset V} {D : V→ Prop}
    (hC : ∀ c∈C,∀ w,G.Adj c w→ w∈C∨D w) :
    ∀ {u v : V} (p : G.Walk u v),u∈C→ (∀ a∈p.support,¬ D a) →
      ∀ a∈p.support,a∈C:=by
  intro u v p
  induction p with
  | nil =>
    intro hu _ a ha
    rw [Walk.mem_support_nil_iff] at ha
    exact ha ▸ hu
  | @cons a b c h p ih =>
    intro hu hD x hx
    have hb : b∈C:=(hC a hu b h).resolve_right (hD b (by simp))
    rw [Walk.support_cons,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact hu
    · exact ih hb (fun y hy=>hD y (by simp [hy])) x hx
theorem qab4 [DecidableEq V] {C : Finset V} {g v : V} (hC : ∀ c∈C,∀ w,G.Adj c w→ w∈C∨w=g)
    {p : G.Walk g v} (hp : p.IsPath) (hg : g∉C) (hv : v∉C) : ∀ a∈p.support,a∉C:=by
  cases p with
  | nil =>
    intro a ha
    rw [Walk.mem_support_nil_iff] at ha
    exact ha ▸ hg
  | cons h q =>
    intro a ha haC
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.support_cons,List.mem_cons] at ha
    rcases ha with rfl|ha
    · exact hg haC
    · exact hv (qb9 (D:=(·=g)) hC (q.dropUntil a ha) haC
        (fun y hy hyg=>hp.2 (hyg ▸ q.support_dropUntil_subset_support ha hy)) _
        (Walk.end_mem_support _))
theorem qv2 {H : SimpleGraph W} (f : G ↪g H) :
    ∀ {a b : W} (p : H.Walk a b) (u v : V),f u=a→ f v=b →
      (∀ c∈p.support,c∈Set.range f) →
      ∃ q : G.Walk u v,q.length=p.length∧q.support.map f=p.support:=by
  intro a b p
  induction p with
  | nil =>
    intro u v hu hv _
    obtain rfl : u=v:=f.injective (hu.trans hv.symm)
    exact ⟨Walk.nil,rfl,by simp [hu]⟩
  | @cons a c b h p ih =>
    intro u v hu hv hr
    obtain ⟨t,rfl⟩:=hr c (by simp)
    obtain ⟨q,hl,hs⟩:=ih t v rfl hv fun x hx=>hr x (by simp [hx])
    subst hu
    exact ⟨Walk.cons (f.map_adj_iff.mp h) q,by simp [hl],by simp [hs]⟩
theorem qe9 (S : V→ Prop) :
    ∀ {u v : V} (p : G.Walk u v),S v→ ∃ r,S r∧∃ q : G.Walk u r,
      (∀ t∈q.support,t∈p.support)∧(∀ t∈q.support,S t→ t=r) ∧
      (p.IsPath→ q.IsPath):=by
  classical
  intro u v p
  induction p with
  | nil=>exact fun hv=>⟨_,hv,Walk.nil,fun t ht=>ht,fun t ht _=>by simpa using ht,
      fun _=>Walk.IsPath.nil⟩
  | @cons a b c h p ih =>
    intro hc
    by_cases ha : S a
    · exact ⟨a,ha,Walk.nil,fun t ht=>by simp_all,fun t ht _=>by simpa using ht,
        fun _=>Walk.IsPath.nil⟩
    obtain ⟨r,hr,q,hq,hqS,hqp⟩:=ih hc
    refine ⟨r,hr,Walk.cons h q,fun t ht=>?_,fun t ht hS=>?_,fun hp=>?_⟩
    · rw [Walk.support_cons,List.mem_cons] at ht ⊢
      exact ht.imp_right (hq t)
    · rw [Walk.support_cons,List.mem_cons] at ht
      rcases ht with rfl|ht
      exacts [absurd hS ha,hqS t ht hS]
    · rw [Walk.cons_isPath_iff] at hp ⊢
      exact ⟨hqp hp.1,fun hm=>hp.2 (hq a hm)⟩
theorem qg3 {s : Finset V} (h : (G.induce (s : Set V)).Connected) :
    Lk0 G s:=by
  intro u hu v hv
  obtain ⟨p⟩:=h ⟨u,hu⟩ ⟨v,hv⟩
  let e : G.induce (s : Set V) ↪g G:=Embedding.induce _
  refine ⟨p.map e.toHom,fun a ha=>?_⟩
  have ha' : a∈(p.map e.toHom).support:=ha
  rw [Walk.support_map,List.mem_map] at ha'
  obtain ⟨b,-,rfl⟩:=ha'
  exact b.2
theorem qd1 {s : Finset V} (hne : s.Nonempty) (h : Lk0 G s) :
    (G.induce (s : Set V)).Connected:=by
  obtain ⟨c,hc⟩:=hne
  have key : ∀ v : (s : Set V),(G.induce (s : Set V)).Reachable ⟨c,hc⟩ v:=fun v=>by
    obtain ⟨p,hp⟩:=h c hc v.1 v.2
    exact ⟨p.induce _ fun a ha=>Finset.mem_coe.mpr (hp a ha)⟩
  have : Nonempty (s : Set V):=⟨⟨c,hc⟩⟩
  exact ⟨fun u v=>(key u).symm.trans (key v)⟩
end Rc0
section KConnBasics
variable {G : SimpleGraph V}
theorem qf8 [Fintype V] (h : 2 < Fintype.card V) (u v : V) : ∃ w,w≠u∧w≠v:=by
  classical
  obtain ⟨w,-,hw⟩:=Finset.exists_mem_notMem_of_card_lt_card (s:={u,v})
    (t:=Finset.univ) (by rw [Finset.card_univ];exact lt_of_le_of_lt Finset.card_le_two h)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw
  exact ⟨w,hw.1,hw.2⟩
theorem qy6 [Fintype V] {k₁ k₂ : ℕ} (hk : k₁≤ k₂) (h : Kc0 G k₂) : Kc0 G k₁ :=
  ⟨lt_of_le_of_lt hk h.1,fun S hS=>h.2 S (lt_of_lt_of_le hS hk)⟩
theorem kConn_iff_linked [Fintype V] [DecidableEq V] {k : ℕ} :
    Kc0 G k↔k < Fintype.card V∧∀ S : Finset V,S.card < k→ Lk0 G Sᶜ:=by
  refine and_congr_right fun hk=>forall_congr' fun S=>imp_congr_right fun hS=>?_
  have hcoe : ((Sᶜ : Finset V) : Set V)=(S : Set V)ᶜ:=Finset.coe_compl S
  constructor
  · intro h
    apply qg3
    rw [hcoe]
    exact h
  · intro h
    have hne : (Sᶜ : Finset V).Nonempty:=by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty,Finset.compl_eq_empty_iff] at hne
      rw [hne,Finset.card_univ] at hS
      omega
    rw [← hcoe]
    exact qd1 hne h
theorem kConn_two_iff [Fintype V] [DecidableEq V] :
    Kc0 G 2↔2 < Fintype.card V∧∀ w : V,Lk0 G (Finset.univ.erase w):=by
  rw [kConn_iff_linked]
  refine and_congr_right fun hc=>⟨fun h w=>?_,fun h S hS=>?_⟩
  · have:=h {w} (by simp)
    rwa [Finset.compl_singleton] at this
  · rcases (by omega : S.card=0∨S.card=1) with h0|h1
    · rw [Finset.card_eq_zero] at h0
      subst h0
      intro u _ v _
      obtain ⟨w,hwu,hwv⟩:=qf8 hc u v
      exact (h w u (by simp [hwu.symm]) v (by simp [hwv.symm])).mono (by simp)
    · obtain ⟨w,rfl⟩:=Finset.card_eq_one.mp h1
      rw [Finset.compl_singleton]
      exact h w
theorem kConn_one_iff [Fintype V] : Kc0 G 1↔1 < Fintype.card V∧G.Connected:=by
  classical
  rw [kConn_iff_linked]
  refine and_congr_right fun hc=>⟨fun h=>?_,fun h S hS=>?_⟩
  · have hl:=h ∅ (by simp)
    rw [Finset.compl_empty] at hl
    have : Nonempty V:=Fintype.card_pos_iff.mp (by omega)
    exact ⟨fun u v=>(hl u (by simp) v (by simp)).elim fun p _=>⟨p⟩⟩
  · rw [Nat.lt_one_iff,Finset.card_eq_zero] at hS
    subst hS
    intro u _ v _
    obtain ⟨p⟩:=h.preconnected u v
    exact ⟨p,by simp⟩
theorem qc7 [Fintype V] (h : Kc0 G 2) : G.Connected :=
  (kConn_one_iff.mp (qy6 (by norm_num) h)).2
theorem qe8 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    (h : Kc0 G k) (v : V) : k≤ G.degree v:=by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨hk,hl⟩:=kConn_iff_linked.mp h
  have hN : (G.neighborFinset v).card < k:=by rwa [card_neighborFinset_eq_degree]
  obtain ⟨w,-,hw⟩:=Finset.exists_mem_notMem_of_card_lt_card
    (s:=insert v (G.neighborFinset v)) (t:=Finset.univ)
    (by rw [Finset.card_univ];exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by omega))
  rw [Finset.mem_insert,not_or] at hw
  obtain ⟨p,hp⟩:=hl _ hN v (by simp) w (Finset.mem_compl.mpr hw.2)
  cases p with
  | nil=>exact hw.1 rfl
  | cons ha q =>
    exact Finset.mem_compl.mp (hp _ (by simp)) ((G.mem_neighborFinset _ _).mpr ha)
theorem qf1 [Fintype V] [Fintype W] {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Bijective f) {k : ℕ} (h : Kc0 G k) : Kc0 H k:=by
  classical
  obtain ⟨hk,hl⟩:=kConn_iff_linked.mp h
  refine kConn_iff_linked.mpr ⟨by rw [← Fintype.card_of_bijective hf];exact hk,
    fun S hS u hu v hv=>?_⟩
  obtain ⟨u,rfl⟩:=hf.2 u
  obtain ⟨v,rfl⟩:=hf.2 v
  have hT : (Finset.univ.filter fun a=>f a∈S).card < k :=
    lt_of_le_of_lt (Finset.card_le_card_of_injOn f (fun a ha=>by simpa using ha)
      hf.1.injOn) hS
  exact (hl _ hT u (by simpa using hu) v (by simpa using hv)).map f
    (fun a ha=>by simpa using ha)
theorem qs4 [Fintype V] [Fintype W] {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    (h : Kc0 G k) : Kc0 H k :=
  qf1 e.toHom e.bijective h
theorem qao5 [Fintype V] [Fintype W] {H : SimpleGraph W} (e : G ≃g H) {x y : V}
    (h : Rt0 G x y) : Rt0 H (e x) (e y):=by
  refine ⟨e.injective.ne h.1,
    qf1 (G:=G ⊔ edge x y) ⟨fun a=>e a,fun {a b} hab=>?_⟩ e.bijective h.2⟩
  simp only [sup_adj,edge_adj] at hab ⊢
  rcases hab with hab|⟨hab,hne⟩
  · exact Or.inl (e.map_adj_iff.mpr hab)
  · refine Or.inr ⟨?_,e.injective.ne hne⟩
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    exacts [Or.inl ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩]
theorem qh5 [Fintype V] [DecidableEq V] {k r : ℕ} (T : Finset V)
    (hT : T.card≤ r) (h : Kc0 G (k+r)) : Kc0 (G.induce ((T : Set V)ᶜ)) k:=by
  classical
  obtain ⟨hk,hl⟩:=kConn_iff_linked.mp h
  refine kConn_iff_linked.mpr ⟨?_,fun S hS u hu v hv=>?_⟩
  · have hTc : Fintype.card (T : Set V)=T.card:=by simp
    rw [Fintype.card_compl_set,hTc]
    omega
  have hcard : (T∪S.image Subtype.val).card < k+r :=
    lt_of_le_of_lt (Finset.card_union_le _ _) (by
      have:=Finset.card_image_le (s:=S) (f:=Subtype.val)
      omega)
  have hnot : ∀ a : ((T : Set V)ᶜ : Set V),a∉S→ a.1∉T∪S.image Subtype.val:=by
    intro a ha hm
    rcases Finset.mem_union.mp hm with hm|hm
    · exact a.2 hm
    · obtain ⟨b,hb,hba⟩:=Finset.mem_image.mp hm
      exact ha (Subtype.ext hba ▸ hb)
  obtain ⟨p,hp⟩:=hl _ hcard u.1 (Finset.mem_compl.mpr (hnot u (Finset.mem_compl.mp hu)))
    v.1 (Finset.mem_compl.mpr (hnot v (Finset.mem_compl.mp hv)))
  have hpT : ∀ a∈p.support,a∈((T : Set V)ᶜ):=fun a ha h' =>
    Finset.mem_compl.mp (hp a ha) (Finset.mem_union_left _ h')
  refine ⟨p.induce _ hpT,fun a ha=>?_⟩
  have ha' : a∈(p.induce _ hpT).support:=ha
  rw [Walk.support_induce,List.mem_attachWith] at ha'
  refine Finset.mem_compl.mpr fun haS=>Finset.mem_compl.mp (hp _ ha') ?_
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ haS)
theorem qw2 {s t : Set V} [Fintype s] [Fintype t] (hst : s=t) {k : ℕ}
    (h : Kc0 (G.induce s) k) : Kc0 (G.induce t) k:=by
  subst hst
  convert h
theorem qaj6 [Fintype V] [DecidableEq V] {k : ℕ} (h : Kc0 G (k+1))
    (v : V) : Kc0 (G.induce ({v}ᶜ : Set V)) k :=
  qw2 (by rw [Finset.coe_singleton]) (qh5 {v} (by simp) h)
theorem qq9 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    (h : Kc0 G k) {Q U : Finset V} (hQ : Q.Nonempty) (hU : U.Nonempty) (hQU : Disjoint Q U)
    (hno : ∀ q∈Q,∀ u∈U,¬ G.Adj q u) :
    k≤ ((Q.biUnion fun q=>G.neighborFinset q)\Q).card:=by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨q,hq⟩:=hQ
  obtain ⟨u,hu⟩:=hU
  have huS : u∈((Q.biUnion fun q=>G.neighborFinset q)\Q)ᶜ:=Finset.mem_compl.mpr fun hm=>by
    obtain ⟨q',hq',hadj⟩:=Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hm).1
    exact hno q' hq' u hu ((G.mem_neighborFinset _ _).mp hadj)
  obtain ⟨p,hp⟩:=(kConn_iff_linked.mp h).2 _ hlt q
    (Finset.mem_compl.mpr fun hm=>(Finset.mem_sdiff.mp hm).2 hq) u huS
  have hC : ∀ c∈Q,∀ w,G.Adj c w→ w∈Q∨w∈(Q.biUnion fun q=>G.neighborFinset q)\Q :=
    fun c hc w hw=>by
      by_cases hwQ : w∈Q
      · exact Or.inl hwQ
      · exact Or.inr (Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨c,hc,(G.mem_neighborFinset _ _).mpr hw⟩,hwQ⟩)
  have:=qb9 hC p hq (fun a ha=>Finset.mem_compl.mp (hp a ha)) u p.end_mem_support
  exact Finset.disjoint_left.mp hQU this hu
theorem ql8 (hG : G.Connected) {Q S : Finset V} (hQ : Q.Nonempty) (hS : S.Nonempty)
    (hQS : Disjoint Q S) (hcl : ∀ q∈Q,∀ w,G.Adj q w→ w∈Q∨w∈S) :
    ∃ q∈Q,∃ s∈S,G.Adj q s:=by
  obtain ⟨q,hq⟩:=hQ
  obtain ⟨s,hs⟩:=hS
  obtain ⟨p⟩:=hG.preconnected q s
  obtain ⟨d,-,hd1,hd2⟩ :=
    p.exists_boundary_dart (Q : Set V) hq fun h=>Finset.disjoint_left.mp hQS h hs
  exact ⟨d.fst,hd1,d.snd,(hcl _ hd1 _ d.adj).resolve_left hd2,d.adj⟩
end KConnBasics
section Adjoin
variable {G : SimpleGraph V}
def av0 (G : SimpleGraph V) (Z : Finset V) : SimpleGraph (Option V) where
  Adj a b:=match a,b with
    | some u,some v=>G.Adj u v
    | none,some v=>v∈Z
    | some u,none=>u∈Z
    | none,none=>False
  symm:=⟨by
    rintro (_|a) (_|b) h
    exacts [h,h,h,h.symm]⟩
  loopless:=⟨by
    rintro (_|a) h
    exacts [h,G.irrefl h]⟩
@[simp] theorem adjoin_adj_some {Z : Finset V} {u v : V} :
    (av0 G Z).Adj (some u) (some v)↔G.Adj u v:=Iff.rfl
@[simp] theorem adjoin_adj_none_some {Z : Finset V} {v : V} :
    (av0 G Z).Adj none (some v)↔v∈Z:=Iff.rfl
@[simp] theorem adjoin_adj_some_none {Z : Finset V} {v : V} :
    (av0 G Z).Adj (some v) none↔v∈Z:=Iff.rfl
@[simp] theorem adjoin_not_adj_none {Z : Finset V} : ¬ (av0 G Z).Adj none none:=id
instance [DecidableEq V] [DecidableRel G.Adj] (Z : Finset V) :
    DecidableRel (av0 G Z).Adj:=fun a b =>
  match a,b with
  | some u,some v=>inferInstanceAs (Decidable (G.Adj u v))
  | none,some v=>inferInstanceAs (Decidable (v∈Z))
  | some u,none=>inferInstanceAs (Decidable (u∈Z))
  | none,none=>inferInstanceAs (Decidable False)
def qab2 (G : SimpleGraph V) (Z : Finset V) : G ↪g av0 G Z where
  toFun:=some
  inj':=Option.some_injective V
  map_rel_iff':=Iff.rfl
@[simp] theorem coe_someEmb {Z : Finset V} : ⇑(qab2 G Z)=some:=rfl
theorem qi2 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (Z : Finset V)
    (v : V) : (av0 G Z).degree (some v)=G.degree v+if v∈Z then 1 else 0:=by
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree,
    neighborFinset_eq_filter,neighborFinset_eq_filter,Finset.card_filter,Finset.card_filter,
    Fintype.sum_option]
  simp [add_comm]
theorem qam6 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (Z : Finset V) :
    (av0 G Z).degree none=Z.card:=by
  rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter,Finset.card_filter,
    Fintype.sum_option]
  simp
theorem qm5 [Fintype V] {Z : Finset V} (h : Kc0 G 2) (hZ : 2≤ Z.card) :
    Kc0 (av0 G Z) 2:=by
  classical
  obtain ⟨hc,hl⟩:=kConn_two_iff.mp h
  have hconn:=qc7 h
  refine kConn_two_iff.mpr ⟨by rw [Fintype.card_option];omega,fun w=>?_⟩
  cases w with
  | none =>
    obtain ⟨c⟩:=hconn.nonempty
    refine qa4 (some c) fun v hv=>?_
    obtain ⟨v,rfl⟩:=Option.ne_none_iff_exists'.mp (Finset.ne_of_mem_erase hv)
    obtain ⟨p⟩:=hconn.preconnected c v
    exact Rc0.map (qab2 G Z).toHom (s:=Finset.univ) (fun a _=>by simp) ⟨p,by simp⟩
  | some w =>
    refine qa4 none fun v hv=>?_
    cases v with
    | none=>exact Rc0.refl (by simp)
    | some v =>
      obtain ⟨z,hz,hzw⟩:=Finset.exists_mem_ne hZ w
      have hv' : v≠w:=fun h'=>Finset.ne_of_mem_erase hv (h' ▸ rfl)
      refine (Rc0.adj (by simp) (by simpa using hzw)
        (show (av0 G Z).Adj none (some z) from hz)).trans ?_
      exact (hl w z (by simpa using hzw) v (by simpa using hv')).map (qab2 G Z).toHom
        (fun a ha=>by simpa using ha)
theorem qad9 (G : SimpleGraph V) (Z : Finset V) (x y : V) :
    av0 G Z ⊔ edge (some x) (some y)=av0 (G ⊔ edge x y) Z:=by
  ext a b
  cases a <;> cases b <;> simp [edge_adj]
theorem qt6 [Fintype V] {Z : Finset V} {x y : V} (h : Rt0 G x y)
    (hZ : 2≤ Z.card) : Rt0 (av0 G Z) (some x) (some y) :=
  ⟨by simpa using h.1,by rw [qad9];exact qm5 h.2 hZ⟩
end Adjoin
section Induced
variable {G : SimpleGraph V}
theorem qg8 [DecidableEq V] (s : Finset V) (hc : 2 < s.card)
    (h : ∀ w∈s,Lk0 G (s.erase w)) : Kc0 (G.induce (s : Set V)) 2:=by
  classical
  refine kConn_two_iff.mpr ⟨by simpa using hc,fun w u hu v hv=>?_⟩
  obtain ⟨p,hp⟩:=h w.1 w.2 u.1
    (Finset.mem_erase.mpr ⟨fun h'=>Finset.ne_of_mem_erase hu (Subtype.ext h'),u.2⟩) v.1
    (Finset.mem_erase.mpr ⟨fun h'=>Finset.ne_of_mem_erase hv (Subtype.ext h'),v.2⟩)
  have hps : ∀ a∈p.support,a∈(s : Set V):=fun a ha =>
    Finset.mem_coe.mpr (Finset.mem_of_mem_erase (hp a ha))
  refine ⟨p.induce _ hps,fun a ha=>?_⟩
  have ha' : a∈(p.induce _ hps).support:=ha
  rw [Walk.support_induce,List.mem_attachWith] at ha'
  exact Finset.mem_erase.mpr
    ⟨fun h'=>Finset.ne_of_mem_erase (hp _ ha') (congrArg Subtype.val h'),Finset.mem_univ _⟩
theorem qac1 (s : Set V) {x y : V} (hx : x∈s) (hy : y∈s) :
    (G ⊔ edge x y).induce s=G.induce s ⊔ edge ⟨x,hx⟩ ⟨y,hy⟩:=by
  ext a b
  simp [edge_adj,Subtype.ext_iff]
theorem qb4 [DecidableEq V] {s : Finset V} {x y : V} (hxy : x≠y)
    (hc : 2 < s.card) (h : ∀ w∈s,Lk0 (G ⊔ edge x y) (s.erase w)) (hx : x∈s)
    (hy : y∈s) : Rt0 (G.induce (s : Set V)) ⟨x,hx⟩ ⟨y,hy⟩ :=
  ⟨fun h'=>hxy (congrArg Subtype.val h'),by
    rw [← qac1]
    exact qg8 s hc h⟩
def de0 (G : SimpleGraph V) (u v : V) : SimpleGraph V:=G\edge u v
theorem rooted_delEdge_iff [Fintype V] {x y : V} : Rt0 (de0 G x y) x y↔Rt0 G x y:=by
  unfold Rt0 de0
  rw [sdiff_sup_self]
theorem qe3 {x y : V} {t : Finset V} {u v : V} (hx : x∉t∨y∉t)
    (h : Rc0 (G ⊔ edge x y) t u v) : Rc0 G t u v :=
  h.proj (H:=G) id (fun a ha b hb hab=>by
    simp only [sup_adj,edge_adj] at hab
    rcases hab with hab|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,-⟩
    · exact Or.inr hab
    · exact (hx.elim (fun h=>h ha) (fun h=>h hb)).elim
    · exact (hx.elim (fun h=>h hb) (fun h=>h ha)).elim) (fun a ha=>ha)
theorem qu9 [Fintype V] [DecidableEq V] {x y : V} (h : Rt0 G x y) :
    G.Connected:=by
  obtain ⟨hc,hl⟩:=kConn_two_iff.mp h.2
  have hx : ∀ a,a≠y→ G.Reachable a x:=fun a ha =>
    (qe3 (Or.inr (Finset.notMem_erase y _))
      (hl y a (by simp [ha]) x (by simp [h.1]))).elim fun p _=>⟨p⟩
  have hy : ∀ a,a≠x→ G.Reachable a y:=fun a ha =>
    (qe3 (Or.inl (Finset.notMem_erase x _))
      (hl x a (by simp [ha]) y (by simp [h.1.symm]))).elim fun p _=>⟨p⟩
  obtain ⟨t,htx,hty⟩:=qf8 hc x y
  have hxy : G.Reachable x y:=(hx t hty).symm.trans (hy t htx)
  have : Nonempty V:=⟨x⟩
  have hall : ∀ a,G.Reachable a x:=fun a =>
    if hay : a=y then hay ▸ hxy.symm else hx a hay
  exact ⟨fun a b=>(hall a).trans (hall b).symm⟩
end Induced
section EndBlocks
variable {G : SimpleGraph V}
def Ieb0 (G : SimpleGraph V) (B : Finset V) (b : V) : Prop :=
  b∈B∧2≤ B.card∧(∀ v∈B,v≠b→ ∀ w,G.Adj v w→ w∈B) ∧
    (2=B.card∨Kc0 (G.induce (B : Set V)) 2)
theorem ql3 [DecidableEq V] {B : Finset V} {b : V} (hB : Ieb0 G B b) :
    ∀ c∈B.erase b,∀ d,G.Adj c d→ d∈B.erase b∨d=b:=fun c hc d hd=>by
  have hdB:=hB.2.2.1 c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc) d hd
  by_cases hdb : d=b
  · exact Or.inr hdb
  · exact Or.inl (Finset.mem_erase.mpr ⟨hdb,hdB⟩)
theorem kConn_induce_univ_iff [Fintype V] {k : ℕ} :
    Kc0 (G.induce ((Finset.univ : Finset V) : Set V)) k↔Kc0 G k:=by
  constructor
  · intro h
    refine qf1 (Embedding.induce _).toHom ⟨fun a b hab=>Subtype.ext hab,
      fun v=>⟨⟨v,Finset.mem_coe.mpr (Finset.mem_univ v)⟩,rfl⟩⟩ h
  · intro h
    refine qf1 (H:=G.induce ((Finset.univ : Finset V) : Set V))
      ⟨fun v=>⟨v,Finset.mem_coe.mpr (Finset.mem_univ v)⟩,fun hab=>hab⟩
      ⟨fun a b hab=>congrArg Subtype.val hab,fun v=>⟨v.1,rfl⟩⟩ h
theorem qac0 [Fintype V] (h : Kc0 G 2) (b : V) : Ieb0 G Finset.univ b:=by
  refine ⟨Finset.mem_univ b,?_,fun _ _ _ w _=>Finset.mem_univ w,Or.inr ?_⟩
  · rw [Finset.card_univ]
    exact h.1.le
  · exact kConn_induce_univ_iff.mpr h
theorem qc8 [DecidableEq V] :
    ∀ (C : Finset V) (b : V),b∉C→ C.Nonempty →
      (∀ c∈C,∀ w,G.Adj c w→ w∈C∨w=b) →
      ∃ B b',Ieb0 G B b'∧B.erase b'⊆C∧b'∈insert b C:=by
  intro C
  induction C using Finset.strongInduction with
  | H C ih =>
  intro b hb hne hcl
  have hBc : (insert b C).card=C.card+1:=Finset.card_insert_of_notMem hb
  have hC1 : 1≤ C.card:=hne.card_pos
  by_cases hgood : ∀ w∈insert b C,Lk0 G ((insert b C).erase w)
  · refine ⟨insert b C,b,⟨Finset.mem_insert_self b C,by omega,fun v hv hvb w hw=>?_,?_⟩,
      by rw [Finset.erase_insert hb],Finset.mem_insert_self b C⟩
    · rcases hcl v ((Finset.mem_insert.mp hv).resolve_left hvb) w hw with h'|rfl
      exacts [Finset.mem_insert_of_mem h',Finset.mem_insert_self _ _]
    · by_cases h2 : C.card=1
      · exact Or.inl (by omega)
      · exact Or.inr (qg8 _ (by omega) hgood)
  simp only [not_forall] at hgood
  obtain ⟨w,hw,hbad⟩:=hgood
  obtain ⟨R,hRs,hRne,⟨v,hvs,hvR⟩,hRcl⟩:=qg6 hbad
  have hmem : ∀ a∈(insert b C).erase w,a≠b→ a∈C:=fun a ha hab =>
    (Finset.mem_insert.mp (Finset.mem_of_mem_erase ha)).resolve_left hab
  have hnb : ∀ c∈C,∀ d,G.Adj c d→ d≠w→ d∈(insert b C).erase w:=fun c hc d hd hdw =>
    Finset.mem_erase.mpr ⟨hdw,by
      rcases hcl c hc d hd with h'|rfl
      exacts [Finset.mem_insert_of_mem h',Finset.mem_insert_self _ _]⟩
  suffices key : ∃ P ⊂ C,w∉P∧P.Nonempty∧∀ c∈P,∀ d,G.Adj c d→ d∈P∨d=w by
    obtain ⟨P,hPC,hwP,hPne,hPcl⟩:=key
    obtain ⟨B,b',hB,hsub,hb'⟩:=ih P hPC w hwP hPne hPcl
    refine ⟨B,b',hB,hsub.trans hPC.subset,?_⟩
    rcases Finset.mem_insert.mp hb' with rfl|h'
    exacts [hw,Finset.mem_insert_of_mem (hPC.subset h')]
  by_cases hbR : b∈R
  · have hwb : w≠b:=by
      rintro rfl
      exact Finset.notMem_erase w _ (hRs hbR)
    have hsub : (insert b C).erase w\R⊆C:=fun a ha=>hmem a (Finset.mem_sdiff.mp ha).1
      fun h'=>(Finset.mem_sdiff.mp ha).2 (h' ▸ hbR)
    refine ⟨_,(Finset.ssubset_iff_of_subset hsub).mpr ⟨w,hmem' hw hwb,fun h' =>
      Finset.notMem_erase w _ (Finset.mem_sdiff.mp h').1⟩,fun h' =>
      Finset.notMem_erase w _ (Finset.mem_sdiff.mp h').1,⟨v,Finset.mem_sdiff.mpr ⟨hvs,hvR⟩⟩,
      fun c hc d hd=>?_⟩
    by_cases hdw : d=w
    · exact Or.inr hdw
    · refine Or.inl (Finset.mem_sdiff.mpr ⟨hnb c (hsub hc) d hd hdw,fun hdR=>?_⟩)
      exact (Finset.mem_sdiff.mp hc).2 (hRcl d hdR c (Finset.mem_sdiff.mp hc).1 hd.symm)
  · have hsub : R⊆C:=fun a ha=>hmem a (hRs ha) fun h'=>hbR (h' ▸ ha)
    have hout : ∃ a∈C,a∉R:=by
      by_cases hwb : w=b
      · refine ⟨v,hmem v hvs ?_,hvR⟩
        subst hwb
        rintro rfl
        exact Finset.notMem_erase _ _ hvs
      · exact ⟨w,hmem' hw hwb,fun h'=>Finset.notMem_erase w _ (hRs h')⟩
    refine ⟨R,(Finset.ssubset_iff_of_subset hsub).mpr hout,
      fun h'=>Finset.notMem_erase w _ (hRs h'),hRne,fun c hc d hd=>?_⟩
    by_cases hdw : d=w
    · exact Or.inr hdw
    · exact Or.inl (hRcl c hc d (hnb c (hsub hc) d hd hdw) hd)
where
  hmem' {C : Finset V} {b w : V} (hw : w∈insert b C) (hwb : w≠b) : w∈C :=
    (Finset.mem_insert.mp hw).resolve_left hwb
theorem qf2 [Fintype V] [DecidableEq V] (hG : G.Connected)
    (hc : 2 < Fintype.card V) (h2 : ¬ Kc0 G 2) :
    ∃ B₁ b₁ B₂ b₂,Ieb0 G B₁ b₁∧Ieb0 G B₂ b₂ ∧
      Disjoint (B₁.erase b₁) (B₂.erase b₂)∧b₁∉B₂.erase b₂∧b₂∉B₁.erase b₁ ∧
      ∃ P : G.Walk b₁ b₂,P.IsPath∧∀ a∈P.support,a∉B₁.erase b₁∧a∉B₂.erase b₂:=by
  obtain ⟨w,hw⟩ : ∃ w,¬ Lk0 G (Finset.univ.erase w):=by
    by_contra hall
    simp only [not_exists,not_not] at hall
    exact h2 (kConn_two_iff.mpr ⟨hc,hall⟩)
  obtain ⟨R,hRs,hRne,⟨v,hvs,hvR⟩,hRcl⟩:=qg6 hw
  have hwR : w∉R:=fun h'=>Finset.notMem_erase w _ (hRs h')
  have hcl₁ : ∀ c∈R,∀ d,G.Adj c d→ d∈R∨d=w:=fun c hc d hd=>by
    by_cases hdw : d=w
    · exact Or.inr hdw
    · exact Or.inl (hRcl c hc d (by simp [hdw]) hd)
  have hcl₂ : ∀ c∈Finset.univ.erase w\R,∀ d,G.Adj c d →
      d∈Finset.univ.erase w\R∨d=w:=fun c hc d hd=>by
    by_cases hdw : d=w
    · exact Or.inr hdw
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨by simp [hdw],fun hdR =>
        (Finset.mem_sdiff.mp hc).2 (hRcl d hdR c (Finset.mem_sdiff.mp hc).1 hd.symm)⟩)
  obtain ⟨B₁,b₁,hB₁,hsub₁,hb₁⟩:=qc8 R w hwR hRne hcl₁
  obtain ⟨B₂,b₂,hB₂,hsub₂,hb₂⟩:=qc8 _ w
    (fun h'=>Finset.notMem_erase w _ (Finset.mem_sdiff.mp h').1)
    ⟨v,Finset.mem_sdiff.mpr ⟨hvs,hvR⟩⟩ hcl₂
  have hdisj : Disjoint R (Finset.univ.erase w\R):=Finset.disjoint_sdiff
  have hout₁ : b₁∉B₂.erase b₂:=fun h'=>by
    have h'':=hsub₂ h'
    rcases Finset.mem_insert.mp hb₁ with rfl|hR
    · exact Finset.notMem_erase b₁ _ (Finset.mem_sdiff.mp h'').1
    · exact Finset.disjoint_left.mp hdisj hR h''
  have hout₂ : b₂∉B₁.erase b₁:=fun h'=>by
    have h'':=hsub₁ h'
    rcases Finset.mem_insert.mp hb₂ with rfl|hR
    · exact hwR h''
    · exact Finset.disjoint_right.mp hdisj hR h''
  obtain ⟨P,hP⟩:=(hG.preconnected b₁ b₂).exists_isPath
  refine ⟨B₁,b₁,B₂,b₂,hB₁,hB₂,Disjoint.mono hsub₁ hsub₂ hdisj,hout₁,hout₂,P,hP,
    fun a ha=>⟨qab4 (ql3 hB₁) hP (Finset.notMem_erase _ _) hout₂ a ha,
      qab4 (ql3 hB₂) hP.reverse (Finset.notMem_erase _ _) hout₁ a
        (by simpa using ha)⟩⟩
theorem qag0 [Fintype V] [DecidableEq V] (hG : G.Connected)
    (hc : 2 < Fintype.card V) (c : V) :
    ∃ B b,Ieb0 G B b∧c∉B.erase b∧(Kc0 G 2→ B=Finset.univ):=by
  by_cases h2 : Kc0 G 2
  · exact ⟨_,c,qac0 h2 c,Finset.notMem_erase c _,fun _=>rfl⟩
  · obtain ⟨B₁,b₁,B₂,b₂,hB₁,hB₂,hd,-⟩:=qf2 hG hc h2
    by_cases hc₁ : c∈B₁.erase b₁
    · exact ⟨B₂,b₂,hB₂,Finset.disjoint_left.mp hd hc₁,fun h=>absurd h h2⟩
    · exact ⟨B₁,b₁,hB₁,hc₁,fun h=>absurd h h2⟩
end EndBlocks
section RootedSides
variable {G : SimpleGraph V}
def qar6 (G : SimpleGraph V) (b : V) : Prop :=
  ∃ u v,u≠b∧v≠b∧∀ p : G.Walk u v,b∈p.support
theorem qh7 [Fintype V] [DecidableEq V] (hc : 2 < Fintype.card V)
    (h : ¬ Kc0 G 2) : ∃ b,qar6 G b:=by
  by_contra hno
  refine h (kConn_two_iff.mpr ⟨hc,fun w u hu v hv=>?_⟩)
  by_contra hr
  refine hno ⟨w,u,v,Finset.ne_of_mem_erase hu,Finset.ne_of_mem_erase hv,fun p=>?_⟩
  by_contra hp
  exact hr ⟨p,fun a ha=>Finset.mem_erase.mpr ⟨fun h'=>hp (h' ▸ ha),Finset.mem_univ a⟩⟩
theorem qq0 [Fintype V] [DecidableEq V] {x y b : V} (h : Rt0 G x y)
    (hbx : b≠x) (hby : b≠y) {C : Finset V} (hxC : x∈C) (hyC : y∉C) (hbC : b∉C)
    (hcl : ∀ c∈C,∀ w,G.Adj c w→ w∈C∨w=b) (hlink : Lk0 G C) (hC : C≠{x})
    (hx : x∈insert b C) (hb : b∈insert b C) :
    Rt0 (G.induce ((insert b C : Finset V) : Set V)) ⟨x,hx⟩ ⟨b,hb⟩:=by
  obtain ⟨-,hl⟩:=kConn_two_iff.mp h.2
  have hcard : 2 < (insert b C).card:=by
    rw [Finset.card_insert_of_notMem hbC]
    have : 1 < C.card:=by
      by_contra h'
      exact hC (Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hxC,fun a ha=>Finset.card_le_one.mp (by omega) a ha x hxC⟩)
    omega
  have hyB : y∉insert b C:=by simp [hby.symm,hyC]
  have key : ∀ a d,G.Adj a d→ a∈insert b C→ d∉insert b C→ a=b:=fun a d had ha hd=>by
    rcases Finset.mem_insert.mp ha with rfl|haC
    · rfl
    · rcases hcl a haC d had with h'|rfl
      · exact absurd (Finset.mem_insert_of_mem h') hd
      · exact absurd (Finset.mem_insert_self _ _) hd
  refine qb4 hbx.symm hcard (fun w hw=>?_) hx hb
  by_cases hwb : w=b
  · subst hwb
    rw [Finset.erase_insert hbC]
    exact hlink.mono_graph le_sup_left
  refine qa4 b fun v hv=>?_
  have hr:=hl w b (by simp [Ne.symm hwb]) v (by simp [Finset.ne_of_mem_erase hv])
  have hπ:=hr.proj (H:=G ⊔ edge x b) (t:=(insert b C).erase w)
    (fun a=>if a∈insert b C then a else b)
    (fun a _ d _ had=>?_) (fun a ha=>?_)
  · rwa [ite_eq_left (Finset.mem_insert_self b C),ite_eq_left (Finset.mem_of_mem_erase hv)] at hπ
  · simp only [sup_adj,edge_adj] at had
    rcases had with had|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,-⟩
    · split_ifs with ha hd hd
      · exact Or.inr (Or.inl had)
      · exact Or.inl (key a d had ha hd)
      · exact Or.inl (key d a had.symm hd ha).symm
      · exact Or.inl rfl
    · rw [ite_eq_left hx,ite_eq_right hyB]
      exact Or.inr (Or.inr (by simp [edge_adj,hbx,hbx.symm]))
    · rw [ite_eq_left hx,ite_eq_right hyB]
      exact Or.inr (Or.inr (by simp [edge_adj,hbx,hbx.symm]))
  · split_ifs with ha'
    · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase ha,ha'⟩
    · exact Finset.mem_erase.mpr ⟨Ne.symm hwb,Finset.mem_insert_self b C⟩
theorem qm4 [Fintype V] [DecidableEq V] {x y b : V} (h : Rt0 G x y)
    (hb : qar6 G b) :
    b≠x∧b≠y∧∃ Cx Cy : Finset V,x∈Cx∧y∈Cy∧b∉Cx∧b∉Cy ∧
      Disjoint Cx Cy∧(∀ a,a≠b→ a∈Cx∨a∈Cy) ∧
      (∀ c∈Cx,∀ w,G.Adj c w→ w∈Cx∨w=b) ∧
      (∀ c∈Cy,∀ w,G.Adj c w→ w∈Cy∨w=b)∧Lk0 G Cx∧Lk0 G Cy ∧
      (Cx={x}∨∀ (h₁ : x∈insert b Cx) (h₂ : b∈insert b Cx),
        Rt0 (G.induce ((insert b Cx : Finset V) : Set V)) ⟨x,h₁⟩ ⟨b,h₂⟩) ∧
      (Cy={y}∨∀ (h₁ : b∈insert b Cy) (h₂ : y∈insert b Cy),
        Rt0 (G.induce ((insert b Cy : Finset V) : Set V)) ⟨b,h₁⟩ ⟨y,h₂⟩):=by
  classical
  obtain ⟨u₀,v₀,hu₀,hv₀,hsep⟩:=hb
  obtain ⟨-,hl⟩:=kConn_two_iff.mp h.2
  set t:=Finset.univ.erase b with ht
  have hmt : ∀ a,a≠b→ a∈t:=fun a ha=>Finset.mem_erase.mpr ⟨ha,Finset.mem_univ a⟩
  have hsep' : ¬ Rc0 G t u₀ v₀:=fun ⟨p,hp⟩=>Finset.notMem_erase b _ (hp b (hsep p))
  have hbx : b≠x:=by
    rintro rfl
    exact hsep' (qe3 (Or.inl (Finset.notMem_erase _ _))
      (hl b u₀ (hmt _ hu₀) v₀ (hmt _ hv₀)))
  have hby : b≠y:=by
    rintro rfl
    exact hsep' (qe3 (Or.inr (Finset.notMem_erase _ _))
      (hl b u₀ (hmt _ hu₀) v₀ (hmt _ hv₀)))
  have hxy_or : ∀ a∈t,Rc0 G t a x∨Rc0 G t a y:=fun a ha=>by
    obtain ⟨p,hp⟩:=hl b a ha x (hmt _ hbx.symm)
    obtain ⟨r,hr,q,hqs,hqS,-⟩:=qe9 (fun z=>z=x∨z=y) p (Or.inl rfl)
    obtain ⟨q',hq'⟩:=qai3 (H:=G) id q fun a' ha' d' hd' had=>by
      simp only [sup_adj] at had
      rcases had with had|had
      · exact Or.inr had
      · rw [edge_adj] at had
        obtain ⟨hh,-⟩:=had
        have h1:=hqS a' ha' (by rcases hh with ⟨rfl,-⟩|⟨rfl,-⟩ <;> simp)
        have h2:=hqS d' hd' (by rcases hh with ⟨-,rfl⟩|⟨-,rfl⟩ <;> simp)
        exact Or.inl (h1.trans h2.symm)
    have hreach : Rc0 G t a r:=⟨q',fun z hz=>by
      obtain ⟨z',hz',rfl⟩:=hq' z hz
      exact hp z' (hqs z' hz')⟩
    rcases hr with rfl|rfl
    exacts [Or.inl hreach,Or.inr hreach]
  have hnxy : ¬ Rc0 G t x y:=fun hxy=>hsep' (by
    have hx' : ∀ a∈t,Rc0 G t a x:=fun a ha =>
      (hxy_or a ha).elim id fun h'=>h'.trans hxy.symm
    exact (hx' u₀ (hmt _ hu₀)).trans (hx' v₀ (hmt _ hv₀)).symm)
  have side : ∀ r,r≠b→ r∈t.filter (Rc0 G t r)∧b∉t.filter (Rc0 G t r) ∧
      (∀ c∈t.filter (Rc0 G t r),∀ w,G.Adj c w→ w∈t.filter (Rc0 G t r)∨w=b) ∧
      Lk0 G (t.filter (Rc0 G t r)):=by
    intro r hrb
    set C:=t.filter (Rc0 G t r) with hC
    have hrC : r∈C:=Finset.mem_filter.mpr ⟨hmt _ hrb,Rc0.refl (hmt _ hrb)⟩
    have hcl : ∀ c∈C,∀ w,G.Adj c w→ w∈C∨w=b:=fun c hc w hw=>by
      by_cases hwb : w=b
      · exact Or.inr hwb
      · have hc':=Finset.mem_filter.mp hc
        exact Or.inl (Finset.mem_filter.mpr
          ⟨hmt _ hwb,hc'.2.trans (Rc0.adj hc'.1 (hmt _ hwb) hw)⟩)
    refine ⟨hrC,fun h'=>Finset.notMem_erase b _ (Finset.mem_filter.mp h').1,hcl,
      qa4 r fun a ha=>?_⟩
    obtain ⟨p,hp⟩:=(Finset.mem_filter.mp ha).2
    exact ⟨p,qb9 (D:=(·=b)) hcl p hrC
      (fun z hz hzb=>Finset.notMem_erase b _ (hzb ▸ hp z hz))⟩
  obtain ⟨hxC,hbCx,hclx,hlx⟩:=side x hbx.symm
  obtain ⟨hyC,hbCy,hcly,hly⟩:=side y hby.symm
  have hdisj : Disjoint (t.filter (Rc0 G t x)) (t.filter (Rc0 G t y)) :=
    Finset.disjoint_left.mpr fun a hax hay =>
      hnxy ((Finset.mem_filter.mp hax).2.trans (Finset.mem_filter.mp hay).2.symm)
  refine ⟨hbx,hby,_,_,hxC,hyC,hbCx,hbCy,hdisj,fun a hab=>?_,hclx,hcly,hlx,hly,
    ?_,?_⟩
  · rcases hxy_or a (hmt _ hab) with h'|h'
    · exact Or.inl (Finset.mem_filter.mpr ⟨hmt _ hab,h'.symm⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hmt _ hab,h'.symm⟩)
  · by_cases hCx : t.filter (Rc0 G t x)={x}
    · exact Or.inl hCx
    · exact Or.inr fun h₁ h₂=>qq0 h hbx hby hxC
        (Finset.disjoint_right.mp hdisj hyC) hbCx hclx hlx hCx h₁ h₂
  · by_cases hCy : t.filter (Rc0 G t y)={y}
    · exact Or.inl hCy
    · exact Or.inr fun h₁ h₂=>qo4 (qq0 (qo4 h) hby hbx hyC
        (Finset.disjoint_left.mp hdisj hxC) hbCy hcly hly hCy h₂ h₁)
theorem qai2 [Fintype V] [DecidableEq V] {x y : V} (h : Rt0 G x y)
    (h2 : ¬ Kc0 G 2) {B : Finset V} {b : V} (hB : Ieb0 G B b) :
    x∈B.erase b∨y∈B.erase b:=by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hc,hl⟩:=kConn_two_iff.mp h.2
  by_cases hBu : B=Finset.univ
  · subst hBu
    rcases hB.2.2.2 with h'|h'
    · rw [Finset.card_univ] at h'
      omega
    · exact h2 (kConn_induce_univ_iff.mp h')
  obtain ⟨t,htB⟩ : ∃ t,t∉B:=by
    by_contra hall
    simp only [not_exists,not_not] at hall
    exact hBu (Finset.eq_univ_of_forall hall)
  obtain ⟨i,hiB,hib⟩:=Finset.exists_mem_ne (by have:=hB.2.1;omega : 1 < B.card) b
  obtain ⟨p,hp⟩:=hl b i (by simp [hib]) t (by simp;rintro rfl;exact htB hB.1)
  have hcl : ∀ c∈B.erase b,∀ d,(G ⊔ edge x y).Adj c d→ d∈B.erase b∨d=b :=
    fun c hc d hd=>by
      have hG : G.Adj c d:=by
        simp only [sup_adj,edge_adj] at hd
        rcases hd with hd|⟨⟨rfl,-⟩|⟨rfl,-⟩,-⟩
        exacts [hd,absurd hc hno.1,absurd hc hno.2]
      exact ql3 hB c hc d hG
  exact htB (Finset.mem_of_mem_erase (qb9 (D:=(·=b)) hcl p
    (Finset.mem_erase.mpr ⟨hib,hiB⟩) (fun z hz hzb=>Finset.notMem_erase b _ (hzb ▸ hp z hz))
    t p.end_mem_support))
theorem qak0 [DecidableEq V] {Q : Finset V} {x y : V} (hxy : x≠y) (hxQ : x∉Q)
    (hyQ : y∉Q) (hQ : Lk0 G Q) (hx : ∃ q∈Q,G.Adj x q) (hy : ∃ q∈Q,G.Adj y q)
    (hcut : ∀ w∈Q,∀ C⊆Q.erase w,C.Nonempty →
      (∀ c∈C,∀ d∈Q.erase w,G.Adj c d→ d∈C)→ ∃ c∈C,G.Adj c x∨G.Adj c y)
    (h₁ : x∈insert x (insert y Q)) (h₂ : y∈insert x (insert y Q)) :
    Rt0 (de0 (G.induce ((insert x (insert y Q) : Finset V) : Set V)) ⟨x,h₁⟩ ⟨y,h₂⟩)
      ⟨x,h₁⟩ ⟨y,h₂⟩:=by
  rw [rooted_delEdge_iff]
  obtain ⟨qx,hqx,hxq⟩:=hx
  obtain ⟨qy,hqy,hyq⟩:=hy
  have hle : G≤ G ⊔ edge x y:=le_sup_left
  have hxy' : (G ⊔ edge x y).Adj x y:=Or.inr (by simp [edge_adj,hxy])
  have hcard : 2 < (insert x (insert y Q)).card:=by
    rw [Finset.card_insert_of_notMem (by simp [hxy,hxQ]),Finset.card_insert_of_notMem hyQ]
    have:=Finset.card_pos.mpr ⟨qx,hqx⟩
    omega
  have hQU : ∀ w,w∉Q→ Q⊆(insert x (insert y Q)).erase w:=fun w hw q hq =>
    Finset.mem_erase.mpr ⟨fun h'=>hw (h' ▸ hq),by simp [hq]⟩
  refine qb4 hxy hcard (fun w hw=>?_) h₁ h₂
  have hmem : ∀ v∈(insert x (insert y Q)).erase w,v=x∨v=y∨v∈Q:=fun v hv=>by
    simpa using Finset.mem_of_mem_erase hv
  rcases Finset.mem_insert.mp hw with rfl|hw'
  · have hyU : y∈(insert w (insert y Q)).erase w:=by simp [hxy.symm]
    refine qa4 y fun v hv=>?_
    rcases hmem v hv with rfl|rfl|hvQ
    · exact absurd rfl (Finset.ne_of_mem_erase hv)
    · exact Rc0.refl hyU
    · exact (Rc0.adj hyU (hQU _ hxQ hqy) (hle hyq)).trans
        (((hQ qy hqy v hvQ).mono (hQU _ hxQ)).mono_graph hle)
  rcases Finset.mem_insert.mp hw' with rfl|hwQ
  · have hxU : x∈(insert x (insert w Q)).erase w:=by simp [hxy]
    refine qa4 x fun v hv=>?_
    rcases hmem v hv with rfl|rfl|hvQ
    · exact Rc0.refl hxU
    · exact absurd rfl (Finset.ne_of_mem_erase hv)
    · exact (Rc0.adj hxU (hQU _ hyQ hqx) (hle hxq)).trans
        (((hQ qx hqx v hvQ).mono (hQU _ hyQ)).mono_graph hle)
  have hxU : x∈(insert x (insert y Q)).erase w :=
    Finset.mem_erase.mpr ⟨fun h'=>hxQ (h' ▸ hwQ),by simp⟩
  have hyU : y∈(insert x (insert y Q)).erase w :=
    Finset.mem_erase.mpr ⟨fun h'=>hyQ (h' ▸ hwQ),by simp⟩
  have hQw : Q.erase w⊆(insert x (insert y Q)).erase w:=fun q hq =>
    Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hq,by simp [Finset.mem_of_mem_erase hq]⟩
  refine qa4 x fun v hv=>?_
  rcases hmem v hv with rfl|rfl|hvQ
  · exact Rc0.refl hxU
  · exact Rc0.adj hxU hyU hxy'
  have hvQw : v∈Q.erase w:=Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hv,hvQ⟩
  obtain ⟨R,hRs,hvR,hRcl,hRr⟩:=qg2 (G:=G) (Q.erase w) hvQw
  obtain ⟨c,hcR,hc⟩:=hcut w hwQ R hRs ⟨v,hvR⟩ hRcl
  have hcv : Rc0 (G ⊔ edge x y) _ c v:=(((hRr c hcR).mono hQw).mono_graph hle).symm
  rcases hc with hc|hc
  · exact (Rc0.adj hxU (hQw (hRs hcR)) (hle hc.symm)).trans hcv
  · exact ((Rc0.adj hxU hyU hxy').trans (Rc0.adj hyU (hQw (hRs hcR)) (hle hc.symm))).trans hcv
end RootedSides
section Boundary
variable {Q : SimpleGraph W} {A₁ A₂ : Finset W}
theorem qa8 (i : Fin 2) : i=0∨i=1:=by
  revert i
  decide
def qm8 (A₁ A₂ : Finset W) (i : Fin 2) : Finset W:=if i=0 then A₁ else A₂
@[simp] theorem rootSet_zero : qm8 A₁ A₂ 0=A₁:=by simp [qm8]
@[simp] theorem rootSet_one : qm8 A₁ A₂ 1=A₂:=by simp [qm8]
def bg0 (Q : SimpleGraph W) (A₁ A₂ : Finset W) : SimpleGraph (Fin 2 ⊕ W) where
  Adj a b:=match a,b with
    | Sum.inr u,Sum.inr v=>Q.Adj u v
    | Sum.inl i,Sum.inr u=>u∈qm8 A₁ A₂ i
    | Sum.inr u,Sum.inl i=>u∈qm8 A₁ A₂ i
    | Sum.inl _,Sum.inl _=>False
  symm:=⟨by
    rintro (i|u) (j|v) h
    exacts [h,h,h,h.symm]⟩
  loopless:=⟨by
    rintro (i|u) h
    exacts [h,Q.irrefl h]⟩
@[simp] theorem bnd_adj_inr {u v : W} :
    (bg0 Q A₁ A₂).Adj (Sum.inr u) (Sum.inr v)↔Q.Adj u v:=Iff.rfl
@[simp] theorem bnd_adj_inl_inr {i : Fin 2} {u : W} :
    (bg0 Q A₁ A₂).Adj (Sum.inl i) (Sum.inr u)↔u∈qm8 A₁ A₂ i:=Iff.rfl
@[simp] theorem bnd_adj_inr_inl {i : Fin 2} {u : W} :
    (bg0 Q A₁ A₂).Adj (Sum.inr u) (Sum.inl i)↔u∈qm8 A₁ A₂ i:=Iff.rfl
@[simp] theorem bnd_not_adj_inl {i j : Fin 2} :
    ¬ (bg0 Q A₁ A₂).Adj (Sum.inl i) (Sum.inl j):=id
def qas3 (Q : SimpleGraph W) (A₁ A₂ : Finset W) : Q ↪g bg0 Q A₁ A₂ where
  toFun:=Sum.inr
  inj':=Sum.inr_injective
  map_rel_iff':=Iff.rfl
theorem qv7 {H : SimpleGraph (Fin 2 ⊕ W)} (hle : bg0 Q A₁ A₂≤ H)
    {s : Finset W} {t : Finset (Fin 2 ⊕ W)} {u v : W} (hst : ∀ a∈s,Sum.inr a∈t)
    (h : Rc0 Q s u v) : Rc0 H t (Sum.inr u) (Sum.inr v) :=
  h.proj Sum.inr (fun _ _ _ _ hab=>Or.inr (hle hab)) hst
theorem qw1 [Fintype W] [DecidableEq W] {H : SimpleGraph (Fin 2 ⊕ W)}
    (hle : bg0 Q A₁ A₂≤ H) (hQ : Q.Connected) (hA₁ : A₁.Nonempty)
    (hA₂ : A₂.Nonempty)
    (hw : ∀ w : W,Rc0 H (Finset.univ.erase (Sum.inr w)) (Sum.inl 0) (Sum.inl 1) ∧
      ∀ u,u≠w→ Rc0 H (Finset.univ.erase (Sum.inr w)) (Sum.inl 0) (Sum.inr u)) :
    Kc0 H 2:=by
  obtain ⟨a₁,ha₁⟩:=hA₁
  obtain ⟨a₂,ha₂⟩:=hA₂
  have hQl : ∀ u v : W,Rc0 Q Finset.univ u v:=fun u v =>
    (hQ.preconnected u v).elim fun p=>⟨p,by simp⟩
  refine kConn_two_iff.mpr ⟨?_,fun w=>?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin]
    have:=Fintype.card_pos_iff.mpr ⟨a₁⟩
    omega
  have root : ∀ i j : Fin 2,i≠j→ ∀ a∈qm8 A₁ A₂ j,
      Lk0 H (Finset.univ.erase (Sum.inl i)):=fun i j hij a ha=>by
    have hj : (Sum.inl j : Fin 2 ⊕ W)∈Finset.univ.erase (Sum.inl i):=by simp [Ne.symm hij]
    refine qa4 (Sum.inl j) fun v hv=>?_
    rcases v with k|u
    · have hk : k=j:=by
        rcases qa8 i with rfl|rfl <;> rcases qa8 j with rfl|rfl <;>
          rcases qa8 k with rfl|rfl <;> simp_all
      subst hk
      exact Rc0.refl hj
    · exact (Rc0.adj hj (by simp) (hle (show (bg0 Q A₁ A₂).Adj (Sum.inl j)
        (Sum.inr a) from ha))).trans
        (qv7 hle (fun _ _=>by simp) (hQl a u))
  rcases w with i|w
  · rcases qa8 i with rfl|rfl
    · exact root 0 1 (by simp) a₂ (by simpa using ha₂)
    · exact root 1 0 (by simp) a₁ (by simpa using ha₁)
  refine qa4 (Sum.inl 0) fun v hv=>?_
  rcases v with k|u
  · rcases qa8 k with rfl|rfl
    · exact Rc0.refl (by simp)
    · exact (hw w).1
  · exact (hw w).2 u fun h'=>by simp [h'] at hv
theorem qab3 [Fintype W] [DecidableEq W] (hQ : Q.Connected) (hA₁ : A₁.Nonempty)
    (hA₂ : A₂.Nonempty)
    (hcut : ∀ w : W,∀ C⊆Finset.univ.erase w,C.Nonempty →
      (∀ c∈C,∀ d∈Finset.univ.erase w,Q.Adj c d→ d∈C)→ ∃ c∈C,c∈A₁∨c∈A₂) :
    Rt0 (bg0 Q A₁ A₂) (Sum.inl 0) (Sum.inl 1):=by
  have hle : bg0 Q A₁ A₂≤ bg0 Q A₁ A₂ ⊔ edge (Sum.inl 0) (Sum.inl 1) :=
    le_sup_left
  have hroot : (bg0 Q A₁ A₂ ⊔ edge (Sum.inl 0) (Sum.inl 1)).Adj (Sum.inl 0)
      (Sum.inl 1):=Or.inr (by simp [edge_adj])
  refine ⟨by simp,qw1 hle hQ hA₁ hA₂ fun w=>?_⟩
  have h01 : Rc0 (bg0 Q A₁ A₂ ⊔ edge (Sum.inl 0) (Sum.inl 1))
      (Finset.univ.erase (Sum.inr w)) (Sum.inl 0) (Sum.inl 1) :=
    Rc0.adj (by simp) (by simp) hroot
  refine ⟨h01,fun u hu=>?_⟩
  obtain ⟨R,hRs,huR,hRcl,hRr⟩:=qg2 (G:=Q) (u:=u) (Finset.univ.erase w)
    (by simpa using hu)
  obtain ⟨c,hcR,hc⟩:=hcut w R hRs ⟨u,huR⟩ hRcl
  have hcw : c≠w:=Finset.ne_of_mem_erase (hRs hcR)
  have hcu:=(qv7 hle (t:=Finset.univ.erase (Sum.inr w)) (fun a ha=>by
    simpa using Finset.ne_of_mem_erase ha) (hRr c hcR)).symm
  rcases hc with hc|hc
  · exact (Rc0.adj (by simp) (by simp [hcw]) (hle (show (bg0 Q A₁ A₂).Adj
      (Sum.inl 0) (Sum.inr c) by simpa using hc))).trans hcu
  · exact (h01.trans (Rc0.adj (by simp) (by simp [hcw]) (hle (show (bg0 Q A₁ A₂).Adj
      (Sum.inl 1) (Sum.inr c) by simpa using hc)))).trans hcu
theorem qt7 [Fintype W] [DecidableEq W] (hQ : Kc0 Q 2) (hA₁ : 2≤ A₁.card)
    (hA₂ : 2≤ A₂.card) : Kc0 (bg0 Q A₁ A₂) 2:=by
  obtain ⟨-,hl⟩:=kConn_two_iff.mp hQ
  refine qw1 le_rfl (qc7 hQ) (Finset.card_pos.mp (by omega))
    (Finset.card_pos.mp (by omega)) fun w=>?_
  obtain ⟨a,ha,haw⟩:=Finset.exists_mem_ne hA₁ w
  obtain ⟨b,hb,hbw⟩:=Finset.exists_mem_ne hA₂ w
  have hst : ∀ x∈Finset.univ.erase w,(Sum.inr x : Fin 2 ⊕ W)∈Finset.univ.erase (Sum.inr w) :=
    fun x hx=>by simpa using Finset.ne_of_mem_erase hx
  have h0a : Rc0 (bg0 Q A₁ A₂) (Finset.univ.erase (Sum.inr w)) (Sum.inl 0)
      (Sum.inr a):=Rc0.adj (by simp) (by simp [haw]) (by simpa using ha)
  refine ⟨(h0a.trans (qv7 le_rfl hst (hl w a (by simp [haw]) b (by simp [hbw])))).trans
    (Rc0.adj (by simp [hbw]) (by simp) (by simpa using hb)),fun u hu =>
    h0a.trans (qv7 le_rfl hst (hl w a (by simp [haw]) u (by simp [hu])))⟩
theorem qaq5 :
    ∀ {a b : Fin 2 ⊕ W} (p : (bg0 Q A₁ A₂).Walk a b) (u : W),a=Sum.inr u →
      b=Sum.inl 1→ p.IsPath→ Sum.inl 0∉p.support →
      ∃ u₂∈A₂,∃ m : Q.Walk u u₂,p.length=m.length+1 ∧
        p.support=m.support.map Sum.inr ++ [Sum.inl 1]:=by
  intro a b p
  induction p with
  | nil =>
    intro u hu hb
    exact absurd (hu.symm.trans hb) (by simp)
  | @cons a c b h p ih =>
    intro u hu hb hp h0
    subst hu
    rw [Walk.cons_isPath_iff] at hp
    cases c with
    | inl i =>
      rcases qa8 i with rfl|rfl
      · exact absurd (by simp) h0
      · subst hb
        obtain rfl:=(Walk.isPath_iff_nil.mp hp.1).eq_nil
        exact ⟨u,by simpa using h,Walk.nil,by simp,by simp⟩
    | inr v =>
      obtain ⟨u₂,hu₂,m,hl,hs⟩:=ih v rfl hb hp.1 fun h'=>h0 (by simp [h'])
      exact ⟨u₂,hu₂,Walk.cons (show Q.Adj u v from h) m,by simp [hl],by simp [hs]⟩
theorem qe2 {p : (bg0 Q A₁ A₂).Walk (Sum.inl 0) (Sum.inl 1)}
    (hp : p.IsPath) :
    ∃ u₁∈A₁,∃ u₂∈A₂,∃ m : Q.Walk u₁ u₂,m.IsPath∧p.length=m.length+2 ∧
      p.support=Sum.inl 0 :: (m.support.map Sum.inr ++ [Sum.inl 1]):=by
  have key : ∀ {a b} (p : (bg0 Q A₁ A₂).Walk a b),a=Sum.inl 0→ b=Sum.inl 1 →
      p.IsPath→ ∃ u₁∈A₁,∃ u₂∈A₂,∃ m : Q.Walk u₁ u₂,p.length=m.length+2 ∧
        p.support=Sum.inl 0 :: (m.support.map Sum.inr ++ [Sum.inl 1]):=by
    intro a b p ha hb hp
    cases p with
    | nil=>exact absurd (ha.symm.trans hb) (by simp)
    | @cons _ c _ h p =>
      subst ha
      rw [Walk.cons_isPath_iff] at hp
      cases c with
      | inl i=>exact absurd h bnd_not_adj_inl
      | inr u =>
        obtain ⟨u₂,hu₂,m,hl,hs⟩:=qaq5 p u rfl hb hp.1 hp.2
        exact ⟨u,by simpa using h,u₂,hu₂,m,by simp [hl],by simp [hs]⟩
  obtain ⟨u₁,hu₁,u₂,hu₂,m,hl,hs⟩:=key p rfl rfl hp
  refine ⟨u₁,hu₁,u₂,hu₂,m,?_,hl,hs⟩
  have hnd:=hp.support_nodup
  rw [hs,List.nodup_cons] at hnd
  exact Walk.IsPath.mk' (List.Nodup.of_map Sum.inr (hnd.2.sublist (List.sublist_append_left _ _)))
theorem qam0 {G : SimpleGraph V} (ι : Q ↪g G) {r₀ r₁ : V} (h01 : r₀≠r₁)
    (hr₀ : ∀ u,ι u≠r₀) (hr₁ : ∀ u,ι u≠r₁) (hA₁ : ∀ u∈A₁,G.Adj r₀ (ι u))
    (hA₂ : ∀ u∈A₂,G.Adj (ι u) r₁)
    {p : (bg0 Q A₁ A₂).Walk (Sum.inl 0) (Sum.inl 1)} (hp : p.IsPath) :
    ∃ q : G.Walk r₀ r₁,q.IsPath∧q.length=p.length ∧
      ∀ a∈q.support,a=r₀∨a=r₁∨a∈Set.range ι:=by
  obtain ⟨u₁,hu₁,u₂,hu₂,m,hm,hl,-⟩:=qe2 hp
  have hm' : (m.map ι.toHom).IsPath:=qb8 _ ι.injective hm
  have hmem : ∀ a∈(m.map ι.toHom).support,a∈Set.range ι:=fun a ha=>by
    rw [Walk.support_map,List.mem_map] at ha
    obtain ⟨b,-,rfl⟩:=ha
    exact ⟨b,rfl⟩
  have hn₁ : r₁∉(m.map ι.toHom).support:=fun h'=>by
    obtain ⟨b,hb⟩:=hmem _ h'
    exact hr₁ b hb
  refine ⟨Walk.cons (hA₁ u₁ hu₁) ((m.map ι.toHom).concat (hA₂ u₂ hu₂)),?_,by simp [hl],?_⟩
  · refine (Walk.cons_isPath_iff _ _).mpr ⟨hm'.concat hn₁ _,fun h'=>?_⟩
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at h'
    rcases h' with h'|h'
    · obtain ⟨b,hb⟩:=hmem _ h'
      exact hr₀ b hb
    · exact h01 h'
  · intro a ha
    rw [Walk.support_cons,List.mem_cons,Walk.support_concat,List.mem_append,
      List.mem_singleton] at ha
    rcases ha with rfl|ha|rfl
    exacts [Or.inl rfl,Or.inr (Or.inr (hmem a ha)),Or.inr (Or.inl rfl)]
end Boundary
section Contract
variable {G : SimpleGraph V}
theorem qf4 {Z : Finset V} {v : V} {p : (av0 G Z).Walk none (some v)}
    (hp : p.IsPath) :
    ∃ a∈Z,∃ m : G.Walk a v,m.IsPath∧p.length=m.length+1 ∧
      p.support=none :: m.support.map some:=by
  cases p with
  | @cons _ c _ h q =>
    rw [Walk.cons_isPath_iff] at hp
    cases c with
    | none=>exact absurd h adjoin_not_adj_none
    | some a =>
      obtain ⟨m,hl,hs⟩:=qv2 (qab2 G Z) q a v rfl rfl fun c hc=>by
        cases c with
        | none=>exact absurd hc hp.2
        | some c=>exact ⟨c,rfl⟩
      have hs' : m.support.map some=q.support:=by simpa using hs
      refine ⟨a,h,m,?_,by simp [hl],by simp [hs']⟩
      have hnd:=hp.1.support_nodup
      rw [← hs'] at hnd
      exact Walk.IsPath.mk' (hnd.of_map _)
def cs0 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : SimpleGraph (Option ((S : Set V)ᶜ : Set V)) :=
  av0 (G.induce ((S : Set V)ᶜ)) (Finset.univ.filter fun v=>∃ s∈S,G.Adj v.1 s)
theorem qy7 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {S : Finset V}
    {k : ℕ} (hk : Kc0 G k) (hS : S.Nonempty) (hQ : Kc0 (G.induce ((S : Set V)ᶜ)) (k - 1)) :
    Kc0 (cs0 G S) k:=by
  classical
  obtain ⟨-,hl⟩:=kConn_iff_linked.mp hk
  obtain ⟨hcQ,hlQ⟩:=kConn_iff_linked.mp hQ
  refine kConn_iff_linked.mpr ⟨by rw [Fintype.card_option];omega,fun T hT u hu v hv=>?_⟩
  by_cases hn : none∈T
  · obtain ⟨u,rfl⟩:=Option.ne_none_iff_exists'.mp fun h : u=none =>
      Finset.mem_compl.mp hu (h ▸ hn)
    obtain ⟨v,rfl⟩:=Option.ne_none_iff_exists'.mp fun h : v=none =>
      Finset.mem_compl.mp hv (h ▸ hn)
    have hsub : insert none ((Finset.univ.filter fun a=>some a∈T).map
        Function.Embedding.some)⊆T:=fun o ho=>by
      simp only [Finset.mem_insert,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,
        true_and,Function.Embedding.some_apply] at ho
      rcases ho with rfl|⟨a,ha,rfl⟩
      exacts [hn,ha]
    have hc:=Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp),Finset.card_map] at hc
    exact (hlQ (Finset.univ.filter fun a=>some a∈T) (by omega) u (by simpa using hu) v
      (by simpa using hv)).map
      (qab2 _ _).toHom (fun a ha=>by simpa using ha)
  obtain ⟨s₀,hs₀⟩:=hS
  let π : V→ Option ((S : Set V)ᶜ : Set V):=fun a =>
    if h : a∈S then none else some ⟨a,h⟩
  let ρ : Option ((S : Set V)ᶜ : Set V)→ V:=fun o=>o.elim s₀ Subtype.val
  have hπρ : ∀ o,π (ρ o)=o:=by
    rintro (_|x)
    · simp [π,ρ,hs₀]
    · have hx : x.1∉S:=x.2
      simp [π,ρ,hx]
  have hT₀ : (Finset.univ.filter fun a=>π a∈T).card < k:=by
    refine lt_of_le_of_lt (Finset.card_le_card_of_injOn π (fun a ha=>by simpa using ha)
      fun a ha b hb hab=>?_) hT
    have hna : a∉S:=fun h'=>hn (by simpa [π,h'] using (Finset.mem_filter.mp ha).2)
    have hnb : b∉S:=fun h'=>hn (by simpa [π,h'] using (Finset.mem_filter.mp hb).2)
    simpa [π,hna,hnb] using hab
  have hr:=hl _ hT₀ (ρ u) (by simpa [hπρ] using hu) (ρ v) (by simpa [hπρ] using hv)
  have:=hr.proj (H:=cs0 G S) (t:=Tᶜ) π (fun a _ d _ had=>?_)
    (fun a ha=>by simpa using ha)
  · rwa [hπρ,hπρ] at this
  by_cases ha : a∈S <;> by_cases hd : d∈S
  · exact Or.inl (by simp [π,ha,hd])
  · exact Or.inr (by simpa [π,ha,hd,cs0] using ⟨a,ha,had.symm⟩)
  · exact Or.inr (by simpa [π,ha,hd,cs0] using ⟨d,hd,had⟩)
  · exact Or.inr (by simpa [π,ha,hd,cs0] using had)
theorem qv9 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {S : Finset V}
    {v : ((S : Set V)ᶜ : Set V)} {p : (cs0 G S).Walk none (some v)} (hp : p.IsPath) :
    ∃ s∈S,∃ q : G.Walk s v.1,q.IsPath∧q.length=p.length ∧
      ∀ a∈q.support.tail,a∉S:=by
  obtain ⟨a,ha,m,hm,hl,-⟩:=qf4 hp
  obtain ⟨s,hs,hadj⟩:=(Finset.mem_filter.mp ha).2
  obtain ⟨q,hq,hql,-,hqin⟩:=qd3 _ hm
  refine ⟨s,hs,Walk.cons hadj.symm q,(Walk.cons_isPath_iff _ _).mpr ⟨hq,fun h' =>
    hqin s h' hs⟩,by rw [Walk.length_cons,hql];exact hl.symm,fun b hb=>?_⟩
  rw [Walk.support_cons,List.tail_cons] at hb
  exact hqin b hb
end Contract
section Links
variable {G : SimpleGraph V}
def qai0 (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ A B : G.Walk u v,A.IsPath∧B.IsPath ∧
    (∀ z∈A.support,z∈B.support→ z=u∨z=v)∧3≤ A.length+B.length
theorem qd2 {u v : V} (p : G.Walk u v) (h : u≠v) : 0 < p.length :=
  Nat.pos_of_ne_zero fun h0=>h (Walk.eq_of_length_eq_zero h0)
theorem qo5 {u v : V} : ∀ p : G.Walk u v,p.length=1→ s(u,v)∈p.edges
  | .nil,h=>by simp at h
  | .cons _ .nil,_=>by simp
  | .cons _ (.cons _ _),h=>by simp at h
theorem qai4 [Fintype V] [DecidableEq V] (h : Kc0 G 2) {u v : V} (huv : G.Adj u v) :
    qai0 G u v:=by
  obtain ⟨hc,hl⟩:=kConn_two_iff.mp h
  obtain ⟨t,htu,htv⟩:=qf8 hc u v
  obtain ⟨p₁,hp₁⟩:=hl v u (by simp [huv.ne]) t (by simp [htv])
  obtain ⟨p₂,hp₂⟩:=hl u t (by simp [htu]) v (by simp [huv.ne.symm])
  have hnot : s(u,v)∉(p₁.append p₂).edges:=by
    intro he
    rw [Walk.edges_append,List.mem_append] at he
    rcases he with he|he
    · exact Finset.notMem_erase v _ (hp₁ v (p₁.snd_mem_support_of_mem_edges he))
    · exact Finset.notMem_erase u _ (hp₂ u (p₂.fst_mem_support_of_mem_edges he))
  have hB : 2≤ (p₁.append p₂).bypass.length:=by
    have h0:=qd2 (p₁.append p₂).bypass huv.ne
    by_contra hlt
    exact hnot (Walk.edges_bypass_subset_edges _ (qo5 _ (by omega)))
  refine ⟨Walk.cons huv Walk.nil,(p₁.append p₂).bypass,(Walk.cons_isPath_iff _ _).mpr ⟨Walk.IsPath.nil,
    by simpa using huv.ne⟩,Walk.bypass_isPath _,fun z hz _=>by simpa using hz,?_⟩
  rw [Walk.length_cons,Walk.length_nil]
  omega
theorem qv4 [DecidableEq V] {u v w x : V} {R₁ R₂ : G.Walk u w} (hR₁ : R₁.IsPath)
    (hR₂ : R₂.IsPath) (hR : ∀ z∈R₁.support,z∈R₂.support→ z=u∨z=w) (huw : u≠w)
    (huv : u≠v) (hvw : G.Adj v w) (hx : x∈R₁.support) (hxw : x≠w) {Q₁ : G.Walk v x}
    (hQ₁ : Q₁.IsPath) (hQS : ∀ z∈Q₁.support,z∈R₁.support∨z∈R₂.support→ z=x) :
    qai0 G u v:=by
  have hvR₂ : v∉R₂.support:=fun hv=>by
    have hvx:=hQS v Q₁.start_mem_support (Or.inr hv)
    rcases hR v (hvx ▸ hx) hv with h'|h'
    exacts [huv h'.symm,hvw.ne h']
  have hT:=hR₁.takeUntil hx
  have hwT : w∉(R₁.takeUntil x hx).support :=
    Walk.endpoint_notMem_support_takeUntil hR₁ hx hxw.symm
  have hTR : ∀ z∈(R₁.takeUntil x hx).support,z∈R₁.support:=fun z hz =>
    R₁.support_takeUntil_subset_support hx hz
  obtain ⟨hB,-,-⟩:=qa3 hT hQ₁.reverse fun z hz₁ hz₂ =>
    hQS z (by simpa using hz₂) (Or.inl (hTR z hz₁))
  refine ⟨R₂.concat hvw.symm,_,hR₂.concat hvR₂ hvw.symm,hB,fun z hz₁ hz₂=>?_,?_⟩
  · rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hz₁
    rcases hz₁ with hz₁|rfl
    · rw [Walk.mem_support_append_iff] at hz₂
      rcases hz₂ with hz₂|hz₂
      · rcases hR z (hTR z hz₂) hz₁ with h'|rfl
        · exact Or.inl h'
        · exact absurd hz₂ hwT
      · have hzx:=hQS z (by simpa using hz₂) (Or.inr hz₁)
        rcases hR z (hzx ▸ hx) hz₁ with h'|h'
        exacts [Or.inl h',absurd (hzx ▸ h') hxw]
    · exact Or.inr rfl
  · have h1:=qd2 R₂ huw
    have h2:=qd2 ((R₁.takeUntil x hx).append Q₁.reverse) huv
    rw [Walk.length_concat]
    omega
theorem qy2 [Fintype V] [DecidableEq V] (h : Kc0 G 2) {u v : V} (huv : u≠v) :
    qai0 G u v:=by
  obtain ⟨-,hl⟩:=kConn_two_iff.mp h
  obtain ⟨p⟩:=(qc7 h).preconnected v u
  induction p with
  | nil=>exact absurd rfl huv
  | @cons v w u hvw p ih =>
    by_cases hwu : w=u
    · subst hwu
      exact qai4 h hvw.symm
    obtain ⟨R₁,R₂,hR₁,hR₂,hR,-⟩:=ih (Ne.symm hwu)
    obtain ⟨Q,hQ⟩:=hl w v (by simp [hvw.ne]) u (by simp [Ne.symm hwu])
    obtain ⟨x,hxS,Q₁,hQ₁s,hQ₁S,hQ₁p⟩:=qe9
      (fun z=>z∈R₁.support∨z∈R₂.support) Q.bypass (Or.inl R₁.start_mem_support)
    have hQ₁:=hQ₁p Q.bypass_isPath
    have hxw : x≠w:=fun hxw=>Finset.notMem_erase w _
      (hxw ▸ hQ x (Q.support_bypass_subset_support (hQ₁s x Q₁.end_mem_support)))
    rcases hxS with hx|hx
    · exact qv4 hR₁ hR₂ hR (Ne.symm hwu) huv hvw hx hxw hQ₁ hQ₁S
    · exact qv4 hR₂ hR₁ (fun z h₂ h₁=>hR z h₁ h₂) (Ne.symm hwu) huv hvw hx hxw hQ₁
        fun z hz hS=>hQ₁S z hz hS.symm
theorem qv3 [Fintype V] [DecidableEq V] (h : Kc0 G 2) {A B : Finset V}
    (hA : 2≤ A.card) (hB : 2≤ B.card) :
    ∃ a₁∈A,∃ a₂∈A,∃ b₁∈B,∃ b₂∈B,a₁≠a₂∧b₁≠b₂ ∧
      ∃ (P₁ : G.Walk a₁ b₁) (P₂ : G.Walk a₂ b₂),P₁.IsPath∧P₂.IsPath ∧
        ∀ z∈P₁.support,z∉P₂.support:=by
  obtain ⟨P,R,hP,hR,hPR,-⟩:=qy2 (qt7 h hA hB)
    (by simp : (Sum.inl 0 : Fin 2 ⊕ V)≠Sum.inl 1)
  obtain ⟨a₁,ha₁,b₁,hb₁,m₁,hm₁,-,hs₁⟩:=qe2 hP
  obtain ⟨a₂,ha₂,b₂,hb₂,m₂,hm₂,-,hs₂⟩:=qe2 hR
  have hdisj : ∀ z∈m₁.support,z∉m₂.support:=fun z hz₁ hz₂=>by
    have:=hPR (Sum.inr z) (by rw [hs₁];simp [hz₁]) (by rw [hs₂];simp [hz₂])
    simp at this
  exact ⟨a₁,ha₁,a₂,ha₂,b₁,hb₁,b₂,hb₂,
    fun h'=>hdisj a₁ m₁.start_mem_support (h' ▸ m₂.start_mem_support),
    fun h'=>hdisj b₁ m₁.end_mem_support (h' ▸ m₂.end_mem_support),m₁,m₂,hm₁,hm₂,hdisj⟩
theorem qy1 [Fintype V] [DecidableEq V] (h : Kc0 G 2) {a₁ a₂ b₁ b₂ : V}
    (ha : a₁≠a₂) (hb : b₁≠b₂) :
    (∃ (P₁ : G.Walk a₁ b₁) (P₂ : G.Walk a₂ b₂),P₁.IsPath∧P₂.IsPath ∧
      ∀ z∈P₁.support,z∉P₂.support) ∨
    (∃ (P₁ : G.Walk a₁ b₂) (P₂ : G.Walk a₂ b₁),P₁.IsPath∧P₂.IsPath ∧
      ∀ z∈P₁.support,z∉P₂.support):=by
  obtain ⟨c₁,hc₁,c₂,hc₂,d₁,hd₁,d₂,hd₂,hc,hd,P₁,P₂,hP₁,hP₂,hP⟩ :=
    qv3 h (Finset.card_pair ha).ge (Finset.card_pair hb).ge
  have hP' : ∀ z∈P₂.support,z∉P₁.support:=fun z h₂ h₁=>hP z h₁ h₂
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc₁ hc₂ hd₁ hd₂
  rcases hc₁ with rfl|rfl <;> rcases hc₂ with rfl|rfl <;> rcases hd₁ with rfl|rfl <;>
    rcases hd₂ with rfl|rfl
  all_goals first
    | exact absurd rfl hc
    | exact absurd rfl hd
    | exact Or.inl ⟨P₁,P₂,hP₁,hP₂,hP⟩
    | exact Or.inr ⟨P₁,P₂,hP₁,hP₂,hP⟩
    | exact Or.inl ⟨P₂,P₁,hP₂,hP₁,hP'⟩
    | exact Or.inr ⟨P₂,P₁,hP₂,hP₁,hP'⟩
end Links
end DeanK5
end M2

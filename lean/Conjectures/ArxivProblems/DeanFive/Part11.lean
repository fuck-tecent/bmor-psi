import Conjectures.ArxivProblems.DeanFive.Part10

/-
Copyright 2026 AkiRA-COM-FP and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Original proof https://github.com/lefttosolve2/open-math-agents/blob/fe4bee13eff805303eeb4f012289d67b732cf65b/proofs/Arxiv.2605.02731.dean_conjecture.variants.five.lean
Original contribution https://github.com/lefttosolve2/open-math-agents/pull/4803
Adapted for the frozen Dean k=5 statement and Mathlib 4.36.
The proof was split into modules. The cycle-length definition is included locally.
-/

section M11
namespace DeanK5
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y : V} {z : Option V} {q : ℕ}
namespace Fa
open Cb
omit [Fintype V] [DecidableRel G.Adj] in
theorem qae9 {A B : Finset V} {p n a b d e : ℕ}
    (hp : 1≤ p) (hn : 1≤ n) (hab : 2≤ a+b)
    (hd : d=1∨d=2) (he : e=1∨e=2)
    (h : ∀ j : Fin n,∃ t,Pi0 G (insert t B) t y (b+j.val*e) ∧
      ∀ i : Fin p,Pi0 G A x t (a+i.val*d)) (hAB : Disjoint A B) :
    Adm0 G x y (p+n - 1):=by
  classical
  obtain ⟨c,f,hc,hf,hs⟩:=qi9 hp hn hd he a b
  refine ⟨c,f,hab.trans hc,hf,fun k=>?_⟩
  obtain ⟨i,j,hij⟩:=hs k
  obtain ⟨t,⟨Q,hQ,hlQ,hsQ⟩,hP⟩:=h j
  obtain ⟨P,hP,hlP,hsP⟩:=hP i
  have hj:=qa3 hP hQ fun v hv hw =>
    (Finset.mem_insert.mp (hsQ v hw)).resolve_right (Finset.disjoint_left.mp hAB (hsP v hv))
  exact ⟨P.append Q,hj.1,by rw [hj.2.1,hlP,hlQ,hij]⟩
theorem qa1 (W : Wc0 G x y z) {v : V} (hv : v∈W.C) :
    v∉W.core.verts :=
  (Finset.mem_sdiff.mp (qe7 (W.hC_eq ▸ hv))).2
theorem qc2 (W : Wc0 G x y z) : y∈W.C:=by
  rw [W.hC_eq]
  exact mem_compIn.mpr (Rc0.refl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,W.core.y_notMem_verts⟩))
theorem linked (W : Wc0 G x y z) : Lk0 G W.C :=
  W.hC_eq.symm ▸ qk3
theorem qh9 (W : Wc0 G x y z) {v w : V} (hv : v∈W.C) (h : G.Adj v w) :
    w∈W.C∨w∈W.core.verts:=by
  rw [W.hC_eq] at hv ⊢
  exact (qo6 hv h).imp_right fun h=>by simpa using h
theorem mem_neighbors_in {C : Finset V} {u v : V} :
    v∈G.neighborFinset u∩C↔G.Adj u v∧v∈C:=by
  rw [Finset.mem_inter,mem_neighborFinset]
theorem qab6 (W : Wc0 G x y z) {v : V} (hv : v∈W.C) : v≠x :=
  (qa0 W.core.x_mem_verts (qa1 W hv)).symm
theorem qj4 (W : Wc0 G x y z) {v : V} (hv : v∈W.C) :
    G.degree v=(G.neighborFinset v∩W.C).card+(G.neighborFinset v∩W.core.verts).card:=by
  have hd : Disjoint (G.neighborFinset v∩W.C) (G.neighborFinset v∩W.core.verts) :=
    Finset.disjoint_left.mpr fun _ h h' =>
      qa1 W (Finset.mem_inter.mp h).2 (Finset.mem_inter.mp h').2
  have hu : (G.neighborFinset v∩W.C)∪(G.neighborFinset v∩W.core.verts) =
      G.neighborFinset v:=by
    ext w
    simp only [Finset.mem_union,Finset.mem_inter,mem_neighborFinset]
    exact ⟨fun h=>h.elim And.left And.left,
      fun h=>(qh9 W hv h).elim (fun hw=>Or.inl ⟨h,hw⟩) (fun hw=>Or.inr ⟨h,hw⟩)⟩
  rw [← card_neighborFinset_eq_degree,← Finset.card_union_of_disjoint hd,hu]
theorem qt2 (W : Wc0 G x y z) {u v : V} (hu : u∈W.C) (hv : v∈W.C) :
    ∃ n,Pi0 G W.C u v n:=by
  classical
  obtain ⟨P,hP⟩:=linked W u hu v hv
  exact ⟨_,P.bypass,P.bypass_isPath,rfl,fun a ha=>hP a (P.support_bypass_subset_support ha)⟩
omit [DecidableRel G.Adj] in
theorem qy3 {D : Finset V} {s : V} (hK : Kc0 G 2)
    (hxs : x≠s) (hx : x∈Dᶜ) (hs : s∈Dᶜ) (hc : 2 < Dᶜ.card)
    (hout : ∀ v∈D,∀ w,G.Adj v w→ w∈D∨w=x∨w=s) :
    Rt0 (G.induce (Dᶜ : Finset V)) ⟨x,hx⟩ ⟨s,hs⟩:=by
  classical
  refine qb4 hxs hc (fun w _ u hu v hv=>?_) hx hs
  let r:=if w=x then s else x
  have hr : r∈Dᶜ.erase w:=by
    by_cases he : w=x
    · simpa [r,he,hxs.symm] using hs
    · simpa [r,he,Ne.symm he] using hx
  let f:=fun a : V=>if a∈D then r else a
  have houtside (a : V) (ha : a∈Dᶜ.erase w) : f a=a :=
    ite_eq_right (Finset.mem_compl.mp (Finset.mem_of_mem_erase ha))
  have hedge (a : V) (ha : a∈D) (b : V) (hb : b∉D) (hbw : b≠w) (hab : G.Adj a b) :
      f a=f b∨(G ⊔ edge x s).Adj (f a) (f b):=by
    simp only [f,ite_eq_left ha,ite_eq_right hb]
    rcases (hout a ha b hab).resolve_left hb with rfl|rfl
    · exact Or.inl (ite_eq_right (Ne.symm hbw))
    · by_cases he : w=x
      · exact Or.inl (ite_eq_left he)
      · exact Or.inr (Or.inr (by simp [r,he,edge_adj,hxs]))
  have hreach:=(kConn_two_iff.mp hK).2 w u (by simp [Finset.ne_of_mem_erase hu]) v
    (by simp [Finset.ne_of_mem_erase hv])
  have hproj : Rc0 (G ⊔ edge x s) (Dᶜ.erase w) (f u) (f v):=by
    apply hreach.proj f
    · intro a ha b hb hab
      by_cases haD : a∈D <;> by_cases hbD : b∈D
      · exact Or.inl (by simp [f,haD,hbD])
      · exact hedge a haD b hbD (Finset.ne_of_mem_erase hb) hab
      · exact (hedge b hbD a haD (Finset.ne_of_mem_erase ha) hab.symm).elim
          (Or.inl ∘ Eq.symm) (Or.inr ∘ Adj.symm)
      · simpa [f,haD,hbD] using
          (Or.inr (Or.inl hab) : a=b∨(G ⊔ edge x s).Adj a b)
    · intro a ha
      by_cases haD : a∈D
      · simpa [f,haD] using hr
      · simp [f,haD,Finset.ne_of_mem_erase ha]
  rwa [houtside u hu,houtside v hv] at hproj
end Fa
open Fa Cb in
theorem qp5 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q)
    (W : Wc0 G x y z) (hS : W.core.S.card=1) :
    ∃ v∈W.C,∃ t∈W.core.T,G.Adj v t:=by
  classical
  by_contra hT
  obtain ⟨s,hs⟩:=Finset.card_eq_one.mp hS
  have hsS : s∈W.core.S:=hs.symm ▸ Finset.mem_singleton_self s
  have hxs : x≠s:=fun e=>W.core.x_notMem_S (e ▸ hsS)
  have hsub : W.core.verts⊆W.Cᶜ:=fun v hv =>
    Finset.mem_compl.mpr fun hc=>qa1 W hc hv
  have hx:=hsub W.core.x_mem_verts
  have hs':=hsub (W.core.S_subset_verts hsS)
  have hout (v : V) (hv : v∈W.C) (w : V) (h : G.Adj v w) :
      w∈W.C∨w=x∨w=s:=by
    refine (qh9 W hv h).imp_right fun hw=>?_
    rw [Cc0.mem_verts,hs,Finset.mem_singleton] at hw
    exact hw.elim Or.inl fun hw=>Or.inr (hw.resolve_right fun ht=>hT ⟨v,hv,w,ht,h⟩)
  have hTc:=W.core.two_le_T
  have hTs : W.core.T⊆W.Cᶜ:=fun _ ht=>hsub (W.core.T_subset_verts ht)
  have hc : 2 < W.Cᶜ.card:=by
    have hle:=Finset.card_le_card (Finset.insert_subset hx hTs)
    rw [Finset.card_insert_of_notMem W.core.x_notMem_T] at hle
    omega
  have hsize:=card_lt_of_notMem (s:=W.Cᶜ) (Finset.notMem_compl.mpr (qc2 W))
  obtain ⟨t₁,ht₁,t₂,ht₂,hne⟩:=Finset.one_lt_card.mp (by omega : 1 < W.core.T.card)
  have ht (t : V) (ht : t∈W.core.T) : t≠x∧t≠s :=
    ⟨qa0 ht W.core.x_notMem_T,fun e=>Finset.disjoint_left.mp W.core.disj hsS (e ▸ ht)⟩
  have hwit : ∃ t∈W.Cᶜ,t≠x∧t≠s∧z≠some t:=by
    by_cases ht₁z : z=some t₁
    · exact ⟨t₂,hTs ht₂,(ht _ ht₂).1,(ht _ ht₂).2,
        fun e=>hne (Option.some.inj (ht₁z.symm.trans e))⟩
    · exact ⟨t₁,hTs ht₁,(ht _ ht₁).1,(ht _ ht₁).2,ht₁z⟩
  have hA:=induce_call (ih.toAt hq4) W.Cᶜ hx hs' z hHyp.1
    (qy3 W.hK hxs hx hs' hc hout) (by omega) (fun u hu hux hus huz =>
      ⟨hHyp.2.2.2 u hux (qa0 (qc2 W) (Finset.mem_compl.mp hu)).symm huz,
        fun w huw=>Finset.mem_compl.mpr fun hw =>
          ((hout w hw u huw.symm).resolve_left (Finset.mem_compl.mp hu)).elim hux hus⟩) hwit
  obtain ⟨c,hc,d,hd,hdx,hcd⟩:=qr3 W.hK (qc2 W)
    (qa1 W · (W.core.T_subset_verts ht₁))
    (fun e=>qa1 W (qc2 W) (e ▸ W.core.x_mem_verts))
    (ht _ ht₁).1
  have hds:=((hout c hc d hcd).resolve_left hd).resolve_left hdx
  subst d
  obtain ⟨n,hP⟩:=qt2 W hc (qc2 W)
  obtain ⟨Q,hQ,-,hQs⟩:=hP.cons hcd.symm (Finset.mem_compl.mp hs')
  exact hfail (qr4 hA Q hQ fun v hv hv' =>
    (Finset.mem_insert.mp (hQs v hv)).resolve_right (Finset.mem_compl.mp hv'))
namespace Fa
omit [Fintype V] [DecidableRel G.Adj] in
theorem qaf0 (H : Cc0 G x y) :
    ∃ a d : ℕ,1≤ a∧(d=1∨d=2) ∧
      ∀ t∈H.T,∀ i : Fin (H.ell+1),Pi0 G H.verts x t (a+i.val*d):=by
  cases hk : H.kind
  · refine ⟨1,1,le_rfl,Or.inl rfl,fun t ht i=>qx1 H hk ht _ ?_⟩
    exact Finset.mem_Icc.mpr ⟨by omega,by have:=i.isLt;omega⟩
  · refine ⟨2,1,by omega,Or.inl rfl,fun t ht i=>ql6 H hk ht _ ?_⟩
    exact Finset.mem_Icc.mpr ⟨by omega,by have:=i.isLt;omega⟩
  · exact ⟨1,2,le_rfl,Or.inr rfl,fun t ht i=>(ql5 H hk ht i).len (by ring)⟩
omit [Fintype V] [DecidableRel G.Adj] in
theorem qaf1 (H : Cc0 G x y) :
    ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
      ∀ s∈H.S,∀ i : Fin H.ell,Pi0 G H.verts x s (a+i.val*d):=by
  cases hk : H.kind
  · refine ⟨2,1,le_rfl,Or.inl rfl,fun s hs _=>?_⟩
    rw [(H.shape1 hk).1] at hs
    exact (Finset.notMem_empty s hs).elim
  · refine ⟨3,1,by omega,Or.inl rfl,fun s hs i=>qh8 H hk hs _ ?_⟩
    exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega,by have:=i.isLt;omega⟩)
  · obtain ⟨t,ht⟩:=Finset.card_pos.mp (by have:=H.two_le_T;omega : 0 < H.T.card)
    exact ⟨2,2,le_rfl,Or.inr rfl,fun s hs i =>
      ((qr0 H hk hs ht i).mono (Finset.erase_subset _ _)).len (by ring)⟩
theorem qag4 (W : Wc0 G x y z) {n b e : ℕ} (hn : 1≤ n) (hb : 1≤ b)
    (he : e=1∨e=2)
    (h : ∀ j : Fin n,∃ t∈W.core.T,Pi0 G (insert t W.C) t y (b+j.val*e)) :
    Adm0 G x y (W.core.ell+1+n - 1):=by
  obtain ⟨a,d,ha,hd,hP⟩:=qaf0 W.core
  exact qae9 (by omega) hn (by omega) hd he
    (fun j=>(h j).imp fun t ⟨ht,hQ⟩=>⟨hQ,hP t ht⟩)
    (Finset.disjoint_left.mpr fun _ hv hc=>qa1 W hc hv)
theorem qal6 (W : Wc0 G x y z) {n b e : ℕ} (hn : 1≤ n) (hp : 1≤ W.core.ell)
    (he : e=1∨e=2)
    (h : ∀ j : Fin n,∃ s∈W.core.S,Pi0 G (insert s W.C) s y (b+j.val*e)) :
    Adm0 G x y (W.core.ell+n - 1):=by
  obtain ⟨a,d,ha,hd,hP⟩:=qaf1 W.core
  exact qae9 hp hn (by omega) hd he
    (fun j=>(h j).imp fun s ⟨hs,hQ⟩=>⟨hQ,hP s hs⟩)
    (Finset.disjoint_left.mpr fun _ hv hc=>qa1 W hc hv)
theorem qac2 (W : Wc0 G x y z) {t : V} (ht : W.isFlat=some t) :
    Ifo0 W.base W.core t∧Ft0 z W.base t:=by
  simpa only [ht] using W.h_mode
theorem qaq8 (W : Wc0 G x y z) {t : V} (ht : W.isFlat=some t) :
    G.neighborFinset y∩W.C={t}:=by
  obtain ⟨hf,htr⟩:=qac2 W ht
  have hNy:=htr.2.2.2.2.1
  ext v
  rw [Finset.mem_inter,Finset.mem_singleton,hNy]
  constructor
  · rintro ⟨hv,hvC⟩
    by_contra hne
    apply qa1 W hvC
    exact W.core.T_subset_verts (hf.2.2.2.1.symm ▸ Finset.mem_erase.mpr ⟨hne,hv⟩)
  · rintro rfl
    have hyt : G.Adj y v:=(mem_neighborFinset _ _ _).mp (hNy.symm ▸ hf.2.1)
    exact ⟨hf.2.1,W.hC_eq.symm ▸ mem_compIn.mpr (Rc0.adj
      (by simp [W.core.y_notMem_verts]) (by simp [hf.t₀_notMem]) hyt)⟩
theorem qap2 (W : Wc0 G x y z) {t s : V} (ht : W.isFlat=some t)
    (hs : s∈W.base.S) (hS : W.core.S=W.base.S.erase s) :
    3≤ (G.neighborFinset t∩W.C).card:=by
  obtain ⟨hf,htr⟩:=qac2 W ht
  have hyt:=mem_neighbors_in.mp
    ((qaq8 W ht).symm ▸ Finset.mem_singleton_self t)
  have hts:=(W.base.shape3 hf.1).2.2.2.2.2 s hs t hf.2.1
  have hsH : s∉W.core.verts:=by
    rw [Cc0.mem_verts,hS]
    exact fun h=>h.elim (qa0 hs W.base.x_notMem_S) fun h =>
      h.elim (Finset.notMem_erase _ _) (fun h=>Finset.disjoint_left.mp W.base.disj hs (hf.T_subset h))
  obtain ⟨d,d₀,hD,hd₀,hdy,-⟩:=htr.2.2.2.2.2.2
  have hd₀H : d₀∉W.base.verts:=Finset.mem_compl.mp hD.right_mem
  have hd₀y : d₀≠y:=fun e=>hdy (htr.2.2.1 d (e ▸ hD.symm))
  have hin (v : V) (hv : G.Adj t v) (hvH : v∉W.core.verts) :
      v∈G.neighborFinset t∩W.C :=
    mem_neighbors_in.mpr ⟨hv,(qh9 W hyt.2 hv).resolve_right hvH⟩
  have hy:=hin y hyt.1.symm W.core.y_notMem_verts
  have hsub : ({y,s,d₀} : Finset V)⊆G.neighborFinset t∩W.C :=
    Finset.insert_subset hy (Finset.insert_subset (hin s hts.symm hsH)
      (Finset.singleton_subset_iff.mpr (hin d₀ hd₀.symm (fun h=>hd₀H (hf.verts_subset h)))))
  have hcard:=Finset.card_le_card hsub
  have hsd : s≠d₀:=qa0 (W.base.S_subset_verts hs) hd₀H
  rw [Finset.card_insert_of_notMem (qf5
    (qa0 hs W.base.y_notMem_S).symm hd₀y.symm),Finset.card_pair hsd] at hcard
  exact hcard
theorem qy9 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q)
    (W : Wc0 G x y z) {b zv : V} (hz : z=some zv) (hzC : zv∈W.C) (hzy : zv≠y)
    (hleaf : G.neighborFinset zv∩W.C={b})
    (hT : ∀ t∈W.core.T,¬ G.Adj zv t) : ∃ s∈W.core.S,G.Adj zv s:=by
  have hzx:=qab6 W hzC
  obtain ⟨v,hv,hvb⟩:=Cb.exists_adj_ne W.hK zv b
  have hv' : v∉W.C:=fun hvC=>hvb (Finset.mem_singleton.mp (hleaf ▸
    mem_neighbors_in.mpr ⟨hv,hvC⟩))
  rcases Cc0.mem_verts.mp ((qh9 W hzC hv).resolve_left hv') with rfl|hs|ht
  · exact (qf3 ih hHyp hq4 hfail zv hz hzx hzy hv.symm).elim
  · exact ⟨v,hs,hv⟩
  · exact (hT v ht hv).elim
omit [Fintype V] [DecidableRel G.Adj] in
theorem qv1 {A D : Finset V} {c v : V} (hc : c∉D) (hv : v∉D)
    (hD : ∀ a∈D,∀ w∈A,G.Adj a w→ w∈D∨w=c)
    {P : G.Walk c v} (hP : P.IsPath) (hA : ∀ a∈P.support,a∈A) :
    ∀ a∈P.support,a∉D:=by
  cases P with
  | nil=>simpa using hc
  | cons h Q =>
    rw [Walk.cons_isPath_iff] at hP
    intro a ha haD
    rw [Walk.support_cons,List.mem_cons] at ha
    rcases ha with rfl|ha
    · exact hc haD
    · apply hv
      apply qb9 (D:=fun w=>w∉A∨w=c)
        (fun u hu w huw=>by
          by_cases hw : w∈A
          · exact (hD u hu w hw huw).imp_right Or.inr
          · exact Or.inr (Or.inl hw)) (Q.dropUntil a ha) haD _ _ (Walk.end_mem_support _)
      intro w hw
      have hwQ:=Q.support_dropUntil_subset_support ha hw
      exact fun e=>e.elim (fun e=>e (hA w (by simp [hwQ]))) (fun e=>hP.2 (e ▸ hwQ))
theorem qap1 (W : Wc0 G x y z) {b zv : V} (hbC : b∈W.C)
    (hzC : zv∈W.C) (hby : b≠y) (hzy : zv≠y) (hleaf : G.neighborFinset zv∩W.C={b})
    (hb2 : (G.neighborFinset b∩W.C).card=2) :
    ∃ c∈W.C,∃ n,G.Adj b zv∧G.Adj b c∧c≠zv ∧
      G.neighborFinset b∩W.C={zv,c}∧Pi0 G ((W.C.erase zv).erase b) c y n:=by
  classical
  have hzb:=(mem_neighbors_in.mp (hleaf.symm ▸ Finset.mem_singleton_self b)).1
  have hzm:=mem_neighbors_in.mpr ⟨hzb.symm,hzC⟩
  obtain ⟨c,hc,hcz⟩:=Finset.exists_mem_ne (by omega : 1 < (G.neighborFinset b∩W.C).card) zv
  have he:=Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hzm (Finset.singleton_subset_iff.mpr hc))
    (by rw [hb2,Finset.card_pair hcz.symm])
  obtain ⟨hbc,hcC⟩:=mem_neighbors_in.mp hc
  obtain ⟨n,P,hP,hl,hPs⟩:=qt2 W hcC (qc2 W)
  have hav (a : V) (ha : a∈P.support) : a∉({b,zv} : Finset V) :=
    qv1 (by simp [hbc.ne.symm,hcz]) (by simp [hby.symm,hzy.symm])
      (fun u hu w hw huw=>by
        rcases Finset.mem_insert.mp hu with rfl|hu
        · have hw':=Finset.mem_insert.mp (he.symm ▸ mem_neighbors_in.mpr ⟨huw,hw⟩)
          exact hw'.elim (fun e=>Or.inl (by simp [e])) (fun e=>Or.inr (Finset.mem_singleton.mp e))
        · rw [Finset.mem_singleton.mp hu] at huw
          have e:=Finset.mem_singleton.mp (hleaf ▸ mem_neighbors_in.mpr ⟨huw,hw⟩)
          exact Or.inl (by simp [e])) hP hPs a ha
  exact ⟨c,hcC,n,hzb.symm,hbc,hcz,he.symm,P,hP,hl,
    fun a ha=>by simpa [and_assoc] using And.intro (hav a ha) (hPs a ha)⟩
theorem qk8 (W : Wc0 G x y z) {b : V}
    (h : ∀ v∈W.C,v=y∨v=b∨z=some v) :
    (W.C.filter (fun v=>v≠y∧z≠some v)).card≤ 1:=by
  simpa using (Finset.card_le_card (t:={b}) fun v hv=>by
    obtain ⟨hvC,hvy,hvz⟩:=Finset.mem_filter.mp hv
    exact Finset.mem_singleton.mpr ((h v hvC).resolve_left hvy |>.resolve_right hvz) :
      (W.C.filter (fun v=>v≠y∧z≠some v)).card≤ ({b} : Finset V).card)
theorem qy0 (W : Wc0 G x y z)
    (h : (W.C.filter (fun v=>v≠y∧z≠some v)).card≤ 1) :
    W.isFlat=none∧W.core=W.base:=by
  cases hf : W.isFlat with
  | none=>exact ⟨rfl,(show W.core=W.base∧_ by simpa only [hf] using W.h_mode).1⟩
  | some t =>
    have:=W.h_flat_large t hf
    omega
theorem qr9 (W : Wc0 G x y z) {b zv c : V}
    (hz : z=some zv) (hzy : zv≠y)
    (hleaf : G.neighborFinset zv∩W.C={b})
    (hpair : G.neighborFinset b∩W.C={zv,c}) : W.isFlat≠some b:=by
  classical
  intro hf
  have hy:=qaq8 W hf
  have hyb:=(mem_neighbors_in.mp (hy.symm ▸ Finset.mem_singleton_self b)).1
  have hc : c=y:=by
    have h:=Finset.mem_insert.mp (hpair ▸ mem_neighbors_in.mpr ⟨hyb.symm,qc2 W⟩)
    exact (Finset.mem_singleton.mp (h.resolve_left hzy.symm)).symm
  subst c
  have hsub : W.C⊆{y,b,zv}:=by
    intro v hv
    obtain ⟨P,hP⟩:=linked W y (qc2 W) v hv
    refine qb9 (D:=fun w=>w∉W.C) (fun a ha w haw=>?_)
      P (Finset.mem_insert_self _ _) (fun a ha h=>h (hP a ha)) v P.end_mem_support
    by_cases hw : w∈W.C
    · left
      have h:=mem_neighbors_in.mpr ⟨haw,hw⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl <;>
        simp_all only [Finset.mem_insert,Finset.mem_singleton] <;> tauto
    · exact Or.inr hw
  have hord (v : V) (hv : v∈W.C) : v=y∨v=b∨z=some v:=by
    have hm : v=y∨v=b∨v=zv:=by simpa using hsub hv
    rcases hm with rfl|rfl|rfl <;> simp [hz]
  simp [(qy0 W (qk8 W hord)).1] at hf
theorem qw0 (W : Wc0 G x y z) {b c : V}
    (hbC : b∈W.C) (hby : b≠y) (hbc : G.Adj b c) (hbflat : W.isFlat≠some b)
    (he : (G.neighborFinset b∩W.core.verts).card=W.core.ell+1)
    (hc2 : (G.neighborFinset c∩W.C).card < 3) : W.isFlat≠some c:=by
  classical
  intro hc
  obtain ⟨hf,_⟩:=qac2 W hc
  rcases hf.2.2.2.2 with ⟨_,s,hs,hS⟩|⟨_,hS⟩
  · have:=qap2 W hc hs hS
    omega
  have hcB : c∈W.base.verts:=W.base.T_subset_verts hf.2.1
  have hbB : b∉W.base.verts:=by
    intro hb
    apply qa1 W hbC
    rcases Cc0.mem_verts.mp hb with rfl|hb|hb
    · exact W.core.x_mem_verts
    · exact W.core.S_subset_verts (hS.symm ▸ hb)
    · exact W.core.T_subset_verts (hf.2.2.2.1.symm ▸
        Finset.mem_erase.mpr ⟨fun e=>hbflat (e ▸ hc),hb⟩)
  have hh:=(ql7 W.hopt.1 hbB hby).1
  have hsub : insert c (G.neighborFinset b∩W.core.verts)⊆G.neighborFinset b∩W.base.verts :=
    Finset.insert_subset (mem_neighbors_in.mpr ⟨hbc,hcB⟩)
      (fun _ h=>Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h).1,hf.verts_subset (Finset.mem_inter.mp h).2⟩)
  have hcard:=Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (fun h=>hf.t₀_notMem (Finset.mem_inter.mp h).2),he] at hcard
  rw [W.base.ell_t3 hf.1,← hS,← W.core.ell_t3 hf.2.2.1] at hh
  omega
end Fa
open Fa in
theorem qh2 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q)
    (W : Wc0 G x y z) {b zv : V} (hz : z=some zv) (hzC : zv∈W.C)
    (hzy : zv≠y) (hbC : b∈W.C) (hby : b≠y)
    (hleaf : G.neighborFinset zv∩W.C={b}) (hb2 : (G.neighborFinset b∩W.C).card=2) :
    W.core.ell=q - 2 ∧
    (G.neighborFinset b∩W.core.verts).card=W.core.ell+1 ∧
    (∃ t∈W.core.T,G.Adj b t)∧(∃ s∈W.core.S,G.Adj zv s) ∧
    (∀ t∈W.core.T,¬ G.Adj zv t) ∧
    ∃ c∈W.C,c≠zv∧G.neighborFinset b∩W.C={zv,c} ∧
      (∀ t∈W.core.T,¬ G.Adj c t)∧(c≠y→ 3≤ (G.neighborFinset c∩W.C).card):=by
  classical
  have h3:=qb6 ih hHyp hq4 hfail
  obtain ⟨c,hcC,n,hbz,hbc,hcz,hpair,hP⟩:=qap1 W hbC hzC hby hzy hleaf hb2
  have hbflat:=qr9 W hz hzy hleaf hpair
  have hbx:=qab6 W hbC
  have hd:=hHyp.2.2.2 b hbx hby fun h=>hbz.ne (Option.some.inj (h.symm.trans hz))
  have hs:=qj4 W hbC
  rw [hb2] at hs
  obtain ⟨hbnd,heq⟩:=W.h_ext_deg b (qa1 W hbC) hby hbflat
  have hPC:=hP.mono ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hB:=hP.cons hbc (Finset.notMem_erase _ _)
  have hBC:=hB.mono (Finset.insert_subset hbC ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))
  have hZC:=((hB.cons hbz.symm (by simp [hbz.ne.symm])).mono
    (Finset.insert_subset hzC (Finset.insert_subset hbC
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))))).len (by omega : n+1+1=n+2)
  have htb' : ∃ t∈W.core.T,G.Adj b t:=by
    by_contra hT
    have hle:=W.h_ell_le hfail
    have hlt : (G.neighborFinset b∩W.core.verts).card < W.core.ell+1 :=
      lt_of_le_of_ne hbnd (fun e=>hT (heq e))
    have hno (v : V) (hv : v∈W.C) (t : V) (ht : t∈W.core.T) : ¬ G.Adj v t :=
      fun h=>by have:=W.h_ell_le_tight hfail (Or.inr ⟨v,hv,t,ht,h⟩);omega
    obtain ⟨sz,hsz,hzs⟩:=qy9 ih hHyp hq4 hfail W hz hzC hzy hleaf (hno zv hzC)
    obtain ⟨s,hs,hbs⟩ : ∃ s∈W.core.S,G.Adj b s:=by
      by_contra hn
      have hc:=Finset.card_le_card (s:=G.neighborFinset b∩W.core.verts) (t:={x})
        (fun v hv=>by
          obtain ⟨hv,hvH⟩:=Finset.mem_inter.mp hv
          have ha:=(mem_neighborFinset _ _ _).mp hv
          exact Finset.mem_singleton.mpr ((Cc0.mem_verts.mp hvH).resolve_right fun h =>
            h.elim (fun h=>hn ⟨v,h,ha⟩) (fun h=>hno b hbC v h ha)))
      simp at hc
      omega
    apply hfail (qc0 (by omega : q≤ W.core.ell+2 - 1) ?_)
    apply qal6 W (b:=n+2) (e:=1) (by omega) (by omega) (Or.inl rfl)
    intro j
    rcases qa8 j with rfl|rfl
    · exact ⟨s,hs,(hBC.cons hbs.symm (fun h=>qa1 W h (W.core.S_subset_verts hs))).len
        (by simp)⟩
    · exact ⟨sz,hsz,(hZC.cons hzs.symm (fun h=>qa1 W h (W.core.S_subset_verts hsz))).len
        (by simp)⟩
  obtain ⟨tb,htb,hbt⟩:=htb'
  have htight:=W.h_ell_le_tight hfail (Or.inr ⟨b,hbC,tb,htb,hbt⟩)
  have hell : W.core.ell=q - 2:=by omega
  have he : (G.neighborFinset b∩W.core.verts).card=W.core.ell+1:=by omega
  have htout (t : V) (ht : t∈W.core.T) : t∉W.C :=
    fun h=>qa1 W h (W.core.T_subset_verts ht)
  have hTb:=hBC.cons hbt.symm (htout tb htb)
  have hnz (t : V) (ht : t∈W.core.T) (hzt : G.Adj zv t) : False:=by
    apply hfail (qc0 (by omega : q≤ W.core.ell+1+2 - 1) ?_)
    apply qag4 W (b:=n+2) (e:=1) (by omega) (by omega) (Or.inl rfl)
    intro j
    rcases qa8 j with rfl|rfl
    · exact ⟨tb,htb,hTb.len (by simp)⟩
    · exact ⟨t,ht,(hZC.cons hzt.symm (htout t ht)).len (by simp)⟩
  have hnc (t : V) (ht : t∈W.core.T) (hct : G.Adj c t) : False:=by
    apply hfail (qc0 (by omega : q≤ W.core.ell+1+2 - 1) ?_)
    apply qag4 W (b:=n+1) (e:=1) (by omega) (by omega) (Or.inl rfl)
    intro j
    rcases qa8 j with rfl|rfl
    · exact ⟨t,ht,(hPC.cons hct.symm (htout t ht)).len (by simp)⟩
    · exact ⟨tb,htb,hTb.len (by simp)⟩
  refine ⟨hell,he,⟨tb,htb,hbt⟩,qy9 ih hHyp hq4 hfail W hz hzC hzy hleaf hnz,
    hnz,c,hcC,hcz,hpair,hnc,fun hcy=>?_⟩
  by_contra hc2
  have hcf:=qw0 W hbC hby hbc hbflat he (by omega)
  obtain ⟨hcbd,hce⟩:=W.h_ext_deg c (qa1 W hcC) hcy hcf
  have hcne : (G.neighborFinset c∩W.core.verts).card≠W.core.ell+1 :=
    fun e=>(hce e).elim fun t ⟨ht,hct⟩=>hnc t ht hct
  have hcz' : z≠some c:=fun e=>hcz (Option.some.inj (e.symm.trans hz))
  have hcx:=qab6 W hcC
  have:=hHyp.2.2.2 c hcx hcy hcz'
  have:=qj4 W hcC
  omega
namespace Fa
theorem qal9 (hHyp : Ch0 G x y z q) (hfail : ¬ Adm0 G x y q)
    (hq : 2≤ q) (W : Wc0 G x y z) {b : V} (hby : b≠y) (hbz : z≠some b)
    (hbC : b∈W.C) (hsub : W.C⊆{y,b}) : False:=by
  classical
  have hflat:=(qy0 W (qk8 W fun v hv=>by simpa using
    (Or.imp_right Or.inl (show v=y∨v=b by simpa using hsub hv) :
      v=y∨v=b∨z=some v))).1
  have hext:=W.h_ext_deg b (qa1 W hbC) hby (by simp [hflat])
  have hle:=W.h_ell_le hfail
  have hc : (G.neighborFinset b∩W.C).card≤ 1:=by
    simpa using (Finset.card_le_card (t:={y}) fun v hv=>by
      obtain ⟨hv,hvC⟩:=Finset.mem_inter.mp hv
      have hm : v=y∨v=b:=by simpa using hsub hvC
      exact Finset.mem_singleton.mpr (hm.resolve_right (mem_neighborFinset G b v |>.mp hv |>.ne.symm)))
  have hd:=hHyp.2.2.2 b (qab6 W hbC) hby hbz
  have hs:=qj4 W hbC
  obtain ⟨t,ht,hbt⟩:=hext.2 (by have:=hext.1;omega)
  have:=W.h_ell_le_tight hfail (Or.inr ⟨b,hbC,t,ht,hbt⟩)
  have:=hext.1
  omega
theorem qaa5 (W : Wc0 G x y z) {b zv : V}
    (he : W.C={y,b,zv}) (hby : b≠y) (hzy : zv≠y) (hbz : b≠zv)
    (hyz : ¬ G.Adj y zv) :
    G.Adj b y∧G.Adj b zv ∧
      G.neighborFinset zv∩W.C={b}∧G.neighborFinset b∩W.C={zv,y}:=by
  have hbC : b∈W.C:=by simp [he]
  have hzC : zv∈W.C:=by simp [he]
  obtain ⟨u,huC,hyu⟩:=Cb.adj_of_linked (linked W) (qc2 W) hbC hby
  have hby' : G.Adj b y:=by
    have hu : u=y∨u=b∨u=zv:=by simpa [he] using huC
    rcases hu with rfl|rfl|rfl
    · exact (hyu.ne rfl).elim
    · exact hyu.symm
    · exact (hyz hyu).elim
  obtain ⟨u,huC,hzu⟩:=Cb.adj_of_linked (linked W) hzC hbC hbz
  have hbz' : G.Adj b zv:=by
    have hu : u=y∨u=b∨u=zv:=by simpa [he] using huC
    rcases hu with rfl|rfl|rfl
    · exact (hyz hzu.symm).elim
    · exact hzu.symm
    · exact (hzu.ne rfl).elim
  refine ⟨hby',hbz',?_,?_⟩ <;> ext v <;>
    simp only [he,Finset.mem_inter,mem_neighborFinset,Finset.mem_insert,Finset.mem_singleton]
  · constructor
    · rintro ⟨h,(rfl|rfl|rfl)⟩
      · exact (hyz h.symm).elim
      · rfl
      · exact (h.ne rfl).elim
    · rintro rfl
      exact ⟨hbz'.symm,Or.inr (Or.inl rfl)⟩
  · constructor
    · rintro ⟨h,(rfl|rfl|rfl)⟩ <;> simp_all
    · rintro (rfl|rfl) <;> simp_all
theorem qaa2 (W : Wc0 G x y z)
    (hfail : ¬ Adm0 G x y q) (hk : W.core.kind=.t2) (hell : W.core.ell=q - 2)
    {b zv t s : V} (hbC : b∈W.C) (hzC : zv∈W.C)
    (ht : t∈W.core.T) (hs : s∈W.core.S)
    (hbt : G.Adj b t) (hzs : G.Adj zv s) (hbz : G.Adj b zv) (hby : G.Adj b y)
    (hzy : zv≠y) : False:=by
  have h3 : 2≤ W.core.ell:=by rw [W.core.ell_t2 hk];exact W.core.two_le_T
  have hB:=qa1 W hbC
  have hZ:=qa1 W hzC
  have hy:=W.core.y_notMem_verts
  have hQ:=qh8 W.core hk hs (W.core.ell+2)
    (Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩))
  have hQ':=((hQ.concat hzs.symm hZ).concat hbz.symm (by simp [hbz.ne,hB])).concat hby
    (by simp [hby.ne.symm,hzy.symm,hy])
  refine hfail ⟨4,1,by omega,Or.inl rfl,fun i=>?_⟩
  have hi:=i.isLt
  by_cases h : i.val≤ W.core.ell
  · have hp:=ql6 W.core hk ht (2+i.val) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    obtain ⟨P,hP,hl,_⟩:=(hp.concat hbt.symm hB).concat hby (by simp [hby.ne.symm,hy])
    exact ⟨P,hP,by omega⟩
  · obtain ⟨P,hP,hl,_⟩:=hQ'
    exact ⟨P,hP,by omega⟩
end Fa
open Fa in
theorem qg0 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q)
    (W : Wc0 G x y z) : ¬ ∃ b zv,z=some zv∧W.C={y,b,zv}:=by
  classical
  rintro ⟨b,zv,hz,he⟩
  obtain ⟨w,hw,hwy,hwz⟩:=W.hC_nontriv
  have hw' : w=y∨w=b∨w=zv:=by simpa [he] using hw
  have hwb:=(hw'.resolve_left hwy).resolve_right (fun e=>hwz (e ▸ hz))
  subst w
  have hbz : b≠zv:=fun e=>hwz (e ▸ hz)
  by_cases hzy : zv=y
  · apply qal9 hHyp hfail (Nat.le_of_succ_le (qb6 ih hHyp hq4 hfail)) W hwy hwz hw
    intro v hv
    simpa [he,hzy,or_comm] using hv
  have hzC : zv∈W.C:=by simp [he]
  have hzx:=qab6 W hzC
  have hyz:=qd5 ih hHyp hq4 hfail zv hz hzx hzy
  obtain ⟨hby,hbz',hleaf,hpair⟩:=qaa5 W he hwy hzy hbz hyz
  obtain ⟨hell,_,⟨t,ht,hbt⟩,⟨s,hs,hzs⟩,hnz,c,_,hcz,hc,hnc,_⟩ :=
    qh2 ih hHyp hq4 hfail W hz hzC hzy hw hwy hleaf
      (by rw [hpair,Finset.card_pair hzy])
  have hcy : c=y:=by
    have hm : c∈({zv,y} : Finset V):=hpair ▸ hc.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self c)
    simpa [hcz] using hm
  subst c
  have hk : W.core.kind=.t3:=by
    cases hk : W.core.kind
    · rw [(W.core.shape1 hk).1] at hs
      exact (Finset.notMem_empty _ hs).elim
    · exact (qaa2 W hfail hk hell hw hzC ht hs hbt hzs hbz' hby hzy).elim
    · rfl
  have hord : ∀ v∈W.C,v=y∨v=b∨z=some v:=by
    intro v hv
    have hm : v=y∨v=b∨v=zv:=by simpa [he] using hv
    rcases hm with rfl|rfl|rfl <;> simp [hz]
  have hcore:=(qy0 W (qk8 W hord)).2
  have hopt : Ioc0 G x y z W.core:=hcore.symm ▸ W.hopt
  have hxy:=qb3 ih hHyp hq4 hfail
  obtain ⟨H⟩:=qu3 W.hK W.core.x_ne_y.symm (fun h=>hxy h.symm)
  have hr:=hopt.2.1 H
  have hr' : H.kind.rank=W.core.kind.rank:=by
    rw [hk] at hr ⊢
    cases hk' : H.kind <;> simp [hk',Ck0.rank] at hr ⊢
  obtain ⟨hdeg,hdist⟩:=hopt.2.2 H hr'
  have hNy : G.neighborFinset y⊆insert b W.core.S:=by
    intro v hv
    have hyv:=(mem_neighborFinset _ _ _).mp hv
    rcases qh9 W (qc2 W) hyv with hC|hH
    · rcases hord v hC with rfl|rfl|hvz
      · exact (hyv.ne rfl).elim
      · exact Finset.mem_insert_self _ _
      · exact (hyz (Option.some.inj (hvz.symm.trans hz) ▸ hyv)).elim
    · rcases Cc0.mem_verts.mp hH with rfl|hs|ht
      · exact (hxy hyv.symm).elim
      · exact Finset.mem_insert_of_mem hs
      · exact (hnc v ht hyv).elim
  have hTy : G.degree y≤ W.core.ell+1:=by
    have h:=Finset.card_le_card hNy
    rw [card_neighborFinset_eq_degree,Finset.card_insert_of_notMem
      (fun h=>qa1 W hw (W.core.S_subset_verts h)),← W.core.ell_t3 hk] at h
    omega
  have hTx : W.core.T⊆G.neighborFinset x:=fun t ht =>
    (mem_neighborFinset _ _ _).mpr ((W.core.shape3 hk).2.2.1 t ht)
  have hcard:=Finset.card_le_card hTx
  rw [card_neighborFinset_eq_degree] at hcard
  have hCT:=(W.core.shape3 hk).1
  rw [← W.core.ell_t3 hk] at hCT
  have hNx:=Finset.eq_of_subset_of_card_le hTx (by rw [card_neighborFinset_eq_degree];omega)
  have hd:=hdist (by omega) zv hz
  have hdy:=G.dist_le (Walk.cons hby.symm (Walk.cons hbz' Walk.nil))
  have hdx : G.dist x zv≤ 2:=by simpa using hd.trans hdy
  have hxz:=qf3 ih hHyp hq4 hfail zv hz hzx hzy
  have hconn:=qc7 W.hK
  have hpos:=hconn.one_lt_dist_of_ne_of_not_adj hzx.symm hxz
  obtain ⟨P,hP⟩:=hconn.exists_walk_length_eq_dist x zv
  have hlen : P.length=2:=by omega
  cases P with
  | nil=>simp at hlen
  | cons h P =>
    cases P with
    | nil=>simp at hlen
    | cons h' P =>
      have hnil : P.length=0:=by simpa using hlen
      cases P with
      | nil=>exact hnz _ (hNx ▸ (mem_neighborFinset _ _ _).mpr h) h'.symm
      | cons _ _=>simp at hnil
open Fa in
theorem qn3 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q)
    (W : Wc0 G x y z) : 2≤ (W.C.filter (fun v=>v≠y∧z≠some v)).card:=by
  classical
  by_contra h
  obtain ⟨b,hb,hby,hbz⟩:=W.hC_nontriv
  have huniq (v : V) (hv : v∈W.C) : v=y∨v=b∨z=some v:=by
    by_contra! hn
    have h2 : 1 < (W.C.filter (fun v=>v≠y∧z≠some v)).card :=
      Finset.one_lt_card.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,hn.1,hn.2.2⟩,
      b,Finset.mem_filter.mpr ⟨hb,hby,hbz⟩,hn.2.1⟩
    omega
  by_cases hz : ∃ zv∈W.C,z=some zv
  · obtain ⟨zv,hzC,hz⟩:=hz
    apply qg0 ih hHyp hq4 hfail W
    refine ⟨b,zv,hz,Finset.Subset.antisymm (fun v hv=>?_)
      (Finset.insert_subset (qc2 W) (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hzC)))⟩
    rcases huniq v hv with rfl|rfl|e
    · simp
    · simp
    · simp [Option.some.inj (e.symm.trans hz)]
  · apply qal9 hHyp hfail (Nat.le_of_succ_le (qb6 ih hHyp hq4 hfail)) W hby hbz hb
    intro v hv
    simpa using (huniq v hv).imp_right (fun h=>h.resolve_right (fun e=>hz ⟨v,hv,e⟩))
end DeanK5
end M11

import Conjectures.ArxivProblems.DeanFive.Part3

/-
Copyright 2026 AkiRA-COM-FP and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Original proof https://github.com/lefttosolve2/open-math-agents/blob/fe4bee13eff805303eeb4f012289d67b732cf65b/proofs/Arxiv.2605.02731.dean_conjecture.variants.five.lean
Original contribution https://github.com/lefttosolve2/open-math-agents/pull/4803
Adapted for the frozen Dean k=5 statement and Mathlib 4.36.
The proof was split into modules. The cycle-length definition is included locally.
-/

section M4
namespace DeanK5
open SimpleGraph
theorem qae3 {V : Type} {B : SimpleGraph V} (hB : Nf0 B)
    {x y z u v : V} (hxy : B.Adj x y) (hyz : B.Adj y z) (hzu : B.Adj z u)
    (huv : B.Adj u v) (hvx : B.Adj v x) (hn : [x,y,z,u,v].Nodup) : False:=by
  let w:=Walk.cons hvx (Walk.cons hxy (Walk.cons hyz (Walk.cons hzu huv.toWalk)))
  have hw : w.IsCycle:=Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨Walk.IsPath.mk' hn,by change 3≤ 5;decide⟩
  exact hB _ w hw (by change 5∣5;decide)
section Host
variable {V : Type} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]
theorem qaf5 (coy : COY4) (hB : Nf0 B) (h : H40 B)
    {x y a b : V} (hx : x∈h.U) (hy : y∈h.U) (ha : a∈h.U) (hb : b∈h.U)
    (hxb : x≠b) (hxy : B.Adj x y) (hxa : B.Adj x a) (hya : B.Adj y a)
    (hyb : B.Adj y b) (hab : B.Adj a b) : False:=by
  classical
  let T : Finset V:={a,b}
  let X:=h.U\T
  have hTU : T⊆h.U:=Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have hT : T.card=2:=by simp [T,hab.ne]
  have hxX : x∈X:=by simp [X,T,hx,hxa.ne,hxb]
  have hyX : y∈X:=by simp [X,T,hy,hya.ne,hyb.ne]
  have hXU : X⊆h.U:=Finset.sdiff_subset
  have hnotBoth (w : V) (hw : w∈X) (hwx : w≠x) (hwy : w≠y) :
      ¬ (B.Adj w a∧B.Adj w b):=by
    rintro ⟨hwa,hwb⟩
    exact qae3 hB hxy hyb hwb.symm hwa hxa.symm (by
      simp [hxy.ne,hxb,Ne.symm hwx,hxa.ne,hyb.ne,Ne.symm hwy,hya.ne,hwb.ne.symm,
        hab.ne.symm,hwa.ne])
  have hU:=h.card_U
  by_cases hsmall : h.U.card=5
  · have complete (u : V) (hu : u∈h.U) (v : V) (hv : v∈h.U) (hne : u≠v) :
        B.Adj u v:=by
      have hdeg:=h.hdeg4 ⟨u,hu⟩
      rw [qa5] at hdeg
      have he : h.U.filter (B.Adj u)=h.U.erase u :=
        Finset.eq_of_subset_of_card_le
          (fun w hw=>Finset.mem_erase.mpr
            ⟨(Finset.mem_filter.mp hw).2.ne.symm,(Finset.mem_filter.mp hw).1⟩)
          (by simpa [Finset.card_erase_of_mem hu,hsmall] using hdeg)
      exact (Finset.mem_filter.mp (he.symm ▸ Finset.mem_erase.mpr ⟨hne.symm,hv⟩)).2
    have hfour : ({x,y,a,b} : Finset V).card=4:=by
      simp [Finset.card_insert_of_notMem,hxy.ne,hxa.ne,hxb,hya.ne,hyb.ne,hab.ne]
    obtain ⟨w,hw,hn⟩:=Finset.exists_mem_notMem_of_card_lt_card (t:=h.U) (by rw [hfour,hsmall];decide)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    exact hnotBoth w (by simp [X,T,hw,hn.2.2.1,hn.2.2.2]) hn.1 hn.2.1
      ⟨complete w hw a ha hn.2.2.1,complete w hw b hb hn.2.2.2⟩
  have hX : 4≤ X.card:=by
    change 4≤ (h.U\T).card
    rw [Finset.card_sdiff_of_subset hTU,hT]
    omega
  have hr : Rt0 (B.induce (X : Set V)) ⟨x,hxX⟩ ⟨y,hyX⟩:=by
    apply qb4 hxy.ne (by omega) _ hxX hyX
    intro w _
    have he : X.erase w=h.U\(insert w T):=by
      ext v
      simp [X,and_left_comm]
    rw [he]
    exact (h.linked _ (lt_of_le_of_lt (Finset.card_insert_le _ _) (by omega))).mono_graph le_sup_left
  let Z:=X.filter fun v=>v≠x∧v≠y∧(∃ hv : v∈h.U,(⟨v,hv⟩ : (h.U : Set V))∈h.D)
  have hZ (v : V) (hv : v∈Z):=Finset.mem_filter.mp hv
  have hloss (v : V) (hv : v∈X) (hvx : v≠x) (hvy : v≠y) :
      (h.U.filter (B.Adj v)).card≤ (X.filter (B.Adj v)).card+1:=by
    have he : (h.U.filter (B.Adj v)).filter (fun w=>w∉T)=X.filter (B.Adj v):=by
      ext w
      simp [X,and_right_comm]
    have hn : (T.filter (B.Adj v)).card≤ 1:=by
      apply Finset.card_le_one_iff.mpr
      intro u w hu hw
      obtain ⟨hu,hadju⟩:=Finset.mem_filter.mp hu
      obtain ⟨hw,hadjw⟩:=Finset.mem_filter.mp hw
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at hu hw
      rcases hu with rfl|rfl <;> rcases hw with rfl|rfl
      · rfl
      · exact (hnotBoth v hv hvx hvy ⟨hadju,hadjw⟩).elim
      · exact (hnotBoth v hv hvx hvy ⟨hadjw,hadju⟩).elim
      · rfl
    have he' : ((h.U.filter (B.Adj v)).filter fun w=>¬ w∉T)=T.filter (B.Adj v):=by
      ext w
      simp only [Finset.mem_filter,not_not]
      exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨hTU h.1,h.2⟩,h.1⟩⟩
    have hc:=Finset.card_filter_add_card_filter_not (s:=h.U.filter (B.Adj v)) (·∉T)
    rw [he,he'] at hc
    omega
  have hpaths:=h.restore_on_sub coy hXU hxX hyX hr (Z:=Z)
    (fun v hv=>⟨(hZ v hv).1,(hZ v hv).2.1,(hZ v hv).2.2.1⟩)
    (fun v _ hv=>(hZ v hv).2.2.2.elim fun _ hD=>hD)
    (fun v hv hvx hvy=>by
      have hd:=h.hdeg4 ⟨v,hXU hv⟩
      rw [qa5] at hd
      change _≤ (h.U.filter (B.Adj v)).card at hd
      have:=hloss v hv hvx hvy
      omega)
    (fun v hv hvx hvy hvZ=>by
      have hd:=h.hdeg5_off_D ⟨v,hXU hv⟩ (fun hD =>
        hvZ (Finset.mem_filter.mpr ⟨hv,hvx,hvy,hXU hv,hD⟩))
      rw [qa5] at hd
      change _≤ (h.U.filter (B.Adj v)).card at hd
      have:=hloss v hv hvx hvy
      omega)
  obtain ⟨m,d,hm,hd,hpaths⟩:=hpaths
  choose P hP using hpaths
  let Q : Fin 3→ B.Walk x y :=
    ![hxy.toWalk,Walk.cons hxa hya.symm.toWalk,Walk.cons hxa (Walk.cons hab hyb.symm.toWalk)]
  have hQpath (i : Fin 3) : (Q i).IsPath:=by
    fin_cases i <;>
      simp [Q,Walk.isPath_def,hxy.ne,hxa.ne,hxb,hya.ne.symm,
        hab.ne,hyb.ne.symm]
  have hQlen (i : Fin 3) : (Q i).length=i.val+1:=by fin_cases i <;> rfl
  refine qe4 hB P Q (fun i=>(hP i).1) hQpath ?_ ?_ ?_ ?_
  · intro i j v hv hw
    have hv':=(hP i).2.2 v hv
    have hnot : v∉T:=by
      rcases hv' with hv'|⟨_,hc⟩
      · exact (Finset.mem_sdiff.mp hv').2
      · intro hvT
        exact h.hc_not_mem v hc (by
          simp only [T,Finset.mem_insert,Finset.mem_singleton] at hvT
          rcases hvT with rfl|rfl <;> assumption)
    fin_cases j <;> simp [Q] at hw <;>
      simp_all [T]
  · intro i j
    rw [(hP i).2.1,hQlen]
    omega
  · intro i j hij
    apply qg4 hd m 0
    change (P i).length % 5=(P j).length % 5 at hij
    simpa only [Nat.add_zero,(hP i).2.1,(hP j).2.1] using hij
  · intro i j hij
    change (Q i).length % 5=(Q j).length % 5 at hij
    rw [hQlen,hQlen] at hij
    have hi:=i.isLt
    have hj:=j.isLt
    exact Fin.ext (by omega)
theorem qad3 {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] {S : Finset W}
    [DecidableRel (cs0 G S).Adj] (v : ((S : Set W)ᶜ : Set W))
    (hunique : ∀ a∈S,∀ b∈S,G.Adj v.1 a→ G.Adj v.1 b→ a=b) :
    (cs0 G S).degree (some v)=G.degree v.1:=by
  classical
  symm
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  let f (a : W):=if ha : a∈S then none else some (⟨a,ha⟩ : ((S : Set W)ᶜ : Set W))
  refine Finset.card_bij (fun a _=>f a) ?_ ?_ ?_
  · intro a ha
    rw [mem_neighborFinset] at ha ⊢
    by_cases h : a∈S
    · rw [show f a=none by simp [f,h]]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,h,ha⟩
    · simpa [f,h,cs0] using ha
  · intro a ha b hb hab
    rw [mem_neighborFinset] at ha hb
    by_cases haS : a∈S <;> by_cases hbS : b∈S
    · exact hunique a haS b hbS ha hb
    · simp [f,haS,hbS] at hab
    · simp [f,haS,hbS] at hab
    · simpa [f,haS,hbS] using hab
  · intro o ho
    rw [mem_neighborFinset] at ho
    rcases o with _|a
    · obtain ⟨b,hb,hadj⟩:=(Finset.mem_filter.mp ho).2
      exact ⟨b,(mem_neighborFinset _ _ _).mpr hadj,by simp [f,hb]⟩
    · have ha : a.1∉S:=a.2
      exact ⟨a.1,(mem_neighborFinset _ _ _).mpr ho,by simp [f,ha]⟩
omit [Fintype V] [DecidableEq V] [DecidableRel B.Adj] in
theorem qs1 (hB : Nf0 B) {p e t : V}
    (hep : B.Adj e p) (het : B.Adj e t) (htp : B.Adj t p)
    {w : B.Walk e p} (hw : w.IsPath) (hlen : 2≤ w.length) (ht : t∉w.support) :
    (¬ 5∣w.length+1)∧(¬ 5∣w.length+2):=by
  let long:=Walk.cons het htp.toWalk
  have hlong : long.IsPath:=by
    simp [long,Walk.isPath_def,het.ne,hep.ne,htp.ne]
  refine ⟨qc4 hB hw hep.isPath_toWalk (fun v _ hv=>?_) (by
    change 3≤ w.length+1
    omega),qc4 hB hw hlong (fun v hv hv'=>?_) (by
    change 3≤ w.length+2
    omega)⟩
  · simpa using hv
  · change v∈[e,t,p] at hv'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv'
    rcases hv' with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact (ht hv).elim
    · exact Or.inr rfl
theorem qm7 (hB : Nf0 B) {p q r : V}
    (hpq : B.Adj p q) (hpr : B.Adj p r) (hqr : B.Adj q r)
    {hp : p∈(({q,r} : Finset V) : Set V)ᶜ}
    (hpaths : Adm0 (cs0 B ({q,r} : Finset V)) none (some ⟨p,hp⟩) 4) :
    False:=by
  obtain ⟨a,d,ha,hd,hpaths⟩:=hpaths
  have hbad (i : Fin 4) : (¬ 5∣a+i.val*d+1)∧(¬ 5∣a+i.val*d+2):=by
    obtain ⟨w,hw,hlen⟩:=hpaths i
    obtain ⟨e,he,w',hw',hlen',htail⟩:=qv9 hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rw [hlen] at hlen'
    have hav : ∀ b∈({q,r} : Finset V),b≠e→ b∉w'.support:=by
      intro b hb hbe hbw
      rw [← Walk.cons_tail_support w',List.mem_cons] at hbw
      exact htail b (hbw.resolve_left hbe) hb
    rcases he with rfl|rfl
    · simpa only [hlen'] using qs1 hB hpq.symm hqr hpr.symm hw' (by omega)
        (hav r (by simp) hqr.ne.symm)
    · simpa only [hlen'] using qs1 hB hpr.symm hqr.symm hpq.symm hw' (by omega)
        (hav q (by simp) hqr.ne)
  have h0:=hbad 0
  have h1:=hbad 1
  have h2:=hbad 2
  have h3:=hbad 3
  rcases hd with rfl|rfl <;> norm_num at h0 h1 h2 h3 <;> omega
end Host
theorem qan2 (coy : COY4) {V : Type} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] (hB : Nf0 B) (h : H40 B) :
    3∉(B.induce (h.U : Set V)).cycleLengths:=by
  classical
  intro hcycle
  let J:=B.induce (h.U : Set V)
  obtain ⟨s,hs⟩:=(is3Clique_iff_exists_cycle_length_three (G:=J)).mpr hcycle
  obtain ⟨p,q,r,hpq,hpr,hqr,-⟩:=is3Clique_iff.mp hs
  let S : Finset (h.U : Set V):={q,r}
  let Q:=((S : Set (h.U : Set V))ᶜ : Set (h.U : Set V))
  let p' : Q:=⟨p,by
    change p∉S
    simp [S,hpq.ne,hpr.ne]⟩
  let K:=cs0 J S
  let H:=de0 K (some p') none
  let : DecidableRel K.Adj:=by unfold K cs0;infer_instance
  let : DecidableRel H.Adj:=by unfold H de0;infer_instance
  have hS : S.card=2:=by simp [S,hqr.ne]
  have hQ2 : Kc0 (J.induce ((S : Set (h.U : Set V))ᶜ)) 2 :=
    qh5 (k:=2) (r:=2) S (by omega) h.hconn4
  have hK2 : Kc0 K 2 :=
    qy7 (qy6 (by decide) h.hconn4) ⟨q,by simp [S]⟩
      (qy6 (by decide) hQ2)
  have hr : Rt0 H (some p') none :=
    rooted_delEdge_iff.mpr ⟨by simp,hK2.1,fun U hU =>
      (hK2.2 U hU).mono (fun _ _ hab=>Or.inl hab)⟩
  have hcard : 4≤ Fintype.card (Option Q):=by
    have hc : 2 < Fintype.card Q:=hQ2.1
    rw [Fintype.card_option]
    omega
  have hdeg (v : Q) (hv : v≠p') : H.degree (some v)=J.degree v.1:=by
    have hadj (o : Option Q) : H.Adj (some v) o↔K.Adj (some v) o:=by
      simp [H,de0,edge_adj,hv]
    have hsame : H.neighborFinset (some v)=K.neighborFinset (some v):=by
      ext o
      simpa only [mem_neighborFinset] using hadj o
    rw [← card_neighborFinset_eq_degree,hsame,card_neighborFinset_eq_degree]
    apply qad3
    intro a ha b hb hva hvb
    have hne : p.val≠v.1.val:=fun he=>hv (Subtype.ext (Subtype.ext he.symm))
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · rfl
    · exact (qaf5 coy hB h p.2 a.2 b.2 v.1.2 hne hpq hpr hqr hva.symm hvb.symm).elim
    · exact (qaf5 coy hB h p.2 b.2 a.2 v.1.2 hne hpq hpr hqr hvb.symm hva.symm).elim
    · rfl
  let Z : Finset (Option Q):=Finset.univ.filter fun o =>
    o.elim False fun v=>v≠p'∧v.1∈h.D
  have hZ (v : Q) : some v∈Z↔v≠p'∧v.1∈h.D:=by simp [Z]
  have hnZ : none∉Z:=by simp [Z]
  obtain ⟨hbase,hrestored⟩:=qak1 coy hr hcard (q:=4) (by decide) (by decide)
    (fun hmem=>(hZ p').mp hmem |>.1 rfl) hnZ
    (by
      rintro (_|v) hv hn
      · exact (hn rfl).elim
      · rw [hdeg v (fun he=>hv (congrArg some he))]
        exact h.hdeg4 v.1)
    (by
      rintro (_|v) hv hn hz
      · exact (hn rfl).elim
      · have hv' : v≠p':=fun he=>hv (congrArg some he)
        rw [hdeg v hv']
        exact h.hdeg5_off_D v.1 fun hD=>hz ((hZ v).mpr ⟨hv',hD⟩))
  let T : Finset V:={q.val,r.val}
  let L:=cs0 B T
  let g (v : Q) : ((T : Set V)ᶜ : Set V):=⟨v.1.val,by
    have hn : v.1∉S:=v.2
    change v.1.val∉T
    simpa only [S,T,Finset.mem_insert,Finset.mem_singleton,Subtype.ext_iff] using hn⟩
  have hg : Function.Injective g:=by
    intro a b he
    have he':=congrArg Subtype.val he
    change a.1.val=b.1.val at he'
    exact Subtype.ext (Subtype.ext he')
  have hattach (v : Q) (hv : ∃ a∈S,J.Adj v.1 a) : L.Adj none (some (g v)):=by
    obtain ⟨a,ha,hadj⟩:=hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.val,?_,hadj⟩
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl <;> simp [T]
  let f : H →g L:=⟨Option.map g,fun {a b} hab=>by
    have hk : K.Adj a b:=hab.1
    rcases a with _|a <;> rcases b with _|b
    · exact hk
    · exact hattach b (Finset.mem_filter.mp hk).2
    · exact (hattach a (Finset.mem_filter.mp hk).2).symm
    · exact hk⟩
  have hf : Function.Injective f:=by
    rintro (_|a) (_|b) he
    · rfl
    · cases he
    · cases he
    · exact congrArg some (hg (Option.some.inj he))
  apply qm7 hB (show B.Adj p.val q.val from hpq)
    (show B.Adj p.val r.val from hpr) (show B.Adj q.val r.val from hqr)
    (hp:=(g p').2)
  apply qg1
  by_cases hz : Z.card≤ 1
  · exact qj2 f hf (hbase hz)
  have hbig : 2≤ Z.card:=by omega
  obtain ⟨o,ho⟩:=Finset.card_pos.mp (by omega : 0 < Z.card)
  have hex : ∃ cv,h.c=some cv:=by
    rcases o with _|v
    · exact (hnZ ho).elim
    · obtain ⟨cv,hc,-⟩:=h.hD_adj v.1 ((hZ v).mp ho).2
      exact ⟨cv,hc⟩
  obtain ⟨cv,hc⟩:=hex
  have hcv:=h.hc_not_mem cv hc
  let c' : ((T : Set V)ᶜ : Set V):=⟨cv,by
    change cv∉T
    intro hmem
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with rfl|rfl
    · exact hcv q.2
    · exact hcv r.2⟩
  have hcAdj (o : Option Q) (ho : o∈Z) : L.Adj (some c') (f o):=by
    rcases o with _|v
    · exact (hnZ ho).elim
    · obtain ⟨cv',hc',hadj⟩:=h.hD_adj v.1 ((hZ v).mp ho).2
      obtain rfl:=Option.some.inj (hc'.symm.trans hc)
      exact hadj
  let F : av0 H Z →g L:=⟨fun o=>o.elim (some c') f,fun {a b} hab=>by
    rcases a with _|a <;> rcases b with _|b
    · exact (adjoin_not_adj_none hab).elim
    · exact hcAdj b hab
    · exact (hcAdj a hab).symm
    · exact f.map_adj hab⟩
  have hcf (o : Option Q) : some c'≠f o:=by
    rcases o with _|v
    · simp [f]
    · intro he
      have he':=congrArg Subtype.val (Option.some.inj he)
      change cv=v.1.val at he'
      exact hcv (he' ▸ v.1.2)
  have hF : Function.Injective F:=by
    rintro (_|a) (_|b) he
    · rfl
    · exact (hcf b he).elim
    · exact (hcf a he.symm).elim
    · exact congrArg some (hf he)
  exact qj2 F hF (hrestored hbig)
end DeanK5
end M4

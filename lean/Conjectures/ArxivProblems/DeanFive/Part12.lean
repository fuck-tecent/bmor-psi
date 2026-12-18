import Conjectures.ArxivProblems.DeanFive.Part11

/-
Copyright 2026 AkiRA-COM-FP and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Original proof https://github.com/lefttosolve2/open-math-agents/blob/fe4bee13eff805303eeb4f012289d67b732cf65b/proofs/Arxiv.2605.02731.dean_conjecture.variants.five.lean
Original contribution https://github.com/lefttosolve2/open-math-agents/pull/4803
Adapted for the frozen Dean k=5 statement and Mathlib 4.36.
The proof was split into modules. The cycle-length definition is included locally.
-/

section M12
namespace DeanK5
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y : V} {z : Option V} {q : ℕ}
def Ici0 (G : SimpleGraph V) (C : Finset V) (v : V) : Prop :=
  v∈C∧¬ Lk0 G (C.erase v)
structure Ibo0 (G : SimpleGraph V) (C B : Finset V) : Prop where
  subset : B⊆C
  card : 2≤ B.card
  linked : Lk0 G B
  erase_linked : ∀ v∈B,Lk0 G (B.erase v)
  separates : ∀ v∈C,v∉B→ ∃ c∈B,∀ w∈B,¬ Rc0 G (C.erase c) v w
def Bb0 (G : SimpleGraph V) (C B : Finset V) (v : V) : Prop :=
  ∃ u∈C,u∉B∧G.Adj v u
structure Fb0 (G : SimpleGraph V) (C : Finset V) (y : V) (z : Option V)
    (B : Finset V) (b : V) : Prop where
  block : Ibo0 G C B
  exit_mem : b∈B
  exit_reach : Rc0 G (C\B.erase b) b y
  exception : ∃ e : Option V,
    (∀ v∈B.erase b,(Ici0 G C v∨v=y∨z=some v)→ e=some v) ∧
      ∃ v∈B.erase b,e≠some v
omit [Fintype V] [DecidableRel G.Adj] in
theorem Ibo0.maximal {A B D : Finset V} (hB : Ibo0 G A B)
    (hBD : B⊆D) (hDA : D⊆A) (hD : ∀ w∈D,Lk0 G (D.erase w)) : D=B:=by
  refine Finset.Subset.antisymm (fun v hv=>?_) hBD
  by_contra hvB
  obtain ⟨c,hc,hsep⟩:=hB.separates v (hDA hv) hvB
  have hcard:=Finset.card_erase_add_one hc
  obtain ⟨u,hu⟩:=Finset.card_pos.mp (show 0 < (B.erase c).card by have:=hB.card;omega)
  have hv' : v∈D.erase c:=Finset.mem_erase.mpr ⟨fun e=>hvB (e ▸ hc),hv⟩
  exact hsep u (Finset.mem_of_mem_erase hu)
    ((hD c (hBD hc) v hv' u (Finset.erase_subset_erase _ hBD hu)).mono (Finset.erase_subset_erase _ hDA))
namespace Fb
open Cb Fa
omit [Fintype V] [DecidableRel G.Adj] in
theorem qe5 {A : Finset V} {u v : V} (h : Rc0 G A u v) :
    ∃ n,Pi0 G A u v n:=by
  obtain ⟨p,hp⟩:=h
  exact ⟨_,p.bypass,p.bypass_isPath,rfl,fun w hw=>hp w (p.support_bypass_subset_support hw)⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem qi4 {A : Finset V} {u v : V} (h : Rc0 G A u v) (hne : u≠v) :
    ∃ a∈A,G.Adj u a:=by
  obtain ⟨p,hp⟩:=h
  cases p with
  | nil=>exact (hne rfl).elim
  | cons had p=>exact ⟨_,hp _ (by simp),had⟩
omit [Fintype V] [DecidableRel G.Adj] in
theorem qi5 {A B : Finset V} {u v : V} (h : Rc0 G A u v) (hv : v∈B) :
    ∃ a∈B,Rc0 G (A\B.erase a) u a:=by
  obtain ⟨p,hp⟩:=h
  obtain ⟨a,ha,r,hrs,hr,-⟩:=qe9 (·∈B) p hv
  exact ⟨a,ha,r,fun t ht=>Finset.mem_sdiff.mpr
    ⟨hp t (hrs t ht),fun h=>(Finset.ne_of_mem_erase h) (hr t ht (Finset.mem_of_mem_erase h))⟩⟩
omit [Fintype V] [DecidableRel G.Adj] in
theorem qr1 {A P : Finset V} {w u v : V}
    (_ : P⊆A.erase w) (hcl : ∀ c∈P,∀ d∈A.erase w,G.Adj c d→ d∈P)
    (hu : u∈P) (hv : v∉P) (r : Rc0 G (A.erase w) u v) : False:=by
  obtain ⟨p,hp⟩:=r
  exact hv (qb9 (D:=fun d=>d∉A.erase w)
    (fun c hc d h=>or_iff_not_imp_right.mpr fun hn=>hcl c hc d (not_not.mp hn) h)
    p hu (fun a ha h=>h (hp a ha)) v p.end_mem_support)
omit [Fintype V] [DecidableRel G.Adj] in
theorem qaj9 {A P : Finset V} {w : V} (hA : Lk0 G A) (hw : w∈A)
    (hP : P⊆A.erase w) (hne : P.Nonempty)
    (hcl : ∀ c∈P,∀ d∈A.erase w,G.Adj c d→ d∈P) (hl : Lk0 G P) :
    Lk0 G (insert w P):=by
  obtain ⟨v,hv⟩:=hne
  obtain ⟨c,hc,r⟩:=qi5 (hA w hw v (Finset.mem_of_mem_erase (hP hv))) hv
  obtain ⟨a,ha,had⟩:=qi4 r.symm (Finset.ne_of_mem_erase (hP hc))
  have haw : a=w:=by
    by_contra h
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_erase.mpr ⟨had.ne.symm,
      hcl c hc a (Finset.mem_erase.mpr ⟨h,(Finset.mem_sdiff.mp ha).1⟩) had⟩)
  subst a
  have hcw : Rc0 G (insert w P) w c :=
    Rc0.adj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hc) had.symm
  refine qa4 w fun a ha=>?_
  rcases Finset.mem_insert.mp ha with rfl|ha
  · exact Rc0.refl (Finset.mem_insert_self _ _)
  · exact hcw.trans ((hl c hc a ha).mono (Finset.subset_insert _ _))
omit [Fintype V] [DecidableRel G.Adj] in
theorem qah8 {A P B : Finset V} {w : V} (hw : w∈A)
    (hP : P⊆A.erase w) (hcl : ∀ c∈P,∀ d∈A.erase w,G.Adj c d→ d∈P)
    (hB : Ibo0 G (insert w P) B) : Ibo0 G A B:=by
  classical
  have hsub : insert w P⊆A:=Finset.insert_subset_iff.mpr
    ⟨hw,hP.trans (Finset.erase_subset _ _)⟩
  refine ⟨hB.subset.trans hsub,hB.card,hB.linked,hB.erase_linked,?_⟩
  intro v hv hvB
  let f : V→ V:=fun a=>if a∈P then a else w
  have hfix (a : V) (ha : a∈insert w P) : f a=a:=by
    rcases Finset.mem_insert.mp ha with rfl|ha
    · simp [f]
    · simp [f,ha]
  by_cases hgate : w∈B∧v∉P
  · refine ⟨w,hgate.1,fun a ha r=>?_⟩
    have haP:=(Finset.mem_insert.mp (hB.subset ha)).resolve_left (Finset.ne_of_mem_erase r.right_mem)
    exact qr1 hP hcl haP hgate.2 r.symm
  have hfB : f v∉B:=by
    by_cases hvP : v∈P
    · simpa [f,hvP] using hvB
    · simpa [f,hvP] using fun hwB=>hgate ⟨hwB,hvP⟩
  have hgoal (c : V) (hc : c∈B)
      (hs : ∀ a∈B,¬ Rc0 G ((insert w P).erase c) (f v) a) :
      ∀ a∈B,¬ Rc0 G (A.erase c) v a:=by
    intro a ha r
    by_cases hcw : c=w
    · subst w
      have haP:=(Finset.mem_insert.mp (hB.subset ha)).resolve_left (Finset.ne_of_mem_erase r.right_mem)
      obtain ⟨p,hp⟩:=r.symm
      have hstay:=qb9 (D:=fun d=>d∉A.erase c)
        (fun d hd e he=>or_iff_not_imp_right.mpr fun hn=>hcl d hd e (not_not.mp hn) he)
        p haP (fun d hd hn=>hn (hp d hd))
      have hvP:=hstay _ p.end_mem_support
      apply hs a ha
      simp only [f,ite_eq_left hvP]
      exact Rc0.symm ⟨p,fun d hd=>Finset.mem_erase.mpr
        ⟨Finset.ne_of_mem_erase (hp d hd),Finset.mem_insert_of_mem (hstay d hd)⟩⟩
    · have hproj:=r.proj (H:=G) (t:=(insert w P).erase c) f
        (fun d hd e he hed=>by
          have hadj : ∀ i∈P,∀ j∈A,j∉P→ G.Adj i j→ j=w :=
            fun i hi j hj hjP hij=>by
              by_contra hjw
              exact hjP (hcl i hi j (Finset.mem_erase.mpr ⟨hjw,hj⟩) hij)
          by_cases hdP : d∈P <;> by_cases heP : e∈P
          · exact Or.inr (by simpa [f,hdP,heP] using hed)
          · simpa [f,hdP,heP,hadj d hdP e (Finset.mem_of_mem_erase he) heP hed] using
              (Or.inr hed : d=e∨G.Adj d e)
          · simpa [f,hdP,heP,hadj e heP d (Finset.mem_of_mem_erase hd) hdP hed.symm] using
              (Or.inr hed : d=e∨G.Adj d e)
          · exact Or.inl (by simp [f,hdP,heP]))
        (fun d hd=>by
          by_cases hdP : d∈P
          · change (if d∈P then d else w)∈(insert w P).erase c
            rw [ite_eq_left hdP]
            exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hd,Finset.mem_insert.mpr (Or.inr hdP)⟩
          · change (if d∈P then d else w)∈(insert w P).erase c
            rw [ite_eq_right hdP]
            exact Finset.mem_erase.mpr ⟨Ne.symm hcw,Finset.mem_insert_self w P⟩)
      exact hs a ha (hfix a (hB.subset ha) ▸ hproj)
  have hfv : f v∈insert w P:=by by_cases h : v∈P <;> simp [f,h]
  obtain ⟨c,hc,hs⟩:=hB.separates (f v) hfv hfB
  exact ⟨c,hc,hgoal c hc hs⟩
def qm3 (G : SimpleGraph V) (A M : Finset V) : Prop :=
  ∃ B,Ibo0 G A B∧∃ E : Finset V,E⊆B∧E.card≤ 2∧(B\E).Nonempty ∧
    ∀ v∈B,(v∈M∨Bb0 G A B v)→ v∈E
def Side (G : SimpleGraph V) (A : Finset V) (w : V) (P : Finset V) : Prop :=
  P⊆A.erase w∧P.Nonempty∧Lk0 G P ∧
    ∀ c∈P,∀ d∈A.erase w,G.Adj c d→ d∈P
omit [Fintype V] [DecidableRel G.Adj] in
theorem qag6 {A : Finset V} {w v : V} (hv : v∈A.erase w) :
    ∃ P,v∈P∧Side G A w P:=by
  obtain ⟨P,hP,hvP,hcl,hreach⟩:=qg2 (G:=G) _ hv
  refine ⟨P,hvP,hP,⟨v,hvP⟩,fun a ha b hb=>?_,hcl⟩
  have hin (u : V) (hu : u∈P) : Rc0 G P v u:=by
    obtain ⟨p,hp⟩:=hreach u hu
    exact ⟨p,qb9 (D:=fun d=>d∉A.erase w)
      (fun c hc d h=>or_iff_not_imp_right.mpr fun hn=>hcl c hc d (not_not.mp hn) h)
      p hvP (fun d hd hn=>hn (hp d hd))⟩
  exact (hin a ha).symm.trans (hin b hb)
omit [Fintype V] [DecidableRel G.Adj] in
theorem qo3 {A P Q : Finset V} {w : V}
    (hP : Side G A w P) (hQ : Side G A w Q) (h : P≠Q) : Disjoint P Q:=by
  refine Finset.disjoint_left.mpr fun a ha hqa=>h (Finset.Subset.antisymm ?_ ?_)
  · intro b hb
    by_contra hqb
    exact qr1 hQ.1 hQ.2.2.2 hqa hqb ((hP.2.2.1 a ha b hb).mono hP.1)
  · intro b hb
    by_contra hpb
    exact qr1 hP.1 hP.2.2.2 ha hpb ((hQ.2.2.1 a hqa b hb).mono hQ.1)
omit [Fintype V] [DecidableRel G.Adj] in
theorem qak4 {A M P : Finset V} {w : V} (hw : w∈A)
    (hP : Side G A w P) (h : qm3 G (insert w P) (insert w (M∩P))) :
    qm3 G A M:=by
  obtain ⟨B,hB,E,hEB,hc,hne,hE⟩:=h
  refine ⟨B,qah8 hw hP.1 hP.2.2.2 hB,E,hEB,hc,hne,fun v hv hm=>?_⟩
  apply hE v hv
  rcases Finset.mem_insert.mp (hB.subset hv) with rfl|hvP
  · exact Or.inl (Finset.mem_insert_self _ _)
  rcases hm with hm|⟨u,hu,huB,had⟩
  · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hm,hvP⟩))
  · refine Or.inr ⟨u,?_,huB,had⟩
    by_cases huw : u=w
    · exact huw ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hP.2.2.2 v hvP u (Finset.mem_erase.mpr ⟨huw,hu⟩) had)
theorem qs3 {A P : Finset V} {w v : V} (hP : Side G A w P)
    (hw : w∈A) (hv : v∈P) :
    G.neighborFinset v∩A=G.neighborFinset v∩insert w P:=by
  ext a
  simp only [mem_neighbors_in,Finset.mem_insert]
  refine and_congr_right fun ha=>⟨fun haA=>?_,fun h=>h.elim (· ▸ hw) fun h =>
    Finset.mem_of_mem_erase (hP.1 h)⟩
  by_cases haw : a=w
  · exact Or.inl haw
  · exact Or.inr (hP.2.2.2 v hv a (Finset.mem_erase.mpr ⟨haw,haA⟩) ha)
theorem qy5 (A M : Finset V) (hM : M⊆A) (hm : M.card≤ 2)
    (hc : 2≤ A.card) (hl : Lk0 G A) (hn : ¬ qm3 G A M) :
    M.card=2∧∀ v∈A,(G.neighborFinset v∩A).card=if v∈M then 1 else 2:=by
  classical
  induction A using Finset.strongInduction generalizing M with
  | H A ih =>
    by_cases hcut : ∃ w∈A,¬ Lk0 G (A.erase w)
    · obtain ⟨w,hw,hb⟩:=hcut
      obtain ⟨R,hR,⟨u,hu⟩,⟨v,hv,hvR⟩,hRcl⟩:=qg6 hb
      obtain ⟨P,huP,hP⟩:=qag6 (hR hu)
      obtain ⟨Q,hvQ,hQ⟩:=qag6 hv
      have hPQ : P≠Q:=by
        rintro rfl
        exact qr1 hR hRcl hu hvR ((hP.2.2.1 u huP v hvQ).mono hP.1)
      have hdis:=qo3 hP hQ hPQ
      have proper (D : Finset V) (hD : Side G A w D) (e : ∃ a∈A.erase w,a∉D) :
          insert w D ⊂ A:=by
        have hsub:=Finset.insert_subset_iff.mpr ⟨hw,hD.1.trans (Finset.erase_subset _ _)⟩
        obtain ⟨a,ha,haD⟩:=e
        exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨a,Finset.mem_of_mem_erase ha,
          fun h=>(Finset.mem_insert.mp h).elim (Finset.ne_of_mem_erase ha) haD⟩
      have recSide (D : Finset V) (hD : Side G A w D) (hD' : insert w D ⊂ A)
          (hDc : (M∩D).card≤ 1) :
          (M∩D).card=1∧∀ a∈insert w D,
            (G.neighborFinset a∩insert w D).card=if a∈insert w (M∩D) then 1 else 2:=by
        have hcn : (insert w (M∩D)).card=(M∩D).card+1 :=
          Finset.card_insert_of_notMem fun hwD =>
            Finset.notMem_erase w _ (hD.1 (Finset.mem_inter.mp hwD).2)
        have hcard : (insert w D).card=D.card+1 :=
          Finset.card_insert_of_notMem fun hwD=>Finset.notMem_erase w _ (hD.1 hwD)
        have hp:=hD.2.1.card_pos
        obtain ⟨hc',hdegs⟩:=ih (insert w D) hD' (insert w (M∩D))
          (Finset.insert_subset_insert w Finset.inter_subset_right) (by omega) (by omega)
          (qaj9 hl hw hD.1 hD.2.1 hD.2.2.2 hD.2.2.1)
          (fun h=>hn (qak4 hw hD h))
        exact ⟨by omega,hdegs⟩
      have hP':=proper P hP ⟨v,hv,Finset.disjoint_right.mp hdis hvQ⟩
      have hQ':=proper Q hQ ⟨u,hR hu,Finset.disjoint_left.mp hdis huP⟩
      have hsum : (M∩P).card+(M∩Q).card≤ M.card:=by
        rw [← Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
          Finset.inter_subset_right hdis)]
        exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      have hpc : (M∩P).card≤ 1:=by
        by_contra h
        have hh:=(recSide Q hQ hQ' (by omega)).1
        omega
      have hqc : (M∩Q).card≤ 1:=by
        by_contra h
        have hh:=(recSide P hP hP' (by omega)).1
        omega
      obtain ⟨hpm,hpd⟩:=recSide P hP hP' hpc
      obtain ⟨hqm,hqd⟩:=recSide Q hQ hQ' hqc
      have hmcover : (M∩P)∪(M∩Q)=M:=by
        apply Finset.eq_of_subset_of_card_le
          (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
        rw [Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
          Finset.inter_subset_right hdis)]
        omega
      have hcover : ∀ a∈A.erase w,a∈P∨a∈Q:=by
        intro a ha
        by_contra h
        obtain ⟨D,haD,hD⟩:=qag6 ha
        have hdp : D≠P:=fun e=>h (Or.inl (e ▸ haD))
        have hdq : D≠Q:=fun e=>h (Or.inr (e ▸ haD))
        have hdP:=qo3 hD hP hdp
        have hdQ:=qo3 hD hQ hdq
        have he : M∩D=∅:=by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro c hc
          obtain ⟨hcm,hcD⟩:=Finset.mem_inter.mp hc
          rcases Finset.mem_union.mp (hmcover.symm ▸ hcm) with hcp|hcq
          · exact Finset.disjoint_left.mp hdP hcD (Finset.mem_inter.mp hcp).2
          · exact Finset.disjoint_left.mp hdQ hcD (Finset.mem_inter.mp hcq).2
        have hd:=(recSide D hD (proper D hD ⟨u,hR hu,Finset.disjoint_right.mp hdP huP⟩)
          (by simp [he])).1
        simp [he] at hd
      have hwn : w∉M:=by
        rw [← hmcover]
        simp [show w∉P from fun h=>Finset.notMem_erase _ _ (hP.1 h),
          show w∉Q from fun h=>Finset.notMem_erase _ _ (hQ.1 h)]
      refine ⟨by omega,fun a ha=>?_⟩
      by_cases haw : a=w
      · subst a
        have hnp : G.neighborFinset w∩insert w P=G.neighborFinset w∩P:=by
          ext c
          simp only [mem_neighbors_in,Finset.mem_insert]
          exact and_congr_right fun hj=>or_iff_right hj.ne.symm
        have hnq : G.neighborFinset w∩insert w Q=G.neighborFinset w∩Q:=by
          ext c
          simp only [mem_neighbors_in,Finset.mem_insert]
          exact and_congr_right fun hj=>or_iff_right hj.ne.symm
        have hu : G.neighborFinset w∩A =
            (G.neighborFinset w∩P)∪(G.neighborFinset w∩Q):=by
          ext c
          simp only [mem_neighbors_in,Finset.mem_union]
          exact ⟨fun ⟨hj,hc⟩=>(hcover c (Finset.mem_erase.mpr ⟨hj.ne.symm,hc⟩)).imp
              (fun h=>⟨hj,h⟩) (fun h=>⟨hj,h⟩),
            fun h=>h.elim (fun ⟨hj,h⟩=>⟨hj,Finset.mem_of_mem_erase (hP.1 h)⟩)
              (fun ⟨hj,h⟩=>⟨hj,Finset.mem_of_mem_erase (hQ.1 h)⟩)⟩
        have h1:=hpd w (Finset.mem_insert_self _ _)
        have h2:=hqd w (Finset.mem_insert_self _ _)
        rw [hnp,ite_eq_left (Finset.mem_insert_self _ _)] at h1
        rw [hnq,ite_eq_left (Finset.mem_insert_self _ _)] at h2
        rw [hu,Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
          Finset.inter_subset_right hdis),h1,h2,ite_eq_right hwn]
      · rcases hcover a (Finset.mem_erase.mpr ⟨haw,ha⟩) with hp|hq
        · rw [qs3 hP hw hp,hpd a (Finset.mem_insert_of_mem hp)]
          simp [haw,hp]
        · rw [qs3 hQ hw hq,hqd a (Finset.mem_insert_of_mem hq)]
          simp [haw,hq]
    · have hdel : ∀ w∈A,Lk0 G (A.erase w):=fun w hw=>not_not.mp fun h=>hcut ⟨w,hw,h⟩
      have he : A=M:=by
        apply Finset.Subset.antisymm ?_ hM
        by_contra h
        exact hn ⟨A,⟨subset_rfl,hc,hl,hdel,fun _ hv hv'=>(hv' hv).elim⟩,
          M,hM,hm,Finset.sdiff_nonempty.mpr h,fun v _ hv=>hv.elim id
            (fun ⟨u,hu,hu',_⟩=>(hu' hu).elim)⟩
      have h₂ : A.card=2:=by rw [he] at hc ⊢;omega
      refine ⟨he ▸ h₂,fun a ha=>?_⟩
      obtain ⟨v,hv,hva⟩:=Finset.exists_mem_notMem_of_card_lt_card
        (show ({a} : Finset V).card < A.card by simp [h₂])
      have hne : v≠a:=by simpa using hva
      have hset : A={a,v}:=(Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hv⟩)
        (by rw [h₂,Finset.card_pair (Ne.symm hne)])).symm
      have hAdj : G.Adj a v:=by
        obtain ⟨c,hc,hadj⟩:=qi4 (hl a ha v hv) (Ne.symm hne)
        have hcv : c=v:=(show c=a∨c=v by simpa [hset] using hc).resolve_left hadj.ne.symm
        exact hcv ▸ hadj
      have hN : G.neighborFinset a∩A={v}:=by
        ext c
        simp [hset,hAdj]
      simp [hN,← he,ha]
omit [Fintype V] [DecidableRel G.Adj] in
theorem qi8 {A B : Finset V} {u a : V}
    (hr : Rc0 G (A\B.erase a) u a) (hu : u≠a) : Bb0 G A B a:=by
  obtain ⟨d,hd,had⟩:=qi4 hr.symm (Ne.symm hu)
  exact ⟨d,(Finset.mem_sdiff.mp hd).1,fun h=>(Finset.mem_sdiff.mp hd).2
    (Finset.mem_erase.mpr ⟨had.ne.symm,h⟩),had⟩
omit [Fintype V] [DecidableRel G.Adj] in
theorem qa7 {A B : Finset V} {a : V} (hA : Lk0 G A)
    (hB : Ibo0 G A B) (ha : a∈B) : Bb0 G A B a↔Ici0 G A a:=by
  classical
  constructor
  · rintro ⟨v,hv,hvB,hav⟩
    obtain ⟨c,hc,hsep⟩:=hB.separates v hv hvB
    have hca : c=a:=by
      by_contra h
      exact hsep a ha (Rc0.adj (Finset.mem_erase.mpr ⟨fun e=>hvB (e.symm ▸ hc),hv⟩)
        (Finset.mem_erase.mpr ⟨Ne.symm h,hB.subset ha⟩) hav.symm)
    subst c
    refine ⟨hB.subset ha,fun hl=>?_⟩
    have hcard:=Finset.card_erase_add_one ha
    obtain ⟨d,hd⟩:=Finset.card_pos.mp (show 0 < (B.erase a).card by have:=hB.card;omega)
    exact hsep d (Finset.mem_of_mem_erase hd)
      (hl v (Finset.mem_erase.mpr ⟨hav.ne.symm,hv⟩) d
        (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hd,hB.subset (Finset.mem_of_mem_erase hd)⟩))
  · intro haCut
    by_contra hn
    have hl:=hB.erase_linked a ha
    have hsub : B.erase a⊆A.erase a:=Finset.erase_subset_erase _ hB.subset
    have hcard:=Finset.card_erase_add_one ha
    obtain ⟨d,hd⟩:=Finset.card_pos.mp (show 0 < (B.erase a).card by have:=hB.card;omega)
    apply haCut.2 (qa4 d fun v hv=>?_)
    by_cases hvB : v∈B
    · exact (hl d hd v (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hv,hvB⟩)).mono hsub
    · obtain ⟨c,hc,hvc⟩:=qi5
        (hA v (Finset.mem_of_mem_erase hv) d (hB.subset (Finset.mem_of_mem_erase hd)))
        (Finset.mem_of_mem_erase hd)
      have hca : c≠a:=fun e=>hn (e ▸ qi8 hvc (fun f=>hvB (f.symm ▸ hc)))
      refine ((hl d hd c (Finset.mem_erase.mpr ⟨hca,hc⟩)).mono hsub).trans (hvc.symm.mono ?_)
      exact fun u hu=>Finset.mem_erase.mpr ⟨fun e=>(Finset.mem_sdiff.mp hu).2
        (e.symm ▸ Finset.mem_erase.mpr ⟨Ne.symm hca,ha⟩),(Finset.mem_sdiff.mp hu).1⟩
omit [Fintype V] [DecidableRel G.Adj] in
theorem qag8 {A M : Finset V} (hA : Lk0 G A) (hy : y∈A)
    (hM : ∀ v∈A,(v=y∨z=some v)→ v∈M) (hm : qm3 G A M) :
    ∃ B b,Fb0 G A y z B b:=by
  classical
  obtain ⟨B,hB,E,hEB,hEc,hne,hmark⟩:=hm
  obtain ⟨u,hu⟩:=hne
  obtain ⟨b,hb,hr⟩:=qi5
    (hA y hy u (hB.subset (Finset.mem_sdiff.mp hu).1)) (Finset.mem_sdiff.mp hu).1
  have hbE : b∈E:=by
    by_cases hby : b=y
    · exact hmark b hb (Or.inl (hM b (hB.subset hb) (Or.inl hby)))
    · exact hmark b hb (Or.inr (qi8 hr (Ne.symm hby)))
  have hc:=Finset.card_erase_add_one hbE
  have hs : (E.erase b).card≤ 1:=by omega
  have hu' : u∈B.erase b:=Finset.mem_erase.mpr
    ⟨fun e=>(Finset.mem_sdiff.mp hu).2 (e.symm ▸ hbE),(Finset.mem_sdiff.mp hu).1⟩
  refine ⟨B,b,hB,hb,hr.symm,?_⟩
  have hcover (v : V) (hv : v∈B.erase b) (h : Ici0 G A v∨v=y∨z=some v) :
      v∈E.erase b:=Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hv,
    hmark v (Finset.mem_of_mem_erase hv) (h.elim
      (fun h=>Or.inr ((qa7 hA hB (Finset.mem_of_mem_erase hv)).mpr h))
      (fun h=>Or.inl (hM v (hB.subset (Finset.mem_of_mem_erase hv)) h)))⟩
  by_cases h : (E.erase b).Nonempty
  · obtain ⟨v,hv⟩:=h
    refine ⟨some v,fun w hw hm=>congrArg some (Finset.card_le_one.mp hs v hv w (hcover w hw hm)),
      u,hu',fun e=>(Finset.mem_sdiff.mp hu).2 (Option.some.inj e ▸ Finset.mem_of_mem_erase hv)⟩
  · exact ⟨none,fun w hw hm=>(h ⟨w,hcover w hw hm⟩).elim,u,hu',by simp⟩
omit [Fintype V] in
theorem qan3 (C : Finset V) (y : V) (z : Option V)
    [DecidablePred (fun v=>v=y∨z=some v)] :
    (C.filter (fun v=>v=y∨z=some v)).card≤ 2:=by
  cases z with
  | none =>
    refine (Finset.card_le_card (t:={y}) fun v hv=>?_).trans (by simp)
    simpa using (Finset.mem_filter.mp hv).2
  | some zv =>
    exact (Finset.card_le_card (t:={y,zv}) fun v hv=>by
      have h:=(Finset.mem_filter.mp hv).2
      simpa [Option.some.injEq,eq_comm (a:=zv)] using h).trans (by simpa using Finset.card_insert_le y ({zv} : Finset V))
theorem qh3 {C : Finset V} {v b : V}
    (hc : (G.neighborFinset v∩C).card=1) (hb : b∈C) (h : G.Adj v b) :
    G.neighborFinset v∩C={b} :=
  (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (mem_neighbors_in.mpr ⟨h,hb⟩))
    (by rw [hc,Finset.card_singleton])).symm
end Fb
open Fa Fb
variable (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q)
    (W : Wc0 G x y z)
include ih hHyp hq4 hfail W in
theorem qb1 : ∃ B b,Fb0 G W.C y z B b:=by
  classical
  let M:=W.C.filter (fun v=>v=y∨z=some v)
  have hy:=qc2 W
  have hl:=linked W
  by_cases hm : qm3 G W.C M
  · exact qag8 hl hy (fun v hv h=>Finset.mem_filter.mpr ⟨hv,h⟩) hm
  have hlow:=qn3 ih hHyp hq4 hfail W
  have hh:=hlow.trans (Finset.card_filter_le W.C _)
  obtain ⟨hcM,hdeg⟩:=qy5 W.C M (Finset.filter_subset _ _)
    (qan3 W.C y z) hh hl hm
  obtain ⟨zv,hz,hzC,hzy⟩ : ∃ zv,z=some zv∧zv∈W.C∧zv≠y:=by
    have hyM : y∈M:=Finset.mem_filter.mpr ⟨hy,Or.inl rfl⟩
    obtain ⟨v,hv,hvy⟩:=Finset.exists_mem_notMem_of_card_lt_card
      (show ({y} : Finset V).card < M.card by simp [hcM])
    have hne : v≠y:=by simpa using hvy
    exact ⟨v,(Finset.mem_filter.mp hv).2.resolve_left hne,(Finset.mem_filter.mp hv).1,hne⟩
  have hzM : zv∈M:=Finset.mem_filter.mpr ⟨hzC,Or.inr hz⟩
  obtain ⟨b,hbC,hzb⟩:=qi4 (hl zv hzC y hy) hzy
  have hby : b≠y:=by
    intro e
    exact qd5 ih hHyp hq4 hfail zv hz
      (fun f=>qa1 W hzC (f.symm ▸ W.core.x_mem_verts)) hzy (e ▸ hzb.symm)
  have hbz : b≠zv:=hzb.ne.symm
  have hbM : b∉M:=fun h=>(Finset.mem_filter.mp h).2.elim hby
    (fun e=>hbz (Option.some.inj (e.symm.trans hz)))
  have hz1 : (G.neighborFinset zv∩W.C).card=1:=by simpa [hzM] using hdeg zv hzC
  have hb2 : (G.neighborFinset b∩W.C).card=2:=by simpa [hbM] using hdeg b hbC
  obtain ⟨c,hc,hcz,hpair,-,hc3⟩ :=
    (qh2 ih hHyp hq4 hfail W hz hzC hzy hbC hby
      (qh3 hz1 hbC hzb) hb2).2.2.2.2.2
  have hcy : c=y:=by
    by_contra h
    have hd:=hc3 h
    have he:=hdeg c hc
    split at he <;> omega
  subst c
  have hbyAdj : G.Adj b y:=mem_neighbors_in.mp
    (hpair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) |>.1
  have hyM : y∈M:=Finset.mem_filter.mpr ⟨hy,Or.inl rfl⟩
  have hy1 : (G.neighborFinset y∩W.C).card=1:=by simpa [hyM] using hdeg y hy
  have hyN:=qh3 hy1 hbC hbyAdj.symm
  have hzN:=qh3 hz1 hbC hzb
  exfalso
  apply qg0 ih hHyp hq4 hfail W
  refine ⟨b,zv,hz,Finset.Subset.antisymm ?_ (Finset.insert_subset_iff.mpr
    ⟨hy,Finset.insert_subset_iff.mpr ⟨hbC,Finset.singleton_subset_iff.mpr hzC⟩⟩)⟩
  intro a ha
  obtain ⟨p,hp⟩:=hl y hy a ha
  exact qb9 (C:={y,b,zv}) (D:=fun d=>d∉W.C)
    (fun v hv u had=>by
      apply or_iff_not_imp_right.mpr
      intro hu
      have huN:=mem_neighbors_in.mpr ⟨had,not_not.mp hu⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl
      · rw [hyN] at huN
        exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp huN)))
      · rw [hpair] at huN
        rcases Finset.mem_insert.mp huN with rfl|h
        · simp
        · rw [Finset.mem_singleton] at h
          exact h ▸ Finset.mem_insert_self _ _
      · rw [hzN] at huN
        exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp huN))))
    p (by simp) (fun d hd hn=>hn (hp d hd)) a p.end_mem_support
namespace Fb
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem qad8 {A D E : Finset V} {u v w : V} {m n : ℕ}
    (p : Pi0 G A u v m) (r : Pi0 G D v w n) (hAD : ∀ a∈A,a∈D→ a=v)
    (hA : A⊆E) (hD : D⊆E) :
    Pi0 G E u w (m+n):=by
  obtain ⟨P,hP,hPl,hPs⟩:=p
  obtain ⟨R,hR,hRl,hRs⟩:=r
  have h:=qa3 hP hR fun a ha hb=>hAD a (hPs a ha) (hRs a hb)
  refine ⟨P.append R,h.1,by rw [h.2.1,hPl,hRl],fun a ha=>?_⟩
  exact ((Walk.mem_support_append_iff _ _).mp ha).elim (fun ha=>hA (hPs a ha))
    fun ha=>hD (hRs a ha)
omit [Fintype V] [DecidableRel G.Adj] in
theorem qp1 {A B : Finset V} {b u : V} (hB : Fb0 G A y z B b)
    (hu : u∈B) (hr : Rc0 G (A.erase b) y u) : False:=by
  have hyb:=Finset.ne_of_mem_erase hr.left_mem
  have hyB : y∉B:=fun hy =>
    (Finset.mem_sdiff.mp hB.exit_reach.right_mem).2 (Finset.mem_erase.mpr ⟨hyb,hy⟩)
  obtain ⟨c,hc,hsep⟩:=hB.block.separates y (Finset.mem_of_mem_erase hr.left_mem) hyB
  by_cases hcb : c=b
  · exact hsep u hu (hcb.symm ▸ hr)
  · apply hsep b hB.exit_mem
    exact hB.exit_reach.symm.mono fun a ha=>Finset.mem_erase.mpr
      ⟨fun e=>(Finset.mem_sdiff.mp ha).2 (e.symm ▸ Finset.mem_erase.mpr ⟨hcb,hc⟩),
        (Finset.mem_sdiff.mp ha).1⟩
omit [Fintype V] [DecidableRel G.Adj] in
theorem qr2 {C B : Finset V} {b v : V} {e : Option V}
    (he : ∀ u∈B.erase b,(Ici0 G C u∨u=y∨z=some u)→ e=some u)
    (hv : v∈B) (hvb : v≠b) (hve : e≠some v) :
    ¬ Ici0 G C v∧v≠y∧z≠some v:=by
  have hh:=fun h=>hve (he v (Finset.mem_erase.mpr ⟨hvb,hv⟩) h)
  exact ⟨fun h=>hh (Or.inl h),fun h=>hh (Or.inr (Or.inl h)),fun h=>hh (Or.inr (Or.inr h))⟩
theorem qah1 {t : V} (ht : W.isFlat=some t) :
    Ici0 G W.C t:=by
  have hmode : Ifo0 W.base W.core t∧Ft0 z W.base t:=by
    simpa only [ht] using W.h_mode
  obtain ⟨hf,htr⟩:=hmode
  have hyt : G.Adj y t:=by rw [← mem_neighborFinset,htr.2.2.2.2.1];exact hf.2.1
  have hmem:=mem_compIn.mpr (Rc0.adj
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y,W.core.y_notMem_verts⟩)
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t,hf.t₀_notMem⟩) hyt)
  rw [← W.hC_eq] at hmem
  refine ⟨hmem,fun hl=>?_⟩
  obtain ⟨u,hu,huy,hut⟩ : ∃ u∈W.C,u≠y∧u≠t:=by
    have h:=W.h_flat_large t ht
    obtain ⟨u,hu,hut⟩:=Finset.exists_mem_notMem_of_card_lt_card
      (show ({t} : Finset V).card < (W.C.filter (fun v=>v≠y∧z≠some v)).card by
        simp only [Finset.card_singleton];omega)
    exact ⟨u,(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2.1,by simpa using hut⟩
  obtain ⟨a,ha,hya⟩:=qi4 (hl y (Finset.mem_erase.mpr ⟨hyt.ne,qc2 W⟩)
    u (Finset.mem_erase.mpr ⟨hut,hu⟩)) (Ne.symm huy)
  have haT : a∈W.base.T:=by rwa [← htr.2.2.2.2.1,mem_neighborFinset]
  have haT' : a∈W.core.T:=by
    rw [hf.2.2.2.1]
    exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase ha,haT⟩
  exact qa1 W (Finset.mem_of_mem_erase ha) (W.core.T_subset_verts haT')
theorem qv8 {B : Finset V} {b v : V}
    (hB : Fb0 G W.C y z B b) (hv : v∈B) (hc : ¬ Ici0 G W.C v) :
    G.neighborFinset v∩W.C=G.neighborFinset v∩B:=by
  ext w
  simp only [mem_neighbors_in]
  refine and_congr_right fun hw=>⟨fun hwC=>?_,fun h=>hB.block.subset h⟩
  by_contra hwB
  exact hc ((qa7 (linked W) hB.block hv).mp ⟨w,hwC,hwB,hw⟩)
theorem qx4 {B : Finset V} (hB : B⊆W.C) :
    B.card+1 < Fintype.card V:=by
  obtain ⟨t,ht⟩:=Finset.card_pos.mp (show 0 < W.core.T.card by have:=W.core.two_le_T;omega)
  have hx : x∉B:=fun hx=>qa1 W (hB hx) W.core.x_mem_verts
  have ht' : t∉insert x B:=fun h=>(Finset.mem_insert.mp h).elim
    (fun e=>W.core.x_notMem_T (e ▸ ht)) (fun h=>qa1 W (hB h) (W.core.T_subset_verts ht))
  simpa [Finset.card_insert_of_notMem hx] using Cb.card_lt_of_notMem ht'
theorem qae4 {B : Finset V} (v : (B : Set V)) :
    (G.induce (B : Set V)).degree v=(G.neighborFinset v.1∩B).card:=by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _=>w.1) (fun w hw=>?_) (fun _ _ _ _ h=>Subtype.ext h) ?_
  · exact mem_neighbors_in.mpr ⟨((G.induce (B : Set V)).mem_neighborFinset v w).mp hw,w.2⟩
  · intro w hw
    obtain ⟨had,hwB⟩:=mem_neighbors_in.mp hw
    exact ⟨⟨w,hwB⟩,((G.induce (B : Set V)).mem_neighborFinset v _).mpr had,rfl⟩
end Fb
include ih W in
theorem qd6 {B K : Finset V} {b : V} (hB : Fb0 G W.C y z B b)
    (e : Option V) {n : ℕ} (hn : 1≤ n) (hn4 : n≤ 4) (hK : Disjoint K B)
    (hattach : ∃ u∈B.erase b,∃ k∈K,G.Adj u k)
    (hwit : ∃ u∈B.erase b,e≠some u)
    (hdeg : ∀ v∈B.erase b,e≠some v→ n+1≤ (G.neighborFinset v∩B).card +
      if (G.neighborFinset v∩K).Nonempty then 1 else 0) :
    ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
      ∀ i : Fin n,∃ k∈K,Pi0 G (insert k B) k b (a+i.val*d):=by
  classical
  let I:=G.induce (B : Set V)
  let Z : Finset (B : Set V):=Finset.univ.filter fun v=>(G.neighborFinset v.1∩K).Nonempty
  have hZ : ∀ v : (B : Set V),v∈Z↔∃ k∈K,G.Adj v.1 k:=by
    intro v
    simp only [Z,Finset.mem_filter_univ,Finset.Nonempty,mem_neighbors_in]
    exact ⟨fun ⟨k,hk,ha⟩=>⟨k,ha,hk⟩,fun ⟨k,hk,ha⟩=>⟨k,ha,hk⟩⟩
  let J:=av0 I Z
  let r : (B : Set V):=⟨b,hB.exit_mem⟩
  have hroot : Rt0 J none (some r) :=
    Cb.rooted_adjoin Z hB.exit_mem hB.block.card hB.block.linked fun w hw v hv=>by
      by_cases hwb : w=b
      · subst w
        obtain ⟨u,hu,k,hk,ha⟩:=hattach
        exact ⟨u,hu,Or.inr ⟨Finset.mem_of_mem_erase hu,(hZ _).mpr ⟨k,hk,ha⟩⟩,
          hB.block.erase_linked b hw u hu v hv⟩
      · have hb:=Finset.mem_erase.mpr ⟨Ne.symm hwb,hB.exit_mem⟩
        exact ⟨b,hb,Or.inl rfl,hB.block.erase_linked w hw b hb v hv⟩
  let π (v : V) : Option (B : Set V):=if hv : v∈B then some ⟨v,hv⟩ else none
  have hπi (v : (B : Set V)) : π v.1=some v:=dite_eq_left v.2
  have hπo (v : V) (hv : v∈K) : π v=none:=dite_eq_right (Finset.disjoint_left.mp hK hv)
  have hedge : J.edgeFinset.card≤ G.edgeFinset.card :=
    Cb.card_edge_le_of_proj π (fun a c hac=>by
      cases a <;> cases c
      · exact (adjoin_not_adj_none hac).elim
      · rename_i v
        obtain ⟨k,hk,h⟩:=(hZ v).mp hac
        exact ⟨k,v.1,h.symm,hπo k hk,hπi v⟩
      · rename_i v
        obtain ⟨k,hk,h⟩:=(hZ v).mp hac
        exact ⟨v.1,k,h,hπi v,hπo k hk⟩
      · rename_i u v
        exact ⟨u.1,v.1,hac,hπi u,hπi v⟩)
  have hm:=qx4 W hB.block.subset
  have hcard : Fintype.card (Option (B : Set V))=B.card+1:=by simp
  obtain ⟨e',he'⟩:=Cb.exists_pull (W:=(B : Set V)) Subtype.val_injective e
  have hh : Ch0 J none (some r) (e'.map some) n:=by
    refine ⟨hn,hroot,?_,?_⟩
    · obtain ⟨v,hv,he⟩:=hwit
      exact ⟨some ⟨v,Finset.mem_of_mem_erase hv⟩,by simp,by simpa [r] using Finset.ne_of_mem_erase hv,
        fun h=>he ((he' _).mp (Cb.map_some_iff.mp h))⟩
    · intro v hv hvr hve
      cases v with
      | none=>exact (hv rfl).elim
      | some v =>
        have hvb : v.1≠b:=fun h=>hvr (congrArg some (Subtype.ext h))
        have he : e≠some v.1:=fun h=>hve (Cb.map_some_iff.mpr ((he' _).mpr h))
        rw [show J.degree (some v)=I.degree v+if v∈Z then 1 else 0 from qi2 Z v,
          qae4]
        have hZ' : v∈Z↔(G.neighborFinset v.1∩K).Nonempty:=by
          simp only [Z,Finset.mem_filter_univ]
        rw [ite_congr (propext hZ') (fun _=>rfl) (fun _=>rfl)]
        exact hdeg v.1 (Finset.mem_erase.mpr ⟨hvb,v.2⟩) he
  obtain ⟨a,d,ha,hd,hp⟩:=ih _ J none (some r) (e'.map some) n hn4 (by rw [hcard];omega) hh
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp',hpl⟩:=hp i
  obtain ⟨v,hv,m,hmp,hml,-⟩:=qf4 hp'
  obtain ⟨k,hk,had⟩:=(hZ v).mp hv
  obtain ⟨P,hP,hPl,-,hPs⟩:=qd3 (G:=G) (B : Set V) hmp
  exact ⟨k,hk,((show Pi0 G B v.1 b m.length from ⟨P,hP,hPl,hPs⟩).cons had.symm
    (Finset.disjoint_left.mp hK hk)).len (hml.symm.trans hpl)⟩
namespace Fb
omit [Fintype V] [DecidableRel G.Adj] in
theorem qj3 {B K A : Finset V}
    {b : V} (hBA : B⊆A)
    (hKA : Disjoint K A) {n a d : ℕ}
    (hP : ∀ i : Fin n,∃ k∈K,Pi0 G (insert k B) k b (a+i.val*d))
    (r : ℕ) (hR : Pi0 G (A\B.erase b) b y r) :
    ∀ i : Fin n,∃ k∈K,Pi0 G (insert k A) k y (a+r+i.val*d):=by
  intro i
  obtain ⟨k,hk,hp⟩:=hP i
  refine ⟨k,hk,(qad8 hp hR ?_ (Finset.insert_subset_insert k hBA)
    (Finset.sdiff_subset.trans (Finset.subset_insert _ _))).len (by omega)⟩
  intro v hv hvR
  have hvB:=(Finset.mem_insert.mp hv).resolve_left
    (fun e=>Finset.disjoint_left.mp hKA hk (e ▸ (Finset.mem_sdiff.mp hvR).1))
  exact Classical.byContradiction fun h=>(Finset.mem_sdiff.mp hvR).2 (Finset.mem_erase.mpr ⟨h,hvB⟩)
theorem qd8 :
    Disjoint W.core.verts W.C :=
  Finset.disjoint_left.mpr fun _ h h'=>qa1 W h' h
theorem qag1 {v : V} (hv : v∈W.core.verts) :
    ∃ a,Pi0 G W.core.verts x v a:=by
  rcases Cc0.mem_verts.mp hv with rfl|hs|ht
  · exact ⟨0,Pi0.nil W.core.x_mem_verts⟩
  · have hp : 0 < W.core.ell:=by
      cases hk : W.core.kind
      · rw [(W.core.shape1 hk).1] at hs
        exact (Finset.notMem_empty _ hs).elim
      · rw [W.core.ell_t2 hk];have:=W.core.two_le_T;omega
      · rw [W.core.ell_t3 hk];exact Finset.card_pos.mpr ⟨v,hs⟩
    obtain ⟨a,d,-,-,hP⟩:=qaf1 W.core
    exact ⟨_,hP v hs ⟨0,hp⟩⟩
  · obtain ⟨a,d,-,-,hP⟩:=qaf0 W.core
    exact ⟨_,hP v ht ⟨0,by omega⟩⟩
theorem qm9 {B : Finset V} {b v : V}
    (hB : Fb0 G W.C y z B b) (hv : v∈B) (hc : ¬ Ici0 G W.C v) :
    G.degree v=(G.neighborFinset v∩B).card+(G.neighborFinset v∩W.core.verts).card:=by
  rw [qj4 W (hB.block.subset hv),qv8 W hB hv hc]
theorem qs8 {B K : Finset V} (hB : B⊆W.C)
    (hK : K⊆W.core.verts) : Disjoint K B :=
  Disjoint.mono hK hB (qd8 W)
include ih hHyp hq4 hfail W in
theorem no_T {B : Finset V} {b : V} (hB : Fb0 G W.C y z B b) :
    ∀ u∈B.erase b,∀ t∈W.core.T,¬ G.Adj u t:=by
  classical
  intro u hu t ht h
  obtain ⟨e,he,hwit⟩:=hB.exception
  have hell:=W.h_ell_le_tight hfail
    (Or.inr ⟨u,hB.block.subset (Finset.mem_of_mem_erase hu),t,ht,h⟩)
  have hk : Disjoint W.core.T W.C:=Disjoint.mono W.core.T_subset_verts subset_rfl (qd8 W)
  have hq:=hHyp.1
  obtain ⟨a,d,ha,hd,hP⟩:=qd6 ih W hB e
    (n:=q - W.core.ell) (by omega) (by omega) (Disjoint.mono_right hB.block.subset hk)
    ⟨u,hu,t,ht,h⟩ hwit (fun v hv hve=>by
      have hvB:=Finset.mem_of_mem_erase hv
      have hvC:=hB.block.subset hvB
      obtain ⟨hcut,hvy,hvz⟩:=qr2 he hvB (Finset.ne_of_mem_erase hv) hve
      have hflat : W.isFlat≠some v:=fun h=>hcut (qah1 W h)
      have hdg:=hHyp.2.2.2 v (fun e=>qa1 W hvC (e.symm ▸ W.core.x_mem_verts)) hvy hvz
      have hsplit:=qm9 W hB hvB hcut
      obtain ⟨hlim,hh⟩:=W.h_ext_deg v (qa1 W hvC) hvy hflat
      split
      · omega
      · rename_i hn
        have hlt : (G.neighborFinset v∩W.core.verts).card≠W.core.ell+1:=by
          intro heq
          obtain ⟨k,hk,hvk⟩:=hh heq
          exact hn ⟨k,mem_neighbors_in.mpr ⟨hvk,hk⟩⟩
        omega)
  obtain ⟨r,hR⟩:=qe5 hB.exit_reach
  have hh:=qag4 W (n:=q - W.core.ell) (b:=a+r) (by omega) (by omega) hd
    (qj3 hB.block.subset hk hP r hR)
  exact hfail ((show W.core.ell+1+(q - W.core.ell) - 1=q by omega) ▸ hh)
def qc5 (G : SimpleGraph V) (B K : Finset V) (b : V)
    [DecidablePred (fun k=>∃ u∈B.erase b,G.Adj u k)] : Finset V :=
  K.filter fun k=>∃ u∈B.erase b,G.Adj u k
theorem qv6 {b : V} {P : Finset V}
    (hb : b∈W.C) (hP : Side G W.C b P) :
    ∃ k∈W.core.verts,∃ u∈P,G.Adj k u:=by
  obtain ⟨v,hv⟩:=hP.2.1
  have hx : x∉P:=fun h=>qa1 W (Finset.mem_of_mem_erase (hP.1 h)) W.core.x_mem_verts
  have hxb : x≠b:=fun e=>qa1 W hb (e ▸ W.core.x_mem_verts)
  obtain ⟨u,hu,hr⟩:=qi5 ((kConn_two_iff.mp W.hK).2 b x (by simpa using hxb)
    v (by simpa using Finset.ne_of_mem_erase (hP.1 hv))) hv
  obtain ⟨k,hk,had⟩:=qi4 hr.symm (fun e=>hx (e ▸ hu))
  have hkP : k∉P:=fun hkP=>(Finset.mem_sdiff.mp hk).2 (Finset.mem_erase.mpr ⟨had.ne.symm,hkP⟩)
  refine ⟨k,(qh9 W (Finset.mem_of_mem_erase (hP.1 hu)) had).resolve_left ?_,u,hu,had.symm⟩
  exact fun h=>hkP (hP.2.2.2 u hu k (Finset.mem_erase.mpr
    ⟨Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hk).1,h⟩) had)
include ih hHyp hq4 hfail W in
theorem qr8 {B : Finset V} {b : V} (hB : Fb0 G W.C y z B b)
    (h0 : ∀ u∈B.erase b,∀ k∈W.core.verts,¬ G.Adj u k) : False:=by
  classical
  obtain ⟨e,he,u,hu,hue⟩:=hB.exception
  have huB:=Finset.mem_of_mem_erase hu
  have huC : u∈W.C.erase b:=Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hu,hB.block.subset huB⟩
  obtain ⟨P,huP,hP⟩:=qag6 huC
  have hyP : y∉P:=fun h=>qp1 hB huB ((hP.2.2.1 y h u huP).mono hP.1)
  have hbP : b∉P:=fun h=>Finset.notMem_erase _ _ (hP.1 h)
  have hcl : ∀ a∈P,∀ v∈W.C,G.Adj a v→ v∈P∨v=b:=fun a ha v hv had=>by
    by_cases h : v=b
    · exact Or.inr h
    · exact Or.inl (hP.2.2.2 a ha v (Finset.mem_erase.mpr ⟨h,hv⟩) had)
  obtain ⟨r,R,hR,hRl,hRs⟩:=qe5 hB.exit_reach
  have hRC : ∀ a∈R.support,a∈W.C:=fun a ha=>(Finset.mem_sdiff.mp (hRs a ha)).1
  have hRP:=qv1 hbP hyP hcl hR hRC
  obtain ⟨k,hk,v,hv,hkv⟩:=qv6 W (hB.block.subset hB.exit_mem) hP
  have hj : Rc0 G (insert k P) k u :=
    (Rc0.adj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hv) hkv).trans
      ((hP.2.2.1 v hv u huP).mono (Finset.subset_insert _ _))
  obtain ⟨c,hc,hkc⟩:=qi5 hj huB
  have hkB : k∉B:=fun h=>qa1 W (hB.block.subset h) hk
  have hck : c≠k:=fun h=>hkB (h ▸ hc)
  have hcP:=(Finset.mem_insert.mp (Finset.mem_sdiff.mp hkc.right_mem).1).resolve_left hck
  have hcb : c≠b:=fun h=>hbP (h ▸ hcP)
  have hce : e=some c:=by
    by_contra hn
    obtain ⟨hcut,-,-⟩:=qr2 he hc hcb hn
    obtain ⟨w,hw,hcw⟩:=qi4 hkc.symm hck
    have hwB : w∉B:=fun h=>(Finset.mem_sdiff.mp hw).2 (Finset.mem_erase.mpr ⟨hcw.ne.symm,h⟩)
    rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hw).1 with rfl|hwP
    · exact h0 c (Finset.mem_erase.mpr ⟨hcb,hc⟩) _ hk hcw
    · exact hcut ((qa7 (linked W) hB.block hc).mp
        ⟨w,Finset.mem_of_mem_erase (hP.1 hwP),hwB,hcw⟩)
  have huc : u≠c:=fun h=>hue (h.symm ▸ hce)
  have hcard : 2 < B.card:=by
    have hs : ({u,c,b} : Finset V)⊆B:=Finset.insert_subset_iff.mpr
      ⟨huB,Finset.insert_subset_iff.mpr ⟨hc,Finset.singleton_subset_iff.mpr hB.exit_mem⟩⟩
    have hh:=Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem (by simpa using And.intro huc (Finset.ne_of_mem_erase hu)),
      Finset.card_pair hcb] at hh
    omega
  have hroot:=qb4 hcb hcard
    (fun w hw=>(hB.block.erase_linked w hw).mono_graph le_sup_left) hc hB.exit_mem
  obtain ⟨a,d,ha,hd,hPaths⟩:=Cb.induce_call (ih.toAt hq4) B hc hB.exit_mem none hHyp.1
    hroot (by have:=qx4 W hB.block.subset;omega)
    (fun w hw hwc hwb _=>by
      have hwe : e≠some w:=fun f=>hwc (Option.some.inj (f.symm.trans hce))
      obtain ⟨hcut,hwy,hwz⟩:=qr2 he hw hwb hwe
      have hwC:=hB.block.subset hw
      refine ⟨hHyp.2.2.2 w (fun e=>qa1 W hwC (e.symm ▸ W.core.x_mem_verts)) hwy hwz,
        fun v hv=>?_⟩
      rcases qh9 W hwC hv with hvC|hvC
      · by_contra h
        exact hcut ((qa7 (linked W) hB.block hw).mp ⟨v,hvC,h,hv⟩)
      · exact (h0 w (Finset.mem_erase.mpr ⟨hwb,hw⟩) v hvC hv).elim)
    ⟨u,huB,huc,Finset.ne_of_mem_erase hu,by simp⟩
  obtain ⟨j,hJ⟩:=qe5 hkc
  obtain ⟨i,hI⟩:=qag1 W hk
  have hQ : Pi0 G ((W.core.verts∪P)\B.erase c) x c (i+j) :=
    qad8 hI hJ (fun v hv h=>(Finset.mem_insert.mp (Finset.mem_sdiff.mp h).1).resolve_right
      (fun h=>qa1 W (Finset.mem_of_mem_erase (hP.1 h)) hv))
      (fun v hv=>Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hv,
        fun h=>qa1 W (hB.block.subset (Finset.mem_of_mem_erase h)) hv⟩)
      (fun v hv=>Finset.mem_sdiff.mpr ⟨(Finset.mem_insert.mp (Finset.mem_sdiff.mp hv).1).elim
        (fun e=>Finset.mem_union_left _ (e.symm ▸ hk)) (Finset.mem_union_right _),
        (Finset.mem_sdiff.mp hv).2⟩)
  refine hfail ⟨i+j+a+r,d,by omega,hd,fun l=>?_⟩
  obtain ⟨p,hp,hpl,hps⟩:=hPaths l
  obtain ⟨Q,hQp,hQl,hQs⟩:=hQ
  have h1:=qa3 hQp hp fun v hv hv'=>by
    by_contra h
    exact (Finset.mem_sdiff.mp (hQs v hv)).2 (Finset.mem_erase.mpr ⟨h,hps v hv'⟩)
  have h2:=qa3 h1.1 hR fun v hv hv'=>by
    rcases (Walk.mem_support_append_iff _ _).mp hv with h|h
    · exact ((Finset.mem_union.mp (Finset.mem_sdiff.mp (hQs v h)).1).elim
        (qa1 W (hRC v hv')) (hRP v hv')).elim
    · by_contra hn
      exact (Finset.mem_sdiff.mp (hRs v hv')).2 (Finset.mem_erase.mpr ⟨hn,hps v h⟩)
  exact ⟨(Q.append p).append R,h2.1,by rw [h2.2.1,h1.2.1,hQl,hpl,hRl];omega⟩
theorem qx6 {B : Finset V} {b : V}
    (hT : ∀ u∈B.erase b,∀ t∈W.core.T,¬ G.Adj u t) {u k : V}
    (hu : u∈B.erase b) (hk : k∈W.core.verts) (had : G.Adj u k) :
    k=x∨k∈W.core.S :=
  (Cc0.mem_verts.mp hk).elim Or.inl fun h=>Or.inr (h.resolve_right fun ht=>hT u hu k ht had)
include ih hHyp hq4 hfail W in
theorem qr7 {B : Finset V} {b k : V} (hB : Fb0 G W.C y z B b)
    (hk : k∈W.core.verts) (ha : ∃ u∈B.erase b,G.Adj u k)
    (honly : ∀ u∈B.erase b,∀ w∈W.core.verts,G.Adj u w→ w=k) : False:=by
  classical
  obtain ⟨e,he,hwit⟩:=hB.exception
  have hsub : ({k} : Finset V)⊆W.core.verts:=Finset.singleton_subset_iff.mpr hk
  obtain ⟨a,d,ha',hd,hP⟩:=qd6 ih W hB e hHyp.1 hq4
    (qs8 W hB.block.subset hsub) (by simpa using ha) hwit (fun u hu hue=>by
      have huB:=Finset.mem_of_mem_erase hu
      have huC:=hB.block.subset huB
      obtain ⟨hcut,huy,huz⟩:=qr2 he huB (Finset.ne_of_mem_erase hu) hue
      have hdeg:=hHyp.2.2.2 u (fun e=>qa1 W huC (e.symm ▸ W.core.x_mem_verts)) huy huz
      have hsplit:=qm9 W hB huB hcut
      have hN : G.neighborFinset u∩W.core.verts⊆G.neighborFinset u∩{k}:=by
        intro v hv
        obtain ⟨had,hv⟩:=mem_neighbors_in.mp hv
        exact mem_neighbors_in.mpr ⟨had,Finset.mem_singleton.mpr (honly u hu v hv had)⟩
      split
      · have hcard:=(Finset.card_le_card hN).trans (Finset.card_le_card Finset.inter_subset_right)
        simp only [Finset.card_singleton] at hcard
        omega
      · rename_i h
        have hc:=Finset.card_le_card hN
        rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty] at hc
        omega)
  obtain ⟨r,hR⟩:=qe5 hB.exit_reach
  obtain ⟨i,hI⟩:=qag1 W hk
  have hp:=qj3 hB.block.subset (Disjoint.mono_left hsub (qd8 W)) hP r hR
  have hh:=qae9 (p:=1) (n:=q) (a:=i) (b:=a+r) (d:=1) (e:=d)
    le_rfl hHyp.1 (by omega) (Or.inl rfl) hd (fun j=>by
      obtain ⟨v,hv,h⟩:=hp j
      obtain rfl:=Finset.mem_singleton.mp hv
      exact ⟨v,h,fun l=>by simpa [show l.val=0 by omega] using hI⟩) (qd8 W)
  exact hfail ((show 1+q - 1=q by omega) ▸ hh)
end Fb
include ih hHyp hq4 hfail W in
theorem qa6 {B : Finset V} {b : V} (hB : Fb0 G W.C y z B b) :
    (∀ u∈B.erase b,∀ t∈W.core.T,¬ G.Adj u t) ∧
    (∀ u∈B.erase b,∀ k∈W.core.verts,G.Adj u k→ k=x∨k∈W.core.S) ∧
    2≤ (qc5 G B (insert x W.core.S) b).card:=by
  classical
  have hT:=no_T ih hHyp hq4 hfail W hB
  have hA:=fun u hu k hk had=>qx6 W hT (u:=u) (k:=k) hu hk had
  refine ⟨hT,hA,?_⟩
  let K:=qc5 G B (insert x W.core.S) b
  have hm {k : V} : k∈K↔(k=x∨k∈W.core.S)∧∃ u∈B.erase b,G.Adj u k:=by
    simp only [K,qc5,Finset.mem_filter,Finset.mem_insert]
  change 2≤ K.card
  by_contra hn
  have hc : K.card≤ 1:=by omega
  by_cases hne : K.Nonempty
  · obtain ⟨k,hk⟩:=hne
    obtain ⟨hk',ha⟩:=hm.mp hk
    have hkH : k∈W.core.verts:=hk'.elim (fun e=>e.symm ▸ W.core.x_mem_verts)
      (fun h=>W.core.S_subset_verts h)
    exact qr7 ih hHyp hq4 hfail W hB hkH ha (fun u hu v hv had =>
      Finset.card_le_one.mp hc v (hm.mpr ⟨hA u hu v hv had,u,hu,had⟩) k hk)
  · exact qr8 ih hHyp hq4 hfail W hB (fun u hu k hk had =>
      hne ⟨k,hm.mpr ⟨hA u hu k hk had,u,hu,had⟩⟩)
include ih hHyp hq4 hfail W in
theorem qu7 : W.core.kind≠.t1:=by
  classical
  intro hk
  obtain ⟨B,b,hB⟩:=qb1 ih hHyp hq4 hfail W
  have h:=(qa6 ih hHyp hq4 hfail W hB).2.2
  rw [(W.core.shape1 hk).1] at h
  have h':=Finset.card_filter_le (insert x (∅ : Finset V)) (fun k=>∃ u∈B.erase b,G.Adj u k)
  have hc : (insert x (∅ : Finset V)).card=1:=by simp
  unfold qc5 at h
  omega
namespace Fb
theorem qao2 {B : Finset V} {b : V}
    (h : 2≤ (qc5 G B (insert x W.core.S) b).card) :
    ∃ u∈B.erase b,∃ s∈W.core.S,G.Adj u s:=by
  by_contra hn
  have hs : qc5 G B (insert x W.core.S) b⊆{x}:=by
    intro k hk
    obtain ⟨hk,u,hu,had⟩:=Finset.mem_filter.mp hk
    exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp hk).resolve_right
      fun hs=>hn ⟨u,hu,k,hs,had⟩)
  have hc:=Finset.card_le_card hs
  simp only [Finset.card_singleton] at hc
  omega
theorem qz6 {B : Finset V} {b v : V}
    (hB : Fb0 G W.C y z B b) (hv : v∈B.erase b) (hcut : ¬ Ici0 G W.C v)
    (hT : ∀ t∈W.core.T,¬ G.Adj v t) {loss : ℕ} (hpos : 1≤ loss)
    (hbound : (G.neighborFinset v∩W.core.verts).card≤ loss+1) :
    G.degree v≤ (G.neighborFinset v∩B).card +
      (if (G.neighborFinset v∩W.core.S).Nonempty then 1 else 0)+loss:=by
  rw [qm9 W hB (Finset.mem_of_mem_erase hv) hcut]
  split
  · omega
  · rename_i hS
    have hs : G.neighborFinset v∩W.core.verts⊆{x}:=by
      intro w hw
      obtain ⟨had,hw⟩:=mem_neighbors_in.mp hw
      rcases Cc0.mem_verts.mp hw with h|h|h
      · exact Finset.mem_singleton.mpr h
      · exact (hS ⟨w,mem_neighbors_in.mpr ⟨had,h⟩⟩).elim
      · exact (hT w h had).elim
    have hs':=Finset.card_le_card hs
    simp only [Finset.card_singleton] at hs'
    omega
theorem qz8 : W.core.kind=W.base.kind:=by
  cases h : W.isFlat with
  | none =>
    have hh:=W.h_mode
    simp only [h] at hh
    rw [hh.1]
  | some v =>
    have hh : Ifo0 W.base W.core v∧Ft0 z W.base v:=by
      simpa only [h] using W.h_mode
    exact hh.1.2.2.1.trans hh.1.1.symm
end Fb
include ih hHyp hq4 hfail W in
theorem qu6 : W.core.kind≠.t2:=by
  classical
  intro hk
  have hk':=(qz8 W).symm.trans hk
  have htri : ∀ H : Cc0 G x y,2≤ H.kind.rank :=
    fun H=>(show 2≤ Ck0.t2.rank by decide).trans (W.hopt.1.rank_ge hk' H)
  obtain ⟨B,b,hB⟩:=qb1 ih hHyp hq4 hfail W
  obtain ⟨hT,hA,hAS⟩:=qa6 ih hHyp hq4 hfail W hB
  obtain ⟨e,he,hwit⟩:=hB.exception
  have hcl:=W.core.shape2 hk
  have hq:=qb6 ih hHyp hq4 hfail
  have hs : Disjoint W.core.S W.C:=Disjoint.mono_left W.core.S_subset_verts (qd8 W)
  obtain ⟨a,d,ha,hd,hP⟩:=qd6 ih W hB e (n:=q - 1) (by omega)
    (by omega) (Disjoint.mono_right hB.block.subset hs) (qao2 W hAS) hwit (fun v hv hve=>by
      have hvB:=Finset.mem_of_mem_erase hv
      have hvC:=hB.block.subset hvB
      obtain ⟨hc,hvy,hvz⟩:=qr2 he hvB (Finset.ne_of_mem_erase hv) hve
      have hdg:=hHyp.2.2.2 v (fun e=>qa1 W hvC (e.symm ▸ W.core.x_mem_verts)) hvy hvz
      have hbound : (G.neighborFinset v∩W.core.verts).card≤ 1+1:=by
        by_cases hx : G.Adj x v
        · have hsub : G.neighborFinset v∩W.core.verts⊆{x}:=by
            intro k h
            obtain ⟨had,h⟩:=mem_neighbors_in.mp h
            exact Finset.mem_singleton.mpr ((hA v hv k h had).resolve_right fun hk =>
              qg7 htri W.core.x_ne_y hx (hcl.2.2.1 k hk) had hvy
                (fun e=>W.core.y_notMem_S (e ▸ hk)))
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hsub : G.neighborFinset v∩W.core.verts⊆W.core.S:=by
            intro k h
            obtain ⟨had,h⟩:=mem_neighbors_in.mp h
            exact (hA v hv k h had).resolve_left fun e=>hx (e ▸ had.symm)
          exact (Finset.card_le_card hsub).trans (by omega)
      have h:=qz6 W hB hv hc (hT v hv) le_rfl hbound
      omega)
  obtain ⟨r,hR⟩:=qe5 hB.exit_reach
  have hQ:=qj3 hB.block.subset hs hP r hR
  have h:=qae9 (A:=W.core.verts) (B:=W.C) (p:=2) (n:=q - 1) (a:=1)
    (b:=a+r) (d:=2) (e:=d) (by omega) (by omega) (by omega) (Or.inr rfl) hd
    (fun j=>by
      obtain ⟨s,hs,h⟩:=hQ j
      refine ⟨s,h,fun i=>qh8 W.core hk hs _ ?_⟩
      rcases qa8 i with rfl|rfl
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨by decide,?_⟩)
        have:=W.core.two_le_T
        rw [W.core.ell_t2 hk]
        change 3≤ W.core.T.card+2
        omega) (qd8 W)
  exact hfail ((show 2+(q - 1) - 1=q by omega) ▸ h)
namespace Fb
include ih hHyp hq4 hfail W in
theorem qap8 {B : Finset V} {b : V} (hB : Fb0 G W.C y z B b)
    {loss : ℕ} (hpos : 1≤ loss) (hsmall : loss < q) (hell : W.core.ell≤ loss+1) :
    ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
      ∀ i : Fin (q - loss),∃ s∈W.core.S,Pi0 G (insert s B) s b (a+i.val*d):=by
  obtain ⟨hT,-,hAS⟩:=qa6 ih hHyp hq4 hfail W hB
  obtain ⟨e,he,hwit⟩:=hB.exception
  refine qd6 ih W hB e (by omega) (by omega)
    (qs8 W hB.block.subset W.core.S_subset_verts) (qao2 W hAS) hwit ?_
  intro v hv hve
  have hvB:=Finset.mem_of_mem_erase hv
  have hvC:=hB.block.subset hvB
  obtain ⟨hc,hvy,hvz⟩:=qr2 he hvB (Finset.ne_of_mem_erase hv) hve
  have hdg:=hHyp.2.2.2 v (fun e=>qa1 W hvC (e.symm ▸ W.core.x_mem_verts)) hvy hvz
  have hm : W.isFlat≠some v:=fun h=>hc (qah1 W h)
  obtain ⟨hle,hsat⟩:=W.h_ext_deg v (qa1 W hvC) hvy hm
  have hbound : (G.neighborFinset v∩W.core.verts).card≤ W.core.ell:=by
    by_contra hn
    obtain ⟨t,ht,hvt⟩:=hsat (by omega)
    exact hT v hv t ht hvt
  have hd:=qz6 W hB hv hc (hT v hv) hpos (hbound.trans hell)
  omega
omit [Fintype V] [DecidableRel G.Adj] in
theorem qak5 {C B : Finset V} {b v : V} (hB : Fb0 G C y z B b)
    (hv : v∉B) (hvy : v≠y) (hdel : Lk0 G (C.erase v)) :
    ∃ r,Pi0 G ((C.erase v)\B.erase b) b y r:=by
  have hy : y∈C:=(Finset.mem_sdiff.mp hB.exit_reach.right_mem).1
  obtain ⟨c,hc,hr⟩:=qi5
    (hdel y (Finset.mem_erase.mpr ⟨Ne.symm hvy,hy⟩) b
      (Finset.mem_erase.mpr ⟨fun e=>hv (e ▸ hB.exit_mem),hB.block.subset hB.exit_mem⟩)) hB.exit_mem
  have hcb : c=b:=by
    by_contra hn
    apply qp1 hB hc (hr.mono ?_)
    exact fun u hu=>Finset.mem_erase.mpr ⟨fun e=>(Finset.mem_sdiff.mp hu).2
      (e.symm ▸ Finset.mem_erase.mpr ⟨Ne.symm hn,hB.exit_mem⟩),
      Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hu).1⟩
  subst c
  exact qe5 hr.symm
end Fb
include ih hHyp hq4 hfail W in
theorem qc6 : W.core.kind=.t3∧W.core.ell=1:=by
  classical
  have h1:=qu7 ih hHyp hq4 hfail W
  have h2:=qu6 ih hHyp hq4 hfail W
  have hk : W.core.kind=.t3:=by
    cases h : W.core.kind
    · exact (h1 h).elim
    · exact (h2 h).elim
    · rfl
  refine ⟨hk,?_⟩
  obtain ⟨B,b,hB⟩:=qb1 ih hHyp hq4 hfail W
  obtain ⟨u,hu,s,hs,hus⟩:=qao2 W
    (qa6 ih hHyp hq4 hfail W hB).2.2
  have hpos : 1≤ W.core.ell:=W.core.ell_t3 hk ▸ Finset.card_pos.mpr ⟨s,hs⟩
  have hmax:=W.h_ell_le hfail
  by_contra hne
  obtain ⟨a,d,ha,hd,hP⟩:=qap8 ih hHyp hq4 hfail W hB
    (loss:=W.core.ell - 1) (by omega) (by omega) (by omega)
  obtain ⟨r,hR⟩:=qe5 hB.exit_reach
  have hdis:=Disjoint.mono_left W.core.S_subset_verts (qd8 W)
  have h:=qal6 W (n:=q - (W.core.ell - 1)) (b:=a+r) (by omega) hpos hd
    (qj3 hB.block.subset hdis hP r hR)
  exact hfail ((show W.core.ell+(q - (W.core.ell - 1)) - 1=q by omega) ▸ h)
namespace Fb
include ih hHyp hq4 hfail W in
theorem qq6 {v s : V} (hv : v∈W.C) (hvy : v≠y)
    (hcut : ¬ Ici0 G W.C v) (hS : W.core.S={s}) (ht : ∃ t∈W.core.T,G.Adj v t)
    (d : ℕ) (hd : d=1∨d=2)
    (hP : ∀ i : Fin 2,Pi0 G (insert v W.core.verts) x s (2+i.val*d)) : False:=by
  classical
  have hq:=qb6 ih hHyp hq4 hfail
  have hell:=(qc6 ih hHyp hq4 hfail W).2
  obtain ⟨B,b,hB⟩:=qb1 ih hHyp hq4 hfail W
  have hT:=(qa6 ih hHyp hq4 hfail W hB).1
  have hvB : v∉B:=by
    intro hvB
    by_cases hvb : v=b
    · subst v
      exact hcut ((qa7 (linked W) hB.block hB.exit_mem).mp
        (qi8 hB.exit_reach.symm (Ne.symm hvy)))
    · obtain ⟨t,ht,had⟩:=ht
      exact hT v (Finset.mem_erase.mpr ⟨hvb,hvB⟩) t ht had
  obtain ⟨r,hR⟩:=qak5 hB hvB hvy (by
    by_contra hn
    exact hcut ⟨hv,hn⟩)
  obtain ⟨a,e,ha,he,hQ⟩:=qap8 ih hHyp hq4 hfail W hB
    (loss:=1) le_rfl (by omega) (by omega)
  have hds : Disjoint (insert v W.core.verts) (W.C.erase v):=by
    refine Finset.disjoint_left.mpr fun u hu huc=>?_
    exact (Finset.mem_insert.mp hu).elim (Finset.ne_of_mem_erase huc)
      (qa1 W (Finset.mem_of_mem_erase huc))
  have hbsub : B⊆W.C.erase v:=fun u hu =>
    Finset.mem_erase.mpr ⟨fun e=>hvB (e ▸ hu),hB.block.subset hu⟩
  have hdp : Disjoint W.core.S (W.C.erase v):=Disjoint.mono
    W.core.S_subset_verts (Finset.erase_subset _ _) (qd8 W)
  have hL:=qj3 hbsub hdp hQ r hR
  have hh:=qae9 (p:=2) (n:=q - 1) (a:=2) (b:=a+r) (d:=d) (e:=e)
    (by omega) (by omega) (by omega) hd he
    (fun j=>by
      obtain ⟨w,hw,h⟩:=hL j
      have hw' : w=s:=Finset.mem_singleton.mp (hS ▸ hw)
      subst w
      exact ⟨s,h,hP⟩) hds
  exact hfail ((show 2+(q - 1) - 1=q by omega) ▸ hh)
end Fb
include ih hHyp hq4 hfail W in
theorem qn2 {v : V} (hv : v∈W.C) (hvy : v≠y) (_hvz : z≠some v)
    (hcut : ¬ Ici0 G W.C v) :
    (G.neighborFinset v∩W.core.T).card≤ 1 ∧
      ((∃ s∈W.core.S,G.Adj v s)→ ∀ t∈W.core.T,¬ G.Adj v t):=by
  classical
  obtain ⟨hk,hell⟩:=qc6 ih hHyp hq4 hfail W
  obtain ⟨s,hS⟩:=Finset.card_eq_one.mp ((W.core.ell_t3 hk).symm.trans hell)
  have hs : s∈W.core.S:=hS.symm ▸ Finset.mem_singleton_self s
  have hshape:=W.core.shape3 hk
  have hvH:=qa1 W hv
  have two (t : V) (ht : t∈W.core.T) : Pi0 G (insert v W.core.verts) x s 2:=by
    have h:=(Pi0.edge (hshape.2.2.1 t ht)).concat (hshape.2.2.2.2.2 s hs t ht).symm
      (by simp [show s≠x from fun e=>W.core.x_notMem_S (e ▸ hs),
        show s≠t from fun e=>Finset.disjoint_left.mp W.core.disj hs (e.symm ▸ ht)])
    apply h.mono
    simp [Finset.insert_subset_iff,W.core.x_mem_verts,W.core.T_subset_verts ht,
      W.core.S_subset_verts hs]
  constructor
  · by_contra hn
    obtain ⟨t,ht,u,hu,htu⟩:=Finset.one_lt_card.mp (show 1 < (G.neighborFinset v∩W.core.T).card by omega)
    obtain ⟨hvt,ht⟩:=mem_neighbors_in.mp ht
    obtain ⟨hvu,hu⟩:=mem_neighbors_in.mp hu
    have htH:=W.core.T_subset_verts ht
    have huH:=W.core.T_subset_verts hu
    have hvx : v≠x:=fun e=>hvH (e.symm ▸ W.core.x_mem_verts)
    have hvt' : v≠t:=hvt.ne
    have hvu' : v≠u:=hvu.ne
    have hutx : u≠x:=fun e=>W.core.x_notMem_T (e ▸ hu)
    have hst : s≠t:=fun e=>Finset.disjoint_left.mp W.core.disj hs (e.symm ▸ ht)
    have hsu : s≠u:=fun e=>Finset.disjoint_left.mp W.core.disj hs (e.symm ▸ hu)
    have hsx : s≠x:=fun e=>W.core.x_notMem_S (e ▸ hs)
    have hsv : s≠v:=fun e=>hvH (e ▸ W.core.S_subset_verts hs)
    apply qq6 ih hHyp hq4 hfail W hv hvy hcut hS ⟨t,ht,hvt⟩ 2 (Or.inr rfl)
    intro i
    rcases qa8 i with rfl|rfl
    · exact two t ht
    · have p:=(Pi0.edge (hshape.2.2.1 t ht)).concat hvt.symm (by simp [hvx,hvt'])
      have p':=p.concat hvu (by simp [Ne.symm hvu',hutx,Ne.symm htu])
      have p'':=p'.concat (hshape.2.2.2.2.2 s hs u hu).symm (by simp [hsu,hsv,hsx,hst])
      exact p''.mono (by simp [Finset.insert_subset_iff,htH,huH,W.core.x_mem_verts,
        W.core.S_subset_verts hs])
  · rintro ⟨u,hu,hvu⟩ t ht hvt
    have hus : u=s:=Finset.mem_singleton.mp (hS ▸ hu)
    subst u
    have hvx : v≠x:=fun e=>hvH (e.symm ▸ W.core.x_mem_verts)
    have hsx : s≠x:=fun e=>W.core.x_notMem_S (e ▸ hs)
    have hst : s≠t:=fun e=>Finset.disjoint_left.mp W.core.disj hs (e.symm ▸ ht)
    apply qq6 ih hHyp hq4 hfail W hv hvy hcut hS ⟨t,ht,hvt⟩ 1 (Or.inl rfl)
    intro i
    rcases qa8 i with rfl|rfl
    · exact two t ht
    · have p:=(Pi0.edge (hshape.2.2.1 t ht)).concat hvt.symm (by simp [hvx,hvt.ne])
      have p':=p.concat hvu (by simp [hvu.ne.symm,hsx,hst])
      exact p'.mono (by simp [Finset.insert_subset_iff,W.core.T_subset_verts ht,W.core.x_mem_verts,
        W.core.S_subset_verts hs])
include ih hHyp hq4 hfail W in
theorem qd7 :
    (∃ s,W.core.S={s}) ∧
    ∀ v∈W.C,v≠y→ z≠some v→ ¬ Ici0 G W.C v →
      (G.neighborFinset v∩W.core.verts).card≤ 1:=by
  classical
  obtain ⟨hk,hell⟩:=qc6 ih hHyp hq4 hfail W
  refine ⟨Finset.card_eq_one.mp ((W.core.ell_t3 hk).symm.trans hell),?_⟩
  intro v hv hvy hvz hc
  obtain ⟨hle,hsat⟩:=W.h_ext_deg v (qa1 W hv) hvy (fun h=>hc (qah1 W h))
  by_contra hn
  obtain ⟨t,ht,hvt⟩:=hsat (by omega)
  obtain ⟨hT,hST⟩:=qn2 ih hHyp hq4 hfail W hv hvy hvz hc
  have hk':=(qz8 W).symm.trans hk
  have htri : ∀ H : Cc0 G x y,2≤ H.kind.rank :=
    fun H=>(show 2≤ Ck0.t3.rank by decide).trans (W.hopt.1.rank_ge hk' H)
  have hx : ¬ G.Adj v x:=fun h =>
    qg7 htri W.core.x_ne_y h.symm ((W.core.shape3 hk).2.2.1 t ht) hvt hvy
      (fun e=>W.core.y_notMem_T (e ▸ ht))
  have hsub : G.neighborFinset v∩W.core.verts⊆G.neighborFinset v∩W.core.T:=by
    intro u hu
    obtain ⟨had,hu⟩:=mem_neighbors_in.mp hu
    rcases Cc0.mem_verts.mp hu with rfl|hu|hu
    · exact (hx had).elim
    · exact (hST ⟨u,hu,had⟩ t ht hvt).elim
    · exact mem_neighbors_in.mpr ⟨had,hu⟩
  exact hn ((Finset.card_le_card hsub).trans hT)
end DeanK5
end M12

import Conjectures.ArxivProblems.DeanFive.Part9

/-
Copyright 2026 AkiRA-COM-FP and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Original proof https://github.com/lefttosolve2/open-math-agents/blob/fe4bee13eff805303eeb4f012289d67b732cf65b/proofs/Arxiv.2605.02731.dean_conjecture.variants.five.lean
Original contribution https://github.com/lefttosolve2/open-math-agents/pull/4803
Adapted for the frozen Dean k=5 statement and Mathlib 4.36.
The proof was split into modules. The cycle-length definition is included locally.
-/

section M10
namespace DeanK5
open SimpleGraph
variable {V : Type}
section Components
variable [DecidableEq V] {G : SimpleGraph V} {Y : Finset V} {u v : V}
noncomputable def ci0 (G : SimpleGraph V) (Y : Finset V) (u : V) : Finset V:=by
  classical
  exact Y.filter (Rc0 G Y u)
omit [DecidableEq V] in
theorem mem_compIn : v∈ci0 G Y u↔Rc0 G Y u v:=by
  classical
  unfold ci0
  exact Finset.mem_filter.trans ⟨And.right,fun h=>⟨h.right_mem,h⟩⟩
omit [DecidableEq V] in
theorem qe7 : ci0 G Y u⊆Y :=
  fun _ h=>(mem_compIn.mp h).right_mem
theorem qo6 {a : V} (ha : u∈ci0 G Y v) (hb : G.Adj u a) :
    a∈ci0 G Y v∨a∉Y:=by
  by_cases h : a∈Y
  · exact Or.inl (mem_compIn.mpr ((mem_compIn.mp ha).trans
      (Rc0.adj (qe7 ha) h hb)))
  · exact Or.inr h
theorem qk3 : Lk0 G (ci0 G Y u):=by
  apply qa4 u
  intro a ha
  obtain ⟨p,hp⟩:=mem_compIn.mp ha
  have hu : u∈ci0 G Y u:=mem_compIn.mpr (Rc0.refl (hp u p.start_mem_support))
  exact ⟨p,qb9 (D:=(·∉Y)) (fun _ hb _ hc=>qo6 hb hc) p hu
    (fun b hb hc=>hc (hp b hb))⟩
omit [DecidableEq V] in
theorem qaa9 (h : ¬ Rc0 G Y u v) :
    Disjoint (ci0 G Y u) (ci0 G Y v) :=
  Finset.disjoint_left.mpr fun _ hu hv=>h ((mem_compIn.mp hu).trans (mem_compIn.mp hv).symm)
end Components
namespace Cr
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
theorem outside_mem {A : Finset V} {v : V} : v∈Aᶜ↔v∉A :=
  Finset.mem_compl
theorem qt5 {H : Cc0 G x y}
    (hxy : ¬ G.Adj x y) (hC : ci0 G H.vertsᶜ y={y}) :
    G.neighborFinset y⊆H.S∪H.T:=by
  intro v hv
  have hyv:=(G.mem_neighborFinset y v).mp hv
  have hvH : v∈H.verts:=by
    by_contra hn
    have hm:=mem_compIn.mpr (Rc0.adj (outside_mem.mpr H.y_notMem_verts)
      (outside_mem.mpr hn) hyv)
    rw [hC,Finset.mem_singleton] at hm
    exact hyv.ne hm.symm
  exact Finset.mem_union.mpr ((Cc0.mem_verts.mp hvH).resolve_left
    (fun hvx=>hxy (hvx ▸ hyv.symm)))
omit [DecidableEq V] in
theorem qab0 (H : Cc0 G x y) (hopt : Ioc0 G x y z H)
    (J : Cc0 G y x) (hk : J.kind=H.kind) {B : Finset V}
    (hy : G.neighborFinset y⊆B) (hx : B⊆G.neighborFinset x) :
    G.neighborFinset x=B∧G.neighborFinset y=B:=by
  have hdeg:=(hopt.2.2 J (congrArg Ck0.rank hk)).1
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree] at hdeg
  exact ⟨(Finset.eq_of_subset_of_card_le hx (hdeg.trans (Finset.card_le_card hy))).symm,
    Finset.eq_of_subset_of_card_le hy ((Finset.card_le_card hx).trans hdeg)⟩
theorem singleton_twin (hK : Kc0 G 2) (hxy : ¬ G.Adj x y)
    (H : Cc0 G x y) (hopt : Ioc0 G x y z H)
    (hC : ci0 G H.vertsᶜ y={y}) :
    (H.kind=.t2→ G.neighborFinset x=H.S∧G.neighborFinset y=H.S) ∧
    (H.kind=.t1∨H.kind=.t3→ G.neighborFinset x=H.T∧G.neighborFinset y=H.T):=by
  have hsub:=qt5 hxy hC
  have h2 : 2≤ (G.neighborFinset y).card:=by
    rw [card_neighborFinset_eq_degree]
    exact qe8 hK y
  have hn : x∉G.neighborFinset y:=fun h=>hxy ((G.mem_neighborFinset y x).mp h).symm
  have hy : ∀ v∈G.neighborFinset y,G.Adj y v:=fun v=>(G.mem_neighborFinset y v).mp
  have hrank : ∀ J : Cc0 G y x,H.kind.rank≤ J.kind.rank:=hopt.2.1
  have htwin : ∀ (J : Cc0 G y x),J.kind=H.kind→ ∀ B : Finset V,
      G.neighborFinset y⊆B→ (∀ v∈B,G.Adj x v) →
      G.neighborFinset x=B∧G.neighborFinset y=B :=
    fun J hk B hb hx=>qab0 H hopt J hk hb fun v hv =>
      (G.mem_neighborFinset x v).mpr (hx v hv)
  constructor
  · intro hk
    obtain ⟨hs,ht,hxS,hIS,hKT,hST⟩:=H.shape2 hk
    have hyS : G.neighborFinset y⊆H.S:=by
      intro v hv
      rcases Finset.mem_union.mp (hsub hv) with hs'|ht'
      · exact hs'
      obtain ⟨w,hw,hwv⟩:=Finset.exists_mem_ne (by omega : 1 < (G.neighborFinset y).card) v
      have hvw : G.Adj v w:=(Finset.mem_union.mp (hsub hw)).elim
        (fun hwS=>(hST w hwS v ht').symm) (fun hwT=>hKT v ht' w hwT hwv.symm)
      exact (qg7 (fun J=>by simpa [hk,Ck0.rank] using hrank J)
        H.x_ne_y.symm (hy v hv) (hy w hw) hvw
        (qa0 hv hn) (qa0 hw hn)).elim
    have hS:=Finset.eq_of_subset_of_card_le hyS (by omega)
    let J:=Cc0.mk2 H.x_ne_y.symm H.S H.T hs ht
      (fun s h=>hy s (hS ▸ h)) hIS hKT hST H.y_notMem_T H.x_notMem_S H.x_notMem_T
    exact htwin J hk.symm H.S hyS hxS
  · rintro (hk|hk)
    · obtain ⟨hs,-,hxT,hKT⟩:=H.shape1 hk
      rw [hs,Finset.empty_union] at hsub
      let J:=Cc0.mk1 H.x_ne_y.symm (G.neighborFinset y) h2 hy (hKT.mono hsub) hn
      exact htwin J hk.symm H.T hsub hxT
    · obtain ⟨hc,-,hxT,hIS,hIT,hST⟩:=H.shape3 hk
      have hmin : ∀ J : Cc0 G y x,2≤ J.kind.rank:=fun J =>
        le_trans (by simp [hk,Ck0.rank]) (hrank J)
      have hside : G.neighborFinset y⊆H.S∨G.neighborFinset y⊆H.T:=by
        by_cases hs : G.neighborFinset y⊆H.S
        · exact Or.inl hs
        · right
          obtain ⟨t,hty,htS⟩:=Finset.not_subset.mp hs
          have htT:=(Finset.mem_union.mp (hsub hty)).resolve_left htS
          intro v hv
          refine (Finset.mem_union.mp (hsub hv)).resolve_left fun hvS=>?_
          exact qg7 hmin H.x_ne_y.symm (hy v hv) (hy t hty) (hST v hvS t htT)
            (qa0 hv hn) (qa0 hty hn)
      have hind:=hside.elim hIS.mono hIT.mono
      let J:=Cc0.mk3 H.x_ne_y.symm ∅ (G.neighborFinset y) (by rw [Finset.card_empty];omega) h2 hy
        (by simp [IndepIn]) hind (by simp) (by simp) (by simp) hn
      have hdeg:=(hopt.2.2 J (congrArg Ck0.rank hk.symm)).1
      have hcard : H.T.card≤ (G.neighborFinset y).card:=by
        rw [card_neighborFinset_eq_degree]
        exact (Finset.card_le_card (show H.T⊆G.neighborFinset x from fun t ht =>
          (G.mem_neighborFinset x t).mpr (hxT t ht))).trans (by simpa using hdeg)
      exact htwin J hk.symm H.T (hside.resolve_left fun hs=>by
        have:=Finset.card_le_card hs
        omega) hxT
end Cr
section Reduction
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
theorem qb2 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G (Finset.univ\H.verts) y={y}) :
    (H.kind=.t2→ G.neighborFinset x=H.S∧G.neighborFinset y=H.S) ∧
    (H.kind=.t1∨H.kind=.t3→ G.neighborFinset x=H.T∧G.neighborFinset y=H.T) :=
  Cr.singleton_twin (qb7 ih hHyp hq4 hfail)
    (qb3 ih hHyp hq4 hfail) H hopt hC
end Reduction
namespace Cr
open Cb
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem qaf8 {A B : Finset V} {s t u : V} {m n : ℕ}
    (hP : Pi0 G A s t m) (hQ : Pi0 G B t u n)
    (hAB : ∀ v∈A,v∈B→ v=t) : ∃ p : G.Walk s u,p.IsPath∧p.length=m+n:=by
  obtain ⟨p,hp,hpl,hps⟩:=hP
  obtain ⟨r,hr,hrl,hrs⟩:=hQ
  have hh:=qa3 hp hr (fun v hv hw=>hAB v (hps v hv) (hrs v hw))
  exact ⟨p.append r,hh.1,by rw [hh.2.1,hpl,hrl]⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem qah0 {A : Finset V} {p n a b e d : ℕ}
    (hp : 1≤ p) (hn : 1≤ n) (hab : 2≤ a+b)
    (he : e=1∨e=2) (hd : d=1∨d=2)
    (hQ : ∀ j : Fin n,∃ t,∃ B : Finset V,Pi0 G B t y (b+j.val*d) ∧
      (∀ i : Fin p,Pi0 G A x t (a+i.val*e))∧∀ v∈A,v∈B→ v=t) :
    Adm0 G x y (p+n - 1):=by
  obtain ⟨c,f,hc,hf,hsum⟩:=qi9 hp hn he hd a b
  refine ⟨c,f,hab.trans hc,hf,fun k=>?_⟩
  obtain ⟨i,j,hij⟩:=hsum k
  obtain ⟨t,B,hB,hA,hAB⟩:=hQ j
  rw [← hij]
  exact qaf8 (hA i) hB hAB
omit [DecidableRel G.Adj] in
theorem qx2 {H : Cc0 G x y} {d : V}
    {D : Finset V} (hD : D=ci0 G H.vertsᶜ d) :
    ∀ v∈D,∀ w,G.Adj v w→ w∈D∨w∈H.verts:=by
  subst D
  intro v hv w hadj
  exact (qo6 hv hadj).imp_right (fun h=>by simpa using h)
theorem qad5 (hK : Kc0 G 2) {A D : Finset V} {v : V}
    (hv : v∉D) (hvA : v∉A) (hD : D.Nonempty)
    (hbound : ∀ c∈D,∀ w,G.Adj c w→ w∈D∨w∈A) :
    ∃ t∈A,∃ c∈D,G.Adj c t:=by
  have hcut:=qq9 hK hD (Finset.singleton_nonempty v)
    (Finset.disjoint_singleton_right.mpr hv) (by
      intro c hc w hw h
      have hwv:=Finset.mem_singleton.mp hw
      subst w
      exact (hbound c hc v h).elim hv hvA)
  obtain ⟨t,ht⟩:=Finset.card_pos.mp (by omega : 0 <
    ((D.biUnion fun c=>G.neighborFinset c)\D).card)
  obtain ⟨ht₁,ht₂⟩:=Finset.mem_sdiff.mp ht
  obtain ⟨c,hc,hct⟩:=Finset.mem_biUnion.mp ht₁
  have h:=(G.mem_neighborFinset c t).mp hct
  exact ⟨t,(hbound c hc t h).resolve_left ht₂,c,hc,h⟩
theorem qj5 {A : Finset V} (hxy : x≠y) (hx : x∉A) (hy : y∉A) :
    A.card+2≤ Fintype.card V:=by
  have h:=Finset.card_le_univ (insert x (insert y A))
  rw [Finset.card_insert_of_notMem (qa2' hxy hx),Finset.card_insert_of_notMem hy] at h
  omega
theorem qp0 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hK : Kc0 G 2)
    {D B : Finset V} {t c : V} {loss : ℕ}
    (hD : Lk0 G D) (hxD : x∉D) (hyD : y∉D)
    (hxB : x∉B) (hyB : y∉B) (hDB : Disjoint D B)
    (ht : t∈B) (hc : c∈D) (hct : G.Adj c t)
    (hcl : ∀ v∈D,∀ w,G.Adj v w→ w∈D∨w∈B)
    (hord : ∃ v∈D,z≠some v) (hloss : loss < q)
    (hcount : ∀ v∈D,(G.neighborFinset v∩B.erase t).card≤ loss+1) :
    ∃ a d : ℕ,2≤ a∧(d=1∨d=2)∧∀ i : Fin (q - loss),∃ k∈B.erase t,
      Pi0 G (insert k (insert t D)) k t (a+i.val*d):=by
  classical
  let A:=insert t D
  let K:=B.erase t
  have htD:=Finset.disjoint_right.mp hDB ht
  have htA : t∈A:=Finset.mem_insert_self _ _
  have hKA : ∀ k∈K,k∉A:=by
    intro k hk
    obtain ⟨hnt,hkB⟩:=Finset.mem_erase.mp hk
    exact qa2' hnt (Finset.disjoint_right.mp hDB hkB)
  have hnd : D.Nonempty:=⟨c,hc⟩
  have hA : Lk0 G A:=qe6 hD hc hct.symm
  have hcard : 2≤ A.card:=by
    change 2≤ (insert t D).card
    rw [Finset.card_insert_of_notMem htD]
    exact Nat.succ_le_succ (Finset.card_pos.mpr hnd)
  have hxA : x∉A:=qa2' (fun h=>hxB (h ▸ ht)) hxD
  have hyA : y∉A:=qa2' (fun h=>hyB (h ▸ ht)) hyD
  have hsize:=qj5 hHyp.2.1.1 hxA hyA
  have hcut : ∀ w∈A,∀ v∈A.erase w,∃ u∈A.erase w,
      (u=t∨∃ k∈K,G.Adj u k)∧Rc0 G (A.erase w) u v:=by
    intro w hw v hv
    obtain ⟨R,hRA,hvR,hRcl,hR⟩:=qg2 (G:=G) (A.erase w) hv
    by_cases htR : t∈R
    · exact ⟨t,hRA htR,Or.inl rfl,(hR t htR).symm⟩
    obtain ⟨u,hu,k,hkR,hkw,huk⟩:=qr3 hK hvR (fun hx=>hxA (Finset.mem_of_mem_erase
      (hRA hx))) (Finset.ne_of_mem_erase hv) (fun h=>hxA (h ▸ hw))
    have huD : u∈D :=
      (Finset.mem_insert.mp (Finset.mem_of_mem_erase (hRA hu))).resolve_left (fun h=>htR (h ▸ hu))
    have hkA : k∉A:=fun hk=>hkR (hRcl u hu k (Finset.mem_erase.mpr ⟨hkw,hk⟩) huk)
    have hkB:=(hcl u huD k huk).resolve_left (fun hk=>hkA (Finset.mem_insert_of_mem hk))
    exact ⟨u,hRA hu,Or.inr ⟨k,Finset.mem_erase.mpr
      ⟨fun h=>hkA (h ▸ htA),hkB⟩,huk⟩,(hR u hu).symm⟩
  let Z : Finset (A : Set V):=Finset.univ.filter fun v=>∃ k∈K,G.Adj v.1 k
  have hZ (v : (A : Set V)) : v∈Z↔∃ k∈K,G.Adj v.1 k:=by
    simp [Z]
  let J:=av0 (G.induce (A : Set V)) Z
  let r : (A : Set V):=⟨t,htA⟩
  have hroot : Rt0 J none (some r) :=
    rooted_adjoin Z htA hcard hA (fun w hw v hv=>by
      obtain ⟨u,hu,h,hp⟩:=hcut w hw v hv
      exact ⟨u,hu,h.imp_right fun huK=>⟨Finset.mem_of_mem_erase hu,(hZ _).mpr huK⟩,hp⟩)
  let g : V→ Option (A : Set V):=fun v=>if h : v∈A then some ⟨v,h⟩ else none
  have hg (v : V) (hv : v∈A) : g v=some ⟨v,hv⟩:=dite_eq_left hv
  have hg' (v : V) (hv : v∉A) : g v=none:=dite_eq_right hv
  have hmeas : Fintype.card (Option (A : Set V))+J.edgeFinset.card <
      Fintype.card V+G.edgeFinset.card:=by
    have hedges : J.edgeFinset.card≤ G.edgeFinset.card:=by
      apply card_edge_le_of_proj g
      intro a b hab
      cases a <;> cases b
      · exact (adjoin_not_adj_none hab).elim
      · rename_i b
        obtain ⟨k,hk,hbk⟩:=(hZ b).mp hab
        exact ⟨k,b.1,hbk.symm,hg' k (hKA k hk),hg b.1 b.2⟩
      · rename_i a
        obtain ⟨k,hk,hak⟩:=(hZ a).mp hab
        exact ⟨a.1,k,hak,hg a.1 a.2,hg' k (hKA k hk)⟩
      · rename_i a b
        exact ⟨a.1,b.1,hab,hg a.1 a.2,hg b.1 b.2⟩
    have hAcard : Fintype.card (A : Set V)=A.card:=by simp
    rw [Fintype.card_option,hAcard]
    omega
  obtain ⟨z',hz'⟩:=exists_pull (W:=↥(A : Set V)) Subtype.val_injective z
  have hwit : ∃ o : Option (A : Set V),o≠none∧o≠some r∧z'.map some≠some o:=by
    obtain ⟨v,hv,hz⟩:=hord
    exact ⟨some ⟨v,Finset.mem_insert_of_mem hv⟩,by simp,
      fun h=>htD ((show v=t from congrArg Subtype.val (Option.some.inj h)) ▸ hv),
      fun h=>hz ((hz' _).mp (map_some_iff.mp h))⟩
  have hdeg : ∀ o : Option (A : Set V),o≠none→ o≠some r→ z'.map some≠some o →
      q - loss+1≤ J.degree o:=by
    intro o ho hr hz
    cases o with
    | none=>exact (ho rfl).elim
    | some v =>
      have hvt : v.1≠t:=fun h=>hr (congrArg some (Subtype.ext h))
      have hvD:=(Finset.mem_insert.mp v.2).resolve_left hvt
      have hdv:=hHyp.2.2.2 v.1 (qa0 hvD hxD) (qa0 hvD hyD)
        (fun h=>hz (map_some_iff.mpr ((hz' v).mpr h)))
      let U:=G.neighborFinset v.1
      have hsum:=Finset.card_sdiff_add_card_inter U K
      have hUd : U.card=G.degree v.1:=card_neighborFinset_eq_degree _ _
      have hcnt : (U∩K).card≤ loss+1:=hcount _ hvD
      have hin (w : V) (hw : w∈U\K) : w∈A :=
        (hcl _ hvD w ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hw).1)).elim
          (fun h=>Finset.mem_insert_of_mem h)
          (fun h=>Finset.mem_insert.mpr (Or.inl (by
            by_contra h'
            exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_erase.mpr ⟨h',h⟩))))
      have hkeep : ∀ M : Finset V,M⊆U →
          (∀ a∈M,∀ b∈M,a∈K→ b∈K→ a=b) →
          M.card≤ J.degree (some v):=by
        intro M hMU hone
        rw [← card_neighborFinset_eq_degree]
        apply Finset.card_le_card_of_injOn g
        · intro w hw
          change w∈M at hw
          change g w∈J.neighborFinset (some v)
          rw [mem_neighborFinset]
          have hvw:=(G.mem_neighborFinset _ _).mp (hMU hw)
          by_cases hwK : w∈K
          · rw [hg' w (hKA w hwK)]
            exact (hZ v).mpr ⟨w,hwK,hvw⟩
          · rw [hg w (hin w (Finset.mem_sdiff.mpr ⟨hMU hw,hwK⟩))]
            exact hvw
        · intro a ha b hb he
          change a∈M at ha
          change b∈M at hb
          by_cases haK : a∈K <;> by_cases hbK : b∈K
          · exact hone a ha b hb haK hbK
          · rw [hg' a (hKA a haK),hg b (hin b (Finset.mem_sdiff.mpr ⟨hMU hb,hbK⟩))] at he
            simp at he
          · rw [hg a (hin a (Finset.mem_sdiff.mpr ⟨hMU ha,haK⟩)),hg' b (hKA b hbK)] at he
            simp at he
          · rw [hg a (hin a (Finset.mem_sdiff.mpr ⟨hMU ha,haK⟩)),
              hg b (hin b (Finset.mem_sdiff.mpr ⟨hMU hb,hbK⟩))] at he
            simpa using he
      by_cases he : (U∩K).Nonempty
      · obtain ⟨w,hw⟩:=he
        have hwN : w∉U\K:=fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hw).2
        have hk:=hkeep (insert w (U\K))
          (Finset.insert_subset_iff.mpr ⟨(Finset.mem_inter.mp hw).1,Finset.sdiff_subset⟩)
          (fun a ha b hb hak hbk=>by
            have ea:=(Finset.mem_insert.mp ha).resolve_right
              (fun h=>(Finset.mem_sdiff.mp h).2 hak)
            have eb:=(Finset.mem_insert.mp hb).resolve_right
              (fun h=>(Finset.mem_sdiff.mp h).2 hbk)
            exact ea.trans eb.symm)
        rw [Finset.card_insert_of_notMem hwN] at hk
        omega
      · have hk:=hkeep (U\K) Finset.sdiff_subset fun a ha _ _ hak _ =>
          ((Finset.mem_sdiff.mp ha).2 hak).elim
        have he' : U∩K=∅:=Finset.not_nonempty_iff_eq_empty.mp he
        rw [he',Finset.card_empty] at hsum
        omega
  obtain ⟨a,d,ha,hd,hP⟩ :=
    ih _ J none (some r) (z'.map some) (q - loss) (by omega) hmeas
      ⟨by omega,hroot,hwit,hdeg⟩
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hpl⟩:=hP i
  obtain ⟨v,hv,m,hm,hml,-⟩:=qf4 hp
  obtain ⟨k,hk,hvk⟩:=(hZ v).mp hv
  obtain ⟨m',hm',hml',-,hms⟩:=qd3 (G:=G) (A : Set V) hm
  have hIn : Pi0 G A v.1 t m'.length:=⟨m',hm',rfl,fun w hw=>hms w hw⟩
  exact ⟨k,hk,(hIn.cons hvk.symm (hKA k hk)).len (by rw [hml',← hml,hpl])⟩
end Cr
namespace Cr
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
omit [Fintype V] [DecidableRel G.Adj] in
theorem qaa7 (H : Cc0 G x y) (hk : H.kind=.t1∨H.kind=.t3)
    {t : V} (ht : t∈H.T) (m : ℕ) (hm : m≤ H.ell) (hmT : m+2≤ H.T.card) :
    ∃ e : ℕ,(e=1∨e=2)∧∀ k∈H.T.erase t,∀ i : Fin (m+1),
      Pi0 G (H.verts.erase t) x k (1+i.val*e):=by
  have hxt : x≠t:=fun h=>H.x_notMem_T (h ▸ ht)
  have hcard:=Finset.card_erase_of_mem ht
  rcases hk with hk|hk
  · obtain ⟨-,-,hxT,hKT⟩:=H.shape1 hk
    refine ⟨1,Or.inl rfl,fun k hk' i=>?_⟩
    have hkT:=Finset.mem_of_mem_erase hk'
    refine (qg9 _ _ ((hKT.mono (Finset.erase_subset t H.T)).insert
      (fun v hv=>hxT v (Finset.mem_of_mem_erase hv))) x (Finset.mem_insert_self _ _)
      k (Finset.mem_insert_of_mem hk') (fun h=>H.x_notMem_T (h ▸ hkT)) (by omega) ?_).mono ?_
    · rw [Finset.card_insert_of_notMem (fun h=>H.x_notMem_T (Finset.mem_of_mem_erase h))]
      have:=i.isLt
      omega
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact Finset.mem_erase.mpr ⟨hxt,H.x_mem_verts⟩
      · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hv,
          H.T_subset_verts (Finset.mem_of_mem_erase hv)⟩
  · obtain ⟨-,-,hxT,-,-,hST⟩:=H.shape3 hk
    have hS : (insert x H.S).card=H.ell+1:=by
      rw [Finset.card_insert_of_notMem H.x_notMem_S,H.ell_t3 hk]
    have hadj : ∀ k∈H.T.erase t,∀ v∈insert x H.S,G.Adj v k:=by
      intro k hk' v hv
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact hxT k (Finset.mem_of_mem_erase hk')
      · exact hST v hv k (Finset.mem_of_mem_erase hk')
    refine ⟨2,Or.inr rfl,fun k hk' i=>?_⟩
    have hi:=i.isLt
    refine ((qk4 i.val _ _ hadj k hk' x (Finset.mem_insert_self _ _)
      (by omega) (by omega)).mono ?_).len (by ring)
    intro v hv
    rcases Finset.mem_union.mp hv with hv|hv
    · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hv,
        H.T_subset_verts (Finset.mem_of_mem_erase hv)⟩
    rcases Finset.mem_insert.mp hv with rfl|hv
    · exact Finset.mem_erase.mpr ⟨hxt,H.x_mem_verts⟩
    · exact Finset.mem_erase.mpr ⟨qa0 hv (Finset.disjoint_right.mp H.disj ht),
        H.S_subset_verts hv⟩
theorem other_hits (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hk : H.kind=.t1∨H.kind=.t3)
    {D : Finset V} {b : V} (hD : D=ci0 G H.vertsᶜ b) (hyD : y∉D)
    (hord : ∃ v∈D,z≠some v)
    (hx : ∀ v∈D,¬ G.Adj v x) (hy : ∀ t∈H.T,G.Adj y t)
    (hext : ∀ v∈D,(G.neighborFinset v∩H.verts).card≤ H.ell+1) :
    ∃ v∈D,∃ s∈H.S,G.Adj v s:=by
  classical
  by_contra! hno
  have hK:=qb7 ih hHyp hq4 hfail
  have hbound : ∀ v∈D,∀ w,G.Adj v w→ w∈D∨w∈H.T:=by
    intro v hv w hadj
    refine (qx2 hD v hv w hadj).imp_right fun hw=>?_
    rcases Cc0.mem_verts.mp hw with rfl|hs|ht
    · exact (hx v hv hadj).elim
    · exact (hno v hv w hs hadj).elim
    · exact ht
  have hne : D.Nonempty:=hord.imp fun _ h=>h.1
  obtain ⟨t,ht,c,hc,hct⟩:=qad5 hK hyD H.y_notMem_T hne hbound
  have hsub : D⊆H.vertsᶜ:=hD ▸ qe7
  have hxD : x∉D:=fun h=>outside_mem.mp (hsub h) H.x_mem_verts
  have hdis : Disjoint D H.T:=Finset.disjoint_left.mpr fun v hv hw =>
    outside_mem.mp (hsub hv) (H.T_subset_verts hw)
  have hell:=qj7 H hfail (Rc0.refl (outside_mem.mpr H.y_notMem_verts)) ht (hy t ht)
  have hcard : H.ell+1≤ H.T.card:=by
    rcases hk with h|h
    · rw [H.ell_t1 h]
      have:=H.two_le_T
      omega
    · rw [H.ell_t3 h]
      exact (H.shape3 h).1
  let m:=min H.ell (H.T.card - 2)
  have hm : m≤ H.ell:=min_le_left _ _
  have hmT : m+2≤ H.T.card:=by
    have h:=min_le_right H.ell (H.T.card - 2)
    have:=H.two_le_T
    omega
  have hcount : ∀ v∈D,(G.neighborFinset v∩H.T.erase t).card≤ m+1:=by
    intro v hv
    have h₁:=(Finset.card_le_card (Finset.inter_subset_right :
      G.neighborFinset v∩H.T.erase t⊆H.T.erase t))
    rw [Finset.card_erase_of_mem ht] at h₁
    have h₂:=(Finset.card_le_card (Finset.inter_subset_inter
      (show G.neighborFinset v⊆G.neighborFinset v from subset_rfl)
      ((Finset.erase_subset t H.T).trans H.T_subset_verts))).trans (hext v hv)
    by_cases hh : H.ell≤ H.T.card - 2
    · simpa [m,min_eq_left hh] using h₂
    · have hle : H.T.card - 2≤ H.ell:=by omega
      have hT:=H.two_le_T
      rw [show m=H.T.card - 2 by simp [m,min_eq_right hle]]
      omega
  obtain ⟨a,d,ha,hd,hP⟩:=qp0 ih hHyp hq4 hK (hD ▸ qk3)
    hxD hyD H.x_notMem_T H.y_notMem_T hdis ht hc hct hbound hord (show m < q by omega) hcount
  obtain ⟨e,he,hA⟩:=qaa7 H hk ht m hm hmT
  have hjoin : Adm0 G x y ((m+1)+(q - m) - 1):=by
    apply qah0 (A:=H.verts.erase t) (a:=1) (b:=a+1) (e:=e) (d:=d)
      (by omega) (by omega) (by omega) he hd
    intro j
    obtain ⟨k,hkt,hp⟩:=hP j
    have hyB : y∉insert k (insert t D):=qa2'
      (qa0 (Finset.mem_of_mem_erase hkt) H.y_notMem_T).symm
      (qa2' (qa0 ht H.y_notMem_T).symm hyD)
    refine ⟨k,_,(hp.concat (hy t ht).symm hyB).len (by ring),hA k hkt,?_⟩
    intro v hv hw
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl|rfl|rfl|hw
    · exact (H.y_notMem_verts (Finset.mem_of_mem_erase hv)).elim
    · rfl
    · exact (Finset.notMem_erase _ _ hv).elim
    · exact (outside_mem.mp (hsub hw) (Finset.mem_of_mem_erase hv)).elim
  exact hfail (qc0 (by omega) hjoin)
end Cr
section Attachments
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
theorem qo2 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G (Finset.univ\H.verts) y={y})
    (hk : H.kind=.t1∨H.kind=.t3)
    {D : Finset V} {b : V} (hD : D=ci0 G (Finset.univ\H.verts) b)
    (hyD : y∉D) (hord : ∃ v∈D,z≠some v) :
    ∃ v∈D,∃ s∈H.S,G.Adj v s:=by
  obtain ⟨hx,hy⟩:=(qb2 ih hHyp hq4 hfail hopt hC).2 hk
  have hsub : D⊆H.vertsᶜ:=hD ▸ qe7
  apply Cr.other_hits ih hHyp hq4 hfail hk hD hyD hord
  · intro v hv hvx
    have : v∈G.neighborFinset x:=(G.mem_neighborFinset _ _).mpr hvx.symm
    rw [hx] at this
    exact Cr.outside_mem.mp (hsub hv) (H.T_subset_verts this)
  · intro t ht
    exact (G.mem_neighborFinset _ _).mp (hy.symm ▸ ht)
  · intro v hv
    exact (ql7 hopt.1 (Cr.outside_mem.mp (hsub hv))
      (qa0 hv hyD)).1
end Attachments
namespace Cr
open Cb
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
theorem qp6 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hK : Kc0 G 2)
    {s t : V} (hst : s≠t)
    (hx : G.neighborFinset x={s,t}) (hy : G.neighborFinset y={s,t})
    (hwit : ∃ v,v≠x∧v≠y∧v≠s∧v≠t∧z≠some v) :
    Adm0 G x y q:=by
  let R : Finset V:={x,y}
  let A:=Rᶜ
  have hxs : G.Adj x s:=(G.mem_neighborFinset _ _).mp (hx.symm ▸ Finset.mem_insert_self _ _)
  have hxt : G.Adj x t:=(G.mem_neighborFinset _ _).mp (hx.symm ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self _))
  have hys : G.Adj y s:=(G.mem_neighborFinset _ _).mp (hy.symm ▸ Finset.mem_insert_self _ _)
  have hyt : G.Adj y t:=(G.mem_neighborFinset _ _).mp (hy.symm ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self _))
  have hxA : x∉A:=by simp [A,R]
  have hyA : y∉A:=by simp [A,R]
  have hs : s∈A:=by simp [A,R,hxs.ne.symm,hys.ne.symm]
  have ht : t∈A:=by simp [A,R,hxt.ne.symm,hyt.ne.symm]
  obtain ⟨v,hvx,hvy,hvs,hvt,hvz⟩:=hwit
  have hv : v∈A:=by simp [A,R,hvx,hvy]
  have hcard : 2 < A.card:=by
    have hsub : ({v,s,t} : Finset V)⊆A:=Finset.insert_subset_iff.mpr
      ⟨hv,Finset.insert_subset_iff.mpr ⟨hs,Finset.singleton_subset_iff.mpr ht⟩⟩
    have h:=Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (qf5 hvs hvt),Finset.card_pair hst] at h
    omega
  have hcl : ∀ c∈R,∀ w,G.Adj c w→ w∈R∨w=s∨w=t:=by
    intro c hc w hadj
    right
    have he : G.neighborFinset c={s,t}:=by
      rcases (show c=x∨c=y by simpa [R] using hc) with rfl|rfl
      exacts [hx,hy]
    have h:=(G.mem_neighborFinset c w).mpr hadj
    simpa [he] using h
  have hroot:=qq1 hK hst (outside_mem.mp hs) (outside_mem.mp ht) hcl hcard
  have hsize:=qj5 hHyp.2.1.1 hxA hyA
  obtain ⟨a,d,ha,hd,hP⟩:=induce_call (ih.toAt hq4) A hs ht z hHyp.1 hroot (by omega)
    (fun u hu hus hut huz=>⟨hHyp.2.2.2 u (qa0 hu hxA)
      (qa0 hu hyA) huz,fun w huw=>by
        apply outside_mem.mpr
        intro hw
        rcases (hcl w hw u huw.symm).resolve_left (outside_mem.mp hu) with h|h
        exacts [hus h,hut h]⟩) ⟨v,hv,hvs,hvt,hvz⟩
  refine ⟨a+2,d,by omega,hd,fun i=>?_⟩
  have hp : Pi0 G A s t (a+i.val*d):=hP i
  have h:=((hp.cons hxs hxA).concat hyt.symm (qa2' hHyp.2.1.1.symm hyA)).len
    (show (a+i.val*d)+1+1=(a+2)+i.val*d by ring)
  obtain ⟨p,hp,hl,-⟩:=h
  exact ⟨p,hp,hl⟩
omit [DecidableRel G.Adj] in
theorem qk7 {H : Cc0 G x y}
    (hC : ci0 G H.vertsᶜ y={y}) {v : V} (hvy : v≠y) :
    y∉ci0 G H.vertsᶜ v:=by
  intro h
  have h':=mem_compIn.mpr (mem_compIn.mp h).symm
  rw [hC,Finset.mem_singleton] at h'
  exact hvy h'
theorem qc9 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q) :
    ∀ v,z=some v→ ¬ G.Adj y v:=by
  intro v hz h
  by_cases hvx : v=x
  · exact qb3 ih hHyp hq4 hfail (hvx ▸ h.symm)
  · exact qd5 ih hHyp hq4 hfail v hz hvx h.ne.symm h
theorem qp9 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G H.vertsᶜ y={y}) (hk : H.kind=.t1) : False:=by
  classical
  obtain ⟨hS,hT,hxT,hKT⟩:=H.shape1 hk
  obtain ⟨-,hy⟩:=(qb2 ih hHyp hq4 hfail hopt hC).2 (Or.inl hk)
  have hyT : ∀ t∈H.T,G.Adj y t:=fun t ht=>(G.mem_neighborFinset _ _).mp (hy.symm ▸ ht)
  have hzT : ∀ t∈H.T,z≠some t:=fun t ht hz =>
    qc9 ih hHyp hq4 hfail t hz (hyT t ht)
  have hall : ∀ v,v∉H.verts→ v≠y→ z=some v:=by
    intro v hv hvy
    by_contra hz
    obtain ⟨-,-,s,hs,-⟩:=qo2 ih hHyp hq4 hfail hopt hC (Or.inl hk)
      (b:=v) rfl (qk7 hC hvy)
      ⟨v,mem_compIn.mpr (Rc0.refl (outside_mem.mpr hv)),hz⟩
    simp [hS] at hs
  have hK:=qb7 ih hHyp hq4 hfail
  have hsmall:=qt1 hK H hk hfail
  rw [H.ell_t1 hk] at hsmall
  obtain ⟨s,hs,t,ht,hst⟩:=Finset.one_lt_card.mp (by omega : 1 < H.T.card)
  have hdeg : ∀ t∈H.T,q+1≤ G.degree t:=fun t ht =>
    hHyp.2.2.2 t (qa0 ht H.x_notMem_T) (qa0 ht H.y_notMem_T) (hzT t ht)
  have hord:=(hdeg t ht).trans_lt (degree_lt_card_verts (G:=G) t)
  have hbase : (insert y H.verts).card=H.T.card+2:=by
    rw [Finset.card_insert_of_notMem H.y_notMem_verts,Cc0.verts,hS,Finset.empty_union,
      Finset.card_insert_of_notMem H.x_notMem_T]
  obtain ⟨r,-,hr⟩:=Finset.exists_mem_notMem_of_card_lt_card
    (s:=insert y H.verts) (t:=Finset.univ) (by rw [Finset.card_univ,hbase];omega)
  obtain ⟨hry,hrH⟩:=not_or.mp (fun h=>hr (Finset.mem_insert.mpr h))
  have hz:=hall r hrH hry
  have hcov : (Finset.univ : Finset V)=insert r (insert y H.verts):=by
    refine Finset.eq_univ_of_forall (fun v=>?_) |>.symm
    by_cases h : v∈insert y H.verts
    · exact Finset.mem_insert_of_mem h
    · have hv:=not_or.mp (fun h'=>h (Finset.mem_insert.mpr h'))
      exact Finset.mem_insert.mpr (Or.inl (Option.some.inj ((hall v hv.2 hv.1).symm.trans hz)))
  have hvcard : Fintype.card V=H.T.card+3:=by
    rw [← Finset.card_univ,hcov,Finset.card_insert_of_notMem hr,hbase]
  have hTc : H.T.card=q - 1:=by omega
  have hrT : r∉H.T:=fun h=>hrH (H.T_subset_verts h)
  have hradj : ∀ t∈H.T,G.Adj r t:=by
    intro t ht
    have hsub : G.neighborFinset t⊆Finset.univ.erase t:=by
      intro w hw
      exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hw).ne.symm,Finset.mem_univ _⟩
    have hle : (Finset.univ.erase t).card≤ (G.neighborFinset t).card:=by
      rw [Finset.card_erase_of_mem (Finset.mem_univ t),Finset.card_univ,card_neighborFinset_eq_degree]
      have:=hdeg t ht
      omega
    have:=Finset.eq_of_subset_of_card_le hsub hle
    exact ((G.mem_neighborFinset t r).mp (this.symm ▸ Finset.mem_erase.mpr
      ⟨qa0 ht hrT |>.symm,Finset.mem_univ r⟩)).symm
  apply hfail
  refine ⟨2,1,le_rfl,Or.inl rfl,fun i=>?_⟩
  have hi:=i.isLt
  by_cases h : i.val+1≤ H.T.card
  · have hp:=qg9 (i.val+1) _ (hKT.insert hxT) x (Finset.mem_insert_self _ _)
      t (Finset.mem_insert_of_mem ht) (fun h'=>H.x_notMem_T (h' ▸ ht))
      (by omega) (by rw [Finset.card_insert_of_notMem H.x_notMem_T];omega)
    obtain ⟨p,hp,hl,-⟩:=(hp.concat (hyT t ht).symm
      (qa2' H.x_ne_y.symm H.y_notMem_T)).len (show i.val+1+1=2+i.val*1 by omega)
    exact ⟨p,hp,hl⟩
  · have hp:=qg9 H.T.card _ (hKT.insert hradj)
      s (Finset.mem_insert_of_mem hs) t (Finset.mem_insert_of_mem ht) hst (by omega)
      (by rw [Finset.card_insert_of_notMem hrT])
    have hxr : x≠r:=fun he=>hrH (he ▸ H.x_mem_verts)
    obtain ⟨p,hp,hl,-⟩:=((hp.cons (hxT s hs) (qa2' hxr H.x_notMem_T)).concat
      (hyT t ht).symm (qa2' H.x_ne_y.symm (qa2' (Ne.symm hry) H.y_notMem_T))).len
        (show H.T.card+1+1=2+i.val*1 by omega)
    exact ⟨p,hp,hl⟩
theorem qp8 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G H.vertsᶜ y={y}) (hk : H.kind=.t2) : False:=by
  obtain ⟨hS,hT,-,-,-,-⟩:=H.shape2 hk
  obtain ⟨s,t,hst,hstS⟩:=Finset.card_eq_two.mp hS
  obtain ⟨hx,hy⟩:=(qb2 ih hHyp hq4 hfail hopt hC).1 hk
  rw [hstS] at hx hy
  obtain ⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (by omega : 1 < H.T.card)
  have hw : ∃ v∈H.T,z≠some v:=by
    by_cases h : z=some a
    · exact ⟨b,hb,fun h'=>hab (Option.some.inj (h.symm.trans h'))⟩
    · exact ⟨a,ha,h⟩
  obtain ⟨v,hv,hvz⟩:=hw
  have hn : v∉H.S:=Finset.disjoint_right.mp H.disj hv
  have hs : s∈H.S:=hstS.symm ▸ Finset.mem_insert_self _ _
  have ht : t∈H.S:=hstS.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact hfail (qp6 ih hHyp hq4 (qb7 ih hHyp hq4 hfail) hst hx hy
    ⟨v,qa0 hv H.x_notMem_T,qa0 hv H.y_notMem_T,
      (qa0 hs hn).symm,(qa0 ht hn).symm,hvz⟩)
end Cr
namespace Cr
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
theorem qag5 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hK : Kc0 G 2)
    {H : Cc0 G x y} (hk : H.kind=.t3) (hS : H.S.card≤ 2)
    (hy : ∀ t∈H.T,G.Adj y t)
    {D : Finset V} (hD : Lk0 G D) (hsub : D⊆H.vertsᶜ) (hyD : y∉D)
    (hord : ∃ v∈D,z≠some v)
    (hcl : ∀ v∈D,∀ w,G.Adj v w→ w∈D∨w∈H.S)
    {s c : V} (hs : s∈H.S) (hc : c∈D) (hcs : G.Adj c s) : Adm0 G x y q:=by
  obtain ⟨-,hT,hxT,-,-,hST⟩:=H.shape3 hk
  obtain ⟨t₁,ht₁,t₂,ht₂,h12⟩:=Finset.one_lt_card.mp (by omega : 1 < H.T.card)
  have hdis : Disjoint D H.S:=Finset.disjoint_left.mpr fun _ hv hw =>
    outside_mem.mp (hsub hv) (H.S_subset_verts hw)
  have hxD : x∉D:=fun h=>outside_mem.mp (hsub h) H.x_mem_verts
  obtain ⟨a,d,ha,hd,hP⟩:=qp0 ih hHyp hq4 hK hD hxD hyD
    H.x_notMem_S H.y_notMem_S hdis hs hc hcs hcl hord (loss:=0) (show 0 < q from hHyp.1)
    (fun v _=>by
      have h:=Finset.card_le_card (Finset.inter_subset_right :
        G.neighborFinset v∩H.S.erase s⊆H.S.erase s)
      rw [Finset.card_erase_of_mem hs] at h
      omega)
  refine ⟨a+4,d,by omega,hd,fun i=>?_⟩
  obtain ⟨k,hk',hp⟩:=hP ⟨i.val,by simpa only [Nat.sub_zero] using i.isLt⟩
  have hkS:=Finset.mem_of_mem_erase hk'
  have hxk : x≠k:=(qa0 hkS H.x_notMem_S).symm
  have hxs : x≠s:=(qa0 hs H.x_notMem_S).symm
  have hxt : x≠t₁:=(hxT t₁ ht₁).ne
  have htD : t₂∉D:=fun h=>outside_mem.mp (hsub h) (H.T_subset_verts ht₂)
  have htS : t₂∉H.S:=Finset.disjoint_right.mp H.disj ht₂
  have htB : t₂∉insert k (insert s D):=qa2'
    (qa0 hkS htS).symm (qa2' (qa0 hs htS).symm htD)
  have hyB : y∉insert t₂ (insert k (insert s D)):=qa2' (hy t₂ ht₂).ne
    (qa2' (qa0 hkS H.y_notMem_S).symm
      (qa2' (qa0 hs H.y_notMem_S).symm hyD))
  have hp₁:=(Pi0.edge (hST k hkS t₁ ht₁).symm).cons (hxT t₁ ht₁) (qf5 hxt hxk)
  have hp₂:=(hp.concat (hST s hs t₂ ht₂) htB).concat (hy t₂ ht₂).symm hyB
  have hJ:=qaf8 hp₁ hp₂ (fun v hv hv'=>by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv hv'
    rcases hv with h|h|h
    · subst v
      exact (hv'.elim (fun h=>H.x_ne_y h) fun h=>h.elim (hxT t₂ ht₂).ne
        (fun h=>h.elim hxk (fun h=>h.elim hxs hxD))).elim
    · subst v
      have hn₁ : t₁∉H.S:=Finset.disjoint_right.mp H.disj ht₁
      exact (hv'.elim (qa0 ht₁ H.y_notMem_T) fun h=>h.elim h12
        (fun h=>h.elim (qa0 hkS hn₁).symm (fun h =>
          h.elim (qa0 hs hn₁).symm
          (fun h=>outside_mem.mp (hsub h) (H.T_subset_verts ht₁))))).elim
    · exact h)
  obtain ⟨p,hp,hl⟩:=hJ
  exact ⟨p,hp,hl.trans (by ring)⟩
end Cr
open Cr in
theorem qo0 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {z : Option V} {q : ℕ}
    (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G (Finset.univ\H.verts) y={y}) (hk : H.kind=.t3) :
    ∃ t∈H.T,∃ v w,Rc0 G H.vertsᶜ v w∧G.Adj w t∧v≠y∧z≠some v:=by
  classical
  obtain ⟨hx,hy⟩:=(qb2 ih hHyp hq4 hfail hopt hC).2 (Or.inr hk)
  obtain ⟨hSTc,hT2,hxT,hIS,hIT,hST⟩:=H.shape3 hk
  have hyT : ∀ t∈H.T,G.Adj y t:=fun t ht=>(G.mem_neighborFinset _ _).mp (hy.symm ▸ ht)
  have hzT : ∀ t∈H.T,z≠some t:=fun t ht hz =>
    qc9 ih hHyp hq4 hfail t hz (hyT t ht)
  have hdT : ∀ t∈H.T,q+1≤ G.degree t:=fun t ht =>
    hHyp.2.2.2 t (qa0 ht H.x_notMem_T) (qa0 ht H.y_notMem_T) (hzT t ht)
  have hK:=qb7 ih hHyp hq4 hfail
  obtain ⟨t,ht⟩:=Finset.card_pos.mp (by omega : 0 < H.T.card)
  have hell:=qj7 H hfail (Rc0.refl (outside_mem.mpr H.y_notMem_verts)) ht (hyT t ht)
  rw [H.ell_t3 hk] at hell
  by_contra hno
  let B:=insert x (insert y H.S)
  have hB : B.card=H.S.card+2:=by
    change (insert x (insert y H.S)).card=_
    rw [Finset.card_insert_of_notMem (qa2' H.x_ne_y H.x_notMem_S),
      Finset.card_insert_of_notMem H.y_notMem_S]
  have hout : ∀ t∈H.T,∀ v,G.Adj t v→ v∉B→ v∉H.verts∧z=some v:=by
    intro u hu v huv hv
    have hvx : v≠x:=fun e=>hv (e ▸ Finset.mem_insert_self _ _)
    have hvy : v≠y:=fun e=>hv (e ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hvS : v∉H.S:=fun h=>hv (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hvT : v∉H.T:=fun h=>hIT u hu v h huv
    have hvH : v∉H.verts:=fun h =>
      (Cc0.mem_verts.mp h).elim hvx (fun h=>h.elim hvS hvT)
    exact ⟨hvH,Classical.byContradiction fun hz =>
      hno ⟨u,hu,v,v,Rc0.refl (outside_mem.mpr hvH),huv.symm,hvy,hz⟩⟩
  have hlt : B.card < (G.neighborFinset t).card:=by
    rw [hB,card_neighborFinset_eq_degree]
    exact lt_of_le_of_lt hell (Nat.lt_of_succ_le (hdT t ht))
  obtain ⟨r,hr,hrB⟩:=Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hrH,hz⟩:=hout t ht r ((G.mem_neighborFinset _ _).mp hr) hrB
  have hry : r≠y:=fun h=>hrB (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hrx : r≠x:=qa0 H.x_mem_verts hrH |>.symm
  have hBc : (insert r B).card=H.S.card+3:=by
    rw [Finset.card_insert_of_notMem hrB,hB]
  have heq : ∀ t∈H.T,G.neighborFinset t=insert r B:=by
    intro t ht
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      by_cases hvB : v∈B
      · exact Finset.mem_insert_of_mem hvB
      · have h:=(hout t ht v ((G.mem_neighborFinset _ _).mp hv) hvB).2
        exact Finset.mem_insert.mpr (Or.inl (Option.some.inj (h.symm.trans hz)))
    · rw [hBc,card_neighborFinset_eq_degree]
      have:=hdT t ht
      omega
  have hrT : ∀ t∈H.T,G.Adj r t:=fun t ht =>
    ((G.mem_neighborFinset t r).mp ((heq t ht).symm ▸ Finset.mem_insert_self _ _)).symm
  have hSpos : 0 < H.S.card:=by
    have hd:=hdT t ht
    rw [← card_neighborFinset_eq_degree,heq t ht,hBc] at hd
    have:=qb6 ih hHyp hq4 hfail
    omega
  have hrS : ∀ s∈H.S,¬ G.Adj r s:=by
    apply qt4 (hopt.1.rank_ge hk) hk hrH hry
    rw [Finset.filter_true_of_mem hrT]
    exact hT2
  have hNr : G.neighborFinset r=H.T:=by
    ext v
    rw [mem_neighborFinset]
    refine ⟨fun h=>?_,hrT v⟩
    by_cases hv : v∈H.verts
    · rcases Cc0.mem_verts.mp hv with rfl|hs|ht
      · exact (qf3 ih hHyp hq4 hfail r hz hrx hry h.symm).elim
      · exact (hrS v hs h).elim
      · exact ht
    · have hvy : v≠y:=fun e =>
        qc9 ih hHyp hq4 hfail r hz (e ▸ h.symm)
      have hvz : z≠some v:=fun e=>h.ne (Option.some.inj (hz.symm.trans e))
      exact (hno ⟨t,ht,v,r,Rc0.adj (outside_mem.mpr hv) (outside_mem.mpr hrH) h.symm,
        hrT t ht,hvy,hvz⟩).elim
  have hTsmall : H.T.card=H.S.card+1:=by
    by_contra hcard
    have hrSn : r∉H.S:=fun h=>hrH (H.S_subset_verts h)
    let J:=Cc0.mk3 H.x_ne_y (insert r H.S) H.T
      (by rw [Finset.card_insert_of_notMem hrSn];omega) hT2 hxT
      (hIS.insert hrS) hIT (qa9' hrT hST)
      (qa2' hrx.symm H.x_notMem_S) (qa2' hry.symm H.y_notMem_S) H.y_notMem_T
    have h:=hopt.1.ell_ge J hk.symm
    change (insert r H.S).card≤ H.ell at h
    rw [Finset.card_insert_of_notMem hrSn,H.ell_t3 hk] at h
    omega
  obtain ⟨s,hs⟩:=Finset.card_pos.mp hSpos
  have hsord : z≠some s:=fun h=>hrH (Option.some.inj (hz.symm.trans h) ▸ H.S_subset_verts hs)
  have hds:=hHyp.2.2.2 s (qa0 hs H.x_notMem_S)
    (qa0 hs H.y_notMem_S) hsord
  obtain ⟨v,hv,hvT⟩:=Finset.exists_mem_notMem_of_card_lt_card
    (s:=H.T) (t:=G.neighborFinset s) (by rw [card_neighborFinset_eq_degree];omega)
  have hsv:=(G.mem_neighborFinset _ _).mp hv
  have hvx : v≠x:=fun h=>(Finset.disjoint_left.mp H.disj hs)
    (hx ▸ (G.mem_neighborFinset x s).mpr (h ▸ hsv.symm))
  have hvy : v≠y:=fun h=>(Finset.disjoint_left.mp H.disj hs)
    (hy ▸ (G.mem_neighborFinset y s).mpr (h ▸ hsv.symm))
  have hvz : z≠some v:=fun h=>(Finset.disjoint_left.mp H.disj hs)
    (hNr ▸ (G.mem_neighborFinset r s).mpr (Option.some.inj (hz.symm.trans h) ▸ hsv.symm))
  have hvH : v∉H.verts:=fun h=>(Cc0.mem_verts.mp h).elim hvx
    (fun h=>h.elim (fun hvS=>hIS s hs v hvS hsv) hvT)
  let D:=ci0 G H.vertsᶜ v
  have hvD : v∈D:=mem_compIn.mpr (Rc0.refl (outside_mem.mpr hvH))
  have hyD : y∉D:=qk7 hC hvy
  have hbound : ∀ d∈D,∀ w,G.Adj d w→ w∈D∨w∈H.S:=by
    intro d hd w hdw
    refine (qx2 (D:=D) rfl d hd w hdw).imp_right fun hw=>?_
    rcases Cc0.mem_verts.mp hw with hwx|hs'|ht'
    · subst w
      have hdT : d∈H.T:=hx ▸ (G.mem_neighborFinset x d).mpr hdw.symm
      exact (outside_mem.mp (qe7 hd) (H.T_subset_verts hdT)).elim
    · exact hs'
    · exact (hno ⟨w,ht',v,d,mem_compIn.mp hd,hdw,hvy,hvz⟩).elim
  exact hfail (qag5 ih hHyp hq4 hK hk (by omega) hyT qk3 qe7
    hyD ⟨v,hvD,hvz⟩ hbound hs hvD hsv.symm)
open Cr in
theorem qo1 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {z : Option V} {q : ℕ}
    (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G (Finset.univ\H.verts) y={y}) : ∃ t,Ft0 z H t:=by
  cases hk : H.kind
  · exact (qp9 ih hHyp hq4 hfail hopt hC hk).elim
  · exact (qp8 ih hHyp hq4 hfail hopt hC hk).elim
  · obtain ⟨t,ht,v,w,hvw,hwt,hvy,hvz⟩:=qo0 ih hHyp hq4 hfail hopt hC hk
    obtain ⟨hx,hy⟩:=(qb2 ih hHyp hq4 hfail hopt hC).2 (Or.inr hk)
    by_cases hT : 3≤ H.T.card
    · refine ⟨t,hk,hT,fun c hc=>?_,hx,hy,ht,v,w,hvw,hwt,hvy,hvz⟩
      have h : c∈ci0 G (Finset.univ\H.verts) y:=mem_compIn.mpr hc
      rwa [hC,Finset.mem_singleton] at h
    · obtain ⟨s₁,s₂,hs,hS⟩:=Finset.card_eq_two.mp (by have:=H.two_le_T;omega : H.T.card=2)
      rw [hS] at hx hy
      have hvH:=outside_mem.mp hvw.left_mem
      have h₁ : s₁∈H.T:=hS.symm ▸ Finset.mem_insert_self _ _
      have h₂ : s₂∈H.T:=hS.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (hfail (qp6 ih hHyp hq4 (qb7 ih hHyp hq4 hfail) hs hx hy
        ⟨v,(qa0 H.x_mem_verts hvH).symm,hvy,
          (qa0 (H.T_subset_verts h₁) hvH).symm,
          (qa0 (H.T_subset_verts h₂) hvH).symm,hvz⟩)).elim
structure Wc0 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (z : Option V) where
  base : Cc0 G x y
  hopt : Ioc0 G x y z base
  core : Cc0 G x y
  isFlat : Option V
  h_mode : match isFlat with
    | none=>core=base∧ci0 G (Finset.univ\base.verts) y≠{y}
    | some t=>Ifo0 base core t∧Ft0 z base t
  hK : Kc0 G 2
  C : Finset V
  hC_eq : C=ci0 G (Finset.univ\core.verts) y
  hC_nontriv : ∃ v∈C,v≠y∧z≠some v
  h_ext_deg : ∀ v∉core.verts,v≠y→ isFlat≠some v →
    (G.neighborFinset v∩core.verts).card≤ core.ell+1 ∧
      ((G.neighborFinset v∩core.verts).card=core.ell+1→ ∃ t∈core.T,G.Adj v t)
  h_flat_large : ∀ t,isFlat=some t→ 2≤ (C.filter (fun v=>v≠y∧z≠some v)).card
namespace Wc0
open Cr
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
theorem h_ell_le (W : Wc0 G x y z) (hfail : ¬ Adm0 G x y q) :
    W.core.ell≤ q - 1:=by
  have:=qak9 W.hK W.core hfail
  omega
theorem h_ell_le_tight (W : Wc0 G x y z) (hfail : ¬ Adm0 G x y q)
    (h : W.core.kind=.t1∨∃ v∈W.C,∃ t∈W.core.T,G.Adj v t) :
    W.core.ell≤ q - 2:=by
  have hb : W.core.ell+2≤ q:=by
    rcases h with hk|⟨v,hv,t,ht,hvt⟩
    · exact qt1 W.hK W.core hk hfail
    · rw [W.hC_eq] at hv
      exact qj7 W.core hfail (mem_compIn.mp hv) ht hvt
  omega
theorem qan1 (W : Wc0 G x y z)
    (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q)
    (hk : W.core.kind=.t1∨W.core.kind=.t3)
    {D : Finset V} {b : V} (hD : D=ci0 G (Finset.univ\W.core.verts) b)
    (hyD : y∉D) (hord : ∃ v∈D,z≠some v)
    (hcase : W.isFlat≠none ∨
      (∀ v∈D,¬ G.Adj v x)∧(∀ t∈W.core.T,G.Adj y t)) :
    ∃ v∈D,∃ s∈W.core.S,G.Adj v s:=by
  have hsub : D⊆W.core.vertsᶜ:=hD ▸ qe7
  have hext : ∀ v∈D,W.isFlat≠some v →
      (G.neighborFinset v∩W.core.verts).card≤ W.core.ell+1:=fun v hv hm =>
    (W.h_ext_deg v (outside_mem.mp (hsub hv)) (qa0 hv hyD) hm).1
  cases hf : W.isFlat with
  | none =>
    obtain ⟨hx,hy⟩:=hcase.resolve_left (fun h=>h hf)
    exact other_hits ih hHyp hq4 hfail hk hD hyD hord hx hy
      (fun v hv=>hext v hv (by simp [hf]))
  | some t =>
    have hmode:=W.h_mode
    rw [hf] at hmode
    obtain ⟨hflat,htr⟩:=hmode
    have htx:=htr.2.2.2.1
    have hty:=htr.2.2.2.2.1
    have ht : G.Adj y t:=(G.mem_neighborFinset _ _).mp (hty.symm ▸ hflat.2.1)
    have htD : t∉D:=by
      intro h
      have hreach:=Rc0.adj (outside_mem.mpr hflat.t₀_notMem)
        (outside_mem.mpr W.core.y_notMem_verts) ht.symm
      apply hyD
      rw [hD] at h ⊢
      exact mem_compIn.mpr ((mem_compIn.mp h).trans hreach)
    apply other_hits ih hHyp hq4 hfail hk hD hyD hord
    · intro v hv hvx
      have hvT : v∈W.base.T:=htx ▸ (G.mem_neighborFinset _ _).mpr hvx.symm
      have hvT' : v∈W.core.T:=by
        rw [hflat.2.2.2.1]
        exact Finset.mem_erase.mpr ⟨qa0 hv htD,hvT⟩
      exact outside_mem.mp (hsub hv) (W.core.T_subset_verts hvT')
    · exact fun s hs=>(G.mem_neighborFinset _ _).mp (hty.symm ▸ hflat.T_subset hs)
    · exact fun v hv=>hext v hv (fun e=>htD (Option.some.inj (hf.symm.trans e) ▸ hv))
end Wc0
namespace Cr
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
theorem working_of_optimal (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H) : Nonempty (Wc0 G x y z):=by
  classical
  have hK:=qb7 ih hHyp hq4 hfail
  have hyz:=qc9 ih hHyp hq4 hfail
  by_cases hC : ci0 G H.vertsᶜ y={y}
  · obtain ⟨t,htr⟩:=qo1 ih hHyp hq4 hfail hopt hC
    obtain ⟨Hf,hf⟩:=qp4 htr
    let C:=ci0 G Hf.vertsᶜ y
    obtain ⟨a,b,hab,hay,hby,haz,hbz,ha,hb⟩:=qs0 htr hf hyz
    have haC : a∈C:=mem_compIn.mpr ha
    have hbC : b∈C:=mem_compIn.mpr hb
    have hcount : 2≤ (C.filter (fun v=>v≠y∧z≠some v)).card :=
      Nat.succ_le_of_lt (Finset.one_lt_card.mpr
        ⟨a,Finset.mem_filter.mpr ⟨haC,hay,haz⟩,b,Finset.mem_filter.mpr ⟨hbC,hby,hbz⟩,hab⟩)
    exact ⟨{ base:=H
             hopt:=hopt
             core:=Hf
             isFlat:=some t
             h_mode:=⟨hf,htr⟩
             hK:=hK
             C:=C
             hC_eq:=rfl
             hC_nontriv:=⟨a,haC,hay,haz⟩
             h_ext_deg:=fun v hv hvy hvt=>qac3 hopt.1 htr.2.2.2.1 hf hv hvy
               (fun h=>hvt (congrArg some h.symm))
             h_flat_large:=fun _ _=>hcount }⟩
  · let C:=ci0 G H.vertsᶜ y
    have hy : y∈C:=mem_compIn.mpr (Rc0.refl (outside_mem.mpr H.y_notMem_verts))
    have hex : ∃ v∈C,v≠y:=by
      by_contra! h
      exact hC (Finset.eq_singleton_iff_unique_mem.mpr ⟨hy,h⟩)
    obtain ⟨v,hv,hvy⟩:=hex
    obtain ⟨w,hw,hyw⟩:=Cb.adj_of_linked qk3 hy hv hvy
    exact ⟨{ base:=H
             hopt:=hopt
             core:=H
             isFlat:=none
             h_mode:=⟨rfl,hC⟩
             hK:=hK
             C:=C
             hC_eq:=rfl
             hC_nontriv:=⟨w,hw,hyw.ne.symm,fun h=>hyz w h hyw⟩
             h_ext_deg:=fun _ hv hvy _=>ql7 hopt.1 hv hvy
             h_flat_large:=fun _ h=>by cases h }⟩
end Cr
theorem qu1 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {z : Option V} {q : ℕ}
    (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : q≤ 4) (hfail : ¬ Adm0 G x y q) :
    Nonempty (Wc0 G x y z)∨Nonempty (Wc0 G y x z):=by
  rcases qu2 (qb7 ih hHyp hq4 hfail) hHyp.2.1.1
    (qb3 ih hHyp hq4 hfail) z with ⟨H,hH⟩|⟨H,hH⟩
  · exact Or.inl (Cr.working_of_optimal ih hHyp hq4 hfail hH)
  · obtain ⟨hh,hf⟩:=qm6 ih hHyp hq4 hfail
    exact Or.inr (Cr.working_of_optimal ih hh hq4 hf hH)
end DeanK5
end M10

import Conjectures.ArxivProblems.DeanGeneral.PathSelection

/- Open Math Agents #103579, jeongminl, aliuyar1234 and peyton-thalman, Apache 2.0.
   This path theorem is used for both modulus five and all larger moduli. -/
open Finset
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
  exact mem_filter.trans ⟨And.right,fun h=>⟨h.right_mem,h⟩⟩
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
end Components
namespace Cr
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
theorem outside_mem {A : Finset V} {v : V} : v∈Aᶜ↔v∉A :=
  mem_compl
theorem qt5 {H : Cc0 G x y}
    (hxy : ¬ G.Adj x y) (hC : ci0 G H.vertsᶜ y={y}) :
    G.neighborFinset y⊆H.S∪H.T:=by
  intro v hv
  have hyv:=(G.mem_neighborFinset y v).mp hv
  have hvH : v∈H.verts:=by
    by_contra hn
    have hm:=mem_compIn.mpr (Rc0.adj (outside_mem.mpr H.y_notMem_verts)
      (outside_mem.mpr hn) hyv)
    rw [hC,mem_singleton] at hm
    exact hyv.ne hm.symm
  exact mem_union.mpr ((Cc0.mem_verts.mp hvH).resolve_left
    (fun hvx=>hxy (hvx ▸ hyv.symm)))
omit [DecidableEq V] in
theorem qab0 (H : Cc0 G x y) (hopt : Ioc0 G x y z H)
    (J : Cc0 G y x) (hk : J.kind=H.kind) {B : Finset V}
    (hy : G.neighborFinset y⊆B) (hx : B⊆G.neighborFinset x) :
    G.neighborFinset x=B∧G.neighborFinset y=B:=by
  have hdeg:=(hopt.2.2 J (congrArg Ck0.rank hk)).1
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree] at hdeg
  exact ⟨(eq_of_subset_of_card_le hx (hdeg.trans (card_le_card hy))).symm,
    eq_of_subset_of_card_le hy ((card_le_card hx).trans hdeg)⟩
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
      rcases mem_union.mp (hsub hv) with hs'|ht'
      · exact hs'
      obtain ⟨w,hw,hwv⟩:=exists_mem_ne (by omega : 1 < (G.neighborFinset y).card) v
      have hvw : G.Adj v w:=(mem_union.mp (hsub hw)).elim
        (fun hwS=>(hST w hwS v ht').symm) (fun hwT=>hKT v ht' w hwT hwv.symm)
      exact (qg7 (fun J=>by simpa [hk,Ck0.rank] using hrank J)
        H.x_ne_y.symm (hy v hv) (hy w hw) hvw
        (qa0 hv hn) (qa0 hw hn)).elim
    have hS:=eq_of_subset_of_card_le hyS (by omega)
    let J:=Cc0.mk2 H.x_ne_y.symm H.S H.T hs ht
      (fun s h=>hy s (hS ▸ h)) hIS hKT hST H.y_notMem_T H.x_notMem_S H.x_notMem_T
    exact htwin J hk.symm H.S hyS hxS
  · rintro (hk|hk)
    · obtain ⟨hs,-,hxT,hKT⟩:=H.shape1 hk
      rw [hs,empty_union] at hsub
      let J:=Cc0.mk1 H.x_ne_y.symm (G.neighborFinset y) h2 hy (hKT.mono hsub) hn
      exact htwin J hk.symm H.T hsub hxT
    · obtain ⟨hc,-,hxT,hIS,hIT,hST⟩:=H.shape3 hk
      have hmin : ∀ J : Cc0 G y x,2≤ J.kind.rank:=fun J =>
        le_trans (by simp [hk,Ck0.rank]) (hrank J)
      have hside : G.neighborFinset y⊆H.S∨G.neighborFinset y⊆H.T:=by
        by_cases hs : G.neighborFinset y⊆H.S
        · exact Or.inl hs
        · right
          obtain ⟨t,hty,htS⟩:=not_subset.mp hs
          have htT:=(mem_union.mp (hsub hty)).resolve_left htS
          intro v hv
          refine (mem_union.mp (hsub hv)).resolve_left fun hvS=>?_
          exact qg7 hmin H.x_ne_y.symm (hy v hv) (hy t hty) (hST v hvS t htT)
            (qa0 hv hn) (qa0 hty hn)
      have hind:=hside.elim hIS.mono hIT.mono
      let J:=Cc0.mk3 H.x_ne_y.symm ∅ (G.neighborFinset y) (by rw [card_empty];omega) h2 hy
        (by simp [IndepIn]) hind (by simp) (by simp) (by simp) hn
      have hdeg:=(hopt.2.2 J (congrArg Ck0.rank hk.symm)).1
      have hcard : H.T.card≤ (G.neighborFinset y).card:=by
        rw [card_neighborFinset_eq_degree]
        exact (card_le_card (show H.T⊆G.neighborFinset x from fun t ht =>
          (G.mem_neighborFinset x t).mpr (hxT t ht))).trans (by simpa using hdeg)
      exact htwin J hk.symm H.T (hside.resolve_left fun hs=>by
        have:=card_le_card hs
        omega) hxT
end Cr
section Reduction
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
theorem qb2 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G (univ\H.verts) y={y}) :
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
  have hcut:=qq9 hK hD (singleton_nonempty v)
    (disjoint_singleton_right.mpr hv) (by
      intro c hc w hw h
      have hwv:=mem_singleton.mp hw
      subst w
      exact (hbound c hc v h).elim hv hvA)
  obtain ⟨t,ht⟩:=card_pos.mp (by omega : 0 <
    ((D.biUnion fun c=>G.neighborFinset c)\D).card)
  obtain ⟨ht₁,ht₂⟩:=mem_sdiff.mp ht
  obtain ⟨c,hc,hct⟩:=mem_biUnion.mp ht₁
  have h:=(G.mem_neighborFinset c t).mp hct
  exact ⟨t,(hbound c hc t h).resolve_left ht₂,c,hc,h⟩
theorem qj5 {A : Finset V} (hxy : x≠y) (hx : x∉A) (hy : y∉A) :
    A.card+2≤ Fintype.card V:=by
  have h:=card_le_univ (insert x (insert y A))
  rw [card_insert_of_notMem (qa2' hxy hx),card_insert_of_notMem hy] at h
  omega
theorem qp0 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hK : Kc0 G 2)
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
  have htD:=disjoint_right.mp hDB ht
  have htA : t∈A:=mem_insert_self _ _
  have hKA : ∀ k∈K,k∉A:=by
    intro k hk
    obtain ⟨hnt,hkB⟩:=mem_erase.mp hk
    exact qa2' hnt (disjoint_right.mp hDB hkB)
  have hnd : D.Nonempty:=⟨c,hc⟩
  have hA : Lk0 G A:=qe6 hD hc hct.symm
  have hcard : 2≤ A.card:=by
    change 2≤ (insert t D).card
    rw [card_insert_of_notMem htD]
    exact Nat.succ_le_succ (card_pos.mpr hnd)
  have hxA : x∉A:=qa2' (fun h=>hxB (h ▸ ht)) hxD
  have hyA : y∉A:=qa2' (fun h=>hyB (h ▸ ht)) hyD
  have hsize:=qj5 hHyp.2.1.1 hxA hyA
  have hcut : ∀ w∈A,∀ v∈A.erase w,∃ u∈A.erase w,
      (u=t∨∃ k∈K,G.Adj u k)∧Rc0 G (A.erase w) u v:=by
    intro w hw v hv
    obtain ⟨R,hRA,hvR,hRcl,hR⟩:=qg2 (G:=G) (A.erase w) hv
    by_cases htR : t∈R
    · exact ⟨t,hRA htR,Or.inl rfl,(hR t htR).symm⟩
    obtain ⟨u,hu,k,hkR,hkw,huk⟩:=qr3 hK hvR (fun hx=>hxA (mem_of_mem_erase
      (hRA hx))) (ne_of_mem_erase hv) (fun h=>hxA (h ▸ hw))
    have huD : u∈D :=
      (mem_insert.mp (mem_of_mem_erase (hRA hu))).resolve_left (fun h=>htR (h ▸ hu))
    have hkA : k∉A:=fun hk=>hkR (hRcl u hu k (mem_erase.mpr ⟨hkw,hk⟩) huk)
    have hkB:=(hcl u huD k huk).resolve_left (fun hk=>hkA (mem_insert_of_mem hk))
    exact ⟨u,hRA hu,Or.inr ⟨k,mem_erase.mpr
      ⟨fun h=>hkA (h ▸ htA),hkB⟩,huk⟩,(hR u hu).symm⟩
  let Z : Finset (A : Set V):=univ.filter fun v=>∃ k∈K,G.Adj v.1 k
  have hZ (v : (A : Set V)) : v∈Z↔∃ k∈K,G.Adj v.1 k:=by
    simp [Z]
  let J:=av0 (G.induce (A : Set V)) Z
  let r : (A : Set V):=⟨t,htA⟩
  have hroot : Rt0 J none (some r) :=
    rooted_adjoin Z htA hcard hA (fun w hw v hv=>by
      obtain ⟨u,hu,h,hp⟩:=hcut w hw v hv
      exact ⟨u,hu,h.imp_right fun huK=>⟨mem_of_mem_erase hu,(hZ _).mpr huK⟩,hp⟩)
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
    exact ⟨some ⟨v,mem_insert_of_mem hv⟩,by simp,
      fun h=>htD ((show v=t from congrArg Subtype.val (Option.some.inj h)) ▸ hv),
      fun h=>hz ((hz' _).mp (map_some_iff.mp h))⟩
  have hdeg : ∀ o : Option (A : Set V),o≠none→ o≠some r→ z'.map some≠some o →
      q - loss+1≤ J.degree o:=by
    intro o ho hr hz
    cases o with
    | none=>exact (ho rfl).elim
    | some v =>
      have hvt : v.1≠t:=fun h=>hr (congrArg some (Subtype.ext h))
      have hvD:=(mem_insert.mp v.2).resolve_left hvt
      have hdv:=hHyp.2.2.2 v.1 (qa0 hvD hxD) (qa0 hvD hyD)
        (fun h=>hz (map_some_iff.mpr ((hz' v).mpr h)))
      let U:=G.neighborFinset v.1
      have hsum:=card_sdiff_add_card_inter U K
      have hUd : U.card=G.degree v.1:=card_neighborFinset_eq_degree _ _
      have hcnt : (U∩K).card≤ loss+1:=hcount _ hvD
      have hin (w : V) (hw : w∈U\K) : w∈A :=
        (hcl _ hvD w ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hw).1)).elim
          (fun h=>mem_insert_of_mem h)
          (fun h=>mem_insert.mpr (Or.inl (by
            by_contra h'
            exact (mem_sdiff.mp hw).2 (mem_erase.mpr ⟨h',h⟩))))
      have hkeep : ∀ M : Finset V,M⊆U →
          (∀ a∈M,∀ b∈M,a∈K→ b∈K→ a=b) →
          M.card≤ J.degree (some v):=by
        intro M hMU hone
        rw [← card_neighborFinset_eq_degree]
        apply card_le_card_of_injOn g
        · intro w hw
          change w∈M at hw
          change g w∈J.neighborFinset (some v)
          rw [mem_neighborFinset]
          have hvw:=(G.mem_neighborFinset _ _).mp (hMU hw)
          by_cases hwK : w∈K
          · rw [hg' w (hKA w hwK)]
            exact (hZ v).mpr ⟨w,hwK,hvw⟩
          · rw [hg w (hin w (mem_sdiff.mpr ⟨hMU hw,hwK⟩))]
            exact hvw
        · intro a ha b hb he
          change a∈M at ha
          change b∈M at hb
          by_cases haK : a∈K <;> by_cases hbK : b∈K
          · exact hone a ha b hb haK hbK
          · rw [hg' a (hKA a haK),hg b (hin b (mem_sdiff.mpr ⟨hMU hb,hbK⟩))] at he
            simp at he
          · rw [hg a (hin a (mem_sdiff.mpr ⟨hMU ha,haK⟩)),hg' b (hKA b hbK)] at he
            simp at he
          · rw [hg a (hin a (mem_sdiff.mpr ⟨hMU ha,haK⟩)),
              hg b (hin b (mem_sdiff.mpr ⟨hMU hb,hbK⟩))] at he
            simpa using he
      by_cases he : (U∩K).Nonempty
      · obtain ⟨w,hw⟩:=he
        have hwN : w∉U\K:=fun h=>(mem_sdiff.mp h).2 (mem_inter.mp hw).2
        have hk:=hkeep (insert w (U\K))
          (insert_subset_iff.mpr ⟨(mem_inter.mp hw).1,sdiff_subset⟩)
          (fun a ha b hb hak hbk=>by
            have ea:=(mem_insert.mp ha).resolve_right
              (fun h=>(mem_sdiff.mp h).2 hak)
            have eb:=(mem_insert.mp hb).resolve_right
              (fun h=>(mem_sdiff.mp h).2 hbk)
            exact ea.trans eb.symm)
        rw [card_insert_of_notMem hwN] at hk
        omega
      · have hk:=hkeep (U\K) sdiff_subset fun a ha _ _ hak _ =>
          ((mem_sdiff.mp ha).2 hak).elim
        have he' : U∩K=∅:=not_nonempty_iff_eq_empty.mp he
        rw [he',card_empty] at hsum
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
  have hcard:=card_erase_of_mem ht
  rcases hk with hk|hk
  · obtain ⟨-,-,hxT,hKT⟩:=H.shape1 hk
    refine ⟨1,Or.inl rfl,fun k hk' i=>?_⟩
    have hkT:=mem_of_mem_erase hk'
    refine (qg9 _ _ ((hKT.mono (erase_subset t H.T)).insert
      (fun v hv=>hxT v (mem_of_mem_erase hv))) x (mem_insert_self _ _)
      k (mem_insert_of_mem hk') (fun h=>H.x_notMem_T (h ▸ hkT)) (by omega) ?_).mono ?_
    · rw [card_insert_of_notMem (fun h=>H.x_notMem_T (mem_of_mem_erase h))]
      have:=i.isLt
      omega
    · intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact mem_erase.mpr ⟨hxt,H.x_mem_verts⟩
      · exact mem_erase.mpr ⟨ne_of_mem_erase hv,
          H.T_subset_verts (mem_of_mem_erase hv)⟩
  · obtain ⟨-,-,hxT,-,-,hST⟩:=H.shape3 hk
    have hS : (insert x H.S).card=H.ell+1:=by
      rw [card_insert_of_notMem H.x_notMem_S,H.ell_t3 hk]
    have hadj : ∀ k∈H.T.erase t,∀ v∈insert x H.S,G.Adj v k:=by
      intro k hk' v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact hxT k (mem_of_mem_erase hk')
      · exact hST v hv k (mem_of_mem_erase hk')
    refine ⟨2,Or.inr rfl,fun k hk' i=>?_⟩
    have hi:=i.isLt
    refine ((qk4 i.val _ _ hadj k hk' x (mem_insert_self _ _)
      (by omega) (by omega)).mono ?_).len (by ring)
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · exact mem_erase.mpr ⟨ne_of_mem_erase hv,
        H.T_subset_verts (mem_of_mem_erase hv)⟩
    rcases mem_insert.mp hv with rfl|hv
    · exact mem_erase.mpr ⟨hxt,H.x_mem_verts⟩
    · exact mem_erase.mpr ⟨qa0 hv (disjoint_right.mp H.disj ht),
        H.S_subset_verts hv⟩
theorem other_hits (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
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
  have hdis : Disjoint D H.T:=disjoint_left.mpr fun v hv hw =>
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
    have h₁:=(card_le_card (inter_subset_right :
      G.neighborFinset v∩H.T.erase t⊆H.T.erase t))
    rw [card_erase_of_mem ht] at h₁
    have h₂:=(card_le_card (inter_subset_inter
      (show G.neighborFinset v⊆G.neighborFinset v from subset_rfl)
      ((erase_subset t H.T).trans H.T_subset_verts))).trans (hext v hv)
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
      (qa0 (mem_of_mem_erase hkt) H.y_notMem_T).symm
      (qa2' (qa0 ht H.y_notMem_T).symm hyD)
    refine ⟨k,_,(hp.concat (hy t ht).symm hyB).len (by ring),hA k hkt,?_⟩
    intro v hv hw
    simp only [mem_insert] at hw
    rcases hw with rfl|rfl|rfl|hw
    · exact (H.y_notMem_verts (mem_of_mem_erase hv)).elim
    · rfl
    · exact (notMem_erase _ _ hv).elim
    · exact (outside_mem.mp (hsub hw) (mem_of_mem_erase hv)).elim
  exact hfail (qc0 (by omega) hjoin)
end Cr
section Attachments
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
theorem qo2 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G (univ\H.verts) y={y})
    (hk : H.kind=.t1∨H.kind=.t3)
    {D : Finset V} {b : V} (hD : D=ci0 G (univ\H.verts) b)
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
    (hHyp : Ch0 G x y z q) (hq4 : True) (hK : Kc0 G 2)
    {s t : V} (hst : s≠t)
    (hx : G.neighborFinset x={s,t}) (hy : G.neighborFinset y={s,t})
    (hwit : ∃ v,v≠x∧v≠y∧v≠s∧v≠t∧z≠some v) :
    Adm0 G x y q:=by
  let R : Finset V:={x,y}
  let A:=Rᶜ
  have hxs : G.Adj x s:=(G.mem_neighborFinset _ _).mp (hx.symm ▸ mem_insert_self _ _)
  have hxt : G.Adj x t:=(G.mem_neighborFinset _ _).mp (hx.symm ▸ mem_insert_of_mem
    (mem_singleton_self _))
  have hys : G.Adj y s:=(G.mem_neighborFinset _ _).mp (hy.symm ▸ mem_insert_self _ _)
  have hyt : G.Adj y t:=(G.mem_neighborFinset _ _).mp (hy.symm ▸ mem_insert_of_mem
    (mem_singleton_self _))
  have hxA : x∉A:=by simp [A,R]
  have hyA : y∉A:=by simp [A,R]
  have hs : s∈A:=by simp [A,R,hxs.ne.symm,hys.ne.symm]
  have ht : t∈A:=by simp [A,R,hxt.ne.symm,hyt.ne.symm]
  obtain ⟨v,hvx,hvy,hvs,hvt,hvz⟩:=hwit
  have hv : v∈A:=by simp [A,R,hvx,hvy]
  have hcard : 2 < A.card:=by
    have hsub : ({v,s,t} : Finset V)⊆A:=insert_subset_iff.mpr
      ⟨hv,insert_subset_iff.mpr ⟨hs,singleton_subset_iff.mpr ht⟩⟩
    have h:=card_le_card hsub
    rw [card_insert_of_notMem (qf5 hvs hvt),card_pair hst] at h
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
  rw [hC,mem_singleton] at h'
  exact hvy h'
theorem qc9 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q) :
    ∀ v,z=some v→ ¬ G.Adj y v:=by
  intro v hz h
  by_cases hvx : v=x
  · exact qb3 ih hHyp hq4 hfail (hvx ▸ h.symm)
  · exact qd5 ih hHyp hq4 hfail v hz hvx h.ne.symm h
theorem qp9 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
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
  obtain ⟨s,hs,t,ht,hst⟩:=one_lt_card.mp (by omega : 1 < H.T.card)
  have hdeg : ∀ t∈H.T,q+1≤ G.degree t:=fun t ht =>
    hHyp.2.2.2 t (qa0 ht H.x_notMem_T) (qa0 ht H.y_notMem_T) (hzT t ht)
  have hord:=(hdeg t ht).trans_lt (degree_lt_card_verts (G:=G) t)
  have hbase : (insert y H.verts).card=H.T.card+2:=by
    rw [card_insert_of_notMem H.y_notMem_verts,Cc0.verts,hS,empty_union,
      card_insert_of_notMem H.x_notMem_T]
  obtain ⟨r,-,hr⟩:=exists_mem_notMem_of_card_lt_card
    (s:=insert y H.verts) (t:=univ) (by rw [card_univ,hbase];omega)
  obtain ⟨hry,hrH⟩:=not_or.mp (fun h=>hr (mem_insert.mpr h))
  have hz:=hall r hrH hry
  have hcov : (univ : Finset V)=insert r (insert y H.verts):=by
    refine eq_univ_of_forall (fun v=>?_) |>.symm
    by_cases h : v∈insert y H.verts
    · exact mem_insert_of_mem h
    · have hv:=not_or.mp (fun h'=>h (mem_insert.mpr h'))
      exact mem_insert.mpr (Or.inl (Option.some.inj ((hall v hv.2 hv.1).symm.trans hz)))
  have hvcard : Fintype.card V=H.T.card+3:=by
    rw [← card_univ,hcov,card_insert_of_notMem hr,hbase]
  have hTc : H.T.card=q - 1:=by omega
  have hrT : r∉H.T:=fun h=>hrH (H.T_subset_verts h)
  have hradj : ∀ t∈H.T,G.Adj r t:=by
    intro t ht
    have hsub : G.neighborFinset t⊆univ.erase t:=by
      intro w hw
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hw).ne.symm,mem_univ _⟩
    have hle : (univ.erase t).card≤ (G.neighborFinset t).card:=by
      rw [card_erase_of_mem (mem_univ t),card_univ,card_neighborFinset_eq_degree]
      have:=hdeg t ht
      omega
    have:=eq_of_subset_of_card_le hsub hle
    exact ((G.mem_neighborFinset t r).mp (this.symm ▸ mem_erase.mpr
      ⟨qa0 ht hrT |>.symm,mem_univ r⟩)).symm
  apply hfail
  refine ⟨2,1,le_rfl,Or.inl rfl,fun i=>?_⟩
  have hi:=i.isLt
  by_cases h : i.val+1≤ H.T.card
  · have hp:=qg9 (i.val+1) _ (hKT.insert hxT) x (mem_insert_self _ _)
      t (mem_insert_of_mem ht) (fun h'=>H.x_notMem_T (h' ▸ ht))
      (by omega) (by rw [card_insert_of_notMem H.x_notMem_T];omega)
    obtain ⟨p,hp,hl,-⟩:=(hp.concat (hyT t ht).symm
      (qa2' H.x_ne_y.symm H.y_notMem_T)).len (show i.val+1+1=2+i.val*1 by omega)
    exact ⟨p,hp,hl⟩
  · have hp:=qg9 H.T.card _ (hKT.insert hradj)
      s (mem_insert_of_mem hs) t (mem_insert_of_mem ht) hst (by omega)
      (by rw [card_insert_of_notMem hrT])
    have hxr : x≠r:=fun he=>hrH (he ▸ H.x_mem_verts)
    obtain ⟨p,hp,hl,-⟩:=((hp.cons (hxT s hs) (qa2' hxr H.x_notMem_T)).concat
      (hyT t ht).symm (qa2' H.x_ne_y.symm (qa2' (Ne.symm hry) H.y_notMem_T))).len
        (show H.T.card+1+1=2+i.val*1 by omega)
    exact ⟨p,hp,hl⟩
theorem qp8 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G H.vertsᶜ y={y}) (hk : H.kind=.t2) : False:=by
  obtain ⟨hS,hT,-,-,-,-⟩:=H.shape2 hk
  obtain ⟨s,t,hst,hstS⟩:=card_eq_two.mp hS
  obtain ⟨hx,hy⟩:=(qb2 ih hHyp hq4 hfail hopt hC).1 hk
  rw [hstS] at hx hy
  obtain ⟨a,ha,b,hb,hab⟩:=one_lt_card.mp (by omega : 1 < H.T.card)
  have hw : ∃ v∈H.T,z≠some v:=by
    by_cases h : z=some a
    · exact ⟨b,hb,fun h'=>hab (Option.some.inj (h.symm.trans h'))⟩
    · exact ⟨a,ha,h⟩
  obtain ⟨v,hv,hvz⟩:=hw
  have hn : v∉H.S:=disjoint_right.mp H.disj hv
  have hs : s∈H.S:=hstS.symm ▸ mem_insert_self _ _
  have ht : t∈H.S:=hstS.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  exact hfail (qp6 ih hHyp hq4 (qb7 ih hHyp hq4 hfail) hst hx hy
    ⟨v,qa0 hv H.x_notMem_T,qa0 hv H.y_notMem_T,
      (qa0 hs hn).symm,(qa0 ht hn).symm,hvz⟩)
end Cr
namespace Cr
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
omit [Fintype V] [DecidableRel G.Adj] in
theorem qae9c {A B : Finset V} {p n a b d e : ℕ}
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
    (mem_insert.mp (hsQ v hw)).resolve_right (disjoint_left.mp hAB (hsP v hv))
  exact ⟨P.append Q,hj.1,by rw [hj.2.1,hlP,hlQ,hij]⟩
theorem qag5g (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hK : Kc0 G 2)
    {H : Cc0 G x y} (hk : H.kind=.t3) (hell : H.S.card+2≤ q)
    (hTS : H.T.card=H.S.card+1)
    (hy : ∀ t∈H.T,G.Adj y t)
    {D : Finset V} (hD : Lk0 G D) (hsub : D⊆H.vertsᶜ) (hyD : y∉D)
    (hord : ∃ v∈D,z≠some v)
    (hcl : ∀ v∈D,∀ w,G.Adj v w→ w∈D∨w∈H.S)
    {r : V} (hrH : r∉H.verts) (hrD : r∉D) (hry : r≠y) (hrT : ∀ t∈H.T,G.Adj r t)
    {s c : V} (hs : s∈H.S) (hc : c∈D) (hcs : G.Adj c s) : Adm0 G x y q:=by
  classical
  obtain ⟨-,-,hxT,-,-,hST⟩:=H.shape3 hk
  obtain ⟨t₂,ht₂⟩:=Finset.card_pos.mp (by omega : 0 < H.T.card)
  have hdis : Disjoint D H.S:=Finset.disjoint_left.mpr fun _ hv hw =>
    outside_mem.mp (hsub hv) (H.S_subset_verts hw)
  have hxD : x∉D:=fun h=>outside_mem.mp (hsub h) H.x_mem_verts
  have hSc : 1≤ H.S.card:=Finset.card_pos.mpr ⟨s,hs⟩
  obtain ⟨a,d,ha,hd,hP⟩:=qp0 ih hHyp hq4 hK hD hxD hyD
    H.x_notMem_S H.y_notMem_S hdis hs hc hcs hcl hord (loss:=H.S.card - 1) (by omega)
    (fun v _=>by
      have h:=Finset.card_le_card (Finset.inter_subset_right :
        G.neighborFinset v∩H.S.erase s⊆H.S.erase s)
      rw [Finset.card_erase_of_mem hs] at h
      omega)
  have hrS : r∉H.S:=fun h=>hrH (H.S_subset_verts h)
  have hrT' : r∉H.T:=fun h=>hrH (H.T_subset_verts h)
  have ht₂D : t₂∉D:=fun h=>outside_mem.mp (hsub h) (H.T_subset_verts ht₂)
  have ht₂S : t₂∉H.S:=Finset.disjoint_right.mp H.disj ht₂
  let A₁ : Finset V:=H.T.erase t₂
  let A₂ : Finset V:=insert x (insert r (H.S.erase s))
  let Bs : Finset V:=insert y (insert t₂ (insert s D))
  have hAB : Disjoint (A₁∪A₂) Bs:=by
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [A₁,A₂,Bs,Finset.mem_union,Finset.mem_insert,Finset.mem_erase] at hu hu'
    rcases hu with ⟨hne,huT⟩|rfl|rfl|⟨hne,huS⟩
    · rcases hu' with rfl|rfl|rfl|huD
      · exact H.y_notMem_T huT
      · exact hne rfl
      · exact Finset.disjoint_left.mp H.disj hs huT
      · exact outside_mem.mp (hsub huD) (H.T_subset_verts huT)
    · rcases hu' with h|h|h|huD
      · exact H.x_ne_y h
      · exact H.x_notMem_T (h ▸ ht₂)
      · exact H.x_notMem_S (h ▸ hs)
      · exact hxD huD
    · rcases hu' with h|h|h|huD
      · exact hry h
      · exact hrT' (h ▸ ht₂)
      · exact hrS (h ▸ hs)
      · exact hrD huD
    · rcases hu' with rfl|rfl|rfl|huD
      · exact H.y_notMem_S huS
      · exact ht₂S huS
      · exact hne rfl
      · exact Finset.disjoint_left.mp hdis huD huS
  have hA₁ : A₁.card=H.S.card:=by
    simp only [A₁]
    rw [Finset.card_erase_of_mem ht₂]
    omega
  have hxA : x∉insert r (H.S.erase s):=by
    rw [Finset.mem_insert,not_or]
    exact ⟨fun h=>hrH (h ▸ H.x_mem_verts),fun h=>H.x_notMem_S (Finset.mem_of_mem_erase h)⟩
  have hA₂ : A₂.card=H.S.card+1:=by
    simp only [A₂]
    rw [Finset.card_insert_of_notMem hxA,
      Finset.card_insert_of_notMem (fun h=>hrS (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hs]
    omega
  have hadj : ∀ u∈A₁,∀ w∈A₂,G.Adj w u:=by
    intro u hu w hw
    have huT:=Finset.mem_of_mem_erase hu
    simp only [A₂,Finset.mem_insert] at hw
    rcases hw with rfl|rfl|hw
    · exact hxT u huT
    · exact hrT u huT
    · exact hST w (Finset.mem_of_mem_erase hw) u huT
  have h:=qae9c (G:=G) (x:=x) (y:=y) (A:=A₁∪A₂) (B:=Bs) (p:=H.S.card) (n:=q - (H.S.card - 1)) (a:=2)
    (b:=a+2) (d:=2) (e:=d) hSc (by omega) (by omega) (Or.inr rfl) hd (fun j=>?_) hAB
  · exact (show H.S.card+(q - (H.S.card - 1)) - 1=q by omega) ▸ h
  obtain ⟨k,hk',hp⟩:=hP j
  have hkS:=Finset.mem_of_mem_erase hk'
  have hks : k≠s:=Finset.ne_of_mem_erase hk'
  have hkD : k∉D:=fun h=>Finset.disjoint_left.mp hdis h hkS
  refine ⟨k,?_,fun i=>?_⟩
  · have h1 : t₂∉insert k (insert s D):=by
      simp only [Finset.mem_insert,not_or]
      exact ⟨fun h=>ht₂S (h ▸ hkS),fun h=>ht₂S (h ▸ hs),ht₂D⟩
    have h2 : y∉insert t₂ (insert k (insert s D)):=by
      simp only [Finset.mem_insert,not_or]
      exact ⟨fun h=>H.y_notMem_T (h ▸ ht₂),fun h=>H.y_notMem_S (h ▸ hkS),
        fun h=>H.y_notMem_S (h ▸ hs),hyD⟩
    refine (((hp.concat (hST s hs t₂ ht₂) h1).concat (hy t₂ ht₂).symm h2).mono ?_).len
      (by ring)
    intro u hu
    simp only [Bs,Finset.mem_insert] at hu ⊢
    tauto
  · have hi:=i.isLt
    refine (qx5 i.val hadj (Finset.mem_insert_self x _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk'))
      (fun h=>H.x_notMem_S (h ▸ hkS)) (by omega) (by omega)).len (by ring)
end Cr
open Cr in
theorem qo0 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {z : Option V} {q : ℕ}
    (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G (univ\H.verts) y={y}) (hk : H.kind=.t3) :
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
  obtain ⟨t,ht⟩:=card_pos.mp (by omega : 0 < H.T.card)
  have hell:=qj7 H hfail (Rc0.refl (outside_mem.mpr H.y_notMem_verts)) ht (hyT t ht)
  rw [H.ell_t3 hk] at hell
  by_contra hno
  let B:=insert x (insert y H.S)
  have hB : B.card=H.S.card+2:=by
    change (insert x (insert y H.S)).card=_
    rw [card_insert_of_notMem (qa2' H.x_ne_y H.x_notMem_S),
      card_insert_of_notMem H.y_notMem_S]
  have hout : ∀ t∈H.T,∀ v,G.Adj t v→ v∉B→ v∉H.verts∧z=some v:=by
    intro u hu v huv hv
    have hvx : v≠x:=fun e=>hv (e ▸ mem_insert_self _ _)
    have hvy : v≠y:=fun e=>hv (e ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hvS : v∉H.S:=fun h=>hv (mem_insert_of_mem (mem_insert_of_mem h))
    have hvT : v∉H.T:=fun h=>hIT u hu v h huv
    have hvH : v∉H.verts:=fun h =>
      (Cc0.mem_verts.mp h).elim hvx (fun h=>h.elim hvS hvT)
    exact ⟨hvH,Classical.byContradiction fun hz =>
      hno ⟨u,hu,v,v,Rc0.refl (outside_mem.mpr hvH),huv.symm,hvy,hz⟩⟩
  have hlt : B.card < (G.neighborFinset t).card:=by
    rw [hB,card_neighborFinset_eq_degree]
    exact lt_of_le_of_lt hell (Nat.lt_of_succ_le (hdT t ht))
  obtain ⟨r,hr,hrB⟩:=exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hrH,hz⟩:=hout t ht r ((G.mem_neighborFinset _ _).mp hr) hrB
  have hry : r≠y:=fun h=>hrB (h ▸ mem_insert_of_mem (mem_insert_self _ _))
  have hrx : r≠x:=qa0 H.x_mem_verts hrH |>.symm
  have hBc : (insert r B).card=H.S.card+3:=by
    rw [card_insert_of_notMem hrB,hB]
  have heq : ∀ t∈H.T,G.neighborFinset t=insert r B:=by
    intro t ht
    apply eq_of_subset_of_card_le
    · intro v hv
      by_cases hvB : v∈B
      · exact mem_insert_of_mem hvB
      · have h:=(hout t ht v ((G.mem_neighborFinset _ _).mp hv) hvB).2
        exact mem_insert.mpr (Or.inl (Option.some.inj (h.symm.trans hz)))
    · rw [hBc,card_neighborFinset_eq_degree]
      have:=hdT t ht
      omega
  have hrT : ∀ t∈H.T,G.Adj r t:=fun t ht =>
    ((G.mem_neighborFinset t r).mp ((heq t ht).symm ▸ mem_insert_self _ _)).symm
  have hSpos : 0 < H.S.card:=by
    have hd:=hdT t ht
    rw [← card_neighborFinset_eq_degree,heq t ht,hBc] at hd
    have:=qb6 ih hHyp hq4 hfail
    omega
  have hrS : ∀ s∈H.S,¬ G.Adj r s:=by
    apply qt4 (hopt.1.rank_ge hk) hk hrH hry
    rw [filter_true_of_mem hrT]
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
      (by rw [card_insert_of_notMem hrSn];omega) hT2 hxT
      (hIS.insert hrS) hIT (qa9' hrT hST)
      (qa2' hrx.symm H.x_notMem_S) (qa2' hry.symm H.y_notMem_S) H.y_notMem_T
    have h:=hopt.1.ell_ge J hk.symm
    change (insert r H.S).card≤ H.ell at h
    rw [card_insert_of_notMem hrSn,H.ell_t3 hk] at h
    omega
  obtain ⟨s,hs⟩:=card_pos.mp hSpos
  have hsord : z≠some s:=fun h=>hrH (Option.some.inj (hz.symm.trans h) ▸ H.S_subset_verts hs)
  have hds:=hHyp.2.2.2 s (qa0 hs H.x_notMem_S)
    (qa0 hs H.y_notMem_S) hsord
  obtain ⟨v,hv,hvT⟩:=exists_mem_notMem_of_card_lt_card
    (s:=H.T) (t:=G.neighborFinset s) (by rw [card_neighborFinset_eq_degree];omega)
  have hsv:=(G.mem_neighborFinset _ _).mp hv
  have hvx : v≠x:=fun h=>(disjoint_left.mp H.disj hs)
    (hx ▸ (G.mem_neighborFinset x s).mpr (h ▸ hsv.symm))
  have hvy : v≠y:=fun h=>(disjoint_left.mp H.disj hs)
    (hy ▸ (G.mem_neighborFinset y s).mpr (h ▸ hsv.symm))
  have hvz : z≠some v:=fun h=>(disjoint_left.mp H.disj hs)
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
  have hrD : r∉D:=fun h=>hno ⟨t,ht,v,r,mem_compIn.mp h,hrT t ht,hvy,hvz⟩
  exact hfail (qag5g ih hHyp hq4 hK hk hell hTsmall hyT qk3 qe7
    hyD ⟨v,hvD,hvz⟩ hbound hrH hrD hry hrT hs hvD hsv.symm)
open Cr in
theorem qo1 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {z : Option V} {q : ℕ}
    (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    {H : Cc0 G x y} (hopt : Ioc0 G x y z H)
    (hC : ci0 G (univ\H.verts) y={y}) : ∃ t,Ft0 z H t:=by
  cases hk : H.kind
  · exact (qp9 ih hHyp hq4 hfail hopt hC hk).elim
  · exact (qp8 ih hHyp hq4 hfail hopt hC hk).elim
  · obtain ⟨t,ht,v,w,hvw,hwt,hvy,hvz⟩:=qo0 ih hHyp hq4 hfail hopt hC hk
    obtain ⟨hx,hy⟩:=(qb2 ih hHyp hq4 hfail hopt hC).2 (Or.inr hk)
    by_cases hT : 3≤ H.T.card
    · refine ⟨t,hk,hT,fun c hc=>?_,hx,hy,ht,v,w,hvw,hwt,hvy,hvz⟩
      have h : c∈ci0 G (univ\H.verts) y:=mem_compIn.mpr hc
      rwa [hC,mem_singleton] at h
    · obtain ⟨s₁,s₂,hs,hS⟩:=card_eq_two.mp (by have:=H.two_le_T;omega : H.T.card=2)
      rw [hS] at hx hy
      have hvH:=outside_mem.mp hvw.left_mem
      have h₁ : s₁∈H.T:=hS.symm ▸ mem_insert_self _ _
      have h₂ : s₂∈H.T:=hS.symm ▸ mem_insert_of_mem (mem_singleton_self _)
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
    | none=>core=base∧ci0 G (univ\base.verts) y≠{y}
    | some t=>Ifo0 base core t∧Ft0 z base t
  hK : Kc0 G 2
  C : Finset V
  hC_eq : C=ci0 G (univ\core.verts) y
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
end Wc0
namespace Cr
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} {z : Option V} {q : ℕ}
theorem working_of_optimal (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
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
      Nat.succ_le_of_lt (one_lt_card.mpr
        ⟨a,mem_filter.mpr ⟨haC,hay,haz⟩,b,mem_filter.mpr ⟨hbC,hby,hbz⟩,hab⟩)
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
      exact hC (eq_singleton_iff_unique_mem.mpr ⟨hy,h⟩)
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
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q) :
    Nonempty (Wc0 G x y z)∨Nonempty (Wc0 G y x z):=by
  rcases qu2 (qb7 ih hHyp hq4 hfail) hHyp.2.1.1
    (qb3 ih hHyp hq4 hfail) z with ⟨H,hH⟩|⟨H,hH⟩
  · exact Or.inl (Cr.working_of_optimal ih hHyp hq4 hfail hH)
  · obtain ⟨hh,hf⟩:=qm6 ih hHyp hq4 hfail
    exact Or.inr (Cr.working_of_optimal ih hh hq4 hf hH)
end DeanK5
end M10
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
    (mem_insert.mp (hsQ v hw)).resolve_right (disjoint_left.mp hAB (hsP v hv))
  exact ⟨P.append Q,hj.1,by rw [hj.2.1,hlP,hlQ,hij]⟩
theorem qa1 (W : Wc0 G x y z) {v : V} (hv : v∈W.C) :
    v∉W.core.verts :=
  (mem_sdiff.mp (qe7 (W.hC_eq ▸ hv))).2
theorem qc2 (W : Wc0 G x y z) : y∈W.C:=by
  rw [W.hC_eq]
  exact mem_compIn.mpr (Rc0.refl (mem_sdiff.mpr ⟨mem_univ _,W.core.y_notMem_verts⟩))
theorem linked (W : Wc0 G x y z) : Lk0 G W.C :=
  W.hC_eq.symm ▸ qk3
theorem qh9 (W : Wc0 G x y z) {v w : V} (hv : v∈W.C) (h : G.Adj v w) :
    w∈W.C∨w∈W.core.verts:=by
  rw [W.hC_eq] at hv ⊢
  exact (qo6 hv h).imp_right fun h=>by simpa using h
theorem mem_neighbors_in {C : Finset V} {u v : V} :
    v∈G.neighborFinset u∩C↔G.Adj u v∧v∈C:=by
  rw [mem_inter,mem_neighborFinset]
theorem qab6 (W : Wc0 G x y z) {v : V} (hv : v∈W.C) : v≠x :=
  (qa0 W.core.x_mem_verts (qa1 W hv)).symm
theorem qj4 (W : Wc0 G x y z) {v : V} (hv : v∈W.C) :
    G.degree v=(G.neighborFinset v∩W.C).card+(G.neighborFinset v∩W.core.verts).card:=by
  have hd : Disjoint (G.neighborFinset v∩W.C) (G.neighborFinset v∩W.core.verts) :=
    disjoint_left.mpr fun _ h h' =>
      qa1 W (mem_inter.mp h).2 (mem_inter.mp h').2
  have hu : (G.neighborFinset v∩W.C)∪(G.neighborFinset v∩W.core.verts) =
      G.neighborFinset v:=by
    ext w
    simp only [mem_union,mem_inter,mem_neighborFinset]
    exact ⟨fun h=>h.elim And.left And.left,
      fun h=>(qh9 W hv h).elim (fun hw=>Or.inl ⟨h,hw⟩) (fun hw=>Or.inr ⟨h,hw⟩)⟩
  rw [← card_neighborFinset_eq_degree,← card_union_of_disjoint hd,hu]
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
    ite_eq_right (mem_compl.mp (mem_of_mem_erase ha))
  have hedge (a : V) (ha : a∈D) (b : V) (hb : b∉D) (hbw : b≠w) (hab : G.Adj a b) :
      f a=f b∨(G ⊔ edge x s).Adj (f a) (f b):=by
    simp only [f,ite_eq_left ha,ite_eq_right hb]
    rcases (hout a ha b hab).resolve_left hb with rfl|rfl
    · exact Or.inl (ite_eq_right (Ne.symm hbw))
    · by_cases he : w=x
      · exact Or.inl (ite_eq_left he)
      · exact Or.inr (Or.inr (by simp [r,he,edge_adj,hxs]))
  have hreach:=(kConn_two_iff.mp hK).2 w u (by simp [ne_of_mem_erase hu]) v
    (by simp [ne_of_mem_erase hv])
  have hproj : Rc0 (G ⊔ edge x s) (Dᶜ.erase w) (f u) (f v):=by
    apply hreach.proj f
    · intro a ha b hb hab
      by_cases haD : a∈D <;> by_cases hbD : b∈D
      · exact Or.inl (by simp [f,haD,hbD])
      · exact hedge a haD b hbD (ne_of_mem_erase hb) hab
      · exact (hedge b hbD a haD (ne_of_mem_erase ha) hab.symm).elim
          (Or.inl ∘ Eq.symm) (Or.inr ∘ Adj.symm)
      · simpa [f,haD,hbD] using
          (Or.inr (Or.inl hab) : a=b∨(G ⊔ edge x s).Adj a b)
    · intro a ha
      by_cases haD : a∈D
      · simpa [f,haD] using hr
      · simp [f,haD,ne_of_mem_erase ha]
  rwa [houtside u hu,houtside v hv] at hproj
end Fa
open Fa Cb in
theorem qp5 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    (W : Wc0 G x y z) (hS : W.core.S.card=1) :
    ∃ v∈W.C,∃ t∈W.core.T,G.Adj v t:=by
  classical
  by_contra hT
  obtain ⟨s,hs⟩:=card_eq_one.mp hS
  have hsS : s∈W.core.S:=hs.symm ▸ mem_singleton_self s
  have hxs : x≠s:=fun e=>W.core.x_notMem_S (e ▸ hsS)
  have hsub : W.core.verts⊆W.Cᶜ:=fun v hv =>
    mem_compl.mpr fun hc=>qa1 W hc hv
  have hx:=hsub W.core.x_mem_verts
  have hs':=hsub (W.core.S_subset_verts hsS)
  have hout (v : V) (hv : v∈W.C) (w : V) (h : G.Adj v w) :
      w∈W.C∨w=x∨w=s:=by
    refine (qh9 W hv h).imp_right fun hw=>?_
    rw [Cc0.mem_verts,hs,mem_singleton] at hw
    exact hw.elim Or.inl fun hw=>Or.inr (hw.resolve_right fun ht=>hT ⟨v,hv,w,ht,h⟩)
  have hTc:=W.core.two_le_T
  have hTs : W.core.T⊆W.Cᶜ:=fun _ ht=>hsub (W.core.T_subset_verts ht)
  have hc : 2 < W.Cᶜ.card:=by
    have hle:=card_le_card (insert_subset hx hTs)
    rw [card_insert_of_notMem W.core.x_notMem_T] at hle
    omega
  have hsize:=card_lt_of_notMem (s:=W.Cᶜ) (notMem_compl.mpr (qc2 W))
  obtain ⟨t₁,ht₁,t₂,ht₂,hne⟩:=one_lt_card.mp (by omega : 1 < W.core.T.card)
  have ht (t : V) (ht : t∈W.core.T) : t≠x∧t≠s :=
    ⟨qa0 ht W.core.x_notMem_T,fun e=>disjoint_left.mp W.core.disj hsS (e ▸ ht)⟩
  have hwit : ∃ t∈W.Cᶜ,t≠x∧t≠s∧z≠some t:=by
    by_cases ht₁z : z=some t₁
    · exact ⟨t₂,hTs ht₂,(ht _ ht₂).1,(ht _ ht₂).2,
        fun e=>hne (Option.some.inj (ht₁z.symm.trans e))⟩
    · exact ⟨t₁,hTs ht₁,(ht _ ht₁).1,(ht _ ht₁).2,ht₁z⟩
  have hA:=induce_call (ih.toAt hq4) W.Cᶜ hx hs' z hHyp.1
    (qy3 W.hK hxs hx hs' hc hout) (by omega) (fun u hu hux hus huz =>
      ⟨hHyp.2.2.2 u hux (qa0 (qc2 W) (mem_compl.mp hu)).symm huz,
        fun w huw=>mem_compl.mpr fun hw =>
          ((hout w hw u huw.symm).resolve_left (mem_compl.mp hu)).elim hux hus⟩) hwit
  obtain ⟨c,hc,d,hd,hdx,hcd⟩:=qr3 W.hK (qc2 W)
    (qa1 W · (W.core.T_subset_verts ht₁))
    (fun e=>qa1 W (qc2 W) (e ▸ W.core.x_mem_verts))
    (ht _ ht₁).1
  have hds:=((hout c hc d hcd).resolve_left hd).resolve_left hdx
  subst d
  obtain ⟨n,hP⟩:=qt2 W hc (qc2 W)
  obtain ⟨Q,hQ,-,hQs⟩:=hP.cons hcd.symm (mem_compl.mp hs')
  exact hfail (qr4 hA Q hQ fun v hv hv' =>
    (mem_insert.mp (hQs v hv)).resolve_right (mem_compl.mp hv'))
namespace Fa
omit [Fintype V] [DecidableRel G.Adj] in
theorem qaf0 (H : Cc0 G x y) :
    ∃ a d : ℕ,1≤ a∧(d=1∨d=2) ∧
      ∀ t∈H.T,∀ i : Fin (H.ell+1),Pi0 G H.verts x t (a+i.val*d):=by
  cases hk : H.kind
  · refine ⟨1,1,le_rfl,Or.inl rfl,fun t ht i=>qx1 H hk ht _ ?_⟩
    exact mem_Icc.mpr ⟨by omega,by have:=i.isLt;omega⟩
  · refine ⟨2,1,by omega,Or.inl rfl,fun t ht i=>ql6 H hk ht _ ?_⟩
    exact mem_Icc.mpr ⟨by omega,by have:=i.isLt;omega⟩
  · exact ⟨1,2,le_rfl,Or.inr rfl,fun t ht i=>(ql5 H hk ht i).len (by ring)⟩
omit [Fintype V] [DecidableRel G.Adj] in
theorem qaf1 (H : Cc0 G x y) :
    ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
      ∀ s∈H.S,∀ i : Fin H.ell,Pi0 G H.verts x s (a+i.val*d):=by
  cases hk : H.kind
  · refine ⟨2,1,le_rfl,Or.inl rfl,fun s hs _=>?_⟩
    rw [(H.shape1 hk).1] at hs
    exact (notMem_empty s hs).elim
  · refine ⟨3,1,by omega,Or.inl rfl,fun s hs i=>qh8 H hk hs _ ?_⟩
    exact mem_insert_of_mem (mem_Icc.mpr ⟨by omega,by have:=i.isLt;omega⟩)
  · obtain ⟨t,ht⟩:=card_pos.mp (by have:=H.two_le_T;omega : 0 < H.T.card)
    exact ⟨2,2,le_rfl,Or.inr rfl,fun s hs i =>
      ((qr0 H hk hs ht i).mono (erase_subset _ _)).len (by ring)⟩
theorem qag4 (W : Wc0 G x y z) {n b e : ℕ} (hn : 1≤ n) (hb : 1≤ b)
    (he : e=1∨e=2)
    (h : ∀ j : Fin n,∃ t∈W.core.T,Pi0 G (insert t W.C) t y (b+j.val*e)) :
    Adm0 G x y (W.core.ell+1+n - 1):=by
  obtain ⟨a,d,ha,hd,hP⟩:=qaf0 W.core
  exact qae9 (by omega) hn (by omega) hd he
    (fun j=>(h j).imp fun t ⟨ht,hQ⟩=>⟨hQ,hP t ht⟩)
    (disjoint_left.mpr fun _ hv hc=>qa1 W hc hv)
theorem qal6 (W : Wc0 G x y z) {n b e : ℕ} (hn : 1≤ n) (hp : 1≤ W.core.ell)
    (he : e=1∨e=2)
    (h : ∀ j : Fin n,∃ s∈W.core.S,Pi0 G (insert s W.C) s y (b+j.val*e)) :
    Adm0 G x y (W.core.ell+n - 1):=by
  obtain ⟨a,d,ha,hd,hP⟩:=qaf1 W.core
  exact qae9 hp hn (by omega) hd he
    (fun j=>(h j).imp fun s ⟨hs,hQ⟩=>⟨hQ,hP s hs⟩)
    (disjoint_left.mpr fun _ hv hc=>qa1 W hc hv)
theorem qac2 (W : Wc0 G x y z) {t : V} (ht : W.isFlat=some t) :
    Ifo0 W.base W.core t∧Ft0 z W.base t:=by
  simpa only [ht] using W.h_mode
theorem qaq8 (W : Wc0 G x y z) {t : V} (ht : W.isFlat=some t) :
    G.neighborFinset y∩W.C={t}:=by
  obtain ⟨hf,htr⟩:=qac2 W ht
  have hNy:=htr.2.2.2.2.1
  ext v
  rw [mem_inter,mem_singleton,hNy]
  constructor
  · rintro ⟨hv,hvC⟩
    by_contra hne
    apply qa1 W hvC
    exact W.core.T_subset_verts (hf.2.2.2.1.symm ▸ mem_erase.mpr ⟨hne,hv⟩)
  · rintro rfl
    have hyt : G.Adj y v:=(mem_neighborFinset _ _ _).mp (hNy.symm ▸ hf.2.1)
    exact ⟨hf.2.1,W.hC_eq.symm ▸ mem_compIn.mpr (Rc0.adj
      (by simp [W.core.y_notMem_verts]) (by simp [hf.t₀_notMem]) hyt)⟩
theorem qap2 (W : Wc0 G x y z) {t s : V} (ht : W.isFlat=some t)
    (hs : s∈W.base.S) (hS : W.core.S=W.base.S.erase s) :
    3≤ (G.neighborFinset t∩W.C).card:=by
  obtain ⟨hf,htr⟩:=qac2 W ht
  have hyt:=mem_neighbors_in.mp
    ((qaq8 W ht).symm ▸ mem_singleton_self t)
  have hts:=(W.base.shape3 hf.1).2.2.2.2.2 s hs t hf.2.1
  have hsH : s∉W.core.verts:=by
    rw [Cc0.mem_verts,hS]
    exact fun h=>h.elim (qa0 hs W.base.x_notMem_S) fun h =>
      h.elim (notMem_erase _ _) (fun h=>disjoint_left.mp W.base.disj hs (hf.T_subset h))
  obtain ⟨d,d₀,hD,hd₀,hdy,-⟩:=htr.2.2.2.2.2.2
  have hd₀H : d₀∉W.base.verts:=mem_compl.mp hD.right_mem
  have hd₀y : d₀≠y:=fun e=>hdy (htr.2.2.1 d (e ▸ hD.symm))
  have hin (v : V) (hv : G.Adj t v) (hvH : v∉W.core.verts) :
      v∈G.neighborFinset t∩W.C :=
    mem_neighbors_in.mpr ⟨hv,(qh9 W hyt.2 hv).resolve_right hvH⟩
  have hy:=hin y hyt.1.symm W.core.y_notMem_verts
  have hsub : ({y,s,d₀} : Finset V)⊆G.neighborFinset t∩W.C :=
    insert_subset hy (insert_subset (hin s hts.symm hsH)
      (singleton_subset_iff.mpr (hin d₀ hd₀.symm (fun h=>hd₀H (hf.verts_subset h)))))
  have hcard:=card_le_card hsub
  have hsd : s≠d₀:=qa0 (W.base.S_subset_verts hs) hd₀H
  rw [card_insert_of_notMem (qf5
    (qa0 hs W.base.y_notMem_S).symm hd₀y.symm),card_pair hsd] at hcard
  exact hcard
theorem qy9 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    (W : Wc0 G x y z) {b zv : V} (hz : z=some zv) (hzC : zv∈W.C) (hzy : zv≠y)
    (hleaf : G.neighborFinset zv∩W.C={b})
    (hT : ∀ t∈W.core.T,¬ G.Adj zv t) : ∃ s∈W.core.S,G.Adj zv s:=by
  have hzx:=qab6 W hzC
  obtain ⟨v,hv,hvb⟩:=Cb.exists_adj_ne W.hK zv b
  have hv' : v∉W.C:=fun hvC=>hvb (mem_singleton.mp (hleaf ▸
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
  have hzb:=(mem_neighbors_in.mp (hleaf.symm ▸ mem_singleton_self b)).1
  have hzm:=mem_neighbors_in.mpr ⟨hzb.symm,hzC⟩
  obtain ⟨c,hc,hcz⟩:=exists_mem_ne (by omega : 1 < (G.neighborFinset b∩W.C).card) zv
  have he:=eq_of_subset_of_card_le
    (insert_subset hzm (singleton_subset_iff.mpr hc))
    (by rw [hb2,card_pair hcz.symm])
  obtain ⟨hbc,hcC⟩:=mem_neighbors_in.mp hc
  obtain ⟨n,P,hP,hl,hPs⟩:=qt2 W hcC (qc2 W)
  have hav (a : V) (ha : a∈P.support) : a∉({b,zv} : Finset V) :=
    qv1 (by simp [hbc.ne.symm,hcz]) (by simp [hby.symm,hzy.symm])
      (fun u hu w hw huw=>by
        rcases mem_insert.mp hu with rfl|hu
        · have hw':=mem_insert.mp (he.symm ▸ mem_neighbors_in.mpr ⟨huw,hw⟩)
          exact hw'.elim (fun e=>Or.inl (by simp [e])) (fun e=>Or.inr (mem_singleton.mp e))
        · rw [mem_singleton.mp hu] at huw
          have e:=mem_singleton.mp (hleaf ▸ mem_neighbors_in.mpr ⟨huw,hw⟩)
          exact Or.inl (by simp [e])) hP hPs a ha
  exact ⟨c,hcC,n,hzb.symm,hbc,hcz,he.symm,P,hP,hl,
    fun a ha=>by simpa [and_assoc] using And.intro (hav a ha) (hPs a ha)⟩
theorem qk8 (W : Wc0 G x y z) {b : V}
    (h : ∀ v∈W.C,v=y∨v=b∨z=some v) :
    (W.C.filter (fun v=>v≠y∧z≠some v)).card≤ 1:=by
  simpa using (card_le_card (t:={b}) fun v hv=>by
    obtain ⟨hvC,hvy,hvz⟩:=mem_filter.mp hv
    exact mem_singleton.mpr ((h v hvC).resolve_left hvy |>.resolve_right hvz) :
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
  have hyb:=(mem_neighbors_in.mp (hy.symm ▸ mem_singleton_self b)).1
  have hc : c=y:=by
    have h:=mem_insert.mp (hpair ▸ mem_neighbors_in.mpr ⟨hyb.symm,qc2 W⟩)
    exact (mem_singleton.mp (h.resolve_left hzy.symm)).symm
  subst c
  have hsub : W.C⊆{y,b,zv}:=by
    intro v hv
    obtain ⟨P,hP⟩:=linked W y (qc2 W) v hv
    refine qb9 (D:=fun w=>w∉W.C) (fun a ha w haw=>?_)
      P (mem_insert_self _ _) (fun a ha h=>h (hP a ha)) v P.end_mem_support
    by_cases hw : w∈W.C
    · left
      have h:=mem_neighbors_in.mpr ⟨haw,hw⟩
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl <;>
        simp_all only [mem_insert,mem_singleton] <;> tauto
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
        mem_erase.mpr ⟨fun e=>hbflat (e ▸ hc),hb⟩)
  have hh:=(ql7 W.hopt.1 hbB hby).1
  have hsub : insert c (G.neighborFinset b∩W.core.verts)⊆G.neighborFinset b∩W.base.verts :=
    insert_subset (mem_neighbors_in.mpr ⟨hbc,hcB⟩)
      (fun _ h=>mem_inter.mpr ⟨(mem_inter.mp h).1,hf.verts_subset (mem_inter.mp h).2⟩)
  have hcard:=card_le_card hsub
  rw [card_insert_of_notMem (fun h=>hf.t₀_notMem (mem_inter.mp h).2),he] at hcard
  rw [W.base.ell_t3 hf.1,← hS,← W.core.ell_t3 hf.2.2.1] at hh
  omega
end Fa
open Fa in
theorem qh2 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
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
  have hPC:=hP.mono ((erase_subset _ _).trans (erase_subset _ _))
  have hB:=hP.cons hbc (notMem_erase _ _)
  have hBC:=hB.mono (insert_subset hbC ((erase_subset _ _).trans (erase_subset _ _)))
  have hZC:=((hB.cons hbz.symm (by simp [hbz.ne.symm])).mono
    (insert_subset hzC (insert_subset hbC
      ((erase_subset _ _).trans (erase_subset _ _))))).len (by omega : n+1+1=n+2)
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
      have hc:=card_le_card (s:=G.neighborFinset b∩W.core.verts) (t:={x})
        (fun v hv=>by
          obtain ⟨hv,hvH⟩:=mem_inter.mp hv
          have ha:=(mem_neighborFinset _ _ _).mp hv
          exact mem_singleton.mpr ((Cc0.mem_verts.mp hvH).resolve_right fun h =>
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
    simpa using (card_le_card (t:={y}) fun v hv=>by
      obtain ⟨hv,hvC⟩:=mem_inter.mp hv
      have hm : v=y∨v=b:=by simpa using hsub hvC
      exact mem_singleton.mpr (hm.resolve_right (mem_neighborFinset G b v |>.mp hv |>.ne.symm)))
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
    simp only [he,mem_inter,mem_neighborFinset,mem_insert,mem_singleton]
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
    (mem_insert_of_mem (mem_Icc.mpr ⟨by omega,le_rfl⟩))
  have hQ':=((hQ.concat hzs.symm hZ).concat hbz.symm (by simp [hbz.ne,hB])).concat hby
    (by simp [hby.ne.symm,hzy.symm,hy])
  refine hfail ⟨4,1,by omega,Or.inl rfl,fun i=>?_⟩
  have hi:=i.isLt
  by_cases h : i.val≤ W.core.ell
  · have hp:=ql6 W.core hk ht (2+i.val) (mem_Icc.mpr ⟨by omega,by omega⟩)
    obtain ⟨P,hP,hl,_⟩:=(hp.concat hbt.symm hB).concat hby (by simp [hby.ne.symm,hy])
    exact ⟨P,hP,by omega⟩
  · obtain ⟨P,hP,hl,_⟩:=hQ'
    exact ⟨P,hP,by omega⟩
end Fa
open Fa in
theorem qg0 (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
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
      (by rw [hpair,card_pair hzy])
  have hcy : c=y:=by
    have hm : c∈({zv,y} : Finset V):=hpair ▸ hc.symm ▸ mem_insert_of_mem
      (mem_singleton_self c)
    simpa [hcz] using hm
  subst c
  have hk : W.core.kind=.t3:=by
    cases hk : W.core.kind
    · rw [(W.core.shape1 hk).1] at hs
      exact (notMem_empty _ hs).elim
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
      · exact mem_insert_self _ _
      · exact (hyz (Option.some.inj (hvz.symm.trans hz) ▸ hyv)).elim
    · rcases Cc0.mem_verts.mp hH with rfl|hs|ht
      · exact (hxy hyv.symm).elim
      · exact mem_insert_of_mem hs
      · exact (hnc v ht hyv).elim
  have hTy : G.degree y≤ W.core.ell+1:=by
    have h:=card_le_card hNy
    rw [card_neighborFinset_eq_degree,card_insert_of_notMem
      (fun h=>qa1 W hw (W.core.S_subset_verts h)),← W.core.ell_t3 hk] at h
    omega
  have hTx : W.core.T⊆G.neighborFinset x:=fun t ht =>
    (mem_neighborFinset _ _ _).mpr ((W.core.shape3 hk).2.2.1 t ht)
  have hcard:=card_le_card hTx
  rw [card_neighborFinset_eq_degree] at hcard
  have hCT:=(W.core.shape3 hk).1
  rw [← W.core.ell_t3 hk] at hCT
  have hNx:=eq_of_subset_of_card_le hTx (by rw [card_neighborFinset_eq_degree];omega)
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
    (hHyp : Ch0 G x y z q) (hq4 : True) (hfail : ¬ Adm0 G x y q)
    (W : Wc0 G x y z) : 2≤ (W.C.filter (fun v=>v≠y∧z≠some v)).card:=by
  classical
  by_contra h
  obtain ⟨b,hb,hby,hbz⟩:=W.hC_nontriv
  have huniq (v : V) (hv : v∈W.C) : v=y∨v=b∨z=some v:=by
    by_contra! hn
    have h2 : 1 < (W.C.filter (fun v=>v≠y∧z≠some v)).card :=
      one_lt_card.mpr ⟨v,mem_filter.mpr ⟨hv,hn.1,hn.2.2⟩,
      b,mem_filter.mpr ⟨hb,hby,hbz⟩,hn.2.1⟩
    omega
  by_cases hz : ∃ zv∈W.C,z=some zv
  · obtain ⟨zv,hzC,hz⟩:=hz
    apply qg0 ih hHyp hq4 hfail W
    refine ⟨b,zv,hz,Finset.Subset.antisymm (fun v hv=>?_)
      (insert_subset (qc2 W) (insert_subset hb (singleton_subset_iff.mpr hzC)))⟩
    rcases huniq v hv with rfl|rfl|e
    · simp
    · simp
    · simp [Option.some.inj (e.symm.trans hz)]
  · apply qal9 hHyp hfail (Nat.le_of_succ_le (qb6 ih hHyp hq4 hfail)) W hby hbz hb
    intro v hv
    simpa using (huniq v hv).imp_right (fun h=>h.resolve_right (fun e=>hz ⟨v,hv,e⟩))
end DeanK5
end M11

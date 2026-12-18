import Conjectures.ArxivProblems.DeanFive.Part5

/-
Copyright 2026 AkiRA-COM-FP and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
Original proof https://github.com/lefttosolve2/open-math-agents/blob/fe4bee13eff805303eeb4f012289d67b732cf65b/proofs/Arxiv.2605.02731.dean_conjecture.variants.five.lean
Original contribution https://github.com/lefttosolve2/open-math-agents/pull/4803
Adapted for the frozen Dean k=5 statement and Mathlib 4.36.
The proof was split into modules. The cycle-length definition is included locally.
-/

section M6
namespace DeanK5
open SimpleGraph
variable {V : Type} {B : SimpleGraph V}
structure Ep0 (B : SimpleGraph V) (x y : V) (S : Set V) where
  walk : B.Walk x y
  isPath : walk.IsPath
  inside : ∀ v∈walk.support,v∈S
def qt9 {X : Finset V} {x y : (X : Set V)}
    (p : (B.induce (X : Set V)).Walk x y) (hp : p.IsPath) :
    Ep0 B x.val y.val (X : Set V) where
  walk:=p.map (Embedding.induce (X : Set V)).toHom
  isPath:=qb8 _ (Embedding.induce (G:=B) (X : Set V)).injective hp
  inside:=by
    intro v hv
    change v∈(p.map (Embedding.induce (G:=B) (X : Set V)).toHom).support at hv
    rw [Walk.support_map,List.mem_map] at hv
    obtain ⟨w,-,rfl⟩:=hv
    exact w.property
def Ep0.attach {x y u v : V} {S : Set V} (P : Ep0 B x y S)
    (hu : B.Adj u x) (hv : B.Adj y v) (huS : u∉S) (hvS : v∉S) (hne : u≠v) :
    Ep0 B u v (insert u (insert v S)) where
  walk:=(Walk.cons hu P.walk).concat hv
  isPath:=by
    refine (qn6
      (qf0 hu P.isPath (fun h=>huS (P.inside _ h))).1 hv ?_).1
    simp only [Walk.support_cons,List.mem_cons,not_or]
    exact ⟨hne.symm,fun h=>hvS (P.inside _ h)⟩
  inside:=by
    intro z hz
    simp only [Walk.support_concat,Walk.support_cons,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hz
    exact hz.elim (fun h=>h.elim Or.inl (fun h=>Or.inr (Or.inr (P.inside _ h))))
      (fun h=>Or.inr (Or.inl h))
theorem qw7 (hB : Nf0 B) {a b c d : V} {S T L R : Set V}
    (A : AdmH B a b 3 S) (C : AdmH B c d 3 T)
    (P : Ep0 B a c L) (Q : Ep0 B d b R)
    (hST : ∀ z∈S,z∈T→ z=a∨z=b)
    (hSL : ∀ z∈S,z∈L→ z=a) (hSR : ∀ z∈S,z∈R→ z=b)
    (hLT : ∀ z∈L,z∈T→ z=c) (hRT : ∀ z∈R,z∈T→ z=d)
    (hLR : Disjoint L R) : False:=by
  obtain ⟨s,ds,hs,hds,A⟩:=A
  obtain ⟨t,dt,ht,hdt,C⟩:=C
  choose p hp hlp hsp using A
  choose q hq hlq hsq using C
  have h₁ (j : Fin 3) : (P.walk.append (q j)).IsPath :=
    (qa3 P.isPath (hq j)
      (fun z hz hw=>hLT z (P.inside z hz) (hsq j z hw))).1
  have h₂ (j : Fin 3) : ((P.walk.append (q j)).append Q.walk).IsPath:=by
    refine (qa3 (h₁ j) Q.isPath fun z hz hw=>?_).1
    rcases (Walk.mem_support_append_iff _ _).mp hz with hz|hz
    · exact (Set.disjoint_left.mp hLR (P.inside z hz) (Q.inside z hw)).elim
    · exact hRT z (Q.inside z hw) (hsq j z hz)
  refine qe0 hB (a₁:=s) (a₂:=t)
    (b:=P.walk.length+Q.walk.length)
    (by decide) (by decide) (by decide) hds hdt p
    (fun j=>(P.walk.append (q j)).append Q.walk)
    (fun i=>⟨hp i,hlp i⟩)
    (fun j=>⟨h₂ j,by simp only [Walk.length_append,hlq];omega⟩) ?_ ?_
  · intro i j z hz hw
    simp only [Walk.mem_support_append_iff] at hw
    rcases hw with (hw|hw)|hw
    · exact Or.inl (hSL z (hsp i z hz) (P.inside z hw))
    · exact hST z (hsp i z hz) (hsq j z hw)
    · exact Or.inr (hSR z (hsp i z hz) (Q.inside z hw))
  · intro i j
    simp only [Walk.length_append,hlp,hlq]
    omega
def qc1 (X : Finset V) (Y : Finset (X : Set V)) : Finset V :=
  Y.map ⟨Subtype.val,Subtype.val_injective⟩
theorem extImage_mem {X : Finset V} {Y : Finset (X : Set V)} {v : V} :
    v∈qc1 X Y↔∃ hv : v∈X,(⟨v,hv⟩ : (X : Set V))∈Y:=by
  simp only [qc1,Finset.mem_map,Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨⟨w,hw⟩,hy,e⟩=>e ▸ ⟨hw,hy⟩,fun ⟨hv,hy⟩=>⟨⟨v,hv⟩,hy,rfl⟩⟩
theorem qq5 {X : Finset V} {Y : Finset (X : Set V)} :
    qc1 X Y⊆X:=fun _ h=>(extImage_mem.mp h).choose
theorem extImage_coe {X : Finset V} {Y : Finset (X : Set V)} {v : (X : Set V)} :
    v.val∈qc1 X Y↔v∈Y :=
  ⟨fun h=>(extImage_mem.mp h).choose_spec,fun h=>extImage_mem.mpr ⟨v.property,h⟩⟩
def qac4 (X : Finset V) (Y : Finset (X : Set V)) :
    (B.induce (X : Set V)).induce (Y : Set (X : Set V)) ≃g B.induce (qc1 X Y : Set V) where
  toEquiv :=
    { toFun:=fun v=>⟨v.val.val,extImage_coe.mpr v.property⟩
      invFun:=fun v=>⟨⟨v.val,qq5 v.property⟩,extImage_coe.mp v.property⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
  map_rel_iff':=Iff.rfl
theorem qo8 [DecidableEq V] [DecidableRel B.Adj] {U : Finset V}
    (S : Finset (U : Set V)) (v : (U : Set V)) :
    ((B.induce (U : Set V)).neighborFinset v∩S).card =
      ((qc1 U S).filter (B.Adj v.val)).card:=by
  rw [← Finset.card_map (f:=(⟨Subtype.val,Subtype.val_injective⟩ : (U : Set V) ↪ V))]
  congr 1
  ext w
  simp only [Finset.mem_map,Finset.mem_inter,mem_neighborFinset,Finset.mem_filter,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨z,⟨hz,hS⟩,rfl⟩
    exact ⟨extImage_coe.mpr hS,hz⟩
  · rintro ⟨hw,hadj⟩
    obtain ⟨hU,hS⟩:=extImage_mem.mp hw
    exact ⟨⟨w,hU⟩,⟨hadj,hS⟩,rfl⟩
def qaf9 {K : Finset V} {a b : (K : Set V)}
    (p : (B.induce (K : Set V)).Walk a b) (hp : p.IsPath) :
    Ep0 B a.val b.val {z|∃ w∈p.support,w.val=z} where
  walk:=(qt9 p hp).walk
  isPath:=(qt9 p hp).isPath
  inside:=by
    intro z hz
    have hw : (qt9 p hp).walk.support=p.support.map Subtype.val :=
      Walk.support_map (Embedding.induce (G:=B) (K : Set V)).toHom p
    exact List.mem_map.mp (hw ▸ hz)
def Ep0.reverse {a b : V} {S : Set V} (P : Ep0 B a b S) : Ep0 B b a S :=
  ⟨P.walk.reverse,P.isPath.reverse,fun z hz =>
    P.inside z (by simpa only [Walk.support_reverse,List.mem_reverse] using hz)⟩
section Host
variable [Fintype V] [DecidableEq V] [DecidableRel B.Adj]
omit [Fintype V] in
theorem qs7 {U K : Finset V} (hK : K⊆U) (v : V) :
    (U.filter (B.Adj v)).card =
      (K.filter (B.Adj v)).card+((U\K).filter (B.Adj v)).card:=by
  calc
    _=(((U\K)∪K).filter (B.Adj v)).card:=by rw [Finset.sdiff_union_of_subset hK]
    _=_:=by
      rw [Finset.filter_union,Finset.card_union_of_disjoint,Nat.add_comm]
      exact Finset.disjoint_left.mpr fun z hw hz =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2 (Finset.mem_filter.mp hz).1
theorem qk6 (h : H40 B) {K X : Finset V} (hK : K⊆h.U)
    {v : V} (hv : v∈h.U\K) (hkv : (K.filter (B.Adj v)).card≤ 1)
    (hcl : ∀ w∈h.U\K,B.Adj v w→ w∈X) :
    3≤ (X.filter (B.Adj v)).card ∧
      (v∉qc1 h.U h.D→ 4≤ (X.filter (B.Adj v)).card):=by
  have hvU:=(Finset.mem_sdiff.mp hv).1
  have hsplit:=qs7 (B:=B) hK v
  have hle : ((h.U\K).filter (B.Adj v)).card≤ (X.filter (B.Adj v)).card :=
    Finset.card_le_card fun w hw =>
      let ⟨hwW,hadj⟩:=Finset.mem_filter.mp hw
      Finset.mem_filter.mpr ⟨hcl w hwW hadj,hadj⟩
  have hd:=h.hdeg4 ⟨v,hvU⟩
  rw [qa5] at hd
  change 4≤ (h.U.filter (B.Adj v)).card at hd
  refine ⟨by omega,fun hD=>?_⟩
  have hd':=h.hdeg5_off_D ⟨v,hvU⟩ (fun hm=>hD (extImage_coe.mpr hm))
  rw [qa5] at hd'
  change 5≤ (h.U.filter (B.Adj v)).card at hd'
  omega
def qh1 (h : H40 B) (X : Finset V) (a b : V) : Finset V :=
  ((X∩qc1 h.U h.D).erase a).erase b
theorem qd9 (h : H40 B) {X : Finset V} {a b v : V} :
    v∈qh1 h X a b↔v∈X∧v≠a∧v≠b∧v∈qc1 h.U h.D:=by
  simp only [qh1,Finset.mem_erase,Finset.mem_inter]
  tauto
omit [Fintype V] [DecidableEq V] [DecidableRel B.Adj] in
theorem qap4 {X : Finset V} (hX : Kc0 (B.induce (X : Set V)) 2)
    {a b : V} (ha : a∈X) (hb : b∈X) (hab : a≠b) :
    Rt0 (B.induce (X : Set V)) ⟨a,ha⟩ ⟨b,hb⟩ :=
  ⟨fun e=>hab (congrArg Subtype.val e),hX.1,fun S hS =>
    (hX.2 S hS).mono (fun _ _ ha=>Or.inl ha)⟩
theorem qn7 (coy : COY4) (h : H40 B) {X : Finset V} (hX : X⊆h.U)
    {a b : V} (ha : a∈X) (hb : b∈X) (hab : a≠b)
    (h2 : Kc0 (B.induce (X : Set V)) 2)
    (hd : ∀ v∈X,v≠a→ v≠b→ 3≤ (X.filter (B.Adj v)).card ∧
      (v∉qc1 h.U h.D→ 4≤ (X.filter (B.Adj v)).card)) :
    AdmH B a b 3 ((X : Set V)∪{v|2≤ (qh1 h X a b).card∧h.c=some v}) :=
  h.restore_on_sub coy hX ha hb (qap4 h2 ha hb hab)
    (fun _ hv=>let hm:=(qd9 h).mp hv;⟨hm.1,hm.2.1,hm.2.2.1⟩)
    (fun _ _ hvZ=>extImage_coe.mp ((qd9 h).mp hvZ).2.2.2)
    (fun v hv hva hvb=>(hd v hv hva hvb).1)
    (fun v hv hva hvb hvZ =>
      (hd v hv hva hvb).2 fun hvD=>hvZ ((qd9 h).mpr ⟨hv,hva,hvb,hvD⟩))
theorem qw8 (coy : COY4) (h : H40 B) {X Z : Finset V} (hX : X⊆h.U)
    {b : V} (hb : b∈X) (h2 : Kc0 (B.induce (X : Set V)) 2)
    (hZ : 2≤ Z.card) (hZD : ∀ z∈Z,z∈X∧z∈qc1 h.U h.D)
    (hd : ∀ v∈X,v≠b→ 3≤ (X.filter (B.Adj v)).card ∧
      (v∉qc1 h.U h.D→ 4≤ (X.filter (B.Adj v)).card)) :
    ∃ cv,h.c=some cv∧AdmH B cv b 3 (insert cv (X : Set V)):=by
  classical
  obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0 < Z.card)
  obtain ⟨cv,hcv,-⟩:=h.hD_adj ⟨z,hX (hZD z hz).1⟩
    (extImage_coe.mp (hZD z hz).2)
  let A : Finset (X : Set V):=Finset.univ.filter fun v=>v.val∈qc1 h.U h.D
  have hA : Z.card≤ A.card:=by
    rw [← Finset.card_map (f:=(⟨Subtype.val,Subtype.val_injective⟩ : (X : Set V) ↪ V))]
    refine Finset.card_le_card fun v hv=>?_
    obtain ⟨hvX,hvD⟩:=hZD v hv
    exact Finset.mem_map.mpr ⟨⟨v,hvX⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hvD⟩,rfl⟩
  have h2':=qm5 (Z:=A) h2 (hZ.trans hA)
  let b' : (X : Set V):=⟨b,hb⟩
  obtain ⟨w,hw,-⟩:=qf8 h2.1 b' b'
  have hr : Rt0 (av0 (B.induce (X : Set V)) A) none (some b') :=
    ⟨by simp,h2'.1,fun S hS=>(h2'.2 S hS).mono (fun _ _ ha=>Or.inl ha)⟩
  have hP:=coy _ _ none (some b') none 3 (by decide) (by decide) hr
    ⟨some w,by simp,by simpa using hw,by simp⟩
  have hP' : Adm0 (av0 (B.induce (X : Set V)) A) none (some b') 3:=by
    refine hP ?_
    rintro (_|v) hv hvb _
    · exact (hv rfl).elim
    · have hvb' : v.val≠b:=fun e=>hvb (congrArg some (Subtype.ext e))
      have hdv:=hd v.val v.property hvb'
      rw [qi2,qa5]
      split_ifs with hmem
      · omega
      · exact hdv.2 fun hD=>hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hD⟩)
  let f : av0 (B.induce (X : Set V)) A →g B :=
    ⟨fun o=>o.elim cv Subtype.val,by
      rintro (_|u) (_|v) hv
      · exact (adjoin_not_adj_none hv).elim
      · obtain ⟨cv',hc',ha⟩:=h.hD_adj ⟨v.val,hX v.property⟩
          (extImage_coe.mp (Finset.mem_filter.mp hv).2)
        exact (Option.some_injective _ (hc'.symm.trans hcv)) ▸ ha
      · obtain ⟨cv',hc',ha⟩:=h.hD_adj ⟨u.val,hX u.property⟩
          (extImage_coe.mp (Finset.mem_filter.mp hv).2)
        exact (Option.some_injective _ (hc'.symm.trans hcv)) ▸ ha.symm
      · exact hv⟩
  have hcvX : cv∉X:=fun hm=>h.hc_not_mem cv hcv (hX hm)
  have hf : Function.Injective f:=by
    rintro (_|u) (_|v) e
    · rfl
    · exact (hcvX ((show cv=v.val from e).symm ▸ v.property)).elim
    · exact (hcvX ((show u.val=cv from e) ▸ u.property)).elim
    · exact congrArg some (Subtype.ext e)
  refine ⟨cv,hcv,(qx7 f hf hP').mono ?_⟩
  rintro _ ⟨_|v,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr v.property
private noncomputable def extNeighbors (B : SimpleGraph V) (K X : Finset V) : Finset V:=by
  classical
  exact K.filter fun y=>∃ x∈X,B.Adj y x
omit [Fintype V] [DecidableEq V] [DecidableRel B.Adj] in
theorem extNeighbors_mem {K X : Finset V} {y : V} :
    y∈extNeighbors B K X↔y∈K∧∃ x∈X,B.Adj y x:=by
  classical
  exact Finset.mem_filter
theorem qar0 (h : H40 B) {K X T : Finset V}
    (hX : X⊆h.U\K) (hne : X.Nonempty) (hXT : Disjoint X T)
    (hcl : ∀ x∈X,∀ v∈h.U\K,B.Adj x v→ v∈X∨v∈T)
    {y : V} (hy : y∈h.U) (hyX : y∉X) (hyT : y∉T)
    (hyN : y∉extNeighbors B K X) : 4≤ (T∪extNeighbors B K X).card:=by
  by_contra! hcard
  obtain ⟨x,hx⟩:=hne
  have hsub : X⊆h.U\(T∪extNeighbors B K X):=by
    intro v hv
    have hvW:=Finset.mem_sdiff.mp (hX hv)
    exact Finset.mem_sdiff.mpr ⟨hvW.1,fun hm =>
      (Finset.mem_union.mp hm).elim (Finset.disjoint_left.mp hXT hv)
        (fun hm=>hvW.2 (extNeighbors_mem.mp hm).1)⟩
  have hy' : y∈h.U\(T∪extNeighbors B K X):=by simp [hy,hyT,hyN]
  obtain ⟨u,hu,v,hv,hvX,hadj⟩:=qf9 (h.linked _ hcard) hsub hx hy' hyX
  obtain ⟨hvU,hvm⟩:=Finset.mem_sdiff.mp hv
  by_cases hvK : v∈K
  · exact hvm (Finset.mem_union_right _ (extNeighbors_mem.mpr ⟨hvK,u,hu,hadj.symm⟩))
  · exact (hcl u hu v (Finset.mem_sdiff.mpr ⟨hvU,hvK⟩) hadj).elim hvX
      (fun hvT=>hvm (Finset.mem_union_left _ hvT))
structure Ec0 (h : H40 B) (K : Finset V) : Prop where
  sub : K⊆h.U
  conn : Kc0 (B.induce (K : Set V)) 2
  outer : ∀ v∈h.U\K,(K.filter (B.Adj v)).card≤ 1
structure ExtBlock (B : SimpleGraph V) (W E : Finset V) (b : V) : Prop where
  gate : b∈E
  sub : E⊆W
  conn : Kc0 (B.induce (E : Set V)) 2
  closed : ∀ v∈E,v≠b→ ∀ w∈W,B.Adj v w→ w∈E
omit [Fintype V] [DecidableEq V] [DecidableRel B.Adj] in
theorem qar4 {K : Finset V} (hK : Kc0 (B.induce (K : Set V)) 2)
    {a b : V} (ha : a∈K) (hb : b∈K) : Nonempty (Ep0 B a b (K : Set V)):=by
  obtain ⟨p,hp⟩:=qy4 ((qc7 hK).preconnected ⟨a,ha⟩ ⟨b,hb⟩)
  exact ⟨qt9 p hp⟩
omit [Fintype V] [DecidableEq V] in
theorem qz5 {Q W : Finset V} (hQ : Q⊆W)
    (hcl : ∀ v∈Q,∀ w∈W,B.Adj v w→ w∈Q)
    (hd : ∀ v∈Q,3≤ (Q.filter (B.Adj v)).card)
    {E : Finset (Q : Set V)} {b : (Q : Set V)}
    (hE : Ieb0 (B.induce (Q : Set V)) E b) : ExtBlock B W (qc1 Q E) b.val:=by
  classical
  have hmem : ∀ v∈qc1 Q E,v≠b.val→ ∀ w∈W,B.Adj v w→ w∈qc1 Q E:=by
    intro v hv hvb w hw hadj
    obtain ⟨hvQ,hvE⟩:=extImage_mem.mp hv
    have hwQ:=hcl v hvQ w hw hadj
    exact extImage_mem.mpr ⟨hwQ,hE.2.2.1 ⟨v,hvQ⟩ hvE
      (fun e=>hvb (congrArg Subtype.val e)) ⟨w,hwQ⟩ hadj⟩
  obtain ⟨v,hv,hvb⟩:=Finset.exists_mem_ne (by have:=hE.2.1;omega : 1 < E.card) b
  have hvE:=extImage_coe.mpr hv
  have hcard:=qc3 (B:=B) hvE
  have hle : (Q.filter (B.Adj v.val)).card≤ ((qc1 Q E).filter (B.Adj v.val)).card :=
    Finset.card_le_card fun w hw =>
      let ⟨hwQ,ha⟩:=Finset.mem_filter.mp hw
      Finset.mem_filter.mpr ⟨hmem _ hvE (fun e=>hvb (Subtype.ext e)) w (hQ hwQ) ha,ha⟩
  have hvd:=hd v.val v.property
  have hc : (qc1 Q E).card=E.card:=Finset.card_map _
  exact ⟨extImage_coe.mpr hE.1,fun _ hv=>hQ (qq5 hv),
    qs4 (qac4 Q E) (hE.2.2.2.resolve_left (by omega)),hmem⟩
theorem qn8 (h : H40 B) {K E : Finset V} (C : Ec0 h K)
    {b : V} (A : ExtBlock B (h.U\K) E b) :
    3≤ (extNeighbors B K (E.erase b)).card:=by
  classical
  by_contra! hn
  have hnK : (extNeighbors B K (E.erase b)).card < K.card:=by
    have hc:=(kConn_induce_iff.mp C.conn).1
    omega
  obtain ⟨y,hy,hyN⟩:=Finset.exists_mem_notMem_of_card_lt_card hnK
  have hE:=(kConn_induce_iff.mp A.conn).1
  obtain ⟨u,hu,hub⟩:=Finset.exists_mem_ne (by omega : 1 < E.card) b
  have hcut:=qar0 h (K:=K) (X:=E.erase b) (T:={b})
    (fun _ hv=>A.sub (Finset.mem_of_mem_erase hv)) ⟨u,Finset.mem_erase.mpr ⟨hub,hu⟩⟩
    (by simp) (fun v hv w hw ha=>by
      have hwE:=A.closed v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv) w hw ha
      by_cases e : w=b <;> simp [hwE,e])
    (C.sub hy) (fun hyE=>(Finset.mem_sdiff.mp (A.sub (Finset.mem_of_mem_erase hyE))).2 hy)
    (fun hyb=>(Finset.mem_sdiff.mp (A.sub A.gate)).2 (Finset.mem_singleton.mp hyb ▸ hy)) hyN
  have hle:=Finset.card_union_le ({b} : Finset V) (extNeighbors B K (E.erase b))
  rw [Finset.card_singleton] at hle
  omega
theorem qu0 (coy : COY4) (hB : Nf0 B) (h : H40 B)
    {K Q : Finset V} (C : Ec0 h K) (hQ : Q⊆h.U\K)
    (hne : Q.Nonempty) (hlink : Lk0 B Q)
    (hcl : ∀ v∈Q,∀ w∈h.U\K,B.Adj v w→ w∈Q) :
    Kc0 (B.induce (Q : Set V)) 2:=by
  classical
  have hd v (hv : v∈Q):=(qk6 h C.sub (hQ hv) (C.outer v (hQ hv)) (hcl v hv)).1
  obtain ⟨q,hq⟩:=hne
  have hcard : 2 < Fintype.card (Q : Set V):=by
    have:=hd q hq
    have:=qc3 (B:=B) hq
    simpa using (show 2 < Q.card by omega)
  by_contra hno
  obtain ⟨E,b,F,d,hE,hF,hEF,hbF,hdE,p,hp,hps⟩ :=
    qf2 (qd1 ⟨q,hq⟩ hlink) hcard hno
  let X:=qc1 Q E
  let Y:=qc1 Q F
  let W:=h.U\K
  have A : ExtBlock B W X b.val:=qz5 hQ hcl hd hE
  have D : ExtBlock B W Y d.val:=qz5 hQ hcl hd hF
  have hXU : X⊆h.U:=fun _ hv=>(Finset.mem_sdiff.mp (A.sub hv)).1
  have hYU : Y⊆h.U:=fun _ hv=>(Finset.mem_sdiff.mp (D.sub hv)).1
  have hXK : ∀ v∈X,v∉K:=fun _ hv=>(Finset.mem_sdiff.mp (A.sub hv)).2
  have hYK : ∀ v∈Y,v∉K:=fun _ hv=>(Finset.mem_sdiff.mp (D.sub hv)).2
  have hx v (hv : v∈X) (hvb : v≠b.val) :=
    qk6 h C.sub (A.sub hv) (C.outer v (A.sub hv)) (A.closed v hv hvb)
  have hy v (hv : v∈Y) (hvd : v≠d.val) :=
    qk6 h C.sub (D.sub hv) (C.outer v (D.sub hv)) (D.closed v hv hvd)
  have hXY : ∀ v∈X,v∈Y→ v=b.val∧v=d.val:=by
    intro v hv hw
    obtain ⟨hvQ,hvE⟩:=extImage_mem.mp hv
    have hvF:=(extImage_coe (v:=⟨v,hvQ⟩)).mp hw
    by_cases e : (⟨v,hvQ⟩ : (Q : Set V))=b
    · have he:=congrArg Subtype.val e
      have hf : (⟨v,hvQ⟩ : (Q : Set V))=d:=by
        by_contra hne'
        exact hbF (e ▸ Finset.mem_erase.mpr ⟨hne',hvF⟩)
      exact ⟨he,congrArg Subtype.val hf⟩
    · have hmem:=Finset.mem_erase.mpr ⟨e,hvE⟩
      by_cases f : (⟨v,hvQ⟩ : (Q : Set V))=d
      · exact (hdE (f ▸ hmem)).elim
      · exact (Finset.disjoint_left.mp hEF hmem (Finset.mem_erase.mpr ⟨f,hvF⟩)).elim
  let R : Set V:={z|z∈W∧(z∈X→ z=b.val)∧(z∈Y→ z=d.val)}
  let l:=qt9 p hp
  let P : Ep0 B b.val d.val R :=
    ⟨l.walk,l.isPath,by
      intro v hv
      have he : l.walk.support=p.support.map Subtype.val :=
        Walk.support_map (Embedding.induce (G:=B) (Q : Set V)).toHom p
      rw [he,List.mem_map] at hv
      obtain ⟨z,hz,rfl⟩:=hv
      obtain ⟨h₁,h₂⟩:=hps z hz
      refine ⟨hQ z.property,fun hzX=>?_,fun hzY=>?_⟩
      · by_contra e
        exact h₁ (Finset.mem_erase.mpr ⟨fun f=>e (congrArg Subtype.val f),extImage_coe.mp hzX⟩)
      · by_contra e
        exact h₂ (Finset.mem_erase.mpr ⟨fun f=>e (congrArg Subtype.val f),extImage_coe.mp hzY⟩)⟩
  have hN₁:=qn8 h C A
  have hN₂:=qn8 h C D
  obtain ⟨a,ha⟩:=Finset.card_pos.mp (by omega : 0 < (extNeighbors B K (X.erase b.val)).card)
  obtain ⟨e,he,hae⟩:=Finset.exists_mem_ne
    (by omega : 1 < (extNeighbors B K (Y.erase d.val)).card) a
  obtain ⟨haK,u,hu,hau⟩:=extNeighbors_mem.mp ha
  obtain ⟨heK,v,hv,hev⟩:=extNeighbors_mem.mp he
  have huX:=Finset.mem_of_mem_erase hu
  have hvY:=Finset.mem_of_mem_erase hv
  have hub:=Finset.ne_of_mem_erase hu
  have hvd:=Finset.ne_of_mem_erase hv
  have huY : u∉Y:=fun h=>hub (hXY u huX h).1
  have hvX : v∉X:=fun h=>hvd (hXY v h hvY).2
  have huv : u≠v:=fun e=>huY (e ▸ hvY)
  obtain ⟨L⟩:=qar4 C.conn haK heK
  let Z₁:=qh1 h X u b.val
  let Z₂:=qh1 h Y v d.val
  by_cases hZ : 2≤ Z₁.card∧2≤ Z₂.card
  · obtain ⟨cv,hc,S⟩:=qw8 coy h hXU A.gate A.conn hZ.1
      (fun z hz=>let hm:=(qd9 h).mp hz;⟨hm.1,hm.2.2.2⟩) hx
    obtain ⟨cv',hc',T⟩:=qw8 coy h hYU D.gate D.conn hZ.2
      (fun z hz=>let hm:=(qd9 h).mp hz;⟨hm.1,hm.2.2.2⟩) hy
    obtain rfl : cv=cv':=Option.some_injective _ (hc.symm.trans hc')
    have hcv:=h.hc_not_mem cv hc
    let N : Ep0 B cv cv {cv}:=⟨Walk.nil,by simp,by simp⟩
    refine qw7 hB T S N P ?_ ?_ ?_ ?_ ?_ ?_
    · intro z hz hw
      simp only [Set.mem_insert_iff,Finset.mem_coe] at hz hw
      grind
    · intro z _ hz
      exact hz
    · intro z hz hw
      change z∈W∧_ at hw
      simp only [Set.mem_insert_iff,Finset.mem_coe] at hz
      rcases hz with rfl|hz
      · exact (hcv (Finset.mem_sdiff.mp hw.1).1).elim
      · exact hw.2.2 hz
    · intro z hz _
      exact hz
    · intro z hz hw
      change z∈W∧_ at hz
      simp only [Set.mem_insert_iff,Finset.mem_coe] at hw
      rcases hw with rfl|hw
      · exact (hcv (Finset.mem_sdiff.mp hz.1).1).elim
      · exact hz.2.1 hw
    · refine Set.disjoint_left.mpr ?_
      intro z hz hw
      have e : z=cv:=hz
      subst z
      exact hcv (Finset.mem_sdiff.mp hw.1).1
  · have S:=qn7 coy h hXU huX A.gate hub A.conn (fun z hz _ hzb=>hx z hz hzb)
    have T:=qn7 coy h hYU hvY D.gate hvd D.conn (fun z hz _ hzd=>hy z hz hzd)
    have hcU : ∀ z,h.c=some z→ z∉h.U:=h.hc_not_mem
    let M:=L.attach hau.symm hev (hXK u huX) (hYK v hvY) huv
    let M' : Ep0 B v u (insert u (insert v (K : Set V))) :=
      ⟨M.walk.reverse,M.isPath.reverse,by
        intro z hz
        exact M.inside z (by simpa only [Walk.support_reverse,List.mem_reverse] using hz)⟩
    refine qw7 hB T S M' P ?_ ?_ ?_ ?_ ?_ (Set.disjoint_left.mpr ?_)
    all_goals
      intro z
      simp only [Set.mem_union,Set.mem_ofPred_eq,Set.mem_insert_iff,Finset.mem_coe,R]
      have hzW : z∈W→ z∈h.U∧z∉K:=Finset.mem_sdiff.mp
      have hKz : z∈K→ z∈h.U:=fun hz=>C.sub hz
      change ¬ (2≤ Z₁.card∧2≤ Z₂.card) at hZ
      grind
theorem ql2 (h : H40 B) {K : Finset V} (C : Ec0 h K)
    {x a b : V} (hx : x∈h.U\K) (ha : a∈K) (hb : b∈K)
    (hab : a≠b) (hxa : B.Adj x a) (hxb : B.Adj x b) : False:=by
  have hn:=C.outer x hx
  exact (show ¬ 1 < (K.filter (B.Adj x)).card by omega)
    (Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hxa⟩,
      b,Finset.mem_filter.mpr ⟨hb,hxb⟩,hab⟩)
theorem qac5 (coy : COY4) (hB : Nf0 B) (h : H40 B)
    {K X Y : Finset V} (C : Ec0 h K) (hX : X⊆h.U\K) (hY : Y⊆h.U\K)
    (hXY : Disjoint X Y)
    (hX2 : Kc0 (B.induce (X : Set V)) 2) (hY2 : Kc0 (B.induce (Y : Set V)) 2)
    (hclX : ∀ v∈X,∀ w∈h.U\K,B.Adj v w→ w∈X)
    (hclY : ∀ v∈Y,∀ w∈h.U\K,B.Adj v w→ w∈Y)
    {a₁ a₂ b₁ b₂ : (K : Set V)} {u₁ u₂ v₁ v₂ : V}
    (hu₁ : u₁∈X) (hu₂ : u₂∈X) (hv₁ : v₁∈Y) (hv₂ : v₂∈Y)
    (hua : B.Adj u₁ a₁.val) (hua' : B.Adj a₂.val u₂)
    (hvb : B.Adj b₁.val v₁) (hvb' : B.Adj v₂ b₂.val)
    (ha : a₁≠a₂) (hb : b₁≠b₂)
    {p : (B.induce (K : Set V)).Walk a₁ b₁} {q : (B.induce (K : Set V)).Walk a₂ b₂}
    (hp : p.IsPath) (hq : q.IsPath) (hpq : ∀ z∈p.support,z∉q.support) : False:=by
  have hXU : ∀ z∈X,z∈h.U:=fun _ hz=>(Finset.mem_sdiff.mp (hX hz)).1
  have hYU : ∀ z∈Y,z∈h.U:=fun _ hz=>(Finset.mem_sdiff.mp (hY hz)).1
  have hXK : ∀ z∈X,z∉K:=fun _ hz=>(Finset.mem_sdiff.mp (hX hz)).2
  have hYK : ∀ z∈Y,z∉K:=fun _ hz=>(Finset.mem_sdiff.mp (hY hz)).2
  have hxu v (hv : v∈X) :=
    qk6 h C.sub (hX hv) (C.outer v (hX hv)) (hclX v hv)
  have hyv v (hv : v∈Y) :=
    qk6 h C.sub (hY hv) (C.outer v (hY hv)) (hclY v hv)
  have hu : u₁≠u₂:=by
    rintro rfl
    exact ql2 h C (hX hu₁) a₁.property a₂.property (fun e=>ha (Subtype.ext e))
      hua hua'.symm
  have hv : v₁≠v₂:=by
    rintro rfl
    exact ql2 h C (hY hv₁) b₁.property b₂.property (fun e=>hb (Subtype.ext e))
      hvb.symm hvb'
  have hxyn : ∀ z∈X,z∉Y:=Finset.disjoint_left.mp hXY
  have h₁ : u₁≠v₁:=fun e=>hxyn u₁ hu₁ (e ▸ hv₁)
  have h₂ : u₂≠v₂:=fun e=>hxyn u₂ hu₂ (e ▸ hv₂)
  have hcU : ∀ z,h.c=some z→ z∉h.U:=h.hc_not_mem
  let Z₁:=qh1 h X u₁ u₂
  let Z₂:=qh1 h Y v₁ v₂
  by_cases hZ : 2≤ Z₁.card∧2≤ Z₂.card
  · obtain ⟨cv,hc,S⟩:=qw8 coy h hXU hu₁ hX2 hZ.1
      (fun z hz=>let hm:=(qd9 h).mp hz;⟨hm.1,hm.2.2.2⟩)
      (fun v hv _=>hxu v hv)
    obtain ⟨cv',hc',T⟩:=qw8 coy h hYU hv₁ hY2 hZ.2
      (fun z hz=>let hm:=(qd9 h).mp hz;⟨hm.1,hm.2.2.2⟩)
      (fun v hv _=>hyv v hv)
    obtain rfl : cv=cv':=Option.some_injective _ (hc.symm.trans hc')
    let N : Ep0 B cv cv {cv}:=⟨Walk.nil,by simp,by simp⟩
    let P:=((qt9 p hp).attach hua hvb (hXK u₁ hu₁) (hYK v₁ hv₁) h₁).reverse
    refine qw7 hB S T N P ?_ ?_ ?_ ?_ ?_ (Set.disjoint_left.mpr ?_)
    all_goals
      intro z
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Finset.mem_coe]
      have hKz : z∈K→ z∈h.U:=fun hz=>C.sub hz
      grind
  · have S:=qn7 coy h hXU hu₁ hu₂ hu hX2 (fun v hv _ _=>hxu v hv)
    have T:=qn7 coy h hYU hv₁ hv₂ hv hY2 (fun v hv _ _=>hyv v hv)
    let A : Set V:={z|∃ w∈p.support,w.val=z}
    let D : Set V:={z|∃ w∈q.support,w.val=z}
    have hAK : A⊆(K : Set V):=by rintro _ ⟨w,-,rfl⟩;exact w.property
    have hDK : D⊆(K : Set V):=by rintro _ ⟨w,-,rfl⟩;exact w.property
    have hAD : ∀ z∈A,z∉D:=by
      rintro _ ⟨w,hw,rfl⟩ ⟨v,hv,e⟩
      exact hpq w hw ((Subtype.ext e : v=w) ▸ hv)
    let P:=(qaf9 p hp).attach hua hvb
      (fun hz=>hXK u₁ hu₁ (hAK hz)) (fun hz=>hYK v₁ hv₁ (hAK hz)) h₁
    let Q:=((qaf9 q hq).attach hua'.symm hvb'.symm
      (fun hz=>hXK u₂ hu₂ (hDK hz)) (fun hz=>hYK v₂ hv₂ (hDK hz)) h₂).reverse
    refine qw7 hB S T P Q ?_ ?_ ?_ ?_ ?_ (Set.disjoint_left.mpr ?_)
    all_goals
      intro z
      simp only [Set.mem_union,Set.mem_insert_iff,Finset.mem_coe]
      have hAz : z∈A→ z∈K:=fun hz=>hAK hz
      have hDz : z∈D→ z∈K:=fun hz=>hDK hz
      have hKz : z∈K→ z∈h.U:=fun hz=>C.sub hz
      change ¬ (2≤ Z₁.card∧2≤ Z₂.card) at hZ
      clear*- hxyn hXK hYK hXU hYU hcU hAz hDz hKz hAD hZ hu hv hu₁ hu₂ hv₁ hv₂
      grind
theorem qaj0 (coy : COY4) (hB : Nf0 B) (h : H40 B)
    {K : Finset V} (C : Ec0 h K) : Lk0 B (h.U\K):=by
  classical
  let W:=h.U\K
  by_contra hn
  change ¬ Lk0 B W at hn
  unfold Lk0 at hn
  push Not at hn
  obtain ⟨x,hx,y,hy,hxy⟩:=hn
  obtain ⟨X,hX,hXR,hXL,hXC⟩:=qi7 (B:=B) W hx
  obtain ⟨Y,hY,hYR,hYL,hYC⟩:=qi7 (B:=B) W hy
  have hxX:=(hXR x).mpr (Rc0.refl hx)
  have hyY:=(hYR y).mpr (Rc0.refl hy)
  have hXY : Disjoint X Y:=Finset.disjoint_left.mpr fun z hzX hzY =>
    hxy (((hXR z).mp hzX).trans ((hYR z).mp hzY).symm)
  have hX2:=qu0 coy hB h C hX ⟨x,hxX⟩ hXL hXC
  have hY2:=qu0 coy hB h C hY ⟨y,hyY⟩ hYL hYC
  have hN {Q : Finset V} (hQ : Q⊆W) (hQne : Q.Nonempty)
      (hQC : ∀ v∈Q,∀ w∈W,B.Adj v w→ w∈Q) {z : V} (hz : z∈W) (hzQ : z∉Q) :
      4≤ (extNeighbors B K Q).card:=by
    have hz':=Finset.mem_sdiff.mp hz
    simpa only [Finset.empty_union] using
      qar0 h (T:=∅) hQ hQne (by simp) (fun v hv w hw ha=>Or.inl (hQC v hv w hw ha))
        hz'.1 hzQ (Finset.notMem_empty z) (fun hn=>hz'.2 (extNeighbors_mem.mp hn).1)
  have hNX:=hN hX ⟨x,hxX⟩ hXC hy (fun hm=>Finset.disjoint_left.mp hXY hm hyY)
  have hNY:=hN hY ⟨y,hyY⟩ hYC hx (Finset.disjoint_left.mp hXY hxX)
  obtain ⟨a₁,ha₁,a₂,ha₂,ha⟩:=Finset.one_lt_card.mp
    (by omega : 1 < (extNeighbors B K X).card)
  have hrem : 1 < (extNeighbors B K Y\{a₁,a₂}).card:=by
    rw [Finset.card_sdiff]
    have:=(Finset.card_le_card
      (Finset.inter_subset_left : {a₁,a₂}∩extNeighbors B K Y⊆{a₁,a₂})).trans
      Finset.card_le_two
    omega
  obtain ⟨b₁,hb₁,b₂,hb₂,hb⟩:=Finset.one_lt_card.mp hrem
  obtain ⟨ha₁K,u₁,hu₁,hua⟩:=extNeighbors_mem.mp ha₁
  obtain ⟨ha₂K,u₂,hu₂,hua'⟩:=extNeighbors_mem.mp ha₂
  obtain ⟨hb₁K,v₁,hv₁,hvb⟩:=extNeighbors_mem.mp (Finset.mem_sdiff.mp hb₁).1
  obtain ⟨hb₂K,v₂,hv₂,hvb'⟩:=extNeighbors_mem.mp (Finset.mem_sdiff.mp hb₂).1
  have ha' : (⟨a₁,ha₁K⟩ : (K : Set V))≠⟨a₂,ha₂K⟩:=fun e=>ha (congrArg Subtype.val e)
  have hb' : (⟨b₁,hb₁K⟩ : (K : Set V))≠⟨b₂,hb₂K⟩:=fun e=>hb (congrArg Subtype.val e)
  rcases qy1 C.conn ha' hb' with ⟨p,q,hp,hq,hpq⟩|⟨p,q,hp,hq,hpq⟩
  · exact qac5 coy hB h C hX hY hXY hX2 hY2 hXC hYC hu₁ hu₂ hv₁ hv₂
      hua.symm hua' hvb hvb'.symm ha' hb' hp hq hpq
  · exact qac5 coy hB h C hX hY hXY hX2 hY2 hXC hYC hu₁ hu₂ hv₂ hv₁
      hua.symm hua' hvb' hvb.symm ha' hb'.symm hp hq hpq
end Host
theorem qag2 (coy : COY4) {V : Type} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} [DecidableRel B.Adj] (hB : Nf0 B) (h : H40 B)
    (h3 : 3∉(B.induce (h.U : Set V)).cycleLengths)
    (h4 : 4∉(B.induce (h.U : Set V)).cycleLengths) : False:=by
  classical
  let J:=B.induce (h.U : Set V)
  have hJ:=noFive_iff_cycleLengths.mp (qk1 (h.U : Set V) hB)
  have hcyc : ∀ n∈({3,4,5,10} : Finset ℕ),n∉J.cycleLengths:=by
    intro n hn
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · exact h3
    · exact h4
    · exact fun hm=>hJ 5 hm (by decide)
    · exact fun hm=>hJ 10 hm (by decide)
  obtain ⟨S,hS,hconn,hd,ho,x,y,hxy,p,hp,hmod⟩ :=
    Dt.thetaCore_H2 (h.U : Set V) J h.hdeg4
      (fun T ht=>h.hconn4.2 T (by omega)) hcyc
  let K:=qc1 h.U S
  let W:=h.U\K
  let e:=qac4 (B:=B) h.U S
  have hKS : K⊆h.U:=qq5
  have hK2 : Kc0 (B.induce (K : Set V)) 2:=by
    apply qs4 e
    refine qg8 S hS fun v _=>?_
    apply qg3
    have hv:=hconn {v} (by simp)
    have he : (S : Set (h.U : Set V))\(({v} : Finset (h.U : Set V)) : Set (h.U : Set V)) =
        (S.erase v : Set (h.U : Set V)):=by ext w;simp [and_comm]
    rwa [he] at hv
  have hinner : ∀ v∈K,(K.filter (B.Adj v)).card≤ 3:=by
    intro v hv
    obtain ⟨hvU,hvS⟩:=extImage_mem.mp hv
    exact (qo8 (B:=B) S ⟨v,hvU⟩).symm ▸ hd ⟨v,hvU⟩ hvS
  have houter : ∀ v∈W,(K.filter (B.Adj v)).card≤ 1:=by
    intro v hv
    obtain ⟨hvU,hvK⟩:=Finset.mem_sdiff.mp hv
    exact (qo8 (B:=B) S ⟨v,hvU⟩).symm ▸
      ho ⟨v,hvU⟩ (fun hm=>hvK (extImage_coe.mpr hm))
  have C : Ec0 h K:=⟨hKS,hK2,houter⟩
  have hAttach : ∀ v∈K,∃ w∈W,B.Adj v w:=by
    intro v hv
    have hdeg:=h.hdeg4 ⟨v,hKS hv⟩
    rw [qa5] at hdeg
    change 4≤ (h.U.filter (B.Adj v)).card at hdeg
    have hs:=qs7 (B:=B) hKS v
    have:=hinner v hv
    have hpos : 0 < ((h.U\K).filter (B.Adj v)).card:=by omega
    exact (Finset.card_pos.mp hpos).imp (fun _ hw=>Finset.mem_filter.mp hw)
  let a:=(e x).val
  let b:=(e y).val
  have ha : a∈K:=(e x).property
  have hb : b∈K:=(e y).property
  have hab : a≠b:=fun hn=>hxy (e.injective (Subtype.ext hn))
  obtain ⟨u,hu,hau⟩:=hAttach a ha
  obtain ⟨v,hv,hbv⟩:=hAttach b hb
  have huv : u≠v:=by
    rintro rfl
    exact ql2 h C hu ha hb hab hau.symm hbv.symm
  have hW2:=qu0 coy hB h C (subset_rfl : W⊆W) ⟨u,hu⟩
    (qaj0 coy hB h C) (fun _ _ _ hw _=>hw)
  have hWsub : W⊆h.U:=fun _ hw=>(Finset.mem_sdiff.mp hw).1
  let T : Set V:=(W : Set V)∪{z|2≤ (qh1 h W u v).card∧h.c=some z}
  have hP : AdmH B u v 3 T :=
    qn7 coy h hWsub hu hv huv hW2
      (fun w hw _ _=>qk6 h hKS hw (houter w hw) (fun _ hm _=>hm))
  obtain ⟨s,d,hs,hd,hP⟩:=hP
  choose q hq hlen hsup using hP
  have hTK : ∀ z∈T,z∉K:=by
    intro z hz
    rcases hz with hz|⟨_,hc⟩
    · exact (Finset.mem_sdiff.mp hz).2
    · exact fun hzK=>h.hc_not_mem z hc (hKS hzK)
  let G (i : Fin 3) : Ep0 B a b (insert a (insert b T)) :=
    (Ep0.mk (q i) (hq i) (hsup i)).attach hau hbv.symm
      (fun hm=>hTK a hm ha) (fun hm=>hTK b hm hb) hab
  let F (i : Fin 3) : Ep0 B a b (K : Set V) :=
    qt9 ((p i).map e.toHom) (qb8 _ e.injective (hp i))
  have hF i : (F i).walk.length=(p i).length:=by
    exact (Walk.length_map (Embedding.induce (G:=B) (K : Set V)).toHom _).trans
      (Walk.length_map e.toHom _)
  have hG i : (G i).walk.length=s+i.val*d+2:=by
    simp only [G,Ep0.attach,Walk.length_concat,Walk.length_cons,hlen]
  refine qe4 hB (fun i=>(F i).walk) (fun j=>(G j).walk)
    (fun i=>(F i).isPath) (fun j=>(G j).isPath) ?_ ?_ ?_ ?_
  · intro i j z hz hw
    rcases (G j).inside z hw with hza|hzb|hzT
    · exact Or.inl hza
    · exact Or.inr hzb
    · exact (hTK z hzT ((F i).inside z hz)).elim
  · intro i j
    rw [hG]
    omega
  · simpa only [hF] using hmod
  · simpa only [hG] using qg4 hd s 2
end DeanK5
end M6

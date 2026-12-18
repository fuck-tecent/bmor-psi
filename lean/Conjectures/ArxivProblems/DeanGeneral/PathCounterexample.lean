import Conjectures.ArxivProblems.DeanGeneral.PathConstruction
import Conjectures.ArxivProblems.DeanGeneral.Reduction

/- Open Math Agents #103579, jeongminl, aliuyar1234 and peyton-thalman, Apache 2.0.
   This path theorem is used for both modulus five and all larger moduli. -/
open Finset
section M13
namespace DeanK5
namespace Cf
open SimpleGraph Finset Cb Fa Fb
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {x y : V} {z : Option V} {q : ℕ}
section Graph
variable {A B P : Finset V} {a b c v w : V}
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem route (h : Rc0 G A a b) : ∃ n,Pi0 G A a b n:=by
  classical
  obtain ⟨p,hp⟩:=h
  exact ⟨_,p.bypass,p.bypass_isPath,rfl,fun t ht=>hp t (p.support_bypass_subset_support ht)⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem qi6 (h : Rc0 G A a b) (hne : a≠b) : ∃ c∈A,G.Adj a c:=by
  obtain ⟨p,hp⟩:=h
  cases p with
  | nil=>exact (hne rfl).elim
  | cons h p=>exact ⟨_,hp _ (by simp),h⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem stay (hcl : ∀ a∈P,∀ b∈A,G.Adj a b→ b∈P)
    (ha : a∈P) (h : Rc0 G A a b) : Rc0 G P a b:=by
  obtain ⟨p,hp⟩:=h
  exact ⟨p,qb9 (D:=(·∉A))
    (fun u hu v had=>or_iff_not_imp_right.mpr fun hn=>hcl u hu v (not_not.mp hn) had)
    p ha (fun v hv hn=>hn (hp v hv))⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem qz0 {H : SimpleGraph V} {f : V→ V}
    (h : Rc0 G A a b) (hm : ∀ v∈A,f v∈B)
    (he : ∀ u∈A,∀ v∈A,G.Adj u v→ Rc0 H B (f u) (f v)) :
    Rc0 H B (f a) (f b):=by
  obtain ⟨p,hp⟩:=h
  induction p with
  | nil=>exact Rc0.refl (hm _ (hp _ (by simp)))
  | cons had p ih =>
    exact (he _ (hp _ (by simp)) _ (hp _ (by simp)) had).trans (ih fun v hv=>hp v (by simp [hv]))
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem qai7 {D : Finset V} {m n : ℕ} (h : Pi0 G A a b m)
    (h' : Pi0 G B b c n) (hi : ∀ v∈A,v∈B→ v=b)
    (hA : A⊆D) (hB : B⊆D) : Pi0 G D a c (m+n):=by
  obtain ⟨p,hp,hl,hs⟩:=h
  obtain ⟨r,hr,hl',hs'⟩:=h'
  have hj:=qa3 hp hr fun v hv hv'=>hi v (hs v hv) (hs' v hv')
  refine ⟨p.append r,hj.1,by rw [hj.2.1,hl,hl'],fun v hv=>?_⟩
  rw [Walk.support_append,List.mem_append] at hv
  exact hv.elim (fun hv=>hA (hs v hv)) (fun hv=>hB (hs' v (List.mem_of_mem_tail hv)))
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem qah2 {D : Finset V} {n k : ℕ} (h : qan7 G A a b n)
    (r : Pi0 G B b c k) (hi : ∀ v∈A,v∈B→ v=b)
    (hA : A⊆D) (hB : B⊆D) : qan7 G D a c n:=by
  classical
  obtain ⟨l,d,hl,hd,hP⟩:=h
  refine ⟨l+k,d,by omega,hd,fun i=>?_⟩
  exact (qai7 (show Pi0 G A a b (l+i.val*d) from hP i) r hi hA hB).len (by omega)
end Graph
section Blocks
variable {A B P : Finset V} {a b c v w : V}
omit [Fintype V] [DecidableRel G.Adj] in
theorem qv5 (hc : 2 < B.card) (a b : V) :
    ∃ v∈B,v≠a∧v≠b:=by
  classical
  obtain ⟨v,hv,h⟩:=exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < B.card from (card_insert_le _ _).trans_lt (by simpa using hc))
  exact ⟨v,hv,by simpa using h⟩
omit [Fintype V] [DecidableRel G.Adj] in
theorem qz9 (hA : Lk0 G A) (hBA : B⊆A) (hb : b∈B) (hc : 2≤ B.card)
    (he : ∀ w∈B,Lk0 G (B.erase w))
    (hcl : ∀ u∈B.erase b,∀ v∈A,G.Adj u v→ v∈B) : Ibo0 G A B:=by
  classical
  have hstay (u : V) (hu : u∈B.erase b) (v : V) (hv : v∈A.erase b) (h : Rc0 G (A.erase b) u v) :
      v∈B.erase b :=
    (stay (fun p hp t ht h=>mem_erase.mpr
      ⟨ne_of_mem_erase ht,hcl p hp t (mem_of_mem_erase ht) h⟩) hu h).right_mem
  refine ⟨hBA,hc,?_,he,fun v hv hvB=>⟨b,hb,fun u hu h=>?_⟩⟩
  · intro u hu v hv
    by_cases h : 2 < B.card
    · obtain ⟨w,hw,hwu,hwv⟩:=qv5 h u v
      exact (he w hw u (mem_erase.mpr ⟨hwu.symm,hu⟩)
        v (mem_erase.mpr ⟨hwv.symm,hv⟩)).mono (erase_subset _ _)
    · obtain ⟨t,ht,htb⟩:=exists_mem_ne (by omega : 1 < B.card) b
      have hBt : B={b,t}:=(eq_of_subset_of_card_le
        (insert_subset hb (singleton_subset_iff.mpr ht))
        (by rw [card_pair htb.symm];omega)).symm
      obtain ⟨r,hr,htr⟩:=qi6 (hA t (hBA ht) b (hBA hb)) htb
      have hrB:=hcl t (mem_erase.mpr ⟨htb,ht⟩) r hr htr
      have hrb : r=b:=((by simpa [hBt] using hrB : r=b∨r=t)).resolve_right htr.ne.symm
      have htb':=Rc0.adj ht hb (hrb ▸ htr)
      exact qa4 b (fun v hv=>by
        have hv' : v=b∨v=t:=by simpa [hBt] using hv
        rcases hv' with rfl|rfl
        · exact Rc0.refl hb
        · exact htb'.symm) u hu v hv
  · exact hvB (mem_of_mem_erase (hstay u
      (mem_erase.mpr ⟨ne_of_mem_erase h.right_mem,hu⟩) v h.left_mem h.symm))
omit [Fintype V] [DecidableRel G.Adj] in
theorem qz4 (hA : Lk0 G A) (hw : w∈A) (hP : P⊆A.erase w)
    (hne : P.Nonempty) (hcl : ∀ u∈P,∀ v∈A.erase w,G.Adj u v→ v∈P) :
    ∃ B b,Ibo0 G A B∧b∈B∧B⊆insert w P∧B.erase b⊆P ∧
      ∀ u∈B.erase b,∀ v∈A,G.Adj u v→ v∈B:=by
  classical
  let J : SimpleGraph V :=
    { Adj:=fun u v=>G.Adj u v∧u∈A∧v∈A
      symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.2,h.2.1⟩⟩
      loopless:=⟨fun _ h=>G.irrefl h.1⟩ }
  obtain ⟨B,b,hB,hBP,hbP⟩:=qc8 (G:=J) P w
    (fun h=>notMem_erase _ _ (hP h)) hne (fun u hu v hv=>by
      by_cases hvw : v=w
      · exact Or.inr hvw
      · exact Or.inl (hcl u hu v (mem_erase.mpr ⟨hvw,hv.2.2⟩) hv.1))
  have hbA : b∈A:=(mem_insert.mp hbP).elim (· ▸ hw)
    (fun h=>mem_of_mem_erase (hP h))
  have hBA : B⊆A:=fun v hv=>by
    by_cases h : v=b
    · exact h.symm ▸ hbA
    · exact mem_of_mem_erase (hP (hBP (mem_erase.mpr ⟨h,hv⟩)))
  have hC (u : V) (hu : u∈B.erase b) (v : V) (hv : v∈A) (had : G.Adj u v) : v∈B :=
    hB.2.2.1 u (mem_of_mem_erase hu) (ne_of_mem_erase hu) v
      ⟨had,hBA (mem_of_mem_erase hu),hv⟩
  have hBi : B⊆insert w P:=fun v hv=>by
    by_cases h : v=b
    · exact h.symm ▸ hbP
    · exact mem_insert_of_mem (hBP (mem_erase.mpr ⟨h,hv⟩))
  refine ⟨B,b,qz9 hA hBA hB.1 hB.2.1 (fun v hv=>?_) hC,hB.1,hBi,hBP,hC⟩
  rcases hB.2.2.2 with h₂|hK
  · intro u hu t ht
    have hcard:=card_erase_add_one hv
    have e:=card_le_one.mp (by omega : (B.erase v).card≤ 1) u hu t ht
    exact e ▸ Rc0.refl (G:=G) hu
  · intro u hu t ht
    have hmem (u : V) (hu : u∈B.erase v) :
        (⟨u,mem_of_mem_erase hu⟩ : (B : Set V)) ∈
          univ.erase (⟨v,hv⟩ : (B : Set V)):=by
      apply mem_erase.mpr
      exact ⟨fun h=>ne_of_mem_erase hu (congrArg Subtype.val h),mem_univ _⟩
    exact ((kConn_two_iff.mp hK).2 ⟨v,hv⟩ _ (hmem u hu) _ (hmem t ht)).map
      (⟨Subtype.val,fun h=>h.1⟩ : J.induce (B : Set V) →g G) (fun d hd =>
        mem_erase.mpr ⟨fun e=>ne_of_mem_erase hd (Subtype.ext e),d.2⟩)
omit [Fintype V] [DecidableRel G.Adj] in
theorem qad7 (hA : Lk0 G A) (hb : b∈A) (hv : v∈A)
    (hout : v∉B.erase b) (hcl : ∀ u∈B.erase b,∀ v∈A,G.Adj u v→ v∈B) :
    Rc0 G (A\B.erase b) b v:=by
  obtain ⟨n,p,hp,_,hps⟩:=route (hA b hb v hv)
  exact ⟨p,fun t ht=>mem_sdiff.mpr ⟨hps t ht,
    qv1 (notMem_erase _ _) hout (fun u hu v hv had=>by
      by_cases e : v=b
      · exact Or.inr e
      · exact Or.inl (mem_erase.mpr ⟨e,hcl u hu v hv had⟩)) hp hps t ht⟩⟩
omit [Fintype V] [DecidableRel G.Adj] in
theorem qag9 (hA : Lk0 G A) (hB : Ibo0 G A B)
    (hcl : ∀ u∈B.erase b,∀ v∈A,G.Adj u v→ v∈B) :
    ∀ u∈B.erase b,¬ Ici0 G A u:=by
  intro u hu hcut
  obtain ⟨v,hv,hvB,had⟩:=(qa7 hA hB (mem_of_mem_erase hu)).mpr hcut
  exact hvB (hcl u hu v hv had)
omit [Fintype V] [DecidableRel G.Adj] in
theorem qi0 (hb : b∈B) (hc : 2≤ B.card) : (B.erase b).Nonempty:=by
  have:=card_erase_add_one hb
  exact card_pos.mp (by omega)
end Blocks
section Chain
variable {A B : Finset V} {a b c u v w : V}
omit [Fintype V] [DecidableRel G.Adj] in
def qx9 (G : SimpleGraph V) (A : Finset V) (a b : V) : Prop :=
  ∀ w∈A,¬ Lk0 G (A.erase w)→ ∀ v∈A.erase w,
    Rc0 G (A.erase w) v a∨Rc0 G (A.erase w) v b
omit [Fintype V] [DecidableRel G.Adj] in
theorem qx0 (h : qx9 G A a b) (hw : w∈A)
    (hc : ¬ Lk0 G (A.erase w)) : w≠a∧w≠b∧¬ Rc0 G (A.erase w) a b:=by
  have hno {r : V} (hr : ∀ v∈A.erase w,Rc0 G (A.erase w) v r) : False :=
    hc (qa4 r fun v hv=>(hr v hv).symm)
  refine ⟨fun e=>hno (r:=b) (fun v hv=>(h w hw hc v hv).resolve_left
    (fun r=>ne_of_mem_erase r.right_mem e.symm)),fun e=>hno (r:=a) (fun v hv =>
    (h w hw hc v hv).resolve_right (fun r=>ne_of_mem_erase r.right_mem e.symm)),?_⟩
  exact fun r=>hno (r:=a) fun v hv=>(h w hw hc v hv).elim id (fun h=>h.trans r.symm)
structure Terminal (G : SimpleGraph V) (A : Finset V) (a b : V)
    (B : Finset V) (c : V) : Prop where
  block : Ibo0 G A B
  entry : c∈B
  root : b∈B.erase c
  upstream : a∉B.erase c
  closed : ∀ u∈B.erase c,∀ v∈A,G.Adj u v→ v∈B
omit [Fintype V] [DecidableRel G.Adj] in
theorem qal4 (hA : Lk0 G A) (ha : a∈A) (hb : b∈A) (hab : a≠b)
    (h : qx9 G A a b) : ∃ B c,Terminal G A a b B c:=by
  classical
  by_cases her : ∀ w∈A,Lk0 G (A.erase w)
  · have hcard:=one_lt_card.mpr ⟨a,ha,b,hb,hab⟩
    exact ⟨A,a,⟨qz9 hA subset_rfl ha (by omega) her
      (fun _ _ _ hv _=>hv),ha,mem_erase.mpr ⟨hab.symm,hb⟩,
      notMem_erase _ _,fun _ _ _ hv _=>hv⟩⟩
  push Not at her
  obtain ⟨w,hw,hc⟩:=her
  obtain ⟨hwa,hwb,hn⟩:=qx0 h hw hc
  obtain ⟨P,hPA,hbP,hcl,hr⟩:=qg2 (G:=G) (A.erase w)
    (mem_erase.mpr ⟨hwb.symm,hb⟩)
  obtain ⟨B,c,hB,hcB,hBP,hi,hC⟩:=qz4 hA hw hPA ⟨b,hbP⟩ hcl
  have haB : a∉B:=fun haB=>(mem_insert.mp (hBP haB)).elim hwa.symm
    (fun haP=>hn (hr a haP).symm)
  obtain ⟨u,hu⟩:=qi0 hcB hB.card
  have huA:=erase_subset_erase _ hB.subset hu
  have hcA:=hB.subset hcB
  have hclose : ∀ u∈B.erase c,∀ v∈A.erase c,G.Adj u v→ v∈B.erase c :=
    fun u hu v hv h=>mem_erase.mpr ⟨ne_of_mem_erase hv,
      hC u hu v (mem_of_mem_erase hv) h⟩
  have hcut : ¬ Lk0 G (A.erase c):=fun hl=>haB (mem_of_mem_erase
    (stay hclose hu (hl u huA a (mem_erase.mpr ⟨fun e=>haB (e.symm ▸ hcB),ha⟩))).right_mem)
  have hreach:=(h c hcA hcut u huA).resolve_left
    (fun r=>haB (mem_of_mem_erase (stay hclose hu r).right_mem))
  exact ⟨B,c,⟨hB,hcB,(stay hclose hu hreach).right_mem,fun h=>haB (mem_of_mem_erase h),hC⟩⟩
omit [Fintype V] [DecidableRel G.Adj] in
theorem qz3 (hby : b≠y) (hb : b∈A)
    (hleaf : ∀ v∈A,G.Adj y v→ v=b) (hw : w≠b)
    (h : Rc0 G (A.erase w) u v) :
    Rc0 G ((A.erase y).erase w) (if u=y then b else u) (if v=y then b else v):=by
  classical
  let f (v : V):=if v=y then b else v
  have hmem (v : V) (hv : v∈A.erase w) : f v∈(A.erase y).erase w:=by
    by_cases he : v=y
    · exact mem_erase.mpr ⟨by simpa [f,he] using hw.symm,
        by simpa [f,he] using mem_erase.mpr ⟨hby,hb⟩⟩
    · exact mem_erase.mpr ⟨by simpa [f,he] using ne_of_mem_erase hv,
        by simpa [f,he] using mem_erase.mpr ⟨he,mem_of_mem_erase hv⟩⟩
  refine qz0 (f:=f) h hmem ?_
  intro u hu v hv had
  by_cases huy : u=y
  · subst u
    have e:=hleaf v (mem_of_mem_erase hv) had
    exact (show f y=f v by simp [f,e]) ▸ Rc0.refl (G:=G) (hmem y hu)
  by_cases hvy : v=y
  · subst v
    have e:=hleaf u (mem_of_mem_erase hu) had.symm
    exact (show f y=f u by simp [f,e]) ▸ Rc0.refl (G:=G) (hmem y hv)
  exact Rc0.adj (hmem u hu) (hmem v hv) (by simpa [f,huy,hvy] using had)
omit [Fintype V] [DecidableRel G.Adj] in
theorem qk2 (hby : b≠y) (hb : b∈A)
    (hleaf : ∀ v∈A,G.Adj y v→ v=b) (hu : u≠y) (hv : v≠y)
    (h : Rc0 G (A.erase w) u v) : Rc0 G ((A.erase y).erase w) u v:=by
  classical
  by_cases he : w=b
  · subst w
    exact stay (A:=A.erase b) (P:=(A.erase y).erase b)
      (fun i hi j hj had=>mem_erase.mpr ⟨ne_of_mem_erase hj,mem_erase.mpr
        ⟨fun e=>ne_of_mem_erase hi (hleaf i (mem_of_mem_erase (mem_of_mem_erase hi)) (e ▸ had.symm)),
          mem_of_mem_erase hj⟩⟩)
      (mem_erase.mpr ⟨ne_of_mem_erase h.left_mem,
        mem_erase.mpr ⟨hu,mem_of_mem_erase h.left_mem⟩⟩) h
  · simpa [hu,hv] using qz3 hby hb hleaf he h
omit [Fintype V] [DecidableRel G.Adj] in
theorem qaj8 (hby : b≠y) (hb : b∈A)
    (hleaf : ∀ v∈A,G.Adj y v→ v=b) (h : qx9 G A a y) (hay : a≠y) :
    qx9 G (A.erase y) a b:=by
  classical
  intro w hw hc
  have hsub : (A.erase y).erase w⊆A.erase w:=erase_subset_erase _ (erase_subset _ _)
  have hc' : ¬ Lk0 G (A.erase w):=fun hl=>hc fun v hv u hu =>
    qk2 hby hb hleaf (ne_of_mem_erase (mem_of_mem_erase hv))
      (ne_of_mem_erase (mem_of_mem_erase hu)) (hl v (hsub hv) u (hsub hu))
  have hall:=h w (mem_of_mem_erase hw) hc'
  have hwb : w≠b:=by
    rintro rfl
    apply hc (qa4 a fun v hv=>?_)
    rcases hall v (hsub hv) with hr|hr
    · exact (qk2 hby hb hleaf (ne_of_mem_erase (mem_of_mem_erase hv)) hay hr).symm
    · obtain ⟨d,hd,had⟩:=qi6 hr.symm (ne_of_mem_erase (mem_of_mem_erase hv)).symm
      exact (ne_of_mem_erase hd (hleaf d (mem_of_mem_erase hd) had)).elim
  intro v hv
  rcases hall v (hsub hv) with hr|hr
  · exact Or.inl (qk2 hby hb hleaf (ne_of_mem_erase (mem_of_mem_erase hv)) hay hr)
  · exact Or.inr (by
      simpa [ne_of_mem_erase (mem_of_mem_erase hv)] using qz3 hby hb hleaf hwb hr)
omit [Fintype V] [DecidableRel G.Adj] in
theorem qab9 (hby : b≠y) (hb : b∈B) (hB : Ibo0 G (A.erase y) B)
    (hleaf : ∀ v∈A,G.Adj y v→ v=b) : Ibo0 G A B:=by
  refine ⟨hB.subset.trans (erase_subset _ _),hB.card,hB.linked,hB.erase_linked,?_⟩
  have hbA:=mem_of_mem_erase (hB.subset hb)
  intro v hv hvB
  by_cases h : v=y
  · subst v
    refine ⟨b,hb,fun u hu r=>?_⟩
    obtain ⟨d,hd,had⟩:=qi6 r (ne_of_mem_erase (hB.subset hu)).symm
    exact ne_of_mem_erase hd (hleaf d (mem_of_mem_erase hd) had)
  · obtain ⟨w,hw,hs⟩:=hB.separates v (mem_erase.mpr ⟨h,hv⟩) hvB
    exact ⟨w,hw,fun u hu r=>hs u hu
      (qk2 hby hbA hleaf h (ne_of_mem_erase (hB.subset hu)) r)⟩
end Chain
section Counterexample
variable (ih : Cb0 (Fintype.card V+G.edgeFinset.card))
    (hH : Ch0 G x y z q) (hq : True) (hf : ¬ Adm0 G x y q)
    (W : Wc0 G x y z)
include W
theorem qj1 {v : V} (hv : v∈W.C) : v≠x :=
  fun e=>qa1 W hv (e.symm ▸ W.core.x_mem_verts)
theorem qaj5 (hk : W.core.kind=.t3) : W.base.kind=.t3:=by
  have h:=W.h_mode
  cases he : W.isFlat with
  | none=>rw [he] at h;exact h.1 ▸ hk
  | some t=>rw [he] at h;exact h.1.1
include ih hH hq hf in
theorem qi1 {B : Finset V} {b s : V} (hs : W.core.S={s})
    (hB : Fb0 G W.C y z B b) :
    (∀ u∈B.erase b,∀ t∈W.core.T,¬ G.Adj u t) ∧
    (∃ u∈B.erase b,G.Adj u x)∧(∃ u∈B.erase b,G.Adj u s):=by
  classical
  obtain ⟨hT,-,hc⟩:=qa6 ih hH hq hf W hB
  let K:=qc5 G B (insert x W.core.S) b
  have hK : K=insert x W.core.S :=
    eq_of_subset_of_card_le (filter_subset _ _) (by
      rw [hs]
      exact (card_insert_le x {s}).trans (by simpa using hc))
  exact ⟨hT,(mem_filter.mp (hK.symm ▸ mem_insert_self x W.core.S : x∈K)).2,
    (mem_filter.mp (hK.symm ▸ mem_insert_of_mem
      (hs.symm ▸ mem_singleton_self s) : s∈K)).2⟩
include hH in
theorem qk9 {v : V} (hv : v∈W.C) (hy : v≠y) (hz : z≠some v) :
    q+1≤ G.degree v :=
  hH.2.2.2 v (qj1 W hv) hy hz
include ih hH hq hf in
theorem qam4 {s zv : V} (hs : W.core.S={s}) (hk : W.core.kind=.t3)
    (hz : z=some zv) (hzC : zv∈W.C) (hzy : zv≠y) :
    ∃ v∈W.C.erase y,∃ t∈W.core.T,G.Adj v t:=by
  classical
  by_contra hn
  let D:=W.C.erase y
  let A:=Dᶜ
  let H:=G ⊔ edge x y
  have hcore : W.core.verts⊆A:=fun v hv =>
    mem_compl.mpr fun h=>qa1 W (mem_of_mem_erase h) hv
  have hx:=hcore W.core.x_mem_verts
  have hy : y∈A:=mem_compl.mpr (notMem_erase _ _)
  have hsS : s∈W.core.S:=hs.symm ▸ mem_singleton_self s
  have hS:=hcore (W.core.S_subset_verts hsS)
  have hout : ∀ a∈D,∀ b,G.Adj a b→ b∉D→ b=x∨b=y∨b=s:=by
    intro a ha b hab hb
    rcases qh9 W (mem_of_mem_erase ha) hab with hbC|hbK
    · exact Or.inr (Or.inl (by simpa [D,hbC] using hb))
    · rw [Cc0.mem_verts,hs,mem_singleton] at hbK
      rcases hbK with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact (hn ⟨a,ha,b,h,hab⟩).elim
  obtain ⟨v,hv,t,ht,hvt⟩:=qp5 ih hH hq hf W (by simp [hs])
  have hyt : G.Adj y t:=by
    by_cases he : v=y
    · exact he ▸ hvt
    · exact (hn ⟨v,mem_erase.mpr ⟨he,hv⟩,t,ht,hvt⟩).elim
  have hT : W.core.T⊆A:=fun _ ht=>hcore (W.core.T_subset_verts ht)
  have htS : ∀ t∈W.core.T,t≠s:=fun t ht e =>
    disjoint_left.mp W.core.disj hsS (e ▸ ht)
  have htY : ∀ t∈W.core.T,t≠y:=fun _ ht e=>W.core.y_notMem_T (e ▸ ht)
  have htX : ∀ t∈W.core.T,t≠x:=fun _ ht e=>W.core.x_notMem_T (e ▸ ht)
  have hc : 2 < A.card:=by
    have h:=card_le_card (insert_subset hx hT)
    rw [card_insert_of_notMem W.core.x_notMem_T] at h
    have:=W.core.two_le_T
    omega
  have hlinked (w : V) (_ : w∈A) : Lk0 H (A.erase w):=by
    let r:=if x=w then y else x
    have hr : r∈A.erase w:=by
      by_cases e : x=w
      · simpa [r,e] using (mem_erase.mpr ⟨fun h=>W.core.x_ne_y (e.trans h.symm),hy⟩ : y∈A.erase w)
      · simp [r,e,hx]
    have hgate (b : V) (hb : b∈A.erase w) (he : b=x∨b=y∨b=s) :
        Rc0 H (A.erase w) r b:=by
      rcases he with rfl|rfl|rfl
      · have e:=ne_of_mem_erase hb
        simpa [r,e] using (Rc0.refl (G:=H) hb)
      · by_cases e : x=w
        · simpa [r,e] using (Rc0.refl (G:=H) hb)
        · exact Rc0.adj (by simpa [r,e] using hr) hb
            (by simp [H,r,e,edge_adj,W.core.x_ne_y])
      · by_cases e : x=w
        · have htt : t∈A.erase w:=mem_erase.mpr ⟨by simpa [← e] using htX t ht,hT ht⟩
          exact (Rc0.adj hr htt (by simpa [r,e,H] using (Or.inl hyt :
            G.Adj y t∨(edge x y).Adj y t))).trans
            (Rc0.adj htt hb (Or.inl ((W.core.shape3 hk).2.2.2.2.2 b hsS t ht).symm))
        · obtain ⟨u,hu,huw⟩:=exists_mem_ne
            (by have:=W.core.two_le_T;omega : 1 < W.core.T.card) w
          have hu':=mem_erase.mpr ⟨huw,hT hu⟩
          exact (Rc0.adj hr hu' (by simpa [r,e,H] using (Or.inl
            ((W.core.shape3 hk).2.2.1 u hu) : G.Adj x u∨(edge x y).Adj x u))).trans
            (Rc0.adj hu' hb (Or.inl ((W.core.shape3 hk).2.2.2.2.2 b hsS u hu).symm))
    let f (v : V):=if v∈D then r else v
    have hkeep (v : V) (hv : v∈univ.erase w) (h : v∉D) : v∈A.erase w :=
      mem_erase.mpr ⟨ne_of_mem_erase hv,mem_compl.mpr h⟩
    intro a ha b hb
    have hab:=(kConn_two_iff.mp W.hK).2 w a (by simp [ne_of_mem_erase ha])
      b (by simp [ne_of_mem_erase hb])
    have h:=qz0 (H:=H) (B:=A.erase w) (f:=f) hab
      (fun v hv=>by
        by_cases h : v∈D
        · simpa [f,h] using hr
        · simpa [f,h] using hkeep v hv h)
      (fun u hu v hv huv=>by
        by_cases h₁ : u∈D <;> by_cases h₂ : v∈D
        · simpa [f,h₁,h₂] using (Rc0.refl (G:=H) hr)
        · simpa [f,h₁,h₂] using hgate v (hkeep v hv h₂) (hout u h₁ v huv h₂)
        · simpa [f,h₁,h₂] using (hgate u (hkeep u hu h₁) (hout v h₂ u huv.symm h₁)).symm
        · simpa [f,h₁,h₂] using Rc0.adj (G:=H) (hkeep u hu h₁) (hkeep v hv h₂) (Or.inl huv))
    simpa [f,mem_compl.mp (mem_of_mem_erase ha),
      mem_compl.mp (mem_of_mem_erase hb)] using h
  have hzD : zv∈D:=mem_erase.mpr ⟨hzy,hzC⟩
  have hm:=card_lt_of_notMem (s:=A) (notMem_compl.mpr hzD)
  apply hf (qm2 (induce_call (ih.toAt hq) A hx hy (some s) hH.1
    (qb4 W.core.x_ne_y hc hlinked hx hy) (by omega) ?_
    ⟨t,hT ht,htX t ht,htY t ht,by simpa using (htS t ht).symm⟩))
  intro u hu hux huy hus
  have hus' : u≠s:=fun e=>hus (congrArg some e.symm)
  have huz : z≠some u:=fun e=>mem_compl.mp hu ((Option.some.inj (hz.symm.trans e)) ▸ hzD)
  refine ⟨hH.2.2.2 u hux huy huz,fun v huv=>mem_compl.mpr fun hv=>?_⟩
  rcases hout v hv u huv.symm (mem_compl.mp hu) with h|h|h
  exacts [hux h,huy h,hus' h]
omit W [Fintype V] [DecidableRel G.Adj] in
theorem qag7 {A : Finset V} {r b : V} (hr : r∉A) (hb : b∈A)
    (hc : 2≤ A.card) (hl : Lk0 G A) (her : ∀ w∈A,Lk0 G (A.erase w))
    (ha : ∃ u∈A.erase b,G.Adj u r) :
    Rt0 (G.induce (↑(insert r A) : Set V))
      ⟨r,mem_insert_self _ _⟩ ⟨b,mem_insert_of_mem hb⟩:=by
  classical
  refine qb4 (s:=insert r A) (x:=r) (y:=b) (fun e=>hr (e.symm ▸ hb))
    (by rw [card_insert_of_notMem hr];omega) (fun w hw=>?_) _ _
  by_cases he : w=r
  · subst w
    simpa [erase_insert hr] using hl.mono_graph (H:=G ⊔ edge r b) le_sup_left
  have hwA:=(mem_insert.mp hw).resolve_left he
  have hD:=(her w hwA).mono_graph (H:=G ⊔ edge r b) le_sup_left
  rw [erase_insert_of_ne (Ne.symm he)]
  by_cases hwb : w=b
  · subst w
    obtain ⟨u,hu,had⟩:=ha
    exact qe6 hD hu (Or.inl had.symm)
  · exact qe6 hD (mem_erase.mpr ⟨Ne.symm hwb,hb⟩)
      (Or.inr (by simp [edge_adj,show r≠b from fun e=>hr (e.symm ▸ hb)]))
include ih hH hq hf in
theorem qam3 {B : Finset V} {b s : V} (hs : W.core.S={s})
    (hB : Fb0 G W.C y z B b)
    (hclosed : ∀ u∈B.erase b,¬ Ici0 G W.C u)
    (hy : y∉B.erase b) (hz : ∀ u∈B.erase b,z≠some u) : False:=by
  classical
  obtain ⟨hT,hxA,hsA⟩:=qi1 ih hH hq hf W hs hB
  have hq3:=qb6 ih hH hq hf
  have hsS : s∈W.core.S:=hs.symm ▸ mem_singleton_self s
  have hnv (u : V) (hu : u∈B.erase b) (v : V) (had : G.Adj u v) :
      v∈B∨v=x∨v=s:=by
    rcases qh9 W (hB.block.subset (mem_of_mem_erase hu)) had with hv|hv
    · exact Or.inl (by
        by_contra hn
        exact hclosed u hu ((qa7 (linked W) hB.block
          (mem_of_mem_erase hu)).mp ⟨v,hv,hn,had⟩))
    · rw [Cc0.mem_verts,hs,mem_singleton] at hv
      exact Or.inr (hv.imp_right (fun h=>h.resolve_right fun ht=>hT u hu v ht had))
  have hdeg (u : V) (hu : u∈B.erase b) : q+1≤ G.degree u :=
    qk9 hH W (hB.block.subset (mem_of_mem_erase hu)) (fun e=>hy (e ▸ hu)) (hz u hu)
  have hxB : x∉B:=fun h=>qa1 W (hB.block.subset h) W.core.x_mem_verts
  have hsB : s∉B:=fun h=>qa1 W (hB.block.subset h) (W.core.S_subset_verts hsS)
  obtain ⟨u,hu,hux⟩:=hxA
  have h3 : 2 < B.card:=by
    have hsub : G.neighborFinset u⊆insert x (insert s (B.erase u)):=by
      intro v hv
      have had:=(G.mem_neighborFinset _ _).mp hv
      rcases hnv u hu v had with h|rfl|rfl
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨had.ne.symm,h⟩))
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_self _ _)
    have hc:=card_le_card hsub
    rw [card_neighborFinset_eq_degree] at hc
    have h₁:=card_insert_le x (insert s (B.erase u))
    have h₂:=card_insert_le s (B.erase u)
    have h₃:=card_erase_add_one (mem_of_mem_erase hu)
    have:=hdeg u hu
    omega
  obtain ⟨t,ht⟩:=card_pos.mp (show 0 < W.core.T.card by have:=W.core.two_le_T;omega)
  have hxne : x≠s:=fun e=>W.core.x_notMem_S (e ▸ hsS)
  have htX : t≠x:=fun e=>W.core.x_notMem_T (e ▸ ht)
  have htS : t≠s:=fun e=>disjoint_left.mp W.core.disj hsS (e ▸ ht)
  have htB : t∉B:=fun h=>qa1 W (hB.block.subset h) (W.core.T_subset_verts ht)
  obtain ⟨n,p,hp,-,hps⟩:=route hB.exit_reach
  have finish (A : Finset V) (hBA : B⊆A) (hA : A⊆insert s B)
      (hAl : Lk0 G A) (hAe : ∀ w∈A,Lk0 G (A.erase w)) (e : Option V)
      (hdeg' : ∀ u∈insert x A,u≠x→ u≠b→ e≠some u →
        q+1≤ G.degree u∧∀ v,G.Adj u v→ v∈insert x A)
      (hw : ∃ u∈B.erase b,e≠some u) : False:=by
    have hxA' : x∉A:=fun h=>(mem_insert.mp (hA h)).elim hxne hxB
    have hc : 2≤ A.card:=hB.block.card.trans (card_le_card hBA)
    have hxE : ∃ u∈A.erase b,G.Adj u x:=by
      exact ⟨u,erase_subset_erase _ hBA hu,hux⟩
    have hm : (insert x A).card < Fintype.card V:=card_lt_of_notMem (fun h =>
      (mem_insert.mp h).elim htX (fun h=>(mem_insert.mp (hA h)).elim htS htB))
    obtain ⟨v,hv,hve⟩:=hw
    have hP:=induce_call (ih.toAt hq) (insert x A) (mem_insert_self _ _)
      (mem_insert_of_mem (hBA hB.exit_mem)) e hH.1
      (qag7 hxA' (hBA hB.exit_mem) hc hAl hAe hxE) (by omega) hdeg'
      ⟨v,mem_insert_of_mem (hBA (mem_of_mem_erase hv)),
        qj1 W (hB.block.subset (mem_of_mem_erase hv)),
        ne_of_mem_erase hv,hve⟩
    exact hf (qr4 hP p hp fun v hv hvi=>by
      have hh:=mem_sdiff.mp (hps v hv)
      rcases mem_insert.mp hvi with rfl|hvA
      · exact (qa1 W hh.1 W.core.x_mem_verts).elim
      · rcases mem_insert.mp (hA hvA) with rfl|hvB
        · exact (qa1 W hh.1 (W.core.S_subset_verts hsS)).elim
        · exact not_not.mp (fun h=>hh.2 (mem_erase.mpr ⟨h,hvB⟩)))
  by_cases hS : 2≤ (G.neighborFinset s∩B).card
  · have hAl : Lk0 G (insert s B):=by
      obtain ⟨u,hu,had⟩:=hsA
      exact qe6 hB.block.linked (mem_of_mem_erase hu) had.symm
    have hAe : ∀ w∈insert s B,Lk0 G ((insert s B).erase w):=by
      intro w hw
      by_cases he : w=s
      · subst w
        simpa [erase_insert hsB] using hB.block.linked
      · have hwB:=(mem_insert.mp hw).resolve_left he
        obtain ⟨v,hv,hvw⟩:=exists_mem_ne (by omega :
          1 < (G.neighborFinset s∩B).card) w
        obtain ⟨had,hvB⟩:=mem_neighbors_in.mp hv
        rw [erase_insert_of_ne (Ne.symm he)]
        exact qe6 (hB.block.erase_linked w hwB) (mem_erase.mpr ⟨hvw,hvB⟩) had
    refine finish (insert s B) (subset_insert _ _) subset_rfl hAl hAe (some s) ?_
      ⟨u,hu,by simpa using (qa0 (mem_of_mem_erase hu) hsB).symm⟩
    intro v hv hvx hvb hvs
    have hvB:=(mem_insert.mp ((mem_insert.mp hv).resolve_left hvx)).resolve_left
      (fun e=>hvs (congrArg some e.symm))
    have hv':=mem_erase.mpr ⟨hvb,hvB⟩
    exact ⟨hdeg v hv',fun w had=>by
      rcases hnv v hv' w had with h|rfl|rfl
      · exact mem_insert_of_mem (mem_insert_of_mem h)
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_self _ _)⟩
  · obtain ⟨v,hv,hva⟩:=hsA
    have hvN:=mem_neighbors_in.mpr ⟨hva.symm,mem_of_mem_erase hv⟩
    have hc:=card_erase_add_one hB.exit_mem
    obtain ⟨w,hw,hwv⟩:=exists_mem_ne (by omega : 1 < (B.erase b).card) v
    refine finish B subset_rfl (subset_insert _ _) hB.block.linked hB.block.erase_linked
      (some v) ?_ ⟨w,hw,by simpa using hwv.symm⟩
    intro a ha hax hab hav
    have haB:=(mem_insert.mp ha).resolve_left hax
    have ha':=mem_erase.mpr ⟨hab,haB⟩
    refine ⟨hdeg a ha',fun w had=>?_⟩
    rcases hnv a ha' w had with h|rfl|he
    · exact mem_insert_of_mem h
    · exact mem_insert_self _ _
    · subst w
      exact (hav (congrArg some (card_le_one.mp (by omega :
        (G.neighborFinset s∩B).card≤ 1) v hvN a (mem_neighbors_in.mpr ⟨had.symm,haB⟩)))).elim
include ih hH hq hf in
theorem qad4 {s : V} (hs : W.core.S={s}) (hk : W.core.kind=.t3) :
    ∃ v∈W.C,z=some v∧v≠y∧qx9 G W.C v y:=by
  classical
  have hy:=qc2 W
  have hL:=linked W
  obtain ⟨u,hu,huy,huz⟩:=W.hC_nontriv
  have hC : 2≤ W.C.card:=one_lt_card.mpr ⟨u,hu,y,hy,huy⟩
  have hcut : ∃ w∈W.C,¬ Lk0 G (W.C.erase w):=by
    by_contra hn
    push Not at hn
    have hB : Fb0 G W.C y z W.C y :=
      ⟨⟨subset_rfl,hC,hL,hn,fun _ hv hn=>(hn hv).elim⟩,hy,
       Rc0.refl (mem_sdiff.mpr ⟨hy,notMem_erase _ _⟩),
       z,fun v hv hm=>(hm.resolve_left (fun h=>h.2 (hn v h.1))).resolve_left (ne_of_mem_erase hv),
       u,mem_erase.mpr ⟨huy,hu⟩,huz⟩
    by_cases hz : ∃ v∈W.C.erase y,z=some v
    · obtain ⟨v,hv,hz⟩:=hz
      obtain ⟨w,hw,t,ht,had⟩:=qam4 ih hH hq hf W hs hk hz
        (mem_of_mem_erase hv) (ne_of_mem_erase hv)
      exact (qi1 ih hH hq hf W hs hB).1 w hw t ht had
    · exact qam3 ih hH hq hf W hs hB (fun v _ h=>h.2 (hn v h.1))
        (notMem_erase _ _) (fun v hv e=>hz ⟨v,hv,e⟩)
  have hcover (w : V) (hw : w∈W.C) (a : V) (ha : a∈W.C.erase w) :
      Rc0 G (W.C.erase w) a y∨∃ v,z=some v∧Rc0 G (W.C.erase w) a v:=by
    by_contra hn
    obtain ⟨P,hP,haP,hcl,hr⟩:=qg2 (G:=G) _ ha
    obtain ⟨B,b,hB,hb,_,hi,hclose⟩:=qz4 hL hw hP ⟨a,haP⟩ hcl
    have hyB : y∉B.erase b:=fun hy=>hn (Or.inl (hr y (hi hy)))
    have hzB : ∀ v∈B.erase b,z≠some v :=
      fun v hv e=>hn (Or.inr ⟨v,e,hr v (hi hv)⟩)
    have hncut:=qag9 hL hB hclose
    obtain ⟨v,hv⟩:=qi0 hb hB.card
    have hF : Fb0 G W.C y z B b :=
      ⟨hB,hb,qad7 hL (hB.subset hb) hy hyB hclose,none,
        fun u hu e=>(e.elim (hncut u hu) (fun e =>
          e.elim (fun e=>hyB (e ▸ hu)) (hzB u hu))).elim,v,hv,by simp⟩
    exact qam3 ih hH hq hf W hs hF hncut hyB hzB
  obtain ⟨w,hw,hbad⟩:=hcut
  have hreach : ∃ a∈W.C.erase w,¬ Rc0 G (W.C.erase w) a y:=by
    by_contra! hn
    exact hbad (qa4 y fun a ha=>(hn a ha).symm)
  obtain ⟨a,ha,hn⟩:=hreach
  obtain ⟨v,hz,hv⟩:=(hcover w hw a ha).resolve_left hn
  refine ⟨v,mem_of_mem_erase hv.right_mem,hz,fun e=>?_,?_⟩
  · exact hn (e ▸ hv)
  · intro c hc _ u hu
    rcases hcover c hc u hu with hr|⟨v',hz',hr⟩
    · exact Or.inr hr
    · exact Or.inl ((Option.some.inj (hz'.symm.trans hz)) ▸ hr)
omit W in
theorem qac7 {B : Finset V} (u : ↥(B : Set V)) :
    (G.induce (B : Set V)).degree u=(G.neighborFinset u.1∩B).card:=by
  classical
  rw [← card_neighborFinset_eq_degree]
  refine card_bij (fun v _=>v.1) (fun v hv=>?_) (fun _ _ _ _ h=>Subtype.ext h) ?_
  · exact mem_neighbors_in.mpr ⟨((G.induce (B : Set V)).mem_neighborFinset u v).mp hv,v.2⟩
  · intro v hv
    obtain ⟨h,hvB⟩:=mem_neighbors_in.mp hv
    exact ⟨⟨v,hvB⟩,((G.induce (B : Set V)).mem_neighborFinset u _).mpr h,rfl⟩
include ih hH hq hf in
theorem qaq4 {A B : Finset V} {a b v t : V} {k : ℕ}
    (hk : W.core.kind=.t3) (hell : W.core.ell=1)
    (hA : A⊆W.C) (hyA : y∈A→ y=b)
    (hB : Ibo0 G W.C B) (hc : 2 < B.card)
    (ha : a∈B) (hb : b∈B) (hab : a≠b)
    (hord : ∀ u∈B,u≠a→ u≠b→ u≠y∧z≠some u∧¬ Ici0 G W.C u)
    (hS : Pi0 G ({b,y} : Finset V) b y k) (hyB : y∈B→ y=b)
    (hR : Rc0 G (A\B.erase a) v a) (ht : t∈W.core.T) (hvt : G.Adj v t) : False:=by
  classical
  let I:=G.induce (B : Set V)
  let a' : ↥(B : Set V):=⟨a,ha⟩
  let b' : ↥(B : Set V):=⟨b,hb⟩
  have hroot : Rt0 I a' b':=qb4 hab hc
    (fun w hw=>(hB.erase_linked w hw).mono_graph le_sup_left) ha hb
  obtain ⟨w,hw,hwa,hwb⟩:=qv5 hc a b
  have hcard : Fintype.card ↥(B : Set V)=B.card:=by simp
  have hm : B.card < Fintype.card V:=card_lt_of_notMem
    (fun hx=>qa1 W (hB.subset hx) W.core.x_mem_verts)
  have he:=qh0 (G:=G) (H:=I) Subtype.val Subtype.val_injective (fun _ _ h=>h)
  have hq3:=qb6 ih hH hq hf
  have hd:=(qd7 ih hH hq hf W).2
  have hI : Ch0 I a' b' none (q - 1):=by
    refine ⟨by omega,hroot,⟨⟨w,hw⟩,fun e=>hwa (congrArg Subtype.val e),
      fun e=>hwb (congrArg Subtype.val e),by simp⟩,?_⟩
    intro u hua hub _
    obtain ⟨huy,huz,hcut⟩:=hord u.1 u.2 (fun e=>hua (Subtype.ext e)) (fun e=>hub (Subtype.ext e))
    have hsub : G.neighborFinset u.1∩W.C⊆G.neighborFinset u.1∩B:=by
      intro p hp
      obtain ⟨had,hpC⟩:=mem_neighbors_in.mp hp
      exact mem_neighbors_in.mpr ⟨had,by
        by_contra hn
        exact hcut ((qa7 (linked W) hB u.2).mp ⟨p,hpC,hn,had⟩)⟩
    have hc':=card_le_card hsub
    have hdeg:=qk9 hH W (hB.subset u.2) huy huz
    have hsplit:=qj4 W (hB.subset u.2)
    have hExt:=hd u.1 (hB.subset u.2) huy huz hcut
    rw [qac7]
    omega
  obtain ⟨l,d,hl,hstep,hP⟩:=ih _ I a' b' none (q - 1) (by omega) (by rw [hcard];omega) hI
  have hFam : qan7 G B a b (q - 1):=⟨l,d,hl,hstep,fun i=>by
    obtain ⟨p,hp,hpl⟩:=hP i
    obtain ⟨p',hp',hl',-,hs⟩:=qd3 (G:=G) (B : Set V) hp
    exact ⟨p',hp',hl'.trans hpl,fun u hu=>hs u hu⟩⟩
  have hFam':=qah2 hFam hS
    (fun u hu hu'=>by
      rcases mem_insert.mp hu' with h|h
      · exact h
      · have e:=mem_singleton.mp h
        exact e.trans (hyB (e ▸ hu)))
    (subset_insert y B) (insert_subset (mem_insert_of_mem hb)
      (singleton_subset_iff.mpr (mem_insert_self _ _)))
  obtain ⟨l',d',hl',hstep',hQ⟩:=hFam'
  obtain ⟨n,hn⟩:=route hR
  have htn : t∉A\B.erase a:=fun h =>
    qa1 W (hA (mem_sdiff.mp h).1) (W.core.T_subset_verts ht)
  have htPath:=hn.cons hvt.symm htn
  let U:=W.core.verts∪(A\B.erase a)
  let D:=(insert y B).erase a
  have hdis : Disjoint U D:=disjoint_left.mpr fun u hu hd=>by
    have hD:=mem_of_mem_erase hd
    rcases mem_union.mp hu with h|h
    · exact qa1 W ((mem_insert.mp hD).elim (· ▸ qc2 W) (fun h=>hB.subset h)) h
    · have h':=mem_sdiff.mp h
      have huB:=(mem_insert.mp hD).elim (fun e=>(e.trans (hyA (e ▸ h'.1))).symm ▸ hb) id
      exact h'.2 (mem_erase.mpr ⟨ne_of_mem_erase hd,huB⟩)
  have hCore (i : Fin 2) : Pi0 G U x a (1+(n+1)+i.val*2):=by
    have hi:=ql5 W.core hk ht (Fin.cast (by omega : 2=W.core.ell+1) i)
    have hi' : Pi0 G W.core.verts x t (1+2*i.val):=by simpa using hi
    refine (qai7 hi' htPath (fun u hu hu'=>(mem_insert.mp hu').resolve_right fun h =>
      qa1 W (hA (mem_sdiff.mp h).1) hu) subset_union_left ?_).len (by omega)
    exact insert_subset (mem_union_left _ (W.core.T_subset_verts ht)) subset_union_right
  apply hf
  have hjoin : Adm0 G x y (2+(q - 1) - 1):=qae9 (G:=G) (x:=x) (y:=y) (p:=2) (n:=q - 1)
    (a:=1+(n+1)) (d:=2) (b:=l') (e:=d') (by omega) (by omega)
    (by omega) (Or.inr rfl) hstep' (fun i=>⟨a,by
      rw [show insert a D=insert y B from insert_erase (mem_insert_of_mem ha)]
      exact hQ i,hCore⟩) hdis
  exact qc0 (by omega) hjoin
include ih hH hq hf in
theorem qs2 {s : V} {A B : Finset V} {zv a b : V} {k : ℕ}
    (hs : W.core.S={s}) (hk : W.core.kind=.t3) (hell : W.core.ell=1)
    (hz : z=some zv) (hAs : A⊆W.C) (hAl : Lk0 G A) (hyA : y∈A→ y=b)
    (hcl : ∀ u∈A,u≠b→ ∀ v∈W.C,G.Adj u v→ v∈A)
    (hB : Terminal G A zv b B a) (hBC : Ibo0 G W.C B) (hc : 2 < B.card)
    (hpath : Pi0 G ({b,y} : Finset V) b y k) :
    ∀ v∈A.erase b,∀ t∈W.core.T,¬ G.Adj v t:=by
  classical
  have hb:=mem_of_mem_erase hB.root
  have hba:=ne_of_mem_erase hB.root
  have hyB : y∈B→ y=b:=fun h=>hyA (hB.block.subset h)
  have hord (u : V) (hu : u∈B) (hua : u≠a) (hub : u≠b) :
      u≠y∧z≠some u∧¬ Ici0 G W.C u:=by
    refine ⟨fun h=>hub (h.trans (hyB (h ▸ hu))),fun h=>?_,fun h=>?_⟩
    · exact hB.upstream ((Option.some.inj (h.symm.trans hz)) ▸ mem_erase.mpr ⟨hua,hu⟩)
    · obtain ⟨v,hv,hvB,had⟩:=(qa7 (linked W) hBC hu).mpr h
      exact hvB (hB.closed u (mem_erase.mpr ⟨hua,hu⟩) v (hcl u (hB.block.subset hu) hub v hv had) had)
  obtain ⟨u,hu,hua,hub⟩:=qv5 hc a b
  have hFB : Fb0 G W.C y z B b:=by
    refine ⟨hBC,hb,?_,some a,fun v hv hm=>?_,u,mem_erase.mpr ⟨hub,hu⟩,
      fun e=>hua (Option.some.inj e).symm⟩
    · obtain ⟨p,-,-,hp⟩:=hpath
      refine ⟨p,fun v hv=>?_⟩
      rcases mem_insert.mp (hp v hv) with rfl|h
      · exact mem_sdiff.mpr ⟨hBC.subset hb,notMem_erase _ _⟩
      · obtain rfl:=mem_singleton.mp h
        exact mem_sdiff.mpr ⟨qc2 W,fun h =>
          ne_of_mem_erase h (hyB (mem_of_mem_erase h))⟩
    · by_cases e : v=a
      · exact congrArg some e.symm
      · obtain ⟨hy,hz,hc⟩:=hord v (mem_of_mem_erase hv) e (ne_of_mem_erase hv)
        exact (hm.elim hc (fun h=>h.elim hy hz)).elim
  intro v hv t ht had
  by_cases hvB : v∈B
  · exact (qi1 ih hH hq hf W hs hFB).1 v
      (mem_erase.mpr ⟨ne_of_mem_erase hv,hvB⟩) t ht had
  · exact qaq4 ih hH hq hf W hk hell hAs hyA hBC hc hB.entry hb hba.symm hord hpath hyB
      (qad7 hAl (hB.block.subset hB.entry) (mem_of_mem_erase hv)
        (fun h=>hvB (mem_of_mem_erase h)) hB.closed).symm ht had
omit W [Fintype V] [DecidableRel G.Adj] in
theorem qp7 {A B : Finset V} {zv a b : V} (hB : Terminal G A zv b B a)
    (hc : B.card≤ 2) : G.Adj b a∧∀ v∈A,G.Adj b v→ v=a:=by
  have hb:=mem_of_mem_erase hB.root
  have hba:=ne_of_mem_erase hB.root
  have hEq : B={a,b}:=(eq_of_subset_of_card_le
    (insert_subset hB.entry (singleton_subset_iff.mpr hb))
    (by rw [card_pair hba.symm];exact hc)).symm
  have h (v : V) (hv : v∈B) (had : G.Adj b v) : v=a :=
    (show v=a∨v=b by simpa [hEq] using hv).resolve_right had.ne.symm
  obtain ⟨v,hv,had⟩:=qi6 (hB.block.linked b hb a hB.entry) hba
  exact ⟨h v hv had ▸ had,fun v hv had=>h v (hB.closed b hB.root v hv had) had⟩
omit W [Fintype V] [DecidableRel G.Adj] in
theorem qm0 {A B : Finset V} {b c : V} (hB : Ibo0 G A B)
    (hb : b∈B) (h : ∀ v∈B,G.Adj b v→ v=c) : B.card≤ 2:=by
  by_contra! hcard
  obtain ⟨v,hv,hvb,hvc⟩:=qv5 hcard b c
  obtain ⟨w,hw,hbw⟩:=qi6 (hB.linked b hb v hv) hvb.symm
  have hwc:=h w hw hbw
  have hc : c∈B:=hwc ▸ hw
  obtain ⟨d,hd,hbd⟩:=qi6
    (hB.erase_linked c hc b (mem_erase.mpr ⟨hwc ▸ hbw.ne,hb⟩)
      v (mem_erase.mpr ⟨hvc,hv⟩)) hvb.symm
  exact ne_of_mem_erase hd (h d (mem_of_mem_erase hd) hbd)
include ih hH hq hf in
theorem qt0 : False:=by
  classical
  obtain ⟨hk,hell⟩:=qc6 ih hH hq hf W
  obtain ⟨s,hs⟩:=(qd7 ih hH hq hf W).1
  obtain ⟨zv,hzC,hz,hzy,hchain⟩:=qad4 ih hH hq hf W hs hk
  have hT:=qam4 ih hH hq hf W hs hk hz hzC hzy
  obtain ⟨B₁,b,hB₁⟩:=qal4 (linked W) hzC (qc2 W) hzy hchain
  by_cases h₁ : 2 < B₁.card
  · obtain ⟨v,hv,t,ht,had⟩:=hT
    exact qs2 ih hH hq hf W hs hk hell hz subset_rfl (linked W)
      (fun _=>rfl) (fun _ _ _ _ h _=>h) hB₁ hB₁.block h₁
      (Pi0.nil (mem_insert_self _ _)) v hv t ht had
  obtain ⟨hyb,hleaf⟩:=qp7 hB₁ (by omega)
  have hbC:=hB₁.block.subset hB₁.entry
  have hby:=hyb.ne.symm
  have hbz : b≠zv:=fun e=>qd5 ih hH hq hf zv hz
    (qj1 W hzC) hzy (e ▸ hyb)
  have hnxy:=qb3 ih hH hq hf
  have hrank (J : Cc0 G y x) : 3≤ J.kind.rank:=by
    have h:=W.hopt.2.1 J
    simpa [qaj5 W hk,Ck0.rank] using h
  obtain ⟨J⟩:=qu3 W.hK W.core.x_ne_y.symm (fun h=>hnxy h.symm)
  have hJ : J.kind=.t3:=by
    have h:=hrank J
    cases hj : J.kind <;> simp_all [Ck0.rank]
  have hdegxy:=(W.hopt.2.2 J (by rw [hJ,qaj5 W hk])).1
  obtain ⟨B,r,hFB⟩:=qb1 ih hH hq hf W
  obtain ⟨_,⟨u,hu,hux⟩,_⟩:=qi1 ih hH hq hf W hs hFB
  have huC:=hFB.block.subset (mem_of_mem_erase hu)
  have huT : u∉W.core.T:=fun h=>qa1 W huC (W.core.T_subset_verts h)
  have hxS : insert u W.core.T⊆G.neighborFinset x:=by
    refine insert_subset ((G.mem_neighborFinset _ _).mpr hux.symm) (fun t ht=>?_)
    exact (G.mem_neighborFinset _ _).mpr ((W.core.shape3 hk).2.2.1 t ht)
  have hdx:=card_le_card hxS
  rw [card_insert_of_notMem huT,card_neighborFinset_eq_degree] at hdx
  have hdy : W.core.T.card+1≤ G.degree y:=hdx.trans hdegxy
  have hY (v : V) (h : G.Adj y v) : v=b∨v=s∨v∈W.core.T:=by
    rcases qh9 W (qc2 W) h with hv|hv
    · exact Or.inl (hleaf v hv h)
    · rw [Cc0.mem_verts,hs,mem_singleton] at hv
      exact Or.inr (hv.resolve_left fun e=>hnxy (e ▸ h.symm))
  have hnoTri (v t : V) (hv : v≠x) (ht : t≠x)
      (h : G.Adj y v) (h' : G.Adj y t) (h'' : G.Adj v t) : False :=
    qg7 (fun J=>(by decide : 2≤ 3).trans (hrank J)) W.core.x_ne_y.symm h h' h'' hv ht
  have hys : ¬ G.Adj y s:=by
    intro h
    have hYt : ∃ t∈W.core.T,G.Adj y t:=by
      by_contra hn
      have hsub : G.neighborFinset y⊆({b,s} : Finset V):=fun v hv=>by
        have had:=(G.mem_neighborFinset _ _).mp hv
        exact mem_insert.mpr ((hY v had).imp_right fun h =>
          mem_singleton.mpr (h.resolve_right fun ht=>hn ⟨v,ht,had⟩))
      have hc:=card_le_card hsub
      rw [card_neighborFinset_eq_degree] at hc
      have h₂:=card_insert_le b ({s} : Finset V)
      rw [card_singleton] at h₂
      have:=W.core.two_le_T
      omega
    obtain ⟨t,ht,hyt⟩:=hYt
    have hsS : s∈W.core.S:=hs.symm ▸ mem_singleton_self s
    exact hnoTri s t (fun e=>W.core.x_notMem_S (e ▸ hsS)) (fun e=>W.core.x_notMem_T (e ▸ ht))
      h hyt ((W.core.shape3 hk).2.2.2.2.2 s hsS t ht)
  have hYs : G.neighborFinset y⊆insert b W.core.T:=by
    intro v hv
    have had:=(G.mem_neighborFinset _ _).mp hv
    exact mem_insert.mpr ((hY v had).imp_right fun h=>h.resolve_left fun e=>hys (e ▸ had))
  have hbT : b∉W.core.T:=fun h=>qa1 W hbC (W.core.T_subset_verts h)
  have hYeq : G.neighborFinset y=insert b W.core.T:=eq_of_subset_of_card_le hYs (by
    rwa [card_insert_of_notMem hbT,card_neighborFinset_eq_degree])
  have hyDeg : G.degree y=W.core.T.card+1:=by
    rw [← card_neighborFinset_eq_degree,hYeq,card_insert_of_notMem hbT]
  have hbnoT (t : V) (ht : t∈W.core.T) : ¬ G.Adj b t:=fun h =>
    hnoTri b t (qj1 W hbC) (fun e=>W.core.x_notMem_T (e ▸ ht)) hyb
      ((G.mem_neighborFinset _ _).mp (hYeq.symm ▸ mem_insert_of_mem ht)) h
  let A:=W.C.erase y
  have hAl : Lk0 G A:=by
    by_contra hn
    exact (qx0 hchain (qc2 W) hn).2.1 rfl
  have hbA : b∈A:=mem_erase.mpr ⟨hby,hbC⟩
  obtain ⟨B₂,c,hB₂⟩:=qal4 hAl (mem_erase.mpr ⟨hzy,hzC⟩) hbA hbz.symm
    (qaj8 hby hbC hleaf hchain hzy)
  by_cases h₂ : 2 < B₂.card
  · have hcutT:=qs2 ih hH hq hf W hs hk hell hz (erase_subset _ _) hAl
      (fun h=>(notMem_erase _ _ h).elim)
      (fun v hv hvb w hw had=>mem_erase.mpr ⟨fun e=>hvb (hleaf v
        (mem_of_mem_erase hv) (e ▸ had.symm)),hw⟩)
      hB₂ (qab9 hby (mem_of_mem_erase hB₂.root) hB₂.block hleaf)
      h₂ (Pi0.edge hyb.symm)
    obtain ⟨v,hv,t,ht,had⟩:=hT
    by_cases e : v=b
    · exact hbnoT t ht (e ▸ had)
    · exact hcutT v (mem_erase.mpr ⟨e,hv⟩) t ht had
  obtain ⟨hbc,hnext⟩:=qp7 hB₂ (by omega)
  have hcC:=mem_of_mem_erase (hB₂.block.subset hB₂.entry)
  have hcy:=ne_of_mem_erase (hB₂.block.subset hB₂.entry)
  have hcutb : Ici0 G W.C b:=⟨hbC,fun hl=>by
    obtain ⟨v,hv,had⟩:=qi6 (hl y (mem_erase.mpr ⟨hyb.ne,qc2 W⟩)
        c (mem_erase.mpr ⟨hbc.ne.symm,hcC⟩)) hcy.symm
    exact ne_of_mem_erase hv (hleaf v (mem_of_mem_erase hv) had)⟩
  have hub : u≠b:=by
    rintro rfl
    obtain ⟨e,he,v,hv,hv'⟩:=hFB.exception
    have heq:=he u hu (Or.inl hcutb)
    have huv : u≠v:=fun h=>hv' (heq.trans (congrArg some h))
    have hc₀:=one_lt_card.mpr ⟨u,hu,v,hv,huv⟩
    have hc₁:=card_erase_add_one hFB.exit_mem
    have hc₂ : B.card≤ 2:=by
      by_cases hyB : y∈B
      · exact qm0 hFB.block hyB (fun v hv=>hleaf v (hFB.block.subset hv))
      · exact qm0 hFB.block (mem_of_mem_erase hu) (fun v hv =>
          hnext v (mem_erase.mpr ⟨fun e=>hyB (e ▸ hv),hFB.block.subset hv⟩))
    omega
  have hXeq : G.neighborFinset x=insert u W.core.T:=(eq_of_subset_of_card_le hxS (by
    rw [card_insert_of_notMem huT,card_neighborFinset_eq_degree,← hyDeg]
    exact hdegxy)).symm
  have hbnoX : ¬ G.Adj b x:=fun h=>by
    have h':=(G.mem_neighborFinset x b).mpr h.symm
    rw [hXeq,mem_insert] at h'
    exact h'.elim hub.symm hbT
  have hbdeg:=qk9 hH W hbC hby
    (fun e=>hbz (Option.some.inj (e.symm.trans hz)))
  have hbN : G.neighborFinset b⊆({y,c,s} : Finset V):=by
    intro v hv
    have had:=(G.mem_neighborFinset _ _).mp hv
    rcases qh9 W hbC had with hvC|hvK
    · by_cases hvy : v=y
      · exact mem_insert.mpr (Or.inl hvy)
      · exact mem_insert.mpr (Or.inr (mem_insert.mpr
          (Or.inl (hnext v (mem_erase.mpr ⟨hvy,hvC⟩) had))))
    · rw [Cc0.mem_verts,hs,mem_singleton] at hvK
      rcases hvK with rfl|rfl|ht
      · exact (hbnoX had).elim
      · simp
      · exact (hbnoT v ht had).elim
  have hbcard:=card_le_card hbN
  rw [card_neighborFinset_eq_degree] at hbcard
  have h₃:=card_insert_le y ({c,s} : Finset V)
  have h₄:=card_insert_le c ({s} : Finset V)
  rw [card_singleton] at h₄
  have:=qb6 ih hH hq hf
  omega
end Counterexample
theorem coy_bound (N : ℕ) : Cb0 N:=by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro V _ _ G _ x y z q hq hm hH
    by_contra hf
    have hsmall:=ih _ hm
    rcases qu1 hsmall hH hq hf with ⟨⟨W⟩⟩|⟨⟨W⟩⟩
    · exact qt0 hsmall hH hq hf W
    · obtain ⟨hH',hf'⟩:=qm6 hsmall hH hq hf
      exact qt0 hsmall hH' hq hf' W
end Cf
theorem coy4 : COY4:=by
  intro V _ _ G _ x y z q hq hq4 hR hw hd
  exact Cf.coy_bound (Fintype.card V+G.edgeFinset.card+1)
    V G x y z q hq4 (Nat.lt_succ_self _) ⟨hq,hR,hw,hd⟩
end DeanK5
end M13

theorem deanRooted : OMA.R_Arxiv_2605_02731_dean_conjecture_R1_H3_R1.H2 := by
  intro k hk V _ _ H _ x y xy sz con cut high
  classical
  obtain ⟨z, hz⟩ : ∃ z : Option V, ∀ v, v ≠ x → v ≠ y → z ≠ some v → k ≤ H.degree v := by
    by_cases h : ∃ u, u ≠ x ∧ u ≠ y ∧ H.degree u < k
    · obtain ⟨u, ux, uy, hu⟩ := h
      refine ⟨some u, fun v vx vy hv => ?_⟩
      rcases high u v ux uy vx vy (fun e => hv (congrArg some e)) with h | h <;> omega
    · push Not at h
      exact ⟨none, fun v vx vy _ => h v vx vy⟩
  have hK : ∀ S : Finset V, S.card < 2 →
      ((H ⊔ SimpleGraph.edge x y).induce ((S : Set V)ᶜ)).Connected := by
    intro S hS
    rcases Nat.lt_succ_iff.1 hS |>.lt_or_eq with h0 | h1
    · rw [card_eq_zero.1 (by omega : S.card = 0), coe_empty, Set.compl_empty]
      exact (SimpleGraph.induceUnivIso _).connected_iff.2 con
    · obtain ⟨r, rfl⟩ := card_eq_one.1 h1
      have e : (({r} : Finset V) : Set V)ᶜ = {v | v ≠ r} := by ext; simp
      rw [e]; exact cut r
  have hw : ∃ v, v ≠ x ∧ v ≠ y ∧ z ≠ some v := by
    by_contra hc
    push Not at hc
    have hs : univ ⊆ ({x, y} ∪ z.toFinset : Finset V) := fun v _ => by
      by_cases vx : v = x
      · simp [vx]
      by_cases vy : v = y
      · simp [vy]
      simp [hc v vx vy]
    have h4 := card_le_card hs
    rw [card_univ] at h4
    have := card_union_le ({x, y} : Finset V) z.toFinset
    have := card_le_two (a := x) (b := y)
    have : z.toFinset.card ≤ 1 := by rcases z with _ | u <;> simp
    omega
  obtain ⟨a, d, -, hd, run⟩ := DeanK5.coy4 V H x y z (k-1) (by omega) trivial
    ⟨xy, by omega, hK⟩ hw (fun v vx vy hv => by have := hz v vx vy hv; omega)
  exact ⟨a, d, hd, fun i hi => by
    obtain ⟨p, hp, hl⟩ := run ⟨i, hi⟩
    exact ⟨p, hp, by rw [hl]; ring⟩⟩

theorem deanFive :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], 5 ≤ G.minDegree → ∃ m ∈ G.cycleLengths, 5 ∣ m := by
  apply DeanK5.deanFromCOY
  intro V _ _ G _ x y z q hq _
  exact DeanK5.coy4 V G x y z q hq trivial

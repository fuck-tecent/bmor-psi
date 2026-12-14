import Mathlib
import Conjectures.Erdos.P104.Part008

/-
Part of the port of ThVerg/open-math-agents pull request 269990 (commit c19bd9660dc4312f930cf59a0560577b1fa053fa,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P104.
-/


noncomputable section

section
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
namespace RC.FR
open Arrays
namespace Rtd
section
variable{L a δ:ℝ}{S:Pchs L a δ}{B:Rtd S}
namespace Draw
variable{D:S.Data}{G:Sched D.tests}{A:Anchor B G}
  {q:ℕ->Idx}{T:ℕ->ℕ}(Y:B.Draw)(C:Ch A)
lemma sparse(hr:S.traceTail B.root):(Y.phys C).SparseCoincidences:=by
 intro K ε hε
 obtain⟨T,ht⟩:=(evtTyp.mp ((A.locCtrs (fun q T=>(0:ℝ)<T∧0<Y.scale A q T∧Y.Fence A q T)
   (fun _ _ h=>h.positive.and ((Y.sclPos h).and (Y.prepFence h))) K)) _ (half_pos hε)).exists
 obtain⟨j,hj⟩:=S.traceSmall hr K T (half_pos hε)
 let M:=⌈((dyad j)^2)⁻¹⌉₊
 let Good:=fun q=>(0:ℝ)<T∧0<Y.scale A q T∧Y.Fence A q T
 let Many:=obs S.pl B.root (S.traceCls T j)
 refine⟨M,?_⟩
 filter_upwards[ht,hj] with R hn hk
 let W:=(box 0 (K*R)).filter (fun q=>¬Good q)∪(box 0 (K*R)).filter Many
 let E:Fset B.Nd:=W.subtype _
 refine⟨E,?_,?_⟩
 ·have he:E.card<=W.card:=card_le_card_of_injOn Subtype.val
   (fun p hp=>mem_subtype.mp hp) Subtype.val_injective.injOn
  apply le_trans (Nat.cast_le.mpr (he.trans (card_union_le _ _)))
  rw[Nat.cast_add]
  have h₁:(((box 0 (K*R)).filter (fun q=>¬Good q)).card:ℝ)<ε/2*(R:ℝ)^2:=by
   convert! hn using 5
  exact(add_le_add h₁.le hk).trans_eq (by ring)
 ·intro p hp hE r I
  have hu:p.val∉W:=fun hw=>hE (mem_subtype.mpr hw)
  have hg:Good p:=by_contra fun he=>hu (memUnL _ (memFilt.mpr ⟨hp,he⟩))
  have hm:¬Many p:=fun hm=>hu (memUnR _ (memFilt.mpr ⟨hp,hm⟩))
  have hh:=Ultrafilter.eventually_not.mpr
   (mt (B.obsAt (S.traceSites T j) p).mpr hm)
  let V:=I.filter fun l=>B.slp l=B.slp (B.rAt p r) ∧
    Y.offset l=Y.offset (B.rAt p r)
  have hc:=hg.2.2.count (p:=p) hg.1 hg.2.1 V (by
   intro l hl
   obtain⟨_,hs,ho⟩:=memFilt.mp hl
   rw[hs,ho]
   exact Y.inc p r)
  obtain⟨n,hv,he⟩:=(hc.and hh).exists
  have hle:(S.visibleAt T n (B.site p n):ℝ)<=((dyad j)^2)⁻¹:=not_lt.mp he
  exact hv.trans (Nat.cast_le (α:=ℝ) |>.mp (hle.trans (Nat.le_ceil _)))
end Draw
lemma Rich.phys{D:S.Data}{G:Sched D.tests}
  (h:B.Rich G)(ht:S.traceTail B.root):
  ∃P:B.Phys D,P.Geom∧P.SparseCoincidences ∧
   ∀J K:ℕ,∀ε:ℝ,0<ε->∀ᶠ t in typ J,P.Accurate t.2.2 t.1 K ε:=by
 let⟨A⟩:=h.anchor
 let⟨Y⟩:=B.drawing A
 let⟨C⟩:=Y.ch A
 exact⟨Y.phys C,Y.geom C,Y.sparse C ht,
  fun J K _ hε=>Y.typAccurate C J K hε⟩
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}(B:Rtd S)
variable(D:S.Data){d:ℕ}(v:B.Decor d)
def markVals(f:(F3->Fin d->ℝ)->ℝ):Idx->ℝ:=B.cls (fun p=>if B.sel D p then f (v∘B.rAt p) else 0)
structure MarkRegular:Prop where
 bdd:∃C:ℝ,0<C∧∀l,∀j,|v l j|<=C
 mks:∀f:(F3->Fin d->ℝ)->ℝ,Cts f ->
  ∃c:ℝ,Homog (B.markVals D v f) c ∧
   ((∀x,0<=f x)->∀p,B.sel D p->0<f (v∘B.rAt p)->0<c)
def Redraws:Prop:=
 ∀p,B.sel D p->∀j,detTest (B.slp∘B.rAt p) (fun r=>v (B.rAt p r) j)=0
def Spans:Prop:=∀θ:Fin d->ℝ,(∀l,B.live D l->∑ j,v l j*θ j=0)->θ=0
variable{B D v}
lemma Phys.Gen.regular{P:B.Phys D}(h:P.Gen v):B.MarkRegular D v:=by
 refine⟨h.bdd,?_⟩
 intro f hf
 let⟨c,hc,he⟩:=h.mks (fun x:F3->Ft d=>f (fun r=>(x r).1)) (hf.comp (continuous_pi fun r=>(continuous_apply r).fst))
 exact⟨c,hc,fun hp=>he (fun x=>hp _)⟩
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}(B:Rtd S)
variable(D:S.Data){d:ℕ}(v:B.Decor d)
def GoodNear(z:B.Nd->F3->ℝ) (q:Idx) (t:ℕ) (ε:ℝ):Prop:=
 (∀p:B.Nd,p.val∈box q t->B.sel D p ->
  |detTest (B.slp∘B.rAt p) (z p)|<=ε) ∧
 ∀p u:B.Nd,p.val∈box q t->u.val∈box q t ->
  ∀r:F3,B.rAt p r=B.rAt u r->B.live D (B.rAt p r) ->
   |z p r-z u r|<=ε
def FitsNear(C:ℝ)(z:B.Nd->F3->ℝ)(q:Idx)(t:ℕ)(ε:ℝ):Prop:=∃θ:Fin d->ℝ,(∀j,|θ j|<=C) ∧
 ∀p:B.Nd,p.val∈box q t->∀r:F3,B.live D (B.rAt p r) ->
  |z p r-∑ j,v (B.rAt p r) j*θ j|<=ε
def MostCtrs(J:ℕ) (E:ℕ->Set Idx) (P:ℕ->Idx->Prop):Prop:=
 ∀η:ℝ,0<η->∀ᶠ n in U,
  (((box (0,0) (J*n)).filter fun q=>q∈E n∧¬P n q).card:ℝ)<η*(n:ℝ)^2
def Reproduces:Prop:=∀K:ℝ,0<K->∃C:ℝ,0<C ∧
  ∀(J:ℕ)(E:ℕ->Set Idx)(z:ℕ->B.Nd->F3->ℝ),
   (∀ᶠ n in U,∀p r,|z n p r|<=K) ->
   (∀t:ℕ,∀ε:ℝ,0<ε->MostCtrs J E (fun n q=>B.GoodNear D (z n) q t ε)) ->
   ∀t:ℕ,∀ε:ℝ,0<ε->MostCtrs J E (fun n q=>B.FitsNear D v C (z n) q t ε)
end
end Rtd
end RC.FR
section
section
namespace RC.FR
open Arrays
namespace Arrays
variable{Ω:ℕ->Type*}[∀n,FinT (Ω n)][∀n,Nonempty (Ω n)]
  (T:Pl Ω){P:Root Ω->Prop}
structure Shield(T:Pl Ω) (P:Root Ω->Prop) (r:Root Ω):Prop where
 masks:∃A:ℕ->Mask Ω,
  (∀j s,¬obs T s (A j) (0,0)->P s) ∧
  ∀ᶠ j in atTop,∃c:ℝ,|c|<=dyad j ∧
   Homog (fun p=>gate (obs T r (A j) p)) c
omit [∀n,FinT (Ω n)][∀n,Nonempty (Ω n)] in
lemma obsZero(s:Root Ω)(A:Mask Ω):obs T s A (0,0)↔∀ᶠ n in U,A n (s n):=by simp[obs,move,T.translate_zero,Equiv.Perm.one_apply]
def layers(T:Pl Ω)(P:Root Ω->Prop):ℕ->Root Ω->Prop
 | 0=>P
 | n+1=>Shield T (layers T P n)
def Preserved(T:Pl Ω)(P:Root Ω->Prop)(r:Root Ω):Prop:=∀n:ℕ,layers T P n r
lemma Typ.preserved(h:Typ P):Typ (Preserved T P):=by
 apply Typ.nat
 intro n
 induction n with
 | zero=>exact h
 | succ n ih=>exact (by
  choose A ha hs using fun j=>ih _ (sq_pos_of_pos (dyadPos j))
  have he:=sparseMeans T A zero_le_one fun j=>by simpa only[one_mul] using ha j
  apply he.mono
  intro r hr
  refine⟨A,?_,hr⟩
  intro j s hn
  rw[obsZero] at hn
  exact hs j s (Ultrafilter.eventually_not.mpr hn))
omit [∀n,FinT (Ω n)][∀n,Nonempty (Ω n)] in
lemma Preserved.base{T:Pl Ω}{r:Root Ω}(h:Preserved T P r):P r:=h 0
def SparseList(T:Pl Ω)(r:Root Ω)(A:ℕ->ℕ->Mask Ω):Prop:=∀k,∀ᶠ j in atTop,∃c:ℝ,|c|<=dyad j ∧
  Homog (fun p=>gate (obs T r (A k j) p)) c
omit [∀n,FinT (Ω n)] [∀n,Nonempty (Ω n)] in
lemma Preserved.list{T:Pl Ω} {r:Root Ω} (h:Preserved T P r):
  ∃A:ℕ->ℕ->Mask Ω,SparseList T r A ∧
   ∀s,(∀k,∃j,¬obs T s (A k j) (0,0))->Preserved T P s:=by
 choose A ha hs using fun k =>
  (show Shield T (layers T P k) r from h (k+1)).masks
 refine⟨A,hs,?_⟩
 intro s hu k
 obtain⟨j,hj⟩:=hu k
 exact ha k j s hj
end Arrays
namespace Rtd
open Pchs.Data
variable{L a δ:ℝ}{S:Pchs L a δ}{D:S.Data}(G:Sched D.tests)
def Initial(r:Root S.Cls):Prop:=S.traceTail r∧∀h:S.active r,let B:Rtd S:=⟨r,h⟩
  B.sel D B.center->B.Rich G
lemma typInitial:Typ (Initial G):=by
 apply(S.typTrace.and ((S.typEachFlag D.typGood).and ((typMask S.pl D.mkCls).and ((Typ.all (fun q:QAttrs=>Typ.nat (fun k=>Typ.nat
  (fun j=>typMask S.pl (pattern G q k j))))).and ((S.typEverywhere (typTail G)).and (sparseMeans S.pl (badCls G) (by norm_num:(0:ℝ)<=3) (Pchs.Data.badBd G))))))).mono
 rintro r ⟨hv,hg',hm',hr',ht',hs'⟩
 refine⟨hv,?_⟩
 intro h B hc
 refine⟨⟨fun i=>hg' i.1.val i.1.2 i.2,hc⟩,hm',hr',?_,hs'⟩
 intro p
 filter_upwards[ht' p] with j hj
 exact Ultrafilter.eventually_not.mp hj
structure Admissible(B:Rtd S):Prop where
 sel:B.sel D B.center
 preserved:Preserved S.pl (Initial G) B.root
lemma admissibleEx:∃B:Rtd S,Admissible G B:=by
 obtain⟨B,h,p⟩:=genEx D ((typInitial G).preserved S.pl)
 exact⟨B,h.origin,p⟩
namespace Admissible
variable{G}{B:Rtd S}(h:Admissible G B)
include h in
lemma rich:B.Rich G:=h.preserved.base.2 B.occupied h.sel
include h in
lemma trace:S.traceTail B.root:=h.preserved.base.1
end Admissible
end Rtd
end RC.FR
end
end
namespace RC.FR
open Arrays
section
def reach(p:Idx):ℕ:=p.1.natAbs+p.2.natAbs
lemma reachMem(p q:Idx):p+q∈box p (reach q):=by
 rw[memBox,reach]
 simp only[Prod.fst_add,Prod.snd_add,Nat.cast_add]
 omega
lemma boxShift(p:Idx){q:Idx}{k:ℕ}(h:q∈box (0,0) k):
  p+q∈box p k:=by
 rw[memBox] at h ⊢
 simp
 omega
namespace Win
variable(J:ℕ)
def wd(n:ℕ):=(J+1)*n
abbrev Cls(n:ℕ):=Torus (wd J n)
def pl:Pl (Cls J):=torusPl (wd J)
def embed(n:ℕ):=tile (wd J n)
def decode(n:ℕ) (x:Cls J n):Idx:=
 Classical.epsilon (fun q=>q∈box (0,0) (wd J n)∧embed J n q=x)
lemma inner(n:ℕ):box (0,0) (J*n)⊆box (0,0) (wd J n):=
 boxMono (Nat.mul_le_mul_right _ (Nat.le_succ J))
lemma decodeEmbed{n:ℕ} {p:Idx} (h:p∈box (0,0) (wd J n)):
  decode J n (embed J n p)=p:=by
 have hh:decode J n (embed J n p)∈box (0,0) (wd J n) ∧
   embed J n (decode J n (embed J n p))=embed J n p:=
  Classical.epsilon_spec (p:=fun q =>
   q∈box (0,0) (wd J n)∧embed J n q=embed J n p) ⟨p,h,rfl⟩
 exact tileInj _ hh.1 h hh.2
def ctrs(r:Root (Cls J))(n:ℕ):=decode J n (r n)
def Interior(r:Root (Cls J)):Prop:=
 ∀ᶠ n in U,ctrs J r n∈box (0,0) (J*n)∧embed J n (ctrs J r n)=r n
lemma shift{r:Root (Cls J)}(h:Interior J r)(x:Idx):
  ∀ᶠ n in U,decode J n ((pl J).tr x n (r n))=ctrs J r n+x:=by
 filter_upwards[h,(evGe (reach x)).filter_mono ULe] with n hn hk
 have he:(pl J).tr x n (r n)=embed J n (ctrs J r n+x):=by
  rw[pl,torusTr,←hn.2,embed,tileAdd]
 rw[he]
 apply decodeEmbed
 apply boxMono _ (memBoxAdd (reachMem _ x) hn.1)
 unfold wd
 rw[add_mul,one_mul]
 omega
def event(E:ℕ->Fset Idx):Mask (Cls J):=fun n x=>x∈(E n).image (embed J n)
lemma eventFreq(E:ℕ->Fset Idx)(n:ℕ):
  freq (event J E n)=(((E n).image (embed J n)).card:ℝ)/(2*(wd J n:ℝ)+1)^2:=by
 rw[freq,Fintype.expect_eq_sum_div_card,gateSum]
 have he:univ.filter (event J E n)=(E n).image (embed J n):=by
  ext x
  simp[event]
 rw[he,cardTorus]
 push_cast
 rfl
structure Populous(E:ℕ->Fset Idx):Prop where
 ins:∀ᶠ n in U,E n⊆box (0,0) (J*n)
 dns:∃η:ℝ,0<η∧∀ᶠ n:ℕ in U,η*(n:ℝ)^2<=(E n).card
variable{J}{E:ℕ->Fset Idx}
lemma Populous.select(h:Populous J E){P:Root (Cls J)->Prop}(hp:Typ P):
  ∃r:Root (Cls J),P r∧Interior J r∧∀ᶠ n in U,ctrs J r n∈E n:=by
 obtain⟨η,hη,hf⟩:∃η:ℝ,0<η∧∀ᶠ n in U,η<=freq (event J E n):=by
  obtain⟨η,hη,hh⟩:=h.dns
  refine⟨η/(2*((J:ℝ)+1)+1)^2,by positivity,?_⟩
  filter_upwards[hh,h.ins,(evGe 1).filter_mono ULe] with n hn hi ht
  have hinj:Set.InjOn (embed J n) ↑(E n):=
   (tileInj _).mono (show ↑(E n)⊆↑(box (0,0) (wd J n)) from hi.trans (inner J n))
  rw[eventFreq,card_image_of_injOn hinj,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans _ (mulLeR hn (sqNN _))
  rw[mul_assoc,←mul_pow]
  apply mulLeL _ hη.le
  apply pow_le_pow_left₀ (by positivity)
  have he:(1:ℝ)<=n:=by exact_mod_cast ht
  unfold wd
  push_cast
  linarith
 obtain⟨r,hr,he⟩:=hp.exists _ hη hf
 have hh:∀ᶠ n in U,ctrs J r n∈E n∧embed J n (ctrs J r n)=r n:=by
  filter_upwards[he,h.ins] with n hn hi
  obtain⟨p,hp,hq⟩:=inImg.mp hn
  unfold ctrs
  rw[←hq,decodeEmbed _ (inner _ _ (hi hp))]
  exact⟨hp,rfl⟩
 exact⟨r,hr,(hh.and h.ins).mono fun _ hn=>⟨hn.2 hn.1.1,hn.1.2⟩,
  hh.mono fun _ hn=>hn.1⟩
end Win
end
namespace Win
variable(J:ℕ)
lemma exclude{P:ℕ->Idx->Prop}(ε:ℝ)(hε:0<ε)
  (h:∀ᶠ n in U,(((box 0 (J*n)).filter (P n)).card:ℝ)<=ε*(n:ℝ)^2):
  ∃B:Mask (Cls J),(∀ᶠ n in U,freq (B n)<=ε) ∧
   ∀r:Root (Cls J),Interior J r->(∀ᶠ n in U,¬B n (r n)) ->
    ∀ᶠ n in U,¬P n (ctrs J r n):=by
 let E:=fun n=>(box 0 (J*n)).filter (P n)
 refine⟨event J E,(by
  filter_upwards[h] with n hn
  rw[eventFreq,div_le_iff₀ (by positivity)]
  apply le_trans (Nat.cast_le.mpr card_image_le) (hn.trans _)
  apply mulLeL _ hε.le
  apply pow_le_pow_left₀ (by positivity)
  have he:(n:ℝ)<=wd J n:=by exact_mod_cast Nat.le_mul_of_pos_left n (Nat.succ_pos J)
  linarith),?_⟩
 intro r hi hr
 filter_upwards[hr,hi] with n hn ht
 exact fun hp=>hn (inImg.mpr ⟨_,memFilt.mpr ⟨ht.1,hp⟩,ht.2⟩)
lemma sparse{Ω:ℕ->Type*} {T:Pl Ω} {r:Root Ω} {A:ℕ->ℕ->Mask Ω}
  (h:SparseList T r A):
  Typ (fun s:Root (Cls J)=>Interior J s ->
   ∀k,∃j,∀ᶠ n in U,¬obs T r (A k j) (ctrs J s n)):=by
 suffices Typ (fun s:Root (Cls J) =>
   ∀k,Interior J s->∃j,∀ᶠ n in U,¬obs T r (A k j) (ctrs J s n)) by
  exact this.mono fun _ hs hi k=>hs k hi
 apply Typ.nat
 intro k ε hε
 have hh:=dyadZero.const_mul (8*((J:ℝ)+1)^2)
 rw[mul_zero] at hh
 let⟨j,⟨c,hc,hm⟩,hj⟩:=((h k).and ((limOrder.mp hh).2 _ hε)).exists
 have he:∀ᶠ n in U,(((box 0 (J*n)).filter (obs T r (A k j))).card:ℝ) <=
   ε*(n:ℝ)^2:=by
  filter_upwards[(Sweep.rectUp (fun _=>gateNn _) hm.1 hc (dyadPos j) J).filter_mono ULe]
   with n hn
  rw[gateSum] at hn
  exact hn.trans (mulLeR hj.le (sqNN _))
 let⟨B,hB,hb⟩:=exclude J (P:=fun _=>obs T r (A k j)) ε hε he
 exact⟨B,hB,fun s hs hi=>⟨j,hb s hi hs⟩⟩
def Miss(f:Idx->ℝ)(k:ℕ)(p:Idx):=∀x∈box 0 k,¬0<f (p+x)
lemma Miss.shift{f:Idx->ℝ}{k:ℕ}{p:Idx}(h:Miss f k p):
  rectShift f k p<=0:=by
 unfold rectShift rectangle
 rw[expect_eq_sum_div_card]
 apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
 apply sum_nonpos
 intro b hb
 rw[expect_eq_sum_div_card]
 apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
 apply sum_nonpos
 intro a ha
 change f (((a:ℤ),(b:ℤ))+p)<=0
 rw[add_comm]
 exact not_lt.mp (h _ (crnSub k (memCrn.mpr (by
  simp at ha hb
  omega))))
lemma fewMiss{f:Idx->ℝ}{c:ℝ}(h:Homog f c)(hc:0<c)
  {ε:ℝ}(hε:0<ε):
  ∃k:ℕ,∀ᶠ n in U,(((box 0 (J*n)).filter (Miss f k)).card:ℝ)<=ε*(n:ℝ)^2:=by
 let t:=ε*c/(8*(J+1)^2)
 have ht:0<t:=by unfold t;positivity
 let⟨k,_,d,hd,hm⟩:=h.2 _ ht
 refine⟨k,?_⟩
 filter_upwards[(Sweep.rectUp (fun _=>absNN _) hm hd.le ht J).filter_mono ULe]
  with n hn
 rw[(mul_div_cancel₀ _ (by positivity)),mul_right_comm] at hn
 rw[←gateSum,←mul_le_mul_iff_left₀ hc,sum_mul]
 apply le_trans _ hn
 apply sumLe
 intro p _
 by_cases hp:Miss f k p
 ·rw[gateOf hp,one_mul]
  exact(by linarith[hp.shift]:c<=-(rectShift f k p-c)).trans (neg_le_abs _)
 ·rw[gateOfNot hp,zero_mul]
  exact absNN _
lemma seen{f:Idx->ℝ}{c:ℝ}(h:Homog f c)(hc:0<c):
  Typ (fun s:Root (Cls J)=>Interior J s ->
   ∃x:Idx,∀ᶠ n in U,0<f (ctrs J s n+x)):=by
 intro ε hε
 let⟨k,hk⟩:=fewMiss J h hc hε
 let⟨B,hB,hb⟩:=exclude J (P:=fun _=>Miss f k) ε hε hk
 refine⟨B,hB,?_⟩
 intro s hs hi
 let E:=fun n x=>x∈box 0 k∧0<f (ctrs J s n+x)
 let p:=fun n=>Classical.epsilon (E n)
 have he:∀ᶠ n in U,E n (p n):=by
  filter_upwards[hb s hi hs] with n hn
  unfold Miss at hn
  push Not at hn
  exact Classical.epsilon_spec (p:=E n) hn
 let⟨x,hx⟩:=stabilize p (he.mono fun _ hn=>hn.1)
 exact⟨x,(he.and hx).mono fun _ hn=>hn.2 ▸ hn.1.2⟩
end Win
end RC.FR
section
section
namespace RC.FR
open Arrays
namespace Arrays
variable{Ω:ℕ->Type*}[∀n,Nonempty (Ω n)]
lemma realize{ι:Type*}[Countable ι][Nonempty ι]
  (P:ι->∀n,Ω n->Prop)
  (h:∀F:Fset ι,∀ᶠ n in U,∃x:Ω n,∀i∈F,P i n x):
  ∃r:Root Ω,∀i,∀ᶠ n in U,P i n (r n):=by
 obtain⟨f,hf⟩:=exists_surjective_nat ι
 let V:=fun j=>(range (j+1)).image f
 obtain⟨k,hk,hv⟩:=slow _ (fun j=>h (V j))
 refine⟨(fun n=>Classical.epsilon (fun x=>∀i∈V (k n),P i n x)),?_⟩
 intro i
 obtain⟨j,rfl⟩:=hf i
 filter_upwards[hv,hk.eventually (evGe j)] with n hn ht
 exact Classical.epsilon_spec (hn (k n) le_rfl) _ (inImg.mpr
  ⟨j,mem_range.mpr (Nat.lt_succ_of_le ht),rfl⟩)
lemma eventualTruth(P:ℕ->Prop):
  ∀ᶠ n in U,P n↔∀ᶠ m in U,P m:=by
 by_cases h:∀ᶠ n in U,P n
 ·exact h.mono fun _ hn=>iff_of_true hn h
 ·exact(Ultrafilter.eventually_not.mpr h).mono fun _ hn=>iff_of_false hn h
lemma transferTests{ι:Type*} [Countable ι] [Nonempty ι]
  (T:Pl Ω) (r:Root Ω) (A:ι->Mask Ω) (q:ℕ->Idx):
  ∃s:Root Ω,∀i x,obs T s (A i) x↔∀ᶠ n in U,obs T r (A i) (q n+x):=by
 let P:=fun (i:ι × Idx) n (s:Ω n)=>A i.1 n (T.tr i.2 n s)↔(fun i x=>∀ᶠ n in U,obs T r (A i) (q n+x)) i.1 i.2
 have hh (F:Fset (ι × Idx)):∀ᶠ n in U,∃s,∀i∈F,P i n s:=by
  let⟨m,hm⟩:=((eventually_all_finite F.finite_toSet).mpr
   fun i _=>eventualTruth (fun m=>obs T r (A i.1) (q m+i.2))).exists
  have hu (i:ι × Idx) (hi:i∈F):
    ∀ᶠ n in U,P i n (T.tr (q m) n (r n)):=by
   filter_upwards[eventualTruth
    (fun n=>A i.1 n (move (T.tr (q m+i.2)) r n))] with n hn
   unfold P
   apply Iff.trans _ (hm i hi)
   rw[move,add_comm (q m),T.translate_add,Equiv.Perm.mul_apply] at hn
   rw[add_comm (q m)]
   exact hn
  exact((eventually_all_finite F.finite_toSet).mpr hu).mono fun _ hn=>⟨_,hn⟩
 let⟨s,hs⟩:=realize P hh
 refine⟨s,?_⟩
 intro i x
 constructor
 ·intro hn
  let⟨n,h₁,h₂⟩:=((hs (i,x)).and hn).exists
  exact h₁.mp h₂
 ·intro hn
  exact(hs (i,x)).mono fun _ h'=>h'.mpr hn
end Arrays
namespace Pchs.Data
variable{L a δ:ℝ}{S:Pchs L a δ}(D:S.Data)
def alive(i:F3):Mask S.Cls:=fun n x=>D.keep.mask n (S.read n x,i)
def sameShift(S:Pchs L a δ) (d:Idx) (i:F3):Mask S.Cls:=
 fun n x=>lab (F:=S.fam n) (S.read n x,i) =
  lab (F:=S.fam n) (S.read n (S.pl.tr d n x),i)
def less(i c:F3)(a:ℚ):Mask S.Cls:=fun n x=>D.attrs n (S.read n x) i c<(a:ℝ)
abbrev Code:=Bool ⊕ F3 ⊕ (Idx×F3) ⊕ (F3×F3×ℚ) ⊕ (ℕ×ℕ)
def probe(A:ℕ->ℕ->Mask S.Cls):Code->Mask S.Cls
 | .inl false=>S.occupied
 | .inl true=>D.mkCls
 | .inr (.inl r)=>D.alive r
 | .inr (.inr (.inl (d,r)))=>sameShift S d r
 | .inr (.inr (.inr (.inl (r,c,t))))=>D.less r c t
 | .inr (.inr (.inr (.inr (k,j))))=>A k j
end Pchs.Data
end RC.FR
end
end
namespace RC.FR
open Arrays
namespace Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}{B B':Rtd S}
  {D:S.Data}{G:Sched D.tests}{q:ℕ->Idx}
open Pchs.Data
def linked(B:Rtd S)(B':Rtd S)(q:ℕ->Idx)(M:Mask S.Cls):Prop:=∀x:Idx,obs S.pl B'.root M x↔∀ᶠ n in U,obs S.pl B.root M (q n+x)
structure Transport(B B':Rtd S)(G:Sched D.tests)(q:ℕ->Idx):Prop where
 source:Admissible G B
 target:Admissible G B'
 active:linked B B' q S.occupied
 marked:linked B B' q D.mkCls
 live:∀i,linked B B' q (D.alive i)
 same:∀d i,linked B B' q (sameShift S d i)
 less:∀i c t,linked B B' q (D.less i c t)
lemma Admissible.transport(h:Admissible G B) (J:ℕ):
  Typ (fun r:Root (Win.Cls J)=>Win.Interior J r ->
   (∀ᶠ n in U,obs S.pl B.root D.mkCls (Win.ctrs J r n)) ->
    ∃B':Rtd S,Transport B B' G (Win.ctrs J r)):=by
 let⟨A,hA,hp⟩:=h.preserved.list
 apply(Win.sparse J hA).mono
 intro r hr hi hm
 let⟨s,hs⟩:=transferTests S.pl B.root (D.probe A) (Win.ctrs J r)
 have he:obs S.pl s D.mkCls (0,0):=by
  apply(hs (.inl true) (0,0)).mpr
  filter_upwards[hm] with n hn
  rw[show(0,0)=(0:Idx) from rfl,add_zero]
  exact hn
 let B':Rtd S:=⟨s,(by
  rw[obsZero] at he
  exact he.mono fun _ hn=>hn.1)⟩
 exact⟨B',h,(by
  refine⟨((B'.obsAt D.sel B'.center).mp he),hp s ?_⟩
  intro k
  let⟨j,hj⟩:=hr hi k
  refine⟨j,?_⟩
  intro he
  let⟨n,h₁,h₂⟩:=(((hs (.inr (.inr (.inr (.inr (k,j))))) (0,0)).mp he).and hj).exists
  rw[show(0,0)=(0:Idx) from rfl,add_zero] at h₁
  exact h₂ h₁),hs (.inl false),hs (.inl true),fun i=>hs (.inr (.inl i)),
  fun d i=>hs (.inr (.inr (.inl (d,i)))),
  fun i c t=>hs (.inr (.inr (.inr (.inl (i,c,t)))))⟩
def copyNode(B:Rtd S)(q:ℕ->Idx)(x:Idx)(n:ℕ):B.Nd:=if h:S.active (S.atIdx B.root (q n+x)) then ⟨q n+x,h⟩ else B.center
namespace Transport
variable(H:Transport B B' G q)
include H in
lemma copy(p:B'.Nd):
  ∀ᶠ n in U,(B.copyNode q p n).val=q n+p:=by
 have hh:∀ᶠ n in U,S.active (S.atIdx B.root (q n+p)):=(H.active p).mp p.2
 filter_upwards[hh] with n hn
 rw[copyNode,dif_pos hn]
include H in
lemma inactive{x:Idx}(h:¬S.active (S.atIdx B'.root x)):∀ᶠ n in U,¬S.active (S.atIdx B.root (q n+x)):=Ultrafilter.eventually_not.mpr (mt (H.active x).mpr h)
include H in
lemma mask(p:B'.Nd){M:Mask S.Cls}(h:linked B B' q M):
  obs S.pl B'.root M p ↔
   ∀ᶠ n in U,obs S.pl B.root M (B.copyNode q p n):=by
 rw[h p]
 exact eventually_congr ((H.copy p).mono fun _ hn=>by rw[hn])
include H in
lemma copySel(p:B'.Nd):
  B'.sel D p↔∀ᶠ n in U,B.sel D (B.copyNode q p n):=by
 rw[sel,←B'.obsAt D.sel p]
 exact(H.mask p H.marked).trans
  (eventually_congr (.of_forall fun _=>B.obsAt D.sel _))
include H in
lemma copyLive(p:B'.Nd)(i:F3):
  B'.live D (B'.rAt p i) ↔
   ∀ᶠ n in U,B.live D (B.rAt (B.copyNode q p n) i):=by
 rw[rAt,H.target.rich.good.liveIff]
 exact(H.mask p (H.live i)).trans
  (eventually_congr (.of_forall fun n=>(H.source.rich.good.liveIff (B.copyNode q p n,i)).symm))
lemma shared{C:Rtd S} (p z:C.Nd) (i:F3) {d:Idx}
  (hd:d+p.val=z.val):
  obs S.pl C.root (sameShift S d i) p↔C.rAt p i=C.rAt z i:=by
 rw[rAt,rAt,←C.sameIff]
 have he (n):S.pl.tr d n (S.atIdx C.root p n)=S.atIdx C.root z n:=by
  unfold Pchs.atIdx
  rw[←hd,move,move,S.pl.translate_add,Equiv.Perm.mul_apply]
 apply eventually_congr
 exact .of_forall fun n=>by
  change lab (F:=S.fam n) (S.read n (S.atIdx C.root p n),i) =
   lab (F:=S.fam n) (S.read n (S.pl.tr d n (S.atIdx C.root p n)),i)↔_
  rw[he]
  rfl
include H in
lemma copyCar{p z:B'.Nd} {i j:F3} (h:B'.rAt p i=B'.rAt z j):
  ∀ᶠ n in U,B.rAt (B.copyNode q p n) i=B.rAt (B.copyNode q z n) j:=by
 have he:i=j:=B'.sameRole (i:=(p,i)) (j:=(z,j)) h
 subst j
 exact((show B'.rAt p i=B'.rAt z i ↔ ∀ᶠ n in U,B.rAt (B.copyNode q p n) i=B.rAt (B.copyNode q z n) i from by
  let d:=z.val-p.val
  have hd:d+p.val=z.val:=sub_add_cancel _ _
  rw[←shared p z i hd,H.mask p (H.same d i)]
  apply eventually_congr
  filter_upwards[H.copy p,H.copy z] with n hn hk
  apply shared
  rw[hn,hk,add_left_comm,hd])).mp h
section
variable{C:Rtd S}(h:C.Good D){p:C.Nd}{i c:F3}{t:ℚ}
include C h p i c t
lemma lessLe
  (ht:obs S.pl C.root (D.less i c t) p):C.attr D p i c<=t:=
 le_of_tendsto (h.attrLim p i c) (ht.mono fun _ hn=>le_of_lt hn)
lemma geLess
  (ht:¬obs S.pl C.root (D.less i c t) p):(t:ℝ)<=C.attr D p i c:=ge_of_tendsto (h.attrLim p i c)
  ((Ultrafilter.eventually_not.mpr ht).mono fun _ hn=>not_lt.mp hn)
end
include H in
lemma copyAttr(p:B'.Nd) (i c:F3):
  LimF (fun n=>B.attr D (B.copyNode q p n) i c) U (𝓝 (B'.attr D p i c)):=by
 apply limOrder.mpr
 constructor
 ·intro a ha
  let⟨t,ht,ht'⟩:=exists_rat_btwn ha
  have hh:=mt (lessLe H.target.rich.good (p:=p) (i:=i) (c:=c) (t:=t)) ht'.not_ge
  rw[H.mask p (H.less i c t)] at hh
  filter_upwards[Ultrafilter.eventually_not.mpr hh] with n hn
  exact ht.trans_le (geLess H.source.rich.good hn)
 ·intro a ha
  let⟨t,ht,ht'⟩:=exists_rat_btwn ha
  have hh:obs S.pl B'.root (D.less i c t) p:=
   by_contra fun hn=>ht.not_ge (geLess H.target.rich.good hn)
  rw[H.mask p (H.less i c t)] at hh
  filter_upwards[hh] with n hn
  exact lt_of_le_of_lt (lessLe H.source.rich.good hn) ht'
include H in
lemma copySl(p:B'.Nd)(i:F3):LimF (fun n=>B.slp (B.rAt (B.copyNode q p n) i)) U
   (𝓝 (B'.slp (B'.rAt p i))):=H.copyAttr p i 0
end Transport
end Rtd
namespace Arrays
section
lemma absSumBd(a b:ℝ):|a|<=|b|+|a-b|:=by simpa[sub_zero,add_comm] using abs_sub_le a b 0
def UniformErr(f g:Idx->ℝ)(ε:ℝ):=∀p:Idx,|f p-g p|<=ε
def AllMeans(f:Idx->ℝ)(c:ℝ):Prop:=Homog f c∧∀k:ℕ,0<k->∃d:ℝ,
  RectMean (fun p=>|rectShift f k p-c|) d
variable{f g:Idx->ℝ}{a b ε:ℝ}
lemma UniformErr.rect(h:UniformErr f g ε)(u v:Bool)(i j:ℕ):
  |rectangle f u v i j-rectangle g u v i j|<=ε:=by
 have he:=(absNN _).trans (h (0,0))
 rcases i.eq_zero_or_pos with rfl | hi
 ·simpa[rectangle] using he
 rcases j.eq_zero_or_pos with rfl | hj
 ·simpa[rectangle] using he
 unfold rectangle
 rw[←expect_sub_distrib]
 apply(abs_expect_le _ _).trans
 apply expect_le (nonempty_range_iff.mpr hj.ne')
 intro y _
 rw[←expect_sub_distrib]
 apply(abs_expect_le _ _).trans
 exact expect_le (nonempty_range_iff.mpr hi.ne') fun _ _=>h _
lemma UniformErr.deviation(h:UniformErr f g ε) (k:ℕ) (hc:|a-b|<=ε):
  UniformErr (fun p=>|rectShift f k p-a|) (fun p=>|rectShift g k p-b|) (2*ε):=by
 intro p
 apply(abs_abs_sub_abs_le _ _).trans
 rw[sub_sub_sub_comm,two_mul]
 exact(abs_sub _ _).trans (add_le_add ((UniformErr.rect (f:=fun q=>f (q+p)) (g:=fun q=>g (q+p))
   (fun q=>h (q+p)) _ _ _ _)) hc)
lemma RectMean.diagonal(h:RectMean f a):
  LimF (fun n=>rectangle f true true n n) U (𝓝 a):=by
 apply Metric.tendsto_nhds.mpr
 intro t ht
 obtain⟨m,hm⟩:=h true true t ht
 filter_upwards[(evGe m).filter_mono ULe] with n hn
 rw[Real.dist_eq]
 exact hm _ hn _ hn
lemma RectMean.le(h:RectMean f a)(k:RectMean g b)(hfg:∀p,f p<=g p):a<=b:=by
 apply le_of_tendsto_of_tendsto' h.diagonal k.diagonal
 intro n
 exact expect_le_expect fun _ _=>expect_le_expect fun _ _=>hfg _
lemma UniformErr.mean(h:UniformErr f g ε)(hf:RectMean f a)(hg:RectMean g b):|a-b|<=ε:=le_of_tendsto' (hf.diagonal.sub hg.diagonal).abs fun _=>h.rect _ _ _ _
lemma meansClosed(h:∀ε:ℝ,0<ε->∃g b,UniformErr f g ε∧RectMean g b):
  ∃a:ℝ,RectMean f a:=by
 let v:=fun n=>rectangle f true true n n
 have hv:LimF v U (𝓝 (lim v)):=by
  obtain⟨g,b,he,hg⟩:=h _ one_pos
  apply limBdd (M:=|b|+2)
  filter_upwards[Metric.tendsto_nhds.mp hg.diagonal _ one_pos] with n hn
  rw[Real.dist_eq] at hn
  unfold v
  exact(absSumBd _ _).trans (by
   linarith only[(he.rect true true n n),hn,abs_sub_le (rectangle f true true n n) (rectangle g true true n n) b])
 refine⟨lim v,?_⟩
 intro u w t ht
 obtain⟨g,b,he,hg⟩:=h (t/4) (by positivity)
 have hc:|lim v-b|<=t/4:=
  le_of_tendsto' (hv.sub hg.diagonal).abs fun _=>he.rect _ _ _ _
 obtain⟨m,hm⟩:=hg u w (t/4) (by positivity)
 refine⟨m,fun i hi j hj=>?_⟩
 rw[absSubC] at hc
 apply lt_of_le_of_lt (abs_sub_le _ b _)
 apply lt_of_le_of_lt (add_le_add (abs_sub_le _ (rectangle g u w i j) _) hc)
 linarith only[ht,he.rect u w i j,hm _ hi _ hj]
lemma uniformHomog(h:∀ε:ℝ,0<ε->∃g b,UniformErr f g ε∧AllMeans g b):
  ∃a:ℝ,Homog f a:=by
 let⟨a,ha⟩:=meansClosed (f:=f) fun t ht=>by
  let⟨g,b,he,hg⟩:=h t ht
  exact⟨g,b,he,hg.1.1⟩
 have hall k (hk:0<k):∃d,RectMean (fun p=>|rectShift f k p-a|) d:=by
  apply meansClosed
  intro t ht
  let⟨g,b,he,hg⟩:=h _ (half_pos ht)
  let⟨d,hd⟩:=hg.2 k hk
  have hh:=he.deviation k (he.mean ha hg.1.1)
  rw[mul_div_cancel₀ _ (by norm_num:(2:ℝ)≠0)] at hh
  exact⟨_,_,hh,hd⟩
 refine⟨a,ha,?_⟩
 intro t ht
 let⟨g,b,he,hg⟩:=h (t/4) (by positivity)
 let⟨k,hk,d,hd,hm⟩:=hg.1.2 _ (half_pos ht)
 let⟨c,hc⟩:=hall k hk
 refine⟨k,hk,c,?_,hc⟩
 exact lt_of_le_of_lt (absSumBd _ d) (by linarith only[hd,((he.deviation k (he.mean ha hg.1.1)).mean hc hm)])
end
open TopologicalSpace
variable{Ω:ℕ->Type*}[∀n,FinT (Ω n)][∀n,Nonempty (Ω n)]
  {T:Pl Ω}
lemma Pred.allMeans{f g:Vals Ω} {M:ℝ} (h:Pred T f g M):
  Typ (fun r=>AllMeans (T.field r f) (here r g)):=by
 choose D hD using fun k=>predict T (h.deviationBd k)
 apply(h.homog.and (h.fldConst.and (Typ.nat (fun k=>(hD k).rectangular)))).mono
 rintro r ⟨hr,hc,hs⟩
 refine⟨hr,?_⟩
 rintro(_|k) hk
 ·omega
 ·exact⟨_,by rw[←funext (h.deviationEq hc k)];exact hs k⟩
def Supported(f:Idx->ℝ):Prop:=∃c:ℝ,Homog f c∧∀p:Idx,0<f p->0<c
variable{K:Type*}[TopologicalSpace K][CompactSpace K][T2Space K]
  [SecondCountableTopology K](T)(A:Mask Ω)(v:∀n,Ω n->K)
def testVals(A:Mask Ω)(v:∀n,Ω n->K)(f:K->ℝ):Vals Ω:=fun n x=>if A n x then f (v n x) else 0
omit [∀n,FinT (Ω n)][∀n,Nonempty (Ω n)][T2Space K][SecondCountableTopology K] in
lemma testBd(f:C(K,ℝ)):Bdd (testVals A v f) ‖f‖:=by
 intro n x
 unfold testVals
 split
 ·exact f.norm_coe_le_norm _
 ·rw[abs_zero]
  exact norm_nonneg _
omit [∀n,FinT (Ω n)] [∀n,Nonempty (Ω n)] [T2Space K] [SecondCountableTopology K] in
lemma testClose{f g:C(K,ℝ)} {ε:ℝ} (hε:0<=ε) (h:∀k,|f k-g k|<=ε)
  (r:Root Ω):UniformErr (T.field r (testVals A v f)) (T.field r (testVals A v g)) ε:=by
 intro p
 let s:=move (T.tr p) r
 apply le_of_tendsto (((testBd A v f).smpLim s).sub ((testBd A v g).smpLim s)).abs
 filter_upwards with n
 unfold smp testVals
 split
 ·exact h _
 ·rwa[sub_zero,abs_zero]
omit [∀n,FinT (Ω n)][∀n,Nonempty (Ω n)][T2Space K][SecondCountableTopology K] in
lemma testMono{f g:C(K,ℝ)}(h:∀k,f k<=g k)(r:Root Ω)(p:Idx):
  T.field r (testVals A v f) p<=T.field r (testVals A v g) p:=by
 let s:=move (T.tr p) r
 apply le_of_tendsto_of_tendsto' ((testBd A v f).smpLim s)
  ((testBd A v g).smpLim s)
 intro n
 unfold smp testVals
 split
 ·exact h _
 ·exact le_rfl
def loTest(f:C(K,ℝ))(j:ℕ):C(K,ℝ):=⟨fun x=>max (f x-dyad j) 0,(f.continuous.sub continuous_const).max continuous_const⟩
lemma contTests:
  Typ (fun r=>∀f:C(K,ℝ),∃c:ℝ,Homog (T.field r (testVals A v f)) c ∧
   ((∀k,0<=f k)->∀p,0<T.field r (testVals A v f) p->0<c)):=by
 let d:=denseSeq C(K,ℝ)
 choose g hg using fun i=>predict T (testBd A v (d i))
 have hh:=Typ.nat (fun i=>(hg i).allMeans)
 have hc:=Typ.nat (fun i=>Typ.nat (fun j=>(show Typ (fun r=>Supported (T.field r (testVals A v (loTest (d i) j)))) from by
  obtain⟨g,hg⟩:=predict T (testBd A v (loTest (d i) j))
  have hh (n)(x:Ω n):0<=testVals A v (loTest (d i) j) n x:=by
   unfold testVals
   split
   ·exact leMaxR _ _
   ·exact le_rfl
  exact(hg.posDensity hh).mono fun _ hr=>⟨_,hr⟩)))
 apply(hh.and hc).mono
 rintro r ⟨hr,hs⟩ f
 have approx (ε:ℝ) (hε:0<ε):∃i,∀k,|f k-d i k|<=ε:=by
  obtain⟨i,hi⟩:=(denseRange_denseSeq C(K,ℝ)).exists_dist_lt f hε
  refine⟨i,fun k=>?_⟩
  rw[←Real.dist_eq]
  exact(ContinuousMap.dist_apply_le_dist _).trans hi.le
 obtain⟨c,hm⟩:=uniformHomog (f:=T.field r (testVals A v f)) fun ε hε=>by
  obtain⟨i,hi⟩:=approx ε hε
  exact⟨_,_,testClose T A v hε.le hi r,hr i⟩
 refine⟨c,hm,?_⟩
 intro hf p hp
 obtain⟨j,hj⟩:=((limOrder.mp dyadZero).2 _ (half_pos hp)).exists
 obtain⟨i,hi⟩:=approx _ (dyadPos j)
 let a:=loTest (d i) j
 have ha (k):a k<=f k:=by
  have h1:d i k-dyad j<=f k:=by linarith only[(abs_le.mp (hi k)).1]
  exact max_le h1 (hf k)
 have he (k):|f k-a k|<=2*dyad j:=by
  rw[absOfNN (sub_nonneg.mpr (ha k))]
  have h':d i k-dyad j<=a k:=leMaxL _ _
  linarith only[h',(abs_le.mp (hi k)).2]
 have hw:=(abs_le.mp (testClose T A v (by have:=dyadPos j;positivity) he r p)).2
 obtain⟨b,hb,hb'⟩:=hs i j
 apply lt_of_lt_of_le (hb' p ?_) (hb.1.le hm.1 (testMono T A v ha r))
 change 0<T.field r (testVals A v a) p
 linarith only[hw,hj]
def TestedFld{V:Type*}[TopologicalSpace V](T:Pl Ω)(A:Mask Ω)
  (v:∀n,Ω n->V)(r:Root Ω):Prop:=∀f:V->ℝ,Cts f->∃c:ℝ,Homog (T.field r (testVals A v f)) c ∧
  ((∀k,0<=f k)->∀p,0<T.field r (testVals A v f) p->0<c)
lemma bddTests{V:Type*}[NormedAddCommGroup V][ProperSpace V]
  [SecondCountableTopology V](v:∀n,Ω n->V)
  {M:ℝ}(hM:0<M)(h:∀n x,A n x->‖v n x‖<=M):
  Typ (TestedFld T A v):=by
 let W:=Metric.closedBall (0:V) M
 have:CompactSpace W:=isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
 let z:W:=⟨0,Metric.mem_closedBall.mpr ((dist_self _).le.trans hM.le)⟩
 let u:=fun n x=>if h':A n x then (⟨v n x,by
  rw[show W=Metric.closedBall (0:V) M from rfl,Metric.mem_closedBall,dist_zero_right]
  exact h _ _ h'⟩:W) else z
 apply(contTests T A u).mono
 intro r hr f hf
 let g:C(W,ℝ):=⟨f∘Subtype.val,hf.comp continuous_subtype_val⟩
 have he:testVals A u g=testVals A v f:=by
  funext n x
  by_cases hh:A n x
  ·simp only[testVals,u,hh,if_true,dif_pos]
   rfl
  ·simp only[testVals,hh,if_false]
 obtain⟨c,hc,hp⟩:=hr g
 rw[he] at hc hp
 exact⟨c,hc,fun hnn=>hp (fun x=>hnn x.val)⟩
end Arrays
namespace Rtd
section
variable{L a δ:ℝ}{S:Pchs L a δ}(B:Rtd S)
abbrev Kind:=Option (F3)
abbrev Bundle(d:ℕ):=F3->(Fin d->ℝ)×(F3->ℝ)
abbrev Assignment(d:ℕ):=B.Nd->F3->Fin d->ℝ
variable(D:S.Data){d:ℕ}
def sees:Kind->B.Nd->Prop
 | none,p=>B.sel D p
 | some i,p=>B.live D (B.rAt p i)
def bundle(v:B.Assignment d)(p:B.Nd):Bundle d:=fun i=>if B.live D (B.rAt p i) then (v p i,B.attr D p i) else 0
def readBundle(v:B.Decor d):=B.bundle D (fun p i=>v (B.rAt p i))
def readVals(v:B.Decor d)(k:Kind)(f:Bundle d->ℝ):Idx->ℝ:=B.cls fun p=>if B.sees D k p then f (B.readBundle D v p) else 0
structure Msrd(v:B.Decor d):Prop where
 bdd:∃K:ℝ,0<K∧∀l,∀j,|v l j|<=K
 law:∀k:Kind,∀f:Bundle d->ℝ,Cts f ->
  ∃c:ℝ,Homog (B.readVals D v k f) c ∧
   ((∀x,0<=f x)->∀p,B.sees D k p->0<f (B.readBundle D v p)->0<c)
variable{B D}
namespace Phys
variable(P:B.Phys D)
def project{d:ℕ}(x:(Fin d->ℝ)×(F3->ℝ)):Ft d:=(x.1,x.2 0,(P.A ((mesh L a)⁻¹•(x.2 1,x.2 2))).1)
lemma projectCont:Cts (P.project (d:=d)):=by
 unfold project
 fun_prop
lemma projectEq{p:B.Nd}{r:F3}(v:B.Decor d)
  (h:B.live D (B.rAt p r)):
  P.project (B.readBundle D v p r)=P.feature v (B.rAt p r):=by
 unfold readBundle bundle
 rw[if_pos h]
 rfl
lemma liveEq(v:B.Decor d) (r:F3) (f:Ft d->ℝ):
  P.liveFld v r f=B.readVals D v (some r) (fun x=>f (P.project (x r))):=by
 unfold liveFld readVals
 congr 1
 funext p
 rw[sees]
 split
 ·exact congrArg f (P.projectEq v (by assumption)).symm
 ·rfl
lemma markEq(v:B.Decor d)(f:(F3->Ft d)->ℝ):
  P.mkFld v f=B.readVals D v none (fun x=>f (P.project∘x)):=by
 unfold mkFld readVals
 congr 1
 funext p
 rw[sees]
 split
 ·rename_i h
  exact congrArg f (funext fun i=>(P.projectEq v (P.good.selLive h i)).symm)
 ·rfl
lemma msrd{v:B.Decor d}(h:B.Msrd D v):P.Gen v:=by
 refine⟨h.bdd,?_,?_⟩
 ·intro r f hf
  let g:=fun x:Bundle d=>f (P.project (x r))
  obtain⟨c,hc,he⟩:=h.law (some r) g (hf.comp (P.projectCont.comp (continuous_apply r)))
  refine⟨c,by rw[P.liveEq];exact hc,?_⟩
  intro hn l hr hl hp
  let p:=(B.rep l).1
  have hh:B.rAt p r=l:=by
   rw[←hr]
   exact B.carRep l
  have ha:B.live D (B.rAt p r):=by rwa[hh]
  apply he (fun x=>hn _) p ha
  unfold g
  rwa[P.projectEq _ ha,hh]
 ·intro f hf
  let g:=fun x:Bundle d=>f (P.project∘x)
  have hg:Cts g:=hf.comp (continuous_pi fun i =>
   P.projectCont.comp (continuous_apply i))
  obtain⟨c,hc,he⟩:=h.law none g hg
  refine⟨c,by rw[P.markEq];exact hc,?_⟩
  intro hn p hp hv
  have hh:P.project∘B.readBundle D v p=P.feature v∘B.rAt p:=
   funext fun i=>P.projectEq v (P.good.selLive hp i)
  apply he (fun x=>hn _) p hp
  unfold g
  rwa[hh]
end Phys
lemma Good.bundleBd(h:B.Good D)
  {K:ℝ}(hK:0<K){v:B.Assignment d}(hv:∀p i j,|v p i j|<=K)
  (p:B.Nd):‖B.bundle D v p‖<=K+L+1/Pchs.thresh L δ:=by
 let c:=K+L+1/Pchs.thresh L δ
 have ht:=S.threshPos
 have hL:=(S.patch 0).LPos
 have hc:0<=c:=by unfold c;positivity
 apply(pi_norm_le_iff_of_nonneg hc).mpr
 intro i
 rw[bundle]
 split
 ·rename_i hi
  have hh:=h.liveBd hi
  rw[Prod.norm_def]
  apply max_le
  ·apply(pi_norm_le_iff_of_nonneg hc).mpr
   intro j
   rw[Real.norm_eq_abs]
   exact(hv _ _ _).trans (by unfold c;linarith[show 0<1/Pchs.thresh L δ by positivity])
  ·apply(pi_norm_le_iff_of_nonneg hc).mpr
   intro j
   rw[Real.norm_eq_abs]
   change |B.attr D p i j|<=c
   fin_cases j
   ·exact(B.slBd _).trans (by unfold c;linarith[show 0<1/Pchs.thresh L δ by positivity])
   ·change |B.wx D (B.rAt p i)|<=c
    unfold c
    linarith[hh,hK,hL,absNN (B.wy D (B.rAt p i))]
   ·change |B.wy D (B.rAt p i)|<=c
    unfold c
    linarith[hh,hK,hL,absNN (B.wx D (B.rAt p i))]
 ·rw[norm_zero]
  exact hc
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}{B B':Rtd S}
  {D:S.Data}{G:Sched D.tests}{q:ℕ->Idx}
open Pchs.Data
variable{d J:ℕ}{V:ℕ->B.Assignment d}{v:B'.Decor d}
def lookup(B:Rtd S)(x:Idx):B.Nd:=if h:S.active (S.atIdx B.root x) then ⟨x,h⟩ else B.center
def winMask(B:Rtd S)(D:S.Data)(J:ℕ)(k:Kind):Mask (Win.Cls J):=fun n x=>S.active (S.atIdx B.root (Win.decode J n x)) ∧
  B.sees D k (B.lookup (Win.decode J n x))
def winData(B:Rtd S) (D:S.Data) {d:ℕ} (J:ℕ) (V:ℕ->B.Assignment d):
  ∀n,Win.Cls J n->Bundle d:=
 fun n x=>B.bundle D (V n) (B.lookup (Win.decode J n x))
def Recorded(B:Rtd S) (D:S.Data) {d:ℕ} (J:ℕ) (V:ℕ->B.Assignment d)
  (r:Root (Win.Cls J)):Prop:=
 ∀k:Kind,TestedFld (Win.pl J) (B.winMask D J k) (B.winData D J V) r
lemma Good.recorded(h:B.Good D)(J:ℕ)
  {K:ℝ}(hK:0<K)(hv:∀n p i j,|V n p i j|<=K):
  Typ (B.Recorded D J V):=by
 apply Typ.all
 intro k
 apply bddTests _ _ _ (M:=K+L+1/Pchs.thresh L δ)
 ·have:=S.threshPos
  have:=(S.patch 0).LPos
  positivity
 ·intro n x _
  exact h.bundleBd hK (hv n) _
def Transfers(B B':Rtd S)(D:S.Data){d:ℕ}(q:ℕ->Idx)
  (V:ℕ->B.Assignment d)(v:B'.Decor d):Prop:=∀p:B'.Nd,∀i,B'.live D (B'.rAt p i) ->
  LimF (fun n=>V n (B.copyNode q p n) i) U (𝓝 (v (B'.rAt p i)))
namespace Transport
variable(H:Transport B B' G q)
include H in
lemma copySees(k:Kind)(p:B'.Nd):
  ∀ᶠ n in U,B.sees D k (B.copyNode q p n)↔B'.sees D k p:=by
 have he:B'.sees D k p↔∀ᶠ n in U,B.sees D k (B.copyNode q p n):=by
  cases k with
  | none=>exact H.copySel _
  | some i=>exact H.copyLive _ _
 rw[he]
 exact eventualTruth _
include H in
lemma copyBundle(h:Transfers B B' D q V v) (p:B'.Nd):
  LimF (fun n=>B.bundle D (V n) (B.copyNode q p n)) U
   (𝓝 (B'.readBundle D v p)):=by
 apply tendsto_pi_nhds.mpr
 intro i
 have he:=H.copySees (some i) p
 unfold readBundle bundle
 by_cases hi:B'.live D (B'.rAt p i)
 ·rw[if_pos hi]
  have ha:LimF (fun n=>B.attr D (B.copyNode q p n) i) U
    (𝓝 (B'.attr D p i)):=tendsto_pi_nhds.mpr (fun c=>H.copyAttr p i c)
  apply((h p i hi).prodMk_nhds ha).congr'
  filter_upwards[he] with n hn
  rw[if_pos (show B.live D _ from hn.mpr hi)]
 ·rw[if_neg hi]
  apply constLim.congr'
  filter_upwards[he] with n hn
  rw[if_neg (show ¬B.live D _ from mt hn.mp hi)]
variable{r:Root (Win.Cls J)}
lemma msrd(H:Transport B B' G (Win.ctrs J r))
  (h:Transfers B B' D (Win.ctrs J r) V v)(hi:Win.Interior J r)
  (ht:B.Recorded D J V r)
  (hb:∃K:ℝ,0<K∧∀l,∀j,|v l j|<=K):
  B'.Msrd D v:=by
 refine⟨hb,?_⟩
 intro k f hf
 obtain⟨c,hc,he⟩:=ht k f hf
 rw[(show (Win.pl J).field r (testVals (B.winMask D J k) (B.winData D J V) f) = B'.readVals D v k f from by
  funext x
  let s:=move ((Win.pl J).tr x) r
  let g:=testVals (B.winMask D J k) (B.winData D J V) f
  have he:∀ᶠ n in U,Win.decode J n (s n)=Win.ctrs J r n+x:=
   Win.shift J hi x
  suffices LimF (smp s g) U (𝓝 (B'.readVals D v k f x)) from this.limUnder_eq
  by_cases hx:S.active (S.atIdx B'.root x)
  ·let p:B'.Nd:=⟨x,hx⟩
   have hp:∀ᶠ n in U,S.active (S.atIdx B.root (Win.ctrs J r n+x)):=
    (H.active x).mp hx
   have hh:=H.copySees k p
   have hw:=(hf.tendsto _).comp (H.copyBundle h p)
   have hc:B'.readVals D v k f x =
     if B'.sees D k p then f (B'.readBundle D v p) else 0:=B'.clsNode _ p
   rw[hc]
   by_cases hk:B'.sees D k p
   ·rw[if_pos hk]
    apply hw.congr'
    filter_upwards[he,hp,hh] with n hn ha hb
    unfold smp g testVals winMask winData
    rw[hn,if_pos (show S.active _∧B.sees D k (B.lookup (Win.ctrs J r n+x))
     from⟨ha,hb.mpr hk⟩)]
    rfl
   ·rw[if_neg hk]
    apply constLim.congr'
    filter_upwards[he,hh] with n hn hb
    unfold smp g testVals winMask
    rw[hn,if_neg (fun h=>hk (hb.mp h.2))]
  ·have hz:B'.readVals D v k f x=0:=by rw[readVals,cls,dif_neg hx]
   rw[hz]
   apply constLim.congr'
   filter_upwards[he,H.inactive hx] with n hn ha
   unfold smp g testVals winMask
   rw[hn,if_neg (fun h=>ha h.1)])] at hc he
 refine⟨c,hc,?_⟩
 intro hnn p hp hf'
 apply he hnn p
 rwa[readVals,B'.clsNode,if_pos hp]
end Transport
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}{B B':Rtd S}
  {D:S.Data}{G:Sched D.tests}{q:ℕ->Idx}
open Pchs.Data
structure ListData(G:Sched D.tests)(B:Rtd S){d:ℕ}(v:B.Decor d):Prop where
 root:Admissible G B
 msrd:B.Msrd D v
 redraws:B.Redraws D v
 spans:B.Spans D v
 one:∃j,∀l,B.live D l->v l j=1
 slp:∃j,∀l,B.live D l->v l j=B.slp l
def fstPair(B:Rtd S):B.Decor 2:=fun l=>![1,B.slp l]
lemma fstPairBd(B:Rtd S)(l:B.Car)(j:Fin 2):
  |B.fstPair l j|<=L:=by
 fin_cases j
 ·exact abs_one.le.trans (S.patch 0).one_le
 ·exact B.slBd _
lemma fstPairRedraws(B:Rtd S)(D:S.Data):B.Redraws D B.fstPair:=by
 intro p _ j
 fin_cases j
 ·exact redrawIff.mp (redrawOne B.rAt B.slp) p
 ·exact redrawIff.mp (redrawSl B.rAt B.slp) p
lemma Admissible.fstPairSpans(h:Admissible G B):
  B.Spans D B.fstPair:=by
 intro θ hh
 let m:=fun i=>B.slp (B.rAt B.center i)
 have he (i):θ 0+m i*θ 1=0:=by
  simpa[fstPair,Fin.sum_univ_two,m] using (hh _ (h.rich.good.selLive h.sel i))
 have hn:m 0≠m 1:=by
  exact sub_ne_zero.mp (abs_pos.mp ((S.patch 0).pos.trans_le (B.cross (i:=(B.center,0)) (j:=(B.center,1)) (show(0:F3)≠1 by decide))))
 have hz:θ 1=0:=by
  by_contra ht
  exact hn (mul_right_cancel₀ ht (by linarith[he 0,he 1]))
 funext i
 fin_cases i
 ·simpa[hz] using he 0
 ·exact hz
lemma Admissible.many(h:Admissible G B):
  ∃E,Win.Populous 1 E ∧
   ∀n,∀p∈E n,obs S.pl B.root D.mkCls p:=by
 let⟨c,hc,hm⟩:=h.rich.density
 refine⟨fun n=>votes (obs S.pl B.root D.mkCls) n n,⟨.of_forall fun n=>?_,c/2,half_pos hc,?_⟩,
  fun _ _ hp=>(memVotes.mp hp).2⟩
 ·rw[one_mul]
  exact fun _ hp=>crnSub _ (memVotes.mp hp).1
 ·filter_upwards[(RectMean.votesNear hm.1 (half_pos hc)).filter_mono ULe] with n hn
  rw[sub_half] at hn
  exact hn.1
lemma fstList(G:Sched D.tests):
  ∃B:Rtd S,ListData G B B.fstPair:=by
 let⟨B,h⟩:=admissibleEx G
 let V:ℕ->B.Assignment 2:=fun _ p i=>B.fstPair (B.rAt p i)
 let⟨E,hE,hm⟩:=h.many
 let⟨r,⟨ht,hr⟩,hi,he⟩:=hE.select ((h.transport 1).and (h.rich.good.recorded (V:=V) 1 (S.patch 0).LPos
  (fun _ _ _ _=>B.fstPairBd _ _)))
 let⟨B',H⟩:=ht hi (he.mono fun n=>hm n _)
 exact⟨B',H.target,H.msrd (by
  intro p i _
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j
  ·exact constLim
  ·exact H.copySl p i) hi hr ⟨L,(S.patch 0).LPos,B'.fstPairBd⟩,
  B'.fstPairRedraws D,H.target.fstPairSpans,⟨0,fun _ _=>rfl⟩,⟨1,fun _ _=>rfl⟩⟩
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}{B B':Rtd S}
  {D:S.Data}{G:Sched D.tests}{q:ℕ->Idx}
open Pchs.Data
variable{d J t:ℕ}{v:B.Decor d}{C ε:ℝ}{E:ℕ->Set Idx}
  {z:ℕ->B.Nd->F3->ℝ}
lemma GoodNear.weaken{x y:Idx} {s k:ℕ} {w:B.Nd ->F3->ℝ} {a b:ℝ}
  (h:B.GoodNear D w x s a) (hxy:y ∈ box x k) (hst:t+k <= s) (hab:a <= b):
  B.GoodNear D w y t b:=by
 have he:box y t ⊆ box x s:=fun _ hp => boxMono hst (memBoxAdd hp hxy)
 exact⟨fun p hp hc=>(h.1 p (he hp) hc).trans hab,
  fun p u hp hu i hi hl=>(h.2 p u (he hp) (he hu) i hi hl).trans hab⟩
lemma FitsNear.reduce{x y:Idx}{k:ℕ}{w:B.Nd->F3->ℝ}
  (h:B.FitsNear D v C w y (t+k) ε)(hxy:y∈box x k):
  B.FitsNear D v C w x t ε:=by
 obtain⟨θ,hθ,hh⟩:=h
 exact⟨θ,hθ,fun p hp=>hh p (memBoxAdd hp (memBoxComm.mp hxy))⟩
def trials(E:ℕ->Set Idx) (D:S.Data) (v:B.Decor d) (C:ℝ)
  (z:ℕ->B.Nd->F3->ℝ) (J t:ℕ) (ε:ℝ) (n:ℕ):=
 (box (0,0) (J*n)).filter fun q=>q∈E n∧¬B.FitsNear D v C (z n) q t ε
lemma trialsMany(h:¬MostCtrs J E (fun n q=>B.FitsNear D v C (z n) q t ε)):
  ∃η:ℝ,0<η∧∀ᶠ n:ℕ in U,
   η*(n:ℝ)^2<=(trials E D v C z J t ε n).card:=by
 unfold MostCtrs at h
 push Not at h
 obtain⟨η,hη,hh⟩:=h
 refine⟨η,hη,?_⟩
 exact hh
def Nearby(B:Rtd S)(D:S.Data)(F:ℕ->Fset Idx)(k n:ℕ):=(F n).biUnion fun x=>(box x k).filter (obs S.pl B.root D.mkCls)
lemma nearbyPopulous{F:ℕ->Fset Idx} (h:Win.Populous J F) (k:ℕ)
  (he:∀n,∀x∈F n,∃y∈box x k,obs S.pl B.root D.mkCls y):
  Win.Populous (J+k) (B.Nearby D F k):=by
 have⟨η,hη,hh⟩:=h.dns
 refine⟨?_,η/(2*(k:ℝ)+1)^2,by positivity,?_⟩
 ·filter_upwards[h.ins,(evGe 1).filter_mono ULe] with n hn ht
  intro y hy
  have⟨x,hx,hx'⟩:=mem_biUnion.mp hy
  apply boxMono _ (memBoxAdd (memFilt.mp hx').1 (hn hx))
  rw[add_mul,add_comm]
  exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right _ ht)
 ·filter_upwards[hh] with n hn
  let V:=B.Nearby D F k n
  have hc:(F n).card<=V.card*(2*k+1)^2:=by
   have hh:F n⊆V.biUnion (fun y=>box y k):=by
    intro x hx
    have⟨y,hy,hz⟩:=he n x hx
    exact mem_biUnion.mpr ⟨y,mem_biUnion.mpr ⟨x,hx,memFilt.mpr ⟨hy,hz⟩⟩,
     memBoxComm.mp hy⟩
   exact((cardLe hh).trans card_biUnion_le).trans (by
    simp only[cardBox,sum_const,smEqMul,le_refl])
  rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact hn.trans (by exact_mod_cast hc)
lemma badRoots(h:B.Rich G)
  (hg:∀s:ℕ,∀b:ℝ,0<b->MostCtrs J E (fun n q=>B.GoodNear D (z n) q s b))
  (hf:¬MostCtrs J E (fun n q=>B.FitsNear D v C (z n) q t ε)):
  ∃J' t':ℕ,∃F:ℕ->Fset Idx,
   Win.Populous J' F∧(∀n,∀x∈F n,obs S.pl B.root D.mkCls x ∧
    ¬B.FitsNear D v C (z n) x t' ε) ∧
   ∀m:ℕ,∀b:ℝ,0<b->∀ᶠ n in U,∀x∈F n,B.GoodNear D (z n) x m b:=by
 obtain⟨k,s,hs,X,hX,hh⟩:∃k:ℕ,∃s:ℕ->ℕ,LimF s U atTop∧∃F:ℕ->Fset Idx, Win.Populous J F∧∀n,∀x∈F n, (¬B.FitsNear D v C (z n) x t ε)∧B.GoodNear D (z n) x (s n) (dyad (s n)) ∧ ∃y∈box x k,obs S.pl B.root D.mkCls y:=by
  obtain⟨η,hη,hh⟩:=trialsMany hf
  let A:=obs S.pl B.root D.mkCls
  let f:=fun x=>gate (A x)
  obtain⟨c,hc,hm⟩:=h.density
  have ht:0<η/4:=by positivity
  obtain⟨k,hk⟩:=Win.fewMiss J hm hc ht
  let W:=fun n=>(box (0,0) (J*n)).filter (Win.Miss f k)
  let V:=fun j n=>(box (0,0) (J*n)).filter fun q =>
   q∈E n∧¬B.GoodNear D (z n) q j (dyad j)
  have he (j):∀ᶠ n in U,((V j n).card:ℝ)<η/4*(n:ℝ)^2:=
   hg j _ (dyadPos j) _ ht
  obtain⟨s,hs,hv⟩:=slow _ he
  let R:=trials E D v C z J t ε
  let F:=fun n=>R n \ (V (s n) n∪W n)
  refine⟨k,s,hs,F,⟨?_,η/2,half_pos hη,?_⟩,?_⟩
  ·exact .of_forall fun _ _ hp=>(memFilt.mp (mem_sdiff.mp hp).1).1
  ·filter_upwards[hh,hk,hv] with n hn hw hv'
   have hcard:(R n).card<=(F n).card+((V (s n) n).card+(W n).card):=by
    apply le_trans _ (Nat.add_le_add_left (card_union_le _ _) _)
    exact(cardLe (show R n⊆F n∪(V (s n) n∪W n) from by
     intro x hx
     by_cases hp:x∈V (s n) n∪W n
     ·exact memUnR _ hp
     ·exact memUnL _ (mem_sdiff.mpr ⟨hx,hp⟩))).trans (card_union_le _ _)
   have hle:=Nat.cast_le (α:=ℝ) |>.mpr hcard
   push_cast at hle
   change((W n).card:ℝ)<=_ at hw
   change η*(n:ℝ)^2<=(R n).card at hn
   linarith only[hle,hw,hn,hv' (s n) le_rfl]
  ·intro n x hx
   obtain⟨hx,hb⟩:=mem_sdiff.mp hx
   obtain⟨hi,ha,hf'⟩:=memFilt.mp hx
   refine⟨hf',?_,?_⟩
   ·exact by_contra fun hp=>hb (memUnL _ (memFilt.mpr ⟨hi,ha,hp⟩))
   ·have hmiss:¬Win.Miss f k x:=
     fun hp=>hb (memUnR _ (memFilt.mpr ⟨hi,hp⟩))
    unfold Win.Miss at hmiss
    push Not at hmiss
    obtain⟨y,hy,hh⟩:=hmiss
    refine⟨x+y,boxShift _ hy,?_⟩
    by_contra he
    exact hh.ne' (gateOfNot he)
 let F:=B.Nearby D X k
 refine⟨J+k,t+k,F,nearbyPopulous hX k (fun n x hx=>(hh n x hx).2.2),?_,?_⟩
 ·intro n y hy
  obtain⟨x,hx,hp⟩:=mem_biUnion.mp hy
  obtain⟨hxy,hm⟩:=memFilt.mp hp
  exact⟨hm,fun he=>(hh n _ hx).1 (he.reduce hxy)⟩
 ·intro m b hb
  filter_upwards[hs.eventually (evGe (m+k)),
   (limOrder.mp (dyadZero.comp hs)).2 _ hb] with n hn hk
  intro y hy
  obtain⟨x,hx,hp⟩:=mem_biUnion.mp hy
  exact(hh n _ hx).2.1.weaken (memFilt.mp hp).1 hn hk.le
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}{B B':Rtd S}
  {D:S.Data}{G:Sched D.tests}{q:ℕ->Idx}
open Pchs.Data
variable{d:ℕ}{v:B.Decor d}{w:B'.Decor d}
lemma Spans.coef(h:B.Spans D v) (K:ℝ):
  ∃C:ℝ,0<C∧∀θ:Fin d->ℝ,
   (∀l,B.live D l->|∑ j,v l j*θ j|<=K)->∀j,|θ j|<=C:=by
 by_contra! he
 choose θ hb j hj using fun n:ℕ=>he ((n:ℝ)+1) (by positivity)
 have hn (n:ℕ):(n:ℝ)+1<=‖θ n‖:=by
  exact(hj n).le.trans (norm_le_pi_norm (θ n) (j n))
 have hp (n):0<‖θ n‖:=lt_of_lt_of_le (by positivity) (hn n)
 let f:=fun n=>‖θ n‖⁻¹•θ n
 have hf (n):‖f n‖=1:=by
  rw[show f n=_ from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hp n)).le,
   inv_mul_cancel₀ (hp n).ne']
 have hl:LimF f U (𝓝 (lim f)):=by
  apply limCompact (isCompact_closedBall (0:Fin d->ℝ) 1)
  exact .of_forall fun n=>by rw[Metric.mem_closedBall,dist_zero_right,hf]
 have hg:LimF (fun n=>‖θ n‖) U atTop:=
  tendsto_atTop_mono' U (.of_forall fun n=>(leAddNNR zero_le_one).trans (hn n))
   (natLim.mono_left ULe)
 have hz:lim f=0:=by
  apply h
  intro l hh
  have hc:Cts (fun x:Fin d->ℝ=>|∑ i,v l i*x i|):=by fun_prop
  apply abs_eq_zero.mp
  apply le_antisymm _ (absNN _)
  apply le_of_tendsto_of_tendsto' ((hc.tendsto _).comp hl) (hg.const_div_atTop K)
  intro n
  have h₁:∑ i,v l i*f n i=(∑ i,v l i*θ n i)/‖θ n‖:=by
   rw[sum_div]
   apply sumExt rfl
   intro i _
   simp[f,div_eq_mul_inv]
   ring
  simp[Function.comp_apply,h₁,abs_div,absOfPos (hp n)]
  exact divLeR (hb n l hh) (hp n).le
 have heq:‖lim f‖=1:=
  limUniqEv hl.norm constLim (.of_forall hf)
 rw[hz,norm_zero] at heq
 exact zero_ne_one heq
def Covers(B B':Rtd S)(D:S.Data){d:ℕ}(v:B.Decor d)(w:B'.Decor d):Prop:=∀l,B.live D l->∀j,∃l',B'.live D l'∧‖w l'-v l‖<=dyad j
lemma Covers.bd(h:Covers B B' D v w){K:ℝ}{θ:Fin d->ℝ}
  (hb:∀l',B'.live D l'->|∑ j,w l' j*θ j|<=K):
  ∀l,B.live D l->|∑ j,v l j*θ j|<=K:=by
 intro l hl
 choose u hu he using h l hl
 have hc:Cts (fun x:Fin d->ℝ=>|∑ i,x i*θ i|):=by fun_prop
 exact le_of_tendsto' ((hc.tendsto _).comp (by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards[(limOrder.mp dyadZero).2 _ hε] with k hk
  rw[dist_eq_norm]
  exact(he k).trans_lt hk)) fun k=>hb _ (hu k)
lemma Covers.spans(h:Covers B B' D v w) (hs:B.Spans D v):B'.Spans D w:=by
 intro θ hθ
 exact hs θ fun l hl=>abs_eq_zero.mp (((h.bd (K:=0) (θ:=θ) (fun l hl=>by rw[hθ _ hl,abs_zero])) l hl).antisymm (absNN _))
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}{B B':Rtd S}
  {D:S.Data}{G:Sched D.tests}{q:ℕ->Idx}
open Pchs.Data
variable{d:ℕ}{v:B.Decor d}{w:B'.Decor d}
def Recaptures(B:Rtd S)(D:S.Data){d:ℕ}(v:B.Decor d)(q:ℕ->Idx):Prop:=∀l,B.live D l->∀j,∃x:Idx,∀ᶠ n in U,∃p:B.Nd,p.val=q n+x ∧
  B.live D (B.rAt p (B.role l))∧‖v (B.rAt p (B.role l))-v l‖<dyad j
lemma Msrd.recapture(h:B.Msrd D v) (J:ℕ):
  Typ (fun r:Root (Win.Cls J)=>Win.Interior J r ->
   B.Recaptures D v (Win.ctrs J r)):=by
 have hh (l:B.Car) (hl:B.live D l) j:Typ ((fun (l:{l:B.Car // B.live D l}) j (r:Root (Win.Cls J)) =>
  Win.Interior J r->∃x:Idx,∀ᶠ n in U,∃p:B.Nd,p.val=Win.ctrs J r n+x ∧
   B.live D (B.rAt p (B.role l.val))∧‖v (B.rAt p (B.role l.val))-v l.val‖<dyad j) ⟨l,hl⟩ j):=by
  let i:=B.role l
  let f:=fun x:Bundle d=>max (dyad j-‖(x i).1-v l‖) 0
  have hf:Cts f:=by unfold f;fun_prop
  let⟨c,hc,he⟩:=h.law (some i) f hf
  have hp:B.rAt (B.rep l).1 i=l:=B.carRep l
  have hm:B.sees D (some i) (B.rep l).1:=by rw[sees,hp];exact hl
  apply(Win.seen J hc (by
   apply he (fun _=>leMaxR _ _) _ hm
   unfold f readBundle bundle
   rw[hp,if_pos hl]
   simp only[hp,sub_self,norm_zero,sub_zero]
   exact lt_of_lt_of_le (dyadPos _) (leMaxL _ _))).mono
  intro r hr hi
  let⟨x,hx⟩:=hr hi
  refine⟨x,?_⟩
  filter_upwards[hx] with n hn
  unfold readVals cls at hn
  split at hn
  ·rename_i hq
   let p:B.Nd:=⟨Win.ctrs J r n+x,hq⟩
   change 0<(if B.sees D (some i) p then f (B.readBundle D v p) else 0) at hn
   rw[sees] at hn
   split at hn
   ·rename_i hu
    refine⟨p,rfl,hu,?_⟩
    unfold f readBundle bundle at hn
    rw[if_pos hu,lt_max_iff] at hn
    exact sub_pos.mp (hn.resolve_right (lt_irrefl _))
   ·exact(lt_irrefl _ hn).elim
  ·exact(lt_irrefl _ hn).elim
 exact (Typ.all (fun l:{l:B.Car // B.live D l} =>
  Typ.nat (fun j=>hh l l.2 j))).mono fun _ hr hi l hl j=>hr ⟨l,hl⟩ j hi
lemma Transport.cover(H:Transport B B' G q)
  (hu:B.Recaptures D v q)
  (hv:∀p:B'.Nd,∀i,B'.live D (B'.rAt p i) ->
   LimF (fun n=>v (B.rAt (B.copyNode q p n) i)) U (𝓝 (w (B'.rAt p i)))):
  Covers B B' D v w:=by
 intro l hl j
 let⟨x,hx⟩:=hu l hl j
 let p:B'.Nd:=⟨x,(by
  apply(H.active x).mpr
  filter_upwards[hx] with n hn
  let⟨p,he,_⟩:=hn
  rw[←he]
  exact p.2)⟩
 let i:=B.role l
 have hh:∀ᶠ n in U,B.live D (B.rAt (B.copyNode q p n) i) ∧
   ‖v (B.rAt (B.copyNode q p n) i)-v l‖<dyad j:=by
  filter_upwards[hx,H.copy p] with n hn hk
  let⟨u,he,hu⟩:=hn
  rw[show B.copyNode q p n=u from Subtype.ext (hk.trans he.symm)]
  exact hu
 have he:=(H.copyLive p i).mpr (hh.mono fun _ hn=>hn.1)
 exact⟨_,he,le_of_tendsto ((hv p i he).sub_const (v l)).norm
  (hh.mono fun _ hn=>hn.2.le)⟩
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}{B B':Rtd S}
  {D:S.Data}{G:Sched D.tests}{q:ℕ->Idx}
open Pchs.Data
variable{d:ℕ}{v:B.Decor d}{w:B'.Decor d}
variable{z:ℕ->B.Nd->F3->ℝ}{g:B'.Car->ℝ}
def Via(B:Rtd S) (D:S.Data) (q:ℕ->Idx) (z:ℕ->B.Nd->F3->ℝ):Prop:=
 ∀t:ℕ,∀ε:ℝ,0<ε->∀ᶠ n in U,B.GoodNear D (z n) (q n) t ε
def OldLim(B B':Rtd S)(D:S.Data)(q:ℕ->Idx)
  (v:B.Decor d)(w:B'.Decor d):Prop:=∀p:B'.Nd,∀i,B'.live D (B'.rAt p i) ->
  LimF (fun n=>v (B.rAt (B.copyNode q p n) i)) U (𝓝 (w (B'.rAt p i)))
def NewLim(B B':Rtd S)(D:S.Data)(q:ℕ->Idx)
  (z:ℕ->B.Nd->F3->ℝ)(g:B'.Car->ℝ):Prop:=∀p:B'.Nd,∀i,B'.live D (B'.rAt p i) ->
  LimF (fun n=>z n (B.copyNode q p n) i) U (𝓝 (g (B'.rAt p i)))
namespace Transport
variable(H:Transport B B' G q)
include H in
lemma copyMem(p:B'.Nd){t:ℕ}(ht:reach p<=t):
  ∀ᶠ n in U,(B.copyNode q p n).val∈box (q n) t:=by
 filter_upwards[H.copy p] with n hn
 rw[hn]
 exact boxMono ht (reachMem _ _)
include H in
lemma oldLim{K:ℝ} (hb:∀l,∀j,|v l j|<=K):
  ∃w:B'.Decor d,OldLim B B' D q v w∧∀l,∀j,|w l j|<=K:=by
 let f:=fun l n=>v (B.rAt (B.copyNode q (B'.rep l).1 n) (B'.rep l).2)
 let w:=fun l j=>lim (fun n=>f l n j)
 have he (l) (j):LimF (fun n=>f l n j) U (𝓝 (w l j)):=
  limBdd (.of_forall fun _=>hb _ _)
 refine⟨w,?_,fun l j=>le_of_tendsto' (he l j).abs fun _=>hb _ _⟩
 intro p i _
 let l:=B'.rAt p i
 apply(show LimF (f l) U (𝓝 (w l)) from tendsto_pi_nhds.mpr (he l)).congr'
 exact(H.copyCar (B'.carRep l)).mono fun _ hn=>congrArg v hn
include H in
lemma viaChange(ha:B.Via D q z) {p u:B'.Nd} {i j:F3}
  (hl:B'.live D (B'.rAt p i)) (he:B'.rAt p i=B'.rAt u j):
  LimF (fun n=>z n (B.copyNode q p n) i-z n (B.copyNode q u n) j) U (𝓝 0):=by
 have hh:i=j:=B'.sameRole (i:=(p,i)) (j:=(u,j)) he
 subst j
 apply Metric.tendsto_nhds.mpr
 intro ε hε
 filter_upwards[ha (max (reach p) (reach u)) _ (half_pos hε),H.copyMem p (leMaxL _ (reach u)),
  H.copyMem u (leMaxR (reach p) _),H.copyCar he,(H.copyLive p i).mp hl]
  with n hn hp hu hk hv
 rw[Real.dist_eq,sub_zero]
 exact(hn.2 _ _ hp hu i hk hv).trans_lt (half_lt_self hε)
include H in
lemma newLim{K:ℝ} (hb:∀n p i,|z n p i|<=K) (ha:B.Via D q z):
  ∃g:B'.Car->ℝ,NewLim B B' D q z g∧∀l,|g l|<=K:=by
 let f:=fun l n=>z n (B.copyNode q (B'.rep l).1 n) (B'.rep l).2
 let g:=fun l=>lim (f l)
 have he (l):LimF (f l) U (𝓝 (g l)):=limBdd (.of_forall fun _=>hb _ _ _)
 refine⟨g,?_,fun l=>le_of_tendsto' (he l).abs fun _=>hb _ _ _⟩
 intro p i hp
 let l:=B'.rAt p i
 have hu:=(H.viaChange ha hp ((B'.carRep l).symm)).add (he l)
 rw[zero_add] at hu
 apply hu.congr'
 exact .of_forall fun _=>sub_add_cancel _ _
end Transport
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}{B B':Rtd S}
  {D:S.Data}{G:Sched D.tests}{q:ℕ->Idx}
open Pchs.Data
variable{d:ℕ}{v:B.Decor d}{w:B'.Decor d}
variable{z:ℕ->B.Nd->F3->ℝ}{g:B'.Car->ℝ}
lemma detLim{x y:ℕ->F3->ℝ} {m u:F3->ℝ}
  (hx:∀i,LimF (fun n=>x n i) U (𝓝 (m i)))
  (hy:∀i,LimF (fun n=>y n i) U (𝓝 (u i))):
  LimF (fun n=>detTest (x n) (y n)) U (𝓝 (detTest m u)):=
 ((((hx 1).sub (hx 2)).mul (hy 0)).add (((hx 2).sub (hx 0)).mul (hy 1))).add
  (((hx 0).sub (hx 1)).mul (hy 2))
namespace Transport
variable(H:Transport B B' G q)
include H in
lemma oldRedraw(h:OldLim B B' D q v w) (hv:B.Redraws D v):
  B'.Redraws D w:=by
 intro p hp j
 let s:=fun n=>B.copyNode q p n
 let x:=fun n=>B.slp∘B.rAt (s n)
 let y:=fun n i=>v (B.rAt (s n) i) j
 exact limUniqEv (detLim (x:=x) (y:=y) (m:=B'.slp∘B'.rAt p)
  (u:=fun i=>w (B'.rAt p i) j) (H.copySl p)
   (fun i=>(tendsto_pi_nhds.mp (h p i (H.target.rich.good.selLive hp i))) j)) constLim
  (((H.copySel p).mp hp).mono fun _ hn=>hv _ hn j)
include H in
lemma newRedraw(h:NewLim B B' D q z g) (ha:B.Via D q z) (p:B'.Nd)
  (hp:B'.sel D p):
  detTest (B'.slp∘B'.rAt p) (g∘B'.rAt p)=0:=by
 let s:=fun n=>B.copyNode q p n
 let x:=fun n=>B.slp∘B.rAt (s n)
 let y:=fun n=>z n (s n)
 apply tendsto_nhds_unique (detLim (x:=x) (y:=y) (m:=B'.slp∘B'.rAt p)
  (u:=g∘B'.rAt p) (H.copySl p)
   (fun i=>h p i (H.target.rich.good.selLive hp i)))
 apply Metric.tendsto_nhds.mpr
 intro ε hε
 filter_upwards[ha (reach p) _ (half_pos hε),H.copyMem p le_rfl,(H.copySel p).mp hp]
  with n hn hm hk
 rw[Real.dist_eq,sub_zero]
 exact(hn.1 _ hm hk).trans_lt (half_lt_self hε)
include H in
lemma oldOne(h:OldLim B B' D q v w)
  (hv:∃j,∀l,B.live D l->v l j=1):∃j,∀l,B'.live D l->w l j=1:=by
 obtain⟨j,hj⟩:=hv
 refine⟨j,fun l hl=>?_⟩
 let p:=(B'.rep l).1
 let i:=(B'.rep l).2
 have he:B'.rAt p i=l:=B'.carRep l
 have hh:B'.live D (B'.rAt p i):=he.symm ▸ hl
 have hw:=tendsto_pi_nhds.mp (h p i hh) j
 rw[he] at hw
 exact limUniqEv hw constLim
  (((H.copyLive p i).mp hh).mono fun _ hn=>hj _ hn)
include H in
lemma oldSl(h:OldLim B B' D q v w)
  (hv:∃j,∀l,B.live D l->v l j=B.slp l):
  ∃j,∀l,B'.live D l->w l j=B'.slp l:=by
 obtain⟨j,hj⟩:=hv
 refine⟨j,fun l hl=>?_⟩
 let p:=(B'.rep l).1
 let i:=(B'.rep l).2
 have he:=B'.carRep l
 have hh:=he.symm ▸ hl
 rw[←he]
 exact limUniqEv (tendsto_pi_nhds.mp (h p i hh) j)
  (H.copySl p i) (((H.copyLive p i).mp hh).mono fun _ hn=>hj _ hn)
end Transport
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}{B B':Rtd S}
  {D:S.Data}{G:Sched D.tests}{q:ℕ->Idx}
open Pchs.Data
variable{d:ℕ}{v:B.Decor d}{w:B'.Decor d}
variable{z:ℕ->B.Nd->F3->ℝ}{g:B'.Car->ℝ}
lemma Transport.fit(H:Transport B B' G q)
  (hv:OldLim B B' D q v w) (hg:NewLim B B' D q z g)
  {θ:Fin d->ℝ} (he:∀l,B'.live D l ->g l = ∑ j,w l j * θ j)
  {C:ℝ} (hc:∀j,|θ j| <= C) (t:ℕ) {ε:ℝ} (hε:0 < ε):
  ∀ᶠ n in U,B.FitsNear D v C (z n) (q n) t ε:=by
 let P:=fun n (x:Idx) (i:F3) =>
  ∀p:B.Nd,p.val = q n+x ->B.live D (B.rAt p i) ->
   |z n p i - ∑ j,v (B.rAt p i) j * θ j| <= ε
 have hh (x:Idx) (i:F3):∀ᶠ n in U,P n x i:=by
  by_cases hx:S.active (S.atIdx B'.root x)
  ·let u:B'.Nd:=⟨x,hx⟩
   by_cases hl:B'.live D (B'.rAt u i)
   ·have ha:Cts (fun v:Fin d->ℝ => ∑ j,v j * θ j):=by fun_prop
    have hw:=((hg u i hl).sub ((ha.tendsto _).comp (hv u i hl))).abs
    rw[he _ hl,sub_self,abs_zero] at hw
    filter_upwards[H.copy u,(limOrder.mp hw).2 _ hε] with n hn hk
    intro p hp _
    rw[show p = B.copyNode q u n from Subtype.ext (hp.trans hn.symm)]
    exact hk.le
   ·have hh:=Ultrafilter.eventually_not.mpr (mt (H.copyLive u i).mpr hl)
    filter_upwards[H.copy u,hh] with n hn hk
    intro p hp hv
    rw[show p = B.copyNode q u n from Subtype.ext (hp.trans hn.symm)] at hv
    exact(hk hv).elim
  ·filter_upwards[H.inactive hx] with n hn
   intro p hp _
   rw[←hp] at hn
   exact(hn p.2).elim
 filter_upwards[((eventually_all_finite (box (0,0) t).finite_toSet).mpr
   fun x _ => eventually_all.mpr (hh x))] with n hn
 refine⟨θ,hc,?_⟩
 intro p hp i hl
 have hm:p.val - q n ∈ box (0,0) t:=by
  rw[memBox] at hp ⊢
  simp[Prod.fst_sub,Prod.snd_sub]
  omega
 exact hn _ hm i p (add_sub_cancel _ _).symm hl
def extended(w:B.Decor d) (g:B.Car->ℝ):B.Decor (d+1):=
 fun l=>Fin.cons (g l) (w l)
lemma extendedSpans(hw:B'.Spans D w)
  (he:¬ ∃θ:Fin d->ℝ,∀l,B'.live D l ->g l=∑ j,w l j*θ j):
  B'.Spans D (extended w g):=by
 intro θ hθ
 have hs (l)(hl:B'.live D l):
   g l*θ 0+∑ j:Fin d,w l j*θ j.succ=0:=by
  simpa[Fin.sum_univ_succ,extended,Fin.cons_zero,Fin.cons_succ] using hθ l hl
 have hz:θ 0=0:=by
  by_contra hn
  apply he
  refine⟨fun j=>-(θ j.succ)/θ 0,?_⟩
  intro l hl
  simp[←mul_div_assoc,mul_neg,sum_neg_distrib,←sum_div]
  rw[eq_div_iff hn]
  linarith[hs l hl]
 funext i
 refine Fin.cases hz ?_ i
 intro j
 exact congrFun (by
  apply hw
  intro l hl
  simpa[hz] using hs l hl) j
end
section
variable{L a δ:ℝ}{S:Pchs L a δ}{B B':Rtd S}
  {D:S.Data}{G:Sched D.tests}{q:ℕ->Idx}
open Pchs.Data
variable{d:ℕ}{v:B.Decor d}{w:B'.Decor d}
variable{z:ℕ->B.Nd->F3->ℝ}{g:B'.Car->ℝ}
def stacked(v:B.Decor d) (z:ℕ->B.Nd->F3->ℝ):
  ℕ->B.Assignment (d+1):=
 fun n p i=>Fin.cons (z n p i) (v (B.rAt p i))
lemma stackBd{K M:ℝ}(hz:∀n p i,|z n p i|<=K)
  (hv:∀l,∀j,|v l j|<=M):
  ∀n p i j,|stacked v z n p i j|<=max K M:=by
 intro n p i j
 refine Fin.cases ?_ (fun u=>?_) j
 ·exact(hz _ _ _).trans (leMaxL _ _)
 ·simpa[stacked,Fin.cons_succ] using
   (hv (B.rAt p i) u).trans (leMaxR K M)
lemma extendedBd{K M:ℝ}(hg:∀l,|g l|<=K)(hw:∀l,∀j,|w l j|<=M):
  ∀l j,|extended w g l j|<=max K M:=by
 intro l j
 refine Fin.cases ?_ (fun u=>?_) j
 ·exact(hg _).trans (leMaxL _ _)
 ·simpa[extended,Fin.cons_succ] using(hw l u).trans (leMaxR K M)
lemma stackedLim(hv:OldLim B B' D q v w) (hg:NewLim B B' D q z g):
  Transfers B B' D q (stacked v z) (extended w g):=by
 intro p i hl
 apply tendsto_pi_nhds.mpr
 intro j
 refine Fin.cases ?_ (fun u=>?_) j
 ·exact hg _ _ hl
 ·simpa[stacked,extended,Fin.cons_succ] using tendsto_pi_nhds.mp (hv p i hl) u
lemma extendedRedraws(hw:B'.Redraws D w)
  (hg:∀p:B'.Nd,B'.sel D p->detTest (B'.slp∘B'.rAt p)
   (g∘B'.rAt p)=0):B'.Redraws D (extended w g):=by
 intro p hp j
 refine Fin.cases ?_ (fun u=>?_) j
 ·exact hg _ hp
 ·simpa[extended,Fin.cons_succ] using hw p hp u
lemma extendedPreserves{f:B'.Car->ℝ}
  (h:∃j,∀l,B'.live D l->w l j=f l):
  ∃j,∀l,B'.live D l->extended w g l j=f l:=by
 obtain⟨j,hj⟩:=h
 exact⟨j.succ,fun l hl=>by rw[extended,Fin.cons_succ,hj _ hl]⟩
lemma ListData.augment(h:ListData G B v) {K C:ℝ} (hK:0 < K)
  (hC:∀θ:Fin d->ℝ,(∀l,B.live D l -> |∑ j,v l j * θ j| <= K) -> ∀j,|θ j| <= C)
  {J:ℕ} {E:ℕ ->Set Idx} (hb:∀n p i,|z n p i| <= K)
  (hg:∀t:ℕ,∀ε:ℝ,0 < ε ->MostCtrs J E (fun n q => B.GoodNear D (z n) q t ε))
  {t:ℕ} {ε:ℝ} (hε:0 < ε)
  (hf:¬MostCtrs J E (fun n q => B.FitsNear D v C (z n) q t ε)):
  ∃B':Rtd S,∃w':B'.Decor (d+1),ListData G B' w':=by
 obtain⟨J',t',F,hF,hbad,hgood⟩:=badRoots h.root.rich hg hf
 obtain⟨M,_,hm⟩:=h.msrd.bdd
 have hp:0 < max K M:=hK.trans_le (leMaxL _ _)
 have he:=h.root.rich.good.recorded J' hp (stackBd hb hm)
 obtain⟨r,⟨hs,ht,hr⟩,hi,hx⟩:=
  hF.select ((h.root.transport J').and (he.and (h.msrd.recapture J')))
 let q:=Win.ctrs J' r
 obtain⟨B',H⟩:=hs hi (hx.mono fun n hn=>(hbad n _ hn).1)
 have ha:B.Via D q z:=
  fun m b hb=>(hx.and (hgood m b hb)).mono fun _ hn => hn.2 _ hn.1
 obtain⟨w,hw,hw'⟩:=H.oldLim hm
 obtain⟨g,hl,hl'⟩:=H.newLim hb ha
 have hv:=H.msrd (stackedLim hw hl) hi ht ⟨_,hp,extendedBd hl' hw'⟩
 have hc:=H.cover (hr hi) (w:=w) hw
 refine⟨B',extended w g,H.target,hv,
  extendedRedraws (H.oldRedraw hw h.redraws) (H.newRedraw hl ha),
  (by
   apply extendedSpans (hc.spans h.spans)
   rintro⟨θ,hθ⟩
   have he:=hC θ (hc.bd (by intro l hl;rw[←hθ l hl];exact hl' l))
   obtain⟨_,h₁,h₂⟩:=((hx.mono fun n hn=>(hbad n _ hn).2).and (H.fit hw hl hθ he t' hε)).exists
   exact h₁ h₂),
  ?_,?_⟩
 ·exact extendedPreserves (f:=fun _=>1) (H.oldOne hw h.one)
 ·exact extendedPreserves (H.oldSl hw h.slp)
end
end Rtd
end RC.FR
end

section
open Filter Topology MeasureTheory Finset
section
open scoped Classical
namespace RC.FR.Sweep
open Arrays
section
lemma sumWins(J R K T:ℕ) (hT:0<T) (hR:K*T<=R)
  (f:Idx->ℝ) (hf:∀i,0<=f i):
  ∑ q∈box 0 (J*R),(∑ p∈box q (K*T),f p)/(T:ℝ)^2 <=
   cap K*∑ p∈box 0 ((J+1)*R),f p:=by
 have he (q:Idx) (hq:q∈(box 0 (J*R))):
   ∑ p∈box q (K*T),f p=∑ p∈(box 0 ((J+1)*R)),if p∈box q (K*T) then f p else 0:=by
  rw[←sum_filter]
  refine sumExt ?_ fun _ _=>rfl
  ext p
  rw[memFilt]
  refine⟨fun hp=>⟨?_,hp⟩,fun h=>h.2⟩
  exact boxMono (by rw[add_mul,one_mul];omega:K*T+J*R<=(J+1)*R) (memBoxAdd hp hq)
 rw[←sum_div,div_le_iff₀ (by positivity:0<(T:ℝ)^2),sumExt rfl he,sum_comm]
 rw[mul_sum,sum_mul]
 apply sumLe
 intro p _
 rw[←sum_filter,sum_const,nsmul_eq_mul,mul_right_comm (cap K)]
 apply mulLeR _ (hf p)
 apply le_trans _ (boxCardLe K hT p)
 exact Nat.cast_le.mpr (cardLe fun _ h=>memBoxComm.mp (memFilt.mp h).2)
def SmallSum(J:ℕ)(f:ℕ->ℕ->Idx->ℝ):Prop:=∀ε:ℝ,0<ε->∀ᶠ T:ℕ in atTop,∀ᶠ R in U,
  ∑ q∈box 0 (J*R),|f T R q|<=ε*(R:ℝ)^2
lemma SmallSum.tendsto{J:ℕ} {f:ℕ->ℕ->Idx->ℝ} (h:SmallSum J f):
  LimF (fun x:Τ=>f x.1 x.2.1 x.2.2) (typ J) (𝓝 0):=by
 apply Metric.tendsto_nhds.mpr
 intro η hη
 refine evtTyp.mpr fun ε hε=>?_
 filter_upwards[h (η*ε/2) (by positivity)] with T ht
 filter_upwards[ht,(evGt 0).filter_mono ULe] with R hr hR
 apply lt_of_mul_lt_mul_left _ hη.le
 let S:=box 0 (J*R)
 let A (q:Idx):=¬dist (f T R q) 0<η
 rw[←nsmul_eq_mul',←sum_const]
 refine lt_of_le_of_lt (b:=∑ q∈S,|f T R q|) ?_ (hr.trans_lt ?_)
 ·refine le_trans (sumLe (g:=fun q=>|f T R q|) ?_) ?_
  ·intro q hq
   simp at hq
   exact hq.2
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>absNN _)
 ·rw[←mul_assoc]
  exact mul_lt_mul_of_pos_right (half_lt_self (by positivity)) (by positivity)
lemma localizeSmall{J K:ℕ}{f:ℕ->ℕ->Idx->ℝ}
  (h:SmallSum (J+1) f):
  SmallSum J (fun T R q=>(∑ p∈box q (K*T),|f T R p|)/(T:ℝ)^2):=by
 intro ε hε
 have hc:=capPos K
 filter_upwards[h _ (div_pos hε hc),evGt 0] with T ht hT
 filter_upwards[ht,(evGe (K*T)).filter_mono ULe] with R hr hR
 apply le_trans _ ((mulLeL hr hc.le).trans_eq (by
  rw[←mul_assoc,mul_div_cancel₀ _ hc.ne']))
 have he (q:Idx):0<=(∑ p∈box q (K*T),|f T R p|)/T^2:=by positivity
 simp[absOfNN (he _)]
 exact sumWins J R K T hT hR _ (fun _=>absNN _)
end
section
def Thin(g:ℕ->Idx->ℝ):Prop:=(∀ᶠ j in atTop,∀p,0<=g j p) ∧
 ∀ᶠ j in atTop,∃d:ℝ,|d|<=dyad j∧RectMean (g j) d
variable{ι:Type*}{F:Filter ι}{q:ι->Idx}{R:ι->ℕ}
def amount(q:Idx)(R K:ℕ)(u:Idx->ℝ):ℝ:=(∑ p∈box q (K*R),u p)/(R:ℝ)^2
structure Scales(F:Filter ι) (q:ι->Idx) (R:ι->ℕ):Prop where
 large:LimF R F atTop
 thin:∀g,Thin g->∀b:ℕ->ℕ,∃j:ℕ->ℕ,
  LimF j atTop atTop∧LimF (fun n=>(b (j n):ℝ)/n) atTop (𝓝 0) ∧
  ∀K,LimF (fun i=>amount (q i) (R i) K (g (j (R i)))) F (𝓝 0)
lemma later{P:ℕ->ℕ->Prop} (hp:∀ᶠ j in atTop,∀ᶠ n in atTop,P j n):
  ∃j:ℕ->ℕ,LimF j atTop atTop∧∀ᶠ n in atTop,P (j n) n:=by
 let⟨m,hm⟩:=eventually_atTop.1 hp
 refine⟨(fun n=>Nat.findGreatest (fun k=>P k n) n),tendsto_atTop.mpr ?_,?_⟩
 ·intro l
  filter_upwards[hm (max l m) (leMaxR _ _),evGe (max l m)] with n hn h
  exact(leMaxL _ _).trans (Nat.le_findGreatest h hn)
 filter_upwards[hm m le_rfl,evGe m] with n hn h
 exact Nat.findGreatest_spec (P:=fun k=>P k n) h hn
lemma slowParam(b:ℕ->ℕ)(j:ℕ->ℕ)(hj:LimF j atTop atTop)
  (h:∀ᶠ n:ℕ in atTop,(b (j n):ℝ)/n<=dyad (j n)):LimF (fun n=>(b (j n):ℝ)/n) atTop (𝓝 0):=squeeze_zero' (.of_forall fun _=>by positivity) h (dyadZero.comp hj)
lemma fixParam(b:ℕ->ℕ)(j:ℕ):
  ∀ᶠ n:ℕ in atTop,(b j:ℝ)/n<=dyad j:=by
 have hh:=invNat.const_mul (b j:ℝ)
 rw[mul_zero] at hh
 filter_upwards[hh.eventually (gt_mem_nhds (dyadPos j))] with n hn
 rw[div_eq_mul_inv]
 exact le_of_lt hn
lemma global:Scales atTop (fun _:ℕ=>0) id:=by
 refine⟨tendsto_id,?_⟩
 intro g h b
 let good (j n:ℕ):=(b j:ℝ)/n≤dyad j∧∀K≤j,
  |amount 0 n K (g j)|≤(8*(K+1:ℝ)^2)*dyad j
 have hh:∀ᶠ j in atTop,∀ᶠ n in atTop,good j n:=by
  filter_upwards[h.1,h.2] with j hj hh
  have⟨d,hd,hm⟩:=hh
  refine(fixParam b j).and ((eventually_all_finite (Set.finite_Iic j)).mpr ?_)
  intro K _
  filter_upwards[evGt 0,rectUp hj hm hd (dyadPos j) K] with n hn hN
  have ha:0≤amount 0 n K (g j):=
   div_nonneg (sum_nonneg fun p _=>hj p) (sqNN _)
  rw[absOfNN ha]
  exact(div_le_iff₀ (by positivity:0<(n:ℝ)^2)).mpr hN
 have⟨ν,hν,hg⟩:=later hh
 refine⟨ν,hν,slowParam b ν hν (hg.mono fun _ h=>h.1),fun K=>?_⟩
 refine toZero (8*(K+1:ℝ)^2) fun ε hε=>?_
 filter_upwards[hg,hν.eventually (evGe K),
  hν.eventually (dyadZero.eventually (gt_mem_nhds hε))] with n hn hk he
 exact(hn.2 _ hk).trans (mulLeL (le_of_lt he) (by positivity))
lemma locFld(J:ℕ) {g:ℕ->Idx->ℝ} (h:Thin g) (j:ℕ->ℕ)
  (hj:LimF j atTop atTop):SmallSum J (fun T _ p=>g (j T) p):=by
 intro ε hε
 have ht:=(dyadZero.comp hj).const_mul (8*(J+1:ℝ)^2)
 rw[mul_zero] at ht
 filter_upwards[hj.eventually h.1,hj.eventually h.2,ht.eventually (gt_mem_nhds hε)]
  with T hn hT he
 obtain⟨d,hd,hm⟩:=hT
 filter_upwards[(rectUp hn hm hd (dyadPos (j T)) J).filter_mono ULe] with R hr
 simp[absOfNN (hn _)]
 exact hr.trans (mulLeR (le_of_lt he) (sqNN _))
lemma Scales.mono{G:Filter ι}(h:Scales F q R)(hG:G<=F):Scales G q R:=by
 refine⟨h.large.mono_left hG,fun f hf b=>?_⟩
 obtain⟨ν,hν,hb,hh⟩:=h.thin f hf b
 exact⟨ν,hν,hb,fun K=>(hh K).mono_left hG⟩
end
section
def pixel(q:Idx)(R:ℕ)(p:Idx):Pt:=(R:ℝ)⁻¹•idxReal (p-q)
lemma idxLe{p q:Idx}{k:ℕ}:‖idxReal (p-q)‖<=k↔p∈box q k:=by
 simp only[memBox,idxReal,Prod.fst_sub,Prod.snd_sub,Prod.norm_def,max_le_iff,
  Real.norm_eq_abs,abs_le,Int.cast_sub]
 constructor
 ·intro h
  suffices ((q.1:ℝ)-k<=p.1∧(p.1:ℝ)<=q.1+k) ∧
    ((q.2:ℝ)-k<=p.2∧(p.2:ℝ)<=q.2+k) by exact_mod_cast this
  constructor <;> constructor <;> linarith
 ·intro h
  have hh:((q.1:ℝ)-k<=p.1∧(p.1:ℝ)<=q.1+k) ∧
    ((q.2:ℝ)-k<=p.2∧(p.2:ℝ)<=q.2+k):=by exact_mod_cast h
  constructor <;> constructor <;> linarith
lemma pixelLe{p q:Idx}{K R:ℕ}(hR:0<R):‖pixel q R p‖<=K↔p∈box q (K*R):=by rw[pixel,norm_smul,Real.norm_eq_abs,absOfNN (by positivity:0<=(R:ℝ)⁻¹),
  ←div_eq_inv_mul,div_le_iff₀ (by positivity:0<(R:ℝ)),←Nat.cast_mul,idxLe]
lemma shiftedSum(t q:Idx) (n:ℕ) (f:Idx->ℝ):
  ∑ p∈box q n,f (t+p)=∑ p∈box (t+q) n,f p:=by
 refine sum_bij' (fun p _=>t+p) (fun p _=>p-t) ?_ ?_ ?_ ?_ (fun _ _=>rfl)
 ·intro p hp
  simp[memBox,Prod.fst_add,Prod.snd_add] at hp ⊢
  omega
 ·intro p hp
  simp[memBox,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hp ⊢
  omega
 ·intro p _
  abel
 ·intro p _
  abel
def raster(q:Idx)(R K:ℕ)(u:Idx->ℝ)(ψ:Pt->ℝ):=amount q R K fun p=>u p*ψ (pixel q R p)
lemma rasterShift(q t:Idx)(R K:ℕ)(u:Idx->ℝ)(ψ:Pt->ℝ):
  raster q R K (fun p=>u (t+p)) ψ=raster (t+q) R K u ψ:=by
 unfold raster amount
 rw[←shiftedSum]
 simp[pixel,add_sub_add_left_eq_sub]
lemma rasterExpand{q:Idx}{R K:ℕ}(hR:0<R)(u:Idx->ℝ)
  {ψ:Pt->ℝ}(hψ:Off ψ K)(S:Fset Idx)(hs:box q (K*R)⊆S):
  raster q R K u ψ=(∑ p∈S,u p*ψ (pixel q R p))/(R:ℝ)^2:=by
 unfold raster amount
 rw[sum_subset hs]
 intro p _ hp
 rw[hψ _ (le_of_not_ge (mt (pixelLe hR).mp hp)),mul_zero]
lemma rasterClose{q t:Idx} {R k K:ℕ} (hR:0<R) (hk:k<=R)
  (ht:t∈box 0 k) {u:Idx->ℝ} {M:ℝ} (hu:∀p,|u p|<=M)
  {ψ:Pt->ℝ} (hψ:Off ψ K) {ε:ℝ} (he:0<=ε)
  (hs:∀x y,dist x y<=(k:ℝ)/R->|ψ x-ψ y|<=ε):
  |raster q R K (fun p=>u (t+p)) ψ-raster q R K u ψ|<=cap (K+1)*M*ε:=by
 let S:=box q ((K+1)*R)
 have htq:t+q∈box q k:=idxLe.mp (by simpa using idxLe.mpr ht)
 have h₁:box (t+q) (K*R)⊆S:=fun _ h =>
  boxMono (by rw[add_mul,one_mul];omega:K*R+k<=(K+1)*R) (memBoxAdd h htq)
 have h₂:box q (K*R)⊆S:=boxMono (Nat.mul_le_mul_right _ (Nat.le_succ K))
 rw[rasterShift,rasterExpand hR _ hψ S h₁,rasterExpand hR _ hψ S h₂,←sub_div,abs_div,
  absOfNN (sqNN (R:ℝ)),div_le_iff₀ (by positivity:0<(R:ℝ)^2)]
 apply(sumErr S _ _ (M*ε) ?_).trans
 ·have hm:=(absNN _).trans (hu 0)
  exact(mulLeR (boxCardLe (K+1) hR q)
   (mulNN hm he)).trans_eq (by ring)
 intro p _
 rw[←mul_sub,abs_mul]
 exact mul_le_mul (hu p) (hs _ _ ((by
  rw[dist_eq_norm,pixel,pixel,←smul_sub,←idxRealSub,
   show(p-(t+q))-(p-q)=-(t-0) by abel,
   show idxReal (-(t-0))=-idxReal (t-0) by ext <;> simp[idxReal],
   norm_smul,norm_neg,Real.norm_eq_abs,absOfNN (by positivity:0<=(R:ℝ)⁻¹),
   ←div_eq_inv_mul]
  exact divLeR (idxLe.mpr ht) (Nat.cast_nonneg _)))) (absNN _) ((absNN _).trans (hu p))
end
end RC.FR.Sweep
end
section
open scoped Classical BigOperators
namespace RC.FR.Sweep
open Arrays Average
lemma avgBd{α:Type*} {S:Fset α} (hs:S.Nonempty)
  {f:α->ℝ} {a C:ℝ} (h:∀i∈S,|a-f i|<=C):
  |a-𝔼 i∈S,f i|<=C:=by
 have hh:(𝔼 _i∈S,(a-C))<=𝔼 i∈S,f i:=
  expect_le_expect (f:=fun _=>a-C) (g:=f) fun i hi=>by linarith[(abs_le.mp (h i hi)).2]
 rw[expect_const hs] at hh
 have ht:(𝔼 i∈S,f i)<=a+C:=
  expect_le hs fun i hi=>by linarith[(abs_le.mp (h i hi)).1]
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma rasterAvg(q:Idx)(R K k:ℕ)(u:Idx->ℝ)(ψ:Pt->ℝ):raster q R K (rectShift u k) ψ=𝔼 b∈range k,𝔼 a∈range k,
   raster q R K (fun p=>u (((a:ℤ),(b:ℤ))+p)) ψ:=by simp only[raster,amount,rectShift,rectangle,sgn,if_true,expect_mul,←expect_sum_comm,expect_div]
lemma rasterSmooth{q:Idx}{R k K:ℕ}(hR:0<R)(hk:k<=R)(hk':0<k)
  {u:Idx->ℝ}{M:ℝ}(hu:∀p,|u p|<=M)
  {ψ:Pt->ℝ}(hψ:Off ψ K){ε:ℝ}(he:0<=ε)
  (hs:∀x y,dist x y<=(k:ℝ)/R->|ψ x-ψ y|<=ε):
  |raster q R K u ψ-raster q R K (rectShift u k) ψ|<=cap (K+1)*M*ε:=by
 rw[rasterAvg]
 have hne:(range k).Nonempty:=⟨0,mem_range.mpr hk'⟩
 refine avgBd hne fun b hb=>avgBd hne fun a ha=>?_
 rw[absSubC]
 apply rasterClose hR hk _ hu hψ he hs
 rw[mem_range] at ha hb
 simp[memBox,Prod.fst_zero,Prod.snd_zero]
 omega
lemma rasterErr(q:Idx) (R K:ℕ) (u:Idx->ℝ) (c:ℝ)
  {ψ:Pt->ℝ} {B:ℝ} (h:∀x,|ψ x|<=B):
  |raster q R K u ψ-raster q R K (fun _=>c) ψ| <=
   B*amount q R K (fun p=>|u p-c|):=by
 unfold raster amount
 rw[←sub_div,abs_div,absOfNN (sqNN (R:ℝ)),←mul_div_assoc]
 apply divLeR _ (sqNN _)
 rw[←sum_sub_distrib,mul_sum]
 apply(abs_sum_le_sum_abs _ _).trans
 refine sumLe fun p _=>?_
 rw[←sub_mul,abs_mul,mul_comm]
 exact mulLeR (h _) (absNN _)
lemma rasterConst(q:Idx) (R K:ℕ) (c:ℝ) (ψ:Pt->ℝ):
  raster q R K (fun _=>c) ψ =
   c*((∑ p∈box 0 (K*R),ψ ((R:ℝ)⁻¹•idxReal p))/(R:ℝ)^2):=by
 unfold raster amount
 rw[←mul_sum,mul_div_assoc]
 have he:=shiftedSum q 0 (K*R) (fun p=>ψ (pixel q R p))
 rw[add_zero] at he
 rw[←he]
 simp[pixel,add_sub_cancel_left]
variable{ι:Type*}{F:Filter ι}{q:ι->Idx}{R:ι->ℕ}
lemma Scales.rasterLim(s:Scales F q R)
  {u:Idx->ℝ} {c M:ℝ} (hu:∀p,|u p| <= M) (hc:Homog u c)
  {K:ℕ} {ψ:Pt->ℝ} (hf:Cts ψ) (hs:Off ψ K):
  LimF (fun i => raster (q i) (R i) K u ψ) F (𝓝 (c*(∫ x,ψ x))):=by
 let⟨B,hB,hψ⟩:=hs.bd hf
 choose b hb d hd hmean using fun j => hc.2 _ (dyadPos j)
 let⟨ν,hν,hb',hsmall⟩:=s.thin (fun j p => |rectShift u (b j) p - c|) (⟨.of_forall fun _ _ => absNN _,.of_forall fun j=>⟨_,(hd j).le,hmean j⟩⟩) b
 let k:=fun i => b (ν (R i))
 have hc':LimF (fun i => raster (q i) (R i) K (fun _ => c) ψ)
   F (𝓝 (c*(∫ x,ψ x))):=by
  simp only[rasterConst]
  exact((sqLim K hf hs).comp s.large).const_mul c
 have hlim:LimF (fun i => raster (q i) (R i) K (rectShift u (k i)) ψ)
   F (𝓝 (c*(∫ x,ψ x))):=by
  refine closeLim hc' B fun ε he => ?_
  filter_upwards[(hsmall K).eventually (gt_mem_nhds he)] with i hi
  exact(rasterErr _ _ _ _ _ hψ).trans (mulLeL (le_of_lt hi) hB.le)
 refine closeLim hlim (cap (K+1) * M) fun ε he => ?_
 let⟨δ,hδ,hd'⟩:=Metric.uniformContinuous_iff.mp
  (hs.compact.uniformContinuous_of_continuous hf) ε he
 filter_upwards[(s.large.eventually (evGt 0)),(hb'.comp s.large).eventually (gt_mem_nhds (lt_min zero_lt_one hδ))] with i hr hi
 let⟨h₁,h₂⟩:=lt_min_iff.mp (show(k i:ℝ)/R i < min 1 δ from hi)
 apply rasterSmooth hr (by
  exact_mod_cast ((div_lt_one (by positivity:0<(R i:ℝ))).mp h₁).le) (hb _) hu hs he.le
 intro x y hxy
 rw[←Real.dist_eq]
 exact(hd' (hxy.trans_lt h₂)).le
end RC.FR.Sweep
end
section
open scoped Classical
namespace RC.FR.Sweep
open Arrays
section
section
abbrev Frm:=Pt ≃L[ℝ] Pt
def jac(A:Frm):ℝ:=|(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹|
lemma detNe(A:Frm):LinearMap.det A.toLinearEquiv.toLinearMap≠0:=by
 rw[←LinearEquiv.coe_det]
 exact Units.ne_zero _
lemma jacPos(A:Frm):0<jac A:=abs_pos.mpr (inv_ne_zero (detNe A))
lemma integralFrame(A:Frm) {φ:Pt->ℝ} (h:Cts φ):
  (∫ x,φ (A x))=jac A*∫ x,φ x:=by
 have he:=integral_map (μ:=volume) (φ:=A.toLinearEquiv.toLinearMap)
  A.continuous.aemeasurable (f:=φ) h.aestronglyMeasurable
 rw[Measure.map_linearMap_addHaar_eq_smul_addHaar _ (detNe A),integral_smul_measure,
  ENNReal.toReal_ofReal (absNN _),smEqMul] at he
 exact he.symm
def aperture(A:Frm)(M:ℝ):ℕ:=⌈‖A.symm.toContinuousLinearMap‖*M⌉₊+1
lemma apBd(A:Frm){M:ℝ}{x:Pt}(h:‖A x‖<=M):
  ‖x‖<(aperture A M:ℝ):=by
 let L:=A.symm.toContinuousLinearMap
 have hL:‖x‖<=‖L‖*‖A x‖:=by simpa[L] using L.le_opNorm (A x)
 apply(hL.trans (mulLeL h (norm_nonneg _))).trans_lt
 unfold aperture
 rw[Nat.cast_add,Nat.cast_one]
 exact lt_add_of_le_of_pos (Nat.le_ceil _) zero_lt_one
lemma Off.frame{φ:Pt->ℝ}{M:ℝ}(h:Off φ M)(A:Frm)
  {K:ℕ}(hK:aperture A M<=K):Off (φ∘A) K:=by
 intro x hx
 apply h
 by_contra! h'
 exact((apBd A h'.le).trans_le (Nat.cast_le.mpr hK)).not_ge hx
variable{ι:Type*}{F:Filter ι}{q:ι->Idx}{R:ι->ℕ}
  {L a δ:ℝ}{S:Pchs L a δ}{D:S.Data}{B:Rtd S}
lemma Scales.physLim(s:Scales F q R)
  (P:B.Phys D) {u:Idx->ℝ} {c M:ℝ} (hu:∀p,|u p|<=M)
  (hc:Homog u c) {r:ℝ} {φ:Pt->ℝ} (hf:Cts φ)
  (hs:Off φ r) {K:ℕ} (hK:aperture P.A r<=K):
  LimF (fun i=>amount (q i) (R i) K fun p =>
    u p*φ (P.sclRank (q i) (R i) p)) F (𝓝 ((jac P.A*c)*∫ x,φ x)):=by
 have hh:=s.rasterLim hu hc (hf.comp P.A.continuous) (hs.frame P.A hK)
 simp[raster,Function.comp_apply,pixel,map_smul] at hh
 rw[integralFrame _ hf,←mul_assoc,mul_comm c] at hh
 exact hh
lemma sclRankLe{P:B.Phys D} {p q:Idx} {R:ℕ} (hR:0<R)
  {M:ℝ} (h:‖P.sclRank q R p‖<=M):p∈box q (aperture P.A M*R):=by
 rw[←pixelLe hR]
 exact(apBd P.A (x:=pixel q R p) (by rwa[pixel,map_smul])).le
lemma rankBd{P:B.Phys D} {p q:Idx} {R K:ℕ} (hR:0<R)
  (h:p∈box q (K*R)):‖P.sclRank q R p‖<=‖P.A.toContinuousLinearMap‖*K:=by
 have he:P.sclRank q R p=P.A (pixel q R p):=by
  rw[pixel,map_smul];rfl
 rw[he]
 exact(P.A.toContinuousLinearMap.le_opNorm _).trans
  (mulLeL ((pixelLe hR).mpr h) (norm_nonneg _))
end
section
structure Vw where
 q:Idx
 R:ℕ
 j:ℕ
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
def Vw.nodes(w:Vw) (B:Rtd S) (K:ℕ):Fset B.Nd:=
 Finset.subtype (fun p=>S.active (S.atIdx B.root p)) (box w.q (K*w.R))
def Vw.pos(w:Vw)(P:B.Phys D)(p:B.Nd):Pt:=P.sclRank w.q w.R p.val
def Vw.site(w:Vw)(P:B.Phys D)(p:B.Nd):Pt:=P.sclSite w.q w.R p
def Vw.off(w:Vw)(P:B.Phys D)(l:B.Car):ℝ:=P.sclOff w.q w.R l
def Vw.active(w:Vw)(G:Sched D.tests)(B:Rtd S)(K:ℕ):Fset B.Car:=(((w.nodes B K).filter (fun p=>¬B.bad G w.j p.val)).biUnion fun p =>
  univ.image (B.rAt p)).filter (B.live D)
def Vw.thru(w:Vw){B:Rtd S}(J:ℕ)(l:B.Car):=(w.nodes B J).filter (B.inc l)
variable{w:Vw}{J K:ℕ}
lemma memNodes{p:B.Nd}:p∈w.nodes B J↔p.val∈box w.q (J*w.R):=mem_subtype
lemma nodesCardLe(w:Vw)(B:Rtd S)(J:ℕ)(hr:0<w.R):
  ((w.nodes B J).card:ℝ)<=cap J*(w.R:ℝ)^2:=by
 apply le_trans _ (boxCardLe J hr w.q)
 exact Nat.cast_le.mpr (card_le_card_of_injOn Subtype.val
  (fun _ hp=>memNodes.mp hp) Subtype.val_injective.injOn)
lemma nodesSum(w:Vw) (B:Rtd S) (K:ℕ) (f:B.Nd->ℝ):
  ∑ p∈w.nodes B K,f p=∑ p∈box w.q (K*w.R),B.cls f p:=by
 rw[←sumExt (s₁:=w.nodes B K) (s₂:=w.nodes B K) (f:=fun p=>B.cls f p.val)
  (g:=f) rfl (fun p _=>B.clsNode _ _)]
 rw[Vw.nodes,sum_subtype_eq_sum_filter]
 exact sum_subset (filter_subset _ _) fun p hp hn =>
  dif_neg (fun h=>hn (memFilt.mpr ⟨hp,h⟩))
lemma memAct{l:B.Car}:
  l∈w.active G B K↔B.live D l ∧
   ∃i:B.Inc,B.carrier i=l∧i.1∈w.nodes B K∧¬B.bad G w.j i.1.val:=by
 unfold Vw.active
 simp only[memFilt,mem_biUnion,inImg,mem_univ,true_and]
 constructor
 ·rintro⟨⟨p,⟨hp,hb⟩,r,hr⟩,hl⟩
  exact⟨hl,(p,r),hr,hp,hb⟩
 rintro⟨hl,⟨p,r⟩,hr,hp,hb⟩
 exact⟨⟨p,⟨hp,hb⟩,r,hr⟩,hl⟩
lemma memThru{l:B.Car}{p:B.Nd}:p∈w.thru J l↔p∈w.nodes B J∧B.inc l p:=memFilt
lemma Vw.siteInc(w:Vw)(P:B.Phys D){l:B.Car}{p:B.Nd}
  (h:B.inc l p):(w.site P p).2=B.slp l*(w.site P p).1+w.off P l:=by
 obtain⟨r,rfl⟩:=h
 simp only[Vw.site,Vw.off,Phys.sclSite,Phys.sclOff,
  Prod.smul_snd,Prod.smul_fst,smEqMul,Prod.snd_sub,Prod.fst_sub,P.inc p r]
 ring
structure Surv(P:B.Phys D) (G:Sched D.tests) (F:Filter ι) (Y:ι->Vw):Prop where
 geo:P.Geom
 scales:Scales F (fun i=>(Y i).q) (fun i=>(Y i).R)
 late:LimF (fun i=>(Y i).j) F atTop
 early:LimF (fun i=>(G.start (Y i).j:ℝ)/(Y i).R) F (𝓝 0)
 small:∀K,LimF (fun i=>amount (Y i).q (Y i).R K fun p =>
  gate (B.bad G (Y i).j p)) F (𝓝 0)
 accurate:∀K:ℕ,∀ε:ℝ,0<ε->∀ᶠ i in F,P.Accurate (Y i).q (Y i).R K ε
def LocAccuracy(P:B.Phys D):Prop:=∀K J:ℕ,∀ε:ℝ,0<ε->∀ᶠ x in typ J,P.Accurate x.2.2 x.1 K ε
section
variable(h:B.Rich G)(hg:P.Geom)
include h hg
lemma selViews {q:ι->Idx} {R:ι->ℕ}
  (hs:Scales F q R)
  (ha:∀K:ℕ,∀ε:ℝ,0<ε->∀ᶠ i in F,P.Accurate (q i) (R i) K ε):
  ∃ν:ℕ->ℕ,Surv P G F (fun i=>⟨q i,R i,ν (R i)⟩):=by
 let⟨ν,hν,hb,hm⟩:=hs.thin _ (⟨.of_forall fun _ _=>gateNn _,h.sparse.mono fun _ ⟨c,hc,hc'⟩=>⟨c,hc,hc'.1⟩⟩) G.start
 exact⟨ν,hg,hs,hν.comp hs.large,hb.comp hs.large,hm,ha⟩
lemma globalViews:∃ν:ℕ->ℕ,Surv P G atTop (fun i=>⟨(0,0),i,ν i⟩):=selViews h hg global hg.accurate
lemma movingViews (ha:LocAccuracy P) (J:ℕ):
  ∃ν:ℕ->ℕ,Surv P G (typ J) (fun x=>⟨x.2.2,x.1,ν x.1⟩):=
 selViews h hg ((by
  refine⟨typLoc _,?_⟩
  intro g h b
  obtain⟨ν,hν,hb⟩:=later (.of_forall (fixParam b))
  refine⟨ν,hν,slowParam b ν hν hb,fun K=>?_⟩
  apply(localizeSmall (K:=K) (locFld (J+1) h ν hν)).tendsto.congr'
  filter_upwards[(typLoc J).eventually (hν.eventually h.1)] with x hx
  simp only[amount,absOfNN (hx _)])) (fun K=>ha K J)
end
lemma Surv.mono{F':Filter ι}(h:Surv P G F Y)(h':F'<=F):Surv P G F' Y:=⟨h.geo,h.scales.mono h',h.late.mono_left h',h.early.mono_left h',
  fun K=>(h.small K).mono_left h',fun K ε hε=>(h.accurate K ε hε).filter_mono h'⟩
lemma Surv.large(h:Surv P G F Y):LimF (fun i=>(Y i).R) F atTop:=h.scales.large
end
end
section
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
section
lemma ins{n:ℕ}{k:ℤ}:k∈segment n↔|(k:ℝ)|<=n:=by
 rw[segment,mem_Icc,abs_le]
 exact_mod_cast Iff.rfl
lemma travelIdx(Z:B.Rte) (i:B.Inc) (k:ℤ):
  |(k:ℝ)|<=L*(‖idxReal ((Z.pt i k).val-i.1.val)‖+2):=by
 let p:=Z.pt i k
 have hm:=meshPos S
 have h:=Z.travel i 0 k
 rw[sub_zero,zpow_zero,Equiv.Perm.one_apply] at h
 change _<=L*l1 (B.u p-B.u i.1) at h
 have hb:l1 (B.cellPt p-B.cellPt i.1) <=
   2*‖idxReal (p.val-i.1.val)‖+4:=by
  have ht:=l1Triangle (idxReal p) (idxReal i.1) (B.cellPt i.1)
  rw[←idxRealSub,←neg_sub (B.cellPt i.1) (idxReal i.1),l1Neg] at ht
  linarith only[ht,(l1Triangle (B.cellPt p) (idxReal p) (B.cellPt i.1)),B.cellErr p,B.cellErr i.1,l1LeNorm (idxReal (p.val-i.1.val))]
 have he:l1 (B.u p-B.u i.1)=mesh L a*l1 (B.cellPt p-B.cellPt i.1):=by
  rw[cellPt,cellPt,←smul_sub,l1Scl,absOfPos (inv_pos.mpr hm),
   mul_inv_cancel_left₀ hm.ne']
 rw[he] at h
 apply le_of_mul_le_mul_right _ (S.patch 0).sepPos
 exact h.trans ((mulLeL (mulLeL hb hm.le)
  ((S.patch 0).LPos).le).trans_eq (by unfold mesh p;ring))
def stepBound(L:ℝ)(K J:ℕ):=⌈L*(K+(J:ℝ)+2)⌉₊
lemma thruOrbit(Z:B.Rte) {i:B.Inc} {p:B.Nd}
  (h:B.inc (B.carrier i) p):∃k,Z.pt i k=p:=by
 let⟨r,hr⟩:=h
 let⟨k,hk⟩:=Z.sameOrbit (j:=(p,r)) (i:=i) hr.symm
 exact⟨k,congrArg Prod.fst hk⟩
lemma thruSub(Z:B.Rte){i:B.Inc}
  (hR:0<w.R)(hi:i.1∈w.nodes B K)(J:ℕ):
  w.thru J (B.carrier i)⊆(segment (stepBound L K J*w.R)).image (Z.pt i):=by
 intro p hp
 obtain⟨hp',h⟩:=memThru.mp hp
 obtain⟨k,rfl⟩:=thruOrbit Z h
 exact inImg.mpr ⟨k,(by
  have h:=travelIdx Z i k
  have hh:=memBoxAdd (memNodes.mp hp') (memBoxComm.mp (memNodes.mp hi))
  have hl:=idxLe.mpr hh
  rw[ins,Nat.cast_mul]
  apply h.trans
  apply le_trans _ (mulLeR (Nat.le_ceil _) (Nat.cast_nonneg w.R))
  have ht:(1:ℝ)<=w.R:=by exact_mod_cast hR
  rw[mul_assoc]
  apply mulLeL _ (S.patch 0).LPos.le
  push_cast at hl
  linarith only[hl,ht]),rfl⟩
lemma orbitSum(Z:B.Rte){i:B.Inc}{N:ℕ}
  (hR:0<w.R)(hi:i.1∈w.nodes B K)
  (hn:stepBound L K J<=N)(f:B.Nd->ℝ)
  (hs:∀p,p∉w.nodes B J->f p=0):
  ∑ p∈w.thru J (B.carrier i),f p=∑ k∈segment (N*w.R),f (Z.pt i k):=by
 have hi':Inj (Z.pt i):=Z.siteInj i
 rw[←sum_image hi'.injOn]
 apply sum_subset
 ·apply(thruSub Z hR hi J).trans
  apply image_mono
  intro k hk
  exact ins.mpr ((ins.mp hk).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hn)))
 intro p hp hn
 obtain⟨k,_,rfl⟩:=inImg.mp hp
 exact hs _ (fun h=>hn (memThru.mpr ⟨h,i.2,Z.ptLab i k⟩))
end
section
section
variable(h:B.Good D)(Z:B.Rte){i:B.Inc}{k:ℤ}{j:ℕ}(hb:¬B.bad G j i.1.val)
include h Z i k j hb
lemma motionErr (hk:G.start j <= k.natAbs):
  ‖B.u (Z.pt i k) - B.u i.1-(k:ℝ) • B.vel D (B.carrier i)‖ <=
   |(k:ℝ)| * dyad j:=by
 by_cases hn:k=0
 ·simp[hn,Z.ptZero]
 have he:(k:ℝ) • Z.slAt i k = B.u (Z.pt i k) - B.u i.1:=by
  ext <;> simp only[Rte.slAt,Rte.atStep,Prod.smul_fst,Prod.smul_snd,
   Prod.fst_sub,Prod.snd_sub,smEqMul] <;> field_simp
 rw[←he,←smul_sub,norm_smul,Real.norm_eq_abs]
 exact mulLeL ((by
  have ha:=B.accurate G h Z (i:=i) hb hk
  rw[Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  by_cases hn:0<=k
  ·have he:(k.natAbs:ℤ)=k:=by omega
   simpa only[he,Prod.fst_sub,Prod.snd_sub,vel] using max_le ha.xp ha.yp
  have he:-(k.natAbs:ℤ)=k:=by omega
  simpa only[he,Prod.fst_sub,Prod.snd_sub,vel] using max_le ha.xm ha.ym)) (absNN _)
lemma idxErr (hk:G.start j <= k.natAbs):
  ‖idxReal ((Z.pt i k).val - i.1.val) -
    (k:ℝ)•((mesh L a)⁻¹ • B.vel D (B.carrier i))‖ <=
   4+(mesh L a)⁻¹*(|(k:ℝ)| * dyad j):=by
 let p:=Z.pt i k
 have hh (q:B.Nd):‖B.cellPt q - idxReal q‖<=2:=
  (normLeL1 _).trans (B.cellErr q)
 let c:=(k:ℝ)•((mesh L a)⁻¹ • B.vel D (B.carrier i))
 have hd:‖B.cellPt p - B.cellPt i.1 - c‖ <=
   (mesh L a)⁻¹*(|(k:ℝ)| * dyad j):=by
  unfold c cellPt
  rw[smul_comm (k:ℝ),←smul_sub,←smul_sub,norm_smul,Real.norm_eq_abs,
   absOfPos (inv_pos.mpr (meshPos S))]
  exact mulLeL (motionErr h Z hb hk) (inv_nonneg.mpr (meshPos S).le)
 rw[idxRealSub]
 have hs:idxReal p - idxReal i.1 - c =
   ((B.cellPt i.1 - idxReal i.1)-(B.cellPt p - idxReal p)) +
   (B.cellPt p - B.cellPt i.1 - c):=by abel
 change ‖idxReal p-idxReal i.1-c‖ <= _
 rw[hs]
 exact(norm_add_le _ _).trans (add_le_add
  ((norm_sub_le _ _).trans ((add_le_add (hh _) (hh _)).trans_eq (by norm_num))) hd)
end
def ray(w:Vw)(P:B.Phys D)(i:B.Inc)(t:ℝ):=w.site P i.1+t•P.tan (B.carrier i)
lemma progressErr(P:B.Phys D) (Z:B.Rte)
  {i:B.Inc} {k:ℤ} {N:ℕ} (hb:¬B.bad G w.j i.1.val)
  (hk:G.start w.j<=k.natAbs) (hn:k∈segment (N*w.R)) (hR:0<w.R):
  ‖w.pos P (Z.pt i k)-w.pos P i.1-((k:ℝ)/w.R)•P.tan (B.carrier i)‖ <=
   ‖P.A.toContinuousLinearMap‖*(4/(w.R:ℝ)+(mesh L a)⁻¹*(N*dyad w.j)):=by
 have hr:0<(w.R:ℝ):=by exact_mod_cast hR
 let c:=(mesh L a)⁻¹•B.vel D (B.carrier i)
 let z:=idxReal ((Z.pt i k).val-i.1.val)-(k:ℝ)•c
 have he:w.pos P (Z.pt i k)-w.pos P i.1-((k:ℝ)/w.R)•P.tan (B.carrier i)
   = P.A ((w.R:ℝ)⁻¹•z):=by
  unfold z Vw.pos Phys.sclRank Phys.tan c
  rw[←smul_sub,←map_sub,←idxRealSub,subSubR,
   map_smul P.A (w.R:ℝ)⁻¹,map_sub,map_smul P.A (k:ℝ),smul_sub,smul_smul,div_eq_inv_mul]
 rw[he]
 apply(P.A.toContinuousLinearMap.le_opNorm _).trans
 apply mulLeL _ (norm_nonneg _)
 rw[norm_smul,Real.norm_eq_abs,absOfPos (inv_pos.mpr hr),←div_eq_inv_mul,div_le_iff₀ hr]
 apply(idxErr P.good Z hb hk).trans
 have hb':=ins.mp hn
 rw[Nat.cast_mul] at hb'
 rw[add_mul,div_mul_cancel₀ _ hr.ne',mul_assoc,mul_right_comm (N:ℝ)]
 exact add_le_add le_rfl (mulLeL
  (mulLeR hb' (dyadPos _).le) (inv_nonneg.mpr (meshPos S).le))
end
section
def Anchor(w:Vw)(G:Sched D.tests)(K:ℕ){B:Rtd S}(b:B.Inc):Prop:=B.live D (B.carrier b)∧b.1∈w.nodes B K∧¬B.bad G w.j b.1.val
lemma ancIff{l:B.Car}:
  l∈w.active G B K↔∃b:B.Inc,B.carrier b=l∧Anchor w G K b:=by
 rw[memAct]
 constructor
 ·rintro⟨hl,b,rfl,hb,hb'⟩
  exact⟨b,rfl,hl,hb,hb'⟩
 rintro⟨b,rfl,hl,hb,hb'⟩
 exact⟨hl,b,rfl,hb,hb'⟩
lemma rayCoord(hg:P.Geom)(w:Vw)(b:B.Inc)(t:ℝ):
  ray w P b t =
  ((w.site P b.1).1+t*P.spd (B.carrier b),
  B.slp (B.carrier b)*((w.site P b.1).1+t*P.spd (B.carrier b)) +
  w.off P (B.carrier b)):=by
 have he:=w.siteInc P (B.incAt b.1 b.2)
 change(w.site P b.1).2=B.slp (B.carrier b)*(w.site P b.1).1+w.off P (B.carrier b) at he
 rw[ray,hg.motion]
 ext <;> simp only[Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smEqMul,he]
 ring
def reach(A:Frm)(K:ℕ):ℝ:=‖A.toContinuousLinearMap‖*K+1
lemma reachPos(A:Frm)(K:ℕ):0<reach A K:=by unfold reach;positivity
lemma fst_le(p:Pt):|p.1|<=‖p‖:=by simp[Prod.norm_def,Real.norm_eq_abs]
lemma snd_le(p:Pt):|p.2|<=‖p‖:=by simp[Prod.norm_def,Real.norm_eq_abs]
namespace Surv
variable(s:Surv P G F Y)
include s
lemma pos:∀ᶠ i in F,0<(Y i).R:=s.large.eventually (evGt 0)
lemma inv:LimF (fun i=>((Y i).R:ℝ)⁻¹) F (𝓝 0):=invNat.comp s.large
lemma scale:∀ᶠ i in F,0<P.scale (Y i).q (Y i).R:=(s.accurate 1 1 zero_lt_one).mono fun _ h=>h.positive
lemma close(K:ℕ) {ε:ℝ} (he:0<ε):
  ∀ᶠ i in F,∀p∈(Y i).nodes B K,dist ((Y i).site P p) ((Y i).pos P p)<=ε:=by
 filter_upwards[s.accurate K ε he] with i hi
 intro p hp
 rw[dist_eq_norm]
 exact(normLeL1 _).trans (hi.site p (.inl (memNodes.mp hp)))
lemma bdd(K:ℕ):
  ∀ᶠ i in F,∀p∈(Y i).nodes B K,‖(Y i).site P p‖<=reach P.A K:=by
 filter_upwards[s.close K zero_lt_one,s.pos] with i hi hr
 intro p hp
 have ht:=norm_sub_norm_le ((Y i).site P p) ((Y i).pos P p)
 rw[←dist_eq_norm] at ht
 have hu:‖(Y i).pos P p‖<=‖P.A.toContinuousLinearMap‖*K:=rankBd hr (memNodes.mp hp)
 unfold reach
 linarith[ht,hi p hp,hu]
lemma offBd(K:ℕ):
  ∀ᶠ i in F,∀l∈(Y i).active G B K,
    |(Y i).off P l|<=(1+L)*reach P.A K:=by
 filter_upwards[s.bdd K] with i hi
 intro l hl
 obtain⟨b,rfl,hb⟩:=ancIff.mp hl
 have hk:=hi _ hb.2.1
 have he:=(Y i).siteInc P (B.incAt b.1 b.2)
 change _=B.slp (B.carrier b)*_+(Y i).off P (B.carrier b) at he
 rw[←sub_eq_iff_eq_add'.mpr he,add_mul,one_mul]
 apply(abs_sub _ _).trans
 rw[abs_mul]
 exact add_le_add ((snd_le _).trans hk)
  (mul_le_mul (B.slBd _) ((fst_le _).trans hk) (absNN _) (S.patch 0).LPos.le)
lemma progress(Z:B.Rte) (K N:ℕ) {ε:ℝ} (he:0<ε):
  ∀ᶠ i in F,∀b:B.Inc,Anchor (Y i) G K b ->
   ∀k∈segment (N*(Y i).R),G.start (Y i).j<=Int.natAbs k ->
   dist ((Y i).pos P (Z.pt b k)) (ray (Y i) P b (k/(Y i).R))<=ε:=by
 have hh:=((s.inv.const_mul 4).add (((dyadZero.comp s.late).const_mul (N:ℝ)).const_mul
  (mesh L a)⁻¹)).const_mul ‖P.A.toContinuousLinearMap‖
 simp at hh
 filter_upwards[s.pos,s.close K (half_pos he),hh.eventually (gt_mem_nhds (half_pos he))]
  with i hr hc h
 intro b hb k hk hk'
 have hu:=progressErr P Z hb.2.2 hk' hk hr
 have hv:=hc _ hb.2.1
 rw[dist_comm,dist_eq_norm] at hv
 rw[dist_eq_norm,ray,←sub_sub]
 rw[div_eq_mul_inv (4:ℝ)] at hu
 have hu':=hu.trans (le_of_lt h)
 let a:=(Y i).pos P (Z.pt b k)
 let b₁:=(Y i).pos P b.1
 let b₂:=(Y i).site P b.1
 let z:=((k:ℝ)/(Y i).R)•P.tan (B.carrier b)
 change ‖a-b₂-z‖<=ε
 rw[show a-b₂-z=a-b₁-z+(b₁-b₂) by abel]
 exact(norm_add_le _ _).trans ((add_le_add hu' hv).trans_eq (add_halves ε))
end Surv
end
section
def along(f:Pt->ℝ)(m h:ℝ):ℝ:=∫ x:ℝ,f (x,m*x+h)
lemma rayIntegral(hg:P.Geom) (f:Pt->ℝ) (w:Vw) (b:B.Inc):
  P.spd (B.carrier b)*(∫ t,f (ray w P b t)) =
   along f (B.slp (B.carrier b)) (w.off P (B.carrier b)):=by
 let l:=B.carrier b
 let g:=fun x=>f (x,B.slp l*x+w.off P l)
 have he t:f (ray w P b t)=g ((w.site P b.1).1+t*P.spd l):=by
  rw[rayCoord hg]
 simp[he]
 have hi:=Measure.integral_comp_mul_right (fun x=>g ((w.site P b.1).1+x)) (P.spd l)
 rw[integral_add_left_eq_self,smEqMul,absOfPos (inv_pos.mpr (hg.spdPos l))] at hi
 rw[hi]
 exact mul_inv_cancel_left₀ (hg.spdPos l).ne' _
lemma raySupport(s:Surv P G F Y)(K J:ℕ){M:ℝ}{f:Pt->ℝ}(hf:Off f M):
  ∃N:ℕ,stepBound L K J<=N ∧
   ∀ᶠ i in F,∀b:B.Inc,Anchor (Y i) G K b->Off (f∘ray (Y i) P b) N:=by
 let⟨c,hc,hl⟩:=s.geo.lo
 let⟨N,hN⟩:=exists_nat_gt ((M+reach P.A K)/c)
 refine⟨max N (stepBound L K J),leMaxR _ _,?_⟩
 filter_upwards[s.bdd K] with i hi
 intro b hb t ht
 apply hf
 have ha:=(fst_le _).trans (hi _ hb.2.1)
 have hu:M+reach P.A K<=|t*P.spd (B.carrier b)|:=by
  rw[abs_mul,absOfPos (s.geo.spdPos _)]
  exact((div_lt_iff₀ hc).mp hN).le.trans
   (mul_le_mul ((Nat.cast_le.mpr (leMaxL _ _)).trans ht) (hl _) hc.le (absNN _))
 apply le_trans _ (fst_le _)
 rw[rayCoord s.geo]
 simp only
 have he:=abs_sub (((Y i).site P b.1).1+t*P.spd (B.carrier b))
  ((Y i).site P b.1).1
 rw[add_sub_cancel_left] at he
 linarith
lemma tanBd(h:P.Geom):
  ∃C:ℝ,0<C∧∀l,B.live D l->P.spd l<=C∧‖P.tan l‖<=C:=by
 let⟨C,hC,hc⟩:=h.upper
 refine⟨L*C,mul_pos (S.patch 0).LPos hC,fun l hl=>?_⟩
 have hh:=(hc l hl).trans (le_mul_of_one_le_left hC.le ((S.patch 0).one_le))
 refine⟨hh,?_⟩
 rw[h.motion,Prod.norm_def]
 simp only[Real.norm_eq_abs,abs_mul,absOfPos (h.spdPos l)]
 exact max_le hh (mul_le_mul (B.slBd _) (hc l hl)
  (h.spdPos _).le (S.patch 0).LPos.le)
lemma rayQuadrature(s:Surv P G F Y) (K N:ℕ) {M:ℝ} {f:Pt->ℝ}
  (hc:Cts f) (hf:Off f M) {ε:ℝ} (he:0<ε):
  ∀ᶠ i in F,∀b:B.Inc,Anchor (Y i) G K b ->
   Off (f∘ray (Y i) P b) N ->
   |(∑ k∈segment (N*(Y i).R),f (ray (Y i) P b (k/(Y i).R)))/(Y i).R -
    (∫ t,f (ray (Y i) P b t))|<=(2*N+1:ℝ)*ε:=by
 let⟨C,_,hC⟩:=tanBd s.geo
 let⟨η,hη,hh⟩:=Metric.uniformContinuous_iff.mp
  (hf.compact.uniformContinuous_of_continuous hc) ε he
 have h:=s.inv.mul_const C
 rw[zero_mul] at h
 filter_upwards[s.pos,h.eventually (gt_mem_nhds hη)] with i hi hr
 intro b hb hs
 have hcont:Cts (f∘ray (Y i) P b):=hc.comp (by unfold ray;fun_prop)
 refine quadrature N _ hi _ hcont (fun t ht=>hs t ht) he.le ?_
 intro x y hxy
 rw[←Real.dist_eq]
 apply le_of_lt
 apply hh
 rw[ray,ray,dist_add_left,dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs]
 exact(mul_le_mul hxy (hC _ hb.1).2 (norm_nonneg _) (by positivity)).trans_lt hr
end
end
section
lemma exceptionalSum{N R t:ℕ}(hR:0<R){ε C:ℝ}(he:0<=ε)(hC:0<=C)
  (f g:ℤ->ℝ)(hf:∀k,|f k|<=C)(hg:∀k,|g k|<=C)
  (h:∀k∈segment (N*R),t<=Int.natAbs k->|f k-g k|<=ε):
  |(∑ k∈segment (N*R),f k)/R-(∑ k∈segment (N*R),g k)/R| <=
   (2*N+1:ℝ)*ε+((2*t+1:ℝ)/R)*(2*C):=by
 let S:=segment (N*R)
 let T:=S.filter fun k=>k.natAbs<t
 have ht:T⊆segment t:=by
  intro k hk
  have hh:=(memFilt.mp hk).2
  rw[segment,mem_Icc]
  omega
 have hu:(T.card:ℝ)<=2*t+1:=by exact_mod_cast (cardLe ht).trans_eq (segmentCard _)
 have hs:(S.card:ℝ)<=(2*N+1:ℝ)*R:=by
  rw[show S=_ from rfl,segmentCard]
  push_cast
  linarith[show(1:ℝ)<=R by exact_mod_cast hR]
 rw[←sub_div,abs_div,absOfPos (by positivity:0<(R:ℝ)),←sum_sub_distrib,
  div_le_iff₀ (by positivity:0<(R:ℝ))]
 apply(abs_sum_le_sum_abs _ _).trans
 refine le_trans (b:=∑ k∈S,(ε+if k.natAbs<t then 2*C else 0)) ?_ ?_
 ·apply sumLe
  intro k hk
  split_ifs with hkt
  ·exact(abs_sub _ _).trans (by linarith[hf k,hg k])
  ·rw[add_zero]
   exact h k hk (le_of_not_gt hkt)
 rw[sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
 exact(add_le_add (mulLeR hs he)
  (mulLeR hu (by positivity:0<=2*C))).trans_eq (by field_simp)
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
def ViewSmp(w:Vw)(P:B.Phys D)(J:ℕ)(f:Pt->ℝ)
  (l:B.Car):ℝ:=P.spd l*((∑ p∈w.thru J l,f (w.pos P p))/w.R)
lemma posOff{M:ℝ} {f:Pt->ℝ} (hf:Off f M)
  (hj:aperture P.A M<=J) (hR:0<w.R) (p:B.Nd) (hp:p ∉ w.nodes B J):
  f (w.pos P p)=0:=by
 apply hf
 by_contra! h
 exact hp (memNodes.mpr (boxMono (Nat.mul_le_mul_right _ hj) (sclRankLe hR h.le)))
lemma Surv.earlyErr(s:Surv P G F Y):
  LimF (fun i=>(2*(G.start (Y i).j:ℝ)+1)/(Y i).R) F (𝓝 0):=by
 have h:=(s.early.const_mul 2).add s.inv
 simp at h
 exact h.congr fun i=>by rw[add_div,one_div,mul_div_assoc]
lemma Surv.integrate(s:Surv P G F Y) (Z:B.Rte) (K:ℕ)
  {M:ℝ} {f:Pt->ℝ} (hc:Cts f) (hf:Off f M)
  (hj:aperture P.A M<=J) {ε:ℝ} (hε:0<ε):
  ∀ᶠ i in F,∀l∈(Y i).active G B K,
    |ViewSmp (Y i) P J f l-along f (B.slp l) ((Y i).off P l)|<=ε:=by
 obtain⟨C,hC,hc'⟩:=s.geo.upper
 obtain⟨N,hN,hs⟩:=raySupport s K J hf
 obtain⟨B₀,hB,hf'⟩:=hf.bd hc
 let W:=(2*N+1:ℝ)
 have hw:0<W:=by unfold W;positivity
 obtain⟨e,he,hsmall⟩:=small_mul hε (C*(W+2*B₀+W))
 obtain⟨η,hη,hd⟩:=Metric.uniformContinuous_iff.mp
  (hf.compact.uniformContinuous_of_continuous hc) e he
 filter_upwards[s.pos,s.earlyErr.eventually (gt_mem_nhds he),hs,
  s.progress Z K N (half_pos hη),rayQuadrature s K N hc hf he] with i hr ht hs' hp hu
 intro l hl
 obtain⟨b,rfl,hb⟩:=ancIff.mp hl
 let z (k:ℤ):=(Y i).pos P (Z.pt b k)
 let a (k:ℤ):=ray (Y i) P b (k/(Y i).R)
 have hh:∀k∈segment (N*(Y i).R),G.start (Y i).j<=Int.natAbs k ->
   |f (z k)-f (a k)|<=e:=by
  intro k hk hk'
  rw[←Real.dist_eq]
  exact(hd ((hp b hb k hk hk').trans_lt (half_lt_self hη))).le
 rw[ViewSmp,←rayIntegral s.geo f (Y i) b,←mul_sub,abs_mul,absOfPos (s.geo.spdPos _),
  orbitSum Z hr hb.2.1 hN _ (posOff hf hj hr)]
 refine le_trans (mul_le_mul (hc' _ hb.1) ((abs_sub_le _ _ _).trans (add_le_add ((exceptionalSum hr he.le hB.le (fun k=>f (z k)) (fun k=>f (a k))
  (fun _=>hf' _) (fun _=>hf' _) hh).trans (add_le_add le_rfl
  (mulLeR (le_of_lt ht) (by positivity:0<=2*B₀)))) (hu b hb (hs' b hb))))
  (absNN _) hC.le) ?_
 exact le_trans (le_of_eq (by unfold W at *;ring)) hsmall.le
end
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
section
def roleSet(B:Rtd S)(I:Fset B.Car)(r:F3):Fset B.Car:=I.filter fun l=>B.role l=r
lemma memRoleSet{I:Fset B.Car}{l:B.Car}{r:F3}:l∈roleSet B I r↔l∈I∧B.role l=r:=memFilt
lemma roleSum(I:Fset B.Car)(f:B.Car->ℝ):
  (∑ l∈I,f l)=∑ r:F3,∑ l∈roleSet B I r,f l:=by
 simp[roleSet,sum_filter]
 rw[sum_comm (s:=univ)]
 simp
lemma sumThru(w:Vw)(J:ℕ)(I:Fset B.Car)(r:F3)
  (f:B.Car->B.Nd->ℝ):
  ∑ l∈roleSet B I r,∑ p∈w.thru J l,f l p =
  ∑ p∈w.nodes B J,if B.rAt p r∈I then f (B.rAt p r) p else 0:=by
 simp[Vw.thru,sum_filter]
 rw[sum_comm]
 apply sumExt rfl
 intro p _
 have he (l)(hl:l∈roleSet B I r):B.inc l p↔B.rAt p r=l:=by
  obtain⟨_,rfl⟩:=memRoleSet.mp hl
  exact⟨B.incRole,fun h=>⟨_,h⟩⟩
 refine Eq.trans (sumExt rfl (fun l hl=>if_congr (he _ hl) rfl rfl)) ?_
 simp[sum_ite_eq,memRoleSet,B.roleAt,and_true]
lemma totalThru(w:Vw) (J:ℕ) (I:Fset B.Car):
  ∑ l∈I,((w.thru J l).card:ℝ)<=3*((w.nodes B J).card:ℝ):=by
 rw[roleSum]
 have hh (r:F3):
   ∑ l∈roleSet B I r,((w.thru J l).card:ℝ)<=(w.nodes B J).card:=by
  simpa using
   (show(∑ l∈roleSet B I r,∑ _p∈w.thru J l,(1:ℝ)) <=
    ∑ _p∈w.nodes B J,(1:ℝ) by
     rw[sumThru w J I r (fun _ _=>(1:ℝ))]
     exact sumLe fun p _=>by split <;> norm_num)
 simpa using sumLe (s:=univ) (fun r _=>hh r)
lemma Surv.many(s:Surv P G F Y) (Z:B.Rte) (K:ℕ):
  ∃J:ℕ,∀ᶠ i in F,∀l∈(Y i).active G B K,
    (Y i).R<=((Y i).thru J l).card:=by
 obtain⟨C,hC,hc⟩:=tanBd s.geo
 refine⟨aperture P.A (1+(reach P.A K+2*C)),?_⟩
 filter_upwards[s.pos,s.bdd K,s.progress Z K 2 zero_lt_one,
  s.early.eventually (gt_mem_nhds zero_lt_one)] with i hi hb hp ht
 intro l hl
 obtain⟨b,rfl,hb'⟩:=ancIff.mp hl
 let R:=(Y i).R
 have hr:0<(R:ℝ):=by exact_mod_cast hi
 have hstart:G.start (Y i).j<R:=by
  exact_mod_cast (div_lt_one hr).mp ht
 rw[←card_range (Y i).R]
 apply card_le_card_of_injOn (fun k:ℕ=>Z.pt b ((R+k:ℕ):ℤ))
 ·intro k hk
  have hk':k<R:=mem_range.mp hk
  have hn:((R+k:ℕ):ℤ)∈segment (2*R):=by rw[segment,mem_Icc];omega
  have he:=hp b hb' _ hn (by omega)
  rw[Int.cast_natCast,dist_eq_norm] at he
  refine memThru.mpr ⟨memNodes.mpr (sclRankLe hi ?_),b.2,Z.ptLab _ _⟩
  exact(sub_le_iff_le_add.mp (norm_sub_norm_le ((Y i).pos P (Z.pt b ((R+k:ℕ):ℤ))) (ray (Y i) P b ((R+k:ℕ)/(R:ℝ))))).trans (add_le_add he (by
   refine(norm_add_le _ _).trans (add_le_add (hb _ hb'.2.1) ?_)
   rw[norm_smul,Real.norm_eq_abs,absOfNN (by positivity:0<=((R+k:ℕ):ℝ)/R)]
   exact mul_le_mul ((div_le_iff₀ hr).mpr (by exact_mod_cast (by omega:R+k<=2*R))) (hc _ hb'.1).2 (norm_nonneg _) (by norm_num)))
 ·intro a _ c _ he
  have hz:((R+a:ℕ):ℤ)=((R+c:ℕ):ℤ):=Z.siteInj b he
  omega
lemma Surv.count(s:Surv P G F Y) (Z:B.Rte) (K:ℕ):
  ∃C:ℝ,0<C∧∀ᶠ i in F,
    (((Y i).active G B K).card:ℝ)<=C*(Y i).R:=by
 obtain⟨J,hj⟩:=s.many Z K
 refine⟨3*cap J,mul_pos (by norm_num) (capPos J),?_⟩
 filter_upwards[hj,s.pos] with i hi hr
 apply le_of_mul_le_mul_right _ (by positivity:0<((Y i).R:ℝ))
 rw[←nsmul_eq_mul,←sum_const]
 refine(sumLe (fun l hl=>Nat.cast_le.mpr (hi l hl))).trans ?_
 apply(totalThru (Y i) J _).trans
 exact(mulLeL (nodesCardLe _ B J hr) (by norm_num:(0:ℝ)<=3)).trans_eq (by ring)
end
section
def spatialMean(u:Idx->ℝ):=limUnder atTop fun n:ℕ=>rectangle u true true n n
lemma meanVal{u:Idx->ℝ}{c:ℝ}(h:RectMean u c):
  spatialMean u=c:=by
 apply Tendsto.limUnder_eq
 apply Metric.tendsto_nhds.mpr
 intro ε hε
 obtain⟨m,hm⟩:=h true true ε hε
 filter_upwards[evGe m] with n hn
 rw[Real.dist_eq]
 exact hm _ hn _ hn
def sclFt(f:Ft d->ℝ)(t:Ft d):ℝ:=max 0 t.2.2*f t
lemma contSclFt{f:Ft d->ℝ}(hf:Cts f):Cts (sclFt f):=by unfold sclFt;fun_prop
lemma scale_feature(hg:P.Geom)(v:B.Decor d)(f:Ft d->ℝ)
  (l:B.Car):
  sclFt f (P.feature v l)=P.spd l*f (P.feature v l):=by
 unfold sclFt Phys.feature
 rw[max_eq_right (hg.spdPos l).le]
def intensity(P:B.Phys D)(v:B.Decor d)(r:F3)
  (f:Ft d->ℝ):ℝ:=jac P.A*spatialMean (P.liveFld v r (sclFt f))
section
variable(hg:P.Geom)(hv:P.Gen v)
include hg hv
lemma intensityPos
  {r:F3} {f:Ft d->ℝ} (hf:Cts f) (hn:∀t,0 <= f t)
  {l:B.Car} (hr:B.role l = r) (hl:B.live D l) (hp:0 < f (P.feature v l)):
  0 < intensity P v r f:=by
 obtain⟨c,hc,h⟩:=hv.flags r _ (contSclFt hf)
 rw[intensity,meanVal hc.1]
 apply mul_pos (jacPos _)
 apply h (fun t => mulNN (leMaxL _ _) (hn t)) l hr hl
 rw[scale_feature hg]
 exact mul_pos (hg.spdPos _) hp
lemma ftBd:
  ∃C:ℝ,0<C∧∀l,B.live D l->‖P.feature v l‖<=C:=by
 let⟨C,hC,hc⟩:=hv.bdd
 let⟨M,hM,hm⟩:=hg.upper
 refine⟨(max C (max L M)),hC.trans_le (leMaxL _ _),fun l hl=>?_⟩
 unfold Phys.feature
 simp only[Prod.norm_def,Real.norm_eq_abs]
 exact max_le ((pi_norm_le_iff_of_nonneg ((hC.trans_le (leMaxL _ _)).le)).mpr
  fun j=>(hc l j).trans (leMaxL _ _)) (le_trans (max_le_max (B.slBd _) ((absOfPos (hg.spdPos l)).trans_le
  (hm l hl))) (leMaxR _ _))
lemma attrBd
  {f:Ft d->ℝ}(hf:Cts f):
  ∃C:ℝ,0<C∧∀l,B.live D l->|f (P.feature v l)|<=C:=by
 let⟨c,_,hc⟩:=ftBd hg hv
 let⟨M,hM⟩:=(isCompact_closedBall (0:Ft d) c).exists_bound_of_continuousOn hf.continuousOn
 refine⟨max 1 M,zero_lt_one.trans_le (leMaxL _ _),fun l hl=>?_⟩
 exact(hM _ (by rw[Metric.mem_closedBall,dist_zero_right];exact hc l hl)).trans (leMaxR _ _)
lemma liveFldBd
  {f:Ft d->ℝ}(hf:Cts f)(r:F3):
  ∃C:ℝ,0<C∧∀p,|P.liveFld v r f p|<=C:=by
 obtain⟨M,hM,hm⟩:=attrBd hg hv hf
 refine⟨M,hM,fun p=>?_⟩
 unfold Phys.liveFld cls
 split
 ·dsimp only
  split
  ·exact hm _ (by assumption)
  ·exact(abs_zero).trans_le hM.le
 ·exact(abs_zero).trans_le hM.le
end
lemma liveFldVal(hg:P.Geom)(v:B.Decor d)(r:F3)
  (f:Ft d->ℝ)(p:B.Nd):P.liveFld v r (sclFt f) p.val =
  if B.live D (B.rAt p r) then P.spd (B.rAt p r)*f (P.feature v (B.rAt p r))
  else 0:=by rw[Phys.liveFld,clsNode,scale_feature hg]
lemma Surv.liveLim(s:Surv P G F Y)(hv:P.Gen v)
  (r:F3){f:Ft d->ℝ}(hf:Cts f)
  {M:ℝ}{ψ:Pt->ℝ}(hψ:Cts ψ)(hs:Off ψ M)
  (hk:aperture P.A M<=K):
  LimF (fun i=>amount (Y i).q (Y i).R K fun p =>
   P.liveFld v r (sclFt f) p*ψ (P.sclRank (Y i).q (Y i).R p))
   F (𝓝 (intensity P v r f*∫ x,ψ x)):=by
 let⟨C,_,hb⟩:=liveFldBd s.geo hv (contSclFt hf) r
 let⟨c,hc,_⟩:=hv.flags r _ (contSclFt hf)
 rw[intensity,meanVal hc.1]
 exact s.scales.physLim P hb hc hψ hs hk
end
section
def lines(w:Vw)(G:Sched D.tests)(B:Rtd S)(K:ℕ)(r:F3):=roleSet B (w.active G B K) r
lemma memLines{r:F3}{l:B.Car}:l∈lines w G B K r↔l∈w.active G B K∧B.role l=r:=memRoleSet
def flagged(w:Vw)(G:Sched D.tests)(P:B.Phys D)
  (v:B.Decor d)(K:ℕ)(r:F3)(f:Ft d->ℝ)(ψ:Pt->ℝ)
  (p:Idx):ℝ:=B.cls (fun b =>
  if B.rAt b r∈w.active G B K then
   P.spd (B.rAt b r)*f (P.feature v (B.rAt b r))*ψ (w.pos P b)
  else 0) p
lemma flaggedSum(w:Vw)(G:Sched D.tests)(P:B.Phys D)
  (v:B.Decor d)(K:ℕ)(r:F3)(f:Ft d->ℝ)(ψ:Pt->ℝ):
  (∑ l∈lines w G B K r,f (P.feature v l)*ViewSmp w P K ψ l)/w.R =
  amount w.q w.R K (flagged w G P v K r f ψ):=by
 let W:=fun (l:B.Car)(p:B.Nd)=>P.spd l*f (P.feature v l)*ψ (w.pos P p)
 unfold amount flagged
 rw[←nodesSum,←sumThru w K _ r W]
 unfold lines W ViewSmp
 simp[←mul_sum,sq (w.R:ℝ),div_mul_eq_div_div,sum_div]
 exact sumExt rfl fun _ _=>by rw[←sum_div];ring
lemma flaggedControl(hg:P.Geom) (w:Vw) (G:Sched D.tests)
  (v:B.Decor d) (K:ℕ) (r:F3) (f:Ft d->ℝ) (ψ:Pt->ℝ)
  {C M:ℝ} (hc:0<=C) (hm:0<=M) (hu:∀p,|P.liveFld v r (sclFt f) p|<=C)
  (hψ:∀x,|ψ x|<=M) (p:Idx) (hp:p∈box w.q (K*w.R)):
  |flagged w G P v K r f ψ p-P.liveFld v r (sclFt f) p *
    ψ (P.sclRank w.q w.R p)|<=(C*M)*gate (B.bad G w.j p):=by
 by_cases hh:S.active (S.atIdx B.root p)
 ·let b:B.Nd:=⟨p,hh⟩
  change |flagged w G P v K r f ψ b.val-P.liveFld _ _ _ b.val*ψ (w.pos P b)|<=_
  rw[flagged,clsNode]
  by_cases h:B.rAt b r∈w.active G B K
  ·rw[if_pos h,liveFldVal hg,if_pos (memAct.mp h).1,sub_self,abs_zero]
   exact mulNN (mulNN hc hm) (gateNn _)
  rw[if_neg h,zero_sub,abs_neg]
  by_cases hb:B.bad G w.j p
  ·rw[gateOf hb,mul_one,abs_mul]
   exact mul_le_mul (hu _) (hψ _) (absNN _) hc
  rw[liveFldVal hg,if_neg (fun h' =>
   h (memAct.mpr ⟨h',(b,r),rfl,memNodes.mpr hp,hb⟩)),zero_mul,abs_zero]
  exact mulNN (mulNN hc hm) (gateNn _)
 simp only[flagged,Phys.liveFld,cls,dif_neg hh,zero_mul,sub_zero,abs_zero]
 exact mulNN (mulNN hc hm) (gateNn _)
lemma Surv.smpLim(s:Surv P G F Y) (hv:P.Gen v)
  (r:F3) {f:Ft d->ℝ} (hf:Cts f)
  {M:ℝ} {ψ:Pt->ℝ} (hψ:Cts ψ) (hs:Off ψ M)
  (hk:aperture P.A M<=K):
  LimF (fun i=>(∑ l∈lines (Y i) G B K r,f (P.feature v l) *
   ViewSmp (Y i) P K ψ l)/(Y i).R)
   F (𝓝 (intensity P v r f*∫ x,ψ x)):=by
 let⟨C,hC,hc⟩:=liveFldBd s.geo hv (contSclFt hf) r
 let⟨B₀,hB,hb⟩:=hs.bd hψ
 refine closeLim (s.liveLim hv r hf hψ hs hk) (C*B₀) fun ε he=>?_
 filter_upwards[(s.small K).eventually (gt_mem_nhds he)] with i hi
 rw[flaggedSum]
 apply le_trans _ (mulLeL (le_of_lt hi) (mul_pos hC hB).le)
 unfold amount
 rw[←sub_div,abs_div,absOfNN (sqNN ((Y i).R:ℝ)),←mul_div_assoc]
 apply divLeR _ (sqNN _)
 rw[←sum_sub_distrib,mul_sum]
 exact(abs_sum_le_sum_abs _ _).trans (sumLe
  (flaggedControl s.geo (Y i) G v K r f ψ hC.le hB.le hc hb))
lemma Surv.linesCnt(s:Surv P G F Y)(Z:B.Rte)(K:ℕ):
  ∃C:ℝ,0<C∧∀ᶠ i in F,∀r,((lines (Y i) G B K r).card:ℝ)<=C*(Y i).R:=by
 obtain⟨C,hC,hc⟩:=s.count Z K
 exact⟨C,hC,hc.mono fun _ hi r =>
  (Nat.cast_le.mpr (card_filter_le _ (fun l=>B.role l=r))).trans hi⟩
end
end RC.FR.Sweep
end
section
open scoped Classical BigOperators
namespace RC.FR.Sweep
open Arrays
def prof(A:ℕ->Prop)(n:ℕ):=((range n).filter A).card
lemma profEq(A:ℕ->Prop)(n:ℕ):
  (prof A n:ℝ)=(𝔼 k∈range n,gate (A k))*n:=by
 rw[expect_eq_sum_div_card,gateSum,card_range]
 by_cases hn:n=0
 ·simp[hn,prof]
 rw[div_mul_cancel₀ _ (by positivity:(n:ℝ)≠0)]
 rfl
lemma profErr{A:ℕ->Prop}{p ε:ℝ}{a b:ℕ}
  (ha:|(𝔼 k∈range a,gate (A k))-p|<=ε)
  (hb:|(𝔼 k∈range b,gate (A k))-p|<=ε):
  p*((b:ℝ)-a)-ε*((b:ℝ)+a)<=((Ico a b).filter A).card:=by
 have hh:((prof A b:ℝ)-prof A a)<=((Ico a b).filter A).card:=by
  rw[sub_le_iff_le_add]
  rw[←Nat.cast_add]
  apply Nat.cast_le.mpr
  apply le_trans _ (card_union_le _ _)
  apply cardLe
  intro k hk
  simp at hk ⊢
  by_cases h:a<=k
  ·exact .inl ⟨⟨h,hk.1⟩,hk.2⟩
  exact .inr ⟨lt_of_not_ge h,hk.2⟩
 apply le_trans _ hh
 rw[profEq,profEq]
 linarith only[mulLeR (abs_le.mp ha).2 (Nat.cast_nonneg (α:=ℝ) a),
  mulLeR (abs_le.mp hb).1 (Nat.cast_nonneg (α:=ℝ) b)]
lemma posIv{T R N:ℕ} {u t p c e:ℝ} (hR:0<R)
  (ht:0<t) (hT:(T:ℝ)≤t/4*R) (hn:8≤t*R)
  (hc:0<c) (hp:c≤p) (he:0≤e) (hsmall:e*(2*N)≤c*t/16)
  (hu:0≤u) (hN:u+t≤N) (A:ℕ→Prop)
  (h:∀k≥T,|(𝔼 j∈range k,gate (A j))-p|≤e):
  ∃V:Fset ℕ,c*t/8*R≤V.card ∧
   ∀k∈V,T≤k∧u*R≤k∧(k:ℝ)+1≤(u+t)*R∧A k:=by
 let a:=⌈(u+t/4)*R⌉₊
 let b:=⌈(u+3*t/4)*R⌉₊
 have ha:(u+t/4)*R≤a:=Nat.le_ceil _
 have hb:(u+3*t/4)*R≤b:=Nat.le_ceil _
 have ha':(a:ℝ)<(u+t/4)*R+1:=Nat.ceil_lt_add_one (by positivity)
 have hb':(b:ℝ)<(u+3*t/4)*R+1:=Nat.ceil_lt_add_one (by positivity)
 have ha'':T≤a:=Nat.cast_le (α:=ℝ) |>.mp
  (by linarith[mulNN hu (Nat.cast_nonneg (α:=ℝ) R)])
 have hab:(b:ℝ)-a≥t/4*R:=by linarith
 refine⟨(Ico a b).filter A,?_,?_⟩
 ·have hh:(b:ℝ)+a≤2*N*R:=by
   linarith[mulLeR hN (Nat.cast_nonneg (α:=ℝ) R)]
  apply le_trans _ (profErr (h a ha'') (h b (ha''.trans (Nat.cast_le (α:=ℝ) |>.mp (by linarith)))))
  linarith only[(mul_le_mul hp hab (by positivity) (hc.trans_le hp).le),mulLeL hh he,
   mulLeR hsmall (Nat.cast_nonneg (α:=ℝ) R),
   mulNN hc.le (show 0≤t*R by positivity)]
 intro k hk
 obtain⟨hk,hk'⟩:=memFilt.mp hk
 obtain⟨ha₁,hb₁⟩:=mem_Ico.mp hk
 exact⟨ha''.trans ha₁,by linarith[Nat.cast_le (α:=ℝ) |>.mpr ha₁],
  by linarith[show(k:ℝ)+1≤b by exact_mod_cast hb₁],hk'⟩
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
def sideIdx(u:ℝ)(n:ℕ):ℤ:=if 0<=u then n else -(n:ℤ)-1
lemma sideInj(u:ℝ):Inj (sideIdx u):=by
 intro i j h
 unfold sideIdx at h
 split_ifs at h <;> omega
lemma sideShift{u t:ℝ}{k T N R:ℕ}(hR:0 < R)
  (hN:|u|+t <= N)(hk:T <= k)(ha:|u| * R <= k)(hb:(k:ℝ)+1<=(|u|+t)*R):
  sideIdx u k ∈ segment (N*R) ∧ T<=(sideIdx u k).natAbs ∧
  |(sideIdx u k:ℝ)/R-u| <= t:=by
 have hr:0<(R:ℝ):=by exact_mod_cast hR
 have hh:k+1 <= N*R:=by exact_mod_cast hb.trans (mulLeR hN hr.le)
 unfold sideIdx
 rw[segment,mem_Icc,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hr,div_le_iff₀ hr]
 split_ifs with h
 ·rw[absOfNN h] at ha hb
  refine⟨by omega,by omega,?_⟩
  push_cast
  constructor <;> linarith
 rw[abs_of_neg (lt_of_not_ge h)] at ha hb
 refine⟨by omega,by omega,?_⟩
 push_cast
 constructor <;> linarith
lemma stepsIv(h:B.Good D)(Z:B.Rte){i:B.Inc}
  (hi:Anchor w G K i){N:ℕ}{u t:ℝ}
  (hr:0<w.R)(ht:0<t)(hu:|u|+t<=N)(hn:8<=t*w.R)
  (hT:(G.start w.j:ℝ)<=t/4*w.R)
  (hs:dyad w.j*(2*N)<=Pchs.thresh L δ*t/16):
  ∃V:Fset ℤ,Pchs.thresh L δ*t/8*w.R<=V.card ∧
   ∀k∈V,k∈segment (N*w.R)∧G.start w.j<=Int.natAbs k ∧
    |(k:ℝ)/w.R-u|<=t∧B.sel D (Z.pt i k):=by
 let A n:=B.sel D (Z.pt i (sideIdx u n))
 have he k(hk:G.start w.j<=k):
   |(𝔼 j∈range k,gate (A j))-B.rate D (B.carrier i)|<=dyad w.j:=by
  have hh:=B.accurate G h Z (i:=i) hi.2.2 hk
  by_cases h:0<=u
  ·simpa[A,sideIdx,if_pos h,Rte.cntPlus] using hh.cp
  simpa[A,sideIdx,if_neg h,Rte.cntMinus] using hh.cm
 obtain⟨W,hw,hm⟩:=posIv hr ht hT hn S.threshPos (by
  refine le_trans ?_ (h.liveRt hi.1)
  exact le_mul_of_one_le_right S.threshPos.le
   (by linarith[absNN (B.wx D (B.carrier i)),absNN (B.wy D (B.carrier i))])) (dyadPos w.j).le
  hs (absNN u) hu A he
 refine⟨W.image (sideIdx u),by rwa[card_image_of_injective _ (sideInj u)],?_⟩
 intro k hk
 obtain⟨n,h,rfl⟩:=inImg.mp hk
 obtain⟨hk,ha,hb,hc⟩:=hm n h
 obtain⟨hd,hf,hg⟩:=sideShift hr hu hk ha hb
 exact⟨hd,hf,hg,hc⟩
lemma Surv.steps(s:Surv P G F Y) (Z:B.Rte) (K N:ℕ) {t:ℝ} (ht:0<t):
  ∀ᶠ i in F,∀b:B.Inc,Anchor (Y i) G K b->∀u:ℝ,|u|+t<=N ->
   ∃V:Fset ℤ,Pchs.thresh L δ*t/8*(Y i).R<=V.card ∧
   ∀k∈V,k∈segment (N*(Y i).R)∧G.start (Y i).j<=Int.natAbs k ∧
    |(k:ℝ)/(Y i).R-u|<=t∧B.sel D (Z.pt b k):=by
 have hh:=(dyadZero.comp s.late).mul_const (2*N:ℝ)
 rw[zero_mul] at hh
 have he:=S.threshPos
 filter_upwards[s.pos,(natLim.comp s.large).eventually
  (evGe (8/t)),s.early.eventually (gt_mem_nhds (by positivity:0<t/4)),
  hh.eventually (gt_mem_nhds (by positivity:0<Pchs.thresh L δ*t/16))]
  with i hr hn hT hs
 intro b hb u hu
 exact stepsIv P.good Z hb hr ht hu ((div_le_iff₀' ht).mp hn)
  ((div_le_iff₀ (by positivity:0<((Y i).R:ℝ))).mp (le_of_lt hT)) (le_of_lt hs)
end RC.FR.Sweep
end
open scoped Classical
namespace RC.FR.Sweep
open Arrays
section
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
lemma raySize(w:Vw) (P:B.Phys D) (b:B.Inc)
  {C M D₀:ℝ} (hb:‖w.site P b.1‖<=M) (hc:‖P.tan (B.carrier b)‖<=C)
  (_hC:0<=C) {t:ℝ} (ht:|t|<=D₀):
  ‖ray w P b t‖<=M+D₀*C:=by
 refine(norm_add_le _ _).trans (add_le_add hb ?_)
 rw[norm_smul,Real.norm_eq_abs]
 exact mul_le_mul ht hc (norm_nonneg _) ((absNN _).trans ht)
lemma stepLocate(w:Vw) (P:B.Phys D) (b:B.Inc) (Z:B.Rte)
  {C M:ℝ} {N:ℕ} (hR:0<w.R)
  (hb:‖w.site P b.1‖<=M) (hc:‖P.tan (B.carrier b)‖<=C)
  (hC:0<=C) {k:ℤ} (hk:k∈segment (N*w.R))
  (ha:dist (w.pos P (Z.pt b k)) (ray w P b (k/w.R))<=1):
  Z.pt b k∈w.nodes B (aperture P.A (1+(M+N*C))):=by
 rw[dist_eq_norm] at ha
 exact memNodes.mpr (sclRankLe hR ((sub_le_iff_le_add.mp
  (norm_sub_norm_le _ _)).trans (add_le_add ha (raySize _ _ _ hb hc hC (by
   rw[abs_div,absOfPos (by positivity:0<(w.R:ℝ)),div_le_iff₀ (by positivity:0<(w.R:ℝ)),
    ←Nat.cast_mul]
   exact ins.mp hk)))))
lemma rayAt(hg:P.Geom)(w:Vw)(b:B.Inc)(x:ℝ)
  {t r C:ℝ}(hh:|r-(x-(w.site P b.1).1)/P.spd (B.carrier b)|<=t)
  (hC:P.spd (B.carrier b)<=C):
  |(ray w P b r).1-x|<=t*C:=by
 have hp:=hg.spdPos (B.carrier b)
 rw[rayCoord hg]
 simp
 rw[show(w.site P b.1).1+r*P.spd (B.carrier b)-x =
  (r-(x-(w.site P b.1).1)/P.spd (B.carrier b))*P.spd (B.carrier b) by
   rw[sub_mul,div_mul_cancel₀ _ hp.ne'];ring]
 rw[abs_mul,absOfPos hp]
 exact mul_le_mul hh hC hp.le ((absNN _).trans hh)
lemma Surv.selected(s:Surv P G F Y) (Z:B.Rte) (K:ℕ):
  ∃c:ℝ,0<c∧∀t:ℝ,0<t->t<=1->∀ᶠ i in F,
   ∀l∈(Y i).active G B K,∀x:ℝ,|x|<=5 ->
    ∃V:Fset B.Nd,c*t*(Y i).R<=V.card ∧
     ∀p∈V,B.sel D p∧B.inc l p∧|((Y i).site P p).1-x|<=t:=by
 obtain⟨C,hC,hc⟩:=tanBd s.geo
 obtain⟨m,hm,h₀⟩:=s.geo.lo
 let M:=reach P.A K
 have hM:0<M:=reachPos _ _
 obtain⟨N,hN⟩:=exists_nat_gt ((5+M)/m+1)
 let J:=aperture P.A (1+(M+N*C))
 have hθ:=S.threshPos
 refine⟨Pchs.thresh L δ/(4*(C+1))/8,by positivity,?_⟩
 intro t ht ht'
 let r:=t/(4*(C+1))
 have hr:0<r:=by unfold r;positivity
 have hh:r*(4*(C+1))=t:=div_mul_cancel₀ _ (by positivity)
 have hc':r*C<=t/4:=by linarith
 have hr':r<=1:=by linarith[mul_pos hr hC]
 have h₁:0<t/4:=by positivity
 filter_upwards[s.pos,s.bdd K,s.close J h₁,s.progress Z K N h₁,s.steps Z K N hr]
  with i hR hb hq hp hs
 intro l hl x hx
 obtain⟨b,rfl,ha⟩:=ancIff.mp hl
 let u:=(x-((Y i).site P b.1).1)/P.spd (B.carrier b)
 have hu:|u|+r<=N:=by
  apply le_trans _ hN.le
  apply add_le_add _ hr'
  unfold u
  rw[abs_div,absOfPos (s.geo.spdPos _)]
  exact div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add hx
   ((fst_le _).trans (hb _ ha.2.1)))) hm (h₀ _)
 obtain⟨V,hcard,hV⟩:=hs b ha u hu
 have hz:Inj (Z.pt b):=Z.siteInj b
 refine⟨V.image (Z.pt b),?_,?_⟩
 ·rw[card_image_of_injective _ hz]
  exact le_trans (le_of_eq (by unfold r;ring)) hcard
 intro p h
 obtain⟨k,hk,rfl⟩:=inImg.mp h
 obtain⟨hk₁,hk₂,hk₃,hk₄⟩:=hV k hk
 refine⟨hk₄,⟨b.2,Z.ptLab b k⟩,?_⟩
 have hkp:=hp b ha k hk₁ hk₂
 have hkj:=stepLocate (Y i) P b Z hR (hb _ ha.2.1) (hc _ ha.1).2 hC.le hk₁
  (hkp.trans (by linarith))
 have he:=hq _ hkj
 have hf:=rayAt s.geo (Y i) b x hk₃ (hc _ ha.1).1
 let z:=ray (Y i) P b (k/(Y i).R)
 have hdist:dist ((Y i).site P (Z.pt b k)) z<=t/4+t/4:=
  (dist_triangle _ _ _).trans (add_le_add he hkp)
 rw[dist_eq_norm] at hdist
 exact(abs_sub_le _ z.1 _).trans ((add_le_add ((fst_le _).trans hdist)
  (hf.trans hc')).trans (by linarith))
end
section
lemma gapPick{B c C:ℝ}(hb:0<B)(hc:0<c)(hC:0<C):
  ∃(t:ℝ)(N:ℕ),0<t∧t<=1/2∧0<N∧C<N*(c*t) ∧
   2*(B*t^2)<1/N:=by
 let D:=2*B+2
 have hd:2<D:=by unfold D;linarith
 have hD:0<D:=by linarith
 obtain⟨k,hk⟩:=exists_nat_gt (C*D/c)
 have hk':=lt_trans (by positivity) hk
 let t:=1/(D*k)
 have ht:0<t:=by unfold t;positivity
 refine⟨t,k^2,ht,?_,by exact_mod_cast (sq_pos_of_pos hk'),?_,?_⟩
 ·unfold t
  gcongr
  exact hd.le.trans (le_mul_of_one_le_right hD.le (by exact_mod_cast (show 0<k by exact_mod_cast hk')))
 ·apply lt_of_mul_lt_mul_right _ hD.le
  exact ((div_lt_iff₀ hc).mp hk).trans_eq (by unfold t;push_cast;field_simp)
 ·have hh:2*B<D^2:=by unfold D;nlinarith[sqNN B]
  unfold t
  push_cast
  field_simp
  exact hh
def annRad(N k:ℕ):=1+(k:ℝ)/N
lemma annBds{N k:ℕ}(hk:k∈range N):
  1<=annRad N k∧annRad N k<=2:=by
 rw[mem_range] at hk
 have hn:0<N:=by omega
 have h:(k:ℝ)/N<1:=(div_lt_one (by positivity:0<(N:ℝ))).mpr (by exact_mod_cast hk)
 exact⟨leAddNNR (by positivity),by unfold annRad;linarith⟩
lemma annGap{N:ℕ}(_hN:0<N){r:ℝ}(hr:2*r<1/N)
  (x:ℝ){k j:ℕ}(hk:|x-annRad N k|<=r)
  (hj:|x-annRad N j|<=r):j<=k:=by
 by_contra! h
 have hd:(k:ℝ)+1<=j:=by exact_mod_cast h
 have he:=divLeR hd (Nat.cast_nonneg (α:=ℝ) N)
 rw[add_div] at he
 unfold annRad at hk hj
 linarith[(abs_le.mp hk).2,(abs_le.mp hj).1]
lemma annCnt{α:Type*} (I:Fset α) (m:α->ℝ)
  {N:ℕ} (hN:0<N) {r:ℝ} (hr:2*r<1/N):
  ∑ k∈range N,(I.filter fun l=>|m l-annRad N k|<=r).card<=I.card:=by
 let W:=fun k=>I.filter fun l=>|m l-annRad N k|<=r
 rw[←card_biUnion (by
  intro k _ j _ hne
  refine disjoint_left.mpr fun l hl hj=>hne ?_
  have a:=(memFilt.mp hl).2
  have b:=(memFilt.mp hj).2
  exact le_antisymm (annGap hN hr (m l) b a) (annGap hN hr (m l) a b))]
 apply cardLe
 intro l hl
 let⟨j,_,hj⟩:=mem_biUnion.mp hl
 exact(memFilt.mp hj).1
lemma annulus{α:Type*} (I:ℕ->Fset α) (m:ℕ->α->ℝ)
  {B c C:ℝ} (hb:0<B) (hc:0<c) (hC:0<C)
  (hi:∀ᶠ R in U,((I R).card:ℝ)<=C*R):
  ∃t ρ:ℝ,0<t∧t<=1/2∧0<B*t^2∧B*t^2<=1∧0<ρ ∧
   1<=ρ^2∧ρ^2<=2∧∀ᶠ R in U,
   (((I R).filter fun l=>|m R l-ρ^2|<=B*t^2).card:ℝ)<=c*t*R:=by
 let⟨t,N,ht,ht',hn,hc',hr⟩:=gapPick hb hc hC
 have hk:∃k∈range N,∀ᶠ R in U,
   (((I R).filter fun l=>|m R l-annRad N k|<=B*t^2).card:ℝ)<=c*t*R:=by
  by_contra! he
  have hall:∀ᶠ R in U,∀k∈range N,
    ¬(((I R).filter fun l=>|m R l-annRad N k|<=B*t^2).card:ℝ)<=c*t*R:=
   (eventually_all_finite (range N).finite_toSet).mpr fun k hk =>
    (he k hk).mono fun _ h=>not_le.mpr h
  let⟨R,hR,hr',hh⟩:=(hi.and (((evGt 0).filter_mono ULe).and hall)).exists
  have hsum:(∑ k∈range N,c*t*(R:ℝ)) <=
    ∑ k∈range N,(((I R).filter fun l=>|m R l-annRad N k|<=B*t^2).card:ℝ):=
   sumLe fun k hk=>(lt_of_not_ge (hh k hk)).le
  rw[sum_const,card_range,nsmul_eq_mul,←mul_assoc] at hsum
  rw[←Nat.cast_sum] at hsum
  exact(mul_lt_mul_of_pos_right hc' (by positivity:0<(R:ℝ))).not_ge
   (hsum.trans ((Nat.cast_le (α:=ℝ) |>.mpr (annCnt (I R) (m R) hn hr)).trans hR))
 let⟨k,hk,hw⟩:=hk
 let⟨h₁,h₂⟩:=annBds hk
 have ha:0<annRad N k:=zero_lt_one.trans_le h₁
 have hu:1/(N:ℝ)<=1:=(div_le_one (by positivity:0<(N:ℝ))).mpr (by exact_mod_cast hn)
 refine⟨t,√(annRad N k),ht,ht',by positivity,by linarith,Real.sqrt_pos.mpr ha,?_⟩
 rw[Real.sq_sqrt ha.le]
 exact⟨h₁,h₂,hw⟩
end
section
def len2(z:Pt):ℝ:=z.1^2+z.2^2
def radius2(m h:ℝ):ℝ:=h^2/(1+m^2)
def nearest(m h:ℝ):ℝ:=-(m*h)/(1+m^2)
def margin(L t:ℝ):ℝ:=16*(1+L^2)*t^2
lemma normSqLe(z:Pt):‖z‖^2<=len2 z:=by
 rw[Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,len2]
 rcases le_total |z.1| |z.2| with h|h
 ·rw[max_eq_right h,sq_abs]
  exact leAddNNL (sqNN _)
 rw[max_eq_left h,sq_abs]
 exact leAddNNR (sqNN _)
lemma lineLen{z:Pt}{m h:ℝ}(he:z.2=m*z.1+h):
  len2 z=radius2 m h+(1+m^2)*(z.1-nearest m h)^2:=by
 have hp:0<1+m^2:=by positivity
 unfold len2 radius2 nearest
 rw[he]
 field_simp
 ring
lemma rad2Le{z:Pt}{m h:ℝ}(he:z.2=m*z.1+h):
  radius2 m h<=len2 z:=by
 rw[lineLen he]
 exact leAddNNR (by positivity)
lemma nearBd{m h:ℝ} (hr:radius2 m h<=2):|nearest m h|<=2:=by
 let z:Pt:=(nearest m h,m*nearest m h+h)
 have he:=lineLen (z:=z) (m:=m) (h:=h) rfl
 change _=_+_*(nearest m h-nearest m h)^2 at he
 rw[sub_self,zero_pow (by decide:2≠0),mul_zero,add_zero] at he
 have hh:(nearest m h)^2<=len2 z:=leAddNNR (sqNN _)
 exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
lemma nearRad{m h L t ρ x:ℝ} {z:Pt}
  (hr:radius2 m h<ρ^2) (hm:|m|<=L) (hx:|x-nearest m h|<=3*t)
  (hz:z.2=m*z.1+h) (ht:|z.1-x|<=t):
  len2 z<=ρ^2+margin L t:=by
 rw[lineLen hz]
 apply add_le_add hr.le
 exact(mul_le_mul (add_le_add le_rfl (sq_le_sq.mpr (hm.trans (le_abs_self L)))) (sq_le_sq.mpr (((abs_sub_le _ x _).trans ((add_le_add ht hx).trans_eq (by ring))).trans (le_abs_self (4*t)))) (sqNN _) (by positivity)).trans_eq
  (by unfold margin;ring)
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
def reachDisk(A:Frm):=aperture A 3
lemma Surv.ins(s:Surv P G F Y):
  ∀ᶠ i in F,∀p:B.Nd,len2 ((Y i).site P p)<=3 ->
   p∈(Y i).nodes B (reachDisk P.A):=by
 filter_upwards[s.pos,s.accurate 4 1 zero_lt_one] with i hr ha
 intro p hp
 have hs:‖(Y i).site P p‖<=2:=le_of_sq_le_sq
  ((normSqLe _).trans (hp.trans (by norm_num))) (by norm_num)
 have h₁:l1 ((Y i).site P p)<=(4:ℕ):=
  (l1LeNorm _).trans (by push_cast;linarith)
 have h₂:‖(Y i).site P p-(Y i).pos P p‖<=1:=
  (normLeL1 _).trans (ha.site p (.inr h₁))
 rw[norm_sub_rev] at h₂
 have h₃:‖(Y i).pos P p‖<=3:=
  (sub_le_iff_le_add.mp (norm_sub_norm_le _ _)).trans (by linarith)
 exact memNodes.mpr (sclRankLe hr h₃)
end
end RC.FR.Sweep
end

section
open Finset
open scoped Classical
namespace RC.FR.Slope
variable{Sit Lbl σ:Type*}
def SpanClosed(rAt:Sit->F3->Lbl) (v:Lbl->σ->ℝ) (b:ℕ):Prop:=
 ∀p:MR σ,p.totalDegree<=b ->
  (∀i,MvPolynomial.eval (v i) p=0) ->
  ∀e t,MvPolynomial.eval (joinPt (v (rAt e 0)) (v (rAt e 1)) t) p=0
def Support(v:Lbl ->σ->ℝ)(h:Lbl->ℝ):Prop:=∀f g k:Lbl->ℝ,f∈evalOn v 6 ->g∈evalOn v 6 ->k∈evalOn v 6 ->
  (∀i,f i+h i*g i+(h i)^2*k i=0) ->f=0∧g=0∧k=0
def piece(r:ℕ)(p:RP)(x y:ℝ):ℝ:=∑ j∈range (r+1),p.coeff j*x^(r-j)*y^j
def Represents(m h:Lbl→ℝ)(v:Lbl→σ→ℝ)(d D:ℕ)
  (target:Lbl→ℝ→ℝ):Prop:=∃P:ℕ→Lbl→RP,
  (∀r≤D,∀i,(P r i).natDegree≤r) ∧
  (∀r≤D,∀j,(fun i=>(P r i).coeff j)∈evalOn v 1) ∧
  (∀r≤D,d<r→∀i,(P r i).eval (m i)=0) ∧
  (∀r≤D,d+1<r→∀i,(P r i).derivative.eval (m i)=0) ∧
  ∀i x,target i x=∑ r∈range (D+1),piece r (P r i) x (m i*x+h i)
def AffineRepresented(rAt:Sit->F3->Lbl)(X:Sit->R2)
  (m h:Lbl->ℝ)(v:Lbl->σ->ℝ)(D:ℕ):Prop:=∀f g,AffineSection rAt X m f g ->
  Represents m h v 1 D (fun i x=>f i+g i*x)
def QuadRepresented(rAt:Sit->F3->Lbl)(X:Sit->R2)
  (m h:Lbl->ℝ)(v:Lbl->σ->ℝ)(D:ℕ):Prop:=∀f g φ,QuadSection rAt X m f g φ ->
  Represents m h v 2 D (fun i x=>f i+g i*x+φ i*x^2)
structure Frm(rAt:Sit->F3->Lbl)(m:Lbl->ℝ)
  (v:Lbl->σ->ℝ)(D:ℕ):Prop where
 high:3<=D
 used:∀i,∃e r,rAt e r=i
 transverse:∀e,Inj (m∘rAt e)
 redraw:∀j,(fun i=>v i j)∈redrawings rAt m
 slp:m∈evalOn v 1
 closed:SpanClosed rAt v (D+1)
end RC.FR.Slope
end

end

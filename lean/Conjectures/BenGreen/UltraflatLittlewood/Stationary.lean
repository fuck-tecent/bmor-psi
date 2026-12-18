import Conjectures.BenGreen.UltraflatLittlewood.Core

/- Adapted for Goldbach and split into modules from @MBMMurad, Open Math Agents
   PR 142589 (Apache License 2.0). See LICENSE. -/
open Real renaming sqrt ->xG,pi ->RJ,smoothTransition ->SI,norm_eq_abs ->SK,log ->Xf,sqrt_nonneg ->XE,exp ->WE,sq_sqrt ->YO,sqrt_mul ->aam,pi_pos ->ZQ,sqrt_eq_rpow ->aaR,sqrt_sq ->aby,sqrt_le_sqrt ->abz,pi_gt_three ->abY,exp_pos ->abV,norm_exp_I_mul_ofReal_sub_one_le ->ac0,sqrt_div ->acr
open Fintype renaming card ->y9,sum_prod_type ->Zo,card_pos ->YH,card_prod ->aaw,card_fin ->aaZ,prod_sum ->abG,card_coe ->abH,card_subtype ->abQ,card_congr ->ab4,sum_bool ->abZ,sum_sum_type ->acW
open Complex renaming I ->Ro,norm_real ->VN,exp ->VT,ofReal_zero ->XM,conj_ofReal ->YU,norm_conj ->aag,exp_add ->ZW,norm_exp ->aa2,norm_ofNat ->aaG,exp_conj ->abI,norm_I ->ab7,ofReal_re ->aci,ofReal_im ->acj,mul_re ->acX,conj_I ->acY,ofReal_one ->acC,ofReal_add ->acD
open UnitAddTorus renaming mFourier ->Rq,mFourier_zero ->aaV,mFourier_neg ->ab9,mFourier_add ->acd
open Finset renaming sum_le_sum ->S6,sum_congr ->UG,mem_univ ->Kq,card_le_card ->K6,mul_sum ->Nk,Icc ->Xd,sum_const ->Xg,card_univ ->Xm,sum_add_distrib ->XL,sum_sub_distrib ->Ww,card_biUnion_le ->Zk,sum_coe_sort ->Zm,univ ->Zt,sum_mul ->Zu,mem_filter ->ZD,card_empty ->ZE,sdiff_subset ->YS,card_image_of_injective ->Y9,single_le_sum ->Yz,sum_nonneg ->aaf,sum_comm ->aai,mem_union_right ->aak,prod_mul_distrib ->ZO,sum_const_zero ->aaM,mem_union_left ->aaN,sum_insert ->aaS,filter_subset ->aaW,card_union_le ->aaX,sum_le_sum_of_subset_of_nonneg ->aa0,range ->aa1,inter_subset_inter ->aa3,card_le_card_sdiff_add_card ->aaF,sum_neg_distrib ->abC,prod_congr ->abD,univ_nonempty ->abd,sum_div ->ab5,mem_Icc ->ab6,sum_filter ->ach,mem_insert_of_mem ->abW,prod_div_distrib ->ab1,exists_min_image ->abR,prod_const_one ->acM,prod_le_prod ->ac2,induction_on ->ac3,card_sdiff_add_card_eq_card ->acA,prod_const ->adl,card_union_add_card_inter ->adn
open intervalIntegral renaming integral_add_adjacent_intervals ->S9,integral_congr ->Km,integral_const_mul ->Xc,norm_integral_le_of_norm_le_const ->Xb,integral_mono_on ->Zl,integral_eq_sub_of_hasDerivAt_of_le ->Zp,integral_add ->Yy,integral_const ->aaA,intervalIntegral_conj ->aaU,integral_sub ->abO,norm_integral_le_of_norm_le ->qH,integral_congr_Ioo_of_le ->acJ,norm_integral_min_max ->acR,integral_comp_mul_sub ->acS,integral_comp_neg ->acw
open AddCircle renaming haarAddCircle ->U6,equivIoc ->aaH,liftIoc ->acn,coe_sub ->aco,toCircle ->acF,liftIco_zero_coe_apply ->adq
open Nat renaming cast_nonneg ->VO,zero_lt_one ->XG,succ_le_of_lt ->aac,floor ->aad,cast_mul ->ZU,cast_zero ->ZJ,mod_add_div ->aaC,cast_add ->abA,mul_le_mul_right ->abP,sub_add_cancel ->ab2,succ_pos ->acH,mod_lt ->acy,mul_comm ->adf,lt_succ_of_le ->adg,cast_sum ->adh
open Function renaming Injective ->Xi,Involutive ->V6,Surjective ->YQ,comp_def ->aae,Bijective ->acz
open Bool renaming false_eq_true ->XD
open Fin renaming last ->Yq,snoc ->ZH,lastCases ->aap,snoc_last ->abM,ext ->abl,cases ->abm,sum_univ_three ->acB,snoc_castSucc ->ado
open AddMonoidAlgebra renaming single ->Zi,coeff_add ->ab8,support_coeff_mul_subset ->acL,single_mul_single ->acE
open Convex renaming norm_image_sub_le_of_norm_hasDerivWithin_le ->Zv
open Sum renaming elim ->ZG,elim_inr ->abj,elim_inl ->abk
open Classical renaming choose_spec ->Y4,choose ->abS
open Real.smoothTransition renaming contDiff ->Y7,zero_of_nonpos ->aaj,one_of_one_le ->aan,nonneg ->abe,le_one ->abf
open Int renaming cast_natCast ->Y8,floor ->ZK,ceil ->aaL,natCast_nonneg ->aaE,cast_neg ->abB,cast_add ->adk
open Subtype renaming ext ->aal
open Module renaming Dual ->aao
open ZMod renaming toAddCircle ->aaq,card ->abF,intCast_zmod_eq_zero_iff_dvd ->acq
open Pi renaming neg_apply ->aav
open False renaming elim ->aaz
open Set renaming Icc ->ZT
open ContinuousMap renaming coe_mk ->aaY
open Prod renaming ext ->aaK,snd ->acU
open Circle renaming norm_coe ->aaD
open Finsupp renaming support_single_subset ->abb,mem_support_iff ->ab0
open NeZero renaming pos ->p8
open Equiv renaming apply_symm_apply ->acI,ofBijective ->adp
open LinearMap renaming smul_apply ->acV,ext ->acs
noncomputable section
open scoped BigOperators
open Set
namespace aR.Partition
lemma oZ {a b c d:Real} (aj:a< b) (gZ:c< d)
  (h:Disjoint (Icc a b) (Icc c d)):b< c\/d< a:=by
 by_cases t:b< c
 ·
  exact Or.inl t
 ·
  right
  by_contra o
  have J:max a c∈Icc a b:=
   ⟨le_max_left _ _,max_le aj.le (le_of_not_gt t)⟩
  have O:max a c∈Icc c d:=
   ⟨le_max_right _ _,max_le (le_of_not_gt o) gZ.le⟩
  exact Set.disjoint_left.mp h J O
theorem M4 {ι:Type*} [Fintype ι] (a b:ι->Real)
  (ai:∀i,a i< b i)
  (bg:Pairwise (λ i j=>b i<=a j\/b j<=a i)):
  ∃e:Fin (y9 ι)≃ ι,
   StrictMono (λ i=>a (e i))/\∀i j,i< j->b (e i)<=a (e j):=by
 classical
 have O:Xi a:=by
  intro i j o
  by_contra t
  rcases bg t with h | h<;>linarith [ai i,ai j]
 let _ : LinearOrder ι:=LinearOrder.lift' a O
 let e:=Fintype.orderIsoFinOfCardEq ι rfl
 have he:StrictMono (λ i=>a (e i)):=by
  intro i j o;exact e.strictMono o
 refine ⟨e.toEquiv,he,?_⟩;intro i j o;rcases bg (e.injective.ne (ne_of_lt o)) with h | h
 ·
  exact h
 ·
  have h':=he o
  have J:=ai (e j)
  exfalso;linarith
theorem EZ {ι:Type*} [Fintype ι] (a b:ι->Real)
  (ai:∀i,a i< b i)
  (bG:Pairwise (λ i j=>Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)))):
  ∃e:Fin (y9 ι)≃ ι,
   StrictMono (λ i=>a (e i))/\∀i j,i< j->b (e i)< a (e j):=by
 have t:Pairwise (λ i j=>b i< a j\/b j< a i):=
  λ i j o=>oZ (ai i) (ai j) (bG o)
 obtain ⟨e,he,_⟩:=M4 a b ai (λ i j o=>(t o).imp le_of_lt le_of_lt)
 refine ⟨e,he,?_⟩;intro i j o;rcases t (e.injective.ne (ne_of_lt o)) with h | h
 ·
  exact h
 ·
  have O:=he o
  have J:=ai (e j)
  exfalso;linarith
def gapLeft {n:Nat} (L:Real) (b:Fin n->Real):Fin (n+1)->Real:=
 abm L b
def gapRight {n:Nat} (H:Real) (a:Fin n->Real):Fin (n+1)->Real:=
 aap H a
@[simp] lemma z8 {n:Nat} (L:Real) (b:Fin n->Real):
  gapLeft L b 0=L:=rfl
@[simp] lemma Je {n:Nat} (L:Real) (b:Fin n->Real) (i:Fin n):
  gapLeft L b i.succ=b i:=rfl
@[simp] lemma i9 {n:Nat} (H:Real) (a:Fin n->Real):
  gapRight H a (Yq n)=H:=by simp [gapRight]
@[simp] lemma eW {n:Nat} (H:Real) (a:Fin n->Real) (i:Fin n):
  gapRight H a i.castSucc=a i:=by simp [gapRight]
lemma OE {n:Nat} (H:Real) (a:Fin (n+1)->Real):
  gapRight H a 0=a 0:=by simpa using eW H a (0:Fin (n+1))
lemma WT {n:Nat} (L:Real) (b:Fin (n+1)->Real):
  gapLeft L b (Yq (n+1))=b (Yq n):=rfl
theorem gaps_positive {n:Nat} {L H:Real} (d2:L< H) (a b:Fin n->Real)
  (ha:∀i,L< a i) (hb:∀i,b i< H)
  (hs:∀i j,i< j->b i< a j):
  ∀j,gapLeft L b j< gapRight H a j:=by
 cases n with
 | zero=>
  intro j
  have hj:j=Yq 0:=abl (by omega)
  subst j;rw [i9];exact d2
 | succ n=>
  intro j
  refine aap ?_ (λ i=>?_) j
  ·
   simpa only [WT,i9] using hb (Yq n)
  ·
   rw [eW]
   refine abm ?_ (λ k=>?_) i
   ·
    simpa using ha 0
   ·
    change b k.castSucc< a k.succ;exact hs _ _ Fin.castSucc_lt_succ
theorem Rr {n:Nat} (L H:Real) (a b:Fin n->Real):
  (∑ j,(gapRight H a j - gapLeft L b j))=H - L - ∑ i,(b i - a i):=by
 have t:(∑ j,gapLeft L b j)=L+∑ i,b i:=by
  rw [Fin.sum_univ_succ];simp
 have o:(∑ j,gapRight H a j)=(∑ i,a i)+H:=by
  rw [Fin.sum_univ_castSucc];simp
 rw [Ww,t,o,Ww];ring
lemma WS {n:Nat} (L:Real) (b:Fin (n+1)->Real) (j:Fin (n+1)):
  gapLeft L b j.succ=gapLeft (b 0) (λ i=>b i.succ) j:=by
 refine abm ?_ (λ i=>?_) j<;>rfl
lemma Wi {n:Nat} (H:Real) (a:Fin (n+1)->Real) (j:Fin (n+1)):
  gapRight H a j.succ=gapRight H (λ i=>a i.succ) j:=by
 refine aap ?_ (λ i=>?_) j
 ·
  simp
 ·
  rw [eW];simpa only [Fin.castSucc_succ] using eW H a i.succ
theorem SY {n:Nat} {L H:Real} (d2:L< H) (a b:Fin n->Real)
  (ha:∀i,L< a i) (ai:∀i,a i< b i) (hb:∀i,b i< H)
  (hs:∀i j,i< j->b i< a j) {x:Real} (hx:x∈Icc L H):
  (∃i,x∈Icc (a i) (b i))\/
   ∃j,x∈Icc (gapLeft L b j) (gapRight H a j):=by
 induction n generalizing L H with
 | zero=>
  right;refine ⟨Yq 0,?_⟩;rw [i9];exact hx
 | succ n ih=>
  by_cases J:x<=a 0
  ·
   right
   exact ⟨0,by simpa only [z8,OE,Set.mem_Icc] using And.intro hx.1 J⟩
  by_cases t:x<=b 0
  ·
   exact Or.inl ⟨0,le_of_lt (lt_of_not_ge J),t⟩
  have O:x∈Icc (b 0) H:=⟨le_of_lt (lt_of_not_ge t),hx.2⟩
  have o:∀i:Fin n,b 0< a i.succ:=λ i=>hs 0 i.succ (by
   change (0:Nat)< i.val+1
   exact acH _)
  have fL:∀i j:Fin n,i< j->b i.succ< a j.succ:=
   λ i j aM=>hs _ _ (Fin.succ_lt_succ_iff.mpr aM)
  rcases ih (hb 0) (λ i=>a i.succ) (λ i=>b i.succ) o
   (λ i=>ai i.succ) (λ i=>hb i.succ) fL O with h | h
  ·
   obtain ⟨i,hi⟩:=h;exact Or.inl ⟨i.succ,hi⟩
  ·
   obtain ⟨j,hj⟩:=h;right
   exact ⟨j.succ,by simpa only [WS,Wi] using hj⟩
end aR.Partition
noncomputable section
open Set
namespace aR.Partition
theorem NA {n:Nat} {L H:Real} (d2:L<=H)
  (a b:Fin (n+1)->Real) (ha:StrictMono a) (ai:∀i,a i< b i)
  (br:∀i,L<=a i/\b i<=H)
  (bg:∀i j,i< j->b i<=a j)
  (aC:∀x∈Icc L H,∃i,x∈Icc (a i) (b i)):
  ∃s:Fin (n+2)->Real,StrictMono s/\s 0=L/\s (Yq (n+1))=H/\
   ∀i,s i.castSucc=a i/\s i.succ=b i:=by
 have O:Monotone b:=by
  intro i j t;rcases lt_or_eq_of_le t with h | h
  ·
   exact (bg i j h).trans (ai j).le
  ·
   subst j;exact le_rfl
 have bj:a 0=L:=by
  obtain ⟨i,hi⟩:=aC L ⟨le_rfl,d2⟩;exact le_antisymm ((ha.monotone (Fin.zero_le i)).trans hi.1) (br 0).1
 have hlast:b (Yq n)=H:=by
  obtain ⟨i,hi⟩:=aC H ⟨d2,le_rfl⟩;exact le_antisymm (br (Yq n)).2 (hi.2.trans (O (Fin.le_last i)))
 have o:∀i:Fin n,b i.castSucc=a i.succ:=by
  intro i;apply le_antisymm (bg _ _ Fin.castSucc_lt_succ)
  by_contra h
  have hg:b i.castSucc< a i.succ:=lt_of_not_ge h
  let x:=(b i.castSucc+a i.succ)/2
  have hx:x∈Icc L H:=by
   constructor<;>dsimp [x]<;>
    linarith [(br i.castSucc).1,ai i.castSucc,ai i.succ,(br i.succ).2]
  obtain ⟨j,hj⟩:=aC x hx
  by_cases J:j<=i.castSucc
  ·
   have ab:=O J
   dsimp [x] at hj;linarith [hj.2]
  ·
   have t:i.succ<=j:=by
    have h':i.castSucc< j:=lt_of_not_ge J
    exact_mod_cast h'
   have ac:=ha.monotone t
   dsimp [x] at hj;linarith [hj.1]
 have hs (i:Fin (n+1)):gapRight H a i.succ=b i:=by
  refine aap ?_ (λ j=>?_) i
  ·
   simpa only [Fin.succ_last,i9] using hlast.symm
  ·
   rw [<-Fin.castSucc_succ,eW];exact (o j).symm
 refine ⟨gapRight H a,?_,?_,i9 H a,λ i=>⟨eW H a i,hs i⟩⟩
 ·
  apply Fin.strictMono_iff_lt_succ.mpr;intro i;rw [eW,hs];exact ai i
 ·
  rw [OE,bj]
theorem E0 {ι:Type*} [Fintype ι] {L H:Real} (d2:L<=H)
  (a b:ι->Real) (ai:∀i,a i< b i)
  (br:∀i,L<=a i/\b i<=H)
  (bg:Pairwise (λ i j=>b i<=a j\/b j<=a i))
  (aC:∀x∈Icc L H,∃i,x∈Icc (a i) (b i)):
  ∃m:Nat,0< m/\∃(s:Fin (m+1)->Real) (e:Fin m ≃ ι),
   StrictMono s/\s 0=L/\s (Yq m)=H/\
   ∀i,s i.castSucc=a (e i)/\s i.succ=b (e i):=by
 classical
 obtain ⟨o,_⟩:=aC L ⟨le_rfl,d2⟩
 have aQ:0< y9 ι:=Fintype.card_pos_iff.mpr ⟨o⟩
 obtain ⟨n,hn⟩:∃n,y9 ι=n+1:=Nat.exists_eq_succ_of_ne_zero aQ.ne'
 obtain ⟨e,he,J⟩:∃e:Fin (n+1)≃ ι,
   StrictMono (λ i=>a (e i))/\∀i j,i< j->b (e i)<=a (e j):=by
  rw [<-hn];exact M4 a b ai bg
 have hc:∀x∈Icc L H,∃i,x∈Icc (a (e i)) (b (e i)):=by
  intro x hx;obtain ⟨i,hi⟩:=aC x hx
  exact ⟨e.symm i,by simpa using hi⟩
 obtain ⟨s,hs,fJ,O,t⟩:=NA d2
  (λ i=>a (e i)) (λ i=>b (e i)) he (λ i=>ai (e i))
  (λ i=>br (e i)) J hc
 exact ⟨n+1,acH _,s,e,hs,fJ,O,t⟩
def extend {m:Nat} (s:Fin (m+1)->Real) (i:Nat):Real:=
 s ⟨min i m,adg (min_le_right _ _)⟩
lemma extend_eq {m:Nat} (s:Fin (m+1)->Real) (i:Fin (m+1)):
  extend s i=s i:=by
 unfold extend
 congr 1;apply abl;exact min_eq_left (Nat.le_of_lt_succ i.isLt)
lemma TU {m:Nat} {s:Fin (m+1)->Real} (hs:Monotone s):
  Monotone (extend s):=by
 intro i j o;apply hs;exact min_le_min_right m o
lemma oK {m:Nat} (s:Fin (m+1)->Real):
  extend s 0=s 0/\extend s m=s (Yq m):=by
 constructor
 ·
  simpa using extend_eq s (0:Fin (m+1))
 ·
  exact extend_eq s (Yq m)
end aR.Partition
noncomputable section
open Set
namespace aR.Partition
theorem lV {ι Y:Type*} [Finite ι] [TopologicalSpace Y]
  {L H:Real} (d2:L<=H) (a b:ι->Real) (f:ι->Real->Y)
  (hc:∀i,ContinuousOn (f i) (Icc (a i) (b i)))
  (aC:∀x∈Icc L H,∃i,x∈Icc (a i) (b i))
  (dJ:∀i j x,x∈Icc (a i) (b i)->x∈Icc (a j) (b j)->f i x=f j x):
  ∃F:Real->Y,ContinuousOn F (Icc L H)/\
   ∀i,EqOn F (f i) (Icc (a i) (b i)):=by
 classical
 obtain ⟨o,_⟩:=aC L ⟨le_rfl,d2⟩
 let F (x:Real):=if h:∃i,x∈Icc (a i) (b i)
  then f (abS h) x else f o x
 have he (i:ι):EqOn F (f i) (Icc (a i) (b i)):=by
  intro x t
  have J:∃i,x∈Icc (a i) (b i):=⟨i,t⟩
  dsimp only [F];rw [dite_eq_left J];exact dJ _ _ x (Y4 J) t
 have O:ContinuousOn F (⋃ i,Icc (a i) (b i)):=
  (locallyFinite_of_finite _).continuousOn_iUnion (λ _=>isClosed_Icc)
   (λ i=>(hc i).congr (he i))
 refine ⟨F,O.mono ?_,he⟩;intro x t;obtain ⟨i,hi⟩:=aC x t;exact Set.mem_iUnion.mpr ⟨i,hi⟩
def reflection {Y:Type*} (σ:Y->Y) (F:Real->Y) (t:Real):Y:=
 if t<=1/2 then F t else σ (F (1-t))
lemma jS {Y:Type*} (σ:Y->Y) (F:Real->Y) {t:Real}
  (ht:t<=1/2):reflection σ F t=F t:=ite_eq_left ht
lemma lC {Y:Type*} (σ:Y->Y) (F:Real->Y)
  (b7:σ (F (1/2))=F (1/2)) {t:Real} (ht:1/2<=t):
  reflection σ F t=σ (F (1-t)):=by
 rcases lt_or_eq_of_le ht with h | h
 ·
  exact ite_eq_right (not_le_of_gt h)
 ·
  rw [<-h,jS σ F le_rfl]
  simpa only [show (1-(1/2):Real)=1/2 by ring] using b7.symm
lemma Bn {Y:Type*} (σ:Y->Y) (F:Real->Y)
  (aI:V6 σ) (b7:σ (F (1/2))=F (1/2)) (t:Real):
  reflection σ F (1-t)=σ (reflection σ F t):=by
 rcases lt_trichotomy t (1/2) with h | h | h
 ·
  rw [jS σ F h.le,lC σ F b7 (by linarith)]
  congr 2;ring
 ·
  subst t
  rw [show (1-(1/2):Real)=1/2 by ring,jS σ F le_rfl]
  exact b7.symm
 ·
  rw [lC σ F b7 h.le,jS σ F (by linarith),aI]
lemma Fp {Y:Type*} (σ:Y->Y) (F:Real->Y) (Q:Y->Prop)
  (aI:∀y,Q y->Q (σ y)) (hF:∀t∈Icc 0 (1/2),Q (F t))
  {t:Real} (ht:t∈Icc 0 1):Q (reflection σ F t):=by
 unfold reflection
 split_ifs with h
 ·
  exact hF t ⟨ht.1,h⟩
 ·
  exact aI _ (hF (1-t) ⟨by linarith [ht.2],by linarith⟩)
def vP {Y:Type*} [TopologicalSpace Y] (F:Real->Y)
  (hc:ContinuousOn F (Icc 0 1)) (he:F 0=F 1):C(UnitAddCircle,Y) where
 toFun:=AddCircle.liftIco 1 0 F
 continuous_toFun:=AddCircle.liftIco_zero_continuous he hc
lemma w7 {Y:Type*} [TopologicalSpace Y] (F:Real->Y)
  (hc:ContinuousOn F (Icc 0 1)) (he:F 0=F 1) {t:Real} (ht:t∈Icc 0 1):
  vP F hc he (t:UnitAddCircle)=F t:=by
 by_cases o:t=1
 ·
  subst t;change AddCircle.liftIco (1:Real) 0 F (1:Real)=F 1
  rw [show ((1:Real):UnitAddCircle)=((0:Real):UnitAddCircle) by simp]
  rw [adq (by norm_num:(0:Real)∈Ico 0 1)]
  exact he
 ·
  exact adq ⟨ht.1,lt_of_le_of_ne ht.2 o⟩
end aR.Partition
namespace aR.Quadratic
open Filter MeasureTheory Set
open scoped Topology Interval
noncomputable def kernel (z:Complex) (x:Real):Complex:=
 VT (-z*(x:Complex)^2)
lemma WB (z:Complex) (x:Real):kernel z x=VT (-z*(x:Complex)^2):=by
 unfold kernel
 rfl
lemma jQ (z:Complex):Continuous (kernel z):=by
 unfold kernel
 fun_prop
lemma VA (z:Complex) (x:Real):kernel z (-x)=kernel z x:=by
 simp [kernel]
lemma Xk (z:Complex) (x:Real):
  ‖kernel z x‖=WE (-z.re*x^2):=by
 exact norm_cexp_neg_mul_sq z x
lemma qV {z:Complex} (hz:0<=z.re) (x:Real):
  ‖kernel z x‖<=1:=by
 rw [Xk,Real.exp_le_one_iff];exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (sq_nonneg x)
lemma Qz (z:Complex) (x:Real):
  HasDerivAt (kernel z) (-(2*z)*(x:Complex)*kernel z x) x:=by
 refine ((((hasDerivAt_pow 2 (x:Complex)).const_mul (-z)).cexp).comp_ofReal).congr_deriv ?_;dsimp [kernel];ring
lemma T9 {a b:Real} (ha:0< a) (aj:a<=b):
  (∫ x in a..b,(1:Real)/x^2)=1/a - 1/b:=by
 have o (x:Real) (h:x∈Icc a b):x ≠ 0:=(ha.trans_le h.1).ne'
 have J:ContinuousOn (λ x:Real=>1/x^2) (Icc a b):=
  continuousOn_const.div (continuousOn_id.pow 2) (λ x h=>pow_ne_zero 2 (o x h))
 have t (x:Real) (h:x∈Icc a b):
   HasDerivAt (λ x:Real=> -(1/x)) (1/x^2) x:=by
  simpa only [one_div,neg_neg] using! (hasDerivAt_inv (o x h)).neg
 have h:=Zp aj
  (continuousOn_const.div continuousOn_id o |>.neg)
  (λ x h=>t x (Ioo_subset_Icc_self h)) (J.intervalIntegrable_of_Icc aj)
 convert h using 1;dsimp;ring
lemma LG {z:Complex} (hz:z ≠ 0) {a b:Real}
  (ha:0< a) (aj:a<=b):
  (∫ x in a..b,kernel z x)=
   -(kernel z b/(b:Complex) - kernel z a/(a:Complex)+
    ∫ x in a..b,kernel z x/(x:Complex)^2)/(2*z):=by
 have t (x:Real) (h:x∈Icc a b):(x:Complex)≠ 0:=
  Complex.ofReal_ne_zero.mpr (ha.trans_le h.1).ne'
 have J:ContinuousOn (λ x:Real=>kernel z x/(x:Complex)) (Icc a b):=
  (jQ z).continuousOn.div Complex.continuous_ofReal.continuousOn t
 have o:ContinuousOn (λ x:Real=>kernel z x/(x:Complex)^2) (Icc a b):=
  (jQ z).continuousOn.div
   (Complex.continuous_ofReal.continuousOn.pow 2) (λ x h=>pow_ne_zero _ (t x h))
 have O (x:Real) (h:x∈Icc a b):
   HasDerivAt (λ x:Real=>kernel z x/(x:Complex))
    (-(2*z)*kernel z x - kernel z x/(x:Complex)^2) x:=by
  refine ((Qz z x).div (hasDerivAt_id x).ofReal_comp (t x h)).congr_deriv ?_;dsimp;field_simp [t x h]
 have hi:IntervalIntegrable (kernel z) volume a b:=
  (jQ z).intervalIntegrable a b
 have hj:IntervalIntegrable (λ x:Real=>kernel z x/(x:Complex)^2) volume a b:=
  o.intervalIntegrable_of_Icc aj
 have h:=Zp aj J
  (λ x h=>O x (Ioo_subset_Icc_self h)) ((hi.const_mul (-(2*z))).sub hj)
 rw [abO (hi.const_mul _) hj,
  Xc] at h
 field_simp [hz]
 linear_combination -h
lemma NG {z:Complex} (hz:0<=z.re) (ep:z ≠ 0)
  {a b:Real} (ha:0< a) (aj:a<=b):
  ‖∫ x in a..b,kernel z x‖<=1/(‖z‖*a):=by
 have O:0< b:=ha.trans_le aj
 have o (x:Real) (h:x∈Icc a b):0< x:=ha.trans_le h.1
 have J:ContinuousOn (λ x:Real=>kernel z x/(x:Complex)^2) (Icc a b):=
  (jQ z).continuousOn.div
   (Complex.continuous_ofReal.continuousOn.pow 2)
   (λ x h=>pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (o x h).ne'))
 have t:ContinuousOn (λ x:Real=>1/x^2) (Icc a b):=
  continuousOn_const.div (continuousOn_id.pow 2)
   (λ x h=>pow_ne_zero 2 (o x h).ne')
 have hint:‖∫ x in a..b,kernel z x/(x:Complex)^2‖<=1/a - 1/b:=by
  refine (intervalIntegral.norm_integral_le_integral_norm aj).trans ?_;rw [<-T9 ha aj]
  apply Zl aj
   (J.norm.intervalIntegrable_of_Icc aj) (t.intervalIntegrable_of_Icc aj)
  intro x h;simp only [norm_div,norm_pow,VN,SK,abs_of_pos (o x h)];exact div_le_div_of_nonneg_right (qV hz x) (sq_nonneg x)
 have ag (x:Real) (o:0< x):‖kernel z x/(x:Complex)‖<=1/x:=by
  rw [norm_div,VN,SK,abs_of_pos o];exact div_le_div_of_nonneg_right (qV hz x) o.le
 rw [LG ep ha aj,norm_div,norm_neg,norm_mul,aaG]
 calc
  _<=((1/b+1/a)+(1/a - 1/b))/(2*‖z‖):=by
   apply div_le_div_of_nonneg_right _ (by positivity)
   exact (norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add (ag b O) (ag a ha))) hint)
  _=1/(‖z‖*a):=by
   field_simp;ring
noncomputable def dH:Complex:=
 (RJ/(-Ro))^(1/2:Complex)
lemma A8 {r a:Real} (hr:0< r) (ha:0< a):
  ‖(RJ/((r:Complex) - Ro))^(1/2:Complex)/2 -
    ∫ x in 0..a,kernel ((r:Complex) - Ro) x‖<=1/a:=by
 let z:Complex:=(r:Complex) - Ro
 have o:0< z.re:=by simpa [z] using hr
 have J:z ≠ 0:=λ h=>by simp [h] at o
 have bA:1<=‖z‖:=by simpa [z] using Complex.abs_im_le_norm z
 have hi:Integrable (kernel z):=integrable_cexp_neg_mul_sq o
 have ht:‖∫ x in Ioi a,kernel z x‖<=1/a:=by
  apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi a hi.integrableOn
   (tendsto_id:Tendsto (λ b:Real=>b) atTop atTop)).norm
  filter_upwards [eventually_ge_atTop a] with b aj
  exact (NG o.le J ha aj).trans
   (div_le_div_of_nonneg_left zero_le_one ha (by nlinarith))
 have t:=intervalIntegral.integral_interval_add_Ioi
  (a:=(0:Real)) (b:=a) hi.integrableOn hi.integrableOn
 have O:(∫ x in Ioi (0:Real),kernel z x)=(RJ/z)^(1/2:Complex)/2:=
  integral_gaussian_complex_Ioi o
 rw [O] at t
 have bq:(RJ/z)^(1/2:Complex)/2 - ∫ x in 0..a,kernel z x=
   ∫ x in Ioi a,kernel z x:=by linear_combination -t
 change ‖(RJ/z)^(1/2:Complex)/2 - ∫ x in 0..a,kernel z x‖<=1/a;rw [bq];exact ht
lemma BK {a:Real} (ha:0< a):
    ‖dH/2 - ∫ x in 0..a,kernel (-Ro) x‖<=1/a:=by
  have o:(RJ:Complex)/(-Ro)∈Complex.slitPlane:=by
    apply Or.inr
    simp [div_neg,Complex.div_I,Real.pi_ne_zero]
  have hp:ContinuousAt
      (λ r:Real=>(RJ:Complex)/((r:Complex) - Ro)) 0:=
    continuousAt_const.div
      (Complex.continuous_ofReal.continuousAt.sub continuousAt_const) (by simp)
  have t:ContinuousAt
      (λ r:Real=>((RJ:Complex)/((r:Complex) - Ro))^(1/2:Complex)/2) 0:=by
    exact (Filter.Tendsto.cpow hp tendsto_const_nhds (by simpa using o)).div_const 2
  have hi:Continuous (λ r:Real=>∫ x in 0..a,kernel ((r:Complex)-Ro) x):=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=λ (r:Real) (x:Real)=>kernel ((r:Complex)-Ro) x)
      (by change Continuous (λ p:Real × Real=>kernel ((p.1:Complex)-Ro) p.2)
          unfold kernel; fun_prop) 0 a
  have J:=(t.sub hi.continuousAt).norm.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:Real)))
  have ag:∀ᶠ r:Real in 𝓝[>] (0:Real),
      ‖(RJ/((r:Complex)-Ro))^(1/2:Complex)/2 -
          ∫ x in 0..a,kernel ((r:Complex)-Ro) x‖<=1/a:=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact A8 hr ha
  simpa [dH] using le_of_tendsto J ag
lemma CH (z:Complex) (a:Real):
  (∫ x in -a..a,kernel z x)=2*∫ x in 0..a,kernel z x:=by
 have hi:∀u v:Real,IntervalIntegrable (kernel z) volume u v:=
  λ u v=>(jQ z).intervalIntegrable u v
 have o:=S9 (hi (-a) 0) (hi 0 a)
 have he:(∫ x in -a..0,kernel z x)=∫ x in 0..a,kernel z x:=by
  simpa only [VA,neg_zero,neg_neg] using
   (acw (f:=kernel z) (a:= -a) (b:=0))
 rw [he] at o
 linear_combination -o
lemma EU {a:Real} (ha:0< a):
  ‖dH - ∫ x in -a..a,kernel (-Ro) x‖<=2/a:=by
 rw [CH]
 have he:dH - 2*∫ x in 0..a,kernel (-Ro) x=
   2*(dH/2 - ∫ x in 0..a,kernel (-Ro) x):=by ring
 rw [he,norm_mul,aaG]
 have h:=mul_le_mul_of_nonneg_left (BK ha) (show (0:Real)<=2 by norm_num)
 simpa only [mul_one_div] using h
lemma BL:
  dH=(xG RJ:Complex)*
   VT (((RJ/4:Real):Complex)*Ro):=by
 simp only [dH,div_neg,Complex.div_I,neg_neg]
 rw [Complex.cpow_def_of_ne_zero
  (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero),
  Complex.log_ofReal_mul ZQ Complex.I_ne_zero,Complex.log_I]
 have he:((Xf RJ:Complex)+(RJ:Complex)/2*Ro)*(1/2:Complex)=
   ((Xf RJ*(1/2):Real):Complex)+((RJ/4:Real):Complex)*Ro:=by
  push_cast;ring
 rw [he,ZW,<-Complex.ofReal_exp,
  aaR,Real.rpow_def_of_pos ZQ]
lemma wX:‖dH‖=xG RJ:=by
 rw [BL,norm_mul,VN,SK,
  abs_of_nonneg (XE _),aa2]
 simp
lemma nP {a:Real} (ha:0<=a):
  ‖∫ x in 0..a,kernel (-Ro) x‖<=2:=by
 by_cases t:a<=1
 ·
  have h:‖∫ x in 0..a,kernel (-Ro) x‖<=1* |a-0| :=
   Xb
    (λ x _=>qV (by simp) x)
  have O:‖∫ x in 0..a,kernel (-Ro) x‖<=a:=by
   simpa only [sub_zero,abs_of_nonneg ha,one_mul] using h
  linarith
 ·
  have J:0< a:=lt_trans zero_lt_one (lt_of_not_ge t)
  have o:xG RJ<=2:=by
   nlinarith [YO Real.pi_pos.le,XE RJ,Real.pi_le_four]
  have gS:1/a<=1:=by
   rw [div_le_one J];exact (lt_of_not_ge t).le
  have he:(∫ x in 0..a,kernel (-Ro) x)=dH/2 -
    (dH/2 - ∫ x in 0..a,kernel (-Ro) x):=by ring
  calc
   _=‖dH/2 -
     (dH/2 - ∫ x in 0..a,kernel (-Ro) x)‖:=congrArg norm he
   _<=‖dH/2‖+
     ‖dH/2 - ∫ x in 0..a,kernel (-Ro) x‖:=norm_sub_le _ _
   _<=xG RJ/2+1/a:=by
    rw [norm_div,wX,aaG];exact add_le_add le_rfl (BK J)
   _<=2:=by linarith
lemma k6 (a:Real):
  ‖∫ x in 0..a,kernel (-Ro) x‖<=2:=by
 rcases le_total 0 a with ha | ha
 ·
  exact nP ha
 ·
  have he:(∫ x in 0..a,kernel (-Ro) x)=
    -(∫ x in 0..-a,kernel (-Ro) x):=by
   calc
    _=∫ x in -a..0,kernel (-Ro) x:=by
     simpa only [VA,neg_zero] using
      (acw (f:=kernel (-Ro)) (a:=0) (b:=a))
    _=_:=intervalIntegral.integral_symm _ _
  rw [he,norm_neg];exact nP (neg_nonneg.mpr ha)
lemma wC (a b:Real):
  ‖∫ x in a..b,kernel (-Ro) x‖<=4:=by
 have hi (u v:Real):IntervalIntegrable (kernel (-Ro)) volume u v:=
  (jQ _).intervalIntegrable u v
 have o:=S9 (hi 0 a) (hi a b)
 have he:(∫ x in a..b,kernel (-Ro) x)=
   (∫ x in 0..b,kernel (-Ro) x) - ∫ x in 0..a,kernel (-Ro) x:=by
  linear_combination o
 rw [he]
 exact (norm_sub_le _ _).trans
  (by linarith [k6 a,k6 b])
lemma H7 {c:Real} (hc:c ≠ 0) (d a b:Real):
  ‖∫ x in a..b,kernel (-Ro) (c*x+d)‖<=4/ |c| :=by
 rw [intervalIntegral.integral_comp_mul_add (f:=kernel (-Ro)) hc d,
  norm_smul,SK,abs_inv]
 have h:=mul_le_mul_of_nonneg_left
  (wC (c*a+d) (c*b+d)) (inv_nonneg.mpr (abs_nonneg c))
 simpa only [div_eq_mul_inv,mul_comm] using h
end aR.Quadratic
open MeasureTheory Set
open scoped Interval Topology
namespace aR.aP
theorem y7 {a b:Real} (aj:a<=b)
  {F F':Real->Complex}
  (hF:∀t∈Icc a b,HasDerivWithinAt F (F' t) (Icc a b) t)
  (ix:ContinuousOn F' (Icc a b)):
  (∫ t in a..b,F' t)=F b - F a:=by
 apply Zp aj
 ·
  exact λ t o=>(hF t o).continuousWithinAt
 ·
  intro t o;exact (hF t (Ioo_subset_Icc_self o)).hasDerivAt (Icc_mem_nhds o.1 o.2)
 ·
  exact ix.intervalIntegrable_of_Icc aj
theorem jB {a b:Real} (aj:a<=b)
  {F F':Real->Real}
  (hF:∀t∈Icc a b,HasDerivWithinAt F (F' t) (Icc a b) t)
  (ix:ContinuousOn F' (Icc a b)):
  (∫ t in a..b,F' t)=F b - F a:=by
 apply Zp aj
 ·
  exact λ t o=>(hF t o).continuousWithinAt
 ·
  intro t o;exact (hF t (Ioo_subset_Icc_self o)).hasDerivAt (Icc_mem_nhds o.1 o.2)
 ·
  exact ix.intervalIntegrable_of_Icc aj
theorem n9 {a b Q:Real} (aj:a<=b)
  {q q':Real->Real}
  (hq:∀t∈Icc a b,HasDerivWithinAt q (q' t) (Icc a b) t)
  (c5:ContinuousOn q' (Icc a b))
  (ag:∀t∈Icc a b, |q t| <=Q)
  (bc:(∀t∈Icc a b,0<=q' t)\/(∀t∈Icc a b,q' t<=0)):
  (∫ t in a..b, |q' t|)<=2*Q:=by
 have h:=jB aj hq c5
 have O:=abs_le.mp (ag a ⟨le_rfl,aj⟩)
 have hb:=abs_le.mp (ag b ⟨aj,le_rfl⟩)
 rcases bc with aQ | aS
 ·
  have J:(∫ t in a..b, |q' t|)=∫ t in a..b,q' t:=by
   apply Km;intro t o;rw [uIcc_of_le aj] at o;exact abs_of_nonneg (aQ t o)
  rw [J,h];linarith
 ·
  have J:(∫ t in a..b, |q' t|)=∫ t in a..b, -q' t:=by
   apply Km;intro t o;rw [uIcc_of_le aj] at o;exact abs_of_nonpos (aS t o)
  rw [J,intervalIntegral.integral_neg,h];linarith
theorem jq {a b:Real} (aj:a<=b)
  {f f' E:Real->Complex} {v q q':Real->Real}
  (hf:∀t∈Icc a b,HasDerivWithinAt f (f' t) (Icc a b) t)
  (cm:ContinuousOn f' (Icc a b))
  (hE:∀t∈Icc a b,
   HasDerivWithinAt E (Ro*(v t:Complex)*E t) (Icc a b) t)
  (hq:∀t∈Icc a b,HasDerivWithinAt q (q' t) (Icc a b) t)
  (c5:ContinuousOn q' (Icc a b))
  (bI:∀t∈Icc a b,v t*q t=1):
  Ro*(∫ t in a..b,f t*E t)=
   f b*E b*(q b:Complex) - f a*E a*(q a:Complex) -
    ∫ t in a..b,E t*(f' t*(q t:Complex)+f t*(q' t:Complex)):=by
 have J:ContinuousOn f (Icc a b):=λ t o=>(hf t o).continuousWithinAt
 have O:ContinuousOn E (Icc a b):=λ t o=>(hE t o).continuousWithinAt
 have ex:ContinuousOn q (Icc a b):=λ t o=>(hq t o).continuousWithinAt
 have gz:ContinuousOn (λ t=>(q t:Complex)) (Icc a b):=
  Complex.continuous_ofReal.comp_continuousOn ex
 have gE:ContinuousOn (λ t=>(q' t:Complex)) (Icc a b):=
  Complex.continuous_ofReal.comp_continuousOn c5
 have cc:∀t∈Icc a b,
   HasDerivWithinAt (λ t=>f t*E t*(q t:Complex))
    (Ro*(f t*E t)+
     E t*(f' t*(q t:Complex)+f t*(q' t:Complex))) (Icc a b) t:=by
  intro t o
  have bq:(v t:Complex)*(q t:Complex)=1:=by exact_mod_cast bI t o
  refine (((hf t o).mul (hE t o)).mul (hq t o).ofReal_comp).congr_deriv ?_
  calc
   _=Ro*(f t*E t)*((v t:Complex)*(q t:Complex))+
     E t*(f' t*(q t:Complex)+f t*(q' t:Complex)):=by
      simp only [Pi.mul_apply];ring
   _=_:=by rw [bq,mul_one]
 have c2:IntervalIntegrable (λ t=>f t*E t) volume a b:=
  (J.mul O).intervalIntegrable_of_Icc aj
 have ce:IntervalIntegrable
   (λ t=>E t*(f' t*(q t:Complex)+f t*(q' t:Complex))) volume a b:=
  (O.mul ((cm.mul gz).add (J.mul gE))).intervalIntegrable_of_Icc aj
 have ew:=y7 aj cc
  ((continuousOn_const.mul (J.mul O)).add
   (O.mul ((cm.mul gz).add (J.mul gE))))
 rw [Yy (c2.const_mul _) ce,
  Xc] at ew
 linear_combination ew
theorem rO {a b M Q:Real} (aj:a<=b)
  (hM:0<=M) (_hQ:0<=Q)
  {f f' E:Real->Complex} {v q q':Real->Real}
  (hf:∀t∈Icc a b,HasDerivWithinAt f (f' t) (Icc a b) t)
  (cm:ContinuousOn f' (Icc a b))
  (hE:∀t∈Icc a b,
   HasDerivWithinAt E (Ro*(v t:Complex)*E t) (Icc a b) t)
  (hq:∀t∈Icc a b,HasDerivWithinAt q (q' t) (Icc a b) t)
  (c5:ContinuousOn q' (Icc a b))
  (bI:∀t∈Icc a b,v t*q t=1)
  (bH:∀t∈Icc a b,‖f t‖<=M)
  (cF:∀t∈Icc a b,‖E t‖=1)
  (dc:∀t∈Icc a b, |q t| <=Q)
  (bc:(∀t∈Icc a b,0<=q' t)\/(∀t∈Icc a b,q' t<=0)):
  ‖∫ t in a..b,f t*E t‖<=
   Q*(4*M+∫ t in a..b,‖f' t‖):=by
 have o:=jq aj hf cm hE hq c5 bI
 have bf:=n9 aj hq c5 dc bc
 have ds:‖∫ t in a..b,E t*(f' t*(q t:Complex)+f t*(q' t:Complex))‖<=
   Q*(∫ t in a..b,‖f' t‖)+M*∫ t in a..b, |q' t| :=by
  calc
   _<=∫ t in a..b,Q*‖f' t‖+M* |q' t| :=by
    apply qH aj
    ·
     filter_upwards [] with t ht
     have O:t∈Icc a b:=Ioc_subset_Icc_self ht
     rw [norm_mul,cF t O,one_mul]
     calc
      _<=‖f' t*(q t:Complex)‖+‖f t*(q' t:Complex)‖:=norm_add_le _ _
      _=‖f' t‖* |q t| +‖f t‖* |q' t| :=by
       simp only [norm_mul,VN,SK]
      _<=Q*‖f' t‖+M* |q' t| :=by
       rw [mul_comm Q]
       exact add_le_add (mul_le_mul_of_nonneg_left (dc t O) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (bH t O) (abs_nonneg _))
    ·
     exact (((continuousOn_const.mul cm.norm).add
      (continuousOn_const.mul c5.abs)).intervalIntegrable_of_Icc aj)
   _=_:=by
    have aa:IntervalIntegrable (λ t=>Q*‖f' t‖) volume a b:=
     (continuousOn_const.mul cm.norm).intervalIntegrable_of_Icc aj
    have J:IntervalIntegrable (λ t=>M* |q' t|) volume a b:=
     (continuousOn_const.mul c5.abs).intervalIntegrable_of_Icc aj
    rw [Yy aa J,
     Xc,Xc]
 have cr (t:Real) (ht:t∈Icc a b):‖f t*E t*(q t:Complex)‖<=M*Q:=by
  rw [norm_mul,norm_mul,cF t ht,mul_one,VN,SK];exact mul_le_mul (bH t ht) (dc t ht) (abs_nonneg _) hM
 calc
  _=‖Ro*(∫ t in a..b,f t*E t)‖:=by rw [norm_mul,ab7,one_mul]
  _=_:=congrArg norm o
  _<=‖f b*E b*(q b:Complex) - f a*E a*(q a:Complex)‖+
    ‖∫ t in a..b,E t*(f' t*(q t:Complex)+f t*(q' t:Complex))‖:=norm_sub_le _ _
  _<=(M*Q+M*Q)+
    (Q*(∫ t in a..b,‖f' t‖)+M*∫ t in a..b, |q' t|):=by
   exact add_le_add ((norm_sub_le _ _).trans
    (add_le_add (cr b ⟨aj,le_rfl⟩) (cr a ⟨le_rfl,aj⟩))) ds
  _<=Q*(4*M+∫ t in a..b,‖f' t‖):=by
   nlinarith [mul_le_mul_of_nonneg_left bf hM]
theorem lU {a b M d:Real} (aj:a<=b)
  (hM:0<=M) (hd:0< d)
  {f f' E:Real->Complex} {v v':Real->Real}
  (hf:∀t∈Icc a b,HasDerivWithinAt f (f' t) (Icc a b) t)
  (cm:ContinuousOn f' (Icc a b))
  (hE:∀t∈Icc a b,
   HasDerivWithinAt E (Ro*(v t:Complex)*E t) (Icc a b) t)
  (hv:∀t∈Icc a b,HasDerivWithinAt v (v' t) (Icc a b) t)
  (iq:ContinuousOn v' (Icc a b))
  (bH:∀t∈Icc a b,‖f t‖<=M)
  (cF:∀t∈Icc a b,‖E t‖=1)
  (cG:∀t∈Icc a b,d<= |v t|)
  (bc:(∀t∈Icc a b,0<=v' t)\/(∀t∈Icc a b,v' t<=0)):
  ‖∫ t in a..b,f t*E t‖<=
   (4*M+∫ t in a..b,‖f' t‖)/d:=by
 have J (t:Real) (o:t∈Icc a b):v t ≠ 0:=
  abs_pos.mp (hd.trans_le (cG t o))
 have io:ContinuousOn v (Icc a b):=λ t o=>(hv t o).continuousWithinAt
 have hq:∀t∈Icc a b,
   HasDerivWithinAt (λ t=>(v t)⁻¹) (-v' t/(v t)^2) (Icc a b) t:=
  λ t o=>(hv t o).inv (J t o)
 have c5:ContinuousOn (λ t=> -v' t/(v t)^2) (Icc a b):=
  iq.neg.div (io.pow 2) (λ t o=>pow_ne_zero _ (J t o))
 have O (t:Real) (o:t∈Icc a b): |(v t)⁻¹| <=1/d:=by
  rw [abs_inv,<-one_div];exact one_div_le_one_div_of_le hd (cG t o)
 have aa:(∀t∈Icc a b,0<= -v' t/(v t)^2)\/
   (∀t∈Icc a b, -v' t/(v t)^2<=0):=by
  rcases bc with hp | hn
  ·
   right
   exact λ t o=>div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hp t o)) (sq_nonneg _)
  ·
   left
   exact λ t o=>div_nonneg (neg_nonneg.mpr (hn t o)) (sq_nonneg _)
 have h:=rO aj hM (le_of_lt (one_div_pos.mpr hd))
  hf cm hE hq c5 (λ t o=>mul_inv_cancel₀ (J t o)) bH cF O aa
 simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one] using h
theorem UN {a b K:Real} (aj:a<=b) (_hK:0<=K)
  {f f' E F:Real->Complex}
  (hf:∀t∈Icc a b,HasDerivWithinAt f (f' t) (Icc a b) t)
  (cm:ContinuousOn f' (Icc a b))
  (hF:∀t∈Icc a b,HasDerivWithinAt F (E t) (Icc a b) t)
  (hE:ContinuousOn E (Icc a b))
  (hFa:F a=0) (i0:∀t∈Icc a b,‖F t‖<=K):
  ‖∫ t in a..b,f t*E t‖<=K*(‖f b‖+∫ t in a..b,‖f' t‖):=by
 have c3:ContinuousOn f (Icc a b):=λ t o=>(hf t o).continuousWithinAt
 have J:ContinuousOn F (Icc a b):=λ t o=>(hF t o).continuousWithinAt
 have be:∀t∈Icc a b,
   HasDerivWithinAt (λ t=>f t*F t)
    (f' t*F t+f t*E t) (Icc a b) t:=λ t o=>(hf t o).mul (hF t o)
 have h1:IntervalIntegrable (λ t=>f' t*F t) volume a b:=
  (cm.mul J).intervalIntegrable_of_Icc aj
 have h2:IntervalIntegrable (λ t=>f t*E t) volume a b:=
  (c3.mul hE).intervalIntegrable_of_Icc aj
 have O:=y7 aj be ((cm.mul J).add (c3.mul hE))
 rw [Yy h1 h2,hFa,mul_zero,sub_zero] at O
 have ds:‖∫ t in a..b,f' t*F t‖<=K*∫ t in a..b,‖f' t‖:=by
  calc
   _<=∫ t in a..b,K*‖f' t‖:=by
    apply qH aj
    ·
     filter_upwards [] with t o
     rw [norm_mul,mul_comm K];exact mul_le_mul_of_nonneg_left (i0 t (Ioc_subset_Icc_self o)) (norm_nonneg _)
    ·
     exact (continuousOn_const.mul cm.norm).intervalIntegrable_of_Icc aj
   _=_:=Xc _ _
 have bq:(∫ t in a..b,f t*E t)=f b*F b - ∫ t in a..b,f' t*F t:=by
  linear_combination O
 rw [bq]
 calc
  _<=‖f b*F b‖+‖∫ t in a..b,f' t*F t‖:=norm_sub_le _ _
  _<=‖f b‖*K+K*∫ t in a..b,‖f' t‖:=by
   rw [norm_mul];exact add_le_add (mul_le_mul_of_nonneg_left (i0 b ⟨aj,le_rfl⟩) (norm_nonneg _)) ds
  _=_:=by ring
noncomputable def phase (x:Real):Complex:=VT (Ro*(x:Complex))
theorem phase_eq (x:Real):phase x=VT (Ro*(x:Complex)):=by
 unfold phase
 rfl
theorem q6 (x:Real):‖phase x‖=1:=by
 rw [phase,aa2];simp
theorem GZ {a b t:Real} {φ v:Real->Real}
  (b3:HasDerivWithinAt φ (v t) (Icc a b) t):
  HasDerivWithinAt (λ t=>phase (φ t))
   (Ro*(v t:Complex)*phase (φ t)) (Icc a b) t:=by
 have h:=(b3.ofReal_comp.const_mul Ro).cexp
 exact h.congr_deriv (by dsimp [phase]; ring)
theorem G7 (x y:Real):‖phase x - phase y‖<= |x-y| :=by
 have o:phase x - phase y=phase y*(phase (x-y) - 1):=by
  have t:phase y*phase (x-y)=phase x:=by
   rw [phase,phase,<-ZW];congr 1;push_cast;ring
  rw [mul_sub,t,mul_one]
 rw [o,norm_mul,q6,one_mul]
 simpa only [phase,SK] using
  (ac0 (x:=x-y))
theorem x7 {a b M d:Real} (aj:a<=b)
  (hM:0<=M) (hd:0< d)
  {f f':Real->Complex} {φ v v':Real->Real}
  (hf:∀t∈Icc a b,HasDerivWithinAt f (f' t) (Icc a b) t)
  (cm:ContinuousOn f' (Icc a b))
  (b3:∀t∈Icc a b,HasDerivWithinAt φ (v t) (Icc a b) t)
  (hv:∀t∈Icc a b,HasDerivWithinAt v (v' t) (Icc a b) t)
  (iq:ContinuousOn v' (Icc a b))
  (bH:∀t∈Icc a b,‖f t‖<=M)
  (cG:∀t∈Icc a b,d<= |v t|)
  (bc:(∀t∈Icc a b,0<=v' t)\/(∀t∈Icc a b,v' t<=0)):
  ‖∫ t in a..b,f t*phase (φ t)‖<=
   (4*M+∫ t in a..b,‖f' t‖)/d:=
 lU aj hM hd hf cm
  (λ t ht=>GZ (b3 t ht)) hv iq bH
  (λ t _=>q6 (φ t)) cG bc
theorem continuous_phase:Continuous phase:=
 Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
theorem JX (z w:Complex) (x y:Real):
  ‖z*phase x - w*phase y‖<=‖z-w‖+‖w‖* |x-y| :=by
 have o:z*phase x - w*phase y=
   (z-w)*phase x+w*(phase x - phase y):=by ring
 rw [o]
 calc
  _<=‖(z-w)*phase x‖+‖w*(phase x - phase y)‖:=norm_add_le _ _
  _=‖z-w‖+‖w‖*‖phase x - phase y‖:=by rw [norm_mul,norm_mul,q6,mul_one]
  _<=_:=add_le_add le_rfl (mul_le_mul_of_nonneg_left (G7 x y)
   (norm_nonneg w))
theorem Cz {c r L K N:Real}
  (hr:0<=r) (hL:0<=L) (hK:0<=K) (hN:0<=N)
  {f:Real->Complex} {φ ψ:Real->Real} {z:Complex}
  (hf:ContinuousOn f (Icc (c-r) (c+r)))
  (b3:ContinuousOn φ (Icc (c-r) (c+r)))
  (ik:ContinuousOn ψ (Icc (c-r) (c+r)))
  (cA:∀t∈Icc (c-r) (c+r),‖f t-z‖<=L* |t-c|)
  (fc:∀t∈Icc (c-r) (c+r), |φ t-ψ t| <=K* |t-c|^3):
  ‖(∫ t in (c-r)..(c+r),f t*phase (N*φ t)) -
   z*∫ t in (c-r)..(c+r),phase (N*ψ t)‖<=
    2*L*r^2+2*‖z‖*N*K*r^4:=by
 have aj:c-r<=c+r:=by linarith
 have ab:ContinuousOn (λ t=>phase (N*φ t)) (Icc (c-r) (c+r)):=
  continuous_phase.comp_continuousOn (continuousOn_const.mul b3)
 have J:ContinuousOn (λ t=>phase (N*ψ t)) (Icc (c-r) (c+r)):=
  continuous_phase.comp_continuousOn (continuousOn_const.mul ik)
 have aa:IntervalIntegrable (λ t=>f t*phase (N*φ t)) volume (c-r) (c+r):=
  (hf.mul ab).intervalIntegrable_of_Icc aj
 have O:IntervalIntegrable (λ t=>z*phase (N*ψ t)) volume (c-r) (c+r):=
  (continuousOn_const.mul J).intervalIntegrable_of_Icc aj
 rw [<-Xc,
  <-abO aa O]
 have aU (t:Real) (o:t∈Icc (c-r) (c+r)):
   ‖f t*phase (N*φ t) - z*phase (N*ψ t)‖<=
    L*r+‖z‖*(N*(K*r^3)):=by
  have fn: |t-c| <=r:=abs_le.mpr ⟨by linarith [o.1],by linarith [o.2]⟩
  have dB: |t-c|^3<=r^3:=pow_le_pow_left₀ (abs_nonneg _) fn 3
  have aL: |N*φ t - N*ψ t| <=N*(K*r^3):=by
   rw [<-mul_sub,abs_mul,abs_of_nonneg hN]
   exact mul_le_mul_of_nonneg_left
    ((fc t o).trans (mul_le_mul_of_nonneg_left dB hK)) hN
  exact (JX (f t) z (N*φ t) (N*ψ t)).trans
   (add_le_add ((cA t o).trans (mul_le_mul_of_nonneg_left fn hL))
    (mul_le_mul_of_nonneg_left aL (norm_nonneg z)))
 calc
  _<=(L*r+‖z‖*(N*(K*r^3)))* |(c+r)-(c-r)| :=by
   apply Xb;intro t o;apply aU t;exact (uIcc_of_le aj)▸ uIoc_subset_uIcc o
  _=2*L*r^2+2*‖z‖*N*K*r^4:=by
   rw [abs_of_nonneg (by linarith:0<=(c+r)-(c-r))]
   ring
end aR.aP
namespace aR.Quadratic
open MeasureTheory Set
open scoped Interval Topology ComplexConjugate
noncomputable def wave (A B C t:Real):Complex:=
 VT (Ro*((A*t^2+B*t+C:Real):Complex))
lemma wave_eq (A B C t:Real):wave A B C t=
  VT (Ro*((A*t^2+B*t+C:Real):Complex)):=by
 unfold wave
 rfl
lemma continuous_wave (A B C:Real):Continuous (wave A B C):=by
 unfold wave
 fun_prop
lemma norm_wave (A B C t:Real):‖wave A B C t‖=1:=by
 rw [wave,aa2]
 simp only [acX,Complex.I_re,Complex.I_im,aci,
  acj,zero_mul,one_mul,sub_self,Real.exp_zero]
lemma Yv (A B C t:Real):
  wave (-A) (-B) (-C) t=conj (wave A B C t):=by
 rw [wave,wave,<-abI];congr 1;simp only [map_mul,acY,YU];push_cast;ring
lemma l7 {A:Real} (hA:0< A) (B C a b:Real):
  ‖∫ t in a..b,wave A B C t‖<=4/xG A:=by
 let s:=xG A
 let d:=B/(2*s)
 let q:=C-d^2
 have o:0< s:=Real.sqrt_pos.mpr hA
 have O:s^2=A:=YO hA.le
 have hd:2*s*d=B:=by dsimp [d]; field_simp
 have ck (t:Real):A*t^2+B*t+C=q+(s*t+d)^2:=by
  symm
  calc
   _=s^2*t^2+(2*s*d)*t+C:=by dsimp [q]; ring
   _=_:=by rw [O,hd]
 have he (t:Real):wave A B C t=
   VT (Ro*(q:Complex))*kernel (-Ro) (s*t+d):=by
  rw [wave,ck];rw [WB];simp only [acD,Complex.ofReal_pow,mul_add,ZW,neg_neg]
 have bq:(∫ t in a..b,wave A B C t)=
   VT (Ro*(q:Complex))*
    ∫ t in a..b,kernel (-Ro) (s*t+d):=by
  simp_rw [he];exact Xc _ _
 have J:‖VT (Ro*(q:Complex))‖=1:=by
  rw [aa2];simp
 rw [bq,norm_mul,J,one_mul];simpa only [abs_of_pos o] using H7 o.ne' d a b
lemma J4 {A:Real} (hA:A ≠ 0) (B C a b:Real):
  ‖∫ t in a..b,wave A B C t‖<=4/xG |A| :=by
 rcases lt_or_gt_of_ne hA with aS | aQ
 ·
  have h:=l7 (neg_pos.mpr aS) (-B) (-C) a b
  have he:(∫ t in a..b,wave (-A) (-B) (-C) t)=
    conj (∫ t in a..b,wave A B C t):=by
   simp_rw [Yv];exact aaU
  rw [he,aag] at h;simpa only [abs_of_neg aS] using h
 ·
  simpa only [abs_of_pos aQ] using l7 aQ B C a b
theorem oW {A a b:Real} (hA:A ≠ 0) (aj:a<=b)
  (B C:Real) {f f':Real->Complex}
  (hf:∀t∈Icc a b,HasDerivWithinAt f (f' t) (Icc a b) t)
  (cm:ContinuousOn f' (Icc a b)):
  ‖∫ t in a..b,f t*wave A B C t‖<=
   (4/xG |A|)*(‖f b‖+∫ t in a..b,‖f' t‖):=by
 apply aR.aP.UN aj (by positivity)
  hf cm (F:=λ t=>∫ x in a..t,wave A B C x)
 ·
  intro t _;exact ((continuous_wave A B C).integral_hasStrictDerivAt a t).hasDerivAt.hasDerivWithinAt
 ·
  exact (continuous_wave A B C).continuousOn
 ·
  simp
 ·
  intro t _;exact J4 hA B C a t
end aR.Quadratic
namespace aR.Quadratic
open MeasureTheory Set
open scoped Interval Topology ComplexConjugate
noncomputable def centered (A c q t:Real):Complex:=
 wave (A/2) (-A*c) (q+A*c^2/2) t
lemma q9 (A c q t:Real):centered A c q t=
  VT (Ro*((q+A*(t-c)^2/2:Real):Complex)):=by
 unfold centered
 rw [wave_eq];congr 1;push_cast;ring
lemma pJ (A c q:Real):Continuous (centered A c q):=by
 unfold centered
 exact continuous_wave _ _ _
lemma Ov (A c q t:Real):‖centered A c q t‖=1:=by
 unfold centered
 exact norm_wave _ _ _ _
lemma W7 (A c q t:Real):
  centered (-A) c (-q) t=conj (centered A c q t):=by
 rw [q9,q9,<-abI];congr 1;simp only [map_mul,acY,YU];push_cast;ring
noncomputable def cE (A:Real):Complex:=
 (xG (|A|/2))⁻¹ • (if 0< A then dH else conj dH)
lemma F5 {A:Real} (hA:0< A):
  cE A=(xG (A/2))⁻¹ • dH:=by
 simp [cE,hA,abs_of_pos hA]
lemma F6 {A:Real} (hA:A< 0):
  cE A=conj (cE (-A)):=by
 simp [cE,hA.not_gt,neg_pos.mpr hA,abs_neg]
lemma Qt (A:Real):
  ‖cE A‖=xG RJ/xG (|A|/2):=by
 unfold cE
 rw [norm_smul,SK,abs_inv,abs_of_nonneg (XE _)]
 split_ifs<;>simp only [aag,wX,div_eq_mul_inv,mul_comm]
lemma l9 {A r:Real} (hA:0< A) (hr:0< r)
  (c q:Real):
  ‖(∫ t in (c-r)..(c+r),centered A c q t) -
    VT (Ro*(q:Complex))*cE A‖<=4/(A*r):=by
 let s:=xG (A/2)
 have o:0< s:=Real.sqrt_pos.mpr (by positivity)
 have bS:s^2=A/2:=YO (by positivity)
 have he (t:Real):centered A c q t=
   VT (Ro*(q:Complex))*kernel (-Ro) (s*(t-c)):=by
  have ck:A*(t-c)^2/2=(s*(t-c))^2:=by
   rw [mul_pow,bS];ring
  rw [q9,ck,WB];simp only [acD,Complex.ofReal_pow,mul_add,ZW,neg_neg]
 have hi:(∫ t in (c-r)..(c+r),kernel (-Ro) (s*(t-c)))=
   s⁻¹ • ∫ t in -(s*r)..(s*r),kernel (-Ro) t:=by
  have h:=acS (f:=kernel (-Ro))
   (a:=c-r) (b:=c+r) o.ne' (s*c)
  have a1:s*(c-r)-s*c= -(s*r):=by ring
  have aG:s*(c+r)-s*c=s*r:=by ring
  rw [a1,aG] at h;simpa only [mul_sub] using h
 have bq:(∫ t in (c-r)..(c+r),centered A c q t) -
   VT (Ro*(q:Complex))*cE A=
   VT (Ro*(q:Complex))*
    (s⁻¹ • ((∫ t in -(s*r)..(s*r),kernel (-Ro) t) - dH)):=by
  simp_rw [he];rw [Xc,hi,F5 hA,smul_sub];dsimp [s];ring
 have O:‖VT (Ro*(q:Complex))‖=1:=by
  rw [aa2];simp
 rw [bq,norm_mul,O,one_mul,norm_smul,SK,
  abs_inv,abs_of_pos o,norm_sub_rev]
 calc
  _<=s⁻¹*(2/(s*r)):=mul_le_mul_of_nonneg_left
   (EU (mul_pos o hr)) (inv_nonneg.mpr o.le)
  _=4/(A*r):=by
   have J:A=2*s^2:=by linarith
   rw [J];field_simp;ring
lemma qw {A r:Real} (hA:A ≠ 0) (hr:0< r) (c q:Real):
  ‖(∫ t in (c-r)..(c+r),centered A c q t) -
    VT (Ro*(q:Complex))*cE A‖<=4/(|A| *r):=by
 rcases lt_or_gt_of_ne hA with aS | aQ
 ·
  have h:=l9 (neg_pos.mpr aS) hr c (-q)
  have hi:(∫ t in (c-r)..(c+r),centered (-A) c (-q) t)=
    conj (∫ t in (c-r)..(c+r),centered A c q t):=by
   simp_rw [W7];exact aaU
  have he:VT (Ro*((-q:Real):Complex))=
    conj (VT (Ro*(q:Complex))):=by
   rw [<-abI];congr 1;simp
  rw [hi,he] at h
  have o:cE (-A)=conj (cE A):=by
   simpa using (congrArg conj (F6 aS)).symm
  rw [o,<-map_mul,<-map_sub,aag] at h;simpa only [abs_of_neg aS] using h
 ·
  simpa only [abs_of_pos aQ] using l9 aQ hr c q
lemma Oc (A c q t:Real):
  HasDerivAt (centered A c q)
   (Ro*((A*(t-c):Real):Complex)*centered A c q t) t:=by
 have o:HasDerivAt (λ x:Real=>q+A*(x-c)^2/2) (A*(t-c)) t:=by
  refine (((((hasDerivAt_id t).sub_const c).pow 2).const_mul A).div_const 2
   |>.const_add q).congr_deriv ?_
  dsimp;ring
 have he:centered A c q=λ x:Real=>VT (Ro*((q+A*(x-c)^2/2:Real):Complex)):=
  funext (q9 A c q)
 rw [he]
 exact ((o.ofReal_comp.const_mul Ro).cexp).congr_deriv (by ring)
lemma CY {A c q r L:Real} (hr:0<=r) (hL:0<=L)
  {g:Real->Complex} (hg:Continuous g)
  (bL:∀t∈Icc (c-r) (c+r),‖g t-g c‖<=L*|t-c|):
  ‖(∫ t in (c-r)..(c+r),g t*centered A c q t) -
    g c*∫ t in (c-r)..(c+r),centered A c q t‖<=2*L*r^2:=by
 have J:c-r<=c+r:=by linarith
 have hi:IntervalIntegrable (λ t=>g t*centered A c q t) volume (c-r) (c+r):=
  (hg.mul (pJ A c q)).intervalIntegrable _ _
 have hj:IntervalIntegrable (λ t=>g c*centered A c q t) volume (c-r) (c+r):=
  (continuous_const.mul (pJ A c q)).intervalIntegrable _ _
 rw [<-Xc,<-abO hi hj]
 calc
  _<=(L*r)* |(c+r)-(c-r)| :=by
   apply Xb;intro t O
   have o:t∈Icc (c-r) (c+r):=(uIcc_of_le J)▸ uIoc_subset_uIcc O
   have fn: |t-c| <=r:=abs_le.mpr ⟨by linarith [o.1],by linarith [o.2]⟩
   rw [<-sub_mul,norm_mul,Ov,mul_one];exact (bL t o).trans (mul_le_mul_of_nonneg_left fn hL)
  _=2*L*r^2:=by rw [abs_of_nonneg (by linarith)]; ring
lemma D5 {A c q r L M:Real} (hA:A ≠ 0) (hr:0< r)
  (hL:0<=L) {g:Real->Complex} (hg:Continuous g) (hM:‖g c‖<=M)
  (bL:∀t∈Icc (c-r) (c+r),‖g t-g c‖<=L*|t-c|):
  ‖(∫ t in (c-r)..(c+r),g t*centered A c q t) -
    g c*(VT (Ro*(q:Complex))*cE A)‖<=
   2*L*r^2+4*M/(|A| *r):=by
 have J:=CY (A:=A) (q:=q) hr.le hL hg bL
 have o:=qw hA hr c q
 have he:(∫ t in (c-r)..(c+r),g t*centered A c q t) -
   g c*(VT (Ro*(q:Complex))*cE A)=
   ((∫ t in (c-r)..(c+r),g t*centered A c q t) -
    g c*∫ t in (c-r)..(c+r),centered A c q t)+
   g c*((∫ t in (c-r)..(c+r),centered A c q t) -
    VT (Ro*(q:Complex))*cE A):=by ring
 rw [he];refine (norm_add_le _ _).trans (add_le_add J ?_);rw [norm_mul]
 calc
  _<=M*(4/(|A| *r)):=mul_le_mul hM o (norm_nonneg _) ((norm_nonneg _).trans hM)
  _=_:=by ring
lemma xg {A r p s c q M V:Real} (hA:A ≠ 0) (hr:0< r)
  (hps:p<=s) (hM:0<=M) {g g':Real->Complex}
  (hg:∀t,HasDerivAt g (g' t) t) (dZ:Continuous g')
  (ag:∀t,‖g t‖<=M) (bf:(∫ t in p..s,‖g' t‖)<=V)
  (b8:∀t∈Icc p s,r<= |t-c|):
  ‖∫ t in p..s,g t*centered A c q t‖<=(4*M+V)/(|A| *r):=by
 have o:0< |A| *r:=mul_pos (abs_pos.mpr hA) hr
 have hv (t:Real):HasDerivAt (λ t:Real=>A*(t-c)) A t:=by
  simpa only [mul_one,id_eq] using! ((hasDerivAt_id t).sub_const c).const_mul A
 have J:(∀t∈Icc p s,0<=A)\/(∀t∈Icc p s,A<=0):=by
  rcases le_total 0 A with h | h
  ·
   exact Or.inl (λ _ _=>h)
  ·
   exact Or.inr (λ _ _=>h)
 have h:=aR.aP.lU hps hM o
  (λ t _=>(hg t).hasDerivWithinAt) dZ.continuousOn
  (λ t _=>(Oc A c q t).hasDerivWithinAt)
  (λ t _=>(hv t).hasDerivWithinAt) continuousOn_const
  (λ t _=>ag t) (λ t _=>Ov A c q t)
  (λ t O=>by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (b8 t O) (abs_nonneg A)) J
 exact h.trans (div_le_div_of_nonneg_right (add_le_add le_rfl bf) o.le)
lemma DG {a b p s:Real} (gx:p<=a) (_hab:a<=b) (hbs:b<=s)
  {f:Real->Complex} (hf:Continuous f) (aN:∀t,t<=a\/b<=t->f t=0):
  (∫ t in p..s,f t)=∫ t in a..b,f t:=by
 have hl:(∫ t in p..a,f t)=0:=by
  calc
   _=∫ t in p..a,(0:Complex):=Km (by
    intro t o;rw [uIcc_of_le gx] at o
    exact aN t (Or.inl o.2))
   _=0:=by simp
 have hr:(∫ t in b..s,f t)=0:=by
  calc
   _=∫ t in b..s,(0:Complex):=Km (by
    intro t o;rw [uIcc_of_le hbs] at o
    exact aN t (Or.inr o.1))
   _=0:=by simp
 have hi (u v:Real):IntervalIntegrable f volume u v:=hf.intervalIntegrable u v
 have J:=S9 (hi p a) (hi a b)
 have O:=S9 (hi p b) (hi b s)
 rw [hl,zero_add] at J;rw [hr,add_zero] at O;exact (J.trans O).symm
theorem uO {A a b r L M V c q:Real}
  (hA:A ≠ 0) (aj:a<=b) (hr:0< r) (hL:0<=L) (hM:0<=M)
  {g g':Real->Complex} (hg:∀t,HasDerivAt g (g' t) t) (dZ:Continuous g')
  (bk:∀t,t<=a\/b<=t->g t=0)
  (ag:∀t,‖g t‖<=M)
  (bL:∀t∈Icc (c-r) (c+r),‖g t-g c‖<=L*|t-c|)
  (bf:∀p s:Real,p<=s->(∫ t in p..s,‖g' t‖)<=V):
  ‖(∫ t in a..b,g t*centered A c q t) -
    g c*(VT (Ro*(q:Complex))*cE A)‖<=
   2*L*r^2+(12*M+2*V)/(|A| *r):=by
 let p:=min a (c-r)
 let s:=max b (c+r)
 let F:Real->Complex:=λ t=>g t*centered A c q t
 have i4:Continuous g:=continuous_iff_continuousAt.mpr (λ t=>(hg t).continuousAt)
 have eZ:Continuous F:=i4.mul (pJ A c q)
 have hi (u v:Real):IntervalIntegrable F volume u v:=eZ.intervalIntegrable u v
 have O:p<=c-r:=min_le_right _ _
 have iY:c+r<=s:=le_max_right _ _
 have o:(∫ t in p..s,F t)=∫ t in a..b,F t:=by
  apply DG (min_le_left _ _) aj (le_max_left _ _) eZ;intro t J;change g t*centered A c q t=0;rw [bk t J,zero_mul]
 have hl:‖∫ t in p..(c-r),F t‖<=(4*M+V)/(|A| *r):=by
  apply xg hA hr O hM hg dZ ag (bf _ _ O);intro t J
  rw [abs_of_nonpos (by linarith [J.2]:t-c<=0)]
  linarith [J.2]
 have hu:‖∫ t in (c+r)..s,F t‖<=(4*M+V)/(|A| *r):=by
  apply xg hA hr iY hM hg dZ ag (bf _ _ iY);intro t J
  rw [abs_of_nonneg (by linarith [J.1]:0<=t-c)]
  linarith [J.1]
 have hc:=D5 (A:=A) (q:=q) hA hr hL i4 (ag c) bL
 have az:=S9 (hi p (c-r)) (hi (c-r) (c+r))
 have au:=S9 (hi p (c+r)) (hi (c+r) s)
 have he:(∫ t in a..b,F t) -
   g c*(VT (Ro*(q:Complex))*cE A)=
   (∫ t in p..(c-r),F t)+
    ((∫ t in (c-r)..(c+r),F t) -
     g c*(VT (Ro*(q:Complex))*cE A))+
   ∫ t in (c+r)..s,F t:=by
  rw [<-o]
  linear_combination -az-au
 change ‖(∫ t in a..b,F t) -
  g c*(VT (Ro*(q:Complex))*cE A)‖<=_
 rw [he]
 calc
  _<=(‖∫ t in p..(c-r),F t‖+
    ‖(∫ t in (c-r)..(c+r),F t) -
     g c*(VT (Ro*(q:Complex))*cE A)‖)+
    ‖∫ t in (c+r)..s,F t‖:=
   (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  _<=((4*M+V)/(|A| *r)+(2*L*r^2+4*M/(|A| *r)))+
    (4*M+V)/(|A| *r):=add_le_add (add_le_add hl hc) hu
  _=_:=by ring
lemma jE {a b:Real} {g E:Real->Complex}
  (bk:∀t,t<=a\/b<=t->g t=0):
  (∫ t in a..b,g t*E t)=∫ t:Real,g t*E t:=by
 apply intervalIntegral.integral_eq_integral_of_support_subset;intro t o;change g t*E t ≠ 0 at o;constructor
 ·
  by_contra h
  exact o (by rw [bk t (Or.inl (le_of_not_gt h)),zero_mul])
 ·
  by_contra h
  exact o (by rw [bk t (Or.inr (le_of_lt (lt_of_not_ge h))),zero_mul])
theorem m9 {A a b r L M V c q:Real}
  (hA:A ≠ 0) (aj:a<=b) (hr:0< r) (hL:0<=L) (hM:0<=M)
  {g g':Real->Complex} (hg:∀t,HasDerivAt g (g' t) t) (dZ:Continuous g')
  (bk:∀t,t<=a\/b<=t->g t=0)
  (ag:∀t,‖g t‖<=M)
  (bL:∀t∈Icc (c-r) (c+r),‖g t-g c‖<=L*|t-c|)
  (bf:∀p s:Real,p<=s->(∫ t in p..s,‖g' t‖)<=V):
  ‖(∫ t:Real,g t*centered A c q t) -
    g c*(VT (Ro*(q:Complex))*cE A)‖<=
   2*L*r^2+(12*M+2*V)/(|A| *r):=by
 rw [<-jE (E:=centered A c q) bk];exact uO hA aj hr hL hM hg dZ bk ag bL bf
lemma KY {A:Real} (hA:A ≠ 0) (u t:Real):
  centered A (u/A) (-u^2/(2*A)) t=
   VT (Ro*((A*t^2/2-u*t:Real):Complex)):=by
 have he: -u^2/(2*A)+A*(t-u/A)^2/2=A*t^2/2-u*t:=by
  field_simp [hA];ring
 rw [q9,he]
theorem s9 {A a b r L M V:Real}
  (hA:A ≠ 0) (aj:a<=b) (hr:0< r) (hL:0<=L) (hM:0<=M)
  (u:Real) {g g':Real->Complex} (hg:∀t,HasDerivAt g (g' t) t) (dZ:Continuous g')
  (bk:∀t,t<=a\/b<=t->g t=0)
  (ag:∀t,‖g t‖<=M)
  (bL:∀x y:Real,‖g x-g y‖<=L*|x-y|)
  (bf:∀p s:Real,p<=s->(∫ t in p..s,‖g' t‖)<=V):
  ‖(∫ t:Real,g t*VT (Ro*((A*t^2/2-u*t:Real):Complex))) -
    g (u/A)*(VT (Ro*((-u^2/(2*A):Real):Complex))*cE A)‖<=
   2*L*r^2+(12*M+2*V)/(|A| *r):=by
 have h:=m9
  (c:=u/A) (q:= -u^2/(2*A)) hA aj hr hL hM hg dZ bk ag
  (λ t _=>bL t (u/A)) bf
 simpa only [KY hA] using h
theorem JI {A a b r L M V:Real}
  (hA:A ≠ 0) (aj:a<=b) (hr:0< r) (hL:0<=L) (hM:0<=M)
  (u:Real) {g g':Real->Complex} (hg:∀t,HasDerivAt g (g' t) t) (dZ:Continuous g')
  (bk:∀t,t<=a\/b<=t->g t=0)
  (ag:∀t,‖g t‖<=M)
  (bL:∀x y:Real,‖g x-g y‖<=L*|x-y|)
  (bf:∀p s:Real,p<=s->(∫ t in p..s,‖g' t‖)<=V):
  ‖∫ t:Real,g t*VT (Ro*((A*t^2/2-u*t:Real):Complex))‖<=
   M*(xG RJ/xG (|A|/2))+
    (2*L*r^2+(12*M+2*V)/(|A| *r)):=by
 let Z:=g (u/A)*(VT (Ro*((-u^2/(2*A):Real):Complex))*cE A)
 let J:=∫ t:Real,g t*VT (Ro*((A*t^2/2-u*t:Real):Complex))
 have O:‖J-Z‖<=2*L*r^2+(12*M+2*V)/(|A| *r):=
  s9 hA aj hr hL hM u hg dZ bk ag bL bf
 have o:‖VT (Ro*((-u^2/(2*A):Real):Complex))‖=1:=by
  rw [aa2]
  simp only [acX,Complex.I_re,Complex.I_im,aci,
   acj,zero_mul,one_mul,sub_self,Real.exp_zero]
 have hZ:‖Z‖<=M*(xG RJ/xG (|A|/2)):=by
  dsimp [Z];rw [norm_mul,norm_mul,o,one_mul,Qt]
  exact mul_le_mul_of_nonneg_right (ag (u/A)) (by positivity)
 change ‖J‖<=_
 calc
  _=‖(J-Z)+Z‖:=by rw [sub_add_cancel]
  _<=‖J-Z‖+‖Z‖:=norm_add_le _ _
  _<=_:=by linarith
theorem Dw {A a b r L M V:Real}
  (hA:A ≠ 0) (aj:a<=b) (hr:0< r) (hL:0<=L) (hM:0<=M)
  (u:Real) {g g':Real->Complex} (hg:∀t,HasDerivAt g (g' t) t) (dZ:Continuous g')
  (bk:∀t,t<=a\/b<=t->g t=0)
  (ag:∀t,‖g t‖<=M)
  (bL:∀x y:Real,‖g x-g y‖<=L*|x-y|)
  (bf:∀p s:Real,p<=s->(∫ t in p..s,‖g' t‖)<=V):
  (xG (|A|/2)/xG RJ)*
    ‖∫ t:Real,g t*VT (Ro*((A*t^2/2-u*t:Real):Complex))‖<=
   M+(xG (|A|/2)/xG RJ)*
    (2*L*r^2+(12*M+2*V)/(|A| *r)):=by
 have o:0< xG (|A|/2):=Real.sqrt_pos.mpr (by positivity)
 have hp:0< xG RJ:=Real.sqrt_pos.mpr ZQ
 have h:=mul_le_mul_of_nonneg_left
  (JI hA aj hr hL hM u hg dZ bk ag bL bf)
  (div_nonneg o.le hp.le)
 have he:(xG (|A|/2)/xG RJ)*
   (M*(xG RJ/xG (|A|/2))+
    (2*L*r^2+(12*M+2*V)/(|A| *r)))=
   M+(xG (|A|/2)/xG RJ)*
    (2*L*r^2+(12*M+2*V)/(|A| *r)):=by
  field_simp
 exact h.trans_eq he
end aR.Quadratic
open MeasureTheory Set Filter
open scoped Interval Topology
namespace aR.Stationary
lemma iQ {a b u v μ:Real} {p q:Real->Real}
  (hp:∀t∈Icc a b,HasDerivWithinAt p (q t) (Icc a b) t)
  (hq:ContinuousOn q (Icc a b)) (aJ:∀t∈Icc a b,μ<=q t)
  (hu:u∈Icc a b) (hv:v∈Icc a b) (huv:u<=v):
  μ*(v-u)<=p v-p u:=by
 have o:Icc u v ⊆ Icc a b:=Icc_subset_Icc hu.1 hv.2
 have he:=aP.jB huv
  (λ t J=>(hp t (o J)).mono o) (hq.mono o)
 have hi:=Zl huv
  (intervalIntegrable_const:IntervalIntegrable (λ _:Real=>μ) volume u v)
  ((hq.mono o).intervalIntegrable_of_Icc huv) (λ t J=>aJ t (o J))
 rw [he,aaA] at hi;simpa only [smul_eq_mul,mul_comm] using hi
lemma tW {a b c t μ:Real} {p q:Real->Real}
  (hp:∀z∈Icc a b,HasDerivWithinAt p (q z) (Icc a b) z)
  (hq:ContinuousOn q (Icc a b)) (aJ:∀z∈Icc a b,μ<=q z)
  (hc:c∈Icc a b) (ht:t∈Icc a b):
  μ*|t-c| <= |p t-p c| :=by
 rcases le_total c t with hct | htc
 ·
  rw [abs_of_nonneg (sub_nonneg.mpr hct)];exact (iQ hp hq aJ hc ht hct).trans (le_abs_self _)
 ·
  rw [abs_of_nonpos (sub_nonpos.mpr htc),abs_sub_comm (p t)]
  have h:=(iQ hp hq aJ ht hc htc).trans (le_abs_self _)
  simpa only [neg_sub] using h
lemma Cc {a b c t μ:Real} {p q:Real->Real}
  (hp:∀z∈Icc a b,HasDerivWithinAt p (q z) (Icc a b) z)
  (hq:ContinuousOn q (Icc a b))
  (aH:(∀z∈Icc a b,μ<=q z)\/(∀z∈Icc a b,q z<= -μ))
  (hc:c∈Icc a b) (ht:t∈Icc a b):
  μ*|t-c| <= |p t-p c| :=by
 rcases aH with aQ | aS
 ·
  exact tW hp hq aQ hc ht
 ·
  have h:=tW (p:=λ z=> -p z) (q:=λ z=> -q z)
   (λ z o=>(hp z o).neg) hq.neg (λ z o=>by linarith [aS z o]) hc ht
  simpa only [neg_sub_neg,abs_sub_comm] using h
lemma Wk {a b t μ:Real} {q:Real->Real}
  (aH:(∀z∈Icc a b,μ<=q z)\/(∀z∈Icc a b,q z<= -μ))
  (ht:t∈Icc a b):μ<= |q t| :=by
 rcases aH with aQ | aS
 ·
  exact (aQ t ht).trans (le_abs_self _)
 ·
  exact (show μ<= -q t by linarith [aS t ht]).trans (neg_le_abs _)
lemma M5 {a b μ:Real} {q:Real->Real} (ch:0<=μ)
  (aH:(∀z∈Icc a b,μ<=q z)\/(∀z∈Icc a b,q z<= -μ)):
  (∀z∈Icc a b,0<=q z)\/(∀z∈Icc a b,q z<=0):=by
 rcases aH with aQ | aS
 ·
  exact Or.inl (λ z o=>ch.trans (aQ z o))
 ·
  exact Or.inr (λ z o=>(aS z o).trans (neg_nonpos.mpr ch))
theorem k9 {a b aA d M V x:Real} (aj:a<=b)
  (bh:0< aA) (hd:0< d) (hM:0<=M)
  {f f1:Real->Complex} {φ p q:Real->Real}
  (b3:∀t∈Icc a b,HasDerivWithinAt φ (p t) (Icc a b) t)
  (hp:∀t∈Icc a b,HasDerivWithinAt p (q t) (Icc a b) t)
  (hq:ContinuousOn q (Icc a b))
  (hf:∀t∈Icc a b,HasDerivWithinAt f (f1 t) (Icc a b) t)
  (cX:ContinuousOn f1 (Icc a b))
  (ag:∀t∈Icc a b,‖f t‖<=M)
  (bf:(∫ t in a..b,‖f1 t‖)<=V)
  (bJ:∀t∈Icc a b,d<= |p t-x|)
  (bc:(∀t∈Icc a b,0<=q t)\/(∀t∈Icc a b,q t<=0)):
  ‖∫ t in a..b,f t*aP.phase (aA*(φ t-x*t))‖<=(4*M+V)/(aA*d):=by
 have J (t:Real) (o:t∈Icc a b):
   HasDerivWithinAt (λ z=>aA*(φ z-x*z)) (aA*(p t-x)) (Icc a b) t:=by
  simpa only [mul_one] using!
   ((b3 t o).sub ((hasDerivWithinAt_id t _).const_mul x)).const_mul aA
 have O (t:Real) (o:t∈Icc a b):
   HasDerivWithinAt (λ z=>aA*(p z-x)) (aA*q t) (Icc a b) t:=
  ((hp t o).sub_const x).const_mul aA
 have hs:(∀t∈Icc a b,0<=aA*q t)\/(∀t∈Icc a b,aA*q t<=0):=by
  rcases bc with aQ | aS
  ·
   exact Or.inl (λ t o=>mul_nonneg bh.le (aQ t o))
  ·
   exact Or.inr (λ t o=>mul_nonpos_of_nonneg_of_nonpos bh.le (aS t o))
 have h:=aP.x7 aj hM (mul_pos bh hd)
  hf cX J O (continuousOn_const.mul hq) ag
  (λ t o=>by rw [abs_mul,abs_of_pos bh]; exact mul_le_mul_of_nonneg_left (bJ t o) bh.le) hs
 exact h.trans (div_le_div_of_nonneg_right (add_le_add le_rfl bf) (by positivity))
theorem Fo {a b c x r aA μ M L K V:Real}
  {f f1:Real->Complex} {φ p q:Real->Real}
  (bh:0< aA) (hr:0< r) (ch:0< μ)
  (hM:0<=M) (hL:0<=L) (hK:0<=K)
  (a1:a<=c-r) (aG:c+r<=b)
  (b3:∀t∈Icc a b,HasDerivWithinAt φ (p t) (Icc a b) t)
  (hp:∀t∈Icc a b,HasDerivWithinAt p (q t) (Icc a b) t)
  (hq:ContinuousOn q (Icc a b))
  (hf:∀t∈Icc a b,HasDerivWithinAt f (f1 t) (Icc a b) t)
  (cX:ContinuousOn f1 (Icc a b))
  (ag:∀t∈Icc a b,‖f t‖<=M)
  (bN:p c=x)
  (aH:(∀t∈Icc a b,μ<=q t)\/(∀t∈Icc a b,q t<= -μ))
  (bL:∀t∈Icc (c-r) (c+r),‖f t-f c‖<=L*|t-c|)
  (dk:∀t∈Icc (c-r) (c+r),
   |φ t-φ c-p c*(t-c)-q c*(t-c)^2/2| <=K*|t-c|^3)
  (bf:∀u v:Real,a<=u->u<=v->v<=b->(∫ t in u..v,‖f1 t‖)<=V):
  ‖(∫ t in a..b,f t*aP.phase (aA*(φ t-x*t))) -
   f c*(aP.phase (aA*(φ c-x*c))*Quadratic.cE (aA*q c))‖<=
   2*L*r^2+2*M*aA*K*r^4+(12*M+2*V)/(aA*μ*r):=by
 have hc:c∈Icc a b:=⟨by linarith,by linarith⟩
 have b7:c-r<=c+r:=by linarith
 have dp:Icc (c-r) (c+r)⊆ Icc a b:=Icc_subset_Icc a1 aG
 have O:Icc a (c-r)⊆ Icc a b:=Icc_subset_Icc le_rfl (by linarith)
 have J:Icc (c+r) b ⊆ Icc a b:=Icc_subset_Icc (by linarith) le_rfl
 have e0:=M5 ch.le aH
 have ec:ContinuousOn φ (Icc a b):=λ t o=>(b3 t o).continuousWithinAt
 have c3:ContinuousOn f (Icc a b):=λ t o=>(hf t o).continuousWithinAt
 let F:Real->Complex:=λ t=>f t*aP.phase (aA*(φ t-x*t))
 have eZ:ContinuousOn F (Icc a b):=c3.mul
  (aP.continuous_phase.comp_continuousOn
   (continuousOn_const.mul (ec.sub (continuousOn_const.mul continuousOn_id))))
 have hi {u v:Real} (huv:u<=v) (aq:Icc u v ⊆ Icc a b):
   IntervalIntegrable F volume u v:=(eZ.mono aq).intervalIntegrable_of_Icc huv
 have hl:‖∫ t in a..(c-r),F t‖<=(4*M+V)/(aA*μ*r):=by
  have h:=k9 a1 bh (mul_pos ch hr) hM
   (λ t o=>(b3 t (O o)).mono O)
   (λ t o=>(hp t (O o)).mono O) (hq.mono O)
   (λ t o=>(hf t (O o)).mono O) (cX.mono O)
   (λ t o=>ag t (O o)) (bf a (c-r) le_rfl a1 (by linarith))
   (x:=x) (d:=μ*r) (λ t o=>?_) ?_
  ·
   simpa only [F,mul_assoc] using h
  ·
   have hg:=Cc hp hq aH hc (O o)
   rw [bN] at hg
   have hd:r<= |t-c| :=by rw [abs_of_nonpos (by linarith [o.2])]; linarith [o.2]
   exact (mul_le_mul_of_nonneg_left hd ch.le).trans hg
  ·
   rcases e0 with aQ | aS
   ·
    exact Or.inl (λ t o=>aQ t (O o))
   ·
    exact Or.inr (λ t o=>aS t (O o))
 have hu:‖∫ t in (c+r)..b,F t‖<=(4*M+V)/(aA*μ*r):=by
  have h:=k9 aG bh (mul_pos ch hr) hM
   (λ t o=>(b3 t (J o)).mono J)
   (λ t o=>(hp t (J o)).mono J) (hq.mono J)
   (λ t o=>(hf t (J o)).mono J) (cX.mono J)
   (λ t o=>ag t (J o)) (bf (c+r) b (by linarith) aG le_rfl)
   (x:=x) (d:=μ*r) (λ t o=>?_) ?_
  ·
   simpa only [F,mul_assoc] using h
  ·
   have hg:=Cc hp hq aH hc (J o)
   rw [bN] at hg
   have hd:r<= |t-c| :=by rw [abs_of_nonneg (by linarith [o.1])]; linarith [o.1]
   exact (mul_le_mul_of_nonneg_left hd ch.le).trans hg
  ·
   rcases e0 with aQ | aS
   ·
    exact Or.inl (λ t o=>aQ t (J o))
   ·
    exact Or.inr (λ t o=>aS t (J o))
 let Q:Real->Real:=λ t=>φ c-x*c+q c*(t-c)^2/2
 have dl:=aP.Cz
  (φ:=λ t=>φ t-x*t) (ψ:=Q) (f:=f) (z:=f c) hr.le hL hK bh.le
  (c3.mono dp) ((ec.sub (continuousOn_const.mul continuousOn_id)).mono dp)
  (show ContinuousOn Q (Icc (c-r) (c+r)) by dsimp [Q]; fun_prop) bL
  (λ t o=>by
   have he:(φ t-x*t)-Q t=φ t-φ c-p c*(t-c)-q c*(t-c)^2/2:=by
    dsimp [Q]; rw [bN]; ring
   rw [he]; exact dk t o)
 have hQ (t:Real):aP.phase (aA*Q t)=
   Quadratic.centered (aA*q c) c (aA*(φ c-x*c)) t:=by
  rw [aP.phase_eq,Quadratic.q9];congr 1;dsimp [Q];push_cast;ring
 simp_rw [hQ] at dl
 have ex:μ<= |q c| :=Wk aH hc
 have dX:q c ≠ 0:=abs_pos.mp (ch.trans_le ex)
 have hA:aA*q c ≠ 0:=mul_ne_zero bh.ne' dX
 have fk:=Quadratic.qw hA hr c (aA*(φ c-x*c))
 rw [<-aP.phase_eq] at fk
 let Z:Complex:=f c*(aP.phase (aA*(φ c-x*c))*Quadratic.cE (aA*q c))
 have dP:‖f c*(∫ t in (c-r)..(c+r),Quadratic.centered (aA*q c) c (aA*(φ c-x*c)) t)-Z‖
   <=4*M/(aA*μ*r):=by
  dsimp only [Z];rw [<-mul_sub,norm_mul]
  calc
   _<=M*(4/(|aA*q c| *r)):=mul_le_mul (ag c hc) fk (norm_nonneg _) hM
   _=4*M/((aA*|q c|)*r):=by rw [abs_mul,abs_of_pos bh]; ring
   _<=_:=div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ex bh.le) hr.le)
 have aa:
   ‖(∫ t in (c-r)..(c+r),F t)-Z‖<=2*L*r^2+2*M*aA*K*r^4+4*M/(aA*μ*r):=by
  have he:=(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add dl dP)
  refine he.trans ?_
  gcongr
  exact ag c hc
 have az:=S9 (hi a1 O) (hi b7 dp)
 have au:=S9
  (hi (show a<=c+r by linarith) (Icc_subset_Icc le_rfl aG)) (hi aG J)
 have he:(∫ t in a..b,F t)-Z=
   (∫ t in a..(c-r),F t)+((∫ t in (c-r)..(c+r),F t)-Z)+∫ t in (c+r)..b,F t:=by
  linear_combination -az-au
 change ‖(∫ t in a..b,F t)-Z‖<=_;rw [he]
 calc
  _<=(‖∫ t in a..(c-r),F t‖+‖(∫ t in (c-r)..(c+r),F t)-Z‖)+
    ‖∫ t in (c+r)..b,F t‖:=
   (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  _<=((4*M+V)/(aA*μ*r)+(2*L*r^2+2*M*aA*K*r^4+4*M/(aA*μ*r)))+
    (4*M+V)/(aA*μ*r):=add_le_add (add_le_add hl aa) hu
  _=_:=by ring
end aR.Stationary
open MeasureTheory Set Filter
open scoped Interval Topology
namespace aR.aW
noncomputable def primitive (χ:Real->Real) (ay t:Real):Real:=∫ x in ay..t,(χ x)^2
lemma og {χ:Real->Real} (bo:Continuous χ) (ay t:Real):
  HasDerivAt (primitive χ ay) ((χ t)^2) t:=
 ((bo.pow 2).integral_hasStrictDerivAt ay t).hasDerivAt
lemma continuous_primitive {χ:Real->Real} (bo:Continuous χ) (ay:Real):
  Continuous (primitive χ ay):=
 continuous_iff_continuousAt.mpr (λ t=>(og bo ay t).continuousAt)
@[simp] lemma Fv (χ:Real->Real) (ay:Real):primitive χ ay ay=0:=by
 simp [primitive]
lemma pI {χ:Real->Real} {σ:Real} (aI:0< σ)
  (bo:Continuous χ) (aJ:∀t,σ<=χ t) (ay:Real) {u v:Real} (huv:u<=v):
  σ^2*(v-u)<=primitive χ ay v-primitive χ ay u:=
 Stationary.iQ
  (λ t _=>(og bo ay t).hasDerivWithinAt)
  (bo.pow 2).continuousOn (λ t _=>pow_le_pow_left₀ aI.le (aJ t) 2)
  ⟨le_rfl,huv⟩ ⟨huv,le_rfl⟩ huv
lemma Ln {χ:Real->Real} {σ:Real} (aI:0< σ)
  (bo:Continuous χ) (aJ:∀t,σ<=χ t) (ay:Real):
  StrictMono (primitive χ ay):=by
 intro u v huv
 have h:=pI aI bo aJ ay huv.le
 have hp:0< σ^2*(v-u):=mul_pos (by positivity) (sub_pos.mpr huv)
 linarith
lemma Lm {χ:Real->Real} {σ:Real} (aI:0< σ)
  (bo:Continuous χ) (aJ:∀t,σ<=χ t) (ay:Real):
  YQ (primitive χ ay):=by
 intro y
 let d:Real:=(|y|+1)/σ^2
 have hd:0< d:=by dsimp [d]; positivity
 have hm:σ^2*d= |y|+1:=by dsimp [d]; field_simp
 have o:y<=primitive χ ay (ay+d):=by
  have h:=pI aI bo aJ ay (show ay<=ay+d by linarith)
  rw [Fv,sub_zero,add_sub_cancel_left,hm] at h
  exact (le_abs_self y).trans (by linarith)
 have O:primitive χ ay (ay-d)<=y:=by
  have h:=pI aI bo aJ ay (show ay-d<=ay by linarith)
  rw [Fv,sub_sub_cancel,hm] at h;linarith [neg_le_abs y]
 obtain ⟨t,_,J⟩:=intermediate_value_Icc (show ay-d<=ay+d by linarith)
  (continuous_primitive bo ay).continuousOn ⟨O,o⟩
 exact ⟨t,J⟩
noncomputable def z5 (χ:Real->Real) (ay σ:Real) (aI:0< σ)
  (bo:Continuous χ) (aJ:∀t,σ<=χ t):Real ≃o Real:=
 StrictMono.orderIsoOfSurjective (primitive χ ay)
  (Ln aI bo aJ ay) (Lm aI bo aJ ay)
@[simp] lemma lW (χ:Real->Real) (ay σ:Real) (aI:0< σ)
  (bo:Continuous χ) (aJ:∀t,σ<=χ t) (t:Real):
  z5 χ ay σ aI bo aJ t=primitive χ ay t:=by
 simp [z5]
lemma EO {χ:Real->Real} {σ:Real} (aI:0< σ)
  (bo:Continuous χ) (aJ:∀t,σ<=χ t) (ay t:Real):
  HasDerivAt (λ x=>z5 χ ay σ aI bo aJ x) ((χ t)^2) t:=by
 simpa only [lW] using og bo ay t
lemma Wb {χ:Real->Real} (bo:Continuous χ) (ay u v:Real):
  primitive χ ay v-primitive χ ay u=∫ x in u..v,(χ x)^2:=by
 have h:=S9 (μ:=volume)
  ((bo.pow 2).intervalIntegrable ay u) ((bo.pow 2).intervalIntegrable u v)
 dsimp [primitive]
 linear_combination -h
lemma RD {χ:Real->Real} (ag:∀t, |χ t| <=1) (ay t:Real):
  |primitive χ ay t| <= |t-ay| :=by
 have h:‖∫ x in ay..t,(χ x)^2‖<=1*|t-ay| :=by
  apply Xb;intro x _
  simpa only [SK,abs_pow,one_pow] using
   pow_le_pow_left₀ (abs_nonneg (χ x)) (ag x) 2
 simpa only [primitive,SK,one_mul] using h
noncomputable def Jp (χ:Real->Real) (ay t:Real):Real:=
 ∫ x in ay..t,primitive χ ay x
lemma Bc {χ:Real->Real} (bo:Continuous χ) (ay t:Real):
  HasDerivAt (Jp χ ay) (primitive χ ay t) t:=
 ((continuous_primitive bo ay).integral_hasStrictDerivAt ay t).hasDerivAt
noncomputable def transfer (S:Real ≃o Real) (ae ac x:Real):Real:=ac-ae*S x
noncomputable def inverse (S:Real ≃o Real) (ae ac t:Real):Real:=
 S.symm ((ac-t)/ae)
noncomputable def phase (S:Real ≃o Real) (Q:Real->Real) (ae ac t:Real):Real:=
 (t-ac)*inverse S ae ac t+ae*Q (inverse S ae ac t)
noncomputable def second (S:Real ≃o Real) (χ:Real->Real) (ae ac t:Real):Real:=
 -(ae*(χ (inverse S ae ac t))^2)⁻¹
noncomputable def third (S:Real ≃o Real) (χ d0:Real->Real) (ae ac t:Real):Real:=
 -2*d0 (inverse S ae ac t)/(ae^2*(χ (inverse S ae ac t))^5)
lemma j4 (S:Real ≃o Real) {ae:Real} (ak:ae ≠ 0) (ac x:Real):
  inverse S ae ac (transfer S ae ac x)=x:=by
 unfold inverse transfer
 have he:(ac-(ac-ae*S x))/ae=S x:=by field_simp; ring
 rw [he,S.symm_apply_apply]
lemma vH (S:Real ≃o Real) {ae:Real} (ak:ae ≠ 0) (ac t:Real):
  transfer S ae ac (inverse S ae ac t)=t:=by
 unfold inverse transfer
 rw [S.apply_symm_apply];field_simp;ring
lemma iJ (S:Real ≃o Real) (ae ac:Real):Continuous (inverse S ae ac):=
 S.symm.continuous.comp ((continuous_const.sub continuous_id).div_const ae)
lemma jz {S:Real ≃o Real} {χ:Real->Real} {ae:Real}
  (hS:∀x,HasDerivAt (λ y=>S y) ((χ x)^2) x)
  (bn:∀x,χ x ≠ 0) (_hlam:ae ≠ 0) (ac t:Real):
  HasDerivAt (inverse S ae ac) (second S χ ae ac t) t:=by
 have O:=HasDerivAt.of_local_left_inverse (S.symm.continuous.continuousAt)
  (hS (inverse S ae ac t)) (pow_ne_zero 2 (bn _))
  (Filter.Eventually.of_forall (λ y=>S.apply_symm_apply y))
 have J:HasDerivAt (λ z:Real=>(ac-z)/ae) (-1/ae) t:=by
  simpa only [zero_sub] using! ((hasDerivAt_const t ac).sub (hasDerivAt_id t)).div_const ae
 have h:=O.comp t J
 exact h.congr_deriv (by dsimp [second]; simp only [div_eq_mul_inv,mul_inv_rev]; ring)
lemma lD {S:Real ≃o Real} {χ Q:Real->Real} {ae:Real}
  (hS:∀x,HasDerivAt (λ y=>S y) ((χ x)^2) x)
  (hQ:∀x,HasDerivAt Q (S x) x) (bn:∀x,χ x ≠ 0)
  (ak:ae ≠ 0) (ac t:Real):
  HasDerivAt (phase S Q ae ac) (inverse S ae ac t) t:=by
 have J:=jz hS bn ak ac t
 have h:=(((hasDerivAt_id t).sub_const ac).mul J).add
  (((hQ _).comp t J).const_mul ae)
 have he:ae*S (inverse S ae ac t)=ac-t:=by
  unfold inverse
  rw [S.apply_symm_apply];field_simp
 apply h.congr_deriv;simp only [id_eq]
 linear_combination (second S χ ae ac t)*he
lemma C9 {S:Real ≃o Real} {χ d0:Real->Real} {ae:Real}
  (hS:∀x,HasDerivAt (λ y=>S y) ((χ x)^2) x)
  (bo:∀x,HasDerivAt χ (d0 x) x) (bn:∀x,χ x ≠ 0)
  (ak:ae ≠ 0) (ac t:Real):
  HasDerivAt (second S χ ae ac) (third S χ d0 ae ac t) t:=by
 have J:=jz hS bn ak ac t
 have h:=(((((bo _).comp t J).pow 2).const_mul ae).inv
  (mul_ne_zero ak (pow_ne_zero 2 (bn _)))).neg
 apply h.congr_deriv;dsimp [second,third];field_simp [bn _,ak]
lemma Sb {S:Real ≃o Real} {χ d0:Real->Real} {ae:Real}
  (bo:Continuous χ) (hχ1:Continuous d0) (bn:∀x,χ x ≠ 0)
  (ak:ae ≠ 0) (ac:Real):Continuous (third S χ d0 ae ac):=by
 exact (continuous_const.mul (hχ1.comp (iJ S ae ac))).div
  (continuous_const.mul ((bo.comp (iJ S ae ac)).pow 5))
  (λ t=>mul_ne_zero (pow_ne_zero 2 ak) (pow_ne_zero 5 (bn _)))
lemma RO (S:Real ≃o Real) (Q:Real->Real) {ae:Real} (ak:ae ≠ 0)
  (ac x:Real):phase S Q ae ac (transfer S ae ac x)-x*transfer S ae ac x=
   -x*ac+ae*Q x:=by
 unfold phase
 rw [j4 S ak];ring
lemma Tk (S:Real ≃o Real) (ae ac:Real) {u v:Real} (huv:u<=v):
  |transfer S ae ac v-transfer S ae ac u| = |ae| *(S v-S u):=by
 have he:transfer S ae ac v-transfer S ae ac u= -ae*(S v-S u):=by
  dsimp [transfer];ring
 rw [he,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr (S.monotone huv))]
lemma X6 (S:Real ≃o Real) (χ:Real->Real) (ae ac t:Real):
  |second S χ ae ac t| =1/(|ae| *(χ (inverse S ae ac t))^2):=by
 simp only [second,abs_neg,abs_inv,abs_mul,abs_pow,sq_abs,one_div]
lemma lG {S:Real ≃o Real} {χ:Real->Real} {σ ae:Real}
  (aI:0< σ) (ak:ae ≠ 0)
  (bo:∀x,σ<=χ x/\χ x<=1) (ac t:Real):
  1/|ae| <= |second S χ ae ac t| /\
   |second S χ ae ac t| <=1/(|ae| *σ^2):=by
 rw [X6];obtain ⟨J,hu⟩:=bo (inverse S ae ac t)
 have hp:0< χ (inverse S ae ac t):=aI.trans_le J
 have O:0< |ae| :=abs_pos.mpr ak
 constructor
 ·
  apply one_div_le_one_div_of_le (by positivity)
  have fS:(χ (inverse S ae ac t))^2<=1:=by nlinarith
  simpa only [mul_one] using mul_le_mul_of_nonneg_left fS O.le
 ·
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aI.le J 2) O.le
lemma SN {S:Real ≃o Real} {χ d0:Real->Real} {σ ae C:Real}
  (aI:0< σ) (ak:ae ≠ 0) (hC:0<=C)
  (aJ:∀x,σ<=χ x) (bj:∀x, |d0 x| <=C) (ac t:Real):
  |third S χ d0 ae ac t| <=2*C/(ae^2*σ^5):=by
 have hp:0< χ (inverse S ae ac t):=aI.trans_le (aJ _)
 simp only [third,abs_div,abs_mul,abs_pow,sq_abs,abs_of_pos hp];norm_num
 apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (bj _) (by norm_num))
  (by positivity)
 exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aI.le (aJ _) 5) (sq_nonneg ae)
lemma R9 {S:Real ≃o Real} {χ:Real->Real} {σ ae:Real}
  (aI:0< σ) (ak:ae ≠ 0)
  (bo:∀x,σ<=χ x/\χ x<=1) (ac:Real):
  (∀t,1/|ae| <=second S χ ae ac t)\/
   (∀t,second S χ ae ac t<= -(1/|ae|)):=by
 rcases lt_or_gt_of_ne ak with hn | hp
 ·
  left;intro t
  have J:0<=second S χ ae ac t:=
   neg_nonneg.mpr (inv_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg _)))
  simpa only [abs_of_nonneg J] using (lG (S:=S) aI ak bo ac t).1
 ·
  right;intro t
  have J:second S χ ae ac t<=0:=
   neg_nonpos.mpr (inv_nonneg.mpr (mul_nonneg hp.le (sq_nonneg _)))
  have h:=(lG (S:=S) aI ak bo ac t).1
  rw [abs_of_nonpos J] at h;linarith
end aR.aW
open MeasureTheory Set
open scoped Interval Topology
namespace aR.Stationary
lemma zD {a b c t L:Real} {f f1:Real->Complex}
  (hf:∀z∈Icc a b,HasDerivWithinAt f (f1 z) (Icc a b) z)
  (ag:∀z∈Icc a b,‖f1 z‖<=L)
  (hc:c∈Icc a b) (ht:t∈Icc a b):
  ‖f t-f c‖<=L*|t-c| :=by
 simpa only [SK] using
  Zv hf ag (convex_Icc a b) hc ht
lemma yP {a b c t K:Real} {φ p q q1:Real->Real}
  (hK:0<=K)
  (b3:∀z∈Icc a b,HasDerivWithinAt φ (p z) (Icc a b) z)
  (hp:∀z∈Icc a b,HasDerivWithinAt p (q z) (Icc a b) z)
  (hq:∀z∈Icc a b,HasDerivWithinAt q (q1 z) (Icc a b) z)
  (ag:∀z∈Icc a b, |q1 z| <=K)
  (hc:c∈Icc a b) (ht:t∈Icc a b):
  |φ t-φ c-p c*(t-c)-q c*(t-c)^2/2| <=K*|t-c|^3:=by
 let d:Real:= |t-c|
 let G:Real->Real:=λ z=>p z-p c-q c*(z-c)
 let F:Real->Real:=λ z=>φ z-φ c-p c*(z-c)-q c*(z-c)^2/2
 have aq:uIcc c t ⊆ Icc a b:=uIcc_subset_Icc hc ht
 have hd (z:Real) (hz:z∈uIcc c t): |z-c| <=d:=abs_sub_left_of_mem_uIcc hz
 have O (z:Real) (hz:z∈uIcc c t):‖q z-q c‖<=K*d:=by
  have h:=Zv hq
   (λ y hy=>by simpa only [SK] using ag y hy)
   (convex_Icc a b) hc (aq hz)
  exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [SK] using hd z hz) hK)
 have hG (z:Real) (hz:z∈uIcc c t):
   HasDerivWithinAt G (q z-q c) (uIcc c t) z:=by
  have h:=(((hp z (aq hz)).mono aq).sub_const (p c)).sub
   (((hasDerivWithinAt_id z (uIcc c t)).sub_const c).const_mul (q c))
  exact h.congr_deriv (by ring)
 have J:G c=0:=by simp [G]
 have fE (z:Real) (hz:z∈uIcc c t):‖G z‖<=K*d^2:=by
  have h:=Zv hG O
   (convex_uIcc c t) left_mem_uIcc hz
  rw [J,sub_zero,SK (z-c)] at h
  calc
   _<=K*d*|z-c| :=h
   _<=K*d*d:=mul_le_mul_of_nonneg_left (hd z hz) (by dsimp [d]; positivity)
   _=_:=by ring
 have hF (z:Real) (hz:z∈uIcc c t):HasDerivWithinAt F (G z) (uIcc c t) z:=by
  have h:=((((b3 z (aq hz)).mono aq).sub_const (φ c)).sub
   (((hasDerivWithinAt_id z (uIcc c t)).sub_const c).const_mul (p c))).sub
   (((((hasDerivWithinAt_id z (uIcc c t)).sub_const c).pow 2).const_mul (q c)).div_const 2)
  exact h.congr_deriv (by dsimp [G]; ring)
 have o:F c=0:=by simp [F]
 have h:=Zv hF fE
  (convex_uIcc c t) left_mem_uIcc right_mem_uIcc
 rw [o,sub_zero,SK (F t),SK (t-c)] at h
 calc
  _<=K*d^2*|t-c| :=h
  _=_:=by dsimp [d]; ring
lemma variation_bound {a b u v L:Real} {f1:Real->Complex} (hL:0<=L)
  (cX:ContinuousOn f1 (Icc a b)) (ag:∀z∈Icc a b,‖f1 z‖<=L)
  (hau:a<=u) (huv:u<=v) (hvb:v<=b):
  (∫ t in u..v,‖f1 t‖)<=L*(b-a):=by
 have o:Icc u v ⊆ Icc a b:=Icc_subset_Icc hau hvb
 have h:=Zl (μ:=volume) huv
  ((cX.mono o).norm.intervalIntegrable_of_Icc huv) intervalIntegrable_const
  (λ z J=>ag z (o J))
 rw [aaA,smul_eq_mul] at h
 calc
  _<=(v-u)*L:=h
  _<=(b-a)*L:=mul_le_mul_of_nonneg_right (by linarith) hL
  _=_:=mul_comm _ _
end aR.Stationary
open MeasureTheory Set Filter
open scoped Interval Topology
namespace aR.Stationary
lemma integral_trim {a b u v:Real} {F:Real->Complex}
  (hau:a<=u) (huv:u<=v) (hvb:v<=b)
  (hF:ContinuousOn F (Icc a b))
  (aN:∀t∈Icc a b,t<=u\/v<=t->F t=0):
  (∫ t in a..b,F t)=∫ t in u..v,F t:=by
 have hi {p q:Real} (hpq:p<=q) (aq:Icc p q ⊆ Icc a b):
   IntervalIntegrable F volume p q:=(hF.mono aq).intervalIntegrable_of_Icc hpq
 have hl:(∫ t in a..u,F t)=0:=by
  calc
   _=∫ t in a..u,(0:Complex):=Km (λ t o=>by
    rw [uIcc_of_le hau] at o
    exact aN t ⟨o.1,o.2.trans (huv.trans hvb)⟩ (Or.inl o.2))
   _=0:=by simp
 have hr:(∫ t in v..b,F t)=0:=by
  calc
   _=∫ t in v..b,(0:Complex):=Km (λ t o=>by
    rw [uIcc_of_le hvb] at o
    exact aN t ⟨(hau.trans huv).trans o.1,o.2⟩ (Or.inr o.1))
   _=0:=by simp
 have J:=S9
  (hi hau (Icc_subset_Icc le_rfl (huv.trans hvb))) (hi huv (Icc_subset_Icc hau hvb))
 have O:=S9
  (hi (hau.trans huv) (Icc_subset_Icc le_rfl hvb))
  (hi hvb (Icc_subset_Icc (hau.trans huv) le_rfl))
 rw [hl,zero_add] at J;rw [hr,add_zero] at O;exact (J.trans O).symm
lemma Br {a b η μ x t:Real} {p q:Real->Real}
  (aj:a<=b) (ch:0<=μ)
  (hp:∀z∈Icc a b,HasDerivWithinAt p (q z) (Icc a b) z)
  (hq:ContinuousOn q (Icc a b)) (aJ:∀z∈Icc a b,μ<=q z)
  (eV:¬∃c∈Icc a b,p c=x)
  (ht:t∈Icc a b) (gj:η<=t-a) (h5:η<=b-t):
  μ*η<= |p t-x| :=by
 have O:ContinuousOn p (Icc a b):=λ z J=>(hp z J).continuousWithinAt
 have o:¬x∈Icc (p a) (p b):=λ hx=>eV (intermediate_value_Icc aj O hx)
 rcases le_or_gt x (p a) with h8 | h8
 ·
  have h:=iQ hp hq aJ ⟨le_rfl,aj⟩ ht ht.1
  have hm:=mul_le_mul_of_nonneg_left gj ch
  have ha:=le_abs_self (p t-x)
  linarith
 ·
  have iz:p b< x:=by
   by_contra h
   exact o ⟨h8.le,le_of_not_gt h⟩
  have h:=iQ hp hq aJ ht ⟨aj,le_rfl⟩ ht.2
  have hm:=mul_le_mul_of_nonneg_left h5 ch
  have ha:=neg_le_abs (p t-x)
  linarith
lemma Xl {a b η μ x t:Real} {p q:Real->Real}
  (aj:a<=b) (ch:0<=μ)
  (hp:∀z∈Icc a b,HasDerivWithinAt p (q z) (Icc a b) z)
  (hq:ContinuousOn q (Icc a b))
  (aH:(∀z∈Icc a b,μ<=q z)\/(∀z∈Icc a b,q z<= -μ))
  (eV:¬∃c∈Icc a b,p c=x)
  (ht:t∈Icc a b) (gj:η<=t-a) (h5:η<=b-t):
  μ*η<= |p t-x| :=by
 rcases aH with aQ | aS
 ·
  exact Br aj ch hp hq aQ eV ht gj h5
 ·
  have O:¬∃c∈Icc a b, -p c= -x:=by
   rintro ⟨c,J,he⟩;exact eV ⟨c,J,neg_injective he⟩
  have h:=Br (p:=λ z=> -p z) (q:=λ z=> -q z) aj ch
   (λ z o=>(hp z o).neg) hq.neg (λ z o=>by linarith [aS z o]) O ht gj h5
  simpa only [neg_sub_neg,abs_sub_comm] using h
section Uniform
variable {a b η μ M V:Real} {f f1:Real->Complex} {φ p q:Real->Real}
variable (bE:0< η) (ba:2*η<=b-a) (ch:0< μ) (hM:0<=M)
variable (b3:∀t∈Icc a b,HasDerivWithinAt φ (p t) (Icc a b) t)
variable (hp:∀t∈Icc a b,HasDerivWithinAt p (q t) (Icc a b) t)
variable (hq:ContinuousOn q (Icc a b))
variable (hf:∀t∈Icc a b,HasDerivWithinAt f (f1 t) (Icc a b) t)
variable (cX:ContinuousOn f1 (Icc a b))
variable (ag:∀t∈Icc a b,‖f t‖<=M)
variable (aH:(∀t∈Icc a b,μ<=q t)\/(∀t∈Icc a b,q t<= -μ))
variable (bf:∀u v:Real,a<=u->u<=v->v<=b->(∫ t in u..v,‖f1 t‖)<=V)
variable (aN:∀t∈Icc a b,t<=a+η\/b-η<=t->f t=0)
include bE ba ch hM b3 hp hq hf cX ag aH bf aN
theorem lN {aA d x:Real} (bh:0< aA) (hd:0< d)
  (bJ:∀t∈Icc (a+η) (b-η),d<= |p t-x|):
  ‖∫ t in a..b,f t*aP.phase (aA*(φ t-x*t))‖<=(4*M+V)/(aA*d):=by
 have O:a+η<=b-η:=by linarith
 have hau:a<=a+η:=by linarith
 have hvb:b-η<=b:=by linarith
 have J:Icc (a+η) (b-η)⊆ Icc a b:=Icc_subset_Icc hau hvb
 have c3:ContinuousOn f (Icc a b):=λ t o=>(hf t o).continuousWithinAt
 have ec:ContinuousOn φ (Icc a b):=λ t o=>(b3 t o).continuousWithinAt
 have he:=integral_trim hau O hvb
  (F:=λ t=>f t*aP.phase (aA*(φ t-x*t)))
  (c3.mul (aP.continuous_phase.comp_continuousOn
   (continuousOn_const.mul (ec.sub (continuousOn_const.mul continuousOn_id)))))
  (λ t o hz=>by rw [aN t o hz,zero_mul])
 rw [he]
 apply k9 O bh hd hM
  (λ t o=>(b3 t (J o)).mono J)
  (λ t o=>(hp t (J o)).mono J) (hq.mono J)
  (λ t o=>(hf t (J o)).mono J) (cX.mono J)
  (λ t o=>ag t (J o)) (bf _ _ hau O hvb) bJ
 rcases M5 ch.le aH with aQ | aS
 ·
  exact Or.inl (λ t o=>aQ t (J o))
 ·
  exact Or.inr (λ t o=>aS t (J o))
theorem NU {aA x:Real} (bh:0< aA)
  (eV:¬∃c∈Icc a b,p c=x):
  ‖∫ t in a..b,f t*aP.phase (aA*(φ t-x*t))‖<=(4*M+V)/(aA*μ*η):=by
 have h:=lN bE ba ch hM b3 hp hq hf cX
  ag aH bf aN bh (mul_pos ch bE) (x:=x) (λ t o=>?_)
 ·
  simpa only [mul_assoc] using h
 ·
  exact Xl (by linarith) ch.le hp hq aH eV
   ⟨by linarith [o.1],by linarith [o.2]⟩ (by linarith [o.1]) (by linarith [o.2])
theorem Dm {aA r c x L K:Real}
  (bh:0< aA) (hr:0< r) (gL:r<=η/2)
  (hL:0<=L) (hK:0<=K) (hV:0<=V)
  (hc:c∈Icc a b) (bN:p c=x)
  (bL:∀u∈Icc a b,∀t∈Icc a b,‖f t-f u‖<=L*|t-u|)
  (dk:∀u∈Icc a b,∀t∈Icc a b,
   |φ t-φ u-p u*(t-u)-q u*(t-u)^2/2| <=K*|t-u|^3):
  ‖(∫ t in a..b,f t*aP.phase (aA*(φ t-x*t))) -
   f c*(aP.phase (aA*(φ c-x*c))*Quadratic.cE (aA*q c))‖<=
   2*L*r^2+2*M*aA*K*r^4+(12*M+2*V)/(aA*μ*r)+2*(4*M+V)/(aA*μ*η):=by
 by_cases hi:a+η/2<=c/\c<=b-η/2
 ·
  have a1:a<=c-r:=by linarith [hi.1]
  have O:c+r<=b:=by linarith [hi.2]
  have J:Icc (c-r) (c+r)⊆ Icc a b:=Icc_subset_Icc a1 O
  have h:=Fo bh hr ch hM hL hK a1 O b3 hp hq
   hf cX ag bN aH (λ t o=>bL c hc t (J o))
   (λ t o=>dk c hc t (J o)) bf
  exact h.trans (le_add_of_nonneg_right (by positivity))
 ·
  have et:c<=a+η/2\/b-η/2<=c:=by
   push Not at hi
   rcases le_or_gt c (a+η/2) with hl | hl
   ·
    exact Or.inl hl
   ·
    exact Or.inr (hi hl.le).le
  have c3:f c=0:=aN c hc (by
   rcases et with hl | hr
   ·
    exact Or.inl (by linarith)
   ·
    exact Or.inr (by linarith))
  have bJ (t:Real) (o:t∈Icc (a+η) (b-η)):μ*(η/2)<= |p t-x| :=by
   have cH:t∈Icc a b:=⟨by linarith [o.1],by linarith [o.2]⟩
   have hg:=Cc hp hq aH hc cH
   rw [bN] at hg
   have hd:η/2<= |t-c| :=by
    rcases et with hl | hr
    ·
     exact (show η/2<=t-c by linarith [o.1]).trans (le_abs_self _)
    ·
     exact (show η/2<= -(t-c) by linarith [o.2]).trans (neg_le_abs _)
   exact (mul_le_mul_of_nonneg_left hd ch.le).trans hg
  have h:=lN bE ba ch hM b3 hp hq hf cX
   ag aH bf aN bh (by positivity:0< μ*(η/2)) bJ
  have he:(4*M+V)/(aA*(μ*(η/2)))=2*(4*M+V)/(aA*μ*η):=by ring
  rw [he] at h;rw [c3,zero_mul,sub_zero]
  exact h.trans (le_add_of_nonneg_left (by positivity))
end Uniform
end aR.Stationary
open MeasureTheory Set Filter
open scoped Interval Topology
namespace aR.Stationary
lemma Tx {n:Real} (hn:0< n) (M L K V μ η:Real):
  xG n*
   (2*L*(n^(-(2/5):Real))^2+2*M*n*K*(n^(-(2/5):Real))^4+
    (12*M+2*V)/(n*μ*n^(-(2/5):Real))+2*(4*M+V)/(n*μ*η))=
   2*L*n^(-(3/10):Real)+(2*M*K+(12*M+2*V)/μ)*n^(-(1/10):Real)+
    (2*(4*M+V)/(μ*η))*n^(-(1/2):Real):=by
 let r:Real:=n^(-(2/5):Real)
 have O:xG n*r^2=n^(-(3/10):Real):=by
  dsimp [r];rw [aaR,<-Real.rpow_mul_natCast hn.le,<-Real.rpow_add hn];norm_num
 have au:xG n*n*r^4=n^(-(1/10):Real):=by
  dsimp [r]
  rw [aaR,<-Real.rpow_add_one hn.ne',
   <-Real.rpow_mul_natCast hn.le,<-Real.rpow_add hn]
  norm_num
 have o:n*r=n^((3/5):Real):=by
  calc
   _=r*n:=mul_comm _ _
   _=n^((-(2/5):Real)+1):=(Real.rpow_add_one hn.ne' _).symm
   _=_:=by norm_num
 have t:xG n/(n*r)=n^(-(1/10):Real):=by
  rw [o,aaR,<-Real.rpow_sub hn];norm_num
 have J:xG n/n=n^(-(1/2):Real):=by
  calc
   _=n^(1/2:Real)/n^(1:Real):=by rw [Real.rpow_one,aaR]
   _=n^((1/2:Real)-1):=(Real.rpow_sub hn _ _).symm
   _=_:=by norm_num
 change xG n*(2*L*r^2+2*M*n*K*r^4+(12*M+2*V)/(n*μ*r)+2*(4*M+V)/(n*μ*η))=_
 calc
  _=2*L*(xG n*r^2)+2*M*K*(xG n*n*r^4)+
    ((12*M+2*V)/μ)*(xG n/(n*r))+
    (2*(4*M+V)/(μ*η))*(xG n/n):=by
   simp only [div_eq_mul_inv,mul_inv_rev];ring
  _=_:=by rw [O,au,t,J]; ring
lemma yA (M L K V μ:Real) {η ε:Real} (bE:0< η) (de:0< ε):
  ∀ᶠ N:Nat in atTop,0< N/\∃r:Real,0< r/\r<=η/2/\
   xG (N:Real)*(2*L*r^2+2*M*(N:Real)*K*r^4+
    (12*M+2*V)/((N:Real)*μ*r)+2*(4*M+V)/((N:Real)*μ*η))<=ε:=by
 have t (e:Real) (he:0< e):
   Tendsto (λ N:Nat=>(N:Real)^(-e)) atTop (𝓝 0):=
  (tendsto_rpow_neg_atTop he).comp tendsto_natCast_atTop_atTop
 have cY:Tendsto (λ N:Nat=>
   2*L*(N:Real)^(-(3/10):Real)+(2*M*K+(12*M+2*V)/μ)*(N:Real)^(-(1/10):Real)+
   (2*(4*M+V)/(μ*η))*(N:Real)^(-(1/2):Real)) atTop (𝓝 0):=by
  simpa only [mul_zero,zero_add] using
   (((t (3/10) (by norm_num)).const_mul (2*L)).add
    ((t (1/10) (by norm_num)).const_mul (2*M*K+(12*M+2*V)/μ))).add
     ((t (1/2) (by norm_num)).const_mul (2*(4*M+V)/(μ*η)))
 have an:=cY.eventually (gt_mem_nhds de)
 have o:=(t (2/5) (by norm_num)).eventually
  (gt_mem_nhds (show 0< η/2 by positivity))
 filter_upwards [an,o,eventually_ge_atTop (1:Nat)] with N hN hr hN₁
 have O:0< N:=lt_of_lt_of_le XG hN₁
 have J:0< (N:Real):=by exact_mod_cast O
 refine ⟨O,(N:Real)^(-(2/5):Real),Real.rpow_pos_of_pos J _,hr.le,?_⟩;rw [Tx J];exact hN.le
theorem wL {a b η μ M L K:Real}
  {f f1:Real->Complex} {φ p q q1:Real->Real}
  (bE:0< η) (ba:2*η<=b-a) (ch:0< μ)
  (hM:0<=M) (hL:0<=L) (hK:0<=K)
  (b3:∀t∈Icc a b,HasDerivWithinAt φ (p t) (Icc a b) t)
  (hp:∀t∈Icc a b,HasDerivWithinAt p (q t) (Icc a b) t)
  (hq:∀t∈Icc a b,HasDerivWithinAt q (q1 t) (Icc a b) t)
  (hf:∀t∈Icc a b,HasDerivWithinAt f (f1 t) (Icc a b) t)
  (cX:ContinuousOn f1 (Icc a b))
  (ag:∀t∈Icc a b,‖f t‖<=M)
  (bj:∀t∈Icc a b,‖f1 t‖<=L)
  (cS:∀t∈Icc a b, |q1 t| <=K)
  (aH:(∀t∈Icc a b,μ<=q t)\/(∀t∈Icc a b,q t<= -μ))
  (aN:∀t∈Icc a b,t<=a+η\/b-η<=t->f t=0)
  {ε:Real} (de:0< ε):
  ∀ᶠ N:Nat in atTop,
   (∀x c:Real,c∈Icc a b->p c=x->
    xG (N:Real)*
     ‖(∫ t in a..b,f t*aP.phase ((N:Real)*(φ t-x*t))) -
      f c*(aP.phase ((N:Real)*(φ c-x*c))*Quadratic.cE ((N:Real)*q c))‖<=ε)/\
   (∀x:Real,(¬∃c∈Icc a b,p c=x)->
    xG (N:Real)*‖∫ t in a..b,f t*aP.phase ((N:Real)*(φ t-x*t))‖<=ε):=by
 let V:Real:=L*(b-a)
 have aj:a<=b:=by linarith
 have hV:0<=V:=mul_nonneg hL (sub_nonneg.mpr aj)
 have ex:ContinuousOn q (Icc a b):=λ t o=>(hq t o).continuousWithinAt
 have bf (u v:Real) (hau:a<=u) (huv:u<=v) (hvb:v<=b):
   (∫ t in u..v,‖f1 t‖)<=V:=variation_bound hL cX bj hau huv hvb
 filter_upwards [yA M L K V μ bE de] with N hN
 obtain ⟨ca,r,hr,gL,an⟩:=hN
 have gu:0< (N:Real):=by exact_mod_cast ca
 constructor
 ·
  intro x c hc bN
  have h:=Dm bE ba ch hM b3 hp ex hf cX
   ag aH bf aN gu hr gL hL hK hV hc bN
   (λ u J t o=>zD hf bj J o)
   (λ u J t o=>yP hK b3 hp hq cS J o)
  exact (mul_le_mul_of_nonneg_left h (XE _)).trans an
 ·
  intro x eV
  have h:=NU bE ba ch hM b3 hp ex hf cX
   ag aH bf aN gu eV
  have O:0<=2*L*r^2+2*M*(N:Real)*K*r^4+(12*M+2*V)/((N:Real)*μ*r):=by positivity
  have hd:0<=(4*M+V)/((N:Real)*μ*η):=by positivity
  have he:(4*M+V)/((N:Real)*μ*η)<=
    2*L*r^2+2*M*(N:Real)*K*r^4+(12*M+2*V)/((N:Real)*μ*r)+
     2*(4*M+V)/((N:Real)*μ*η):=by
   have cj:2*(4*M+V)/((N:Real)*μ*η)=2*((4*M+V)/((N:Real)*μ*η)):=by ring
   rw [cj];linarith
  exact (mul_le_mul_of_nonneg_left (h.trans he) (XE _)).trans an
end aR.Stationary
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators ComplexConjugate
namespace aR.aF
noncomputable def character (x:Real):Complex:=aP.phase (2*RJ*x)
lemma norm_character (x:Real):‖character x‖=1:=aP.q6 _
@[simp] lemma M6:character 0=1:=by
 simp only [character,aP.phase_eq,mul_zero,XM,Complex.exp_zero]
lemma character_add (x y:Real):character (x+y)=character x*character y:=by
 simp only [character,aP.phase_eq,<-ZW];congr 1;push_cast;ring
lemma m5 (x:Real):character (-x)=conj (character x):=by
 simp only [character,aP.phase_eq,<-abI,map_mul,
  acY,YU]
 congr 1;push_cast;ring
lemma Wm (z:Int):character z=1:=by
 rw [character,aP.phase_eq];convert Complex.exp_int_mul_two_pi_mul_I z using 1;congr 1;push_cast;ring
lemma Dh (x:Real) (z:Int):character (x+z)=character x:=by
 rw [character_add,Wm,mul_one]
lemma Se:character (1/8)=VT (((RJ/4:Real):Complex)*Ro):=by
 rw [character,aP.phase_eq];congr 1;push_cast;ring
lemma F3 {A:Real} (hA:0< A):
  Quadratic.cE A=
   ((xG RJ/xG (A/2):Real):Complex)*character (1/8):=by
 rw [Quadratic.F5 hA,Quadratic.BL,<-Se,
  Complex.real_smul]
 push_cast;ring
lemma Uh {A:Real} (hA:A ≠ 0):
  Quadratic.cE A=((xG RJ/xG (|A|/2):Real):Complex)*
   (if 0< A then character (1/8) else character (-(1/8))):=by
 rcases lt_or_gt_of_ne hA with hn | hp
 ·
  rw [Quadratic.F6 hn,F3 (neg_pos.mpr hn),map_mul,
   YU,<-m5,ite_eq_right hn.not_gt,abs_of_neg hn]
 ·
  rw [ite_eq_left hp,abs_of_pos hp];exact F3 hp
noncomputable def correction (ae:Real):Complex:=
 if 0< ae then character (1/8) else character (-(1/8))
lemma TK (ae:Real):‖correction ae‖=1:=by
 unfold correction
 split_ifs<;>exact norm_character _
noncomputable def dG (coeff:Complex) (ae:Real):Complex:=
 coeff/(xG |ae| :Complex)*correction ae
lemma B6 (coeff:Complex) (ae:Real):
  ‖dG coeff ae‖=‖coeff‖/xG |ae| :=by
 rw [dG,norm_mul,norm_div,TK,VN,
  SK,abs_of_nonneg (XE _),mul_one]
lemma LO {n ae h:Real} (hn:0< n) (ak:ae ≠ 0) (hh:0< h):
  ((xG n/xG |ae| :Real):Complex)*correction ae*
   Quadratic.cE (-(2*RJ*n)/(ae*h^2))=(h:Complex):=by
 let A:Real:= -(2*RJ*n)/(ae*h^2)
 have J:A ≠ 0:=div_ne_zero (neg_ne_zero.mpr (by positivity))
  (mul_ne_zero ak (pow_ne_zero 2 hh.ne'))
 have t:0< |ae| :=abs_pos.mpr ak
 have O: |A|/2=RJ*n/(|ae| *h^2):=by
  dsimp [A]
  rw [abs_div,abs_neg,abs_of_pos (by positivity:0< 2*RJ*n),abs_mul,
   abs_pow,abs_of_pos hh]
  ring
 have hs:(xG n/xG |ae|)*(xG RJ/xG (|A|/2))=h:=by
  rw [O,acr (by positivity),aam Real.pi_pos.le,
   aam t.le,aby hh.le]
  have hp:xG RJ ≠ 0:=(Real.sqrt_pos.mpr ZQ).ne'
  have ji:xG n ≠ 0:=(Real.sqrt_pos.mpr hn).ne'
  have o:xG |ae| ≠ 0:=(Real.sqrt_pos.mpr t).ne'
  field_simp
 have aL:correction ae*(if 0< A then character (1/8) else character (-(1/8)))=1:=by
  rcases lt_or_gt_of_ne ak with o | o
  ·
   have hp:0< A:=div_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity))
    (mul_neg_of_neg_of_pos o (by positivity))
   rw [correction,ite_eq_right o.not_gt,ite_eq_left hp,<-character_add];norm_num
  ·
   have hp:A< 0:=div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
   rw [correction,ite_eq_left o,ite_eq_right hp.not_gt,<-character_add];norm_num
 change ((xG n/xG |ae| :Real):Complex)*correction ae*Quadratic.cE A=_;rw [Uh J]
 calc
  _=(((xG n/xG |ae|)*(xG RJ/xG (|A|/2)):Real):Complex)*
    (correction ae*(if 0< A then character (1/8) else character (-(1/8)))):=by
   push_cast;ring
  _=_:=by rw [hs,aL,mul_one]
lemma Ld (S:Real ≃o Real) (Q χ:Real->Real) {n ae:Real}
  (hn:0< n) (ak:ae ≠ 0) (coeff:Complex) (g ac x:Real) (bo:0< χ x):
  (xG n:Complex)*(dG coeff ae*(g:Complex))*
   (character (n*(aW.phase S Q ae ac (aW.transfer S ae ac x)-
    x*aW.transfer S ae ac x))*
    Quadratic.cE (2*RJ*n*
     aW.second S χ ae ac (aW.transfer S ae ac x)))=
  coeff*((g*χ x:Real):Complex)*character (n*(-x*ac+ae*Q x)):=by
 rw [aW.RO S Q ak];simp only [aW.second,aW.j4 S ak]
 have J:2*RJ*n*(-(ae*(χ x)^2)⁻¹)= -(2*RJ*n)/(ae*(χ x)^2):=by ring
 rw [J]
 have t:=LO hn ak bo
 calc
  _=coeff*(g:Complex)*character (n*(-x*ac+ae*Q x))*
    (((xG n/xG |ae| :Real):Complex)*correction ae*
     Quadratic.cE (-(2*RJ*n)/(ae*(χ x)^2))):=by
   unfold dG
   push_cast;ring
  _=_:=by rw [t]; push_cast; ring
section Coherence
variable {ι E:Type*} [Fintype ι] [AddCommGroup E] [Module Real E]
lemma W2 (bu:ι->E→ₗ[Real] Real) (coeff:ι->Complex) (aK v:E)
  (aa:ι->Real) (z:ι->Int) (bi:∀i,aa i= -bu i aK+z i)
  (k:Int) (N Q r:Real):
  (∑ i,coeff i*(r:Complex)*character (-(k:Real)*aa i+N*(bu i v)*Q))=
   (r:Complex)*(∑ i,coeff i*character (bu i ((k:Real)• aK+(N*Q)• v))):=by
 rw [Nk];apply UG rfl;intro i _
 have he: -(k:Real)*aa i+N*(bu i v)*Q=
   bu i ((k:Real)• aK+(N*Q)• v)+((-k*z i:Int):Real):=by
  rw [bi i,map_add,map_smul,map_smul];simp only [smul_eq_mul];push_cast;ring
 rw [he,Dh];ring
lemma Vw (bu:ι->E→ₗ[Real] Real) (coeff:ι->Complex) (aK v:E)
  (aa:ι->Real) (z:ι->Int) (bi:∀i,aa i= -bu i aK+z i)
  {B r:Real} (_hB:0<=B) (hr:0<=r) (bx:r<=1)
  (hF:∀y,‖∑ i,coeff i*character (bu i y)‖<=B) (k:Int) (N Q:Real):
  ‖∑ i,coeff i*(r:Complex)*character (-(k:Real)*aa i+N*(bu i v)*Q)‖<=B:=by
 rw [W2 bu coeff aK v aa z bi,norm_mul,VN,
  SK,abs_of_nonneg hr]
 exact (mul_le_mul bx (hF _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul B)
end Coherence
end aR.aF

import Conjectures.BenGreen.UltraflatLittlewood.Packing

/- Adapted for Goldbach and split into modules from @MBMMurad, Open Math Agents
   PR 142589 (Apache License 2.0). See LICENSE. -/
open Real renaming sqrt ->xG,pi ->RJ,smoothTransition ->SI,norm_eq_abs ->SK,log ->Xf,sqrt_nonneg ->XE,exp ->WE,sq_sqrt ->YO,sqrt_mul ->aam,pi_pos ->ZQ,sqrt_eq_rpow ->aaR,sqrt_sq ->aby,sqrt_le_sqrt ->abz,pi_gt_three ->abY,exp_pos ->abV,norm_exp_I_mul_ofReal_sub_one_le ->ac0,sqrt_div ->acr
open Fintype renaming card ->y9,sum_prod_type ->Zo,card_pos ->YH,card_prod ->aaw,card_fin ->aaZ,prod_sum ->abG,card_coe ->abH,card_subtype ->abQ,card_congr ->ab4,sum_bool ->abZ,sum_sum_type ->acW
open Complex renaming I ->Ro,norm_real ->VN,exp ->VT,ofReal_zero ->XM,conj_ofReal ->YU,norm_conj ->aag,exp_add ->ZW,norm_exp ->aa2,norm_ofNat ->aaG,exp_conj ->abI,norm_I ->ab7,ofReal_re ->aci,ofReal_im ->acj,mul_re ->acX,conj_I ->acY,ofReal_one ->acC,ofReal_add ->acD
open UnitAddTorus renaming mFourier ->Rq,mFourier_zero ->aaV,mFourier_neg ->ab9,mFourier_add ->acd
open Finset renaming sum_le_sum ->S6,sum_congr ->UG,mem_univ ->Kq,card_le_card ->K6,mul_sum ->Nk,Icc ->Xd,sum_const ->Xg,card_univ ->Xm,sum_add_distrib ->XL,sum_sub_distrib ->Ww,card_biUnion_le ->Zk,sum_coe_sort ->Zm,univ ->Zt,sum_mul ->Zu,mem_filter ->ZD,card_empty ->ZE,sdiff_subset ->YS,card_image_of_injective ->Y9,single_le_sum ->Yz,sum_nonneg ->aaf,sum_comm ->aai,mem_union_right ->aak,prod_mul_distrib ->ZO,sum_const_zero ->aaM,mem_union_left ->aaN,sum_insert ->aaS,filter_subset ->aaW,card_union_le ->aaX,sum_le_sum_of_subset_of_nonneg ->aa0,range ->aa1,inter_subset_inter ->aa3,card_le_card_sdiff_add_card ->aaF,sum_neg_distrib ->abC,prod_congr ->abD,univ_nonempty ->abd,sum_div ->ab5,mem_Icc ->ab6,sum_filter ->ach,mem_insert_of_mem ->abW,prod_div_distrib ->ab1,exists_min_image ->abR,prod_const_one ->acM,prod_le_prod₀ ->ac2,induction_on ->ac3,card_sdiff_add_card_eq_card ->acA,prod_const ->adl,card_union_add_card_inter ->adn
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
noncomputable section
open Set
noncomputable section
open Set
open MeasureTheory Set
open scoped Interval Topology
open MeasureTheory Set Filter
open scoped Interval Topology
open MeasureTheory Set Filter
open scoped Interval Topology
open MeasureTheory Set
open scoped Interval Topology
open MeasureTheory Set Filter
open scoped Interval Topology
open MeasureTheory Set Filter
open scoped Interval Topology
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators ComplexConjugate
noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval ComplexConjugate
noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval ComplexConjugate
noncomputable section
open Set
open scoped ComplexConjugate
open MeasureTheory Set
open scoped Interval Topology
open Set
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
open MeasureTheory Set
open scoped Interval Topology BigOperators
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
open MeasureTheory Set
open scoped Interval Topology BigOperators ComplexConjugate
noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval ComplexConjugate
open scoped BigOperators
noncomputable section
open scoped BigOperators
open scoped BigOperators
open Filter
open scoped Topology
noncomputable section
open Filter
open scoped Topology
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open Filter
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
universe u v
namespace aR.Slots
variable {ι:Type u} [Fintype ι] [LinearOrder ι] [Nontrivial ι]
 (L:ι->Nat) [NeZero (period L)]
theorem tq (hL:∀i,0< L i/\Odd (L i))
  {η:Real} (bE:0< η) (hO:η<=1/4):
  ∃t β Q:Real,0< t/\0< β/\
   ∀(q:Nat) [Fact q.Prime] (E:Type v) [AddCommGroup E] [Module (ZMod q) E]
    [Fintype E] [DecidableEq E] (f:ι->E→ₗ[ZMod q] ZMod q),
    (∀i,f i ≠ 0)->Pairwise (λ i j=>∀c:ZMod q,f j ≠ c • f i)->
    Q<=q->∀(R K:Nat),0< R->2*K*R< q->
    (1-η/4)*(q:Real)/(2*period L)<=(K:Real)*((R:Real)/period L-2)->
    ∀(ω:Fin K->aY L),
    ((c8 L R K f t ω).card:Real)<=β*q->
    ∃M:Finset E,
     M ⊆ FiniteField.i6 f (λ i=>cV L R K i ω)/\
     Packing.IsMatching (FiniteField.cW f) M/\
     (1-η)*(q:Real)/(2*period L)<=M.card:=by
 classical
 let r:=y9 ι
 have hr:1<=r:=(YH (α:=ι))
 have ge:(0:Real)< r:=by exact_mod_cast hr
 have iv:(1:Real)<=r:=by exact_mod_cast hr
 let P:Real:=period L
 have hP:0< P:=by dsimp [P]; exact_mod_cast p8 (period L)
 let c:Real:=(1/(2*P))^(r-1)
 have hc:0< c:=by dsimp [c]; positivity
 obtain ⟨δ,θ,b6,aw,h7,ca,hm⟩:=bY.wI
  r hr (ε:=η/4) (K:=(r:Real)/c) (by positivity) (div_pos ge hc)
 let t:=δ*c/4
 let β:=min t (η*r/(8*P))
 let Q:=max (4*P*b6) (1/(θ*c))
 have ht:0< t:=by dsimp [t]; positivity
 have aX:0< β:=lt_min ht (by positivity)
 refine ⟨t,β,Q,ht,aX,?_⟩;intro q _ E _ _ _ _ f hf bP fv R K hR hq cu ω cn
 let C:ι->Finset (ZMod q):=λ i=>cV L R K i ω
 let W:=FiniteField.je C
 let S:=FiniteField.i6 f C
 let B:=c8 L R K f t ω
 let ab:=FiniteField.cW f
 let o:Real:=(y9 E:Real)/q
 let D:=c*o
 let O:=o/q
 let base:Real:=(r:Real)*q/(2*P)
 have cp:(0:Real)< q:=by exact_mod_cast p8 q
 have bb:0< o:=div_pos (by exact_mod_cast YH (α:=E)) cp
 have hD:0< D:=mul_pos hc bb
 have bd:0<=O:=(div_pos bb cp).le
 have cx:0< base:=by dsimp [base]; positivity
 have ae:B ⊆ W:=aaW _ _
 have aN:(1-η/4)*base<=(W.card:Real):=by
  rw [FiniteField.zA,adh]
  calc
   _=∑ _i:ι,(1-η/4)*(q:Real)/(2*P):=by
    simp only [Xg,Xm,nsmul_eq_mul];dsimp [base,r];ring
   _<=_:=S6 (λ i _=>
    cu.trans (zL L hR (hL i) hq ω).1)
 have aj:(B.card:Real)<=(η/4)*base:=by
  have hb:=mul_le_mul_of_nonneg_right (min_le_right t (η*r/(8*P))) cp.le
  have h:=cn.trans hb
  apply h.trans_eq;change (η*(r:Real)/(8*P))*(q:Real)=(η/4)*((r:Real)*q/(2*P));ring
 have gs:(1-η/2)*base<=((W\B).card:Real):=by
  have he:((W\B).card:Real)+(B.card:Real)=W.card:=by
   exact_mod_cast acA ae
  linarith
 have ac:(q:Real)/(4*P)<=((W\B).card:Real):=by
  apply le_trans _ gs
  have hb:(q:Real)/(2*P)<=base:=by
   dsimp [base]
   exact div_le_div_of_nonneg_right
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right iv cp.le) (by positivity)
  calc
   _=(1/2)*((q:Real)/(2*P)):=by ring
   _<=(1-η/2)*base:=mul_le_mul (by linarith) hb (by positivity) (by linarith)
 have hN:b6<=((W\B).card:Real):=by
  apply le_trans _ ac
  apply (le_div_iff₀ (by positivity:0< 4*P)).mpr
  have h:=(le_max_left (4*P*b6) (1/(θ*c))).trans fv
  nlinarith only [h]
 obtain ⟨i,j,aM⟩:=Fintype.exists_pair_of_one_lt_card (Fintype.one_lt_card (α:=ι))
 have ad:(q:Real)<=o:=by
  have h:=FiniteField.K3 (hf i) (bP aM)
  rw [abF] at h
  have h':(q:Real)^2<=y9 E:=by exact_mod_cast h
  apply (le_div_iff₀ cp).mpr;nlinarith only [h']
 have gq:1<=θ*c*q:=by
  have h:=(le_max_right (4*P*b6) (1/(θ*c))).trans fv
  have h':=(div_le_iff₀ (mul_pos h7 hc)).mp h
  nlinarith only [h']
 have db:O<=θ*D:=by
  apply (div_le_iff₀ cp).mpr
  have h:=mul_le_mul_of_nonneg_right gq bb.le
  dsimp [D];nlinarith only [h]
 have ef:1<=θ*D:=by
  have h:=mul_le_mul_of_nonneg_left ad (mul_pos h7 hc).le
  dsimp [D];nlinarith only [h,gq]
 have ah:∀e∈S,ab e ⊆ W:=λ _ he=>FiniteField.KQ he
 have J:∀e∈S,(ab e).card=r:=λ e _=>FiniteField.Ol f e
 have ap:∀u v,u ≠ v->
   ((bY.incident ab S u∩bY.incident ab S v).card:Real)<=O:=by
  intro u v huv
  have h:=FiniteField.wO f hf bP S u v huv
  rw [abF] at h;simp only [Finset.filter_and] at h
  change ((S.filter (λ y=>u∈FiniteField.cW f y)∩
   S.filter (λ y=>v∈FiniteField.cW f y)).card:Real)<=O
  calc
   _<=(y9 E:Real)/(q:Real)^2:=h
   _=_:=by simp only [O,o]; ring
 have as (v) (hv:v∈W\B):
   |((bY.incident ab S v).card:Real)-D| <=t*o:=by
  obtain ⟨iR,ay⟩:=Finset.mem_sdiff.mp hv
  have ha:v.2∈C v.1:=(FiniteField.Bv C v.1 v.2).mp iR
  have cH: |f6 L R K f v.1 v.2 ω-c| <=t:=by
   apply le_of_lt (lt_of_not_ge _);intro hh
   exact ay ((jt L R K f t ω v.1 v.2).mpr
    ⟨(gT L R K v.1 ω v.2).mp ha,hh⟩)
  rw [yD L R K f v.1 (hf v.1) v.2 ω ha];change |o*f6 L R K f v.1 v.2 ω-c*o| <=t*o
  rw [show o*f6 L R K f v.1 v.2 ω-c*o=
   o*(f6 L R K f v.1 v.2 ω-c) by ring,abs_mul,abs_of_pos bb]
  nlinarith only [mul_le_mul_of_nonneg_left cH bb.le]
 have an:t*o+(B.card:Real)*O<=δ*D:=by
  have hb:(B.card:Real)*O<=β*o:=by
   calc
    _<=(β*q)*O:=mul_le_mul_of_nonneg_right cn bd
    _=_:=by dsimp [O]; field_simp
  have d3:=mul_le_mul_of_nonneg_right (min_le_left t (η*r/(8*P))) bb.le
  have he:δ*D=4*t*o:=by dsimp [D,t]; ring
  rw [he];nlinarith [mul_nonneg ht.le bb.le]
 have hK:(W.card:Real)*O<=((r:Real)/c)*D:=by
  have hW:(W.card:Real)<=(r:Real)*q:=by
   exact_mod_cast (by simpa only [abF] using FiniteField.I8 C)
  calc
   _<=((r:Real)*q)*O:=mul_le_mul_of_nonneg_right hW bd
   _=_:=by dsimp [O,D]; field_simp
 obtain ⟨M,fX,gw,aC⟩:=bY.Ih
  (hm (ι × ZMod q) E) ah J hD bd as ap an hN db ef hK
 refine ⟨M,fX,gw,?_⟩
 have aa:(1-η)*base<=(1-η/4)*((W\B).card:Real):=by
  have h:=mul_le_mul_of_nonneg_left gs (show 0<=1-η/4 by linarith)
  have az:=mul_nonneg bE.le cx.le
  have au:=mul_nonneg (sq_nonneg η) cx.le
  nlinarith only [h,az,au]
 have dm:=aa.trans aC
 apply (mul_le_mul_iff_right₀ ge).mp;change (r:Real)*((1-η)*(q:Real)/(2*P))<=(r:Real)*M.card
 calc
  _=(1-η)*base:=by
   change (r:Real)*((1-η)*(q:Real)/(2*P))=(1-η)*((r:Real)*q/(2*P));ring
  _<=(M.card:Real)*r:=dm
  _=_:=mul_comm _ _
end aR.Slots
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {q:Nat} [NeZero q]
lemma Fh (U:Finset Nat):
  (Finset.univ.filter (λ a:ZMod q=>folded a∈U)).card<=2*U.card:=by
 have t:Finset.univ.filter (λ a:ZMod q=>folded a∈U)⊆
   U.image (λ n:Nat=>(n:ZMod q))∪U.image (λ n:Nat=> -(n:ZMod q)):=by
  intro a J
  have o:=(Finset.mem_filter.mp J).2
  rcases Dl a with h | h
  ·
   exact aaN _ (Finset.mem_image.mpr ⟨folded a,o,h⟩)
  ·
   apply aak
   exact Finset.mem_image.mpr ⟨folded a,o,by rw [h,neg_neg]⟩
 have az:=(K6 t).trans (aaX _ _)
 have au:=Finset.card_image_le (s:=U) (f:=λ n:Nat=>(n:ZMod q))
 have O:=Finset.card_image_le (s:=U) (f:=λ n:Nat=> -(n:ZMod q))
 omega
def qC (P R K c:Nat):Prop:=
 1<=c/\c<=K*R/\P<=(c-1) % R/\(c-1) % R+P< R
def wA (P R K n:Nat):Finset Nat:=by
 classical
 exact (aa1 (n+1)).filter λ c=>¬qC P R K c
def Ac (P R k:Nat):Finset Nat:=
 Xd (k*R+1) (k*R+P)∪Xd ((k+1)*R-P+1) ((k+1)*R)
lemma Q8 {P R:Nat} (hP:P<=R) (k:Nat):
  (Ac P R k).card<=2*P:=by
 have J:P<=(k+1)*R:=hP.trans (Nat.le_mul_of_pos_left R (acH k))
 have t:(Xd (k*R+1) (k*R+P)).card=P:=by rw [Nat.card_Icc]; omega
 have o:(Xd ((k+1)*R-P+1) ((k+1)*R)).card=P:=by rw [Nat.card_Icc]; omega
 have h:=aaX (Xd (k*R+1) (k*R+P))
  (Xd ((k+1)*R-P+1) ((k+1)*R))
 rw [t,o] at h
 exact h.trans_eq (by omega)
lemma Ml {P R K n:Nat} (hR:0< R) (hP:P<=R):
  wA P R K n ⊆ ({0}∪Xd (K*R+1) n)∪
   (aa1 K).biUnion (Ac P R):=by
 classical
 intro c hc;obtain ⟨O,cn⟩:=Finset.mem_filter.mp hc
 have O:c<=n:=by simpa only [Finset.mem_range,Nat.lt_add_one_iff] using O
 by_cases af:c=0
 ·
  subst c;simp
 by_cases ab:K*R< c
 ·
  exact aaN _ (aak _
   (Finset.mem_Icc.mpr ⟨by omega,O⟩))
 have gn:1<=c:=by omega
 have t:c<=K*R:=by omega
 let k:=(c-1)/R
 let m:=(c-1) % R
 have hk:k< K:=by
  apply (Nat.div_lt_iff_lt_mul hR).mpr;omega
 have hm:m< R:=acy _ hR
 have he:c=k*R+m+1:=by
  have h:=aaC (c-1) R
  dsimp [k,m];nlinarith only [h,ab2 gn]
 have o:¬(P<=m/\m+P< R):=by
  intro h;exact cn ⟨gn,t,h⟩
 apply aak;apply Finset.mem_biUnion.mpr;refine ⟨k,Finset.mem_range.mpr hk,?_⟩;dsimp [Ac]
 by_cases a1:m< P
 ·
  apply aaN;apply Finset.mem_Icc.mpr
  constructor<;>omega
 ·
  have aG:R<=m+P:=by
   by_contra hr
   exact o ⟨Nat.le_of_not_gt a1,Nat.lt_of_not_ge hr⟩
  have J:P<=(k+1)*R:=hP.trans (Nat.le_mul_of_pos_left R (acH k))
  apply aak;apply Finset.mem_Icc.mpr
  constructor<;>nlinarith [ab2 J]
lemma K4 {P R K n:Nat} (hR:0< R) (hP:P<=R) (hn:K*R<=n):
  (wA P R K n).card<=1+(n-K*R)+2*K*P:=by
 have aq:=K6 (Ml (K:=K) (n:=n) hR hP)
 have O:=aaX ({0}∪Xd (K*R+1) n)
  ((aa1 K).biUnion (Ac P R))
 have J:=aaX ({0}:Finset Nat) (Xd (K*R+1) n)
 have t:(Xd (K*R+1) n).card=n-K*R:=by rw [Nat.card_Icc]; omega
 have o:((aa1 K).biUnion (Ac P R)).card<=2*K*P:=by
  calc
   _<=∑ k∈aa1 K,(Ac P R k).card:=Zk
   _<=∑ _k∈aa1 K,2*P:=
    S6 (λ k _=>Q8 hP k)
   _=_:=by simp [adf,Nat.mul_left_comm]
 rw [Finset.card_singleton,t] at J;omega
lemma QI {P R K c:Nat} (hR:0< R) (h:qC P R K c):
  (c-1)/R< K:=by
 apply (Nat.div_lt_iff_lt_mul hR).mpr;rcases h with ⟨t,o,_,_⟩;omega
lemma RV {P R K c:Nat} (_hR:0< R) (h:qC P R K c):
  (c-1)/R*R+1+P<=c/\c+P<=((c-1)/R+1)*R:=by
 have he:=aaC (c-1) R
 rcases h with ⟨o,_,J,t⟩
 constructor<;>nlinarith only [he,ab2 o,J,t]
end aR.FiniteField
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {ι J X:Type*} [Fintype ι] [LinearOrder ι] [Fintype J] [Fintype X]
 (L:ι->Nat) [NeZero (period L)] {q:Nat} [NeZero q]
def kW (R K:Nat) (am:Fin K) (i:J->ι) (a:J->ZMod q):Prop:=
 (∀j,FiniteField.chunk R (a j)< K)/\
  (∀j,iG L R (i j) (a j))/\
  Xi (λ j=>FiniteField.chunk R (a j))/\
  ∀j,FiniteField.chunk R (a j)≠ am.val
def g7 (R K:Nat) (i:J->ι) (a:X->J->ZMod q)
  (x:X) (ω:Fin K->aY L):Real:=∏ j,aZ L R K (i j) (a x j) ω
def lZ (R K:Nat) (am:Fin K) (i:J->ι) (a:X->J->ZMod q):Finset X:=by
 classical
 exact Finset.univ.filter λ x=>¬kW L R K am i (a x)
def lH (R K:Nat) (am:Fin K) (i:J->ι) (a:X->J->ZMod q):
  Finset (X × X):=by
 classical
 exact Finset.univ.filter λ z=>¬kW L R K am (ZG i i)
  (ZG (a z.1) (a z.2))
omit [Fintype X] [NeZero (period L)] [NeZero q] in
lemma Lh (R K:Nat) (i:J->ι) (a:X->J->ZMod q)
  (x:X) (ω:Fin K->aY L):
  0<=g7 L R K i a x ω/\g7 L R K i a x ω<=1:=by
 constructor
 ·
  exact Finset.prod_nonneg λ j _=>(jd L R K (i j) (a x j) ω).1
 ·
  exact Finset.prod_le_one₀ (λ j _=>(jd L R K (i j) (a x j) ω).1)
   (λ j _=>(jd L R K (i j) (a x j) ω).2)
lemma qI {κ S:Type*} [Fintype κ] [DecidableEq κ] [Fintype S] [Nonempty S]
  (k:κ) (V:S->Real):aD.mean (λ ω:κ->S=>V (ω k))=aD.mean V:=by
 classical
 have h:=aD.y5 (λ _:Unit=>k)
  (λ a b _=>Subsingleton.elim a b) (λ _:Unit=>V)
 simpa using h
omit [NeZero q] in
lemma Tz [Nonempty X] (R K:Nat) (am:Fin K)
  (i:J->ι) (a:X->J->ZMod q) (V:aY L->Real) (hV:∀u,0<=V u):
  let p:Real:=1/(2*(period L:Real))
  aD.mean (λ ω:Fin K->aY L=>V (ω am)*
   (aD.mean (λ x=>g7 L R K i a x ω)-p^y9 J)^2)<=
   (((lH L R K am i a).card:Real)/(y9 X:Real)^2+
    2*p^y9 J*((lZ L R K am i a).card:Real)/y9 X)*aD.mean V:=by
 classical
 dsimp only
 let p:Real:=1/(2*(period L:Real))
 have hp:0<=p:=by dsimp [p]; positivity
 have ij:p<=1:=by
  have hP:(1:Real)<=period L:=by exact_mod_cast (p8 (period L))
  apply (div_le_one (by positivity:(0:Real)< 2*(period L:Real))).mpr
  linarith
 have bj (x:X) (hx:x∉lZ L R K am i a):
   aD.mean (λ ω:Fin K->aY L=>V (ω am)*g7 L R K i a x ω)=
    p^y9 J*aD.mean (λ ω:Fin K->aY L=>V (ω am)):=by
  have hg:kW L R K am i (a x):=by
   simpa only [lZ,ZD,Kq,true_and,not_not] using hx
  rw [qI]
  have h:=p9 L R K am i (a x) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 V
  change aD.mean (λ ω=>V (ω am)*g7 L R K i a x ω)=
   aD.mean V*p^y9 J at h
  exact h.trans (mul_comm _ _)
 have cl (z:X × X) (hz:z∉lH L R K am i a):
   aD.mean (λ ω:Fin K->aY L=>V (ω am)*
    (g7 L R K i a z.1 ω*g7 L R K i a z.2 ω))=
    (p^y9 J)^2*aD.mean (λ ω:Fin K->aY L=>V (ω am)):=by
  have hg:kW L R K am (ZG i i) (ZG (a z.1) (a z.2)):=by
   simpa only [lH,ZD,Kq,true_and,not_not] using hz
  have h:=p9 L R K am (ZG i i) (ZG (a z.1) (a z.2))
   hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 V
  simp only [Fintype.prod_sum_type,abk,abj,Fintype.card_sum,pow_add] at h
  change aD.mean (λ ω:Fin K->aY L=>V (ω am)*
   (g7 L R K i a z.1 ω*g7 L R K i a z.2 ω))=
    aD.mean V*(p^y9 J*p^y9 J) at h
  rw [qI]
  exact h.trans (by ring)
 have h:=aD.rG
  (λ ω:Fin K->aY L=>V (ω am)) (g7 L R K i a)
  (lZ L R K am i a) (lH L R K am i a)
  (λ ω=>hV (ω am)) (Lh L R K i a) (pow_nonneg hp _)
  (pow_le_one₀ hp ij) bj cl
 rw [qI] at h
 exact h.trans_eq (by ring)
end aR.Slots
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {K E:Type*} [Field K] [AddCommGroup E] [Module K E]
 [Fintype K] [Fintype E] [DecidableEq K] [DecidableEq E]
omit [Fintype K] [DecidableEq E] in
lemma Fw (f g:E→ₗ[K] K) (a:K) (B:Finset K):
  aD.mean (λ x:{y:E//f y=a}=>if g x.1∈B then (1:Real) else 0)=
   (((fiber f a).filter λ x=>g x∈B).card:Real)/(fiber f a).card:=by
 have o:(∑ x:{y:E//f y=a},if g x.1∈B then (1:Real) else 0)=
   (((fiber f a).filter λ x=>g x∈B).card:Real):=by
  rw [<-Finset.sum_subtype (fiber f a) (λ x=>mem_fiber f a x)
   (λ x=>if g x∈B then (1:Real) else 0)]
  simp
 rw [aD.mean,o,<-Ci]
omit [DecidableEq E] in
lemma wZ {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f) (a:K) (B:Finset K):
  aD.mean (λ x:{y:E//f y=a}=>if g x.1∈B then (1:Real) else 0)=
   (B.card:Real)/y9 K:=by
 rw [Fw];exact kH hf bQ a B
omit [DecidableEq E] in
lemma RM {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f) (a v:K) (B:Finset K):
  aD.mean (λ x:{y:E//f y=a}=>if g x.1+v∈B then (1:Real) else 0)=
   (B.card:Real)/y9 K:=by
 let t:=B.image (λ b=>b-v)
 have cB (x:E):g x+v∈B↔g x∈t:=by
  constructor
  ·
   intro o;exact Finset.mem_image.mpr ⟨g x+v,o,add_sub_cancel_right _ _⟩
  ·
   intro o;obtain ⟨b,O,he⟩:=Finset.mem_image.mp o
   have J:g x+v=b:=by rw [<-he]; exact sub_add_cancel _ _
   simpa only [J] using O
 simp only [cB];rw [wZ hf bQ];dsimp [t];rw [Y9 _ sub_left_injective]
omit [DecidableEq E] in
lemma r4 {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f) (a:K) (h:E->K) (B:Finset K):
  aD.mean (λ z:{y:E//f y=a}× {y:E//f y=a}=>
   if g z.1.1+h z.2.1∈B then (1:Real) else 0)=(B.card:Real)/y9 K:=by
 obtain ⟨x,o⟩:=linearForm_surjective hf a
 let _:Nonempty {y:E//f y=a}:=⟨⟨x,o⟩⟩
 rw [aD.Nj,aD.WA];simp only [RM hf bQ,aD.kB]
def cI (f g:E→ₗ[K] K) (B:Finset K):Finset K:=by
 classical
 exact Finset.univ.filter λ a=>∃c:K,g=c • f/\c*a∈B
omit [DecidableEq E] in
lemma lT (f g:E→ₗ[K] K) (B:Finset K) (a:K):
  a∈cI f g B↔∃c:K,g=c • f/\c*a∈B:=by
 classical
 simp [cI]
omit [DecidableEq E] in
lemma oa {f g:E→ₗ[K] K} (hf:f ≠ 0) (hg:g ≠ 0)
  (B:Finset K):(cI f g B).card<=B.card:=by
 classical
 by_cases h:∃c:K,g=c • f
 ·
  obtain ⟨c,o⟩:=h
  have J:=RI hg o
  have aq:(cI f g B).image (λ a=>c*a)⊆ B:=by
   intro y O;obtain ⟨a,t,rfl⟩:=Finset.mem_image.mp O;obtain ⟨d,hd,eF⟩:=(lT f g B a).mp t;rwa [<-TQ hf o hd] at eF
  have a5:=K6 aq
  rwa [Y9 _ (λ x y h=>mul_left_cancel₀ J h)] at a5
 ·
  have he:cI f g B=∅:=by
   apply Finset.eq_empty_iff_forall_notMem.mpr;intro a t;obtain ⟨c,o,_⟩:=(lT f g B a).mp t;exact h ⟨c,o⟩
  rw [he,ZE];exact Nat.zero_le _
omit [DecidableEq E] in
lemma o9 {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (a:K) (B:Finset K) (ha:a∉cI f g B):
  (((fiber f a).filter λ x=>g x∈B).card:Real)/(fiber f a).card<=
   (B.card:Real)/y9 K:=by
 apply j6 hf a B;intro c t o;exact ha ((lT f g B a).mpr ⟨c,t,o⟩)
omit [DecidableEq E] in
lemma kF {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (a:K) (B:Finset K) (ha:a∉cI f g B):
  aD.mean (λ x:{y:E//f y=a}=>if g x.1∈B then (1:Real) else 0)<=
   (B.card:Real)/y9 K:=by
 rw [Fw];exact o9 hf a B ha
end aR.FiniteField
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {q:Nat} [Fact q.Prime] {E:Type*} [AddCommGroup E]
 [Module (ZMod q) E] [Fintype E] [DecidableEq E]
omit [DecidableEq E] in
lemma DA {f g h:E→ₗ[ZMod q] ZMod q}
  (hf:f ≠ 0) {R:Nat} (hR:0< R) (a:ZMod q)
  (hm:a∉cI f (g-h) (b9 q R))
  (hp:a∉cI f (g+h) (b9 q R)):
  aD.mean (λ x:{y:E//f y=a}=>
   if g x.1 ≠ 0/\h x.1 ≠ 0/\chunk R (g x.1)=chunk R (h x.1) then (1:Real) else 0)<=
   2*(2*(R:Real)+1)/q:=by
 classical
 have aU (x:{y:E//f y=a}):
   (if g x.1 ≠ 0/\h x.1 ≠ 0/\chunk R (g x.1)=chunk R (h x.1) then (1:Real) else 0)<=
   (if (g-h) x.1∈b9 q R then 1 else 0)+
    (if (g+h) x.1∈b9 q R then 1 else 0):=by
  by_cases o:g x.1 ≠ 0/\h x.1 ≠ 0/\chunk R (g x.1)=chunk R (h x.1)
  ·
   have t:=j7 hR o.1 o.2.1 o.2.2
   simp only [o,LinearMap.sub_apply,LinearMap.add_apply]
   rcases t with t | t<;>simp [t]<;>split_ifs<;>norm_num
  ·
   simp only [o,ite_false]
   split_ifs<;>norm_num
 have e7:=kF hf a (b9 q R) hm
 have J:=kF hf a (b9 q R) hp
 have O:=aD.j5 aU
 rw [aD.VJ] at O
 have a5:((b9 q R).card:Real)<=2*(R:Real)+1:=by
  exact_mod_cast qX (q:=q) R
 have hq:(0:Real)< q:=by exact_mod_cast (Fact.out:q.Prime).pos
 have ej:=div_le_div_of_nonneg_right a5 hq.le
 simp only [abF] at e7 J;rw [mul_div_assoc];linarith only [O,e7,J,ej]
omit [DecidableEq E] in
lemma j8 {f g:E→ₗ[ZMod q] ZMod q}
  (hf:f ≠ 0) (bQ:∀c:ZMod q,g ≠ c • f) (h:E->ZMod q)
  {R:Nat} (hR:0< R) (a:ZMod q):
  aD.mean (λ z:{y:E//f y=a}× {y:E//f y=a}=>
   if g z.1.1 ≠ 0/\h z.2.1 ≠ 0/\chunk R (g z.1.1)=chunk R (h z.2.1)
    then (1:Real) else 0)<=2*(2*(R:Real)+1)/q:=by
 classical
 have aU (z:{y:E//f y=a}× {y:E//f y=a}):
   (if g z.1.1 ≠ 0/\h z.2.1 ≠ 0/\chunk R (g z.1.1)=chunk R (h z.2.1) then (1:Real) else 0)<=
   (if g z.1.1-h z.2.1∈b9 q R then 1 else 0)+
    (if g z.1.1+h z.2.1∈b9 q R then 1 else 0):=by
  by_cases o:g z.1.1 ≠ 0/\h z.2.1 ≠ 0/\chunk R (g z.1.1)=chunk R (h z.2.1)
  ·
   have t:=j7 hR o.1 o.2.1 o.2.2
   simp only [o]
   rcases t with t | t<;>simp [t]<;>split_ifs<;>norm_num
  ·
   simp only [o,ite_false]
   split_ifs<;>norm_num
 have e7:=r4 hf bQ a (λ x=> -h x) (b9 q R)
 have J:=r4 hf bQ a h (b9 q R)
 have O:=aD.j5 aU
 rw [aD.VJ] at O
 have a5:((b9 q R).card:Real)<=2*(R:Real)+1:=by
  exact_mod_cast qX (q:=q) R
 have hq:(0:Real)< q:=by exact_mod_cast (Fact.out:q.Prime).pos
 have ej:=div_le_div_of_nonneg_right a5 hq.le
 simp only [abF,<-sub_eq_add_neg] at e7 J;rw [mul_div_assoc];linarith only [O,e7,J,ej]
omit [Fintype E] [DecidableEq E] in
lemma uW {g h:E→ₗ[ZMod q] ZMod q}
  (iu:∀c:ZMod q,h ≠ c • g):g+h ≠ 0:=by
 intro he;apply iu (-1)
 have o:h= -g:=eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using he)
 rw [o];ext x;simp only [acV,LinearMap.neg_apply,smul_eq_mul,neg_mul,one_mul]
omit [Fintype E] [DecidableEq E] in
lemma uY {g h:E→ₗ[ZMod q] ZMod q}
  (iu:∀c:ZMod q,h ≠ c • g):g-h ≠ 0:=by
 intro he;apply iu 1;simpa only [one_smul] using (sub_eq_zero.mp he).symm
end aR.FiniteField
noncomputable section
open scoped BigOperators Classical
namespace aR.Slots
lemma jF {X:Type*} [Fintype X] {P Q:X->Prop}
  [DecidablePred P] [DecidablePred Q] (h:∀x,P x↔Q x):
  aD.mean (λ x=>if P x then (1:Real) else 0)=
   aD.mean (λ x=>if Q x then 1 else 0):=by
 apply congrArg aD.mean;funext x
 exact ite_congr (propext (h x)) (λ _=>rfl) (λ _=>rfl)
private lemma Ud {X T:Type*} [Fintype T]
  (B:X->Prop) (A:T->X->Prop) (h:∀x,B x->∃t,A t x) (x:X):
  (if B x then (1:Real) else 0)<=∑ t,if A t x then 1 else 0:=by
 by_cases o:B x
 ·
  obtain ⟨t,J⟩:=h x o
  simpa only [o,J,ite_true] using
   (Yz (f:=λ u=>if A u x then (1:Real) else 0)
    (λ u (_:u∈(Zt:Finset T))=>
    by split_ifs<;>norm_num) (Kq t))
 ·
  simp only [o,ite_false]
  exact aaf (λ _ _=>by split_ifs<;>norm_num)
variable {ι J X:Type*} [Fintype ι] [LinearOrder ι] [Fintype J] [Fintype X]
 (L:ι->Nat) [NeZero (period L)] {q:Nat} [NeZero q]
private def kT (R K:Nat) (am:Fin K) (a:X->J->ZMod q):
  (J ⊕ (J × J)⊕ J)->X->Prop
 | .inl j,x=>¬FiniteField.qC (period L) R K (FiniteField.folded (a x j))
 | .inr (.inl (j,l)),x=>j ≠ l/\a x j ≠ 0/\a x l ≠ 0/\
   FiniteField.chunk R (a x j)=FiniteField.chunk R (a x l)
 | .inr (.inr j),x=>a x j ≠ 0/\FiniteField.chunk R (a x j)=am.val
omit [Fintype X] [NeZero (period L)] [NeZero q] in
private lemma Vq {R K:Nat} (hR:0< R) (am:Fin K)
  (i:J->ι) (hi:∀j,0< L (i j)) (a:X->J->ZMod q) (x:X)
  (hx:¬kW L R K am i (a x)):
  ∃t,kT L R K am a t x:=by
 by_cases o:∀j,FiniteField.qC (period L) R K (FiniteField.folded (a x j))
 ·
  have O (j:J):a x j ≠ 0:=by
   intro h
   have h1:=(o j).1
   simp [h] at h1
  by_cases he:Xi (λ j=>FiniteField.chunk R (a x j))
  ·
   by_cases ha:∀j,FiniteField.chunk R (a x j)≠ am.val
   ·
    apply aaz;apply hx
    refine ⟨λ j=>FiniteField.QI hR (o j),?_,he,ha⟩
    intro j
    have hm:=FiniteField.RV hR (o j)
    exact T8 L R (i j) (hi j) (a x j) hm.1 hm.2
   ·
    obtain ⟨j,hj⟩:=not_forall.mp ha;exact ⟨.inr (.inr j),O j,not_not.mp hj⟩
  ·
   obtain ⟨j,l,gk,a6⟩:=Function.not_injective_iff.mp he;exact ⟨.inr (.inl (j,l)),a6,O j,O l,gk⟩
 ·
  obtain ⟨j,hj⟩:=not_forall.mp o;exact ⟨.inl j,hj⟩
omit [NeZero (period L)] [NeZero q] in
theorem r8 {R K:Nat} (hR:0< R) (am:Fin K)
  (i:J->ι) (hi:∀j,0< L (i j)) (a:X->J->ZMod q)
  {b c:Real} (hc:0<=c)
  (hsite:∀j,aD.mean (λ x=>
   if¬FiniteField.qC (period L) R K (FiniteField.folded (a x j)) then 1 else 0)<=b)
  (dt:∀j l,j ≠ l->aD.mean (λ x=>
   if a x j ≠ 0/\a x l ≠ 0/\FiniteField.chunk R (a x j)=FiniteField.chunk R (a x l)
    then 1 else 0)<=c)
  (hanchor:∀j,aD.mean (λ x=>
   if a x j ≠ 0/\FiniteField.chunk R (a x j)=am.val then 1 else 0)<=c):
  ((lZ L R K am i a).card:Real)/y9 X<=
   y9 J*b+((y9 J:Real)^2+y9 J)*c:=by
 have h:aD.mean (λ x=>if¬kW L R K am i (a x) then 1 else 0)<=
   aD.mean (λ x=>∑ t,if kT L R K am a t x then 1 else 0):=by
  apply aD.j5;intro x
  have hx:=Ud (λ x=>¬kW L R K am i (a x))
   (kT L R K am a) (Vq L hR am i hi a) x
  by_cases o:¬kW L R K am i (a x)<;>simpa only [o,ite_true,ite_false] using hx
 have hm:aD.mean (λ x=>if¬kW L R K am i (a x) then 1 else 0)=
   ((lZ L R K am i a).card:Real)/y9 X:=by
  simpa only [lZ,ZD,Kq,true_and]
   using aD.B7 (lZ L R K am i a)
 rw [aD.Xt] at h
 let bound:(J ⊕ (J × J)⊕ J)->Real:=ZG (λ _=>b) (λ _=>c)
 have O:∑ t,aD.mean (λ x=>if kT L R K am a t x then 1 else 0)<=
   ∑ t,bound t:=by
  apply S6;intro t _;rcases t with j | ⟨j,l⟩ | j
  ·
   exact (jF (P:=λ x=>kT L R K am a (.inl j) x)
    (Q:=λ x=>¬FiniteField.qC (period L) R K (FiniteField.folded (a x j)))
    (λ _=>Iff.rfl)).le.trans (hsite j)
  ·
   by_cases he:j=l
   ·
    simp only [kT,he,ne_eq,not_true_eq_false,false_and,ite_false,
     aD.mean,aaM,zero_div]
    exact hc
   ·
    exact (jF
     (P:=λ x=>kT L R K am a (.inr (.inl (j,l))) x)
     (Q:=λ x=>a x j ≠ 0/\a x l ≠ 0/\
      FiniteField.chunk R (a x j)=FiniteField.chunk R (a x l))
     (λ _=>⟨And.right,λ h=>⟨he,h⟩⟩)).le.trans (dt j l he)
  ·
   exact (jF (P:=λ x=>kT L R K am a (.inr (.inr j)) x)
    (Q:=λ x=>a x j ≠ 0/\FiniteField.chunk R (a x j)=am.val)
    (λ _=>Iff.rfl)).le.trans (hanchor j)
 refine hm.symm.trans_le (h.trans (O.trans_eq ?_))
 simp only [bound,acW,abk,abj,
  Xg,Xm,Fintype.card_sum,aaw,
  nsmul_eq_mul,abA,ZU]
 ring
end aR.Slots
end
noncomputable section
open scoped BigOperators Classical
namespace aR.Slots
def f8 (P R K q:Nat):Real:=
 (2:Real)*(1+(q/2 - K*R:Nat)+2*K*P)/q
def e4 (R q:Nat):Real:=2*(2*(R:Real)+1)/q
lemma lB (P R K q:Nat):0<=f8 P R K q:=by
 unfold f8
 positivity
lemma g4 (R q:Nat):0<=e4 R q:=by
 unfold e4
 positivity
private lemma Xw {X Y:Type*} [Fintype X] [Fintype Y] [Nonempty Y] (F:X->Real):
  aD.mean (λ z:X × Y=>F z.1)=aD.mean F:=by
 rw [aD.Nj];simp only [aD.kB]
private lemma Yw {X Y:Type*} [Fintype X] [Fintype Y] [Nonempty X] (F:Y->Real):
  aD.mean (λ z:X × Y=>F z.2)=aD.mean F:=by
 rw [aD.Nj]
 change aD.mean (λ _:X=>aD.mean F)=aD.mean F
 exact aD.kB _
private lemma Nc {X Y:Type*} [Fintype X] [Fintype Y] [Nonempty Y]
  {F:X->Real} {b:Real} (h:aD.mean F<=b):
  aD.mean (λ z:X × Y=>F z.1)<=b:=(Xw F).le.trans h
private lemma M8 {X Y:Type*} [Fintype X] [Fintype Y] [Nonempty X]
  {F:Y->Real} {b:Real} (h:aD.mean F<=b):
  aD.mean (λ z:X × Y=>F z.2)<=b:=(Yw F).le.trans h
variable {q:Nat} [Fact q.Prime] {E:Type*} [AddCommGroup E]
 [Module (ZMod q) E] [Fintype E] [DecidableEq E]
omit [DecidableEq E] in
lemma Kh {f g:E→ₗ[ZMod q] ZMod q} (hf:f ≠ 0)
  (bQ:∀c:ZMod q,g ≠ c • f) {P R K:Nat}
  (hR:0< R) (hP:P<=R) (hK:K*R<=q/2) (a:ZMod q):
  aD.mean (λ x:{y:E//f y=a}=>
   if¬FiniteField.qC P R K (FiniteField.folded (g x.1)) then 1 else 0)<=
   f8 P R K q:=by
 let U:=FiniteField.wA P R K (q/2)
 let B:Finset (ZMod q):=Finset.univ.filter (λ z=>FiniteField.folded z∈U)
 have t (z:ZMod q):z∈B↔¬FiniteField.qC P R K (FiniteField.folded z):=by
  simp only [B,U,ZD,Kq,true_and,
   FiniteField.wA,Finset.mem_range]
  exact and_iff_right (adg (FiniteField.Vk z))
 have hm:=FiniteField.wZ hf bQ a B
 simp only [t,abF] at hm;rw [hm]
 have o:B.card<=2*(1+(q/2 - K*R)+2*K*P):=
  (FiniteField.Fh U).trans
   (Nat.mul_le_mul_left 2 (FiniteField.K4 hR hP hK))
 apply div_le_div_of_nonneg_right _ (VO q);exact_mod_cast o
omit [DecidableEq E] in
lemma A9 {f g:E→ₗ[ZMod q] ZMod q} (hf:f ≠ 0)
  (bQ:∀c:ZMod q,g ≠ c • f) {R:Nat} (hR:0< R)
  (a:ZMod q) (ha:a ≠ 0):
  aD.mean (λ x:{y:E//f y=a}=>
   if g x.1 ≠ 0/\FiniteField.chunk R (g x.1)=FiniteField.chunk R a then 1 else 0)<=
   e4 R q:=by
 obtain ⟨x,t⟩:=FiniteField.linearForm_surjective hf a
 let _:Nonempty {y:E//f y=a}:=⟨⟨x,t⟩⟩
 have h:=FiniteField.j8 hf bQ (λ _=>a) hR a
 have o:=(Xw (Y:={y:E//f y=a}) (λ x:{y:E//f y=a}=>
  if g x.1 ≠ 0/\a ≠ 0/\FiniteField.chunk R (g x.1)=FiniteField.chunk R a
   then (1:Real) else 0)).symm.le.trans h
 exact (jF (P:=λ x:{y:E//f y=a}=>
   g x.1 ≠ 0/\FiniteField.chunk R (g x.1)=FiniteField.chunk R a)
  (Q:=λ x:{y:E//f y=a}=>
   g x.1 ≠ 0/\a ≠ 0/\FiniteField.chunk R (g x.1)=FiniteField.chunk R a)
  (λ _=>⟨λ h=>⟨h.1,ha,h.2⟩,λ h=>⟨h.1,h.2.2⟩⟩)).le.trans o
variable {ι J:Type*} [Fintype ι] [LinearOrder ι] [Fintype J]
 (L:ι->Nat) [NeZero (period L)]
omit [NeZero (period L)] in
omit [DecidableEq E] in
theorem EW {f:E→ₗ[ZMod q] ZMod q} (hf:f ≠ 0)
  (g:J->E→ₗ[ZMod q] ZMod q) (bQ:∀j (c:ZMod q),g j ≠ c • f)
  {R K:Nat} (hR:0< R) (hP:period L<=R) (hK:K*R<=q/2)
  (a:ZMod q) (ha:a ≠ 0) (am:Fin K) (hka:FiniteField.chunk R a=am.val)
  (i:J->ι) (hi:∀j,0< L (i j))
  (dy:∀j l,j ≠ l->
   a∉FiniteField.cI f (g j - g l) (FiniteField.b9 q R)/\
   a∉FiniteField.cI f (g j+g l) (FiniteField.b9 q R)):
  let b:=f8 (period L) R K q
  let c:=e4 R q
  let m:Real:=y9 J
  let s:=λ (x:{y:E//f y=a}) j=>g j x.1
  ((lZ L R K am i s).card:Real)/y9 {y:E//f y=a}<=
   m*b+(m^2+m)*c/\
  ((lH L R K am i s).card:Real)/(y9 {y:E//f y=a}:Real)^2<=
   2*m*b+(4*m^2+2*m)*c:=by
 dsimp only;obtain ⟨x,hx⟩:=FiniteField.linearForm_surjective hf a
 let _:Nonempty {y:E//f y=a}:=⟨⟨x,hx⟩⟩
 let s:=λ (x:{y:E//f y=a}) j=>g j x.1
 have hs (j:J):=Kh hf (bQ j) hR hP hK a
 have hp (j l:J) (gk:j ≠ l):=
  FiniteField.DA hf hR a (dy j l gk).1 (dy j l gk).2
 have eF (j:J):=A9 hf (bQ j) hR a ha
 simp only [hka] at eF;constructor
 ·
  exact r8 L hR am i hi s (g4 R q) hs hp eF
 ·
  let du:=λ z:{y:E//f y=a}× {y:E//f y=a}=>
   ZG (s z.1) (s z.2)
  have bS (j:J ⊕ J):aD.mean (λ z=>
    if¬FiniteField.qC (period L) R K (FiniteField.folded (du z j)) then 1 else 0)<=
    f8 (period L) R K q:=by
   cases j with
   | inl j=>exact Nc (hs j)
   | inr j=>exact M8 (hs j)
  have ha₂ (j:J ⊕ J):aD.mean (λ z=>
    if du z j ≠ 0/\FiniteField.chunk R (du z j)=am.val then 1 else 0)<=
    e4 R q:=by
   cases j with
   | inl j=>exact Nc (eF j)
   | inr j=>exact M8 (eF j)
  have eQ (j l:J ⊕ J) (a6:j ≠ l):aD.mean (λ z=>
    if du z j ≠ 0/\du z l ≠ 0/\FiniteField.chunk R (du z j)=FiniteField.chunk R (du z l)
     then 1 else 0)<=e4 R q:=by
   rcases j with j | j<;>rcases l with l | l
   ·
    exact Nc (hp j l (λ h=>a6 (congrArg Sum.inl h)))
   ·
    exact FiniteField.j8 hf (bQ j) (g l) hR a
   ·
    exact (jF
     (P:=λ z:{y:E//f y=a}× {y:E//f y=a}=>
      g j z.2.val ≠ 0/\g l z.1.val ≠ 0/\
      FiniteField.chunk R (g j z.2.val)=FiniteField.chunk R (g l z.1.val))
     (Q:=λ z:{y:E//f y=a}× {y:E//f y=a}=>
      g l z.1.val ≠ 0/\g j z.2.val ≠ 0/\
      FiniteField.chunk R (g l z.1.val)=FiniteField.chunk R (g j z.2.val))
     (λ _=>⟨λ h=>⟨h.2.1,h.1,h.2.2.symm⟩,
      λ h=>⟨h.2.1,h.1,h.2.2.symm⟩⟩)).le.trans
      (FiniteField.j8 hf (bQ l) (g j) hR a)
   ·
    exact M8 (hp j l (λ h=>a6 (congrArg Sum.inr h)))
  have h:=r8 L hR am (ZG i i)
   (λ j=>by cases j<;>exact hi _) du (g4 R q) bS eQ ha₂
  simp only [aaw,Fintype.card_sum,ZU,abA] at h;rw [<-pow_two] at h;change ((lH L R K am i s).card:Real)/_<=_ at h
  exact h.trans_eq (by ring)
end aR.Slots
end
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {q:Nat} [Fact q.Prime] {E:Type*} [AddCommGroup E]
 [Module (ZMod q) E] [Fintype E] [DecidableEq E]
 {ι:Type*} [Fintype ι] [DecidableEq ι]
def e9 (f:ι->E→ₗ[ZMod q] ZMod q) (i:ι) (R:Nat):Finset (ZMod q):=by
 classical
 exact Finset.univ.biUnion λ j=>Finset.univ.biUnion λ l=>if j=l then ∅ else
  FiniteField.cI (f i) (f j - f l) (FiniteField.b9 q R)∪
  FiniteField.cI (f i) (f j+f l) (FiniteField.b9 q R)
omit [DecidableEq E] in
lemma Eo (f:ι->E→ₗ[ZMod q] ZMod q) (i:ι) (R:Nat)
  {a:ZMod q} (ha:a∉e9 f i R) {j l:ι} (gk:j ≠ l):
  a∉FiniteField.cI (f i) (f j - f l) (FiniteField.b9 q R)/\
  a∉FiniteField.cI (f i) (f j+f l) (FiniteField.b9 q R):=by
 classical
 have o:
   FiniteField.cI (f i) (f j - f l) (FiniteField.b9 q R)∪
   FiniteField.cI (f i) (f j+f l) (FiniteField.b9 q R)⊆
   e9 f i R:=by
  intro z t;apply Finset.mem_biUnion.mpr;refine ⟨j,Kq _,Finset.mem_biUnion.mpr ⟨l,Kq _,?_⟩⟩;simpa only [gk,ite_false] using t
 exact ⟨λ h=>ha (o (aaN _ h)),
  λ h=>ha (o (aak _ h))⟩
omit [DecidableEq E] in
theorem zX (f:ι->E→ₗ[ZMod q] ZMod q)
  (a6:∀i,f i ≠ 0) (bP:Pairwise (λ i j=>∀c:ZMod q,f j ≠ c • f i))
  (i:ι) (R:Nat):
  (e9 f i R).card<=2*(y9 ι)^2*(2*R+1):=by
 classical
 have o (j l:ι):
   (if j=l then ∅ else
    FiniteField.cI (f i) (f j - f l) (FiniteField.b9 q R)∪
    FiniteField.cI (f i) (f j+f l) (FiniteField.b9 q R)).card<=
    2*(2*R+1):=by
  by_cases h:j=l
  ·
   simp only [h,ite_true,ZE];omega
  ·
   rw [ite_eq_right h]
   have hm:=FiniteField.oa (a6 i)
    (FiniteField.uY (bP h)) (FiniteField.b9 q R)
   have hp:=FiniteField.oa (a6 i)
    (FiniteField.uW (bP h)) (FiniteField.b9 q R)
   have t:=FiniteField.qX (q:=q) R
   exact (aaX _ _).trans (by omega)
 calc
  _<=∑ j:ι,(Finset.univ.biUnion λ l=>if j=l then ∅ else
    FiniteField.cI (f i) (f j - f l) (FiniteField.b9 q R)∪
    FiniteField.cI (f i) (f j+f l) (FiniteField.b9 q R)).card:=
   Zk
  _<=∑ _j:ι,∑ _l:ι,2*(2*R+1):=by
   apply S6;intro j _
   exact Finset.card_biUnion_le.trans (S6 (λ l _=>o j l))
  _=_:=by simp only [Xg,Xm,nsmul_eq_mul,Nat.cast_id]; ring
end aR.Slots
end
noncomputable section
open scoped BigOperators
namespace aR.Slots
def gI (r P R K q:Nat):Real:=
 4*(r:Real)*f8 P R K q+
  (6*(r:Real)^2+4*r)*e4 R q
lemma wR (r P R K q:Nat):0<=gI r P R K q:=by
 unfold gI
 exact add_nonneg (mul_nonneg (by positivity) (lB _ _ _ _))
  (mul_nonneg (by positivity) (g4 _ _))
lemma OJ {m r:Nat} (h:m<=r) (P R K q:Nat):
  gI m P R K q<=gI r P R K q:=by
 have o:(m:Real)<=r:=by exact_mod_cast h
 have t:(m:Real)^2<=(r:Real)^2:=pow_le_pow_left₀ (VO _) o 2
 unfold gI
 exact add_le_add
  (mul_le_mul_of_nonneg_right (by nlinarith only [o]) (lB _ _ _ _))
  (mul_le_mul_of_nonneg_right (by nlinarith only [o,t]) (g4 _ _))
private lemma TA {m:Nat} {b c u v p:Real}
  (hb:0<=b) (hc:0<=c) (hp:0<=p) (ij:p<=1)
  (hu:u<=m*b+((m:Real)^2+m)*c)
  (hv:v<=2*m*b+(4*(m:Real)^2+2*m)*c):
  v+2*p^m*u<=4*m*b+(6*(m:Real)^2+4*m)*c:=by
 have hM:0<=(m:Real)*b+((m:Real)^2+m)*c:=by positivity
 have hm:=mul_le_mul_of_nonneg_left hu (by positivity:0<=2*p^m)
 have o:=mul_le_mul_of_nonneg_right (pow_le_one₀ hp ij:p^m<=1)
  (mul_nonneg (by norm_num:(0:Real)<=2) hM)
 nlinarith only [hv,hm,o]
variable {q:Nat} [Fact q.Prime] {E:Type*} [AddCommGroup E]
 [Module (ZMod q) E] [Fintype E] [DecidableEq E]
 {ι:Type*} [Fintype ι] [LinearOrder ι] (L:ι->Nat) [NeZero (period L)]
omit [LinearOrder ι] in
lemma fD:0< 1/(2*(period L:Real))/\
  1/(2*(period L:Real))<=1:=by
 have hP:(1:Real)<=period L:=by exact_mod_cast p8 (period L)
 constructor
 ·
  positivity
 ·
  apply (div_le_one (by positivity:(0:Real)< 2*(period L:Real))).mpr
  linarith only [hP]
omit [Fact (Nat.Prime q)] in
lemma Ez (R K:Nat) (i:ι) (a:ZMod q):
  aD.mean (λ ω:Fin K->aY L=>aZ L R K i a ω)<=
   1/(2*(period L:Real)):=by
 classical
 by_cases o:FiniteField.chunk R a< K
 ·
  have he:(λ ω:Fin K->aY L=>aZ L R K i a ω)=
    (λ ω=>e5 L R i a (ω ⟨FiniteField.chunk R a,o⟩)):=by
   funext ω;exact g5 L R K i a o ω
  rw [he,qI]
  by_cases hm:iG L R i a
  ·
   exact (n8 L R i a hm).le
  ·
   have he:e5 L R i a=λ _=>0:=by funext u; simp [e5,hm]
   rw [he,aD.kB];exact (fD L).1.le
 ·
  have he:(λ ω:Fin K->aY L=>aZ L R K i a ω)=λ _=>0:=by
   funext ω;simp [aZ,o]
  rw [he,aD.kB];exact (fD L).1.le
omit [DecidableEq E] in
lemma Cr
  (f:ι->E→ₗ[ZMod q] ZMod q) (a6:∀i,f i ≠ 0)
  (bP:Pairwise (λ i j=>∀c:ZMod q,f j ≠ c • f i))
  {R K:Nat} (hR:0< R) (hP:period L<=R) (hK:K*R<=q/2)
  (hL:∀i,0< L i) (i:ι) (a:ZMod q) (ha:a ≠ 0)
  (dy:a∉e9 f i R) (hk:FiniteField.chunk R a< K)
  (hm:iG L R i a):
  aD.mean (λ ω:Fin K->aY L=>aZ L R K i a ω*
   (f6 L R K f i a ω -
    (1/(2*(period L:Real)))^(y9 ι - 1))^2)<=
   gI (y9 ι) (period L) R K q*(1/(2*(period L:Real))):=by
 classical
 obtain ⟨x,hx⟩:=FiniteField.linearForm_surjective (a6 i) a
 let _:Nonempty {y:E//f i y=a}:=⟨⟨x,hx⟩⟩
 let o:Fin K:=⟨FiniteField.chunk R a,hk⟩
 let s:=λ (x:{y:E//f i y=a}) (j:{j:ι//j ≠ i})=>f j.val x.val
 let p:Real:=1/(2*(period L:Real))
 have a5:y9 {j:ι//j ≠ i}=y9 ι - 1:=by simp
 have t:=EW L (a6 i) (λ j:{j:ι//j ≠ i}=>f j.val)
  (λ j=>bP (Ne.symm j.property)) hR hP hK a ha o rfl (λ j=>j.val)
  (λ j=>hL j.val) (λ j l h=>Eo f i R dy
   (λ he=>h (aal he)))
 dsimp only at t
 have hV (u:aY L):0<=e5 L R i a u:=by
  unfold e5
  split_ifs<;>norm_num
 have J:=Tz L R K o (λ j:{j:ι//j ≠ i}=>j.val) s
  (e5 L R i a) hV
 dsimp only at J;rw [n8 L R i a hm] at J
 have O:=TA (lB (period L) R K q)
  (g4 R q) (fD L).1.le
  (fD L).2 t.1 t.2
 have he:aD.mean (λ ω:Fin K->aY L=>aZ L R K i a ω*
   (f6 L R K f i a ω - p^(y9 ι - 1))^2)=
   aD.mean (λ ω:Fin K->aY L=>e5 L R i a (ω o)*
    (aD.mean (λ x=>g7 L R K (λ j:{j:ι//j ≠ i}=>j.val) s x ω) -
     p^y9 {j:ι//j ≠ i})^2):=by
  apply congrArg aD.mean;funext ω;rw [g5 L R K i a hk,a5];rfl
 rw [he];apply J.trans
 have fP:=O.trans
  (OJ (Fintype.card_subtype_le (λ j:ι=>j ≠ i)) (period L) R K q)
 simpa only [mul_div_assoc] using
  mul_le_mul_of_nonneg_right fP (fD L).1.le
omit [DecidableEq E] [NeZero (period L)] in
private lemma Ij (R K:Nat) (f:ι->E→ₗ[ZMod q] ZMod q)
  (t:Real) (i:ι) (a:ZMod q) (ω:Fin K->aY L):
  (if (i,a)∈c8 L R K f t ω then (1:Real) else 0)<=
   aZ L R K i a ω:=by
 classical
 by_cases h:(i,a)∈c8 L R K f t ω
 ·
  have o:=((jt L R K f t ω i a).mp h).1
  simp only [h,ite_true,o,le_refl]
 ·
  simpa only [h,ite_false] using (jd L R K i a ω).1
omit [DecidableEq E] in
lemma Kd
  (f:ι->E→ₗ[ZMod q] ZMod q) (a6:∀i,f i ≠ 0)
  (bP:Pairwise (λ i j=>∀c:ZMod q,f j ≠ c • f i))
  {R K:Nat} (hR:0< R) (hP:period L<=R) (hK:K*R<=q/2)
  (hL:∀i,0< L i) {t:Real} (ht:0< t) (i:ι) (a:ZMod q)
  (dy:a∉e9 f i R):
  aD.mean (λ ω:Fin K->aY L=>
   if (i,a)∈c8 L R K f t ω then (1:Real) else 0)<=
   gI (y9 ι) (period L) R K q*
    (1/(2*(period L:Real)))/t^2:=by
 classical
 have hb:=wR (y9 ι) (period L) R K q
 have hp:=(fD L).1
 have aN:(0:Real)<=gI (y9 ι) (period L) R K q*
   (1/(2*(period L:Real)))/t^2:=by positivity
 by_cases O:FiniteField.chunk R a< K
 ·
  by_cases hm:iG L R i a
  ·
   have o:a ≠ 0:=by
    intro o
    have hh:=hm.1
    have hz:=Db L i (hL i)
    simp [o,FiniteField.chunk] at hh;linarith only [hh,hz]
   apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr;rw [mul_comm,<-aD.g6]
   apply (aD.j5 ?_).trans
    (Cr L f a6 bP hR hP hK hL i a o dy O hm)
   intro ω
   by_cases hv:(i,a)∈c8 L R K f t ω
   ·
    obtain ⟨J,dw⟩:=(jt L R K f t ω i a).mp hv;simp only [hv,ite_true,mul_one,J,one_mul]
    have hs:=mul_self_le_mul_self ht.le dw
    simpa only [<-pow_two,sq_abs] using hs
   ·
    simp only [hv,ite_false,mul_zero];exact mul_nonneg (jd L R K i a ω).1 (sq_nonneg _)
  ·
   have fM (ω:Fin K->aY L):(i,a)∉c8 L R K f t ω:=by
    intro h
    have o:=((jt L R K f t ω i a).mp h).1
    simp [aZ,O,e5,hm] at o
   simpa only [fM,ite_false,aD.kB] using aN
 ·
  have fM (ω:Fin K->aY L):(i,a)∉c8 L R K f t ω:=by
   intro h
   have o:=((jt L R K f t ω i a).mp h).1
   simp [aZ,O] at o
  simpa only [fM,ite_false,aD.kB] using aN
omit [DecidableEq E] in
theorem wJ
  (f:ι->E→ₗ[ZMod q] ZMod q) (a6:∀i,f i ≠ 0)
  (bP:Pairwise (λ i j=>∀c:ZMod q,f j ≠ c • f i))
  {R K:Nat} (hR:0< R) (hP:period L<=R) (hK:K*R<=q/2)
  (hL:∀i,0< L i) {t:Real} (ht:0< t):
  ∃ω:Fin K->aY L,
   ((c8 L R K f t ω).card:Real)<=
    (y9 ι:Real)*(1/(2*(period L:Real)))*
     (2*(y9 ι:Real)^2*(2*R+1)+
      q*gI (y9 ι) (period L) R K q/t^2):=by
 classical
 let p:Real:=1/(2*(period L:Real))
 let C:=gI (y9 ι) (period L) R K q*p/t^2
 have hp:0<=p:=(fD L).1.le
 have hC:0<=C:=div_nonneg
  (mul_nonneg (wR _ _ _ _ _) hp) (sq_nonneg t)
 have O (i:ι) (a:ZMod q):
   aD.mean (λ ω:Fin K->aY L=>
    if (i,a)∈c8 L R K f t ω then (1:Real) else 0)<=
    (if a∈e9 f i R then p else 0)+C:=by
  by_cases J:a∈e9 f i R
  ·
   have h:=(aD.j5 (Ij L R K f t i a)).trans
    (Ez L R K i a)
   simp only [J,ite_true];exact h.trans (le_add_of_nonneg_right hC)
  ·
   simp only [J,ite_false,zero_add];exact Kd L f a6 bP hR hP hK hL ht i a J
 have a5 (ω:Fin K->aY L):
   ((c8 L R K f t ω).card:Real)=
    ∑ v:ι × ZMod q,if v∈c8 L R K f t ω then (1:Real) else 0:=by
  simp
 have bB:aD.mean (λ ω:Fin K->aY L=>
   ((c8 L R K f t ω).card:Real))<=
    (y9 ι:Real)*p*(2*(y9 ι:Real)^2*(2*R+1)+
     q*gI (y9 ι) (period L) R K q/t^2):=by
  simp only [a5,aD.Xt,Zo]
  calc
   _<=∑ i:ι,∑ a:ZMod q,((if a∈e9 f i R then p else 0)+C):=
    S6 (λ i _=>S6 (λ a _=>O i a))
   _=∑ i:ι,(((e9 f i R).card:Real)*p+q*C):=by
    apply UG rfl;intro i _;simp [XL,abF]
   _<=∑ _i:ι,((2*(y9 ι:Real)^2*(2*R+1))*p+q*C):=by
    apply S6;intro i _;refine add_le_add ?_ le_rfl;apply mul_le_mul_of_nonneg_right _ hp;exact_mod_cast zX f a6 bP i R
   _=_:=by
    simp only [Xg,Xm,nsmul_eq_mul];dsimp [C];ring
 obtain ⟨ω,o⟩:=aD.Vr (λ ω:Fin K->aY L=>
  ((c8 L R K f t ω).card:Real))
 exact ⟨ω,o.trans bB⟩
end aR.Slots
end
noncomputable section
open Filter
open scoped BigOperators
namespace aR.Slots
def chunks (q R:Nat):Nat:=(q-1)/(2*R)
lemma v9 {q R:Nat} (hq:0< q) (hR:0< R):
  2*chunks q R*R< q/\q<=2*chunks q R*R+2*R:=by
 have t:=acy (q-1) (by omega:0< 2*R)
 have he:=aaC (q-1) (2*R)
 dsimp [chunks]
 have o:=Nat.div_mul_le_self (q-1) (2*R)
 constructor<;>nlinarith [o,ab2 (show 1<=q by omega)]
lemma w8 {q R:Nat} (hq:0< q) (hR:0< R):
  (q:Real)/2-R<=(chunks q R:Real)*R/\
   (chunks q R:Real)*R<=(q:Real)/2:=by
 have h:=v9 hq hR
 have t:(2:Real)*chunks q R*R< q:=by exact_mod_cast h.1
 have o:(q:Real)<=2*chunks q R*R+2*R:=by exact_mod_cast h.2
 constructor<;>linarith
lemma JG {q R:Nat} (hq:0< q) (hR:0< R):
  chunks q R*R<=q/2/\q/2-chunks q R*R<=R:=by
 have h:=v9 hq hR
 simp only [mul_assoc] at h
 have J:chunks q R*R<=q/2:=by omega
 constructor
 ·
  exact J
 ·
  have o:=acy q (by norm_num:0< 2)
  have t:=aaC q 2
  omega
lemma Q6 {q R P:Nat} (hq:0< q) (hR:0< R) (hP:0< P):
  (q:Real)/(2*P)-(R:Real)/P-(q:Real)/R<=
   (chunks q R:Real)*((R:Real)/P-2):=by
 have h:=w8 hq hR
 have o:(0:Real)< R:=by exact_mod_cast hR
 have J:(0:Real)< P:=by exact_mod_cast hP
 have t:=div_le_div_of_nonneg_right h.1 J.le
 have O:2*(chunks q R:Real)<=(q:Real)/R:=by
  apply (le_div_iff₀ o).mpr;linarith [h.2]
 have he:((q:Real)/2-R)/P=(q:Real)/(2*P)-(R:Real)/P:=by ring
 rw [he] at t;rw [mul_sub,<-mul_div_assoc];linarith
lemma IT {R P:Nat} (hR:0< R) (hP:0< P)
  {η:Real} (bE:0< η) (dI:4*(P:Real)<=η*R):
  ∀ᶠ q:Nat in atTop,
   (1-η)*(q:Real)/(2*P)<=(chunks q R:Real)*((R:Real)/P-2):=by
 have O:(0:Real)< R:=by exact_mod_cast hR
 have iA:(0:Real)< P:=by exact_mod_cast hP
 obtain ⟨Q,hQ⟩:=exists_nat_gt (4*(R:Real)/η)
 filter_upwards [eventually_ge_atTop (max Q 1)] with q hq
 have fp:0< q:=by omega
 have J:(Q:Real)<=q:=by exact_mod_cast (le_trans (le_max_left Q 1) hq)
 have t:4*(R:Real)< η*q:=by
  have h:=(div_lt_iff₀ bE).mp (hQ.trans_le J)
  nlinarith only [h]
 have h:=Q6 (P:=P) fp hR hP
 apply le_trans _ h
 apply (mul_le_mul_iff_right₀ (by positivity:(0:Real)< 2*P*R)).mp
 have cp:(0:Real)<=q:=VO _
 have hp:=mul_le_mul_of_nonneg_right dI cp
 have o:=mul_le_mul_of_nonneg_right t.le O.le
 field_simp;nlinarith only [hp,o]
lemma QN {ι:Type*} [Fintype ι] [Nonempty ι]
  (L:ι->Nat) (w:ι->Real) (hL:∀i,0< L i) {P:Real} (hP:0< P)
  (hw:∀i,w i< L i/(2*P)):
  ∃η:Real,0< η/\η<=1/4/\∀i,w i< (1-η)*L i/(2*P):=by
 classical
 let g:ι->Real:=λ i=>1-2*P*w i/L i
 have hg (i:ι):0< g i:=by
  have iB:(0:Real)< L i:=by exact_mod_cast hL i
  have h:=(lt_div_iff₀ (by positivity:(0:Real)< 2*P)).mp (hw i)
  have O:2*P*w i/(L i:Real)< 1:=(div_lt_one iB).mpr (by nlinarith only [h])
  exact sub_pos.mpr O
 obtain ⟨i,_,o⟩:=abR Zt g abd
 let η:=min (1/4) (g i/2)
 have bE:0< η:=lt_min (by norm_num) (half_pos (hg i))
 refine ⟨η,bE,min_le_left _ _,?_⟩;intro j
 have J:η< g j:=(min_le_right _ _).trans_lt ((half_lt_self (hg i)).trans_le (o j (Kq _)))
 have t:(0:Real)< L j:=by exact_mod_cast hL j
 have O:2*P*w j/(L j:Real)< 1-η:=by dsimp [g] at J; linarith
 have hm:=(div_lt_iff₀ t).mp O
 apply (lt_div_iff₀ (by positivity:(0:Real)< 2*P)).mpr
 nlinarith only [hm]
end aR.Slots
noncomputable section
open Filter
namespace aR.Slots
lemma Bm {q R P:Nat} (hq:0< q) (hR:0< R):
  f8 P R (chunks q R) q<=2*((R:Real)+1)/q+2*(P:Real)/R:=by
 have cp:(0:Real)< q:=by exact_mod_cast hq
 have o:(0:Real)< R:=by exact_mod_cast hR
 have J:((q/2-chunks q R*R:Nat):Real)<=R:=by
  exact_mod_cast (JG hq hR).2
 have t:=(w8 hq hR).2
 have O:=mul_le_mul_of_nonneg_left J o.le
 have au:=mul_le_mul_of_nonneg_right t (VO (α:=Real) P)
 unfold f8
 apply (div_le_iff₀ cp).mpr;apply (mul_le_mul_iff_right₀ o).mp;field_simp;nlinarith only [O,au]
def nV (r P R q:Nat) (t:Real):Real:=
 (r:Real)*(1/(2*(P:Real)))*(2*(r:Real)^2*(2*(R:Real)+1)+
  (q:Real)*(4*(r:Real)*f8 P R (chunks q R) q+
   (6*(r:Real)^2+4*r)*e4 R q)/t^2)
theorem vF {r P:Nat} (hP:0< P)
  {t β:Real} (ht:0< t) (aX:0< β) (cN:Nat):
  ∃R:Nat,0< R/\P<=R/\cN<=R/\
   ∀ᶠ q:Nat in atTop,nV r P R q t<=β*q:=by
 have iA:(0:Real)< P:=by exact_mod_cast hP
 obtain ⟨o,O⟩:=exists_nat_gt (8*(r:Real)^2/(β*t^2))
 let R:=max o (max P cN)
 have J:0< R:=hP.trans_le ((le_max_left P cN).trans (le_max_right o _))
 have iN:P<=R:=(le_max_left P cN).trans (le_max_right o _)
 have dz:cN<=R:=(le_max_right P cN).trans (le_max_right o _)
 have fC:(0:Real)< R:=by exact_mod_cast J
 have fP:8*(r:Real)^2/(β*t^2)< R:=O.trans_le (by exact_mod_cast le_max_left o (max P cN))
 have eA:4*(r:Real)^2/((R:Real)*t^2)<=β/2:=by
  apply (div_le_iff₀ (mul_pos fC (sq_pos_of_pos ht))).mpr
  have h:=(div_lt_iff₀ (mul_pos aX (sq_pos_of_pos ht))).mp fP
  nlinarith only [h]
 let A:Real:=2*(r:Real)^2*(2*(R:Real)+1)
 let C:Real:=8*(r:Real)*((R:Real)+1)+2*(6*(r:Real)^2+4*r)*(2*(R:Real)+1)
 let D:Real:=(r:Real)/(2*(P:Real))*(A+C/t^2)
 obtain ⟨Q,hQ⟩:=exists_nat_gt (2*D/β);refine ⟨R,J,iN,dz,?_⟩
 filter_upwards [eventually_ge_atTop (max Q 1)] with q hq
 have fp:0< q:=by omega
 have cp:(0:Real)< q:=by exact_mod_cast fp
 have fv:(Q:Real)<=q:=by exact_mod_cast (le_max_left Q 1).trans hq
 have hD:D<=β*q/2:=by
  have h:=(div_lt_iff₀ aX).mp (hQ.trans_le fv)
  nlinarith only [h]
 have hv:4*(r:Real)*f8 P R (chunks q R) q+
   (6*(r:Real)^2+4*r)*e4 R q<=
   8*(r:Real)*P/R+C/q:=by
  calc
   _<=4*(r:Real)*(2*((R:Real)+1)/q+2*(P:Real)/R)+
     (6*(r:Real)^2+4*r)*e4 R q:= add_le_add (mul_le_mul_of_nonneg_left (Bm fp J)
     (by positivity:(0:Real)<=4*r)) le_rfl
   _=_:=by dsimp [C,e4]; ring
 have hb:nV r P R q t<=4*(r:Real)^2/((R:Real)*t^2)*q+D:=by
  calc
   _<=(r:Real)*(1/(2*(P:Real)))*(A+
     (q:Real)*(8*(r:Real)*P/R+C/q)/t^2):=by
    unfold nV
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine add_le_add le_rfl ?_;exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv cp.le) (sq_nonneg t)
   _=_:=by
    dsimp [D];field_simp;ring
 exact hb.trans (by have h:=mul_le_mul_of_nonneg_right eA cp.le; linarith)
end aR.Slots
noncomputable section
open Filter
namespace aR.Slots
variable {ι:Type u} [Fintype ι] [LinearOrder ι]
 (L:ι->Nat) [NeZero (period L)]
theorem zR (hL:∀i,0< L i)
  {t β:Real} (ht:0< t) (aX:0< β) (cN:Nat):
  ∃R:Nat,0< R/\period L<=R/\cN<=R/\
   ∀ᶠ q:Nat in atTop,
    ∀[Fact q.Prime] (E:Type v) [AddCommGroup E] [Module (ZMod q) E]
     [Fintype E] [DecidableEq E] (f:ι->E→ₗ[ZMod q] ZMod q),
     (∀i,f i ≠ 0)->Pairwise (λ i j=>∀c:ZMod q,f j ≠ c • f i)->
     ∃ω:Fin (chunks q R)->aY L,
      ((c8 L R (chunks q R) f t ω).card:Real)<=β*q:=by
 obtain ⟨R,o,hP,dz,he⟩:=vF
  (r:=y9 ι) (p8 (period L)) ht aX cN
 refine ⟨R,o,hP,dz,?_⟩
 filter_upwards [he] with q hq
 intro _ E _ _ _ _ f a6 O
 obtain ⟨ω,J⟩:=wJ L f a6 O o hP
  (JG (Fact.out:q.Prime).pos o).1 hL ht
 refine ⟨ω,J.trans ?_⟩;simpa only [nV,gI] using hq
end aR.Slots
end
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {q:Nat} [NeZero q] {d:Type*}
def oO (y:d->ZMod q):UnitAddTorus d:=λ i=>aaq (y i)
lemma Jy (y:d->ZMod q) (i:d):
  oO y i=((y i).val/(q:Real):Real):=ZMod.toAddCircle_apply _
variable [Fintype d]
theorem vO (a:d->Int) (y:d->ZMod q):
  (∑ i,a i • oO y i)=aaq (∑ i,(a i:ZMod q)*y i):=by
 rw [map_sum];apply UG rfl;intro i _;rw [<-zsmul_eq_mul,map_zsmul];rfl
end aR.FiniteField
end
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {ι:Type*} [Fintype ι] [LinearOrder ι] (L:ι->Nat)
lemma Nt {R K:Nat} (hL:∀i,0< L i/\Odd (L i))
  (ω:Fin K->aY L) {k l:Fin K} {z z':Int} {i j:ι}
  (hz:z∈c7 L ((ω k).1.val:Int) i (k.val*R+1) ((k.val+1)*R))
  (ir:z'∈c7 L ((ω l).1.val:Int) j (l.val*R+1) ((l.val+1)*R))
  (a6:((k,z),i)≠ ((l,z'),j)):
  (L i:Int)+L j<=2*|aa L ((ω k).1.val:Int) z i-
   aa L ((ω l).1.val:Int) z' j| :=by
 by_cases d4:k=l
 ·
  subst l
  apply pL L _ (λ i=>(hL i).2)
  intro h;obtain ⟨hz,aM⟩:=Prod.mk.inj h
  exact a6 (by cases hz; cases aM; rfl)
 have hU:=(jW L _ i (hL i).1 _ _ _).mp hz
 have O:=(jW L _ j (hL j).1 _ _ _).mp ir
 have hi:=lY L ((ω k).1.val:Int) z i (hL i).2
 have hj:=lY L ((ω l).1.val:Int) z' j (hL j).2
 have o:k.val ≠ l.val:=λ h=>d4 (abl h)
 rcases lt_or_gt_of_ne o with h | h
 ·
  have J:((k.val:Int)+1)*R<=(l.val:Int)*R:=by
   exact_mod_cast abP R (aac h)
  have t:=le_abs_self (aa L ((ω l).1.val:Int) z' j-
   aa L ((ω k).1.val:Int) z i)
  rw [abs_sub_comm] at t;linarith only [hU.2,O.1,hi,hj,J,t]
 ·
  have J:((l.val:Int)+1)*R<=(k.val:Int)*R:=by
   exact_mod_cast abP R (aac h)
  have t:=le_abs_self (aa L ((ω k).1.val:Int) z i-
   aa L ((ω l).1.val:Int) z' j)
  linarith only [O.2,hU.1,hi,hj,J,t]
variable [NeZero (period L)] {q:Nat} [NeZero q]
lemma O5 {R K:Nat} (hL:∀i,0< L i/\Odd (L i))
  (ω:Fin K->aY L) {i j:ι} {a b:ZMod q}
  (ha:a∈cV L R K i ω) (hb:b∈cV L R K j ω)
  (a6:(i,a)≠ (j,b)):
  (L i:Real)+L j<=2*|(FiniteField.folded a:Real)-FiniteField.folded b| :=by
 have gx:=(gT L R K i ω a).mp ha
 have ho:=(gT L R K j ω b).mp hb
 obtain ⟨ka,za,fa,J⟩:=lX L R K i (hL i) a ω gx;obtain ⟨O,zb,fb,t⟩:=lX L R K j (hL j) b ω ho
 have o:(((⟨FiniteField.chunk R a,ka⟩:Fin K),za),i)≠
   (((⟨FiniteField.chunk R b,O⟩:Fin K),zb),j):=by
  intro h;obtain ⟨az,au⟩:=Prod.mk.inj h
  have hk:=congrArg Prod.fst az
  have hz:=congrArg acU az
  dsimp only at hk hz
  have cm:FiniteField.folded a=FiniteField.folded b:=by
   have he:(FiniteField.folded a:Int)=FiniteField.folded b:=by
    rw [fa,fb,hk,hz,au]
   exact_mod_cast he
  have i3:=congrArg acU (D9 L ω ka gx)
  have i2:=congrArg acU (D9 L ω O ho)
  have bc:decide (0< a.valMinAbs)=decide (0< b.valMinAbs):=by
   change (ω ⟨FiniteField.chunk R a,ka⟩).2=decide (0< a.valMinAbs) at i3;change (ω ⟨FiniteField.chunk R b,O⟩).2=decide (0< b.valMinAbs) at i2
   exact i3.symm.trans ((congrArg (λ k=>(ω k).2) hk).trans i2)
  have he:a=b:=by
   rw [<-kN a,<-kN b,cm,bc]
  exact a6 (aaK au he)
 have iS:=Nt L hL ω J t o
 rw [<-fa,<-fb] at iS;exact_mod_cast iS
lemma Nv {R K:Nat} {i:ι} (hi:0< L i/\Odd (L i))
  (hq:2*K*R< q) (ω:Fin K->aY L) {a:ZMod q}
  (ha:a∈cV L R K i ω):
  (L i:Real)/2< FiniteField.folded a/\
   (FiniteField.folded a:Real)+L i/2<=(q:Real)/2:=by
 obtain ⟨t,z,hf,hz⟩:=lX L R K i hi a ω
  ((gT L R K i ω a).mp ha)
 have O:=(jW L _ i hi.1 _ _ _).mp hz
 have o:=lY L ((ω ⟨FiniteField.chunk R a,t⟩).1.val:Int) z i hi.2
 rw [<-hf] at o
 have ii:((FiniteField.chunk R a:Int)+1)*R<=(K:Int)*R:=by
  exact_mod_cast abP R (aac t)
 have c5:(2:Int)*K*R+1<=q:=by
  exact_mod_cast (show 2*K*R+1<=q by omega)
 have aQ:(0:Int)<=(FiniteField.chunk R a:Int)*R:=by positivity
 have cC:(L i:Int)< 2*FiniteField.folded a:=by linarith only [O.1,o,aQ]
 have dU:(2:Int)*FiniteField.folded a+L i<=q:=by
  linarith only [O.2,o,ii,c5]
 have J:(L i:Real)< 2*FiniteField.folded a:=by exact_mod_cast cC
 have aa:(2:Real)*FiniteField.folded a+L i<=q:=by exact_mod_cast dU
 constructor<;>linarith
end aR.Slots
namespace aR.Intervals
def mirror (b:Bool) (c:Real):Real:=if b then c else 1-c
lemma Qb (b:Bool) (c:Real):mirror (!b) c=1-mirror b c:=by
 cases b<;>simp [mirror]
lemma XR (b:Bool) (c:Real):
  (mirror b c:UnitAddCircle)=if b then (c:UnitAddCircle) else -(c:UnitAddCircle):=by
 cases b
 ·
  simp only [mirror,XD,ite_false,aco,
   AddCircle.coe_period,zero_sub]
 ·
  rfl
lemma r6 {c d r s:Real} (h:r+s< |c-d|):
  Disjoint (ZT (c-r) (c+r)) (ZT (d-s) (d+s)):=by
 apply Set.disjoint_left.mpr;intro t J o
 have O: |c-d| <=r+s:=abs_le.mpr ⟨by linarith [J.2,o.1],by linarith [J.1,o.2]⟩
 exact (not_lt_of_ge O) h
lemma Ie {c r:Real} (h:0< c-r/\c+r< 1/2) (b:Bool):
  0< mirror b c-r/\mirror b c+r< 1:=by
 cases b<;>simp only [mirror,XD,ite_false,ite_true]<;>
  constructor<;>linarith [h.1,h.2]
lemma O2 {α:Type*} {c r:α->Real}
  (br:∀i,0< c i-r i/\c i+r i< 1/2)
  (bg:Pairwise (λ i j=>r i+r j< |c i-c j|)):
  Pairwise (λ u v:α × Bool=>
   Disjoint (ZT (mirror u.2 (c u.1)-r u.1) (mirror u.2 (c u.1)+r u.1))
    (ZT (mirror v.2 (c v.1)-r v.1) (mirror v.2 (c v.1)+r v.1))):=by
 rintro ⟨i,b⟩ ⟨j,d⟩ O;dsimp only
 cases b<;>cases d
 ·
  apply r6
  have aM:i ≠ j:=λ h=>O (aaK h rfl)
  have he:mirror false (c i)-mirror false (c j)= -(c i-c j):=by
   simp only [mirror,XD,ite_false];ring
  rw [he,abs_neg];exact bg aM
 ·
  apply Set.disjoint_left.mpr;intro t J o;simp only [mirror,XD,ite_false,ite_true] at J o;linarith [(br i).2,(br j).2,J.1,o.2]
 ·
  apply Set.disjoint_left.mpr;intro t J o;simp only [mirror,XD,ite_false,ite_true] at J o;linarith [(br i).2,(br j).2,J.2,o.1]
 ·
  apply r6
  exact bg (λ h=>O (aaK h rfl))
end aR.Intervals
noncomputable section
namespace aR.Slots
open Intervals
variable {q:Nat} [NeZero q]
def orientation (a:ZMod q):Bool:=decide (0< a.valMinAbs)
def kS (a:ZMod q) (s:Bool):Bool:=if s then orientation a else !orientation a
def gP (a:ZMod q) (s:Bool):Real:=
 mirror (kS a s) ((FiniteField.folded a:Real)/q)
omit [NeZero q] in
lemma G8 (a:ZMod q):Xi (kS a):=by
 intro b c h
 cases hb:orientation a<;>cases b<;>cases c<;>simp [kS,hb] at h ⊢
omit [NeZero q] in
lemma Rw (a:ZMod q) (s:Bool):
  gP a (!s)=1-gP a s:=by
 cases s<;>simp only [gP,kS,Bool.not_true,Bool.not_false,
  XD,ite_false,ite_true,Qb]; ring
lemma r3 (a:ZMod q):
  (mirror (orientation a) ((FiniteField.folded a:Real)/q):UnitAddCircle)=
   aaq a:=by
 have o:=congrArg (aaq:ZMod q->UnitAddCircle) (kN a)
 rw [XR];dsimp only [orientation]
 by_cases h:0< a.valMinAbs<;>
  simpa only [i7,h,decide_true,decide_false,XD,ite_false,ite_true,
   map_neg,Y8,ZMod.toAddCircle_natCast] using o
lemma Ry (a:ZMod q) (s:Bool):
  (gP a s:UnitAddCircle)=
   if s then aaq a else -aaq a:=by
 cases s
 ·
  simp only [gP,kS,XD,ite_false,Qb,
   aco,AddCircle.coe_period,zero_sub,r3]
 ·
  exact r3 a
variable {ι:Type*} [Fintype ι] [LinearOrder ι] (L:ι->Nat) [NeZero (period L)]
theorem JL {α:Type*} {R K:Nat}
  (hL:∀i,0< L i/\Odd (L i)) (hq:2*K*R< q)
  (ω:Fin K->aY L) (i:α->ι) (a:α->ZMod q)
  (hi:Xi (λ x=>(i x,a x)))
  (ha:∀x,a x∈cV L R K (i x) ω)
  (r:ι->Real) (hr:∀j,(q:Real)*r j< L j/2):
  (∀x s,0< gP (a x) s-r (i x)/\
   gP (a x) s+r (i x)< 1)/\
  Pairwise (λ u v:α × Bool=>
   Disjoint (ZT (gP (a u.1) u.2-r (i u.1))
    (gP (a u.1) u.2+r (i u.1)))
    (ZT (gP (a v.1) v.2-r (i v.1))
     (gP (a v.1) v.2+r (i v.1)))):=by
 have o:(0:Real)< q:=by exact_mod_cast p8 q
 let c:α->Real:=λ x=>(FiniteField.folded (a x):Real)/q
 have J (x:α):0< c x-r (i x)/\c x+r (i x)< 1/2:=by
  have h:=Nv L (hL (i x)) hq ω (ha x)
  have cC:r (i x)< c x:=(lt_div_iff₀ o).mpr (by nlinarith [hr (i x),h.1])
  have hu:((FiniteField.folded (a x):Real)+(q:Real)*r (i x))/q< 1/2:=by
   apply (div_lt_iff₀ o).mpr;linarith [hr (i x),h.2]
  have he:((FiniteField.folded (a x):Real)+(q:Real)*r (i x))/q=c x+r (i x):=by
   dsimp [c];field_simp [o.ne']
  exact ⟨sub_pos.mpr cC,he ▸ hu⟩
 have hs:Pairwise (λ x y=>r (i x)+r (i y)< |c x-c y|):=by
  intro x y ev
  have h:=O5 L hL ω (ha x) (ha y) (λ he=>ev (hi he))
  dsimp only [c];rw [<-sub_div,abs_div,abs_of_pos o];apply (lt_div_iff₀ o).mpr;nlinarith [hr (i x),hr (i y)]
 constructor
 ·
  intro x s;exact Ie (J x) (kS (a x) s)
 ·
  intro u v huv
  apply @O2 α c (λ x=>r (i x)) J hs
   (u.1,kS (a u.1) u.2) (v.1,kS (a v.1) v.2)
  intro h
  have t:=congrArg Prod.fst h
  have O:=congrArg acU h
  dsimp only at t O
  have d3:u.2=v.2:=G8 (a v.1) (t ▸ O)
  exact huv (aaK t d3)
end aR.Slots
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {K E ι:Type*} [Field K] [AddCommGroup E] [Module K E]
 [Fintype K] [Fintype E] [Fintype ι] [DecidableEq K] [DecidableEq E] [DecidableEq ι]
omit [Fintype K] [Fintype E] in
lemma vh (f:ι->E→ₗ[K] K) (M:Finset E)
  (hM:Packing.IsMatching (cW f) M):
  Xi (λ u:↥M × ι=>(u.2,f u.2 u.1.val)):=by
 rintro ⟨x,i⟩ ⟨y,j⟩ he;obtain ⟨aM,o⟩:=Prod.mk.inj he;dsimp only at aM o;subst j
 have J:x.val=y.val:=by
  by_contra O
  have t:=hM x.property y.property O
  exact (Finset.disjoint_left.mp t) ((f5 f x.val i _).mpr rfl)
   ((f5 f y.val i _).mpr o.symm)
 exact aaK (aal J) rfl
end aR.FiniteField
namespace aR.Slots
variable {q:Nat} [Fact q.Prime] {E ι:Type*} [AddCommGroup E] [Module (ZMod q) E]
 [Fintype E] [DecidableEq E] [Fintype ι] [LinearOrder ι]
 (L:ι->Nat) [NeZero (period L)]
theorem Cw {R K:Nat}
  (hL:∀i,0< L i/\Odd (L i)) (hq:2*K*R< q)
  (ω:Fin K->aY L) (f:ι->E→ₗ[ZMod q] ZMod q)
  (M:Finset E) (hM:Packing.IsMatching (FiniteField.cW f) M)
  (aq:M ⊆ FiniteField.i6 f (λ i=>cV L R K i ω))
  (w:ι->Real) (a5:0< M.card)
  (ba:∀i,(q:Real)*w i< (M.card:Real)*L i):
  let c:(↥M × ι)× Bool->Real:=λ u=>gP (f u.1.2 u.1.1.val) u.2
  let r:↥M × ι->Real:=λ u=>w u.2/(2*(M.card:Real))
  (∀u,0< c u-r u.1/\c u+r u.1< 1)/\
  Pairwise (λ u v=>Disjoint (ZT (c u-r u.1) (c u+r u.1))
   (ZT (c v-r v.1) (c v+r v.1)))/\
  (∀u:↥M × ι,c (u,false)=1-c (u,true))/\
  (∀u:↥M × ι,(c (u,true):UnitAddCircle)=aaq (f u.2 u.1.val)):=by
 have js:(0:Real)< M.card:=by exact_mod_cast a5
 have hw (i:ι):(q:Real)*(w i/(2*(M.card:Real)))< L i/2:=by
  apply (mul_lt_mul_iff_right₀ (by positivity:(0:Real)< 2*M.card)).mp
  have he:(2*(M.card:Real))*((q:Real)*(w i/(2*(M.card:Real))))=(q:Real)*w i:=by
   field_simp
  rw [he];nlinarith [ba i]
 have hp (u:↥M × ι):f u.2 u.1.val∈cV L R K u.2 ω:=
  (Finset.mem_filter.mp (aq u.1.property)).2 u.2
 have h:=JL L hL hq ω acU (λ u:↥M × ι=>f u.2 u.1.val)
  (FiniteField.vh f M hM) hp
  (λ i=>w i/(2*(M.card:Real))) hw
 dsimp only
 exact ⟨λ u=>h.1 u.1 u.2,h.2,
  λ u=>Rw (f u.2 u.1.val) true,
  λ u=>Ry (f u.2 u.1.val) true⟩
end aR.Slots
noncomputable section
open Filter Set
open scoped BigOperators
namespace aR.Slots
lemma Gz {x y:Real} (h:(x:UnitAddCircle)=(y:UnitAddCircle)):
  ∃z:Int,x=y+z:=by
 have o:((x-y:Real):UnitAddCircle)=0:=by rw [aco,h,sub_self]
 obtain ⟨z,o⟩:=(AddCircle.coe_eq_zero_iff (1:Real)).mp o;simp only [zsmul_eq_mul,mul_one] at o
 exact ⟨z,by linarith only [o]⟩
lemma W3 {d:Type*} [Fintype d] (a:d->Int) (x:d->Real):
  ((∑ k,(a k:Real)*x k:Real):UnitAddCircle)=∑ k,a k • (x k:UnitAddCircle):=by
 have he:=map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:Real)))
  (λ k=>(a k:Real)*x k) Zt
 change ((∑ k,(a k:Real)*x k:Real):UnitAddCircle)=
  ∑ k,(((a k:Real)*x k:Real):UnitAddCircle) at he
 rw [he];apply UG rfl;intro k _;rw [<-zsmul_eq_mul,AddCircle.coe_zsmul]
set_option maxHeartbeats 600000 in
theorem IL {ι d:Type*} [Fintype ι] [LinearOrder ι] [Nontrivial ι]
  [Fintype d] (a:ι->d->Int)
  (a6:∀i,(λ k=>(a i k:Real))≠ 0)
  (bP:Pairwise (λ i j=>∀c:Real,
   (λ k=>(a j k:Real))≠ c • (λ k=>(a i k:Real))))
  (w:ι->Real) (hw:∀i,0< w i) (hs:2*(∑ i,w i)< 1):
  ∃H:Nat,0< H/\∃(aK:Fin H->d->Real) (c:(Fin H × ι)× Bool->Real),
   (∀u,0< c u-w u.1.2/(2*(H:Real))/\c u+w u.1.2/(2*(H:Real))< 1)/\
   Pairwise (λ u v=>Disjoint
    (Icc (c u-w u.1.2/(2*(H:Real))) (c u+w u.1.2/(2*(H:Real))))
    (Icc (c v-w v.1.2/(2*(H:Real))) (c v+w v.1.2/(2*(H:Real)))))/\
   (∀h i,c ((h,i),false)=1-c ((h,i),true))/\
   (∀h i,∃z:Int,c ((h,i),true)= -(∑ k,(a i k:Real)*aK h k)+z):=by
 classical
 obtain ⟨L,hL,ba⟩:=Pk w hw hs
 have hP:0< period L:=period_pos L (Classical.arbitrary ι) (hL _).1
 let _ : NeZero (period L):=⟨hP.ne'⟩
 have dj:(0:Real)< period L:=by exact_mod_cast hP
 have ac (i):w i< (L i:Real)/(2*(period L:Real)):=by
  simpa only [period,adh] using ba i
 obtain ⟨η,bE,hO,aa⟩:=QN L w (λ i=>(hL i).1) dj ac
 obtain ⟨t,β,Q,ht,aX,O⟩:=tq L hL bE hO;obtain ⟨cN,dz⟩:=exists_nat_gt (16*(period L:Real)/η)
 obtain ⟨R,hR,iN,af,ck⟩:=zR L
  (λ i=>(hL i).1) ht aX cN
 have ad:4*(period L:Real)<=(η/4)*R:=by
  have hh:16*(period L:Real)/η< R:=dz.trans_le (by exact_mod_cast af)
  have an:=(div_lt_iff₀ bE).mp hh
  nlinarith only [an]
 have cu:=IT hR hP (by positivity:0< η/4) ad
 obtain ⟨J,hJ⟩:=eventually_atTop.mp (ck.and cu);obtain ⟨ae,es⟩:=exists_nat_gt Q
 obtain ⟨q,ag,o,ah,aj⟩:=FiniteField.pU
  a a6 bP (max J ae)
 let _ : Fact q.Prime:=⟨o⟩
 have fp:0< q:=o.pos
 have cp:(0:Real)< q:=by exact_mod_cast fp
 have fv:Q<=q:=es.le.trans (by exact_mod_cast (le_max_right J ae).trans ag)
 have cv:=hJ q ((le_max_left J ae).trans ag)
 let K:=chunks q R
 let f:ι->(d->ZMod q)→ₗ[ZMod q] ZMod q:=
  λ i=>FiniteField.dotForm (λ k=>(a i k:ZMod q))
 have hf:∀i,f i ≠ 0:=λ i=>FiniteField.dotForm_ne_zero (ah i)
 have jk:Pairwise (λ i j=>∀c:ZMod q,f j ≠ c • f i):=
  λ i j aM=>FiniteField.E5 (aj aM)
 obtain ⟨ω,cn⟩:=cv.1 (d->ZMod q) f hf jk
 obtain ⟨M,fX,hM,ai⟩:=O q (d->ZMod q) f hf jk fv R K hR
  (v9 fp hR).1 cv.2 ω cn
 have js:(0:Real)< M.card:=(div_pos (mul_pos (by linarith) cp) (by positivity)).trans_le ai
 have iX:0< M.card:=by exact_mod_cast js
 have am (i:ι):(q:Real)*w i< (M.card:Real)*L i:=by
  have ar:=mul_lt_mul_of_pos_left (aa i) cp
  have cL:=mul_le_mul_of_nonneg_right ai (VO (α:=Real) (L i))
  calc
   _< (q:Real)*((1-η)*L i/(2*(period L:Real))):=ar
   _=((1-η)*(q:Real)/(2*(period L:Real)))*L i:=by ring
   _<=_:=cL
 obtain ⟨ab,bG,aS,ao⟩:=Cw L hL
  (v9 fp hR).1 ω f M hM fX w iX am
 let e:Fin M.card ≃ ↥M:=M.equivFin.symm
 let u:((Fin M.card × ι)× Bool)≃ ((↥M × ι)× Bool):=
  Equiv.prodCongr (Equiv.prodCongr e (Equiv.refl ι)) (Equiv.refl Bool)
 let aK:Fin M.card->d->Real:=λ h k=> -(((e h).val k).val:Real)/(q:Real)
 let c:(Fin M.card × ι)× Bool->Real:=λ v=>
  gP (f v.1.2 (e v.1.1).val) v.2
 refine ⟨M.card,iX,aK,c,?_,?_,?_,?_⟩
 ·
  intro v;exact ab (u v)
 ·
  intro v z aq;exact bG (i:=u v) (j:=u z) (u.injective.ne aq)
 ·
  intro h i;exact aS (e h,i)
 ·
  intro h i;apply Gz
  calc
   (c ((h,i),true):UnitAddCircle)=aaq (f i (e h).val):=ao (e h,i)
   _=∑ k,a i k • (((((e h).val k).val:Real)/(q:Real):Real):UnitAddCircle):=by
    simpa only [FiniteField.Jy,f,FiniteField.dotForm_apply,dotProduct] using
     (FiniteField.vO (a i) (e h).val).symm
   _=((∑ k,(a i k:Real)*((((e h).val k).val:Real)/(q:Real)):Real):UnitAddCircle):=
    (W3 (a i) (λ k=>(((e h).val k).val:Real)/(q:Real))).symm
   _=((-(∑ k,(a i k:Real)*aK h k):Real):UnitAddCircle):=by
    congr 1;simp only [aK,neg_div,mul_neg,abC,neg_neg]
end aR.Slots
open MeasureTheory Set
open scoped Topology Interval
namespace aR.cQ
lemma n6 {x:Real} (hx:x< 0):
  deriv SI x=0:=by
 have he:SI=ᶠ[𝓝 x] λ _=>(0:Real):=by
  filter_upwards [eventually_lt_nhds hx] with y hy
  exact aaj hy.le
 simpa using he.deriv_eq
lemma nL {x:Real} (hx:1< x):
  deriv SI x=0:=by
 have he:SI=ᶠ[𝓝 x] λ _=>(1:Real):=by
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact aan hy.le
 simpa using he.deriv_eq
lemma pZ:HasCompactSupport (deriv SI):=by
 have hs:Function.support (deriv SI)⊆ Icc 0 1:=by
  intro x O
  by_contra hn
  have J:x< 0\/1< x:=by
   by_cases o:0<=x
   ·
    exact Or.inr (lt_of_not_ge λ t=>hn ⟨o,t⟩)
   ·
    exact Or.inl (lt_of_not_ge o)
  rcases J with J | J
  ·
   exact O (n6 J)
  ·
   exact O (nL J)
 exact isCompact_Icc.of_isClosed_subset isClosed_closure
  (closure_minimal hs isClosed_Icc)
lemma g8:∃C:Real,0< C/\
  (∀x, |deriv SI x| <=C)/\
  (∀x, |deriv (deriv SI) x| <=C):=by
 have hc:ContDiff Real 2 SI:=Y7
 have o:Continuous (deriv SI):=hc.continuous_deriv (by norm_num)
 have t:Continuous (deriv (deriv SI)):=
  hc.deriv'.continuous_deriv_one
 obtain ⟨O,bm⟩:=pZ.exists_bound_of_continuous o;obtain ⟨J,bX⟩:=pZ.deriv.exists_bound_of_continuous t;refine ⟨max (max O J) 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_,?_⟩
 ·
  intro x;exact (bm x).trans ((le_max_left _ _).trans (le_max_left _ _))
 ·
  intro x;exact (bX x).trans ((le_max_right _ _).trans (le_max_left _ _))
noncomputable def rise (w x:Real):Real:=
 SI ((x+1/2 - w)/w)
noncomputable def fall (w x:Real):Real:=
 SI ((x - 1/2+2*w)/w)
noncomputable def value (w x:Real):Real:=rise w x - fall w x
noncomputable def first (w x:Real):Real:=
 (deriv SI ((x+1/2 - w)/w) -
  deriv SI ((x - 1/2+2*w)/w))/w
noncomputable def second (w x:Real):Real:=
 (deriv (deriv SI) ((x+1/2 - w)/w) -
  deriv (deriv SI) ((x - 1/2+2*w)/w))/w^2
lemma value_bounds {w:Real} (hw:0< w) (ad:w<=1/8) (x:Real):
  0<=value w x/\value w x<=1:=by
 refine ⟨sub_nonneg.mpr (Real.smoothTransition.monotone ?_),?_⟩
 ·
  apply (div_le_div_iff_of_pos_right hw).mpr;linarith
 ·
  have t:=abf ((x+1/2 - w)/w)
  have o:=abe ((x - 1/2+2*w)/w)
  dsimp [value,rise,fall];linarith
lemma g9 {w x:Real} (hw:0< w) (ad:w<=1/8)
  (hx:x<= -1/2+w):value w x=0:=by
 unfold value rise fall
 rw [aaj (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le),
  aaj (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)]
 ring
lemma gO {w x:Real} (hw:0< w) (ad:w<=1/8)
  (hx:1/2 - w<=x):value w x=0:=by
 unfold value rise fall
 rw [aan ((le_div_iff₀ hw).mpr (by linarith)),
  aan ((le_div_iff₀ hw).mpr (by linarith))]
 ring
lemma Sm {w x:Real} (hw:0< w)
  (hx:x∈Icc (-1/2+2*w) (1/2-2*w)):value w x=1:=by
 unfold value rise fall
 rw [aan ((le_div_iff₀ hw).mpr (by linarith [hx.1])),
  aaj (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hw.le)]
 ring
lemma Cd (w:Real) {n:ℕ∞}:ContDiff Real n (value w):=by
 unfold value rise fall
 fun_prop
lemma Jw (w x:Real):HasDerivAt (rise w)
  (deriv SI ((x+1/2-w)/w)/w) x:=by
 have t (y:Real):=((Y7 (n:=1)).differentiable_one y).hasDerivAt
 have o:HasDerivAt (λ y:Real=>(y+1/2-w)/w) (1/w) x:=by
  convert (((hasDerivAt_id x).add_const (1/2)).sub_const w).div_const w using 1; rfl
 convert ((t _).comp x o) using 1<;>first | rfl | simp [div_eq_mul_inv]
lemma Jx (w x:Real):HasDerivAt (fall w)
  (deriv SI ((x-1/2+2*w)/w)/w) x:=by
 have t (y:Real):=((Y7 (n:=1)).differentiable_one y).hasDerivAt
 have o:HasDerivAt (λ y:Real=>(y-1/2+2*w)/w) (1/w) x:=by
  convert (((hasDerivAt_id x).sub_const (1/2)).add_const (2*w)).div_const w using 1; rfl
 convert ((t _).comp x o) using 1<;>first | rfl | simp [div_eq_mul_inv]
lemma hasDerivAt_value (w x:Real):HasDerivAt (value w) (first w x) x:=by
 convert (Jw w x).sub (Jx w x) using 1<;>
  first | rfl | (dsimp [first]; ring)
lemma FH (w x:Real):HasDerivAt (first w) (second w x) x:=by
 have o (y:Real):=((Y7 (n:=2)).differentiable_deriv_two y).hasDerivAt
 have t:HasDerivAt (λ y:Real=>(y+1/2-w)/w) (1/w) x:=by
  convert (((hasDerivAt_id x).add_const (1/2)).sub_const w).div_const w using 1; rfl
 have J:HasDerivAt (λ y:Real=>(y-1/2+2*w)/w) (1/w) x:=by
  convert (((hasDerivAt_id x).sub_const (1/2)).add_const (2*w)).div_const w using 1; rfl
 convert (((o _).comp x t).sub ((o _).comp x J)).div_const w using 1<;>
  first | rfl | (dsimp [second]; ring)
lemma continuous_value (w:Real):Continuous (value w):=(Cd w (n:=0)).continuous
lemma continuous_first (w:Real):Continuous (first w):=by
 have he:first w=deriv (value w):=funext λ x=>(hasDerivAt_value w x).deriv.symm
 rw [he];exact (Cd w (n:=1)).continuous_deriv_one
lemma QZ (w:Real):Continuous (second w):=by
 have he:first w=deriv (value w):=funext λ x=>(hasDerivAt_value w x).deriv.symm
 have o:second w=deriv (first w):=funext λ x=>(FH w x).deriv.symm
 rw [o,he];exact (Cd w (n:=2)).deriv'.continuous_deriv_one
lemma first_bound {C w:Real} (hw:0< w)
  (hC:∀x, |deriv SI x| <=C) (x:Real):
  |first w x| <=2*C/w:=by
 rw [first,abs_div,abs_of_pos hw];apply div_le_div_of_nonneg_right _ hw.le
 exact (abs_sub _ _).trans (by linarith [hC ((x+1/2-w)/w),hC ((x-1/2+2*w)/w)])
lemma WK {C w:Real} (_hw:0< w)
  (hC:∀x, |deriv (deriv SI) x| <=C) (x:Real):
  |second w x| <=2*C/w^2:=by
 rw [second,abs_div,abs_of_nonneg (sq_nonneg w)];apply div_le_div_of_nonneg_right _ (sq_nonneg w)
 exact (abs_sub _ _).trans (by linarith [hC ((x+1/2-w)/w),hC ((x-1/2+2*w)/w)])
lemma Tj {C w:Real} (hw:0< w)
  (hC:∀x, |deriv SI x| <=C) (x y:Real):
  |value w x-value w y| <=(2*C/w)*|x-y| :=by
 exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
  (λ t _=>(hasDerivAt_value w t).hasDerivWithinAt)
  (λ t _=>first_bound hw hC t) (mem_univ y) (mem_univ x)
lemma variation_bound {w a b:Real} (hw:0< w) (aj:a<=b):
  (∫ x in a..b, |first w x|)<=2:=by
 let u:Real->Real:=λ x=>deriv SI ((x+1/2-w)/w)/w
 let v:Real->Real:=λ x=>deriv SI ((x-1/2+2*w)/w)/w
 have hc:Continuous (deriv SI):=
  (Y7 (n:=1)).continuous_deriv_one
 have t:Continuous u:=by dsimp [u]; fun_prop
 have J:Continuous v:=by dsimp [v]; fun_prop
 have o:(∫ x in a..b,u x)=rise w b-rise w a:=
  aR.aP.jB aj
   (λ x _=>(Jw w x).hasDerivWithinAt) t.continuousOn
 have O:(∫ x in a..b,v x)=fall w b-fall w a:=
  aR.aP.jB aj
   (λ x _=>(Jx w x).hasDerivWithinAt) J.continuousOn
 have fl:(∫ x in a..b, |first w x|)<=∫ x in a..b,u x+v x:=by
  apply Zl aj
   ((continuous_first w).abs.intervalIntegrable a b) ((t.add J).intervalIntegrable a b)
  intro x _
  have az:0<=u x:=div_nonneg Real.smoothTransition.monotone.deriv_nonneg hw.le
  have au:0<=v x:=div_nonneg Real.smoothTransition.monotone.deriv_nonneg hw.le
  have he:first w x=u x-v x:=by dsimp [first,u,v]; ring
  rw [he];change |u x-v x| <=u x+v x;simpa only [abs_of_nonneg az,abs_of_nonneg au] using abs_sub (u x) (v x)
 rw [Yy (t.intervalIntegrable a b) (J.intervalIntegrable a b),o,O] at fl
 have az:=abf ((b+1/2-w)/w)
 have au:=abf ((b-1/2+2*w)/w)
 have fW:=abe ((a+1/2-w)/w)
 have gV:=abe ((a-1/2+2*w)/w)
 dsimp [rise,fall] at fl;linarith
lemma energy_lower_bound {w:Real} (hw:0< w) (ad:w<=1/8):
  1-4*w<=∫ x in (-1/2:Real)..(1/2),(value w x)^2:=by
 have o: -1/2+2*w<=1/2-2*w:=by linarith
 have he:(∫ x in (-1/2+2*w)..(1/2-2*w),(value w x)^2)=1-4*w:=by
  calc
   _=∫ _ in (-1/2+2*w)..(1/2-2*w),(1:Real):=by
    apply Km;intro x t;rw [uIcc_of_le o] at t;change value w x^2=1;rw [Sm hw t,one_pow]
   _=_:=by rw [aaA]; simp only [smul_eq_mul]; ring
 rw [<-he]
 exact intervalIntegral.integral_mono_interval (by linarith) o (by linarith)
  (Filter.Eventually.of_forall λ x=>sq_nonneg (value w x))
  (((continuous_value w).pow 2).intervalIntegrable _ _)
lemma JE {w x:Real} (hw:0< w) (ad:w<=1/8)
  (hx:x< -1/2+w):first w x=0:=by
 have he:value w=ᶠ[𝓝 x] λ _=>(0:Real):=by
  filter_upwards [eventually_lt_nhds hx] with y hy
  exact g9 hw ad hy.le
 rw [<-(hasDerivAt_value w x).deriv];simpa using he.deriv_eq
lemma F7 {w x:Real} (hw:0< w) (ad:w<=1/8)
  (hx:1/2-w< x):first w x=0:=by
 have he:value w=ᶠ[𝓝 x] λ _=>(0:Real):=by
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact gO hw ad hy.le
 rw [<-(hasDerivAt_value w x).deriv];simpa using he.deriv_eq
lemma Um {w:Real} (hw:0< w) (ad:w<=1/8):
  value w (-1/2)=0/\value w (1/2)=0/\
  first w (-1/2)=0/\first w (1/2)=0:=
 ⟨g9 hw ad (by linarith),gO hw ad (by linarith),
  JE hw ad (by linarith),F7 hw ad (by linarith)⟩
lemma fO {j:Nat} (hj:1<=j):
  0< 1/(8*(j:Real))/\1/(8*(j:Real))<=1/8:=by
 have o:1<=(j:Real):=by exact_mod_cast hj
 constructor
 ·
  positivity
 ·
  apply (div_le_iff₀ (by positivity:0< 8*(j:Real))).mpr
  linarith
lemma LI {j:Nat} (hj:1<=j):
  1-1/(j:Real)<=∫ x in (-1/2:Real)..(1/2),(value (1/(8*(j:Real))) x)^2:=by
 rcases fO hj with ⟨hw,o⟩
 have t:=energy_lower_bound hw o
 have J:0< (j:Real):=by exact_mod_cast (lt_of_lt_of_le XG hj)
 apply le_trans _ t;apply sub_le_sub_left;field_simp;nlinarith
end aR.cQ
open MeasureTheory Set
open scoped Interval Topology
namespace aR.cQ
noncomputable def coefficient (w A u:Real):Complex:=
 ∫ t:Real,(value w t:Complex)*VT (Ro*((A*t^2/2-u*t:Real):Complex))
theorem xQ {C w A r:Real}
  (bl:0<=C) (hC:∀x, |deriv SI x| <=C)
  (hw:0< w) (ad:w<=1/8) (hA:A ≠ 0) (hr:0< r) (u:Real):
  (xG (|A|/2)/xG RJ)*‖coefficient w A u‖<=
   1+(xG (|A|/2)/xG RJ)*(4*C*r^2/w+16/(|A| *r)):=by
 have hg:∀t,HasDerivAt (λ x=>(value w x:Complex)) (first w t:Complex) t:=
  λ t=>(hasDerivAt_value w t).ofReal_comp
 have J:Continuous (λ t=>(first w t:Complex)):=
  Complex.continuous_ofReal.comp (continuous_first w)
 have bk:∀t,t<=(-1/2:Real)\/1/2<=t->(value w t:Complex)=0:=by
  intro t o;rcases o with o | o
  ·
   rw [g9 hw ad (by linarith),XM]
  ·
   rw [gO hw ad (by linarith),XM]
 have ag:∀t,‖(value w t:Complex)‖<=1:=by
  intro t;rw [VN,SK,abs_of_nonneg (value_bounds hw ad t).1];exact (value_bounds hw ad t).2
 have bL:∀x y:Real,‖(value w x:Complex)-(value w y:Complex)‖<=(2*C/w)*|x-y| :=by
  intro x y;rw [<-Complex.ofReal_sub,VN,SK];exact Tj hw hC x y
 have bf:∀a b:Real,a<=b->(∫ t in a..b,‖(first w t:Complex)‖)<=2:=by
  intro a b O;simpa only [VN,SK] using variation_bound hw O
 have h:=aR.Quadratic.Dw hA (by norm_num:(-1/2:Real)<=1/2)
  hr (by positivity:0<=2*C/w) (by norm_num:(0:Real)<=1) u
  hg J bk ag bL bf
 change (xG (|A|/2)/xG RJ)*‖coefficient w A u‖<=_ at h;convert h using 1;ring
theorem pC {C A r:Real} {j:Nat}
  (bl:0<=C) (hC:∀x, |deriv SI x| <=C)
  (hj:1<=j) (hA:A ≠ 0) (hr:0< r) (u:Real):
  (xG (|A|/2)/xG RJ)*‖coefficient (1/(8*(j:Real))) A u‖<=
   1+(xG (|A|/2)/xG RJ)*(32*C*j*r^2+16/(|A| *r)):=by
 rcases fO hj with ⟨hw,o⟩
 have h:=xQ bl hC hw o hA hr u
 have he:4*C*r^2/(1/(8*(j:Real)))=32*C*j*r^2:=by
  rw [div_div_eq_mul_div,div_one];ring
 simpa only [he] using h
set_option maxRecDepth 50000 in
lemma Xo {β:Real} {j:Nat} (_hj:1<=j):
  xG (|2*RJ*β*(j:Real)^1000|/2)/xG RJ=
   xG |β| *(j:Real)^500:=by
 have o:0<=(j:Real):=VO j
 have hp:0< xG RJ:=Real.sqrt_pos.mpr ZQ
 have t: |2*RJ*β*(j:Real)^1000|/2=RJ*(|β| *((j:Real)^500)^2):=by
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:Real)< 2),
   abs_of_pos ZQ,abs_of_nonneg (pow_nonneg o 1000)]
  ring
 rw [t,aam Real.pi_pos.le,aam (abs_nonneg β),
  aby (pow_nonneg o 500)]
 field_simp
set_option maxRecDepth 50000 in
theorem qL {C β:Real} {j:Nat}
  (bl:0<=C) (hC:∀x, |deriv SI x| <=C)
  (hj:1<=j) (aX:β ≠ 0) (u:Real):
  (xG |β| *(j:Real)^500)*
   ‖coefficient (1/(8*(j:Real))) (2*RJ*β*(j:Real)^1000) u‖<=
   1+32*C*xG |β| /(j:Real)^299+8/(RJ*xG |β| *(j:Real)^100):=by
 have ek:0< (j:Real):=by exact_mod_cast (lt_of_lt_of_le XG hj)
 have o:0< |β| :=abs_pos.mpr aX
 have hs:0< xG |β| :=Real.sqrt_pos.mpr o
 have J:(xG |β|)^2= |β| :=YO o.le
 have O:2*RJ*β*(j:Real)^1000 ≠ 0:=by positivity
 have t:0< 1/(j:Real)^400:=by positivity
 have h:=pC bl hC hj O t u
 rw [Xo hj] at h
 have ha: |2*RJ*β*(j:Real)^1000| =2*RJ*|β| *(j:Real)^1000:=by
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num:(0:Real)< 2),
   abs_of_pos ZQ,abs_of_nonneg (pow_nonneg ek.le 1000)]
 rw [ha] at h
 have he:(xG |β| *(j:Real)^500)*
   (32*C*j*(1/(j:Real)^400)^2+16/((2*RJ*|β| *(j:Real)^1000)*(1/(j:Real)^400)))=
   32*C*xG |β| /(j:Real)^299+8/(RJ*xG |β| *(j:Real)^100):=by
  rw [<-J];simp only [aby hs.le];field_simp;ring
 rw [he] at h;linarith
set_option maxRecDepth 50000 in
theorem oG {C β:Real}
  (bl:0<=C) (hC:∀x, |deriv SI x| <=C) (aX:β ≠ 0):
  ∀ᶠ j:Nat in Filter.atTop,∀u:Real,
   (xG |β| *(j:Real)^500)*
    ‖coefficient (1/(8*(j:Real))) (2*RJ*β*(j:Real)^1000) u‖<=
    1+1/(4*(j:Real)):=by
 let a:=32*C*xG |β|
 let b:=8/(RJ*xG |β|)
 have J:Filter.Tendsto (λ j:Nat=>4*a/(j:Real)^298+4*b/(j:Real)^99)
   Filter.atTop (𝓝 0):=by
  simpa only [zero_add] using
   (aR.jh.eD (4*a) (k:=298) (by norm_num)).add
   (aR.jh.eD (4*b) (k:=99) (by norm_num))
 have he:=J.eventually (gt_mem_nhds (by norm_num:(0:Real)< 1))
 filter_upwards [he,Filter.eventually_ge_atTop (1:Nat)] with j hj hj₁
 intro u
 have ek:0< (j:Real):=by exact_mod_cast (lt_of_lt_of_le XG hj₁)
 have h:=qL bl hC hj₁ aX u
 have t:a/(j:Real)^299+b/(j:Real)^100=
   (4*a/(j:Real)^298+4*b/(j:Real)^99)/(4*(j:Real)):=by
  field_simp
 have o:a/(j:Real)^299+b/(j:Real)^100<=1/(4*(j:Real)):=by
  rw [t]
  exact div_le_div_of_nonneg_right hj.le (by positivity)
 have O:8/(RJ*xG |β| *(j:Real)^100)=b/(j:Real)^100:=by
  dsimp [b];rw [div_div]
 rw [O] at h;dsimp [a] at o;linarith
end aR.cQ
open MeasureTheory Set
open scoped Interval Topology ComplexConjugate
namespace aR.cQ
noncomputable def e8 (w A t:Real):Complex:=
 (value w t:Complex)*VT (Ro*((A*t^2/2:Real):Complex))
lemma Mb (w A:Real):Continuous (e8 w A):=by
 unfold e8
 exact (Complex.continuous_ofReal.comp (continuous_value w)).mul (by fun_prop)
lemma MO (w A t:Real):‖e8 w A t‖= |value w t| :=by
 rw [e8,norm_mul,Complex.norm_exp_I_mul_ofReal,mul_one,
  VN,SK]
lemma Vc {w:Real} (hw:0< w) (ad:w<=1/8) (A:Real):
  e8 w A (-1/2)=e8 w A (-1/2+1):=by
 have he:=Um hw ad
 rw [show (-1/2+1:Real)=1/2 by ring]
 simp only [e8,he.1,he.2.1,XM,zero_mul]
noncomputable def gd {w:Real} (hw:0< w) (ad:w<=1/8) (A:Real):
  C(UnitAddCircle,Complex) where
 toFun:=acn 1 (-1/2) (e8 w A)
 continuous_toFun:=AddCircle.liftIoc_continuous (Vc hw ad A)
  (Mb w A).continuousOn
lemma KX {w x:Real} (hw:0< w) (ad:w<=1/8) (A:Real)
  (hx:x∈Ioc (-1/2:Real) (1/2)):
  gd hw ad A (x:UnitAddCircle)=e8 w A x:=by
 change acn (1:Real) (-1/2) (e8 w A) (x:UnitAddCircle)=_;apply AddCircle.liftIoc_coe_apply;convert hx using 1;norm_num
lemma NR {w:Real} (hw:0< w) (ad:w<=1/8)
  (A:Real) (t:UnitAddCircle):‖gd hw ad A t‖<=1:=by
 change ‖e8 w A (aaH 1 (-1/2) t)‖<=1;rw [MO,abs_of_nonneg (value_bounds hw ad _).1];exact (value_bounds hw ad _).2
lemma BX {w:Real} (hw:0< w) (ad:w<=1/8) (A:Real):
  (∫ t:UnitAddCircle,‖gd hw ad A t‖^2 ∂U6)=
   ∫ x in (-1/2:Real)..(1/2),(value w x)^2:=by
 have he:(λ t:UnitAddCircle=>‖gd hw ad A t‖^2)=
   acn 1 (-1/2) (λ x:Real=>‖e8 w A x‖^2):=by
  funext t;change ‖acn (1:Real) (-1/2) (e8 w A) t‖^2=_
  exact (AddCircle.liftIoc_comp_apply (p:=(1:Real)) (a:= -1/2)
   (f:=e8 w A) (g:=λ z:Complex=>‖z‖^2) (x:=t)).symm
 rw [he,AddCircle.integral_haarAddCircle,inv_one,one_smul,
  AddCircle.integral_liftIoc_eq_intervalIntegral]
 rw [show (-1/2+1:Real)=1/2 by ring]
 simp_rw [MO,sq_abs]
lemma qo {w:Real} (hw:0< w) (ad:w<=1/8)
  (A:Real) (k:Int):
  fourierCoeff (gd hw ad A) k=coefficient w A (2*RJ*k):=by
 rw [fourierCoeff_eq_intervalIntegral _ k (-1/2)]
 rw [one_div_one,one_smul,show (-1/2+1:Real)=1/2 by ring]
 unfold coefficient
 have J:∀t,t<=(-1/2:Real)\/1/2<=t->(value w t:Complex)=0:=by
  intro t o;rcases o with o | o
  ·
   rw [g9 hw ad (by linarith),XM]
  ·
   rw [gO hw ad (by linarith),XM]
 rw [<-aR.Quadratic.jE J]
 apply acJ (by norm_num:(-1/2:Real)<=1/2)
 intro t o;change fourier (-k) (t:UnitAddCircle)*gd hw ad A (t:UnitAddCircle)=_
 rw [KX hw ad A (Ioo_subset_Ioc_self o),e8,
  fourier_coe_apply]
 have he:(2*(RJ:Complex)*Ro*(-k)*(t:Complex)/1)+Ro*((A*t^2/2:Real):Complex)=
   Ro*((A*t^2/2-(2*RJ*k)*t:Real):Complex):=by
  push_cast;ring
 calc
  _=(value w t:Complex)*(VT (2*(RJ:Complex)*Ro*(-k)*(t:Complex)/1)*
    VT (Ro*((A*t^2/2:Real):Complex))):=by push_cast; ring
  _=_:=by rw [<-ZW,he]
lemma Wa (w A t:Real):e8 w (-A) t=conj (e8 w A t):=by
 rw [e8,e8,map_mul,YU,<-abI];congr 2;simp only [map_mul,acY,YU];push_cast;ring
lemma Ur {w:Real} (hw:0< w) (ad:w<=1/8) (A:Real)
  (t:UnitAddCircle):gd hw ad (-A) t=conj (gd hw ad A t):=by
 change e8 w (-A) (aaH 1 (-1/2) t)=
  conj (e8 w A (aaH 1 (-1/2) t))
 exact Wa _ _ _
end aR.cQ
namespace aR.Quadratic
open MeasureTheory Set
open scoped Interval Topology
lemma Tf (A B C t:Real):
  HasDerivAt (wave A B C)
   (Ro*((2*A*t+B:Real):Complex)*wave A B C t) t:=by
 have hp:HasDerivAt (λ t:Real=>A*t^2+B*t+C) (2*A*t+B) t:=by
  refine ((((hasDerivAt_id t).pow 2).const_mul A).add
   ((hasDerivAt_id t).const_mul B) |>.add_const C).congr_deriv ?_
  dsimp;ring
 have he:wave A B C=λ t:Real=>VT (Ro*((A*t^2+B*t+C:Real):Complex)):=
  funext (wave_eq A B C)
 rw [he]
 exact ((hp.ofReal_comp.const_mul Ro).cexp).congr_deriv (by ring)
lemma ND {a b:Real} (aj:a<=b)
  {f f' f'' E:Real->Complex} {v q q' q'':Real->Real}
  (hf:∀t∈Icc a b,HasDerivWithinAt f (f' t) (Icc a b) t)
  (cm:∀t∈Icc a b,HasDerivWithinAt f' (f'' t) (Icc a b) t)
  (eu:ContinuousOn f'' (Icc a b))
  (hE:∀t∈Icc a b,
   HasDerivWithinAt E (Ro*(v t:Complex)*E t) (Icc a b) t)
  (hq:∀t∈Icc a b,HasDerivWithinAt q (q' t) (Icc a b) t)
  (c5:∀t∈Icc a b,HasDerivWithinAt q' (q'' t) (Icc a b) t)
  (ga:ContinuousOn q'' (Icc a b))
  (bI:∀t∈Icc a b,v t*q t=1)
  (gl:f a=0) (eU:f b=0) (f3:f' a=0) (gg:f' b=0):
  ‖∫ t in a..b,f t*E t‖=
   ‖∫ t in a..b,E t*(f'' t*(q t:Complex)^2+3*f' t*(q t:Complex)*(q' t:Complex)+
    f t*((q t:Complex)*(q'' t:Complex)+(q' t:Complex)^2))‖:=by
 have c3:ContinuousOn f (Icc a b):=λ t o=>(hf t o).continuousWithinAt
 have gA:ContinuousOn f' (Icc a b):=λ t o=>(cm t o).continuousWithinAt
 have ex:ContinuousOn q (Icc a b):=λ t o=>(hq t o).continuousWithinAt
 have fV:ContinuousOn q' (Icc a b):=λ t o=>(c5 t o).continuousWithinAt
 have af:ContinuousOn (λ t=>(q t:Complex)) (Icc a b):=
  Complex.continuous_ofReal.comp_continuousOn ex
 have ac:ContinuousOn (λ t=>(q' t:Complex)) (Icc a b):=
  Complex.continuous_ofReal.comp_continuousOn fV
 have aa:ContinuousOn (λ t=>(q'' t:Complex)) (Icc a b):=
  Complex.continuous_ofReal.comp_continuousOn ga
 let H:Real->Complex:=λ t=>f' t*(q t:Complex)+f t*(q' t:Complex)
 let H':Real->Complex:=λ t=>f'' t*(q t:Complex)+2*f' t*(q' t:Complex)+f t*(q'' t:Complex)
 have hH:∀t∈Icc a b,HasDerivWithinAt H (H' t) (Icc a b) t:=by
  intro t o
  refine (((cm t o).mul (hq t o).ofReal_comp).add
   ((hf t o).mul (c5 t o).ofReal_comp)).congr_deriv ?_
  dsimp [H'];ring
 have ah:ContinuousOn H' (Icc a b):=
  ((eu.mul af).add ((continuousOn_const.mul gA).mul ac)).add (c3.mul aa)
 have ae:H a=0:=by simp [H,gl,f3]
 have ag:H b=0:=by simp [H,eU,gg]
 have az:=aR.aP.jq aj hf gA hE hq fV bI
 have au:=aR.aP.jq aj hH ah hE hq fV bI
 simp only [gl,eU,zero_mul,sub_self,zero_sub] at az;simp only [ae,ag,zero_mul,sub_self,zero_sub] at au
 have O:‖∫ t in a..b,f t*E t‖=‖∫ t in a..b,E t*H t‖:=by
  simpa only [norm_mul,ab7,one_mul,norm_neg,H] using congrArg norm az
 have J:‖∫ t in a..b,H t*E t‖=
   ‖∫ t in a..b,E t*(H' t*(q t:Complex)+H t*(q' t:Complex))‖:=by
  simpa only [norm_mul,ab7,one_mul,norm_neg] using congrArg norm au
 rw [O]
 calc
  _=‖∫ t in a..b,H t*E t‖:=by
   congr 1;apply Km;intro t _;ring
  _=_:=J
  _=_:=by
   congr 1;apply Km;intro t _;dsimp [H,H'];ring
theorem Ds {a b d dx cz ct A B C:Real}
  (aj:a<=b) (hd:0< d) (eK:0<=dx) (fh:0<=cz) (en:0<=ct)
  {f f' f'':Real->Complex}
  (hf:∀t∈Icc a b,HasDerivWithinAt f (f' t) (Icc a b) t)
  (cm:∀t∈Icc a b,HasDerivWithinAt f' (f'' t) (Icc a b) t)
  (eu:ContinuousOn f'' (Icc a b))
  (gl:f a=0) (eU:f b=0) (f3:f' a=0) (gg:f' b=0)
  (eS:∀t∈Icc a b,‖f t‖<=dx)
  (az:∀t∈Icc a b,‖f' t‖<=cz)
  (au:∀t∈Icc a b,‖f'' t‖<=ct)
  (bJ:∀t∈Icc a b,d<= |2*A*t+B|):
  ‖∫ t in a..b,f t*wave A B C t‖<=
   (b-a)*(ct/d^2+6*|A| *cz/d^3+12*A^2*dx/d^4):=by
 let v:Real->Real:=λ t=>2*A*t+B
 let q:Real->Real:=λ t=>(v t)⁻¹
 let O:Real->Real:=λ t=> -(2*A)/(v t)^2
 let J:Real->Real:=λ t=>8*A^2/(v t)^3
 have a6 (t:Real) (o:t∈Icc a b):v t ≠ 0:=
  abs_pos.mp (hd.trans_le (bJ t o))
 have hv (t:Real):HasDerivAt v (2*A) t:=by
  simpa only [v,mul_one,id_eq] using! ((hasDerivAt_id t).const_mul (2*A)).add_const B
 have io:ContinuousOn v (Icc a b):=λ t _=>(hv t).continuousAt.continuousWithinAt
 have hq:∀t∈Icc a b,HasDerivWithinAt q (O t) (Icc a b) t:=
  λ t o=>(hv t).hasDerivWithinAt.inv (a6 t o)
 have c5:∀t∈Icc a b,HasDerivWithinAt O (J t) (Icc a b) t:=by
  intro t o
  refine ((hasDerivWithinAt_const t (Icc a b) (-(2*A))).div
   ((hv t).hasDerivWithinAt.pow 2) (pow_ne_zero _ (a6 t o))).congr_deriv ?_
  dsimp [J];field_simp [a6 t o];ring
 have ga:ContinuousOn J (Icc a b):=
  continuousOn_const.div (io.pow 3) (λ t o=>pow_ne_zero 3 (a6 t o))
 have bI (t:Real) (o:t∈Icc a b):v t*q t=1:=mul_inv_cancel₀ (a6 t o)
 have he:=ND aj hf cm eu
  (λ t _=>(Tf A B C t).hasDerivWithinAt) hq c5 ga bI
  gl eU f3 gg
 have es (t:Real) (o:t∈Icc a b): |q t| <=1/d:=by
  dsimp [q];rw [abs_inv,<-one_div];exact one_div_le_one_div_of_le hd (bJ t o)
 have aa (t:Real) (o:t∈Icc a b): |O t| <=2*|A|/d^2:=by
  dsimp [O]
  rw [abs_div,abs_neg,abs_mul,abs_of_pos (show (0:Real)< 2 by norm_num),abs_pow]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hd 2)
   (pow_le_pow_left₀ hd.le (bJ t o) 2)
 have ab (t:Real) (o:t∈Icc a b): |J t| <=8*A^2/d^3:=by
  dsimp [J]
  rw [abs_div,abs_of_nonneg (by positivity:0<=8*A^2),abs_pow]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hd 3)
   (pow_le_pow_left₀ hd.le (bJ t o) 3)
 have aU (t:Real) (o:t∈Icc a b):
   ‖wave A B C t*(f'' t*(q t:Complex)^2+3*f' t*(q t:Complex)*(O t:Complex)+
    f t*((q t:Complex)*(J t:Complex)+(O t:Complex)^2))‖<=
    ct/d^2+6*|A| *cz/d^3+12*A^2*dx/d^4:=by
  rw [norm_mul,norm_wave,one_mul]
  have af:=eS t o
  have ad:=az t o
  have ae:=au t o
  have dX:=es t o
  have c6:=aa t o
  have ag:=ab t o
  calc
   _<=‖f'' t*(q t:Complex)^2‖+‖3*f' t*(q t:Complex)*(O t:Complex)‖+
     ‖f t‖*(‖(q t:Complex)*(J t:Complex)‖+‖(O t:Complex)^2‖):=by
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_);rw [norm_mul];exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
   _<=ct*(1/d)^2+3*cz*(1/d)*(2*|A|/d^2)+
     dx*((1/d)*(8*A^2/d^3)+(2*|A|/d^2)^2):=by
    simp only [norm_mul,norm_pow,VN,SK,aaG]
    gcongr
   _=_:=by
    simp only [div_pow,mul_pow,sq_abs];field_simp;ring
 rw [he]
 calc
  _<=(ct/d^2+6*|A| *cz/d^3+12*A^2*dx/d^4)*|b-a| :=by
   apply Xb;intro t o;exact aU t ((uIcc_of_le aj)▸ uIoc_subset_uIcc o)
  _=_:=by rw [abs_of_nonneg (sub_nonneg.mpr aj),mul_comm]
end aR.Quadratic
namespace aR.cQ
open MeasureTheory Set
open scoped Interval Topology BigOperators
lemma Qj (A u t:Real):aR.Quadratic.wave (A/2) (-u) 0 t=
  VT (Ro*((A*t^2/2-u*t:Real):Complex)):=by
 rw [aR.Quadratic.wave_eq];congr 1;push_cast;ring
lemma WX {w A u t:Real} (hw:0< w) (ad:w<=1/8)
  (hu: |A|/2<= |u|) (ht:t∈Icc (-1/2+w/2) (1/2-w/2)):
  (w/3)*(|A|+|u|)<= |A*t-u| :=by
 have J: |t| <=1/2-w/2:=abs_le.mpr ⟨by linarith [ht.1],ht.2⟩
 have O: |A*t| <= |A| *(1/2-w/2):=by
  rw [abs_mul];exact mul_le_mul_of_nonneg_left J (abs_nonneg A)
 have o: |u| <= |A*t-u|+|A*t| :=by
  calc
   _= |-(A*t-u)+A*t| :=by congr 1; ring
   _<= |-(A*t-u)|+|A*t| :=abs_add_le _ _
   _=_:=by rw [abs_neg]
 have hm:=mul_nonneg (show 0<=1-w/3 by linarith) (sub_nonneg.mpr hu)
 nlinarith
theorem KR {C w A u:Real}
  (bl:0<=C)
  (bm:∀x, |deriv SI x| <=C)
  (bX:∀x, |deriv (deriv SI) x| <=C)
  (hw:0< w) (ad:w<=1/8) (hA:A ≠ 0) (hu: |A|/2<= |u|):
  ‖∫ t:Real,(value w t:Complex)*VT (Ro*((A*t^2/2-u*t:Real):Complex))‖<=
   (180*C+243)/(w^4*(|A|+|u|)^2):=by
 let a:Real:= -1/2+w/2
 let b:Real:=1/2-w/2
 let S:Real:= |A|+|u|
 let d:Real:=(w/3)*S
 have hS:0< S:=(abs_pos.mpr hA).trans_le (le_add_of_nonneg_right (abs_nonneg u))
 have hd:0< d:=by dsimp [d]; positivity
 have aj:a<=b:=by dsimp [a,b]; linarith
 have ai:b-a<=1:=by dsimp [a,b]; linarith
 have hf (t:Real):HasDerivAt (λ x=>(value w x:Complex)) (first w t:Complex) t:=
  (hasDerivAt_value w t).ofReal_comp
 have cm (t:Real):HasDerivAt (λ x=>(first w x:Complex)) (second w t:Complex) t:=
  (FH w t).ofReal_comp
 have eu:ContinuousOn (λ x=>(second w x:Complex)) (Icc a b):=
  (Complex.continuous_ofReal.comp (QZ w)).continuousOn
 have aa:(value w a:Complex)=0:=by
  rw [g9 hw ad (by dsimp [a]; linarith),XM]
 have hvb:(value w b:Complex)=0:=by
  rw [gO hw ad (by dsimp [b]; linarith),XM]
 have gl:(first w a:Complex)=0:=by
  rw [JE hw ad (by dsimp [a]; linarith),XM]
 have eU:(first w b:Complex)=0:=by
  rw [F7 hw ad (by dsimp [b]; linarith),XM]
 have eS (t:Real) (_ht:t∈Icc a b):‖(value w t:Complex)‖<=1:=by
  rw [VN,SK,abs_of_nonneg (value_bounds hw ad t).1];exact (value_bounds hw ad t).2
 have az (t:Real) (_ht:t∈Icc a b):‖(first w t:Complex)‖<=2*C/w:=by
  simpa only [VN,SK] using first_bound hw bm t
 have au (t:Real) (_ht:t∈Icc a b):‖(second w t:Complex)‖<=2*C/w^2:=by
  simpa only [VN,SK] using WK hw bX t
 have bJ (t:Real) (O:t∈Icc a b):d<= |2*(A/2)*t+(-u)| :=by
  have he:2*(A/2)*t+(-u)=A*t-u:=by ring
  rw [he];exact WX hw ad hu O
 have aT:=aR.Quadratic.Ds
  (A:=A/2) (B:= -u) (C:=0) aj hd (by norm_num:(0:Real)<=1)
  (by positivity:0<=2*C/w) (by positivity:0<=2*C/w^2)
  (λ t _=>(hf t).hasDerivWithinAt) (λ t _=>(cm t).hasDerivWithinAt) eu
  aa hvb gl eU eS az au bJ
 have bk:∀t,t<=a\/b<=t->(value w t:Complex)=0:=by
  intro t O;rcases O with O | O
  ·
   rw [g9 hw ad (by dsimp [a] at O; linarith),XM]
  ·
   rw [gO hw ad (by dsimp [b] at O; linarith),XM]
 rw [aR.Quadratic.jE bk] at aT
 let K:Real:=(2*C/w^2)/d^2+6*|A/2| *(2*C/w)/d^3+12*(A/2)^2*1/d^4
 have hK:0<=K:=by dsimp [K]; positivity
 have i1: |A| <=S:=le_add_of_nonneg_right (abs_nonneg u)
 have fA: |A/2| <=S/2:=by
  rw [abs_div,abs_of_pos (show (0:Real)< 2 by norm_num)]
  exact div_le_div_of_nonneg_right i1 (by norm_num)
 have fS:(A/2)^2<=S^2/4:=by
  have h:=pow_le_pow_left₀ (abs_nonneg A) i1 2
  rw [sq_abs] at h;nlinarith
 have b4:K<=(180*C+243)/(w^4*S^2):=by
  calc
   _<=(2*C/w^2)/d^2+6*(S/2)*(2*C/w)/d^3+12*(S^2/4)*1/d^4:=by
    dsimp [K]
    gcongr
   _=_:=by
    dsimp [d];field_simp;ring
 have o:(b-a)*K<=(180*C+243)/(w^4*S^2):=
  ((mul_le_mul_of_nonneg_right ai hK).trans_eq (one_mul K)).trans b4
 have J:=aT.trans o
 simpa only [Qj] using J
theorem xO {C w T β k:Real}
  (bl:0<=C)
  (bm:∀x, |deriv SI x| <=C)
  (bX:∀x, |deriv (deriv SI) x| <=C)
  (hw:0< w) (ad:w<=1/8) (hT:0< T) (aX:β ≠ 0)
  (hk:T*|β|/2<= |k|):
  ‖∫ t:Real,(value w t:Complex)*VT
    (Ro*(((2*RJ*β*T)*t^2/2-(2*RJ*k)*t:Real):Complex))‖<=
   (45*C+61)/(w^4*(T*|β|+|k|)^2):=by
 let S:Real:=T*|β|+|k|
 have hS:0< S:=(mul_pos hT (abs_pos.mpr aX)).trans_le
  (le_add_of_nonneg_right (abs_nonneg k))
 have hp:0< 2*RJ:=by positivity
 have hA:2*RJ*β*T ≠ 0:=by positivity
 have J: |2*RJ*β*T| =2*RJ*(T*|β|):=by
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (show (0:Real)< 2 by norm_num),
   abs_of_pos ZQ,abs_of_pos hT]
  ring
 have o: |2*RJ*k| =2*RJ*|k| :=by
  rw [abs_mul,abs_of_pos hp]
 have bJ: |2*RJ*β*T|/2<= |2*RJ*k| :=by
  rw [J,o];nlinarith [mul_le_mul_of_nonneg_left hk hp.le]
 have h:=KR bl bm bX hw ad hA bJ
 have he: |2*RJ*β*T|+|2*RJ*k| =2*RJ*S:=by
  rw [J,o];dsimp [S];ring
 rw [he] at h
 have eQ:1<=RJ^2:=by nlinarith [abY]
 have O:4*w^4*S^2<=w^4*(2*RJ*S)^2:=by
  calc
   _=(4*w^4*S^2)*1:=by ring
   _<=(4*w^4*S^2)*RJ^2:=mul_le_mul_of_nonneg_left eQ (by positivity)
   _=_:=by ring
 refine h.trans ?_
 calc
  _<=(180*C+243)/(4*w^4*S^2):=
   div_le_div_of_nonneg_left (by positivity) (by positivity) O
  _<=(180*C+244)/(4*w^4*S^2):=
   div_le_div_of_nonneg_right (by linarith) (by positivity)
  _=(45*C+61)/(w^4*S^2):=by field_simp; ring
lemma Cm {s:Real} (hs:0< s):
  Summable (λ n:Nat=>1/(s+n+1)^2)/\(∑' n:Nat,1/(s+n+1)^2)<=1/s:=by
 let u:Nat->Real:=λ n=>1/(s+n+1)^2
 let v:Nat->Real:=λ n=>1/(s+n)
 have O (n:Nat):u n<=v n-v (n+1):=by
  have hn:0< s+(n:Real):=by positivity
  dsimp [u,v];push_cast;simp only [<-add_assoc]
  have he:1/(s+(n:Real))-1/(s+(n:Real)+1)=
    1/((s+n)*(s+n+1)):=by field_simp; ring
  rw [he]
  apply div_le_div_of_nonneg_left zero_le_one (mul_pos hn (by positivity))
  nlinarith
 have t (N:Nat):(∑ n∈aa1 N,u n)<=1/s:=by
  have h:=S6 (λ n (_:n∈aa1 N)=>O n)
  have ht:=Finset.sum_range_sub' v N
  have d1:v 0=1/s:=by simp [v]
  have J:0<=v N:=by dsimp [v]; positivity
  rw [ht,d1] at h;linarith
 have o (n:Nat):0<=u n:=by dsimp [u]; positivity
 exact ⟨summable_of_sum_range_le o t,Real.tsum_le_of_sum_range_le o t⟩
noncomputable def bU (s:Real) (k:Int):Real:=
 if k=0 then 0 else 1/(s+|(k:Real)|)^2
lemma u9 (s:Real) (k:Int):
  0<=bU s k:=by
 unfold bU
 split_ifs<;>positivity
lemma Cn {s:Real} (hs:0< s):
  Summable (bU s)/\(∑' k:Int,bU s k)<=2/s:=by
 obtain ⟨hu,J⟩:=Cm hs
 have hp:(λ n:Nat=>bU s (n+1))=
   (λ n:Nat=>1/(s+n+1)^2):=by
  funext n
  have o:(n:Int)+1 ≠ 0:=ne_of_gt (by positivity)
  simp [bU,o,abs_of_nonneg (by positivity:0<=(n:Real)+1),add_assoc]
 have o:(λ n:Nat=>bU s (-(n+1)))=
   (λ n:Nat=>1/(s+n+1)^2):=by
  funext n
  have o: -((n:Int)+1)≠ 0:=neg_ne_zero.mpr (ne_of_gt (by positivity))
  simp only [bU,ite_eq_right o,abB,adk,
   Y8,Int.cast_one,abs_neg]
  rw [abs_of_nonneg (by positivity:0<=(n:Real)+1)]
  congr 2;ring
 have t:Summable (λ n:Nat=>bU s (n+1)):=hp.symm ▸ hu
 have O:Summable (λ n:Nat=>bU s (-(n+1))):=o.symm ▸ hu
 refine ⟨t.of_add_one_of_neg_add_one O,?_⟩;rw [tsum_of_add_one_of_neg_add_one t O,hp,o]
 have aN:bU s 0=0:=by simp [bU]
 rw [aN,add_zero]
 calc
  _<=1/s+1/s:=add_le_add J J
  _=2/s:=by ring
noncomputable def dS (w T β:Real) (k:Int):Real:=
 if T*|β|/2< |(k:Real)| then
  ‖∫ t:Real,(value w t:Complex)*VT
   (Ro*(((2*RJ*β*T)*t^2/2-(2*RJ*(k:Real))*t:Real):Complex))‖
 else 0
lemma LW (w T β:Real) (k:Int):dS w T β k=
  if T*|β|/2< |(k:Real)| then
   ‖∫ t:Real,(value w t:Complex)*VT
    (Ro*(((2*RJ*β*T)*t^2/2-(2*RJ*(k:Real))*t:Real):Complex))‖
  else 0:=by
 unfold dS
 rfl
theorem AG {C w T β:Real}
  (bl:0<=C)
  (bm:∀x, |deriv SI x| <=C)
  (bX:∀x, |deriv (deriv SI) x| <=C)
  (hw:0< w) (ad:w<=1/8) (hT:0< T) (aX:β ≠ 0):
  Summable (dS w T β)/\
   (∑' k:Int,dS w T β k)<=
    2*(45*C+61)/(w^4*(T*|β|)):=by
 let s:Real:=T*|β|
 let K:Real:=(45*C+61)/w^4
 have hs:0< s:=mul_pos hT (abs_pos.mpr aX)
 have hK:0<=K:=by dsimp [K]; positivity
 obtain ⟨t,a2⟩:=Cn hs
 have eC:Summable (λ k:Int=>K*bU s k):=
  t.mul_left K
 have b5 (k:Int):0<=dS w T β k:=by
  unfold dS
  split_ifs<;>positivity
 have aU (k:Int):dS w T β k<=K*bU s k:=by
  by_cases O:T*|β|/2< |(k:Real)|
  ·
   have J:k ≠ 0:=by
    intro he;subst k;simp only [Int.cast_zero,abs_zero] at O
    have:0< T*|β| :=hs
    linarith
   rw [dS,ite_eq_left O,bU,ite_eq_right J]
   calc
    _<=(45*C+61)/(w^4*(T*|β|+|(k:Real)|)^2):=
     xO bl bm bX hw ad hT aX O.le
    _=K*(1/(s+|(k:Real)|)^2):=by
     dsimp [K,s];simp only [div_eq_mul_inv,mul_inv_rev,one_mul];ring
  ·
   rw [dS,ite_eq_right O];exact mul_nonneg hK (u9 s k)
 have o:Summable (dS w T β):=
  Summable.of_nonneg_of_le b5 aU eC
 refine ⟨o,?_⟩
 calc
  _<=∑' k:Int,K*bU s k:=
   o.tsum_le_tsum aU eC
  _=K*(∑' k:Int,bU s k):=tsum_mul_left
  _<=K*(2/s):=mul_le_mul_of_nonneg_left a2 hK
  _=2*(45*C+61)/(w^4*(T*|β|)):=by dsimp [K,s]; ring
end aR.cQ
noncomputable section
open MeasureTheory
open scoped BigOperators Topology
namespace aR.Fourier
def partialSum (S:Finset Int) (F:C(UnitAddCircle,Complex)):C(UnitAddCircle,Complex):=
 ∑ k∈S,fourierCoeff F k • fourier k
@[simp] lemma RG (S:Finset Int) (F:C(UnitAddCircle,Complex)) (x:UnitAddCircle):
  partialSum S F x=∑ k∈S,fourierCoeff F k*fourier k x:=by
 simp [partialSum,smul_eq_mul]
def nJ (S:Finset Int) (F:C(UnitAddCircle,Complex)):Real:=
 ∑' k:{k:Int//k∉S},‖fourierCoeff F k.1‖
lemma Wh (S:Finset Int) (F:C(UnitAddCircle,Complex)):0<=nJ S F:=
 tsum_nonneg (λ _=>norm_nonneg _)
theorem nO (S:Finset Int) (F:C(UnitAddCircle,Complex))
  (bO:Summable (λ k:Int=>‖fourierCoeff F k‖)):
  ‖partialSum S F - F‖<=nJ S F:=by
 have t:=hasSum_fourier_series_of_summable (Summable.of_norm bO)
 have o:=t.summable.sum_add_tsum_compl (s:=S)
 rw [t.tsum_eq] at o
 change partialSum S F+
  (∑' k:{k:Int//k∉S},fourierCoeff F k.1 • fourier k.1)=F at o
 have he:partialSum S F - F=
   -(∑' k:{k:Int//k∉S},fourierCoeff F k.1 • fourier k.1):=by
  calc
   _=partialSum S F - (partialSum S F+
     ∑' k:{k:Int//k∉S},fourierCoeff F k.1 • fourier k.1):=
    congrArg (λ G:C(UnitAddCircle,Complex)=>partialSum S F - G) o.symm
   _=_:=by simp
 have J:Summable (λ k:{k:Int//k∉S}=>
   ‖fourierCoeff F k.1 • (fourier k.1:C(UnitAddCircle,Complex))‖):=by
  simpa only [norm_smul,fourier_norm,mul_one,aae] using! bO.subtype (λ k=>k∉S)
 rw [he,norm_neg]
 have h:=norm_tsum_le_tsum_norm J
 simpa only [norm_smul,fourier_norm,mul_one,nJ] using h
theorem AY (S:Finset Int) (F:C(UnitAddCircle,Complex))
  (bO:Summable (λ k:Int=>‖fourierCoeff F k‖)) (x:UnitAddCircle):
  ‖partialSum S F x - F x‖<=nJ S F:=
 ((partialSum S F - F).norm_coe_le_norm x).trans (nO S F bO)
lemma Dz (F:C(UnitAddCircle,Complex))
  (hF:∀x,‖F x‖<=1) (k:Int):‖fourierCoeff F k‖<=1:=by
 unfold fourierCoeff
 have ag:∀ᵐ x:UnitAddCircle ∂U6,
   ‖fourier (-k) x • F x‖<=1:=by
  filter_upwards [] with x
  rw [norm_smul,show ‖fourier (-k) x‖=(1:Real) from aaD _,one_mul];exact hF x
 simpa using norm_integral_le_of_norm_le_const ag
lemma rJ (F:C(UnitAddCircle,Complex)):
  HasSum (λ k:Int=>‖fourierCoeff F k‖^2)
   (∫ x:UnitAddCircle,‖F x‖^2 ∂U6):=by
 have h:=hasSum_sq_fourierCoeff (F.toLp 2 U6 Complex)
 simp_rw [fourierCoeff_toLp] at h
 have he:(∫ x:UnitAddCircle,‖(F.toLp 2 U6 Complex) x‖^2
   ∂U6)=∫ x:UnitAddCircle,‖F x‖^2 ∂U6:=by
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) U6 (𝕜:=Complex) F]
   with x hx
  rw [hx]
 rwa [he] at h
theorem qK (S:Finset Int) (F:C(UnitAddCircle,Complex))
  (hF:∀x,‖F x‖<=1) (bO:Summable (λ k:Int=>‖fourierCoeff F k‖)):
  (∫ x:UnitAddCircle,‖F x‖^2 ∂U6) - nJ S F<=
   ∑ k∈S,‖fourierCoeff F k‖^2:=by
 have o:=rJ F
 have t:=o.summable.sum_add_tsum_compl (s:=S)
 rw [o.tsum_eq] at t
 change (∑ k∈S,‖fourierCoeff F k‖^2)+
  (∑' k:{k:Int//k∉S},‖fourierCoeff F k.1‖^2)=
   ∫ x:UnitAddCircle,‖F x‖^2 ∂U6 at t
 have J:(∑' k:{k:Int//k∉S},‖fourierCoeff F k.1‖^2)<=nJ S F:=by
  apply Summable.tsum_le_tsum
   (hf:=o.summable.subtype (λ k=>k∉S))
   (hg:=bO.subtype (λ k=>k∉S))
  intro k;change ‖fourierCoeff F k.1‖^2<=‖fourierCoeff F k.1‖
  have O:=Dz F hF k.1
  nlinarith only [mul_nonneg (norm_nonneg (fourierCoeff F k.1)) (sub_nonneg.mpr O)]
 linarith only [t,J]
theorem Lb (S:Finset Int) (F:C(UnitAddCircle,Complex))
  (hF:∀x,‖F x‖<=1) (bO:Summable (λ k:Int=>‖fourierCoeff F k‖))
  {q:Real} (aT:nJ S F<=q)
  (a0:1 - q<=∫ x:UnitAddCircle,‖F x‖^2 ∂U6):
  ‖partialSum S F - F‖<=q/\1 - 2*q<=∑ k∈S,‖fourierCoeff F k‖^2:=by
 refine ⟨(nO S F bO).trans aT,?_⟩
 have h:=qK S F hF bO
 linarith only [h,aT,a0]
theorem wD (h:Nat) (F:C(UnitAddCircle,Complex))
  (hF:∀x,‖F x‖<=1) (bO:Summable (λ k:Int=>‖fourierCoeff F k‖))
  {q:Real} (aT:nJ (Xd (-(h:Int)) h) F<=q)
  (a0:1 - q<=∫ x:UnitAddCircle,‖F x‖^2 ∂U6):
  ‖partialSum (Xd (-(h:Int)) h) F - F‖<=q/\
   1 - 2*q<=∑ k∈Xd (-(h:Int)) h,‖fourierCoeff F k‖^2:=
 Lb _ F hF bO aT a0
end aR.Fourier
end

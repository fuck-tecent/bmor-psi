import Conjectures.Erdos.P1156.ThinMoment

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace P1156NamesThin
alias ak := mul_nonneg
alias aD := nsmul_eq_mul
alias aM := le_trans
alias aT := mul_assoc
alias aZ := if_pos
alias bk := mul_le_mul
alias bA := if_neg
alias bH := sq_nonneg
alias bI := div_mul_cancel₀
alias bJ := le_add_of_nonneg_right
alias bV := one_div_le_one_div_of_le
alias bW := div_le_iff₀
alias bZ := congrArg
alias cr := pow_add
alias cK := abs_of_nonneg
alias cY := mul_comm
alias du := div_mul_eq_mul_div
alias dC := le_div_iff₀
alias dQ := mul_le_of_le_one_left
alias dX := add_nonneg
alias dZ := mul_left_comm
alias ei := mul_zero
alias ej := le_add_of_nonneg_left
alias es := div_eq_mul_inv
alias eD := sub_le_self
alias eK := min_le_right
alias eL := zero_mul
alias eO := min_eq_left
alias eS := le_add_of_nonneg_of_le
alias eT := mul_le_of_le_one_right
alias eV := mul_add
alias eZ := one_div
alias fy := le_max_right
alias fG := le_add_of_le_of_nonneg
alias fI := abs_nonneg
alias fO := le_max_left
alias fU := mul_nonpos_of_nonpos_of_nonneg
alias fW := one_le_pow₀
alias fY := pow_zero
alias gy := le_mul_of_one_le_right
alias gC := min_le_left
alias gN := le_of_eq
alias gZ := mul_div_cancel₀
alias hJ := mul_div_assoc
alias hO := add_zero
alias ik := mul_right_comm
alias ir := zero_add
alias ix := le_self_pow₀
alias iG := sub_le_sub_left
alias iJ := div_le_div_iff₀
alias iK := pow_succ
alias iL := pow_nonneg
alias iV := le_of_not_ge
alias jq := add_mul
alias jC := le_total
alias jD := inv_mul_eq_div
alias jE := pow_pos
alias jF := true_and
alias jI := lt_of_not_ge
alias jO := pow_one
alias jP := neg_mul
alias kF := sub_le_sub
alias kL := div_pos
alias kP := le_sub_iff_add_le
alias kV := add_comm
alias lC := pow_mul
alias lE := two_mul
alias lG := abs_mul
alias lQ := mul_pos
alias mA := div_pow
alias mB := mul_sub
alias mG := add_div
alias mH := mul_neg
alias mM := min_eq_right
alias mX := mul_pow
alias nr := and_comm
alias nI := sub_mul
alias M9 := le_rfl
alias N1 := add_le_add
alias N2 := one_mul
alias N3 := abs_le
alias N4 := sub_nonneg
alias N5 := mul_one
alias N6 := sub_zero
alias N7 := le_min
alias N8 := div_nonneg
alias N9 := zero_le_one
alias O1 := sub_self
alias O2 := add_le_add_left
alias O3 := mul_div_right_comm
end P1156NamesThin

section
open OMA.S_erdos_1156 renaming Fam->Mo
open Finset renaming mem_filter->ac,mem_sdiff->ag,mem_powersetCard->ah,sum_le_sum_of_subset_of_nonneg->ao,card_le_card->aC,sum_le_sum->aE,sum_add_distrib->aH,filter_subset->aJ,eq_of_subset_of_card_le->aL,inter_subset_left->aN,sdiff_subset->aO,card_powersetCard->aP,disjoint_iff_inter_eq_empty->aQ,mem_inter->aR,sum_congr->aX,disjoint_left->bg,sum_filter->bv,card_fin->bB,sum_sub_distrib->bC,powersetCard_mono->bD,mem_union->bF,mem_image->bG,mem_biUnion->bN,card_sdiff_add_card_inter->bO,subset_univ->bT,union_biUnion->bX,sdiff_eq_self_of_disjoint->cj,card_union_add_card_inter->cA,not_disjoint_iff->cD,mem_union_right->cF,inter_subset_right->cO,card_union_of_disjoint->cQ,inter_comm->cU,card_pos->cZ,sdiff_subset_sdiff->dk,mem_union_left->dG,induction_on->dH,singleton_subset_iff->dJ,card_union_le->dK,ext_iff->dO,card_insert_of_notMem->dR,sum_subset->dT,card_sdiff_of_subset->dV,card_empty->dY,mem_singleton->eg,card_biUnion_le->ek,card_erase_of_mem->eB,sdiff_eq_empty_iff_subset->eE,filter_mem_eq_inter->eH,not_disjoint_iff_nonempty_inter->eM,disjoint_union_right->eQ,inter_subset_inter->eR,mem_erase->eW,card_image_of_injOn->eY,mem_Icc->fo,subset_insert->fC,sum_comm->fE,inter_eq_right->fJ,subset_union_left->fK,sum_union_inter->fP,erase_subset->fV,sum_filter_add_sum_filter_not->gi,card_singleton->gj,mem_powerset->gw,card_eq_zero->gx,card_le_univ->gA,single_le_sum->gD,sum_eq_zero->gF,mem_product->gJ,subset_inter_iff->gK,mem_insert->gM,subset_union_right->gP,subset_biUnion_of_mem->gQ,not_nonempty_iff_eq_empty->gT,sum_image->gV,sum_fiberwise_of_maps_to->hH,mem_univ->hR,mem_image_of_mem->hS,sum_sdiff->io,card_biUnion->iC,insert_subset->iH,sum_eq_single_of_mem->iO,card_le_one->iQ,card_product->iT,card_image_le->iX,mem_insert_self->iZ,sum_neg_distrib->jn,mem_singleton_self->jy,subset_iff->jB,card_filter_le->jG,card_filter_add_card_filter_not->jJ,sdiff_union_of_subset->jL,sum_boole->jM,filter_subset_filter->jS,empty_subset->kq,insert_erase->kv,mem_range->ky,prod_const->kB,sdiff_sdiff_eq_self->kE,card_sdiff->kH,eq_empty_of_forall_notMem->kK,mem_insert_of_mem->kM,card_univ->kT,sum_union->kX,card_pair->kZ,card_le_card_of_injOn->lI,sum_div->lS,prod_pow_eq_pow_sum->lU,sum_pos->mh,notMem_erase->mE,union_subset->mN,card->mP
open Fintype renaming card->iE,card_fin->kW
open List renaming mem_append->aF,mem_filter->aK,mem_toFinset->bx,mem_map->ck,mem_cons_of_mem->cB,filter_append->dB,sum_toFinset->dL,mem_cons_self->dP,cons_append->fA,mem_append_left->gq,map_cons->gH,sum_cons->gI,sum_nonneg->gW,nodup_append->hE,mem_of_mem_erase->iI,filter_filter->jz,nil_append->jY,map_map->kx,prod_toFinset->kG,append_assoc->kO,filter_true->lh,sum_eq_zero->li,nodup_cons->lH,mem_append_right->lJ,erase_cons_tail->lO,map_congr_left->lV,filter_eq_self->lW,filter_cons->mO,map_append->mV,sum_append->mW,mem_cons->nD,map->nO
open Nat renaming cast_le->aB,cast_choose_two->cG,choose_le_choose->cH,sub_le->cJ,choose->cS,cast_add->dI,mul_le_mul_left->eI,cast_pos->eJ,choose_le_pow->fd,cast_sum->fu,choose_pos->fF,eq_zero_of_not_pos->fN,choose_succ_right_eq->fX,choose_succ_succ->fZ,pow_le_pow_left->gv,cast_zero->gE,cast_sub->gX,choose_mul->hZ,mul_le_mul->ig,choose_eq_zero_of_lt->iW,pos_of_ne_zero->jA,factorial_mul_descFactorial->jK,choose_one_right->jT,choose_symm->jV,pow_sub_le_descFactorial->jW,add_le_add_left->jZ,cast_one->kj,cast_mul->ku,add_sub_cancel->kA,add_le_add->kD,add_sub_of_le->kN,descFactorial_le_pow->kQ,factorial->kR,card_Icc->lq,le_mul_of_pos_left->lD,zero_le->lK,mul_le_mul_right->lM,pow_le_pow_right->lN,card_Ico->mC,lt_succ_of_le->mJ,le_of_lt_succ->mL,le_succ->mQ,one_le_cast->mR,cast_succ->nB,sub_self->nG
open OMA.S_erdos_1156 renaming inside->aA,Block->aG,pairs->aI,tiny->aV,mulR->aW,free->aY,mulL->bj,RangeOK->bs,nuSize->bw,powN->bE,theta->bS,coin->cx,leftV->cC,coinPos->cE,fair->cI,inside_sub->cR,tiny_pow->cW,denseTrial->dA,edgesIn->dD,fibers->dE,shapes->dF,largeScale->dN,Ipair->dS,localTheta->dU,family->dW,condWt->eo,disj->ev,countIn->ey,ordinary->eF,cancelR->eG,Graph->eN,unionV->fz,Profile->fB,Thick->fQ,roundBounds->fR,coinEq->fS,powR->fT,cancelL->gs,proper->gB,proper_iff->gO,admissS->gR,Item->gS,universeB->gU,tests->gY,frac->iy,exceptional->iA,partWeight->iF,admB->iU,expInc->jv,star->jN,penalty->jQ,packs->jR,indep->jU,powL->kI,bins->kJ,Base->kU,component->kY,L40_s3->lL,normalizer->lY,tokens->lZ,Thin->mI,bias->ny,linked->nA,available->nF,Params->nH,Stats->nK,capOK->nN
open Real renaming log_le_sub_one_of_pos->cX,log_rpow->eX,add_one_le_exp->fg,log_mul->fj,log_le_log_iff->fD,rpow_natCast->fH,log_two_gt_d9->gG,log_le_log->gL,log_two_lt_d9->hI,log_pow->hL,rpow_add->hN,exp_pos->iB,exp_le_one_iff->jH,rpow_pos_of_pos->jX,log_div->ko,rpow_neg->kz,log_nonneg->lA,exp_add->lB,log_inv->lF,exp_sum->my,rpow_def_of_pos->mU,log_one->mY,exp_neg->nh,log_exp->nj,one_le_exp_iff->nx,exp_zero->nL
open Set renaming InjOn->gr,MapsTo->lX,Icc->nJ
open P1156NamesThin (ak aD aM aT aZ bk bA bH bI bJ bV bW bZ cr cK cY du dC dQ dX dZ ei ej es eD eK eL eO eS eT eV eZ fy fG fI fO fU fW fY gy gC gN gZ hJ hO ik ir ix iG iJ iK iL iV jq jC jD jE jF jI jO jP kF kL kP kV lC lE lG lQ mA mB mG mH mM mX nr nI)
open Finset renaming sum_const->M3,mul_sum->M4,sum_mul->M5,sum_nonneg->M6,mem_Icc->M7
open P1156NamesThin (M9 N1 N2 N3 N4 N5 N6 N7 N8 N9 O1 O2 O3)
open OMA.S_erdos_1156 renaming castNN->O4,clean->O5
namespace OMA.S_erdos_1156.PlantCalc
open Real Finset Filter Classical
noncomputable section
open OMA.S_erdos_1156 renaming Fam->Lf,regular->Ll,tailB->Ln,matchings->Lr,sparseTrial->Lu,pwr->Lw
namespace ThinCalc
open OMA.S_erdos_1156.PlantCalc.ThinCalc renaming f4->LA,nS->LB,charge->LD,mark->LF
section
variable {n b c k:Nat}{x α β w z:Real}{H P G S F T A C:Lf n}
 {U V R B:aG n}{W:aG n->Real}
def Tx(W:aG n->Real)(F:Lf n)(U V:aG n):Real:=
 if U=V then 0 else W V*(p (F∪aI U) V-p F V)
lemma Ty(g:0<=W V):0<=Tx W F U V:=by
 unfold Tx;split
 ·exact lf
 exact ak g (ZH (pd ..))
lemma Tz(W:aG n->Real)(F:Lf n)(U V:aG n):
 Tg W F U*Tx W F U V=(if U=V then 0 else Th W F U V):=by
 unfold Tx Th;split<;>ring
lemma TA(F:Lf n)(g:0<=W V):0<=Tg W F V:=ak g (p0 ..)
lemma TB(g:∀V,0<=W V)(e:S=A∪T)
 (h:∀U∈A,(∑V∈S,Tx W F U V)+(∑V∈T,Tx W F U V)<=2*z)
 (p:0<=z)(m:(∑U∈A,Tg W F U)<=w):
 LB (Th W F) S<=w*z+LB (Th W F) T:=by
 let f:=λ U V=>Tg W F U*Tx W F U V;have a U V:0<=f U V:=ak (TA F (g _)) (Ty (g _));have b U V:f U V=f V U:=by
  unfold f;rw[Tz,Tz,Tk W F U V];by_cases h:U=V
  ·rw[aZ h,aZ h.symm]
  rw[bA h,bA (Ne.symm h)]
 have l:(∑U∈S,∑V∈S,f U V)<=
  (∑U∈A,∑V∈S,f U V)+(∑U∈T,∑V∈S,f U V):=by
  rw[e];exact Tu (λ _=>WU λ _ _=>a ..) lf lf
 have r:(∑U∈T,∑V∈S,f U V)<=
  (∑U∈A,∑V∈T,f U V)+(∑U∈T,∑V∈T,f U V):=by
  rw[fE];have h:(∑U∈T,∑V∈T,f U V)=(∑V∈T,∑U∈T,f U V):=fE;rw[h,e];refine Tu (λ _=>WU λ _ _=>a ..) ?_ lf;exact aE λ _ _=>aE λ _ _=>(b ..).le
 have k:(∑U∈A,∑V∈S,f U V)+(∑U∈A,∑V∈T,f U V)<=w*(2*z):=by
  rw[<-aH];refine lt ?_ (aW m (by positivity))
  rw[WS];refine aE λ U u=>?_;unfold f;rw[<-XV,<-XV,<-eV];exact bj (h U u) (TA F (g _))
 change (∑U∈S,∑V∈S,if U=V then 0 else Th W F U V)/2<=_;simp only[LB,<-Tz];change (∑U∈S,∑V∈S,f U V)/2<=w*z+(∑U∈T,∑V∈T,f U V)/2;linarith only[l,r,k]
lemma TC(g:∀V,0<=W V)(e:S=A∪T)
 (h:∀U∈A,(∑V∈S,Tx W F U V)<=z)
 (p:0<=z)(m:(∑U∈A,Tg W F U)<=w):
 LB (Th W F) S<=w*z+LB (Th W F) T:=by
 refine TB g e ?_ p m;intro U u;rw[lE];exact aa (h U u) ((ao
  (show T⊆S by rw[e];exact gP) (λ V _ _=>Ty (g V))).trans (h U u))
lemma TD(F:Lf n)(U:aG n):p F U<=1:=
 by unfold p cI Lw;exact(bV Vh (po (by norm_num))).trans (by norm_num)
lemma TE(i:LA (F∪aI U) V=LA F V):Tx W F U V=0:=by
 simp[Tx,p,i]
lemma TF(v:0<=W V):Tx W F U V<=W V*p (F∪aI U) V:=by
 unfold Tx;split
 ·exact ak v (p0 ..)
 exact bj (eD _ (p0 ..)) v
lemma TG(h:LA (F∪aI U) V≠LA F V):2<=#(V∩U):=by
 obtain⟨E,i,j,_⟩:=To h;rw[<-(jc i).2];exact aC (WH (jc j).1 (jc i).1)
lemma TH(v:0<=W V)(i:#(V∩U)<=k):
 Tx W F U V<=((2:Real)^(k.choose 2)-1)*Ti W F U V:=by
 by_cases y:LA (F∪aI U) V=LA F V
 ·rw[TE y,Ti,aZ y,ei]
 have j:=bO (LA F V) (aI U);have l:LA F V\aI U=LA (F∪aI U) V:=by ext;simp[LA];tauto
 rw[l] at j;have h:=aC (eR
  (show LA F V⊆aI V from ss) (Subset.refl (aI U)))
 rw[Uv,show #(aI (V∩U))=(V∩U).card.choose 2 by rw[aI,aP]] at h
 have m:#(LA F V)<=#(LA (F∪aI U) V)+k.choose 2:=by
  have:=cH 2 i;omega
 have e:=bV (by positivity) (fT Hd2 m)
 rw[cr,<-div_div,bW (by positivity)] at e
 change p (F∪aI U) V<=p F V*2^(k.choose 2) at e;rw[Ti,bA y];unfold Tx;split
 ·exact ak (ZH (po (by norm_num))) (TA F v)
 unfold Tg;linarith only[bj e v]
lemma TI(v:0<=W V)(i:#(V∩U)<=2):
 Tx W F U V<=Ti W F U V:=by
 have t:=TH (F:=F) v i;norm_num[cS] at t;exact t
lemma TJ(v:#V=2)(i:LA (F∪aI U) V≠LA F V):V⊆U:=by
 obtain⟨E,a,j,_⟩:=To i;rw[<-aL (jc j).1
  (by rw[v,(jc j).2])];exact(jc a).1
lemma TK(W:aG n->Real)(F:Lf n):
 LB (Th W F) (aI univ)=0:=by
 simp only[LB,<-Tz];suffices (∑U∈aI (univ:aG n),∑V∈aI univ,Tg W F U*Tx W F U V)=0 by
  rw[this,Vg]
 refine gF λ U u=>gF λ V v=>?_;by_cases i:LA (F∪aI U) V=LA F V
 ·rw[TE i,ei]
 have h:=aL (TJ (jc v).2 i)
  (by rw[(jc u).2,(jc v).2])
 rw[Tx,aZ h.symm,ei]
lemma TL(_g:∀V,0<=W V)(j:∀V:aG n,#V=2->W V=α)
 (an:0<=α)(s:#U=c)(F:Lf n):
 (∑V∈aI univ,Tx W F U V)<=d c*α/2:=by
 let E:=aI (univ:aG n);have t:E.filter (·⊆U)=aI U:=by
  ext V;simp[E,aI,nr]
 have r:(∑V∈E,if V⊆U then α/2 else 0)=d c*α/2:=by
  rw[<-bv,t,qS,aD,aI,aP,s,d,hJ]
 refine lt (aE ?_) r.le;intro V v;have h:#V=2:=(jc v).2;by_cases i:LA (F∪aI U) V=LA F V
 ·rw[TE i];split<;>positivity
 have m:1/2<=p F V:=by
  have y:=fT Hd2 (aC
   (show LA F V⊆aI V from ss))
  rw[aI,aP,h] at y;norm_num[cS] at y;unfold p cI Lw;exact bV (by positivity) y
 rw[aZ (TJ h i),Tx,j V h];split
 ·positivity
 linarith only[bj (TD (F∪aI U) V) an,bj m an]
lemma TM(r:V∈Uo b H P): #V=b-1∧#(aI V∩aA (H∪P))<=1:=by
 obtain⟨t,l⟩:=jb r;obtain⟨s,h⟩:=jc (ja t).1;refine⟨h,?_⟩;have e:aI V∩aA (H∪P)=aI V∩aA P:=by
  refine Yi ?_ (eR Subset.rfl (by unfold aA;rw[bX];exact gP))
  intro E i;obtain⟨u,v⟩:=jd i;obtain⟨X,x,y⟩:=Za v;rcases je x with j|j
  ·obtain⟨a,k⟩:=Ze (show 0<#E by rw[(jc u).2];decide)
   exact((ja (s ((jc u).1 k))).2
    (Zb ⟨X,j,(jc y).1 k⟩)).elim
  exact kd ⟨u,Zb ⟨X,j,y⟩⟩
 rw[e];exact_mod_cast (show(#(aI V∩aA P):Real)<=1 from l)
lemma TN(d:ev P)(i:U∈Ub b H P)(j:V∈Ut b H P∪aI univ)
 (ne:U≠V)(r:LA (aA (H∪P)∪aI U) V≠LA (aA (H∪P)) V): #(V∩U)<=3:=by
 obtain⟨X,x,m⟩:=Za i;obtain⟨q,h⟩:=jb (jb x).1;obtain⟨a,s⟩:=jb m;have e:#U=b:=(jc a).2;have y:aI X⊆aA (H∪P):=gQ aI (cF _ q);have l:#(V∩X)<=2:=by
  have o (k:#(aI V∩aA (H∪P))<=1):#(V∩X)<=2:=by
   by_contra! t;have g:=aC (eR (Subset.refl (aI V)) y);rw[Uv,aI,aP] at g;have p:=(cH 2 (show 3<=#(V∩X) from t)).trans (g.trans k);norm_num[cS] at p
  rcases je j with j|j
  ·rcases je j with j|j
   ·rcases je j with j|j
    ·exact o (by rw[Zk (jb j).2];simp)
    obtain⟨Y,n,t⟩:=Za j;obtain⟨p,c⟩:=jb (jb n).1;obtain⟨z,w⟩:=jb t;have b':#V=b:=(jc z).2;by_cases f:X=Y
    ·subst Y
     have g:X=V∩U:=aL (WH w s) (by
      have g: #(V∩U)<#V:=by
       by_contra! l;have a:=aL (show V∩U⊆U from cO) (by omega)
       have d:=aL (show V∩U⊆V from aN) l;exact ne (a.symm.trans d)
      omega)
     obtain⟨E,u,v,k⟩:=To r;exact(k (y (by rw[g,<-Uv];exact kd ⟨v,u⟩))).elim
    have z:=aC (show(V∩X)∪Y⊆V from mN aN w);rw[cQ ((d q p f).mono_left (show V∩X⊆X from cO))] at z;omega
   rcases je j with j|j
   ·exact o (TM j).2
   have v:V∈P:=(jb (jb j).1).1;obtain⟨E,_,i,t⟩:=To r;exact(t (Zb ⟨V,cF _ v,i⟩)).elim
  have:=aC (show V∩X⊆V from aN);have:=(jc j).2;omega
 have t:=aC (show(V∩U)∪X⊆U from mN cO s);have u:=cA (V∩U) X;have v:=aC (show(V∩U)∩X⊆V∩X from
  eR (show V∩U⊆V from aN) Subset.rfl)
 omega
structure TO(b:Nat)(x α β:Real)(W:aG n->Real):Prop where
 a:bs n b x
 u:x<=996/1000
 an:0<=α
 bn:0<=β
 bu:β<=1
 al:α*n<=16*b
 bl:β*nu n (b-1)<=4*n
 g:∀V,0<=W V
 y:∀V:aG n,#V=b->W V=1
 z:∀V:aG n,#V=b-1->W V=β
 j:∀V:aG n,#V=2->W V=α
lemma TP(o:TO b x α β W)(dj:ev P)
 (s:#U<=b)(e:T⊆Ut b H P∪aI univ):
 (∑V∈T,Ti W (aA (H∪P)) U V)<=Ln n b:=
 (ao e (λ V _ _=>(Tl (o.g V)).1)).trans
  (Tv o.a o.u dj o.g o.an o.bn o.al o.bl o.y o.z o.j s)
lemma TQ(o:TO b x α β W)(dj:ev P)(u:U∈Ub b H P):
 (∑V∈Ut b H P∪aI univ,Tx W (aA (H∪P)) U V)<=7*Ln n b:=by
 have s:#U<=b:=by
  obtain⟨_,_,m⟩:=Za u;exact(jc (jb m).1).2.le
 refine lt ?_ (bj (TP (H:=H) o dj s Subset.rfl) (by norm_num))
 rw[XV];refine aE λ V v=>?_;by_cases e:U=V
 ·rw[Tx,aZ e]
  exact ak (by norm_num) (Tl (o.g V)).1
 by_cases t:LA (aA (H∪P)∪aI U) V=LA (aA (H∪P)) V
 ·rw[TE t,Ti,aZ t,ei]
 have h:=TH (F:=aA (H∪P)) (o.g V) (TN dj u v e t);norm_num[cS] at h;exact h
def TR(n b:Nat)(β y:Real):=
 2*(((b:Real)+1)*bE n y+((b:Real)+1)*(b*(β*bE n (-997/1000))))
lemma TT(n b:Nat)(y:Real)(p:0<=β):0<=TR n b β y:=by unfold TR bE;positivity
lemma TU(n b:Nat):0<=Ln n b:=by unfold Ln bE;positivity
lemma TV{y:Real}(o:TO b x α β W)(s:#U<=b)
 (e:T⊆Uo b H P)
 (l:-997/1000<=y∨-199/100<=y∧∀V∈T,3<=#(V∩U))
 (h:∀V∈T,2<=#(V∩U)∧¬V⊆U):
 (∑V∈T,Tx W (aA (H∪P)) U V)<=TR n b β y:=by
 refine lt ?_ (Tw (F:=aA (H∪P)) o.a s (cJ b 1) (by omega)
  o.bn o.bl l (λ V v=>⟨(TM (e v)).1,(h V v).1,(h V v).2,(TM (e v)).2⟩))
 refine aE λ V v=>?_;rw[<-o.z V (TM (e v)).1];exact TF (o.g V)
lemma TW(o:TO b x α β W)(s:#U=b)(H P:Lf n):
 (∑V∈Uo b H P,Tx W (aA (H∪P)) U V)<=TR n b β (-997/1000)+b*β:=by
 let F:=aA (H∪P);let D:=λ V:aG n=>2<=#(V∩U)∧¬V⊆U;let T:=(Uo b H P).filter λ V=>¬D V;rw[<-gi _ D];refine aa (TV o s.le (aJ _ _) (Or.inl lf)
  (λ _ v=>(jb v).2)) ?_
 have e:(T.filter (·⊆U))⊆U.powersetCard (b-1):=λ V v=>kc
  ⟨(jb v).2,(TM (jb (jb v).1).1).1⟩
 have t:#(T.filter (·⊆U))<=b:=by
  refine(aC e).trans_eq ?_;have hb:=UO o.a;rw[aP,s,<-jV (cJ b 1),show b-(b-1)=1 by omega,jT]
 have m:(∑V∈T,if V⊆U then β else 0)<=b*β:=by
  rw[<-bv,qS,aD];exact aW (Zh t) o.bn
 refine lt (aE ?_) m;intro V v;obtain⟨r,j⟩:=jb v;by_cases h:V⊆U
 ·rw[aZ h,<-o.z V (TM r).1]
  exact(TF (o.g V)).trans (eT (o.g V) (TD ..))
 rw[bA h,TE (show LA (F∪aI U) V=LA F V from
  by by_contra i;exact j ⟨TG i,h⟩)]
lemma TX(o:TO b x α β W)(dj:ev P)(u:U∈O5 b (H∪P) univ):
 (∑V∈O5 b (H∪P) univ∪(Uo b H P∪aI univ),Tx W (aA (H∪P)) U V)<=
 Ln n b+(TR n b β (-997/1000)+b*β+Ln n b):=by
 let F:=aA (H∪P);have g V:0<=Tx W F U V:=Ty (o.g V);have s:=UH u;refine Tu g ?_ (Tu g (TW o s H P) ?_)
 ·refine lt ?_ (links o.a o.u s (show O5 b (H∪P) univ⊆gU n b from aJ _ _))
  refine aE λ V v=>?_;by_cases h:U=V
  ·rw[Tx,aZ h];exact rE ..
  by_cases m:LA (F∪aI U) V=LA F V
  ·rw[TE m];exact rE ..
  have e:nA U V:=⟨Ne.symm h,TG m⟩;refine(TF (o.g V)).trans_eq ?_;rw[nT,aZ e,o.y V (UH v),Wc,H0 (UG v) (UH v)]
 refine lt ?_ (TP (H:=H) o dj s.le (T:=aI univ) gP);exact aE λ V v=>TI (o.g V)
  ((aC aN).trans_eq (jc v).2)
lemma TY(o:TO b x α β W)(s:#U=b-1)(l:T⊆Uo b H P)
 (h:∀R:Lf n,R⊆T->(∀V∈R,#(V∩U)<=2)->(∑V∈R,Tx W (aA (H∪P)) U V)<=z):
 (∑V∈T,Tx W (aA (H∪P)) U V)<=TR n b β (-199/100)+z:=by
 let D:=λ V:aG n=>3<=#(V∩U);let A:=T.filter D;rw[<-gi T D];refine aa ?_ (h _ (aJ _ _) λ V v=>by
  have r:¬3<=#(V∩U):=(jb v).2;omega)
 have e:A.erase U⊆Uo b H P:=((fV _ _).trans (aJ _ _)).trans l;have i V (v:V∈A.erase U):3<=#(V∩U):=(jb (jg v).2).2;have m:=TV o (s.le.trans (cJ _ _)) e
  (Or.inr (And.intro (le_refl (-199/100:Real)) i)) (λ V v=>
   ⟨by have:=i V v;omega,λ t=>(jg v).1
    (aL t (by rw[s,(TM (e v)).1]))⟩)
 by_cases u:U∈A
 ·rw[<-Yn _ _ u,Tx,aZ rfl,ir]
  exact m
 rwa[erase_eq_of_notMem u] at m
lemma TZ(s:#U=c)(np:0<d n):
 (∑V∈gU n c,hit {U} V)=(n.choose c:Real)*(d c*(d c/d n)):=by
 have k:=oG {U} (univ:aG n) c (by rwa[bB])
 have e:aA {U}=aI U:=by simp[aA]
 have l:hit {U} (univ:aG n)=d c:=by
  rw[hit,e,ZN (show aI U⊆aI univ from pm (bT _)),
   aI,aP,s,d]
 rw[l,aP,bB] at k;exact k
lemma Sa(o:TO b x α β W)(s:#U=b-1)(np:0<d n)
 (l:T⊆O5 (b-1) G univ)(e:∀V∈T,#(V∩U)<=2):
 (∑V∈T,Tx W (aA G) U V)<=β*nu n (b-1)*(d (b-1)*(d (b-1)/d n)):=by
 let c:=b-1;let F:=aA G;let Y:=β*cx c;have r:0<=Y:=ak o.bn (cE c).le;have m:(∑V∈gU n c,Y*hit {U} V)=β*nu n c*(d c*(d c/d n)):=by
  rw[<-XV,TZ s np,show nu n c=(n.choose c:Real)*cx c from rfl];unfold Y;ring
 refine lt ?_ m.le;refine lt ?_ (ao (show T⊆gU n c from
  l.trans (aJ _ _)) λ V _ _=>ak r (oY ..))
 refine aE λ V v=>?_;by_cases h:LA (F∪aI U) V=LA F V
 ·rw[TE h];exact ak r (oY ..)
 obtain⟨E,i,j,_⟩:=To h;have t:1<=hit {U} V:=by
  unfold hit;exact_mod_cast (show 1<=#(aI V∩aA {U}) from Zf
   ⟨E,kd ⟨j,Zb ⟨U,jy _,i⟩⟩⟩)
 refine(TI (o.g V) (e V v)).trans ?_;rw[Ti,bA h,Tg,o.z V (UH (l v)),p,UG (l v),<-fS (UH (l v))];exact gy r t
lemma Sb(o:TO b x α β W)(s:#U=b-1)(dj:ev P)(H:Lf n):
 (∑V∈Uo b H P∪aI univ,Tx W (aA (H∪P)) U V)<=
 TR n b β (-199/100)+Ln n b+Ln n b:=by
 have k:=s.le.trans (cJ _ _);have m:Uo b H P⊆Ut b H P∪aI univ:=
  λ _ v=>dG _ (cF _ (dG _ v))
 refine Tu (λ V=>Ty (o.g V)) (TY o s Subset.rfl ?_) ?_
 ·intro T l e
  refine lt ?_ (TP o dj k (l.trans m));exact aE λ V v=>TI (o.g V) (e V v)
 refine lt ?_ (TP (H:=H) o dj k (T:=aI univ) gP);exact aE λ V v=>TI (o.g V)
  ((aC aN).trans_eq (jc v).2)
lemma Sc(l:T⊆O5 c G univ)(p:0<=w)(q:∀V:aG n,#V=c->W V=w):
 (∑V∈T,Tg W (aA G) V)<=w*nu n c:=by
 have s:T⊆gU n c:=l.trans (aJ _ _);have e:(∑V∈T,Tg W (aA G) V)=∑_∈T,w*cx c:=by
  refine aX rfl λ V v=>?_;rw[Tg,q V (UH (l v)),ThinCalc.p,UG (l v),<-fS (UH (l v))]
 rw[e,qS,aD,<-μeq];rw[dZ];exact bj (aW (Zh (aC s)) (cE c).le) p
def Sd(b:Nat)(H P:Lf n):=Uo b H P\O5 (b-1) (H∪P) univ
def Se(b:Nat)(H P:Lf n):=Uo b H P∩O5 (b-1) (H∪P) univ
def Sf(n:Nat):=8*(n:Real)*bE n (-99998/100000)
lemma Sg(o:TO b x α β W)(v:V∈Uo b H P):
 Tg W (aA (H∪P)) V<=β*cx (b-1)*2:=by
 have e:hit (H∪P) V<=1:=by unfold hit;exact_mod_cast (TM v).2
 have t: (2:Real)^hit (H∪P) V<=2:=(jv (by norm_num) e).trans_eq (Ws _)
 rw[Tg,o.z V (TM v).1,VK _ (TM v).1,<-aT];exact bj t (ak o.bn (cE _).le)
lemma Sh(o:TO b x α β W)(gd:Gd (H∪P) (1101*b)):
 (∑V∈Sd b H P,Tg W (aA (H∪P)) V)<=Sf n:=by
 let c:=b-1;have hb:=UO o.a;have s:Sd b H P⊆d8 (H∪P) univ c (cS 1 2+1):=by
  intro V v;obtain⟨k,h⟩:=ja v;have l:V∈gU n c:=kc ⟨bT _,(TM k).1⟩;obtain⟨E,i,j⟩:=ZA
   (show ¬Disjoint (aI V) (aA (H∪P)) from λ t=>h (kb ⟨l,t⟩))
  have y:(aI V∩aA (H∪P)).Nonempty:=⟨E,kd ⟨i,j⟩⟩;exact kb ⟨l,by simpa using Zf y⟩
 have m:=(Zh (aC s)).trans (VO o.a gd (cJ _ _) lf (by omega))
 rw[jO] at m;refine lt (aE (λ V v=>Sg o (ja v).1)) ?_;rw[qS,aD];have t:0<=bE n (-99998/100000):=by unfold bE;positivity
 have l:β*((n.choose c:Real)*cx c)<=4*n:=o.bl;unfold Sf;linarith only[aW m (show 0<=β*cx c*2 from ak (ak o.bn (cE c).le)
  (by norm_num)),aW l t]
lemma Si(o:TO b x α β W)(dj:ev P)(pc:#P<=n)(H:Lf n):
 (∑V∈Ub b H P,Tg W (aA (H∪P)) V)<=n*Ln n b:=by
 have hb:=UO o.a;have e:(∑V∈Ub b H P,Tg W (aA (H∪P)) V)=
  ∑_∈Ub b H P,1/Lw (b-1):=by
  refine aX rfl λ V v=>?_;obtain⟨T,t,h⟩:=Za v;have s:#V=b:=(jc (jb h).1).2;rw[Tg,o.y V s,Wc,(Uc (by omega) dj t h).2.2]
 have g:#(VZ b H P)<=n:=(aC (show VZ b H P⊆P from
  λ _ v=>(jb (jb v).1).1)).trans pc
 have u:#(Ub b H P)<=n*n:=(Ud (by omega) dj H).le.trans
  (ig g (cJ _ _))
 rw[e,qS,aD];refine(aW (aB (α:=Real) |>.mpr u) (by unfold Lw;positivity)).trans ?_
 rw[ku,aT];exact bj (Ue o.a o.u).2.1 (YN n)
def Sj(n b:Nat)(α β:Real):=
 let c:=b-1
 let Z:=β*nu n c
 Z*((TR n b β (-199/100)+Z*(d c*(d c/d n)))/2+d c*α/2)
lemma Sk(o:TO b x α β W)(np:0<d n)(H P:Lf n):
 LB (Th W (aA (H∪P))) (Se b H P∪aI univ)<=Sj n b α β:=by
 let F:=aA (H∪P);let C:=Se b H P;let c:=b-1;let Z:=β*nu n c;let z:=(TR n b β (-199/100)+Z*(d c*(d c/d n)))/2+d c*α/2;have l:C⊆O5 c (H∪P) univ:=cO;have s:C⊆Uo b H P:=aN;have y:0<=z:=by
  have t:=TT n b (-199/100) o.bn;have r:0<=d c:=YN _;have m:=o.an;have v:=o.bn;unfold z Z nu;positivity
 have t:=Sc l o.bn o.z;suffices LB (Th W F) (C∪aI univ)<=Z*z+LB (Th W F) (aI univ) by
  rwa[TK,hO] at this
 refine TB o.g rfl ?_ y t;intro U u;have e:#U=c:=UH (l u);have i:=TL o.g o.j o.an e F;have k:(∑V∈C,Tx W F U V)<=TR n b β (-199/100)+Z*(d c*(d c/d n)):=
  TY o e s (λ _ r h=>Sa o e np (r.trans l) h)
 have a:=Tu (λ V=>Ty (o.g V)) k i;unfold z;linarith only[a,i]
def Sl(n b:Nat)(α β:Real):=
 let ρ:=Ln n b
 n*ρ*(7*ρ)+(nu n b*(ρ+(TR n b β (-997/1000)+b*β+ρ))+
 (Sf n*(TR n b β (-199/100)+ρ+ρ)+Sj n b α β))
set_option maxHeartbeats 2800000 in
lemma Sm(o:TO b x α β W)(dj:ev P)(pc:#P<=n)
 (gd:Gd (H∪P) (1101*b))(np:0<d n):
 LB (Th W (aA (H∪P))) (Ut b H P∪aI univ)<=Sl n b α β:=by
 let F:=aA (H∪P);let D:=O5 b (H∪P) univ;let Y:=Ub b H P;let C:=Uo b H P;let G:=VZ b H P;let E:=aI (univ:aG n);let S:=Ut b H P∪E;let f:=Th W F;have r:=TU n b;have v:=o.bn;have t:=TT n b (-199/100) v;have u:=TT n b (-997/1000) v;have l:C∪E=Sd b H P∪(Se b H P∪E):=by
  ext V;simp only[C,Sd,Se,bF,ag,aR];tauto
 have k:=TC o.g l (λ U i=>Sb o (TM (ja i).1).1 dj H)
  (by positivity) (Sh o gd)
 have m: (∑U∈D,Tg W F U)<=nu n b:=by
  simpa using Sc (T:=D) (G:=H∪P) Subset.rfl zo o.y
 have j:=TC o.g (show D∪(C∪E)=D∪(C∪E) from rfl) (λ U i=>TX o dj i)
  (by positivity) m
 have s:S=Y∪(G∪(D∪(C∪E))):=by unfold S Ut Uf Uq G D Y C;ac_rfl
 have a:=TC o.g s (λ U i=>TQ o dj i) (by positivity) (Si o dj pc H)
 have h:LB f (G∪(D∪(C∪E)))<=LB f (D∪(C∪E)):=by
  suffices LB f (G∪(D∪(C∪E)))<=(∑U∈G,Tg W F U)*0+LB f (D∪(C∪E)) by
   simpa using this
  refine TC o.g rfl ?_ lf lf;intro U i;have q:U∈P:=(jb (jb i).1).1;have p:aI U⊆F:=gQ aI (cF _ q);exact(gF λ V _=>TE (by rw[ZP p])).le
 exact a.trans (aa lf (h.trans (j.trans (aa lf (k.trans
  (aa lf (Sk o np H P)))))))
def Sn(n b:Nat)(_α β:Real):=
 nu n b+n*Ln n b+(β*(8*n)+β*n)+(16*(b:Real))^2
set_option maxHeartbeats 1800000 in
lemma So(o:TO b x α β W)(dj:ev P)(pc:#P<=n)(H:Lf n):
 let F:=aA (H∪P)
 (∑U∈Ut b H P∪aI univ,Tg W F U*W U)<=Sn n b α β:=by
 intro F;let D:=O5 b (H∪P) univ;let Y:=Ub b H P;let C:=Uo b H P;let G:=VZ b H P;let E:=aI (univ:aG n);let f:=λ U=>Tg W F U*W U;let c:=b-1;have r U:0<=f U:=ak (TA F (o.g U)) (o.g U);have a:(∑U∈D,f U)<=nu n b:=by
  have h:(∑U∈D,Tg W F U)<=nu n b:=by
   simpa using Sc (T:=D) (G:=H∪P) Subset.rfl zo o.y
  exact lt (aE λ U u=>by unfold f;rw[o.y U (UH u),XQ]) h
 have l:(∑U∈Y,f U)<=n*Ln n b:=by
  refine lt ?_ (Si o dj pc H);refine aE λ U u=>?_;obtain⟨_,_,i⟩:=Za u;unfold f;rw[o.y U (jc (jb i).1).2,XQ]
 have v:=o.bn;have k:(∑U∈C,f U)<=β*(8*n):=by
  have s:C⊆gU n c:=λ _ i=>kc ⟨bT _,(TM i).1⟩;have m:(∑U∈C,Tg W F U)<=8*n:=by
   refine lt (aE (λ U i=>Sg o i)) ?_;rw[qS,aD];have h:β*(#(gU n c)*cx c)<=4*n:=by rw[μeq];exact o.bl
   linarith only[h,aW (aB (α:=Real) |>.mpr (aC s))
    (ak v (cE c).le)]
  refine lt ?_ (bj m v);rw[XV];exact aE λ U i=>by unfold f;rw[o.z U (TM i).1,cY]
 have g:(∑U∈G,f U)<=β*n:=by
  have h:#G<=n:=(aC (show G⊆P from
   λ _ i=>(jb (jb i).1).1)).trans pc
  refine lt (b:=∑_∈G,β) (aE λ U i=>?_) ?_
  ·unfold f Tg
   rw[o.z U (jb (jb i).1).2];exact dQ v ((eT v (TD ..)).trans o.bu)
  rw[qS,aD,cY];exact bj (Zh h) v
 have j:(∑U∈E,f U)<=(16*(b:Real))^2:=by
  have h:(#E:Real)<=(n:Real)^2:=by
   unfold E aI;rw[aP,bB];exact d6 lf
  refine lt (b:=∑_∈E,α*α) (aE λ U i=>?_) ?_
  ·unfold f Tg
   rw[o.j U (jc i).2];exact aW (eT o.an (TD ..)) o.an
  rw[qS,aD,<-sq];refine(aW h (bH α)).trans ?_;rw[<-mX,cY];exact kI (ak o.an (YN n)) o.al 2
 exact Tu r (Tu r (Tu r a l) (Tu r k g)) j
lemma Sp(a:bs n b x)(u:x<=996/1000):
 let μ:=nu n b;let ρ:=Ln n b
 1<=μ∧(n:Real)<=μ^2∧Sf n<=μ∧
 (n:Real)*bE n (-199/100)<=ρ*μ∧ρ*μ*b^4<=1/10^8:=by
 intro μ ρ;have np:=g5 a;have bp:(1:Real)<=b:=by exact_mod_cast (show 1<=b by have:=UO a;omega)
 have b0:0<(b:Real):=by linarith
 have l:0<=log n:=by linarith[a.big]
 have t:=aW a.lo l;have y:=aW u l;unfold μ ρ Sf Ln;rw[a.mean];unfold bE;refine⟨He5 (by linarith[(bw a).1]) (by linarith[a.lo]),?_,?_,?_,?_⟩<;>
  apply(fD (by positivity) (by positivity)).mp
 ·rw[hL,eX np]
  push_cast;linarith only[t,l]
 ·rw[fj (by positivity) (by positivity),fj (by norm_num) np.ne',eX np,eX np]
  linarith only[t,a.big,Xv Hd7]
 ·rw[fj np.ne' (by positivity),fj (by positivity) (by positivity),
   fj b0.ne' (by positivity),eX np,eX np,eX np]
  linarith only[t,l,lA bp]
 rw[fj (by positivity) (by positivity),fj (by positivity) (by positivity),
  fj b0.ne' (by positivity),eX np,eX np,hL,eZ,lF,hL]
 push_cast;linarith only[y,a.big,(VN a).1,Xv Hd3]
lemma Sq(n:Nat)(bp:(1:Real)<=b)(p:0<=β)(y:Real):
 TR n b β y<=4*(b:Real)*bE n y+4*b*β*Ln n b:=by
 have t:0<=bE n y:=by unfold bE;positivity
 have q:=TU n b;unfold TR;unfold Ln at q ⊢;linarith only[aW bp t,aW bp (ak p q)]
set_option maxHeartbeats 1600000 in
lemma Sr(o:TO b x α β W)(bm:β*nu n b<=8*b^2):
 let μ:=nu n b;let ρ:=Ln n b;let c:=b-1;let Z:=β*nu n c
 ρ*b^4<=1/10^8∧ρ*Sn n b α β<=1/10^5∧
 Sl n b α β<=μ*b*β+Z*d c*α/2+(Z*d c)^2/(2*d n)+1/10^5:=by
 intro μ ρ c Z;have bp:(1:Real)<=b:=by exact_mod_cast (show 1<=b by have:=UO o.a;omega)
 have p:=o.bn;have r:0<=ρ:=TU n b;obtain⟨a,t,l,g,e⟩:=Sp o.a o.u;change 1<=μ at a;change (n:Real)<=μ^2 at t;change Sf n<=μ at l;change (n:Real)*bE n (-199/100)<=ρ*μ at g;change ρ*μ*b^4<=1/10^8 at e;have m:0<=μ:=zo.trans a;have h:ρ*b^4<=1/10^8:=by linarith only[e,aW a (show 0<=ρ*(b:Real)^4 by positivity)]
 have j:ρ*b^2<=1/10^8:=(bj (fT bp (show 2<=4 by decide)) r).trans h
 have i:ρ*μ*b<=1/10^8:=by linarith only[e,bj (fT bp (show 1<=4 by decide)) (ak r m)]
 have y:ρ*μ<=1/10^8:=(gy (ak r m) bp).trans i;have k:ρ*β*n*b<=8/10^8:=by
  have s:=aW (bj t p) (show 0<=ρ*(b:Real) by positivity)
  linarith only[s,aW bm (show 0<=ρ*μ*b by positivity),
   bj (fT bp (show 3<=4 by decide)) (ak r m),e]
 have v:ρ*β*n<=8/10^8:=(gy (by positivity) bp).trans k
 have r2:(n:Real)*ρ^2<=1/100000000:=(Ue o.a o.u).2.2;refine⟨h,?_,?_⟩
 ·unfold Sn
  change ρ*(μ+n*ρ+(β*(8*n)+β*n)+(16*(b:Real))^2)<=_;linarith only[v,j,y,r2]
 have w:μ*TR n b β (-997/1000)<=8/10^8:=by
  have u:=aW o.bu (show 0<=ρ*μ*b by positivity)
  have f:=bj (Sq n bp p (-997/1000)) m;unfold ρ Ln at u f i y;linarith only[u,f,i,y]
 have q:(n:Real)*TR n b β (-199/100)<=36/10^8:=by
  have f:=bj (Sq n bp p (-199/100)) (YN n);change _<=(n:Real)*(4*b*bE n (-199/100)+4*b*β*ρ) at f;linarith only[f,aW g (YN b),k,i]
 have f:μ<=n:=by
  rw[show μ=bE n x from o.a.mean,bE];simpa using jv (show(1:Real)<=n by linarith[(bw o.a).1]) (show x<=1 by linarith[o.u])
 have q1:=aW (l.trans f) (TT n b (-199/100) p);have q2:=aW o.bl (TT n b (-199/100) p);change Z*TR n b β (-199/100)<=_ at q2;have d1:(Z*d c)^2/(2*d n)=Z*(Z*(d c*(d c/d n)))/2:=by ring
 rw[d1];change (n:Real)*ρ*(7*ρ)+(μ*(ρ+(TR n b β (-997/1000)+b*β+ρ))+
  (Sf n*(TR n b β (-199/100)+ρ+ρ)+
   Z*((TR n b β (-199/100)+Z*(d c*(d c/d n)))/2+d c*α/2)))<=_
 linarith only[r2,y,w,q,q1,q2,aW l r]
variable {h q t m:Real}
set_option maxHeartbeats 1600000 in
lemma Ss(o:TO b x α β W)(np:0<d n)
 (hp:-h*n<=8*b)(qm:q*nu n b<=4*b^2)(tp:0<=t)(tu:t<=2)
 (mp:0<=m)(mn:m<=n)(al:α<=t*(-h))(bl:β<=t*q)
 (v:(1-UK n b)*(β*nu n (b-1))<=t*m):
 let μ:=nu n b;let c:=b-1;let Z:=β*nu n c;let K:=Vv (d n) m (d c) (b*μ) h q t
 K<=32*(b:Real)^4∧μ*b*β+Z*d c*α/2+(Z*d c)^2/(2*d n)<=K+1/10^5:=by
 intro μ c Z K;let D:=d c;let L:=t*(-h);let T:=t*m;let e:=UK n b;have eb:e*(b:Real)^4<=1/10^8:=(Tb o.a).2.1;have en:0<=e:=by unfold e UK zZ bE;positivity
 have bp:(1:Real)<=b:=by exact_mod_cast (show 1<=b by have:=UO o.a;omega)
 have nn:(n:Real)^2<=4*d n:=by rw[d,cG];nlinarith[(bw o.a).1]
 have dn:0<=D:=YN _;have ds:D<=(b:Real)^2:=d6 (Zh (cJ _ _));have ms:0<=μ:=by unfold μ nu;positivity
 have ln:0<=L:=o.an.trans al;have ls:L*n<=16*b:=by
  unfold L;linarith only[bj hp tp,aW tu (YN b)]
 have tn:0<=T:=ak tp mp;have ts:T<=2*n:=bk tu mn mp (by norm_num)
 have zn:0<=Z:=ak o.bn (by unfold nu;positivity)
 have zs:Z<=4*n:=o.bl;have y:Z-T<=e*(4*n):=by
  change (1-e)*Z<=T at v;linarith only[v,bj zs en]
 have k:K=t*q*(b*μ)+T*D*L/2+(T*D)^2/(2*d n):=by
  unfold K Vv T L D;ring
 rw[k];change _∧μ*b*β+Z*D*α/2+(Z*D)^2/(2*d n)<=_;have b3: (b:Real)^3<=(b:Real)^4:=fT bp (by decide)
 constructor
 ·have a1:t*q*(b*μ)<=8*(b:Real)^4:=by
   linarith only[aW qm (show 0<=t*b by positivity),aW tu (show 0<=(b:Real)^3 by positivity),b3]
  have a2:T*D*L/2<=16*(b:Real)^4:=by
   have i:=aW ts (ak dn ln);linarith only[i,bk ls ds dn (by positivity),b3]
  have a3:(T*D)^2/(2*d n)<=8*(b:Real)^4:=by
   rw[bW (by positivity)]
   linarith only[kI (ak tn dn) (bk ts ds dn (by positivity)) 2,
    aW nn (show 0<=(b:Real)^4 by positivity)]
  linarith only[a1,a2,a3]
 have j1:μ*b*β<=t*q*(b*μ):=by linarith only[aW bl (show 0<=μ*b by positivity)]
 have j2:Z*D*α/2<=T*D*L/2+32/10^8:=by
  have s:=aW y (ak dn ln);have f:=bj (bk ls ds dn (by positivity)) en
  linarith only[s,f,eb,bj b3 en,bj al (ak zn dn)]
 have j3:(Z*D)^2/(2*d n)<=(T*D)^2/(2*d n)+48/10^8:=by
  have o:Z^2-T^2<=24*e*(n:Real)^2:=by
   have l:Z+T<=6*n:=by linarith only[zs,ts]
   linarith only[aW y (dX zn tn),bj l (show 0<=e*(4*n) by positivity)]
  have r:=aW o (bH D);have s:=bj (kI dn ds 2) (show 0<=e*(n:Real)^2 by positivity)
  rw[kV,<-WA,<-sub_div,bW (by positivity)]
  linarith only[r,s,aW eb (bH (n:Real)),nn]
 linarith only[j1,j2,j3]
lemma St(o:TO b x α β W)(np:0<d n)
 (hp:-h*n<=8*b)(qm:q*nu n b<=4*b^2)(qp:0<=q)(tp:0<=t)(tu:t<=2)
 (mp:0<=m)(mn:m<=n)(al:α<=t*(-h))(bl:β<=t*q)
 (v:(1-UK n b)*(β*nu n (b-1))<=t*m):
 let ρ:=Ln n b
 (1+4*ρ)*Sl n b α β+ρ*Sn n b α β<=
 (1-ρ)*(Vv (d n) m (d (b-1)) (b*nu n b) h q t+1/1000):=by
 intro ρ;let K:=Vv (d n) m (d (b-1)) (b*nu n b) h q t;have bm:β*nu n b<=8*b^2:=by
  linarith only[aW (bl.trans (aW tu qp)) (show 0<=nu n b by unfold nu;positivity),qm]
 obtain⟨r,a,j⟩:=Sr o bm;obtain⟨k,l⟩:=Ss o np hp qm tp tu mp mn al bl v;have rk:0<=ρ:=TU n b;have ru:ρ<=1/2:=(p7 o.a o.u).2;have y:Sl n b α β<=K+2/10^5:=by linarith only[j,l]
 have z:ρ*K<=32/10^8:=by linarith only[bj k rk,r]
 change _<=(1-ρ)*(K+1/1000);linarith only[bj y (show 0<=1+4*ρ by positivity),ru,z,a]
set_option maxHeartbeats 2200000 in
lemma leftZ_holds: JD:=by
 apply Eventually.of_forall;intro n b x a k H _ _ u j r l i m0 _ c m V q h t W F S ρ;have hb:=UO a;have cc:1<=c:=by unfold c;omega
 have cb:c<=b:=cJ _ _;change i∈lZ (Lr H j) (k-j) c r (gR H) at m0;obtain⟨ma,sh,_⟩:=(jb m0).2;simp only[dF,kJ,ac] at sh;obtain⟨⟨_,dj,_,_,sz⟩,_⟩:=sh;have reg:=l.2.2.1.1;have gd:=VG reg dj (λ U v=>((sz U v).2).trans cb);have pc:#i.2<=n:=by
  have y:=VY dj (bT _) ∅;have z:i.2.filter (λ U=>¬U⊆∅)=i.2:=filter_true_of_mem λ U v d=>by
   have:=aC d;rw[dY] at this;have:=(sz U v).1;omega
  rw[z] at y;simpa using y
 obtain⟨e,hp,_,_⟩:=zX a u l m0;obtain⟨np,eq,_,_,r1,r2,_⟩:=Vm a u l ma;obtain⟨tp,tu,_⟩:=Vx r1 r2;change 0<=t at tp;change t<=2 at tu;change q*V=m at eq;have qp:0<=q:=e.q0;have hh:h<=0:=e.h0;have mp:0<=m:=YN _;have mn:m<=n:=(fR l.2.2.2.2.2.2.1 cc).1.trans (Zh (cJ _ _));have qm:q*nu n b<=4*b^2:=by
  have nz:=g5 a;apply gs _ nz;linarith only[bj (Vj a u).2.2.2.2 qp,bj e.q2 (bH (b:Real))]
 let α:=1-exp (t*h);let β:=1-exp (-(t*q));have an:0<=α:=ZH (ZL (XP tp hh));have bn:0<=β:=ZH (ZL (ZF (ak tp qp)));have al:α<=t*(-h):=by unfold α;linarith only[fg (t*h)]
 have bl:β<=t*q:=by unfold β;linarith only[fg (-(t*q))]
 have o:TO b x α β W:=by
  refine⟨a,u,an,bn,eD _ (iB _).le,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[aW (al.trans (aW tu (ZD hh))) (YN n),hp]
  ·linarith only[aW (bl.trans (aW tu qp)) (show 0<=nu n (b-1) by unfold nu;positivity),e.q2]
  ·intro U
   unfold W LF;split_ifs
   ·exact zo
   ·exact an
   exact bn
  ·intro U v;simp[W,LF,v]
  ·intro U v;simp[W,LF,v,show b-1≠b by omega,show b-1≠2 by omega,β]
  intro U v;simp[W,LF,v,show 2≠b by omega,α]
 have v:(1-UK n b)*(β*nu n c)<=t*m:=by
  have y: (1-UK n b)*nu n c<=V:=by
   refine(Tc a u reg gd cc cb).trans ?_;have f:O5 c (H∪i.2) (cC H)⊆(cC H).powersetCard c:=aJ _ _;have w:=aW (aB (α:=Real) |>.mpr (aC f)) (cE c).le;rw[aP] at w;exact w
  have p:0<=V:=by unfold V nu;positivity
  linarith only[bj y bn,aW bl p,bZ (t*·) eq]
 have p:0<=ρ:=TU n b;exact(aa (bj (Sm o dj pc gd np) (show 0<=1+4*ρ by positivity))
  (bj (So o dj pc H) p)).trans (St o np hp qm qp tp tu mp mn al bl v)
lemma sumsSingleRows_holds: ox:=H1 leftZ_holds
end
section
variable {n b k l j:Nat}{H A:Lf n}{U W:aG n}{x:Real}
def tM(b k:Nat)(H:Lf n)(j:Nat)(r:fB):=
 let c:=b-1
 let m:=(r c:Real)
 let V:=nu #(cC H) c
 let W:=nu (n-b*j) c
 let N:=d n
 let f:=dD c r
 let q:=m/V
 let h:=2*(q*V*d c-f)/N
 let l:=-q*(b*nu n b-V)-h*(N/2)
 let T:=Lu b k H j r
 ∀i∈T.C,∀j∈T.C,¬T.near i j->d5 b H (i.2∪j.2)->
  let I:=dS i.2 j.2
  let J:=bigJ c i.2 j.2
  oZ b H (i.2∪j.2) h q l 2 λ y=>
   y<=(-(2*f-I))*log 2-(2*m-2*J)*n/Lw c-2*f/N*(2*f-I)+2*f^2/N-2*m^2/W+2*q*J+log (1+ε)
def zY:=Reg λ n b x=>∀k (H:Lf n),kU n k->(dE b H).Nonempty ->
 (x<=996/1000->∀j r,mI b k H j r->tM b k H j r)
def Su(H:Lf n)(W:aG n):=(2:Real)^hit H W
lemma Sv(H:Lf n)(a:#W=b):p (aA H) W=cx b*Su H W:=VK H a
lemma Sw(H:Lf n)(W:aG n):hit H W<=d #W:=by
 simpa[aI,d,hit] using (aB (α:=Real)).mpr (aC
  (show aI W∩aA H⊆aI W from aN))
lemma yG(h:bs n b x)(u:x<=996/1000)(a:Ll n b H)
 (hf:(dE b H).Nonempty)(l q:Real):
 -nu n b-26/10000<=low (LF b l q 0) (aA H) (all b H) ∅:=by
 exact lt (by linarith only[tL h u a]) (tK h u hf l q)
variable {r:fB}{i j':gS n}
lemma Sx(a:Ll n b H)(i0:i∈(Lu b k H j r).C):
 (#(aA i.2):Real)=dD (b-1) r∧Disjoint (aA H) (aA i.2)∧ #(cC H)<=n-b*j:=by
 change i∈lZ (Lr H j) (k-j) (b-1) r (gR H) at i0;obtain⟨_,m,p,o⟩:=jb i0;obtain⟨s,e,g⟩:=jb m;have l:=Zm s;obtain⟨t,d⟩:=Vn p o;refine⟨t,d,?_⟩;have v:#(fz i.1)=b*j:=by
  rw[fz,iC (show(i.1:Set (aG n)).PairwiseDisjoint id from g)];rw[aX (f:=λ U:aG n=>#(id U)) (g:=λ _=>b) rfl (λ U u=>(a.2.1 U (l u)).1)];simp[e,cY]
 rw[cC,dV (bT _),bB,<-v];apply Nat.sub_le_sub_left;apply aC;intro v w;obtain⟨U,h,y⟩:=Za w;exact Zb ⟨U,l h,y⟩
lemma Sy(A:Lf n)(y:4<=b){h:Real}(q:Real):
 (∑i∈aI univ,cost (LF b h q 2) (aA A) i)<=
 d n*(h+h^2/2)+h*#(aA A):=by
 have c:(#(aA A):Real)<=d n:=by simpa[aI,d] using (aB (α:=Real)).mpr (aC (cR A))
 have e:(1+exp (2*h))/2=exp h*cosh h:=by
  rw[cosh_eq,<-hJ (exp h),eV,<-lB,<-lB,Yk,nL,lE];ring
 have r:=gL (lQ (iB _) (cosh_pos h)) (bj (cosh_le_exp_half_sq h) (iB h).le);rw[<-lB,nj] at r;change Vs (LF b h q 2) (aA A) (aI univ)<=_;rw[ed (b:=b) _ (cR A) (by omega),e]
 linarith only[bj r (ZH c),ak (YN #(aA A)) (bH h)]
lemma Sz(A:Lf n)(R:aG n)(k l:Nat)(u:l<=1)(h:0<d #R):
 nu #R k*(1+l*(d k*(hit A R/d #R)))<=
 (∑W∈R.powersetCard k with #(aI W∩aA A)<=l,p (aA A) W)+ #(d8 A R k (l+1))*(cx k*(1+l*d k)):=by
 have e:=oG A R k h
 conv_rhs=>rhs;rw[d8,<-aD,<-qS]
 rw[bv,bv,<-aH];refine lt (b:=∑W∈R.powersetCard k,cx k*(1+l*hit A W)) ?_ (aE ?_)
 ·rw[<-XV,aH,<-XV,e,qS,aD,aP,nu]
  unfold cx;exact gN (by ring)
 intro W w;have t:=(jc w).2;have r:=Sw A W;rw[t] at r;rw[Sv A t];unfold Su hit;unfold hit at r
 generalize #(aI W∩aA A)=j at *
 by_cases y:j<=l
 ·have f:j<=1:=by omega
  interval_cases l<;>interval_cases j<;>norm_num at *
 rw[aZ (show l+1<=j by omega),bA y,ir]
 exact bj (aa lf (bj r (YN _))) (cE _).le
def yH(b:Nat)(H P:Lf n)(m f q h I J:Real):=
 let F:=aA (H∪P)
 let c:=b-1
 let w:=LF (n:=n) b h q 2
 ∃X⊆gY b H,∃Y⊆B b H,
 let S:=X∪Y∪aI univ
 nu n b+(2*m-2*J)*n/Lw c<=(∑i∈X,p F i)+2/1000∧
 2*m-2*q*m+2*m*d c*(2*f-I)/d n+2*q*(2*m-J)<=
 (1-exp (-(2*q)))*(∑i∈Y,p F i)+2/1000∧
 LB (up w F S) S<=2*q*b*nu n b-2*h*m*d c+2*m^2*d c^2/d n+3/1000
def sO:=Reg λ n b x=>∀k (H:Lf n),kU n k->(dE b H).Nonempty ->
 (x<=996/1000->∀j r,mI b k H j r->
 let c:=b-1
 let m:=(r c:Real)
 let V:=nu #(cC H) c
 let f:=dD c r
 let q:=m/V
 let h:=2*(q*V*d c-f)/d n
 let T:=Lu b k H j r
 ∀i∈T.C,∀j∈T.C,¬T.near i j->d5 b H (i.2∪j.2)->
 yH b H (i.2∪j.2) m f q h (dS i.2 j.2) (bigJ c i.2 j.2))
lemma SA{m f q N V W D I h:Real}(p:0<N)(v:0<V)(w:V<=W)
 (e:q=m/V)(a:h=2*(q*V*D-f)/N):
 2*q*V-2*m+2*q*m-2*m*D*(2*f-I)/N-4*q*m+N*(h^2/2)+h*(2*f-I)
 -2*h*m*D+2*m^2*D^2/N<=-2*f/N*(2*f-I)+2*f^2/N-2*m^2/W:=by
 have r:=YQ (show 0<=2*m^2 by positivity) v w
 have k:q*V=m:=by rw[e,bI _ v.ne']
 rw[k] at a;rw[a,e];apply lt (b:=-2*f/N*(2*f-I)+2*f^2/N-2*m^2/V)
 ·apply gN
  field_simp;ring
 linarith only[r]
set_option maxHeartbeats 1800000 in
lemma H2(s:sO):zY:=by
 filter_upwards[s] with n t;intro b x z k H hk hf u j r th;have a:=th.2.2.1.1;have hb:=g4 z;have nn:=(bw z).1;have np:0<d n:=by rw[d,cG];nlinarith
 have m0:(n:Real)-#(cC H)<=2*aV n*nu n b:=by
  have w:=ZS a (Subset.refl H);have e:#(cC H)+#(fz H)=n:=by
   simpa[cC] using (bO (univ:aG n) (fz H))
  have g:(#(cC H):Real)+#(fz H)=n:=by exact_mod_cast e
  linarith only[g,w,bk a.1 z.small.2.1 (YN _) (by unfold nu;positivity)]
 have vp:=(Wx z u m0).2.1;unfold tM;intro c m V W N f q h l T i i0 j' j0 far v I J;let P:=i.2∪j'.2;let F:=aA (H∪P);let w:=LF (n:=n) b h q 2;obtain⟨i1,i2,i3⟩:=Sx a i0;obtain⟨j1,j2,_⟩:=Sx a j0;have ef:(#F:Real)=#(aA H)+(2*f-I):=by
  have e:F=aA H∪(aA i.2∪aA j'.2):=by simp[F,P,aA,bX]
  rw[e,cQ (eQ.mpr ⟨i2,j2⟩),dI];have r:=bZ (Nat.cast:Nat->Real) (cA (aA i.2) (aA j'.2));rw[dI,dI,i1,j1] at r;unfold f c I dS;linarith only[r]
 obtain⟨p1,p2⟩:=oF (c:=c) (by unfold c;omega) r vp.le (Or.inl rfl) n
 change h<=0 at p1;have g:w9 w F (all b H):=wh p1 p2 (by norm_num) v hb
 obtain⟨X,x0,Y,y0,r1,r2,r3⟩:=t b x z k H hk hf u j r th i i0 j' j0 far v;let S:=X∪Y∪aI (univ:aG n);have r0:S⊆all b H:=mN (mN (x0.trans (fK.trans
  fK)) (y0.trans gP)) (gP.trans fK)
 have d1 i (e:i∈X):#i=b:=(jc (ja (x0 e)).1).2;have d2 i (e:i∈Y):#i=b-1:=(jc (y0 e)).2;have a1:Disjoint X Y:=Zd λ i e r=>by have:=d1 i e;have:=d2 i r;omega
 have a2:Disjoint (X∪Y) (aI univ):=by
  apply Zd;intro i e m;have:=(jc m).2;rcases je e with e|e
  ·have:=d1 i e;omega
  have:=d2 i e;omega
 have c0 (A:Lf n) (r:A⊆all b H) (t:Real) (e:∀i∈A,w i=t):
  (∑i∈A,cost w F i)<=-(t*∑i∈A,p F i):=by
  rw[XV,<-jn];refine aE λ i m=>?_;rw[cost,<-e i m];linarith only[cX (ZJ (g.2 i (r m)))]
 have k1:=c0 X (fK.trans (fK.trans r0)) 1 λ i m=>by
  simp[w,LF,d1 i m]
 have k2:=c0 Y (y0.trans gP) (1-exp (-(2*q))) λ i m=>by
  simp[w,LF,d2 i m,show b-1≠b by omega,show b-1≠2 by omega]
 have e:=Sy (H∪P) hb (h:=h) q;change (∑i∈aI univ,cost w F i)<=N*(h+h^2/2)+h*#F at e;rw[ef] at e;have vw:V<=W:=aW (Zh (cH c i3)) (cE c).le;have y:=SA (m:=m) (q:=q) (D:=d c) (f:=f) (I:=I) (h:=h) np vp vw rfl rfl;have b0:=yG z u a hf h q;have slack:96/10000<=log (1+ε):=by
  have z:=pO (show 0<1+ε by unfold ε;norm_num) Vh
  rw[mY] at z;unfold ε at *;linarith
 refine⟨S,r0,∅,kq _,?_⟩;intro y' z' _ up' low' _;change y'<=high w F S at up';unfold high S at up';rw[kX a2,kX a1] at up';change 2*l-(#F:Real)*log 2+(#(aA H):Real)*log 2+y'-z'<=_;rw[ef];have o:=fU p1 (YN (α:=Real) #(aA H));simp only[l,w,F,P,h,q,N,V,W,m,f,I,J,c] at low' up' k1 k2 e o r1 r2 r3 y b0 ⊢
 linear_combination slack+low'+up'+k1+k2+e+o+r1+r2+r3+y+b0
end
section
lemma nz(n:Nat):0<=(n:Real):=YN _
lemma kk{n m:Nat}(h:n<=m):(n:Real)<=m:=Zh h
alias⟨_,kn⟩:=nonempty_iff_ne_empty
abbrev Rg:=bs
abbrev K:=aG
variable {n b c k j:Nat}{H P Q A S:Lf n}{R U W:K n}{i i':gS n}
 {x D m f q J I:Real}{r:fB}
structure Aa(P:Lf n)(R:K n)(c:Nat)(D m f:Real):Prop where
 dj:ev P
 size:∀U∈P,#U<=c
 tot:(#(aA P):Real)=f
 count:(#(P.filter (λ U=>#U=c)):Real)=m
 lost:(#(P.filter (λ U=>¬U⊆R)):Real)<=D
 num:#P<=n
lemma By(hn:0<n)(hb:2<=b)(a:Ll n b H)(h:i∈(Lu b k H j r).C):
 Aa i.2 (cC H) (b-1) (↑(#H-j:Nat)*(b:Real)) (r (b-1)) (dD (b-1) r):=by
 have z:=(Sx a h).1;change i∈lZ (Lr H j) (k-j) (b-1) r (gR H) at h;obtain⟨_,l,y,_⟩:=jb h;obtain⟨s,e,_⟩:=jb l;simp only[dF,kJ,ac] at y;obtain⟨⟨_,dj,w,_,g⟩,t⟩:=y;have N (L:Lf n)(M:K n)(sub:L⊆i.2)(p:∀U∈L,∃v∈M,v∈U):#L<=#M:=by
  let _:Nonempty (Fin n):=⟨⟨0,hn⟩⟩
  choose! v u o using p
  refine lI v (λ _ h=>u _ h) λ U a V b h=>?_;by_contra ne;exact Zc (dj (sub a) (sub b) ne) (o U a) (by rw[h];exact o V b)
 refine⟨dj,λ U u=>(g U u).2,z,bZ _ (t _ (fo.mpr
  ⟨by omega,lf⟩)),?_,?_⟩
 ·have h:=ZS a (show H\i.1⊆H from ss)
  rw[dV (Zm s),e] at h;refine lt (kk (N _ _ (aJ _ _) ?_)) h;intro U l;obtain⟨u,d⟩:=jb l;obtain⟨v,m,r⟩:=Finset.not_subset.mp d;have l:v∈cC i.1:=by rw[<-w];exact Zb ⟨U,u,m⟩
  have p:v∈fz H:=by_contra λ k=>r (ka ⟨hR _,k⟩);obtain⟨V,y,z⟩:=Za p;exact⟨v,Zb ⟨V,ka ⟨y,λ q=>
   (ja l).2 (Zb ⟨V,q,z⟩)⟩,z⟩,m⟩
 conv_rhs=>rw[<-bB n]
 refine N _ _ (Subset.refl _) λ U u=>?_;obtain⟨v,hv⟩:=Ze (g U u).1;exact⟨v,hR _,hv⟩
lemma Aa.mass(a:Aa P R c D m f):m<=n∧f<=(n:Real)*d c:=by
 constructor
 ·rw[<-a.count]
  exact kk ((aC (aJ _ _)).trans a.num)
 rw[<-a.tot];refine lt (kk ek) ?_;rw[fu];refine lt (b:=∑_∈P,d c) (aE ?_) ?_
 ·intro U u
  rw[aI,aP];exact kk (cH _ (a.size U u))
 rw[qS,aD];exact aW (kk a.num) (nz _)
lemma Aa.loss(a:Aa P R c D m f):
 (#(aA P\aI R):Real)<=D*d c:=by
 let L:=P.filter (λ U=>¬U⊆R);have s:aA P\aI R⊆aA L:=by
  intro e v;obtain⟨g,h⟩:=ja v;obtain⟨U,u,y⟩:=Za g;exact Zb ⟨U,kb ⟨u,λ s=>h (pm s y)⟩,y⟩
 refine lt (kk ((aC s).trans ek)) ?_;rw[fu];refine lt (b:=∑_∈L,d c) (aE ?_) ?_
 ·intro U u
  rw[aI,aP];exact kk (cH _ (a.size U (jb u).1))
 rw[qS,aD];exact aW a.lost (nz _)
lemma Cc(a:Aa P R c D m f)(b':Aa Q R c D m f)(H:Lf n):
 2*f-dS P Q<=hit (H∪(P∪Q)) R+2*D*d c∧0<=2*f-dS P Q∧2*f-dS P Q<=2*f:=by
 let T:=aA P∪aA Q;have e:(#T:Real)=2*f-dS P Q:=by
  have z:=bZ (Nat.cast:Nat->Real) (cA (aA P) (aA Q));rw[dI,dI,a.tot,b'.tot] at z;unfold T dS;linarith
 refine⟨?_,e ▸ nz #T,eD _ (nz _)⟩;rw[<-e];have s:T⊆aI R∩aA (H∪(P∪Q))∪((aA P\aI R)∪(aA Q\aI R)):=by
  simp only[T,aA,bX,jB,aR,bF,ag];tauto
 have v:=kk ((aC s).trans ((dK _ _).trans
  (jZ (dK ..) _)))
 push_cast at v;unfold hit;linarith only[a.loss,b'.loss,v]
def sep(c:Nat)(S:Lf n):=∀U∈S,∀V∈S,U≠V->4*#(U∩V)<=3*c
lemma Bx(a:Aa P R c D m f)(q':Aa Q R c D m f)(hc:0<c):
 ∃S⊆P∪Q,S⊆R.powersetCard c∧sep c S∧
 2*m-bigJ c P Q<=(#S:Real)+2*D∧(#S:Real)<=2*m:=by
 let L:=(P×ˢQ).filter λ z=>3*c<4*#(z.1∩z.2);let T:=λ A:Lf n=>(A.filter (λ U=>#U=c))\(A.filter λ U=>¬U⊆R);let Z:=T Q\L.image Prod.snd;have h (A:Lf n) (U)(u:U∈T A):U∈A∧U∈R.powersetCard c:=by
  obtain⟨v,t⟩:=ja u;obtain⟨y,g⟩:=jb v;exact⟨y,kc ⟨by_contra (λ p=>t (kb ⟨y,p⟩)),g⟩⟩
 have z U (u:U∈Z):=h Q U (ja u).1;have k U (u:U∈T P) V (v:V∈Z):4*#(U∩V)<=3*c:=by
  by_contra! e;exact(ja v).2 (ki ⟨(U,V),kb
   ⟨Zp ⟨(h P U u).1,(z V v).1⟩,e⟩,rfl⟩)
 have s:Disjoint (T P) Z:=by
  apply Zd;intro U u v;have l:=k U u U v;rw[inter_self,(jc (z U v).2).2] at l;omega
 refine⟨T P∪Z,mN (λ _ u=>dG _ (h P _ u).1)
  (λ _ u=>cF _ (z _ u).1),mN (λ _ u=>(h P _ u).2)
  (λ _ u=>(z _ u).2),?_,?_⟩
 ·intro U u V v ne
  rcases je u with u|u<;>rcases je v with v|v
  ·simp[R5 (a.dj (h P _ u).1 (h P _ v).1 ne)]
  ·exact k _ u _ v
  ·rw[cU];exact k _ v _ u
  simp[R5 (q'.dj (z _ u).1 (z _ v).1 ne)]
 have l (A:Lf n)(p:Aa A R c D m f):m<=#(T A)+D∧(#(T A):Real)<=m:=by
  rw[<-p.count];refine⟨?_,kk (aC ss)⟩;refine lt ?_ (aa lf p.lost);exact_mod_cast (YF (s:=A.filter λ U=>#U=c) (t:=A.filter λ U=>¬U⊆R))
 have r:(#(T Q):Real)<=#Z+bigJ c P Q:=by
  rw[show bigJ c P Q=(#L:Real) by unfold bigJ num L;congr 2;ext;simp]
  exact_mod_cast (YF (s:=T Q) (t:=L.image Prod.snd)).trans (jZ iX _)
 have t:(#Z:Real)<=#(T Q):=kk (aC ss);rw[cQ s,dI];constructor<;>linarith only[(l P a).1,(l P a).2,(l Q q').1,(l Q q').2,r,t]
lemma Bz(a:Ll n b H)(p:Aa P R (b-1) D m f)(q':Aa Q R (b-1) D m f)(v:Fin n):
 ((h6 (H∪(P∪Q)) v).card:Real)<=1102*b:=by
 have z:(#(h6 H v):Real)<=1100*b:=by
  have l:#(H.filter (λ U=>v∈U))<=1100:=by
   rcases (H.filter (λ U=>v∈U)).eq_empty_or_nonempty with e|⟨U,u⟩
   ·simp[e]
   obtain⟨y,g⟩:=jb u;refine lt (aC ?_) (a.2.1 U y).2;intro V t;obtain⟨k,s⟩:=jb t;exact kb ⟨k,Relation.ReflTransGen.single ⟨y,k,ZB ⟨v,g,s⟩⟩⟩
  exact(ZS a (aJ _ _)).trans (aW (by exact_mod_cast l) (nz _))
 have e:h6 (H∪(P∪Q)) v=h6 H v∪(h6 P v∪h6 Q v):=by
  ext;simp[b7];grind
 rw[e];refine lt (kk ((dK ..).trans (jZ
  ((dK ..).trans (kD (oO p.dj p.size v)
   (oO q'.dj q'.size v))) _))) ?_
 push_cast;linarith only[z,kk (cJ b 1)]
lemma Cm(A:Lf n)(v:Fin n):nbr A v⊆h6 A v:=by
 intro y t;obtain⟨e,g,h⟩:=b7.mp t;obtain⟨U,u,o⟩:=Za g;exact b7.mpr ⟨U,u,(jc o).1 h.1,(jc o).1 h.2⟩
def Av(A:Lf n)(U:K n):=(univ:K n)\U.biUnion (h6 A)
def Aw(A S:Lf n):=S.biUnion λ U=>(Av A U).image (λ v=>insert v U)
def few(A:Lf n)(R:K n)(k l:Nat):=
 (R.powersetCard k).filter λ W=>#(aI W∩aA A)<=l
lemma Al{v:Fin n}(u:U∈A)(m:v∈Av A U):
 v∉U∧aI (insert v U)∩aA A=aI U∧LA (aA A) (insert v U)=jN U v:=by
 have r x (xU:x∈U):v∉h6 A x:=λ l=>(ja m).2 (Zb ⟨x,xU,l⟩);have j:v∉U:=λ k=>r v k (b7.mpr ⟨U,u,k,k⟩);have e:aI (insert v U)∩aA A=aI U:=by
  apply Yi
  ·intro E h
   obtain⟨w,y⟩:=jd h;obtain⟨l,g⟩:=jc w;refine kc ⟨?_,g⟩;intro a ha;rcases jf (l ha) with h|h
   ·subst a
    obtain⟨x,xE⟩:=Ze (show 0<#(E.erase v) by
     rw[eB ha,g];decide)
    obtain⟨ne,p⟩:=jg xE;exact(r x ((jf (l p)).resolve_left ne) (Cm A x
     (b7.mpr ⟨E,y,p,ha⟩))).elim
   exact h
  exact WH (pm (fC ..)) (gQ _ u)
 refine⟨j,e,?_⟩;unfold LA jN;rw[<-e];ext;simp
lemma CS{v:Fin n}(h:v∉U):#(jN U v)=#U:=by
 rw[jN,aI,aI,dV (pm (fC ..)),
  aP,aP,dR h,cS,
  jT,show 1+1=2 by rfl];simp
lemma Ap(u:U∈A)(t:#U=c){v:Fin n}(m:v∈Av A U):#(insert v U)=c+1∧p (aA A) (insert v U)=1/Lw c∧ #(aI (insert v U)∩aA A)=c.choose 2:=by
 obtain⟨j,e,r⟩:=Al u m;have w:#(insert v U)=c+1:=by rw[dR j,t]
 refine⟨w,?_,by rw[e,aI,aP,t]⟩
 rw[p,cI,r,CS j,t]
lemma Ar(hc:5<=c)(s:S⊆A)(k:S⊆R.powersetCard c)(h:sep c S):#(Aw A S)=∑U∈S,#(Av A U):=by
 have g U (u:U∈S):#U=c:=(jc (k u)).2;unfold Aw;rw[iC]
 ·refine aX rfl λ U u=>eY ?_
  intro v l w r e;change insert v U=insert w U at e;have z:v∈insert w U:=by rw[<-e];simp
  exact(jf z).resolve_right (Al (s u) l).1
 intro U u V v ne;apply Zd;intro W m l;obtain⟨a,t,rfl⟩:=ji m;obtain⟨e,y,z⟩:=ji l;have w:U∪V⊆insert a U:=mN (fC ..) (by rw[<-z];exact fC ..)
 have:=aC w;have:=(Ap (s u) (g U u) t).1;have:=h U u V v ne;have:=cA U V;have:=g U u;have:=g V v;omega
lemma Ch(l:0<=q):2*q-2*q^2<=1-exp (-(2*q)):=by
 rw[nh,<-eZ,le_sub_comm,bW (iB _)];have w:=bj (quadratic_le_exp_of_nonneg (show 0<=2*q by positivity))
  (show 0<=1-(2*q-2*q^2) by nlinarith[bH (q-1/2)])
 linarith only[w,bH (q^2)]
lemma Cb{G δ:Real}(hd:Gd A G)(hD:0<=G)
 (tc:k<=b)(hr:2*(b+1)<=#R)
 (z:2*(b:Real)^2*G<=#R*δ)(u:0<=δ):
 (#(d8 A R k 1):Real)<=(R.card.choose k:Real)*δ∧
 (#(d8 A R k 2):Real)<=(R.card.choose k:Real)*δ^2:=by
 have e (t)(_:t<=b):(#(d8 A R t 0):Real)<=(R.card.choose t:Real)*1:=by simp[d8]
 have a:=λ t ht=>oR (j:=0) (k:=1) (t:=t) hd hD (by decide) (by decide) ht hr z u _ zo e
 exact⟨by simpa using a _ tc,by simpa[sq] using oR (j:=1) (k:=2) hd hD (by decide) (by decide) tc hr z u _ (by positivity) a⟩
def sc(n:Nat)(e:Real):=(n:Real)^(e/10000)
structure Bd(n:Nat)(y e:Real):Prop where
 nn:0<=y
 ub:y<=sc n e
 np:1<=(n:Real)
variable {a a' t t' u:Real}
lemma Br(p:1<=(n:Real))(a b:Real):sc n a*sc n b=sc n (a+b):=by
 unfold sc;rw[<-hN (by linarith:(0:Real)<n),mG]
lemma sc0(n:Nat):sc n 0=1:=by simp[sc]
lemma scN(n:Nat):sc n 10000=n:=by norm_num[sc]
lemma Bd.mul(h:Bd n a t)(j:Bd n a' t'):Bd n (a*a') (t+t'):=
 ⟨ak h.nn j.nn,(bk h.ub j.ub j.nn (h.nn.trans h.ub)).trans_eq (Br h.np _ _),h.np⟩
lemma Bd.sq(h:Bd n a t):Bd n (a^2) (t+t):=by rw[pow_two];exact h.mul h
lemma Bd.to(h:Bd n a t)(k:t<=u):Bd n a u:=
 ⟨h.nn,h.ub.trans (jv h.np (by gcongr)),h.np⟩
lemma Bd.sub(h:Bd n a t)(k:0<=a')(l:a'<=a):Bd n a' t:=⟨k,l.trans h.ub,h.np⟩
lemma Bd.sm(h:Bd n a t)(g:Rg n b x)(k:t<=-1):a<=1/100000:=by
 have s:100000<=sc n 1:=by
  have z:=(bsmall g).1;change (b:Real)<=sc n 1 at z;linarith[(dN g.big).1,g.bL.1]
 rw[dC (by norm_num:(0:Real)<100000)]
 refine(bk (h.to k).ub s (by norm_num) (h.nn.trans (h.to k).ub)).trans_eq ?_
 rw[Br h.np,XX,sc0]
lemma Ba(g:Rg n b x):100000<=(b:Real):=by linarith[(dN g.big).1,g.bL.1]
lemma B0(g:Rg n b x):100000<=b:=by exact_mod_cast Ba g
lemma Dg(g:Rg n b x):Bd n b 1:=
 ⟨nz _,(bsmall g).1,by linarith[(bw g).1]⟩
lemma Be(g:Rg n b x):Bd n n 10000:=
 ⟨nz _,(scN n).ge,by linarith[(bw g).1]⟩
lemma Bb(g:Rg n b x)(h:c<=b):Bd n (d c) 2:=
 (((Dg g).sq.sub (nz _) (d6 (kk h))).to (by norm_num))
lemma Ae(g:Rg n b x)(h:0<a)(e:1<=a*sc n t):Bd n (1/a) t:=by
 exact⟨by positivity,(bW h).mpr (by rwa[cY]),(Be g).np⟩
lemma Bp(g:Rg n b x)(hx:x<=996/1000):Bd n (nu n b) 9960:=by
 refine⟨by unfold nu;positivity,?_,(Be g).np⟩
 rw[g.mean];exact jv (Be g).np (show x<=9960/10000 by linarith)
lemma Z2(g:Rg n b x):Bd n 2 1:=(Dg g).sub (by norm_num) (by linarith[Ba g])
lemma Ak(g:Rg n b x):Bd n (1/Lw (b-1)) (-19998):=by
 have m:=(bw g).1;have h:=(bw g).2.1;have l:=aW g.bL.1 Hd8;refine Ae g (by unfold Lw;positivity) ?_
 unfold Lw sc;apply(fD Vh (by positivity)).mp
 rw[mY,fj (by positivity) (by positivity),hL,eX (by linarith:(0:Real)<n),
  gX (by omega),no]
 linarith only[l,g.big,hI,(dN g.big).2.2.2.2]
lemma Bq(g:Rg n b x)(hx:x<=996/1000)(v:(n:Real)-#R<=2*aV n*nu n b)
 (h:Bd n m 10000)(eq:q=m/nu #R (b-1)):
 q*nu #R (b-1)=m∧Bd n (q*nu n b) 3∧Bd n q (-5037):=by
 obtain⟨_,p,l,_⟩:=Wx g hx v;have e:q*nu #R (b-1)=m:=by rw[eq,bI _ p.ne']
 have z:0<=q:=by rw[eq];exact YU h.nn p.le
 have hb:1<=b:=by have:=(bw g).2.1;omega
 have bn:b<=n:=by exact_mod_cast (show(b:Real)<=n by linarith[(bw g).2.2.1,nz b])
 have he:nu n b*(b:Real)*Lw (b-1)=
  nu n (b-1)*((n:Real)-(b-1:Nat)):=by
  have ht:=bZ (Nat.cast:Nat->Real) (fX n (b-1));rw[Yh hb,ku,ku,gX (by omega)] at ht
  have hd:-d b+((b-1:Nat):Real)=-d (b-1):=by
   unfold d;rw[cG,cG,gX hb,no];ring
  unfold nu Lw;rw[<-fH,show∀a b c e:Real,a*b*c*e=a*c*(b*e) by intros;ring,
   <-hN Hd0,hd,ht]
  ring
 have t:nu n b*Lw (b-1)<=2*nu #R (b-1)*n:=by
  linarith only[he,aW (show 1<=(b:Real) by exact_mod_cast hb)
   (show 0<=nu n b*Lw (b-1) by unfold nu Lw;positivity),aW l (nz n),
   show 0<=nu n (b-1)*((b-1:Nat):Real) by unfold nu;positivity]
 have y:Bd n (q*nu n b) 3:=by
  refine(((((Z2 g).mul h).mul (Be g)).mul (Ak g)).to (by norm_num)).sub
   (ak z (Bp g hx).nn) ?_
  rw[<-hJ,XQ,dC (by unfold Lw;positivity)]
  linarith only[bj t z,bZ (λ y=>2*y*(n:Real)) e]
 refine⟨e,y,z,?_,h.np⟩;apply eG _ (show 0<nu n b by linarith[(bw g).2.2.2.2.1])
 refine y.ub.trans ?_;have d:sc n 5040<=nu n b:=by rw[g.mean];exact jv h.np (by show(5040:Real)/10000<=x;linarith[g.lo])
 refine lt ?_ (bj d (show 0<=sc n (-5037) by unfold sc;positivity))
 rw[Br h.np];norm_num
lemma As(g:Rg n b x)(k:S⊆R.powersetCard (b-1))(s:S⊆A)
 (h:sep (b-1) S)(d':∀v,(#(h6 A v):Real)<=1102*b):
 let V:=Aw A S
 (∑W∈V,p (aA A) W)=(#V:Real)*(1/Lw (b-1))∧
 (#S:Real)*n<=#V+(#S:Real)*(1102*(b:Real)^2)∧#V<=#S*n:=by
 intro V;have hb:5<=b-1:=by
  have:=B0 g;omega
 constructor
 ·rw[<-aD,<-qS]
  refine aX rfl λ W m=>?_;obtain⟨U,u,l⟩:=Za m;obtain⟨v,e,rfl⟩:=ji l;exact(Ap (s u) (jc (k u)).2 e).2.1
 unfold V;rw[Ar hb s k h];constructor
 ·rw[fu,<-aD,<-qS,<-aD,<-qS,<-aH]
  refine aE λ U u=>?_;have r:=(YF (s:=(univ:K n)) (t:=U.biUnion (h6 A))).trans
   (jZ ek _)
  rw[bB] at r;apply(kk r).trans;rw[dI,fu];refine aa lf ((aE (λ v (_:v∈U)=>d' v)).trans ?_);rw[qS,aD,(jc (k u)).2];linarith only[aW (kk (cJ b 1)) (nz b)]
 simpa using aE (s:=S) (f:=λ U=>#(Av A U)) (g:=λ _=>n)
  λ U _=>by simpa using gA (Av A U)
lemma Ce(hc:5<=c)(s:S⊆A)(k:S⊆R.powersetCard c):
 (∑W∈few A R c 1∪S,p (aA A) W)=(∑W∈few A R c 1,p (aA A) W)+#S:=by
 have r U (u:U∈S):aI U⊆aA A:=gQ _ (s u);have d:Disjoint (few A R c 1) S:=by
  apply Zd;intro U y u;have z:=(jb y).2;rw[Zv (r U u),aI,aP,(jc (k u)).2] at z;exact((show 1<cS 5 2 by decide).trans_le (cH 2 hc)).not_ge z
 rw[kX d,aX (f:=p (aA A)) (g:=λ _=>1) (show S=S from rfl)
  (λ U u=>by simp[p,LA,cI,Lw,Zx (r U u)])]
 simp
set_option maxHeartbeats 1800000 in
lemma Bc{V T L X N M Y Z E δ:Real}
 (p:0<N)(p':0<M)(l:M<=N)(w:0<=V)(e:q*V=m)(u:0<=q)(v:0<=T)(d':0<=L)
 (s:V*(1+L*(T/M))<=Y+V*δ^2*(1+L))(a:X<=T+2*D*L)(a':0<=X)
 (d0:0<=D)(z0:0<=Z)(z:2*m-J<=Z+2*D)(r:Z<=2*m)
 (b1:m*δ^2*E<=1/100000)(be:1+L<=E)
 (b2:q*m*L*X*(1/N)<=1/100000)
 (b3:m*L^2*D*(1/N)<=1/100000)(b4:q*D<=1/100000)
 (b5:q^2*m<=1/100000):
 2*m-2*q*m+2*m*L*X/N+2*q*(2*m-J)<=(1-exp (-(2*q)))*(Y+Z)+2/1000:=by
 let B:=1-exp (-(2*q));have j:B<=2*q:=by unfold B;linarith only[fg (-(2*q))]
 have i:2*q-2*q^2<=B:=Ch u;have h:0<=B:=ZH (ZL (by linarith))
 have g:=bj s h;have m0:0<=m:=e ▸ ak u w;have f0:2*m-2*q*m<=B*V:=by
  rw[<-e];linarith only[aW i w]
 have f1:B*V<=2*m:=by rw[<-e];linarith only[aW j w]
 have g1:B*V*L*(T/N)<=B*V*L*(T/M):=bj (YQ v p' l) (by positivity)
 have g2:B*V*δ^2*(1+L)<=2/100000:=by
  linarith only[b1,bj be (show 0<=m*δ^2 by positivity),
   aW f1 (show 0<=δ^2*(1+L) by positivity)]
 have g3:2*m*L*X/N<=B*V*L*(T/M)+6/100000:=by
  have z1:=(aW f0 (show 0<=L*X/N by positivity))
  have z2:=bj (qY a p.le) (show 0<=B*V*L by positivity)
  have z3:=aW f1 (show 0<=D*L^2/N by positivity)
  simp only[es] at *;linarith only[g1,z1,z2,z3,b2,b3]
 have g4:2*q*(2*m-J)<=B*Z+8/100000:=by
  linarith only[bj z u,aW i (show 0<=Z by positivity),bj r (bH q),b4,b5]
 change _<=B*(Y+Z)+2/1000;linarith only[g3,g4,g,g2,f0]
lemma Bo(g:Rg n b x):0<d n∧Bd n (1/d n) (-19999):=by
 have l:=(bw g).1;have s:(n:Real)*n<=4*d n:=by rw[d,cG];nlinarith
 have h:0<d n:=by nlinarith
 refine⟨h,Ae g h ?_⟩;have p:=(Be g).np;have z:4<=sc n 1:=by linarith[(Dg g).ub,Ba g]
 have r:sc n 1=(n:Real)*n*sc n (-19999):=by
  conv_rhs=>rw[<-scN n,Br p,Br p]
  norm_num
 rw[r] at z;linarith only[z,aW s (show 0<=sc n (-19999) by unfold sc;positivity)]
lemma Bn(g:Rg n b x)(l:n<=2*#R):
 2*(b+1)<=#R∧0<d #R∧2*(b:Real)^2*(1102*b)<=#R*sc n (-9990):=by
 have e:1000*b<=n:=by exact_mod_cast (bw g).2.2.1
 have y:=(bw g).2.1;have v:(n:Real)<=2*#R:=by exact_mod_cast l
 have p:=(Be g).np;refine⟨by omega,by rw[d,cG];nlinarith[(bw g).1],?_⟩
 have z:=(Dg g).sq.mul (Dg g);have t:=((Dg g).sub (a':=4408) (by norm_num) (by linarith[Ba g])).mul z
 have w:sc n 10=(n:Real)*sc n (-9990):=by
  conv_rhs=>rw[<-scN n,Br p]
  norm_num
 have k:=(t.to (u:=10) (by norm_num)).ub
 rw[w] at k;linarith only[k,aW v (show 0<=sc n (-9990) by unfold sc;positivity)]
lemma Cf(g:Rg n b x)(hx:x<=996/1000)(a:Ll n b H):
 (n:Real)-#(cC H)<=2*aV n*nu n b∧n<=2*#(cC H):=by
 have w:=ZS a (Subset.refl H);have e:#(cC H)+#(fz H)=n:=by
  simpa[cC] using (bO (univ:K n) (fz H))
 have g':(#(cC H):Real)+#(fz H)=n:=by exact_mod_cast e
 have z:=(Bp g hx).nn;have h:(n:Real)-#(cC H)<=2*aV n*nu n b:=by
  linarith only[g',w,bk a.1 g.small.2.1 (nz _) (by positivity)]
 exact⟨h,by exact_mod_cast (show(n:Real)<=2*#(cC H) by
  linarith only[h,thinBudget g hx,aW (show 4*aV n<=6*aV n^2 by nlinarith[g.small.2.2.2]) z])⟩
lemma Cg(g:Rg n b x)(hx:x<=996/1000)(a:mI b k H j r)
 (h:Bd n (q*nu n b) 3)(u:0<=q):
 let D:=(↑(#H-j:Nat)*(b:Real))
 Bd n D 9950∧q*D<=1/100000:=by
 intro D;have p:Bd n (bE n (-1/750)) (-13):=
  ⟨by unfold bE;positivity,jv h.np (by norm_num:(-1:Real)/750<=-13/10000),h.np⟩
 have z:=aW a.2.2.2.2.2.1 (nz b);refine⟨(((((Z2 g).mul (Bp g hx)).mul p).mul (Dg g)).sub (by positivity) z).to (by norm_num),?_⟩
 unfold D;linarith only[bj z u,(((((Z2 g).mul h).mul p).mul (Dg g))).sm g (by norm_num)]
variable {l:Nat}{F T:Lf n}{w:K n->Real}{z:Real}
def Az(F:Lf n)(U W:K n):=LA F U∩LA F W
lemma Bk(F:Lf n)(U W:K n):
 (LA (F∪aI U) W=LA F W↔Az F U W=∅)∧
 p (F∪aI U) W=p F W*Lw #(Az F U W)∧
 Az F U W⊆aI (W∩U):=by
 have e:LA (F∪aI U) W=LA F W\Az F U W:=by ext;simp[LA,Az];tauto
 have h:Az F U W⊆LA F W:=cO;have d:=card_sdiff_add_card_eq_card h;rw[e];refine⟨⟨λ i=>?_,λ y=>by rw[y];simp⟩,?_,?_⟩
 ·rw[i] at d
  exact Zq (by omega)
 ·rw[p,e,p,cI,cI]
  conv_rhs=>lhs;rw[<-d,Lw,cr]
  unfold Lw;field_simp
 intro E i;obtain⟨a,b⟩:=jd i;obtain⟨s,t⟩:=jc (ja a).1;exact kc ⟨WH (jc (ja b).1).1 s,t⟩
lemma Ai(w:K n->Real)(F:Lf n)(U W:K n):
 LD w F (aI U) W=if Az F U W=∅ then 0 else Tg w F W*Lw #(Az F U W):=by
 simp only[LD,(Bk F U W).1,(Bk F U W).2.1,Tg,aT]
lemma Cl(h:Az F U W≠∅):2<=#(W∩U):=by
 obtain⟨e,y⟩:=kn h;obtain⟨s,t⟩:=jc ((Bk F U W).2.2 y);exact t.ge.trans (aC s)
lemma Ay(e:W∈few A R k l)(a:l<=1)(b:w W=z)(p:0<=z):
 Tg w (aA A) W<=2*z*cx k:=by
 rw[Tg,b,Sv A (jc (jb e).1).2];have r:Su A W<=2:=by
  simpa[Su] using jv Hd2
   (show hit A W<=1 by unfold hit;exact_mod_cast (jb e).2.trans a)
 linarith only[bj r (ak p (cE k).le)]
set_option maxHeartbeats 2400000 in
lemma Af(g:Rg n b x)(u:#U<=b)(a:b<=k+1)(h:k<=b)
 (m:2<=j)(r:l<=1)(i:t<=4000)(y:j=2->t=0)
 (p:Bd n z (-t))(v:Bd n (z*nu n k) 10001)
 (e:S⊆few A R k l)(f:∀W∈S,w W=z)
 (o:∀W∈S,Az (aA A) U W≠∅->j<=#(W∩U)∧#(W∩U)<k):
 bill w (aA A) (aI U) S<=sc n (-9967-t):=by
 let T:=S.filter λ W=>Az (aA A) U W≠∅;have np:=(Be g).np;let d:=sc n 1;have dp:0<d:=by unfold d sc;exact jX (by linarith) _
 have q:=p.nn;have b0:=Ba g;have zz:0<=z/d:=YU q dp.le;have c:z/d*nu n k<=4*n:=by
  rw[du,bW dp];have e:(n:Real)*d=sc n 10001:=by
   change (n:Real)*sc n 1=_;rw[<-scN n,Br np];norm_num
  linarith only[e,v.ub,show 0<=sc n 10001 by unfold sc;positivity]
 have b1:=Tw (S:=T) (F:=aA A) (y:=(-9970-t)/10000) g u h a zz c;have y1:-997/1000<=(-9970-t)/10000∨-199/100<=(-9970-t)/10000∧∀W∈T,3<=#(W∩U):=by
  by_cases d:j=2
  ·left;rw[y d];norm_num
  exact Or.inr ⟨by linarith,λ W w=>(show 3<=j by omega).trans (o W (jb w).1 (jb w).2).1⟩
 have h1:=b1 y1 (by
  intro W w;obtain⟨s,l⟩:=jb w;have t:=(jc (jb (e s)).1).2;obtain⟨i,v⟩:=o W s l;refine⟨t,m.trans i,λ e=>?_,(jb (e s)).2.trans r⟩;rw[Zv e,t] at v;omega)
 have e1:bE n (-997/1000)=sc n (-9970):=by norm_num[sc,bE]
 have B:=(Dg g).mul p;have j:(b:Real)*z*sc n (-9970)<=d*sc n (-9970-t):=by
  refine(aW B.ub (by unfold sc;positivity)).trans_eq ?_
  unfold d;rw[Br np,Br np];congr 1;ring
 have b2:Bd n (4*((b:Real)+1)) 2:=((Dg g).sq.to (u:=2) (by norm_num)).sub (by positivity) (by nlinarith)
 have b3:4*((b:Real)+1)*(d*sc n (-9970-t))<=sc n (-9967-t):=by
  refine(aW b2.ub (by unfold d sc;positivity)).trans_eq ?_
  unfold d;rw[Br np,Br np];congr 1;ring
 unfold bill;rw[<-dT (show T⊆S from aJ _ _) (by
  intro W h i;rw[Ai,aZ (by by_contra k;exact i (kb ⟨h,k⟩))])]
 refine lt (b:=d*∑W∈T,z/d*ThinCalc.p (aA A∪aI U) W) ?_ ?_
 ·rw[XV]
  refine aE λ W h=>gN ?_;rw[LD,bA (mt (Bk ..).1.mp (jb h).2),f W (jb h).1,<-aT,gZ _ dp.ne']
 rw[e1] at h1;change _<=2*(((b:Real)+1)*sc n (-9970-t)+_) at h1;have H:=bj h1 dp.le;have v1:=bj j (show 0<=(b:Real)+1 by positivity)
 have de:d*(z/d)=z:=gZ _ dp.ne'
 linear_combination H+2*v1+b3+2*((b:Real)+1)*b*sc n (-9970)*de
lemma At(a:Aa P R c D m f)(d':Aa Q R c D m f)(s:S⊆P∪Q)
 (sa:S⊆A)(W:K n): #((Aw A S).filter λ U=>Az (aA A) W U≠∅)<=#W*(#W*2):=by
 let Y:=λ x=>S.filter λ V=>x∈V;have j x:#(Y x)<=2:=by
  have i (P:Lf n)(d:ev P):#(P.filter λ V=>x∈V)<=1:=by
   refine iQ.mpr λ U u V v=>by_contra λ h=>?_;exact Zc (d (jb u).1 (jb v).1 h)
    (jb u).2 (jb v).2
  unfold Y;refine(aC (jS _ s)).trans ?_;rw[filter_union];exact(dK ..).trans (kD (i P a.dj) (i Q d'.dj))
 refine lt (b:=#(W.biUnion λ v=>W.biUnion λ x=>(Y x).image (insert v)))
  (aC ?_) ?_
 ·intro U l
  obtain⟨u,n⟩:=jb l;obtain⟨V,g,m⟩:=Za u;obtain⟨v,h,rfl⟩:=ji m;obtain⟨E,z⟩:=kn n;obtain⟨r,t⟩:=jd z;obtain⟨l,p⟩:=jc (ja r).1;rw[(Al (sa g) h).2.2] at t;obtain⟨y,q⟩:=ja t;have o:v∈E:=by
   by_contra m;exact q (kc ⟨λ x u=>(jf ((jc y).1 u)).resolve_left
    (by rintro rfl;contradiction),p⟩)
  obtain⟨x,r⟩:=Ze (show 0<#(E.erase v) by rw[eB o,p];decide)
  obtain⟨e,u⟩:=jg r;exact Zb ⟨v,l o,Zb ⟨x,l u,ki ⟨V,kb
   ⟨g,(jf ((jc y).1 u)).resolve_left e⟩,rfl⟩⟩⟩
 refine ek.trans ?_;simpa using aE (s:=W) (g:=λ _=>#W*2) (f:=λ v=>(W.biUnion
  λ x=>(Y x).image (insert v)).card) λ v _=>ek.trans
  (by simpa using aE (s:=W) (f:=λ x=>#((Y x).image (insert v))) (g:=λ _=>2) λ x _=>iX.trans (j x))
def Ah(A:Lf n)(W:K n):=#(aI W∩aA A)<=1
lemma Au(g:Rg n b x)(s:S⊆A)(k:S⊆R.powersetCard (b-1))
 (h:sep (b-1) S)(w:Ah A W∨W∈Aw A S)(u:U∈Aw A S)(ne:U≠W):
 p (aA A∪aI W) U<=sc n (-4900):=by
 let c:=b-1;obtain⟨V,m,l⟩:=Za u;obtain⟨v,t,rfl⟩:=ji l;have e:#V=c:=(jc (k m)).2;have i:=(Al (s m) t).1;let C:=Az (aA A) W (insert v V);have d:4*#C<=3*c+4:=by
  by_cases z:C=∅
  ·simp[z]
  have q:C⊆jN (W∩V) v:=by
   intro E l;obtain⟨r,j⟩:=jd l;rw[(Al (s m) t).2.2] at j;obtain⟨a,n⟩:=ja j;obtain⟨y,o⟩:=jc a;have b:=(jc (ja r).1).1;exact ka ⟨kc ⟨λ x p=>kf
    ((jf (y p)).imp_right λ t=>kd ⟨b p,t⟩),o⟩,
    λ h=>n (pm cO h)⟩
  have r:=aC q;rw[CS (λ l=>i (jd l).2)] at r;rcases w with w|w
  ·have l:=(aC (show aI (W∩V)⊆aI W∩aA A from WH
    (pm aN) ((pm cO).trans
    (gQ _ (s m))))).trans w
   rw[aI,aP] at l;have y:#(W∩V)<3:=jI λ p=>
    ((show 1<cS 3 2 by decide).trans_le (cH _ p)).not_ge l
   have:=B0 g;unfold c;omega
  obtain⟨B,r',y⟩:=Za w;obtain⟨x,m',rfl⟩:=ji y;by_cases e':B=V
  ·subst B
   obtain⟨E,l⟩:=kn z;have a:=(Bk (aA A) (insert x V) (insert v V)).2.2 l;have b:(insert v V)∩(insert x V)⊆V:=by
    intro z i;rcases jd i with⟨j,k⟩
    simp only[gM] at j k;grind
   exact((ja (jd l).1).2
    (Zb ⟨V,s m,pm b a⟩)).elim
  have l:=(aC (show(insert x B)∩V⊆insert x (B∩V) by
   intro z i;simp only[aR,gM] at *;tauto)).trans (YB ..)
  have:=h B r' V m e';omega
 rw[(Bk ..).2.1,(Ap (s m) e t).2.1];have bp:1<=b:=by have:=(bw g).2.1;omega
 have y:4*(#C:Real)<=3*c+4:=by exact_mod_cast d
 have np:=g5 g;change 1/Lw c*Lw #C<=_;unfold Lw sc;apply(fD (by positivity) (by positivity)).mp
 rw[fj (by positivity) (by positivity),ko (by norm_num) (by positivity),mY,
  hL,hL,eX (show(0:Real)<n by linarith[(bw g).1])]
 have r:(c:Real)=(b:Real)-1:=by unfold c;rw[gX bp,no]
 have lp:=show 0<=log 2 by linarith[gG]
 rw[r] at y ⊢;linarith only[g.big,(dN g.big).2.2.2.2,aW g.bL.1 lp,aW y lp,hI]
lemma Aj(g:Rg n b x)(t:Real):Bd n (sc n t) t:=⟨by unfold sc;positivity,lf,(Be g).np⟩
lemma cn(g:Rg n b x)(p:0<=a)(h:a<=100000):Bd n a 1:=
 (Dg g).sub p (h.trans (Ba g))
lemma Bd.rel(h:Bd n a t)(g:Rg n b x)(k:t+1<=u):1000*a<=sc n u:=
 (((cn g (by norm_num) (by norm_num:(1000:Real)<=100000)).mul h).to
  (show 1+t<=u by linarith)).ub
lemma Aq(g:Rg n b x)(a:Aa P R (b-1) D m f)(d':Aa Q R (b-1) D m f)
 (s:S⊆P∪Q)(sa:S⊆A)(k:S⊆R.powersetCard (b-1))(h:sep (b-1) S)
 (r:Ah A W∨W∈Aw A S)(i:#W<=b)(y:∀U,w U<=1):
 bill w (aA A) (aI W) ((Aw A S).erase W)<=sc n (-4800):=by
 let Z:=λ U=>Az (aA A) W U≠∅;unfold bill;rw[<-dT (aJ Z _) (by
  intro U u l;rw[Ai,aZ (by by_contra j;exact l (kb ⟨u,j⟩))])]
 refine lt (b:=∑_∈((Aw A S).erase W).filter Z,sc n (-4900)) (aE ?_) ?_
 ·intro U u
  obtain⟨e,m⟩:=jg (jb u).1;rw[LD,bA (mt (Bk ..).1.mp (jb u).2)];exact(dQ (p0 ..) (y U)).trans (Au g sa k h r m e)
 rw[qS,aD];have j:=(aC (jS Z (fV W _))).trans (At a d' s sa W);have v:=(Dg g).sub (nz _) (kk i);have t:=(v.mul (v.mul (Z2 g))).sub
  (a':=((((Aw A S).erase W).filter Z).card:Real)) (nz _) (by exact_mod_cast j)
 exact((t.mul (Aj g _)).to (by norm_num)).ub
lemma Ad(g:Rg n b x)(i:#W<=b)
 (e:S⊆few A R (b-1) 1)(f:∀U∈S,w U=z)
 (l:Bd n z (-4000))(h:Bd n (z*nu n (b-1)) 10001):
 bill w (aA A) (aI W) (S.erase W)<=sc n (-9967)+
  if #W=b then b*z else 0:=by
 let c:=b-1;let L:=λ U:K n=>#(U∩W)<c;let V:=(S.erase W).filter λ U=>¬L U;have r U (u:U∈V):U⊆W∧#U=c:=by
  obtain⟨t,d⟩:=jb u;have y:#U=c:=(jc (jb (e (jg t).2)).1).2;have j:U∩W=U:=aL aN (by rw[y];exact Xr d)
  exact⟨Zu j,y⟩
 have p:bill w (aA A) (aI W) V<=if #W=b then b*z else 0:=by
  split
  next m=>
   have g0:V⊆W.powersetCard c:=λ U u=>kc (r U u);have v:=aC g0;unfold c at v;rw[aP,m,jV (show 1<=b by have:=B0 g;omega),jT] at v
   refine lt (b:=∑_∈V,z) (aE ?_) ?_
   ·intro U u
    rw[LD,f U (jg (jb u).1).2];split
    ·exact l.nn
    exact eT l.nn (by
     unfold p cI Lw;exact YR zo (po (by norm_num)))
   rw[qS,aD];exact aW (kk v) l.nn
  next m=>
   have v:V=∅:=by
    apply kK;intro U u;obtain⟨x,a⟩:=r U u;exact(jg (jb u).1).1 (aL x (by unfold c at a;omega))
   simp[v,bill]
 have j:=Af (j:=2) (t:=0) g i (by omega:b<=b-1+1) (cJ b 1) lf lf
  (by norm_num) (λ _=>rfl) (l.to (by norm_num)) h
  (((aJ L (S.erase W)).trans (fV _ _)).trans e)
  (λ U u=>f U (jg (jb u).1).2) (λ U u a=>⟨Cl a,(jb u).2⟩)
 rw[N6] at j;unfold bill;rw[<-gi _ L];exact aa j p
def kr(w:K n->Real)(F S:Lf n)(U W:K n):=
 if U=W then 0 else up w F S U W
def Bv(w:K n->Real)(F S:Lf n)(U:K n)(A:Lf n):=∑W∈A,kr w F S U W
lemma Bs(w:K n->Real)(F S:Lf n)(U W:K n):kr w F S U W=kr w F S W U:=by
 simp only[kr,up,eq_comm (a:=U),max_comm (hi w F S U W)]
lemma Ci(p:∀U,0<=w U)(F:Lf n)(U W:K n):0<=LD w F (aI U) W:=UE _ _ _ (p _)
lemma Bt(p:∀U,0<=w U)(l:Tg w F U<=1):0<=kr w F S U W:=by
 unfold kr;split;exact lf;apply le_max_of_le_left;refine YU (ak (ak (p _) (p0 ..)) ?_) (ZH l);unfold top;split;exact lf;exact ak (p _) (dX (ZH (pd ..)) (ak (p0 ..)
  (WU λ j _=>Ci p _ _ _)))
lemma KB(p:∀U,0<=w U)(e:0<=a)(s:a<=1/10)
 (l:Tg w F U<=a)(r:Tg w F W<=a)
 (h:bill w F (aI U) S<=1+a)(j:bill w F (aI W) S<=1+a)
 (d:1<=t)(y:t<=2)
 (m:t=1∨#(Az F U W)<=1∧bill w F (aI U) S<=a∧bill w F (aI W) S<=a):
 t*kr w F S U W<=(1+10*a)*Tg w F U*LD w F (aI U) W:=by
 have i x:0<=Tg w F x:=ak (p x) (p0 ..);by_cases v:U=W
 ·rw[kr,aZ v,ei]
  exact ak (ak (by positivity) (i U)) (Ci p ..)
 rw[kr,bA v,up,Ai];have c:Az F W U=Az F U W:=cU ..;by_cases b:Az F U W=∅
 ·simp[hi,top,(Bk F U W).1,(Bk F W U).1,c,b]
 rw[bA b,mul_max_of_nonneg _ _ (by linarith:0<=t)]
 have z:1<=Lw #(Az F U W):=po (by norm_num)
 have k {X Y:K n}(q:Az F X Y=Az F U W)
  (l:Tg w F X<=a)(h:bill w F (aI Y) S<=1+a)
  (o:t=1∨#(Az F U W)<=1∧bill w F (aI Y) S<=a):
  t*hi w F S X Y<=(1+10*a)*Tg w F X*(Tg w F Y*Lw #(Az F U W)):=by
  let P:=Lw #(Az F U W);have g:t*(P-1+bill w F (aI Y) S)<=(1+10*a)*P*(1-Tg w F X):=by
   have z':0<=P:=lt zo z;have u:=bj l (show 0<=(1+10*a)*P by positivity)
   have y':=(aW s (show 0<=a*P by positivity))
   rcases o with rfl|⟨i1,i2⟩
   ·change 1<=P at z
    linarith only[u,y',h,bj z e,e]
   have i1:#(Az F U W)=1:=le_antisymm i1 (Zf (kn b));have r:P=2:=by simp[P,Lw,i1]
   rw[r] at u y' ⊢;linarith only[u,y',bj i2 (show 0<=t by linarith),s,e,y,aW y e]
  have j:=bj g (ak (i X) (i Y));have d:0<1-Tg w F X:=by linarith
  unfold Tg at d;rw[hi,top,bA (mt (Bk ..).1.mp (by rwa[q])),(Bk ..).2.1,q,<-hJ,
   bW d]
  unfold Tg P at j;unfold Tg;linarith only[j]
 apply max_le
 ·exact k rfl l j (m.imp_right λ y=>⟨y.1,y.2.2⟩)
 refine(k c r h (m.imp_right λ y=>⟨y.1,y.2.1⟩)).trans_eq ?_;ring
lemma An{V:Lf n}:
 LB (up w F S) (T∪V)=LB (up w F S) T+
  (∑U∈V\T,(Bv w F S U T+Bv w F S U (V\T)/2)):=by
 have l:Disjoint T (V\T):=Zd λ _ u v=>(ja v).2 u;have k:(∑U∈T,Bv w F S U (V\T))=∑U∈V\T,Bv w F S U T:=by
  unfold Bv;rw[fE];exact aX rfl λ _ _=>aX rfl λ _ _=>Bs ..
 conv_lhs=>rw[show T∪V=T∪(V\T) by ext;simp]
 change (∑U∈T∪(V\T),Bv w F S U (T∪(V\T)))/2=(∑U∈T,Bv w F S U T)/2+_;have e U:Bv w F S U (T∪(V\T))=Bv w F S U T+Bv w F S U (V\T):=kX l;simp only[e,kX l,aH,<-lS,k];ring
lemma Ao{V:Lf n}(p:∀U∈V,∀W,0<=kr w F S U W)
 (h:∀U∈V,Bv w F S U (T∪V)<=Tg w F U*t)(d:0<=t)(u:∀U,0<=w U):
 LB (up w F S) (T∪V)<=LB (up w F S) T+(∑U∈V,Tg w F U)*t:=by
 rw[An,WS];apply aa lf;refine lt ?_ (ao (show V\T⊆V from ss)
  (λ U _ _=>ak (ak (u _) (p0 ..)) d))
 refine aE λ U l=>lt ?_ (h U (ja l).1);have z:0<=Bv w F S U (V\T):=WU λ W _=>p U (ja l).1 W;rw[show T∪V=T∪(V\T) by ext;simp]
 unfold Bv at *;rw[kX (Zd λ _ u v=>(ja v).2 u:Disjoint T (V\T))];linarith only[z]
lemma Bi(g:Rg n b x)(i:#U=c)
 (p:0<=z)(s:T⊆few A R c 0)(e:∀W∈T,w W=z):
 bill w (aA A) (aI U) (T.filter λ W=>#(W∩U)<=2)<=2*z*nu n c*(d c*(d c/d n)):=by
 let L:=T.filter λ W=>#(W∩U)<=2;have h:L⊆gU n c:=by
  intro W l;exact kc ⟨bT _,
   (jc (jb (s (jb l).1)).1).2⟩
 refine lt (b:=∑W∈L,2*z*cx c*hit {U} W) (aE ?_) ?_
 ·intro W l
  obtain⟨t,r⟩:=jb l;rw[Ai];split
  ·exact ak (ak (by positivity) (cE c).le) (oY ..)
  next n=>
   have k:=aC (Bk (aA A) U W).2.2;rw[aI,aP] at k;have a:=(jb (s t)).2;have y:1<=hit {U} W:=by
    obtain⟨E,j⟩:=kn n;obtain⟨v,u⟩:=jd j;have p:E∈aI W∩aA {U}:=kd
     ⟨(ja u).1,Zb ⟨U,jy _,(ja v).1⟩⟩
    unfold hit;exact_mod_cast Zf ⟨E,p⟩
   have d:=(k.trans (cH 2 r)).antisymm
    ((by decide:cS 2 2<=1).trans (Zf (kn n)))
   rw[Tg,e W t,Sv A (jc (jb (s t)).1).2,d];norm_num[Lw,Su,hit,Yd a,cS];unfold hit at y;linarith only[bj y (ak p (cE c).le)]
 have u:=ao (f:=λ W=>2*z*cx c*hit {U} W) h
  λ W _ _=>ak (ak (by positivity) (cE c).le) (oY ..)
 refine u.trans_eq ?_;have v:hit {U} univ=d c:=by
  rw[hit,ZN (cR _)];simp[aA,aI,d,i]
 have l:=oG {U} univ c (by rw[bB];exact(Bo g).1)
 rw[v,bB] at l;rw[<-XV,gU,l,<-μeq];unfold gU;ring
lemma Bj(p:0<=z)(e:∀W∈aI (univ:K n),w W=z)(T:Lf n)
 (h:T⊆aI univ)(U:K n)(F:Lf n):
 bill w F (aI U) T<=z*d #U:=by
 unfold bill;rw[<-dT (aJ (λ W=>W∈aI U) T) (by
  intro W l i;rw[Ai,aZ];apply kK;intro E t;obtain⟨a,b⟩:=jd t;have s:=(jc (ja b).1);have r:E=W:=aL s.1 (by rw[s.2,(jc (h l)).2])
  exact i (kb ⟨l,r ▸ (ja a).1⟩))]
 refine lt (b:=∑_∈T.filter (λ W=>W∈aI U),z) (aE ?_) ?_
 ·intro W i
  rw[LD,e _ (h (jb i).1)];split
  ·exact p
  exact eT p (YR zo (po (by norm_num)))
 rw[qS,aD,cY z];apply aW _ p;simpa[aI,d] using kk (aC
  (show T.filter (λ W=>W∈aI U)⊆aI U from λ _ m=>(jb m).2))
structure Ac(w:K n->Real)(F S:Lf n)(b:Nat)(a:Real):Prop where
 nn:∀U,0<=w U
 pos:0<=a
 sm:a<=1/10
 v:∀U∈S,Tg w F U<=a
 cost:∀U∈S,bill w F (aI U) S<=(if #U=b then 1 else 0)+a
lemma Ac.row(h:Ac w F S b a)(i:U∈S)(s:T⊆S)
 (e:1<=t)(y:t<=2)(o:t=1∨#U≠b∧∀W∈T,#W≠b∧#(Az F U W)<=1):
 t*Bv w F S U T<=(1+10*a)*Tg w F U*bill w F (aI U) (T.erase U):=by
 unfold Bv bill;have l:(∑W∈T.erase U,kr w F S U W)=(∑W∈T,kr w F S U W):=by
  refine dT (fV ..) ?_;intro W w h;by_cases r:W=U
  ·simp[kr,r]
  exact(h (kg ⟨r,w⟩)).elim
 rw[<-l,XV,XV];refine aE λ W m=>?_;have r:=(jg m).2;have j V (v:V∈S):bill w F (aI V) S<=1+a:=by
  refine(h.cost V v).trans ?_;split<;>norm_num
 refine KB h.nn h.pos h.sm (h.v U i) (h.v W (s r)) (j U i) (j W (s r)) e y ?_;rcases o with d|⟨d,l⟩
 ·exact Or.inl d
 exact Or.inr ⟨(l W r).2,by simpa[d] using h.cost U i,by simpa[(l W r).1] using h.cost W (s r)⟩
lemma Ac.simple(h:Ac w F S b a)(i:U∈S)(s:T⊆S)
 (l:bill w F (aI U) (T.erase U)<=t):
 Bv w F S U T<=Tg w F U*((1+10*a)*t):=by
 have r:=h.row i s lf (by norm_num) (Or.inl rfl)
 rw[Wc] at r;have p:=h.pos;refine r.trans ?_;rw[dZ,<-aT];exact bj l (ak (by positivity) (ak (h.nn _) (p0 ..)))
lemma Ac.nnK(h:Ac w F S b a)(s:T⊆S):
 ∀U∈T,∀W,0<=kr w F S U W:=λ U u W=>Bt h.nn ((h.v U (s u)).trans (h.sm.trans (by norm_num)))
lemma Cj(u:∀U,0<=w U)(F:Lf n)(U:K n)(S T:Lf n):
 bill w F (aI U) ((S∪T).erase U)<=bill w F (aI U) (S.erase U)+bill w F (aI U) (T.erase U):=by
 unfold bill;rw[erase_union_distrib,<-fP];exact bJ (WU λ _ _=>Ci u ..)
set_option maxHeartbeats 1800000 in
lemma Bw(g:Rg n b x)(hx:x<=996/1000)(mb:Bd n m 10000)(bq:Bd n (q*nu n b) 3)
 (hd:Bd n t (-9995))(db:Bd n a 2):
 let d:=sc n (-3000);let y:=1+10*d;let l:=sc n (-9964)
 2*m*(y*(t*a+(2*m+sc n 9982)*(a*(a/OMA.S_erdos_1156.d n))/2+sc n (-13967)/2))+
 sc n 15*(y*l)+nu n b*(y*(b*(2*q)+l))+sc n 4*(y*sc n (-4500))
 <=2*q*b*nu n b+2*t*m*a+2*m^2*a^2/OMA.S_erdos_1156.d n+3/1000:=by
 intro d y l;have u:=Aj g (-3000);have r:=Aj g (-9964);have z:=Bp g hx;have i:=(Bo g).2;have k1:=((mb.mul (Aj g 9982)).mul (db.sq.mul i)).sm g (by norm_num)
 have k2:=(mb.mul (Aj g (-13967))).sm g (by norm_num)
 have k3:=((Aj g 15).mul r).sm g (by norm_num)
 have k4:=(z.mul r).sm g (by norm_num)
 have k5:=((Aj g 4).mul (Aj g (-4500))).sm g (by norm_num)
 have k6:=((bq.mul (Dg g)).mul u).sm g (by norm_num)
 have k7:=(((hd.mul mb).mul db).mul u).sm g (by norm_num)
 have k8:=(((mb.sq.mul db.sq).mul i).mul u).sm g (by norm_num)
 have y0:0<=y:=by unfold y d sc;positivity
 have s:y<=2:=by unfold y d;linarith only[u.sm g (by norm_num)]
 have h1:=bj k1 y0;have h2:=bj k2 y0;have h3:=bj k3 y0;have h4:=bj k4 y0;have h5:=bj k5 y0;simp only[l,y,d,es] at h1 h2 h3 h4 h5 k6 k7 k8 s ⊢;linarith only[h1,h2,h3,h4,h5,k6,k7,k8,s]
lemma Ax(i:U∈few A R c 0)(h:w U=z):Tg w (aA A) U=z*cx c:=by
 have a:=(jb i).2;rw[Tg,h,Sv A (jc (jb i).1).2];simp[Su,hit,Yd a]
lemma Bm(h:∀U∈few A R c 0,w U=z)(l:0<=z):
 (∑U∈few A R c 0,Tg w (aA A) U)<=z*nu #R c:=by
 rw[aX rfl (λ U i=>Ax i (h U i)),qS,aD,dZ];apply bj _ l;refine(aW (kk (aC (show few A R c 0⊆R.powersetCard c from
  aJ ..))) (cE c).le).trans_eq ?_
 rw[aP];rfl
lemma Ck(A:Lf n)(R:K n)(c:Nat):few A R c 0⊆few A R c 1:=
 λ U h=>kb ⟨(jb h).1,lt (jb h).2 (by decide)⟩
set_option maxHeartbeats 2800000 in
lemma Bl(g:Rg n b x)(hb:c+1=b)(p:Ac w (aA A) S b (sc n (-3000)))
 (wb:∀W∈aI (univ:K n),w W=t)(wc:∀W∈few A R c 0,w W=z)
 (i:aI univ∪few A R c 0⊆S)
 (a:Bd n z (-4000))(y:Bd n (z*nu n c) 10001)(hn:0<=u)
 (de:t<=2*u)(te:0<=t)(mn:0<=m)(j:z*nu #R c<=2*m)(l:z*nu n c<=2*m+sc n 9982):
 let d':=sc n (-3000)
 LB (up w (aA A) S) (aI univ∪few A R c 0)<=
 2*m*((1+10*d')*(u*d c+(2*m+sc n 9982)*(d c*(d c/d n))/2+sc n (-13967)/2)):=by
 intro d';let F:=aA A;let E:=aI (univ:K n);let C:=few A R c 0;let Y:=1+10*d';let L:=u*d c+(2*m+sc n 9982)*(d c*(d c/d n))/2+sc n (-13967)/2;have b0:=B0 g;have y0:0<=Y:=by unfold Y d' sc;positivity
 have t0:0<=L:=by unfold L d sc;positivity
 have be U (h:U∈E):#U=2:=(jc h).2;have bc U (h:U∈C):#U=c:=(jc (jb h).1).2;have e0:LB (up w F S) E<=0:=by
  apply YV _ (by norm_num)
  refine WV λ U v=>?_;have z:bill w F (aI U) (E.erase U)<=0:=by
   refine WV λ W m=>?_;obtain⟨j,l⟩:=jg m;rw[Ai,aZ];by_contra k;have h:=Cl k;have s:W∩U=W:=aL aN (by rw[be W l];exact h)
   exact j (aL (Zu s) (by rw[be W l,be U v]))
  simpa[Bv,kr,F] using p.simple (i (dG _ v)) (fK.trans i) z
 have dis:Disjoint E C:=Zd λ U h y=>by have:=be U h;have:=bc U y;omega
 rw[An,cj dis.symm];refine(aa e0 (show(∑U∈C,(Bv w F S U E+Bv w F S U C/2))<=2*m*(Y*L) from ?_)).trans_eq (ir _);refine lt (b:=(∑U∈C,Tg w F U)*(Y*L)) ?_ (aW ((Bm wc a.nn).trans j) (ak y0 t0));rw[WS];refine aE λ U v=>?_;have uc:=bc U v;have us:=i (cF _ v);have zp:=a.nn;have d0:0<=d c:=nz _;let B:=Y*Tg w F U;have b1:0<=B:=ak y0 (ak (p.nn _) (p0 ..));have two (T:Lf n)(s:T⊆S)(h:∀W∈T,#W≠b∧#(W∩U)<=2):
  2*Bv w F S U T<=B*bill w F (aI U) T:=by
  refine(p.row us s (by norm_num) lf (Or.inr ⟨by omega,?_⟩)).trans
   (bj (ao (fV ..) λ W _ _=>Ci p.nn ..) b1)
  intro W m;have k:=aC (Bk F U W).2.2;rw[aI,aP] at k;exact⟨(h W m).1,(k.trans (cH 2 (h W m).2)).trans (by decide)⟩
 have he:=two E (fK.trans i) λ W m=>by
  have:=be W m;exact⟨by omega,(aC aN).trans_eq this⟩
 have e:=Bj te wb E (Subset.refl _) U F;rw[uc] at e;let r:=λ W:K n=>#(W∩U)<=2;have cs:C⊆S:=gP.trans i;have le:=(two (C.filter r) ((aJ ..).trans cs) λ W m=>
  ⟨by have:=bc W (jb m).1;omega,(jb m).2⟩).trans
   (bj (Bi g uc zp (Subset.refl C) wc) b1)
 let T:=C.filter λ W=>¬r W;have sub:T⊆C:=aJ ..;have z:=Af (j:=3) g (U:=U) (by omega) (by omega:b<=c+1) (by omega:c<=b)
  (by decide) (by decide:0<=1) lf (by omega) a y ((fV U T).trans sub)
  (λ W i=>wc W (sub (jg i).2)) (by
   intro W w _;obtain⟨ne,k⟩:=jg w;have l:=jb k |>.2;have q:=bc W (sub k);unfold r at l;refine⟨by omega,jI λ h=>ne ?_⟩
   exact aL (Zu (aL
    aN (by omega))) (by omega))
 rw[show(-9967:Real)-4000=-13967 by norm_num] at z
 have zw:=p.row us (sub.trans cs) lf (by norm_num) (Or.inl rfl)
 rw[Wc] at zw;have ww:=zw.trans (bj z b1);have Zc:=bj (aW l (show 0<=d c*(d c/d n) by unfold d;positivity)) b1
 have ne:=bj (e.trans (aW de d0)) b1;have rr:Bv w F S U C=Bv w F S U (C.filter r)+Bv w F S U T:=
  (gi ..).symm
 simp only[F,B,Y,L,d'] at *;linarith only[rr,ww,le,he,ne,Zc]
lemma Bh(g:Rg n b x)(hx:x<=996/1000)(l:(n:Real)-#R<=2*aV n*nu n b)
 (h:Bd n m 10000)(p:0<=t)(w:q=m/nu #R (b-1))(u:t<=2*f/d n)(j:f<=(n:Real)*d (b-1)):
 let z:=1-exp (-(2*q))
 Bd n (q*nu n b) 3∧0<=q∧Bd n t (-9995)∧Bd n z (-5000)∧
 Bd n (z*nu n (b-1)) 10001∧z*nu #R (b-1)<=2*m∧
 z*nu n (b-1)<=2*m+sc n 9982∧z<=2*q:=by
 intro z;obtain⟨eq,a,r⟩:=Bq (R:=R) g hx l h w;have nn:=Be g;have nt:=(Bo g).2;have gX:=Bp g hx;have t0:Bd n t (-9995):=by
  refine((((Z2 g).mul (nn.mul (Bb g (cJ b 1)))).mul nt).to (by norm_num)).sub p ?_
  rw[<-hJ,XQ];exact u.trans (qY (bj j (by norm_num)) (nz _))
 have zp:0<=z:=ZH (ZL (by linarith[r.nn]))
 have ze:z<=2*q:=by unfold z;linarith only[fg (-(2*q))]
 obtain⟨p8,v,y,s⟩:=Wx g hx l;have de:z*nu #R (b-1)<=2*m:=by linarith only[aW ze v.le,eq]
 have d:=bj y zp;have me:z*nu n (b-1)<=4*m:=by linarith only[d,de]
 have c:=((cn g (by norm_num) (by norm_num:(4:Real)<=100000)).mul h).sub (ak zp p8.le) me
 refine⟨a,r.nn,t0,(((Z2 g).mul r).sub zp ze).to (by norm_num),c.to (by norm_num),de,?_,ze⟩
 have b':Bd n (aV n) 10:=by convert Aj g 10 using 1;norm_num[aV,bE,sc]
 have i:=(((cn g (by norm_num) (by norm_num:(12:Real)<=100000)).mul b'.sq).mul gX).to (u:=9982) (by norm_num)
 have k:=h.ub;rw[scN] at k;apply eG _ (show(0:Real)<n by linarith[nn.np])
 linarith only[bj s zp,aW de nn.nn,aW i.ub nn.nn,aW (me.trans (bj k (by norm_num)))
  (show 0<=aV n^2*nu n b from ak (bH _) gX.nn)]
set_option maxHeartbeats 8000000 in
lemma outstanding_holds: sO:=by
 filter_upwards with n;intro b x g k H _ _ hx j r th c m V f q h _ i hi i' hi' _ _;let P:=i.2∪i'.2;let A:=H∪P;let F:=aA A;let J:=bigJ c i.2 i'.2;let R:=cC H
 let D:=(↑(#H-j:Nat)*(b:Real));let δ:=sc n (-9990);have big:=B0 g;have hc:5<=c:=by unfold c;omega
 have hb:c+1=b:=by unfold c;omega
 have gn:=Be g;have hn:0<n:=by exact_mod_cast (show(0:Real)<n by linarith[gn.np])
 have a:=th.2.2.1.1;have u:=By hn (by omega) a hi
 have v:=By hn (by omega) a hi'
 obtain⟨S,s,y,o,sd,su⟩:=Bx u v (by omega)
 have sa:S⊆A:=s.trans gP;have deg:=Bz a u v;have hd:Gd A (1102*b):=λ v=>(kk (aC (Cm A v))).trans (deg v);have dδ:=Aj g (-9990);have mb:Bd n m 10000:=gn.sub (nz _) u.mass.1;obtain⟨ls,ln⟩:=Cf g hx a;obtain⟨eq,qμ,qb⟩:=Bq (R:=R) g hx ls mb (show q=m/V from rfl);obtain⟨db,qd⟩:=Cg g hx th qμ qb.nn;obtain⟨np,ni⟩:=Bo g;have vp U (r:U∈Aw A S):#U=b∧p F U=1/Lw c∧#(aI U∩F)=c.choose 2:=by
  obtain⟨W,v,l⟩:=Za r;obtain⟨x,m,rfl⟩:=ji l;have d:=Ap (sa v) (jc (y v)).2 m;exact⟨d.1.trans hb,d.2⟩
 have pp:=(show 0<cS 5 2 by decide).trans_le (cH 2 hc)
 have dis:Disjoint (few A univ b 0) (Aw A S):=by
  apply Zd;intro U v t;have l:=(jb v).2;rw[(vp U t).2.2] at l;omega
 refine⟨few A univ b 0∪Aw A S,?_,few A R c 1∪S,mN (aJ _ _) y,?_,?_,?_⟩
 ·intro W w
  have z:#W=b∧#(aI W∩F)<=c.choose 2:=by
   rcases je w with l|l
   ·exact⟨(jc (jb l).1).2,(jb l).2.trans pp.le⟩
   exact⟨(vp W l).1,(vp W l).2.2.le⟩
  refine ka ⟨kc ⟨bT _,z.1⟩,λ r=>?_⟩;have p:aI W⊆F:=gQ _ (dG _ r);have l:=z.2;rw[Zv p,aI,aP,z.1,<-hb,cS,jT,show 1+1=2 by rfl] at l;omega
 ·obtain⟨l,p,z⟩:=Bn (R:=(univ:K n)) g (by rw[bB];omega)
  have r:=(Cb hd (by positivity) (le_refl b) l z dδ.nn).1
  have w:=Sz A univ b 0 (by decide) p
  simp only[bB,gE,eL,hO,XQ,ir] at w r;have e:nu n b<=(∑i∈few A univ b 0,ThinCalc.p F i)+1/100000:=by
   have h:=((Bp g hx).mul dδ).sm g (by norm_num)
   unfold nu at h;have t:=aW r (cE b).le;simp only[F,few,cx] at *;linarith only[w,h,t]
  obtain⟨w,t,_⟩:=As g y sa o deg;rw[kX dis,w];have sb:=(mb.mul (Z2 g)).sub
   (a':=(#S:Real)) (nz _) (by rw[cY];exact su)
  have g1:=((db.mul gn).mul (Ak g)).sm g (by norm_num)
  have g2:=((sb.mul (((Dg g).sub (a':=1102) (by norm_num)
   (by linarith[Ba g])).mul (Dg g).sq)).mul (Ak g)).sm g (by norm_num)
  have r:(2*m-2*J)*n<=#(Aw A S)+#S*(1102*(b:Real)^2)+2*D*n:=by
   change 2*m-J<=(#S:Real)+2*D at sd;linarith only[aW sd gn.nn,t,ak (show 0<=J from nz _) gn.nn]
  have rr:=aW r (Ak g).nn;change _<=_+(#(Aw A S):Real)*(1/Lw c)+_;simp only[c,D] at *;simp only[es] at *;linarith only[e,g1,g2,rr]
 ·obtain⟨l,p,z⟩:=Bn (R:=R) g ln
  have r:=(Cb hd (by positivity) (show c<=b by omega) l z dδ.nn).2
  have w:=Sz A R c 1 (by decide) p
  have h:V*(1+d c*(hit A R/d #R))<=(∑i∈few A R c 1,ThinCalc.p F i)+V*δ^2*(1+d c):=by
   simp only[no,Wc] at w;refine w.trans (aa lf ((aW r (ak (cE c).le
    (show 0<=1+d c by unfold d;positivity))).trans_eq ?_))
   unfold V nu R cx δ;ring
  have dc:=Bb g (show c<=b by omega)
  obtain⟨el,ez,eu⟩:=Cc u v H;have fb:=(gn.mul dc).sub (a':=f) ((nz _).trans_eq u.tot) u.mass.2;have xb:=((Z2 g).mul fb).sub ez eu;rw[Ce hc sa y];have sm:d #R<=d n:=kk (cH _ (by simpa using gA R))
  refine Bc (E:=(b:Real)^2) np p sm (by unfold nu;positivity) eq qb.nn (oY ..) dc.nn h el ez db.nn
   (nz _) sd su ?_ ?_ ?_ ?_ qd ((qb.sq.mul mb).sm g (by norm_num))
  ·exact((mb.mul dδ.sq).mul (Dg g).sq).sm g (by norm_num)
  ·rw[d,cG]
   have:(c:Real)+1=b:=by exact_mod_cast hb
   nlinarith
  ·exact((((qb.mul mb).mul dc).mul xb).mul ni).sm g (by norm_num)
  exact(((mb.mul dc.sq).mul db).mul ni).sm g (by norm_num)
 have v0:0<V:=(Wx g hx ls).2.1;obtain⟨hs,q0⟩:=oF (c:=c) (by unfold c;omega) r v0.le (Or.inl rfl) n
 have he:-h<=2*f/d n:=by
  unfold h;rw[<-neg_div];exact qY (by linarith only[ak (ak q0 v0.le) (show 0<=d c from nz _)]) (nz _)
 have hp:=ZD hs;have k:=y;let w:=LF (n:=n) b h q 2;let T:=(few A univ b 0∪Aw A S)∪(few A R c 1∪S)∪aI univ;let z:=1-exp (-(2*q));let α:=1-exp (2*h);let l:=sc n (-9964);let e:=sc n (-3000);let y:=1+10*e;let E:=aI (univ:K n);let C:=few A R c 0;let G:=few A R c 1;let L:=G\C;let X:=few A univ b 0;let V:=Aw A S;let T1:=E∪C;let T2:=T1∪L;let T3:=T2∪X;let T4:=T3∪V;have te:T=T4∪S:=by
  have j:C⊆G:=Ck ..;change X∪V∪(G∪S)∪E=E∪C∪(G\C)∪X∪V∪S;ext U;have:U∈C->U∈G:=λ u=>j u;simp only[bF,ag];tauto
 change LB (up w F T) T<=_;rw[te];have μ:=Bp g hx;obtain⟨qμ,qp,h0,z0,z1,z2,z3,z4⟩:=Bh (R:=R) g hx ls mb hp (show q=m/nu #R c from rfl) he u.mass.2;change Bd n z (-5000) at z0;have zp:=z0.nn;have ap:0<=α:=ZH (ZL (by linarith))
 have at':α<=2*(-h):=by unfold α;linarith only[fg (2*h)]
 have ab:=((Z2 g).mul h0).sub ap at';have we U (r:U∈E):w U=α:=by
  simp[w,LF,(jc r).2,show 2≠b by omega,α]
 have wc U (r:U∈G):w U=z:=by
  simp[w,LF,(jc (jb r).1).2,show c≠b by omega,show c≠2 by omega,z]
 have wb U (r:U∈X):w U=1:=by simp[w,LF,(jc (jb r).1).2]
 have wp U:0<=w U:=by unfold w LF;split;exact zo;split;exact ap;exact zp
 have wu U:w U<=1:=by unfold w LF;split;exact lf;split<;>linarith[iB (2*h),iB (-(2*q))]
 have ep:=Aj g (-3000);have lp:=Aj g (-9964);have yp:0<=y:=by unfold y e sc;positivity
 have sb U (r:U∈T2):#U<b∧Ah A U:=by
  have rg U (r:U∈G):#U<b∧Ah A U:=
   ⟨by rw[(jc (jb r).1).2];omega,(jb r).2⟩
  rcases je r with y|y
  ·rcases je y with y|y
   ·have m:#U=2:=(jc y).2
    exact⟨by omega,(aC aN).trans (by rw[aI,aP,m];decide)⟩
   exact rg _ (Ck A R c y)
  exact rg _ (ja y).1
 have ex U (r:U∈T4):#U<=b∧(Ah A U∨U∈V):=by
  rcases je r with t|t
  ·rcases je t with m|m
   ·exact⟨(sb U m).1.le,Or.inl (sb U m).2⟩
   exact⟨(jc (jb m).1).2.le,Or.inl
    ((jb m).2.trans (by decide))⟩
  exact⟨(vp U t).1.le,Or.inr t⟩
 have r6 U (i:#U<=b):bill w F (aI U) (T2.erase U)<=
  2*sc n (-9967)+(if #U=b then b*z else 0):=by
  have q:T2=E∪G:=by
   change E∪C∪(G\C)=_;ext Z;have j:Z∈C->Z∈G:=λ m=>Ck A R c m;simp only[bF,ag];tauto
  rw[q];refine(Cj wp ..).trans ?_;have d:=Bj ap we _ (fV U E) U F;have d':=d.trans ((ab.mul (Bb g i)).to (u:=-9967) (by norm_num)).ub
  have k:=Ad g i (Subset.refl G) wc (z0.to (by norm_num)) z1
  change bill w F (aI U) (G.erase U)<=_ at k;linarith only[d',k]
 have r1:1000*sc n (-9967)<=l:=(Aj g (-9967)).rel g (by norm_num)
 have r2:1000*(b*z)<=e:=((Dg g).mul z0).rel g (by norm_num)
 have r3:1000*l<=sc n (-4500):=lp.rel g (by norm_num)
 have r4:1000*sc n (-4500)<=e:=(Aj g _).rel g (by norm_num)
 have r5:1000*sc n (-4800)<=sc n (-4500):=(Aj g _).rel g (by norm_num)
 have pos:=(Aj g (-9967)).nn;have r7 U (i:#U<=b):bill w F (aI U) (T3.erase U)<=b*z+l:=by
  have t:Bd n (1*nu n b) 10001:=by rw[Wc];exact μ.to (by norm_num)
  have p:=Af (U:=U) (j:=2) (t:=0) g i (by omega:b<=b+1) lf
   (by decide) (by decide:0<=1) (by norm_num) (λ _=>rfl)
   (show Bd n 1 (-0) by simpa[sc0] using Aj g 0) t (fV U X)
   (λ _ m=>wb _ (jg m).2) (by
    intro W l y;obtain⟨ne,o⟩:=jg l;have k:#W=b:=(jc (jb o).1).2;refine⟨Cl y,jI λ h=>ne ?_⟩;exact aL (Zu (aL
     aN (by omega))) (by omega))
  rw[N6] at p;refine(Cj wp ..).trans ?_;have j:=r6 U i;change bill w F (aI U) (X.erase U)<=_ at p;split at j<;>linarith only[r1,j,p,pos,ak (nz b) zp]
 have r8 U (i:U∈T4):bill w F (aI U) (T4.erase U)<=sc n (-4500):=by
  obtain⟨t,l⟩:=ex U i;have j:=Aq g u v s sa k o l t wu;refine(Cj wp ..).trans ?_;have w':1000*(b*z)<=sc n (-4500):=((Dg g).mul z0).rel g (by norm_num)
  change bill w F (aI U) (V.erase U)<=_ at j;linarith only[j,r3,r5,r7 U t,w',(Aj g (-4500)).nn]
 have seed U (i:U∈S):LA F U=∅:=Zx (gQ _ (sa i));have sz U (i:U∈S):bill w F (aI U) ((T4∪S).erase U)<=0:=by
  refine WV λ W _=>?_;simp[Ai,Az,seed U i]
 have wz U (i:#U≠b):1000*w U<=e:=by
  unfold w LF;rw[bA i]
  split
  ·exact ab.rel g (by norm_num)
  exact z0.rel g (by norm_num)
 have z0':0<=e:=ep.nn;have r:Ac w F (T4∪S) b e:=by
  refine⟨wp,z0',by linarith only[ep.sm g (by norm_num),show e=sc n (-3000) from rfl],?_,?_⟩
  ·intro U i
   by_cases h:#U=b
   ·rcases je i with t|t
    ·rcases je t with t|t
     ·rcases je t with j|j
      ·exact((sb U j).1.ne h).elim
      rw[Ax j (wb U j),Wc];refine(p7 g hx).1.trans ?_;exact((Dg g).mul (show Bd n (bE n (-997/1000)) (-9970) by
       convert Aj g (-9970) using 1;norm_num[bE,sc])).to (u:=-3000) (by norm_num) |>.ub
     rw[Tg,(vp U t).2.1,show w U=1 by simp[w,LF,h],Wc]
     exact((Ak g).to (by norm_num)).ub
    have:=(jc (k t)).2;omega
   exact(eT (wp U) (show ThinCalc.p F U<=1 from
    YR zo (po (by norm_num)))).trans (by linarith only[wz U h,z0'])
  intro U i;have ext':bill w F (aI U) ((T4∪S).erase U)<=sc n (-4500):=by
   rcases je i with m|m
   ·refine(Cj wp ..).trans ((aa (r8 U m) (show bill w F (aI U) (S.erase U)<=0 from
     WV λ W l=>by simp[Ai,Az,seed W (jg l).2])).trans_eq (hO _))
   exact(sz U m).trans (Aj g _).nn
  have j:LD w F (aI U) U<=w U:=by
   rw[LD];split
   ·exact wp U
   exact eT (wp _) (YR zo (po (by norm_num)))
  unfold bill at ext' ⊢;rw[<-Yn _ _ i];split
  ·linarith only[wu U,j,ext',r4,z0']
  next h=>linarith only[wz U h,j,ext',r4,z0']
 have s4:T4⊆T4∪S:=fK;have s3:T3⊆T4∪S:=fK.trans s4;have s2:T2⊆T4∪S:=fK.trans s3;have s1:T1⊆T4∪S:=fK.trans s2;have p8:=Bl g hb r we (λ U i=>wc U (Ck A R c i)) s1 (z0.to (by norm_num))
  z1 hp at' ap mb.nn z2 z3
 have p1:=Ao (T:=T1) (t:=y*l) (r.nnK (show L⊆_ from gP.trans s2)) (by
  intro U i;refine r.simple (s2 (cF _ i)) s2 ?_;have d:=(sb U (cF _ i)).1;have t:=r6 U d.le;rw[bA d.ne] at t;linarith only[r1,pos,t]) (ak yp lp.nn) wp
 have p2:=Ao (T:=T2) (t:=y*(b*(2*q)+l)) (r.nnK (show X⊆_ from gP.trans s3))
  (λ U i=>r.simple (s3 (cF _ i)) s3 ((r7 U (ex U
   (dG _ (cF _ i))).1).trans (aa (bj z4 (nz _)) lf)))
  (ak yp (dX (by positivity) lp.nn)) wp
 have p3:=Ao (T:=T3) (t:=y*sc n (-4500)) (r.nnK (show V⊆_ from gP.trans s4))
  (λ U i=>r.simple (s4 (cF _ i)) s4 (r8 U (cF _ i)))
  (ak yp (Aj g _).nn) wp
 have p4:=Ao (T:=T4) (t:=y*0) (r.nnK (show S⊆_ from gP))
  (λ U i=>r.simple (cF _ i) (Subset.refl _) (sz U i)) (by simp) wp
 have v1:(∑U∈L,Tg w F U)<=sc n 15:=by
  have s:L⊆d8 A R c 1:=by
   intro U v;obtain⟨u,k⟩:=ja v;have l:=(jb u).1;exact kb ⟨l,by_contra λ r=>k (kb ⟨l,by omega⟩)⟩
  obtain⟨l,_,zz⟩:=Bn g ln;have t:=(Cb hd (by positivity) (show c<=b by omega) l zz (Aj g _).nn).1
  refine lt (b:=∑_∈L,2*(1-exp (-(2*q)))*cx c) (aE λ U u=>
   Ay (ja u).1 lf (wc U (ja u).1) zp) ?_
  rw[qS,aD];have z':=(kk (aC s)).trans t;have l':=aW z' (ak (ak Hd1 zp) (cE c).le);have mn':=aW z2 (Aj g (-9990)).nn;have y':=(((cn g (by norm_num) (by norm_num:(4:Real)<=100000)).mul mb).mul
   (Aj g (-9990))).to (u:=15) (by norm_num)
  simp only[z,nu,cx,c] at l' mn' ⊢;linarith only[l',mn',y'.ub]
 have v2:=(Bm wb zo);rw[bB,Wc] at v2;have v3:(∑U∈V,Tg w F U)<=sc n 4:=by
  have j:#V<=#S*n:=(As g k sa o deg).2.2;have u:=(mb.mul (Z2 g)).sub
   (nz #S) (by rw[cY];exact su)
  rw[aX rfl (g:=λ _=>1/Lw c) (λ U h=>by
   rw[Tg,(vp U h).2.1,show w U=1 by simp[w,LF,(vp U h).1],Wc]),qS,aD]
  exact((((u.mul gn).sub (a':=(#V:Real)) (nz _) (by exact_mod_cast j)).mul
   (Ak g)).to (by norm_num)).ub
 have i1:=aW v1 (ak yp lp.nn);have i2:=aW v2 (ak yp (dX (show 0<=(b:Real)*(2*q) by positivity) lp.nn))
 have i3:=aW v3 (ak yp (Aj g (-4500)).nn);have o:=Bw g hx mb qμ h0 (Bb g (show c<=b by omega))
 simp only[T1,T2,T3,T4,E,X,V,L,C,G,y,e,l,c,F] at p8 p1 p2 p3 p4 o i1 i2 i3 ⊢;linarith only[p8,p1,p2,p3,p4,o,i1,i2,i3]
end
lemma sums_holds: KJ:=by
 filter_upwards[u9 sumsSingleRows_holds,H2 outstanding_holds] with n hs hp;intro b x h k H a e u j r t
 exact⟨hs b x h k H a e u j r t,hp b x h k H a e u j r t⟩
end ThinCalc
open ThinCalc
lemma neededThin_holds: neededThin:=xd sums_holds
end
end OMA.S_erdos_1156.PlantCalc
end

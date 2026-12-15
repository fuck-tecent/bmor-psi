import Conjectures.Erdos.P1156.Location

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace P1156NamesTrials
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
end P1156NamesTrials

section
open OMA.S_erdos_1156 renaming Fam->Mo
open Finset renaming mem_filter->ac,mem_sdiff->ag,mem_powersetCard->ah,sum_le_sum_of_subset_of_nonneg->ao,card_le_card->aC,sum_le_sum->aE,sum_add_distrib->aH,filter_subset->aJ,eq_of_subset_of_card_le->aL,inter_subset_left->aN,sdiff_subset->aO,card_powersetCard->aP,disjoint_iff_inter_eq_empty->aQ,mem_inter->aR,sum_congr->aX,disjoint_left->bg,sum_filter->bv,card_fin->bB,sum_sub_distrib->bC,powersetCard_mono->bD,mem_union->bF,mem_image->bG,mem_biUnion->bN,card_sdiff_add_card_inter->bO,subset_univ->bT,union_biUnion->bX,sdiff_eq_self_of_disjoint->cj,card_union_add_card_inter->cA,not_disjoint_iff->cD,mem_union_right->cF,inter_subset_right->cO,card_union_of_disjoint->cQ,inter_comm->cU,card_pos->cZ,sdiff_subset_sdiff->dk,mem_union_left->dG,induction_on->dH,singleton_subset_iff->dJ,card_union_le->dK,ext_iff->dO,card_insert_of_notMem->dR,sum_subset->dT,card_sdiff_of_subset->dV,card_empty->dY,mem_singleton->eg,card_biUnion_le->ek,card_erase_of_mem->eB,sdiff_eq_empty_iff_subset->eE,filter_mem_eq_inter->eH,not_disjoint_iff_nonempty_inter->eM,disjoint_union_right->eQ,inter_subset_inter->eR,mem_erase->eW,card_image_of_injOn->eY,mem_Icc->fo,subset_insert->fC,sum_comm->fE,inter_eq_right->fJ,subset_union_left->fK,sum_union_inter->fP,erase_subset->fV,sum_filter_add_sum_filter_not->gi,card_singleton->gj,mem_powerset->gw,card_eq_zero->gx,card_le_univ->gA,single_le_sum->gD,sum_eq_zero->gF,mem_product->gJ,subset_inter_iff->gK,mem_insert->gM,subset_union_right->gP,subset_biUnion_of_mem->gQ,not_nonempty_iff_eq_empty->gT,sum_image->gV,sum_fiberwise_of_maps_to->hH,mem_univ->hR,mem_image_of_mem->hS,sum_sdiff->io,card_biUnion->iC,insert_subset->iH,sum_eq_single_of_mem->iO,card_le_one->iQ,card_product->iT,card_image_le->iX,mem_insert_self->iZ,sum_neg_distrib->jn,mem_singleton_self->jy,subset_iff->jB,card_filter_le->jG,card_filter_add_card_filter_not->jJ,sdiff_union_of_subset->jL,sum_boole->jM,filter_subset_filter->jS,empty_subset->kq,insert_erase->kv,mem_range->ky,prod_const->kB,sdiff_sdiff_eq_self->kE,card_sdiff->kH,eq_empty_of_forall_notMem->kK,mem_insert_of_mem->kM,card_univ->kT,sum_union->kX,card_pair->kZ,card_le_card_of_injOn->lI,sum_div->lS,prod_pow_eq_pow_sum->lU,sum_pos->mh,notMem_erase->mE,union_subset->mN,card->mP
open Fintype renaming card->iE,card_fin->kW
open List renaming mem_append->aF,mem_filter->aK,mem_toFinset->bx,mem_map->ck,mem_cons_of_mem->cB,filter_append->dB,sum_toFinset->dL,mem_cons_self->dP,cons_append->fA,mem_append_left->gq,map_cons->gH,sum_cons->gI,sum_nonneg->gW,nodup_append->hE,mem_of_mem_erase->iI,filter_filter->jz,nil_append->jY,map_map->kx,prod_toFinset->kG,append_assoc->kO,filter_true->lh,sum_eq_zero->li,nodup_cons->lH,mem_append_right->lJ,erase_cons_tail->lO,map_congr_left->lV,filter_eq_self->lW,filter_cons->mO,map_append->mV,sum_append->mW,mem_cons->nD,map->nO
open Nat renaming cast_le->aB,cast_choose_two->cG,choose_le_choose->cH,sub_le->cJ,choose->cS,cast_add->dI,mul_le_mul_left->eI,cast_pos->eJ,choose_le_pow->fd,cast_sum->fu,choose_pos->fF,eq_zero_of_not_pos->fN,choose_succ_right_eq->fX,choose_succ_succ->fZ,pow_le_pow_left->gv,cast_zero->gE,cast_sub->gX,choose_mul->hZ,mul_le_mul->ig,choose_eq_zero_of_lt->iW,pos_of_ne_zero->jA,factorial_mul_descFactorial->jK,choose_one_right->jT,choose_symm->jV,pow_sub_le_descFactorial->jW,add_le_add_left->jZ,cast_one->kj,cast_mul->ku,add_sub_cancel->kA,add_le_add->kD,add_sub_of_le->kN,descFactorial_le_pow->kQ,factorial->kR,card_Icc->lq,le_mul_of_pos_left->lD,zero_le->lK,mul_le_mul_right->lM,pow_le_pow_right->lN,card_Ico->mC,lt_succ_of_le->mJ,le_of_lt_succ->mL,le_succ->mQ,one_le_cast->mR,cast_succ->nB,sub_self->nG
open OMA.S_erdos_1156 renaming inside->aA,Block->aG,pairs->aI,tiny->aV,mulR->aW,free->aY,mulL->bj,RangeOK->bs,nuSize->bw,powN->bE,theta->bS,coin->cx,leftV->cC,coinPos->cE,fair->cI,inside_sub->cR,tiny_pow->cW,denseTrial->dA,edgesIn->dD,fibers->dE,shapes->dF,largeScale->dN,Ipair->dS,localTheta->dU,family->dW,condWt->eo,disj->ev,countIn->ey,ordinary->eF,cancelR->eG,Graph->eN,unionV->fz,Profile->fB,Thick->fQ,roundBounds->fR,coinEq->fS,powR->fT,cancelL->gs,proper->gB,proper_iff->gO,admissS->gR,Item->gS,universeB->gU,tests->gY,frac->iy,exceptional->iA,partWeight->iF,admB->iU,expInc->jv,star->jN,penalty->jQ,packs->jR,indep->jU,powL->kI,bins->kJ,Base->kU,component->kY,L40_s3->lL,normalizer->lY,tokens->lZ,Thin->mI,bias->ny,linked->nA,available->nF,Params->nH,Stats->nK,capOK->nN
open Real renaming log_le_sub_one_of_pos->cX,log_rpow->eX,add_one_le_exp->fg,log_mul->fj,log_le_log_iff->fD,rpow_natCast->fH,log_two_gt_d9->gG,log_le_log->gL,log_two_lt_d9->hI,log_pow->hL,rpow_add->hN,exp_pos->iB,exp_le_one_iff->jH,rpow_pos_of_pos->jX,log_div->ko,rpow_neg->kz,log_nonneg->lA,exp_add->lB,log_inv->lF,exp_sum->my,rpow_def_of_pos->mU,log_one->mY,exp_neg->nh,log_exp->nj,one_le_exp_iff->nx,exp_zero->nL
open Set renaming InjOn->gr,MapsTo->lX,Icc->nJ
open P1156NamesTrials (ak aD aM aT aZ bk bA bH bI bJ bV bW bZ cr cK cY du dC dQ dX dZ ei ej es eD eK eL eO eS eT eV eZ fy fG fI fO fU fW fY gy gC gN gZ hJ hO ik ir ix iG iJ iK iL iV jq jC jD jE jF jI jO jP kF kL kP kV lC lE lG lQ mA mB mG mH mM mX nr nI)
open Finset renaming sum_const->M3,mul_sum->M4,sum_mul->M5,sum_nonneg->M6,mem_Icc->M7
open P1156NamesTrials (M9 N1 N2 N3 N4 N5 N6 N7 N8 N9 O1 O2 O3)
open OMA.S_erdos_1156 renaming castNN->O4,clean->O5
namespace OMA.S_erdos_1156.PlantCalc
open Real Finset Filter Classical
noncomputable section
open OMA.S_erdos_1156 renaming Fam->Lf,regular->Ll,tailB->Ln,matchings->Lr,sparseTrial->Lu,pwr->Lw
section
alias⟨ja,ka⟩:=Finset.mem_sdiff
alias⟨jb,kb⟩:=mem_filter
alias⟨jc,kc⟩:=mem_powersetCard
alias⟨jd,kd⟩:=mem_inter
alias⟨je,ke⟩:=mem_union
alias⟨jf,kf⟩:=mem_insert
alias⟨jg,kg⟩:=mem_erase
alias⟨ji,ki⟩:=mem_image
alias lt:=le_trans
alias pm:=powersetCard_mono
alias aa:=add_le_add
alias qS:=sum_const
alias po:=one_le_pow₀
alias zo:=zero_le_one
alias qY:=div_le_div_of_nonneg_right
alias no:=Nat.cast_one
alias ss:=sdiff_subset
alias lf:=le_rfl
alias⟨Za,Zb⟩:=mem_biUnion
alias⟨Zc,Zd⟩:=disjoint_left
alias⟨Ze,Zf⟩:=card_pos
alias⟨_,Zh⟩:=Nat.cast_le
alias⟨Zi,Zj⟩:=Nat.cast_pos
alias⟨Zk,_⟩:=disjoint_iff_inter_eq_empty
alias⟨Zm,_⟩:=mem_powerset
alias⟨_,Zp⟩:=mem_product
alias⟨Zq,_⟩:=card_eq_zero
alias⟨Zs,_⟩:=card_eq_two
alias⟨Zu,Zv⟩:=inter_eq_left
alias⟨Zw,Zx⟩:=sdiff_eq_empty_iff_subset
alias⟨_,Zz⟩:=singleton_subset_iff
alias⟨ZA,ZB⟩:=not_disjoint_iff
alias⟨_,ZD⟩:=neg_nonneg
alias⟨_,ZF⟩:=neg_nonpos
alias⟨_,ZH⟩:=sub_nonneg
alias⟨_,ZJ⟩:=sub_pos
alias⟨_,ZL⟩:=exp_le_one_iff
alias⟨_,ZN⟩:=inter_eq_right
alias⟨_,ZP⟩:=union_eq_left
alias⟨ZQ,_⟩:=insert_subset_iff
alias ZS:=L40_s6
alias Yd:=Nat.eq_zero_of_le_zero
alias Yh:=Nat.sub_add_cancel
alias Yi:=Subset.antisymm
alias Yk:=add_neg_cancel
alias Yn:=add_sum_erase
alias Yp:=and_iff_right_iff_imp
alias YA:=card_image_of_injective
alias YB:=card_insert_le
alias YF:=card_le_card_sdiff_add_card
alias YJ:=card_range
alias YN:=castNN
alias YQ:=div_le_div_of_nonneg_left
alias YR:=div_le_self
alias YU:=div_nonneg
alias YV:=div_nonpos_of_nonpos_of_nonneg
alias Xb:=exp_log
alias Xl:=inter_union_distrib_left
alias Xo:=le_mul_of_one_le_left
alias Xr:=le_of_not_gt
alias Xv:=log_le_self
alias XB:=max_eq_left
alias XE:=mem_of_mem_erase
alias XP:=mul_nonpos_of_nonneg_of_nonpos
alias XQ:=mul_one
alias XV:=mul_sum
alias XX:=neg_add_cancel
alias XZ:=one_add_mul_le_pow
alias Wc:=one_mul
alias Wi:=prod_insert
alias Wj:=Finset.prod_le_prod₀
alias Wk:=prod_nonneg
alias Wl:=proper_union
alias Wo:=rpow_add_one
alias Wp:=rpow_le_rpow_of_exponent_le
alias Ws:=rpow_one
alias Wx:=sparseNu
alias Wz:=sub_eq_add_neg
alias WA:=sub_le_iff_le_add
alias WH:=subset_inter
alias WM:=sum_empty
alias WR:=sum_insert
alias WS:=sum_mul
alias WU:=sum_nonneg
alias WV:=sum_nonpos
alias Vb:=union_empty
alias Vc:=union_right_comm
alias Ve:=union_subset_union
alias Vg:=zero_div
alias Vh:=zero_lt_one
alias He3:=abs_le
alias He4:=exp_le_exp
alias He5:=one_le_rpow
lemma Hd0:(0:Real)<2:=by norm_num
lemma Hd1:(0:Real)<=2:=by norm_num
lemma Hd2:(1:Real)<=2:=by norm_num
lemma Hd3:(0:Real)<=10:=by norm_num
lemma Hd4:(0:Real)<=100000000:=by norm_num
lemma Hd5:(0:Real)<=10000000:=by norm_num
lemma Hd6:(0:Real)<=4:=by norm_num
lemma Hd7:(0:Real)<=8:=by norm_num
lemma Hd8:0<=log 2:=by linarith[gG]
variable {n b k j M K c t:Nat}{H P:Lf n}{x:Real}{r:fB}
def mg (b:Nat)(H P:Mo n)(X:eN n->Real) :=
 av (dE b H) (gated P λ G=>exp (X G))
def d5 (b:Nat)(H P:Mo n) :=
 ∀ U∈gY b H,¬ aI U⊆aA (H∪P)
lemma oN(hf:(dE b H).Nonempty)(P:Lf n):
 d5 b H P↔∃G∈dE b H,gB G P:=by
 constructor
 ·intro t
  obtain⟨G,g⟩:=realize _ (cR (H∪P));obtain⟨h,p⟩:=(Wl ..).mp ((gO ..).mpr g.symm.subset);obtain⟨L,l⟩:=hf;have y:dW b L=H:=(jb l).2;refine⟨G,kb ⟨hR _,Yi ?_ ?_⟩,p⟩
  ·intro U i
   obtain⟨_,s,e⟩:=jb i;by_contra a;apply t U (ka ⟨kc ⟨bT _,s⟩,a⟩);rw[<-g];intro V j;have r:=(jc j).1;exact kb ⟨pm (bT _) j,λ _ u _ v=>e _ (r u) _ (r v)⟩
  intro U i;exact kb ⟨hR _,(jb (y.symm ▸ i:U∈dW b L)).2.1,h U i⟩
 rintro⟨G,g,p⟩ U u m;have y:dW b G=H:=(jb g).2;have h:gB G H:=by rw[<-y];exact λ _ i=>(jb i).2.2
 have s:=m.trans ((gO ..).mp ((Wl ..).mpr ⟨h,p⟩));have a:gB G {U}:=(gO ..).mpr (by simpa[aA] using s)
 obtain⟨v,f⟩:=ja u;apply f;rw[<-y];exact kb ⟨hR _,(jc v).2,a U (by simp)⟩
lemma tC {R : aG n} (h:bs n b x)(hf:(dE b H).Nonempty)
 (p:P∈dF R K (b-1) r)(a:gR H P∨iU b H P):
 d5 b H P:=by
 have k:=(bw h).2.1;simp only[dF,kJ,ac] at p;intro U i s;have z:d5 b H ∅:=(oN hf _).mpr (by
  obtain⟨G,g⟩:=hf;exact⟨G,g,by simp[gB]⟩)
 have u:=z U i;rw[Vb] at u;obtain⟨e,v,y⟩:=not_subset.mp u;rw[aA,bX] at s;obtain⟨V,m,rV⟩:=Za ((je (s v)).resolve_left y);obtain⟨l,o⟩:=jc v;have sub:=(jc rV).1;have bU:=(jc (ja i).1).2;have cV:=(p.1.2.2.2.2 V m).2;obtain⟨w,j,q⟩:=not_subset.mp (show ¬U⊆V by
  intro r;have:=aC r;omega)
 have t (d) (hd:d∈e):({d,w}:aG n)∈aI U∩aA H:=by
  have e':({d,w}:aG n)∈aI U:=
   kc ⟨iH (l hd) (Zz j),
    kZ (by rintro rfl;exact q (sub hd))⟩
  refine kd ⟨e',(je (s e')).resolve_right ?_⟩;intro f;obtain⟨B,hB,r⟩:=Za f;have L:=(jc r).1;have ne:V≠B:=by rintro rfl;exact q (L (by simp))
  exact Zc (p.1.2.1 m hB ne) (sub hd) (L (by simp))
 obtain⟨d,g,ne,rfl⟩:=Zs o;have D:d∈({d,g}:aG n):=by simp
 have G:g∈({d,g}:aG n):=by simp
 have A:=t d D;have B:=t g G;rcases a with r|r
 ·obtain⟨X,x,hX⟩:=Za (jd A).2
  obtain⟨Y,b',hY⟩:=Za (jd B).2;have I:=(jc hX).1;have J:=(jc hY).1;have K:¬Disjoint X Y:=λ dis=>Zc dis
   (I (by simp:w∈({d,w}:aG n))) (J (by simp))
  have xx:X∈kY H X:=kb ⟨x,Relation.ReflTransGen.refl⟩;have yy:Y∈kY H X:=kb ⟨b',Relation.ReflTransGen.single ⟨x,b',K⟩⟩;exact ne (iQ.mp ((r V m).2 X x) d
   (kd ⟨sub D,Zb ⟨X,xx,I (by simp)⟩⟩) g
   (kd ⟨sub G,Zb ⟨Y,yy,J (by simp)⟩⟩))
 have c:2<=#(aI U∩aA H):=by
  by_contra! e;have L:=iQ.mp (show #(aI U∩aA H)<=1 by omega) _ A _ B
  have d':d≠w:=by rintro rfl;exact q (sub D)
  have:d∈({g,w}:aG n):=L ▸ (iZ ..);simp[d',ne] at this
 have f:aY H U⊆aA P\aA H:=by
  intro F hF;obtain⟨j,k⟩:=ja hF;exact ka ⟨(je (s j)).resolve_left k,k⟩
 have n':¬Disjoint (aY H U) (aA P\aA H):=by
  have u:({d,g}:aG n)∈aY H U:=ka ⟨v,y⟩;exact λ m=>Zc m u (f u)
 have i':U∈(iA b H).filter (λ V=>¬Disjoint (aY H V) (aA P\aA H)):=
  kb ⟨kb ⟨i,c⟩,n'⟩
 have l:=(gD (f:=λ U=>cI (aY H U\(aA P\aA H)))
  (λ _ _=>by unfold cI Lw;positivity) i').trans r.2.2.1
 rw[Zx f] at l;have n1:(1:Real)<n:=by linarith[(bw h).1]
 exact(rpow_lt_one_of_one_lt_of_neg n1 (by norm_num:(-1/10:Real)<0)).not_ge
  (by simpa[cI,Lw,bE] using l)
lemma uI(hf:(dE b H).Nonempty)(s:d5 b H P)(X:eN n->Real):
 0< mg b H P X:=by
 obtain⟨G,h,g⟩:=(oN hf P).mp s;apply kL _ (Zj (Zf hf));refine sum_pos' (λ _ _=>by unfold gated;split;exact(iB _).le;exact lf) ⟨G,h,?_⟩
 simp[gated,g,iB]
def estimate (b:Nat)(H:Mo n)(T:Trial n)(D:Real)(X:gS n->eN n->Real)
    (w:gS n->Real) (a v:Real) (pair:gS n->gS n->Real) :=
 (∀ i∈T.C,d5 b H i.2->log (1-ε/2)+(a-v/2)+log (w i)<=log (mg b H i.2 (X i)) ∧
    let s:=1+10/D;
    log (mg b H i.2 (λ G=>s*X i G))<=log (ε/2)+(a-v/2)+log (w i)+10) ∧
 ∀ i∈T.C,∀ j∈T.C,¬ T.near i j ->
   d5 b H (i.2∪j.2)->log (mg b H (i.2∪j.2) (λ G=>X i G+X j G)) <=
   pair i j+log (1+ε)+(log (w i)+log (w j))
lemma s8(b:Nat)(H P:Lf n)(X:eN n->Real)(t:Real):
 mg b H P (λ G=>X G+t)=mg b H P X*exp t:=by
 unfold mg av;rw[du,WS];congr 1;exact aX rfl λ G _=>by simp[gated,lB,ite_mul]
set_option maxHeartbeats 1600000 in
lemma Jz{T:Trial n}{X:gS n->eN n->Real}{w z:gS n->Real}
 {a v D:Real}{pair:gS n->gS n->Real}
 (hf:(dE b H).Nonempty)(dp:0<D)
 (hl:T.loss=exp (2*D))
 (ok:∀i∈T.C,d5 b H i.2)
 (hw:∀i∈T.C,0<w i)
 (hz:∀i∈T.C,exp (-D)<=z i)
 (hs:∀i∈T.C,∀G,T.source i G=exp (X i G)/z i)
 (hr:∀i∈T.C,T.raw i=exp (a-v/2)*w i/z i)
 (hc:∀i∈T.C,∀j∈T.C,exp (pair i j)<=exp (2*a-v)*T.farCost i j)
 (e:estimate b H T D X w a v pair):Single b H T∧Pair b H T:=by
 have pf:0<=frequency b H:=by unfold frequency;positivity
 have pos i hi:0<z i:=(iB _).trans_le (hz i hi);have zz i hi:exp (log (z i))=z i:=Xb (pos i hi);have src i (hi:i∈T.C) G:T.source i G=exp (X i G+-log (z i)):=by
  rw[hs i hi,lB,nh,zz i hi,es]
 constructor
 ·intro i hi
  have wi:=hw i hi;have zi:=pos i hi;obtain⟨lo,up⟩:=e.1 i hi (ok i hi);dsimp only;rw[hr i hi,planting _ _ _ _ hf,<-aT];constructor
  ·apply aW _ pf
   rw[show T.source i=_ from funext (src i hi)];change _<=mg b H i.2 _;rw[s8,nh,zz i hi,<-es,<-hJ];apply qY _ zi.le;rw[<-He4,lB,lB,Xb wi,Xb (uI hf (ok i hi) _),
    Xb (show 0<1-ε/2 by norm_num[ε]),aT] at lo
   exact lo
  let t:=10/D;have tp:0<=t:=by unfold t;positivity
  have td:t*D=10:=bI _ dp.ne';refine⟨t,tp,?_⟩;rw[planting _ _ _ _ hf,<-aT];apply aW _ pf;let u:=-log (z i);have ul:u<=D:=by
   have m:=gL (iB _) (hz i hi);rw[nj] at m;unfold u;linarith
  have f:(λ G=>T.source i G*(T.source i G/T.loss)^t)=
   λ G=>exp ((1+t)*X i G+(u+t*(u-2*D))):=by
   funext G;rw[src i hi,hl,<-exp_sub,<-exp_mul,<-lB];congr 1;unfold u;ring
  rw[f];change mg b H i.2 _<=_;rw[s8];dsimp only at up;rw[<-He4,lB,lB,lB,Xb wi,Xb (uI hf (ok i hi) _),
   Xb (show 0<ε/2 by norm_num[ε]),aT (ε/2) (exp _) (w i)] at up
  refine(aW up (iB _).le).trans ?_;have l:exp 10*exp (u+t*(u-2*D))<=(z i)⁻¹:=by
   rw[<-lB,<-zz i hi,<-nh,He4];unfold u at ul ⊢;linarith only[td,bj ul tp]
  rw[aT,<-hJ,es _ (z i)];exact bj l (by unfold ε;positivity)
 intro i hi j hj far;have wi:=hw i hi;have wj:=hw j hj;have zi:=pos i hi;have zj:=pos j hj;have f:(λ G=>T.source i G*T.source j G)=
  λ G=>exp (X i G+X j G+-(log (z i)+log (z j))):=by
  funext G;rw[src i hi,src j hj,<-lB];congr 1;ring
 rw[planting _ _ _ _ hf,f,hr i hi,hr j hj];apply aW _ pf;change mg b H (i.2∪j.2) _<=_;rw[s8,nh,lB (log _),zz i hi,zz j hj];have e':mg b H (i.2∪j.2) (λ G=>X i G+X j G)<=exp (pair i j)*(1+ε)*(w i*w j):=by
  by_cases y:∃G∈dE b H,gB G (i.2∪j.2)
  ·have d:=(oN hf _).mpr y
   have m:=e.2 i hi j hj far d;rw[<-He4,lB,lB,lB,Xb wi,Xb wj,
    Xb (uI hf d _),Xb (show 0<1+ε by norm_num[ε])] at m
   exact m
  unfold mg av;rw[gF,Vg]
  ·unfold ε;positivity
  intro G g;exact bA (λ f=>y ⟨G,g,f⟩)
 refine(aW e' (by positivity)).trans ?_
 have h:=aW (hc i hi j hj) (show 0<=1+ε by unfold ε;norm_num)
 rw[show 2*a-v=(a-v/2)+(a-v/2) by ring,lB] at h
 convert aW h (show 0<=w i*w j*(z i*z j)⁻¹ by positivity) using 1<;>ring
lemma oF(hc:1<=c)(r:fB){q V:Real}(p:0<=V)
 (h:q=(r c:Real)/V∨q=0)(m:Nat):
 2*(q*V*d c-dD c r)/d m<=0∧0<=q:=by
 have w:(r c:Real)*d c<=dD c r:=gD
  (f:=λ i=>(r i:Real)*d i) (λ _ _=>by unfold d;positivity) (fo.mpr ⟨hc,lf⟩)
 have a:q*V<=r c∧0<=q:=by
  rcases h with rfl|rfl
  ·refine⟨?_,YU (YN _) p⟩
   by_cases e:V=0
   ·simp[e]
   rw[bI _ e]
  simp
 exact⟨YV (XP (by norm_num)
  (sub_nonpos.mpr ((aW a.1 (YN _)).trans w))) (YN _),a.2⟩
def tD (A B:Mo n)(h q l:Real)(G:eN n) :=
 h*num A (jU G)-q*num B (jU G)+l
lemma v6(A B:Lf n){h q z:Real}(l:Real)
 (hh:h<=0)(hq:0<=q)(hz:0<=z)(G:eN n):
 tiltWeight A B h q l z G=exp (tD A B h q l G)/z:=by
 rw[tiltWeight,eO hh,XB hq,XB hz]
 rfl
def rC (b k:Nat)(H:Mo n)(j:Nat)(r:fB) :=
 let c:=b-1
 let m:=(r c:Real)
 let R:=cC H
 let V:=nu R.card c
 let W:=nu (n-b*j) c
 let N:=d n
 let f:=dD c r
 let q:=m/V
 let h:=2*(q*V*d c-f)/N
 let l:=-q*(b*nu n b-V)-h*(N/2)
 let X:=tD (aI univ) (R.powersetCard c) h q l
 estimate b H (sparseTrial b k H j r) (bE n (249/1000)) (λ _=>X) (λ _=>1)
    (-f*log 2-m*n/pwr c) (f^2/N+m^2/W) λ i j =>
   let I:=dS i.2 j.2
   let J:=bigJ c i.2 j.2
   (-(2*f-I))*log 2-(2*m-2*J)*n/pwr c-2*f/N*(2*f-I)+2*f^2/N-2*m^2/W+2*q*J
set_option maxHeartbeats 2000000 in
lemma yC(h:bs n b x)(_hx:x<=996/1000)(hf:(dE b H).Nonempty)
 (_p:mI b k H j r)(e:rC b k H j r):
 let T:=Lu b k H j r
 Single b H T∧Pair b H T:=by
 intro T;let c:=b-1;let m:=(r c:Real);let W:=nu (n-b*j) c;let V:=nu #(cC H) c;let f:=dD c r;let D:=bE n (249/1000);have nn:=(bw h).1;have np:0<(n:Real):=by linarith
 have dl:0<D:=by unfold D bE;positivity
 unfold rC at e;refine Jz (T:=T) (z:=λ _=>1) hf dl rfl ?_ (λ _ _=>by norm_num)
  (λ _ _=>ZL (by linarith)) ?_ ?_ ?_ e
 ·intro i hi
  exact tC h hf (jb hi).2.2.1 (Or.inl (jb hi).2.2.2)
 ·intro i hi G
  have s:=oF (c:=c) (by unfold c;have:=(bw h).2.1;omega) r
   (show 0<=V by unfold V nu;positivity) (Or.inl rfl) n
  exact v6 _ _ _ s.1 s.2 (by norm_num) G
 ·intro i hi
  dsimp only[T,Lu,f,m,W,c];rw[XQ,div_one];congr 1;ring
 ·intro i hi u hu
  dsimp only[T,Lu,f,m,W,c];rw[<-lB];exact gN (by congr 1;ring)
def px (b k:Nat)(y:Real)(H:Mo n)(M K:Nat)(r:fB) :=
 let c:=b-1
 let m:=(r c:Real)
 let V:=nu M c
 let N:=d M
 let f:=dD c r
 let q:=if y<=46/100 then m/V else 0
 let h:=2*(q*V*d c-f)/N
 let X:=λ i:gS n =>
   let R:=cC i.1
   let l:=h*(∑ e∈aY H R,(1+ny b H e)/2) -
       q*((O5 c H R).card/pwr (cS c 2))+q*centerB b H R
   tD (aY H R) (O5 c H R) h q (-l)
 let w:=λ i:gS n=>iF b H i.2
 estimate b H (dA b k y H M K r) (bE n (1/5)) X w (-f*log 2-m*n/pwr c) (f^2/N+m^2/V)
    λ i j =>
     let R:=cC i.1
     let T:=cC j.1
     let l:=(R∩T).card
     let I:=dS i.2 j.2
     let Y:=((aA i.2∩aI T).card:Real)+(aA j.2∩aI R).card
     let Z:=ey c i.2 T+ey c j.2 R
     (-(2*f-I))*log 2-2*m*n/pwr c-f/N*(2*f+Y)-2*m^2/V-q*Z+
       f^2/N+m^2/V+(-f/N)^2*d l+q^2*nu l c+I*bE n (-45/100)
def zL (b k:Nat)(y:Real)(H:Mo n)(M K:Nat)(r:fB) :=
 ∀ i∈(dA b k y H M K r).C,exp (-bE n (1/5))<=lY b H K r (cC i.1)
set_option maxHeartbeats 2500000 in
lemma w7(h:bs n b x)(_hx:996/1000<x)(hf:(dE b H).Nonempty)
 (_p:fQ b k (x-1) H M K r)(e:px b k (x-1) H M K r)
 (z:zL b k (x-1) H M K r):
 let T:=dA b k (x-1) H M K r
 Single b H T∧Pair b H T:=by
 intro T;let c:=b-1;let m:=(r c:Real);let V:=nu M c;let f:=dD c r;let D:=bE n (1/5);have nn:=(bw h).1;have np:0<(n:Real):=by linarith
 have dl:0<D:=by unfold D bE;positivity
 let Z:=λ i:gS n=>lY b H K r (cC i.1);have zl:∀i∈T.C,exp (-D)<=Z i:=λ i hi=>z i hi;unfold px at e;refine Jz (T:=T) hf dl rfl ?_ ?_ zl ?_ ?_ ?_ e
 ·intro i hi
  exact tC h hf (jb hi).2.2.1 (Or.inr (jb hi).2.2.2)
 ·intro i hi
  have t:iU b H i.2:=(jb hi).2.2.2;rw[iF,aZ t.1];apply prod_pos;intro _ _;split<;>positivity
 ·intro i hi G
  have s:=oF (c:=c) (by unfold c;have:=(bw h).2.1;omega) r
   (show 0<=V by unfold V nu;positivity)
   (q:=if x-1<=46/100 then m/V else 0) (by split;exact .inl rfl;exact .inr rfl) M
  exact v6 _ _ _ s.1 s.2 ((iB _).le.trans (zl i hi)) G
 ·intro i hi
  dsimp only[Z,T,dA,f,m,V,c];congr 3;ring
 ·intro i hi u hu
  dsimp only[T,dA,f,m,V,c];rw[<-lB];exact gN (by congr 1;ring)
variable {R U V:aG n}{a u v:Fin n}{s B D δ:Real}
def hit (H:Mo n)(U:aG n):Real:=(aI U∩aA H).card
def pay (H:Mo n)(s:Real)(U:aG n):=1+s*hit H U
def nR (H:Mo n)(s:Real)(P:Mo n):=∏ U∈P,pay H s U
def h6 (P:Mo n)(v:Fin n):=fz (P.filter (λ U=>v∈U))
def nbr (H:Mo n)(v:Fin n):=fz ((aA H).filter (λ U=>v∈U))
def Gd (H:Mo n)(D:Real):=∀ v,((nbr H v).card:Real)<=D
lemma b7:u∈h6 P v↔∃U∈P,v∈U∧u∈U:=by
 simp only[h6,fz,bN,ac,id_eq];grind
lemma oO(d:ev P)(h:∀W∈P,#W<=c)(v:Fin n): #(h6 P v)<=c:=by
 by_cases e:∃U∈P,v∈U
 ·obtain⟨U,hu,hv⟩:=e
  refine(aC ?_).trans (h U hu);intro u a;obtain⟨V,hV,hv',h'⟩:=b7.mp a;by_cases y:U=V
  ·rwa[y]
  exact(Zc (d hu hV y) hv hv').elim
 have:h6 P v=∅:=by ext;simp[b7];grind
 simp[this]
lemma oY(H:Lf n)(U:aG n):0<=hit H U:=YN _
lemma G3(H:Lf n)(U:aG n)(h:0<=s):1<=pay H s U:=
 bJ (ak h (oY _ _))
lemma tE(H:Lf n)(U:aG n)(h:0<=s):0<=pay H s U:=
 zo.trans (G3 _ _ h)
lemma sK(H P:Lf n)(h:0<=s):0<=nR H s P:=
 Wk λ U _=>tE H U h
def ren (u v:Fin n)(U:aG n):=U.image (Equiv.swap u v)
def oP (u v:Fin n)(P:Mo n):=P.image (ren u v)
lemma s9(u v:Fin n)(U:aG n):#(ren u v U)=#U:=
 YA _ (Equiv.swap u v).injective
lemma oK(u v w:Fin n)(U:aG n):
 w∈ren u v U↔Equiv.swap u v w∈U:=by
 constructor
 ·intro i
  obtain⟨a,h,rfl⟩:=ji i;simpa using h
 intro h;exact ki ⟨_,h,by simp⟩
lemma tF(u v:Fin n)(U:aG n):ren u v (ren u v U)=U:=by
 ext;simp[oK]
lemma tG(u v:Fin n):Function.Injective (ren u v):=
 Function.LeftInverse.injective (tF u v)
lemma uJ(u v:Fin n)(P:Lf n):oP u v (oP u v P)=P:=by
 simp[oP,image_image,Function.comp_def,tF]
lemma xR(hu:u∉U)(hv:v∉U):ren u v U=U:=by
 ext z;rw[oK];by_cases e:z=u
 ·simp[e,hu,hv]
 by_cases f:z=v
 ·simp[f,hu,hv]
 rw[Equiv.swap_apply_of_ne_of_ne e f]
lemma zM(hu:u∈R)(hv:v∈R)(hp:P∈dF R K c r):
 oP u v P∈dF R K c r:=by
 simp only[dF,kJ,ac,hR,jF] at hp ⊢;obtain⟨⟨d,h,e,k⟩,g⟩:=hp;refine⟨⟨?_,?_,?_,?_⟩,?_⟩
 ·intro A ha C hc ne
  obtain⟨U,hU,rfl⟩:=ji ha;obtain⟨V,hV,rfl⟩:=ji hc;exact Zd λ z i j=>Zc
   (d hU hV (λ l=>ne (l ▸ rfl))) ((oK ..).mp i) ((oK ..).mp j)
 ·ext z
  have q:Equiv.swap u v z∈R↔z∈R:=by
   by_cases e:z=u
   ·simp[e,hu,hv]
   by_cases f:z=v
   ·simp[f,hu,hv]
   rw[Equiv.swap_apply_of_ne_of_ne e f]
  rw[<-q,<-h];simp[fz,oP,oK]
 ·rw[oP,YA _ (tG u v),e]
 ·intro W hw
  obtain⟨V,i,rfl⟩:=ji hw;rw[s9];exact k V i
 ·intro i hi
  have h':((oP u v P).filter λ W=>#W=i)=
   oP u v (P.filter λ W=>#W=i):=by
   ext W;simp only[oP,ac,bG];constructor
   ·rintro⟨⟨V,hV,rfl⟩,t⟩
    rw[s9] at t;exact⟨V,⟨hV,t⟩,rfl⟩
   rintro⟨V,⟨hV,t⟩,rfl⟩;exact⟨⟨V,hV,rfl⟩,(s9 ..).trans t⟩
  rw[h',oP,YA _ (tG u v),g i hi]
def m5 (R:aG n)(K c:Nat)(r:fB)(U:aG n) :=
 (dF R K c r).filter λ P=>U∈P
lemma zN(hu:u∈R)(hv:v∈R)(K c:Nat)(r:fB)
 (U:aG n)(f:Lf n->Real):
 (∑P∈m5 R K c r U,f (oP u v (P.erase U)))=
  ∑P∈m5 R K c r (ren u v U),f (P.erase (ren u v U)):=by
 have a {X:aG n} {Q:Lf n} (h:Q∈m5 R K c r X):
  oP u v Q∈m5 R K c r (ren u v X):=
  kb ⟨zM hu hv (jb h).1,
   hS _ (jb h).2⟩
 refine sum_bij' (λ Q _=>oP u v Q) (λ Q _=>oP u v Q)
  (λ _ h=>a h) (λ _ h=>by simpa only[tF] using a h)
  (λ _ _=>uJ ..) (λ _ _=>uJ ..) ?_
 intro Q _;congr 1;ext W;simp only[oP,bG,eW];constructor
 ·rintro⟨X,⟨ne,h⟩,rfl⟩
  exact⟨λ i=>ne (tG u v i),X,h,rfl⟩
 rintro⟨ne,X,h,rfl⟩;exact⟨X,⟨λ i=>ne (by rw[i]),h⟩,rfl⟩
lemma v7(_hs:0<=s)(hs':s<=1)(h:#U<=c)(H:Lf n):
 pay H s U<=1+(c:Real)^2:=by
 have z:hit H U<=(c:Real)^2:=by
  unfold hit
  norm_cast
  refine(aC aN).trans ?_;rw[aI,aP];exact(fd _ _).trans (gv h _)
 exact aa lf (dQ (oY H U) hs' |>.trans z)
lemma G4(hs:0<=s)(hs':s<=1)(d:ev P)(h:∀U∈P,#U<=c)
 (H:Lf n)(u v:Fin n):
 nR H s P<=(1+(c:Real)^2)^2*nR H s (oP u v P):=by
 let D:=λ z=>P.filter λ U=>z∈U;have card z:#(D z)<=1:=by
  apply iQ.mpr;intro U a V b;obtain⟨i,j⟩:=jb a;obtain⟨k,l⟩:=jb b;exact by_contra λ e=>Zc (d i k e) j l
 let A:=D u∪D v;have sub:A⊆P:=mN (aJ _ _) (aJ _ _);have a:#A<=2:=(dK _ _).trans (kD (card u) (card v));have e:(∏U∈A,pay H s U)<=(1+(c:Real)^2)^2:=
  (show _<=(1+(c:Real)^2)^#A by
   rw[<-kB];exact Wj (λ _ _=>tE _ _ hs) (λ U i=>v7 hs hs' (h U (sub i)) H)).trans
   (fT (by simp) a)
 unfold nR oP;rw[prod_image (tG u v).injOn,<-prod_sdiff sub,<-prod_sdiff (f:=λ U=>pay H s (ren u v U)) sub];rw[cY _ (∏U∈A,pay H s U)];refine bk e ?_ (Wk λ _ _=>tE _ _ hs) (by positivity)
 apply lt _ (gy (Wk λ _ _=>tE _ _ hs)
  (one_le_prod₀ (λ _ _=>G3 H _ hs)))
 apply gN;apply prod_congr rfl;intro U i;obtain⟨ip,ia⟩:=ja i;rw[xR (λ y=>ia (ke (Or.inl (kb ⟨ip,y⟩))))
  (λ y=>ia (ke (Or.inr (kb ⟨ip,y⟩))))]
def p5 (H:Mo n)(s:Real)(R:aG n)(K c:Nat)(r:fB)(U:aG n) :=
 ∑ P∈m5 R K c r U,nR H s (P.erase U)
lemma oQ(hp:P∈m5 R K c r U):
 ev (P.erase U)∧(∀V∈P.erase U,#V<=c)∧
  (∀V∈P.erase U,V⊆R∧Disjoint V U):=by
 simp only[m5,dF,kJ,ac,hR,jF] at hp;obtain⟨⟨⟨d,h,_,k⟩,_⟩,q⟩:=hp;refine⟨λ _ a _ b ne=>d (jg a).2 (jg b).2 ne,
  λ V i=>(k V (jg i).2).2,?_⟩
 intro V j;obtain⟨ne,i⟩:=jg j;exact⟨λ w l=>h ▸ (show w∈fz P from Zb ⟨V,i,l⟩),d i q ne⟩
lemma uK(H:Lf n)(hs:0<=s)(R:aG n)(K c:Nat)(r:fB)(U:aG n):
 0<=p5 H s R K c r U:=WU λ _ _=>sK _ _ hs
lemma yD(hs:0<=s)(hs':s<=1)(hU:#U<=c)
 (hr:2*(c+1)<=#R)(a v:Fin n):
 (#R:Real)*(∑P∈m5 R K c r U,if v≠a∧v∈h6 (P.erase U) a then
  nR H s (P.erase U) else 0)<=
  2*(1+(c:Real)^2)^2*c*p5 H s R K c r U:=by
 let T:=R\insert a U;let C:=m5 R K c r U;let W:=nR H s;let Z:=(1+(c:Real)^2)^2;let g:=λ v Q=>if v≠a∧v∈h6 Q a then W Q else 0;have gp v Q:0<=g v Q:=by unfold g W;split;exact sK _ _ hs;exact lf
 by_cases hv:v∈T
 ·have j z (hz:z∈T):
   (∑P∈C,g v (P.erase U))<=Z*∑P∈C,g z (P.erase U):=by
   obtain⟨vr,vf⟩:=ja hv;obtain⟨zr,zf⟩:=ja hz;simp only[gM,not_or] at vf zf;have e:=zN vr zr K c r U (g z);rw[xR vf.2 zf.2] at e;unfold C;rw[<-e,XV];refine aE λ P hP=>?_;unfold g;split
   next t=>
    obtain⟨V,i,j,k⟩:=b7.mp t.2;have o:z∈h6 (oP v z (P.erase U)) a:=
     b7.mpr ⟨ren v z V,hS _ i,(oK ..).mpr (by
      rw[Equiv.swap_apply_of_ne_of_ne (Ne.symm vf.1) (Ne.symm zf.1)];exact j),
      (oK ..).mpr (by simp[k])⟩
    rw[aZ ⟨zf.1,o⟩];exact G4 hs hs' (oQ hP).1 (oQ hP).2.1 _ _ _
   exact ak (bH _) (gp _ _)
  have q:=aE j;rw[qS,aD,<-XV,fE] at q;have l:(#R:Real)<=2*#T:=by
   have i:=aC (show R∩insert a U⊆insert a U from cO);have f:=YB a U;have m:=bO R (insert a U);unfold T;exact_mod_cast (show #R<=2*#(R\insert a U) by omega)
  change (#R:Real)*(∑P∈C,g v (P.erase U))<=2*Z*c*_;refine(aW l (WU λ _ _=>gp _ _)).trans ?_;rw[aT,aT (2*Z),aT 2];refine(bj q Hd1).trans (bj (bj ?_ (bH _)) (by norm_num))
  rw[p5,XV];refine aE λ P hP=>?_;unfold g;rw[<-bv,qS,aD];apply aW _ (sK _ _ hs);exact Zh ((aC (λ _ i=>(jb i).2.2)).trans
   (oO (oQ hP).1 (oQ hP).2.1 a))
 have h:(∑P∈C,g v (P.erase U))=0:=by
  apply gF;intro P hp;apply bA;rintro⟨ne,l⟩;obtain⟨V,i,j,k⟩:=b7.mp l;obtain⟨r,d⟩:=(oQ hp).2.2 V i;exact hv (ka ⟨r k,by simp[ne,Zc d k]⟩)
 change _*(∑P∈C,g v (P.erase U))<=_;rw[h,ei];exact ak (by positivity) (uK _ hs ..)
lemma JR(hs:0<=s)(hP:P∈m5 R K c r U)(hu:u∈U)
 (v:Fin n)(H:Lf n):
 nR H s (P.erase U)<=nR H s (oP u v (P.erase U))+
  ∑a∈nbr H v,if a≠v∧a∈h6 (P.erase U) v then nR H s (P.erase U) else 0:=by
 by_cases m:∃a∈nbr H v,a≠v∧a∈h6 (P.erase U) v
 ·obtain⟨a,ha,b⟩:=m
  refine eS (sK _ _ hs) ?_;rw[<-bv];exact gD (f:=λ _=>nR H s (P.erase U)) (λ _ _=>sK _ _ hs)
   (kb ⟨ha,b⟩)
 refine fG ?_ (WU λ _ _=>by split;exact sK _ _ hs;exact lf)
 rw[nR,nR,oP,prod_image (tG u v).injOn];refine Wj (λ _ _=>tE _ _ hs) λ V hV=>aa lf (bj ?_ hs);apply Zh;apply aC;intro e he;obtain⟨i,j⟩:=jd he;obtain⟨sub,card⟩:=jc i;have nv:v∉e:=by
  intro ve;obtain⟨a,b,ne,rfl⟩:=Zs card;have A:a∈V:=sub (by simp)
  have B:b∈V:=sub (by simp)
  simp only[gM,eg] at ve;rcases ve with rfl|rfl
  ·exact m ⟨b,b7.mpr ⟨_,j,by simp,by simp⟩,ne.symm,b7.mpr ⟨V,hV,A,B⟩⟩
  exact m ⟨a,b7.mpr ⟨_,j,by simp,by simp⟩,ne,b7.mpr ⟨V,hV,B,A⟩⟩
 refine kd ⟨kc ⟨?_,card⟩,j⟩;intro w hw;have a:w≠u:=by rintro rfl;exact Zc ((oQ hP).2.2 V hV).2 (sub hw) hu
 have b:w≠v:=by rintro rfl;exact nv hw
 rw[oK,Equiv.swap_apply_of_ne_of_ne a b];exact sub hw
lemma zO(hs:0<=s)(hs':s<=1)(hU:#U<=c)
 (hr:2*(c+1)<=#R)(hd:Gd H D)
 (hδ:D*(2*(1+(c:Real)^2)^2*c)<=#R*δ)
 (hu:u∈U)(hur:u∈R)(hv:v∈R)(K:Nat)(r:fB):
 (1-δ)*p5 H s R K c r U<=p5 H s R K c r (ren u v U):=by
 have h:=aE λ P hP=>JR (K:=K) (r:=r) (R:=R) (c:=c) hs hP hu v H;rw[aH,zN hur hv,fE (s:=m5 R K c r U)] at h;have e:=aE (s:=nbr H v) λ a _=>yD (H:=H) (K:=K) (r:=r) hs hs' hU hr v a;rw[<-XV,qS,aD,<-aT] at e;have m:=e.trans (aW ((aW (hd v) (by positivity)).trans hδ) (uK _ hs ..))
 have p:(0:Real) < #R:=Zj (by omega)
 unfold p5 at *;apply gs _ p;linarith only[bj h p.le,m]
lemma uL(hs:0<=s)(hs':s<=1)(tc:t<=c)
 (hr:2*(c+1)<=#R)(hd:Gd H D)
 (hδ:D*(2*(1+(c:Real)^2)^2*c)<=#R*δ)(δp:0<=δ)
 (K:Nat)(r:fB):
 ∃z:Real,0<=z∧∀U∈R.powersetCard t,
  (1-c*δ)*z<=p5 H s R K c r U∧p5 H s R K c r U<=z:=by
 let F:=p5 H s R K c r;obtain⟨X,hX,g⟩:=exists_max_image (R.powersetCard t) F
  (powersetCard_nonempty.mpr (by omega))
 refine⟨F X,uK _ hs ..,λ V hV=>⟨?_,g V hV⟩⟩;obtain⟨vR,vh⟩:=jc hV;have i (m:Nat) (U:aG n) (hU:U∈R.powersetCard t) (l:#(U\V)<=m):
  F U - (m:Real)*δ*F X<=F V:=by
  induction m generalizing U with
  | zero=>
   have s:=Zw (Zq (Yd l));have e:=aL s (by rw[vh,(jc hU).2])
   simp[e]
  | succ m ih=>
   obtain⟨uR,uh⟩:=jc hU;by_cases e:U⊆V
   ·have:=aL e (by omega)
    rw[this];exact eD _ (ak (by positivity) (uK _ hs ..))
   obtain⟨u,hu,un⟩:=not_subset.mp e;have j:¬V⊆U:=λ h=>e (aL h (by omega)).symm.subset
   obtain⟨v,hv,vn⟩:=not_subset.mp j;have w:ren u v U⊆R:=by
    intro a ha;by_cases i:a=u
    ·exact i.symm ▸ uR hu
    by_cases o:a=v
    ·exact o.symm ▸ vR hv
    rw[oK,Equiv.swap_apply_of_ne_of_ne i o] at ha;exact uR ha
   have y:ren u v U\V⊆(U\V).erase u:=by
    intro a ha;simp only[ag,oK,eW] at ha ⊢;by_cases i:a=u
    ·simp[i,vn] at ha
    by_cases o:a=v
    ·simp[o,hv] at ha
    rw[Equiv.swap_apply_of_ne_of_ne i o] at ha;exact⟨i,ha⟩
   have k:=aC y;rw[eB (ka ⟨hu,un⟩)] at k;have o:=zO hs hs' (uh.le.trans tc) hr hd hδ hu (uR hu) (vR hv) K r;refine lt ?_ (ih _ (kc ⟨w,(s9 ..).trans uh⟩) (by omega))
   change (1-δ)*F U<=F _ at o;push_cast;linarith only[o,bj (g U hU) δp]
 have a:=i c X hX ((aC ss).trans ((jc hX).2.le.trans tc));unfold F at a ⊢;linarith only[a]
lemma i9{e:aG n}(h:e⊆R)(k:#e<=t): #((R.powersetCard t).filter λ U=>e⊆U)=(#R-#e).choose (t-#e):=by
 rw[<-dV h,<-aP];refine card_bij' (λ U _=>U\e) (λ V _=>V∪e) ?_ ?_ ?_ ?_
 ·intro U hu
  obtain⟨i,j⟩:=jb hu;obtain⟨a,b⟩:=jc i;exact kc ⟨dk a (Subset.refl _),by rw[dV j,b]⟩
 ·intro V hv
  obtain⟨a,b⟩:=jc hv;have d:Disjoint V e:=Zd λ u i=>(ja (a i)).2;exact kb ⟨kc ⟨mN (a.trans ss) h,by
   rw[cQ d,b,Yh k]⟩,gP⟩
 ·exact λ U h=>jL (jb h).2
 ·intro V h
  have a:=(jc h).1;ext z;simp only[jB,ag,bF] at a ⊢;grind
lemma oG(H:Lf n)(R:aG n)(t:Nat)(hd:0<d #R):
 (∑U∈R.powersetCard t,hit H U)=
  (#(R.powersetCard t):Real)*(d t*(hit H R/d #R)):=by
 let B:=aI R∩aA H;have w (U) (hu:U∈R.powersetCard t):
  hit H U=∑e∈B,if e⊆U then (1:Real) else 0:=by
  have f:B.filter (·⊆U)=aI U∩aA H:=by
   ext e;simp only[B,ac,aI,ah,aR];exact⟨λ h=>⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,λ h=>
    ⟨⟨⟨h.1.1.trans (jc hu).1,h.1.2⟩,h.2⟩,h.1.1⟩⟩
  rw[<-bv,f,qS,aD,XQ,hit]
 rw[aX rfl w,fE];by_cases h:2<=t
 ·have a (e) (he:e∈B):
   (∑U∈R.powersetCard t,if e⊆U then (1:Real) else 0)=
    ((#R-2).choose (t-2):Real):=by
   obtain⟨s,k⟩:=jc (jd he).1;rw[<-bv,qS,aD,XQ,i9 s (k.le.trans h),k]
  rw[aX rfl a,qS,aD,aP];have y:(R.card.choose t:Real)*d t=d #R*((#R-2).choose (t-2):Real):=by
   unfold d;exact_mod_cast hZ (n:=#R) h
  rw[<-aT,y];change hit H R*_=_;field_simp
 ·have u (e) (he:e∈B):(∑U∈R.powersetCard t,if e⊆U then (1:Real) else 0)=0:=by
   refine gF λ U hu=>bA λ s=>h ?_;exact(jc (jd he).1).2.symm.le.trans
    ((aC s).trans (jc hu).2.le)
  rw[gF u];simp[d,iW (jI h)]
def d8 (H:Mo n)(R:aG n)(t k:Nat) :=
 (R.powersetCard t).filter λ U=>k<=(aI U∩aA H).card
lemma KG(i:U∈d8 H R (t+1) k)(p:1<=k)(h:2*j<=k):
 ∃V∈d8 H R t j,∃a∈V,∃v∈nbr H a,insert v V=U:=by
 obtain⟨w,g⟩:=jb i;obtain⟨s,t'⟩:=jc w;let F:=λ W=>aI W∩aA H;obtain⟨e,he⟩:=Ze (p.trans g);obtain⟨l,o⟩:=jd he;obtain⟨eU,e2⟩:=jc l;obtain⟨a,v,ne,rfl⟩:=Zs e2;have aU:a∈U:=eU (by simp)
 have vU:v∈U:=eU (by simp)
 have z:F U⊆insert {a,v} (F (U.erase a)∪F (U.erase v)):=by
  intro X i;obtain⟨b,m⟩:=jd i;obtain⟨b,q⟩:=jc b;by_cases A:a∈X
  ·by_cases V:v∈X
   ·exact kf (Or.inl (aL
     (show({a,v}:aG n)⊆X from iH A (Zz V)) (by rw[kZ ne,q])).symm)
   exact kf (Or.inr (ke (Or.inr (kd
    ⟨kc ⟨λ y l=>kg ⟨by grind,b l⟩,q⟩,m⟩))))
  exact kf (Or.inr (ke (Or.inl (kd
   ⟨kc ⟨λ y l=>kg ⟨by grind,b l⟩,q⟩,m⟩))))
 have c:=(aC z).trans (YB _ _);have d:=dK (F (U.erase a)) (F (U.erase v));change k<=#(F U) at g;have y (u) (hu:u∈U) (m:j<=#(F (U.erase u))):U.erase u∈d8 H R t j:=
  kb ⟨kc ⟨(fV _ _).trans s,by rw[eB hu,t'];omega⟩,m⟩
 by_cases b:j<=#(F (U.erase a))
 ·exact⟨_,y a aU b,v,kg ⟨ne.symm,vU⟩,a,
   b7.mpr ⟨_,o,by simp,by simp⟩,kv aU⟩
 exact⟨_,y v vU (by omega),a,kg ⟨ne,aU⟩,v,
  b7.mpr ⟨_,o,by simp,by simp⟩,kv vU⟩
lemma oR(hd:Gd H D)(hD:0<=D)(p:1<=k)(h:2*j<=k)
 (tc:t<=c)(hr:2*(c+1)<=#R)
 (q:2*(c:Real)^2*D<=#R*δ)(δp:0<=δ)
 (B:Real)(bp:0<=B)
 (a:∀t≤c,(#(d8 H R t j):Real)<=(R.card.choose t:Real)*B):
 (#(d8 H R t k):Real)<=(R.card.choose t:Real)*(B*δ):=by
 cases t with
 | zero=>
  have e:d8 H R 0 k=∅:=by
   apply kK;intro U hu;obtain⟨_,v⟩:=jb hu;have l:=(jc (jb hu).1).2;rw[Zq l] at v;have u:=v.trans (aC aN);rw[aI,aP,dY,iW (by decide)] at u
   omega
  rw[e,dY,gE];positivity
 | succ t=>
  have z:d8 H R (t+1) k⊆(d8 H R t j).biUnion λ V=>
   V.biUnion λ u=>(nbr H u).image λ v=>insert v V:=by
   intro U i;obtain⟨V,l,u,m,v,b,e⟩:=KG i p h;exact Zb ⟨V,l,Zb ⟨u,m,ki ⟨v,b,e⟩⟩⟩
  refine lt (Zh ((aC z).trans ek)) ?_;rw[fu];refine lt (b:=(∑_∈d8 H R t j,(t:Real)*D)) (aE ?_) ?_
  ·intro V hV
   apply lt (Zh ek);rw[fu];refine lt (aE λ u (_:u∈V)=>(Zh iX).trans (hd u)) ?_;rw[qS,aD,(jc (jb hV).1).2]
  rw[qS,aD];apply lt (aW (a _ (by omega)) (by positivity))
  have w:=bZ (Nat.cast (R:=Real)) (fX #R t);rw[ku,ku,gX (by omega)] at w
  have u:(t:Real)+1<=c:=by exact_mod_cast tc
  have i:2*((t:Real)+1)<=#R:=by exact_mod_cast (show 2*(t+1)<=#R by omega)
  push_cast at w;have l:(R.card.choose t:Real)*((#R:Real)/2)<=(R.card.choose (t+1):Real)*c:=by
   linarith only[w,bj u (YN (α:=Real) (R.card.choose (t+1))),
    bj i (YN (α:=Real) (R.card.choose t)),YN (α:=Real) (R.card.choose t)]
  apply gs _ (show(0:Real) < #R from Zj (by omega))
  linarith only[bj q (show 0<=(R.card.choose (t+1):Real)*B by positivity),
   aW l (show 0<=(c:Real)*B*D by positivity),aW u (show
   0<=(#R:Real)*R.card.choose t*B*D by positivity),
   show 0<=(#R:Real)*R.card.choose t*B*D by positivity]
lemma w8(hd:Gd H D)(hD:0<=D)
 (tc:t<=c)(hr:2*(c+1)<=#R)
 (q:2*(c:Real)^2*D<=#R*δ)(δp:0<=δ):
 (#(d8 H R t 5):Real)<=(#(R.powersetCard t):Real)*δ^3:=by
 have e (u) (_:u<=c):(#(d8 H R u 0):Real)<=(R.card.choose u:Real)*1:=by
  simp[d8]
 have a:=λ u hu=>oR (j:=0) (k:=1) (t:=u) hd hD (by decide) (by decide) hu hr q δp _ zo e
 have b:=λ u hu=>oR (j:=1) (k:=2) (t:=u) hd hD (by decide) (by decide) hu hr q δp _ (by positivity) a
 rw[aP];simpa only[Wc,iK,fY] using
  oR (j:=2) (k:=5) hd hD (by decide) (by decide) tc hr q δp _ (by positivity) b
lemma v8(Q:aG n->Real)
 (h:∀t∈Icc 1 c,(∑U∈R.powersetCard t,p5 H s R K c r U*Q U)<=0):
 (∑P∈dF R K c r,∑U∈P,nR H s (P.erase U)*Q U)<=0:=by
 have y:(∑t∈Icc 1 c,∑U∈R.powersetCard t,p5 H s R K c r U*Q U)<=0:=
  WV h
 refine lt (gN ?_) y;simp only[p5,m5,WS,bv]
 conv=>rhs;arg 2;ext t;rw[fE]
 rw[fE (s:=Icc 1 c)];apply aX rfl;intro P hp;simp only[dF,kJ,ac] at hp;obtain⟨⟨_,_,g,_,k⟩,_⟩:=hp;rw[<-hH (g:=card) (t:=Icc 1 c)
  (s:=P) (λ U hu=>fo.mpr (k U hu))]
 refine aX rfl λ t _=>?_;simp only[ite_mul,eL,<-bv];apply aX _ (λ _ _=>rfl);ext U;have a (i:U∈P):U⊆R:=g ▸ λ _ h=>Zb ⟨U,i,h⟩;simp only[ac,ah];tauto
structure Light (H:Mo n) (R:aG n) (c:Nat) (D δ:Real):Prop where
 big:2*(c+1)<=R.card
 deg:Gd H D
 dp:0<=D
 dp':0<=δ
 small:(c:Real)*δ<=1/2
 e:D*(2*(1+(c:Real)^2)^2*c)<=R.card*δ
 e':2*(c:Real)^2*D<=R.card*δ
 mean:d c*(hit H R/d R.card)<=δ
 cap:(R.card:Real)*(2*(1+(c:Real)^2)*δ^3)<=1/2
def p6 (H:Mo n)(R:aG n)(c K:Nat)(r:fB)(δ:Real) :=
 dD c r*(hit H R/d R.card)-K*(2*((c:Real)+1)*δ^2)
lemma u6(hp:P∈dF R K c r):
 (∑U∈P,d #U)=dD c r:=by
 simp only[dF,kJ,ac] at hp;rw[<-hH (g:=card) (t:=Icc 1 c)
  (s:=P) (λ U hu=>fo.mpr (hp.1.2.2.2.2 U hu))]
 apply aX rfl;intro i hi;rw[aX rfl (g:=λ _=>d i) (λ _ h=>bZ d (jb h).2),
  qS,aD,hp.2 i hi]
def nY (H:Mo n)(R:aG n)(K c:Nat)(r:fB)(s:Real) :=
 ∑ P∈dF R K c r,nR H s P
def rD (H:Mo n)(R:aG n)(K c:Nat)(r:fB)(s:Real) :=
 ∑ P∈dF R K c r,∑ U∈P,nR H s (P.erase U)*hit H U
lemma yE(l:Light H R c D δ)(hs:0<=s)(h:s<=1)(K:Nat)(r:fB):
 nY H R K c r s*p6 H R c K r δ<=rD H R K c r s:=by
 let q:=hit H R/d #R;let E:=2*((c:Real)+1)*δ^2;let W:=pay H s;let A:=p5 H s R K c r;let Q:=λ U:aG n=>W U*(d #U*q-E)-hit H U;have y:∀t∈Icc 1 c,(∑U∈R.powersetCard t,A U*Q U)<=0:=by
  intro t ht;have tc:=(fo.mp ht).2;obtain⟨z,hz,m⟩:=uL hs h tc l.big l.deg l.e l.dp' K r;have hd:0<d #R:=Zj (fF (by have:=l.big;omega))
  have qp:0<=q:=YU (oY ..) hd.le;let p:=d t*q;have pp:0<=p:=ak (YN _) qp;have pd:p<=δ:=(aW (Zh (cH 2 tc)) qp).trans l.mean;let C:=R.powersetCard t;have e:(∑U∈C,hit H U)=(#C:Real)*p:=oG _ _ _ hd;refine lt (b:=∑U∈C,(z*(1+hit H U)*p - z/2*E - (1-c*δ)*z*hit H U))
   (aE ?_) ?_
  ·intro U i
   have a:=(m U i).1;have b:=(m U i).2;have b':A U*W U<=z*(1+hit H U):=bk b
    (aa lf (dQ (oY _ _) h)) (tE _ _ hs) hz
   have a':z/2<=A U*W U:=by
    refine lt ?_ (gy (uK _ hs ..) (G3 _ _ hs));exact lt (by linarith only[aW l.small hz]) a
   dsimp only[Q];rw[(jc i).2,mB (A U),<-aT (A U) (W U),mB (A U*W U)];exact kF (kF (aW b' pp) (aW a' (show 0<=E by unfold E;positivity))) (aW a (oY ..))
  simp only[bC,<-WS,<-XV,aH,qS,aD,e];unfold E;linarith only[bj (kI pp pd 2) (show 0<=(#C:Real)*z by positivity),
   bj pd (show 0<=(#C:Real)*z*c*δ from ak (by positivity) l.dp')]
 have t:=v8 (H:=H) (R:=R) (s:=s) (c:=c) (K:=K) (r:=r) Q y;rw[<-sub_nonpos,nY,rD,WS,<-bC];refine lt (aE λ P hp=>?_) t;have e:p6 H R c K r δ=∑U∈P,(d #U*q-E):=by
  have k:#P=K:=by simp only[dF,kJ,ac] at hp;exact hp.1.2.2.2.1
  rw[bC,qS,aD,k,<-WS,u6 hp]
  rfl
 rw[e,XV,<-bC];refine aE λ U i=>?_;dsimp only[Q,W];rw[mB (nR H s (P.erase U)) (pay H s U*_) _,<-aT (nR H s (P.erase U)) (pay H s U),nR,nR,prod_erase_mul _ _ i]
lemma tH(l:Light H R c D δ)(K:Nat)(r:fB):
 (#(dF R K c r):Real)*exp (p6 H R c K r δ)<=nY H R K c r 1:=by
 let L:=p6 H R c K r δ;let Z:=nY H R K c r;let F:=λ s=>Z s*exp (-L*s);have h (s:Real):HasDerivAt Z (rD H R K c r s) s:=by
  have y (P:Lf n):HasDerivAt (λ u=>nR H u P)
   (∑U∈P,nR H s (P.erase U)*hit H U) s:=by
   have v:=HasDerivAt.finsetProd (u:=P) (f:=λ U u=>pay H u U)
    (f':=hit H) (x:=s) λ U _=>by
     simpa[pay] using (((hasDerivAt_id' s).mul_const (hit H U)).const_add 1)
   simpa only[nR,Finset.prod_fn,smul_eq_mul] using v
  simpa only[Z,nY,rD,Finset.sum_fn] using!
   (HasDerivAt.sum (u:=dF R K c r) (A:=λ P u=>nR H u P) λ P _=>y P)
 have a s:HasDerivAt F _ s:=(h s).mul (((hasDerivAt_id' s).const_mul (-L)).exp);have m:MonotoneOn F (nJ 0 1):=by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (λ x _=>(a x).continuousAt.continuousWithinAt)
   (λ x _=>(a x).differentiableAt.differentiableWithinAt) ?_
  intro x i;obtain⟨j,k⟩:=interior_subset i;rw[(a x).deriv];unfold L;linarith only[aW (yE l j k K r) (iB (-p6 H R c K r δ*x)).le]
 have v:=m (show(0:Real)∈nJ 0 1 by simp) (by simp:(1:Real)∈nJ 0 1) zo
 have o:Z 0=(#(dF R K c r):Real):=by simp[Z,nY,nR,pay]
 simp only[F,o,ei,nL,XQ,nh,<-es] at v;exact(dC (iB _)).mp v
lemma zP(l:Light H R c D δ)(k:K<=#R)(r:fB):
 nY H R K c r 1 / 2<=
  ∑P∈dF R K c r with nN H P,nR H 1 P:=by
 let B:=2*(1+(c:Real)^2)*δ^3;let bad:=λ U:aG n=>if 5<=#(aI U∩aA H) then (1:Real) else 0;let W:=nR H 1;let Q:=λ U=>pay H 1 U*(bad U-B);let C:=dF R K c r;have bp:0<=B:=by have:=l.dp';unfold B;positivity
 have y:∀t∈Icc 1 c,(∑U∈R.powersetCard t,p5 H 1 R K c r U*Q U)<=0:=by
  intro t ht;have tc:=(fo.mp ht).2;obtain⟨z,hz,m⟩:=uL zo lf tc l.big l.deg l.e l.dp' K r;let S:=R.powersetCard t;refine lt (b:=∑U∈S,(z*(1+(c:Real)^2)*bad U - z/2*B))
   (aE ?_) ?_
  ·intro U i
   have a:=(m U i).1;have b:=(m U i).2;dsimp only[Q];rw[<-aT,mB];refine kF (aW (bk b (v7 zo lf
    ((jc i).2.le.trans tc) H) (tE _ _ zo) hz)
    (by unfold bad;split<;>norm_num)) (aW ?_ bp)
   exact lt (by linarith only[aW l.small hz,a]:
    z/2<=p5 H 1 R K c r U) (gy (uK _ zo ..) (G3 _ _ zo))
  have e:=w8 l.deg l.dp tc l.big l.e' l.dp';rw[bC,<-XV,qS,aD];unfold S bad B;rw[<-bv,qS,aD];unfold d8 at e;linarith only[bj e (show 0<=z*(1+(c:Real)^2) by positivity)]
 have t:=v8 Q y;have v:(∑P∈C,(W P - (if nN H P then W P else 0) - W P*((K:Real)*B)))<=0:=by
  refine lt (aE λ P hp=>?_) t;have kp:#P=K:=by simp only[C,dF,kJ,ac] at hp;exact hp.1.2.2.2.1
  have j:(∑U∈P,nR H 1 (P.erase U)*Q U)=W P*((∑U∈P,bad U)-K*B):=by
   rw[<-kp,<-aD,<-qS,<-bC,XV];apply aX rfl;intro U i;dsimp only[Q];rw[<-aT];exact bZ (·*(bad U-B)) (prod_erase_mul P (pay H 1) i)
  rw[j,mB];refine kF ?_ lf;have b (U):0<=bad U:=by unfold bad;split<;>norm_num
  have w:0<=W P:=sK _ _ zo;split
  ·rw[O1]
   exact ak w (WU λ _ _=>b _)
  next h=>
   unfold nN at h
   push Not at h
   obtain⟨U,i,hi⟩:=h;rw[N6];exact gy w (lt (by unfold bad;rw[aZ (by omega)])
    (gD (f:=bad) (λ _ _=>b _) i))
 rw[bC,bC,<-bv,<-WS] at v;have p:0<=∑P∈C,W P:=WU λ _ _=>sK _ _ zo;have g:(K:Real)*B<=1/2:=(aW (Zh k) bp).trans l.cap;change (∑P∈C,W P)/2<=∑P∈C with nN H P,W P;linarith only[v,bj g p]
lemma u7(e:aG n)(he:e∈aY H univ)(U:aG n)
 (_t:e⊆U)(j:(aI U∩aA H).Nonempty):
 ∃v∈U,v∉e∧∃u∈U.erase v,v∈nbr H u:=by
 obtain⟨p,hp⟩:=j;obtain⟨q,i⟩:=jd hp;obtain⟨l,o⟩:=jc q;have a:¬p⊆e:=λ s=>(ja he).2
  ((aL s (by rw[o,(jc (ja he).1).2])) ▸ i)
 obtain⟨v,vp,ve⟩:=not_subset.mp a;obtain⟨u,hu⟩:=Ze (show 0 < #(p.erase v) by rw[eB vp,o];decide)
 obtain⟨ne,up⟩:=jg hu;exact⟨v,l vp,ve,u,kg ⟨ne,l up⟩,b7.mpr ⟨p,i,up,vp⟩⟩
set_option maxHeartbeats 1800000 in
lemma v9(h:3<=b)(hr:2*b<=n)(hd:Gd H D)(dp:0<=D)
 (s:2*(b:Real)^2*D<=(n:Real)*δ)(p:0<=δ)
 (hp:bS n b<=δ)(e:aG n)(he:e∈aY H univ):
 jQ b H e<=bS n b+2*δ^2:=by
 let C:=λ t=>((univ:aG n).powersetCard t).filter (λ U=>e⊆U);let G:=(eF b H).filter λ U=>e∈aY H U;let E:=G.filter λ U=>(aI U∩aA H).Nonempty;have e2:=(jc (ja he).1).2;have ec (t) (i:2<=t):#(C t)=(n-2).choose (t-2):=by
  unfold C;rw[i9 (bT e) (by omega),bB,e2]
 have sub:G⊆C b:=by
  intro U hU;obtain⟨a,m⟩:=jb hU;exact kb ⟨(ja (ja a).1).1,
   (jc (ja m).1).1⟩
 have v:E⊆(C (b-1)).biUnion λ V=>
  V.biUnion λ u=>(nbr H u).image λ z=>insert z V:=by
  intro U i;obtain⟨m,q⟩:=jb i;obtain⟨n',t⟩:=jb (sub m);obtain⟨w,j,a,u,k,f⟩:=u7 e he U t q;exact Zb ⟨U.erase w,kb ⟨kc
   ⟨bT _,by rw[eB j,(jc n').2]⟩,
    λ y o=>kg ⟨by grind,t o⟩⟩,Zb
   ⟨u,k,ki ⟨_,f,kv j⟩⟩⟩
 have a:(#E:Real)<=(#(C b):Real)*δ:=by
  apply lt (Zh ((aC v).trans ek));rw[fu];refine lt (b:=∑_∈C (b-1),(b:Real)*D) (aE ?_) ?_
  ·intro V hV
   apply lt (Zh ek);rw[fu];refine lt (aE λ u (_:u∈V)=>(Zh iX).trans (hd u)) ?_;rw[qS,aD,(jc (jb hV).1).2];exact aW (Zh (cJ ..)) dp
  rw[qS,aD];have r:#(C (b-1))*n<=2*#(C b)*b:=by
   have u:=fX (n-2) (b-1-2);rw[show b-1-2+1=b-2 by omega] at u
   rw[ec _ (by omega),ec _ (by omega)]
   calc
    _<=(n-2).choose (b-1-2)*(2*(n-2-(b-1-2))):=eI _ (by omega)
    _=2*(n-2).choose (b-2)*(b-2):=by rw[<-aT,cY _ 2,aT,<-u,<-aT]
    _<=_:=eI _ (by omega)
  have y:(#(C (b-1)):Real)*n<=2*#(C b)*b:=by exact_mod_cast r
  apply gs _ (show(0:Real)<n by exact_mod_cast (show 0<n by omega))
  linarith only[aW y (show 0<=(b:Real)*D by positivity),bj s (YN (α:=Real) #(C b))]
 have m:(#(C b):Real)*cx b=bS n b:=by
  rw[ec _ (by omega),bS,nu,d,d]
  apply(eq_div_iff (Zj (fF (show 2<=n by omega)):(0:Real)<n.choose 2).ne').mpr
  have w:=bZ (Nat.cast (R:=Real)) (hZ (n:=n) (show 2<=b by omega))
  push_cast at w;unfold cx d
  linear_combination -(2:Real)^(-(b.choose 2:Real))*w
 have l:dU b H e<=((#G:Real)+#E)*cx b:=by
  have z (F:Lf n):(#F:Real)*cx b=∑_∈F,cx b:=by simp
  rw[jq,z,z];unfold E;rw[bv (s:=G),<-aH];refine aE λ U hU=>?_;have j:=(jb hU).1;obtain⟨t,q⟩:=ja j;have u:=(jc (ja t).1).2;have j:#(aI U∩aA H)<2:=jI
   λ h=>q (kb ⟨t,h⟩)
  rw[fS u];have w:=bO (aI U) (aA H);unfold aY cI Lw;split
  next z=>
   rw[show #(aI U)=#(aI U\aA H)+1 by have:=Zf z;omega,iK]
   exact gN (by field_simp;ring)
  next z=>
   rw[show #(aI U)=#(aI U\aA H) by have:=T7 z;rw[this,dY] at w;omega,hO]
 have cp:=cE b;have tp:0<=bS n b:=m ▸ ak (YN _) cp.le;have y:dU b H e<=bS n b+δ^2:=by
  apply l.trans;rw[jq];refine aa ((aW (Zh (aC sub)) cp.le).trans_eq m) ?_;refine(aW a cp.le).trans ?_;rw[ik,m,sq];exact aW hp p
 have db:1<=d b:=by unfold d;exact_mod_cast fF (show 2<=b by omega)
 have lp:0<=dU b H e:=WU λ _ _=>by unfold cI Lw;positivity
 unfold jQ;linarith only[y,kI tp hp 2,ak lp (ak (ZH db) tp),bH δ]
lemma G5(hp:P∈dF R K (b-1) r)(m:nN H P)(q:0<=x)
 (w:∀e∈aY H univ,jQ b H e<=x):
 exp (-(dD (b-1) r)*x)*nR H 1 P<=iF b H P:=by
 have d:=u6 hp;simp only[dF,kJ,ac] at hp;have g:(P:Set (aG n)).PairwiseDisjoint aI:=by
  intro U i V j ne;apply Zd;intro e a f;obtain⟨l,o⟩:=jc a;obtain⟨z,h⟩:=Ze (show 0 < #e by omega)
  exact Zc (hp.1.2.1 i j ne) (l h) ((jc f).1 h)
 let B:=aA P∩aA H;have u:#(aA P)=∑U∈P,#(aI U):=iC g;have f:(#(aA P):Real)=dD (b-1) r:=by
  rw[u,fu,<-d];simp[aI,OMA.S_erdos_1156.d]
 have a:nR H 1 P<=(2:Real)^#B:=by
  have t:B=P.biUnion (λ U=>aI U∩aA H):=by
   ext;simp only[B,aR,aA,bN];grind
  have c:(P:Set (aG n)).PairwiseDisjoint (λ U=>aI U∩aA H):=
   λ _ i _ j ne=>(g i j ne).mono aN aN
  rw[t,iC c,<-lU];refine Wj (λ _ _=>tE _ _ zo) λ U i=>?_;have h:=m U i;unfold pay hit
  generalize #(aI U∩aA H)=k at *
  interval_cases k<;>norm_num
 refine lt (bj a (iB _).le) ?_;rw[<-f,jP,<-mH,exp_nat_mul,iF,aZ m];have y:(2:Real)^#B=∏e∈aA P,if e∈aA H then (2:Real) else 1:=by
  rw[<-prod_filter,kB,eH]
 rw[y,<-kB,<-prod_mul_distrib];apply Wj (λ e _=>by split<;>positivity)
 intro e i;split
 ·exact dQ (by norm_num) (ZL (by linarith))
 next h=>
  rw[XQ,He4,neg_le_neg_iff];exact w e (ka ⟨cR _ i,h⟩)
lemma zQ(l:Light H R (b-1) D δ)(k:K<=#R)
 (p:ProfileOK n #R K (b-1) r)(q:0<=x)
 (w:∀e∈aY H univ,jQ b H e<=x)
 (u:dD (b-1) r*x+1<=p6 H R (b-1) K r δ+bE n (1/5)):
 exp (-bE n (1/5))<=lY b H K r R:=by
 let C:=dF R K (b-1) r;let f:=dD (b-1) r;have cp:(0:Real) < #C:=(L40_s2 p.1.1 p.1.2.1).1.symm ▸ mult_pos _ _ _;apply(dC cp).mpr;have a:=(qY (tH l K r) Hd1).trans
  (zP l k r)
 apply lt (b:=exp (-f*x)*(((#C:Real)*exp (p6 H R (b-1) K r δ))/2))
 ·rw[<-hJ,dC Hd0,cY _ (#C:Real),
   dZ _ (#C:Real),aT,<-lB]
  apply bj _ cp.le;refine(bj (show(2:Real)<=exp 1 by linarith[fg 1]) (iB _).le).trans ?_
  rw[<-lB,He4];unfold f;linarith only[u]
 apply(bj a (iB _).le).trans;rw[XV];exact(aE λ _ i=>G5 (jb i).1 (jb i).2 q w).trans
  (ao (aJ _ _) λ U _ h=>by
   unfold iF;split;exact Wk λ _ _=>by split<;>positivity
   exact lf)
lemma zR(a:bitTilt b H)
 (h:-bE n (109/100)<=∑e∈aI R,ny b H e):
 d #R*bS n b-hit H R<=
 bE n (109/100)+bE n (105/100)+hit H R*bS n b:=by
 let A:=aI R;let B:=A∩aA H;let F:=aY H R;have s:F⊆aY H univ:=
  λ e i=>ka ⟨kc ⟨bT _,
  (jc (ja i).1).2⟩,(ja i).2⟩
 have z (e:aG n):ny b H e<=1:=by
  unfold ny;have m:mass (dE b H) (λ G=>jU G e)<=1:=
   div_le_one_of_le₀ (Zh (jG ..)) (YN _)
  linarith
 have g:=aE (s:=B) λ e _=>z e;rw[qS,aD,XQ] at g;have t:=((aE (s:=F) λ e _=>le_abs_self (ny b H e+bS n b)).trans
  (ao s λ _ _ _=>fI _)).trans a.1
 rw[aH,qS,aD] at t;have u:(∑e∈F,ny b H e)+(∑e∈B,ny b H e)=∑e∈aI R,ny b H e:=by
  have v:Disjoint F B:=Zd λ _ a b=>(ja a).2 (jd b).2;rw[<-kX v,
   show F∪B=aI R by ext;simp[F,B,A,aY]]
 have e:(#F:Real)+#B=d #R:=by
  unfold F B A aY d;rw[<-dI,bO,aI,aP]
 change _ - (#B:Real)<=_+#B*_;linarith only[h,g,t,u,bZ (·*bS n b) e]
lemma d6{m:Nat}(h:(m:Real)<=x):d m<=x^2:=
 (show d m<=(m:Real)^2 by unfold d;exact_mod_cast fd m 2).trans (kI (YN _) h 2)
lemma a8{a:Real}(p:1000<=a){i j:Nat}(h:i<j):1000*a^i<=a^j:=by
 exact(aW p (by positivity)).trans (by rw[<-pow_succ'];exact fT (by linarith) h)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 24576 in
lemma i6(h:bs n b x)(g:RegularB b (x-1) H)
 (hM:85*n<=100*#R)(hf:(dE b H).Nonempty):
 let A:=aV n;let δ:=A^540/(n:Real)
 Light H R (b-1) (A^514) δ∧bS n b<=δ∧
 2*(b:Real)^2*A^514<=(n:Real)*δ∧hit H R<=A^1514∧(n:Real)^2<=10*d #R:=by
 intro A δ;have p:=h.small.2.2.2;change 1000<=A at p;have a:1<=A:=by linarith
 have b':=h.small.2.1;have c':((b-1:Nat):Real)<=A:=(Zh (cJ _ _)).trans b';have nn:=(bw h).1;have np:0<(n:Real):=by linarith
 have m:(#R:Real)<=n:=by exact_mod_cast (show #R<=n by simpa using gA R)
 have l:85*(n:Real)<=100*#R:=by exact_mod_cast hM
 have d':(n:Real)^2<=10*d #R:=by
  rw[d,cG];nlinarith
 have dp:0<d #R:=by nlinarith
 have z:(n:Real)=A^1000:=by unfold A;rw[cW];norm_num[bE]
 have pp:0<δ:=by unfold δ;positivity
 have dz:(n:Real)*δ=A^540:=gZ _ np.ne';have grow (y:Real) (i:Nat) (u:y<=(i:Real)/1000):bE n y<=A^i:=by
  unfold A;rw[cW];exact jv (by linarith) u
 have xx:=h.hi;have hb:3<=b:=by
  have y:(3:Real)<=b:=by linarith[(dN h.big).1,h.bL.1]
  exact_mod_cast y
 have k:=(bw h).2.2.1;have i:1000*b<=n:=by exact_mod_cast k
 have bR:2*((b-1)+1)<=#R:=by omega
 have mu:nu n b<=A^1510:=h.mean.le.trans (grow _ 1510 (by push_cast;linarith))
 have ht:bS n b<=δ:=by
  apply(bW (show 0<d n by rw[d,cG];nlinarith)).mpr
  apply lt (bk mu (d6 b') (YN _) (by positivity))
  have w:=bj (show(n:Real)^2<=10*d n by rw[d,cG];nlinarith) pp.le
  have t:δ*(n:Real)^2=A^1540:=by rw[sq,<-aT,cY δ,dz,z,<-cr]
  linarith only[w,t,a8 p (by decide:1512<1540),show 0<=A^1512 by positivity]
 have gh:Gd H (A^514):=by
  intro v;let F:=(aA H).filter λ U=>v∈U;have e:(#F:Real)<=A^511:=by
   have fe:(#F:Real)=num (aA H) (λ e=>v∈e):=by
    unfold num;apply bZ (Nat.cast:Nat->Real);apply bZ mP;ext;simp[F]
   rw[fe];exact(g.2.1 v).trans (grow _ 511 (by push_cast;cases jC 0 (x-1) with
    | inl h=>rw[max_eq_right h];linarith
    | inr h=>rw[XB h];norm_num))
  have q:#(nbr H v)<=#F*2:=by
   refine ek.trans ?_;exact lt (aE λ U hU=>(jc
    (cR H (jb hU).1)).2.le) (by simp[F])
  have q':(#(nbr H v):Real)<=(#F:Real)*2:=by exact_mod_cast q
  linarith only[q',e,a8 p (by decide:511<514),YN (α:=Real) #F]
 have eh:hit H R<=A^1514:=by
  obtain⟨G,f⟩:=hf;have y:dW b G=H:=(jb f).2;have l:#(aA H)<=#H*b^2:=by
   apply ek.trans;refine lt (aE (g:=λ _=>b^2) λ U i=>?_) (by simp)
   rw[aI,aP,(jb (show U∈dW b G by rw[y];exact i)).2.1]
   exact fd ..
  have a':(#H:Real)<=A^1512:=g.1.trans (grow _ 1512 (by push_cast;linarith))
  rw[show(1514:Nat)=1512+2 by decide,cr]
  exact lt (by unfold hit;exact_mod_cast (aC cO).trans l)
   (bk a' (kI (YN _) b' 2) (by positivity) (by positivity))
 have u:2*(b:Real)^2*A^514<=(n:Real)*δ:=by
  rw[dz];apply lt (aW (bj (kI (YN _) b' 2) Hd1) (by positivity))
  linarith only[a8 p (by decide:516<540),show 0<=A^516 by positivity]
 have o:1+((b-1:Nat):Real)^2<=2*A^2:=by linarith[kI (YN _) c' 2,po a (n:=2)]
 refine⟨⟨bR,gh,by positivity,pp.le,?_,?_,?_,?_,?_⟩,ht,u,eh,d'⟩
 ·apply gs _ np
  rw[dZ,dz,z];linarith only[a8 p (by decide:541<1000),aW c' (show 0<=A^540 by positivity),show 0<=A^541 by positivity]
 ·refine lt (b:=A^514*(2*(2*A^2)^2*A)) (by gcongr) ?_
  linarith only[aW l pp.le,dz,a8 p (by decide:519<540),show 0<=A^519 by positivity]
 ·refine lt (b:=2*A^2*A^514) (by gcongr) ?_
  linarith only[aW l pp.le,dz,a8 p (by decide:516<540),show 0<=A^516 by positivity]
 ·rw[<-hJ,bW dp]
  refine lt (bk (d6 c') eh (oY ..) (by positivity)) ?_
  have t:δ*(n:Real)^2=A^1540:=by rw[sq,<-aT,cY δ,dz,z,<-cr]
  linarith only[bj d' pp.le,t,a8 p (by decide:1516<1540),show 0<=A^1516 by positivity]
 refine lt (b:=(n:Real)*(2*(2*A^2)*δ^3)) (by gcongr) ?_
 apply gs _ (jE np 2);have t:(n:Real)^3*δ^3=A^1620:=by rw[<-mX,dz,<-lC]
 rw[z] at t ⊢;linarith only[bj t.le (bH A),a8 p (by decide:1622<2000),show 0<=A^1622 by positivity]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 24576 in
lemma zS(h:bs n b x)(hf:(dE b H).Nonempty)
 (t:fQ b k (x-1) H M K r)(v:P∈retained b k (x-1) H M K):
 exp (-bE n (1/5))<=lY b H K r (cC P):=by
 obtain⟨w,e,_⟩:=jb v;let R:=cC P;let A:=aV n;let δ:=A^540/(n:Real);let f:=dD (b-1) r;have hr:85*n<=100*#R:=by rw[show #R=M from e];exact t.2.2.2.1.1
 have p:ProfileOK n #R K (b-1) r:=by rw[show #R=M from e];exact t.2.2.2.2.2
 obtain⟨l,y,u,m,d'⟩:=i6 h t.1.1 hr hf;have hb:3<=b:=by
  have y:(3:Real)<=b:=by linarith[(dN h.big).1,h.bL.1]
  exact_mod_cast y
 have k':K<=#R:=by
  rw[<-p.1.1,<-p.1.2.1];exact aE λ a ha=>lD _ (fo.mp ha).1
 have b2:2*b<=n:=by
  have:1000*b<=n:=by exact_mod_cast (bw h).2.2.1
  omega
 have hp:0<=bS n b:=by unfold bS nu d;positivity
 apply zQ l k' p (dX hp (ak (by norm_num) (bH δ)))
  (v9 hb b2 l.deg l.dp u l.dp' y)
 have nn:=(bw h).1;have np:0<(n:Real):=by linarith
 have dp:0<d #R:=by nlinarith
 have a:1000<=A:=h.small.2.2.2;have c:((b-1:Nat):Real)<=A:=(Zh (cJ _ _)).trans h.small.2.1;have rn:(#R:Real)<=n:=by exact_mod_cast (show #R<=n by simpa using gA R)
 have kn:=(Zh k').trans rn;obtain⟨_,_,fp,bf⟩:=fR p.1 (show 1<=b-1 by omega)
 have fn:f<=(n:Real)*A:=bf.trans (bk rn c (YN _) np.le);have z:(n:Real)=A^1000:=by unfold A;rw[cW];norm_num[bE]
 have dz:(n:Real)*δ=A^540:=gZ _ np.ne';have cost:(n:Real)*A*δ^2=A^81:=by
  apply mul_left_cancel₀ np.ne';rw[show(n:Real)*(n*A*δ^2)=(n*δ)^2*A by ring,dz,z]
  ring
 have r':=zR t.2.1 (jb w).2.1;have u':hit H R*bS n b<=A^1054:=by
  apply lt (bk m y hp (by positivity))
  apply gs _ np;rw[dZ,dz,z];exact gN (by ring)
 have g:d #R*bS n b-hit H R<=3*A^1090:=by
  have eq (i:Nat) (z:Real) (h:(i:Real)/1000=z):bE n z=A^i:=by unfold A;rw[cW,h]
  rw[eq 1090 _ (by norm_num),eq 1050 _ (by norm_num)] at r'
  linarith only[r',u',fT (show 1<=A by linarith) (by decide:1050<=1090),
   fT (show 1<=A by linarith) (by decide:1054<=1090)]
 have j:f*bS n b-f*(hit H R/d #R)<=30*A^91:=by
  apply eG _ dp;rw[nI,aT f (_ / _),bI _ dp.ne'];have q:3*A^1090*((n:Real)*A)=3*A^91*(n:Real)^2:=by rw[z];ring
  change 0<=f at fp;linarith only[q,aW g fp,bj fn (show 0<=3*A^1090 by positivity),
   bj d' (show 0<=A^91 by positivity)]
 have kn':=bk kn (show((b-1:Nat):Real)+1<=2*A by linarith) (by positivity) np.le
 have t':bE n (1/5)=A^200:=by unfold A;rw[cW];norm_num
 change f*(bS n b+2*δ^2)+1<=f*(hit H R/d #R)-K*(2*(((b-1:Nat):Real)+1)*δ^2)+_;rw[t'];linarith only[j,cost,aW fn (bH δ),aW kn' (bH δ),
  a8 a (by decide:91<200),fT (show 1<=A by linarith) (by decide:81<=91),
  po (show 1<=A by linarith) (n:=91)]
lemma wa(h:bs n b x)(hf:(dE b H).Nonempty)
 (t:fQ b k (x-1) H M K r):zL b k (x-1) H M K r:=
 λ _ hi=>zS h hf t (jb hi).2.1
def needed:=Reg λ n b x=>∀ k (H:Mo n),kU n k->(dE b H).Nonempty ->
 (x<=996/1000->∀ j r,mI b k H j r->rC b k H j r) ∧
 (996/1000 < x->∀ M K r,fQ b k (x-1) H M K r->px b k (x-1) H M K r)
lemma reduceNeeded:needed->Plant:=by
 intro a;filter_upwards[a] with n h;intro b x hb k H T ht;obtain⟨_,hk,hf,ht⟩:=ht;obtain⟨l,u⟩:=h b x hb k H hk hf;rcases ht with⟨hx,j,r,p,rfl⟩|⟨hx,M,K,r,p,rfl⟩
 ·exact yC hb hx hf p (l hx j r p)
 exact w7 hb hx hf p (u hx M K r p) (wa hb hf p)
def j5 (b:Nat)(H:Mo n)(t:aG n->Real)(G:eN n) :=
 ∑ e∈aY H univ,((if jU G e then t e else 0)-t e*(1+ny b H e)/2)
end
def neededThin:=Reg λ n b x=>∀ k (H:Mo n),kU n k->(dE b H).Nonempty ->
 (x<=996/1000->∀ j r,mI b k H j r->rC b k H j r)
namespace ThinCalc
section
variable {n b:Nat}{F A X T S H P:Lf n}{i j:aG n}{w:aG n->Real}
def l6 (A:Mo n)(G:eN n):Real:=if A⊆off G then 1 else 0
def f4 (F:Mo n)(i:aG n):=aI i\F
def p (F:Mo n)(i:aG n):=cI (f4 F i)
def fac (w:aG n->Real)(F:Mo n)(G:eN n)(i:aG n):=
 1-w i*l6 (f4 F i) G
def wtG (w:aG n->Real)(F S:Mo n)(G:eN n):=∏ i∈S,fac w F G i
def Z (w:aG n->Real)(F S:Mo n):=∑ G,wtG w F S G
lemma joint(A B:Lf n)(G:eN n):l6 (A∪B) G=l6 A G*l6 B G:=by
 simp only[l6,union_subset_iff];split_ifs<;>simp_all
lemma G6(a:A⊆aI univ):(∑G,l6 A G)=cI A*iE (eN n):=by
 have e:aA A=A:=by
  ext i;simp only[aA,bN];constructor
  ·rintro⟨j,h,u⟩
   obtain⟨s,t⟩:=jc u;rwa[aL s (by rw[t,(jc (a h)).2])]
  exact λ h=>⟨i,h,kc ⟨Subset.rfl,(jc (a h)).2⟩⟩
 have t:(∑G,l6 A G)=num univ (λ G:eN n=>gB G A):=by
  rw[L7];refine aX rfl λ G _=>?_;by_cases h:A⊆absent G univ<;>simp[gO,e,l6,off,h]
 rw[t,num,cY];exact(forcedCard A).trans (by rw[e])
lemma tI(F:Lf n)(i:aG n):f4 F i⊆aI univ:=
 ss.trans (pm (bT _))
lemma xS(w:aG n->Real)(F S:Lf n)(a:A⊆aI univ):
 (∑G,l6 A G*wtG w F S G)=cI A*Z w (F∪A) S:=by
 induction S using dH generalizing A F with
 | empty=>simpa[Z,wtG] using G6 a
 | @insert i S h ih=>
  have d:A∪f4 F i⊆aI univ:=mN a (tI F i);have e:cI (A∪f4 F i)=cI A*cI (f4 (F∪A) i):=by
   have k:A∪f4 F i=A∪f4 (F∪A) i:=by ext;simp[f4];tauto
   have l:Disjoint A (f4 (F∪A) i):=by
    apply Zd;exact λ _ m t=>(ja t).2 (cF _ m)
   rw[k,cI,cI,cI,Lw,Lw,Lw,cQ l,cr];ring
  have t:F∪(A∪f4 F i)=F∪A∪f4 (F∪A) i:=by ext;simp[f4];tauto
  have r:=ih F d;rw[e,t] at r;have u:=ih (F∪A) (tI (F∪A) i);simp only[joint,aT] at r;have step (L:Lf n) G:wtG w L (insert i S) G=wtG w L S G-
   w i*(l6 (f4 L i) G*wtG w L S G):=by
   rw[wtG,Wi h,fac,wtG];ring
  conv_rhs=>rw[Z]
  simp only[step,mB,dZ (l6 A _) (w i),bC,
   <-XV]
  rw[ih F a,r,u];unfold Z;ring
def ok (w:aG n->Real)(A:Mo n):=∀ i∈A,0<=w i∧w i<=1
lemma zT(G:eN n)(i:aG n)(a:F⊆A):
 l6 (f4 F i) G<=l6 (f4 A i) G:=by
 unfold l6;split_ifs with h k k
 ·exact lf
 ·exact(k ((dk Subset.rfl a).trans h)).elim
 all_goals norm_num
lemma JA(A:Lf n)(G:eN n):0<=l6 A G:=by unfold l6;split<;>norm_num
lemma f0(F:Lf n)(G:eN n)(h:0<=w i∧w i<=1):0<=fac w F G i:=by
 unfold fac l6;split<;>simp[h.2]
lemma w0(h:ok w S)(F:Lf n)(G:eN n):0<=wtG w F S G:=
 Wk λ i hi=>f0 _ _ (h i hi)
lemma mZ(h:ok w S)(a:F⊆A):Z w A S<=Z w F S:=
 aE λ G _=>Wj (λ i hi=>f0 _ _ (h i hi))
  λ i hi=>iG (bj (zT G i a) (h i hi).1) _
lemma z0(h:ok w S)(F:Lf n):0<=Z w F S:=WU λ G _=>w0 h F G
lemma pd(F X:Lf n)(i:aG n):p F i<=p (F∪X) i:=by
 apply bV (by unfold Lw;positivity)
 exact fT (by norm_num) (aC (dk Subset.rfl fK))
lemma p0(F:Lf n)(i:aG n):0<=p F i:=by unfold p cI Lw;positivity
lemma KH(w:aG n->Real)(F S X:Lf n)(i:aG n):
 (∑G,l6 (f4 F i) G*wtG w (F∪X) S G)=p F i*Z w (F∪X∪aI i) S:=by
 rw[xS _ _ _ (tI F i),show F∪X∪f4 F i=F∪X∪aI i by ext;simp[f4];tauto]
 rfl
lemma row(w:aG n->Real)(F S:Lf n)(i:aG n):
 (∑G,l6 (f4 F i) G*wtG w F S G)=p F i*Z w (F∪aI i) S:=by
 simpa using KH w F S ∅ i
lemma zU(F:Lf n)(hi:i∉S)(w:aG n->Real):
 Z w F (insert i S)=Z w F S-w i*p F i*Z w (F∪aI i) S:=by
 rw[aT,<-row,XV,Z,Z,<-bC];apply aX rfl;intro G _;rw[wtG,Wi hi,fac,wtG];ring
lemma wg{α:Type}[DecidableEq α](T:Finset α)(f g:α->Real)
 (h:∀i∈T,0<=g i∧g i<=f i):
 (∑i∈T,(f i-g i)*∏j∈T.erase i,g j)<=(∏i∈T,f i)-(∏i∈T,g i)∧
 (∏i∈T,f i)-(∏i∈T,g i)<=∑i∈T,(f i-g i)*∏j∈T.erase i,f j:=by
 induction T using dH with
 | empty=>simp
 | @insert i T hi ih=>
  have r:=h i (iZ ..);obtain⟨a,c⟩:=ih λ j t=>h j (kM t);have e (v:α->Real):(∑j∈insert i T,(f j-g j)*∏k∈(insert i T).erase j,v k)=
   (f i-g i)*(∏k∈T,v k)+v i*∑j∈T,(f j-g j)*∏k∈T.erase j,v k:=by
   rw[WR hi,erase_insert hi,XV];congr 1;refine aX rfl λ j t=>?_;rw[erase_insert_of_ne (show i≠j by rintro rfl;contradiction),
    Wi (λ l=>hi (XE l))]
   ring
  rw[e,e,Wi hi,Wi hi];have d:=Wj (s:=T) (f:=g) (g:=f)
   (λ j t=>(h j (kM t)).1) (λ j t=>(h j (kM t)).2)
  constructor<;>linarith only[bj a r.1,bj c (r.1.trans r.2),
   ak (ZH r.2) (ZH d)]
def diff (w:aG n->Real)(F X:Mo n)(i:aG n)(G:eN n):=
 w i*(l6 (f4 (F∪X) i) G-l6 (f4 F i) G)
lemma bracket(h:ok w S)(F X:Lf n):
 (∑i∈S,∑G,diff w F X i G*wtG w (F∪X) (S.erase i) G)<=Z w F S-Z w (F∪X) S∧
 Z w F S-Z w (F∪X) S<=∑i∈S,∑G,diff w F X i G*wtG w F S G:=by
 rw[fE,fE (s:=S),Z,Z,<-bC];have a (G:eN n):=wg S (fac w F G) (fac w (F∪X) G)
  λ i hi=>⟨f0 _ _ (h i hi),iG
   (bj (zT G i fK) (h i hi).1) _⟩
 have d G i:fac w F G i-fac w (F∪X) G i=diff w F X i G:=by unfold fac diff;ring
 simp only[d] at a;refine⟨aE λ G _=>(a G).1,aE λ G _=>(a G).2.trans_eq ?_⟩;refine aX rfl λ i hi=>?_;rw[wtG,<-mul_prod_erase _ _ hi];have m:=zT G i (show F⊆F∪X from fK);unfold fac diff;unfold l6 at *;by_cases h1:f4 F i⊆off G<;>by_cases h2:f4 (F∪X) i⊆off G<;>simp[h1,h2] at m ⊢
 norm_num at m
def charge (w:aG n->Real)(F X:Mo n)(i:aG n):=
 if f4 (F∪X) i=f4 F i then 0 else w i*p (F∪X) i
def bill (w:aG n->Real)(F X S:Mo n):=∑ i∈S,charge w F X i
lemma zV(h:ok w A)(s:S⊆A)(F X:Lf n):
 Z w F S-Z w (F∪X) S<=bill w F X A*Z w F S:=by
 have k:ok w S:=λ _ u=>h _ (s u);rw[bill,WS];refine(bracket k F X).2.trans ((aE ?_).trans (ao s ?_))
 ·intro i m
  unfold charge diff;split
  next e=>simp[e]
  have r:=(h i (s m)).1;simp only[aT,<-XV,nI,bC];apply bj _ r;refine(eD _ (WU λ G _=>ak (JA _ _) (w0 k _ _))).trans ?_;rw[xS _ _ _ (tI (F∪X) i)];exact bj (mZ k fK) (p0 _ _)
 intro i m _;apply ak _ (z0 k F);unfold charge;split
 ·exact lf
 exact ak (h i m).1 (p0 _ _)
def bot (w:aG n->Real)(F A:Mo n)(i j:aG n):=
 w j*(p (F∪aI i) j-p F j)*
 max 0 (1-bill w F (aI i∪aI j) ((A.erase i).erase j))
def top (w:aG n->Real)(F A:Mo n)(i j:aG n):=
 if f4 (F∪aI i) j=f4 F j then 0 else
 w j*(p (F∪aI i) j-p F j+p F j*bill w F (aI j) A)
lemma mS(h:ok w A)(s:S⊆A)(F:Lf n):Z w F A<=Z w F S:=by
 apply aE;intro G _;unfold wtG;rw[<-prod_sdiff s];apply dQ (Wk λ i t=>f0 F _ (h i (s t)));apply prod_le_one₀
 ·exact λ i t=>f0 F _ (h i (ss t))
 exact λ i t=>eD _ (ak (h i (ss t)).1 (JA _ _))
lemma bump(h:ok w A)(s:S⊆A)(F:Lf n)(hi:i∉S):
 (∑j∈S,bot w F A i j)*Z w F S<=Z w F S-Z w (F∪aI i) S∧
 Z w F S-Z w (F∪aI i) S<=(∑j∈S,top w F A i j)*Z w F S:=by
 have k:ok w S:=λ _ u=>h _ (s u);obtain⟨l,u⟩:=bracket k F (aI i);rw[WS,WS];constructor
 ·refine lt ?_ l
  apply aE;intro j m;have r:ok w (S.erase j):=λ _ t=>k _ (XE t);have a:ok w ((A.erase i).erase j):=λ _ t=>h _ (XE (XE t));have b:S.erase j⊆(A.erase i).erase j:=by
   intro x t;obtain⟨ne,y⟩:=jg t;exact kg ⟨ne,kg ⟨by rintro rfl;contradiction,s y⟩⟩
  have v:=zV a b F (aI i∪aI j);rw[<-union_assoc] at v;simp only[bot,diff,aT,<-XV,nI,bC];rw[row,KH];apply bj _ (k j m).1;have d:=ZH (pd F (aI i) j);have q:=mS k (fV j S) F;rcases jC 0 (1-bill w F (aI i∪aI j) ((A.erase i).erase j)) with y|y
  ·rw[max_eq_right y]
   nlinarith only[bj ((bj q y).trans (by linarith only[v]:
    (1-bill w F (aI i∪aI j) ((A.erase i).erase j))*Z w F (S.erase j)<=
    Z w (F∪aI i∪aI j) (S.erase j))) d]
  rw[XB y];nlinarith only[ak d (z0 r (F∪aI i∪aI j))]
 refine u.trans (aE ?_);intro j m;unfold top diff;split
 next e=>simp[e]
 simp only[aT,<-XV,nI,bC,row];apply bj _ (k j m).1;rw[xS _ _ _ (tI (F∪aI i) j)];have v:=zV h s F (aI j);have y:=bj (mZ k (show F⊆F∪f4 (F∪aI i) j from fK))
  (p0 (F∪aI i) j)
 change p (F∪aI i) j*_ - _<=_;linarith only[y,bj v (p0 F j)]
def w9 (w:aG n->Real)(F A:Mo n):=ok w A∧∀ i∈A,w i*p F i<1
lemma xa(h:w9 w F A)(s:S⊆A):0<Z w F S:=by
 induction S using dH with
 | empty=>simp[Z,wtG];exact Fintype.card_pos
 | @insert i S hi ih=>
  have a:=(ZQ s);have k:ok w S:=λ _ t=>h.1 _ (a.2 t);rw[zU F hi];exact ZJ ((bj (mZ k fK) (ak (h.1 i a.1).1
   (p0 F i))).trans_lt (mul_lt_of_lt_one_left (ih a.2) (h.2 i a.1)))
lemma pO{x y:Real}(a:0<x)(b:0<y):x*(log y-log x)<=y-x:=by
 have v:=cX (kL b a);rw[ko b.ne' a.ne'] at v;have t:=aW v a.le;rw[nI (y/x),bI _ a.ne'] at t;linarith
def lo (w:aG n->Real)(F A:Mo n)(i j:aG n):=
 w i*p F i*bot w F A i j
def hi (w:aG n->Real)(F A:Mo n)(i j:aG n):=
 w i*p F i*top w F A i j/(1-w i*p F i)
def cost (w:aG n->Real)(F:Mo n)(i:aG n):=log (1-w i*p F i)
lemma G7(h:w9 w F A)(s:S⊆A)(a:i∈A)(u:i∉S):
 let x:=log (Z w F (insert i S))-log (Z w F S)-cost w F i
 (∑j∈S,lo w F A i j)<=x∧x<=∑j∈S,hi w F A i j:=by
 intro x;have z:=xa h s;have y:=xa h (iH a s);have m:=ak (h.1 i a).1 (p0 F i);have d:=ZJ (h.2 i a);have v:=lQ d z;have l:=pO y v;have r:=pO v y;have k:ok w S:=λ _ t=>h.1 _ (s t);have e:=(zU F u w);have q:(1-w i*p F i)*Z w F S<=Z w F (insert i S):=by
  rw[e,nI,Wc];exact iG (bj (mZ k fK) m) _
 have o:=gL v q;rw[fj d.ne' z.ne'] at l r o;have j:=mS (show ok w (insert i S) from λ _ t=>h.1 _ (iH a s t))
  (fC i S) F
 obtain⟨p1,p2⟩:=bump h.1 s F u;unfold lo hi;simp only[<-lS,<-XV];unfold x cost;constructor
 ·apply eG _ z
  linarith only[e,l,bj p1 m,aW j (ZH o)]
 apply(dC d).mpr;apply eG _ z;linarith only[e,r,bj p2 m]
def nS (f:aG n->aG n->Real)(S:Mo n):=
 (∑ i∈S,∑ j∈S,if i=j then 0 else f i j)/2
lemma xT(f:aG n->aG n->Real)(h:∀i j,f i j=f j i)(u:i∉S):
 nS f (insert i S)=nS f S+∑j∈S,f i j:=by
 have a (j) (t:j∈S):i≠j:=by rintro rfl;contradiction
 have l:(∑j∈S,if i=j then 0 else f i j)=∑j∈S,f i j:=
  aX rfl λ j t=>bA (a j t)
 have r:(∑j∈S,if j=i then 0 else f j i)=∑j∈S,f i j:=
  aX rfl λ j t=>by rw[bA (a j t).symm,h]
 unfold nS;simp only[WR u,if_true,aH,l,r];ring
def tJ (w:aG n->Real)(F A:Mo n)(i j:aG n):=
 min (lo w F A i j) (lo w F A j i)
def up (w:aG n->Real)(F A:Mo n)(i j:aG n):=
 max (hi w F A i j) (hi w F A j i)
lemma sandwich(h:w9 w F A)(s:S⊆A):
 let y:=log (Z w F S)-log (iE (eN n))-∑i∈S,cost w F i
 nS (tJ w F A) S<=y∧y<=nS (up w F A) S:=by
 induction S using dH with
 | empty=>simp[Z,wtG,nS]
 | @insert i S u ih=>
  obtain⟨a,b⟩:=ZQ s;obtain⟨l,r⟩:=ih b;obtain⟨c,d⟩:=G7 h b a u;have e:(∑j∈S,tJ w F A i j)<=∑j∈S,lo w F A i j:=
   aE λ _ _=>gC _ _
  have f:(∑j∈S,hi w F A i j)<=∑j∈S,up w F A i j:=
   aE λ _ _=>fO _ _
  dsimp only;rw[xT (tJ w F A) (λ x y=>min_comm _ _) u,xT (up w F A) (λ x y=>max_comm _ _) u,WR u];constructor<;>linarith only[l,r,c,d,e,f]
def low (w:aG n->Real)(F A S:Mo n):=
 (∑ i∈A,cost w F i)+nS (tJ w F S) S
def high (w:aG n->Real)(F S:Mo n):=
 (∑ i∈S,cost w F i)+nS (up w F S) S
lemma zW(h:w9 w F A)(s:S⊆A):
 let y:=log (Z w F A)-log (iE (eN n))
 low w F A S<=y∧y<=high w F S:=by
 have m:w9 w F S:=⟨λ _ t=>h.1 _ (s t),λ _ t=>h.2 _ (s t)⟩;obtain⟨l,u⟩:=sandwich m Subset.rfl;have d:log (Z w F S)-(∑i∈S,cost w F i)<=log (Z w F A)-∑i∈A,cost w F i:=by
  suffices ∀T:Lf n,T⊆A->Disjoint T S->log (Z w F S)-(∑i∈S,cost w F i)<=
   log (Z w F (T∪S))-∑i∈T∪S,cost w F i by
   simpa[jL s] using this (A\S) ss sdiff_disjoint
  intro T
  induction T using dH with
  | empty=>simp
  | @insert i T t ih=>
   intro r e;obtain⟨a,b⟩:=ZQ r;obtain⟨k,o⟩:=disjoint_insert_left.mp e;have ne:i∉T∪S:=by simp[t,k]
   have y:=mN b s;have q:=gL (lQ (ZJ (h.2 i a)) (xa h y))
    (show(1-w i*p F i)*Z w F (T∪S)<=Z w F (insert i (T∪S)) by
     rw[zU F ne,nI,Wc];exact iG (bj (mZ (λ _ m=>h.1 _ (y m)) fK)
      (ak (h.1 i a).1 (p0 F i))) _)
   rw[fj (ZJ (h.2 i a)).ne' (xa h y).ne'] at q;rw[insert_union,WR ne];change cost w F i+_<=_ at q;linarith only[ih b o,q]
 dsimp only[low,high];constructor<;>linarith only[l,u,d,gL (xa h Subset.rfl) (mS h.1 s F)]
def B (b:Nat)(H:Mo n):=(cC H).powersetCard (b-1)
def all (b:Nat)(H:Mo n):=gY b H∪aI univ∪B b H
def mark (b:Nat)(h q t:Real)(i:aG n):Real:=
 if i.card=b then 1 else if i.card=2 then 1-exp (t*h) else 1-exp (-(t*q))
lemma wh{h' q t:Real}(a:h'<=(0:Real))(d:0<=q)(e:0<=t)(v:d5 b H P)(hb:4<=b):
 w9 (mark (n:=n) b h' q t) (aA (H∪P)) (all b H):=by
 have w (i:aG n):0<=mark b h' q t i∧mark b h' q t i<=1:=by
  unfold mark;have g:=ZL (XP e a);have r:=ZL (ZF (ak e d));split_ifs<;>constructor<;>linarith[iB (t*h'),iB (-(t*q))]
 refine⟨λ i _=>w i,?_⟩;intro i m;have r:1<=Lw (f4 (aA (H∪P)) i).card:=po (by norm_num)
 by_cases k:#i=b
 ·have y:i∈gY b H:=by
   rcases je m with j|j
   ·rcases je j with l|l
    ·exact l
    have:=(jc l).2;omega
   have:=(jc j).2;omega
  have z:0<(f4 (aA (H∪P)) i).card:=
   Zf (sdiff_nonempty.mpr (v i y))
  rw[mark,aZ k,Wc];have y:1<Lw (f4 (aA (H∪P)) i).card:=one_lt_pow₀ (by norm_num) z.ne'
  exact(one_div_lt_one_div_of_lt (by norm_num) y).trans_eq (by norm_num)
 apply lt_of_le_of_lt (eT (w i).1 (show p (aA (H∪P)) i<=1 from
  (bV (by norm_num) r).trans (by norm_num)))
 rw[mark,bA k];split<;>exact sub_lt_self _ (iB _)
lemma raw(G:eN n)(i:aG n):
 l6 (f4 ∅ i) G=if jU G i then 1 else 0:=by
 have e:jU G i↔aI i⊆off G:=by
  simpa[gB,aA,off] using gO G {i}
 by_cases h:jU G i<;>simp[l6,f4,<-e,h]
lemma JB(w:aG n->Real)(S:Lf n)(G:eN n)(x:Real)
 (h:∀i∈S,w i=1-exp x):wtG w ∅ S G=exp (x*num S (jU G)):=by
 rw[L7,XV,my,wtG];refine prod_congr rfl λ i m=>?_;rw[fac,h i m,raw];split<;>simp
lemma G8(hf:(dE b H).Nonempty)(G:eN n)(a:gB G H):
 (∀i∈gY b H,¬jU G i)↔dW b G=H:=by
 obtain⟨D,y⟩:=hf;have e:dW b D=H:=(jb y).2;constructor
 ·intro t
  apply Yi
  ·intro i h
   by_contra k;exact t i (ka ⟨famSub _ _ h,k⟩) (jb h).2.2
  intro i m;exact kb ⟨hR _,(jb (e.symm ▸ m:i∈dW b D)).2.1,a i m⟩
 intro z i m l;obtain⟨k,r⟩:=ja m;apply r;rw[<-z];exact kb ⟨hR _,(jc k).2,l⟩
lemma G9(hf:(dE b H).Nonempty)(hb:4<=b)(h q t:Real)
 (G:eN n)(a:gB G H):
 wtG (mark b h q t) ∅ (all b H) G=
 if dW b G=H then exp (t*tD (aI univ) (B b H) h q 0 G) else 0:=by
 let w:aG n->Real:=mark b h q t;have d i (m:i∈gY b H):#i=b:=(jc (ja m).1).2;have y i (m:i∈aI (univ:aG n)):#i=2:=(jc m).2;have r i (m:i∈B b H):#i=b-1:=(jc m).2;have l:Disjoint (gY b H) (aI univ):=by
  exact Zd λ i m k=>by have:=d i m;have:=y i k;omega
 have v:Disjoint (gY b H∪aI univ) (B b H):=by
  apply Zd;intro i m k;have:=r i k;rcases je m with z|z
  ·have:=d i z;omega
  have:=y i z;omega
 have e:wtG w ∅ (gY b H) G=if dW b G=H then 1 else 0:=by
  simp only[<-G8 hf G a,wtG];split
  next k=>exact prod_eq_one λ i m=>by simp[fac,raw,k i m]
  next k=>
   push Not at k
   obtain⟨i,m,g⟩:=k;exact prod_eq_zero m (by simp[fac,w,mark,raw,g,d i m])
 have j:=JB w (aI univ) G (t*h) λ i m=>by simp[w,mark,y i m,show 2≠b by omega]
 have k:=JB w (B b H) G (-(t*q)) λ i m=>by
  simp[w,mark,r i m,show b-1≠b by omega,show b-1≠2 by omega]
 unfold wtG at e j k;rw[all,wtG,prod_union v,prod_union l,e,j,k];split
 ·rw[Wc,<-lB,tD]
  congr 1;ring
 simp
def vol (b:Nat)(H P:Mo n)(h q t:Real):=
 Z (mark b h q t) (aA (H∪P)) (all b H)
lemma ratio(hf:(dE b H).Nonempty)(hb:4<=b)(P:Lf n)(h q t:Real):
 (∑G∈dE b H,gated P (λ G=>exp (t*tD (aI univ) (B b H) h q 0 G)) G)=
 cI (aA (H∪P))*vol b H P h q t:=by
 have f:=xS (mark b h q t) ∅ (all b H) (cR (H∪P));rw[empty_union] at f;rw[vol,<-f,dE,fiber,bv];refine aX rfl λ G _=>?_;by_cases m:gB G H
 ·rw[G9 hf hb _ _ _ _ m]
  have l:aA (H∪P)⊆off G↔gB G P:=by rw[off,<-gO,Wl];simp[m]
  simp only[gated,l6,l];split_ifs<;>ring
 have a:dW b G≠H:=by
  intro e;apply m;rw[<-e];exact λ i j=>(jb j).2.2
 have k:¬aA (H∪P)⊆off G:=by rw[off,<-gO,Wl];simp[m]
 simp[l6,k,a]
def tilt (b:Nat)(H:Mo n)(h q l t:Real)(G:eN n):=
 t*tD (aI univ) (B b H) h q l G
lemma KI(hf:(dE b H).Nonempty)(hb:4<=b)(P:Lf n)(h q l t:Real)
 (z:0<vol b H P h q t)(y:0<vol b H ∅ h q 0):
 log (mg b H P (tilt b H h q l t))=t*l-
  (#(aA (H∪P)):Real)*log 2+log (vol b H P h q t)+
  (#(aA H):Real)*log 2-log (vol b H ∅ h q 0):=by
 have u:tilt b H h q l t=λ G=>t*tD (aI univ) (B b H) h q 0 G+t*l:=by
  funext G;unfold tilt tD;ring
 have a:=ratio hf hb ∅ h q 0;simp only[eL,nL,gated,show ∀G:eN n,gB G ∅ by simp[gB],
  if_true,qS,aD,XQ,Vb] at a
 have b0 (T:Lf n):0<cI T:=by unfold cI Lw;positivity
 have c (T:Lf n):log (cI T)=-((#T:Real)*log 2):=by
  rw[cI,Lw,eZ,lF,hL]
 rw[u,s8,mg,av,ratio hf hb,a,fj (kL (lQ (b0 _) z) (lQ (b0 _) y)).ne' (iB _).ne',nj,
  ko (lQ (b0 _) z).ne' (lQ (b0 _) y).ne',
  fj (b0 _).ne' z.ne',fj (b0 _).ne' y.ne',c,c]
 ring
def oZ (b:Nat)(H P:Mo n)(h q l t:Real)(R:Real->Prop):Prop:=
 let A:=all b H
 let F:=aA (H∪P)
 let w:=mark (n:=n) b h q t
 let u:=mark (n:=n) b h q 0
 ∃ S⊆A,∃ T⊆A,∀ y z:Real,
  low w F A S<=y->y<=high w F S->
  low u (aA H) A T<=z->z<=high u (aA H) T->
  R (t*l-((aA (H∪P)).card:Real)*log 2+((aA H).card:Real)*log 2+y-z)
lemma u8{h q l t:Real}{R:Real->Prop}(hf:(dE b H).Nonempty)(hb:4<=b)
 (a:h<=0)(d:0<=q)(e:0<=t)(v:d5 b H P)(c:oZ b H P h q l t R):
 R (log (mg b H P (tilt b H h q l t))):=by
 have u:d5 b H ∅:=(oN hf _).mpr (by
  obtain⟨G,g⟩:=hf;exact⟨G,g,by simp[gB]⟩)
 have i:=wh a d e v hb;have j:=wh a d lf u hb;rw[KI hf hb _ _ _ _ _ (xa i Subset.rfl) (xa j Subset.rfl)];obtain⟨S,s,T,r,c⟩:=c;obtain⟨x,y⟩:=zW i s;obtain⟨z,g⟩:=zW j r;rw[Vb] at j;simp only[Vb] at z g;have k:=c _ _ x y z g;apply Eq.mpr _ k;congr 1;unfold vol;rw[Vb];ring
def JS (b k:Nat)(H:Mo n)(j:Nat)(r:fB):=
 let c:=b-1
 let m:=(r c:Real)
 let V:=nu (cC H).card c
 let W:=nu (n-b*j) c
 let N:=d n
 let f:=dD c r
 let q:=m/V
 let h:=2*(q*V*d c-f)/N
 let l:=-q*(b*nu n b-V)-h*(N/2)
 let T:=sparseTrial b k H j r
 let a:=-f*log 2-m*n/pwr c
 let v:=f^2/N+m^2/W
 (∀ i∈T.C,d5 b H i.2->
   oZ b H i.2 h q l 1 (λ y=>log (1-ε/2)+(a-v/2)<=y) ∧
   oZ b H i.2 h q l (1+10/bE n (249/1000)) (λ y=>y<=log (ε/2)+(a-v/2)+10)) ∧
 ∀ i∈T.C,∀ j∈T.C,¬T.near i j->d5 b H (i.2∪j.2)->
   let I:=dS i.2 j.2
   let J:=bigJ c i.2 j.2
   oZ b H (i.2∪j.2) h q l 2 λ y=>
    y<=(-(2*f-I))*log 2-(2*m-2*J)*n/pwr c-2*f/N*(2*f-I)+2*f^2/N-2*m^2/W+2*q*J+log (1+ε)
def KJ:=Reg λ n b x=>∀ k (H:Mo n),kU n k->(dE b H).Nonempty ->
 (x<=996/1000->∀ j r,mI b k H j r->JS b k H j r)
lemma g4{x:Real}(h:bs n b x):4<=b:=by exact_mod_cast (show(4:Real)<=b by linarith[h.bL.1,(dN h.big).1])
lemma g5{x:Real}(h:bs n b x):0<(n:Real):=by linarith[(bw h).1]
lemma xd(s:KJ):neededThin:=by
 filter_upwards[s] with n r';intro b x p k H z hf u j r y;have hb:=g4 p
 have t:=oF (c:=b-1) (by omega) r
  (show 0<=nu #(cC H) (b-1) by unfold nu;positivity) (Or.inl rfl) n
 obtain⟨a,d⟩:=r' b x p k H z hf u j r y;unfold rC estimate;simp only[mY,hO];constructor
 ·intro i m v
  obtain⟨c,e⟩:=a i m v;have g:=u8 hf hb t.1 t.2 (by norm_num) v c
  have l:=u8 hf hb t.1 t.2 (by unfold bE;positivity) v e
  unfold tilt at g;simp only[Wc] at g;exact⟨g,l⟩
 intro i m j w q v;have g:=u8 hf hb t.1 t.2 (by norm_num) v (d i m j w q v)
 unfold tilt at g;simpa only[lE,B] using g
variable {x:Real}
def nT (b:Nat)(i j:aG n):=if nA i j then eo b (j∩i).card else 0
lemma rE(b:Nat)(i j:aG n):0<=nT b i j:=by
 unfold nT;split
 ·unfold eo cx;positivity
 exact lf
lemma links(h:bs n b x)(u:x<=996/1000)(a:#i=b)
 (s:S⊆gU n b):(∑j∈S,nT b i j)<=Ln n b:=by
 refine(ao s (λ j _ _=>rE b i j)).trans ?_;unfold nT;rw[<-bv];exact layerSum h u a
lemma p7(h:bs n b x)(u:x<=996/1000):
 cx b<=Ln n b∧Ln n b<=1/2:=by
 have v:0<=Ln n b:=by unfold Ln bE;positivity
 refine⟨?_,by linarith only[tailSmall h u,aW (bw h).2.2.2.2.1 v]⟩
 have d0:(3:Real)<=b:=by linarith[h.bL.1,(dN h.big).1]
 have r:(b:Real)<=d b:=by unfold d;rw[cG];nlinarith
 have e:=(dN h.big).2.2.2.2;have m:=(bw h).1;refine lt (b:=bE n (-997/1000)) ?_ (Xo
  (by unfold bE;positivity) (by linarith))
 apply(fD (cE _) (jX (by linarith) _)).mp
 rw[cx,eX (by norm_num),eX (show 0<(n:Real) by linarith)]
 linarith only[e,h.big,aW (h.bL.1.trans r) Hd8]
lemma touch(r:f4 F j=aI j)(m:f4 (F∪aI i) j≠f4 F j):
 2<=#(j∩i):=by
 have k:f4 (F∪aI i) j=f4 F j\aI i:=by ext;simp[f4];tauto
 rw[k,r] at m;have v:¬Disjoint (aI j) (aI i):=λ h=>m (cj h);obtain⟨e,l,t⟩:=ZA v;rw[<-(jc l).2];exact aC (WH (jc l).1 (jc t).1)
lemma H0(r:f4 F j=aI j)(a:#j=b):
 p (F∪aI i) j=eo b #(j∩i):=by
 have k:f4 (F∪aI i) j=f4 F j\aI i:=by ext;simp[f4];tauto
 have e:aI i∩aI j=aI (j∩i):=by
  ext u;simp only[aI,ah,aR,gK];tauto
 have s:=(aC (show aI i∩aI j⊆aI j from cO));rw[p,k,r,cI,Lw,kH,eZ,<-fH,<-kz Hd1,
  gX s,e,neg_sub,Wz,kV,hN Hd0]
 simp[eo,cx,d,aI,a]
lemma yF(h:bs n b x)(u:x<=996/1000)
 (s:S⊆gU n b)(w:aG n->Real)
 (d:∀i∈S,f4 F i=aI i)(a:∀i∈S,w i=1):
 high w F S<=-(#S:Real)*cx b+3*nu n b*Ln n b:=by
 have y (i) (m:i∈S):#i=b:=(jc (s m)).2;have pp (i) (m:i∈S):p F i=cx b:=by rw[p,d i m,<-fS (y i m)]
 obtain⟨c,t⟩:=p7 h u;have z:=cE b;have r (i) (m:i∈S):bill w F (aI i) S<=2:=by
  have o:(∑j∈S,charge w F (aI i) j)<=
   ∑j∈S,((if j=i then 1 else 0)+nT b i j):=by
   refine aE λ j e=>?_;unfold charge;split
   ·exact dX (by split<;>norm_num) (rE ..)
   next k=>
    rw[a j e,Wc];by_cases l:j=i
    ·rw[aZ l,l]
     have v:f4 (F∪aI i) i=∅:=Zx gP;rw[p,v,cI,Lw,dY,fY,div_one];exact bJ (rE ..)
    rw[bA l,ir,nT,aZ (show nA i j from⟨l,touch (d j e) k⟩)];exact(H0 (d j e) (y j e)).le
  rw[aH,sum_ite_eq' _ i (λ _=>(1:Real)),aZ m] at o;unfold bill;linarith only[o,t,links h u (y i m) s]
 have q (i) (m:i∈S) (j) (l:j∈S) (ne:j≠i):hi w F S i j<=
  6*cx b*nT b i j:=by
  rw[hi,pp i m,a i m,Wc];apply(bW (show 0<1-cx b by linarith)).mpr
  unfold top;split
  ·rw[ei]
   exact ak (ak (by positivity) (rE ..)) (by linarith)
  next k=>
   have f:cx b<=p (F∪aI i) j:=by rw[<-pp j l];exact pd ..
   rw[a j l,Wc,pp j l,nT,aZ (show nA i j from⟨ne,touch (d j l) k⟩),
    <-H0 (i:=i) (d j l) (y j l)]
   have v:=p0 (F∪aI i) j;have w':=bj (r j l) z.le;linarith only[bj w' z.le,bj f z.le,bj (c.trans t) (ak z.le v),ak z.le v]
 have k:(∑i∈S,∑j∈S,if i=j then 0 else up w F S i j)<=
  ∑_∈S,6*cx b*Ln n b:=by
  refine aE λ i m=>lt ?_ (bj (links h u (y i m) s) (by positivity))
  rw[XV];refine aE λ j l=>?_
  split
  ·exact ak (by positivity) (rE ..)
  next g=>
   have e:nT b i j=nT b j i:=by simp[nT,nA,g,(Ne.symm g),cU]
   exact max_le (q i m j l (Ne.symm g)) (by rw[e];exact q j l i m g)
 have v:(∑i∈S,cost w F i)<=∑_∈S,-cx b:=by
  refine aE λ i m=>?_;rw[cost,pp i m,a i m,Wc];linarith only[cX (show 0<1-cx b by linarith)]
 rw[qS,aD] at v k;unfold high nS;rw[<-μeq];linarith only[v,k,aW (Zh (aC s))
  (show 0<=cx b*Ln n b by exact ak z.le (z.le.trans c))]
lemma cleanLoss(h:bs n b x)(u:x<=996/1000)(a:Ll n b H):
 nu n b<=#(O5 b H univ)*cx b+4*nu n b*Ln n b:=by
 let U:=gU n b;let T:=O5 b H univ;let L:=λ i j:aG n=>(if j=i then cx b else 0)+nT b i j;have z:=cE b;have d i j:0<=L i j:=dX (by split<;>positivity) (rE ..)
 have k:(∑j∈U\T,cx b)<=∑j∈U,∑i∈H,L i j:=by
  refine lt ?_ (ao (show U\T⊆U from ss)
   (λ j _ _=>WU λ i _=>d i j))
  refine aE λ j m=>?_;obtain⟨p,r⟩:=ja m;have v:¬Disjoint (aI j) (aA H):=λ e=>r (kb ⟨p,e⟩);obtain⟨e,o,w⟩:=ZA v;obtain⟨i,t,f⟩:=Za w;refine lt ?_ (gD (f:=λ i=>L i j) (λ i _=>d i j) t);by_cases l:j=i
  ·simp only[L,aZ l]
   exact bJ (rE ..)
  have y:nA i j:=by
   refine⟨l,?_⟩;rw[<-(jc o).2];exact aC (WH (jc o).1 (jc f).1)
  simp only[L,bA l,ir,nT,aZ y,eo];exact gy z.le (He5 (by norm_num) (YN _))
 obtain⟨c,t⟩:=p7 h u;have f:(∑i∈H,∑j∈U,L i j)<=∑_∈H,2*Ln n b:=by
  refine aE λ i m=>?_;have q:=(a.2.1 i m).1;have y:i∈U:=kc ⟨bT _,q⟩;unfold L;rw[aH,sum_ite_eq' _ i (λ _=>cx b),aZ y];linarith only[c,links h u q (Subset.refl U)]
 rw[fE] at k;have s:T⊆U:=aJ _ _;have g:=io s (f:=λ _=>cx b);rw[qS,aD] at f;have r:=k.trans f;rw[qS,aD] at r;simp only[qS,aD] at g;rw[show(#U:Real)*cx b=nu n b from μeq n b] at g;linarith only[r,g,aW a.1 (z.le.trans c)]
lemma wo(h:bs n b x)(u:x<=996/1000)(a:Ll n b H)
 (l q:Real):
 ∃T⊆all b H,high (mark b l q 0) (aA H) T<=-nu n b+7/10000:=by
 let T:=O5 b H univ;have s:T⊆gU n b:=aJ _ _;have y i (m:i∈T):#i=b:=(jc (s m)).2;have k i (m:i∈T):f4 (aA H) i=aI i:=
  cj (jb m).2
 refine⟨T,?_,?_⟩
 ·intro i m
  refine dG _ (dG _ (ka ⟨s m,?_⟩));intro v;have e:aI i⊆aA H:=gQ aI v;have p:0<#(aI i):=by
   rw[aI,aP,y i m];exact fF (bw h).2.1
  obtain⟨j,r⟩:=Ze p;exact Zc (jb m).2 r (e r)
 have j:=yF h u s (mark b l q 0) k (λ i m=>by rw[mark,aZ (y i m)])
 linarith only[j,cleanLoss h u a,tailSmall h u]
lemma tK(h:bs n b x)(u:x<=996/1000)(hf:(dE b H).Nonempty)
 (l q:Real):
 let S:=gY b H;
 -nu n b-2/10000-4*(∑i∈S,(p (aA H) i-cx b))<=
  low (mark b l q 0) (aA H) (all b H) ∅:=by
 intro S;have b0:=g4 h;let w:aG n->Real:=mark b l q 0;have e:S⊆all b H:=fK.trans fK;have a:(∑i∈all b H,cost w (aA H) i)=∑i∈S,cost w (aA H) i:=by
  refine(dT e ?_).symm;intro i m k;have y:#i≠b:=by
   rcases je m with t|t
   ·have:=(jc ((je t).resolve_left k)).2;omega
   have:=(jc t).2;omega
  simp[cost,w,mark,y]
 have v:d5 b H ∅:=(oN hf _).mpr (by
  obtain⟨G,g⟩:=hf;exact⟨G,g,by simp[gB]⟩)
 rw[low,a];simp only[nS,WM,Vg,hO];have z:=cE b;obtain⟨c,t⟩:=p7 h u;have s:S⊆gU n b:=ss;have r:(∑i∈S,-cost w (aA H) i)<=
  ∑i∈S,(cx b*(1+2*Ln n b)+4*(p (aA H) i-cx b)):=by
  refine aE λ i m=>?_;have y:=v i m;rw[Vb] at y;have cl:cx b<=p (aA H) i:=by
   rw[fS (jc (s m)).2];apply bV (by unfold Lw;positivity)
   exact fT (by norm_num) (aC ss)
  have d:p (aA H) i<=1/2:=by
   apply bV (by norm_num)
   have g:0<#(f4 (aA H) i):=Zf (sdiff_nonempty.mpr y);simpa[Lw] using (fT Hd2 (show 1<=#(f4 (aA H) i) from g))
  have g:0<1-p (aA H) i:=by linarith
  rw[cost,show w i=1 by rw[show w=mark b l q 0 from rfl,mark,
   aZ (jc (s m)).2],Wc]
  refine lt (b:=p (aA H) i+2*p (aA H) i^2) ?_ ?_
  ·apply gs _ g
   have j:=pO g Vh;rw[mY] at j;linarith only[j,bj d (bH (p (aA H) i))]
  nlinarith only[bj c z.le,cl,d,aW (show p (aA H) i+cx b<=1 by linarith)
   (ZH cl)]
 rw[jn,aH,qS,aD,<-XV] at r;have k:(#S:Real)*cx b<=nu n b:=by rw[<-μeq];exact aW (Zh (aC s)) z.le
 linarith only[r,k,aW k (z.le.trans c),tailSmall h u]
end
end ThinCalc
end
end OMA.S_erdos_1156.PlantCalc
end

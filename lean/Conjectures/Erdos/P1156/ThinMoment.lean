import Conjectures.Erdos.P1156.Trials

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace P1156NamesThinMoment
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
end P1156NamesThinMoment

section
open OMA.S_erdos_1156 renaming Fam->Mo
open Finset renaming mem_filter->ac,mem_sdiff->ag,mem_powersetCard->ah,sum_le_sum_of_subset_of_nonneg->ao,card_le_card->aC,sum_le_sum->aE,sum_add_distrib->aH,filter_subset->aJ,eq_of_subset_of_card_le->aL,inter_subset_left->aN,sdiff_subset->aO,card_powersetCard->aP,disjoint_iff_inter_eq_empty->aQ,mem_inter->aR,sum_congr->aX,disjoint_left->bg,sum_filter->bv,card_fin->bB,sum_sub_distrib->bC,powersetCard_mono->bD,mem_union->bF,mem_image->bG,mem_biUnion->bN,card_sdiff_add_card_inter->bO,subset_univ->bT,union_biUnion->bX,sdiff_eq_self_of_disjoint->cj,card_union_add_card_inter->cA,not_disjoint_iff->cD,mem_union_right->cF,inter_subset_right->cO,card_union_of_disjoint->cQ,inter_comm->cU,card_pos->cZ,sdiff_subset_sdiff->dk,mem_union_left->dG,induction_on->dH,singleton_subset_iff->dJ,card_union_le->dK,ext_iff->dO,card_insert_of_notMem->dR,sum_subset->dT,card_sdiff_of_subset->dV,card_empty->dY,mem_singleton->eg,card_biUnion_le->ek,card_erase_of_mem->eB,sdiff_eq_empty_iff_subset->eE,filter_mem_eq_inter->eH,not_disjoint_iff_nonempty_inter->eM,disjoint_union_right->eQ,inter_subset_inter->eR,mem_erase->eW,card_image_of_injOn->eY,mem_Icc->fo,subset_insert->fC,sum_comm->fE,inter_eq_right->fJ,subset_union_left->fK,sum_union_inter->fP,erase_subset->fV,sum_filter_add_sum_filter_not->gi,card_singleton->gj,mem_powerset->gw,card_eq_zero->gx,card_le_univ->gA,single_le_sum->gD,sum_eq_zero->gF,mem_product->gJ,subset_inter_iff->gK,mem_insert->gM,subset_union_right->gP,subset_biUnion_of_mem->gQ,not_nonempty_iff_eq_empty->gT,sum_image->gV,sum_fiberwise_of_maps_to->hH,mem_univ->hR,mem_image_of_mem->hS,sum_sdiff->io,card_biUnion->iC,insert_subset->iH,sum_eq_single_of_mem->iO,card_le_one->iQ,card_product->iT,card_image_le->iX,mem_insert_self->iZ,sum_neg_distrib->jn,mem_singleton_self->jy,subset_iff->jB,card_filter_le->jG,card_filter_add_card_filter_not->jJ,sdiff_union_of_subset->jL,sum_boole->jM,filter_subset_filter->jS,empty_subset->kq,insert_erase->kv,mem_range->ky,prod_const->kB,sdiff_sdiff_eq_self->kE,card_sdiff->kH,eq_empty_of_forall_notMem->kK,mem_insert_of_mem->kM,card_univ->kT,sum_union->kX,card_pair->kZ,card_le_card_of_injOn->lI,sum_div->lS,prod_pow_eq_pow_sum->lU,sum_pos->mh,notMem_erase->mE,union_subset->mN,card->mP
open Fintype renaming card->iE,card_fin->kW
open List renaming mem_append->aF,mem_filter->aK,mem_toFinset->bx,mem_map->ck,mem_cons_of_mem->cB,filter_append->dB,sum_toFinset->dL,mem_cons_self->dP,cons_append->fA,mem_append_left->gq,map_cons->gH,sum_cons->gI,sum_nonneg->gW,nodup_append->hE,mem_of_mem_erase->iI,filter_filter->jz,nil_append->jY,map_map->kx,prod_toFinset->kG,append_assoc->kO,filter_true->lh,sum_eq_zero->li,nodup_cons->lH,mem_append_right->lJ,erase_cons_tail->lO,map_congr_left->lV,filter_eq_self->lW,filter_cons->mO,map_append->mV,sum_append->mW,mem_cons->nD,map->nO
open Nat renaming cast_le->aB,cast_choose_two->cG,choose_le_choose->cH,sub_le->cJ,choose->cS,cast_add->dI,mul_le_mul_left->eI,cast_pos->eJ,choose_le_pow->fd,cast_sum->fu,choose_pos->fF,eq_zero_of_not_pos->fN,choose_succ_right_eq->fX,choose_succ_succ->fZ,pow_le_pow_left->gv,cast_zero->gE,cast_sub->gX,choose_mul->hZ,mul_le_mul->ig,choose_eq_zero_of_lt->iW,pos_of_ne_zero->jA,factorial_mul_descFactorial->jK,choose_one_right->jT,choose_symm->jV,pow_sub_le_descFactorial->jW,add_le_add_left->jZ,cast_one->kj,cast_mul->ku,add_sub_cancel->kA,add_le_add->kD,add_sub_of_le->kN,descFactorial_le_pow->kQ,factorial->kR,card_Icc->lq,le_mul_of_pos_left->lD,zero_le->lK,mul_le_mul_right->lM,pow_le_pow_right->lN,card_Ico->mC,lt_succ_of_le->mJ,le_of_lt_succ->mL,le_succ->mQ,one_le_cast->mR,cast_succ->nB,sub_self->nG
open OMA.S_erdos_1156 renaming inside->aA,Block->aG,pairs->aI,tiny->aV,mulR->aW,free->aY,mulL->bj,RangeOK->bs,nuSize->bw,powN->bE,theta->bS,coin->cx,leftV->cC,coinPos->cE,fair->cI,inside_sub->cR,tiny_pow->cW,denseTrial->dA,edgesIn->dD,fibers->dE,shapes->dF,largeScale->dN,Ipair->dS,localTheta->dU,family->dW,condWt->eo,disj->ev,countIn->ey,ordinary->eF,cancelR->eG,Graph->eN,unionV->fz,Profile->fB,Thick->fQ,roundBounds->fR,coinEq->fS,powR->fT,cancelL->gs,proper->gB,proper_iff->gO,admissS->gR,Item->gS,universeB->gU,tests->gY,frac->iy,exceptional->iA,partWeight->iF,admB->iU,expInc->jv,star->jN,penalty->jQ,packs->jR,indep->jU,powL->kI,bins->kJ,Base->kU,component->kY,L40_s3->lL,normalizer->lY,tokens->lZ,Thin->mI,bias->ny,linked->nA,available->nF,Params->nH,Stats->nK,capOK->nN
open Real renaming log_le_sub_one_of_pos->cX,log_rpow->eX,add_one_le_exp->fg,log_mul->fj,log_le_log_iff->fD,rpow_natCast->fH,log_two_gt_d9->gG,log_le_log->gL,log_two_lt_d9->hI,log_pow->hL,rpow_add->hN,exp_pos->iB,exp_le_one_iff->jH,rpow_pos_of_pos->jX,log_div->ko,rpow_neg->kz,log_nonneg->lA,exp_add->lB,log_inv->lF,exp_sum->my,rpow_def_of_pos->mU,log_one->mY,exp_neg->nh,log_exp->nj,one_le_exp_iff->nx,exp_zero->nL
open Set renaming InjOn->gr,MapsTo->lX,Icc->nJ
open P1156NamesThinMoment (ak aD aM aT aZ bk bA bH bI bJ bV bW bZ cr cK cY du dC dQ dX dZ ei ej es eD eK eL eO eS eT eV eZ fy fG fI fO fU fW fY gy gC gN gZ hJ hO ik ir ix iG iJ iK iL iV jq jC jD jE jF jI jO jP kF kL kP kV lC lE lG lQ mA mB mG mH mM mX nr nI)
open Finset renaming sum_const->M3,mul_sum->M4,sum_mul->M5,sum_nonneg->M6,mem_Icc->M7
open P1156NamesThinMoment (M9 N1 N2 N3 N4 N5 N6 N7 N8 N9 O1 O2 O3)
open OMA.S_erdos_1156 renaming castNN->O4,clean->O5
namespace OMA.S_erdos_1156.PlantCalc
open Real Finset Filter Classical
noncomputable section
open OMA.S_erdos_1156 renaming Fam->Lf,regular->Ll,tailB->Ln,matchings->Lr,sparseTrial->Lu,pwr->Lw
namespace ThinCalc
open OMA.S_erdos_1156.PlantCalc.ThinCalc renaming f4->LA,nS->LB,charge->LD,mark->LF
section
variable {n b k j c M R:Nat}{x:Real}{r:fB}{H P:Lf n}
def rF(b k:Nat)(H:Lf n)(j:Nat)(r:fB):=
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
 let a:=-f*log 2-m*n/Lw c
 let v:=f^2/N+m^2/W
 (∀i∈T.C,d5 b H i.2->
  oZ b H i.2 h q l 1 (λ y=>log (1-ε/2)+(a-v/2)<=y)∧
  oZ b H i.2 h q l (1+10/bE n (249/1000)) (λ y=>y<=log (ε/2)+(a-v/2)+10))
def xf:=Reg λ n b x=>∀k (H:Lf n),kU n k->(dE b H).Nonempty ->
 (x<=996/1000->∀j r,mI b k H j r->rF b k H j r)
set_option maxHeartbeats 1600000 in
lemma Vj(a:bs n b x)(u:x<=996/1000):
 let z:=bE n (-1/750);let μ:=nu n b
 10^9*(b:Real)^4*z<=1∧1<=μ*z∧μ<=n*z∧
 (n:Real)<=μ*bE n (249/1000)^2*z∧(n:Real)*μ<=2*b^2*nu n (b-1):=by
 intro z μ;obtain⟨nn,hb,bn,_,_,_,_⟩:=bw a;have np:0<(n:Real):=by linarith
 have bp:(1:Real)<=b:=by exact_mod_cast (show 1<=b by omega)
 have nb:b<=n:=by exact_mod_cast (show(b:Real)<=n by linarith)
 have p:(0:Real)<b:=by linarith
 have h:(n:Real)^2<=2*b^2*Lw (b-1):=by
  have g:g n*log 2=2*log n-2*log (L n)-2*log 2:=by
   unfold g;rw[nI,nI,bI _ (by linarith[gG]),
    aT,<-(dN a.big).2.2.2.2]
  unfold Lw;apply(fD (by positivity) (by positivity)).mp
  rw[fj (by positivity) (by positivity),fj (by norm_num) (by positivity),
   hL,hL,hL,gX (by omega),no]
  push_cast;have l:=gL (show 0<L n by linarith[(dN a.big).1])
   (show L n<=b by linarith[a.bL.1,(dN a.big).1])
  linarith only[l,g,aW a.gap.1 Hd8,gG]
 refine⟨?_,?_,?_,?_,?_⟩
 ·unfold z bE
  apply(fD (by positivity) Vh).mp
  rw[mY,fj (by positivity) (by positivity),fj (by positivity) (by positivity),
   hL,hL,eX np]
  push_cast;linarith only[(bsmall a).2,a.big,Xv Hd3]
 ·unfold μ z
  rw[a.mean,bE,bE,<-hN np];exact He5 (by linarith) (by linarith[a.lo])
 ·unfold μ z
  rw[a.mean,bE,bE,cY (n:Real),<-Wo np.ne'];exact jv (by linarith) (by linarith)
 ·unfold μ z
  rw[a.mean,bE,bE,bE,<-rpow_mul_natCast np.le,<-hN np,<-hN np];simpa using jv (by linarith:(1:Real)<=n)
   (by push_cast;linarith[a.lo]:(1:Real)<=x+249/1000*↑(2:Nat)+-1/750)
 have e:μ*b*Lw (b-1)=nu n (b-1)*((n:Real)-(b-1:Nat)):=by
  have i:=bZ (Nat.cast:Nat->Real) (fX n (b-1));rw[Yh (by omega),ku,ku,gX (by omega)] at i
  have d':-d b+((b-1:Nat):Real)=-d (b-1):=by
   unfold d;rw[cG,cG,gX (by omega),no]
   ring
  unfold μ nu Lw;rw[<-fH,show ∀a b c e:Real,a*b*c*e=a*c*(b*e) by intros;ring,
   <-hN Hd0,d',i]
  ring
 have j:μ*Lw (b-1)<=nu n (b-1)*n:=by
  linarith only[e,bj bp (show 0<=μ*Lw (b-1) by unfold μ nu Lw;positivity),
   ak (show 0<=nu n (b-1) by unfold nu;positivity) (YN (b-1))]
 apply eG _ np;linarith only[bj h (show 0<=μ by unfold μ nu;positivity),bj j (bH (b:Real))]
lemma Vk(a:bs n b x)(u:x<=996/1000)(p:mI b k H j r)
 (w:P∈Lr H j):
 let R:=#(cC H);let M:=n-b*j
 R<=M∧(M:Real)-R<=2*b*nu n b*bE n (-1/750)∧
 b<=R∧0<nu R (b-1)∧nu n (b-1)<=2*nu R (b-1):=by
 intro R M;have g:=p.2.2.1.1;obtain⟨s,h,d'⟩:=jb w;have i:=Zm s;have e:#(fz P)=b*j:=by
  rw[fz,iC (show(P:Set (aG n)).PairwiseDisjoint id from d'),
   aX (s₁:=P) (f:=λ U=>#(id U)) (g:=λ _=>b) rfl (λ U hu=>(g.2.1 _ (i hu)).1)]
  simp[h,cY]
 have y:#(fz H)<=n:=by simpa using gA (fz H)
 have t:b*j<=#(fz H):=e ▸ aC (show fz P⊆fz H by
  intro v hv;obtain⟨U,hU,hv⟩:=Za hv;exact Zb ⟨U,i hU,hv⟩)
 have l:R=n-#(fz H):=by rw[show R=#(cC H) from rfl,cC,
  dV (bT _),bB]
 have q:(n:Real)-R<=2*aV n*nu n b:=by
  rw[l,gX y];linarith only[ZS g (Subset.refl H),bk g.1 a.small.2.1 (YN _)
   (show 0<=2*nu n b by unfold nu;positivity)]
 obtain⟨_,v,m,_⟩:=Wx a u q;refine⟨by unfold M;omega,?_,?_,v,m⟩
 ·have jh:j<=#H:=h ▸ aC i
  have z:=p.2.2.2.2.2.1;rw[gX jh] at z;unfold M;rw[l,gX (t.trans y),ku,gX y];linarith only[ZS g (Subset.refl H),bj z (YN b)]
 have f:=a.small.2.2.2;have o:2*aV n*nu n b<=2*aV n^2*nu n b:=aW
  (by nlinarith) (show 0<=nu n b by unfold nu;positivity)
 exact_mod_cast (show(b:Real)<=R by linarith only[o,thinBudget a u,q,(bw a).2.2.1,YN (α:=Real) b])
lemma Vl{m:Real}(d:0<(M:Real))(h:c<=R)(s:R<=M)(v:0<nu R c)
 (p:0<=m)(t:m<=M):
 let q:=m/nu R c
 0<=q*m-m^2/nu M c∧q*m-m^2/nu M c<=q*c*((M:Real)-R+c):=by
 intro q;have vw:nu R c<=nu M c:=aW (Zh (cH c s)) (by positivity)
 have w:=v.trans_le vw;have m1:q*nu R c=m:=bI _ v.ne';have q0:0<=q:=YU p v.le;let y:=((M:Real)-R+c)/M;have a:1-y=((R:Real)-c)/M:=by unfold y;field_simp;ring
 have l:0<=1-y:=by rw[a];exact YU (ZH (Zh h)) d.le
 have e:(1-(c:Real)*y)*nu M c<=nu R c:=by
  refine lt (aW ?_ w.le) (ratioNu l (by rw[a,bI _ d.ne'];linarith))
  rw[Wz 1 y];refine lt ?_ (XZ (by linarith:-2<=-y) c)
  ring_nf;exact lf
 have ym:m*y<=(M:Real)-R+c:=by
  have u:0<=y:=YU (by linarith[show(R:Real)<=M from Zh s,YN (α:=Real) c]) d.le
  exact(aW t u).trans_eq (gZ _ d.ne')
 constructor
 ·rw[N4,bW w]
  linarith only[bj vw (ak q0 p),bZ (m*·) m1]
 rw[sub_le_comm,dC w];linarith only[bj e (ak q0 p),bZ (m*·) m1,
  bj ym (show 0<=q*c*nu M c by positivity)]
set_option maxHeartbeats 1600000 in
lemma Vm(a:bs n b x)(u:x<=996/1000)(p:mI b k H j r)
 (w:P∈Lr H j):
 let c:=b-1;let V:=nu #(cC H) c;let W:=nu (n-b*j) c;let m:=(r c:Real);let q:=m/V;let f:=dD c r;let T:=bE n (249/1000)
 0<d n∧q*V=m∧0<=q*m-m^2/W∧q*m-m^2/W<=1/1000∧
 10<=T∧100*(f^2/d n+q*m)<=T^2∧q<=1/4∧q^2*m<=1/100000:=by
 intro c V W m q f T;let z:=bE n (-1/750);let μ:=nu n b;obtain⟨nn,hb,_,_,mp,_,_⟩:=bw a;have np:0<(n:Real):=by linarith
 have bp:(1:Real)<=b:=by exact_mod_cast (show 1<=b by omega)
 have cb:(c:Real)<=b:=Zh (cJ _ _);have zp:0<z:=by unfold z bE;positivity
 have up:0<μ:=by unfold μ;linarith
 obtain⟨z1,z2,z3,z4,z5⟩:=Vj a u;obtain⟨s,g,y,v,o⟩:=Vk a u p w;change 10^9*(b:Real)^4*z<=1 at z1;change 1<=μ*z at z2;change μ<=n*z at z3;change (n:Real)<=μ*T^2*z at z4;change ((n-b*j:Nat):Real)-#(cC H)<=2*b*μ*z at g;obtain⟨m1,_,fp,f1⟩:=fR p.2.2.2.2.2.2.1 (show 1<=b-1 by omega)
 have M1:((n-b*j:Nat):Real)<=n:=Zh (cJ _ _);have m2:m<=n:=m1.trans M1;have m0:0<=m:=YN _;have q0:0<=q:=YU m0 v.le;have e:q*V=m:=bI _ v.ne';have l:((n:Real)^2)<=4*d n:=by rw[d,cG];nlinarith
 have d1:0<d n:=by nlinarith
 have f2:f<=(n:Real)*b:=f1.trans (bk M1 cb (YN _) np.le);have q1:q*μ<=4*b^2:=by
  apply gs _ np;linarith only[bj z5 q0,bj o (show 0<=q*b^2 by positivity),
   bj (e.le.trans m2) (bH (b:Real))]
 obtain⟨i,t⟩:=Vl (show(0:Real)<(n-b*j:Nat) from Zj (by omega))
  (show c<=#(cC H) from(cJ _ _).trans y) s v m0 m1
 refine⟨d1,e,i,t.trans ?_,?_,?_⟩
 ·have e1:((n-b*j:Nat):Real)-#(cC H)+c<=3*b*μ*z:=by
   linarith only[g,cb,bj z2 (YN b)]
  have e2:q*c<=q*b:=bj cb q0;change q*c*(((n-b*j:Nat):Real)-#(cC H)+c)<=1/1000;linarith only[bj e1 (show 0<=q*c by positivity),aW e2 (show 0<=(b:Real)*μ*z by positivity),
   aW q1 (show 0<=(b:Real)^2*z by positivity),z1]
 ·unfold T bE
  apply(fD (by norm_num) (by positivity)).mp
  rw[eX np];linarith only[a.big,Xv Hd3]
 have f3:f^2/d n<=4*b^2:=by
  rw[bW d1];linarith only[kI fp f2 2,aW l (bH (b:Real))]
 have h:(b:Real)^2<=(b:Real)^4:=fT bp (by decide)
 have k:10^6*(b:Real)^2*z<=1:=by linarith only[z1,aW h zp.le,ak (bH (b:Real)) zp.le]
 have t1:μ<=n:=by
  have j:1<=(b:Real)^2:=po bp;linarith only[z3,bj (show z<=1 by linarith only[k,aW j zp.le]) np.le]
 have b0:100*(f^2/d n+q*m)<=T^2:=by
  apply eG _ up;linarith only[aW f3 up.le,bj t1 (bH (b:Real)),bj m2 (ak q0 up.le),
   aW q1 np.le,bj z4 (bH (b:Real)),aW k (show 0<=μ*T^2 by positivity),
   show 0<=μ*T^2 by positivity]
 refine⟨b0,?_,?_⟩
 ·linarith only[bj z2 q0,aW q1 zp.le,k,q0]
 have tt:T^2<=μ*z:=by
  unfold T μ z bE;rw[a.mean,bE,<-rpow_mul_natCast np.le,<-hN np];exact jv (by linarith) (by push_cast;linarith[a.lo])
 have mt:100*(q*m)<=μ*z:=by linarith only[b0,tt,YU (bH f) d1.le]
 linarith only[bj mt q0,aW q1 zp.le,k,ak (bH q) m0]
lemma Vn{K:Nat}{U:aG n}(h:P∈dF U K c r)(u:gR H P):
 (#(aA P):Real)=dD c r∧Disjoint (aA H) (aA P):=by
 have y:Disjoint (aA H) (aA P):=by
  refine Zd λ e m l=>?_;obtain⟨i,a,t⟩:=Za m;obtain⟨j,b,d⟩:=Za l;have s:i∈kY H i:=kb ⟨a,Relation.ReflTransGen.refl⟩;have v:i⊆fz (kY H i):=gQ id s;have q:=aC (WH (jc d).1
   ((jc t).1.trans v))
  have:=q.trans ((u j b).2 i a);have:=(jc t).2;omega
 have g:=h;simp only[dF,kJ,ac] at g;have z:(P:Set (aG n)).PairwiseDisjoint aI:=by
  intro i a j b ne;refine Zd λ e m l=>?_;obtain⟨v,t⟩:=Ze (show 0<#e by rw[(jc m).2];decide)
  exact Zc (g.1.2.1 a b ne)
   ((jc m).1 t) ((jc l).1 t)
 refine⟨?_,y⟩;rw[aA,<-u6 h,iC z,fu];simp[aI,d]
lemma Vo{K:Nat}{U:aG n}(h:P∈dF U K c r)(u:gR H P):
 (#(aA (H∪P)):Real)=#(aA H)+dD c r:=by
 obtain⟨e,d⟩:=Vn h u;unfold aA at d e ⊢;rw[bX,cQ d,dI,e]
lemma Vp{y:Real}(p:0<=y)(h:y<=1/2):
 |log ((1+exp (-2*y))/2)-(-y+y^2/2)|<=2*y^3:=by
 let v:=exp (-y);let a:=(1-v)^2/(2*v);have vp:0<v:=iB _;have v0:1-y<=v:=by unfold v;linarith only[fg (-y)]
 have v1:v<=1:=ZL (by linarith)
 have v2:v*(1+y)<=1:=by
  linarith only[bj (fg y) vp.le,show v*exp y=1 by unfold v;rw[<-lB,XX,nL]]
 have k:0<=a:=by unfold a;positivity
 have r:a<=y^2/2+y^3:=by
  rw[show a=(1-v)^2/(2*v) from rfl,bW (by positivity)]
  linarith only[kI (ZH v1) (show 1-v<=y by linarith) 2,
   aW v0 (bH y),aW v0 (show 0<=y^3 by positivity),
   aW h (show 0<=y^3 by positivity)]
 have l:v*y^2/2<=a:=by
  unfold a;rw[dC (by positivity)]
  linarith only[kI (ak vp.le p) (show v*y<=1-v by linarith only[v2]) 2]
 have t:=pO (show 0<1+a by positivity) Vh
 rw[mY] at t;have o:=cX (show 0<1+a by positivity)
 have b:a<=y^2:=by linarith only[r,aW h (bH y)]
 have e:(1+exp (-2*y))/2=v*(1+a):=by
  rw[show -2*y=-y+-y by ring,lB]
  change (1+v*v)/2=_;unfold a;field_simp;ring
 rw[e,fj vp.ne' (by positivity),show log v=-y from nj _]
 apply He3.mpr;constructor<;>linarith only[t,o,r,l,bj o k,bj b k,aW b (bH y),
  aW h (show 0<=y^3 by positivity),aW v0 (bH y),show 0<=y^3 by positivity]
set_option maxHeartbeats 1800000 in
lemma Vq{N f y μ b n D z:Real}
 (np:0<n)(bp:1<=b)(mp:1<=μ)(nz:μ<=n*z)(zm:10^9*b^4*z<=1)
 (dp:0<=D)(dt:D<=2*μ*b^2)(fp:0<=f)(ft:f<=n*b)
 (sn:D+f<=N)(sq:n^2<=4*N)(yp:0<=y)(yl:y*N<=2*f):
 |(D+f)*(-2*y)+(N-(D+f))*log ((1+exp (-2*y))/2)-
  (-N*y-y*f+N*y^2/2)|<=1/1000:=by
 have big:10^9*b^4*μ<=n:=by
  linarith only[bj nz (show 0<=b^4 by positivity),aW zm np.le]
 have bn:10^9*b^3<=n:=by
  linarith only[big,bj mp (show 0<=b^4 by positivity),fT bp (by decide:3<=4)]
 have yn:y*n<=8*b:=by
  apply eG _ np;linarith only[bj sq yp,yl,ft]
 have yh:y<=1/2:=by
  apply eG _ np;linarith only[bn,yn,show b<=b^3 by simpa using fT bp (by decide:1<=3),bp]
 have yd:y*D*n<=16*b^4*μ:=by
  linarith only[aW yn dp,bj dt (show 0<=b by linarith),
   aW (fT bp (by decide:3<=4)) (show 0<=μ by linarith)]
 have yf:y^2*f*n<=64*b^3:=by
  linarith only[bj ft (show 0<=y^2*n by positivity),
   aW (kI (ak yp np.le) yn 2) (show 0<=b by linarith)]
 obtain⟨l,r⟩:=He3.mp (Vp yp yh);have v:0<=(N-(D+f))*n:=ak (ZH sn) np.le;apply He3.mpr;constructor<;>apply eG _ np<;>
  linarith only[bj l v,bj r v,yd,yf,bn,big,
   aW yh (show 0<=y*D*n by positivity),aW yl (show 0<=y^2*n by positivity),
   show 0<=D*y^3*n by positivity,show 0<=f*y^3*n by positivity,
   show 0<=D*y*n by positivity,show 0<=f*y^2*n by positivity,
   show 0<=D*y^2*n by positivity,np]
def Vr(N f h t:Real):=N*(t*h)/2+t*h*f/2+N*(t*h)^2/8
def Vs(w:aG n->Real)(F A:Lf n):=∑i∈A,cost w F i
lemma ed(F:Lf n)(l:F⊆aI univ)(z:3<=b)(h q t:Real):
 Vs (LF b h q t) F (aI univ)=#F*(t*h)+(d n-#F)*log ((1+exp (t*h))/2):=by
 let E:=aI (univ:aG n);let y:=log ((1+exp (t*h))/2);have j:(#E:Real)=d n:=by simp[E,aI,d]
 have m i (pi:i∈E):cost (LF b h q t) F i=(if i∈F then t*h-y else 0)+y:=by
  have c:=(jc pi).2;have w:aI i={i}:=by rw[aI,<-c,powersetCard_self]
  unfold y;rw[cost,LF,c,bA (by omega),aZ rfl,p,LA,w]
  by_cases j:i∈F
  ·rw[aZ j,Zx (Zz j)];simp[cI,Lw]
  rw[bA j,cj (disjoint_singleton_left.mpr j),ir];simp only[cI,Lw,gj,jO];congr 1;ring
 rw[Vs,aX rfl m,aH,<-bv,eH,ZN l,qS,qS,aD,aD,j];unfold y;ring
set_option maxHeartbeats 2000000 in
lemma Vt(a:bs n b x)(u:x<=996/1000)
 (g:Ll n b H){f h t:Real}(q:Real)
 (e:(#(aA (H∪P)):Real)=#(aA H)+f)
 (ft:f<=(n:Real)*b)(hp:h<=0)(hl:-h*d n<=2*f)(tp:0<=t)(tl:t<=2):
 |Vs (LF b h q t) (aA (H∪P)) (aI univ)-Vr (d n) f h t|<=1/1000:=by
 let D:=aA H;let F:=aA (H∪P);let E:=aI (univ:aG n);let y:=-(t*h)/2;have l:F⊆E:=cR _;have r:D⊆F:=by unfold D F aA;rw[bX];exact fK
 have j:(#E:Real)=d n:=by simp[E,aI,d]
 have v:#F<=#E:=aC l;have z:3<=b:=by exact_mod_cast (show(3:Real)<=b by linarith[a.bL.1,(dN a.big).1])
 let z0:=log ((1+exp (-2*y))/2);have s:Vs (LF b h q t) F E=
  (#D+f)*(-2*y)+(d n-(#D+f))*z0:=by
  rw[ed F l z];unfold F D z0;rw[e,show -2*y=t*h by unfold y;ring]
 have d':(#D:Real)<=2*nu n b*b^2:=by
  unfold D aA;refine lt (Zh ek) ?_;rw[fu];refine lt (aE (g:=λ _=>(b:Real)^2) ?_) ?_
  ·intro i p;rw[aI,aP,(g.2.1 i p).1];exact d6 lf
  rw[qS,aD];exact aW g.1 (bH _)
 have fp:0<=f:=by linarith only[e,(aB (α:=Real)).mpr (aC r)]
 obtain⟨nn,_,_,_,mp,_⟩:=bw a;obtain⟨zm,_,nz,_⟩:=Vj a u;have k:=Vq (by linarith:(0:Real)<n)
  (show(1:Real)<=b by exact_mod_cast (show 1<=b by omega)) mp nz zm (YN #D) d' fp ft
  (show(#D:Real)+f<=d n by rw[<-j,<-show(#F:Real)=#D+f from e];exact Zh v)
  (by rw[d,cG];nlinarith only[nn,bH ((n:Real)-2)]) (show 0<=y from YU
   (ZD (XP tp hp)) (by norm_num))
  (by unfold y;linarith only[bj hl tp,aW tl fp])
 rw[s];rw[show Vr (d n) f h t=-d n*y-y*f+d n*y^2/2 by unfold Vr y;ring]
 exact k
def Vu(N f m d q t:Real):=-t*m+t^2*q*m/2-t*m*d*f/N-t*q*m
def Vv(N m d B h q t:Real):=t*q*B-t^2*h*m*d/2+t^2*(m*d)^2/(2*N)
set_option maxHeartbeats 1500000 in
lemma Vw{N V m q h:Real}(f d B t:Real)(p:0<N)(e:q*V=m)
 (i:h=2*(q*V*d-f)/N):
 t*(-q*(B-V)-h*(N/2))+Vr N f h t+Vu N f m d q t+Vv N m d B h q t=
 -((f^2/N+q*m)/2)+(t-1)^2*(f^2/N+q*m)/2:=by
 rw[i,e];unfold Vr Vu Vv;rw[jP q,mB q B V,e];field_simp;ring
lemma Vx{s T:Real}(p:10<=T)(u:100*s<=T^2):
 0<=1+10/T∧1+10/T<=2∧(1+10/T-1)^2*s/2<=1/2∧
 log (1-ε/2)<=-5/1000∧-8<=log (ε/2):=by
 have t:0<T:=by linarith
 refine⟨by positivity,by linarith[div_le_one_of_le₀ p t.le],?_,?_,?_⟩
 ·rw[add_sub_cancel_left,mA]
  field_simp;linarith only[u]
 ·unfold ε
  linarith only[cX (by norm_num:(0:Real)<1-1/100/2)]
 unfold ε;have r:=gL (by norm_num:(0:Real)<(2^8)⁻¹) (by norm_num:((2:Real)^8)⁻¹<=1/100/2)
 rw[lF,hL] at r;push_cast at r;linarith only[r,hI]
lemma Vy{V m q t:Real}(vp:0<=V)(e:q*V=m)(p:0<=q)(u:q<=1/4)
 (a:0<=t)(b:t<=2)(z:q^2*m<=1/100000):
 |(1-exp (-(t*q)))*V-(t*m-t^2*q*m/2)|<=1/10000:=by
 have j:|-(t*q)|=t*q:=by rw[abs_neg,cK (ak a p)]
 have w:=exp_bound (show |-(t*q)|<=1 by rw[j];nlinarith) (by decide:0<3)
 rw[j] at w;norm_num[sum_range_succ,kR] at w;obtain⟨k,l⟩:=He3.mp w;rw[<-e] at z ⊢;apply He3.mpr;constructor<;>linarith only[aW k vp,aW l vp,z,
  aW (kI a b 3) (show 0<=q^3*V by positivity)]
def Vz(b:Nat)(H:Lf n):=gY b H∪B b H
lemma VA{S:Lf n}(b0:4<=b)(s:S⊆Vz b H):
 Disjoint S (aI univ)∧S∪aI univ⊆all b H:=by
 constructor
 ·refine Zd λ i a l=>?_
  have:=(jc l).2;rcases je (s a) with k|k
  ·have:=(jc (ja k).1).2;omega
  have:=(jc k).2;omega
 unfold all;rw[Vc];exact Ve s Subset.rfl
def VB(w:aG n->Real)(F S:Lf n)(z:Real):=
 ∑i∈S,(w i*p F i+z*(w i*p F i)^2)
lemma VC(hb:4<=b){h q:Real}(v:d5 b H P)(u:q<=1/4):
 let w:=LF (n:=n) b h q 1;let F:=aA (H∪P);
 -VB w F (Vz b H) 2<=Vs w F (Vz b H):=by
 intro w F;unfold VB Vs;rw[<-jn];refine aE λ i m=>?_;have k:w i*p F i<=1/2:=by
  rcases je m with t|t
  ·have z:0<#(LA F i):=Zf (sdiff_nonempty.mpr (v i t))
   rw[show w i=1 by unfold w;rw[LF,aZ (jc (ja t).1).2],Wc]
   apply bV (by norm_num)
   simpa[Lw] using (fT Hd2 (show 1<=#(LA F i) from z))
  have j:=(jc t).2;have r:w i<=1/2:=by
   unfold w;rw[LF,bA (by omega),bA (by omega)]
   linarith only[u,fg (-(1*q))]
  have y:p F i<=1:=by
   unfold p cI Lw;apply(bW (by positivity)).mpr
   rw[Wc];exact po (by norm_num)
  linarith only[y,aW r (p0 F i)]
 have g:0<1-w i*p F i:=by linarith
 apply gs _ g;have r:=pO g Vh;rw[mY] at r;unfold cost;linarith only[r,bj k (bH (w i*p F i))]
lemma VD{S:Lf n}(hb:4<=b){h q t:Real}(v:d5 b H P)(a:h<=0)
 (l:0<=q)(r:0<=t)(s:S⊆Vz b H):
 let w:=LF (n:=n) b h q t;let F:=aA (H∪P)
 Vs w F S<=-VB w F S 0:=by
 intro w F;unfold Vs VB;rw[<-jn];refine aE λ i m=>?_;have k:w i*p F i<1:=(wh a l r v hb).2 i ((VA hb s).2 (dG _ m));unfold cost;rw[eL,hO];linarith only[cX (ZJ k)]
def KK(b:Nat)(H P:Lf n)(r:fB):Prop:=
 let c:=b-1
 let m:=(r c:Real)
 let V:=nu #(cC H) c
 let N:=d n
 let f:=dD c r
 let q:=m/V
 let h:=2*(q*V*d c-f)/N
 let F:=aA (H∪P)
 let A:=Vz b H
 let w:=λ t=>LF (n:=n) b h q t
 let t:=1+10/bE n (249/1000)
 let D:=λ t=>nu n b+m*n/Lw c+(1-exp (-(t*q)))*V+t*m*d c*f/N+t*q*m
 let C:=Vv N m (d c) (b*nu n b) h q
 (∑i∈gY b H,(p (aA H) i-cx b))<=1/10000∧
 VB (w 1) F A 2<=D 1+1/1000∧
 (∃S⊆all b H,C 1-1/1000<=LB (tJ (w 1) F S) S)∧
 ∃L⊆A,D t-1/1000<=VB (w t) F L 0∧
  let S:=L∪aI univ
  LB (up (w t) F S) S<=C t+1/1000
def ox:=Reg λ n b x=>∀k (H:Lf n),kU n k->(dE b H).Nonempty ->
 (x<=996/1000->∀j r,mI b k H j r->
  ∀i∈(Lu b k H j r).C,d5 b H i.2-> KK b H i.2 r)
set_option maxHeartbeats 2500000 in
lemma u9(o:ox):xf:=by
 filter_upwards[o] with n g;intro b x a k H K hf u j r l;have hb:=g4 a;unfold rF;intro c m V W N f q h L T A v i hi vi
 have y:=g b x a k H K hf u j r l i hi vi;obtain⟨ma,sh,ad⟩:=(show i.1∈Lr H j∧i.2∈dF (cC i.1) (k-j) c r∧gR H i.2 by
  change i∈lZ (Lr H j) (k-j) c r (gR H) at hi;simp only[lZ,ac] at hi;exact hi.2)
 let t:=1+10/bE n (249/1000);let F:=aA (H∪i.2);let w:=LF (n:=n) b h q;have vr:0<=V:=by unfold V nu;positivity
 have cz:1<=c:=by unfold c;omega
 have qi:0<=q:=YU (YN _) vr;have hs:h<=0:=(oF cz r vr (Or.inl rfl) n).1;have e:(#F:Real)=#(aA H)+f:=Vo sh ad;obtain⟨np,eq,vl,vu,tt,st,qs,qm⟩:=Vm a u l ma;obtain⟨tp,tu,te,lo,up'⟩:=Vx tt st;have rg:=l.2.2.1.1;have ft:f<=(n:Real)*b:=by
  have j1:((n-b*j:Nat):Real)<=n:=Zh (cJ _ _);exact(fR l.2.2.2.2.2.2.1 cz).2.2.2.trans
   (bk j1 (Zh (cJ _ _)) (YN _) (YN _))
 have hp:-h*d n<=2*f:=by
  unfold h N;rw[jP,bI _ np.ne'];linarith only[show 0<=q*V*d c by unfold d;positivity]
 have edge {t:Real}:=Vt (t:=t) a u rg q (P:=i.2) e ft hs hp;have tay {t:Real}:=Vy (t:=t) vr eq qi qs;have cn (s:Real):=Vw (h:=h) f (d c) (b*nu n b) s np eq rfl;obtain⟨z0,d0,⟨S,s,cc⟩,⟨U,pU,d1,cu⟩⟩:=y;constructor
 ·obtain⟨P,pP,z⟩:=wo a u rg h q
  refine⟨S,s,P,pP,?_⟩;intro y z' yl _ _ zu;have dg:=VC (h:=h) hb vi qs;have ea:all b H=Vz b H∪aI univ:=by unfold all Vz;rw[Vc]
  rw[low,ea,kX (VA hb (Subset.refl (Vz b H))).1] at yl;change Vs (w 1) F (Vz b H)+Vs (w 1) F (aI univ)+_<=y at yl;have k:=(He3.mp (edge (t:=1) (by norm_num) (by norm_num))).1
  have j:=(He3.mp (tay (t:=1) (by norm_num) (by norm_num) qm)).2
  have b1:=cn 1;unfold Vu at b1;unfold A v L;linarith only[yl,zu,z,dg,d0,cc,aW e.le Hd8,
   k,j,b1,vu,lo]
 let R:=U∪aI (univ:aG n);obtain⟨dt,r⟩:=VA hb pU;refine⟨R,r,∅,kq _,?_⟩;intro y z' _ yu zl _;have z:=tK a u hf h q;have dg:=VD hb vi hs qi tp pU;rw[high,show R=U∪aI univ from rfl,kX dt] at yu;change y<=Vs (w t) F U+Vs (w t) F (aI univ)+_ at yu;have k:=(He3.mp (edge tp tu)).2;have j:=(He3.mp (tay tp tu qm)).1;have b1:=cn t;unfold Vu at b1;unfold A v L;linarith only[yu,zl,z,dg,d1,cu,aW e.ge Hd8,
  k,j,b1,z0,vl,te,up']
set_option maxHeartbeats 1500000 in
lemma VE{U A:aG n}{t:Nat}(i:U∈d8 H A (k+1) (t.choose 2+1))(h:2<=t):
 ∃V∈d8 H A k ((t-1).choose 2+1),∃a∈V,∃v∈nbr H a,insert v V=U:=by
 let E:=aI U∩aA H;let W:=fz E;obtain⟨j,b0⟩:=jb i;obtain⟨s,c⟩:=jc j;have d0:t.choose 2+1<=#E:=b0;have r e (he:e∈E):e⊆W:=gQ id he;have ew:E⊆aI W:=λ e m=>kc
  ⟨r e m,(jc (jd m).1).2⟩
 have wt:t<#W:=by
  have y:=aC ew;rw[aI,aP] at y;by_contra! g;have:=cH 2 g;omega
 have w:(t+1:Real)<=#W:=by exact_mod_cast (show t+1<=#W from wt)
 have cc:(∑v∈W,(#(E.filter (v∈·)):Real))=#E*(2:Real):=by
  simp_rw[<-jM];rw[fE];refine Eq.trans (aX (g:=λ _=>(2:Real)) rfl ?_) (by simp)
  intro e m;rw[jM,eH,ZN (r e m),(jc (ew m)).2];norm_num
 obtain⟨v,a,b⟩:∃v∈W,#(E.filter (v∈·))+(t-1).choose 2<#E:=by
  by_contra! l;have p:=(aE (s:=W) (f:=λ _=>(#E:Real))
   (g:=λ v=>(#(E.filter (v∈·)):Real)+(t-1:Nat).choose 2)
   (λ v m=>by exact_mod_cast l v m))
  rw[aH,cc,qS,qS,aD,aD] at p;have x:((t.choose 2):Real)+1<=#E:=by exact_mod_cast d0
  have y:(2:Real)<=t:=by exact_mod_cast h
  rw[cG] at x;rw[cG,gX (by omega),no] at p
  linarith only[p,aW x (show 0<=(#W:Real)-2 by linarith),aW w (YN t),y]
 obtain⟨e,m,v0⟩:=Za a;change v∈e at v0;obtain⟨z,o⟩:=jd m;obtain⟨l,q⟩:=jc z;obtain⟨u,g,ne,rfl⟩:=Zs q;have v1:=l v0;refine⟨U.erase v,kb ⟨kc
  ⟨(fV _ _).trans s,by rw[eB v1,c];omega⟩,?_⟩,?_⟩
 ·have j:E⊆E.filter (v∈·)∪(aI (U.erase v)∩aA H):=by
   intro e t;by_cases m:v∈e
   ·exact dG _ (kb ⟨t,m⟩)
   obtain⟨a,b⟩:=jd t;obtain⟨a,d⟩:=jc a;exact cF _ (kd ⟨kc
    ⟨λ w hw=>kg ⟨by rintro rfl;contradiction,a hw⟩,d⟩,b⟩)
  have:=(aC j).trans (dK _ _);omega
 simp at v0;rcases v0 with rfl|rfl
 ·exact⟨g,kg ⟨ne.symm,l (by simp)⟩,_,b7.mpr ⟨_,o,by simp,by simp⟩,kv v1⟩
 exact⟨u,kg ⟨ne,l (by simp)⟩,_,b7.mpr ⟨_,o,by simp,by simp⟩,kv v1⟩
lemma VF{A:aG n}{D:Real}(g:Gd H D)(p:0<=D)(t:Nat)(h:1<=t)(l:t<=k):
 (#(d8 H A k (t.choose 2+1)):Real)<=(A.card.choose (k-t):Real)*(k*D)^t:=by
 induction t generalizing k with
 | zero=>omega
 | succ t ih=>
  cases k with
  | zero=>omega
  | succ k=>
   let j:=if t=0 then 0 else t.choose 2+1;have q:(#(d8 H A k j):Real)<=(A.card.choose (k-t):Real)*(k*D)^t:=by
    by_cases m:t=0
    ·simp[j,m,d8]
    simpa[j,m] using ih (by omega) (by omega:t<=k)
   have e:d8 H A (k+1) ((t+1).choose 2+1)⊆(d8 H A k j).biUnion λ V=>
    V.biUnion λ a=>(nbr H a).image λ v=>insert v V:=by
    intro U i;have b:∃V∈d8 H A k j,∃a∈V,∃v∈nbr H a,insert v V=U:=by
     by_cases m:t=0
     ·exact KG i (by omega) (by simp[j,m])
     simpa[j,m] using VE i (by omega)
    obtain⟨V,d,a,x,v,y,w⟩:=b;exact Zb ⟨_,d,Zb ⟨_,x,ki ⟨_,y,w⟩⟩⟩
   refine lt (Zh ((aC e).trans ek)) ?_;rw[fu];refine lt (aE (g:=λ _=>(k:Real)*D) ?_) ?_
   ·intro V hV
    apply lt (Zh ek);rw[fu];refine lt (aE λ a (_:a∈V)=>(Zh iX).trans (g a)) ?_;rw[qS,aD,(jc (jb hV).1).2]
   rw[qS,aD,Nat.succ_sub_succ_eq_sub];refine(aW q (by positivity)).trans ?_
   rw[aT,<-iK];gcongr;omega
lemma VG(a:Ll n b H)(d:ev P)(s:∀i∈P,#i<=b):
 Gd (H∪P) (1101*b):=by
 intro v;let T:=H.filter (v∈·);have h:#T<=1100:=by
  rcases T.eq_empty_or_nonempty with e|⟨U,m⟩
  ·simp[e]
  obtain⟨i,j⟩:=jb m;refine(aC ?_).trans (a.2.1 U i).2;intro V t;obtain⟨k,l⟩:=jb t;exact kb ⟨k,Relation.ReflTransGen.single
   ⟨i,k,ZB ⟨_,j,l⟩⟩⟩
 have e:nbr (H∪P) v⊆h6 H v∪h6 P v:=by
  intro u m;obtain⟨E,i,j⟩:=b7.mp m;obtain⟨B,r,o⟩:=Za i;have l:=(jc o).1;simp only[bF,b7];rcases je r with g|g
  ·exact Or.inl ⟨_,g,l j.1,l j.2⟩
  exact Or.inr ⟨_,g,l j.1,l j.2⟩
 norm_cast
 have q:#(h6 H v)<=#T*b:=by exact_mod_cast ZS a (show T⊆H from aJ _ _)
 have:=(aC e).trans (dK _ _);nlinarith[oO d s v]
end
section
variable {n b k j c t:Nat}{x:Real}{H P G S:Lf n}{U V R:aG n}
def VH(G:Lf n):=∀v,#(G.filter (v∈·))<=1101
lemma VI(a:Ll n b H)(g:ev P)(m:gR H P):
 VH (H∪P)∧Separate (H∪P):=by
 have i U (u:U∈P) V (v:V∈H):#(U∩V)<=1:=by
  have r:V∈kY H V:=kb ⟨v,Relation.ReflTransGen.refl⟩;exact(aC (eR (Subset.refl U)
   (show V⊆fz (kY H V) from gQ id r))).trans ((m U u).2 V v)
 constructor
 ·intro v
  rw[filter_union];refine(dK _ _).trans (kD (show _<=1100 from ?_) (show _<=1 from ?_))
  ·rcases (H.filter (v∈·)).eq_empty_or_nonempty with e|⟨U,u⟩
   ·simp[e]
   obtain⟨s,y⟩:=jb u;refine(aC ?_).trans (a.2.1 U s).2;intro V l;obtain⟨r,z⟩:=jb l;exact kb ⟨r,Relation.ReflTransGen.single ⟨s,r,ZB ⟨_,y,z⟩⟩⟩
  refine iQ.mpr λ U u V v'=>?_;by_contra ne;obtain⟨w,q⟩:=jb u;obtain⟨r,l⟩:=jb v';exact Zc (g w r ne) q l
 intro U u V v ne;rcases je u with u|u<;>rcases je v with v|v
 ·exact a.2.2 U u V v ne
 ·rw[cU];exact i V v U u
 ·exact i U u V v
 simp[Zk (g u v ne)]
lemma VJ(G:Lf n)(s:#U=k):
 (#(LA (aA G) U):Real)=d k-hit G U:=by
 have y:=bO (aI U) (aA G);rw[show #(aI U)=k.choose 2 by rw[aI,aP,s]] at y
 rw[eq_sub_iff_add_eq];unfold LA d hit;exact_mod_cast y
lemma VK(G:Lf n)(s:#U=k):
 p (aA G) U=cx k*2^hit G U:=by
 rw[p,cI,Lw,eZ,<-fH,<-kz Hd1,
  VJ G s,neg_sub,sub_eq_neg_add,hN Hd0]
 rfl
lemma VL(a:VH G)(l:Separate G)(v:V∈G)(s:#U=k):
 ((k:Real)-#(U∩V))*(#(U∩V)-1101:Real)<=#(LA (aA G) U):=by
 let X:=U\V;let A:=U∩V;let T:=λ w:Fin n=>A\h6 G w;have e (w) (u:w∈X): (#A:Real)-1101<=#(T w):=by
  have y:h6 G w∩A⊆(G.filter (w∈·)).biUnion (λ B=>B∩V):=by
   intro z h;obtain⟨h,h'⟩:=jd h;obtain⟨B,q,r,t⟩:=b7.mp h;exact Zb ⟨B,kb ⟨q,r⟩,kd ⟨t,(jd h').2⟩⟩
  have z:#(h6 G w∩A)<=1101:=by
   apply((aC y).trans ek).trans;refine lt (aE (g:=λ _=>1) ?_) (by simpa using a w)
   intro B i;obtain⟨q,r⟩:=jb i;exact l B q V v (by rintro rfl;exact(ja u).2 r)
  have o: #A<=#(T w)+1101:=by unfold T;rw[kH];omega
  linarith only[show(#A:Real)<=#(T w)+1101 by exact_mod_cast o]
 let D:=λ w:Fin n=>(T w).image (λ z=>({w,z}:aG n));have r:X.biUnion D⊆LA (aA G) U:=by
  intro B i;obtain⟨w,q,m⟩:=Za i;obtain⟨z,h,rfl⟩:=ji m;obtain⟨u,j⟩:=ja q;obtain⟨h,y⟩:=ja h;obtain⟨g,k'⟩:=jd h;refine ka ⟨kc ⟨iH u
   (Zz g),kZ (by rintro rfl;contradiction)⟩,?_⟩
  intro m;obtain⟨B,l,p⟩:=Za m;have d:=(jc p).1;exact y (b7.mpr ⟨_,l,d (by simp),d (by simp)⟩)
 have d:(X:Set (Fin n)).PairwiseDisjoint D:=by
  intro w i z j ne;refine Zd λ B u v=>?_;obtain⟨y,_,rfl⟩:=ji u;obtain⟨t,o,h⟩:=ji v;have hw:w∈({z,t}:aG n):=h.symm ▸ iZ ..;have ht:=(jd (ja o).1).2;simp[ne] at hw;exact(ja i).2 (hw.symm ▸ ht)
 have y:(#(X.biUnion D):Real)<=#(LA (aA G) U):=Zh (aC r);rw[iC d,fu] at y;have m:((#X:Real))=k-#(U∩V):=by
  rw[show X=U\V from rfl,kH,cU,gX (aC aN),s]
 rw[<-m,<-aD,<-qS];refine lt (aE λ w i=>(e w i).trans (Zh ?_)) y;unfold D;apply gN
 symm
 apply eY;intro z h t u g;have z':=(jd (ja h).1).2;change ({w,z}:aG n)={w,t} at g;have l:z∈({w,t}:aG n):=g ▸ (by simp:z∈({w,z}:aG n))
 simpa[show z≠w by rintro rfl;exact(ja i).2 z'] using l
set_option maxHeartbeats 1500000 in
lemma VM(a:VH G)(l:Separate G)(h:bs n b x)
 (s:#U=k)(q:k<=b)(z:∀V∈G,5*#(U∩V)<=4*k):
 hit G U<=9998/20000*(b:Real)^2:=by
 have bp:10^15<=(b:Real):=by linarith only[h.bL.1,(dN h.big).1]
 have y:(k:Real)<=b:=Zh q;by_cases m:∀V∈G,(#(U∩V):Real)<=b/1500
 ·have f:aI U∩aA G⊆G.biUnion λ V=>aI (U∩V):=by
   intro e u;obtain⟨i,j⟩:=jd u;obtain⟨V,v,t⟩:=Za j;exact Zb ⟨V,v,kc ⟨WH (jc i).1
    (jc t).1,(jc i).2⟩⟩
  have r:(∑V∈G,(#(U∩V):Real))<=b*1101:=by
   have e V:(#(U∩V):Real)=∑w∈U,if w∈V then (1:Real) else 0:=by
    rw[jM,eH]
   simp_rw[e];rw[fE];simp_rw[jM];refine(aE λ w (_:w∈U)=>show(#(G.filter (w∈·)):Real)<=1101 by
    exact_mod_cast a w).trans ?_
   rw[qS,aD,s];gcongr
  unfold hit;refine(Zh ((aC f).trans ek)).trans ?_;rw[fu];refine lt (aE (g:=λ V=>b/3000*(#(U∩V):Real)) ?_) ?_
  ·intro V v
   rw[aI,aP,cG];linarith only[aW (m V v) (YN #(U∩V)),YN (α:=Real) #(U∩V)]
  rw[<-XV];linarith only[bj r (YN b),bH (b:Real)]
 push Not at m
 obtain⟨V,v,u⟩:=m;have g:=VL a l v s;rw[VJ G s,d,cG] at g;have j:5*(#(U∩V):Real)<=4*k:=by exact_mod_cast z V v
 have o:(b:Real)/1600<=#(U∩V)-1101:=by linarith
 have e:0<=(k:Real)-#(U∩V):=by linarith[YN (α:=Real) k]
 linarith only[g,bj o e,aW j (YN b),aW y (YN k),
  aW y (YN b),YN (α:=Real) k,bH (b:Real)]
lemma VN(h:bs n b x):
 log b<=log n/1000000∧(b:Real)*log 2<=2*log n∧1999/1000*log n<=(b:Real)*log 2:=by
 obtain⟨p,_,_,_,e⟩:=(dN h.big);have q:0<(b:Real):=by linarith[h.bL.1]
 have a:=Xv (show(0:Real)<=b/10000000 by positivity)
 rw[ko q.ne' (by norm_num)] at a
 have z:0<=log 2:=by linarith only[gG]
 have f:g n*log 2=2*log n-2*log (L n)-2*log 2:=by
  unfold g;rw[nI,nI,bI _ (by linarith only[gG]),aT,<-e]
 refine⟨by linarith only[a,(bw h).2.2.2.1,h.big,Xv Hd5],?_,?_⟩
 ·linarith only[f,aW h.gap.2 z,gL (by norm_num:0<(2:Real)) (by linarith:2<=L n),z]
 linarith only[aW h.bL.1 z,e,h.big]
lemma VO(h:bs n b x)(g:Gd G (1101*b))(k1:k<=b)(i:1<=t)(j:t<=k):
 (#(d8 G univ k (t.choose 2+1)):Real)<=
 (n.choose k:Real)*bE n (-99998/100000)^t:=by
 let Z:=bE n (-99998/100000);obtain⟨nn,bb,bn,_⟩:=bw h;have np:0<(n:Real):=by linarith
 have zp:0<Z:=by unfold Z bE;positivity
 have bp:0<(b:Real):=by exact_mod_cast (show 0<b by omega)
 have m:2202*(b:Real)^3<=Z*n:=by
  apply(fD (by positivity) (by positivity)).mp
  unfold Z bE;rw[fj (by norm_num) (by positivity),hL,fj (by positivity) np.ne',eX np]
  push_cast;linarith only[(VN h).1,h.big,Xv (by norm_num:(0:Real)<=2202)]
 have e:=VF (A:=univ) g (by positivity) t i j
 rw[bB] at e;refine e.trans ?_;have r (u:Nat) (v:u<=k):
  (n.choose (k-u):Real)*(k*(1101*(b:Real)))^u<=(n.choose k:Real)*Z^u:=by
  induction u with
  | zero=>simp
  | succ u ih=>
   let w:=k-(u+1);have z:w+1=k-u:=by unfold w;omega
   have l:(w:Real)+1<=b:=by exact_mod_cast (show w+1<=b by omega)
   have a:=bZ (Nat.cast (R:=Real)) (fX n w);have wn:w<=n:=by exact_mod_cast (show(w:Real)<=n by linarith)
   rw[ku,ku,gX wn] at a;push_cast at a;have c:(n.choose w:Real)*(n:Real)<=2*b*(n.choose (w+1):Real):=by
    linarith only[a,aW l (YN (n.choose (w+1))),
     aW (show 2*(w:Real)<=n by linarith) (YN (n.choose w))]
   have o:(n.choose w:Real)*(k*(1101*(b:Real)))<=(n.choose (k-u):Real)*Z:=by
    apply eG _ np;rw[<-z];linarith only[aW c (bH (b:Real)),aW m (YN (n.choose (w+1))),
     aW (show(k:Real)<=b from Zh k1)
      (show 0<=(n.choose w:Real)*b*n by positivity)]
   rw[pow_succ',<-aT,iK];exact(aW o (by positivity)).trans (by rw[ik];simpa only[aT] using aW (ih (by omega)) zp.le)
 exact r t j
lemma VP(h:bs n b x)(i:2<=t):
 bE n (-99998/100000)^t*(2:Real)^(min (d (t+1)) (9998/20000*(b:Real)^2))<=
 bE n (-199/100):=by
 have np:=g5 h;have lp:0<=log 2:=by linarith only[gG]
 have m:=h.big;have y:(2:Real)<=t:=by exact_mod_cast i
 have bp:10^15<=(b:Real):=by linarith only[h.bL.1,(dN h.big).1]
 unfold bE;apply(fD (by positivity) (by positivity)).mp
 rw[fj (by positivity) (by positivity),hL,eX np,eX np,
  eX Hd0]
 have r:=(VN h).2.1;have z:0<=log n:=by linarith
 rcases jC (9999/10000*(b:Real)) (t:Real) with a|a
 ·linarith only[aW (eK (d (t+1)) (9998/20000*(b:Real)^2)) lp,
   aW r (YN b),aW a z,aW bp z,z]
 have p:=aW (gC (d (t+1)) (9998/20000*(b:Real)^2)) lp;unfold d at p ⊢;rw[cG] at p ⊢;push_cast at p ⊢;by_cases e:(t:Real)<=10^5
 ·have j:((t:Real)+1)*log 2<=log n/10000:=by linarith only[aW e lp,m,hI]
  linarith only[p,aW j (YN t),aW y z,z]
 have j:((t:Real)+1)*log 2<=19999/10000*log n:=by linarith only[aW a lp,r,m,hI]
 linarith only[p,aW j (YN t),aW (iV e) z,z]
lemma VQ{α:Type}{T:Finset α}{f:aG n->Real}{C:α->Lf n}
 (u:∀i∈S,∃y∈T,i∈C y)(a:∀i,0<=f i):
 (∑i∈S,f i)<=∑y∈T,∑i∈C y,f i:=by
 have l:(∑i∈S,f i)<=∑i∈S,∑y∈T,if i∈C y then f i else 0:=by
  refine aE λ i m=>?_;obtain⟨y,p,q⟩:=u i m;refine lt ?_ (gD (f:=λ y=>if i∈C y then f i else 0)
   (λ y _=>by split;exact a i;exact lf) p)
  rw[aZ q]
 rw[fE] at l;refine l.trans (aE λ y m=>?_);rw[<-bv];exact ao (λ i j=>(jb j).2) (λ i _ _=>a i)
lemma VR(h:bs n b x)(a:VH G)(l:Separate G)
 (g:Gd G (1101*b))(q:k<=b)
 (e:∀U∈S,#U=k∧1<hit G U∧∀V∈G,5*#(U∩V)<=4*k):
 (∑U∈S,p (aA G) U)<=b*(nu n k*bE n (-199/100)):=by
 let C:=λ t:Nat=>(d8 G univ k (t.choose 2+1)).filter λ U=>
  hit G U<=min (d (t+1)) (9998/20000*(b:Real)^2)
 have y (U) (u:U∈S):∃t∈Ico 2 k,U∈C t:=by
  obtain⟨s,w,r⟩:=e U u;let m:=#(aI U∩aA G);have f:1< m:=by exact_mod_cast (show(1:Real)<(m:Real) from w)
  have t:m<=k.choose 2:=(aC aN).trans_eq (by rw[aI,aP,s])
  have z:∃j:Nat,m<=j.choose 2:=⟨_,t⟩;let j:=Nat.find z;have p:j<=k:=Nat.find_min' z t;have b1:m<=j.choose 2:=Nat.find_spec z;have v:3<=j:=by
   by_contra! a;have l:=cH 2 (show j<=2 by omega)
   rw[Nat.choose_self] at l;omega
  have b2:¬m<=(j-1).choose 2:=Nat.find_min z (show j-1<j by omega)
  refine⟨j-1,mem_Ico.mpr ⟨by omega,by omega⟩,kb ⟨kb
   ⟨kc ⟨bT _,s⟩,show(j-1).choose 2+1<=m by omega⟩,
   N7 ?_ (VM a l h s q r)⟩⟩
  rw[Yh (by omega)]
  exact Zh b1
 refine(VQ y (p0 _)).trans ?_;refine lt (aE (g:=λ _=>nu n k*bE n (-199/100)) ?_) ?_
 ·intro t m
  obtain⟨i,j⟩:=mem_Ico.mp m;let v:=min (d (t+1)) (9998/20000*(b:Real)^2);refine lt (aE (g:=λ _=>cx k*2^v) ?_) ?_
  ·intro U u
   obtain⟨r,w⟩:=jb u;rw[VK G (jc (jb r).1).2];exact bj (Wp (by norm_num) w) (cE k).le
  rw[qS,aD];have y:=(Zh (aC (show C t⊆d8 G univ k (t.choose 2+1)
   from aJ _ _))).trans (VO h g q (by omega) j.le)
  refine(aW y (show 0<=cx k*2^v by unfold cx;positivity)).trans ?_
  rw[mul_mul_mul_comm];exact bj (VP h i) (show 0<=nu n k by unfold nu;positivity)
 rw[qS,aD,mC];exact aW (Zh (by omega)) (by unfold nu bE;positivity)
lemma VS(r:#V<=k)(e:∀U∈S,#U=k∧#(U∩V)=t):
 (#S:Real)<=((k:Real)*n)^(k-t):=by
 rcases S.eq_empty_or_nonempty with w|⟨U,u⟩
 ·rw[w,dY,gE];positivity
 have o:(#S)<=#(V.powersetCard (#V-t)×ˢ(univ:aG n).powersetCard (k-t)):=by
  apply lI (λ U=>(V\U,U\V))
  ·intro W h
   obtain⟨a,f⟩:=e W h;exact Zp ⟨kc ⟨ss,
    by rw[kH,f]⟩,kc ⟨bT _,
     by rw[kH,cU,f,a]⟩⟩
  intro W hw B hb g;obtain⟨a,c⟩:=Prod.mk.inj g;ext v;have g:=S9 a v;have y:=S9 c v;simp only[ag] at g y;tauto
 rw[iT,aP,aP,bB] at o;have p:V.card.choose (#V-t)<=k^(k-t):=by
  rw[jV (show t<=#V by rw[<-(e U u).2];exact aC cO)]
  refine(cH _ r).trans ?_;rw[<-jV (show t<=k from(by rw[<-(e U u).2,<-(e U u).1];exact aC aN))]
  exact fd _ _
 rw[mX];exact_mod_cast o.trans (ig p (fd _ _))
lemma VT(h:bs n b x)(a:VH G)(l:Separate G)
 (q:k<=b)(w:b<=k+1)(v:V∈G)(r:#V<=k)
 (e:∀U∈S,#U=k∧4*k<5*#(U∩V)∧#(U∩V)<k)
 {y:Real}(o:-997/1000<=y∨-11/10<=y∧∀U∈S,#(U∩V)+1<k):
 (∑U∈S,p (aA G) U)<=b*bE n y:=by
 have i U (m:U∈S):#(U∩V)∈range k:=S4 (e U m).2.2;rw[<-hH (g:=λ U=>#(U∩V)) i];refine lt (aE (g:=λ _=>bE n y) ?_) ?_
 ·intro t m
  let T:=S.filter λ U=>#(U∩V)=t;rcases T.eq_empty_or_nonempty with z|⟨U,p'⟩
  ·rw[show S.filter (λ U=>#(U∩V)=t)=∅ from z,WM];unfold bE;positivity
  obtain⟨j,f⟩:=jb p';obtain⟨s,y1,y2⟩:=e U j;rw[f] at y1 y2;let W:=(2:Real)^(-(((k:Real)-t)*(t-1101:Real)));refine lt (b:=(∑_∈T,W)) (aE ?_) ?_
  ·intro A m
   obtain⟨z,b0⟩:=jb m;have d:=VL a l v (e A z).1;rw[b0] at d;rw[p,cI,Lw,eZ,<-fH,<-kz Hd1];exact Wp (by norm_num) (neg_le_neg d)
  rw[qS,aD];have p:=VS (S:=T) (t:=t) r
   (λ A m=>⟨(e _ (jb m).1).1,(jb m).2⟩)
  refine(aW (p.trans (kI (by positivity) (aW (Zh q) (YN n)) _))
   (show 0<=W by unfold W;positivity)).trans ?_
  have np:=g5 h;have bp:0<(b:Real):=by linarith[h.bL.1,(dN h.big).1]
  have z:0<=log n:=by linarith[h.big]
  have lp:0<=log 2:=by linarith only[gG]
  unfold W bE;apply(fD (by positivity) (by positivity)).mp
  rw[fj (by positivity) (by positivity),hL,fj bp.ne' np.ne',
   eX Hd0,eX np,gX y2.le]
  obtain⟨a,_,c⟩:=VN h;have g:(1:Real)<=(k:Real)-t:=by
   linarith only[show(t:Real)+1<=k by exact_mod_cast y2]
  by_cases d:t+1=k
  ·have b':(b:Real)<=t+2:=by exact_mod_cast (show b<=t+2 by omega)
   have r:-997/1000<=y:=o.resolve_right λ w=>by have:=w.2 U j;omega
   rw[<-d,dI,no];linarith only[aW b' lp,a,c,aW r z,h.big,hI]
  have g':(2:Real)<=(k:Real)-t:=by
   linarith only[show(t:Real)+2<=k by exact_mod_cast (show t+2<=k by omega)]
  have r:-11/10<=y:=o.elim (λ u=>by linarith) And.left
  have b':4*(b:Real)<=5*t+4:=by exact_mod_cast (show 4*b<=5*t+4 by omega)
  have p:log b+log n-((t:Real)-1101)*log 2<=-55/100*log n:=by
   linarith only[a,c,aW b' lp,h.big,hI]
  linarith only[bj p (show 0<=(k:Real)-t by linarith),aW g' z,aW r z]
 rw[qS,aD,YJ];exact aW (Zh q) (by unfold bE;positivity)
lemma VU(h:bs n b x)(a:VH G)(l:Separate G)(g:Gd G (1101*b))
 (q:k<=b)(w:b<=k+1)(r:∀V∈G,#V<=k)(y:aG n->Real)
 (e:∀U∈S,#U=k∧1<hit G U∧U∉G)
 (o:∀V∈G,-997/1000<=y V∨-11/10<=y V∧∀U∈S,#(U∩V)+1<k):
 (∑U∈S,p (aA G) U)<=b*(nu n k*bE n (-199/100))+∑V∈G,b*bE n (y V):=by
 let M:=λ U:aG n=>∀V∈G,5*#(U∩V)<=4*k;rw[<-gi S M];refine aa (VR h a l g q λ U m=>?_) ?_
 ·obtain⟨s,t⟩:=jb m
  exact⟨(e U s).1,(e U s).2.1,t⟩
 let T:=λ V:aG n=>S.filter λ U=>4*k<5*#(U∩V);have f U (m:U∈S.filter (λ U=>¬M U)):∃V∈G,U∈T V:=by
  obtain⟨s,t⟩:=jb m;unfold M at t
  push Not at t
  obtain⟨V,v,u⟩:=t;exact⟨V,v,kb ⟨s,u⟩⟩
 refine(VQ f (p0 _)).trans (aE λ V v=>VT h a l q w v (r V v) ?_ ?_)
 ·intro U u
  obtain⟨s,t⟩:=jb u;obtain⟨d,_,j⟩:=e U s;refine⟨d,t,jI λ m=>j ?_⟩;have z:U∩V=V:=aL cO ((r V v).trans m);have p:U∩V=U:=aL aN (d.le.trans m);rwa[<-p,z]
 exact(o V v).imp_right λ p=>⟨p.1,λ U u=>p.2 U (jb u).1⟩
lemma VV(h:bs n b x)(u:x<=996/1000):
 nu n b*Ln n b<=1/100000000∧(n:Real)*b*bE n (-11/10)<=1/100000000:=by
 have np:=g5 h;have bp:0<(b:Real):=by linarith[h.bL.1,(dN h.big).1]
 rw[Ln,h.mean];unfold bE;constructor
 ·apply(fD (by positivity) (by norm_num)).mp
  rw[fj (by positivity) (by positivity),fj bp.ne' (by positivity),
   eX np,eX np,eZ,lF]
  linarith only[(VN h).1,h.big,aW u (show 0<=log n by linarith[h.big]),
   Xv Hd4]
 apply(fD (by positivity) (by norm_num)).mp
 rw[fj (by positivity) (by positivity),fj np.ne' bp.ne',eX np,eZ,lF]
 linarith only[(VN h).1,h.big,Xv Hd4]
def VW(b:Nat)(P:Lf n):=P.filter λ V=>#V=b-1
set_option maxHeartbeats 1600000 in
lemma VX(h:bs n b x)(u:x<=996/1000)(a:Ll n b H)
 (d:ev P)(m:gR H P)(w:∀V∈P,#V<=b-1)(p1:#P<=n)
 (e:∀U∈S,U∈gY b H∧0<hit (H∪P) U∧∀V∈VW b P,¬V⊆U):
 (∑U∈S,p (aA (H∪P)) U)<=1/1000000:=by
 let G:=H∪P;have f U (i:U∈S):#U=b:=(jc (ja (e U i).1).1).2;obtain⟨t,l⟩:=VI a d m;have g:=VG a d (λ V v=>(w V v).trans (cJ _ _));obtain⟨nn,hb,_⟩:=bw h;obtain⟨j,j'⟩:=VV h u;have z:0<=nu n b:=by unfold nu;positivity
 have r:0<=Ln n b:=by unfold Ln bE;positivity
 rw[<-gi S (λ U=>hit G U<=1)];refine lt (b:=2*(nu n b*Ln n b)+4/100000000) (aa ?_ ?_) (by linarith)
 ·let T:=S.filter λ U=>hit G U<=1
  have s:T⊆d8 G univ b (cS 1 2+1):=by
   intro U i;obtain⟨y,o⟩:=jb i;refine kb ⟨(ja (e U y).1).1,?_⟩;have v:0<#(aI U∩aA G):=by exact_mod_cast
    (show(0:Real)<(#(aI U∩aA G):Real) from(e U y).2.1)
   simpa using v
  refine lt (b:=∑_∈T,cx b*2) (aE ?_) ?_
  ·intro U i
   obtain⟨y,o⟩:=jb i;rw[VK G (f U y)];exact bj (by simpa using jv Hd2 o) (cE b).le
  rw[qS,aD];have v:=(Zh (aC s)).trans (VO h g lf lf (by omega))
  rw[jO] at v;refine(aW v (by unfold cx;positivity)).trans ?_
  have y:bE n (-99998/100000)<=Ln n b:=
   (jv (show(1:Real)<=n by linarith) (by norm_num:-99998/100000<=(-997/1000:Real))).trans
   (Xo (by positivity) (by exact_mod_cast (show 1<=b by omega)))
  unfold nu at z ⊢;unfold cx;linarith only[bj y z]
 let y:=λ V=>if V∈H then (-997/1000:Real) else -11/10;have k:=(show b*(nu n b*bE n (-199/100))<=nu n b*Ln n b by
  unfold Ln;rw[dZ];exact bj (bj (jv (by linarith:(1:Real)<=n) (by norm_num)) (YN _)) z)
 refine lt (VU h t l g lf (mQ b) ?_ y ?_ ?_) ?_
 ·intro V v
  rcases je v with a'|a'
  ·exact(a.2.1 V a').1.le
  exact(w V a').trans (cJ _ _)
 ·intro U i
  obtain⟨s,c⟩:=jb i;refine⟨f U s,jI c,λ z=>?_⟩;have j:=w U ((je z).resolve_left (ja (e U s).1).2);rw[f U s] at j;omega
 ·intro V v
  unfold y;split
  ·exact Or.inl lf
  next m'=>
   have l:=(je v).resolve_left m';refine Or.inr ⟨lf,λ U i=>jI λ g=>?_⟩;have b':=w V l;have d':=aC (show U∩V⊆V from cO);have q:U∩V=V:=aL cO (by omega)
   exact(e U (jb i).1).2.2 V (kb ⟨l,by omega⟩)
    (by rw[<-q];exact aN)
 have r':0<=(b:Real)*bE n (-11/10):=by unfold bE;positivity
 have x':(∑V∈G,b*bE n (y V))<=(∑_∈H,Ln n b)+∑_∈P,b*bE n (-11/10):=by
  rw[<-io (show H⊆G from fK),kV];refine aa (aE λ V v=>by simp[y,v,Ln]) ?_
  refine lt (b:=∑_∈G\H,b*bE n (-11/10)) (aE λ V v=>?_) ?_
  ·simp[y,(ja v).2]
  exact ao (λ V v=>(je (ja v).1).resolve_left
   (ja v).2) (λ _ _ _=>r')
 simp only[qS,aD] at x';linarith only[x',k,j,j',aW a.1 r,aW (show(#P:Real)<=n by exact_mod_cast p1) r']
lemma tL(h:bs n b x)(u:x<=996/1000)(a:Ll n b H):
 (∑U∈gY b H,(p (aA H) U-cx b))<=1/10000:=by
 let S:=(gY b H).filter λ U=>0<hit H U;have v:=VX (P:=∅) (S:=S) h u a (by simp[ev]) (by simp[gR,fz]) (by simp) (by simp)
  (λ U i=>by simpa[VW] using jb i)
 rw[Vb] at v;rw[<-gi (gY b H) (λ U=>0<hit H U)];have r:(∑U∈S,(p (aA H) U-cx b))<=1/1000000:=
  (aE λ U (_:U∈S)=>eD (p (aA H) U) (cE b).le).trans v
 refine(aa r (WV ?_)).trans (by norm_num)
 intro U i;obtain⟨s,t⟩:=jb i;rw[VK H (jc (ja s).1).2,le_antisymm (Xr t) (oY H U)];simp
variable {A:aG n}
lemma VY(d:ev P)(s:fz P⊆A)(R:aG n): #(P.filter λ V=>¬V⊆R)<=#(A\R):=by
 let T:=P.filter λ V=>¬V⊆R;have h:(T:Set (aG n)).PairwiseDisjoint (λ V=>V\R):=by
  intro U u V v n;exact(d (jb u).1 (jb v).1 n).mono ss ss
 have f:T.biUnion (λ V=>V\R)⊆A\R:=by
  intro x i;obtain⟨V,v,u⟩:=Za i;exact dk (show V⊆A from(gQ id (jb v).1).trans s)
   (Subset.refl R) u
 refine lt ?_ (aC f);rw[iC h];simpa using aE (s:=T) (f:=λ _=>1) (g:=λ V=>#(V\R))
  (λ V v=>Zf (sdiff_nonempty.mpr (jb v).2))
def VZ(b:Nat)(H P:Lf n):=(VW b P).filter λ V=>V⊆cC H
def Ua(b:Nat)(V:aG n):=(gU n b).filter λ U=>V⊆U
def Ub(b:Nat)(H P:Lf n):=(VZ b H P).biUnion (Ua b)
lemma Uc(hb:4<=b)(g:ev P)(v:V∈VZ b H P)(u:U∈Ua b V):
 U∈gY b H∧U∉O5 b (H∪P) univ∧p (aA (H∪P)) U=1/Lw (b-1):=by
 obtain⟨w,r⟩:=jb v;obtain⟨m,c⟩:=jb w;obtain⟨i,s⟩:=jb u;have e:#U=b:=(jc i).2;have f W (h:W∈H):Disjoint V W:=Zd λ a x y=>
  (ja (r x)).2 (Zb ⟨_,h,y⟩)
 have b':b-1>=2:=by omega
 obtain⟨D,t⟩:=Ze (show 0<#(aI V) by rw[aI,aP,c];exact fF b')
 have y:aI V⊆aA (H∪P):=gQ aI (cF _ m);refine⟨ka ⟨i,λ j=>?_⟩,λ j=>Zc (jb j).2
  (pm s t) (y t),?_⟩
 ·obtain⟨a,l⟩:=Ze (show 0<#V by omega)
  exact Zc (f _ j) l (s l)
 have d:aA (H∪P)∩aI U=aI V:=by
  refine Yi ?_ (WH y (pm s));intro E k;obtain⟨o,p⟩:=jd k;obtain⟨B,q,l⟩:=Za o;have r:¬Disjoint V B:=by
   intro a;have z:=aC (show V∪E⊆U from mN s (jc p).1);rw[cQ (a.mono_right (jc l).1),
    (jc p).2] at z
   omega
  rcases je q with j|j
  ·exact(r (f _ j)).elim
  rwa[show V=B from by by_contra ne;exact r (g m j ne)]
 have o:(LA (aA (H∪P)) U).card=b-1:=by
  rw[LA,kH,d,aI,aI,aP,aP,e,c];have q:((b.choose 2:Nat):Real)=((b-1).choose 2:Real)+(b-1:Nat):=by
   rw[cG,cG,gX (by omega),no];ring
  have t:b.choose 2=(b-1).choose 2+(b-1):=by exact_mod_cast q
  omega
 rw[p,cI,o]
lemma Ud(hb:4<=b)(g:ev P)(H:Lf n): #(Ub b H P)=#(VZ b H P)*(n-(b-1)):=by
 have a V (v:V∈VZ b H P):#V=b-1:=(jb (jb v).1).2;have e:(VZ b H P:Set (aG n)).PairwiseDisjoint (Ua b):=by
  intro V v W w ne;have d:=g (jb (jb v).1).1 (jb (jb w).1).1 ne;refine Zd λ U u m=>?_;have z:=aC (mN (jb u).2 (jb m).2);rw[cQ d,a V v,a W w,(jc (jb u).1).2] at z;omega
 rw[Ub,iC e];have q V (v:V∈VZ b H P):#(Ua b V)=n-(b-1):=by
  unfold Ua gU;rw[i9 (bT V) (by rw[a V v];omega),a V v,bB,
   show b-(b-1)=1 by omega];simp
 rw[aX rfl q,qS,smul_eq_mul]
lemma Ue(h:bs n b x)(u:x<=996/1000):
 (b:Real)*nu n b*Ln n b<=1/100000000∧
 (n:Real)*(1/Lw (b-1))<=Ln n b∧(n:Real)*Ln n b^2<=1/100000000:=by
 have np:=g5 h;have bp:0<(b:Real):=by linarith[h.bL.1,(dN h.big).1]
 have o:=Xv Hd4;rw[Ln,h.mean];unfold bE Lw;refine⟨?_,?_,?_⟩
 ·apply(fD (by positivity) (by norm_num)).mp
  rw[fj (by positivity) (by positivity),fj bp.ne' (by positivity),
   fj bp.ne' (by positivity),eX np,eX np,eZ,lF]
  linarith only[(VN h).1,h.big,aW u (show 0<=log n by linarith[h.big]),o]
 ·apply(fD (by positivity) (by positivity)).mp
  rw[fj np.ne' (by positivity),eZ,lF,hL,fj bp.ne' (by positivity),
   eX np,gX (by have:=(bw h).2.1;omega),no]
  linarith only[(VN h).2.2,h.big,hI,lA (show(1:Real)<=b by
   linarith[h.bL.1,(dN h.big).1])]
 apply(fD (by positivity) (by norm_num)).mp
 rw[fj np.ne' (by positivity),hL,fj bp.ne' (by positivity),
  eX np,eZ,lF]
 push_cast;linarith only[o,h.big,(VN h).1]
def Uf(b:Nat)(H P:Lf n):=O5 b (H∪P) univ∪Ub b H P
lemma Ug(h:bs n b x)(u:x<=996/1000)(g:ev P)
 (a:Ll n b H)(w:∀V∈P,#V<=b-1)(m:gR H P)(j:#P<=n):
 Uf b H P⊆gY b H∧
 (∑U∈gY b H\Uf b H P,p (aA (H∪P)) U)<=1/100000:=by
 let G:=H∪P;have hb:=g4 h;have s U (i:U∈Ub b H P):U∈gY b H:=by
  obtain⟨V,v,t⟩:=Za i;exact(Uc hb g v t).1
 constructor
 ·refine mN (λ U i=>?_) (λ U i=>s U i)
  obtain⟨r,d⟩:=jb i;refine ka ⟨r,λ m=>?_⟩;have x:aI U⊆aA G:=gQ aI (dG _ m);obtain⟨E,e⟩:=Ze (show 0<#(aI U) by
   rw[aI,aP,(jc r).2];exact fF (by omega))
  exact Zc d e (x e)
 let S:=gY b H\Uf b H P;let D:=λ U:aG n=>∀V∈VW b P,¬V⊆U;rw[<-gi S D];refine lt (b:=1/1000000+2/100000000) (aa (VX h u a g m w j ?_) ?_) (by norm_num)
 ·intro U i
  obtain⟨i,k⟩:=jb i;obtain⟨t,p⟩:=ja i;refine⟨t,?_,k⟩;have l:¬Disjoint (aI U) (aA G):=λ d=>p (dG _
   (kb ⟨(ja t).1,d⟩))
  exact Zj (Zf (show(aI U∩aA G).Nonempty by obtain⟨E,m,n⟩:=ZA l;exact⟨_,kd ⟨m,n⟩⟩))
 let B:=(VW b P).filter λ V=>¬V⊆cC H;let T:=λ V=>(gY b H).filter λ U=>V⊆U;have f U (i:U∈S.filter (λ U=>¬D U)):∃V∈B,U∈T V:=by
  obtain⟨i,l⟩:=jb i;obtain⟨t,k⟩:=ja i;unfold D at l
  push Not at l
  obtain⟨V,v,e⟩:=l;exact⟨V,kb ⟨v,λ x=>k (cF _ (Zb
   ⟨V,kb ⟨v,x⟩,kb ⟨(ja t).1,e⟩⟩))⟩,
   kb ⟨t,e⟩⟩
 have d':ev (VW b P):=λ _ i _ k=>g (jb i).1 (jb k).1;have l:(#B:Real)<=2*b*nu n b:=by
  have k:=VY d' (bT _) (cC H);rw[cC,show univ\(univ\fz H)=fz H by ext;simp] at k
  linarith only[show(#B:Real)<=#(fz H) from Zh k,ZS a (Subset.refl H),
   aW a.1 (YN b)]
 obtain⟨i,r⟩:=VI a g m;refine(VQ f (p0 _)).trans (lt (aE (g:=λ _=>Ln n b) ?_) ?_)
 ·intro V v
  obtain⟨p,c⟩:=jb (jb v).1;refine VT h i r lf (mQ b) (cF _ p) (by omega) ?_ (Or.inl lf)
  intro U u;obtain⟨t,x⟩:=jb u;rw[ZN x,c];have y:=(jc (ja t).1).2;have b1:6<=b:=by exact_mod_cast (show(6:Real)<=b by linarith[h.bL.1,(dN h.big).1])
  omega
 rw[qS,aD];linarith only[aW l (show 0<=Ln n b by unfold Ln bE;positivity),(Ue h u).1]
lemma Uh(h:bs n b x)(u:x<=996/1000)(a:Ll n b H)(g:ev P)
 (w:∀V∈P,#V<=b-1):
 nu n b-1/100000000<=#(O5 b (H∪P) univ)*cx b:=by
 let G:=H∪P;have f:gU n b\O5 b G univ⊆d8 G univ b (cS 1 2+1):=by
  intro U i;obtain⟨s,j⟩:=ja i;have l:¬Disjoint (aI U) (aA G):=λ d=>j (kb ⟨s,d⟩);exact kb ⟨s,by simpa using Zf (show(aI U∩aA G).Nonempty by obtain⟨E,m,n⟩:=ZA l;exact⟨_,kd ⟨m,n⟩⟩)⟩
 have e:=(Zh (aC f)).trans (VO h
  (VG a g (λ V v=>(w V v).trans (cJ _ _))) lf lf
   (show 1<=b by have:=(bw h).2.1;omega))
 rw[dV (show O5 b G univ⊆gU n b from aJ _ _),
  gX (aC (show O5 b G univ⊆gU n b from aJ _ _)),jO] at e
 have y:bE n (-99998/100000)<=Ln n b:=
  (jv (show(1:Real)<=n by linarith[(bw h).1]) (by norm_num:-99998/100000<=(-997/1000:Real))).trans
  (Xo (by positivity) (by linarith[h.bL.1,(dN h.big).1]))
 have r:=aW e (cE b).le;rw[nI,μeq,ik] at r;change nu n b-_<=nu n b*_ at r;linarith only[r,(VV h u).1,bj y (show 0<=nu n b by unfold nu;positivity)]
set_option maxHeartbeats 2400000 in
lemma Ui(h:bs n b x)(u:x<=996/1000)(a:Ll n b H)(g:ev P)
 (w:∀V∈P,#V<=b-1)(m:gR H P)(j:#P<=n)
 {W:aG n->Real}(l:∀U∈gY b H,W U=1):
 let E:=nu n b+#(VW b P)*(n:Real)/Lw (b-1);let F:=aA (H∪P)
 Uf b H P⊆gY b H∧E-1/10000<=VB W F (Uf b H P) 0∧
 VB W F (gY b H) 2<=E+1/10000:=by
 intro E F;let S:=O5 b (H∪P) univ;let T:=Ub b H P;let U:=Uf b H P;let c:=b-1;let y:=1/Lw c;let μ:=nu n b;let δ:=Ln n b;have hb:=g4 h;obtain⟨s,r⟩:=Ug h u g a w m j;have k:Disjoint S T:=by
  refine Zd λ i a b=>?_;obtain⟨V,v,t⟩:=Za b;exact(Uc hb g v t).2.1 a
 have v (i) (t:i∈S):p F i=cx b:=by
  obtain⟨x,z⟩:=jb t;rw[p,fS (jc x).2,LA,cj z]
 have z (i) (t:i∈T):p F i=y:=by
  obtain⟨V,v,t⟩:=Za t;exact(Uc hb g v t).2.2
 have o (t:Real):VB W F U t=#S*(cx b+t*cx b^2)+#T*(y+t*y^2):=by
  unfold VB U Uf;rw[kX k,aX (s₁:=S) (g:=λ _=>cx b+t*cx b^2) rfl
   (λ i h=>by rw[l i (s (dG _ h)),Wc,v i h]),
   aX (s₁:=T) (g:=λ _=>y+t*y^2) rfl
   (λ i h=>by rw[l i (s (cF _ h)),Wc,z i h]),
   qS,qS,aD,aD]
 have f:(#S:Real)*cx b<=μ:=by
  unfold μ;rw[<-μeq];exact aW (Zh (jG ..)) (cE b).le
 have f':(#S:Real)*cx b^2<=1/100000000:=by
  linarith only[aW f (cE b).le,bj (p7 h u).1
   (show 0<=μ by unfold μ nu;positivity),(VV h u).1]
 let M:=#(VW b P);let R:=#(VZ b H P);have le:R<=M:=jG ..;have mn:M<=n:=(jG ..).trans j;have yp:0<=y:=by unfold y Lw;positivity
 have t:(#T:Real)=R*((n:Real)-c):=by
  rw[show T=Ub b H P from rfl,Ud hb g,ku,gX (by
   have: b<=n:=by exact_mod_cast (show(b:Real)<=n by linarith[(bw h).2.2.1,YN (α:=Real) b])
   omega)]
 have j':(#T:Real)<=M*(n:Real):=by
  rw[t];linarith only[aW (show(R:Real)<=M from Zh le) (YN n),
   ak (YN (α:=Real) R) (YN c)]
 obtain⟨i,ty,y'⟩:=Ue h u;have t2:(#T:Real)*y^2<=1/100000000:=by
  have q:(n:Real)*y<=δ:=ty;have e:1<=(n:Real):=by linarith[(bw h).1]
  linarith only[y',kI (show 0<=(n:Real)*y by positivity) q 2,aW e (bH δ),
   aW j' (bH y),aW (show(M:Real)<=n from Zh mn)
    (show 0<=(n:Real)*y^2 by positivity)]
 have d':ev (VW b P):=λ _ i _ k=>g (jb i).1 (jb k).1;have p2:(M:Real)-R<=2*b*μ:=by
  have k:=VY d' (bT _) (cC H);rw[cC,show univ\(univ\fz H)=fz H by ext;simp] at k
  have l:=(jJ (s:=VW b P) (λ V=>V⊆cC H));have e:(M:Real)<=R+#(fz H):=by
   exact_mod_cast (show M<=R+#(fz H) by unfold M R VZ;rw[<-l];exact jZ k _)
  linarith only[e,ZS a (Subset.refl H),aW a.1 (YN b)]
 have t1: (M:Real)*n*y-#T*y<=3/100000000:=by
  rw[t];have d:0<=δ:=by unfold δ Ln bE;positivity
  have n1:1<=μ:=(bw h).2.2.2.2.1;have q:(n:Real)*y<=δ:=ty;linarith only[i,aW p2 d,bj q (ZH (show(R:Real)<=M from Zh le)),
   aW (show(R:Real)<=n from Zh (le.trans mn)) (show 0<=(c:Real)*y by positivity),
   bj q (YN c),aW (show(c:Real)<=b from Zh (cJ _ _)) d,
   aW n1 (show 0<=(b:Real)*δ by positivity)]
 change U⊆_∧_<=VB W F U 0∧_;unfold E;rw[div_eq_mul_one_div,o];refine⟨s,by linarith only[t1,Uh h u a g w],?_⟩
 have b':VB W F (gY b H\U) 2<=3*(1/100000:Real):=by
  refine lt ?_ (bj r (by norm_num))
  rw[XV];refine aE λ i v=>?_;have q:p F i<=1:=by unfold p cI Lw;exact div_le_one_of_le₀ (po (by norm_num)) (by positivity)
  rw[l _ (ja v).1,Wc];linarith only[bj q (p0 F i)]
 have h':VB W F (gY b H) 2=VB W F (gY b H\U) 2+VB W F U 2:=(io s).symm;rw[h',o];linarith only[b',t2,f',f,aW j' yp]
variable {r:fB}
lemma Uj(g:ev P)(a:∀U∈P,#U<=b)(s:fz P⊆A)(R:aG n):
 hit P R<=#(aA P)∧(#(aA P):Real)<=hit P R+#(A\R)*(b:Real)^2:=by
 let T:=P.filter λ V=>¬V⊆R;have e:aA P⊆aI R∩aA P∪aA T:=by
  intro E i;obtain⟨V,v,y⟩:=Za i;by_cases m:V⊆R
  ·exact dG _ (kd ⟨pm m y,i⟩)
  exact cF _ (Zb ⟨V,kb ⟨v,m⟩,y⟩)
 refine⟨Zh (aC cO),
  (Zh ((aC e).trans (dK _ _))).trans ?_⟩
 rw[dI];refine aa lf ((Zh ek).trans ?_);rw[fu];refine(aE (g:=λ _=>(b:Real)^2) ?_).trans ?_
 ·intro U v
  rw[aI,aP];exact d6 (Zh (a U (jb v).1))
 rw[qS,aD];exact aW (Zh (VY g s R)) (bH _)
lemma Uk(s:U⊆cC H)(P:Lf n):p (aA (H∪P)) U=p (aA P) U:=by
 have e:Disjoint (aI U) (aA H):=by
  refine Zd λ E y z=>?_;obtain⟨V,v,h⟩:=Za z;obtain⟨a,i⟩:=Ze (show 0<#E by rw[(jc y).2];decide)
  exact(ja (s ((jc y).1 i))).2 (Zb
   ⟨V,v,(jc h).1 i⟩)
 have k:LA (aA (H∪P)) U=LA (aA P) U:=by
  unfold LA aA;rw[bX,show aI U\(H.biUnion aI∪P.biUnion aI)=(aI U\aA H)\aA P by
   ext;simp only[aA,ag,bF];tauto,cj e]
  rfl
 rw[p,k,p]
lemma Ul(h:bs n b x):
 (b:Real)^6*bE n (-1/750)<=1/100000000∧(n:Real)*(b:Real)^2*cx (b-1)<=1/100000000:=by
 have np:=g5 h;have bp:10^15<=(b:Real):=by linarith[h.bL.1,(dN h.big).1]
 have y:0<(b:Real):=by linarith
 have q:=(VN h).1;have l:=Xv Hd4;constructor
 ·unfold bE
  apply(fD (by positivity) (by norm_num)).mp
  rw[fj (by positivity) (by positivity),hL,eX np,eZ,lF]
  push_cast;linarith only[q,h.big,l]
 have k:(b:Real)<=d (b-1):=by
  unfold d;rw[cG,gX (by have:=(bw h).2.1;omega),no]
  nlinarith
 unfold cx;apply(fD (by positivity) (by norm_num)).mp
 rw[fj (by positivity) (by positivity),fj np.ne' (by positivity),hL,
  eX Hd0,eZ,lF]
 push_cast;linarith only[q,h.big,l,(VN h).2.2,aW k Hd8]
def Um(b:Nat)(H P:Lf n):=(B b H\P).filter λ U=>1<hit P U
lemma Un(h:bs n b x)(g:ev P)(w:∀V∈P,#V<=b-1)(j:#P<=n)
 {β:Real}(a:0<=β)(m:β*nu n (b-1)<=4*n)(q:β*nu n b<=8*b^2):
 β*(∑U∈Um b H P,p (aA P) U)<=1/1000000:=by
 have d:Ll n b (∅:Lf n):=by simp[Ll];unfold nu;positivity
 obtain⟨i,l⟩:=VI d g (by simp[gR,fz])
 have s:=VG d g (λ V v=>(w V v).trans (cJ _ _));rw[empty_union] at i l s;have z:=(bw h).2.1;have t:=VU (S:=Um b H P) h i l s (cJ b 1) (by omega) w
  (λ _=>-997/1000) (λ U u=>by
   obtain⟨x,y⟩:=jb u;obtain⟨r,p⟩:=ja x;exact⟨(jc r).2,y,p⟩) (λ _ _=>Or.inl lf)
 rw[qS,aD] at t;refine(bj t a).trans ?_;rw[eV,dZ β (b:Real),<-aT β,<-aT β];have np:=g5 h;have bp:0<(b:Real):=by exact_mod_cast (show 0<b by omega)
 have r:0<nu n b:=by linarith[(bw h).2.2.2.2.1]
 refine lt (b:=1/10000000+1/10000000) (aa ?_ ?_) (by norm_num)
 ·refine(bj (aW m (by unfold bE;positivity)) bp.le).trans ?_
  unfold bE;apply(fD (by positivity) (by norm_num)).mp
  rw[fj bp.ne' (by positivity),fj (by positivity) (by positivity),
   fj (by norm_num) np.ne',eX np,eZ,lF]
  linarith only[(VN h).1,h.big,Xv Hd6,
   Xv Hd5]
 apply eG _ r;have e:β*(#P:Real)*nu n b<=8*b^2*n:=by
  linarith only[aW q (YN n),aW (show(#P:Real)<=n from Zh j)
   (ak a r.le)]
 rw[ik];refine(aW e (by unfold bE;positivity)).trans ?_
 rw[h.mean];unfold bE;apply(fD (by positivity) (by positivity)).mp
 rw[fj (by positivity) (by positivity),fj (by positivity) np.ne',
  fj (by norm_num) (by positivity),hL,fj bp.ne' (by positivity),
  fj (by positivity) (by positivity),eX np,eX np,eZ,lF]
 push_cast;linarith only[(VN h).1,h.big,aW h.lo (show 0<=log n by linarith[h.big]),
  Xv Hd7,Xv Hd5]
def Uo(b:Nat)(H P:Lf n):=(B b H\P).filter λ U=>hit P U<=1
def Uq(b:Nat)(H P:Lf n):=Uo b H P∪VZ b H P
set_option maxHeartbeats 2800000 in
lemma Ur(h:bs n b x)(g:ev P)(w:∀V∈P,#V<=b-1)(j:#P<=n)
 {β:Real}(a:0<=β)(z:β<=1)(m:β*nu n (b-1)<=4*n)(q:β*nu n b<=8*b^2)
 (l:β^2*#(VW b P)<=4/100000)
 {W:aG n->Real}(v:∀U∈B b H,W U=β)
 (p':0<d #(cC H)):
 let c:=b-1;let R:=cC H;let Z:=β*nu #R c*(1+d c*(hit P R/d #R));let F:=aA (H∪P);let Y:=Z+β*#(VZ b H P)
 Z<=4*n -> Uq b H P⊆B b H∧Y-1/10000<=VB W F (Uq b H P) 0∧
 VB W F (B b H) 2<=Y+1/10000:=by
 intro c R Z F Y b';let J:=VZ b H P;let D:=Um b H P;let T:=Uo b H P;have k:J=B b H∩P:=by
  ext U;simp only[J,VZ,VW,B,aR,ac,ah];tauto
 have jt:J⊆P:=k.symm ▸ cO;have jt':J⊆B b H:=k.symm ▸ aN;have ts:T⊆B b H:=(aJ _ _).trans ss;have ds:D⊆B b H:=(aJ _ _).trans ss;have e:T∪D=B b H\P:=by
  ext U;simp only[T,D,Uo,Um,bF,ac];grind
 have f:Disjoint T D:=Zd λ U i m=>
  (not_lt_of_ge (jb i).2) (jb m).2
 have o:Disjoint (T∪D) J:=by rw[e];exact Zd λ U i m=>(ja i).2 (jt m)
 have pz:T∪D∪J=B b H:=by rw[e,k,sdiff_union_inter]
 have hb:(1:Real)<=b:=by linarith[h.bL.1,(dN h.big).1]
 let A:=cx c;have ap:0<=A:=(cE c).le;let X:=λ U=>β*(A*pay P 1 U);have y:(∑U∈T,X U)+(∑U∈D,X U)+(∑U∈J,X U)=Z:=by
  rw[<-kX f,<-kX o,pz];unfold X pay;simp only[<-XV,aH,Wc,qS,aD,XQ,B];rw[oG P _ _ p',aP];unfold Z R nu c A cx;ring
 have e1 U (i:U∈B b H):X U<=β*p (aA P) U:=by
  rw[VK P (jc i).2];apply bj _ a;apply bj _ ap;unfold pay hit;rw[fH];simpa[kV,cY,show(1:Real)+1=2 by norm_num] using XZ (by norm_num:(-2:Real)<=1) #(aI U∩aA P)
 have e2 U (i:U∈T):β*p F U=X U∧X U<=2*A:=by
  obtain⟨s,b0⟩:=jc (ts i);rw[show F=aA (H∪P) from rfl,Uk s,VK P b0];have r:hit P U=0∨hit P U=1:=by
   have y:#(aI U∩aA P)<=1:=by exact_mod_cast
    (show(#(aI U∩aA P):Real)<=1 from(jb i).2)
   unfold hit;exact_mod_cast (show #(aI U∩aA P)=0∨#(aI U∩aA P)=1 by omega)
  change β*(A*_)=_∧_;unfold X pay;rcases r with r|r<;>rw[r]<;>norm_num<;>linarith only[ap,aW z ap]
 have dj:(∑U∈D,X U)+(∑U∈J,X U)<=1/100000:=by
  refine lt (b:=1/1000000+2/100000000) (aa ?_ ?_) (by norm_num)
  ·refine lt (aE λ U i=>e1 U (ds i)) ?_
   rw[<-XV];exact Un h g w j a m q
  have q':(#J:Real)<=n:=Zh ((aC jt).trans j);refine lt (aE (g:=λ _=>A*(2*(b:Real)^2)) ?_) ?_
  ·intro U i
   have y:hit P U<=(b:Real)^2:=by
    refine lt (Zh (aC aN)) ?_;rw[aI,aP];exact d6 (Zh ((w U (jt i)).trans (cJ _ _)))
   have o:=tE P U (show(0:Real)<=1 by norm_num)
   refine(dQ (ak ap o) z).trans (bj ?_ ap);unfold pay;linarith only[y,show(1:Real)<=(b:Real)^2 from po hb]
  rw[qS,aD];linarith only[(Ul h).2,aW q' (ak ap (bH (b:Real)))]
 have ti:(∑U∈T,X U)<=Z:=by
  have nn (U):0<=X U:=ak a (ak ap (tE _ _ zo));linarith only[y,WU (s:=J) (λ U _=>nn U),WU (s:=D) (λ U _=>nn U)]
 have jx t:VB W F J t=#J*(β+t*β^2):=by
  unfold VB;refine(aX rfl (g:=λ _=>β+t*β^2) ?_).trans (by rw[qS,aD])
  intro U i;have l:p F U=1:=by
   have e:LA F U=∅:=Zx (gQ aI
    (cF H (jt i)))
   simp[p,e,cI,Lw]
  rw[v U (jt' i),l,XQ]
 have ty (t:Real):VB W F T t=∑U∈T,(X U+t*X U^2):=by
  apply aX rfl;intro U i;rw[v U (ts i),(e2 U i).1]
 refine⟨mN ts jt',?_,?_⟩
 ·rw[Uq,VB,kX (o.mono_left fK)]
  change _<=VB W F T 0+VB W F J 0;rw[ty,jx];simp only[eL,hO];unfold Y;linarith only[y,dj]
 have dt:VB W F D 2<=3/1000000:=by
  refine lt (b:=3*(β*(∑U∈D,p (aA P) U))) ?_
   (by linarith only[Un (H:=H) h g w j a m q])
  rw[XV,XV];refine aE λ U i=>?_;rw[v U (ds i),show F=aA (H∪P) from rfl,Uk (jc (ds i)).1];have y:p (aA P) U<=1:=by unfold p cI Lw;exact div_le_one_of_le₀ (po (by norm_num)) (by positivity)
  linarith only[bj (mul_le_one₀ z (p0 (aA P) U) y) (ak a (p0 (aA P) U))]
 have tt:VB W F T 2<=Z+16/100000000:=by
  rw[ty];refine(aE (g:=λ U=>X U+4*A*X U) ?_).trans ?_
  ·intro U i
   have q:=ak a (ak ap (tE P U zo));linarith only[bj (e2 U i).2 (show 0<=X U from q)]
  rw[aH,show(∑U∈T,4*A*X U)=4*A*(∑U∈T,X U) by rw[XV]]
  linarith only[ti,bj (ti.trans b') ap,(Ul h).2,
   aW (show(1:Real)<=(b:Real)^2 from po hb)
    (ak (YN n) ap)]
 have jj:(#J:Real)<=#(VW b P):=Zh (jG ..);have pa:VB W F (B b H) 2=VB W F T 2+VB W F D 2+VB W F J 2:=by
  unfold VB;rw[<-pz,kX o,kX f]
 rw[pa,jx];unfold Y;linarith only[dt,tt,l,bj jj (bH β)]
set_option maxHeartbeats 1600000 in
lemma Us{m f F A t:Real}{s:Nat}(h:bs n b x)
 (v:s<=n)(j:(n:Real)-s<=2*b*n*bE n (-1/750))
 (p:0<=F)(r:F<=f)(w:f<=(n:Real)*b)(i:f<=F+2*b^3*n*bE n (-1/750))
 (l:0<=A)(a:A<=t*m)(k:t*m<=2*n)
 (o:t*m<=A+16*b^2*n*bE n (-1/750)):
 let c:=b-1;let Y:=A*(1+d c*(F/d s))
 0<d s∧Y<=4*n∧|Y-(A+t*m*d c*f/d n)|<=1/10000:=by
 intro c Y;let z:=bE n (-1/750);let D:=d c;change (n:Real)-s<=2*b*n*z at j;change t*m<=A+16*b^2*n*z at o;change f<=F+2*b^3*n*z at i;have z1:0<=z:=by unfold z bE;positivity
 have np:=g5 h;have bp:(1:Real)<=b:=by linarith[h.bL.1,(dN h.big).1]
 have q:0<=D:=YN _;have u:D<=(b:Real)^2:=d6 (Zh (cJ _ _));have s1 (k:Nat) (l:k<=6):(b:Real)^k*z<=1/100000000:=(aW (fT bp l) z1).trans (Ul h).1;have s2:((n:Real)^2)<=4*d n:=by rw[d,cG];nlinarith[(bw h).1]
 have nd:0<d n:=by nlinarith
 have sd:d s<=d n:=Zh (cH _ v);have g:d n-d s<=2*b*z*(n:Real)^2:=by
  rw[d,d,cG,cG];have y:0<=(n:Real)-s:=ZH (Zh v);linarith only[bH ((n:Real)-s),aW j np.le,y]
 have sr:(n:Real)^2<=8*d s:=by linarith only[s2,g,aW (s1 1 (by decide)) (bH (n:Real)),bH (n:Real)]
 have sp:0<d s:=by nlinarith
 let E:=t*m*D*f/d n;let X:=A*D*F/d s;have x0:0<=X:=by unfold X;positivity
 have xe:X*d s=A*D*F:=bI _ sp.ne';have ee:E*d n=t*m*D*f:=bI _ nd.ne';have te:0<=t*m:=l.trans a;have e0:E<=8*(b:Real)^3:=by
  apply eG _ nd;linarith only[ee,aW s2 (show 0<=(b:Real)^3 by positivity),bk
   (bk k u q (by positivity)) w (p.trans r) (by positivity)]
 have y1:X-E<=1/10000:=by
  apply eG _ sp;linarith only[xe,ee,aW sr (show(0:Real)<=1 by norm_num),bk e0 g (ZH sd)
   (by positivity),aW (s1 4 (by decide)) (bH (n:Real)),bH (n:Real),
   bk (aW a q) r p (ak te q)]
 have y2:E-X<=1/10000:=by
  apply eG _ nd;have a1:t*m-A<=16*b^2*n*z:=by linarith only[o]
  have i1:f-F<=2*b^3*n*z:=by linarith only[i]
  linarith only[ee,xe,bj sd x0,s2,aW (s1 5 (by decide)) (bH (n:Real)),
   bH (n:Real),bk (bk a1 u q (by positivity)) w (p.trans r) (by positivity),
   bk (bk (a.trans k) u q (by positivity)) i1 (ZH r) (by positivity)]
 have zz:1<=(n:Real)*z:=by
  unfold z bE;rw[cY,<-Wo np.ne'];exact He5 (by linarith[(bw h).1]) (by norm_num)
 have y:Y=A+X:=by unfold Y X D;ring
 refine⟨sp,?_,?_⟩
 ·linarith only[y,k,a,y1,e0,bj zz (show 0<=(b:Real)^3 by positivity),
   aW (s1 3 (by decide)) np.le,(bw h).1]
 change |Y-(A+E)|<=_;exact He3.mpr ⟨by linarith only[y,y2],by linarith only[y,y1]⟩
def Ut(b:Nat)(H P:Lf n):=Uf b H P∪Uq b H P
set_option maxHeartbeats 3500000 in
lemma JC(a:bs n b x)(u:x<=996/1000)(h:mI b k H j r)
 {Q:Lf n}(w:Q∈Lr H j)(sh:P∈dF (cC Q) (k-j) (b-1) r)
 (ad:gR H P)(l:Real){t:Real}(tp:0<=t)(tu:t<=2):
 let c:=b-1;let m:=(r c:Real);let V:=nu #(cC H) c;let f:=dD c r;let q:=m/V;let F:=aA (H∪P);let W:=LF (n:=n) b l q t;let D:=nu n b+m*n/Lw c+(1-exp (-(t*q)))*V+t*m*d c*f/d n+t*q*m
 Ut b H P⊆Vz b H∧D-1/1000<=VB W F (Ut b H P) 0∧
 VB W F (Vz b H) 2<=D+1/1000:=by
 intro c m V f q F W D;let R:=cC H;let A:=cC Q;let μ:=nu n b;let z:=bE n (-1/750);let β:=1-exp (-(t*q));let J:=#(VZ b H P);have reg:=h.2.2.1.1;have hb:=g4 a;have cc:1<=c:=by unfold c;omega
 have bp:(1:Real)<=b:=by exact_mod_cast (show 1<=b by omega)
 have np:=g5 a;obtain⟨_,z2,z3,_,z5⟩:=Vj a u;obtain⟨_,y,_,v,o⟩:=Vk a u h w;change 1<=μ*z at z2;change μ<=n*z at z3;change ((n-b*j:Nat):Real)-#R<=2*b*μ*z at y;obtain⟨m1,_,_,f1⟩:=fR h.2.2.2.2.2.2.1 cc;have M1:((n-b*j:Nat):Real)<=n:=Zh (cJ _ _);have m2:m<=n:=m1.trans M1;have m0:0<=m:=YN _;have f2:f<=(n:Real)*b:=f1.trans (bk M1 (Zh (cJ _ _)) (YN _) np.le);have q0:0<=q:=YU m0 v.le;have eq:q*V=m:=bI _ v.ne';have q1:q*μ<=4*b^2:=by
  apply gs _ np;linarith only[bj z5 q0,bj o (show 0<=q*b^2 by positivity),
   bj (eq.le.trans m2) (bH (b:Real))]
 have zp:0<=z:=by unfold z bE;positivity
 have q2:q<=4*b^2*z:=by linarith only[bj z2 q0,aW q1 zp]
 have q3:q^2*m<=1/100000:=(Vm a u h w).2.2.2.2.2.2.2;have t0:0<=t*q:=ak tp q0;have be:β<=t*q:=by unfold β;linarith only[fg (-(t*q))]
 have b0:0<=β:=ZH (ZL (ZF t0));have b1:β<=1:=eD _ (iB _).le;have b2:β<=2*q:=be.trans (aW tu q0);have b3:t*q<=β+4*q^2:=by
  have s:=aW (fg (t*q)) (iB (-(t*q))).le;rw[<-lB,Yk,nL] at s;unfold β at b2 ⊢;linarith only[s,bk b2 (aW tu q0) t0 (by positivity)]
 have e:β*V<=t*m:=by linarith only[aW be v.le,bZ (t*·) eq]
 have e':t*m<=2*n:=bk tu m2 m0 (by norm_num)
 have o':t*m<=β*V+16*b^2*n*z:=by
  linarith only[aW b3 v.le,bZ (t*·) eq,bZ (q*·) eq,
   bk q2 m2 m0 (by positivity)]
 have sc:=sh;simp only[dF,kJ,ac] at sc;obtain⟨⟨_,g,p,_,sz⟩,ct⟩:=sc;have s:fz P⊆A:=p.subset;have pc: #P<=n:=by
  have i:=VY g (bT _) ∅;have j:P.filter (λ V=>¬V⊆∅)=P:=filter_true_of_mem λ V m d=>by
   have:=aC d;rw[dY] at this;have:=(sz V m).1;omega
  rw[j] at i;simpa using i
 have m':#(VW b P)=r c:=ct c (fo.mpr ⟨cc,lf⟩);have fs V (i:V∈P):#V<=b-1:=(sz V i).2;have fs':(#(aA P):Real)=dD c r:=by
  simpa[aA] using Vo (H:=∅) sh (by simp[gR,fz])
 obtain⟨i,i'⟩:=Uj g (λ V v=>(fs V v).trans (cJ _ _)) s R;rw[fs'] at i i';have rn:#R<=n:=by simpa using gA R
 have rs:(n:Real)-#R<=2*b*n*z:=by
  have p:#(fz H)<=n:=by simpa using gA (fz H)
  unfold R cC;rw[dV (bT _),bB,gX p];linarith only[ZS reg (Subset.refl H),aW reg.1 (YN b),aW z3 (YN b)]
 have rr:R⊆A:=by
  apply dk (Subset.refl _);intro v m;obtain⟨V,e,v⟩:=Za m;exact Zb ⟨_,(Zm (jb w).1) e,v⟩
 have pA:#A=n-b*j:=by
  obtain⟨s,h,d'⟩:=jb w;rw[show A=cC Q by rfl,cC,dV (bT _),bB,fz,
   iC (show(Q:Set (aG n)).PairwiseDisjoint id from d'),
   aX (s₁:=Q) (f:=λ U=>#(id U)) (g:=λ _=>b) rfl
    (λ U hu=>(reg.2.1 _ (Zm s hu)).1)]
  simp[h,cY]
 have ca:(#(A\R):Real)=(#A:Real)-#R:=by
  rw[dV rr,gX (aC rr)]
 have mc:m-J<=2*b*μ*z:=by
  have d':ev (VW b P):=λ _ i _ k=>g (jb i).1 (jb k).1;have e:fz (VW b P)⊆A:=by
   intro x i;obtain⟨V,v,i⟩:=Za i;exact s (Zb ⟨_,(jb v).1,i⟩)
  have k:=VY d' e R;have f:=jJ (s:=VW b P) (λ V=>V⊆R);have t:#(VW b P)<=J+#(A\R):=f.ge.trans (jZ k _);rw[m'] at t;have j:m<=J+(#(A\R):Real):=by unfold m;exact_mod_cast t
  rw[ca,pA] at j;linarith only[j,y]
 have mc':(J:Real)<=m:=Zh ((jG ..).trans_eq m');have b4:t*q*m-1/10000<=β*J:=by
  have i:(b:Real)^3*z<=1/100000000:=(aW (fT bp (by decide:3<=6)) zp).trans (Ul a).1
  linarith only[aW b3 m0,q3,i,bj mc b0,aW (bk b2 (le_refl μ)
   (show 0<=μ by unfold μ nu;positivity) (by positivity))
   (show 0<=(b:Real)*z by positivity),aW q1 (show 0<=(b:Real)*z by positivity)]
 have t':f<=hit P R+2*b^3*n*z:=by
  rw[ca] at i';have d:(#A:Real)<=n:=by rw[pA];exact M1
  linarith only[i',aW d (bH (b:Real)),aW rs (bH (b:Real))]
 obtain⟨dp,z',j'⟩:=Us a rn rs (oY P R) i f2 t' (ak b0 v.le) e e' o';have q':β*nu n b<=8*b^2:=by linarith only[q1,aW b2 (show 0<=μ by unfold μ nu;positivity)]
 have f':β*nu n (b-1)<=4*n:=by linarith only[bj o b0,e,e']
 have b':β^2*#(VW b P)<=4/100000:=by
  rw[m'];linarith only[aW (kI b0 b2 2) m0,q3]
 obtain⟨c',c0,c1⟩:=Ur (W:=W) a g fs pc b0 b1 f' q' b' (by
  intro U t;have y:=(jc t).2;unfold W;rw[LF,bA (by omega),bA (by omega)]) dp z'
 obtain⟨s',s0,s1⟩:=Ui (W:=W) a u reg g fs ad pc (λ U t=>by
  unfold W;rw[LF,aZ (jc (ja t).1).2])
 rw[m'] at s0 s1;have d:Disjoint (gY b H) (B b H):=by
  refine Zd λ U i j=>?_;have:=(jc (ja i).1).2;have:=(jc j).2;omega
 have split (S T:Lf n) (e:Disjoint S T) (z:Real):
  VB W F (S∪T) z=VB W F S z+VB W F T z:=kX e
 obtain⟨l1,l2⟩:=He3.mp j';refine⟨Ve s' c',?_,?_⟩
 ·rw[Ut,split _ _ (d.mono s' c')]
  unfold D;linarith only[s0,c0,l1,b4]
 rw[Vz,split _ _ d];unfold D;linarith only[s1,c1,l2,bk be mc' (YN _) t0]
lemma JT: Reg λ n b x=>∀k (H:Lf n),x<=996/1000->∀j r,mI b k H j r->
 ∀i∈(Lu b k H j r).C,
 let c:=b-1;let m:=(r c:Real);let V:=nu #(cC H) c;let f:=dD c r;let q:=m/V;let F:=aA (H∪i.2);let L:=Ut b H i.2;let t:=1+10/bE n (249/1000);let w:=LF (n:=n) b (2*(q*V*d c-f)/d n) q;let D:=λ s=>nu n b+m*n/Lw c+(1-exp (-(s*q)))*V+s*m*d c*f/d n+s*q*m
 (∑U∈gY b H,(p (aA H) U-cx b))<=1/10000∧
 VB (w 1) F (Vz b H) 2<=D 1+1/1000∧
 L⊆Vz b H∧D t-1/1000<=VB (w t) F L 0:=by
 apply Eventually.of_forall;intro n b x a k H u j r h i m c m0 V f q0 F L t w D;change i∈lZ (Lr H j) (k-j) c r (gR H) at m;obtain⟨ma,sh,ad⟩:=(jb m).2;obtain⟨_,_,_,_,e,z,_⟩:=Vm a u h ma;obtain⟨p,q,_⟩:=Vx e z;have y:=JC a u h ma sh ad (2*(q0*V*d c-f)/d n) p q;refine⟨tL a u h.2.2.1.1,?_,?_⟩
 ·exact(JC a u h ma sh ad (2*(q0*V*d c-f)/d n) (by norm_num:0<=(1:Real)) (by norm_num)).2.2
 exact⟨y.1,y.2.1⟩
end
section
variable {n b k j c t:Nat}{x w:Real}{H P G S F:Lf n}{U V A B R:aG n}
def zZ(n:Nat):=bE n (-1/750)
lemma z0Z(n:Nat):0<=zZ n:=by unfold zZ bE;positivity
lemma Uu(U A B:aG n)(i:#(A∩B)<=2): #(U∩A)+#(U∩B)<=#(U∩(A∪B))+2:=by
 rw[Xl,<-cA];have:=(aC (eR (show U∩A⊆A from cO)
  (show U∩B⊆B from cO))).trans i
 omega
lemma Uv(U V:aG n):aI U∩aI V=aI (U∩V):=by
 ext;simp only[aI,ah,aR,gK];tauto
lemma Uw(U A B:aG n)(e:#U=k):
 p (aI A∪aI B) U<=cx k*2^(d #(U∩A)+d #(U∩B)):=by
 have h:=bZ (Nat.cast (R:=Real)) (bO (aI U) (aI A∪aI B));rw[dI,Xl,Uv,Uv] at h;have a:(#(aI (U∩A)∪aI (U∩B)):Real)<=d #(U∩A)+d #(U∩B):=by
  simpa[d,aI] using (aB (α:=Real)).mpr (dK (aI (U∩A)) (aI (U∩B)))
 rw[show(#(aI U):Real)=d k by simp[aI,d,e]] at h
 rw[p,cI,Lw,eZ,<-fH,<-kz Hd1,cx,
  <-hN Hd0]
 exact jv (by norm_num) (by unfold LA;linarith only[a,h])
lemma Ux(a:bs n b x)(s:#V<=2*b)(l:k<=b)(r:t<=b):
 (∑U∈(univ:aG n).powersetCard k,if t<=#(U∩V) then (1:Real) else 0)<=
 (n.choose k:Real)*bE n (-999/1000)^t:=by
 have bn:b<=n:=by exact_mod_cast (show(b:Real)<=n by linarith[(bw a).2.2.1,YN (α:=Real) b])
 have o:=lL (R:=(univ:aG n)) (t:=k) V (l:=t) (by rw[bB];omega)
   (show 0<=bE n (-999/1000) by unfold bE;positivity)
   (by rw[bB]
       have h:(#V:Real)<=2*b:=by exact_mod_cast s
       linarith only[boundD a r,bH (b:Real),
         bk h (Zh l) (YN _) (by positivity)])
 rwa[aP,bB] at o
def Uy(b t:Nat):=min ((t:Real)^2*2) (4/10*(b:Real)*(t+2))
lemma Uz(a:bs n b x)(r:2<=t){y:Real}
 (e:-997/1000<=y∨-199/100<=y∧3<=t):
 4*(n:Real)*bE n (-999/1000)^t*2^Uy b t<=bE n y:=by
 have np:=g5 a;have p:0<=log 2:=by linarith only[gG]
 have h:=a.big;have nn:0<=log n:=by linarith
 unfold bE;apply(fD (by positivity) (by positivity)).mp
 rw[fj (by positivity) (by positivity),fj (by positivity) (by positivity),
  fj (by positivity) np.ne',hL,eX np,eX Hd0,eX np]
 have q:=Xv Hd6;by_cases g:(t:Real)<=40
 ·have v:Uy b t<=3200:=(gC _ _).trans (by nlinarith[YN (α:=Real) t])
  rcases e with e|⟨e,j⟩
  ·linarith only[h,aW v p,q,hI,aW (show(2:Real)<=t by exact_mod_cast r) nn,aW e nn]
  linarith only[h,aW v p,q,hI,aW (show(3:Real)<=t by exact_mod_cast j) nn,aW e nn]
 have v:Uy b t<=4/10*(b:Real)*(t+2):=eK _ _;linarith only[h,aW v p,q,aW (VN a).2.1 (show 0<=(t:Real)+2 by positivity),
  aW (iV g) nn,aW (show -199/100<=y from e.elim (by intro h;linarith) And.left) nn]
set_option maxHeartbeats 1800000 in
lemma UA(a:bs n b x)(i:#(A∩B)<=2)(l:k<=b)
 (y:#A<=b)(z:#B<=b)(p0:0<=w)(m:w*nu n k<=4*n)
 {d0:Real}(h:-997/1000<=d0∨-199/100<=d0∧∀U∈S,3<=#(U∩(A∪B)))
 (e:∀U∈S,#U=k∧2<=#(U∩(A∪B))∧
  5*#(U∩A)<=4*k∧5*#(U∩B)<=4*k):
 (∑U∈S,w*p (aI A∪aI B) U)<=((b:Real)+1)*bE n d0:=by
 let D:=A∪B;have v:#D<=2*b:=(dK _ _).trans (by omega)
 have f U (h:U∈S):#(U∩D)∈range (k+1):=S4 (mJ
  ((aC aN).trans_eq (e U h).1))
 rw[<-hH (g:=λ U=>#(U∩D)) f];refine lt (aE (g:=λ _=>bE n d0) ?_) ?_
 ·intro t ht
  have r:t<=k:=mL (S3 ht);let T:=S.filter λ U=>#(U∩D)=t;rcases T.eq_empty_or_nonempty with h0|⟨U,u⟩
  ·rw[show S.filter (λ U=>#(U∩D)=t)=∅ from h0,WM];unfold bE;positivity
  have zt:-997/1000<=d0∨-199/100<=d0∧3<=t:=h.imp_right λ p=>
   ⟨p.1,(p.2 _ (jb u).1).trans_eq (jb u).2⟩
  have g:2<=t:=((e _ (jb u).1).2.1.trans_eq (jb u).2);refine lt (b:=∑_∈T,w*(cx k*2^Uy b t)) (aE ?_) ?_
  ·intro X h
   obtain⟨o,j⟩:=jb h;obtain⟨s,_,a1,a2⟩:=e X o;apply bj _ p0;refine(Uw X A B s).trans (bj (jv (by norm_num) ?_) (cE _).le)
   have c:#(X∩A)+#(X∩B)<=t+2:=(Uu X A B i).trans (by rw[<-j])
   apply N7
   ·have d (Y:aG n) (hy:Y⊆D):d #(X∩Y)<=(t:Real)^2:=
     d6 (Zh ((aC (eR Subset.rfl hy)).trans_eq j))
    linarith only[d A fK,d B gP]
   have h1:5*(#(X∩A):Real)<=4*b:=by exact_mod_cast (show 5*#(X∩A)<=4*b by omega)
   have h2:5*(#(X∩B):Real)<=4*b:=by exact_mod_cast (show 5*#(X∩B)<=4*b by omega)
   have h3:(#(X∩A):Real)+#(X∩B)<=t+2:=by exact_mod_cast c
   rw[d,d,cG,cG];linarith only[aW h1 (YN #(X∩A)),aW h2 (YN #(X∩B)),
    aW h3 (YN b),YN (α:=Real) #(X∩A),YN (α:=Real) #(X∩B)]
  have s:T⊆(gU n k).filter λ U=>t<=#(U∩D):=λ U h=>
   kb ⟨kc ⟨bT _,(e _ (jb h).1).1⟩,(jb h).2.ge⟩
  have z:=Ux a v l (r.trans l);rw[jM] at z;have o:=(Zh (aC s)).trans z;rw[qS,aD];apply(aW o (by unfold cx;positivity)).trans
  unfold nu at m;unfold cx;linarith only[aW m (show 0<=bE n (-999/1000)^t*2^Uy b t by unfold bE;positivity),Uz a g zt]
 rw[qS,aD,YJ,dI,no];exact aW (by gcongr) (by unfold bE;positivity)
lemma UB(y:0<b)(v:#A<=b)(r:t<=k)(l:b<=k+1)
 (e:∀U∈S,#U=k∧#(U∩A)=t):
 (#S:Real)<=b*((b:Real)*n)^(k-t):=by
 have h:#S<=#(A.powersetCard (#A-t)×ˢ(univ:aG n).powersetCard (k-t)):=by
  apply lI (λ U=>(A\U,U\A))
  ·intro U u
   obtain⟨g,j⟩:=e U u;exact Zp ⟨kc ⟨ss,by rw[kH,j]⟩,
    kc ⟨bT _,by rw[kH,cU,j,g]⟩⟩
  intro U u W w h;obtain⟨a,c⟩:=Prod.mk.inj h;ext v;have g:=S9 a v;have y:=S9 c v;simp only[ag] at g y;tauto
 rw[iT,aP,aP,bB] at h;rw[mX,<-aT,<-pow_succ'];have o:A.card.choose (#A-t)<=b^(k-t+1):=(fd _ _).trans
  ((gv v _).trans (lN y (by omega)))
 exact_mod_cast h.trans (ig o (fd _ _))
lemma UC(a:bs n b x)(l:b<=k+1)(s:t<k)(v:4*k<5*t):
 ((b:Real)*n)^(k-t)*(cx k*2^(d t+d (k-t+2)))<=bE n (-997/1000):=by
 have np:=g5 a;have bp:0<(b:Real):=by linarith[a.bL.1,(dN a.big).1]
 have z:0<=log 2:=by linarith only[gG]
 have o:4*(b:Real)<=5*t+4:=by exact_mod_cast (show 4*b<=5*t+4 by omega)
 have e:log b+log n-((t:Real)-2)*log 2<=-1/2*log n:=by
  linarith only[(VN a).1,(VN a).2.2,a.big,aW o z,hI]
 unfold bE cx d;apply(fD (by positivity) (by positivity)).mp
 rw[fj (by positivity) (by positivity),hL,fj bp.ne' np.ne',
  fj (by positivity) (by positivity),eX np,eX Hd0,
  eX Hd0,cG,cG,cG,
  dI,gX s.le]
 push_cast;by_cases h:t+1=k
 ·have o:(b:Real)<=t+2:=by exact_mod_cast (show b<=t+2 by omega)
  rw[<-h,dI,no];linarith only[(VN a).1,(VN a).2.2,a.big,aW o z,hI]
 have r:(k:Real)-t>=2:=by linarith only[show(t:Real)+2<=k by exact_mod_cast (show t+2<=k by omega)]
 linarith only[bj e (show 0<=(k:Real)-t by linarith),
  aW r (show 0<=log n by linarith[a.big]),a.big,hI]
set_option maxHeartbeats 1500000 in
lemma UD(a:bs n b x)(i:#(A∩B)<=2)(l:k<=b)(l':b<=k+1)
 (y:#A<=b)(p0:0<=w){δ:Real}(m:w*bE n (-997/1000)<=δ)
 (e:∀U∈S,#U=k∧4*k<5*#(U∩A)∧(U⊆A->w<=δ)):
 (∑U∈S,w*p (aI A∪aI B) U)<=((b:Real)+1)*((b:Real)*δ):=by
 have f U (h:U∈S):#(U∩A)∈range (k+1):=S4 (mJ
  ((aC aN).trans_eq (e U h).1))
 have tz:0<=δ:=(ak p0 (by unfold bE;positivity)).trans m
 have bp:(1:Real)<=b:=by linarith[a.bL.1,(dN a.big).1]
 rw[<-hH (g:=λ U=>#(U∩A)) f];refine lt (aE (g:=λ _=>(b:Real)*δ) ?_) ?_
 ·intro t ht
  have r:t<=k:=mL (S3 ht);let T:=S.filter λ U=>#(U∩A)=t;rcases T.eq_empty_or_nonempty with h|⟨U,u⟩
  ·rw[show S.filter (λ U=>#(U∩A)=t)=∅ from h,WM];positivity
  obtain⟨o,j⟩:=jb u;obtain⟨s,v,d'⟩:=e U o;have c:=UB (S:=T) (show 0<b by have:=(bw a).2.1;omega) y r l'
   (λ X h=>⟨(e _ (jb h).1).1,(jb h).2⟩)
  rcases r.eq_or_lt with r|r
  ·have h:U⊆A:=by
    have f:U∩A=U:=aL aN (by omega)
    rw[<-f];exact cO
   refine lt (b:=∑_∈T,w) (aE λ X _=>eT p0 ?_) ?_
   ·unfold p cI Lw
    exact(bV Vh (po (by norm_num))).trans (by norm_num)
   rw[r,nG,fY,XQ] at c;rw[qS,aD];exact(bk c (d' h) p0 (YN _)).trans_eq (by ring)
  rw[j] at v;have z:=cE k;refine lt (b:=∑_∈T,w*(cx k*2^(d t+d (k-t+2)))) (aE ?_) ?_
  ·intro X h
   obtain⟨u,f⟩:=jb h;have j:=(e X u).1;have q:=(Uu X A B i).trans (Nat.add_le_add_right
    ((aC aN).trans_eq j) 2)
   refine bj ((Uw X A B j).trans ?_) p0;rw[f];exact bj (jv (by norm_num) (add_le_add_right
    (Zh (cH 2 (show #(X∩B)<=k-t+2 by omega))) _)) z.le
  rw[qS,aD];refine(aW c (by positivity)).trans ?_
  linarith only[bj (UC a l' r v) (ak (YN b) p0),bj m (YN b)]
 rw[qS,aD,YJ,dI,no];exact aW (by gcongr) (by positivity)
variable {W:aG n->Real}{h q:Real}
lemma UE(F X:Lf n)(i:aG n)(u:0<=W i):0<=LD W F X i:=by
 unfold LD;split
 ·exact lf
 exact ak u (p0 ..)
lemma UF{X:Lf n}(u:LA (F∪X) U≠LA F U):
 ∃E∈aI U,E∈X:=by
 by_contra! v;apply u;ext E;simp only[LA,ag,bF];specialize v E;tauto
lemma UG(e:U∈O5 k G R):LA (aA G) U=aI U:=
 cj (jb e).2
lemma UH(e:U∈O5 k G R):#U=k:=(jc (jb e).1).2
lemma UI(a:bs n b x)(i:#(A∩B)<=2)(l:k<=b)(l':b<=k+1)
 (y:#A<=b)(z:#B<=b)(p0:0<=w)(m:w<=1)(v:w*nu n k<=4*n)
 (e:∀U∈S,U∈O5 k G R∧W U=w∧(U⊆A∨U⊆B->w<=4*b^2*zZ n)):
 bill W (aA G) (aI A∪aI B) S<=20*b^4*zZ n:=by
 let X:=aI A∪aI B;let F:=aA G;let T:=S.filter λ U=>LA (F∪X) U≠LA F U;have d:bill W F X S=∑U∈T,w*p X U:=by
  unfold bill T;rw[bv];refine aX rfl λ U u=>?_;have g:=UG (e U u).1;have h:LA (F∪X) U=LA F U\X:=by ext;simp[LA];tauto
  rw[g] at h;by_cases j:LA (F∪X) U=LA F U
  ·simp[LD,j]
  rw[LD,bA j,aZ j,(e U u).2.1,p,h];rfl
 have s U (u:U∈T):#U=k:=
  UH (e U (jb u).1).1
 have f U (u:U∈T):2<=#(U∩(A∪B)):=by
  obtain⟨E,j,o⟩:=UF (jb u).2;obtain⟨r,h⟩:=jc j;rw[<-h];apply aC (WH r _);rcases je o with g|g
  ·exact(jc g).1.trans fK
  exact(jc g).1.trans gP
 let L:=λ V:aG n=>λ U:aG n=>4*k<5*#(U∩V);let D:=T.filter λ U=>¬L A U;rw[d,<-gi T (L A),<-gi D (L B)];have t:=z0Z n;have p:(1:Real)<=b:=by linarith[a.bL.1,(dN a.big).1]
 have m1:w*bE n (-997/1000)<=4*b^2*zZ n:=by
  have g:bE n (-997/1000)<=zZ n:=jv (by linarith[(bw a).1]) (by norm_num)
  linarith only[aW m (show 0<=bE n (-997/1000) by unfold bE;positivity),g,t,aW (po p (n:=2)) t]
 refine lt (aa (UD a i l l' y p0 m1 ?_)
  (aa (b:=((b:Real)+1)*(b*(4*b^2*zZ n))) ?_ (UA a i l y z p0 v (d0:=-1/750) (Or.inl (by norm_num)) ?_))) ?_
 ·intro U u
  obtain⟨r,j⟩:=jb u;exact⟨s U r,j,λ h=>(e _ (jb r).1).2.2 (Or.inl h)⟩
 ·unfold X;rw[union_comm (aI A)]
  refine UD a (A:=B) (B:=A) (by rw[cU];exact i) l l' z p0 m1 ?_
  intro U u;obtain⟨r,j⟩:=jb u;have h:U∈T:=(jb r).1;exact⟨s U h,j,λ g=>(e _ (jb h).1).2.2 (Or.inr g)⟩
 ·intro U u
  obtain⟨r,j⟩:=jb u;obtain⟨h,v⟩:=jb r;exact⟨s U h,f U h,Xr v,Xr j⟩
 change _+(_+((b:Real)+1)*zZ n)<=_;linarith only[aW (fT p (show 3<=4 by decide)) t,aW (fT p (show 1<=4 by decide)) t,
  aW (po p (n:=4)) t,t]
def UJ(b:Nat)(G:Lf n)(R:aG n):=
 O5 b G R∪O5 (b-1) G R∪aI univ
def UK(n b:Nat):=64*b^4*zZ n
lemma UM(a:h<=0)(u:0<=q)(b:Nat)(U:aG n):0<=LF b h q 1 U:=by
 unfold LF;simp only[Wc];split_ifs
 ·exact zo
 ·exact ZH (ZL a)
 exact ZH (ZL (ZF u))
structure UN(n b:Nat)(x h q:Real):Prop where
 a:bs n b x
 u:x<=996/1000
 q0:0<=q
 q1:q<=4*b^2*zZ n
 q2:q*nu n (b-1)<=2*n
 h0:h<=0
 h1:-h<=8*b*zZ n
lemma UO(a:bs n b x):5<=b:=by
 exact_mod_cast (show(5:Real)<=b by linarith[a.bL.1,(dN a.big).1])
set_option maxHeartbeats 2000000 in
lemma UP(a:UN n b x h q)(i:#(A∩B)<=2)
 (y:#A<=b)(z:#B<=b)
 (l:S⊆UJ b G R)(j:∀U∈S,#U=b->¬(U⊆A∨U⊆B)):
 bill (LF b h q 1) (aA G) (aI A∪aI B) S<=UK n b:=by
 let W:=LF (n:=n) b h q 1;let X:=aI A∪aI B;let F:=aA G;let D:=λ U:aG n=>#U=b;let T:=S.filter λ U=>¬D U;let L:=λ U:aG n=>#U=b-1;have hb:=UO a.a;have bp:(1:Real)<=b:=by exact_mod_cast (show 1<=b by omega)
 have cl U (u:U∈S):U∈O5 b G R∨U∈O5 (b-1) G R∨#U=2:=by
  rcases je (l u) with g|g
  ·exact(je g).imp_right Or.inl
  exact Or.inr (Or.inr (jc g).2)
 have p:=z0Z n;have l1:bill W F X (S.filter D)<=20*b^4*zZ n:=by
  refine UI (G:=G) (R:=R) (k:=b) (w:=1) a.a i lf (by omega) y z
   zo lf ?_ ?_
  ·have u:=jv (show(1:Real)<=n by linarith[(bw a.a).1]) (show x<=1 by linarith[a.u])
   rw[Ws] at u;rw[a.a.mean,bE];linarith
  intro U u;obtain⟨g,d⟩:=jb u;change #U=b at d;refine⟨?_,by simp[W,LF,d],λ t=>(j _ g d t).elim⟩
  rcases cl U g with r|r|r
  ·exact r
  ·have:=UH r;omega
  omega
 let β:=1-exp (-q);have r:β<=q:=by unfold β;linarith only[fg (-q)]
 have l2:bill W F X (T.filter L)<=20*b^4*zZ n:=by
  refine UI (G:=G) (R:=R) (k:=b-1) (w:=β) a.a i (by omega) (by omega) y z
   (ZH (ZL (ZF a.q0)))
   (eD _ (iB _).le) ?_ ?_
  ·linarith only[aW r (show 0<=nu n (b-1) by unfold nu;positivity),a.q2,YN (α:=Real) n]
  intro U u;obtain⟨g,d⟩:=jb u;change #U=b-1 at d;refine⟨?_,by simp[W,LF,d,show b-1≠b by omega,show b-1≠2 by omega,β],λ _=>r.trans a.q1⟩
  rcases cl U (jb g).1 with t|t|t
  ·have:=UH t;omega
  ·exact t
  omega
 have l3:bill W F X (T.filter λ U=>¬L U)<=16*b^3*zZ n:=by
  let α:=1-exp h;have v:0<=α:=ZH (ZL a.h0);have u:α<=8*b*zZ n:=by unfold α;linarith only[a.h1,fg h]
  refine lt (b:=∑U∈T with ¬L U,if U∈X then α else 0) (aE ?_) ?_
  ·intro U t
   obtain⟨g,d⟩:=jb t;obtain⟨f,o⟩:=jb g;have s:#U=2:=by
    rcases cl U f with j|j|j
    ·exact(o (UH j)).elim
    ·exact(d (UH j)).elim
    exact j
   unfold LD;split
   ·split<;>simp[v]
   next c=>
    obtain⟨E,e,b'⟩:=UF c;obtain⟨r,l⟩:=jc e;have j:U∈X:=(aL r (by omega)) ▸ b'
    rw[aZ j,show W U=α by simp[W,LF,s,show 2≠b by omega,α]]
    exact eT v ((bV Vh
     (po (by norm_num))).trans (by norm_num))
  rw[<-bv,qS,aD];have y':(#X:Real)<=2*b^2:=by
   have e:=(aB (α:=Real)).mpr (dK (aI A) (aI B));rw[dI,aI,aI,aP,aP] at e;unfold X aI;exact e.trans ((aa (d6 (x:=b) (Zh y)) (d6 (x:=b) (Zh z))).trans_eq (lE _).symm)
  exact(bk ((Zh (aC (show
   ((T.filter λ U=>¬L U).filter (·∈X))⊆X from λ _ m=>(jb m).2))).trans y')
   u v (by positivity)).trans_eq (by ring)
 have s:bill W F X S=bill W F X (S.filter D)+
  (bill W F X (T.filter L)+bill W F X (T.filter λ U=>¬L U)):=by
  unfold bill;rw[gi T L,gi S D]
 rw[s,UK];linarith only[l1,l2,l3,aW (fT bp (show 3<=4 by decide)) p,show 0<=(b:Real)^4*zZ n by positivity]
def UQ(W:aG n->Real)(F S:Lf n)(U V:aG n):=
 if U=V then (0:Real) else tJ W F S U V
lemma UR(W:aG n->Real)(F S:Lf n)(U V:aG n):
 UQ W F S U V=UQ W F S V U:=by simp[UQ,tJ,eq_comm,min_comm]
lemma US(a:h<=0)(p:0<=q)(b:Nat)(F S:Lf n)(U V:aG n):
 0<=UQ (LF b h q 1) F S U V:=by
 have v (U V:aG n):0<=lo (LF b h q 1) F S U V:=
  ak (ak (UM a p b U) (p0 ..)) (ak
   (ak (UM a p b V) (ZH (pd ..))) (fO ..))
 unfold UQ tJ;split
 ·exact lf
 exact N7 (v U V) (v V U)
lemma UT(a:UN n b x h q)(r:LA F U=aI U)(s:LA F V=aI V)
 (ne:U≠V)
 (l:bill (LF b h q 1) F (aI U∪aI V) ((S.erase U).erase V)<=UK n b):
 let W:=LF (n:=n) b h q 1
 (1-UK n b)*(W U*cx #U)*(W V*cx #V)*(2^d #(U∩V)-1)<=UQ W F S U V:=by
 intro W;have g (X Y:aG n) (r:LA F X=aI X) (s:LA F Y=aI Y)
  (l:bill W F (aI X∪aI Y) ((S.erase X).erase Y)<=UK n b):
  (1-UK n b)*(W X*cx #X)*(W Y*cx #Y)*(2^d #(X∩Y)-1)<=lo W F S X Y:=by
  have v:=bj ((iG l 1).trans (fy 0 _))
   (ak (ak (UM a.h0 a.q0 b X) (p0 F X))
    (ak (UM a.h0 a.q0 b Y) (ZH (pd F (aI X) Y))))
  change W X*p F X*(W Y*(p (F∪aI X) Y-p F Y))*_<=_ at v;rw[lo,bot,<-aT (W X*p F X)];apply lt _ v;rw[H0 s rfl,eo,cU Y,p,p,r,s,<-fS rfl,<-fS rfl];exact gN (by ring)
 rw[UQ,bA ne,tJ];refine N7 (g U V r s l) ?_;rw[ik _ (W U*cx #U),cU U];apply g V U s r;rwa[union_comm,erase_right_comm]
lemma UU(a:UN n b x h q)(u:#U<=b)(v:V⊆U):
 let S:=UJ b G R
 bill (LF b h q 1) (aA G) (aI U∪aI V) ((S.erase U).erase V)<=UK n b:=by
 intro S;have e:aI U∪aI V=aI U∪aI ∅:=by
  unfold aI;rw[ZP (pm v),ZP (pm (kq _))]
 rw[e];apply UP a (by simp) u (by simp) ((fV _ _).trans (fV _ _))
 intro X m h;have f:=((jg (jg m).2).1);rintro (g|g)
 ·exact f (aL g (h ▸ u))
 have:=aC g;have:=UO a.a;simp only[dY] at *;omega
lemma UV(a:UN n b x h q)(u:#U<=b)(v:V⊆U)(ne:U≠V)
 (r:LA (aA G) U=aI U)(s:LA (aA G) V=aI V):
 let W:=LF (n:=n) b h q 1
 (1-UK n b)*(W U*cx #U)*W V*(1-cx #V)<=
  UQ W (aA G) (UJ b G R) U V:=by
 intro W;apply lt _ (UT a r s ne (UU a u v));rw[ZN v];have z:cx #V*2^d #V=1:=by
  rw[cx,<-hN Hd0,XX,rpow_zero]
 exact gN (by linear_combination -(1-UK n b)*(W U*cx #U)*W V*z)
lemma UW{D C E:Lf n}{f:aG n->aG n->Real}
 (v:∀U V,0<=f U V)(s:∀U V,f U V=f V U)
 (d:Disjoint D C)(e:Disjoint (D∪C) E):
 (∑U∈D,∑V∈C,f U V)+(∑U∈C,∑V∈E,f U V)+(∑U∈C,∑V∈C,f U V)/2<=
 (∑U∈D∪C∪E,∑V∈D∪C∪E,f U V)/2:=by
 have t (X Y:Lf n):(∑U∈X,∑V∈Y,f U V)=(∑U∈Y,∑V∈X,f U V):=by
  rw[fE];exact aX rfl λ _ _=>aX rfl λ _ _=>s ..
 have g (X Y:Lf n):0<=∑U∈X,∑V∈Y,f U V:=WU λ _ _=>WU λ _ _=>v ..;simp only[kX e,kX d,aH];linarith only[t D C,t C E,g D D,g D E,g E D,g E E]
lemma UX(a:bs n b x)(s:∀U∈S,#U=c)(l:c<=b)(np:0<d n):
 let Z:=bE n (-999/1000)
 ((#S:Real)*d c)^2/d n-#S*((n.choose c:Real)*Z^3*b^2)<=
  ∑U∈S,∑V∈S,if #(U∩V)=2 then (1:Real) else 0:=by
 intro Z;let E:=aI (univ:aG n);let r:=λ e U:aG n=>if e∈aI U then (1:Real) else 0;let Y:=λ U V:aG n=>d #(U∩V);have h (U V:aG n):∑e∈E,r e U*r e V=Y U V:=by
  have eq:(E.filter λ e=>e∈aI U∧e∈aI V)=aI U∩aI V:=by
   ext e;simp only[ac,aR,Yp];exact λ h=>pm (bT _) h.1
  simp only[r,ite_mul,Wc,eL];rw[<-bv,<-bv,filter_filter,eq,Uv,qS,aD,XQ,aI,aP]
  rfl
 have g:(∑e∈E,∑U∈S,r e U)=#S*d c:=by
  rw[fE];refine Eq.trans (aX rfl (g:=λ _=>d c) ?_) (by rw[qS,aD])
  intro U u;have eq:(E.filter λ e=>e∈aI U)=aI U:=by
   ext e;simp only[ac,Yp];exact λ j=>pm (bT _) j
  unfold r;rw[<-bv,eq,qS,aD,XQ,aI,aP,s U u,d]
 have f:(∑e∈E,(∑U∈S,r e U)^2)=∑U∈S,∑V∈S,Y U V:=by
  simp only[sq,sum_mul_sum];rw[fE];refine aX rfl λ U u=>?_;rw[fE];exact aX rfl λ V _=>h U V
 have m:=sum_mul_sq_le_sq_mul_sq E (λ _=>(1:Real)) (λ e=>∑U∈S,r e U);have e:(#E:Real)=d n:=by simp[E,aI,d]
 simp only[Wc,g,one_pow,qS,aD,e,XQ,f] at m;have j:=(bW np).mpr (m.trans_eq (cY _ _));rw[WA]
 conv_rhs=>rhs;rw[<-aD,<-qS]
 rw[<-aH];refine j.trans (aE λ U u=>?_);have v:=Ux (V:=U) a (by rw[s U u];omega) l (show 3<=b by have:=UO a;omega)
 rw[kV,<-WA,<-bC];refine lt ?_ (aW v (bH (b:Real)));rw[WS];refine lt ?_ (ao (f:=λ V=>(if 3<=#(V∩U) then (1:Real) else 0)*b^2)
  (show S⊆(univ:aG n).powersetCard c from λ V m=>kc ⟨bT _,s V m⟩)
  (λ V _ _=>by split<;>positivity))
 refine aE λ V v=>?_;rw[cU V];by_cases t:3<=#(U∩V)
 ·rw[aZ t,Wc,bA (by omega),N6]
  exact d6 (Zh ((aC aN).trans ((s U u).le.trans l)))
 rw[bA t,eL];unfold Y d
 interval_cases #(U∩V)<;>norm_num[cS]
def UY(h:Real):=1-exp h
def UZ(q:Real):=1-exp (-q)
set_option maxHeartbeats 1800000 in
lemma Ta(a:UN n b x h q)(np:0<d n)(ep:UK n b<=1)(G:Lf n)(R:aG n):
 let c:=b-1;let D:=O5 b G R;let C:=O5 c G R;let S:=UJ b G R;let Y:=UZ q*cx c;let Z:=bE n (-999/1000)
 (1-UK n b)*((#D*cx b)*b*UZ q*(1-cx c)+ #C*Y*d c*UY h/2+Y^2*((#C*d c)^2/d n-#C*((n.choose c:Real)*Z^3*b^2))/2)<=
 LB (tJ (LF b h q 1) (aA G) S) S:=by
 intro c D C S Y Z;let W:=LF (n:=n) b h q 1;let F:=aA G;let f:=UQ W F S;let e:=1-UK n b;have hb:=UO a.a;have v:2<c:=by unfold c;omega
 have r:c+1=b:=Yh (by omega)
 have o (U) (u:U∈C):#U=c:=UH u;have w (U) (u:U∈C):W U=UZ q:=by simp[W,LF,o U u,show c≠b by omega,show c≠2 by omega,UZ]
 have z:=US a.h0 a.q0 b F S;have l:Disjoint D C:=Zd λ U u j=>by
  have d:#U=b:=UH u;have:=o U j;omega
 have m:Disjoint (D∪C) (aI univ):=by
  refine Zd λ U u j=>?_;have:=(jc j).2;rcases je u with d|d
  ·have:=UH d;omega
  have:=o U d;omega
 have g:(#D:Real)*(b*(e*(1*cx b)*UZ q*(1-cx c)))<=∑U∈D,∑V∈C,f U V:=by
  rw[<-aD,<-qS];refine aE λ U u=>?_;have d:#U=b:=UH u;have s:U.powersetCard c⊆C:=by
   intro V j;obtain⟨t,y⟩:=jc j;exact kb ⟨kc ⟨t.trans
    (jc (jb u).1).1,y⟩,(jb u).2.mono_left (pm t)⟩
  have j:#(U.powersetCard c)=b:=by
   rw[aP,d,<-jV (show c<=b by omega),show b-c=1 by omega,jT]
  refine lt ?_ (ao s (λ V _ _=>z U V))
  nth_rw 1[<-j]
  rw[<-aD,<-qS];refine aE λ V t=>?_;have i:=s t;have h:=o V i;have j:=UV (R:=R) a d.le (jc t).1 (by rintro rfl;omega) (UG u) (UG i)
  change e*(W U*cx #U)*W V*(1-cx #V)<=_ at j;rwa[w V i,show W U=1 by simp[W,LF,d],d,h] at j
 have k:(#C:Real)*(d c*(e*Y*UY h*(1-cx 2)))<=∑U∈C,∑V∈aI univ,f U V:=by
  rw[<-aD,<-qS];refine aE λ U u=>?_;have d1:=o U u;have s:aI U⊆aI univ:=pm (bT _);refine lt ?_ (ao s (λ V _ _=>z U V));rw[show d c=(#(aI U):Real) by simp[d1,aI,d],<-aD,<-qS]
  refine aE λ V t=>?_;obtain⟨i,y⟩:=jc t;have h':LA F V=aI V:=cj
   ((jb u).2.mono_left (pm i))
  have j:=UV (R:=R) a (by omega:#U<=b) i (by rintro rfl;omega) (UG u) h'
  change e*(W U*cx #U)*W V*(1-cx #V)<=_ at j;rw[w U u,show W V=UY h by simp[W,LF,y,show 2≠b by omega,UY],d1,y] at j
  exact j
 have t:e*Y^2*((#C*d c)^2/d n-#C*((n.choose c:Real)*Z^3*b^2))<=∑U∈C,∑V∈C,f U V:=by
  refine(bj (UX a.a o (by omega) np) (ak (ZH ep) (bH Y))).trans ?_
  simp only[XV];refine aE λ U u=>aE λ V j=>?_;by_cases i:#(U∩V)=2
  ·have l:=o U u
   have m:=o V j;have v':bill W F (aI U∪aI V) ((S.erase U).erase V)<=UK n b:=by
    refine UP a i.le (by omega) (by omega) ((fV _ _).trans (fV _ _)) ?_
    intro X _ h;rintro (s|s)<;>have:=aC s<;>omega
   have z:=UT a (UG u) (UG j) (by rintro rfl;rw[inter_self] at i;omega) v'
   change e*(W U*cx #U)*(W V*cx #V)*(2^d #(U∩V)-1)<=f U V at z;rw[w _ u,w _ j,l,m,i,show d 2=1 by norm_num[d,cS],Ws] at z
   rw[aZ i];unfold Y;linarith only[z]
  rw[bA i,ei];exact z U V
 have p:=UW (f:=f) z (UR W F S) l m;rw[show cx 2=1/2 by norm_num[cx,d,cS]] at k
 change _<=(∑U∈D∪C∪aI univ,∑V∈D∪C∪aI univ,f U V)/2;change e*_<=_;exact lt (by linarith only[g,k,t]) p
lemma Tb(a:bs n b x):
 UK n b<=1∧UK n b*(b:Real)^4<=1/10^8∧
 (n:Real)^2*bE n (-999/1000)^3*b^2<=1/10^8:=by
 have np:=g5 a;have bp:0<(b:Real):=by linarith[a.bL.1,(dN a.big).1]
 have q:=Xv Hd3;have r:=Xv (by norm_num:(0:Real)<=64)
 unfold UK zZ bE;refine⟨?_,?_,?_⟩<;>apply(fD (by positivity) (by norm_num)).mp
 ·rw[fj (by positivity) (by positivity),fj (by norm_num) (by positivity),
   hL,eX np,mY]
  push_cast;linarith only[(VN a).1,a.big,r]
 ·rw[fj (by positivity) (by positivity),fj (by positivity) (by positivity),
   fj (by norm_num) (by positivity),hL,eX np,eZ,lF,hL]
  push_cast;linarith only[(VN a).1,a.big,r,q]
 rw[fj (by positivity) (by positivity),fj (by positivity) (by positivity),
  hL,hL,hL,eX np,eZ,lF,hL]
 push_cast;linarith only[(VN a).1,a.big,q]
lemma Tc(a:bs n b x)(u:x<=996/1000)(d:Ll n b H)
 (g:Gd G (1101*b))(l:1<=k)(s:k<=b):
 (1-UK n b)*nu n k<=#(O5 k G (cC H))*cx k:=by
 let R:=cC H;let z:=zZ n;let μ:=nu n b;have p:z>=0:=z0Z _;have bp:(1:Real)<=b:=by exact_mod_cast (show 1<=b by omega)
 have np:=g5 a;have cb:(k:Real)<=b:=Zh s;obtain⟨_,o,v,_⟩:=Vj a u;change 1<=μ*z at o;change μ<=n*z at v;have t:(n:Real)-#R<=2*b*n*z:=by
  have y:#(fz H)<=n:=by simpa using gA (fz H)
  unfold R cC;rw[dV (bT _),bB,gX y];linarith only[ZS d (Subset.refl H),aW d.1 (YN b),bj v (YN b)]
 have j:3*b^2*z+z<=UK n b:=by
  unfold UK;linarith only[aW (fT bp (show 2<=4 by decide)) p,aW (po bp (n:=4)) p,p]
 have m:3*b*z<=1:=by
  linarith only[j,(Tb a).1,p,aW (fT bp (show 1<=2 by decide)) p]
 have r:(1-3*b^2*z)*nu n k<=nu #R k:=by
  refine lt (aW ?_ (show 0<=nu n k by unfold nu;positivity))
   (ratioNu (a:=1-3*b*z) (ZH m) ?_)
  ·have f:=XZ (show -2<=-(3*b*z) by linarith) k
   rw[Wz 1 (3*b*z)];linarith only[f,aW cb (show 0<=(b:Real)*z by positivity)]
  have h:1<=n*z:=by
   have w:μ<=n:=by
    rw[show μ=bE n x from a.mean,bE];simpa using jv (show(1:Real)<=n by linarith[(bw a).1]) (show x<=1 by linarith)
   exact o.trans (aW w p)
  linarith only[t,bj h (YN b),cb]
 let T:=R.powersetCard k;let C:=O5 k G R;have f:T\C⊆d8 G univ k (cS 1 2+1):=by
  intro U i;obtain⟨y,j⟩:=ja i;have l:¬Disjoint (aI U) (aA G):=λ d=>j (kb ⟨y,d⟩);obtain⟨E,m,n⟩:=ZA l;exact kb ⟨kc ⟨bT _,(jc y).2⟩,
   by simpa using Zf (show(aI U∩aA G).Nonempty from⟨_,kd ⟨m,n⟩⟩)⟩
 have e:=(Zh (aC f)).trans (VO a g s lf l);rw[dV (show C⊆T from aJ _ _),gX
  (aC (show C⊆T from aJ _ _)),jO] at e
 have y:bE n (-99998/100000)<=z:=
  jv (by linarith[(bw a).1]) (by norm_num)
 have o:=(aW (e.trans (bj y (YN _))) (cE k).le);have l:(#T:Real)*cx k=nu #R k:=by rw[show T=R.powersetCard k from rfl,aP];rfl
 rw[nI,l,ik] at o;change nu #R k-#C*cx k<=nu n k*z at o;change _<=#C*cx k;linarith only[r,o,aW j (show 0<=nu n k by unfold nu;positivity)]
lemma Td{v e:Real}(r:0<=v)(l:v<=e):
 (1-e)*v<=1-exp (-v):=by
 have a:=aW (fg v) (iB (-v)).le;rw[<-lB,Yk,nL] at a;linarith only[a,aW (fg (-v)) r,aW l r]
set_option maxHeartbeats 2200000 in
lemma Te{D C m:Real}(a:UN n b x h q)(d0:0<=D)(c0:0<=C)
 (np:0<d n)(hp:-h*n<=8*b)(qm:q*nu n b<=4*b^2)
 (mp:0<=m)(mn:m<=n)(mq:m<=q*nu n (b-1))
 (d1:(1-UK n b)*nu n b<=D*cx b)
 (c1:(1-UK n b)*nu n (b-1)<=C*cx (b-1))(c2:C<=n.choose (b-1)):
 let c:=b-1;let Y:=UZ q*cx c;let Z:=bE n (-999/1000)
 Vv (d n) m (d c) (b*nu n b) h q 1-1/1000<=
 (1-UK n b)*((D*cx b)*b*UZ q*(1-cx c)+
  C*Y*d c*UY h/2+Y^2*((C*d c)^2/d n-C*((n.choose c:Real)*Z^3*b^2))/2):=by
 intro c Y Z;let e:=1-UK n b;let μ:=nu n b;let X:=q*(b*μ);let U:=-h*m*d c/2;let V:=(m*d c)^2/(2*d n);have bp:(1:Real)<=b:=by linarith[a.a.bL.1,(dN a.a.big).1]
 have z:=z0Z n;obtain⟨p,l,t⟩:=Tb a.a;have ep:0<=e:=ZH p;have eu:e<=1:=eD _ (by unfold UK;positivity)
 have nn:=(bw a.a).1;have n0:0<(n:Real):=by linarith
 have h₀:0<=-h:=ZD a.h0;have q₀:=a.q0;have r:0<=d c:=YN _;have s:d c<=(b:Real)^2:=d6 (Zh (cJ _ _));have hl:e*(-h)<=UY h:=by
  have j:-h<=UK n b:=by
   unfold UK;linarith only[a.h1,aW (fT bp (show 1<=4 by decide)) z,show 0<=(b:Real)^4*zZ n by positivity]
  simpa[UY,e] using Td h₀ j
 have ql:e*q<=UZ q:=by
  refine Td q₀ ?_;unfold UK;linarith only[a.q1,aW (fT bp (show 2<=4 by decide)) z,show 0<=(b:Real)^4*zZ n by positivity]
 have cb:=cE c;have c3:e<=1-cx c:=by
  suffices cx c<=UK n b from iG this _;have j:cx c<=1/n:=by
   rw[dC n0];linarith only[(Ul a.a).2,aW (po bp (n:=2))
    (ak n0.le cb.le)]
  refine j.trans (lt ?_ (show zZ n<=UK n b by
   unfold UK;linarith only[z,aW (po bp (n:=4)) z]))
  unfold zZ bE;rw[eZ,<-rpow_neg_one];exact jv (by linarith) (by norm_num)
 have o:0<=μ:=by unfold μ nu;positivity
 have g0:0<=UZ q:=(ak ep q₀).trans ql;have k:e^2*m<=C*Y:=by
  unfold Y;linarith only[bk ql c1 (show 0<=(1-UK n b)*nu n c by
   exact ak ep (by unfold nu;positivity)) g0,bj mq (bH e)]
 have j1:e^4*X<=e*(D*cx b*b*UZ q*(1-cx c)):=by
  have f:=bk (bk (aW d1 (YN b)) ql (ak ep q₀)
   (ak (ak d0 (cE b).le) (YN b))) c3 ep
    (ak (ak (ak d0 (cE b).le) (YN b)) g0)
  unfold X μ;linarith only[bj f ep]
 have j2:e^4*U<=e*(C*Y*d c*UY h/2):=by
  have f:=bk (aW k r) hl (ak ep h₀)
   (ak ((ak (bH _) mp).trans k) r)
  unfold U;linarith only[bj f ep]
 have j3:e^5*V<=e*(Y^2*((C*d c)^2/d n)/2):=by
  unfold V;field_simp;linarith only[bj (kI (by positivity) k 2) (show 0<=e*d c^2 by positivity)]
 have y2:(n.choose c:Real)*Y<=2*n:=by
  have qb:UZ q<=q:=by unfold UZ;linarith only[fg (-q)]
  rw[show(n.choose c:Real)*Y=UZ q*nu n c by unfold Y;rw[show nu n c=(n.choose c:Real)*cx c from rfl];ring]
  exact(aW qb (by unfold nu;positivity)).trans a.q2
 have y0:0<=Y:=ak g0 cb.le;have y1:C*Y<=2*n:=(aW c2 y0).trans y2;have j4:e*(Y^2*(C*((n.choose c:Real)*Z^3*b^2))/2)<=2/10^8:=by
  have z:0<=Z:=by unfold Z bE;positivity
  have u:=bk y1 y2 (by positivity) (by positivity)
  refine lt (dQ (by positivity) eu) ?_
  have y:=aW u (show 0<=Z^3*(b:Real)^2 by positivity)
  linear_combination y/2+2*t
 have nn':(n:Real)^2<=4*d n:=by rw[d,cG];nlinarith
 have X1:X<=4*(b:Real)^4:=by
  unfold X μ;linarith only[bj qm (YN b),fT bp (show 3<=4 by decide)]
 have U1:U<=4*(b:Real)^4:=by
  unfold U;linarith only[bk ((bj mn h₀).trans hp) s r (by positivity),
   fT bp (show 3<=4 by decide)]
 have V1:V<=2*(b:Real)^4:=by
  unfold V;rw[bW (by positivity)]
  linarith only[kI (ak mp r) (bk mn s r n0.le) 2,
   aW nn' (show 0<=(b:Real)^4 by positivity)]
 have ee (k:Nat):1-(k:Real)*UK n b<=e^k:=by
  unfold e;rw[Wz 1 (UK n b)];simpa only[mH,Wz] using XZ (by linarith:-2<=-UK n b) k
 have v4:=ee 4;have v5:=ee 5;push_cast at v4 v5;have g:0<=UK n b:=by unfold UK;positivity
 have xx:X+U+V-1/1000<=e^4*X+e^4*U+e^5*V-2/10^8:=by
  linarith only[aW v4 (show 0<=X by unfold X;positivity),
   aW v4 (show 0<=U by unfold U;positivity),aW v5 (show 0<=V by unfold V;positivity),
   bj X1 g,bj U1 g,bj V1 g,l]
 have e1:Vv (d n) m (d c) (b*nu n b) h q 1=X+U+V:=by unfold Vv X U V μ;ring
 rw[e1];linarith only[xx,j1,j2,j3,j4]
variable {r:fB}
lemma Tf(hb:5<=b)(H P:Lf n):UJ b (H∪P) (cC H)⊆all b H:=by
 unfold UJ all;rw[Vc (gY b H)];refine Ve (mN (λ U u=>dG _ ?_)
  (λ _ u=>cF _ (jb u).1)) Subset.rfl
 have v:=UH u;refine ka ⟨kc ⟨bT _,v⟩,λ t=>?_⟩;obtain⟨e,j⟩:=Ze (show 0<#(aI U) by
  rw[aI,aP,v];exact fF (by omega))
 exact Zc (jb u).2 j (Zb ⟨U,dG _ t,j⟩)
set_option maxHeartbeats 2400000 in
lemma zX(a:bs n b x)(u:x<=996/1000)(l:mI b k H j r)
 {i:gS n}(m0:i∈(Lu b k H j r).C):
 let c:=b-1;let m:=(r c:Real);let V:=nu #(cC H) c;let f:=dD c r;let q:=m/V;let h:=2*(q*V*d c-f)/d n;let F:=aA (H∪i.2)
 UN n b x h q∧-h*n<=8*b∧ev i.2∧
 ∃S⊆all b H,Vv (d n) m (d c) (b*nu n b) h q 1-1/1000<=
  LB (tJ (LF b h q 1) F S) S:=by
 intro c m V f q h F;let R:=cC H;let G:=H∪i.2;let μ:=nu n b;let z:=zZ n;have hb:=UO a;have cc:1<=c:=by unfold c;omega
 have cb:c<=b:=cJ _ _;change i∈lZ (Lr H j) (k-j) c r (gR H) at m0;obtain⟨ma,sh,ad⟩:=(jb m0).2;simp only[dF,kJ,ac] at sh;obtain⟨⟨_,g,_,_,sz⟩,_⟩:=sh;have reg:=l.2.2.1.1;have gd:=VG reg g (λ U t=>((sz U t).2).trans cb);obtain⟨_,z2,_,_,z5⟩:=Vj a u;obtain⟨_,_,_,v,o⟩:=Vk a u l ma;change 1<=μ*z at z2;obtain⟨m1,_,_,f1⟩:=fR l.2.2.2.2.2.2.1 cc;have M1:((n-b*j:Nat):Real)<=n:=Zh (cJ _ _);have m2:m<=n:=m1.trans M1;have m0:0<=m:=YN _;have f2:f<=(n:Real)*b:=f1.trans (bk M1 (Zh cb) (YN _) (YN _));have q0:0<=q:=YU m0 v.le;have eq:q*V=m:=bI _ v.ne';have np:=g5 a;have q1:q*μ<=4*b^2:=by
  apply gs _ np;linarith only[bj z5 q0,bj o (show 0<=q*b^2 by positivity),
   bj (eq.le.trans m2) (bH (b:Real))]
 have zp:0<=z:=z0Z _;have q2:q<=4*b^2*z:=by linarith only[bj z2 q0,aW q1 zp]
 have j1:q*nu n c<=2*n:=by linarith only[bj o q0,eq,m2]
 have j2:m<=q*nu n c:=eq.ge.trans (bj (aW
  (Zh (cH c (show #R<=n by simpa using gA R)))
   (by positivity)) q0)
 have dn:(n:Real)^2<=4*d n:=by rw[d,cG];nlinarith[(bw a).1]
 have nd:0<d n:=by nlinarith
 have h0:h<=0:=(oF cc r v.le (Or.inl rfl) n).1;have h1:-h*n<=8*b:=by
  have e:-h*d n<=2*f:=by
   unfold h;rw[jP,bI _ nd.ne'];linarith only[eq,show 0<=q*V*d c by exact ak (ak q0 v.le) (YN _)]
  apply eG _ np;linarith only[e,f2,bj dn (ZD h0)]
 have h2:-h<=8*b*z:=by
  have zz:1<=z*n:=by
   unfold z zZ bE;rw[<-Wo np.ne'];exact He5 (by linarith[(bw a).1]) (by norm_num)
  apply eG _ np;linarith only[h1,bj zz (YN b)]
 have t:UN n b x h q:=⟨a,u,q0,q2,j1,h0,h2⟩;refine⟨t,h1,g,UJ b G R,Tf hb H i.2,lt ?_ (Ta t nd (Tb a).1 G R)⟩;refine Te t (YN _) (YN _) nd h1 q1 m0 m2 j2
  (Tc a u reg gd (by omega) lf) (Tc a u reg gd cc cb) ?_
 have s:O5 c G R⊆(univ:aG n).powersetCard c:=
  (aJ _ _).trans (pm (bT _))
 simpa[aP] using (aB (α:=Real)).mpr (aC s)
def Tg(W:aG n->Real)(F:Lf n)(U:aG n):=W U*p F U
def Th(W:aG n->Real)(F:Lf n)(U V:aG n):=
 Tg W F U*W V*(p (F∪aI U) V-p F V)
def Ti(W:aG n->Real)(F:Lf n)(U V:aG n):=
 if LA (F∪aI U) V=LA F V then 0 else Tg W F V
lemma Tj(F:Lf n)(U V:aG n):
 p F U*p (F∪aI U) V=cI (LA F U∪LA F V):=by
 have k:LA F U∪LA F V=LA F U∪LA (F∪aI U) V:=by ext;simp[LA];tauto
 have l:Disjoint (LA F U) (LA (F∪aI U) V):=by
  apply Zd;exact λ _ m t=>(ja t).2 (cF _ (ja m).1)
 rw[k,p,p,cI,cI,cI,Lw,Lw,Lw,cQ l,cr];ring
lemma Tk(W:aG n->Real)(F:Lf n)(U V:aG n):
 Th W F U V=Th W F V U:=by
 have k:=Tj F V U;rw[union_comm (LA F V)] at k;unfold Th Tg
 linear_combination W U*W V*(Tj F U V-k)
lemma Tl(p₀:0<=W V):
 0<=Ti W F U V∧Ti W F U V<=W V*(p (F∪aI U) V-p F V):=by
 unfold Ti Tg;split
 ·exact⟨lf,ak p₀ (ZH (pd ..))⟩
 next k=>
  refine⟨ak p₀ (p0 ..),bj ?_ p₀⟩;have s:LA (F∪aI U) V⊆LA F V:=dk Subset.rfl fK;have h:#(LA (F∪aI U) V)+1<=#(LA F V):=
   card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨s,k⟩)
  have g:=bV (by positivity) (fT Hd2 h)
  rw[iK,<-div_div] at g;unfold p cI Lw;linarith only[g]
def Tm(W:aG n->Real)(F S:Lf n)(U V:aG n):=
 Tg W F U*Ti W F U V*bill W F (aI U) S
lemma Tn(g:ok W S)(u:U∈S)(v:V∈S):
 0<=Tm W F S U V:=ak
  (ak (ak (g _ u).1 (p0 ..)) (Tl (g _ v).1).1)
  (WU λ _ i=>UE _ _ _ (g _ i).1)
lemma To(v:LA (F∪aI U) V≠LA F V):
 ∃E∈aI U,E∈aI V∧E∉F:=by
 by_contra! a;apply v;ext E;simp only[LA,ag,bF];specialize a E;tauto
lemma Tp(g:LA (F∪aI U) V=LA F V):
 LA (F∪aI V) U=LA F U:=by
 by_contra k;obtain⟨E,i,j,l⟩:=To k;have m:E∈LA (F∪aI U) V:=g.symm ▸ (show E∈LA F V from ka ⟨i,l⟩);exact(ja m).2 (cF _ j)
lemma Tq{δ:Real}(g:ok W S)(u:U∈S)(v:V∈S)(r:LA F U≠∅->Tg W F U<=δ)(d:δ<1):
 (1-δ)*hi W F S U V<=Th W F U V+Tm W F S V U:=by
 have k:0<=Th W F U V:=ak
  (ak (ak (g _ u).1 (p0 ..)) (g _ v).1) (ZH (pd ..))
 by_cases i:LA F U=∅
 ·have h:aI U⊆F:=Zw i
  rw[hi,top,ZP h,aZ rfl,ei,Vg,ei];exact dX k (Tn g v u)
 specialize r i;have t:0<1-Tg W F U:=by linarith
 have j:hi W F S U V=(Th W F U V+Tm W F S V U)/(1-Tg W F U):=by
  unfold hi top Th Tm Ti Tg;by_cases h:LA (F∪aI U) V=LA F V
  ·rw[aZ h,aZ (Tp h)];simp[p,h]
  rw[bA h,bA (mt Tp h)];ring
 rw[j,<-hJ,bW t,cY];exact bj (iG r _) (dX k (Tn g v u))
set_option maxHeartbeats 2400000 in
lemma Tr{δ ρ:Real}(g:ok W S)(d:δ<1)(r:0<=ρ)
 (l:∀U∈S,LA F U≠∅->Tg W F U<=δ)
 (v:∀U∈S,(∑V∈S.erase U,Ti W F U V)<=ρ):
 (1-δ)*LB (up W F S) S<=
 (1+4*ρ)*LB (Th W F) S+ρ*(∑U∈S,Tg W F U*W U):=by
 let X:=Tm W F S;let A:=Th W F;let B:=λ U V=>if U=V then (0:Real) else X U V;have f (U:aG n) (u:U∈S):
  (∑V∈S,B U V)<=ρ*(Tg W F U*W U+2*(∑V∈S,if U=V then 0 else A U V)):=by
  let M:=Tg W F U;let J:=bill W F (aI U) S;have m:0<=M:=ak (g _ u).1 (p0 ..);have j:0<=J:=WU λ _ i=>UE _ _ _ (g _ i).1;have y:M*J<=M*W U+2*(∑V∈S.erase U,A U V):=by
   unfold J bill;rw[<-Yn _ _ u,eV,XV,XV];refine aa (bj ?_ m) (aE ?_)
   ·unfold LD
    split
    ·exact(g _ u).1
    exact eT (g _ u).1 ((bV Vh
     (po (by norm_num))).trans (by norm_num))
   intro V i;have t:0<=W V:=(g _ (jg i).2).1;have a:=bj (Tl (U:=U) (F:=F) t).2 m;unfold LD;split
   ·rw[ei]
    exact ak (by norm_num) (ak (ak m t) (ZH (pd ..)))
   next h=>
    rw[Ti,bA h,Tg] at a;change _<=2*(M*W V*_);linarith only[a]
  have e:(∑V∈S,B U V)=M*(∑V∈S.erase U,Ti W F U V)*J:=by
   rw[<-Yn _ _ u,show B U U=0 by simp[B],ir,XV,WS]
   exact aX rfl λ V i=>bA (jg i).1.symm
  have h:(∑V∈S,if U=V then 0 else A U V)=∑V∈S.erase U,A U V:=by
   rw[<-Yn _ _ u,aZ rfl,ir];exact aX rfl λ V i=>bA (jg i).1.symm
  rw[e,h,cY M,aT];exact bk (v U u) y (ak m j) r
 have y:=(aE f);simp only[<-XV,aH] at y;have z:(∑U∈S,∑V∈S,(1-δ)*(if U=V then 0 else up W F S U V))<=
  ∑U∈S,∑V∈S,((if U=V then 0 else A U V)+B U V+B V U):=by
  refine aE λ U u=>aE λ V v=>?_;by_cases h:U=V
  ·simp[h,B]
  simp only[B,bA h,bA (Ne.symm h),up,mul_max_of_nonneg _ _ (ZH d.le)];apply max_le
  ·rw[add_right_comm]
   exact(Tq g u v (l U u) d).trans (bJ (Tn g u v))
  unfold A;rw[Tk W F U V];exact(Tq g v u (l V v) d).trans (bJ (Tn g v u))
 simp only[<-XV,aH] at z;have j:(∑U∈S,∑V∈S,B V U)=∑U∈S,∑V∈S,B U V:=fE;unfold LB;change _<=(1+4*ρ)*((∑U∈S,∑V∈S,if U=V then 0 else A U V)/2)+_
 linear_combination z/2+y+j/2
lemma Ts[Nonempty (Fin n)](d:ev P)(u:#U<=b)(hb:5<=b):
 let F:=aA (H∪P);let A:=(Ub b H P).filter λ V=>LA (F∪aI U) V≠LA F V
 A.card<=b*b:=by
 intro F A;have g V (v:V∈A):∃x∈U,∃y∈U,∃T∈P,x∈T∧V=insert y T:=by
  obtain⟨s,m⟩:=jb v;obtain⟨T,t,e⟩:=Za s;obtain⟨q,h⟩:=jb (jb t).1;obtain⟨a,r⟩:=jb e;have z:#V=b:=(jc a).2;obtain⟨E,i,j,l⟩:=To m;obtain⟨f,o⟩:=jc i;have w:¬E⊆T:=λ g=>l (Zb ⟨T,cF _ q,kc ⟨g,o⟩⟩);obtain⟨y,p,n⟩:=not_subset.mp w;have a:E⊆V:=(jc j).1;have c:V=insert y T:=(aL (iH (a p) r) (by
   rw[dR n];omega)).symm
  have g:¬Disjoint E T:=by
   intro j;have e:=aC (mN a r);rw[cQ j] at e;omega
  obtain⟨x,e,t⟩:=ZA g;exact⟨x,f e,y,f p,T,q,t,c⟩
 choose! x hx y hy T ht m z using g
 refine lt (b:=#(U×ˢU)) ?_ (by rw[iT];exact ig u u)
 apply lI (λ V=>(x V,y V))
 ·exact λ V h=>Zp ⟨hx V h,hy V h⟩
 intro V v L l e;obtain⟨a,c⟩:=Prod.mk.inj e;have r:T V=T L:=by
  by_contra j;exact Zc (d (ht V v) (ht L l) j) (m V v) (a.symm ▸ m L l)
 rw[z V v,z L l,c,r]
lemma Tt(a:bs n b x)(s:#U<=b)(l:k<=b)
 (p0:0<=w)(g:∀V∈S,#V=k∧W V*p F V<=w*cx k):
 (∑V∈S,Ti W F U V)<=w*nu n k*bE n (-999/1000)^2:=by
 have o:=Ux (V:=U) a (by omega) l (bw a).2.1
 have c:=cE k;refine lt ?_ ((aW o (ak p0 c.le)).trans_eq ?_)
 ·rw[WS]
  refine lt ?_ (ao
   (show S⊆(univ:aG n).powersetCard k from λ V v=>kc ⟨bT _,(g V v).1⟩)
   (λ V _ _=>by split<;>positivity))
  refine aE λ V v=>?_;unfold Ti;split
  ·split<;>positivity
  next h=>
   obtain⟨E,e,j,_⟩:=To h;have r:2<=#(V∩U):=by
    rw[<-(jc e).2];exact aC (WH (jc j).1 (jc e).1)
   rw[aZ r,Wc];exact(g V v).2
 unfold nu cx;ring
lemma Tu{f:aG n->Real}{A D:Lf n}{l r:Real}(p:∀U,0<=f U)
 (u:(∑U∈A,f U)<=l)(v:(∑U∈D,f U)<=r):
 (∑U∈A∪D,f U)<=l+r:=by
 have h:A∪D=A\D∪D:=by ext;simp
 rw[h,kX (by exact Zd λ _ i j=>(ja i).2 j)]
 exact aa ((ao ss (λ _ _ _=>p _)).trans u) v
set_option maxHeartbeats 1600000 in
lemma Tv(a:bs n b x)(u:x<=996/1000)(dj:ev P)
 {α β:Real}(p0:∀V,0<=W V)(an:0<=α)(bn:0<=β)
 (al:α*n<=16*b)(bl:β*nu n (b-1)<=4*n)
 (y:∀V:aG n,#V=b->W V=1)
 (z:∀V:aG n,#V=b-1->W V=β)
 (j:∀V:aG n,#V=2->W V=α)(s:#U<=b):
 let F:=aA (H∪P)
 (∑V∈Ut b H P∪aI univ,Ti W F U V)<=Ln n b:=by
 intro F;have hb:=UO a;have np:=g5 a;have bp:(1:Real)<=b:=by exact_mod_cast (show 1<=b by omega)
 have b0:0<(b:Real):=by linarith
 have:Nonempty (Fin n):=⟨⟨0,Zi np⟩⟩;let X:=Ti W F U;let Z:=bE n (-999/1000);have o V:0<=X V:=(Tl (p0 V)).1;have f:(∑V∈O5 b (H∪P) univ,X V)<=1*nu n b*Z^2:=by
  refine Tt a s lf zo ?_;intro V v;have h:=UH v;exact⟨h,by rw[y _ h,p,UG v,<-fS h]⟩
 have g:(∑V∈Ub b H P,X V)<=(b:Real)^2*(1/Lw (b-1)):=by
  let A:=(Ub b H P).filter λ V=>LA (F∪aI U) V≠LA F V;have e:(∑V∈Ub b H P,X V)=∑_∈A,1/Lw (b-1):=by
   unfold A;rw[bv];refine aX rfl λ V v=>?_;obtain⟨T,t,h⟩:=Za v;have l:#V=b:=(jc (jb h).1).2;unfold X Ti Tg;rw[y _ l,(Uc (by omega) dj t h).2.2,Wc]
   by_cases o:LA (F∪aI U) V=LA F V<;>simp[o]
  rw[e,qS,aD,sq];exact aW (by exact_mod_cast Ts (H:=H) dj s hb) (by unfold Lw;positivity)
 have k:(∑V∈Uo b H P,X V)<=(2*β)*nu n (b-1)*Z^2:=by
  refine Tt a s (cJ _ _) (by positivity) ?_
  intro V v;obtain⟨l,m⟩:=jb v;obtain⟨r,h⟩:=jc (ja l).1;refine⟨h,?_⟩;rw[z _ h,Uk r,VK P h];have t: (2:Real)^hit P V<=2:=(jv (by norm_num) m).trans_eq (Ws _)
  linarith only[bj t (ak bn (cE (b-1)).le)]
 have l:(∑V∈VZ b H P,X V)<=0:=by
  refine WV λ V v=>?_;have h:V∈P:=(jb (jb v).1).1;have t:aI V⊆F:=gQ aI (cF _ h);have e:LA (F∪aI U) V=LA F V:=by
   rw[LA,LA,Zx t,
    Zx (t.trans fK)]
  exact(aZ e).le
 have t:(∑V∈aI (univ:aG n),X V)<=2*α*nu n 2*Z^2:=by
  refine Tt a s (by omega) (by positivity) ?_
  intro V v;have h:#V=2:=(jc v).2;refine⟨h,?_⟩;rw[j _ h,show cx 2=1/2 by norm_num[cx,d,cS]]
  have v:p F V<=1:=by
   unfold p cI Lw;exact(bV Vh (po (by norm_num))).trans (by norm_num)
  linarith only[bj v an]
 refine(Tu o (Tu o (Tu o f g) (Tu o k l)) t).trans ?_;have y1:nu n b<=n:=by
  rw[a.mean,bE];simpa using jv (show(1:Real)<=n by linarith[(bw a).1]) (show x<=1 by linarith)
 have y2:2*α*nu n 2<=16*b*n:=by
  have w:nu n 2=d n*(1/2):=by norm_num[nu,d,cS]
  rw[w];linarith only[bj (d6 (m:=n) (x:=n) lf) an,aW al np.le]
 have e:50*(b:Real)*n*Z^2<=Ln n b:=by
  unfold Z Ln bE;apply(fD (by positivity) (by positivity)).mp
  rw[fj (by positivity) (by positivity),fj (by positivity) np.ne',
   fj (by norm_num) b0.ne',hL,eX np,fj b0.ne' (by positivity),eX np]
  push_cast;linarith only[a.big,Xv (by norm_num:(0:Real)<=50)]
 have w:2*(b:Real)^2*(1/Lw (b-1))<=Ln n b:=by
  have l:2*(b:Real)^2<=n:=by
   apply(fD (by positivity) np).mp
   rw[fj (by norm_num) (by positivity),hL];push_cast
   linarith only[(VN a).1,a.big,hI]
  linarith only[aW l (show 0<=1/Lw (b-1) by unfold Lw;positivity),(Ue a u).2.1]
 have z:=bH Z;linarith only[aW y1 z,aW bl z,aW y2 z,
  aW bp (ak np.le z),ak np.le z,e,w]
def JD:=Reg λ n b x=>∀k (H:Lf n),kU n k->(dE b H).Nonempty ->
 (x<=996/1000->∀j r,mI b k H j r->∀i∈(Lu b k H j r).C,d5 b H i.2->
 let c:=b-1
 let m:=(r c:Real)
 let V:=nu #(cC H) c
 let q:=m/V
 let h:=2*(q*V*d c-dD c r)/d n
 let t:=1+10/bE n (249/1000)
 let W:=LF (n:=n) b h q t
 let F:=aA (H∪i.2)
 let S:=Ut b H i.2∪aI univ
 let ρ:=Ln n b
 (1+4*ρ)*LB (Th W F) S+ρ*(∑U∈S,Tg W F U*W U)<=
 (1-ρ)*(Vv (d n) m (d c) (b*nu n b) h q t+1/1000))
set_option maxHeartbeats 2400000 in
lemma H1(o:JD):ox:=by
 filter_upwards[o,JT] with n g f;intro b x a k H K L u j r l i m0 v;obtain⟨z,dg,s,y⟩:=f b x a k H u j r l i m0;obtain⟨e,w,dp,t0⟩:=zX a u l m0
 refine⟨z,dg,t0,Ut b H i.2,s,y,?_⟩;let c:=b-1;let m:=(r c:Real);let V:=nu #(cC H) c;let q:=m/V;let h:=2*(q*V*d c-dD c r)/d n;let t:=1+10/bE n (249/1000);let W:=LF (n:=n) b h q t;let F:=aA (H∪i.2);let S:=Ut b H i.2∪aI univ;let ρ:=Ln n b;have hb:=UO a;have hq:0<=q:=e.q0;have hh:h<=0:=e.h0;have ma:i.1∈Lr H j:=(jb
  (show i∈lZ (Lr H j) (k-j) c r (gR H) from m0)).2.1
 obtain⟨_,_,_,_,o1,o2,_⟩:=Vm a u l ma;obtain⟨p,t1,_⟩:=Vx o1 o2;change 0<=t at p;change t<=2 at t1;have s1:S⊆all b H:=(VA (by omega) s).2
 have ok':ok W S:=λ U j=>(wh hh hq p v (by omega)).1 _ (s1 j)
 let α:=1-exp (t*h);let β:=1-exp (-(t*q));have an:0<=α:=ZH (ZL (XP p hh));have bn:0<=β:=ZH (ZL (ZF (ak p hq)));have al:α*n<=16*b:=by
  have k:α<=2*(-h):=by unfold α;linarith only[fg (t*h),aW t1 (ZD hh)]
  linarith only[aW k (YN n),w]
 have bl:β*nu n (b-1)<=4*n:=by
  have k:β<=2*q:=by unfold β;linarith only[fg (-(t*q)),aW t1 hq]
  linarith only[aW k (show 0<=nu n (b-1) by unfold nu;positivity),e.q2]
 have sum U (j:U∈S):(∑V∈S,Ti W F U V)<=ρ:=by
  refine Tv a u dp (α:=α) (β:=β) ?_ an bn al bl ?_ ?_ ?_ ?_
  ·intro V
   unfold W LF;split_ifs
   ·exact zo
   ·exact an
   exact bn
  ·intro V hv;simp[W,LF,hv]
  ·intro V hv;simp[W,LF,hv,show b-1≠b by omega,show b-1≠2 by omega,β]
  ·intro V hv;simp[W,LF,hv,show 2≠b by omega,α]
  rcases je (s1 j) with o|o
  ·rcases je o with r|r
   ·exact(jc (ja r).1).2.le
   have:=(jc r).2;omega
  exact(jc o).2.le.trans (cJ _ _)
 have l1:ρ<1:=by linarith only[(p7 a u).2]
 have p1 U V (j:V∈S):0<=Ti W F U V:=(Tl (ok' V j).1).1;apply gs _ (ZJ l1);refine lt (Tr (F:=F) ok' l1 (show 0<=ρ by unfold ρ Ln bE;positivity) ?_ ?_)
  (g b x a k H K L u j r l i m0 v)
 ·intro U j he
  have z:LA (F∪aI U) U=∅:=Zx gP;have v:=gD (f:=Ti W F U) (p1 U) j;rw[Ti,z,bA (Ne.symm he)] at v;exact v.trans (sum U j)
 exact λ U j=>(ao (fV U S) (λ V t _=>p1 U V t)).trans (sum U j)
lemma Tw{y:Real}(a:bs n b x)(v:#A<=b)(l:k<=b)(r:b<=k+1)
 (p0:0<=w)(m:w*nu n k<=4*n)
 (o:-997/1000<=y∨-199/100<=y∧∀U∈S,3<=#(U∩A))
 (g:∀U∈S,#U=k∧2<=#(U∩A)∧¬U⊆A∧#(aI U∩F)<=1):
 (∑U∈S,w*p (F∪aI A) U)<=
 2*(((b:Real)+1)*bE n y+((b:Real)+1)*(b*(w*bE n (-997/1000)))):=by
 let D:=λ U:aG n=>5*#(U∩A)<=4*k;refine lt (b:=2*∑U∈S,w*p (aI A∪aI ∅) U) ?_ (bj ?_ (by norm_num))
 ·rw[XV]
  refine aE λ U u=>?_;rw[show aI (∅:aG n)=∅ by simp[aI],Vb,dZ]
  apply bj _ p0;have t:LA (F∪aI A) U=LA (aI A) U\F:=by ext;simp[LA];tauto
  have h:=(aC (eR
   (show LA (aI A) U⊆aI U from ss) (Subset.refl F))).trans (g U u).2.2.2
  have j:=bO (LA (aI A) U) F;have z:#(LA (aI A) U)<=#(LA (F∪aI A) U)+1:=by rw[t];omega
  have f:=bV (by positivity) (fT Hd2 z)
  rw[iK,<-div_div] at f;unfold p cI Lw;linarith only[f]
 rw[<-gi S D];refine aa (UA a (by simp) l v (by simp) p0 m ?_ ?_)
  (UD a (by simp) l r v p0 lf ?_)
 ·exact o.imp_right λ h=>⟨h.1,λ U u=>by simpa using h.2 U (jb u).1⟩
 ·intro U u
  obtain⟨s,j⟩:=jb u;simpa using And.intro (g U s).1 (And.intro (g U s).2.1 j)
 intro U u;obtain⟨s,j⟩:=jb u;exact⟨(g U s).1,jI j,λ h=>((g U s).2.2.1 h).elim⟩
end
end ThinCalc
end
end OMA.S_erdos_1156.PlantCalc
end

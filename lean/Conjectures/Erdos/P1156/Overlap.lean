import Conjectures.Erdos.P1156.Location

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace P1156NamesOverlap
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
end P1156NamesOverlap

section
open OMA.S_erdos_1156 renaming Fam->Mo
open Finset renaming mem_filter->ac,mem_sdiff->ag,mem_powersetCard->ah,sum_le_sum_of_subset_of_nonneg->ao,card_le_card->aC,sum_le_sum->aE,sum_add_distrib->aH,filter_subset->aJ,eq_of_subset_of_card_le->aL,inter_subset_left->aN,sdiff_subset->aO,card_powersetCard->aP,disjoint_iff_inter_eq_empty->aQ,mem_inter->aR,sum_congr->aX,disjoint_left->bg,sum_filter->bv,card_fin->bB,sum_sub_distrib->bC,powersetCard_mono->bD,mem_union->bF,mem_image->bG,mem_biUnion->bN,card_sdiff_add_card_inter->bO,subset_univ->bT,union_biUnion->bX,sdiff_eq_self_of_disjoint->cj,card_union_add_card_inter->cA,not_disjoint_iff->cD,mem_union_right->cF,inter_subset_right->cO,card_union_of_disjoint->cQ,inter_comm->cU,card_pos->cZ,sdiff_subset_sdiff->dk,mem_union_left->dG,induction_on->dH,singleton_subset_iff->dJ,card_union_le->dK,ext_iff->dO,card_insert_of_notMem->dR,sum_subset->dT,card_sdiff_of_subset->dV,card_empty->dY,mem_singleton->eg,card_biUnion_le->ek,card_erase_of_mem->eB,sdiff_eq_empty_iff_subset->eE,filter_mem_eq_inter->eH,not_disjoint_iff_nonempty_inter->eM,disjoint_union_right->eQ,inter_subset_inter->eR,mem_erase->eW,card_image_of_injOn->eY,mem_Icc->fo,subset_insert->fC,sum_comm->fE,inter_eq_right->fJ,subset_union_left->fK,sum_union_inter->fP,erase_subset->fV,sum_filter_add_sum_filter_not->gi,card_singleton->gj,mem_powerset->gw,card_eq_zero->gx,card_le_univ->gA,single_le_sum->gD,sum_eq_zero->gF,mem_product->gJ,subset_inter_iff->gK,mem_insert->gM,subset_union_right->gP,subset_biUnion_of_mem->gQ,not_nonempty_iff_eq_empty->gT,sum_image->gV,sum_fiberwise_of_maps_to->hH,mem_univ->hR,mem_image_of_mem->hS,sum_sdiff->io,card_biUnion->iC,insert_subset->iH,sum_eq_single_of_mem->iO,card_le_one->iQ,card_product->iT,card_image_le->iX,mem_insert_self->iZ,sum_neg_distrib->jn,mem_singleton_self->jy,subset_iff->jB,card_filter_le->jG,card_filter_add_card_filter_not->jJ,sdiff_union_of_subset->jL,sum_boole->jM,filter_subset_filter->jS,empty_subset->kq,insert_erase->kv,mem_range->ky,prod_const->kB,sdiff_sdiff_eq_self->kE,card_sdiff->kH,eq_empty_of_forall_notMem->kK,mem_insert_of_mem->kM,card_univ->kT,sum_union->kX,card_pair->kZ,card_le_card_of_injOn->lI,sum_div->lS,prod_pow_eq_pow_sum->lU,sum_pos->mh,notMem_erase->mE,union_subset->mN,card->mP
open Fintype renaming card->iE,card_fin->kW
open List renaming mem_append->aF,mem_filter->aK,mem_toFinset->bx,mem_map->ck,mem_cons_of_mem->cB,filter_append->dB,sum_toFinset->dL,mem_cons_self->dP,cons_append->fA,mem_append_left->gq,map_cons->gH,sum_cons->gI,sum_nonneg->gW,nodup_append->hE,mem_of_mem_erase->iI,filter_filter->jz,nil_append->jY,map_map->kx,prod_toFinset->kG,append_assoc->kO,filter_true->lh,sum_eq_zero->li,nodup_cons->lH,mem_append_right->lJ,erase_cons_tail->lO,map_congr_left->lV,filter_eq_self->lW,filter_cons->mO,map_append->mV,sum_append->mW,mem_cons->nD,map->nO
open Nat renaming cast_le->aB,cast_choose_two->cG,choose_le_choose->cH,sub_le->cJ,choose->cS,cast_add->dI,mul_le_mul_left->eI,cast_pos->eJ,choose_le_pow->fd,cast_sum->fu,choose_pos->fF,eq_zero_of_not_pos->fN,choose_succ_right_eq->fX,choose_succ_succ->fZ,pow_le_pow_left->gv,cast_zero->gE,cast_sub->gX,choose_mul->hZ,mul_le_mul->ig,choose_eq_zero_of_lt->iW,pos_of_ne_zero->jA,factorial_mul_descFactorial->jK,choose_one_right->jT,choose_symm->jV,pow_sub_le_descFactorial->jW,add_le_add_left->jZ,cast_one->kj,cast_mul->ku,add_sub_cancel->kA,add_le_add->kD,add_sub_of_le->kN,descFactorial_le_pow->kQ,factorial->kR,card_Icc->lq,le_mul_of_pos_left->lD,zero_le->lK,mul_le_mul_right->lM,pow_le_pow_right->lN,card_Ico->mC,lt_succ_of_le->mJ,le_of_lt_succ->mL,le_succ->mQ,one_le_cast->mR,cast_succ->nB,sub_self->nG
open OMA.S_erdos_1156 renaming inside->aA,Block->aG,pairs->aI,tiny->aV,mulR->aW,free->aY,mulL->bj,RangeOK->bs,nuSize->bw,powN->bE,theta->bS,coin->cx,leftV->cC,coinPos->cE,fair->cI,inside_sub->cR,tiny_pow->cW,denseTrial->dA,edgesIn->dD,fibers->dE,shapes->dF,largeScale->dN,Ipair->dS,localTheta->dU,family->dW,condWt->eo,disj->ev,countIn->ey,ordinary->eF,cancelR->eG,Graph->eN,unionV->fz,Profile->fB,Thick->fQ,roundBounds->fR,coinEq->fS,powR->fT,cancelL->gs,proper->gB,proper_iff->gO,admissS->gR,Item->gS,universeB->gU,tests->gY,frac->iy,exceptional->iA,partWeight->iF,admB->iU,expInc->jv,star->jN,penalty->jQ,packs->jR,indep->jU,powL->kI,bins->kJ,Base->kU,component->kY,L40_s3->lL,normalizer->lY,tokens->lZ,Thin->mI,bias->ny,linked->nA,available->nF,Params->nH,Stats->nK,capOK->nN
open Real renaming log_le_sub_one_of_pos->cX,log_rpow->eX,add_one_le_exp->fg,log_mul->fj,log_le_log_iff->fD,rpow_natCast->fH,log_two_gt_d9->gG,log_le_log->gL,log_two_lt_d9->hI,log_pow->hL,rpow_add->hN,exp_pos->iB,exp_le_one_iff->jH,rpow_pos_of_pos->jX,log_div->ko,rpow_neg->kz,log_nonneg->lA,exp_add->lB,log_inv->lF,exp_sum->my,rpow_def_of_pos->mU,log_one->mY,exp_neg->nh,log_exp->nj,one_le_exp_iff->nx,exp_zero->nL
open Set renaming InjOn->gr,MapsTo->lX,Icc->nJ
open P1156NamesOverlap (ak aD aM aT aZ bk bA bH bI bJ bV bW bZ cr cK cY du dC dQ dX dZ ei ej es eD eK eL eO eS eT eV eZ fy fG fI fO fU fW fY gy gC gN gZ hJ hO ik ir ix iG iJ iK iL iV jq jC jD jE jF jI jO jP kF kL kP kV lC lE lG lQ mA mB mG mH mM mX nr nI)
open Finset renaming sum_const->M3,mul_sum->M4,sum_mul->M5,sum_nonneg->M6,mem_Icc->M7
open P1156NamesOverlap (M9 N1 N2 N3 N4 N5 N6 N7 N8 N9 O1 O2 O3)
open OMA.S_erdos_1156 renaming castNN->O4,clean->O5
namespace OMA.S_erdos_1156.XX
noncomputable section
abbrev I:=Real
open Nat renaming cast_lt->Bh,cast_ofNat->Bj,cast_pow->Bm,choose_le_pow_div->Bu,choose_self->Bw,descFactorial_eq_factorial_mul_choose->Bx,descFactorial_pos->Bz,descFactorial_succ->BA,factorial_pos->BB,factorial_two->BC,floor_le->BD,lt_floor_add_one->BF,sub_pos_of_lt->BI
open Real Finset Filter Classical
open OMA.S_erdos_1156 renaming Block->Y,Fam->Ac,Rounded->Ag,Trial->Ak,afterSparse->An,castNN->Av,fromBase->AB,inside->G,matchings->AG,mulL->E,mulR->J,mult_pos->AJ,multiplicity->AK,pwr->AS,retained->AT,sparseTrial->AW
open Finset renaming biUnion_subset->BJ,card_image_of_injective->BS,forall_mem_insert->Ck,image_congr->Cl,image_image->Cm,image_mono->Cn,mem_filter->Z,mem_of_mem_erase->CB,mul_sum->CK,prod_insert->CN,prod_le_prod₀->CO,prod_mul_distrib->CP,prod_nonneg->CQ,sum_const->De,sum_insert->Dk,sum_le_card_nsmul->Dl,sum_mul->Dp,sum_nonneg->Dq,sum_product->Dr,univ->Du
open Real renaming log->O,exp->N,exp_bound_div_one_sub_of_interval->Dx,exp_le_exp->Dy,exp_log->DA,exp_nat_mul->DB,exp_one_gt_d9->DD,exp_one_lt_d9->DE,exp_sub->DG,le_log_iff_exp_le->DJ,le_sqrt_of_sq_le->DK,log_le_iff_le_exp->DO,log_le_self->DR,tendsto_log_atTop->Ed
open Function renaming Involutive->Ee
open Equiv renaming Perm->Ef
alias Eg:=abs_le
alias Eh:=abs_sum_le_sum_abs
alias Ei:=add_assoc
alias Ek:=add_le_add
alias Ep:=dif_neg
alias Er:=dif_pos
alias Es:=div_eq_inv_mul
alias Ev:=div_le_div_of_nonneg_right
alias Ex:=div_le_one
alias EA:=div_nonneg
alias EE:=if_true
alias EL:=le_rfl
alias EP:=lt_of_le_of_ne
alias ER:=max_eq_left
alias EW:=mul_div_cancel_right₀
alias Fb:=mul_nonpos_of_nonneg_of_nonpos
alias Fc:=mul_one
alias Fd:=mul_one_div
alias Fh:=nonneg_of_mul_nonneg_left
alias Fm:=one_le_div
alias Fp:=one_mul
alias Fq:=pos_of_mul_pos_left
alias Fr:=pos_of_mul_pos_right
alias Fv:=prod_one_add
alias Fy:=sub_add_cancel
alias Fz:=sub_eq_add_neg
alias FA:=sub_le_iff_le_add
alias FD:=sub_nonneg
alias FE:=sub_pos
alias FI:=zero_le_one
lemma zx(n:Nat):aV n^1000=(n:I):=by rw[cW];norm_num[bE]
lemma qL:0<=O 2:=by linarith[gG]
lemma qa{z:I}(h:1<=z)(a b:Nat)(v:a<=b:=by decide):z^a<=z^b:=fT h v
lemma qb(z:I)(n:Nat)(h:0<=z:=by positivity):0<=z^n:=iL h _
lemma qd{z:I}(h:1000<=z):1<=z:=by linarith
lemma qc{n K c:Nat}{r:fB}{P:Ac n}{R:Y n}(h:P∈dF R K c r):(P∈Du∧ev P∧fz P=R∧#P=K∧∀U∈P,1<=#U∧#U<=c)∧∀i∈Icc 1 c,#{U∈P|#U=i}=r i:=by simpa only[dF,kJ,Z] using h
section
variable {n b c M K k j:Nat}{r:fB}{H P:Ac n}{R:Y n}{x:I}
lemma qQ(s:Finset Nat)(p a g:Nat->I)(Z:∀i∈s,0<=p i)
  (X:AntitoneOn a s)(Y:AntitoneOn g s) (one:∑i∈s,p i=1):
  (∑i∈s,p i*a i)*(∑i∈s,p i*g i)<=∑i∈s,p i*g i*a i:=by
 let v:∑i∈s,∑j∈s,
   (p i*g i*a i*p j+p i*(p j*g j*a j) -
    p i*a i*(p j*g j)-p i*g i*(p j*a j))>=0:=by
  apply Dq;intro i hi;apply Dq;intro j hj;let h:0<=(a i-a j)*(g i-g j):=by
   rcases jC i j with t|t
   ·exact ak (FD.2 (X hi hj t)) (FD.2 (Y hi hj t))
   exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (X hj hi t)) (sub_nonpos.2 (Y hj hi t))
  linarith[ak (ak (Z i hi) (Z j hj)) h]
 simp only[bC,aH,<-CK,<-Dp,one,Fp,Fc] at v;linarith
def FK{α:Type}(s:Finset α)(p f:α->I):=∑i∈s,p i*N (f i)
lemma FL{z:I}(W:1<=c)(X:0<z):
  let s:=Icc 1 c;let p:=distSize c z;let f:=λ i:Nat=>(i:I)*O 2
  FK s p (-f)*FK s p f<=2:=by
 intro s p f;let a:=λ i=>N (-f i);let g:=λ i:Nat=>if i<c then 2*z/((i:I)+1) else 0;let Y(i):0<p i:=probPos W X _;let V:∑i∈s,p i=1:=probSum W X;let h:=qQ s p a g (λ i _=>(Y i).le) (by
  intro i hi j hj t;exact Dy.2 (neg_le_neg (J (aB.2 t)
   qL))) (by
  intro i hi j hj t;unfold g;split_ifs
  ·exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Ek (aB.2 t) EL)
  ·omega
  ·positivity
  ·exact EL) V
 let T (w:Nat->I):
   (∑i∈s,p i*g i*w i)+2*p 1*w 0=
    ∑i∈s,p i*N (f i)*w (i-1):=by
  let M:1∈s:=fo.2 ⟨EL,W⟩;rw[<-sum_erase_add _ (λ i=>p i*N (f i)*w (i-1)) M];let S:N (f 1)=2:=by simp[f,DA]
  rw[S,cY (p 1)];congr 1;rw[<-dT (aJ (λ i=>i<c) s) (by
   intro i hi hn;simp[g,show ¬i<c from λ t=>hn (Z.2 ⟨hi,t⟩)])]
  refine sum_bij' (λ i _=>i+1) (λ i _=>i-1) ?_ ?_ ?_ ?_ ?_
  ·intro i hi
   simp only[s,Z,fo,eW] at*;omega
  ·intro i hi
   simp only[s,Z,fo,eW] at*;omega
  ·intros;omega
  ·intro i hi
   have:=(fo.1 (eW.1 hi).2).1;omega
  intro i hi;let R:p i*g i=p (i+1)*N (f (i+1)):=by
   let U:0<g i:=by rw[show g i=_ from aZ (Z.1 hi).2];positivity
   suffices logs : O (p i*g i) = O (p (i+1)*N (f (i+1))) from
     log_injOn_pos (lQ (Y i) U) (lQ (Y (i+1)) (iB (f (i+1)))) logs
   rw[fj (Y i).ne' U.ne',fj (Y _).ne' (iB _).ne',nj];unfold g f p;rw[aZ (Z.1 hi).2,ko (by positivity) (by positivity),
    fj (by norm_num) X.ne',nB]
   linarith[logStep W X i]
  rw[R,kA]
 let Q:(∑i∈s,p i*a i)<=1:=by
  refine aM (aE λ i _=>?_) V.le;have:a i<=1:=jH.2 (neg_nonpos.2
   (ak (Av _) qL))
  exact eT (Y i).le this
 let e:=T (λ _=>1);simp only[Fc] at e;let d:=T a;let P:a 0=1:=by simp[a,f]
 let L:(∑i∈s,p i*N (f i)*a (i-1))=2:=by
  calc
   _=∑i∈s,p i*2:=by
    apply aX rfl;intro i hi;let ne:f i+-f (i-1)=O 2:=by unfold f;rw[gX (fo.1 hi).1,kj];ring
    unfold a;rw[aT,<-lB,ne,DA (by norm_num)]
   _=2:=by rw[<-Dp,V,Fp]
 rw[L,P,Fc] at d;change(∑i∈s,p i*a i)*(∑i∈s,p i*N (f i))<=2;rw[<-e,eV];linarith[J Q (show 0<=2*p 1 from by have:=Y 1;positivity)]
lemma FM(h:nK n M K c)(Y:Ag n M K c r){i:Nat}
  (hi:i∈Icc 1 c):(r i:I)<=1.001*expected M K c i:=by
 have⟨_,_,pa,_,_,_,_⟩:=expectedFacts h;let e:=pa i;by_cases a:i=M/K∨i=M/K+1
 ·let Z:=h.big
  have⟨hz,hs⟩:=saddleExists Z h.low h.high;change meanSize c (zeta M K c)=_ at hs;let kp:=h.kp;let j:(c:I)-3<=i:=by
   let u:(M:I)/K<((M/K:Nat):I)+1:=by apply(div_lt_iff₀ kp).2;rw[cY];exact_mod_cast Nat.lt_mul_div_succ M (P6 kp)
   let v:(c:I)<=(M/K:Nat)+3:=by
    exact_mod_cast (show c<=M/K+3 by
     have:c<M/K+4:=by exact_mod_cast (by linarith[h.low]:(c:I)<(M/K:Nat)+4)
     omega)
   rcases a with rfl|rfl<;>push_cast<;>linarith
  let t:=(envelope Z hz (h.low.trans_eq hs.symm) (hs.trans_le h.high)).2 i hi j;let X:0<(c:I):=by linarith
  let w:(c:I)^10<=expected M K c i:=by apply(fD (jE X _) e).1;unfold expected;rw[hL,fj kp.ne' (probPos (by exact_mod_cast (by linarith:(1:I)<=c)) hz i).ne'];push_cast;linarith[h.kl]
  let z:1000*(L n)^4<=expected M K c i:=by
   refine aM ?_ w;rw[show(10:Nat)=6+4 by decide,cr];have:(100:I)^6<=(c:I)^6:=kI (by norm_num) Z _;exact bk (by linarith) (kI (by linarith[h.far]) h.large 4)
    (by positivity) (by positivity)
  let v:=(le_abs_self _).trans ((gD (f:=λ i=>|(r i:I)-expected M K c i|) (λ _ _=>fI _)
   hi).trans Y.2.2.2.2)
  unfold expected at*;linarith
 push Not at a
 rw[Y.2.2.2.1 i hi a.1 a.2];exact aM (BD e.le) (by unfold expected at*;linarith)
def FN(P:Ac n)(f:Nat->I):=∑U∈P,N (f #U)
lemma FO(X:P∈dF R K c r)(f:Nat->I):
  (∑U∈P,f #U)=∑i∈Icc 1 c,r i*f i:=by
 simp only[dF,Z] at X;have⟨X,g⟩:=X;let t:lX card (P:Set (Y n)) ↑(Icc 1 c):=
  λ U hU=>fo.2 ((Z.1 X).2.2.2.2 U hU)
 rw[<-hH t];apply aX rfl;intro i hi;rw[<-g i hi];simp only[<-aD,<-De];exact aX rfl (λ U hU=>bZ f (Z.1 hU).2)
def FP(i:Nat):=(i:I)*O 2
lemma FQ(h:nK n M K c)(Y:Ag n M K c r)
  (X:P∈dF R K c r):
  FN P (-FP)*FN P FP<=2.01*(K:I)^2:=by
 let p:=distSize c (zeta M K c);let W:1<=c:=by exact_mod_cast (by linarith[h.big]:(1:I)<=c)
 let a(f:Nat->I):FN P f<=(1.001*K)*FK (Icc 1 c) p f:=by unfold FN FK;rw[FO X (λ i=>N (f i)),CK];refine aE (λ i hi=>?_);refine(J (FM h Y hi) (iB (f i)).le).trans_eq ?_;unfold expected p;ring
 let d(f:Nat->I):0<=FN P f:=Dq (λ _ _=>(iB _).le);refine(bk (a (-FP)) (a FP) (d _) ((d _).trans (a _))).trans ?_;rw[mul_mul_mul_comm];refine(E (FL W ((saddleExists h.big h.low h.high).1)) (mul_self_nonneg _)).trans ?_;nlinarith[bH (K:I)]
lemma FR(P:Ac n)(f:Nat->I){A:Ac n}(Y:A⊆P){z:I}
  (Z:∑U∈A,f #U=#A*z):
  (#A:I)*N z<=FN P f:=by
 let e:∑U∈A,((f #U-z)+1)*N z<=∑U∈A,N (f #U):=by apply aE;intro U _;refine(J (fg _) (iB z).le).trans_eq ?_;rw[<-lB,Fy]
 rw[<-Dp,aH,bC,Z,De,De,
  aD,aD] at e
 simp only[O1,Fc,ir] at e;exact e.trans (ao Y λ _ _ _=>(iB _).le)
def weightOffset(M K:Nat)(A:Ac n):=
 ((∑U∈A,FP #U)-#A*((M:I)/K*O 2))/K
def FT (K:Nat)(A:Ac n):=(#A:I)/K
lemma zD(h:nK n M K c)(J:Ag n M K c r)(Y:P∈dF R K c r)
  {A:Ac n} (X:A⊆P) (C:0<FT K A) (D:FT K A<1):
  let a:=FT K A;let z:=weightOffset M K A
  z<=a*(1-a)*O (2.01/(a*(1-a)))∧
  -z<=a*O (2.01/a):=by
 intro a z;let b:=1-a;let m:=(M:I)/K*O 2;let kp:=h.kp;let T:0<a:=C;let Q:0<b:=FE.2 D;let B:0<1-a:=Q;let l:(#P:I)=K:=by let Y:=qc Y;rw[Y.1.2.2.2.1]
 let ca:(#A:I)=a*K:=(bI _ kp.ne').symm;let H:(#(P\A):I)=b*K:=by unfold b;rw[dV X,gX (aC X),l,ca];ring
 let s:∑U∈P,FP #U=(K:I)*m:=by rw[FO Y];let t:=bZ (Nat.cast:Nat->I) J.2.1;push_cast at t;unfold FP m;rw[<-aT,gZ _ kp.ne',<-t,Dp];exact aX rfl (λ _ _=>by ring)
 let L:∑U∈A,FP #U=(#A:I)*m+z*K:=by unfold z weightOffset m;rw[bI _ kp.ne'];ring
 let G(U V:Ac n) (u v:I)
   (E:U⊆P)(F:V⊆P)
   (S:(∑W∈U,FP #W)=#U*u)
   (Z:(∑W∈V,FP #W)=#V*v):
   (#U:I)*#V*N (u-v)<=2.01*(K:I)^2:=by
  let e:=FR P (-FP) F (z:=-v) (by
   simp only[Pi.neg_apply,jn,Z,mH])
  let t:=(bk e (FR P FP E S) (by positivity)
   (aM (by positivity) e)).trans (FQ h J Y)
  rw[Fz,lB];linarith
 constructor
 ·let S:(∑W∈A,FP #W)=#A*(m+z/a):=by rw[L,ca];field_simp
  let Z:(∑W∈P\A,FP #W)=#(P\A)*(m-z/b):=by rw[sum_sdiff_eq_sub X,s,L,H,ca];field_simp;unfold b;ring
  let e:=G A (P\A) _ _ X aO S Z;rw[ca,H,show m+z/a-(m-z/b)=z/(a*b) by field_simp;unfold b;ring] at e;rw[cY (a*(1-a)),<-bW (lQ T Q),<-Dy,DA (by positivity),
   dC (lQ T Q)]
  apply eG _ (jE kp 2);change N (z/(a*b))*(a*b)*(K:I)^2<=_;linarith
 ·let Z:(∑W∈A,FP #W)=#A*(m+z/a):=by rw[L,ca];field_simp
  let e:=G P A m _ (Subset.refl _) X (by rw[l,s]) Z;rw[l,ca,show m-(m+z/a)=-z/a by ring] at e;rw[cY a,<-bW T,<-Dy,DA (by positivity),dC T];apply eG _ (jE kp 2);linarith
lemma FU{d:I}(p:0<d)(l:d<=1):(1+d)*O d<=-2*(1-d):=by
 let f:=λ t:I=>O t-2*(t-1)/(1+t);have Z {t:I} (h:0<t):HasDerivAt f (1/t-4/(1+t)^2) t:=by let a:=(hasDerivAt_id' t).sub_const 1;let e:=(hasDerivAt_log h.ne').sub (((a.const_mul 2).div ((hasDerivAt_id' t).const_add 1) (by linarith)));convert e using 1<;>first | rfl | ring
 let m:MonotoneOn f (Set.Ioi 0):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  ·exact λ _ h=>(Z h).continuousAt.continuousWithinAt
  ·exact λ _ h=>(Z (interior_subset h)).differentiableAt.differentiableWithinAt
  intro t ht;let h:0<t:=interior_subset ht;rw[(Z h).deriv];field_simp;nlinarith[bH (1-t)]
 let u:=m p (by norm_num:(0:I)<1) l;unfold f at u;rw[mY] at u;let v:O d<=2*(d-1)/(1+d):=by linarith
 linarith[(dC (by linarith:0<1+d)).1 v]
lemma qT{a d u:I}(R:0.2925<=a)(Z:0<d)(e:a+d=1)
  (h:u<=0.02)(T:u<=1.06*d):
  a*u+a*d*O (2.01/(a*d))/2+d*O d<=-0.003*a*d:=by
 let X:0<a:=by linarith
 let S:d<=1:=by linarith
 let W:(1+d)*O d<=-2*a:=by linarith[FU Z S]
 rw[<-div_div,ko (by positivity) Z.ne'];let V(s:I) (p:2.01<=N s*a):O (2.01/a)<=s:=
  (DO (by positivity)).2 ((bW X).2 p)
 let c(w:I) (g:O (2.01/a)<=w) (z:2*u+w*d<=1.994*d):
   a*u+a*d*(O (2.01/a)-O d)/2+d*O d<=-0.003*a*d:=by
  linarith[E z X.le,E g (ak X.le Z.le),E W Z.le,
   bZ (λ x=>x*d*O d) e]
 let Q:=DD;let U:=DE;let Y(w:I) (z:0<=w-1) (r:2.01<=7.38*(w-1)*a):O (2.01/a)<=w:=by
  apply V;let e:7.38<=N 1*N 1:=by nlinarith
  let y:w-1<=N (w-2):=by linarith[fg (w-2)]
  refine r.trans ((bk (bk e y z (by positivity)) EL X.le (by positivity)).trans_eq ?_);rw[<-lB,<-lB,show 1+1+(w-2)=w by ring]
 by_cases h₀:0.68<=d
 ·exact c 1.932 (Y _ (by norm_num) (by linarith)) (by linarith)
 by_cases h₁:0.4<=d
 ·exact c 1.88 (Y _ (by norm_num) (by linarith)) (by linarith)
 by_cases h₂:0.08<=d
 ·exact c 1.49 (Y _ (by norm_num) (by linarith)) (by linarith)
 let g:O (2.01/a)<=0.81:=by
  refine V _ ?_;rw[show(0.81:I)=1+(-0.19) by norm_num,lB];let l:0.81<=N (-0.19):=by linarith[fg (-0.19)]
  let t:2.2<=N 1*N (-0.19):=by nlinarith
  linarith[bk t (by linarith:0.92<=a) (by norm_num) (by positivity)]
 by_cases h₃:0.04<=d
 ·exact c _ g (by linarith)
 let z:O d<=-3:=by
  rw[DO Z,nh,<-eZ,dC (by positivity),
   show(3:I)=1+1+1 by norm_num,lB,lB]
  let v:N 1*N 1*N 1<=21:=by let w:=kI (iB 1).le U.le 3;linarith
  nlinarith
 let i:(1+d)*O d<=-3*a:=by nlinarith
 linarith[E T X.le,E g (ak X.le Z.le),E i Z.le,
  bZ (λ x=>x*d*O d) e,lQ X Z]
lemma FV(h:nK n M K c)(T:Ag n M K c r)(Z:P∈dF R K c r)
  {A:Ac n} (W:A⊆P) (X:0<FT K A) (Y:FT K A<1)
  {v:I} (V:v<=0.02) (S:v<=1.06*(1-FT K A))
  (Q:v+((c:I)-(M:I)/K)*O 2/2<=0.825):
  let a:=FT K A
  a*v+weightOffset M K A/2+(1-a)*O (1-a)<=-0.003*a*(1-a):=by
 intro a;let p:0<a:=X;let q:0<1-a:=FE.2 Y;by_cases t:0.2925<=a
 ·linarith[qT t q (by ring) V S,(zD h T Z W X Y).1]
 let w:weightOffset M K A<=a*((c:I)-(M:I)/K)*O 2:=by
  let u:(∑U∈A,FP #U)<=(#A:I)*((c:I)*O 2):=by rw[<-aD,<-De];apply aE;intro U hU;let Z:=qc Z;exact J (aB.2 (Z.1.2.2.2.2 U (W hU)).2) qL
  unfold weightOffset a FT
  conv_rhs=>rw[du,du]
  rw[div_le_div_iff_of_pos_right h.kp];linarith
 let z:O (1-a)<=-(2*a)/(1+(1-a)):=by apply(dC (by linarith)).2;linarith[FU q (by linarith)]
 let g:- (2*a)/(1+(1-a))*(1-a)<=-0.828*a:=by rw[du,bW (by linarith)];nlinarith[ak p.le (by linarith:0<=0.2925-a)]
 linarith[E Q p.le,(J z q.le).trans g,bH a]
lemma FW(h:nK n M K c)(Y:Ag n M K c r)(X:P∈dF R K c r)
  {A:Ac n} (V:A⊆P) (Z:0<FT K A) (W:FT K A<=0.021):
  let a:=FT K A
  a*(O a+1.3)-weightOffset M K A/2<=0.04*a*O a:=by
 intro a;let p:0<a:=Z;let q:a<=0.021:=W;let v:=(zD h Y X V Z (by linarith)).2;change -weightOffset M K A<=a*O (2.01/a) at v;rw[ko (by norm_num) p.ne'] at v;let w:O 2.01<=0.72:=by let z:=cX (by norm_num:(0:I)<2.01/2);rw[ko (by norm_num) (by norm_num)] at z;linarith[hI]
 let u:O a<=-3.7:=by
  rw[DO p,nh,<-eZ,dC (by positivity)];let t:N 4<=55:=by rw[show(4:I)=↑(4:Nat)*(1:I) by norm_num,DB];exact(kI (iB 1).le DE.le 4).trans (by norm_num)
  let g:1.3<=N 0.3:=by linarith[fg 0.3]
  let y:N 3.7*1.3<=55:=by refine(E g (iB _).le).trans ?_;rw[<-lB,show(3.7:I)+0.3=4 by norm_num];exact t
  nlinarith[J q (iB 3.7).le]
 linarith[E w p.le,E u p.le]
lemma FX(u:mI b k H j r){A:Ac n}(X:A∈AG H j):(cC A).card=n-b*j:=by
  have⟨s,y,w⟩:=Z.1 X;rw[cC,dV (bT _),bB,fz,
   iC (show(A:Set (Y n)).PairwiseDisjoint id from w)]
  have e:=aX (s₁:=A) (f:=λ U=>(id U).card) (g:=λ _=>b) rfl
   λ U hU=>(u.2.2.1.1.2.1 _ (gw.1 s hU)).1
  rw[e];simp[y,cY]
variable {Q D:Ac n}{U V W:Y n}
def FY(W:Y n)(P:Ac n):=∃U∈P,W⊆U
def FZ(Q D:Ac n):=∀W∈D,FY W Q
def Ga(P:Ac n)(R:Y n):Ac n:=
 Du.filter λ W=>2<=#W∧W⊆R∧FY W P
def large(W:Y n):I:=
 if 3*L n<=2*(#W:I) then (#W:I) else 0
def Gb(P:Ac n)(R:Y n)(t:I):=
 (Ga P R).powerset.filter λ D=>ev D∧∑W∈D,large W<=t
def Gc(p:Y n×Y n):=p.1∩p.2
def Gd(P Q:Ac n):=(P×ˢQ).filter λ p=>2<=#(Gc p)
def Ge(P Q:Ac n):=(Gd P Q).image Gc
lemma Gf(p:ev P)(q:ev Q):
  ((P×ˢQ):Set (Y n×Y n)).PairwiseDisjoint Gc:=by
 rintro⟨U,V⟩ h ⟨W,X⟩ j ne;have⟨u,v⟩:=gJ.1 h;have⟨w,x⟩:=gJ.1 j;by_cases e:U=W
 ·subst W
  exact(q v x (by aesop)).mono cO cO
 exact(p u w e).mono aN aN
lemma Gg(p:ev P)(q:ev Q):
  ev (Ge P Q)∧gr Gc (Gd P Q:Set (Y n×Y n)):=by
 let a:=Gf p q;constructor
 ·intro U h V l ne
  obtain⟨i,hi,rfl⟩:=bG.1 h;obtain⟨j,hj,rfl⟩:=bG.1 l;exact a (Z.1 hi).1 (Z.1 hj).1 (λ e=>ne (bZ _ e))
 intro i hi j hj e;have⟨v,w⟩:=Z.1 hi;by_contra h;let u:=a v (Z.1 hj).1 h;change Disjoint (Gc i) (Gc j) at u;rw[<-e,disjoint_self] at u;let z:Gc i=∅:=u;simp[z] at w
lemma Gh(h:fz Q=R):
  Ge P Q⊆Ga P R∧FZ Q (Ge P Q):=by
 let w(W) (Y:W∈Ge P Q):2<=#W∧FY W P∧FY W Q:=by obtain⟨⟨U,V⟩,e,rfl⟩:=bG.1 Y;have⟨v,k⟩:=Z.1 e;have⟨u,t⟩:=gJ.1 v;exact⟨k,⟨U,u,aN⟩,⟨V,t,cO⟩⟩
 refine⟨?_,λ W Y=>(w W Y).2.2⟩;intro W Y;have⟨a,b,V,v,s⟩:=w W Y;exact Z.2 ⟨hR _,a,h▸λ i hi=>bN.2 ⟨V,v,s hi⟩,b⟩
lemma Gi(p:ev P)(q:ev Q)(s:D⊆Ge P Q):
  (∑W∈D,large W)<=cores P Q:=by refine(ao s (λ _ _ _=>by unfold large;split<;>positivity)).trans ?_;unfold Ge;rw[gV (Gg p q).2];exact ao (aJ _ _) (λ _ _ _=>by unfold large;split<;>positivity)
lemma Gj(p:ev P)(q:ev Q):
  dS P Q=∑i∈P×ˢQ,d #(Gc i):=by
 let Z:G P∩G Q=(P×ˢQ).biUnion (λ i=>aI (Gc i)):=by
  ext W;simp only[aR,G,bN,aI,ah,gJ,Gc,gK];constructor
  ·rintro⟨⟨U,u,f,e⟩,⟨V,v,g,_⟩⟩
   exact⟨(U,V),⟨u,v⟩,⟨f,g⟩,e⟩
  rintro⟨⟨U,V⟩,⟨u,v⟩,⟨f,g⟩,e⟩;exact⟨⟨U,u,f,e⟩,⟨V,v,g,e⟩⟩
 unfold dS;rw[Z,iC,fu]
 ·simp[aI,d]
 intro i hi j hj ne;apply bg.2;intro W u v;have⟨f,e⟩:=ah.1 u;have⟨a,t⟩:=cZ.1 (by omega:0<#W);exact bg.1 (Gf p q hi hj ne) (f t) ((ah.1 v).1 t)
def Gk(c:Nat)(x y:I)(W:Y n):=
 d #W*x+(if 3*c<4*#W then (1:I) else 0)*y
lemma Gl(p:ev P)(q:ev Q)(X:2<=c)(x y:I):
  dS P Q*x+bigJ c P Q*y=∑W∈Ge P Q,Gk c x y W:=by
 unfold Ge bigJ;rw[Gj p q,L7,gV (Gg p q).2,Dp,Dp,<-aH]
 symm
 trans ∑i∈P×ˢQ,Gk c x y (Gc i)
 ·refine dT (f:=λ i=>Gk c x y (Gc i)) (aJ (λ i=>2<=#(Gc i)) (P×ˢQ)) ?_
  intro i hi hn;let t:#(Gc i)<2:=jI (λ e=>hn (Z.2 ⟨hi,e⟩));let Y:d #(Gc i)=0:=by simp[d,iW t]
  let j:¬3*c<4*#(Gc i):=by omega
  unfold Gk;rw[Y,bA j];ring
 refine aX rfl λ i _=>?_;unfold Gk Gc;split_ifs<;>rfl
def Gm(u:Y n->I)(D:Ac n):=∏W∈D,u W
lemma qW(p:ev P)(q:ev Q)(Z:2<=c)(x y:I):
  N (dS P Q*x+bigJ c P Q*y)=
   ∑D∈(Ge P Q).powerset,Gm (λ W=>N (Gk c x y W)-1) D:=by rw[Gl p q Z,my];unfold Gm;simpa using(Fv (s:=Ge P Q) (f:=λ W=>N (Gk c x y W)-1))
variable {Ω:Finset (Ac n)}{w:Ac n->I}{u:Y n->I}{t y Z0:I}
def charge(Ω:Finset (Ac n))(w:Ac n->I)(u:Y n->I)(D:Ac n):=
 Gm u D*∑Q∈Ω with FZ Q D,w Q
lemma Gn(p:ev P)(q:∀Q∈Ω,ev Q∧fz Q=R)
  (h:∀Q∈Ω,0<=w Q) (j:∀W,0<=u W):
  (∑Q∈Ω with cores P Q<=t,w Q*∑D∈(Ge P Q).powerset,Gm u D)<=
  ∑D∈Gb P R t,charge Ω w u D:=by
 let f:=λ Q D=>if FZ Q D then w Q*Gm u D else 0;let X(Q) (Y:Q∈Ω) (D:Ac n):0<=f Q D:=by
  unfold f;split
  ·exact ak (h Q Y) (CQ (λ W _=>j W))
  exact EL
 calc
  _<=∑Q∈Ω,∑D∈Gb P R t,f Q D:=by
   refine aM (aE ?_) (ao
    (aJ (λ Q=>cores P Q<=t) Ω) (λ Q Y _=>Dq (λ D _=>X Q Y D)))
   intro Q Y;have⟨v,z⟩:=Z.1 Y;have⟨l,r⟩:=q Q v;have⟨a,b⟩:=Gh (P:=P) r;let sub:(Ge P Q).powerset⊆Gb P R t:=by
    intro D d;let s:=gw.1 d;exact Z.2 ⟨gw.2 (s.trans a),
     λ _ u _ w ne=>(Gg p l).1 (s u) (s w) ne,(Gi p l s).trans z⟩
   rw[CK];refine aM (gN (aX rfl ?_))
    (ao sub (λ D _ _=>X Q v D))
   intro D hD;exact(aZ (show FZ Q D from λ W hW=>b W (gw.1 hD hW))).symm
  _=_:=by rw[fE];refine aX rfl (λ D _=>?_);simp only[f,charge,<-bv,<-Dp,cY (Gm u D)]
def Gp(D:Ac n):=∑W∈D,#W
def Gq(P:Ac n)(R:Y n)(t:I)(Ω:Finset (Ac n))
  (w:Ac n->I) (u:Y n->I)(Z0:I):=
 ∃(l:Nat) (a:Y n->I) (z:I),0<=z∧(∀W,0<=a W)∧
  z*N (∑W∈Ga P R,a W)<=1.005*Z0∧
  (∀D∈Gb P R t,Gp D<=l->charge Ω w u D<=z*Gm a D)∧
  (∑D∈Gb P R t with l<Gp D,charge Ω w u D)<=0.005*Z0
lemma total(b:Gq P R t Ω w u Z0):
  (∑D∈Gb P R t,charge Ω w u D)<=(1+ε)*Z0:=by
 have⟨l,a,z,p,d,v,g,e⟩:=b;let s:((Gb P R t).filter λ D=>Gp D<=l)⊆(Ga P R).powerset:=
  (aJ _ _).trans (aJ _ _)
 let h:(∑D∈Gb P R t with Gp D<=l,charge Ω w u D)<=1.005*Z0:=by
  refine(aE (λ D hD=>g D (Z.1 hD).1 (Z.1 hD).2)).trans ?_;rw[<-CK];refine aM (E ?_ p) v;refine(ao s
   (λ D _ _=>CQ (λ W _=>d W))).trans ?_
  rw[<-Fv,my];exact CO (λ i _=>dX FI (d i))
   (λ i _=>by rw[kV];exact fg _)
 rw[<-gi (Gb P R t) (λ D=>Gp D<=l)];simp only[not_le];unfold ε;linarith
def Gr(T:Ak n)(i:gS n)(A:Ac n)(c:Nat)(x y:I)(Q:Ac n):=
 T.raw (A,Q)*T.farCost i (A,Q)/N (dS i.2 Q*x+bigJ c i.2 Q*y)
def Gs(T:Ak n)(E0:Finset (Ac n))(K c:Nat)(r:fB)
  (ok:Ac n->Prop)(t x y:I):=
 ∀i∈T.C,∀A∈E0,Gq i.2 (cC A) t ((dF (cC A) K c r).filter ok)
  (Gr T i A c x y) (λ W=>N (Gk c x y W)-1) (T.norm/#E0)
variable {E0:Finset (Ac n)}{T:Ak n}{ok:Ac n->Prop}
lemma Gu(f:gS n->I)
  (h:∀A∈E0,(∑Q∈dF (cC A) K c r with ok Q,f (A,Q))<=Z0):
  (∑i∈lZ E0 K c r ok,f i)<=#E0*Z0:=by
 let C:=lZ E0 K c r ok;let Y:lX Prod.fst (C:Set (gS n)) ↑E0:=λ _ hi=>(Z.1 hi).2.1;rw[<-hH Y,<-aD,<-De];refine aE λ A hA=>?_;let e:C.filter (λ i=>i.1=A)={A}×ˢ((dF (cC A) K c r).filter ok):=by ext ⟨p,q⟩;simp[C,lZ];grind
 rw[e,Dr,sum_singleton];exact h A hA
lemma Gv(h:Gs T E0 K c r ok t x y)
  (U:T.C=lZ E0 K c r ok) (R:∀i j,T.near i j↔t<cores i.2 j.2)
  (p:∀i,0<=T.raw i) (M:∀i j,0<=T.farCost i j)
  (b:(∑i∈T.C,T.raw i)<=T.norm) (O:2<=c) (H:0<=x)(L:0<=y):
  T.FarSum:=by
 let e:(1+ε)*T.norm^2=T.norm*((1+ε)*T.norm):=by ring
 let a:0<=1+ε:=by norm_num[ε]
 unfold Ak.FarSum;rw[e];refine aM ?_ (J b (ak a ((Dq (s:=T.C) (λ i _=>p i)).trans b)));rw[Dp];apply aE;intro i hi;let S:ev i.2:=by rw[U] at hi;simp only[lZ,dF,kJ,Z] at hi;exact hi.2.2.1.1.2.1
 let ne:(0:I)<#E0:=eJ.2 (cZ.2
  ⟨i.1,(Z.1 (U▸hi:i∈lZ E0 K c r ok)).2.1⟩)
 simp only[aT,<-CK];apply E _ (p i);let le:(1+ε)*T.norm=#E0*((1+ε)*(T.norm/#E0)):=by field_simp
 rw[bv,U,le];apply Gu;intro A hA;let Ω:=(dF (cC A) K c r).filter ok;let X(Q) (V:Q∈Ω):ev Q∧fz Q=cC A:=by simp only[Ω,dF,kJ,Z] at V;exact⟨V.1.1.2.1,V.1.1.2.2.1⟩
 let u(W:Y n):0<=N (Gk c x y W)-1:=by apply FD.2;rw[nx];unfold Gk d;split<;>positivity
 refine aM ?_ ((Gn S X (w:=Gr T i A c x y)
  (λ Q _=>EA (ak (p _) (M _ _)) (iB _).le) u).trans (total (h i hi A hA)))
 simp only[R,not_lt];rw[<-bv];exact gN (aX rfl λ Q V=>by
  rw[<-qW S (X Q (Z.1 V).1).1 O x y,Gr,
   bI _ (iB _).ne'])
lemma Gw(b:Nat)(H P:Ac n):0<=iF b H P:=by
 unfold iF;split
 ·exact CQ λ _ _=>by split<;>positivity
 exact EL
lemma qt(b:Nat)(H:Ac n)(K:Nat)(r:fB)(R:Y n):
  0<=lY b H K r R:=
 EA (Dq λ _ _=>Gw ..) (Av _)
lemma Gx(z:I)(p:0<=z)(Y:#R=M)
  (Z:Ag n M K (b-1) r):
  (∑Q∈dF R K (b-1) r with iU b H Q,
   z*iF b H Q/lY b H K r R)<=AK M (b-1) r*z:=by
 let D:=dF R K (b-1) r;let w:=iF b H;let e:(#D:I)=AK M (b-1) r:=by rw[<-Y];exact(L40_s2 Z.1 (Z.2.1.trans Y.symm)).1
 refine(ao (aJ _ D)
  (λ Q _ _=>EA (ak p (Gw _ _ _)) (qt ..))).trans ?_
 rw[<-lS,<-CK];rcases (qt b H K r R).eq_or_lt with l|l
 ·rw[<-l,div_zero]
  exact ak (AJ ..).le p
 apply(bW l).2;rw[<-e];let d:0<(#D:I):=e.symm▸AJ ..;change z*(∑Q∈D,w Q)<=(#D:I)*z*((∑Q∈D,w Q)/#D);rw[cY (#D:I),aT,gZ _ d.ne']
def Gy(P Q:Ac n):=Q.filter λ U=>¬FY U P
lemma Gz(H P Q:Ac n):
  (G Q∩G H)\G P⊆(Gy P Q).biUnion
   (λ U=>aI U∩G H):=by
 intro W h;have⟨k,t⟩:=ag.1 h;have⟨a,b⟩:=aR.1 k;have⟨U,y,z⟩:=bN.1 a;refine bN.2 ⟨U,Z.2 ⟨y,?_⟩,aR.2 ⟨z,b⟩⟩;rintro⟨V,u,s⟩;exact t (bN.2 ⟨V,u,ah.2
  ⟨(ah.1 z).1.trans s,(ah.1 z).2⟩⟩)
lemma GA(q:nN H Q):
  (#(G Q):I)<=#(extra H P Q)+dS P Q+4*#(Gy P Q):=by
 let b:#((G Q∩G H)\G P)<= #(Gy P Q)*4:=by
  refine((aC (Gz H P Q)).trans ek).trans ?_;simpa using aE (s:=Gy P Q) (f:=λ U=>(aI U∩G H).card)
   (g:=λ _=>4) (λ U h=>q U (Z.1 h).1)
 let e:G Q⊆extra H P Q∪(G P∩G Q)∪
   ((G Q∩G H)\G P):=by
  intro W w;by_cases u:W∈G P
  ·exact dG _ (cF _ (aR.2 ⟨u,w⟩))
  by_cases v:W∈G H
  ·exact cF _ (ag.2 ⟨aR.2 ⟨w,v⟩,u⟩)
  exact dG _ (dG _ (ag.2
   ⟨w,λ t=>(bF.1 t).elim u v⟩))
 let a:=(aC e).trans ((dK ..).trans (kD
  (dK ..) b))
 unfold dS;rw[cY (4:I)];exact_mod_cast a
lemma GB(h:Q∈dF R K c r):
  (#(G Q):I)=dD c r:=by
 let p:=(qc h).1.2.1;rw[G,iC,fu,dD,<-FO h d]
 ·simp[aI,d]
 intro U u V v ne;apply bg.2;intro W a b;have⟨f,e⟩:=ah.1 a;have⟨i,l⟩:=cZ.1 (by omega:0<#W);exact bg.1 (p u v ne) (f l) ((ah.1 b).1 l)
lemma GC(h:gR H P):nN H P:=by
 intro U u;let e:aI U∩G H=∅:=by
  apply kK;intro W w;have⟨p,v⟩:=aR.1 w;have⟨V,y,z⟩:=bN.1 v;let a:V∈kY H V:=Z.2 ⟨y,Relation.ReflTransGen.refl⟩;let b:W⊆U∩fz (kY H V):=
   subset_inter (ah.1 p).1 λ i hi=>
    bN.2 ⟨V,a,(ah.1 z).1 hi⟩
  let t:=(aC b).trans ((h U u).2 V y);rw[(ah.1 p).2] at t;omega
 simp[e]
lemma GD(Y:route n b x k H T):∀i∈T.C,nN H i.2∧ev i.2:=by
 rcases Y.2.2.2 with ⟨_,j,r,u,rfl⟩ | ⟨_,M,K,r,u,rfl⟩
 ·intro i hi
  change i∈lZ (AG H j) (k-j) (b-1) r (gR H) at hi;simp only[lZ,dF,kJ,Z] at hi;exact⟨GC hi.2.2.2,hi.2.2.1.1.2.1⟩
 intro i hi;change i∈lZ (AT b k (x-1) H M K) K (b-1) r (iU b H) at hi;simp only[lZ,dF,kJ,Z] at hi;exact⟨hi.2.2.2.1,hi.2.2.1.1.2.1⟩
def GF(P Q:Ac n):=
 N (((∑i∈P×ˢQ,d #(Gc i))+
  4*#(Gy P Q)-#(G Q))*O 2)
lemma GG(ht:route n b x k H T)
  (h:∀i∈T.C,(∑j∈T.C with T.near i j,GF i.2 j.2)<=T.cap):
  T.CloseSum H:=by
 intro i hi;refine aM (aE ?_) (h i hi);intro j hj;have⟨q,dq⟩:=GD ht _ (Z.1 hj).1;let l:=GA (P:=i.2) q;unfold GF AS;rw[<-Gj (GD ht i hi).2 dq,eZ,<-DA (by norm_num:(0:I)<2),
<-DB,<-nh,nj,Dy,<-jP]
 apply J _ qL;linarith
def qH(b:Nat)(H P:Ac n):=H.filter λ W=>68*b<=100*#(W\cC P)∧∀V∈P,¬W⊆V
lemma GH(R:2<=b)(p:ev P)(v:U∈nF b H)(a:¬FY U P):
  ∃W∈H,W⊆U∧¬FY W P:=by
 rcases bF.1 v with t|t
 ·exact⟨U,t,Subset.refl _,a⟩
 have⟨l,k⟩:=(Z.1 t).2;by_contra! h;have⟨i,hi⟩:=cZ.1 (by omega:0<#U);let T (j) (S:j∈U):∃V∈P,i∈V∧j∈V:=by let z:=iH hi (dJ.2 S);let y:#({i,j}:Y n)<=b:=(card_insert_le ..).trans (by rw[gj];omega);have⟨W,r,s,e⟩:=exists_subsuperset_card_eq z y (by omega);have⟨V,u,w⟩:=h W (k (ah.2 ⟨s,e⟩)) s;exact⟨V,u,w (r (by simp)),w (r (by simp))⟩
 have⟨V,u,w,_⟩:=T i hi;apply a;refine⟨V,u,?_⟩;intro j S;have⟨X,x,t,y⟩:=T j S;rwa[show V=X by by_contra ne;exact bg.1 (p u x ne) w t]
lemma GI(S:2<=b)(T:∀W∈H,#W=b)
  (p:ev P) (q:ev Q)(s:Q⊆nF b H):
  0.32*b*(#(Gy P Q)-#(qH b H P):I)<=#(fz Q\fz P):=by
 let A:=Gy P Q;let X:=qH b H P;let f:=λ U:Y n=>X.filter λ W=>W⊆U;let sub:A⊆Q:=aJ ..;let e:(∑U∈A,#(f U))<=#X:=by
  rw[<-iC]
  ·exact aC (BJ.2 λ _ _=>aJ ..)
  intro U u V v ne;apply bg.2;intro W w z;let k:=T W (Z.1 (Z.1 w).1).1;have⟨i,r⟩:=cZ.1 (by omega:0<#W);exact bg.1 (q (sub u) (sub v) ne)
   ((Z.1 w).2 r) ((Z.1 z).2 r)
 let d:(∑U∈A,#(U\fz P))<=#(fz Q\fz P):=by
  rw[<-iC]
  ·apply aC
   intro i h;have⟨U,u,y⟩:=bN.1 h;have⟨w,z⟩:=ag.1 y;exact ag.2 ⟨bN.2 ⟨U,sub u,w⟩,z⟩
  exact λ _ u _ v ne=>(q (sub u) (sub v) ne).mono aO aO
 let h(U) (u:U∈A):32*b<=100*#(U\fz P)+32*b*#(f U):=by
  have⟨W,w,j,k⟩:=GH S p (s (sub u)) (Z.1 u).2;by_cases g:68*b<=100*#(W\cC P)
  ·let z:W∈f U:=Z.2 ⟨Z.2 ⟨w,g,
    λ V v a=>k ⟨V,v,a⟩⟩,j⟩
   exact le_add_left (Nat.le_mul_of_pos_right _ (cZ.2 ⟨_,z⟩))
  let y:W\cC P=W∩fz P:=by ext i;simp[cC]
  rw[y] at g;let t:=aC (dk j (Subset.refl (fz P)));rw[kH,T W w,cU] at t;omega
 let a:=aE h;rw[De,smul_eq_mul,aH,<-CK,<-CK] at a;let z:=(aB (α:=I)).2 (a.trans (kD (eI _ d) (eI _ e)));push_cast at z;unfold A X at z;linarith
lemma GJ(X:2000<=b)(p:regular n b H)(a:P⊆H):qH b H P=∅:=by
 apply kK;intro W w;have⟨v,g,r⟩:=Z.1 w;let s:W\cC P⊆(kY H W).biUnion (λ V=>if W=V then ∅ else W∩V):=by
  intro i hi;have⟨u,z⟩:=ag.1 hi;let j:i∈fz P:=by simpa[cC] using z
  have⟨V,y,k⟩:=bN.1 j;let Y:W≠V:=λ h=>r V y h.subset;let l:V∈kY H W:=Z.2 ⟨a y,Relation.ReflTransGen.single
   ⟨v,a y,λ h=>bg.1 h u k⟩⟩
  exact bN.2 ⟨V,l,by rw[bA Y];exact aR.2 ⟨u,k⟩⟩
 let m:#(W\cC P)<=1100:=by refine((aC s).trans ek).trans (aM ?_ (p.2.1 W v).2);rw[show(kY H W).card=∑_V∈kY H W,(1:Nat) by simp];exact aE (λ V j=>by split;simp;exact p.2.2 W v V (Z.1 j).1 (by assumption))
 omega
lemma GK(h:bs n b x)(t:route n b x k H T){i j:gS n}
    (X:i∈T.C)(Y:j∈T.C):
    0.32*b*(#(Gy i.1 j.1)-bE n (6/100))<=#(fz j.1\fz i.1):=by
 obtain⟨hb,_,⟨G0,g⟩,t⟩:=t;let V(W) (w:W∈H):#W=b:=by rw[<-show dW b G0=H from(Z.1 g).2] at w;exact(Z.1 w).2.1
 suffices ev i.1∧ev j.1∧j.1⊆nF b H∧(#(qH b H i.1):I)<=bE n (6/100) by
  have⟨p,q,s,r⟩:=this;exact(E (iG r _) (by positivity)).trans (GI hb V p q s)
 rcases t with ⟨_,l,r,p,rfl⟩|⟨_,M,K,r,p,rfl⟩
 · let m(a:gS n) (z:a∈(AW b k H l r).C):a.1⊆H∧ev a.1:=by change a∈lZ (AG H l) (k-l) (b-1) r (gR H) at z;have⟨u,_,d⟩:=Z.1 (Z.1 z).2.1;exact⟨gw.1 u,d⟩
   let v:2000<=b:=by exact_mod_cast (by linarith[h.bL.1,(dN h.big).1]:(2000:I)<=b)
   refine⟨(m i X).2,(m j Y).2,(m j Y).1.trans fK,?_⟩;rw[GJ v p.2.2.1.1 (m i X).1,dY,gE];unfold bE;positivity
 let m(a:gS n) (z:a∈(dA b k (x-1) H M K r).C):a.1∈chosen b k (x-1) H:=by change a∈lZ (AT b k (x-1) H M K) K (b-1) r (iU b H) at z;exact(Z.1 (Z.1 z).2.1).1
 have⟨u,g⟩:=Z.1 (m i X);have⟨v,_⟩:=Z.1 (m j Y);refine⟨(Z.1 u).2.1,(Z.1 v).2.1,gw.1 (Z.1 v).1,?_⟩;refine aM (aB.2 (aC ?_)) g.2;intro W w;simpa only[qH,Z] using w
def GM(b k:Nat)(H:Ac n)(j:Nat)(r:fB):=
 let c:=b-1;let M:=n-b*j
 Gs (AW b k H j r) (AG H j) (k-j) c r (gR H)
  ((1-N (-1000000))*M) (O 2+2*dD c r/d n)
  (2*((r c:I)/nu #(cC H) c)+2*n/AS c)
def GN(b k:Nat)(y:I)(H:Ac n)(M K:Nat)(r:fB):=
 Gs (dA b k y H M K r) (AT b k y H M K) K (b-1) r (iU b H)
  (98/100*(M:I)) (O 2+bE n (-45/100)) 0
lemma GO(u:mI b k H j r):
  let T:=AW b k H j r
  (∑i∈T.C,T.raw i)<=T.norm:=by unfold AW;dsimp only;rw[aT];apply Gu;intro A hA;let l:=FX u hA;rw[De,aD];apply J _ (iB _).le;let h:=u.2.2.2.2.2.2.1;refine(aB.2 (jG ..)).trans_eq ?_;rw[<-l];exact(L40_s2 h.1 (h.2.1.trans l.symm)).1
lemma GP(u:fQ b k y H M K r):
  let T:=dA b k y H M K r
  (∑i∈T.C,T.raw i)<=T.norm:=by unfold dA;dsimp only;rw[aT];apply Gu;intro A hA;exact Gx _ (iB _).le (Z.1 hA).2.1 u.2.2.2.2.2.1
lemma GQ(Z:2<=b-1)(u:mI b k H j r)
  (z:GM b k H j r):(AW b k H j r).FarSum:=by
 unfold GM at z;dsimp only at z;refine Gv z rfl (λ _ _=>Iff.rfl)
  (λ _=>(iB _).le) (λ _ _=>(iB _).le) (GO u) Z ?_ ?_
 ·let l:0<=O 2:=qL
  let e:=(fR u.2.2.2.2.2.2.1 (by omega)).2.2.1;unfold d;positivity
 unfold nu d AS;positivity
lemma GR(Z:2<=b-1)(u:fQ b k y H M K r)
  (z:GN b k y H M K r):(dA b k y H M K r).FarSum:=by
 refine Gv z rfl (λ _ _=>Iff.rfl)
  (λ _=>EA (ak (iB _).le (Gw ..)) (qt ..))
  (λ _ _=>(iB _).le) (GP u) Z ?_ EL
 let l:0<=O 2:=qL;unfold bE;positivity
def rB:=Reg λ n b x=>∀k (H:Ac n),kU n k->
 (dE b H).Nonempty->
 (x<=996/1000->∀j r,mI b k H j r->GM b k H j r)∧
 (996/1000<x->∀M K r,fQ b k (x-1) H M K r->GN b k (x-1) H M K r)
def uH:=Each λ _ _ _ T=>∀i∈T.C,(∑j∈T.C with T.near i j,GF i.2 j.2)<=T.cap
lemma yA(h:rB)(z:uH):Overlaps:=by
 filter_upwards[h,z] with n a w;intro b x p k H T t;refine⟨?_,GG t (w b x p k H T t)⟩;let Z:2<=b-1:=by
  let y:(3:I)<=b:=by linarith[p.bL.1,(dN p.big).1]
  have:3<=b:=by exact_mod_cast y
  omega
 let v:=a b x p k H t.2.1 t.2.2.1;rcases t.2.2.2 with ⟨l,j,r,u,rfl⟩|⟨l,M,K,r,u,rfl⟩
 ·exact GQ Z u (v.1 l _ _ u)
 exact GR Z u (v.2 l _ _ _ u)
end
namespace XR
section
variable {α β γ:Type}{s:Finset α}{f:α->I}
def qC(s:Finset α)(f:α->I):=1<∑i∈s,N (f i)
lemma qC.get(h:qC s f):s.Nonempty:=by by_contra! z;norm_num[qC,z] at h
lemma qC.pay(h:qC s f)(a:α->β)(B:Finset β)(l:β->I)(d:I)
 (m:∀i∈s,a i∈B) (z:(∑v∈B,N (-l v))<=N d):
 ∃t⊆s,(∀i∈t,∀j∈t,a i=a j)∧qC t λ i=>f i+(d+l (a i)):=by
 by_contra! p;apply h.not_ge;rw[<-hH (show lX a s B from λ _=>m _)];refine aM (b:=∑v∈B,N (-l v)*N (-d)) (aE ?_) ?_
 ·intro v hv
  let b:=p (s.filter λ i=>a i=v) (aJ ..)
   λ i u j w=>(Z.1 u).2.trans (Z.1 w).2.symm
  unfold qC at b;rw[<-lB,show -l v+ -d= -(d+l v) by ring,nh,<-eZ,dC (iB _),Dp];refine aM (gN (aX rfl ?_)) (not_lt.1 b);intro i u;simp only[<-lB,(Z.1 u).2]
 rw[<-Dp,nh,<-es,Ex (iB _)];exact z
lemma qC.many(h:qC s f)(a:α->γ->β)(V:Finset γ)(B:γ->Finset β)
 (l:γ->β->I)(d:γ->I) (m:∀i∈s,∀v∈V,a i v∈B v)
 (z:∀v∈V,(∑w∈B v,N (-l v w))<=N (d v)):
 ∃t⊆s,(∀i∈t,∀j∈t,∀v∈V,a i v=a j v)∧
 qC t λ i=>f i+∑v∈V,(d v+l v (a i v)):=by
 induction V using dH generalizing s f with
 | empty=>exact⟨s,Subset.rfl,by simp,by simpa⟩
 | @insert v V hv ih=>
  have⟨u,r,p,b⟩:=h.pay (λ i=>a i v) (B v) (l v) (d v)
   (λ i y=>m i y _ (iZ ..)) (z _ (iZ ..))
  have⟨t,w,q,c⟩:=ih b (λ i y x e=>m i (r y) x (kM e))
   λ x e=>z x (kM e)
  refine⟨t,w.trans r,λ i y j k x e=>?_,by simpa only[Dk hv,Ei] using c⟩;rcases gM.1 e with rfl|e
  ·exact p i (w y) j (w k)
  exact q i y j k x e
lemma q5(B:Finset β)(l:I):
 (∑v∈B.powerset,N (-((#v:I)*l)))<=N (#B*N (-l)):=by let w:=(Fv (s:=B) (f:=λ _=>N (-l)));simp only[kB,<-DB,mH] at w;rw[<-w,DB];exact kI (by positivity) (by rw[kV];exact fg _) _
variable {n b k K M:Nat}{H P Q D E0:Ac n}{U V:Y n}{x:I}
def GS(D E0:Ac n):=(D\E0)∪((E0\D)\Gy D E0)
def qM(b:Nat)(D:Ac n):=D∪D.biUnion (λ U=>U.powersetCard b)
def sz(b:Nat)(D:Ac n):=ev D∧∀U∈D,b<=#U∧#U<=b+1
lemma uq(h:ev D)(u:U∈D)(v:V∈D){i:Fin n}(a:i∈U)(d:i∈V):U=V:=by by_contra ne;exact bg.1 (h u v ne) a d
lemma us(h:ev D):#(fz D)=∑U∈D,#U:=
 iC (h:(D:Set (Y n)).PairwiseDisjoint id)
lemma sb(Z:2<=b)(h:sz b D):#(qM b D)<=2*n:=by
 let w:(∑U∈D,#U)<=n:=by rw[<-us h.1];exact gA _ |>.trans_eq (kW n)
 let a:∀U∈D,1<=#U:=λ U u=>aM (by omega) (h.2 U u).1
 let c:#D<=n:=aM (by simpa using aE a) w;rw[lE];refine(dK ..).trans (kD c (ek.trans ((aE ?_).trans w)));intro U u;rw[aP];let z:=h.2 U u;rcases (by omega:#U=b∨#U=b+1) with e|e
 ·rw[e,Bw];omega
 rw[e,Nat.choose_succ_self_right]
lemma pt(Y:2<=b)(p:sz b D)(q:sz b E0)
 (c:#D=#E0) (e:#(cC D)=#(cC E0)):
 GS D E0⊆qM b D∧#(GS D E0)<=3*#(Gy D E0):=by
 let A:=(E0\D)\Gy D E0;let B:=(D\E0).filter λ U=>b<#U;let a(U) (u:U∈A):#U=b∧∃V∈B,U⊆V:=by
  have⟨t,r⟩:=ag.1 u;have⟨s,w⟩:=ag.1 t;have⟨V,v,j⟩:=of_not_not (λ y=>r (Z.2 ⟨s,y⟩));let l:=card_lt_card (show U⊂V from ⟨j,λ f=>w ((Subset.antisymm j f).symm▸v)⟩);have:=p.2 V v;have:=q.2 U s;refine⟨by omega,V,Z.2 ⟨ag.2 ⟨v,?_⟩,by omega⟩,j⟩
  intro z;have⟨i,hi⟩:=cZ.1 (by omega:0<#U);exact l.ne (bZ card (uq q.1 s z hi (j hi)))
 constructor
 ·apply mN (aO.trans fK)
  intro U u;have⟨r,V,v,j⟩:=a U u;exact cF _ (bN.2 ⟨V,(ag.1 (Z.1 v).1).1,
   ah.2 ⟨j,r⟩⟩)
 let t:#A<=#B:=by
  choose! f l w using λ U u=>(a U u).2
  apply lI f (λ U=>l U);intro U u V v m;let j:=(ag.1 (ag.1 v).1).1;by_contra ne;let z:=aC (mN (w U u) (m.symm▸w V v));rw[cQ (q.1 ((ag.1 (ag.1 u).1).1) j ne),(a U u).1,(a V v).1] at z;have:=p.2 _ (ag.1 (Z.1 (l U u)).1).1;omega
 let f:Gy D E0⊆E0\D:=by intro U u;have⟨v,y⟩:=Z.1 u;exact ag.2 ⟨v,λ w=>y ⟨U,w,Subset.rfl⟩⟩
 let l:#(D\E0)=#(E0\D):=by rw[kH,kH,cU,c]
 let d:#(fz D)=#(fz E0):=by
  let w:#(fz D)<=n:=by simpa using gA (fz D)
  let y:#(fz E0)<=n:=by simpa using gA (fz E0)
  simp only[cC,dV (bT _),bB] at e;omega
 rw[us p.1,us q.1] at d;let y:(∑U∈D\E0,#U)=∑U∈E0\D,#U:=by
  let z(X Y0:Ac n):(∑U∈X\Y0,#U)+(∑U∈X∩Y0,#U)=∑U∈X,#U:=by rw[<-kX (by exact bg.2 λ _ u t=>(ag.1 u).2 (aR.1 t).2)];congr 1;ext;simp
  exact Nat.add_right_cancel ((z D E0).trans (by rw[d,cU];exact(z E0 D).symm))
 let v:#(D\E0)*b+#B<=∑U∈D\E0,#U:=by
  simpa[B,aH,jM] using aE (s:=D\E0)
   (f:=λ U=>b+if b<#U then 1 else 0) (g:=card) (λ U u=>by
    have:=p.2 U (ag.1 u).1;split<;>omega)
 let r:(∑U∈E0\D,#U)<=#(E0\D)*b+#(Gy D E0):=by
  simpa[aH,jM,fJ.2 f] using aE
   (s:=E0\D) (f:=card) (g:=λ U=>b+if U∈Gy D E0 then 1 else 0) (λ U u=>by
    have:=q.2 U (ag.1 u).1;split
    ·omega
    exact(a U (ag.2 ⟨u,by assumption⟩)).1.le)
 rw[l,y] at v;let u:=dV f;change #A=_ at u;refine(dK ..).trans ?_;change #(D\E0)+#A<=_;omega
def qg(U V:Y n):=3*L n<=2*(#(U∩V):I)
def tc(U V:Y n):=if qg U V then U∩V else ∅
def lk(P:Ac n)(F:Y n->Y n):=gr F P∧∀U∈P,∀V∈P,qg U (F V)->U=V
def nw(P:Ac n):=ev P∧∀U∈P,(#U:I)<3*L n
lemma ho(p:nw P)(a:(#U:I)<3*L n){W:Y n}
 (v:V∈P) (w:W∈P) (i:qg U V)(j:qg U W):V=W:=by
 by_contra h;let e:=aC (mN aN aN:
   (U∩V)∪(U∩W)⊆U)
 rw[cQ ((p.1 v w h).mono cO cO)] at e;unfold qg at *;have:(#(U∩V):I)+#(U∩W)<=#U:=by exact_mod_cast e
 linarith
lemma qF(p:nw P)(q:nw Q)(e:#P=#Q):
 ∃F:Y n->Y n,P.image F=Q∧lk P F:=by
 induction P using Finset.strongInductionOn generalizing Q with
 | _ P ih=>
  by_cases y:P=∅
  ·simp[y] at e
   have:=gx.1 e.symm;subst P Q;exact⟨id,rfl,λ _ _ _ _ h=>h,by simp⟩
  have⟨U,u,V,v,c⟩:∃U∈P,∃V∈Q,(∃X∈P,∃Y0∈Q,qg X Y0)->qg U V:=by
   by_cases h:∃X∈P,∃Y0∈Q,qg X Y0
   ·have⟨U,u,V,v,r⟩:=h
    exact⟨U,u,V,v,λ _=>r⟩
   have⟨X,i⟩:=nonempty_iff_ne_empty.2 y;have⟨Y0,j⟩:=cZ.1 (e▸cZ.2 ⟨_,i⟩);exact⟨X,i,Y0,j,λ z=>(h z).elim⟩
  have sub {D:Ac n} (d:nw D) (U):nw (D.erase U):=
   ⟨λ _ i _ j=>d.1 (CB i) (CB j),
    λ _ i=>d.2 _ (CB i)⟩
  have⟨F,f,h,k⟩:=ih _ (erase_ssubset u) (sub p U) (sub q V)
   (by rw[eB u,eB v,e])
  let m(X) (i:X∈P.erase U):F X≠V∧F X∈Q:=
   eW.1 (f▸hS F i)
  let Z:=λ X=>if X=U then V else F X;let g(X) (i:X∈P.erase U):Z X=F X:=bA (eW.1 i).1;refine⟨Z,?_,?_,?_⟩
  ·rw[<-kv u,image_insert,Cl g,f,show Z U=V from aZ rfl,kv v]
  ·intro X i Y0 j
   by_cases a:X=U<;>by_cases b:Y0=U<;>simp only[Z,a,b,EE,if_false]
   ·simp
   ·exact λ e=>((m Y0 (eW.2 ⟨b,j⟩)).1 e.symm).elim
   ·exact λ e=>((m X (eW.2 ⟨a,i⟩)).1 e).elim
   exact h (eW.2 ⟨a,i⟩) (eW.2 ⟨b,j⟩)
  intro X i Y0 j;by_cases b:Y0=U
  ·subst Y0
   rw[show Z U=V from aZ rfl];intro t;exact ho p (q.2 V v) i u (by simpa[qg,cU] using t) (by simpa[qg,cU] using (c ⟨_,i,_,v,t⟩))
  let o:=eW.2 ⟨b,j⟩;rw[g Y0 o];intro t;by_cases a:X=U
  ·subst X
   have⟨s,d⟩:=m Y0 o;exact(s (ho q (p.2 _ u) d v t (c ⟨_,u,_,d,t⟩))).elim
  exact k _ (eW.2 ⟨a,i⟩) _ o t
variable {F:Y n->Y n}
lemma GU(h:lk P F):cores P (P.image F)=∑U∈P,(#(tc U (F U)):I):=by
 rw[cores,Dr];apply aX rfl;intro U u;rw[gV h.1,iO U u]
 ·simp only[tc,qg]
  split<;>simp_all only[dY,gE,ite_true,ite_false]
 intro V v ne;exact bA (λ a=>ne (h.2 U u V v a).symm)
def q1(P:Ac n)(v:Fin n):=if h:∃U∈P,v∈U then h.choose else (∅:Y n)
lemma re(p:ev P)(u:U∈P){v:Fin n}(w:v∈U):q1 P v=U:=by let h:∃U∈P,v∈U:=⟨U,u,w⟩;rw[q1,Er h];exact uq p h.choose_spec.1 u h.choose_spec.2 w
def zG(P:Ac n)(F:Y n->Y n)(v:Fin n):=
 if h:∃U∈P,v∈F U then h.choose else ∅
def GV(P:Ac n)(F:Y n->Y n)(v:Fin n):Y n ⊕ Fin n:=
 let U:=zG P F v
 if h:∃w∈q1 P v∩F U,w<v then .inr h.choose else .inl U
def fv(P:Ac n)(F:Y n->Y n):=P.biUnion λ U=>F U\tc U (F U)
lemma tk(U V:Y n):tc U V⊆U∩V:=by unfold tc;split;simp;simp
def q7(P:Ac n)(F:Y n->Y n):=(P:Set (Y n)).PairwiseDisjoint F
lemma GW(p:q7 P F)(i:U∈P)(j:V∈P){v:Fin n}(a:v∈F U)(b:v∈F V):U=V:=
 byContradiction λ e=>bg.1 (p i j e) a b
lemma qU(p:q7 P F)(i:U∈P){v:Fin n}(a:v∈F U):
 GV P F v=Sum.inl U ∧ (¬∃w∈q1 P v∩F U,w<v) ∨
 ∃w∈q1 P v∩F U,w<v∧GV P F v=Sum.inr w:=by
 let h:∃U∈P,v∈F U:=⟨_,i,a⟩;let e:zG P F v=U:=by rw[zG,Er h];exact GW p h.choose_spec.1 i h.choose_spec.2 a
 unfold GV;simp only[e];by_cases k:∃w∈q1 P v∩F U,w<v
 ·rw[Er k]
  exact Or.inr ⟨_,k.choose_spec.1,k.choose_spec.2,rfl⟩
 rw[Ep k];exact Or.inl ⟨rfl,k⟩
lemma cf(p:q7 P F):fv P F=fz (P.image F)\P.biUnion (λ U=>tc U (F U)):=by
 ext v;simp only[fz,fv,id_eq,ag,bN];constructor
 ·rintro⟨U,u,a,y⟩
  refine⟨⟨_,hS F u,a⟩,?_⟩;rintro⟨V,j,k⟩;rw[GW p u j a (aR.1 (tk _ _ k)).2] at y;exact y k
 rintro⟨⟨V,j,a⟩,w⟩;obtain⟨U,u,rfl⟩:=bG.1 j;exact⟨_,u,a,λ h=>w ⟨_,u,h⟩⟩
lemma GX{Z:Y n->Y n}(p:q7 P F)(q:q7 P Z)
 (h:∀U∈P,tc U (F U)=tc U (Z U))(e:fv P F=fv P Z)
 (z:∀v∈fv P F,GV P F v=GV P Z v):∀U∈P,F U⊆Z U:=by
 suffices ∀v,∀U∈P,v∈F U->v∈Z U from λ U i v=>this v U i;intro v
 induction v using WellFoundedLT.induction with
 | ind v ih=>
  intro U u a;by_cases i:v∈tc U (F U)
  ·rw[h U u] at i
   exact(aR.1 (tk _ _ i)).2
  let y:v∈fv P F:=bN.2 ⟨_,u,ag.2 ⟨a,i⟩⟩;have⟨V,j,b⟩:=bN.1 (e▸y:v∈fv P Z);let k:=(ag.1 b).1;let c:=z v y;suffices U=V by rwa[this]
  rcases qU p u a with ⟨r,_⟩|⟨w,l,t,r⟩<;>
   rcases qU q j k with ⟨s,_⟩|⟨x,m,d,s⟩<;>simp[r,s] at c
  ·exact c
  subst x;exact GW q u j (ih _ t U u (aR.1 l).2) (aR.1 m).2
def cost(K:Nat)(A:Ac n)(w:I):Y n ⊕ Fin n->I
 | .inl U=>O K+if U∈A then -w else 8
 | .inr _=>0.01*O n
def bl(P:Ac n)(F:Y n->Y n):=P.filter λ U=>tc U (F U)=∅
def bn(n:Nat)(w:I):=1.999*L n*(w+11.99)-3
lemma qP(p:ev P)(h:lk P F)(q:q7 P F)(u:U∈P)
 (l:1.999*L n<=#(F U)) (b:10^16<=O n)(k:0.99*O n<=O K)
 {w:I} (r:0<=w) (s:w<=0.1*O n):
 let A:=bl P F;let T:=tc U (F U);let X:=F U\T
 (∑v∈X,(0.005+cost K A w (GV P F v)))+
 ((∑W∈P,d #(W∩F U))+(if ¬FY (F U) P then 4 else 0))*O 2<=
 d #T*O 2+(#(F U)-(#T:I))*(O K+12)-
  (if U∈A then bn n w else 0):=by
 intro A T X;let y:=cost K A w (Sum.inl U);let g:=λ v=>y-cost K A w (GV P F v);let a:0.75*O n<=y-0.01*O n:=by simp only[y,cost];split<;>linarith
 let j(v) (i:v∈X):0<=g v:=by
  rcases qU q u (ag.1 i).1 with ⟨e,_⟩|⟨x,_,_,e⟩
  ·simp[g,e,y]
  unfold g;rw[e,cost];linarith
 let m:∑W∈P,d #(W∩F U)*O 2<=
   ∑W∈P,((if U=W then d #T*O 2 else 0)+∑v∈W∩X,g v):=by
  apply aE;intro W i;let z:0<=∑v∈W∩X,g v:=Dq λ v e=>j _ (aR.1 e).2;by_cases d':qg W (F U)
  ·obtain rfl:W=U:=h.2 W i U u d'
   simp only[T,tc,aZ d',EE];exact bJ z
  let c:W∩F U⊆W∩X:=by
   intro v hv;have⟨e,f⟩:=aR.1 hv;refine aR.2 ⟨e,ag.2 ⟨f,?_⟩⟩;unfold T tc;split
   ·rename_i y'
    intro t;exact d' ((uq p u i (aR.1 t).1 e)▸y')
   simp
  refine aM ?_ (ej (show 0<= if U=W then d #T*O 2 else 0 by
    unfold d;split<;>positivity))
  by_cases t:(W∩F U).Nonempty
  ·let B:=W∩F U
   let x:=B.min' t;let b':x∈B:=min'_mem _ _;let y':(#B:I)*O 2<=1.5*O n:=by let t':2*(#B:I)<3*L n:=jI d';linarith[(dN b).2.2.2.2,J t'.le (lA (by norm_num:(1:I)<=2))]
   let v:∑_v∈B.erase x,0.75*O n<=∑v∈W∩X,g v:=by
    refine aM (aE ?_) (ao
     ((fV x B).trans c) (λ v i _=>j _ (aR.1 i).2))
    intro v i';have⟨o,f⟩:=eW.1 i';have⟨e,f'⟩:=aR.1 f;rcases qU q u f' with ⟨_,m'⟩|⟨_,_,_,e'⟩
    ·rw[re p i e] at m'
     exact(m' ⟨_,b',EP (min'_le _ v f) (Ne.symm o)⟩).elim
    unfold g;rw[e',cost];exact a
   refine aM ?_ v;rw[De,aD,eB b',gX (cZ.2 t),kj,
    d,cG]
   let i':(1:I)<=#B:=by exact_mod_cast (cZ.2 t:1<=#B)
   change(#B:I)*_ /2*_<=_;linarith[J y' (FD.2 i')]
  rw[gT.1 t];simpa[d] using z
 simp only[aH,sum_ite_eq,u,EE] at m;rw[<-sum_biUnion
  (show(P:Set (Y n)).PairwiseDisjoint (λ W=>W∩X) from λ _ i _ j e=>(p i j e).mono aN aN),
  <-Dp] at m
 let o:=(m.trans (Ek EL (ao
  (show(P.biUnion λ W=>W∩X)⊆X from BJ.2 λ _ _=>cO)
  (λ v i _=>j v i))))
 let tc:T⊆F U:=(tk ..).trans cO;let xc:(#X:I)=#(F U)-(#T:I):=by rw[show X=F U\T from rfl,dV tc,gX (aC tc)]
 simp only[g,y,bC,De,aD] at o;rw[cost] at o;rw[aH,De,aD,<-xc];by_cases e:U∈A
 ·rw[aZ e] at o ⊢
  let ex:X=F U:=by simp[X,T,(Z.1 e).2]
  unfold bn;split<;>rw[ex] at o ⊢<;>linarith[hI,J l
    (by linarith:0<=w+11.99),Av (α:=I) #(F U)]
 rw[bA e] at o ⊢;split
 ·rename_i v
  let i:1<=(#X:I):=by
   suffices X.Nonempty by exact_mod_cast (cZ.2 this:1<=#X)
   by_contra! y;exact v ⟨U,u,(eE.1 y).trans ((tk ..).trans aN)⟩
  linarith[hI]
 linarith[Av (α:=I) #X]
def qS(n:Nat)(D:I)(s t:Nat):I:=
 if t=0 then D else if t=s then 0 else (0.94+0.01*((s:I)-t))*O n
def qX(w:I):I:=0.58+0.001*w
def qJ(n s:Nat):=1.9998*L n<=s∧(s:I)<=2.0002*L n
def qj(M K:Nat)(w:I)(s:Nat):=(M:I)/K*(1.3-0.96*w-((s:I)-M/(K:I))*O 2/2)
lemma GY{s t:Nat}{D w:I}(b:10^16<=O n)(h:qJ n s)
 (a:t<=s) (l:t≠0->3*L n<=2*(t:I))(k:O K<=O n)
 (U:O K<=((M:I)/K-1)*O 2/2+0.695)
 (p:1.9998*L n<=(M:I)/K) (q:(M:I)/K<=2.0002*L n)
 (i:0<=w) (j:w<=0.1*O n) (e:D<=10*w)(r:w=D∨w=0.1*O n):
 qS n D s t+((s:I)-t)*(O K+12+qX w)+(d t-d s)*O 2<=
 if t=0 then bn n w-4+(if w=D then qj M K w s else 0) else 0:=by
 let u:0<=O 2:=qL;have⟨o,_,_,_,z⟩:=dN b;have⟨f,g⟩:=h;let m:=J f u;rw[show 1.9998*L n*O 2=1.9998*O n by rw[aT,<-z]] at m;unfold qS qX d;rw[cG,cG];by_cases y:t=0
 ·simp only[y,EE,gE,N6,eL,zero_div]
  unfold bn;by_cases v:w=D
  ·rw[aZ v]
   unfold qj;let Y:0<=((s:I)-(M:I)/K)^2*O 2:=by positivity
   let X:=J U (Av s);linarith[J o i,J g i,J q i]
  rw[bA v];let W:=r.resolve_left v;let X:0.1*O n>=100:=by linarith
  let Y:=J (show O K-((s:I)-1)*O 2/2<=0.001*O n by
    linarith[hI]) (Av s)
  rw[<-W] at X;rw[show 0.001*O n=0.01*w by linarith] at Y;linarith[J o i,J g i,E X (by linarith:0<=L n)]
 simp only[bA y];split
 ·rename_i v
  rw[v];simp
 rename_i ne;let W:(t:I)+1<=s:=by exact_mod_cast (by omega:t+1<=s)
 let V:0<=(s:I)-t:=by linarith
 let T:=E (by linarith:O K+12+(0.58+0.001*w)+0.01*O n<=1.011*O n) V;by_cases v:s=t+1
 ·let Z:(s:I)=(t:I)+1:=by exact_mod_cast v
  rw[show(s:I)-t=1 by linarith];rw[Z];rw[Z] at m;linarith[hI]
 let Y:(t:I)+2<=s:=by exact_mod_cast (by omega:t+2<=s)
 let c:1.74*O n<=((s:I)+t-1)*O 2/2:=by let Z:=J (l y) u;rw[aT,<-z] at Z;linarith[hI]
 linarith[E c V,J Y (by linarith:0<=O n)]
lemma ds(b:10^16<=O n)(u:(#U:I)<=aV n)(D:I):
 (∑W∈U.powerset,N (-qS n D #U #(U\W)))<=
 N (N (-D)+N (-0.93*O n)):=by
 let Z:0<(n:I):=by linarith[(dN b).2.2.2.1]
 rw[aV,bE,mU Z] at u;let a:(#U:I)*N (-(0.01*O n))<=1:=by refine(J u (iB _).le).trans ?_;rw[<-lB,jH];linarith
 let v:=J (q5 U (0.01*O n)) (iB (-0.94*O n)).le;rw[<-lB] at v;let y:=v.trans (Dy.2 (show _<= -0.93*O n by linarith));refine aM (b:=∑W∈U.powerset,
    (((if W=U then N (-D) else 0)+(if W=∅ then (1:I) else 0))+
    N (-((#W:I)*(0.01*O n)))*N (-0.94*O n))) (aE ?_) ?_
 ·intro W w
  let t:=gw.1 w;by_cases e:W=U
  ·subst W
   simp only[sdiff_self,qS,EE];exact fG (bJ (by split<;>simp)) (by positivity)
  by_cases f:W=∅
  ·subst W
   let g:#U≠0:=by simpa[eq_comm] using e
   simp[qS,g,e];positivity
  let h:#(U\W)≠0:=λ z=>e (Subset.antisymm t (eE.1 (gx.1 z)));let j:#(U\W)≠#U:=by rw[dV t];have:=aC t;have:=cZ.2 (nonempty_iff_ne_empty.2 f);omega
  rw[qS,bA h,bA j,bA e,bA f,ir,ir,<-lB,
   dV t,gX (aC t)]
  exact gN (by ring_nf)
 rw[aH,aH,<-Dp];simp only[sum_ite_eq',gw,Subset.rfl,kq,EE];linarith[fg (N (-D)+N (-0.93*O n))]
def qD(P:Ac n)(v:Fin n):=P.disjSum (q1 P v)
lemma cd(q:q7 P F)(v)(i:v∈fv P F):GV P F v∈qD P v:=by
 have⟨U,u,a⟩:=bN.1 i;rcases qU q u (ag.1 a).1 with ⟨e,_⟩|⟨x,l,_,e⟩
 ·simpa[qD,e] using u
 simpa[qD,e] using(aR.1 l).1
lemma cs{A:Ac n}{w:I}(b:10^16<=O n)(p:∀U∈P,(#U:I)<=aV n)
 (k:0<(K:I)) (e:#P=K) (a:(#A:I)*N w<=K) (v):
 (∑i∈qD P v,N (-cost K A w i))<=N 0.005:=by
 rw[qD,sum_disjSum];let u:(#(q1 P v):I)<=N (O n*(1/1000)):=by
  unfold q1;split
  ·rename_i h
   simpa[aV,bE,mU (by linarith[(dN b).2.2.2.1]:0<(n:I))] using p _ h.choose_spec.1
  simp;positivity
 let X:N (-8)<=0.002:=by rw[nh,inv_le_iff_one_le_mul₀ (iB _),show(8:I)=(8:Nat)*(1:I) by norm_num,DB];linarith[kI (by norm_num:(0:I)<=2.7) (by linarith[DD]:2.7<=N 1) 8]
 let z:=J u (iB (-(0.01*O n))).le;rw[<-lB] at z;refine aM (Ek (b:=(∑U∈P,((if U∈A then N w / K else 0)+N (-8)/K))) (aE ?_)
  (show _<=0.002 by simpa[cost] using (z.trans ((Dy.2 (by linarith:O n*(1/1000)+ -(0.01*O n)<= -8)).trans X)))) ?_
 ·intro U _
  simp only[cost];split<;>rw[neg_add,lB,nh,DA k]<;>simp[es,cY];positivity
 rw[aH,De,aD,e,<-bv,De,aD,<-hJ,
  gZ _ k.ne']
 let c:(#(P.filter λ U=>U∈A):I)*N w/K<=1:=(Ex k).2
  ((J (aB.2 (aC (λ _ j=>(Z.1 j).2))) (iB _).le).trans a)
 linarith[fg 0.005]
structure qi (n M K:Nat):Prop where
 big:10^16<=O n
 kp:0<(K:I)
 lo:1.9998*L n<=(M:I)/K
 hi:(M:I)/K<=2.0002*L n
 kl:0.999*O n<=O K
 kh:O K<=O n
 km:O K<=((M:I)/K-1)*O 2/2+0.695
variable {r:fB}{R:Y n}
lemma q3(h:bs n b x)(p:nH n M K (b-1))(d:Ag n M K (b-1) r):
 qi n M K∧∀{R:Y n} {P:Ac n},P∈dF R K (b-1) r->
 ∀U∈P,qJ n #U∧(#U:I)<=aV n:=by
 let t:=stats h.big p;let k:=t.kp;have⟨l,a,j,_,_⟩:=dN h.big;let w:=t.low;let y:=t.high;rw[gX (by have:=(bw h).2.1;omega),kj] at w y;let lo:1.99985*L n<=(M:I)/K:=by linarith[h.bL.1]
 let hi:(M:I)/K<=2.00015*L n:=by linarith[h.bL.2]
 refine⟨⟨h.big,k,by linarith,by linarith,?_,?_,?_⟩,?_⟩
 ·let e:(n:I)<=(4*L n)*K:=by
   let v:85*(n:I)<=100*M:=by exact_mod_cast p.1
   linarith[(bW k).1 hi,Av (α:=I) n]
  let u:=gL (by linarith[h.big,(dN h.big).2.2.2.1]:(0:I)<n) e;rw[fj (by linarith) k.ne',fj (by norm_num) (by linarith)] at u;linarith[DR (by norm_num:(0:I)<=4),h.big]
 ·exact gL k (((Fm k).1 (by linarith:1<=(M:I)/K)).trans t.ml)
 ·let e:=gL (show(0:I)<1.99985*L n*K from lQ (by linarith) k)
    (((dC k).1 lo).trans t.ml)
  rw[fj (by linarith) k.ne',fj (by norm_num) (by linarith)] at e;let u:=(winScale h).2.2.2.2.2.2.1;rw[fj (by norm_num) (by linarith)] at u;let z:=cX (by norm_num:(0:I)<2/1.99985);rw[ko (by norm_num) (by norm_num)] at z;linarith[hI,J (Eg.1 p.2.2.2.1).1 (lA (by norm_num:(1:I)<=2))]
 intro R P X U i;let X:=qc X;let f:=X.1.2.2.2.2 U i;let g:=fo.2 f;have⟨u,v⟩:=Eg.1 (d.2.2.1 _ g (by rw[<-X.2 _ g];exact cZ.2 ⟨_,Z.2 ⟨i,rfl⟩⟩));let e:sqrt (L n)<=L n/10^6:=by nlinarith[(winScale h).1,(winScale h).2.1]
 exact⟨⟨by linarith,by linarith⟩,(aB.2 (f.2.trans (cJ ..))).trans h.small.2.1⟩
def pa(n:Nat)(z:I):=0.52*O n+z
def pb(n:Nat)(z:I):=0.003*O n+z
def zA(n:Nat)(z:I):=N (-z)+N (-0.93*O n)
lemma oh{z w m:I}{B J0 Y0 A:Ac n}(h:bs n b x)(t:qi n M K)
 (V:0<=z) (W:z<=O n) (i:0<=w)(j:z<=10*w)
 (u:(K:I)*N (-z)<=#A+1) (l:(#B:I)<=N (1.515*O n))
 (y:#Y0<=2*n) (a:0.32*b*((#J0:I)-bE n (6/100))<=m) (r:#E0<=3*#J0)(mp:0<=m):
 O ((K:I)+1)+K*zA n z+
 (#B*N (-pa n z)+#J0*pa n z)+
 (#Y0*N (-pb n z)+#E0*pb n z) <=
 bE n (1/10)+m*qX w+4*#A:=by
 let d:=h.big;let Z:0<(n:I):=by linarith[(bw h).1]
 let Y(s:I) (v:s<=O K-z):N s<=#A+1:=by refine(Dy.2 v).trans ?_;rwa[Fz,lB,DA t.kp]
 let g:=(J l (iB (-pa n z)).le);rw[<-lB] at g;let U:=g.trans (Y _ (by unfold pa;linarith[t.kl]));let e:(#Y0:I)<=N (1.001*O n):=by
  let f:(#Y0:I)<=2*n:=by exact_mod_cast y
  rw[show 1.001*O n=0.001*O n+O n by ring,lB,DA Z];exact f.trans (J (by linarith[fg (0.001*O n)]) Z.le)
 let f:=J e (iB (-pb n z)).le;rw[<-lB] at f;let T:=f.trans (Y _ (by unfold pb;linarith[t.kl]));let c:0.92*O n<=0.32*b:=by
  linarith[(dN d).2.2.2.2,E hI.le
   (by linarith[(dN d).1]:0<=L n),h.bL.1]
 let q:pa n z+3*pb n z<=0.32*b*qX w:=by unfold pa pb qX;linarith[E d i,J c i]
 let X:(#E0:I)<=3*#J0:=by exact_mod_cast r
 let o:=(J X (by unfold pb;linarith:0<=pb n z));let p:=(J a (by unfold qX;linarith:0<=qX w));let kl:O ((K:I)+1)<=2*O n:=by
  let u:1<=(K:I):=by exact_mod_cast (P6 t.kp:1<=K)
  let a:=gL (by positivity:0<(K:I)+1) (by linarith:(K:I)+1<=2*K);rw[fj (by norm_num) t.kp.ne'] at a;linarith[t.kh,hI]
 let big:2*O n+3+(K:I)*N (-0.93*O n)+
  bE n (6/100)*(pa n z+3*pb n z)<=bE n (1/10):=by
  rw[bE,bE,mU Z,mU Z];let g:(K:I)*N (-0.93*O n)<=N (0.08*O n):=by rw[<-DA t.kp,<-lB,Dy];linarith[t.kh]
  let q:=E (by unfold pa pb;linarith:pa n z+3*pb n z<=5*O n) (iB (O n*(6/100))).le;rw[show O n*(1/10)=0.08*O n+0.02*O n by ring,lB];let S:=E (show 10*O n<=N (0.02*O n) by
    let e:=kI (by linarith:0<=0.01*O n+1) (fg _) 2;rw[pow_two (N _),<-lB,show 0.01*O n+0.01*O n=0.02*O n by ring] at e;nlinarith) (iB (0.08*O n)).le
  let e:=fg (0.08*O n);linarith[bH (O n),E (by linarith:1<=N (0.08*O n)) (by linarith:0<=O n),J (Dy.2 (by linarith:O n*(6/100)<=0.08*O n)) (by linarith:0<=O n),
   J (by linarith:1<=O n) (iB (0.08*O n)).le]
 unfold zA;let g:((#J0:I)-bE n (6/100))*(pa n z+3*pb n z)<=m*qX w:=by
  rcases jC 0 ((#J0:I)-bE n (6/100)) with e|e
  ·linarith[E q e]
  exact(fU e (by unfold pa pb;linarith)).trans
   (ak mp (by unfold qX;linarith))
 linarith[Av (α:=I) #A]
def qK(P Q:Ac n):=((∑i∈P×ˢQ,d #(Gc i))+4*#(Gy P Q)-#(G Q))*O 2
def qR(U:Y n)(F:Y n->Y n):=U\tc U (F U)
variable {z w:I}
lemma qs(h:lk P F)(q:q7 P F)(t:qi n M K)(p:ev P)
 (l:∀U∈P,qJ n #U) (S:∀U∈P,qJ n #(F U))
 (e:#(fz P)=M) (W:#(fz (P.image F))=M)
 (g:(#(G (P.image F)):I)=∑U∈P,d #U)
 (R:∀A⊆P,0<FT K A->FT K A<=0.021->
  FT K A*(O (FT K A)+1.3)-weightOffset M K A/2<=0.04*FT K A*O (FT K A))
 (y:0.98*M<cores P (P.image F)) (i:0<=w) (j:w<=0.1*O n)(a:z<=10*w)
 (r:w=z∨w=0.1*O n) (k:(bl P F).Nonempty->z= -O (FT K (bl P F))):
 let A:=bl P F;let m:=(M:I)-cores P (P.image F)
 qK P (P.image F)+m*qX w+4*#A+
 (∑U∈P,qS n z #U #(U\qR U F))+
 (∑v∈fv P F,(0.005+cost K A w (GV P F v)))<=0:=by
 intro A m;let T:=(dN t.big).1;let u:(∑U∈P,(#U:I))=M:=by exact_mod_cast ((us p).symm.trans e)
 let v:(∑U∈P,(#(F U):I))=M:=by rw[fz,show(P.image F).biUnion id=P.biUnion F by ext;simp,iC q] at W;exact_mod_cast W
 let c:=GU h;let b:(∑U∈A,if w=z then qj M K w #U else 0)<=0:=by
  by_cases o:A.Nonempty
  ·let x:1.9998*L n*#A<=m:=by
    let f(U) (j:U∈P):(if tc U (F U)=∅ then 1.9998*L n else 0)
        <=(#U:I)-#(tc U (F U)):=by
     split
     ·rename_i f
      simpa[f] using(l U j).1
     exact FD.2 (aB.2 (aC ((tk ..).trans aN)))
    let s:=aE f;rw[<-bv,De,aD,bC,u,<-c,cY] at s;exact s
   let b:FT K A<=0.021:=by apply(bW t.kp).2;apply gs _ (by linarith:0<1.9998*L n);unfold m at x;linarith[(bW t.kp).1 t.hi,J T t.kp.le,t.kp]
   by_cases e:w=z
   ·let f:=R A (aJ ..) (kL (eJ.2 (cZ.2 o)) t.kp) b
    rw[e,k o];simp only[qj,EE,<-CK,bC,De,aD,
     <-lS,<-Dp]
    apply Fb (by positivity);unfold weightOffset FP at f;unfold FT at f ⊢;rw[<-Dp] at f;field_simp [t.kp] at f ⊢;linarith
   simp[e]
  simp[gT.1 o]
 let X(U) (f:U∈P):qS n z #U #(U\qR U F)+
   ((#U:I)-#(tc U (F U)))*(O K+12+qX w)+
   (d #(tc U (F U))-d #U)*O 2<=
   if tc U (F U)=∅ then bn n w-4+(if w=z then qj M K w #U else 0) else 0:=by
  let s:tc U (F U)⊆U:=(tk ..).trans aN;rw[show U\qR U F=tc U (F U) by ext;simp[qR];grind];simpa only[gx] using GY (t:=#(tc U (F U))) t.big (l U f)
   (aC s) (by unfold tc;split;exact λ _=>‹qg U (F U)›;simp)
   t.kh t.km t.lo t.hi i j a r
 let Q:=aE X;rw[<-bv,aH,aH,<-Dp,<-Dp,bC,
  bC,u,<-c,aH,De,aD] at Q
 let V:=aE (λ U f=>qP (K:=K) p h q f (by linarith[(S U f).1])
  t.big (by linarith[t.big,t.kl]) i j)
 rw[aH,<-Dp,aH,<-bv,De,aD,bC,aH,
  <-Dp,<-Dp,bC,v,<-c,<-bv,De,aD,
  <-sum_biUnion (show(P:Set (Y n)).PairwiseDisjoint
   (λ U=>F U\tc U (F U)) from λ _ i _ j e=>(q i j e).mono aO aO)] at V
 rw[show(P.filter λ U=>U∈bl P F)=bl P F by ext;simp[bl]] at V;unfold m qK;rw[g,Dr,fE,gV h.1,Gy,filter_image,eY (λ _ i _ j=>h.1 (Z.1 i).1 (Z.1 j).1)];unfold fv at *;unfold A at *;unfold bl at *;unfold Gc;linarith
lemma GZ{t:Finset α}(h:qC t f)(u:∀i∈t,∀j∈t,i=j):
 ∃i∈t,0<f i:=by have⟨i,r⟩:=h.get;let e:t={i}:=eq_singleton_iff_unique_mem.2 ⟨r,λ j v=>u j v i r⟩;exact⟨_,r,by simpa[qC,e] using h⟩
variable {T:Ak n}
lemma qe(g:bs n b x)(h:route n b x k H T){B:Ac n}
 (l:(#B:I)<=N (1.515*O n))
 (p:nH n M K (b-1))(d:Ag n M K (b-1) r)
 (mem:∀i∈T.C,i.1⊆B∧sz b i.1∧#i.1+K=k∧#(cC i.1)=M∧
 i.2∈dF (cC i.1) K (b-1) r)
 (near:∀i j,T.near i j->0.98*M<cores i.2 j.2)
 (cap:T.cap=N (bE n (1/10))) (i)(hi:i∈T.C):
 (∑j∈T.C with T.near i j,GF i.2 j.2)<=T.cap:=by
 let P:=i.2;let S:=T.C.filter (T.near i);have⟨t,a⟩:=q3 g p d;let y(j) (u:j∈T.C):nw j.2∧#j.2=K∧fz j.2=cC j.1:=by let s:=(mem j u).2.2.2.2;let v:=qc s;let m:=v.1.2;exact⟨⟨m.1,λ U v=>by linarith[(a s U v).1.2,(dN g.big).1]⟩,m.2.2.1,m.2.1⟩
 have⟨q,c,e⟩:=y i hi;have⟨_,o,x',m,s⟩:=mem i hi;let r'(j) (u:j∈S):=mem j (Z.1 u).1;let w'(j) (u:j∈S):=y j (Z.1 u).1
 choose! F eq link using λ j u=>qF q (w' j u).1 (c.trans (w' j u).2.1.symm)
 let sf(j) (u:j∈S):q7 P (F j):=λ _ v _ w z=>
  (w' j u).1.1 (eq j u▸hS _ v) (eq j u▸hS _ w)
   λ e=>z ((link j u).1 v w e)
 let A:=λ j=>bl P (F j);let sub(j):A j⊆P:=aJ ..;let pt'(j) (u:j∈S):=pt h.1 o (r' j u).2.1 (by have:=(r' j u).2.2.1;omega)
   (m.trans (r' j u).2.2.2.1.symm)
 rw[cap];by_contra! qH;let ov:qC S (λ j=>qK P j.2-bE n (1/10)):=by unfold qC;simp only[DG,<-lS,one_lt_div (iB _)];exact qH
 have⟨R,r,l0,u⟩:=ov.pay (λ j=>#(A j)) (range (K+1)) (λ _=>0) (O ((K:I)+1))
  (λ j _=>ky.2 (Nat.lt_succ_iff.2 ((aC (sub j)).trans_eq c))) (by rw[DA (by positivity)];simp)
 have⟨v,v'⟩:=u.get;let N0:=max (#(A v):I) 1;let np:0<N0:=by unfold N0;positivity
 let nk:N0<=K:=max_le (aB.2 ((aC (sub v)).trans_eq c))
   (by exact_mod_cast (P6 t.kp:1<=K))
 let z:=O K-O N0;let w:=min z (0.1*O n);let zn:0<=z:=FD.2 (gL np nk);let zp:z<=O n:=by unfold z;linarith[t.kh,lA (fy ..:1<=N0)]
 let wn:0<=w:=N7 zn (by linarith[g.big]);let wz:z<=10*w:=by unfold w;rw[mul_min_of_nonneg _ _ (by norm_num:(0:I)<=10)];exact N7 (by linarith) (by linarith)
 let ze:(K:I)*N (-z)=N0:=by unfold z;rw[neg_sub,DG,DA np,DA t.kp,gZ _ t.kp.ne']
 have⟨R1,r1,l1,u⟩:=u.many (λ j U=>qR U (F j)) P powerset
  (λ U W=>qS n z #U #(U\W)) (λ _=>zA n z)
  (λ _ _ _ _=>gw.2 aO) (λ U y=>ds g.big (a s U y).2 z)
 have⟨R2,r2,l2,u⟩:=u.pay (λ j=>Gy i.1 j.1) B.powerset
  (λ J0=>#J0*pa n z) _ (λ j y=>gw.2 ((aJ ..).trans
   (r' j (r (r1 y))).1)) (q5 ..)
 have⟨R3,r3,l3,u⟩:=u.pay (λ j=>GS i.1 j.1) (qM b i.1).powerset
  (λ J0=>#J0*pb n z) _ (λ j y=>gw.2 (pt' j (r (r1 (r2 y)))).1) (q5 ..)
 let rs:=r3.trans (r2.trans (r1.trans r));let lr:=r3.trans (r2.trans r1);let ce(j) (y:j∈R3) (k) (b:k∈R3):j.1=k.1:=by
  let h:=l2 j (r3 y) k (r3 b);let m:=l3 j y k b;unfold GS at m;ext U;let a:=S9 m U;simp only[bF,ag,h] at a;let d:=S9 h U;simp only[Gy,Z] at d a;clear * - a d;tauto
 let eqc(j) (y:j∈R3) (k) (b:k∈R3) (U) (t:U∈P):tc U (F j U)=tc U (F k U):=by let i:=l1 j (r2 (r3 y)) k (r2 (r3 b)) U t;unfold qR at i;ext x;let l:=S9 i x;simp only[ag] at l;let f:=tk U (F k U);let g:=tk U (F j U);grind
 let ef(j) (y:j∈R3) (k) (b:k∈R3):fv P (F j)=fv P (F k):=by rw[cf (sf j (rs y)),cf (sf k (rs b)),biUnion_congr rfl (eqc j y k b)];unfold P;rw[eq j (rs y),eq k (rs b),(w' j (rs y)).2.2,(w' k (rs b)).2.2,ce j y k b]
 have⟨j,b⟩:=u.get;let e0:=l0 j (lr b) v v';let jw:(#(A j):I)*N w<=K:=by
  rw[e0];exact(bk (fO ..) (Dy.2 (gC ..)) (iB _).le np.le).trans_eq
   (by change N0*N z=_;rw[<-ze,aT,<-lB,neg_add_cancel,nL,Fc])
 have⟨R4,r4,l4,u⟩:=u.many (λ k=>GV P (F k)) (fv P (F j))
   (qD P) (λ _=>cost K (A j) w) (λ _=>0.005)
   (λ k v _ i=>cd (sf k (rs v)) _ (ef j b k v▸i))
   (λ x _=>cs g.big (λ U i=>(a s U i).2) t.kp c jw x)
 let inj(k) (v:k∈R4) (l) (m:l∈R4):k=l:=by
  let le(k) (v:k∈R4) (l) (m:l∈R4):=GX (sf k (rs (r4 v))) (sf l (rs (r4 m)))
    (eqc k (r4 v) l (r4 m)) (ef k (r4 v) l (r4 m))
    (by rw[ef k (r4 v) j b];exact l4 k v l m)
  refine Prod.ext (ce k (r4 v) l (r4 m)) ?_;rw[<-eq k (rs (r4 v)),<-eq l (rs (r4 m))];exact Cl λ _ i=>Subset.antisymm (le k v l m _ i) (le l m k v _ i)
 have⟨k,y,hk⟩:=GZ u inj;let f:=r4 y;let r:=rs f;let eA:A j=A k:=by unfold A bl;exact filter_congr λ U i=>by rw[eqc j b k f U i]
 rw[ef j b k f,eA,aH,De,aD,show #P=K from c] at hk;rw[eA] at e0;have⟨_,_,_,mc,sc⟩:=r' k r;let gc:=eq k r;let um:=e.trans (rfl:cC i.1=cC i.1);let ne:=qs (link k r) (sf k r) t q.1 (λ U i=>(a s U i).1)
   (λ U i=>(a sc _ (gc▸hS _ i)).1) (by rw[um,m])
   (by rw[gc,(w' k r).2.2,mc]) (by rw[gc,GB sc,FO s OMA.S_erdos_1156.d];rfl)
   (λ _ u i=>FW (stats g.big p) d s u i) (by rw[gc];exact(near i k (Z.1 r).2))
   wn (eK ..) wz (by unfold w;grind)
   (λ i=>by
    change(A k).Nonempty at i;let g':(1:I)<=#(A v):=by rw[<-e0];exact_mod_cast (cZ.2 i:1<=#(A k))
    unfold z N0 FT;rw[ER g',<-e0,ko (eJ.2 (cZ.2 i)).ne' t.kp.ne'];ring)
 dsimp only at ne;rw[gc] at ne;let ww:=GK g h hi (Z.1 r).1;let d':(#(fz k.1\fz i.1):I)<=M-cores P k.2:=by
  let C:=P.biUnion λ U=>tc U (F k U);let u:C⊆cC i.1:=by
   rw[<-um];exact BJ.2 λ U i=>
    ((tk ..).trans aN).trans (gQ id i)
  let z:C⊆cC k.1:=by
   rw[<-(w' k r).2.2,<-gc];exact BJ.2 λ U i=>((tk ..).trans cO).trans
    (gQ id (hS _ i))
  let a:fz k.1\fz i.1⊆cC i.1\C:=by simp[cC,jB] at z ⊢;grind
  refine(aB.2 (aC a)).trans_eq ?_;rw[dV u,gX (aC u),m,<-gc,GU (link k r)];unfold C;rw[iC,fu];exact λ _ i _ j y=>(q.1 i j y).mono ((tk ..).trans aN) ((tk ..).trans aN)
 let o:=oh (A:=A k) g t zn zp wn wz
  (by rw[ze,e0];unfold N0;exact max_le (by linarith) (by simp)) l (sb h.1 o)
  (ww.trans d') (pt' k r).2 ((Av _).trans d')
 simp only[A,P] at ne o hk;linarith
lemma CloseRows_holds:uH:=by
 apply Filter.Eventually.of_forall;intro n b x g k H T h;have t:=h;have⟨hb,hk,⟨G0,e⟩,u⟩:=h;have w(U) (i:U∈H):#U=b:=by rw[<-show dW b G0=H from(Z.1 e).2] at i;exact(Z.1 i).2.1
 have z:=g.big;have a(r:I) (l:r<=1.511):bE n r<=N (1.515*O n)/2:=by
  rw[bE,mU (by linarith[(bw g).1]),dC (by norm_num),
   <-DA (show(0:I)<2 by norm_num),<-lB,Dy]
  linarith[hI,J l (show 0<=O n by linarith)]
 rcases u with ⟨l,j,r,f,rfl⟩|⟨_,M,K,r,f,rfl⟩
 ·refine qe g t (B:=H) ?_ (An g l (AB hk) f.2.2.1 f.2.1)
   f.2.2.2.2.2.2.1 ?_ ?_ rfl
  ·linarith[f.2.2.1.1.1,g.mean,a x (by linarith)]
  ·intro i y
   change i∈lZ (AG H j) (k-j) (b-1) r (gR H) at y;have⟨m,s,_⟩:=(Z.1 y).2;have⟨u,v,p⟩:=Z.1 m;have c:=gw.1 u;exact⟨c,⟨p,λ U i=>by rw[w U (c i)];omega⟩,by rw[v,kN f.1],FX f m,s⟩
  intro i j t;refine lt_of_le_of_lt ?_ t;apply J _ (Av _);have p:=fg 1000000;rw[nh,<-eZ];linarith[(bW (iB 1000000)).2 (by linarith:(1:I)<=0.02*N 1000000)]
 have⟨s,m,_⟩:=f.1;refine qe g t (B:=nF b H) ?_ f.2.2.2.1 f.2.2.2.2.2.1 ?_ (by rw[show(0.98:I)=98/100 by norm_num];exact λ _ _ y=>y) rfl
 ·have c:=card_sdiff_add_card_eq_card (show H⊆nF b H from fK)
  have v:=bZ (Nat.cast:Nat->I) c;push_cast at v;linarith[s.1,a (1+(x-1)+1/10000) (by linarith[g.hi]),a (53/100) (by norm_num)]
 intro i y;change i∈lZ (AT b k (x-1) H M K) K (b-1) r (iU b H) at y;have⟨z,s,_⟩:=(Z.1 y).2;have⟨u,j,l⟩:=Z.1 z;have⟨v,d,_⟩:=Z.1 (Z.1 u).1;have c:=gw.1 v;refine⟨c,⟨d,λ U i=>?_⟩,l,j,s⟩;rcases bF.1 (c i) with o|o
 ·rw[w U o];omega
 rw[(Z.1 o).2.1];omega
end
end XR
end
end OMA.S_erdos_1156.XX
end

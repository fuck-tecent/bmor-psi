import Conjectures.Erdos.P1156.PairControl

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace P1156NamesSingle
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
end P1156NamesSingle

section
open OMA.S_erdos_1156 renaming Fam->Mo
open Finset renaming mem_filter->ac,mem_sdiff->ag,mem_powersetCard->ah,sum_le_sum_of_subset_of_nonneg->ao,card_le_card->aC,sum_le_sum->aE,sum_add_distrib->aH,filter_subset->aJ,eq_of_subset_of_card_le->aL,inter_subset_left->aN,sdiff_subset->aO,card_powersetCard->aP,disjoint_iff_inter_eq_empty->aQ,mem_inter->aR,sum_congr->aX,disjoint_left->bg,sum_filter->bv,card_fin->bB,sum_sub_distrib->bC,powersetCard_mono->bD,mem_union->bF,mem_image->bG,mem_biUnion->bN,card_sdiff_add_card_inter->bO,subset_univ->bT,union_biUnion->bX,sdiff_eq_self_of_disjoint->cj,card_union_add_card_inter->cA,not_disjoint_iff->cD,mem_union_right->cF,inter_subset_right->cO,card_union_of_disjoint->cQ,inter_comm->cU,card_pos->cZ,sdiff_subset_sdiff->dk,mem_union_left->dG,induction_on->dH,singleton_subset_iff->dJ,card_union_le->dK,ext_iff->dO,card_insert_of_notMem->dR,sum_subset->dT,card_sdiff_of_subset->dV,card_empty->dY,mem_singleton->eg,card_biUnion_le->ek,card_erase_of_mem->eB,sdiff_eq_empty_iff_subset->eE,filter_mem_eq_inter->eH,not_disjoint_iff_nonempty_inter->eM,disjoint_union_right->eQ,inter_subset_inter->eR,mem_erase->eW,card_image_of_injOn->eY,mem_Icc->fo,subset_insert->fC,sum_comm->fE,inter_eq_right->fJ,subset_union_left->fK,sum_union_inter->fP,erase_subset->fV,sum_filter_add_sum_filter_not->gi,card_singleton->gj,mem_powerset->gw,card_eq_zero->gx,card_le_univ->gA,single_le_sum->gD,sum_eq_zero->gF,mem_product->gJ,subset_inter_iff->gK,mem_insert->gM,subset_union_right->gP,subset_biUnion_of_mem->gQ,not_nonempty_iff_eq_empty->gT,sum_image->gV,sum_fiberwise_of_maps_to->hH,mem_univ->hR,mem_image_of_mem->hS,sum_sdiff->io,card_biUnion->iC,insert_subset->iH,sum_eq_single_of_mem->iO,card_le_one->iQ,card_product->iT,card_image_le->iX,mem_insert_self->iZ,sum_neg_distrib->jn,mem_singleton_self->jy,subset_iff->jB,card_filter_le->jG,card_filter_add_card_filter_not->jJ,sdiff_union_of_subset->jL,sum_boole->jM,filter_subset_filter->jS,empty_subset->kq,insert_erase->kv,mem_range->ky,prod_const->kB,sdiff_sdiff_eq_self->kE,card_sdiff->kH,eq_empty_of_forall_notMem->kK,mem_insert_of_mem->kM,card_univ->kT,sum_union->kX,card_pair->kZ,card_le_card_of_injOn->lI,sum_div->lS,prod_pow_eq_pow_sum->lU,sum_pos->mh,notMem_erase->mE,union_subset->mN,card->mP
open Fintype renaming card->iE,card_fin->kW
open List renaming mem_append->aF,mem_filter->aK,mem_toFinset->bx,mem_map->ck,mem_cons_of_mem->cB,filter_append->dB,sum_toFinset->dL,mem_cons_self->dP,cons_append->fA,mem_append_left->gq,map_cons->gH,sum_cons->gI,sum_nonneg->gW,nodup_append->hE,mem_of_mem_erase->iI,filter_filter->jz,nil_append->jY,map_map->kx,prod_toFinset->kG,append_assoc->kO,filter_true->lh,sum_eq_zero->li,nodup_cons->lH,mem_append_right->lJ,erase_cons_tail->lO,map_congr_left->lV,filter_eq_self->lW,filter_cons->mO,map_append->mV,sum_append->mW,mem_cons->nD,map->nO
open Nat renaming cast_le->aB,cast_choose_two->cG,choose_le_choose->cH,sub_le->cJ,choose->cS,cast_add->dI,mul_le_mul_left->eI,cast_pos->eJ,choose_le_pow->fd,cast_sum->fu,choose_pos->fF,eq_zero_of_not_pos->fN,choose_succ_right_eq->fX,choose_succ_succ->fZ,pow_le_pow_left->gv,cast_zero->gE,cast_sub->gX,choose_mul->hZ,mul_le_mul->ig,choose_eq_zero_of_lt->iW,pos_of_ne_zero->jA,factorial_mul_descFactorial->jK,choose_one_right->jT,choose_symm->jV,pow_sub_le_descFactorial->jW,add_le_add_left->jZ,cast_one->kj,cast_mul->ku,add_sub_cancel->kA,add_le_add->kD,add_sub_of_le->kN,descFactorial_le_pow->kQ,factorial->kR,card_Icc->lq,le_mul_of_pos_left->lD,zero_le->lK,mul_le_mul_right->lM,pow_le_pow_right->lN,card_Ico->mC,lt_succ_of_le->mJ,le_of_lt_succ->mL,le_succ->mQ,one_le_cast->mR,cast_succ->nB,sub_self->nG
open OMA.S_erdos_1156 renaming inside->aA,Block->aG,pairs->aI,tiny->aV,mulR->aW,free->aY,mulL->bj,RangeOK->bs,nuSize->bw,powN->bE,theta->bS,coin->cx,leftV->cC,coinPos->cE,fair->cI,inside_sub->cR,tiny_pow->cW,denseTrial->dA,edgesIn->dD,fibers->dE,shapes->dF,largeScale->dN,Ipair->dS,localTheta->dU,family->dW,condWt->eo,disj->ev,countIn->ey,ordinary->eF,cancelR->eG,Graph->eN,unionV->fz,Profile->fB,Thick->fQ,roundBounds->fR,coinEq->fS,powR->fT,cancelL->gs,proper->gB,proper_iff->gO,admissS->gR,Item->gS,universeB->gU,tests->gY,frac->iy,exceptional->iA,partWeight->iF,admB->iU,expInc->jv,star->jN,penalty->jQ,packs->jR,indep->jU,powL->kI,bins->kJ,Base->kU,component->kY,L40_s3->lL,normalizer->lY,tokens->lZ,Thin->mI,bias->ny,linked->nA,available->nF,Params->nH,Stats->nK,capOK->nN
open Real renaming log_le_sub_one_of_pos->cX,log_rpow->eX,add_one_le_exp->fg,log_mul->fj,log_le_log_iff->fD,rpow_natCast->fH,log_two_gt_d9->gG,log_le_log->gL,log_two_lt_d9->hI,log_pow->hL,rpow_add->hN,exp_pos->iB,exp_le_one_iff->jH,rpow_pos_of_pos->jX,log_div->ko,rpow_neg->kz,log_nonneg->lA,exp_add->lB,log_inv->lF,exp_sum->my,rpow_def_of_pos->mU,log_one->mY,exp_neg->nh,log_exp->nj,one_le_exp_iff->nx,exp_zero->nL
open Set renaming InjOn->gr,MapsTo->lX,Icc->nJ
open P1156NamesSingle (ak aD aM aT aZ bk bA bH bI bJ bV bW bZ cr cK cY du dC dQ dX dZ ei ej es eD eK eL eO eS eT eV eZ fy fG fI fO fU fW fY gy gC gN gZ hJ hO ik ir ix iG iJ iK iL iV jq jC jD jE jF jI jO jP kF kL kP kV lC lE lG lQ mA mB mG mH mM mX nr nI)
open Finset renaming sum_const->M3,mul_sum->M4,sum_mul->M5,sum_nonneg->M6,mem_Icc->M7
open P1156NamesSingle (M9 N1 N2 N3 N4 N5 N6 N7 N8 N9 O1 O2 O3)
open OMA.S_erdos_1156 renaming castNN->O4,clean->O5
namespace OMA.S_erdos_1156.PlantCalc.Avoid
open Real Finset Filter Classical
noncomputable section
variable {n b k M K l a j:Nat}{A H P S:Mo n}{U R F:aG n}{x:Real}{r:fB}
def kept (b:Nat)(H P:Mo n)(h:Real)(U:Data n)(j:Test n->Bool):=
 let t:=b9 b H P (λ e=>h*U.w e)
 let d:=f5 H P t
 let v:=a7 H P t
 sD (H∪P) d ((U.ts++v).filter j)+sD H d v
def yg (b:Nat)(H P:Mo n)(h:Real)(U:Data n)(j:Test n->Bool):=
 let t:=b9 b H P (λ e=>h*U.w e)
 d4 (H∪P) ((U.ts++a7 H P t).filter λ i=> !j i)
set_option maxHeartbeats 2000000 in
lemma yW {h:Real}{U:Data n}(j:Test n->Bool)
 (a:g8 H (b9 b H P (λ e=>h*U.w e)))
 (g:g8 (H∪P) (U.ts++b9 b H P (λ e=>h*U.w e))):
 net b H P h U (2,j) true+cost b H P<=vF b H P h U j+kept b H P h U j:=by
 let t:=b9 b H P (λ e=>h*U.w e);let d:=f5 H P t;let v:=a7 H P t;have dv:g8 H (v++d):=by
   intro i hi;apply a;rcases P4 hi with e|e <;> exact(Q4 e).1
 have num:g8 (H∪P) (((U.ts++v).filter j)++d):=by
   intro i hi;apply g;rcases P4 hi with e|e
   · exact P5 ((P4 (Q4 e).1).imp id
       λ f=>(Q4 f).1)
   exact P5 (.inr (Q4 e).1)
 have q:=(abs_le.mp (sE true num)).2;have r:=(abs_le.mp (sE false dv)).1;simp only[vF,kept,net,bound,rG,sU,Bool.false_eq_true,↓reduceIte] at q r ⊢;linarith only[q,r]
def tX (b k:Nat)(y:Real)(H:Mo n)(M K:Nat)(r:fB):=
 let c:=b-1
 let m:=(r c:Real)
 let V:=nu M c
 let f:=dD c r
 let q:=if y<=46/100 then m/V else 0
 let h:=2*(q*V*d c-f)/d M
 let s:=1+10/bE n (1/5)
 let Z:=λ t:Real=> -m*n/pwr c+(t^2/2-t)*(f^2/d M+q*m)
 ∀ i∈(dA b k y H M K r).C,
  let B:=λ t=>c7 b H q t i
  let j:=c9 b H i.2
  Z 1-1/500<=vF b H i.2 h (B 1) j-vH b H i.2 h (B 1) j ∧
  vF b H i.2 h (B s) j+kept b H i.2 h (B s) j<=Z s+3
def D6:=Reg λ n b x=>∀ k (H:Mo n),kU n k->(dE b H).Nonempty ->
 (996/1000 < x->∀ M K r,fQ b k (x-1) H M K r->tX b k (x-1) H M K r)
set_option maxHeartbeats 2200000 in
lemma xB (a:bs n b x)(hf:(dE b H).Nonempty)
 (hx:996/1000 < x) (p:fQ b k (x-1) H M K r) (g:tX b k (x-1) H M K r):
 locSingleAt b k (x-1) H M K r:=by
 unfold locSingleAt;intro c m V N f q h T s B z i hi;let j:=c9 b H i.2;refine⟨(2,j),?_⟩;have vs:d5 b H i.2:=tC a hf (O6 hi).2.2.1 (.inr (O6 hi).2.2.2);obtain⟨w,d,l,u,t⟩:=x9 a p hx;have sp:1<= s:=bJ (by unfold bE;positivity)
 have s2:s<=2:=(denseBits hf a p).1;obtain⟨v₁,v₂⟩:=wL hf vs N9 (sp.trans s2) w d i;obtain⟨w₁,w₂⟩:=wL hf vs (zero_le_one.trans sp) s2 w d i;have e: -m*n/pwr c+((1:Real)^2/2-1)*(f^2/N+q*m)-1/500<=
     net b H i.2 h (B 1 i) (2,j) false+cost b H i.2:=
   (g i hi).1.trans (yT j v₁ v₂).1
 have e':net b H i.2 h (B s i) (2,j) true+cost b H i.2<=
     -m*n/pwr c+(s^2/2-s)*(f^2/N+q*m)+3:=
   (yW j w₁ w₂).trans (g i hi).2
 change q*m<= m^2/V at l;change m^2/V<= q*m+1/1000 at u;change (s-1)^2*(f^2/N+q*m)<=1 at t;rw[jP,neg_div] at e e';unfold z;constructor
 · linarith only[l,e]
 linarith only[t,u,e']
lemma D7 (g:D6):locSingle:=by
 filter_upwards[g] with n f
 intro b x a k H hk hf hx M K r p;exact xB a hf hx p (f b x a k H hk hf hx M K r p)
def boost (P:Mo n)(U:aG n):=(2:Real)^hit P U
def occ (P:Mo n)(U:aG n):=(aI U∩aA P).card
def lit (b:Nat)(P:Mo n)(U:aG n):=∀ F∈P,2*(U∩F).card<=b
def rx (b:Nat)(P:Mo n)(R:aG n)(k a:Nat):=
 (R.powersetCard k).filter λ U=>lit b P U∧a<=occ P U
lemma tY (dp:ev P)(f:F∈P)(U:aG n):
 occ P U=(U∩F).card.choose 2+occ P (U\F):=by
 have m:aI U∩aA P=aI (U∩F)∪(aI (U\F)∩aA P):=by
   ext e;constructor
   · intro i
     obtain⟨z,y⟩:=Q2 i;obtain⟨s,o⟩:=O8 z;obtain⟨G,w,q⟩:=Q8 y;have t: e⊆G:=(O8 q).1;by_cases h:G=F
     · subst G
       exact dG _ (O9 ⟨subset_inter s t,o⟩)
     exact cF _ (Q3 ⟨O9
       ⟨λ _ j=>P1 ⟨s j,Q6 (dp w f h) (t j)⟩,o⟩,y⟩)
   intro i;rcases S1 i with u|u
   · exact Q3 ⟨bD aN u,
       Q9 ⟨F,f,bD cO u⟩⟩
   exact Q3 ⟨bD aO (Q2 u).1,(Q2 u).2⟩
 have z:Disjoint (aI (U∩F)) (aI (U\F)∩aA P):=by
   refine Q7 λ e he ie=>?_;obtain⟨s,o⟩:=O8 he;obtain⟨v,hv⟩:=P8 (by omega:0<e.card)
   exact(P0 ((O8 (Q2 ie).1).1 hv)).2
     (Q2 (s hv)).2
 unfold occ;rw[m,cQ z,aI,aP]
lemma tZ (dp:ev P)(f:F∈P)(U:aG n):
 boost P U=(2:Real)^d (U∩F).card*boost P (U\F):=by
 change (2:Real)^(occ P U:Real)=_;rw[tY dp f,dI,hN (by norm_num:(0:Real)<2)]
 rfl
lemma D8 {ι:Type}(Y:Mo n)(w:aG n->Real)(B:Finset ι)
 (q:ι->aG n->Prop) [∀ i,DecidablePred (q i)]
 (h:∀ U∈Y,∃ i∈B,q i U) (p:∀ U∈Y,0<=w U) :
 (∑ U∈Y,w U)<=∑ i∈B,∑ U∈Y with q i U,w U:=by
 simp only[bv];rw[fE];refine aE λ U hu=>?_;obtain⟨i,hi,u⟩:=h U hu;exact(aZ u : (if q i U then w U else 0)=w U).symm.le.trans
   (gD (f:=λ j=>if q j U then w U else 0)
     (λ j _=>by split;exact p U hu;exact M9) hi)
lemma wN {Y Z:Mo n}(dp:ev P)(f:F∈P)
 (h:∀ U∈Y,(U∩F).card=l∧U\F∈Z) :
 (∑ U∈Y,boost P U)<=(F.card.choose l:Real)*(2:Real)^d l*(∑ V∈Z,boost P V):=by
 let g:=λ U:aG n=>(U∩F,U\F);let w:=λ z:aG n×aG n=>(2:Real)^d l*boost P z.2;have sub:Y.image g⊆F.powersetCard l×ˢZ:=by
   intro u hu;obtain⟨U,i,rfl⟩:=Q0 hu;exact S8 ⟨O9 ⟨cO,(h U i).1⟩,(h U i).2⟩
 have m:=ao (f:=w) sub
   (λ _ _ _=>by unfold w boost;positivity)
 have inj:gr g Y:=by
   intro V _ W _ e;obtain⟨s,t⟩:=Prod.mk.inj e;ext v;have i:=S9 s v;have j:=S9 t v;simp only[aR,ag] at i j;tauto
 rw[gV inj,sum_product] at m;refine aM (gN (aX rfl (g:=λ U=>w (g U)) ?_)) (m.trans_eq ?_)
 · intro U i
   rw[tZ dp f,(h U i).1]
 simp only[w,M3,aD,aP,<-M4,aT]
lemma xC (h:bs n b x)(hr:85*n<=100*R.card)(hk:k<=b)(hl:l<=k):
 (b:Real)^l*(R.card.choose (k-l):Real)<=R.card.choose k*bE n (-999/1000)^l:=by
 let z:=bE n (-999/1000);have zp:0<=z:=by unfold z bE;positivity
 induction l with
 | zero=>simp
 | succ l ih=>
   have s:1000*b<=n:=by exact_mod_cast (bw h).2.2.1
   let t:=k-(l+1);have tt:t+1=k-l:=by unfold t;omega
   have u:((n+1-k:Nat):Real)<=2*((R.card-t:Nat):Real):=by unfold t;exact_mod_cast (by omega:n+1-k<=2*(R.card-t))
   have v:(b:Real)*(t+1:Nat)<=z*((R.card-t:Nat):Real):=by
     have m:((t+1:Nat):Real)<=b:=by exact_mod_cast (by omega:t+1<=b)
     refine(bj m (O4 b)).trans ?_;have w:= (boundD h hk).trans (bj u zp);change 1100*(b:Real)*b<=z*(2*((R.card-t:Nat):Real)) at w;linarith only[w,bH (b:Real)]
   have a:(b:Real)*R.card.choose t<=z*R.card.choose (k-l):=by
     apply eG _ (show(0:Real)<(t+1:Nat) by positivity)
     rw[<-tt,aT z,<-ku (R.card.choose (t+1)) (t+1),fX,ku];linarith only[aW v (O4 (α:=Real) (R.card.choose t))]
   rw[iK,iK,aT,<-aT (R.card.choose k:Real)];exact(bj a (by positivity:(0:Real)<=(b:Real)^l)).trans
     (by rw[dZ];exact(bj (ih (by omega)) zp).trans_eq (cY ..))
def rate (n a:Nat):=bE n (-97/100*a)
lemma yX (h:bs n b x)(ha:a<=2)(hl:2<=l):
 (n:Real)*(b+1)*bE n (1/100-(min l 3:Nat))*rate n (a-(l-1))<=rate n a/2:=by
 have np:0<(n:Real):=by linarith only[(bw h).1]
 have y:2*((b:Real)+1)<=aV n^2:=by nlinarith only[h.small.2.1,h.small.2.2.2]
 rw[dC (by norm_num:(0:Real)<2)]
 refine aM (b:=(n:Real)*aV n^2*bE n (1/100-(min l 3:Nat))*rate n (a-(l-1))) ?_ ?_
 · have z:=aW (aW (bj y np.le)
     (show 0<=bE n (1/100-(min l 3:Nat)) by unfold bE;positivity))
     (show 0<=rate n (a-(l-1)) by unfold rate bE;positivity)
   linarith only[z]
 rw[cW];unfold rate bE;rw[cY (n:Real),<-rpow_add_one np.ne',<-hN np,<-hN np];apply jv (by linarith only[(bw h).1])
 rcases eq_or_lt_of_le hl with e|e
 · subst l;interval_cases a <;> norm_num
 rw[mM (by omega:3<=l),show a-(l-1)=0 by omega]
 have y:(a:Real)<=2:=by exact_mod_cast ha
 push_cast;linarith
lemma xD (h:bs n b x)(hr:85*n<=100*R.card)(hk:k<=b)
 (dp:ev P) (f:F∈P) (fb:F.card<=b) (ha:a<=2) (hl:2<=l) (lt:l<=k) (ll:2*l<=b)
 {Y:Mo n} (m:Y⊆rx b P R k a) (u:∀ U∈Y,(U∩F).card=l)
 (ih:(∑ V∈rx b P R (k-l) (a-(l-1)),boost P V)<=
   2*R.card.choose (k-l)*rate n (a-(l-1))) :
 (n:Real)*(b+1)*(∑ U∈Y,boost P U)<=R.card.choose k*rate n a:=by
 let Z:=rx b P R (k-l) (a-(l-1));have g:∀ U∈Y,(U∩F).card=l∧U\F∈Z:=by
   intro U i;obtain⟨w,v,c⟩:=O6 (m i);obtain⟨s,t⟩:=O8 w;refine⟨u U i,O7 ⟨O9
     ⟨aO.trans s,by rw[kH,cU,u U i,t]⟩,?_,?_⟩⟩
   · exact λ G e=>aM (eI 2 (aC
       (eR aO (Subset.refl G)))) (v G e)
   rw[tY dp f,u U i] at c;by_cases e:l=2
   · subst l;rw[show cS 2 2=1 by rfl] at c;omega
   omega
 have t:(F.card.choose l:Real)<=(b:Real)^l:=by
   exact_mod_cast (fd F.card l).trans (gv fb l)
 have z:=bk (aW t (show(0:Real)<=2^d l by positivity)) ih
   (show 0<=∑ V∈Z,boost P V by unfold boost;positivity) (by positivity)
 have r:=aW (xC h hr hk lt) (show(0:Real)<=2^d l by positivity)
 rw[aT (R.card.choose k:Real)] at r;have w:=r.trans (bj (wM h (gC l 3) ll (eK l 3)) (O4 _));have v:=aW (bj (aW w (show 0<=rate n (a-(l-1)) by unfold rate bE;positivity))
   (show(0:Real)<=n*((b:Real)+1) by positivity)) (show(0:Real)<=2 by norm_num)
 linarith only[bj ((wN dp f g).trans z) (show(0:Real)<=n*((b:Real)+1) by positivity),
    v,bj (yX h ha hl) (O4 (α:=Real) (R.card.choose k))]
lemma t3 {Y:Mo n}(lo:Nat)(hp:P.card<=n)(hk:k<=b)(hn:0<n){B:Real}(bp:0<=B)
 (h:∀ U∈Y,∃ F∈P,lo<=(U∩F).card∧(U∩F).card<=k)
 (q:∀ F∈P,∀ l,lo<=l->l<=k->∀ X:Mo n,X⊆Y->(∀ U∈X,(U∩F).card=l)->
   (n:Real)*(b+1)*(∑ U∈X,boost P U)<=B) :
 (∑ U∈Y,boost P U)<=B:=by
 let I:=P×ˢIcc lo k;let t:=λ z:aG n×Nat=>λ U:aG n=>(U∩z.1).card=z.2;have g:∀ U∈Y,∃ i∈I,t i U:=by
   intro U u;obtain⟨F,f,l,v⟩:=h U u;exact⟨(F,(U∩F).card),S8 ⟨f,fo.mpr ⟨l,v⟩⟩,rfl⟩
 refine(D8 Y (boost P) I t g (by intros;unfold boost;positivity)).trans ?_
 apply gs _ (show(0:Real)<n*((b:Real)+1) by positivity)
 rw[M4];refine(aE (g:=λ _=>B) ?_).trans ?_
 · intro i hi
   obtain⟨f,v⟩:=S7 hi;exact q i.1 f i.2 (fo.mp v).1 (fo.mp v).2 _
     (aJ _ _) (λ U u=>(O6 u).2)
 rw[M3,aD];apply aW _ bp;have m:I.card<=n*(b+1):=by
   rw[show I=P×ˢIcc lo k by rfl,iT,lq]
   exact ig hp (by omega)
 exact_mod_cast m
lemma D9 (u:0<occ P U):∃ F∈P,2<=(U∩F).card:=by
 obtain⟨e,i⟩:=P8 u;obtain⟨z,y⟩:=Q2 i;obtain⟨F,f,t⟩:=Q8 y;obtain⟨s,w⟩:=O8 z;exact⟨F,f,w.ge.trans (aC (subset_inter s (O8 t).1))⟩
set_option maxHeartbeats 1500000 in
lemma t4 (h:bs n b x)(hr:85*n<=100*R.card)(hk:k<=b)
 (dp:ev P) (hp:P.card<=n) (fb:∀ F∈P,F.card<=b) (ha:a<=2):
 (∑ U∈rx b P R k a,boost P U)<=2*R.card.choose k*rate n a:=by
 induction k using Nat.strong_induction_on generalizing a with
 | ind k ih=>
   let Y:=rx b P R k a;have hn:0<n:=P6 (show 0<(n:Real) by linarith only[(bw h).1])
   let B:=(R.card.choose k:Real)*rate n a;have bp:0<=B:=by unfold B rate bE;positivity
   have pos:(∑ U∈Y with 0<occ P U,boost P U)<=B:=by
     apply t3 2 hp hk hn bp
     · intro U i
       obtain⟨u,v⟩:=O6 i;obtain⟨F,f,s⟩:=D9 v;exact⟨F,f,s,(aC aN).trans_eq
         (O8 (O6 u).1).2⟩
     intro F f l hl lt X e u;by_cases z:X.Nonempty
     · obtain⟨U,i⟩:=z
       have m:X⊆Y:=e.trans (aJ _ _);have w:2*l<=b:=by rw[<-u U i];exact(O6 (m i)).2.1 F f
       exact xD h hr hk dp f (fb F f) ha hl lt w m u (ih (k-l) (by omega) (by omega) (by omega))
     rw[T7 z,sum_empty,ei];exact bp
   have neg:(∑ U∈Y with ¬0<occ P U,boost P U)<=B:=by
     by_cases y:a=0
     · subst a
       have m:∀ U∈Y.filter (λ U=>¬0<occ P U),boost P U=1:=by
         intro U i;have r:occ P U=0:=fN (O6 i).2;change (2:Real)^(occ P U:Real)=1;rw[r,gE,rpow_zero]
       rw[aX rfl m,M3,aD,N5];simp only[B,rate,bE,gE,ei,rpow_zero,N5];rw[<-aP];exact P3 (aC ((aJ _ _).trans (aJ _ _)))
     refine(gF ?_).le.trans bp;intro U i;obtain⟨m,z⟩:=O6 i;have:=(O6 m).2.2;omega
   change (∑ U∈Y,boost P U)<=_;rw[<-gi Y (λ U=>0<occ P U)];exact(N1 pos neg).trans_eq (by unfold B;ring)
lemma xF (h:bs n b x)(hr:85*n<=100*R.card)(hk:k<=b)(hw:b<=k+1)
 (dp:ev P) (hp:P.card<=n) (fb:∀ G∈P,G.card<=b) (f:F∈P)
 (lo:b<=2*l) (v:l+j<=k) (jj:j<=2)
 {Y:Mo n} (m:Y⊆R.powersetCard k) (u:∀ U∈Y,(U∩F).card=l) :
 cx k*(∑ U∈Y,boost P U)<=2*bE n (1/100-j):=by
 let Z:=rx b P R (k-l) 0;have g:∀ U∈Y,(U∩F).card=l∧U\F∈Z:=by
   intro U i;obtain⟨s,t⟩:=O8 (m i);have y:(U\F).card=k-l:=by rw[kH,cU,u U i,t]
   refine⟨u U i,O7 ⟨O9 ⟨aO.trans s,y⟩,?_,lK _⟩⟩;intro G _;have e:((U\F)∩G).card<=k-l:=(aC aN).trans_eq y;omega
 have a:=t4 h hr (show k-l<=b by omega) dp hp fb (by decide:0<=2)
 simp only[rate,bE,gE,ei,rpow_zero,N5] at a;have z:=((wN dp f g).trans (bj a (by positivity)))
 have t:F.card.choose l<=b*b^(k-l):=by
   by_cases e:l<=F.card
   · rw[<-jV e]
     refine(fd ..).trans ((gv (fb F f) _).trans ?_);rw[<-pow_succ'];have:=fb F f;exact fT (by have:=(bw h).2.1;omega) (by omega)
   rw[iW (by omega)];omega
 have r:R.card<=n:=by simpa using gA R
 have q:((F.card.choose l:Real)*R.card.choose (k-l))<=b*((b:Real)*n)^(k-l):=by
   rw[mX,<-aT];exact_mod_cast ig t ((fd ..).trans (gv r _))
 have w:=(aW q (show 0<=eo k l by unfold eo cx;positivity)).trans (yc h lo hw v jj)
 unfold eo at w;linarith only[bj z (cE k).le,w]
def e7 (n b D k j:Nat):=
 2*nu D k*rate n 2+n*((b:Real)+1)*(2*bE n (1/100-j))
set_option maxHeartbeats 1500000 in
lemma uV (h:bs n b x)(hr:85*n<=100*R.card)(hk:k<=b)(hw:b<=k+1)
 (dp:ev P) (hp:P.card<=n) (fb:∀ F∈P,F.card<=b) (jj:j<=2)
 {Y:Mo n} (m:Y⊆R.powersetCard k) (o:∀ U∈Y,2<=occ P U)
 (w:∀ U∈Y,∀ F∈P,(U∩F).card+j<=k):
 cx k*(∑ U∈Y,boost P U)<=e7 n b R.card k j:=by
 have p:=cE k;have a:Y.filter (lit b P)⊆rx b P R k 2:=by
   intro U u;obtain⟨i,e⟩:=O6 u;exact O7 ⟨m i,e,o U i⟩
 have c:=(ao (f:=boost P) a
   (by intros;unfold boost;positivity)).trans (t4 h hr hk dp hp fb M9)
 rw[<-gi Y (lit b P),eV];unfold e7;refine N1 ((bj c p.le).trans_eq ?_) ?_
 · change cx k*(2*R.card.choose k*rate n 2)=2*((R.card.choose k:Real)*cx k)*rate n 2
   ring
 have hn:0<n:=P6 (show 0<(n:Real) by linarith only[(bw h).1])
 rw[cY (cx k),<-dC p];apply t3 (b/2+1) hp hk hn (by unfold bE;positivity)
 · intro U i
   obtain⟨y,t⟩:=O6 i;unfold lit at t
   push Not at t
   obtain⟨F,f,s⟩:=t;exact⟨F,f,by omega,(aC aN).trans_eq (O8 (m y)).2⟩
 intro F f l hl lt X e u;rw[dC p];by_cases z:X.Nonempty
 · obtain⟨U,i⟩:=z
   have g:X⊆Y:=e.trans (aJ _ _);have v:=w U (g i) F f;rw[u U i] at v;rw[aT,cY _ (cx k)];exact bj (xF h hr hk hw dp hp fb f (by omega) v jj (g.trans m) u) (by positivity)
 rw[T7 z,sum_empty,ei,eL];unfold bE;positivity
def topHit (b:Nat)(P:Mo n)(U:aG n):=∃ F∈P,F.card=b-1∧F⊆U
def pJ (b:Nat)(H P:Mo n)(U:aG n):=
 ¬((aI U∩D H P).card<=1∨(Disjoint (aI U) (aA H)∧topHit b P U))
lemma t5 {e:aG n}(i:e∈D H P):aI e={e}:=by
 have g: e.card=2:=(O8 (cR P (P0 i).1)).2;ext t;rw[aI,ah,eg];exact⟨λ a=>aL a.1 (by rw[a.2,g]),by rintro rfl;exact⟨Subset.refl _,g⟩⟩
lemma l8 (P H:Mo n)(U:aG n):
 D (H∪P) {U}=aI U\(aA H∪aA P):=by
 simp[D,aA,bX]
lemma t6 (e:U.card=k)(H P:Mo n)(s:occ H U<=a):
 p (H∪P) {U}<=2^a*(cx k*boost P U):=by
 have q:(aI U).card<=a+occ P U+(D (H∪P) {U}).card:=by
   rw[l8];have z:=bO (aI U) (aA H∪aA P);rw[inter_union_distrib_left] at z;have y:=dK (aI U∩aA H) (aI U∩aA P);unfold occ at *;omega
 rw[fS e,boost,hit,fH];have z:=fT (by norm_num:(1:Real)<=2) q
 unfold occ at z;rw[cr,cr] at z;unfold p cI pwr;field_simp;linarith only[z]
lemma JI (fb:∀ F∈P,F.card<=b-1)(w:¬topHit b P U)(F)(f:F∈P):
 (U∩F).card<b-1:=by
 by_contra! z;have t:=aC (cO (s₁:=U) (s₂:=F));exact w ⟨F,f,(fb F f).antisymm (z.trans t),by
   rw[<-aL (cO (s₁:=U)) ((fb F f).trans z)];exact aN⟩
lemma yi (hb:2<=b)(dp:ev P)(u:U.card=b)(g:topHit b P U):
 cx b*boost P U=1/pwr (b-1):=by
 obtain⟨F,f,l,i⟩:=g;have a:(U\F).card=1:=by rw[dV i,l,u];omega
 have y:occ P (U\F)=0:=by
   by_contra! m;obtain⟨V,v,z⟩:=D9 (jA m);have j:((U\F)∩V).card<=1:=(aC aN).trans_eq a;omega
 rw[tZ dp f,T8 i,l];have w:boost P (U\F)=1:=by
   change (2:Real)^(occ P (U\F):Real)=1;rw[y,gE,rpow_zero]
 rw[w,N5,cx,<-hN (by norm_num:(0:Real)<2)]
 have t:-d b+d (b-1)= -((b-1:Nat):Real):=by
   rw[d,d,cG,cG,gX (by omega:1<=b),kj];ring
 rw[t,kz (by norm_num:(0:Real)<=2),fH,eZ];rfl
lemma E1 (dp:ev P)(H:Mo n):
 (∑ F∈P,(occ H F:Real))=dS H P:=by
 let z:=λ F:aG n=>aI F∩aA H;have g:(P:Set (aG n)).PairwiseDisjoint z:=by
   intro U i V j ne;refine Q7 λ e a f=>?_;obtain⟨l,o⟩:=O8 (Q2 a).1;obtain⟨v,h⟩:=P8 (show 0<e.card by omega)
   exact Q6 (dp i j ne) (l h) ((O8 (Q2 f).1).1 h)
 have t:aA H∩aA P=P.biUnion z:=by
   ext;simp only[z,aR,aA,bN];grind
 rw[dS,t,iC g,fu];rfl
lemma E2 (i:F⊆U)(j:F.card+1=U.card)(s:Disjoint (aI F) (aA H))
 (t:¬ Disjoint (aI U) (aA H)):
 ∃ v∈F.biUnion (nbr H),insert v F=U:=by
 obtain⟨v,z⟩:=card_eq_one.mp (show(U\F).card=1 by rw[dV i];omega)
 have y:insert v F=U:=by rw[<-singleton_union,<-z,jL i]
 obtain⟨e,q,p⟩:=S5 t;obtain⟨a,c⟩:=O8 q;have vp:v∈e:=by
   by_contra m;refine Q6 s (O9 ⟨?_,c⟩) p;intro u h;by_contra f;have g:u∈U\F:=P1 ⟨a h,f⟩;rw[z,eg] at g;exact m (g ▸ h)
 obtain⟨u,h⟩:=P8 (show 0<(e.erase v).card by rw[eB vp,c];decide)
 obtain⟨ne,up⟩:=T0 h;have w:u∈insert v F:=by rw[y];exact a up
 exact⟨v,Q9 ⟨u,(T6 w).resolve_left ne,b7.mpr ⟨e,p,up,vp⟩⟩,y⟩
lemma wO {Y:Mo n}{D₀:Real}(hd:Gd H D₀)(d0:0<=D₀)
 (dp:ev P) (hp:P.card<=n) (fb:∀ F∈P,F.card<=b)
 (u:∀ U∈Y,U.card=b) (g:∀ U∈Y,topHit b P U)
 (t:∀ U∈Y,¬ Disjoint (aI U) (aA H)) :
 (Y.card:Real)<=n*(b:Real)*D₀+dS H P*n:=by
 let supV:=λ F:aG n=>if Disjoint (aI F) (aA H) then F.biUnion (nbr H) else univ;have z:Y⊆P.biUnion (λ F=>(supV F).image (λ v=>insert v F)):=by
   intro U i;obtain⟨F,f,l,s⟩:=g U i;refine Q9 ⟨F,f,Q1 ?_⟩;have hb:1<=b:=by
     by_contra! m;have e:(aI U).card=0:=by rw[aI,aP,u U i,iW (by omega)]
     exact t U i (by rw[gx.mp e];simp)
   have j:F.card+1=U.card:=by rw[u U i,l,Nat.sub_add_cancel hb]
   unfold supV
   split
   next h=>exact E2 s j h (t U i)
   obtain⟨v,e⟩:=card_eq_one.mp (show(U\F).card=1 by rw[dV s];omega)
   exact⟨v,hR _,by rw[<-singleton_union,<-e,jL s]⟩
 apply aM (P3 ((aC z).trans ek));rw[fu];refine(aE (g:=λ F=>(b:Real)*D₀+(occ H F:Real)*n) ?_).trans ?_
 · intro F f
   refine(P3 iX).trans ?_;unfold supV
   split
   · apply fG _ (by positivity)
     apply aM (P3 ek);rw[fu];refine(aE λ v (_:v∈F)=>hd v).trans ?_;rw[M3,aD];exact aW (P3 (fb F f)) d0
   next m=>
     obtain⟨e,i,j⟩:=S5 m;have q:(1:Real)<=occ H F:=by
       exact_mod_cast (show 1<=occ H F from P9 ⟨e,Q3 ⟨i,j⟩⟩)
     rw[bB];linarith only[aW q (O4 n),ak (O4 b) d0]
 rw[aH,M3,aD,<-M5,E1 dp];linarith only[aW (P3 hp:(P.card:Real)<=n) (show 0<=(b:Real)*D₀ by positivity)]
def sV (n b:Nat):=2*((n:Real)*b*aV n^514+bE n (55/100)*n)*(1/pwr (b-1))
lemma yj (m:pJ b H P U):2<=occ P U:=by
 have e:(aI U∩D H P).card<=occ P U:=
   aC (eR (Subset.refl _) aO)
 have z:¬(aI U∩D H P).card<=1:=λ i=>m (.inl i);omega
lemma E3 (h:bs n b x)(hd:Gd H (aV n^514))
 (dp:ev P) (hp:P.card<=n) (fb:∀ F∈P,F.card<=b-1) (a:iU b H P)
 {Y:Mo n} (m:∀ U∈Y,pJ b H P U)
 (o:Y⊆eF b H):
 (∑ U∈Y,p (H∪P) {U})<=2*e7 n b n b 2+sV n b:=by
 have f:∀ F∈P,F.card<=b:=λ F v=>(fb F v).trans (cJ ..);have sub:Y⊆(univ:aG n).powersetCard b:=o.trans (aO.trans aO);have u:∀ U∈Y,U.card=b:=λ U i=>(O8 (sub i)).2;have t (U) (i:U∈Y):p (H∪P) {U}<=2*(cx b*boost P U):=by
   obtain⟨w,z⟩:=P0 (o i);have g:occ H U<=1:=by
     by_contra! g;exact z (O7 ⟨w,g⟩)
   simpa only[jO] using t6 (u U i) H P g
 rw[<-gi Y (topHit b P),kV];refine N1 ?_ ?_
 · let T:=Y.filter λ U=>¬topHit b P U
   have e:=uV h (R:=univ) (by rw[bB];omega) (k:=b) M9 (by omega)
     dp hp f (le_refl 2) (show T⊆_ from(aJ _ _).trans sub)
     (λ U i=>yj (m U (O6 i).1)) (by
       intro U i F v;have z:=JI fb (O6 i).2 F v;omega)
   rw[bB] at e;refine(aE λ U (i:U∈T)=>t U (O6 i).1).trans ?_;rw[<-M4,<-M4];exact bj e (by norm_num)
 let T:=Y.filter (topHit b P);have y (U) (i:U∈T):p (H∪P) {U}<=2*(1/pwr (b-1)):=by
   obtain⟨w,l⟩:=O6 i;simpa only[yi (bw h).2.1 dp (u U w) l] using t U w
 have e:=wO (Y:=T) hd (by positivity) dp hp f
   (λ U i=>u U (O6 i).1) (λ U i=>(O6 i).2)
   (λ U i w=>m U (O6 i).1 (.inr ⟨w,(O6 i).2⟩))
 refine(aE y).trans ?_;rw[M3,aD,sV];have v:=e.trans (N1 M9 (aW a.2.1 (O4 n)));linarith only[aW v (show 0<=1/pwr (b-1) by unfold pwr;positivity)]
lemma cleanLoss (h:bs n b x)(hr:85*n<=100*R.card)
 (dp:ev P) (hp:P.card<=n) (fb:∀ F∈P,F.card<=b-1)
 {Y:Mo n} (m:∀ U∈Y,pJ b H P U)
 (o:Y⊆O5 (b-1) H R):
 (∑ U∈Y,p (H∪P) {U})<=e7 n b R.card (b-1) 1:=by
 have f:∀ F∈P,F.card<=b:=λ F v=>(fb F v).trans (cJ ..);have sub:Y⊆R.powersetCard (b-1):=o.trans (aJ _ _);have d (U) (i:U∈Y):Disjoint (aI U) (aA H):=(O6 (o i)).2;have y:=uV h hr (cJ b 1) (by omega) dp hp f (by decide:1<=2)
   sub (λ U i=>yj (m U i)) (by
     intro U i F v;exact JI fb (λ w=>m U i (.inr ⟨d U i,w⟩)) F v)
 rw[M4] at y;refine aM (aE ?_) y;intro U i;have z:occ H U<=0:=by rw[occ,R5 (d U i),dY]
 simpa only[fY,N2] using t6 (O8 (sub i)).2 H P z
lemma rR (A Y:Mo n)(f:aG n->Test n)(l:Test n->Bool):
 d4 A ((Y.toList.map f).filter l)=∑ U∈Y with l (f U),a9 A (f U):=by
 let z:=λ U=>if l (f U) then a9 A (f U) else 0;have y (v:List (aG n)):d4 A ((v.map f).filter l)=(v.map z).sum:=by
   induction v with
   | nil=>simp[d4]
   | cons U v ih=>
     cases hl:l (f U) <;> simp[d4,hl,z] at ih ⊢ <;> exact ih
 rw[y,<-dL _ (nodup_toList _),toList_toFinset,bv]
lemma uW {i:Test n}(m:c9 b H P i=false):pJ b H P i.U:=by
 simpa[pJ,topHit,c9] using m
def a6 (H P:Mo n)(U:aG n):=(aI U∩D H P).card
def touched (b:Nat)(H P:Mo n):=(eF b H).filter λ U=>0<a6 H P U
def t7 (b:Nat)(H P:Mo n):=a7 H P (j6 (gY b H\exc b H P))
lemma o7 (H P:Mo n)(U:aG n):
 ¬c6 H P (ban U)↔0<a6 H P U:=by
 have e:aY H U∩D H P=aI U∩D H P:=by
   ext;simp only[aY,D,aR,ag];tauto
 rw[a6,<-e,cZ,nonempty_iff_ne_empty,Ne,<-aQ];rw[c6,disjoint_comm];simp[ban,aY,D,aA]
lemma rS (A:Mo n)(b:Nat)(H P:Mo n)(j:Test n->Bool):
 d4 A ((t7 b H P).filter j)=∑ U∈touched b H P with j (ban U),p A {U}:=by
 rw[t7,a7,j6,jz,rR];simp only[a9,ban,N2];refine aX ?_ (λ _ _=>rfl);ext U;have m:¬c6 H P (ban U)↔¬Disjoint (aY H U) (D H P):=by
   rw[c6,disjoint_comm];simp[ban,D,aY,aA]
 simp only[ac,ag,exc,touched,eF,Bool.and_eq_true,
    <-o7]
 change (U∈gY b H∧¬(U∈iA b H∧¬Disjoint (aY H U) (D H P)))∧
      (j (ban U)=true∧decide (¬c6 H P (ban U))=true) ↔ _
 rw[show(decide (¬c6 H P (ban U))=true)↔¬c6 H P (ban U) from ⟨of_decide_eq_true,decide_eq_true⟩,m];tauto
def sX (H P:Mo n)(w:aG n->Real):=a7 H P (i5 (aY H univ) w)
lemma yk (w:aG n->Real)(b:Nat):
 (sX H P w).filter (c9 b H P)=sX H P w:=by
 apply lW.mpr;intro i hi;obtain⟨e,m,rfl⟩:=R0 (Q4 hi).1;have j:e.card=2:=(O8 (P0 (mem_toList.mp m)).1).2;have g:(aI e∩D H P).card<=1:=by
   refine(aC aN).trans ?_;rw[aI,aP,j];decide
 exact decide_eq_true (.inl g)
def uX (b:Nat)(H P:Mo n):=
 d4 (H∪P) ((t7 b H P).filter λ i=> !c9 b H P i)
lemma wP (h:bs n b x)(hd:Gd H (aV n^514))
 (dp:ev P) (hp:P.card<=n) (fb:∀ F∈P,F.card<=b-1) (a:iU b H P):
 uX b H P<=2*e7 n b n b 2+sV n b:=by
 rw[uX,rS];have g:(touched b H P).filter (λ U=> (!c9 b H P (ban U))=true) ⊆ eF b H:=
   (aJ _ _).trans (aJ _ _)
 exact(E3 (Y:=(touched b H P).filter (λ U=> (!c9 b H P (ban U))=true)) h hd dp hp fb a (λ U i=>
   uW (i:=ban U) (by simpa only[Bool.not_eq_true'] using (O6 i).2)) g)
lemma Ks (b:Nat)(H P:Mo n)(w:aG n->Real):
 d4 (H∪P) ((a7 H P (b9 b H P w)).filter λ i=> !c9 b H P i)=uX b H P:=by
 have y:((sX H P w).filter λ i=> !c9 b H P i)=[]:=by
   apply List.eq_nil_iff_forall_not_mem.mpr;intro i hi;obtain⟨z,u⟩:=Q4 hi;simp[lW.mp (yk w b) i z] at u
 unfold sX a7 at y;rw[b9,a7,dB,dB,y,jY];rfl
lemma E4 (h:bs n b x)(hr:85*n<=100*R.card)
 (dp:ev P) (hp:P.card<=n) (fb:∀ F∈P,F.card<=b-1) {q:Real} (q0:0<=q):
 d4 (H∪P) ((i5 (O5 (b-1) H R) (λ _=> -q)).filter λ i=> !c9 b H P i)<=
 q*e7 n b R.card (b-1) 1:=by
 unfold i5;rw[rR];simp only[a9,<-M4];have c:1-exp (min (-q) 0)<=q:=by rw[eO (by linarith)];linarith[fg (-q)]
 refine bk c ?_ (M6 λ _ _=>(pp ..).le) q0;apply cleanLoss h hr dp hp fb _ (aJ _ _);intro U i;have g:=(O6 i).2;rw[Bool.not_eq_true'] at g;exact uW g
lemma JJ (h:bs n b x)(j M k:Nat):
 e7 n b M k j=
 2*nu M k*(aV n^60/(n:Real)^2)+n*((b:Real)+1)*(2*(aV n^10/(n:Real)^j)):=by
 have np:0<(n:Real):=by linarith only[(bw h).1]
 rw[e7,cW,cW,<-fH (n:Real) j,<-fH (n:Real) 2];unfold rate bE;rw[<-rpow_sub np,<-rpow_sub np];norm_num
set_option maxHeartbeats 2400000 in
lemma uY (h:bs n b x){q:Real}(_q0:0<=q)
 (qv:q*nu M (b-1)<=n) (qn:q*n<=aV n^200):
 q*e7 n b M (b-1) 1+(2*e7 n b n b 2+sV n b)<=1/10000:=by
 let T:=aV n;have t:1000<=T:=h.small.2.2.2;have tp:0<T:=by linarith
 have np:0<(n:Real):=by linarith only[(bw h).1]
 have eq:(n:Real)=T^1000:=by unfold T;rw[cW];norm_num[bE]
 have mu:nu n b<=T^1510:=by
   rw[h.mean,show T^1510=bE n (1510/1000) by unfold T;rw[cW];norm_num]
   exact jv (by linarith only[(bw h).1]) (by linarith[h.hi])
 have y:bE n (55/100)=T^550:=by unfold T;rw[cW];norm_num
 have bp:(b:Real)<=T:=h.small.2.1;have d:(b:Real)+1<=2*T:=by linarith
 have w:1/pwr (b-1)<=2*T^2/(n:Real)^2:=(iJ
     (by unfold pwr;positivity) (by positivity)).mpr
     (by rw[N2];exact(bw h).2.2.2.2.2.1)
 have a:q*e7 n b M (b-1) 1<=
     2*n*(T^60/(n:Real)^2)+T^200*(2*T)*(2*(T^10/n)):=by
   rw[JJ h,jO,eV];apply N1
   · linarith only[aW qv (show 0<=T^60/(n:Real)^2 by positivity)]
   rw[<-aT q,<-aT q (n:Real)];exact aW (bk qn d (by positivity) (by positivity)) (by positivity)
 have e:e7 n b n b 2<=
     2*T^1510*(T^60/(n:Real)^2)+n*(2*T)*(2*(T^10/(n:Real)^2)):=by
   rw[JJ h];exact N1 (aW (bj mu (by norm_num)) (by positivity))
     (aW (bj d np.le) (by positivity))
 have c:sV n b<=2*(n*T*T^514+T^550*n)*(2*T^2/(n:Real)^2):=by
   rw[sV,y];exact bk (bj (N1 (aW (bj bp np.le) (by positivity)) M9)
     (by norm_num)) w (by unfold pwr;positivity) (by positivity)
 apply aM (N1 a (N1 (bj e (by norm_num:(0:Real)<=2)) c))
 field_simp;rw[eq];have g (i:Nat) (z:i<=1900):1000000*T^i<=T^2000:=by
   linarith only[a8 t (by omega:i<1901),a8 t (by decide:1901<2000)]
 linarith only[g 1060 (by decide),g 1211 (by decide),g 1570 (by decide),
   g 1011 (by decide),g 1517 (by decide),g 1552 (by decide),show 0<=T^2000 by positivity]
lemma pu {c:Nat}(p:P∈dF R K c r):
 ev P∧P.card<=n∧∀ F∈P,F.card<=c:=by
 simp only[dF,kJ,ac] at p;have g:=p.1.2.1;refine⟨g,?_,λ F f=>(p.1.2.2.2.2 F f).2⟩
 calc
   _=∑ _∈P,1:=by simp
   _<=∑ F∈P,F.card:=aE λ F f=>(p.1.2.2.2.2 F f).1
   _=(fz P).card:=(iC (show(P:Set (aG n)).PairwiseDisjoint id from g)).symm
   _<=n:=by simpa using gA (fz P)
set_option maxRecDepth 24576 in
lemma qScale (a:bs n b x)(p:fQ b k (x-1) H M K r)(hx:996/1000<x):
 let V:=nu M (b-1);let q:=if x-1<=46/100 then (r (b-1):Real)/V else 0
 0<V∧0<=q∧q*V<=n∧q*n<=aV n^200:=by
 intro V q;have np:0<(n:Real):=by linarith only[(bw a).1]
 have tp:0<aV n:=by linarith only[a.small.2.2.2]
 have hi:(n:Real)^2<=aV n^200*V:=denseNu a hx (D3 p);have vp:0<V:=pos_of_mul_pos_right ((by positivity:(0:Real)<(n:Real)^2).trans_le hi) (by positivity)
 have l:1<=b-1:=by have:=(bw a).2.1;omega
 have mn:(r (b-1):Real)<=n:= (fR p.2.2.2.2.2.1 l).1.trans (P3 p.2.2.2.1.2.1);refine⟨vp,?_⟩;unfold q
 split
 · refine⟨by positivity,by rw[bI _ vp.ne'];exact mn,?_⟩
   rw[du,bW vp];exact(aW mn np.le).trans (by rw[<-sq];exact hi)
 simp;positivity
set_option maxHeartbeats 1600000 in
lemma vI (a:bs n b x)(hf:(dE b H).Nonempty)(hx:996/1000<x)
 (p:fQ b k (x-1) H M K r) {i:gS n}
 (hi:i∈(dA b k (x-1) H M K r).C) (z:Real):
 let q:=if x-1<=46/100 then (r (b-1):Real)/nu M (b-1) else 0
 yg b H i.2 z (c7 b H q 1 i) (c9 b H i.2)<=1/10000:=by
 intro q;obtain⟨_,v,s,m⟩:=O6 hi;obtain⟨dp,hp,fb⟩:=pu s;have u:(cC i.1).card=M:=(O6 v).2.1;have hr:85*n<=100*(cC i.1).card:=by rw[u];exact p.2.2.2.1.1
 have hd:=(i6 a p.1.1 hr hf).1.deg;obtain⟨_,q0,qv,qn⟩:=qScale a p hx;let t:=c7 b H q 1 i;have c:d4 (H∪i.2) (t.ts.filter λ j=> !c9 b H i.2 j)<=
     q*e7 n b M (b-1) 1:=by
   dsimp only[t,c7];rw[N2,<-u];exact E4 a hr dp hp fb q0
 have w:=(Ks b H i.2 (λ e=>z*t.w e)).le.trans (wP a hd dp hp fb m);simp only[yg,dB,d4,mV,mW];exact(N1 c w).trans (uY a q0 qv qn)
lemma pZ (b:Nat)(H P:Mo n):
 (∑ U∈touched b H P,(a6 H P U:Real)*p H {U})=∑ e∈D H P,dU b H e:=by
 simp only[dU,touched,bv];rw[fE (s:=D H P)];refine aX rfl λ U _=>?_;have g:(D H P).filter (λ e=>e∈aY H U)=aI U∩D H P:=by
   ext;simp only[ac,aY,D,ag,aR];tauto
 rw[<-bv,g,M3,aD];have e:p H {U}=cI (aY H U):=by simp[p,D,aA,aY]
 rw[e]
 split
 · rfl
 next m=>rw[show(aI U∩D H P).card=0 from fN m,gE,eL]
lemma f9 (H P:Mo n)(U:aG n):
 p (H∪P) {U}=pwr (a6 H P U)*p H {U}:=by
 have e:aY H U∩D H P=aI U∩D H P:=by
   ext;simp only[aR,D,aY,ag];tauto
 have g:aY H U\D H P=D (H∪P) {U}:=by
   rw[l8];ext;simp only[aY,D,ag,bF];tauto
 have u:=bO (aY H U) (D H P);rw[e,g] at u;have y:D H {U}=aY H U:=by simp[D,aY,aA]
 unfold p cI pwr a6;rw[y,<-u,cr];field_simp
def fans (b:Nat)(P:Mo n):=((univ:aG n).powersetCard b).filter (topHit b P)
lemma fanSize (s:P∈dF R K (b-1) r)(hb:4<=b)(_hn:b<=n):
 (fans b P).card=r (b-1)*(n-(b-1)):=by
 let T:=P.filter λ F=>F.card=b-1;let g:=λ F:aG n=>((univ:aG n).powersetCard b).filter λ U=>F⊆U;have d:= (pu s).1;have q:fans b P=T.biUnion g:=by
   ext U;simp only[fans,T,g,bN,ac,topHit];grind
 have e (F) (f:F∈T):(g F).card=n-(b-1):=by
   have l:=(O6 f).2;unfold g;rw[i9 (bT _) (by omega),bB,l,show b-(b-1)=1 by omega,jT]
 have y:(T:Set (aG n)).PairwiseDisjoint g:=by
   intro F f G j ne;refine Q7 λ U i k=>?_;obtain⟨a,o⟩:=O6 f;obtain⟨c,l⟩:=O6 j;have h:=aC (mN (O6 i).2 (O6 k).2);rw[cQ (d a c ne),o,l,(O8 (O6 i).1).2] at h;omega
 have st:=s;simp only[dF,ac] at st;have z:T.card=r (b-1):=st.2 _ (fo.mpr ⟨by omega,M9⟩)
 rw[q,iC y,aX rfl e,M3,smul_eq_mul,z]
lemma t8 (dp:ev P)(i:U∈fans b P)(g:Disjoint (aI U) (aA H)):
 a6 H P U=(b-1).choose 2:=by
 obtain⟨m,F,f,l,s⟩:=O6 i;have e:aI U∩D H P=aI U∩aA P:=by
   ext t;simp only[D,aR,ag];exact⟨λ h=>⟨h.1,h.2.1⟩,λ h=>⟨h.1,h.2,Q6 g h.1⟩⟩
 rw[a6,e];change occ P U=_;rw[tY dp f,T8 s,l];have a:(U\F).card<=1:=by rw[dV s,l,(O8 m).2];omega
 have t:occ P (U\F)=0:=by
   by_contra! z;obtain⟨V,_,v⟩:=D9 (jA z);have u:((U\F)∩V).card<=1:=(aC aN).trans a;omega
 rw[t,hO]
lemma vJ (hb:4<=b)(m:U.card=b)(g:Disjoint (aI U) (aA H)):
 U∈eF b H:=by
 have t:U∈gY b H:=by
   refine P1 ⟨O9 ⟨bT _,m⟩,λ i=>?_⟩;obtain⟨e,l⟩:=powersetCard_nonempty.mpr (by omega:2<=U.card)
   exact Q6 g l (Q9 ⟨U,i,l⟩)
 exact P1 ⟨t,λ i=>by
   have h:=(O6 i).2;rw[R5 g,dY] at h;omega⟩
lemma t9 (hb:2<=b)(dp:ev P)(i:U∈fans b P)(g:Disjoint (aI U) (aA H)):
 p (H∪P) {U}=1/pwr (b-1):=by
 obtain⟨t,w⟩:=O6 i;have m:=(O8 t).2;have y:boost P U=pwr (a6 H P U):=by
   have e:aI U∩D H P=aI U∩aA P:=by
     ext t;simp only[D,aR,ag];exact⟨λ h=>⟨h.1,h.2.1⟩,λ h=>⟨h.1,h.2,Q6 g h.1⟩⟩
   rw[boost,hit,fH,a6,e,pwr]
 have h:p H {U}=cx b:=by
   rw[fS m,p,D];rw[show aA ({U}:Mo n)=aI U by simp[aA],cj g]
 rw[f9,h,<-y,cY,yi hb dp m w]
lemma rT (j:Nat): (j:Real)+1<=pwr j:=by
 induction j with
 | zero=>norm_num[pwr]
 | succ j ih=>unfold pwr at *;rw[iK,nB];linarith[O4 (α:=Real) j]
lemma E5 {c:Nat}(hc:7<=c):
 ((c.choose 2:Real)+1)*pwr c<=pwr (c.choose 2):=by
 have y:(c.choose 2:Real)+1<=((c:Real)+1)^2:=by
   have a:(c.choose 2:Real)<=(c:Real)^2:=by exact_mod_cast fd c 2
   linarith[O4 (α:=Real) c]
 have u:3*c<=c.choose 2:=by
   have h:(7:Real)<=c:=by exact_mod_cast hc
   suffices 3*(c:Real)<=(c.choose 2:Real) by exact_mod_cast this
   rw[cG];nlinarith
 refine(aW (y.trans (kI (by positivity) (rT c) 2))
   (show 0<=pwr c by unfold pwr;positivity)).trans ?_
 unfold pwr;rw[<-lC,<-cr,show c*2+c=3*c by omega]
 exact fT (by norm_num) u
def n7 (b:Nat)(H P:Mo n):=(fans b P).filter λ U=>Disjoint (aI U) (aA H)
lemma JK (hb:8<=b)(dp:ev P)(i:U∈n7 b H P):
 U∈touched b H P ∧ c9 b H P (ban U)=true ∧ 2<=a6 H P U:=by
 obtain⟨v,g⟩:=O6 i;have z:2<=a6 H P U:=by
   rw[t8 dp v g];exact Nat.le_trans (by decide:2<=cS 3 2) (cH _ (by omega))
 obtain⟨m,y⟩:=O6 v;refine⟨O7 ⟨vJ (by omega) (O8 m).2 g,by omega⟩,?_,z⟩
 exact decide_eq_true (.inr ⟨g,y⟩)
lemma LY (i:U∈touched b H P)(j:c9 b H P (ban U)=true)
 (m:1<a6 H P U):U∈n7 b H P:=by
 have y:=of_decide_eq_true j;have q:=y.resolve_left (not_le.mpr m);exact O7 ⟨O7 ⟨(P0
   (P0 (O6 i).1).1).1,q.2⟩,q.1⟩
def j7 (H P:Mo n)(U:aG n):=((a6 H P U:Real)+1)*p H {U}
lemma yY (U:aG n)(H P:Mo n):
 j7 H P U<=p (H∪P) {U}:=by
 rw[f9,j7];exact aW (rT _) (pp ..).le
lemma E6 (hb:8<=b)(dp:ev P)(i:U∈n7 b H P):
 j7 H P U<=1/pwr (b-1)^2:=by
 obtain⟨v,g⟩:=O6 i;have t:=t9 (by omega:2<=b) dp v g
 have e:=t8 dp v g;rw[f9,e] at t;have d:0<pwr (b-1):=by unfold pwr;positivity
 apply eG _ d;rw[j7,e,aT,show 1/pwr (b-1)^2*pwr (b-1)=1/pwr (b-1) by field_simp,<-t]
 linarith only[aW (E5 (by omega:7<=b-1)) (pp H {U}).le]
lemma ua (hb:8<=b)(dp:ev P)(i:U∈touched b H P):
 let w:=c9 b H P (ban U);let z:=p (H∪P) {U};let t:=1/pwr (b-1);let g:=j7 H P U+(if U∈n7 b H P then t else 0)-(if w then z else 0)
 0<=g∧g<=(if !w then z else 0)+(if U∈n7 b H P then 1/pwr (b-1)^2 else 0):=by
 intro w z t g;have a:0<=j7 H P U:=ak (by positivity) (pp ..).le
 unfold g;by_cases e:U∈n7 b H P
 · have f:=JK hb dp e
   obtain⟨v,y⟩:=O6 e;have m:z=t:=t9 (by omega) dp v y
   have u:w=true:=f.2.1;simpa[e,u,m] using And.intro a (E6 hb dp e)
 by_cases v:w=true
 · have y:a6 H P U=1:=by
     have h:= (O6 i).2;have u:¬1<a6 H P U:=λ m=>e (LY i v m);omega
   have f:j7 H P U=z:=by
     unfold j7 z;rw[f9,y];norm_num[pwr]
   simp[e,v,f]
 have m:w=false:=Bool.eq_false_iff.mpr v;simpa[e,m] using And.intro a (yY U H P)
def ud (b:Nat)(H P:Mo n):=
 let v:=t7 b H P
 d4 H v-d4 (H∪P) (v.filter (c9 b H P))+
   ∑ e∈D H P,dU b H e
set_option maxHeartbeats 1600000 in
lemma Jp (hb:8<=b)(dp:ev P)(H:Mo n):
 let c:=b-1;let m:=((n7 b H P).card:Real)
 0<=ud b H P+m*(1/pwr c) ∧
 ud b H P+m*(1/pwr c)<=uX b H P+m*(1/pwr c^2):=by
 intro c m;let T:=touched b H P;let B:=n7 b H P;let j:=c9 b H P;let f:=λ U=>j7 H P U+(if U∈B then 1/pwr c else 0)-
     (if j (ban U) then p (H∪P) {U} else 0)
 have a:0<=∑ U∈T,f U:=M6 λ U i=>(ua hb dp i).1;have d:(∑ U∈T,f U)<=∑ U∈T,((if !j (ban U) then p (H∪P) {U} else 0)+
      (if U∈B then 1/pwr c^2 else 0)):=aE λ U i=>(ua hb dp i).2
 have t:T.filter (·∈B)=B:=by
   ext U;rw[ac];exact⟨λ h=>h.2,λ h=>⟨(JK hb dp h).1,h⟩⟩
 have w:d4 H (t7 b H P)=∑ U∈T,p H {U}:=by
   simpa[T] using rS H b H P (λ _=>true)
 have l:(∑ U∈T,j7 H P U)=(∑ e∈D H P,dU b H e)+d4 H (t7 b H P):=by
   simp only[j7,jq,N2,aH,w,<-pZ,T]
 have m1: (∑ U∈T,f U)=ud b H P+m*(1/pwr c):=by
   unfold f;rw[bC,aH,<-bv,<-bv,t,M3,aD,
     l,ud]
   rw[rS];unfold m B T j;ring
 rw[m1] at a d;rw[aH,<-bv,<-bv,t,M3,aD] at d;rw[uX,rS];exact⟨a,d⟩
lemma rU (a:bs n b x)(hd:Gd H (aV n^514))
 (s:P∈dF R K (b-1) r) (v:iU b H P) (hb:8<=b) :
 let c:=b-1;let m:=(r c:Real);let w:=((n7 b H P).card:Real)
 w<= m*n∧m*n<=w+n*(b:Real)+(n*(b:Real)*aV n^514+bE n (55/100)*n) ∧ m<=n:=by
 intro c m w;obtain⟨dp,hp,fb⟩:=pu s;have hn:b<=n:=by
   have z:1000*b<=n:=by exact_mod_cast (bw a).2.2.1
   omega
 have st:=s;simp only[dF,ac] at st;have mn:m<=n:=P3 ((st.2 c
   (fo.mpr ⟨by unfold c;omega,M9⟩)).symm.le.trans ((jG ..).trans hp))
 let Y:=(fans b P).filter λ U=>¬ Disjoint (aI U) (aA H);have g:=wO (Y:=Y) hd (by positivity) dp hp
   (λ F f=>(fb F f).trans (cJ ..))
   (λ U i=>(O8 (O6 (O6 i).1).1).2)
   (λ U i=>(O6 (O6 i).1).2)
   (λ U i=>(O6 i).2)
 have z: w+(Y.card:Real)=m*(n-(c:Real)):=by
   have y:(n7 b H P).card+Y.card=r c*(n-c):=by
     rw[<-fanSize s (by omega) hn]
     exact jJ ..
   rw[<-dI,y,ku,gX (by unfold c;omega)]
 have cb:(c:Real)<=b:=P3 (cJ ..);refine⟨by linarith only[z,O4 (α:=Real) Y.card,ak (show 0<= m from O4 _) (O4 c)],
   ?_,mn⟩
 linarith only[z,g,aW v.2.1 (O4 n),bk mn cb (O4 c) (O4 n)]
lemma vK (a:bs n b x)(hd:Gd H (aV n^514))
 (s:P∈dF R K (b-1) r) (v:iU b H P):
 uX b H P+sV n b<=2/10000:=by
 obtain⟨dp,hp,fb⟩:=pu s;have t:=uY (M:=n) a (le_refl (0:Real))
   (by rw[eL];positivity) (by rw[eL];exact bH (aV n^100) |>.trans_eq (by ring))
 rw[eL,ir] at t;have y:=wP a hd dp hp fb v;have u:0<=e7 n b n b 2:=by unfold e7 nu rate bE;positivity
 linarith only[y,t,u]
lemma yZ (a:bs n b x):
 (n:Real)*b*(1/pwr (b-1))+(n:Real)^2*(1/pwr (b-1)^2)<=1/10000:=by
 let T:=aV n;have t:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have np:0<(n:Real):=by linarith only[(bw a).1]
 have eq:(n:Real)=T^1000:=by unfold T;rw[cW];norm_num[bE]
 have w:1/pwr (b-1)<=2*T^2/(n:Real)^2:=(iJ
     (by unfold pwr;positivity) (by positivity)).mpr
     (by rw[N2];exact(bw a).2.2.2.2.2.1)
 have v:=kI (by unfold pwr;positivity) w 2
 rw[mA,one_pow] at v;refine aM (N1 (bk (bj a.small.2.1 np.le) w
   (by unfold pwr;positivity) (by positivity)) (bj v (bH (n:Real)))) ?_
 change (n:Real)*T*(2*T^2/n^2)+n^2*(2*T^2/n^2)^2<=_;field_simp;rw[eq];linarith only[a8 t (by decide:4<1500),a8 t (by decide:1003<1500),
   a8 t (by decide:1500<2000),show 0<=T^1500 by positivity]
set_option maxHeartbeats 1600000 in
lemma xG (a:bs n b x)(hd:Gd H (aV n^514))
 (s:P∈dF R K (b-1) r) (v:iU b H P):
 let c:=b-1;let z:=ud b H P+(r c:Real)*n/pwr c
 0<=z∧z<=3/10000:=by
 intro c z;have hb:8<=b:=by
   exact_mod_cast (show(8:Real)<=b by linarith[a.bL.1,(dN a.big).1])
 obtain⟨l,u⟩:=Jp hb (pu s).1 H;obtain⟨y,w,m⟩:=rU a hd s v hb;have d:=vK a hd s v;have g:=yZ a;have j:0<1/pwr (b-1):=by unfold pwr;positivity
 have r':((n7 b H P).card:Real)<=(n:Real)^2:=
   y.trans ((aW m (O4 n)).trans_eq (sq _).symm)
 unfold sV at d;have t:0<=(n*(b:Real)*aV n^514+bE n (55/100)*n)*(1/pwr (b-1)):=
   ak (by unfold bE;positivity) j.le
 unfold z c;rw[show(r (b-1):Real)*n/pwr (b-1)=(r (b-1):Real)*n*(1/pwr (b-1)) by ring]
 constructor
 · linarith only[l,aW y j.le]
 linarith only[u,aW w j.le,d,g,t,aW r' (show 0<=1/pwr (b-1)^2 by unfold pwr;positivity)]
lemma E7 (H P:Mo n)(w:aG n->Real):
 d4 H (sX H P w)-d4 (H∪P) (sX H P w)=
   ∑ e∈D H P,(exp (min (w e) 0)-1)/2:=by
 unfold sX a7 i5;rw[rR,rR,<-bC];refine aX ?_ ?_
 · ext e
   rw[ac];constructor
   · rintro⟨h,q⟩
     have g:e.card=2:=(O8 (P0 h).1).2;have v:¬Disjoint (D H P) (aI e\aA H):=by
       simpa[c6,D,aA] using of_decide_eq_true q
     obtain⟨a,m,u⟩:=S5 v;obtain⟨s,l⟩:=O8 (P0 u).1;exact aL s (by rw[l,g]) ▸ m
   intro i;obtain⟨j,t⟩:=P0 i;refine⟨P1 ⟨cR P j,t⟩,decide_eq_true ?_⟩;intro d;apply Q6 d i;change e∈D H {e};rw[D,show aA ({e}:Mo n)=aI e by simp[aA],t5 i]
   exact P1 ⟨jy _,t⟩
 intro e i;obtain⟨j,t⟩:=P0 i;have l:D H {e}={e}:=by
   rw[D,show aA ({e}:Mo n)=aI e by simp[aA],t5 i]
   ext;simp;grind
 have g:D (H∪P) {e}=∅:=by
   rw[l8,t5 i];exact eE.mpr (S6 (cF _ j))
 simp only[a9,p,l,g,cI,pwr,dY,gj,jO,fY];ring
def links (A:Mo n)(u v:Word n):=
 bil A v u+(bil A v v-(v.map λ i=>i.a*oi A {i.U} i).sum)/2
def h8 (b:Nat)(H P:Mo n):=
 ∑ e∈D H P,((bS n b)^2/2-(d b-1)*bS n b*dU b H e)
def oj (b:Nat)(H P:Mo n)(h:Real)(U:Data n):=
 let j:=c9 b H P
 let w:=λ e=>h*U.w e
 let t:=b9 b H P w
 let f:=f5 H P t
 let v:=a7 H P t
 U.l+(∑ e∈aY H univ,(w e)^2/8)+(∑ e∈D H P,(exp (min (w e) 0)-1)/2)-
   d4 (H∪P) (U.ts.filter j)+
   (links (H∪P) f ((U.ts++v).filter j)-links H f v+h8 b H P)
lemma xH (A:Mo n)(t u:Word n):
 d4 A (t++u)=d4 A t+d4 A u:=by simp[d4]
set_option maxHeartbeats 1600000 in
lemma E8 (b:Nat)(H P:Mo n)(h:Real)(U:Data n):
 vF b H P h U (c9 b H P)=oj b H P h U+ud b H P:=by
 let w:=λ e=>h*U.w e;have s:a7 H P (b9 b H P w)=sX H P w++t7 b H P:=by
   rw[b9,a7,dB];rfl
 have c:cost b H P=h8 b H P+∑ e∈D H P,dU b H e:=by
   rw[h8,cost,<-aH];exact aX rfl λ e _=>by rw[jQ];ring
 have v (A:Mo n) (u t:Word n):oM A u t= -d4 A t+links A u t:=by
   unfold oM links;ring
 simp only[vF,oj,ud,v,c];dsimp only[w] at s;rw[s,dB,dB,yk,xH,xH,xH,<-E7];ring
def ue (b k:Nat)(y:Real)(H:Mo n)(M K:Nat)(r:fB):=
 let c:=b-1
 let m:=(r c:Real)
 let V:=nu M c
 let f:=dD c r
 let q:=if y<=46/100 then m/V else 0
 let h:=2*(q*V*d c-f)/d M
 let s:=1+10/bE n (1/5)
 let Z:=λ t:Real=>(t^2/2-t)*(f^2/d M+q*m)
 ∀ i∈(dA b k y H M K r).C,
  let B:=λ t=>c7 b H q t i
  let j:=c9 b H i.2
  Z 1-18/10000<=oj b H i.2 h (B 1)-kept b H i.2 h (B 1) j ∧
  oj b H i.2 h (B s)+kept b H i.2 h (B s) j<=Z s+29997/10000
def residual:=Reg λ n b x=>∀ k (H:Mo n),kU n k->(dE b H).Nonempty ->
 (996/1000<x->∀ M K r,fQ b k (x-1) H M K r-> ue b k (x-1) H M K r)
lemma Kx {S T X Y P Q V W D E:Real}
 (l:S-18/10000<=P-V) (u:Q+W<=T+29997/10000)
 (f:0<=X+Y) (g:X+Y<=3/10000) (a:D<=1/10000) (m:E=V+2*D):
 -Y+S-1/500<=P+X-E∧Q+X+W<= -Y+T+3:=by constructor <;> linarith
set_option maxHeartbeats 1800000 in
lemma uf (g:residual):D6:=by
 filter_upwards[g] with n f
 intro b x a k H hk hf hx M K r p;unfold tX;intro c m V y q h s Z i hi;obtain⟨_,v,u,t⟩:=O6 hi;have e:(cC i.1).card=M:=(O6 v).2.1;have hr:85*n<=100*(cC i.1).card:=by rw[e];exact p.2.2.2.1.1
 have hd:=(i6 a p.1.1 hr hf).1.deg;obtain⟨l,w⟩:=xG a hd u t;have z:=vI a hf hx p hi h;have j:=f b x a k H hk hf hx M K r p i hi;dsimp only[Z];rw[E8,E8,jP,neg_div];exact Kx j.1 j.2 l w z rfl
lemma xI (g:residual):locSingle:=D7 (uf g)
def bump (b:Nat)(H P:Mo n)(U:aG n):=
 let c:=b-1
 let t:=a6 H P U
 if topHit b P U then 1-cx c else if t<=1 then t*cx c else -cx c
lemma xJ (i:U∈O5 (b-1) H R)(P:Mo n):
 (if c9 b H P (ban U) then p (H∪P) {U} else 0)=cx (b-1)+bump b H P U:=by
 obtain⟨u,g⟩:=O6 i;have m:=(O8 u).2;have h:p H {U}=cx (b-1):=by
   rw[fS m,p,D,show aA ({U}:Mo n)=aI U by simp[aA],cj g]
 by_cases y:topHit b P U
 · have z:c9 b H P (ban U)=true:=decide_eq_true (.inr ⟨g,y⟩)
   have l:D (H∪P) {U}=∅:=by
     obtain⟨F,f,q,t⟩:=y;have v:=aL t (by rw[m,q])
     rw[l8,eE];exact λ _ j=>cF _ (Q9 ⟨F,f,v.symm ▸ j⟩)
   simp[z,p,l,cI,pwr,bump,y]
 have z:(c9 b H P (ban U)=true)↔a6 H P U<=1:=by
   refine⟨λ v=>(of_decide_eq_true v).resolve_right (λ w=>y w.2),λ v=>decide_eq_true (.inl v)⟩
 rw[f9,h,bump];simp only[bA y,z]
 split
 next t=>interval_cases a6 H P U <;> norm_num[pwr];ring
 ring
def ry (b:Nat)(H P:Mo n)(R:aG n)(Q:Real):=
 let c:=b-1
 let B:=O5 c H R
 let α:=1-exp (-Q)
 (Q-α)*((B.card:Real)/pwr (c.choose 2))-Q*centerB b H R-
    α*∑ V∈B,bump b H P V
lemma uG (b:Nat)(H:Mo n)(i:gS n){q s:Real}(a:0<= s*q):
 let U:=c7 b H q s i
 U.l-d4 (H∪i.2) (U.ts.filter (c9 b H i.2))=
   ry b H i.2 (cC i.1) (s*q):=by
 let R:=cC i.1;let B:=O5 (b-1) H R;let P:=i.2;have y:(∑ V∈B with c9 b H P (ban V),p (H∪P) {V})=
     (B.card:Real)/pwr ((b-1).choose 2)+∑ V∈B,bump b H P V:=by
   rw[bv,aX rfl (λ V h=>xJ h P),aH,M3,aD];rw[cx,d,kz (by norm_num:(0:Real)<=2),fH,es,pwr]
 dsimp only[c7,i5];rw[rR];simp only[a9,eO (neg_nonpos.mpr a),<-M4];change s*(q*((B.card:Real)/pwr ((b-1).choose 2))-q*centerB b H R)-
   (1-exp (-(s*q)))*(∑ V∈B with c9 b H P (ban V),p (H∪P) {V})=_
 rw[y];unfold ry B R P;ring
def oV (b:Nat)(H P:Mo n)(h:Real)(U:Data n):=
 let w:=λ e=>h*U.w e
 let t:=b9 b H P w
 let f:=f5 H P t
 let v:=a7 H P t
 links (H∪P) f ((U.ts++v).filter (c9 b H P))-links H f v+h8 b H P
set_option maxHeartbeats 1500000 in
lemma Ky {i:gS n}(s₀:i.2∈dF (cC i.1) K (b-1) r)(hc:1<=b-1)
 (H:Mo n) (h:Real) {s q:Real} (a:0<= s*q):
 let R:=cC i.1;let U:=c7 b H q s i
 oj b H i.2 h U=ry b H i.2 R (s*q)+
   (aY H R).card*((h*s)^2/8)+(D H i.2).card*((exp (min (h*s) 0)-1)/2)+
   oV b H i.2 h U:=by
 intro R U;have z:= (o6 s₀ hc H).1;have m:aY H R⊆aY H univ:=dk (bD (bT R)) (Subset.refl _);have t: (∑ e∈aY H univ,(h*U.w e)^2/8)=(aY H R).card*((h*s)^2/8):=by
   rw[<-dT m (f:=λ e=>(h*U.w e)^2/8)
     (λ e _ j=>by simp[U,c7,show e∉aY H (cC i.1) from j])]
   rw[<-aD,<-M3];exact aX rfl λ e j=>by simp[U,c7,show e∈aY H (cC i.1) from j]
 have y: (∑ e∈D H i.2,(exp (min (h*U.w e) 0)-1)/2)=
     (D H i.2).card*((exp (min (h*s) 0)-1)/2):=by
   rw[<-aD,<-M3];exact aX rfl λ e j=>by simp[U,c7,z j]
 have f:U.l-d4 (H∪i.2) (U.ts.filter (c9 b H i.2))=ry b H i.2 R (s*q):=
   uG b H i a
 simp only[oj,oV,t,y,<-f];ring
set_option maxHeartbeats 1800000 in
lemma vL {i:gS n}(u:i.2∈dF (cC i.1) K (b-1) r)
 (hc:1<=b-1) (H:Mo n) {s q:Real} (a:0<= s*q)
 (hn:0<d M) (v:0<nu M (b-1)) (eq:q=(r (b-1):Real)/nu M (b-1)∨q=0):
 let c:=b-1;let R:=cC i.1;let V:=nu M c;let m:=(r c:Real);let N:=d M;let f:=dD c r;let h:=2*(q*V*d c-f)/N;let U:=c7 b H q s i;let Q:=s*q;let J:=s*h/2;let G:=Q*V*d c/N;let C:=centerB b H R
 oj b H i.2 h U-(s^2/2-s)*(f^2/N+q*m)=
   (ry b H i.2 R Q-(-Q*C-G*f+Q^2*V/2-Q*m))+
   ((aY H R).card*((h*s)^2/8)+(D H i.2).card*((exp (min (h*s) 0)-1)/2)-(N*J^2/2+J*f))+
   (oV b H i.2 h U-(Q*C+G^2*N/2-G*J*N)):=by
 intro c R V m N f h U Q J G C;have t:=yV 0 C f m (d c) s hn v eq;have p:=Ky u hc H h a;dsimp only at p t;dsimp only[c,R,V,m,N,f,h,U,Q,J,G,C] at *;linarith only[p,t]
set_option maxRecDepth 24576 in
lemma LZ (a:bs n b x){Q T:Real}(u:0<=Q)(w:Q<=1)(p:0<=T)
 (l:Q*T<=2*n) (z:Q*n<=2*aV n^200):
 |(Q-(1-exp (-Q)))*T-Q^2*T/2|≤1/10000:=by
 have e:=Real.exp_bound (x:= -Q) (n:=3) (by rwa[abs_neg,cK u]) (by decide)
 rw[abs_neg,cK u] at e;norm_num[sum_range_succ,kR] at e;have g: |Q-(1-exp (-Q))-Q^2/2|≤Q^3:=by
   rw[N3] at e ⊢;constructor <;> linarith only[e.1,e.2,show 0<=Q^3 by positivity]
 rw[show(Q-(1-exp (-Q)))*T-Q^2*T/2=(Q-(1-exp (-Q))-Q^2/2)*T by ring,
   lG,cK p]
 refine(aW g p).trans ?_;have np:0<(n:Real):=by linarith only[(bw a).1]
 apply eG _ np;have v:=bk (kI (by positivity) z 2) l (by positivity) (by positivity)
 have y:(n:Real)=aV n^1000:=by rw[cW];norm_num[bE]
 have t:=a.small.2.2.2;have i:80000*aV n^400<=n:=by
   rw[y];linarith only[a8 t (by decide:400<500),a8 t (by decide:500<1000),
     show 0<=aV n^400 by positivity]
 apply eG _ np;linarith only[v,aW i np.le]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 24576 in
lemma E9 {T N B W F J:Real}(t:1000<=T)(h:J<=0)(u:-J*T^1000<=T^10)
 (a:0<=W) (b:W<=T^1600) (l:B<=N) (v:N-B<=T^1600) (m:W<=F) (w:F-W<=T^600):
 |B*((2*J)^2/8)+W*((exp (2*J)-1)/2)-(N*J^2/2+J*F)|≤1/10000:=by
 have p:0<T:=by linarith
 have e:exp (2*J)<=1+2*J+(2*J)^2:=by
   have z:=fg (-(2*J));rw[nh] at z;have y:=aW z (iB (2*J)).le;rw[inv_mul_cancel₀ (iB _).ne'] at y;apply eG _ (show 0< -(2*J)+1 by linarith)
   linarith only[y,aW h (bH J)]
 have x:T^1600*J^2<=1/100000:=by
   apply eG _ (show 0<T^2000 by positivity)
   linarith only[bj (kI (ak (neg_nonneg.mpr h) (by positivity)) u 2) (show 0<=T^1600 by positivity),
     a8 t (by decide:1620<1700),a8 t (by decide:1700<2000),show 0<=T^1700 by positivity]
 have y:T^600*(-J)<=1/100000:=by
   apply eG _ (show 0<T^1000 by positivity)
   linarith only[bj u (show 0<=T^600 by positivity),a8 t (by decide:610<700),
     a8 t (by decide:700<1000),show 0<=T^700 by positivity]
 apply abs_le.mpr;constructor
 · linarith only[bj (fg (2*J)) a,aW v (bH J),x,aW m (neg_nonneg.mpr h)]
 linarith only[bj e a,aW b (bH J),aW l (bH J),aW w (neg_nonneg.mpr h),x,y]
end
end OMA.S_erdos_1156.PlantCalc.Avoid
namespace OMA.S_erdos_1156.PlantCalc.Avoid
open Real Finset Filter Classical
noncomputable section
variable {n b k M K c:Nat}{A H P Y:Mo n}{U R e:aG n}{x L₀ δ:Real}{r:fB}
def n8 (R e:aG n)(k:Nat):=(R.powersetCard k).filter (λ U=>e⊆U)
def ray (m k:Nat):=nu m k*d k/d m
lemma ug (he:e∈aI R)(hk:2<=k):
 (n8 R e k).card=(R.card-2).choose (k-2):=by
 obtain⟨l,t⟩:=O8 he;unfold n8;rw[i9 l (t.le.trans hk),t]
lemma pW (he:e∈aI R)(hk:2<=k):
 ((n8 R e k).card:Real)*cx k=ray R.card k:=by
 have hn:2<=R.card:=by
   obtain⟨s,f⟩:=O8 he;exact f.symm.le.trans (aC s)
 rw[ug he hk,ray,nu,d,d];apply(eq_div_iff (P7 (fF hn):(0:Real)<R.card.choose 2).ne').mpr;have w:=bZ (Nat.cast (R:=Real)) (hZ (n:=R.card) hk);push_cast at w;unfold cx d
 linear_combination -(2:Real)^(-(k.choose 2:Real))*w
lemma vM (s:P∈dF R K c r):Gd P c:=by
 intro u;have v:nbr P u⊆h6 P u:=by
   intro w h;obtain⟨f,i,j⟩:=b7.mp h;obtain⟨F,m,z⟩:=Q8 i;have a: f⊆F:=(O8 z).1;exact b7.mpr ⟨F,m,a j.1,a j.2⟩
 obtain⟨g,_,l⟩:=pu s;exact P3 ((aC v).trans (oO g l u))
lemma xK (h:Gd H L₀)(f:Gd P δ):Gd (H∪P) (L₀+δ):=by
 intro v;have z:nbr (H∪P) v⊆nbr H v∪nbr P v:=by
   intro w j;obtain⟨F,i,k⟩:=b7.mp j;rw[aA,bX] at i;rcases S1 i with t|t
   · exact dG _ (b7.mpr ⟨F,t,k⟩)
   exact cF _ (b7.mpr ⟨F,t,k⟩)
 refine(P3 ((aC z).trans (dK ..))).trans ?_;rw[dI];exact N1 (h v) (f v)
set_option maxHeartbeats 1800000 in
lemma wQ (he:e∈aI R)(hk:3<=k)(hr:2*k<=R.card)
 (l:0<=L₀) (w:2*(k:Real)^2*L₀<=(R.card:Real)*δ)
 (B:Fin n->aG n) (g:∀ u,((B u).card:Real)<=L₀)
 (s:Y⊆n8 R e k) (h:∀ U∈Y,∃ z∈U,z∉e∧∃ u∈U.erase z,z∈B u):
 (Y.card:Real)<=(n8 R e k).card*δ:=by
 have v:Y⊆(n8 R e (k-1)).biUnion λ V=>
     V.biUnion λ u=>(B u).image λ z=>insert z V:=by
   intro U i;obtain⟨m,q⟩:=O6 (s i);obtain⟨j,r⟩:=O8 m;obtain⟨z,t,a,u,y,f⟩:=h U i;exact Q9 ⟨U.erase z,O7 ⟨O9
      ⟨(fV _ _).trans j,by rw[eB t,r]⟩,
       λ w o=>T5 ⟨by grind,q o⟩⟩,Q9
      ⟨u,y,Q1 ⟨_,f,kv t⟩⟩⟩
 apply aM (P3 ((aC v).trans ek));rw[fu];refine aM (b:=∑ _∈n8 R e (k-1),(k:Real)*L₀) (aE ?_) ?_
 · intro V hV
   apply aM (P3 ek);rw[fu];refine aM (aE λ u (_:u∈V)=>(P3 iX).trans (g u)) ?_;rw[M3,aD,(O8 (O6 hV).1).2];exact aW (P3 (cJ ..)) l
 rw[M3,aD];have r:(n8 R e (k-1)).card*R.card<=2*(n8 R e k).card*k:=by
   have u:=fX (R.card-2) (k-1-2);rw[show k-1-2+1=k-2 by omega] at u
   rw[ug he (by omega),ug he (by omega)]
   calc
     _<=(R.card-2).choose (k-1-2)*(2*(R.card-2-(k-1-2))):=eI _ (by omega)
     _=2*(R.card-2).choose (k-2)*(k-2):=by rw[<-aT,cY _ 2,aT,<-u,<-aT]
     _<=_:=eI _ (by omega)
 have y:((n8 R e (k-1)).card:Real)*R.card<=2*(n8 R e k).card*k:=by exact_mod_cast r
 apply gs _ (show(0:Real)<R.card by exact_mod_cast (show 0<R.card by omega))
 linarith only[aW y (show 0<=(k:Real)*L₀ by positivity),bj w (O4 (α:=Real) (n8 R e k).card)]
def sY (A:Mo n)(U:aG n):=2<=occ A U
lemma F0 (ec:e.card=2)(i:sY A U):
 ∃ z∈U,z∉e∧∃ u∈U.erase z,z∈nbr A u:=by
 have w:¬aI U∩aA A⊆{e}:=by
   intro f;have t:=aC f;rw[gj] at t;unfold sY occ at i;omega
 obtain⟨p,h,j⟩:=not_subset.mp w;obtain⟨q,m⟩:=Q2 h;obtain⟨l,o⟩:=O8 q;have a:¬p⊆e:=λ s=>j (eg.mpr (aL s (by rw[o,ec])))
 obtain⟨v,vp,ve⟩:=not_subset.mp a;obtain⟨u,hu⟩:=P8 (show 0<(p.erase v).card by rw[eB vp,o];decide)
 obtain⟨ne,up⟩:=T0 hu;exact⟨v,l vp,ve,u,T5 ⟨ne,l up⟩,b7.mpr ⟨p,m,up,vp⟩⟩
def oq (Y:Mo n)(H P:Mo n)(k:Nat):=∑ U∈Y,(a6 H P U:Real)*cx k
lemma JL (s:D H P⊆aI R)(B:aG n->Prop)[DecidablePred B]:
 oq ((R.powersetCard k).filter B) H P k=
   ∑ e∈D H P,(((n8 R e k).filter B).card:Real)*cx k:=by
 have t (U:aG n):a6 H P U=((D H P).filter λ e=>e⊆U).card:=by
   unfold a6;congr 1;ext f;simp only[ac,aR,aI,ah];exact⟨λ h=>⟨h.2,h.1.1⟩,λ h=>⟨⟨h.2,(O8 (s h.1)).2⟩,h.1⟩⟩
 have m (S:Mo n): (S.card:Real)*cx k=∑ _∈S,cx k:=by simp
 simp only[oq,t,m]
 conv_lhs =>
   arg 2
   ext U;rw[bv]
 rw[fE];apply aX rfl;intro e he;rw[<-bv,n8,filter_filter,filter_filter];simp only[nr]
lemma xL (s:D H P⊆aI R)(hk:2<=k):
 oq (R.powersetCard k) H P k=(D H P).card*ray R.card k:=by
 simpa using (JL s (k:=k) (λ _=>True)).trans
   ((aX rfl (g:=λ _=>ray R.card k) λ e h=>by simpa using pW (s h) hk).trans
     (by rw[M3,aD]))
lemma wR (s:D H P⊆aI R)(hk:3<=k)(hr:2*k<=R.card)
 (l:0<=L₀) (w:2*(k:Real)^2*L₀<=(R.card:Real)*δ) (g:Gd A L₀):
 oq ((R.powersetCard k).filter (sY A)) H P k<=(D H P).card*ray R.card k*δ:=by
 rw[JL s,aT,<-aD,<-M3];refine aE λ e h=>?_;rw[<-pW (s h) (by omega),ik]
 exact aW (wQ (s h) hk hr l w _ g (aJ ..)
   λ U i=>F0 (O8 (s h)).2 (O6 i).2) (cE _).le
lemma F1 (s:P∈dF R K (b-1) r)(hc:1<=b-1)(H:Mo n):
 let B:=(O5 (b-1) H R).filter (topHit b P)
 (B.card:Real)<=r (b-1)∧(r (b-1):Real)<=B.card+dS H P:=by
 intro B;let T:=P.filter λ U=>U.card=b-1;have sh:=s;simp only[dF,kJ,ac] at sh;have z:T.card=r (b-1):=sh.2 _ (fo.mpr ⟨hc,M9⟩);have m:B=T.filter λ U=>Disjoint (aI U) (aA H):=by
   ext U;constructor
   · intro i
     obtain⟨u,F,j,g,h⟩:=O6 i;obtain⟨k,d⟩:=O6 u;have w:=aL h (by rw[g,(O8 k).2])
     exact O7 ⟨O7 ⟨w ▸ j,(O8 k).2⟩,d⟩
   intro i;obtain⟨v,d⟩:=O6 i;obtain⟨j,g⟩:=O6 v;have e:fz P=R:=sh.1.2.2.1;have u:U⊆R:=by rw[<-e];exact λ _ a=>Q9 ⟨U,j,a⟩
   exact O7 ⟨O7 ⟨O9 ⟨u,g⟩,d⟩,U,j,g,Subset.refl _⟩
 rw[<-z,m];refine⟨P3 (jG ..),?_⟩;have v:(∑ U∈T,(occ H U:Real))<=dS H P:=by
   rw[<-E1 (pu s).1];exact ao (aJ ..) λ _ _ _=>O4 _
 apply aM _ (N1 M9 v);have w (Z:Mo n):(Z.card:Real)=∑ _∈Z,(1:Real):=by simp
 rw[w,w,bv (s:=T),<-aH];refine aE λ U _=>?_
 split
 · exact bJ (O4 _)
 next h=>
   obtain⟨e,i,j⟩:=S5 h;rw[ir];exact_mod_cast (show 1<=occ H U from P9 ⟨e,Q3 ⟨i,j⟩⟩)
def charge (b:Nat)(H P:Mo n)(U:aG n):=
 (a6 H P U:Real)*cx (b-1)+
 if Disjoint (aI U) (aA H)∧topHit b P U then 1 else 0
set_option maxHeartbeats 1500000 in
lemma sZ (hc:3<=b-1)(_hu:U.card=b-1)(H P:Mo n):
 let diff:=charge b H P U-(if Disjoint (aI U) (aA H) then bump b H P U else 0)
 0<=diff∧diff<=2*(if sY (H∪P) U then (a6 H P U:Real)*cx (b-1) else 0):=by
 intro diff;have cp:0<=cx (b-1):=(cE _).le;have t:=ak (O4 (α:=Real) (a6 H P U)) cp;have v (h:¬sY (H∪P) U) (g:0<a6 H P U):
     Disjoint (aI U) (aA H)∧a6 H P U<=1:=by
   obtain⟨e,i⟩:=P8 g;obtain⟨q,w⟩:=Q2 i;obtain⟨p,u⟩:=P0 w;have l:aI U∩aA (H∪P)={e}:=by
     apply Eq.symm;apply aL
     · rw[aA,bX]
       exact S6 (Q3 ⟨q,cF _ p⟩)
     rw[gj];unfold sY occ at h;omega
   rw[aA,bX] at l;change aI U∩(aA H∪aA P)={e} at l;constructor
   · refine Q7 λ f a d=>?_
     have i:f∈aI U∩(aA H∪aA P):=Q3 ⟨a,dG _ d⟩;rw[l,eg] at i;exact u (i ▸ d)
   unfold a6 D;apply aM (aC (eR (Subset.refl _) (show aA P\aA H⊆aA H∪aA P from
     aO.trans gP)))
   rw[l,gj]
 have y (g:Disjoint (aI U) (aA H)) (u:topHit b P U):2<=a6 H P U:=by
   obtain⟨F,i,j,k⟩:=u;have z:aI F⊆aI U∩D H P:=by
     intro e a;have f:e∈aI U:=bD k a;exact Q3 ⟨f,P1 ⟨Q9 ⟨_,i,a⟩,Q6 g f⟩⟩
   refine aM ?_ (aC z);rw[aI,aP,j];exact aM (by decide:2<=cS 3 2) (cH _ hc)
 have o (g:2<=a6 H P U):sY (H∪P) U∧cx (b-1)<=(a6 H P U:Real)*cx (b-1):=
   ⟨by by_contra h;have:=(v h (by omega)).2;omega,
    le_mul_of_one_le_left cp (by exact_mod_cast (show 1<=a6 H P U by omega))⟩
 unfold diff charge bump;dsimp only;by_cases g:Disjoint (aI U) (aA H)
 · simp only[g,jF,↓reduceIte]
   by_cases e:topHit b P U
   · obtain⟨i,j⟩:=o (y g e)
     rw[aZ e,aZ e,aZ i];constructor <;> linarith
   rw[bA e,bA e];by_cases l:a6 H P U<=1
   · rw[aZ l,hO,O1]
     split <;> constructor <;> linarith
   obtain⟨i,j⟩:=o (by omega)
   rw[bA l,aZ i];constructor <;> linarith
 simp only[g,false_and,↓reduceIte,hO,N6]
 split
 · constructor <;> linarith
 next h=>
   have z:a6 H P U=0:=by by_contra! a;exact g (v h (by omega)).1
   simp[z]
lemma Js (hc:3<=b-1)(s:P∈dF R K (b-1) r)(hr:2*(b-1)<=R.card)
 (l:0<=L₀) (w:2*((b-1:Nat):Real)^2*L₀<=(R.card:Real)*δ) (g:Gd (H∪P) L₀):
 let B:=∑ U∈O5 (b-1) H R,bump b H P U;let W:=(D H P).card*ray R.card (b-1)
 0<=W+(r (b-1):Real)-B∧W+(r (b-1):Real)-B<=dS H P+2*(W*δ):=by
 intro B W;let C:=(O5 (b-1) H R).filter (topHit b P);have m:D H P⊆aI R:=(o6 s (by omega) H).1.trans aO
 have a:=xL m (k:=b-1) (by omega)
 have t:=wR m hc hr l w g;have z:(∑ U∈R.powersetCard (b-1),charge b H P U)=W+(C.card:Real):=by
   unfold charge;rw[aH,<-bv,M3,aD,N5];unfold C O5;rw[filter_filter];exact bZ (·+_) a
 let d₀:=λ U=>charge b H P U-(if Disjoint (aI U) (aA H) then bump b H P U else 0);have x:(∑ U∈R.powersetCard (b-1),d₀ U)=W+C.card-B:=by
   unfold d₀;rw[bC,z,<-bv];rfl
 have y:0<=∑ U∈R.powersetCard (b-1),d₀ U:=
   M6 λ U h=>(sZ hc (O8 h).2 H P).1
 have v:(∑ U∈R.powersetCard (b-1),d₀ U)<=2*(W*δ):=by
   apply aM _ (bj t (by norm_num:(0:Real)<=2))
   rw[oq,bv,M4];exact aE λ U h=>(sZ hc (O8 h).2 H P).2
 obtain⟨i,j⟩:=F1 s (by omega) H
 change (C.card:Real)<=r (b-1) at i;change (r (b-1):Real)<=C.card+dS H P at j;constructor <;> linarith only[i,j,x,y,v]
lemma y4 (h:Light H R c L₀ δ)(hd:0<d R.card):
 let T:=(O5 c H R).card/pwr (c.choose 2);let V:=nu R.card c
 T<=V∧V-T<=V*δ:=by
 intro T V;let F:=R.powersetCard c;have z:(F.card:Real)*cx c=V:=by unfold F;rw[aP];rfl
 have y:((O5 c H R).card:Real)*cx c=T:=by
   rw[cx,d,kz (by norm_num:(0:Real)<=2),fH]
   exact(es ..).symm
 have a:(F.card:Real)<=((O5 c H R).card:Real)+F.card*δ:=by
   have w: (∑ U∈F,hit H U)<=F.card*δ:=(oG H R c hd).le.trans (bj h.mean (O4 _));apply aM _ (N1 M9 w);have q (Z:Mo n):(Z.card:Real)=∑ _∈Z,(1:Real):=by simp
   rw[q,q,O5,bv,<-aH];refine aE λ U _=>?_
   split
   · exact bJ (oY ..)
   next f=>
     obtain⟨e,i,j⟩:=S5 f;rw[ir,hit];exact_mod_cast (show 1<=(aI U∩aA H).card from P9 ⟨e,Q3 ⟨i,j⟩⟩)
 rw[<-y,<-z];exact⟨aW (P3 (jG ..)) (cE c).le,by linarith only[aW a (cE c).le]⟩
lemma ui {Q:Real}(hp:0<=Q):
 let α:=1-exp (-Q)
 0<=α∧α<=Q∧Q-α<=Q^2:=by
 intro α;refine⟨sub_nonneg.mpr (jH.mpr (neg_nonpos.mpr hp)),by
   unfold α;linarith only[fg (-Q)],?_⟩
 have e:=aW (fg Q) (iB (-Q)).le;rw[<-lB,add_neg_cancel,nL] at e;apply eG _ (show 0<Q+1 by positivity)
 unfold α;linarith only[e,show 0<=Q^3 by positivity]
lemma uj {N V Q D₀ t:Real}(s:0<(n:Real))(a:0<N)
 (w:(n:Real)^2<=10*N) (b:Q*V<=2*n) (d₀:0<=D₀) (u:D₀<=t^2):
 Q*(V*D₀/N)*n<=20*t^2:=by
 rw[<-hJ,du];apply(bW a).mpr;linarith only[aW (aW b d₀) s.le,
   bj u (bH (n:Real)),aW w (bH t)]
set_option maxHeartbeats 2400000 in
lemma y5 {t V Q L W m I:Real}
 (ht:1000<=t) (eq:(n:Real)=t^1000) (np:0<(n:Real))
 (qp:0<=Q) (qn:Q*n<=2*t^200) (qv:Q*V<=2*n)
 (lp:0<=L) (ql:Q*L*n<=20*t^2) (wp:0<=W) (wm:W<=n*t*L)
 (mp:0<= m) (mn:m<=n) (i:I<=t^550):
 let δ:=t^540/(n:Real)
 Q^2*V*δ+Q^2*(W+m)+Q*L*I+Q*I+4*Q*W*δ<=1/10000:=by
 intro δ;have tp:0<t:=by linarith
 have e:δ*n=t^540:=bI _ np.ne';have qw:Q*W<=20*t^3:=by
   linarith only[bj wm qp,aW ql tp.le]
 have qz:Q*m<=2*t^200:=(bj mn qp).trans qn;have u:Q*W+Q*m<=3*t^200:=by
   linarith only[qw,qz,a8 ht (by decide:3<200),show 0<=t^3 by positivity]
 have q2:Q^2*V<=4*t^200:=by linarith only[bj qv qp,qn]
 apply eG _ np;rw[jq,jq,jq,jq,aT (Q^2*V),aT (4*Q*W),e];have a:=bk qn u (dX (ak qp wp) (ak qp mp)) (by positivity)
 have d (j:Nat) (h:j<899):1000000000*t^j<=n:=by
   rw[eq];linarith only[a8 ht h,a8 ht (by decide:899<900),a8 ht (by decide:900<1000)]
 linarith only[a,aW q2 (show 0<=t^540 by positivity),
   aW qw (show 0<=t^540 by positivity),
   bj i (show 0<=Q*L*n by positivity),bj i (show 0<=Q*n by positivity),
   aW ql (show 0<=t^550 by positivity),aW qn (show 0<=t^550 by positivity),
   d 740 (by decide),d 400 (by decide),d 552 (by decide),d 750 (by decide),
   d 543 (by decide),np]
set_option maxHeartbeats 1600000 in
lemma F2 {T V Q B W L f m w I δ:Real}
 (qp:0<=Q) (wp:0<=W) (mp:0<= m) (lp:0<=L) (ip:0<=I) (dp:0<=δ)
 (ww:W=w*L) (wi:w=f-I)
 (lo:0<=W+m-B) (hi:W+m-B<=I+2*(W*(2*δ)))
 (tu:T<=V) (tl:V-T<=V*δ)
 (j:|(Q-(1-exp (-Q)))*T-Q^2*T/2|≤1/10000)
 (k:Q^2*V*δ+Q^2*(W+m)+Q*L*I+Q*I+4*Q*W*δ<=1/10000):
 |(Q-(1-exp (-Q)))*T-(1-exp (-Q))*B+Q*L*f-Q^2*V/2+Q*m|≤2/10000:=by
 obtain⟨ap,aq,aq2⟩:=ui qp;obtain⟨jl,ju⟩:=abs_le.mp j;have e:Q*L*f=Q*W+Q*L*I:=by rw[ww,wi];ring
 have p:=ak (show 0<=Q^2 by positivity) (sub_nonneg.mpr tu)
 have g:=bj tl (bH Q);have l:=bj lo ap;have u:=(bj hi ap).trans (aW aq (by positivity))
 have a:=aW aq (dX wp mp);have b:=aW aq2 (dX wp mp);rw[e];apply abs_le.mpr;constructor
 · linarith only[jl,l,a,g,k,show 0<=Q*L*I by positivity,show 0<=Q*I by positivity,
     show 0<=Q^2*(W+m) by positivity,show 0<=4*Q*W*δ by positivity]
 linarith only[ju,u,b,p,k,g]
lemma uk {s q V C F N t:Real}(a:0<= s)(b:s<=2)(z:0<=q*V*C)
 (y:q*V*C<=F) (m:F<=n*t) (nn:0<(n:Real)) (d₁:(n:Real)^2<=10*N)
 (tp:1000<=t) (i:(n:Real)=t^1000):
 let h:=2*(q*V*C-F)/N;let J:=s*h/2
 J<=0∧-J*t^1000<=t^10:=by
 intro h J;have dn:0<N:=by nlinarith
 have hp:h<=0:=div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
   (by norm_num) (sub_nonpos.mpr y)) dn.le
 refine⟨div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos a hp) (by norm_num),?_⟩
 rw[<-i,show -J*n=s*(F-q*V*C)*n/N by unfold J h;ring]
 apply(bW dn).mpr;have j:20*t<=t^10:=by linarith only[a8 tp (by decide:1<10),tp]
 linarith only[aW (aW b (sub_nonneg.mpr y)) nn.le,aW z nn.le,
   aW m nn.le,aW d₁ (show 0<=t by linarith),aW j dn.le]
def g6 (b M:Nat)(H:Mo n)(R:aG n)(h q s:Real):=
 let G:=s*q*nu M (b-1)*d (b-1)/d M
 s*q*centerB b H R+G^2*d M/2-G*(s*h/2)*d M
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 24576 in
lemma wS (a:bs n b x)(hf:(dE b H).Nonempty)
 (hx:996/1000<x) (p:fQ b k (x-1) H M K r)
 {i:gS n} (hi:i∈(dA b k (x-1) H M K r).C) {s:Real} (sp:0<= s) (s2:s<=2):
 let c:=b-1;let f:=dD c r;let m:=(r c:Real);let V:=nu M c;let q:=if x-1<=46/100 then m/V else 0;let h:=2*(q*V*d c-f)/d M;let U:=c7 b H q s i
 |oj b H i.2 h U-(s^2/2-s)*(f^2/d M+q*m)-
   (oV b H i.2 h U-g6 b M H (cC i.1) h q s)|≤3/10000:=by
 intro c f m V q h U;obtain⟨_,v,u,t⟩:=O6 hi;have e:(cC i.1).card=M:=(O6 v).2.1;subst M;let R:=cC i.1;let P:=i.2;let T:=aV n;let δ:=T^540/(n:Real);let L:=ray R.card c;let N:=d R.card;let Q:=s*q;let J:=s*h/2;let w:=((D H P).card:Real);let I:=dS H P;have hr:85*n<=100*R.card:=p.2.2.2.1.1;obtain⟨g,_,_,hitb,nb⟩:=i6 a p.1.1 hr hf;have tp:1000<=T:=a.small.2.2.2;have tp':1<=T:=by linarith
 have np:0<(n:Real):=by linarith only[(bw a).1]
 have dp:0<N:=by unfold N;nlinarith only[np,nb]
 have eq:(n:Real)=T^1000:=by unfold T;rw[cW];norm_num[bE]
 have hc:3<=c:=by
   have z:4<=b:=by exact_mod_cast (show(4:Real)<=b by linarith only[a.bL.1,(dN a.big).1])
   unfold c;omega
 have cp:1<=c:=by omega
 have cb:(c:Real)<=T:=(P3 (cJ ..)).trans a.small.2.1;obtain⟨rm,_,_,ft⟩:=fR p.2.2.2.2.2.1 cp;have mn:m<=n:=rm.trans (P3 p.2.2.2.1.2.1);have fn:f<=n*T:=ft.trans (bk (P3 p.2.2.2.1.2.1) cb (O4 _) np.le);obtain⟨vp,qp,qv,qn⟩:=qScale a p hx;have q0:0<=Q:=ak sp qp;have q1:Q<=1:=by
   have z:q<=1/4:=(x9 a p hx).1;unfold Q;linarith only[aW s2 (show 0<=q from qp),z]
 have q2:Q*V<=2*n:=by
   rw[show Q=s*q by rfl,aT]
   exact bk s2 qv (ak qp vp.le) (by norm_num)
 have q3:Q*n<=2*T^200:=by
   unfold Q;rw[aT];exact bk s2 qn (ak qp np.le) (by norm_num)
 have qeq:q=m/V∨q=0:=by unfold q;split <;> simp
 have ip:0<=I:=O4 _;have il:I<=T^550:=by
   unfold T;rw[cW];exact t.2.1.trans_eq (by norm_num)
 have wi:w=f-I:=(o6 u cp H).2.1;have wp:0<=w:=O4 _;have wf:w<=f:=by linarith only[wi,ip]
 have lp:0<=L:=N8 (ak vp.le (O4 _)) dp.le;have lc:Q*L*n<=20*T^2:=uj np dp nb q2 (O4 _) (d6 cb);have a₀:=y5 tp eq np q0 q3 q2 lp lc (ak wp lp)
   (aW (wf.trans fn) lp) (show 0<= m from O4 _) mn il
 have gg:Gd (H∪P) (T^514+c):=xK g.deg (vM u);have cw:2*(c:Real)^2*(T^514+c)<=R.card*(2*δ):=by
   have z:(c:Real)<=T^514:=cb.trans (ix tp' (by decide))
   have y:2*(c:Real)^2*T^514<=(R.card:Real)*δ:=g.e';linarith only[y,bj z (bH (c:Real))]
 obtain⟨lo,up⟩:=Js hc u (by change 2*(b-1)<=R.card;have:=g.big;omega) (by positivity) cw gg
 obtain⟨tu,tl⟩:=y4 g dp;have j:=LZ a q0 q1 (by unfold pwr;positivity) ((bj tu q0).trans q2) q3
 have ec:=F2 q0 (ak wp lp) (show 0<= m from O4 _) lp ip
   (show 0<=δ by unfold δ;positivity) rfl wi lo up tu tl j a₀
 have ed:|ry b H P R Q-(-Q*centerB b H R-Q*V*d c/N*f+Q^2*V/2-Q*m)|≤2/10000:=by
   change |(Q-(1-exp (-Q)))*((O5 c H R).card/pwr (c.choose 2))-
     (1-exp (-Q))*(∑ U∈O5 c H R,bump b H P U)+Q*(V*d c/N)*f-Q^2*V/2+Q*m|≤_ at ec
   unfold ry;dsimp only;convert ec using 2;unfold c;ring
 have top:q*V*d c<=f:=by
   have z:q*V<= m:=by
     rcases qeq with g|g
     · rw[g,bI _ vp.ne']
     rw[g,eL];exact O4 _
   exact(aW z (O4 _)).trans (gD (f:=λ j=>(r j:Real)*d j)
     (λ j _=>by unfold d;positivity) (fo.mpr ⟨cp,M9⟩))
 have zz:0<=q*V*d c:=ak (ak qp vp.le) (O4 _);obtain⟨jp,js⟩:=uk sp s2 zz top fn np nb tp eq;have bl:((aY H R).card:Real)+hit H R=N:=by
   unfold hit aY N d;rw[<-dI,bO,aI,aP]
 have wu:w<=T^1600:=(wf.trans fn).trans (by rw[eq,<-iK];exact fT tp' (by decide))
 have bu:((aY H R).card:Real)<=N:=by linarith only[bl,oY H R]
 have bm:N-((aY H R).card:Real)<=T^1600:=by
   rw[<-bl,add_sub_cancel_left];exact hitb.trans (fT tp' (by decide))
 have fw:f-w<=T^600:=by rw[wi,sub_sub_cancel];exact il.trans (fT tp' (by decide))
 have be:=E9 tp jp js wp wu bu bm wf fw;have hs:h*s=2*J:=by unfold J;ring
 have h0:min (h*s) 0=2*J:=by rw[hs,eO (mul_nonpos_of_nonneg_of_nonpos (by norm_num) jp)]
 have id:=vL u cp H q0 dp vp qeq;dsimp only at id;rw[id,h0,hs];unfold g6;dsimp only;rw[add_sub_cancel_right];exact(abs_add_le ..).trans ((N1 ed be).trans (by norm_num))
abbrev Clan (n:Nat):=Finset (Test n)
variable {F O I:Clan n}{i j l:Test n}{t u v:Word n}{ρ:Real}
def touch (A:Mo n)(i j:Test n):=i≠j∧¬c6 A {i.U} j
def rel (A:Mo n)(i j:Test n):=
 if touch A i j then j.a*p A ({i.U}∪{j.U})/p A {i.U} else 0
def load (A:Mo n)(F:Clan n)(i:Test n):=∑ j∈F,rel A i j
def wT (A:Mo n)(i j:Test n):=
 (D A {i.U}∩D A {j.U}).card<=1∨D A {i.U}⊆D A {j.U}
lemma b8 (A:Mo n)(i:Test n):0<= a9 A i:=ak i.lo (pp ..).le
lemma d7 (A:Mo n)(i j:Test n):0<=rel A i j:=by
 unfold rel;split
 · exact N8 (ak j.lo (pp ..).le) (pp ..).le
 exact M9
lemma f6 (A:Mo n)(F:Clan n)(i:Test n):0<=load A F i:=
 M6 λ _ _=>d7 ..
lemma uZ:touch A i j↔touch A j i:=by
 unfold touch c6;rw[disjoint_comm,ne_comm]
lemma j8 (z:touch A i j):
 p A {i.U}*rel A i j=j.a*p A ({i.U}∪{j.U}):=by
 rw[rel,aZ z,gZ _ (pp ..).ne']
lemma KA (A:Mo n)(i j:Test n):
 a9 A i*rel A i j=a9 A j*rel A j i:=by
 by_cases z:touch A i j
 · rw[a9,a9,aT,aT j.a,j8 z,j8 (uZ.mp z),union_comm]
   ring
 simp only[rel,<-uZ (A:=A) (i:=i) (j:=j),bA z,ei]
lemma uw (A S P:Mo n):p A S*p A P<=p A (S∪P):=by
 have h:=fT (by norm_num:(1:Real)<=2) (dK (D A S) (D A P))
 rw[cr] at h;unfold p cI pwr;rw[e3,div_mul_div_comm,N2];exact bV (by positivity) h
lemma F3 (z:touch A i j):p A {i.U}*(j.a*p A {j.U})<=p A {i.U}*rel A i j:=by
 rw[j8 z,dZ];exact bj (uw ..) j.lo
lemma xM (a:Disjoint (D A {i.U}) (D A {l.U}))(j:Test n):
 p A ({i.U}∪{j.U}∪{l.U})*p A {j.U}=
   p A ({i.U}∪{j.U})*p A ({j.U}∪{l.U}):=by
 rw[union_right_comm,ye,R5 a,empty_sdiff,dY,
   pwr,fY,N5,union_comm ({l.U}:Mo n)]
lemma o8 (a:Disjoint (D A {i.U}) (D A {j.U})):
 p A ({i.U}∪{j.U})=p A {i.U}*p A {j.U}:=by
 unfold p cI pwr;rw[e3,cQ a,cr];field_simp
lemma y6 (a:D A {i.U}⊆D A {j.U})(l:Test n):
 p A ({i.U}∪{j.U}∪{l.U})*p A {j.U}=
   p A ({i.U}∪{j.U})*p A ({j.U}∪{l.U}):=by
 simp only[p,e3,union_eq_right.mpr a];ring
set_option maxHeartbeats 1600000 in
lemma vN (z:touch A i j)(e:wT A i j)(il:i≠l)(jl:j≠l)
 (t:¬c6 A ({i.U}∪{j.U}) l):
 j.a*l.a*p A ({i.U}∪{j.U}∪{l.U})<=p A {i.U}*
 (rel A i j*rel A j l+2*rel A i l*(rel A l j+rel A i j)):=by
 have q:=d7 A i j;have v:=d7 A i l;have w:=d7 A j l;have r:=d7 A l j;have pi:=pp A {i.U};have pj:=pp A {j.U};have pl:=pp A {l.U};rw[c6,e3,disjoint_union_left] at t;by_cases a:Disjoint (D A {i.U}) (D A {l.U})∨D A {i.U}⊆D A {j.U}
 · have b:touch A j l:=by
     refine⟨jl,λ f=>t ⟨?_,f⟩⟩;exact a.elim id (λ h=>Disjoint.mono_left h f)
   have y:=a.elim (λ h=>xM h j) (λ h=>y6 h l);rw[eV,<-aT,j8 z];apply fG _ (by positivity)
   apply eG _ pj;rw[aT (j.a*_ ) (rel ..),cY (rel ..),j8 b];linarith only[bZ (λ u=>j.a*l.a*u) y]
 rw[not_or] at a;have h:touch A i l:=⟨il,a.1⟩;have y:=Jo (e.resolve_right a.2) ({l.U}:Mo n);rw[eV];apply eS (by positivity)
 rw[<-aT (p A {i.U}) (2*_),dZ (p A {i.U}) 2,j8 h];have u:=bj y (ak j.lo l.lo);apply eG _ pl;by_cases m:c6 A {l.U} j
 · have b:=o8 (i:=l) (j:=j) m
   rw[union_comm ({l.U}:Mo n)] at b;rw[b] at u;have f:=gs (F3 z) pi;linarith only[u,bj (f.trans (ej r))
     (ak (ak l.lo (pp A ({i.U}∪{l.U})).le) pl.le)]
 have f:=j8 (show touch A l j from ⟨Ne.symm jl,m⟩);rw[union_comm] at f;have d:=bj (bJ q : rel A l j<=rel A l j+rel A i j) pl.le;rw[f] at d;linarith only[u,bj d (ak l.lo (pp A ({i.U}∪{l.U})).le)]
lemma yq (A:Mo n)(h:t.Nodup)(s:∀ j∈t,j∈F)(m:i∉t):
 c4 A {i.U} t<=p A {i.U}*load A F i:=by
 have q:(a7 A {i.U} t).Nodup:=h.filter _;rw[c4,<-dL _ q,load,M4];have e (j) (a:j∈(a7 A {i.U} t).toFinset):j∈t∧touch A i j:=by
   obtain⟨b,c⟩:=Q4 (R6 a);exact⟨b,λ f=>m (f.symm ▸ b),of_decide_eq_true c⟩
 apply aM _ (ao
   (show(a7 A {i.U} t).toFinset⊆F from λ j a=>s j (e j a).1)
   λ _ _ _=>ak (pp ..).le (d7 ..))
 exact aE λ j a=>(j8 (e j a).2).symm.le
def rW (A:Mo n)(F:Clan n)(i j:Test n):=∑ l∈F,rel A i l*rel A l j
lemma y7 (z:touch A i j)(e:wT A i j)
 (h:t.Nodup) (s:∀ l∈t,l∈F) (m:i∉t) (o:j∉t):
 j.a*c4 A ({i.U}∪{j.U}) t<=p A {i.U}*
 (rel A i j*load A F j+2*rW A F i j+2*load A F i*rel A i j):=by
 let Y:Mo n:={i.U}∪{j.U};have q:(a7 A Y t).Nodup:=h.filter _;let f:=λ l=>rel A i j*rel A j l+2*rel A i l*(rel A l j+rel A i j);have v: (∑ l∈F,f l)=rel A i j*load A F j+2*rW A F i j+2*load A F i*rel A i j:=by
   unfold f load rW;simp only[eV,aH,M4,M5];simp only[<-aH];exact aX rfl λ _ _=>by ring
 rw[<-v,c4,<-dL _ q,M4,M4];have u:(a7 A Y t).toFinset⊆F:=λ l b=>s l (Q4 (R6 b)).1;refine aM (b:=∑ l∈(a7 A Y t).toFinset,p A {i.U}*f l)
   (aE ?_) (ao u ?_)
 · intro l b
   obtain⟨b,d⟩:=Q4 (R6 b);rw[<-aT];exact vN z e (λ h=>m (h.symm ▸ b)) (λ h=>o (h.symm ▸ b)) (of_decide_eq_true d)
 intro l _ _;unfold f;have q₁:=d7 A i j;have q₃:=d7 A j l;have q₂:=d7 A l j;have:=d7 A i l;exact ak (pp ..).le (by positivity)
def pK (A:Mo n)(F O:Clan n)(i j:Test n):=
 if i∈O∧j∈O∧wT A i j then
   2*rel A i j*load A F j+2*rW A F i j+3*load A F i*rel A i j
 else 2*rel A i j
lemma Jt (A:Mo n)(F O:Clan n)(i j:Test n):0<=pK A F O i j:=by
 have:=d7 A i j;have q₄:=f6 A F j;have:=f6 A F i;have w:0<=rW A F i j:=M6 λ _ _=>ak (d7 ..) (d7 ..);unfold pK;split <;> positivity
lemma Ju (z:touch A i j)(h:(j::t).Nodup)(s:∀ l∈j::t,l∈F)
 (m:i∉j::t) (O:Clan n):
 let X:Mo n:={i.U};let Y:Mo n:={j.U}
 j.a*min (p A (X∪Y)+p A X*p A Y)
   (c4 A (X∪Y) t+p A X*c4 A Y t+p A Y*c4 A X (j::t))
 <=p A X*pK A F O i j:=by
 intro X Y;unfold pK
 split
 next e=>
   apply aM (bj (eK ..) j.lo);obtain⟨j₀,h₀⟩:=lH.mp h;have s₀:∀ l∈t,l∈F:=λ _ a=>s _ (cB _ a);have i₀:i∉t:=λ a=>m (cB _ a);have x:=y7 z e.2.2 h₀ s₀ i₀ j₀;have y:=bj (yq A h₀ s₀ j₀) (ak j.lo (pp A X).le);have w:=bj (yq A h s m) (ak j.lo (pp A Y).le);have d:=F3 z;unfold X Y at *;linarith only[x,y,w,aW d (f6 A F i),aW d (f6 A F j)]
 refine(bj (gC ..) j.lo).trans ?_;unfold X Y;linarith only[j8 z,bj (uw A {i.U} {j.U}) j.lo]
lemma y8 (h:(t++u).Nodup)(s:∀ l∈t++u,l∈F)
 (m:i∉t++u) (z:∀ j∈t,touch A i j) (O:Clan n):
 sT A {i.U} u t<=(t.map (λ j=>p A {i.U}*pK A F O i j)).sum:=by
 induction t with
 | nil=>simp[sT]
 | cons j t ih=>
   rw[fA] at h s m;have s₀:∀ l∈t++u,l∈F:=λ _ a=>s _ (cB _ a);have m₀:i∉t++u:=λ a=>m (cB _ a);have y:=ih (lH.mp h).2 s₀ m₀ (λ _ a=>z _ (cB _ a));rw[sT,gH,gI,kV];exact N1 (Ju (z _ dP) h s m O) y
lemma F4 (h:t.Nodup)(s:∀ l∈t,l∈F)(m:i∉t)(A:Mo n)(O:Clan n):
 rad A {i.U} t<=p A {i.U}*∑ j∈F,pK A F O i j:=by
 let v:=a7 A {i.U} t;let u:=f5 A {i.U} t;have a:v.Nodup:=h.filter _;have b:u.Nodup:=h.filter _;have z (j) (y:j∈v):touch A i j:=by
   obtain⟨e,f⟩:=Q4 y;exact⟨λ g=>m (g.symm ▸ e),of_decide_eq_true f⟩
 have d:List.Disjoint v u:=by
   intro j l q;exact(z j l).2 (of_decide_eq_true (Q4 q).2)
 have p₀ (l) (q:l∈v++u):l∈t:=by
   rcases P4 q with y|y <;> exact(Q4 y).1
 have w:=y8 (hE.mpr ⟨a,b,List.disjoint_iff_ne.mp d⟩)
   (λ l q=>s l (p₀ l q)) (λ q=>m (p₀ _ q)) z O
 apply w.trans;rw[<-dL _ a,M4];refine ao ?_ (λ _ _ _=>ak (pp ..).le (Jt ..));exact λ l q=>s l (Q4 (R6 q)).1
def m8 (A:Mo n)(O:Clan n)(i j:Test n):=
 if i∈O∧j∈O∧wT A i j then 0 else rel A i j
def m9 (A:Mo n)(F O:Clan n)(i:Test n):=∑ j∈F,m8 A O i j
def tv (A:Mo n)(F O:Clan n)(i:Test n):=
 2*a9 A i^2+a9 A i*∑ j∈F,pK A F O i j
lemma y9 (h:(t++u).Nodup)(s:∀ l∈t++u,l∈F)(A:Mo n)(O:Clan n):
 sD A u t<=(t.map (tv A F O)).sum:=by
 induction t with
 | nil=>simp[sD]
 | cons i t ih=>
   rw[fA] at h s;obtain⟨m,y⟩:=lH.mp h;have w:∀ l∈t++u,l∈F:=λ _ q=>s _ (cB _ q);rw[sD,gH,gI];apply N1 _ (ih y w);apply N1 M9;exact(bj (F4 y w m A O) i.lo).trans_eq (aT ..).symm
lemma xN (a:∀ l∈F,load A O l<=ρ)(i:Test n):
 (∑ j∈O,rW A F i j)<=load A F i*ρ:=by
 unfold rW;rw[fE,load,M5];refine aE λ l h=>?_;rw[<-M4];exact bj (a l h) (d7 ..)
lemma xO (s:O⊆F)(a:∀ l∈F,load A O l<=ρ)(hi:i∈F):
 (∑ j∈F,pK A F O i j)<=
 2*m9 A F O i+7*load A F i*ρ+
 (if i∈O then 2*∑ j∈O,rel A i j*load A (F\O) j else 0):=by
 have pi:=f6 A F i;have u:=f6 A O i;have pr:=u.trans (a _ hi);by_cases p:i∈O
 · rw[aZ p]
   let g:=λ j=>2*rel A i j*(ρ+load A (F\O) j)+2*rW A F i j+3*load A F i*rel A i j;have e:(∑ j∈F,pK A F O i j)<=2*m9 A F O i+∑ j∈O,g j:=by
     have b:F.filter (·∈O)=O:=by ext;rw[ac];exact⟨And.right,λ y=>⟨s y,y⟩⟩
     conv_rhs => arg 2;rw[<-b,bv]
     rw[m9,M4,<-aH];refine aE λ j hj=>?_;have c:load A F j<=ρ+load A (F\O) j:=by
       unfold load;rw[<-io s,kV];exact N1 (a _ hj) M9
     have r:=d7 A i j;have v:0<=rW A F i j:=M6 λ _ _=>ak (d7 ..) (d7 ..);have w:=f6 A (F\O) j;unfold g pK m8
     split
     next y=>
       rw[aZ y.2.1];linarith only[bj c (ak (by norm_num:(0:Real)<=2) r)]
     apply bJ
     split <;> positivity
   apply e.trans;have t:=aW (a i hi) pi;have v:=xN a i;have y:load A O i<=load A F i:=ao s λ _ _ _=>d7 ..;have w:=aW y pr;unfold g;simp only[eV,aT,aH,<-M4,<-M5];unfold load at *;linarith only[t,v,w]
 simp only[pK,m9,m8,p,false_and,↓reduceIte,hO,<-M4];exact bJ (by positivity)
lemma rz (A:Mo n)(I O:Clan n)(f:Test n->Real):
 (∑ i∈I,a9 A i*∑ j∈O,rel A i j*f j)=
 ∑ j∈O,a9 A j*f j*load A I j:=by
 simp only[M4,load];rw[fE];refine aX rfl λ j _=>aX rfl λ i _=>?_;rw[<-aT,KA];ring
def l9 (A:Mo n)(F:Clan n):=∑ i∈F,a9 A i
lemma wU (s:O⊆F)(a:∀ l∈F,load A O l<=ρ)(pr:0<=ρ)(r:I⊆O):
 (∑ i∈I,a9 A i*∑ j∈O,rel A i j*load A (F\O) j)<=l9 A (F\O)*ρ^2:=by
 rw[rz A I O (load A (F\O))];have e:(∑ j∈O,a9 A j*load A (F\O) j)=∑ l∈F\O,a9 A l*load A O l:=by
   simpa[load] using rz A O (F\O) (λ _=>1)
 calc
   _<=(∑ j∈O,a9 A j*load A (F\O) j)*ρ:=by
     rw[M5];exact aE λ j h=>bj ((ao r
       (λ l _ _=>d7 A j l)).trans (a _ (s h))) (ak (b8 ..) (f6 ..))
   _<=_:=by
     rw[e,l9,sq,<-aT];apply aW _ pr;rw[M5];exact aE λ l h=>bj (a _ (P0 h).1) (b8 ..)
def o9 (A:Mo n)(I:Clan n):=∑ i∈I,a9 A i^2
def j9 (A:Mo n)(F O I:Clan n):=∑ i∈I,a9 A i*m9 A F O i
def oD (A:Mo n)(F O I:Clan n)(ρ:Real):=
 2*o9 A I+(2+7*ρ)*j9 A F O I+(7*l9 A I+2*l9 A (F\O))*ρ^2
lemma F5 (s:O⊆F)(a:∀ l∈F,load A O l<=ρ)(hi:i∈F):
 load A F i<=ρ+m9 A F O i:=by
 apply aM _ (N1 (a i hi) M9);have b:F.filter (·∈O)=O:=by ext;rw[ac];exact⟨And.right,λ y=>⟨s y,y⟩⟩
 unfold load m9
 conv_rhs => arg 1;rw[<-b,bv]
 rw[<-aH];refine aE λ j _=>?_;have w:=d7 A i j;unfold m8;split_ifs <;> grind
set_option maxHeartbeats 1600000 in
lemma vO (s:O⊆F)(a:∀ l∈F,load A O l<=ρ)(pr:0<=ρ)(r:I⊆F):
 (∑ i∈I,tv A F O i)<=oD A F O I ρ:=by
 let Z:=λ i=>a9 A i*∑ j∈O,rel A i j*load A (F\O) j;have y:(∑ i∈I,tv A F O i)<=
   ∑ i∈I,(2*a9 A i^2+(2+7*ρ)*(a9 A i*m9 A F O i)+
     7*a9 A i*ρ^2+2*(if i∈O then Z i else 0)):=by
   refine aE λ i h=>?_;have p:=bj (xO s a (r h)) (b8 A i);have q:=aW (F5 s a (r h)) (ak (b8 A i) pr);unfold tv Z;split_ifs at p ⊢ <;> linarith only[p,q]
 refine y.trans ?_;rw[aH,aH,aH,<-M4,<-M4,<-M5,<-M4,
   <-M4,<-bv]
 have u:=wU s a pr (show I.filter (·∈O)⊆O from λ i h=>(O6 h).2);change (∑ i∈I with i∈O,Z i)<=_ at u
 unfold oD o9 j9 l9;unfold l9 at u;linarith only[u]
lemma za (h:(t++u).Nodup)(s:∀ l∈t++u,l∈F)
 (o:O⊆F) (a:∀ l∈F,load A O l<=ρ) (pr:0<=ρ):
 sD A u t<=oD A F O t.toFinset ρ:=by
 refine(y9 h s A O).trans ?_;rw[<-dL _ (hE.mp h).1];exact vO o a pr λ i q=>s i (gq _ (R6 q))
lemma xP (A P:Mo n)(h:t.Nodup):
 (a7 A P t++f5 A P t).Nodup:=by
 refine hE.mpr ⟨h.filter _,h.filter _,?_⟩;intro i m j z f;subst j;exact(of_decide_eq_true (Q4 m).2) (of_decide_eq_true (Q4 z).2)
lemma yr (Y:Mo n)(w:aG n->Real):(i5 Y w).Nodup:=by
 unfold i5;exact(nodup_toList _).map (λ U V h=>bZ Test.U h)
lemma g7 {w:aG n->Real}(h:i∈i5 Y w):i.U∈Y:=by
 obtain⟨U,f,rfl⟩:=R0 h;exact mem_toList.mp f
lemma oW (h:i∈j6 (gY b H\Y)):i.U.card=b:=by
 obtain⟨U,f,rfl⟩:=R0 h;exact(O8 (P0 (P0 (mem_toList.mp f)).1).1).2
lemma u2 (hb:4<=b)(H P:Mo n)(w:aG n->Real):
 let t:=b9 b H P w
 t.Nodup∧∀ i∈t,i.U.card=2∨i.U.card=b:=by
 intro t;have v:(j6 (gY b H\exc b H P)).Nodup:=by
   unfold j6;exact(nodup_toList _).map (λ U V h=>bZ Test.U h)
 have l (i) (h:i∈i5 (aY H univ) w):i.U.card=2:=
   (O8 (P0 (g7 h)).1).2
 constructor
 · refine hE.mpr ⟨yr ..,v,?_⟩
   intro i a j d y;subst j;have:=l _ a;have:=oW d;omega
 intro i h;exact(P4 h).imp (l _) oW
lemma Mk (hb:4<=b)(H P:Mo n)(w:aG n->Real)(z q:Real)(i:gS n):
 let t:=b9 b H P w;let v:=a7 H P t;let u:=f5 H P t
 (v++u).Nodup∧((((c7 b H q z i).ts++v).filter (c9 b H P))++u).Nodup:=by
 intro t v u;obtain⟨a,g⟩:=u2 hb H P w;have l:=(xP H P a);refine⟨l,?_⟩;apply List.Nodup.sublist (List.filter_sublist.append (List.Sublist.refl _));rw[kO];refine hE.mpr ⟨yr ..,l,?_⟩;intro j h k y e;subst k;have s:j.U.card=b-1:=(O8 (O6 (g7 h)).1).2;have m:j∈t:=by
   rcases P4 y with p|p <;> exact(Q4 p).1
 have:=g _ m;omega
def h9 (A:Mo n)(i j:Test n):=i.a*oi A {i.U} j
def k9 (A:Mo n)(i j:Test n):=
 ((D A {i.U}∩D A {j.U}).card:Real)*a9 A i*a9 A j
def b6 (A:Mo n)(O:Clan n)(i j:Test n):=
 if i∈O∧j∈O then
   if D A {i.U}⊆D A {j.U} then h9 A i j else k9 A i j
 else 0
lemma vP (A S P:Mo n):
 p A (S∪P)=pwr (D A S∩D A P).card*p A S*p A P:=by
 have h:=cA (D A S) (D A P);have y:=bZ (λ k:Nat=>(2:Real)^k) h;rw[cr,cr] at y;unfold p cI pwr;rw[e3];field_simp;linarith only[y]
lemma vQ (A:Mo n)(i j:Test n):
 0<=k9 A i j∧k9 A i j<=h9 A i j∧
 ((D A {i.U}∩D A {j.U}).card<=1->k9 A i j=h9 A i j):=by
 let z:=(D A {i.U}∩D A {j.U}).card;have v:h9 A i j=(pwr z-1)*a9 A i*a9 A j:=by
   unfold h9 oi a9 z;rw[vP];ring
 have m:=b8 A i;have w:=b8 A j;rw[v,k9];refine⟨by positivity,aW (aW (by linarith only[rT z] : (z:Real)<=pwr z-1) m) w,?_⟩
 change z<=1->(z:Real)*a9 A i*a9 A j=(pwr z-1)*a9 A i*a9 A j;intro q
 interval_cases z <;> norm_num[pwr]
set_option maxHeartbeats 1800000 in
lemma vS (A:Mo n)(O:Clan n){i j:Test n}(z:i≠j):
 0<=h9 A i j-b6 A O i j∧
 h9 A i j-b6 A O i j<= a9 A i*m8 A O i j:=by
 obtain⟨a,b,c⟩:=vQ A i j;have d:=a.trans b;have u:h9 A i j<= a9 A i*rel A i j:=by
   by_cases q:c6 A {i.U} j
   · have w:=o8 (i:=i) (j:=j) q
     rw[h9,oi,w,O1,ei,ei];exact ak (b8 ..) (d7 ..)
   rw[a9,aT,j8 (show touch A i j from ⟨z,q⟩),h9,oi];exact bj (bj (eD _ (ak (pp ..).le (pp ..).le)) j.lo) i.lo
 unfold b6 m8 wT;split_ifs <;> grind
def oJ (f:Test n->Test n->Real)(I F:Clan n)(i:Test n):=
 (∑ j∈F\I,f i j)+(∑ j∈I.erase i,f i j)/2
def nW (f:Test n->Test n->Real)(I F:Clan n):=∑ i∈I,oJ f I F i
lemma Jv (A:Mo n)(h:(t++u).Nodup):
 links A u t=nW (h9 A) t.toFinset (t++u).toFinset:=by
 obtain⟨v,w,d⟩:=hE.mp h;have s:(t++u).toFinset\t.toFinset=u.toFinset:=by
   ext i;simp only[ag,bx,aF];exact⟨λ h=>h.1.resolve_left h.2,λ h=>⟨Or.inr h,λ g=>d i g i h rfl⟩⟩
 have z (x:Word n) (hx:x.Nodup):bil A t x=∑ i∈t.toFinset,∑ j∈x.toFinset,h9 A i j:=by
   rw[bil,<-dL _ v];refine aX rfl λ i _=>?_;rw[row,<-dL _ hx,M4];rfl
 rw[links,z _ w,z _ v,<-dL _ v,<-bC,lS,
   <-aH,nW]
 refine aX rfl λ i y=>?_;rw[oJ,s,<-sum_erase_add _ _ y];unfold h9;ring
lemma Jw (r:I⊆F)(A:Mo n)(O:Clan n):
 0<=nW (h9 A) I F-nW (b6 A O) I F∧
 nW (h9 A) I F-nW (b6 A O) I F<=j9 A F O I:=by
 unfold nW j9;rw[<-bC];suffices ∀ i∈I,0<=oJ (h9 A) I F i-oJ (b6 A O) I F i∧
     oJ (h9 A) I F i-oJ (b6 A O) I F i<= a9 A i*m9 A F O i from
   ⟨M6 λ i q=>(this i q).1,aE λ i q=>(this i q).2⟩
 intro i h;let f:=λ j=>h9 A i j-b6 A O i j;let g:=λ j=>a9 A i*m8 A O i j;have t (X:Clan n) (v:i∉X):0<=∑ j∈X,f j∧(∑ j∈X,f j)<=∑ j∈X,g j:=by
   have z (j) (q:j∈X):i≠j:=λ e=>v (e.symm ▸ q);exact⟨M6 λ j q=>(vS A O (z j q)).1,aE λ j q=>(vS A O (z j q)).2⟩
 obtain⟨a,b⟩:=t (F\I) (λ q=>(P0 q).2 h);obtain⟨c,d⟩:=t (I.erase i) (mE _ _);have w:(∑ j∈I.erase i,g j)<=∑ j∈I,g j:=by
   refine ao (fV ..) λ j _ _=>ak (b8 ..) ?_;unfold m8;split;exact M9;exact d7 ..
 unfold oJ;rw[m9,M4,<-io r];unfold f g at *;simp only[bC] at a b c d;constructor <;> linarith only[a,b,c,d,w]
def fit (A:Mo n)(u t:Word n)(X Y:Real):=
 let F:=(t++u).toFinset
 let I:=t.toFinset
 ∃ O⊆F,∃ ρ:Real,0<=ρ∧(∀ l∈F,load A O l<=ρ)∧
 nW (b6 A O) I F=X∧oD A F O I ρ+j9 A F O I<=Y
lemma wV {X Y:Real}(h:(t++u).Nodup)(g:fit A u t X Y):
 |links A u t-X|+sD A u t<=Y:=by
 obtain⟨O,r,ρ,y,a,e,b⟩:=g;have s:t.toFinset⊆(t++u).toFinset:=by simp
 obtain⟨l,j⟩:=Jw s A O;have m:=za h (λ _ f=>R7 f) r a y;rw[Jv A h,<-e,cK l];exact(N1 j m).trans ((kV ..).le.trans b)
def ot (b M:Nat)(H:Mo n)(i:gS n)(h q s:Real)(up:Bool)(B:Real):=
 let U:=c7 b H q s i
 let P:=i.2
 let t:=b9 b H P (λ e=>h*U.w e)
 let v:=a7 H P t
 let u:=f5 H P t
 ∃ X Y L J:Real,fit (H∪P) u ((U.ts++v).filter (c9 b H P)) X L∧fit H u v Y J∧
  let z:=X-Y+h8 b H P-g6 b M H (cC i.1) h q s
  (if up then z else -z)+L+J<=B
def zb:=Reg λ n b x=>∀ k (H:Mo n),kU n k->(dE b H).Nonempty->
 996/1000<x->∀ M K r,fQ b k (x-1) H M K r->
 let c:=b-1
 let V:=nu M c
 let q:=if x-1<=46/100 then (r c:Real)/V else 0
 let h:=2*(q*V*d c-dD c r)/d M
 ∀ i∈(dA b k (x-1) H M K r).C,
 ot b M H i h q 1 false (15/10000)∧
 ot b M H i h q (1+10/bE n (1/5)) true (29994/10000)
set_option maxHeartbeats 1600000 in
lemma rX {i:gS n}{h q s B:Real}{up:Bool}(hb:4<=b)
 (a:ot b M H i h q s up B):
 let U:=c7 b H q s i;let z:=oV b H i.2 h U-g6 b M H (cC i.1) h q s
 (if up then z else -z)+kept b H i.2 h U (c9 b H i.2)<=B:=by
 intro U z;obtain⟨X,Y,L,J,x,y,c⟩:=a;obtain⟨v,w⟩:=Mk hb H i.2 (λ e=>h*U.w e) s q i;have l:=abs_le.mp (kP.mpr (wV w x));have t:=abs_le.mp (kP.mpr (wV v y));dsimp only[z,oV,U,kept] at *;cases up <;> simp only[Bool.false_eq_true,↓reduceIte] at c ⊢ <;>
   linarith only[c,l.1,l.2,t.1,t.2]
set_option maxHeartbeats 2400000 in
lemma wW (g:zb):residual:=by
 filter_upwards[g] with n f
 intro b x a k H hk hf hx M K r p;unfold ue;intro c m V w q h s Z i hi;have hb:4<=b:=by exact_mod_cast (show(4:Real)<=b by linarith only[a.bL.1,(dN a.big).1])
 have s₀:0<= s:=by unfold s bE;positivity
 have s₂:s<=2:=(denseBits hf a p).1;obtain⟨v,u⟩:=f b x a k H hk hf hx M K r p i hi;have y:=rX hb v;have z:=rX hb u;have l:=abs_le.mp (wS a hf hx p hi (s:=1) N9 (by norm_num))
 have j:=abs_le.mp (wS a hf hx p hi s₀ s₂);simp only[Bool.false_eq_true,↓reduceIte] at y z;dsimp only[c,m,V,w,q,h,s,Z] at *;constructor
 · linarith only[y,l.1]
 linarith only[z,j.2]
def pX (m k j:Nat)(n:Nat):=
 4*((k:Real)+1)*(nu m k*bE n (1/100-2)+bE n (1/100-j))
lemma sH (z:touch A i j):
 ∃ e∈aI i.U,e∈aI j.U:=by
 obtain⟨e,m,h⟩:=S5 z.2;have v (k:Test n) (a:e∈D A {k.U}):e∈aI k.U:=by
   have:= (P0 a).1;simpa[aA] using this
 exact⟨e,v i m,v j h⟩
lemma uA (a:bs n b x)(hr:85*n<=100*R.card)
 (hu:i.U.card<=b) (hk:k<=b) (hw:b<=k+1) {z:Nat} (hz:z<=2)
 (ds:gr Test.U (↑(O):Set (Test n))) (v:0<=δ)
 (act:∀ j∈O,j.U∈R.powersetCard k∧occ A j.U<=2∧j.a<=δ)
 (g:∀ j∈O,touch A i j->(j.U∩i.U).card+z<=k):
 load A O i<=δ*pX R.card k z n:=by
 let T:=O.filter (touch A i);have m:T⊆O:=aJ ..;have e:T.image Test.U⊆rQ R i.U k 2 z:=by
   intro W y;obtain⟨j,h,rfl⟩:=Q0 y;obtain⟨f,t⟩:=O6 h;obtain⟨e,u,w⟩:=sH t;obtain⟨l,r⟩:=O8 u;have b₀:e⊆j.U∩i.U:=subset_inter (O8 w).1 l;exact O7 ⟨(act j f).1,r.symm.le.trans (aC b₀),g j f t⟩
 have s:D A {i.U}⊆aI i.U:=by simp[D,aA]
 have l:∀ W∈T.image Test.U,(aI W∩aA A).card<=2:=by
   intro W h;obtain⟨j,q,rfl⟩:=Q0 h;exact(act _ (m q)).2.1
 have r:=xA a hr hu hk hw (by decide) hz s e l
 rw[gV (show gr Test.U (↑T:Set (Test n)) from
   ds.mono (show(T:Set (Test n))⊆O from m))] at r
 have w:load A O i=load A T i:=by
   refine(dT m ?_).symm;intro j q f;exact bA (λ u=>f (O7 ⟨q,u⟩))
 rw[w,load];apply gs _ (pp A {i.U});rw[M4];refine aM (b:=δ*∑ j∈T,p A ({i.U}∪{j.U})) ?_ ?_
 · rw[M4]
   refine aE λ j q=>?_;rw[j8 (O6 q).2];exact aW (act _ (m q)).2.2 (pp ..).le
 unfold pX;exact(bj r v).trans_eq (by push_cast;ring)
lemma yt (hu:i.U.card<=b)(ds:gr Test.U (↑O:Set (Test n)))(v:0<=δ)
 (act:∀ j∈O,j.U.card=2∧j.a<=δ):load A O i<=δ*d b:=by
 let T:=O.filter (touch A i);have m:T⊆O:=aJ ..;have r:T.image Test.U⊆aI i.U:=by
   intro W y;obtain⟨j,h,rfl⟩:=Q0 y;obtain⟨f,t⟩:=O6 h;obtain⟨e,u,w⟩:=sH t;obtain⟨l,r⟩:=O8 w
   rwa[<-aL l (by rw[(act j f).1,r])]
 have c:T.card<=b.choose 2:=by
   have h:=aC r;rw[eY (ds.mono (show(T:Set (Test n))⊆O from m)),
     aI,aP] at h
   exact h.trans (cH _ hu)
 have w:load A O i=load A T i:=by
   refine(dT m ?_).symm;intro j q f;exact bA (λ u=>f (O7 ⟨q,u⟩))
 rw[w];apply aM (b:=∑ _∈T,δ) (aE ?_)
 · rw[M3,aD,cY δ]
   exact aW (P3 c) v
 intro j h;have y:p A ({i.U}∪{j.U})<=p A {i.U}:=by
   unfold p cI pwr;rw[e3];exact bV (by positivity) (fT (by norm_num)
     (aC fK))
 apply gs _ (pp A {i.U});rw[j8 (O6 h).2,cY _ δ];exact bk (act j (m h)).2 y (pp ..).le v
def rY (n b M:Nat)(Q β:Real):=
 pX n b 1 n+Q*pX M (b-1) 0 n+β*d b
set_option maxHeartbeats 2400000 in
lemma s5 (a:bs n b x)(hr:85*n<=100*R.card)
 (hu:i.U.card<=b) {Q β:Real} (q:0<=Q) (v:0<=β)
 (ds:gr Test.U (↑(insert i O):Set (Test n)))
 (g:∀ j∈O,occ A j.U<=2∧
   (j.U.card=b∨(j.U∈R.powersetCard (b-1)∧j.a<=Q)∨(j.U.card=2∧j.a<=β))):
 load A O i<=rY n b R.card Q β:=by
 let X:=O.filter λ j=>j.U.card=b;let Y:=O.filter λ j=>j.U∈R.powersetCard (b-1)∧j.a<=Q;let Z:=O.filter λ j=>j.U.card=2∧j.a<=β;have x₀:X⊆O:=aJ ..;have y₀:Y⊆O:=aJ ..;have z₀:Z⊆O:=aJ ..;have inj (T:Clan n) (d:T⊆O):gr Test.U (↑T:Set (Test n)):=
   ds.mono (λ _ h=>kM (d h))
 have s:O⊆X∪Y∪Z:=by
   intro j h;simp only[X,Y,Z,bF,ac,h,jF];exact or_assoc.mpr (g j h).2
 have m (B C:Clan n):load A (B∪C) i<=load A B i+load A C i:=
   (bJ (f6 A (B∩C) i)).trans_eq (fP ..)
 have u:load A O i<=load A X i+load A Y i+load A Z i:=
   (ao s (λ j _ _=>d7 A i j)).trans
     ((m _ _).trans (N1 (m _ _) M9))
 refine u.trans (N1 (N1 ?_ ?_) (yt hu (inj Z z₀) v λ _ h=>(O6 h).2))
 · have h₀:85*n<=100*(univ:aG n).card:=by rw[bB];omega
   rw[<-N2 (pX n b 1 n)];have r₁:=uA (A:=A) a h₀ hu (le_refl b) (by omega) (by decide:1<=2)
     (inj X x₀) N9 (λ j h=>⟨O9 ⟨bT _,(O6 h).2⟩,
       (g _ (x₀ h)).1,j.hi⟩)
   rw[bB] at r₁;apply r₁;intro j h z;by_contra! y;have l:=aL (show j.U∩i.U⊆j.U from aN)
     (by rw[(O6 h).2];omega)
   have f:j.U⊆i.U:=inter_eq_left.mp l;exact z.1 (ds (iZ ..) (kM (x₀ h))
     (aL f (by rw[(O6 h).2];exact hu)).symm)
 exact uA a hr hu (cJ ..) (by omega) (by decide:0<=2) (inj Y y₀) q
   (λ j h=>⟨(O6 h).2.1,(g _ (y₀ h)).1,(O6 h).2.2⟩)
   λ j h _=>(aC aN).trans (O8 (O6 h).2.1).2.le
def vT (b:Nat)(H A:Mo n)(F:Clan n):=
 F.filter λ j=>occ A j.U<=2∧(j.U.card=b-> occ H j.U<=1)
def l5 (b M:Nat)(H A:Mo n)(u t:Word n)(h q s:Real):Real×Real:=
 let F:=(t++u).toFinset
 let I:=t.toFinset
 let O:=vT b H A F
 let ρ:=rY n b M |s*q| |h*s|
 (nW (b6 A O) I F,oD A F O I ρ+j9 A F O I)
def pool (b:Nat)(H:Mo n)(i:gS n)(h q s:Real):=
 let U:=c7 b H q s i
 U.ts++b9 b H i.2 (λ e=>h*U.w e)
lemma F6 (x:Real):1-exp (min x 0)<=|x|:=by
 have z:=fg (min x 0);rcases jC x 0 with a|a
 · rw[eO a] at z ⊢
   linarith only[z,neg_le_abs x]
 rw[mM a,nL,O1];exact fI _
lemma poolInfo {i:gS n}{h q s:Real}(hb:4<=b)
 (d:j∈pool b H i h q s):
 let t:=λ e=>h*(c7 b H q s i).w e
 j.U.card<=b∧
 (j.U.card=b∨(j.U∈(cC i.1).powersetCard (b-1)∧j.a<=|s*q|)∨(j.U.card=2∧j.a<=|h*s|))∧
 j.a=(if j.U.card=b then 1 else
   if j.U.card=2 then 1-exp (min (t j.U) 0) else 1-exp (min (-(s*q)) 0)):=by
 intro t;rcases P4 d with v|v
 · have u:j.U∈(cC i.1).powersetCard (b-1):=(O6 (g7 v)).1
   have y: j.U.card=b-1:=(O8 u).2;have a:j.a=1-exp (min (-(s*q)) 0):=by
     obtain⟨W,_,f⟩:=R0 v;rw[<-f]
   refine⟨by omega,.inr (.inl ⟨u,?_⟩),?_⟩
   · rw[a];simpa using F6 (-(s*q))
   rw[bA (by omega),bA (by omega)];exact a
 rcases P4 v with w|w
 · have y:j.U.card=2:=(O8 (P0 (g7 w)).1).2
   have a:j.a=1-exp (min (t j.U) 0):=by
     obtain⟨W,_,f⟩:=R0 w;rw[<-f]
   refine⟨by omega,.inr (.inr ⟨y,?_⟩),?_⟩
   · rw[a]
     refine(F6 _).trans ?_;simp only[t,c7]
     split <;> simp
     positivity
   rw[bA (by omega),aZ y];exact a
 have y:=oW w;refine⟨y.le,Or.inl y,?_⟩;rw[aZ y];obtain⟨W,_,f⟩:=R0 w;rw[<-f];rfl
set_option maxHeartbeats 1600000 in
lemma yv (a:bs n b x){i:gS n}(hr:85*n<=100*(cC i.1).card)
 (A:Mo n) {h q s:Real} (v:∀ j∈t++u,j∈pool b H i h q s):
 let z:=l5 b (cC i.1).card H A u t h q s
 fit A u t z.1 z.2:=by
 let F:=(t++u).toFinset;let O:=vT b H A F;have hb:4<=b:=by exact_mod_cast (show(4:Real)<=b by linarith only[a.bL.1,(dN a.big).1])
 have y (j) (w:j∈F):j∈pool b H i h q s:=v j (R6 w);have ds:gr Test.U (↑F:Set (Test n)):=by
   intro l hl j hj e;have q₁:=(poolInfo hb (y _ hl)).2.2;have q₂:=(poolInfo hb (y _ hj)).2.2;rw[e,<-q₂] at q₁;cases l;cases j;simp only[Test.mk.injEq];exact⟨e,q₁⟩
 have m:O⊆F:=aJ ..;refine⟨O,m,rY n b (cC i.1).card |s*q| |h*s|,?_,?_,rfl,M9⟩
 · unfold rY pX bE nu d
   positivity
 intro j hj;exact s5 a hr (poolInfo hb (y j hj)).1 (fI _) (fI _)
   (ds.mono (show(↑(insert j O):Set (Test n))⊆F from iH hj m))
   (λ l hl=>⟨(O6 hl).2.1,(poolInfo hb (y l (m hl))).2.1⟩)
def tA (b M:Nat)(H:Mo n)(i:gS n)(h q s:Real)(up:Bool):=
 let U:=c7 b H q s i
 let P:=i.2
 let t:=b9 b H P (λ e=>h*U.w e)
 let v:=a7 H P t
 let u:=f5 H P t
 let X:=l5 b M H (H∪P) u ((U.ts++v).filter (c9 b H P)) h q s
 let Y:=l5 b M H H u v h q s
 let z:=X.1-Y.1+h8 b H P-g6 b M H (cC i.1) h q s
 (if up then z else -z)+X.2+Y.2
lemma JM (a:bs n b x){i:gS n}(hr:85*n<=100*(cC i.1).card)
 (e:(cC i.1).card=M) {h q s B:Real} {up:Bool}
 (g:tA b M H i h q s up<=B):ot b M H i h q s up B:=by
 subst M;let U:=c7 b H q s i;let w:=b9 b H i.2 (λ e=>h*U.w e);let v:=a7 H i.2 w;let u:=f5 H i.2 w;let t:=(U.ts++v).filter (c9 b H i.2);have p (j) (m:j∈v++u):j∈pool b H i h q s:=by
   apply lJ;rcases P4 m with d|d <;> exact(Q4 d).1
 have r (j) (m:j∈t++u):j∈pool b H i h q s:=by
   rcases P4 m with d|d
   · rcases P4 (Q4 d).1 with z|z
     · exact gq _ z
     exact p j (gq _ z)
   exact p j (lJ _ d)
 exact⟨_,_,_,_,yv a hr _ r,yv a hr _ p,g⟩
def pairGap:=Reg λ n b x=>∀ k (H:Mo n),kU n k->(dE b H).Nonempty->
 996/1000<x->∀ M K r,fQ b k (x-1) H M K r->
 let c:=b-1
 let V:=nu M c
 let q:=if x-1<=46/100 then (r c:Real)/V else 0
 let h:=2*(q*V*d c-dD c r)/d M
 ∀ i∈(dA b k (x-1) H M K r).C,
 tA b M H i h q 1 false<=15/10000∧
 tA b M H i h q (1+10/bE n (1/5)) true<=29994/10000
lemma zd (g:pairGap):residual:=by
 apply wW
 filter_upwards[g] with n f
 intro b x a k H hk hf hx M K r p c V q h i hi;have e:(cC i.1).card=M:=(O6 (O6 hi).2.1).2.1;have hr:85*n<=100*(cC i.1).card:=by rw[e];exact p.2.2.2.1.1
 obtain⟨l,t⟩:=f b x a k H hk hf hx M K r p i hi;exact⟨JM a hr e l,JM a hr e t⟩
lemma wX (g:pairGap):locSingle:=xI (zd g)
lemma zg (f:Test n->Test n->Real)(I F:Clan n):
 nW f I F=(∑ i∈I,∑ j∈F\I,f i j)+
   ((∑ i∈I,∑ j∈I,f i j)-∑ i∈I,f i i)/2:=by
 rw[nW,<-bC,lS,<-aH];refine aX rfl λ i h=>?_;rw[oJ,<-sum_erase_add _ _ h,add_sub_cancel_right]
lemma KC (b:Nat)(H P:Mo n):
 h8 b H P=(D H P).card*(bS n b)^2/2-
   (d b-1)*bS n b*(∑ U∈touched b H P,(a6 H P U:Real)*p H {U}):=by
 rw[pZ,h8,bC,M3,aD,<-M4];ring
end
end OMA.S_erdos_1156.PlantCalc.Avoid
end

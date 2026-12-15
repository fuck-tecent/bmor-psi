import Conjectures.Erdos.P1156.Avoidance

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace P1156NamesPairTerms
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
end P1156NamesPairTerms

section
open OMA.S_erdos_1156 renaming Fam->Mo
open Finset renaming mem_filter->ac,mem_sdiff->ag,mem_powersetCard->ah,sum_le_sum_of_subset_of_nonneg->ao,card_le_card->aC,sum_le_sum->aE,sum_add_distrib->aH,filter_subset->aJ,eq_of_subset_of_card_le->aL,inter_subset_left->aN,sdiff_subset->aO,card_powersetCard->aP,disjoint_iff_inter_eq_empty->aQ,mem_inter->aR,sum_congr->aX,disjoint_left->bg,sum_filter->bv,card_fin->bB,sum_sub_distrib->bC,powersetCard_mono->bD,mem_union->bF,mem_image->bG,mem_biUnion->bN,card_sdiff_add_card_inter->bO,subset_univ->bT,union_biUnion->bX,sdiff_eq_self_of_disjoint->cj,card_union_add_card_inter->cA,not_disjoint_iff->cD,mem_union_right->cF,inter_subset_right->cO,card_union_of_disjoint->cQ,inter_comm->cU,card_pos->cZ,sdiff_subset_sdiff->dk,mem_union_left->dG,induction_on->dH,singleton_subset_iff->dJ,card_union_le->dK,ext_iff->dO,card_insert_of_notMem->dR,sum_subset->dT,card_sdiff_of_subset->dV,card_empty->dY,mem_singleton->eg,card_biUnion_le->ek,card_erase_of_mem->eB,sdiff_eq_empty_iff_subset->eE,filter_mem_eq_inter->eH,not_disjoint_iff_nonempty_inter->eM,disjoint_union_right->eQ,inter_subset_inter->eR,mem_erase->eW,card_image_of_injOn->eY,mem_Icc->fo,subset_insert->fC,sum_comm->fE,inter_eq_right->fJ,subset_union_left->fK,sum_union_inter->fP,erase_subset->fV,sum_filter_add_sum_filter_not->gi,card_singleton->gj,mem_powerset->gw,card_eq_zero->gx,card_le_univ->gA,single_le_sum->gD,sum_eq_zero->gF,mem_product->gJ,subset_inter_iff->gK,mem_insert->gM,subset_union_right->gP,subset_biUnion_of_mem->gQ,not_nonempty_iff_eq_empty->gT,sum_image->gV,sum_fiberwise_of_maps_to->hH,mem_univ->hR,mem_image_of_mem->hS,sum_sdiff->io,card_biUnion->iC,insert_subset->iH,sum_eq_single_of_mem->iO,card_le_one->iQ,card_product->iT,card_image_le->iX,mem_insert_self->iZ,sum_neg_distrib->jn,mem_singleton_self->jy,subset_iff->jB,card_filter_le->jG,card_filter_add_card_filter_not->jJ,sdiff_union_of_subset->jL,sum_boole->jM,filter_subset_filter->jS,empty_subset->kq,insert_erase->kv,mem_range->ky,prod_const->kB,sdiff_sdiff_eq_self->kE,card_sdiff->kH,eq_empty_of_forall_notMem->kK,mem_insert_of_mem->kM,card_univ->kT,sum_union->kX,card_pair->kZ,card_le_card_of_injOn->lI,sum_div->lS,prod_pow_eq_pow_sum->lU,sum_pos->mh,notMem_erase->mE,union_subset->mN,card->mP
open Fintype renaming card->iE,card_fin->kW
open List renaming mem_append->aF,mem_filter->aK,mem_toFinset->bx,mem_map->ck,mem_cons_of_mem->cB,filter_append->dB,sum_toFinset->dL,mem_cons_self->dP,cons_append->fA,mem_append_left->gq,map_cons->gH,sum_cons->gI,sum_nonneg->gW,nodup_append->hE,mem_of_mem_erase->iI,filter_filter->jz,nil_append->jY,map_map->kx,prod_toFinset->kG,append_assoc->kO,filter_true->lh,sum_eq_zero->li,nodup_cons->lH,mem_append_right->lJ,erase_cons_tail->lO,map_congr_left->lV,filter_eq_self->lW,filter_cons->mO,map_append->mV,sum_append->mW,mem_cons->nD,map->nO
open Nat renaming cast_le->aB,cast_choose_two->cG,choose_le_choose->cH,sub_le->cJ,choose->cS,cast_add->dI,mul_le_mul_left->eI,cast_pos->eJ,choose_le_pow->fd,cast_sum->fu,choose_pos->fF,eq_zero_of_not_pos->fN,choose_succ_right_eq->fX,choose_succ_succ->fZ,pow_le_pow_left->gv,cast_zero->gE,cast_sub->gX,choose_mul->hZ,mul_le_mul->ig,choose_eq_zero_of_lt->iW,pos_of_ne_zero->jA,factorial_mul_descFactorial->jK,choose_one_right->jT,choose_symm->jV,pow_sub_le_descFactorial->jW,add_le_add_left->jZ,cast_one->kj,cast_mul->ku,add_sub_cancel->kA,add_le_add->kD,add_sub_of_le->kN,descFactorial_le_pow->kQ,factorial->kR,card_Icc->lq,le_mul_of_pos_left->lD,zero_le->lK,mul_le_mul_right->lM,pow_le_pow_right->lN,card_Ico->mC,lt_succ_of_le->mJ,le_of_lt_succ->mL,le_succ->mQ,one_le_cast->mR,cast_succ->nB,sub_self->nG
open OMA.S_erdos_1156 renaming inside->aA,Block->aG,pairs->aI,tiny->aV,mulR->aW,free->aY,mulL->bj,RangeOK->bs,nuSize->bw,powN->bE,theta->bS,coin->cx,leftV->cC,coinPos->cE,fair->cI,inside_sub->cR,tiny_pow->cW,denseTrial->dA,edgesIn->dD,fibers->dE,shapes->dF,largeScale->dN,Ipair->dS,localTheta->dU,family->dW,condWt->eo,disj->ev,countIn->ey,ordinary->eF,cancelR->eG,Graph->eN,unionV->fz,Profile->fB,Thick->fQ,roundBounds->fR,coinEq->fS,powR->fT,cancelL->gs,proper->gB,proper_iff->gO,admissS->gR,Item->gS,universeB->gU,tests->gY,frac->iy,exceptional->iA,partWeight->iF,admB->iU,expInc->jv,star->jN,penalty->jQ,packs->jR,indep->jU,powL->kI,bins->kJ,Base->kU,component->kY,L40_s3->lL,normalizer->lY,tokens->lZ,Thin->mI,bias->ny,linked->nA,available->nF,Params->nH,Stats->nK,capOK->nN
open Real renaming log_le_sub_one_of_pos->cX,log_rpow->eX,add_one_le_exp->fg,log_mul->fj,log_le_log_iff->fD,rpow_natCast->fH,log_two_gt_d9->gG,log_le_log->gL,log_two_lt_d9->hI,log_pow->hL,rpow_add->hN,exp_pos->iB,exp_le_one_iff->jH,rpow_pos_of_pos->jX,log_div->ko,rpow_neg->kz,log_nonneg->lA,exp_add->lB,log_inv->lF,exp_sum->my,rpow_def_of_pos->mU,log_one->mY,exp_neg->nh,log_exp->nj,one_le_exp_iff->nx,exp_zero->nL
open Set renaming InjOn->gr,MapsTo->lX,Icc->nJ
open P1156NamesPairTerms (ak aD aM aT aZ bk bA bH bI bJ bV bW bZ cr cK cY du dC dQ dX dZ ei ej es eD eK eL eO eS eT eV eZ fy fG fI fO fU fW fY gy gC gN gZ hJ hO ik ir ix iG iJ iK iL iV jq jC jD jE jF jI jO jP kF kL kP kV lC lE lG lQ mA mB mG mH mM mX nr nI)
open Finset renaming sum_const->M3,mul_sum->M4,sum_mul->M5,sum_nonneg->M6,mem_Icc->M7
open P1156NamesPairTerms (M9 N1 N2 N3 N4 N5 N6 N7 N8 N9 O1 O2 O3)
open OMA.S_erdos_1156 renaming castNN->O4,clean->O5
namespace OMA.S_erdos_1156.PlantCalc.Avoid.Duo
open Real Finset Filter Classical
noncomputable section
variable {n b c k M K t:Nat}{H P S Z A:Mo n}{R W U V e:aG n}{r:fB}{x q B:Real}
lemma iu (A Z:Mo n):aA (A∪Z)=aA A∪aA Z:=by simp[aA,bX]
lemma c8 (A:Mo n)(U:aG n):D A {U}=aY A U:=by simp[D,aA,aY]
lemma Ma (H Z:Mo n):aA (D H Z)=D H Z:=by
 ext e;constructor
 · intro h
   obtain⟨f,i,j⟩:=Q8 h;have g:=(O8 (cR Z (P0 i).1)).2;obtain⟨a,d⟩:=O8 j
   rwa[aL a (by omega)]
 intro h;exact Q9 ⟨e,h,O9 ⟨Subset.refl _,
   (O8 (cR Z (P0 h).1)).2⟩⟩
lemma h7 (h:P∈dF R K c r):
 ev P∧(∀ U∈P,U.card<=c)∧(∀ U∈P,U⊆R):=by
 simp only[dF,kJ,ac] at h;obtain⟨⟨_,a,e,_,m⟩,_⟩:=h;exact⟨a,λ U i=>(m U i).2,λ U i=>e ▸ gQ id i⟩
lemma vx (h:P∈dF R K c r)(hc:1<=c):
 (P.filter (·.card=c)).card=r c:=by
 simp only[dF,ac] at h;exact h.2 c (fo.mpr ⟨hc,M9⟩)
lemma oS (h:P∈dF R K c r)(hc:1<=c)(l:R⊆W):
 ey c P W=r c:=by
 unfold ey num;rw[<-vx h hc];apply bZ (Nat.cast:Nat->Real);apply bZ mP;ext U;simp only[ac];exact⟨λ m=>⟨m.1,m.2.1⟩,λ m=>⟨m.1,m.2,((h7 h).2.2 U m.1).trans l⟩⟩
def sj (c:Nat)(H P S:Mo n):=
 P.filter λ F=>F.card=c∧Disjoint (aI F) (aA H∪aA S)
def pool (c:Nat)(H P S:Mo n):=sj c H P S∪sj c H S P
lemma wA (i:U∈P):aI U⊆aA P:=gQ aI i
lemma pC (d:ev P)(i:U∈P)(j:V∈P)(ne:U≠V):
 Disjoint (aI U) (aI V):=by
 apply Q7;intro e a b;obtain⟨l,m⟩:=O8 a;obtain⟨v,w⟩:=P8 (show 0<e.card by omega)
 exact Q6 (d i j ne) (l w) ((O8 b).1 w)
lemma JF (d:ev P)(a:iU b H P)(c:Nat)(W:aG n)(S:Mo n):
 ey c P W<=((sj c H P S).filter (·⊆W)).card+bE n (55/100)+dS P S:=by
 let m:=λ F:aG n=>F.card=c∧F⊆W;let Y:=sj c H P S;let T:=P.filter λ F=>¬ Disjoint (aI F) (aA H∪aA S);have f:P.filter m⊆Y.filter (·⊆W)∪T:=by
   intro F h;obtain⟨i,e,w⟩:=O6 h;by_cases j:Disjoint (aI F) (aA H∪aA S)
   · exact dG _ (O7 ⟨O7 ⟨i,e,j⟩,w⟩)
   exact cF _ (O7 ⟨i,j⟩)
 let L:=λ F=>aI F∩(aA H∪aA S);have z:(T:Set (aG n)).PairwiseDisjoint L:=by
   intro F i G j ne;exact(pC d (O6 i).1 (O6 j).1 ne).mono aN aN
 have l:T.biUnion L⊆(aA H∩aA P)∪(aA P∩aA S):=by
   intro e i;obtain⟨F,j,u⟩:=Q8 i;obtain⟨v,w⟩:=Q2 u;have t:=wA (O6 j).1 v;simp only[bF,aR] at w ⊢;tauto
 have y:T.card<=(T.biUnion L).card:=by
   rw[iC z];simpa using (aE (s:=T) (f:=λ _=>1) (g:=λ F=>(L F).card)
     λ F h=>P9 (eM.mp (O6 h).2))
 have u:=(aC f).trans ((dK ..).trans
   (jZ (y.trans ((aC l).trans (dK ..))) _))
 have o:=aB (α:=Real) |>.mpr u;push_cast at o;have hm:ey c P W=((P.filter m).card:Real):=by
   unfold ey num;apply bZ (Nat.cast:Nat->Real);apply bZ mP;ext;simp[m]
 rw[hm];have p:=a.2.1;unfold dS at p ⊢;linarith only[p,o]
lemma e6 (h:U.card=c): (aI U).card=c.choose 2:=by rw[aI,aP,h]
lemma many (h:U.card=c)(hc:3<=c):1<(aI U).card:=by
 rw[e6 h];exact lt_of_lt_of_le (by decide:1<cS 3 2) (cH 2 hc)
lemma pD (i:U∈sj c H P S)(j:V∈sj c H S P):
 Disjoint (aI U) (aI V):=
 ((eQ.mp (O6 i).2.2).2).mono_right (wA (O6 j).1)
lemma uN (a:iU b H P)(s:iU b H S)(dp:ev P)(ds:ev S)
 (hc:3<=c) (W:aG n):
 ey c P W+ey c S W<=
 ((pool c H P S).filter (·⊆W)).card+2*(bE n (55/100)+dS P S):=by
 have h:Disjoint (sj c H P S) (sj c H S P):=by
   apply Q7;intro U i j;have d:=disjoint_self.mp (pD i j);have p:=many (O6 i).2.1 hc;simp[d] at p
 have m:=JF dp a c W S;have l:=JF ds s c W P;rw[pool,filter_union,cQ (h.mono (aJ ..) (aJ ..)),dI];rw[dS,cU] at l;unfold dS at m ⊢;linarith only[m,l]
lemma poolInfo (i:U∈pool c H P S):
 U.card=c∧Disjoint (aI U) (aA H)∧aI U⊆aA (P∪S)∧
 (∀ V:aG n,V=U∨(∃ v:Fin n,v∉U∧V=insert v U∧
    Disjoint (jN U v) (aA H∪aA (P∪S)))->
    py c H P S V∨py c H S P V):=by
 rcases S1 i with i|i
 · obtain⟨j,e,f⟩:=O6 i
   rw[iu];exact⟨e,(eQ.mp f).1,(wA j).trans fK,
     λ V t=>.inl ⟨U,j,e,f,by rw[iu];exact t⟩⟩
 obtain⟨j,e,f⟩:=O6 i;rw[iu];exact⟨e,(eQ.mp f).1,(wA j).trans gP,
    λ V t=>.inr ⟨U,j,e,f,by rw[iu,union_comm (aA S)];exact t⟩⟩
lemma wB (a:Gd H x)(l:Gd P B):Gd (H∪P) (x+B):=by
 intro v;have s:nbr (H∪P) v⊆nbr H v∪nbr P v:=by
   intro u h;obtain⟨e,i,j,m⟩:=b7.mp h;rw[iu] at i;exact(S1 i).elim
    (λ r=>dG _ (b7.mpr ⟨_,r,j,m⟩))
    λ r=>cF _ (b7.mpr ⟨_,r,j,m⟩)
 apply aM (P3 ((aC s).trans (dK ..)));rw[dI];exact N1 (a v) (l v)
lemma x2 (h:P∈dF R K c r):Gd P c:=by
 intro v;refine P3 ((aC ?_).trans
   (oO (h7 h).1 (h7 h).2.1 v))
 intro u i;obtain⟨e,m,t,z⟩:=b7.mp i;obtain⟨F,j,s⟩:=Q8 m;exact b7.mpr ⟨F,j,(O8 s).1 t,(O8 s).1 z⟩
def x3 (A:Mo n)(U:aG n):=
 (univ:aG n).filter λ v=>v∉U∧Disjoint (jN U v) (aA A)
lemma pE {v:Fin n}(_h:v∉U)(j:e∈jN U v):v∈e∧(e.erase v).Nonempty:=by
 obtain⟨i,m⟩:=P0 j;obtain⟨l,f⟩:=O8 i;have a:v∈e:=by
   by_contra t;exact m (O9 ⟨λ w g=>(T6 (l g)).resolve_left (by grind),f⟩)
 exact⟨a,P8 (by rw[eB a,f];decide)⟩
lemma yN (a:Gd A B)(U:aG n):
 (n:Real)<=(x3 A U).card+U.card*(1+B):=by
 have s:(univ:aG n)⊆x3 A U∪(U∪U.biUnion (nbr A)):=by
   intro v i;by_cases h:v∈U
   · exact cF _ (dG _ h)
   by_cases j:Disjoint (jN U v) (aA A)
   · exact dG _ (O7 ⟨i,h,j⟩)
   obtain⟨e,f,m⟩:=S5 j;obtain⟨l,u,z⟩:=pE h f;obtain⟨ne,g⟩:=T0 z;have w:=(O8 (P0 f).1).1 g;exact cF _ (cF _ (Q9
    ⟨u,(T6 w).resolve_left ne,b7.mpr ⟨e,m,g,l⟩⟩))
 have y:((U.biUnion (nbr A)).card:Real)<=U.card*B:=by
   apply aM (P3 ek);rw[fu];simpa using aE (s:=U) λ v _=>a v
 have z:=aB (α:=Real) |>.mpr ((aC s).trans
   ((dK ..).trans (jZ (dK ..) _)))
 rw[bB,dI,dI] at z;linarith only[z,y]
def bad (Z A:Mo n)(U:aG n):Prop:=
 1<=(aI U∩aA Z).card∧2<=(aI U∩aA A).card
lemma A5 (i:U∈R.powersetCard (t+1))(h:bad Z A U):
 ∃ V∈d8 Z R t 1,∃ a∈V,∃ v∈nbr A a,insert v V=U:=by
 obtain⟨s,u⟩:=O8 i;obtain⟨e,he⟩:=P8 h.1;obtain⟨l,o⟩:=Q2 he;obtain⟨eU,e2⟩:=O8 l;have m:¬aI U∩aA A⊆{e}:=by
   intro f;have y:=h.2.trans (aC f);simp at y
 obtain⟨p,hp,ne⟩:=not_subset.mp m;obtain⟨b,a⟩:=Q2 hp;obtain⟨pU,p2⟩:=O8 b;obtain⟨v,vp,ve⟩:=not_subset.mp (show ¬p⊆e from λ g=>ne
    (eg.mpr (aL g (by omega))))
 obtain⟨w,z⟩:=P8 (show 0<(p.erase v).card by rw[eB vp,p2];decide)
 have j:=pU vp;refine⟨U.erase v,O7 ⟨O9
   ⟨(fV ..).trans s,by rw[eB j,u];omega⟩,P9
   ⟨e,Q3 ⟨O9 ⟨λ y g=>T5 ⟨by grind,eU g⟩,e2⟩,o⟩⟩⟩,
   w,erase_subset_erase _ pU z,v,b7.mpr ⟨_,a,(T0 z).2,vp⟩,kv j⟩
lemma A6 (hd:(n:Real)^2<=10*d R.card)(np:0<(n:Real))
 (z:((aA Z).card:Real)<=2*n*aV n) (tc:(t:Real)<=aV n) (p:1000<=aV n):
 ((d8 Z R t 1).card:Real)*n<=R.card.choose t*aV n^4:=by
 let T:=aV n;have tp:0<=T:=by unfold T;linarith
 have dp:0<d R.card:=by nlinarith
 have y:((d8 Z R t 1).card:Real)<=∑ U∈R.powersetCard t,hit Z U:=by
   unfold d8;rw[<-N5 (((_ :Mo n).card):Real),<-aD,<-M3,bv];apply aE;intro U _
   split
   · unfold hit;exact_mod_cast ‹1<=_›
   exact oY ..
 rw[oG Z R t dp,aP] at y;apply(aW y np.le).trans;rw[aT];apply bj _ (O4 _);rw[<-hJ,du,bW dp];have g:hit Z R<=2*n*T:=(P3 (aC cO)).trans z;apply aM (b:=T^2*(2*n*T)*n)
 · exact aW (bk (d6 tc) g (oY ..) (by positivity)) np.le
 have e:=a8 p (by decide:3<4)
 change 1000*T^3<=T^4 at e;linarith only[bj hd (show 0<=T^3 by positivity),aW e dp.le,
   show 0<=T^3*d R.card by positivity]
def rI (t:Nat)(Z A:Mo n)(U:aG n):=if bad Z A U then 4*aV n^2*cx t else 0
lemma xq (Z A:Mo n)(t:Nat)(U:aG n):0<=rI t Z A U:=by
 unfold rI cx;split <;> positivity
set_option maxHeartbeats 2000000 in
lemma wC (a:bs n b x)(hd:(n:Real)^2<=10*d R.card)
 (hr:85*n<=100*R.card) (z:((aA Z).card:Real)<=2*n*aV n)
 (gt:Gd A B) (bp:0<=B) (ht:1<=t) (tc:t<=b):
 (∑ U∈R.powersetCard t,rI t Z A U)*n^2<=nu R.card t*aV n^12*B:=by
 cases t with
 | zero=>omega
 | succ t=>
   let T:=aV n;have p:1000<=T:=a.small.2.2.2;have tp:0<=T:=by linarith
   have np:(0:Real)<n:=by linarith[(bw a).1]
   have te:((t+1:Nat):Real)<=T:=(P3 tc).trans a.small.2.1;have tl:(t:Real)<=T:=by push_cast at te;linarith
   have bn:1000*b<=n:=by exact_mod_cast (bw a).2.2.1
   let E:=(R.powersetCard (t+1)).filter (bad Z A);have z':E⊆(d8 Z R t 1).biUnion λ V=>
       V.biUnion λ u=>(nbr A u).image λ v=>insert v V:=by
     intro U i;obtain⟨V,l,u,m,v,h,e⟩:=A5 (O6 i).1 (O6 i).2;exact Q9 ⟨V,l,Q9 ⟨u,m,Q1 ⟨v,h,e⟩⟩⟩
   have c':(E.card:Real)<=(d8 Z R t 1).card*(T*B):=by
     refine aM (P3 ((aC z').trans ek)) ?_;rw[fu,<-aD,<-M3];apply aE;intro V h;apply aM (P3 ek);rw[fu];refine aM (aE λ u (_:u∈V)=>(P3 iX).trans (gt u)) ?_;rw[M3,aD,(O8 (O6 h).1).2];exact aW tl bp
   have w:(R.card.choose t:Real)*n<=R.card.choose (t+1)*(2*T):=by
     have g:=fX R.card t;have e:R.card.choose t*n<=R.card.choose (t+1)*(2*(t+1)):=by
       rw[dZ,g];have j:=eI (R.card.choose t) (show n<=2*(R.card-t) by omega)
       rwa[dZ _ 2] at j
     apply aM (b:=(R.card.choose (t+1):Real)*(2*↑(t+1:Nat))) (by exact_mod_cast e)
     gcongr
   have l:=A6 hd np z tl p;unfold rI;rw[<-bv,M3,aD];change (E.card:Real)*(4*T^2*cx (t+1))*n^2<=
     (R.card.choose (t+1):Real)*cx (t+1)*T^12*B
   have cp:0<=cx (t+1):=(cE _).le;have e:=a8 p (by decide:8<12)
   linarith only[aW c' (show 0<=4*T^2*cx (t+1)*n^2 by positivity),
      aW l (show 0<=4*T^3*B*cx (t+1)*n by positivity),
      aW w (show 0<=4*T^7*B*cx (t+1) by positivity),
      aW e (show 0<=(R.card.choose (t+1):Real)*B*cx (t+1) by positivity),
      show 0<=(R.card.choose (t+1):Real)*B*cx (t+1)*T^8 by positivity]
def hits (H Z:Mo n)(U:aG n):=(aI U∩D H Z).card
def kept (c:Nat)(H P S:Mo n)(U:aG n):=
 if c5 c H P S (ban U) then p (H∪(P∪S)) {U} else 0
lemma tf (c:Nat)(H P S:Mo n)(U:aG n):0<=kept c H P S U:=by
 unfold kept;split;exact(pp ..).le;exact M9
lemma rj (H Z:Mo n)(U:aG n):aY H U∩D H Z=aI U∩D H Z:=by
 ext;simp only[aY,aR,D,ag];tauto
lemma hot (H Z:Mo n)(i:Test n):¬c6 H Z i↔0<hits H Z i.U:=by
 rw[c6,disjoint_comm,c8,eM,<-cZ,rj];rfl
lemma n9 (H Z:Mo n)(U:aG n):D (H∪Z) {U}=aY H U\D H Z:=by
 rw[c8];ext;simp only[aY,D,iu,bF,ag];tauto
lemma ow (h:hits H (P∪S) U<=1)(c:Nat):
 kept c H P S U=(1+(hits H (P∪S) U:Real))*cI (aY H U):=by
 have g:c5 c H P S (ban U)=true:=decide_eq_true (Or.inl h);rw[kept,aZ g,p,n9];have e:=bO (aY H U) (D H (P∪S));rw[rj] at e
 generalize eq:hits H (P∪S) U=k at *
 unfold hits at eq;rw[eq] at e;unfold cI pwr
 interval_cases k
 · rw[show(aY H U\D H (P∪S)).card=(aY H U).card by omega];norm_num
 rw[<-e,iK];push_cast;field_simp;ring
lemma topHit (i:U∈pool c H P S)(hc:3<=c):
 1<hits H (P∪S) U∧kept c H P S U=1:=by
 obtain⟨f,d,s,j⟩:=poolInfo i;have y:aI U⊆D H (P∪S):=λ _ m=>P1 ⟨s m,Q6 d m⟩;have g:c5 c H P S (ban U)=true:=decide_eq_true (Or.inr (j U (.inl rfl)));rw[hits,inter_eq_left.mpr y,kept,aZ g,p,n9,
    eE.mpr (show aY H U⊆D H (P∪S) from aO.trans y)]
 exact⟨many f hc,by simp[cI,pwr]⟩
lemma oT (A:Mo n)(v w:Word n):e4 A (v++w)=e4 A v+e4 A w:=add ..
lemma via (A:Mo n)(Y:Mo n)(f:aG n->Test n)(s:Test n->Bool):
 e4 A ((Y.toList.map f).filter s)=∑ U∈Y,if s (f U) then (f U).a*p A {(f U).U} else 0:=by
 unfold e4 tot;have e (g:aG n->Real):(Y.toList.map g).sum=∑ i∈Y,g i:=by rw[<-dL _ (nodup_toList _),toList_toFinset]
 rw[<-e]
 generalize Y.toList=l
 induction l with
 | nil=>simp
 | cons i l ih=>cases h:s (f i) <;> simp[h,ih]
lemma KY (c:Nat)(H P S Y:Mo n)(t:aG n->Real):
 e4 (H∪(P∪S)) ((i5 Y t).filter (c5 c H P S))=
 ∑ U∈Y,(1-exp (min (t U) 0))*kept c H P S U:=by
 rw[i5,via];apply aX rfl;intro U _;change (if c5 c H P S (ban U) then (1-exp (min (t U) 0))*p (H∪(P∪S)) {U} else 0)=_;unfold kept
 split <;> simp
lemma KZ (c:Nat)(H P S Y:Mo n):
 let Z:=P∪S;let V:=a7 H Z (j6 Y)
 e4 (H∪Z) (V.filter (c5 c H P S))-e4 H V=
 ∑ U∈Y with 0<hits H Z U,(kept c H P S U-cI (aY H U)):=by
 intro Z V;have w (A:Mo n) (s:Test n->Bool):
    e4 A (V.filter s)=
     ∑ U∈Y with 0<hits H Z U,if s (ban U) then p A {U} else 0:=by
   rw[show V=(Y.toList.map ban).filter (λ i=>decide (¬c6 H Z i)) from rfl,
       jz,via,bv]
   apply aX rfl;intro U _;simp only[Bool.and_eq_true,decide_eq_true_eq,hot,ban,N2];split_ifs <;> first | rfl | tauto | simp_all
 have h:=w H (λ _=>true);simp only[lh,if_true,p,c8] at h;rw[w,h,<-bC];rfl
lemma rJ (h:0<=q):q-q^2/2<=1-exp (-q)∧1-exp (-q)<=q:=by
 refine⟨?_,by linarith[fg (-q)]⟩
 have a:=Real.sum_le_exp_of_nonneg h 3;norm_num[Finset.sum_range_succ,kR] at a;rw[nh];have p:0<=1-q+q^2/2:=by nlinarith[bH (q-1)]
 have z:(exp q)⁻¹<=1-q+q^2/2:=(inv_le_iff_one_le_mul₀ (iB q)).mpr
    (by linarith only[aW a p,bH (q^2)])
 linarith only[z]
def fans (c:Nat)(H P S:Mo n):=
 (pool c H P S).biUnion λ U=>(x3 (H∪(P∪S)) U).image λ v=>insert v U
lemma fanSize (a:Gd (H∪(P∪S)) B)(dp:ev P)(ds:ev S)(hc:3<=c):
 ((pool c H P S).card:Real)*(n-c*(1+B))<=(fans c H P S).card:=by
 let E:=λ U:aG n=>(x3 (H∪(P∪S)) U).image λ v=>insert v U;have d:(pool c H P S:Set (aG n)).PairwiseDisjoint E:=by
   intro U i V j ne;have f:Disjoint (aI U) (aI V):=by
     rcases S1 i with i|i <;> rcases S1 j with j|j
     · exact pC dp (O6 i).1 (O6 j).1 ne
     · exact pD i j
     · exact(pD j i).symm
     exact pC ds (O6 i).1 (O6 j).1 ne
   apply Q7;intro W l y;obtain⟨u,_,rfl⟩:=Q0 l;obtain⟨v,_,e⟩:=Q0 y;have h:=aC (mN (fC u U)
     (show V⊆insert u U by rw[<-e];exact fC ..))
   have h':=card_insert_le u U;have g:=cA U V;have s:=(poolInfo i).1;have t:=(poolInfo j).1;have k:0<(aI (U∩V)).card:=by
     rw[aI,aP];exact fF (by omega)
   obtain⟨z,hz⟩:=P8 k;exact Q6 f (bD (show U∩V⊆U from aN) hz)
     (bD cO hz)
 rw[fans,iC d,fu,<-aD,<-M3];refine aE λ U i=>?_;dsimp only[E];rw[eY]
 · have w:=yN a U
   rw[(poolInfo i).1] at w;linarith
 intro v j u l e;change insert v U=insert u U at e;have h:v∈insert u U:=by rw[<-e];simp
 exact(T6 h).resolve_right (O6 j).2.1
lemma rK (h:U.card=b)(hb:3<=b)(d:Disjoint (aI U) (aA H)):
 U∈eF b H:=by
 have m:U∉H:=by
   intro i;obtain⟨e,l⟩:=P8 (lt_trans Nat.zero_lt_one (many h hb));exact Q6 d l (wA i l)
 exact P1 ⟨P1
   ⟨O9 ⟨bT _,h⟩,m⟩,λ i=>by
     have y:=(O6 i).2;rw[R5 d,dY] at y;omega⟩
lemma pR (h:V∈fans c H P S)(hc:3<=c)(e:c+1=b):
 V∈eF b H∧1<hits H (P∪S) V∧kept c H P S V=1/pwr c:=by
 obtain⟨U,i,w⟩:=Q8 h;obtain⟨v,j,rfl⟩:=Q0 w;obtain⟨_,m,d⟩:=O6 j;rw[iu] at d;obtain⟨f,g,l,y⟩:=poolInfo i;have a:aI U⊆aI (insert v U):=bD (fC ..);have t:aI (insert v U)=aI U∪jN U v:=(union_sdiff_of_subset a).symm;have k:(insert v U).card=b:=by rw[dR m,f,e]
 have s:aI U⊆D H (P∪S):=λ _ u=>P1 ⟨l u,Q6 g u⟩;have o:c5 c H P S (ban (insert v U))=true:=decide_eq_true
   (Or.inr (y _ (.inr ⟨v,m,rfl,d⟩)))
 refine⟨rK k (by omega) (by rw[t];exact disjoint_union_left.mpr ⟨g,(eQ.mp d).1⟩),
   (many f hc).trans_le (aC (subset_inter a s)),?_⟩
 have r:D (H∪(P∪S)) {insert v U}=jN U v:=by
   rw[c8,aY,iu,t];ext z;have w:=@l z;have q: z∈jN U v->z∉aA H∪aA (P∪S):=λ h=>Q6 d h;simp only[ag,bF] at q ⊢;tauto
 rw[kept,aZ o,p,r,cI,jN,dV a,e6 f,e6 k,<-e,
   fZ]
 simp
def touched (b:Nat)(H Z:Mo n):=(eF b H).filter λ U=>0<hits H Z U
lemma tg (b:Nat)(H Z:Mo n):
 ((gY b H\exc b H Z).filter λ U=>0<hits H Z U)=touched b H Z:=by
 ext U;have m:¬Disjoint (aY H U) (D H Z)↔0<hits H Z U:=by
   rw[eM,<-cZ,rj];rfl
 simp only[touched,eF,exc,ac,ag,m];tauto
lemma A7 (b:Nat)(H Z:Mo n):
 uD b H Z=∑ U∈touched b H Z,hits H Z U*cI (aY H U):=by
 unfold uD dU touched;simp only[bv];rw[fE];apply aX rfl;intro U _;have e:(D H Z).filter (·∈aY H U)=aI U∩D H Z:=by
   rw[<-rj];ext;simp[nr]
 rw[<-bv,e,M3,aD];unfold hits
 split
 · rfl
 next h=>rw[fN h,gE,eL]
lemma ob (h:U∈eF b H):
 U∈(univ:aG n).powersetCard b∧cI (aY H U)<=2*cx b:=by
 obtain⟨i,j⟩:=P0 h;have a:=(P0 i).1;refine⟨a,?_⟩;have t:(aI U∩aA H).card<2:=jI λ s=>j (O7 ⟨i,s⟩);have z:=(bO (aI U) (aA H));rw[fS (O8 a).2];unfold aY cI pwr;rw[<-z,cr];have e:=fT (show(1:Real)<=2 by norm_num) (show(aI U∩aA H).card<=1 by omega)
 field_simp
 all_goals simpa using e
lemma A8 (a:bs n b x)(hc:3<=c)(e:c+1=b)(H P S:Mo n):
 let Z:=P∪S;let v:=a7 H Z (j6 (gY b H\exc b H Z))
 uD b H Z+(fans c H P S).card*(1/pwr c)<=
   e4 (H∪Z) (v.filter (c5 c H P S))-e4 H v+
   ∑ U∈(univ:aG n).powersetCard b,rI b Z Z U:=by
 intro Z v;let T:=touched b H Z;have sub:T⊆(univ:aG n).powersetCard b:=λ _ i=>(ob (O6 i).1).1;have m:fans c H P S⊆T:=by
   intro U h;obtain⟨i,l,_⟩:=pR h hc e;exact O7 ⟨i,by unfold Z;omega⟩
 have f:(fans c H P S).card*(1/pwr c)=∑ U∈T,if U∈fans c H P S then 1/pwr c else 0:=by
   rw[<-bv,eH,T8 m,M3,aD]
 unfold v;rw[KZ,tg,A7,f];refine aM ?_ (N1 M9
   (ao sub (λ U _ _=>xq ..) (f:=rI b Z Z)))
 rw[<-aH,<-aH];apply aE;intro U h;obtain⟨i,l⟩:=O6 h;obtain⟨j,w⟩:=ob i;by_cases u:hits H Z U<=1
 · have y:U∉fans c H P S:=λ z=>not_lt_of_ge u (pR z hc e).2.1
   rw[bA y,ow u];linarith only[xq Z Z b U]
 have y:2<=(aI U∩aA Z).card:=aM (show 2<=hits H Z U by omega)
    (aC (eR (Subset.refl _) aO))
 have g:(if U∈fans c H P S then 1/pwr c else 0)<=kept c H P S U:=by
   split
   next y=>exact(pR y hc e).2.2.ge
   exact tf ..
 have l':(hits H Z U:Real)<=aV n^2:=by
   refine(P3 (aC aN)).trans ?_;rw[e6 (O8 j).2];exact d6 a.small.2.1
 have p:1<=aV n^2:=fW (by linarith[a.small.2.2.2])
 have h':bad Z Z U:=⟨by omega,y⟩
 rw[rI,aZ h'];linarith only[g,bk (show(hits H Z U:Real)+1<=2*aV n^2 by linarith) w
    (show 0<=cI (aY H U) by unfold cI pwr;positivity) (by positivity)]
lemma wD {Y X:Mo n}(h:Y⊆X)(f:aG n->Real):
 (∑ U∈Y,f U)=∑ U∈X,if U∈Y then f U else 0:=by
 rw[<-bv,eH,T8 h]
lemma uO (c:Nat):cx c=1/pwr (c.choose 2):=by
 rw[cx,d,kz (by norm_num),fH,eZ,pwr]
lemma uP (c:Nat)(H:Mo n)(R:aG n):
 e5 c H R=((O5 c H R).card:Real)*cx c:=by rw[e5,uO,mul_one_div]
lemma xr (H Z:Mo n)(R:aG n)(c:Nat)(dp:0<d R.card):
 nu R.card c*d c/d R.card*nX H Z R=
   ∑ U∈R.powersetCard c,(hits H Z U:Real)*cx c:=by
 have w:=oG (D H Z) R c dp;simp only[hit,Ma,aP] at w;unfold hits nX;rw[<-M5,w,cU (D H Z)];unfold nu cx;ring
lemma H8 (g:0<hits H Z U)(h:¬Disjoint (aI U) (aA H)):
 2<=(aI U∩aA (H∪Z)).card:=by
 obtain⟨e,k,l⟩:=S5 h;obtain⟨f,i⟩:=P8 g;obtain⟨j,a⟩:=Q2 i;obtain⟨v,w⟩:=P0 a;have t:e≠f:=by grind
 rw[<-kZ t,iu];exact aC (iH (Q3 ⟨k,dG _ l⟩)
   (S6 (Q3 ⟨j,cF _ v⟩)))
lemma A9 (a:bs n b x)(hc:3<=c)(bc:c<=b)(H P S:Mo n)
 (dp:0<d R.card):
 let Z:=P∪S
 e5 c H R+nu R.card c*d c/d R.card*nX H Z R+
   ((pool c H P S).filter (·⊆R)).card<=
 (∑ U∈O5 c H R,kept c H P S U)+∑ U∈R.powersetCard c,rI c Z (H∪Z) U:=by
 intro Z;have h:O5 c H R⊆R.powersetCard c:=aJ ..;have l:(pool c H P S).filter (·⊆R)⊆R.powersetCard c:=by
   intro U i;obtain⟨j,m⟩:=O6 i;exact O9 ⟨m,(poolInfo j).1⟩
 have e (X:Mo n) (g:X⊆R.powersetCard c) (u:Real):
    (X.card:Real)*u=∑ U∈R.powersetCard c,if U∈X then u else 0:=by
   rw[<-wD g,M3,aD]
 have f:=e _ l 1;rw[N5] at f;rw[uP,e _ h,xr H Z R c dp,f,wD h,<-aH,<-aH,
     <-aH]
 refine aE λ U j=>?_;have u:=(O8 j);have v:0<=cx c:=(cE _).le;have m:(if U∈(pool c H P S).filter (·⊆R) then (1:Real) else 0)<=
     if U∈O5 c H R then kept c H P S U else 0:=by
   split
   next y=>
     have t:=(O6 y).1;rw[aZ (show U∈O5 c H R from O7 ⟨j,(poolInfo t).2.1⟩),(topHit t hc).2]
   split;exact tf ..;exact M9
 by_cases z:bad Z (H∪Z) U
 · rw[rI,aZ z]
   have t:(hits H Z U:Real)<=aV n^2:=by
     refine(P3 (aC aN)).trans ?_;rw[e6 u.2];exact d6 ((P3 bc).trans a.small.2.1)
   have k:1<=aV n^2:=fW (by linarith[a.small.2.2.2])
   have y:(if U∈O5 c H R then cx c else 0)<=cx c:=by split;exact M9;exact v
   linarith only[m,y,aW (show 1+(hits H Z U:Real)<=4*aV n^2 by linarith) v]
 have t:hits H Z U<=1:=by
   by_contra! o;exact z ⟨aM (show 1<=hits H Z U by omega) (aC
     (eR (Subset.refl _) aO)),aM o (aC
     (eR (Subset.refl _) (show D H Z⊆aA (H∪Z) by
       rw[iu];exact aO.trans gP)))⟩
 have s:U∉(pool c H P S).filter (·⊆R):=λ w=>not_lt_of_ge t
    (topHit (O6 w).1 hc).1
 rw[bA s,rI,bA z];by_cases d:Disjoint (aI U) (aA H)
 · have y:U∈O5 c H R:=O7 ⟨j,d⟩
   rw[aZ y,aZ y,ow t,aY,cj d,<-fS u.2];exact gN (by ring)
 have r:U∉O5 c H R:=λ w=>d (O6 w).2;have g:hits H Z U=0:=fN λ j=>z
   ⟨aM j (aC (eR (Subset.refl _) aO)),H8 j d⟩
 rw[bA r,bA r,g];simp
def oU (c:Nat)(H P S:Mo n)(R:aG n)(q:Real):=
 e4 (H∪(P∪S)) ((i5 (O5 c H R) (λ _=> -q)).filter (c5 c H P S))
set_option maxHeartbeats 2000000 in
lemma H9 (a:bs n b x)(hc:3<=c)(bc:c<=b)(qp:0<=q)(dp:0<d R.card)
 (ap:iU b H P) (as':iU b H S) (dp':ev P) (ds:ev S)
 (z:ey c P R+ey c S R<=2*n):
 let Z:=P∪S;let V:=nu R.card c;let G:=q*V*d c/d R.card
 q*e5 c H R+G*nX H Z R+q*(ey c P R+ey c S R)-q^2*V/2<=
 oU c H P S R q+q*(∑ U∈R.powersetCard c,rI c Z (H∪Z) U)+
 2*q*(bE n (55/100)+dS P S)+q/2*(G*nX H Z R)+q^2*n:=by
 intro Z V G;let L:=∑ U∈O5 c H R,kept c H P S U;have p:0<=L:=M6 λ _ _=>tf ..;have o:e5 c H R<=V:=by
   rw[uP];have l:=(aC (show O5 c H R⊆R.powersetCard c from aJ ..));rw[aP] at l;exact aW (P3 l) (cE c).le
 have t:oU c H P S R q=(1-exp (-q))*L:=by
   rw[oU,KY];simp only[eO (neg_nonpos.mpr qp),L,M4]
 have e:=A9 a hc bc H P S dp;have m:=uN ap as' dp' ds hc R;have y:=rJ qp;have l:0<=1-exp (-q):=sub_nonneg.mpr (jH.mpr (neg_nonpos.mpr qp));let T:=e5 c H R+V*d c/d R.card*nX H Z R+(ey c P R+ey c S R);let E:=(∑ U∈R.powersetCard c,rI c Z (H∪Z) U)+2*(bE n (55/100)+dS P S);have ep:0<=E:=dX (M6 λ _ _=>xq ..)
    (by unfold bE dS;positivity)
 have tp:0<=T:=by unfold T e5 pwr V nu d nX ey num;positivity
 have r:T<=L+E:=by unfold T L E V Z;linarith only[e,m]
 have w:=(bk y.1 r tp l).trans
   (show(1-exp (-q))*(L+E)<= oU c H P S R q+q*E by
     rw[eV,t];exact N1 M9 (aW y.2 ep))
 unfold T E at w;unfold G;simp only[es _ (d R.card)] at w ⊢;linarith only[w,bj o (bH q),bj z (bH q)]
lemma tR (a:P∈dF R K c r)(hc:1<=c)(W:aG n):
 ey c P W<=r c:=by
 rw[<-oS a hc (bT _)];apply P3;apply aC;intro U i;simp only[ac] at i ⊢;exact⟨i.1,i.2.1,bT _⟩
lemma nU (h:e∈aY H univ):aY H e={e}:=by
 obtain⟨m,i⟩:=P0 h;have f:=(O8 m).2;ext p;rw[aY,ag,aI,ah,eg];constructor
 · intro a
   exact aL a.1.1 (by rw[a.1.2,f])
 rintro rfl;exact⟨⟨Subset.refl _,f⟩,i⟩
lemma uQ (H Z:Mo n)(e:aG n)(m:e∈aY H univ):
 (¬c6 H Z (ban e)↔e∈D H Z)∧p H {e}=1/2:=by
 rw[c6,c8,show(ban e).U=e from rfl,nU m,p,c8,nU m];simp[cI,pwr]
lemma yO (c:Nat)(H P S:Mo n)(t:aG n->Real):
 let Z:=P∪S;let v:=a7 H Z (i5 (aY H univ) t)
 e4 (H∪Z) (v.filter (c5 c H P S))-e4 H v=
 ∑ e∈D H Z,(1-exp (min (t e) 0))/2:=by
 intro Z v;have w (A:Mo n) (s:aG n->Bool):
    e4 A (v.filter λ i=>s i.U)=
     ∑ e∈D H Z,if s e then (1-exp (min (t e) 0))*p A {e} else 0
     :=by
   have j:D H Z⊆aY H univ:=dk (cR _) (Subset.refl _);rw[wD j,show v=a7 H Z (i5 (aY H univ) t) from rfl];unfold a7 i5;rw[jz,via];apply aX rfl;intro e i;have d:=(uQ H Z e i).1;simp only[Bool.and_eq_true,decide_eq_true_eq];simp only[c6,ban] at d ⊢;by_cases z:s e=true <;> simp[d,z]
 have l:=w H (λ _=>true);simp only[lh,if_true] at l;have z:=w (H∪Z) (λ e=>c5 c H P S (ban e));change e4 (H∪Z) (v.filter (c5 c H P S))=_ at z;rw[z,l,<-bC];apply aX rfl;intro e h;have i:=(dk (cR Z) (Subset.refl (aA H))) h;have y:aY H e={e}:=nU i;have g:hits H Z e=1:=by
   rw[hits,<-rj,y,inter_eq_left.mpr (S6 h),gj]
 have f:c5 c H P S (ban e)=true:=decide_eq_true (Or.inl g.le);rw[aZ f,(uQ H Z e i).2,p,n9,y,eE.mpr
    (S6 h)]
 simp[cI,pwr];ring
lemma B1 (H Z:Mo n)(R:aG n):
 nX H Z R=∑ e∈D H Z,if e∈aY H R then (1:Real) else 0:=by
 have y:(D H Z).filter (·∈aY H R)=D H Z∩aI R:=by
   ext;simp only[aY,D,ag,ac,aR];tauto
 rw[<-bv,y,M3,aD,N5];rfl
lemma J8 {F G:Real}(l:G<=F)(gp:0<=G)(c:Nat)(H P S:Mo n)(R W:aG n):
 let Z:=P∪S;let t:=λ e=>2*(G-F)*((if e∈aY H R then 1 else 0)+(if e∈aY H W then 1 else 0));let v:=a7 H Z (i5 (aY H univ) t)
 (F-G)*(nX H Z R+nX H Z W)<=
 e4 (H∪Z) (v.filter (c5 c H P S))-e4 H v+(D H Z).card*(4*F^2):=by
 intro Z t v;unfold v;rw[yO,B1,B1,<-aH,M4,<-aD,<-M3,
     <-aH]
 apply aE;intro e _;have a:0<= -t e∧ -t e<=4*F:=by unfold t;split_ifs <;> constructor <;> linarith
 have y:=(rJ a.1).1;rw[neg_neg] at y;rw[eO (show t e<=0 by linarith)]
 have z:=kI a.1 a.2 2;unfold t at *;linarith only[z,y]
def loss (n:Nat)(I:Real):=1/2000+I*rate n/16
lemma m7 (n:Nat):(n:Real)=aV n^1000:=by rw[cW];norm_num[bE]
set_option maxRecDepth 24576 in
lemma charge (a:bs n b x){y:Real}(u:0<=y)(v:y*aV n^800<=1)(I:Real)(ip:0<=I):
 2*y*(bE n (55/100)+I)<=1/10000+I*rate n/16:=by
 let T:=aV n;have p:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have e:bE n (55/100)=T^550:=by unfold T;rw[cW];norm_num
 change y*T^800<=1 at v;have l:2*y*T^550<=1/10000:=by
   linarith only[bj (a8 p (by decide:550<551)) u,
     bj (a8 p (by decide:551<800)) u,v,show 0<=y*T^550 by positivity]
 have h:2*y<=rate n/16:=by
   apply eG _ (jE tp 450);have m:rate n*T^450=1:=(oA a).2.1;linarith only[m,bj (a8 p (by decide:450<800)) u,v,show 0<=y*T^450 by positivity]
 rw[e];linarith only[l,bj h ip]
lemma tS (a:bs n b x){z y:Real}(h:z*n^2<=y)(u:y<=aV n^1600):
 z<=1/10000:=by
 have p:=a.small.2.2.2;apply eG _ (jE (show(0:Real)<n by linarith[(bw a).1]) 2)
 refine aM h (u.trans ?_);rw[m7 n,<-lC];linarith only[a8 p (by decide:1600<1601),a8 p (by decide:1601<2000),
   show 0<=aV n^1600 by positivity]
lemma It (a:bs n b x)(hc:3<=b-1)(ap:iU b H P)(as':iU b H S)
 (h:P∈dF R K (b-1) r) (j:S∈dF W K (b-1) r)
 (d:Gd (H∪(P∪S)) (aV n^515)) (m:(r (b-1):Real)<=n):
 2*(r (b-1):Real)*n/pwr (b-1)<=(fans (b-1) H P S).card*(1/pwr (b-1))+
 loss n (dS P S):=by
 let T:=aV n;let c:=b-1;have p:1000<=T:=a.small.2.2.2;have tp:0<=T:=by linarith
 have cn:(c:Real)<=T:=(P3 (cJ ..)).trans a.small.2.1;have np:(0:Real)<n:=by linarith[(bw a).1]
 have pp:0<pwr c:=by unfold pwr;positivity
 have t:(n:Real)/pwr c*T^800<=1:=by
   rw[du,bW pp,N2];apply gs _ (show 0<2*T^2 by have :0<T:=(by linarith);positivity)
   refine aM ?_ (bw a).2.2.2.2.2.1;have o:(n:Real)=T^1000:=m7 n;rw[o];linarith only[a8 p (by decide:1802<2000),show 0<=T^1802 by positivity]
 have y:2*n*(c*(1+T^515))*(1/pwr c)<=1/10000:=by
   have e:(c:Real)*(1+T^515)<=T^517:=by
     apply aM (aW cn (by positivity))
     linarith only[a8 p (by decide:516<517),
       fT (show 1<=T by linarith) (by decide:1<=516),show 0<=T^516 by positivity]
   have k:0<=(n:Real)/pwr c:=by positivity
   rw[show 2*n*(c*(1+T^515))*(1/pwr c)=2*((n:Real)/pwr c)*(c*(1+T^515)) by ring]
   linarith only[bj e k,bj (a8 p (by decide:517<518)) k,
     bj (a8 p (by decide:518<800)) k,t,show 0<=(n:Real)/pwr c*T^517 by positivity]
 have w:=uN ap as' (h7 h).1 (h7 j).1 hc univ;rw[oS h (by omega) (bT _),oS j (by omega) (bT _),
   filter_true_of_mem (λ _ _=>bT _)] at w
 have l:=fanSize d (h7 h).1 (h7 j).1 hc;have z:((pool c H P S).card:Real)<=2*n:=by
   have u:=(dK (sj c H P S) (sj c H S P)).trans
    (kD (aC (show sj c H P S⊆P.filter (·.card=c)
        from λ _ i=>O7 ⟨(O6 i).1,(O6 i).2.1⟩))
     (aC (show sj c H S P⊆S.filter (·.card=c)
        from λ _ i=>O7 ⟨(O6 i).1,(O6 i).2.1⟩)))
   rw[vx h (by omega),vx j (by omega)] at u
   apply aM (P3 u);rw[dI];linarith only[m]
 have v:=charge a (by positivity) t (dS P S) (O4 _)
 have e:=aW z (show 0<=(c:Real)*(1+T^515) by positivity)
 have k:=N1 (aW w np.le) (N1 l e);unfold loss;simp only[c,T,es _ (pwr (b-1))] at k v y ⊢;linarith only[v,y,aW k (show 0<=(pwr (b-1))⁻¹ by positivity)]
lemma rL (a:bs n b x)(t:fQ b k (x-1) H M K r):
 0<=dD (b-1) r/d M∧dD (b-1) r/d M*n<=10*aV n:=by
 have np:(0:Real)<n:=by linarith[(bw a).1]
 have h:85*(n:Real)<=100*M:=by exact_mod_cast t.2.2.2.1.1
 have l:(n:Real)^2<=10*d M:=by rw[d,cG];nlinarith[(bw a).1]
 obtain⟨dp,p,_⟩:=xZ a t;have w:=(fR t.2.2.2.2.2.1 (by have:=(bw a).2.1;omega)).2.2.2
 have u:=w.trans (bk (P3 t.2.2.2.1.2.1)
   ((P3 (cJ ..)).trans a.small.2.1) (O4 _) np.le)
 refine⟨p,?_⟩;rw[du,bW dp];linarith only[aW u np.le,bj l (show 0<=aV n by linarith[a.small.2.2.2])]
set_option maxRecDepth 24576 in
lemma qScale (a:bs n b x)(hx:996/1000<x)(t:fQ b k (x-1) H M K r)
 (e:q=(r (b-1):Real)/nu M (b-1)∨q=0):
 0<=q∧q*nu M (b-1)<=n∧q*aV n^800<=1:=by
 obtain⟨P,hp⟩:=t.2.2.1;obtain⟨p,j,_⟩:=O6 hp;have g:(n:Real)^2<=aV n^200*nu M (b-1):=by
   apply denseNu a hx;have u:=(O6 (O6 p).1).2.2;rw[cC,dV (bT _),bB] at j;have l:(fz P).card<=n:=by simpa using gA (fz P)
   rw[<-j,gX l];linarith only[u]
 have w:=((fR t.2.2.2.2.2.1
     (by have:=(bw a).2.1;omega)).1.trans (P3 t.2.2.2.1.2.1))
 have y:0<=q∧q*nu M (b-1)<=n:=by
   rcases e with rfl|rfl
   · refine⟨by unfold nu;positivity,?_⟩
     by_cases h:nu M (b-1)=0
     · simp[h]
     rw[bI _ h];exact w
   simp
 refine⟨y.1,y.2,?_⟩;have np:(0:Real)<n:=by linarith[(bw a).1]
 apply eG _ np;have tp:0<aV n:=by linarith[a.small.2.2.2]
 have m:aV n^800*n= (n:Real)^2/aV n^200:=by
   rw[eq_div_iff (by positivity),ik,<-cr,<-m7,sq]
 rw[aT,m,N2];exact(bj ((bW (by positivity:0<aV n^200)).mpr (by rwa[cY])) y.1).trans y.2
lemma I0 (a:bs n b x){F:Real}(p:0<=F)(l:F*n<=10*aV n)
 (h:((aA Z).card:Real)<=2*n*aV n) (H:Mo n):
 ((D H Z).card:Real)*(4*F^2)<=1/10000:=by
 have z:((D H Z).card:Real)<=2*n*aV n:=(P3 (aC aO)).trans h;have k:=aW z (show 0<=4*F^2 by positivity)
 have e:=kI (show 0<=F*n by positivity) l 2
 have w:((D H Z).card:Real)*(4*F^2)*n^2<=800*aV n^3*n:=by
   linarith only[aW k (show 0<=(n:Real)^2 by positivity),
     aW e (show 0<=8*(n:Real)*aV n by unfold aV bE;positivity)]
 apply tS a w;rw[m7 n];linarith only[a8 a.small.2.2.2 (by decide:1003<1600),show 0<=aV n^1003 by unfold aV bE;positivity]
lemma B2 (a:bs n b x)(hd:(n:Real)^2<=10*d n)
 (h:((aA Z).card:Real)<=2*n*aV n) (g:Gd Z (aV n^2)):
 (∑ U∈(univ:aG n).powersetCard b,rI b Z Z U)<=1/10000:=by
 have w:=wC (R:=univ) a (by rwa[bB]) (by rw[bB];omega)
     h g (by positivity) (by have:=(bw a).2.1;omega) M9
 rw[bB] at w;have tp:0<=aV n:=by linarith[a.small.2.2.2]
 have t:nu n b<=aV n^1510:=by
   rw[a.mean,cW];apply jv (by linarith[(bw a).1]);push_cast;linarith[a.hi]
 apply tS a w;apply aM (aW (aW t (by positivity)) (by positivity))
 rw[<-cr,<-cr];exact fT (by linarith[a.small.2.2.2]) (by decide)
set_option maxHeartbeats 2000000 in
lemma B3 (a:bs n b x)(hc:1<=c)(bc:c<=b)(qp:0<=q)
 (qm:q*nu R.card c<=n) (qs:q*aV n^800<=1)
 (h:((aA Z).card:Real)<=2*n*aV n) (g:Gd (H∪Z) (aV n^515))
 (hd:(n:Real)^2<=10*d R.card) (hr:85*n<=100*R.card)
 {G:Real} (gp:0<=G) (l:G*n<=10*aV n) (I:Real) (ip:0<=I):
 q*(∑ U∈R.powersetCard c,rI c Z (H∪Z) U)+
 2*q*(bE n (55/100)+I)+q/2*(G*nX H Z R)+q^2*n<=loss n I:=by
 let T:=aV n;have p:1000<=T:=a.small.2.2.2;have tp:0<=T:=by linarith
 have w:=bj (wC a hd hr h g (by positivity) hc bc) qp
 rw[<-aT] at w;have u:=tS a w (by
   rw[<-aT,<-aT];apply aM (aW (aW qm (by positivity)) (by positivity))
   rw[m7 n,<-cr,<-cr];exact fT (by linarith[a.small.2.2.2]) (by decide))
 have z:nX H Z R<=2*n*T:=(P3 (aC
    (show D H Z∩aI R⊆aA Z from aN.trans aO))).trans h
 have y:G*nX H Z R<=20*T^2:=by linarith only[bj z gp,aW l tp]
 have m:q*n<=T^200:=by
   rw[m7 n,show(1000:Nat)=800+200 by decide,cr,<-aT]
   exact(aW qs (by positivity)).trans_eq (N2 _)
 have e:=charge a qp qs I ip;have j:10*T^2+T^200<=T^201:=by
   linarith only[a8 p (by decide:200<201),fT (show 1<=T by linarith)
     (by decide:2<=200),show 0<=T^2 by positivity]
 unfold loss;change q*T^800<=1 at qs;linarith only[u,e,bj y qp,bj m qp,bj j qp,bj (a8 p (by decide:201<202)) qp,
   bj (a8 p (by decide:202<800)) qp,qs,show 0<=q*T^201 by positivity]
lemma pF (a:bs n b x)(t:fQ b k (x-1) H M K r)
 (hf:(dE b H).Nonempty) (h:P∈dF R K (b-1) r) (j:S∈dF W K (b-1) r):
 let Z:=P∪S;let T:=aV n
 ((aA Z).card:Real)<=2*n*T∧Gd Z (T^2)∧Gd (H∪Z) (T^515)∧(n:Real)^2<=10*d n:=by
 intro Z T;have p:1000<=T:=a.small.2.2.2;have y:((b-1:Nat):Real)<=T:=(P3 (cJ ..)).trans a.small.2.1;have u:=(fR t.2.2.2.2.2.1 (by have:=(bw a).2.1;omega)).2.2.2
 have w:=u.trans (bk (P3 t.2.2.2.1.2.1) y (O4 _) (O4 _));have d:Gd Z (T^2):=by
   intro v;have l:=(wB (x2 h) (x2 j)) v;exact l.trans (by nlinarith)
 obtain⟨l,_,_,_,e⟩:=i6 a t.1.1 (R:=univ) (by rw[bB];omega) hf
 rw[bB] at e;refine⟨?_,d,?_,e⟩
 · rw[show aA Z=aA P∪aA S from iu ..]
   apply aM (P3 (dK ..));rw[dI,p9 h,p9 j];linarith only[w]
 intro v;apply((wB l.deg d) v).trans;change T^514+T^2<=T^515;linarith only[a8 p (by decide:514<515),fT (show 1<=T by linarith)
   (by decide:2<=514),bH T]
set_option maxHeartbeats 2500000 in
lemma mass_holds (a:bs n b x)(hx:996/1000<x)(hf:(dE b H).Nonempty)
 (t:fQ b k (x-1) H M K r) (i u:gS n)
 (mi:i∈(dA b k (x-1) H M K r).C) (mu:u∈(dA b k (x-1) H M K r).C)
 (eq:q=(r (b-1):Real)/nu M (b-1)∨q=0):
 let c:=b-1;let m:=(r c:Real);let V:=nu M c;let N:=d M;let F:=dD c r/N;let h:=2*(q*V*d c-dD c r)/N;let U:=pw (c7 b H q 1 i) (c7 b H q 1 u);let R:=cC i.1;let W:=cC u.1;let P:=i.2;let S:=u.2;let Z:=P∪S;let v:=a7 H Z (b9 b H Z (λ e=>h*U.w e))
 uD b H Z+2*m*n/pwr c+q*(e5 c H R+e5 c H W)+
   F*(nX H Z R+nX H Z W)+q*(2*m+ey c P W+ey c S R)-q^2*V
   <=e4 (H∪Z) ((U.ts++v).filter (c5 c H P S))-e4 H v+slack P S:=by
 intro c m V N F h U R W P S Z v;have ok (i:gS n) (w:i∈(dA b k (x-1) H M K r).C):
     (cC i.1).card=M∧i.2∈dF (cC i.1) K c r∧iU b H i.2:=
   ⟨(O6 (O6 w).2.1).2.1,(O6 w).2.2⟩
 obtain⟨er,j,ap⟩:=ok i mi;obtain⟨ew,l,as'⟩:=ok u mu;change R.card=M at er;change W.card=M at ew;have hb:4<=b:=by
   exact_mod_cast (show(4:Real)<=b by linarith[(dN a.big).1,a.bL.1])
 have hc:3<=c:=by unfold c;omega
 have ce:c+1=b:=by unfold c;omega
 have hl:1<=c:=by omega
 have m':m<=n:=(fR t.2.2.2.2.2.1 hl).1.trans (P3 t.2.2.2.1.2.1);obtain⟨z,g,d',nn⟩:=pF a t hf j l;obtain⟨qp,qm,qs⟩:=qScale a hx t eq;obtain⟨fp,fl⟩:=rL a t;have dp:0<N:=(xZ a t).1;let G:=q*V*d c/N;have hp:h<=0:=(oF hl r (by unfold nu;positivity) eq M).1
 have gp:0<=G:=by unfold G V nu d;positivity
 have eh:h=2*(G-F):=by unfold h G F;ring
 have gf:G<=F:=by linarith only[hp,eh]
 have gl:G*n<=10*aV n:=(aW gf (O4 _)).trans fl;have aux (X:aG n) (e:X.card=M):
   q*e5 c H X+G*nX H Z X+q*(ey c P X+ey c S X)-q^2*V/2<=
   oU c H P S X q+loss n (dS P S):=by
   have km:ey c P X+ey c S X<=2*n:=by
     rw[lE];exact N1 ((tR j hl X).trans m') ((tR l hl X).trans m')
   have y:=H9 a hc (by omega) qp (R:=X) (by rw[e];exact dp) ap as'
     (h7 j).1 (h7 l).1 km
   have v':85*n<=100*X.card:=by rw[e];exact t.2.2.2.1.1
   have y':(n:Real)^2<=10*d X.card:=(i6 a t.1.1 v' hf).2.2.2.2;have w:=B3 a hl (by omega) qp (R:=X) (by rw[e];exact qm) qs z d' y' v'
      gp gl (dS P S) (O4 _)
   rw[e] at y;dsimp only[G,V,N,P,S,Z] at y w ⊢;linarith only[y,w]
 have o:=aux R er;have u':=aux W ew;rw[oS j hl (Subset.refl _)] at o;rw[oS l hl (Subset.refl _)] at u';have s:=It a hc ap as' j l d' m';have w:=A8 a hc ce H P S;have w':=B2 a nn z g;have y:=J8 gf gp c H P S R W;have y':=I0 a fp fl z H;have ip:0<=dS P S:=O4 _;have f:3*loss n (dS P S)+2*(1/10000)<= slack P S:=by
   unfold slack loss;linarith only[ak ip (oA a).1]
 rw[show v=a7 H Z (i5 (aY H univ) (λ e=>h*U.w e))++
    a7 H Z (j6 (gY b H\exc b H Z)) by simp only[v,a7,b9,dB]]
 rw[eh];simp only[U,pw,c7,N2,dB,oT];dsimp only[oU,c,m,V,N,F,R,W,P,S,Z] at o u' s w w' y y' f ⊢;linarith only[o,u',s,w,w',y,y',f]
def through (R e:aG n)(t:Nat):=(R.powersetCard t).filter λ U=>e⊆U
def nV (A:Mo n)(R e:aG n)(t:Nat):=
 (through R e t).filter λ U=>Disjoint (aI U) (aA A)
lemma pH (h:e∈aI R)(l:2<=t)(r:t<=R.card):
 ((through R e t).card:Real)*cx t=bS R.card t:=by
 obtain⟨s,k⟩:=O8 h;rw[through,i9 s (by omega),k,bS,nu,d,d]
 apply(eq_div_iff (P7 (fF (l.trans r)):(0:Real)<R.card.choose 2).ne').mpr;have w:=bZ (Nat.cast (R:=Real)) (hZ (n:=R.card) l);push_cast at w;unfold cx d
 linear_combination -(2:Real)^(-(t.choose 2:Real))*w
set_option maxHeartbeats 2000000 in
lemma o4 (h:e∈aY A R)(l:3<=t)(r:2*t<=R.card)
 (g:Gd A B) (bp:0<=B) {δ:Real} (m:2*(t:Real)^2*B<=R.card*δ):
 bS R.card t<=(nV A R e t).card*cx t+bS R.card t*δ:=by
 have i:=(P0 h).1;obtain⟨s,k⟩:=O8 i;let C:=through R e;let E:=C t\nV A R e t;have a:E⊆(C (t-1)).biUnion λ V=>V.biUnion λ u=>(nbr A u).image λ v=>insert v V:=by
   intro U j;obtain⟨w,y⟩:=P0 j;obtain⟨o,z⟩:=O6 w;have d:¬Disjoint (aI U) (aA A):=λ v=>y (O7 ⟨w,v⟩);have f:e∈aY A univ:=P1
     ⟨bD (bT R) i,(P0 h).2⟩
   obtain⟨v,p,q,u,b,c⟩:=u7 e f U z (eM.mp d);exact Q9 ⟨U.erase v,O7 ⟨O9
     ⟨(fV ..).trans (O8 o).1,
      by rw[eB p,(O8 o).2]⟩,
      λ x j=>T5 ⟨by grind,z j⟩⟩,
     Q9 ⟨u,b,Q1 ⟨v,c,kv p⟩⟩⟩
 have y:(E.card:Real)<=((C t).card:Real)*δ:=by
   apply aM (P3 ((aC a).trans ek));rw[fu];refine aM (b:=∑ _∈C (t-1),(t:Real)*B) (aE ?_) ?_
   · intro V hV
     apply aM (P3 ek);rw[fu];refine aM (aE λ u (_:u∈V)=>(P3 iX).trans (g u)) ?_;rw[M3,aD,(O8 (O6 hV).1).2];exact aW (P3 (cJ ..)) bp
   rw[M3,aD];have u:(C (t-1)).card*R.card<=2*(C t).card*t:=by
     have o:=fX (R.card-2) (t-1-2);rw[show t-1-2+1=t-2 by omega] at o
     unfold C through;rw[i9 s (show e.card<=t-1 by omega),i9 s (by omega),k]
     calc
       _<=(R.card-2).choose (t-1-2)*(2*(R.card-2-(t-1-2))):=eI _ (by omega)
       _=2*(R.card-2).choose (t-2)*(t-2):=by rw[<-aT,cY _ 2,aT,<-o,<-aT]
       _<=_:=eI _ (by omega)
   have w:((C (t-1)).card:Real)*R.card<=2*(C t).card*t:=by exact_mod_cast u
   apply gs _ (show(0:Real)<R.card by exact_mod_cast (show 0<R.card by omega))
   linarith only[aW w (show 0<=(t:Real)*B by positivity),bj m (O4 (α:=Real) (C t).card)]
 have z:E.card+(nV A R e t).card=(C t).card:=
   card_sdiff_add_card_eq_card (aJ ..)
 have w:=bZ (Nat.cast (R:=Real)) z;rw[dI] at w;rw[<-pH i (by omega) (by omega)]
 change ((C t).card:Real)*_<=_+((C t).card:Real)*_*_;linarith only[aW y (cE t).le,aW w.le (cE t).le,aW w.ge (cE t).le]
lemma i7 (A:Mo n)(i:Test n)(e:aG n):0<=edge A i e:=by
 unfold edge;split;exact ak i.lo (pp ..).le;exact M9
lemma pS (A:Mo n)(v:Word n)(e:aG n):0<=load A v e:=by
 apply gW;intro x i;obtain⟨u,_,rfl⟩:=R0 i;exact i7 ..
lemma B4 (j:e∈D H Z)(v:Word n):load (H∪Z) v e=0:=by
 have w:e∈aA (H∪Z):=by rw[iu];exact cF _ (P0 j).1
 induction v with
 | nil=>simp[load,tot]
 | cons i v ih=>
   rw[load,cons,show edge (H∪Z) i e=0 by simp[edge,D,w],ir]
   exact ih
lemma xt (j:e∈D H Z)(hb:3<=b)(a:aG n->Real):
 let v:=a7 H Z (b9 b H Z a)
 ((nV H univ e b).card:Real)*cx b<=load H v e:=by
 let Y:=gY b H\exc b H Z;let f:=λ U:aG n=>if ¬c6 H Z (ban U) then edge H (ban U) e else 0;have h:nV H univ e b⊆Y:=by
   intro U i;obtain⟨r,d⟩:=O6 i;have o:=rK (O8 (O6 r).1).2 hb d;exact P1 ⟨(P0 o).1,
     λ h=>(P0 o).2 (O6 h).1⟩
 have y:(∑ U∈nV H univ e b,f U)=((nV H univ e b).card:Real)*cx b:=by
   rw[<-aD,<-M3];apply aX rfl;intro U i;obtain⟨r,d⟩:=O6 i;obtain⟨l,w⟩:=O6 r;have v:e∈D H {(ban U).U}:=by
     rw[c8];exact P1 ⟨O9 ⟨w,
        (O8 (cR Z (P0 j).1)).2⟩,
        (P0 j).2⟩
   have z:¬c6 H Z (ban U):=cD.mpr ⟨e,j,v⟩;rw[show f U=_ from aZ z,edge,aZ v,ban,p,c8,aY,cj d,
       fS (O8 l).2,N2]
 have u:load H (a7 H Z (j6 Y)) e=∑ U∈Y,f U:=by
   have w (g:aG n->Real):(Y.toList.map g).sum=∑ i∈Y,g i:=by
     rw[<-dL _ (nodup_toList _),toList_toFinset]
   rw[<-w];unfold load tot a7 j6
   generalize Y.toList=L
   induction L with
   | nil=>simp
   | cons i L ih=>by_cases h:c6 H Z (ban i) <;> simp[h,f] at ih ⊢ <;> exact ih
 intro v;rw[<-y];apply aM (ao h (f:=f)
   (λ U _ _=>by unfold f;split;exact i7 ..;exact M9))
 rw[<-u];have b':v=a7 H Z (i5 (aY H univ) a)++a7 H Z (j6 Y):=by
   simp only[v,b9,a7,dB,Y]
 rw[b',load,load,add];exact ej (pS ..)
def onD (A H Z:Mo n)(u t:Word n):=
 ∑ e∈D H Z,load A t e*(load A u e+load A t e/2)
lemma wE (A H Z:Mo n)(u v:Word n):
 pB A u v=onD A H Z u v+
 ∑ e∈aI univ\D H Z,load A v e*(load A u e+load A v e/2):=by
 unfold pB onD;rw[kV,io (show D H Z⊆aI univ from aO.trans (cR Z))]
set_option maxHeartbeats 2400000 in
lemma I1 (a:bs n b x)(hf:(dE b H).Nonempty)
 (t:fQ b k (x-1) H M K r) (h:P∈dF R K (b-1) r)
 (j:S∈dF W K (b-1) r) (f:aG n->Real) (u w:Word n):
 let Z:=P∪S;let v:=a7 H Z (b9 b H Z f)
 onD (H∪Z) H Z u w-onD H H Z u v<=0-(D H Z).card*bS n b^2/2+1/10000:=by
 intro Z v;let T:=aV n;let δ:=T^540/(n:Real);have p:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have np:(0:Real)<n:=by linarith[(bw a).1]
 obtain⟨l,m,o,_,_⟩:=i6 a t.1.1 (R:=univ) (by rw[bB];omega) hf
 have hb:3<=b:=by
   exact_mod_cast (show(3:Real)<=b by linarith[(dN a.big).1,a.bL.1])
 have bn:1000*b<=n:=by exact_mod_cast (bw a).2.2.1
 have th:0<=bS n b:=by unfold bS nu d;positivity
 have dp:0<=δ:=l.dp';have e (z) (i:z∈D H Z):
    bS n b^2/2-δ^3<=load H v z*(load H u z+load H v z/2):=by
   have e':z∈aY H univ:=(dk (cR Z) (Subset.refl _)) i;have y:=o4 e' hb (by rw[bB];omega) l.deg l.dp (δ:=δ)
     (by rw[bB];exact o)
   rw[bB] at y;have g:bS n b-load H v z<=bS n b*δ:=by linarith only[y,xt i hb f]
   have b':=aW (kI th m 2) dp;linarith only[aW g th,b',bH (bS n b-load H v z),
      ak (pS H v z) (pS H u z)]
 have q:onD (H∪Z) H Z u w=0:=gF λ z i=>by rw[B4 i,eL]
 have k:(D H Z).card*δ^3<=(1:Real)/10000:=by
   have z:((D H Z).card:Real)<=2*n*T:=(P3 (aC aO)).trans
     (pF a t hf h j).1
   apply aM (aW z (by positivity))
   unfold δ;rw[mA,<-hJ,bW (by positivity)]
   rw[show(n:Real)=T^1000 from m7 n];linarith only[a8 p (by decide:2621<2622),a8 p (by decide:2622<3000),
     show 0<=T^2621 by positivity]
 have y:=aE e;rw[M3,aD] at y;rw[q,onD];linarith only[k,y]
def l7 (H:Mo n)(R e:aG n)(b:Nat):=
 ((nV H R e b).card:Real)*cx b
def oB (b:Nat)(H:Mo n)(R:aG n)(q:Real):=
 ∑ e∈aY H R,q*l7 H R e (b-1)*l7 H univ e b
lemma K0 (a:bs n b x)(y:x-1<=46/100):bS n b*n<=aV n^465:=by
 let T:=aV n;have p:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have h:nu n b<=T^1460:=by
   unfold T;rw[a.mean,cW];apply jv (by linarith[(bw a).1]);push_cast;linarith
 have l:(n:Real)^2<=10*d n:=by rw[d,cG];nlinarith[(bw a).1]
 have dp:0<d n:=by nlinarith[(bw a).1]
 have g:=bk h (d6 a.small.2.1) (O4 _) (by positivity)
 rw[bS,du,bW dp];have z:(n:Real)=T^1000:=m7 n;have e:=bj l (show 0<=T^465 by positivity)
 have r:=aW g (O4 n);rw[z] at e r ⊢;change nu n b*d b*T^1000<=T^465*d n;change nu n b*d b*T^1000<=T^1460*T^2*T^1000 at r;linarith only[r,e,a8 p (by decide:2462<2465),show 0<=T^2462 by positivity]
lemma rM (a:bs n b x)(h:e∈aY H R)
 (hr:85*n<=100*R.card) (hc:3<=c) (bc:c<=b) (g:Gd H (aV n^514)):
 bS R.card c*(1-aV n^520/n)<=l7 H R e c:=by
 let T:=aV n;have p:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have bn:1000*b<=n:=by exact_mod_cast (bw a).2.2.1
 have np:(0:Real)<n:=by linarith[(bw a).1]
 have y:85*(n:Real)<=100*R.card:=by exact_mod_cast hr
 have z:2*(c:Real)^2*T^514<=R.card*(T^520/n):=by
   have m:(c:Real)<=T:=(P3 bc).trans a.small.2.1;apply aM (b:=2*T^2*T^514) (by gcongr)
   have u:(n:Real)*(T^520/n)=T^520:=gZ _ np.ne';linarith only[aW y (show 0<=T^520/n by positivity),u,a8 p (by decide:516<520),
     show 0<=T^516 by positivity]
 have w:=o4 h hc (by omega) g (by positivity) z
 dsimp only[l7,T] at w ⊢;linarith only[w]
set_option maxHeartbeats 2800000 in
lemma yP (a:bs n b x)(hf:(dE b H).Nonempty)
 (t:fQ b k (x-1) H M K r) (e:R.card=M):
 let c:=b-1;let q:=if x-1<=46/100 then (r c:Real)/nu M c else 0;let G:=q*nu M c*d c/d M
 G*bS n b*d M<=oB b H R q+1/10000:=by
 intro c q G;by_cases y:x-1<=46/100
 swap
 · simp[G,q,y,oB]
 let T:=aV n;let δ:=T^520/(n:Real);have p:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have np:(0:Real)<n:=by linarith[(bw a).1]
 have hr:85*n<=100*R.card:=by rw[e];exact t.2.2.2.1.1
 obtain⟨l,_,_,m,_⟩:=i6 a t.1.1 hr hf;have hc:3<=c:=by
   have k:4<=b:=by exact_mod_cast (show(4:Real)<=b by linarith[(dN a.big).1,a.bL.1])
   unfold c;omega
 have bc:c<=b:=cJ ..;have qp:0<=q:=by unfold q;rw[aZ y];unfold nu;positivity
 have gp:0<=G:=by unfold G nu d;positivity
 have th:0<=bS n b:=by unfold bS nu d;positivity
 have dp:0<=δ:=by unfold δ;positivity
 have s:0<=1-δ:=sub_nonneg.mpr ((bW np).mpr (by
   rw[N2,m7 n];exact fT (by linarith) (by decide)))
 let X:=G*bS n b;have xp:0<=X:=ak gp th;have u:X*(1-δ)^2*(aY H R).card<=oB b H R q:=by
   rw[cY,<-aD,<-M3];apply aE;intro z i;have w:=(rM a i hr hc bc l.deg);have v:=rM (R:=univ) (H:=H) (e:=z) a
     ((dk (bD (bT R)) (Subset.refl _)) i)
     (by rw[bB];omega) (show 3<=b by omega) M9 l.deg
   rw[bB] at v;rw[e] at w;have k:=bk (bj w qp) v (ak th s)
      (show 0<=q*l7 H R z c by unfold l7 cx;positivity)
   refine aM (gN ?_) k;unfold X G δ T bS;ring
 have z:((aY H R).card:Real)+hit H R=d M:=by
   unfold aY hit;rw[<-dI,bO,e6 e];rfl
 have k:(d M)<=(n:Real)^2:=d6 (P3 t.2.2.2.1.2.1);have o:δ*(aY H R).card<=T^1520:=by
   have g:((aY H R).card:Real)<=(n:Real)^2:=by linarith only[k,z,oY H R]
   refine(bj g dp).trans (gN ?_);unfold δ;rw[sq,<-aT,bI _ np.ne',show(n:Real)=T^1000 from m7 n,<-cr]
 have bnd:G*n<=10*T:=by
   have w:=(oF (by omega:1<=c) r (show 0<=nu M c by unfold nu;positivity)
     (show q=(r c:Real)/nu M c∨q=0 by left;exact aZ y) M).1
   have l':G<=dD c r/d M:=by unfold G;simp only[es] at w ⊢;linarith only[w]
   exact(aW l' np.le).trans (rL a t).2
 have g:3*T^1520*X<=1/10000:=by
   apply eG _ (jE np 2);have w:=bk bnd (K0 a y) (ak th np.le) (by positivity)
   change G*n*(bS n b*n)<=10*T*T^465 at w;unfold X;have k':(n:Real)^2=T^2000:=by rw[show(n:Real)=T^1000 from m7 n,<-lC]
   linarith only[k',bj w (show 0<=3*T^1520 by positivity),
     a8 p (by decide:1986<1987),a8 p (by decide:1987<2000),
     show 0<=T^1986 by positivity]
 change X*d M<=_;have m':hit H R<=T^1520:=m.trans (fT (by linarith) (by decide))
 linarith only[u,bj z.le xp,bj z.ge xp,bj m' xp,bj o xp,g,
   ak (ak xp (bH δ)) (O4 (aY H R).card)]
end
end OMA.S_erdos_1156.PlantCalc.Avoid.Duo
namespace OMA.S_erdos_1156.PlantCalc.Avoid.Duo
open Real Finset Filter Classical
noncomputable section
variable {n b c k M K t:Nat}{H P S Z A:Mo n}{R W U V e:aG n}{r:fB}{x q B:Real}
lemma B5 (A:Mo n)(u v:Word n)(e:aG n):
 load A (u++v) e=load A u e+load A v e:=add ..
lemma o5 (Y:Mo n)(f:aG n->Test n)(s:Test n->Bool)(g:Test n->Real):
 tot ((Y.toList.map f).filter s) g=∑ U∈Y,if s (f U) then g (f U) else 0:=by
 unfold tot;have w (g:aG n->Real):(Y.toList.map g).sum=∑ i∈Y,g i:=by
   rw[<-dL _ (nodup_toList _),toList_toFinset]
 rw[<-w]
 generalize Y.toList=l
 induction l with
 | nil=>simp
 | cons i l ih=>cases h:s (f i) <;> simp[h,ih]
lemma K1 (b:Nat)(H Z:Mo n)(e:aG n):
 load H (a7 H Z (j6 (gY b H\exc b H Z))) e=
 ∑ U∈touched b H Z,edge H (ban U) e:=by
 rw[load,a7,j6,o5,<-tg,bv];simp only[decide_eq_true_eq,hot,ban]
lemma K2 (b c:Nat)(H P S:Mo n)(e:aG n):
 let Z:=P∪S
 load (H∪Z) ((a7 H Z (j6 (gY b H\exc b H Z))).filter (c5 c H P S)) e=
 ∑ U∈touched b H Z,if e∈D (H∪Z) {U} then kept c H P S U else 0:=by
 intro Z;rw[load,a7,j6,jz,o5,<-tg,bv];refine aX rfl λ U _=>?_;simp only[Bool.and_eq_true,decide_eq_true_eq,hot,edge,kept,ban,N2];split_ifs <;> first | rfl | tauto | simp_all[Z]
def i8 (b:Nat)(H Z:Mo n)(e:aG n):=∑ U∈touched b H Z,edge H (ban U) e
lemma I2 (he:e∈aY (H∪Z) univ)(b:Nat)(f:aG n->Real)(s:Test n->Bool):
 let v:=a7 H Z (b9 b H Z f)
 load H v e=i8 b H Z e∧
 load (H∪Z) (v.filter s) e=
 load (H∪Z) ((a7 H Z (j6 (gY b H\exc b H Z))).filter s) e:=by
 intro v;let y:=a7 H Z (i5 (aY H univ) f);have ne:e∉D H Z:=λ i=>(P0 he).2 (by
   rw[iu];exact cF _ (P0 i).1)
 have l (i) (hi:i∈y):e∉aY H i.U:=by
   obtain⟨g,h⟩:=Q4 hi;have o:¬c6 H Z i:=of_decide_eq_true h;obtain⟨U,j,rfl⟩:=R0 g;have w:=mem_toList.mp j;change e∉aY H U;rw[nU w,eg];exact λ r=>ne (r.symm ▸ ((uQ H Z U w).1.mp o))
 have t:load H y e=0:=by
   apply li;intro a i;obtain⟨u,h,rfl⟩:=R0 i;simp[edge,c8,l u h]
 have z:load (H∪Z) (y.filter s) e=0:=by
   apply li;intro a i;obtain⟨u,h,rfl⟩:=R0 i;simp[edge,n9,l u (Q4 h).1]
 rw[show v=y++a7 H Z (j6 (gY b H\exc b H Z)) by
   simp only[v,y,b9,a7,dB]]
 rw[dB,B5,B5,t,z,ir,ir,K1];exact⟨rfl,rfl⟩
lemma vy (he:e∈aY (H∪Z) univ):e∈aY H univ∧e∈aY Z univ:=by
 simp only[aY,ag,iu,bF] at he ⊢;tauto
lemma wF (dp:ev P)(ds:ev S)(he:e∈aY (H∪(P∪S)) univ)(c:Nat):
 ((fans c H P S).filter λ U=>e⊆U).card<=4:=by
 let F (Y:Mo n) (v:Fin n):=(Y.filter (λ U=>e.erase v⊆U)).image (insert v);have a:e.card=2:=(O8 (P0 he).1).2;have small (Y:Mo n) (d:ev Y) (v:Fin n) (hv:v∈e):(F Y v).card<=1:=by
   obtain⟨w,i⟩:=P8 (show 0<(e.erase v).card by rw[eB hv,a];decide)
   apply iX.trans;apply iQ.mpr;intro U j V l;by_contra ne;exact Q6 (d (O6 j).1 (O6 l).1 ne)
      ((O6 j).2 i) ((O6 l).2 i)
 have s:((fans c H P S).filter λ U=>e⊆U)⊆e.biUnion (λ v=>F P v∪F S v):=by
   intro U j;obtain⟨h,l⟩:=O6 j;obtain⟨V,i,m⟩:=Q8 h;obtain⟨v,_,rfl⟩:=Q0 m;have t:v∈e:=by
     by_contra nv;have k:e⊆V:=λ x y=>(T6 (l y)).resolve_left (by grind)
     exact(P0 (vy he).2).2 ((poolInfo i).2.2.1
       (O9 ⟨k,a⟩))
   have u:e.erase v⊆V:=λ x y=>(T6 (l (T0 y).2)).resolve_left (T0 y).1;refine Q9 ⟨v,t,S2 ?_⟩;rcases S1 i with i|i
   · exact .inl (Q1 ⟨V,O7 ⟨(O6 i).1,u⟩,rfl⟩)
   exact .inr (Q1 ⟨V,O7 ⟨(O6 i).1,u⟩,rfl⟩)
 refine(aC s).trans (ek.trans ?_);refine aM (b:=∑ _∈e,2) (aE λ v i=>(dK ..).trans
   (kD (small P dp v i) (small S ds v i))) ?_
 simp[a]
lemma uS (i:py c H P S V):
 (V.card=c∧V∈pool c H P S)∨(V.card=c+1∧V∈fans c H P S):=by
 obtain⟨U,m,h,d,g⟩:=i;have y:U∈pool c H P S:=dG _ (O7 ⟨m,h,d⟩);rcases g with rfl|⟨v,j,rfl,l⟩
 · exact .inl ⟨h,y⟩
 exact .inr ⟨by rw[dR j,h],Q9 ⟨_,y,Q1
   ⟨v,O7 ⟨hR _,j,by rwa[iu]⟩,rfl⟩⟩⟩
lemma rN (h:c5 c H P S (ban V)=true):
 hits H (P∪S) V<=1∨(V.card=c∧V∈pool c H P S)∨(V.card=c+1∧V∈fans c H P S):=by
 rcases of_decide_eq_true h with h|h|h
 · exact .inl h
 · exact .inr (uS h)
 have w:=uS h;rw[show pool c H S P=pool c H P S by unfold pool;rw[union_comm],
   show fans c H S P=fans c H P S by unfold fans pool;rw[union_comm (sj ..),union_comm S P]] at w
 exact .inr w
lemma B6 (dp:ev P)(ds:ev S)(he:e∈aY (H∪(P∪S)) univ)
 (hc:3<=c) (bc:c+1=b):
 let Z:=P∪S
 load (H∪Z) ((a7 H Z (j6 (gY b H\exc b H Z))).filter (c5 c H P S)) e<=
  2*i8 b H Z e+4*(1/pwr c):=by
 intro Z;let Y:=(fans c H P S).filter λ U=>e⊆U;let f:=λ U:aG n=>if U∈Y then 1/pwr c else 0;have w:(∑ U∈touched b H Z,f U)<=4*(1/pwr c):=by
   unfold f;rw[<-bv,M3,aD];apply aW _ (by unfold pwr;positivity)
   exact_mod_cast (aC (show((touched b H Z).filter λ U=>U∈Y)⊆Y from
      λ U i=>(O6 i).2)).trans (wF dp ds he c)
 rw[K2,i8,M4];refine aM ?_ (N1 M9 w);rw[<-aH];apply aE;intro U i;have fp:0<=f U:=by unfold f pwr;split <;> positivity
 split
 next j=>
   have l:e∈aY H U:=aO (n9 H Z U ▸ j : e∈aY H U\D H Z);have a:U.card=b:=(O8 (ob (O6 i).1).1).2;by_cases k:c5 c H P S (ban U)=true
   · rcases rN k with g|g|g
     · rw[ow g,edge,c8,aZ (show e∈aY H (ban U).U from l)]
       simp only[ban,p,c8,N2];have y:(hits H Z U:Real)<=1:=by exact_mod_cast g
       change (1+(hits H Z U:Real))*_<=_;linarith only[fp,aW y (show 0<=cI (aY H U) by unfold cI pwr;positivity)]
     · omega
     have m:U∈Y:=O7 ⟨g.2,(O8 (P0 l).1).1⟩;rw[(pR g.2 hc bc).2.2,show f U=1/pwr c from aZ m];exact ej (ak (by norm_num) (i7 ..))
   rw[kept,bA k];exact dX (ak (by norm_num) (i7 ..)) fp
 all_goals exact dX (ak (by norm_num) (i7 ..)) fp
lemma JG (j:Disjoint (aI U) (aA Z))(H:Mo n):hits H Z U=0:=by
 rw[hits,R5 (j.mono_right (show D H Z⊆aA Z from aO)),dY]
lemma uT {δ:Real}{f:aG n->Real}(h:e∈aY A R)(l:3<=t)(r:2*t<=R.card)
 (g:Gd A B) (bp:0<=B) (m:2*(t:Real)^2*B<=R.card*δ) (a:Real) (ap:0<=a)
 (z:∀ U∈through R e t,f U<=2*a*cx t)
 (w:∀ U∈nV A R e t,f U<=a*cx t):
 (∑ U∈through R e t,f U)<=a*bS R.card t*(1+δ):=by
 let Y:=through R e t;have d:=o4 h l r g bp m;have y:=pH (P0 h).1 (by omega:2<=t) (by omega)
 have v:(∑ U∈Y,f U)<=∑ U∈Y,(2*a*cx t-(if U∈nV A R e t then a*cx t else 0)):=by
   apply aE;intro U i
   split
   next j=>linarith only[w U j]
   rw[N6];exact z U i
 refine v.trans ?_;rw[bC,M3,aD,<-wD (show nV A R e t⊆Y from aJ ..) (λ _=>a*cx t),M3,aD];unfold Y;linarith only[bj d ap,bj y.le ap,bj y.ge ap]
lemma rq {Y:Mo n}{f:aG n->Real}(h:Y⊆R.powersetCard t)(_he:e.card=2)
 (hf:∀ U∈Y,f U≠0->e∈aI U):
 (∑ U∈Y,f U)=∑ U∈through R e t,if U∈Y then f U else 0:=by
 rw[wD h];unfold through;rw[bv];refine aX rfl λ U _=>?_;split_ifs with i j <;> try rfl
 exact by_contra λ z=>j (O8 (hf U i z)).1
lemma x4 (A:Mo n)(U e:aG n)(h:e∉aI U):edge A (ban U) e=0:=by
 simp[edge,c8,aY,ban,h]
lemma wG (he:e∈aY Z univ)(hb:3<=b)(r:2*b<=n)(g:Gd Z B)
 (bp:0<=B) {δ:Real} (m:2*(b:Real)^2*B<=(n:Real)*δ) (H:Mo n):
 i8 b H Z e<=2*bS n b*δ:=by
 have i:=(P0 he).1;have low:=o4 he hb (by rw[bB];omega) g bp (δ:=δ) (by rwa[bB])
 have high:=pH i (by omega:2<=b) (by rw[bB];omega)
 rw[bB] at low high;let Y:=through univ e b;let X:=nV Z univ e b;let f:=λ U:aG n=>if U∈touched b H Z then edge H (ban U) e else 0;have h:i8 b H Z e=∑ U∈Y,f U:=by
   apply rq (λ U j=>(ob (O6 j).1).1) (O8 i).2;exact λ U _ l=>by_contra λ w=>l (x4 _ _ _ w)
 rw[h];refine aM (b:=∑ U∈Y,(2*cx b-(if U∈X then 2*cx b else 0))) (aE ?_) ?_
 · intro U j
   unfold f
   split
   next v=>
     have a:U∉X:=λ l=>by
       have p:=(O6 v).2;rw[JG (O6 l).2] at p;omega
     rw[bA a,N6,edge]
     split
     · simpa only[ban,p,c8,N2] using (ob (O6 v).1).2
     exact ak (by norm_num) (cE b).le
   split <;> linarith only[cE b]
 rw[bC,M3,aD,<-bv,
   show Y.filter (λ U=>U∈X)=X from eH .. |>.trans
     (T8 (aJ ..)),M3,aD]
 dsimp only[Y,X];linarith only[low,high]
lemma B7 (he:e∈aY H univ)(hb:3<=b)(r:2*b<=n)(g:Gd H B)
 (bp:0<=B) {δ:Real} (m:2*(b:Real)^2*B<=(n:Real)*δ):
 (∑ U∈eF b H,edge H (ban U) e)<=bS n b*(1+δ):=by
 rw[rq (λ U i=>(ob (b:=b) (H:=H) i).1)
    (O8 (P0 he).1).2
    (λ U _ l=>by_contra λ w=>l (x4 _ _ _ w))]
 apply aM (uT he hb (by rw[bB];omega) g bp (δ:=δ)
    (by rw[bB];exact m) 1 N9 ?_ ?_)
 · rw[bB,N2]
 · intro U i
   split
   next v=>
     rw[edge]
     split
     · simpa[ban,p,c8] using (ob v).2
     all_goals have:=cE b;positivity
   have:=cE b;positivity
 intro U i;have h:=(O8 (O6 (O6 i).1).1).2;have d:=(O6 i).2;rw[aZ (rK h hb d),edge]
 split
 · rw[ban,p,c8,aY,cj d,fS h]
 rw[N2];exact(cE b).le
def n5 (R e:aG n):Real:=if e∈aI R then 1 else 0
lemma B8 (he:e∈aY (H∪(P∪S)) univ)(hc:3<=c)(r:2*c<=R.card)
 (g:Gd (P∪S) B) (bp:0<=B) {δ:Real} (m:2*(c:Real)^2*B<=R.card*δ) (qp:0<=q):
 let Z:=P∪S
 load (H∪Z) ((i5 (O5 c H R) (λ _=>-q)).filter (c5 c H P S)) e<=
 q*bS R.card c*(1+δ)*n5 R e:=by
 intro Z;let A:=H∪Z;let f:=λ U:aG n=>if e∈D A {U} then (1-exp (-q))*kept c H P S U else 0;have u:load A ((i5 (O5 c H R) (λ _=>-q)).filter (c5 c H P S)) e=
     ∑ U∈O5 c H R,f U:=by
   rw[load,i5,o5];refine aX rfl λ U _=>?_;change (if c5 c H P S (ban U) then
    (if e∈D A {U} then (1-exp (min (-q) 0))*p A {U} else 0) else 0)=_
   rw[eO (by linarith)]
   unfold f kept;split_ifs <;> simp[A,Z]
 rw[u,n5];have z (U) (h:f U≠0):e∈aI U:=by
   have i:e∈D A {U}:=by by_contra w;exact h (bA w)
   rw[c8] at i;exact aO i
 split
 next i=>
   rw[N5,rq (show O5 c H R⊆R.powersetCard c from aJ ..)
     (O8 i).2 (λ U _=>z U)]
   have l:e∈aY Z R:=P1 ⟨i,(P0 (vy he).2).2⟩;have a (U:aG n) (j:U∈O5 c H R) (v:f U≠0):
      hits H Z U<=1∧f U<=q*((1+(hits H Z U:Real))*cx c):=by
     have d:=(O6 j).2;have t:=(O8 (O6 j).1).2;have y:e∈D A {U}:=by by_contra w;exact v (bA w)
     rw[show f U=_ from aZ y] at v ⊢;have s:c5 c H P S (ban U)=true:=by
       by_contra w;simp[kept,w] at v
     have l:hits H Z U<=1:=by
       rcases rN s with l|l|l
       · exact l
       · exact False.elim ((P0 (vy he).2).2 ((poolInfo l.2).2.2.1 (z U (by
            unfold f;rw[aZ y];exact v))))
       omega
     refine⟨l,(aW (rJ qp).2 (tf ..)).trans_eq ?_⟩;rw[ow l,aY,cj d,fS t]
   apply uT l hc r g bp m q qp
   · intro U j
     have:=cE c
     split
     next w=>
       by_cases v:f U=0
       · rw[v];positivity
       obtain⟨k,m⟩:=a U w v;have l:(hits H Z U:Real)<=1:=by exact_mod_cast k
       linarith only[m,aW l (show 0<=q*cx c by positivity)]
     positivity
   intro U j;have:=cE c
   split
   next w=>
     by_cases v:f U=0
     · rw[v];positivity
     have y:=(a U w v).2;simpa[JG (O6 j).2] using y
   positivity
 next i=>
   rw[ei];exact gN (gF λ U j=>by_contra λ v=>i (bD
      (O8 (O6 j).1).1 (z U v)))
lemma B9 (A:Mo n)(v:Word n)(s:Test n->Bool)(e:aG n):
 load A (v.filter s) e<=load A v e:=by
 induction v with
 | nil=>exact M9
 | cons i v ih=>
   cases h:s i
   · simpa only[load,mO,h,Bool.false_eq_true,if_false,cons] using
       ih.trans (ej (i7 A i e))
   simpa only[load,mO,h,if_true,cons] using add_le_add_right ih (edge A i e)
lemma Cv (A Z:Mo n)(v:Word n)(e:aG n):
 load (A∪Z) (f5 A Z v) e=load A (f5 A Z v) e:=by
 unfold load tot;apply bZ List.sum;apply lV;intro i hi;have h:=ou A Z v i hi;rw[c6,c8,disjoint_comm] at h;simp only[edge,p,n9,cj h,c8 A]
lemma CM (he:e∈aY H univ)(f:aG n->Real)(l:f e<=0):
 load H (i5 (aY H univ) f) e<= -f e/2:=by
 have t (A:Mo n) (a:aG n->Test n):
    load H (A.toList.map a) e=∑ U∈A,edge H (a U) e:=by
   simpa only[lh,if_true,load] using
    o5 A a (λ _=>true) (λ i=>edge H i e)
 rw[i5,t,iO e he]
 · simp only[edge,c8,nU he,eg,if_true,(uQ H H e he).2,eO l]
   linarith only[fg (f e)]
 intro U i ne;simp[edge,c8,nU i,Ne.symm ne]
def od (b:Nat)(H:Mo n)(e:aG n):=
 ∑ U∈iA b H,edge H (ban U) e
lemma J9 (b:Nat)(H:Mo n)(e:aG n):0<=od b H e:=
 M6 λ _ _=>i7 ..
lemma C2 (he:e∈aY H univ)(hb:3<=b)(r:2*b<=n)(g:Gd H B)
 (bp:0<=B) {δ:Real} (m:2*(b:Real)^2*B<=(n:Real)*δ) (Z:Mo n) (f:aG n->Real) (l:f e<=0):
 load H (f5 H Z (b9 b H Z f)) e<=bS n b*(1+δ)+(-f e/2)+od b H e:=by
 refine(B9 ..).trans ?_;rw[b9,B5];have w:load H (j6 (gY b H\exc b H Z)) e<=
    (∑ U∈eF b H,edge H (ban U) e)+od b H e:=by
   have i:iA b H⊆gY b H:=aJ ..;rw[od,eF,io i,j6,load,tot,kx,
       <-dL _ (nodup_toList _),toList_toFinset]
   exact ao aO λ _ _ _=>i7 ..
 linarith only[w,B7 he hb r g bp m,CM he f l]
lemma Ka (a:bs n b x)(h:LocalB b (x-1) H)(Y:Mo n):
 (∑ e∈Y,od b H e)<=aV n^562:=by
 unfold od;rw[fE];have z:bE n (56/100)=aV n^560:=by rw[cW];norm_num
 have v:=bj h.2 (bH (aV n));rw[z,<-cr,M4] at v;refine aM (aE ?_) v;intro U i;have j:=(O8 (P0 (O6 i).1).1).2;simp only[edge,ban,p,c8,N2,<-bv,M3,aD];apply aW _ (by unfold cI pwr;positivity)
 have l:(Y.filter (·∈aY H U))⊆aI U:=λ _ w=>aO (O6 w).2;refine(P3 (aC l)).trans ?_;rw[e6 j];exact d6 a.small.2.1
lemma C3 (H Z:Mo n)(hb:3<=b)(Y:Mo n)(s:Disjoint Y (D H Z)):
 (∑ e∈Y,i8 b H Z e)<=(d b-1)*uD b H Z:=by
 unfold i8;rw[fE,A7,M4];apply aE;intro U i;obtain⟨m,h⟩:=O6 i;obtain⟨e,j⟩:=P8 h;obtain⟨k,l⟩:=Q2 j;have t:=(O8 (ob m).1).2;have z:(Y.filter (·∈aY H U))⊆(aI U).erase e:=by
   intro p hp;obtain⟨u,v⟩:=O6 hp;exact T5 ⟨λ a=>Q6 s u (a.symm ▸ l),aO v⟩
 have w:=aC z;rw[eB k,e6 t] at w;have db:1<=b.choose 2:=fF (by omega)
 have y:((Y.filter (·∈aY H U)).card:Real)<=d b-1:=by
   have o:=(aB (α:=Real)).mpr w
   rwa[gX db,kj] at o
 simp only[edge,p,c8,ban,N2,<-bv,M3,aD];rw[<-aT];apply aW _ (by unfold cI pwr;positivity)
 exact y.trans (gy ((O4 _).trans y) (by exact_mod_cast h))
lemma C4 (R W e:aG n):
 0<=n5 R e+n5 W e∧n5 R e+n5 W e<=2:=by
 unfold n5;split_ifs <;> norm_num
lemma yQ (r:R.card=M)(w:W.card=M)(Y:Mo n)(_s:Y⊆aI univ):
 (∑ e∈Y,(n5 R e+n5 W e))<=2*d M∧
 (∑ e∈Y,(n5 R e+n5 W e)^2)<=2*(d M+d (R∩W).card):=by
 have a (U:aG n):(∑ e∈Y,n5 U e)<=d U.card:=by
   unfold n5;rw[<-bv,M3,aD,N5];exact P3 ((aC (show Y.filter (·∈aI U)⊆aI U from
     λ _ i=>(O6 i).2)).trans_eq (e6 rfl))
 have z (e:aG n):(n5 R e+n5 W e)^2=
    n5 R e+n5 W e+2*n5 (R∩W) e:=by
   have t:e∈aI (R∩W)↔e∈aI R∧e∈aI W:=by
     simp only[aI,ah,gK];tauto
   simp only[n5,t];split_ifs <;> first | norm_num1;done | tauto
 have i:=a R;have j:=a W;rw[r] at i;rw[w] at j;simp only[z,aH,<-M4];constructor <;> linarith only[i,j,a (R∩W)]
lemma sQ (H Z A:Mo n)(u v:Word n)(s:aA H⊆aA A):
 pB A u v=onD A H Z u v+
 ∑ e∈aY (H∪Z) univ,load A v e*(load A u e+load A v e/2):=by
 rw[wE];congr 1
 symm
 apply dT
 · intro e i
   simp only[aY,iu,D,ag,bF] at i ⊢;tauto
 intro e i j;have h:e∈aA H:=by
   simp only[aY,iu,D,ag,bF] at i j;tauto
 have l:load A v e=0:=by
   apply li;intro x m;obtain⟨a,_,rfl⟩:=R0 m;simp[edge,D,s h]
 rw[l,eL]
set_option maxHeartbeats 1600000 in
lemma C5 {T N X Y U G J E θ a s:Real}
 (p:1000<=T) (np:0<N) (nn:N=T^1000)
 (xp:0<=X) (yp:0<=Y) (up:0<=U) (gp:0<=G) (jp:0<=J) (ep:0<=E) (tp:0<=θ)
 (ap:0<=a) (ab:a<=2)
 (gb:G*N<=10*T) (jb:J*N<=10*T) (tb:θ*N<=T^540) (cut:G=0∨θ*N<=T^465)
 (xb:X<=2*θ*(T^8/N)) (sb:s*N^2<=8*T^2) (sp:0<= s)
 (yb:Y<=2*X+s+G*(1+T^8/N)*a) (ub:U<=θ*(1+T^520/N)+J*a+E):
 Y*(U+Y/2)-X*(U+X/2)<=
 θ*X+G*θ*a+(G^2/2+G*J)*a^2+T^990/N^3+T^2/N*E:=by
 let z:=s+G*a*(T^8/N);let v:=2*X+z;let w:=v+G*a;let C:=θ*(T^520/N);have l:1<=T:=by linarith
 have zp:0<=z:=by unfold z;positivity
 have vp:0<=v:=by unfold v;positivity
 have wp:0<=w:=by unfold w;positivity
 have cp:0<=C:=by unfold C;positivity
 have ga:G*a*N<=20*T:=by linarith only[bj ab (ak gp np.le),gb]
 have ja:J*a*N<=20*T:=by linarith only[bj ab (ak jp np.le),jb]
 have z1:z*N^2<=T^10:=by
   have y:=aW ga (show 0<=T^8 by positivity)
   unfold z;rw[jq,aT (G*a),sq N,<-aT (T^8/N),bI _ np.ne'];linarith only[sb,y,a8 p (by decide:9<10),fT l (by decide:2<=9),show 0<=T^9 by positivity]
 have v1:v*N^2<=T^550:=by
   have y:=aW xb (bH N);rw[aT (2*θ),sq N,<-aT (T^8/N),bI _ np.ne'] at y;unfold v;linarith only[y,z1,aW tb (show 0<=T^8 by positivity),
     a8 p (by decide:548<550),fT l (by decide:10<=548),show 0<=T^548 by positivity]
 have w1:w<=T^2/N:=by
   rw[dC np];apply eG _ np;unfold w;have j:=aW ga np.le;rw[nn] at v1 j ⊢;linarith only[v1,j,a8 p (by decide:1001<1002),fT l (by decide:550<=1001),show 0<=T^1001 by positivity]
 have w2:w*N<=T^2:=(dC np).mp w1;have c1:C*N<=T^60:=by
   unfold C;rw[aT,bI _ np.ne'];apply eG _ np;have j:=aW tb (show 0<=T^520 by positivity)
   rw[nn] at j ⊢;linarith only[j]
 have u1:(C+J*a+w)*N<=T^61:=by
   linarith only[c1,ja,w2,fT l (by decide:2<=60),fT l (by decide:1<=60),
     a8 p (by decide:60<61),show 0<=T^60 by positivity]
 have g1:G*a*C*N^3<=20*T^986:=by
   rcases cut with rfl|h
   · simp;positivity
   unfold C;rw[aT (G*a),aT θ,iK N 2,cY (N^2),<-aT (T^520/N),
     bI _ np.ne']
   linarith only[aW (bk ga h (by positivity) (by positivity))
     (show 0<=T^520 by positivity)]
 have sm:z*θ+v*(C+J*a+w)+G*a*C<=T^990/N^3:=by
   rw[dC (by positivity)]
   linarith only[bk z1 tb (by positivity) (by positivity),
     bk v1 u1 (by positivity) (by positivity),g1,
     a8 p (by decide:986<990),fT l (by decide:611<=986),fT l (by decide:550<=986),show 0<=T^986 by positivity]
 have yu:Y<=w:=by unfold w v z;linarith only[yb]
 have wu:0<=w-X:=by unfold w v;linarith only[xp,zp,ak gp ap]
 have i:=bj ub wu;have j:=aW w1 ep;have o:=kI yp yu 2;have y:=aW yu up;have o' :=bH v;have x' :=ak xp (dX (dX cp (ak jp ap)) ep);dsimp only[C,w,v,z] at sm i j y o o' x';linarith only[sm,i,j,y,o,bH X,o',x']
lemma vz (a:bs n b x)(hc:c<=b)(hr:85*n<=100*R.card)(t:Nat):
 2*(c:Real)^2*aV n^t<=R.card*(aV n^(t+6)/n):=by
 have m:(c:Real)<=aV n:=(P3 hc).trans a.small.2.1;have w:85*(n:Real)<=100*R.card:=by exact_mod_cast hr
 have np:(0:Real)<n:=by linarith[(bw a).1]
 have tp:0<aV n:=by linarith[a.small.2.2.2]
 apply aM (b:=2*aV n^2*aV n^t) (by gcongr)
 have u:(n:Real)*(aV n^(t+6)/n)=aV n^(t+6):=gZ _ np.ne';rw[aT,cY (aV n^2),<-cr];linarith only[aW w (show 0<=aV n^(t+6)/n by positivity),u,
   a8 a.small.2.2.2 (show t+2<t+6 by omega),show 0<=aV n^(t+2) by positivity]
lemma I3 (a:bs n b x)(h:LocalB b (x-1) H)(Y:Mo n)(s:Y⊆aI univ):
 let T:=aV n
 (∑ e∈Y,(T^990/(n:Real)^3+T^2/n*od b H e))<=1/10000:=by
 intro T;have np:(0:Real)<n:=by linarith[(bw a).1]
 have p:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have c:(Y.card:Real)<=(n:Real)^2:=(P3 (aC s)).trans (by
   rw[e6 (bB n)];exact d6 M9)
 rw[aH,M3,aD,<-M4];refine(N1 (aW c (by positivity)) (bj (Ka a h Y) (by positivity))).trans ?_
 change _+T^2/n*T^562<=_;rw[show(n:Real)^2*(T^990/(n:Real)^3)=T^990/n by field_simp,
   du,<-mG,bW np,show(n:Real)=T^1000 from m7 n]
 linarith only[a8 p (by decide:990<991),a8 p (by decide:991<1000),
   fT (show 1<=T by linarith) (by decide:564<=990),show 0<=T^990 by positivity]
def mark (H:Mo n)(R W e:aG n):Real:=
 (if e∈aY H R then 1 else 0)+(if e∈aY H W then 1 else 0)
def pT (c:Nat)(H:Mo n)(R W:aG n)(q:Real):=
 i5 (O5 c H R) (λ _=>-q)++i5 (O5 c H W) (λ _=>-q)
set_option maxHeartbeats 1700000 in
lemma I4 (a:bs n b x)(hf:(dE b H).Nonempty)
 (t:fQ b k (x-1) H M K r) (j:P∈dF R K (b-1) r)
 (l:S∈dF W K (b-1) r) (er:R.card=M) (ew:W.card=M)
 (qp:0<=q) (cut:q=0∨x-1<=46/100)
 {G J:Real} (gg:G=q*bS M (b-1)) (gp:0<=G) (jp:0<=J)
 (gb:G*n<=10*aV n) (jb:J*n<=10*aV n)
 (he:e∈aY (H∪(P∪S)) univ):
 let c:=b-1;let Z:=P∪S;let v:=b9 b H Z (λ e=>-2*J*mark H R W e);let u:=f5 H Z v;let m:=a7 H Z v;let w:=(pT c H R W q++m).filter (c5 c H P S);let θ:=bS n b;let A:=n5 R e+n5 W e;let T:=aV n
 load (H∪Z) w e*(load (H∪Z) u e+load (H∪Z) w e/2)-
 load H m e*(load H u e+load H m e/2)<=
 θ*i8 b H Z e+G*θ*A+(G^2/2+G*J)*A^2+
 (T^990/(n:Real)^3+T^2/n*od b H e):=by
 intro c Z v u m w θ A T;have p:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have np:(0:Real)<n:=by linarith[(bw a).1]
 have bn:1000*b<=n:=by exact_mod_cast (bw a).2.2.1
 have hb:4<=b:=by exact_mod_cast (show(4:Real)<=b by linarith[(dN a.big).1,a.bL.1])
 have hc:3<=c:=by unfold c;omega
 have cb:c+1=b:=by unfold c;omega
 have un:85*n<=100*(univ:aG n).card:=by rw[bB];omega
 obtain⟨d,th,_⟩:=i6 a t.1.1 un hf;have gz:= (pF a t hf j l).2.1;have fr:=(vy he).1;have me:mark H R W e=A:=by
   simp only[mark,A,n5,aY,ag,(P0 fr).2,
      not_false_eq_true,and_true]
 obtain⟨ap,ab⟩:=C4 R W e;have ut:load H u e<=θ*(1+T^520/n)+J*A+od b H e:=by
   have h:=vz a (le_refl b) un 514;rw[bB] at h;have y:=C2 fr (by omega:3<=b) (by omega) d.deg d.dp h Z
     (λ f=>-2*J*mark H R W f) (by rw[me];linarith only[ak jp ap])
   rw[me] at y;dsimp only[θ,T,u,v];linarith only[y]
 have hu:=I2 he b (λ e=>-2*J*mark H R W e) (c5 c H P S);have mm:load H m e=i8 b H Z e:=hu.1;have ex:load (H∪Z) u e=load H u e:=Cv ..;have xb:i8 b H Z e<=2*θ*(T^8/n):=by
   have h:=vz a (le_refl b) un 2;rw[bB] at h;exact wG (vy he).2 (by omega) (by omega) gz (bH _) h H
 let s:=4*(1/pwr c);have se:s*(n:Real)^2<=8*T^2:=by
   have z:=(bw a).2.2.2.2.2.1;unfold s c;have w:=bj z (show 0<=4*(1/pwr (b-1)) by unfold pwr;positivity)
   refine w.trans_eq ?_;unfold T pwr;field_simp;ring
 have sm (U:aG n) (f:U.card=M):
    load (H∪Z) ((i5 (O5 c H U) (λ _=>-q)).filter (c5 c H P S)) e<=
      G*(1+T^8/n)*n5 U e:=by
   have hr:85*n<=100*U.card:=by rw[f];exact t.2.2.2.1.1
   have z:=B8 he hc (by omega) gz (bH _) (vz a (by omega:c<=b) hr 2) qp
   rw[f] at z;rw[gg];exact z
 have yb:load (H∪Z) w e<=2*i8 b H Z e+s+G*(1+T^8/n)*A:=by
   have z:=B6 (h7 j).1 (h7 l).1 he hc cb;unfold w;rw[dB,pT,dB,B5,B5,
     show load (H∪Z) (m.filter (c5 c H P S)) e=_ from hu.2]
   dsimp only[s,Z,A] at *;linarith only[z,sm R er,sm W ew]
 rw[ex,mm,<-add_assoc _ (T^990/_)];refine C5 p np (m7 n) (mm ▸ pS H m e) (pS ..) (pS ..) gp jp
    (J9 ..) (by unfold θ bS nu OMA.S_erdos_1156.d;positivity) ap ab gb jb
    ((dC np).mp th) ?_ xb se (by unfold s pwr;positivity) yb ut
 rcases cut with rfl|h
 · exact .inl (by rw[gg,eL])
 exact .inr (K0 a h)
set_option maxHeartbeats 2500000 in
lemma linear_holds (a:bs n b x)(hx:996/1000<x)(hf:(dE b H).Nonempty)
 (t:fQ b k (x-1) H M K r) (i u:gS n)
 (mi:i∈(dA b k (x-1) H M K r).C) (mu:u∈(dA b k (x-1) H M K r).C):
 let c:=b-1;let q:=if x-1<=46/100 then (r c:Real)/nu M c else 0;let N:=d M;let G:=q*nu M c*d c/N;let h:=2*(q*nu M c*d c-dD c r)/N;let U:=pw (c7 b H q 1 i) (c7 b H q 1 u);let R:=cC i.1;let W:=cC u.1;let P:=i.2;let S:=u.2;let Z:=P∪S;let v:=b9 b H Z (λ e=>h*U.w e);let m:=a7 H Z v;let y:=f5 H Z v;let w:=(U.ts++m).filter (c5 c H P S);let θ:=bS n b
 pB (H∪Z) y w-pB H y m<=
   (d b-1)*θ*uD b H Z-(D H Z).card*θ^2/2+2*G*θ*N+
   (G^2-2*G*(h/2))*(N+d (R∩W).card)+slack P S/2:=by
 intro c q N G h U R W P S Z v m y w θ;have ok (i:gS n) (w:i∈(dA b k (x-1) H M K r).C):
     (cC i.1).card=M∧i.2∈dF (cC i.1) K c r∧iU b H i.2:=
   ⟨(O6 (O6 w).2.1).2.1,(O6 w).2.2⟩
 obtain⟨er,j,_⟩:=ok i mi;obtain⟨ew,l,_⟩:=ok u mu;have eq:q=(r c:Real)/nu M c∨q=0:=by unfold q;split <;> simp
 have cut:q=0∨x-1<=46/100:=by unfold q;split;exact .inr (by assumption);exact .inl rfl
 have qp:=(qScale a hx t eq).1;have hc:1<=c:=by unfold c;have:=(bw a).2.1;omega
 have hp:h<=0:=(oF hc r (by unfold nu;positivity) eq M).1
 let J:=-(h/2);have jp:0<=J:=by unfold J;linarith
 have gp:0<=G:=by unfold G N nu d;positivity
 have gg:G=q*bS M c:=by unfold G N bS;ring
 have gb:G*n<=10*aV n∧J*n<=10*aV n:=by
   have z:G+J=dD c r/d M:=by unfold J G h N;ring
   have e:=(rL a t).2;rw[<-z] at e;constructor <;> linarith only[e,aW jp (O4 n),aW gp (O4 n)]
 let Y:=aY (H∪Z) univ;have sub:Y⊆aI univ:=aO;have dj:Disjoint Y (D H Z):=Q7 λ e he m=>
   (P0 (vy he).2).2 (P0 m).1
 have hb:3<=b:=by exact_mod_cast (show(3:Real)<=b by linarith[(dN a.big).1,a.bL.1])
 have th:0<=θ:=by unfold θ bS nu d;positivity
 have e (z) (hz:z∈Y):
   load (H∪Z) w z*(load (H∪Z) y z+load (H∪Z) w z/2)-
   load H m z*(load H y z+load H m z/2)<=
   θ*i8 b H Z z+G*θ*(n5 R z+n5 W z)+(G^2/2+G*J)*(n5 R z+n5 W z)^2+
   (aV n^990/(n:Real)^3+aV n^2/n*od b H z):=by
   have z':=I4 a hf t j l er ew qp cut gg gp jp gb.1 gb.2 hz;have E:-2*J=h:=by unfold J;ring
   simp only[w,m,y,v,U,pw,c7,N2,pT,mark,E] at z' ⊢;exact z'
 have w':=aE e;rw[bC,aH,aH,aH,
    <-M4,<-M4,<-M4] at w'
 have d':=I1 a hf t j l (λ e=>h*U.w e) y w;obtain⟨f,g⟩:=yQ er ew Y sub;have s:1/1000<= slack P S/2:=by
   unfold slack;linarith only[ak (show 0<=dS P S from O4 _) (oA a).1]
 have u₁:=bj (C3 H Z hb Y dj) th;have u₂:=bj f (ak gp th);have u₃:=bj g (show 0<=G^2/2+G*J by positivity)
 have u₄:=I3 a t.1.1.2 Y sub;rw[sQ H Z _ _ _ (by rw[iu];exact fK),
     sQ H Z H _ _ (Subset.refl _)]
 dsimp only[θ,J,N,R,W,P,S,Z,Y,v,m,c] at w' d' u₁ u₂ u₃ u₄ s ⊢;linarith only[w',d',u₁,u₂,u₃,u₄,s]
def residual (A:Mo n)(U V:aG n):=
 p A ({U}∪{V})-p A {U}*p A {V}-pY A (ban U) (ban V)
lemma wH (A:Mo n)(U V:aG n):0<=residual A U V:=by
 simp only[residual,rf,ban,N2];linarith only[wy A {U} {V}]
lemma xu (A:Mo n)(i j:Test n):0<=pY A i j:=
 M6 λ _ _=>ak (i7 ..) (i7 ..)
lemma tj (A:Mo n)(U V:aG n)(h:(D A {U}∩D A {V}).card<=1):
 residual A U V=0:=by
 have y:p A ({U}∪{V})=2^(D A {U}∩D A {V}).card*(p A {U}*p A {V}):=by
   rw[p,p,p,e3];unfold cI pwr;rw[eZ,eZ,eZ,<-mul_inv,<-cr,<-cA,cr];field_simp
 simp only[residual,y,rf,ban,N2]
 generalize (D A {U}∩D A {V}).card=k at *
 interval_cases k <;> push_cast <;> ring
lemma sR {F:Mo n}(h:e∈aY H R)
 (f:∀ U∈nV H R e t,U∈F):
 l7 H R e t<=∑ U∈F,edge H (ban U) e:=by
 have j:nV H R e t⊆F:=λ U=>f U;refine aM ?_ (ao j
   (f:=λ U=>edge H (ban U) e) (λ _ _ _=>i7 ..))
 rw[l7,<-aD,<-M3];apply aE;intro U i;obtain⟨k,d⟩:=O6 i;obtain⟨z,s⟩:=O6 k;have u:e∈aI U:=O9 ⟨s,(O8 (P0 h).1).2⟩;simp only[edge,ban,p,c8,aY,cj d,u,if_true,N2,
    fS (O8 z).2,le_refl]
lemma yR (H:Mo n)(R:aG n)(hb:3<=b)(qp:0<=q):
 oB b H R q<=q*∑ V∈O5 (b-1) H R,∑ U∈eF b H,pY H (ban V) (ban U):=by
 let f (F:Mo n) (e:aG n):=∑ U∈F,edge H (ban U) e;have fp (F:Mo n) (e:aG n):0<=f F e:=M6 λ _ _=>i7 ..;have y (X Y:Mo n):
    q*(∑ V∈X,∑ U∈Y,pY H (ban V) (ban U))=
    ∑ e∈aI univ,q*f X e*f Y e:=by
   unfold f pY
   conv_lhs => arg 2;arg 2;ext;rw[fE]
   rw[fE,M4];refine aX rfl λ e _=>?_;rw[aT,M5];simp only[M4]
 rw[y];have z:aY H R⊆aI univ:=aO.trans (bD (bT _));refine aM ?_ (ao z
   (f:=λ e=>q*f (O5 (b-1) H R) e*f (eF b H) e)
   (λ _ _ _=>ak (ak qp (fp ..)) (fp ..)))
 apply aE;intro e i;have v:e∈aY H univ:=(dk (bD (bT R))
     (Subset.refl _)) i
 refine bk (bj (sR i ?_) qp) (sR v ?_)
     (by unfold l7;have:=cE b;positivity) (ak qp (fp ..))
 · exact λ U j=>O7 ⟨(O6 (O6 j).1).1,(O6 j).2⟩
 exact λ U j=>rK (O8 (O6 (O6 j).1).1).2
   hb (O6 j).2
def cold (H Z F:Mo n):=F.filter λ U=>hits H Z U=0
def n6 (b:Nat)(H Z:Mo n)(R:aG n):=
 ∑ V∈cold H Z (O5 (b-1) H R),∑ U∈cold H Z (eF b H),residual H V U
lemma C6 (hb:3<=b)(qp:0<=q)(H Z:Mo n)(R:aG n):
 q*n6 b H Z R+oB b H R q<=q*centerB b H R:=by
 have a:n6 b H Z R<=∑ V∈O5 (b-1) H R,∑ U∈eF b H,residual H V U:=by
   unfold n6 cold;exact(aE λ V _=>ao (aJ ..)
     (λ _ _ _=>wH H V _)).trans (ao (aJ ..)
       (λ _ _ _=>M6 λ _ _=>wH ..))
 refine(N1 (bj a qp) (yR H R hb qp)).trans_eq ?_;rw[<-eV,<-aH];congr 1;refine aX rfl λ V j=>?_;rw[<-aH];refine aX rfl λ U _=>?_;rw[residual,sub_add_cancel,p,p,p,e3,c8,c8,
    show aY H V=aI V from cj (O6 j).2]
def pV (c:Nat)(H Z:Mo n)(R W:aG n):=
 ∑ V∈O5 c H (R∩W) with hits H Z V<=1,p (H∪Z) {V}
lemma Kb (H P S:Mo n)(R W:aG n)(c:Nat)(dp:0<d R.card):
 pV c H (P∪S) R W<=nu (R∩W).card c+bS R.card c*nX H (P∪S) R:=by
 let Z:=P∪S;let X:=(O5 c H (R∩W)).filter (λ U=>hits H Z U<=1);have sub:X⊆(R∩W).powersetCard c:=(aJ ..).trans (aJ ..);have y:(∑ _∈X,cx c)<=nu (R∩W).card c:=by
   rw[M3,aD];exact aW (P3 ((aC sub).trans_eq (aP ..))) (cE c).le
 have w:(∑ V∈X,(hits H Z V:Real)*cx c)<=bS R.card c*nX H Z R:=by
   rw[bS,xr H Z R c dp];exact ao (sub.trans (bD aN))
     (λ _ _ _=>ak (O4 _) (cE c).le)
 refine aM ?_ (N1 y w);rw[<-aH];apply aE;intro V i;obtain⟨j,l⟩:=O6 i;obtain⟨m,d⟩:=O6 j;have k:=ow (P:=P) (S:=S) l c;rw[kept,aZ (show c5 c H P S (ban V)=true from decide_eq_true (.inl l)),
   aY,cj d,<-fS (O8 m).2,jq,N2] at k
 exact k.le
lemma Ke (a:bs n b x)(hx:996/1000<x)(hf:(dE b H).Nonempty)
 (t:fQ b k (x-1) H M K r) (j:P∈dF R K (b-1) r)
 (l:S∈dF W K (b-1) r) (er:R.card=M)
 (eq:q=(r (b-1):Real)/nu M (b-1)∨q=0):
 q^2*pV (b-1) H (P∪S) R W<=q^2*nu (R∩W).card (b-1)+1/10000:=by
 let c:=b-1;let T:=aV n;let Z:=P∪S;have p:1000<=T:=a.small.2.2.2;have tp:0<=T:=by linarith
 obtain⟨qp,_,qs⟩:=qScale a hx t eq;have y:=Kb H P S R W c (by rw[er];exact(xZ a t).1)
 rw[er] at y;refine(bj y (bH q)).trans ?_;rw[eV];apply N1 M9;have m:nX H Z R<=2*n*T:=(P3 (aC
   (show D H Z∩aI R⊆aA Z from aN.trans aO))).trans
   (pF a t hf j l).1
 have g:q*bS M c*n<=10*T:=by
   have h:=(oF (by unfold c;have:=(bw a).2.1;omega:1<=c) r
      (by unfold nu;positivity) eq M).1
   have u:q*bS M c<=dD c r/d M:=by
     unfold bS;simp only[es] at h ⊢;linarith only[h]
   exact(aW u (O4 _)).trans (rL a t).2
 have h:q*bS M c*nX H Z R<=20*T^2:=by
   linarith only[bj m (show 0<=q*bS M c by unfold bS nu d;positivity),aW g tp]
 change q*T^800<=1 at qs;change q^2*(bS M c*nX H Z R)<=_;linarith only[bj h qp,qs,bj (a8 p (by decide:2<3)) qp,
   bj (a8 p (by decide:3<800)) qp,ak qp (bH T)]
def vA (b:Nat)(H Z:Mo n)(R W:aG n)(q:Real):=
 q*(n6 b H Z R+n6 b H Z W)+q^2*pV (b-1) H Z R W
set_option maxHeartbeats 1600000 in
lemma vB (a:bs n b x)(hx:996/1000<x)(hf:(dE b H).Nonempty)
 (t:fQ b k (x-1) H M K r) (j:P∈dF R K (b-1) r)
 (l:S∈dF W K (b-1) r) (er:R.card=M) (ew:W.card=M):
 let c:=b-1;let q:=if x-1<=46/100 then (r c:Real)/nu M c else 0;let G:=q*nu M c*d c/d M
 vA b H (P∪S) R W q+1/2000<=
 q*(centerB b H R+centerB b H W)-2*G*bS n b*d M+q^2*nu (R∩W).card c+slack P S/2:=by
 intro c q G;have eq:q=(r c:Real)/nu M c∨q=0:=by unfold q;split <;> simp
 have qp:=(qScale a hx t eq).1;have hb:3<=b:=by exact_mod_cast (show(3:Real)<=b by linarith[(dN a.big).1,a.bL.1])
 have one (X:aG n) (y:X.card=M):
     q*n6 b H (P∪S) X+G*bS n b*d M<=q*centerB b H X+1/10000:=by
   have k:=C6 hb qp H (P∪S) X;have u:=yP a hf t y;dsimp only[G,q,c] at k u ⊢;linarith only[k,u]
 have s:1/1000<= slack P S/2:=by
   unfold slack;linarith only[ak (show 0<=dS P S from O4 _) (oA a).1]
 unfold vA;linarith only[s,one R er,one W ew,Ke a hx hf t j l er eq]
variable {j:Nat}
lemma K3 (h:bs n b x)(lo:3<=j)(hi:2*j<=b):
 (j:Real)*(-999/1000*log n)+d j*log 2<= -299/100*log n:=by
 have w:=(dN h.big).2.2.2.2;have np:=h.big;have lp:(3:Real)<=j:=by exact_mod_cast lo
 have z:((j:Real)-1)*log 2<=(j:Real)*log 2:=by linarith only[gG]
 have c:(((j:Real)-1)*log 2)/2-999/1000*log n<= -49/100*log n:=by
   have a:2*(j:Real)<=b:=by exact_mod_cast hi
   linarith only[z,w,aW (a.trans h.bL.2) (show 0<=log 2 by linarith[gG]),np]
 rw[d,cG];by_cases s:(j:Real)<=7
 · have e:((j:Real)-1)*log 2/2-999/1000*log n<= -997/1000*log n:=by
     linarith only[z,np,aW s (show 0<=log 2 by linarith[gG]),hI]
   linarith only[np,bj e (O4 j),aW lp (show 0<=log n by linarith)]
 linarith only[np,bj c (O4 j),aW (iV s) (show 0<=log n by linarith)]
lemma Kj (h:bs n b x)(lo:b<=2*j)(hi:j<t)(bt:b<=t+1):
 ((t:Real)-j)*(log b+log n)+(-d t+d j)*log 2<= -997/1000*log n:=by
 have w:=(dN h.big).2.2.2.2;have np:=h.big;have bl:(b:Real)<=2*j:=by exact_mod_cast lo
 have u:(j:Real)+1<=t:=by exact_mod_cast hi
 have v:(b:Real)<=t+1:=by exact_mod_cast bt
 have lp:1<=(t:Real)-j:=by linarith
 have p:0<=log 2:=by linarith only[gG]
 have e:=aW h.bL.1 p;have y:=aW v p;have c:log b+log n-((t:Real)+j-1)*log 2/2<= -49/100*log n:=by
   linarith only[w,e,y,(bsmall h).2,np,aW bl p,hI]
 unfold d;rw[cG,cG];by_cases s:(t:Real)-j<=3
 · have a:log b+log n-((t:Real)+j-1)*log 2/2<= -997/1000*log n:=by
     linarith only[w,e,y,(bsmall h).2,np,aW s p,hI]
   linarith only[np,bj a (show 0<=(t:Real)-j by linarith),aW lp (show 0<=log n by linarith)]
 linarith only[np,bj c (show 0<=(t:Real)-j by linarith),
   aW (iV s) (show 0<=log n by linarith)]
def tT (R U:aG n)(t j:Nat):=(R.powersetCard t).filter λ V=>(V∩U).card=j
lemma wI (hu:U.card<=b)(bt:b<=t+1)(bp:1<=b)(R:aG n)(j:Nat):
 ((tT R U t j).card:Real)<=b*((b:Real)*n)^(t-j):=by
 have w:(tT R U t j).card<=(U.powersetCard (U.card-j)×ˢ(univ:aG n).powersetCard (t-j)).card:=by
   apply lI (λ V=>(U\V,V\U))
   · intro V i
     obtain⟨a,k⟩:=O6 i;exact S8 ⟨O9 ⟨aO,by rw[kH,k]⟩,
       O9 ⟨bT _,by rw[kH,cU,k,(O8 a).2]⟩⟩
   intro V _ W _ e;obtain⟨a,c⟩:=Prod.mk.inj e;ext v;have g:=S9 a v;have y:=S9 c v;simp only[ag] at g y;tauto
 rw[iT,aP,aP,bB] at w;have a:U.card.choose (U.card-j)<=b^(t-j+1):=
    (fd ..).trans ((gv hu _).trans
      (lN (by omega) (by omega)))
 rw[mX,<-aT,<-pow_succ'];exact_mod_cast w.trans (ig a (fd ..))
lemma tU (h:bs n b x)(hr:85*n<=100*R.card)(hu:U.card<=b)
 (tb:t<=b) (jt:j<=t):
 ((tT R U t j).card:Real)<=(R.powersetCard t).card*bE n (-999/1000)^j:=by
 have bn:1000*b<=n:=by exact_mod_cast (bw h).2.2.1
 have zp:0<=bE n (-999/1000):=by unfold bE;positivity
 have a:(U.card:Real)*t<=bE n (-999/1000)*((R.card+1-j:Nat):Real):=by
   have w:((n+1-j:Nat):Real)<=2*((R.card+1-j:Nat):Real):=by
     exact_mod_cast (by omega:n+1-j<=2*(R.card+1-j))
   apply aM (b:=(b:Real)*b) (by gcongr)
   linarith only[boundD h (jt.trans tb),bj w zp,bH (b:Real)]
 have s:=lL (R:=R) (t:=t) U (l:=j) (by omega) zp a
 rw[jM] at s;exact aM (P3 (aC λ V i=>O7
   ⟨(O6 i).1,(O6 i).2.ge⟩)) s
def oC (n b m t:Nat):=nu m t*bE n (-299/100)+b*bE n (-997/1000)
lemma xv (h:bs n b x)(hr:85*n<=100*R.card)(hu:U.card<=b)
 (tb:t<=b) (bt:b<=t+1) (lo:3<=j) (hi:j<t):
 (tT R U t j).card*eo t j<=oC n b R.card t:=by
 have np:(0:Real)<n:=by linarith[(bw h).1]
 have bp:(0:Real)<b:=P7 (by omega)
 have cp:0<=eo t j:=by unfold eo cx;positivity
 unfold oC;rcases jC (2*j) b with l|l
 · refine(aW (tU h hr hu tb hi.le) cp).trans (fG ?_
     (by unfold bE;positivity))
   rw[aP,eo,nu];unfold cx;rw[show ∀ a z c v:Real,a*z*(c*v)=a*c*(z*v) by intros;ring]
   apply bj _ (by positivity)
   unfold bE;apply(fD (by positivity) (by positivity)).mp
   rw[fj (by positivity) (by positivity),hL,eX np,eX np,
    eX (by norm_num:(0:Real)<2)]
   linarith only[K3 h lo l]
 refine(aW (wI hu bt (by omega) R j) cp).trans
   (eS (by unfold nu bE;positivity) ?_)
 rw[aT];apply bj _ bp.le;unfold eo cx bE;apply(fD (by positivity) (by positivity)).mp
 rw[fj (by positivity) (by positivity),hL,fj bp.ne' np.ne',
    fj (by positivity) (by positivity),eX np,eX (by norm_num:(0:Real)<2),
    eX (by norm_num:(0:Real)<2),gX hi.le]
 linarith only[Kj h l hi bt]
lemma vC (A:Mo n)(U V:aG n)(a:p A {V}<=4*cx t):
 p A ({U}∪{V})<=4*p A {U}*eo t (V∩U).card:=by
 let j:=(V∩U).card;let k:=(D A {U}∩D A {V}).card;have h:p A ({U}∪{V})=2^k*(p A {U}*p A {V}):=by
   rw[p,p,p,e3];unfold cI pwr k;rw[eZ,eZ,eZ,<-mul_inv,<-cr,<-cA,cr];field_simp
 have e:k<=j.choose 2:=by
   have w:D A {U}∩D A {V}⊆aI (V∩U):=by
     simp only[c8];intro z i;simp only[aY,ag,aR,aI,ah,gK] at i ⊢;tauto
   exact(aC w).trans_eq (e6 rfl)
 rw[h];have z:(2:Real)^k<=2^d j:=by rw[d,fH];exact fT (by norm_num) e
 refine(bk z (bj a (pp ..).le) (ak (pp ..).le (pp ..).le) (by positivity)).trans_eq ?_
 unfold eo j;ring
set_option maxHeartbeats 2000000 in
lemma I5 {Y:Mo n}(h:bs n b x)(hr:85*n<=100*R.card)(hu:U.card<=b)
 (tb:t<=b) (bt:b<=t+1) (s:Y⊆R.powersetCard t)
 (hp:∀ V∈Y,p A {V}<=4*cx t):
 (∑ V∈Y with 3<=(V∩U).card∧(V∩U).card<t,p A ({U}∪{V}))<=
 (b:Real)*(4*p A {U}*oC n b R.card t):=by
 let L:=Y.filter (λ V=>3<=(V∩U).card∧(V∩U).card<t);have f (V) (hv:V∈L):(V∩U).card∈Ico 3 t:=mem_Ico.mpr (O6 hv).2;rw[<-hH (g:=λ V=>(V∩U).card) f];refine aM (b:=∑ _∈Ico 3 t,4*p A {U}*oC n b R.card t)
   (aE λ j hj=>?_) ?_
 · obtain⟨a,d⟩:=mem_Ico.mp hj
   have z:=bj (xv h hr hu tb bt a d) (ak (by norm_num: (0:Real)<=4) (pp A {U}).le)
   let X:=L.filter (λ V=>(V∩U).card=j);have m:X⊆tT R U t j:=λ V i=>O7
     ⟨s (O6 (O6 i).1).1,(O6 i).2⟩
   refine aM (b:=∑ _∈X,4*p A {U}*eo t j) (aE ?_) ?_
   · intro V i
     have o:=vC A U V (hp V (O6 (O6 i).1).1)
     rwa[(O6 i).2] at o
   rw[M3,aD];have:=pp A {U};refine(aW (P3 (aC m)) (by unfold eo cx;positivity)).trans ?_
   linarith only[z]
 rw[M3,aD,mC];have:=pp A {U};exact aW (P3 (by omega)) (by unfold oC nu bE;positivity)
def rP (m t n:Nat):=8*nu m t*bE n (-999/1000)^2
lemma Kk {Y:Mo n}(h:bs n b x)(hr:85*n<=100*R.card)(hu:U.card<=b)
 (tb:t<=b) (ht:2<=t) (s:Y⊆R.powersetCard t)
 (hp:∀ V∈Y,p A {V}<=4*cx t):
 (∑ V∈Y with (V∩U).card=2,p A ({U}∪{V}))<=p A {U}*rP R.card t n:=by
 let X:=Y.filter λ V=>(V∩U).card=2;have m:X⊆tT R U t 2:=λ V i=>O7 ⟨s (O6 i).1,(O6 i).2⟩;have v:=(P3 (aC m)).trans (tU h hr hu tb ht);rw[aP] at v;refine aM (b:=∑ _∈X,4*p A {U}*eo t 2) (aE ?_) ?_
 · intro V i
   have o:=vC A U V (hp V (O6 i).1)
   rwa[(O6 i).2] at o
 rw[M3,aD];have:=pp A {U};refine(aW v (by unfold eo cx;positivity)).trans_eq ?_
 rw[eo,show d 2=1 by norm_num[d],rpow_one]
 unfold rP nu cx;ring
lemma I6 {Y:Mo n}(hu:U.card<=b)(bt:b<=t+1)(bp:1<=b)
 (s:Y⊆R.powersetCard t) (A:Mo n):
 (∑ V∈Y with (V∩U).card=t,p A ({U}∪{V}))<=b*p A {U}:=by
 let X:=Y.filter λ V=>(V∩U).card=t;have m:X⊆tT R U t t:=λ V i=>O7 ⟨s (O6 i).1,(O6 i).2⟩;have v:=(P3 (aC m)).trans (wI hu bt bp R t);simp only[tsub_self,fY,N5] at v;refine aM (b:=∑ _∈X,p A {U}) (aE ?_) ?_
 · intro V _
   rw[p,p,e3];exact bV (by unfold pwr;positivity)
      (fT (by norm_num) (aC fK))
 rw[M3,aD];exact aW v (pp ..).le
variable {g u v:Word n}{i:Test n}
lemma oI (hi:i∈v)(f:Test n->Real):
 tot v f=f i+tot (v.erase i) f:=by
 induction v with
 | nil=>simp at hi
 | cons j v ih=>
   by_cases h:j=i
   · subst j;simp[cons]
   rw[cons,lO (by simp[h]),cons,ih ((nD.mp hi).resolve_left (Ne.symm h))]
   ring
lemma x5 (hi:i∈v)(A S:Mo n):
 c4 A S v=c4 A S [i]+c4 A S (v.erase i):=by
 induction v with
 | nil=>simp at hi
 | cons j v ih=>
   by_cases h:j=i
   · subst j;rw[ol];simp
   rw[ol,lO (by simp[h]),ol A S (v.erase i) j,
     ih ((nD.mp hi).resolve_left (Ne.symm h))]
   ring
lemma tV (hi:i∈g)(A:Mo n):0<=rem A g i:=by
 rw[rem,x5 hi,add_sub_cancel_left];exact gW λ a h=>by
   obtain⟨j,_,rfl⟩:=R0 h;exact ak j.lo (pp ..).le
def m6 (A:Mo n)(g:Word n)(up:Bool)(i j:Test n):=
 let S:Mo n:={i.U}∪{j.U}
 if c6 A {i.U} j then 0 else
 i.a*j.a*min (p A S) (if up then residual A i.U j.U+
   p A {i.U}*rem A g j+p A {j.U}*rem A g i
   else c4 A S g-c4 A S [i]-c4 A S [j])
lemma Km (A:Mo n)(up:Bool){j:Test n}(hi:i∈g)(hj:j∈g):
 (if up then Kt A g up i j-pY A i j else -(Kt A g up i j-pY A i j))<=
 m6 A g up i j:=by
 by_cases h:c6 A {i.U} j
 · have y:=R5 h
   simp[m6,h,Kt,row,rf,y]
 have ap:=ak i.lo j.lo;cases up
 · simp only[m6,h,if_false,Bool.false_eq_true,neg_sub]
   refine(xk A g i j h).trans (bj (N7 ?_ ?_) ap)
   · exact eD _ (fO ..)
   unfold two;dsimp only;exact sub_le_comm.mp (fy ..)
 simp only[m6,h,if_false,if_true,mul_min_of_nonneg _ _ ap];apply N7
 · simp only[Kt,row,h,if_false,if_true]
   linarith only[xu A i j,bj (ak (show 0<=low A g i from fO ..)
       (show 0<=low A g j from fO ..)) ap]
 have e:=yM A g i j h (tV hi A) (tV hj A);simp only[residual,rf,ban,N2];linarith only[e]
def x6 (A:Mo n)(g u v:Word n)(up:Bool)(i:Test n):=
 let B:=m6 A g up i
 tot u B+tot (v.erase i) B/2+
   (if up then 0 else pY A i i/2+2*(i.a*p A {i.U})^2+i.a*o0 A g i)
def og (A:Mo n)(u v:Word n)(up:Bool):=tot v (x6 A (v++u) u v up)
lemma sA (up:Bool)(v:Word n)(f h:Test n->Real)
 (a:∀ i∈v,(if up then f i else -f i)<=h i):
 (if up then tot v f else -tot v f)<=tot v h:=by
 induction v with
 | nil=>simp[tot]
 | cons i v ih=>
   have y:=ih λ j m=>a j (cB _ m);have z:=a i dP;rw[cons,cons];cases up <;> simp at y z ⊢ <;> linarith only[y,z]
lemma sS (A:Mo n)(u v:Word n)(up:Bool):
 (if up then rh A u v up else -rh A u v up)<=og A u v up:=by
 let g:=v++u;apply sA;intro i hi;have mi:i∈g:=P5 (.inl hi);let E:=λ j=>Kt A g up i j-pY A i j;have w (t:Word n) (s:∀ j∈t,j∈g):
     (if up then tot t E else -tot t E)<=tot t (m6 A g up i):=
   sA up t _ _ λ j h=>Km A up mi (s j h)
 have x:=w u λ j m=>P5 (.inr m);have y:=w (v.erase i) λ j m=>P5 (.inl (iI m));have z:=oI hi E;cases up <;> simp only[extra,x6,g,E,Bool.false_eq_true,if_false,if_true] at x y z ⊢ <;>
    linarith only[x,y,z,xu A i i]
lemma xw (A B F L:Mo n){r:Nat}(h:(D A B∩D A F).card<=r):
 p A ((B∪F)∪L)*p A L<=2^r*p A (B∪L)*p A (F∪L):=by
 let X:=D A B;let Y:=D A F;let Z:=D A L;have s:(X∪Z)∩(Y∪Z)⊆(X∩Y)∪Z:=by intro e;simp;tauto
 have m:=cA (X∪Z) (Y∪Z);rw[show(X∪Z)∪(Y∪Z)=(X∪Y)∪Z by ext;simp] at m
 have z:=(aC s).trans (dK ..);change (X∩Y).card<=r at h;have k:(X∪Z).card+(Y∪Z).card<=(X∪Y∪Z).card+Z.card+r:=by omega
 simp only[p,cI,e3,pwr,eZ];rw[<-mul_inv,aT,<-mul_inv,<-cr,<-cr];have y:=fT (by norm_num:(1:Real)<=2) k
 rw[cr _ _ r] at y;rw[<-es,<-eZ,iJ (by positivity) (by positivity)]
 simpa[cY] using y
lemma tq (a:bs n b x)(j:Nat):
 bE n (-(j:Real)/1000)*aV n^j=1:=by
 have np:(0:Real)<n:=by linarith[(bw a).1]
 rw[cW];unfold bE;rw[<-hN np]
 ring_nf
 norm_num
lemma K4 (a:bs n b x){w:Real}{m e:Nat}
 (wp:0<=w) (ws:w*aV n^e<=1) (_e8:e<=800)
 (mw:w*nu M t<=aV n^(1000+m)) (em:m+e<=900):
 w*(b*4*oC n b M t)*aV n^(990+e)<=1 ∧
 w*rP M t n*aV n^(990-m)<=1:=by
 let T:=aV n;have p:1000<=T:=a.small.2.2.2;have tp:0<T:=by linarith
 have y:1<=T:=by linarith
 have z:(b:Real)<=T:=a.small.2.1;have v:0<=nu M t:=by unfold nu;positivity
 have n1:bE n (-299/100)*T^2990=1:=by
   have h:=tq a 2990;norm_num at h ⊢;exact h
 have n2:bE n (-997/1000)*T^997=1:=by simpa using tq a 997
 have n3:bE n (-999/1000)*T^999=1:=by simpa using tq a 999
 change w*T^e<=1 at ws;change w*nu M t<=T^(1000+m) at mw;constructor
 · have r:4*b*(w*nu M t)*T^(990+e)*bE n (-299/100)<=1/2:=by
     rw[<-n1,cY (bE ..),O3];apply aW _ (by unfold bE;positivity)
     refine(aW (bk (bj z (by norm_num:(0:Real)<=4)) mw
       (by positivity) (by positivity)) (by positivity)).trans ?_
     rw[aT 4,<-pow_succ',aT 4,<-cr];linarith only[a8 p (show 1000+m+1+(990+e)<2990 by omega),
       show 0<=T^(1000+m+1+(990+e)) by positivity]
   have s:4*(b:Real)^2*(w*T^e)*T^990*bE n (-997/1000)<=1/2:=by
     rw[<-n2,cY (bE ..),O3];apply aW _ (by unfold bE;positivity)
     refine(aW (bk (bj (kI (O4 b) z 2) (by norm_num:(0:Real)<=4)) ws
       (by positivity) (by positivity)) (by positivity)).trans ?_
     linarith only[a8 p (by decide:992<997),show 0<=T^992 by positivity]
   rw[oC,cr];rw[cr] at r;unfold T at r s;linarith only[r,s]
 have r:8*(w*nu M t)*T^(990-m)*bE n (-999/1000)^2<=1:=by
   rw[<-one_pow 2,<-n3,mX,cY (bE .. ^ 2)];apply aW _ (bH _);refine(aW (bj mw (by norm_num:(0:Real)<=8)) (by positivity)).trans ?_
   rw[aT,<-cr,<-lC];linarith only[a8 p (show 1000+m+(990-m)<999*2 by omega),
     show 0<=T^(1000+m+(990-m)) by positivity]
 unfold rP;unfold T at r;linarith only[r]
lemma C7 {Y:Mo n}(h:bs n b x)(hr:85*n<=100*R.card)(hu:U.card<=b)
 (tb:t<=b) (bt:b<=t+1) (ht:2<=t) (s:Y⊆R.powersetCard t)
 (hp:∀ V∈Y,p A {V}<=4*cx t) {w:Real} {m d:Nat}
 (wp:0<=w) (ws:w*aV n^d<=1) (e8:d<=800)
 (mw:w*nu R.card t<=aV n^(1000+m)) (em:m+d<=900):
 let j:=λ V:aG n=>(V∩U).card
 w*(∑ V∈Y with 3<=j V∧j V<t,p A ({U}∪{V}))*aV n^(990+d)<=p A {U}∧
 w*(∑ V∈Y with j V=2,p A ({U}∪{V}))*aV n^(990-m)<=p A {U}:=by
 intro j;obtain⟨y,z⟩:=K4 h wp ws e8 mw em;have pp':=(pp A {U}).le;have tp:0<=aV n:=by linarith[h.small.2.2.2]
 constructor
 · refine(aW (bj (I5 h hr hu tb bt s hp) wp) (by positivity)).trans ?_
   linarith only[bj y pp']
 refine(aW (bj (Kk h hr hu tb ht s hp) wp) (by positivity)).trans ?_
 linarith only[bj z pp']
lemma wJ {j:Test n}(hi:i∈g)(hj:j∈g.erase i)(a:¬c6 A {i.U} j):
 let S:Mo n:={i.U}∪{j.U}
 m6 A g false i j=i.a*j.a*min (p A S) (c4 A S ((g.erase i).erase j)):=by
 intro S;have e:c4 A S g-c4 A S [i]-c4 A S [j]=c4 A S ((g.erase i).erase j):=by
   rw[x5 hi,x5 hj];ring
 simp only[m6,a,if_false,Bool.false_eq_true];unfold S at e;rw[e]
lemma yS (A H:Mo n)(u v w:Word n):
 rh A u w true-rh H u v false<=og A u w true+og H u v false:=by
 have y:=sS A u w true;have z:=sS H u v false;simp only[Bool.false_eq_true,if_true,if_false] at y z;linarith only[y,z]
def interactions:=Reg λ n b x=>∀ k (H:Mo n),kU n k->(dE b H).Nonempty ->
 996/1000<x->∀ M K r,fQ b k (x-1) H M K r->
 let c:=b-1
 let q:=if x-1<=46/100 then (r c:Real)/nu M c else 0
 let h:=2*(q*nu M c*d c-dD c r)/d M
 let T:=dA b k (x-1) H M K r
 ∀ i∈T.C,∀ u∈T.C,¬T.near i u -> d5 b H (i.2∪u.2)->
 let U:=pw (c7 b H q 1 i) (c7 b H q 1 u)
 let Z:=i.2∪u.2
 let v:=b9 b H Z (λ e=>h*U.w e)
 let m:=a7 H Z v
 let y:=f5 H Z v
 let w:=(U.ts++m).filter (c5 c H i.2 u.2)
 og (H∪Z) y w true+og H y m false<=
   vA b H Z (cC i.1) (cC u.1) q+1/2000
set_option maxHeartbeats 1500000 in
lemma assemble (p:interactions):want:=by
 filter_upwards[p] with n y
 intro b x a k H hk hf hx M K r t c q T i mi u mu far vi;have eq:q=(r c:Real)/nu M c∨q=0:=by unfold q;split <;> simp
 have ok (i:gS n) (w:i∈T.C):
     (cC i.1).card=M∧i.2∈dF (cC i.1) K c r∧iU b H i.2:=
   ⟨(O6 (O6 w).2.1).2.1,(O6 w).2.2⟩
 obtain⟨er,j,_⟩:=ok i mi;obtain⟨ew,l,_⟩:=ok u mu;exact⟨mass_holds a hx hf t i u mi mu eq,linear_holds a hx hf t i u mi mu,
   (yS _ _ _ _ _).trans ((y b x a k H hk hf hx M K r t i mi u mu far vi).trans
      (vB a hx hf t j l er ew))⟩
lemma Kn {Y:Mo n}(a:bs n b x)(hb:3<=b)(g:Gd Z (aV n^2))
 (fr:aY A U⊆aY (H∪Z) univ) (s:Y⊆touched b H Z)
 (hp:∀ V∈Y,p A {V}<=4*cx b):
 (∑ V∈Y with ¬c6 A {U} (ban V)∧(V∩U).card=2,p A ({U}∪{V}))<=
  8*p A {U}*((aY A U).card*(2*bS n b*(aV n^8/n))):=by
 have y:(∑ e∈aY A U,i8 b H Z e)<=(aY A U).card*(2*bS n b*(aV n^8/n)):=by
   rw[<-aD,<-M3];apply aE;intro e i;have k:=vz (R:=univ) a (le_refl b) (by rw[bB];omega) 2
   rw[bB] at k;have bn:1000*b<=n:=by exact_mod_cast (bw a).2.2.1
   exact wG (vy (fr i)).2 hb (by omega) g (bH _) k H
 have u:=pp A {U};refine aM ?_ (bj y (by positivity))
 unfold i8;rw[fE,M4];refine aM ?_ (ao ((show Y.filter (λ V=>¬c6 A {U} (ban V)∧(V∩U).card=2)⊆Y from aJ ..).trans s)
   (λ _ _ _=>ak (by positivity) (M6 λ _ _=>i7 ..)))
 apply aE;intro V i;obtain⟨m,h,l⟩:=O6 i;obtain⟨e,r,t⟩:=S5 h;rw[c8] at r t;have j:e∈aY H V:=P1
   ⟨(P0 t).1,(P0 (vy (fr r)).1).2⟩
 have w:=vC A U V (hp V m);rw[l,eo,show d 2=1 by norm_num[d],rpow_one] at w
 refine w.trans (aM ?_ (bj (gD
    (f:=λ e=>edge H (ban V) e) (λ _ _=>i7 ..) r) (by positivity)))
 simp only[edge,c8,ban,show p H {V}=cI (aY H V) by rw[p,c8],j,if_true,N2]
 have o:cx b<=cI (aY H V):=by
   rw[fS (O8 (ob (O6 (s m)).1).1).2];exact bV (by unfold pwr;positivity)
      (fT (by norm_num) (aC aO))
 linarith only[bj o u.le]
lemma K5 {j:Test n}(A:Mo n)(up:Bool)(hi:i∈g)(hj:j∈g.erase i):
 0<=m6 A g up i j:=by
 by_cases a:c6 A {i.U} j
 · simp[m6,a]
 cases up
 · rw[wJ hi hj a]
   refine ak (ak i.lo j.lo) (N7 (pp ..).le ?_);exact gW λ z h=>by
     obtain⟨t,_,rfl⟩:=R0 h;exact ak t.lo (pp ..).le
 simp only[m6,a,if_false,if_true];exact ak (ak i.lo j.lo) (N7 (pp ..).le
   (dX (dX (wH ..) (ak (pp ..).le
     (tV (iI hj) A))) (ak (pp ..).le (tV hi A))))
end
end OMA.S_erdos_1156.PlantCalc.Avoid.Duo
end

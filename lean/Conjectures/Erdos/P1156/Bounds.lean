import Conjectures.Erdos.P1156.Regular

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace P1156NamesBounds
alias hO := add_zero
alias bW := div_le_iff₀
alias bI := div_mul_cancel₀
alias kL := div_pos
alias bA := if_neg
alias aZ := if_pos
alias ej := le_add_of_nonneg_left
alias bJ := le_add_of_nonneg_right
alias dC := le_div_iff₀
alias gy := le_mul_of_one_le_right
alias gN := le_of_eq
alias jC := le_total
alias aM := le_trans
alias jI := lt_of_not_ge
alias mM := min_eq_right
alias gC := min_le_left
alias eV := mul_add
alias aT := mul_assoc
alias cY := mul_comm
alias hJ := mul_div_assoc
alias gZ := mul_div_cancel₀
alias bk := mul_le_mul
alias eT := mul_le_of_le_one_right
alias dZ := mul_left_comm
alias ak := mul_nonneg
alias mX := mul_pow
alias mB := mul_sub
alias ei := mul_zero
alias aD := nsmul_eq_mul
alias eZ := one_div
alias bV := one_div_le_one_div_of_le
alias fW := one_le_pow₀
alias iL := pow_nonneg
alias jO := pow_one
alias jE := pow_pos
alias iK := pow_succ
alias bH := sq_nonneg
alias eD := sub_le_self
alias nI := sub_mul
alias jF := true_and
alias eL := zero_mul
alias bZ := congrArg
alias cr := pow_add
alias cK := abs_of_nonneg
alias du := div_mul_eq_mul_div
alias dQ := mul_le_of_le_one_left
alias dX := add_nonneg
alias es := div_eq_mul_inv
alias eK := min_le_right
alias eO := min_eq_left
alias eS := le_add_of_nonneg_of_le
alias fy := le_max_right
alias fG := le_add_of_le_of_nonneg
alias fI := abs_nonneg
alias fO := le_max_left
alias fU := mul_nonpos_of_nonpos_of_nonneg
alias fY := pow_zero
alias ik := mul_right_comm
alias ir := zero_add
alias ix := le_self_pow₀
alias iG := sub_le_sub_left
alias iJ := div_le_div_iff₀
alias iV := le_of_not_ge
alias jq := add_mul
alias jD := inv_mul_eq_div
alias jP := neg_mul
alias kF := sub_le_sub
alias kP := le_sub_iff_add_le
alias kV := add_comm
alias lC := pow_mul
alias lE := two_mul
alias lG := abs_mul
alias lQ := mul_pos
alias mA := div_pow
alias mG := add_div
alias mH := mul_neg
alias nr := and_comm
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
alias Kf := Finset.abs_sum_le_sum_abs
alias Kl := div_nonneg
alias Kp := zero_lt_one
alias Kv := sub_nonneg
alias Ld := abs_le
alias K := le_trans
alias Et := le_of_le_of_eq
alias Pq := zero_le_two
alias Pr := le_rfl
alias Pt := zero_le_one
alias PA := one_le_two
alias PB := div_le_div_of_nonneg_right
alias PC := div_le_div_of_nonneg_left
alias PD := one_mul
alias PE := mul_one
alias PG := add_le_add
alias PJ := le_antisymm
abbrev X := Nat
abbrev F := Real
alias Ja := zero_lt_two
end P1156NamesBounds

namespace OMA.S_erdos_1156
open Finset renaming card_biUnion->iC,card_biUnion_le->ek,card_eq_zero->gx,card_fin->bB,card_image_le->iX,card_insert_of_notMem->dR,card_le_card->aC,card_le_card_of_injOn->lI,card_le_univ->gA,card_pair->kZ,card_pos->cZ,card_powersetCard->aP,card_product->iT,card_sdiff_of_subset->dV,card_singleton->gj,disjoint_iff_inter_eq_empty->aQ,disjoint_left->bg,eq_of_subset_of_card_le->aL,ext_iff->dO,filter_subset->aJ,insert_subset->iH,inter_subset_left->aN,inter_subset_right->cO,mem_biUnion->bN,mem_filter->ac,mem_image->bG,mem_image_of_mem->hS,mem_insert->gM,mem_powerset->gw,mem_powersetCard->ah,mem_product->gJ,mem_range->ky,mem_sdiff->ag,mem_singleton->eg,mem_singleton_self->jy,mem_union->bF,mem_univ->hR,not_nonempty_iff_eq_empty->gT,sdiff_subset->aO,sdiff_subset_sdiff->dk,sdiff_union_of_subset->jL,single_le_sum->gD,singleton_subset_iff->dJ,subset_biUnion_of_mem->gQ,subset_union_left->fK,subset_union_right->gP,subset_univ->bT,sum_add_distrib->aH,sum_boole->jM,sum_comm->fE,sum_congr->aX,sum_div->lS,sum_fiberwise_of_maps_to->hH,sum_filter->bv,sum_le_sum->aE,sum_le_sum_of_subset_of_nonneg->ao,sum_sub_distrib->bC,union_subset->mN
open Fintype renaming card->iE,card_fin->kW
open Nat renaming add_sub_cancel->kA,add_sub_of_le->kN,card_Icc->lq,cast_add->dI,cast_choose_two->cG,cast_le->aB,cast_mul->ku,cast_one->kj,cast_pos->eJ,cast_sub->gX,cast_succ->nB,cast_sum->fu,choose_le_pow->fd,choose_pos->fF,choose_succ_right_eq->fX,le_succ->mQ,mul_le_mul->ig,mul_le_mul_left->eI,mul_le_mul_right->lM,one_le_cast->mR,sub_le->cJ,zero_le->lK
open Filter Classical
open Real renaming exp_add->lB,exp_neg->nh,exp_pos->iB,log_div->ko,log_exp->nj,log_le_log->gL,log_le_log_iff->fD,log_le_sub_one_of_pos->cX,log_mul->fj,log_nonneg->lA,log_pow->hL,log_rpow->eX,log_two_gt_d9->gG,log_two_lt_d9->hI,rpow_add->hN,rpow_natCast->fH,rpow_pos_of_pos->jX
open Set renaming MapsTo->lX
open P1156NamesBounds (hO bW bI kL bA aZ ej bJ dC gy gN jC aM jI mM gC eV aT cY hJ gZ bk eT dZ ak mX mB ei aD eZ bV fW iL jO jE iK bH eD nI jF eL)
noncomputable section
variable {n:ℕ}
open Finset
open OMA.S_erdos_1156 renaming Graph->T9,Block->U0,Fam->U2,family->U3,RangeOK->U4,tiny->U5,powN->U6,pairs->U7,inside->U8,unionV->U9,leftV->V0,castNN->V2,proper->V3,indep->V4,fibers->V5,pwr->V6
section
open Real
variable {H J:Fam n} {b j k:ℕ} {x:ℝ}
lemma thinWindow (h:U4 n b x)(hx:x<=996/1000)(hk:Base n k)
   (a:VarOK n b):pr n (λ G=>Middle b k (U3 b G))<=3/tiny n:=by
 let B:=λ G:T9 n=>if Middle b k (U3 b G) then (1:Real) else 0
 have m:0 < nu n b:=by linarith only[(nuSize h).2.2.2.2.1]
 have size (H:U2 n):(tiny n*ramp b k H)^2<=nu n b:=by
   have nn:=(nuSize h).1
   have y:0<=thinT n:=by unfold thinT U6;positivity
   have t:=h.small.2.2.2
   have d':4*tiny n<=U5 n^2:=by nlinarith only[t]
   have r:0<=ramp b k H:=le_min (by linarith) (le_max_left _ _)
   have w:tiny n*ramp b k H<=thinT n*U5 n^2:=by
     unfold ramp
     linarith only[mulL (gC (4*thinT n) (max 0 (sparseD b k H+2*thinT n))) (show 0≤tiny n by linarith),
       mulL d' y]
   refine(powL (by positivity) w 2).trans ?_
   rw[h.mean,tiny_pow]
   unfold thinT U6
   rw[<-hN (by linarith:(0:Real) < n),<-rpow_mul_natCast (V2 n)]
   exact expInc (by linarith) (by push_cast;linarith only[h.lo])
 let V:=λ G:T9 n=>((U3 b G).card:Real)-nu n b
 have r:nu n b*(∑ G:T9 n,B G) <=
     2*∑ G:T9 n,V G*ramp b k (U3 b G):=by
   have f:Monotone (ramp (n:=n) b k):=λ _ _ e=>
     min_le_min le_rfl (max_le_max le_rfl (add_le_add (sparseMono b k e) le_rfl))
   refine aM ?_ (mulL
     (sizeBias n b _ f _ λ _=>gC (4*thinT n) _) (by norm_num))
   rw[mul_sum,mul_sum]
   refine aE λ G _=>?_
   rw[<-μeq]
   unfold B
   linarith only[mulL (rise h hx hk (U3 b G)) (coinPos b).le]
 have g:(2*tiny n)*(∑ G:T9 n,V G*ramp b k (U3 b G)) <=
     (∑ G:T9 n,(V G)^2)+iE (T9 n)*nu n b:=by
   have e:(iE (T9 n):Real)*nu n b=∑ _:T9 n,nu n b:=by simp
   rw[e,mul_sum,<-aH]
   exact aE λ G _=>by
     nlinarith only[size (U3 b G),bH (V G-tiny n*ramp b k (U3 b G))]
 change (∑ G:T9 n,(V G)^2)<=_ at a
 change num univ (λ G=>Middle b k (U3 b G))/_<=_
 rw[L7]
 apply(bW (by positivity:(0:Real)< iE (T9 n))).mpr
 rw[div_mul_eq_mul_div,le_div_iff₀ (show 0<tiny n by linarith only[h.small.2.2.2])]
 apply cancelL _ m
 unfold B at r
 linarith only[mulL r (show 0≤tiny n by linarith only[h.small.2.2.2]),g,a,ak (V2 (α:=Real) (iE (T9 n))) m.le]
lemma rareScaled (rate : ℝ) (P:T9 n->Prop)(Z:T9 n->Real)(t:Real)(ht:0 < t)
   (pos:∀ G,0<=Z G) (s:∀ G,P G->t<=Z G)
   (u:(∑ G,Z G)<=iE (T9 n)*t*rate):pr n P<=rate:=by
 have e:num univ P*t<=∑ G,Z G:=by
   rw[L7,sum_mul]
   apply aE
   intro G _
   split
   · rw[one_mul];apply s;assumption
   rw[eL];apply pos
 apply(bW (by positivity:(0:Real)< iE (T9 n))).mpr
 exact cancelR (e.trans (by linarith only[u])) ht
end
end
end OMA.S_erdos_1156
section
open OMA.S_erdos_1156 renaming Fam->Mo
open Finset renaming mem_filter->ac,mem_sdiff->ag,mem_powersetCard->ah,sum_le_sum_of_subset_of_nonneg->ao,card_le_card->aC,sum_le_sum->aE,sum_add_distrib->aH,filter_subset->aJ,eq_of_subset_of_card_le->aL,inter_subset_left->aN,sdiff_subset->aO,card_powersetCard->aP,disjoint_iff_inter_eq_empty->aQ,mem_inter->aR,sum_congr->aX,disjoint_left->bg,sum_filter->bv,card_fin->bB,sum_sub_distrib->bC,powersetCard_mono->bD,mem_union->bF,mem_image->bG,mem_biUnion->bN,card_sdiff_add_card_inter->bO,subset_univ->bT,union_biUnion->bX,sdiff_eq_self_of_disjoint->cj,card_union_add_card_inter->cA,not_disjoint_iff->cD,mem_union_right->cF,inter_subset_right->cO,card_union_of_disjoint->cQ,inter_comm->cU,card_pos->cZ,sdiff_subset_sdiff->dk,mem_union_left->dG,induction_on->dH,singleton_subset_iff->dJ,card_union_le->dK,ext_iff->dO,card_insert_of_notMem->dR,sum_subset->dT,card_sdiff_of_subset->dV,card_empty->dY,mem_singleton->eg,card_biUnion_le->ek,card_erase_of_mem->eB,sdiff_eq_empty_iff_subset->eE,filter_mem_eq_inter->eH,not_disjoint_iff_nonempty_inter->eM,disjoint_union_right->eQ,inter_subset_inter->eR,mem_erase->eW,card_image_of_injOn->eY,mem_Icc->fo,subset_insert->fC,sum_comm->fE,inter_eq_right->fJ,subset_union_left->fK,sum_union_inter->fP,erase_subset->fV,sum_filter_add_sum_filter_not->gi,card_singleton->gj,mem_powerset->gw,card_eq_zero->gx,card_le_univ->gA,single_le_sum->gD,sum_eq_zero->gF,mem_product->gJ,subset_inter_iff->gK,mem_insert->gM,subset_union_right->gP,subset_biUnion_of_mem->gQ,not_nonempty_iff_eq_empty->gT,sum_image->gV,sum_fiberwise_of_maps_to->hH,mem_univ->hR,mem_image_of_mem->hS,sum_sdiff->io,card_biUnion->iC,insert_subset->iH,sum_eq_single_of_mem->iO,card_le_one->iQ,card_product->iT,card_image_le->iX,mem_insert_self->iZ,sum_neg_distrib->jn,mem_singleton_self->jy,subset_iff->jB,card_filter_le->jG,card_filter_add_card_filter_not->jJ,sdiff_union_of_subset->jL,sum_boole->jM,filter_subset_filter->jS,empty_subset->kq,insert_erase->kv,mem_range->ky,prod_const->kB,sdiff_sdiff_eq_self->kE,card_sdiff->kH,eq_empty_of_forall_notMem->kK,mem_insert_of_mem->kM,card_univ->kT,sum_union->kX,card_pair->kZ,card_le_card_of_injOn->lI,sum_div->lS,prod_pow_eq_pow_sum->lU,sum_pos->mh,notMem_erase->mE,union_subset->mN,card->mP
open Fintype renaming card->iE,card_fin->kW
open List renaming mem_append->aF,mem_filter->aK,mem_toFinset->bx,mem_map->ck,mem_cons_of_mem->cB,filter_append->dB,sum_toFinset->dL,mem_cons_self->dP,cons_append->fA,mem_append_left->gq,map_cons->gH,sum_cons->gI,sum_nonneg->gW,nodup_append->hE,mem_of_mem_erase->iI,filter_filter->jz,nil_append->jY,map_map->kx,prod_toFinset->kG,append_assoc->kO,filter_true->lh,sum_eq_zero->li,nodup_cons->lH,mem_append_right->lJ,erase_cons_tail->lO,map_congr_left->lV,filter_eq_self->lW,filter_cons->mO,map_append->mV,sum_append->mW,mem_cons->nD,map->nO
open Nat renaming cast_le->aB,cast_choose_two->cG,choose_le_choose->cH,sub_le->cJ,choose->cS,cast_add->dI,mul_le_mul_left->eI,cast_pos->eJ,choose_le_pow->fd,cast_sum->fu,choose_pos->fF,eq_zero_of_not_pos->fN,choose_succ_right_eq->fX,choose_succ_succ->fZ,pow_le_pow_left->gv,cast_zero->gE,cast_sub->gX,choose_mul->hZ,mul_le_mul->ig,choose_eq_zero_of_lt->iW,pos_of_ne_zero->jA,factorial_mul_descFactorial->jK,choose_one_right->jT,choose_symm->jV,pow_sub_le_descFactorial->jW,add_le_add_left->jZ,cast_one->kj,cast_mul->ku,add_sub_cancel->kA,add_le_add->kD,add_sub_of_le->kN,descFactorial_le_pow->kQ,factorial->kR,card_Icc->lq,le_mul_of_pos_left->lD,zero_le->lK,mul_le_mul_right->lM,pow_le_pow_right->lN,card_Ico->mC,lt_succ_of_le->mJ,le_of_lt_succ->mL,le_succ->mQ,one_le_cast->mR,cast_succ->nB,sub_self->nG
open OMA.S_erdos_1156 renaming inside->aA,Block->aG,pairs->aI,tiny->aV,mulR->aW,free->aY,mulL->bj,RangeOK->bs,nuSize->bw,powN->bE,theta->bS,coin->cx,leftV->cC,coinPos->cE,fair->cI,inside_sub->cR,tiny_pow->cW,denseTrial->dA,edgesIn->dD,fibers->dE,shapes->dF,largeScale->dN,Ipair->dS,localTheta->dU,family->dW,condWt->eo,disj->ev,countIn->ey,ordinary->eF,cancelR->eG,Graph->eN,unionV->fz,Profile->fB,Thick->fQ,roundBounds->fR,coinEq->fS,powR->fT,cancelL->gs,proper->gB,proper_iff->gO,admissS->gR,Item->gS,universeB->gU,tests->gY,frac->iy,exceptional->iA,partWeight->iF,admB->iU,expInc->jv,star->jN,penalty->jQ,packs->jR,indep->jU,powL->kI,bins->kJ,Base->kU,component->kY,L40_s3->lL,normalizer->lY,tokens->lZ,Thin->mI,bias->ny,linked->nA,available->nF,Params->nH,Stats->nK,capOK->nN
open Real renaming log_le_sub_one_of_pos->cX,log_rpow->eX,add_one_le_exp->fg,log_mul->fj,log_le_log_iff->fD,rpow_natCast->fH,log_two_gt_d9->gG,log_le_log->gL,log_two_lt_d9->hI,log_pow->hL,rpow_add->hN,exp_pos->iB,exp_le_one_iff->jH,rpow_pos_of_pos->jX,log_div->ko,rpow_neg->kz,log_nonneg->lA,exp_add->lB,log_inv->lF,exp_sum->my,rpow_def_of_pos->mU,log_one->mY,exp_neg->nh,log_exp->nj,one_le_exp_iff->nx,exp_zero->nL
open Set renaming InjOn->gr,MapsTo->lX,Icc->nJ
open P1156NamesBounds (ak aD aM aT aZ bk bA bH bI bJ bV bW bZ cr cK cY du dC dQ dX dZ ei ej es eD eK eL eO eS eT eV eZ fy fG fI fO fU fW fY gy gC gN gZ hJ hO ik ir ix iG iJ iK iL iV jq jC jD jE jF jI jO jP kF kL kP kV lC lE lG lQ mA mB mG mH mM mX nr nI)
open Finset renaming sum_const->M3,mul_sum->M4,sum_mul->M5,sum_nonneg->M6,mem_Icc->M7
open P1156NamesBounds (M9 N1 N2 N3 N4 N5 N6 N7 N8 N9 O1 O2 O3)
open OMA.S_erdos_1156 renaming castNN->O4,clean->O5
namespace OMA.S_erdos_1156.Nw
open Filter Classical Finset Real
noncomputable section
variable {n b : ℕ} {x : ℝ}
set_option maxRecDepth 24576 in
lemma scaledUpper (h:bs n b x)(k:Nat):
 160*(∑ G:eN n,flow b (F b k x) (dW b G))<=
 iE (eN n)*aV n^979:=by
 have t:=h.small.2.2.2;have p:0<aV n:=by linarith
 have v:1<=aV n:=by linarith
 have nn:=(bw h).1;have y:nu n b<=aV n^1512:=by
   rw[cW,h.mean];exact jv (by linarith) (by push_cast;linarith only[h.hi])
 have g:bigT n=aV n^210:=by rw[cW];norm_num[bigT,bE]
 have size (H:Mo n):(aV n^545*F b k x H)^2<=aV n^1512:=by
   have w:0<=F b k x H:=N7 (by rw[g];positivity) (fO _ _)
   have r:F b k x H<=aV n^211:=by
     refine(gC _ _).trans ?_;rw[g,pow_succ' _ 210];exact aW (by linarith) (by positivity)
   have a:=kI (ak (iL p.le 545) w) (bj r (iL p.le 545)) 2
   rwa[<-cr,<-lC] at a
 let V:=λ G:eN n=>((dW b G).card:Real)-nu n b;have z:2*aV n^545*(∑ G:eN n,V G*F b k x (dW b G))<=
     (∑ G:eN n,(V G)^2)+iE (eN n)*aV n^1512:=by
   rw[<-kT,<-aD,<-M3,<-aH,M4];exact aE λ G _=>by
     linarith only[size (dW b G),bH (V G-aV n^545*F b k x (dW b G))]
 have s:=(Z9 n b (bw h).2.1 (F b k x) (Jy b k x) (5*bigT n)
   λ _=>gC _ _)
 have m:=variance h;change (∑ G:eN n,(V G)^2)<=_ at m;have b':1000*aV n^1512<=aV n^545*aV n^979:=by
   rw[<-cr];refine aM ?_ (fT v (show 1513<=545+979 by decide))
   rw[pow_succ' _ 1512];exact aW t (by positivity)
 have c:=O4 (α:=Real) (iE (eN n));apply gs _ (jE p 545);unfold V at z m;linarith only[z,m,bj y c,bj s (iL p.le 545),bj b' c,
   ak c (iL p.le 1512)]
set_option maxRecDepth 24576 in
lemma denseWindow (n b : ℕ) (x : ℝ) (h : RangeOK n b x) (hx : 996/1000 < x)
    (k : ℕ) (hk : Base n k) :
    pr n (fun graph => Typical b x k (family b graph) ∧
      -2*bigT n ≤ score b x k (family b graph) ∧ score b x k (family b graph) < bigT n) ≤ 1/tiny n := by
 let B:=λ G:eN n=>Typical b x k (dW b G)∧
   -2*bigT n<=score b x k (dW b G)∧score b x k (dW b G)<bigT n
 change num univ B/(iE (eN n):Real)<=1/aV n;have m:aV n^980*num univ B<=2*∑ G:eN n,flow b (F b k x) (dW b G):=by
   rw[L7,M4,M4];refine aE λ G _=>?_
   split
   next a=>
     rw[N5];simp only[B,Typical,score,bA (not_le.mpr hx)] at a;exact rise h a.1.1.2.1 rfl hx hk a.2.1 a.2.2
   rw[ei];have j (U:aG n):0<=diff (F b k x) (dW b G) U:=
     sub_nonneg.mpr (Jy b k x ((fV _ _).trans (fC _ _)))
   exact ak (by norm_num) (dX
     (ak (cE b).le (M6 λ U _=>j U)) (M6 λ U _=>j U))
 apply(bW (by positivity:(0:Real)< iE (eN n))).mpr
 have ht : 0<aV n := by linarith only[h.small.2.2.2]
 rw[div_mul_eq_mul_div,le_div_iff₀ ht,one_mul]
 apply gs _ (jE ht 979)
 have e : aV n ^ 980 = aV n ^ 979 * aV n := pow_succ _ 979
 rw[e] at m
 linarith only[m,scaledUpper h k,ak (O4 (α:=Real) (iE (eN n))) (iL ht.le 979)]
end
end OMA.S_erdos_1156.Nw
namespace OMA.S_erdos_1156.DX
open Filter Classical Real Finset
noncomputable section
open Fintype renaming equivFin->jf
open P1156NamesBounds (Kf Kl Kp Kv Ld K Et Pq Pr Pt PA PB PC PD PE PG PJ X F Ja)
open Finset renaming filter_eq_empty_iff->Gc,prod_le_prod₀->Gn,prod_one_add->Gp,prod_singleton->Gs,sum_fiberwise->Hl,univ_inter->Sh,sum_le_sum->Q,mul_sum->So,sum_nonneg->St,sum_const->Su,sum_mul->Sx,prod_nonneg->SN,univ->o,prod_insert->Xr,prod_mul_distrib->Xt
open Real renaming exp_log->Lk,one_le_rpow->Ll,exp_nat_mul->Lp,log->m,exp->Lr,exp_le_exp->Dd
open OMA.S_erdos_1156 renaming L->Le2,famSub->Lu,absent->Lz,logWt->Mc,Graph->E,Block->I,Fam->N,family->u,castNN->Du,inside->y,pairs->T,addBack->Dy,off_addBack->Dz,off_le->DB,goodPack->DG,layer->DH,coverPr->DK,prMono->DM,unionPr->DN,powN->O,fair->Y,free->J,mulR->C,off->Jr,pwr->Jk
variable {n b : ℕ} {x : ℝ} (h : RangeOK n b x)
include h
lemma halfWindow(k:X)(y:F):pr n (λ G=>¬HalfGood b k y (u b G))<=2/tiny n:=by
 let x:=(Qz h).1;refine rareScaled _ _ (QV b k (iy y)) ((n:F)^2*O n (6/100)/2) s (λ G=>St λ P _=>ak nn bn) ?_ ?_
 ·intro G i
  let H:=u b G;let p:=iy y;let r:=(n:F)^2*O n (6/100);let z:=zp b k (QW y).1 H;let l:(∑P with DG b H P,A b k p G P)<=1/2:=by
   change ¬ ZZ b k H p / 2<=∑P∈chosen b k y H,Lr (Mc b k P) at i;unfold A a;rw[<-bv,filter_comm];simp[<-lS];apply(bW z).mpr;exact Et (iV i) rg
  let m:=Qc b k (QW y).1 G;rw[<-gi o (DG b H)] at m;let t:1/2<=∑P with ¬DG b H P,A b k p G P:=by unfold H p at*;linarith
  refine K (gN (by ring:r/2=1/2*r)) (K (C t (by unfold r O;positivity)) ?_);rw[Sx]
  refine K (Q ?_) (ao (aJ ..) (λ P _ _=>ak nn bn));exact λ P g=>L (QU h ⟨G,DZ ⟨hR _,rfl⟩⟩ (Z g).2) nn
 have⟨g,pp⟩:=QW y;let a:=Qt (n:=n) (bw h).2.1 g k;let z:=QR h g pp k;unfold QV QT;simp[eV,aH];refine K (PG a (K ?_ (L z (bH (n:F))))) ?_
 ·exact gN (by simp[dZ (A ..) ((n:F)^2),<-So])
 have ht : 0 < tiny n := by linarith only[h.small.2.2.2]
 have hsmall : ((b:F)+1)^2 <= O n (3/100) := JH h
 have hbase : 1 <= O n (3/100) := Ll (QZ h).1 nm
 have hmul : tiny n*O n (3/100) <= O n (4/100) := YT h (a:=1/1000) (d:=3/100) (t:=4/100)
 have hscale : (2+((b:F)+1)^2+O n (3/100))*tiny n <= O n (6/100) := by
   linarith only[hmul,YS h (a:=4/100) (d:=6/100),C hsmall ht.le,C hbase ht.le,ht]
 rw[←mul_div_assoc,le_div_iff₀ ht]
 linarith only[L hscale (s:0<=iE (E n)*(n:F)^2)]
end
end OMA.S_erdos_1156.DX
end

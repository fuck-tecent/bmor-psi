import Conjectures.Erdos.P1156.Overlap

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace P1156NamesOverlapSums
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
end P1156NamesOverlapSums

section
open OMA.S_erdos_1156 renaming Fam->Mo
open Finset renaming mem_filter->ac,mem_sdiff->ag,mem_powersetCard->ah,sum_le_sum_of_subset_of_nonneg->ao,card_le_card->aC,sum_le_sum->aE,sum_add_distrib->aH,filter_subset->aJ,eq_of_subset_of_card_le->aL,inter_subset_left->aN,sdiff_subset->aO,card_powersetCard->aP,disjoint_iff_inter_eq_empty->aQ,mem_inter->aR,sum_congr->aX,disjoint_left->bg,sum_filter->bv,card_fin->bB,sum_sub_distrib->bC,powersetCard_mono->bD,mem_union->bF,mem_image->bG,mem_biUnion->bN,card_sdiff_add_card_inter->bO,subset_univ->bT,union_biUnion->bX,sdiff_eq_self_of_disjoint->cj,card_union_add_card_inter->cA,not_disjoint_iff->cD,mem_union_right->cF,inter_subset_right->cO,card_union_of_disjoint->cQ,inter_comm->cU,card_pos->cZ,sdiff_subset_sdiff->dk,mem_union_left->dG,induction_on->dH,singleton_subset_iff->dJ,card_union_le->dK,ext_iff->dO,card_insert_of_notMem->dR,sum_subset->dT,card_sdiff_of_subset->dV,card_empty->dY,mem_singleton->eg,card_biUnion_le->ek,card_erase_of_mem->eB,sdiff_eq_empty_iff_subset->eE,filter_mem_eq_inter->eH,not_disjoint_iff_nonempty_inter->eM,disjoint_union_right->eQ,inter_subset_inter->eR,mem_erase->eW,card_image_of_injOn->eY,mem_Icc->fo,subset_insert->fC,sum_comm->fE,inter_eq_right->fJ,subset_union_left->fK,sum_union_inter->fP,erase_subset->fV,sum_filter_add_sum_filter_not->gi,card_singleton->gj,mem_powerset->gw,card_eq_zero->gx,card_le_univ->gA,single_le_sum->gD,sum_eq_zero->gF,mem_product->gJ,subset_inter_iff->gK,mem_insert->gM,subset_union_right->gP,subset_biUnion_of_mem->gQ,not_nonempty_iff_eq_empty->gT,sum_image->gV,sum_fiberwise_of_maps_to->hH,mem_univ->hR,mem_image_of_mem->hS,sum_sdiff->io,card_biUnion->iC,insert_subset->iH,sum_eq_single_of_mem->iO,card_le_one->iQ,card_product->iT,card_image_le->iX,mem_insert_self->iZ,sum_neg_distrib->jn,mem_singleton_self->jy,subset_iff->jB,card_filter_le->jG,card_filter_add_card_filter_not->jJ,sdiff_union_of_subset->jL,sum_boole->jM,filter_subset_filter->jS,empty_subset->kq,insert_erase->kv,mem_range->ky,prod_const->kB,sdiff_sdiff_eq_self->kE,card_sdiff->kH,eq_empty_of_forall_notMem->kK,mem_insert_of_mem->kM,card_univ->kT,sum_union->kX,card_pair->kZ,card_le_card_of_injOn->lI,sum_div->lS,prod_pow_eq_pow_sum->lU,sum_pos->mh,notMem_erase->mE,union_subset->mN,card->mP
open Fintype renaming card->iE,card_fin->kW
open List renaming mem_append->aF,mem_filter->aK,mem_toFinset->bx,mem_map->ck,mem_cons_of_mem->cB,filter_append->dB,sum_toFinset->dL,mem_cons_self->dP,cons_append->fA,mem_append_left->gq,map_cons->gH,sum_cons->gI,sum_nonneg->gW,nodup_append->hE,mem_of_mem_erase->iI,filter_filter->jz,nil_append->jY,map_map->kx,prod_toFinset->kG,append_assoc->kO,filter_true->lh,sum_eq_zero->li,nodup_cons->lH,mem_append_right->lJ,erase_cons_tail->lO,map_congr_left->lV,filter_eq_self->lW,filter_cons->mO,map_append->mV,sum_append->mW,mem_cons->nD,map->nO
open Nat renaming cast_le->aB,cast_choose_two->cG,choose_le_choose->cH,sub_le->cJ,choose->cS,cast_add->dI,mul_le_mul_left->eI,cast_pos->eJ,choose_le_pow->fd,cast_sum->fu,choose_pos->fF,eq_zero_of_not_pos->fN,choose_succ_right_eq->fX,choose_succ_succ->fZ,pow_le_pow_left->gv,cast_zero->gE,cast_sub->gX,choose_mul->hZ,mul_le_mul->ig,choose_eq_zero_of_lt->iW,pos_of_ne_zero->jA,factorial_mul_descFactorial->jK,choose_one_right->jT,choose_symm->jV,pow_sub_le_descFactorial->jW,add_le_add_left->jZ,cast_one->kj,cast_mul->ku,add_sub_cancel->kA,add_le_add->kD,add_sub_of_le->kN,descFactorial_le_pow->kQ,factorial->kR,card_Icc->lq,le_mul_of_pos_left->lD,zero_le->lK,mul_le_mul_right->lM,pow_le_pow_right->lN,card_Ico->mC,lt_succ_of_le->mJ,le_of_lt_succ->mL,le_succ->mQ,one_le_cast->mR,cast_succ->nB,sub_self->nG
open OMA.S_erdos_1156 renaming inside->aA,Block->aG,pairs->aI,tiny->aV,mulR->aW,free->aY,mulL->bj,RangeOK->bs,nuSize->bw,powN->bE,theta->bS,coin->cx,leftV->cC,coinPos->cE,fair->cI,inside_sub->cR,tiny_pow->cW,denseTrial->dA,edgesIn->dD,fibers->dE,shapes->dF,largeScale->dN,Ipair->dS,localTheta->dU,family->dW,condWt->eo,disj->ev,countIn->ey,ordinary->eF,cancelR->eG,Graph->eN,unionV->fz,Profile->fB,Thick->fQ,roundBounds->fR,coinEq->fS,powR->fT,cancelL->gs,proper->gB,proper_iff->gO,admissS->gR,Item->gS,universeB->gU,tests->gY,frac->iy,exceptional->iA,partWeight->iF,admB->iU,expInc->jv,star->jN,penalty->jQ,packs->jR,indep->jU,powL->kI,bins->kJ,Base->kU,component->kY,L40_s3->lL,normalizer->lY,tokens->lZ,Thin->mI,bias->ny,linked->nA,available->nF,Params->nH,Stats->nK,capOK->nN
open Real renaming log_le_sub_one_of_pos->cX,log_rpow->eX,add_one_le_exp->fg,log_mul->fj,log_le_log_iff->fD,rpow_natCast->fH,log_two_gt_d9->gG,log_le_log->gL,log_two_lt_d9->hI,log_pow->hL,rpow_add->hN,exp_pos->iB,exp_le_one_iff->jH,rpow_pos_of_pos->jX,log_div->ko,rpow_neg->kz,log_nonneg->lA,exp_add->lB,log_inv->lF,exp_sum->my,rpow_def_of_pos->mU,log_one->mY,exp_neg->nh,log_exp->nj,one_le_exp_iff->nx,exp_zero->nL
open Set renaming InjOn->gr,MapsTo->lX,Icc->nJ
open P1156NamesOverlapSums (ak aD aM aT aZ bk bA bH bI bJ bV bW bZ cr cK cY du dC dQ dX dZ ei ej es eD eK eL eO eS eT eV eZ fy fG fI fO fU fW fY gy gC gN gZ hJ hO ik ir ix iG iJ iK iL iV jq jC jD jE jF jI jO jP kF kL kP kV lC lE lG lQ mA mB mG mH mM mX nr nI)
open Finset renaming sum_const->M3,mul_sum->M4,sum_mul->M5,sum_nonneg->M6,mem_Icc->M7
open P1156NamesOverlapSums (M9 N1 N2 N3 N4 N5 N6 N7 N8 N9 O1 O2 O3)
open OMA.S_erdos_1156 renaming castNN->O4,clean->O5
namespace OMA.S_erdos_1156.XX
noncomputable section
open Nat renaming cast_lt->Bh,cast_ofNat->Bj,cast_pow->Bm,choose_le_pow_div->Bu,choose_self->Bw,descFactorial_eq_factorial_mul_choose->Bx,descFactorial_pos->Bz,descFactorial_succ->BA,factorial_pos->BB,factorial_two->BC,floor_le->BD,lt_floor_add_one->BF,sub_pos_of_lt->BI
open Real Finset Filter Classical
open OMA.S_erdos_1156 renaming Block->Y,Fam->Ac,Rounded->Ag,Trial->Ak,afterSparse->An,castNN->Av,fromBase->AB,inside->G,matchings->AG,mulL->E,mulR->J,mult_pos->AJ,multiplicity->AK,pwr->AS,retained->AT,sparseTrial->AW
open Finset renaming biUnion_subset->BJ,card_image_of_injective->BS,forall_mem_insert->Ck,image_congr->Cl,image_image->Cm,image_mono->Cn,mem_filter->Z,mem_of_mem_erase->CB,mul_sum->CK,prod_insert->CN,prod_le_prod₀->CO,prod_mul_distrib->CP,prod_nonneg->CQ,sum_const->De,sum_insert->Dk,sum_le_card_nsmul->Dl,sum_mul->Dp,sum_nonneg->Dq,sum_product->Dr,univ->Du
open Real renaming log->O,exp->N,exp_bound_div_one_sub_of_interval->Dx,exp_le_exp->Dy,exp_log->DA,exp_nat_mul->DB,exp_one_gt_d9->DD,exp_one_lt_d9->DE,exp_sub->DG,le_log_iff_exp_le->DJ,le_sqrt_of_sq_le->DK,log_le_iff_le_exp->DO,log_le_self->DR,tendsto_log_atTop->Ed
open Function renaming Involutive->Ee
open Equiv renaming Perm->Ef
section
variable {n b M K c j k l:Nat}{r:fB}{P Q H D:Ac n}{R W U V:Y n}
 {t x y Z0:I} {u a w:Y n->I}
def Ha(r:fB)(c l:Nat):I:=
 (∑i∈Icc 1 c,(r i:I)*(i.choose l))*l.factorial
lemma Hb:0<=Ha r c l:=by unfold Ha;positivity
lemma Hc(q:Q∈dF R K c r)(U:Y n)(l:Nat):
 (#{W∈U.powersetCard l|FY W Q}:I)*l.factorial<=Ha r c l:=by
 let h:{W∈U.powersetCard l|FY W Q}⊆Q.biUnion (λ V=>V.powersetCard l):=by intro W h;have⟨z,V,v,s⟩:=Z.1 h;exact bN.2 ⟨V,v,ah.2 ⟨s,(ah.1 z).2⟩⟩
 apply J _ (Av _);apply aM (aB.2 ((aC h).trans ek));simp only[aP,fu];exact(FO q λ i=>(i.choose l:I)).le
def qz(e:Ef (Fin n))(P:Ac n):=P.image λ U=>U.image e
lemma Hd{e:Ef (Fin n)}(i:Ee e)(P:Ac n):qz e (qz e P)=P:=by simp[qz,Cm,Function.comp_def,i _]
lemma He{e:Ef (Fin n)}(_i:Ee e)(h:FY W Q):
 FY (W.image e) (qz e Q):=by have⟨V,v,s⟩:=h;exact⟨_,hS _ v,Cn _ s⟩
lemma Hf{e:Ef (Fin n)}(i:Ee e)(T:R.image e=R)
 (q:Q∈dF R K c r):qz e Q∈dF R K c r:=by
 let m(S:Ac n):#(qz e S)=#S:=
  BS _ (λ U V a=>by
   simpa[Cm,Function.comp_def,i _] using bZ (λ W:Y n=>W.image e) a)
 simp only[dF,kJ,Z,hR,jF] at q ⊢;obtain⟨⟨d,s,k,h⟩,g⟩:=q;refine⟨⟨?_,?_,(m _).trans k,?_⟩,?_⟩
 ·intro A ha B hb ne
  obtain⟨X,hx,rfl⟩:=bG.1 ha;obtain⟨Y0,hy,rfl⟩:=bG.1 hb;apply bg.2;intro z a b;obtain⟨u,hu,rfl⟩:=bG.1 a;have⟨v,hv,t⟩:=bG.1 b;exact bg.1 (d hx hy (by grind)) hu ((e.injective t)▸hv)
 ·calc
   _=(fz Q).image e:=by ext a;simp[fz,qz];grind
   _=R:=by rw[s,T]
 ·intro A ha
  obtain⟨X,hx,rfl⟩:=bG.1 ha;rw[BS _ e.injective];exact h X hx
 intro j hj;let z:{A∈qz e Q|#A=j}=qz e {A∈Q|#A=j}:=by
  simp only[qz,filter_image,BS _ e.injective]
 rw[z,m,g j hj]
lemma Hg(s:W⊆R\fz D)(t:U⊆R\fz D)(c:#W=#U):
 ∃e:Ef (Fin n),Ee e∧R.image e=R∧W.image e=U∧
  ∀A∈D,A.image e=A:=by
 let h:#(W\U)=#(U\W):=by rw[kH,kH,cU,c]
 let g:↥(W\U)≃↥(U\W):=equivOfCardEq h;let f:=λ a:Fin n=>if w:a∈W\U then (g ⟨a,w⟩).val else
  if u:a∈U\W then (g.symm ⟨a,u⟩).val else a
 let T (a:↥(W\U)):f a=g a:=Er a.2;let V(a:↥(U\W)):f a=g.symm a:=by
  let z:a.val∉W\U:=λ l=>(ag.1 a.2).2 (ag.1 l).1;unfold f;rw[Ep z,Er a.2]
 let Z:Ee f:=by
  intro a;by_cases p:a∈W\U
  ·rw[show f a=_ from T ⟨a,p⟩,V,g.symm_apply_apply]
  by_cases q:a∈U\W
  ·rw[show f a=_ from V ⟨a,q⟩,T,g.apply_symm_apply]
  let e:f a=a:=by unfold f;rw[Ep p,Ep q]
  rw[e,e]
 let e:Ef (Fin n):=⟨f,f,Z,Z⟩;let X(A B:Y n) (h:∀a,a∈A↔f a∈B):A.image e=B:=by
  ext a;exact⟨λ l=>by obtain⟨b,bh,rfl⟩:=bG.1 l;exact(h b).1 bh,
   λ l=>bG.2 ⟨f a,(h _).2 (by rwa[Z a]),Z a⟩⟩
 refine⟨e,Z,X _ _ ?_,X _ _ ?_,λ A ha=>X _ _ ?_⟩
 ·intro a
  let r(a) (u:a∈R):f a∈R:=by
   unfold f;split
   ·exact(ag.1 (t (ag.1 (g _).2).1)).1
   split
   ·exact(ag.1 (s (ag.1 (g.symm _).2).1)).1
   exact u
  exact⟨r a,λ l=>Z a▸r _ l⟩
 ·intro a
  unfold f;split
  ·exact iff_of_true (ag.1 (by assumption:a∈W\U)).1 (ag.1 (g _).2).1
  split
  ·exact iff_of_false (ag.1 (by assumption:a∈U\W)).2 (ag.1 (g.symm _).2).2
  grind
 intro a;let r(b) (u:b∈A):f b=b:=by
  let z:b∈fz D:=bN.2 ⟨A,ha,u⟩;let y:b∉W:=λ l=>(ag.1 (s l)).2 z;let x:b∉U:=λ l=>(ag.1 (t l)).2 z;simp[f,y,x]
 exact⟨λ l=>by rwa[r a l],λ l=>by have:=r _ l;rw[Z a] at this;rwa[this]⟩
def qg(R:Y n)(K c:Nat)(r:fB)(D:Ac n):=
 (dF R K c r).filter λ Q=>FZ Q D
lemma Hh(s:W⊆R\fz D):
 (#(qg R K c r (insert W D)):I)*(R\fz D).card.descFactorial #W<= #(qg R K c r D)*Ha r c #W:=by
 let B:=(R\fz D).powersetCard #W;let S:=qg R K c r D;let e(U:Y n) (X:U∈B): #(qg R K c r (insert W D))=#{Q∈S|FY U Q}:=by
  have⟨e,i,h,y,z⟩:=Hg s (ah.1 X).1 (ah.1 X).2.symm;let m(Q) (q:Q∈S):qz e Q∈S:=by have⟨p,d⟩:=Z.1 q;exact Z.2 ⟨Hf i h p,λ A ha=>z A ha▸He i (d A ha)⟩
  let a:qg R K c r (insert W D)=S.filter λ Q=>FY W Q:=by ext Q;simp only[S,qg,Z];simp only[FZ,Ck];tauto
  rw[a];apply card_bij' (λ Q _=>qz e Q) (λ Q _=>qz e Q) _ _ (λ Q _=>Hd i Q) (λ Q _=>Hd i Q)
  ·intro Q q
   have⟨v,w⟩:=Z.1 q;exact Z.2 ⟨m Q v,y▸He i w⟩
  intro Q q;have⟨v,w⟩:=Z.1 q;let V:U.image e=W:=by rw[<-y];simp[Cm,Function.comp_def,i _]
  exact Z.2 ⟨m Q v,V▸He i w⟩
 let h:(#B:I)*#(qg R K c r (insert W D))=
   ∑Q∈S,(#{U∈B|FY U Q}:I):=by rw[<-aD,<-De];simp_rw[<-jM];rw[fE];exact aX rfl λ U X=>by rw[e U X,jM]
 let g:=aE (s:=S) λ Q q=>Hc (Z.1 q).1 (R\fz D) #W;rw[<-Dp,<-h,De,aD] at g;rw[Bx,ku];simp only[B,aP] at g;rw[cY (_:I) ((R\fz D).card.choose #W),<-aT,cY (_:I) ((R\fz D).card.choose #W)];exact g
lemma Hi(m s t:Nat):m.descFactorial (s+t)=m.descFactorial s*(m-s).descFactorial t:=by
 induction t with
 | zero=>simp
 | succ t ih=>rw[<-Nat.add_assoc,BA,BA,ih,Nat.sub_sub];ring
lemma Hj(d:ev D)(s:fz D⊆R):
 (#(qg R K c r D):I)*R.card.descFactorial (Gp D)<= #(dF R K c r)*Gm (λ W=>Ha r c #W) D:=by
 induction D using dH with
 | empty=>simp[qg,FZ,Gm,Gp]
 | @insert W D h ih=>
  let e:Gp D=#(fz D):=by
   rw[fz,iC (show(D:Set (Y n)).PairwiseDisjoint id from
    λ X x Y0 y=>d (kM x) (kM y))]
   rfl
  let u:fz D⊆R:=λ i hi=>by
   have⟨V,hv,z⟩:=bN.1 hi;exact s (bN.2 ⟨V,kM hv,z⟩)
  let a:W⊆R\fz D:=by intro i hi;refine ag.2 ⟨s (bN.2 ⟨W,iZ ..,hi⟩),?_⟩;intro l;have⟨V,hv,z⟩:=bN.1 l;exact bg.1 (d (iZ ..) (kM hv) (by rintro rfl;contradiction)) hi z
  let t:=ih (λ X x Y0 y=>d (kM x) (kM y)) u;let v:=Hh (K:=K) (c:=c) (r:=r) a;rw[dV u,<-e] at v;rw[show Gp (insert W D)=Gp D+#W by rw[Gp,Dk h,kV];rfl,
   Hi,ku,Gm,CN h]
  unfold Gm at t;linarith[J t (Hb (r:=r) (c:=c) (l:=#W)),J v (Av (R.card.descFactorial (Gp D)))]
variable {Ω:Finset (Ac n)}{f g:Ac n->I}
lemma Hk(h:ev D):#(fz D)=Gp D:=
 iC (h:(D:Set (Y n)).PairwiseDisjoint id)
lemma Hl(h:D∈Gb P R t):ev D∧fz D⊆R∧Gp D<=#R:=by
 have⟨v,d,_⟩:=Z.1 h;let s:fz D⊆R:=BJ.2 λ _ j=>(Z.1 (gw.1 v j)).2.2.1;exact⟨d,s,Hk d▸aC s⟩
lemma Hm(h:D∈Gb P R t){Y:Ac n}(s:Y⊆D):Y∈Gb P R t:=by have⟨v,d,y⟩:=Z.1 h;refine Z.2 ⟨gw.2 (s.trans (gw.1 v)),λ A a B b=>d (s a) (s b),?_⟩;exact(ao s (by intros;unfold large;split<;>positivity)).trans y
lemma Hn{x:I}(_hx:0<=x){D:Ac n}(h:∀W∈D,0<=u W)
 (p:∀W∈D,u W*Ha r c #W<=a W*x^#W):
 Gm u D*Gm (λ W=>Ha r c #W) D<=Gm a D*x^Gp D:=by unfold Gm Gp;rw[<-CP,<-lU,<-CP];exact CO (λ W z=>ak (h W z) Hb) p
lemma envelope(h:D∈Gb P R t)
 (w:∀Q∈Ω,Q∈dF R K c r∧f Q*#(dF R K c r)<=Z0)
 (Y:0<=Z0) (X:∀W,0<=u W):
 charge Ω f u D*R.card.descFactorial (Gp D)<=
 Z0*(Gm u D*Gm (λ W=>Ha r c #W) D):=by
 let S:=dF R K c r;by_cases e:S.Nonempty
 case neg=>
  have:Ω=∅:=kK λ Q q=>e ⟨Q,(w Q q).1⟩;rw[this,charge,filter_empty,sum_empty,ei,eL];exact ak Y (ak (CQ λ _ _=>X _) (CQ λ _ _=>Hb))
 let b:0<(#S:I):=eJ.2 (cZ.2 e);let m:(∑Q∈Ω with FZ Q D,f Q)*#S<=#(qg R K c r D)*Z0:=by
  rw[Dp,<-aD,<-De];exact(aE (λ Q q=> (w Q (Z.1 q).1).2)).trans
   (ao (λ Q q=>Z.2
     ⟨(w Q (Z.1 q).1).1,(Z.1 q).2⟩) (λ _ _ _=>Y))
 have⟨d,s,_⟩:=Hl h;let p:0<=Gm u D:=CQ λ _ _=>X _;apply eG _ b;rw[charge];unfold S at *;linarith[E m (ak p (Av (R.card.descFactorial (Gp D)))),
  E (Hj (K:=K) (c:=c) (r:=r) d s) (ak p Y)]
def qB(P:Ac n)(R:Y n)(t:I)(Ω:Finset (Ac n))(f:Ac n->I)
 (u:Y n->I) (Z0:I)(l:Nat):Prop:=
 ∃(a:Y n->I) (z:I),0<=z∧(∀W,0<=a W)∧
  z*N (∑W∈Ga P R,a W)<=1.005*Z0∧
  ∀D∈Gb P R t,Gp D<=l->charge Ω f u D<=z*Gm a D
lemma Ho(w:∀Q∈Ω,Q∈dF R K c r∧f Q*#(dF R K c r)<=x)
 (Y:0<=x) (X:∀W,0<=u W) (U:∀W,0<=a W)
 (V:0<y)(T:y+l<=#R)
 (p:∀W∈Ga P R,u W*Ha r c #W<=a W*y^#W)
 (v:x*N (∑W∈Ga P R,a W)<=1.005*Z0):
 qB P R t Ω f u Z0 l:=by
 refine⟨a,x,Y,U,v,?_⟩;intro D h s;let m:0<((R.card.descFactorial (Gp D)):I):=eJ.2
  (Bz.2 (Hl h).2.2)
 apply eG _ m;refine(envelope h w Y X).trans ?_;rw[aT];apply E _ Y;refine(Hn V.le (λ _ _=>X _) (λ W hW=>p W (gw.1 (Z.1 h).1 hW))).trans ?_;apply E _ (CQ λ _ _=>U _);let j:y<=((#R+1-Gp D:Nat):I):=by let g:=(Hl h).2.2;rw[gX (by omega),nB];linarith[(aB (α:=I)).2 s]
 exact(kI V.le j _).trans (by exact_mod_cast jW #R (Gp D))
lemma Hp(X:∀Q∈dF R K c r,0<=g Q)
 (w:∀Q∈Ω,Q∈dF R K c r∧f Q<=g Q)
 (Y:∀W,0<=u W) (V:∀W,0<=a W)
 (v:(∑Q∈dF R K c r,g Q)*N (∑W∈Ga P R,a W)<=1.005*Z0)
 (p:∀D W,W∉D->insert W D∈Gb P R t->Gp (insert W D)<=l->
  u W*(∑Q∈qg R K c r (insert W D),g Q)<=a W*∑Q∈qg R K c r D,g Q):
 qB P R t Ω f u Z0 l:=by
 refine⟨a,_,Dq X,V,v,?_⟩;intro D h s;unfold charge;let z:(∑Q∈Ω with FZ Q D,f Q)<=∑Q∈qg R K c r D,g Q:=
  (aE (λ Q q=>(w Q (Z.1 q).1).2)).trans
   (ao (λ Q q=>Z.2
     ⟨(w Q (Z.1 q).1).1,(Z.1 q).2⟩)
     (λ Q q _=>X Q (Z.1 q).1))
 refine(E z (show 0<=Gm u D from CQ λ _ _=>Y _)).trans ?_;clear z
 induction D using dH with
 | empty=>simp[Gm,qg,FZ]
 | @insert W D e ih=>
  let y:=ih (Hm h (fC ..)) (by rw[Gp,Dk e] at s;unfold Gp;omega);rw[Gm,Gm,CN e,CN e];unfold Gm at y;linarith[E y (V W),E (p D W e h s) (show 0<=∏i∈D,u i from
   CQ λ _ _=>Y _)]
def Hq(M:Nat)(z:I):=z+((M:I)-z)*O (((M:I)-z)/M)
lemma Hr{v:Nat}(mp:0<(M:I))(h:v<=M):
 (v:I)*O M-O (M.descFactorial v)<=Hq M v+1+O M:=by
 let i:0<(M.descFactorial v:I):=eJ.2 (Bz.2 h);let j:0<((M-v).factorial:I):=eJ.2 (BB _);let e:((M.descFactorial v):I)*(M-v).factorial=M.factorial:=by rw[cY,<-ku,jK h]
 let y:=bZ O e;rw[fj i.ne' j.ne'] at y;let a:=(facLog (P6 mp)).1;unfold Hq;rcases h.eq_or_lt with rfl|t
 ·simp at y ⊢
  linarith[lA (mR.2 (P6 mp):1<=(v:I))]
 let b:=(facLog (BI t)).2;let d:=gL ((eJ (α:=I)).2 (BI t))
  (aB.2 (cJ M v))
 rw[gX h] at b d;rw[ko (FE.2 (Bh.2 t)).ne' mp.ne'];linarith
lemma Hs{v:Nat}{m C:I}(mp:0<(M:I))(h:v<=M)
 (a:m<=v) (b:m<M)(p:1-O (((M:I)-m)/M)<=C):
 Hq M v<=Hq M m+C*(v-m):=by
 unfold Hq;let e:(M:I)-v<=M-m:=by linarith
 let t:O (((M:I)-v)/M)<=O (((M:I)-m)/M)∨(M:I)-v=0:=by
  rcases h.eq_or_lt with rfl|i
  ·right;ring
  exact Or.inl (gL (kL (FE.2 (Bh.2 i)) mp)
   (Ev e mp.le))
 let u:=J p (FD.2 a);rcases t with t|t
 ·linarith[E t (FD.2 (aB.2 h))]
 linarith[bZ (λ x=>x*O (((M:I)-v)/M)) t,bZ (λ x=>x*O (((M:I)-m)/M)) t]
def Ht(M c:Nat)(r:fB)(u p:Y n->I)(W:Y n):=
 u W*Ha r c #W/N (p W+#W*O M)
lemma Hu{p:Y n->I}(Z:∀W,0<=u W)(W:Y n):0<= Ht M c r u p W:=
 EA (ak (Z W) Hb) (iB _).le
lemma pay{Z:I}(mp:0<(#R:I))(X:0<=Z0)(V:∀W,0<=u W)
 (w:∀Q∈Ω,Q∈dF R K c r∧f Q*#(dF R K c r)<=Z0*N Z)
 (h:D∈Gb P R t)(p:Y n->I)
 (y:Z+1+O #R+Hq #R (Gp D)+(∑W∈D,p W)<=x):
 charge Ω f u D<=Z0*N x*Gm (Ht #R c r u p) D:=by
 let d:0<((R.card.descFactorial (Gp D)):I):=eJ.2
  (Bz.2 (Hl h).2.2)
 let e:Gm u D*Gm (λ W=>Ha r c #W) D=
   Gm (Ht #R c r u p) D*N ((∑W∈D,p W)+Gp D*O #R):=by unfold Gp Gm;rw[fu,Dp,<-aH,my,<-CP,<-CP];exact prod_congr rfl λ W _=>(bI _ (iB _).ne').symm
 apply eG _ d;refine(envelope h w (ak X (iB _).le) V).trans ?_;rw[e];let z:N Z*N ((∑W∈D,p W)+Gp D*O #R)<=N x*R.card.descFactorial (Gp D):=by rw[<-lB,<-DJ (by positivity),fj (iB _).ne' d.ne',nj];linarith[Hr mp (Hl h).2.2]
 linarith[E z (show 0<=Z0*Gm (Ht #R c r u p) D from
  ak X (CQ λ _ _=>Hu V _))]
lemma q4{B:Finset (Ac n)}(s:B⊆(Ga P R).powerset)(p:∀W,0<=a W)
 (Z:0<=Z0)(z:x+(∑W∈Ga P R,a W)<= -7):
 (∑D∈B,Z0*N x*Gm a D)<=0.0025*Z0:=by
 let h:N (-7)<=0.0025:=by rw[nh,show(7:I)=(7:Nat)*(1:I) by norm_num,DB,<-eZ,bW (by positivity)];linarith[kI (by norm_num) DD.le 7]
 rw[<-CK,cY 0.0025,aT];apply E _ Z;refine aM ?_ ((Dy.2 z).trans h);rw[lB];apply E _ (iB _).le;refine(ao s (λ _ _ _=>CQ λ _ _=>p _)).trans ?_;rw[<-Fv,my];exact CO (λ i _=>dX FI (p i))
  (λ i _=>by rw[kV];exact fg _)
lemma Hv{S:I}(mp:0<(#R:I))(X:0<=Z0)(V:∀W,0<=u W)
 (w:∀Q∈Ω,Q∈dF R K c r∧f Q*#(dF R K c r)<=Z0*N S)
 (U:qB P R t Ω f u Z0 l)(p q:Y n->I)
 (v:x+(∑W∈Ga P R,Ht #R c r u p W)<= -7)
 (z:y+(∑W∈Ga P R,Ht #R c r u q W)<= -7)
 (h:∀D∈Gb P R t,l<Gp D->
  let A:=S+1+O #R+Hq #R (Gp D)
  A+(∑W∈D,p W)<=x∨A+(∑W∈D,q W)<=y):Gq P R t Ω f u Z0:=by
 have⟨a,b,i,j,k,F⟩:=U;refine⟨l,a,b,i,j,k,F,?_⟩;let s:{D∈Gb P R t|l<Gp D}⊆(Ga P R).powerset:=
  (aJ ..).trans (aJ ..)
 let e:=q4 s (Hu V) X z;refine aM ?_ ((Ek (q4 s (Hu V) X v) e).trans (by linarith));rw[<-aH];refine aE λ D hD=>?_
 have⟨m,n⟩:=Z.1 hD;let T (p:Y _->I) (x:I):0<=Z0*N x*Gm (Ht #R c r u p) D:=
  ak (ak X (iB _).le) (CQ λ _ _=>Hu V _)
 rcases h D m n with a|a
 ·exact fG (pay mp X V w m p a) (T _ _)
 exact eS (T _ _) (pay mp X V w m q a)
structure Hw (M K c:Nat) where
 δ:I
 η:I
 C:I
 E0:I
 h:I
 dp:0<δ
 ep:0<η
 cp:2+η-O δ<=C
 cd:100<=C*δ
 cl:0<=C
 cost:3*C<=E0
 err:10*E0*K<=0.0001*η*δ*M
 hu:h<=0.02
 hd:h<=1.01*δ
 hc:h+((c:I)-(M:I)/K)*O 2/2<=0.825
variable (B:Hw M K c)
def qo(W:Y n):= -B.C*((#W:I)-large W)-2*B.η*large W
def q1(B:Hw M K c)(U:Y n):=
 let m:=(M:I)/K
 m*(-1+B.h+(FP #U-m*O 2)/2)-B.C*m+B.E0*((c:I)+1-#U)
def Hx(P:Ac n)(W:Y n):=if h:FY W P then h.choose else ∅
def Hy(P:Ac n)(W:Y n):=
 -B.C*((#W:I)-large W)+B.C*large W+
 if 3*L n<=2*(#W:I) then q1 B (Hx P W) else 0
lemma Hz{m:I}(mp:0<(M:I))(Y:m<=B.η*M)(Z:m<M)(p:0<= m):
 Hq M m<=B.η*m:=by
 let a:=cX (kL (FE.2 Z) mp);let e:((M:I)-m)/M-1= -m/M:=by field_simp;ring
 rw[e] at a;unfold Hq;refine(Ek EL (E a (FD.2 Z.le))).trans ?_;field_simp;linarith[E Y p]
lemma HA{a m:I}(mp:0<(M:I))(W:m<=a*M+3*K)
 (Z:m<M) (X:0<= m)(d:0.96*B.δ<=1-a):
 Hq M m+B.C*(m-a*M)<=M*(a+(1-a)*O (1-a))+6*B.C*K:=by
 let dp:0<1-a:=by linarith[B.dp]
 let Y:=B.cl;let cd:1<=B.C*(1-a):=by linarith[B.cd,E d Y]
 let o:1-O (1-a)<=B.C:=by let i:=cX (one_div_pos.2 dp);rw[ko one_ne_zero dp.ne',mY] at i;linarith[(bW dp).2 cd]
 let y:0<((M:I)-m)/M:=kL (FE.2 Z) mp;let t:0<=3*B.C*K:=by positivity
 rcases jC (a*M) m with v|v
 ·let i:=gL y (by rw[bW mp];linarith:((M:I)-m)/M<=1-a)
  unfold Hq;linarith[E i (FD.2 Z.le),J o (FD.2 v),E W Y]
 let j:=cX (kL y dp);rw[ko y.ne' dp.ne',div_div] at j;let f:O (((M:I)-m)/M)-O (1-a)<=B.C*(a*M-m)/M:=by refine j.trans ?_;field_simp;linarith[J cd (FD.2 v)]
 let s:=E f (FD.2 Z.le);let r:((M:I)-m)*(B.C*(a*M-m)/M)<=B.C*(a*M-m):=by refine(J (eD _ X) (EA (ak Y (FD.2 v)) mp.le)).trans_eq ?_;rw[gZ _ mp.ne']
 let l:O (1-a)<=1:=by linarith[cX dp,show 0<=a from Fh (X.trans v) mp]
 unfold Hq;linarith[J l (FD.2 v)]
def qR(B:Hw M K c):=0.0001*B.η*B.δ*M
lemma HB{a m z:I}(mp:0<(M:I))(V:m<=a*M+3*K)
 (W:B.η*M<= m) (T:m<=(1-B.δ)*M)(U:B.η<=2*a)
 (X:a*(-1+B.h)+z/2<=0)
 (Y:0.96*B.δ<=1-a->a*B.h+z/2+(1-a)*O (1-a)<= -0.003*a*(1-a)):
 Hq M m+B.C*(m-a*M)+M*(a*(-1+B.h)+z/2)+4*B.E0*K<= -qR B:=by
 let Z:=B.cl;let a₀:0<=a:=by linarith[B.ep]
 let m₀:0<= m:=(ak B.ep.le mp.le).trans W;let lt:m<M:=by linarith[lQ B.dp mp]
 unfold qR;by_cases d:0.96*B.δ<=1-a
 ·let f:0.48*B.η*B.δ<=a*(1-a):=by linarith[J U B.dp.le,E d a₀]
  linarith[HA B mp V lt m₀ d,J (Y d) mp.le,J f mp.le,
   B.err,J B.cost (Av K),ak (ak B.ep.le B.dp.le) mp.le,
   ak Z (Av K)]
 let w:Hq M m<=M:=by
  unfold Hq;let g:=log_nonpos (EA (FD.2 lt.le) mp.le)
   ((Ex mp).2 (eD _ m₀))
  linarith[Fb (FD.2 lt.le) g]
 let l:B.η+B.δ<=1:=by apply eG _ mp;linarith
 let k:0.0001*B.η*B.δ*M<=M:=by
  refine(J ?_ mp.le).trans_eq (Fp _);nlinarith[B.ep,B.dp,bk (by linarith[B.dp]:B.η<=1)
   (by linarith[B.ep]:B.δ<=1) B.dp.le FI]
 let g:m-a*M<= -0.04*B.δ*M:=by linarith[J (iV d) mp.le]
 linarith[E g Z,J B.cd mp.le,E X mp.le,B.err]
variable {A:Ac n}
lemma HC(Z:nK n M K c)(R:Ag n M K c r)
 {S:Y n} (W:P∈dF S K c r) (T:#S=M) (s:A⊆P)
 {m:I} (N:B.η*M<= m) (Q:m<=(1-B.δ)*M) (G:m<=#A*(c:I)):
 Hq M m+B.C*m+(∑U∈A,q1 B U)<= -qR B:=by
 let a:=FT K A;let μ:=(M:I)/K;let kp:=Z.kp;let mp:=Z.mp;let H:(#A:I)*μ=a*M:=by unfold a μ FT;ring
 let X:=qc W;let e:=X.1.2.2.2.1;let k:(#A:I)<=K:=aB.2 ((aC s).trans_eq e);let V(U) (v:U∈P):(#U:I)<=c:=aB.2 (X.1.2.2.2.2 U v).2;let sum:(∑U∈P,(#U:I))=M:=by rw[<-fu];exact bZ (Nat.cast:Nat->I) ((Hk X.1.2.1).symm.trans ((bZ card X.1.2.2.1).trans T))
 let d:(∑U∈A,((c:I)+1-#U))<=4*K:=by refine(ao s (λ U v _=>by linarith[V U v])).trans ?_;rw[bC,De,aD,sum,e];linarith[(dC kp).1 Z.low]
 let p:B.η<=2*a:=by apply eG _ mp;linarith[E (by unfold μ;linarith[Z.low,Z.big]:(c:I)<=2*μ) (Av #A)]
 let q:m<=a*M+3*K:=by linarith[E Z.low (Av #A)]
 let z:a*(-1+B.h)+weightOffset M K A/2<=0:=by
  let i:(∑U∈A,FP #U)<=#A*((c:I)*O 2):=by rw[<-aD,<-De];exact aE λ U v=>J (V U (s v)) qL
  apply eG _ kp;unfold a FT weightOffset;rw[show ∀x y:I,(x+y)*K=x*K+y*K from λ x y=>jq ..,ik,
   bI _ kp.ne',du,bI _ kp.ne']
  linarith[E B.hc (Av #A),Av (α:=I) #A]
 let b:=HB B mp q N Q p z (λ y=>FV Z R W s
  (by change 0<a;linarith[B.ep]) (by linarith[B.dp]) B.hu (by linarith[B.dp,B.hd]) B.hc)
 let L:(∑U∈A,q1 B U)=M*(a*(-1+B.h)+weightOffset M K A/2)-B.C*(a*M)+
   B.E0*(∑U∈A,((c:I)+1-#U)):=by unfold q1;simp only[aH,bC,<-CK,<-lS,De,aD];unfold a FT weightOffset;ring
 rw[L];linarith[E d (by linarith[B.cost,B.cl]:0<=B.E0)]
lemma HD(v:W∈Ga P R):Hx P W∈P∧W⊆Hx P W:=by let y:=(Z.1 v).2.2.2;rw[Hx,Er y];exact y.choose_spec
lemma HF{F:Ac n}(h:F⊆Ga P R)(s:∀U∈P,(#U:I)<=c)(d:ev F)
 (l:(c:I)<3*L n) (g:∀W∈F,3*L n<=2*(#W:I)):
 gr (Hx P) (F:Set (Y n)):=by intro W w V v eq;by_contra ne;let q:W∪V⊆Hx P V:=mN (eq▸(HD (h w)).2) (HD (h v)).2;let k:=(aB.2 (aC q)).trans (s _ (HD (h v)).1);rw[cQ (d w v ne),dI] at k;linarith[g W w,g V v]
lemma HG(N:nK n M K c)(x:Ag n M K c r)
 {S:Y n} (T:P∈dF S K c r) (G:#S=M) (q:#R=M)
 (H:t<=(1-B.δ)*M) (d:(c:I)<3*L n)
 (h:D∈Gb P R t)(v:l<Gp D):
 Hq M (Gp D)+(∑W∈D,qo B W)<= -B.η*l∨
 Hq M (Gp D)+(∑W∈D,Hy B P W)<= -qR B:=by
 have⟨y,g,j⟩:=Z.1 h;have⟨_,_,p⟩:=Hl h;rw[q] at p;let m:=∑W∈D,large W;let mp:=N.mp;let k:0<= m:=Dq λ _ _=>by unfold large;split<;>positivity
 let u:m<=(1-B.δ)*M:=j.trans H;let l₁:m<M:=by linarith[lQ B.dp mp]
 let a:m<=(Gp D:I):=by unfold Gp;rw[fu];exact aE λ _ _=>by unfold large;split<;>simp
 let b:1-O (((M:I)-m)/M)<=B.C-B.η:=by linarith[B.cp,gL B.dp (by rw[dC mp];linarith:B.δ<=((M:I)-m)/M)]
 let z:=Hs mp p a l₁ b;let e:(∑W∈D,(#W:I))=Gp D:=fu .. |>.symm;rcases jC m (B.η*M) with i|i
 ·left
  simp only[qo,bC,<-CK,e];change _+(-B.C*((Gp D:I)-m)-2*B.η*m)<=_;linarith[Hz B mp i l₁ k,E (aB.2 v.le) B.ep.le]
 right;let F:=D.filter λ W=>3*L n<=2*(#W:I)
 let A:=F.image (Hx P);let s:F⊆D:=aJ ..;let V:=s.trans (gw.1 y);let o:A⊆P:=image_subset_iff.2 λ _ w=>(HD (V w)).1;let Q(U) (v:U∈P):(#U:I)<=c:=by let T:=qc T;exact aB.2 (T.1.2.2.2.2 U v).2
 let X:=HF V Q (λ _ w _ v=>g (s w) (s v)) d (λ _ w=>(Z.1 w).2);let am:m<=#A*(c:I):=by
  rw[show #A=#F from eY X,<-aD,<-De];unfold m large;rw[<-bv];exact aE λ W w=>(aB.2 (aC (HD (V w)).2)).trans
   (Q _ (HD (V w)).1)
 let J:=HC B N x T G o i u am;unfold A at J;rw[gV X] at J;simp only[Hy,aH,bC,<-CK,e,<-bv];change _+(-B.C*((Gp D:I)-m)+B.C*m+(∑W∈F,q1 B (Hx P W)))<=_;linarith[E (FD.2 a) B.ep.le]
def HH(P:Ac n)(R:Y n)(r:fB)(t:I)(u:Y n->I)(l:Nat)(G0:I):=
 t<=(1-B.δ)*M∧
 G0+1+O #R-B.η*l+(∑W∈Ga P R,Ht #R c r u (qo B) W)<= -7∧
 G0+1+O #R-qR B+(∑W∈Ga P R,Ht #R c r u (Hy B P) W)<= -7
lemma HI(V:nK n M K c)(G:Ag n M K c r)
 {S:Y n} (F:P∈dF S K c r) (H:#S=M) (Z:#R=M)
 (E:(c:I)<3*L n)(T:0<=Z0) (O:∀W,0<=u W) {U:I}
 (w:∀Q∈Ω,Q∈dF R K c r∧f Q*#(dF R K c r)<=Z0*N U)
 (X:qB P R t Ω f u Z0 l)(J:HH B P R r t u l U):
 Gq P R t Ω f u Z0:=by
 have⟨tc,v,z⟩:=J;refine Hv (by rw[Z];exact V.mp) T O w X _ _ v z ?_;intro D h y;dsimp only;rw[Z];rcases HG B V G F H Z tc E h y with a|a
 ·left;linarith
 right;linarith
def HJ(S R:Y n)(l:Nat):=(S.powersetCard l).filter λ W=>¬W⊆R
lemma HK(X:Q∈dF R K c r)(S:Y n)(U:1<=c):
 ((#{W∈HJ R S 2|FY W Q}:I)=dD c r-(G Q∩aI S).card)∧
 ((#{W∈HJ R S c|FY W Q}:I)=(r c:I)-ey c Q S):=by
 let h:=qc X;have a(V) (v:V∈Q):V⊆R:=by rw[<-h.1.2.2.1];exact λ i j=>bN.2 ⟨V,v,j⟩
 have e:{W∈HJ R S 2|FY W Q}=G Q\(G Q∩aI S):=by
  ext W;simp only[ag,aR,HJ,Z];simp only[FY,G,bN,aI,ah];constructor
  ·rintro⟨⟨⟨p,k⟩,d⟩,V,v,w⟩
   exact⟨⟨V,v,w,k⟩,λ l=>d l.2.1⟩
  rintro⟨⟨V,v,w,k⟩,d⟩;exact⟨⟨⟨w.trans (a V v),k⟩,λ l=>d ⟨⟨V,v,w,k⟩,l,k⟩⟩,V,v,w⟩
 have b:Q.filter (λ W=>#W=c∧W⊆S)⊆Q.filter (λ W=>#W=c):=
  λ _ y=>Z.2 ⟨(Z.1 y).1,(Z.1 y).2.1⟩
 have d:{W∈HJ R S c|FY W Q}=
   {W∈Q|#W=c}\{W∈Q|#W=c∧W⊆S}:=by
  ext W;simp only[ag,HJ,Z];simp only[FY,ah];constructor
  ·rintro⟨⟨⟨p,k⟩,d⟩,V,v,w⟩
   have T:=aL w ((h.1.2.2.2.2 V v).2.trans_eq k.symm);subst V;exact⟨⟨v,k⟩,λ z=>d z.2.2⟩
  rintro⟨⟨v,k⟩,d⟩;exact⟨⟨⟨a _ v,k⟩,λ l=>d ⟨v,k,l⟩⟩,W,v,Subset.refl _⟩
 constructor
 ·rw[e,dV aN,gX (aC aN),GB X]
 rw[d,dV b,gX (aC b),h.2 c (fo.2 ⟨U,EL⟩)];have z:((#{W∈Q|#W=c∧W⊆S}):I)=ey c Q S:=by unfold ey num;congr 2;ext;simp
 rw[z]
lemma HL(_gp:∀Q∈dF R K c r,0<=g Q)(A:Ac n)
 (p:∀W∈A,(∑Q∈qg R K c r {W},g Q)<=a W*∑Q∈dF R K c r,g Q):
 (∑Q∈dF R K c r,g Q* #{W∈A|FY W Q})<=(∑W∈A,a W)*∑Q∈dF R K c r,g Q:=by
 let e(Q:Ac n):g Q* #{W∈A|FY W Q}=∑W∈A,if FY W Q then g Q else 0:=by rw[<-bv,De,aD,cY]
 simp_rw[e];rw[fE,Dp];refine aE λ W v=>?_;refine aM ?_ (p W v);rw[<-bv,qg];apply gN;congr 1;ext Q;simp[FZ]
def HM(c:Nat)(β q:I)(S:Y n)(Q:Ac n):=
 β*#(G Q∩aI S)+q*ey c Q S
lemma HN{β q C:I}{S:Y n}(O:1<=c)
 (M:0<=β)(U:0<=q)
 (X:∀Q∈dF R K c r,0<=g Q)
 (p:∀W∈R.powerset,2<=#W->#W<=c->
  (∑Q∈qg R K c r {W},g Q)<=a W*∑Q∈dF R K c r,g Q)
 (V:2<=c)
 (h:C+β*(∑W∈HJ R S 2,a W)+q*(∑W∈HJ R S c,a W)<=
  β*dD c r+q*r c+0.001):
 (∑Q∈dF R K c r,g Q)*N (-0.001)<=
 ∑Q∈dF R K c r,g Q*N (HM c β q S Q-C):=by
 let F:=dF R K c r;let d(l:Nat) (P:2<=l) (T:l<=c):=HL (a:=a) X (HJ R S l)
  (λ W w=>by
   have⟨w,e⟩:=ah.1 (Z.1 w).1;exact p W (gw.2 w) (e.symm▸P) (e.symm▸T))
 let k:(∑Q∈F,g Q*(C-HM c β q S Q-0.001))<=0:=by
  let e:(∑Q∈F,g Q*(C-HM c β q S Q-0.001))=
    (∑Q∈F,g Q)*(C-β*dD c r-q*r c-0.001)+
    β*(∑Q∈F,g Q* #{W∈HJ R S 2|FY W Q})+
    q*(∑Q∈F,g Q* #{W∈HJ R S c|FY W Q}):=by
   rw[Dp,CK,CK,<-aH,<-aH];refine aX rfl λ Q q0=>?_;have⟨u,v⟩:=HK q0 S O;rw[u,v,HM];ring
  rw[e];unfold F;linarith[E (d 2 EL V) M,E (d c V EL) U,J h (Dq X)]
 let z:(∑Q∈F,g Q)<=∑Q∈F,g Q*N (HM c β q S Q-C+0.001):=by apply aM (b:=(∑Q∈F,g Q)-(∑Q∈F,g Q*(C-HM c β q S Q-0.001))) (by linarith);rw[<-bC];apply aE;intro Q hQ;linarith[E (fg (HM c β q S Q-C+0.001)) (X Q hQ)]
 refine(J z (iB (-0.001)).le).trans_eq ?_;rw[Dp];exact aX rfl λ Q _=>by rw[aT,<-lB,add_neg_cancel_right]
def HO(c:Nat)(x y:I)(W:Y n):=N (Gk c x y W)-1
lemma HP(X:0<=x)(Z:0<=y)(W:Y n):0<= HO c x y W:=by apply FD.2;rw[nx];unfold Gk d;split<;>positivity
def HQ(n M c:Nat)(r:fB)(N0:I):=
 let f:=dD c r
 N (-f*O 2-f^2/(2*N0)-(r c:I)^2/(2*nu M c)-r c*n/AS c)
def qK(n M c:Nat)(r:fB):=(dD c r)^2/d n+(r c:I)^2/nu M c
def HR(H:Ac n)(c:Nat)(r:fB):Y n->I:=
 HO c (O 2+2*dD c r/d n) (2*((r c:I)/nu #(cC H) c)+2*n/AS c)
def HS(H P:Ac n)(R:Y n)(M K c:Nat)(r:fB):=
 let u:=HR H c r
 ∃(l:Nat) (B:Hw M K c),l<M∧
 (∑W∈Ga P R,u W*Ha r c #W/((M:I)-l)^#W)<=qK n M c r+0.001∧
 HH B P R r ((1-N (-1000000))*M) u l (-qK n M c r)
lemma HT{a b:I}(h:a<=b+0.001):N (-b)*N a<=1.005:=by rw[<-lB,<-DJ (by norm_num)];let t:=cX (by norm_num:0<(1.005:I)⁻¹);rw[lF] at t;linarith
lemma HU{Z:Finset (Ac n)}(h:A∈Z)(t:I): #Z*AK M c r*t/#Z=AK M c r*t:=by let e:0<(#Z:I):=eJ.2 (cZ.2 ⟨_,h⟩);field_simp
lemma HV(Z:Ag n M K c r)(Y:#R=M):
 (#(dF R K c r):I)=AK M c r:=by rw[<-Y];exact(L40_s2 Z.1 (Z.2.1.trans Y.symm)).1
variable {i:gS n}{S:Y n}
lemma HW(h:bs n b x):2<=b-1∧((b-1:Nat):I)<3*L n:=by
 let t:=(dN h.big).1;let u:3<=b:=by exact_mod_cast (by linarith[h.bL.1]:(3:I)<=b)
 exact⟨by omega,by linarith[h.bL.2,(aB (α:=I)).2 (cJ b 1)]⟩
lemma HX(J:bs n b x)(z:x<=996/1000)(w:kU n k)
 (Y:mI b k H j r)
 (U:∀i∈(AW b k H j r).C,∀A∈AG H j,
   HS H i.2 (cC A) (n-b*j) (k-j) (b-1) r):GM b k H j r:=by
 let c:=b-1;let M:=n-b*j;let K:=k-j;let u:=HR H c r;let y:=qK n M c r;let v:=HQ n M c r (d n);let S:=AK M c r*v;let F:=dD c r;let q:=(r c:I)/nu #(cC H) c;let g:=O 2+2*F/d n;let h:=2*q+2*n/AS c;let o:=HW J;let e:=Y.2.2.2.2.2.2.1;let ef:0<=F:=(fR e (by omega)).2.2.1
 let L:∀W,0<=u W:=HP (by
  have:0<=O 2:=qL;unfold d;positivity) (by unfold AS nu;positivity)
 let P:0<=S:=ak (AJ ..).le (iB _).le;let D:=stats J.big (An J z (AB w) Y.2.2.1 Y.2.1);intro i hi A ha;have⟨l,B,lt,v1,v2⟩:=U i hi A ha;let T:=AW b k H j r;let R:=cC A;let G:=(dF R K c r).filter (gR H);let s:T.norm/#(AG H j)=S:=HU ha v;let a:∀Q∈G,Q∈dF R K c r∧Gr T i A c g h Q*#(dF R K c r)<=S*N (-y):=by
  intro Q t;refine⟨(Z.1 t).1,?_⟩;rw[HV e (FX Y ha)];let V:=dS i.2 Q;let X:=bigJ c i.2 Q;change v*N (V*O 2-F^2/d n-(r c:I)^2/nu M c+2*F*V/d n+2*q*X+2*X*n/AS c) /
    N (V*g+X*h)*_<=_
  rw[hJ,<-DG];let m:V*O 2-F^2/d n-(r c:I)^2/nu M c+2*F*V/d n+2*q*X+2*X*n/AS c-(V*g+X*h)= -y:=by unfold g h y qK F;ring
  rw[m];unfold S;exact gN (by ring)
 change Gq i.2 R _ G (Gr T i A c g h) u (T.norm/#(AG H j));rw[s];change i∈lZ (AG H j) K c r (gR H) at hi;have⟨d,p,_⟩:=(Z.1 hi).2;refine HI B D e p (FX Y d) (FX Y ha) o.2 P L a ?_ v2;let cp:0<(M:I)-l:=FE.2 (Bh.2 lt);refine Ho (y:=(M:I)-l) (a:=λ W=>u W*Ha r c #W/((M:I)-l)^#W)
  a (ak P (iB _).le) L
  (λ W=>EA (ak (L W) Hb) (by positivity)) cp
  (by rw[FX Y ha];unfold M;linarith) (λ W _=>gN (bI _ (by positivity)).symm) ?_
 rw[aT,cY 1.005];exact E (HT v1) P
def HY(b c:Nat)(H:Ac n)(R:Y n)(β q C:I)(Q:Ac n):=
 iF b H Q*N (C-HM c β q R Q)
def HZ(P:Ac n)(R:Y n)(K c:Nat)(r:fB)(g:Ac n->I)
 (a:Y n->I) (t:I)(l:Nat):=
 (∀W,0<=a W)∧
 (∀W∈R.powerset,2<=#W->#W<=c->
    (∑Q∈qg R K c r {W},g Q)<=a W*∑Q∈dF R K c r,g Q)∧
 ∀D W,W∉D->insert W D∈Gb P R t->Gp (insert W D)<=l->
  (∑Q∈qg R K c r (insert W D),g Q)<=a W*∑Q∈qg R K c r D,g Q
def Ia(R:Y n)(K c:Nat)(r:fB)(g:Ac n->I)(a:Y n->I)(l:Nat):=
 (∀W,0<=a W)∧
 ∀W⊆R,2<=#W->#W<=c->
 ∃(e:Y n->Ef (Fin n)) (w:Y n->Ac n->I),
 (∀U∈R.powersetCard #W,Ee (e U)∧R.image (e U)=R∧
   W.image (e U)=U∧∀X:Y n,Disjoint X W->Disjoint X U->X.image (e U)=X)∧
 (∀U Q,0<=w U Q)∧
 (∀Q∈dF R K c r,(∑U∈R.powersetCard #W with FY U Q,w U Q)<=a W)∧
 ∀X⊆R,#X<=l->Disjoint X W->∀Q∈dF R K c r,FY W Q->
   g Q<=∑U∈(R\X).powersetCard #W,w U (qz (e U) Q)*g (qz (e U) Q)
lemma Ib(O:∀Q∈dF R K c r,0<=g Q)
 (m:Ia R K c r g a l) (T:W⊆R)(S:2<=#W) (P:#W<=c)
 (s:fz D⊆R) (v:#(fz D)<=l)(d:Disjoint (fz D) W):
 (∑Q∈qg R K c r (insert W D),g Q)<=a W*∑Q∈qg R K c r D,g Q:=by
 have⟨e,w,o,z,h,b⟩:=m.2 W T S P;let A:=(R\fz D).powersetCard #W;let F:=qg R K c r D;let j:A⊆R.powersetCard #W:=bD aO;let N(U:Y n):qg R K c r (insert U D)=F.filter λ Q=>FY U Q:=by ext Q;simp only[F,qg,Z];simp only[FZ,Ck];tauto
 rw[N W];refine(aE (λ Q q=>b _ s v d Q (Z.1 (Z.1 q).1).1 (Z.1 q).2)).trans ?_;rw[fE]
 calc
  _=∑U∈A,∑Q∈F with FY U Q,w U Q*g Q:=by
   refine aX rfl λ U u=>?_;have⟨i,p,y,t⟩:=o U (j u);let V(Q) (q:Q∈F):qz (e U) Q∈F:=by
    have⟨k,f⟩:=Z.1 q;refine Z.2 ⟨Hf i p k,λ X x=>?_⟩;let l:X⊆fz D:=λ _ b=>bN.2 ⟨_,x,b⟩;let a:=t X (d.mono_left l) ((disjoint_sdiff_self_right.mono_right
     (ah.1 u).1).mono_left l)
    exact a▸He i (f X x)
   refine sum_bij' (λ Q _=>qz (e U) Q) (λ Q _=>qz (e U) Q) ?_ ?_
    (λ Q _=>Hd i Q) (λ Q _=>Hd i Q) (λ Q _=>rfl)
   ·intro Q q
    have⟨k,f⟩:=Z.1 q;let z:=He i f;rw[y] at z;exact Z.2 ⟨V Q k,z⟩
   intro Q q;have⟨k,f⟩:=Z.1 q;let a:U.image (e U)=W:=(bZ (λ L:Y n=>L.image (e U)) y.symm).trans
    (by simp[Cm,Function.comp_def,i _])
   exact Z.2 ⟨V Q k,a▸He i f⟩
  _<=_:=by
   simp only[bv];rw[fE,CK];refine aE λ Q q=>?_;rw[<-bv,<-Dp];let i:=(Z.1 q).1;exact J ((ao (jS _ j)
    (λ _ _ _=>z _ _)).trans (h Q i)) (O Q i)
lemma Ic(Y:∀Q∈dF R K c r,0<=g Q)(m:Ia R K c r g a l)
 (T:∀U∈P,#U<=c):HZ P R K c r g a t l:=by
 refine⟨m.1,?_,?_⟩
 ·intro W w u v
  let b:=Ib (D:=∅) Y m (gw.1 w) u v
   (by simp[fz]) (by simp[fz]) (by simp[fz])
  let e:qg R K c r ∅=dF R K c r:=by simp[qg,FZ]
  rwa[e] at b
 intro D W i j v;have⟨s,d,_⟩:=Z.1 j;have⟨u,h,V,a,p⟩:=(Z.1 (gw.1 s (iZ W D))).2;have⟨_,b,_⟩:=Hl (Hm j (fC ..));refine Ib Y m h u ((aC p).trans (T V a)) b ?_ ?_
 ·rw[Hk (λ _ x _ y=>d (kM x) (kM y))]
  rw[Gp,Dk i] at v;unfold Gp;omega
 apply bg.2;intro i hi t;have⟨V,y,m⟩:=bN.1 hi;exact bg.1 (d (kM y) (iZ ..) (by rintro rfl;contradiction)) m t
lemma Ie(h:∀Q∈Ω,f Q=g Q)(m:Gq P R t Ω g u Z0):Gq P R t Ω f u Z0:=by
 let e:charge Ω f u=charge Ω g u:=by
  funext D
  unfold charge;rw[aX (f:=f) (g:=g) (s₁:=Ω.filter λ Q=>FZ Q D) rfl
   (λ Q q=>h Q (Z.1 q).1)]
 unfold Gq;rw[e];exact m
def If(b c:Nat)(H:Ac n)(S:Y n)(β q C:I)(Q:Ac n):=
 if dS H Q<=bE n (55/100) then HY b c H S β q C Q else 0
def Ig(b:Nat)(y:I)(H P:Ac n)(S R:Y n)(M K:Nat)(r:fB):=
 let c:=b-1;let β:=dD c r/d M;let q:=if y<=46/100 then (r c:I)/nu M c else 0;let C:=β^2*d #(S∩R)+q^2*nu #(S∩R) c;let Y0:=HM c β q R P;let g:=If b c H S β q C;let u:=HO c (O 2+bE n (-45/100)) 0;let t:=98/100*(M:I)
 ∃(l:Nat) (B:Hw M K c) (G0:I) (a:Y n->I),
 (∀Q∈dF R K c r,iU b H Q-> g Q<=lY b H K r R*N G0)∧
 Ia R K c r g a l∧
 C+β*(∑W∈HJ R S 2,a W)+q*(∑W∈HJ R S c,a W)<=
   β*dD c r+q*r c+0.001∧
 (∑W∈Ga P R,u W*a W)<=Y0+0.001∧
 HH B P R r t u l (G0-Y0)
lemma Ih{Y:I}
 (T:Ω⊆dF R K c r) (Z:∀W,0<=u W)
 (V:∀Q∈dF R K c r,0<=g Q)
 (v:(∑Q∈dF R K c r,g Q)*N (-0.001)<=Z0*N (-Y))
 (X:HZ P R K c r g a t l)
 (S:(∑W∈Ga P R,u W*a W)<=Y+0.001):
 qB P R t Ω g u Z0 l:=by
 refine Hp (a:=λ W=>u W*a W) V (λ Q hQ=>⟨T hQ,EL⟩) Z
  (λ W=>ak (Z W) (X.1 W)) ?_ ?_
 ·let U:0<=Z0:=Fh
   ((ak (Dq V) (iB _).le).trans v) (iB _)
  let e:N (-Y)*N (0.001+(∑W∈Ga P R,u W*a W))<=1.005:=by rw[<-lB,<-DJ (by norm_num)];let t:=cX (by norm_num:0<(1.005:I)⁻¹);rw[lF] at t;linarith
  let d:=(J v (iB (0.001+(∑W∈Ga P R,u W*a W))).le);rw[aT,<-lB,neg_add_cancel_left,aT] at d;exact d.trans ((E e U).trans_eq (cY ..))
 intro D W i j m;rw[aT];exact E (X.2.2 D W i j m) (Z W)
lemma Ii{v:I}(Y:0<=v)(Z:HZ P R K c r g a t l):
 HZ P R K c r (λ Q=>v*g Q) a t l:=by
 refine⟨Z.1,?_,?_⟩
 ·intro W h k e
  rw[<-CK,<-CK,dZ (a W)];exact E (Z.2.1 W h k e) Y
 intro D W i j e;rw[<-CK,<-CK,dZ (a W)];exact E (Z.2.2 D W i j e) Y
lemma Ij{v Z0 Y0 b:I}(X:0<=v)(Z:0<=Z0)(Y:0<=b){G0 w:I}
 (h:w<=b*N G0):v*N (-Y0)/b*w*Z0<=Z0*v*N (G0-Y0):=by
 rcases Y.eq_or_lt with e|e
 ·rw[<-e,div_zero,eL,eL]
  positivity
 rw[Fz,lB];refine(J (E h (by positivity:0<=v*N (-Y0)/b)) Z).trans_eq ?_;field_simp
lemma Ik(o:bs n b x)(d':fQ b k y H M K r)
 (X:∀i∈(dA b k y H M K r).C,∀A∈AT b k y H M K,
  Ig b y H i.2 (cC i.1) (cC A) M K r):GN b k y H M K r:=by
 let E0:=AT b k y H M K;let c:=b-1;let β:=dD c r/d M;let q:=if y<=46/100 then (r c:I)/nu M c else 0;let u:Y n->I:=HO c (O 2+bE n (-45/100)) 0;let t:=98/100*(M:I);let v:=HQ n M c r (d M);let T:=dA b k y H M K r;let Z0:=AK M c r*v;let vp:0<=v:=(iB _).le;let zp:0<=Z0:=ak (AJ ..).le vp;let up:∀W,0<=u W:=HP (by
  have:0<=O 2:=qL;unfold bE;positivity) EL
 let hc:2<=c:=(HW o).1;let w:=d'.2.2.2.2.2.1;let st:=stats o.big d'.2.2.2.1;intro i hi A ha;let S:=cC i.1;let R:=cC A;let C:=β^2*d #(S∩R)+q^2*nu #(S∩R) c;let L:=HM c β q R i.2;let g:=If b c H S β q C;let z:=lY b H K r R;let V:=v*N (-L)/z;let F:=dF R K c r;let Ω:=F.filter (iU b H);let zn:0<=z:=qt ..;let s:0<=V:=by unfold V;positivity
 have⟨l,B,G0,a,m,J,bd,si,ta⟩:=X i hi A ha;let rm:#R=M:=(Z.1 ha).2.1;let h0:T.norm/#E0=Z0:=HU ha v;let h1:∀Q∈Ω,Gr T i A c (O 2+bE n (-45/100)) 0 Q=V*g Q:=by
  intro Q hQ;let D:=dS i.2 Q*(O 2+bE n (-45/100));let f:= -dD c r/d M;let J0:=(#(G i.2∩aI R):I)+#(G Q∩aI S);let O0:=ey c i.2 R+ey c Q S;change v*iF b H Q/z*N (D+f^2*d #(S∩R)+q^2*nu #(S∩R) c+f*J0-q*O0)/
    N (D+bigJ c i.2 Q*0)=V*g Q
  let eq:D+f^2*d #(S∩R)+q^2*nu #(S∩R) c+f*J0-q*O0-(D+bigJ c i.2 Q*0)=
    -L+(C-HM c β q S Q):=by unfold f J0 L O0 C HM β;ring
  rw[hJ,<-DG,eq,lB];unfold V g If;rw[aZ (Z.1 hQ).2.2.1];unfold HY;ring
 change Gq i.2 R t Ω (Gr T i A c (O 2+bE n (-45/100)) 0) u (T.norm/#E0);rw[h0];refine Ie h1 ?_;change i∈lZ E0 K c r (iU b H) at hi;have⟨a₀,p,_⟩:=(Z.1 hi).2;let e:=HV w rm;refine HI B st w p (Z.1 a₀).2.1 rm (HW o).2 zp up ?_ ?_ ta
 ·intro Q hQ
  have⟨i,j⟩:=Z.1 hQ;refine⟨i,?_⟩;rw[e];exact Ij vp (AJ ..).le zn (m Q i j)
 let gp(Q) (_:Q∈F):0<=g Q:=by
  unfold g If;split
  ·exact ak (Gw ..) (iB _).le
  exact EL
 let J:=Ic (P:=i.2) (t:=t) gp J (by
  let p:=qc p;exact λ U h=>(p.1.2.2.2.2 U h).2)
 let bp:0<=β:=EA (fR w (by omega)).2.2.1 (Av _);let qp:0<=q:=by unfold q nu;split<;>positivity
 refine Ih (aJ ..) up (λ Q i=>ak s (gp Q i)) ?_ (Ii s J) si;let d:=(HN (by omega) bp qp gp J.2.1 hc bd);let e1:(∑Q∈F,g Q*N (HM c β q S Q-C))<=∑Q∈F,iF b H Q:=by
  refine aE λ Q _=>?_;unfold g If;split
  ·unfold HY
   rw[aT,<-lB,sub_add_sub_cancel,O1,nL,Fc]
  rw[eL];exact Gw ..
 let d:=d.trans e1;rw[<-CK,aT];refine(E d s).trans ?_;let fp:0<(#F:I):=e.symm▸AJ ..;let zz:(∑Q∈F,iF b H Q)=z*#F:=(bI _ fp.ne').symm;rw[zz];rcases zn.eq_or_lt with h|h
 ·rw[<-h,eL,ei];exact ak zp (iB _).le
 change V*(z*(#F:I))<=_;unfold F;rw[e];change v*N (-L)/z*(z*AK M c r)<= AK M c r*v*N (-L);rw[<-aT,bI _ h.ne'];exact gN (by ring)
lemma Il(c:Nat)(r:fB):Ha r c 2=2*dD c r:=by unfold Ha dD d;rw[cY];norm_num[kR]
lemma Im(r:fB)(Z:1<=c):Ha r c c=(r c:I)*c.factorial:=by unfold Ha;rw[iO c (fo.2 ⟨Z,EL⟩),Bw,kj,Fc];intro i hi ne;rw[iW (EP (fo.1 hi).2 ne),gE,ei]
lemma Io{j:Nat}(Z:Ag n M K c r):
 Ha r c j<=(K:I)*c.descFactorial j:=by
 unfold Ha;rw[Bx,ku,cY (j.factorial:I),<-aT];refine J ?_ (Av _);rw[<-Z.1,fu,Dp];exact aE λ i hi=>E (aB.2
   (cH j (fo.1 hi).2)) (Av _)
lemma Ip{S:Y n}(X:P∈dF S K c r)(F:Nat->I)
 (U:∀i∈Icc 2 c,0<=F i) (h:∀W∈Ga P R,a W<=F #W):
 (∑W∈Ga P R,a W)<=∑j∈Icc 2 c,Ha r c j/j.factorial*F j:=by
 let m:lX card (Ga P R:Set (Y n)) ↑(Icc 2 c):=by intro W w;have⟨_,k,_,V,v,s⟩:=Z.1 w;let X:=qc X;exact fo.2 ⟨k,(aC s).trans (X.1.2.2.2.2 V v).2⟩
 rw[<-hH m];refine aE λ j v=>?_;let b:{W∈Ga P R|#W=j}⊆{W∈R.powersetCard j|FY W P}:=by intro W w;have⟨k,e⟩:=Z.1 w;have⟨_,_,s,p⟩:=Z.1 k;exact Z.2 ⟨ah.2 ⟨s,e⟩,p⟩
 refine aM (b:=∑_∈{W∈Ga P R|#W=j},F j)
  (aE λ W w=>(h W (Z.1 w).1).trans_eq (bZ F (Z.1 w).2)) ?_
 rw[De,aD];exact J ((aB.2 (aC b)).trans
  ((dC (eJ.2 (BB _))).2 (Hc X R j))) (U j v)
def XC(f:Prop->Prop->Prop):=Reg λ n b x=>∀k (H:Ac n),kU n k->(dE b H).Nonempty->
 f (x<=996/1000->∀j r,mI b k H j r->
  ∀i∈(AW b k H j r).C,∀A∈AG H j,
   HS H i.2 (cC A) (n-b*j) (k-j) (b-1) r)
 (996/1000<x->∀M K r,fQ b k (x-1) H M K r->
  ∀i∈(dA b k (x-1) H M K r).C,∀A∈AT b k (x-1) H M K,
   Ig b (x-1) H i.2 (cC i.1) (cC A) M K r)
def zK:=XC And
def w6:=XC λ p _=>p
def vZ:=XC λ _ q=>q
lemma yB(h:zK):rB:=by
 filter_upwards[h] with n t;intro b x u k H hk he;have⟨p,q⟩:=t b x u k H hk he;exact⟨λ l j r d=>HX u l hk d (p l j r d),
  λ l M K r d=>Ik u d (q l M K r d)⟩
end
section
namespace XT
variable {n M K c t s l b k j:Nat}{x:I}{r:fB}{H P:Ac n}{R S:Y n}
def C:=100*N 1000000
lemma C1:100<=C:=by unfold C;linarith[fg 1000000]
def z(n:Nat):=sqrt (L n)
def qh(n:Nat):=⌊N (0.499*O n)⌋₊
structure X (n M K c:Nat) extends nK n M K c where
 bigN:10^16<=O n
 zz:z n^2=L n
 cz:10^11*C<=z n
 mn:O n-O M<=N (-0.0029*O n)
 ln:(qh n:I)<M
 lm:O M-O ((M:I)-qh n)<=N (-0.5009*O n)
 top:O (c.factorial:I)+d c*O 2-c*O M<= -1.5019*O n
 gc:g n<=c
 cg:(c:I)-g n<=2.378
 mg:((M:I)/K-g n)*z n<=2
 gl:O n-O (2*L n)=g n*O 2/2
 uc:(c:I)<=2*L n
variable (a:X n M K c)
include a
lemma zp:10^8<=z n:=by linarith[a.cz,C1]
lemma lc:O c<=0.0001*O n:=by
 let h:10^8*z n<=L n:=by linarith[a.zz,J (zp a) (by linarith[zp a]:0<=z n)]
 let e:L n<=2*O n:=(dN a.bigN).2.1;let j:O c<=z n/10:=a.ls;linarith[a.bigN]
lemma cp:0<(c:I):=by linarith[a.big]
lemma np:0<(n:I):=a.mp.trans_le a.ml
lemma kn:(K:I)<=n:=((Fm a.kp).1 (by linarith[a.big,a.low])).trans a.ml
lemma kl:O n<=(K:I):=by
 exact a.nl.trans (a.large.trans ((fD (cp a) a.kp).1
  (by linarith[a.kl,logc a.big])))
lemma dc:(c:I)*N (-0.0029*O n)<=1:=by rw[jP,nh,<-es,Ex (iB _),<-DO (cp a)];linarith[lc a,a.bigN]
omit a
def B(a:X n M K c):Hw M K c where
 δ:=N (-1000000)
 η:=0.00001
 C:=C
 E0:=100*z n
 h:=((M:I)/K-g n)*O 2/2
 dp:=iB _
 ep:=by norm_num
 cp:=by rw[nj];unfold C;linarith[fg 1000000]
 cd:=by unfold C;rw[aT,<-lB,add_neg_cancel,nL,Fc]
 cl:=by linarith[C1]
 cost:=by linarith[a.cz,C1]
 err:=by
  let e:10^11*C*z n<=L n:=by linarith[a.zz,J a.cz (by linarith[zp a]:0<=z n)]
  rw[nh];apply gs _ (iB 1000000);field_simp;unfold C at e;let h:((M:I)/K)*K=M:=bI _ a.kp.ne';linarith[J e a.kp.le,J a.large a.kp.le,J a.low a.kp.le,
    J a.far a.kp.le]
 hu:=by apply eG _ (by linarith[zp a]:0<z n);linarith[zp a,hI,J a.mg qL]
 hd:=by
  apply eG _ (by linarith[zp a]:0<z n);let e:=a.cz;unfold C at e;rw[nh];let u:1<= (N 1000000)⁻¹*z n:=by rw[jD,dC (iB _)];linarith[iB 1000000]
  linarith[hI,J a.mg qL]
 hc:=by linarith[hI,J a.cg qL]
lemma Iq{x y:I}(p:0<y)(u:y<=x){v:I}(h:x-y<=N v*y):O x-O y<=N v:=by let t:=cX (kL (p.trans_le u) p);rw[ko (p.trans_le u).ne' p.ne'] at t;exact t.trans (FA.2 ((bW p).2 (by linarith)))
lemma Ir(h:bs n b x)(Z:x<=996/1000)(Y:(n:I)-M<=2*aV n*nu n b):
 0<nu M (b-1)∧1.5019*O n<=O (nu M (b-1)):=by
 have⟨nn,_,_,_,z0,_,e⟩:=bw h;let p:0<(n:I):=by linarith
 have⟨_,w,u,_⟩:=sparseNu h Z Y;let g:=gL (lQ p (by linarith:0<nu n b))
  (e.trans (E u (by positivity)))
 unfold aV bE at g;rw[h.mean,fj p.ne' (by unfold bE;positivity),fj (by positivity) (by positivity),
  fj (by norm_num) (by positivity),fj (by norm_num) w.ne',hL] at g
 unfold bE at g;rw[eX p,eX p] at g;push_cast at g;exact⟨w,by linarith[hI,h.big,J h.lo (by linarith[h.big]:0<=O n)]⟩
lemma Iu(h:bs n b x)(Z:regular n b H){A:Ac n}(q:A⊆H):
 (n:I)-#(cC A)<=2*aV n*nu n b:=by let u:=L40_s6 Z q;let y:=bk (((aB (α:=I)).2 ((aC q))).trans Z.1) h.small.2.1 (Av _) (by unfold nu;positivity);unfold cC;rw[dV (bT _),bB,gX (gA _ |>.trans (by simp))];linarith
lemma Iv(h:bs n b x)(V:x<=996/1000)(R:kU n k)(u:mI b k H j r)
 (F:10^11*C<=z n) (S:(n:I)-(n-b*j:Nat)<=2*aV n*nu n b):X n (n-b*j) (k-j) (b-1):=by
 let M:=n-b*j;let K:=k-j;let c:=b-1;have⟨v,w⟩:=Ir h V S;let Y:=An h V (AB R) u.2.2.1 u.2.1;let f:nK n M K c:=stats h.big Y;let W:=f.mp.trans_le f.ml;let mp:=f.mp;let cp:0<(c:I):=by linarith[f.big]
 let hc:(c:I)=(b:I)-1:=by unfold c;rw[gX (by have:=(bw h).2.1;omega),kj]
 have⟨t,y,_,_,g4,_,gl,nn⟩:=winScale h;change 10^8<=z n at t;change z n^2=L n at y;let Z:0<z n:=by linarith
 let l:0<L n:=by linarith[f.far]
 let m:85*(n:I)<=100*M:=by exact_mod_cast Y.1
 let B:=h.big;let le:(qh n:I)<=N (0.499*O n):=BD (iB _).le;let lt:(qh n:I)<=n/4:=by refine le.trans ((DJ (by positivity)).1 ?_);rw[ko W.ne' (by norm_num)];linarith[DR (by norm_num:0<=(4:I))]
 let T:(qh n:I)<M:=by linarith
 refine⟨f,B,y,F,?_,T,?_,?_,by linarith[h.gap.1],by linarith[h.gap.2],?_,gl,by linarith[h.gap.2]⟩
 ·apply Iq mp f.ml
  let q:0<nu n b:=by linarith[(bw h).2.2.2.2.1]
  refine S.trans ((fD (by unfold aV bE;positivity) (by positivity)).1 ?_);let a:=gL W (by linarith:(n:I)<=2*M);rw[fj (by norm_num) mp.ne'] at a;rw[h.mean,fj (by unfold aV bE;positivity) (by unfold bE;positivity),
   fj (by norm_num) (by unfold aV bE;positivity),fj (iB _).ne' mp.ne',nj]
  unfold aV bE;rw[eX W,eX W];linarith[hI,J V (by linarith:0<=O n)]
 ·let p:=FE.2 T
  apply Iq p (eD _ (Av _));rw[sub_sub_cancel];refine le.trans ((DJ (by positivity)).1 ?_);let a:=gL W (by linarith:(n:I)<=2*((M:I)-qh n));rw[fj (by norm_num) p.ne'] at a;rw[fj (iB _).ne' p.ne',nj];linarith[hI]
 ·change O (c.factorial:I)+d c*O 2-c*O M<=_
  let i:0<(M.choose c:I):=Fq v (by positivity);let g:=gL i (Bu c M);rw[ko (by positivity) (by positivity),hL] at g;change _<=O (nu M c) at w;rw[nu,fj i.ne' (by positivity),eX (by norm_num)] at w;linarith
 ·let U:0<(k:I)+1:=by positivity
  let a:=(bW U).1 (show(n:I)/(k+1:I)<=g n+1/z n by
    let i:=(Eg.1 R.2.2).2;rw[nB] at i;unfold z;linarith)
  let d:=J a Z.le;rw[ik,jq,bI _ Z.ne'] at d;let o:L n<=L n^3:=by simpa using fT (by linarith[f.far]:1<=L n) (by decide:1<=3)
  let s:g n*z n+1<=(k:I):=by
   let D:g n+1/z n<=2*L n:=by linarith[show 1/z n<=1 from(bW Z).2 (by linarith)]
   let Q:=J D U.le;apply eG _ l;let A:=E (by nlinarith:z n<=L n) l.le;linarith[J A l.le,J g4 (ak Z.le l.le),
     lQ l Z,fT (by linarith[f.far]:1<=L n) (by decide:2<=3)]
  let e:=(bW f.kp).1 (f.high.trans (by linarith:(c:I)-1<=b));let G:(K:I)+j=k:=by unfold K;rw[gX u.1,Fy]
  let P:0<n-b*j:=P6 mp;let eq:(M:I)+(b:I)*j=n:=by unfold M;rw[gX (by omega),ku,Fy]
  let Q:(M:I)/K*k<=n:=by rw[<-G,eV,bI _ f.kp.ne'];linarith[J ((bW f.kp).2 e) (Av j)]
  apply eG _ (show 0<(k:I) by linarith[f.kp,Av (α:=I) j]);linarith[J Q Z.le]
def Iw(n:Nat):=N (-0.5*O n)
def q(n M t:Nat):=(if t=2 then 0 else d t*O 2)-t*O M+Iw n
def Q(_n M t:Nat):=d t*O 2-t*O M
def U(n M:Nat)(u:Y n->I)(c:Nat):=∀W:Y n,#W<=c->
 u W<=N (q n M #W+#W*O ((M:I)-qh n))
include a
lemma dn:(n:I)^2/4<=d n:=by
 let l:4<=(n:I):=by linarith[a.bigN,(dN a.bigN).2.2.2.1]
 rw[d,cG];nlinarith
lemma pd:0<d n:=(by have:=np a;positivity:(0:I)<(n:I)^2/4).trans_le (dn a)
set_option maxHeartbeats 6000000 in
lemma ubScale(R:Ag n M K c r)
 (v:0<nu #(cC H) c)(w:1.5019*O n<=O (nu #(cC H) c))
 (p:1.99*O n<=O (AS c))(t:Nat)(hw:t<=c):
 2*(d t*(2*dD c r/d n)+(2*((r c:I)/nu #(cC H) c)+2*n/AS c))+t*(O M-O ((M:I)-qh n))<=Iw n:=by
 let F:=dD c r;let V:=nu #(cC H) c;let Z:=2*((r c:I)/V)+2*n/AS c;let X:(t:I)<=c:=aB.2 hw;let Y:=cp a;let G:=a.bigN;let e:=lc a;let T:=np a;let Q:0<AS c:=by unfold AS;positivity
 have⟨rt,_,fp,fl⟩:=fR R (P6 Y);let z:=pd a;let L:d t<=(c:I)^2:=by rw[d,cG];nlinarith[Av (α:=I) t,kI (Av t) X 2,bH (c:I)]
 let y:2*(d t*(2*F/d n)+Z)+t*(O M-O ((M:I)-qh n))<=Iw n:=by
  let B:100*((c:I)^2*(2*((n:I)*c)/((n:I)^2/4)))<=Iw n:=by
   apply(fD (by positivity) (iB _)).1;rw[fj (by norm_num) (by positivity),fj (by positivity) (by positivity),hL,
    ko (by positivity) (by positivity),fj (by norm_num) (by positivity),
    fj T.ne' Y.ne',ko (by positivity) (by norm_num),hL,nj]
   push_cast;linarith[hI,DR (by norm_num:0<=(100:I)),DR (by norm_num:0<=(4:I))]
  have S {A:I} (h:0<A) (j:1.5019*O n<=O A):100*((n:I)/A)<=Iw n:=by apply(fD (by positivity) (iB _)).1;rw[fj (by norm_num) (by positivity),ko T.ne' h.ne',nj];linarith[DR (by norm_num:0<=(100:I))]
  let C:100*((c:I)*N (-0.5009*O n))<=Iw n:=by apply(fD (by positivity) (iB _)).1;rw[fj (by norm_num) (by positivity),fj Y.ne' (iB _).ne',nj,nj];linarith[DR (by norm_num:0<=(100:I))]
  let P:F<=(n:I)*c:=fl.trans (J a.ml Y.le);let x:=bk L (div_le_div₀ (by positivity) (E P (by norm_num:0<=(2:I))) (by positivity) (dn a)) (by positivity) (bH _);let D:=(E a.lm (Av t)).trans (J X (iB _).le);unfold Z V;rw[show 2*(n:I)/AS c=2*(n/AS c) by ring]
  linarith[S v w,S Q (by linarith),
   Ev (rt.trans a.ml) v.le,show 0<=Iw n from(iB _).le]
 exact y
omit a in
lemma ubExp (n M t : Nat) (cost penalty : I) (gate : Prop) [Decidable gate]
    (positive : 0 ≤ cost) (nonneg : 0 ≤ penalty)
    (size : 2*(d t*cost+penalty)+t*(O M-O ((M:I)-qh n)) ≤ Iw n) :
    N (d t*(O 2+cost)+(if gate then (1:I) else 0)*penalty)-1 ≤
      N (q n M t+t*O ((M:I)-qh n)) := by
  have upper : d t*(O 2+cost)+(if gate then (1:I) else 0)*penalty ≤
      d t*O 2+(d t*cost+penalty) := by split <;> linarith
  refine (kF (Dy.2 upper) (le_refl (1:I))).trans ?_
  unfold q
  split
  · rename_i equal
    have dt : d t * O 2 = O 2 := by rw [equal,d]; norm_num
    rw [dt,lB,DA (by norm_num)]
    refine le_trans (b := N (2*(d t*cost+penalty))) ?_ (Dy.2 ?_)
    · conv_rhs => rw [lE,lB]
      nlinarith only [bH (N (d t*cost+penalty)-1)]
    linarith only [size]
  have dt : 0 ≤ d t := by unfold d; positivity
  exact (eD _ FI).trans (Dy.2 (by linarith only [size, mul_nonneg dt positive, nonneg]))
set_option maxHeartbeats 1800000 in
lemma ub(R:Ag n M K c r)
 (v:0<nu #(cC H) c)(w:1.5019*O n<=O (nu #(cC H) c))
 (p:1.99*O n<=O (AS c)):U n M (HR H c r) c:=by
 intro W hw
 let t:=#W
 let F:=dD c r
 let V:=nu #(cC H) c
 let Z:=2*((r c:I)/V)+2*n/AS c
 have y:2*(d t*(2*F/d n)+Z)+t*(O M-O ((M:I)-qh n))<=Iw n:=ubScale a R v w p t hw
 have z:=pd a
 have Q:0<AS c:=by unfold AS;positivity
 let i:0<=Z:=by unfold Z V;positivity
 have fp : 0 ≤ F := (fR R (P6 (cp a))).2.2.1
 have cost : 0 ≤ 2*F/d n := div_nonneg (mul_nonneg (by norm_num) fp) z.le
 unfold HR HO Gk
 exact ubExp n M t (2*F/d n) Z _ cost i y
omit a
def A(n M c t:Nat):=O (c.choose t:I)+O (c.descFactorial t:I)+q n M t
lemma po(i:t<=c):0<(c.choose t:I)∧0<(c.descFactorial t:I):=
 ⟨eJ.2 (fF i),eJ.2 (Bz.2 i)⟩
include a
lemma ql(t:Nat):q n M t<=Q n M t+1:=by let u:Iw n<=1:=jH.2 (by linarith[a.bigN]);unfold q Q;let y:0<=d t*O 2:=ak (Av _) qL;split<;>linarith
lemma zc:O c+C+1<=z n∧z n<=0.0001*O n:=by
 let Y:=C1;let Z:=zp a;let k:=a.cz;let l:O c<=z n/10:=a.ls;let h:10^8*z n<=L n:=by linarith[a.zz,J Z (by linarith:0<=z n)]
 constructor<;>linarith[(dN a.bigN).2.1]
lemma nc:O n<=c*O 2/2+z n:=by
 let t:=gL (by linarith[a.far]:0<2*L n)
  (by linarith[a.large]:2*L n<=2*(c:I))
 rw[fj (by norm_num) (cp a).ne'] at t;linarith[a.gl,J a.gc qL,
  (zc a).1,C1,hI]
omit a
lemma nearL{D u:I}(i:2<=t)(j:t<=c)(y:2*(t:I)<=3*L n)
 (Y:10^16<=O n)(w:2*O c+D-O M<= -0.999*O n)
 (Z:u<=O (c.choose t:I)+O (c.descFactorial t:I)+(d t*O 2-t*O M)+1):
 u+D*t<= -1.98*O n∧(2<t->u+D*t<= -2.1*O n):=by
 have⟨u0,v⟩:=po j;let e:=gL u0 (aB.2 (fd _ _));let f:=gL v (aB.2 (kQ _ _));rw[Bm,hL] at e f;let o:0<=O 2:=qL;let h:(2:I)<=t:=by exact_mod_cast i
 let p:0<=O n:=by linarith
 rw[d,cG] at Z;by_cases s:(t:I)<=10
 ·let g:=E (show 2*O c+D-O M+((t:I)-1)*O 2/2<= -0.997*O n by
   linarith[hI,J s o]) (Av t)
  constructor
  ·linarith[J h p]
  intro k;linarith[J (by exact_mod_cast (k:3<=t):(3:I)<=t) p]
 let g:=E (show 2*O c+D-O M+((t:I)-1)*O 2/2<= -0.24*O n by
   linarith[J y o,(dN Y).2.2.2.2]) (Av t)
 constructor<;>intros<;>linarith[J (iV s) p]
lemma farL{D u v z:I}(i:t<=c)(p:10^16<=O n)
 (h:u<=O (c.choose t:I)+O (c.descFactorial t:I)+(d t*O 2-t*O M)+v)
 (b:O (c.factorial:I)+(d c*O 2-c*O M)+v<=z)
 (q:z<= -1.5*O n)
 (r:O c+O M+D-((c:I)+t-1)*O 2/2<= -0.7*O n)
 (g:0<=D):
 u<=z∧(t<c->u<= -2.1*O n)∧
 u-D*t<=O (c.factorial:I)+(d c*O 2-c*O M)+v-D*c+
 ((c:I)-t)*(O c+O M+D-((c:I)+t-1)*O 2/2):=by
 have⟨x,w⟩:=po i;let y:=gL x (aB.2 (show c.choose t<=c^(c-t) by
  rw[<-jV i];exact fd _ _))
 rw[Bm,hL,gX i] at y;let e:=gL w (aB.2 (show c.descFactorial t<=c.factorial by
  rw[Nat.descFactorial_eq_div i];exact Nat.div_le_self _ _))
 let j:u<=O (c.factorial:I)+(d c*O 2-c*O M)+v+
  ((c:I)-t)*(O c+O M-((c:I)+t-1)*O 2/2):=by rw[d,cG] at h ⊢;linarith
 let k:(t:I)<=c:=aB.2 i;let m:=E r (FD.2 k);let w:=E k g;let a:0<=O n:=by linarith
 refine⟨?_,?_,by linarith⟩
 ·linarith[J k a]
 intro o;let l:(t:I)+1<=c:=by exact_mod_cast (o:t+1<=c)
 linarith[J l a]
include a
lemma left(i:2<=t)(j:t<=c)(y:2*(t:I)<=3*L n):
 A n M c t+C*t<= -1.98*O n∧(2<t->A n M c t+C*t<= -2.1*O n):=by
 refine nearL (M:=M) i j y a.bigN ?_ ?_
 ·let k:=jH.2 (by linarith[a.bigN]:-0.0029*O n<=0)
  linarith[(zc a).1,(zc a).2,lc a,a.mn,a.bigN]
 unfold A;exact(Ek EL (ql a t)).trans_eq (Ei ..).symm
def F(M c i:Nat):=O c+O M+C-((c:I)+i-1)*O 2/2
lemma right(i:t<=c)(h:3*L n<=2*(t:I)):
 A n M c t<= -1.5018*O n∧(t<c->A n M c t<= -2.1*O n)∧
 A n M c t-C*t<=O (c.factorial:I)+Q n M c+1-C*c+((c:I)-t)*F M c t:=by
 let Z:=a.bigN;refine farL (M:=M) (D:=C) (v:=1) i Z ?_ ?_ (by linarith) ?_ (by linarith[C1])
 ·unfold A
  exact(Ek EL (ql a t)).trans_eq (Ei ..).symm
 ·linarith[a.top]
 let l:=zc a;linarith[l.1,l.2,nc a,gL a.mp a.ml,hI,
    J h qL,(dN Z).2.2.2.2]
def Rw(_a:X n M K c)(s:Nat):=
 let m:=(M:I)/K
 m*(-1+((s:I)-g n)*O 2/2)-C*m+100*z n*((c:I)+1-s)
lemma Ix(i:t<=s)(j:s<=c)(h:3*L n<=2*(t:I))(l:(M:I)/K-10*z n<=s):
 A n M c t-C*t-Rw a s<= -O n-O c:=by
 let m:=(M:I)/K;let b:0<=O 2:=qL;let r:=(right a (i.trans j) h).2.2;let V:=zp a;let W:=(zc a).1;let U:m<=(c:I)-1:=a.high;let Y:(s:I)<=c:=aB.2 j;let Z:(t:I)<=s:=aB.2 i;let p:0<=z n:=by linarith
 let y:F M c s+m*O 2/2<=20*z n:=by unfold F m;linarith[J l b,E hI.le p,nc a,gL a.mp a.ml,hI]
 let w:O c+O M+C-((s:I)+t-1)*O 2/2<=0:=by
  linarith[J h b,J Z b,(dN a.bigN).2.2.2.2,(zc a).2,
   gL a.mp a.ml,a.bigN,hI]
 let T:((c:I)-t)*F M c t+((c:I)-s)*m*O 2/2<=20*z n*((c:I)-s):=by unfold F at y ⊢;linarith[E y (FD.2 Y),E w (FD.2 Z)]
 let e:O c<=O n-g n*O 2/2:=by linarith[a.gl,gL (cp a) a.uc]
 let X:-1+((c:I)-g n)*O 2/2<=0:=by linarith[J a.cg b,hI]
 let v:=E a.mn (Av c);unfold Q d at r;rw[cG] at r;unfold Rw;dsimp only;unfold m at *;linarith[C1,dc a,E e (Av c),nc a,
  (facLog (P6 (cp a))).2,J X (by linarith[a.high]:0<=(c:I)-M/K),
  E (by linarith[a.high]:(M:I)/K<=c) (by linarith[C1]:0<=C),
  J Y p]
variable {u p:Y n->I}
omit a
lemma lowerCap(Z:Ag n M K c r):
 Ha r c t/t.factorial<=K*(c.choose t:I):=by let u:=Io (j:=t) Z;rw[Bx,ku] at u;exact(bW (eJ.2 (BB _))).2 (by linarith)
def csLog(c t:Nat):=O (c.choose t:I)+O (c.descFactorial t:I)
lemma Iy(Y:0<(K:I))(Z:Ag n M K c r)(i:t<=c){v y:I}
 (h:csLog c t+2*O K+v<=y):
 Ha r c t/t.factorial*(Ha r c t*N v)<=N y:=by
 have⟨d0,d1⟩:=po i;let u:=Io (j:=t) Z;refine(bk (lowerCap (t:=t) Z) (J u (iB v).le) (ak Hb (iB v).le)
  (by positivity)).trans ((DO (by positivity)).1 ?_)
 rw[fj (by positivity) (by positivity),fj Y.ne' d0.ne',
  fj (by positivity) (iB _).ne',fj Y.ne' d1.ne',nj]
 unfold csLog at h;linarith
lemma info(X:Ag n M K c r)(Y:P∈dF S K c r)(W)(h:W∈Ga P R):
 2<=#W∧#W<=#(Hx P W)∧(Hx P W).card<=c∧
 (M:I)/K-10*z n<=#(Hx P W):=by
 have⟨v,w⟩:=HD h;let Y:=qc Y;let i:=Y.1.2.2.2.2 _ v;let l:=(Eg.1 (X.2.2.1 _ (fo.2 i) (by
   rw[<-Y.2 _ (fo.2 i)];exact cZ.2 ⟨_,Z.2 ⟨v,rfl⟩⟩))).1
 exact⟨(Z.1 h).2.1,aC w,i.2,by unfold z;linarith⟩
lemma qO(c:Nat):(#(Icc 2 c):I)<=c:=aB.2 (by rw[lq];omega)
def liftX(K c M:Nat)(p:Y n->I)(y:I)(W:Y n):=
 y-csLog c #W-2*O K+(p W+#W*O M)
lemma manyB(X:0<(K:I))(Z:Ag n M K c r)(Y:P∈dF S K c r)
 {y:I} (h:∀W∈Ga P R,u W<=N (liftX K c M p y W)):
 (∑W∈Ga P R,Ht M c r u p W)<=c*N y:=by
 let f:=λ t=>y-csLog c t-2*O K;refine(Ip Y (λ i=>Ha r c i*N (f i))
  (λ _ _=>ak Hb (iB _).le) ?_).trans ?_
 ·intro W w
  unfold Ht;rw[bW (iB _),aT,<-lB,cY (u W)];exact E (h W w) Hb
 refine(Dl _ _ (N y) λ t ht=>Iy X Z (fo.1 ht).2
  (by unfold f;linarith)).trans ?_
 rw[aD];exact J (qO _) (iB _).le
include a
lemma many(Z:Ag n M K c r)(Y:P∈dF S K c r)(X:U n M u c)
 (y:I) (h:∀W∈Ga P R,A n M c #W+2*O K-p W<=y):
 (∑W∈Ga P R,Ht M c r u p W)<=c*N y:=by refine manyB a.kp Z Y ?_;intro W w;have⟨_,d1,d2,_⟩:=info Z Y W w;refine(X _ (d1.trans d2)).trans (Dy.2 ?_);unfold liftX csLog;let g:=h W w;unfold A at g;linarith[E (gL (FE.2 a.ln) (eD (M:I) (Av (qh n)))) (Av #W)]
lemma q9(Y:Ag n M K c r)(X:P∈dF S K c r)(V:U n M u c)
 (T:#R=M):HH (B a) P R r ((1-N (-1000000))*M) u (qh n) (-qK n M c r):=by
 let k:=gL a.kp (kn a);let m:=gL a.mp a.ml;let b:0<=qK n M c r:=by unfold qK d nu;positivity
 let Q:=a.bigN;let l:=lc a;let Z:=cp a;let D:=a.nl.trans a.large;unfold HH;rw[T];refine⟨EL,?_,?_⟩
 ·let F:=(many (R:=R) (p:=qo (B a)) a Y X V (0.4984*O n) (by
    intro W w;have⟨i,j,s,_⟩:=info Y X W w;unfold qo large;change _-(-C*_-2*0.00001*_)<=_;split
    ·rename_i e
     linarith[(right a (j.trans s) e).1,
      (aB.2 (j.trans s)).trans a.small,(dN Q).2.1]
    ·rename_i e
     linarith[(left a i (j.trans s) (iV e)).1]))
  let G:1000000*(c*N (0.4984*O n))<=N (0.499*O n):=by apply(DO (by positivity)).1;rw[fj (by norm_num) (by positivity),fj Z.ne' (iB _).ne',nj];linarith[DR (by norm_num:0<=(1000000:I))]
  let H:=E (nx.2 (by linarith:0<=0.4984*O n)) Z.le;let L:N (0.499*O n)<(qh n:I)+1:=BF _;change _-0.00001*(qh n:I)+_<=_;linarith
 let v:=many (R:=R) (p:=Hy (B a) P) a Y X V (O K-O c) (by
   intro W w;have⟨i,j,s,g1⟩:=info Y X W w;unfold Hy large;change _-(-C*_+C*_+_)<=_;split
   ·rename_i e
    let er:q1 (B a) (Hx P W)=Rw a #(Hx P W):=by unfold q1 Rw FP;dsimp only[B];ring
    rw[er];linarith[Ix a j s e g1]
   ·rename_i e
    linarith[(left a i (j.trans s) (iV e)).1])
 rw[DG,DA a.kp,DA Z,gZ _ Z.ne'] at v;let j:10*(100*z n)*K<=qR (B a):=(B a).err;linarith[kl a,J (zp a) a.kp.le]
def zB(n:Nat):=N (-0.001*O n)
lemma extra{u p y v:I}(h:0<=u)(g:u*N p<=N (y*O n))
 (i:y>=0)(e:v<=p+N ((-y-0.0015)*O n)):
 u*N v<=u*N p+zB n:=by
 let t:=N ((-y-0.0015)*O n);let Y:=a.bigN;let k:=J i (by linarith:0<=O n);let Z:0<t:=iB _;let l:t<=1/2:=by apply(DJ (by norm_num)).1;rw[ko (by norm_num) (by norm_num),mY];linarith[hI]
 let b:N t<=1+2*t:=by
  refine(Dx Z.le (by linarith)).trans
   ((bW (by linarith)).2 ?_)
  nlinarith
 let f:N (y*O n)*(2*t)<=zB n:=by apply(DO (by positivity)).1;unfold t;rw[fj (by positivity) (by positivity),nj,fj (by norm_num) (iB _).ne',nj];linarith[hI]
 change v<=p+t at e;refine(E (Dy.2 e) h).trans ?_;rw[lB,<-aT];linarith[E b (ak h (iB p).le),J g (by positivity:0<=2*t)]
def Iz(n M c:Nat)(r:fB)(t:Nat):=
 Ha r c t/t.factorial*(Ha r c t*N (q n M t))
lemma qu(Y:Ag n M K c r):
 Iz n M c r 2<=(dD c r)^2/d n+zB n:=by
 let f:=dD c r;let Z:=cp a;let X:=a.bigN;let p:=np a;have⟨_,_,fp,fl⟩:=fR Y (P6 Z);let h:f<=(n:I)*c:=fl.trans (J a.ml Z.le);let t:Iz n M c r 2=2*f^2*N (q n M 2):=by unfold Iz f;rw[Il,BC];push_cast;ring
 rw[t];refine(extra a (y:=0.0003) (p:=-2*O n) (by positivity) ?_ (by norm_num) ?_).trans
  (Ek ?_ EL)
 ·refine(J (E (kI fp h 2) (by norm_num:0<=(2:I))) (iB _).le).trans
   ((DO (by positivity)).1 ?_)
  rw[fj (by positivity) (iB _).ne',nj,fj (by norm_num) (by positivity),
   hL,fj p.ne' Z.ne']
  push_cast;linarith[hI,lc a]
 ·simp only[q,EE,Bj]
  let l:Iw n<=N (-0.0029*O n):=Dy.2 (by linarith);let e:3*N (-0.0029*O n)<=N ((-0.0003-0.0015)*O n):=by apply(DO (by positivity)).1;rw[fj (by norm_num) (iB _).ne',nj];linarith[DR (by norm_num:0<=(3:I))]
  linarith[a.mn]
 ·rw[jP,nh,lE (O _),lB,DA p]
  apply(dC (pd a)).2;rw[inv_eq_one_div,<-hJ,du];apply(bW (by positivity)).2;rw[d,cG];linarith[ak (bH f) p.le]
lemma IA(Z:Ag n M K c r)(v:0<nu M c):
 Iz n M c r c<=(r c:I)^2/nu M c+zB n:=by
 let Y:=a.bigN;let p:=np a;let f:0<(c.factorial:I):=eJ.2 (BB _);let h:=P6 (cp a);let l:=(fR Z h).1.trans a.ml;let i:c≠2:=by
  let k:(3:I)<=c:=by linarith[a.big]
  have:3<=c:=by exact_mod_cast k
  omega
 unfold Iz;rw[Im r h,EW _ f.ne',
  show(r c:I)*(r c*c.factorial*N (q n M c))=(r c:I)^2*c.factorial*N (q n M c) by ring]
 refine(extra a (p:=Q n M c) (y:=0.4981) (by positivity) ?_ (by norm_num) ?_).trans
  (Ek ?_ EL)
 ·refine(J (J (kI (Av _) l 2) f.le) (iB _).le).trans
   ((DO (by positivity)).1 ?_)
  rw[fj (by positivity) (iB _).ne',nj,fj (by positivity) f.ne',hL];push_cast;unfold Q;linarith[a.top]
 ·rw[q,bA i];unfold Q
  exact Ek EL (show Iw n<=_ from Dy.2 (by linarith))
 ·rw[aT,<-Fd]
  apply E _ (bH _);apply(dC v).2;let b:0<(M.choose c:I):=Fq v (by positivity);let t:=gL b (Bu c M);rw[ko (by have:=a.mp;positivity) f.ne',hL] at t;apply(fD (by positivity) zero_lt_one).1;rw[fj (by positivity) v.ne',mY,fj f.ne' (iB _).ne',nj,nu,
   fj b.ne' (by positivity),eX (by norm_num)]
  unfold Q;linarith
lemma qY(Z:Ag n M K c r)(Y:P∈dF S K c r)(O:U n M u c)(v:0<nu M c):
 (∑W∈Ga P R,u W*Ha r c #W/((M:I)-qh n)^#W)<=qK n M c r+0.001:=by
 let l:0<(M:I)-qh n:=FE.2 a.ln;refine(Ip Y (λ t=>Ha r c t*N (q n M t))
  (λ _ _=>ak Hb (iB _).le) ?_).trans ?_
 ·intro W w
  have⟨_,j,s,_⟩:=info Z Y W w;let i:=O W (j.trans s);rw[lB,DB,DA l] at i;rw[bW (by positivity),aT,cY (u W)];exact E i Hb
 let T:=(dD c r)^2/d n;let V:=(r c:I)^2/nu M c;let p:0<=T:=EA (bH _) (pd a).le;let Q:0<=V:=EA (bH _) v.le;let H:=a.bigN;let G:=gL a.kp (kn a);let X:2<=c:=by exact_mod_cast (by linarith[a.big]:(2:I)<=c)
 change(∑t∈Icc 2 c,Iz n M c r t)<=_;refine aM (b:=∑t∈Icc 2 c,((if t=2 then T else 0)+(if t=c then V else 0)+zB n))
  (aE ?_) ?_
 ·intro t ht
  have⟨i,j⟩:=fo.1 ht;split_ifs with h e e
  ·subst t;exact(qu a Z).trans (Ek (bJ Q) EL)
  ·subst t;simpa only[hO] using qu a Z
  ·subst t;simpa only[ir] using IA a Z v
  rw[ir,ir];apply Iy a.kp Z j;rw[show csLog c t=A n M c t-q n M t by unfold csLog A;ring];rcases jC (3*L n) (2*(t:I)) with y|y
  ·linarith[(right a j y).2.1 (EP j e)]
  linarith[(left a i j y).2 (by omega),J C1 (Av t),Av (α:=I) t]
 let w:c*zB n<=0.001:=by apply(fD (by have:=cp a;unfold zB;positivity) (by norm_num)).1;unfold zB;rw[fj (cp a).ne' (iB _).ne',nj,show(0.001:I)=(1000:I)⁻¹ by norm_num,lF];linarith[lc a,DR (by norm_num:0<=(1000:I))]
 rw[aH,aH,De,aD,sum_ite_eq',sum_ite_eq',
    aZ (fo.2 ⟨EL,X⟩),aZ (fo.2 ⟨X,EL⟩)]
 exact Ek EL ((J (qO _) (iB _).le).trans w)
omit a
end XT
open XT in
lemma ChecksThin_holds:w6:=by
 let t:Tendsto (λ n:Nat=>O n) atTop atTop:=Ed.comp tendsto_natCast_atTop_atTop;filter_upwards[t.eventually (eventually_ge_atTop ((10^11*C)^2))] with n h0;intro b x h k H hk _ hx j r u i hi A ha;change i∈lZ (AG H j) (k-j) (b-1) r (gR H) at hi
 have⟨_,pp,_⟩:=(Z.1 hi).2;let X:=FX u ha;let W:=u.2.2.1.1;let Y:=Iu h W (gw.1 (Z.1 ha).1);rw[X] at Y;let V:10^11*C<=z n:=by let l:=stats h.big (An h hx (AB hk) u.2.2.1 u.2.1);change _<=O n at h0;unfold z;exact DK (h0.trans l.nl)
 let a:=Iv h hx hk u V Y;have⟨v,w⟩:=Ir h hx (Iu h W (Subset.refl H));let p:1.99*O n<=O (AS (b-1)):=by
  rw[AS,hL,gX (by have:=(bw h).2.1;omega),kj];linarith[(dN h.big).2.2.2.2,h.big,hI,
   J h.bL.1 qL]
 let e:=u.2.2.2.2.2.2.1;let g:=ub a e v w p;exact⟨qh n,B a,Bh.mp a.ln,qY a e pp g (Ir h hx Y).1,q9 a e pp g X⟩
end
section
namespace DT
variable {n b c M K t k l:Nat}{H F Q P A:Ac n}{r:fB}{R S V U W X D:Y n}
 {e:Ef (Fin n)} {x z q β C:I}
def zC(Q:Ac n)(W:Y n):=Q.filter λ V=>¬Disjoint V W
def qr(Q:Ac n)(W:Y n):=fz (zC Q W)
def q2(W:Y n)(F:Ac n):=Disjoint (aI W) F
def qI(F Q:Ac n)(W V X:Y n):=
 X∪V∪fz (G Q∩F)∪qr F V∪qr Q (qr F W)
def qZ(F Q:Ac n)(W U:Y n):=q2 W F ∧ ¬FY U (zC Q (qr F W))
def IB(e:Ef (Fin n))(W U:Y n):=∀a,a∉W∪U->e a=a
lemma IC(s:W⊆R)(u:U∈R.powersetCard #W):
 ∃e:Ef (Fin n),Ee e∧R.image e=R∧W.image e=U∧IB e W U:=by
 let A:=(Du\(W∪U)).image λ a=>({a}:Y n);let p:fz A=Du\(W∪U):=by ext;simp[A,fz]
 have⟨h,t⟩:=ah.1 u;have⟨e,i,v,y,o⟩:=Hg (D:=A) (R:=R) (W:=W) (U:=U)
  (by rw[p];grind) (by rw[p];grind) t.symm
 refine⟨e,i,v,y,λ a m=>?_⟩;simpa using o {a} (hS (λ b=>({b}:Y n)) (ag.2 ⟨hR a,m⟩))
lemma qf(f:IB e W U)(a:Disjoint X W)(b:Disjoint X U):X.image e=X:=
 (Cl (g:=id) (λ i h=>f i (by simp[bg.1 a h,bg.1 b h]))).trans image_id
lemma qE{a d:Fin n}(p:({a,d}:Y n)∈F)(h:a∈W):d∈qr F W:=
 bN.2 ⟨_,Z.2 ⟨p,cD.2 ⟨a,by simp,h⟩⟩,by simp⟩
lemma one(Z:ev Q)(v:V∈Q)(w:W⊆V)(b:U∈Q){i:Fin n}(u:i∈U)(y:i∈W):U=V:=
 by_contra λ h=>bg.1 (Z b v h) u (w y)
lemma ID(T:ev Q)(v:V∈Q)(w:W⊆V)(i:Ee e)
 (f:IB e W U) (y:W.image e=U)(g:Disjoint U (qI F Q W V X))
 (p:q2 U (F∪G Q))(b:D∈Q):aI (D.image e)∩F⊆aI D∩F:=by
 let j:U.image e=W:=by rw[<-y];simp[Cm,Function.comp_def,i _]
 let a(m:Fin n) (h:m∈U):m∉V∧m∉qr F V∧m∉qr Q (qr F W):=by have:=bg.1 g h;simp only[qI,bF] at this;tauto
 let z(m d:Fin n) (l:m∈D) (r:d∈D) (ne:m≠d) (k:({e m,e d}:Y n)∈F):e m=m:=by
  apply f;intro t;rcases bF.1 t with t|t
  ·let h:=one T v w b l t
   let u:e m∈U:=y▸hS e t;by_cases s:d∈W
   ·exact bg.1 p (ah.2 ⟨iH u
      (dJ.2 (y▸hS e s)),kZ (e.injective.ne ne)⟩)
      (dG _ k)
   let o:d∈V:=h▸r;rw[f d (λ l=> (a d ((bF.1 l).resolve_left s)).1 o),pair_comm] at k;exact(a _ u).2.1 (qE k o)
  let h:e m∈W:=j▸hS e t;let s:d∉W:=λ s=>(a m t).1 (one T v w b r s▸l);let S:d∉U:=λ s=>bg.1 p
   (ah.2 ⟨iH t (dJ.2 s),kZ ne⟩)
   (cF _ (bN.2 ⟨D,b,ah.2
    ⟨iH l (dJ.2 r),kZ ne⟩⟩))
  rw[f d (by simp[s,S])] at k;exact(a _ t).2.2 (bN.2 ⟨D,Z.2
    ⟨b,cD.2 ⟨d,r,qE k h⟩⟩,l⟩)
 intro B h;have⟨u,k⟩:=aR.1 h;have⟨s,c⟩:=ah.1 u;obtain⟨m,d,t,rfl⟩:=card_eq_two.1 c;obtain⟨m,l,rfl⟩:=bG.1 (s (iZ ..));obtain⟨d,r,rfl⟩:=bG.1 (s (kM (jy _)));let ne:m≠d:=λ l=>t (bZ e l);refine aR.2 ⟨ah.2 ⟨?_,c⟩,k⟩;rw[z m d l r ne k,z d m r l ne.symm (by rwa[pair_comm])];exact iH l (dJ.2 r)
lemma qm(R:ev Q)(v:V∈Q)(w:W⊆V)
 (f:IB e W U) (y:W.image e=U) (g:Disjoint U (qI F Q W V X))
 (h:nN H Q) (S:F=G H):
 (#((G Q∩F)\(G (qz e Q)∩F)):I)<=
 if qZ F (qz e Q) W U then 0 else 4:=by
 let T:=(G Q∩F)\(G (qz e Q)∩F);have t {B:Y n} (l:B∈T):B∈aI V∩F∧¬qZ F (qz e Q) W U:=by
  have⟨j,o⟩:=ag.1 l;have⟨a,b⟩:=aR.1 j;have⟨D,d,m⟩:=bN.1 a;have⟨s,c⟩:=ah.1 m;have u:Disjoint B U:=bg.2 λ i p q=>bg.1 g q
   (by have h:i∈fz (G Q∩F):=bN.2 ⟨B,j,p⟩;unfold qI;grind)
  have r:¬Disjoint B W:=by
   intro r;apply o;exact aR.2 ⟨bN.2 ⟨_,hS _ d,ah.2
    ⟨(qf f r u) ▸ Cn e s,c⟩⟩,b⟩
  have⟨a,l,k⟩:=cD.1 r;have P:=one R v w d (s l) k;subst D;refine⟨aR.2 ⟨m,b⟩,?_⟩;rintro⟨p,q⟩;have h:¬B⊆W:=λ l=>bg.1 p (ah.2 ⟨l,c⟩) b;have⟨i,l,h⟩:=not_subset.1 h;apply q;refine⟨V.image e,Z.2 ⟨hS _ v,cD.2 ⟨i,?_,?_⟩⟩,y ▸ Cn e w⟩
  ·exact bG.2 ⟨i,s l,f _ (by have:=bg.1 u l;grind)⟩
  exact bN.2 ⟨B,Z.2 ⟨b,r⟩,l⟩
 split
 ·change(#T:I)<=0;rw[kK (s:=T) (λ _ l=>(t l).2 (by assumption))];simp
 exact_mod_cast (aC (show T⊆aI V∩F from λ _ l=>(t l).1)).trans (S.symm ▸ h _ v)
lemma un{α γ:Type}[DecidableEq γ]{A:Finset α}{f:α->Finset γ}
 (h:∀i∈A,(#(f i):I)<=z):(#(A.biUnion f):I)<=#A*z:=by rw[<-aD,<-De];exact(aB.2 ek).trans (by rw[fu];exact aE h)
lemma tc(W:Y n)(d:∀i:Fin n,(#{V∈Q|i∈V}:I)<=z):
 (#(zC Q W):I)<=#W*z:=by
 let h:zC Q W⊆W.biUnion λ i=>Q.filter λ V=>i∈V:=by intro B b;have⟨y,l⟩:=Z.1 b;have⟨i,p,q⟩:=cD.1 l;exact bN.2 ⟨i,q,Z.2 ⟨y,p⟩⟩
 exact(aB.2 (aC h)).trans (un (λ i _=>d i))
lemma td(W:Y n)(d:ev Q):(#(zC Q W):I)<=#W:=by
 rw[<-Fc (#W:I)];refine tc W λ i=>?_
 norm_cast;apply iQ.2;intro U u V v;exact by_contra λ h=>bg.1
  (d (Z.1 u).1 (Z.1 v).1 h) (Z.1 u).2 (Z.1 v).2
lemma ub(A:Ac n)(p:∀V∈A,(#V:I)<=z):(#(fz A):I)<=#A*z:=un p
lemma tw{V:Y n}(v:V∈G Q):(#V:I)=2:=by exact_mod_cast (ah.1 (cR Q v)).2
lemma IE(d:∀i:Fin n,(#{V∈G H|i∈V}:I)<=z):
 (#(G H):I)<=n*z:=by
 let s:G H⊆zC (G H) Du:=by intro V v;have⟨i,p⟩:=cZ.1 (show 0<#V by have:=(ah.1 (cR H v)).2;omega);exact Z.2 ⟨v,cD.2 ⟨i,p,hR _⟩⟩
 simpa using(aB.2 (aC s)).trans (tc _ d)
set_option maxRecDepth 4096 in
lemma IF(m:(n:I)<=2*((#R:I)-1))(X:(t:I)<=z)
 (T:z^1000=(n:I))(Y:1000<=z) (P:(#D:I)<=z^605)
 (Q:(#F:I)<=z^1515) (W:∀B∈F,#B=2):
 let Z:=(R.powersetCard t).filter λ U=>Disjoint U D∧q2 U F
 (#(R.powersetCard t):I)<=N (1/z^300)*#Z:=by
 let p:0<z:=by linarith
 let o:1<=z:=by linarith
 let S:2<=#R:=by
  let h:=fW (n:=1000) o;exact_mod_cast (show(2:I)<=#R by
    let u:=qa o 1 1000;rw[jO,T] at u;linarith)
 let B:=R.powersetCard t;let Z:=B.filter λ U=>Disjoint U D∧q2 U F;let u(V) (v:V∈F):
   (∑U∈B,if 2<=#(U∩V) then (1:I) else 0)<=#B*(1/z^990)^2:=by
  apply lL V S (by positivity);rw[W _ v,eZ,<-Es,dC (by positivity)];rw[gX (by omega),nB];push_cast;let h:=J X (by positivity:0<=2*z^990);linarith[qa o 991 999,
   J Y (qb z 999)]
 let a:(∑U∈B,if 1<=#(U∩D) then (1:I) else 0)<=#B*(1/z^350)^1:=by apply lL D (by omega) (by positivity);rw[kA,eZ,<-Es,dC (by positivity)];let h:=J (bk P X (Av _) (by positivity)) (qb z 350);linarith[qa o 956 999,J Y (qb z 999)]
 let b:(#B:I)<=#Z+((#B:I)*(1/z^350)^1+(#F:I)*(#B*(1/z^990)^2)):=by
  let s:=aE u;rw[De,aD,fE] at s;refine aM ?_ (Ek EL (Ek a s));change(#B:I)<= (#{U∈B|Disjoint U D∧q2 U F}:I)+_;rw[<-jM,<-aH,<-aH]
  conv_lhs=> rw[<-Fc (#B:I),<-aD,<-De]
  refine aE λ U _=>?_;let w:0<=∑V∈F,if 2<=#(U∩V) then (1:I) else 0:=by positivity
  by_cases l:Disjoint U D
  ·by_cases y:q2 U F
   ·rw[aZ ⟨l,y⟩];split<;>linarith
   have⟨V,j,h⟩:=cD.1 y;let z:=gD (f:=λ V=>if 2<=#(U∩V) then (1:I) else 0)
    (s:=F) (by intros;split<;>norm_num) h
   rw[aZ (by rw[fJ.2 (ah.1 j).1,W _ h])] at z;split_ifs<;>linarith
  let i:1<=#(U∩D):=cZ.2 (by
    have⟨a,p,q⟩:=cD.1 l;exact⟨a,aR.2 ⟨p,q⟩⟩)
  rw[aZ i];split<;>linarith
 let j:((#B:I)*(1/z^350)^1+(#F:I)*(#B*(1/z^990)^2))*(1/z^300+1)<=#B*(1/z^300):=by
  calc
   _<=((#B:I)*(1/z^350)^1+z^1515*(#B*(1/z^990)^2))*2:=by have:1/z^300<=1:=bV (by norm_num) (fW o) |>.trans (by norm_num);exact bk (Ek EL (J Q (by positivity))) (by linarith) (by positivity) (dX (by positivity) (ak (iL p.le _) (by positivity)))
   _<=_:=by field_simp;rw[aT];apply E _ (Av _);linarith[qa o 115 164,J Y (qb z 164),fW (n:=164) o]
 refine aM ?_ (J (fg _) (Av #Z));linarith[J b (by positivity:0<=1/z^300+1)]
def qX(F Q:Ac n)(W U:Y n):I:=if qZ F Q W U then 0 else 4
def qx(c:Nat)(r:fB)(F:Ac n)(M:Nat)(z:I)(W:Y n):=
 N (2/z^300)/(M.choose #W)*
 ((if q2 W F then 1 else N 4)*(Ha r c #W/(#W).factorial)+N 4*z^520*c.choose #W)
lemma cost(Y:Q∈dF R K c r)(X:(#(qr F W):I)<=z^520):
 (∑U∈R.powersetCard #W with FY U Q,
   N (2/z^300)/(R.card.choose #W)*N (qX F Q W U))<=qx c r F #R z W:=by
 let A:={U∈R.powersetCard #W|FY U Q};let B:=zC Q (qr F W);let p:=qc Y;let b:(#{U∈A|FY U B}:I)<=z^520*c.choose #W:=by
  let s:{U∈A|FY U B}⊆B.biUnion λ V=>V.powersetCard #W:=by intro U u;have⟨a,V,v,i⟩:=Z.1 u;exact bN.2 ⟨V,v,ah.2 ⟨i,(ah.1 (Z.1 a).1).2⟩⟩
  refine(aB.2 (aC s)).trans (aM (un ?_) (J
   ((td _ p.1.2.1).trans X) (Av _)))
  intro V v;rw[aP];exact aB.2 (cH _ (p.1.2.2.2.2 V (Z.1 v).1).2)
 unfold qx;rw[<-CK];refine E ?_ (by positivity);let y:I:=if q2 W F then 1 else N 4;let a:(#A:I)<=Ha r c #W/(#W).factorial:=
  (dC (eJ.2 (BB _))).2 (Hc Y _ _)
 rw[aT (N 4)];change(∑i∈A,_)<=_;refine aM ?_ (Ek (E a (by unfold y;split<;>positivity:0<=y))
   (E b (iB _).le))
 rw[cY y,cY (N _),<-aD,<-aD,<-De,<-De,
  bv (s:=A),<-aH]
 refine aE λ U _=>?_;simp only[qX,qZ,y,B];by_cases t:q2 W F<;>by_cases p:FY U (zC Q (qr F W))<;>simp[t,p];linarith[iB (4:I)]
lemma IG{f:Y n->I}(p:∀i∈Q,|f i|<=x)(h:∀i∈P,|f i|<=x)
 (a:#Q=#P) (d:(#(Q\P):I)<=z)(xp:0<=x):
 (∑i∈Q,f i)-(∑i∈P,f i)<=2*z*x:=by
 let s:(#(P\Q):I)<=z:=by rw[kH,a,cU] at d;rwa[kH]
 let v(A B:Ac n) (g:∀i∈A,|f i|<=x) (m:(#(A\B):I)<=z):
   |∑i∈A\B,f i|<=z*x:=by refine(Eh ..).trans (aM ?_ (J m xp));rw[<-aD,<-De];exact aE λ i l=>g i (ag.1 l).1
 let i:=io (f:=f) (aN:Q∩P⊆Q);let j:=io (f:=f) (aN:P∩Q⊆P);rw[sdiff_inter_self_left] at i j;rw[cU] at i;linarith[(Eg.1 (v Q P p d)).2,(Eg.1 (v P Q h s)).1]
def zE(b:Nat)(H:Ac n)(S:Y n)(β:I)(B:Y n):I:=
 (if B∈G H then 0 else -jQ b H B)-(if B∈aI S then β else 0)
lemma qV(Y:nN H Q)(Z:dS H Q<=bE n (55/100)):
 If b c H S β q C Q=N (C+(#(G Q∩G H):I)*O 2+
 (∑B∈G Q,zE b H S β B)+∑B∈Q,if #B=c∧B⊆S then -q else 0):=by
 let a:iF b H Q=N ((#(G Q∩G H):I)*O 2+
  ∑B∈G Q,if B∈G H then (0:I) else -jQ b H B):=by
  let e:G Q∩G H=(G Q).filter λ B=>B∈G H:=by ext;simp
  rw[iF,aZ Y,e,<-aD,<-De,bv,<-aH,my];apply prod_congr rfl;intro B _;split<;>simp[DA (by norm_num:(0:I)<2)]
 let j:G Q∩aI S=(G Q).filter λ B=>B∈aI S:=by ext;simp
 let e:ey c Q S=(#{U∈Q|#U=c∧U⊆S}:I):=by unfold ey num;congr 2;ext;simp
 simp only[If,aZ Z,HY,a,<-lB,HM,zE,bC,
  <-bv,De,aD,e,j]
 congr 1;ring
set_option maxRecDepth 24576 in
set_option maxHeartbeats 6000000 in
lemma q8(M:Q∈dF R K c r)(v:V∈Q)(w:W⊆V)(i:Ee e)
 (re:R.image e=R) (f:IB e W U) (y:W.image e=U)(g:Disjoint U (qI (G H) Q W V X))
 (p:q2 U (G H∪G Q)) (E:nN H Q)(x:dS H Q<=bE n (55/100))
 (zp:1000<=z) (cz:(c:I)<=z) (qp:|q|<=1/z^400)
 (bp:∀B∈aI (Du:Y n),|zE b H S β B|<=1/z^400):
 N (1/z^300)*If b c H S β q C Q<=
 N (2/z^300)*N (qX (G H) (qz e Q) W U)*If b c H S β q C (qz e Q):=by
 let P:=qz e Q;let F:=G H;let T:=Hf i re M;let pi:(#(G Q):I)=#(G P):=(GB M).trans (GB T).symm;let M:=qc M;let T:=qc T;let L:=M.1.2.1;let u:=λ D d=>ID L v w i f y g p (D:=D) d;let cc:nN H P:=by intro B b;obtain⟨D,d,rfl⟩:=bG.1 b;exact(aC (u _ d)).trans (E _ d)
 let l:G P∩F⊆G Q∩F:=by intro B h;have⟨a,b⟩:=aR.1 h;have⟨V,v,j⟩:=bN.1 a;obtain⟨D,d,rfl⟩:=bG.1 v;exact aR.2 ⟨bN.2 ⟨_,d,(aR.1 (u D d (aR.2 ⟨j,b⟩))).1⟩,b⟩
 let ii:dS H P<=bE n (55/100):=by apply aM _ x;unfold dS;rw[cU,cU (G H)];exact aB.2 (aC l)
 let a:=qm L v w f y g E rfl;rw[dV l,gX (aC l)] at a;let h:0<=qX F P W U:=by unfold qX;split<;>norm_num
 let r1:(#(G Q∩F):I)*O 2-(#(G P∩F):I)*O 2<=qX F P W U:=by rw[<-nI];exact(J a qL).trans (eT h (by linarith[hI]))
 let m:(#(Q\P):I)<=2*z:=by
  let s:Q\P⊆zC Q (W∪U):=by intro D d;have⟨k,t⟩:=ag.1 d;refine Z.2 ⟨k,λ l=>t ?_⟩;exact bG.2 ⟨D,k,Cl (g:=id) (λ a h=>f a (bg.1 l h)) |>.trans image_id⟩
  let wz:(#W:I)<=z:=(aB.2
    ((aC w).trans (M.1.2.2.2.2 V v).2)).trans cz
  refine(aB.2 (aC s)).trans ((td _ L).trans
    ((aB.2 (dK ..)).trans ?_))
  rw[dI,<-y,BS _ e.injective];linarith
 let ee:(#(G Q\G P):I)<=2*z*z^2:=by
  let s:G Q\G P⊆(Q\P).biUnion aI:=by intro A a;have⟨s,t⟩:=ag.1 a;have⟨D,d,k⟩:=bN.1 s;exact bN.2 ⟨D,ag.2 ⟨d,λ l=>t (bN.2 ⟨_,l,k⟩)⟩,k⟩
  refine(aB.2 (aC s)).trans ((un ?_).trans (J m (bH _)));intro D d;rw[aI,aP];exact(aB.2 (fd ..)).trans
   (by rw[Bm];exact kI (Av _) ((aB.2 ((M.1.2.2.2.2 D (ag.1 d).1).2)).trans cz) _)
 let zz:0<z:=by linarith
 let d:=IG (λ B h=>bp B (cR Q h)) (λ B h=>bp B (cR P h))
  (Nat.cast_injective pi) ee (by positivity)
 let j(B:Y n):|(if #B=c∧B⊆S then -q else 0)|<=1/z^400:=by
  split
  ·rwa[abs_neg]
  rw[abs_zero];positivity
 let k:=IG (λ B _=>j B) (λ B _=>j B) (M.1.2.2.2.1.trans T.1.2.2.2.1.symm) m (by positivity);let r2:2*(2*z*z^2)*(1/z^400)+2*(2*z)*(1/z^400)<=1/z^300:=by
  field_simp;let o:1<=z:=by linarith
  linarith[qa o 2 98,fW (n:=98) o,
   J zp (qb z 98)]
 rw[qV E x,qV cc ii,<-lB,<-lB,<-lB,Dy];dsimp only[P,F] at r1 d ⊢;rw[show 2/z^300=1/z^300+1/z^300 by ring];linarith
lemma IH(L:Ag n M K c r)(E:(M:I)<=n)(Y:Q∈dF R K c r)(v:V∈Q)(w:W⊆V)(S:(c:I)<=z)
 (T:1000<=z) (O:z^1000=(n:I))(C:dS H Q<=z^550) (N:(#X:I)<=z^600)
 (U:∀i:Fin n,(#{V∈G H|i∈V}:I)<=z^511):
 (#(qI (G H) Q W V X):I)<=z^605∧(#(G H∪G Q):I)<=z^1515:=by
 let o:1<=z:=by linarith
 let P:0<=z:=by linarith
 let F:=GB Y;let Y:=qc Y;let q(D) (d:D∈Q):(#D:I)<=z:=(aB.2 (Y.1.2.2.2.2 D d).2).trans S;let a(D) (h:(#D:I)<=z):(#(qr (G H) D):I)<=z^512*2:=by
  unfold qr;rw[pow_succ'];exact(ub _ (λ B b=>(tw (Z.1 b).1).le)).trans
   (J ((tc D U).trans (J h (by positivity))) (by norm_num))
 let j:=(ub (zC Q (qr (G H) W)) (λ B b=>q B (Z.1 b).1)).trans
  (J ((td _ Y.1.2.1).trans (a W ((aB.2 (aC w)).trans (q V v)))) P)
 let k:=(ub (G Q∩G H) (λ B b=>(tw (aR.1 b).1).le)).trans
  (J (by rw[cU];exact C:(#(G Q∩G H):I)<=z^550) (by norm_num))
 have u {α:Type} [DecidableEq α] (B D:Finset α):(#(B∪D):I)<=#B+(#D:I):=by exact_mod_cast dK B D
 constructor
 ·unfold qI
  let l:=(u ..).trans (Ek ((u X V).trans (Ek N (q V v))) k);refine((u ..).trans (Ek ((u ..).trans (Ek l (a V (q V v)))) j)).trans ?_;linarith[qa o 600 604,qa o 1 604,
   qa o 550 604,qa o 512 604,qa o 513 604,
   J T (qb z 604),fW (n:=604) o]
 let l:=F.le.trans ((fR L ( (Y.1.2.2.2.2 V v).1.trans (Y.1.2.2.2.2 V v).2)).2.2.2.trans
  (bk E S (Av _) (Av _)))
 refine((u ..).trans (Ek (IE U) l)).trans ?_;rw[<-O];linarith[qa o 1511 1514,qa o 1001 1514,
  J T (qb z 1514),fW (n:=1514) o]
set_option maxRecDepth 24576 in
lemma qq(rr:Ag n M K c r)(rm:#R=M)(mn:(M:I)<=n)
 (m:(n:I)<=2*((#R:I)-1))(cm:c<=M)
 (O:(c:I)<=z) (P:1000<=z) (L:z^1000=(n:I))(zt:bE n (55/100)=z^550)
 (T:∀i:Fin n,(#{V∈G H|i∈V}:I)<=z^511)
 (qp:|q|<=1/z^400) (bp:∀B∈aI (Du:Y n),|zE b H S β B|<=1/z^400):
 Ia R K c r (If b c H S β q C) (qx c r (G H) M z) ⌊z^600⌋₊:=by
 let zz:0<z:=by linarith
 let F:=G H;refine⟨λ W=>?_,?_⟩
 ·unfold qx;have:=Hb (r:=r) (c:=c) (l:=#W);split<;>positivity
 intro W s lo hi;let E:=(aB.2 hi).trans O;let ne:(#(qr F W):I)<=z^520:=by
  refine(ub _ (λ B b=>(tw (Z.1 b).1).le)).trans
   ((J ((tc W T).trans (J E (by positivity))) (by norm_num)).trans ?_)
  let o:1<=z:=by linarith
  linarith[qa o 512 519,fW (n:=519) o,J P (qb z 519)]
 let sw(U:Y n):∃e:Ef (Fin n),U∈R.powersetCard #W->
    Ee e∧R.image e=R∧W.image e=U∧IB e W U:=by
  by_cases u:U∈R.powersetCard #W
  ·have⟨e,j⟩:=IC s u;exact⟨e,λ _=>j⟩
  exact⟨1,λ j=>False.elim (u j)⟩
 choose e he using sw
 let g:=If b c H S β q C;let w:=λ U Q=>N (2/z^300)/(R.card.choose #W)*N (qX F Q W U);refine⟨e,w,λ U u=>?_,λ U Q=>by unfold w;positivity,λ Q a=>?_,?_⟩
 ·have⟨i,h,y,f⟩:=he U u
  exact⟨i,h,y,λ _=>qf f⟩
 ·rw[<-rm];exact cost a ne
 intro X _ l _ Q a v;have⟨V,d,v⟩:=v;let x(U):0<=w U (qz (e U) Q)*g (qz (e U) Q):=by
  refine ak (by unfold w;positivity) ?_;unfold g If;split
  ·exact ak (Gw ..) (iB _).le
  exact EL
 by_cases h:0<g Q
 case neg=>exact(le_of_not_gt h).trans (Dq λ U _=>x U)
 let j:dS H Q<=bE n (55/100)∧nN H Q:=by unfold g If HY iF at h;split_ifs at h<;>first | exact⟨by assumption,by assumption⟩ | simp_all only[eL,lt_self_iff_false]
 let D:=qI F Q W V X;let B:=(R.powersetCard #W).filter λ U=>Disjoint U D∧q2 U (F∪G Q);have⟨db,fb⟩:=IH rr mn a d v O P L (j.1.trans_eq zt)
  ((aB.2 l).trans (BD (by positivity))) T
 let r:=IF m E L P db fb (λ B b=>(bF.1 b).elim
  (λ h=>(ah.1 (cR H h)).2)
  (λ h=>(ah.1 (cR Q h)).2))
 let sub:B⊆(R\X).powersetCard #W:=by
  intro U u;have⟨k,i,_⟩:=Z.1 u;have⟨l,t⟩:=ah.1 k;exact ah.2 ⟨λ a p=>ag.2 ⟨l p,λ q=>bg.1 i p
    (by unfold D qI;grind)⟩,t⟩
 refine aM ?_ (ao sub (λ U _ _=>x U));let A:0<(R.card.choose #W:I):=eJ.2 (fF (by omega));rw[aP] at r
 calc
  g Q<=∑_∈B,N (1/z^300)*g Q/(R.card.choose #W):=by rw[De,aD,<-hJ,dC A];linarith[J r h.le]
  _<=_:=by
   refine aE λ U u=>?_;have⟨k,m,p⟩:=Z.1 u;have⟨i,l,y,f⟩:=he _ k;refine(Ev (q8 (C:=C) a d v i l f y m p j.2 j.1 P O qp bp)
    A.le).trans_eq ?_
   unfold w F;ring
lemma qk(B:Y n)(u:B∈aI Du)(W:2<=b)(T:4<=(n:I)):
 0<=dU b H B∧dU b H B<=2*bS n b:=by
 let A:={U∈eF b H|B∈aY H U};let k(U) (a:U∈A):B⊆U∧#U=b∧(aI U∩G H).card<=1:=by
  have⟨v,w⟩:=Z.1 a;have⟨o,l⟩:=ag.1 v;exact⟨(ah.1 (ag.1 w).1).1,(ah.1 (ag.1 o).1).2,
   Nat.le_of_not_gt (λ h=>l (Z.2 ⟨o,h⟩))⟩
 let e:(#A:I)<= (n-2).choose (b-2):=by
  let a:#A<=#((Du\B).powersetCard (b-2)):=by
   apply lI (λ U=>U\B)
   ·intro U h
    exact ah.2 ⟨dk (bT _) (Subset.refl _),
     by rw[dV (k _ h).1,(k _ h).2.1,(ah.1 u).2]⟩
   intro U h V v i;dsimp at i;rw[<-(jL (k _ h).1),<-(jL (k _ v).1),i]
  rw[aP,dV (bT _),bB,(ah.1 u).2] at a;exact_mod_cast a
 unfold dU;refine⟨by unfold cI AS;positivity,?_⟩;let X:0<d n:=by rw[d,cG];nlinarith
 calc
  _<=∑_∈A,2*cx b:=by apply aE;intro U a;have⟨_,v,j⟩:=k _ a;rw[fS v,cI,cI,aY,AS,AS,bW (by positivity),Fd];rw[du,dC (by positivity),Fp,<-pow_succ'];exact fT (by norm_num) (by rw[kH,cU];omega)
  _<=_:=by
   rw[De,aD];refine(J e (ak (by norm_num) (cE _).le)).trans_eq ?_;let t:n.choose b*b.choose 2=n.choose 2*(n-2).choose (b-2):=hZ W;let a:=bZ (Nat.cast:Nat->I) t;rw[ku,ku] at a;rw[bS,<-hJ,eq_div_iff X.ne'];change _*(n.choose 2:I)=2*((n.choose b:I)*cx b*(b.choose 2:I))
   linarith[bZ (λ x:I=>x*cx b) a]
set_option maxRecDepth 24576 in
lemma IN(h:bs n b x)(u:W∈aI Du):|zE b H ∅ 0 W|<=5/(aV n)^450:=by
 let z:=aV n;let l:1000<=z:=h.small.2.2.2;let p:0<z:=by linarith
 let o:1<=z:=by linarith
 let Y:=zx n;have⟨n4,b2,_⟩:=bw h;have⟨a,d1⟩:=qk (H:=H) W u b2 n4;let Z:0<=bS n b:=by linarith
 let T:d b<=z^2:=(aB.2 (fd ..)).trans
  (by rw[Bm];exact kI (Av _) h.small.2.1 _)
 let V:(n:I)^2<=4*d n:=by rw[d,cG];nlinarith
 let hi:bS n b<=1/z^450:=by
  let X:nu n b<=z^1510:=by unfold z;rw[h.mean,cW];exact jv (by linarith) (by push_cast;linarith[h.hi])
  rw[bS,iJ (by nlinarith) (by positivity),Fp];refine(J (bk X T (Av _) (by positivity)) (by positivity)).trans ?_;rw[<-Y] at V;linarith[qa o 1962 1999,fW (n:=1999) o,J l (qb z 1999)]
 let U:bS n b<=1:=hi.trans (bV (by norm_num) (fW o) |>.trans (by norm_num));let g:(d b-1)*bS n b<=1:=by refine(J (by linarith:d b-1<=z^2) Z).trans ((E hi (bH _)).trans ?_);rw[Fd,Ex (by positivity)];exact fT o (by decide)
 let t:0<=d b:=Av _;let v:=E (by nlinarith:-1<=(d b-1)*bS n b) a;change _<=5/z^450;rw[show 5/z^450=5*(1/z^450) by ring];simp only[zE,jQ,ite_self,N6];split<;>apply Eg.2<;>constructor<;>
  linarith[E g a,E U Z,bH (bS n b)]
lemma qv(h:bs n b x)(Q:0<=β)(R:β<=1/(aV n)^450)
 (B:Y n)(u:B∈aI Du):|zE b H S β B|<=1/(aV n)^400:=by
 let z:=aV n;let l:1000<=z:=h.small.2.2.2;let p:0<z:=by linarith
 let o:1<=z:=by linarith
 let j:6/z^450<=1/z^400:=by rw[iJ (by positivity) (by positivity)];linarith[qa o 400 449,fW (n:=449) o,J l (qb z 449)]
 rw[show zE b H S β B=zE b H ∅ 0 B-(if B∈aI S then β else 0) by simp[zE]]
 let w:=Eg.1 (IN (H:=H) h u);rw[show 6/z^450=5/z^450+1/z^450 by ring] at j;unfold z at j
 split<;>apply Eg.2<;>constructor<;>linarith only[j,w.1,w.2,Q,R]
def qy(s:nK n M K c):Hw M K c:=by
 let u:=(M:I)/K;let v:=0.825-((c:I)-u)*O 2/2;let a:=gC (0.02:I) v;let b:=eK (0.02:I) v;refine⟨0.02,0.0001,5000,u/10^11,min 0.02 v,by norm_num,by norm_num,?_,
  by norm_num,by norm_num,?_,?_,a,by linarith,?_⟩
 ·let h:=cX (by norm_num:0<(0.02:I)⁻¹)
  rw[lF] at h;linarith
 ·unfold u;linarith[s.low,s.far,s.large]
 ·unfold u;linarith[bI (M:I) s.kp.ne',s.mp]
 exact kP.1 b
def BX(f:Prop->Prop->Prop->Prop)(b:Nat)(y:I)(H P:Ac n)(S R:Y n)(M K:Nat)(r:fB)(s:nK n M K (b-1)):=
 let c:=b-1;let β:=dD c r/d M;let q:=if y<=46/100 then (r c:I)/nu M c else 0;let C:=β^2*d #(S∩R)+q^2*nu #(S∩R) c;let Y0:=HM c β q R P;let g:=If b c H S β q C;let u:=HO c (O 2+bE n (-45/100)) 0;let l:=⌊aV n^600⌋₊;let a:=qx c r (G H) M (aV n)
 let B:=qy s;let G0:=bE n 0.57
 f (∀Q∈dF R K c r,iU b H Q-> g Q<=lY b H K r R*N G0)
 (C+β*(∑W∈HJ R S 2,a W)+q*(∑W∈HJ R S c,a W)<=
   β*dD c r+q*r c+0.001)
 ((∑W∈Ga P R,u W*a W)<=Y0+0.001∧
 G0-Y0+1+O #R-B.η*l+(∑W∈Ga P R,Ht #R c r u (qo B) W)<= -7∧
 G0-Y0+1+O #R-qR B+(∑W∈Ga P R,Ht #R c r u (Hy B P) W)<= -7)
def RX(f:Prop->Prop->Prop->Prop):=Reg λ n b x=>∀k (H:Ac n),kU n k->(dE b H).Nonempty->
 (996/1000<x->∀M K r,fQ b k (x-1) H M K r->
  ∀i∈(dA b k (x-1) H M K r).C,∀A∈AT b k (x-1) H M K,
   ∀s:nK n M K (b-1),BX f b (x-1) H i.2 (cC i.1) (cC A) M K r s)
def Rest:=RX (λ p q r=>p∧q∧r)
def KE:=RX (λ p q _=>p∧q)
def KF:=RX (λ _ _ r=>r)
end DT
end
namespace DT
section
variable {n b c M K k t:Nat}{H F Q A:Ac n}{r:fB}{R S W:Y n}{x z q β C:I}
namespace RA
structure qA(n M K c:Nat)(r:fB)(H:Ac n)(R:Y n)(z:I):Prop where
 rr:Ag n M K c r
 rm:#R=M
 mn:(M:I)<=n
 m:(n:I)<=2*((#R:I)-1)
 cm:c<=M
 hc:2<=c
 cz:(c:I)<=z
 zp:1000<=z
 zn:z^1000=(n:I)
 deg:∀i:Fin n,(#{V∈G H|i∈V}:I)<=z^511
 dm:(n:I)^2<=4*d M
 dp:0<d M
variable (a:qA n M K c r H R z)
include a
lemma ef:dD c r<=z^1001:=by
 rw[iK,a.zn];exact(fR a.rr (by have:=a.hc;omega)).2.2.2.trans
   (bk a.mn a.cz (Av _) (Av _))
lemma qN:dD c r*z^990<=d M:=by
 let p:=qd a.zp;let b:=a.dm;rw[<-a.zn] at b;refine(J (ef a) (by positivity)).trans ?_;linarith[qa p 1991 1999,fW (n:=1999) p,
  J a.zp (qb z 1999)]
lemma IJ:(#(G H):I)<=z^1511:=by refine(IE a.deg).trans_eq ?_;rw[<-a.zn];ring
lemma IK(h:F⊆G H):G F=F∧∀i:Fin n,(#{V∈G F|i∈V}:I)<=z^511:=by
 have s (B) (b:B∈F):#B=2:=(ah.1 (cR H (h b))).2;let e:G F=F:=by
  ext B;constructor
  ·intro y
   have⟨V,v,u⟩:=bN.1 y;have⟨i,j⟩:=ah.1 u;rwa[aL i (by rw[j,s V v])]
  exact λ b=>bN.2 ⟨B,b,ah.2 ⟨Subset.refl _,s B b⟩⟩
 rw[e];exact⟨rfl,λ i=>(aB.2 (aC (jS _ h))).trans (a.deg i)⟩
def IL(R:Y n)(K c:Nat)(r:fB)(F:Ac n):=
 (dF R K c r).filter λ Q=>Disjoint (G Q) F
lemma qG(h:F⊆G H)(w:#W=2):
 let E0:=IL R K c r F
 (#{Q∈E0|W∈G Q}:I)*d M<=2*#E0*dD c r:=by
 intro E0;have p:1<=z:=by linarith[a.zp]
 have u:=qa p 1 300;rw[jO] at u;have y:N (1/z^300)<=2:=by rw[<-DJ (by norm_num)];have f:1/z^300<=1/2:=bV (by norm_num) (by linarith[a.zp]);linarith[gG]
 let B:=R.powersetCard 2;let D:={Q∈E0|W∈G Q};by_cases de:D.Nonempty
 case neg=>
  change(#D:I)*_<=_;rw[gT.1 de,dY,gE,eL];exact ak (by positivity) (fR a.rr (by have:=a.hc;omega)).2.2.1
 have⟨Q,v⟩:=de;have⟨e,i⟩:=Z.1 v;have⟨V,l,j⟩:=bN.1 i;have s:W⊆R:=by have t:=(Z.1 e).1;let t:=qc t;rw[<-t.1.2.2.1];exact λ _ b=>bN.2 ⟨V,l,(ah.1 j).1 b⟩
 have L(U:Y n):∃e:Ef (Fin n),U∈B->
    Ee e∧R.image e=R∧W.image e=U∧IB e W U:=by
  by_cases k:U∈B
  ·have⟨e,j⟩:=IC s (show U∈R.powersetCard #W by rw[w];exact k)
   exact⟨e,λ _=>j⟩
  exact⟨1,λ j=>False.elim (k j)⟩
 choose f hf using L
 let T:=λ U Q=>qz (f U) Q∈E0∧U∈G (qz (f U) Q);have O(P) (C:P∈D):d M<=2*(#{U∈B|T U P}:I):=by
  have⟨k,i⟩:=Z.1 C;have⟨V,l,j⟩:=bN.1 i;have b:=(ah.1 j).1;have⟨t,g⟩:=Z.1 k;have⟨o,dd⟩:=IK a h;have J:dS F P<=z^550:=by rw[dS,o,cU,aQ.1 g];simp;positivity
  have⟨db,fb⟩:=IH (X:=∅) a.rr a.mn t l b a.cz a.zp a.zn J (by simp;positivity) dd;have m:=IF a.m ((aB.2 a.hc).trans a.cz) a.zn a.zp db fb
    (λ B b=>(bF.1 b).elim (λ l=>(ah.1 (cR F l)).2)
    (λ l=>(ah.1 (cR P l)).2))
  rw[aP,a.rm] at m;refine m.trans (bk y (aB.2 (aC ?_)) (Av _) (by norm_num));intro U h;have⟨k,r,su⟩:=Z.1 h;have⟨i,re,y,fx⟩:=hf _ k;refine Z.2 ⟨k,⟨Z.2 ⟨Hf i re t,?_⟩,bN.2
   ⟨_,hS _ l,ah.2 ⟨(show U⊆V.image (f U) from(Cn (f U) b) |> λ h=>by rwa[y] at h),(ah.1 k).2⟩⟩⟩⟩
  let t:=qc t;apply bg.2;intro A d u;have⟨V,v,j⟩:=bN.1 d;obtain⟨X,x,rfl⟩:=bG.1 v;have m:=ID t.1.2.1 l b i fx y r su x (aR.2 ⟨j,o.symm ▸ u⟩);exact bg.1 g (bN.2 ⟨X,x,(aR.1 m).1⟩) u
 have S(U) (u:U∈B):(#{P∈D|T U P}:I)<=#{P∈E0|U∈G P}:=by
  apply aB.2;apply lI (qz (f U))
  ·exact λ _ h=>Z.2 (Z.1 h).2
  exact(show Ee (qz (f U)) from Hd (hf U u).1).injective.injOn
 have l:=aE O;rw[De,aD,<-CK] at l;refine l.trans ?_;simp_rw[<-jM];have u:=aE S;simp_rw[<-jM] at u;rw[fE] at u;refine(E u (by norm_num:0<=(2:I))).trans ?_;rw[fE,aT,<-aD,<-De];apply E _ (by norm_num);refine aE λ P h=>?_
 rw[jM,<-GB (Z.1 h).1];exact aB.2 (aC (λ _ y=>(Z.1 y).2))
lemma IM(h:F⊆G H):
 (#(dF R K c r):I)<=N (#F*(4/z^990))*#(IL R K c r F):=by
 induction F using dH with
 | empty=>simp[IL]
 | @insert W F l ih=>
  let Y:=IL R K c r F;let A:=IL R K c r (insert W F);let B:={Q∈Y|W∈G Q};let j:(#Y:I)<=#A+(#B:I):=by
   let s:Y⊆A∪B:=by
    intro Q q;have⟨v,i⟩:=Z.1 q;by_cases t:W∈G Q
    ·exact cF _ (Z.2 ⟨q,t⟩)
    exact dG _ (Z.2 ⟨v,by simp[t,i]⟩)
   exact_mod_cast (aC s).trans (dK ..)
  let X:F⊆G H:=(fC ..).trans h;let p:=qd a.zp;let o:4<=z^990:=by let u:=qa p 1 990;rw[jO] at u;linarith[a.zp]
  let m:(#B:I)*z^990<=2*#Y:=by
   apply eG _ a.dp;linarith[J (qG a X (ah.1 (cR H (h (iZ W F)))).2) (qb z 990),
     E (qN a) (by positivity:0<=2*(#Y:I))]
  rw[dR l,nB,jq,Fp,lB,aT];refine(ih X).trans (E (aM ?_ (J (fg _) (Av _))) (iB _).le);change(#Y:I)<=(4/z^990+1)*#A;rw[jq,Fp,du,<-FA,dC (by positivity)];linarith[J j (qb z 990),E o (Av #B)]
lemma zF(h:bs n b x)(Y:z=aV n)(u:Q∈dF R K c r)
 (X:nN H Q)(Z:dS H Q<=bE n (55/100)):
 ∃t:I,iF b H Q=N (dS H Q*O 2+t)∧|t|<=5*z^551:=by
 refine⟨∑B∈G Q,zE b H ∅ 0 B,?_,?_⟩
 ·let e:=qV (b:=b) (c:=0) (S:=∅) (β:=0) (q:=0) (C:=0) X Z
  rw[If,aZ Z,HY] at e;simpa[HM,dS,cU] using e
 let p:0<z:=by linarith[a.zp]
 refine(Eh ..).trans ((aE
   (λ W w=>IN (H:=H) h (cR Q w))).trans ?_)
 rw[De,aD,GB u,<-Y,<-hJ,bW (by positivity)];linarith[ef a]
lemma IP(h:bs n b x)(Y:z=aV n)(W:c=b-1):
 N (-9*z^551)<=lY b H K r R:=by
 let p:=qd a.zp;let v:0<(#(dF R K c r):I):=by rw[HV a.rr a.rm];exact AJ ..
 rw[lY,av,<-W,dC v];refine(E (IM a (Subset.refl (G H))) (iB _).le).trans ?_;rw[<-aT,<-lB,cY,<-aD,<-De];refine aM ?_ (ao (aJ (λ Q=>Disjoint (G Q) (G H)) (dF R K c r))
   (λ Q _ _=>Gw ..))
 apply aE;intro Q q;have⟨u,g⟩:=Z.1 q;let X:nN H Q:=by
  intro V y;let e:Disjoint (aI V) (G H):=bg.2 λ B w=>bg.1 g (bN.2 ⟨V,y,w⟩);rw[aQ.1 e];simp
 let e:dS H Q=0:=by rw[dS,cU,aQ.1 g];simp
 have⟨t,w,d⟩:=zF a h Y u X (by rw[e];unfold bE;positivity);let l:(#(G H):I)*(4/z^990)<=4*z^551:=by rw[<-hJ,bW (by positivity)];linarith[IJ a,qa p 1511 1541]
 rw[w,Dy,e];linarith[(Eg.1 d).1]
lemma compare(h:bs n b x)(Z:z=aV n)(V:c=b-1)(O:C<=z^300)
 (M:0<=β) (T:0<=q) (S:Y n) (u:Q∈dF R K c r)(j:iU b H Q):
 If b c H S β q C Q<=lY b H K r R*N (bE n 0.57):=by
 let p:=qd a.zp;have⟨t,e,d⟩:=zF a h Z u j.1 j.2.1;let U:0<=HM c β q S Q:=by unfold HM ey num;positivity
 let X:0<=dS H Q:=Av _;let P:dS H Q<=z^550:=j.2.1.trans_eq (by rw[Z,cW];norm_num);let W:bE n 0.57=z^570:=by rw[Z,cW];norm_num
 refine aM ?_ (J (IP a h Z V) (iB _).le);rw[If,aZ j.2.1,HY,e,<-lB,<-lB,Dy,W];linarith[E hI.le X,(Eg.1 d).2,
  qa p 300 569,qa p 550 569,
  qa p 551 569,fW (n:=569) p,J a.zp (qb z 569)]
lemma IQ(Z:(t:I)<=z):
 let B:=R.powersetCard t
 (#{W∈B|¬q2 W (G H)}:I)<=#B*(1/z^300):=by
 intro B;let p:=qd a.zp;let v:=IF (D:=∅) a.m Z a.zn a.zp (by simp;positivity)
  ((IJ a).trans (qa p 1511 1515)) (λ W w=>(ah.1 (cR H w)).2)
 simp only[disjoint_empty_right,jF] at v;let u:N (-(1/z^300))*(#B:I)<=#{W∈B|q2 W (G H)}:=by rw[nh,<-Es,bW (iB _),cY];exact v
 let m:=(J (fg _) (Av #B)).trans u;let d:=(jJ (s:=B) (λ W=>q2 W (G H)));let h:=bZ (Nat.cast:Nat->I) d;rw[dI] at h;linarith
omit a in
set_option maxRecDepth 24576 in
lemma IR {N0 D E0 T V:I}(W:1000<=z)(Z:0<N0)
 (M:0<=D) (X:D<=N0) (O:E0<=N0*(1/z^300)) (Q:0<=T) (R:T<=z^1001)
 (S:0<=V) (U:V<=z^2):
 N (2/z^300)/N0*((D+E0*N 4)*T+D*(N 4*z^520*V))<=D/N0*T+z^750:=by
 have p:1<=z:=by linarith
 have P:=iB 4;have e:N 4<=55:=by rw[show(4:I)=↑(4:Nat)*(1:I) by norm_num,DB];exact(kI (iB 1).le DE.le 4).trans (by norm_num)
 have o:=qa p 1 300;rw[jO] at o;have k:2/z^300<=1/2:=by rw[bW (by positivity)];linarith
 have l:N (2/z^300)<=1+4/z^300:=by refine(Dx (by positivity) (by linarith)).trans ?_;rw[bW (by linarith),show 4/z^300=2*(2/z^300) by ring];nlinarith[show 0<=2/z^300 by positivity]
 have Y:0<=N (2/z^300):=(iB _).le;have u:N (2/z^300)<=2:=by linarith only[l,k,show 4/z^300=2*(2/z^300) by ring]
 have j:N (2/z^300)*(D+E0*N 4)<=D+N0*(114/z^300):=by
  rw[eV];have n:=(J (J O P.le) Y);have m:=(E (E e (show 0<=N0*(1/z^300) by positivity)) Y);have h:=J u (show 0<=N0*(1/z^300)*55 by positivity);have v:=J l M;simp only[show 114/z^300=114*(1/z^300) by ring,show 4/z^300=4*(1/z^300) by ring] at *
  linarith only[n,m,h,v,J X (show 0<=1/z^300 by positivity)]
 have i:N (2/z^300)*(D*(N 4*z^520*V))<=N0*(110*z^522):=by
  refine(bk u (bk X
   (bk (J e (by positivity)) U S (by positivity))
    (by positivity) Z.le) (by positivity) (by positivity)).trans_eq ?_
  ring
 have r:114/z^300*T+110*z^522<=z^750:=by
  refine(Ek (E R (by positivity)) EL).trans ?_;rw[du,<-kP,bW (by positivity)];linarith only[qa p 1001 1049,qa p 822 1049,
   J W (qb z 1049),fW (n:=1049) p]
 rw[du,du,bW Z,jq _ _ N0,bI _ Z.ne'];linarith only[J j Q,i,E r Z.le]
set_option maxRecDepth 24576 in
set_option maxHeartbeats 6000000 in
lemma IS(S:Y n)(P:t<=c)
 (K:Ha r c t/t.factorial<=z^1001) (L:(c.choose t:I)<=z^2):
 (∑W∈HJ R S t,qx c r (G H) M z W)<=
 (1-((#(S∩R)).choose t:I)/M.choose t)*(Ha r c t/t.factorial)+z^750:=by
 let B:=R.powersetCard t;let D:=HJ R S t;let T:=Ha r c t/t.factorial;let X:I:=M.choose t;let V:I:=c.choose t;let F:=G H;let O:0<X:=eJ.2 (fF (P.trans a.cm));let U:(#B:I)=X:=by rw[show #B=(#R).choose t from aP ..,a.rm]
 let s:D⊆B:=aJ _ _;let C:(#D:I)/X=1-((#(S∩R)).choose t:I)/X:=by
  let k:{W∈B|W⊆S}=(S∩R).powersetCard t:=by ext W;simp only[B,Z,ah,gK];tauto
  let i:=jJ (s:=B) (λ W=>W⊆S);rw[k,aP] at i;let j:=bZ (Nat.cast:Nat->I) i;rw[dI,U] at j;rw[eq_sub_iff_add_eq,<-mG,div_eq_iff O.ne',Fp,kV];exact j
 let A:(#{W∈D|¬q2 W F}:I)<=X*(1/z^300):=by
  rw[<-U];exact(aB.2 (aC (jS _ s))).trans
    (IQ a ((aB.2 P).trans a.cz))
 let Q:0<=T:=EA Hb (Av _);rw[<-C];refine aM ?_ (IR a.zp O (Av #D) ((aB.2 (aC s)).trans_eq U) A
   Q K (Av _) L)
 rw[<-jM,Dp];let e:(#D:I)=∑_∈D,(1:I):=by simp
 rw[show(#D:I)+(∑W∈D,(if ¬q2 W F then (1:I) else 0)*N 4)=
   ∑W∈D,(1+(if ¬q2 W F then (1:I) else 0)*N 4) by rw[aH,e],
   Dp,<-aD,<-De,<-aH,CK]
 refine aE λ W w=>?_;rw[qx,(ah.1 (Z.1 w).1).2];apply E _ (by positivity);refine Ek ?_ EL;apply J _ Q;unfold F;split_ifs<;>first | tauto | linarith[iB (4:I)]
lemma IT (S:Y n)(O:β=dD c r/d M)(T:q=(r c:I)/nu M c∨q=0)
 (Q:0<=β) (P:β<=1/z^800) (V:0<=q)(U:q<=1/z^800):
 let C:=β^2*d #(S∩R)+q^2*nu #(S∩R) c;let v:=qx c r (G H) M z
 C+β*(∑W∈HJ R S 2,v W)+q*(∑W∈HJ R S c,v W)<=
   β*dD c r+q*r c+0.001:=by
 let p:=qd a.zp;let m:=a.hc;let l:1<=c:=by omega
 let i:Ha r c 2/(2:Nat).factorial=dD c r:=by rw[Il,BC];push_cast;ring
 let j:Ha r c c/c.factorial=(r c:I):=by rw[Im r l,EW _ (eJ.2 (BB _)).ne']
 let f:=IS a S m (by rw[i];exact ef a)
   ((aB.2 (fd ..)).trans (by rw[Bm];exact kI (Av _) a.cz _))
 let X:(r c:I)<=z^1001:=by refine(fR a.rr l).1.trans (a.mn.trans ?_);rw[<-a.zn];apply fT p;decide
 let g:=IS a S (le_refl c) (by rw[j];exact X) (by rw[Bw,kj];exact fW p);rw[i] at f;rw[j] at g;let Z:=#(S∩R);let e:β^2*d Z=β*((Z.choose 2:I)/M.choose 2)*dD c r:=by rw[O];unfold d;ring
 let w:q^2*nu Z c=q*((Z.choose c:I)/M.choose c)*r c:=by
  rcases T with h|h
  ·let u:0<(M.choose c:I):=eJ.2 (fF a.cm)
   let v:0<(2:I)^(-d c):=by positivity
   rw[h];unfold nu;field_simp
  rw[h];ring
 let t:(1/z^800)*z^750<=0.0005:=by rw[du,bW (by positivity)];let u:=qa p 752 800;let v:=J a.zp (qb z 750);linarith[J a.zp (qb z 751),fW (n:=750) p]
 dsimp only;unfold Z at e w;linarith[E f Q,E g V,(J P (by positivity)).trans t,(J U (by positivity)).trans t]
lemma charge(S:Y n)(Q:β=dD c r/d M)(T:q=(r c:I)/nu M c∨q=0)
 (V:0<=β) (U:β<=1/z^800) (Z:0<=q)(X:q<=1/z^800):
 β^2*d #(S∩R)+q^2*nu #(S∩R) c<=z^300:=by
 let p:=qd a.zp;let m:=a.hc;have⟨u,_,f,_⟩:=fR a.rr (by omega);let v:(r c:I)<=z^1001:=(u.trans a.mn).trans (by rw[<-a.zn];exact fT p (by decide));let l(t:Nat):0<=∑W∈HJ R S t,qx c r (G H) M z W:=by apply Dq;intro W _;have:=Hb (r:=r) (c:=c) (l:=#W);unfold qx;split<;>positivity
 let j:1/z^800*z^1001=z^201:=by field_simp
 linarith[IT a S Q T V U Z X,E (l 2) V,E (l c) Z,
   bk U (ef a) f (by positivity),bk X v (Av _) (by positivity),
   qa p 201 299,fW (n:=299) p,J a.zp (qb z 299)]
end RA
open RA
set_option maxRecDepth 24576 in
lemma zy(h:bs n b x)(hx:996/1000<x)(u:fQ b k (x-1) H M K r)(ha:A∈AT b k (x-1) H M K):
 let z:=aV n;let c:=b-1;let β:=dD c r/d M;let q:=if x-1<=46/100 then (r c:I)/nu M c else 0
 qA n M K c r H (cC A) z∧0<=β∧β<=1/z^800∧0<=q∧(q=(r c:I)/nu M c∨q=0)∧q<=1/z^800:=by
 intro z c β q;let l:1000<=z:=h.small.2.2.2;let o:1<=z:=by linarith
 let p:0<z:=by linarith
 let Y:=zx n;have⟨n4,b2,bn,_⟩:=bw h;have⟨j,m,_⟩:=Z.1 ha;have⟨g,_,_,t,_,rr,_⟩:=u;let S:(M:I)<=n:=aB.2 t.2.1;let L:85*(n:I)<=100*M:=by exact_mod_cast t.1
 let N:1000<=(n:I):=by linarith[show z<=n by rw[<-Y];simpa using qa o 1 1000]
 let O:(c:I)<=b:=aB.2 (cJ ..);let P:(n:I)^2<=4*d M:=by rw[d,cG];nlinarith
 let a:qA n M K c r H (cC A) z:=by
  refine⟨rr,m,S,by rw[m];linarith,aB.1 (by linarith:(c:I)<=M),(HW h).1,
   O.trans h.small.2.1,l,Y,?_,P,by nlinarith⟩
  intro i;let e:num (G H) (λ V=>i∈V)=(#{V∈G H|i∈V}:I):=by unfold num;congr 2;ext;simp
  unfold z;rw[<-e,cW];refine(g.1.2.1 i).trans (jv (by linarith) ?_);push_cast;rcases jC 0 (x-1) with a|a
  ·rw[max_eq_right a];linarith[h.hi]
  rw[ER a];norm_num
 have⟨rc,_,ep,_⟩:=fR a.rr (by have:=a.hc;omega);let U:0<=β:=EA ep a.dp.le;let R:β<=1/z^800:=by unfold β;rw[iJ a.dp (by positivity),Fp];exact(E (qa o 800 990) ep).trans (qN a)
 let X:0<=q:=by unfold q nu;split<;>positivity
 let W:q=(r c:I)/nu M c∨q=0:=by unfold q;split<;>simp
 let T:q<=1/z^800:=by
  let v:=denseNu (M:=M) h hx (by
   let y:=(Z.1 (Z.1 j).1).2.2;rw[cC,dV (bT _),bB] at m;rw[<-m,gX (by simpa using gA (fz A))];linarith)
  rcases W with e|e
  ·let Q:0<nu M c:=Fr
     (by nlinarith:(0:I)<aV n^200*nu M (b-1)) (by positivity)
   rw[e,iJ Q (by positivity),Fp];apply gs _ (by positivity:0<z^200);refine aM ?_ v;refine(E (J (rc.trans S) (by positivity)) (by positivity)).trans_eq ?_;rw[<-Y];ring
  rw[e];positivity
 exact⟨a,U,R,X,W,T⟩
set_option maxRecDepth 24576 in
lemma II(h:bs n b x)(U:996/1000<x)
 (u:fQ b k (x-1) H M K r)(a:A∈AT b k (x-1) H M K):
 let c:=b-1;let q:=if x-1<=46/100 then (r c:I)/nu M c else 0
 Ia (cC A) K c r (If b c H S (dD c r/d M) q C)
  (qx c r (G H) M (aV n)) ⌊aV n^600⌋₊:=by
 have⟨d,e,f,g,_,q⟩:=zy h U u a;let p:=qd d.zp;refine qq d.rr d.rm d.mn d.m d.cm d.cz d.zp d.zn (by rw[cW];norm_num) d.deg ?_
  (qv h e (f.trans (bV (jE (by linarith[d.zp]:0<aV n) _) (qa p 450 800))))
 rw[cK g];exact q.trans (bV (jE (by linarith[d.zp]:0<aV n) _) (qa p 400 800))
lemma reduce(d:Rest):vZ:=by
 filter_upwards[d] with n p;intro b x h k H y w u M K r t i v A a;have⟨m,l⟩:=p b x h k H y w u M K r t i v A a (stats h.big t.2.2.2.1);refine⟨_,qy (stats h.big t.2.2.2.1),bE n 0.57,_,m,II h u t a,l.1,l.2.1,?_,l.2.2⟩;change 98/100*(M:I)<=(1-0.02)*M
 linarith
lemma RestA_holds:KE:=by
 filter_upwards with n;intro b x h k H _ _ hx M K r u i _ A ha s;have⟨a,U,R,X,W,T⟩:=zy h hx u ha
 exact⟨λ _ v y=>RA.compare a h rfl rfl (RA.charge a (cC i.1) rfl W U R X T)
  U X _ v y,IT a _ rfl W U R X T⟩
end
end DT
namespace DT
section
variable {n b M K c t k s:Nat}{x y:I}{r:fB}{H P A:Ac n}{W R S:Y n}
namespace RB
structure D (n M K c:Nat) extends nK n M K c where
 bigN:10^36<=O n
 mn:0.858*n<=(M:I)
 cl:(c:I)<=2*L n
 gc:g n<=c
 cz:(c:I)<=aV n
 gl:O n-O (2*L n)=g n*O 2/2
 nv:aV n^1800<=nu M c
 dh:O n-O M+((M:I)/K-g n)*O 2/2<=0.019
lemma lg:-O 0.857<=0.1552:=by
 let a:=gL (by norm_num:0<(0.857:I)⁻¹)
  (by norm_num:(0.857:I)⁻¹<=1.0097^16)
 rw[lF,hL] at a;push_cast at a;linarith[cX (by norm_num:0<(1.0097:I))]
set_option maxRecDepth 24576 in
lemma q6(h:bs n b x)(hx:996/1000<x)(hk:kU n k)(f:(dE b H).Nonempty)
 (a:A∈AT b k (x-1) H M K) (u:nK n M K (b-1)) (V:10^36<=O n):
 D n M K (b-1)∧(46/100<x-1->aV n^2006<=nu M (b-1)):=by
 let c:=b-1;let j:=#A;have m:=u.mp;have p:=m.trans_le u.ml;have kp:=u.kp;have Q:0<(c:I):=by unfold c;linarith[u.big]
 have b2:=(bw h).2.1;have e:(c:I)=b-(1:I):=by unfold c;rw[gX (by omega),kj]
 have cb:(c:I)<=b:=by linarith
 have⟨r,_,_,_,g4,_,gl,_⟩:=winScale h;have⟨o,t,y⟩:=Z.1 a;have⟨v,d0,l⟩:=Z.1 (Z.1 o).1;have R:(n:I)-M=#(fz A):=by
  rw[<-t,cC,dV (bT _),bB,
   gX (by simpa using gA (fz A))];ring
 have w:=R.le.trans l;have z:0.858*n<=(M:I):=by
  have h:iy (x-1)<=0.142:=by unfold iy;split_ifs<;>norm_num
  linarith only[w,J h p.le]
 have P:(c:I)<=2*L n:=by linarith[h.gap.2]
 have B:0<=O 2:=qL;have N:aV n^1000=(n:I):=by rw[cW];norm_num[bE]
 have tp:0<aV n:=by linarith[h.small.2.2.2]
 constructor
 ·refine⟨u,V,z,P,by linarith only[h.gap.1,e],cb.trans h.small.2.1,gl,?_,?_⟩
  ·apply gs _ (show 0<aV n^200 by positivity)
   refine aM ?_ (denseNu h hx w);rw[<-N];ring_nf;exact EL
  have jj:(j:I)+K=k:=by exact_mod_cast y
  have W:0<=(j:I):=Av _;have lo:(b:I)*j<=(n:I)-M∧(n:I)-M<=((b:I)+1)*j:=by
   have⟨G0,vG⟩:=f;have G:=gw.1 v;have ft:dW b G0=H:=(Z.1 vG).2;rw[R,fz,iC (show(A:Set (Y n)).PairwiseDisjoint id from d0),
     fu,cY,cY ((b:I)+1),<-aD,<-aD,<-De,<-De]
   have T (U) (d:U∈A):b<=#U∧#U<=b+1:=by
    rcases bF.1 (G d) with i|i
    ·rw[<-ft] at i;rw[(Z.1 i).2.1];omega
    rw[(Z.1 i).2.1];omega
   exact⟨aE λ U i=>aB.2 (T U i).1,aE λ U i=>by exact_mod_cast (T U i).2⟩
  have gk:g n+1<=0.0001*K:=by
   have q:=fD (by positivity:0<10000*(c:I)) kp;have b:=q.mp (by
    rw[fj (by norm_num) Q.ne'];have t:O 10000<=O c:=gL (by norm_num) (by unfold c;linarith[u.far,u.large]);linarith only[t,u.kl,logc u.big])
   linarith only[b,e,h.gap.1]
  have C: (M:I)-g n*K<=0.0002*K-2.377*j:=by
   have a:=(Eg.1 hk.2.2).2;rw[nB] at a;have i:1/sqrt (L n)<=0.0001:=(bW (by linarith)).2 (by linarith);have t:=(bW (by positivity:0<(k:I)+1)).1
    (show(n:I)/(k+1:I)<=g n+0.0001 by linarith)
   rw[<-jj] at t;linarith only[t,lo.1,J h.gap.1 W,gk,W]
  have F:((M:I)/K-g n)*M<=0.0002*M-2.37*((n:I)-M):=by
   have i:((b:I)+1)*K<=1.001*M:=(dC kp).1 (by
    rw[hJ];unfold c at e;linarith[u.low,u.far,u.large])
   apply eG _ kp;rw[ik,nI,bI _ kp.ne'];linarith only[J C m.le,J lo.2 kp.le,J i W,ak m.le W]
  have la:=cX (show 0<0.857*(n:I)/M by positivity);rw[ko (by positivity) m.ne',fj (by norm_num) p.ne'] at la;have X:=J la m.le;rw[nI,nI,bI _ m.ne'] at X;apply eG _ m;linarith only[X,J lg m.le,J F B,J gG.le (FD.2 u.ml),
    J hI.le m.le,z,m]
 intro hi;have⟨_,_,s,_,v,_,i⟩:=bw h;have S:0<nu n b:=by linarith
 have q:0<nu n c:=Fr ((lQ p S).trans_le i) (by positivity);have a:=gL (lQ p S) i;rw[h.mean,fj p.ne' (by unfold bE;positivity),fj (by positivity) q.ne',
   fj (by norm_num) (by positivity),hL,aV,bE,bE,eX p,eX p] at a
 refine aM ?_ (ratioNu (by norm_num:0<=(0.857:I)) (n:=n) (c:=c) (m:=M) (by linarith));apply(fD (by positivity) (by positivity)).1;rw[hL,aV,bE,eX p,fj (by positivity) q.ne',hL];push_cast at a ⊢;have h1:(c:I)<=2.9*O n:=by linarith only[P,(dN h.big).2.2.2.2,E gG.le (show 0<=L n by linarith[u.far]),V]
 unfold c at *;linarith only[a,h1,E lg Q.le,J hi.le (show 0<=O n by linarith),V,hI]
def Q(M t:Nat):=d t*O 2-t*O M
def V(M c t:Nat):=O (c.choose t:I)+O (c.descFactorial t:I)+Q M t
def T (M c:Nat):=O (c.factorial:I)+Q M c
def F(M c t:Nat):=O c+O M+5000-((c:I)+t-1)*O 2/2
lemma fp(t:Nat):0<(t.factorial:I):=eJ.2 (BB _)
lemma lp:0<=O 2:=qL
variable (a:D n M K c)
include a
lemma pn:0<(n:I):=a.mp.trans_le a.ml
lemma pc:0<(c:I):=by linarith[a.big]
lemma kn:(K:I)<=n:=((Fm a.kp).1 (by linarith[a.low,a.big])).trans a.ml
lemma IU:O K<=O n:=gL a.kp (kn a)
lemma lm:O M<=O n:=gL a.mp a.ml
lemma q3:O n=L n*O 2:=(dN (by linarith[a.bigN]:10^16<=O n)).2.2.2.2
lemma ts:10^15<=sqrt (L n)∧10^15*sqrt (L n)<=L n:=by let h:10^15<=sqrt (L n):=DK (by linarith[a.bigN,a.nl]);exact⟨h,(J h (sqrt_nonneg _)).trans_eq (by rw[<-sq,sq_sqrt (by linarith[a.far])])⟩
lemma lc:O c<=0.0001*O n:=by linarith[a.ls,(ts a).2,q3 a,E gG.le (by linarith[a.far]:0<=L n),a.far]
lemma pt:1000<=aV n:=by unfold aV bE;rw[<-fD (by norm_num) (by have:=pn a;positivity),eX (pn a)];linarith[a.bigN,DR (by norm_num:0<=(1000:I))]
set_option maxRecDepth 24576 in
lemma top:T M c<= -1.8*O n:=by
 let z:0<aV n:=by linarith[pt a]
 let v:=gL (jE z 1800) a.nv;let i:0<(M.choose c:I):=Fq ((jE z 1800).trans_le a.nv) (by positivity);let u:=gL i (Bu c M);rw[ko (by have:=a.mp;positivity) (fp c).ne',hL] at u;rw[hL,aV,bE,eX (pn a),nu,fj i.ne' (by positivity),eX (by norm_num)] at v
 push_cast at v;unfold T Q;linarith
lemma low(i:2<=t)(j:t<=c)(l:2*(t:I)<=3*L n):
 V M c t+5000*t<= -1.98*O n∧(2<t->V M c t+5000*t<= -2.1*O n):=by
 let h:=gL (pn a) (by linarith[a.mn,a.mp]:(n:I)<=2*M);rw[fj (by norm_num) a.mp.ne'] at h;exact XT.nearL (M:=M) i j l (by linarith[a.bigN])
  (by linarith[hI,lc a,a.bigN]) (bJ FI)
lemma nc:O n<=c*O 2/2+sqrt (L n):=by
 let e:=gL (by linarith[a.far]:0<2*L n)
  (by linarith[a.large]:2*L n<=2*(c:I))
 rw[fj (by norm_num) (pc a).ne'] at e;linarith[a.gl,a.ls,(ts a).1,hI,J a.gc lp]
lemma hi(j:t<=c)(h:3*L n<=2*(t:I)):
 V M c t<= -1.8*O n∧(t<c->V M c t<= -2.1*O n)∧
 V M c t-5000*t<=T M c-5000*c+((c:I)-t)*F M c t:=by
 let b:=a.bigN;let e:10^16<=O n:=by linarith
 let u:=XT.farL (M:=M) (u:=V M c t) (D:=5000) (v:=0) (z:= -1.8*O n)
  j e (by rw[hO];exact EL) (by rw[hO];exact top a) (by linarith) (by
   linarith[a.ls,(ts a).2,nc a,lm a,hI,J h lp,q3 a,
    (dN e).2.1]) (by norm_num)
 rw[hO] at u;exact u
lemma IV:
 T M c+O n+O c+1<=(M:I)/K*(-1+(qy a.toStats).h+((c:I)-M/K)*O 2/2):=by
 let m:=(M:I)/K;let X:0<=m:=by unfold m;positivity
 let Y:m<=(c:I)-1:=a.high;let l:=lc a;let b:=a.bigN;change _<=m*(-1+min 0.02 (0.825-((c:I)-m)*O 2/2)+_);rw[min_def];split
 ·let e:O c<=O n-g n*O 2/2:=by linarith[a.gl,gL (pc a) a.cl]
  let Z:-1+0.02+((c:I)-m)*O 2/2<=1:=by let i:(c:I)-3<=m:=a.low;linarith[J i lp,hI]
  let v:=E a.dh (Av c);unfold T Q d;rw[cG];unfold m at *;linarith[E e (Av c),nc a,(facLog (P6 (pc a))).2,
   J Z (by linarith:0<=(c:I)-M/K),a.low,a.ls,(ts a).1,(ts a).2,a.large]
 let d:=E gG.le (by linarith[a.far]:0<=L n);unfold m at *;linarith[top a,q3 a,a.cl]
lemma IW(i:t<=#W)(j:#W<=c)(h:3*L n<=2*(t:I))
 (l:(M:I)/K-10*sqrt (L n)<=#W):
 V M c t-5000*t-q1 (qy a.toStats) W<= -O n-O c-1:=by
 let m:=(M:I)/K;let r:=(hi a (i.trans j) h).2.2;let y:F M c #W+m*O 2/2<=20*sqrt (L n):=by unfold F m;linarith[J l lp,E hI.le (sqrt_nonneg (L n)),nc a,lm a,a.ls,hI,(ts a).1]
 let k:(t:I)<=#W:=aB.2 i;let w:O c+O M+5000-((#W:I)+t-1)*O 2/2<=0:=by linarith[J h lp,J k lp,q3 a,lc a,lm a,a.bigN,hI]
 let Z:(#W:I)<=c:=aB.2 j;let u:20*sqrt (L n)<=m/10^11:=by unfold m;linarith[a.low,a.large,(ts a).1,(ts a).2]
 unfold F at r y;unfold q1 FP;dsimp only;change _-(_-5000*m+m/10^11*_)<=_;unfold m at *;linarith[IV a,E (y.trans u) (FD.2 Z),
   E w (FD.2 k),a.high]
omit a
def U(c:Nat):Y n->I:=HO c (O 2+bE n (-45/100)) 0
include a
lemma oz:1<=aV n:=by linarith[pt a]
lemma pz:0<aV n:=by linarith[pt a]
set_option maxRecDepth 24576 in
lemma IX(j:#W<=c):
 U c W<=N ((if #W=2 then 0 else d #W*O 2)+1/aV n^300):=by
 let p:=pz a;let e:bE n (-45/100)=1/aV n^450:=by rw[cW,eZ];unfold bE;push_cast;rw[<-kz (pn a).le];norm_num
 let Z:d #W<=aV n^2:=(aB.2 (fd ..)).trans
  (by rw[Bm];exact kI (Av _) ((aB.2 j).trans a.cz) _)
 let l:2*(d #W*(1/aV n^450))<=1/aV n^300:=by field_simp;linarith[fT (oz a) (by decide:2<=149),J (pt a) (by positivity:0<=aV n^149),fW (n:=149) (oz a)]
 simp only[U,HO,Gk,ei,hO,e,eV];split
 ·rename_i h
  rw[show d #W*O 2=O 2 by rw[h,d];norm_num,lB,DA (by norm_num),ir];refine aM ?_ (Dy.2 l)
  conv_rhs=>rw[lE,lB]
  nlinarith[bH (N (d #W*(1/aV n^450))-1)]
 exact(eD _ FI).trans (Dy.2 (by linarith[show 0<1/aV n^300 by positivity]))
lemma many(Z:Ag n M K c r)(X:P∈dF S K c r){p:Y n->I}
 (h:∀W∈Ga P R,V M c #W+1+2*O K-p W<=y):
 (∑W∈Ga P R,Ht M c r (U c) p W)<=c*N y:=by refine XT.manyB a.kp Z X ?_;intro W w;have⟨_,i,j,_⟩:=XT.info Z X _ w;refine(IX a (i.trans j)).trans (Dy.2 ?_);have l:1/aV n^300<=1:=(Ex (jE (pz a) _)).2 (fW (oz a));have u:=h W w;unfold V Q at u;unfold XT.liftX XT.csLog;split<;>linarith only[l,u,ak (show 0<=d #W from Av _) lp]
set_option maxRecDepth 24576 in
lemma q9(Y:Ag n M K c r)(X:P∈dF S K c r)
 (V:#R=M)(T:0<=y):
 let B:=qy a.toStats;let Z:=bE n 0.57
 Z-y+1+O #R-B.η*⌊aV n^600⌋₊+
  (∑W∈Ga P R,Ht #R c r (U c) (qo B) W)<= -7∧
 Z-y+1+O #R-qR B+
  (∑W∈Ga P R,Ht #R c r (U c) (Hy B P) W)<= -7:=by
 intro B Z;let k:=IU a;let m:O M<=aV n:=(lm a).trans (a.nl.trans (a.large.trans a.cz));let b:=a.bigN;let z:=pz a;let o:=oz a;let g:Z=aV n^570:=by rw[cW];unfold Z;norm_num
 let u:10^6*aV n^570<=aV n^600:=by
  let l:10^6<=aV n^2:=by nlinarith[RB.pt a]
  exact(J l (by positivity:0<=aV n^570)).trans (by rw[<-cr];exact fT o (by decide))
 let t:=fW (n:=570) o;let v:=qa o 1 570;rw[V,g];constructor
 ·let h:=many (R:=R) (p:=qo B) a Y X (y:=0.3*O n) (by
   intro W w;have⟨i,j,s,_⟩:=XT.info Y X _ w;unfold qo large;change _-(-5000*_-2*0.0001*_)<=_;split
   ·rename_i e
    linarith[(hi a (j.trans s) e).1,(aB.2 (j.trans s)).trans a.small,
     (dN (by linarith:10^16<=O n)).2.1]
   ·rename_i e
    linarith[(low a i (j.trans s) (iV e)).1])
  let q:N (0.3*O n)=aV n^300:=by rw[cW,bE,mU (pn a)];congr 1;push_cast;ring
  rw[q] at h;change _-0.0001*(⌊aV n^600⌋₊:I)+_<=_;linarith[J a.cz (by positivity:0<=aV n^300),
   qa o 301 570,BF (aV n^600)]
 let h:=many (R:=R) (p:=Hy B P) a Y X (y:=O K-O c) (by
   intro W w;have⟨i,j,s,l⟩:=XT.info Y X _ w;unfold Hy large;change _-(-5000*_+5000*_+_)<=_;split
   ·rename_i e
    linarith[IW a j s e l]
   ·rename_i e
    linarith[(low a i (j.trans s) (iV e)).1,lc a])
 rw[DG,DA a.kp,DA (pc a),gZ _ (pc a).ne'] at h;let i:10^14*(K:I)<=M:=(dC a.kp).1 (by linarith[a.low,a.large,a.far]);let j:10^12*aV n^570<=aV n^1000:=by let l:10^12<=aV n^4:=aM (by norm_num:(10:I)^12<=1000^4) (kI (by norm_num) (pt a) _);exact(J l (by positivity:0<=aV n^570)).trans (by rw[<-cr];exact fT o (by decide))
 rw[zx] at j;change _-0.0001*0.0001*0.02*(M:I)+_<=_;linarith[a.mn]
lemma ve(j:t<=c)(i:2<t)(e:t<c):
 aV n^2090*(c.choose t:I)^2<=nu M t:=by
 let b:=a.bigN;let h:V M c t<= -2.1*O n:=by
  rcases jC (3*L n) (2*(t:I)) with l|l
  ·exact(hi a j l).2.1 e
  linarith[(low a i.le j l).2 i,Av (α:=I) t]
 let p:=pz a;let o:=oz a;let l:(t:I)<=aV n:=(aB.2 j).trans a.cz;let z:(t:I)^2+t<=M:=by
  linarith[kI (Av _) l 2,a.mn,zx n,qa o 3 1000,pt a,
   J (pt a) (bH (aV n)),qa o 1 2]
 let Y:t<=M:=aB.1 (show(t:I)<=M by linarith[bH (t:I)]);let v:=((M+1-t:Nat):I);let Z:0<v:=eJ.2 (by omega);let g:=cX (kL a.mp Z);rw[ko a.mp.ne' Z.ne'] at g;let w:t*(O M-O v)<=1:=by refine(E g (Av _)).trans ?_;apply eG _ Z;rw[aT,nI,bI _ Z.ne'];unfold v;rw[gX (by omega),nB];linarith[Av (α:=I) t]
 let y:=gL (kL (jE Z t) (fp t)) (Nat.pow_le_choose t M);rw[ko (by positivity) (fp t).ne',hL] at y;let X:=(XT.po j).1;unfold V Q at h;rw[Bx,ku,fj (fp t).ne' X.ne'] at h;let mp:=(XT.po Y).1;unfold nu;apply(fD (by positivity) (by positivity)).1
 rw[fj (by positivity) (by positivity),hL,hL,aV,bE,eX (pn a),
  fj mp.ne' (by positivity),eX (by norm_num)]
 push_cast;linarith
omit a
set_option maxRecDepth 4096 in
lemma IY{z J0 h:I}(o:1000<=z)(j:0<=J0)(v:0<=h)(u:h<=z^1000*J0)
 (d:Prop) [Decidable d]:
 let b:=N (3/z^300)*((if d then 1 else N 4)*h+N 4*z^520*J0)
 b<=z^1010*J0∧(d->b<=h+z^740*J0):=by
 intro b;let p:0<z:=by linarith
 let l:1<=z:=by linarith
 let g:N 4<=z:=by rw[<-DJ p];let a:=gL (by norm_num:0<(2:I)^8) (by linarith:(2:I)^8<=z);rw[hL] at a;push_cast at a;linarith[gG]
 let r:3/z^300<=1/2:=(bW (by positivity)).2
  (by linarith[qa l 1 300])
 let k:=Dx (by positivity:0<=3/z^300) (by linarith:3/z^300<1);let t:N (3/z^300)<=2:=k.trans ((bW (by linarith)).2 (by linarith));let e:=J (J g (qb z 520)) j;let q:=E u p.le;unfold b;constructor
 ·refine(J t (by split<;>positivity)).trans ?_
  split<;>linarith[J g v,J (qa l 521 1001) j,
   J (qa l 1000 1001) j,J o (ak (iL p.le 1001) j),
   J (qa l 1002 1010) j]
 intro i;rw[aZ i,Fp,eV];let w:N (3/z^300)<=1+2*(3/z^300):=k.trans ((bW (by linarith)).2 (by nlinarith[E r (by positivity:0<=3/z^300)]));let y:2*(3/z^300)*h<=6*z^700*J0:=by field_simp;linarith
 linarith[ak (iL p.le 700) j,J w v,J t (by positivity:0<=N 4*z^520*J0),
  J (qa l 521 700) j,J o (ak (iL p.le 700) j),
  J (qa l 701 740) j]
def IZ(c:Nat)(W:Y n):=1/(aV n^1003*c.choose #W)
def Ja(H:Ac n)(c:Nat)(W:Y n):=(#W=2∨#W=c)∧¬q2 W (G H)
def Jb(c:Nat)(β q:I)(W:Y n):=(if #W=2 then β else 0)+(if #W=c then q else 0)
include a
set_option maxRecDepth 24576 in
lemma qw(R:Ag n M K c r)(i:2<=#W)(j:#W<=c)
 (u:46/100<y->aV n^2006<=nu M c):
 let β:=dD c r/d M;let q:=if y<=46/100 then (r c:I)/nu M c else 0
 U c W*qx c r (G H) M (aV n) W<=
 Jb c β q W+IZ c W+(if Ja H c W then 1/aV n^700 else 0):=by
 intro β q;let z:=aV n;let Z:I:=c.choose #W;let f:=Ha r c #W/(#W).factorial;let Y:=if #W=2 then d M else nu M #W;let B:=(if q2 W (G H) then 1 else N 4)*f+N 4*z^520*Z;have p:0<z:=pz a;have o:1<=z:=oz a;have l:1000<=z:=pt a;have T:0<Z:=(XT.po j).1;have g:f<=z^1000*Z:=(XT.lowerCap R).trans (J ((kn a).trans_eq (zx n).symm) T.le);have h:0<=f:=EA Hb (Av _);have C:0<=B:=by unfold B;split<;>positivity
 have⟨lo,hi⟩:=IY l T.le h g (q2 W (G H));change N (3/z^300)*B<=_ at lo;have b:U c W*qx c r (G H) M z W<=N (3/z^300)*B/Y:=by
  change U c W*(N (2/z^300)/(M.choose #W:I)*B)<=_;refine(J (IX a j) (by change 0<=N (2/z^300)/(M.choose #W:I)*B;positivity)).trans_eq ?_;rw[<-aT,<-hJ,<-lB];change N ((_+1/z^300)+2/z^300)/_*B=_;rw[Ei,show 1/z^300+2/z^300=3/z^300 by ring,lB];unfold Y;split
  ·rw[nL,d,show #W=2 by assumption];ring
  rw[nu,mU (by norm_num),mH,nh];simp only[es,mul_inv,inv_inv];ring
 have F:1<=c:=by omega
 have P:0<=Jb c β q W:=by have D:0<=dD c r:=(fR R F).2.2.1;unfold Jb β q d nu;split_ifs<;>positivity
 refine b.trans ?_;change _<=_+1/(z^1003*Z)+(if Ja H c W then 1/z^700 else 0);by_cases ext:#W=2∨#W=c
 ·have nv:z^1800<=Y:=by
   unfold Y;split
   ·have m:(n:I)^2<=4*d M:=by rw[d,cG];nlinarith only[a.mn,a.ml,kI (by positivity) a.mn 2,(dN (by linarith[a.bigN]:10^16<=O n)).2.2.2.1,a.bigN,Av (α:=I) n]
    rw[<-zx] at m;change z^1800<=_;unfold z at *;linarith only[m,qa o 1800 1999,J l (show 0<=aV n^1999 by positivity),fW (n:=1999) o]
   rw[show #W=c by tauto];exact a.nv
  have V:0<Y:=(jE p _).trans_le nv;have e:Z<=z^2:=by
   unfold Z;rcases ext with e|e
   ·rw[e];exact(aB.2 (fd ..)).trans
      (by rw[Bm];exact kI (Av _) a.cz _)
   rw[e,Bw,kj];exact fW o
  by_cases d0:q2 W (G H)
  ·rw[bA (show ¬Ja H c W from λ l=>l.2 d0),hO]
   refine(Ev (hi d0) V.le).trans ?_;have Q:z^740*Z/Y<=1/(z^1003*Z):=by rw[iJ V (by positivity)];linarith only[nv,E (kI T.le e 2) (qb z 1743),qa o 1747 1800]
   rw[mG];by_cases e2:#W=2
   ·refine Ek ?_ Q
    simp only[f,Y,Jb,e2,Il,BC,EE,Bj,β];rw[show 2*dD c r/2=dD c r by ring];exact bJ (by unfold q nu;split_ifs<;>positivity)
   have S:#W=c:=ext.resolve_left e2;by_cases w:y<=46/100
   ·refine Ek ?_ Q
    simp only[Jb,Y,f,bA e2,bA (show c≠2 by omega),S,EE,Im r F,
     EW _ (fp c).ne',ir,q,aZ w];try exact EL
   have X:z^2006<=Y:=by unfold Y;rw[bA e2,S];exact u (jI w)
   have L:Z=1:=by unfold Z;rw[S,Bw,kj]
   refine aM ?_ (ej P);rw[<-mG,iJ V (by positivity),L];rw[L] at g;linarith only[X,J g (qb z 1003),qa o 1743 2003,
    J l (qb z 2003),qa o 2004 2006,fW (n:=2003) o]
  rw[aZ (show Ja H c W from ⟨ext,d0⟩)];refine aM ?_ (ej (by positivity));rw[iJ V (by positivity)];linarith only[nv,J lo (qb z 700),E e (qb z 1710),
   qa o 1712 1800]
 have X:z^2090*Z^2<=Y:=by unfold Y;rw[bA (by tauto)];exact ve a j (by omega) (by omega)
 rw[bA (show ¬Ja H c W from λ l=>ext l.1),hO];refine aM ?_ (ej P);rw[iJ (lt_of_lt_of_le (by positivity) X) (by positivity)];linarith only[X,J lo (show 0<=z^1003*Z by positivity),J (qa o 2013 2090) (bH Z)]
omit a
lemma Jc(Y:P∈dF S K c r)(β q:I)(U:0<=β)(X:0<=q):
 (∑W∈Ga P R,Jb c β q W)<=HM c β q R P∧
 (#{W∈Ga P R|Ja H c W}:I)<=3*dS H P:=by
 let Y:=qc Y;let k(W) (w:W∈Ga P R):
   aI W⊆G P∧(#W=2->W∈G P∩aI R)∧(#W=c->W∈P):=by
  have⟨_,_,y,V,v,l⟩:=Z.1 w;refine⟨λ B h=>bN.2 ⟨V,v,ah.2 ⟨(ah.1 h).1.trans l,(ah.1 h).2⟩⟩,
   λ i=>aR.2 ⟨bN.2 ⟨V,v,ah.2 ⟨l,i⟩⟩,ah.2 ⟨y,i⟩⟩,λ i=>?_⟩
  rwa[aL l ((Y.1.2.2.2.2 _ v).2.trans_eq i.symm)]
 constructor
 ·simp only[Jb,aH,<-bv,De,aD,HM,ey,num]
  rw[cY _ β,cY _ q];refine Ek (E (aB.2 (aC ?_)) U) (E (aB.2 (aC ?_)) X)
  ·exact λ W w=>(k W (Z.1 w).1).2.1 (Z.1 w).2
  intro W w;have⟨v,i⟩:=Z.1 w;simp only[Z];exact⟨(k W v).2.2 i,i,(Z.1 v).2.2.1⟩
 let A:=G P∩G H;let l:{W∈Ga P R|Ja H c W}⊆A∪zC P (fz A):=by
  intro W w;have⟨v,t,h⟩:=Z.1 w;have⟨B,e,y⟩:=cD.1 h;let z:B∈A:=aR.2 ⟨(k W v).1 e,y⟩;have⟨b,j⟩:=cZ.1 (by rw[(ah.1 e).2];decide:0<#B);rcases t with t|t
  ·rw[<-aL (ah.1 e).1 (by rw[t,(ah.1 e).2])];exact dG _ z
  exact cF _ (Z.2 ⟨(k W v).2.2 t,cD.2
    ⟨b,(ah.1 e).1 j,bN.2 ⟨B,z,j⟩⟩⟩)
 refine(aB.2 ((aC l).trans (dK ..))).trans ?_;rw[dI,dS,cU (G H)];change(#A:I)+_<=3*#A;let i:=(td (fz A) Y.1.2.1).trans (ub A (λ _ h=>(tw (aR.1 h).1).le));linarith
include a
lemma total(Z:Ag n M K c r)(Y:P∈dF S K c r):
 (∑W∈Ga P R,IZ c W)<=0.0005:=by
 let p:=pz a;refine(Ip Y (λ j=>1/(aV n^1003*c.choose j))
  (by intros;positivity) (λ W _=>EL)).trans ?_
 refine(Dl _ _ (1/aV n^3) ?_).trans ?_;swap
 ·rw[aD]
  let l:(#(Icc 2 c):I)<=aV n:=(aB.2 (by rw[lq];omega)).trans a.cz;rw[Fd,bW (by positivity)];linarith[pt a,J (kI (by norm_num) (pt a) 2) p.le,
   fW (n:=2) (oz a),J (pt a) p.le]
 intro t h;let j:=(XT.po (fo.1 h).2).1;refine(J (XT.lowerCap Z) (by positivity)).trans ?_;rw[Fd,iJ (by positivity) (by positivity),Fp,ik];apply J _ j.le;exact(J ((kn a).trans_eq (zx n).symm) (by positivity)).trans_eq (by ring)
end RB
open RB in
lemma RestB_holds:KF:=by
 let t:Tendsto (λ n:Nat=>O n) atTop atTop:=Ed.comp tendsto_natCast_atTop_atTop;filter_upwards[t.eventually (eventually_ge_atTop (10^36))] with n h0;intro b x h k H hk f hx M K r d0 i hi A ha s;change i∈lZ (AT b k (x-1) H M K) K (b-1) r (iU b H) at hi
 have⟨_,pp,v⟩:=(Z.1 hi).2;have⟨a,u⟩:=q6 h hx hk f ha s h0;let Y:=d0.2.2.2.2.2.1;let c:=b-1;let R:=cC A;let β:=dD c r/d M;let q:=if x-1<=46/100 then (r c:I)/nu M c else 0;let V:0<=β:=EA (fR Y (P6 (pc a))).2.2.1 (Av _);let X:0<=q:=by unfold q nu;split<;>positivity
 let z:=pz a;have⟨w,e⟩:=Jc (H:=H) (R:=R) pp β q V X;let y:0<=HM c β q R i.2:=by unfold HM ey num;positivity
 refine⟨?_,q9 a Y pp (Z.1 ha).2.1 y⟩;let p(W) (j:W∈Ga i.2 R):=
  qw (H:=H) a Y (XT.info Y pp _ j).1 ((XT.info Y pp _ j).2.1.trans (XT.info Y pp _ j).2.2.1) u
 refine(aE p).trans ?_;rw[aH,aH,<-bv,De,aD];refine(Ek (Ek w (RB.total a Y pp)) (J e (by positivity))).trans ?_;let U:dS H i.2<=aV n^550:=v.2.1.trans_eq (by rw[cW];norm_num);let l:3*dS H i.2*(1/aV n^700)<=0.0005:=by
  rw[Fd,bW (by positivity)];let b:10^6<=aV n^2:=by nlinarith[RB.pt a]
  linarith[J b (by positivity:0<=aV n^550),fT (RB.oz a) (by decide:552<=700),
   fW (n:=550) (RB.oz a)]
 rw[Ei];exact Ek EL (by linarith)
end
end DT
lemma DT.Rest_holds:DT.Rest:=by filter_upwards[DT.RestA_holds,DT.RestB_holds] with n e f;intro b x h k H y w u M K r t i v A a s;have⟨p,q⟩:=e b x h k H y w u M K r t i v A a s;exact⟨p,q,f b x h k H y w u M K r t i v A a s⟩
lemma Checks_holds:zK:=by filter_upwards[ChecksThin_holds,DT.reduce DT.Rest_holds] with n p q;intro b x h k H y w;exact⟨p b x h k H y w,q b x h k H y w⟩
end
end OMA.S_erdos_1156.XX
open OMA.S_erdos_1156.XX in
lemma OMA.S_erdos_1156.Overlaps_holds : OMA.S_erdos_1156.Overlaps :=
 yA (yB Checks_holds) XR.CloseRows_holds
end

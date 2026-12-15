import Conjectures.Erdos.P1156.Thin

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace P1156NamesAvoidance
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
end P1156NamesAvoidance

section
open OMA.S_erdos_1156 renaming Fam->Mo
open Finset renaming mem_filter->ac,mem_sdiff->ag,mem_powersetCard->ah,sum_le_sum_of_subset_of_nonneg->ao,card_le_card->aC,sum_le_sum->aE,sum_add_distrib->aH,filter_subset->aJ,eq_of_subset_of_card_le->aL,inter_subset_left->aN,sdiff_subset->aO,card_powersetCard->aP,disjoint_iff_inter_eq_empty->aQ,mem_inter->aR,sum_congr->aX,disjoint_left->bg,sum_filter->bv,card_fin->bB,sum_sub_distrib->bC,powersetCard_mono->bD,mem_union->bF,mem_image->bG,mem_biUnion->bN,card_sdiff_add_card_inter->bO,subset_univ->bT,union_biUnion->bX,sdiff_eq_self_of_disjoint->cj,card_union_add_card_inter->cA,not_disjoint_iff->cD,mem_union_right->cF,inter_subset_right->cO,card_union_of_disjoint->cQ,inter_comm->cU,card_pos->cZ,sdiff_subset_sdiff->dk,mem_union_left->dG,induction_on->dH,singleton_subset_iff->dJ,card_union_le->dK,ext_iff->dO,card_insert_of_notMem->dR,sum_subset->dT,card_sdiff_of_subset->dV,card_empty->dY,mem_singleton->eg,card_biUnion_le->ek,card_erase_of_mem->eB,sdiff_eq_empty_iff_subset->eE,filter_mem_eq_inter->eH,not_disjoint_iff_nonempty_inter->eM,disjoint_union_right->eQ,inter_subset_inter->eR,mem_erase->eW,card_image_of_injOn->eY,mem_Icc->fo,subset_insert->fC,sum_comm->fE,inter_eq_right->fJ,subset_union_left->fK,sum_union_inter->fP,erase_subset->fV,sum_filter_add_sum_filter_not->gi,card_singleton->gj,mem_powerset->gw,card_eq_zero->gx,card_le_univ->gA,single_le_sum->gD,sum_eq_zero->gF,mem_product->gJ,subset_inter_iff->gK,mem_insert->gM,subset_union_right->gP,subset_biUnion_of_mem->gQ,not_nonempty_iff_eq_empty->gT,sum_image->gV,sum_fiberwise_of_maps_to->hH,mem_univ->hR,mem_image_of_mem->hS,sum_sdiff->io,card_biUnion->iC,insert_subset->iH,sum_eq_single_of_mem->iO,card_le_one->iQ,card_product->iT,card_image_le->iX,mem_insert_self->iZ,sum_neg_distrib->jn,mem_singleton_self->jy,subset_iff->jB,card_filter_le->jG,card_filter_add_card_filter_not->jJ,sdiff_union_of_subset->jL,sum_boole->jM,filter_subset_filter->jS,empty_subset->kq,insert_erase->kv,mem_range->ky,prod_const->kB,sdiff_sdiff_eq_self->kE,card_sdiff->kH,eq_empty_of_forall_notMem->kK,mem_insert_of_mem->kM,card_univ->kT,sum_union->kX,card_pair->kZ,card_le_card_of_injOn->lI,sum_div->lS,prod_pow_eq_pow_sum->lU,sum_pos->mh,notMem_erase->mE,union_subset->mN,card->mP
open Fintype renaming card->iE,card_fin->kW
open List renaming mem_append->aF,mem_filter->aK,mem_toFinset->bx,mem_map->ck,mem_cons_of_mem->cB,filter_append->dB,sum_toFinset->dL,mem_cons_self->dP,cons_append->fA,mem_append_left->gq,map_cons->gH,sum_cons->gI,sum_nonneg->gW,nodup_append->hE,mem_of_mem_erase->iI,filter_filter->jz,nil_append->jY,map_map->kx,prod_toFinset->kG,append_assoc->kO,filter_true->lh,sum_eq_zero->li,nodup_cons->lH,mem_append_right->lJ,erase_cons_tail->lO,map_congr_left->lV,filter_eq_self->lW,filter_cons->mO,map_append->mV,sum_append->mW,mem_cons->nD,map->nO
open Nat renaming cast_le->aB,cast_choose_two->cG,choose_le_choose->cH,sub_le->cJ,choose->cS,cast_add->dI,mul_le_mul_left->eI,cast_pos->eJ,choose_le_pow->fd,cast_sum->fu,choose_pos->fF,eq_zero_of_not_pos->fN,choose_succ_right_eq->fX,choose_succ_succ->fZ,pow_le_pow_left->gv,cast_zero->gE,cast_sub->gX,choose_mul->hZ,mul_le_mul->ig,choose_eq_zero_of_lt->iW,pos_of_ne_zero->jA,factorial_mul_descFactorial->jK,choose_one_right->jT,choose_symm->jV,pow_sub_le_descFactorial->jW,add_le_add_left->jZ,cast_one->kj,cast_mul->ku,add_sub_cancel->kA,add_le_add->kD,add_sub_of_le->kN,descFactorial_le_pow->kQ,factorial->kR,card_Icc->lq,le_mul_of_pos_left->lD,zero_le->lK,mul_le_mul_right->lM,pow_le_pow_right->lN,card_Ico->mC,lt_succ_of_le->mJ,le_of_lt_succ->mL,le_succ->mQ,one_le_cast->mR,cast_succ->nB,sub_self->nG
open OMA.S_erdos_1156 renaming inside->aA,Block->aG,pairs->aI,tiny->aV,mulR->aW,free->aY,mulL->bj,RangeOK->bs,nuSize->bw,powN->bE,theta->bS,coin->cx,leftV->cC,coinPos->cE,fair->cI,inside_sub->cR,tiny_pow->cW,denseTrial->dA,edgesIn->dD,fibers->dE,shapes->dF,largeScale->dN,Ipair->dS,localTheta->dU,family->dW,condWt->eo,disj->ev,countIn->ey,ordinary->eF,cancelR->eG,Graph->eN,unionV->fz,Profile->fB,Thick->fQ,roundBounds->fR,coinEq->fS,powR->fT,cancelL->gs,proper->gB,proper_iff->gO,admissS->gR,Item->gS,universeB->gU,tests->gY,frac->iy,exceptional->iA,partWeight->iF,admB->iU,expInc->jv,star->jN,penalty->jQ,packs->jR,indep->jU,powL->kI,bins->kJ,Base->kU,component->kY,L40_s3->lL,normalizer->lY,tokens->lZ,Thin->mI,bias->ny,linked->nA,available->nF,Params->nH,Stats->nK,capOK->nN
open Real renaming log_le_sub_one_of_pos->cX,log_rpow->eX,add_one_le_exp->fg,log_mul->fj,log_le_log_iff->fD,rpow_natCast->fH,log_two_gt_d9->gG,log_le_log->gL,log_two_lt_d9->hI,log_pow->hL,rpow_add->hN,exp_pos->iB,exp_le_one_iff->jH,rpow_pos_of_pos->jX,log_div->ko,rpow_neg->kz,log_nonneg->lA,exp_add->lB,log_inv->lF,exp_sum->my,rpow_def_of_pos->mU,log_one->mY,exp_neg->nh,log_exp->nj,one_le_exp_iff->nx,exp_zero->nL
open Set renaming InjOn->gr,MapsTo->lX,Icc->nJ
open P1156NamesAvoidance (ak aD aM aT aZ bk bA bH bI bJ bV bW bZ cr cK cY du dC dQ dX dZ ei ej es eD eK eL eO eS eT eV eZ fy fG fI fO fU fW fY gy gC gN gZ hJ hO ik ir ix iG iJ iK iL iV jq jC jD jE jF jI jO jP kF kL kP kV lC lE lG lQ mA mB mG mH mM mX nr nI)
open Finset renaming sum_const->M3,mul_sum->M4,sum_mul->M5,sum_nonneg->M6,mem_Icc->M7
open P1156NamesAvoidance (M9 N1 N2 N3 N4 N5 N6 N7 N8 N9 O1 O2 O3)
open OMA.S_erdos_1156 renaming castNN->O4,clean->O5
namespace OMA.S_erdos_1156.PlantCalc
open Real Finset Filter Classical
noncomputable section
def neededThick:=Reg λ n b x=>∀ k (H:Mo n),kU n k->(dE b H).Nonempty ->
 (996/1000 < x->∀ M K r,fQ b k (x-1) H M K r->px b k (x-1) H M K r)
namespace Avoid
variable {n b k M K:Nat}{A B H P R S:Mo n}{x:Real}{r:fB}
structure Test (n:Nat) where
 U : aG n
 a : Real
 lo : 0<=a
 hi : a<=1
abbrev Word (n:Nat):=List (Test n)
variable {t u v:Word n}{i:Test n}
def cut (i:Test n)(G:eN n):=if jU G i.U then 1-i.a else 1
def wtG (t:Word n)(G:eN n):=(t.map λ i=>cut i G).prod
lemma wq (G:eN n):wtG [] G=1:=by simp[wtG]
lemma xg (i:Test n)(t:Word n)(G:eN n):wtG (i::t) G=cut i G*wtG t G:=by
 simp[wtG]
lemma tN (t u:Word n)(G:eN n):wtG (t++u) G=wtG t G*wtG u G:=by
 simp[wtG]
lemma inc (t:Word n)(G:eN n):0<=wtG t G∧∀ D,G<=D->wtG t G<=wtG t D:=by
 induction t with
 | nil=>simp[wq]
 | cons i t ih=>
   have a:0<=cut i G:=by unfold cut;split;exact sub_nonneg.mpr i.hi;norm_num
   simp only[xg];refine⟨ak a ih.1,λ D h=>bk ?_ (ih.2 D h) ih.1 ?_⟩
   · have j:jU D i.U->jU G i.U:=λ p _ u _ v e=>p _ u _ v (h e)
     unfold cut;split_ifs <;> first | exact M9 | linarith[i.lo] | tauto
   unfold cut;split;exact sub_nonneg.mpr i.hi;norm_num
def Z (A S:Mo n)(t:Word n) :=
 ∑ G∈allG n with gB G (A∪S),wtG t G
def D (A S:Mo n):=aA S\aA A
def p (A S:Mo n):=cI (D A S)
def C (A S:Mo n)(t:Word n):=Z A S t/Z A ∅ t
def f8 (A:Mo n)(t:Word n):=∀ i∈t,i.a*p A {i.U}<1
def c6 (A S:Mo n)(i:Test n):=Disjoint (D A S) (D A {i.U})
def yI (A S:Mo n)(t:Word n):=∀ i∈t,c6 A S i
lemma pp (A S:Mo n):0<p A S:=by unfold p cI pwr;positivity
lemma wr (A S:Mo n)(i:Test n)(t:Word n):
 Z A S (i::t)=Z A S t-i.a*Z A (S∪{i.U}) t:=by
 simp only[Z,bv,proper_union,M4,<-bC];refine aX rfl λ G _=>?_;simp only[xg,cut,show gB G {i.U}↔jU G i.U by simp[gB]]
 split_ifs <;> first | ring1 | tauto
lemma KL (A S:Mo n)(t:Word n):Z A S t<=p A S*Z A ∅ t:=by
 have z:=flipBound ((allG n).filter λ G=>gB G A)
    ((allG n).filter λ G=>gB G (A∪S)) (D A S) (wtG t) (by
      intro G h;obtain⟨ha,hs⟩:=(proper_union ..).mp (O6 h).2;refine⟨aO.trans ((gO ..).mp hs),λ V v=>
       O7 ⟨hR _,(gO ..).mpr ?_⟩⟩
      change aA A⊆off _;rw[off_addBack];exact λ e he=>P1 ⟨(gO ..).mp ha he,
        λ h=>(P0 (v h)).2 he⟩)
    (λ G _=>(inc t G).1) (λ G _ h=>(inc t G).2 _ h)
 rw[Z,Z,union_empty,p,cI,eZ,jD];exact(dC (by unfold pwr;positivity)).mpr z
lemma vb (a:f8 A t):0<Z A ∅ t:=by
 induction t with
 | nil=>
   simp only[Z,wq,M3,aD,N5,countProper];positivity
 | cons i t ih=>
   have h:=ih (λ j hj=>a j (cB _ hj));rw[wr,empty_union];linarith only[bj (KL A {i.U} t) i.lo,
     mul_lt_mul_of_pos_right (a i dP) h]
lemma vc (S:Mo n)(a:f8 A t):0<=C A S t∧C A S t<=p A S:=
 ⟨N8 (M6 λ G _=>(inc t G).1) (vb a).le,
  (bW (vb a)).mpr (KL ..)⟩
lemma i4 (a:f8 A (i::t)):f8 A t:=
 λ j hj=>a j (cB _ hj)
lemma ratio (a:f8 A (i::t)):Z A ∅ (i::t)=Z A ∅ t*(1-i.a*C A {i.U} t):=by
 rw[wr,empty_union,C];have h:=vb (i4 a);field_simp
lemma JE (S:Mo n)(a:f8 A (i::t)):
 C A S (i::t)=C A S t-i.a*(C A (S∪{i.U}) t-C A S (i::t)*C A {i.U} t):=by
 have e:=bI (Z A S (i::t)) (vb a).ne';change C A S (i::t)*_= _ at e;rw[ratio a,wr] at e;apply mul_right_cancel₀ (vb (i4 a)).ne';have h (V:Mo n):C A V t*Z A ∅ t=Z A V t:=bI _ (vb (i4 a)).ne';linarith only[e,h S,bZ (λ y=>i.a*y) (h (S∪{i.U}))]
lemma e3 (A S R:Mo n):D A (S∪R)=D A S∪D A R:=by
 ext;simp only[D,aA,bX,bF,ag];tauto
lemma z6 (a:yI A S t)(d:Disjoint (D A S) (D A R)):
 Z A (S∪R) t=p A S*Z A R t:=by
 induction t generalizing R with
 | nil=>
   have h:aA (A∪(S∪R))=D A S∪aA (A∪R):=by
     ext;simp only[D,aA,bX,bF,ag];tauto
   have j:Disjoint (D A S) (aA (A∪R)):=by
     rw[aA,bX];intro V v w e he;obtain⟨_,q⟩:=P0 (v he);exact(Q6 d (v he)
       (P1 ⟨(S1 (w he)).resolve_left q,q⟩)).elim
   have f:=aC (cR (A∪(S∪R)));rw[h,cQ j] at f;simp only[Z,wq,M3,aD,N5,countProper,h,cQ j,
      Nat.cast_pow,Nat.cast_ofNat,p,cI,pwr,eZ,jD]
   rw[eq_div_iff (by positivity),<-cr]
   congr 1;omega
 | cons i t ih=>
   have w:yI A S t:=λ j hj=>a j (cB _ hj);rw[wr,wr A R,union_assoc,ih w d,ih w (by
      rw[e3];exact eQ.mpr ⟨d,a _ dP⟩)]
   ring
lemma JU (a:yI A S t)(s:f8 A t):C A S t=p A S:=by
 have d:D A (∅:Mo n)=∅:=by simp[D,aA]
 have j:=z6 (R:=∅) a (by rw[d];simp)
 rw[union_empty] at j;rw[C,j,mul_div_cancel_right₀ _ (vb s).ne']
abbrev Fn (n:Nat):=Mo n->Word n->Real
def z7 (A:Mo n)(l h:Fn n):=
 ∀ (S:Mo n) (t:Word n),f8 A t->
   0<=l S t∧l S t<=C A S t∧C A S t<=h S t∧h S t<=p A S
def e9 (A S:Mo n)(l h:Fn n)(u:Word n) : Word n->Real
 | [] => p A S
 | i::t => e9 A S l h u t-
    i.a*(h (S∪{i.U}) (t++u)-l S (i::(t++u))*l {i.U} (t++u))
lemma bracket {l h:Fn n}(g:z7 A l h)(a:yI A S u)(s:f8 A (t++u)):
 e9 A S l h u t<=C A S (t++u)∧C A S (t++u)<=e9 A S h l u t:=by
 induction t with
 | nil=>simp only[jY,e9,JU a s,le_refl,and_self]
 | cons i t ih=>
   rw[fA] at s ⊢;have f:=i4 s;obtain⟨b,c⟩:=ih f;obtain⟨o,m,y,_⟩:=g S _ s;obtain⟨z,r,w,_⟩:=g {i.U} _ f;obtain⟨_,j,k,_⟩:=g (S∪{i.U}) _ f;rw[e9,e9];have x:=bk m r z (o.trans m);have v:=bk y w (z.trans r) ((o.trans m).trans y);exact⟨(kF b (bj (kF k x) i.lo)).trans_eq (JE S s).symm,
     (JE S s).trans_le (kF c (bj (kF j v) i.lo))⟩
def a7 (A S:Mo n)(t:Word n):=t.filter (λ i=>decide (¬c6 A S i))
def f5 (A S:Mo n)(t:Word n):=t.filter (λ i=>decide (c6 A S i))
lemma vk (A S:Mo n)(t:Word n)(G:eN n):
 wtG (a7 A S t++f5 A S t) G=wtG t G:=by
 rw[tN]
 induction t with
 | nil=>simp[a7,f5,wq]
 | cons i t ih=>
   by_cases d:c6 A S i <;>
     simp[a7,f5,d,xg] at ih ⊢ <;> rw[<-ih] <;> ring
lemma uM (A S:Mo n)(t:Word n):
 C A S (a7 A S t++f5 A S t)=C A S t:=by simp only[C,Z,vk]
lemma nQ (S:Mo n)(s:f8 A t):f8 A (a7 A S t++f5 A S t):=by
 intro j hj;apply s;rcases P4 hj with q|q <;> exact(Q4 q).1
lemma ou (A S:Mo n)(t:Word n):yI A S (f5 A S t):=
 λ _ hj=>of_decide_eq_true (Q4 hj).2
def z8 (A:Mo n)(l h:Fn n)(S:Mo n)(t:Word n) :=
 min (p A S) (max 0 (e9 A S l h (f5 A S t) (a7 A S t)))
def d9 (A:Mo n):Nat->Fn n × Fn n
 | 0 => (λ _ _=>0,λ S _=>p A S)
 | k+1 => let (l,h):=d9 A k;(z8 A l h,z8 A h l)
lemma g9 (A:Mo n)(k:Nat):z7 A (d9 A k).1 (d9 A k).2:=by
 induction k with
 | zero=>
   intro S t s;exact⟨M9,(vc S s).1,(vc S s).2,M9⟩
 | succ k ih=>
   intro S t s;obtain⟨x,y⟩:=vc S s;have h:=bracket ih (ou A S t) (nQ S s);rw[uM] at h;simp only[d9,z8];exact⟨N7 (x.trans y) (fO ..),
    (eK ..).trans (max_le x h.1),N7 y (h.2.trans (fy ..)),gC ..⟩
def d3 (f:Fn n)(u:Word n):Word n->Real
 | []=>0
 | i::t=>log (1-i.a*f {i.U} (t++u))+d3 f u t
lemma xV {l h:Fn n}(g:z7 A l h)(s:f8 A (t++u)):
 d3 h u t<=log (Z A ∅ (t++u))-log (Z A ∅ u)∧
 log (Z A ∅ (t++u))-log (Z A ∅ u)<= d3 l u t:=by
 induction t with
 | nil=>simp[d3]
 | cons i t ih=>
   rw[fA] at s ⊢;have f:=i4 s;obtain⟨b,c⟩:=ih f;obtain⟨_,m,y,w⟩:=g {i.U} _ f;have o:=iG (bj y i.lo) 1;have z:=iG (bj m i.lo) 1;have a:=sub_pos.mpr ((bj w i.lo).trans_lt (s i dP));rw[ratio s,fj (vb f).ne' (a.trans_le o).ne',d3,d3];constructor <;> linarith only[b,c,gL a o,gL (a.trans_le o) z]
lemma JV (a:yI A S t):
 Z (A∪S) ∅ t=p A S*Z A ∅ t:=by
 have h:=z6 (R:=∅) a (by simp[D,aA])
 simpa only[Z,union_empty] using h
abbrev Plan (n:Nat):=Nat × (Test n->Bool)
def oy (A:Mo n)(v:Word n):=d3 (λ S _=>p A S) [] v
lemma vo (A:Mo n)(u v:Word n):
 d3 (d9 A 0).2 u v=oy A v∧d3 (d9 A 0).1 u v=0:=by
 unfold oy
 induction v with
 | nil=>simp[d3]
 | cons i v ih=>
   simp only[d3,d9,ei,N6,mY,ir] at ih ⊢;rw[ih.1,ih.2];simp
lemma z9 (s:f8 A (t++u))(k:Plan n):
 d3 (d9 A k.1).2 u (t.filter k.2)+oy A (t.filter λ i=> !k.2 i)
     <=log (Z A ∅ (t++u))-log (Z A ∅ u)∧
 log (Z A ∅ (t++u))-log (Z A ∅ u)<= d3 (d9 A k.1).1 u (t.filter k.2):=by
 let y:=t.filter k.2;let z:=t.filter λ i=> !k.2 i;have a:f8 A (y++u):=by
   intro i hi;apply s;exact P5 ((P4 hi).imp (λ h=>(Q4 h).1) id)
 have b:f8 A (z++(y++u)):=by
   intro i hi;rcases P4 hi with h|h
   · exact s _ (P5 (.inl (Q4 h).1))
   exact a _ h
 have e:Z A ∅ (z++(y++u))=Z A ∅ (t++u):=by
   apply aX rfl;intro G _;have j:wtG (y++z) G=wtG t G:=
     ((List.filter_append_perm k.2 t).map (λ i=>cut i G)).prod_eq
   simp only[tN] at j ⊢;rw[<-j];ring
 have c:=xV (g9 A k.1) a;have g:=xV (g9 A 0) b;obtain⟨l,r⟩:=vo A (y++u) z;rw[e,l,r] at g;constructor <;> linarith only[c.1,c.2,g.1,g.2]
def rG (A S:Mo n)(t u:Word n)(k:Plan n)(up:Bool):=
 let f:=λ B=>if up then (d9 B k.1).1 else (d9 B k.1).2
 let y:=λ B=>if up then (d9 B k.1).2 else (d9 B k.1).1
 let d:=f5 A S t
 let j:=a7 A S t
 log (p A S)+d3 (f (A∪S)) d ((u++j).filter k.2)+
 (if up then 0 else oy (A∪S) ((u++j).filter λ i=> !k.2 i))-d3 (y A) d j
lemma L2 (s:f8 A t)(w:f8 (A∪S) (u++t))(k:Plan n):
 rG A S t u k false<=log (Z (A∪S) ∅ (u++t))-log (Z A ∅ t)∧
 log (Z (A∪S) ∅ (u++t))-log (Z A ∅ t)<=rG A S t u k true:=by
 let j:=a7 A S t;let d:=f5 A S t;have a:f8 (A∪S) ((u++j)++d):=by
   intro i hi;apply w;rw[kO] at hi;rcases P4 hi with h|h
   · exact P5 (.inl h)
   apply P5;right;rcases P4 h with h|h <;> exact(Q4 h).1
 have z:f8 A d:=λ _ h=>s _ (Q4 h).1;have b:=xV (g9 A k.1) (nQ S s);have c:=z9 a k;have h:Z (A∪S) ∅ ((u++j)++d)=Z (A∪S) ∅ (u++t):=by
   simp only[Z,kO,tN u,j,d,vk]
 rw[h,JV (ou A S t),fj (pp ..).ne' (vb z).ne'] at c;rw[show Z A ∅ (a7 A S t++f5 A S t)=Z A ∅ t by simp only[Z,vk]] at b
 dsimp only[j,d] at c;simp only[rG,Bool.false_eq_true,↓reduceIte];constructor <;> linarith only[b.1,b.2,c.1,c.2]
def JW (b:Nat)(H:Mo n):Word n:=
 (gY b H).toList.map λ U=>⟨U,1,N9,M9⟩
def i5 (S:Mo n)(t:aG n->Real):Word n:=
 S.toList.map λ U=>⟨U,1-exp (min (t U) 0),
   sub_nonneg.mpr (jH.mpr (eK ..)),eD _ (iB _).le⟩
def sP (t:Word n):=∀ i∈t,i.a<1
def base (b:Nat)(H:Mo n)(t:aG n->Real):=
 i5 (aY H univ) t++JW b H
lemma pQ (S:Mo n)(t:aG n->Real):sP (i5 S t):=by
 intro i hi;obtain⟨V,_,rfl⟩:=R0 hi;exact sub_lt_self _ (iB _)
lemma lu (a:sP t)(h:sP u):sP (t++u):=by
 intro i hi;exact(P4 hi).elim (a i) (h i)
lemma vq (a:sP t)(s:f8 A u):f8 A (t++u):=by
 intro i hi;rcases P4 hi with j|j
 · have e:p A {i.U}<=1:=by
     unfold p cI pwr;exact div_le_self (by norm_num) (fW (by norm_num))
   exact(eT i.lo e).trans_lt (a _ j)
 exact s _ j
lemma rH (v:d5 b H P)(t:aG n->Real):f8 (H∪P) (base b H t):=by
 apply vq (pQ _ _);intro i hi;obtain⟨V,m,rfl⟩:=R0 hi;have e:0<(D (H∪P) {V}).card:=by
   obtain⟨j,r,a⟩:=not_subset.mp (v _ (mem_toList.mp m));exact P9 ⟨j,P1 ⟨by simpa[aA] using r,a⟩⟩
 change 1*p (H∪P) {V}<1;rw[N2,p,cI,pwr];exact(div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) e.ne')
lemma Ab (G:eN n)(t:aG n->Real)(m:∀ e∈S,t e<=0):
 wtG (i5 S t) G=exp (∑ e∈S,if jU G e then t e else 0):=by
 rw[wtG,i5,kx,<-kG _ (nodup_toList _),
    toList_toFinset,my]
 refine prod_congr rfl λ e he=>?_;simp[Function.comp,cut,eO (m e he)]
 split <;> simp_all
lemma AH (hf:(dE b H).Nonempty){G:eN n}(g:gB G H):
 wtG (JW b H) G=if G∈dE b H then 1 else 0:=by
 rw[wtG,JW,kx,<-kG _ (nodup_toList _),toList_toFinset];by_cases h:G∈dE b H
 · rw[aZ h]
   have y:dW b G=H:=(O6 h).2;refine prod_eq_one λ V m=>?_;obtain⟨r,a⟩:=P0 m;have j:¬jU G V:=λ z=>a (y ▸ (show V∈dW b G from
     O7 ⟨hR _,(O8 r).2,z⟩))
   simp[Function.comp,cut,j]
 rw[bA h];obtain⟨F,f⟩:=hf;have y:dW b F=H:=(O6 f).2;have a:¬dW b G⊆H:=by
   intro s;apply h;refine O7 ⟨hR _,Subset.antisymm s ?_⟩;intro V i;exact O7 ⟨hR _,(O6 (y.symm ▸ i:V∈dW b F)).2.1,g _ i⟩
 obtain⟨V,i,z⟩:=not_subset.mp a;obtain⟨_,r,j⟩:=O6 i;exact prod_eq_zero (P1
   ⟨O9 ⟨bT _,r⟩,z⟩) (by simp[Function.comp,cut,j])
def mu (b:Nat)(H:Mo n)(t:aG n->Real):=
 ∑ e∈aY H univ,t e*(1+ny b H e)/2
lemma xW (hf:(dE b H).Nonempty){t:aG n->Real}
 (a:∀ e∈aY H univ,t e<=0) {X:eN n->Real} {l:Real}
 (e:∀ G,exp (X G)=exp (j5 b H t G+l)*wtG u G) (P:Mo n):
 Z (H∪P) ∅ (u++base b H t)=mg b H P X*(dE b H).card*exp (mu b H t-l):=by
 have f:(0:Real)<(dE b H).card:=P7 (P9 hf);rw[mg,av,bI _ f.ne',M5];simp only[Z,union_empty,proper_union,allG,bv,gated,dE,fiber];refine aX rfl λ G _=>?_;by_cases h:G∈dE b H
 · have y:dW b G=H:=(O6 h).2
   have z:gB G H:=by rw[<-y];exact λ U i=>(O6 i).2.2
   simp only[y,z,jF,ite_true,base,tN,AH hf z,h,Ab G t a,N5];by_cases m:gB G P
   · rw[aZ m,aZ m,e,ik,<-lB,j5,bC,mu]
     ring_nf
   simp[m]
 have y:dW b G≠H:=λ z=>h (O7 ⟨hR _,z⟩);simp only[y,ite_false]
 split
 · rename_i r
   simp[base,tN,AH hf r.1,h]
 rfl
structure Data (n:Nat) where
 w : aG n->Real
 ts : Word n
 l : Real
def pw (U V:Data n):Data n:=⟨λ e=>U.w e+V.w e,U.ts++V.ts,U.l+V.l⟩
def H3 (U:Data n)(s:Real):=∀ e,0<=U.w e∧U.w e<= s
def yJ (b:Nat)(H:Mo n)(h:Real)(X:eN n->Real)(U:Data n)(s:Real):=
 H3 U s∧sP U.ts∧
 ∀ G,exp (X G)=exp (j5 b H (λ e=>h*U.w e) G+U.l)*wtG U.ts G
lemma H4 {h:Real}{X Y:eN n->Real}{U V:Data n}
 (a:yJ b H h X U 1) (d:yJ b H h Y V 1):
 yJ b H h (λ G=>X G+Y G) (pw U V) 2:=by
 refine⟨λ e=>⟨dX (a.1 e).1 (d.1 e).1,?_⟩,lu a.2.1 d.2.1,λ G=>?_⟩
 · dsimp[pw];linarith[(a.1 e).2,(d.1 e).2]
 have z:j5 b H (λ e=>h*(pw U V).w e) G=
   j5 b H (λ e=>h*U.w e) G+j5 b H (λ e=>h*V.w e) G:=by
   unfold j5;rw[<-aH];refine aX rfl λ e _=>?_;dsimp[pw];split <;> ring
 rw[lB,a.2.2,d.2.2,z];simp only[pw,tN,lB];ring
def c7 (b:Nat)(H:Mo n)(q s:Real)(i:gS n):Data n:=
 let R:=cC i.1
 let B:=O5 (b-1) H R
 ⟨λ e=>if e∈aY H R then s else 0,i5 B (λ _=>-(s*q)),
 s*(q*(B.card/pwr (cS (b-1) 2))-q*centerB b H R)⟩
def Xb (b:Nat)(H:Mo n)(h q:Real)(i:gS n):eN n->Real:=
 let R:=cC i.1
 let l:=h*(∑ e∈aY H R,(1+ny b H e)/2) -
       q*((O5 (b-1) H R).card/pwr (cS (b-1) 2))+q*centerB b H R
 tD (aY H R) (O5 (b-1) H R) h q (-l)
lemma KM {A:Mo n}(a:A⊆aY H univ)(b:Nat)(s h:Real)(G:eN n):
 j5 b H (λ e=>h*(if e∈A then s else 0)) G=
   h*s*(num A (jU G)-∑ e∈A,(1+ny b H e)/2):=by
 rw[j5,<-dT a (by
   intro e _ he;simp[he]),L7,<-bC,M4]
 exact aX rfl λ e he=>by simp only[he,ite_true];split <;> ring
lemma AI (b:Nat)(H:Mo n)(h:Real){q s:Real}(z:0<=q)(m:0<= s)(i:gS n):
 yJ b H h (λ G=>s*Xb b H h q i G) (c7 b H q s i) s:=by
 let R:=cC i.1;let B:=O5 (b-1) H R;refine⟨λ e=>?_,pQ _ _,λ G=>?_⟩
 · dsimp[c7];split <;> simp[m]
 have j:aY H R⊆aY H univ:=λ e he=>P1
   ⟨bD (bT _) (P0 he).1,(P0 he).2⟩
 have w:wtG (i5 B (λ _=>-(s*q))) G=exp (-(s*q)*num B (jU G)):=by
   rw[Ab G _ (λ _ _=>neg_nonpos.mpr (ak m z)),L7,M4];congr 1;exact aX rfl λ e _=>by simp
 dsimp only[c7,Xb,tD];rw[KM j,w,<-lB];congr 1;dsimp only[B,R];ring
def exc (b:Nat)(H P:Mo n):=
 (iA b H).filter λ U=>¬ Disjoint (aY H U) (D H P)
def bill (A Y:Mo n):=∑ U∈Y,p A {U}
def tax (n:Nat):=bE n (-1/10)
lemma fee (g:iU b H P):bill (H∪P) (exc b H P)<=tax n:=by
 have y (U:aG n):D (H∪P) {U}=aY H U\(aA P\aA H):=by
   have :aA {U}=aI U:=by simp[aA]
   rw[D,this];ext;simp only[aY,aA,bX,bF,ag];tauto
 simp only[bill,p,y];exact g.2.2.1
lemma JX (g:iU b H P):bill H (exc b H P)<=tax n:=by
 refine aM (aE (λ i _=>?_)) (fee g);apply bV (by unfold pwr;positivity)
 refine fT (by norm_num) (aC ?_)
 intro e he;obtain⟨a,u⟩:=P0 he;exact P1 ⟨a,λ x=>u (by
   rw[aA,bX];exact dG _ x)⟩
lemma L5 (g:iU b H P)(h:iU b H S):bill H (exc b H (P∪S))<=2*tax n:=by
 have e:exc b H (P∪S)=exc b H P∪exc b H S:=by
   ext;simp only[exc,ac,e3,eQ,bF];tauto
 rw[e,lE];refine aM ?_ (N1 (JX g) (JX h));unfold bill;rw[<-fP];exact bJ (M6 λ _ _=>(pp ..).le)
def ban (V:aG n):Test n:=⟨V,1,N9,le_refl _⟩
def j6 (Y:Mo n):Word n:=Y.toList.map ban
lemma KN (Y:Mo n)(G:eN n):wtG (j6 Y) G=∏ V∈Y,cut (ban V) G:=by
 rw[wtG,j6,kx,<-kG _ (nodup_toList _),toList_toFinset]
 rfl
lemma xX {z:Real}(h:0<=z)(a:z<=1/2): -2*z<=log (1-z):=by
 have p:0<1-z:=by linarith
 have e:=cX (inv_pos.mpr p);rw[lF] at e;have j:(1-z)⁻¹<=1+2*z:=(inv_le_iff_one_le_mul₀ p).mpr (by nlinarith)
 linarith
lemma KO {Y:Mo n}(a:f8 A (j6 Y++u)):
 -2*bill A Y<=log (Z A ∅ (j6 Y++u))-log (Z A ∅ u)∧
 log (Z A ∅ (j6 Y++u))-log (Z A ∅ u)<=0:=by
 have h:=xV (g9 A 0) a;let f:=λ i:Test n=>i.a*p A {i.U};have b:-2*(nO f (j6 Y)).sum<= d3 (d9 A 0).2 u (j6 Y)∧
      d3 (d9 A 0).1 u (j6 Y)<=0:=by
   suffices ∀ v:Word n,f8 A (v++u)->(∀ i∈v,i.a=1)->
      -2*(nO f v).sum<= d3 (d9 A 0).2 u v ∧ d3 (d9 A 0).1 u v<=0 by
     exact this _ a λ i hi=>by obtain⟨_,_,rfl⟩:=R0 hi;rfl
   intro v
   induction v with
   | nil=>simp[d3]
   | cons i v ih=>
     intro s g;have y:=g i dP;obtain⟨l,r⟩:=ih (i4 s) (λ j hj=>g j (cB _ hj));have j:=s i dP;rw[y,N2] at j;have w:p A {i.U}<=1/2:=by
       by_cases m:(D A {i.U}).card=0
       · simp[p,cI,m,pwr] at j
       apply bV (by norm_num)
       exact ix (by norm_num) m
     simp only[gH,gI,d3,d9,ei,N6,mY,ir];refine⟨?_,r⟩;rw[eV];exact N1 (by simpa only[f,y,N2] using xX (pp A {i.U}).le w) l
 rw[show(nO f (j6 Y)).sum=bill A Y by
     rw[j6,kx,<-dL _ (nodup_toList _),toList_toFinset];exact aX rfl λ V _=>by simp[f,ban]] at b
 exact⟨b.1.trans h.1,h.2.trans b.2⟩
def b9 (b:Nat)(H P:Mo n)(t:aG n->Real):=
 i5 (aY H univ) t++j6 (gY b H\exc b H P)
lemma vt {t:aG n->Real}(a:f8 A (u++base b H t))(P:Mo n):
 f8 A (u++b9 b H P t)∧
 -2*bill A (exc b H P)<=log (Z A ∅ (u++base b H t))-log (Z A ∅ (u++b9 b H P t))∧
 log (Z A ∅ (u++base b H t))-log (Z A ∅ (u++b9 b H P t))<=0:=by
 have sub:exc b H P⊆gY b H:=(aJ ..).trans (aJ ..);have j:f8 A (j6 (exc b H P)++(u++b9 b H P t)):=by
   intro i hi;apply a;have k:∀ Y⊆gY b H,i∈j6 Y->i∈u++base b H t:=by
     intro Y y m;obtain⟨V,h,rfl⟩:=R0 m;exact P5 (.inr (P5 (.inr
       (ck.mpr ⟨V,mem_toList.mpr (y (mem_toList.mp h)),rfl⟩))))
   rcases P4 hi with h|h
   · exact k _ sub h
   rcases P4 h with h|h
   · exact P5 (.inl h)
   rcases P4 h with h|h
   · exact P5 (.inr (P5 (.inl h)))
   exact k _ aO h
 refine⟨λ i hi=>j _ (P5 (.inr hi)),?_⟩;have e:Z A ∅ (u++base b H t)=Z A ∅ (j6 (exc b H P)++(u++b9 b H P t)):=by
   apply aX rfl;intro G _;change wtG (u++(i5 (aY H univ) t++j6 (gY b H))) G=_;simp only[b9,tN,KN];rw[<-prod_sdiff sub];ring
 rw[e];exact KO j
lemma H5 {t:aG n->Real}(s:f8 H (base b H t))
 (w:f8 (H∪P) (u++base b H t)) (k:Plan n):
 let y:=log (Z (H∪P) ∅ (u++base b H t))-log (Z H ∅ (base b H t))
 rG H P (b9 b H P t) u k false-2*bill (H∪P) (exc b H P)<=y∧
 y<=rG H P (b9 b H P t) u k true+2*bill H (exc b H P):=by
 have a:=vt (u:=[]) (show f8 H ([]++base b H t) from s) P;simp only[jY] at a;obtain⟨i,j,l⟩:=vt w P;obtain⟨r,q⟩:=L2 a.1 i k;intro y;dsimp only[y];constructor <;> linarith only[j,l,r,q,a.2.1,a.2.2]
def bound (b:Nat)(H P:Mo n)(h:Real)(U:Data n)(j:Plan n)(up:Bool):=
 let t:=λ e=>h*U.w e
 U.l+(∑ e∈aY H univ,(t e)^2/8)+rG H P (b9 b H P t) U.ts j up
lemma oH (hf:(dE b H).Nonempty):d5 b H ∅:=by
 obtain⟨G,h⟩:=hf;exact(oN ⟨G,h⟩ _).mpr ⟨G,h,by simp[gB]⟩
def H6 (b:Nat)(H:Mo n)(h:Real):=
 ∀ w:aG n->Real,(∀ e∈aY H univ,|w e|≤2) ->
   let t:=λ e=>h*w e
   |log (av (dE b H) (λ G=>exp (j5 b H t G))) -
    ∑ e∈aY H univ,((t e)^2/8)|≤err n/10000
set_option maxHeartbeats 1500000 in
lemma tO (hf:(dE b H).Nonempty)(v:d5 b H P){h s:Real}
 {U:Data n} {X:eN n->Real} (y:h<=0) (a:H6 b H h) (e:yJ b H h X U s) (q:s<=2) (j:Plan n):
 bound b H P h U j false-2*bill (H∪P) (exc b H P)-err n/10000<=log (mg b H P X)∧
 log (mg b H P X)<=bound b H P h U j true+2*bill H (exc b H P)+err n/10000:=by
 let t:=λ i=>h*U.w i;have w:∀ i∈aY H univ,t i<=0:=λ i _=>fU y (e.1 i).1;have z:=a U.w λ i _=>by rw[cK (e.1 i).1];exact(e.1 i).2.trans q
 have s:=rH (oH hf) t;rw[union_empty] at s;have z':=H5 s (vq e.2.1 (rH v t)) j;dsimp only at z';have t':=xW hf w (u:=[]) (l:=0) (X:=j5 b H t) (by intro G;simp[wq]) ∅
 have m:mg b H ∅ (j5 b H t)=av (dE b H) (λ G=>exp (j5 b H t G)):=by
   simp[mg,av,gated,gB]
 have p:=uI hf (oH hf) (j5 b H t);rw[m] at p;rw[union_empty,jY,N6,m] at t';have f:(0:Real)<(dE b H).card:=P7 (P9 hf);rw[xW hf w e.2.2 P,t',fj (lQ (uI hf v X) f).ne' (iB _).ne',
   fj (uI hf v X).ne' f.ne',fj (lQ p f).ne' (iB _).ne',
   fj p.ne' f.ne',nj,nj] at z'
 dsimp only[t] at z';unfold bound;constructor <;> linarith only[z'.1,z'.2,(abs_le.mp z).1,(abs_le.mp z).2]
def cost (b:Nat)(H P:Mo n):=∑ e∈D H P,jQ b H e
lemma p9 {U:aG n}(a:P∈dF U K (b-1) r):
 ((aA P).card:Real)=dD (b-1) r:=by
 have g:(P:Set (aG n)).PairwiseDisjoint aI:=by
   intro X i V j ne;apply Q7;intro e l f;obtain⟨m,o⟩:=O8 l;obtain⟨z,h⟩:=P8 (show 0<e.card by omega)
   have d:ev P:=by simp only[dF,kJ,ac] at a;exact a.1.2.1
   exact Q6 (d i j ne) (m h) ((O8 f).1 h)
 rw[aA,iC g,fu,<-u6 a];simp[aI,OMA.S_erdos_1156.d]
lemma KP (H P:Mo n):
 log (p H P)=(dS H P-(aA P).card)*log 2:=by
 have e:(D H P).card+(aA H∩aA P).card=(aA P).card:=by
   rw[D,cU,bO]
 have e':((D H P).card:Real)+dS H P=(aA P).card:=by unfold dS;exact_mod_cast e
 rw[p,cI,pwr,eZ,lF,hL,<-e'];ring
lemma logWeight (g:nN H P) :
 log (iF b H P)=dS H P*log 2-∑ e∈aA P\aA H,jQ b H e:=by
 rw[iF,aZ g,prod_ite,kB,<-my,jn,
   eH,filter_notMem_eq_sdiff,fj (by positivity) (iB _).ne',
   hL,nj,dS,cU (aA P) (aA H)]
 ring
lemma centeredTilt (hf:(dE b H).Nonempty)(a:bitTilt b H){h:Real}
 (z:|h| *2<=(L n)^6/n):H6 b H h:=by
 intro w hw;let t:=λ e=>h*w e;let X:=λ G:eN n=>∑ e∈aY H univ,if jU G e then t e else 0;have ht:∀ e∈aY H univ,|t e|≤(L n)^6/n:=by
   intro e he;rw[show t e=h*w e from rfl,lG];exact(bj (hw e he) (fI h)).trans z
 have v:=a.2 t ht;rw[aH] at v;have p:0<av (dE b H) (λ G=>exp (X G)):=
   kL (mh (λ _ _=>iB _) hf) (P7 (P9 hf))
 have e:av (dE b H) (λ G=>exp (j5 b H t G))=
   av (dE b H) (λ G=>exp (X G))*exp (-mu b H t):=by
   unfold av;rw[du,M5];simp only[<-lB,j5,aH,jn,sub_eq_add_neg,X,mu]
 change |log (av (dE b H) (λ G=>exp (j5 b H t G))) -
    ∑ e∈aY H univ,(t e)^2/8|≤err n/10000
 have shift (i j k:Real):i+ -j-k=i-(j+k):=by ring
 rw[e,fj p.ne' (iB _).ne',nj,shift];exact v
set_option maxHeartbeats 1800000 in
lemma denseBits (hf:(dE b H).Nonempty)(a:bs n b x)
 (t:fQ b k (x-1) H M K r):
 1+10/bE n (1/5)<=2 ∧
 H6 b H (2*((if x-1<=46/100 then (r (b-1):Real)/nu M (b-1) else 0)*
   nu M (b-1)*d (b-1)-dD (b-1) r)/d M):=by
 constructor
 · have y:10<=bE n (1/5):=by
     have j:=a.small.2.2.2;have e:aV n^200=bE n (1/5):=by rw[cW];norm_num
     rw[<-e];have f:=fT (show 1<=aV n by linarith) (by decide:1<=200)
     rw[jO] at f;linarith
   linarith only[(div_le_one (show 0<bE n (1/5) by linarith)).mpr y]
 apply centeredTilt hf t.2.1;let c:=b-1;let V:=nu M c;let q:=if x-1<=46/100 then (r c:Real)/V else 0;change |2*(q*V*d c-dD c r)/d M| *2<=(L n)^6/n;have cc:1<=c:=by unfold c;have:=(bw a).2.1;omega
 have vp:0<=V:=by unfold V nu;positivity
 obtain⟨hs,hq⟩:=oF cc r vp (q:=q)
   (by unfold q;split;exact .inl rfl;exact .inr rfl) M
 have np:(0:Real)<n:=by linarith[(bw a).1]
 have m:85*(n:Real)<=100*M:=by exact_mod_cast t.2.2.2.1.1
 have d':(n:Real)^2<=10*d M:=by rw[d,cG];nlinarith[(bw a).1]
 have dp:0<d M:=by nlinarith
 have l:120<=L n:=by linarith only[(dN a.big).1]
 have cb:(c:Real)<=3*L n:=(P3 (cJ b 1)).trans (by linarith only[a.bL.2,l])
 have u:dD c r<=(n:Real)*(3*L n):=(fR t.2.2.2.2.2.1 cc).2.2.2.trans
   (bk (P3 t.2.2.2.1.2.1) cb (O4 _) np.le)
 have big:120*L n<=(L n)^6:=by
   have y:=fT (show 1<=L n by linarith) (by decide:2<=6)
   nlinarith
 have pos:0<=q*V*d c:=ak (ak hq vp) (O4 _);rw[abs_of_nonpos hs,<-neg_div,du,iJ dp np];linarith only[aW u np.le,aW pos np.le,bj d' (show 0<=L n by linarith),aW big dp.le]
lemma L6 {U:aG n}(a:P∈dF U K (b-1) r)(g:iU b H P):
 log (p H P)= -dD (b-1) r*log 2+log (iF b H P)+cost b H P:=by
 rw[KP,p9 a,logWeight g.1];unfold cost D;ring
lemma L8 {U V:aG n}(a:P∈dF U K (b-1) r)(g:iU b H P)
 (a':S∈dF V K (b-1) r) (g':iU b H S):
 log (p H (P∪S))<=(-(2*dD (b-1) r-dS P S))*log 2+
   (log (iF b H P)+log (iF b H S))+(cost b H P+cost b H S):=by
 have e:aA (P∪S)=aA P∪aA S:=bX ..;have m:dS H (P∪S)<=dS H P+dS H S:=by
   unfold dS;rw[e,inter_union_distrib_left];exact_mod_cast dK (aA H∩aA P) (aA H∩aA S)
 have t:((aA (P∪S)).card:Real)+dS P S=((aA P).card:Real)+(aA S).card:=by
   rw[e,dS];exact_mod_cast cA (aA P) (aA S)
 rw[p9 a,p9 a'] at t;rw[KP,logWeight g.1,logWeight g'.1];unfold cost D;linarith only[aW m (lA (by norm_num:(1:Real)<=2)),bZ (λ x=>x*log 2) t]
lemma H7 (a:bs n b x):
 log (1-ε/2)+2*tax n+err n/10000<= -1/250∧
 (4:Real)+2*tax n+err n/10000<=log (ε/2)+10∧
 (1:Real)/125+4*tax n+err n/10000<=log (1+ε):=by
 have l:tax n<=1/1000000:=by
   have np:(0:Real)<n:=by linarith[(bw a).1]
   rw[tax,bE,neg_div,kz np.le,inv_eq_one_div];apply bV (by norm_num)
   rw[mU np];linarith only[fg (log (n:Real)*(1/10)),a.big]
 have u:err n<=1/100:=gC ..;have b:=cX (show 0<1-ε/2 by norm_num[ε])
 have c:=cX (show 0<(1+ε)⁻¹ by norm_num[ε])
 rw[lF] at c;have d:=gL (show(0:Real)<200 by norm_num) (show(200:Real)<=2^8 by norm_num)
 rw[hL] at d;rw[show ε/2=(200:Real)⁻¹ by norm_num[ε],lF]
 norm_num[ε] at b c d;norm_num[ε];constructor
 · linarith
 constructor <;> linarith[hI]
def net (b:Nat)(H P:Mo n)(h:Real)(U:Data n)(j:Plan n)(up:Bool):=
 bound b H P h U j up-log (p H P)
def localEst (b k:Nat)(y:Real)(H:Mo n)(M K:Nat)(r:fB):=
 let c:=b-1
 let m:=(r c:Real)
 let V:=nu M c
 let N:=d M
 let f:=dD c r
 let q:=if y<=46/100 then m/V else 0
 let h:=2*(q*V*d c-f)/N
 let T:=dA b k y H M K r
 let s:=1+10/bE n (1/5)
 let B:=c7 b H q
 let z:= 0-m*n/pwr c-(f^2/N+m^2/V)/2
 (∀ i∈T.C,∃ j:Plan n,
   z-1/250<=net b H i.2 h (B 1 i) j false+cost b H i.2∧
   net b H i.2 h (B s i) j true+cost b H i.2<=z+4) ∧
 ∀ i∈T.C,∀ u∈T.C,¬T.near i u -> d5 b H (i.2∪u.2)->
   let R:=cC i.1
   let W:=cC u.1
   let l:=(R∩W).card
   let I:=dS i.2 u.2
   let Y:=((aA i.2∩aI W).card:Real)+(aA u.2∩aI R).card
   let Z:=ey c i.2 W+ey c u.2 R
   ∃ j:Plan n,net b H (i.2∪u.2) h (pw (B 1 i) (B 1 u)) j true+
    cost b H i.2+cost b H u.2<=
    0-2*m*n/pwr c-f/N*(2*f+Y)-m^2/V-q*Z+f^2/N+
    (-f/N)^2*d l+q^2*nu l c+I*bE n (-45/100)+1/125
set_option maxHeartbeats 2000000 in
lemma JY (a:bs n b x)(hf:(dE b H).Nonempty)
 (p:fQ b k (x-1) H M K r) (g:localEst b k (x-1) H M K r):
 px b k (x-1) H M K r:=by
 let c:=b-1;let V:=nu M c;let q:=if x-1<=46/100 then (r c:Real)/V else 0;let h:=2*(q*V*d c-dD c r)/d M;let s:=1+10/bE n (1/5);let T:=dA b k (x-1) H M K r;have cp:1<=c:=by unfold c;have:=(bw a).2.1;omega
 obtain⟨y,z⟩:=oF cp r (show 0<=V by unfold V nu;positivity) (q:=q)
   (by unfold q;split;exact .inl rfl;exact .inr rfl) M
 change h<=0 at y;obtain⟨w,t⟩:=denseBits hf a p;change H6 b H h at t;obtain⟨lo,hi,up⟩:=H7 a;have ok (i:gS n) (v:i∈T.C):
     i.2∈dF (cC i.1) K (b-1) r∧iU b H i.2:=(O6 v).2.2
 have e (i:gS n):yJ b H h (Xb b H h q i) (c7 b H q 1 i) 1:=by
   simpa only[N2] using AI b H h z N9 i
 obtain⟨g₁,g₂⟩:=g;constructor
 · intro i v vi
   obtain⟨j,l,u⟩:=g₁ i v;obtain⟨m,o⟩:=ok i v;have d:=L6 m o;have f:=(tO hf vi y t (e i) (by norm_num) j).1
   have f':=(tO hf vi y t (AI b H h z
      (show 0<= s by unfold s bE;positivity) i) w j).2
   dsimp only[s,Xb,h,q,V,c] at f f';unfold net at l u;constructor
   · dsimp only
     linarith only[lo,fee o,d,f,l]
   dsimp only;linarith only[hi,JX o,d,f',u]
 intro i v u w' far vi;obtain⟨j,l⟩:=g₂ i v u w' far vi;obtain⟨m,o⟩:=ok i v;obtain⟨m',o'⟩:=ok u w';have d:=L8 m o m' o';have f:=(tO hf vi y t (H4 (e i) (e u)) M9 j).2;dsimp only[Xb,h,q,V,c] at f;unfold net at l;dsimp only;rw[hJ 2 ((r (b-1):Real)^2) (nu M (b-1))];linarith only[up,L5 o o',d,f,l]
def localInput:=Reg λ n b x=>∀ k (H:Mo n),kU n k->(dE b H).Nonempty ->
 (996/1000 < x->∀ M K r,fQ b k (x-1) H M K r->localEst b k (x-1) H M K r)
lemma reduceThick (g:localInput):neededThick:=by
 filter_upwards[g] with n h
 intro b x a k H hk hf hx M K r p;exact JY a hf p (h b x a k H hk hf hx M K r p)
def c4 (A S:Mo n)(t:Word n):=
 ((a7 A S t).map λ i=>i.a*p A (S∪{i.U})).sum
lemma nZ (A S:Mo n)(t:Word n):
 (d9 A 1).1 S t=max 0 (p A S-c4 A S t)∧(d9 A 1).2 S t=p A S:=by
 let f:=λ V:Mo n=>λ _:Word n=>p A V;let g:Fn n:=λ _ _=>0;have step (v u:Word n):
   let m:=(v.map λ i=>i.a*p A (S∪{i.U})).sum
   e9 A S g f u v=p A S-m∧0<= m∧p A S<=e9 A S f g u v:=by
   induction v with
   | nil=>simp[e9]
   | cons i v ih=>
     dsimp only[gH,gI,e9,g,f] at ih ⊢;refine⟨by simp only[ih.1,gH,gI];ring,dX (ak i.lo (pp ..).le) ih.2.1,?_⟩
     linarith only[ih.2.2,ak i.lo (ak (pp A S).le (pp A {i.U}).le)]
 obtain⟨j,k,l⟩:=step (a7 A S t) (f5 A S t);change min (p A S) (max 0 (e9 A S g f (f5 A S t) (a7 A S t)))=_∧
   min (p A S) (max 0 (e9 A S f g (f5 A S t) (a7 A S t)))=_
 rw[j,mM (max_le (pp ..).le (eD _ k)),
    eO (l.trans (fy ..))]
 exact⟨rfl,rfl⟩
lemma xh (S:Mo n)(s:f8 A (i::t)):
 let l:=(d9 A 1).1;let X:Mo n:={i.U};let v:=p A (S∪X)-p A S*p A X
 v-c4 A (S∪X) t<=l (S∪X) t-p A S*p A X∧
 p A (S∪X)-l S (i::t)*l X t<=v+
    (c4 A S (i::t)*p A X+p A S*c4 A X t):=by
 intro l X v;have low (Y:Mo n) (u:Word n):p A Y-c4 A Y u<=l Y u:=
   (fy ..).trans_eq (nZ A Y u).1.symm
 obtain⟨o,m,h,e⟩:=g9 A 1 X _ (i4 s);have u:l X t<=p A X:=m.trans (h.trans e);have j:=low S (i::t);have z:0<=c4 A S (i::t):=by
   obtain⟨_,a,b,c⟩:=g9 A 1 S _ s;linarith only[j.trans (a.trans (b.trans c))]
 constructor
 · unfold v;linarith only[low (S∪X) t]
 unfold v;linarith only[aW j (show 0<=l X t from o),bj u z,bj (low X t) (pp A S).le]
end Avoid
end
end OMA.S_erdos_1156.PlantCalc
namespace OMA.S_erdos_1156.PlantCalc.Avoid
open Real Finset Filter Classical
noncomputable section
variable {n b k M K:Nat}{A H P:Mo n}{x:Real}{r:fB}
def locPairAt (b k:Nat)(y:Real)(H:Mo n)(M K:Nat)(r:fB):=
 let c:=b-1
 let m:=(r c:Real)
 let V:=nu M c
 let N:=d M
 let f:=dD c r
 let q:=if y<=46/100 then m/V else 0
 let h:=2*(q*V*d c-f)/N
 let T:=dA b k y H M K r
 let s:=1+10/bE n (1/5)
 let B:=c7 b H q
 let z:= 0-m*n/pwr c-(f^2/N+m^2/V)/2
 ∀ i∈T.C,∀ u∈T.C,¬T.near i u -> d5 b H (i.2∪u.2)->
   let R:=cC i.1
   let W:=cC u.1
   let l:=(R∩W).card
   let I:=dS i.2 u.2
   let Y:=((aA i.2∩aI W).card:Real)+(aA u.2∩aI R).card
   let Z:=ey c i.2 W+ey c u.2 R
   ∃ j:Plan n,net b H (i.2∪u.2) h (pw (B 1 i) (B 1 u)) j true+
    cost b H i.2+cost b H u.2<=
    0-2*m*n/pwr c-f/N*(2*f+Y)-m^2/V-q*Z+f^2/N+
    (-f/N)^2*d l+q^2*nu l c+I*bE n (-45/100)+1/125
def locPair:=Reg λ n b x=>∀ k (H:Mo n),kU n k->(dE b H).Nonempty ->
 (996/1000 < x->∀ M K r,fQ b k (x-1) H M K r->locPairAt b k (x-1) H M K r)
namespace Duo
variable {g t u v:Word n}{i j:Test n}
def tot (t:Word n)(f:Test n->Real):=(t.map f).sum
lemma add (t u:Word n)(f:Test n->Real):tot (t++u) f=tot t f+tot u f:=by
 simp[tot]
lemma cons (t:Word n)(i:Test n)(f:Test n->Real):tot (i::t) f=f i+tot t f:=by
 simp[tot]
lemma JZ (A S:Mo n)(t u:Word n):c4 A S (t++u)=c4 A S t+c4 A S u:=by
 simp[c4,a7]
lemma ol (A S:Mo n)(t:Word n)(i:Test n):
 c4 A S (i::t)=c4 A S [i]+c4 A S t:=by
 rw[<-JZ,List.singleton_append]
lemma dom (A S:Mo n)(t:Word n)(i:Test n):c4 A S t<=c4 A S (i::t):=by
 rw[ol];apply ej;exact gW λ z hz=>by
   obtain⟨j,_,rfl⟩:=R0 hz;exact ak j.lo (pp ..).le
def rem (A:Mo n)(g:Word n)(i:Test n):=
 c4 A {i.U} g-c4 A {i.U} [i]
def low (A:Mo n)(g:Word n)(i:Test n):=max 0 (p A {i.U}-rem A g i)
def two (A:Mo n)(g:Word n)(i j:Test n):=
 let S:={i.U}∪({j.U}:Mo n)
 max 0 (p A S-(c4 A S g-c4 A S [i]-c4 A S [j]))
def row (A:Mo n)(g:Word n)(up:Bool)(i j:Test n):=
 if c6 A {i.U} j then 0 else
 j.a*(if up then p A ({i.U}∪{j.U})-low A g i*low A g j
     else two A g i j-p A {i.U}*p A {j.U})
def Kt (A:Mo n)(g:Word n)(up:Bool)(i j:Test n):=i.a*row A g up i j
lemma KQ (A:Mo n)(g:Word n)(up:Bool)(i j:Test n):
 Kt A g up i j=Kt A g up j i:=by
 have e:c6 A {i.U} j↔c6 A {j.U} i:=disjoint_comm;have m:two A g i j=two A g j i:=by
   unfold two;dsimp only;rw[union_comm,sub_right_comm (c4 _ _ g)]
 unfold Kt row;rw[e,m,union_comm];split_ifs <;> ring
def oL (A:Mo n)(g t:Word n):=∀ S,c4 A S t<=c4 A S g
lemma xY (h:oL A g (i::t)):oL A g t:=λ S=>(dom ..).trans (h S)
lemma cov (A S R:Mo n):p A S*p A R<=p A (S∪R):=by
 rw[p,p,p,e3];unfold cI pwr;rw[eZ,eZ,eZ,<-mul_inv,<-cr];exact inv_anti₀ (by positivity) (fT (by norm_num) (dK ..))
lemma A0 (h:oL A g (i::t)):low A g i<=(d9 A 1).1 {i.U} t:=by
 rw[(nZ ..).1];apply max_le_max M9;apply iG;unfold rem;rw[le_sub_iff_add_le',<-ol];exact h _
lemma A1 (h:oL A g (i::j::t)):
 two A g i j<=(d9 A 1).1 ({i.U}∪{j.U}) t:=by
 rw[(nZ ..).1];apply max_le_max M9;apply iG;rw[le_sub_iff_add_le',le_sub_iff_add_le',<-ol,<-ol];exact h _
set_option maxHeartbeats 1800000 in
lemma KR (h:oL A g (i::(t++u)))(s:f8 A (t++u))
 (e:∀ j∈t,¬c6 A {i.U} j):
 let S:Mo n:={i.U};let l:=(d9 A 1).1;let y:=(d9 A 1).2;let a:=e9 A S l y u t;let b:=e9 A S y l u t
 p A S-tot t (row A g true i)<=a∧a<=p A S∧
 b<=p A S-tot t (row A g false i)∧p A S-c4 A S t<=b:=by
 induction t with
 | nil=>simp[e9,tot,c4,a7]
 | cons j t ih=>
   rw[fA] at h s;have h':oL A g (i::(t++u)):=by
     intro R;apply aM _ (h R);rw[ol,ol A R (j::_)];exact N1 M9 (dom ..)
   have ne:=e j dP;obtain⟨a,b,c,d⟩:=ih h' (i4 s) λ k m=>e k (cB _ m);let S:Mo n:={i.U};let l:=(d9 A 1).1;let Y:=j::(t++u);have m:=A0 h;have r:=A0 (xY h);have f:=A1 h;obtain⟨o,w,z,p'⟩:=g9 A 1 S Y s;obtain⟨_,w',z',p''⟩:=g9 A 1 {j.U} (t++u) (i4 s);have a₁:=bk m r (fO 0 _) o;have a₂:=(bk (w.trans (z.trans p')) (w'.trans (z'.trans p''))
     (g9 A 1 {j.U} _ (i4 s)).1 (pp ..).le).trans (cov ..)
   have a₃:=((g9 A 1 (S∪{j.U}) _ (i4 s)).2.1.trans
     ((g9 A 1 (S∪{j.U}) _ (i4 s)).2.2.1.trans
      (g9 A 1 (S∪{j.U}) _ (i4 s)).2.2.2))
   dsimp only[S,Y] at a₂ a₃;dsimp only[e9,fA];rw[cons,cons,ol,show c4 A {i.U} [j]=j.a*p A ({i.U}∪{j.U}) by
       simp[c4,a7,ne]]
   simp only[row,ne,if_false,if_true,Bool.false_eq_true,(nZ _ _ _).2];refine⟨?_,?_,?_,?_⟩
   · linarith only[a,bj a₁ j.lo]
   · exact(eD _ (ak j.lo (sub_nonneg.mpr a₂))).trans b
   · linarith only[c,bj f j.lo]
   · linarith only[d,bj a₃ j.lo,bj (ak (pp A {i.U}).le
       (pp A {j.U}).le) j.lo]
lemma KS (A R S:Mo n)(t:Word n):
 c4 A R (a7 A S t++f5 A S t)=c4 A R t:=by
 rw[JZ]
 induction t with
 | nil=>simp[a7,f5,c4]
 | cons j t ih=>
   rw[ol,<-ih];by_cases e:c6 A S j <;>
     simp[a7,f5,e] <;> rw[ol] <;> ring
lemma KT (A:Mo n)(g t:Word n)(up:Bool)(i:Test n):
 tot (a7 A {i.U} t) (row A g up i)=tot t (row A g up i):=by
 induction t with
 | nil=>rfl
 | cons j t ih=>
   rw[cons,<-ih];by_cases e:c6 A {i.U} j
   · simp[a7,row,e]
   simp[a7,e,cons]
def o0 (A:Mo n)(g:Word n)(i:Test n):=max 0 (rem A g i-p A {i.U})
lemma KU (h:oL A g (i::t))(s:f8 A t):
 let S:Mo n:={i.U}
 p A S-tot t (row A g true i)<=(d9 A 2).1 S t∧
 (d9 A 2).2 S t<=p A S-tot t (row A g false i)+o0 A g i:=by
 let S:Mo n:={i.U};have d:oL A g (i::(a7 A S t++f5 A S t)):=by
   intro R;rw[ol,KS,<-ol];exact h R
 obtain⟨a,b,c,f⟩:=KR d (nQ S s)
   (λ j m=>of_decide_eq_true (Q4 m).2)
 rw[KT] at a c;have z:c4 A S (a7 A S t)<=rem A g i:=by
   have w:=d S;rw[ol,JZ] at w;have u:0<=c4 A S (f5 A S t):=by
     apply gW;intro x hx;obtain⟨j,_,rfl⟩:=R0 hx;exact ak j.lo (pp ..).le
   change _<=c4 A S g-c4 A S [i];linarith only[w,u]
 let l:=(d9 A 1).1;let y:=(d9 A 1).2;change _<=z8 A l y S t∧z8 A y l S t<=_;refine⟨N7 (a.trans b) (a.trans (fy ..)),?_⟩;refine(eK ..).trans (max_le ?_ (c.trans (bJ (fO ..))));have m:=f.trans c;change (0:Real)<=p A S-_+max 0 (rem A g i-p A S);linarith only[m,z,fy (0:Real) (rem A g i-p A S)]
lemma J1 {z w:Real}(a:0<=z)(c:z<=w)(d:w<=1/2):
 -z-2*w^2<=log (1-z):=by
 have h:0<1-z:=by linarith
 have m:=cX (inv_pos.mpr h);rw[lF] at m;have y:(1-z)⁻¹<=1+z+2*z^2:=(inv_le_iff_one_le_mul₀ h).mpr
   (by nlinarith[ak (bH z) (sub_nonneg.mpr (c.trans d))])
 linarith only[m,y,kI a c 2]
def J2 (A:Mo n)(g:Word n)(up:Bool)(i:Test n):=
 let m:=i.a*p A {i.U}
 0-m-(if up then 0 else 2*m^2+i.a*o0 A g i)
def tQ (A:Mo n)(g:Word n)(up:Bool)(i:Test n)(t:Word n):=
 J2 A g up i+tot t (Kt A g up i)
lemma J3 (A:Mo n)(g t:Word n)(up:Bool)(i:Test n):
 tot t (Kt A g up i)=i.a*tot t (row A g up i):=by
 induction t with
 | nil=>simp[tot]
 | cons j t ih=>rw[cons,cons,ih,eV];rfl
lemma L9 (h:oL A g (i::t))(s:f8 A (i::t)):
 log (1-i.a*(d9 A 2).1 {i.U} t)<=tQ A g true i t ∧
 (i.a*p A {i.U}<=1/2->tQ A g false i t<=log (1-i.a*(d9 A 2).2 {i.U} t)):=by
 obtain⟨a,b⟩:=KU h (i4 s);obtain⟨o,u,w,z⟩:=g9 A 2 {i.U} t (i4 s);have m:=bj z i.lo;have p:=sub_pos.mpr (((bj (u.trans w) i.lo).trans m).trans_lt (s i dP));simp only[tQ,J2,J3,if_true,Bool.false_eq_true,if_false];constructor
 · linarith only[cX p,bj a i.lo]
 intro e;linarith only[bj b i.lo,J1 (ak i.lo (o.trans (u.trans w))) m e]
def uC (A:Mo n)(g u t:Word n)(up:Bool)(i:Test n):=
 tQ A g up i u+(tot t (Kt A g up i)-Kt A g up i i)/2
def xj (A:Mo n)(g u t:Word n)(up:Bool):=tot t (uC A g u t up)
lemma KV (A:Mo n)(g u t:Word n)(up:Bool)(i:Test n):
 xj A g u (i::t) up=tQ A g up i (t++u)+xj A g u t up:=by
 have e (v:Word n):
   tot v (uC A g u (i::t) up)=tot v (uC A g u t up)+tot v (Kt A g up i)/2:=by
   induction v with
   | nil=>simp[tot]
   | cons j v ih=>
     rw[cons,cons,cons,ih];have y:uC A g u (i::t) up j=uC A g u t up j+Kt A g up i j/2:=by
       unfold uC;rw[cons,KQ A g up j i];ring
     rw[y];ring
 unfold xj;rw[cons,e];simp only[uC,tQ,cons,add];ring
def small (A:Mo n)(t:Word n):=∀ i∈t,i.a*p A {i.U}<=1/2
lemma J4 (h:oL A g (t++u))(s:f8 A (t++u)):
 d3 (d9 A 2).1 u t<=xj A g u t true∧
 (small A t->xj A g u t false<= d3 (d9 A 2).2 u t):=by
 induction t with
 | nil=>simp[d3,xj,tot]
 | cons i t ih=>
   rw[fA] at h s;obtain⟨a,b⟩:=ih (xY h) (i4 s);obtain⟨c,d⟩:=L9 h s;rw[KV,KV,d3,d3];exact⟨N1 c a,λ m=>N1 (d (m i dP))
    (b λ j hj=>m j (cB _ hj))⟩
def Q (A:Mo n)(u t:Word n)(up:Bool):=xj A (t++u) u t up
lemma sandwich (s:f8 A (t++u)):
 d3 (d9 A 2).1 u t<=Q A u t true∧
 (small A t->Q A u t false<= d3 (d9 A 2).2 u t):=J4 (λ _=>M9) s
lemma yK (A P:Mo n)(t:Word n):small A (a7 A P t):=by
 intro i hi;have h:¬c6 A P i:=of_decide_eq_true (Q4 hi).2;have z:(D A {i.U}).card≠0:=by
   intro e;apply h;simp[c6,gx.mp e]
 apply aM (dQ (pp ..).le i.hi);exact bV (by norm_num) (ix (by norm_num) z)
def J5 (b:Nat)(H P:Mo n)(h:Real)(U:Data n)(w5:Test n->Bool):=
 let t:=λ e=>h*U.w e
 let a:=b9 b H P t
 let u:=f5 H P a
 let v:=a7 H P a
 U.l+(∑ e∈aY H univ,(t e)^2/8)+Q (H∪P) u ((U.ts++v).filter w5) true-Q H u v false
lemma upper (hf:(dE b H).Nonempty)(v:d5 b H P)(h:Real)
 (U:Data n) (a:sP U.ts) (w5:Test n->Bool):
 net b H P h U (2,w5) true<=J5 b H P h U w5:=by
 let t:=λ e=>h*U.w e;let w:=b9 b H P t;let u:=f5 H P w;let y:=a7 H P w;have l:=rH (oH hf) t;rw[union_empty] at l;have s:f8 H w:=(vt (u:=[]) (show f8 H ([]++base b H t) from l) P).1;have d:=(sandwich (nQ P s)).2 (yK H P w);have f:=(vt (vq a (rH v t)) P).1;have x:f8 (H∪P) ((U.ts++y).filter w5++u):=by
   intro i hi;apply f;rcases P4 hi with r|r
   · exact P5 ((P4 (Q4 r).1).imp
       id λ e=>(Q4 e).1)
   exact P5 (.inr (Q4 r).1)
 have m:=(sandwich x).1;dsimp only[t,u,y,w] at m d;simp only[net,bound,rG,J5,if_true];linarith only[m,d]
lemma J6 (a:bs n b x)(hx:46/100<x-1)
 (m:(n:Real)-M<=iy (x-1)*n):
 1000*(n:Real)^2<=nu M (b-1):=by
 have nn:=(bw a).1;have np:(0:Real)<n:=by linarith
 have l:0<=log n:=by linarith[a.big]
 have z:iy (x-1)=142/1000:=by unfold iy;split_ifs <;> norm_num <;> linarith
 rw[z] at m;have cb:((b-1:Nat):Real)<=b:=P3 (cJ ..);have y:(6/7:Real)*n+((b-1:Nat):Real)<=M:=by
   have f:2000*(b:Real)<=n:=by
     have w:(n:Real)=aV n^1000:=by rw[cW];norm_num[bE]
     have t:=a.small.2.2.2;have g:=fT (show 1<=aV n by linarith) (by decide:3<=1000)
     nlinarith[a.small.2.1,mul_le_mul_of_nonneg_right
       (show 2000<=aV n^2 by nlinarith) (show 0<=aV n by linarith)]
   linarith
 have r:bE n (-451/1000)<=(6/7:Real)^(b-1):=by
   have e:=gL (by norm_num:(0:Real)<(2^9)⁻¹)
     (by norm_num:((2:Real)^9)⁻¹<=(6/7:Real)^40)
   rw[lF,hL,hL] at e;norm_num at e;have t:=a.bL.2;unfold L at t;rw[<-hJ,dC (by linarith[gG])] at t
   unfold bE;apply(fD (jX np _) (by positivity)).mp
   rw[eX np,hL];linarith only[bj e (O4 (b-1)),aW cb
     (lA (by norm_num:(1:Real)<=2)),t,l]
 have j:=((aW r (show 0<=nu n (b-1) by unfold nu;positivity)).trans
    (ratioNu (by norm_num) y))
 have f:=bj j (show 0<=2*aV n^2 by positivity)
 have v:=(bw a).2.2.2.2.2.2;rw[a.mean] at v;have h:bE n (-451/1000)*(n*bE n x)<=2*aV n^2*nu M (b-1):=by
   linarith only[bj v (show 0<=bE n (-451/1000) by unfold bE;positivity),f]
 apply gs _ (show 0<2*aV n^2 by unfold aV bE;positivity)
 refine aM ?_ h;have bnd:2000<=aV n^2:=by nlinarith[a.small.2.2.2]
 calc
   _=2000*(aV n^2*(n:Real)^2):=by ring
   _<=aV n^4*(n:Real)^2:=by
     rw[show(4:Nat)=2+2 by rfl,cr,aT]
     exact aW bnd (by positivity)
   _=bE n (4/1000+2):=by
     rw[cW];unfold bE;rw[hN np];norm_num
   _<=_:=by
     rw[show(n:Real)*bE n x=bE n (1+x) by unfold bE;rw[hN np,rpow_one]]
     unfold bE;rw[<-hN np];exact jv (by linarith) (by linarith)
def rate (n:Nat):=bE n (-45/100)
lemma oA (a:bs n b x):
 0<=rate n∧rate n*aV n^450=1∧aV n^540/(n:Real)<=rate n/1000:=by
 have np:(0:Real)<n:=by linarith[(bw a).1]
 have s:0<=rate n:=by unfold rate bE;positivity
 have e:rate n*aV n^450=1:=by
   rw[cW];unfold rate bE;rw[<-hN np];norm_num
 refine⟨s,e,?_⟩;have f:rate n*n=aV n^550:=by
   rw[show(n:Real)=aV n^450*aV n^550 by rw[<-cr,cW];norm_num[bE],
     <-aT,e,N2]
 rw[bW np,du,f,dC (by norm_num:(0:Real)<1000),cY]
 exact a8 a.small.2.2.2 (by decide)
lemma J7 (a:bs n b x)(hf:(dE b H).Nonempty)
 (g:RegularB b (x-1) H) (P S:Mo n):
 cost b H P+cost b H S<=cost b H (P∪S)+dS P S*rate n/4:=by
 obtain⟨l,y,u,_,_⟩:=i6 a g (R:=univ) (by rw[bB];omega) hf
 let v:=aV n^540/(n:Real);have h3:3<=b:=by
   exact_mod_cast (show(3:Real)<=b by linarith[(dN a.big).1,a.bL.1])
 have f:1000*b<=n:=by exact_mod_cast (bw a).2.2.1
 obtain⟨p,e,m⟩:=oA a;have r:rate n<=1:=by
   have z:=fW (show 1<=aV n by linarith[a.small.2.2.2]) (n:=450)
   linarith only[bj z p,e]
 have h:bS n b+2*v^2<=rate n/4:=by
   change v<=_ at m;have i:0<=v:=l.dp';linarith only[y,m,i,p,bj (show v<=1 by linarith) i]
 unfold cost;rw[e3,<-fP];apply N1 M9;apply aM (aE (g:=λ _=>rate n/4) ?_)
 · rw[M3,aD,<-hJ]
   exact div_le_div_of_nonneg_right (aW (P3 (aC
     (eR (show D H P⊆aA P from aO) (show D H S⊆aA S from aO)))) p)
     (by norm_num)
 intro e j;obtain⟨q,z⟩:=P0 (Q2 j).1;exact(v9 h3 (by omega) l.deg l.dp u l.dp' y e
    (P1 ⟨cR _ q,z⟩)).trans h
def nX (H P:Mo n)(R:aG n):Real:=(D H P∩aI R).card
lemma wv {R:aG n}{S:Mo n}(t:P∈dF R K (b-1) r)
 (a:iU b H P) (s:iU b H S):
 dD (b-1) r+((aA S∩aI R).card:Real)<=
 nX H (P∪S) R+dS P S+2*bE n (55/100):=by
 have sub:aA P⊆aI R:=by
   intro e h;obtain⟨U,m,i⟩:=Q8 h;refine bD (show U⊆R from ?_) i;have j:fz P=R:=by simp only[dF,kJ,ac] at t;exact t.1.2.2.1
   rw[<-j];exact gQ id m
 have v:aA P∪(aA S∩aI R)⊆D H (P∪S)∩aI R∪
     ((aA H∩aA P)∪(aA H∩aA S)):=by
   rw[e3];intro e he;simp only[D,bF,aR,ag] at he ⊢;have:=@sub e;tauto
 have l:aA P∩(aA S∩aI R)⊆aA P∩aA S:=
   eR (Subset.refl _) aN
 have z:=(aC v).trans ((dK ..).trans
   (jZ (dK ..) _))
 have y:=(kD z (aC l));rw[cA] at y;have e:=(aB (α:=Real)).mpr y;push_cast at e;rw[<-p9 t];unfold nX dS;have m:=a.2.1;have j:=s.2.1;unfold dS at m j;linarith only[e,m,j]
set_option maxHeartbeats 1800000 in
lemma xZ (a:bs n b x)(t:fQ b k (x-1) H M K r):
 let F:=dD (b-1) r/d M
 0<d M∧0<=F∧2*F<=rate n/4∧4*bE n (55/100)*F<=1/1000:=by
 intro F;let A:=aV n;have j:1000<=A:=a.small.2.2.2;have np:(0:Real)<n:=by linarith[(bw a).1]
 have m:85*(n:Real)<=100*M:=by exact_mod_cast t.2.2.2.1.1
 have d':(n:Real)^2<=10*d M:=by rw[d,cG];nlinarith[(bw a).1]
 have dp:0<d M:=by nlinarith
 have cb:((b-1:Nat):Real)<=A:=(P3 (cJ ..)).trans a.small.2.1;obtain⟨_,_,z,f⟩:=fR t.2.2.2.2.2.1 (by have:=(bw a).2.1;omega)
 have u:=f.trans (bk (P3 t.2.2.2.1.2.1) cb (O4 _) np.le);have bnd:F*n<=10*A:=by
   unfold F;rw[du,bW dp];linarith only[aW u np.le,bj d' (show 0<=A by linarith)]
 refine⟨dp,N8 z dp.le,?_,?_⟩
 · have y:F<=A^540/n:=by
     rw[dC np];have p:=a8 j (by decide:1<540)
     rw[jO] at p;linarith
   linarith only[y,(oA a).2.2,(oA a).1]
 have e:(n:Real)=A^1000:=by unfold A;rw[cW];norm_num[bE]
 rw[show bE n (55/100)=A^550 by unfold A;rw[cW];norm_num]
 apply eG _ np;have y:=a8 j (by decide:551<552)
 have w:=a8 j (by decide:552<1000)
 linarith only[bj bnd (show 0<=A^550 by positivity),y,w,e,
      show 0<=A^551 by positivity]
lemma KW (a:bs n b x)(t:fQ b k (x-1) H M K r):
 let c:=b-1;let m:=(r c:Real);let V:=nu M c;let q:=if x-1<=46/100 then m/V else 0
 m^2/V<=2*q*m-q^2*V+1/1000:=by
 intro c m V q;unfold q
 split
 · by_cases e:V=0
   · simp[e]
   rw[show 2*(m/V)*m-(m/V)^2*V=m^2/V by field_simp;ring]
   exact bJ (by norm_num)
 next h=>
   obtain⟨P,hp⟩:=t.2.2.1;obtain⟨p,j,_⟩:=O6 hp;have g:1000*(n:Real)^2<=V:=by
     apply J6 a (jI h);have u:=(O6 (O6 p).1).2.2;rw[cC,dV (bT _),bB] at j;have l:(fz P).card<=n:=by simpa using gA (fz P)
     rw[<-j,gX l];linarith only[u]
   have w:m<=n:=(fR t.2.2.2.2.2.1
     (by have:=(bw a).2.1;omega)).1.trans (P3 t.2.2.2.1.2.1)
   have vp:0<V:=by nlinarith[(bw a).1]
   rw[bW vp];linarith only[kI (show 0<= m by unfold m;positivity) w 2,g]
lemma yL (b:Nat)(H:Mo n)(h q:Real)(i u:gS n)
 (e:(cC i.1).card=M) (f:(cC u.1).card=M):
 let U:=pw (c7 b H q 1 i) (c7 b H q 1 u)
 (∑ v∈aY H univ,(h*U.w v)^2/8)<=
   (h/2)^2*(d M+d (cC i.1∩cC u.1).card):=by
 intro U;let R:=cC i.1;let S:=cC u.1;let B:=aY H univ;let z:=(h/2)^2/2;let w:=λ(V v:aG n)=>if v∈aI V then z else 0;have p:0<=z:=by unfold z;positivity
 have l (V:aG n):(∑ v∈B,w V v)<=d V.card*z:=by
   unfold w;rw[<-bv,M3,aD];exact aW (P3 ((aC (show B.filter (·∈aI V)⊆aI V from
      λ _ hv=>(O6 hv).2)).trans_eq (aP 2 V))) p
 have y:(∑ v∈B,(h*U.w v)^2/8)=∑ v∈B,(w R v+w S v+2*w (R∩S) v):=by
   apply aX rfl;intro v hv;have m:v∉aA H:=(P0 hv).2;have j:v∈aI (R∩S)↔v∈aI R∧v∈aI S:=by
     simp only[aI,ah,gK];tauto
   change (h*((if v∈aY H R then 1 else 0)+(if v∈aY H S then 1 else 0)))^2/8=_;simp only[w,z,j,aY,ag,m,not_false_eq_true,and_true];split_ifs <;> first | ring1 | tauto
 rw[y,aH,aH,<-M4];have c:=l R;have a:=l S;rw[show R.card=M from e] at c;rw[show S.card=M from f] at a;change _<=(h/2)^2*(d M+d (R∩S).card);have d':=l (R∩S);unfold z at c a d';linarith only[c,a,d']
def py (c:Nat)(H P S:Mo n)(U:aG n):Prop:=
 ∃ F∈P,F.card=c∧Disjoint (aI F) (aA H∪aA S)∧
 (U=F∨∃ v:Fin n,v∉F∧U=insert v F∧Disjoint (jN F v) (aA H∪aA (P∪S)))
def c5 (c:Nat)(H P S:Mo n)(i:Test n):Bool:=
 decide ((aI i.U∩D H (P∪S)).card<=1∨py c H P S i.U∨py c H S P i.U)
def e4 (A:Mo n)(t:Word n):=tot t λ i=>i.a*p A {i.U}
def A2 (A:Mo n)(u t:Word n)(up:Bool):=Q A u t up+e4 A t
def e5 (c:Nat)(H:Mo n)(R:aG n):=(O5 c H R).card/pwr (c.choose 2)
def uD (b:Nat)(H P:Mo n):=∑ e∈D H P,dU b H e
def slack (P S:Mo n):=1/500+dS P S*rate n/4
def edge (A:Mo n)(i:Test n)(e:aG n):=
 if e∈D A {i.U} then i.a*p A {i.U} else 0
def load (A:Mo n)(t:Word n)(e:aG n):=tot t λ i=>edge A i e
def pB (A:Mo n)(u t:Word n):=
 ∑ e∈aI univ,load A t e*(load A u e+load A t e/2)
def pY (A:Mo n)(i j:Test n):=∑ e∈aI univ,edge A i e*edge A j e
lemma rf (A:Mo n)(i j:Test n):
 pY A i j=(D A {i.U}∩D A {j.U}).card*(i.a*p A {i.U}*(j.a*p A {j.U})):=by
 let Z:=D A {i.U}∩D A {j.U};have s:Z⊆aI univ:=aN.trans (aO.trans (cR _));rw[pY,<-dT s]
 · rw[<-aD,<-M3]
   exact aX rfl λ e he=>by simp[edge,(Q2 he).1,(Q2 he).2]
 intro e _ ne;simp only[Z,aR] at ne;unfold edge;split_ifs <;> first | tauto | simp
lemma wy (A S R:Mo n):
 ((D A S∩D A R).card+1:Real)*(p A S*p A R)<=p A (S∪R):=by
 let k:=(D A S∩D A R).card;have h:(k:Real)+1<=(2:Real)^k:=by
   induction k with
   | zero=>simp
   | succ m ih=>rw[nB,iK];linarith[O4 (α:=Real) m]
 refine aM (aW h (ak (pp ..).le (pp ..).le)) ?_;exact gN (by
   rw[p,p,p,e3];unfold cI pwr k;rw[eZ,eZ,<-mul_inv,<-cr,<-cA,cr];field_simp)
lemma xk (A:Mo n)(g:Word n)(i j:Test n)(h:¬c6 A {i.U} j):
 let S:Mo n:={i.U}∪{j.U}
 pY A i j-Kt A g false i j<= i.a*j.a*(p A S-two A g i j):=by
 simp only[rf,Kt,row,h,if_false,Bool.false_eq_true];linarith only[bj (wy A {i.U} {j.U}) (ak i.lo j.lo)]
lemma yM (A:Mo n)(g:Word n)(i j:Test n)(h:¬c6 A {i.U} j)
 (r:0<=rem A g i) (t:0<=rem A g j):
 Kt A g true i j<= i.a*j.a*(p A ({i.U}∪{j.U})-p A {i.U}*p A {j.U}+
 p A {i.U}*rem A g j+p A {j.U}*rem A g i):=by
 have a:0<=low A g j:=fO ..;have z:p A {i.U}-rem A g i<=low A g i:=fy ..;have y:p A {j.U}-rem A g j<=low A g j:=fy ..;simp only[Kt,row,h,if_false,if_true];rw[<-aT];apply bj _ (ak i.lo j.lo);have m:=bj y (pp A {i.U}).le;linarith only[m,aW z a,bj (show low A g j<=p A {j.U} from
    max_le (pp ..).le (eD _ t)) r]
def extra (A:Mo n)(g u t:Word n)(up:Bool)(i:Test n):=
 let E:=λ j=>Kt A g up i j-pY A i j
 tot u E+tot t E/2-Kt A g up i i/2-
  (if up then 0 else 2*(i.a*p A {i.U})^2+i.a*o0 A g i)
def rh (A:Mo n)(u t:Word n)(up:Bool):=tot t (extra A (t++u) u t up)
lemma xm (A:Mo n)(i:Test n)(f:Test n->Real)(t:Word n):
 tot t (λ j=>f j-pY A i j)=tot t f-∑ e∈aI univ,edge A i e*load A t e:=by
 induction t with
 | nil=>simp[tot,load]
 | cons j t ih=>
   rw[cons,cons,ih];simp only[pY,load,cons,eV,aH];ring
lemma x1 (A:Mo n)(u t:Word n)(up:Bool):
 A2 A u t up=pB A u t+rh A u t up:=by
 suffices ∀ v:Word n,
   tot v (uC A (t++u) u t up)+e4 A v=
   (∑ e∈aI univ,load A v e*(load A u e+load A t e/2))+
     tot v (extra A (t++u) u t up) from this t
 intro v
 induction v with
 | nil=>simp[load,e4,tot]
 | cons i v ih=>
   have w:e4 A (i::v)=i.a*p A {i.U}+e4 A v:=cons ..;have l:uC A (t++u) u t up i+i.a*p A {i.U}=
      (∑ e∈aI univ,edge A i e*(load A u e+load A t e/2))+extra A (t++u) u t up i:=by
     simp only[uC,tQ,J2,extra,xm,eV,aH,
       <-hJ,<-lS]
     ring
   rw[cons,w,cons];simp only[load,cons,jq,aH] at ih l ⊢;linarith only[ih,l]
def A3 (b M:Nat)(H:Mo n)(r:fB)(q:Real)(i u:gS n):=
 let c:=b-1
 let m:=(r c:Real)
 let V:=nu M c
 let N:=d M
 let F:=dD c r/N
 let G:=q*V*d c/N
 let h:=2*(q*V*d c-dD c r)/N
 let U:=pw (c7 b H q 1 i) (c7 b H q 1 u)
 let R:=cC i.1
 let W:=cC u.1
 let P:=i.2
 let S:=u.2
 let z:=P∪S
 let a:=b9 b H z (λ e=>h*U.w e)
 let v:=a7 H z a
 let y:=f5 H z a
 let t:=(U.ts++v).filter (c5 c H P S)
 let L:=uD b H z
 let θ:=bS n b
 L+2*m*n/pwr c+q*(e5 c H R+e5 c H W)+
   F*(nX H z R+nX H z W)+q*(2*m+ey c P W+ey c S R)-q^2*V
   <=e4 (H∪z) t-e4 H v+slack P S ∧
 pB (H∪z) y t-pB H y v<=
   (d b-1)*θ*L-(D H z).card*θ^2/2+2*G*θ*N+
   (G^2-2*G*(h/2))*(N+d (R∩W).card)+slack P S/2 ∧
 rh (H∪z) y t true-rh H y v false<=
   q*(centerB b H R+centerB b H W)-2*G*θ*N+q^2*nu (R∩W).card c+slack P S/2
lemma KX (b:Nat)(H P:Mo n):
 cost b H P=uD b H P-(d b-1)*bS n b*uD b H P+
 (D H P).card*bS n b^2/2:=by
 unfold cost jQ;rw[aH,<-M5,M3,aD];unfold uD;ring
lemma A4 {F G N h l:Real}(h₀:h/2=G-F):
 (G^2-2*G*(h/2))*(N+l)+(h/2)^2*(N+l)=F^2*N+F^2*l:=by
 rw[h₀];ring
set_option maxHeartbeats 2000000 in
lemma uE {i u:gS n}{q:Real}(a:A3 b M H r q i u)
 (hf:(dE b H).Nonempty) (v:d5 b H (i.2∪u.2)) (dp:0<d M)
 (e:(cC i.1).card=M) (f:(cC u.1).card=M):
 let c:=b-1;let m:=(r c:Real);let V:=nu M c;let N:=d M;let F:=dD c r/N;let h:=2*(q*V*d c-dD c r)/N;let U:=pw (c7 b H q 1 i) (c7 b H q 1 u);let R:=cC i.1;let W:=cC u.1;let z:=i.2∪u.2;let l:=(R∩W).card
 net b H z h U (2,c5 c H i.2 u.2) true+cost b H z<=
  0-2*m*n/pwr c-F*(nX H z R+nX H z W)-q*(2*m+ey c i.2 W+ey c u.2 R)+
   q^2*V+dD c r^2/N+F^2*d l+q^2*nu l c+2*slack i.2 u.2:=by
 intro c m V N F h U R W z l;have e₁:sP U.ts:=lu (pQ _ _) (pQ _ _);refine aM (N1 (upper hf v h U e₁ _) M9) ?_;have w:=yL b H h q i u e f;have y:=A4 (N:=N) (l:=d l) (F:=F) (G:=q*V*d c/N) (h:=h)
    (by unfold F h;ring)
 have t:F^2*N=dD c r^2/N:=by
   have j:0<N:=dp;unfold F;field_simp
 rw[t] at y;have j:U.l=q*(e5 c H R+e5 c H W)-
   q*(centerB b H R+centerB b H W):=by
   dsimp only[U,pw,c7,c,e5,R,W];ring
 obtain⟨a₁,a₂,a₃⟩:=a;let Y:=b9 b H z (λ e=>h*U.w e);let B:=f5 H z Y;let J:=a7 H z Y;let T:=(U.ts++J).filter (c5 c H i.2 u.2);have b₁:=x1 (H∪z) B T true;have b₂:=x1 H B J false;unfold A2 at b₁ b₂;dsimp only[J5];rw[j,KX];dsimp only[B,J,T,Y,F,U,h,m,V,N,z,R,W,l,c] at w y a₁ a₂ a₃ b₁ b₂ ⊢;linarith only[a₁,a₂,a₃,w,y,b₁,b₂]
def want:=Reg λ n b x=>∀ k (H:Mo n),kU n k->(dE b H).Nonempty ->
 996/1000<x->∀ M K r,fQ b k (x-1) H M K r->
 let c:=b-1
 let q:=if x-1<=46/100 then (r c:Real)/nu M c else 0
 let T:=dA b k (x-1) H M K r
 ∀ i∈T.C,∀ u∈T.C,¬T.near i u -> d5 b H (i.2∪u.2)->A3 b M H r q i u
set_option maxHeartbeats 2000000 in
lemma reducePair (p:want):locPair:=by
 filter_upwards[p] with n h
 intro b x a k H hk hf hx M K r t;let T:=dA b k (x-1) H M K r;have ok (i:gS n) (v:i∈T.C):
     (cC i.1).card=M∧i.2∈dF (cC i.1) K (b-1) r∧iU b H i.2:=
   ⟨(O6 (O6 v).2.1).2.1,(O6 v).2.2⟩
 dsimp only[locPairAt];intro i m u j far vi;obtain⟨e,g,o⟩:=ok i m;obtain⟨f,g',o'⟩:=ok u j;obtain⟨dp,fp,b₁,b₂⟩:=xZ a t;have y:=uE (h b x a k H hk hf hx M K r t i m u j far vi) hf vi dp e f;have z:=J7 a hf t.1.1 i.2 u.2;have l:=wv g o o';have w:=wv g' o' o;rw[union_comm u.2 i.2,dS,cU (aA u.2) (aA i.2)] at w;have v:=KW a t;have d₁:=aW l fp;have d₂:=aW w fp;have d₃:=aW b₁ (show 0<=dS i.2 u.2 by unfold dS;positivity)
 refine⟨(2,c5 (b-1) H i.2 u.2),?_⟩;unfold slack at y;simp only[rate,dS,neg_div,neg_sq] at y z d₁ d₂ d₃ ⊢;linarith only[y,z,d₁,d₂,d₃,v,b₂]
end Duo
end
end OMA.S_erdos_1156.PlantCalc.Avoid
end

import Conjectures.Erdos.P1156.Location

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace P1156NamesRegular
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
alias mS := Finset.mul_sum
alias sM := Finset.sum_mul
alias nnL := mul_le_mul_of_nonpos_left
alias lR := le_rfl
alias mo := mul_one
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
end P1156NamesRegular

section
open OMA.S_erdos_1156 renaming Fam->Mo
open Finset renaming mem_filter->ac,mem_sdiff->ag,mem_powersetCard->ah,sum_le_sum_of_subset_of_nonneg->ao,card_le_card->aC,sum_le_sum->aE,sum_add_distrib->aH,filter_subset->aJ,eq_of_subset_of_card_le->aL,inter_subset_left->aN,sdiff_subset->aO,card_powersetCard->aP,disjoint_iff_inter_eq_empty->aQ,mem_inter->aR,sum_congr->aX,disjoint_left->bg,sum_filter->bv,card_fin->bB,sum_sub_distrib->bC,powersetCard_mono->bD,mem_union->bF,mem_image->bG,mem_biUnion->bN,card_sdiff_add_card_inter->bO,subset_univ->bT,union_biUnion->bX,sdiff_eq_self_of_disjoint->cj,card_union_add_card_inter->cA,not_disjoint_iff->cD,mem_union_right->cF,inter_subset_right->cO,card_union_of_disjoint->cQ,inter_comm->cU,card_pos->cZ,sdiff_subset_sdiff->dk,mem_union_left->dG,induction_on->dH,singleton_subset_iff->dJ,card_union_le->dK,ext_iff->dO,card_insert_of_notMem->dR,sum_subset->dT,card_sdiff_of_subset->dV,card_empty->dY,mem_singleton->eg,card_biUnion_le->ek,card_erase_of_mem->eB,sdiff_eq_empty_iff_subset->eE,filter_mem_eq_inter->eH,not_disjoint_iff_nonempty_inter->eM,disjoint_union_right->eQ,inter_subset_inter->eR,mem_erase->eW,card_image_of_injOn->eY,mem_Icc->fo,subset_insert->fC,sum_comm->fE,inter_eq_right->fJ,subset_union_left->fK,sum_union_inter->fP,erase_subset->fV,sum_filter_add_sum_filter_not->gi,card_singleton->gj,mem_powerset->gw,card_eq_zero->gx,card_le_univ->gA,single_le_sum->gD,sum_eq_zero->gF,mem_product->gJ,subset_inter_iff->gK,mem_insert->gM,subset_union_right->gP,subset_biUnion_of_mem->gQ,not_nonempty_iff_eq_empty->gT,sum_image->gV,sum_fiberwise_of_maps_to->hH,mem_univ->hR,mem_image_of_mem->hS,sum_sdiff->io,card_biUnion->iC,insert_subset->iH,sum_eq_single_of_mem->iO,card_le_one->iQ,card_product->iT,card_image_le->iX,mem_insert_self->iZ,sum_neg_distrib->jn,mem_singleton_self->jy,subset_iff->jB,card_filter_le->jG,card_filter_add_card_filter_not->jJ,sdiff_union_of_subset->jL,sum_boole->jM,filter_subset_filter->jS,empty_subset->kq,insert_erase->kv,mem_range->ky,prod_const->kB,sdiff_sdiff_eq_self->kE,card_sdiff->kH,eq_empty_of_forall_notMem->kK,mem_insert_of_mem->kM,card_univ->kT,sum_union->kX,card_pair->kZ,card_le_card_of_injOn->lI,sum_div->lS,prod_pow_eq_pow_sum->lU,sum_pos->mh,notMem_erase->mE,union_subset->mN,card->mP
open Fintype renaming card->iE,card_fin->kW
open List renaming mem_append->aF,mem_filter->aK,mem_toFinset->bx,mem_map->ck,mem_cons_of_mem->cB,filter_append->dB,sum_toFinset->dL,mem_cons_self->dP,cons_append->fA,mem_append_left->gq,map_cons->gH,sum_cons->gI,sum_nonneg->gW,nodup_append->hE,mem_of_mem_erase->iI,filter_filter->jz,nil_append->jY,map_map->kx,prod_toFinset->kG,append_assoc->kO,filter_true->lh,sum_eq_zero->li,nodup_cons->lH,mem_append_right->lJ,erase_cons_tail->lO,map_congr_left->lV,filter_eq_self->lW,filter_cons->mO,map_append->mV,sum_append->mW,mem_cons->nD,map->nO
open Nat renaming cast_le->aB,cast_choose_two->cG,choose_le_choose->cH,sub_le->cJ,choose->cS,cast_add->dI,mul_le_mul_left->eI,cast_pos->eJ,choose_le_pow->fd,cast_sum->fu,choose_pos->fF,eq_zero_of_not_pos->fN,choose_succ_right_eq->fX,choose_succ_succ->fZ,pow_le_pow_left->gv,cast_zero->gE,cast_sub->gX,choose_mul->hZ,mul_le_mul->ig,choose_eq_zero_of_lt->iW,pos_of_ne_zero->jA,factorial_mul_descFactorial->jK,choose_one_right->jT,choose_symm->jV,pow_sub_le_descFactorial->jW,add_le_add_left->jZ,cast_one->kj,cast_mul->ku,add_sub_cancel->kA,add_le_add->kD,add_sub_of_le->kN,descFactorial_le_pow->kQ,factorial->kR,card_Icc->lq,le_mul_of_pos_left->lD,zero_le->lK,mul_le_mul_right->lM,pow_le_pow_right->lN,card_Ico->mC,lt_succ_of_le->mJ,le_of_lt_succ->mL,le_succ->mQ,one_le_cast->mR,cast_succ->nB,sub_self->nG
open OMA.S_erdos_1156 renaming inside->aA,Block->aG,pairs->aI,tiny->aV,mulR->aW,free->aY,mulL->bj,RangeOK->bs,nuSize->bw,powN->bE,theta->bS,coin->cx,leftV->cC,coinPos->cE,fair->cI,inside_sub->cR,tiny_pow->cW,denseTrial->dA,edgesIn->dD,fibers->dE,shapes->dF,largeScale->dN,Ipair->dS,localTheta->dU,family->dW,condWt->eo,disj->ev,countIn->ey,ordinary->eF,cancelR->eG,Graph->eN,unionV->fz,Profile->fB,Thick->fQ,roundBounds->fR,coinEq->fS,powR->fT,cancelL->gs,proper->gB,proper_iff->gO,admissS->gR,Item->gS,universeB->gU,tests->gY,frac->iy,exceptional->iA,partWeight->iF,admB->iU,expInc->jv,star->jN,penalty->jQ,packs->jR,indep->jU,powL->kI,bins->kJ,Base->kU,component->kY,L40_s3->lL,normalizer->lY,tokens->lZ,Thin->mI,bias->ny,linked->nA,available->nF,Params->nH,Stats->nK,capOK->nN
open Real renaming log_le_sub_one_of_pos->cX,log_rpow->eX,add_one_le_exp->fg,log_mul->fj,log_le_log_iff->fD,rpow_natCast->fH,log_two_gt_d9->gG,log_le_log->gL,log_two_lt_d9->hI,log_pow->hL,rpow_add->hN,exp_pos->iB,exp_le_one_iff->jH,rpow_pos_of_pos->jX,log_div->ko,rpow_neg->kz,log_nonneg->lA,exp_add->lB,log_inv->lF,exp_sum->my,rpow_def_of_pos->mU,log_one->mY,exp_neg->nh,log_exp->nj,one_le_exp_iff->nx,exp_zero->nL
open Set renaming InjOn->gr,MapsTo->lX,Icc->nJ
open P1156NamesRegular (ak aD aM aT aZ bk bA bH bI bJ bV bW bZ cr cK cY du dC dQ dX dZ ei ej es eD eK eL eO eS eT eV eZ fy fG fI fO fU fW fY gy gC gN gZ hJ hO ik ir ix iG iJ iK iL iV jq jC jD jE jF jI jO jP kF kL kP kV lC lE lG lQ mA mB mG mH mM mX nr nI)
open Finset renaming sum_const->M3,mul_sum->M4,sum_mul->M5,sum_nonneg->M6,mem_Icc->M7
open P1156NamesRegular (M9 N1 N2 N3 N4 N5 N6 N7 N8 N9 O1 O2 O3)
open OMA.S_erdos_1156 renaming castNN->O4,clean->O5
namespace OMA.S_erdos_1156
namespace Sc
open Nat renaming sub_add_cancel->nsA,factorial_succ->nf
open Filter Classical Finset Real
noncomputable section
alias⟨mf,fm⟩:=mem_filter
alias⟨mc,cm⟩:=mem_powersetCard
alias⟨mp,pm⟩:=mem_powerset
alias⟨_,bm⟩:=mem_biUnion
alias⟨md,dm⟩:=Finset.mem_sdiff
alias⟨mu,_⟩:=mem_union
alias⟨mi,im⟩:=mem_Icc
alias⟨_,Cl⟩:=Nat.cast_le
alias⟨dl,dlr⟩:=Finset.disjoint_left
open P1156NamesRegular (mS sM nnL lR mo)
open Finset renaming sum_nonneg->sn,sum_const->sc,mem_of_mem_erase->me
open Real renaming exp->E,exp_le_exp->ee
open OMA.S_erdos_1156 renaming tiny->N,threshold->th,distSize->ds,matchings->mT,castNN->NN,mulL->o,mulR->O,off_addBack->oa,probPos->pP,topCount->tc
abbrev Z:=Real
abbrev Gr:=eN
variable {n b c k j s K M:Nat}{q x z:Z}{R U V:aG n}{P Q H:Mo n}{G:Gr n}
lemma eP{t:Z}:0<=E t:=(iB t).le
lemma l2:0<=log 2:=by positivity
lemma pn(h:bs n b x):(0:Z)<n:=by linarith[(bw h).1]
lemma bh(h:bs n b x):2<=b:=(bw h).2.1
lemma eb(h:bs n b x):b-1+1=b:=by have:=bh h;omega
lemma sub(U:aG n):jU G U↔aI U⊆off G:=by simpa[off,gB,aA] using gO G {U}
def W(q:Z)(P:Mo n)(G:Gr n):=E (-q*num P (jU G))
lemma fb{S T:Finset (Gr n)}(hq:0<=q)(P:Mo n)(A:Mo n)(h:∀G∈T,A⊆off G∧∀B⊆A,addBack (G,B)∈S):(∑G∈T,W q P G)<=cI A*∑G∈S,W q P G:=by
 rw[cI,eZ,jD,dC (by unfold pwr;positivity)]
 exact flipBound _ _ _ _ h (λ_ _=>eP) (λ_ _ h=>ee.mpr (nnL (Cl (aC λ_ a=>fm ⟨(mf a).1,λv i w j l=>(mf a).2 v i w j (h l)⟩)) (neg_nonpos.mpr hq)))
lemma wi(a:U∉P)(q:Z)(G:Gr n):W q (insert U P) G=W q P G-if jU G U then (1-E (-q))*W q P G else 0:=by
 simp only[W,L7,sum_insert a,eV,lB];split<;>simp;ring
lemma er(h:#(V∩U)<=1):Disjoint (aI V) (aI U):=by apply dlr;intro e a d;let l:=aC (subset_inter (mc a).1 (mc d).1);have:=(mc a).2;omega
lemma nb(U:aG n)(h:∀V∈P,#(V∩U)<=1)(q:Z):cx #U*∑G:Gr n,W q P G<=∑G:Gr n with jU G U,W q P G:=by
 let T:=λQ:Mo n=>(allG n).filter λG=>gB G Q;let m(Q:Mo n)(V:aG n):(T Q).filter (λG=>jU G V)=T (insert V Q):=by ext;simp only[T,ac];simp[allG,gB,nr]
 suffices ∀Q:Mo n,(∀V∈Q,#(V∩U)<=1)->cx #U*∑G∈T Q,W q P G=∑G∈T (insert U Q),W q P G by simpa[T,allG,gB] using (this ∅ (by simp)).le
 induction P using dH with
 | empty=>
  intro Q g;let d:Disjoint (aA Q) (aI U):=by simpa[aA,disjoint_biUnion_left] using λV y=>er (g V y)
  simp[W,num,T,forcedCard,fS (U:=U) rfl];rw[show aA (insert U Q)=aI U∪aA Q from biUnion_insert];simp[cI,pwr,cQ d.symm,cr];ring
 | @insert V P v ih=>
  intro Q g;let j:=ih (λ_ a=>h _ (kM a));simp_rw[wi v];rw[bC,bC,<-bv,<-bv,<-mS,<-mS,m,m,Finset.insert_comm V U];rw[<-j (insert V Q) (by simp[h V (iZ ..)];exact g),<-j Q g];ring
def rs(n c:Nat)(d:Z):=∀U:aG n,#U=c->(∑V∈gU n c with nA U V,eo c #(V∩U))<=d
lemma mg{d:Z}(hd:rs n c d)(hq:0<=q)(a:P⊆gU n c)(u:U∈gU n c)(e:U∉P):(1-q*d)*cx c*(∑G:Gr n,W q P G)<=∑G:Gr n with jU G U,W q P G:=by
 let R:=P.filter λV=>#(V∩U)<=1;let T:=(gU n c).filter (nA U);let B:=∑G:Gr n,W q R G;let E:=univ.filter λG:Gr n=>jU G U;let hu:=(mc u).2;let bp:0<=B:=sn λ_ _=>eP;let co:=(cE c).le;let l:=nb (P:=R) U (λ_ h=>(mf h).2) q;rw[hu] at l;let rem:(∑G∈E,W q R G*num T (jU G))<=d*(cx c*B):=by
  refine aM ?_ (O (hd U hu) (ak co bp));simp only[L7,mS,mul_ite,mo,ei];rw[fE,sM];refine aE λV hv=>?_;rw[<-bv];let A:Mo n:={U,V};let m:cI (aA A)=cx c*eo c #(V∩U):=by
   apply mul_left_cancel₀ (show(iE (Gr n):Z)≠0 by positivity)
   rw[<-aT,<-forcedCard,<-pairCard u (mf hv).1];simp[allG,dW,A,gB,hu,(mc (mf hv).1).2]
  rw[show E.filter (λG=>jU G V)=univ.filter (λG:Gr n=>gB G A) by ext;simp[A,E,gB],dZ,<-aT,<-m]
  exact fb hq _ _ λ_ h=>⟨(gO _ _).mp (mf h).2,λ_ _=>hR _⟩
 let t:(∑G∈E,(W q R G-q*(W q R G*num T (jU G))))<=∑G∈E,W q P G:=by
  refine aE λG _=>?_;let r:num P (jU G)<=num R (jU G)+num T (jU G):=by unfold num;norm_cast;refine(aC ?_).trans (dK _ _);simp only[jB,R,T,bF,ac,nA];grind
  refine aM ?_ (ee.mpr (nnL r (by linarith:-q<=0)));rw[eV,lB];change _<=W q R G*_
  linarith[o (fg (-q*num T (jU G))) (show 0<=W q R G from eP)]
 rw[bC,<-mS] at t;rcases jC (1-q*d) 0 with h|h
 ·exact(fU (fU h co) (sn λ_ _=>eP)).trans (sn λ_ _=>eP)
 let j:(∑G:Gr n,W q P G)<=B:=aE λG _=>ee.mpr (nnL (Cl (aC (jS _ (aJ _ _)))) (neg_nonpos.mpr hq));refine(o j (ak h co)).trans ?_;unfold B E at*;linarith[o rem hq]
lemma lap{d:Z}(hd:rs n c d)(hq:0<=q)(a:P⊆gU n c):(∑G:Gr n,W q P G)<=iE (Gr n)*E
  (-(1-E (-q))*(1-q*d)*(#P*cx c)):=by
 induction P using dH with
 | empty=>simp[W,num]
 | @insert U P e ih=>
  let i:=insert_subset_iff.mp a;let t:=mg hd hq i.2 i.1 e;simp_rw[wi e];rw[bC,<-bv,<-mS,dR e,dI,kj,jq,N2,eV,lB,<-aT];refine aM ?_ (O (ih i.2) eP);refine aM ?_ (o (fg _) (sn λ_ _=>eP));linarith[o t (sub_nonneg.mpr (jH.mpr (by linarith:-q<=0)))]
def D(n c:Nat):=nu n c*N n^100/(n:Z)^2
lemma lg(h:bs n b x):10^8<=N n∧(N n)^1000=n∧(n:Z)^2<=2*N n^498*nu n (b-1):=by
 let l:10^8<=N n:=by linarith[h.bL.1,h.small.2.1,(dN h.big).1]
 let e:N n^1000=n:=by norm_num[cW,bE]
 refine⟨l,e,?_⟩;let a:N n^504<=nu n b:=by rw[cW,h.mean];exact jv (by linarith[(bw h).1]) (by push_cast;exact h.lo)
 let y:=(o a (pn h).le).trans (bw h).2.2.2.2.2.2;apply eG _ (show 0<N n^2 by positivity)
 let v:N n^498*N n^504=(n:Z)*N n^2:=by rw[<-e,<-cr,<-cr]
 linarith[o y (show 0<=N n^498 by positivity),bZ (λa=>(n:Z)*a) v]
set_option maxRecDepth 24576 in
lemma vp(h:bs n b x):0<nu n (b-1):=pos_of_mul_pos_right ((sq_pos_of_pos (pn h)).trans_le (lg h).2.2) (by positivity)
set_option maxRecDepth 24576 in
set_option maxHeartbeats 6000000 in
lemma row(h:bs n (c+1) x):rs n c (D n c):=by
 intro U hu;let np:=pn h;let ct:(c:Z)<=N n:=(Cl (mQ c)).trans h.small.2.1;let cp:(0:Z)<c:=P7 (by have:=bh h;omega)
 have v:=vp h
 rw [kA] at v
 let A:=nu n c*bE n (-1.91);let p:0<=A:=by unfold A bE;positivity
 let step(l:Nat)(a:2<=l)(y:l<c):(#(layer U c l):Z)*eo c l<=A:=by
  let cp':0<=eo c l:=by unfold eo cx;bound
  rcases jC (2*l) (c+1) with j|j
  ·let bn:=gA U;rw[hu,kW] at bn
   let m:=lL (R:=univ) (t:=c) U (l:=l) (by rw[bB];omega) (show 0<=bE n (-999/1000) by unfold bE;positivity)
    (by
     rw[hu,bB];let z:=boundD h (y.le.trans (mQ c));push_cast at z;nlinarith)
   rw[jM] at m;refine aM (O (aM (Cl (aC ?_)) m) cp') ?_
   ·exact λ_ h=>fm ⟨(mf h).1,(mf h).2.ge⟩
   change (#(gU n c):Z)*_*_<=_;unfold A eo;rw[<-μeq,mul_mul_mul_comm];refine o ?_ (ak (NN _) (cE c).le);unfold bE;apply(fD (by bound) (by bound)).mp
   simp (disch:=positivity) only[fj,hL,eX];linarith[leftSlope h a j,h.big]
  refine(O (layerHi hu l) cp').trans ?_
  have lower : (n:Z)^2 ≤ 2 * bE n (((498:Nat):Z) / 1000) * nu n c := by
    have scale := (lg h).2.2
    rw [kA,cW] at scale
    exact scale
  let vl:=gL (sq_pos_of_pos np) lower
  unfold bE at vl;unfold eo cx A bE;apply(fD (by bound) (by bound)).mp
  simp (disch:=positivity) only[fj,eX,hL,gX y.le] at vl ⊢;let w:=(dN h.big).2.2.2.2;let e:=O h.bL.1 l2;let m:=(gL cp (Cl (mQ c))).trans (bsmall h).2;let jl:(c:Z)+1<=2*l:=by exact_mod_cast j
  let z:1<=(c:Z)-l:=by rw[le_sub_iff_add_le'];norm_cast
  push_cast at e;unfold d;rw[cG,cG];push_cast at vl;let u:log c+log n-((c:Z)+l-1)*log 2/2<= -0.45*log n:=by linarith[h.big,hI,O jl l2]
  linarith[o u (by linarith:0<=(c:Z)-l),O z (show 0<=log n by linarith[h.big]),h.big,hI]
 let f V (hv:V∈(gU n c).filter (nA U)):#(V∩U)∈Ico 2 c:=by
  obtain⟨r,u,a⟩:=mf hv;let y:=(mc r).2;refine mem_Ico.mpr ⟨a,jI λi=>u ?_⟩;exact(aL aN (by omega:#V<= #(V∩U))).symm.trans
   (aL cO (by omega))
 rw[<-hH (g:=λV=>#(V∩U)) f];refine aM (b:=∑_∈Ico 2 c,A) (aE λl hl=>?_) ?_
 ·obtain⟨a,y⟩:=mem_Ico.mp hl
  refine aM ?_ (step l a y);rw[aX rfl (g:=λ_=>eo c l) (λV h=>by rw[(mf h).2]),sc,aD]
  exact O (Cl (aC λ_ h=>fm ⟨(mf (mf h).1).1,(mf h).2⟩)) (by unfold eo cx;bound)
 rw[sc,aD,mC];refine(O ((Cl (cJ _ _)).trans ct) p).trans ?_;rw[D,dC (by bound)]
 unfold A N bE;apply(fD (by positivity) (by positivity)).mp
 simp (disch:=positivity) only[fj,hL,eX];norm_num;linarith[h.big]
lemma en(hq:0<=q):E (-q)<=1-q+q^2/2:=by
 rw[nh,inv_le_iff_one_le_mul₀ (iB _)];let t:0<=1-q+q^2/2:=by nlinarith[bH (1-q)]
 linarith[O (quadratic_le_exp_of_nonneg hq) t,bH (q^2)]
def X(c:Nat)(G:Gr n):=(#(dW c G):Z)
set_option maxHeartbeats 6000000 in
lemma un(c:Nat)(G:Gr n):num (gU n c) (jU G)=X c G:=by
 unfold num X;congr 2;ext;simp[dW,gU]
set_option maxHeartbeats 6000000 in
lemma moM(h:bs n b x)(e:c+1=b)(hq:0<=q):(∑G:Gr n,E (q*(nu n c-X c G)))<=iE (Gr n)*E (q^2*nu n c/2+(q*nu n c)^2*N n^100/(n:Z)^2):=by
 subst b
 have v:=vp h
 rw [kA] at v
 let a:=lap (row h) hq (Subset.refl _);simp only[W,un,μeq] at a;simp_rw[mB,sub_eq_add_neg,<-jP,lB];rw[<-mS];refine(o a eP).trans ?_;rw[dZ,<-lB,<-lB];refine o (ee.mpr ?_) (NN _);unfold D;simp only[es _ ((n:Z)^2)];linarith[O (en hq) v.le,O (fg (-q)) (show 0<=nu n c*N n^100*((n:Z)^2)⁻¹*q*nu n c by positivity)]
def sf(c:Nat)(G:Gr n):=n*(X c G-nu n c)<=N n^250*nu n c/4
set_option maxRecDepth 24576 in
set_option maxHeartbeats 6000000 in
lemma high(h:bs n b x):pr n (λG=>¬sf (b-1) G)<=1/1000:=by
 let c:=b-1;let v:=nu n c;let t:=N n;let l:10^8<=t:=(lg h).1;let tp:1<=t:=by linarith
 let p:0<v:=vp h;let np:=pn h;let q:=(n:Z)/(t^249*v)
 have tp' : 0 < t := lt_of_lt_of_le zero_lt_one tp
 have divpos : 0 < t^249*v := mul_pos (pow_pos tp' _) p
 let qp:0<q:=div_pos np divpos
 let eq:q*(t^249*v)=n:=bI _ divpos.ne'
 let r:q^2*v/2<=1:=by
  let a:(n:Z)^2<=2*t^498*v:=(lg h).2.2;apply eG _ (mul_pos (pow_pos tp' 498) p)
  linarith[bZ (λu:Z=>u^2) eq]
 let s:(q*v)^2*t^100/(n:Z)^2<=1:=by
  rw[bW (by bound),N2,<-eq]
  linarith[o (fT tp (by decide:100<=498)) (bH (q*v))]
 let m:(∑G:Gr n,E (q*(v-X c G)))<=iE (Gr n)*(t/4)/1000:=by refine(moM h (eb h) qp.le).trans ?_;rw[hJ _ _ (1000:Z)];refine o ((ee.mpr (N1 r s)).trans ?_) (NN _);rw[lB];nlinarith[exp_one_lt_d9,iB 1]
 apply rare _ (λG=>E (q*(v-X c G))+q*(X c G-v)) (t/4) (by bound)
 ·intro G
  linarith[fg (q*(v-X c G))]
 ·intro G h
  let d:t^250*v/4<n*(X c G-v):=jI h;let f:=o d.le qp.le;apply eG _ np;linarith[bZ (λu:Z=>u*t) eq,O (iB (q*(v-X c G))).le np.le]
 unfold X;rw[aH,<-mS,bC,meanCount,sc,aD,kT];simp only[v,O1,ei,hO];exact m
def stb(R:aG n)(S:Finset (Gr n)):=∀G∈S,∀A⊆aI R,addBack (G,A)∈S
def fr(S:Finset (Gr n))(U:aG n):=S.filter λG=>jU G U
section
variable {S:Finset (Gr n)}
lemma L0(w:stb R S):stb (R\U) (fr S U):=by
 intro G h A a;obtain⟨g,i⟩:=mf h;refine fm ⟨w G g A ?_,(sub _).mpr ?_⟩
 ·exact a.trans (bD aO)
 rw[oa];intro B b;refine dm ⟨(sub _).mp i b,?_⟩;exact λy=>dl (er (by simp)) b (a y)
def ff(c:Nat)(q:Z)(i:Nat):=if i=c then E (-q)+cx c else 1
lemma fp(c:Nat)(q:Z)(i:Nat):0<ff c q i:=by have:=cE c;unfold ff;split<;>positivity
lemma ch(h:bs n (c+1) x):cx c*n<=1:=by
 let np:=pn h;unfold cx;apply(fD (by bound) zero_lt_one).mp
 simp (disch:=positivity) only[fj,eX,mY,d,cG];let e:=O h.bL.1 l2;push_cast at e;let r:1.9*log n<=c*log 2:=by linarith[h.big,(dN h.big).2.2.2.2,hI]
 let l:3<=(c:Z):=by nlinarith[h.big,hI,NN (α:=Z) c]
 nlinarith[h.big,hI]
def Y(c:Nat)(q:Z)(G:Gr n):=E (q*(nu n c-X c G))
def pt(c:Nat)(q:Z)(S:Finset (Gr n)):=∑G∈S,Y c q G
lemma pp(S:Finset (Gr n))(c:Nat)(q:Z):0<=pt c q S:=sn λ_ _=>eP
lemma fL(hq:0<=q)(w:stb R S)(u:U⊆R):pt c q (fr S U)<=cx #U*ff c q #U*pt c q S:=by
 let T:=fr S U;let I:=gU n c;let y(G:Gr n):Y c q G=E (q*nu n c)*W q I G:=by rw[Y,W,<-lB];unfold I;rw[un];ring_nf
 let f(P:Mo n):(∑G∈T,W q P G)<=cx #U*∑G∈S,W q P G:=by
  rw[fS (U:=U) rfl];apply fb hq;intro G hg;obtain⟨g,i⟩:=mf hg;exact⟨(sub _).mp i,λA a=>w G g A (a.trans (bD u))⟩
 unfold pt;simp_rw[y];rw[<-mS,<-mS,dZ];refine o ?_ eP;unfold ff;split
 next a=>
  let i:U∈I:=cm ⟨bT _,a⟩;let P:=I.erase U;let B:=∑G∈T,W q P G;let m:(∑G∈S,W q I G)=(∑G∈S,W q P G)-(1-E (-q))*B:=by
   rw[<-kv i];simp_rw[wi (mE _ _)];rw[bC,<-bv,<-mS]
   rfl
  let t:(∑G∈T,W q I G)=E (-q)*B:=by rw[<-kv i];unfold B;rw[mS];refine aX rfl λG hg=>?_;rw[wi (mE _ _),aZ (mf hg).2];unfold P;ring
  rw[a] at f;rw[m,t,a];let x:=f I;rw[m,t] at x;let cp:=(cE c).le;let b:0<=B:=sn λ_ _=>eP;linarith[o x cp,o (f P) (iB (-q)).le,o (ak (bH (E (-q))) b) cp]
 rw[mo];exact f I
def J(c s:Nat):=if s=0 then Icc 1 c else {c+1}
def de(a:Z)(K s:Nat):=if s=0 then (K:Z) else a
def C (c:Nat)(a:Z)(G:Gr n):Nat->Nat->aG n->Z
| 0,_,R=>if R=∅ then 1 else 0
| K+1,s,R=>(∑i∈J c s,∑U∈R.powersetCard i with jU G U,C c a G K (s-1) (R\U))/de a (K+1) s
variable {a:Z}
lemma dp(ha:0<a)(K s:Nat):0<de a (K+1) s:=by unfold de;split<;>positivity
lemma cp(ha:0<a)(c:Nat)(G:Gr n)(K s:Nat)(R:aG n):0<=C c a G K s R:=by
 induction K generalizing s R with
 | zero=>simp only[C];split<;>norm_num
 | succ K ih=>rw[C];exact N8 (sn λ_ _=>sn λ_ _=>ih ..) (dp ha ..).le
def F(c:Nat)(q z:Z):=∑i∈Icc 1 c,wt z i*ff c q i
lemma Fp(hc:1<=c)(hz:0<z)(q:Z):0<F c q z:=mh (λ_ _=>lQ (wt_pos hz _) (fp ..)) ⟨c,im ⟨hc,lR⟩⟩
def B(z f:Z)(K M:Nat):=(M.factorial:Z)*f^K/(K.factorial*z^M)
lemma bp{f:Z}(hz:0<z)(hf:0<f)(K M:Nat):0<B z f K M:=by unfold B;positivity
lemma rb{f:Z}(hz:0<z)(hf:0<f)(i K M:Nat):(M.choose i:Z)*(cx i*B z f K (M-i))<=B z f (K+1) M*(K+1:Z)*wt z i/f:=by
 rcases le_or_gt i M with h|h
 ·let v:=bZ (Nat.cast (R:=Z)) (Nat.choose_mul_factorial_mul_factorial h)
  rw[ku,ku] at v;let e:z^M=z^i*z^(M-i):=by rw[<-cr,kN h]
  unfold B cx wt;rw[nf,ku,dI,kj,iK,<-v,e];apply gN;field_simp
 rw[iW h,gE,eL];have:=bp hz hf (K+1) M;have:=wt_pos hz i;positivity
lemma cb(hc:1<=c)(e:c+1=b)(ha:0<a)(hz:0<z)(hq:0<=q)(w:stb R S)(u:s=0∨K*wt z b<=a*F c q z):(∑G∈S,Y c q G*C c a G K s R)<=pt c q S*B z (F c q z) K #R:=by
 let hf:=Fp hc hz q
 induction K generalizing s R S with
 | zero=>
  by_cases p:R=∅
  ·simp[C,p,pt,B]
  simp only[C,bA p,ei,sum_const_zero];exact ak (pp ..) (bp hz hf ..).le
 | succ K ih=>
  let L:=B z (F c q z) (K+1) #R;let gL:0<L:=bp hz hf ..;let y:s-1=0∨K*wt z b<=a*F c q z:=by have:=wt_pos hz b;push_cast at u;grind
  let p:=pp S c q;simp only[C,<-hJ,<-lS,mS];rw[fE,bW (dp ha K s)];refine aM (b:=∑i∈J c s,pt c q S*L*(K+1:Z)/F c q z*(wt z i*ff c q i)) ?_ ?_
  ·apply aE
   intro i hi;simp only[bv];rw[fE];refine aM (b:=∑_∈R.powersetCard i,pt c q S*ff c q i*(cx i*B z (F c q z) K (#R-i))) (aE λU hu=>?_) ?_
   ·obtain⟨v,r⟩:=mc hu
    rw[<-bv];refine(ih (L0 w) y).trans ((O (fL (c:=c) hq w v) (bp hz hf ..).le).trans ?_);rw[dV v,r];exact gN (by ring)
   rw[sc,aD,aP];let r:=o (rb hz hf i K #R) (ak p (fp c q i).le);unfold L;simp only[es] at r ⊢;linarith[r]
  rw[<-mS];unfold J de;split
  next r=>change _*F c q z<=pt c q S*L*_;rw[bI _ hf.ne',dI,kj]
  next r=>
   rw[sum_singleton,ff,bA (by omega),mo,e,du,bW hf]
   let j:=u.resolve_left r;push_cast at j;change _<=pt c q S*L*a*_;linarith[o j (ak p gL.le)]
end
variable {a:Z}
def df(j:Nat):Z:=if j=0 then 0 else if j=1 then 0.82 else if j=2 then 1.47 else
 if j=3 then 2.16 else if j=4 then 2.93 else if j=5 then 3.84 else j
lemma dw(j:Nat):0<=df (j+1)∧df (j+1)<=(df j+3/2-j)*(0.28*2^(j+1)):=by
 by_cases h:j<=5
 ·interval_cases j<;>norm_num[df]
 let m:(j:Z)+1<=0.42*2^(j+1):=by
  have y:6<=j:=by omega
  clear h
  induction j,y using Nat.le_induction with
  | base=>norm_num
  | succ j hj ih=>rw[iK,nB];linarith[NN (α:=Z) j]
 let a(i:Nat)(hi:5 < i):df i=i:=by unfold df;split_ifs<;>grind
 rw[a _ (by omega),a _ (by omega),nB]
 constructor<;>linarith
lemma sa(h:nK n M K c):Saddle M K c (zeta M K c):=saddleExists h.big h.low h.high
lemma c1(h:nK n M K c):1<=c:=by exact_mod_cast (by linarith[h.big]:(1:Z)<=c)
lemma tr(h:nK n M K c)(m:(M:Z)/K<c-3/2):wt (zeta M K c) (c+1)<=0.056*Hpoly c (zeta M K c):=by
 let z:=zeta M K c;let w:=ds c z;let hc:10000<=(c:Z):=by linarith[h.far,h.large]
 let cn:4<=c:=by exact_mod_cast (by linarith:(4:Z)<=c)
 let co:=c1 h;obtain⟨hz,r⟩:=sa h;let wp:=pP co hz;let u:=z/((c+1:Z)*2^c);let eq(i:Nat)(hi:i<=c):(c+1:Z)*(u*2^(c-i))*w i=(i+1:Z)*w (i+1):=by
  let t:-d (i+1)=-d i-i:=by unfold d;rw[cG,cG,nB];ring
  unfold u w ds wt;rw[nf,ku,nB,t,rpow_sub (by norm_num:(0:Z)<2),fH,iK,show(2:Z)^c=2^(c-i)*2^i by rw[<-cr,nsA hi]]
  field_simp
 let a:u<=0.28:=by
  by_contra! hu;let f:=λi:Nat=>df (c-(i-1))*w (i-1);let step(i:Nat)(hi:i∈Icc 1 c):((c:Z)-i-3/2)*w i<=f (i+1)-f i:=by
   obtain⟨p,y⟩:=mi hi;let j:=c-i;let t:c-(i-1)=j+1:=by omega
   let a:0<w (i-1):=wp _;let v:(0.28:Z)*2^(j+1)*w (i-1)<=w i:=by
    let d:=eq (i-1) (by omega);rw[nsA p,gX p,kj,t] at d
    apply gs _ (by bound:0<(c:Z)+1)
    let p:0<w i:=wp _;linarith[O (Cl y) p.le,O hu.le (show 0<=((c:Z)+1)*2^(j+1)*w (i-1) by positivity)]
   obtain⟨d,b⟩:=dw j;unfold f;rw[kA,t,<-gX y];change ((j:Z)-_)*_<=df j*_ - _;linarith[o v (nonneg_of_mul_nonneg_left (d.trans b) (by bound)),O b a.le]
  let g:=aE step;let ii:Icc 1 c=Ico 1 (c+1):=by ext;simp
  rw[ii,sum_Ico_sub f (by omega),<-ii] at g;let t:f (c+1)=0:=by simp[f,df]
  let d:0<=f 1:=ak (by unfold df;split_ifs<;>norm_num) (wp _).le
  let b:(∑i∈Icc 1 c,w i)=1:=probSum co hz;simp only[nI,bC,<-mS,b] at g;change (∑i∈Icc 1 c,(i:Z)*w i)=_ at r;linarith
 let l(i j:Nat)(s:i+j=c)(y:j<=3):0.999*w (i+1)<=0.28*2^j*w i:=by
  let v:=eq i (by omega);rw[show c-i=j by omega] at v
  apply gs _ (by bound:0<(c:Z)+1);let m:=O a (show 0<=2^j*w i from ak (by bound) (wp _).le)
  let p:0<w (i+1):=wp _;let f:(c:Z)<=i+3:=by norm_cast;omega
  linarith[o m (NN c),O f p.le,O hc p.le]
 apply(bW (Hpos co hz)).mp;obtain⟨j,rfl⟩:=Nat.exists_eq_add_of_le' cn;let a:0<=∑i∈Icc 1 j,w i:=sn λi _=>(wp _).le;let e:(∑i∈Icc 1 (j+4),w i)=1:=probSum co hz;change w (j+4+1)<=_;iterate 4 rw[sum_Icc_succ_top (by omega)] at e
 linarith[l (j+4) 0 rfl (by decide),l (j+3) 1 rfl (by decide),l (j+2) 2 rfl (by decide),l (j+1) 3 rfl (by decide)]
lemma cL(G:Gr n)(ha:0<a){r:Z}(T:Mo n)(i:gB G T)(f:∀U∈T,U⊆R∧#U∈J c s∧r<=C c a G K (s-1) (R\U)):(#T:Z)*r<=C c a G (K+1) s R*de a (K+1) s:=by
 rw[C,bI _ (dp ha ..).ne',<-aD,<-sc];rw[<-hH (g:=λU:aG n=>#U) (λU h=>(f U h).2.1)];refine aE λj _=>aM ?_ (ao (s:=T.filter (λU=>#U=j)) ?_ (λ_ _ _=>cp ha ..))
 ·exact aE λU h=>(f U (mf h).1).2.2
 intro U h;obtain⟨v,e⟩:=mf h;exact fm ⟨cm ⟨(f U v).1,e⟩,i U v⟩
lemma ur(d:ev P)(a:U∈P):fz (P.erase U)=fz P\U:=by ext v;simp only[fz,bN,id_eq,eW,ag];let l V (y:V∈P)(h:V≠U)(p:v∈V):=dl (d y a h) p;grind
lemma cN(ha:0<a)(m:Q∈kJ R K c)(i:gB G Q):1<=C c a G K 0 R:=by
 induction K generalizing R Q with
 | zero=>obtain⟨_,_,l,u,_⟩:=mf m;rw[gx.mp u] at l;simp[C,<-l,fz]
 | succ K ih=>
  obtain⟨_,d,l,u,f⟩:=mf m;apply eG _ (dp ha K 0);refine aM ?_ (cL G ha (r:=1) Q i ?_)
  ·simp[de,u]
  intro U h;refine⟨l ▸ λv hv=>bm ⟨U,h,hv⟩,by simpa[J] using f U h,ih (Q:=Q.erase U) (fm ⟨hR _,λ_ a _ b=>d (me a) (me b),?_,?_,λV a=>f V (me a)⟩) (λV a=>i V (me a))⟩
  ·rw[ur d h,l]
  rw[eB h,u,kA]
set_option maxHeartbeats 6000000 in
lemma mr(ha:0<a)(d:ev P)(i:gB G P)(p:#P<=k)(m:Q∈kJ (cC P) (k-#P) c)(v:gB G Q)
 {T:Mo n} (t:T⊆P)(f:∀U∈T,#U=c+1)(r:s=0∨a<=((#T+1-s:Nat):Z))(A:Finset (Mo n))(b:∀B∈T.powersetCard s,P\B∈A):1<=∑B∈A,C c a G (k-#B) s (cC B):=by
 let g:=λB:Mo n=>P\B;let ex(s:Nat)(B:Mo n)(h:B⊆T)(q:#B=s):(s.factorial:Z)/a^s<=C c a G (k-#(g B)) s (cC (g B)):=by
  induction s generalizing B with
  | zero=>simpa[g,gx.mp q] using cN ha m v
  | succ s ih=>
   let z:=h.trans t;let c0:=aC z;let u:k-#(g B)=k-#P+s+1:=by unfold g;rw[dV z];omega
   rw[u];apply eG _ (dp ha (k-#P+s) (s+1));refine aM ?_ (cL G ha (r:=s.factorial/a^s) B (λU j=>i U (z j)) ?_)
   ·rw[q,nf,ku,iK,de,bA (by omega)];field_simp;rfl
   intro U j;refine⟨?_,by simp[J,f U (h j)],?_⟩
   ·intro x y;refine dm ⟨hR _,?_⟩;intro e;obtain⟨V,w,l⟩:=Q8 e
    exact dl (d (z j) (md w).1 (by rintro rfl;exact(md w).2 j)) y l
   let a:=ih (B.erase U) ((fV ..).trans h) (by rw[eB j,q,kA])
   let l:cC (g (B.erase U))=cC (g B)\U:=by
    have expose : g (B.erase U) = insert U (g B) := by
     ext piece
     by_cases same : piece = U
     · subst piece
       simp [g,z j]
     simp [g,same]
    rw [expose]
    ext vertex
    simp [leftV,unionV,Finset.biUnion_insert,not_or] <;> tauto
   rw[l,show k-#(g (B.erase U))=k-#P+s by unfold g;rw[dV ((fV ..).trans z),eB j];omega] at a
   rwa[kA]
 let y:1<=∑_∈T.powersetCard s,(s.factorial:Z)/a^s:=by
  rw[sc,aD,aP,<-hJ,dC (by bound),N2];rcases r with r|r
  ·simp[r]
  refine(kI ha.le r s).trans ?_;let e:=jW #T s;rw[Nat.descFactorial_eq_factorial_mul_choose,cY] at e;exact_mod_cast e
 let e:(T.powersetCard s).image g⊆A:=image_subset_iff.mpr b;refine y.trans (aM ?_ (ao e (λ_ _ _=>cp ha ..)));rw[gV]
 ·exact aE λB h=>ex s B (mc h).1 (mc h).2
 intro B h D w eq;let j:=bZ g eq;unfold g at j
 rwa[kE ((mc h).1.trans t),kE ((mc w).1.trans t)] at j
set_option maxHeartbeats 6000000 in
lemma fl(hc:1<=c)(hz:0<z)(hq:0<=q):log (F c q z)-log (Hpoly c z)<=-q*ds c z c+q^2/2+cx c:=by
 let hp:=Hpos hc hz;let h:=cX (kL (Fp hc hz q) hp);rw[ko (Fp hc hz q).ne' hp.ne'] at h;let e:F c q z=Hpoly c z+wt z c*(E (-q)+cx c-1):=by
  unfold F Hpoly;rw[<-sub_eq_iff_eq_add',<-bC,iO c (im ⟨hc,lR⟩)]
  ·rw[ff,aZ rfl];ring
  exact λi _ hi=>by simp[ff,hi]
 refine h.trans ?_;rw[e,mG,div_self hp.ne',O3];change 1+ds c z c*_-1<=_;let d:=(pP hc hz c).le;let a:=probMax hz (im ⟨hc,lR⟩);linarith[o (en hq) d,O a (bH q),O a (cE c).le]
set_option maxHeartbeats 6000000 in
lemma tpP(h:nK n M K c)(kn:K<=n):0<tc M K c∧tc M K c<=n:=by
 let co:=c1 h;let hz:=(sa h).1;let p:=pP co hz c;unfold tc;exact⟨lQ h.kp p,by nlinarith[h.kp,probMax hz (im ⟨co,lR⟩),Cl (α:=Z) kn]⟩
set_option maxHeartbeats 6000000 in
lemma L1(h:bs n b x)(e:c+1=b)(g:nK n M K c)(kn:K<=n)(hq:0<=q)(l:q*nu n c<=n):let z:=zeta M K c
 log (B z (F c q z) K M)<=S M K c-q*tc M K c+6+log n:=by
 subst b;intro z;let hc:=c1 g;let hz:0<z:=(sa g).1;let p:=Fp hc hz q;let f:=fl hc hz hq;let u:=(facLog (P6 g.mp)).2;let v:=(facLog (P6 g.kp)).1;let np:=pn h;let t:=h.small.2.2.2;let i:K*q^2<=4:=by
  have va:=vp h
  rw [kA] at va
  let d:(n:Z)*q<=2*N n^498:=by apply eG _ va;rw[aT];let a:=(lg h).2.2;rw[kA] at a;linarith[o l np.le]
  refine(O (Cl kn) (bH q)).trans ?_;apply gs _ np;let y:=fT (show 1<=N n by linarith) (by decide:996<=1000)
  rw[(lg h).2.1] at y;linarith[y,kI (ak np.le hq) d 2]
 let m:=o f g.kp.le;simp (disch:=positivity) only[B,ko,fj,hL];unfold S tc;unfold z at*;linarith[gL g.mp g.ml,ch h,O (show(K:Z)<=n from Cl kn) (cE c).le]
def pc(k:Nat):=0.054*(k:Z)
def rt(n b k j:Nat)(x:Z):=if x<=996/1000 then tc (n-b*j) (k-j) (b-1)/nu n (b-1) else 0
def ok(b k j s:Nat)(x:Z)(P:Mo n):=let z:=zeta #(cC P) (k-j) (b-1)
 nK n #(cC P) (k-j) (b-1)∧#P=j∧(x<=996/1000->#(cC P)=n-b*j)∧(s=0∨((k-j:Nat):Z)*wt z b<=pc k*F (b-1) (rt n b k j x) z)
def lw(b k:Nat)(x:Z)(G:Gr n):=score b x k (dW b G)< -th n x
def mx(b k j s:Nat)(x:Z)(G:Gr n):=(if x<=996/1000 then mT (dW b G) j else jR b (dW b G) (iy (x-1))).filter
  λP=>lw b k x G∧ok b k j s x P
def iP(b k j s:Nat)(x:Z)(P:Mo n):=univ.filter λG:Gr n=>P∈mx b k j s x G
lemma pz(b k:Nat)(x:Z)(H:Mo n):0<ZZ b k H (iy (x-1)):=by
 apply mh (λ_ _=>iB _);let p:0<=iy (x-1):=by unfold iy;positivity
 exact⟨∅,fm ⟨pm (kq _),by simp[ev],by simpa[fz] using ak p (NN n)⟩⟩
lemma KD{D:Gr n}(l:G<=D)(p:lw b k x G):lw b k x D:=by
 let s:=family_mono l b;refine lt_of_le_of_lt ?_ p;unfold score;split
 ·exact sparseMono b k s
 refine gL (pz ..) (ao ?_ (λ_ _ _=>eP));simp only[jR,nF,jB,gw,bF,ac] at*;grind
lemma w5:stb (cC P) (iP b k j s x P):=by
 intro G h B v;let D:=addBack (G,B);let y:G<=D:=off_le (by simp[D,oa])
 have t(U:aG n)(a:U∈P)(V:aG n)(l:V⊆U)(f:V∈dW b G):V∈dW b D:=by
  obtain⟨g,j,i⟩:=mf f;refine fm ⟨g,j,(sub V).mpr ?_⟩;unfold D;rw[oa];let r:V∩cC P=∅:=by ext;simp[cC,fz];grind
  exact λ_ w=>dm ⟨(sub V).mp i w,λu=>dl (er (by simp[r])) w (v u)⟩
 obtain⟨g,l,i⟩:=mf (mf h).2;refine fm ⟨hR _,fm ⟨?_,KD y l,i⟩⟩;split_ifs at g ⊢<;>simp only[mT,jR,ac,gw,nF,jB,bF,ah] at*<;>grind
def bl(b k j:Nat)(x:Z)(P:Mo n):=if x<=996/1000 then Dscore n (n-b*j) (k-j) (b-1) else logWt b k P
lemma pay(G:Gr n):(∑P∈mx b k j s x G,E (bl b k j x P))<=E (-th n x):=by
 rcases (mx b k j s x G).eq_empty_or_nonempty with r|⟨P,p⟩
 ·simp[r,eP]
 obtain⟨t,u,_⟩:=mf p;unfold lw score at u;refine aM (ao (aJ _ _) (λ_ _ _=>eP)) ?_;by_cases e:x<=996/1000
 ·rw[aZ e] at t u
  let H:=dW b G;let a:j∈maxSet H:=by obtain⟨g,f,_⟩:=mf t;exact fm ⟨S4 (by unfold H;have:=aC (mp g);omega),P,t⟩
  let m:(0:Z)< #(mT H j):=P7 (P9 ⟨P,t⟩);simp only[bl,aZ e,sc,aD];simpa[lB,exp_log m,cY] using ee.mpr ((valUpper (J:=H) (i:=j) a lR b k).trans u.le)
 rw[bA e] at u;let y:=ee.mpr u.le;rw[exp_log (pz ..)] at y;simp only[bl,bA e];exact y
lemma cq(p:ok b k j s x P)(h:bs n b x)(w:Win n k):let q:=rt n b k j x
 0<=q∧q*nu n (b-1)<=n∧q*nu n (b-1)*N n^250<=n*th n x∧S #(cC P) (k-j) (b-1)-q*tc #(cC P) (k-j) (b-1)+q^2*nu n (b-1)/2=bl b k j x P:=by
 intro q;let v:=vp h;unfold q rt bl th;split
 next e=>
  let a:=tpP p.1 ((cJ k j).trans w.2.1);rw[<-p.2.2.1 e,bI _ v.ne'];refine⟨(kL a.1 v).le,a.2,?_,?_⟩
  ·rw[cW];norm_num[thinT];exact O a.2 (by unfold bE;positivity)
  unfold Dscore tc;field_simp;ring
 simp[logWt,p.2.1];unfold bigT bE;positivity
def cT(b k s:Nat)(G:Gr n)(P:Mo n):=C (b-1) (pc k) G (k-#P) s (cC P)
lemma aw(w:Win n k):AtWindow n k:=⟨k,lR,mQ _,w⟩
lemma pk(w:Win n k):0<pc k:=by
 let p:0<k:=by have:=w.1;omega
 unfold pc;positivity
lemma bP(h:bs n b x)(w:Win n k)(P:Mo n):let q:=rt n b k j x;let T:=iP b k j s x P
 (∑G∈T,Y (b-1) q G*cT b k s G P)<=∑G∈T,Y (b-1) q G*(E (6+log n-q^2*nu n (b-1)/2)*E (bl b k j x P)):=by
 intro q T;rcases T.eq_empty_or_nonempty with r|⟨G,g⟩
 ·simp[r]
 let p:=(mf (mf g).2).2.2;obtain⟨a,l,_,d⟩:=cq p h w;let e:=eb h;let v:=p.1;let z:=(sa v).1;unfold cT;rw[p.2.1,<-sM];refine(cb (c1 v) e (pk w) z a w5 p.2.2.2).trans (o ?_ (pp ..));let hc:=c1 v;rw[<-lB,<-log_le_iff_le_exp (bp z (Fp hc z q) ..)];unfold q;linarith[L1 h e v ((cJ k j).trans w.2.1) a l,d]
def ct(b k j s:Nat)(x:Z)(G:Gr n):=∑P∈mx b k j s x G,cT b k s G P
lemma moN(h:bs n b x)(w:Win n k):let q:=rt n b k j x
 (∑G:Gr n,Y (b-1) q G*ct b k j s x G)<=(∑G:Gr n,Y (b-1) q G)*(E (6+log n-q^2*nu n (b-1)/2)*E (-th n x)):=by
 intro q;let a:=aE (s:=univ) λP _=>bP (j:=j) (s:=s) h w P;simp only[iP,bv] at a
 conv_rhs at a=>rw[fE]
 rw[fE] at a;simp[<-mS] at a;rw[sM];exact a.trans (aE λG _=>o (o (pay G) eP) eP)
def rk(b k j s:Nat)(x:Z)(G:Gr n):=sf (b-1) G∧1<=ct b k j s x G
set_option maxRecDepth 24576 in
lemma bu(h:bs n b x):6+log n+N n^100+4*log (n+1:Z)<=3*th n x/4:=by
 let a:=h.small.2.2.2;let i:=fT (show 1<=N n by linarith) (by decide:1<=100)
 rw[jO] at i;let y:1000*N n^100<=th n x:=by
  refine aM (b:=N n^101) ?_ ?_
  ·rw[pow_succ' (N n) 100];exact O a (by bound)
  rw[cW,th];split<;>apply jv (by linarith[(bw h).1])<;>norm_num
 let l:=pn h;let t:=gL (by positivity) (show(n:Z)+1<=2*n by linarith[(bw h).1])
 rw[fj (by norm_num) l.ne'] at t;linarith[h.small.2.2.1,hI]
set_option maxRecDepth 24576 in
lemma JQ(h:bs n b x)(w:Win n k):pr n (rk b k j s x)<=E (-4*log (n+1:Z)):=by
 let q:=rt n b k j x;let v:=nu n (b-1);let t:=th n x;let R:=univ.filter (rk (n:=n) b k j s x);rcases R.eq_empty_or_nonempty with e|⟨G,g⟩
 ·change (#R:Z)/_<=_;simp[e,eP]
 let l:=(mf g).2.2;obtain⟨P,p⟩:(mx b k j s x G).Nonempty:=by
  by_contra! a;simp[ct,a] at l;linarith
 obtain⟨y,r,u,_⟩:=cq (mf p).2.2 h w;let qp:0<=q:=y;let e:(∑G∈R,E (-t/4))<=∑G:Gr n,Y (b-1) q G*ct b k j s x G:=by
  refine aM ?_ (ao (bT R) (λG _ _=>ak eP (sn λ_ _=>cp (pk w) ..)));apply aE;intro D g;obtain⟨a,c⟩:=(mf g).2;refine aM ?_ (gy eP c);apply ee.mpr;apply gs _ (pn h);unfold sf at a;unfold t q at*;linarith[o a qp]
 rw[sc,aD] at e;let a:=moM h (eb h) qp;let c:=(e.trans (moN h w)).trans (O a (by bound))
 rw[aT,<-lB,<-lB] at c;let u:(q*v)^2*N n^100/(n:Z)^2<=N n^100:=by rw[bW (sq_pos_of_pos (pn h)),cY (N n^100)];gcongr;exact ak qp (vp h).le
 change (#R:Z)/_<=_;rw[bW (by positivity),cY];apply eG _ (iB (-t/4));rw[aT,<-lB]
 refine c.trans (o (ee.mpr ?_) (NN _));unfold q v t at*;linarith[bu h]
def kp(k:Nat):=55*k/1000
lemma ca(h:bs n b x)(w:Win n k):pc k+N n^530<=kp k∧ ((b:Z)+1)*kp k<=iy (x-1)*n∧ ((n:Z)+1)<=((b:Z)-5/2)*k+5/2*kp k:=by
 obtain⟨m,d,r⟩:=windowScale h (aw w);let a:(1000:Z)*kp k<=55*k:=by norm_cast;unfold kp;omega
 let y:55*(k:Z)<=1000*kp k+1000:=by norm_cast;unfold kp;omega
 let np:=pn h;let v:=(lg h).1;let tp:1<=N n:=by linarith
 let j:2000*N n^530<=k:=by
  apply gs _ (by linarith:0<N n)
  refine aM ?_ (r.trans (O (by linarith[h.gap.1,h.small.2.1]:g n+1/100<=N n) (NN _)))
  rw[<- (lg h).2.1];linarith[fT tp (by decide:532<=1000),O (show 2000<=N n by linarith) (show 0<=N n^531 by positivity)]
 let kt:=fW (n:=530) tp;let l:0.054*(k:Z)+N n^530<=kp k:=by linarith
 refine⟨l,?_,?_⟩
 ·let p:0.056<=iy (x-1):=by unfold iy;split_ifs<;>norm_num
  let z:0.055*((b:Z)+1)<=0.056*(g n-1/100):=by linarith[h.gap.2,h.bL.1,(dN h.big).1]
  linarith[o a (show 0<=(b:Z)+1 by positivity),O z (NN k),O p np.le]
 linarith[O h.gap.1 (NN k),NN (α:=Z) k]
lemma uc(d:ev P):#(fz P)=∑U∈P,#U:=iC (show(P:Set (aG n)).PairwiseDisjoint id from d)
lemma lc(P:Mo n):#(cC P)=n-#(fz P):=by rw[cC,dV (bT _),bB]
set_option maxRecDepth 24576 in
lemma vd(h:bs n b x)(w:Win n k)(p:Limited b x G)(hx:¬x<=996/1000)(l:lw b k x G)(u:P⊆nF b (dW b G))(d:ev P)(m:#P=j)(i:j<=kp k)(r:s=0∨j=kp k):P∈mx b k j s x G:=by
 let e:=eb h;let f:∀U∈P,b<= #U∧#U<=b+1:=by simp only[jB,nF,dW,bF,ac] at u;grind
 let cl:#P*b<= #(fz P):=by rw[uc d];simpa using aE λU h=>(f U h).1
 let cu:#(fz P)<= #P*(b+1):=by rw[uc d];simpa using aE λU h=>(f U h).2
 obtain⟨y,t,z⟩:=ca h w;let U:P∈jR b (dW b G) (iy (x-1)):=by refine fm ⟨pm u,d,aM (Cl cu) ?_⟩;rw[m,cY];push_cast;exact(o (Cl i) (by bound)).trans t
 let g:=afterDense h (aw w) (extraBound h p) rfl U;rw[m] at g;let st:=stats h.big g;rw[mx,bA hx];refine fm ⟨U,l,st,m,λu=>(hx u).elim,?_⟩;rcases r with r|r
 ·exact Or.inl r
 right
 let kn:j<=k:=by have:=g.2.2.1;omega
 let y':pc k<=j:=by rw[r];linarith[bH (N n^265)]
 let m':(#(cC P):Z)/↑(k-j:Nat)<((b-1:Nat):Z)-3/2:=by
  let c:#(cC P)+j*b<=n:=by
   let q:=gA (fz P);rw[kW] at q;rw[lc];rw[m] at cl;omega
  rw[div_lt_iff₀ st.kp,gX kn,gX (by omega:1<=b),kj];rw[<-r] at z;let v:=Cl (α:=Z) c;push_cast at v;linarith
 let z:=zeta #(cC P) (k-j) (b-1);let hz:0<z:=(sa st).1;let t':=tr st m';rw[e] at t';rw[rt,bA hx];let ge:Hpoly (b-1) z<=F (b-1) 0 z:=by
  refine aE λi hi=>gy (wt_pos hz i).le ?_;unfold ff;split<;>simp[(cE (b-1)).le]
 refine(o t' st.kp.le).trans (aM ?_ (o ge (pk w).le));rw[<-aT];apply O _ (Hpos (c1 st) hz).le;rw[gX kn];unfold pc at*;linarith[NN (α:=Z) k]
lemma get(h:bs n b x)(w:Win n k)(p:Limited b x G)(t:Tame b x (dW b G))(l:lw b k x G)(a:Finish b k G):∃j≤n,∃s≤n,1<=ct b k j s x G:=by
 obtain⟨P,u,d,f,Q,m,v⟩:=a;let e:=eb h;let i:gB G P:=λU y=>availProper (bh h) (show G∈dE b (dW b G) from fm ⟨hR _,rfl⟩) U (u y);let g:=f.trans w.2.1;let H:=dW b G;by_cases hx:x<=996/1000
 ·let sub:P⊆H:=by
   let z:=p.2.2;rw[aZ hx] at z;intro U a;rcases mu (u a) with y|y
   ·exact y
   let r:U∈dW (b+1) G:=fm ⟨hR _,(mf y).2.1,i U a⟩;simp[z] at r
  let r:#(cC P)=n-b*#P:=by let q:∀U∈P,#U=b:=λU y=>(mf (sub y)).2.1;rw[lc,uc d];simp[aX rfl q,cY]
  let y:P∈mx b k #P 0 x G:=by
   rw[mx,aZ hx];rw[Tame,aZ hx] at t;let j:=afterMore h hx (aw w) t ((aC sub).trans (mQ _));rw[<-r] at j;exact fm ⟨fm ⟨pm sub,rfl,d⟩,l,stats h.big j,rfl,λ_=>r,Or.inl rfl⟩
  exact⟨#P,g,0,by omega,(cN (pk w) m v).trans (gD (f:=cT b k 0 G) (λ_ _=>cp (pk w) ..) y)⟩
 let T:=P∩H;let s:=#P-kp k;let j:=#P-s;let a:(#(P\H):Z)<=N n^530:=by
  norm_num[cW];exact(Cl (aC (dk u (Subset.refl H)))).trans
   (extraBound h p)
 let t0:#(P\H)+#T= #P:=bO P H;let r:s=0∨pc k<=((#T+1-s:Nat):Z):=by
  by_cases t:s=0
  ·exact .inl t
  right
  let v:=Cl (α:=Z) (show kp k<=#(P\H)+(#T+1-s) by omega);push_cast at v;linarith[(ca h w).1]
 refine⟨j,by omega,s,by omega,mr (c:=b-1) (pk w) d i f m v (show T⊆P from aN) (λU a=>by rw[e];exact(mf (Q2 a).2).2.1)
  r (mx b k j s x G) ?_⟩
 intro B p';obtain⟨a,b⟩:=mc p';exact vd h w p hx l (aO.trans u) (λ_ a _ b=>d
   (md a).1 (md b).1) (by rw[dV (a.trans aN),b]) (by omega) (by omega)
lemma aS:Scarce:=by
 filter_upwards with n
 intro b x h;let I:=range (n+1);let T:=(I×ˢI×ˢI).filter λi=>Win n i.1;let f:=λi:Nat×Nat×Nat=>rk (n:=n) b i.1 i.2.1 i.2.2 x;let z:=E (-4*log (n+1:Z));refine aM (prMono ?_) ((unionPr _ (λG=>∃i∈T,f i G)).trans ((N1 (high h) ((coverPr T _ f (λ_ a=>a)).trans ((aE (g:=λ_=>z) (λi hi=>JQ h (mf hi).2)).trans ?_))).trans (by norm_num:(1:Z)/1000+1/100<=1/50)))
 ·rintro G ⟨p,t,k,w,l,a⟩
  by_cases e:sf (b-1) G
  ·obtain⟨j,u,s,r,d⟩:=get h w p t l a
   exact Or.inr ⟨(k,j,s),by simp[T,I,w,w.2.1,u,r],e,d⟩
  exact Or.inl e
 rw[sc,aD];refine(O (Cl (aC (aJ _ _))) eP).trans ?_;simp only[I,iT,card_range,ku,nB];rw[jP,nh,show(4:Z)=↑(4:Nat) by norm_num,exp_nat_mul,exp_log (by bound)]
 field_simp;linarith[(dN h.big).2.2.2.1,h.big]
end
end Sc
lemma Scarce_holds:Scarce:=Sc.aS
end OMA.S_erdos_1156
namespace OMA.S_erdos_1156.DX
open Filter Classical Real Finset
noncomputable section
open Fintype renaming equivFin->jf
open P1156NamesRegular (Kf Kl Kp Kv Ld K Et Pq Pr Pt PA PB PC PD PE PG PJ X F Ja)
open Finset renaming filter_eq_empty_iff->Gc,prod_le_prod₀->Gn,prod_one_add->Gp,prod_singleton->Gs,sum_fiberwise->Hl,univ_inter->Sh,sum_le_sum->Q,mul_sum->So,sum_nonneg->St,sum_const->Su,sum_mul->Sx,prod_nonneg->SN,univ->o,prod_insert->Xr,prod_mul_distrib->Xt
open Real renaming exp_log->Lk,one_le_rpow->Ll,exp_nat_mul->Lp,log->m,exp->Lr,exp_le_exp->Dd
open OMA.S_erdos_1156 renaming L->Le2,famSub->Lu,absent->Lz,logWt->Mc,Graph->E,Block->I,Fam->N,family->u,castNN->Du,inside->y,pairs->T,addBack->Dy,off_addBack->Dz,off_le->DB,goodPack->DG,layer->DH,coverPr->DK,prMono->DM,unionPr->DN,powN->O,fair->Y,free->J,mulR->C,off->Jr,pwr->Jk
alias L:=mulL
alias⟨Z,DZ⟩:=ac
alias⟨Fa,Fb⟩:=ag
alias⟨Fc,Fd⟩:=ah
alias⟨Fe,Ff⟩:=Ld
alias⟨Fg,Fh⟩:=mem_inter
alias⟨Fi,Fj⟩:=bF
alias⟨Fk,Fl⟩:=gw
alias⟨Fm,Fn⟩:=bN
alias⟨Fo,Fp⟩:=eW
alias⟨Fq,Fr⟩:=Finset.disjoint_left
alias⟨Fs,Ft⟩:=eg
alias⟨Fu,Fv⟩:=mem_product
section
variable{n:X}(b k l j r i g':X)(x p:F)(H U':N n)(f:I n->F)(D' T':N n)(m':I n->F)(B':I n->N n->Prop)(G:E n)(P:N n)(v:Fin n)(s':F)(e U V W:I n)(R S:N n)(z:F)(bQ:N n->Prop)
def Qa(n b:X)(p:F):=jR b (gU n b) p
def a:=if P∈jR b H p then Lr (Mc b k P)/ZZ b k H p else 0
def A:=a b k p (u b G)
def sg:F:=1-2*(if e∈Jr G then 1 else 0)
def df:=∑e∈T (cC P),sg G e
def Qe(n:X)(z:F):=min (n:F) (max 0 z)
def t:=if e∈T (cC P) then Qe n (df G P) else 0
def Qg:=∑P,A b k p G P*(sg G e*t G P e)
def Qh:=∑P,A b k p G P*(if e∈y P then (n:F) else 0)
def Qm:=-(∑e∈T (cC P),ny b H e)
def Qn(n:X)(z:F):=z*Qe n z
def Qq:=av (dE b H) (λ G=>Qn n (df G P))
def Qv:=fz (P.filter λ V=>¬Disjoint W V)
def nb:=W.filter λ w=>({v,w}:I n)∈y P
def QD:=(gU n (l+j)).filter λ U=>#(U∩V)=l∧∀W∈P,W≠V->1000*#(U∩W)<=499*b+5*l
def w(P:N n)(V U:I n):=Y (J P U)*8^#(U∩(fz P\V))
def QH:=68*b<=100*#(U\cC P)∧∀V∈P,¬U⊆V
def QQ:=num H (QH b P)
def QT:=Qq b H P+(n:F)^2*QQ b H P
def QV:=∑P,A b k p G P*QT b (u b G) P
def Wa(n:X):=O n (1/50000)
def Wf:=r<=4∧g'<=2∧151/100-998/1000*r<=z∧-996/1000*g'<=z
def Wi(n b:X):=gU n b∪gU n (b+1)
def Wj:=Wa n*cx #U
def Wk:=(2:F)^d #(V∩U)
def Wv:=U∈Wi n b∧∃e∈T U,(T U\({e}:N n))⊆Jr G∧(#U=b->e∈Jr G)
def M:=(Wi n b).filter λ U=>
 Wv b G U∧∀V:I n,Wv b G V-> U⊆V->V=U
def WD:=∀V∈T',Wv b G V
def WI:=∀U∈M b G,∀V∈M b G,V≠U->#(V∩U)<=3
def WJ:=∃U∈M b G,#U=i∧∃V∈M b G,V≠U∧4<=#(V∩U)∧#(V∩U)+g'<=#V
def WN:=WI b G∧∀U∈M b G,#((M b G).filter (nA U))<=3
def WR:=WI b G∧T'⊆M b G∧i<=#((M b G∩D')\T')
def WU:=if WN b G then ∏V∈D'∩M b G,(1+m' V) else 0
def WX:=(Wi n b).filter λ V=>
 2<=#(V∩U)∧#(V∩U)<#V
def WY:=Wk U V*(O n (48/100)+if 3<=#(V∩U) then O n (96/100) else 0)
def Rf:=(Wi n b).filter λ V=>v∈V
def Rh(n:X)(x:F):=O n (max 0 (x-1)+1/10000)
def Ri(n b:X)(x:F):=Rh n x/((b:F)+1)^2
def vg:=num (y (u b G)) (λ e=>v∈e)<=Rh n x
def ok:=∀U∈gY b H,¬J H U⊆R
def Rn:=∑e∈J H o,if e∈Jr G then f e else 0
def Ro:=∑G∈dE b H,Lr (Rn H f G)
def D:=(∑G∈dE b H with bQ (Jr G),Lr (Rn H f G))/Ro b H f
def Rq:=1/(1+Lr (-z))
def qp:=∏e∈S,Rq (f e)
def RA(P:Prop):F:=if P then 1 else 0
def RH:=jf (I n) V<jf (I n) W
def RI:=B' V R∧∀W∈T',RH W V->¬B' W R
def RQ:=(eF b H).filter λ U=>e∈J H U
def RR:=(J H U).erase e⊆R
def RS:=D b H f (λ R=>e∈R)
def RT:=D b H f (λ R=>∃U∈RQ b H e,RR H e U R)
def RW:=(iA b H).filter λ U=>e∈J H U
def RY:=¬Disjoint (J H V) U'
def RZ:=(gY b H).filter λ V=>V≠U∧RY H (J H U) V∧(e∉J H V∨V∈eF b H∧RH V U)
def Ta:=J H V\J H U
def Tb:=e∉R∧∀V∈RZ b H e U,¬Ta H U V⊆R
def B(n:X):=O n (-48/100)
def Tf(n:X):=O n (-99/100)
def Tg:=∀e∈J H o,|f e|<=Tf n
def Th:=(eF b H).filter λ V=>V≠U∧RY H (J H U) V
def Ti:=(Th b H U).filter λ V=>3<=#(V∩U)
def Tj:=∑V∈iA b H with RY H (J H U) V,Y (Ta H U V)
def Tk:=∑V∈RW b H e,Y (J H V)
def TM:=(gU n b).filter λ V=>e∈T V
def Ya:=(gY b H).filter λ W=>W≠V∧RY H (J H V) W
def Ye:=(RZ b H e U).filter λ V=>
 V∈eF b H∧#(V∩U)<=2
def Yi:=Y (Ta H U V)*(if e∈J H V then 1 else 1/2)
def Yj:=Ta H U V⊆R∧e∉R
def Yq:=∑V∈Ye b H e U,Yi H e U V
def Yr:=∑V∈Th b H U,Y (Ta H U V)*Tj b H V
def Ys:=B n^2+Tj b H U+Yr b H U
def Yx:=∑U∈RQ b H e,Y ((J H U).erase e)*(1-Yq b H e U)
def Yy:=∑U∈RQ b H e,Y (J H U)*Ys b H U
def YG:=∑U∈TM b e with ¬Disjoint (T U) (y H),cx b
def xi:=∑U∈iA b H,Y (J H U)
def Pb:=s'*f e
def Pc:=m (Ro b H (Pb f s'))
def Pd:=∑e∈J H o,(s'*f e*RS b H 0 e+s'^2*(f e)^2/8)
def Pf:=Pc b H f s'-Pd b H f s'
def Pg:=∑e∈J H o,f e*(RS b H (Pb f s') e-RS b H 0 e-Pb f s' e/4)
end
variable{n b k j l i r g':X}{x p z:F}{P H R S:N n}{G:E n}{U e V W e':I n}{v:Fin n}{f:I n->F}
lemma ga{p:Prop}(h:p:=by first|grind|simp only[jB,ag,eW,bF,aR,gM,eg,ac,bN,gw,ah,hR,jF,cD] at*;grind):p:=h
lemma um{p:Prop}(h:p:=by norm_num[Wf]):p:=h
lemma s{p:Prop}(h:p:=by first |positivity|simp only[Wa,Wj,Wk,O,cx,B,Tf,Ro,Rq,Y,Jk,Rh,Ri,pr,DX.w,DX.D,eo];positivity):p:=h
lemma nm{p:Prop}(h:p:=by norm_num):p:=h
lemma om{p:Prop}(h:p:=by lia):p:=h
lemma la{p:Prop}(h:p:=by linarith):p:=h
lemma rg{p:Prop}(h:p:=by ring):p:=h
lemma si{p:Prop}(h:p:=by simp):p:=h
lemma Yb{α:Type}[DecidableEq α]{A B D:Finset α}
 (m:D⊆A∪B){g:α->F} (p:∀i,0<=g i):(∑i∈D,g i)<=(∑i∈A,g i)+∑i∈B,g i:=by
 rw[<-fP];exact K (ao m λ _ _ _=>p _) (bJ (St λ _ _=>p _))
lemma Rv{D:E n}(h:Jr D=Jr G):D=G:=PJ (DB h.symm.subset) (DB h.subset)
lemma fp:0<=Y S:=s
lemma dl:0<=cx b:=(cE b).le
lemma Jc(t:F)(g:0<=t:=by norm_num):m t<=t:=log_le_self g
lemma Jg{x y:F}(h:m x<=m y)(p:0<x:=by positivity)(q:0<y:=by positivity):x<=y:=(fD p q).mp h
lemma Jh:0<=O n x:=s
lemma nn:0<=A b k p G P:=by unfold A a ZZ;split<;>positivity
lemma pm{B:N n}(h:H⊆B):jR b H p⊆jR b B p:=by unfold jR nF;exact ga
lemma Qb(x:2<=b):P∈jR b (u b G) p↔P∈Qa n b p∧gB G P:=by
 constructor
 ·exact λ h=>⟨pm (Lu b G) h,λ U m=>availProper x (DZ ⟨hR _,rfl⟩:G∈dE b (u b G)) U (Fk (Z h).1 m)⟩
 rintro⟨h,a⟩;simp[jR,Qa,nF,gU,u,jB,jU,gB] at*;grind
lemma zp(b k)(a:0<=p)(H:N n):0<ZZ b k H p:=by apply mh (λ _ _=>iB _);refine⟨∅,DZ ⟨Fl (kq _),by simp[ev],?_⟩⟩;simpa[fz] using ak a (Du n)
lemma Qc(b k)(x:0<=p)(G:E n):(∑P,A b k p G P)=1:=by unfold A a;rw[<-bv,eH,Sh,<-lS];exact div_self (zp b k x _).ne'
lemma ai(b k)(a:0<=p)(P:N n):Monotone (λ G:E n=>Lr (Mc b k P)/ZZ b k (u b G) p):=λ _ _ h=>PC (iB _).le (zp _ _ a _) (ao (pm (family_mono h b)) (λ _ _ _=>(iB _).le))
lemma pc(q:P∈Qa n b p)(V)(v:V∈P):#V=b∨#V=b+1:=by simp[Qa,jR,nF,gU,jB] at q;grind
lemma cc(a:2<=b)(q:P∈Qa n b p):#P<=n:=by
  let u:∑V∈P,#V<=n:=by simpa[fz,iC (show(P:Set (I n)).PairwiseDisjoint id from(Z q).2.1)] using gA (fz P)
  refine K (b:=∑_∈P,1) si (K (Q ?_) u);intro V v;have:=pc q V v;lia
lemma db{q:N n}(p:∀V∈q,#V<=b):#(y q)<=#q*b.choose 2:=by refine K ek (K (b:=∑_∈q,b.choose 2) (Q ?_) si);intro V t;rw[T,aP];exact cH _ (p V t)
lemma ds{T:N n}(p:∀V∈T,#V<=b):#(y T)<=#T*b^2:=K (db p) (eI _ (fd ..))
lemma Qf(G:E n)(P e):t (Dy (G,{e})) P e<=t G P e+2:=by
 unfold t;split
 ·let h:df (Dy (G,{e})) P<=df G P+2:=by
   let r:(∑f∈T (cC P),sg (Dy (G,{e})) f)<=∑f∈T (cC P),(sg G f+if f=e then 2 else 0):=by
    apply Q;intro f _;simp[sg,Dz,ag,eg];grind
   rw[aH,sum_ite_eq' _ _ (λ _=>(2:F))] at r;unfold df;split at r<;>linarith
  unfold Qe;grind
 norm_num
lemma Qi(g:2<=b)(x:0<=p)(k)(h:e∈Jr G):Qg b k p (Dy (G,{e})) e+Qg b k p G e<=2+Qh b k p G e:=by
 let B:=Dy (G,{e});let v:e∉Jr B:=by simp[B,Dz]
 let z:(2:F)=∑P,(2*A b k p B P+n*(A b k p B P-A b k p G P)):=by rw[aH,<-So,<-So,bC,Qc _ _ x,Qc _ _ x];ring
 unfold Qg Qh;rw[z,<-aH,<-aH];refine Q λ P _=>?_;norm_num[sg,show e∉Jr (Dy (G,{e})) from v,h];let V:A b k p G P<=A b k p B P+(if e∈y P then A b k p G P else 0):=by
  split
  ·linarith[@nn _ b k p P B]
  next r=>
   rw[hO];by_cases q:P∈jR b (u b G) p
   ·have⟨d',m⟩:=(Qb g).mp q
    let w:P∈jR b (u b B) p:=(Qb g).mpr ⟨d',(gO ..).mpr (by
     change y P⊆Jr B;rw[show Jr B=Jr G\{e} from Dz _];exact λ f hf=>Fb ⟨(gO ..).mp m hf,λ a=>r (Fs a▸hf)⟩)⟩
    simp[A,a,aZ q,aZ w];exact ai b k x P (DB (by unfold B;rw[Dz];exact aO:Jr B⊆Jr G))
   simp[A,a,bA q];exact @nn _ b k p P B
 let j:0<=t G P e∧t G P e<=(n:F):=by unfold t Qe;grind
 let c:=L (Qf G P e) (@nn _ b k p P B);let l:=C V (Kv.mpr j.2);let i:=ak (@nn _ b k p P G) j.1;split_ifs at l ⊢<;>linarith
lemma Qj(w:2<=b)(x:0<=p)(k)(t:e∈T (o:I n)):(∑G,Qg b k p G e)<=∑G:E n,(2+Qh b k p G e):=by
 let s:=o.filter λ G:E n=>e∈Jr G;let r:=o.filter λ G:E n=>e∉Jr G;let bij:(∑G∈s,Qg b k p (Dy (G,{e})) e)=∑G∈r,Qg b k p G e:=by
  refine sum_bij (λ G _=>Dy (G,{e})) ?_ ?_ ?_ (λ _ _=>rfl)
  ·simp[r,Dz]
  ·intro G a D d' q
   let m:=bZ Jr q;rw[Dz,Dz] at m;apply Rv;rw[<-jL (S6 (Z a).2),<-jL (S6 (Z d').2),m]
  intro D u;have⟨G,z⟩:=realize (insert e (Jr D)) (iH t (aJ _ _));let j:Jr G=insert e (Jr D):=z;refine⟨G,by simp[s,j],Rv ?_⟩;rw[Dz,j];have:=(Z u).2;grind
 let y:=Q (s:=s) (λ G g=>Qi w x k (Z g).2);rw[aH,bij,kV] at y;unfold s r at y;rw[gi] at y;refine K y (ao (aJ _ _) ?_);intro G _ _;exact dX Pq (St λ P _=>ak nn (by split<;>positivity))
lemma Qk(m:2<=b)(x:0<=p)(k:X)(G:E n):(∑e∈T (o:I n),(2+Qh b k p G e))<=2*(n:F)^2+n^2*((b:F)+1)^2:=by
 rw[aH,Su,aD];apply PG
 ·rw[T,aP,bB,cY]
  exact L (by exact_mod_cast fd n 2) Pq
 unfold Qh;rw[fE]
 conv_rhs=>rw[<-PD ((n:F)^2*_)];lhs;rw[<-Qc b k x G]
 rw[Sx];refine Q λ P _=>?_;rw[<-So,<-bv,eH,T8 (cR _),Su,aD];by_cases h:P∈jR b (u b G) p
 ·refine L (Et (C (show(#(y P):F)<=n*((b:F)+1)^2 from ?_) (Du n)) rg) nn
  let q:=((Qb m).mp h).1;exact_mod_cast K (ds λ V v=>by have:=pc q V v;lia) (lM _ (cc m q):#(P)*(b+1)^2<=n*(b+1)^2)
 simp[A,a,h]
lemma Qo(n)(z:F):0<=Qn n z∧n*z-(n:F)^2<=Qn n z:=by simp[Qn,Qe,min_def,max_def];split_ifs<;>constructor<;>nlinarith
lemma Qr(w:(dE b H).Nonempty)(P:N n):n*Qm b H P-(n:F)^2<=Qq b H P:=by
 let s:=dE b H;let ps:0<(#s:F):=P7 (P9 w);let u:(∑G∈s,df G P)=Qm b H P*#s:=by
  unfold df Qm;rw[fE,<-jn,Sx];refine aX rfl λ e a=>?_;let v:e∈T (o:I n):=bD (bT _) a;simp only[sg,Jr,Lz,ac,v,jF];rw[bC,<-So,<-L7,Su,aD,ny,mass];change _= -(2*(num s (λ G=>jU G e)/#s)-1)*#s;field_simp;ring
 apply(dC ps).mpr;let j:=Q (s:=s) λ G _=>(Qo n (df G P)).2;rw[bC,<-So,u,Su,aD] at j;exact K (gN rg) j
lemma Qs(b)(f:N n->F)(g:E n->F):(∑G,f (u b G)*av (dE b (u b G)) g)=∑G,f (u b G)*g G:=by
 rw[<-Hl _ (u b),<-Hl (f:=λ G=>f (u b G)*g G) _ (u b)];refine aX rfl λ H _=>?_;let s:=dE b H
 calc
  _=∑_G∈s,f H*av s g:=aX rfl λ G h=>by rw[(Z h).2]
  _=∑G∈s,f H*g G:=by
   by_cases h:s.Nonempty
   ·let ps:0<(#s:F):=P7 (P9 h)
    rw[Su,aD,<-So,av,dZ,gZ _ ps.ne']
   simp[T7 h]
  _=_:=aX rfl λ G h=>by rw[(Z h).2]
lemma Qt(x:2<=b)(p0:0<=p)(k:X):(∑G:E n,∑P,A b k p G P*Qq b (u b G) P)<=iE (E n)*(2*(n:F)^2+n^2*((b:F)+1)^2):=by
 let i:=Q (s:=T (o:I n)) (λ e m=>Qj x p0 k m);rw[fE,fE (s:=T (o:I n))] at i;let v:=Q (s:=o) λ G _=>Qk (n:=n) x p0 k G;rw[Su,aD,kT] at v;refine K (gN ?_) (K i v);rw[fE]
 conv_rhs=>arg 2;ext;unfold Qg;rw[fE]
 conv_rhs=>rw[fE]
 refine aX rfl λ P _=>?_;refine Eq.trans (Qs b (λ H=>a b k p H P) (λ G=>Qn n (df G P))) ?_;refine aX rfl λ G _=>?_;simp[A,Qn,t,mul_ite,ei,T8 (show T (cC P)⊆T o from bD (bT _)),<-So,<-Sx,df]
lemma Qu(B x:N n)(V:I n)(w:I n->F)
 (r:F) (s:∀U∈x,#(U\V)=j+1∧∀v∈U\V,U.erase v∈B)
 (u:∀W∈B,(∑v∈o with v∉W∧v∉V∧insert v W∈x,w (insert v W))<=r*w W):(j+1:F)*(∑U∈x,w U)<=r*∑U∈B,w U:=by
 rw[So,So];let y:=Q u;refine K (gN ?_) y;let t:(∑U∈x,((j:F)+1)*w U)=∑U∈x,∑v:Fin n with v∈U\V,w U:=by
  apply aX rfl;intro U g;rw[eH,Sh,Su,aD,(s U g).1];push_cast;rfl
 rw[t];simp only[bv];rw[fE]
 conv_rhs=>rw[fE]
 refine aX rfl λ v _=>?_;rw[<-bv,<-bv];refine sum_bij' (λ U _=>U.erase v) (λ W _=>insert v W) ?_ ?_ ?_ ?_ ?_
 ·intro U g
  have⟨a,d'⟩:=Z g;exact DZ ⟨(s _ a).2 _ d',mE _ _,(Fa d').2,by rw[kv (Fa d').1];exact a⟩
 ·intro W m
  have⟨a,d',i,z⟩:=Z m;exact DZ ⟨z,Fb ⟨iZ ..,i⟩⟩
 ·exact λ _ h=>kv (Fa (Z h).2).1
 ·exact λ _ h=>erase_insert (Z h).2.1
 intro U g;rw[kv (Fa (Z g).2).1]
lemma Qw(q:P∈Qa n b p)(W:I n)(g:#W<=b):(#(Qv P W):F)<=b*((b:F)+1):=by
 let T:=P.filter λ V=>¬Disjoint W V;let m:#T<=b:=by
  let d':(T:Set (I n)).PairwiseDisjoint (λ V=>W∩V):=λ a s x r h=>Disjoint.mono cO cO
    ((Z q).2.1 (Z s).1 (Z r).1 h)
  refine K (b:=∑V∈T,#(W∩V)) ?_ ?_
  ·refine K (b:=∑_∈T,1) si (Q λ V w=>?_)
   exact P9 (eM.mp (Z w).2)
  rw[<-iC d'];exact K (aC (biUnion_subset.mpr λ _ _=>aN)) g
 let y:#(Qv P W)<=b*(b+1):=by
  unfold Qv fz;change #(T.biUnion id)<=_;refine K ek (K (b:=∑_∈T,(b+1)) (Q ?_) ?_)
  ·intro V w
   change #V<=_;have:=pc q V (Z w).1;lia
  simpa using m
 exact_mod_cast y
lemma Qx(a:v∉Qv P W):nb P v W=∅:=by simp[Qv,nb,y,T,fz,Gc,cD] at*;grind
lemma Qy(P:N n)(a:v∉W):Y (J P (insert v W))<=Y (J P W)*(2:F)^(#(nb P v W):F)/(2:F)^#W:=by
 let f:=λ w:Fin n=>({v,w}:I n);let d':#(W\nb P v W)<=#(J P (insert v W)\J P W):=by
  apply lI f
  ·intro w x
   have:=(Fa x).1;let h:v≠w:=by grind
   simp[f,J,T,h,nb] at*;grind
  intro w x z m e;let h:w∈f z:=e ▸ show w∈f w by simp[f]
  have:=(Fa x).1;simp[f] at h;grind
 let c:J P W⊆J P (insert v W):=dk (bD (fC _ _)) Pr;let g:nb P v W⊆W:=aJ _ _;rw[dV c,dV g] at d';unfold Y Jk;rw[fH];field_simp;rw[<-cr,<-cr];apply fT PA;have:=aC c;have:=aC g;lia
lemma w0(P:N n)(V U):0<=w P V U:=s
lemma QE(q:P∈Qa n b p)(v:Fin n)(W:I n)(u:v∈Qv P W):∃V∈P,v∈V∧nb P v W⊆W∩V:=by
 have⟨x,y,i⟩:=Fm u;let z:x∈P:=(Z y).1;refine⟨x,z,i,?_⟩;intro r d;have⟨a,t⟩:=Z d;have⟨g,j,l⟩:=Fm t;let e:=(Fc l).1;let m:x=g:=by by_contra h;exact Fq ((Z q).2.1 z j h) i (e (iZ ..))
 exact Fh ⟨a,m.symm▸e si⟩
lemma iq(G:E n)(U):jU G U↔T U⊆Jr G:=by simpa[gB,y,Jr] using gO G {U}
lemma QP(d:2<=b)(m:0<=p)(k)(q:P∈Qa n b p)(U:I n):(∑G:E n with U∈u b G,A b k p G P)<=Y (J P U)*(∑G,A b k p G P):=by
 let x:=λ G:E n=>Lr (Mc b k P)/ZZ b k (u b G) p;let g(G:E n):A b k p G P=if gB G P then x G else 0:=by simp[A,a,Qb d,q,jF,x]
 simp_rw[g];rw[<-bv,<-bv,Y,eZ,jD];apply(dC s).mpr;refine flipBound _ _ _ _ ?_ (λ G _=>Kl (iB _).le (zp _ _ m _).le) (ai _ _ m _);intro G r;have⟨j,l⟩:=Z r;let i:=(iq G U).mp (Z (Z j).2).2.2;refine⟨K aO i,λ D v=>DZ ⟨hR _,(gO ..).mpr ?_⟩⟩;change y P⊆Jr (Dy (G,D));rw[Dz];exact λ e t=>Fb ⟨(gO ..).mp l t,λ w=>(Fa (v w)).2 t⟩
lemma bn:0<=QT b H P:=dX (Kl (St λ _ _=>(Qo ..).1) (Du _)) (ak (bH _) (Du _))
lemma QW(y:F):0<=iy y∧iy y<=142/1000:=by unfold iy;split_ifs<;>norm_num
lemma We(u:#U<=b+1)(a:b<=i)(y:l< i):(#(DH U i l):F)<=((b:F)+1)^(i-l+1)*(n:F)^(i-l):=by
 by_cases p:l<=#U
 case neg=>
  let e:DH U i l=∅:=Gc.mpr (λ V _ h=>p (h▸aC cO));rw[e,dY,gE];positivity
 let t:#(DH U i l)<=#(U.powersetCard (U.card-l)×ˢ(o:I n).powersetCard (i-l)):=by
  apply lI (λ V=>(U\V,V\U))
  ·intro V h
   have⟨f,e⟩:=Z h;exact Fv ⟨Fd ⟨aO,by rw[kH,e]⟩,Fd ⟨bT _,by rw[kH,cU,e,(Fc f).2]⟩⟩
  intro V m W x e;have⟨a,c⟩:=Prod.mk.inj e;ext v;have:=S9 a v;have:=S9 c v;grind
 rw[iT,aP,aP,bB] at t;let w:=K (fd #U (#U-l)) (K (gv u _)
  (fT om (om:#U-l<=i-l+1)))
 exact_mod_cast K t (ig w (fd ..))
lemma Wl:0<=Wj U:=s
lemma Wm(U V:I n):1<=Wk U V:=Ll PA (Du _)
lemma Wn:U∈Wi n b↔#U=b∨#U=b+1:=by simp[Wi,gU]
lemma Wo(v:U∈Wi n b):#U<=b+1:=by have:=Wn.mp v;lia
lemma Wp{D:N n}(p:D⊆Wi n b)(f:I n->F)(k:F)(g:∀i,i=b∨i=b+1->(∑V∈D∩gU n i,f V)<=k):(∑V∈D,f V)<=2*k:=by
 let e:D=D∩gU n b∪D∩gU n (b+1):=by rw[<-inter_union_distrib_left];exact(inter_eq_left.mpr p).symm
 let s:Disjoint (D∩gU n b) (D∩gU n (b+1)):=by simp[bg,gU];grind
 rw[e,kX s,lE];exact PG (g _ (Or.inl rfl)) (g _ (Or.inr rfl))
lemma Ts(S T:N n):Y (T\S)=Y T*2^#(T∩S):=by let w:=bO T S;unfold Y Jk;rw[<-w,cr];field_simp
lemma Wt{T:N n}(a:((2:F)^#(T∩R))<=z):Y (T\R)<=Y T*z:=by rw[Ts];exact L a fp
lemma Wu(U V:I n):T V∩T U=T (V∩U):=by ext e;simp[T,gK];tauto
lemma Ww(u:U∈M b G):Wv b G U:=(Z u).2.1
lemma Wx(u:U∈M b G)(v:V∈M b G)(d:V≠U):#(V∩U)<#V:=by by_contra! y;let w:V∩U=V:=aL aN y;exact d ((Z v).2.2 U (Ww u) (by rw[<-w];exact cO)).symm
lemma Wy(q:Wv b G U)(h:#U=b):T U⊆Jr G:=by unfold Wv at q;exact ga
lemma WA(x:2<=b)(G:E n):y (u b G)⊆y (M b G):=by
 intro e m;have⟨U,q,i⟩:=Fm m;let g:Wv b G U:=by
  let a: #U=b:=(Z q).2.1;let t:=(iq G U).mp (Z q).2.2;have⟨e,p⟩:=powersetCard_nonempty.mpr (om:2<=#U);exact⟨Wn.mpr (Or.inl a),e,p,K aO t,λ _=>t p⟩
 by_cases t:U∈M b G
 ·exact Fn ⟨U,t,i⟩
 let z:¬∀V:I n,Wv b G V->U⊆V->V=U:=λ a=>t (DZ ⟨g.1,g,a⟩);push Not at z;have⟨V,v,j,d⟩:=z;let c:#V=b+1:=by have:=(Z q).2.1;have:=Wo v.1;have:=aC j;grind[aL]
 exact Fn ⟨V,DZ ⟨v.1,v,λ W w l=>aL l
  (Et (Wo w.1) c.symm)|>.symm⟩,bD j i⟩
lemma WB(u:U∈M b G)(v:V∈M b G)(d:V≠U)
 (a:#U=b) (c:#V=b):#(V∩U)+2<=b:=by
 by_contra! y;let k:=Wx u v d;let s:#(V∪U)=b+1:=by have:=cA V U;lia
 let j:#(V∩U)+1=b:=om;let r:#(T (V∪U)\(T V∪T U))=1:=by
  let m:=cA (T V) (T U);rw[Wu] at m;unfold T at m ⊢;rw[dV (mN (bD fK) (bD gP))];simp only[aP,s,a,c,<-j,fZ,jT,Nat.choose_zero_right] at m ⊢;lia
 have⟨e,q⟩:=card_eq_one.mp r;let f:=Fa (q.symm▸jy e:e∈T (V∪U)\(T V∪T U));let l:Wv b G (V∪U):=by
  refine⟨Wn.mpr (Or.inr s),e,f.1,?_,λ g=>by lia⟩
  have:=Wy (Ww u) a;have:=Wy (Ww v) c;exact ga
 rw[(Z u).2.2 _ l gP,a] at s;lia
lemma WC{α:Type}(f:α->Prop)[a:DecidablePred f]: (λ x=>Classical.propDecidable (f x):DecidablePred f)=a:=Subsingleton.elim ..
lemma WE(b)(U:I n)(q:N n):pr n (WD b (insert U q))<=((2:F)^(#(T U∩y q)))*2*(#(T U):F)*cx #U*pr n (WD b q):=by
 let A:=T U\y q;let EE:=λ e=>A\({e}:N n);let D:=λ(e:I n)(G:E n)=>WD b q G∧T U\{e}⊆Jr G;have j (e:I n):pr n (D e)<=Y (EE e)*pr n (WD b q):=by
  let g:=flipBound (o.filter (WD b q)) (o.filter (D e)) (EE e) (λ _=>1) (by
   simp only[WD,Wv,ac,D,EE,A,Dz,y,bN,jB,ag];grind) (λ _ _=>Pt) (λ _ _ _=>Pr)
  simp[Su,aD,PE] at g;rw[pr,WC (D e),pr,<-hJ,Y,eZ,jD];exact PB ((dC s).mpr g) (Du _)
 let c:0<=pr n (WD b q):=s;refine K (DK (T U) _ D ?_) ?_
 ·intro G a
  obtain⟨_,e,v,i,_⟩:=a U (iZ ..);exact⟨e,v,λ V h=>a V (kM h),i⟩
 let t:=Wt (T:=T U) (R:=y q) Pr;rw[<-fS rfl] at t;refine K (b:=∑_∈T U,(cx #U*2^(#(T U∩y q)))*2*pr n (WD b q)) (Q ?_) ?_
 ·intro e _
  let w:((2:F)^#(A∩{e}))<=2:=Et (fT PA (K (aC cO) (gj _).le)) (jO _);exact K (j e) (C (K (Wt w) (C t Pq)) c)
 rw[Su,aD];exact gN rg
lemma uo{q D:N n}(g:y H⊆y q)(m:∀V∈q,2<=#(V∩U)->V∈D):#(T U∩y H)<=∑V∈D,(#(V∩U)).choose 2:=by
 let p:T U∩y H⊆D.biUnion (λ V=>T (V∩U)):=by
  intro e t;have⟨i,z⟩:=Fg t;have⟨V,v,l⟩:=Fm (g z);let c:e∈T (V∩U):=by rw[<-Wu];exact Fh ⟨l,i⟩
  let a:=Fc c;exact Fn ⟨V,m V v (K a.2.symm.le (aC a.1)),c⟩
 exact K (aC p) (Et ek (aX rfl λ V _=>aP ..))
lemma WO{g:N n}(u:U∉g)(w:∀V∈g,#(V∩U)<=3)(q:#(g.filter (nA U))<=4):#(T U∩y g)<=12:=by refine K (uo (q:=g) (D:=g.filter (nA U)) Pr λ V v i=>DZ ⟨v,λ t=>u (t▸v),i⟩) (K (b:=∑_∈g.filter (nA U),3) (Q λ V x=>cH _ (w _ (Z x).1)) ?_);simpa using lM 3 q
lemma WV(b)(D:N n){w:I n->F}(p:∀V,0<=w V)(G:E n):0<=WU b D w G:=by
 unfold WU;split
 ·exact SN λ V _=>dX Pt (p V)
 exact Pr
lemma WZ(U V:I n):0<=WY U V:=by unfold WY Wk O;split<;>positivity
lemma Rc{α:Type}(S:Finset α)(f:α->X)(u:2<=∑i∈S,f i):2<=∑i∈S,min 2 (f i):=by
 by_cases a:∀i∈S,f i<=2
 ·rwa[aX rfl (λ i g=>mM (a i g))]
 push Not at a;have⟨i,g,l⟩:=a;exact K (eO l.le).ge (gD (f:=λ j=>min 2 (f j)) (λ _ _=>lK _) g)
lemma Rr(c:(dE b H).Nonempty)(f):0<Ro b H f:=mh (λ _ _=>iB _) c
lemma Rt(c:(dE b H).Nonempty)(G:E n):G∈dE b H↔y H⊆Jr G∧ok b H (Jr G):=by
 have⟨x,j⟩:=c;let h:u b x=H:=(Z j).2;let g:=Lu b x;rw[h] at g;let r:y H⊆Jr G↔H⊆u b G:=by
  rw[Jr,<-gO];constructor
  ·intro i U e
   exact DZ ⟨hR _,(Fc (g e)).2,i U e⟩
  exact λ i U e=>(Z (i e)).2.2
 simp only[dE,fiber,ac,hR,jF];constructor
 ·intro a;let k:=r.mpr a.ge;refine⟨k,?_⟩;intro V v w
  have⟨e,i⟩:=Fa v;apply i;rw[<-a];refine DZ ⟨hR _,(Fc e).2,(iq G V).mpr ?_⟩;simp only[jB,ag,J] at k w ⊢;grind
 rintro⟨l,t⟩;refine Subset.antisymm ?_ (r.mp l);intro V v;by_contra i;exact t V (Fb ⟨Lu _ G v,i⟩) (K aO ((iq G V).mp (Z v).2.2))
lemma Ry{P:N n->Prop}:0<=D b H f P:=s
lemma Rz(c:(dE b H).Nonempty)(f):D b H f (λ _=>True)=1:=by simp[D,filter_true];exact div_self (Rr c f).ne'
lemma RB(P:N n->Prop):D b H f P=∑G∈dE b H,Lr (Rn H f G)/Ro b H f*RA (P (Jr G)):=by simp[D,RA,mul_ite,PE,ei,<-bv,lS]
lemma RC{P bQ:N n->Prop}
 (u:∀R,ok b H R->P R->bQ R):D b H f P<=D b H f bQ:=by
 rw[RB,RB];refine Q λ G g=>L ?_ s;let a:=u _ ((Rt ⟨G,g⟩ _).mp g).2;unfold RA;grind
lemma RD{P:N n->Prop}(c:(dE b H).Nonempty):D b H f P<=1:=Et (RC (bQ:=λ _=>True) (λ _ _ _=>trivial)) (Rz c f)
lemma RE{P bQ:N n->Prop}(u:∀R,ok b H R->(P R↔bQ R)):D b H f P=D b H f bQ:=PJ (RC λ R h=>(u R h).mp) (RC λ R h=>(u R h).mpr)
lemma RF(b)(H:N n)(f:I n->F)(P bQ:N n->Prop):D b H f (λ R=>P R∧bQ R)+D b H f (λ R=>P R∧¬bQ R)=D b H f P:=by simp[RB,<-aH];refine aX rfl λ G _=>?_;unfold RA;grind
lemma RJ(T:N n)(P:I n->N n->Prop):D b H f (λ R=>∃V∈T,P V R)=∑V∈T,D b H f (RI T P V):=by
 simp[RB]
 conv_rhs=>rw[fE]
 refine aX rfl λ G _=>?_;rw[<-So];apply bZ;by_cases e:∃V∈T,P V (Jr G)
 ·have⟨V,v,m⟩:=exists_min_image (T.filter λ V=>P V (Jr G)) (jf (I n)) (by simpa[filter_nonempty_iff] using e)
  let t:RI T P V (Jr G):=⟨(Z v).2,λ W w i j=>i.not_ge (m W (DZ ⟨w,j⟩))⟩;rw[iO V (Z v).1]
  ·simp[RA,t,e]
  intro W w d;let q:= (jf (I n)).injective.ne d;unfold RA RI RH;simp at m;grind
 rw[gF]<;>simp[RA,RI,e];grind
lemma RG(T:N n)(P:N n->Prop)(bQ:I n->N n->Prop)(h:∀R,ok b H R->P R->∃i∈T,bQ i R):D b H f P<=∑i∈T,D b H f (bQ i):=by refine K (RC h) ?_;rw[RJ];exact Q λ _ _=>RC λ _ _ a=>a.1
lemma RK(z:F):0<Rq z:=s
lemma RL(z:F):Rq z<=1:=by unfold Rq;exact(bW s).mpr (by linarith[iB (-z)])
lemma RM:0<=qp f S:=SN λ _ _=>(RK _).le
lemma RP(P bQ:N n->Prop)(h:∀R,ok b H R->P R->bQ R):D b H f bQ-D b H f P=D b H f (λ R=>bQ R∧¬P R):=by let v:=RF b H f bQ P;rw[RE (P:=λ R=>bQ R∧P R) (bQ:=P) (λ R g=>and_iff_right_of_imp (h R g))] at v;linarith
lemma RU(H:N n)(U):J H U⊆J H o:=dk (bD (bT _)) Pr
lemma RV(f:I n->F)(P:N n->Prop)(c:(dE b H).Nonempty):D b H f (λ R=>¬P R)=1-D b H f P:=by let a:=RF b H f (λ _=>True) P;simp[jF,Rz c] at a;linarith
lemma Tl:0<=Y (Ta H U V):=fp
lemma Tm:0<=Tj b H U:=St (λ _ _=>Tl)
lemma Tn:0<=Tk b H e:=St (λ _ _=>fp)
lemma To(u:U∈gY b H):#U=b:=(Fc (Fa u).1).2
lemma Tp(u:U∈eF b H):#U=b:=To (Fa u).1
lemma Tq(u:U∈iA b H):#U=b:=To (Z u).1
lemma Tr(u:#U=b):#(J H U)<=b.choose 2:=by let y:=aC (aO:J H U⊆T U);rwa[T,aP,u] at y
lemma Tu(d:S⊆R):Y R<=Y S:=bV s (fT PA (aC d))
lemma Tv(u:U∈eF b H):Y (J H U)<=2*cx b:=by
 let a:=Fa u;let s:#(T U∩y H)<=1:=by by_contra! t;exact a.2 (DZ ⟨a.1,t⟩)
 rw[J,Ts,<-fS (Tp u),cY];exact C (Et (fT PA s) (jO _)) dl
lemma Tw(v:RY H (J H U) V):2<=#(V∩U):=by
 have⟨i,y,z⟩:=S5 v;let p:i∈T (V∩U):=by rw[<-Wu];exact Fh ⟨(Fa y).1,(Fa z).1⟩
 exact(Fc p).2.symm.le.trans (aC (Fc p).1)
lemma TC(n):B n^2=O n (-96/100):=by unfold B O;rw[<-rpow_mul_natCast (Du n)];norm_num
lemma TH{t a:F}(p:|t|<=a):Lr (-a)/2<=Rq t∧Rq t<=Lr a/2:=by
 let g:=Fe p;let v:0<=a:=K (fI t) p;rw[Rq,dC s,bW s];constructor
 ·let j:Lr (-a)*Lr (-t)<=1:=by rw[<-lB,jH];linarith
  linarith[jH.mpr (neg_nonpos.mpr v)]
 let j:1<=Lr a*Lr (-t):=by rw[<-lB,nx];linarith
 linarith[nx.mpr v]
lemma TI{t:F}(a:t<=1/2):Lr t<=1+2*|t|:=by
 by_cases b:t<=0
 ·linarith[jH.mpr b,fI t]
 let u:=C (fg (-t)) (iB t).le;rw[<-lB,neg_add_cancel,nL] at u;rw[abs_of_pos (jI b)];apply gs _ (by linarith:0<1-t);nlinarith[ak (iV b) (by linarith:0<=1-2*t)]
lemma TP(u:U∈RQ b H e):U∈TM b e:=by have⟨a,y⟩:=Z u;exact DZ ⟨(Fa (Fa a).1).1,(Fa y).1⟩
lemma TR(v:e∈S):Y (S.erase e)=2*Y S:=by rw[show S.erase e=S\{e} by ext;simp[nr],Ts,T8 (S6 v),gj,jO,cY]
lemma TS(u:U∈RQ b H e):Y ((J H U).erase e)<=4*cx b:=by have⟨a,v⟩:=Z u;rw[TR v];linarith[Tv a]
lemma TT(H:N n)(e U):(J H U).erase e⊆J H o:=K (fV ..) (RU H U)
lemma TU(H:N n)(e)(c:#U=b):#((J H U).erase e)<=b.choose 2:=K (aC (fV ..)) (Tr c)
lemma Yf(v:V∈Ye b H e U):V∈Th b H U:=DZ ⟨(Z v).2.1,(Z (Z v).1).2.1,(Z (Z v).1).2.2.1⟩
lemma ij(H:N n)(V U:I n):#(J H V∩J H U)<=(#(V∩U)).choose 2:=by
 let j:=aC (by rw[<-Wu];exact eR aO aO:J H V∩J H U⊆T (V∩U))
 rwa[T,aP] at j
lemma Yg(v:V∈Ye b H e U):∃s∈J H V,Ta H U V=(J H V).erase s∧(J H V∩J H U)={s}:=by
 let a:=(Z (Yf v)).2.2;let m:=(Z v).2.2;let y:#(J H V∩J H U)=1:=by
  let t:=ij H V U;rw[PJ m (Tw a)] at t;exact PJ t (P9 (eM.mp a))
 have⟨s,t⟩:=card_eq_one.mp y;let r:s∈J H V∩J H U:=by rw[t];exact jy _
 refine⟨s,(Fg r).1,?_,t⟩;ext i;let y:=S9 t i;simp[Ta] at*;grind
lemma Yt:0<=Yr b H U:=St λ _ _=>ak Tl Tm
lemma Yu(b)(H:N n)(U:I n):B n^2<=Ys b H U:=K (bJ Tm) (bJ Yt)
lemma YC(e:I n):Rq ((0:I n->F) e)=1/2:=by norm_num[Rq]
lemma YD(H:N n):Tg H 0:=by simp[Tg];intros;exact s
lemma YF(d:e∈J H o):RS b H 0 e=(1+ny b H e)/2:=by simp[RS,D,Ro,Rn,ny,mass,num,Jr,Lz,(Fa d).1]
lemma YK(D B:N n)(w:I n->F)(a:∀U∈B,#U=b)(p:∀U,0<=w U):(∑e∈D,∑U∈B with e∈J H U,w U)<=d b*∑U∈B,w U:=by simp only[bv];rw[fE,So];simp only[<-bv];refine Q λ U v=>?_;rw[Su,aD,eH];exact C (P3 (K (aC cO) (Tr (a U v)))) (p _)
lemma YV(H:N n):(#(J H o):F)<=O n 2:=by let k:=K (Tr (H:=H) (bB n)) (fd n 2);rw[O,rpow_two];exact_mod_cast k
lemma YZ(z:F)(a:z<=1):Rq z<=1/2+z/4+z^2:=by
 unfold Rq;let g:2-z<=1+Lr (-z):=by linarith[fg (-z)]
 let p:0<2-z:=la;refine K (bV p g) ((bW p).mpr ?_);nlinarith[L a (bH z),bH z]
lemma Pa(z:F)(a:|z|<=1):|Rq z-1/2-z/4|<=z^2:=by
 let k:Rq (-z)=1-Rq z:=by rw[Rq,Rq,neg_neg,nh];let t:=iB z;field_simp;ring
 let y:=YZ (-z) (K (neg_le_abs z) a);rw[k] at y;exact Ff ⟨by linarith,by linarith[YZ z (K (le_abs_self _) a)]⟩
variable(h:bs n b x)(c:(dE b H).Nonempty)
include c
lemma Rx(i:S⊆J H o)(f)(B:N n->Prop):D b H f (λ R=>S⊆R∧B R)=qp f S*D b H f (λ R=>ok b H (R∪S)∧B (R∪S)):=by
 let XX:=(dE b H).filter (λ G=>S⊆Jr G∧B (Jr G));let z:=(dE b H).filter (λ G=>ok b H (Jr G∪S)∧B (Jr G∪S));let T:=XX×ˢS.powerset;let key(p:E n×N n)(u:p∈T):Jr (Dy p)∪S=Jr p.1∧S\Jr (Dy p)=p.2:=by simp[T,XX,Dz] at*;grind
 let e:(∑p∈T,Lr (Rn H f (Dy p)))=∑G∈z,Lr (Rn H f G):=by
  refine sum_bij (λ p _=>Dy p) ?_ ?_ ?_ (λ _ _=>rfl)
  ·intro p u
   have⟨g,a⟩:=Fu u;have⟨j,_,d⟩:=Z g;have⟨m,y⟩:=(Rt c _).mp j;rw[ac,Rt c,(key p u).1,Dz];simp only[ok,J,ag,jB,gw] at*;grind
  ·intro p u q v d
   let a:=key p u;rw[d,(key q v).1,(key q v).2] at a;exact Prod.ext (Rv a.1.symm) a.2.symm
  intro G g;have⟨u,t,y⟩:=Z g;have⟨x,k⟩:=realize _ (mN (aJ ..:Jr G⊆aI o) (K i aO));let j:Jr x=Jr G∪S:=k;refine⟨(x,S\Jr G),Fv ⟨DZ ⟨(Rt c _).mpr ?_,?_⟩,Fl aO⟩,?_⟩
  ·rw[j];exact⟨K ((Rt c _).mp u).1 fK,t⟩
  ·rw[j];exact⟨gP,y⟩
  apply Rv;rw[Dz,j];grind
 let a:(∑p∈T,Lr (Rn H f (Dy p)))=(∑G∈XX,Lr (Rn H f G))*(∏e∈S,(1+Lr (-f e))):=by
  unfold T;rw[sum_product,Gp,Sx];refine aX rfl λ G g=>?_;rw[So];refine aX rfl λ R r=>?_;let p:=K (Fk r) i;let q:=K (Fk r) (Z g).2.1;rw[<-my,<-lB];apply bZ;rw[show(∑e∈R,-f e)=∑e∈J H o,if e∈R then -f e else 0 by rw[<-bv,eH,T8 p],Rn,Rn,<-aH,Dz];refine aX rfl λ e _=>?_;simp[ag];grind
 unfold D;rw[WC (λ G=>S⊆Jr G∧B (Jr G)),WC (λ G=>ok b H (Jr G∪S)∧B (Jr G∪S)),<-e,a,qp,<-hJ];simp[Rq,eZ,prod_inv_distrib];rw[dZ,inv_mul_cancel₀ s,PE]
lemma RN(s:S⊆J H o):D b H f (λ R=>S⊆R)<=qp f S:=by let h:=Rx c s f (λ _=>True);simp[and_true] at h;exact K h.le (eT RM (RD c))
lemma RX(y:e∈J H o)(f):|Rq (f e)-RS b H f e-Rq (f e)*RT b H f e|<=∑U∈RW b H e,qp f (J H U):=by
 let j:=Rx c (S6 y) f (λ _=>True);simp only[dJ,and_true,qp,Gs] at j;let B:=λ R:N n=>ok b H (R∪{e});let P:=λ R:N n=>∃U∈RQ b H e,RR H e U R;let t(R)(_:ok b H R)(g:P R):¬B R:=by simp[P,B,ok,RQ,eF,RR,jB] at*;grind
 let z:=RV f B c;let u:=RP (f:=f) P (λ R=>¬B R) t;let h':Rq (f e)-RS b H f e-Rq (f e)*RT b H f e=Rq (f e)*D b H f (λ R=>¬B R∧¬P R):=by
  rw[<-u,z,RS,j];change Rq (f e)-Rq (f e)*D b H f B-Rq (f e)*D b H f P=_;ring
 rw[h',cK (ak (RK _).le Ry)];let d:=RG (b:=b) (H:=H) (f:=f) (RW b H e)
  (λ R=>¬B R∧¬P R) (RR H e) (by
   rintro R h ⟨i,l⟩;unfold B ok at i;push Not at i;have⟨U,u,q⟩:=i;let a:RR H e U R:=by simp[RR,jB] at q ⊢;grind
   let m:e∈J H U:=by have:=h U u;simp[jB] at q this;grind
   by_cases v:U∈iA b H
   ·exact⟨U,DZ ⟨v,m⟩,a⟩
   exact False.elim (l ⟨U,DZ ⟨Fb ⟨u,v⟩,m⟩,a⟩))
 refine K (L d (RK _).le) ?_;rw[So];refine Q λ U w=>?_;rw[qp,<-mul_prod_erase _ _ (Z w).2];exact L (RN c (TT H e U)) (RK _).le
lemma Tc(u:U∈RQ b H e)(f:I n->F):D b H f (RI (RQ b H e) (RR H e) U)=qp f ((J H U).erase e)*D b H f (Tb b H e U):=by
 let S:=(J H U).erase e;let B:=λ R:N n=>∀V∈RQ b H e,RH V U->¬RR H e V R;refine Eq.trans (Rx c (TT H e U) f B) ?_;apply bZ;refine RE λ R oo=>?_;have⟨t,i⟩:=Z u;let y:U∈gY b H:=(Fa t).1;let r(V):RR H e V (R∪S)↔Ta H U V⊆R:=by simp only[RR,S,Ta,jB,ag,eW,bF];grind
 let l(V):J H V⊆R∪S↔Ta H U V⊆R∧(e∈J H V->e∈R):=by simp only[S,Ta,jB,ag,eW,bF];grind
 let k(V)(j:V∈gY b H)(a:Ta H U V⊆R):RY H (J H U) V:=by
  rw[RY,cD];have:=oo V j;simp only[Ta,ag,jB] at*;grind
 let z:¬RH U U:=lt_irrefl _;let d:Ta H U U⊆R:=by simp[Ta]
 simp only[ok,B,RQ,ac,Tb,RZ,eF,ag] at*;grind
lemma Td:RT b H f e=∑U∈RQ b H e,qp f ((J H U).erase e)*D b H f (Tb b H e U):=by rw[RT,RJ];exact aX rfl λ _ u=>Tc c u f
lemma Pe(f t):HasDerivAt (Pc b H f) (∑e∈J H o,f e*RS b H (Pb f t) e) t:=by
 let e(s:F)(G:E n):Rn H (Pb f s) G=s*Rn H f G:=by simp[Rn,Pb,So]
 let k:HasDerivAt (λ z=>Ro b H (Pb f z))
   (∑G∈dE b H,Lr (Rn H (Pb f t) G)*Rn H f G) t:=by
  simp[Ro,e];refine HasDerivAt.fun_sum (λ G _=>?_);simpa using ((hasDerivAt_id' t).mul_const (Rn H f G)).exp
 let d:=k.log (Rr c _).ne';suffices (∑e∈J H o,f e*RS b H (Pb f t) e)=(∑G∈dE b H,Lr (Rn H (Pb f t) G)*Rn H f G)/Ro b H (Pb f t) by
  rw[this];exact d
 simp[RS,RB,So];rw[fE,lS];refine aX rfl λ G _=>?_;conv_rhs=>arg 1;arg 2;unfold Rn
 rw[So,lS];refine aX rfl λ e _=>?_;unfold RA;split<;>ring
lemma Ph(f t):HasDerivAt (Pf b H f) (Pg b H f t) t:=by
 let v:HasDerivAt (Pd b H f) (∑e∈J H o,(f e*RS b H 0 e+t*(f e)^2/4)) t:=by
  unfold Pd;refine HasDerivAt.fun_sum (λ e _=>?_);let d:=hasDerivAt_id' t;convert (((d.mul_const (f e)).mul_const (RS b H 0 e)).add
   (((d.pow 2).mul_const ((f e)^2)).div_const 8)) using 1
<;>first | rfl | norm_num;ring
 suffices Pg b H f t=(∑e∈J H o,f e*RS b H (Pb f t) e)-∑e∈J H o,(f e*RS b H 0 e+t*(f e)^2/4) by rw[this];exact(Pe c f t).sub v
 unfold Pg;rw[<-bC];exact aX rfl λ e _=>by unfold Pb;ring
omit c
include h
lemma Je:0<=m n:=by linarith[h.big]
lemma Qz:0<(n:F)∧0<(b:F):=⟨by linarith[(bw h).1],P7 (by have:=(bw h).2.1;lia)⟩
lemma QA:1999/1000*m n<=b*m 2:=by linarith[(dN h.big).2.2.2.2,h.big,C h.bL.1 (lA PA)]
lemma QB:b*m 2<=2001/1000*m n:=by linarith[(dN h.big).2.2.2.2,h.big,C h.bL.2 (lA PA)]
lemma QZ:1<=(n:F)∧b+1<=n∧10^12<=(b:F)∧m (b+1:F)<=m n/1000000:=by
 let c:=bw h;let k:=h.bL.1;let a:=(dN h.big).1;let t:=h.big;refine⟨by linarith[c.1],?_,by linarith,?_⟩
 ·exact_mod_cast (by linarith[c.1,c.2.2.1]:(b:F)+1<=n)
 let y:0< m n/10^8:=la;let u:=cX y;rw[ko la nm,hL] at u;let q:=gL (s:0<(b:F)+1)
  (by linarith[c.2.2.2.1]:(b:F)+1<=4*m n)
 rw[fj nm la] at q;norm_num at u;linarith[Jc 10,Jc 4]
lemma JH{r t:F}(g:bs n b x->r<=t:=by
 intro k;have⟨a,c⟩:=Qz k
 (try simp only[Wa,B,Tf,O])
 refine Jg ?_;simp (disch:=positivity) only[fj,ko,hL,eX,mY,nj];push_cast;linarith[k.big,C k.hi (Je k),(QZ k).2.2.2,(bsmall k).2,hI,Jc 1000,Jc 10000,Jc 4]):r<=t:=g h
lemma YS{a d:F}(w:a+1/1000<=d:=by norm_num):10000*O n a<=O n d:=by have:=C w (Je h);exact JH h
lemma YT{a d t:F}(w:a+d<=t:=by norm_num):O n a*O n d<=O n t:=by unfold O;rw[<-hN (Qz h).1];exact jv (QZ h).1 w
lemma QC:b*((b:F)+1)*(8*(2:F)^(499/1000*(b:F)))<=n/1000:=by have:=QB h;have:=Jc 8;exact JH h
variable(q:P∈Qa n b p)(pp:p<=142/1000)
include q pp
lemma QG(c:l+j<=b):(∑U∈QD b l j P V,w P V U)<=(#V).choose l*(n.choose j:F)*2^j/(2:F)^(199/200*(l:F)*j+d j):=by
 induction j with
 |zero=>
  let t:QD b l 0 P V⊆V.powersetCard l:=by
   intro U hu;have⟨g,v,_⟩:=Z hu;let i:#U=l:=(Fc g).2;have:=aL (aN (s₁:=U) (s₂:=V)) om;exact ga
  refine K (ao t (λ _ _ _=>w0 ..)) (K (b:=∑_∈V.powersetCard l,(1:F)) (Q ?_) (by simp[d]));intro U u;let m:Disjoint U (fz P\V):=Fr λ _ i k=>(Fa k).2 ((Fc u).1 i);rw[w,R5 m,dY,fY,PE];exact Et (bV Kp (fW PA)) one_div_one
 |succ j ih=>
  let v:=Qu (QD b l j P V) (QD b l (j+1) P V) V (w P V) (2*((n-j:X):F)/(2:F)^(199/200*(l:F)+j)) (j:=j) (by
   intro U hu;have⟨g,v,e⟩:=Z hu;let i:#U=l+(j+1):=(Fc g).2;refine⟨by rw[kH,cU,v,i];lia,?_⟩;intro r hr;have⟨t,a⟩:=Fa hr;refine DZ ⟨Fd ⟨bT _,?_⟩,?_,?_⟩
   ·rw[eB t,i];lia
   ·rw[show U.erase r∩V=U∩V from ga,v]
   exact λ m bY y=>K (eI _ (aC (eR (fV ..) Pr))) (e m bY y)) (by
   intro W i;let u:#W=l+j:=(Fc (Z i).1).2;let D:=fz P\V;let r:=(2:F)^(499/1000*(b:F));let bK:=λ v:Fin n=>(1:F)+(if v∈D then 7 else 0)+(if v∈Qv P W then 8*r else 0);let m:(∑v:Fin n,bK v)<=2*((n-j:X):F):=by
    unfold bK;simp[aH,Sh,Su,aD];let g:=K (C (Qw q W om) (by unfold r;positivity:0<=8*r)) (QC h);let y:=K (P3 (aC (aO:D⊆fz P))) ((Z q).2.2.trans (C pp (Du n)));let t:=(bw h).2.2.1;let f:(j:F)<=b:=P3 om;rw[gX (aB (α:=F)|>.mp (by linarith:(j:F)<=n))];linarith[Du (α:=F) b]
   let e:=C (PB m (s:0<=(2:F)^(199/200*(l:F)+j))) (w0 P V W);rw[lS,Sx] at e;refine K (Q ?_) (K (ao (aJ ..) (λ v _ _=>by unfold bK r w Y Jk;split_ifs<;>positivity)) e)
   intro v hv;have⟨d,g,_⟩:=(Z hv).2;let f:#(insert v W∩D)=#(W∩D)+if v∈D then 1 else 0:=by
    split
    ·rw[show insert v W∩D=insert v (W∩D) by ext;simp;grind,dR (by simp[d])]
    rw[show insert v W∩D=W∩D by ext;simp;grind,hO]
   let B:=(2:F)^((l:F)/200);let o':1<=B:=Ll PA s;let y:(2:F)^(#(nb P v W):F)*8^(if v∈D then 1 else 0:X)<=bK v*B:=by
    unfold bK;by_cases m:v∈Qv P W
    ·have⟨bY,hv,v',a⟩:=QE q v W m
     let j':(#(nb P v W):F)<=499/1000*b+l/200:=by
      let k:=(Z i).2.2 bY hv ga;linarith[show(1000:F)*#(W∩bY)<=499*b+5*l by exact_mod_cast k,(aB (α:=F)).mpr (aC a)]
     let k:(2:F)^(#(nb P v W):F)<=r*B:=by unfold r B;rw[<-hN Ja];exact jv PA j'
     rw[aZ m];split<;>rw[fH] at k ⊢<;>norm_num<;>linarith[ak (by unfold r;positivity:0<=r) (K Pt o')]
    rw[Qx m,bA m];split<;>norm_num<;>linarith
   let a':(2:F)^#W=(2:F)^(199/200*(l:F)+j)*B:=by unfold B;rw[<-hN Ja,show 199/200*(l:F)+j+(l:F)/200=↑(l+j:X) by push_cast;ring,fH,u]
   unfold w;refine K (C (Qy P d) s) ?_;rw[a',f,cr];let j':=L y (w0 P V W);unfold w at j';let r':0<B:=Kp.trans_le o';field_simp;linarith)
  apply gs _ (s:0<(j:F)+1);refine K v (Et (L (ih om) s) ?_);let t:=bZ (Nat.cast:X->F) (fX n j);rw[ku,ku,nB] at t;rw[nB,iK,show 199/200*(l:F)*(j+1)+d (j+1)=(199/200*l+j:F)+(199/200*l*j+d j) by unfold d;rw[cG,cG,nB];ring,hN Ja (199/200*(l:F)+j) (199/200*l*j+d j)];field_simp;linarith[bZ (λ x:F=>x*((#V).choose l:F)) t]
lemma QI:(∑U∈QD b 0 b P ∅ with QH b P U,Y (J P U))<=1:=by
 apply eG _ (s:(0:F)<2^(2*b));let e:nu n b<=(2:F)^b:=by
  rw[h.mean];apply(fD (jX (Qz h).1 _) s).mp;rw[eX (Qz h).1,hL];linarith[QA h,h.big,C h.hi (Je h)]
 let g:=QG h q pp (l:=0) (V:=∅) (j:=b) om;let y:(∑U∈QD b 0 b P ∅,w P ∅ U)<=nu n b*2^b:=by simpa[nu,kz Ja.le,es,cY,dZ,aT] using g
 rw[PD,show 2*b=b+b by lia,cr,Sx];refine K ?_ (K y (C e s))
 refine K (Q ?_) (ao (aJ ..) (λ U _ _=>w0 P ∅ U));intro U x;let a:=(Z x).2.1;rw[show U\cC P=U∩fz P by ext;simp[cC]] at a;unfold w;rw[sdiff_empty,show(8:F)=2^3 by norm_num,<-lC];rw[<-cr];exact L (fT PA om) fp
lemma QM(a:V∈P)(y:499*b<=1000*l)(c:l+j=b)(t:1<=j):(∑W∈QD b l j P V,Y (J P W))<=O n (-98/100):=by
 let z:=pc q V a;let oo:(#V).choose l<=(b+1)^(j+1):=by
  rw[<-jV (om:l<=#V)];exact K (fd ..) (K (gv (om:#V<=b+1) _)
   (fT om om))
 have⟨x,w⟩:=Qz h;refine K (Q λ W _=>gy fp (fW nm:(1:F)<=8^#(W∩(fz P\V)))) (K (QG h q pp (j:=j) (V:=V) (l:=l) c.le) ?_);refine K (PB (C (bk (P3 oo) (P3 (fd n j)) (Du _) (Du _)) s) s) ?_;push_cast;unfold O;refine Jg ?_;rw[ko,fj,fj,hL,hL,hL,eX Ja,eX x,d,cG,nB]<;>try positivity
 let e:(j:F)+l=b:=by exact_mod_cast (om:j+l=b)
 let v:(1:F)<=j:=by exact_mod_cast t
 let u:(100:F)*j<=52*b:=by exact_mod_cast (om:100*j<=52*b)
 let p':0<=m 2:=lA PA;let r:=(QZ h).2.2.2;let g:m 2<=m n/1000:=by linarith[h.big,hI]
 let k:=QA h;let u':=bZ (λ z=>z*m 2) e;let i:121/100*m n<=(199/200*(l:F)+(j-1)/2)*m 2:=by linarith[h.big,C u p']
 linarith[h.big,L i (Kv.mpr v),C v (Je h),L r (Du j),L g (Du j),C v p']
omit q pp in
lemma QN:1+(n:F)*(b*O n (-98/100))<=O n (3/100):=by let q:(n:F)*(b*O n (-98/100))<=O n (21/1000):=JH h;linarith[YS h (a:=21/1000) (d:=3/100),show 1<=O n (21/1000) from Ll (QZ h).1 nm]
lemma QO:(∑U∈gU n b with QH b P U,Y (J P U))<=O n (3/100):=by
 let x:=(range b).filter λ l=>499*b<=1000*l;let S:=λ V:I n=>x.biUnion λ l=>QD b l (b-l) P V;let L:=(QD b 0 b P ∅).filter (QH b P);let m:(gU n b).filter (QH b P)⊆L∪P.biUnion S:=by
  intro U w;have⟨g,t⟩:=Z w;by_cases a:∀V∈P,1000*#(U∩V)<=499*b
  ·exact dG _ (DZ ⟨DZ ⟨by simpa using g,by simp,λ V v _=>by simpa using a V v⟩,t⟩)
  push Not at a;have⟨V,v,y⟩:=a;let l:#(U∩V)<b:=by by_contra! u;let e:U∩V=U:=aL aN ((Fc g).2.le.trans u);exact t.2 V v (by rw[<-e];exact cO)
  refine cF _ (Fn ⟨V,v,Fn ⟨_,DZ ⟨S4 l,y.le⟩,DZ ⟨by rw[kN l.le];exact g,rfl,?_⟩⟩⟩)
  intro W w d;let m:U∩W⊆U\V:=λ r z=>Fb ⟨(Fg z).1,Fq ((Z q).2.1 w v d) (Fg z).2⟩;let a:=aC m;rw[kH,cU V U,(Fc g).2] at a;lia
 let pos(U:I n):0<=Y (J P U):=fp;refine K (Yb m pos) (K (PG (QI h q pp) ?_) (QN h));have f{α:Type}(D:Finset α)(d:α->N n)(z:F) (a:∀i∈D,(∑U∈d i,Y (J P U))<=z):(∑U∈D.biUnion d,Y (J P U))<=#D*z:=by
  induction D using dH with
  |empty=>simp
  | @insert i D v ih=>
   rw[biUnion_insert,dR v];push_cast;rw[jq,PD,kV];exact K (Yb Pr pos) (PG (a _ (iZ ..)) (ih λ _ u=>a _ (kM u)))
 let pc':=cc (bw h).2.1 q;refine K (f P S _ ?_) (C (P3 pc') s);intro V v;let kc:#x<=b:=K (jG ..) (card_range b).le;refine K (f x (λ l=>QD b l (b-l) P V) _ ?_) (C (P3 kc) Jh);intro l i;have⟨j,y⟩:=Z i;have:=S3 j;exact QM h q pp v y om om
omit q pp
lemma QR(x:0<=p)(pp:p<=142/1000)(k):(∑G:E n,∑P,A b k p G P*QQ b (u b G) P)<=iE (E n)*O n (3/100):=by
 let g(P:N n):(∑G:E n,A b k p G P*QQ b (u b G) P)<=O n (3/100)*(∑G,A b k p G P):=by
  by_cases q:P∈Qa n b p
  case neg=>
   simp[A,a,Qb (bw h).2.1,q]
  let y:=C (QO h q pp) (St (s:=o) (λ G _=>@nn _ b k p P G));rw[Sx] at y;refine K ?_ (K (Q λ U _=>QP (bw h).2.1 x k q U) y);simp only[bv (s:=(o:Finset (E n)))]
  conv_rhs=>rw[fE]
  refine Q λ G _=>?_;let t:((gU n b).filter (QH b P)).filter (λ U=>U∈u b G)=(u b G).filter (QH b P):=by have:=Lu b G;grind
  simp only[<-bv,t,Su,aD,QQ,num];exact gN (cY ..)
 rw[fE];let z:=Q (s:=o) λ P _=>g P;rw[<-So] at z
 conv_rhs at z=>rw[fE]
 simp_rw[Qc _ _ x] at z;rw[Su,aD,kT,PE,cY] at z;exact z
lemma QS:2+((b:F)+1)^2+O n (3/100)<=O n (6/100)/2000∧(n:F)^2*O n (6/100)<=n*O n (109/100)-(n:F)^2:=by
 let a:((b:F)+1)^2<=O n (3/100):=JH h;let m:(n:F)^2*O n (6/100)<=n*O n (109/100)/2:=JH h;let u:(n:F)^2<=n*O n (109/100)/2:=JH h;exact⟨by linarith[YS h (a:=3/100) (d:=6/100),show 1<=O n (3/100) from Ll (QZ h).1 nm],la⟩
lemma QU(w:(dE b H).Nonempty)(d:¬DG b H P):(n:F)^2*O n (6/100)<=QT b H P:=by
 unfold QT;by_cases a:QQ b H P<=O n (6/100)
 ·let u:O n (109/100)<=Qm b H P:=by unfold Qm;by_contra! l;exact d ⟨by linarith,a⟩
  refine K (QS h).2 (fG ?_ (ak (bH _) (Du _)));exact K (kF (L u (Du n)) Pr) (Qr w P)
 exact eS (Kl (St λ _ _=>(Qo ..).1) (Du _)) (L (iV a) (bH _))
lemma QY(k:X)(y:F):pr n (λ G=>¬HalfGood b k y (u b G))<=1/1000:=by
 let x:=(Qz h).1;refine rare _ (QV b k (iy y)) ((n:F)^2*O n (6/100)/2) s (λ G=>St λ P _=>ak nn bn) ?_ ?_
 ·intro G i
  let H:=u b G;let p:=iy y;let r:=(n:F)^2*O n (6/100);let z:=zp b k (QW y).1 H;let l:(∑P with DG b H P,A b k p G P)<=1/2:=by
   change ¬ ZZ b k H p / 2<=∑P∈chosen b k y H,Lr (Mc b k P) at i;unfold A a;rw[<-bv,filter_comm];simp[<-lS];apply(bW z).mpr;exact Et (iV i) rg
  let m:=Qc b k (QW y).1 G;rw[<-gi o (DG b H)] at m;let t:1/2<=∑P with ¬DG b H P,A b k p G P:=by unfold H p at*;linarith
  refine K (gN (by ring:r/2=1/2*r)) (K (C t (by unfold r O;positivity)) ?_);rw[Sx]
  refine K (Q ?_) (ao (aJ ..) (λ P _ _=>ak nn bn));exact λ P g=>L (QU h ⟨G,DZ ⟨hR _,rfl⟩⟩ (Z g).2) nn
 have⟨g,pp⟩:=QW y;let a:=Qt (n:=n) (bw h).2.1 g k;let z:=QR h g pp k;unfold QV QT;simp[eV,aH];refine K (PG a (K ?_ (L z (bH (n:F))))) ?_
 ·exact gN (by simp[dZ (A ..) ((n:F)^2),<-So])
 linarith[L (QS h).1 (s:0<=iE (E n)*(n:F)^2)]
lemma Wb:2^20*((b:F)+1)^4<=Wa n:=JH h
lemma Wc(a:i=b∨i=b+1):nu n i<=O n x:=by
 rcases a with rfl|rfl
 ·exact h.mean.le
 exact K (nextNu h Pr h.mean.le) (jv (QZ h).1 la)
lemma Wd(u:#U<=b+1)(a:i<=b+1)(y:l<=b):(#(DH U i l):F)<=#(gU n i)*O n (-999/1000)^l:=by
 let k:(#U:F)*i<=1100*(b:F)*b:=by refine K (bk (P3 u) (P3 a) (Du _) (Du _)) ?_;push_cast;nlinarith[(QZ h).2.2.1]
 let s:=lL (R:=o) (t:=i) U (l:=l) (by rw[bB];have:=(QZ h).2.1;lia)
  (@Jh n (-999/1000)) (by rw[bB];exact K k (boundD h y))
 rw[jM] at s;exact K (P3 (aC λ V x=>
  DZ ⟨(Z x).1,(Z x).2.ge⟩)) s
variable(m':Wf r g' z)
include m'
lemma Wg(a:r<=l)(y:2*l<=b+1):x*m n+(l:F)*(-999/1000*m n)+d l*m 2<=z*m n:=by
 have⟨r4,_,k,_⟩:=m';let i:=Je h;let c:0<=m 2:=lA PA;unfold d;rw[cG];let j:(r:F)<=l:=by exact_mod_cast a
 let u:(r:F)<=4:=by exact_mod_cast r4
 let w:(l:F)*m 2<=11/10*m n:=by
  linarith[C (by exact_mod_cast y:2*(l:F)<=b+1) c,QB h,h.big,hI]
 let g:(r:F)*m 2<=m n/1000:=by linarith[C u c,hI,h.big]
 linarith[C h.hi i,C k i,L w (Kv.mpr j),L g (Du l),C j i,ak (Du r) i,ak (Du l) c]
lemma Wh(a:l+g'<=i)(bi:b<=i)(y:b+1<=2*l)(w:l< i):((i:F)-l+1)*m (b+1:F)+(i-l:F)*m n+(-d i+d l)*m 2<=z*m n:=by
 have⟨_,k,_,g⟩:=m';let t:=h.big;let c:0<=m 2:=lA PA;let x:=Je h;let u:(b:F)<=i:=by exact_mod_cast bi
 let e:=K (QA h) (C u c);let f:1<=(i:F)-l:=by linarith[show(l:F)+1<=i by exact_mod_cast w]
 let j:(g':F)<=(i:F)-l:=by linarith[show(l:F)+g'<=i by exact_mod_cast a]
 let r':(g':F)<=2:=by exact_mod_cast k
 let d':0<=(i:F)-l-g':=la;let q:149/100*m n<=((i:F)+l-1)*m 2/2:=by
  linarith[QA h,C (by exact_mod_cast y:(b:F)+1<=2*l) c,hI]
 let z':(g':F)*m 2<=m n/1000:=by linarith[C r' c,hI]
 unfold d;rw[cG,cG];let p:0<=(i:F)-l+1:=la;linarith[L (QZ h).2.2.2 p,L q d',L e (Du g'),L z' p,C j x,C f x,C g x]
lemma ly(j:#U<=b+1)(t:i=b∨i=b+1)(a:r<=l)(w:l< i)(y:l+g'<=i):#(DH U i l)*eo i l<=O n z:=by
 let v:0<=eo i l:=s;rcases jC (2*l) (b+1) with u|u
 ·refine K (C (Wd h j (om:i<=b+1) (om:l<=b)) v) ?_
  rw[eo,mul_mul_mul_comm,μeq];refine K (C (Wc h t) s) ?_;have:=Wg h m' a u;exact JH h
 refine K (C (We j (om:b<=i) w) v) ?_;unfold eo cx;have:=Wh h m' y om u w;rw[<-gX w.le] at this;exact JH h
lemma Wq(j:#U<=b+1){D:N n}(p:D⊆Wi n b)(u:∀V∈D,r<=#(V∩U)∧#(V∩U)<#V∧#(V∩U)+g'<=#V):(∑V∈D,Wj V*Wk U V)<=O n (z+1/1000):=by
 refine K (Wp p _ (((b:F)+1)*(Wa n*O n z)) ?_) ?_
 ·intro i hi
  let T:=D∩gU n i;let c(V)(v:V∈T):#V=i:=(Fc (Fg v).2).2;let t(V)(v:V∈T):#(V∩U)∈range (b+1):=by let y:=u V (Fg v).1;have:=c V v;exact S4 om
  rw[<-hH (g:=λ V=>#(V∩U)) t];refine K (b:=∑_∈range (b+1),Wa n*O n z) (Q ?_) si;intro l _;let R:=T.filter λ V=>#(V∩U)=l;by_cases a:R.Nonempty
  case neg=>
   change (∑V∈R,_)<=_;rw[T7 a,sum_empty];unfold Wa O;positivity
  have⟨V,v⟩:=a;have⟨k,w⟩:=Z v;let y:=u V (Fg k).1;rw[c V k,w] at y;let e:R⊆DH U i l:=by intro B d';exact DZ ⟨(Fg (Z d').1).2,(Z d').2⟩
  let q:=ly h m' j hi y.1 y.2.1 y.2.2;refine K (b:=∑_∈R,Wa n*eo i l) (gN (aX rfl ?_)) ?_
  ·intro x g
   rw[Wj,Wk,(Z g).2,c x (Z g).1,eo,aT]
  rw[Su,aD,dZ];exact L (K (C (P3 (aC e)) s) q)
   Jh
 exact JH h
omit m'
omit h in
lemma zw{D:N n}(m:D⊆gU n i):(∑V∈D,Wj V)=#D*(Wa n*cx i):=by rw[<-aD,<-Su];exact aX rfl λ V w=>by rw[Wj,(Fc (m w)).2]
lemma Wr:(∑V∈Wi n b,Wj V)<=O n (151/100+1/1000):=by
 simpa[Wk,d] using Wq h (um:Wf 0 0 (151/100)) (U:=∅) si Pr (by
  intro V v;have:=Wn.mp v;have:=(bw h).2.1;simp;exact P8 om)
lemma wx(u:U∈Wi n b)(g:N n)(w:F)(a:0<=w)(c:(2:F)^(#(T U∩y g))*2<=w*2^20):
 pr n (WD b (insert U g))<=pr n (WD b g)*(Wj U*w):=by
 let q:(#(T U):F)<=((b:F)+1)^4:=by
  rw[T,aP];exact_mod_cast K (fd ..) (K (gv (Wo u) _) (fT om (om:2<=4)))
 rw[cY];refine K (WE b U g) (C (K (C (bk c q (Du _) s) dl) ?_) s);unfold Wj;linarith[C (L (Wb h) a) (cE #U).le]
lemma WF(u:U∈Wi n b)(q:N n)(c:#(T U∩y q)<=12):pr n (WD b (insert U q))<=Wj U*pr n (WD b q):=by simpa[cY] using wx h u q 1 Pt (by rw[<-iK,PD];exact fT PA om)
omit h in
lemma wt0(n b:X):pr n (WD b (∅:N n))=1:=by rw[show WD b (∅:N n)=(λ _=>True) by funext;simp[WD]];simp[pr,Fintype.card_ne_zero]
lemma WH(u:U∈Wi n b)(v:V∈Wi n b):pr n (λ G=>Wv b G U∧Wv b G V)<=Wj U*(Wj V*Wk U V):=by
 let w:=K Pt (Wm U V);let i:=wx h v {U} _ w (by
  rw[show y ({U}:N n)=T U by simp[y],Wu,Wk,d,T,aP,fH];gcongr;norm_num)
 refine K (DM ?_) (K i (C ?_ (ak Wl w)))
 ·rintro G ⟨e,f⟩;simp[WD,e,f]
 simpa[wt0] using WF h u ∅ (by simp[y])
lemma WL(m:Wf 4 g' z)(w:i=b∨i=b+1){t:F}(q:nu n i<=O n t)(c:t+z+1/1000<=0-1/100):pr n (WJ b i g')<=1/1000:=by
 let x:=λ(U:I n)(G:E n)=>U∈M b G∧∃V∈M b G,V≠U∧4<=#(V∩U)∧#(V∩U)+g'<=#V;let e:Wa n*O n t*O n (z+1/1000)<=1/1000:=by have:=C c (Je h);exact JH h
 let a:(∑U∈gU n i,Wj U)<=Wa n*O n t:=by refine K ?_ (L q Jh);rw[zw (i:=i) Pr,<-μeq,dZ]
 refine K (DK (gU n i) _ x ?_) (K ?_ (K (C a
  Jh) e))
 ·rintro G ⟨U,u,j,l⟩
  exact⟨U,Fd ⟨bT _,j⟩,u,l⟩
 rw[Sx];refine Q λ U y=>?_;let D:=(Wi n b).filter λ V=>4<=#(V∩U)∧#(V∩U)<#V∧#(V∩U)+g'<=#V;let u:U∈Wi n b:=Wn.mpr (by rw[(Fc y).2];exact w);let g:=Wq h m (Wo u) (aJ ..:D⊆Wi n b) (λ _ v=>(Z v).2);refine K (DK D _ (λ V G=>Wv b G U∧Wv b G V) ?_) (K ?_ (L g (@Wl _ U)))
 ·rintro G ⟨j,V,v,d,t,p'⟩
  exact⟨V,DZ ⟨(Ww v).1,t,Wx j v d,p'⟩,Ww j,Ww v⟩
 rw[So];exact Q λ _ v=>WH h u (Z v).1
lemma WM:pr n (λ G=>¬WI b G)<=2/1000:=by
 let a:=WL h (um:Wf 4 2 (-198/100)) (Or.inl rfl) h.mean.le (by linarith[h.hi])
 let c:=WL h (um:Wf 4 1 (-99/100)) (Or.inr rfl)
  (nextNu h Pr h.mean.le) (by linarith[h.hi])
 refine K (DM ?_) (K (DN ..) (K (PG a c) nm));intro G u;unfold WI at u;push Not at u;have⟨U,j,V,v,d,w⟩:=u;rcases Wn.mp (Ww j).1 with e|e
 ·left
  refine⟨U,j,e,V,v,d,w,?_⟩;rcases Wn.mp (Ww v).1 with f|f
  ·exact Et (WB j v d e f) f.symm
  let t:=Wx v j d.symm;rw[cU] at t;lia
 exact Or.inr ⟨U,j,e,V,v,d,w,Wx j v d⟩
lemma WP{T:N n}(g:WI b G)(r:T⊆M b G)(a:#T<=5∨WN b G):pr n (WD b T)<=∏V∈T,Wj V:=by
 induction T using dH with
 |empty=>simp[wt0]
 | @insert U T u ih=>
  let t:T⊆M b G:=K (fC ..) r;let i:=r (iZ ..);rw[dR u] at a;let d:#(T.filter (nA U))<=4:=by
   rcases a with l|l
   ·exact K (jG ..) om
   exact K (aC (jS _ t)) (K (l.2 U i) nm)
  rw[Xr u];exact K (WF h (Ww i).1 T (WO u (λ V v=>g U i V (t v) ga) d)) (L (ih t (a.imp_left (λ _=>om))) (@Wl _ U))
lemma WQ(T:N n)(p:E n->Prop)(y:∀G,p G->WI b G∧T⊆M b G∧(#T<=5∨WN b G)):pr n p<=∏V∈T,Wj V:=by
 by_cases a:∃G,p G
 ·have⟨G,t⟩:=a;have⟨g,r,m⟩:=y G t
  refine K (DM (B:=WD b T) λ G u V v=>Ww ((y G u).2.1 v)) (WP h g r m)
 rw[pr,show o.filter p=∅ from Gc.mpr λ G _ g=>a ⟨G,g⟩,dY,gE,zero_div];exact SN λ _ _=>Wl
lemma WS(D T:N n)(a:#T+j<=5):pr n (WR b j D T)<=(∏V∈T,Wj V)*(∑V∈D,Wj V)^j:=by
 induction j generalizing T with
 |zero=>
  rw[fY,PE];exact WQ h T (WR b 0 D T) λ _ u=>⟨u.1,u.2.1,Or.inl a⟩
 |succ j ih=>
  refine K (DK (D\T) _ (λ V=>WR b j D (insert V T)) ?_) ?_
  ·rintro G ⟨g,t,p⟩
   have⟨V,v⟩:=P8 (om:0<#((M b G∩D)\T));have⟨v',d⟩:=Fa v;refine⟨V,Fb ⟨(Fg v').2,d⟩,g,iH (Fg v').1 t,?_⟩;rw[show(M b G∩D)\insert V T=((M b G∩D)\T).erase V from ga,eB v];lia
  rw[iK,<-aT,So];let s:0<=(∏V∈T,Wj V)*(∑V∈D,Wj V)^j:=ak (SN λ _ _=>Wl) (iL (St λ _ _=>Wl) _);refine K (Q ?_) (ao aO
   λ V _ _=>ak s (@Wl _ V))
  intro V v;let d:V∉T:=(Fa v).2;refine Et (ih (insert V T) (by rw[dR d];lia)) ?_;rw[Xr d];ring
lemma WXc(u:#U<=b+1):(∑V∈WX b U,Wj V*Wk U V)<=O n (-484/1000):=by
 let e:=Wq h (um:Wf 2 1 (-485/1000)) u (aJ ..:WX b U⊆Wi n b)
  λ V v=>by let y:=(Z v).2;exact⟨y.1,y.2,y.2⟩
 exact K e (jv (QZ h).1 nm)
lemma WT:pr n (λ G=>¬WN b G)<=3/1000:=by
 let D:=@WX n b;let g:=λ G:E n=>∃U∈Wi n b,WR b 4 (D U) {U} G;let t:pr n g<=1/1000:=by
  let a:O n (151/100+1/1000)*O n (-484/1000)^4<=1/1000:=JH h;refine K (DK (Wi n b) _ (λ U=>WR b 4 (D U) {U}) (λ _ u=>u)) (K ?_ (K (C (Wr h) s) a));rw[Sx];refine Q λ U u=>?_;let c:=WXc h (Wo u);let z:=WS h (D U) {U} (j:=4) si;rw[Gs] at z;exact K z (L (kI (St λ _ _=>Wl) (K (Q (λ V _=>gy (@Wl _ V) (Wm U V))) c) _) (@Wl _ U))
 refine K (DM ?_) (K (DN ..) (K (PG (WM h) t) nm));intro G z;by_cases c:WI b G
 ·right
  let m:¬∀U∈M b G,#((M b G).filter (nA U))<=3:=λ l=>z ⟨c,l⟩;push Not at m;have⟨U,u,t⟩:=m;refine⟨U,(Ww u).1,c,S6 u,K (t:4<=_) ?_⟩;apply aC;intro V v;have⟨j,d,a⟩:=Z v;exact Fb ⟨Fh ⟨j,DZ ⟨(Ww j).1,a,Wx u j d⟩⟩,λ e=>d (Fs e)⟩
 exact Or.inl c
lemma WW(D:N n){w:I n->F}(p:∀V,0<=w V):(∑G,WU b D w G)<=iE (E n)*Lr (∑V∈D,Wj V*w V):=by
 let e(G:E n):WU b D w G=∑T∈D.powerset,if WN b G∧T⊆M b G then ∏V∈T,w V else 0:=by
  unfold WU;split
  next u=>
   simp only[u,jF,<-bv,Gp];rw[show D.powerset.filter (λ T=>T⊆M b G)=(D∩M b G).powerset by
    ext;simp only[ac,gw,gK]]
  next u=>simp[u]
 let y:(∏V∈D,(1+Wj V*w V))<=Lr (∑V∈D,Wj V*w V):=by rw[my];refine Gn (λ V _=>dX Pt (ak Wl (p _))) ?_;intro V _;rw[kV];exact fg _
 refine K ?_ (L y (Du _));simp_rw[e];rw[fE,Gp,So];refine Q λ T _=>?_;let z:=WQ h T (λ G=>WN b G∧T⊆M b G) λ _ u=>⟨u.1.1,u.2,Or.inr u.1⟩;rw[pr,WC (λ G:E n=>WN b G∧T⊆M b G)] at z;let t:=(bW (s:(0:F)< iE (E n))).mp z;rw[<-bv,Su,aD,Xt];exact Et (C t (show 0<=∏V∈T,w V from SN λ _ _=>p _)) rg
lemma Re:pr n (λ G=>WN b G∧O n (56/100)<∑U∈iA b (u b G),Y (J (u b G) U))<=1/1000:=by
 let f:=λ G:E n=>∑U∈gU n b,cx b*WU b (WX b U) (WY U) G;let a(U:I n)(G:E n):0<=cx b*WU b (WX b U) (WY U) G:=ak dl (WV _ _ (WZ _) _);let x:=(Qz h).1;refine rare _ f (O n (56/100)*O n (96/100)) s (λ G=>St λ U _=>a U G) ?_ ?_
 ·rintro G ⟨g,q⟩
  refine K (C q.le Jh) ?_;rw[Sx];refine K (Q ?_) (ao (K (aJ ..) aO) λ _ _ _=>a _ G);intro U j;let T:=WX b U∩M b G;let k:=λ V:I n=>(#(V∩U)).choose 2;let a:=O n (48/100);let z:1<=a:=Ll (QZ h).1 nm;let x:=(Qz h).1;let t:O n (96/100)=a^2:=by unfold a O;rw[sq,<-hN x];norm_num
  let e:#(aI U∩y (u b G))<=∑V∈T,k V:=by
   refine uo (WA (bw h).2.1 G) λ V v t=>Fh ⟨DZ ⟨(Ww v).1,t,?_⟩,v⟩;let a:=Tq j;have:=Wn.mp (Ww v).1;let i:V=U->False:=by
    rintro rfl;exact(Fa (Z j).1).2 (DZ ⟨hR _,a,(iq G _).mpr (Wy (Ww v) a)⟩)
   grind[aL,cO,aN,aC]
  let l:=Rc T k (K (Z j).2 e);let d:Y (J (u b G) U)<=cx b*2^(∑V∈T,k V):=by rw[fS (Tq j)];exact Wt (fT PA e)
  rw[t,WU,aZ g];refine K (bk d (fT z l) (bH _) s) ?_;rw[aT,<-lU,<-lU,<-Xt];refine L (Gn (λ V _=>ak s (iL la _)) ?_) dl;intro V v;let i:Wk U V=2^k V:=by simp[Wk,k,OMA.S_erdos_1156.d]
  rw[WY,i];refine eS Pt (L ?_ s);split
  ·rw[t]
   exact K (fT z (gC ..)) (ej Jh)
  next w=>
   rw[hO];let r:k V<=1:=cH _ (om:#(V∩U)<=2);exact Et (fT z (K (eK ..) r)) (jO _)
 let p:nu n b*Lr 1<=O n (56/100)*O n (96/100)/1000:=by
  rw[h.mean];exact JH h
 unfold f;rw[fE];refine K (b:=∑_∈gU n b,cx b*(iE (E n)*Lr 1)) (Q ?_) ?_
 ·intro U j
  rw[<-So];refine L (K (WW h _ (WZ U)) (L (Dd.mpr ?_) (Du _))) dl;let z:#U<=b+1:=by rw[(Fc j).2];lia
  let e:=WXc h z;let T:=(WX b U).filter λ V=>3<=#(V∩U);let g:=Wq h (um:Wf 3 1 (-99/100)) z
   (K (aJ ..) (aJ ..):T⊆Wi n b) (λ V v=>by
    let i:=(Z (Z v).1).2;exact⟨(Z v).2,i.2,i.2⟩)
  have k{a d:F}(m:a+d<= -1/1000):O n a*O n d<=1/2:=by
   refine K (YT h m) ?_;let r:=YS h (by norm_num:-(1:F)/1000+1/1000<=0);rw[show O n 0=1 by simp[O]] at r;linarith
  let v:=PG (K (C e (@Jh n (48/100)))
   (k nm)) (K (C g (@Jh n (96/100))) (k nm))
  unfold T at v;simp only[Sx,bv (s:=WX b U),add_halves] at v;rw[<-aH] at v;exact K (gN (aX rfl λ V _=>by unfold WY;split<;>ring)) v
 rw[Su,aD,<-aT,μeq];linarith[L p (Du (iE (E n)))]
lemma Rg(v:Fin n):(∑V∈Rf b v,Wj V)<=2*(Wa n*(((b:F)+1)/n)*O n x):=by
 let a:=(Qz h).1;refine Wp (aJ ..) _ _ (λ i g=>?_);let z:=((b:F)+1)/n;let t:=lL (R:=o) (t:=i) {v} (l:=1) (by rw[bB];have:=(QZ h).2.1;lia)
  (by unfold z;positivity:0<=z) (by
   rw[bB,gj,kj,PD,kA];unfold z;rw[bI _ a.ne'];exact_mod_cast (om:i<=b+1))
 rw[jM,jO] at t;let S:=Rf b v∩gU n i;let q:(#S:F)<=#(gU n i)*z:=by refine K (P3 (aC ?_)) t;intro V m;have⟨w,j⟩:=Fg m;exact DZ ⟨j,P9 ⟨v,Fh ⟨(Z w).2,jy _⟩⟩⟩
 rw[zw (i:=i) cO];refine K (C q s) (K ?_ (L (Wc h g) s));rw[<-μeq];unfold z;exact gN rg
lemma Rj:2*(Wa n*(((b:F)+1)/n)*O n x)+m n+m 1000<=Ri n b x*m 2:=by
 have⟨a,g⟩:=Qz h;let r:0<Ri n b x:=s;let i:2*(Wa n*(((b:F)+1)/n)*O n x)<=Ri n b x/10:=by
  unfold Ri Rh;have:=C (fy 0 (x-1)) (Je h);have:=Jc 10;exact JH h
 let q:(b:F)+1<=Ri n b x/10:=by
  unfold Ri Rh;have:=C (fO 0 (x-1)) (Je h);have:=Jc 10;exact JH h
 let z:m n<=(b:F)+1:=by linarith[h.big,QA h,L hI.le g.le]
 linarith[h.big,Jc 1000,L gG.le r.le]
lemma Rk(G:E n)(v):num (y (u b G)) (λ e=>v∈e)<=(#(Rf b v∩M b G):F)*((b:F)+1)^2:=by
 let q:=Rf b v∩M b G;let a:(y (u b G)).filter (λ e=>v∈e)⊆y q:=by
  refine K (jS _ (WA (bw h).2.1 G)) ?_;unfold y q Rf M T;exact ga
 let i:#(y q)<=#q*(b+1)^2:=ds λ _ t=>Wo (Ww (Fg t).2).1;unfold num;rw[WC (λ e:I n=>v∈e)];let z:=(aB (α:=F)).mpr (K (aC a) i);push_cast at z;exact z
lemma Rl:pr n (λ G=>WN b G∧∃v,¬vg b x G v)<=1/1000:=by
 let a:=λ v:Fin n=>WU b (Rf b v) (λ _=>1);let t:=Lr (Ri n b x*m 2);let l:=(Qz h).1;let p(v)(G):0<=a v G:=WV _ _ (λ _=>Pt) _;refine rare _ (λ G=>∑v,a v G) t (iB _) (λ G=>St λ v _=>p v G) ?_ ?_
 ·rintro G ⟨g,v,q⟩
  refine K ?_ (gD (f:=λ i=>a i G) (λ i _=>p i G) (hR v));let j:Ri n b x<=(#(Rf b v∩M b G):F):=(bW s).mpr (K (iV q) (Rk h G v));unfold a WU t;rw[aZ g,kB,one_add_one_eq_two];rw[<-Lk Ja,<-Lp,Lk Ja];exact Dd.mpr (C j (lA PA))
 rw[fE];refine K (b:=∑_v:Fin n,(iE (E n):F)*(1/1000/n*t)) (Q ?_) (by rw[Su,aD,bB];field_simp;exact Pr);intro v _;let e:=WW h (Rf b v) (w:=λ _=>1) (λ _=>Pt);simp[PE] at e;refine K e (L ?_ (Du _));let r:=Dd.mpr (by linarith[Rg h v,Rj h]:(∑V∈Rf b v,Wj V)+m n+m 1000<=Ri n b x*m 2);rw[lB,lB,Lk l,Lk nm] at r;unfold t;field_simp;linarith
lemma Rm:pr n (λ G=>¬LocalB b (x-1) (u b G))<=5/1000:=by
 refine K (DM ?_) (K (DN ..) (K (PG (WT h) (K (DN ..) (PG (Rl h) (Re h)))) nm))
 intro graph bad
 by_cases good : WN b graph
 · right
   by_cases every : ∀ vertex, vg b x graph vertex
   · right
     refine ⟨good,lt_of_not_ge fun small => bad ⟨every,small⟩⟩
   exact Or.inl ⟨good,not_forall.mp every⟩
 exact Or.inl good
lemma Tx(u:#U=b){D:N n}(j:D⊆Th b H U)(m:Wf r 1 z)(g:∀V∈D,r<=#(V∩U)):(∑V∈D,Y (Ta H U V))<=O n (z+1/1000):=by
 let y(V)(v:V∈D):V∈eF b H:=(Z (j v)).1;let c:=Wq h m (U:=U) om (D:=D)
  (λ V v=>Wn.mpr (Or.inl (Tp (y V v)))) (λ V v=>by
   let i:=Tp (y _ v);let d:=(Z (j v)).2.1;let l:#(V∩U)<#V:=by by_contra! q;let k:V∩U=V:=aL aN q;exact d (aL (by rw[<-k];exact cO) om)
   exact⟨g _ v,l,l⟩)
 refine K (Q ?_) c;intro V v;let a:=ij H V U;rw[Ta,Ts,Wj,Tp (y _ v),Wk,d,fH];let t:(2:F)<=Wa n:=by let b':(1:F)<=((b:F)+1)^4:=fW si;linarith[Wb h]
 exact bk (K (Tv (y _ v)) (C t dl)) (fT PA a) s s
lemma Ty:0<B n:=jX (Qz h).1 _
lemma Tz:B n<=1/10000:=JH h
lemma TA:B n<=1:=by linarith[Tz h]
lemma TB:B n^2<=B n:=by nlinarith[Tz h,Ty h]
lemma TD(u:#U=b)(H:N n):(∑V∈Th b H U,Y (Ta H U V))<=B n:=K (Tx h u Pr (um:Wf 2 1 (-485/1000)) (λ V v=>Tw (Z v).2.2)) (jv (QZ h).1 nm)
lemma TE(u:#U=b)(H:N n):(∑V∈Ti b H U,Y (Ta H U V))<=B n^2:=by rw[TC];exact K (Tx h u (aJ ..) (um:Wf 3 1 (-99/100)) (λ V v=>(Z v).2)) (jv (QZ h).1 nm)
lemma TG:Tf n<=B n^2:=by rw[TC];exact jv (QZ h).1 nm
variable(w:Tg H f)
include w
lemma TJ(t:S⊆J H o)(a:#S<=b.choose 2):|qp f S-Y S|<=B n^2*Y S:=by
 let u:(#S:F)<=(b:F)^2:=by exact_mod_cast K a (fd ..)
 let y:2*#S*Tf n<=B n^2:=K (C (show 2*(#S:F)<=2*(b:F)^2 from la) (show 0<=Tf n from Jh)) (JH h);let g:0<=(#S:F)*Tf n:=s;let E(z:F):Lr (#S*z)*Y S=∏_e∈S,Lr z/2:=by rw[kB,mA,<-Lp,div_eq_mul_one_div _ ((2:F)^#S)];rfl
 let q:qp f S<=Lr (#S*Tf n)*Y S:=by rw[E];exact Gn (λ _ _=>(RK _).le) λ i v=>(TH (w i (t v))).2
 let m:Lr (-(#S*Tf n))*Y S<=qp f S:=by rw[<-mH,E];exact Gn (λ _ _=>by positivity) λ i v=>(TH (w i (t v))).1
 let i:=TI (show(#S:F)*Tf n<=1/2 by linarith[TB h,Tz h]);rw[cK g] at i;let p:=@fp _ S;rw[Ld];constructor
 ·linarith[C y p,C (fg (-(#S*Tf n))) p,C g p]
 linarith[C i p,C y p]
lemma TK(s:S⊆J H o)(a:#S<=b.choose 2):qp f S<=2*Y S:=by linarith[(Fe (TJ h w s a)).2,C (K (TB h) (TA h)) (@fp _ S)]
lemma TL(a:e∈J H o):|Rq (f e)-1/2|<=B n^2:=by let k:=TJ h w (S6 a) (by rw[gj];exact fF (bw h).2.1);simp[qp,Y,Jk] at k;linarith[bH (B n)]
omit w
lemma TN(v:e∈T o):(∑_∈TM b e,cx b)=bS n b:=by
 let en:#e=2:=(Fc v).2;let bn:=(bw h).2.1;let a:#(TM b e)=(n-2).choose (b-2):=by
  let c:#(TM b e)=#((o\e).powersetCard (b-2)):=by
   refine card_bij' (λ V _=>V\e) (λ W _=>W∪e) ?_ ?_ ?_ ?_
   ·simp[jB,TM,T,gU,en];grind[dV]
   ·intro W p
    have⟨t,r⟩:=Fc p;let g:Disjoint W e:=Fr λ i u=>(Fa (t u)).2;exact DZ ⟨Fd ⟨bT _,by rw[cQ g,en,r];lia⟩,Fd ⟨gP,en⟩⟩
   ·exact λ V p=>jL (Fc (Z p).2).1
   intro W p;let t:=(Fc p).1;grind
  rw[c,aP,dV (bT _),bB,en]
 rw[Su,aD,a,bS,nu,d,d];let dn:0<(n.choose 2:F):=P7 (fF (by have:=(QZ h).2.1;lia));let q:=bZ (Nat.cast:X->F) (hZ bn:n.choose b*b.choose 2=n.choose 2*(n-2).choose (b-2));rw[ku,ku] at q;apply(eq_div_iff dn.ne').mpr;unfold cx d;linarith[bZ (λ z:F=>z*(2:F)^(-(b.choose 2:F))) q]
lemma TO:bS n b<=B n:=by
 let u:=(bw h).1;let v:(n:F)^2/4<=d n:=by rw[d,cG];nlinarith
 let w:d b<=(b:F)^2:=by unfold d;exact_mod_cast fd b 2
 have⟨a,m⟩:=Qz h;rw[bS,h.mean];refine K (PB (L w (@Jh n x)) (Du _)) (K (PC s s v) ?_);exact JH h
lemma TQ(v:e∈J H o):(∑_∈RQ b H e,cx b)<=B n:=K (ao (λ _ u=>TP u) (λ _ _ _=>dl))
  ((TN h (Fa v).1).le.trans (TO h))
include w
lemma TV(u:U∈RQ b H e):qp f ((J H U).erase e)<=8*cx b:=by let v:=TK h w (TT H e U) (TU H e (Tp (Z u).1));linarith[TS u]
lemma TW(e):(∑U∈RW b H e,qp f (J H U))<=2*Tk b H e:=by rw[Tk,So];exact Q λ U u=>TK h w (RU H U) (Tr (Tq (Z u).1))
lemma fq{T:N n}(t:T⊆gY b H)(U:I n):(∑V∈T,qp f (Ta H U V))<=2*∑V∈T,Y (Ta H U V):=by rw[So];refine Q λ V v=>TK h w (K aO (RU H V)) (K (aC aO) (Tr (To (t v))))
lemma Yc(a:#V=b):(∑W∈Ya b H V,qp f (Ta H V W))<=2*(B n+Tj b H V):=by refine K (fq h w (aJ ..) V) (L (K (Yb ?_ (@Tl _ H V)) (PG (TD h a H) Pr)) Pq);unfold Th eF;exact ga
omit w
lemma qa(u:U∈RQ b H e):(∑V∈Ye b H e U,Y (Ta H U V))<=B n:=K (ao (λ _ v=>Yf v) (λ _ _ _=>Tl)) (TD h (Tp (Z u).1) H)
lemma Yv(u:U∈RQ b H e):0<=Yq b H e U∧Yq b H e U<=B n:=⟨St λ _ _=>ak Tl (by split<;>norm_num),K (Q λ _ _=>eT Tl (by split<;>norm_num)) (qa h u)⟩
lemma YA(d:e∈J H o):0<=Yx b H e∧Yx b H e<=4*B n:=by
 constructor
 ·exact St λ U u=>ak fp
   (Kv.mpr ((Yv h u).2.trans (TA h)))
 refine K ?_ (L (TQ h d) nm);rw[So];exact Q λ _ u=>K (eT fp
  (eD _ (Yv h u).1)) (TS u)
lemma YH(d:e∈J H o):|bS n b-Yx b H e/2|<=B n^2+4*YG b H e:=by
 let q:=TM b e;let W:=λ U=>Y ((J H U).erase e)*(1-Yq b H e U);let l:Yx b H e=∑U∈q,if U∈RQ b H e then W U else 0:=by rw[<-bv,eH,T8 (show RQ b H e⊆q from λ _ u=>TP u)];rfl
 let s:=K (TN h (Fa d).1).le (TO h);rw[l,<-TN h (Fa d).1,lS,<-bC];refine K (Kf ..) (K ?_
  (PG (by rw[sq];exact L s (Ty h).le:B n*(∑_∈q,cx b)<=B n^2)
   Pr))
 unfold YG;rw[bv,So,So,<-aH];refine Q λ U u=>?_;let c:=cE b;let i:=ak (Ty h).le c.le;let v:#U=b:=(Fc (Z u).1).2;by_cases g:Disjoint (T U) (y H)
 ·let p:U∈RQ b H e:=by
   let t:U∈gY b H:=by refine Fb ⟨(Z u).1,?_⟩;exact λ j=>Fq g (Z u).2 (Fn ⟨U,j,(Z u).2⟩)
   refine DZ ⟨Fb ⟨t,?_⟩,Fb
    ⟨(Z u).2,(Fa d).2⟩⟩
   simp[iA,R5 g]
  let t:=Yv h p;simp[aZ p,bA (not_not.mpr g),W,TR (Z u).2,J,cj g,<-fS v];rw[Ld];constructor<;>linarith[C t.1 c.le,C t.2 c.le]
 rw[aZ g];by_cases p:U∈RQ b H e
 ·let z:=Yv h p
  let a:W U<=4*cx b:=K (eT fp
   (eD _ z.1)) (TS p)
  let t:0<=W U:=ak fp (Kv.mpr (K z.2 (TA h)));rw[aZ p,Ld];constructor<;>linarith
 rw[bA p,Ld];constructor<;>linarith
lemma rr(H:N n)(D:N n)(f:I n->F)(t:D⊆gY b H)(p:∀V,0<=f V):
 (∑U∈eF b H,Y (J H U)*∑V∈D with V≠U∧RY H (J H U) V,Y (Ta H U V)*f V)<=B n*∑V∈D,Y (J H V)*f V:=by
 simp only[So];simp only[bv];rw[fE];simp only[<-bv];refine Q λ V v=>?_;let a:=C (TD h (To (t v)) H) (ak (@fp _ (J H V)) (p V));rw[Sx] at a;refine K (Q ?_) (K (ao ?_ (λ U _ _=>ak Tl (ak fp (p _)))) a)
 ·intro U _
  simp only[Ta,Ts,cU (J H U) (J H V)];exact gN rg
 simp only[Th,RY,cD,ac,jB];grind
lemma YO(H:N n):(∑U∈eF b H,Y (J H U)*Tj b H U)<=B n*xi b H:=by let e:=rr h H (iA b H) (λ _=>1) (aJ ..) (λ _=>Pt);simp only[PE] at e;refine K (gN (aX rfl λ U u=>?_)) e;unfold Tj;congr 2;ext;have:=(Fa u).2;grind
lemma YU:d b<=O n (1/1000):=K (by unfold d;exact_mod_cast fd b 2:d b<=(b:F)^2) (JH h)
lemma YW(t:xi b H<=O n (56/100)):(∑e∈J H o,Tk b H e)<=O n (57/100)∧(∑e∈J H o,Yy b H e)<=4*O n (57/100):=by
 let q:d b*O n (56/100)<=O n (57/100):=K (C (YU h) Jh) (YT h);let a:=K (L t (show 0<=d b from Du _)) q;refine⟨K (YK _ _ _ (λ _ u=>Tq u) (λ _=>fp)) a,K (YK _ (eF b H) (λ U=>Y (J H U)*Ys b H U) (λ _ u=>Tp u) (λ _=>ak fp (K (bH _) (Yu ..)))) ?_⟩;let m:nu n b*B n^2<=O n (56/100):=by rw[h.mean];exact JH h
 refine K ?_ (by linarith[a,K (L m (show 0<=d b from Du _)) q]:d b*(2*(nu n b*B n^2)+2*xi b H)<=4*O n (57/100))
 refine L ?_ (Du _);unfold Ys;simp only[eV,aH];rw[<-Sx];let g:(∑U∈eF b H,Y (J H U))<=2*nu n b:=by
  rw[<-μeq,<-aD,<-Su,So];exact K (Q λ _ u=>Tv u) (ao (K aO aO) (λ _ _ _=>ak Pq dl))
 let y:=K (YO h H) (dQ (show 0<=xi b H from St λ _ _=>fp) (TA h));let z:(∑U∈eF b H,Y (J H U)*Yr b H U)<=xi b H:=K (rr h H (eF b H) (Tj b H) aO (λ _=>Tm)) (K (L y (Ty h).le) (dQ (show 0<=xi b H from St λ _ _=>fp) (TA h)));linarith[C g (bH (B n))]
lemma Pj:Le2 n^6/n<=Tf n:=by
 let a:=(Qz h).1;let l:0<Le2 n:=by linarith[(dN h.big).1]
 let b':Le2 n<=b+1:=by linarith[h.bL.1]
 have:=gL l b';exact JH h
lemma Pk:Tf n*(O n (3/5)+O n 2*Tf n^2)<=err n/10000:=by
 let t:0< m n:=by linarith[h.big]
 let a:O n 2*Tf n^2<=O n (3/5):=JH h;let d:10000*(Tf n*(O n (3/5)+O n 2*Tf n^2))*m n<=1:=by
  suffices 20000*(Tf n*O n (3/5))*m n<=1 by linarith[C (L a (show 0<=Tf n from Jh)) t.le]
  have:=gL t h.small.2.2.1;let u:m (aV n)=1/1000*m n:=eX (Qz h).1 _;have:=Jc 20000;exact JH h
 rw[err,mM (bV nm (by linarith[h.big]))];exact(dC nm).mpr ((dC t).mpr la)
include c w
lemma TX(d:e∈J H o):RT b H f e<=8*B n:=by rw[Td c];refine K ?_ (L (TQ h d) (nm:(0:F)<=8));rw[So];exact Q λ _ u=>K (eT RM (RD c)) (TV h w u)
lemma TY(d:e∈J H o):|RS b H f e-Rq (f e)|<=8*B n+2*Tk b H e:=by
 let y:=Fe (K (RX c d f) (TW h w e));let p:0<=RT b H f e:=Ry;rw[Ld];constructor<;>linarith[y.1,y.2,K (dQ p (RL (f e)))
  (TX h c w d),ak (RK (f e)).le p,Ty h]
omit h c w in
lemma XX{q z m k d l r:F}(g:|q-d|<=r*d)(a:0<=z)(b:z<=1)(w:0<=d)(y:|z-m*k|<=l):
 |q*z-m*(d*k)|<=d*(l+r):=by
 rw[show q*z-m*(d*k)=d*(z-m*k)+(q-d)*z by ring]
 refine K (abs_add_le ..) ?_;rw[lG,lG,cK w,cK a];linarith[L y w,K (eT (fI (q-d)) b) g]
omit h w in
lemma rv:D b H f (λ R=>e∉R)=1-RS b H f e:=RV f _ c
lemma Yh(s:e'∈J H V)(d:e≠e'):
 |D b H f (λ R=>e∉R∧e'∉R)-(1-RS b H f e)/2|<=10*B n+2*Tj b H V:=by
 let y:=RU H V s;let j(P:N n->Prop)(g:∀R,P (R∪{e'})->P R):D b H f (λ R=>e'∈R∧P R)<=Rq (f e')*D b H f P:=by
  let a:=Rx c (S6 y) f P;simp only[dJ,qp,Gs] at a;rw[a];exact L (RC λ R _ t=>g R t.2) (RK _).le
 let a:=j (λ R=>e∉R) (by simp[d]);let t:=j (λ R=>e∈R) (by simp[d])
 let q:Tk b H e'<=Tj b H V:=by
  refine K (Q ?_) (ao ?_ (λ _ _ _=>Tl))
  ·exact λ _ _=>Tu aO
  exact λ W z=>DZ ⟨(Z z).1,cD.mpr ⟨e',(Z z).2,s⟩⟩
 let z:=RF b H f (λ R=>e'∈R) (λ R=>e∈R);let r:=RF b H f (λ R=>e∉R) (λ R=>e'∈R);rw[show(λ R:N n=>e∉R∧e'∈R)=(λ R=>e'∈R∧e∉R) by funext;simp[nr]] at r
 let i:=eT (fI (Rq (f e')-1/2)) (RD (P:=λ R=>e∉R) (f:=f) c);let k:=(K i (TL h w y));rw[<-cK (Ry:0<=D b H f (λ R=>e∉R)),<-lG,rv c] at k;rw[rv c] at r a;let l:=(Fe (TY h c w y)).1;unfold RS at*;rw[Ld];constructor<;>linarith[Fe k,Ty h,TB h,@Tm _ b H V]
omit c in
lemma Yo(j:U∈RQ b H e)(v:V∈Ye b H e U):
 (∑W∈(Ye b H e U).erase V,qp f (Ta H U W\Ta H U V))<=8*B n:=by
 let a:(∑W∈(Ye b H e U).erase V,Y (Ta H V W))<=B n+B n:=by
  rw[<-gi _ (RY H (J H V))];refine PG (K (ao ?_ (λ _ _ _=>Tl))
   (TD h (Tp (Z v).2.1) H)) (K ?_ (qa h j))
  ·intro W w
   have⟨z,s⟩:=Z w;have⟨d,t⟩:=Fo z;exact DZ ⟨(Z t).2.1,d,s⟩
  refine K (Q ?_) (ao (K (aJ ..) (fV ..)) (λ _ _ _=>Tl));intro W w;let u:Disjoint (J H W) (J H V):=not_not.mp (Z w).2;rw[Ta,cj u];exact Tu aO
 refine K (b:=∑W∈(Ye b H e U).erase V,4*Y (Ta H V W)) (Q ?_) (by rw[<-So];linarith)
 intro W g;let i:=(Fo g).2;have⟨s,_,y,_⟩:=Yg i;let k:Ta H U W\Ta H U V⊆J H W:=K aO aO;refine K (TK h w (K k (RU H W)) (K (aC k) (Tr (Tp (Z i).2.1)))) ?_;let q:Y (Ta H U W\Ta H U V)<=2*Y (Ta H V W):=by
  refine K (Tu (show Ta H V W\{s}⊆Ta H U W\Ta H U V by
   rw[y];simp[Ta,jB];grind)) ?_
  rw[Ts,cY];exact C (Et (fT PA (K (aC cO) (gj _).le)) (jO _)) fp
 linarith
lemma Yk(j:U∈RQ b H e)(v:V∈Ye b H e U):|D b H f (RI (Ye b H e U) (Yj H e U) V)-(1-RS b H f e)*Yi H e U V| <=40*Y (Ta H U V)*(B n+Tj b H V):=by
 have⟨s,t,r,y⟩:=Yg v;let a:=(Z v).2.1;let u:=(Z j).2;let c':=(Fa a).1;let T:=(J H V).erase s;let q:=λ R:N n=>e∉R∧s∉R;let P:=λ R:N n=>∀W∈Ye b H e U,RH W V->¬Yj H e U W (R∪T);let z:=D b H f (λ R=>ok b H (R∪T)∧q R∧P R);let k:=if e∈J H V then (1:F) else 1/2;let sub:T⊆J H V:=fV _ _;let p:D b H f (RI (Ye b H e U) (Yj H e U) V)=qp f T*z:=by
  let i:e∉T:=by unfold T;rw[<-r];exact λ d=>(Fa d).2 u
  unfold RI Yj;simp only[r,and_assoc];rw[Rx c (K sub (RU H V))];apply bZ;refine RE λ R _=>?_;let m(l:ok b H (R∪T)):s∉R:=by
   have:=l V c';simp[jB,T] at this;grind
  simp only[P,Yj,q,bF,i];grind
 let i:z<=D b H f q:=RC (λ _ _ g=>g.2.1);let o:D b H f (λ R=>ok b H (R∪T)∧q R)-z<=8*B n:=by
  unfold z;rw[RP (λ R=>ok b H (R∪T)∧q R∧P R) _ (λ _ _ g=>⟨g.1,g.2.1⟩)];refine K (RG ((Ye b H e U).erase V) _ (λ W R=>Ta H U W\Ta H U V⊆R) ?_) (K (Q (λ W _=>RN c (K (K aO aO) (RU H W)))) (Yo h w j v));let z:¬RH V V:=lt_irrefl _;simp only[P,Yj,eW,jB,ag,bF,r,T,eW];grind
 let d:|D b H f q-(1-RS b H f e)*k|<=10*B n+2*Tj b H V:=by
  by_cases g:e=s
  ·subst s
   simp only[q,k,aZ t,and_self,PE,rv c,O1,abs_zero];exact dX (ak nm (Ty h).le) (ak Pq Tm)
  let l:e∉J H V:=λ t=>g (Fs (y ▸ Fh ⟨t,u⟩));simpa only[k,bA l,mul_one_div,q] using Yh h c w t g
 let g:|z-(1-RS b H f e)*k|<=24*(B n+Tj b H V):=by
  let m':D b H f q-D b H f (λ R=>ok b H (R∪T)∧q R)<=2*(B n+Tj b H V):=by
   rw[RP _ q (λ _ _ u=>u.2)];refine K (RG (Ya b H V) _ (λ W R=>Ta H V W⊆R) ?_) (K (Q λ W _=>RN c (K aO (RU H W))) (Yc h w (Tp a)));simp only[Ya,ok,ac,Ta,RY,cD,ag,jB,bF,q,T,eW] at*;grind
  rw[Ld];constructor<;>linarith[Fe d,Ty h,@Tm _ b H V]
 rw[p,Yi,r];refine K (XX (TJ h w (TT H s V) (TU H s (Tp a))) Ry (K i (RD c)) fp g) ?_;rw[aT 40,dZ 40];exact L (by linarith[TB h,Ty h,@Tm _ b H V]) fp
lemma Yw(j:U∈RQ b H e):|D b H f (Tb b H e U)-(1-RS b H f e)*(1-Yq b H e U)|<=60*Ys b H U:=by
 let T:=Ye b H e U;let A:=RZ b H e U;let P:=Yj H e U;let y:=D b H f (λ R=>∃V∈T,P V R);let m:=1-RS b H f e;let s:=D b H f (Tb b H e U);let t:T⊆A:=aJ ..;let Qm:m-s=D b H f (λ R=>∃V∈A,P V R):=by
  unfold m s;rw[<-rv c,RP (Tb b H e U) (λ R=>e∉R) (λ _ _ r=>r.1)];refine RE λ R _=>?_;simp[Tb,P,Yj,A];grind
 let lo:y<=m-s:=by rw[Qm];exact RC λ _ _ ⟨V,v,p⟩=>⟨V,t v,p⟩
 let a:m-s-y<=2*(B n^2+Tj b H U):=by
  rw[Qm];unfold y;rw[RP (λ R=>∃V∈T,P V R) (λ R=>∃V∈A,P V R) (λ _ _ ⟨V,v,p⟩=>⟨V,t v,p⟩)];refine K (RG (A\T) _ P (by simp only[ag];grind)) ?_
  refine K (Q ?_) (K (fq h w (show A\T⊆gY b H from K aO (aJ ..)) U) ?_)
  ·exact λ V _=>K (RC λ _ _ u=>u.1) (RN c (K aO (RU H V)))
  refine L (K (Yb ?_ (@Tl _ H U)) (PG (TE h (Tp (Z j).1) H) Pr)) Pq;simp[A,T,RZ,Ye,Ti,Th,eF,jB,ag,bF,ac];grind
 let q:|y-m*Yq b H e U|<=40*(B n^2+Yr b H U):=by
  unfold y Yq;rw[RJ,So,<-bC];refine K (Kf ..) (K (Q (λ _ v=>Yk h c w j v)) ?_);simp[aT,eV,<-So,aH,<-Sx];rw[<-eV,<-eV];apply L _ nm;rw[sq];refine PG (C ?_ (Ty h).le) ?_
  ·exact qa h j
  exact ao (λ _ v=>Yf v) (λ _ _ _=>ak Tl Tm)
 change |s-m*(1-Yq b H e U)|<=_;rw[Ld,Ys];constructor<;>linarith[Fe q,bH (B n),@Tm _ b H U,@Yt _ b H U]
lemma YB(e):|RT b H f e-(1-RS b H f e)*Yx b H e|<=500*Yy b H e:=by
 rw[Td c,Yx,Yy,So,So,<-bC];refine K (Kf ..) (Q λ U u=>?_);let y:=Yu b H U;let t:=TJ h w (TT H e U) (TU H e (Tp (Z u).1));refine K (XX t Ry (RD c) fp (Yw h c w u)) (?_);rw[TR (Z u).2];linarith[L y (@fp _ (J H U)),ak (@fp _ (J H U)) (bH (B n))]
lemma YX(t:xi b H<=O n (56/100)):(∑e∈J H o,|RS b H f e-RS b H 0 e-(Rq (f e)-1/2)|)<=O n (3/5):=by
 refine K (b:=∑e∈J H o,(8*Tk b H e+1000*Yy b H e+32*B n^3)) (Q ?_) ?_
 ·intro e v
  let r:=B n;let x:=Yx b H e;let q:=YA h v;let a(f:I n->F)(w:Tg H f):|(RS b H f e-Rq (f e))*(1-x/2)+x/4|<=2*Tk b H e+250*Yy b H e+8*r^3:=by
   let u:|RT b H f e-x/2|<=8*r:=by rw[Ld];constructor<;>linarith[TX h c w v,show 0<=RT b H f e from Ry,q.1,q.2]
   let z:=bk (TL h w v) u (fI _) (bH _);rw[<-lG] at z;rw[Ld];constructor<;>linarith[Fe (K (RX c v f) (TW h w e)),Fe (YB h c w e),Fe z]
  let d:=RS b H f e-RS b H 0 e-(Rq (f e)-1/2);let m:1/2<=1-x/2:=by linarith[Tz h,q.2]
  let k:=L m (fI d);rw[<-cK (la:0<=1-x/2),<-lG] at k;let g:=a 0 (YD H);rw[YC] at g;let i:|d*(1-x/2)|<=4*Tk b H e+500*Yy b H e+16*r^3:=by rw[Ld];constructor<;>unfold d<;>linarith[Fe g,Fe (a f w)]
  change |d|<=_;linarith
 simp[aH,<-So,Su,aD];have⟨a,b'⟩:=YW h t;let q:(#(J H o):F)*B n^3<=O n (57/100):=K (C (YV H) s) (JH h);linarith[YS h (a:=57/100) (d:=3/5),@Jh n (57/100)]
omit w in
lemma YY(t:xi b H<=O n (56/100))(l:(#H:F)<=O n (x+1/10000)):(∑e∈J H o,|ny b H e+bS n b|)<=O n (105/100):=by
 refine K (b:=∑e∈J H o,(40*B n^2+12*Tk b H e+500*Yy b H e+4*YG b H e)) (Q ?_) ?_
 ·intro e d;let a:=K (RX c d 0) (TW h (YD H) e);rw[YC] at a;let i:=YB h c (YD H) e;let z:=TY h c (YD H) d;rw[YC] at z;let q:=YA h d;let m:=bk z q.2 q.1 (K (fI _) z);rw[<-cK q.1,<-lG] at m;let g:=C (TA h) (@Tn _ b H e);let s:=YH h d;let r:=YF (b:=b) d;rw[r] at a i m;rw[Ld];constructor<;>linarith[Fe a,Fe i,Fe m,Fe s,bH (B n)]
 simp[aH,<-So,Su,aD];let M:(#(y H):F)<=O n (1512/1000):=by
  have⟨G,g⟩:=c;let k:u b G=H:=(Z g).2;let p:#(y H)<=#H*b.choose 2:=db λ V v=>(Z (by rwa[k]:V∈u b G)).2.1.le
  let w:=(aB (α:=F)).mpr p;rw[ku] at w;exact K w (K (bk l (YU h) (Du _) Jh) (YT h (by linarith[h.hi])))
 let z:(∑e∈J H o,YG b H e)<=O n (104/100):=by
  refine K (b:=d b*(#(y H)*B n)) ?_ ?_
  ·let x:=(gU n b).filter λ U=>¬Disjoint (T U) (y H);let g:(∑U∈x,cx b)<=(#(y H):F)*B n:=by
    let z:(∑_∈y H,bS n b)=∑U∈gU n b,∑i∈y H with i∈T U,cx b:=by simp only[bv];rw[fE];simp only[<-bv];exact aX rfl λ i v=>(TN h (cR H v)).symm
    refine K ?_ (K z.ge (by rw[Su,aD];exact L (TO h) (Du _)))
    refine K (Q ?_) (ao (aJ ..) (λ _ _ _=>St λ _ _=>dl));intro V v;have⟨i,t,j⟩:=S5 (Z v).2;exact gD (f:=λ _=>cx b) (λ _ _=>dl) (DZ ⟨j,t⟩)
   refine K ?_ (K (YK (H:=H) (J H o) x (λ _=>cx b) (λ U M=>(Fc (Z M).1).2) (λ _=>dl)) (L g (Du _)));refine Q λ e v=>ao ?_ (λ _ _ _=>dl);unfold TM x J at*;exact ga
  let m:(#(y H):F)*B n<=O n (1032/1000):=K (C M (Ty h).le) (YT h);exact K (bk (YU h) m (ak (Du _) (Ty h).le)
   Jh) (YT h)
 let q:(#(J H o):F)*B n^2<=O n (104/100):=K (C (YV H) (bH _)) (JH h);have⟨a,g⟩:=YW h t;linarith[YS h (a:=104/100) (d:=105/100),show O n (57/100)<=O n (104/100) from jv (QZ h).1 nm,@Jh n (104/100)]
lemma Pl(a:xi b H<=O n (56/100)){t:F}(u:t∈nJ (0:F) 1):|Pg b H f t|<=err n/10000:=by
 let g:=Pb f t;let v:Tg H g:=by intro e y;unfold g Pb;rw[lG,cK u.1];exact K (dQ (fI _) u.2) (w e y)
 let q:0<=Tf n:=Jh;refine K (Kf ..) (K ?_ (Pk h));let m:=PG (YX h c v a) (C (YV H) (bH (Tf n)));rw[<-aD,<-Su,<-aH] at m;refine K ?_ (L m q);rw[So];apply Q;intro e y;rw[lG];refine bk (w e y) ?_ (fI _) q;let b':=Pa (g e) (K (v e y) (K (TG h) (K (TB h) (TA h))));let k:=kI (fI _) (v e y) 2;rw[sq_abs] at k;let m:=K b' k;exact K (abs_sub_le _ (Rq (g e)-1/2) _) (PG Pr m)
omit w
lemma Pm(t:xi b H<=O n (56/100))(l:(#H:F)<=O n (x+1/10000)):bitTilt b H:=by
 refine⟨YY h c t l,λ f w=>?_⟩;let v:Tg H f:=λ e a=>K (w e a) (Pj h);have⟨u,y,r⟩:=exists_hasDerivAt_eq_slope (Pf b H f) (Pg b H f) Kp (λ a _=>(Ph c f a).continuousAt.continuousWithinAt) (λ a _=>Ph c f a);let z:=Pl h c v t (Set.Ioo_subset_Icc_self y);rw[r,N6,div_one,Pf,Pf,Pc,Pc] at z;let e:Ro b H (Pb f 0)=(#(dE b H):F):=by simp[Ro,Rn,Pb]
 let m:Pd b H f 1=∑e∈J H o,(f e*(1+ny b H e)/2+(f e)^2/8):=by refine aX rfl λ e a=>?_;rw[YF a];ring
 rw[e,m,show Pd b H f 0=0 by simp[Pd],N6] at z
 let g:av (dE b H) (λ G=>Lr (∑e∈J H o,if jU G e then f e else 0))=Ro b H (Pb f 1)/#(dE b H):=by
  unfold av Ro;apply bZ (λ q:F=>q/#(dE b H));refine aX rfl λ G _=>bZ Lr (aX rfl λ e a=>?_);let y:e∈T o:=(Fa a).1;simp[Jr,Lz,y,Pb]
 rw[g,ko (Rr c _).ne' (P7 (P9 c)).ne',sub_right_comm];exact z
omit h c
lemma Pn:DenseRegular:=by
 filter_upwards with n;intro b x h _ k _;refine K (DM ?_) (K (DN ..) (K (PG (Rm h)
  (QY h k (x-1))) nm))
 rintro G ⟨l,i⟩;by_cases e:LocalB b (x-1) (u b G)
 ·right
  exact λ a=>i ⟨e,a,Pm h ⟨G,DZ ⟨hR _,rfl⟩⟩ e.2 (by rw[show x+1/10000=1+(x-1)+1/10000 by ring];exact l.1)⟩
 exact Or.inl e
end
end DX
lemma DenseRegular_holds:DenseRegular:=DX.Pn
end OMA.S_erdos_1156
end

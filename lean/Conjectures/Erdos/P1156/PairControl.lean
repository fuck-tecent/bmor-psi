import Conjectures.Erdos.P1156.PairTerms

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace P1156NamesPairControl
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
end P1156NamesPairControl

section
open OMA.S_erdos_1156 renaming Fam->Mo
open Finset renaming mem_filter->ac,mem_sdiff->ag,mem_powersetCard->ah,sum_le_sum_of_subset_of_nonneg->ao,card_le_card->aC,sum_le_sum->aE,sum_add_distrib->aH,filter_subset->aJ,eq_of_subset_of_card_le->aL,inter_subset_left->aN,sdiff_subset->aO,card_powersetCard->aP,disjoint_iff_inter_eq_empty->aQ,mem_inter->aR,sum_congr->aX,disjoint_left->bg,sum_filter->bv,card_fin->bB,sum_sub_distrib->bC,powersetCard_mono->bD,mem_union->bF,mem_image->bG,mem_biUnion->bN,card_sdiff_add_card_inter->bO,subset_univ->bT,union_biUnion->bX,sdiff_eq_self_of_disjoint->cj,card_union_add_card_inter->cA,not_disjoint_iff->cD,mem_union_right->cF,inter_subset_right->cO,card_union_of_disjoint->cQ,inter_comm->cU,card_pos->cZ,sdiff_subset_sdiff->dk,mem_union_left->dG,induction_on->dH,singleton_subset_iff->dJ,card_union_le->dK,ext_iff->dO,card_insert_of_notMem->dR,sum_subset->dT,card_sdiff_of_subset->dV,card_empty->dY,mem_singleton->eg,card_biUnion_le->ek,card_erase_of_mem->eB,sdiff_eq_empty_iff_subset->eE,filter_mem_eq_inter->eH,not_disjoint_iff_nonempty_inter->eM,disjoint_union_right->eQ,inter_subset_inter->eR,mem_erase->eW,card_image_of_injOn->eY,mem_Icc->fo,subset_insert->fC,sum_comm->fE,inter_eq_right->fJ,subset_union_left->fK,sum_union_inter->fP,erase_subset->fV,sum_filter_add_sum_filter_not->gi,card_singleton->gj,mem_powerset->gw,card_eq_zero->gx,card_le_univ->gA,single_le_sum->gD,sum_eq_zero->gF,mem_product->gJ,subset_inter_iff->gK,mem_insert->gM,subset_union_right->gP,subset_biUnion_of_mem->gQ,not_nonempty_iff_eq_empty->gT,sum_image->gV,sum_fiberwise_of_maps_to->hH,mem_univ->hR,mem_image_of_mem->hS,sum_sdiff->io,card_biUnion->iC,insert_subset->iH,sum_eq_single_of_mem->iO,card_le_one->iQ,card_product->iT,card_image_le->iX,mem_insert_self->iZ,sum_neg_distrib->jn,mem_singleton_self->jy,subset_iff->jB,card_filter_le->jG,card_filter_add_card_filter_not->jJ,sdiff_union_of_subset->jL,sum_boole->jM,filter_subset_filter->jS,empty_subset->kq,insert_erase->kv,mem_range->ky,prod_const->kB,sdiff_sdiff_eq_self->kE,card_sdiff->kH,eq_empty_of_forall_notMem->kK,mem_insert_of_mem->kM,card_univ->kT,sum_union->kX,card_pair->kZ,card_le_card_of_injOn->lI,sum_div->lS,prod_pow_eq_pow_sum->lU,sum_pos->mh,notMem_erase->mE,union_subset->mN,card->mP
open Fintype renaming card->iE,card_fin->kW
open List renaming mem_append->aF,mem_filter->aK,mem_toFinset->bx,mem_map->ck,mem_cons_of_mem->cB,filter_append->dB,sum_toFinset->dL,mem_cons_self->dP,cons_append->fA,mem_append_left->gq,map_cons->gH,sum_cons->gI,sum_nonneg->gW,nodup_append->hE,mem_of_mem_erase->iI,filter_filter->jz,nil_append->jY,map_map->kx,prod_toFinset->kG,append_assoc->kO,filter_true->lh,sum_eq_zero->li,nodup_cons->lH,mem_append_right->lJ,erase_cons_tail->lO,map_congr_left->lV,filter_eq_self->lW,filter_cons->mO,map_append->mV,sum_append->mW,mem_cons->nD,map->nO
open Nat renaming cast_le->aB,cast_choose_two->cG,choose_le_choose->cH,sub_le->cJ,choose->cS,cast_add->dI,mul_le_mul_left->eI,cast_pos->eJ,choose_le_pow->fd,cast_sum->fu,choose_pos->fF,eq_zero_of_not_pos->fN,choose_succ_right_eq->fX,choose_succ_succ->fZ,pow_le_pow_left->gv,cast_zero->gE,cast_sub->gX,choose_mul->hZ,mul_le_mul->ig,choose_eq_zero_of_lt->iW,pos_of_ne_zero->jA,factorial_mul_descFactorial->jK,choose_one_right->jT,choose_symm->jV,pow_sub_le_descFactorial->jW,add_le_add_left->jZ,cast_one->kj,cast_mul->ku,add_sub_cancel->kA,add_le_add->kD,add_sub_of_le->kN,descFactorial_le_pow->kQ,factorial->kR,card_Icc->lq,le_mul_of_pos_left->lD,zero_le->lK,mul_le_mul_right->lM,pow_le_pow_right->lN,card_Ico->mC,lt_succ_of_le->mJ,le_of_lt_succ->mL,le_succ->mQ,one_le_cast->mR,cast_succ->nB,sub_self->nG
open OMA.S_erdos_1156 renaming inside->aA,Block->aG,pairs->aI,tiny->aV,mulR->aW,free->aY,mulL->bj,RangeOK->bs,nuSize->bw,powN->bE,theta->bS,coin->cx,leftV->cC,coinPos->cE,fair->cI,inside_sub->cR,tiny_pow->cW,denseTrial->dA,edgesIn->dD,fibers->dE,shapes->dF,largeScale->dN,Ipair->dS,localTheta->dU,family->dW,condWt->eo,disj->ev,countIn->ey,ordinary->eF,cancelR->eG,Graph->eN,unionV->fz,Profile->fB,Thick->fQ,roundBounds->fR,coinEq->fS,powR->fT,cancelL->gs,proper->gB,proper_iff->gO,admissS->gR,Item->gS,universeB->gU,tests->gY,frac->iy,exceptional->iA,partWeight->iF,admB->iU,expInc->jv,star->jN,penalty->jQ,packs->jR,indep->jU,powL->kI,bins->kJ,Base->kU,component->kY,L40_s3->lL,normalizer->lY,tokens->lZ,Thin->mI,bias->ny,linked->nA,available->nF,Params->nH,Stats->nK,capOK->nN
open Real renaming log_le_sub_one_of_pos->cX,log_rpow->eX,add_one_le_exp->fg,log_mul->fj,log_le_log_iff->fD,rpow_natCast->fH,log_two_gt_d9->gG,log_le_log->gL,log_two_lt_d9->hI,log_pow->hL,rpow_add->hN,exp_pos->iB,exp_le_one_iff->jH,rpow_pos_of_pos->jX,log_div->ko,rpow_neg->kz,log_nonneg->lA,exp_add->lB,log_inv->lF,exp_sum->my,rpow_def_of_pos->mU,log_one->mY,exp_neg->nh,log_exp->nj,one_le_exp_iff->nx,exp_zero->nL
open Set renaming InjOn->gr,MapsTo->lX,Icc->nJ
open P1156NamesPairControl (ak aD aM aT aZ bk bA bH bI bJ bV bW bZ cr cK cY du dC dQ dX dZ ei ej es eD eK eL eO eS eT eV eZ fy fG fI fO fU fW fY gy gC gN gZ hJ hO ik ir ix iG iJ iK iL iV jq jC jD jE jF jI jO jP kF kL kP kV lC lE lG lQ mA mB mG mH mM mX nr nI)
open Finset renaming sum_const->M3,mul_sum->M4,sum_mul->M5,sum_nonneg->M6,mem_Icc->M7
open P1156NamesPairControl (M9 N1 N2 N3 N4 N5 N6 N7 N8 N9 O1 O2 O3)
open OMA.S_erdos_1156 renaming castNN->O4,clean->O5
namespace OMA.S_erdos_1156.PlantCalc.Avoid.Duo
open Finset Real Filter Classical
open OMA.S_erdos_1156 renaming Fam->Fa
open OMA.S_erdos_1156.PlantCalc.Avoid renaming Test->Te,Word->WoDu,c6->ap0,c4->de
open OMA.S_erdos_1156.PlantCalc.Avoid.Duo renaming c8->sg,e4->wt0,n6->cr0,ob->oi0,m6->fe,touched->to0
noncomputable section
variable{n b c k M K:Nat}{H P S Z A:Fa n}{R W U V:aG n}{r:fB}{x q z:Real}
 {v u g X Y I E:WoDu n} {i j t:Te n} {up:Bool}
lemma lt0{a b c:Real}:a<=b->b<=c->a<=c:=aM
lemma mu0{a b:Real}:0<=a->0<=b->0<=a*b:=ak
lemma fm {α:Type}{F:Finset α}{P:α->Prop}[DecidablePred P]{i:α}(h:i∈F.filter P):i∈F∧P i:=O6 h
lemma pm{U V:aG n}(h:U∈V.powersetCard b):U⊆V∧U.card=b:=O8 h
lemma dm{F G:Fa n}(h:U∈F\G):U∈F∧U∉G:=P0 h
lemma tz0{f:Te n->Real}(h:∀ i∈v,f i=0):tot v f=0:=li λ _ t=>by obtain⟨i,j,rfl⟩:=R0 t;exact h i j
lemma tm{f h:Te n->Real}(a:∀ i∈v,f i<=h i):tot v f<=tot v h:=sA true v f h a
lemma tz{f:Te n->Real}(a:∀ i∈v,0<=f i):0<=tot v f:=gW λ z m=>by obtain⟨j,h,rfl⟩:=R0 m;exact a j h
lemma ta(v:WoDu n)(f h:Te n->Real):
 tot v (λ i=>f i+h i)=tot v f+tot v h:=by
 induction v with
 | nil=>simp[tot]
 | cons i v ih=>rw[cons,cons,cons,ih];ring
lemma tl(v:WoDu n)(x:Real)(f:Te n->Real):
 tot v (λ i=>x*f i)=x*tot v f:=by
 induction v with
 | nil=>simp[tot]
 | cons i v ih=>rw[cons,cons,ih];ring
lemma trt(v:WoDu n)(f:Te n->Real)(x:Real):
 tot v (λ i=>f i*x)=tot v f*x:=by simp only[cY _ x,tl]
lemma tc(v u:WoDu n)(f:Te n->Te n->Real):
 tot v (λ i=>tot u (f i))=tot u (λ j=>tot v (λ i=>f i j)):=by
 induction v with
 | nil=>simp[tot]
 | cons i v ih=>simp only[cons,ta,ih]
section
variable(A:Fa n)(b:Nat)(i j:Te n)
def m:=i.a*p A {i.U}
def sp:=
 if (i.U=j.U ∧ i.U.card=b) ∨ ap0 A {i.U} j then 0 else j.a*p A ({i.U}∪{j.U})/p A {i.U}
def jt:=m A i*sp A b i j
lemma mx:0<=m A i:=mu0 i.lo (pp ..).le
lemma sx:0<=sp A b i j:=by
 unfold sp;split;exact M9;exact N8 (mu0 j.lo (pp ..).le) (pp ..).le
lemma jx:0<=jt A b i j:=mu0 (mx ..) (sx ..)
lemma je:
 jt A b i j=if (i.U=j.U ∧ i.U.card=b) ∨ ap0 A {i.U} j then 0
 else i.a*j.a*p A ({i.U}∪{j.U}):=by
 unfold jt m sp;split;ring;have:=pp A {i.U};field_simp
lemma js:jt A b i j=jt A b j i:=by
 rw[je,je,union_comm,cY i.a];unfold ap0;grind
end
lemma K6(A S:Fa n)(g:WoDu n):de A S g=tot g (λ i=>de A S [i]):=by
 induction g with
 | nil=>rfl
 | cons i v ih=>rw[cons,ol,ih]
lemma ds(A S:Fa n)(i:Te n):de A S [i]=if ap0 A S i then 0 else i.a*p A (S∪{i.U}):=by
 by_cases h:ap0 A S i<;>simp[de,a7,h]
def uF(b:Nat)(g:WoDu n):=∀ i∈g,∀ j∈g.erase i,i.U=j.U->i.U.card=b-1
lemma st(d:¬(i.U=j.U∧i.U.card=b))(h:¬ap0 A {i.U} j):
 sp A b i j=j.a*p A ({i.U}∪{j.U})/p A {i.U}:=bA (not_or.mpr ⟨d,h⟩)
lemma K7(hb:1<=b)(a:uF b g)(hi:i∈g)(A:Fa n):
 i.a*rem A g i<=tot g (jt A b i):=by
 rw[rem,x5 hi,add_sub_cancel_left,K6,<-tl,oI hi (jt A b i)];refine eS (jx ..) (tm λ j h=>?_ );have w:¬(i.U=j.U∧i.U.card=b):=λ k=>by have:=a i hi j h k.1;omega
 simp[ds,je,w,aT,mul_ite]
lemma trB(d:¬(i.U=j.U∧i.U.card=b))(u:¬(i.U=t.U∧i.U.card=b))
 (v:¬(j.U=t.U∧j.U.card=b)) (h:¬ap0 A {i.U} j)
 (s:(D A {i.U}∩D A {j.U}).card<=1):
 i.a*j.a*de A ({i.U}∪{j.U}) [t]<=
 2*(sp A b i j*jt A b i t+sp A b j i*jt A b j t+jt A b i t*sp A b t j):=by
 have p1:=mu0 (sx A b i j) (jx A b i t);have p2:=mu0 (sx A b j i) (jx A b j t);have p3:=mu0 (jx A b i t) (sx A b t j);rw[ds];split
 · linarith
 next o=>
  rw[ap0,e3,disjoint_union_left] at o;have pi:=pp A {i.U};have pj:=pp A {j.U};have pt:=pp A {t.U};have ap:=mu0 (mu0 i.lo j.lo) t.lo;by_cases l:ap0 A {i.U} t
  · have f:¬ap0 A {j.U} t:=λ e=>o ⟨l,e⟩
    have w:=xw A {i.U} {t.U} {j.U} (r:=0) (by rw[R5 l,dY])
    rw[union_right_comm,union_comm ({t.U}:Fa n),fY,N2] at w;suffices i.a*j.a*(t.a*p A ({i.U}∪{j.U}∪{t.U}))<=sp A b j i*jt A b j t by
      linarith
    rw[jt,m,st (by grind) (mt disjoint_comm.mp h),st v f,
      union_comm ({j.U}:Fa n) {i.U}]
    field_simp;linarith[bj w ap]
  by_cases r:ap0 A {j.U} t
  · have w:=xw A {j.U} {t.U} {i.U} (r:=0) (by rw[R5 r,dY])
    rw[union_right_comm,union_comm ({j.U}:Fa n),union_comm ({t.U}:Fa n),fY,N2] at w;suffices i.a*j.a*(t.a*p A ({i.U}∪{j.U}∪{t.U}))<=sp A b i j*jt A b i t by
      linarith
    rw[jt,m,st d h,st u l];field_simp;linarith[bj w ap]
  have w:=xw A {i.U} {j.U} {t.U} s;rw[jO] at w;suffices i.a*j.a*(t.a*p A ({i.U}∪{j.U}∪{t.U}))<=2*(jt A b i t*sp A b t j) by
    linarith
  rw[jt,m,st u l,st (by grind) (mt disjoint_comm.mp r),
    union_comm ({t.U}:Fa n) {j.U}]
  field_simp;linarith[bj w ap]
def mF(A:Fa n)(b:Nat)(up:Bool)(i j:Te n):=
 if i.U=j.U then 0 else if up then i.a*j.a*residual A i.U j.U
 else if (D A {i.U}∩D A {j.U}).card<=1 then 0 else jt A b i j
def off(A:Fa n)(g:WoDu n)(up:Bool)(i j:Te n):=
 if i.U=j.U then 0 else fe A g up i j
lemma cf0(A:Fa n)(g:WoDu n)(up:Bool)(b:Nat)(i j:Te n):
 off A g up i j<=jt A b i j:=by
 by_cases w:i.U=j.U
 · rw[off,aZ w];exact jx ..
 simp[off,fe,je,w];split
 · exact M9
 exact bj (gC ..) (mu0 i.lo j.lo)
def rr(A:Fa n)(b:Nat)(g:WoDu n)(i:Te n):=tot g (jt A b i)
def c3(A:Fa n)(b:Nat)(i j t:Te n):=
 2*(sp A b i j*jt A b i t+sp A b j i*jt A b j t+jt A b i t*sp A b t j)
lemma c3p(A:Fa n)(b:Nat)(i j t:Te n):0<=c3 A b i j t:=
 mu0 (by norm_num) (dX (dX (mu0 (sx ..) (jx ..)) (mu0 (sx ..) (jx ..))) (mu0 (jx ..) (sx ..)))
lemma K8{f:Te n->Real}(hi:i∈g)(h:0<=f i):tot (g.erase i) f<=tot g f:=by
 rw[oI hi f];exact ej h
lemma Mb(hb:1<=b)(a:uF b g)(hi:i∈g)(hj:j∈g)(A:Fa n)(up:Bool):
 off A g up i j<= mF A b up i j+tot g (c3 A b i j):=by
 have cp:0<=tot g (c3 A b i j):=tz λ _ _=>c3p ..;by_cases w:i.U=j.U
 · simpa[off,mF,w] using cp
 have d:¬(i.U=j.U∧i.U.card=b):=by tauto
 by_cases h:ap0 A {i.U} j
 · have e:=tj A i.U j.U (by rw[R5 h,dY];decide)
   simpa[off,fe,h,mF,e,jt,sp] using cp
 cases up
 · by_cases s:(D A {i.U}∩D A {j.U}).card<=1
   · have r:j∈g.erase i:=(List.mem_erase_of_ne (by grind:j≠i)).mpr hj
     simp[off,w,wJ hi r h,mF,s];refine(bj (eK ..) (mu0 i.lo j.lo)).trans ?_;rw[K6,<-tl];refine lt0 (tm ?_) ((K8 r (c3p ..)).trans (K8 hi (c3p ..)));intro t ht;have l:=a i hi t (iI ht);rw[List.erase_comm] at ht;have y:=a j hj t (iI ht);exact trB d (λ k=>by have:=l k.1;omega) (λ k=>by have:=y k.1;omega) h s
   simp[mF,w,s];exact(cf0 ..).trans (bJ cp)
 have wk(i j:Te n)(di:¬(i.U=j.U∧i.U.card=b))(l:¬ap0 A {i.U} j):
     m A j<=sp A b i j:=by
   rw[st di l,dC (pp ..),m,aT,cY (p A {j.U})];exact bj (cov ..) j.lo
 have e(i j:Te n)(a':i∈g)(z:m A j<=sp A b i j):
     m A j*(i.a*rem A g i)<=sp A b i j*tot g (jt A b i):=
   bk z (K7 hb a a' A) (mu0 i.lo (tV a' A)) (sx ..)
 have y:=e i j hi (wk i j d h);have z:=e j i hj (wk j i (by grind) (mt disjoint_comm.mp h))
 have o:0<=tot g (λ t=>jt A b i t*sp A b t j):=tz λ _ _=>mu0 (jx ..) (sx ..);simp[off,fe,w,h,mF];refine(bj (eK ..) (mu0 i.lo j.lo)).trans ?_;unfold c3 at cp ⊢;simp only[ta,tl] at cp ⊢;unfold m at y z;linarith
def rt(v u:WoDu n)(f:Te n->Te n->Real):=tot v λ i=>tot u (f i)
lemma rev(v u:WoDu n)(A:Fa n)(b:Nat):rt v u (jt A b)=rt u v (jt A b):=by
 rw[rt,tc];exact bZ (tot u) (funext λ j=>bZ (tot v) (funext λ i=>js ..))
def sw(A:Fa n)(b:Nat)(Y:WoDu n)(z:Real):=∀ i:Te n,i.U.card<=b->tot Y (sp A b i)<=z
def sh(b:Nat)(Y:WoDu n):=∀ i∈Y,i.U.card<=b
lemma spd(h:sw A b Y z)(l:sh b X):rt X Y (jt A b)<=wt0 A X*z:=by
 change _<=tot X (m A)*z;rw[<-trt];apply tm;intro i hi;unfold jt;rw[tl];exact bj (h i (l i hi)) (mx ..)
def rep(A:Fa n)(v w:WoDu n):=
 ∀ f:Te n->Real,(∀ i,D A {i.U}=∅->f i=0)->tot v f=tot w f
lemma rrg(e:rep A g (Y++E))(b:Nat)(i:Te n):
 rr A b g i=rr A b Y i+rr A b E i:=by
 rw[rr,e,add];rfl;intro j h;simp[je,ap0,h]
lemma rp(A:Fa n)(b:Nat)(g:WoDu n)(i:Te n):0<=rr A b g i:=tz λ _ _=>jx ..
lemma Md(e:rep A g (Y++E))(h:sw A b Y z)(l:sh b X)(u:sh b E)
 (s:sw A b X z) (w:sh b Y) (p:0<=z):
 rt X Y (λ i j=>tot g (c3 A b i j))<=
 6*((wt0 A X*z+wt0 A E*z)*z):=by
 have o:tot X (rr A b g)<=wt0 A X*z+wt0 A E*z:=by
   simp only[funext (rrg e b),ta];exact N1 (spd h l) ((rev ..).trans_le (spd s u))
 have o1:tot X (λ i=>tot Y (λ j=>sp A b i j*rr A b g i))<= (wt0 A X*z+wt0 A E*z)*z:=by
   simp only[trt];rw[cY _ z];refine lt0 ?_ (bj o p);rw[<-tl];exact tm λ i a=>aW (h i (l i a)) (rp ..)
 have o2:tot X (λ i=>tot Y (λ j=>sp A b j i*rr A b g j))<= (wt0 A X*z+wt0 A E*z)*z:=by
   simp only[funext (rrg e b),eV,ta,jq];apply N1
   · refine lt0 ?_ (aW (spd h l) p)
     rw[rt,<-trt];apply tm;intro i _;rw[<-trt];apply tm;intro j a;rw[js,jt,ik];have d:rr A b Y j<=m A j*z:=by unfold rr jt;rw[tl];exact bj (h j (w j a)) (mx ..)
     linarith only[bj d (sx A b j i)]
   rw[tc X Y (λ i j=>sp A b j i*rr A b E j)];simp only[trt];have d:tot Y (rr A b E)<=wt0 A E*z:=(rev ..).trans_le (spd h u);rw[cY _ z];refine lt0 ?_ (bj d p);rw[<-tl];exact tm λ j a=>aW (s j (w j a)) (rp ..)
 have o3:tot X (λ i=>tot Y (λ j=>tot g (λ t=>jt A b i t*sp A b t j)))<= (wt0 A X*z+wt0 A E*z)*z:=by
   refine lt0 ?_ (aW o p);rw[<-trt];apply tm;intro i _;rw[tc Y g (λ j t=>jt A b i t*sp A b t j)];simp only[tl,rr,<-trt];rw[e,e (λ t=>jt A b i t*z)]
   · apply tm
     intro t a;exact bj (h t ((P4 a).elim (w t) (u t))) (jx ..)
   all_goals intro j a;simp[je,ap0,a]
 unfold rt c3;simp only[tl,ta];unfold rr at o1 o2;linarith
lemma vD(e:rep A v X)(a:i∈X)(h:D A {i.U}≠∅):i∈v:=by
 by_contra t;let f:=λ j=>if i=j then (1:Real) else 0;have z:tot v f=0:=tz0 λ j l=>bA λ(b:i=j)=>t (b.symm ▸ l);rw[e f (by intro j l;exact bA λ(b:i=j)=>h (b.symm ▸ l)),oI a] at z
 have k:0<=tot (X.erase i) f:=tz λ _ _=>by unfold f;split<;>norm_num
 simp only[f,if_true] at z;unfold f at k;linarith
lemma Ko(hb:1<=b)(a:uF b g)(iv:∀ i∈v,i∈g)
 (d:rep A v (X++I)) (e:rep A g (Y++E)) (h:sw A b Y z) (l:sh b X)
 (r:sh b I) (u:sh b E) (s:sw A b X z) (w:sh b Y) (p:0<=z) (up:Bool):
 rt v g (off A g up)<=rt X Y (mF A b up)+
 6*((wt0 A X*z+wt0 A E*z)*z)+rt X E (jt A b)+ (wt0 A I*z+rt I E (jt A b)):=by
 have zz (i):tot g (off A g up i)=tot (Y++E) (off A g up i):=by
   apply e;intro j f;simp[off,fe,ap0,f]
 rw[rt,d]
 · rw[add];simp only[zz,add,ta]
   have o(v u:WoDu n):rt v u (off A g up)<=rt v u (jt A b):=tm λ _ _=>tm λ _ _=>cf0 ..;refine N1 (N1 ?_ (o X E)) (N1 ((o I Y).trans (spd h r)) (o I E));refine lt0 ?_ (N1 M9 (Md e h l u s w p));unfold rt;rw[<-ta];apply tm;intro i hi;rw[<-ta];apply tm;intro j hj;by_cases f:D A {i.U}=∅∨D A {j.U}=∅
   · have k:ap0 A {i.U} j:=by rcases f with f|f<;>simp[ap0,f]
     have y:=tj A i.U j.U (by rw[R5 k,dY];decide)
     simpa[off,fe,k,mF,y,jt,sp] using (show 0<=tot g (c3 A b i j) from tz λ _ _=>c3p ..)
   exact Mb hb a (iv _ (vD d (P5 (.inl hi)) (not_or.mp f).1)) (vD e (P5 (.inl hj)) (not_or.mp f).2) A up
 intro i f;exact tz0 λ j _=>by simp[off,fe,ap0,f]
def sa0(U:aG n)(i:Te n):Real:=if i.U=U then 1 else 0
lemma sm(U:aG n)(i:Te n):0<= sa0 U i:=by unfold sa0;split<;>norm_num
lemma tst{F:Fa n}{f:aG n->Te n}(h:∀ U,(f U).U=U)(V:aG n):
 tot (F.toList.map f) (sa0 V)=if V∈F then 1 else 0:=by
 simpa[sa0,h] using o5 F f (λ _=>true) (sa0 V)
lemma uq(l:∀ U:aG n,U.card≠b-1->tot g (sa0 U)<=1):uF b g:=by
 intro i a j h e;by_contra d;have r:=l i.U d;rw[oI a,oI h,show sa0 i.U i=1 from aZ rfl,show sa0 i.U j=1 from aZ e.symm] at r;linarith only[r,show 0<=tot ((g.erase i).erase j) (sa0 i.U) from tz λ _ _=>sm ..]
def dgC(A:Fa n)(c:Nat)(i j:Te n):=
 if i.U=j.U∧i.U.card=c∧D A {i.U}≠∅ then i.a*j.a*p A {i.U} else 0
def si(A:Fa n)(g:WoDu n)(up:Bool)(i:Te n):=
 if up then 0 else pY A i i/2+2*(i.a*p A {i.U})^2+i.a*o0 A g i
lemma K9(a:uF b (v++u))(o:∀ i∈u,i.U.card≠b-1)(A:Fa n)(up:Bool):
 let g:=v++u;let f:=dgC A (b-1)
 og A u v up<=rt v g (off A g up)+(rt v v f-tot v (λ i=>f i i))/2+
 tot v (si A g up):=by
 intro g f;rw[rt,rt,sub_eq_add_neg,<-neg_one_mul,<-tl,<-ta,es,<-trt,<-ta,<-ta];apply tm;intro i hi;have m:i∈g:=P5 (.inl hi);have e:g.erase i=v.erase i++u:=List.erase_append_left _ hi;have r:tot u (fe A g up i)=tot u (off A g up i):=by
   apply bZ List.sum;apply lV;intro j h;exact(bA (show i.U≠j.U from λ d=>o j h (d ▸ a i m j (by rw[show v++u=g from rfl,e];exact P5 (.inr h)) d))).symm
 have y:tot (v.erase i) (fe A g up i)<=
     tot (v.erase i) (off A g up i)+tot (v.erase i) (f i):=by
   rw[<-ta];apply tm;intro j w;have l:j∈g.erase i:=by rw[e];exact P5 (.inl w)
   by_cases d:i.U=j.U
   · have c:=a i m j l d
     by_cases t:D A {i.U}=∅
     · simp[off,fe,ap0,t,f,dgC,d ▸ t]
     simp[off,f,dgC,fe,<-d,c,t];split
     · exact mu0 (mu0 i.lo j.lo) (pp ..).le
     exact bj (gC ..) (mu0 i.lo j.lo)
   simp[off,d,f,dgC]
 have z:0<=tot (v.erase i) (off A g up i):=by
   apply tz;intro j w;unfold off;split
   · exact M9
   exact K5 A up m (by rw[e];exact P5 (.inl w))
 rw[add v u,
   oI hi (off A g up i),oI hi (f i),show off A g up i i=0 by simp[off]]
 change tot u (fe A g up i)+tot (v.erase i) (fe A g up i)/2+si A g up i<=_;linarith only[z,y,r]
def sb(f:aG n->Real)(U:aG n):Te n:=⟨U,1-exp (min (f U) 0),
 sub_nonneg.mpr (jH.mpr (eK ..)),eD _ (iB _).le⟩
def cb(q:Real)(U:aG n):=sb (λ _=>-q) U
def wd(F:Fa n)(f:aG n->Te n):WoDu n:=F.toList.map f
lemma wt(F:Fa n)(f:aG n->Te n)(g:Te n->Real):
 tot (wd F f) g=∑ U∈F,g (f U):=by simpa[wd] using o5 F f (λ _=>true) g
lemma wm{F:Fa n}{f:aG n->Te n}(a:i∈wd F f):∃ U∈F,f U=i:=by
 simpa[wd] using a
lemma wtF(F:Fa n)(f:aG n->Te n)(g:Te n->Real)(t:Te n->Bool):
 tot ((wd F f).filter t) g=∑ U∈F with t (f U),g (f U):=by rw[bv];exact o5 ..
lemma cq(h:0<=q)(U:aG n):(cb q U).a<=q:=by
 simp only[cb,sb,eO (neg_nonpos.mpr h)];exact(rJ h).2
def cl(c:Nat)(H Z:Fa n)(R:aG n):=(O5 c H R).filter λ U=>hits H Z U<=1
lemma ci(i:U∈cl c H Z R):U.card=c:=(pm (fm (fm i).1).1).2
lemma LC(d:rep A v ((wd (cl c H Z R) (cb q)++wd (cl c H Z W) (cb q))++X))
 (nl:∀ i∈X,i.U.card≠c) (a:0<=q) (e:A=H∪Z):
 let f:=dgC A c;(rt v v f-tot v (λ i=>f i i))/2<=q^2*pV c H Z R W:=by
 intro f;have y(i):=d (f i) (λ j h=>bA λ w=>w.2.2 (w.1.symm ▸ h));have l(i):tot X (f i)=0:=tz0 λ j k=>by
   unfold f dgC;split;next w=>exact(nl j k (w.1 ▸ w.2.1)).elim
   rfl
 have m(U V:aG n):tot (wd (cl c H Z U) (cb q)) (f (cb q V))=
     if V∈cl c H Z U then f (cb q V) (cb q V) else 0:=by
   rw[wt];split
   next h=>exact iO V h λ i _ ne=>bA λ w=>ne w.1.symm
   next h=>exact gF λ i k=>by simp[f,dgC,show(cb q V).U≠(cb q i).U from(show V≠i by grind)]
 have z(U V:aG n):cl c H Z U∩cl c H Z V=cl c H Z (U∩V):=by
   ext;simp only[cl,O5,aR,ac,ah,gK];tauto
 have r:tot X (λ i=>tot v (f i))=0:=tz0 λ i k=>tz0 λ j _=>bA λ w=>nl i k w.2.1;have t:tot X (λ i=>f i i)=0:=tz0 λ i k=>bA λ w=>nl i k w.2.1;have one(U:aG n):
     ∑ V∈cl c H Z U,f (cb q V) (cb q V)<=q^2*∑ V∈cl c H Z U,p A {V}:=by
   rw[M4];apply aE;intro V _;unfold f dgC;split
   · rw[sq];exact aW (bk (cq a V) (cq a V) (cb q V).lo a) (pp ..).le
   exact mu0 (bH _) (pp ..).le
 rw[rt,d,d (λ i=>f i i)]
 · simp only[add,r,t,wt,hO]
   simp only[y,add,l,m,hO,aH,<-bv,eH,
     inter_self,z,cU W R]
   change _<=q^2*∑ V∈cl c H Z (R∩W),p (H∪Z) {V};rw[<-e];linarith only[one (R∩W)]
 · intro i hi;simp[f,dgC,hi]
 intro i hi;exact tz0 λ j _=>by simp[f,dgC,hi]
def N(n:Nat)(l:ℤ):=aV n^l
variable{a d e:ℤ}{y:Real}
lemma np(h:bs n b x)(a:ℤ):0<N n a:=zpow_pos (by linarith[h.small.2.2.2]) _
lemma nm(h:bs n b x)(a d:ℤ):N n a*N n d=N n (a+d):=(zpow_add₀ (show aV n≠0 by linarith[h.small.2.2.2]) ..).symm
lemma nl(h:bs n b x)(l:a<=d):N n a<=N n d:=
 zpow_le_zpow_right₀ (by linarith[h.small.2.2.2]) l
lemma ng(h:bs n b x)(a d:ℤ)(l:a<d:=by omega):1000*N n a<=N n d:=by
 refine(aW h.small.2.2.2 (np h a).le).trans ?_;rw[<-show N n 1=aV n from zpow_one _];rw[nm h];exact nl h (by omega)
lemma na(h:bs n b x)(f:z<=N n a)(g:y<=N n d)(l:a<e:=by omega)(u:d<e:=by omega):
 z+y<=N n e:=by linarith only[f,g,ng h _ _ l,ng h _ _ u,np h e]
lemma nb(h:bs n b x)(f:z<=N n a)(g:y<=N n d)(p:0<=y)(l:a+d<=e:=by omega):
 z*y<=N n e:=(bk f g p (np h a).le).trans ((nm h a d).trans_le (nl h l))
lemma nt(h:bs n b x)(f:z<=N n a)(l:a+d<=e:=by omega):
 z*N n d<=N n e:=nb h f M9 (np h _).le l
lemma nn(n:Nat)(d:Nat):N n d=aV n^d:=zpow_natCast ..
lemma no(n:Nat):N n 0=1:=zpow_zero _
lemma n1(n:Nat):N n 1=aV n:=zpow_one _
lemma nM(n:Nat):N n 1000=n:=by rw[show(1000:ℤ)=↑(1000:Nat) by norm_num,nn,<-m7]
lemma ni(h:bs n b x)(d:Nat)(r:z*aV n^d<=y):
 z<=y*N n (-↑d):=by
 rw[N,zpow_neg,zpow_natCast,<-es,dC (jE (show 0<aV n by linarith[h.small.2.2.2]) _)]
 exact r
lemma nf(h:bs n b x)(l:z<=N n (-3)):z<=1/1000000:=by
 linarith only[l,ng h (-3) (-2),ng h (-2) (0),no n]
lemma kC(A:Fa n)(b:Nat)(i j:Te n):
 mF A b up i j<=jt A b i j:=by
 unfold mF;split
 · exact jx ..
 next ne=>
  cases up
  · simp only[Bool.false_eq_true,if_false];split;exact jx ..;exact M9
  simp only[if_true];by_cases a:ap0 A {i.U} j
  · rw[tj A _ _ (by rw[R5 a,dY];decide),ei]
    exact jx ..
  simp only[je,ne,a,false_and,false_or,if_false];apply bj _ (mu0 i.lo j.lo);exact(eD _ (xu ..)).trans (eD _ (mu0 (pp ..).le (pp ..).le))
lemma rc0(A:Fa n)(b:Nat)(h:(D A {i.U}∩D A {j.U}).card<=1):
 mF A b up i j=0:=by simp[mF,h,tj A _ _ h]
lemma ivc(A:Fa n)(U V:aG n): (D A {U}∩D A {V}).card<=(V∩U).card.choose 2:=by
 refine aM (aC (t:=aI (V∩U)) ?_) (e6 rfl).le;intro z i;simp only[sg,aY,ag,aR,aI,ah,gK] at i ⊢;tauto
variable{F:Fa n}{f:aG n->Te n}{t':Nat}
structure SO(A:Fa n)(b t:Nat)(F:Fa n)(f:aG n->Te n)
 (R:aG n) (q:Real) (k M:Nat):Prop where
 hr:85*n<=100*R.card
 tb:t<=b
 bt:b<=t+1
 ht:2<=t
 sub:F⊆R.powersetCard t
 hp:∀ V∈F,p A {V}<=4*cx t
 qp:0<=q
 qs:q*aV n^k<=1
 kl:k<=800
 mw:q*nu R.card t<=aV n^(1000+M)
 em:M+k<=900
 eq:∀ V,(f V).U=V
 le:∀ V∈F,(f V).a<=q
lemma tailB(h:bs n b x)(a:SO A b t' F f R q k M)(l:i.U.card<=b):
 let J:=λ V:aG n=>(V∩i.U).card;let G:=F.filter λ V=>3<=J V∧J V<t'
 (∑ V∈G,sp A b i (f V))<=N n (-↑(990+k:Nat))∧
 (∑ V∈F with J V=2,sp A b i (f V))<=N n (-↑(990-M:Nat))∧
 (i.U.card<=t'->tot (wd F f) (mF A b up i)<=m A i*N n (-↑(990+k:Nat))):=by
 intro J G;have sub{B:Fa n}(s:B⊆F){d:Nat}
    (u:q*(∑ V∈B,p A ({i.U}∪{V}))*aV n^d<=p A {i.U}):
    (∑ V∈B,sp A b i (f V))<=N n (-↑d):=by
   apply eG _ (pp A {i.U});rw[M5,cY (N ..)];refine lt0 ?_ (ni h d u);rw[M4];apply aE;intro V t;unfold sp;rw[a.eq];split
   · rw[eL];exact mu0 a.qp (pp ..).le
   rw[bI _ (pp ..).ne'];exact aW (a.le V (s t)) (pp ..).le
 obtain⟨r,w⟩:=C7 h a.hr l a.tb a.bt a.ht a.sub a.hp a.qp a.qs a.kl a.mw a.em;have y:=sub (B:=G) (aJ ..) r;refine⟨y,sub (aJ ..) w,λ j=>?_⟩;rw[wt];refine lt0 ?_ (bj y (mx ..));rw[M4,bv];apply aE;intro V t;split
 · exact kC ..
 next e=>
  have v:V.card=t':=(pm (a.sub t)).2;unfold J at e;by_cases g:(V∩i.U).card<=2
  · apply gN;apply rc0
    rw[a.eq];exact(ivc ..).trans ((cH 2 g).trans (by decide))
  have d:V∩i.U=V:=aL aN (by omega)
  have o:V=i.U:=aL (inter_eq_left.mp d) (by omega)
  simp[mF,a.eq,o]
lemma LL(h:bs n b x)(a:SO A b t' F f R q k M)(l:i.U.card<=b)
 (y:-989<d) (u:t'≠b->2-(k:ℤ)<d)
 (s:(∑ V∈F with ¬ap0 A {i.U} (ban V)∧(V∩i.U).card=2,sp A b i (f V))<=N n e)
 (r:e<d):tot (wd F f) (sp A b i)<=N n d:=by
 let J:=λ V:aG n=>(V∩i.U).card;let L:=F.filter λ V=>3<=J V∧J V<t';let G:=F.filter λ V=>J V=t';have J4:(∑ V∈G,sp A b i (f V))<=N n (d-1):=by
   by_cases g:t'=b
   · refine lt0 (gN (gF ?_)) (np h _).le
     intro V j;obtain⟨m,v⟩:=fm j;have w:V.card=t':=(pm (a.sub m)).2;have t:V⊆i.U:=inter_eq_left.mp (aL aN (by unfold J at v;omega))
     have z:=aL t (by omega)
     exact aZ (.inl ⟨by rw[a.eq,z],by rw[<-z,w,g]⟩)
   have e:q<=N n (-↑k):=by simpa using ni h k a.qs
   have o:((b:Real)*q)<=N n (d-1):=nb h (show(b:Real)<=N n 1 by rw[n1];exact h.small.2.1)
      e a.qp (by have:=u g;omega)
   apply eG _ (pp A {i.U});refine lt0 ?_ (aW o (pp ..).le);rw[cY (b:Real),aT,M5];refine lt0 ?_ (bj (I6 l a.bt (by have:=a.ht;have:=a.tb;omega) a.sub A) a.qp)
   rw[M4];apply aE;intro V j;unfold sp;rw[a.eq];split
   · rw[eL];exact mu0 a.qp (pp ..).le
   rw[bI _ (pp ..).ne'];exact aW (a.le V (fm j).1) (pp ..).le
 have w:=(tailB (up:=true) h a l).1;rw[wt];have z:=ng h (d-1) d;have k':=ng h (-↑(990+k:Nat)) d;refine lt0 ?_ (N1 (N1 w J4) s |>.trans (by linarith only[z,k',ng h _ _ r,np h d]))
 simp only[G,J,bv,<-aH];apply aE;intro V m;have v:V.card=t':=(pm (a.sub m)).2;have c:=(aC (show V∩i.U⊆V from aN));have p:=sx A b i (f V);by_cases t:ap0 A {i.U} (ban V)
 · have j:ap0 A {i.U} (f V):=by unfold ap0;rw[a.eq];exact t
   simp[sp,j]
 have t2:2<=(V∩i.U).card:=by
   obtain⟨e,l,u⟩:=S5 t;rw[sg] at l u;obtain⟨l,g⟩:=pm (aO l);rw[<-g];exact aC (subset_inter (pm (aO u)).1 l)
 simp only[t,not_false_eq_true,jF];split_ifs<;>first | omega | linarith only[p]
lemma sB(h:bs n b x)(a:SO A b t' F f R q k M)
 (y:-989<d:=by omega) (u:t'≠b->2-(k:ℤ)<d:=by omega) (r:-↑(990-M:Nat)<d:=by omega):sw A b (wd F f) (N n d):=by
 intro i l;refine LL h a l y u (lt0 (ao ?_ (λ _ _ _=>sx ..)) (tailB (up:=true) h a l).2.1) r;exact λ V m=>O7 ⟨(fm m).1,(fm m).2.2⟩
lemma dsB(h:bs n b x)(l:i.U.card<=b)(A:Fa n):
 ((D A {i.U}).card:Real)<=N n 2:=by
 rw[sg];refine(P3 (aC (show aY A i.U⊆aI i.U from aO))).trans ?_;rw[e6 rfl];exact(d6 ((P3 l).trans h.small.2.1)).trans_eq (nn n 2).symm
lemma epB(h:bs n b x)(hb:3<=b)(g:Gd Z (aV n^2))
 (th:bS n b<=aV n^540/n) (s:F⊆to0 b H Z)
 (a:SO A b b F ban univ 1 0 M)
 (l:i.U.card<=b) (fr:D A {i.U}⊆aY (H∪Z) univ):
 tot (wd F ban) (sp A b i)<=N n (-900):=by
 rw[sg] at fr;have c:=dsB h l A;rw[sg,show N n 2=aV n^2 from nn n 2] at c;have np':(0:Real)<n:=by linarith[(bw h).1]
 have tp:0<aV n:=by linarith[h.small.2.2.2]
 have e:8*((aY A i.U).card*(2*bS n b*(aV n^8/n)))<=N n (-910):=by
   have t:0<=bS n b:=by unfold bS nu d;positivity
   have a:=bk c (aW (bj th (by norm_num:(0:Real)<=2)) (show 0<=aV n^8/n by positivity)) (by positivity) (by positivity)
   refine(bj a (by norm_num:(0:Real)<=8)).trans ?_
   rw[<-nM n,<-show N n 2=aV n^2 from nn n 2,<-show N n 8=aV n^8 from nn n 8,<-show N n 540=aV n^540 from nn n 540,es,es,
     show(N n 1000)⁻¹=N n (-1000) from(zpow_neg ..).symm]
   linarith only[ng h (-1450) (-910),np h (-910),
    show N n 2*(N n 540*N n (-1000)*(N n 8*N n (-1000)))=N n (-1450) by
     simp only[nm h];rfl]
 refine LL (e:=-910) h a l (by decide) (by simp) ?_ (by decide)
 apply eG _ (pp A {i.U});rw[M5];refine lt0 (b:=∑ V∈F with ¬ap0 A {i.U} (ban V)∧(V∩i.U).card=2,p A ({i.U}∪{V})) (aE ?_) ((Kn h hb g fr s a.hp).trans ?_)
 · intro V m
   unfold sp;split
   · rw[eL];exact(pp ..).le
   rw[bI _ (pp ..).ne'];simp[ban]
 linarith only[aW e (pp A {i.U}).le]
lemma p1B(A S:Fa n):p A S<=1:=by unfold p cI pwr;exact div_le_self N9 (fW (by norm_num))
lemma LN(A:Fa n)(U V:aG n):p A ({U}∪{V})<=p A {U}:=by
 rw[p,p,e3];exact bV (by unfold pwr;positivity) (fT (by norm_num) (aC fK))
lemma jr(A:Fa n)(b:Nat)(i j:Te n):sp A b i j<=j.a:=by
 unfold sp;split;exact j.lo;exact(bW (pp ..)).mpr (bj (LN ..) j.lo)
variable{f':aG n->Real}
lemma LO(h:bs n b x)(s:F⊆aY H univ)(e:H=A∨A=H∪Z)
 (l:∀ U,(sb f' U).a<=N n (-990)):
 sw A b (wd F (sb f')) (N n (-980)):=by
 intro i w;rw[wt];have y:∑ V∈F,sp A b i (sb f' V)<=∑ V∈D A {i.U},N n (-990):=by
   rw[<-sum_filter_of_ne (p:=λ V=>V∈D A {i.U})]
   · refine(aE (λ V _=>(jr ..).trans (l V))).trans (ao (λ V a=>(fm a).2) (λ _ _ _=>(np h _).le))
   intro V j u;have o:¬ap0 A {i.U} (sb f' V):=λ a=>u (by simp[sp,a])
   obtain⟨p,k,r⟩:=S5 o;have v:D A {V}⊆aY H V:=by rcases e with rfl|rfl;rw[sg];rw[n9];exact aO
   rw[<-eg.mp (nU (s j) ▸ v r : p∈({V}:Fa n))];exact k
 rw[M3,aD] at y;exact y.trans (nt h (dsB h w A))
lemma LP(h:bs n b x)(a:0<=q)(r:85*n<=100*R.card)(s:F⊆R.powersetCard c)
 (dz:((aA Z).card:Real)<=2*n*aV n)(l:q*bS R.card c*n<=z):
 (∑ U∈F,q*cx c*hits H Z U)<=2*z*aV n:=by
 have w:4<=n:=by exact_mod_cast (bw h).1
 have dp:0<d R.card:=P7 (fF (by omega))
 have u:nX H Z R<=2*n*aV n:=(P3 (aC (aN.trans aO))).trans dz;refine lt0 (b:=q*∑ U∈R.powersetCard c,(hits H Z U:Real)*cx c) ?_ ?_
 · rw[M4]
   exact(aE λ U _=>gN ((ik ..).trans (aT ..))).trans (ao s λ _ _ _=>by unfold cx;positivity)
 rw[<-xr _ _ _ _ dp];have g:=bj u (show 0<=q*bS R.card c by unfold bS nu d;positivity)
 unfold bS at g l;linarith only[g,aW l (show 0<=aV n by linarith[h.small.2.2.2])]
lemma LQ(h:bs n b x)(s:F⊆to0 b H Z)
 (th:bS n b<=aV n^540/n) (dz:((aA Z).card:Real)<=2*n*aV n)
 (a:∀ V∈F,p A {V}<=4*cx b):
 wt0 A (wd F ban)<=N n 550:=by
 have u:F⊆(univ:aG n).powersetCard b:=λ V i=>(oi0 (fm (s i)).1).1;have z:=LP h (H:=H) (R:=univ) (q:=4) (z:=4*aV n^540) (by norm_num) (by rw[bB];omega) u dz (by
   rw[bB,aT];exact bj ((dC (by linarith[(bw h).1])).mp th) (by norm_num))
 simp only[wt0,wt,ban,N2];refine lt0 (aE ?_) (z.trans ?_)
 · intro V i
   exact(a V i).trans (gy (by have:=cE b;positivity) (by exact_mod_cast (fm (s i)).2))
 rw[show N n 550=aV n^550 from nn n 550];linarith only[a8 h.small.2.2.2 (by decide:541<550),show 0<=aV n^541 from iL (by linarith[h.small.2.2.2]) _]
lemma tW(a:hits H Z U=0):D (H∪Z) {U}=D H {U}:=by
 rw[n9,sg,cj];rw[aQ,rj,<-gx];exact a
lemma LR(a:hits H (P∪S) U<=1):p (H∪(P∪S)) {U}<=2*p H {U}:=by
 have l:=ow a 0;rw[kept,aZ (show c5 0 H P S (ban U)=true from decide_eq_true (.inl a))] at l;rw[l,p,sg];exact aW (by linarith[show(hits H (P∪S) U:Real)<=1 by exact_mod_cast a]) (by unfold cI pwr;positivity)
lemma pCl(a:U∈cl c H (P∪S) R):p (H∪(P∪S)) {U}<=2*cx c:=by
 refine(LR (fm a).2).trans_eq ?_;rw[p,sg,aY,cj (fm (fm a).1).2,
    fS (ci a)]
lemma x7(h:bs n b x)(a:SO A b t' F f R q k M)
 (l:sh t' X):
 rt X (wd F f) (mF A b up)<=wt0 A X*N n (-↑(990+k:Nat)):=by
 change _<=tot X (m A)*_;rw[<-trt];exact tm λ i j=>(tailB h a ((l i j).trans a.tb)).2.2 (l i j)
lemma sW(a:SO A b t' F f R q k M):sh t' (wd F f):=by
 intro i l;obtain⟨U,m,rfl⟩:=wm l;rw[a.eq,(pm (a.sub m)).2]
lemma sa(l:sh b X)(r:sh b Y):sh b (X++Y):=λ i m=>(P4 m).elim (l i) (r i)
lemma sl(h:bs n b x)(l:sw A b X (N n a))(r:sw A b Y (N n d))
 (s:a<e:=by omega) (t:d<e:=by omega):sw A b (X++Y) (N n e):=by
 intro i m;rw[add];exact na h (l i m) (r i m) s t
lemma ra(v u g:WoDu n)(f:Te n->Te n->Real):
 rt v (u++g) f=rt v u f+rt v g f:=by simp only[rt,add,ta]
lemma rb(v u g:WoDu n)(f:Te n->Te n->Real):
 rt (v++u) g f=rt v g f+rt u g f:=add ..
lemma LS(X Y:WoDu n)(A:Fa n)(b:Nat)(up:Bool):
 rt X Y (mF A b up)<=rt X Y (jt A b):=tm λ _ _=>tm λ _ _=>kC ..
lemma cf(hb:4<=b)(e:Z=P∪S)
 (r:85*n<=100*R.card) (a:0<=q) (v:q*nu R.card (b-1)<=n) (s:q*aV n^800<=1):
 SO (H∪Z) b (b-1) (cl (b-1) H Z R) (cb q) R q 800 0:=by
 subst Z;refine⟨r,by omega,by omega,by omega,λ U i=>(fm (fm i).1).1,
   λ V m=>?_,a,s,by decide,v.trans_eq (m7 n),by decide,λ _=>rfl,λ V _=>cq a V⟩
 linarith only[pCl m,cE (b-1)]
def cw(b:Nat)(H Z:Fa n)(R:aG n)(q:Real):=wd (cl (b-1) H Z R) (cb q)
def co(b:Nat)(H Z:Fa n):=cold H Z (eF b H)
lemma Kq(h:bs n b x)(hb:4<=b)(e:Z=P∪S)(r:85*n<=100*R.card)
 (a:0<=q)
 (z:q*bS R.card (b-1)*n<=10*aV n)
 (dz:((aA Z).card:Real)<=2*n*aV n)
 (o:sw (H∪Z) b (wd (co b H Z) ban) (N n (-460))):
 let A:=H∪Z;let C:=cw b H Z R q
 wt0 A C<=2*q*nu R.card (b-1)∧
 rt C (wd (co b H Z) ban) (mF A b true)<=q*cr0 b H Z R+N n (-100):=by
 subst Z;intro A C;let Z:=P∪S;let c:=b-1;let F:=cl c H Z R;have l:F⊆R.powersetCard c:=λ _ j=>(fm (fm j).1).1;have cm (U)(i:U∈F):m A (cb q U)<=2*q*cx c:=by
   have t:=bk (cq a U) (pCl i) (pp ..).le a;exact t.trans_eq (by ring)
 constructor
 · unfold C;rw[wt0,cw,wt]
   refine(aE λ U j=>cm U j).trans ?_;rw[M3,aD];refine(aW (P3 ((aC l).trans_eq (aP ..))) (by have:=cE c;positivity)).trans_eq ?_
   unfold nu cx c;ring
 let O:=wd (co b H Z) ban;have coldB (U)(i:U∈F)(t:hits H Z U=0):
    tot O (mF A b true (cb q U))<=q*∑ V∈co b H Z,residual H U V:=by
   rw[M4,wt];apply aE;intro V j;have f:residual A U V=residual H U V:=by
     simp only[A,residual,rf,p,e3,ban];rw[tW (show hits H (P∪S) U=0 from t),tW (show hits H (P∪S) V=0 from(fm j).2)]
   simp only[mF,if_true,ban,N5,show(cb q U).U=U from rfl,f];split
   · exact mu0 a (wH ..)
   exact aW (cq a U) (wH ..)
 have w:∑ U∈F,(2*q*cx c*hits H Z U)*N n (-460)<=N n (-100):=by
   rw[<-M5];refine nt h (a:=4) ?_;have u:=LP h (H:=H) (q:=2*q) (z:=20*aV n) (by positivity) r l dz (by unfold c;linarith only[z])
   rw[show N n 4=aV n^4 from nn n 4];linarith only[u,a8 h.small.2.2.2 (by decide:2<4),bH (aV n)]
 unfold C;rw[rt,cw,wt,cr0];have y:F.filter (λ U=>hits H Z U=0)=cold H Z (O5 c H R):=by
   ext;simp[F,cl,cold];omega
 refine lt0 ?_ (N1 M9 w);change _<=q*(∑ U∈cold H Z (O5 c H R),∑ V∈co b H Z,residual H U V)+_;rw[<-y,M4,bv,<-aH];apply aE;intro U i;split
 next t=>simpa[t] using coldB U i t
 next t=>
   rw[ir];have k:tot O (mF A b true (cb q U))<=m A (cb q U)*N n (-460):=by
     refine lt0 (tm λ j _=>kC ..) ?_;unfold jt;rw[tl];exact bj (o _ (by change U.card<=b;rw[ci i];omega)) (mx ..)
   refine k.trans (aW ?_ (np h _).le);have y:(1:Real)<=hits H Z U:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr t
   exact(cm U i).trans (gy (by have:=cE c;positivity) y)
def ex(b:Nat)(H Z:Fa n):=cold H Z (iA b H)
lemma fw(m:V∈fans c H P S):
 ∃ U∈pool c H P S,∃ v:Fin n,v∉U∧V=insert v U∧
   Disjoint (aI V) (aA H)∧D (H∪(P∪S)) {V}=jN U v:=by
 obtain⟨U,i,w⟩:=Q8 m;obtain⟨v,j,rfl⟩:=Q0 w;obtain⟨_,l,d⟩:=fm j;rw[iu] at d;obtain⟨_,g,s,_⟩:=poolInfo i;have t:aI (insert v U)=aI U∪jN U v:=(union_sdiff_of_subset (bD (fC ..))).symm;refine⟨_,i,_,l,rfl,by rw[t];exact disjoint_union_left.mpr ⟨g,(eQ.mp d).1⟩,?_⟩
 rw[sg,aY,iu,t];ext z;have w:=@s z;have q:z∈jN U v->z∉aA H∪aA (P∪S):=λ h=>Q6 d h;simp only[ag,bF] at q ⊢;tauto
lemma fv(m:V∈fans (b-1) H P S)(hb:4<=b):
 V.card=b∧p (H∪(P∪S)) {V}=1/pwr (b-1):=by
 obtain⟨U,i,v,l,rfl,_,d⟩:=fw m;have a:=(poolInfo i).1;have e:(insert v U).card=b:=by rw[dR l];omega
 refine⟨e,?_⟩;rw[p,d,cI,jN,dV (show aI U⊆aI (insert v U) from bD (fC ..)),
    e6 a,e6 e,show b.choose 2=((b-1)+1).choose 2 by congr 1;omega]
 simp[fZ]
lemma fs(u:U∈fans c H P S)(v:V∈fans c H P S)(d:U≠V)
 (p:ev P) (s:ev S):
 let A:=H∪(P∪S);(D A {U}∩D A {V}).card<=3:=by
 intro A;obtain⟨B,i,w,hw,rfl,_,y⟩:=fw u;obtain⟨C,j,z,hz,rfl,_,x⟩:=fw v;by_cases l:B=C
 · subst C
   have r:w≠z:=by grind
   rw[y,x];refine aM (b:=1) (iQ.mpr ?_) (by decide)
   intro e a f g;have k(e:aG n)(a:e∈jN B w∩jN B z):{w,z}=e:=by
     obtain⟨a,t⟩:=Q2 a;have m:=(pm (dm a).1).2;apply aL _ (by rw[m,kZ r])
     exact iH (pE hw a).1 (S6 (pE hz t).1)
   exact(k e a).symm.trans (k f g)
 have f:Disjoint (aI B) (aI C):=by
   rcases S1 i with i|i<;>rcases S1 j with j|j
   · exact pC p (fm i).1 (fm j).1 l
   · exact pD i j
   · exact(pD j i).symm
   exact pC s (fm i).1 (fm j).1 l
 have t:(C∩B).card<=1:=by
   by_contra! e;obtain⟨z,h⟩:=P8 (show 0<(aI (C∩B)).card by
      rw[aI,aP];exact fF e)
   exact Q6 f (bD cO h) (bD aN h)
 have g:insert z C∩insert w B⊆insert z (insert w (C∩B)):=by intro e;simp;tauto
 exact(ivc ..).trans ((cH 2 ((aC g).trans (show(insert z (insert w (C∩B))).card<=3 by
     have:=card_insert_le z (insert w (C∩B));have:=card_insert_le w (C∩B);omega))).trans (by decide))
lemma I7(h:bs n b x)(ap:iU b H P)(as':iU b H S):
 let Z:=P∪S;let A:=H∪Z
 rt (wd (fans (b-1) H P S) ban) (wd (ex b H Z) ban) (jt A b)<=2*bE n (-1/10):=by
 intro Z A;let B:=stars (b-1) H P∪stars (b-1) H S;let g:=λ t:aG n×Fin n=>insert t.2 t.1;let y:=λ t:aG n×Fin n=>∑ U∈iA b H with ¬Disjoint (aY H U) (jN t.1 t.2),
    cI (aY H U∪jN t.1 t.2)
 have yp (t):0<=y t:=M6 λ _ _=>by unfold cI pwr;positivity
 have z:∑ t∈B,y t<=2*bE n (-1/10):=by
   rw[lE];refine lt0 ?_ (N1 ap.2.2.2 as'.2.2.2);exact(bJ (M6 λ _ _=>yp _)).trans_eq fP
 rw[rt,wt];have u:∀ V∈fans (b-1) H P S,∃ t∈B,g t=V∧D A {V}=jN t.1 t.2:=by
   intro V v;obtain⟨U,i,w,m,rfl,j,r⟩:=fw v;refine⟨(U,w),S2 ?_,rfl,r⟩;rcases S1 i with i|i
   · exact .inl (O7 ⟨S8 ⟨(fm i).1,hR _⟩,(fm i).2.1,m,j⟩)
   exact .inr (O7 ⟨S8 ⟨(fm i).1,hR _⟩,(fm i).2.1,m,j⟩)
 have : Nonempty (Fin n):=⟨⟨0,by exact_mod_cast (show(0:Real)<n by linarith[(bw h).1])⟩⟩
 choose! t ht he hd using u
 refine lt0 ?_ ((ao (show(fans (b-1) H P S).image t⊆B from image_subset_iff.mpr ht) (λ _ _ _=>yp _)).trans z);rw[gV (by intro V a W b e;exact(he V a).symm.trans ((bZ g e).trans (he W b)))]
 apply aE;intro V a;rw[wt];dsimp only[y];rw[bv];refine lt0 ?_ (ao (show ex b H Z⊆iA b H from aJ ..) (λ _ _ _=>by unfold cI pwr;split<;>positivity))
 apply aE;intro U i;have m:D A {U}=aY H U:=(tW (fm i).2).trans (sg ..);simp only[je,ban,ap0,p,e3,hd V a,m,N2];rw[union_comm];split_ifs<;>first | exact M9 | (unfold cI pwr;positivity) | (exfalso;grind)
lemma I8(h:bs n b x):1/pwr (b-1)<=N n (-1990):=by
 have w:=(bw h).2.2.2.2.2.1;have r:(0:Real)<n:=by linarith[(bw h).1]
 apply eG _ (jE r 2);refine(bj w (by unfold pwr;positivity)).trans ?_
 rw[show 1/pwr (b-1)*(2*aV n^2*pwr (b-1))=2*aV n^2 by unfold pwr;field_simp,
    <-nM n,sq (N ..),nm h,nm h,<-show N n 2=aV n^2 from nn n 2]
 linarith only[ng h _ _ (by decide:(2:ℤ)< -1990+(1000+1000)),np h 2]
set_option maxRecDepth 24576 in
set_option maxHeartbeats 6000000 in
lemma Mi(h:bs n b x)(hb:4<=b)(dp:ev P)(ds:ev S)
 (ap:iU b H P) (as':iU b H S):
 let Z:=P∪S;let A:=H∪Z;let I:=wd (fans (b-1) H P S) ban
 wt0 A I<=N n 20∧rt I (I++wd (ex b H Z) ban) (jt A b)<=N n (-5):=by
 intro Z A I;let F:=fans (b-1) H P S;have o(e:aG n):((F.filter λ U=>e∈D A {U}).card:Real)<=4:=by
   by_cases k:e∈aY A univ
   · exact_mod_cast (aC (show F.filter (λ U=>e∈D A {U})⊆F.filter (λ U=>e⊆U) from
       λ _ l=>O7 ⟨(fm l).1,(pm (dm (sg .. ▸ (fm l).2 : e∈aY A _)).1).1⟩)).trans (wF dp ds k (b-1))
   have y:F.filter (λ U=>e∈D A {U})=∅:=by
     apply eq_empty_iff_forall_notMem.mpr;intro U j;have m:=(fm j).2;rw[sg] at m;exact k (P1 ⟨bD (bT _) (dm m).1,(dm m).2⟩)
   simp[y]
 have d(Y:Fa n):∑ V∈F,((Y∩D A {V}).card:Real)<=Y.card*4:=by
   simp only[<-eH,<-jM];rw[fE,<-aD,<-M3];exact aE λ e _=>by simpa using o e
 have g:wt0 A I<=N n 20:=by
   have k:((F.card):Real)<=4*(n:Real)^2:=by
     refine lt0 (b:=∑ _∈F,(1:Real)) (by simp) ?_
     refine lt0 (aE ?_) ((d (aI univ)).trans ?_)
     · intro V l
       have j:(D A {V}).Nonempty:=by
         by_contra! t;have e:=(fv l hb).2;have y:=I8 h;change p A {V}=_ at e;rw[<-e,p,t] at y;norm_num[cI,pwr] at y;linarith only[ng h (-1990) (0),no n,y]
       have s:D A {V}⊆aI univ:=aO.trans (cR _);rw[T8 s];exact_mod_cast P9 j
     rw[aI,aP,bB,cY];exact bj (by exact_mod_cast fd n 2) (by norm_num)
   rw[wt0,wt];refine lt0 (b:=∑ _∈F,N n (-1990)) (aE λ V l=>?_) ?_
   · simp only[ban,N2];exact(fv l hb).2.trans_le (I8 h)
   rw[M3,aD];refine(aW k (np h _).le).trans ?_;rw[<-nM n,sq,aT,nm h,nm h];linarith only[ng h (1000+1000+ -1990) (20),np h (1000+1000+ -1990)]
 refine⟨g,?_⟩;have r:rt I I (jt A b)<=wt0 A I*N n (-1900):=by
   change _<=tot I (m A)*_;rw[<-trt];apply tm;intro i m';obtain⟨U,l,rfl⟩:=wm m';unfold jt;rw[tl];apply bj _ (mx ..);rw[wt];refine lt0 (b:=∑ V∈F,(8*N n (-1990))*((D A {U}∩D A {V}).card:Real)) (aE ?_) ?_
   · intro V w
     have t:=np h (-1990);unfold sp;split
     · positivity
     next a=>
      let j:=(D A {U}∩D A {V}).card;have pj:1<=(j:Real):=by exact_mod_cast P9 (eM.mp (not_or.mp a).2)
      have y:=fs l w (λ e=>a (.inl ⟨e,(fv l hb).1⟩)) dp ds;have z:p A ({U}∪{V})=2^j*(p A {U}*p A {V}):=by
        rw[p,p,p,e3];unfold cI pwr j;rw[eZ,eZ,eZ,<-mul_inv,<-cr,<-cA,cr];field_simp
      simp only[ban,N2,z];rw[dZ,mul_div_cancel_left₀ _ (pp ..).ne'];exact(bk (show(2:Real)^j<=8 from(fT (by norm_num) y).trans (by norm_num))
         ((fv w hb).2.trans_le (I8 h)) (pp ..).le (by norm_num)).trans (gy (by positivity) pj)
   rw[<-M4];have t:=dsB h (show(ban U).U.card<=b from(fv l hb).1.le) A;have u:=bj ((d (D A {U})).trans (aW t (by norm_num))) (show 0<=8*N n (-1990) from mu0 (by norm_num) (np h _).le)
   refine u.trans ?_;linarith only[ng h (-1990+2) (-1900),nm h (-1990) 2,np h (-1900)]
 rw[ra];have y:=I7 h ap as';have t:bE n (-1/10)<=N n (-100):=by
   have f:=tq h 100;norm_num at f;norm_num;simpa using ni h 100 f.le
 exact na h (r.trans (nt (e:=-10) h g))
   (y.trans (show 2*bE n (-1/10)<=N n (-10) by linarith only[t,ng h (-100) (-10),np h (-10)]))
def fb(b:Nat)(H Z:Fa n):=(to0 b H Z).filter λ U=>hits H Z U<=1
def bi(H Z:Fa n):=aY H univ\D H Z
lemma br(H Z:Fa n):D H Z⊆aY H univ:=λ _ i=>
 P1 ⟨cR _ (dm i).1,(dm i).2⟩
lemma vE(b:Nat)(H Z:Fa n)(f:aG n->Real)(l:Te n->Real):
 tot (a7 H Z (b9 b H Z f)) l=tot (wd (D H Z) (sb f)++wd (to0 b H Z) ban) l:=by
 have r:(aY H univ).filter (λ e=>decide (¬ap0 H Z (sb f e)))=D H Z:=by
   ext e;simp only[ac,decide_eq_true_eq];exact⟨λ m=>(uQ H Z e m.1).1.mp m.2,λ i=>⟨br H Z i,(uQ H Z e (br H Z i)).1.mpr i⟩⟩
 change tot (a7 H Z (wd (aY H univ) (sb f)++wd (gY b H\exc b H Z) ban)) l=_;simp only[a7,dB,add,wtF,r,wt];rw[<-tg,bv,bv];simp only[decide_eq_true_eq,hot,ban]
lemma C8(H Z:Fa n)(v:WoDu n)(l:Te n->Real):
 tot (a7 H Z v++f5 H Z v) l=tot v l:=by
 induction v with
 | nil=>rfl
 | cons i v ih=>by_cases d:ap0 H Z i<;>simp[a7,f5,d,cons,add] at ih ⊢<;>linarith
lemma LU(b:Nat)(H Z:Fa n)(f:aG n->Real)(l:Te n->Real):
 tot (f5 H Z (b9 b H Z f)) l=
 tot (wd (bi H Z) (sb f)++wd (co b H Z) ban++wd (ex b H Z) ban) l:=by
 have y:=C8 H Z (b9 b H Z f) l;rw[add,vE,b9] at y;have z:ex b H Z=iA b H\exc b H Z:=by
   ext U;simp only[ex,cold,exc,ac,ag,hits,<-rj,gx,
    <-aQ];tauto
 have t:co b H Z=eF b H\to0 b H Z:=by ext;simp only[co,cold,to0,ac,ag,not_and];grind
 change _=tot (wd (aY H univ) (sb f)++wd (gY b H\exc b H Z) ban) l at y;simp only[add,wt,bi,z,t] at y ⊢;unfold b9;let F:=λ U=>l (ban U);have h:iA b H⊆gY b H:=aJ ..;have i:exc b H Z⊆iA b H:=aJ ..;have k:to0 b H Z⊆eF b H:=aJ ..;have j:=io (f:=F) h;have w:=io (f:=F) k;unfold eF at w;unfold eF;linarith only[y,j,w,io (f:=F) i,io (f:=F) (i.trans h),
    io (f:=λ U=>l (sb f U)) (br H Z)]
lemma Kr(hb:4<=b)(R W:aG n)(q:Real)(H P S:Fa n)(f:aG n->Real):
 let Z:=P∪S;let c:=b-1;let C:=cw b H Z R q++cw b H Z W q
 rep (H∪Z) ((pT c H R W q++a7 H Z (b9 b H Z f)).filter (c5 c H P S))
   (C++(wd (fb b H Z) ban++wd (fans c H P S) ban)):=by
 intro Z c C l p;let F:=λ i=>if c5 c H P S i then l i else 0;have y(v:WoDu n):tot (v.filter (c5 c H P S)) l=tot v F:=by
   induction v with
   | nil=>rfl
   | cons i v ih=>cases e:c5 c H P S i<;>simp[cons,e,F] at ih ⊢<;>assumption
 have u(V:aG n):tot (wd (O5 c H V) (cb q)) F=tot (cw b H Z V q) l:=by
   rw[wt,cw,wt,cl,bv];apply aX rfl;intro U i;have w:U.card=c:=(pm (fm i).1).2;change (if c5 c H P S (ban U) then l (cb q U) else 0)=_;split
   next t=>
     rcases rN t with h|h|h
     · rw[aZ h]
     · have e:D (H∪Z) {U}=∅:=by
         rw[sg,aY,eE,iu];exact(poolInfo h.2).2.2.1.trans gP
       simp[p (cb q U) e]
     · omega
   next t=>rw[bA λ(a:hits H Z U<=1)=>t (decide_eq_true (.inl a))]
 have z:tot (wd (D H Z) (sb f)) F=0:=by
   rw[wt];apply gF;intro U i;have e:D (H∪Z) {U}=∅:=by
     rw[n9,nU (br H Z i),eE];exact S6 i
   simp[F,p (sb f U) e]
 let T:=to0 b H Z;have w:fans c H P S⊆T:=by
   intro V m;have j:=pR m (by unfold c;omega) (by unfold c;omega:c+1=b)
   exact O7 ⟨j.1,by exact Nat.zero_lt_of_lt j.2.1⟩
 have a:tot (wd T ban) F=tot (wd (fb b H Z) ban) l+tot (wd (fans c H P S) ban) l:=by
   have zz:T.filter (λ V=>V∈fans c H P S)=fans c H P S:=by rw[eH,T8 w]
   rw[wt,wt,wt,fb,bv,<-zz,bv,<-aH];apply aX rfl;intro U i;have v:U.card=b:=(pm (oi0 (fm i).1).1).2;by_cases h:U∈fans c H P S
   · have j:=pR h (by unfold c;omega) (by unfold c;omega:c+1=b)
     have k:c5 c H P S (ban U)=true:=by
       by_contra d;have t:=j.2.2;rw[kept,bA d] at t;exact(by unfold pwr;positivity:0<1/pwr c).ne t
     simp[F,h,k,not_le.mpr j.2.1,Z]
   have iff:c5 c H P S (ban U)=true↔hits H Z U<=1:=by
     refine⟨λ a=>?_,λ a=>decide_eq_true (.inl a)⟩;rcases rN a with t|t|t
     · exact t
     · unfold c at t;omega
     exact(h t.2).elim
   simp[F,iff,h]
 rw[y,add,vE,add,z,ir];change tot (wd (O5 c H R) (cb q)++wd (O5 c H W) (cb q)) F+tot (wd T ban) F=_;rw[add,u,u,a,add,add,add]
lemma pc(hb:4<=b)(H Z:Fa n)(f:aG n->Real)(q:Real)(R W:aG n)
 (s:Te n->Bool):
 let v:=b9 b H Z f;let u:=f5 H Z v;let m:=a7 H Z v;let C:=pT (b-1) H R W q
 (∀ i∈v,i.U.card≠b-1)∧uF b (m++u)∧uF b ((C++m).filter s++u):=by
 intro v u m C;have l(U:aG n):tot (m++u) (sa0 U)<=1:=by
   rw[C8];change tot (wd (aY H univ) (sb f)++wd (gY b H\exc b H Z) ban) _<=_;rw[add,wd,wd,tst (f:=sb f) (λ _=>rfl),tst (f:=ban) (λ _=>rfl)];split_ifs<;>try norm_num
   next h j=>
     have:=(pm (dm h).1).2;have:=(pm (dm (dm j).1).1).2;omega
 refine⟨λ i h=>?_,uq λ U _=>l U,uq λ U d=>?_⟩
 · rcases P4 h with j|j
   · obtain⟨V,l,rfl⟩:=wm (show i∈wd (aY H univ) (sb f) from j)
     exact ne_of_lt ((pm (dm l).1).2.trans_lt (by omega))
   obtain⟨V,l,rfl⟩:=wm (show i∈wd (gY b H\exc b H Z) ban from j);exact ne_of_gt ((show b-1<b by omega).trans_eq (pm (dm (dm l).1).1).2.symm)
 have y:tot C (sa0 U)=0:=by
   have w(V:aG n):tot (wd (O5 (b-1) H V) (cb q)) (sa0 U)=0:=by
     rw[wd,tst (f:=cb q) (λ _=>rfl)];exact bA λ j=>d (pm (fm j).1).2
   exact(add (wd (O5 (b-1) H R) (cb q)) (wd (O5 (b-1) H W) (cb q)) (sa0 U)).trans (by rw[w R,w W,hO])
 refine lt0 ?_ (l U);rw[add,add];apply O2;have t(v:WoDu n):tot (v.filter s) (sa0 U)<=tot v (sa0 U):=by
   induction v with
   | nil=>exact M9
   | cons i v ih=>cases e:s i<;>simp[e,cons]<;>linarith only[ih,sm U i]
 simpa only[add,y,ir] using t (C++m)
lemma Mj(h:bs n b x)(hb:4<=b)(l:sh b X)
 (a:uF b g) (iv:∀ i∈X,D A {i.U}≠∅->i∈g)
 (e:rep A g (Y++E)) (s:sw A b Y z) (p:z<=1)
 (c:∀ i∈X,m A i<=N n (-900)):
 tot X (si A g false)<=wt0 A X*N n (-890)+rt X E (jt A b):=by
 change _<=tot X (m A)*_+tot X (rr A b E);rw[<-trt,<-ta];apply tm;intro i j;have z:0<=rr A b E i:=rp ..;have r:i.a*o0 A g i<=rr A b E i:=by
   rw[o0,mul_max_of_nonneg _ _ i.lo,ei,mB];refine max_le z ?_;by_cases f:D A {i.U}=∅
   · have w (v:WoDu n):de A {i.U} v=0:=by simp[de,a7,ap0,f]
     rw[rem,w,w];linarith only[z,mu0 i.lo (pp A {i.U}).le]
   have o:=K7 (by omega) a (iv i j f) A
   change _<=rr A b g i at o;have u:rr A b Y i<=m A i:=by
     unfold rr jt;rw[tl];exact eT (mx ..) ((s i (l i j)).trans p)
   rw[rrg e] at o;exact sub_le_iff_le_add.mpr (o.trans (by rw[kV];exact add_le_add_right u _))
 have k:((D A {i.U}).card:Real)*m A i<=N n (-890):=
    nb h (dsB h (l i j) A) (c i j) (mx ..)
 have d:=ng h (-900) (-890);have w:=c i j;have m0:=mx A i;simp only[si,Bool.false_eq_true,if_false,rf,inter_self];unfold m at k w m0 ⊢;linarith only[aW k m0,aW d m0,aW w m0,r,mu0 m0 (np h (-890)).le]
lemma C9(hb:4<=b)(q:nu n b<=aV n^(1000+M))(r:M<=510)
 (a:F⊆eF b H) (s:∀ V∈F,p A {V}<=4*cx b):
 SO A b b F ban univ 1 0 M:=
 ⟨by rw[bB];omega,M9,by omega,by omega,λ V i=>(oi0 (a i)).1,s,
 N9,by simp,by decide,by rwa[bB,N2],by omega,λ _=>rfl,λ _ _=>M9⟩
lemma bz(b:Nat)(s:F⊆aY H univ)(X:WoDu n)(A:Fa n)
 (up:Bool) (f:aG n->Real):
 rt X (wd F (sb f)) (mF A b up)=0:=by
 apply tz0;intro i _;rw[wt];apply gF;intro V j;apply rc0;have w:=(pm (dm (s j)).1).2;exact(ivc ..).trans ((cH 2 ((aC aN).trans w.le)).trans (by decide))
lemma D0{F:Fa n}(h:F⊆aY H univ)(hb:4<=b):sh b (wd F (sb f')):=by
 intro i t;obtain⟨V,j,rfl⟩:=wm t;exact(pm (dm (h j)).1).2.trans_le (by omega)
set_option maxHeartbeats 2800000 in
lemma LV(h:bs n b x)(hb:4<=b)(mo:M<=510)(mn:460<=M)
 (nu':nu n b<=aV n^(1000+M)) (loc:LocalB b (x-1) H)
 (th:bS n b<=aV n^540/n) (dz:((aA Z).card:Real)<=2*n*aV n) (gz:Gd Z (aV n^2))
 (l:∀ U,(sb f' U).a<=N n (-990))
 (eu:∀ i∈u,i.U.card≠b-1)
 (ur:∀ f,tot u f=tot (wd (bi H Z) (sb f')++wd (co b H Z) ban++wd (ex b H Z) ban) f)
 (ae:H=A∨A=H∪Z)
 (un:uF b (v++u))
 (su:F⊆to0 b H Z) (hp:∀ V∈F,p A {V}<=4*cx b)
 {B:Fa n} (db:B⊆D H Z)
 {C:WoDu n} (sc:sh (b-1) C) (zc:sw A b C (N n (-780)))
 (wc:wt0 A C<=N n (1940-2*M)) (cc:rt C C (mF A b up)<=N n (-4))
 {x':Real} (oc:rt C (wd (co b H Z) ban) (mF A b up)<=x' + N n (-4))
 (ic:sh b I) (wi:wt0 A I<=N n 20)
 (ie:rt I (I++wd (ex b H Z) ban) (jt A b)<=N n (-5))
 (pl:up=false->C=[]∧I=[]∧∀ f,tot v f=tot (wd B (sb f')++wd F ban) f)
 (d:rep A v ((C++(wd B (sb f')++wd F ban))++I))
 (dg:(rt v v (dgC A (b-1))-tot v (λ i=>dgC A (b-1) i i))/2<=y):
 og A u v up<=x'+y+1/4000:=by
 let D':=wd B (sb f');let L:=D'++wd F ban;let X:=C++L;let O:=wd (co b H Z) ban;let T:=wd (bi H Z) (sb f');let Y:=X++(T++O);let J:=wd (ex b H Z) ban;let E:=I++J;let g:=v++u;let z:=(M:ℤ)-980;have e:rep A g (Y++E):=by
   intro f a;rw[add,d f a,ur];simp only[Y,X,E,L,D',O,T,J,add];ring
 have old(V:aG n)(j:hits H Z V=0):p A {V}=cI (aY H V):=by
   unfold p;rcases ae with rfl|rfl
   · rw[sg]
   rw[tW j,sg]
 have o:=C9 hb nu' mo (H:=H) (A:=A) (F:=co b H Z) (aJ ..) (by
    intro V i;rw[old _ (fm i).2];linarith only[(oi0 (fm i).1).2,cE b])
 have a:=C9 hb nu' mo (H:=H) (λ V j=>(fm (su j)).1) hp;have w:=db.trans (br H Z);have ll:sh b L:=sa (D0 w hb) (sW a);have lx:sh b X:=sa (λ i j=>(sc i j).trans (cJ ..)) ll;have ly:sh b Y:=sa lx (sa (D0 (aO (s:=aY H univ)) hb) (sW o));have jj:sh b J:=by
   intro i j;obtain⟨V,m,rfl⟩:=wm j;exact(pm (dm (fm (fm m).1).1).1).2.le
 have lj:sh b E:=sa ic jj;have ls:sw A b L (N n (z-2)):=sl h (LO h w ae l) (sB (d:=z-4) h a);have xs:sw A b X (N n (z-1)):=sl h zc ls;have ys:sw A b Y (N n z):=sl h xs (sl (e:=z-1) h (LO h aO ae l) (sB (d:=z-4) h o));have xz:sw A b X (N n z):=λ i j=>(xs i j).trans (nl h (by omega))
 have wn:wt0 A D'<=N n 20:=by
   rw[wt0,wt];refine lt0 (b:=∑ _∈B,N n (-990)) (aE ?_) ?_
   · intro V _
     exact(eT (sb f' V).lo (p1B ..)).trans (l V)
   rw[M3,aD];have r:=(P3 (aC (db.trans (show D H Z⊆aA Z from aO)))).trans dz;rw[<-nM n,<-n1 n,aT,nm h] at r;exact nt h (r.trans (show 2*N n (1000+1)<=N n 1002 by
     linarith only[ng h (1000+1) (1002),np h (1000+1)]))
 have wl:wt0 A L<=N n 551:=by rw[oT];exact na h wn (LQ h su th dz hp)
 have wx:wt0 A X<=N n (-2*z-10):=by rw[oT];exact na h wc wl
 have wj:wt0 A J<=N n 560:=by
   rw[wt0,wt];refine lt0 (b:=∑ U∈iA b H,cI (aY H U)) ?_ (loc.2.trans_eq ?_)
   · refine lt0 ?_ (ao (show ex b H Z⊆iA b H from aJ ..)
       λ _ _ _=>by unfold cI pwr;positivity)
     apply aE;intro V j;simp only[ban,N2,old V (fm j).2,le_refl]
   rw[show N n 560=aV n^560 from nn n 560,cW];norm_num
 have we:wt0 A E<=N n 561:=by rw[oT];exact na h wi wj
 have xe:rt X E (jt A b)<=N n (-10):=by
   rw[rev,rb];refine na h ((spd xz ic).trans (nt (e:=-100) h wi)) (lt0 (b:=wt0 A J*N n (-700)) ?_ (nt (e:=-100) h wj));change _<=tot J (m A)*_;rw[<-trt];apply tm;intro i t;have k:=jj i t;obtain⟨V,j,rfl⟩:=wm t;have f:D A {V}=aY H V:=by
     rcases ae with rfl|rfl
     · rw[sg]
     rw[tW (fm j).2,sg]
   have fr:aY H V⊆aY (H∪Z) univ:=by
     rw[<-sg,<-tW (fm j).2,sg];exact dk (bD (bT _)) (Subset.refl _)
   have g:tot D' (sp A b (ban V))=0:=by
     rw[wt];apply gF;intro U l;have r:D A {U}⊆D H Z:=by
       have w':D A {U}⊆aY H U:=by rcases ae with rfl|rfl;rw[sg];rw[n9];exact aO
       rw[nU (w l)] at w';exact w'.trans (S6 (db l))
     have t:ap0 A {V} (sb f' U):=by
       rw[ap0,f];exact Q7 λ e h t=>(dm (vy (fr h)).2).2 (dm (r t)).1
     simp[sp,ban,t]
   unfold jt;rw[tl];apply bj _ (mx ..);rw[add,add,g,ir];exact na h (zc _ k) (epB h (by omega) gz th su a k (by change D A {V}⊆_;rwa[f]))
 have mf:rt X Y (mF A b up)<=x'+6/1000000:=by
   have a1:=nf h ((x7 (up:=up) h a ll).trans (nt h wl));have a2:=nf h ((x7 (up:=up) h o ll).trans (nt h wl));have a3:=nf h ((spd zc ll).trans (nt h wl));have a4:=nf h (cc.trans (nl h (by decide)))
   have c1:rt L C (mF A b up)<=1/1000000:=(LS ..).trans a3;have c2:rt C L (mF A b up)<=1/1000000:=(LS ..).trans ((rev ..).trans_le a3);have a5:=nf h (nl h (by decide:(-4:ℤ)<= -3))
   rw[show Y=X++(T++O) from rfl,ra,ra X T,
     show rt X T (mF A b up)=0 from bz b aO X A up f']
   have k:rt L L (mF A b up)=rt L (wd F ban) (mF A b up):=by
     rw[ra L D',show rt L D' (mF A b up)=0 from bz b w L A up f',ir]
   rw[show X=C++L from rfl,rb,rb C L O,ra C,ra L,k];unfold O;linarith only[a1,a2,a4,a5,c1,c2,oc]
 have sb':tot v (si A g up)<=2/1000000:=by
   cases up
   · obtain⟨rfl,rfl,vr⟩:=pl rfl
     have z1:N n z<=1:=(nl h (by omega:z<=0)).trans_eq (no n)
     have ij:∀ i∈X,D A {i.U}≠∅->i∈g:=λ i l r=>P5 (.inl (vD d (P5 (.inl l)) r));have mu (i)(m':i∈X):m A i<=N n (-900):=by
       rcases P4 (show i∈L from m') with t|t
       · obtain⟨V,j,rfl⟩:=wm t
         exact(eT (sb f' V).lo (p1B ..)).trans ((l V).trans (nl h (by decide)))
       obtain⟨V,j,rfl⟩:=wm t;simp only[m,ban,N2];have w:cx b<=1/pwr (b-1):=by
         rw[uO];exact bV (by unfold pwr;positivity) (fT (by norm_num) (by
            have e:=fZ (b-1) 1;rw[jT,show(b-1).succ=b by omega] at e;exact(Nat.le_add_right ..).trans e.ge))
       linarith only[w,hp V j,I8 h,ng h (-1990) (-900),np h (-900)]
     have o:=Mj h hb lx un ij e ys z1 mu;rw[vr];change wt0 A X<=_ at wl;exact o.trans (by linarith only[nf h (nt (d:=-890) h wl),nf h (xe.trans (nl h (by decide)))])
   have z0:tot v (si A g true)=0:=tz0 λ i _=>by rfl
   rw[z0];norm_num
 have r:=Ko (by omega) un (λ i t=>P5 (.inl t)) d e ys lx ic lj xz ly (np h z).le up
 have aa:=nf h (nt (d:=z) h (nt (d:=z) h wx M9));have bb:=nf h (nt (d:=z) h (nt (d:=z) h we M9));have dd:=nf h (nt (d:=z) h wi);have m':=K9 un eu A up;dsimp only[g,E] at *;linarith only[m',r,mf,dg,aa,bb,dd,sb',nf h (xe.trans (nl h (by decide))),
   nf h (ie.trans (nl h (by decide)))]
set_option maxHeartbeats 3300000 in
set_option maxRecDepth 24576 in
lemma interactions_holds : interactions:=by
 filter_upwards with n
 intro b x h k H _ hf hx M K r t c q h' T i mi u mu _ _ U Z v m' y w;let R:=cC i.1;let W:=cC u.1;let A:=H∪Z;let f:=λ e=>h'*U.w e;have ok(i:gS n)(w:i∈T.C): (cC i.1).card=M∧i.2∈dF (cC i.1) K c r∧iU b H i.2:=
   ⟨(fm (fm w).2.1).2.1,(fm w).2.2⟩
 obtain⟨er,j,ap⟩:=ok i mi;obtain⟨ew,l,as'⟩:=ok u mu;have hb:4<=b:=by exact_mod_cast (show(4:Real)<=b by linarith[(dN h.big).1,h.bL.1])
 have hc:1<=c:=by unfold c;omega
 have eq:q=(r c:Real)/nu M c∨q=0:=by unfold q;split<;>simp
 obtain⟨a,qm,qs⟩:=qScale h hx t eq;have hp:h'<=0:=(oF hc r (by unfold nu;positivity) eq M).1
 have gb:q*bS M c*n<=10*aV n∧-h'*n<=20*aV n:=by
   have z:q*bS M c-h'/2=dD c r/d M:=by unfold bS h';ring
   have e:=(rL h t).2;rw[<-z] at e;constructor<;>linarith only[e,aW hp (O4 n),
     aW (show 0<=q*bS M c by unfold bS nu d;positivity) (O4 n)]
 have bit (V):(sb f V).a<=N n (-990):=by
   have g:0<=U.w V∧U.w V<=2:=by
     simp only[U,pw,c7];split_ifs<;>norm_num
   have r:f V<=0:=fU hp g.1;simp only[sb,eO r];apply eG _ (show(0:Real)<n by linarith[(bw h).1])
   rw[show N n (-990)*n=N n 10 by rw[<-nM n,nm h];rfl]
   have t:=aW (bj g.2 (neg_nonneg.mpr hp)) (O4 n);have u:=aW (fg (h'*U.w V)) (O4 n);unfold f;linarith only[t,u,gb.2,ng h (1) (10),n1 n,np h 10]
 obtain⟨dz,gz,_⟩:=pF h t hf j l;have th:=(i6 h t.1.1 (R:=univ) (by rw[bB];omega) hf).2.1
 have loc:LocalB b (x-1) H:=t.1.1.2;have cut:∃ d:Nat,d<=510∧460<=d∧nu n b<=aV n^(1000+d)∧(q=0∨d=460):=by
   by_cases g:x-1<=46/100
   · refine⟨460,by decide,M9,?_,Or.inr rfl⟩
     rw[h.mean,cW];apply jv (by linarith[(bw h).1]);push_cast;linarith
   refine⟨510,M9,by decide,?_,Or.inl (bA g)⟩
   rw[h.mean,cW];apply jv (by linarith[(bw h).1]);push_cast;linarith[h.hi]
 obtain⟨d,mo,mn,nu',ct⟩:=cut;have ueq:U.ts=pT c H R W q:=by simp only[U,pw,c7,N2];rfl
 obtain⟨no,un,up⟩:=pc hb H Z f q R W (c5 c H i.2 u.2);have yu:∀ i∈y,i.U.card≠c:=λ i k=>no i (Q4 k).1;have o (V)(w:V∈eF b H):p H {V}<=2*cx b:=by rw[p,sg];exact(oi0 w).2
 have mn':og H y m' false<=0+0+1/4000:=by
   have ov (V)(k:V∈to0 b H Z):p H {V}<=4*cx b:=by
     linarith only[o V (fm k).1,cE b]
   refine LV (C:=[]) (I:=[]) h hb mo mn nu' loc th dz gz bit yu (LU b H Z f) (.inl rfl) un (Subset.refl _) ov (Subset.refl _) (by simp[sh]) (λ _ _=>(np h _).le) (np h _).le (np h _).le (by rw[ir];exact(np h _).le) (by simp[sh]) (np h _).le (np h _).le (λ _=>⟨rfl,rfl,vE b H Z f⟩) (by intro f _;rw[vE];simp[Z]) ?_
   have g (j)(r:j∈m') (i):dgC H c j i=0:=bA λ a=>no j (Q4 r).1 a.2.1;have z:=@tz0 n m';rw[rt,z (λ i j=>z λ t _=>g i j t),z (λ i j=>g i j i)];norm_num
 let C:=cw b H Z R q++cw b H Z W q;let I:=wd (fans c H i.2 u.2) ban;let F:=fb b H Z;have fw(V:aG n)(e:V.card=M):SO A b c (cl c H Z V) (cb q) V q 800 0:=
   cf hb rfl (by rw[e];exact t.2.2.2.1.1) a (by rwa[e]) qs
 have so:sw A b (wd (co b H Z) ban) (N n (-460)):=by
   refine sB h (C9 hb nu' mo (H:=H) (aJ ..) ?_);intro V r;rw[p,tW (fm r).2];exact(o V (fm r).1).trans (by linarith[cE b])
 have g(V:aG n)(e:V.card=M):wt0 A (cw b H Z V q)<=2*q*nu M c∧
    rt (cw b H Z V q) (wd (co b H Z) ban) (mF A b true)<=
    q*cr0 b H Z V+N n (-100):=by
   rw[<-e];exact Kq h hb rfl (by rw[e];exact t.2.2.2.1.1) a (by rw[e];exact gb.1) dz so
 obtain⟨r1,r2⟩:=g R er;obtain⟨w1,w2⟩:=g W ew;have z:wt0 A C<=4*(q*nu M c):=by rw[oT];linarith only[r1,w1]
 have y':wt0 A C<=N n 1002:=by
   linarith only[z,qm,ng h (1000) (1002),nM n,np h 1002]
 have wc:wt0 A C<=N n (1940-2*d):=by
   rcases ct with t|t
   · rw[t,eL,ei] at z;exact z.trans (np h _).le
   exact y'.trans (nl h (by omega))
 have s:=sa (sW (fw R er)) (sW (fw W ew));have cc:rt C C (mF A b true)<=N n (-4):=by rw[ra];exact na h ((x7 h (fw R er) s).trans (nt (e:=-10) h y')) ((x7 h (fw W ew) s).trans (nt (e:=-10) h y'))
 have zc:sw A b C (N n (-780)):=sl h (sB (d:=-790) h (fw R er)) (sB (d:=-790) h (fw W ew));have ic:∀ i∈I,i.U.card=b:=by
   intro i j;obtain⟨U,l,rfl⟩:=wm j;exact(fv l hb).1
 have fv':∀ V∈F,p A {V}<=4*cx b:=by
   intro V i;refine(LR (fm i).2).trans ?_;linarith only[o V (fm (fm i).1).1]
 obtain⟨wi,ie⟩:=Mi h hb (h7 j).1 (h7 l).1 ap as';have ww:rep A w (C++(wd F ban++I)):=by
   unfold w;rw[ueq];exact Kr hb R W q H i.2 u.2 f
 have dg:=LC ww (by
   intro i h;rcases P4 h with k|k
   · obtain⟨V,l,rfl⟩:=wm k
     have e:V.card=b:=(pm (oi0 (fm (fm l).1).1).1).2;change V.card≠b-1;omega
   rw[ic _ k];omega) a rfl
 have plus':og A y w true<=q*(cr0 b H Z R+cr0 b H Z W)+
     q^2*pV c H Z R W+1/4000:=by
   have up':uF b (w++y):=by unfold w;rw[ueq];exact up
   refine LV (C:=C) (A:=A) (Z:=Z) h hb mo mn nu' loc th dz gz bit yu (LU b H Z f) (.inr rfl) up' (aJ ..) fv' (kq _) s zc wc cc ?_ (λ i j=>(ic i j).le)
     wi ie (by simp) ?_ dg
   · rw[rb]
     linarith only[r2,w2,ng h (-100) (-4),np h (-4)]
   change rep A w ((C++(wd ∅ (sb f)++wd F ban))++I);simpa[wd] using ww
 unfold vA;change og A y w true+_<=q*(cr0 b H Z R+cr0 b H Z W)+q^2*pV c H Z R W+_;linarith only[plus',mn']
lemma want_holds : want := assemble interactions_holds
end
end OMA.S_erdos_1156.PlantCalc.Avoid.Duo
namespace OMA.S_erdos_1156.PlantCalc.Avoid
open Real Finset Filter Classical
noncomputable section
variable {n b k M K:Nat}{A H P S:Mo n}{t u v:Word n}{x:Real}{r:fB}
def locSingleAt (b k:Nat)(y:Real)(H:Mo n)(M K:Nat)(r:fB):=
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
   net b H i.2 h (B s i) j true+cost b H i.2<=z+4)
def locSingle:=Reg λ n b x=>∀ k (H:Mo n),kU n k->(dE b H).Nonempty ->
 (996/1000 < x->∀ M K r,fQ b k (x-1) H M K r->locSingleAt b k (x-1) H M K r)
def oi (A S:Mo n)(i:Test n):=i.a*(p A (S∪{i.U})-p A S*p A {i.U})
def row (A S:Mo n)(t:Word n):=(t.map (oi A S)).sum
lemma I9 (A S:Mo n)(t:Word n):row A S (a7 A S t)=row A S t:=by
 induction t with
 | nil=>rfl
 | cons i t ih=>
   by_cases e:c6 A S i
   · have h:p A (S∪{i.U})=p A S*p A {i.U}:=by
       rw[p,p,p,e3];unfold cI pwr;rw[cQ e,cr];field_simp
     have j:oi A S i=0:=by rw[oi,h,O1,ei]
     simpa[row,a7,e,j] using ih
   simpa[row,a7,e] using bZ (oi A S i+·) ih
def sT (A S:Mo n)(u:Word n):Word n->Real
 | []=>0
 | i::t=>
   let Y:Mo n:={i.U}
   let w:=t++u
   sT A S u t+i.a*min (p A (S∪Y)+p A S*p A Y)
     (c4 A (S∪Y) w+p A S*c4 A Y w+p A Y*c4 A S (i::w))
set_option maxHeartbeats 1500000 in
lemma D1 (S:Mo n)(s:f8 A (v++u)):
 let l:=(d9 A 1).1;let h:=(d9 A 1).2;let a:=e9 A S l h u v;let b:=e9 A S h l u v
 a<= p A S-row A S v∧p A S-row A S v<= b∧b-a<= sT A S u v:=by
 induction v with
 | nil=>simp[e9,row,sT]
 | cons i v ih=>
   rw[fA] at s;obtain⟨g,f,d⟩:=ih (i4 s);let Y:Mo n:={i.U};let w:=v++u;let l:=(d9 A 1).1;have m (T:Mo n) {z:Word n} (hz:f8 A z):0<= l T z∧l T z<= p A T:=by
     obtain⟨a,b,c,d⟩:=g9 A 1 T z hz;exact⟨a,b.trans (c.trans d)⟩
   have a:=m S s;have b:=m Y (i4 s);have c:=m (S∪Y) (i4 s);have j:=bk a.2 b.2 b.1 (pp ..).le;have k:=ak a.1 b.1;have e:p A (S∪Y)-l S (i::w)*l Y w-(l (S∪Y) w-p A S*p A Y)<=
     min (p A (S∪Y)+p A S*p A Y)
      (c4 A (S∪Y) w+p A S*c4 A Y w+p A Y*c4 A S (i::w)):=by
     obtain⟨r,t⟩:=xh S s;exact N7 (by linarith only[k,c.1]) (by linarith only[r,t])
   dsimp only[e9,sT];rw[(nZ A (S∪{i.U}) (v++u)).2,(nZ A S (i::(v++u))).2,
     (nZ A {i.U} (v++u)).2]
   simp only[row,gH,gI,oi] at g f ⊢;refine⟨?_,?_,?_⟩
   · linarith only[g,bj j i.lo]
   · linarith only[f,bj c.2 i.lo]
   linarith only[d,bj e i.lo]
def rad (A S:Mo n)(t:Word n):=sT A S (f5 A S t) (a7 A S t)
def sU (A:Mo n)(up:Bool):Fn n:=if up then (d9 A 2).1 else (d9 A 2).2
lemma LW (S:Mo n)(s:f8 A t)(z:Bool):
 |sU A z S t-(p A S-row A S t)|≤ rad A S t:=by
 obtain⟨a,b,c⟩:=D1 S (nQ S s);rw[I9] at a b;obtain⟨e,f⟩:=bracket (g9 A 1) (ou A S t) (nQ S s);rw[uM] at e f;obtain⟨g,h⟩:=vc S s;have y (l u x p q d:Real) (a:l<= x) (b:x<= u) (c:u-l<= d)
     (e:l<= q) (f:q<= u) (g:0<= q) (h:q<= p) (v:Real) (m:l<= v) (r:v<= u):
     |min p (max 0 v)-x|≤ d:=by
   have j:l<= min p (max 0 v):=N7 (e.trans h) (m.trans (fy ..));have k:min p (max 0 v)<= u:=(eK ..).trans (max_le (g.trans f) r);exact abs_le.mpr ⟨by linarith,by linarith⟩
 cases z
 · exact y _ _ _ _ _ _ a b c e f g h _ (a.trans b) M9
 exact y _ _ _ _ _ _ a b c e f g h _ M9 (a.trans b)
def a9 (A:Mo n)(i:Test n):=i.a*p A {i.U}
def g8 (A:Mo n)(t:Word n):=∀ i∈t,a9 A i<=1/2
lemma Jd (s:g8 A t):f8 A t:=λ i j=>(s i j).trans_lt (by norm_num)
lemma Jf {x y:Real}(a:0<= x)(b:x<= y)(c:y<=1/2): |log (1-x)+x|≤2*y^2:=by
 have e:0<1-x:=by linarith
 have j:=cX (inv_pos.mpr e);rw[lF] at j;have u:(1-x)⁻¹<=1+x+2*x^2:=(inv_le_iff_one_le_mul₀ e).mpr
   (by nlinarith only[ak (sub_nonneg.mpr (b.trans c)) (bH x)])
 exact abs_le.mpr ⟨by linarith[kI a b 2],by linarith[cX e,bH y]⟩
lemma Ji {i:Test n}(s:f8 A t)(m:a9 A i<=1/2)(z:Bool):
 |log (1-i.a*sU A z {i.U} t)-(-a9 A i+i.a*row A {i.U} t)|≤
 2*(a9 A i)^2+i.a*rad A {i.U} t:=by
 obtain⟨a,b,c,d⟩:=g9 A 2 {i.U} t s;have j:0<= sU A z {i.U} t∧sU A z {i.U} t<= p A {i.U}:=by
   cases z
   · exact⟨(a.trans b).trans c,d⟩
   exact⟨a,b.trans (c.trans d)⟩
 have e:=Jf (ak i.lo j.1) (bj j.2 i.lo) m;have h: |i.a*(sU A z {i.U} t-(p A {i.U}-row A {i.U} t))|≤ i.a*rad A {i.U} t:=by
   rw[lG,cK i.lo];exact bj (LW {i.U} s z) i.lo
 unfold a9 at *;exact abs_le.mpr ⟨by linarith only[(abs_le.mp e).1,(abs_le.mp h).2],
   by linarith only[(abs_le.mp e).2,(abs_le.mp h).1]⟩
def bil (A:Mo n)(t u:Word n):=(t.map (λ i=>i.a*row A {i.U} u)).sum
def d4 (A:Mo n)(t:Word n):=(t.map (a9 A)).sum
def oM (A:Mo n)(u t:Word n):=
 -d4 A t+bil A t u+
 (bil A t t-(t.map λ i=>i.a*oi A {i.U} i).sum)/2
lemma Jj (A:Mo n)(t u:Word n)(i:Test n):
 bil A t (i::u)=i.a*row A {i.U} t+bil A t u:=by
 induction t with
 | nil=>simp[bil,row]
 | cons j t ih=>
   simp only[bil,row,gH,gI] at ih ⊢;have h:j.a*oi A {j.U} i=i.a*oi A {i.U} j:=by
     unfold oi;rw[union_comm];ring
   linarith only[ih,h]
lemma Jl (A:Mo n)(t u:Word n)(i:Test n):
 oM A u (i::t)=(-a9 A i+i.a*row A {i.U} (t++u))+oM A u t:=by
 have a (z:Word n):bil A (i::t) z=i.a*row A {i.U} z+bil A t z:=by simp[bil]
 rw[oM,oM,a,a,Jj];simp only[row,mV,mW,gH,gI,d4];ring
def sD (A:Mo n)(u:Word n):Word n->Real
 | []=>0
 | i::t=>2*a9 A i^2+i.a*rad A {i.U} (t++u)+sD A u t
lemma sE (z:Bool)(s:g8 A (t++u)):
 |d3 (sU A z) u t-oM A u t|≤ sD A u t:=by
 induction t with
 | nil=>simp[d3,oM,d4,bil,sD]
 | cons i t ih=>
   rw[fA] at s;have a:g8 A (t++u):=λ j h=>s j (cB _ h);rw[d3,Jl,add_sub_add_comm,sD];exact(abs_add_le ..).trans (N1
     (Ji (Jd a) (s i dP) z) (ih a))
lemma D2 (s:g8 A t): -2*d4 A t<= oy A t:=by
 induction t with
 | nil=>simp[oy,d3,d4]
 | cons i t ih=>
   have a:=xX (ak i.lo (pp A {i.U}).le) (s i dP);have b:=ih λ j h=>s j (cB _ h);simp only[oy,d3,d4,gH,gI,a9] at b ⊢;rw[eV];exact N1 a b
def vF (b:Nat)(H P:Mo n)(h:Real)(U:Data n)(j:Test n->Bool):=
 let w:=λ e=>h*U.w e
 let t:=b9 b H P w
 let d:=f5 H P t
 let v:=a7 H P t
 let a:=(U.ts++v).filter j
 U.l+(∑ e∈aY H univ,(w e)^2/8)+oM (H∪P) d a-oM H d v+cost b H P
def vH (b:Nat)(H P:Mo n)(h:Real)(U:Data n)(j:Test n->Bool):=
 let t:=b9 b H P (λ e=>h*U.w e)
 let d:=f5 H P t
 let v:=a7 H P t
 let a:=U.ts++v
 sD (H∪P) d (a.filter j)+sD H d v+2*d4 (H∪P) (a.filter λ i=> !j i)
set_option maxHeartbeats 2400000 in
lemma yT {h:Real}{U:Data n}(j:Test n->Bool)
 (a:g8 H (b9 b H P (λ e=>h*U.w e)))
 (g:g8 (H∪P) (U.ts++b9 b H P (λ e=>h*U.w e))):
 vF b H P h U j-vH b H P h U j<= net b H P h U (2,j) false+cost b H P∧
 net b H P h U (2,j) true+cost b H P<= vF b H P h U j+vH b H P h U j:=by
 let t:=b9 b H P (λ e=>h*U.w e);let d:=f5 H P t;let v:=a7 H P t;let y:=U.ts++v;let z:=y.filter λ i=> !j i;have dv:g8 H (v++d):=by
   intro i hi;apply a;rcases P4 hi with e|e <;> exact(Q4 e).1
 have m:g8 (H∪P) y:=by
   intro i hi;apply g;exact P5 ((P4 hi).imp id λ e=>(Q4 e).1)
 have ds:g8 (H∪P) z:=λ i hi=>m i (Q4 hi).1;have num:g8 (H∪P) (y.filter j++d):=by
   intro i hi;rcases P4 hi with e|e
   · exact m i (Q4 e).1
   exact g i (P5 (.inr (Q4 e).1))
 have o:0<= d4 (H∪P) z:=by
   apply gW;intro x hx;obtain⟨i,_,rfl⟩:=R0 hx;exact ak i.lo (pp ..).le
 have p:=(abs_le.mp (sE false num)).1;have q:=(abs_le.mp (sE true num)).2;have r:=(abs_le.mp (sE false dv)).1;have s:=(abs_le.mp (sE true dv)).2;have w:=D2 ds;simp only[vF,vH,net,bound,rG,sU,Bool.false_eq_true,↓reduceIte] at p q r s ⊢;constructor
 · linarith only[p,s,w]
 linarith only[q,r,o]
lemma uU (v:g8 A t)(w:g8 A u):g8 A (t++u):=
 λ i hi=>(P4 hi).elim (v i) (w i)
lemma x8 (A S:Mo n){w:aG n->Real}(hw:∀ e,-1/2<= w e):
 g8 A (i5 S w):=by
 intro i hi;obtain⟨e,_,rfl⟩:=R0 hi;have p1:p A {e}<=1:=div_le_self (by norm_num) (fW (by norm_num))
 have p2:1-exp (min (w e) 0)<=1/2:=by
   linarith[fg (min (w e) 0),N7 (hw e) (by norm_num:-1/2<=(0:Real))]
 exact(aW p2 (pp ..).le).trans (by linarith)
lemma wK {w:aG n->Real}(hw:∀ e,-1/2<= w e)
 (v:d5 b H P) (S:Mo n):g8 (H∪P) (b9 b H S w):=by
 apply uU (x8 _ _ hw);intro i hi;obtain⟨U,j,rfl⟩:=R0 hi;have z:0<(D (H∪P) {U}).card:=by
   obtain⟨e,m,h⟩:=not_subset.mp (v _ (P0 (mem_toList.mp j)).1);exact P9 ⟨e,P1 ⟨by simpa[aA] using m,h⟩⟩
 rw[a9,ban];change 1*p (H∪P) {U}<=_;rw[N2];exact bV (by norm_num) (ix (by norm_num) z.ne')
lemma wL {q h s:Real}(hf:(dE b H).Nonempty)(v:d5 b H P)
 (l:0<= s) (u:s<=2) (a:q<=1/4) (c:-1/4<= h) (i:gS n):
 let U:=c7 b H q s i;let t:=b9 b H P (λ e=>h*U.w e)
 g8 H t∧g8 (H∪P) (U.ts++t):=by
 intro U t;have w:∀ e,-1/2<= h*U.w e:=by
   intro e;dsimp[U,c7];split
   · linarith[aW c l]
   norm_num
 have j:=wK w (oH hf) P;rw[union_empty] at j;exact⟨j,uU (x8 _ _ (λ _=>by linarith[bj a l])) (wK w v P)⟩
lemma D3 (p:fQ b k (x-1) H M K r):(n:Real)-M<= iy (x-1)*n:=by
 obtain⟨P,u⟩:=p.2.2.1;obtain⟨v,j,_⟩:=O6 u;have a:=(O6 (O6 v).1).2.2;rw[cC,dV (bT _),bB] at j;have z:(fz P).card<= n:=by simpa using gA (fz P)
 rw[<-j,gX z];linarith only[a]
set_option maxHeartbeats 1500000 in
lemma LX (a:bs n b x)(p:fQ b k (x-1) H M K r)(u:46/100 < x-1):
 1000*(n:Real)^2<= nu M (b-1):=by
 obtain⟨nn,_,s,_,_,_,v⟩:=bw a;have np:0<(n:Real):=by linarith
 have m:=D3 p;have z:iy (x-1)=142/1000:=by
   dsimp[iy];split_ifs <;> norm_num <;> linarith
 rw[z] at m;have cb:((b-1:Nat):Real)<= b:=P3 (cJ ..);have y:((b:Real))<= n/2000:=by
   linarith only[a.bL.2,(dN a.big).2.1,(dN a.big).2.2.2.1,a.big]
 have j:bE n (-451/1000)<=(6/7:Real)^(b-1):=by
   have d:=gL (by norm_num:(0:Real)<(2^9)⁻¹)
     (by norm_num:((2:Real)^9)⁻¹<=(6/7)^40)
   rw[lF,hL,hL] at d;push_cast at d;apply(fD (jX np _) (by positivity)).mp
   rw[eX np,hL];linarith only[bj d (O4 (b-1)),
     aW (cb.trans a.bL.2) (show 0<= log 2 by linarith[gG]),
     (dN a.big).2.2.2.2,a.big]
 have o:=ratioNu (n:=n) (c:=b-1) (m:=M) (show 0<=(6/7:Real) by norm_num) (by linarith)
 have k:bE n (-451/1000)*nu n (b-1)<= nu M (b-1):=
   (aW j (by unfold nu;positivity)).trans o
 have l:(n:Real)*aV n^9<= bE n (-451/1000)*nu n b:=by
   rw[a.mean,cW];unfold bE;rw[<-hN np,cY,<-rpow_add_one np.ne'];exact jv (by linarith) (by push_cast;linarith)
 have t:=a.small.2.2.2;have g:2000*aV n^2<= aV n^9:=by
   have gt:=fT (show 1<= aV n by linarith) (by decide:2<=7)
   have q:2000<= aV n^7:=by nlinarith
   rw[show 9=7+2 by rfl,cr]
   exact aW q (bH _)
 have tp:0 < aV n:=by linarith
 apply gs _ (show 0<2*aV n^2 by positivity)
 linarith only[bj v (show 0<= bE n (-451/1000) by unfold bE;positivity),
   bj l np.le,aW g (bH (n:Real)),bj k (show 0<=2*aV n^2 by positivity)]
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 24576 in
lemma x9 (a:bs n b x)(p:fQ b k (x-1) H M K r)(hx:996/1000 < x):
 let c:=b-1;let V:=nu M c;let m:=(r c:Real);let f:=dD c r;let q:=if x-1<=46/100 then m/V else 0;let s:=1+10/bE n (1/5)
 q<=1/4∧ -1/4<=2*(q*V*d c-f)/d M∧
 q*m<= m^2/V∧m^2/V<= q*m+1/1000∧
 (s-1)^2*(f^2/d M+q*m)<=1:=by
 intro c V m f q s;have nn:=(bw a).1;have np:0<(n:Real):=by linarith
 have cp:1<= c:=by unfold c;have:=(bw a).2.1;omega
 have cb:(c:Real)<= b:=P3 (cJ ..);have pm:=p.2.2.2.1;have z:85*(n:Real)<=100*M:=by exact_mod_cast pm.1
 have d1:(n:Real)^2<=10*d M:=by rw[d,cG];nlinarith
 have dp:0 < d M:=by nlinarith
 obtain⟨w,_,fp,fm⟩:=fR p.2.2.2.2.2.1 cp;have mn:m<= n:=w.trans (P3 pm.2.1);have mm:=kI (show 0<= m from O4 _) mn 2;have fn:f<= n*(b:Real):=fm.trans (bk (P3 pm.2.1) cb (O4 _) np.le);have t:=a.small.2.2.2;have tp:1<= aV n:=by linarith
 have ht:aV n^200=bE n (1/5):=by rw[cW];norm_num
 have hr:1000*aV n^200<= n:=by
   refine aM (b:=aV n^201) ?_ ?_
   · rw[pow_succ' (aV n) 200];exact aW t (by positivity)
   refine(fT tp (show 201<=1000 by decide)).trans_eq ?_
   rw[cW];norm_num[bE]
 have hi:(n:Real)^2<= aV n^200*V:=denseNu a hx (D3 p);have vp:0 < V:=pos_of_mul_pos_right ((by positivity:(0:Real)<(n:Real)^2).trans_le hi) (by positivity)
 have nq:4*(n:Real)<= V:=by
   apply gs _ (show 0 < aV n^200 by positivity)
   linarith only[hi,aW hr np.le,bH (n:Real)]
 have v:m^2/V<= aV n^200:=(bW vp).mpr (mm.trans hi);have e:q<=1/4∧0<= q∧q*m<= m^2/V∧m^2/V<= q*m+1/1000:=by
   unfold q;split
   · have l:m/V*m=m^2/V:=by ring
     rw[l];exact⟨(bW vp).mpr (by linarith),N8 (O4 _) vp.le,M9,by linarith⟩
   next h=>
     have o:m^2/V<=1/1000:=(bW vp).mpr
       (by linarith only[mm,LX a p (jI h)])
     rw[eL];exact⟨by norm_num,M9,by positivity,by linarith⟩
 refine⟨e.1,?_,e.2.2.1,e.2.2.2,?_⟩
 · apply(dC dp).mpr
   linarith only[d1,fn,bj (bw a).2.2.1 np.le,
     ak (ak e.2.1 vp.le) (show 0<= d c from O4 _),bH (n:Real)]
 have g:f^2/d M<=10*aV n^2:=by
   apply(bW dp).mpr;have j:=kI fp (fn.trans (bj a.small.2.1 np.le)) 2;linarith only[j,aW d1 (bH (aV n))]
 have l:1000<= aV n^200:=t.trans (ix tp (by decide))
 have y:10*aV n^2<= aV n^200:=by
   linarith only[a8 t (by decide:2<200),bH (aV n)]
 unfold s;rw[add_sub_cancel_left,<-ht,mA,du];apply(bW (by positivity)).mpr
 linarith only[e.2.2.1,v,g,y,aW l (show 0<= aV n^200 by positivity),l]
variable {l j a:Nat}{R U:aG n}
def arc (R U:aG n)(k l:Nat):=(R.powersetCard k).filter λ V=>(V∩U).card=l
lemma D4 (h:bs n b x)(hr:85*n<=100*R.card)
 (hu:U.card<= b) (hk:k<= b) (hl:l<= k):
 ((arc R U k l).card:Real)<=(R.powersetCard k).card*bE n (-999/1000)^l:=by
 have s:1000*b<= n:=by exact_mod_cast (bw h).2.2.1
 have m:((n+1-l:Nat):Real)<=2*((R.card+1-l:Nat):Real):=by exact_mod_cast (by omega:n+1-l<=2*(R.card+1-l))
 have p:0<= bE n (-999/1000):=by unfold bE;positivity
 have u:(U.card:Real)*k<=(b:Real)*b:=
   bk (P3 hu) (P3 hk) (O4 _) (O4 _)
 have z:=lL (R:=R) (t:=k) U (l:=l) (by omega) p (by
   linarith only[u,boundD h (hl.trans hk),bj m p,bH (b:Real)])
 rw[jM] at z;exact aM (P3 (aC λ V hv=>
   O7 ⟨(O6 hv).1,(O6 hv).2.ge⟩)) z
lemma Jm (h:bs n b x)(hu:U.card<= b)(hk:b<= k+1)(hl:l<= k)(R:aG n):
 ((arc R U k l).card:Real)<= b*((b:Real)*n)^(k-l):=by
 have m:(arc R U k l).card<=(U.powersetCard (U.card-l)×ˢR.powersetCard (k-l)).card:=by
   apply lI (λ V=>(U\V,V\U))
   · intro V i
     obtain⟨v,e⟩:=O6 i;obtain⟨w,y⟩:=O8 v;exact S8 ⟨O9 ⟨aO,
       by rw[kH,e]⟩,O9 ⟨aO.trans w,
       by rw[kH,cU,e,y]⟩⟩
   intro V _ W _ e;obtain⟨a,c⟩:=Prod.mk.inj e;ext v;have f:=S9 a v;have g:=S9 c v;simp only[ag] at f g;tauto
 rw[iT,aP,aP] at m;have r:R.card<= n:=by simpa using gA R
 have w:U.card.choose (U.card-l)<= b*b^(k-l):=by
   have z:=gv hu (U.card-l);refine(fd ..).trans (z.trans ?_);rw[<-pow_succ'];exact fT (by have:=(bw h).2.1;omega) (by omega)
 rw[mX,<-aT];exact_mod_cast m.trans (ig w
  ((fd ..).trans (gv r (k-l))))
lemma wM (h:bs n b x)(lo:a<= l)(hi:2*l<= b)(u:a<=3):
 bE n (-999/1000)^l*2^d l<= bE n (1/100-a):=by
 have np:0<(n:Real):=by linarith only[(bw h).1]
 have e:=h.big;have p:0<= log 2:=by linarith[gG]
 have z:0<= log n:=by linarith
 have a1:(a:Real)<= l:=by exact_mod_cast lo
 have a2:(a:Real)<=3:=by exact_mod_cast u
 unfold bE;apply(fD (by positivity) (by positivity)).mp
 rw[fj (by positivity) (by positivity),hL,eX np,eX (by norm_num:(0:Real)<2),
   eX np,d,cG]
 by_cases s:(l:Real)<=6
 · have q:((l:Real)-1)*log 2/2-999/1000*log n<= -998/1000*log n:=by
     linarith only[e,aW s p,p,hI]
   linarith only[bj q (O4 l),aW a1 z,aW a2 z,z]
 have q:((l:Real)-1)*log 2/2-999/1000*log n<= -4988/10000*log n:=by
   linarith only[(dN e).2.2.2.2,p,z,
     aW ((show 2*(l:Real)<= b by exact_mod_cast hi).trans h.bL.2) p]
 linarith only[bj q (O4 l),aW (iV s) z,aW a2 z,z]
lemma yc (h:bs n b x)(lo:b<=2*l)(hi:b<= k+1)(v:l+j<= k)(w:j<=2):
 b*((b:Real)*n)^(k-l)*eo k l<= bE n (1/100-j):=by
 have np:0<(n:Real):=by linarith only[(bw h).1]
 have bp:(0:Real)<b:=P7 (by have:=(bw h).2.1;omega)
 have e:=h.big;have p:0<= log 2:=by linarith[gG]
 have z:0<= log n:=by linarith
 have kl:(j:Real)<=(k:Real)-l:=kP.mpr (by exact_mod_cast (by omega:j+l<= k))
 have j2:(j:Real)<=2:=by exact_mod_cast w
 have m:0<=(k:Real)-l:=(O4 j).trans kl;have v1:(b:Real)<=(k:Real)+1:=by exact_mod_cast hi
 have v2:(b:Real)<=2*l:=by exact_mod_cast lo
 have r:=aW h.bL.1 p;have g:=(dN e).2.2.2.2;have t:=(bsmall h).2;unfold eo cx bE;apply(fD (by positivity) (by positivity)).mp
 rw[fj (by positivity) (by positivity),fj bp.ne' (by positivity),hL,
   fj bp.ne' np.ne',fj (by positivity) (by positivity),eX np,
   eX (by norm_num:(0:Real)<2),eX (by norm_num:(0:Real)<2),
   gX (show l<= k by omega),d,d,cG,cG]
 by_cases s:(k:Real)-l<=5
 · have q:log b+log n-((k:Real)+l-1)*log 2/2<= -999/1000*log n:=by
     linarith only[e,t,r,g,aW v1 p,aW s p,hI]
   linarith only[bj q m,aW kl z,aW j2 z,t,z]
 have q:log b+log n-((k:Real)+l-1)*log 2/2<= -49/100*log n:=by
   linarith only[e,t,r,g,aW v1 p,aW v2 p,hI]
 linarith only[bj q m,aW (iV s) z,aW j2 z,t,z]
set_option maxHeartbeats 1600000 in
lemma D5 (h:bs n b x)(hr:85*n<=100*R.card)(hu:U.card<= b)
 (hk:k<= b) (hw:b<= k+1) (aa:a<=3) (jj:j<=2) (lo:a<= l) (hi:l+j<= k):
 ((arc R U k l).card:Real)*eo k l<= nu R.card k*bE n (1/100-a)+bE n (1/100-j):=by
 have y:0<= eo k l:=by unfold eo cx;positivity
 rcases jC (2*l) b with e|e
 · refine(aW (D4 h hr hu hk (by omega:l<= k)) y).trans ?_
   rw[aP,eo,
     show ∀ r z q t:Real,r*z*(q*t)=r*q*(z*t) by intros;ring]
   exact(bj (wM h lo e aa) (show 0<= nu R.card k by unfold nu;positivity)).trans
      (bJ (by unfold bE;positivity))
 exact((aW (Jm h hu hw (by omega:l<= k) R) y).trans (yc h e hw hi jj)).trans
   (ej (by unfold nu bE;positivity))
def rQ (R U:aG n)(k a j:Nat):=
 (R.powersetCard k).filter λ V=>a<=(V∩U).card∧(V∩U).card+j<= k
lemma yU (h:bs n b x)(hr:85*n<=100*R.card)(hu:U.card<= b)
 (hk:k<= b) (hw:b<= k+1) (aa:a<=3) (jj:j<=2):
 (∑ V∈rQ R U k a j,eo k (V∩U).card)<=
   ((k:Real)+1)*(nu R.card k*bE n (1/100-a)+bE n (1/100-j)):=by
 let B:=Icc a (k-j);by_cases m:j<= k
 · have f (V) (hv:V∈rQ R U k a j):(V∩U).card∈B:=by
     obtain⟨_,l,u⟩:=O6 hv;exact fo.mpr ⟨l,by omega⟩
   rw[<-hH (g:=λ V=>(V∩U).card) f];refine(aE (s:=B) (g:=λ _=>nu R.card k*bE n (1/100-a)+bE n (1/100-j)) ?_).trans ?_
   · intro l hl
     obtain⟨v,w⟩:=fo.mp hl;refine aM ?_ (D5 h hr hu hk hw aa jj v (by omega))
     have e:(rQ R U k a j).filter (λ V=>(V∩U).card=l)=arc R U k l:=by
       ext V;simp only[rQ,arc,ac];exact⟨λ h=>⟨h.1.1,h.2⟩,λ h=>⟨⟨h.1,by rw[h.2];omega⟩,h.2⟩⟩
     rw[e,<-aD,<-M3];exact gN (aX rfl λ V hv=>by rw[(O6 hv).2])
   rw[M3,aD];have z:B.card<= k+1:=by rw[show B=Icc a (k-j) by rfl,lq];omega
   exact aW (by exact_mod_cast z) (by unfold nu bE;positivity)
 have e:rQ R U k a j=∅:=by
   apply kK;intro V hv;have:=(O6 hv).2.2;omega
 rw[e,sum_empty];unfold nu bE;positivity
set_option maxHeartbeats 1500000 in
lemma Jn {V:aG n}(v:V.card=k)(hs:D A S⊆aI U)
 (q:(aI V∩aA A).card<=2):
 p A (S∪{V})<=4*p A S*eo k (V∩U).card:=by
 have y:D A {V}=aI V\aA A:=by simp[D,aA]
 have u:D A {V}∩D A S⊆aI (V∩U):=by
   intro e he;obtain⟨a,b⟩:=Q2 he;rw[y] at a;obtain⟨j,c⟩:=O8 (P0 a).1;exact O9 ⟨subset_inter j (O8 (hs b)).1,c⟩
 have w:(D A S).card+(aI V).card<=2+(D A (S∪{V})).card+(V∩U).card.choose 2:=by
   have j:=aC u;rw[aI,aP,cU] at j;have z:=bO (aI V) (aA A);rw[<-y] at z;rw[e3];have t:=cA (D A S) (D A {V});omega
 have g:=fT (by norm_num:(1:Real)<=2) w
 rw[cr,cr,cr] at g;rw[eo,fS v,d,fH];unfold p cI pwr;field_simp;linarith only[g]
lemma xA (h:bs n b x)(hr:85*n<=100*R.card)(hu:U.card<= b)
 (hk:k<= b) (hw:b<= k+1) (aa:a<=3) (jj:j<=2)
 (hs:D A S⊆aI U) (f:P⊆rQ R U k a j)
 (g:∀ V∈P,(aI V∩aA A).card<=2):
 (∑ V∈P,p A (S∪{V}))<=
   4*p A S*(((k:Real)+1)*(nu R.card k*bE n (1/100-a)+bE n (1/100-j))):=by
 have z:0<=4*p A S:=ak (by norm_num) (pp ..).le
 refine aM ?_ (bj (yU h hr hu hk hw aa jj) z);rw[M4];refine aM ?_ (ao f (λ _ _ _=>
   ak z (by unfold eo cx;positivity)))
 exact aE λ V hv=>
   Jn (O8 (O6 (f hv)).1).2 hs (g V hv)
lemma ye (A P S T:Mo n):
 p A (S∪T∪P)*p A P=
  p A (S∪P)*p A (T∪P)*pwr ((D A S∩D A T)\D A P).card:=by
 have m:=cA (D A (S∪P)) (D A (T∪P));have u:D A (S∪P)∪D A (T∪P)=D A (S∪T∪P):=by
   ext;simp only[e3,bF];tauto
 have a:D A (S∪P)∩D A (T∪P)=D A P∪((D A S∩D A T)\D A P):=by
   ext;simp only[e3,bF,aR,ag];tauto
 have d:Disjoint (D A P) ((D A S∩D A T)\D A P):=
   Q7 λ _ h i=>(P0 i).2 h
 rw[u,a,cQ d,<-add_assoc] at m;unfold p cI pwr;have w:=bZ (λ k:Nat=>(2:Real)^k) m;rw[cr,cr,cr] at w;field_simp;linarith only[w]
lemma Jo (h:(D A S∩D A H).card<=1)(P:Mo n):
 p A (S∪H∪P)*p A P<=2*(p A (S∪P)*p A (H∪P)):=by
 rw[ye,cY (2:Real)];have z:=fT (by norm_num:(1:Real)<=2) ((aC
   (show(D A S∩D A H)\D A P⊆D A S∩D A H from aO)).trans h)
 rw[jO] at z;exact bj z (ak (pp ..).le (pp ..).le)
lemma o6 (a:P∈dF R K (b-1) r)(l:1<= b-1)(H:Mo n):
 D H P⊆aY H R∧((D H P).card:Real)=dD (b-1) r-dS H P∧
 ey (b-1) P R=r (b-1):=by
 have aa:=a;simp only[dF,kJ,ac] at aa;obtain⟨v,w⟩:=aa;have m (F) (h:F∈P):F⊆R:=by
   rw[<-v.2.2.1];exact λ _ i=>Q9 ⟨F,h,i⟩
 constructor
 · refine dk ?_ (Subset.refl _)
   intro e he;obtain⟨U,j,u⟩:=Q8 he;exact bD (m U j) u
 constructor
 · rw[<-p9 a,eq_sub_iff_add_eq,D,dS,cU,<-dI,
       bO]
 rw[ey,num,<-w _ (fo.mpr ⟨l,M9⟩)];congr 2;ext U;simp only[ac];exact⟨λ h=>⟨h.1,h.2.1⟩,λ h=>⟨h.1,h.2,m U h.1⟩⟩
set_option maxHeartbeats 1500000 in
lemma yV (T C f m D s:Real){N V q:Real}(a:0<N)(e:0<V)(g:q=m/V∨q=0):
 let Q:=s*q;let G:=Q*V*D/N;let J:=s*(2*(q*V*D-f)/N)/2
 s*(q*T-q*C)+N*J^2/2+J*f-Q*T-G*f+Q^2*V/2-Q*m+
 Q*C+G^2*N/2-G*J*N=(s^2/2-s)*(f^2/N+q*m):=by
 dsimp only;rcases g with rfl|rfl <;> field_simp <;> ring
def c9 (b:Nat)(H P:Mo n)(i:Test n):=decide (
 (aI i.U∩D H P).card<=1∨
 (Disjoint (aI i.U) (aA H)∧∃ F∈P,F.card=b-1∧F⊆i.U))
end
end OMA.S_erdos_1156.PlantCalc.Avoid
end

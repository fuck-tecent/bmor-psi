import Conjectures.Erdos.P1156.Single

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace P1156NamesPlant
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
end P1156NamesPlant

section
open OMA.S_erdos_1156 renaming Fam->Mo
open Finset renaming mem_filter->ac,mem_sdiff->ag,mem_powersetCard->ah,sum_le_sum_of_subset_of_nonneg->ao,card_le_card->aC,sum_le_sum->aE,sum_add_distrib->aH,filter_subset->aJ,eq_of_subset_of_card_le->aL,inter_subset_left->aN,sdiff_subset->aO,card_powersetCard->aP,disjoint_iff_inter_eq_empty->aQ,mem_inter->aR,sum_congr->aX,disjoint_left->bg,sum_filter->bv,card_fin->bB,sum_sub_distrib->bC,powersetCard_mono->bD,mem_union->bF,mem_image->bG,mem_biUnion->bN,card_sdiff_add_card_inter->bO,subset_univ->bT,union_biUnion->bX,sdiff_eq_self_of_disjoint->cj,card_union_add_card_inter->cA,not_disjoint_iff->cD,mem_union_right->cF,inter_subset_right->cO,card_union_of_disjoint->cQ,inter_comm->cU,card_pos->cZ,sdiff_subset_sdiff->dk,mem_union_left->dG,induction_on->dH,singleton_subset_iff->dJ,card_union_le->dK,ext_iff->dO,card_insert_of_notMem->dR,sum_subset->dT,card_sdiff_of_subset->dV,card_empty->dY,mem_singleton->eg,card_biUnion_le->ek,card_erase_of_mem->eB,sdiff_eq_empty_iff_subset->eE,filter_mem_eq_inter->eH,not_disjoint_iff_nonempty_inter->eM,disjoint_union_right->eQ,inter_subset_inter->eR,mem_erase->eW,card_image_of_injOn->eY,mem_Icc->fo,subset_insert->fC,sum_comm->fE,inter_eq_right->fJ,subset_union_left->fK,sum_union_inter->fP,erase_subset->fV,sum_filter_add_sum_filter_not->gi,card_singleton->gj,mem_powerset->gw,card_eq_zero->gx,card_le_univ->gA,single_le_sum->gD,sum_eq_zero->gF,mem_product->gJ,subset_inter_iff->gK,mem_insert->gM,subset_union_right->gP,subset_biUnion_of_mem->gQ,not_nonempty_iff_eq_empty->gT,sum_image->gV,sum_fiberwise_of_maps_to->hH,mem_univ->hR,mem_image_of_mem->hS,sum_sdiff->io,card_biUnion->iC,insert_subset->iH,sum_eq_single_of_mem->iO,card_le_one->iQ,card_product->iT,card_image_le->iX,mem_insert_self->iZ,sum_neg_distrib->jn,mem_singleton_self->jy,subset_iff->jB,card_filter_le->jG,card_filter_add_card_filter_not->jJ,sdiff_union_of_subset->jL,sum_boole->jM,filter_subset_filter->jS,empty_subset->kq,insert_erase->kv,mem_range->ky,prod_const->kB,sdiff_sdiff_eq_self->kE,card_sdiff->kH,eq_empty_of_forall_notMem->kK,mem_insert_of_mem->kM,card_univ->kT,sum_union->kX,card_pair->kZ,card_le_card_of_injOn->lI,sum_div->lS,prod_pow_eq_pow_sum->lU,sum_pos->mh,notMem_erase->mE,union_subset->mN,card->mP
open Fintype renaming card->iE,card_fin->kW
open List renaming mem_append->aF,mem_filter->aK,mem_toFinset->bx,mem_map->ck,mem_cons_of_mem->cB,filter_append->dB,sum_toFinset->dL,mem_cons_self->dP,cons_append->fA,mem_append_left->gq,map_cons->gH,sum_cons->gI,sum_nonneg->gW,nodup_append->hE,mem_of_mem_erase->iI,filter_filter->jz,nil_append->jY,map_map->kx,prod_toFinset->kG,append_assoc->kO,filter_true->lh,sum_eq_zero->li,nodup_cons->lH,mem_append_right->lJ,erase_cons_tail->lO,map_congr_left->lV,filter_eq_self->lW,filter_cons->mO,map_append->mV,sum_append->mW,mem_cons->nD,map->nO
open Nat renaming cast_le->aB,cast_choose_two->cG,choose_le_choose->cH,sub_le->cJ,choose->cS,cast_add->dI,mul_le_mul_left->eI,cast_pos->eJ,choose_le_pow->fd,cast_sum->fu,choose_pos->fF,eq_zero_of_not_pos->fN,choose_succ_right_eq->fX,choose_succ_succ->fZ,pow_le_pow_left->gv,cast_zero->gE,cast_sub->gX,choose_mul->hZ,mul_le_mul->ig,choose_eq_zero_of_lt->iW,pos_of_ne_zero->jA,factorial_mul_descFactorial->jK,choose_one_right->jT,choose_symm->jV,pow_sub_le_descFactorial->jW,add_le_add_left->jZ,cast_one->kj,cast_mul->ku,add_sub_cancel->kA,add_le_add->kD,add_sub_of_le->kN,descFactorial_le_pow->kQ,factorial->kR,card_Icc->lq,le_mul_of_pos_left->lD,zero_le->lK,mul_le_mul_right->lM,pow_le_pow_right->lN,card_Ico->mC,lt_succ_of_le->mJ,le_of_lt_succ->mL,le_succ->mQ,one_le_cast->mR,cast_succ->nB,sub_self->nG
open OMA.S_erdos_1156 renaming inside->aA,Block->aG,pairs->aI,tiny->aV,mulR->aW,free->aY,mulL->bj,RangeOK->bs,nuSize->bw,powN->bE,theta->bS,coin->cx,leftV->cC,coinPos->cE,fair->cI,inside_sub->cR,tiny_pow->cW,denseTrial->dA,edgesIn->dD,fibers->dE,shapes->dF,largeScale->dN,Ipair->dS,localTheta->dU,family->dW,condWt->eo,disj->ev,countIn->ey,ordinary->eF,cancelR->eG,Graph->eN,unionV->fz,Profile->fB,Thick->fQ,roundBounds->fR,coinEq->fS,powR->fT,cancelL->gs,proper->gB,proper_iff->gO,admissS->gR,Item->gS,universeB->gU,tests->gY,frac->iy,exceptional->iA,partWeight->iF,admB->iU,expInc->jv,star->jN,penalty->jQ,packs->jR,indep->jU,powL->kI,bins->kJ,Base->kU,component->kY,L40_s3->lL,normalizer->lY,tokens->lZ,Thin->mI,bias->ny,linked->nA,available->nF,Params->nH,Stats->nK,capOK->nN
open Real renaming log_le_sub_one_of_pos->cX,log_rpow->eX,add_one_le_exp->fg,log_mul->fj,log_le_log_iff->fD,rpow_natCast->fH,log_two_gt_d9->gG,log_le_log->gL,log_two_lt_d9->hI,log_pow->hL,rpow_add->hN,exp_pos->iB,exp_le_one_iff->jH,rpow_pos_of_pos->jX,log_div->ko,rpow_neg->kz,log_nonneg->lA,exp_add->lB,log_inv->lF,exp_sum->my,rpow_def_of_pos->mU,log_one->mY,exp_neg->nh,log_exp->nj,one_le_exp_iff->nx,exp_zero->nL
open Set renaming InjOn->gr,MapsTo->lX,Icc->nJ
open P1156NamesPlant (ak aD aM aT aZ bk bA bH bI bJ bV bW bZ cr cK cY du dC dQ dX dZ ei ej es eD eK eL eO eS eT eV eZ fy fG fI fO fU fW fY gy gC gN gZ hJ hO ik ir ix iG iJ iK iL iV jq jC jD jE jF jI jO jP kF kL kP kV lC lE lG lQ mA mB mG mH mM mX nr nI)
open Finset renaming sum_const->M3,mul_sum->M4,sum_mul->M5,sum_nonneg->M6,mem_Icc->M7
open P1156NamesPlant (M9 N1 N2 N3 N4 N5 N6 N7 N8 N9 O1 O2 O3)
open OMA.S_erdos_1156 renaming castNN->O4,clean->O5
namespace OMA.S_erdos_1156.PlantCalc.Avoid
open Real Finset Filter Classical
noncomputable section
variable {n b k M K:Nat}{A H P Y:Mo n}{U R e:aG n}{x y Q B:Real}{r:fB}
 {i j:Test n} {F I:Clan n} {u v:ℤ}
structure Bnd (n:Nat) (x:Real) (u:ℤ):Prop where
 t:1000<=aV n
 p:0<=x
 l:x<=aV n^u
namespace Bnd
lemma up (a:Bnd n x u)(w:ℤ)(h:u<=w):Bnd n x w:=
 ⟨a.t,a.p,a.l.trans (zpow_le_zpow_right₀ (by linarith only[a.t]) h)⟩
lemma sub (a:Bnd n x u)(p:0<=y)(h:y<=x):Bnd n y u:=⟨a.t,p,h.trans a.l⟩
lemma mul (a:Bnd n x u)(b:Bnd n y v):Bnd n (x*y) (u+v):=by
 have t:0<aV n:=by linarith only[a.t]
 exact⟨a.t,ak a.p b.p,by rw[zpow_add₀ t.ne'];exact bk a.l b.l b.p (by positivity)⟩
lemma pow (a:Bnd n x u):Bnd n (x^2) (u+u):=by rw[sq];exact a.mul a
lemma add (a:Bnd n x u)(b:Bnd n y v):Bnd n (x+y) (max u v+1):=by
 have t:0<aV n:=by linarith only[a.t]
 refine⟨a.t,dX a.p b.p,?_⟩;rw[zpow_add₀ t.ne',zpow_one];linarith only[(a.up _ (fO u v)).l,(b.up _ (fy u v)).l,
   bj (show 2<=aV n by linarith only[a.t]) (show 0<=aV n^(max u v) by positivity)]
lemma div (a:Bnd n (x*y) (u+v))(p:0<=x)(e:y=aV n^v):Bnd n x u:=by
 have t:0<aV n:=by linarith only[a.t]
 refine⟨a.t,p,eG (a.l.trans_eq ?_) (show 0<y by rw[e];positivity)⟩
 rw[e,zpow_add₀ t.ne']
lemma small (a:Bnd n x u)(h:u<= -3):x<=1/1000000:=by
 refine(a.up _ h).l.trans ?_;norm_num[zpow_neg];rw[<-eZ];exact bV (by norm_num)
   ((by norm_num : (1000000:Real)<=1000^3).trans (kI (by norm_num) a.t 3))
lemma ofN (a:bs n b x)(i:ℤ):Bnd n (bE n (i/1000:Real)) i:=by
 have h:0<(n:Real):=by linarith only[(bw a).1]
 refine⟨a.small.2.2.2,by unfold bE;positivity,?_⟩
 unfold aV bE;rw[<-rpow_mul_intCast h.le];apply gN;congr 1;ring
end Bnd
def rt (n m k l j:Nat):=4*((k:Real)+1)*(nu m k*bE n (1/100-l)+bE n (1/100-j))
structure FieldG (n:Nat) where
 b:Nat
 x:Real
 H:Mo n
 P:Mo n
 A:Mo n
 R:aG n
 Q:Real
 B:Real
 F:Clan n
 I:Clan n
 h:bs n b x
 hb:8<=b
 hr:85*n<=100*R.card
 ha:A=H∨A=H∪P
 hd:Gd H (aV n^514)
 th:bS n b<=aV n^540/(n:Real)
 ad:iU b H P
 ex:(∑ U∈iA b H,cI (aY H U))<=bE n (56/100)
 sh:∃ K r,P∈dF R K (b-1) r
 wc:((D H P).card:Real)<=n*aV n
 q:0<=Q
 qn:Q*n<=2*aV n^200
 qv:Q*nu R.card (b-1)<=2*n
 cut:Q≠0->x<=146/100
 bp:0<=B
 bn:B*n<=2*aV n^10
 sub:I⊆F
 inj:gr Test.U (F:Set (Test n))
 info:∀ i∈F,(i.U.card=b∧i.U∈gY b H)∨
   (i.U∈O5 (b-1) H R∧i.a<=Q∧i∈I∧A=H∪P)∨(i.U.card=2∧i.a<=B)
 far:∀ i∈F,i∉I->Disjoint (D H P) (D H {i.U})
 near:∀ i∈I,i.U.card≠b-1->0<a6 H P i.U∧(i.U.card=b-> occ H i.U<=1)
 sel:∀ i∈I,A≠H->c9 b H P i=true
namespace FieldG
variable (g:FieldG n)
include g
def O (g:FieldG n):=vT g.b g.H g.A g.F
def E (g:FieldG n):=g.F\(g.I∪g.O)
def J (g:FieldG n):=g.I\g.O
def T (g:FieldG n):=g.I∩g.O
def ρ (g:FieldG n):=rY n g.b g.R.card g.Q g.B
lemma big:1000<=aV n:=g.h.small.2.2.2
omit g in
lemma eqn:(n:Real)=aV n^(1000:ℤ):=by
 rw[show(1000:ℤ)=(↑(1000:Nat)) by rfl,zpow_natCast,cW];norm_num[bE]
lemma nn:Bnd n n 1000:=⟨g.big,O4 _,(eqn (n:=n)).le⟩
lemma bb:Bnd n g.b 1:=⟨g.big,O4 _,by rw[zpow_one];exact g.h.small.2.1⟩
lemma cst (p:0<=y)(l:y<=1000):Bnd n y 1:=⟨g.big,p,by rw[zpow_one];exact l.trans g.big⟩
lemma dbl:Bnd n 2 1:=g.cst (by norm_num) (by norm_num)
lemma nat (k:Nat):Bnd n (aV n^k) (k:ℤ):=by
 have t:0<=aV n:=by linarith only[g.big]
 exact⟨g.big,by positivity,by rw[zpow_natCast]⟩
lemma qm:Bnd n g.Q (-799):=
 Bnd.div (u:=-799) (v:=1000)
  ((g.dbl.mul (g.nat 200)).sub (ak g.q (O4 _)) g.qn) g.q eqn
lemma bm:Bnd n g.B (-989):=
 Bnd.div (u:=-989) (v:=1000)
  ((g.dbl.mul (g.nat 10)).sub (ak g.bp (O4 _)) g.bn) g.bp eqn
lemma tm:Bnd n (bS n g.b) (-460):=by
 have np:0<(n:Real):=by linarith only[(bw g.h).1]
 have p:0<=bS n g.b:=by unfold bS nu d;positivity
 exact Bnd.div (u:=-460) (v:=1000)
   ((g.nat 540).sub (ak p np.le) ((dC np).mp g.th)) p eqn
lemma wm:Bnd n (D g.H g.P).card 1001:=
 (g.nn.mul (g.nat 1)).sub (O4 _) (by simpa using g.wc)
lemma vm:Bnd n (g.Q*nu g.R.card (g.b-1)) 1001:=
 (g.dbl.mul g.nn).sub (ak g.q (by unfold nu;positivity)) g.qv
lemma coinC:Bnd n (1/pwr (g.b-1)) (-1997):=by
 have w:1/pwr (g.b-1)*(n:Real)^2<=2*aV n^2:=by
   rw[eZ,inv_mul_le_iff₀ (by unfold pwr;positivity),cY (pwr _)]
   exact(bw g.h).2.2.2.2.2.1
 exact Bnd.div (u:=-1997) (v:=2000)
   ((g.dbl.mul (g.nat 2)).sub (by unfold pwr;positivity) w)
   (by unfold pwr;positivity) (by rw[eqn (n:=n),<-zpow_natCast (aV n^(1000:ℤ)) 2,<-zpow_mul];rfl)
lemma sc {j:Nat}(w:j<=g.b):Bnd n (4*((j:Real)+1)) 2:=by
 have t:1000<=aV n:=g.big;refine⟨t,by positivity,?_⟩
 norm_num;nlinarith only[t,(P3 w).trans g.h.small.2.1]
lemma pn (j:Nat):Bnd n (bE n (1/100-j)) (10-1000*(j:ℤ)):=by
 convert Bnd.ofN g.h (10-1000*(j:ℤ)) using 2;push_cast;ring
lemma hbnd (z:ℤ)(hz:g.x<=z/1000)(l j:Nat):
 Bnd n (rt n n g.b l j) (2+(max (z+(10-1000*(l:ℤ))) (10-1000*(j:ℤ))+1)):=by
 have v:Bnd n (nu n g.b) z:=by
   rw[g.h.mean];exact(Bnd.ofN g.h z).sub (by unfold bE;positivity)
     (jv (by linarith only[(bw g.h).1]) hz)
 exact(g.sc M9).mul ((v.mul (g.pn l)).add (g.pn j))
lemma cbnd (l j:Nat):Bnd n (g.Q*rt n g.R.card (g.b-1) l j)
 (2+(max (1001+(10-1000*(l:ℤ))) (-799+(10-1000*(j:ℤ)))+1)):=by
 unfold rt;rw[dZ,eV g.Q,<-aT g.Q];exact(g.sc (cJ ..)).mul ((g.vm.mul (g.pn l)).add (g.qm.mul (g.pn j)))
lemma rhoAux (z:ℤ)(hz:g.x<=z/1000):
 Bnd n g.ρ (max (max (2+(max (z+(10-1000*2)) (10-1000*1)+1))
   (2+(max (1001+(10-1000*2)) (-799+(10-1000*0))+1))+1) (-989+(1+1))+1):=
 ((g.hbnd z hz 2 1).add (g.cbnd 2 0)).add
   (g.bm.mul (g.bb.pow.sub (O4 _) (d6 M9)))
lemma rho:Bnd n g.ρ (-470):=
 (g.rhoAux 1510 (by norm_num;linarith only[g.h.hi])).up _ (by decide)
lemma strong (e:g.Q≠0):Bnd n g.ρ (-520):=
 (g.rhoAux 1460 (by norm_num;linarith only[g.cut e])).up _ (by decide)
lemma data (h:i∈g.F):i.U.card<=g.b∧
 (i.U.card=g.b∨(i.U∈g.R.powersetCard (g.b-1)∧i.a<=g.Q)∨(i.U.card=2∧i.a<=g.B)):=by
 have:=g.hb;rcases g.info i h with a|a|a
 · exact⟨a.1.le,Or.inl a.1⟩
 · have m:=(O6 a.1).1
   have:=(O8 m).2;exact⟨by omega,Or.inr (Or.inl ⟨m,a.2.1⟩)⟩
 exact⟨by omega,Or.inr (Or.inr a)⟩
lemma os:g.O⊆g.F:=aJ ..
lemma ts:g.T⊆g.O:=cO
lemma rateAll (h:i∈g.F):load g.A g.O i<=g.ρ:=
 s5 g.h g.hr (g.data h).1 g.q g.bp
  (g.inj.mono (show(↑(insert i g.O):Set (Test n))⊆g.F from iH h g.os))
  λ _ a=>⟨(O6 a).2.1,(g.data (g.os a)).2⟩
lemma branch (hi:i∈g.F)(s:F⊆g.O){j l:Nat}(jl:j<=2)(ll:l<=3)
 (hk:k<=g.b) (kw:g.b<=k+1) (hr:85*n<=100*R.card)
 (qp:0<=Q) (a:∀ t∈F,t.U∈R.powersetCard k∧t.a<=Q∧
   l<=(t.U∩i.U).card∧(t.U∩i.U).card+j<=k):
 load g.A F i<=Q*rt n R.card k l j:=by
 have v:F.image Test.U⊆rQ R i.U k l j:=by
   intro U m;obtain⟨t,h,rfl⟩:=Q0 m;exact O7 ⟨(a _ h).1,(a _ h).2.2⟩
 have e:D g.A {i.U}⊆aI i.U:=by simp[D,aA]
 have r:=xA g.h hr (g.data hi).1 hk kw ll jl e v (by
   intro U m;obtain⟨t,h,rfl⟩:=Q0 m;exact(O6 (s h)).2.1)
 rw[gV (g.inj.mono (show(F:Set (Test n))⊆g.F from s.trans g.os))] at r;apply gs _ (pp g.A {i.U});rw[load,M4];refine aM (b:=Q*∑ t∈F,p g.A ({i.U}∪{t.U})) ?_ ?_
 · rw[M4]
   refine aE λ t h=>?_;by_cases y:touch g.A i t
   · rw[j8 y];exact aW (a _ h).2.1 (pp ..).le
   rw[rel,bA y,ei];exact ak qp (pp ..).le
 unfold rt;exact(bj r qp).trans_eq (by ring)
end FieldG
lemma de (A:Mo n)(U:aG n):D A {U}=aY A U:=by simp[D,aA,aY]
lemma ds (A:Mo n)(U:aG n):D A {U}⊆aI U:=by rw[de];exact aO
lemma pg (A:Mo n)(U:aG n):
 p A {U}=pwr (occ A U)*cx U.card:=by
 rw[fS rfl,p,de,aY,cI,cI,aI];have e:=bO (U.powersetCard 2) (aA A);unfold pwr occ aI
 conv_rhs => rw[<-e,cr]
 field_simp
lemma pq (m:occ A U<=2):p A {U}<=4*cx U.card:=by
 rw[pg];exact aW ((fT (by norm_num:(1:Real)<=2) m).trans_eq (by norm_num)) (cE _).le
lemma tB (h:(j.U∩i.U).card<=2):
 (D A {i.U}∩D A {j.U}).card<=1:=by
 have l:D A {i.U}∩D A {j.U}⊆aI (j.U∩i.U):=by
   intro e m;obtain⟨a,b⟩:=Q2 m;obtain⟨s,t⟩:=O8 (ds _ _ a);exact O9 ⟨subset_inter (O8 (ds _ _ b)).1 s,t⟩
 refine(aC l).trans ?_;rw[aI,aP];exact(cH _ h).trans (by decide)
lemma wY (he:e∈aY H R)(hk:3<=k)(hr:2*k<=R.card)
 (l:0<=x) (w:2*(k:Real)^2*x<=(R.card:Real)*y) (g:Gd H x)
 (s:Y⊆n8 R e k) (h:∀ U∈Y,(aI U∩aA H).Nonempty):
 (Y.card:Real)*cx k<=ray R.card k*y:=by
 obtain⟨a,b⟩:=P0 he;have t:e∈aY H univ:=P1 ⟨bD (bT _) a,b⟩;rw[<-pW a (by omega),ik]
 exact aW (wQ a hk hr l w _ g s λ U i=>
   u7 e t U (O6 (s i)).2 (h U i)) (cE _).le
lemma F7 {α β:Type}(s:Finset α)(w:α->Real)(t:Finset β)
 (q:β->α->Prop) [∀ a,DecidablePred (q a)]
 (h:∀ i∈s,∃ a∈t,q a i) (p:∀ i∈s,0<=w i) :
 (∑ i∈s,w i)<=∑ a∈t,∑ i∈s with q a i,w i:=by
 simp only[bv];rw[fE];refine aE λ i m=>?_;obtain⟨a,ha,e⟩:=h i m;exact(aZ e : (if q a i then w i else 0)=w i).symm.le.trans
   (gD (f:=λ b=>if q b i then w i else 0)
     (λ _ _=>by split;exact p _ m;exact M9) ha)
namespace FieldG
variable (g:FieldG n)
include g
set_option maxRecDepth 3000 in
set_option maxHeartbeats 2000000 in
lemma capCone (he:e∈aY (g.H∪g.P) univ)(s:Y⊆n8 univ e g.b)
 (a:∀ U∈Y,0<a6 g.H g.P U):Bnd n (Y.card*cx g.b) (-910):=by
 obtain⟨K,r,sh⟩:=g.sh;have l:((g.b-1:Nat):Real)<=aV n^514:=((P3 (cJ ..)).trans
   g.h.small.2.1).trans (ix (by linarith only[g.big]) (by decide))
 have u:2*(g.b:Real)^2*(aV n^514+↑(g.b-1))<=
    ((univ:aG n).card:Real)*(aV n^548/n):=by
   have np:0<(n:Real):=by linarith only[(bw g.h).1]
   rw[bB,gZ _ np.ne'];have t:0<=aV n:=by linarith only[g.big]
   linarith only[bj l (bH (g.b:Real)),
     aW (kI (O4 _) g.h.small.2.1 2) (show 0<=aV n^514 from iL t _),
     a8 g.big (by decide:516<548),show 0<=aV n^516 from iL t _]
 have d:=xK g.hd (vM sh);have w:=wY he (by have:=g.hb;omega)
   (by rw[bB];exact_mod_cast (show 2*(g.b:Real)<=n by linarith only[(bw g.h).2.2.1,O4 (α:=Real) g.b]))
   (by have t:0<aV n:=(by linarith only[g.big]);positivity) u d s (by
     intro U h;obtain⟨f,q⟩:=P8 (a U h);obtain⟨z,v⟩:=Q2 q;rw[aA,bX];exact⟨f,Q3 ⟨z,cF _ (P0 v).1⟩⟩)
 rw[bB] at w;have j:Bnd n (aV n^548/n) (-452):=by
   have np:0<(n:Real):=by linarith only[(bw g.h).1]
   exact Bnd.div (u:=-452) (v:=1000) (by rw[bI _ np.ne'];exact g.nat 548)
     (by have t:0<aV n:=(by linarith only[g.big]);positivity) eqn
 exact((g.tm.mul j).sub (ak (O4 _) (cE _).le) w).up _ (by decide)
set_option maxHeartbeats 2400000 in
lemma few (hi:i∈g.F)(s:F⊆g.O)
 (a:∀ j∈F,touch g.A i j∧(j.U∩i.U).card<=2∧j.U.card=g.b∧
   Disjoint (D g.H g.P) (D g.H {i.U})∧0<a6 g.H g.P j.U):
 Bnd n (load g.A F i) (-900):=by
 have w (j) (m:j∈F):∃ e∈aI i.U,e∈D g.A {i.U}∧e∈D g.A {j.U}:=by
   obtain⟨e,t,u⟩:=S5 (a _ m).1.2;exact⟨e,ds _ _ t,t,u⟩
 have r (e) (_:e∈aI i.U):
     (∑ j∈F with e∈D g.A {i.U}∧e∈D g.A {j.U},rel g.A i j)<=aV n^(-909:ℤ):=by
   let L:=F.filter λ j=>e∈D g.A {i.U}∧e∈D g.A {j.U};by_cases l:L.Nonempty
   · obtain⟨t,h⟩:=l
     obtain⟨f,o,_⟩:=O6 h;have z:e∈aY (g.H∪g.P) univ:=by
       rcases g.ha with q|q
       · rw[q] at o
         have u:=(a t f).2.2.2.1;have ne:e∉D g.H g.P:=disjoint_right.mp u o;obtain⟨d,m⟩:=P0 o;rw[aY,aA,bX];exact P1 ⟨cR _ d,λ v=>(S1 v).elim m
           λ y=>ne (P1 ⟨y,m⟩)⟩
       rw[q] at o;exact P1 ⟨cR _ (P0 o).1,(P0 o).2⟩
     have d:L⊆F:=aJ ..;have y:=g.capCone (Y:=L.image Test.U) z (by
       intro U p;obtain⟨j,m,rfl⟩:=Q0 p;exact O7 ⟨O9 ⟨bT _,(a j (d m)).2.2.1⟩,
         (O8 (ds _ _ (O6 m).2.2)).1⟩) (by
       intro U p;obtain⟨j,m,rfl⟩:=Q0 p;exact(a _ (d m)).2.2.2.2)
     rw[eY (g.inj.mono (show(L:Set (Test n))⊆g.F from
       d.trans (s.trans g.os)))] at y
     refine aM (b:=∑ _∈L,8*cx g.b) (aE ?_) ?_
     · intro j m
       obtain⟨q,v,c,_⟩:=a _ (d m);have p:=pq (O6 (s (d m))).2.1;rw[c] at p;have u:pwr (D g.A {i.U}∩D g.A {j.U}).card<=2:=
         (fT (by norm_num:(1:Real)<=2) (tB v)).trans_eq (by norm_num)
       apply gs _ (pp g.A {i.U});rw[j8 q,vP];have b:=bk u p (pp ..).le (by norm_num)
       refine(aW j.hi (ak (ak (by unfold pwr;positivity) (pp ..).le) (pp ..).le)).trans ?_
       linarith only[bj b (pp g.A {i.U}).le]
     rw[M3,aD,dZ];exact((g.cst (y:=8) (by norm_num) (by norm_num)).mul y).l
   rw[show F.filter (λ j=>e∈D g.A {i.U}∧e∈D g.A {j.U})=∅ from T7 l,
     sum_empty]
   have t:0<aV n:=(by linarith only[g.big]);positivity
 have y:= (F7 F (rel g.A i) (aI i.U) _ w (λ _ _=>d7 ..)).trans (aE r);rw[M3,aD,aI,aP] at y;have t:=g.bb.pow.sub (show 0<=d i.U.card from O4 _) (d6 (P3 (g.data hi).1));have b:Bnd n (aV n^(-909:ℤ)) (-909):=⟨g.big,by have t:0<aV n:=(by linarith only[g.big]);positivity,M9⟩
 exact((t.mul b).sub (f6 ..) y).up _ (by decide)
def danger (g:FieldG n)(i j:Test n):=
 touch g.A i j∧(¬wT g.A i j∨(i.U.card=g.b∧Disjoint (D g.H g.P) (D g.H {i.U})∧
  (0<a6 g.H g.P j.U∨j.U.card=g.b-1)))
set_option maxHeartbeats 2000000 in
lemma rateBad (hi:i∈g.F)(s:F⊆g.O)(z:∀ j∈F,g.danger i j):
 Bnd n (load g.A F i) (if i.U.card=g.b then -750 else -1400):=by
 let L:=F.filter λ j=>j.U.card=g.b∧(j.U∩i.U).card<=2;let V:=F.filter λ j=>j.U.card=g.b∧3<=(j.U∩i.U).card;let W:=F.filter λ j=>j.U.card=g.b-1;have a:8<=g.b:=g.hb;have il:=(g.data hi).1;have m (j) (h:j∈F):j.U.card≠2:=by
   intro e;have y:=(z _ h).2.resolve_left (λ q=>q (Or.inl (tB
     ((aC aN).trans_eq e))))
   have u:¬Disjoint (aI j.U) (D g.H g.P):=by
     rw[aQ];exact nonempty_iff_ne_empty.mp (P8 (y.2.2.resolve_right (by omega)))
   obtain⟨f,p,t⟩:=S5 u;obtain⟨b,c⟩:=O8 p;have eq:=aL b (by rw[e,c])
   obtain⟨r,o,h⟩:=S5 (z j h).1.2;obtain⟨b,d⟩:=O8 (ds _ _ h);have ef:=aL b (by rw[e,d])
   have h₁:D g.A {i.U}⊆D g.H {i.U}:=by
     rcases g.ha with r|r
     · rw[r]
     rw[r,l8,de];exact dk (Subset.refl _) fK
   exact Q6 y.2.1 ((eq.trans ef.symm) ▸ t) (h₁ o)
 have cl (j) (h:j∈F) (ne:j.U.card≠g.b):
     j.U∈g.R.powersetCard (g.b-1)∧j.a<=g.Q:=
   ((g.data (g.os (s h))).2.resolve_left ne).resolve_right (λ r=>m _ h r.1)
 have sub:F⊆L∪V∪W:=by
   intro j h;simp only[L,V,W,bF,ac,h,jF];by_cases y:j.U.card=g.b
   · omega
   exact Or.inr (O8 (cl j h y).1).2
 have cost:load g.A F i<=load g.A L i+load g.A V i+load g.A W i:=by
   have y (X Y:Clan n):load g.A (X∪Y) i<=load g.A X i+load g.A Y i:=
     (bJ (f6 g.A (X∩Y) i)).trans_eq (fP ..)
   exact(ao sub (λ j _ _=>d7 g.A i j)).trans
     ((y _ _).trans (N1 (y _ _) M9))
 have l (j) (h:j∈L):i.U.card=g.b∧Disjoint (D g.H g.P) (D g.H {i.U})∧0<a6 g.H g.P j.U:=
   by
     obtain⟨u,v,w⟩:=(z _ (O6 h).1).2.resolve_left λ q=>q (Or.inl (tB (O6 h).2.2));exact⟨u,v,w.resolve_right (by have:=(O6 h).2.1;omega)⟩
 have ll:Bnd n (load g.A L i) (if i.U.card=g.b then -900 else -1500):=by
   split
   · exact g.few hi ((aJ ..).trans s) λ j h=>
       ⟨(z j (O6 h).1).1,(O6 h).2.2,(O6 h).2.1,(l j h).2⟩
   next ne=>
     rw[show L=∅ from kK (λ j h=>ne (l j h).1),load,sum_empty];exact⟨g.big,M9,by have t:0<aV n:=(by linarith only[g.big]);positivity⟩
 have diff (j) (h:j∈F) (u:j.U⊆i.U) (d:i.U.card<=j.U.card):False:=
   (z _ h).1.1 (g.inj hi (g.os (s h)) (aL u d).symm)
 have v:=g.branch (F:=V) hi ((aJ ..).trans s)
   (show(if i.U.card=g.b then 1 else 2)<=2 by split <;> decide)
   (by decide:3<=3) M9 (by omega)
   (show 85*n<=100*(univ:aG n).card by rw[bB];omega) N9 (by
     intro j h;obtain⟨r,k,q⟩:=O6 h;refine⟨O9 ⟨bT _,k⟩,j.hi,q,?_⟩;have il':=(aC (show j.U∩i.U⊆i.U from cO))
     split
     · by_contra! m
       exact diff _ r (inter_eq_left.mp (aL aN (by omega))) (by omega)
     next ne=>
       by_contra! v;have u:i.U⊆j.U:=fJ.mp (aL cO (by omega))
       have b:=((z _ r).2.resolve_right (λ p=>ne p.1));apply b
       right
       rw[de,de];exact dk (bD u) (Subset.refl _))
 rw[bB,N2] at v;have w:=g.branch (F:=W) hi ((aJ ..).trans s)
   (show(if i.U.card=g.b then 0 else 1)<=2 by split <;> decide)
   (show(if i.U.card=g.b then 2 else 3)<=3 by split <;> decide)
   (cJ g.b 1) (by omega) g.hr g.q (by
     intro j h;obtain⟨r,k⟩:=O6 h;refine⟨(cl _ r (by omega)).1,(cl _ r (by omega)).2,?_,?_⟩
     · split
       · obtain⟨e,u,y⟩:=sH (z _ r).1
         obtain⟨l,f⟩:=O8 y;exact f.symm.le.trans (aC (subset_inter l (O8 u).1))
       next ne=>
         by_contra! y;exact((z _ r).2.resolve_right (λ p=>ne p.1)) (Or.inl (tB (by omega)))
     split
     · exact(aC aN).trans_eq k
     by_contra! y;exact diff _ r (inter_eq_left.mp (aL aN (by omega))) (by omega))
 have h:g.x<=(1510:ℤ)/ (1000:Real):=by norm_num;linarith only[g.h.hi]
 by_cases e:i.U.card=g.b
 · simp only[aZ e] at ll v w ⊢
   exact(((ll.add ((g.hbnd _ h 3 1).sub (f6 ..) v)).add
     ((g.cbnd 2 0).sub (f6 ..) w)).sub (f6 ..) cost).up _ (by decide)
 simp only[bA e] at ll v w ⊢;exact(((ll.add ((g.hbnd _ h 3 2).sub (f6 ..) v)).add
   ((g.cbnd 3 1).sub (f6 ..) w)).sub (f6 ..) cost).up _ (by decide)
lemma oadd (U:aG n):occ g.A U<=occ g.H U+a6 g.H g.P U:=by
 rcases g.ha with e|e
 · rw[e];omega
 rw[e,occ,occ,a6];refine aM (aC ?_) (dK _ _);simp only[jB,bF,aR,D,ag,aA,bX];grind
lemma eh (m:i∈g.E):i.U.card=g.b∧i.U∈iA g.b g.H∧
   Disjoint (D g.H g.P) (D g.H {i.U})∧D g.A {i.U}=aY g.H i.U:=by
 obtain⟨h,q⟩:=P0 m;have v:i∉g.I:=λ l=>q (dG _ l);have y:=g.far i h v;have o:¬(occ g.A i.U<=2∧(i.U.card=g.b-> occ g.H i.U<=1)):=
   λ a=>q (cF _ (O7 ⟨h,a⟩))
 have a:a6 g.H g.P i.U=0:=by
   rw[a6,gx,<-aQ];exact Q7 λ e a b=>Q6 y b
     (by rw[de];exact P1 ⟨a,(P0 b).2⟩)
 have r:=g.oadd i.U;have l:2<=occ g.H i.U:=by omega
 have f:=g.hb;rcases g.info i h with k|k|k
 · refine⟨k.1,O7 ⟨k.2,l⟩,y,?_⟩
   rcases g.ha with e|e
   · rw[e,de]
   rw[e,l8];rw[de] at y;ext t;have t':t∈D g.H g.P->t∉aY g.H i.U:=λ h=>Q6 y h;simp only[aY,D,ag,bF] at t' ⊢;tauto
 · exact(v k.2.2.1).elim
 have z:=aC (show aI i.U∩aA g.H⊆aI i.U from aN);rw[aI,aP,k.1] at z;exact False.elim (by unfold occ at l;exact(by decide:¬2<=cS 2 2) (l.trans z))
lemma jh (m:i∈g.J):g.A=g.H∪g.P∧Disjoint (aI i.U) (aA g.H)∧topHit g.b g.P i.U∧
 (i.U.card=g.b∨(i.U.card=g.b-1∧i.a<=g.Q∧i.U∈g.P∧D g.A {i.U}=∅)):=by
 obtain⟨h,q⟩:=P0 m;have o:¬(occ g.A i.U<=2∧(i.U.card=g.b-> occ g.H i.U<=1)):=
   λ a=>q (O7 ⟨g.sub h,a⟩)
 have b:=g.hb;have a:=g.oadd i.U;have k:occ g.H i.U<=1:=by
   rcases g.info _ (g.sub h) with z|z|z
   · exact(g.near _ h (by omega)).2 z.1
   · have y:=(O6 z.1).2
     rw[occ,R5 y,dY];decide
   unfold occ;refine(aC aN).trans ?_;rw[aI,aP,z.1];decide
 have f:g.A≠g.H:=by intro t;rw[t] at o;omega
 have r:=g.ha.resolve_left f;have d:2<=a6 g.H g.P i.U:=by omega
 obtain⟨u,F,l,v,s⟩:=(of_decide_eq_true (g.sel i h f)).resolve_left (not_le.mpr (by exact d))
 refine⟨r,u,⟨F,l,v,s⟩,?_⟩;rcases g.info _ (g.sub h) with z|z|z
 · exact Or.inl z.1
 · have y:=(O8 (O6 z.1).1).2
   have w:=aL s (by omega)
   subst F;refine Or.inr ⟨y,z.2.1,l,?_⟩;rw[r,l8,eE];exact λ e t=>cF _ (Q9 ⟨i.U,l,t⟩)
 have:=aC s;omega
lemma image (s:F⊆g.F)(f:aG n->Real)(h:∀ i∈F,a9 g.A i<=f i.U):
 l9 g.A F<=∑ U∈F.image Test.U,f U:=by
 rw[gV (g.inj.mono (show(F:Set (Test n))⊆g.F from s))];exact aE h
lemma pos (F:Clan n):0<=l9 g.A F:=M6 λ _ _=>b8 ..
lemma eMass:Bnd n (l9 g.A g.E) 560:=by
 have m:=g.image (F:=g.E) aO (λ U=>cI (aY g.H U)) λ i h=>by
   rw[a9,p,(g.eh h).2.2.2];exact dQ (by unfold cI pwr;positivity) i.hi
 have s:g.E.image Test.U⊆iA g.b g.H:=by
   intro U a;obtain⟨i,h,rfl⟩:=Q0 a;exact(g.eh h).2.1
 refine(Bnd.ofN g.h 560).sub (g.pos _) (m.trans ?_);refine(ao s (λ _ _ _=>by unfold cI pwr;positivity)).trans
   (g.ex.trans_eq ?_)
 norm_num
def X (g:FieldG n):=g.T.filter λ i=>i.U.card=g.b
def Yc (g:FieldG n):=g.T.filter λ i=>i.U.card=g.b-1
def Z (g:FieldG n):=g.T.filter λ i=>i.U.card=2
def S (g:FieldG n):=g.J.filter λ i=>i.U.card=g.b
def C (g:FieldG n):=g.J.filter λ i=>i.U.card≠g.b
lemma it:g.I=g.T∪g.J:=by
 ext i;simp only[T,J,aR,bF,ag];tauto
lemma jc:g.J=g.S∪g.C:=by
 ext i;simp only[S,C,bF,ac];tauto
lemma xyz:g.T=g.X∪g.Yc∪g.Z:=by
 ext i;simp only[X,Yc,Z,bF,ac];refine⟨λ h=>?_,by tauto⟩
 rcases (g.data (g.os (g.ts h))).2 with v|v|v
 · exact .inl (.inl ⟨h,v⟩)
 · exact .inl (.inr ⟨h,(O8 v.1).2⟩)
 exact .inr ⟨h,v.1⟩
lemma xMass:Bnd n (l9 g.A g.X) 542:=by
 have a:=g.hb;have s:g.X⊆g.T:=aJ ..;let L:=g.X.image Test.U;have w:=g.image (s.trans (g.ts.trans g.os)) (λ U=>(a6 g.H g.P U:Real)*cx g.b*4)
   λ i h=>by
     have c:=(O6 h).2;have v:=pq (O6 (g.ts (s h))).2.1;rw[c] at v;have j:1<=(a6 g.H g.P i.U:Real):=by
       exact_mod_cast (g.near i (Q2 (s h)).1 (by omega)).1
     have u:=aW j (cE g.b).le;exact(dQ (pp ..).le i.hi).trans (v.trans (by linarith only[u]))
 have y:L⊆(univ:aG n).powersetCard g.b:=by
   intro U h;obtain⟨i,q,rfl⟩:=Q0 h;exact O9 ⟨bT _,(O6 q).2⟩
 have l:=w.trans (ao y (λ _ _ _=>by have:=cE g.b;positivity))
 rw[<-M5,<-oq,xL (show D g.H g.P⊆aI univ from
   aO.trans (cR _)) (by omega),bB] at l
 exact((g.wm.mul g.tm).mul (g.cst (y:=4) (by norm_num) (by norm_num))).sub (g.pos _) l
lemma zInfo (h:i∈g.Z):i.U∈D g.H g.P∧a9 g.A i<=g.B:=by
 obtain⟨m,e⟩:=O6 h;have hb:=g.hb;have y:=(g.data (g.os (g.ts m))).2;have j:i.a<=g.B:=by
   rcases y with k|k|k
   · omega
   · have:=(O8 k.1).2;omega
   exact k.2
 obtain⟨u,f⟩:=P8 (g.near _ (Q2 m).1 (by omega)).1
 obtain⟨l,t⟩:=Q2 f;obtain⟨d,c⟩:=O8 l;have y:p g.A {i.U}<=1:=by
   unfold p cI;rw[eZ];exact inv_le_one_of_one_le₀ (aM (ej (O4 _)) (rT _))
 exact⟨(aL d (by omega)) ▸ t,(eT i.lo y).trans j⟩
lemma zMass:Bnd n (l9 g.A g.Z) 12:=by
 have u:=g.image ((show g.Z⊆g.T from aJ ..).trans (g.ts.trans g.os))
   (λ _=>g.B) λ _ h=>(g.zInfo h).2
 have y:g.Z.image Test.U⊆D g.H g.P:=by
   intro U h;obtain⟨i,q,rfl⟩:=Q0 h;exact(g.zInfo q).1
 rw[M3,aD] at u;exact(g.wm.mul g.bm).sub (g.pos _) (u.trans (aW (P3 (aC y)) g.bp))
lemma yMass:l9 g.A g.Yc<=4*(g.Q*nu g.R.card (g.b-1)):=by
 have b:=g.hb;have w (i) (h:i∈g.Yc):i.U∈g.R.powersetCard (g.b-1)∧i.a<=g.Q:=by
   obtain⟨m,e⟩:=O6 h;rcases (g.data (g.os (g.ts m))).2 with l|l|l
   · omega
   · exact l
   omega
 have u:=g.image ((show g.Yc⊆g.T from aJ ..).trans (g.ts.trans g.os))
   (λ _=>g.Q*(4*cx (g.b-1))) λ i h=>by
     have v:=pq (O6 (g.ts (O6 h).1)).2.1;rw[(O6 h).2] at v;exact bk (w _ h).2 v (pp ..).le g.q
 have y:g.Yc.image Test.U⊆g.R.powersetCard (g.b-1):=by
   intro U h;obtain⟨i,q,rfl⟩:=Q0 h;exact(w _ q).1
 refine(u.trans (ao y
   (λ _ _ _=>by have:=g.q;have:=cE (g.b-1);positivity))).trans_eq ?_
 rw[M3,aD,aP,nu,cx];ring
lemma ym:Bnd n (l9 g.A g.Yc) 1002:=
 ((g.cst (y:=4) (by norm_num) (by norm_num)).mul g.vm).sub (g.pos _) g.yMass
lemma scase (m:i∈g.S):
 i.U∈n7 g.b g.H g.P∧p g.A {i.U}=1/pwr (g.b-1):=by
 obtain⟨w,c⟩:=O6 m;obtain⟨a,k,l,_⟩:=g.jh w;have f:i.U∈fans g.b g.P:=O7 ⟨O9 ⟨bT _,c⟩,l⟩;obtain⟨_,_,z⟩:=g.sh;exact⟨O7 ⟨f,k⟩,by rw[a];exact t9 (by have:=g.hb;omega) (pu z).1 f k⟩
lemma sMass:Bnd n (l9 g.A g.S) 3:=by
 have u:=g.image ((show g.S⊆g.J from aJ ..).trans (aO.trans g.sub))
   (λ _=>1/pwr (g.b-1)) λ i h=>by
     rw[a9,(g.scase h).2];exact dQ (by unfold pwr;positivity) i.hi
 have y:g.S.image Test.U⊆n7 g.b g.H g.P:=by
   intro U h;obtain⟨i,q,rfl⟩:=Q0 h;exact(g.scase q).1
 rw[M3,aD] at u;obtain⟨_,_,z⟩:=g.sh;obtain⟨l,_,k⟩:=rU g.h g.hd z g.ad g.hb;exact(g.nn.pow.mul g.coinC).sub (g.pos _) (u.trans (aW
   ((P3 (aC y)).trans (l.trans ((aW k (O4 _)).trans_eq (sq _).symm)))
   g.coinC.p))
lemma cold (m:i∈g.C):i.a<=g.Q∧i.U∈g.P∧D g.A {i.U}=∅:=
 ((g.jh (O6 m).1).2.2.2.resolve_left (O6 m).2).2
lemma cMass:Bnd n (l9 g.A g.C) 201:=by
 have u:=g.image ((show g.C⊆g.J from aJ ..).trans (aO.trans g.sub))
   (λ _=>g.Q) λ i h=>by
     rw[a9,p,(g.cold h).2.2];simpa[cI,pwr] using (g.cold h).1
 have y:g.C.image Test.U⊆g.P:=by
   intro U h;obtain⟨i,q,rfl⟩:=Q0 h;exact(g.cold q).2.1
 rw[M3,aD] at u;obtain⟨_,_,z⟩:=g.sh;exact(g.nn.mul g.qm).sub (g.pos _) (u.trans (aW
   (P3 ((aC y).trans (pu z).2.1)) g.q))
lemma reprS (a:i∈g.S):∃ w∈stars (g.b-1) g.H g.P,
 i.U=insert w.2 w.1∧D g.A {i.U}=jN w.1 w.2:=by
 obtain⟨y,r⟩:=O6 a;obtain⟨e,h,⟨F,f,c,t⟩,_⟩:=g.jh y;have hb:=g.hb;obtain⟨v,q⟩:=card_eq_one.mp (show(i.U\F).card=1 by rw[dV t,r,c];omega)
 have w:i.U=insert v F:=by rw[<-singleton_union,<-q,jL t]
 have l:v∉F:=(P0 (show v∈i.U\F by rw[q];simp)).2
 refine⟨(F,v),O7 ⟨S8 ⟨f,hR _⟩,c,l,w ▸ h⟩,w,?_⟩;change D g.A {i.U}=aI (insert v F)\aI F;rw[e,l8,<-w];have z:aI i.U∩aA g.P=aI F:=by
   obtain⟨_,_,s⟩:=g.sh;have m:occ g.P i.U=(g.b-1).choose 2:=by
     have j:=t8 (pu s).1 (O6 (g.scase a).1).1 h;have eq:aI i.U∩D g.H g.P=aI i.U∩aA g.P:=by
       ext p;simp only[aR,D,ag];exact⟨λ a=>⟨a.1,a.2.1⟩,λ a=>⟨a.1,a.2,Q6 h a.1⟩⟩
     rw[a6,eq] at j;exact j
   apply Eq.symm;exact aL (λ p a=>Q3
     ⟨bD t a,Q9 ⟨F,f,a⟩⟩)
     (by change occ g.P i.U<=_;rw[m,aI,aP,c])
 rw[<-z];ext p;simp only[aR,bF,ag];exact⟨λ y=>⟨y.1,λ t=>y.2 (Or.inr t.2)⟩,
   λ y=>⟨y.1,λ t=>t.elim (Q6 h y.1) (λ l=>y.2 ⟨y.1,l⟩)⟩⟩
def joint (A:Mo n)(L N:Clan n):=∑ i∈L,a9 A i*load A N i
omit g in
lemma zh (A:Mo n)(L N:Clan n):joint A L N=joint A N L:=by
 simpa[load,joint] using rz A L N (λ _=>1)
omit g in
lemma Jx (A:Mo n)(L N:Clan n):0<=joint A L N:=
 M6 λ _ _=>ak (b8 ..) (f6 ..)
set_option maxHeartbeats 2000000 in
lemma jEx:Bnd n (joint g.A g.S g.E) (-100):=by
 let V:=stars (g.b-1) g.H g.P;let w:=λ z:aG n×Fin n=>jN z.1 z.2;let E:=iA g.b g.H;let c:=λ L=>∑ U∈E with ¬Disjoint (aY g.H U) L,cI (aY g.H U∪L)
 have pc (L):0<=c L:=M6 λ _ _=>by unfold cI pwr;positivity
 have : Nonempty (Fin n):=⟨⟨0,P6 (show 0<(n:Real) by linarith only[(bw g.h).1])⟩⟩
 choose! f m e using λ(i:Test n) (h:i∈g.S)=>g.reprS h
 have u:g.S.image f⊆V:=by
   intro z h;obtain⟨i,h1,rfl⟩:=Q0 h;exact m _ h1
 have inj:gr f (g.S:Set (Test n)):=by
   have l:g.S⊆g.F:=(aJ ..).trans (aO.trans g.sub);intro i a j b q;exact g.inj (l a) (l b) (by rw[(e _ a).1,(e _ b).1,q])
 have y:(∑ z∈g.S.image f,c (w z))<=bE n (-1/10):=
   (ao u λ _ _ _=>pc _).trans g.ad.2.2.2
 rw[gV inj] at y;refine(Bnd.ofN g.h (-100)).sub (Jx ..) (aM (aE ?_) (y.trans_eq (by norm_num)))
 intro i h;let L:=g.E.filter (touch g.A i);have l:L⊆g.E:=aJ ..;have t:load g.A g.E i=load g.A L i:=by
   refine(dT l ?_).symm;exact λ j a b=>bA λ y=>b (O7 ⟨a,y⟩)
 have s:L.image Test.U⊆E.filter (λ U=>¬Disjoint (aY g.H U) (w (f i))):=by
   intro U q;obtain⟨j,a,rfl⟩:=Q0 q;obtain⟨_,b,_,r⟩:=g.eh (l a);refine O7 ⟨b,?_⟩;rw[<-r,show w (f i)=D g.A {i.U} from(e i h).2.symm,disjoint_comm];exact(O6 a).2.2
 rw[t,load,M4];refine aM ?_ (ao s
   (f:=λ U=>cI (aY g.H U∪w (f i))) (λ _ _ _=>by unfold cI pwr;positivity))
 rw[gV (g.inj.mono (show(L:Set (Test n))⊆g.F from l.trans aO))];refine aE λ j a=>?_;rw[a9,aT,j8 (O6 a).2,<-aT];refine(dQ (pp ..).le (mul_le_one₀ i.hi j.lo j.hi)).trans_eq ?_;rw[p,e3,(g.eh (l a)).2.2.2,(e _ h).2,union_comm]
omit g in
lemma sJ {v:Fin n}(q:e∈jN U v):
 v∈e∧(e.erase v).Nonempty∧e.erase v⊆U:=by
 obtain⟨m,y⟩:=P0 q;obtain⟨s,c⟩:=O8 m;have a:v∈e:=by
   by_contra l;exact y (O9 ⟨λ w h=>(T6 (s h)).resolve_left
     (λ z=>l (z ▸ h)),c⟩)
 exact⟨a,P8 (by rw[eB a,c];decide),
   λ _ h=>(T6 (s (T0 h).2)).resolve_left (T0 h).1⟩
set_option maxHeartbeats 2000000 in
lemma starRow (hi:i∈g.S):Bnd n (load g.A g.S i) (-990):=by
 obtain⟨_,_,sh⟩:=g.sh;obtain⟨⟨F,v⟩,h,e,d⟩:=g.reprS hi;let L:=g.S.filter (touch g.A i);have s:L⊆g.S:=aJ ..;have x:g.S⊆g.F:=(aJ ..).trans (aO.trans g.sub);have info (j) (a:j∈L):j.U∈(g.P×ˢi.U).image (λ z=>insert z.2 z.1)∧
     (D g.A {i.U}∩D g.A {j.U}).card<=1:=by
   obtain⟨⟨G,w⟩,l,u,y⟩:=g.reprS (s a);have r:G∈g.P:=(S7 (O6 l).1).1;have q:=(O6 a).2;obtain⟨p,b,t⟩:=S5 q.2;rw[d] at b;rw[y] at t;have wi:w∈i.U:=by rw[e];exact(O8 (P0 b).1).1 (sJ t).1
   refine⟨Q1 ⟨(G,w),S8 ⟨r,wi⟩,u.symm⟩,?_⟩;have ne:v≠w:=by
     intro eq;subst w;have nt:F≠G:=λ c=>q.1 (g.inj (x hi) (x (s a)) (by rw[e,u];simp[c]))
     have z:Disjoint F G:=(pu sh).1 (S7 (O6 h).1).1 r nt;obtain⟨k,m⟩:=(sJ b).2.1;exact Q6 z ((sJ b).2.2 m) ((sJ t).2.2 m)
   rw[d,y];refine(aC (show jN F v∩jN G w⊆{{v,w}} from ?_)).trans_eq (gj _);intro a m;obtain⟨b,t⟩:=Q2 m;have c:({v,w}:aG n)⊆a:=iH (sJ b).1 (S6 (sJ t).1);exact eg.mpr (aL c
     (by rw[(O8 (P0 b).1).2,kZ ne])).symm
 have c:L.card<=g.P.card*i.U.card:=by
   have r:=aC (show L.image Test.U⊆(g.P×ˢi.U).image (λ z=>insert z.2 z.1) by
     intro U h;obtain⟨j,a,rfl⟩:=Q0 h;exact(info j a).1)
   rw[eY (g.inj.mono (show(L:Set (Test n))⊆g.F from s.trans x))] at r;exact r.trans (iX.trans_eq (iT ..))
 have p:Bnd n L.card 1001:=(g.nn.mul g.bb).sub (O4 _) (by
   exact_mod_cast c.trans (ig (pu sh).2.1 (g.data (x hi)).1))
 have t:load g.A g.S i=load g.A L i:=(dT s (λ j a b=>
   bA λ y=>b (O7 ⟨a,y⟩))).symm
 rw[t];refine((p.mul (g.dbl.mul g.coinC)).sub (f6 ..) ?_).up _ (by decide)
 rw[<-aD,<-M3];refine aE λ j a=>?_;apply gs _ (pp g.A {i.U});rw[j8 (O6 a).2];refine(dQ (pp ..).le j.hi).trans ?_;rw[vP,(g.scase (s a)).2,cY (pwr _),aT];exact bj (aW ((fT (by norm_num:(1:Real)<=2) (info _ a).2).trans_eq (by norm_num))
   g.coinC.p) (pp ..).le
omit g in
lemma rZ {f:Test n->Real}(p:∀ i,0<=f i)
 (a:Bnd n (∑ i∈F,f i) u) (b:Bnd n (∑ i∈I,f i) v):
 Bnd n (∑ i∈F∪I,f i) (max u v+1):=
 (a.add b).sub (M6 λ i _=>p i)
  ((bJ (M6 (s:=F∩I) λ i _=>p i)).trans_eq (fP ..))
lemma parts {f:Test n->Real}(p:∀ i,0<=f i)(z:ℤ)
 (x:Bnd n (∑ i∈g.X,f i) z) (y:Bnd n (∑ i∈g.Yc,f i) z)
 (b:Bnd n (∑ i∈g.Z,f i) z) (s:Bnd n (∑ i∈g.S,f i) z)
 (c:Bnd n (∑ i∈g.C,f i) z):
 Bnd n (∑ i∈g.I,f i) (z+3):=by
 rw[g.it,g.xyz,g.jc];exact(rZ p (rZ p (rZ p x y) b) (rZ p s c)).up _ (by omega)
lemma mReg (h:i∈g.O)(c:g.b-1<= i.U.card):Bnd n (a9 g.A i) (-1996):=by
 have l:g.b-1<= i.U.card.choose 2:=by
   have v:=g.hb;have w:=cH 2 c;have e:((g.b-1:Nat):Real)<=(cS (g.b-1) 2:Real):=by
     rw[cG];nlinarith[(show(7:Real)<=↑(g.b-1) by exact_mod_cast (show 7<=g.b-1 by omega))]
   exact(P2 e).trans w
 refine((g.cst (y:=4) (by norm_num) (by norm_num)).mul g.coinC).sub (b8 ..)
   ((dQ (pp ..).le i.hi).trans
     ((pq (O6 h).2.1).trans (bj ?_ (by norm_num))))
 rw[fS (U:=i.U) rfl,cI,aI,aP];exact bV (by unfold pwr;positivity) (fT (by norm_num) l)
lemma sqPart (a:Bnd n (l9 g.A F) u)(h:∀ i∈F,Bnd n (a9 g.A i) v):
 Bnd n (∑ i∈F,a9 g.A i^2) (u+v):=by
 refine(a.mul (show Bnd n (aV n^v) v from
   ⟨g.big,by have t:0<aV n:=(by linarith only[g.big]);positivity,M9⟩)).sub
   (M6 λ _ _=>bH _) ?_
 rw[l9,M5];exact aE λ i a=>by rw[sq];exact bj (h i a).l (b8 ..)
lemma squares:Bnd n (o9 g.A g.I) (-497):=by
 apply g.parts (f:=λ i=>a9 g.A i^2) (λ _=>bH _) (-500)
 · exact(g.sqPart (v:=-1996) g.xMass λ i h=>
     g.mReg (g.ts (O6 h).1) (by rw[(O6 h).2];omega)).up _ (by decide)
 · exact(g.sqPart (v:=-1996) g.ym λ i h=>
     g.mReg (g.ts (O6 h).1) (O6 h).2.ge).up _ (by decide)
 · exact(g.sqPart (v:=-989) g.zMass λ i h=>
     g.bm.sub (b8 ..) (g.zInfo h).2).up _ (by decide)
 · exact(g.sqPart (v:=-1997) g.sMass λ i h=>g.coinC.sub (b8 ..)
     ((dQ (pp ..).le i.hi).trans_eq (g.scase h).2)).up _ (by decide)
 exact(g.sqPart (v:=-799) g.cMass λ i h=>g.qm.sub (b8 ..) (by
   rw[a9,p,(g.cold h).2.2];simpa[cI,pwr] using (g.cold h).1)).up _ (by decide)
lemma pileRate:Bnd n (l9 g.A g.I*g.ρ^2) (-30):=by
 have t:=g.rho.pow;have r:Bnd n (l9 g.A g.Yc*g.ρ^2) (-38):=by
   by_cases a:g.Q=0
   · have u:=g.yMass
     rw[a,eL,ei] at u;rw[u.antisymm (g.pos _),eL];exact⟨g.big,M9,by have l:0<aV n:=(by linarith only[g.big]);positivity⟩
   exact g.ym.mul (g.strong a).pow
 rw[l9,M5];unfold l9 at r;have j:=g.xMass.mul t;have k:=g.zMass.mul t;have l:=g.sMass.mul t;have c:=g.cMass.mul t;unfold l9 at j k l c;rw[M5] at r j k l c;exact g.parts (λ i=>ak (b8 ..) (bH _)) (-33)
   (j.up _ (by decide)) (r.up _ (by decide)) (k.up _ (by decide))
   (l.up _ (by decide)) (c.up _ (by decide))
lemma jMass:Bnd n (l9 g.A g.J) 202:=by
 rw[g.jc];exact rZ (b8 _) g.sMass g.cMass
lemma outside:Bnd n (l9 g.A (g.F\g.O)*g.ρ^2) (-379):=by
 have t:g.F\g.O⊆g.J∪g.E:=by
   intro i;simp only[J,E,bF,ag];tauto
 exact((rZ (b8 g.A) g.jMass g.eMass).sub (g.pos _) (ao t
   λ _ _ _=>b8 ..)).mul g.rho.pow
lemma jCold (F:Clan n):joint g.A g.J F=joint g.A g.S F:=by
 refine(dT (aJ ..) ?_).symm;intro i h v;have w:i∈g.C:=O7 ⟨h,λ k=>v (O7 ⟨h,k⟩)⟩;have d (j:Test n):¬touch g.A i j:=λ a=>a.2 (by rw[c6,(g.cold w).2.2];simp)
 simp only[load,rel,bA (d _),sum_const_zero,ei]
lemma jo:Bnd n (joint g.A g.J g.O) (-268):=by
 refine(g.jMass.mul g.rho).sub (Jx ..) ?_;rw[l9,M5];exact aE λ _ h=>bj (g.rateAll (g.sub (P0 h).1)) (b8 ..)
lemma jj:Bnd n (joint g.A g.J g.J) (-987):=by
 rw[g.jCold,zh,g.jCold];refine(g.sMass.mul (show Bnd n (aV n^(-990:ℤ)) (-990) from
   ⟨g.big,by have t:0<aV n:=(by linarith only[g.big]);positivity,M9⟩)).sub (Jx ..) ?_
 rw[l9,M5];exact aE λ _ h=>bj (g.starRow h).l (b8 ..)
lemma et:Bnd n (joint g.A g.E g.T) (-190):=by
 refine(g.eMass.mul (show Bnd n (aV n^(-750:ℤ)) (-750) from
   ⟨g.big,by have t:0<aV n:=(by linarith only[g.big]);positivity,M9⟩)).sub (Jx ..) ?_
 rw[l9,M5];refine aE λ i h=>bj ?_ (b8 ..);let L:=g.T.filter (touch g.A i);have s:L⊆g.T:=aJ ..;have t:load g.A g.T i=load g.A L i:=(dT s (λ j a b=>
   bA λ y=>b (O7 ⟨a,y⟩))).symm
 rw[t];have y:=g.rateBad (P0 h).1 (s.trans g.ts) (by
   intro j a;obtain⟨m,q⟩:=O6 a;refine⟨q,Or.inr ⟨(g.eh h).1,(g.eh h).2.2.1,?_⟩⟩;have d:=(Q2 m).1;by_cases l:j.U.card=g.b-1
   · exact Or.inr l
   exact Or.inl (g.near j d l).1)
 rw[(g.eh h).1,aZ rfl] at y;exact y.l
omit g in
lemma brp (A:Mo n)(F N:Clan n)(i:Test n):0<=m9 A F N i:=by
 refine M6 λ _ _=>?_;unfold m8;split;exact M9;exact d7 ..
omit g in
lemma bsp (A:Mo n)(F N I:Clan n):0<=j9 A F N I:=
 M6 λ _ _=>ak (b8 ..) (brp ..)
lemma regularPart (s:F⊆g.T)(a:Bnd n (l9 g.A F) u)
 (d:∀ i∈F,(if i.U.card=g.b then (-750:ℤ) else -1400)<=v):
 Bnd n (j9 g.A g.O g.O F) (u+v):=by
 refine(a.mul (show Bnd n (aV n^v) v from
   ⟨g.big,by have t:0<aV n:=(by linarith only[g.big]);positivity,M9⟩)).sub (bsp ..) ?_
 rw[l9,M5];refine aE λ i h=>bj ?_ (b8 ..);have m:=g.ts (s h);let L:=g.O.filter λ j=>touch g.A i j∧¬wT g.A i j;have w:=g.rateBad (g.os m) (F:=L) (aJ ..) (by
   intro j a;exact⟨(O6 a).2.1,Or.inl (O6 a).2.2⟩)
 refine aM ?_ (w.up _ (d _ h)).l;unfold load L;rw[bv];refine aE λ j a=>?_;by_cases y:wT g.A i j
 · simp[m8,m,a,y]
 by_cases z:touch g.A i j <;> simp[m8,m,a,y,z,rel]
lemma regBad:Bnd n (j9 g.A g.O g.O g.T) (-206):=by
 have hb:=g.hb;have x:=g.regularPart (aJ ..) g.xMass (v:=-750)
    (by intro i h;rw[aZ (O6 h).2])
 have y:=g.regularPart (aJ ..) g.ym (v:=-1400)
    (by intro i h;rw[bA (by have:=(O6 h).2;omega)])
 have z:=g.regularPart (aJ ..) g.zMass (v:=-750) (by intro i h;split <;> decide)
 have p (i):=ak (b8 g.A i) (brp g.A g.O g.O i);rw[g.xyz];exact rZ p (rZ p x y) z
set_option maxHeartbeats 2400000 in
lemma bad:Bnd n (j9 g.A g.F g.O g.I) (-96):=by
 have d:g.F⊆g.O∪g.E∪g.J:=by
   intro i m;simp only[J,E,bF,ag,m];tauto
 have y (i:Test n):m9 g.A g.F g.O i<=m9 g.A g.O g.O i+
     load g.A g.E i+load g.A g.J i∧m9 g.A g.O g.O i<=load g.A g.O i:=by
   let f:=m8 g.A g.O i;have t (j):0<=f j∧f j<=rel g.A i j:=by
     unfold f m8;split <;> exact⟨by first | exact M9 | exact d7 ..,by first | exact M9 | exact d7 ..⟩
   have l (M N:Clan n):(∑ j∈M∪N,f j)<=(∑ j∈M,f j)+load g.A N i:=
     ((bJ (M6 (s:=M∩N) λ j _=>(t j).1)).trans_eq
       (fP ..)).trans (N1 M9 (aE λ j _=>(t j).2))
   exact⟨(ao d (λ j _ _=>(t j).1)).trans
     ((l _ _).trans (N1 (l _ _) M9)),aE λ j _=>(t j).2⟩
 have b:j9 g.A g.F g.O g.T<=j9 g.A g.O g.O g.T+joint g.A g.E g.T+joint g.A g.J g.O:=by
   rw[zh g.A g.E];have w:joint g.A g.T g.J<=joint g.A g.J g.O:=by
     rw[zh];exact aE λ i _=>bj (ao g.ts (λ _ _ _=>d7 ..))
       (b8 ..)
   refine aM ?_ (N1 M9 w);rw[j9,j9,joint,joint,<-aH,<-aH];exact aE λ i _=>by rw[<-eV,<-eV];exact bj (y i).1 (b8 ..)
 have c:j9 g.A g.F g.O g.J<=joint g.A g.J g.O+joint g.A g.S g.E+joint g.A g.J g.J:=by
   rw[<-g.jCold g.E,j9,joint,joint,joint,<-aH,<-aH];exact aE λ i _=>by
     rw[<-eV,<-eV];exact bj ((y i).1.trans (N1 (N1 (y i).2 M9) M9)) (b8 ..)
 rw[g.it];exact rZ (λ i=>ak (b8 g.A i) (brp g.A g.F g.O i))
   ((((g.regBad.add g.et).add g.jo).sub (bsp ..) b).up (-97) (by decide))
   ((((g.jo.add g.jEx).add g.jj).sub (bsp ..) c).up (-97) (by decide))
lemma costSmall:
 oD g.A g.F g.O g.I g.ρ+j9 g.A g.F g.O g.I<=1/10000:=by
 have a:=g.bad;have b:=g.rho.small (by decide)
 have c:=g.pileRate.small (by decide)
 have d:=g.outside.small (by decide)
 unfold oD;linarith only[a.small (by decide),aW b a.p,c,d,g.squares.small (by decide)]
end FieldG
set_option maxHeartbeats 3500000 in
lemma uB (a:bs n b x)(hf:(dE b H).Nonempty)
 (hx:996/1000<x) (p:fQ b k (x-1) H M K r)
 {i:gS n} (hi:i∈(dA b k (x-1) H M K r).C) {s:Real} (sp:0<= s) (s2:s<=2):
 let c:=b-1;let f:=dD c r;let V:=nu M c;let q:=if x-1<=46/100 then (r c:Real)/V else 0;let h:=2*(q*V*d c-f)/d M;let U:=c7 b H q s i;let P:=i.2;let t:=b9 b H P (λ e=>h*U.w e);let v:=a7 H P t;let u:=f5 H P t;let X:=l5 b M H (H∪P) u ((U.ts++v).filter (c9 b H P)) h q s;let Y:=l5 b M H H u v h q s
 X.2<=1/10000∧Y.2<=1/10000:=by
 obtain⟨_,l,z,w⟩:=O6 hi;have e:(cC i.1).card=M:=(O6 l).2.1;subst M;intro c f V q h U P t v u X Y;let R:=cC i.1;have hr:85*n<=100*R.card:=p.2.2.2.1.1;obtain⟨g,th,_,_,nb⟩:=i6 a p.1.1 hr hf;have hb:8<=b:=by exact_mod_cast (show(8:Real)<=b by linarith only[a.bL.1,(dN a.big).1])
 have h4:4<=b:=by omega
 have cp:1<=c:=by unfold c;omega
 have np:0<(n:Real):=by linarith only[(bw a).1]
 have eq:(n:Real)=aV n^1000:=by rw[cW];norm_num[bE]
 obtain⟨vp,qp,qv,qn⟩:=qScale a p hx;have fn:f<=n*aV n:=(fR p.2.2.2.2.2.1 cp).2.2.2.trans
   (bk (P3 p.2.2.2.1.2.1) ((P3 (cJ b 1)).trans
    a.small.2.1) (O4 _) np.le)
 have wc:((D H P).card:Real)<=n*aV n:=by
   rw[(o6 z cp H).2.1];exact(eD _ (show 0<=dS H P from O4 _)).trans fn
 have top:q*V*d c<=f:=by
   have m:q*V<=(r c:Real):=by
     unfold q;split
     · rw[bI _ (show 0<V from vp).ne']
     rw[eL];exact O4 _
   exact(aW m (O4 _)).trans (gD (f:=λ j=>(r j:Real)*d j)
     (λ j _=>by unfold d;positivity) (fo.mpr ⟨cp,M9⟩))
 have zz:0<=q*V*d c:=ak (ak qp vp.le) (O4 _);obtain⟨jp,js⟩:=uk sp s2 zz top fn np nb a.small.2.2.2 eq;have bn:|h*s| *n<=2*aV n^10:=by
   rw[cY h,abs_of_nonpos (show s*h<=0 by change s*h/2<=0 at jp;linarith only[jp]),eq]
   change -(s*h/2)*aV n^1000<=_ at js;linarith only[js]
 have q0:0<= s*q:=ak sp qp;have q2:|s*q| *V<=2*n:=by
   rw[cK q0,aT];exact bk s2 qv (ak qp vp.le) (by norm_num)
 have q3:|s*q| *n<=2*aV n^200:=by
   rw[cK q0,aT];exact bk s2 qn (ak qp np.le) (by norm_num)
 have ct:|s*q|≠0->x<=146/100:=by
   intro y;by_contra! r;exact y (by unfold q;rw[bA (by linarith only[r]),ei,abs_zero])
 have chk (A:Mo n) (t':Word n) (da:A=H∨A=H∪P)
   (ins:∀ j∈t',(j∈U.ts∧A=H∪P)∨j∈v)
   (se:∀ j∈t',A≠H->c9 b H P j=true):
   (l5 b R.card H A u t' h q s).2<=1/10000:=by
   let F:=(t'++u).toFinset;let I:=t'.toFinset;have pl (j) (m:j∈F):(j∈U.ts∧j∈I∧A=H∪P)∨j∈t:=by
     rcases P4 (R6 m) with k|k
     · rcases ins j k with r|r
       · exact Or.inl ⟨r.1,R7 k,r.2⟩
       exact Or.inr (Q4 r).1
     exact Or.inr (Q4 k).1
   have pn (j) (m:j∈F):j∈pool b H i h q s:=
     P5 ((pl j m).imp And.left id)
   have ds:gr Test.U (↑F:Set (Test n)):=by
     intro l hl j hj e;have q₁:=(poolInfo h4 (pn _ hl)).2.2;have q₂:=(poolInfo h4 (pn _ hj)).2.2;rw[e,<-q₂] at q₁;cases l;cases j;simp only[Test.mk.injEq];exact⟨e,q₁⟩
   refine FieldG.costSmall (n:=n) ⟨b,x,H,P,A,R,|s*q|,|h*s|,F,I,a,hb,hr,da,g.deg,th,w,
     p.1.1.2.2,⟨K,r,z⟩,wc,fI _,q3,q2,ct,fI _,bn,
     λ _ m=>R7 (gq _ (R6 m)),
     ds,?_,?_,?_,λ _ m=>se _ (R6 m)⟩
   · intro j m
     have b:=(poolInfo h4 (pn _ m)).2.1;rcases pl j m with r|r
     · have v:j.U∈O5 c H R:=g7 r.1
       have e:=(O8 (O6 v).1).2;unfold c at e;refine Or.inr (Or.inl ⟨v,?_,r.2⟩);rcases b with l|l|l
       · omega
       · exact l.2
       omega
     rcases P4 r with p|p
     · have e:j.U.card=2:=(O8 (P0 (g7 p)).1).2
       rcases b with l|l|l
       · omega
       · have:=(O8 l.1).2;omega
       exact Or.inr (Or.inr l)
     refine Or.inl ⟨oW p,?_⟩;obtain⟨V,f,rfl⟩:=R0 p;exact(P0 (mem_toList.mp f)).1
   · intro j m y
     exact ou H P t j ((P4 (R6 m)).resolve_left
       λ d=>y (R7 d))
   intro j m y;have v:j∈v:=(ins j (R6 m)).resolve_left λ d=>y
     (O8 (O6 (g7 d.1)).1).2
   obtain⟨k,o⟩:=Q4 v;have t:¬c6 H P j:=of_decide_eq_true o;refine⟨(o7 H P j.U).mp t,λ e=>?_⟩;rcases P4 k with y|y
   · have l:j.U.card=2:=(O8 (P0 (g7 y)).1).2;omega
   obtain⟨V,f,rfl⟩:=R0 y;obtain⟨d,l⟩:=P0 (mem_toList.mp f);by_contra! c;apply l;refine O7 ⟨O7 ⟨d,c⟩,?_⟩;rw[c6,de,disjoint_comm] at t;exact t
 constructor
 · exact chk _ _ (.inr rfl) (λ j m=>(P4 (Q4 m).1).imp
     (λ h=>⟨h,rfl⟩) id) (λ j m _=>(Q4 m).2)
 exact chk _ _ (.inl rfl) (λ j m=>Or.inr m) λ _ _ y=>(y rfl).elim
def oX (b M:Nat)(H:Mo n)(i:gS n)(h q s:Real):=
 let U:=c7 b H q s i
 let P:=i.2
 let t:=b9 b H P (λ e=>h*U.w e)
 let v:=a7 H P t
 let u:=f5 H P t
 let X:=l5 b M H (H∪P) u ((U.ts++v).filter (c9 b H P)) h q s
 let Y:=l5 b M H H u v h q s
 X.1-Y.1+h8 b H P-g6 b M H (cC i.1) h q s
def principal:=Reg λ n b x=>∀ k (H:Mo n),kU n k->(dE b H).Nonempty->
 996/1000<x->∀ M K r,fQ b k (x-1) H M K r->
 let c:=b-1
 let V:=nu M c
 let q:=if x-1<=46/100 then (r c:Real)/V else 0
 let h:=2*(q*V*d c-dD c r)/d M
 ∀ i∈(dA b k (x-1) H M K r).C,
 -oX b M H i h q 1<=13/10000∧
 oX b M H i h q (1+10/bE n (1/5))<=29992/10000
set_option maxHeartbeats 1500000 in
lemma ofPrincipal (v:principal):pairGap:=by
 filter_upwards[v] with n g
 intro b x a k H f l y M K r p c V q h i hi;obtain⟨z,t⟩:=g b x a k H f l y M K r p i hi;obtain⟨u,w⟩:=uB a l y p hi (s:=1) N9 (by norm_num)
 obtain⟨m,j⟩:=uB a l y p hi (s:=1+10/bE n (1/5))
   (by unfold bE;positivity) (denseBits l a p).1
 simp only[oX,tA,c,V,q,h,Bool.false_eq_true,↓reduceIte] at z t ⊢;constructor
 · exact(N1 (N1 z u) w).trans (by norm_num)
 exact(N1 (N1 t m) j).trans (by norm_num)
lemma locOfPrincipal (v:principal):locSingle:=wX (ofPrincipal v)
lemma vV (he:e∈aY H R)(hk:3<=k)(hr:2*k<=R.card)
 (l:0<=x) (w:2*(k:Real)^2*x<=(R.card:Real)*y) (g:Gd H x)
 (f:aG n->Real) (a:0<=Q)
 (d:∀ U∈n8 R e k,0<=f U∧f U<=2*Q*cx k∧
   (Disjoint (aI U) (aA H)->f U=Q*cx k)):
 |(∑ U∈n8 R e k,f U)-Q*ray R.card k|≤Q*(ray R.card k*y):=by
 let L:=n8 R e k;let T:=L.filter λ U=>¬Disjoint (aI U) (aA H);have v:=(wY he hk hr l w g (show T⊆n8 R e k from aJ ..)
   (by intro U h;obtain⟨p,q,r⟩:=S5 (O6 h).2
       exact⟨p,Q3 ⟨q,r⟩⟩))
 have eq:Q*ray R.card k=∑ _∈L,Q*cx k:=by
   rw[M3,aD,<-pW (P0 he).1 (by omega),dZ]
 rw[eq,<-bC];refine(abs_sum_le_sum_abs ..).trans ?_;have p (U) (i:U∈L) (h:U∉T):|f U-Q*cx k|=0:=by
   rw[(d _ i).2.2 (by by_contra q;exact h (O7 ⟨i,q⟩)),O1,abs_zero]
 rw[<-dT (show T⊆L from aJ ..) p];refine aM (b:=∑ _∈T,Q*cx k) (aE ?_) ?_
 · intro U h
   obtain⟨j,u,_⟩:=d U (O6 h).1;exact abs_le.mpr ⟨by linarith only[j],by linarith only[u]⟩
 rw[M3,aD,dZ];exact bj v a
lemma wZ (hb:4<=b)(hn:2*b<=n)(e:aG n)(he:e∈aY H univ)
 (d:0<=x) (h:2*(b:Real)^2*x<=(n:Real)*y) (m:Gd H x):
 |dU b H e-bS n b|≤bS n b*y:=by
 let Y:=eF b H;let f:=λ U=>if U∈Y then p H {U} else 0;have q:=vV he (by omega:3<=b) (by rw[bB];exact hn) d
   (by rw[bB];exact h) m f N9 (by
     intro U l;have c:=(O8 (O6 l).1).2;have t:0<cx b:=cE b;refine⟨by unfold f;split;exact(pp ..).le;exact M9,?_,?_⟩
     · unfold f
       split
       next v=>
         obtain⟨a,w⟩:=P0 v;have z:occ H U<=1:=by
           by_contra! k;exact w (O7 ⟨a,k⟩)
         rw[pg,c,N5];exact aW ((fT (by norm_num:(1:Real)<=2) z).trans_eq (by norm_num)) t.le
       positivity
     intro v;rw[show f U=p H {U} from aZ (vJ hb c v),pg,c,occ,
       R5 v,dY,pwr,fY])
 have z:(∑ U∈n8 univ e b,f U)=dU b H e:=by
   unfold f dU;rw[<-bv];refine aX ?_ (λ U _=>by rw[p,de])
   ext U;have s:U∈Y->U∈(univ:aG n).powersetCard b:=
     λ i=>(P0 (P0 i).1).1
   obtain⟨a,w⟩:=P0 he;have c:=(O8 a).2;change _↔U∈Y.filter _;simp only[n8,ac,aY,ag,not_false_eq_true,w,and_true];exact⟨λ i=>⟨i.2,O9 ⟨i.1.2,c⟩⟩,
     λ i=>⟨⟨s i.1,(O8 i.2).1⟩,i.1⟩⟩
 rw[z,bB,N2,N2] at q;exact q
lemma zk (hb:4<=b)(hn:2*b<=n)
 (dx:0<=x) (h:2*(b:Real)^2*x<=(n:Real)*y) (m:Gd H x) (ly:0<=y) (uy:y<=1) (P:Mo n):
 |h8 b H P-((∑ e∈D H P,dU b H e^2)/2-
   (d b-1)*bS n b*(∑ U∈touched b H P,(a6 H P U:Real)*p H {U}))|≤
 (D H P).card*(bS n b)^2*y*2:=by
 rw[KC,sub_sub_sub_cancel_right,<-sub_div,abs_div,abs_of_pos (by norm_num:(0:Real)<2)]
 refine(bW (by norm_num:(0:Real)<2)).mpr ?_
 conv_lhs => rw[<-aD,<-M3,<-bC]
 refine(abs_sum_le_sum_abs ..).trans ?_;have eq:((D H P).card:Real)*bS n b^2*y*2*2=
     ∑ _∈D H P,bS n b*y*(4*bS n b):=by rw[M3,aD];ring
 rw[eq];refine aE λ e i=>?_;have j:e∈aY H univ:=P1
   ⟨cR _ (P0 i).1,(P0 i).2⟩
 have a:=wZ hb hn e j dx h m;have p:0<=bS n b:=by unfold bS nu OMA.S_erdos_1156.d;positivity
 have r:bS n b*y<=bS n b:=eT p uy;rw[sq_sub_sq,lG,abs_sub_comm,cY |bS n b+dU b H e|];obtain⟨y₁,y₂⟩:=abs_le.mp a;exact bk a (abs_le.mpr (by constructor <;> linarith only[y₁,y₂,r,p]))
    (fI _) (ak p ly)
set_option maxHeartbeats 2000000 in
lemma F8 (a:bs n b x)(hf:(dE b H).Nonempty)
 (p:fQ b k (x-1) H M K r)
 {i:gS n} (hi:i∈(dA b k (x-1) H M K r).C):
 let P:=i.2
 |h8 b H P-((∑ e∈D H P,dU b H e^2)/2-
   (d b-1)*bS n b*(∑ U∈touched b H P,(a6 H P U:Real)*Avoid.p H {U}))|≤1/1000000:=by
 intro P;obtain⟨_,l,z,_⟩:=O6 hi;have e:(cC i.1).card=M:=(O6 l).2.1;have hr:85*n<=100*(cC i.1).card:=by rw[e];exact p.2.2.2.1.1
 obtain⟨g,t,h,_⟩:=i6 a p.1.1 hr hf;have hb:4<=b:=by exact_mod_cast (show(4:Real)<=b by linarith only[a.bL.1,(dN a.big).1])
 have hn:2*b<=n:=by
   exact_mod_cast (show 2*(b:Real)<=n by linarith only[(bw a).2.2.1,O4 (α:=Real) b])
 have cp:1<=b-1:=by omega
 have fn:dD (b-1) r<=n*aV n:=(fR p.2.2.2.2.2.1 cp).2.2.2.trans
   (bk (P3 p.2.2.2.1.2.1) ((P3 (cJ b 1)).trans
    a.small.2.1) (O4 _) (O4 _))
 have wc:((D H P).card:Real)<=n*aV n:=by
   rw[(o6 z cp H).2.1];exact(eD _ (show 0<=dS H P from O4 _)).trans fn
 have np:0<(n:Real):=by linarith only[(bw a).1]
 have v:=a.small.2.2.2;have q:0<aV n:=by linarith only[v]
 have u:Bnd n (aV n^540/n) (-460):=by
   refine Bnd.div (u:=-460) (v:=1000) ?_ (by positivity) FieldG.eqn
   rw[bI _ np.ne'];exact⟨v,by positivity,by norm_num⟩
 have w:Bnd n (D H P).card 1001:=
   ⟨v,O4 _,wc.trans_eq (by rw[show(1001:ℤ)=1000+1 by decide,zpow_add₀ q.ne',zpow_one,FieldG.eqn (n:=n)])⟩
 have T:=u.sub (show 0<=bS n b by unfold bS nu d;positivity) t
 have b2:Bnd n 2 1:=⟨v,by norm_num,by rw[zpow_one];linarith only[v]⟩
 exact(zk hb hn g.dp h g.deg u.p (by linarith only[u.small (by decide)]) P).trans
   ((((w.mul T.pow).mul u).mul b2).small (by decide))
lemma w3 (he:e∈aY (H∪P) R)(hk:3<=k)(hr:2*k<=R.card)
 (l:0<=x) (w:2*(k:Real)^2*x<=(R.card:Real)*y) (g:Gd (H∪P) x)
 (a:0<=Q):
 |(∑ V∈n8 R e k with Disjoint (aI V) (aA H)∧a6 H P V<=1,
   Q*p (H∪P) {V})-Q*ray R.card k|≤Q*(ray R.card k*y):=by
 rw[bv];refine vV he hk hr l w g _ a ?_;intro U h;have c:=(O8 (O6 h).1).2;have d (z:Disjoint (aI U) (aA H)):p H {U}=cx k:=by
   rw[pg,c,occ,R5 z,dY,pwr,fY,N2]
 have v:=cE k;refine⟨?_,?_,?_⟩
 · split;exact ak a (pp ..).le;exact M9
 · split
   next i=>
     rw[f9,d i.1,cY 2,aT];exact bj (aW ((fT (by norm_num:(1:Real)<=2) i.2).trans_eq (by norm_num)) v.le) a
   positivity
 intro m;have u:aA H⊆aA (H∪P):=by unfold aA;rw[bX];exact fK
 have t:D H P⊆aA (H∪P):=by rw[aA,bX];exact aO.trans gP
 have z:=m.mono_right u;have j:a6 H P U=0:=by rw[a6,R5 (m.mono_right t),dY]
 rw[aZ ⟨z,by omega⟩,f9,d z,j,pwr,fY,N2]
end
end OMA.S_erdos_1156.PlantCalc.Avoid
namespace OMA.S_erdos_1156.PlantCalc.Avoid
open Real Finset Filter Classical
noncomputable section
variable {n b k M K:Nat}{A H P Y:Mo n}{U V R e:aG n}{x y Q B:Real}{r:fB}
 {i j:Test n} {F I J:Clan n} {u v:ℤ}
def oE (f:Test n->Test n->Real)(I J:Clan n):=∑ i∈I,∑ j∈J,f i j
def pL (f:Test n->Test n->Real)(i j:Test n):=if i=j then 0 else f i j
lemma JN (f:Test n->Test n->Real)(I:Clan n):
 oE (pL f) I I=oE f I I-∑ i∈I,f i i:=by
 rw[oE,oE,<-bC];refine aX rfl λ i h=>?_;rw[<-sum_erase_add _ _ h,<-sum_erase_add _ (f i) h,pL,aZ rfl,hO,add_sub_cancel_right];exact aX rfl λ j m=>bA (T0 m).1.symm
lemma through (A:Mo n)(U V:aG n)(o:occ A U<=2)(h:4<=U.card)
 (s:D A {U}⊆D A {V}):U⊆V:=by
 intro z m;by_contra l;have t:(U.erase z).image (λ w=>({z,w}:aG n))⊆aI U∩aA A:=by
   intro e q;obtain⟨w,f,rfl⟩:=Q0 q;obtain⟨a,c⟩:=T0 f;have p:({z,w}:aG n)∈aI U:=O9
     ⟨iH m (S6 c),by simp[a.symm]⟩
   refine Q3 ⟨p,byContradiction λ r=>l ((O8 (ds _ _
     (s (by rw[de];exact P1 ⟨p,r⟩)))).1 (by simp))⟩
 have e:=(aC t).trans o;rw[eY,eB m] at e
 · omega
 intro x hx y hy eq;have v:x∈({z,y}:aG n):=by rw[<-show({z,x}:aG n)={z,y} from eq];simp
 exact eg.mp ((T6 v).resolve_left (T0 hx).1)
namespace FieldG
def L (g:FieldG n):=(g.O\g.I).filter λ i=>i.U.card=g.b
def N (g:FieldG n):=(g.O\g.I).filter λ i=>i.U.card=2
def pd (g:FieldG n):=oE (k9 g.A)
def rd (g:FieldG n):=oE (pL (b6 g.A g.O))
variable (g:FieldG n)
include g
lemma xo:g.X⊆g.O:=λ _ h=>g.ts (O6 h).1
lemma yo:g.Yc⊆g.O:=λ _ h=>g.ts (O6 h).1
lemma zo:g.Z⊆g.O:=λ _ h=>g.ts (O6 h).1
lemma lo:g.L⊆g.O:=λ _ h=>(P0 (O6 h).1).1
lemma no:g.N⊆g.O:=λ _ h=>(P0 (O6 h).1).1
lemma divT (f:Test n->Real):
 (∑ i∈g.T,f i)=(∑ i∈g.X,f i)+(∑ i∈g.Yc,f i)+∑ i∈g.Z,f i:=by
 have:=g.hb;rw[g.xyz,kX,kX]
 · exact Q7 λ _ h l=>by have:=(O6 h).2;have:=(O6 l).2;omega
 exact Q7 λ _ h l=>by
   have:=(O6 l).2;rcases S1 h with k|k <;> have:=(O6 k).2 <;> omega
lemma divL (f:Test n->Real):
 (∑ i∈g.O\g.I,f i)=(∑ i∈g.L,f i)+∑ i∈g.N,f i:=by
 have:=g.hb;have w:g.O\g.I=g.L∪g.N:=by
   ext i;simp only[L,N,bF,ac];refine⟨λ a=>?_,by tauto⟩
   obtain⟨h,z⟩:=P0 a;rcases g.info i (g.os h) with m|m|m
   · exact .inl ⟨a,m.1⟩
   · exact(z m.2.2.1).elim
   exact .inr ⟨a,m.1⟩
 rw[w,kX (Q7 λ _ h l=>by
    have:=(O6 h).2;have:=(O6 l).2;omega)]
lemma splitR:
 nW (b6 g.A g.O) g.I g.F=
 g.rd g.X g.L+g.rd g.X g.N+(g.rd g.Yc g.L+g.rd g.Yc g.N)+g.rd g.Z (g.O\g.I)+
 (g.rd g.X g.X+g.rd g.X g.Yc+g.rd g.X g.Z+
 (g.rd g.Yc g.X+g.rd g.Yc g.Yc+g.rd g.Yc g.Z)+g.rd g.Z g.T)/2:=by
 let f:=b6 g.A g.O;have t:oE f g.I (g.F\g.I)=g.rd g.T (g.O\g.I):=by
   have u:g.O\g.I⊆g.F\g.I:=dk g.os (Subset.refl _);unfold oE;rw[<-dT (f:=λ i=>∑ j∈g.F\g.I,f i j) (show g.T⊆g.I from aN) (λ i h l=>gF λ j _=>
     bA (λ m=>l (Q3 ⟨h,m.1⟩)))]
   refine aX rfl λ i hi=>?_;rw[<-dT (f:=f i) u (λ j h l=>bA (λ m=>l (P1
     ⟨m.2,(P0 h).2⟩)))]
   exact aX rfl λ j h=>(bA (λ e:i=j=> (P0 h).2
     (e ▸ (Q2 hi).1))).symm
 have w:oE (pL f) g.I g.I=g.rd g.T g.T:=by
   have u:g.T⊆g.I:=aN;have z (i j) (e:¬(i∈g.O∧j∈g.O)):pL f i j=0:=by simp[pL,f,b6,e]
   unfold oE;rw[<-dT u (λ i h l=>gF λ j _=>z i j
     (λ m=>l (Q3 ⟨h,m.1⟩)))]
   exact aX rfl λ i _=>(dT u λ j h l=>z i j
     (λ m=>l (Q3 ⟨h,m.2⟩))).symm
 rw[zg];change oE f _ _+(oE f _ _-∑ i∈g.I,f i i)/2=_;rw[t,<-JN,w];unfold rd oE;simp only[g.divL,g.divT,aH]
lemma rdBound (I J:Clan n):0<=g.rd I J∧g.rd I J<=joint g.A I J:=by
 have t (i j):0<=pL (b6 g.A g.O) i j∧
   pL (b6 g.A g.O) i j<= a9 g.A i*rel g.A i j:=by
   have y:=ak (b8 g.A i) (d7 g.A i j);by_cases a:i=j
   · rw[pL,aZ a];exact⟨M9,y⟩
   have v:h9 g.A i j<= a9 g.A i*rel g.A i j:=by
     by_cases e:c6 g.A {i.U} j
     · rw[h9,oi,o8 (i:=i) e,O1,ei,ei];exact y
     rw[a9,aT,j8 (show touch g.A i j from ⟨a,e⟩),h9,oi];exact bj (bj (eD _ (ak (pp ..).le (pp ..).le)) j.lo) i.lo
   obtain⟨p,q,_⟩:=vQ g.A i j;unfold pL b6;split_ifs <;> exact⟨by first | exact M9 | exact p | exact p.trans q,
     by first | exact y | exact v | exact q.trans v⟩
 refine⟨M6 λ i _=>M6 λ j _=>(t i j).1,aE λ i _=>?_⟩;rw[load,M4];exact aE λ j _=>(t i j).2
lemma prodAt (a:i∈g.O)(d:j∈g.O)(ne:i≠j)
 (l:4<= i.U.card) (m:j.U.card<= i.U.card):
 pL (b6 g.A g.O) i j=k9 g.A i j:=by
 rw[pL,bA ne,b6,aZ ⟨a,d⟩,bA];exact λ s=>ne (g.inj (g.os a) (g.os d)
   (aL (through _ _ _ (O6 a).2.1 l s) m))
lemma diagP (s:F⊆g.T){k:Nat}(hk:4<=k)(l:∀ i∈F,i.U.card=k):
 |g.rd F F-g.pd F F|≤1/1000000:=by
 have w:g.rd F F=oE (pL (k9 g.A)) F F:=by
   refine aX rfl λ i h=>aX rfl λ j m=>?_;by_cases a:i=j
   · simp[pL,a]
   rw[g.prodAt (g.ts (s h)) (g.ts (s m)) a (by rw[l _ h];exact hk)
     (by rw[l _ h,l _ m]),pL,bA a]
 have p:0<=∑ i∈F,k9 g.A i i:=M6 λ _ _=>(vQ ..).1;rw[w,JN,pd,sub_right_comm,O1,zero_sub,abs_neg,cK p];refine aM ?_ ((g.bb.pow.mul g.squares).small (by decide))
 rw[o9,M4];refine aM (aE ?_) (ao
   (show F⊆g.I from s.trans aN) λ _ _ _=>by positivity)
 intro i h;rw[k9,inter_self,aT,<-sq];refine aW ?_ (bH _);have v:=(aB (α:=Real)).mpr (aC (ds g.A i.U));rw[aI,aP] at v;exact v.trans (d6 (P3 (g.data (g.os (g.ts (s h)))).1))
lemma ycCross:|g.rd g.Yc g.L-oE (h9 g.A) g.Yc g.L|≤1/1000000:=by
 have r (i) (h:i∈g.Yc) (j) (q:j∈g.L):
   |pL (b6 g.A g.O) i j-h9 g.A i j|≤ a9 g.A i*m8 g.A g.O i j:=by
   have z:i≠j:=by have:=g.hb;have:=(O6 h).2;have:=(O6 q).2;grind
   obtain⟨a,b⟩:=vS g.A g.O z;rw[pL,bA z,abs_sub_comm,cK a];exact b
 refine aM ?_ (g.bad.small (by decide))
 unfold rd oE;rw[<-bC];refine(abs_sum_le_sum_abs ..).trans ((aE ?_).trans
   (ao (show g.Yc⊆g.I from(aJ ..).trans aN)
     λ _ _ _=>ak (b8 ..) (brp ..)))
 intro i h;rw[<-bC,m9,M4];refine(abs_sum_le_sum_abs ..).trans ((aE (r i h)).trans
   (ao (g.lo.trans g.os) λ _ _ _=>ak (b8 ..) ?_))
 unfold m8;split;exact M9;exact d7 ..
set_option maxHeartbeats 2000000 in
lemma reduce:
 |nW (b6 g.A g.O) g.I g.F-
  (g.pd g.X g.L+g.pd g.X g.X/2+g.pd g.Yc g.N+g.pd g.Yc g.Yc/2+
    oE (h9 g.A) g.Yc g.L)|≤10/1000000:=by
 have hb:=g.hb;have z {F:Clan n} (a:F⊆g.O):joint g.A g.Z F<=1/1000000:=by
   refine aM ?_ ((g.zMass.mul g.rho).small (by decide))
   rw[l9,M5];exact aE λ i h=>bj ((ao a
     (λ _ _ _=>d7 g.A i _)).trans (g.rateAll (g.os (g.zo h)))) (b8 ..)
 have xn:joint g.A g.X g.N<=1/1000000:=by
   refine aM ?_ ((g.xMass.mul (g.bm.mul (g.bb.pow.sub (show 0<=d g.b from O4 _)
     (d6 M9)))).small (by decide))
   rw[l9,M5];refine aE λ i h=>bj (yt (g.data (g.os (g.xo h))).1
     (g.inj.mono (show(↑g.N:Set (Test n))⊆g.F from g.no.trans g.os)) g.bp ?_) (b8 ..)
   intro j m;have t:=(O6 m).2;rcases (g.data (g.os (g.no m))).2 with a|a|a
   · omega
   · have:=(O8 a.1).2;omega
   exact a
 have xy:joint g.A g.X g.Yc<=1/1000000:=by
   refine aM ?_ ((g.xMass.mul (g.cbnd 2 0)).small (by decide))
   rw[l9,M5];refine aE λ i h=>bj (uA g.h g.hr (g.data (g.os (g.xo h))).1
     (cJ g.b 1) (by omega) (by decide:0<=2)
     (g.inj.mono (show(↑g.Yc:Set (Test n))⊆g.F from g.yo.trans g.os)) g.q ?_ ?_) (b8 ..)
   · intro j m
     have t:=(O6 m).2;rcases (g.data (g.os (g.yo m))).2 with a|a|a
     · omega
     · exact⟨a.1,(O6 (g.yo m)).2.1,a.2⟩
     omega
   intro j m _;exact(aC aN).trans_eq (O6 m).2
 have xl:g.rd g.X g.L=g.pd g.X g.L:=by
   refine aX rfl λ i h=>aX rfl λ j m=>g.prodAt (g.xo h) (g.lo m) ?_ ?_ ?_
   · exact λ e=>(P0 (O6 m).1).2 (e ▸ (Q2 (O6 h).1).1)
   · rw[(O6 h).2];omega
   rw[(O6 h).2,(O6 m).2]
 have yn:g.rd g.Yc g.N=g.pd g.Yc g.N:=by
   refine aX rfl λ i h=>aX rfl λ j m=>?_;have:=(O6 h).2;have:=(O6 m).2;exact g.prodAt (g.yo h) (g.no m) (by grind) (by omega) (by omega)
 have w (I J:Clan n) (h:joint g.A I J<=1/1000000):=And.intro
   (g.rdBound I J).1 ((g.rdBound I J).2.trans h)
 have a:=abs_le.mp (g.diagP (F:=g.X) (aJ ..) (k:=g.b) (by omega) λ _ h=>(O6 h).2)
 have l:=abs_le.mp (g.diagP (F:=g.Yc) (aJ ..) (k:=g.b-1) (by omega) λ _ h=>(O6 h).2)
 rw[g.splitR,xl,yn];apply abs_le.mpr;constructor <;> linarith only[a,l,abs_le.mp g.ycCross,w _ _ xn,w _ _ xy,
   w _ _ (z (show g.O\g.I⊆g.O from aO)),w _ _ (z g.ts),
   w g.Yc g.X (by rw[zh];exact xy),w g.X g.Z (by rw[zh];exact z g.xo),
   w g.Yc g.Z (by rw[zh];exact z g.yo)]
def δ (n:Nat):=aV n^540/(n:Real)
def act (x:Real):=1-exp (-x)
def M0 (g:FieldG n):=(eF g.b g.H).filter λ U=>a6 g.H g.P U=0
def M1 (g:FieldG n):=(O5 (g.b-1) g.H g.R).filter λ U=>a6 g.H g.P U<=1
def G (g:FieldG n):=g.Q*ray g.R.card (g.b-1)
structure Full (g:FieldG n) (z:Bool):Prop where
 env:g.A=if z then g.H∪g.P else g.H
 lit:Light g.H g.R (g.b-1) (aV n^514) (δ n)
 cap:hit g.H g.R<=aV n^1514
 nb:(n:Real)^2<=10*d g.R.card
 ax:∀ i∈g.F,i.a=if i.U.card=g.b then 1 else if i.U.card=2 then
     (if i.U∈aY g.H g.R then act g.B else 0) else act g.Q
 xx:g.X.image Test.U=(touched g.b g.H g.P).filter λ U=>z=false∨a6 g.H g.P U<=1
 yy:g.Yc.image Test.U=if z then g.M1 else ∅
 ll:g.L.image Test.U=g.M0
 nn:g.N.image Test.U=aY (g.H∪g.P) univ
variable {z:Bool}
lemma dm:Bnd n (δ n) (-460):=by
 have s:0<(n:Real):=by linarith only[(bw g.h).1]
 have t:0<aV n:=by linarith only[g.big]
 exact Bnd.div (u:=-460) (v:=1000)
   (by unfold δ;rw[bI _ s.ne'];exact g.nat 540)
   (by unfold δ;positivity) eqn
lemma gm (a:g.Full z):Bnd n g.G (-997):=by
 have s:0<(n:Real):=by linarith only[(bw g.h).1]
 have t:0<aV n:=by linarith only[g.big]
 have m:=uj s (show 0<d g.R.card by nlinarith only[s,a.nb]) a.nb
   g.qv (show 0<=d (g.b-1) from O4 _)
   (d6 ((P3 (cJ _ _)).trans g.h.small.2.1))
 have p:0<=g.G:=ak g.q (by unfold ray nu d;positivity)
 exact Bnd.div (u:=-997) (v:=1000)
   (((g.cst (y:=20) (by norm_num) (by norm_num)).mul (g.nat 2)).sub
    (ak p s.le) m) p eqn
lemma hn:2*g.b<=n:=by
 exact_mod_cast (show 2*(g.b:Real)<=n by linarith only[(bw g.h).2.2.1,O4 (α:=Real) g.b])
lemma gd (a:g.Full z):
 let m:=aV n^514+↑(g.b-1)
 Gd (g.H∪g.P) m∧0<= m∧2*(g.b:Real)^2*m<=(n:Real)*(2*δ n)∧
 2*(↑(g.b-1):Real)^2*m<=(g.R.card:Real)*(2*δ n):=by
 intro m;obtain⟨K,r,s⟩:=g.sh;have w:((g.b-1:Nat):Real)<=aV n^514:=((P3 (cJ ..)).trans
   g.h.small.2.1).trans (ix (by linarith only[g.big]) (by decide))
 have t:0<aV n:=by linarith only[g.big]
 have np:0<(n:Real):=by linarith only[(bw g.h).1]
 refine⟨xK g.hd (vM s),by unfold m;positivity,?_,?_⟩
 · rw[dZ (n:Real),δ,gZ _ np.ne']
   unfold m;linarith only[bj w (bH (g.b:Real)),
     aW (kI (O4 _) g.h.small.2.1 2) (show 0<=aV n^514 by positivity),
     a8 g.big (by decide:516<540),show 0<=aV n^516 by positivity]
 unfold m;linarith only[a.lit.e',bj w (bH (↑(g.b-1):Real))]
def flux (g:FieldG n)(F:Clan n)(e:aG n):=
 ∑ i∈F with e∈D g.A {i.U},a9 g.A i
lemma fp (F:Clan n)(e:aG n):0<=g.flux F e:=M6 λ _ _=>b8 ..
lemma fluxEq (s:F⊆g.O)(e:aG n)(f:aG n->Real)
 (w:∀ i∈F,i.a=f i.U):
 g.flux F e=∑ U∈F.image Test.U with e∈D g.A {U},f U*p g.A {U}:=by
 rw[flux,bv,bv,gV (g.inj.mono (show(↑F:Set (Test n))⊆g.F from s.trans g.os))];exact aX rfl λ i h=>by rw[a9,w _ h]
lemma flow (I J:Clan n):
 g.pd I J=∑ e∈aI univ,g.flux I e*g.flux J e:=by
 simp only[pd,oE,flux,bv,M5];simp only[M4];rw[fE (s:=aI (univ:aG n))];refine aX rfl λ i _=>?_;rw[fE];refine aX rfl λ j _=>?_;have w:(aI univ).filter (λ e=>e∈D g.A {j.U}∧e∈D g.A {i.U})=
   D g.A {i.U}∩D g.A {j.U}:=by
   ext e;rw[ac,aR];exact⟨λ h=>⟨h.2.2,h.2.1⟩,λ h=>⟨cR _ (P0 h.1).1,⟨h.2,h.1⟩⟩⟩
 simp only[ite_mul,mul_ite,eL,ei,<-ite_and,<-bv,w,
   M3,aD,k9,aT]
lemma hardF (a:g.Full z)(s:F⊆g.O)(w:∀ i∈F,i.U.card=g.b)(e:aG n):
 g.flux F e=∑ U∈F.image Test.U with e∈D g.A {U},p g.A {U}:=by
 simpa only[N2] using g.fluxEq s e (λ _=>1) (λ i h=>by
   rw[a.ax _ (g.os (s h)),aZ (w _ h)])
omit g in
lemma yw (t:a6 H P U=0):D (H∪P) {U}=D H {U}:=by
 rw[a6,gx,<-aQ] at t;rw[l8,de];ext e;have v:=show e∈aI U->e∉D H P from λ m=>Q6 t m;simp only[D,aY,bF,ag] at v ⊢;tauto
omit g in
lemma ord (m:U∈eF b H):U∈(univ:aG n).powersetCard b∧occ H U<=1∧p H {U}<=2*cx b:=by
 obtain⟨h,r⟩:=P0 m;have l:occ H U<=1:=by by_contra! y;exact r (O7 ⟨h,y⟩)
 have w:=(P0 h).1;refine⟨w,l,?_⟩;rw[pg,(O8 w).2];exact aW ((fT (by norm_num:(1:Real)<=2) l).trans_eq (by norm_num)) (cE _).le
lemma commonE (a:g.Full z)(e:aG n):
 g.flux g.L e=∑ U∈g.M0 with e∈D g.H {U},p g.H {U}:=by
 rw[g.hardF a g.lo (λ _ h=>(O6 h).2),a.ll,bv,bv];refine aX rfl λ U h=>?_;rw[a.env]
 split
 · rw[p,yw (O6 h).2];rfl
 rfl
set_option maxHeartbeats 1600000 in
lemma commonApprox (a:g.Full z)(he:e∈aY (g.H∪g.P) univ):
 |g.flux g.L e-bS n g.b|≤bS n g.b*(2*δ n):=by
 have hb:=g.hb;obtain⟨d,l,r,_⟩:=g.gd a;let f:=λ U=>if U∈g.M0 then p g.H {U} else 0;have w:=vV he (by omega:3<=g.b) (by rw[bB];exact g.hn) l
   (by rw[bB];exact r) d f N9 (by
     intro U m;refine⟨by unfold f;split;exact(pp ..).le;exact M9,?_,?_⟩
     · rw[N5]
       unfold f;split
       next t=>exact(ord (O6 t).1).2.2
       have:=cE g.b;positivity
     intro v;rw[aA,bX] at v;have q:=v.mono_right (show aA g.H⊆aA g.H∪aA g.P from fK);have h:a6 g.H g.P U=0:=by
       rw[a6,R5 (v.mono_right
         (show D g.H g.P⊆aA g.H∪aA g.P from aO.trans gP)),dY]
     have c:=(O8 (O6 m).1).2;unfold f;rw[aZ (show U∈g.M0 from O7 ⟨vJ (by omega) c q,h⟩),pg,c,
       occ,R5 q,dY,pwr,fY])
 have q:(∑ U∈n8 univ e g.b,f U)=g.flux g.L e:=by
   unfold f;rw[<-bv,g.commonE a];refine aX ?_ λ _ _=>rfl;have c:=(O8 (P0 he).1).2;have m:e∉aA g.H:=by
     have z:=(P0 he).2;rw[aA,bX] at z;exact λ w=>z (dG _ w)
   ext U;simp only[n8,ac,de,aY,ag,m,not_false_eq_true,and_true];exact⟨λ j=>⟨j.2,O9 ⟨j.1.2,c⟩⟩,
    λ j=>⟨⟨(ord (O6 j.1).1).1,(O8 j.2).1⟩,j.1⟩⟩
 rw[q,bB,N2,N2] at w;exact w
def E0 (g:FieldG n):=aY (g.H∪g.P) univ
def S0 (g:FieldG n):=∑ e∈g.E0,g.flux g.X e
def bump0 (b:Nat)(H P:Mo n):=
 (d b-1)*bS n b*(∑ U∈touched b H P,(a6 H P U:Real)*p H {U})
def sq0 (b:Nat)(H P:Mo n):=∑ e∈D H P,dU b H e^2
lemma sumX (a:g.Full z):
 g.S0=∑ U∈g.X.image Test.U,((aY (g.H∪g.P) U).card:Real)*p g.A {U}:=by
 simp only[S0,g.hardF a g.xo (λ _ h=>(O6 h).2),bv];rw[fE];refine aX rfl λ U _=>?_;have t:g.E0.filter (λ e=>e∈D g.A {U})=aY (g.H∪g.P) U:=by
   ext e;have s:e∈aI U->e∈aI univ:=λ m=>bD (bT _) m;rw[ac,a.env]
   split <;> simp only[de,E0,aY,ag,aA,bX,bF] <;> tauto
 rw[<-bv,t,M3,aD]
lemma sx (a:g.Full z):Bnd n g.S0 544:=by
 refine(g.bb.pow.mul g.xMass).sub (M6 λ _ _=>g.fp ..) ?_;rw[g.sumX a,gV (g.inj.mono (show(↑g.X:Set (Test n))⊆g.F from g.xo.trans g.os)),l9,M4];refine aE λ i h=>?_;have c:=(O6 h).2;rw[a9,a.ax _ (g.os (g.xo h)),aZ c,N2];apply aW _ (pp ..).le;have v:=(aB (α:=Real)).mpr (aC
   (show aY (g.H∪g.P) i.U⊆aI i.U from aO))
 rw[aI,aP,c] at v;exact v.trans (d6 M9)
lemma xEdge (a:g.Full z)(he:e∈g.E0):Bnd n (g.flux g.X e) (-909):=by
 let J:=g.X.filter λ i=>e∈D g.A {i.U};have s:J⊆g.X:=aJ ..;have w:=g.capCone he (Y:=J.image Test.U) (by
   intro U m;obtain⟨i,q,rfl⟩:=Q0 m;exact O7 ⟨O9 ⟨bT _,(O6 (s q)).2⟩,
     (O8 (ds _ _ (O6 q).2)).1⟩) (by
   intro U m;obtain⟨i,q,rfl⟩:=Q0 m;have r:i.U∈g.X.image Test.U:=hS _ (s q);rw[a.xx] at r;exact(O6 (O6 r).1).2)
 rw[eY (g.inj.mono (show(↑J:Set (Test n))⊆g.F from s.trans
   (g.xo.trans g.os)))] at w
 refine((g.cst (y:=4) (by norm_num) (by norm_num)).mul w).sub (g.fp ..) ?_
 rw[dZ,<-aD,<-M3];refine aE λ i m=>?_;have v:=pq (O6 (g.xo (s m))).2.1;rw[(O6 (s m)).2] at v;exact(dQ (pp ..).le i.hi).trans v
set_option maxHeartbeats 2200000 in
lemma xSquare (a:g.Full z):
 |g.pd g.X g.X-(if z then 0 else sq0 g.b g.H g.P)|≤1/1000000:=by
 let W:=D g.H g.P;let f:=λ e=>g.flux g.X e*g.flux g.X e;have su:W⊆aI univ:=aO.trans (cR _);have eq:g.pd g.X g.X=(∑ e∈g.E0,f e)+∑ e∈W,f e:=by
   have t:Disjoint g.E0 W:=by
     apply Q7;intro e m h;apply(P0 m).2;rw[aA,bX];exact cF _ (P0 h).1
   rw[g.flow,<-kX t];refine(dT (mN aO su) λ e h u=>?_).symm;have r:e∈aA g.H:=by
     simp only[W,D] at u;simp only[bF,ag,aA,bX] at u;unfold aA;tauto
   have y:e∈aA g.A:=by
     rw[a.env];split
     · rw[aA,bX];exact dG _ r
     exact r
   have l:g.flux g.X e=0:=gF λ i q=>
     ((P0 (O6 q).2).2 y).elim
   rw[l,eL]
 have w:(∑ e∈W,f e)=if z then 0 else sq0 g.b g.H g.P:=by
   cases z
   · simp only[Bool.false_eq_true,↓reduceIte,sq0]
     refine aX rfl λ e h=>?_;have l:g.flux g.X e=dU g.b g.H e:=by
       rw[g.hardF a g.xo (λ _ h=>(O6 h).2),a.env,a.xx,dU];simp only[Bool.false_eq_true,↓reduceIte,de,true_or,filter_true];refine aX ?_ λ _ _=>by rw[p,de]
       ext U;simp only[ac,touched];exact⟨λ y=>⟨y.1.1,y.2⟩,λ y=>⟨⟨y.1,P9
         ⟨e,Q3 ⟨(P0 y.2).1,h⟩⟩⟩,y.2⟩⟩
     rw[sq];unfold f;rw[l]
   simp only[↓reduceIte];refine gF λ e h=>?_;have m:e∈aA g.A:=by
     rw[a.env,aZ rfl,aA,bX];exact cF _ (P0 h).1
   have l:g.flux g.X e=0:=gF λ i q=>
     ((P0 (O6 q).2).2 m).elim
   unfold f;rw[l,eL]
 rw[eq,w,add_sub_cancel_right,cK (M6 λ _ _=>ak (g.fp ..) (g.fp ..))];have t:0<aV n:=by linarith only[g.big]
 refine aM ?_ (((g.sx a).mul (show Bnd n (aV n^(-909:ℤ)) (-909) from
   ⟨g.big,by positivity,M9⟩)).small (by decide))
 rw[S0,M5];exact aE λ _ m=>bj (g.xEdge a m).l (g.fp ..)
lemma hardMain (a:g.Full z):
 |g.pd g.X g.L-g.S0*bS n g.b|≤1/1000000:=by
 rw[g.flow,<-dT (show g.E0⊆aI univ from aO)
   (λ e h l=>show g.flux g.X e*g.flux g.L e=0 from by
     rw[g.commonE a];suffices (∑ U∈g.M0 with e∈D g.H {U},p g.H {U})=0 by rw[this,ei]
     refine gF λ U m=>False.elim (l (P1 ⟨h,?_⟩));obtain⟨r,t⟩:=O6 m;rw[<-yw (O6 r).2] at t;exact(P0 t).2),S0,M5,<-bC]
 refine(abs_sum_le_sum_abs ..).trans (aM ?_
   (((g.sx a).mul (g.tm.mul (g.dbl.mul g.dm))).small (by decide)))
 rw[S0,M5];exact aE λ e m=>by rw[<-mB,lG,cK (g.fp ..)];exact bj (g.commonApprox a m) (g.fp ..)
omit g in
lemma r9 (H P:Mo n)(U:aG n):occ (H∪P) U=occ H U+a6 H P U:=by
 have w:aI U∩aA (H∪P)=aI U∩aA H∪aI U∩D H P:=by
   ext;simp only[aR,bF,D,ag,aA,bX];tauto
 rw[occ,w,cQ]
 · rfl
 exact Q7 λ _ l h=>(P0 (Q2 h).2).2 (Q2 l).2
omit g in
lemma u3 (c:U.card=b)(H:Mo n):
 ((aY H U).card:Real)+(occ H U:Real)=d b:=by
 rw[aY,occ,<-dI,bO,aI,aP,c];rfl
def coeff (z:Bool):Real:=if z then 2 else 1
set_option maxHeartbeats 1700000 in
lemma hardInc (a:g.Full z):
 |g.S0*bS n g.b-coeff z*bump0 g.b g.H g.P|≤1/1000000:=by
 let T:=touched g.b g.H g.P;let A:=g.H∪g.P;let B:=((univ:aG n).powersetCard g.b).filter (sY A);let w:=λ U=>if z=false∨a6 g.H g.P U<=1 then
   ((aY A U).card:Real)*p g.A {U} else 0
 let f:=λ U=>w U-coeff z*(d g.b-1)*((a6 g.H g.P U:Real)*p g.H {U});have hb:=g.hb;have eq:g.S0*bS n g.b-coeff z*bump0 g.b g.H g.P=
     (∑ U∈T,f U)*bS n g.b:=by
   rw[g.sumX a,a.xx,bv,bump0];unfold f w T A;rw[bC,<-M4];ring
 have o:1<=d g.b:=by
   unfold d;exact_mod_cast (fF (by omega:2<=g.b))
 have p (U) (h:U∈T):
     |f U|≤8*d g.b*((a6 g.H g.P U:Real)*cx g.b)∧(U∉B->|f U|=0):=by
   obtain⟨m,t⟩:=O6 h;obtain⟨r,l,y⟩:=ord m;have c:=u3 (O8 r).2 A;have u:1<=(a6 g.H g.P U:Real):=by exact_mod_cast t
   have j:0<=((aY A U).card:Real):=O4 _;have k:((aY A U).card:Real)<=d g.b:=by linarith only[c,O4 (α:=Real) (occ A U)]
   have b:=cE g.b;have db:0<=d g.b:=O4 _;have h:0<=coeff z∧coeff z<=2:=by unfold coeff;split <;> norm_num
   constructor
   · have ww:0<=w U∧w U<=d g.b*(4*cx g.b):=by
       unfold w
       split
       next i=>
         refine⟨ak j (pp ..).le,bk k ?_ (pp ..).le db⟩;have v:occ g.A U<=2:=by
           rw[a.env];split
           next z1=>rw[r9];simp[z1] at i;omega
           omega
         exact(pq v).trans_eq (by rw[(O8 r).2])
       exact⟨M9,by positivity⟩
     have b1:=bk h.2 (eD (d g.b) N9)
       (sub_nonneg.mpr o) (by norm_num)
     have q:=bk b1 (bj y (O4 (a6 g.H g.P U)))
       (ak (O4 _) (pp ..).le) (by positivity)
     have p:=ak (ak h.1 (sub_nonneg.mpr o))
       (ak (O4 (a6 g.H g.P U)) (pp g.H {U}).le)
     unfold f;apply abs_le.mpr;constructor <;> linarith only[p,q,ww,aW u (ak db b.le),ak db b.le]
   intro i;have v:occ A U<=1:=by by_contra! j;exact i (O7 ⟨r,j⟩)
   have s:occ A U=occ g.H U+a6 g.H g.P U:=r9 ..;have e:a6 g.H g.P U=1:=by omega
   have d:((aY A U).card:Real)=OMA.S_erdos_1156.d g.b-1:=by
     rw[show occ A U=1 by omega,kj] at c;linarith only[c]
   unfold f w coeff;rw[e,aZ (Or.inr M9),d,a.env];cases z <;> norm_num[f9,e,pwr];ring
 have s:T∩B⊆T:=aN;obtain⟨d,l,r,_⟩:=g.gd a;have v:=wR (show D g.H g.P⊆aI univ from aO.trans (cR _))
   (by omega:3<=g.b) (by rw[bB];exact g.hn) l (by rw[bB];exact r) d
 rw[bB] at v;have m:Bnd n (oq B g.H g.P g.b) 82:=
   (((g.wm.mul g.tm).mul (g.dbl.mul g.dm)).sub
     (M6 λ _ _=>ak (O4 _) (cE _).le) v)
 rw[eq,lG,cK g.tm.p];refine aM (aW ((abs_sum_le_sum_abs ..).trans ?_) g.tm.p)
   ((((g.cst (y:=8) (by norm_num) (by norm_num)).mul
     (g.bb.pow.sub (show 0<=OMA.S_erdos_1156.d g.b from O4 _) (d6 M9))).mul m).mul g.tm
       |>.small (by decide))
 rw[<-dT s (λ U h l=>(p U h).2 (λ t=>l (Q3 ⟨h,t⟩))),oq,M4];exact(aE (λ U h=>(p U (s h)).1)).trans
   (ao cO λ _ _ _=>by have:=cE g.b;unfold OMA.S_erdos_1156.d;positivity)
def ER (g:FieldG n):=aY (g.H∪g.P) g.R
lemma bitE (a:g.Full true)(he:e∈g.ER):
 g.flux g.N e=act g.B/2:=by
 have b:=g.hb;have w:e∈g.E0:=P1
   ⟨bD (bT _) (P0 he).1,(P0 he).2⟩
 have l:e∈aY g.H g.R:=by
   refine P1 ⟨(P0 he).1,λ m=>(P0 he).2 ?_⟩;rw[aA,bX];exact dG _ m
 have f (U) (h:U∈g.E0):D g.A {U}={U}:=by
   have c:=(O8 (P0 h).1).2;have m:U∉aA g.A:=by rw[a.env,aZ rfl];exact(P0 h).2
   rw[de,aY];ext V;rw[ag,aI,ah,eg];exact⟨λ i=>aL i.1.1 (by rw[c,i.1.2]),
     by rintro rfl;exact⟨⟨Subset.refl _,c⟩,m⟩⟩
 rw[g.fluxEq g.no e (λ U=>if U∈aY g.H g.R then act g.B else 0)
   (λ i h=>by have c:=(O6 h).2;rw[a.ax _ (g.os (g.no h)),bA (by omega),aZ c]),
   a.nn,show(aY (g.H∪g.P) univ).filter (λ U=>e∈D g.A {U})={e} by
     ext U;rw[ac,eg];exact⟨λ v=>by rw[f _ v.1,eg] at v;exact v.2.symm,
       by rintro rfl;exact⟨w,by rw[f _ w];simp⟩⟩,
   sum_singleton,aZ l,p,f _ w,cI,gj,pwr,jO];ring
lemma ycE (a:g.Full true)(he:e∈g.ER):
 Bnd n |g.flux g.Yc e-g.G| (-1454):=by
 have b:=g.hb;obtain⟨u,l,r,w⟩:=g.gd a;obtain⟨ap,aq,aq2⟩:=ui g.q;have h:=w3 he (by omega:3<=g.b-1)
   ((eI 2 (mQ _)).trans a.lit.big) l w u ap
 have eq:g.flux g.Yc e=∑ U∈n8 g.R e (g.b-1) with
    Disjoint (aI U) (aA g.H)∧a6 g.H g.P U<=1,act g.Q*p (g.H∪g.P) {U}:=by
   rw[g.fluxEq g.yo e (λ _=>act g.Q) (λ i h=>by
     have:=(O6 h).2;rw[a.ax _ (g.os (g.yo h)),bA (by omega),bA (by omega)]),
     a.yy,aZ rfl,a.env,aZ rfl]
   refine aX ?_ λ _ _=>rfl;have c:=(O8 (P0 he).1).2;have m:=(P0 he).2;ext U;rw[M1,O5,n8,ac,ac,ac,ac,ac,de,aY,ag];simp only[aI,ah,c];have h:e∉aA (g.H∪g.P):=m;tauto
 have y:=g.gm a;have p:0<=ray g.R.card (g.b-1):=by unfold ray nu d;positivity
 refine(((y.mul (g.dbl.mul g.dm)).add (g.qm.mul y)).sub (fI _) ?_).up _ (by decide)
 rw[eq,G,act];have v:=aW aq2 p;have t:=(abs_le.mp h);have j:=aW aq (ak p (ak g.dbl.p g.dm.p));apply abs_le.mpr;constructor <;> linarith only[t,v,j,aW aq p,ak (bH g.Q) p]
lemma ycProd (a:g.Full true)(he:e∈g.ER):
 Bnd n |g.flux g.Yc e*g.flux g.N e+g.flux g.Yc e*g.flux g.Yc e/2-
    g.G*(g.B+g.G)/2| (-2400):=by
 rw[g.bitE a he];let y:=g.flux g.Yc e;have v:=g.ycE a he;have d:=g.gm a;have q:Bnd n y (-996):=(d.add v).sub (g.fp ..)
   (by unfold y;linarith only[le_abs_self (g.flux g.Yc e-g.G)])
 obtain⟨ap,aq,aq2⟩:=ui g.bp;have h:Bnd n |act g.B-g.B| (-1978):=g.bm.pow.sub (fI _)
   (by rw[act,abs_sub_comm,cK (sub_nonneg.mpr aq)];exact aq2)
 refine(((q.mul h).add (v.mul ((g.bm.add q).add d))).sub (fI _) ?_).up _ (by decide)
 have w:0<=g.B+y+g.G:=dX (dX g.bp q.p) d.p;have u:=abs_add_le (y*(act g.B-g.B)) ((y-g.G)*(g.B+y+g.G));rw[lG,cK q.p,lG,cK w] at u;change |y*(act g.B/2)+y*y/2-g.G*(g.B+g.G)/2|≤y*|act g.B-g.B|+|y-g.G| *(g.B+y+g.G);rw[show y*(act g.B/2)+y*y/2-g.G*(g.B+g.G)/2=
   (y*(act g.B-g.B)+(y-g.G)*(g.B+y+g.G))/2 by ring,abs_div,abs_of_pos (by norm_num:(0:Real)<2)]
 exact aM (div_le_self (fI _) (by norm_num)) u
set_option maxHeartbeats 2800000 in
lemma ycTotal (a:g.Full true):
 |g.pd g.Yc g.N+g.pd g.Yc g.Yc/2-g.G*(g.B+g.G)/2*d g.R.card|≤2/1000000:=by
 let v:=g.G*(g.B+g.G)/2;have db:=g.gm a;have t:0<aV n:=by linarith only[g.big]
 have su:g.ER⊆aI univ:=aO.trans (bD (bT _));have p:((g.ER.card:Real))<=(n:Real)^2:=by
   have m:=(aB (α:=Real)).mpr (aC su);rw[aI,aP,bB] at m;exact m.trans (d6 M9)
 have w:|g.pd g.Yc g.N+g.pd g.Yc g.Yc/2-g.ER.card*v|≤1/1000000:=by
   rw[g.flow,g.flow,lS,<-aH];rw[<-dT su (λ e _ r=>by
     have m:g.flux g.Yc e=0:=by
       refine gF λ i h=>False.elim (r ?_);obtain⟨u,l⟩:=O6 h;have j:i.U∈g.Yc.image Test.U:=hS _ u;rw[a.yy,aZ rfl] at j;have c:=(O8 (O6 (O6 j).1).1).1;rw[a.env,aZ rfl,de] at l;exact dk (bD c) (Subset.refl _) l
     simp only[m,eL,zero_div,hO]),
     <-aD,<-M3,<-bC]
   refine(abs_sum_le_sum_abs ..).trans (aM ?_
     (((g.nn.pow.sub (O4 _) p).mul (show Bnd n (aV n^(-2400:ℤ)) (-2400) from
       ⟨g.big,by positivity,M9⟩)).small (by decide)))
   rw[<-aD,<-M3];exact aE λ e h=>(g.ycProd a h).l
 have u:((g.ER.card:Real))+((occ (g.H∪g.P) g.R:Nat):Real)=OMA.S_erdos_1156.d g.R.card:=
   u3 rfl _
 have o:Bnd n (occ (g.H∪g.P) g.R) 1515:=by
   rw[r9,dI];exact((g.nat 1514).sub (oY ..) a.cap).add
     (g.wm.sub (O4 _) (P3 (aC cO)))
 have b:=(o.mul (db.mul (g.bm.add db))).small (by decide)
 have j:=ak o.p (ak db.p (dX g.bp db.p));have c:=bZ (·*v) u;unfold v at w c;apply abs_le.mpr;constructor <;> linarith only[abs_le.mp w,c,b,j]
def cv (A:Mo n)(U V:aG n):=p A ({U}∪{V})-p A {U}*p A {V}
def f7 (A X Y:Mo n):=∑ U∈X,∑ V∈Y,cv A U V
omit g in
lemma s6 (A X Y:Mo n):0<=f7 A X Y:=
 M6 λ _ _=>M6 λ _ _=>sub_nonneg.mpr (uw ..)
omit g in
lemma yx (A X Y:Mo n):f7 A X Y=f7 A Y X:=by
 rw[f7,f7,fE];exact aX rfl λ _ _=>aX rfl λ _ _=>by rw[cv,cv,union_comm,cY]
omit g in
lemma F9 (A X:Mo n){J Y:Mo n}(s:J⊆Y):
 f7 A Y X-f7 A J X=f7 A (Y\J) X:=by
 rw[f7,f7,f7,<-io s,add_sub_cancel_right]
lemma cvBound {A X Y:Mo n}{l k:Nat}{R:aG n}(hr:85*n<=100*R.card)
 (hk:k<=g.b) (hw:g.b<=k+1) (hl:l<=2)
 (sx:∀ U∈X,U.card<=g.b∧(l=0∨U.card+l<=k))
 (sy:∀ V∈Y,V∈R.powersetCard k∧occ A V<=2):
 f7 A X Y<=(∑ U∈X,p A {U})*rt n R.card k 2 l:=by
 rw[f7,M5];refine aE λ U h=>?_;let T:=Y.filter λ V=>2<=(V∩U).card;have w:T⊆rQ R U k 2 l:=by
   intro V m;obtain⟨r,s⟩:=O6 m;have a:=(sy V r).1;refine O7 ⟨a,s,?_⟩;have t:=sx _ h;have i:=(aC (show V∩U⊆V from aN)).trans_eq (O8 a).2;have j:=aC (show V∩U⊆U from cO);omega
 have y:=xA g.h hr (sx _ h).1 hk hw (by decide:2<=3) hl (ds A U)
    w (λ _ m=>(sy _ (O6 m).1).2)
 rw[<-dT (show T⊆Y from aJ ..) (λ V m v=>by
   have q:Disjoint (D A {U}) (D A {V}):=by
     by_contra f;obtain⟨e,j,k⟩:=S5 f;obtain⟨d,c⟩:=O8 (ds _ _ j);exact v (O7 ⟨m,c.symm.le.trans
       (aC (subset_inter (O8 (ds _ _ k)).1 d))⟩)
   exact sub_eq_zero.mpr (o8 (i:=ban U) (j:=ban V) q))]
 refine(aE (λ V _=>eD (p A ({U}∪{V}))
   (ak (pp A {U}).le (pp A {V}).le))).trans (y.trans_eq ?_)
 unfold rt;ring
lemma hits {A X:Mo n}{R:aG n}{k:Nat}(s:D g.H g.P⊆aI R)
 (hk:2<=k) (sx:∀ U∈X,U∈R.powersetCard k∧occ A U<=2∧0<a6 g.H g.P U):
 (∑ U∈X,p A {U})<=4*((D g.H g.P).card*ray R.card k):=by
 rw[<-xL s hk,oq,M4];refine(aE ?_).trans (ao
   (show X⊆R.powersetCard k from λ _ h=>(sx _ h).1)
   λ _ _ _=>by have:=cE k;positivity)
 intro U h;obtain⟨m,v,q⟩:=sx _ h;have t:=(pq v);rw[(O8 m).2] at t;exact t.trans (bj (le_mul_of_one_le_left (cE _).le (by exact_mod_cast q)) (by norm_num))
def M2 (g:FieldG n):=(O5 (g.b-1) g.H g.R).filter λ U=>a6 g.H g.P U=0
def fullC (g:FieldG n):=O5 (g.b-1) g.H g.R
def fullH (g:FieldG n):=eF g.b g.H
lemma cBound {A X Y:Mo n}(s:X⊆g.fullC)
 (l:Y⊆g.fullH) (v:∀ V∈Y,occ A V<=2):
 f7 A X Y<=(∑ U∈X,p A {U})*rt n n g.b 2 1:=by
 have b:=g.hb;have t:=g.cvBound (A:=A) (X:=X) (Y:=Y)
   (show 85*n<=100*(univ:aG n).card by rw[bB];omega)
   M9 (by omega) (by decide:1<=2) (λ U m=>by
     have:=(O8 (O6 (s m)).1).2;constructor <;> omega) (λ _ h=>⟨(ord (l h)).1,v _ h⟩)
 rw[bB] at t;exact t
lemma hrs:Bnd n (rt n n g.b 2 1) (-470):=
 (g.hbnd 1510 (by norm_num;linarith only[g.h.hi]) 2 1).up _ (by decide)
lemma qHit (a:g.Full true){A X Y:Mo n}
 (s:X⊆g.fullC) (c:∀ U∈X,occ A U<=2∧0<a6 g.H g.P U)
 (l:Y⊆g.fullH) (v:∀ V∈Y,occ A V<=2):
 g.Q*f7 A X Y<=1/1000000:=by
 have b:=g.hb;obtain⟨K,r,t⟩:=g.sh;have w:=g.hits ((o6 t (by omega) g.H).1.trans aO) (by omega:2<=g.b-1)
   (λ U m=>⟨(O6 (s m)).1,c U m⟩)
 refine(bj ((g.cBound s l v).trans (aW w g.hrs.p)) g.q).trans ?_;exact aM (gN (by unfold G;ring))
   ((((g.cst (y:=4) (by norm_num) (by norm_num)).mul (g.wm.mul (g.gm a))).mul g.hrs).small (by decide))
lemma centerC:
 centerB g.b g.H g.R=f7 g.H g.fullC g.fullH:=by
 refine aX rfl λ U h=>aX rfl λ V m=>?_;have y:D g.H {U}=aI U:=by
   rw[de,aY,cj (O6 h).2]
 rw[cv,p,e3,y,de,p,p,y,de]
lemma crossC (a:g.Full true):
 oE (h9 g.A) g.Yc g.L=act g.Q*f7 g.A g.M1 g.M0:=by
 have b:=g.hb;rw[f7,<-(show g.Yc.image Test.U=g.M1 from a.yy.trans (aZ rfl)),<-a.ll,
   gV (g.inj.mono (show(↑g.Yc:Set (Test n))⊆g.F from g.yo.trans g.os)),M4]
 refine aX rfl λ i h=>?_;rw[gV (g.inj.mono (show(↑g.L:Set (Test n))⊆g.F from g.lo.trans g.os)),M4];have c:=(O6 h).2;exact aX rfl λ j m=>by
   rw[h9,oi,a.ax _ (g.os (g.lo m)),aZ (O6 m).2,N2,
     a.ax _ (g.os (g.yo h)),bA (by omega),bA (by omega)];rfl
lemma chCol:
 g.Q*f7 g.H g.M2 (g.fullH\g.M0)<=1/1000000:=by
 have b:=g.hb;let Y:=g.fullH\g.M0;have y:Y⊆g.fullH:=aO;have t:=g.hits (aO.trans (cR _)) (by omega:2<=g.b) (X:=Y) (A:=g.H) (by
   intro V m;obtain⟨j,r⟩:=P0 m;exact⟨(ord j).1,(ord j).2.1.trans (by decide),jA
     (λ t=>r (O7 ⟨j,t⟩))⟩)
 rw[bB] at t;have w:=g.cvBound (A:=g.H) (X:=Y) (Y:=g.M2) g.hr
   (cJ g.b 1) (by omega) (by decide:0<=2)
   (λ U m=>by have:=(O8 (ord (y m)).1).2;constructor <;> omega)
   (λ V m=>by
     obtain⟨h,z⟩:=O6 (O6 m).1;exact⟨h,by rw[occ,R5 z,dY];decide⟩)
 rw[yx];refine(bj w g.q).trans ?_;rw[dZ];exact(aW t (g.cbnd 2 0).p).trans
   ((((g.cst (y:=4) (by norm_num) (by norm_num)).mul (g.wm.mul g.tm)).mul (g.cbnd 2 0)).small (by decide))
lemma chAct:
 (g.Q-act g.Q)*f7 g.H g.fullC g.fullH<=1/1000000:=by
 obtain⟨_,q,r⟩:=ui g.q;have s:(∑ U∈g.fullC,p g.H {U})<=nu g.R.card (g.b-1):=by
   refine(aE (g:=λ U=>cx (g.b-1)) ?_).trans
     ((ao (show g.fullC⊆g.R.powersetCard (g.b-1) from aJ ..)
       λ _ _ _=>(cE _).le).trans_eq ?_)
   · intro U h
     obtain⟨m,t⟩:=O6 h;rw[pg,occ,R5 t,dY,(O8 m).2,pwr,fY,N2]
   rw[M3,aD,aP];rfl
 have v:=g.cBound (A:=g.H) (X:=g.fullC) (Y:=g.fullH) (Subset.refl _) (Subset.refl _)
   (λ _ h=>(ord h).2.1.trans (by decide))
 refine(bk r (v.trans (aW s g.hrs.p)) (s6 ..) (bH g.Q)).trans ?_;exact aM (gN (by ring)) (((g.qm.mul g.vm).mul g.hrs).small (by decide))
set_option maxHeartbeats 2400000 in
lemma cleanHard (a:g.Full true):
 |oE (h9 g.A) g.Yc g.L-g.Q*centerB g.b g.H g.R|≤4/1000000:=by
 have u:g.M2⊆g.M1:=by
   intro U h;obtain⟨m,e⟩:=O6 h;exact O7 ⟨m,e.le.trans (by decide)⟩
 have w:g.M1⊆g.fullC:=aJ ..;have q:g.M0⊆g.fullH:=aJ ..;have t:f7 g.A g.M2 g.M0=f7 g.H g.M2 g.M0:=by
   refine aX rfl λ U h=>aX rfl λ V m=>?_;simp only[cv,p,e3,a.env,↓reduceIte,yw (O6 h).2,yw (O6 m).2]
 have c (U) (m:U∈g.fullC):occ g.H U=0:=by
   rw[occ,R5 (O6 m).2,dY]
 have z (U) (m:U∈g.fullC) (l:U∉g.M2):0<a6 g.H g.P U:=
   jA (λ r=>l (O7 ⟨m,r⟩))
 have k:=g.qHit a (A:=g.A) (X:=g.M1\g.M2) (aO.trans w) (by
   intro U h;obtain⟨v,l⟩:=P0 h;have:=(O6 v).2;rw[a.env,aZ rfl,r9,c U (w v)];exact⟨by omega,z _ (w v) l⟩) q (by
     intro V m;rw[a.env,aZ rfl,r9,(O6 m).2,hO];exact(ord (q m)).2.1.trans (by decide))
 have j:=g.qHit a (A:=g.H) (X:=g.fullC\g.M2) aO (by
   intro U h;obtain⟨v,l⟩:=P0 h;exact⟨by rw[c _ v];decide,z _ v l⟩) (Subset.refl _) (λ _ h=>(ord h).2.1.trans (by decide))
 have m:f7 g.H g.M2 g.fullH-f7 g.H g.M2 g.M0=f7 g.H g.M2 (g.fullH\g.M0):=by
   rw[yx,yx _ _ g.M0,yx _ _ (_\_),F9 _ _ q]
 obtain⟨ap,aq,_⟩:=ui g.q;change act g.Q<=g.Q at aq;have l:=g.chCol;rw[g.centerC,g.crossC a];have d:=F9 g.A g.M0 u;rw[t] at d;have i:=F9 g.H g.fullH (u.trans w);have r:=g.chAct;have y:=aW aq (s6 g.A (g.M1\g.M2) g.M0);have o:=ak ap (s6 g.A (g.M1\g.M2) g.M0);change 0<=act g.Q*_ at o;rw[<-d] at y o k;rw[<-i] at j;rw[<-m] at l;have x:=aW aq (s6 g.H g.M2 g.M0);have y1:=bj (sub_nonneg.mp (show 0<=f7 g.H g.fullC g.fullH-f7 g.H g.M2 g.fullH by
   rw[i];exact s6 ..)) g.q
 have y2:=bj (sub_nonneg.mp (show 0<=f7 g.H g.M2 g.fullH-f7 g.H g.M2 g.M0 by
   rw[m];exact s6 ..)) g.q
 have y3:=bj (sub_nonneg.mp (show 0<=f7 g.H g.fullC g.fullH-f7 g.H g.M2 g.M0 by
   linarith only[s6 g.H (g.fullC\g.M2) g.fullH,i,m,s6 g.H g.M2 (g.fullH\g.M0)]))
   (sub_nonneg.mpr aq)
 apply abs_le.mpr;constructor <;> linarith only[l,j,k,r,y,o,x,y1,y2,y3]
def target (z:Bool)(b:Nat)(H P:Mo n)(R:aG n)(Q B:Real):=
 let G:=Q*ray R.card (b-1)
 coeff z*bump0 b H P+(if z then 0 else sq0 b H P)/2+
   (if z then G*(B+G)/2*d R.card+Q*centerB b H R else 0)
set_option maxHeartbeats 1500000 in
lemma estimate (a:g.Full z):
 |nW (b6 g.A g.O) g.I g.F-target z g.b g.H g.P g.R g.Q g.B|≤20/1000000:=by
 have t:=abs_le.mp (g.hardInc a);have y:=abs_le.mp (g.hardMain a);have s:=abs_le.mp (g.xSquare a);have b:=abs_le.mp g.reduce;unfold target;change |_-(_+_+(if z then g.G*(g.B+g.G)/2*d g.R.card+g.Q*centerB g.b g.H g.R else 0))|≤_;cases z
 · have v:g.Yc=∅:=by
     rw[<-image_eq_empty (f:=Test.U),a.yy];rfl
   simp only[v,pd,oE,sum_empty,Bool.false_eq_true,↓reduceIte] at s b ⊢;unfold pd oE at y;apply abs_le.mpr;constructor <;> linarith only[s,b,t,y]
 have k:=abs_le.mp (g.ycTotal a);have m:=abs_le.mp (g.cleanHard a);simp only[↓reduceIte] at s ⊢;apply abs_le.mpr;constructor <;> linarith only[s,b,t,y,k,m]
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 24576 in
lemma fullOf (az:g.A=if z then g.H∪g.P else g.H)
 (l:Light g.H g.R (g.b-1) (aV n^514) (δ n))
 (c:hit g.H g.R<=aV n^1514) (d:(n:Real)^2<=10*d g.R.card)
 (ax:∀ i∈g.F,i.a=if i.U.card=g.b then 1 else if i.U.card=2 then
   (if i.U∈aY g.H g.R then act g.B else 0) else act g.Q)
 (pt:∀ i∈g.I,z=true->c9 g.b g.H g.P i=true)
 (bc:∀ i∈g.F,i.U.card=2 -> i.U∈aY g.H univ)
 (cy:∀ i∈g.F,i.U.card=g.b-1->z=true)
 (ha:∀ U∈g.fullH,z=false∨a6 g.H g.P U<=1 -> U∈g.F.image Test.U)
 (ya:z=true -> (g.M1 ⊆ g.F.image Test.U))
 (na:g.E0⊆g.F.image Test.U):
 g.Full z:=by
 have b:=g.hb;have ti (i) (m:i∈g.F) (r:i.U.card≠g.b-1):i∈g.I↔0<a6 g.H g.P i.U:=by
   refine⟨λ h=>(g.near i h r).1,λ v=>byContradiction λ j=>?_⟩;exact(o7 g.H g.P i.U).mpr v (g.far i m j)
 have pick (i) (h:i∈g.T):z=false∨a6 g.H g.P i.U<=1:=by
   by_cases v:z=true
   · right
     refine(of_decide_eq_true (pt i (Q2 h).1 v)).resolve_right ?_;rintro⟨_,W,j,q,s⟩;have t:aI W⊆aI i.U∩aA g.A:=by
       rw[az,aZ v,aA,bX];exact λ _ m=>Q3 ⟨bD s m,cF _
         (Q9 ⟨W,j,m⟩)⟩
     have w:=(aC t).trans (O6 (g.ts h)).2.1;rw[aI,aP,q] at w;exact(by decide:¬cS 4 2<=2) ((cH 2 (by omega:4<=g.b-1)).trans w)
   exact .inl (by cases z <;> first | rfl | contradiction)
 have hh (i) (m:i∈g.O) (q:i.U.card=g.b):i.U∈g.fullH:=by
   rcases g.info i (g.os m) with u|u|u
   · exact P1 ⟨u.2,λ j=>by
       have w:occ g.H i.U<=1:=(O6 m).2.2 q;have t:2<=occ g.H i.U:=(O6 j).2;omega⟩
   · have:=(O8 (O6 u.1).1).2;omega
   omega
 have oh (U) (h:U∈g.fullH) (v:z=false∨a6 g.H g.P U<=1):
   ∃ i∈g.O,i.U=U:=by
   obtain⟨i,m,rfl⟩:=Q0 (ha U h v);have u:=(ord h).2.1;refine⟨i,O7 ⟨m,?_,λ _=>u⟩,rfl⟩;rcases v with p|p
   · rw[az,bA (by simp[p])];omega
   have:=g.oadd i.U;omega
 have ne (U) (h:U∈aY g.H univ):
   U∈g.E0↔a6 g.H g.P U=0:=by
   obtain⟨h,m⟩:=P0 h;have u:aI U={U}:=by
     have c:=(O8 h).2;ext e;rw[aI,ah,eg];exact⟨λ a=>aL a.1 (by rw[a.2,c]),by rintro rfl;exact⟨Subset.refl _,c⟩⟩
   rw[a6,u,gx,<-aQ,disjoint_singleton_left,
     E0,aY,ag,D,ag,aA,bX,bF]
   unfold aA at m;simp only[aA];tauto
 refine⟨az,l,c,d,ax,?_,?_,?_,?_⟩
 · ext U
   constructor
   · intro m
     obtain⟨i,h,rfl⟩:=Q0 m;obtain⟨t,r⟩:=O6 h;exact O7 ⟨O7 ⟨hh _ (g.ts t) r,
       (g.near _ (Q2 t).1 (by omega)).1⟩,pick _ t⟩
   intro m;obtain⟨v,y⟩:=O6 m;obtain⟨h,j⟩:=O6 v;obtain⟨i,w,rfl⟩:=oh _ h y;have q:=(O8 (ord h).1).2;exact Q1 ⟨i,O7 ⟨Q3
     ⟨(ti _ (g.os w) (by omega)).mpr j,w⟩,q⟩,rfl⟩
 · ext U
   constructor
   · intro m
     obtain⟨i,h,rfl⟩:=Q0 m;obtain⟨t,r⟩:=O6 h;have u:=cy _ (g.os (g.ts t)) r;rw[aZ u];rcases g.info i (g.os (g.ts t)) with k|k|k
     · omega
     · exact O7 ⟨k.1,(pick _ t).resolve_left (by simp[u])⟩
     omega
   split
   next v=>
     intro m;obtain⟨i,h,rfl⟩:=Q0 (ya v m);obtain⟨w,t⟩:=O6 m;obtain⟨j,o⟩:=O6 w;have q:=(O8 j).2;have r:occ g.H i.U=0:=by rw[occ,R5 o,dY]
     have:=g.oadd i.U;have u:i∈g.I:=by
       rcases g.info _ h with k|k|k
       · omega
       · exact k.2.2.1
       omega
     exact Q1 ⟨i,O7 ⟨Q3 ⟨u,O7
       ⟨h,by omega,λ _=>by omega⟩⟩,q⟩,rfl⟩
   simp
 · ext U
   constructor
   · intro m
     obtain⟨i,h,rfl⟩:=Q0 m;obtain⟨t,r⟩:=O6 h;obtain⟨u,v⟩:=P0 t;exact O7 ⟨hh _ u r,fN
       (mt (ti i (g.os u) (by omega)).mpr v)⟩
   intro m;obtain⟨u,v⟩:=O6 m;obtain⟨i,w,rfl⟩:=oh _ u (.inr (v.le.trans (by decide)))
   have q:=(O8 (ord u).1).2;exact Q1 ⟨i,O7 ⟨P1 ⟨w,λ h=>by
     have:=(g.near _ h (by omega)).1;omega⟩,q⟩,rfl⟩
 ext U;constructor
 · intro m
   obtain⟨i,h,rfl⟩:=Q0 m;obtain⟨t,r⟩:=O6 h;obtain⟨u,v⟩:=P0 t;exact(ne _ (bc i (g.os u) r)).mpr (fN (mt (ti i (g.os u) (by omega)).mpr v))
 intro m;obtain⟨i,w,rfl⟩:=Q0 (na m);have q:=(O8 (P0 m).1).2;have v:=(ne _ (bc _ w q)).mp m;have h:occ g.A i.U<=2:=by
   unfold occ;refine(aC aN).trans ?_;rw[aI,aP,q];decide
 exact Q1 ⟨i,O7 ⟨P1 ⟨O7
   ⟨w,h,λ _=>by omega⟩,λ j=>by have:=(g.near _ j (by omega)).1;omega⟩,q⟩,rfl⟩
end FieldG
lemma u4 (w:aG n->Real)(m:U∈Y):∃ j∈i5 Y w,j.U=U:=by
 unfold i5;exact⟨_,ck.mpr ⟨U,mem_toList.mpr m,rfl⟩,rfl⟩
set_option maxHeartbeats 2400000 in
lemma Gt {h q s X Y:Real}(b:Nat)(H P:Mo n)(R:aG n)
 (l:|X-FieldG.target true b H P R (|s*q|) (|h*s|)|≤20/1000000)
 (m:|Y-FieldG.target false b H P R (|s*q|) (|h*s|)|≤20/1000000)
 (q0:0<= s*q) (h0:h*s<=0)
 (e:|h8 b H P-(FieldG.sq0 b H P/2-FieldG.bump0 b H P)|≤1/1000000):
 |X-Y+h8 b H P-g6 b R.card H R h q s|≤1/1000:=by
 simp only[FieldG.target,FieldG.coeff,Bool.false_eq_true,↓reduceIte,
   cK q0,abs_of_nonpos h0] at l m
 have t:g6 b R.card H R h q s=
   (s*q*ray R.card (b-1))*(-(h*s)+s*q*ray R.card (b-1))/2*d R.card+s*q*centerB b H R:=by
   unfold g6 ray;ring
 rw[t];apply abs_le.mpr;constructor <;> linarith only[abs_le.mp e,abs_le.mp l,abs_le.mp m]
set_option maxHeartbeats 5500000 in
lemma s7 (a:bs n b x)(hf:(dE b H).Nonempty)
 (hx:996/1000<x) (p:fQ b k (x-1) H M K r)
 {i:gS n} (hi:i∈(dA b k (x-1) H M K r).C) {s:Real} (sp:0<= s) (s2:s<=2):
 let c:=b-1;let f:=dD c r;let V:=nu M c;let q:=if x-1<=46/100 then (r c:Real)/V else 0;let h:=2*(q*V*d c-f)/d M
 |oX b M H i h q s|≤1/1000:=by
 obtain⟨_,l,z,w⟩:=O6 hi;have e:(cC i.1).card=M:=(O6 l).2.1;subst M;intro c f V q h;let R:=cC i.1;let U:=c7 b H q s i;let P:=i.2;let t:=b9 b H P (λ e=>h*U.w e);let v:=a7 H P t;let u:=f5 H P t;let X:=l5 b R.card H (H∪P) u ((U.ts++v).filter (c9 b H P)) h q s;let Y:=l5 b R.card H H u v h q s;have hr:85*n<=100*R.card:=p.2.2.2.1.1;obtain⟨g,th,_,hc,nb⟩:=i6 a p.1.1 hr hf;have hb:8<=b:=by exact_mod_cast (show(8:Real)<=b by linarith only[a.bL.1,(dN a.big).1])
 have h4:4<=b:=by omega
 have cp:1<=c:=by unfold c;omega
 have np:0<(n:Real):=by linarith only[(bw a).1]
 have eq:(n:Real)=aV n^1000:=by rw[cW];norm_num[bE]
 obtain⟨vp,qp,qv,qn⟩:=qScale a p hx;have fn:f<=n*aV n:=(fR p.2.2.2.2.2.1 cp).2.2.2.trans
   (bk (P3 p.2.2.2.1.2.1) ((P3 (cJ b 1)).trans
    a.small.2.1) (O4 _) np.le)
 have wc:((D H P).card:Real)<=n*aV n:=by
   rw[(o6 z cp H).2.1];exact(eD _ (show 0<=dS H P from O4 _)).trans fn
 have top:q*V*d c<=f:=by
   have m:q*V<=(r c:Real):=by
     unfold q;split
     · rw[bI _ (show 0<V from vp).ne']
     rw[eL];exact O4 _
   exact(aW m (O4 _)).trans (gD (f:=λ j=>(r j:Real)*d j)
     (λ j _=>by unfold d;positivity) (fo.mpr ⟨cp,M9⟩))
 have zz:0<=q*V*d c:=ak (ak qp vp.le) (O4 _);obtain⟨jp,js⟩:=uk sp s2 zz top fn np nb a.small.2.2.2 eq;have bn:|h*s| *n<=2*aV n^10:=by
   rw[cY h,abs_of_nonpos (show s*h<=0 by change s*h/2<=0 at jp;linarith only[jp]),eq]
   change -(s*h/2)*aV n^1000<=_ at js;linarith only[js]
 have q0:0<= s*q:=ak sp qp;have q2:|s*q| *V<=2*n:=by
   rw[cK q0,aT];exact bk s2 qv (ak qp vp.le) (by norm_num)
 have q3:|s*q| *n<=2*aV n^200:=by
   rw[cK q0,aT];exact bk s2 qn (ak qp np.le) (by norm_num)
 have ct:|s*q|≠0->x<=146/100:=by
   intro y;by_contra! r;exact y (by unfold q;rw[bA (by linarith only[r]),ei,abs_zero])
 have h0:h*s<=0:=by
   change s*h/2<=0 at jp;linarith only[jp]
 have chk (l6:Bool):
   let A:=if l6 then H∪P else H;let t':=if l6 then (U.ts++v).filter (c9 b H P) else v
   |(l5 b R.card H A u t' h q s).1-FieldG.target l6 b H P R (|s*q|) (|h*s|)|≤20/1000000:=by
   intro A t';have da:A=H∨A=H∪P:=by unfold A;split <;> simp
   have ins (j) (m:j∈t'):(j∈U.ts∧A=H∪P)∨j∈v:=by
     unfold t' at m
     split at m
     next y=>exact(P4 (Q4 m).1).imp (λ i=>⟨i,aZ y⟩) id
     exact .inr m
   have pick (j) (m:j∈t') (l:l6=true):c9 b H P j=true:=by
     rw[show t'=(U.ts++v).filter (c9 b H P) from aZ l] at m;exact(Q4 m).2
   have se (j) (m:j∈t') (y:A≠H):c9 b H P j=true:=pick j m
     (by by_contra e;exact y (bA e))
   let F:=(t'++u).toFinset;let I:=t'.toFinset;have pl (j) (m:j∈F):(j∈U.ts∧j∈I∧A=H∪P)∨j∈t:=by
     rcases P4 (R6 m) with k|k
     · rcases ins j k with r|r
       · exact Or.inl ⟨r.1,R7 k,r.2⟩
       exact Or.inr (Q4 r).1
     exact Or.inr (Q4 k).1
   have pn (j) (m:j∈F):j∈pool b H i h q s:=
     P5 ((pl j m).imp And.left id)
   have ds:gr Test.U (↑F:Set (Test n)):=by
     intro l hl j hj e;have q₁:=(poolInfo h4 (pn _ hl)).2.2;have q₂:=(poolInfo h4 (pn _ hj)).2.2;rw[e,<-q₂] at q₁;cases l;cases j;simp only[Test.mk.injEq];exact⟨e,q₁⟩
   let gg:FieldG n:=by
     refine⟨b,x,H,P,A,R,|s*q|,|h*s|,F,I,a,hb,hr,da,g.deg,th,w,
       p.1.1.2.2,⟨K,r,z⟩,wc,fI _,q3,q2,ct,fI _,bn,
       λ _ m=>R7 (gq _ (R6 m)),
       ds,?_,?_,?_,λ _ m=>se _ (R6 m)⟩
     · intro j m
       have b:=(poolInfo h4 (pn _ m)).2.1;rcases pl j m with r|r
       · have v:j.U∈O5 c H R:=g7 r.1
         have e:=(O8 (O6 v).1).2;unfold c at e;refine Or.inr (Or.inl ⟨v,?_,r.2⟩);rcases b with l|l|l
         · omega
         · exact l.2
         omega
       rcases P4 r with p|p
       · have e:j.U.card=2:=(O8 (P0 (g7 p)).1).2
         rcases b with l|l|l
         · omega
         · have:=(O8 l.1).2;omega
         exact Or.inr (Or.inr l)
       refine Or.inl ⟨oW p,?_⟩;obtain⟨V,f,rfl⟩:=R0 p;exact(P0 (mem_toList.mp f)).1
     · intro j m y
       exact ou H P t j ((P4 (R6 m)).resolve_left
         λ d=>y (R7 d))
     intro j m y;have v:j∈v:=(ins j (R6 m)).resolve_left λ d=>y
       (O8 (O6 (g7 d.1)).1).2
     obtain⟨k,o⟩:=Q4 v;have t:¬c6 H P j:=of_decide_eq_true o;refine⟨(o7 H P j.U).mp t,λ e=>?_⟩;rcases P4 k with y|y
     · have l:j.U.card=2:=(O8 (P0 (g7 y)).1).2;omega
     obtain⟨V,f,rfl⟩:=R0 y;obtain⟨d,l⟩:=P0 (mem_toList.mp f);by_contra! c;apply l;refine O7 ⟨O7 ⟨d,c⟩,?_⟩;rw[c6,de,disjoint_comm] at t;exact t
   have add (j) (m:j∈t) (y:l6=false∨a6 H P j.U<=1):j.U∈F.image Test.U:=by
     refine Q1 ⟨j,R7 (P5 ?_),rfl⟩;by_cases r:c6 H P j
     · exact .inr (Q5 ⟨m,decide_eq_true r⟩)
     left
     have vj:j∈v:=Q5 ⟨m,decide_eq_true r⟩;unfold t';split
     next u=>exact Q5 ⟨P5 (.inr vj),decide_eq_true (.inl (y.resolve_left (by simp[u])))⟩
     exact vj
   refine gg.estimate (z:=l6) (gg.fullOf (z:=l6) rfl g hc nb ?_
     (λ _ m=>pick _ (R6 m)) ?_ ?_ ?_ ?_ ?_)
   · intro j m
     change j.a=if j.U.card=b then 1 else if j.U.card=2 then
       (if j.U∈aY H R then FieldG.act |h*s| else 0) else FieldG.act |s*q|
     rw[(poolInfo h4 (pn j m)).2.2];simp only[c7,FieldG.act,abs_of_nonpos h0,neg_neg,cK q0,
       eO (neg_nonpos.mpr q0)]
     by_cases l:j.U∈aY H R
     · simp only[R] at l ⊢
       simp[l,eO h0]
     simp only[R] at l ⊢;simp[l]
   · intro j m e
     change j.U.card=2 at e;rcases pl j m with p|p
     · have y:j.U.card=b-1:=(O8 (O6 (g7 p.1)).1).2;omega
     rcases P4 p with d|d
     · exact g7 d
     have:=oW d;omega
   · intro j m e
     change j.U.card=b-1 at e;by_contra u;have y:j∈t:=by
       rcases P4 (R6 (show j∈F from m)) with q|q
       · rw[show t'=v from bA u] at q;exact(Q4 q).1
       exact(Q4 q).1
     have r:=(u2 h4 H P (λ e=>h*U.w e)).2 j y;omega
   · intro W m h
     obtain⟨a,r⟩:=P0 (show W∈eF b H from m);exact add (ban W) (P5 (.inr (ck.mpr
       ⟨W,mem_toList.mpr (P1 ⟨a,λ d=>r (O6 d).1⟩),rfl⟩))) h
   · intro y W m
     obtain⟨a,d⟩:=O6 (show W∈(O5 c H R).filter λ V=>a6 H P V<=1 from m);obtain⟨j,p,rfl⟩:=u4 (λ _=>-(s*q)) a;have q:j∈t':=by
       rw[show t'=(U.ts++v).filter (c9 b H P) from aZ y];exact Q5 ⟨P5 (.inl p),decide_eq_true (.inl d)⟩
     exact Q1 ⟨j,R7 (gq _ q),rfl⟩
   intro W m;obtain⟨d,y⟩:=P0 (show W∈aY (H∪P) univ from m);rw[aA,bX] at y;obtain⟨j,jm,rfl⟩:=u4 (λ e=>h*U.w e) (show W∈aY H univ from
     P1 ⟨d,λ r=>y (dG _ r)⟩)
   refine add j (P5 (.inl jm)) (.inr ?_);refine(aC aN).trans ?_;rw[aI,aP,(O8 d).2];decide
 exact Gt (X:=X.1) (Y:=Y.1) b H P R (chk true) (chk false) q0 h0
   (F8 a hf p hi)
set_option maxHeartbeats 2800000 in
lemma principal_holds : principal:=by
 filter_upwards with n
 intro b x a k H f l y M K r p c V q h i hi;have u:|oX b M H i h q 1|≤1/1000:=
   s7 a l y p hi N9 (by norm_num)
 have v:|oX b M H i h q (1+10/bE n (1/5))|≤1/1000:=
   s7 a l y p hi (by unfold bE;positivity) (denseBits l a p).1
 exact⟨(neg_le_abs _).trans (u.trans (by norm_num)),
   (le_abs_self _).trans (v.trans (by norm_num))⟩
lemma pairGap_holds : pairGap := ofPrincipal principal_holds
lemma locSingle_holds : locSingle := locOfPrincipal principal_holds
end
end OMA.S_erdos_1156.PlantCalc.Avoid
end
namespace OMA.S_erdos_1156
open Filter Classical
namespace PlantCalc
namespace Avoid
theorem localInput_of : locSingle → locPair → localInput := by
  intro hs hp
  filter_upwards [hs, hp] with n s p
  intro b x a k H hk hf hx M K r t
  unfold localEst
  exact ⟨s b x a k H hk hf hx M K r t, p b x a k H hk hf hx M K r t⟩
end Avoid
theorem neededThick_holds : neededThick :=
  Avoid.reduceThick (Avoid.localInput_of Avoid.locSingle_holds
    (Avoid.Duo.reducePair Avoid.Duo.want_holds))
theorem needed_holds : needed := by
  filter_upwards [neededThin_holds, neededThick_holds] with n l u
  intro b x a k H hk hf
  exact ⟨l b x a k H hk hf, u b x a k H hk hf⟩
theorem Plant_holds : Plant := reduceNeeded needed_holds
end PlantCalc
end OMA.S_erdos_1156

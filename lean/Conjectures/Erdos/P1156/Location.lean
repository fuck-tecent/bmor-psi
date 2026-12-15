import Conjectures.Erdos.P1156.Sparse

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace P1156NamesLocation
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
end P1156NamesLocation

namespace OMA.S_erdos_1156
open Finset renaming card_biUnion->iC,card_biUnion_le->ek,card_eq_zero->gx,card_fin->bB,card_image_le->iX,card_insert_of_notMem->dR,card_le_card->aC,card_le_card_of_injOn->lI,card_le_univ->gA,card_pair->kZ,card_pos->cZ,card_powersetCard->aP,card_product->iT,card_sdiff_of_subset->dV,card_singleton->gj,disjoint_iff_inter_eq_empty->aQ,disjoint_left->bg,eq_of_subset_of_card_le->aL,ext_iff->dO,filter_subset->aJ,insert_subset->iH,inter_subset_left->aN,inter_subset_right->cO,mem_biUnion->bN,mem_filter->ac,mem_image->bG,mem_image_of_mem->hS,mem_insert->gM,mem_powerset->gw,mem_powersetCard->ah,mem_product->gJ,mem_range->ky,mem_sdiff->ag,mem_singleton->eg,mem_singleton_self->jy,mem_union->bF,mem_univ->hR,not_nonempty_iff_eq_empty->gT,sdiff_subset->aO,sdiff_subset_sdiff->dk,sdiff_union_of_subset->jL,single_le_sum->gD,singleton_subset_iff->dJ,subset_biUnion_of_mem->gQ,subset_union_left->fK,subset_union_right->gP,subset_univ->bT,sum_add_distrib->aH,sum_boole->jM,sum_comm->fE,sum_congr->aX,sum_div->lS,sum_fiberwise_of_maps_to->hH,sum_filter->bv,sum_le_sum->aE,sum_le_sum_of_subset_of_nonneg->ao,sum_sub_distrib->bC,union_subset->mN
open Fintype renaming card->iE,card_fin->kW
open Nat renaming add_sub_cancel->kA,add_sub_of_le->kN,card_Icc->lq,cast_add->dI,cast_choose_two->cG,cast_le->aB,cast_mul->ku,cast_one->kj,cast_pos->eJ,cast_sub->gX,cast_succ->nB,cast_sum->fu,choose_le_pow->fd,choose_pos->fF,choose_succ_right_eq->fX,le_succ->mQ,mul_le_mul->ig,mul_le_mul_left->eI,mul_le_mul_right->lM,one_le_cast->mR,sub_le->cJ,zero_le->lK
open Filter Classical
open Real renaming exp_add->lB,exp_neg->nh,exp_pos->iB,log_div->ko,log_exp->nj,log_le_log->gL,log_le_log_iff->fD,log_le_sub_one_of_pos->cX,log_mul->fj,log_nonneg->lA,log_pow->hL,log_rpow->eX,log_two_gt_d9->gG,log_two_lt_d9->hI,rpow_add->hN,rpow_natCast->fH,rpow_pos_of_pos->jX
open Set renaming MapsTo->lX
open P1156NamesLocation (hO bW bI kL bA aZ ej bJ dC gy gN jC aM jI mM gC eV aT cY hJ gZ bk eT dZ ak mX mB ei aD eZ bV fW iL jO jE iK bH eD nI jF eL)
noncomputable section
variable {n:ℕ}
open Finset
open OMA.S_erdos_1156 renaming Graph->T9,Block->U0,Fam->U2,family->U3,RangeOK->U4,tiny->U5,powN->U6,pairs->U7,inside->U8,unionV->U9,leftV->V0,castNN->V2,proper->V3,indep->V4,fibers->V5,pwr->V6
section
open Real
variable {M K J b k l:ℕ} {x:ℝ}
section
open Real
variable {k b:ℕ} {x:ℝ}
def cell (f:Fin n->Fin k) (i:Fin k):=univ.filter fun v=>f v=i
def partsOf (f:Fin n->Fin k):=univ.image (cell f)
lemma optColor (G:T9 n):G.Colorable (chi G):=by
 have a:G.Colorable n:=⟨SimpleGraph.Coloring.mk id (λ e=>e.ne)⟩
 exact SimpleGraph.colorable_chromaticNumber a
lemma chiPos (G:T9 n)(hn:0 < n):0 < chi G:=by
 obtain⟨f⟩:=optColor G
 have t:=(f ⟨0,hn⟩).isLt
 omega
lemma onto {G:T9 n}(e:chi G=k)(f:G.Coloring (Fin k))(i:Fin k) :
   ∃ v,f v=i:=by
 let R:=univ.image (λ v=>f v)
 have d:k<=R.card:=by
   let c:=λ v=>(⟨f v,hS (λ u=>f u) (hR v)⟩:R)
   have a:G.Colorable R.card:=by
     refine⟨SimpleGraph.Coloring.mk (λ v=>R.equivFin (c v)) ?_⟩
     intro v w h eq
     exact f.valid h (congrArg Subtype.val (R.equivFin.injective eq))
   exact e.symm.le.trans (ENat.toNat_le_of_le_natCast a.chromaticNumber_le)
 have g:R=univ:=aL (bT _) (by rwa[bB])
 obtain⟨v,_,d'⟩:=Q0 (show i∈R by rw[g];exact hR _)
 exact⟨v,d'⟩
lemma manyColors (G:T9 n)(e:chi G=k) :
   k.factorial<=(univ.filter λ f:Fin n->Fin k=>V3 G (partsOf f)).card:=by
 obtain⟨f⟩:=(show G.Colorable k by rw[<-e];exact optColor G)
 rw[show k.factorial=(univ:Finset (Equiv.Perm (Fin k))).card by simp[Fintype.card_perm]]
 refine lI (λ σ v=>σ (f v)) ?_ ?_
 · intro σ _
   refine O7 ⟨hR _,?_⟩
   intro U hu v hv w hw h
   obtain⟨i,_,rfl⟩:=Q0 hu
   exact f.valid h (σ.injective ((O6 hv).2.trans (O6 hw).2.symm))
 intro σ _ τ _ eq
 apply Equiv.ext
 intro i
 obtain⟨v,rfl⟩:=onto e f i
 exact congrFun eq v
lemma edgesOf (f:Fin n->Fin k)(hk:0 < (k:Real)) :
   n*((n:Real)/k-1)/2<=((U8 (partsOf f)).card:Real):=by
 let r:=λ i=>((cell f i).card:Real)
 have q:∑ i,r i=(n:Real):=by
   unfold r cell
   have p:lX f (↑(univ:Finset (Fin n))) (↑(univ:Finset (Fin k))):=
     λ _ _=>hR _
   rw[<-fu,<-card_eq_sum_card_fiberwise p,bB]
 have e:U8 (partsOf f)=univ.biUnion (λ i=>U7 (cell f i)):=by
   ext D
   simp[U8,partsOf]
 have u:((univ:Finset (Fin k)):Set (Fin k)).PairwiseDisjoint (λ i=>U7 (cell f i)):=by
   intro i _ j _ ij
   apply Q7
   intro D hi hj
   obtain⟨s,d'⟩:=O8 hi
   obtain⟨v,hv⟩:=P8 (show 0 < D.card by omega)
   exact ij ((O6 (s hv)).2.symm.trans
     (O6 ((O8 hj).1 hv)).2)
 rw[e,iC u,fu]
 have t:∑ i,((U7 (cell f i)).card:Real)=((∑ i,r i^2)-n)/2:=by
   rw[<-q,<-bC,lS]
   refine aX rfl λ i _=>?_
   unfold r U7
   rw[aP,cG]
   ring
 rw[t]
 have s:=sum_mul_sq_le_sq_mul_sq univ (λ _=>(1:Real)) r
 simp only[one_mul,q,one_pow,sum_const,aD,bB,mul_one] at s
 apply cancelL _ hk
 field_simp
 linarith only[s]
lemma colorUpper (n k:Nat)(hk:0 < (k:Real)) :
   pr n (λ G=>chi G=k)<=exp (n*log k-log (k.factorial:Real)-n*((n:Real)/k-1)/2*log 2):=by
 let s:=λ G:T9 n=>((univ.filter λ f:Fin n->Fin k=>V3 G (partsOf f)).card:Real)
 have u:num univ (λ G:T9 n=>chi G=k)*k.factorial<=∑ G,s G:=by
   rw[L7,sum_mul]
   apply aE
   intro G _
   split
   · next e=>rw[one_mul];exact P3 (manyColors G e)
   rw[eL];exact V2 _
 have eq:∑ G,s G =
     ∑ f:Fin n->Fin k,(((allG n).filter λ G=>V3 G (partsOf f)).card:Real):=by
   unfold s allG
   simp_rw[<-jM]
   rw[fE]
 rw[eq] at u
 let v:=(n:Real)*((n:Real)/k-1)/2*log 2
 have t:num univ (λ G:T9 n=>chi G=k)*k.factorial <=
     ∑ _f:Fin n->Fin k,iE (T9 n)*exp (-v):=by
   refine u.trans (aE λ f _=>?_)
   rw[countExp]
   refine mulL (exp_le_exp.mpr ?_) (V2 _)
   unfold v
   linarith only[mulR (edgesOf f hk) (lA (by norm_num:(1:Real)<=2))]
 rw[sum_const,aD,card_univ,Fintype.card_fun,kW,kW,
   Nat.cast_pow] at t
 have p:0 < (k.factorial:Real):=P7 (Nat.factorial_pos _)
 change num univ (λ G:T9 n=>chi G=k)/_<=exp (_-v)
 rw[sub_eq_add_neg _ v,lB,exp_sub,exp_log p,exp_nat_mul,exp_log hk]
 apply(bW (by positivity:(0:Real)< iE (T9 n))).mpr
 field_simp
 linarith only[t]
lemma winScale (h:U4 n b x) :
   let r:=sqrt (L n)
   10^8<=r∧r^2=L n∧log (L n)<=r/10000 ∧
   L n<=g n∧g n+4<=2*L n∧2*L n<=g n+r/1000 ∧
   log n-log (2*L n)=g n*log 2/2∧1000*L n^3<=(n:Real):=by
 intro r
 have l:=(largeScale h.big).1
 have e:=(largeScale h.big).2.2.2.2
 have p:0 < L n:=by linarith
 have s:r^2=L n:=sq_sqrt p.le
 have a:10^8<=r:=by nlinarith only[l,s,show 0<=r from sqrt_nonneg _]
 have z:log (L n)<=r/10000:=by
   have t:=log_le_self (show 0<=r/10^6 by linarith)
   rw[ko (by linarith) (by norm_num),hL] at t
   rw[<-s,hL]
   push_cast at t ⊢
   linarith only[a,t,log_le_self (by norm_num:(0:Real)<=10)]
 have q:=gG
 have u:=hI
 have lp:=lA (show 1<=L n by linarith)
 have m:0<=log (L n)/log 2:=div_nonneg lp (by linarith)
 have v:log (L n)/log 2<=r/5000:=(bW (by linarith)).mpr (by nlinarith)
 have d':1<=log (L n):=by
   rw[<-exp_le_exp,exp_log p]
   linarith only[l,exp_one_lt_d9]
 have x':1<=log (L n)/log 2:=(dC (by linarith)).mpr (by linarith)
 unfold g
 rw[hJ (2:Real) (log (L n))]
 refine⟨a,s,z,by nlinarith only[a,s,v],by linarith,by linarith,?_,?_⟩
 · rw[fj (by norm_num) p.ne',nI,nI,aT (2:Real) (_/_),
     bI _ (show log 2≠0 by linarith)]
   linarith
 have t:=h.small.2.2.2
 have d':=powL p.le h.small.1 3
 have f:U5 n^1000=n:=by rw[tiny_pow];unfold U6;norm_num
 conv_rhs=>rw[<-f]
 refine aM ?_ (powR (by linarith:1<=U5 n) (show 4<=1000 by decide))
 rw[pow_succ' (U5 n) 3]
 exact bk (by linarith) d' (by positivity) (by linarith)
def Early (n k:ℕ):=0 < k∧g n+1/sqrt (L n) < (n:ℝ)/k
lemma earlyCost (h:U4 n b x)(y:Early n k) :
   pr n (λ G=>chi G=k)<=1/(n:Real)^2:=by
 obtain⟨rr,s,_,g₁,_,g₃,e,f⟩:=winScale h
 let r:=sqrt (L n)
 have rp:0 < r:=by unfold r;linarith
 have np:0 < (n:Real):=by linarith only[(nuSize h).1]
 have kp:=(P7 y.1:(0:Real)<k)
 let a:=(n:Real)/k
 have l:=(largeScale h.big).1
 have z:g n+1/r < a:=y.2
 have m:L n<=a:=by linarith only[g₁,z,one_div_pos.mpr rp]
 have ap:0 < a:=by linarith
 have lp:0 < L n:=by linarith
 have p:=cX (show 0 < 2*L n/a by positivity)
 rw[ko (by linarith) ap.ne'] at p
 have q:r*(log (2*L n)-log a)<=1/1000:=by
   refine(mulL p rp.le).trans ?_
   rw[mB,<-hJ,sub_le_iff_le_add]
   apply(bW ap).mpr
   unfold r at *
   linarith only[s,m,mulL
     (show 2*L n<=a+sqrt (L n)/1000 by linarith only[g₃,z,one_div_pos.mpr rp]) rp.le]
 have c:r*(log k-a*log 2/2)<=-1/4:=by
   have t:=(div_lt_iff₀ rp).mp (show 1/r < a-g n by linarith)
   have d:log a=log n-log k:=ko np.ne' kp.ne'
   linarith only[q,congrArg (λ u=>r*u) d,congrArg (λ u=>r*u) e,
     mulR t.le (show 0<=log 2 by linarith only[gG]),
     gG]
 have z₁:100*r<=a:=by unfold r;nlinarith only[rr,s,m]
 have k₁:100*r*k<=n:=(dC kp).mp z₁
 have k₂:2*(k:Real)<=n:=(dC kp).mp (by linarith:(2:Real)<=(n:Real)/k)
 have dn:100*r*log n<=n:=by
   have rl:r<=L n:=by unfold r;nlinarith only[s,rr]
   have kl:log n<=L n:=by nlinarith only[e,s,rr,hI,lp,(largeScale h.big).2.2.2.2]
   have g':=bk rl kl (show 0<=log n by linarith[h.big]) lp.le
   linarith only[g',f,powR (show 1<=L n by linarith) (by decide:2<=3),
     bH (L n)]
 refine(colorUpper n k kp).trans ?_
 rw[eZ,<-exp_log (jE np 2),<-nh,exp_le_exp,hL]
 push_cast
 apply cancelL _ rp
 have t:a*k=(n:Real):=bI _ kp.ne'
 change r*((n:Real)*log k-log (k.factorial:Real)-n*(a-1)/2*log 2)<=_
 linarith only[mulL (facLog y.1).1 rp.le,dn,k₁,k₂,
   mulL c (show 0<=(n:Real)-k by linarith),congrArg (λ u=>r*u*log 2) t,
   V2 (α:=Real) k]
lemma coverPr {α:Type}(t:Finset α)(P:T9 n->Prop)(f:α->T9 n->Prop)
   (h:∀ G,P G->∃ i∈t,f i G) :
   pr n P<=∑ i∈t,pr n (f i):=by
 have s:univ.filter P⊆t.biUnion λ i=>univ.filter (f i):=by
   intro G hg
   obtain⟨i,hi,e⟩:=h G (O6 hg).2
   exact Q9 ⟨i,hi,O7 ⟨hR _,e⟩⟩
 unfold pr
 rw[<-lS,<-fu]
 exact div_le_div_of_nonneg_right (P3 ((aC s).trans ek))
   (by positivity)
lemma earlyPr (h:U4 n b x):pr n (λ G=>Early n (chi G))<=1/100:=by
 let t:=(range n).filter (Early n)
 refine aM (coverPr t _ (λ k G=>chi G=k) ?_) ?_
 · intro G a
   have p:0 < (chi G:Real):=P7 a.1
   have l:(chi G:Real) < n:=by
     have u:=(winScale h).2.2.2.1
     have d':=(largeScale h.big).1
     have z:1 < (n:Real)/chi G:=by linarith[a.2,show 0<=1/sqrt (L n) by positivity]
     simpa using (lt_div_iff₀ p).mp z
   exact⟨chi G,O7 ⟨S4 (Nat.cast_lt.mp l),a⟩,rfl⟩
 refine aM (b:=∑ _∈t,1/(n:Real)^2) (aE λ i hi=>
   earlyCost h (O6 hi).2) ?_
 rw[sum_const,aD]
 have a:(t.card:Real)<=n:=P3 ((aC (aJ _ _)).trans_eq
   (card_range n))
 have y:100<=(n:Real):=by linarith only[h.big,(largeScale h.big).2.2.2.1]
 have np:0 < (n:Real):=by linarith
 field_simp
 nlinarith only[a,y]
lemma upperK (h:U4 n b x) :
   ∃ k,Win n k∧(n:Real)/k<=g n-1/(2*sqrt (L n)):=by
 let r:=sqrt (L n)
 let a:=g n-1/(2*r)
 let k:=⌈(n:Real)/a⌉₊
 obtain⟨l,y,_,u,d',_,_,s⟩:=winScale h
 have rl:10^8<=r:=l
 have w:=(largeScale h.big).1
 have np:0 < (n:Real):=by linarith only[(nuSize h).1]
 have rp:0 < r:=by linarith
 have p:0 < 1/(2*r):=by positivity
 have e:1/r=2*(1/(2*r)):=by ring
 have v:=bV (show(0:Real)<10^8 by norm_num) rl
 have t:2<=g n-1/r:=by linarith
 have ap:0 < a:=by unfold a;linarith
 have au:a<=2*L n:=by unfold a;linarith
 have lo:(n:Real)<=(k:Real)*a:=(bW ap).mp (Nat.le_ceil _)
 have hi:(k:Real)*a < n+a:=by
   have z:=mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (kL np ap).le) ap
   rwa[add_mul,bI _ ap.ne',one_mul] at z
 have ls:2*r*a^2<=n:=by
   have lr:r<=L n:=by unfold r;nlinarith only[l,y]
   have q:=bk lr (powL ap.le au 2) (bH a) (by linarith)
   linarith only[q,s,show 0<=L n^3 by positivity]
 have z:a<=(k:Real)*(1/(2*r)):=by
   rw[<-hJ,mul_one,dC (by positivity)]
   apply cancelR _ ap
   linarith only[ls,lo]
 have kk:(2:Real)<=k:=by
   have al:1<=a:=by unfold a;linarith
   linarith only[z,al,mulL (show 1/(2*r)<=1/2 by linarith) (V2 k)]
 have kp:0 < (k:Real):=by linarith
 have m:g n-1/r<=(n:Real)/k:=by
   apply(dC kp).mpr
   unfold a at hi z
   linarith only[hi,z,congrArg (λ t=>(k:Real)*t) e]
 have a':(n:Real)/k<=a:=(bW kp).mpr (by linarith)
 have kn:(k:Real)<=n:=by linarith only[(dC kp).mp (show 1<=(n:Real)/k by linarith)]
 refine⟨k,⟨by exact_mod_cast kk,by exact_mod_cast kn,abs_le.mpr ?_⟩,a'⟩
 change -(1/r)<=(n:Real)/k-g n∧(n:Real)/k-g n<=1/r
 unfold a at a'
 constructor <;> linarith
lemma baseS {c:Nat}(s:Stats n n k c)(kn:k<=n) :
   let a:=(n:Real)/k
   k*((a-1)*(log n-log c-a*log 2/2)-23*log c)<=S n k c:=by
 intro a
 let z:=zeta n k c
 have kp:=s.kp
 have cp:1<=c:=by exact_mod_cast (show(1:Real)<=c by linarith[s.big])
 have lo:(c:Real)-3<=a:=s.low
 have hi:a<=(c:Real)-1:=s.high
 obtain⟨hz,y⟩:=saddleExists s.big s.low s.high
 have zl:c*log 2-6*log c<=log z:=(zLower s.big hz (lo.trans_eq y.symm)).1
 have q:=log_nonpos (probPos cp hz c).le (probMax hz (mem_Icc.mpr ⟨cp,le_rfl⟩))
 rw[logDist cp hz,d,cG] at q
 change (c:Real)*log z-_-_-log (Hpoly c z)<=0 at q
 have f:=(facLog cp).2
 have lc:=logc s.big
 have m:(a-1)*(log n-log c-a*log 2/2)-23*log c <=
     a*log n-a-log k+1+log (Hpoly c z)-a*log z:=by
   have cl:0<=(c:Real)-a:=by linarith
   have d':=mulL zl cl
   have t:=mulR (show(c:Real)-a<=3 by linarith) (show 0<=log c by linarith)
   have w:=ak (bH ((c:Real)-a)) (show 0<=log 2 by linarith only[gG])
   linarith only[q,f,d',t,w,cl,ak cl
     (show 0<=log 2 by linarith only[gG]),gL kp (P3 kn)]
 have e:(k:Real)*a=n:=gZ _ kp.ne'
 change _<=n*log n-n-k*log k+k+k*log (Hpoly c z)-n*log z
 refine(mulL m kp.le).trans ?_
 simp only[eV,mB,<-aT,e,mul_one]
 exact le_rfl
lemma upperS (h:U4 n b x)(w:Win n k)
   (q:(n:Real)/k<=g n-1/(2*sqrt (L n))) :
   k<=S n k (b-1)∧0<=Dscore n n k (b-1):=by
 have a':AtWindow n k:=⟨k,le_rfl,by omega,w⟩
 have ps:Params n n k (b-1):=by
   simpa using dropParams (M:=n) (j:=0) h a' (by simp) (by simp;positivity)
     (by simp)
 let c:=b-1
 have st:Stats n n k c:=stats h.big ps
 let a:=(n:Real)/k
 let r:=sqrt (L n)
 have hi:a<=(c:Real)-1:=st.high
 have lo:(c:Real)-3<=a:=st.low
 obtain⟨l,s,y,_,d',_,e,_⟩:=winScale h
 have rl:10^8<=r:=l
 have cp:0 < (c:Real):=by linarith only[st.big]
 have p:0 < L n:=by linarith only[st.far]
 have bc:(c:Real)<=2*L n:=by
   have hb:1<=b:=aM (by decide:1<=2) (nuSize h).2.1
   rw[show(c:Real)=(b:Real)-1 by unfold c;rw[gX hb,kj]]
   linarith only[d',h.gap.2]
 have le:=gL cp bc
 have cl:log c<=r/1000:=by
   rw[fj (by norm_num) p.ne'] at le
   unfold r
   linarith only[le,y,l,hI]
 have ap:L n/2<=a-1:=by linarith only[lo,st.large,st.far]
 have d₁:1/10<=r*(log n-log c-a*log 2/2):=by
   have rp:0 < r:=by linarith
   have t:=(bW (by positivity:0 < 2*r)).mp (show 1/(2*r)<=g n-a by
     unfold a r;linarith only[q])
   have z:=mulR t (show 0<=log 2 by linarith only[gG])
   linarith only[z,mulL le rp.le,congrArg (λ u=>r*u) e,gG]
 have m:1<=(a-1)*(log n-log c-a*log 2/2)-23*log c:=by
   have t:=bk ap d₁ (by norm_num) (by linarith)
   apply cancelL _ (by linarith:0 < r)
   have y:r^2=L n:=s
   nlinarith only[t,y,rl,mulL cl (by linarith:0<=r)]
 have g:(k:Real)<=S n k c:=by
   simpa only[mul_one] using (mulL m st.kp.le).trans (baseS st w.2.1)
 refine⟨g,sub_nonneg.mpr (aM ?_ g)⟩
 have m₁:=(nuSize h).2.2.2.2.2.2
 have tn:=h.small.2.2.2
 have u:2*U5 n^2<=nu n b:=by
   refine aM (b:=U5 n^3) ?_ ?_
   · nlinarith only[mulR (show 2<=U5 n by linarith) (bH (U5 n))]
   rw[tiny_pow,h.mean]
   exact expInc (by linarith only[(nuSize h).1]) (by push_cast;linarith only[h.lo])
 have v:(n:Real)<=nu n c:=by
   have pt:0 < U5 n:=by linarith
   apply cancelL _ (by positivity:0 < 2*U5 n^2)
   unfold c
   linarith only[m₁,mulR u (V2 n)]
 have pos:0 < nu n c:=st.mp.trans_le v
 have co:1<=c:=by exact_mod_cast (show(1:Real)<=c by linarith only[st.big])
 have hz:=(saddleExists st.big st.low st.high).1
 have a:topCount n k c<=k:=eT st.kp.le (probMax hz (mem_Icc.mpr ⟨co,le_rfl⟩))
 have b':=powL (show 0<=topCount n k c from ak st.kp.le (probPos co hz _).le) a 2
 apply(bW (by positivity:0 < 2*nu n c)).mpr
 linarith only[b',mulL
   ((P3 w.2.1).trans v) st.kp.le,bH (k:Real)]
lemma scoreTop (h:U4 n b x)(w:Win n k)
   (q:(n:Real)/k<=g n-1/(2*sqrt (L n))) (H:U2 n):0<=score b x k H:=by
 obtain⟨a,z⟩:=upperS h w q
 unfold score
 split
 · have u:0∈maxSet H:=by
     refine O7 ⟨S4 (by omega),∅,?_⟩
     simp[matchings,disj]
   refine aM ?_ (valUpper (H:=H) (J:=H) (i:=0) u le_rfl b k)
   simp only[ei,Nat.sub_zero]
   exact add_nonneg z (lA (mR.mpr (P9 (O6 u).2)))
 apply lA
 have u:∅∈packs b H (frac (x-1)):=by
   refine O7 ⟨R9 (empty_subset _),by simp[disj],?_⟩
   have l:0<=frac (x-1):=by unfold frac;positivity
   simpa[U9] using ak l (V2 n)
 refine aM ?_ (gD (f:=λ P=>exp (logWt b k P)) (λ _ _=>(iB _).le) u)
 apply one_le_exp_iff.mpr
 simpa[logWt,V0,U9] using (V2 (α:=Real) k).trans a
def Low:=Reg fun n b x=>
 pr n (fun G=>Win n (chi G)∧score b x (chi G) (family b G) < -threshold n x)<=1/25
lemma clipped:Low->Clipped:=by
 intro a
 filter_upwards[a] with n t
 intro b x h
 obtain⟨k,w,q⟩:=upperK h
 refine⟨k,aM (prMono ?_) ((unionPr _ _).trans ((add_le_add (earlyPr h) (t b x h)).trans
   (by norm_num)))⟩
 intro G m
 by_cases e:Early n (chi G)
 · exact Or.inl e
 right
 unfold Noise at m
 have np:(0:Real) < n:=by linarith only[(nuSize h).1]
 have p:=chiPos G (P6 np)
 rcases jC (chi G) k with u|u
 · rw[min_eq_left u] at m
   have cp:=(P7 p:(0:Real)<chi G)
   have v:(n:Real)/chi G<=g n+1/sqrt (L n):=le_of_not_gt λ v=>e ⟨p,v⟩
   have r:2<=chi G:=by
     by_contra! z
     rw[show chi G=1 by omega,kj,div_one] at v
     obtain⟨l,_,_,_,d',_,_,_⟩:=winScale h
     linarith only[v,d',bV (by norm_num:(0:Real)<10^8) l,
       (largeScale h.big).2.1,(largeScale h.big).2.2.2.1,h.big]
   have f:Win n (chi G):=by
     refine⟨r,u.trans w.2.1,abs_le.mpr ⟨?_,by linarith⟩⟩
     linarith only[(abs_le.mp w.2.2).1,div_le_div_of_nonneg_left np.le cp (P3 u)]
   exact⟨f,m.resolve_left (not_not.mpr f)⟩
 rw[mM u] at m
 have v:=scoreTop h w q (U3 b G)
 have g:0<=threshold n x:=by unfold threshold thinT bigT U6;split <;> positivity
 exact False.elim ((m.resolve_left (not_not.mpr w)).not_ge (by linarith))
lemma nextNu (h:U4 n b x){i:Nat}(a:b<=i){y:Real}(z:nu n i<=U6 n y) :
   nu n (i+1)<=U6 n (y-998/1000):=by
 have e:nu n (i+1)*((i:Real)+1)*V6 i=nu n i*((n-i:Nat):Real):=by
   have t:=congrArg (Nat.cast:Nat->Real) (fX n i)
   rw[ku,ku,nB] at t
   have d':-d (i+1)+(i:Real)=-d i:=by
     unfold d
     rw[cG,cG,nB]
     ring
   unfold nu V6
   rw[<-fH,show ∀ a b c e:Real,a*b*c*e=a*c*(b*e) by intros;ring,
     <-hN (by norm_num:(0:Real)<2),d',t]
   ring
 have p:0 < (n:Real):=by linarith only[(nuSize h).1]
 have q:nu n (i+1)*V6 i<=U6 n y*n:=by
   refine aM ?_ (bk z (P3 (cJ n i))
     (V2 _) (by unfold U6;positivity))
   linarith only[e,ak (show 0<=nu n (i+1)*V6 i by unfold nu V6;positivity)
     (V2 (α:=Real) i)]
 have v:(n:Real)^2<=U5 n^2*V6 i:=by
   have g:=(nuSize h).2.2.2.2.2.1
   have l:1<=b:=aM (by decide:1<=2) (nuSize h).2.1
   have u:V6 b=2*V6 (b-1):=by
     unfold V6
     rw[<-pow_succ',Nat.sub_add_cancel l]
   refine aM ?_ (mulL
     (show V6 b<=V6 i by exact powR (by norm_num) a) (bH (U5 n)))
   rw[u]
   linarith only[g]
 apply cancelR _ (jE p 2)
 refine(mulL v (by unfold nu;positivity:0<=nu n (i+1))).trans ?_
 rw[dZ]
 refine(mulL q (bH (U5 n))).trans ?_
 rw[tiny_pow]
 unfold U6
 rw[<-rpow_add_one p.ne',<-hN p,<-fH,<-hN p]
 push_cast
 exact gN (by ring_nf)
lemma sizeTail {i:Nat}{s:Real}(p:0 < s)(h:1000*nu n i<=s) :
   pr n (λ G=>s<=((U3 i G).card:Real))<=1/1000:=by
 refine rare _ (λ G=>((U3 i G).card:Real)) s p (λ _=>V2 _)
   (λ _ h=>h) ?_
 rw[meanCount]
 linarith only[mulL h (V2 (iE (T9 n)))]
def Limited (b:ℕ) (x:ℝ) (G:Graph n):=
 ((family b G).card:ℝ)<=powN n (1+(x-1)+1/10000) ∧
 ((family (b+1) G).card:ℝ)<=powN n (53/100) ∧
 family (if x<=996/1000 then b+1 else b+2) G=∅
lemma limitPr (h:U4 n b x):pr n (λ G=>¬ Limited b x G)<=3/1000:=by
 have nn:=(nuSize h).1
 have np:0 < (n:Real):=by linarith
 have b₁:=nextNu h le_rfl h.mean.le
 have b₂:=nextNu h (mQ _) b₁
 have l:1000<=U6 n (1/10000):=by
   linarith only[(bsmall h).1,h.bL.1,(largeScale h.big).1]
 have t {i:Nat} {z y:Real} (p:nu n i<=U6 n z) (a:1/10000+z<=y) :
     1000*nu n i<=U6 n y:=by
   refine(bk l p (by unfold nu;positivity) (by linarith)).trans ?_
   unfold U6
   rw[<-hN np]
   exact expInc (by linarith) a
 have m:1000*nu n (if x<=996/1000 then b+1 else b+2)<=1:=by
   rw[show(1:Real)=U6 n 0 by simp[U6]]
   split
   · exact t b₁ (by linarith)
   exact t b₂ (by linarith only[h.hi])
 have u:=sizeTail (jX np _) (t h.mean.le (by linarith:1/10000+x<=1+(x-1)+1/10000))
 have y:=sizeTail (jX np _) (t b₁ (by linarith only[h.hi] :
   1/10000+(x-998/1000)<=53/100))
 have z:=sizeTail (by norm_num) m
 refine aM (prMono ?_) ((unionPr _ _).trans ((add_le_add u
   ((unionPr _ _).trans (add_le_add y z))).trans (by norm_num)))
 intro G g
 by_contra! q
 apply g
 exact⟨q.1.le,q.2.1.le,gx.mp (by
   have a:=Nat.cast_lt (α:=Real) |>.mp (show(((U3 (if x<=996/1000 then b+1 else b+2) G).card):Real) <
     ((1:Nat):Real) by simpa using q.2.2)
   omega)⟩
lemma extraBound {G:T9 n}(h:U4 n b x)(e:Limited b x G) :
   ((available b (U3 b G)\U3 b G).card:Real)<=U6 n (53/100):=by
 refine aM (P3 (aC ?_)) e.2.1
 intro U hu
 obtain⟨a,r⟩:=P0 hu
 have z:=availProper (nuSize h).2.1
   (show G∈V5 b (U3 b G) from O7 ⟨hR _,rfl⟩)
 exact O7 ⟨hR _,(O6 ((S1 a).resolve_left r)).2.1,z U a⟩
lemma getParts (G:T9 n) :
   ∃ D:U2 n,disj D∧U9 D=univ∧D.card=chi G∧V3 G D ∧
     ∀ U∈D,1<=U.card:=by
 obtain⟨f⟩:=optColor G
 have w (i:Fin (chi G)):(cell f i).Nonempty:=by
   obtain⟨v,hv⟩:=onto rfl f i
   exact⟨v,O7 ⟨hR _,hv⟩⟩
 refine⟨partsOf f,?_,?_,?_,?_,?_⟩
 · intro U hu V hv d'
   obtain⟨i,_,rfl⟩:=Q0 hu
   obtain⟨j,_,rfl⟩:=Q0 hv
   apply Q7
   intro v a b'
   exact d' (congrArg (cell f) ((O6 a).2.symm.trans (O6 b').2))
 · ext v
   exact iff_of_true (Q9 ⟨cell f (f v),hS _ (hR _),
     O7 ⟨hR _,rfl⟩⟩) (hR _)
 · unfold partsOf
   rw[card_image_of_injective,bB]
   intro i j e
   obtain⟨v,a⟩:=w i
   have b':v∈cell f j:=e ▸ a
   exact(O6 a).2.symm.trans (O6 b').2
 · intro U hu v hv w hw h
   obtain⟨i,_,rfl⟩:=Q0 hu
   exact f.valid h ((O6 hv).2.trans (O6 hw).2.symm)
 intro U hu
 obtain⟨i,_,rfl⟩:=Q0 hu
 exact P9 (w i)
lemma availLarge {G:T9 n}(q:Limited b x G){U:U0 n}
   (u:V4 G U) (z:b<=U.card):U∈available b (U3 b G):=by
 by_cases d':U.card=b
 · exact mem_union_left _ (O7 ⟨hR _,d',u⟩)
 let r:=if x<=996/1000 then b+1 else b+2
 have h:U.card < r:=by
   by_contra! v
   obtain⟨V,t⟩:=powersetCard_nonempty.mpr v
   obtain⟨c,w⟩:=O8 t
   have a:V∈U3 r G:=O7 ⟨hR _,w,
     λ l i k j=>u l (c i) k (c j)⟩
   have e:U3 r G=∅:=q.2.2
   rw[e] at a
   exact notMem_empty _ a
 refine mem_union_right _ (O7 ⟨hR _,?_,?_⟩)
 · unfold r at h
   split at h <;> omega
 intro V t
 obtain⟨c,w⟩:=O8 t
 exact O7 ⟨hR _,w,λ l i k j=>u l (c i) k (c j)⟩
def Finish (b k:ℕ) (G:Graph n):=∃ P⊆available b (family b G),
 disj P∧P.card<=k∧∃ Q∈bins (leftV P) (k-P.card) (b-1),proper G Q
lemma finishOf {G:T9 n}(q:Limited b x G):Finish b (chi G) G:=by
 obtain⟨D,d',a,h,p,s⟩:=getParts G
 let P:=D.filter λ U=>b<=U.card
 have t:P⊆D:=aJ _ _
 have u:D\P⊆D:=aO
 have w (U) (hu:U∈D\P) (V) (hv:V∈P):Disjoint U V:=
   d' (u hu) (t hv) (λ e=>(P0 hu).2 (e.symm ▸ hv))
 refine⟨P,λ U hu=>availLarge q (p U (t hu)) (O6 hu).2,
   λ _ hu _ hv=>d' (t hu) (t hv),(aC t).trans_eq h,D\P,?_,
   λ V hv=>p V (u hv)⟩
 refine O7 ⟨hR _,λ _ hu _ hv=>d' (u hu) (u hv),?_,
   by rw[dV t,h],?_⟩
 · ext v
   simp only[U9,V0,bN,id_eq,ag,hR,jF]
   constructor
   · rintro⟨U,⟨j,r⟩,m⟩ ⟨V,z,i⟩
     exact Q6 (w U (P1 ⟨j,r⟩) V z) m i
   intro l
   obtain⟨U,g',v'⟩:=Q8 (show v∈U9 D by rw[a];exact hR _)
   exact⟨U,⟨g',λ e=>l ⟨U,e,v'⟩⟩,v'⟩
 intro V hv
 have z:¬b<=V.card:=λ e=>(P0 hv).2 (O7 ⟨u hv,e⟩)
 exact⟨s V (u hv),by omega⟩
end
def Typical (b:ℕ) (x:ℝ) (k:ℕ) (H:Fam n):Prop:=
 if x<=996/1000 then
   typical n b H
 else Good b k (x-1) H∧bitTilt b H
def Healthy (b:ℕ) (x:ℝ) (k:ℕ) (H:Fam n):=
 LocalB b (x-1) H∧HalfGood b k (x-1) H∧bitTilt b H
def DenseRegular:=Reg fun n b x=>996/1000 < x->∀ k,Base n k ->
 pr n (fun G=>Limited b x G∧¬Healthy b x k (family b G))<=9/1000
def Regular:=Reg fun n b x=>∀ k,Base n k ->
 pr n (fun G=>¬Typical b x k (family b G))<=1/80
lemma denseReg:DenseRegular->Regular:=by
 intro a
 filter_upwards[a] with n h
 intro b x p k hk
 by_cases e:x<=996/1000
 · simpa only[Typical,aZ e] using typicalPr 400 rfl p e
 refine aM (prMono ?_) ((unionPr _ _).trans ((add_le_add (limitPr p)
   (h b x p (jI e) k hk)).trans (by norm_num)))
 intro G g
 by_cases l:Limited b x G
 · right
   refine⟨l,?_⟩
   rintro⟨y,z,i⟩
   apply g
   rw[Typical,bA e]
   exact⟨⟨⟨l.1,y⟩,extraBound p l,z⟩,i⟩
 exact Or.inl l
lemma regularity:Regular->Regularity:=by
 intro a
 filter_upwards[a] with n h
 intro b x hx k hk
 refine aM (prMono ?_) ((h b x hx k hk).trans (by norm_num))
 intro G g t
 apply g
 refine⟨(nuSize hx).2.1,?_⟩
 unfold Typical at t
 split
 next l=>
   rw[aZ l] at t
   obtain⟨j,jm,z,o⟩:=bestMatching hx l hk t
   exact⟨t,j,jm,z,o,afterSparse hx l (fromBase hk) t jm⟩
 next l=>
   rw[bA l] at t
   exact⟨t.1,t.2,λ _ p=>afterDense hx (fromBase hk) t.1.2.1 rfl (O6 p).1⟩
def Tame (b:ℕ) (x:ℝ) (H:Fam n):=
 if x<=996/1000 then typical n b H else RegularB b (x-1) H∧bitTilt b H
def Scarce:=Reg fun n b x=>pr n (fun G=>
 Limited b x G∧Tame b x (family b G)∧∃ k,Win n k ∧
 score b x k (family b G) < -threshold n x∧Finish b k G)<=1/50
lemma lowOf:Regular->Scarce->Low:=by
 intro a u
 filter_upwards[a,u] with n t z
 intro b x h
 obtain⟨k,w,_⟩:=upperK h
 have kl:=w.1
 have l:Base n (k-1):=by unfold Base;rw[Nat.sub_add_cancel (by omega)];exact w
 refine aM (prMono ?_) ((unionPr _ _).trans ((add_le_add (limitPr h)
   ((unionPr _ _).trans (add_le_add (t b x h _ l) (z b x h)))).trans (by norm_num)))
 intro G y
 by_cases q:Limited b x G
 · right
   by_cases r:Typical b x (k-1) (U3 b G)
   · refine Or.inr ⟨q,?_,chi G,y.1,y.2,finishOf q⟩
     unfold Tame
     unfold Typical at r
     split
     next s=>rwa[aZ s] at r
     next s=>
       rw[bA s] at r
       exact⟨r.1.1,r.2⟩
   exact Or.inl r
 exact Or.inl q
lemma shift (hr:U4 n b x)(w:Short n k l)(j:Nat)
   (a:Params n M (k-j) (b-1)) (d':Params n M (l-j) (b-1)) :
   S M (l-j) (b-1)<=S M (k-j) (b-1)+bigT n ∧
   Dscore n M (l-j) (b-1)<=Dscore n M (k-j) (b-1)+thinT n:=by
 have:=a.2.2.1
 have u:=w.2.1
 refine scaledLip hr a d' (by omega) ?_
 rw[gX (by omega),gX (by omega)]
 linarith only[w.2.2]
lemma stable {G:T9 n}(hr:U4 n b x)(hk:Base n k)(w:Short n k l)
   (p:Typical b x k (U3 b G)) :
   score b x l (U3 b G)<=score b x k (U3 b G)+threshold n x:=by
 have u:AtWindow n l:=⟨l,le_rfl,mQ _,w.1⟩
 let H:=U3 b G
 unfold Typical at p
 unfold score threshold
 by_cases e:x<=996/1000
 · rw[aZ e] at p
   simp only[aZ e]
   have t:=p
   have hs:(maxSet H).Nonempty:=by
     refine⟨0,O7 ⟨S4 (by omega),∅,?_⟩⟩
     simp[matchings,disj]
   unfold sparseD
   rw[dif_pos hs,dif_pos hs]
   refine sup'_le hs _ (λ i hi=>?_)
   have a:=afterSparse hr e (fromBase hk) t hi
   have z:=(shift hr w i a (afterSparse hr e u t hi)).2
   exact aM (show value b l H i<=value b k H i+thinT n by
     unfold value;linarith only[z]) (add_le_add (le_sup' _ hi) le_rfl)
 rw[bA e] at p
 simp only[bA e]
 let D:=packs b H (frac (x-1))
 by_cases hd:D.Nonempty
 · have z:ZZ b l H (frac (x-1))<=ZZ b k H (frac (x-1))*exp (bigT n):=by
     unfold ZZ
     rw[sum_mul]
     apply aE
     intro P hP
     have a:=afterDense hr (fromBase hk) p.1.2.1 rfl hP
     have y:=afterDense hr u p.1.2.1 rfl hP
     rw[<-lB]
     exact exp_le_exp.mpr (shift hr w P.card a y).1
   have pos (a):0 < ZZ b a H (frac (x-1)):=sum_pos (λ _ _=>iB _) hd
   have h:=gL (pos l) z
   rw[fj (pos k).ne' (iB _).ne',nj] at h
   exact h
 have dd:=T7 hd
 change log (ZZ b l H (frac (x-1)))<=log (ZZ b k H (frac (x-1)))+bigT n
 unfold D at dd
 simp[ZZ,dd,bigT,U6,rpow_nonneg]
end
def Narrow:=Reg fun n b x=>996/1000 < x->∀ k,Base n k ->
 pr n (fun G=>Typical b x k (family b G)∧-2*bigT n<=score b x k (family b G) ∧
   score b x k (family b G) < bigT n)<=1/80
lemma jump:Regular->Narrow->Jump:=by
 intro a b'
 filter_upwards[a,b'] with n p q
 intro b x h k hk
 let A:=λ G:T9 n=>¬ Typical b x k (U3 b G)
 let B:=λ G:T9 n=>Typical b x k (U3 b G)∧-2*threshold n x<=score b x k (U3 b G) ∧
   score b x k (U3 b G) < threshold n x
 have e:pr n B<=1/80:=by
   have t:=q b x h
   by_cases u:x<=996/1000
   · simpa only[B,Middle,Typical,threshold,score,aZ u] using thinMiddle h u hk (variance h u)
   simpa only[B,threshold,bA u] using t (jI u) k hk
 have y:=unionPr A B
 refine aM (prMono ?_) (y.trans ((add_le_add (p b x h k hk) e).trans (by norm_num)))
 rintro G ⟨s,l,w,t⟩
 by_cases r:Typical b x k (U3 b G)
 · exact Or.inr ⟨r,by linarith only[stable h hk w r,t],s⟩
 exact Or.inl r
def Each (p:∀ n,ℕ->Fam n->Trial n->Prop):Prop:=
 ∀ᶠ n:ℕ in atTop,∀ b x,RangeOK n b x->∀ k H T,route n b x k H T->p n b H T
def Retention:=Each fun _ _ _ T=>(1-ε)*T.norm<=∑ i∈T.C,T.raw i
lemma retain:Admissibility->Retention:=by
 intro a
 filter_upwards[a] with n h
 intro b x hx k H T ht
 rcases ht with ⟨_,hk,hf,⟨i,j,r,p,rfl⟩|⟨i,M,K,r,p,rfl⟩⟩
 · exact thinKeep hx i hk p
 exact denseKeep p (h b x hx i k H M K r hk hf p)
def Plant:=Each fun _ b H T=>Single b H T∧Pair b H T
def Overlaps:=Each fun _ _ H T=>T.FarSum∧T.CloseSum H
theorem main_of_lemmas :
   Scarce->Narrow->DenseRegular->Admissibility->Plant->Overlaps->(∃ ω : ℕ → ℝ, Tendsto ω atTop atTop ∧ ∀ f : ℕ → ℝ, ∀ᶠ n : ℕ in atTop, probNear n (f n) (ω n) < 1/2):=by
 intro ll jj dr a₂ a₃ a₅
 have reg:=denseReg dr
 have hw:Tendsto (λ n:Nat=>(n:Real)^(1/100:Real)) atTop atTop:=
   (tendsto_rpow_atTop (by norm_num:(0:Real) < 1/100)).comp tendsto_natCast_atTop_atTop
 refine⟨width,hw.atTop_div_const (by norm_num:(0:Real) < 3),λ f=>?_⟩
 filter_upwards[splitRange,locate (clipped (lowOf reg ll)) (jump reg jj) (supply profiles_large (regularity reg)),retain a₂,a₃,a₅] with n hex loc sz pl ov
 obtain⟨b,x,h⟩:=hex
 rcases loc b x h (f n) with hq | ⟨k,hq⟩
 · linarith
 have hb:pr n (λ G=>Hot b x k (U3 b G)∧k < chi G)<=8*ε:=by
   unfold pr
   rw[<-Finset.card_univ]
   refine disintegrate Finset.univ (U3 b) _ (by norm_num[ε]) ?_
   intro H s hs
   by_cases hh:Hot b x k H
   · obtain⟨T,hT⟩:=hh
     obtain⟨v,c⟩:=routeOK hT
     obtain⟨m₁,m₂⟩:=routeMass h hT
     obtain⟨u,p⟩:=pl b x h k H T hT
     have hp:0 < T.loss:=by
       rcases hT.2.2.2 with ⟨_,j,r,_,rfl⟩|⟨_,M,K,r,_,rfl⟩ <;> exact iB _
     have cp:0<=T.cap:=by
       rcases hT.2.2.2 with ⟨_,j,r,_,rfl⟩|⟨_,M,K,r,_,rfl⟩ <;> exact(iB _).le
     have a:T.ScaleOK:=⟨m₁,hp.le,cp,m₂,sz b x h k H T hT⟩
     obtain⟨fi,fa⟩:=useForcing hs c hp u p
     obtain⟨i,j⟩:=ov b x h k H T hT
     exact trialMiss b H T hs _ (λ G hG h'=>v G hG h'.2) a fi fa i c j
   rw[mass,L7,Finset.sum_eq_zero,zero_div]
   · norm_num[ε]
   intro G hs'
   apply bA
   intro hu
   simp only[s,ac] at hs'
   apply hh
   rw[<-hs'.2]
   exact hu.1
 unfold ε at hb
 linarith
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
open P1156NamesLocation (ak aD aM aT aZ bk bA bH bI bJ bV bW bZ cr cK cY du dC dQ dX dZ ei ej es eD eK eL eO eS eT eV eZ fy fG fI fO fU fW fY gy gC gN gZ hJ hO ik ir ix iG iJ iK iL iV jq jC jD jE jF jI jO jP kF kL kP kV lC lE lG lQ mA mB mG mH mM mX nr nI)
open Finset renaming sum_const->M3,mul_sum->M4,sum_mul->M5,sum_nonneg->M6,mem_Icc->M7
open P1156NamesLocation (M9 N1 N2 N3 N4 N5 N6 N7 N8 N9 O1 O2 O3)
open OMA.S_erdos_1156 renaming castNN->O4,clean->O5
namespace OMA.S_erdos_1156
alias⟨P4,P5⟩:=aF
alias⟨Q2,Q3⟩:=aR
alias⟨Q4,Q5⟩:=aK
alias⟨R0,_⟩:=ck
alias⟨R6,R7⟩:=bx
alias⟨S5,_⟩:=cD
alias⟨T0,T5⟩:=eW
alias⟨_,T8⟩:=fJ
end OMA.S_erdos_1156
namespace OMA.S_erdos_1156.Nw
open Filter Classical Finset Real
noncomputable section
variable {n b k l M K m:Nat}{x:Real}{U:aG n}{H P:Mo n}
lemma layerCost (h:bs n b x)(hu:U.card=b)
   (a:2<=l) (y:l<b):
   (layer U b l).card*eo b l<=bE n (-4/10):=by
 have np:(0:Real)<n:=by linarith[(bw h).1]
 have bp:(0:Real)<b:=P7 (by omega)
 have cp:0<=eo b l:=by unfold eo cx;positivity
 rcases jC (2*l) b with u|u
 · refine(aW (layerLo h hu y.le) cp).trans ?_
   rw[eo,show((gU n b).card:Real)*bE n (-999/1000)^l*(cx b*2^d l) =
     nu n b*bE n (-999/1000)^l*2^d l by rw[<-μeq];ring,h.mean]
   unfold bE;apply(fD (by positivity) (by positivity)).mp
   rw[fj (by positivity) (by positivity),fj (by positivity) (by positivity),
     hL,eX np,eX np,eX np,eX (by norm_num:(0:Real)<2)]
   linarith only[h.big,leftSlope h a u,aW h.hi (by linarith[h.big]:0<=log n)]
 refine(aW (layerHi hu l) cp).trans ?_;unfold eo cx bE;apply(fD (by positivity) (by positivity)).mp
 rw[fj (by positivity) (by positivity),hL,fj bp.ne' np.ne',
   fj (by positivity) (by positivity),eX np,eX (by norm_num:(0:Real)<2),
   eX (by norm_num:(0:Real)<2),gX y.le]
 linarith only[rightSlope h u y,h.big]
lemma row (h:bs n b x)(U:aG n)(hu:U.card=b):
 (∑ V∈gU n b,eo b (V∩U).card)<=nu n b+2:=by
 let T:=gU n b;have f (V) (_:V∈T):(V∩U).card∈Icc 0 b:=
   fo.mpr ⟨lK _,(aC cO).trans_eq hu⟩
 have z:(∑ V∈T,(eo b (V∩U).card-cx b))<=
     ∑ l∈Icc 0 b,(bE n (-4/10)+if l=b then 1 else 0):=by
   rw[<-hH (g:=λ V=>(V∩U).card) f];refine aE λ l hl=>?_;rw[aX rfl (g:=λ _=>eo b l-cx b) (λ V hv=>by rw[(O6 hv).2]),
     M3,aD]
   have p:0<=bE n (-4/10):=by unfold bE;positivity
   split
   next e=>
     subst l;have m:eo b b=1:=by
       rw[eo,cx,<-hN (by norm_num:(0:Real)<2),neg_add_cancel,rpow_zero]
     have a:=layerHi hu b;rw[nG,fY] at a;refine eS p ?_;rw[m];exact(eT (O4 _) (eD _ (cE b).le)).trans a
   next e=>
     by_cases q:l<=1
     · rw[wtSmall q,O1,ei,hO];exact p
     rw[hO];have:=(fo.mp hl).2;exact(bj (eD _ (cE b).le) (O4 _)).trans (layerCost h hu (by omega) (by omega))
 unfold T at z;rw[bC,M3,aD,μeq,aH,M3,aD,
   lq,Nat.sub_zero,dI,kj,sum_ite_eq' _ b (λ _=>(1:Real)),
   aZ (fo.mpr ⟨lK _,M9⟩)] at z
 have t:((b:Real)+1)*bE n (-4/10)<=1:=by
   have y:(b:Real)+1<=aV n^2:=by nlinarith only[h.small.2.1,h.small.2.2.2]
   refine(aW y (show 0<=bE n (-4/10) by unfold bE;positivity)).trans ?_
   have nn:=(bw h).1;rw[cW];unfold bE;rw[<-hN (by linarith:(0:Real)<n)]
   exact rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
 linarith only[z,t]
lemma variance (h:bs n b x):VarOK n b:=by
 have a:=overPairs (b:=b) (λ _ _:aG n=>True) (s:=nu n b+2)
   (λ U hu=>by simpa using row h U hu)
 have e (H:Mo n):countLinks (λ _ _=>True) H=(H.card:Real)^2:=by
   simp[countLinks,num,sq]
 simp_rw[e] at a;unfold VarOK;simp only[sub_sq,aH,bC,M3,aD,kT,
   <-M5,<-M4,meanCount]
 linarith only[a]
def diff (F:Mo n->Real)(H:Mo n)(U:aG n):=F (insert U H)-F (H.erase U)
def flow (b:Nat)(F:Mo n->Real)(H:Mo n):=
 cx b*∑ U∈gU n b,diff F H U + ∑ U∈H,diff F H U
lemma Z9 (n b:Nat)(hb:2<=b)(F:Mo n->Real)(f:Monotone F)(r:Real)(fr:∀ H,F H<=r):
 (∑ G:eN n,flow b F (dW b G))<=
  4*∑ G:eN n,(((dW b G).card:Real)-nu n b)*F (dW b G):=by
 have a (U:aG n) (hu:U∈gU n b):
     (∑ G:eN n,cx b*F ((dW b G).erase U)) <=
     ∑ G:eN n with U∈dW b G,F ((dW b G).erase U):=by
   let s:=univ.filter λ G:eN n=>U∈dW b G;let w:=λ G:eN n=>r-F ((dW b G).erase U);have g:(∑ G∈s,w G)*pwr (aI U).card<=∑ G:eN n,w G:=by
     apply flipBound
     · intro G hg
       refine⟨?_,λ _ _=>hR _⟩;intro V hv;have p:=(O6 (O6 hg).2).2.2;obtain⟨u,v⟩:=O8 hv;exact O7 ⟨O9 ⟨bT _,v⟩,
         λ a ha c hc=>p a (u ha) c (u hc)⟩
     · exact λ _ _=>sub_nonneg.mpr (fr _)
     exact λ _ _ h=>iG (f (erase_subset_erase U (family_mono h b))) _
   have m:(∑ G∈s,w G)<=cx b*∑ G:eN n,w G:=by
     rw[fS (O8 hu).2,cI,eZ,jD];exact(dC (by unfold pwr;positivity)).mpr g
   unfold s w at m;rw[bC,bC,M3,aD,atU hu,M3,
     aD,kT] at m
   rw[<-M4];linarith only[m]
 have d':=aE a;rw[sumInc n b (λ U G=>F ((dW b G).erase U)),fE] at d';have up:=sizeBias n b F f r fr;let v:=λ H:Mo n=>((H.card:Real)-nu n b)*F H;have z (H:Mo n) (s:H⊆gU n b):
     flow b F H <= cx b*(∑ U∈gU n b,(F (insert U H)-F H))+
      3*(v H+(∑ U∈gU n b,cx b*F (H.erase U))-(∑ U∈H,F (H.erase U))):=by
   have y:=dT (f:=λ U=>F H-F (H.erase U)) s (by
     intro U _ u;rw[erase_eq_of_notMem u,O1])
   have i:cx b<=1/2:=by
     have t:1<=d b:=mR.mpr (fF hb);rw[cx,kz (by norm_num),<-eZ]
     exact bV (by norm_num) (by simpa using jv (by norm_num:(1:Real)<=2) t)
   have u:=aW i (M6 (s:=H) (f:=λ U=>F H-F (H.erase U)) (λ U _=>
     sub_nonneg.mpr (f (fV _ _))))
   have t:(∑ U∈H,diff F H U)=∑ U∈H,(F H-F (H.erase U)):=by
     exact aX rfl λ U hu=>by rw[diff,insert_eq_of_mem hu]
   unfold flow v;rw[t,<-μeq];simp only[diff,bC,M3,aD,<-M4] at y u ⊢;linarith only[u,bZ (λ x:Real=>cx b*x) y]
 have w:=aE (s:=univ) λ G _=>z (dW b G) (famSub b G);rw[aH,<-M4,<-M4,bC,aH] at w;rw[<-M4] at up;unfold v at w;linarith only[w,up,d']
def rate (n:Nat)(x:Real):=bE n (99/100-x)
lemma gain (h:bs n b x)
   (s:nH n M K (b-1)) (p:nH n m k (b-1))
   (e:m+b=M) (f:k+1=K):
   rate n x*exp (S M K (b-1))<=exp (S m k (b-1)):=by
 have sm:=stats h.big s;have pm:=stats h.big p;obtain⟨nn,hb,_⟩:=bw h;have co:1<=b-1:=by omega
 have v:(M:Real)=m+b:=by exact_mod_cast e.symm
 have u:(K:Real)=k+1:=by exact_mod_cast f.symm
 have kp:1<=(k:Real):=by exact_mod_cast P6 pm.kp
 have ml:(M:Real)*log M-M-(m*log m-m)<=b*log n:=by
   have a:=cX (kL sm.mp pm.mp);rw[ko sm.mp.ne' pm.mp.ne'] at a;have l:=aW a pm.mp.le;rw[nI,nI,bI _ pm.mp.ne'] at l;linarith only[l,v,bZ (λ t:Real=>t*log M) v,
     bj (gL sm.mp sm.ml) (O4 b)]
 have kl:log k+k*log k<=K*log K:=by
   rw[<-one_add_mul];exact bk (by linarith) (gL pm.kp (by linarith)) (lA kp) sm.kp.le
 have kb:(n:Real)<=2*(b*k:Real):=by
   have a:85*(n:Real)<=100*m:=by exact_mod_cast p.1
   have c:((b-1:Nat):Real)<=b:=P3 (cJ _ _);have j:=(bW pm.kp).mp (pm.high.trans (show((b-1:Nat):Real)-1<=b by linarith))
   linarith only[j,a,nn]
 have g:=gL (by linarith:(0:Real)<n) kb
 have bp:0<(b:Real):=by exact_mod_cast (by omega:0<b)
 rw[fj (by norm_num) (lQ bp pm.kp).ne',fj bp.ne' pm.kp.ne'] at g
 have hw:=saddleExists pm.big pm.low pm.high;have dual':=dual co (saddleExists sm.big sm.low sm.high) sm.kp hw.1;have w:=edgeProb pm hb;rw[logDist co hw.1] at w;rw[rate,bE,mU (by linarith:(0:Real)<n),<-lB,exp_le_exp]
 unfold S;have vu:=bZ (λ t:Real=>t*log (zeta m k (b-1))) v;have vv:=bZ (λ t:Real=>t*log (Hpoly (b-1) (zeta m k (b-1)))) u;linarith only[ml,kl,u,g,hI,(bsmall h).2,h.big,
   w,dual',vu,vv,chooseLog h]
def yz (t z:Real):=min (5*t) (max 0 (log z+3*t))
lemma zq {a z t:Real}(p:0<a)(h:a<=z):yz t a<=yz t z:=
 min_le_min M9 (max_le_max M9 (N1 (gL p h) M9))
lemma zv {a z c t u:Real}(p:0<a)(h:a<=z)(i:z<=c)
 (s:1<=t) (l:-2*t<=log z) (r:log z<t) (v:u<=z) (w:u<=c-a):
 u<=2*z*(yz t c-yz t a):=by
 have zp:=p.trans_le h;have cp:=zp.trans_le i;have b':=cX (kL p cp);rw[ko p.ne' cp.ne'] at b';have e:=aW b' cp.le;rw[nI (a/c),bI _ cp.ne'] at e;have q:u/(2*z)<=1/2:=(bW (by positivity)).mpr (by linarith)
 have d:u/(2*z)<=log c-log a:=by
   by_cases big:c<=2*z
   · rw[bW (by positivity)]
     linarith only[w,e,aW big (sub_nonneg.mpr (gL p (h.trans i)))]
   exact q.trans (eG (by linarith only[e,big,h]:1/2*c<=(log c-log a)*c) cp)
 unfold yz;rw[<-div_le_iff₀' (by positivity),le_sub_iff_add_le']
 have m:=eK (5*t) (max 0 (log a+3*t));rcases max_choice (0:Real) (log a+3*t) with y|y <;> rw[y] at m ⊢ <;>
   refine N7 ?_ (le_max_of_le_right ?_) <;>
   linarith only[m,s,l,r,d,q,gL p h,gL zp i]
lemma rA {p:Real}(b:Nat){J:Mo n}(h:H⊆J):jR b H p⊆jR b J p:=by
 intro P hp;obtain⟨a,l⟩:=O6 hp;refine O7 ⟨R9 ((R8 a).trans ?_),l⟩;intro U hu;rcases S1 hu with u|u
 · exact dG _ (h u)
 obtain⟨_,e,v⟩:=O6 u;exact cF _ (O7 ⟨hR _,e,v.trans h⟩)
lemma JO (H:Mo n)(b k:Nat)(x:Real):0<ZZ b k H (iy (x-1)):=by
 refine mh (λ _ _=>iB _) ⟨∅,O7
   ⟨R9 (kq _),by simp[ev],?_⟩⟩
 have q:0<=iy (x-1):=by unfold iy;positivity
 simpa[fz] using ak q (O4 n)
lemma zH (b k:Nat)(p:Real):Monotone (λ H:Mo n=>ZZ b k H p):=
 λ _ _ h=>ao (rA b h) λ _ _ _=>(iB _).le
def F (b k:Nat)(x:Real)(H:Mo n):=yz (bigT n) (ZZ b k H (iy (x-1)))
lemma Jy (b k:Nat)(x:Real):Monotone (F (n:=n) b k x):=
 λ _ _ h=>zq (JO _ _ _ _) (zH b k _ h)
lemma JP (hu:U.card=b){Q:Mo n}(u:U∈Q){p:Real}:
 Q∉jR b (H.erase U) p:=by
 intro h;have j:U∈nF b (H.erase U):=R8 (O6 h).1 u;simp[nF,hu] at j
def W (b k:Nat)(P:Mo n):=exp (logWt b k P)
lemma vW (h:bs n b x)(l:-2*bigT n<=log (ZZ b k H (iy (x-1))))
 (r:log (ZZ b k H (iy (x-1)))<bigT n) (hu:U.card=b)
 (D:Finset (Mo n)) (s:D⊆jR b H (iy (x-1)))
 (f:Mo n->Mo n) (i:gr f (D:Set (Mo n)))
 (a:Real) (v:a<=1)
 (m:∀ P∈D,f P∈jR b (insert U H) (iy (x-1))∧U∈f P∧a*W b k P<=W b k (f P)):
 a*(∑ P∈D,W b k P)<=2*ZZ b k H (iy (x-1))*diff (F b k x) H U:=by
 have t:1<=bigT n:=one_le_rpow (by linarith[(bw h).1]) (by norm_num)
 have q (P:Mo n):0<=W b k P:=(iB _).le;refine zv (JO _ _ _ _) (zH _ _ _ (fV U H))
   (zH _ _ _ (fC U H)) t l r ?_ ?_
 · exact(dQ (M6 (λ P _=>q P)) v).trans
     (ao s λ P _ _=>q P)
 let B:=jR b (H.erase U) (iy (x-1));let A:=jR b (insert U H) (iy (x-1));have st:B⊆A:=rA _ ((fV _ _).trans (fC _ _));have sub:D.image f⊆A\B:=by
   intro Q hQ;obtain⟨P,hP,rfl⟩:=Q0 hQ;exact P1 ⟨(m P hP).1,JP hu (m P hP).2.1⟩
 have g:=ao sub (f:=W b k) λ P _ _=>q P;rw[gV i,sum_sdiff_eq_sub st] at g;rw[M4];exact(aE λ P hp=>(m P hp).2.2).trans g
lemma w4 (P:Mo n):(cC P).card+(fz P).card=n:=by
 rw[cC,card_sdiff_add_card_eq_card (bT _),bB]
variable {G:eN n}
lemma u5 (hg:dW b G=H)
 (hp:P∈jR b H (iy (x-1))):
 (fz P).card=P.card*b+(P\H).card:=by
 obtain⟨a,d',e⟩:=O6 hp;have u:=R8 a;rw[fz,iC (show(P:Set (aG n)).PairwiseDisjoint id from d')];have z:(P\H)=P.filter (λ V=>V∉H):=by ext;simp
 have y:P.card*b=∑ _U∈P,b:=by simp
 have yy:(P\H).card=∑ V∈P,if V∉H then (1:Nat) else 0:=by
   rw[z,<-bv];simp
 rw[y,yy,<-aH];apply aX rfl;intro V hv;by_cases v:V∈H
 · rw[bA (not_not.mpr v),hO]
   rw[<-hg] at v;exact(O6 v).2.1
 rw[aZ v];exact(O6 ((S1 (u hv)).resolve_left v)).2.1
section
variable (h:bs n b x)(hh:((nF b H\H).card:Real)<=bE n (53/100))(hg:dW b G=H)
include hh
lemma zI (hp:P∈jR b H (iy (x-1))) : ((P\H).card:Real)<=aV n^530:=by
 have u:=R8 (O6 hp).1;have v:=(P3 (aC (dk u (Subset.refl H)))).trans hh;rw[cW];norm_num;exact v
set_option maxRecDepth 4096 in
def vX (H P:Mo n):=((H∩P).card:Real)<aV n^980
include h hg
set_option maxRecDepth 24576 in
lemma vY (hp:P∈jR b H (iy (x-1)))(s:vX H P):
 ((fz P).card:Real)+b<=1/20*n ∧ (fz P).card*(b:Real)<=1/2*n:=by
 have t:=h.small.2.2.2;have v:1<=aV n:=by linarith
 have y:((P\H).card:Real)<=aV n^980:=(zI hh hp).trans (fT v (by decide:530<=980))
 have a:(P.card:Real)<=2*aV n^980:=by
   unfold vX at s;rw[cU] at s;have e:=bZ (Nat.cast:Nat->Real) (bO P H);rw[dI] at e;linarith
 have u:((fz P).card:Real)<=3*aV n^981:=by
   rw[u5 hg hp,dI,ku,iK];linarith only[bk a h.small.2.1 (O4 b) (by positivity),y,bj v (iL (by linarith) 980)]
 have m:=bk u h.small.2.1 (O4 b) (by positivity)
 have r:1000*aV n^982<=n:=by
   have e:aV n^1000=n:=by rw[cW];norm_num[bE]
   refine aM ?_ ((fT v (by decide:983<=1000)).trans_eq e)
   rw[pow_succ' _ 982];exact aW t (by positivity)
 rw[iK _ 981] at r;constructor
 · linarith only[r,bj v (iL (by linarith) 981),u,(bw h).2.2.1,O4 (α:=Real) n]
 linarith only[m,r,O4 (α:=Real) n]
omit hh hg in
set_option maxRecDepth 4096 in
lemma xQ (u:U.card=b)(d':Disjoint U (fz P)):U∉P:=by
 intro g;have y:Disjoint U U:=d'.mono_right (gQ id g);simp at y;simp[y] at u;have:=(bw h).2.1;omega
set_option maxRecDepth 24576 in
lemma zJ (hk:kU n k)
 (hp:P∈jR b H (iy (x-1)))(s:vX H P)
 (u:U.card=b) (d':Disjoint U (fz P)):
 insert U P∈jR b (insert U H) (iy (x-1)) ∧ U∈insert U P ∧
 rate n x*W b k P<=W b k (insert U P):=by
 have a (V) (hv:V∈P):Disjoint U V:=
   d'.mono_right (gQ id hv)
 have q:=xQ h u d';have e:(fz (insert U P)).card=b+(fz P).card:=by
   rw[fz,biUnion_insert];exact(cQ d').trans (bZ (·+(fz P).card) u)
 have z:((fz (insert U P)).card:Real)<=1/20*n:=by
   rw[e,dI,kV];exact(vY h hh hg hp s).1
 have f:1/20<=iy (x-1):=by unfold iy;split_ifs <;> norm_num
 refine⟨O7 ⟨?_,?_,z.trans (aW f (O4 _))⟩,iZ _ _,?_⟩
 · have i:=rA b (fC U H) hp
   exact R9 (iH (dG _ (iZ _ _))
     (R8 (O6 i).1))
 · intro B hB C hC d
   rcases T6 hB with rfl|j <;> rcases T6 hC with rfl|l
   · exact False.elim (d rfl)
   · exact a _ l
   · exact(a _ j).symm
   exact(O6 hp).2.1 j l d
 have t:=afterDense h (fromBase hk) hh hg hp;have t':nH n (cC (insert U P)).card (k-(insert U P).card) (b-1):=by
   have y:(n:Real)-(cC (insert U P)).card=(fz (insert U P)).card:=
     sub_eq_of_eq_add' (by exact_mod_cast (w4 (insert U P)).symm)
   apply dropParams h (fromBase hk) <;> rw[y]
   · rw[e,u5 hg hp,dR q];push_cast
     linarith only[O4 (α:=Real) (P\H).card]
   · rw[e,u5 hg hp,dR q];push_cast
     linarith only[zI hh hp]
   linarith only[z,O4 (α:=Real) n]
 refine gain h t t' ?_ ?_
 · have:=w4 (insert U P)
   rw[e] at this;have:=w4 P;omega
 have v:=t'.2.2.1;rw[dR q] at v ⊢;omega
set_option maxRecDepth 4096 in
def G1 (H P:Mo n)(U:aG n):=vX H P ∧ Disjoint U (fz P)
set_option maxRecDepth 24576 in
set_option maxHeartbeats 6000000 in
lemma G2 (hp:P∈jR b H (iy (x-1)))(k:Nat):
 aV n^980*W b k P<=
 cx b*(rate n x*∑ U∈gU n b,if G1 H P U then W b k P else 0)+
 ∑ U∈H,if U∈P then W b k P else 0:=by
 rw[<-bv,<-bv,M3,aD,M3,aD];have i:H.filter (·∈P)=H∩P:=by ext;simp
 rw[i];have wp:0<W b k P:=iB _;have cp:=cE b;have rp:0<=rate n x:=by unfold rate bE;positivity
 by_cases z:vX H P
 · refine fG ?_ (by positivity)
   have nn:=(bw h).1;have a:=lL (R:=univ) (t:=b) (fz P) (l:=1) (by
     rw[bB];exact_mod_cast (show 1<=(n:Real) by linarith)) (show(0:Real)<=1/2 by norm_num)
     (by rw[bB,kA];exact(vY h hh hg hp z).2)
   rw[jO] at a;let T:=gU n b;have c:(T.card:Real)/2<= (T.filter (G1 H P)).card:=by
     rw[jM] at a;have w:=bZ (Nat.cast:Nat->Real)
       (jJ (s:=T) (λ U=>1<=(U∩fz P).card))
     rw[dI] at w;refine aM ?_ (P3 (aC (s:=T.filter λ U=>¬1<=(U∩fz P).card) ?_))
     · unfold T gU at w ⊢
       linarith only[a,w]
     intro U hu;obtain⟨j,q⟩:=O6 hu;exact O7 ⟨j,z,aQ.mpr (gx.mp (by omega))⟩
   have m:2*aV n^980<=((gU n b).card:Real)*cx b*rate n x:=by
     have t:=h.small.2.2.2;rw[μeq,h.mean,rate,bE,bE,<-hN (by linarith:(0:Real)<n),show x+(99/100-x)=99/100 by ring,
       show(n:Real)^(99/100:Real)=aV n^990 by rw[cW];norm_num[bE]]
     refine aM ?_ (fT (by linarith:1<=aV n) (by decide:981<=990))
     rw[pow_succ' _ 980];exact aW (by linarith) (by positivity)
   unfold T at c;linarith only[aW m wp.le,bj c (show 0<=cx b*rate n x*W b k P by positivity)]
 exact eS (by positivity) (aW (le_of_not_gt z) wp.le)
set_option maxRecDepth 24576 in
lemma rise (hx:996/1000<x)(hk:kU n k)
 (l:-2*bigT n<=log (ZZ b k H (iy (x-1))))
 (r:log (ZZ b k H (iy (x-1)))<bigT n):
 aV n^980<=2*flow b (F b k x) H:=by
 let T:=gU n b;let D:=jR b H (iy (x-1));let Z:=ZZ b k H (iy (x-1));let j:=diff (F b k x) H;have e (U:aG n) (u:U∈T):
     rate n x*(∑ P∈D,if G1 H P U then W b k P else 0)<=2*Z*j U:=by
   have v:rate n x<=1:=rpow_le_one_of_one_le_of_nonpos
     (by linarith[(bw h).1]) (by linarith)
   have a:U.card=b:=(O8 u).2;rw[<-bv];refine vW h l r a _ (aJ _ _) (insert U) ?_ _ v ?_
   · have m (P:Mo n)(hp:P∈D.filter λ P=>G1 H P U):U∉P:=
       xQ h a (O6 hp).2.2
     intro P hp Q hq eq;simpa only[erase_insert (m P hp),erase_insert (m Q hq)] using
       bZ (λ A:Mo n=>A.erase U) eq
   intro P hp;obtain⟨p,z,d'⟩:=O6 hp;exact zJ h hh hg hk p z a d'
 have d' (U:aG n) (u:U∈H):
     (∑ P∈D,if U∈P then W b k P else 0)<=2*Z*j U:=by
   rw[<-bv,<-N2 (∑ P∈D with U∈P,W b k P)]
   have a:U.card=b:=(O6 (hg.symm ▸ u:U∈dW b G)).2.1;refine vW h l r a _ (aJ _ _) id (λ _ _ _ _ y=>y) _ M9 ?_;intro P hp;obtain⟨p,z⟩:=O6 hp;exact⟨rA b (fC U H) p,z,by simp⟩
 have m:=aE (s:=D) λ P hp=>G2 h hh hg hp k;rw[<-M4,aH,<-M4,<-M4,fE (s:=D) (t:=T),
    fE (s:=D) (t:=H),M4 T] at m
 have a:=m.trans (N1 (bj (aE e) (cE b).le) (aE d'));rw[<-M4,<-M4] at a;change aV n^980*Z<=_ at a;change aV n^980<=2*(cx b*(∑ U∈T,j U)+∑ U∈H,j U);apply eG _ (show 0<Z from JO _ _ _ _);linarith only[a]
end
set_option maxRecDepth 24576 in
lemma upper (h:bs n b x)(k:Nat):
 160*(∑ G:eN n,flow b (F b k x) (dW b G))<=
 iE (eN n)*aV n^980:=by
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
 have m:=variance h;change (∑ G:eN n,(V G)^2)<=_ at m;have b':1000*aV n^1512<=aV n^545*aV n^980:=by
   rw[<-cr];refine aM ?_ (fT v (show 1513<=545+980 by decide))
   rw[pow_succ' _ 1512];exact aW t (by positivity)
 have c:=O4 (α:=Real) (iE (eN n));apply gs _ (jE p 545);unfold V at z m;linarith only[z,m,bj y c,bj s (iL p.le 545),bj b' c,
   ak c (iL p.le 1512)]
set_option maxRecDepth 24576 in
lemma result:Narrow:=by
 refine Eventually.of_forall λ n b x h hx k hk=>?_;let B:=λ G:eN n=>Typical b x k (dW b G)∧
   -2*bigT n<=score b x k (dW b G)∧score b x k (dW b G)<bigT n
 change num univ B/(iE (eN n):Real)<=1/80;have m:aV n^980*num univ B<=2*∑ G:eN n,flow b (F b k x) (dW b G):=by
   rw[L7,M4,M4];refine aE λ G _=>?_
   split
   next a=>
     rw[N5];simp only[B,Typical,score,bA (not_le.mpr hx)] at a;exact rise h a.1.1.2.1 rfl hx hk a.2.1 a.2.2
   rw[ei];have j (U:aG n):0<=diff (F b k x) (dW b G) U:=
     sub_nonneg.mpr (Jy b k x ((fV _ _).trans (fC _ _)))
   exact ak (by norm_num) (dX
     (ak (cE b).le (M6 λ U _=>j U)) (M6 λ U _=>j U))
 apply(bW (by positivity:(0:Real)< iE (eN n))).mpr
 apply gs _ (jE (by linarith only[h.small.2.2.2]:0<aV n) 980)
 linarith only[m,upper h k]
end
end OMA.S_erdos_1156.Nw
lemma OMA.S_erdos_1156.Narrow_holds : OMA.S_erdos_1156.Narrow :=
 OMA.S_erdos_1156.Nw.result
namespace OMA.S_erdos_1156
namespace AD
open Finset Real Classical
noncomputable section
open OMA.S_erdos_1156 renaming Fam->F,powN->N,pwr->D,Profile->P,free->G,pairs->J,Block->B,inside->I,partWeight->W,RegularB->RB,tiny->Y,shapes->C
open Finset renaming sum_le_card_nsmul->scn,sum_nonneg->sn,sum_const->sk,sum_mul->su,mul_sum->ms
alias⟨mf,fM⟩:=mem_filter
alias⟨md,dM⟩:=mem_sdiff
alias⟨mi,iM⟩:=mem_inter
alias⟨mc,cM⟩:=mem_powersetCard
alias⟨mb,bM⟩:=mem_biUnion
alias⟨c0,c1⟩:=card_pos
alias O:=mulL
alias L:=mulR
alias cn:=castNN
alias cii:=card_image_of_injective
abbrev X:=Fin
abbrev E:=Real
variable {n b K:Nat}{H Q:F n}{R A U V:B n}{x:E}{r:P}
lemma fp:0<=cI Q:=by unfold cI D;positivity
def ht(A:B n)(Q:F n):=∃ V∈Q,A⊆V
def nb(Q:F n)(v:X n):=fz (Q.filter λ V=>v∈V)
lemma p2:(0:E)<2:=two_pos
lemma r5:(0:E)<1.0002:=by norm_num
lemma o2:(1:E)<=2:=one_le_two
variable {v w:X n}
lemma mn:w∈nb Q v↔∃ V∈Q,v∈V∧w∈V:=by simp[nb,fz];grind
lemma sz{a:Nat}(h:∀ V∈Q,#V<=a):#(fz Q)<=#Q*a:=by simpa[fz] using (ek (s:=Q) (t:=id)).trans (aE (g:=λ _=>a) h)
lemma uq(h:ev Q)(i:U∈Q)(j:V∈Q){v}(a:v∈U)(b:v∈V):U=V:=by_contra λ d=>Q6 (h i j d) a b
lemma qb(h:ev Q)(e:∀ V∈Q,#V<=b)(v:X n):#(nb Q v)<=b:=by
 by_cases i:(nb Q v).Nonempty
 ·have⟨w,hw⟩:=i;have⟨V,j,a,_⟩:=mn.mp hw;refine aM (aC ?_) (e V j);grind[mn,uq]
 simp[T7 i]
section
variable (v w:X n)
def tr(V:B n):=V.image (Equiv.swap v w)
def sw(Q:F n):=Q.image (tr v w)
lemma tm(a:X n):a∈tr v w V↔Equiv.swap v w a∈V:=by grind[tr,Equiv.swap_apply_self]
lemma ti:Function.Involutive (tr v w):=by intro V;ext;simp[tm]
lemma tc(V:B n):#(tr v w V)=#V:=cii _ (Equiv.swap v w).injective
lemma si:Function.Involutive (sw v w):=by intro Q;simp[sw,image_image,Function.comp_def,ti v w _]
end
lemma ts1(p:Q∈C R K (b-1) r)(hv:v∈R)(hw:w∈R):sw v w Q∈C R K (b-1) r:=by
 simp only[C,kJ,ac,hR,jF] at p ⊢;obtain⟨⟨d,u,k,z⟩,f⟩:=p;refine⟨⟨?_,?_,by rw[sw,cii _ (ti v w).injective,k],?_⟩,?_⟩
 ·intro B hB C0 hC h;refine Q7 ?_;grind[sw,tm,uq]
 · ext a
   let e:Equiv.swap v w a∈R↔a∈R:=by grind
   rw[<-e,<-u];simp[sw,fz,tm]
 ·grind[sw,tc]
 intro i hi;rw[sw,filter_image,cii _ (ti v w).injective];simpa only[tc] using f i hi
lemma sc0(p:Q∈C R K (b-1) r):ev Q∧fz Q=R∧#Q=K∧∀ V∈Q,#V<=b-1:=by grind[C,kJ]
lemma sr(p:Q∈C R K (b-1) r)(h:V∈Q):V⊆R:=by rw[<-(sc0 p).2.1];exact λ _ i=>bM ⟨V,h,i⟩
lemma hm(t:ht (insert v A) Q)(_u:w∉A)(d:v∉A):ht A (sw v w Q)∧ht (insert w A) (sw v w Q):=by have⟨B,g,i⟩:=t;let z:tr v w B∈sw v w Q:=hS _ g;refine⟨⟨_,z,?_⟩,_,z,?_⟩<;>grind[tm]
def av(H Q:F n)(U:B n)(v:X n):=U∪nb Q v∪(nb Q v).biUnion (nb (I H))∪(nb (I H) v).biUnion (nb Q)
lemma ke{e:B n}(i:w∉av H Q U v)(h:V∈Q)(he:e∈J (tr v w V)∩I H):e∈J V∩I H∧v∉e:=by
 have⟨a,b⟩:=mi he;have⟨a,c⟩:=mc a;obtain⟨y,z,j,rfl⟩:=card_eq_two.mp c;let g(l t:X n)(d:l∈V)(e:t∈V):t∈nb Q l:=mn.mpr ⟨_,h,d,e⟩;let a0:z∈nb (I H) y∧y∈nb (I H) z:=by grind[mn]
 simp[av] at i;simp only[insert_subset_iff,dJ,tm] at a;grind[J]
def ie(H Q:F n):=I Q∩I H
lemma kc(i:w∉av H Q U v):ie H (sw v w Q)⊆{e∈ie H Q|v∉e}∧(nN H Q->nN H (sw v w Q)):=by
 constructor
 ·intro e he;have⟨B,g,s⟩:=mb (mi he).1;obtain⟨V,h,rfl⟩:=Q0 g;let a:=ke i h (iM ⟨s,(mi he).2⟩);grind[ie,I]
 intro p B hb;obtain⟨V,h,rfl⟩:=Q0 hb;exact(aC (λ _ he=>(ke i h he).1)).trans (p _ h)
lemma fx{e:B n}(hv:v∉e)(hw:w∉e)(m:e∈I Q):e∈I (sw v w Q):=by have⟨B0,h,a⟩:=mb m;refine bM ⟨_,hS (tr v w) h,?_⟩;grind[J,tm]
lemma ic(p:Q∈C R K (b-1) r)(h:nN H Q):#(fz (ie H Q))<=K*8:=by
 let s:ie H Q⊆Q.biUnion (λ V=>J V∩I H):=by grind[ie,I]
 let a:=((aC s).trans ek).trans (aE (g:=λ _=>4) h);simp[(sc0 p).2.2.1] at a;refine(sz (Q:=ie H Q) (a:=2) λ e he=>(mc (cR H (mi he).2)).2.le).trans ?_;omega
lemma tn(n:Nat):Y n^1000=n:=by rw[cW];unfold N;norm_num
lemma bu{α β:Type}[DecidableEq β](S:Finset α)(f:α->Finset β)(z:E)(q:∀ v∈S,(#(f v):E)<=z):(#(S.biUnion f):E)<=#S*z:=by refine(P3 ek).trans ?_;rw[fu];simpa using aE q
def ch(H Q:F n)(U R:B n)(v:X n):=R\(av H Q U v∪fz (ie H Q))
lemma sl(F' D':F n):cI (F'\D')=cI F'*D #(F'∩D')∧cI (F'∪D')*D #D'=cI F'*D #(F'∩D'):=by
 unfold cI D;constructor
 ·field_simp;rw[<-cr,bO]
 field_simp;simp only[<-cr];congr 1;linarith[cA F' D']
section
variable (b:Nat)(H Q:F n)(A:B n)
def tx:=∑ e∈I Q\I H,jQ b H e
def ri:=(ie H Q).filter λ e=>Disjoint e A
def aj:=if nN H Q then D #(ri H Q A)*exp (-tx b H Q) else 0
lemma an:0<=aj b H Q A:=by unfold aj D;split<;>positivity
lemma aw:W b H Q=if nN H Q then D #(ie H Q)*exp (-tx b H Q) else 0:=by
 unfold W;split
 ·rw[prod_ite,kB,<-my,jn];rw[eH,filter_notMem_eq_sdiff];rfl
 rfl
lemma wp:0<=W b H Q:=by rw[aw];unfold D;split<;>positivity
lemma al:aj b H Q A<=W b H Q:=by
 rw[aw,aj];split
 ·exact L (fT o2 (jG ..)) (by positivity)
 exact M9
end
lemma ar(p:Q∈C R K (b-1) r)(t:ht A Q)(H:F n):W b H Q<=16*aj b H Q A:=by
 rw[aw,aj];split
 next c=>
  have⟨V,m,s⟩:=t;let i:ie H Q\ri H Q A⊆J V∩I H:=by let d:=(sc0 p).1;grind[ie,ri,I,J,bg,uq]
  let d:=(aC i).trans (c V m);unfold ri at d;rw[dV (aJ ..)] at d;rw[<-aT];apply L _ (by positivity);refine(fT o2 (by unfold ri;omega:#(ie H Q)<=4+#(ri H Q A))).trans_eq ?_
  rw[cr];norm_num[D]
 simp
def au(U:B n)(Q:F n):=D #(J U∩I Q)
lemma ap:0<=au U Q:=by unfold au D;positivity
lemma af(i:v∉U)(j:w∉U):au U Q<=au U (sw v w Q):=by refine fT o2 (aC ?_);grind[J,fx]
def mk(b:Nat)(H:F n)(A U:B n)(Q:F n):=if ht A Q then aj b H Q A*au U Q else 0
lemma mp:0<=mk b H A U Q:=by unfold mk aj au D;split_ifs<;>positivity
def dn(R:B n):E:=(#R:E)-n/1000
lemma de(m:nH n #R K (b-1)):(n:E)<=2*dn R:=by let q:85*(n:E)<=100*#R:=mod_cast m.1;unfold dn;linarith[cn (α:=E) n]
def ra(R:B n)(b l:Nat):E:=n*(b.descFactorial l:E)/(dn R)^l
section
variable (R:B n)(K b:Nat)(r:P)(H:F n)
def ro(A U:B n):=∑ Q∈C R K (b-1) r,mk b H A U Q
def mo(U:B n):=∑ Q∈C R K (b-1) r,W b H Q*au U Q
lemma m0(U:B n):0<=mo R K b r H U:=sn λ _ _=>ak (wp ..) ap
def nz:=∑ Q∈C R K (b-1) r,W b H Q
lemma zp:0<=nz R K b r H:=sn λ _ _=>wp ..
end
def bt(U:B n)(Q:F n):=au U Q-1
lemma bp:0<=bt U Q:=sub_nonneg.mpr (fW o2)
lemma ct(ds:ev Q)(j:V∈Q)(a:U∩V=A):au U Q<=(2:E)^d #A*au (U\A) Q:=by
 let s:J U∩I Q⊆J A∪(J (U\A)∩I Q):=by subst A;grind[I,J,uq]
 let w:=fT o2 ((aC s).trans (dK ..));rw[cr,show #(J A)=A.card.choose 2 from aP ..] at w;rw[d,fH];exact w
lemma mj(p:Q∈C R K (b-1) r)(U:B n)(H:F n):W b H Q*bt U Q<=∑ l∈Icc 2 (b-1),∑ A∈U.powersetCard l,16*(2:E)^d l*mk b H A (U\A) Q:=by
 let nn(l)(A:B n):0<=16*(2:E)^d l*mk b H A (U\A) Q:=ak (by positivity) mp;by_cases z:(J U∩I Q).Nonempty
 case neg=>rw[bt,au,T7 z,dY,D,fY,O1,ei];exact sn λ _ _=>sn λ _ _=>nn ..
 have⟨e,i⟩:=z;have⟨l,q⟩:=mi i;have⟨V,h,k⟩:=mb q;let A:=U∩V;let a:2<=#A:=(mc l).2.ge.trans (aC (subset_inter (mc l).1 (mc k).1));let u:ht A Q:=⟨V,h,cO⟩;let v:#A<=b-1:=(aC cO).trans ((sc0 p).2.2.2 _ h);refine aM ?_ (gD (λ l _=>sn (λ A _=>nn l A)) (fo.mpr ⟨a,v⟩));refine aM ?_ (gD (λ A _=>nn _ A) (cM ⟨aN,rfl⟩:A∈U.powersetCard #A));rw[mk,aZ u];exact(bk (ar p u H) ((eD _ N9).trans (ct (sc0 p).1 h (U:=U) rfl))
   bp (ak (by norm_num) (an ..))).trans_eq (by unfold A;ring)
lemma sc(h:v∉V):#(jN V v)=#V:=by rw[jN,dV (by grind[J]),J,J,aP,aP,dR h];simp[fZ]
lemma sv{e:B n}(h:e∈jN V v):v∈e:=by simp[jN,J,ah,jB] at h;grind
lemma sB(Q H:F n)(U:B n){a:B n×X n}(j:a∈stars (b-1) H Q):cI (G H U∪jN a.1 a.2)*D (b-1)<=cI (G H U)*(2*au U Q):=by
 have⟨q,l,t,_⟩:=mf j;rw[<-l,<-sc t,(sl ..).2];apply O _ fp;let W:=U∩a.1;let s:G H U∩jN a.1 a.2⊆jN W a.2:=by grind[G,jN,J]
 let k:J W⊆J U∩I Q:=by grind[J,I]
 rw[au,D,D,<-pow_succ'];refine fT o2 ((aC s).trans ?_);rw[sc (by grind)];let y:=aC k;rw[J,aP] at y;let i:#W<=W.card.choose 2+1:=by cases #W<;>simp[fZ]
 omega
def ba(H U':F n)(U:B n):=if Disjoint (G H U) (I U'\I H) then 0 else cI (G H U\(I U'\I H))
def st(b:Nat)(H Q:F n)(U:B n):=∑ a∈stars (b-1) H Q with ¬Disjoint (G H U) (jN a.1 a.2),cI (G H U∪jN a.1 a.2)
lemma bb(H Q:F n)(U:B n):ba H Q U<=cI (G H U)*(2*bt U Q):=by
 let y:=fp (Q:=G H U);unfold ba;split
 ·exact ak y (ak p2.le bp)
 next h=>
  rw[(sl ..).1];apply O _ y;let s:G H U∩(I Q\I H)⊆J U∩I Q:=by grind[G]
  have⟨e,a,d⟩:=S5 h;let i:=c1 ⟨e,s (iM ⟨a,d⟩)⟩;unfold bt au D;linarith[fT o2 i,fT o2 (aC s)]
def ls(b:Nat)(H Q:F n):=∑ U∈iA b H,(ba H Q U+st b H Q U)
variable (h:bs n b x)(f:RB b (x-1) H)(m:nH n #R K (b-1))
include h
lemma np:0<(n:E):=by linarith[(bw h).1]
lemma ts:1<=Y n:=by linarith[h.small.2.2.2]
lemma tp:0<Y n:=by linarith[ts h]
lemma pm{z:E}(k:Nat)(p:z<=(k:E)/1000):N n z<=Y n^k:=by rw[cW];exact jv (by linarith[(bw h).1]) p
lemma ps(i j:Nat)(u:i+1<=j:=by decide):1e7*Y n^i<=Y n^j:=by refine aM ?_ (fT (ts h) u);rw[pow_succ'];exact L (by linarith[h.big,h.small.2.2.1]) (iL (tp h).le _)
lemma dp(m:nH n #R K (b-1)):0<dn R:=by linarith[de m,(bw h).1]
lemma dg(f:RB b (x-1) H)(v:X n):(#(nb (I H) v):E)<=Y n^512:=by
 let a:=sz (a:=2) (Q:={e∈I H|v∈e}) λ e he=>(mc (cR H (mf he).1)).2.le;refine(P3 a).trans ?_;push_cast;refine aM (L (aM (gN ?_) (f.2.1 v)) p2.le) ?_
 ·unfold num;congr 3
 let j:=pm h (z:=max 0 (x-1)+1/10000) 511 (by push_cast;cases max_choice 0 (x-1)<;>linarith[h.hi]);linarith[j,ps h 511 512,iL (tp h).le 511]
lemma kl(m:nH n #R K (b-1)):1e5*(K:E)<=#R:=by let a:=stats h.big m;exact(dC a.kp).mp (by linarith[a.far,a.large,a.low])
lemma rm(f:RB b (x-1) H)(p:Q∈C R K (b-1) r)(m:nH n #R K (b-1))(u:#U<=b)(v:X n)(B0:B n)(hb:#B0<=K*8):1.0002*dn R<=#(R\(av H Q U v∪B0)):=by
 have⟨d,_,_,z⟩:=sc0 p;let g(a):(#(nb Q a):E)<=Y n:=(P3 ((qb d z a).trans (cJ ..))).trans h.small.2.1;let j(A B0:B n):(#(A∪B0):E)<=#A+(#B0:E):=mod_cast dK A B0;let l:=kl h m;let a:85*(n:E)<=100*#R:=mod_cast m.1;let b1:(#U:E)<=Y n:=(P3 u).trans h.small.2.1;let e:=tp h;let o:=ps h 513 1000;rw[tn] at o
 let C0:=av H Q U v;let d:(#R:E)<=#(R\(C0∪B0))+(#(C0∪B0):E):=mod_cast (dK (R\(C0∪B0)) (C0∪B0)).trans' (aC (by grind));let k0:(#B0:E)<=K*8:=mod_cast hb;let g0:=j C0 B0;let i:=(bu _ _ _ (λ v _=>dg h f v)).trans (L (g v) (iL e.le 512));let k:=(bu _ _ _ (λ v _=>g v)).trans (L (dg h f v) e.le);let y:=fT (ts h) (by decide:1<=513);rw[jO] at y;rw[iK (Y n) 512] at o y;unfold C0 av at g0;let g0:=g0.trans (N1 (j _ _) M9);unfold C0 av at d;unfold dn av;linarith[(stats h.big m).ml,j U (nb Q v),j (U∪nb Q v) ((nb Q v).biUnion (nb (I H))),g v]
lemma pos(f:RB b (x-1) H)(m:nH n #R K (b-1))(r0:Rounded n #R K (b-1) r):0<∑ Q∈C R K (b-1) r,W b H Q:=by
 let g:=mult_pos #R (b-1) r;rw[<-(L40_s2 r0.1 r0.2.1).1] at g;have⟨Q,p,q⟩:=exists_min_image _ (λ Q=>#(ie H Q)) (c0 (P6 g));let c:nN H Q:=by intro V hV;by_contra! i;have⟨e,he⟩:=c0 (by omega:0<#(J V∩I H));have⟨s,j⟩:=mi he;have⟨v,hv⟩:=c0 (show 0<#e by rw[(mc s).2];decide);let z:=rm h f p m (U:=∅) (by simp) v ∅ (by simp);have⟨w,hw⟩:=c0 (P6 ((lQ r5 (dp h m)).trans_le z));rw[union_empty] at hw;have⟨hw,iw⟩:=md hw;let r:=ts1 p (sr p hV ((mc s).1 hv)) hw;let l:=(kc iw).1;let eq:=aL (l.trans (aJ ..)) (q _ r);rw[eq] at l;exact(mf (l (iM ⟨bM ⟨V,hV,s⟩,j⟩))).2 hv
 refine sum_pos' (λ Q _=>wp b H Q) ⟨Q,p,?_⟩;rw[aw,aZ c];unfold D;positivity
lemma bh:2<=(b:E):=mod_cast (bw h).2.1
lemma dd:1<=d b∧d b<=Y n^2:=by let j:=h.small.2.1;let e:=bh h;unfold d;rw[cG];constructor<;>nlinarith
lemma pe0(H:F n)(e:B n)(i:#e=2):0<=jQ b H e∧jQ b H e*(Y n)^2<=1e-5:=by
 have⟨z,r,_,_,u,_⟩:=bw h;let t:=tp h;let nd:(n:E)^2/4<=d n:=by unfold d;rw[cG];nlinarith
 let d0:0<d n:=by nlinarith
 have⟨a,k⟩:=dd h;let c:0<=bS n b:=by unfold bS nu d;positivity
 let b0:bS n b*Y n^2<=1e-6:=by
  rw[bS,du];apply(bW d0).mpr;let v:=L (bk (h.mean.le.trans (pm h 1510 (by push_cast;linarith[h.hi]))) k (by linarith) (iL t.le _)) (bH (Y n));norm_num[<-cr] at v;let o:Y n^2000=(n:E)^2:=by rw[<-tn,<-lC]
  linarith[v,nd,o,ps h 1514 2000,bH (n:E)]
 let C:={U∈eF b H|e∈G H U};let g:#C<=(n-2).choose (b-2):=by let s:=card_filter_powersetCard_subset e univ b (bT _) (i.le.trans r);rw[bB,i] at s;rw[<-s];apply aC;grind[eF,gY,G,J]
 let lt:dU b H e<=2*bS n b:=by
  let p(U)(j:U∈C):cI (G H U)<=2*(2:E)^(-d b):=by
   have⟨l,q⟩:=md (mf j).1;let y:#(J U∩I H)<=1:=by grind[iA]
   rw[G,(sl ..).1,cY,<-fS (mc (md l).1).2];exact L (by simpa[D] using fT o2 y) (cE _).le
  let y:=scn C _ _ p;rw[aD] at y;refine(y.trans (L (P3 g) (by positivity))).trans ?_
  let m:(n.choose b:E)*b.choose 2=(n.choose 2:E)*(n-2).choose (b-2):=mod_cast (hZ (n:=n) r);rw[bS,<-hJ,dC d0];unfold nu d
  linear_combination -2*(2:E)^(-(b.choose 2:E))*m
 let j:0<=dU b H e:=sn λ _ _=>fp;let g:0<=(d b-1)*bS n b:=ak (by linarith) c;let y:bS n b<=1:=by nlinarith[b0,L k c,L a c]
 unfold jQ;constructor
 ·exact dX (ak j (by nlinarith[b0,L k c,c])) (by positivity)
 let a:dU b H e*(1-(d b-1)*bS n b)+bS n b^2/2<=3*bS n b:=by linarith[lt,c,O g j,O y c]
 linarith[b0,L a (bH (Y n))]
lemma dy(H:F n)(p:sw v w Q∈C R K (b-1) r):tx b H (sw v w Q)<=tx b H Q+1e-4:=by
 let B:=sw v w Q;let F':=I B\I H;let D:=I Q\I H;let X:=nb B v∪nb B w;let s:F'\D⊆J X:=by let y:sw v w B=Q:=si ..;grind[fx,mn,I,J]
 let a:=sc0 p;let y:(#X:E)<=2*Y n:=by let g:#X<=b+b:=(dK ..).trans (kD (qb a.1 (b:=b) (by grind) v) (qb a.1 (by grind) w));let t:(#X:E)<=(b:E)+b:=mod_cast g;linarith[h.small.2.1]
 let z:(#(F'\D):E)<=(2*Y n)^2:=by refine aM ?_ (kI (cn _) y _);exact_mod_cast (aC s).trans (by rw[J,aP];exact fd ..)
 let l:(∑ e∈F'\D,jQ b H e)<=1e-4:=by apply eG _ (jE (tp h) 2);rw[su];let t:=scn (F'\D) _ _ λ e he=>(pe0 h H e (mc (s he)).2).2;rw[aD] at t;linarith[t,z,bH (Y n)]
 change (∑ e∈F',jQ b H e)<=(∑ e∈D,jQ b H e)+_;rw[<-sum_inter_add_sum_sdiff F' D];exact N1 (ao cO λ e he _=>(pe0 h H e (mc (cR Q (md he).1)).2).1) l
lemma ay(p:Q∈C R K (b-1) r)(hv:v∈R)(i:w∈ch H Q U R v):aj b H Q (insert v A)<=1.0002*aj b H (sw v w Q) A:=by
 have⟨hw,j⟩:=md i;simp at j;by_cases c:nN H Q
 case neg=>rw[aj,bA c];exact ak r5.le (an ..)
 let z:ri H Q (insert v A)⊆ri H (sw v w Q) A:=by grind[ri,ie,bg,fz,fx]
 rw[aj,aj,aZ c,aZ ((kc j.1).2 c),dZ];let y:=dy h H (ts1 p hv hw);refine bk (fT o2 (aC z)) ?_ (by positivity) (iL p2.le _);refine(exp_le_exp.mpr (show -tx b H Q<=1e-4+ -tx b H (sw v w Q) by linarith)).trans ?_
 rw[lB];apply L _ (by positivity);apply aM (exp_bound_div_one_sub_of_interval _ _)<;>norm_num
include f m in
lemma sp(a:A.Nonempty){v:X n}(i:v∉A)(j:v∉U)(u:#(A∪U)<=b)(r:P):dn R*ro R K b r H (insert v A) U<=((b-#A:Nat):E)*ro R K b r H A U:=by
 let S:=C R K (b-1) r;let g(Q:F n)(w:X n):=if ht (insert w A) Q∧w∉A then mk b H A U Q else 0;let y(Q)(w):0<=g Q w:=by unfold g;split;exact mp;exact M9
 by_cases hv:v∈R
 case neg=>
  unfold ro;rw[ms,ms];refine aE λ Q p=>?_;let z:¬ht (insert v A) Q:=by rintro⟨V,q,s⟩;exact hv (sr p q (s (iZ ..)))
  rw[mk,bA z,ei];exact ak (cn _) mp
 let l(Q)(p:Q∈S):dn R*mk b H (insert v A) U Q<=∑ w∈R,g (sw v w Q) w:=by
  have y':=sn (s:=R) λ w _=>y (sw v w Q) w;by_cases t:ht (insert v A) Q
  case neg=>simpa[mk,t] using y'
  rw[mk,aZ t];by_cases c:nN H Q
  case neg=>simpa[aj,c] using y'
  let T:=ch H Q (A∪U) R v;let d:1.0002*dn R<=(#T:E):=rm h f p m u v _ (ic p c);apply gs _ r5;rw[<-aT,ms];refine(L d (ak (an ..) ap)).trans ?_;rw[<-aD,<-sk];refine aM ?_ (ao (show T⊆R from aO) (λ w _ _=>ak r5.le (y ..)));refine aE λ w hw=>?_;let z:w∉A∧w∉U:=by grind[ch,av]
  have⟨s,q⟩:=hm t z.1 i;unfold g;rw[aZ ⟨q,z.1⟩,mk,aZ s,<-aT];exact bk (ay h p hv hw) (af j z.2) ap (ak r5.le (an ..))
 let e:=aE l;rw[<-ms,fE] at e;let o(w)(hw:w∈R):(∑ Q∈S,g (sw v w Q) w)=∑ Q∈S,g Q w:=sum_nbij' (sw v w) (sw v w) (λ _ p=>ts1 p hv hw) (λ _ p=>ts1 p hv hw) (λ _ _=>si ..) (λ _ _=>si ..) (λ _ _=>rfl);refine e.trans ?_;rw[aX rfl o,fE,ro,ms];refine aE λ Q p=>?_;unfold g;rw[<-bv,sk,aD];by_cases t:ht A Q
 case neg=>simp[mk,t]
 apply L _ mp;apply P3;have⟨x,hx⟩:=a;refine aM (aC (t:=nb Q x\A) ?_) ?_
 ·grind[ht,mn]
 rw[dV (by grind[ht,mn])];have:=qb (sc0 p).1 (sc0 p).2.2.2 x;omega
include f m in
lemma m4(a:A.Nonempty)(i:Disjoint A U)(u:#(A∪U)<=b)(r:P):ro R K b r H A U<=ra R b #A*mo R K b r H U:=by
 let d:=dp h m
 induction A using dH with
 | empty=>simp at a
 | @insert v A iv ih=>
  rw[dR iv];by_cases s:A.Nonempty
  · let uu:#(A∪U)<=b:=(aC (by grind)).trans u
    let k:=sp h f m s iv (by grind[bg]) uu r;refine gs (k.trans ?_) d;refine(O (ih s (i.mono_left (fC ..)) uu) (cn _)).trans_eq ?_;rw[ra,ra,Nat.descFactorial_succ,ku,iK];field_simp
  let e:1<=ra R b (#A+1):=by rw[T7 s];simp[ra];rw[dC d];unfold dn;nlinarith[(stats h.big m).ml,bh h,cn (α:=E) n]
  refine aM ?_ (le_mul_of_one_le_left (m0 ..) e);refine aE λ Q _=>?_;unfold mk;split
  ·exact L (al ..) ap
  exact ak (wp ..) ap
variable {l:Nat}
include m
def sp0(R:B n)(x:E):=0<=x-0.805∧3*((n:E)/dn R-1)<=x-0.805
lemma pp:(b:E)*b/dn R<=N n (-999/1000):=by apply(bW (dp h m)).mpr;let e:=boundD h (l:=1) (by have:=(bw h).2.1;omega);rw[kA] at e;linarith![e,O (de m) (rpow_nonneg (cn n) (-999/1000)),bH (b:E)]
lemma low(i:2<=l)(j:2*l<=b):(b.choose l:E)*(2:E)^d l*ra R b l*Y n^990<=1:=by
 let t:=dp h m;let z:=np h;let v:(b.descFactorial l:E)<=(b:E)^l:=mod_cast kQ b l;let w:(b.choose l:E)<=(b:E)^l:=mod_cast fd b l;let u:=tp h
 calc
  _<=(b:E)^l*(2:E)^d l*(n*(b:E)^l/dn R^l)*Y n^990:=by unfold ra;gcongr
  _=n*(2:E)^d l*((b:E)*b/dn R)^l*Y n^990:=by rw[mA,mX];ring
  _<=n*(2:E)^d l*N n (-999/1000)^l*Y n^990:=by gcongr;exact pp h m
  _<=_:=by rw[cW];unfold N;apply(fD (by positivity) one_pos).mp;simp (disch:=positivity) only[mY,fj,hL,eX];push_cast;linarith[leftSlope h i j,h.big]
set_option maxHeartbeats 600000 in
lemma cf(v:sp0 R x)(i:2<=l)(j:l<=b-1):(b.choose l:E)*(2:E)^d l*ra R b l*Y n^750<=1:=by
 let t:=dp h m;let y:=tp h;by_cases l0:2*l<=b
 ·apply aM _ (low h m i l0);unfold ra;gcongr<;>first | exact ts h | norm_num
 let i:l<b:=by omega
 let z:=np h;let q:(0:E)<b:=by linarith[bh h]
 let s:(b.choose l:E)<=(b:E)^(b-l):=mod_cast (jV i.le).ge.trans (fd ..);let k:(b.descFactorial l:E)<=b.factorial:=mod_cast (lD _ (Nat.factorial_pos (b-l))).trans_eq (jK i.le);apply eG _ (show 0<N n x by unfold N;positivity);rw[N2,<-h.mean,nu,ra];conv_rhs=>rw[<-nu,h.mean]
 calc
  _<=(b:E)^(b-l)*(2:E)^d l*(n*(b.factorial:E)/dn R^l)*Y n^750*((n:E)^b/b.factorial*(2:E)^(-d b)):=by gcongr;exact Nat.choose_le_pow_div b n
  _=(b:E)^(b-l)*(2:E)^d l*(n/dn R^l)*Y n^750*((n:E)^b*(2:E)^(-d b)):=by field_simp
  _<=_:=by rw[cW];unfold N;apply(fD (by positivity) (by positivity)).mp;simp (disch:=positivity) only[fj,ko,hL,eX,gX i.le];let a:=cX (kL z t);rw[ko z.ne' t.ne'] at a;let e:(l:E)<=3*log n:=(P3 i.le).trans (bw h).2.2.2.1;push_cast;linarith[rightSlope h (by omega) i,O a (cn l),O v.2 (cn l),L e v.1,h.big]
include f in
lemma bo(v:sp0 R x)(r:P)(u:#U<=b):2*(mo R K b r H U-nz R K b r H)*Y n^710+mo R K b r H U<=4*nz R K b r H:=by
 let S:=C R K (b-1) r;let M:=mo R K b r H;let Z:=nz R K b r H;let T:=Y n;let t:=tp h;have⟨V,hV,j⟩:=exists_max_image (univ.filter λ A:B n=>#A<=b) M ⟨U,by simp[u]⟩
 let mv:0<=M V:=m0 ..;let vv:=(mf hV).2;let d0:=dp h m;let l(i)(p:i∈Icc 2 (b-1)):(∑ A∈V.powersetCard i,16*(2:E)^d i*ro R K b r H A (V\A))*T^750<=16*M V:=by
  have⟨a,o⟩:=fo.mp p;let q(A)(s:A∈V.powersetCard i):ro R K b r H A (V\A)<=ra R b i*M V:=by have⟨w,k⟩:=mc s;let y:=m4 h f m (c0 (by omega:0<#A)) (U:=V\A) (by grind[bg]) (by rwa[union_sdiff_of_subset w]) r;rw[k] at y;exact y.trans (O (j _ (fM ⟨hR _,(aC aO).trans vv⟩)) (by unfold ra;positivity))
  let g:=scn _ _ _ (λ A s=>O (q A s) (show 0<=16*(2:E)^d i by positivity));rw[aD,aP] at g;let e:=g.trans (L (P3 (cH i vv)) (by unfold ra;positivity));refine(L e (iL t.le _)).trans ?_;let w:=L (cf h m v a o) mv;linarith[w]
 let y:(M V-Z)*T^750<=T*(16*M V):=by
  let w:=aE (s:=S) (λ Q p=>mj p V H);simp only[bt,mB,N5,bC] at w;rw[fE] at w;refine(L w (iL t.le _)).trans ?_;rw[su];refine aM (b:=∑ _∈Icc 2 (b-1),16*M V) (aE λ i hi=>?_) ?_
  ·rw[fE];simpa only[ro,<-ms] using l i hi
  rw[sk,aD];apply L _ (by positivity);exact(P3 (show #(Icc 2 (b-1))<=b by rw[lq];omega)).trans h.small.2.1
 let a:=j U (by simp[u]);let k:0<=M V-Z:=sub_nonneg.mpr (aE λ Q _=>gy (wp ..) (fW o2))
 let g:=L (ps h 711 750) k;let e:2*T^710*(M V-Z)<=M V:=by apply gs _ t;unfold T at*;linarith[y,g,ak (iL t.le 711) k]
 let b1:M V<=2*Z:=by linarith[e,L (fW (ts h) (n:=710)) k]
 change 2*(M U-Z)*T^710+M U<=4*Z;linarith[e,a,b1,L a (iL t.le 710)]
include f in
lemma ep(r:P)(un:∀ V∈H,#V=b):(∑ Q∈C R K (b-1) r,W b H Q*dS H Q)*Y n^990<=Y n^1513*(16*nz R K b r H):=by
 let S:=C R K (b-1) r;let T:=Y n;let Z:=nz R K b r H;let t:=tp h;let z:0<=Z:=zp ..;let c:(#(I H):E)<=T^1513:=by
  let a:(#H:E)<=T^1511:=f.1.trans (pm h 1511 (by push_cast;linarith[h.hi]));refine(bu H J (T^2) (λ V i=>by rw[J,aP,un V i];exact(dd h).2)).trans ?_
  rw[show 1513=1511+2 by decide,cr]
  exact L a (bH _)
 let zero:J (∅:B n)=∅:=by simp[J]
 let q(e)(he:e∈I H):(∑ Q∈S,if e∈I Q then W b H Q else 0)*T^990<=16*Z:=by
  let s:=(mc (cR H he)).2;let k:=m4 h f m (c0 (by omega:0<#e)) (U:=∅) (by simp) (by rw[union_empty,s];exact(bw h).2.1) r;rw[s,show mo R K b r H ∅=Z by simp[mo,Z,nz,au,zero,D]] at k
  let p:=aE (s:=S) (λ Q h=>show(if e∈I Q then W b H Q else 0)<=16*mk b H e ∅ Q by
   split
   next y=>
    let d:ht e Q:=by grind[ht,I,J]
    rw[mk,aZ d];simpa[au,zero,D] using ar h d H
   exact ak (by norm_num) mp)
  rw[<-ms] at p;let i:(4:E)<=b:=by linarith[h.bL.1,(dN h.big).1]
  let e1:ra R b 2*T^990<=1:=by
   have:=dp h m;refine aM ?_ (low h m (l:=2) M9 (mod_cast i));gcongr;refine le_mul_of_one_le_left (by unfold ra;positivity) ?_
   exact one_le_mul_of_one_le_of_one_le (dd h).1 (one_le_rpow o2 (cn _))
  linarith[L (p.trans (O k (by norm_num))) (iL t.le 990),L e1 z]
 let y:=aE q;rw[<-su,sk,aD,fE] at y;simp only[<-bv,sk,aD,eH,cY _ (W b H _)] at y;exact y.trans (L c (by positivity))
lemma sb(p:Q∈C R K (b-1) r)(H:F n)(u:#U<=b):st b H Q U*Y n^710<=cI (G H U)*au U Q:=by
 let D':={a∈stars (b-1) H Q|¬Disjoint (G H U) (jN a.1 a.2)};let s:D'⊆Q×ˢU:=by grind[stars,G,J,bg,sv]
 let k:K<=n:=aB (α:=E)|>.mp (by linarith[kl h m,(stats h.big m).ml,cn (α:=E) n]);let z:(#D':E)<=n*Y n:=by refine aM ?_ (O h.small.2.1 (cn n));exact_mod_cast (aC s).trans (by rw[iT,(sc0 p).2.2.1];exact ig k u)
 let y:2*#D'*Y n^710<=D (b-1):=by let t:=tp h;let a:=np h;apply gs _ (lQ p2 (jE t 2));refine aM ?_ (bw h).2.2.2.2.2.1;let g:=ps h 713 1000;rw[tn] at g;linarith[O z (iL t.le 712),O g a.le,bH (n:E)]
 apply eG _ (jE p2 (b-1));let q:=scn D' _ _ λ a j=>sB Q H U (mf j).1;rw[aD,<-su] at q;rw[ik];refine(L q (iL (tp h).le _)).trans ?_;unfold D at y;linarith[O y (ak (fp (Q:=G H U)) (ap (U:=U) (Q:=Q)))]
lemma ex(f:RB b (x-1) H)(v:sp0 R x)(r:P):(∑ Q∈C R K (b-1) r,W b H Q*ls b H Q)*Y n^710<=Y n^583*(4*nz R K b r H):=by
 let S:=C R K (b-1) r;let Z:=nz R K b r H;let T:=Y n;let t:=tp h;let z:0<=Z:=zp ..;let a(U:B n)(j:U∈iA b H):(∑ Q∈S,W b H Q*(ba H Q U+st b H Q U))*T^710<=cI (G H U)*(4*Z):=by
  let i:=(mc (md (mf j).1).1).2.le;refine aM (b:=∑ Q∈S,cI (G H U)*(2*(W b H Q*bt U Q)*T^710+W b H Q*au U Q)) ?_ ?_
  ·rw[su];refine aE λ Q p=>?_;linarith[O (bb H Q U) (ak (wp b H Q) (iL t.le 710)),O (sb h m p H i) (wp b H Q)]
  rw[<-ms,aH,<-su,<-ms];apply O _ fp;simp only[bt,mB,N5,bC];rw[<-mB];exact bo h f m v r i
 let q:=aE a;rw[<-su,<-su,fE] at q;simp only[ls,ms];exact q.trans (L (f.2.2.trans (pm h 583 (by norm_num))) (by positivity))
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 24576 in
lemma fn(f:RB b (x-1) H)(v:sp0 R x)(a:Rounded n #R K (b-1) r)(u:∀ V∈H,#V=b):Keeps b H K r R:=by
 let t:=tp h;let w:=W b H;let y(Q:F n):(w Q-(if iU b H Q then w Q else 0))*Y n^550<=w Q*dS H Q+w Q*ls b H Q*Y n^650:=by
  by_cases c:nN H Q
  case neg=>simp[w,W,c]
  let d0:0<=w Q:=wp ..;let W':=I Q\I H;let E:=iA b H;let A:=∑ U∈E with ¬Disjoint (G H U) W',cI (G H U\W');let B:=∑ a∈stars (b-1) H Q,∑ U∈E with ¬Disjoint (G H U) (jN a.1 a.2),cI (G H U∪jN a.1 a.2);let a:0<=A:=sn λ _ _=>fp;let e:0<=B:=sn λ _ _=>sn λ _ _=>fp;let l:ls b H Q=A+B:=by simp only[ls,aH,st,A,B,ba,W',E,bv,ite_not];rw[fE (s:=iA b H)]
  let o:0<=dS H Q:=cn _;let t0:=ak (dX a e) (iL t.le 650);rw[l,aT,<-eV];split
  ·rw[O1,eL];exact ak d0 (dX o t0)
  next j=>
   rw[N6];apply O _ d0;by_cases i:N n (55/100)<=dS H Q
   · rw[show Y n^550=N n (55/100) by rw[cW];norm_num]
     exact i.trans (bJ t0)
   let y:Y n^550=N n (-1/10)*Y n^650:=by norm_num[cW,N,<-hN (np h)]
   let o:N n (-1/10)<=A+B:=by
    by_contra! u;exact j ⟨c,iV i,by linarith only[u,e],by linarith only[u,a]⟩
   linarith[L o (iL t.le 650)]
 let g:=aE (s:=C R K (b-1) r) λ Q _=>y Q;rw[<-su,bC,<-bv,aH,<-su] at g;let e:=ep h f m r u;let k:=ex h m f v r;unfold nz at e k;unfold w at g;let hh:=pos h f m a;refine⟨hh,?_⟩;dsimp only[ε];apply eG _ (jE t 1540);let o:2000*Y n^1513<=Y n^1540:=by linarith[ps h 1513 1540,iL t.le 1513]
 linarith[L g (iL t.le 990),e,L k (iL t.le 930),O o hh.le]
end
end AD
open AD Finset Classical in
lemma Admissibility_holds:Admissibility:=by
 apply Filter.Eventually.of_forall;rintro n b x h hx k H M K r _ ⟨G,g⟩ ⟨⟨f,_⟩,_,_,m,_,a⟩ P hp;have⟨p,j,_⟩:=mf hp;subst M;let hm:(n:Real)-(cC P).card<=iy (x-1)*n:=by let z:=(mf (mf p).1).2.2;rw[cC,dV (bT _),bB,gX (by simpa using gA (fz P))];linarith
 let t:=dp h m;have⟨o,_,u⟩:=fracBound (x-1) (by linarith);let l:(n:Real)/dn (cC P)<=1/(1-iy (x-1)-1/1000):=by rw[iJ t o];unfold dn;linarith
 refine fn h m f ⟨by linarith,by linarith⟩ a.1 ?_
 rw[<-(mf g).2];exact λ V i=>(mf i).2.1
end OMA.S_erdos_1156
end

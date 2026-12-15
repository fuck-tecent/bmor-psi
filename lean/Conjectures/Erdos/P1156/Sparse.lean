import Conjectures.Erdos.P1156.Foundations

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace P1156NamesSparse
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
end P1156NamesSparse

namespace OMA.S_erdos_1156
open Finset renaming card_biUnion->iC,card_biUnion_le->ek,card_eq_zero->gx,card_fin->bB,card_image_le->iX,card_insert_of_notMem->dR,card_le_card->aC,card_le_card_of_injOn->lI,card_le_univ->gA,card_pair->kZ,card_pos->cZ,card_powersetCard->aP,card_product->iT,card_sdiff_of_subset->dV,card_singleton->gj,disjoint_iff_inter_eq_empty->aQ,disjoint_left->bg,eq_of_subset_of_card_le->aL,ext_iff->dO,filter_subset->aJ,insert_subset->iH,inter_subset_left->aN,inter_subset_right->cO,mem_biUnion->bN,mem_filter->ac,mem_image->bG,mem_image_of_mem->hS,mem_insert->gM,mem_powerset->gw,mem_powersetCard->ah,mem_product->gJ,mem_range->ky,mem_sdiff->ag,mem_singleton->eg,mem_singleton_self->jy,mem_union->bF,mem_univ->hR,not_nonempty_iff_eq_empty->gT,sdiff_subset->aO,sdiff_subset_sdiff->dk,sdiff_union_of_subset->jL,single_le_sum->gD,singleton_subset_iff->dJ,subset_biUnion_of_mem->gQ,subset_union_left->fK,subset_union_right->gP,subset_univ->bT,sum_add_distrib->aH,sum_boole->jM,sum_comm->fE,sum_congr->aX,sum_div->lS,sum_fiberwise_of_maps_to->hH,sum_filter->bv,sum_le_sum->aE,sum_le_sum_of_subset_of_nonneg->ao,sum_sub_distrib->bC,union_subset->mN
open Fintype renaming card->iE,card_fin->kW
open Nat renaming add_sub_cancel->kA,add_sub_of_le->kN,card_Icc->lq,cast_add->dI,cast_choose_two->cG,cast_le->aB,cast_mul->ku,cast_one->kj,cast_pos->eJ,cast_sub->gX,cast_succ->nB,cast_sum->fu,choose_le_pow->fd,choose_pos->fF,choose_succ_right_eq->fX,le_succ->mQ,mul_le_mul->ig,mul_le_mul_left->eI,mul_le_mul_right->lM,one_le_cast->mR,sub_le->cJ,zero_le->lK
open Filter Classical
open Real renaming exp_add->lB,exp_neg->nh,exp_pos->iB,log_div->ko,log_exp->nj,log_le_log->gL,log_le_log_iff->fD,log_le_sub_one_of_pos->cX,log_mul->fj,log_nonneg->lA,log_pow->hL,log_rpow->eX,log_two_gt_d9->gG,log_two_lt_d9->hI,rpow_add->hN,rpow_natCast->fH,rpow_pos_of_pos->jX
open Set renaming MapsTo->lX
open P1156NamesSparse (hO bW bI kL bA aZ ej bJ dC gy gN jC aM jI mM gC eV aT cY hJ gZ bk eT dZ ak mX mB ei aD eZ bV fW iL jO jE iK bH eD nI jF eL)
noncomputable section
variable {n:ℕ}
open Finset
open OMA.S_erdos_1156 renaming Graph->T9,Block->U0,Fam->U2,family->U3,RangeOK->U4,tiny->U5,powN->U6,pairs->U7,inside->U8,unionV->U9,leftV->V0,castNN->V2,proper->V3,indep->V4,fibers->V5,pwr->V6
section
open Finset Real
variable {c M K i:ℕ} {z:ℝ}
def meanSize (c:ℕ) (z:ℝ):=∑ i∈Icc 1 c,(i:ℝ)*distSize c z i
lemma wt_pos (hz:0 < z)(i:Nat):0 < wt z i:=by unfold wt;positivity
lemma Hpos (hc:1<=c)(hz:0 < z):0 < Hpoly c z:=
 sum_pos (λ i _=>wt_pos hz i) ⟨c,mem_Icc.mpr ⟨hc,le_rfl⟩⟩
lemma probPos (hc:1<=c)(hz:0 < z)(i:Nat):0 < distSize c z i:=
 kL (wt_pos hz i) (Hpos hc hz)
lemma probSum (hc:1<=c)(hz:0 < z):(∑ i∈Icc 1 c,distSize c z i)=1:=by
 unfold distSize
 rw[<-lS]
 exact div_self (Hpos hc hz).ne'
lemma probMax (hz:0 < z)(hi:i∈Icc 1 c):distSize c z i<=1:=by
 have hc:=(mem_Icc.mp hi).1.trans (mem_Icc.mp hi).2
 exact(gD (λ a _=>(probPos hc hz a).le) hi).trans_eq (probSum hc hz)
lemma logDist (hc:1<=c)(hz:0 < z)(i:Nat) :
   log (distSize c z i) =
     i*log z-d i*log 2-log (i.factorial:Real)-log (Hpoly c z):=by
 unfold distSize
 rw[ko (wt_pos hz _).ne' (Hpos hc hz).ne',wt,ko (by positivity) (by positivity),
   fj (by positivity) (by positivity),hL,eX (by norm_num)]
 ring
lemma logStep (hc:1<=c)(hz:0 < z)(i:Nat) :
   log (distSize c z i)-log (distSize c z (i+1)) =
     log ((i:Real)+1)+i*log 2-log z:=by
 rw[logDist hc hz,logDist hc hz,Nat.factorial_succ,ku,
   fj (by positivity) (by positivity),d,d,cG,cG,
   nB]
 ring
lemma heavy (hc:100<=(c:Real))(hz:0 < z)
   (P:Nat->Prop) (f:Nat->Real)
   (h:∀ i∈Icc 1 c,f i<=c∧(0 < f i->P i))
   (l:1<=∑ i∈Icc 1 c,f i*distSize c z i) :
   ∃ i∈Icc 1 c,P i∧-(2*log c)<=log (distSize c z i):=by
 have cp:0 < (c:Real):=by linarith
 have co:1<=c:=by exact_mod_cast (show(1:Real)<=c by linarith)
 obtain⟨i,hi,m⟩:=exists_max_image (Icc 1 c) (λ i=>f i*distSize c z i)
   ⟨c,mem_Icc.mpr ⟨co,le_rfl⟩⟩
 have a:=l.trans (aE m)
 rw[sum_const,aD,lq,kA] at a
 have p:=probPos co hz i
 have b:0 < f i:=pos_of_mul_pos_left
   (pos_of_mul_pos_right (zero_lt_one.trans_le a) cp.le) p.le
 refine⟨i,hi,(h i hi).2 b,?_⟩
 have g:=lA (a.trans (mulL
   (mulR (h i hi).1 p.le) cp.le))
 rw[fj cp.ne' (by positivity),fj cp.ne' p.ne'] at g
 linarith
lemma logc (hc:100<=(c:Real)):1<=log c:=by
 rw[<-exp_le_exp,exp_log (by linarith:(0:Real) < c)]
 linarith[exp_one_lt_d9]
lemma zLower (hc:100<=(c:Real))(hz:0 < z)
   (ha:(c:Real)-3<=meanSize c z) :
   c*log 2-6*log c<=log z ∧
   ∃ i∈Icc 1 c,(c:Real)-4 < i∧-(2*log c)<=log (distSize c z i):=by
 have co:1<=c:=by exact_mod_cast (show(1:Real)<=c by linarith)
 have a:=heavy hc hz (λ i=>(c:Real)-4 < i) (λ i=>(i:Real)-(c-4:Real))
   (by
     intro i hi
     have j:=(P3 (mem_Icc.mp hi).2:(i:Real)<=c)
     constructor <;> intros <;> linarith) (by
       simp only[nI,bC]
       rw[<-mul_sum,<-mul_sum,probSum co hz]
       unfold meanSize at ha
       linarith)
 refine⟨?_,a⟩
 obtain⟨i,hi,b,j⟩:=a
 have hn:=(mem_Icc.mp hi).1
 have e:=logStep co hz (i-1)
 rw[Nat.sub_add_cancel hn,gX hn,kj,sub_add_cancel] at e
 have g:=log_nonpos (probPos co hz (i-1)).le
   (probMax hz (mem_Icc.mpr ⟨by
     have h100:100<=c:=by exact_mod_cast hc
     have:c < i+4:=by exact_mod_cast (show(c:Real) < i+4 by linarith)
     omega,by have:=(mem_Icc.mp hi).2;omega⟩))
 have u:=lA (show(1:Real)<=i by exact_mod_cast hn)
 linarith only[e,g,j,u,logc hc,hI,
   mulR b.le (by linarith[gG]:0<=log 2)]
lemma zUpper (hc:100<=(c:Real))(hz:0 < z)
   (ha:meanSize c z<=(c:Real)-1):log z<=c*log 2+3*log c:=by
 have co:1<=c:=by exact_mod_cast (show(1:Real)<=c by linarith)
 obtain⟨i,hi,b,j⟩:=heavy hc hz (λ i=>i < c) (λ i=>(c:Real)-i)
   (by
     intro i _
     exact⟨eD _ (by positivity),λ h=>Nat.cast_lt.mp (sub_pos.mp h)⟩) (by
       simp only[nI,bC]
       rw[<-mul_sum,probSum co hz]
       unfold meanSize at ha
       linarith)
 have g:=log_nonpos (probPos co hz (i+1)).le
   (probMax hz (mem_Icc.mpr ⟨by omega,b⟩))
 have h:=gL (by positivity) (show(i:Real)+1<=c by exact_mod_cast b)
 linarith only[g,h,j,logStep co hz i,
   mulR (P3 b.le:(i:Real)<=c) (by linarith[gG]:0<=log 2)]
lemma saddleExists (hc:100<=(c:Real))(l:(c:Real)-3<=(M:Real)/K)
   (u:(M:Real)/K<=(c:Real)-1):Saddle M K c (zeta M K c):=by
 apply Classical.epsilon_spec
 have co:1<=c:=by exact_mod_cast (show(1:Real)<=c by linarith)
 let a:=exp (c*log 2-7*log c)
 let b:=exp (c*log 2+4*log c)
 have ia:meanSize c a<=(M:Real)/K:=by
   by_contra! e
   have j:=(zLower hc (iB _) (l.trans e.le)).1
   rw[nj] at j
   linarith[logc hc]
 have ib:(M:Real)/K<=meanSize c b:=by
   by_contra! e
   have j:=zUpper hc (iB _) (e.le.trans u)
   rw[nj] at j
   linarith[logc hc]
 have ab:a<=b:=exp_le_exp.mpr (by linarith[logc hc])
 have cont:ContinuousOn (meanSize c) (Set.Icc a b):=by
   have w (i:Nat):Continuous (λ z:Real=>wt z i):=by unfold wt;fun_prop
   have p:Continuous (Hpoly c):=continuous_finsetSum _ λ i _=>w i
   exact continuousOn_finsetSum _ λ i _=>continuousOn_const.mul
     ((w i).continuousOn.div p.continuousOn λ x hx=>(Hpos co ((iB _).trans_le hx.1)).ne')
 obtain⟨z,hz,g⟩:=intermediate_value_Icc ab cont (show(M:Real)/K∈_ from ⟨ia,ib⟩)
 exact⟨z,(iB _).trans_le hz.1,g⟩
lemma envelope (hc:100<=(c:Real))(hz:0 < z)
   (lo:(c:Real)-3<=meanSize c z) (hi:meanSize c z<=(c:Real)-1) :
   let p:=λ i=>log (distSize c z i)
   (∀ i∈Icc 1 c,p i<=((c:Real)-i)*7*log c-((c:Real)-i)^2/4) ∧
   ∀ i∈Icc 1 c,(c:Real)-3<=i->-(50*log c)<=p i:=by
 intro p
 have co:1<=c:=by exact_mod_cast (show(1:Real)<=c by linarith)
 have l:=logc hc
 have h₂:1/2<=log 2:=by linarith[gG]
 have h₃:log 2<=1:=by linarith[hI]
 obtain⟨zl,j,hj,hj',pj⟩:=zLower hc hz lo
 have zu:=zUpper hc hz hi
 have e (t i:Nat) (h:i+t=c) (i₀:1<=i) :
     p i-p c<=t*7*log c-(t:Real)^2/4 ∧
     (t<=3->-(6*(t:Real)*log c)<=p i-p c):=by
   induction t generalizing i with
   | zero=>simp only[Nat.add_zero] at h;simp[h]
   | succ t ih=>
     obtain⟨a,b⟩:=ih (i+1) (by omega) (by omega)
     have m:(i:Real)+1<=c:=by exact_mod_cast (show i+1<=c by omega)
     have f:(i:Real)+↑t+1=c:=by exact_mod_cast (show i+t+1=c by omega)
     have k:=logStep co hz i
     change p i-p (i+1)=_ at k
     have o:=gL (by positivity) m
     rw[nB]
     constructor
     · linarith only[a,k,o,zl,mulL h₂
         (show 0<=(c:Real)-i by linarith),f]
     intro t'
     have u:(c:Real)-3<=i:=by
       have r:(t:Real)+1<=3:=by exact_mod_cast t'
       linarith
     have w:=lA (show 1<=(i:Real)+1 by simp)
     linarith only[b (by omega),w,k,zu,l,h₃,mulR u
       (show 0<=log 2 by linarith)]
 have pc:p c<=0:=log_nonpos (probPos co hz c).le (probMax hz (mem_Icc.mpr ⟨co,le_rfl⟩))
 have y:=(mem_Icc.mp hj).2
 have e':=(e (c-j) j (by omega) (mem_Icc.mp hj).1).1
 rw[gX y] at e'
 have low:-(30*log c)<=p c:=by
   change -(2*log c)<=p j at pj
   linarith only[e',pj,bH ((c:Real)-j),mulR
     (show(c:Real)-j<=4 by linarith) (show 0<=log c by linarith)]
 constructor
 · intro i hi
   obtain⟨a,b⟩:=mem_Icc.mp hi
   have v:=(e (c-i) i (by omega) a).1
   rw[gX b] at v
   linarith only[pc,v]
 intro i hi d'
 obtain⟨a,b⟩:=mem_Icc.mp hi
 have ti:c<=i+3:=by exact_mod_cast (show(c:Real)<=i+3 by linarith)
 have v:=(e (c-i) i (by omega) a).2 (by omega)
 rw[gX b] at v
 linarith only[low,l,v,mulR d' (show 0<=log c by linarith)]
structure Stats (n M K c:ℕ):Prop where
 far:10^16<=L n
 large:L n<=c
 small:(c:ℝ)<=3*L n
 big:100<=(c:ℝ)
 low:(c:ℝ)-3<=(M:ℝ)/K
 high:(M:ℝ)/K<=(c:ℝ)-1
 kp:0 < (K:ℝ)
 mp:0 < (M:ℝ)
 ml:(M:ℝ)<=n
 ls:log c<=sqrt (L n)/10
 kl:60*log c<=log K
 kh:log K<=L n
 nl:log n<=L n
lemma stats (hn:10^16<=log n)(p:Params n M K c):Stats n M K c:=by
 obtain⟨a,b,k,d',e,f⟩:=p
 obtain⟨hl,hu,hll,hg,t⟩:=largeScale hn
 have lp:0 < L n:=by linarith
 have np:0 < (n:Real):=by linarith
 have a':85*(n:Real)<=100*M:=by exact_mod_cast a
 have b':(M:Real)<=n:=by exact_mod_cast b
 have kp:0 < (K:Real):=P7 k
 have mp:0 < (M:Real):=by linarith
 have q:0 < log 2:=by linarith[gG]
 have nl:log n<=L n:=by nlinarith only[t,lp,hI]
 have z:g n*log 2=2*log n-2*log (L n)-2*log 2:=by
   unfold g
   rw[nI,nI,bI _ q.ne',aT,<-t]
 have j:L n<=g n∧g n<=2*L n:=by
   have i:=lA (show 1<=L n by linarith)
   constructor <;> apply cancelR _ q <;>
     linarith only[z,t,hu,hll,hn,hI,i,q]
 obtain⟨i,o⟩:=abs_le.mp d'
 have cl:L n<=c:=by linarith
 have ch:(c:Real)<=3*L n:=by linarith
 have cp:0 < (c:Real):=by linarith
 have u:(M:Real)/K<=c:=by linarith
 have w:(M:Real)<=c*K:=(bW kp).mp u
 have y:(K:Real)<=M:=(one_le_div kp).mp (by linarith)
 have ca:=gL cp ch
 rw[fj (by norm_num) lp.ne'] at ca
 refine⟨hl,cl,ch,by linarith,by linarith,by linarith,kp,mp,b',?_,?_,
   (gL kp (y.trans b')).trans nl,nl⟩
 · have l:=sq_sqrt lp.le
   have m:=sqrt_nonneg (L n)
   have s:10^8<=sqrt (L n):=by nlinarith only[l,hl,m]
   have r:0 < sqrt (L n):=by linarith
   have v:=log_le_self (show 0<=sqrt (L n)/100 by positivity)
   rw[ko r.ne' (by norm_num),log_sqrt lp.le] at v
   linarith only[v,s,ca,log_le_self (by norm_num:(0:Real)<=3),log_le_self (by norm_num:(0:Real)<=100)]
 have l:=gL np (show(n:Real)<=2*(c*K:Real) by linarith)
 rw[fj (by norm_num) (by positivity),fj cp.ne' kp.ne'] at l
 linarith only[l,hI,hn,hu,ca,hll,log_le_self (by norm_num:(0:Real)<=3)]
def expected (M K c:ℕ) (i:ℕ):ℝ:=K*distSize c (zeta M K c) i
lemma expectedFacts (h:Stats n M K c) :
   let A:=expected M K c
   let m:=M/K
   m∈Icc 1 c∧m+1∈Icc 1 c ∧
   (∀ i,0 < A i)∧(∑ i∈Icc 1 c,A i)=K∧(∑ i∈Icc 1 c,i*A i)=M ∧
   (∀ i,i=m∨i=m+1->(c:Real)^2<=A i) ∧
   ∀ i∈Icc 1 c,1<=A i->|(i:Real)-M/(K:Real)|<=10*sqrt (L n):=by
 intro A m
 have hc:=h.big
 have co:1<=c:=by exact_mod_cast (show(1:Real)<=c by linarith)
 have kp:=h.kp
 have l:(m:Real)<=(M:Real)/K:=(dC kp).mpr (by exact_mod_cast Nat.div_mul_le_self M K)
 have u:(M:Real)/K < m+1:=by
   apply(div_lt_iff₀ kp).mpr
   rw[cY]
   exact_mod_cast Nat.lt_mul_div_succ M (P6 kp)
 have a:c<=m+3:=by
   have:c < m+4:=by exact_mod_cast (show(c:Real) < m+4 by linarith[h.low])
   omega
 have b:m+1<=c:=by exact_mod_cast (show(m:Real)+1<=c by linarith[h.high])
 have c₁:100<=c:=by exact_mod_cast hc
 have m₁:1<=m:=by omega
 obtain⟨hz,hs⟩:=saddleExists hc h.low h.high
 change meanSize c (zeta M K c)=_ at hs
 obtain⟨y,w⟩:=envelope hc hz (h.low.trans_eq hs.symm) (hs.trans_le h.high)
 refine⟨mem_Icc.mpr ⟨m₁,by omega⟩,mem_Icc.mpr ⟨by omega,b⟩,
   λ i=>mul_pos kp (probPos co hz i),?_,?_,?_,?_⟩
 · unfold A expected
   rw[<-mul_sum,probSum co hz,mul_one]
 · unfold A expected
   simp_rw[dZ _ (K:Real)]
   unfold meanSize at hs
   rw[<-mul_sum,hs,gZ _ kp.ne']
 · intro i hi
   have j:i∈Icc 1 c:=mem_Icc.mpr (by omega)
   have jj:c<=i+3:=by omega
   have z:=w i j (by linarith[show(c:Real)<=i+3 by exact_mod_cast jj])
   have cp:0 < (c:Real):=by linarith
   have r:=probPos co hz i
   apply(fD (jE cp 2) (mul_pos kp r)).mp
   rw[hL,fj kp.ne' r.ne']
   push_cast
   linarith only[z,h.kl,logc hc]
 intro i hi g'
 have e:=lA g'
 unfold A expected at e
 rw[fj kp.ne' (probPos co hz i).ne'] at e
 have f:=h.far
 have p:=sqrt_nonneg (L n)
 have q:=sq_sqrt (show 0<=L n by linarith)
 have t:1<=sqrt (L n):=by nlinarith only[p,q,f]
 have j:(i:Real)<=c:=P3 (mem_Icc.mp hi).2
 have v:(c:Real)-i<=10*sqrt (L n):=by
   have g:=mulL h.ls (sub_nonneg.mpr j)
   by_contra! r
   linarith only[y i hi,e,h.kh,g,q,f,bH ((c:Real)-i-10*sqrt (L n)),
     mulR r.le p]
 rw[abs_le]
 constructor <;> linarith[h.low,h.high]
lemma repair {m:Nat}{A:Nat->Real}(hc:100<=(c:Real))
   (a:m∈Icc 1 c) (b:m+1∈Icc 1 c) (p:∀ i,0 < A i)
   (s:(∑ i∈Icc 1 c,A i)=K) (u:(∑ i∈Icc 1 c,i*A i)=M)
   (w:∀ i,i=m∨i=m+1->(c:Real)^2<=A i) :
   ∃ r:Profile,(∑ i∈Icc 1 c,r i)=K∧(∑ i∈Icc 1 c,i*r i)=M ∧
     (∀ i,i≠m->i≠m+1->r i=⌊A i⌋₊) ∧
     (∀ i,0 < r i->1<=A i)∧∀ i,|(r i:Real)-A i|<=4*(c:Real)^2:=by
 let I:=Icc 1 c
 let f:=λ i=>⌊A i⌋₊
 let F:=∑ i∈I,f i
 let G:=∑ i∈I,i*f i
 have j (i):(f i:Real)<=A i:=Nat.floor_le (p i).le
 have l (i):A i<=f i+1:=(Nat.lt_floor_add_one _).le
 have z:I.card=c:=by simp[I,lq]
 have fk:F<=K:=by
   have g:=(aE (s:=I) λ i _=>j i).trans_eq s
   rw[<-fu] at g
   exact P2 g
 have gm:G<=M:=by
   have g:=(aE (s:=I) λ i _=>mulL (j i) (V2 i)).trans_eq u
   apply(aB (α:=Real)).mp
   simpa only[G,fu,ku] using g
 let D:=K-F
 let E:=M-G
 have dc:D<=c:=by
   have g:=aE (s:=I) λ i _=>l i
   rw[aH,sum_const,aD,z,<-fu,mul_one,s] at g
   have g':K<=F+c:=by exact_mod_cast g
   unfold D
   omega
 have ec:E<=c^2:=by
   have g:=aE (s:=I) (g:=λ i:Nat=>((i*f i:Nat):Real)+c)
     (f:=λ i:Nat=>(i:Real)*A i) λ i hi=>by
       rw[ku]
       linarith only[mulL (l i) (V2 i),
         show(i:Real)<=c from P3 (mem_Icc.mp hi).2]
   rw[aH,sum_const,aD,z,<-fu,u,<-sq] at g
   have g':M<=G+c^2:=by exact_mod_cast g
   unfold E
   omega
 have r₀:(m+1)*D<=c^2:=by rw[sq];exact ig (mem_Icc.mp b).2 dc
 have r₁:m*D<=c^2:=by rw[sq];exact ig (mem_Icc.mp a).2 dc
 have ka (i) (h:i=m∨i=m+1):c^2<=f i:=Nat.le_floor (by simpa using w i h)
 let r:=λ i=>if i=m then f i+(m+1)*D-E else if i=m+1 then f i+E-m*D else f i
 have g (i):(r i:Real)=f i +
     (if i=m then (((m+1)*D:Nat):Real)-E else 0) +
     (if i=m+1 then (E:Real)-((m*D:Nat):Real) else 0):=by
   unfold r
   split
   next h=>
     have:=ka i (Or.inl h)
     rw[bA (show i≠m+1 by omega),gX (by omega),dI]
     ring
   split
   next h=>
     have:=ka i (Or.inr h)
     rw[gX (by omega),dI]
     ring
   simp
 have fe:(F:Real)+D=K:=by exact_mod_cast kN fk
 have ge:(G:Real)+E=M:=by exact_mod_cast kN gm
 refine⟨r,?_,?_,λ i h v=>by simp[r,h,v,f],?_,?_⟩
 · apply Nat.cast_injective (R:=Real)
   rw[fu]
   simp_rw[g]
   rw[aH,aH,<-fu]
   simp only[sum_ite_eq',aZ a,aZ b,ku,dI,kj]
   unfold F I at fe
   linarith only[fe]
 · apply Nat.cast_injective (R:=Real)
   rw[fu]
   simp only[ku,g,eV,mul_ite,ei,aH,sum_ite_eq',aZ a,aZ b]
   unfold G I at ge
   push_cast at ge ⊢
   linarith only[ge]
 · intro i hi
   by_cases h:i=m∨i=m+1
   · nlinarith only[hc,w i h]
   push Not at h
   simp only[r,bA h.1,bA h.2] at hi
   exact aM (by exact_mod_cast hi:(1:Real)<=f i) (j i)
 intro i
 have a₀:(((m+1)*D:Nat):Real)<=(c:Real)^2:=by exact_mod_cast r₀
 have a₁:((m*D:Nat):Real)<=(c:Real)^2:=by exact_mod_cast r₁
 have a₂:(E:Real)<=(c:Real)^2:=by exact_mod_cast ec
 rw[g,abs_le]
 have sc:1<=(c:Real)^2:=by nlinarith only[hc]
 split_ifs <;> constructor <;> linarith only[l i,j i,a₀,a₁,a₂,sc,
   V2 (α:=Real) ((m+1)*D),V2 (α:=Real) (m*D),V2 (α:=Real) E]
lemma entropy (h:Stats n M K c)(r:Profile)
   (hr:∑ i∈Icc 1 c,r i=K) (hm:∑ i∈Icc 1 c,i*r i=M) :
   log (multiplicity M c r)-edgesIn c r*log 2-S M K c =
   (log (M.factorial:Real)-M*log M+M) +
     ∑ i∈Icc 1 c,(r i*log (expected M K c i)-log ((r i).factorial:Real)-expected M K c i):=by
 let z:=zeta M K c
 have hz:0 < z:=(saddleExists h.big h.low h.high).1
 have co:1<=c:=by exact_mod_cast (show(1:Real)<=c by linarith[h.big])
 let w:=λ i:Nat=>(i.factorial:Real)^r i*(r i).factorial
 let f:=λ i=>(r i:Real)*log (expected M K c i)-log ((r i).factorial:Real)-expected M K c i
 have a:∀ i,f i=(r i:Real)*(log K-log (Hpoly c z)) +
     ((i*r i:Nat):Real)*log z-(r i*d i)*log 2-log (w i)-expected M K c i:=by
   intro i
   unfold f w expected
   rw[fj h.kp.ne' (probPos co hz i).ne',logDist co hz,fj (by positivity) (by positivity),
     hL,ku]
   unfold z
   ring
 have g:=aX (s₁:=Icc 1 c) rfl (λ i _=>a i)
 have e:=(expectedFacts h).2.2.2.1
 conv_rhs at g=>
   rw[bC,bC,bC,aH,<-sum_mul,<-sum_mul,
     <-sum_mul,<-fu,<-fu,hr,hm,e]
 have y (i:Nat):0 < w i:=by unfold w;positivity
 have eq:log (multiplicity M c r)=log (M.factorial:Real)-∑ i∈Icc 1 c,log (w i):=by
   change log ((M.factorial:Real)/∏ i∈Icc 1 c,w i)=_
   rw[ko (by positivity) (prod_pos λ i _=>y i).ne',log_prod (λ i _=>(y i).ne')]
 rw[eq]
 unfold f z at g
 unfold edgesIn S
 linarith only[g]
lemma poissonLog (a:Nat){x t:Real}(ht:1<=t)(hp:0 < x)
   (h:|(a:Real)-x|<=4*t^2) (l:0 < a->1<=x) (u:0 < a->log a<=t) :
   |a*log x-log (a.factorial:Real)-x|<=30*t^4:=by
 obtain⟨i,j⟩:=abs_le.mp h
 have y:=powR ht (by decide:2<=4)
 have v:=fW (n:=2) ht
 have w:t<=t^2:=by nlinarith only[ht]
 by_cases z:a=0
 · subst a
   simp only[Nat.cast_zero,eL,Nat.factorial_zero,kj,log_one,sub_zero,zero_sub,abs_neg,abs_of_pos hp] at i ⊢
   linarith
 have ap:=Nat.pos_of_ne_zero z
 have q:0 < (a:Real):=P7 ap
 have m:=cX (kL hp q)
 rw[ko hp.ne' q.ne'] at m
 have b:=mulR m q.le
 rw[nI,nI,bI _ q.ne'] at b
 have g:=cX (kL q hp)
 rw[ko q.ne' hp.ne'] at g
 have k:(a:Real)/x<=1+4*t^2:=by
   apply(bW hp).mpr
   linarith only[j,mulL (l ap) (bH t)]
 have d':a*(log a-log x)<=(1+4*t^2)*(4*t^2):=by
   refine aM (mulL g q.le) ?_
   rw[show(a:Real)*(a/x-1)=(a/x)*((a:Real)-x) by field_simp]
   exact aM (mulL j (by positivity))
     (mulR k (by positivity))
 obtain⟨l₁,l₂⟩:=facLog ap
 rw[abs_le]
 constructor <;> linarith only[l₁,l₂,d',i,u ap,b,y,v,w]
lemma profileExists (h:Stats n M K c):∃ r,ProfileOK n M K c r:=by
 obtain⟨a,b,p,s,u,g,y⟩:=expectedFacts h
 obtain⟨r,r₁,r₂,r₃,r₄,r₅⟩:=repair h.big a b p s u g
 have l:=h.far
 have l₁:1<=L n:=by linarith
 have l₀:0 < L n:=by linarith
 have cp:1<=(c:Real):=by linarith[h.big]
 have cc:(Icc 1 c).card=c:=by simp[lq]
 have small (j:Nat):(c:Real)^j<=(3*L n)^j:=powL (by positivity) h.small _
 have boost (j:Nat):10^16*(L n)^j<=(L n)^(j+1):=by
   rw[pow_succ' (L n) j]
   exact mulR l (iL l₀.le _)
 have l₃:=boost 3
 have l₅:=boost 5
 norm_num at l₃ l₅
 refine⟨r,⟨r₁,r₂,λ i hi e=>y i hi (r₄ i e),λ i _=>r₃ i,?_⟩,?_⟩
 · have z:=aE (s:=Icc 1 c) λ i _=>r₅ i
   rw[sum_const,aD,cc] at z
   exact z.trans (by linarith only[small 3,l₃,show 0<=(L n)^3 by positivity])
 have m:=P6 h.mp
 have m₁:|log (M.factorial:Real)-M*log M+M|<=1+L n:=by
   obtain⟨j,k⟩:=facLog m
   have z:=(gL h.mp h.ml).trans h.nl
   rw[abs_le]
   constructor <;> linarith
 have e (i) (hi:i∈Icc 1 c):(r i:Real)<=K:=by
   exact P3 ((gD (f:=r) (λ _ _=>lK _) hi).trans_eq r₁)
 have t:=aE (s:=Icc 1 c) λ i hi=>poissonLog (r i) cp (p i) (r₅ i) (r₄ i)
   (λ d'=>(gL (P7 d') (e i hi)).trans (h.kh.trans h.large))
 rw[sum_const,aD,cc] at t
 rw[entropy h _ r₁ r₂]
 refine aM (abs_add_le _ _) (aM (add_le_add m₁ ((abs_sum_le_sum_abs _ _).trans t)) ?_)
 have high:=powR l₁ (by decide:6<=8)
 have high':=powR l₁ (by decide:1<=5)
 rw[jO] at high'
 linarith only[small 5,l₅,high,high',l₁]
lemma profiles_large:∀ᶠ n:Nat in atTop,∀ M K c,Params n M K c->∃ r,ProfileOK n M K c r:=by
 have t:Tendsto (λ n:Nat=>log n) atTop atTop:=
   tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 filter_upwards[t.eventually (eventually_ge_atTop (10^16))] with n hn
 exact λ _ _ _ h=>profileExists (stats hn h)
end
section
open Real
variable {b k j M:ℕ} {x:ℝ}
def AtWindow (n k:ℕ):=∃ l,k<=l∧l<=k+1∧Win n l
lemma fromBase (h:Base n k):AtWindow n k:=⟨_,mQ k,le_rfl,h⟩
lemma windowScale (h:U4 n b x)(hk:AtWindow n k) :
   100*U5 n^530<=k ∧
   (g n-1/100)*k<=n∧(n:Real)<=(g n+1/100)*k:=by
 obtain⟨s,ks,sk,hk',_,he⟩:=hk
 have mk:(k:Real)<=s:=P3 ks
 have km:(s:Real)<=k+1:=by exact_mod_cast sk
 have l:=(largeScale h.big).1
 have y:1000<=sqrt (L n):=by
   nlinarith only[l,sqrt_nonneg (L n),sq_sqrt (show 0<=L n by linarith)]
 have e:1/sqrt (L n)<=1/1000:=
   bV (by norm_num) y
 obtain⟨low,high⟩:=abs_le.mp (he.trans e)
 have a:(0:Real) < s:=P7 (by omega)
 have gp:1<=g n:=by linarith[h.bL.1,h.gap.2]
 have lo:=(dC a).mp (show g n-1/1000<=(n:Real)/s by linarith)
 have hi:=(bW a).mp (show(n:Real)/s<=g n+1/1000 by linarith)
 have low':=(mulL mk (by linarith:0<=g n-1/1000)).trans lo
 have high':=hi.trans (mulL km (by linarith:0<=g n+1/1000))
 have q:=h.small.2.2.2
 have z:=h.small.2.1
 have u:=h.gap.1
 have e₁:U5 n^1000=n:=by rw[tiny_pow];unfold U6;norm_num
 have gu:g n+1/1000<=U5 n:=by linarith
 have kt:U5 n^999<=(k:Real)+1:=by
   apply cancelL _ (show 0 < U5 n by linarith)
   rw[<-pow_succ',e₁]
   exact high'.trans (mulR gu (by positivity))
 have v:1<=U5 n:=by linarith
 have r:100*U5 n^530<=k:=by
   have lt:1000*U5 n^530<=U5 n^999:=by
     refine aM ?_ (powR v (by decide:531<=999))
     rw[pow_succ' (U5 n) 530]
     exact mulR q (by positivity)
   linarith only[kt,lt,fW (n:=530) v]
 have sk:1000*U5 n<=(k:Real)+1:=by
   have w:=powR v (by decide:2<=999)
   nlinarith only[w,kt,q]
 exact⟨r,by linarith only[low',V2 (α:=Real) k],by linarith only[sk,high',gu,q]⟩
lemma dropParams (h:U4 n b x)(hk:AtWindow n k)
   (a:(b:Real)*j<=(n:Real)-M) (d':(n:Real)-M<=b*(j:Real)+U5 n^530)
   (e:(n:Real)-M<=142/1000*n):Params n M (k-j) (b-1):=by
 obtain⟨m,l,u⟩:=windowScale h hk
 obtain⟨bl,bh⟩:=h.gap
 have hb:1<=b:=aM (by decide:1<=2) (nuSize h).2.1
 have bp:(0:Real) < b:=P7 hb
 have k₀:(0:Real) < k:=by
   have w:1<=U5 n:=by linarith[h.small.2.2.2]
   linarith only[m,fW (n:=530) w]
 have nb:(n:Real)<=b*(k:Real):=u.trans (mulR (by linarith) k₀.le)
 have js:(j:Real)<=142/1000*k:=by
   apply cancelL _ bp
   linarith only[a,e,nb]
 have jk:j < k:=Nat.cast_lt.mp (by linarith:(j:Real) < k)
 have kp:(0:Real) < (k-j:Nat):=P7 (by omega)
 have lo:g n-61/100<=(M:Real)/↑(k-j:Nat):=by
   rw[dC kp,gX jk.le]
   linarith only[l,m,d',mulR bh (V2 j),js,k₀]
 have hi:(M:Real)/↑(k-j:Nat)<=g n+1/100:=by
   rw[bW kp,gX jk.le]
   linarith only[u,a,mulR bl (V2 j),V2 (α:=Real) j]
 refine⟨?_,?_,by omega,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
 · exact_mod_cast (by linarith[V2 (α:=Real) n]:85*(n:Real)<=100*M)
 · exact_mod_cast (by linarith[show 0<=(b:Real)*j by positivity]:(M:Real)<=n)
 rw[gX hb,kj]
 constructor <;> linarith
lemma afterMore {H:U2 n}(h:U4 n b x)(hx:x<=996/1000)
   (hk:AtWindow n k) (hh:typical n b H) (hj:j<=H.card+1) :
   Params n (n-b*j) (k-j) (b-1):=by
 have a:(j:Real)<=3*nu n b:=by
   have z:=(aB (α:=Real)).mpr hj
   push_cast at z
   linarith only[hh.1.1,z,(nuSize h).2.2.2.2.1]
 have c:=h.small.2.2.2
 have u:=bk h.small.2.1 a (V2 _) (by linarith)
 have big:(b:Real)*j<=142/1000*n:=by
   linarith only[u,thinBudget h hx,mulR
     (show 3*U5 n<=142/1000*(6*U5 n^2) by nlinarith only[c])
     (show 0<=nu n b by unfold nu;positivity)]
 have w:b*j<=n:=by
   exact_mod_cast (show(b:Real)*j<=n by linarith[V2 (α:=Real) n])
 apply dropParams h hk <;> rw[gX w,ku] <;>
   linarith only[big,show 0<=U5 n^530 by positivity]
lemma afterSparse {H:U2 n}(h:U4 n b x)(hx:x<=996/1000)
   (hk:AtWindow n k) (hh:typical n b H) (hj:j∈maxSet H) :
   Params n (n-b*j) (k-j) (b-1):=
 afterMore h hx hk hh (S3 (O6 hj).1).le
lemma afterDense {H P:U2 n}{G:T9 n}(h:U4 n b x)
   (hk:AtWindow n k) (hh:((available b H\H).card:Real)<=U6 n (53/100)) (hg:U3 b G=H)
   (hp:P∈packs b H (frac (x-1))):Params n (V0 P).card (k-P.card) (b-1):=by
 obtain⟨a,d',e⟩:=O6 hp
 have u:=R8 a
 have m:(U9 P).card<=n:=by simpa using gA (U9 P)
 have eq:(n:Real)-(V0 P).card=(U9 P).card:=by
   rw[V0,dV (bT _),bB,gX m]
   ring
 have g:(U9 P).card=P.card*b+(P\H).card:=by
   rw[U9,iC (show(P:Set (U0 n)).PairwiseDisjoint id from d')]
   have z:(P\H)=P.filter (λ V=>V∉H):=by ext;simp
   have y:P.card*b=∑ _U∈P,b:=by simp
   have yy:(P\H).card=∑ V∈P,if V∉H then (1:Nat) else 0:=by
     rw[z,<-bv];simp
   rw[y,yy,<-aH]
   apply aX rfl
   intro V hv
   by_cases v:V∈H
   · rw[bA (not_not.mpr v),hO]
     rw[<-hg] at v
     exact(O6 v).2.1
   rw[aZ v]
   exact(O6 ((S1 (u hv)).resolve_left v)).2.1
 have ub:((P\H).card:Real)<=U5 n^530:=by
   have v:=(P3 (aC (dk u (Subset.refl H)))).trans hh
   rw[tiny_pow]
   norm_num
   exact v
 apply dropParams h hk
 · rw[eq,g,dI,ku]
   linarith[V2 (α:=Real) (P\H).card]
 · rw[eq,g,dI,ku]
   linarith
 rw[eq]
 have f:frac (x-1)<=142/1000:=by unfold frac;split_ifs <;> norm_num
 exact e.trans (mulR f (V2 _))
end
section
open Real
variable {M K J c:ℕ} {z w:ℝ}
lemma dual (hc:1<=c)(hs:Saddle M K c z)(kp:0 < (K:Real))(hw:0 < w) :
   M*(log w-log z)<=K*(log (Hpoly c w)-log (Hpoly c z)):=by
 obtain⟨hz,m⟩:=hs
 let p:=distSize c z
 let q:=distSize c w
 have a (i:Nat) :
     i*p i*(log w-log z)-p i*(log (Hpoly c w)-log (Hpoly c z))<=q i-p i:=by
   have b:=probPos hc hz i
   have u:=probPos hc hw i
   have h:=cX (kL u b)
   rw[ko u.ne' b.ne',logDist hc hw,logDist hc hz] at h
   have y:=mulR h b.le
   rw[nI _ 1,bI _ b.ne'] at y
   unfold p q
   linarith only[y]
 have g:=aE (s:=Icc 1 c) λ i _=>a i
 unfold p q at g
 rw[bC,bC,<-sum_mul,<-sum_mul,m,probSum hc hw,probSum hc hz] at g
 have j:=mulL g kp.le
 rw[mB,<-aT (K:Real),gZ _ kp.ne'] at j
 linarith only[j]
lemma compareMeans (hc:1<=c)(hw:0 < w)(hz:0 < z)(le:w<=z)
   (f:Nat->Real) (hf:Monotone f) :
   (∑ i∈Icc 1 c,f i*distSize c w i)<=∑ i∈Icc 1 c,f i*distSize c z i:=by
 let p:=distSize c z
 let q:=distSize c w
 have a (i j:Nat) (h:i<=j):p i*q j<=p j*q i:=by
   have u:=probPos hc hz i
   have v:=probPos hc hz j
   have b:=probPos hc hw i
   have d':=probPos hc hw j
   apply(fD (mul_pos u d') (mul_pos v b)).mp
   rw[fj u.ne' d'.ne',fj v.ne' b.ne',logDist hc hz,logDist hc hz,
     logDist hc hw,logDist hc hw]
   linarith only[ak (sub_nonneg.mpr (P3 h:(i:Real)<=j))
     (sub_nonneg.mpr (gL hw le))]
 have b (i j:Nat):f i*p i*q j+q i*(f j*p j)>=f i*q i*p j+p i*(f j*q j):=by
   rcases jC i j with l|l
   · linarith only[ak (sub_nonneg.mpr (hf l)) (sub_nonneg.mpr (a i j l))]
   linarith only[ak (sub_nonneg.mpr (hf l)) (sub_nonneg.mpr (a j i l))]
 have t:=aE (s:=Icc 1 c) λ i _=>
   aE (s:=Icc 1 c) λ j _=>b i j
 have g:∑ i∈Icc 1 c,q i=1:=probSum hc hw
 have y:∑ i∈Icc 1 c,p i=1:=probSum hc hz
 simp only[aH,<-mul_sum,g,y,mul_one,<-sum_mul,one_mul] at t
 unfold p q at t
 linarith only[t]
lemma toplip (h:Stats n M K c)(u:Stats n M J c)(l:K < J) :
   topCount M K c-topCount M J c<=((J:Real)-K)*c:=by
 have hc:1<=c:=by exact_mod_cast (show(1:Real)<=c by linarith[h.big])
 let z:=zeta M K c
 let w:=zeta M J c
 obtain⟨hz,a⟩:=saddleExists h.big h.low h.high
 obtain⟨hw,b⟩:=saddleExists u.big u.low u.high
 have j:(K:Real) < J:=Nat.cast_lt.mpr l
 have lw:w<=z:=by
   by_contra! he
   have y:=compareMeans hc hz hw he.le (λ i=>i) (λ _ _ h=>P3 h)
   rw[a,b] at y
   exact(div_lt_div_of_pos_left h.mp h.kp j).not_ge y
 let f:=λ i:Nat=>min (i:Real) ((c:Real)-1)
 have eq (z:Real) :
     (∑ i∈Icc 1 c,f i*distSize c z i) =
     (∑ i∈Icc 1 c,(i:Real)*distSize c z i)-distSize c z c:=by
   have q:=aX (s₁:=Icc 1 c) rfl
     (f:=λ i=>f i*distSize c z i)
     (g:=λ i=>(i:Real)*distSize c z i-if i=c then distSize c z i else 0)
     (λ i hi=>by
       by_cases h₀:i=c
       · rw[h₀,aZ rfl]
         unfold f
         rw[mM (by linarith)]
         ring
       have a':i+1<=c:=by have:=(mem_Icc.mp hi).2;omega
       have y:(i:Real)+1<=c:=by exact_mod_cast a'
       unfold f
       rw[bA h₀,sub_zero,min_eq_left (by linarith)])
   rw[q,bC,sum_ite_eq',aZ (mem_Icc.mpr ⟨hc,le_refl c⟩)]
 have g:=compareMeans hc hw hz lw f (λ _ _ e=>min_le_min (P3 e) le_rfl)
 rw[eq,eq,a,b] at g
 have v:J*((M:Real)/J)=M:=gZ _ u.kp.ne'
 have y:K*((M:Real)/K)=M:=gZ _ h.kp.ne'
 unfold topCount
 linarith only[v,y,mulL g h.kp.le,
   ak (sub_nonneg.mpr j.le) (probPos hc hw c).le,
   mulL (show(M:Real)/J<=c by linarith[u.high]) (sub_nonneg.mpr j.le)]
lemma polyBound (h:Stats n M K c):log (Hpoly c (zeta M K c))<=5*(c:Real)^2:=by
 obtain⟨hz,a⟩:=saddleExists h.big h.low h.high
 change meanSize c _=_ at a
 have co:1<=c:=by exact_mod_cast (show(1:Real)<=c by linarith[h.big])
 have g:=(envelope h.big hz (h.low.trans_eq a.symm) (a.trans_le h.high)).2
   c (mem_Icc.mpr ⟨co,le_rfl⟩) (by linarith)
 dsimp only at g
 rw[logDist co hz] at g
 have w:=zUpper h.big hz (a.trans_le h.high)
 have i:=log_le_self (V2 c)
 have e:=lA (show(1:Real)<=c.factorial by exact_mod_cast Nat.factorial_pos _)
 have u:log (zeta M K c)<=4*c:=by
   nlinarith only[i,w,hI,V2 (α:=Real) c]
 nlinarith only[g,i,e,h.big,mulL u (V2 c),
   ak (show 0<=d c by unfold d;positivity) (show 0<=log 2 by linarith[gG])]
lemma scorelip (h:Stats n M K c)(u:Stats n M J c)(l:K < J) :
   S M J c-S M K c<=((J:Real)-K)*(1+5*(c:Real)^2):=by
 have co:1<=c:=by exact_mod_cast (show(1:Real)<=c by linarith[h.big])
 have hz:=saddleExists h.big h.low h.high
 have hw:=saddleExists u.big u.low u.high
 have j:=dual co hw u.kp hz.1
 have y:(K:Real)<=J:=P3 l.le
 have q:=lA (show(1:Real)<=K by exact_mod_cast P6 h.kp)
 have a:=bk y (gL h.kp y) q u.kp.le
 unfold S
 linarith only[j,a,mulL (polyBound h) (sub_nonneg.mpr y)]
end
section
open Real
variable {M K J b k l:ℕ} {x:ℝ}
lemma scaledLip (hr:U4 n b x)(p:Params n M K (b-1))(q:Params n M J (b-1))
   (lt:K < J) (le:(J:Real)<=K+1+U6 n (1/100)) :
   S M J (b-1)<=S M K (b-1)+bigT n ∧
   Dscore n M J (b-1)<=Dscore n M K (b-1)+thinT n:=by
 have h:=stats hr.big p
 have u:=stats hr.big q
 obtain⟨nn,hb,_,_,z,_,v⟩:=nuSize hr
 let c:=b-1
 let t:=U5 n
 have g:1000<=t:=hr.small.2.2.2
 have t₁:1<=t:=by linarith
 have ct:(c:Real)<=t:=(P3 (cJ _ _)).trans hr.small.2.1
 have e:U6 n (1/100)=t^10:=by unfold t;rw[tiny_pow];norm_num
 have r:(J:Real)-K<=2*t^10:=by linarith only[le,e,fW (n:=10) t₁]
 have a:S M J c-S M K c<=12*t^12:=by
   have f:1+5*(c:Real)^2<=6*t^2:=by
     linarith only[powL (V2 _) ct 2,fW (n:=2) t₁]
   refine(scorelip h u lt).trans ((bk r f (by positivity) (by positivity)).trans ?_)
   exact gN (by ring)
 have s:topCount M K c-topCount M J c<=2*t^11:=by
   refine(toplip h u lt).trans ((bk r ct (by positivity) (by positivity)).trans ?_)
   exact gN (by ring)
 have tp {j:Nat} (w:Stats n M j c) :
     0<=topCount M j c∧topCount M j c<=n:=by
   have hz:=(saddleExists w.big w.low w.high).1
   have ci:c∈Icc 1 c:=mem_Icc.mpr ⟨by unfold c;omega,le_rfl⟩
   have g':1<=(M:Real)/j:=by linarith[w.low,w.big]
   exact⟨ak w.kp.le (probPos (mem_Icc.mp ci).1 hz c).le,
     (eT w.kp.le (probMax hz ci)).trans
      (((one_le_div w.kp).mp g').trans w.ml)⟩
 have v₁:(n:Real)<=2*t^2*nu n c:=
   (gy (V2 n) z).trans v
 have v₂:0 < nu n c:=pos_of_mul_pos_right
   ((by linarith:(0:Real) < n).trans_le v₁) (by positivity)
 have j:(topCount M K c)^2/(2*nu n c)-(topCount M J c)^2/(2*nu n c)<=4*t^13:=by
   rw[<-sub_div,bW (by positivity),show(topCount M K c)^2-(topCount M J c)^2 =
     (topCount M K c-topCount M J c)*(topCount M K c+topCount M J c) by ring]
   have w:=add_le_add (tp h).2 (tp u).2
   have m:topCount M K c+topCount M J c<=4*t^2*nu n c:=by linarith only[w,v₁]
   refine(bk s m (add_nonneg (tp h).1 (tp u).1) (by positivity)).trans ?_
   exact gN (by ring)
 have w:16*t^13<=t^14:=by
   rw[pow_succ' t 13]
   exact mulR (by linarith) (by positivity)
 have y:=powR t₁ (by decide:12<=13)
 have f:bigT n=t^210:=by unfold t bigT;rw[tiny_pow];norm_num
 have o:thinT n=t^250:=by unfold t thinT;rw[tiny_pow];norm_num
 change S M J c<=S M K c+bigT n∧Dscore n M J c<=Dscore n M K c+thinT n
 rw[f,o,Dscore,Dscore]
 constructor
 · linarith only[a,w,y,powR t₁ (by decide:14<=210),show 0<=t^13 by positivity]
 linarith only[a,j,w,y,powR t₁ (by decide:14<=250)]
section
open Real
variable {b M m K k:ℕ} {x:ℝ}
lemma edgeProb (h:Stats n m k (b-1))(hb:2<=b) :
   -(60*log b)<=log (distSize (b-1) (zeta m k (b-1)) b):=by
 obtain⟨hz,a⟩:=saddleExists h.big h.low h.high
 change meanSize _ _=_ at a
 have co:1<=b-1:=by omega
 have g:=(envelope h.big hz (h.low.trans_eq a.symm) (a.trans_le h.high)).2
   _ (mem_Icc.mpr ⟨co,le_rfl⟩) (by linarith)
 dsimp only at g
 have w:=(zLower h.big hz (h.low.trans_eq a.symm)).1
 have e:=logStep co hz (b-1)
 have j:((b-1:Nat):Real)+1=b:=by exact_mod_cast Nat.sub_add_cancel (by omega:1<=b)
 rw[Nat.sub_add_cancel (by omega:1<=b),j] at e
 have p:0 < ((b-1:Nat):Real):=P7 co
 have y:=gL p (P3 (cJ b 1))
 linarith only[e,g,w,y,logc h.big]
lemma chooseLog (h:U4 n b x) :
   b*log n-d b*log 2-log (b.factorial:Real)<=x*log n+1:=by
 obtain⟨nn,hb,q,_,p,_,_⟩:=nuSize h
 have bn:b<=n:=by exact_mod_cast (show(b:Real)<=n by linarith)
 have np:0 < (n:Real):=by linarith
 let u:=((n+1-b:Nat):Real)
 have up:0 < u:=P7 (by omega)
 have t:=cX (kL np up)
 rw[ko np.ne' up.ne'] at t
 have v:=h.small.2.2.2
 have r:(b:Real)^2<=u:=by
   have y:=powR (by linarith:1<=U5 n) (by decide:3<=1000)
   rw[tiny_pow n 1000] at y
   norm_num[U6] at y
   unfold u
   rw[gX (by omega),nB]
   linarith only[powL (V2 b) h.small.2.1 2,q,y,
     mulR v (bH (U5 n)),nn]
 have d':b*(log n-log u)<=1:=by
   refine(mulL t (V2 _)).trans ?_
   apply cancelR _ up
   rw[aT,nI,bI _ up.ne']
   unfold u at *
   rw[gX (by omega),nB] at r ⊢
   linarith only[r,V2 (α:=Real) b]
 have i:=gL (kL (jE up b) (P7 (Nat.factorial_pos _)))
   (Nat.pow_le_choose b n)
 rw[ko (jE up b).ne' (by positivity),hL] at i
 have j:=congrArg log h.mean
 unfold nu U6 at j
 rw[fj (P7 (fF bn)).ne' (by positivity),
   eX (by norm_num),eX np] at j
 linarith only[d',i,j]
lemma terminal (s:Stats n M K (b-1))(p:Stats n m k (b-1))
   (hb:2<=b) (e:m+b=M) (f:k+1=K) :
   topCount m k (b-1)<=topCount M K (b-1):=by
 have co:1<=b-1:=by omega
 obtain⟨hz,hz'⟩:=saddleExists s.big s.low s.high
 obtain⟨hw,hw'⟩:=saddleExists p.big p.low p.high
 have u:(K:Real)=k+1:=by exact_mod_cast f.symm
 have v:(M:Real)=m+b:=by exact_mod_cast e.symm
 have r:(m:Real)/k < M/(K:Real):=by
   rw[div_lt_div_iff₀ p.kp s.kp,u,v]
   have z:=(bW p.kp).mp p.high
   rw[gX (by omega:1<=b),kj] at z
   linarith only[z,p.kp]
 have l:zeta m k (b-1)<=zeta M K (b-1):=by
   by_contra! a
   have y:=compareMeans co hz hw a.le (λ i=>i) (λ _ _ h=>P3 h)
   rw[hz',hw'] at y
   exact r.not_ge y
 let F:Nat->Real:=λ i=>if b-1<=i then 1 else 0
 have hf:Monotone F:=by
   intro i j h
   unfold F
   split_ifs <;> norm_num
   omega
 have a (z:Real):(∑ i∈Icc 1 (b-1),F i*distSize (b-1) z i)=distSize (b-1) z (b-1):=by
   rw[sum_eq_single_of_mem (b-1) (mem_Icc.mpr ⟨co,le_rfl⟩)]
   · simp only[F,aZ (le_refl _),one_mul]
   intro i hi hn
   have:=(mem_Icc.mp hi).2
   simp only[F,bA (show ¬ b-1<=i by omega),eL]
 have d':=compareMeans co hw hz l F hf
 rw[a,a] at d'
 exact bk (by linarith only[u]) d' (probPos co hw _).le s.kp.le
lemma gain (h:U4 n b x)(hx:x<=996/1000)
   (s:Params n M K (b-1)) (p:Params n m k (b-1))
   (e:m+b=M) (f:k+1=K) :
   Dscore n M K (b-1)+log n/500<=Dscore n m k (b-1):=by
 have sm:=stats h.big s
 have pm:=stats h.big p
 obtain⟨nn,hb,_,_,_,_,_⟩:=nuSize h
 have co:1<=b-1:=by omega
 have v:(M:Real)=m+b:=by exact_mod_cast e.symm
 have u:(K:Real)=k+1:=by exact_mod_cast f.symm
 have kp:1<=(k:Real):=by exact_mod_cast P6 pm.kp
 have ml:(M:Real)*log M-M-(m*log m-m)<=b*log n:=by
   have a:=cX (kL sm.mp pm.mp)
   rw[ko sm.mp.ne' pm.mp.ne'] at a
   have l:=mulR a pm.mp.le
   rw[nI,nI,bI _ pm.mp.ne'] at l
   linarith only[l,v,congrArg (λ t:Real=>t*log M) v,
     mulL (gL sm.mp sm.ml) (V2 b)]
 have kl:log k+k*log k<=K*log K:=by
   rw[<-one_add_mul]
   exact bk (by linarith) (gL pm.kp (by linarith)) (lA kp) sm.kp.le
 have kb:(n:Real)<=2*(b*k:Real):=by
   have a:85*(n:Real)<=100*m:=by exact_mod_cast p.1
   have c:((b-1:Nat):Real)<=b:=P3 (cJ _ _)
   have j:=(bW pm.kp).mp (pm.high.trans (show((b-1:Nat):Real)-1<=b by linarith))
   linarith only[j,a,nn]
 have g:=gL (by linarith:(0:Real) < n) kb
 have bp:0 < (b:Real):=by exact_mod_cast (by omega:0 < b)
 rw[fj (by norm_num) (mul_pos bp pm.kp).ne',fj bp.ne' pm.kp.ne'] at g
 obtain⟨ll,lu,lo,_⟩:=largeScale h.big
 have lb:=gL bp (h.bL.2.trans (by linarith:20001/10000*L n<=3*L n))
 rw[fj (by norm_num) (by linarith)] at lb
 obtain⟨hz,_⟩:=saddleExists sm.big sm.low sm.high
 have hw:=saddleExists pm.big pm.low pm.high
 have dual':=dual co (saddleExists sm.big sm.low sm.high) sm.kp hw.1
 have w:=edgeProb pm hb
 rw[logDist co hw.1] at w
 have se:S M K (b-1)+log n/500<=S m k (b-1):=by
   unfold S
   have vu:(M:Real)*log (zeta m k (b-1))=(m+b:Real)*log (zeta m k (b-1)):=by rw[v]
   have vv:=congrArg (λ t:Real=>t*log (Hpoly (b-1) (zeta m k (b-1)))) u
   linarith only[ml,kl,u,g,hI,lb,lo,lu,h.big,log_le_self (by norm_num:(0:Real)<=3),
     w,dual',vu,vv,chooseLog h,mulR hx (show 0<=log n by linarith[h.big])]
 have y:=powL (ak pm.kp.le (probPos co hw.1 _).le) (terminal sm pm hb e f) 2
 have j:=div_le_div_of_nonneg_right y (show 0<=2*nu n (b-1) by unfold nu;positivity)
 unfold Dscore topCount
 unfold topCount at j
 linarith only[j,se]
end
section
open Real
variable {H:Fam n} {b j k:ℕ} {x:ℝ}
def isolated (H:Fam n):=H.filter fun U=>¬1 < (component H U).card
lemma extendBound (H:U2 n)(j:Nat) :
   (matchings H j).card*((isolated H).card-j)<=(matchings H (j+1)).card*H.card:=by
 let D:=matchings H j
 let A:=λ P:U2 n=>isolated H\P
 let S:=(D×ˢH).filter (λ x=>x.2∈A x.1)
 have sub (P):A P⊆H:=aO.trans (aJ _ _)
 have eq:S.card=∑ P∈D,(A P).card:=by
   have m:lX Prod.fst (S:Set (U2 n×U0 n)) ↑D:=
     λ _ hx=>(S7 (O6 hx).1).1
   rw[card_eq_sum_card_fiberwise m]
   refine aX rfl λ P hp=>?_
   have e:S.filter (λ x=>x.1=P)={P}×ˢA P:=by
     ext ⟨Q,V⟩
     simp[S]
     have a:V∈A P->V∈H:=@sub P V
     grind
   rw[e,iT,gj,one_mul]
 have l:D.card*((isolated H).card-j)<=S.card:=by
   rw[eq,<-smul_eq_mul,<-sum_const]
   apply aE
   intro P hp
   rw[<-(O6 hp).2.1]
   exact le_card_sdiff _ _
 have e (U:U0 n) (hu:U∈isolated H) (V:U0 n) (hv:V∈H) (d':U≠V) :
     Disjoint U V:=by
   by_contra nd
   obtain⟨u,h'⟩:=O6 hu
   have z:¬Disjoint U V:=nd
   have m:({U,V}:U2 n)⊆component H U:=
     iH (O7 ⟨u,Relation.ReflTransGen.refl⟩)
       (S6 (O7 ⟨hv,Relation.ReflTransGen.single ⟨u,hv,z⟩⟩))
   have q:=aC m
   rw[kZ d'] at q
   exact h' q
 let f:=λ x:U2 n×U0 n=>(insert x.2 x.1,x.2)
 refine l.trans (aM (lI f ?_ ?_) (iT (matchings H (j+1)) H).le)
 · rintro⟨P,U⟩ hx
   obtain⟨d',y⟩:=O6 hx
   obtain⟨a,w⟩:=S7 d'
   obtain⟨v,z,g⟩:=O6 a
   obtain⟨i,o⟩:=P0 y
   have m:=R8 v
   refine S8 ⟨O7 ⟨R9 (iH w m),?_,?_⟩,w⟩
   · exact(dR o).trans (congrArg Nat.succ z)
   intro B hB C hC d
   rcases T6 hB with rfl|u <;> rcases T6 hC with rfl|v
   · exact False.elim (d rfl)
   · exact e _ i _ (m v) d
   · exact(e _ i _ (m u) d.symm).symm
   exact g u v d
 · rintro⟨P,U⟩ hp ⟨Q,V⟩ hq e
   obtain⟨a,rfl⟩:=Prod.mk.inj e
   have x:U∉P:=(P0 (O6 hp).2).2
   have y:U∉Q:=(P0 (O6 hq).2).2
   have j':=congrArg (λ D:U2 n=>D.erase U) a
   simp only[erase_insert x,erase_insert y] at j'
   exact Prod.ext j' rfl
lemma moreMatch (h:U4 n b x)(u:typical n b H)(hj:j∈maxSet H)
   (z:2*nu n b*U6 n (-1/750) < ((H.card-j:Nat):Real)) :
   j+1∈maxSet H ∧
   log (matchings H j).card < log (matchings H (j+1)).card+log n/500:=by
 have a:=(O6 hj).2
 have g:j<=H.card:=Nat.lt_succ_iff.mp (S3 (O6 hj).1)
 rw[gX g] at z
 have nn:=(nuSize h).1
 have np:0 < (n:Real):=by linarith
 have w:0 < U6 n (-1/750):=jX np _
 have p:0 < nu n b:=zero_lt_one.trans_le (nuSize h).2.2.2.2.1
 have y:=u.2.trans (mulL (show U6 n (-2/1000)<=U6 n (-1/750) from
   expInc (by linarith) (by norm_num)) p.le)
 have i:num H (λ U=>1 < (component H U).card)+(isolated H).card=(H.card:Real):=by
   have e:((isolated H).card:Real)=num H (λ U=>¬ 1 < (component H U).card):=by
     unfold isolated num
     congr 2
     ext U
     simp
   rw[e,L7,L7,<-aH]
   convert sum_const (s:=H) (1:Real) using 1
   · apply aX rfl
     intro U _
     by_cases q:1 < (component H U).card <;> simp[q]
   simp
 have o:nu n b*U6 n (-1/750) < ((isolated H).card:Real)-j:=by linarith only[i,z,y]
 have l:j < H.card:=Nat.cast_lt.mp (by linarith[show 0 < 2*nu n b*U6 n (-1/750) by positivity]
   : (j:Real) < H.card)
 have q:j<=(isolated H).card:=P2
   (by linarith only[o,mul_pos p w]:(j:Real)<=(isolated H).card)
 have d':0 < ((matchings H j).card:Real):=P7 (P9 a)
 have e:=(aB (α:=Real)).mpr (extendBound H j)
 rw[ku,ku,gX q] at e
 have r:(matchings H j).card*U6 n (-1/750) < 2*((matchings H (j+1)).card:Real):=by
   apply lt_of_mul_lt_mul_left _ p.le
   linarith only[e,mul_lt_mul_of_pos_left o d',
     mulL u.1.1 (V2 (matchings H (j+1)).card)]
 have d₂:0 < ((matchings H (j+1)).card:Real):=by linarith only[mul_pos d' w,r]
 refine⟨O7 ⟨S4 (by omega),P8 (P6 d₂)⟩,?_⟩
 have m:=log_lt_log (mul_pos d' w) r
 rw[fj d'.ne' w.ne',fj (by norm_num) d₂.ne',U6,eX np] at m
 linarith only[m,h.big,hI]
lemma bestMatching (h:U4 n b x)(hx:x<=996/1000)(hk:Base n k)
   (u:typical n b H) :
   ∃ j,j∈maxSet H∧value b k H j=sparseD b k H ∧
     ((H.card-j:Nat):Real)<=2*nu n b*U6 n (-1/750):=by
 have t:(maxSet H).Nonempty:=by
   refine⟨0,O7 ⟨S4 (by omega),∅,?_⟩⟩
   simp[matchings,disj]
 obtain⟨j,hj,e⟩:=exists_max_image _ (value b k H) t
 refine⟨j,hj,?_,?_⟩
 · rw[sparseD,dif_pos t]
   exact le_antisymm (le_sup' _ hj) (sup'_le _ _ e)
 by_contra! r
 obtain⟨l,i⟩:=moreMatch h u hj r
 have v:=afterSparse h hx (fromBase hk) u hj
 have y:=afterSparse h hx (fromBase hk) u l
 have g:=y.1
 have q:=y.2.2.1
 have np:0 < n:=P6 (by linarith only[(nuSize h).1]:(0:Real) < n)
 rw[Nat.mul_add,Nat.mul_one] at g
 have m:=gain h hx v y (by rw[Nat.mul_add,Nat.mul_one];omega) (by omega)
 have z:=e _ l
 unfold value at z
 linarith only[m,z,i]
end
section
open Real
variable {H J:Fam n} {b j k:ℕ} {x:ℝ}
lemma valUpper {i:Nat}(z:j∈maxSet H)(w:(matchings H j).card<=(matchings J i).card)
   (b k:Nat):Dscore n (n-b*i) (k-i) (b-1)+log (matchings H j).card<=sparseD b k J:=by
 have p:=P9 (O6 z).2
 have a:=P8 (p.trans_le w)
 have h:i∈maxSet J:=by
   obtain⟨D,hD⟩:=a
   obtain⟨q,e,_⟩:=O6 hD
   exact O7 ⟨S4 (by have:=aC (R8 q);omega),⟨D,hD⟩⟩
 rw[sparseD,dif_pos (show(maxSet J).Nonempty from ⟨i,h⟩)]
 exact aM (show _<=value b k J i from add_le_add le_rfl
   (gL (P7 p) (P3 w))) (le_sup' _ h)
lemma sparseMono (b k:Nat)(h:H⊆J):sparseD b k H<=sparseD b k J:=by
 have t:(maxSet H).Nonempty:=by
   refine⟨0,O7 ⟨S4 (by omega),∅,?_⟩⟩
   simp[matchings,disj]
 rw[sparseD,dif_pos t]
 refine sup'_le t _ λ j hj=>valUpper (J:=J) (i:=j) hj (aC ?_) b k
 intro P hp
 obtain⟨q,p⟩:=O6 hp
 exact O7 ⟨R9 ((R8 q).trans h),p⟩
lemma sparseUp (h:U4 n b x)(hx:x<=996/1000)(hk:Base n k)
   (t:typical n b H) {U:U0 n} (c:U.card=b) (d':Disjoint U (U9 H)) :
   sparseD b k H+1<=sparseD b k (insert U H):=by
 obtain⟨j,w,e,_⟩:=bestMatching h hx hk t
 have z (V) (hv:V∈H):Disjoint U V:=
   d'.mono_right (gQ id hv)
 have a:U∉H:=by
   intro u
   have:=z U u
   have l:=(nuSize h).2.1
   simp at this
   simp[this] at c
   omega
 have r:(matchings H j).card<=(matchings (insert U H) (j+1)).card:=by
   have s:∀ P∈matchings H j,P⊆H:=λ P hp=>
     R8 (O6 hp).1
   apply lI (λ P=>insert U P)
   · intro P hp
     obtain⟨_,l,g⟩:=O6 hp
     refine O7 ⟨R9 (insert_subset_insert U (s P hp)),?_,?_⟩
     · rw[dR (λ u=>a (s P hp u)),l]
     intro B hB C hC d
     rcases T6 hB with rfl|u <;> rcases T6 hC with rfl|v
     · exact False.elim (d rfl)
     · exact z _ (s P hp v)
     · exact(z _ (s P hp u)).symm
     exact g u v d
   intro P hp Q hq eq
   have m:=congrArg (λ D:U2 n=>D.erase U) eq
   simpa only[erase_insert (show U∉P from λ u=>a (s P hp u)),
     erase_insert (show U∉Q from λ u=>a (s Q hq u))] using m
 have v:=afterSparse h hx (fromBase hk) t w
 have y:=afterMore (j:=j+1) h hx (fromBase hk) t (S3 (O6 w).1)
 have g:=y.1
 have q:=y.2.2.1
 have np:0 < n:=P6 (by linarith only[(nuSize h).1]:(0:Real) < n)
 rw[Nat.mul_add,Nat.mul_one] at g
 have m:=gain h hx v y (by rw[Nat.mul_add,Nat.mul_one];omega) (by omega)
 unfold value at e
 linarith only[m,e,h.big,valUpper w r b k]
def Middle (b k:ℕ) (H:Fam n):=
 typical n b H∧-2*thinT n<=sparseD b k H∧sparseD b k H < thinT n
def ramp (b k:ℕ) (H:Fam n):=
 min (4*thinT n) (max 0 (sparseD b k H+2*thinT n))
def universeB (n b:ℕ):=(univ:Block n).powersetCard b
lemma rise (h:U4 n b x)(hx:x<=996/1000)(hk:Base n k)(H:U2 n) :
   ((universeB n b).card:Real)*(if Middle b k H then 1 else 0) <=
     2*∑ U∈universeB n b,(ramp b k (insert U H)-ramp b k H):=by
 have r (U):0<=ramp b k (insert U H)-ramp b k H:=by
   unfold ramp
   exact sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl
     (add_le_add (sparseMono b k (subset_insert _ _)) le_rfl)))
 split
 case isFalse=>rw[ei];exact ak (by norm_num) (sum_nonneg λ U _=>r U)
 case isTrue m=>
   obtain⟨u,l,g⟩:=m
   have nn:=(nuSize h).1
   have v:=(L40_s6 u.1 (Subset.refl H)).trans
     (bk u.1.1 h.small.2.1 (by positivity) (by unfold nu;positivity))
   have y:=bk v h.small.2.1 (by positivity)
     (by unfold nu U5 U6;positivity)
   have a:=L40_s3 (R:=univ) (t:=b) (U9 H) (l:=1) (by rw[bB];exact_mod_cast (show 1<=(n:Real) by linarith)) (show(0:Real)<=1/2 by norm_num) (by
       rw[bB,kA]
       linarith only[y,thinBudget h hx,V2 (α:=Real) n])
   have q:1<=thinT n:=one_le_rpow (by linarith) (by norm_num)
   have z:(∑ _∈universeB n b,(1:Real)) <=
       (∑ U∈universeB n b,if 1<=(U∩U9 H).card then (1:Real) else 0) +
       ∑ U∈universeB n b,(ramp b k (insert U H)-ramp b k H):=by
     rw[<-aH]
     apply aE
     intro U hU
     split
     · exact bJ (r U)
     next nd=>
       have d':=aQ.mpr (gx.mp
         (show(U∩U9 H).card=0 by omega))
       have p:=sparseUp h hx hk u (O8 hU).2 d'
       rw[zero_add,ramp,ramp,max_eq_right (by linarith only[l]:0<=sparseD b k H+2*thinT n),
         mM (by linarith only[g,q]:sparseD b k H+2*thinT n<=4*thinT n)]
       apply le_sub_iff_add_le.mpr
       exact le_min (by linarith) (le_max_of_le_right (by linarith))
   rw[sum_const,aD,mul_one] at z
   unfold universeB at z ⊢
   rw[jO] at a
   linarith only[a,z]
def coin (b:ℕ):=(2:ℝ)^(-d b)
lemma μeq (n b:Nat):((universeB n b).card:Real)*coin b=nu n b:=by
 simp[universeB,coin,nu]
lemma famSub (b:Nat)(G:T9 n):U3 b G⊆universeB n b:=
 λ _ hu=>O9 ⟨bT _,(O6 hu).2.1⟩
lemma coinPos (b:Nat):0 < coin b:=by unfold coin;positivity
lemma forcedCard (P:U2 n) :
   (((allG n).filter λ G=>V3 G P).card:Real)=iE (T9 n)*fair (U8 P):=by
 rw[countExp,neg_mul,nh,exp_nat_mul,exp_log (by norm_num),fair,V6,eZ]
lemma coinEq {U:U0 n}(hu:U.card=b):coin b=fair (U7 U):=by
 rw[coin,d,fair,V6,U7,aP,hu,rpow_neg (by norm_num),fH,eZ]
lemma atU {U:U0 n}(hu:U∈universeB n b) :
   ((univ.filter λ G:T9 n=>U∈U3 b G).card:Real)=iE (T9 n)*coin b:=by
 have c:=(O8 hu).2
 rw[coinEq c]
 simpa[allG,V3,U3,c,U8] using forcedCard ({U}:U2 n)
lemma sumInc (n b:Nat)(f:U0 n->T9 n->Real) :
   (∑ U∈universeB n b,∑ G:T9 n with U∈U3 b G,f U G) =
     ∑ G:T9 n,∑ U∈U3 b G,f U G:=by
 simp only[bv]
 rw[fE]
 apply aX rfl
 intro G _
 have e:(universeB n b).filter (λ U=>U∈U3 b G)=U3 b G:=by
   ext U
   simp only[ac,and_iff_right_iff_imp]
   exact λ h=>famSub b G h
 rw[<-bv,e]
lemma meanCount (n b:Nat):(∑ G:T9 n,((U3 b G).card:Real)) =
   iE (T9 n)*nu n b:=by
 have a:=sumInc n b (λ _ _=>1)
 simp only[sum_const,aD,mul_one] at a
 rw[<-a,aX rfl (λ _ hu=>atU hu),sum_const,aD,<-μeq]
 ring
lemma sizeBias (n b:Nat)(F:U2 n->Real)(f:Monotone F)(r:Real)(fr:∀ H,F H<=r) :
   (∑ G:T9 n,coin b*∑ U∈universeB n b,(F (insert U (U3 b G))-F (U3 b G))) <=
     ∑ G:T9 n,(((U3 b G).card:Real)-nu n b)*F (U3 b G):=by
 have a (U:U0 n) (hu:U∈universeB n b) :
     (∑ G:T9 n,coin b*F (insert U (U3 b G))) <=
     ∑ G:T9 n with U∈U3 b G,F (U3 b G):=by
   let s:=univ.filter λ G:T9 n=>U∈U3 b G
   let w:=λ G:T9 n=>r-F (insert U (U3 b G))
   have g:(∑ G∈s,w G)*V6 (U7 U).card<=∑ G:T9 n,w G:=by
     apply flipBound
     · intro G hg
       refine⟨?_,λ _ _=>hR _⟩
       intro V hv
       have p:=(O6 (O6 hg).2).2.2
       obtain⟨u,v⟩:=O8 hv
       exact O7 ⟨O9 ⟨bT _,v⟩,
         λ a ha c hc=>p a (u ha) c (u hc)⟩
     · exact λ _ _=>sub_nonneg.mpr (fr _)
     exact λ _ _ h=>sub_le_sub_left (f (insert_subset_insert U (family_mono h b))) _
   have m:(∑ G∈s,w G)<=coin b*∑ G:T9 n,w G:=by
     rw[coinEq (O8 hu).2,fair,eZ,inv_mul_eq_div]
     exact(dC (by unfold V6;positivity)).mpr g
   have y:(∑ G∈s,w G)=∑ G∈s,(r-F (U3 b G)):=by
     apply aX rfl
     intro G hg
     simp only[w,insert_eq_of_mem (O6 hg).2]
   rw[y] at m
   unfold s w at m
   rw[bC,bC,sum_const,aD,atU hu,sum_const,
     aD,card_univ] at m
   rw[<-mul_sum]
   linarith only[m]
 have d:=aE a
 rw[sumInc n b (λ _ G=>F (U3 b G)),fE] at d
 simp only[sum_const,aD] at d
 simp only[bC,sum_const,aD,mB,nI,<-mul_sum] at d ⊢
 refine sub_le_sub d ?_
 rw[<-μeq]
 apply gN
 ring
def VarOK (n b:ℕ):=
 (∑ G:Graph n,(((family b G).card:ℝ)-nu n b)^2) <=
   Fintype.card (Graph n)*(2*nu n b)
lemma thinMiddle (h:U4 n b x)(hx:x<=996/1000)(hk:Base n k)
   (a:VarOK n b):pr n (λ G=>Middle b k (U3 b G))<=1/80:=by
 let B:=λ G:T9 n=>if Middle b k (U3 b G) then (1:Real) else 0
 have m:0 < nu n b:=by linarith only[(nuSize h).2.2.2.2.1]
 have size (H:U2 n):(1000*ramp b k H)^2<=nu n b:=by
   have nn:=(nuSize h).1
   have y:0<=thinT n:=by unfold thinT U6;positivity
   have t:=h.small.2.2.2
   have d':4000<=U5 n^2:=by nlinarith only[t]
   have r:0<=ramp b k H:=le_min (by linarith) (le_max_left _ _)
   have w:1000*ramp b k H<=thinT n*U5 n^2:=by
     unfold ramp
     linarith only[gC (4*thinT n) (max 0 (sparseD b k H+2*thinT n)),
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
 have g:2000*(∑ G:T9 n,V G*ramp b k (U3 b G)) <=
     (∑ G:T9 n,(V G)^2)+iE (T9 n)*nu n b:=by
   have e:(iE (T9 n):Real)*nu n b=∑ _:T9 n,nu n b:=by simp
   rw[e,mul_sum,<-aH]
   exact aE λ G _=>by
     nlinarith only[size (U3 b G),bH (V G-1000*ramp b k (U3 b G))]
 change (∑ G:T9 n,(V G)^2)<=_ at a
 change num univ (λ G=>Middle b k (U3 b G))/_<=_
 rw[L7]
 apply(bW (by positivity:(0:Real)< iE (T9 n))).mpr
 apply cancelL _ m
 unfold B at r
 linarith only[r,g,a,ak (V2 (α:=Real) (iE (T9 n))) m.le]
variable {l:ℕ} {U:Block n}
def layer (U:Block n) (b l:ℕ):=(universeB n b).filter fun V=>(V∩U).card=l
def condWt (b l:ℕ):=coin b*(2:ℝ)^d l
lemma layerHi (hu:U.card=b)(l:Nat) :
   ((layer U b l).card:Real)<=((b:Real)*n)^(b-l):=by
 have s (V:U0 n) (h:V∈layer U b l):V.card=b∧(V∩U).card=l:=
   ⟨(O8 (O6 h).1).2,(O6 h).2⟩
 have t:(layer U b l).card<=(U.powersetCard (b-l)×ˢ(univ:U0 n).powersetCard (b-l)).card:=by
   apply lI (λ V=>(U\V,V\U))
   · intro V h
     obtain⟨a,e⟩:=s V h
     exact S8 ⟨O9 ⟨aO,
       by rw[card_sdiff,e,hu]⟩,O9 ⟨bT _,
         by rw[card_sdiff,inter_comm,e,a]⟩⟩
   intro V hv W hw e
   obtain⟨a,c⟩:=Prod.mk.inj e
   ext v
   have g:=S9 a v
   have y:=S9 c v
   simp only[ag] at g y
   tauto
 rw[iT,aP,aP,hu,bB] at t
 rw[mX]
 exact_mod_cast t.trans (ig (fd _ _) (fd _ _))
lemma bsmall (h:U4 n b x):(b:Real)<=U6 n (1/10000)∧log b<=log n/10000:=by
 obtain⟨hl,hu,hll,_⟩:=largeScale h.big
 have nn:=(nuSize h).1
 have np:0 < (n:Real):=by linarith
 have bp:0 < (b:Real):=P7 (by have:=(nuSize h).2.1;omega)
 have a:=gL bp (show(b:Real)<=3*L n by linarith[h.bL.2])
 rw[fj (by norm_num) (by linarith)] at a
 have z:log b<=log n/10000:=by
   linarith only[a,hll,hu,h.big,log_le_self (by norm_num:(0:Real)<=3)]
 refine⟨(fD bp (jX np _)).mp ?_,z⟩
 rw[eX np]
 linarith only[z]
lemma boundD (h:U4 n b x)(hl:l<=b) :
   1100*(b:Real)*b<=U6 n (-999/1000)*((n+1-l:Nat):Real):=by
 have nn:=(nuSize h).1
 have np:0 < (n:Real):=by linarith
 have bl:2*(b:Real)<=n:=by linarith[(nuSize h).2.2.1,V2 (α:=Real) b]
 have l':2*l<=n:=Nat.le_trans (eI 2 hl) (by exact_mod_cast bl)
 have w:=(bsmall h).1
 have y:(b:Real)*b*2200<=U5 n:=by
   have z:2200<=U6 n (1/10000):=by linarith[h.bL.1,(largeScale h.big).1]
   have u:=bk (bk w w (by positivity) (by linarith)) z
     (by norm_num) (by unfold U6;positivity)
   refine u.trans ?_
   unfold U5 U6
   rw[<-hN np,<-hN np]
   exact expInc (by linarith) (by norm_num)
 have e:U5 n=U6 n (-999/1000)*n:=by
   unfold U5 U6
   rw[<-rpow_add_one np.ne']
   norm_num
 rw[e] at y
 have c:(n:Real)<=2*((n+1-l:Nat):Real):=by exact_mod_cast (by omega:n<=2*(n+1-l))
 linarith only[y,mulL c (show 0<=U6 n (-999/1000) by unfold U6;positivity)]
lemma layerLo (h:U4 n b x)(hu:U.card=b)(hl:l<=b) :
   ((layer U b l).card:Real)<=(universeB n b).card*U6 n (-999/1000)^l:=by
 have bn:b<=n:=by
   have z:=(nuSize h).2.2.1
   exact_mod_cast (show(b:Real)<=n by linarith[V2 (α:=Real) b])
 have s:=L40_s3 (R:=univ) (t:=b) U (l:=l) (by rw[bB];omega)
   (show 0<=U6 n (-999/1000) by unfold U6;positivity)
   (by rw[hu,bB];linarith only[boundD h hl,bH (b:Real)])
 rw[jM] at s
 exact aM (P3 (aC λ V hv=>
   O7 ⟨(O6 hv).1,(O6 hv).2.ge⟩)) s
lemma leftSlope (h:U4 n b x)(lo:2<=l)(hi:2*l<=b) :
   (l:Real)*(-999/1000*log n)+d l*log 2<=-1993/1000*log n:=by
 have w:=(largeScale h.big).2.2.2.2
 have np:=h.big
 have lp:(2:Real)<=l:=by exact_mod_cast lo
 have z:((l:Real)-1)*log 2<=(l:Real)*log 2:=by linarith only[gG]
 have c:(((l:Real)-1)*log 2)/2-999/1000*log n<=-49/100*log n:=by
   have a:2*(l:Real)<=b:=by exact_mod_cast hi
   linarith only[z,w,mulR (a.trans h.bL.2)
     (show 0<=log 2 by linarith only[gG]),np]
 unfold d
 rw[cG]
 by_cases s:(l:Real)<=5
 · have e:((l:Real)-1)*log 2/2-999/1000*log n<=-997/1000*log n:=by
     linarith only[z,np,mulR s
       (show 0<=log 2 by linarith only[gG]),hI]
   linarith only[np,mulL e (V2 l),
     mulR lp (show 0<=log n by linarith)]
 linarith only[np,mulL c (V2 l),
   mulR (le_of_not_ge s) (show 0<=log n by linarith)]
lemma rightSlope (h:U4 n b x)(lo:b<=2*l)(hi:l < b) :
   ((b:Real)-l)*(log b+log n)+(-d b+d l)*log 2<=-997/1000*log n:=by
 have w:=(largeScale h.big).2.2.2.2
 have np:=h.big
 have bl:(b:Real)<=2*l:=by exact_mod_cast lo
 have u:(l:Real)+1<=b:=by exact_mod_cast hi
 have lp:1<=(b:Real)-l:=by linarith
 have e:=mulR h.bL.1 (show 0<=log 2 by linarith only[gG])
 have c:log b+log n-((b:Real)+l-1)*log 2/2<=-49/100*log n:=by
   linarith only[w,e,(bsmall h).2,np,mulR bl
     (show 0<=log 2 by linarith only[gG]),hI]
 unfold d
 rw[cG,cG]
 by_cases s:(b:Real)-l<=3
 · have a:log b+log n-((b:Real)+l-1)*log 2/2<=-997/1000*log n:=by
     linarith only[w,e,(bsmall h).2,np,mulR s
       (show 0<=log 2 by linarith only[gG]),hI]
   linarith only[np,mulL a (show 0<=(b:Real)-l by linarith),
     mulR lp (show 0<=log n by linarith)]
 linarith only[np,mulL c (show 0<=(b:Real)-l by linarith),
   mulR (le_of_not_ge s) (show 0<=log n by linarith)]
lemma layerCost (h:U4 n b x)(hx:x<=996/1000)(hu:U.card=b)
   (a:2<=l) (y:l < b) :
   (layer U b l).card*condWt b l<=U6 n (-997/1000):=by
 have np:(0:Real) < n:=by linarith only[(nuSize h).1]
 have bp:(0:Real) < b:=P7 (by omega)
 have cp:0<=condWt b l:=by unfold condWt coin;positivity
 rcases jC (2*l) b with u|u
 · refine(mulR (layerLo h hu y.le) cp).trans ?_
   rw[condWt,show((universeB n b).card:Real)*U6 n (-999/1000)^l*(coin b*2^d l) =
     nu n b*U6 n (-999/1000)^l*2^d l by rw[<-μeq];ring,h.mean]
   unfold U6
   apply(fD (by positivity) (by positivity)).mp
   rw[fj (by positivity) (by positivity),fj (by positivity) (by positivity),
     hL,eX np,eX np,eX np,eX (by norm_num:(0:Real)<2)]
   linarith only[leftSlope h a u,mulR hx (by linarith[h.big]:0<=log n)]
 refine(mulR (layerHi hu l) cp).trans ?_
 unfold condWt coin U6
 apply(fD (by positivity) (by positivity)).mp
 rw[fj (by positivity) (by positivity),hL,fj bp.ne' np.ne',
   fj (by positivity) (by positivity),eX np,eX (by norm_num:(0:Real)<2),
   eX (by norm_num:(0:Real)<2),gX y.le]
 linarith only[rightSlope h u y]
def linked (U V:Block n):Prop:=V≠U∧2<=(V∩U).card
def tailB (n b:ℕ):=b*powN n (-997/1000)
lemma layerSum (h:U4 n b x)(hx:x<=996/1000)(hu:U.card=b) :
   (∑ V∈universeB n b with linked U V,condWt b (V∩U).card)<=tailB n b:=by
 have f (V) (hv:V∈(universeB n b).filter (linked U)):(V∩U).card∈Ico 2 b:=by
   obtain⟨q,d',a⟩:=O6 hv
   have y:=(O8 q).2
   refine mem_Ico.mpr ⟨a,jI λ u=>d' ?_⟩
   have v:V∩U=V:=aL aN (by omega)
   exact aL (by rw[<-v];exact cO) (by omega)
 rw[<-hH (g:=λ V=>(V∩U).card) f]
 refine aM (b:=∑ _∈Ico 2 b,U6 n (-997/1000)) (aE λ l hl=>?_) ?_
 · obtain⟨a,y⟩:=mem_Ico.mp hl
   refine aM ?_ (layerCost h hx hu a y)
   rw[<-aD,<-sum_const]
   let S:=(universeB n b).filter (linked U)
   refine aM (b:=∑ _V∈S with (_V∩U).card=l,condWt b l) ?_ ?_
   · exact gN (aX rfl λ V hv=>by rw[(O6 hv).2])
   apply ao
   · intro V hv
     exact O7 ⟨(O6 (O6 hv).1).1,(O6 hv).2⟩
   intros
   unfold condWt coin
   positivity
 rw[sum_const,aD,Nat.card_Ico]
 exact mulR (P3 (cJ _ _)) (by unfold U6;positivity)
lemma pairCard {V:U0 n}(hu:U∈universeB n b)(hv:V∈universeB n b) :
   ((univ.filter λ G:T9 n=>U∈U3 b G∧V∈U3 b G).card:Real) =
     iE (T9 n)*coin b*condWt b (V∩U).card:=by
 have c:=(O8 hu).2
 have d':=(O8 hv).2
 have z:(univ.filter λ G:T9 n=>U∈U3 b G∧V∈U3 b G) =
     (allG n).filter λ G=>V3 G {U,V}:=by
   ext G
   simp[allG,V3,U3,c,d']
 have e:U8 ({U,V}:U2 n)=U7 U∪U7 V:=by simp[U8]
 have a:U7 U∩U7 V=U7 (V∩U):=by
   ext A
   simp only[mem_inter,U7,ah,subset_inter_iff]
   tauto
 have m:=congrArg (Nat.cast (R:=Real)) (card_union_add_card_inter (U7 U) (U7 V))
 rw[a] at m
 simp only[U7,aP,c,d',dI] at m
 rw[z,countExp,e,condWt,coin,d,d]
 simp only[rpow_def_of_pos (by norm_num:(0:Real)<2),<-lB,aT]
 apply congrArg (λ x:Real=>(iE (T9 n):Real)*exp x)
 unfold U7
 linarith only[congrArg (λ q=>q*log 2) m]
def countLinks (P:Block n->Block n->Prop) (H:Fam n):=
 ∑ U∈H,num H (P U)
lemma overPairs (P:U0 n->U0 n->Prop){s:Real}
   (a:∀ U:U0 n,U.card=b ->
     (∑ V∈universeB n b with P U V,condWt b (V∩U).card)<=s) :
   (∑ G:T9 n,countLinks P (U3 b G))<=iE (T9 n)*nu n b*s:=by
 unfold countLinks
 rw[<-sumInc n b (λ U G=>num (U3 b G) (P U))]
 have z:(iE (T9 n):Real)*nu n b*s =
     ∑ _∈universeB n b,iE (T9 n)*coin b*s:=by
   rw[<-μeq,sum_const,aD]
   ring
 rw[z]
 refine aE λ U hu=>aM ?_ (mulL
   (a U (O8 hu).2) (ak (V2 _) (coinPos b).le))
 rw[mul_sum]
 have u (G:T9 n) :
     num (U3 b G) (P U)=∑ V∈universeB n b with P U V,if V∈U3 b G then (1:Real) else 0:=by
   rw[num,jM]
   congr 2
   ext V
   simp only[ac]
   have t:=@famSub n b G V
   tauto
 simp_rw[u]
 rw[fE]
 refine aE λ V hv=>?_
 rw[jM,<-pairCard hu (O6 hv).1]
 exact gN (congrArg (λ s:Finset (T9 n)=>(s.card:Real)) (by ext;simp))
lemma tailSmall (h:U4 n b x)(hx:x<=996/1000) :
   nu n b*tailB n b<=1/10000:=by
 have np:(0:Real)<n:=by linarith only[(nuSize h).1]
 have bp:(0:Real)<b:=P7 (by have:=(nuSize h).2.1;omega)
 rw[tailB,h.mean]
 unfold U6
 apply(fD (by positivity) (by norm_num)).mp
 rw[fj (by positivity) (by positivity),fj bp.ne' (by positivity),
   eX np,eX np,eZ,log_inv]
 linarith only[(bsmall h).2,h.big,mulR hx
   (show 0<=log n by linarith[h.big]),log_le_self (by norm_num:(0:Real)<=10000)]
lemma wtSmall (a:l<=1):condWt b l=coin b:=by
 have:l.choose 2=0:=Nat.choose_eq_zero_of_lt (by omega)
 simp[condWt,d,this]
lemma rowAll (h:U4 n b x)(hx:x<=996/1000)(U:U0 n)(hu:U.card=b) :
   (∑ V∈universeB n b,condWt b (V∩U).card)<=nu n b+2:=by
 have y:tailB n b<=1:=by
   have p:0<=tailB n b:=by unfold tailB U6;positivity
   linarith only[tailSmall h hx,mulR (nuSize h).2.2.2.2.1 p]
 have z:(∑ V∈universeB n b,condWt b (V∩U).card) <=
     ∑ V∈universeB n b,(coin b+(if V=U then 1 else 0) +
       (if linked U V then condWt b (V∩U).card else 0)):=by
   apply aE
   intro V _
   by_cases e:V=U
   · subst V
     have m:condWt b b=1:=by
       rw[condWt,coin,<-hN (by norm_num:(0:Real)<2),neg_add_cancel,rpow_zero]
     simpa[linked,hu,m] using (coinPos b).le
   rw[bA e,hO]
   split
   · exact ej (coinPos b).le
   next l=>
     have u:(V∩U).card<=1:=by by_contra! q;exact l ⟨e,q⟩
     rw[wtSmall u,hO]
 have i:U∈universeB n b:=O9 ⟨bT _,hu⟩
 rw[aH,aH,sum_const,aD,μeq,
   sum_ite_eq' _ U (λ _=>(1:Real)),aZ i,<-bv] at z
 linarith only[z,layerSum h hx hu,y]
lemma variance (h:U4 n b x)(hx:x<=996/1000):VarOK n b:=by
 have a:=overPairs (b:=b) (λ _ _:U0 n=>True) (s:=nu n b+2)
   (λ U hu=>by simpa using rowAll h hx U hu)
 have e (H:U2 n):countLinks (λ _ _=>True) H=(H.card:Real)^2:=by
   simp[countLinks,num,sq]
 simp_rw[e] at a
 unfold VarOK
 simp only[sub_sq,aH,bC,sum_const,aD,card_univ,
   <-sum_mul,<-mul_sum,meanCount]
 linarith only[a]
def nextBlock (b:ℕ) (P:Fam n):=
 (universeB n b).filter fun V=>V∉P∧Disjoint (pairs V) (inside P) ∧
   1<=(V∩unionV P).card
def clump (n b:ℕ):ℕ->Finset (Fam n)
| 0=>(universeB n b).image fun U=>{U}
| j+1=>(clump n b j).biUnion fun P=>(nextBlock b P).image fun V=>insert V P
lemma clumpInfo (j:Nat)(P:U2 n)(p:P∈clump n b j) :
   P⊆universeB n b∧P.card=j+1∧fair (U8 P)=coin b^(j+1):=by
 induction j generalizing P with
 | zero=>
   rw[clump] at p
   obtain⟨V,v,rfl⟩:=Q0 p
   simp[v,U8,coinEq (O8 v).2]
 | succ j ih=>
   rw[clump] at p
   obtain⟨D,d',u⟩:=Q8 p
   obtain⟨V,v,rfl⟩:=Q0 u
   obtain⟨q,z,r,_⟩:=O6 v
   obtain⟨t,a,g⟩:=ih D d'
   refine⟨iH q t,by rw[dR z,a],?_⟩
   have l:U8 (insert V D)=U7 V∪U8 D:=by simp[U8]
   rw[l,iK,<-g,coinEq (O8 q).2]
   unfold fair V6
   rw[card_union_of_disjoint r,pow_add]
   ring
lemma stepSize (h:U4 n b x){P:U2 n}(pc:P.card<=1100)(ps:P⊆universeB n b) :
   ((nextBlock b P).card:Real)<=(universeB n b).card*U6 n (-999/1000):=by
 have t:(U9 P).card<=1100*b:=by
   refine ek.trans ?_
   have i:∑ V∈P,V.card=P.card*b:=by
     rw[<-smul_eq_mul,<-sum_const]
     exact aX rfl λ V hv=>(O8 (ps hv)).2
   exact i.le.trans (lM _ pc)
 have u:=(aB (α:=Real)).mpr t
 push_cast at u
 have hn:1<=n:=by exact_mod_cast (show(1:Real)<=n by linarith only[(nuSize h).1])
 have l:=L40_s3 (R:=univ) (t:=b) (U9 P) (l:=1) (by rw[bB];exact hn)
   (show 0<=U6 n (-999/1000) by unfold U6;positivity) (by
     rw[bB]
     exact(mulR u (V2 b)).trans
       (boundD h (by have:=(nuSize h).2.1;omega)))
 rw[jM,jO] at l
 exact aM (P3 (aC λ V hv=>
   O7 ⟨(O6 hv).1,(O6 hv).2.2.2⟩)) l
lemma clumpCount (h:U4 n b x)(hx:x<=996/1000)(j:Nat)(j':j<=1100) :
   (clump n b j).card*coin b^(j+1)<=nu n b*U6 n (-3/1000)^j:=by
 have np:0 < (n:Real):=by linarith only[(nuSize h).1]
 have e:nu n b*U6 n (-999/1000)<=U6 n (-3/1000):=by
   rw[h.mean]
   unfold U6
   rw[<-hN np]
   exact expInc (by linarith only[(nuSize h).1]) (by linarith)
 induction j with
 | zero=>
   rw[clump,pow_zero,mul_one,jO,<-μeq]
   exact mulR (P3 iX) (coinPos b).le
 | succ j ih=>
   have u:((clump n b (j+1)).card:Real) <=
       (clump n b j).card*((universeB n b).card*U6 n (-999/1000)):=by
     rw[clump,<-aD,<-sum_const]
     refine aM (P3 ek) ?_
     rw[fu]
     refine aE λ P hp=>?_
     obtain⟨q,v,_⟩:=clumpInfo j P hp
     exact(P3 iX).trans (stepSize h (by omega) q)
   have d':=(coinPos b).le
   refine(mulR u (iL d' _)).trans ?_
   have l:=bk (ih (by omega)) e (by unfold nu U6;positivity) (by unfold nu U6;positivity)
   rw[iK _ (j+1),iK (U6 n (-3/1000))]
   rw[<-μeq] at l ⊢
   linarith only[l]
def longChain (b j:ℕ) (H:Fam n):=∃ P∈clump n b j,P⊆H
lemma clumpProb (j:Nat)(je:j=400)(h:U4 n b x)(hx:x<=996/1000) :
   pr n (λ G=>longChain b j (U3 b G))<=1/10000:=by
 let s:=clump n b j
 have e:(s.card:Real)*coin b^(j+1)<=1/10000:=by
   refine aM (clumpCount h hx _ (by omega)) ?_
   rw[h.mean]
   have np:0 < (n:Real):=by linarith only[(nuSize h).1]
   unfold U6
   rw[<-rpow_mul_natCast np.le,<-hN np]
   apply(fD (by positivity) (by norm_num)).mp
   rw[eX np,eZ,log_inv]
   rw[show(j:Real)=400 by exact_mod_cast je]
   linarith only[mulR hx (show 0<=log n by linarith[h.big]),
     h.big,log_le_self (by norm_num:(0:Real)<=10000)]
 let t:=λ P:U2 n=>(allG n).filter λ G=>V3 G P
 have sub:(univ.filter λ G:T9 n=>longChain b j (U3 b G))⊆s.biUnion t:=by
   intro G hg
   obtain⟨P,hp,u⟩:=(O6 hg).2
   exact Q9 ⟨P,hp,O7 ⟨hR _,λ V hv=>
     (O6 (u hv)).2.2⟩⟩
 apply(bW (by positivity:(0:Real)< iE (T9 n))).mpr
 refine aM (P3 ((aC sub).trans ek)) ?_
 rw[fu]
 have g:(∑ P∈s,((t P).card:Real)) =
     ∑ _∈s,iE (T9 n)*coin b^(j+1):=
   aX rfl λ P hp=>by unfold t;rw[forcedCard,(clumpInfo _ P hp).2.2]
 rw[g,sum_const,aD]
 linarith only[mulR e (V2 (iE (T9 n)))]
lemma outside {P:U2 n}(u:U∈P)(z:P.card < (component H U).card) :
   ∃ V∈H,V∉P∧1<=(V∩U9 P).card:=by
 by_contra! e
 have a:component H U⊆P:=by
   intro V hv
   have g:=(O6 hv).2
   clear hv
   induction g with
   | refl=>exact u
   | @tail V W t r ih=>
     by_contra l
     obtain⟨_,w,y⟩:=r
     have d':Disjoint W (U9 P):=aQ.mpr
       (gx.mp (by have:=e W w l;omega))
     exact y (d'.mono_right (gQ id ih)).symm
 exact z.not_ge (aC a)
def Separate (H:Fam n):=∀ U∈H,∀ V∈H,U≠V->(U∩V).card<=1
lemma foundClump (m:Nat)(me:m=400)(a:H⊆universeB n b)(d':Separate H)(u:U∈H)
   (z:1100 < (component H U).card):longChain b m H:=by
 have s (j:Nat) (hj:j<=400):∃ P∈clump n b j,U∈P∧P⊆H:=by
   induction j with
   | zero=>
     rw[clump]
     exact⟨{U},Q1 ⟨U,a u,rfl⟩,jy _,S6 u⟩
   | succ j ih=>
     obtain⟨P,p,t,r⟩:=ih (by omega)
     have l:=(clumpInfo _ _ p).2.1
     obtain⟨V,v,y,w⟩:=outside (H:=H) t (by omega)
     have m:Disjoint (U7 V) (U8 P):=by
       apply Q7
       intro D hd he
       obtain⟨C,g,f⟩:=Q8 he
       have eq:=(O8 hd).2
       have c:=aC (subset_inter (O8 hd).1 (O8 f).1)
       have:=d' V v C (r g) (λ e=>y (e.symm ▸ g))
       omega
     rw[clump]
     exact⟨insert V P,Q9 ⟨P,p,Q1
       ⟨V,O7 ⟨a v,y,m,w⟩,rfl⟩⟩,mem_insert_of_mem t,iH v r⟩
 obtain⟨P,p,_,q⟩:=s m me.le
 exact⟨P,p,q⟩
lemma rare (P:T9 n->Prop)(Z:T9 n->Real)(t:Real)(ht:0 < t)
   (pos:∀ G,0<=Z G) (s:∀ G,P G->t<=Z G)
   (u:(∑ G,Z G)<=iE (T9 n)*t/1000):pr n P<=1/1000:=by
 have e:num univ P*t<=∑ G,Z G:=by
   rw[L7,sum_mul]
   apply aE
   intro G _
   split
   · rw[one_mul];apply s;assumption
   rw[eL];apply pos
 apply(bW (by positivity:(0:Real)< iE (T9 n))).mpr
 exact cancelR (e.trans (by linarith only[u])) ht
lemma linksNonneg (P:U0 n->U0 n->Prop)(H:U2 n):0<=countLinks P H:=
 sum_nonneg λ _ _=>V2 _
lemma linksOne {P:U0 n->U0 n->Prop}(u:U∈H){V}(v:V∈H)
   (p:P U V):1<=countLinks P H:=by
 refine aM ?_ (gD (f:=λ W=>num H (P W))
   (λ _ _=>V2 _) u)
 exact mR.mpr (P9 ⟨V,O7 ⟨v,p⟩⟩)
lemma smallLinks (h:U4 n b x)(hx:x<=996/1000) :
   pr n (λ G=>¬ Separate (U3 b G))<=1/1000:=by
 apply rare _ (λ G=>countLinks linked (U3 b G)) 1 (by norm_num) (λ _=>linksNonneg _ _)
 · intro G q
   unfold Separate at q
   push Not at q
   obtain⟨V,v,U,u,e,z⟩:=q
   exact linksOne u v ⟨e,z⟩
 refine(overPairs _ (λ U hu=>layerSum h hx hu)).trans ?_
 rw[aT]
 linarith only[mulL (tailSmall h hx)
   (V2 (iE (T9 n))),V2 (α:=Real) (iE (T9 n))]
lemma typicalCount (h:U4 n b x)(hx:x<=996/1000) :
   pr n (λ G=>2*nu n b < ((U3 b G).card:Real))<=1/1000:=by
 have nn:=(nuSize h).1
 have m:2000<=nu n b:=by
   have a:U5 n<=nu n b:=by
     rw[h.mean]
     exact expInc (by linarith) (by linarith only[h.lo])
   linarith only[a,h.big,h.small.2.2.1]
 refine rare _ (λ G=>(((U3 b G).card:Real)-nu n b)^2)
   ((nu n b)^2) (by exact jE (by linarith) _)
   (λ _=>bH _) ?_ ((variance h hx).trans ?_)
 · intro G g
   exact powL (by linarith) (by linarith) _
 linarith only[mulL (show 2000*nu n b<=(nu n b)^2 by nlinarith)
   (V2 (iE (T9 n)))]
def shareOne (U V:Block n):=(V∩U).card=1
lemma manyTouch (h:U4 n b x)(hx:x<=996/1000) :
   pr n (λ G=>Separate (U3 b G)∧nu n b*U6 n (-2/1000) <
     num (U3 b G) (λ U=>1 < (component (U3 b G) U).card))<=1/1000:=by
 have nn:=(nuSize h).1
 have np:0 < (n:Real):=by linarith
 have m:0 < nu n b:=by linarith only[(nuSize h).2.2.2.2.1]
 refine rare _ (λ G=>countLinks shareOne (U3 b G)) (nu n b*U6 n (-2/1000))
   (mul_pos m (jX np _)) (λ _=>linksNonneg _ _) ?_ ?_
 · rintro G ⟨s,u⟩
   refine u.le.trans ?_
   let H:=U3 b G
   rw[L7]
   apply aE
   intro U hu
   split
   · next a=>
       obtain⟨V,v,e,g⟩:=outside (H:=H) (jy U) (by rwa[gj])
       have w:V≠U:=λ p=>e (eg.mpr p)
       have z:=s V v U hu w
       simp[U9] at g
       exact mR.mpr (P9 ⟨V,O7 ⟨v,le_antisymm z (P9 g)⟩⟩)
   exact V2 _
 have t:nu n b*U6 n (-999/1000)<=U6 n (-2/1000)/1000:=by
   have a:nu n b*U6 n (-999/1000)*U5 n<=U6 n (-2/1000):=by
     rw[h.mean]
     unfold U5 U6
     rw[<-hN np,<-hN np]
     exact expInc (by linarith) (by linarith)
   linarith only[a,mulL h.small.2.2.2
     (show 0<=nu n b*U6 n (-999/1000) by unfold U6;positivity)]
 refine aM (overPairs (b:=b) shareOne (s:=U6 n (-2/1000)/1000) ?_) (by apply gN;ring)
 intro U hu
 have e:=layerLo h hu (show 1<=b by have:=(nuSize h).2.1;omega)
 rw[jO] at e
 rw[<-μeq] at t
 refine aM ?_ t
 have y:(∑ V∈universeB n b with shareOne U V,condWt b (V∩U).card) =
     ∑ _∈layer U b 1,coin b:=by
   apply aX (by ext V;rw[ac,layer,ac];rfl)
   intro V hv
   have e:(V∩U).card=1:=(O6 hv).2
   exact wtSmall e.le
 rw[y,sum_const,aD]
 linarith only[mulR e (coinPos b).le]
lemma typicalPr (j:Nat)(je:j=400)(h:U4 n b x)(hx:x<=996/1000) :
   pr n (λ G=>¬ typical n b (U3 b G))<=1/80:=by
 let A:=λ G:T9 n=>2*nu n b < ((U3 b G).card:Real)
 let B:=λ G:T9 n=>¬ Separate (U3 b G)
 let C:=λ G:T9 n=>longChain b j (U3 b G)
 let D:=λ G:T9 n=>Separate (U3 b G)∧nu n b*U6 n (-2/1000) <
   num (U3 b G) (λ U=>1 < (component (U3 b G) U).card)
 refine aM (b:=pr n (λ G=>(A G∨B G)∨(C G∨D G))) (prMono ?_) ?_
 · intro G g
   by_contra m
   obtain⟨v,w⟩:=not_or.mp m
   obtain⟨a,s⟩:=not_or.mp v
   obtain⟨c,d'⟩:=not_or.mp w
   have t:Separate (U3 b G):=not_not.mp s
   apply g
   refine⟨⟨le_of_not_gt a,λ U u=>⟨(O6 u).2.1,?_⟩,t⟩,?_⟩
   · exact le_of_not_gt λ w=>c (foundClump j je (famSub b G) t u w)
   exact le_of_not_gt λ w=>d' ⟨t,w⟩
 exact(unionPr _ _).trans ((add_le_add
   ((unionPr A B).trans (add_le_add (typicalCount h hx) (smallLinks h hx)))
   ((unionPr C D).trans (add_le_add (clumpProb j je h hx) (manyTouch h hx)))).trans (by norm_num))
end
end
end
end OMA.S_erdos_1156

import Mathlib

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace P1156NamesFoundations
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
end P1156NamesFoundations

namespace OMA.S_erdos_1156
open Finset renaming card_biUnion->iC,card_biUnion_le->ek,card_eq_zero->gx,card_fin->bB,card_image_le->iX,card_insert_of_notMem->dR,card_le_card->aC,card_le_card_of_injOn->lI,card_le_univ->gA,card_pair->kZ,card_pos->cZ,card_powersetCard->aP,card_product->iT,card_sdiff_of_subset->dV,card_singleton->gj,disjoint_iff_inter_eq_empty->aQ,disjoint_left->bg,eq_of_subset_of_card_le->aL,ext_iff->dO,filter_subset->aJ,insert_subset->iH,inter_subset_left->aN,inter_subset_right->cO,mem_biUnion->bN,mem_filter->ac,mem_image->bG,mem_image_of_mem->hS,mem_insert->gM,mem_powerset->gw,mem_powersetCard->ah,mem_product->gJ,mem_range->ky,mem_sdiff->ag,mem_singleton->eg,mem_singleton_self->jy,mem_union->bF,mem_univ->hR,not_nonempty_iff_eq_empty->gT,sdiff_subset->aO,sdiff_subset_sdiff->dk,sdiff_union_of_subset->jL,single_le_sum->gD,singleton_subset_iff->dJ,subset_biUnion_of_mem->gQ,subset_union_left->fK,subset_union_right->gP,subset_univ->bT,sum_add_distrib->aH,sum_boole->jM,sum_comm->fE,sum_congr->aX,sum_div->lS,sum_fiberwise_of_maps_to->hH,sum_filter->bv,sum_le_sum->aE,sum_le_sum_of_subset_of_nonneg->ao,sum_sub_distrib->bC,union_subset->mN
open Fintype renaming card->iE,card_fin->kW
open Nat renaming add_sub_cancel->kA,add_sub_of_le->kN,card_Icc->lq,cast_add->dI,cast_choose_two->cG,cast_le->aB,cast_mul->ku,cast_one->kj,cast_pos->eJ,cast_sub->gX,cast_succ->nB,cast_sum->fu,choose_le_pow->fd,choose_pos->fF,choose_succ_right_eq->fX,le_succ->mQ,mul_le_mul->ig,mul_le_mul_left->eI,mul_le_mul_right->lM,one_le_cast->mR,sub_le->cJ,zero_le->lK
open Filter Classical
open Real renaming exp_add->lB,exp_neg->nh,exp_pos->iB,log_div->ko,log_exp->nj,log_le_log->gL,log_le_log_iff->fD,log_le_sub_one_of_pos->cX,log_mul->fj,log_nonneg->lA,log_pow->hL,log_rpow->eX,log_two_gt_d9->gG,log_two_lt_d9->hI,rpow_add->hN,rpow_natCast->fH,rpow_pos_of_pos->jX
open Set renaming MapsTo->lX
open P1156NamesFoundations (hO bW bI kL bA aZ ej bJ dC gy gN jC aM jI mM gC eV aT cY hJ gZ bk eT dZ ak mX mB ei aD eZ bV fW iL jO jE iK bH eD nI jF eL)
noncomputable section
alias⟨O6,O7⟩:=ac
alias⟨O8,O9⟩:=ah
alias⟨P0,P1⟩:=ag
alias⟨P2,P3⟩:=aB
alias⟨P6,P7⟩:=eJ
alias⟨P8,P9⟩:=cZ
alias⟨Q0,Q1⟩:=bG
alias⟨Q6,Q7⟩:=bg
alias⟨Q8,Q9⟩:=bN
alias⟨R5,_⟩:=aQ
alias⟨R8,R9⟩:=gw
alias⟨S1,S2⟩:=bF
alias⟨S3,S4⟩:=ky
alias⟨_,S6⟩:=dJ
alias⟨S7,S8⟩:=gJ
alias⟨S9,_⟩:=dO
alias⟨T6,_⟩:=gM
alias⟨T7,_⟩:=gT
alias mulR := mul_le_mul_of_nonneg_right
alias mulL := mul_le_mul_of_nonneg_left
alias powL := pow_le_pow_left₀
alias powR := pow_le_pow_right₀
alias castNN := Nat.cast_nonneg
alias cancelL := le_of_mul_le_mul_left
alias cancelR := le_of_mul_le_mul_right
alias expInc := Real.rpow_le_rpow_of_exponent_le
abbrev Graph (n:ℕ):=SimpleGraph (Fin n)
def powN (n:ℕ) (x:ℝ):=(n:ℝ)^x
def err (n:ℕ):ℝ:=min (1/100) (1/Real.log n)
def L (n:ℕ):ℝ:=Real.log n/Real.log 2
def g (n:ℕ):ℝ:=2*L n-2*Real.log (L n)/Real.log 2-2
def Win (n k:ℕ):Prop:=
 2<=k∧k<=n∧|(n:ℝ)/k-g n|<=1/Real.sqrt (L n)
def Base (n k:ℕ):Prop:=Win n (k+1)
variable {n:ℕ}
def chi (G:Graph n) : ℕ := G.chromaticNumber.toNat

def pr (n:ℕ) (A:Graph n->Prop):ℝ:=
 ((Finset.univ.filter A).card:ℝ)/(Fintype.card (Graph n):ℝ)
def num {α:Type} (s:Finset α) (P:α->Prop):ℝ:=
 ((s.filter P).card:ℝ)
def mass {α:Type} (s:Finset α) (P:α->Prop):ℝ:=
 num s P/s.card
def av {α:Type} (s:Finset α) (Z:α->ℝ):ℝ:=
 (∑ a∈s,Z a)/s.card
def fiber {β:Type} [DecidableEq β] (Y:Graph n->β) (b:β):=
 Finset.univ.filter fun G=>Y G=b
theorem L7 {α:Type} (s:Finset α) (P:α->Prop) :
   num s P=∑ x∈s,if P x then (1:ℝ) else 0:=by
 rw[<-bv]
 simp[num]
lemma missBound {α:Type} {s:Finset α} (hs:s.Nonempty)
   (P:α->Prop) (Z:α->ℝ) {e m:ℝ}
   (hz:∀ x∈s,P x->Z x=0) (hp:0 < m) (he:0<=e) (hu:e<=1)
   (h₁:(1-e)^2*m<=av s Z)
   (h₂:av s (λ x=>(Z x)^2)<=(1+e)^2*m^2+e*m*av s Z) :
   mass s P<=8*e:=by
 have hc:(0:ℝ) < s.card:=by exact_mod_cast cZ.mpr hs
 have ha:=(dC hc).mp h₁
 have hb:=(bW hc).mp h₂
 rw[add_mul,aT (e*m),av,bI _ hc.ne'] at hb
 have hi:(∑ x∈s,(if P x then (1:ℝ) else 0)*m^2) <=
     ∑ x∈s,((Z x)^2-(2*m)*Z x+m^2):=by
   apply aE
   intro x hx
   by_cases h:P x
   · simp[h,hz x hx h]
   simp only[bA h,eL]
   nlinarith[bH (Z x-m)]
 rw[<-Finset.sum_mul,<-L7,aH,bC,
   <-Finset.mul_sum,Finset.sum_const,aD] at hi
 apply(bW hc).mpr
 apply cancelR _ (by exact jE hp 2:0 < m^2)
 have h₃:=mulL ha (show 0<=(2-e)*m from
   ak (by linarith) hp.le)
 have h₄:(1+e)^2+1-(2-e)*(1-e)^2<=8*e:=by
   nlinarith[ak (bH e) (sub_nonneg.mpr hu)]
 linarith only[hi,hb,h₃,mulR h₄ (ak (bH m) hc.le)]
def ε:ℝ:=1/100
abbrev Block (n:ℕ):=Finset (Fin n)
abbrev Fam (n:ℕ):=Finset (Block n)
abbrev Item (n:ℕ):=Fam n×Fam n
def indep (G:Graph n) (U:Block n):Prop:=
 ∀ u∈U,∀ v∈U,¬ G.Adj u v
def proper (G:Graph n) (P:Fam n):=∀ U∈P,indep G U
def family (a:ℕ) (G:Graph n):Fam n:=
 Finset.univ.filter fun U=>U.card=a∧indep G U
def d (a:ℕ):ℝ:=Nat.choose a 2
def nu (M a:ℕ):ℝ:=(Nat.choose M a:ℝ)*(2:ℝ)^(-d a)
def pwr (a:ℕ):ℝ:=(2:ℝ)^a
def allG (n:ℕ):Finset (Graph n):=Finset.univ
def fibers (a:ℕ) (H:Fam n):=fiber (family a) H
def tiny (n:ℕ):=powN n (1/1000)
structure RangeOK (n b:ℕ) (x:ℝ):Prop where
 mean:nu n b=powN n x
 lo:504/1000<=x
 hi:x<=151/100
 gap:2378/1000<=(b:ℝ)-g n∧(b:ℝ)-g n<=3378/1000
 big:10^16<=Real.log n
 bL:19999/10000*L n<=b∧(b:ℝ)<=20001/10000*L n
 small:L n<=tiny n∧(b:ℝ)<=tiny n∧Real.log n<=tiny n∧1000<=tiny n
def Split:Prop:=∀ᶠ n:ℕ in atTop,∃ b x,RangeOK n b x
lemma disintegrate {α β:Type} [Fintype β] [DecidableEq β] (s:Finset α) (Y:α->β) (P:α->Prop)
   {d:ℝ} (hd:0<=d)
   (h:∀ b,let t:=s.filter λ x=>Y x=b;t.Nonempty->mass t P<=d):mass s P<=d:=by
 by_cases he:s.Nonempty
 · have c:(0:ℝ) < s.card:=by exact_mod_cast cZ.mpr he
   apply(bW c).mpr
   have step (b:β):let t:=s.filter λ x=>Y x=b;num t P<=d*t.card:=by
     let t:=s.filter λ x=>Y x=b
     by_cases hb:t.Nonempty
     · exact(bW (by exact_mod_cast cZ.mpr hb:(0:ℝ)<t.card)).mp (h b hb)
     change num t P<=d*t.card
     simp[gT.mp hb,num]
   have z:=aE (s:=Finset.univ) (λ b _=>step b)
   simp only[L7,<-Finset.mul_sum] at z
   rw[Finset.sum_fiberwise s Y,<-fu,Finset.sum_card_fiberwise_eq_card_filter s Finset.univ Y,
     <-L7] at z
   simpa using z
 simp[gT.mp he,mass,num,hd]
section
open Real
theorem facLog {a:ℕ} (ha:0 < a) :
   (a:ℝ)*log a-a<=log (a.factorial:ℝ) ∧
   log (a.factorial:ℝ)<=a*log a-a+1+log a:=by
 induction a with
 | zero=>omega
 | succ a ih=>
   by_cases hz:a=0
   · subst a
     norm_num
   have hp:(0:ℝ) < a:=eJ.mpr (by omega)
   have hp':0 < (a.factorial:ℝ):=eJ.mpr (Nat.factorial_pos _)
   have hs:0 < (a:ℝ)+1:=by positivity
   have h₁:=cX (show 0 < ((a:ℝ)+1)/a by positivity)
   have h₂:=cX (show 0 < (a:ℝ)/(a+1:ℝ) by positivity)
   rw[ko hs.ne' hp.ne'] at h₁
   rw[ko hp.ne' hs.ne'] at h₂
   have h₃:=mulR h₁ hp.le
   have h₄:=mulR h₂ hs.le
   rw[nI,nI,bI _ hp.ne'] at h₃
   rw[nI,nI,bI _ hs.ne'] at h₄
   rw[Nat.factorial_succ,ku,nB,fj hs.ne' hp'.ne']
   obtain⟨ih₁,ih₂⟩:=ih (by omega)
   constructor <;> linarith only[ih₁,ih₂,h₃,h₄]
lemma stepLog {u v:ℝ} (hu:0<u) (hv:0<v) (h:u<=10001/10000*v) :
   log u<=log v+1/10000:=by
 have t:=cX (kL hu hv)
 rw[ko hu.ne' hv.ne'] at t
 linarith only[t,(bW hv).mpr h]
lemma nuLog {b:ℕ} (hp:0 < b) (hn:20000*(b:ℝ)<=n)
   (hb:1+log b<=(b:ℝ)/10000) :
   let t:=log n-log b+1-((b:ℝ)-1)*log 2/2
   (b:ℝ)*(t-2/10000)<=log (nu n b)∧log (nu n b)<=b*t:=by
 intro t
 have bp:(0:ℝ)<b:=by positivity
 have bn:b<=n:=by exact_mod_cast (show(b:ℝ)<=n by linarith)
 have y:0 < ((n+1-b:ℕ):ℝ):=eJ.mpr (by omega)
 have nn:(0:ℝ)<n:=by linarith
 have a:=stepLog nn y (by rw[gX (by omega),nB];linarith)
 have c:(0:ℝ) < n.choose b:=eJ.mpr (fF bn)
 have f:0 < (b.factorial:ℝ):=eJ.mpr (Nat.factorial_pos _)
 have i:=gL (kL (jE y b) f) (Nat.pow_le_choose b n)
 have j:=gL c (Nat.choose_le_pow_div b n)
 rw[ko (by positivity) f.ne',hL] at i j
 unfold nu d
 rw[fj c.ne' (by positivity),eX (by norm_num),cG]
 obtain⟨k,l⟩:=facLog hp
 dsimp[t]
 constructor <;> linarith only[i,j,k,l,hb,mulL a bp.le]
lemma largeScale (hn:10^16<=log n) :
   10^16<=L n∧L n<=2*log n∧log (L n)<=L n/100000 ∧
   1000000*log n<=(n:ℝ)∧log n=L n*log 2:=by
 have a:=gG
 have b:=hI
 have e:log n=L n*log 2:=(bI _ (by linarith only[a])).symm
 have h:10^16<=L n:=by
   apply cancelR _ (show 0 < log 2 by linarith)
   linarith only[hn,e,b]
 have p:0 < L n:=by linarith
 have t:=log_le_self (show 0<=L n/1000000 by positivity)
 rw[ko p.ne' (by norm_num)] at t
 refine⟨h,by nlinarith only[a,h,e],?_,?_,e⟩
 · linarith only[t,h,log_le_self (by norm_num:(0:ℝ)<=1000000)]
 have np:(0:ℝ)<n:=by
   by_contra! h₀
   have:=le_antisymm h₀ (castNN n)
   rw[this,log_zero] at hn
   norm_num at hn
 have u:=add_one_le_exp (log n/2)
 have v:exp (log n/2)^2=n:=by rw[sq,<-lB,add_halves,exp_log np]
 nlinarith only[u,v,hn,bH (exp (log n/2)-10^7)]
set_option maxHeartbeats 800000 in
lemma rangeAt (hn:10^16<=log n):∃ b x,RangeOK n b x:=by
 obtain⟨hl,hu,hll,hs,e⟩:=largeScale hn
 have p:0 < L n:=by linarith
 have l:=gG
 have u:=hI
 have q:0 < log 2:=by linarith
 have z:=lA (by linarith:1<=L n)
 have g₂:g n*log 2=2*log n-2*log (L n)-2*log 2:=by
   unfold g
   rw[nI,nI,bI _ q.ne',aT,<-e]
 have gl:19999/10000*L n<=g n:=by
   apply cancelR _ q
   linarith only[g₂,e,hll,hl,u,mulL l.le p.le]
 have gu:g n<=2*L n:=by
   apply cancelR _ q
   linarith only[g₂,e,z,q]
 let b:=⌊g n+3378/1000⌋₊
 have j:(b:ℝ)<=g n+3378/1000:=Nat.floor_le (by linarith)
 have k:g n+3378/1000 < (b:ℝ)+1:=Nat.lt_floor_add_one _
 have bl:19999/10000*L n<=b:=by linarith
 have bu:(b:ℝ)<=20001/10000*L n:=by linarith
 have bp:(0:ℝ) < b:=by linarith
 have bn:20000*(b:ℝ)<=n:=by linarith
 have a:=stepLog bp (mul_pos p (by norm_num:(0:ℝ)<2)) (by linarith)
 have d':=stepLog (mul_pos p (by norm_num:(0:ℝ)<2)) bp (by linarith)
 rw[fj p.ne' (by norm_num)] at a d'
 obtain⟨lo,hi⟩:=nuLog (eJ.mp bp) bn (by linarith)
 let t:=log n-log b+1-((b:ℝ)-1)*log 2/2
 have tl:1754/10000<=t-2/10000:=by
   dsimp[t]
   linarith only[a,g₂,u,mulR j q.le]
 have tu:t<=5226/10000:=by
   dsimp[t]
   linarith only[d',g₂,l,mulR k.le q.le]
 dsimp[t] at tl tu
 have lb:504/1000*log n<=log (nu n b):=by
   linarith only[lo,bl,hl,e,mulL tl bp.le,mulL u.le p.le]
 have ub:log (nu n b)<=151/100*log n:=by
   linarith only[hi,bu,hl,e,mulL tu bp.le,mulL l.le p.le]
 have pn:1 < (n:ℝ):=by linarith only[hn,hs]
 have pv:0 < nu n b:=by
   have bn':b<=n:=by exact_mod_cast (show(b:ℝ)<=n by linarith)
   exact mul_pos (eJ.mpr (fF bn')) (by positivity)
 have big:3*L n<=tiny n:=by
   apply(fD (by positivity) (jX (by linarith:(0:ℝ)<n) _)).mp
   rw[fj (by norm_num) p.ne',eX (by linarith)]
   linarith only[hll,hu,hn,log_le_self (by norm_num:(0:ℝ)<=3)]
 refine⟨b,logb n (nu n b),
   (rpow_logb (by linarith) pn.ne' pv).symm,?_,?_,
   ⟨by linarith only[k],by linarith only[j]⟩,hn,⟨bl,bu⟩,
   by refine⟨?_,?_,?_,?_⟩ <;> linarith only[big,hl,bu,e,mulL u.le p.le]⟩
 · exact(dC (log_pos pn)).mpr lb
 exact(bW (log_pos pn)).mpr ub
lemma splitRange:Split:=by
 have h:Tendsto (λ n:ℕ=>log n) atTop atTop:=
   tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 exact(h.eventually (eventually_ge_atTop (10^16))).mono λ _ hn=>rangeAt hn
end
def pairs (U:Block n):=U.powersetCard 2
def inside (P:Fam n):=P.biUnion pairs
def absent (G:Graph n) (R:Block n):=(pairs R).filter (indep G)
theorem pairAbsent (G:Graph n) {v w:Fin n} (h:v≠w) :
   ({v,w}:Block n)∈absent G Finset.univ↔¬ G.Adj v w:=by
 constructor
 · intro hv
   exact(ac.mp hv).2 v (by simp) w (by simp)
 intro hv
 refine ac.mpr ⟨ah.mpr
   ⟨bT _,kZ h⟩,?_⟩
 intro a ha b hb
 simp only[gM,eg] at ha hb
 rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
 · exact G.irrefl
 · exact hv
 · exact λ h=>hv h.symm
 exact G.irrefl
theorem proper_iff (G:Graph n) (P:Fam n) :
   proper G P↔inside P⊆absent G Finset.univ:=by
 constructor
 · intro hp U hu
   obtain⟨V,hV,hU⟩:=bN.mp hu
   obtain⟨hs,hc⟩:=ah.mp hU
   exact ac.mpr ⟨ah.mpr ⟨bT _,hc⟩,
     λ v hv w hw=>hp V hV v (hs hv) w (hs hw)⟩
 intro hp V hV a ha b hb hab
 have hs:({a,b}:Block n)⊆V:=iH ha (dJ.mpr hb)
 exact(pairAbsent G hab.ne).mp (hp (bN.mpr
   ⟨V,hV,ah.mpr ⟨hs,kZ hab.ne⟩⟩)) hab
theorem realize (R:Fam n) (hr:R⊆pairs Finset.univ) :
   ∃ G:Graph n,absent G Finset.univ=R:=by
 let G:Graph n:={
   Adj:=λ v w=>v≠w∧({v,w}:Block n)∉R
   symm:=by
     constructor
     intro v w h
     exact⟨h.1.symm,by rw[show({w,v}:Block n)={v,w} by ext;simp[or_comm]];exact h.2⟩
   loopless:=by constructor;exact λ _ h=>h.1 rfl
 }
 refine⟨G,?_⟩
 ext U
 by_cases hu:U∈pairs (Finset.univ:Block n)
 · obtain⟨a,b,h,rfl⟩:=Finset.card_eq_two.mp (ah.mp hu).2
   rw[pairAbsent G h]
   change (¬ (a≠b∧({a,b}:Block n)∉R))↔_
   simp[h]
 exact iff_of_false (λ h=>hu (ac.mp h).1) (λ h=>hu (hr h))
theorem inside_sub (P:Fam n):inside P⊆pairs Finset.univ:=by
 intro U hu
 obtain⟨V,_,hV⟩:=bN.mp hu
 exact Finset.powersetCard_mono (bT _) hV
theorem countProper (P:Fam n) :
   ((allG n).filter λ G=>proper G P).card =
     2^((pairs (Finset.univ:Block n)).card-(inside P).card):=by
 let E:=pairs (Finset.univ:Block n)
 let F:=inside P
 have hf:F⊆E:=inside_sub P
 rw[<-dV hf,<-Finset.card_powerset]
 refine Finset.card_bij (λ G _=>absent G Finset.univ\F) ?_ ?_ ?_
 · intro G _
   exact gw.mpr λ e he=>ag.mpr
     ⟨(ac.mp (ag.mp he).1).1,(ag.mp he).2⟩
 · intro G hG D hD he
   have hg:=(proper_iff G P).mp (ac.mp hG).2
   have hd:=(proper_iff D P).mp (ac.mp hD).2
   have he':absent G Finset.univ=absent D Finset.univ:=by
     rw[<-jL hg,<-jL hd]
     exact congrArg (λ B=>B∪F) he
   ext a b
   by_cases h:a=b
   · subst b
     simp
   have hi:=pairAbsent G h
   rw[he',pairAbsent D h] at hi
   exact not_iff_not.mp hi.symm
 intro R hr
 have hs:=gw.mp hr
 have hu:R∪F⊆E:=mN (hs.trans aO) hf
 obtain⟨G,hg⟩:=realize _ hu
 refine⟨G,ac.mpr ⟨hR _,(proper_iff G P).mpr
   (by rw[hg];exact gP)⟩,?_⟩
 rw[hg]
 ext e
 simp only[ag,bF]
 exact⟨λ h=>h.1.resolve_right h.2,λ h=>
   ⟨Or.inl h,(ag.mp (hs h)).2⟩⟩
theorem countExp (P:Fam n) :
   (((allG n).filter λ G=>proper G P).card:ℝ) =
     (iE (Graph n):ℝ)*Real.exp (-((inside P).card:ℝ)*Real.log 2):=by
 have hz:iE (Graph n)=2^(pairs (Finset.univ:Block n)).card:=by
   simpa[allG,proper,inside] using countProper (∅:Fam n)
 rw[hz,countProper,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
   pow_sub₀ _ (by norm_num) (aC (inside_sub P)),neg_mul,nh,
   Real.exp_nat_mul,Real.exp_log (by norm_num)]
def unionV (P:Fam n):Block n:=P.biUnion id
def leftV (P:Fam n):Block n:=Finset.univ\unionV P
def disj (P:Fam n):Prop:=(P:Set (Block n)).Pairwise Disjoint
theorem colorBy {G:Graph n} {P:Fam n} (hp:proper G P)
   (h:∀ v:Fin n,∃ U∈P,v∈U):chi G<=P.card:=by
 let c:=λ v=>(⟨Classical.choose (h v),(Classical.choose_spec (h v)).1⟩:↥P)
 have hc (v):v∈(c v).val:=(Classical.choose_spec (h v)).2
 have he:G.Colorable P.card:=by
   refine⟨SimpleGraph.Coloring.mk (λ v=>P.equivFin (c v)) ?_⟩
   intro v w hv he
   have h':c v=c w:=P.equivFin.injective he
   have hm:=hc v
   rw[h'] at hm
   exact hp _ (c w).property v hm w (hc w) hv
 exact ENat.toNat_le_of_le_natCast he.chromaticNumber_le
open Finset
open OMA.S_erdos_1156 renaming Graph->T9,Block->U0,Fam->U2,family->U3,RangeOK->U4,tiny->U5,powN->U6,pairs->U7,inside->U8,unionV->U9,leftV->V0,castNN->V2,proper->V3,indep->V4,fibers->V5,pwr->V6
def off (G:Graph n):=absent G univ
lemma off_le {G D:T9 n}(h:off D⊆off G):G<=D:=by
 intro v w hv
 by_contra ha
 exact(pairAbsent G hv.ne).mp (h ((pairAbsent D hv.ne).mpr ha)) hv
lemma family_mono {G D:T9 n}(h:G<=D)(b:Nat):U3 b D⊆U3 b G:=by
 intro U hu
 obtain⟨p,k,h'⟩:=O6 hu
 exact O7 ⟨p,k,λ v hv w hw e=>h' v hv w hw (h e)⟩
lemma onFiber {G D:T9 n}{b:Nat}{H:U2 n}(h:G∈V5 b H)(le:G<=D)
   (hp:V3 D H):D∈V5 b H:=by
 have hg:U3 b G=H:=(O6 h).2
 refine O7 ⟨hR _,Subset.antisymm ((family_mono le b).trans hg.subset) ?_⟩
 intro U hu
 exact O7 ⟨hR _,(O6 (hg.symm ▸ hu:U∈U3 b G)).2.1,hp U hu⟩
def addBack (x:Graph n×Fam n):Graph n:=
 (realize (off x.1\x.2) (sdiff_subset.trans (filter_subset _ _))).choose
lemma off_addBack (x:T9 n×U2 n):off (addBack x)=off x.1\x.2:=
 (realize (off x.1\x.2) (aO.trans (aJ _ _))).choose_spec
lemma flipBound (s t:Finset (T9 n))(E:U2 n)(w:T9 n->Real)
   (h:∀ G∈t,E⊆off G∧∀ A⊆E,addBack (G,A)∈s)
   (pos:∀ G∈s,0<=w G) (inc:Monotone w) :
   (∑ G∈t,w G)*V6 E.card<=∑ G∈s,w G:=by
 let d:=t×ˢE.powerset
 have sub (x:T9 n×U2 n) (hx:x∈d):=h x.1 (S7 hx).1
 have inj:Set.InjOn addBack (d:Set (T9 n×U2 n)):=by
   intro x hx y hy eq
   have a:=(sub x hx).1
   have b:=(sub y hy).1
   have c:=R8 (S7 hx).2
   have e:=R8 (S7 hy).2
   have f:=congrArg off eq
   rw[off_addBack,off_addBack] at f
   have l:x.2=y.2:=by
     ext v
     have r:=S9 f v
     exact⟨λ hv=>Classical.byContradiction λ hn=>
         (P0 (r.mpr (P1 ⟨b (c hv),hn⟩))).2 hv,
       λ hv=>Classical.byContradiction λ hn=>
         (P0 (r.mp (P1 ⟨a (e hv),hn⟩))).2 hv⟩
   have g:off x.1=off y.1:=by
     rw[<-jL (c.trans a),<-jL (e.trans b),f,l]
   exact Prod.ext (le_antisymm (off_le g.symm.subset) (off_le g.subset)) l
 have m:d.image addBack⊆s:=by
   intro u hu
   obtain⟨x,hx,rfl⟩:=Q0 hu
   exact(sub x hx).2 x.2 (R8 (S7 hx).2)
 refine aM ?_ (ao m (λ G hg _=>pos G hg))
 rw[sum_image inj]
 calc
   _=∑ x∈d,w x.1:=by
     simp[d,sum_product,V6,sum_mul,cY]
   _<=_:=aE λ x _=>inc (off_le (by rw[off_addBack];exact aO))
def extra (H P Q:Fam n):=inside Q\(inside P∪inside H)
lemma localFlip (b:Nat)(H P Q:U2 n)(w:T9 n->Real)
   (pos:∀ G,0<=w G) (inc:Monotone w) :
   let s:=(V5 b H).filter λ G=>V3 G P
   (∑ G∈s with V3 G Q,w G)*V6 (extra H P Q).card<=∑ G∈s,w G:=by
 intro s
 apply flipBound _ _ _ _ _ (λ G _=>pos G) inc
 intro G hG
 obtain⟨h₁,hq⟩:=O6 hG
 obtain⟨h₂,hp⟩:=O6 h₁
 refine⟨aO.trans ((proper_iff _ _).mp hq),?_⟩
 intro A ha
 have fh:U3 b G=H:=(O6 h₂).2
 have ph:V3 G H:=by
   rw[<-fh]
   exact λ U hu=>(O6 hu).2.2
 have m:U8 P∪U8 H⊆off (addBack (G,A)):=by
   rw[off_addBack]
   exact λ u hu=>P1 ⟨mN ((proper_iff _ _).mp hp)
     ((proper_iff _ _).mp ph) hu,λ h=>(P0 (ha h)).2 hu⟩
 exact O7 ⟨onFiber h₂ (off_le (by rw[off_addBack];exact aO))
   ((proper_iff _ _).mpr (gP.trans m)),
   (proper_iff _ _).mpr (fK.trans m)⟩
structure Trial (n:ℕ) where
 C:Finset (Item n)
 source:Item n->Graph n->ℝ
 raw:Item n->ℝ
 norm:ℝ
 near:Item n->Item n->Prop
 farCost:Item n->Item n->ℝ
 loss:ℝ
 cap:ℝ
def Trial.tilt (T:Trial n) (i:Item n) (G:Graph n):=min (T.source i G) T.loss
def Trial.term (T:Trial n) (i:Item n) (G:Graph n):=
 if proper G i.2 then T.tilt i G else 0
def Trial.Z (T:Trial n) (G:Graph n):=∑ i∈T.C,T.term i G
def Trial.Valid (T:Trial n) (s:Finset (Graph n)) (k:ℕ):Prop:=
 ∀ G∈s,k < chi G->T.Z G=0
def Trial.ScaleOK (T:Trial n):Prop:=
 0 < T.norm∧0<=T.loss∧0<=T.cap∧T.loss*T.cap<=ε*T.norm ∧
 (1-ε)*T.norm<=∑ i∈T.C,T.raw i
def Trial.TiltOK (T:Trial n):Prop:=
 ∀ i∈T.C,Monotone (T.tilt i)∧∀ G,0<=T.tilt i G∧T.tilt i G<=T.loss
def Trial.First (T:Trial n) (s:Finset (Graph n)):Prop:=
 ∀ i∈T.C,(1-ε)*T.raw i<=av s (T.term i)
def Trial.Far (T:Trial n) (s:Finset (Graph n)):Prop:=
 ∀ i∈T.C,∀ j∈T.C,¬ T.near i j ->
   av s (fun G=>T.term i G*T.term j G) <=
     (1+ε)*(T.raw i*T.raw j*T.farCost i j)
def Trial.FarSum (T:Trial n):Prop:=
 (∑ i∈T.C,∑ j∈T.C with ¬ T.near i j,T.raw i*T.raw j*T.farCost i j)
   <= (1+ε)*T.norm^2
def Trial.CloseSum (T:Trial n) (H:Fam n):Prop:=
 ∀ i∈T.C,(∑ j∈T.C with T.near i j,1/pwr (extra H i.2 j.2).card)<=T.cap
lemma term_pos (T:Trial n)(a:T.TiltOK){i:Item n}(hi:i∈T.C)(G:T9 n) :
   0<=T.term i G:=by
 unfold Trial.term
 split
 · exact((a i hi).2 G).1
 exact le_rfl
lemma pairBound (b:Nat)(H:U2 n)(T:Trial n)(a:T.TiltOK)
   {i j:Item n} (hi:i∈T.C) (hj:j∈T.C) :
   let s:=V5 b H
   av s (λ G=>T.term i G*T.term j G) <=
     av s (T.term i)*T.loss*(1/V6 (extra H i.2 j.2).card):=by
 intro s
 have l:=localFlip b H i.2 j.2 (T.tilt i) (λ G=>((a i hi).2 G).1) (a i hi).1
 let u:=(s.filter (λ G=>V3 G i.2)).filter λ G=>V3 G j.2
 let r:=V6 (extra H i.2 j.2).card
 have m:∑ G∈s,T.term i G*T.term j G<=(∑ G∈u,T.tilt i G)*T.loss:=by
   simp only[u,bv,sum_mul]
   apply aE
   intro G _
   by_cases h:V3 G i.2
   · by_cases h':V3 G j.2
     · simpa only[Trial.term,aZ h,aZ h'] using
         mulL ((a j hj).2 G).2 ((a i hi).2 G).1
     simp[Trial.term,h,h']
   simp[Trial.term,h]
 have ep:0 < r:=by unfold r V6;positivity
 have g:(∑ G∈u,T.tilt i G)*r<=∑ G∈s,T.term i G:=by
   unfold Trial.term
   rw[<-bv]
   exact l
 have hl:=(a j hj).2 (⊥:T9 n)
 have z:=mulR ((dC ep).mpr g) (hl.1.trans hl.2)
 exact(div_le_div_of_nonneg_right (m.trans z) (V2 s.card)).trans
   (gN (by unfold av;dsimp[r];ring))
theorem L26 (T:Trial n)(s:Finset (T9 n))(hs:T.ScaleOK)(hf:T.First s) :
   (1-ε)^2*T.norm<=av s T.Z:=by
 have he:0<=1-ε:=by norm_num[ε]
 have h:=aE hf
 unfold av at h ⊢
 rw[<-Finset.mul_sum,<-lS,fE] at h
 rw[sq,aT]
 exact(mulL hs.2.2.2.2 he).trans h
theorem L27 (T:Trial n)(s:Finset (T9 n))
   (ha:T.Far s) (hp:T.FarSum) :
   (∑ i∈T.C,∑ j∈T.C with ¬ T.near i j,
     av s (λ G=>T.term i G*T.term j G))<=(1+ε)^2*T.norm^2:=by
 have he:0<=1+ε:=by norm_num[ε]
 rw[sq,aT]
 refine aM ?_ (mulL hp he)
 rw[Finset.mul_sum]
 apply aE
 intro i hi
 rw[Finset.mul_sum]
 apply aE
 intro j hj
 exact ha i hi j (O6 hj).1 (O6 hj).2
lemma nearSum (b:Nat)(H:U2 n)(T:Trial n)(hs:T.ScaleOK)
   (ha:T.TiltOK) (hp:T.CloseSum H) :
   let s:=V5 b H
   (∑ i∈T.C,∑ j∈T.C with T.near i j,av s (λ G=>T.term i G*T.term j G)) <=
     ε*T.norm*av s T.Z:=by
 intro s
 have hpos (i) (hi:i∈T.C):0<=av s (T.term i):=
   div_nonneg (sum_nonneg λ G _=>term_pos T ha hi G) (V2 _)
 calc
   _<=∑ i∈T.C,av s (T.term i)*T.loss*T.cap:=by
     apply aE
     intro i hi
     refine aM ?_ (mulL (hp i hi) (ak (hpos i hi) hs.2.1))
     rw[mul_sum]
     exact aE λ j hj=>pairBound b H T ha hi (O6 hj).1
   _=T.loss*T.cap*∑ i∈T.C,av s (T.term i):=by
     rw[<-sum_mul,<-sum_mul,aT,cY]
   _<=ε*T.norm*∑ i∈T.C,av s (T.term i):=
     mulR hs.2.2.2.1 (sum_nonneg hpos)
   _=_:=by unfold av Trial.Z;rw[<-lS,fE]
lemma moment (b:Nat)(H:U2 n)(T:Trial n)(hs:T.ScaleOK)
   (ha:T.Far (V5 b H)) (hp:T.FarSum) (hb:T.TiltOK) (hq:T.CloseSum H) :
   let s:=V5 b H
   av s (λ G=>(T.Z G)^2)<=(1+ε)^2*T.norm^2+ε*T.norm*av s T.Z:=by
 intro s
 have h:=add_le_add (nearSum b H T hs hb hq) (L27 T (V5 b H) ha hp)
 rw[<-aH] at h
 simp only[Finset.sum_filter_add_sum_filter_not] at h
 rw[add_comm]
 refine aM (gN ?_) h
 simp only[av,Trial.Z,sq,Finset.sum_mul,Finset.mul_sum,<-lS]
 rw[fE (s:=s)]
 congr 1
 apply aX rfl
 intro i hi
 rw[fE]
 simp only[cY,s]
lemma trialMiss (b:Nat)(H:U2 n)(T:Trial n)(hne:(V5 b H).Nonempty)
   (P:T9 n->Prop) (hv:∀ G∈V5 b H,P G->T.Z G=0)
   (hs:T.ScaleOK) (hf:T.First (V5 b H)) (ha:T.Far (V5 b H)) (hp:T.FarSum)
   (hb:T.TiltOK) (hq:T.CloseSum H):mass (V5 b H) P<=8*ε:=
 missBound hne P T.Z hv hs.1 (by norm_num[ε]) (by norm_num[ε])
   (L26 T _ hs hf) (moment b H T hs ha hp hb hq)
def bins (S:Block n) (k a:ℕ):Finset (Fam n):=
 univ.filter fun P=>
   disj P∧unionV P=S∧P.card=k∧∀ U∈P,1<=U.card∧U.card<=a
def wt (z:ℝ) (i:ℕ):ℝ:=z^i*(2:ℝ)^(-d i)/i.factorial
def Hpoly (c:ℕ) (z:ℝ):=∑ i∈Icc 1 c,wt z i
def distSize (c:ℕ) (z:ℝ) (i:ℕ):=wt z i/Hpoly c z
def Saddle (M K c:ℕ) (z:ℝ):Prop:=
 0 < z∧(∑ i∈Icc 1 c,(i:ℝ)*distSize c z i)=(M:ℝ)/K
def zeta (M K c:ℕ):=Classical.epsilon (Saddle M K c)
def S (M K c:ℕ):ℝ:=
 let z:=zeta M K c
 M*Real.log M-M-K*Real.log K+K+K*Real.log (Hpoly c z)-M*Real.log z
def topCount (M K c:ℕ):ℝ:=K*distSize c (zeta M K c) c
def Dscore (n M K c:ℕ):=S M K c-(topCount M K c)^2/(2*nu n c)
abbrev Profile:=ℕ->ℕ
def shapes (R:Block n) (K c:ℕ) (r:Profile):Finset (Fam n):=
 (bins R K c).filter fun P=>∀ i∈Icc 1 c,
   (P.filter fun U=>U.card=i).card=r i
def edgesIn (c:ℕ) (r:Profile):ℝ:=
 ∑ i∈Icc 1 c,(r i:ℝ)*d i
def multiplicity (M c:ℕ) (r:Profile):ℝ:=
 M.factorial/(∏ i∈Icc 1 c,(i.factorial:ℝ)^(r i)*(r i).factorial)
def Rounded (n M K c:ℕ) (r:Profile):Prop:=
 (∑ i∈Icc 1 c,r i)=K∧(∑ i∈Icc 1 c,i*r i)=M ∧
 (∀ i∈Icc 1 c,0 < r i->|(i:ℝ)-(M:ℝ)/K|<=10*Real.sqrt (L n)) ∧
 (∀ i∈Icc 1 c,i≠M/K->i≠M/K+1 ->
   r i=⌊K*distSize c (zeta M K c) i⌋₊) ∧
 (∑ i∈Icc 1 c,|(r i:ℝ)-K*distSize c (zeta M K c) i|)<=(L n)^4
def Params (n M K c:ℕ):Prop:=
 85*n<=100*M∧M<=n∧0 < K ∧
 |(M:ℝ)/K-g n|<=1∧13/10<=(c:ℝ)-M/(K:ℝ)∧(c:ℝ)-M/(K:ℝ)<=3
def ProfileOK (n M K c:ℕ) (r:Profile):Prop:=
 Rounded n M K c r ∧
 |Real.log (multiplicity M c r)-edgesIn c r*Real.log 2-S M K c|<=(L n)^8
def component (H:Fam n) (U:Block n):Fam n:=
 H.filter fun V=>Relation.ReflTransGen
   (fun X Y=>X∈H∧Y∈H∧¬ Disjoint X Y) U V
def regular (n A:ℕ) (H:Fam n):Prop:=
 (H.card:ℝ)<=2*nu n A ∧
 (∀ U∈H,U.card=A∧(component H U).card<=1100) ∧
 ∀ U∈H,∀ V∈H,U≠V->(U∩V).card<=1
def typical (n A:ℕ) (H:Fam n):Prop:=
 regular n A H∧num H (fun U=>1 < (component H U).card) <=
   nu n A*powN n (-2/1000)
def matchings (H:Fam n) (j:ℕ):=H.powerset.filter fun P=>P.card=j∧disj P
def maxSet (H:Fam n):Finset ℕ:=
 (range (H.card+1)).filter fun j=>(matchings H j).Nonempty
def value (A k:ℕ) (H:Fam n) (j:ℕ):ℝ:=
 Dscore n (n-A*j) (k-j) (A-1)+Real.log (matchings H j).card
def sparseD (A k:ℕ) (H:Fam n):ℝ:=
 if h:(maxSet H).Nonempty then (maxSet H).sup' h (value A k H) else 0
def thinT (n:ℕ):=powN n (1/4)
def admissS (H P:Fam n):Prop:=
 ∀ U∈P,(U∩unionV H).card<=1100 ∧
   ∀ V∈H,(U∩unionV (component H V)).card<=1
def Ipair (P Q:Fam n):ℝ:=(inside P∩inside Q).card
def bigJ (c:ℕ) (P Q:Fam n):ℝ:=
 num (P×ˢQ) fun UV=>3*c < 4*(UV.1∩UV.2).card
def cores (P Q:Fam n):ℝ:=
 ∑ uv∈P×ˢQ,if 3*L n<=2*((uv.1∩uv.2).card:ℝ)
   then ((uv.1∩uv.2).card:ℝ) else 0
def tokens (D:Finset (Fam n)) (K c:ℕ) (r:Profile)
   (ok:Fam n->Prop):Finset (Item n):=
 univ.filter fun i=>
   i.1∈D∧i.2∈shapes (leftV i.1) K c r∧ok i.2
def tiltWeight (A B:Fam n) (h q l z:ℝ) (G:Graph n):=
 Real.exp (min h 0*num A (indep G)-max q 0*num B (indep G)+l) /
   max z 0
def clip (A B:Fam n) (h q l z u:ℝ) (G:Graph n):=
 min (tiltWeight A B h q l z G) (Real.exp u)
lemma clipOK (A B:U2 n)(h q l z u:Real) :
   Monotone (clip A B h q l z u)∧∀ G,0<=clip A B h q l z u G ∧
     clip A B h q l z u G<=Real.exp u:=by
 have hz:0<=max z 0:=le_max_right _ _
 constructor
 · intro G D le
   have a (F:U2 n):num F (V4 D)<=num F (V4 G):=by
     apply P3
     apply aC
     intro V hv
     obtain⟨hv',hh⟩:=O6 hv
     exact O7 ⟨hv',λ x hx y hy e=>hh x hx y hy (le e)⟩
   exact min_le_min (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
     (add_le_add (sub_le_sub
       (mul_le_mul_of_nonpos_left (a A) (min_le_right h 0))
       (mulL (a B) (le_max_right q 0))) le_rfl)) hz) le_rfl
 intro G
 exact⟨le_min (div_nonneg (iB _).le hz) (iB _).le,min_le_right _ _⟩
def sparseTrial (A k:ℕ) (H:Fam n) (j:ℕ) (r:Profile):Trial n:=
 let B:=A-1
 let M:=n-A*j
 let D:=matchings H j
 let R:=leftV H
 let N:=d n
 let V:=nu R.card B
 let f:=edgesIn B r
 let q:=(r B:ℝ)/V
 let h:=2*(q*V*d B-f)/N
 let extn:=(r B:ℝ)*n/pwr B
 let lam:=(r B:ℝ)^2/nu M B
 let l:=-q*(A*nu n A-V)-h*(N/2)
 let a:=Real.exp (-f*Real.log 2-f^2/(2*N)-(r B:ℝ)^2/(2*nu M B)-extn)
 { C:=tokens D (k-j) B r (admissS H)
   source:=fun _=>tiltWeight (pairs univ) (R.powersetCard B) h q l 1
   raw:=fun _=>a
   norm:=D.card*multiplicity M B r*a
   near:=fun i u=>(1-Real.exp (-1000000))*M < cores i.2 u.2
   farCost:=fun i u=>
     let I:=Ipair i.2 u.2
     let J:=bigJ B i.2 u.2
     Real.exp (I*Real.log 2-f^2/N-lam+2*f*I/N+2*q*J+2*J*n/pwr B)
   loss:=Real.exp (2*powN n (249/1000))
   cap:=Real.exp (powN n (1/10)) }
def frac (y:ℝ):ℝ:=
 ((if y<=75/1000 then 54 else if y<=16/100 then 77 else if y<=25/100 then 89 else
   if y<=33/100 then 102 else if y<=40/100 then 118 else if y<=46/100 then 128
   else 140:ℕ):ℝ)/1000+2/1000
def available (b:ℕ) (H:Fam n):=H ∪
 (univ.filter fun U:Block n=>U.card=b+1∧U.powersetCard b⊆H)
def packs (b:ℕ) (H:Fam n) (p:ℝ):=
 (available b H).powerset.filter fun P=>disj P∧((unionV P).card:ℝ)<=p*n
def logWt (b k:ℕ) (P:Fam n):=S (leftV P).card (k-P.card) (b-1)
def ZZ (b k:ℕ) (H:Fam n) (p:ℝ):=
 ∑ P∈packs b H p,Real.exp (logWt b k P)
def bigT (n:ℕ):=powN n (21/100)
def tests (b:ℕ) (H:Fam n):=(univ:Block n).powersetCard b\H
def free (H:Fam n) (U:Block n):=pairs U\inside H
def exceptional (b:ℕ) (H:Fam n):=
 (tests b H).filter fun U=>2<=(pairs U∩inside H).card
def fair (F:Fam n):=1/pwr F.card
def LocalB (b:ℕ) (y:ℝ) (H:Fam n):Prop:=
 (∀ v:Fin n,num (inside H) (fun e=>v∈e)<=powN n (max 0 y+1/10000)) ∧
 (∑ U∈exceptional b H,fair (free H U))<=powN n (56/100)
def RegularB (b:ℕ) (y:ℝ) (H:Fam n):Prop:=
 (H.card:ℝ)<=powN n (1+y+1/10000)∧LocalB b y H
def bias (b:ℕ) (H:Fam n) (e:Block n):=
 2*mass (fibers b H) (fun G=>indep G e)-1
def theta (n b:ℕ):=nu n b*d b/d n
def bitTilt (b:ℕ) (H:Fam n):Prop:=
 let D:=free H univ
 (∑ e∈D,|bias b H e+theta n b|)<=powN n (105/100) ∧
 ∀ h:Block n->ℝ,(∀ e∈D,|h e|<=(L n)^6/n) ->
   |Real.log (av (fibers b H) (fun G=>
       Real.exp (∑ e∈D,if indep G e then h e else 0))) -
     (∑ e∈D,(h e*(1+bias b H e)/2+(h e)^2/8))|<=err n/10000
def goodPack (b:ℕ) (H P:Fam n):Prop:=
 (-(powN n (109/100))<=∑ e∈pairs (leftV P),bias b H e) ∧
 num H (fun U=>68*b<=100*(U\leftV P).card∧∀ V∈P,¬ U⊆V)<=powN n (6/100)
def chosen (b _k:ℕ) (y:ℝ) (H:Fam n):=
 (packs b H (frac y)).filter (goodPack b H)
def HalfGood (b k:ℕ) (y:ℝ) (H:Fam n):Prop:=
 ZZ b k H (frac y)/2<=∑ P∈chosen b k y H,Real.exp (logWt b k P)
def Good (b k:ℕ) (y:ℝ) (H:Fam n):Prop:=
 RegularB b y H∧((available b H\H).card:ℝ)<=powN n (53/100)∧HalfGood b k y H
def retained (b k:ℕ) (y:ℝ) (H:Fam n) (M K:ℕ):=
 (chosen b k y H).filter fun P=>(leftV P).card=M∧P.card+K=k
def ordinary (b:ℕ) (H:Fam n):=tests b H\exceptional b H
def localTheta (b:ℕ) (H:Fam n) (e:Block n):=
 ∑ U∈ordinary b H with e∈free H U,fair (free H U)
def penalty (b:ℕ) (H:Fam n) (e:Block n):=
 localTheta b H e*(1-(d b-1)*theta n b)+(theta n b)^2/2
def capOK (H P:Fam n):Prop:=∀ U∈P,(pairs U∩inside H).card<=4
def partWeight (b:ℕ) (H P:Fam n):ℝ:=
 if capOK H P then
   ∏ e∈inside P,if e∈inside H then (2:ℝ) else Real.exp (-penalty b H e)
 else 0
def normalizer (b:ℕ) (H:Fam n) (K:ℕ) (r:Profile) (R:Block n):=
 av (shapes R K (b-1) r) (partWeight b H)
def star (U:Block n) (v:Fin n):=pairs (insert v U)\pairs U
def stars (c:ℕ) (H P:Fam n):=
 (P×ˢ(univ:Block n)).filter fun uv=>
   uv.1.card=c∧uv.2∉uv.1∧Disjoint (pairs (insert uv.2 uv.1)) (inside H)
def admB (b:ℕ) (H P:Fam n):Prop:=
 let W:=inside P\inside H
 let E:=exceptional b H
 capOK H P∧Ipair H P<=powN n (55/100) ∧
 (∑ U∈E with ¬ Disjoint (free H U) W,fair (free H U\W))<=powN n (-1/10) ∧
 (∑ uv∈stars (b-1) H P,
    ∑ U∈E with ¬ Disjoint (free H U) (star uv.1 uv.2),
      fair (free H U∪star uv.1 uv.2))<=powN n (-1/10)
def clean (c:ℕ) (H:Fam n) (R:Block n):=
 (R.powersetCard c).filter fun U=>Disjoint (pairs U) (inside H)
def centerB (b:ℕ) (H:Fam n) (R:Block n):=
 ∑ V∈clean (b-1) H R,∑ U∈ordinary b H,
   (fair (pairs V∪free H U)-fair (pairs V)*fair (free H U))
def countIn (c:ℕ) (P:Fam n) (R:Block n):=
 num P (fun U=>U.card=c∧U⊆R)
def denseTrial (b k:ℕ) (y:ℝ) (H:Fam n) (M K:ℕ) (r:Profile):Trial n:=
 let c:=b-1
 let D:=retained b k y H M K
 let N:=d M
 let V:=nu M c
 let f:=edgesIn c r
 let q:=if y<=46/100 then (r c:ℝ)/V else 0
 let h:=2*(q*V*d c-f)/N
 let xi:=-f/N
 let a:=Real.exp (-f*Real.log 2-f^2/(2*N)-(r c:ℝ)^2/(2*V)-r c*n/pwr c)
 let z:=normalizer b H K r
 { C:=tokens D K c r (admB b H)
   source:=fun i=>
     let R:=leftV i.1
     let l:=h*(∑ e∈free H R,(1+bias b H e)/2) -
       q*((clean c H R).card/pwr (Nat.choose c 2))+q*centerB b H R
     tiltWeight (free H R) (clean c H R) h q (-l) (z R)
   raw:=fun i=>a*partWeight b H i.2/z (leftV i.1)
   norm:=D.card*multiplicity M c r*a
   near:=fun i u=>98/100*(M:ℝ) < cores i.2 u.2
   farCost:=fun i u=>
     let R:=leftV i.1
     let T:=leftV u.1
     let l:=(R∩T).card
     let I:=Ipair i.2 u.2
     Real.exp (I*(Real.log 2+powN n (-45/100)) +
       xi^2*d l+q^2*nu l c +
       xi*(((inside i.2∩pairs T).card:ℝ)+(inside u.2∩pairs R).card) -
       q*(countIn c i.2 T+countIn c u.2 R))
   loss:=Real.exp (2*powN n (1/5))
   cap:=Real.exp (powN n (1/10)) }
def Thin (b k:ℕ) (H:Fam n) (j:ℕ) (r:Profile):Prop:=
 j<=k∧j∈maxSet H∧typical n b H ∧
 thinT n<=value b k H j∧value b k H j=sparseD b k H ∧
 ((H.card-j:ℕ):ℝ)<=2*nu n b*powN n (-1/750) ∧
 ProfileOK n (n-b*j) (k-j) (b-1) r
def Thick (b k:ℕ) (y:ℝ) (H:Fam n) (M K:ℕ) (r:Profile):Prop:=
 Good b k y H∧bitTilt b H∧(retained b k y H M K).Nonempty ∧
 Params n M K (b-1) ∧
 bigT n-4*Real.log n<=Real.log (retained b k y H M K).card+S M K (b-1) ∧
 ProfileOK n M K (b-1) r
def route (n b:ℕ) (x:ℝ) (k:ℕ) (H:Fam n) (T:Trial n):Prop:=
 2<=b∧Base n k∧(fibers b H).Nonempty ∧
 ((x<=996/1000∧∃ j r,Thin b k H j r∧T=sparseTrial b k H j r) ∨
  (996/1000 < x∧∃ M K r,Thick b k (x-1) H M K r∧T=denseTrial b k (x-1) H M K r))
lemma availProper {b:Nat}{H:U2 n}{G:T9 n}(hb:2<=b)
   (hg:G∈V5 b H):V3 G (available b H):=by
 have h:V3 G H:=by
   have e:U3 b G=H:=(O6 hg).2
   rw[<-e]
   exact λ U hU=>(O6 hU).2.2
 intro U hu
 rcases S1 hu with t|t
 · exact h U t
 obtain⟨c,d'⟩:=(O6 t).2
 intro v hv w hw e
 have i:=iH hv (S6 hw)
 obtain⟨V,a,j,l⟩:=exists_subsuperset_card_eq i ((kZ e.ne).le.trans hb) (by omega)
 exact h V (d' (O9 ⟨j,l⟩)) v (a (by simp)) w (a (by simp)) e
lemma validOf {b k K c:Nat}{H:U2 n}{D:Finset (U2 n)}{r:Profile}
   {ok:U2 n->Prop} {T:Trial n}
   (ht:T.C=tokens D K c r ok) (hb:2<=b)
   (hd:∀ P∈D,P⊆available b H∧P.card+K<=k) :
   T.Valid (V5 b H) k:=by
 intro G hg hc
 apply sum_eq_zero
 intro i hi
 rw[ht] at hi
 obtain⟨hp,hq,_⟩:=(O6 hi).2
 obtain⟨a,j⟩:=hd i.1 hp
 simp only[shapes,bins,ac,hR,jF] at hq
 obtain⟨_,t,u,_⟩:=hq.1
 apply bA
 intro v
 have properAll:V3 G (i.1∪i.2):=by
   intro U h
   rcases S1 h with h|h
   · exact availProper hb hg U (a h)
   exact v U h
 apply hc.not_ge
 refine(colorBy properAll ?_).trans ((card_union_le _ _).trans (by rwa[u]))
 intro w
 by_cases p:w∈U9 i.1
 · obtain⟨U,hU,m⟩:=Q8 p
   exact⟨U,S2 (Or.inl hU),m⟩
 have y:w∈U9 i.2:=by rw[t];exact P1 ⟨hR _,p⟩
 obtain⟨U,hU,m⟩:=Q8 y
 exact⟨U,S2 (Or.inr hU),m⟩
lemma routeOK {b k:Nat}{x:Real}{H:U2 n}{T:Trial n}(ht:route n b x k H T) :
   T.Valid (V5 b H) k∧T.TiltOK:=by
 rcases ht with ⟨hb,_,_,⟨_,j,r,h,rfl⟩|⟨_,M,K,r,_,rfl⟩⟩
 · refine⟨validOf (D:=matchings H j) (K:=k-j) (c:=b-1) (r:=r)
     (ok:=admissS H) rfl hb ?_,λ _ _=>clipOK _ _ _ _ _ _ _⟩
   intro P hp
   obtain⟨p,u,_⟩:=O6 hp
   exact⟨(R8 p).trans fK,by rw[u,kN h.1]⟩
 refine⟨validOf (D:=retained b k (x-1) H M K) (K:=K) (c:=b-1) (r:=r)
   (ok:=admB b H) rfl hb ?_,λ _ _=>clipOK _ _ _ _ _ _ _⟩
 intro P hp
 obtain⟨p,_,q⟩:=O6 hp
 exact⟨R8 (O6 (O6 p).1).1,q.le⟩
lemma prMono {A B:T9 n->Prop}(h:∀ G,A G->B G) :
     pr n A<=pr n B:=by
   unfold pr
   apply div_le_div_of_nonneg_right _ (by positivity)
   apply P3
   apply aC
   intro G hG
   exact O7 ⟨hR _,h G (O6 hG).2⟩
lemma unionPr (A B:T9 n->Prop) :
   pr n (λ G=>A G∨B G)<=pr n A+pr n B:=by
 unfold pr
 rw[<-add_div]
 apply div_le_div_of_nonneg_right _ (by positivity)
 rw[<-dI,aB]
 refine aM (aC ?_) (card_union_le _ _)
 intro G hG
 simp only[ac,hR,jF,bF] at hG ⊢
 exact hG
def probNear (count : ℕ) (center radius : ℝ) :=
  pr count fun graph => |(chi graph : ℝ) - center| < radius
def Hot (b:ℕ) (x:ℝ) (k:ℕ) (H:Fam n):=∃ T,route n b x k H T
def width (n:ℕ):=powN n (1/100)/3
def score (b:ℕ) (x:ℝ) (k:ℕ) (H:Fam n):=
 if x<=996/1000 then sparseD b k H else Real.log (ZZ b k H (frac (x-1)))
def threshold (n:ℕ) (x:ℝ):=if x<=996/1000 then thinT n else bigT n
def Short (n k l:ℕ):=Win n l∧k < l∧(l:ℝ)<=(k:ℝ)+1+powN n (1/100)
def Reg (p:ℕ->ℕ->ℝ->Prop):Prop:=
 ∀ᶠ n:ℕ in atTop,∀ b x,RangeOK n b x->p n b x
def Noise (n b:ℕ) (x:ℝ) (m:ℕ) (G:Graph n):=
 ¬ Win n (min (chi G) m)∨score b x (min (chi G) m) (family b G) < -threshold n x
def Gap (b:ℕ) (x:ℝ) (k:ℕ) (H:Fam n):=
 score b x k H < threshold n x ∧
   ∃ l,Short n k l∧-threshold n x<=score b x l H
def Clipped:=Reg fun n b x=>∃ m,pr n (Noise n b x m)<=1/20
def Jump:=Reg fun n b x=>∀ k,Base n k->pr n (fun G=>Gap b x k (family b G))<=1/40
def Supply:=Reg fun n b x=>∀ k,Base n k ->
 pr n (fun G=>threshold n x<=score b x k (family b G)∧¬Hot b x k (family b G))<=1/40
def Locate:=Reg fun n b x=>∀ a:ℝ,
   probNear n a (width n)<=1/10 ∨
   ∃ k,probNear n a (width n)<=1/10 +
     pr n (fun G=>Hot b x k (family b G)∧k < chi G)
lemma locate:Clipped->Jump->Supply->Locate:=by
 intro ll jj ss
 filter_upwards[ll,jj,ss] with n l j s
 intro b x h a
 obtain⟨r,low⟩:=l b x h
 have near (G:T9 n) (u:|(chi G:Real)-a| < width n) :
     |((min (chi G) r:Nat):Real)-min a r| < width n:=by
   rw[Nat.cast_min]
   have v:0 < width n:=(abs_nonneg _).trans_lt u
   obtain⟨i,t⟩:=abs_lt.mp u
   rw[abs_lt]
   simp only[min_def]
   split_ifs <;> constructor <;> linarith
 have L3 (n:Nat) (a:Real) :
     probNear n a (width n)=pr n (λ G=>|(chi G:Real)-a| < width n):=by
   unfold probNear pr
   congr 2
 have L4 {a:Real} (h:∃ l:Nat,Win n l∧|(l:Real)-a| < width n) :
     ∃ k:Nat,Base n k∧∀ l:Nat,Win n l->|(l:Real)-a| < width n->Short n k l:=by
   obtain⟨hw,ha⟩:=Nat.find_spec h
   have ht:=hw.1
   have he:Nat.find h-1+1=Nat.find h:=by omega
   refine⟨Nat.find h-1,by unfold Base;rwa[he],?_⟩
   intro l hl hl'
   have hm:=Nat.find_min' h (show Win n l∧|(l:Real)-a| < width n from ⟨hl,hl'⟩)
   refine⟨hl,by omega,?_⟩
   have hc:((Nat.find h-1:Nat):Real)+1=(Nat.find h:Real):=by exact_mod_cast he
   unfold width at ha hl'
   have hp:0<=U6 n (1/100):=by unfold U6;positivity
   linarith! only[hc,hp,(abs_lt.mp ha).1,(abs_lt.mp hl').2]
 rw[L3]
 by_cases hi:∃ m:Nat,Win n m∧|(m:Real)-min a r| < width n
 · obtain⟨k,hk,cv⟩:=L4 hi
   refine Or.inr ⟨k,?_⟩
   let A:=λ G:T9 n=>Gap b x k (U3 b G)
   let B:=λ G:T9 n=>threshold n x<=score b x k (U3 b G)∧¬Hot b x k (U3 b G)
   let C:=λ G:T9 n=>Hot b x k (U3 b G)∧k < chi G
   have sub:∀ G:T9 n,|(chi G:Real)-a| < width n->Noise n b x r G∨A G∨B G∨C G:=by
     intro G hg
     by_cases m:Noise n b x r G
     · exact Or.inl m
     unfold Noise at m
     push Not at m
     have p:=cv _ m.1 (near G hg)
     by_cases u:score b x k (U3 b G) < threshold n x
     · exact Or.inr (.inl ⟨u,_,p,m.2⟩)
     by_cases t:Hot b x k (U3 b G)
     · exact Or.inr (.inr (.inr ⟨t,p.2.1.trans_le (gC _ _)⟩))
     exact Or.inr (.inr (.inl ⟨le_of_not_gt u,t⟩))
   have ha:pr n A<=1/40:=j b x h k hk
   have hb:pr n B<=1/40:=s b x h k hk
   refine(prMono sub).trans ((unionPr _ _).trans ?_)
   change _<=1/10+pr n C
   linarith only[low,ha,hb,unionPr A (λ G=>B G∨C G),unionPr B C]
 left
 refine aM (prMono ?_) (low.trans (by norm_num))
 exact λ G hG=>Or.inl λ hw=>hi ⟨_,hw,near G hG⟩
lemma pickBatch {α β:Type}[DecidableEq β](s:Finset α)(t:Finset β)(f:α->β)
   (w:β->Real) (u:Real) (map:∀ a∈s,f a∈t)
   (hp:0 < ∑ a∈s,w (f a)) (hb:u<=∑ a∈s,w (f a)) :
   ∃ b∈t,let d:=s.filter λ a=>f a=b;d.Nonempty∧u<=t.card*((d.card:Real)*w b):=by
 let d:=λ b=>s.filter λ a=>f a=b
 let g:=λ b=>((d b).card:Real)*w b
 have h:∑ a∈s,w (f a)=∑ b∈t,g b:=by
   rw[<-hH map]
   apply aX rfl
   intro b _
   calc
     _=∑ _a∈d b,w b:=aX rfl λ a ha=>congrArg w (O6 ha).2
     _=_:=by rw[sum_const,aD]
 rw[h] at hp hb
 have ht:t.Nonempty:=by
   by_contra h'
   simp[T7 h'] at hp
 obtain⟨b,m,l⟩:=exists_max_image t g ht
 have z:=aE l
 rw[sum_const,aD] at z
 refine⟨b,m,?_,hb.trans z⟩
 have r:=hp.trans_le z
 change (d b).Nonempty
 by_contra h'
 simp[g,T7 h'] at r
lemma largeClass {b k:Nat}{y:Real}{H:U2 n}(hn:4<=n)(hk:Base n k)
   (h:HalfGood b k y H)
   (hm:∀ P∈chosen b k y H,Params n (V0 P).card (k-P.card) (b-1))
   (hz:bigT n<=Real.log (ZZ b k H (frac y))) :
   ∃ M K,(retained b k y H M K).Nonempty∧Params n M K (b-1) ∧
     bigT n-4*Real.log n<=Real.log (retained b k y H M K).card+S M K (b-1):=by
 let f:=λ P:U2 n=>((V0 P).card,k-P.card)
 let t:=range (n+1)×ˢrange (n+1)
 let w:=λ u:Nat×Nat=>Real.exp (S u.1 u.2 (b-1))
 let Z:=ZZ b k H (frac y)
 have nn:(4:Real)<=n:=by exact_mod_cast hn
 have np:(0:Real) < n:=by linarith
 have zp:0 < Z:=by
   have z:0<=Z:=sum_nonneg λ _ _=>(iB _).le
   apply z.lt_of_ne
   intro e
   change bigT n<=Real.log Z at hz
   rw[<-e,Real.log_zero] at hz
   exact(jX np (21/100)).not_ge hz
 have map:∀ P∈chosen b k y H,f P∈t:=by
   intro P _
   have m:(V0 P).card<=n:=by simpa using gA (V0 P)
   have l:=hk.2.1
   exact S8 ⟨S4 (Nat.lt_succ_of_le m),S4 (by dsimp[f];omega)⟩
 obtain⟨⟨M,K⟩,_,hd,hw⟩:=pickBatch _ _ _ w (Z/2) map
   ((kL zp (by norm_num:(0:Real)<2)).trans_le h) h
 have eq:(chosen b k y H).filter (λ P=>f P=(M,K))=retained b k y H M K:=by
   ext P
   simp only[retained,ac,f,Prod.mk.injEq]
   apply and_congr_right
   intro hp
   have:=(hm P hp).2.2.1
   omega
 rw[eq] at hd hw
 obtain⟨P,hp⟩:=hd
 obtain⟨a,c,d'⟩:=O6 hp
 have pm:=hm P a
 rw[c,show k-P.card=K by omega] at pm
 have de:(retained b k y H M K).Nonempty:=⟨P,hp⟩
 refine⟨M,K,de,pm,?_⟩
 let D:=(retained b k y H M K).card
 have dp:(0:Real) < D:=P7 (P9 de)
 have e:2*(t.card:Real)<=(n:Real)^4:=by
   simp only[t,iT,card_range,ku,dI,kj]
   nlinarith[bH ((n:Real)^2-3)]
 have ub:Z<=(n:Real)^4*((D:Real)*Real.exp (S M K (b-1))):=by
   refine aM ?_ (mulR e (by positivity))
   rw[aT]
   exact(div_le_iff₀' (by norm_num:(0:Real)<2)).mp hw
 have v:=gL zp ub
 rw[fj (by positivity) (by positivity),hL,fj dp.ne'
   (iB _).ne',nj] at v
 norm_num at v
 change bigT n<=Real.log Z at hz
 change _<=Real.log D+_
 linarith
def Profiles:=∀ᶠ n:ℕ in atTop,∀ M K c,Params n M K c->∃ r,ProfileOK n M K c r
def Suitable (b:ℕ) (x:ℝ) (k:ℕ) (H:Fam n):Prop:=
 2<=b ∧
 if x<=996/1000 then
   typical n b H∧∃ j,j∈maxSet H∧value b k H j=sparseD b k H ∧
     ((H.card-j:ℕ):ℝ)<=2*nu n b*powN n (-1/750)∧Params n (n-b*j) (k-j) (b-1)
 else
   Good b k (x-1) H∧bitTilt b H ∧
   ∀ P∈chosen b k (x-1) H,Params n (leftV P).card (k-P.card) (b-1)
def Regularity:=Reg fun n b x=>∀ k,Base n k ->
 pr n (fun G=>¬Suitable b x k (family b G))<=1/40
lemma supply:Profiles->Regularity->Supply:=by
 intro p h
 filter_upwards[p,h,eventually_ge_atTop 4] with n prof reg hn
 intro b x hx k hk
 refine aM (prMono ?_) (reg b x hx k hk)
 rintro G ⟨hs,hc⟩
 let H:=U3 b G
 have hf:(V5 b H).Nonempty:=⟨G,O7 ⟨hR _,rfl⟩⟩
 rintro⟨hb,ht⟩
 apply hc
 by_cases e:x<=996/1000
 · rw[aZ e] at ht
   obtain⟨u,j,hm,he,hu,hp⟩:=ht
   obtain⟨r,hr⟩:=prof _ _ _ hp
   simp only[score,threshold,aZ e] at hs
   have:=hp.2.2.1
   exact⟨_,hb,hk,hf,Or.inl ⟨e,j,r,⟨by omega,hm,u,hs.trans_eq he.symm,he,hu,hr⟩,rfl⟩⟩
 rw[bA e] at ht
 obtain⟨u,i,t⟩:=ht
 simp only[score,threshold,bA e] at hs
 obtain⟨M,K,q,a,g'⟩:=largeClass hn hk u.2.2 t hs
 obtain⟨r,hr⟩:=prof _ _ _ a
 exact⟨_,hb,hk,hf,Or.inr ⟨jI e,M,K,r,⟨u,i,q,a,g',hr⟩,rfl⟩⟩
def frequency (b:ℕ) (H:Fam n):=((fibers b H).card:ℝ)/Fintype.card (Graph n)
def forced (b:ℕ) (H P:Fam n) (W:Graph n->ℝ):ℝ:=
 Real.exp (-((inside (H∪P)).card:ℝ)*Real.log 2) *
 av ((allG n).filter fun G=>proper G (H∪P)) (fun G=>if family b G=H then W G else 0)
def gated (P:Fam n) (W:Graph n->ℝ) (G:Graph n):=if proper G P then W G else 0
lemma proper_union (G:T9 n)(P Q:U2 n) :
   V3 G (P∪Q)↔V3 G P∧V3 G Q:=by
 simp only[V3,bF]
 grind
lemma planting (b:Nat)(H P:U2 n)(W:T9 n->Real)(hs:(V5 b H).Nonempty) :
   forced b H P W=av (V5 b H) (gated P W)*frequency b H:=by
 let D:=(allG n).filter λ G=>V3 G (H∪P)
 have eq:(∑ G∈D,if U3 b G=H then W G else 0) =
     ∑ G∈V5 b H,gated P W G:=by
   simp only[D,allG,V5,fiber,bv,gated]
   apply aX rfl
   intro G _
   by_cases e:U3 b G=H
   · have h:V3 G H:=by
       rw[<-e]
       exact λ U hu=>(O6 hu).2.2
     simp[e,h,proper_union]
   simp[e]
 have hp:=(P7 (P9 hs):(0:Real) < (V5 b H).card)
 have cp:(0:Real) < iE (T9 n):=by positivity
 unfold forced frequency av
 rw[eq,countExp]
 field_simp
def Single (b:ℕ) (H:Fam n) (T:Trial n):=
 ∀ i∈T.C,
   let w:=T.source i
   let m:=T.raw i*frequency b H
   (1-ε/2)*m<=forced b H i.2 w ∧
   ∃ t:ℝ,0<=t ∧
     forced b H i.2 (fun G=>w G*(w G/T.loss)^t)<=ε/2*m
def Pair (b:ℕ) (H:Fam n) (T:Trial n):=
 ∀ i∈T.C,∀ j∈T.C,¬T.near i j ->
   forced b H (i.2∪j.2) (fun G=>T.source i G*T.source j G) <=
     (1+ε)*(T.raw i*T.raw j*T.farCost i j)*frequency b H
lemma truncateMean (w u t:Real)(hw:0<=w)(hu:0 < u)(ht:0<=t) :
   w-w*(w/u)^t<=min w u:=by
 have h:=Real.rpow_nonneg (div_nonneg hw hu.le) t
 refine le_min (eD _ (ak hw h)) ?_
 rcases jC w u with l|l
 · exact(eD _ (ak hw h)).trans l
 have:=mulL (Real.one_le_rpow ((one_le_div hu).mpr l) ht) hw
 linarith
lemma useForcing {b:Nat}{H:U2 n}{T:Trial n}
   (hs:(V5 b H).Nonempty) (ht:T.TiltOK) (hu:0 < T.loss)
   (h₁:Single b H T) (h₂:Pair b H T) :
   T.First (V5 b H)∧T.Far (V5 b H):=by
 have hf:0 < frequency b H:=by
   unfold frequency
   exact kL (P7 (P9 hs)) (by positivity)
 have p (i) (hi:i∈T.C) (G):0<=T.source i G:=
   (((ht i hi).2 G).1.trans (gC _ _))
 constructor
 · intro i hi
   obtain⟨a,t,h,b'⟩:=h₁ i hi
   rw[planting _ _ _ _ hs] at a b'
   apply cancelR _ hf
   have m:av (V5 b H) (gated i.2 (T.source i)) -
       av (V5 b H) (gated i.2 (λ G=>T.source i G*(T.source i G/T.loss)^t)) <=
       av (V5 b H) (T.term i):=by
     unfold av
     rw[<-sub_div,<-bC]
     refine div_le_div_of_nonneg_right (aE ?_) (by positivity)
     intro G _
     by_cases e:V3 G i.2
     · simpa only[gated,Trial.term,Trial.tilt,aZ e] using
         truncateMean _ _ _ (p i hi G) hu h
     simp[gated,Trial.term,e]
   linarith only[a,b',mulR m hf.le]
 intro i hi j hj h
 have d':=h₂ i hi j hj h
 rw[planting _ _ _ _ hs] at d'
 apply cancelR _ hf
 refine aM (mulR ?_ hf.le) d'
 refine div_le_div_of_nonneg_right (aE ?_) (by positivity)
 intro G _
 by_cases e:V3 G i.2
 · by_cases f:V3 G j.2
   · simp only[gated,Trial.term,proper_union,e,f,jF,if_true]
     exact bk (gC _ _) (gC _ _) (((ht j hj).2 G).1) (p i hi G)
   simp[gated,Trial.term,proper_union,f]
 simp[gated,Trial.term,proper_union,e]
section
open Real
variable {b k:ℕ} {x:ℝ}
lemma tiny_pow (n j:Nat):U5 n^j=U6 n ((j:Real)/1000):=by
 unfold U5 U6
 rw[<-rpow_mul_natCast (V2 n)]
 ring_nf
lemma nuSize (h:U4 n b x) :
   4<=(n:Real)∧2<=b∧1000*(b:Real)<=n∧(b:Real)<=3*log n∧1<=nu n b ∧
   (n:Real)^2<=2*(U5 n)^2*V6 (b-1) ∧
   (n:Real)*nu n b<=2*(U5 n)^2*nu n (b-1):=by
 obtain⟨hl,hu,_,hs,e⟩:=largeScale h.big
 have u:=gG
 have v:=hI
 have l:0 < L n:=by linarith
 have p:0 < log 2:=by linarith
 have nn:4<=(n:Real):=by linarith[h.big]
 have np:0 < (n:Real):=by linarith
 obtain⟨r,j⟩:=h.bL
 have bp:(2:Real)<=b:=by linarith
 have ha:1<=b:=by exact_mod_cast (show(1:Real)<=b by linarith)
 have hb:b<=n:=by exact_mod_cast (show(b:Real)<=n by linarith)
 have hm:1<=nu n b:=by rw[h.mean];exact one_le_rpow (by linarith) (by linarith[h.lo])
 have hg:g n*log 2=2*log n-2*log (L n)-2*log 2:=by
   unfold g
   rw[nI,nI,bI _ p.ne',aT,<-e]
 have a:(n:Real)^2<=2*(U5 n)^2*V6 (b-1):=by
   apply aM (b:=2*(L n)^2*V6 (b-1))
   · unfold V6
     apply(fD (by positivity) (by positivity)).mp
     rw[fj (by positivity) (by positivity),fj (by norm_num) (by positivity),
       hL,hL,hL,gX ha,kj]
     push_cast
     linarith only[hg,mulR h.gap.1 p.le,u]
   exact mulR (mulL
     (powL l.le h.small.1 2) (by norm_num)) (by unfold V6;positivity)
 refine⟨nn,by exact_mod_cast bp,by linarith,?_,hm,a,?_⟩
 · linarith only[j,e,mulL u.le l.le,hl]
 have he:nu n b*(b:Real)*V6 (b-1) =
     nu n (b-1)*((n:Real)-(b-1:Nat)):=by
   have ht:=congrArg (Nat.cast:Nat->Real) (fX n (b-1))
   rw[Nat.sub_add_cancel ha,ku,ku,gX (by omega)] at ht
   have hd:-d b+((b-1:Nat):Real)=-d (b-1):=by
     unfold d
     rw[cG,cG,gX ha,kj]
     ring
   unfold nu V6
   rw[<-fH,show ∀ a b c e:Real,a*b*c*e=a*c*(b*e) by intros;ring,
     <-hN (by norm_num:(0:Real) < 2),hd,ht]
   ring
 have hv:0<=nu n (b-1):=by unfold nu;positivity
 have hi:nu n b*V6 (b-1)<=nu n (b-1)*n:=by
   have ht:=mulL (show 1<=(b:Real) by linarith)
     (show 0<=nu n b*V6 (b-1) by unfold V6 nu;positivity)
   linarith only[ht,he,ak hv (V2 (b-1))]
 apply cancelR _ np
 linarith only[mulL hi (bH (U5 n)),
   mulL a (show 0<=nu n b by linarith)]
lemma ratioNu {m c:Nat}{a:Real}(ha:0<=a)(h:a*n+c<=m) :
   a^c*nu n c<=nu m c:=by
 have i:c<=m:=P2 ((ej
   (ak ha (V2 n))).trans h)
 have j:a*n<=((m+1-c:Nat):Real):=by rw[gX (by omega),nB];linarith
 unfold nu
 rw[<-aT]
 apply mulR _ (by positivity)
 refine(mulL (Nat.choose_le_pow_div c n) (iL ha _)).trans ?_
 rw[<-hJ,<-mX]
 exact(div_le_div_of_nonneg_right (powL (by positivity) j c) (by positivity)).trans
   (Nat.pow_le_choose _ _)
end
section
open Real
variable {b k:ℕ} {x:ℝ}
lemma fracBound (y:Real)(hy:-1/100<=y) :
   let a:=1-frac y-1/1000
   0 < a∧a<=1∧3*(1/a-1)<=y+195/1000:=by
 dsimp[frac]
 split_ifs <;> norm_num <;> linarith
lemma denseNu {M:Nat}(h:U4 n b x)(hx:996/1000 < x)
   (hm:(n:Real)-M<=frac (x-1)*n) :
   (n:Real)^2<=U5 n^200*nu M (b-1):=by
 obtain⟨nn,_,s,l,_,_,u⟩:=nuSize h
 have np:0 < (n:Real):=by linarith
 let a:=1-frac (x-1)-1/1000
 obtain⟨p,q,r⟩:=fracBound (x-1) (by linarith)
 have cb:((b-1:Nat):Real)<=b:=P3 (cJ _ _)
 have j:U6 n (1-x-195/1000)<=a^(b-1):=by
   have lp:0<=log n:=lA (by linarith)
   have z:log a<=0:=log_nonpos p.le q
   have i:=cX (show 0 < 1/a from one_div_pos.mpr p)
   rw[ko one_ne_zero p.ne',log_one] at i
   have f:1-x-195/1000<=3*log a:=by change 3*(1/a-1)<=_ at r;linarith
   unfold U6
   apply(fD (jX np _) (jE p _)).mp
   rw[eX np,hL]
   linarith only[mulR f lp,mul_le_mul_of_nonpos_right (cb.trans l) z]
 have m:a*n+((b-1:Nat):Real)<=M:=by unfold a;linarith
 have z:U6 n (1-x-195/1000)*nu n (b-1)<=nu M (b-1):=
   (mulR j (by unfold nu;positivity)).trans (ratioNu p.le m)
 have w:(n:Real)^2=(n*nu n b)*U6 n (1-x-195/1000)*U5 n^195:=by
   rw[h.mean,tiny_pow]
   unfold U6
   rw[aT,aT,<-hN np,<-hN np]
   rw[show x+(1-x-195/1000+(↑(195:Nat):Real)/1000)=1 by push_cast;ring,rpow_one,sq]
 have gt:=h.small.2.2.2
 calc
   _=_:=w
   _<=(2*U5 n^2*nu n (b-1))*U6 n (1-x-195/1000)*U5 n^195:=
     mulR (mulR u (rpow_nonneg np.le _)) (by positivity)
   _=2*U5 n^197*(U6 n (1-x-195/1000)*nu n (b-1)):=by ring
   _<=2*U5 n^197*nu M (b-1):=mulL z (by positivity)
   _<=_:=by
     apply mulR _ (by unfold nu;positivity)
     have v:1<=U5 n:=by linarith
     refine aM ?_ (powR v (by decide:198<=200))
     rw[pow_succ' (U5 n) 197]
     exact mulR (by linarith only[gt]) (by positivity)
end
section
open Real
variable {b k:ℕ} {x:ℝ}
lemma thinBudget (h:U4 n b x)(hx:x<=996/1000) :
   6*U5 n^2*nu n b<=n:=by
 have a:=h.small.2.2.2
 have nn:=(nuSize h).1
 have g:6*U5 n^2<=U5 n^4:=by
   nlinarith only[mulR (show 6<=U5 n^2 by nlinarith) (bH (U5 n))]
 refine(mulR g (by unfold nu;positivity:0<=nu n b)).trans ?_
 rw[tiny_pow,h.mean]
 unfold U6
 rw[<-hN (by linarith:(0:Real)<n)]
 simpa using expInc (by linarith:(1:Real)<=n)
   (by push_cast;linarith:(↑(4:Nat):Real)/1000+x<=1)
lemma sparseNu {M:Nat}(h:U4 n b x)(hx:x<=996/1000)
   (hm:(n:Real)-M<=2*U5 n*nu n b) :
   let V:=nu n (b-1)
   let W:=nu M (b-1)
   0 < V∧0 < W∧V<=2*W∧(V-W)*n<=3*U5 n^2*nu n b*V:=by
 intro V W
 obtain⟨nn,_,_,_,z,_,s⟩:=nuSize h
 have np:0 < (n:Real):=by linarith
 have vp:0 < V:=pos_of_mul_pos_right
   ((mul_pos np (show 0 < nu n b by linarith)).trans_le s) (by positivity)
 have t:=h.small.2.2.2
 have cb:((b-1:Nat):Real)<=U5 n:=
   (P3 (cJ _ _)).trans h.small.2.1
 have q:=thinBudget h hx
 let u:=3*U5 n*nu n b/n
 have un:u*n=3*U5 n*nu n b:=bI _ np.ne'
 have up:0<=u:=by unfold u;positivity
 have ul:u<=1:=by
   apply(bW np).mpr
   nlinarith only[q,mulR (show 3*U5 n<=6*U5 n^2 by nlinarith)
     (show 0<=nu n b by linarith)]
 have r:(1-u)*n+((b-1:Nat):Real)<=M:=by
   linarith only[un,cb,hm,mulL z (by linarith:0<=U5 n)]
 have j:(1-U5 n*u)*V<=W:=by
   refine aM (mulR ?_ vp.le) (ratioNu (by linarith) r)
   rw[sub_eq_add_neg 1 u]
   exact aM (by linarith only[mulR cb up])
     (one_add_mul_le_pow (by linarith:-2<=-u) (b-1))
 have d':(V-W)*n<=3*U5 n^2*nu n b*V:=by
   linarith only[mulR j np.le,congrArg (λ a=>U5 n*V*a) un]
 have v:V<=2*W:=by
   apply cancelR _ np
   linarith only[d',mulR q vp.le]
 exact⟨vp,by linarith,v,d'⟩
lemma thinCorrection {m z V W t r a:Real}
   (p:0 < m) (z₁:1<=z) (v:0 < V) (w:0 < W) (u:V<=2*W)
   (d':(V-W)*m<=3*t^2*z*V) (q:m*z<=2*t^2*V) (t₁:1000<=t)
   (r₀:0<=r) (r₁:r<=m) (ra:r-a<=t^4) :
   r^2/(2*W)-a^2/(2*V)<=8*t^6:=by
 have r₂:r^2<=m^2:=by gcongr
 have d₁:r^2/(2*W)-r^2/(2*V)<=6*t^4:=by
   rw[div_sub_div _ _ (by positivity) (by positivity)]
   apply(bW (by positivity)).mpr
   have j:m*z<=4*t^2*W:=by linarith only[q,mulL u (bH t)]
   have l:m^2*(V-W)<=12*t^4*V*W:=by
     linarith only[mulR d' p.le,
       mulR j (show 0<=t^2*V by positivity)]
   rcases jC V W with h|h
   · linarith only[mulR h (bH r),show 0<=t^4*V*W by positivity]
   linarith only[l,mulR r₂ (sub_nonneg.mpr h)]
 have d₂:r^2/(2*V)-a^2/(2*V)<=2*t^6:=by
   rw[<-sub_div]
   apply(bW (by positivity)).mpr
   have y:m<=2*t^2*V:=(gy p.le z₁).trans q
   linarith only[bH (r-a),mulR ra r₀,
     mulR (r₁.trans y) (show 0<=t^4 by positivity)]
 have f:=powR (show 1<=t by linarith) (by decide:4<=6)
 linarith only[d₁,d₂,f]
end
section
open Real
variable {b k c M K:ℕ} {x:ℝ} {r:Profile}
lemma roundBounds (h:Rounded n M K c r)(hc:1<=c) :
   (r c:Real)<=M∧(r c:Real)-topCount M K c<=(L n)^4 ∧
   0<=edgesIn c r∧edgesIn c r<=(M:Real)*c:=by
 have ci:=mem_Icc.mpr ⟨hc,le_refl c⟩
 have a:r c<=M:=by
   rw[<-h.2.1]
   exact aM (Nat.le_mul_of_pos_left _ hc) (gD (f:=λ i=>i*r i) (λ _ _=>lK _) ci)
 have e:=h.2.2.2.2
 refine⟨P3 a,(le_abs_self _).trans ((gD (λ _ _=>abs_nonneg _) ci).trans e),
   sum_nonneg (λ _ _=>by unfold d;positivity),?_⟩
 rw[<-h.2.1,fu,sum_mul]
 apply aE
 intro i hi
 have hi':(i:Real)<=c:=P3 (mem_Icc.mp hi).2
 have j:d i<=(i:Real)*c:=by
   rw[d,cG]
   nlinarith[show(0:Real)<=i by positivity]
 rw[ku]
 linarith only[mulL j (V2 (r i))]
lemma mult_pos (M c:Nat)(r:Profile):0 < multiplicity M c r:=
 kL (P7 (Nat.factorial_pos _)) (prod_pos λ _ _=>
   mul_pos (jE (P7 (Nat.factorial_pos _)) _) (P7 (Nat.factorial_pos _)))
lemma reserve {D N:Nat}(h:U4 n b x)
   (hc:c=b-1) (p:ProfileOK n M K c r) (hd:0 < D)
   (le:M<=n) (hl:85*n<=100*N)
   (s t:Real) (ht:U5 n^200<=t)
   (high:1000*t-4*log n<=log D+S M K c-s)
   (corr:(r c:Real)^2/(2*nu M c)-s<=t) :
   let f:=edgesIn c r
   let a:=exp (-f*log 2-f^2/(2*d N)-(r c:Real)^2/(2*nu M c)-r c*n/V6 c)
   let z:=D*multiplicity M c r*a
   0 < z∧exp (2*t)*exp (U6 n (1/10))<=ε*z:=by
 intro f a z
 obtain⟨nn,hb,_,_,_,b₂,_⟩:=nuSize h
 rw[<-hc] at b₂
 have n':(M:Real)<=n:=P3 le
 have y:85*(n:Real)<=100*N:=by exact_mod_cast hl
 have cn:1<=c:=by omega
 have cb:(c:Real)<=U5 n:=(P3 (by omega:c<=b)).trans h.small.2.1
 obtain⟨g₁,_,f₀,f₁⟩:=roundBounds p.1 cn
 have tp:=h.small.2.2.2
 have t₁:1<=U5 n:=by linarith
 have sub (j:Nat) (hj:j<=200):U5 n^j<=t:=(powR t₁ hj).trans ht
 have low:U5 n<=t:=by simpa using sub 1 (by decide)
 have e:f^2/(2*d N)<=4*U5 n^2:=by
   have a₀:(n:Real)^2<=4*(2*d N):=by
     rw[d,cG]
     nlinarith only[y,nn,ak (show 0<=100*(N:Real)-85*n by linarith)
       (show 0<=100*(N:Real)+85*n by positivity)]
   have a₁:0 < 2*d N:=by nlinarith only[nn,a₀]
   have a₂:f<=n*U5 n:=
     f₁.trans (bk n' cb (V2 _) (V2 _))
   apply(bW a₁).mpr
   linarith only[mulR a₀ (bH (U5 n)),powL f₀ a₂ 2]
 have j:(r c:Real)*n/V6 c<=2*U5 n^2:=by
   apply(bW (by unfold V6;positivity:0 < V6 c)).mpr
   linarith only[b₂,mulR (g₁.trans n') (V2 n)]
 have lg:U6 n (1/10)<=t:=by
   have m:=sub 100 (by decide)
   rw[tiny_pow] at m
   norm_num at m
   exact m
 have lp:=(largeScale h.big).1
 have a₈:=(powL (show 0<=L n by linarith) h.small.1 8).trans (sub 8 (by decide))
 have dp:0 < (D:Real):=P7 hd
 have bp:=mult_pos M c r
 have ap:0 < a:=iB _
 have zp:0 < z:=mul_pos (mul_pos dp bp) ap
 refine⟨zp,?_⟩
 have w:log z=log D+log (multiplicity M c r) +
     (-f*log 2-f^2/(2*d N)-(r c:Real)^2/(2*nu M c)-r c*n/V6 c):=by
   rw[show z=D*multiplicity M c r*a from rfl,fj (by positivity) ap.ne',
     fj dp.ne' bp.ne',show log a=_ from nj _]
 apply(fD (by positivity) (mul_pos (by norm_num[ε]) zp)).mp
 rw[fj (by positivity) (by positivity),nj,nj,fj (by norm_num[ε]) zp.ne',
   ε,ko one_ne_zero (by norm_num),log_one]
 have o:-(L n)^8<=log (multiplicity M c r)-f*log 2-S M K c:=(abs_le.mp p.2).1
 linarith only[o,w,a₈,e,j,sub 2 (by decide),corr,high,low,tp,h.small.2.2.1,lg,
   log_le_self (by norm_num:(0:Real)<=100)]
end
section
open Real
variable {b k M K j:ℕ} {x:ℝ} {r:Profile} {H:Fam n}
def Strong (T:Trial n):=0 < T.norm∧T.loss*T.cap<=ε*T.norm
lemma sparseMass (h:U4 n b x)(hx:x<=996/1000)(d':Thin b k H j r) :
   Strong (sparseTrial b k H j r):=by
 obtain⟨_,hj,ht,high,_,_,prf⟩:=d'
 obtain⟨nn,hb,_,_,z,_,q⟩:=nuSize h
 let m:=n-b*j
 let c:=b-1
 have a:j<=H.card:=Nat.lt_succ_iff.mp (S3 (O6 hj).1)
 have m':m<=n:=cJ _ _
 have sub:(n:Real)-m<=2*U5 n*nu n b:=by
   have e:n<=m+b*j:=by unfold m;omega
   have e':(n:Real)<=m+(b:Real)*j:=by exact_mod_cast e
   have g:=(P3 a).trans ht.1.1
   linarith only[e',bk h.small.2.1 g (V2 _) (by linarith[h.small.2.2.2])]
 obtain⟨v,w,u,i⟩:=sparseNu h hx sub
 have cn:1<=b-1:=by omega
 obtain⟨rl,rd,_⟩:=roundBounds prf.1 cn
 have tp:=h.small.2.2.2
 have t:1<=U5 n:=by linarith
 have p:0 < (n:Real):=by linarith
 have s:=thinCorrection p z v w u i q tp (V2 _)
   (rl.trans (P3 m')) (rd.trans (powL
     (by linarith only[(largeScale h.big).1]) h.small.1 4))
 have i₁:8*U5 n^6<=U5 n^249:=by
   refine aM ?_ (powR t (by decide:7<=249))
   rw[pow_succ' (U5 n) 6]
   exact mulR (by linarith) (by positivity)
 have i₂:1000*U5 n^249<=thinT n:=by
   have e:thinT n=U5 n^250:=by rw[tiny_pow];unfold thinT;norm_num
   rw[e,pow_succ' (U5 n) 249]
   exact mulR tp (by positivity)
 have dp:=P9 (O6 hj).2
 have o:=reserve h rfl prf dp m' (by omega:85*n<=100*n)
   ((topCount m (k-j) c)^2/(2*nu n c)) (U5 n^249)
   (powR t (by decide)) (by
     unfold value Dscore at high
     dsimp[m,c]
     linarith only[i₂,high,h.big]) (s.trans i₁)
 have e:U5 n^249=U6 n (249/1000):=by rw[tiny_pow];norm_num
 rw[e] at o
 exact o
set_option maxRecDepth 4096 in
lemma denseMass (h:U4 n b x)(hx:996/1000 < x)
   (d':Thick b k (x-1) H M K r) :
   Strong (denseTrial b k (x-1) H M K r):=by
 obtain⟨_,_,hd,pm,high,prf⟩:=d'
 obtain⟨P,hp⟩:=hd
 obtain⟨p,j,_⟩:=O6 hp
 have hm:(n:Real)-M<=frac (x-1)*n:=by
   have a:=(O6 (O6 p).1).2.2
   rw[V0,dV (bT _),bB] at j
   have l:(U9 P).card<=n:=by simpa using gA (U9 P)
   rw[<-j,gX l]
   linarith only[a]
 have w:=denseNu h hx hm
 have nn:=(nuSize h).1
 have hb:=(nuSize h).2.1
 have tp:=h.small.2.2.2
 have t:1<=U5 n:=by linarith
 have v:0 < nu M (b-1):=pos_of_mul_pos_right ((by nlinarith only[nn] :
   (0:Real)<(n:Real)^2).trans_le w) (by positivity)
 have a:1000*U5 n^200<=bigT n:=by
   have e:bigT n=U5 n^210:=by rw[tiny_pow];unfold bigT;norm_num
   rw[e]
   refine aM ?_ (powR t (by decide:201<=210))
   rw[pow_succ' (U5 n) 200]
   exact mulR tp (by positivity)
 have z:=(roundBounds prf.1 (by omega)).1.trans (P3 pm.2.1)
 have i:(r (b-1):Real)^2/(2*nu M (b-1))-0<=U5 n^200:=by
   rw[sub_zero]
   apply(bW (by positivity)).mpr
   linarith only[w,powL (V2 _) z 2,bH (n:Real)]
 have o:=reserve h rfl prf (P9 ⟨P,hp⟩) pm.2.1 pm.1 0 (U5 n^200)
   le_rfl (by linarith only[high,a]) i
 have e:U5 n^200=U6 n (1/5):=by rw[tiny_pow];norm_num
 rw[e] at o
 exact o
lemma routeMass {T:Trial n}(h:U4 n b x)(ht:route n b x k H T) :
   Strong T:=by
 rcases ht.2.2.2 with ⟨a,j,r,p,rfl⟩|⟨a,M,K,r,p,rfl⟩
 · exact sparseMass h a p
 exact denseMass h a p
end
section
open Real
variable {r:Profile} {H:Fam n} {x:ℝ} {A j k:ℕ}
variable{R U:Block n}{K c t:ℕ}
lemma L40_s1(ht:t∈Icc 1 c)(hu:U∈R.powersetCard t)(hr:0<r t): #{P∈shapes R (K+1) c r | U∈P}= #(shapes (R\U) K c (λ i=>if i=t then r i-1 else r i)):=by
 obtain⟨hs,rfl⟩:=ah.1 hu
 let q:=λ i=>if i=#U then r i-1 else r i
 have hn(P)(hp:P∈shapes (R\U) K c q):U∉P:=by
  obtain⟨a,ha⟩:=P8 (mem_Icc.1 ht).1
  intro h
  simp only[shapes,bins,ac] at hp
  exact(ag.1 (hp.1.2.2.1 ▸ (show a∈U9 P from bN.2 ⟨U,h,ha⟩):
   a∈R\U)).2 ha
 have e(P:U2 n)(h:U∉P):
   insert U P∈shapes R (K+1) c r↔P∈shapes (R\U) K c q:=by
  have ef(i:Nat): #{V∈insert U P | #V=i}=r i↔#{V∈P | #V=i}=q i:=by
   rw[filter_insert]
   split<;>simp only[q,dR (show U∉{V∈P | #V=i} by simp[h])]
   all_goals grind
  have ed:disj (insert U P)↔disj P∧Disjoint U (U9 P):=by
   simp[disj,Set.pairwise_insert,U9,disjoint_biUnion_right]
   grind[Disjoint.symm]
  have eu:Disjoint U (U9 P)∧U∪U9 P=R↔U9 P=R\U:=by
   simp[dO,bg,Finset.subset_iff] at hs ⊢
   grind
  simp only[shapes,bins,ac,hR,jF,ed,dR h,
   Nat.succ.injEq,forall_mem_insert,ef]
  rw[show U9 (insert U P)=U∪U9 P from biUnion_insert,<-eu]
  have:=mem_Icc.1 ht;tauto
 refine card_bij' (λ P _=>P.erase U) (λ P _=>insert U P) ?_ ?_ ?_ ?_
 ·intro P hp
  rw[<-e _ (notMem_erase _ _),insert_erase (ac.1 hp).2]
  exact(ac.1 hp).1
 ·exact λ P hp=>ac.2 ⟨(e P (hn P hp)).mpr hp,mem_insert_self ..⟩
 ·exact λ P hp=>insert_erase (ac.1 hp).2
 exact λ P hp=>erase_insert (hn P hp)
lemma L40_s2(hk:∑i∈Icc 1 c,r i=K)(hm:∑i∈Icc 1 c,i*r i=#R):
  let C:=shapes R K c r
  (#C:Real)=multiplicity #R c r∧
  ∀t∈Icc 1 c,∀f:U0 n->Real,(∑U∈R.powersetCard t,f U)<=0->
   (∑P∈C,∑U∈P with #U=t,f U)<=0:=by
 induction K generalizing R r with
 | zero=>
  have a:=(sum_eq_zero_iff_of_nonneg λ i _=>lK (r i)).mp hk
  have he:R=∅:=gx.1 (hm.symm.trans (sum_eq_zero λ i hi=>by simp[a i hi]))
  subst R
  have hs:shapes (∅:U0 n) 0 c r={∅}:=by
   ext P
   simp[shapes,bins]
   constructor
   ·tauto
   rintro rfl
   simp[disj,U9]
   exact λ i h j=>(a i (mem_Icc.2 ⟨h,j⟩)).symm
  have hw:(∏i∈Icc 1 c,(i.factorial:Real)^r i*(r i).factorial)=1:=
   prod_eq_one λ i hi=>by simp[a i hi]
  simp[hs,multiplicity,hw]
 | succ K ih=>
  let C:=shapes R (K+1) c r
  have e(t)(ht:t∈Icc 1 c)(hr:0<r t):
    (#C:Real)=multiplicity #R c r∧
    ∀f:U0 n->Real,(∑U∈R.powersetCard t,f U)<=0->
     (∑P∈C,∑U∈P with #U=t,f U)<=0:=by
   let q:=λ i=>if i=t then r i-1 else r i
   have hq(i):r i=q i+if i=t then 1 else 0:=by
    by_cases h:i=t<;>simp[q,h];omega
   have a:∑i∈Icc 1 c,q i=K:=by
    conv at hk=>lhs;arg 2;ext i;rw[hq i]
    simpa[aH,ht] using hk
   have b:(∑i∈Icc 1 c,i*q i)+t=#R:=by
    conv at hm=>lhs;arg 2;ext i;rw[hq i]
    simpa[eV,mul_ite,aH,ht] using hm
   let z:=multiplicity (#R-t) c q
   have hz:0<z:=by unfold z multiplicity;positivity
   have hf(f:U0 n->Real):
     (∑P∈C,∑U∈P with #U=t,f U)=z*∑U∈R.powersetCard t,f U:=by
    calc
     _=∑P∈C,∑U∈R.powersetCard t,if U∈P then f U else 0:=by
      refine aX rfl λ P hp=>?_
      rw[<-bv]
      simp only[C,shapes,bins,ac] at hp
      have hu:=hp.1.2.2.1
      congr 1
      ext U
      have h(hU:U∈P):U⊆R:=hu ▸ λ _ h=>bN.2 ⟨U,hU,h⟩
      simp only[ac,ah]
      tauto
     _=_:=by
      rw[fE,mul_sum]
      refine aX rfl λ U hu=>?_
      rw[<-bv,sum_const,aD,L40_s1 ht hu hr]
      have he:(R\U).card=#R-t:=by
       rw[dV (ah.1 hu).1,(ah.1 hu).2]
      rw[(ih a (show(∑i∈Icc 1 c,i*q i)=(R\U).card by omega)).1,he]
   refine⟨?_,λ f h=>(hf f).trans_le (mul_nonpos_of_nonneg_of_nonpos hz.le h)⟩
   have g:=hf λ _=>1
   have hc:=aX (s₁:=C) (g:=λ _=>(r t:Real)) rfl
    λ P hp=>show(∑U∈P with #U=t,(1:Real))=r t by
     simp only[C,shapes,ac] at hp
     simp[hp.2 t ht]
   rw[hc] at g;simp at g
   let W:=λ(p:Profile)(i:Nat)=>(i.factorial:Real)^p i*(p i).factorial
   have w:(∏i∈Icc 1 c,W r i)=(r t:Real)*t.factorial*∏i∈Icc 1 c,W q i:=by
    have u:(∏i∈(Icc 1 c).erase t,W r i)=∏i∈(Icc 1 c).erase t,W q i:=
     prod_congr rfl λ i hi=>by simp[W,q,(mem_erase.1 hi).1]
    rw[<-prod_erase_mul _ (W r) ht,<-prod_erase_mul _ (W q) ht,u]
    unfold W
    rw[show r t=q t+1 by simpa using hq t,Nat.factorial_succ,ku,iK]
    ring
   unfold multiplicity;apply(eq_div_iff (by positivity)).2
   rw[w,<-aT,<-aT,g,<-Nat.choose_mul_factorial_mul_factorial (show t<=#R by omega)]
   have h:=bI ((#R-t).factorial:Real) (show(∏i∈Icc 1 c,W q i)≠0 by unfold W;positivity)
   push_cast
   unfold z multiplicity
   unfold W at h ⊢
   linear_combination (R.card.choose t:Real)*t.factorial*h
  obtain⟨i,hi,hr⟩:∃i∈Icc 1 c,0<r i:=by
   by_contra! h
   have:=sum_eq_zero (s:=Icc 1 c) (f:=r) λ i hi=>Nat.eq_zero_of_le_zero (h i hi)
   omega
  refine⟨(e i hi hr).1,λ t ht f h=>?_⟩
  by_cases a:0<r t
  ·exact(e t ht a).2 f h
  apply sum_nonpos
  intro P hp
  simp only[shapes,ac] at hp
  rw[gx.1 ((hp.2 t ht).trans (Nat.eq_zero_of_not_pos a)),sum_empty]
lemma L40_s3(D:U0 n){l:Nat}(hc:l<=#R)
  {z:Real} (hz:0<=z)(hb:(#D:Real)*t<=z*((#R+1-l:Nat):Real)):
  (∑U∈R.powersetCard t,if l<=(U∩D).card then (1:Real) else 0)<=
   (#(R.powersetCard t):Real)*z^l:=by
 by_cases ht:l<=t
 case neg=>
  refine aM (sum_nonpos ?_) (by positivity)
  intro U hu
  have h:(U∩D).card<=t:=(aC aN).trans_eq (ah.1 hu).2
  rw[bA (by omega)]
 let B:={U∈R.powersetCard t | l<=(U∩D).card}
 let E:=(R∩D).powersetCard l
 have a:B⊆E.biUnion λ W=>((R\W).powersetCard (t-l)).image (·∪W):=by
  intro U hu
  simp only[B,E,bN,ac,bG,ah] at hu ⊢
  obtain⟨⟨hs,he⟩,h⟩:=hu
  obtain⟨W,hw⟩:=powersetCard_nonempty.mpr h
  obtain⟨hw,hc⟩:=ah.1 hw
  have i:=hw.trans aN
  exact⟨W,⟨hw.trans (inter_subset_inter hs (Subset.refl _)),hc⟩,U\W,
   ⟨dk hs (Subset.refl _),by rw[dV i,he,hc]⟩,jL i⟩
 have b:#B<=#D^l*(#R-l).choose (t-l):=by
  refine((aC a).trans ek).trans ?_
  calc
   _<=∑_∈E,(#R-l).choose (t-l):=by
    refine aE λ W hw=>iX.trans ?_
    obtain⟨hs,he⟩:=ah.1 hw
    rw[aP,dV (hs.trans aN),he]
   _<=_:=by
    simp[E]
    refine lM _ ((fd _ _).trans ?_)
    exact Nat.pow_le_pow_left (aC cO) _
 have g:#B*(#R+1-l)^l<=R.card.choose t*(#D*t)^l:=by
  have x:=Nat.pow_sub_le_descFactorial #R l
  have y:=Nat.descFactorial_le_pow t l
  rw[Nat.descFactorial_eq_factorial_mul_choose] at x y
  refine(ig b x).trans ?_
  rw[mX]
  refine aM ?_ (eI _ (eI _ y))
  have w:R.card.choose t*t.choose l=R.card.choose l*(#R-l).choose (t-l):=Nat.choose_mul ht
  rw[show R.card.choose t*(#D^l*(l.factorial*t.choose l))=
   R.card.choose t*t.choose l*(#D^l*l.factorial) by ring,w]
  apply gN;ring
 have hp:0<((#R+1-l:Nat):Real):=eJ.2 (by omega)
 rw[jM,aP]
 apply cancelR _ (jE hp l)
 rw[aT,<-mX]
 exact aM (by exact_mod_cast g) (mulL
  (powL (by positivity) hb _) (by positivity))
lemma L40_s6(hr:regular n A H){P:U2 n}(hs:P⊆H):
  (#(U9 P):Real)<=#P*(A:Real):=by
 norm_cast
 refine ek.trans ?_
 simpa using aE (s:=P) (f:=λ U=>#U) (g:=λ _=>A) λ U hu=>(hr.2.1 _ (hs hu)).1.le
lemma smallBlocks (h:U4 n A x)(hx:x<=996/1000)
   (u:Thin A k H j r) :
   let z:=U6 n (1/10000)
   10^25<=n∧1000<=z∧(A:Real)<=z∧1<=ε*z∧85*n<=100*(n-A*j) ∧
   2200*z^2<=z^10:=by
 intro z
 obtain⟨hl,hu,hll,hs,e⟩:=largeScale h.big
 have nn:=(nuSize h).1
 have np:0 < (n:Real):=by linarith
 have uz:3*L n<=z:=by
   apply(fD (by linarith) (jX np _)).mp
   rw[fj (by norm_num) (by linarith),eX np]
   linarith only[hll,hu,h.big,log_le_self (by norm_num:(0:Real)<=3)]
 have zp:1000<=z:=by linarith
 have zn:z^2<=n:=by
   unfold z U6
   rw[<-rpow_mul_natCast np.le]
   simpa using expInc (by linarith:(1:Real)<=n)
     (by norm_num:(1/10000:Real)*(↑(2:Nat):Real)<=1)
 have a:(10:Real)^25<=n:=by nlinarith only[zn,show 3*10^16<=z by linarith]
 have b:2200*z^2<=z^10:=by
   refine aM ?_ (powR (show 1<=z by linarith) (by decide:4<=10))
   nlinarith only[mulR (show 2200<=z^2 by nlinarith only[zp]) (bH z)]
 refine⟨by exact_mod_cast a,zp,by linarith[h.bL.2],by unfold ε;linarith,?_,b⟩
 have g:=thinBudget h hx
 have jh:j<=H.card:=Nat.lt_succ_iff.mp (S3 (O6 u.2.1).1)
 have jl:(j:Real)<=2*nu n A:=(P3 jh).trans u.2.2.1.1.1
 have z':=h.small.2.2.2
 have m:=bk h.small.2.1 jl (V2 _) (by linarith)
 have l:10*((A:Real)*j)<=n:=by
   linarith only[m,g,mulR
     (show 20*U5 n<=6*U5 n^2 by nlinarith only[z']) (show 0<=nu n A by unfold nu;positivity)]
 have:10*(A*j)<=n:=by exact_mod_cast l
 omega
set_option maxHeartbeats 1400000 in
lemma sparseRetention (h:U4 n A x)(hx:x<=996/1000)(hk:Base n k)(u:Thin A k H j r)
  (hm:#R=n-A*j):
  let C:=shapes R (k-j) (A-1) r
  let m:=multiplicity (n-A*j) (A-1) r
  (1-ε)*m<=(#(C.filter (admissS H)):Real)∧(#(C.filter (admissS H)):Real)<=m:=by
 let C:=shapes R (k-j) (A-1) r
 obtain⟨an,w,d,e,b,c⟩:=smallBlocks h hx u
 rw[<-hm] at b
 have o:1<=(n:Real):=by exact_mod_cast (by omega:1<=n)
 have i:0<(n:Real):=by linarith
 have htyp:=u.2.2.1
 have prf:=u.2.2.2.2.2.2
 let p:=λ y=>U6 n (y-999/1000)
 let δ:=p x^1101+#H*p 0^2
 let F:=λ U:U0 n=>(if 1101<=(U∩U9 H).card then (1:Real) else 0)+
   ∑V∈H,if 2<=(U∩U9 (component H V)).card then (1:Real) else 0
 have hh:=htyp.1.1.trans_eq (congrArg (2*·) h.mean)
 have he:(n:Real)*δ<=ε:=by
  let Z:=U6 n (1/10000)
  have v:3<=Z:=by linarith
  have w:Z⁻¹<=1/3:=by rw[<-eZ];gcongr
  have l(t:Nat)(a b:Real)(h:(a-999/1000)*t+b+1+2/10000<=0):
    (n:Real)*(U6 n b*p a^t)*Z<=1/3:=by
   apply aM _ w
   unfold p Z U6
   rw[<-rpow_mul_natCast i.le,<-hN i,cY (n:Real),<-rpow_add_one i.ne',<-hN i,<-rpow_neg i.le]
   apply expInc o
   linarith
  have g:=l 1101 x 0 (by push_cast;linarith[hx])
  rw[U6,rpow_zero,one_mul] at g
  have j:=l 2 0 x (by push_cast;linarith[hx])
  have iz:0<Z:=by linarith
  apply cancelR _ iz
  unfold δ
  linear_combination e+g+2*j+(n:Real)*p 0^2*Z*hh
 have hf(t)(ht:t∈Icc 1 (A-1)):
   (∑U∈R.powersetCard t,F U)<=(#(R.powersetCard t):Real)*δ:=by
  have v {s:Nat} (hs:s<=1101){P:U2 n} (hp:P⊆H) {y}
    (hy:(#P:Real)<=1100*U6 n y):
    (∑U∈R.powersetCard t,if s<=(U∩U9 P).card then (1:Real) else 0)<=
     (#(R.powersetCard t):Real)*p y^s:=by
   apply L40_s3 _ (by omega) (by unfold p U6;positivity)
   have j:(t:Real)<=U6 n (1/10000):=
    (aB.2 ((mem_Icc.1 ht).2.trans (cJ _ _))).trans d
   have m:(n:Real)<=2*((#R+1-s:Nat):Real):=by exact_mod_cast (show n<=2*(#R+1-s) by omega)
   have g:(U6 n (1/10000))^10*U6 n y=p y*n:=by
    unfold p U6
    rw[<-rpow_mul_natCast i.le,<-hN i,<-rpow_add_one i.ne']
    congr 1;push_cast;ring
   have y':0<=U6 n y:=by unfold U6;positivity
   have p':0<=p y:=by unfold p U6;positivity
   have z':0<=U6 n (1/10000):=by linarith
   have f:=(L40_s6 htyp.1 hp).trans (bk hy d (by positivity) (by positivity))
   have a:=bk f j (by positivity) (by positivity)
   linear_combination a+(U6 n y*c+p y*m+g)/2
  unfold F δ
  rw[aH,fE,eV,dZ _ (#H:Real)]
  refine add_le_add (v (y:=x) le_rfl (Subset.refl _) (hh.trans (by linarith[show(0:Real)<=#H by positivity]))) ?_
  rw[<-aD,<-sum_const]
  exact aE λ V hv=>v (y:=0) (s:=2) (by decide) (aJ _ _) (by
   rw[U6,rpow_zero,mul_one];exact_mod_cast (htyp.1.2.1 V hv).2)
 obtain⟨hc,ho⟩:=L40_s2 prf.1.1 (prf.1.2.1.trans hm.symm)
 rw[hm] at hc
 have g:=sum_nonpos λ t ht=>ho t ht (λ U=>F U-δ)
  (by rw[bC,sum_const,aD];exact sub_nonpos.mpr (hf t ht))
 rw[fE] at g
 have q(U):0<=F U:=by unfold F;positivity
 have hK:((k-j:Nat):Real)*δ<=ε:=by
  refine aM ?_ he
  have dd:0<=δ:=by unfold δ p U6;positivity
  have:=hk.2.1
  gcongr;omega
 have hP(P)(hp:P∈C):
   1-ε-(if admissS H P then (1:Real) else 0)<=
   ∑t∈Icc 1 (A-1),∑U∈P with #U=t,(F U-δ):=by
  simp only[C,shapes,bins,ac] at hp
  obtain⟨_,_,hp',hU⟩:=hp.1.2
  rw[hH (λ U hU'=>mem_Icc.2 (hU U hU')),bC,
   sum_const,aD,hp']
  split
  ·linarith[sum_nonneg (s:=P) λ U _=>q U]
  next hv=>
   unfold admissS at hv
   push Not at hv
   obtain⟨U,hu,hv⟩:=hv
   have a:1<=F U:=by
    unfold F
    split
    ·exact bJ (by positivity)
    next hx=>
     obtain⟨V,hV,hv⟩:=hv (by omega)
     rw[zero_add]
     refine aM ?_ (gD (λ V _=>by positivity) hV)
     rw[aZ (by omega)]
   linarith[gD (s:=P) (λ U _=>q U) hu]
 have e':=(aE hP).trans g
 rw[bC,sum_const,aD,jM] at e'
 dsimp only
 rw[<-hc]
 exact⟨by linarith only[e'],aB.2 (card_filter_le ..)⟩
end
section
variable {b k M K j:ℕ} {x:ℝ} {r:Profile} {H:Fam n}
lemma tokenSum {D:Finset (U2 n)}{c:Nat}{ok:U2 n->Prop}
   (u:Item n->Real) (m a:Real)
   (h:∀ P∈D,(1-ε)*m*a<=∑ Q∈shapes (V0 P) K c r with ok Q,u (P,Q)) :
   (1-ε)*(D.card*m*a)<=∑ i∈tokens D K c r ok,u i:=by
 let C:=tokens D K c r ok
 have hm:lX Prod.fst (C:Set (Item n)) ↑D:=λ _ hi=>(O6 hi).2.1
 rw[<-hH hm]
 have eq:(1-ε)*(D.card*m*a)=∑ _P∈D,(1-ε)*m*a:=by
   rw[sum_const,aD];ring
 rw[eq]
 apply aE
 intro P hp
 have y:C.filter (λ i=>i.1=P) =
     {P}×ˢ((shapes (V0 P) K c r).filter ok):=by
   ext ⟨p,q⟩
   simp[C,tokens]
   grind
 rw[y,sum_product,sum_singleton]
 exact h P hp
lemma thinKeep (h:U4 n b x)(hx:x<=996/1000)(hk:Base n k)
   (p:Thin b k H j r) :
   let T:=sparseTrial b k H j r
   (1-ε)*T.norm<=∑ i∈T.C,T.raw i:=by
 intro T
 unfold T sparseTrial
 dsimp only
 apply tokenSum
 intro P hp
 obtain⟨hs,hj,hd⟩:=O6 hp
 have l:(V0 P).card=n-b*j:=by
   rw[V0,dV (bT _),bB,U9,
     iC (show(P:Set (U0 n)).PairwiseDisjoint id from hd)]
   have e:=aX (s₁:=P) (f:=λ U=>(id U).card) (g:=λ _=>b) rfl
     λ U hu=>(p.2.2.1.1.2.1 _ (R8 hs hu)).1
   rw[e]
   simp[hj,cY]
 rw[sum_const,aD]
 exact mulR (sparseRetention h hx hk p l).1 (iB _).le
def Keeps (b:ℕ) (H:Fam n) (K:ℕ) (r:Profile) (R:Block n):=
 let s:=shapes R K (b-1) r
 let w:=partWeight b H
 0 < ∑ Q∈s,w Q∧(1-ε)*(∑ Q∈s,w Q)<=∑ Q∈s with admB b H Q,w Q
def Admissibility:=Reg fun n b x=>996/1000 < x->∀ k (H:Fam n) M K r,
 Base n k->(fibers b H).Nonempty->Thick b k (x-1) H M K r ->
 ∀ P∈retained b k (x-1) H M K,Keeps b H K r (leftV P)
lemma denseKeep (p:Thick b k x H M K r)
   (a:∀ P∈retained b k x H M K,Keeps b H K r (V0 P)) :
   let T:=denseTrial b k x H M K r
   (1-ε)*T.norm<=∑ i∈T.C,T.raw i:=by
 intro T
 unfold T denseTrial
 dsimp only
 apply tokenSum
 intro P hp
 let R:=V0 P
 let s:=shapes R K (b-1) r
 let w:=partWeight b H
 have e:R.card=M:=(O6 hp).2.1
 have u:=p.2.2.2.2.2.1
 have c:(s.card:Real)=multiplicity M (b-1) r:=by
   rw[<-e]
   exact(L40_s2 u.1 (u.2.1.trans e.symm)).1
 obtain⟨z,v⟩:=a P hp
 have pc:0 < (s.card:Real):=c.symm ▸ mult_pos _ _ _
 have pn:0 < normalizer b H K r R:=kL z pc
 have mn:multiplicity M (b-1) r*normalizer b H K r R=∑ Q∈s,w Q:=by
   rw[<-c]
   exact gZ _ pc.ne'
 dsimp only
 rw[<-lS,<-mul_sum]
 apply(dC pn).mpr
 rw[mul_right_comm,aT (1-ε),mn,cY]
 exact mulL v (iB _).le
end
end
end OMA.S_erdos_1156

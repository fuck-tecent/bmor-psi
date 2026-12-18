import Mathlib
import Conjectures.Erdos.P98.Part9
/-
Erdős 98, ported to the Goldbach desk (toolchain v4.36.0).
Source: lefttosolve2/open-math-agents pull request 300299, author ThVerg,
file proofs/Erdos98.erdos_98.lean at commit 744b4f09e7bead2e67f76ea9688349be612e2a9a.
https://github.com/lefttosolve2/open-math-agents/pull/300299
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
The definitions h, InGeneralPosition, NonTrilinear, NoFourConcyclic, distanceSet,
distinctDistances and Set.Triplewise (with three lemmas) are copied from
google-deepmind/formal-conjectures (Apache License 2.0).
Changes: root-level renamings are expanded to full names, the plane symbol is
written out, private modifiers are dropped, add_mem fields share a line with the
previous field, and the file is split into modules.
-/

noncomputable section
open Bool renaming false_eq_true->Bf
open Classical renaming byContradiction->CB,propDecidable->Cp,not_imp->CI,choose_spec->CL,choose->ch
open Complex renaming normSq_eq_norm_sq->Cn,norm_real->Cr,abs_re_le_norm->Ca,normSq->CS,mul_conj->Cm,normSq_nonneg->CN,abs_im_le_norm->Ci,sub_im->Cs,exp_log->Ce,norm_ofNat->Co,sub_re->CR,ofReal_injective->CO,exp_sub->CE,norm_le_abs_re_add_abs_im->Cl,norm_conj->Cc,ofReal_add->CA,ofReal_sub->CM,conj_eq_iff_real->CP,ofReal_ne_zero->Cz,mul_re->Cx,normSq_apply->cN,norm_log_one_add_half_le_self->Ch,conj_ofReal->cR,normSq_pos->CX,ofReal_one->Cf,ofReal_pow->Cw,normSq_eq_conj_mul_self->Cq,exp->cx,ext->Ct,conj_re->Cj,orthonormalBasisOneI->cB,norm_exp_sub_one_le->cX,add_re->Cd,log_im->Cg,mul_im->Cu,I_sq->CQ,ofReal_expect->CF,norm_natCast->CT,exp_ne_zero->CZ,ofReal_inj->CJ,I_ne_zero->cZ,ofReal_re->oR,conj_im->cj,exp_add->CD,add_im->oi,conj_I->cJ,log->mG
open Equiv renaming swap->Es,swap_apply_of_ne_of_ne->Ea,Perm->EP
open EuclideanGeometry renaming InGeneralPosition->EG
open Filter renaming eventually_ge_atTop->Fg,eventually_gt_atTop->FE,atTop->FT,Tendsto->fL,inter_mem->iM,eventually_atTop->eT,tendsto_id->ti,tendsto_atTop_mono->ta,eventually_all_finset->lv,univ_mem->um
open Filter.Eventually renaming of_forall->Eo
open Fin renaming sum_univ_succ->Fv,ext->iX
open Finset renaming mem_filter->Fm,mem_product->Fp,card_le_card->Fc,filter_subset->Ff,card_le_card_of_injOn->Fl,mem_image->Fi,card_product->FC,sum_le_sum->Fs,mem_union_left->Fu,mem_image_of_mem->FM,sum_card_fiberwise_eq_card_filter->Fe,mem_union_right->Fr,mem_offDiag->Fo,sum_const->FN,card_union_le->FU,mul_sum->fm,card_image_of_injective->FI,product_subset_product->fp,sum_add_distrib->Fd,card_filter_le->FF,sum_congr->fc,disjoint_left->FD,filter_subset_filter->ff,mem_biUnion->Fb,card_filter_add_card_filter_not->FA,card_pos->fC,sdiff_subset->fS,card_sdiff_add_card_eq_card->fa,mem_inter->fi,inter_subset_left->FL,filter_true_of_mem->FO,mem_sigma->fM,card_insert_of_notMem->fo,mem_union->fU,mem_range->FR,mem_insert->fN,card_filter->fF,card_image_le->fl,exists_max_image->fe,mem_erase->fE,image_subset_iff->ft,expect_sub_distrib->Fx,mem_insert_of_mem->fO,eq_empty_of_forall_notMem->Fq,sum_comm->fT,inter_subset_right->fR,mem_insert_self->mI,card_eq_sum_card_image->FQ,mem_singleton->fG,card_le_card_sdiff_add_card->fA,card_union_of_disjoint->fD,card_sdiff_of_subset->cS,sum_product->fP,card_image_of_injOn->cI,card_sigma->nT,insert_subset->FB,mem_univ->FV,sum_le_sum_of_subset_of_nonneg->sL,expect_eq_sum_div_card->FX,card_range->cr,card_univ->cU,card_biUnion_le->fB,sum_filter->sf,sum_filter_add_sum_filter_not->sF,card_empty->cE,expect_add_distrib->eA,subset_union_right->sU,sum_le_sum_of_subset->sO,mem_powersetCard->Fw,erase_subset->es,expect_congr->ec,mul_expect->fX,univ->nV,sum_mul->sM,card_insert_le->cL,exists_min_image->ei,insert_erase->ie,mem_powerset->FW,union_subset->uS,mem_inv->iS,induction_on->iO,strongInductionOn->iE,expect_const->eC,mem_of_mem_erase->oe,offDiag_card->oD,card_sdiff_add_card_inter->ca,sum_fiberwise_of_maps_to->sT,abs_sum_le_sum_abs->nb,image_subset_image->iI,card_le_one->nD,exists_mem_notMem_of_card_lt_card->eM,expect_le_expect->ee,one_lt_card->oc,card->ir,two_lt_card_iff->fw,filter_false_of_mem->iT,empty_subset->eS,filter_congr->iF,card_erase_of_mem->cm,sum_div->iU,sum_eq_zero->Fz,single_le_sum->iG,sum_mul_sq_le_sq_mul_sq->fq,sum_sdiff->tF,card_le_mul_card_image->cM,sum_nonneg->sg,expect_product->ep,mem_sdiff->tD,filter_mem_eq_inter->fQ,card_erase_le->ic,inter_eq_left->eL,sum_insert->FH,union_subset_union->uu,card_eq_zero->FZ,notMem_empty->tp,notMem_erase->FJ,subset_union_left->nB,prod_mul_distrib->pd,image->ia,sum_sub_distrib->tb,mem_Icc->FK,card_eq_sum_card_fiberwise->iA,card_singleton->iR,expect_mul->nx,prod_const->pc,union_comm->uC,not_nonempty_iff_eq_empty->Fh,prod_le_prod'->Fj,subset_insert->ib,sum_range_sub->sG,expect_le->nX,card_le_univ->lu,offDiag_mono->Dm,exists_subset_card_eq->eE,expect_comm->ix,mem_diag->Fk,prod_attach->fh,singleton_subset_iff->fH,sum_ite_eq'->tQ,sum_mul_sum->fJ,two_lt_card->fW,sdiff_subset_sdiff->fK,card_powersetCard->pC,mem_of_mem_filter->fZ,powersetCard_mono->iw,inl_mem_disjSum->fj,inr_mem_disjSum->nJ
open Finsupp renaming equivFunOnFinite->eF
open Fintype renaming card->Ft,card_fin->Fy,sum_prod_type->FY,card_prod->cP,card_pos->fY,card_coe->cC,not_linearIndependent_iff->ny,card_fun->nY,card_pi->iy,equivFinOfCardEq->eO,card_pos_iff->iY,ofFinite->iP
open Function renaming comp_apply->Fa,Injective->fI,Involutive->nv,ne_iff->uc,comp_assoc->uN,comp_def->cD
open Int renaming lt_floor_add_one->Il,floor_le->If,cast_natCast->Ic,le_floor->IL,card_Icc->IC,cast_sub->IS,floor_lt->IF,le_of_lt_add_one->Io,natCast_nonneg->IN,floor_mono->IM
open LinearMap renaming mem_ker->Lk
open Matrix renaming smul_apply->Ms,mul_apply->MM,mul_smul->MT,smul_mul->tx,mul_assoc->MC
open Metric renaming sphere->Mh
open Multiset renaming toFinset_card_le->Mt,mem_toFinset->MF
open MvPolynomial renaming induction_on->MP,funext->Mv,aeval->MV
open Nat renaming mul_le_mul_left->Nm,mul_le_mul_right->Nl,pow_le_pow_left->Np,le_of_mul_le_mul_left->No,pow_le_pow_right->NL,mul_le_mul->NM,le_of_mul_le_mul_right->NO,add_le_add->Na,le_mul_of_pos_left->Nt,pos_of_mul_pos_left->Ns,le_self_pow->NS,le_mul_of_pos_right->Nr,succ_pos->Nc,add_le_add_left->NA,le_add_right->NR,lt_two_pow_self->Nf,add_le_add_right->Nd,mul_lt_mul_of_pos_right->nO,le_succ->NC,cast_mul->nc,zero_le->Nz,pow_log_le_self->Nw,zero_lt_of_lt->NZ,le_add_left->ND,cast_le->nC,mul_pos->nP,cast_nonneg->Nn,cast_ofNat->NN,le_of_lt_succ->nf,lt_succ_of_le->Nu,pos_of_ne_zero->nZ,sqrt->Nq,lt_pow_succ_log_self->NW,pos_of_mul_pos_right->Ng,cast_succ->NU,pow_lt_pow_right->Nh,cast_one->cO,eq_zero_or_pos->NQ,mul_div_le->Nv,mul_lt_mul_of_pos_left->nF,cast_sum->tc,cast_injective->Ni,log_mono_right->NH,log_pow->nw,eq_zero_of_le_zero->ez,sqrt_le'->nQ,succ_le_of_lt->ts,div_lt_iff_lt_mul->NI,le_div_iff_mul_le->NV,lt_succ_self->lS,succ_le_succ->tS,lt_floor_add_one->lF,pow_lt_pow_left->nW,cast_add->tC,lt_of_mul_lt_mul_left->tL,find_spec->tf,card->td,succ_ne_zero->tn,cast_pow->tw,find->tN,log->tg,log_zero_right->nh,floor_le->tR,sqrt_pos->sP,log_lt_self->tG,mul_sub_one->Nb,sub_le->NB,card_eq_fintype_card->Ny,cast_zero->cz,find_min'->af,le_of_dvd->tV,reduceSub->rS,pow_le_pow_iff_left->pI,cast_pos->tP,find_min->aT,div_le_of_le_mul->aV,log_lt_of_lt_pow->lP,lt_mul_div_succ->au,add_sub_cancel->tB,le_of_succ_le->aE,le_succ_of_le->aF,lt_succ_sqrt'->tq,Prime->NJ,cast_ne_zero->tz,lt_succ_iff->aU,mod_add_div->tO,choose_pos->nH,factorial->ct,cast_sub->cb,le_floor->NK,mul_succ->tU,succ_mul->NX,div_pos->vs,mul_sub->mB,odd_iff->oI
open Polynomial renaming eq_C_of_derivative_eq_zero->PC,derivative->Pd,eval_C->PE,eq_zero_of_natDegree_lt_card_of_eval_eq_zero->Pz,natDegree_add_le_of_degree_le->Pn,eval_mul->Pm,natDegree_mul_le->PN,derivative_mul->PM,card_roots'->Pc,mem_roots->PR,eval_X->PX
open Prod renaming fst->Pf,ext->Pe,snd->Ps,fst_sub->PF,snd_sub->PS,swap_injective->PI,swap->Pr,ext_iff->pe
open Real renaming norm_of_nonneg->Rn,norm_eq_abs->Re,log->Rl,exp->RE,log_div->Rd,log_le_sub_one_of_pos->RL,log_mul->Rm,log_le_log->Rg,exp_le_exp->Rx,exp_log->Rp,sqrt->Rs,exp_nat_mul->RN,exp_pos->RP,log_pow->rp,log_nonneg->RG,exp_add->Ra,log_one->Ro,sqrt_sq_eq_abs->RS,pi_gt_three->Rt,log_nonpos->rN,pi_lt_four->Rf,one_le_exp_iff->RO,sq_sqrt->Rq,tendsto_log_atTop->RT
open RingEquiv renaming refl->Rr
open Set renaming InjOn->SI,range->Sr,mem_singleton_iff->SM,mem_image_of_mem->So,ncard_coe_finset->Sc,univ->Su,mem_insert_iff->St,mem_biUnion->SU,mem_iInter->SN,Ioo->SO
open Subfield renaming subtype_apply->Sa
open WithZero renaming log->WZ,exp_log->We
open scoped Finset
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.PJ
open NY.RD (Pt Q det lK Sg)
open NY.Ph NY.Sw NY.Sw.oo NY.SH
open NY.PU (gd sH)
section
variable{P X Y U V A E:Finset Complex}{n C B T K L H M N Z W:Nat}{D:Finset Real} {i j:P1}{I J H':Bc}{x y z w a b c e:Complex}{r s t:Real}{g l:Complex->Complex} {f:cH Complex}
variable{d:Complex->Complex->Real}{m i₀ j₀ k p:Nat}{u v:Real}
section
variable{R G a₀ b₀ l₀:Nat}{F:Nat->Real}{Y' W':Finset Complex}
section
variable{E₀ T₀ T₁:Nat}{π:Nat->Nat}{ρ:Nat->Real}
section
variable{q q' q'':Nat->Complex->Set Complex}{X' U':Finset Complex}
structure WO(f:cH Complex)(P X Y U:Finset Complex)(n T T₁ m G:Nat)(π:Nat->Nat) (q:Nat->Complex->Set Complex):Prop where
 sub:X⊆P
 d1:n<=2*T*#X p6:SH.Zh X q n T₁ m
 wk:∀i,0< i->i<=m->∀x∈X,∀y∈X,q i x=q i y->∀z∈Y∪U,‖Dd f x y z‖<=4*ph G (π i)/G
 o6:∀i,0< i->i<=m->∀x∈X,∀y∈X,q i x≠q i y-> O0 f Y x y (G*ph G (π i)/6)∨O0 f U x y (G*ph G (π i)/6)
lemma WO.f1(h:WO f P X Y U n T T₁ m G π q):WO f P X U Y n T T₁ m G π q:=⟨h.sub,h.d1,h.p6,by rw[uC];exact h.wk,λi hi O x S y hy o=>(h.o6 i hi O x S y hy o).symm⟩
lemma O0.r0(h:O0 f X x y t)(H:U⊆X)(S:s<=t):O0 f U x y s:=h.imp (λ⟨b,o⟩=>⟨b,λz O=>S.t (o z (H O))⟩) (λ⟨b,o⟩=>⟨b,λz O=>S.t (o z (H O))⟩)
abbrev SQ.yB(S:SQ (sh f I J H') I.pG X G R T₀ n m π) (Q:4<=G)(hi:0< i₀)(O:i₀<=m)(h:x∈X)(o:y∈X):=show zN _ X G π i₀ x=zN _ X G π i₀ y↔sh f I J H' x y<=_ by
 simp[zN,if_neg hi.ne']
 exact zE (tk ..) Q (PP (by omega) _).le (S.g6 _ hi O) h o
lemma SQ.w5(o:SQ (sh f I J H') I.pG X G R T₀ n m π) (g:T0 f P A E n T₀ r I J H')(q:4<=G) (v:V⊆X)(Q:Y⊆J.pG)(u:U⊆H'.pG)(d:n<=2*T*#V) (w:SH.Zh V (zN (sh f I J H') X G π) n T₁ m):WO f P V Y U n T T₁ m G π (zN (sh f I J H') X G π):=by
 refine⟨v.t (o.sub.t g.sub),d,w,?_,?_⟩
 ·intro i H j x O y S e z Z
  have l:=(o.yB q H j (v O) (v S)).1 e
  have p:=o.g6 _ H j _ (v O) _ (v S) l
  have he':‖Dd f x y z‖<=2*sh f I J H' x y:=by
   rcases fU.1 Z with Z|Z
   ·exact g.wk (o.sub (v O)) (o.sub (v S)) (Q Z)
   rw[Wc]
   exact g.swap.rB.wk (o.sub (v O)) (o.sub (v S)) (u Z)
  grind
 intro i H j x O y S e
 have l:=lt_of_not_ge (mt (o.yB q H j (v O) (v S)).2 e)
 have p:G*ph G (π i)/6<=sh f I J H' x y/3:=by linarith
 exact(let a:=o.sub (v O);let b:=o.sub (v S);(by
  rcases le_total _ ‖bl f I J x y‖ with o|o
  ·exact Or.inl (g.ldn a b (max_le le_rfl o))
  right
  rw[Wc]
  exact g.swap.rB.ldn a b (max_le le_rfl o):O0 f J.pG x y _∨O0 f H'.pG x y _)).imp (λh=>h.r0 Q p) (λh=>h.r0 u p)
def Wy f P n T T₁ m G:=∃X Y U h q H Q,(∀i j,0< i->i<=j->j<=m->h i<=h j)∧WO f P X Y U n T T₁ m G h q∧WO f P Y U X n T T₁ m G h H∧WO f P U X Y n T T₁ m G h Q
lemma w9(h:Gr P D n C B Z W)(Q:T0 f P A E n T₀ r I J H') (hp:PQ G R T₀ T T₁ m Z W)(ha:jA f A E G R T₁ n m)(hm:0< m):Wy f P n T T₁ m G:=by
 obtain⟨π,X,Y,U,o,t,s,j⟩:=Q.rnd h hp ha le_rfl
 obtain⟨V,K,k,L⟩:=t.p6 Q h hp o hm
 obtain⟨V',l,a,O⟩:=s.p6 Q.rB h hp o hm
 obtain⟨V'',b,c,S⟩:=j.p6 Q.rB.rB h hp o hm
 exact⟨_,_,_,_,_,_,_,λ_ _=>o.mono Q h hp,t.w5 Q hp.bC K (l.t s.sub) (b.t j.sub) k L,s.w5 Q.rB hp.bC l (b.t j.sub) (K.t t.sub) a O,j.w5 Q.rB.rB hp.bC b (K.t t.sub) (l.t s.sub) c S⟩
end
end
end
end
end NY.PJ
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.Brk
open NY.RD (Pt Q det lK Sg)
section
open NY.Ph NY.Sw NY.Sw.oo NY.SH NY.Flw NY.PJ
variable{P X Y U V X' Y' I:Finset Complex}{n C B T T₀ T₁ K L M N Z W:Nat}{D A H R:Finset Real} {i j m k p G r:Nat}{x y z w x' y' z':Complex}{a b₀ s t u v:Real}{b:Bool}{f:cH Complex} {q q' q'':Nat->Complex->Set Complex}{π:Nat->Nat}{g l:Real->Set Real}{d d':Complex->Real}
def bC p:=100*p+1
lemma BK(hp:0<p):100<=bC p:=by unfold bC;omega
lemma ba p:0<bC p:=Nc _
def o5(p r:Nat):Real:=(r:Real)/p
def p3 p r j u:=u/ph (bC p) j+o5 p r
def mK p r j u:=⌊p3 p r j u⌋
lemma mrk(hp:0<p)(E:mK p r j u< mK p r j v):mK p r (j+1) u< mK p r (j+1) v:=by
 have e:p3 p r j u<(mK p r j v:Real):=by
  refine(Il _).te ?_
  exact_mod_cast E
 have o:(mK p r j v:Real)<=p3 p r j v:=If _
 have h:(0:Real)<bC p:=by exact_mod_cast ba p
 have J:=mul_lt_mul_of_pos_right e h
 have O:=mul_le_mul_of_nonneg_right o h.le
 rw[(λr j u=>(by
  have h:(p:Real)≠0:=by positivity
  unfold p3 o5
  rw[←PW (ba p) j]
  have hu:=PP (ba p) (j+1)
  have e:(bC p:Real)=100*p+1:=by unfold bC;push_cast;rfl
  rw[e]
  have c:(100:Real)*p+1≠0:=by positivity
  push_cast
  field_simp
  ring:p3 p r j u*bC p=p3 p r (j+1) u+↑(100*r:Nat)))] at J O
 let c:ℤ:=mK p r j v*(bC p:ℤ)-(100*r:Nat)
 have S:(c:Real)=(mK p r j v:Real)*bC p-↑(100*r:Nat):=by unfold c;push_cast;rfl
 exact lt_of_lt_of_le (b:=c) (IF.2 (by rw[S];linarith)) (IL.2 (by rw[S];linarith))
lemma Mrk(P:0<p)(J:i<=j)(e:mK p r j u=mK p r j v):mK p r i u=mK p r i v:=by
 induction J with
 |refl=>exact e
 |step h ih=>
  apply ih
  rcases lt_trichotomy _ (mK p r _ v) with c|c|c
  ·exact False.elim ((mrk P c).ne e)
  ·exact c
  exact False.elim ((mrk P c).ne e.s)
def e3 p r j u:=∃c:ℤ,|p3 p r j u-c|<=1/(4*(p:Real))
lemma INT{a:ℤ}(h:|(a:Real)|<1):a=0:=by
 let⟨e,u⟩:=abs_lt.1 h
 let o:=by exact_mod_cast e
 let c:=by exact_mod_cast u
 omega
lemma yq(hi:i<p)(hr:r<p)(h:e3 p i j u)(J:e3 p r j u):i=r:=by
 obtain⟨a,O⟩:=h
 obtain⟨c,T⟩:=J
 have t:(0:Real)<p:=by exact_mod_cast(show 0<p by omega)
 have S:(i:ℤ)-r-(a-c)*(p:ℤ)=0:=by
  apply INT
  push_cast
  have s:=abs_sub_le (p3 p i j u-a) 0 (p3 p r j u-c)
  rw[sub_zero,zero_sub,abs_neg] at s
  have o:=mul_le_mul_of_nonneg_right (s.t (add_le_add O T)) t.le
  rw[←abs_of_pos t,←abs_mul,abs_of_pos t] at o
  have hh:(p3 p i j u-a-(p3 p r j u-c))*p=i-r-(a-c)*(p:Real):=by
   unfold p3 o5
   field_simp;ring
  grind
 rcases lt_trichotomy a c with e|e|e
 ·have o:=mul_le_mul_of_nonneg_right (show a-c<=-1 by omega) (IN p)
  rw[neg_one_mul] at o
  omega
 ·rw[e,sub_self,zero_mul] at S;omega
 have o:=mul_le_mul_of_nonneg_right (show 1<=a-c by omega) (IN p)
 rw[one_mul] at o
 omega
lemma Nrd(h:|s-t|<=u)(e:⌊s⌋≠⌊t⌋):∃c:ℤ,|s-c|<=u:=by
 let hs:=If s
 let ht:=If t
 let S:=Il s
 let ht':=Il t
 let⟨o,J⟩:=abs_le.1 h
 rcases e.lt_or_gt with e|e
 ·let O:(⌊s⌋:Real)+1<=⌊t⌋:=by exact_mod_cast e
  exact⟨⌊t⌋,abs_le.2 ⟨by linarith,by linarith⟩⟩
 let O:(⌊t⌋:Real)+1<=⌊s⌋:=by exact_mod_cast e
 exact⟨⌊s⌋,abs_le.2 ⟨by linarith,by linarith⟩⟩
lemma nrd(h:|s-t|<=1)(J:⌊s⌋ % 2=⌊t⌋ % 2):⌊s⌋=⌊t⌋:=by
 have S:(⌊s⌋:Real)<⌊t⌋+2:=by linarith[(abs_le.1 h).2,If s,Il t]
 have c:(⌊t⌋:Real)<⌊s⌋+2:=by linarith[(abs_le.1 h).1,If t,Il s]
 have e:=by exact_mod_cast S
 let o:=by exact_mod_cast c
 omega
lemma zK(hp:0<p)(r:Nat) (h:|s-t|<=8*ph (bC p) j/bC p):|p3 p r j s-p3 p r j t|<=1/(4*(p:Real)):=by
 have u:=PP (ba p) j
 have v:(0:Real)<bC p:=by exact_mod_cast ba p
 have c:(0:Real)<p:=by bound
 rw[p3,p3,add_sub_add_right_eq_sub,←sub_div,abs_div,abs_of_pos u,div_le_iff₀ u]
 apply h.t
 rw[div_mul_eq_mul_div,div_le_div_iff₀ v (by bound)]
 have e:(32:Real)*p<=bC p:=by exact_mod_cast(by unfold bC;omega)
 nlinarith[mul_le_mul_of_nonneg_right e u.le]
section
abbrev Rw:=Nat->Bool->Real->ℤ
abbrev KM:=Nat->Real->Prop
def l1(f:cH Complex)(p r:Nat)(π:Nat->Nat):Rw:=λi b s=>if i=0 then 0 else mK p r (π i) (c6 b (f.L4 s))
def Nj(f:cH Complex)(p r:Nat)(π:Nat->Nat):KM:=λi s=>i≠0∧∃b,e3 p r (π i) (c6 b (f.L4 s))
def lJ(e:Rw) i s:={t|∀b,e i b t=e i b s}
def pY(e:Rw) i s:=(decide (e i true s % 2=0),decide (e i false s % 2=0))
variable{e:Rw}{β:KM}
lemma bq:lJ e i s=lJ e i t↔∀b,e i b s=e i b t:=by
 constructor
 ·intro h
  let U:s∈lJ e i s:=λ_=>rfl
  rwa[h] at U
 intro h
 ext u
 exact⟨λc b=>(c b).t (h b),λc b=>(c b).t (h b).s⟩
lemma PRT(h:pY e i s=pY e i t) b:e i b s % 2=e i b t % 2:=by
 simp[pY,Prod.mk.injEq,decide_eq_decide] at h
 cases b<;>omega
structure HN(e:Rw)(m:Nat):Prop where
 zero:∀s t,lJ e 0 s=lJ e 0 t
 dwn:∀i< m,∀s t,lJ e (i+1) s=lJ e (i+1) t->lJ e i s=lJ e i t
end
section
variable{e:Rw}{β:KM}
abbrev Yb(F:0<p)(h:0< i->‖f.L4 s-f.L4 t‖<=8*ph (bC p) (π i)/bC p) (c:pY (l1 f p r π) i s=pY (l1 f p r π) i t∨¬Nj f p r π i s):=show _=lJ (l1 f p r π) i t by
 apply bq.2
 intro b
 by_cases T:i=0
 ·simp[l1,T]
 let S:|p3 p r (π i) _-p3 p r (π i) _|<=1/(4*(p:Real)):=zK F _ (by rw[←QO];exact(jP b _).t (h (nZ T)))
 simp only[l1,if_neg T,mK]
 rcases c with c|c
 ·let J:=PRT c b
  simp only[l1,if_neg T,mK] at J
  let hu:(1:Real)<=p:=by exact_mod_cast F
  exact nrd (S.t (one_div_le_one_div_of_le (by norm_num:(0:Real)<1) (by linarith) |>.trans (by norm_num))) J
 exact by_contra (λo=>c ⟨T,b,Nrd S o⟩)
def Up(e:Rw) i(Y:Finset Complex) x x':=∃b,∀y∈Y,e i b (pA x' y)<e i b (pA x y)
def OE e i Y x x':=Up e i Y x x'∨Up e i Y x' x
lemma zk(P:0<p)(h:bC p*ph (bC p) j/6<=s-t) r:mK p r j t< mK p r j s:=by
 let u:=PP (ba p) j
 let v:ph (bC p) j<=s-t:=by
  linarith[h,u,mul_le_mul_of_nonneg_right (by exact_mod_cast BK P:(100:Real)<=bC p) u.le]
 let o:1<=p3 p r j s-p3 p r j t:=by
  rw[p3,p3,add_sub_add_right_eq_sub,←sub_div,one_le_div u]
  exact v
 exact Int.add_one_le_iff.1 (IL.2 (by push_cast;exact(show(⌊p3 p r j t⌋:Real)+1<=p3 p r j s by linarith[If (p3 p r j t)])))
lemma up(P:0<p)(H:0< i) (h:Ris f Y x x' (bC p*ph (bC p) (π i)/6)) r:Up (l1 f p r π) i Y x x':=by
 let⟨b,c⟩:=h
 refine⟨b,?_⟩
 intro y o
 simp only[l1,if_neg H.ne']
 exact zk P (c _ o) r
abbrev OR(J:0<p)(hi:0< i) (h:O0 f Y x x' (bC p*ph (bC p) (π i)/6))(r:Nat):=show OE _ i Y x x' from h.imp (λh=>up J hi h r) (λh=>up J hi h r)
structure Tc(P:Finset Complex)(D:Finset Real)(X Y U:Finset Complex) (n T T₁ m:Nat)(e:Rw)(β:KM)(q:Nat->Complex->Set Complex):Prop where
 sub:X⊆P
 d1:n<=2*T*#X p6:SH.Zh X q n T₁ m
 n6:HN e m
 hT:∀x∈X,∀y∈Y∪U,pA x y∈D
 c5:∀i≤ m,∀x∈X,∀x'∈X,q i x=q i x'->∀y∈Y∪U,pY e i (pA x y)=pY e i (pA x' y)∨¬β i (pA x y)->lJ e i (pA x y)=lJ e i (pA x' y)
 OR:∀i,0< i->i<=m->∀x∈X,∀x'∈X,q i x≠q i x'->OE e i Y x x'∨OE e i U x x'
lemma Tc.f1(h:Tc P D X Y U n T T₁ m e β q):Tc P D X U Y n T T₁ m e β q:=⟨h.sub,h.d1,h.p6,h.n6,by rw[uC];exact h.hT,by rw[uC];exact h.c5,λi hi J x O x' c o=>(h.OR i hi J x O x' c o).symm⟩
abbrev Tc.Ht(h:Tc P D X Y U n T T₁ m e β q)(x)(c:x∈X)(y)(o:y∈Y):=h.hT _ c _ (Fu _ o)
lemma TRC(Q:0<p)(v:∀i j,0< i->i<=j->j<=m->π i<=π j) (w:SP P D n C)(h:WO f P X Y U n T T₁ m (bC p) π q)(W:Y⊆P)(k:U⊆P) (r:Nat):Tc P D X Y U n T T₁ m (l1 f p r π) (Nj f p r π) q:=by
 refine⟨h.sub,h.d1,h.p6,(by
  have J (s t:Real):lJ _ 0 s=lJ (l1 f p r π) 0 t:=bq.2 (λb=>by simp[l1])
  refine⟨J,?_⟩
  intro i H s t h
  by_cases u:i=0
  ·subst i;exact J s t
  apply bq.2
  intro b
  have c:=bq.1 h b
  simp only[l1,if_neg u,if_neg (tn i)] at c⊢
  exact Mrk Q (v i (i+1) (nZ u) (NC _) H) c),λx J y o=>w.basic.c5 _ (h.sub J) _ (uS W k o),?_,?_⟩
 ·intro i H x J V c O y o u
  apply Yb Q _ u
  intro S
  apply le_trans (h.wk i S H x J V c O y o)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (PP (ba p) _).le) (by positivity)
 intro i H K x J V c O
 exact(h.o6 i H K x J V c O).imp (λh=>OR Q H h _) (λh=>OR Q H h _)
def gR(X Y:Finset Complex)(q q':Complex->Set Complex) e i:=∀x∈X,∀y∈Y,∀h∈X,∀H∈Y,q x=q h->q' y=q' H-> pY e i (pA x y)=pY e i (pA h H)->lJ e i (pA x y)=lJ e i (pA h H)
lemma Ag(V:0<p)(h:WO f P X Y U n T T₁ m (bC p) π q) (w:WO f P Y X I n T T₁ m (bC p) π q')(H:i<=m) r:gR X Y (q i) (q' i) (l1 f p r π) i:=by
 intro x W y Q x' o y' O e J C
 apply Yb V _ (Or.inl C)
 intro c
 let u:=h.wk i c H _ W _ o e _ (Fu _ Q)
 let v:=w.wk i c H _ Q _ O J _ (Fu _ o)
 rw[dDr] at v
 rw[Dd] at u
 let S:=(norm_add_le ..).t (add_le_add u v)
 rw[sub_add_sub_cancel,←add_div,←add_mul,show(4:Real)+4=8 by norm_num] at S
 exact S
section
variable{E h₁:Real->ℤ}
def bT(a b:ℤ):Real:=if a<b then 0 else if b<a then 1 else 1/2
def m5 A (h:Real->ℤ) s:=av A (λt=>bT (h s) (h t))
lemma btl a b:0<=bT a b∧bT a b<=1:=by unfold bT;split_ifs<;>norm_num
lemma OU{a b}(h:a<=b) c:bT a c<=bT b c:=by
 unfold bT
 split_ifs<;>norm_num<;>omega
lemma btg{a b}(h:a<b) c:f3 (a<=c∧c<=b)<=2*(bT b c-bT a c):=by
 by_cases H:a<=c∧c<=b
 ·rw[lU H]
  unfold bT
  split_ifs<;>norm_num<;>omega
 rw[gf H]
 exact mul_nonneg (by simp) (sub_nonneg.2 (OU h.le c))
lemma mdt A h:UT (m5 A h):=by
 intro s
 rcases A.eN with c|c
 ·simp[m5,c,av]
 exact⟨vN (λ_ _=>(btl ..).1),Au c (λ_ _=>(btl ..).2)⟩
lemma mdm(c:A.Nonempty) h:av A (m5 A h)=1/2:=by
 let J:=AW A A (λs t=>bT (h s) (h t))
 let o:av A (λs=>av A (λt=>bT (h s) (h t)+bT (h t) (h s)))=1:=by
  simp only[(λa b=>(by
   unfold bT
   split_ifs<;>norm_num
   omega:bT a b+bT b a=1)),Av c]
 simp only[AA] at o
 unfold m5
 linarith
lemma mdq A(h:E s=E t):m5 A E s=m5 A E t:=by unfold m5;rw[h]
lemma mdl A(h:E s<=E t):m5 A E s<=m5 A E t:=AV (λ_ _=>OU h _)
abbrev XX(c:E s<E t)(A:Finset Real):=show av A _<=2*(m5 A E t-m5 A E s) by
 let h:=AV (X:=A) (λu _=>btg c (E u))
 rw[AM,vb] at h
 exact h
def oK A h a s t:=h s≠h t∧|m5 A h s-m5 A h t|<=a
def rW D e i k s t:=lJ e i s=lJ e i t∧∃b,oK (b1 D (lJ e i) s) (e (i+1) b) (e9 k) s t
lemma rW.swap(h:rW D e i k s t):rW D e i k t s:=by
 let⟨c,b,o,C⟩:=h
 refine⟨c.s,b,o.s,?_⟩
 rw[←bE c,abs_sub_comm]
 exact C
abbrev nrr(D:Finset Real)(e:Rw)(i:Nat)(S:0<k)(s t:Real):=show av _ _<=8*e9 k by
 let L:=b1 D (lJ e i) t
 let F (b:Bool)(u:Real):=f3 (oK L (e (i+1) b) (e9 k) s u)
 let O (u)(Q:u∈L):f3 _<=F false u+F true u:=by
  let o:0<=F false u:=(lB _).1
  have J:0<=F true u:=(lB _).1
  by_cases c:rW D e i k s u
  ·rw[lU c]
   let⟨T,b,h⟩:=c
   rw[bE (T.t (Mb.1 Q).2)] at h
   cases b
   ·have:F false u=1:=lU h
    linarith
   have:F true u=1:=lU h
   linarith
  rw[gf c]
  exact add_nonneg o J
 have c:=AV O
 rw[AA] at c
 let Q (b):av L (F b)<=4*e9 k:=let d:=e9 k;let f:=(e5 S).le;let g:=L;let j:=e (i+1) b;by
  let L:=g.filter (oK g j d s)
  rcases L.eN with K|K
  ·rw[vf,show #(g.filter (oK g j d s))=0 by rw[←show L=g.filter _ from rfl,K,cE]]
   simp;positivity
  let B:=insert s L
  have A:s∈B:=mI ..
  have a (t)(J:t∈B):|m5 g j s-m5 g j t|<=d:=by
   rcases fN.1 J with rfl|J
   ·rwa[sub_self,abs_zero]
   exact(Fm.1 J).2.2
  obtain⟨l,T,O⟩:=ei B j ⟨s,A⟩
  obtain⟨u,Q,S⟩:=fe B j ⟨s,A⟩
  have C:j l<j u:=by
   obtain⟨t,J⟩:=K
   have o:=(Fm.1 J).2.1
   have c:t∈B:=fO J
   rcases o.lt_or_gt with o|o
   ·exact lt_of_le_of_lt (O _ A) (o.te (S _ c))
   exact lt_of_le_of_lt (O _ c) (o.te (S _ A))
  have o (t)(J:t∈g):f3 (oK g j d s t)<=f3 (j l<=j t∧j t<=j u):=by
   by_cases o:oK g j d s t
   ·have c:t∈B:=fO (show t∈L from Fm.2 ⟨J,o⟩)
    rw[lU (p:=j l<=j t∧j t<=j u) ⟨O _ c,S _ c⟩]
    exact(lB _).2
   rw[gf o];exact(lB _).1
  apply(AV o).t
  apply(XX C g).t
  linarith only[(abs_le.1 (a _ T)).2,(abs_le.1 (a _ Q)).1]
 exact c.t (by linarith only[Q false,Q true])
end
end
end
section
open NY.Ph (cH)
open NY.Sw NY.Sw.oo NY.SH NY.Flw NY.PJ
variable{P X Y U V X' Y' U':Finset Complex}{n C B T T₀ T₁ K L M N Z W:Nat}{D A H R:Finset Real} {i j m k p G r:Nat}{x y z w x' y' z':Complex}{a b₀ s t u v:Real}{b:Bool}{f:cH Complex} {q q' q'':Nat->Complex->Set Complex}{π:Nat->Nat}{g l:Real->Set Real}{d d':Complex->Real}
variable{e:Rw}{β:KM}
variable{h₀ h₁:Real->ℤ}
def jg D e i b s:=m5 (b1 D (lJ e i) s) (e (i+1) b) s
lemma jt D e i b:UT (jg D e i b):=λ_=>mdt ..
lemma vj(h:HN e m)(H:i< m)(c:lJ e (i+1) s=lJ e (i+1) t) D(b:Bool):jg D e i b s=jg D e i b t:=by
 rw[jg,jg,bE (h.dwn i H _ _ c)]
 exact mdq _ (bq.1 c b)
abbrev jD(e:Rw)(i:Nat)(b:Bool)(J:s∈D):=show av _ (jg D e i b)=1/2 by
 refine Eq.trans ?_ (mdm (bn J (lJ e i)) (e (i+1) b))
 exact aq (λt h=>by rw[jg,bE (Mb.1 h).2])
def fog(β:KM) Y i x:=av Y (λy=>f3 (β i (pA x y)))
def rG D e β Y i b₀ x:=zG b₀ Y (pA x) D (lJ e i) (lJ e (i+1))+2*fog β Y i x
def GV D e i k x x' y:=f3 (¬rW D e i k (pA x y) (pA x' y))
lemma XI β Y i x:0<=fog β Y i x:=vN (λ_ _=>(lB _).1)
lemma Hc(h:Tc P D X Y U n T T₁ m e β q) (o:x∈X)(i:Nat)(c:0<b₀):0<=rG D e β Y i b₀ x:=add_nonneg (pyp c (h.Ht x o) _ _) (mul_nonneg (by simp) (XI ..))
lemma U1(h:Tc P D X Y U n T T₁ m e β q)(hi:i< m)
  (E:x∈X)(o:x'∈X)(I:q i x=q i x')(J:Y.Nonempty)
  (Q:0<k)(S:0<b₀)(hl:Up e (i+1) Y x x'):e9 k*av Y (GV D e i k x x')<=rG D e β Y i b₀ x+rG D e β Y i b₀ x':=by
 obtain⟨b,c⟩:=hl
 have t (y)(J:y∈Y):=(let a:=pA x y;let d:=pA x' y;let f:=c y J;let g:¬β i a->lJ e i a=lJ e i d:=(λh'=>h.c5 _ hi.le _ E _ o I _ (Fu _ J) (Or.inr h'));(by
  by_cases t:β i a
  ·rw[lU t]
   have c:=mul_le_mul (Eps Q) (lB (¬rW D e i k a d)).2
    (lB _).1 zero_le_one
   linarith only[c,(jt D e i b a).1,(jt D e i b d).2]
  have s:=g t
  rw[gf t,mul_zero,add_zero,jg,jg,←bE s]
  have o:=mdl (b1 D (lJ e i) a) f.le
  by_cases c:rW D e i k a d
  ·rw[gf (not_not.2 c),mul_zero]
   exact sub_nonneg.2 o
  rw[lU c,mul_one]
  by_contra! h
  exact c ⟨s,b,f.ne',by rw[abs_of_nonneg (sub_nonneg.2 o)];exact h.le⟩:e9 k*f3 (¬rW D e i k a d)<=jg D e i b a-jg D e i b d+2*f3 (β i a)))
 have s:=AV t
 rw[AM,AA,vb,AM] at s
 apply s.t
 unfold rG fog
 have O:=(let a:=pA x;let f:=h.Ht x E;show av Y (jg D e i b∘a)<=1/2+zG b₀ Y a D (lJ e i) (lJ e (i+1)) by
  rw[←Av J (1/2),zG,←AA]
  apply vr (lJ e i∘a)
  intro x c
  rw[AA,Av (bn c (lJ e i∘a)),qf _ _ _ c,←jD e i b (f x c)]
  exact(IQ f (g:=lJ e i) (x:=x) rfl (lJ e (i+1))).uw
   (bn c (lJ e i∘a)) S (λ_=>jt ..) (jt D e i b)
    (λ_ _ _ _ F=>vj h.n6 hi F.s _ _))
 have c:=(let a:=pA x';let f:=h.Ht x' o;show 1/2<=av Y (jg D e i b∘a)+zG b₀ Y a D (lJ e i) (lJ e (i+1)) by
  rw[←Av J (1/2),zG,←AA]
  apply vr (lJ e i∘a)
  intro x c
  rw[AA,Av (bn c (lJ e i∘a)),qf _ _ _ c,←jD e i b (f x c)]
  exact(IQ f (g:=lJ e i) (x:=x) rfl (lJ e (i+1))).l7
   (bn c (lJ e i∘a)) S (λ_=>jt ..) (jt D e i b)
    (λ_ _ _ _ F=>vj h.n6 hi F.s _ _))
 have F:=XI β Y i x'
 unfold fog at F
 simp only[cD] at O c
 linarith only[O,c,F]
def Lx D e i k x x' y z:=f3 (¬rW D e i k (pA x y) (pA x' y)∧¬rW D e i k (pA x z) (pA x' z))
def kt D e Y U i k x x':=av Y (λy=>av U (Lx D e i k x x' y))
def tax D e β Y U i b₀ x:=rG D e β Y i b₀ x+rG D e β U i b₀ x
lemma OK(h:Tc P D X Y U n T T₁ m e β q)(H:i< m) (p:x∈X)(c:x'∈X)(O:q i x=q i x')(Q:Y.Nonempty)(u:U.Nonempty) (o:0<k)(J:0<b₀)(S:OE e (i+1) Y x x'):e9 k*kt D e Y U i k x x'<=rG D e β Y i b₀ x+rG D e β Y i b₀ x':=by
 refine le_trans (mul_le_mul_of_nonneg_left (AV ?_) (e5 o).le) (by
   rcases S with S|S
   ·exact U1 h H p c O Q o J S
   have v (y):GV D e i k x x' y=GV D e i k x' x y:=congrArg f3 (propext (not_congr ⟨rW.swap,rW.swap⟩))
   rw[aq (λy _=>v y),add_comm]
   exact U1 h H c p O.s Q o J S)
 intro y _
 apply Au u
 intro z _
 unfold Lx GV f3
 split_ifs<;>norm_num
 tauto
lemma Rsk(h:Tc P D X Y U n T T₁ m e β q)(hi:i< m) (S:x∈X)(o:x'∈b1 X (q i) x)(F:Y.Nonempty) (E:U.Nonempty)(I:0<k)(J:0<b₀):let l:=q (i+1)
  let c:=tax D e β Y U i b₀
  e9 k*kt D e Y U i k x x'<=e9 k*f3 (l x'=l x)+2*c x+c x':=by
 intro l c
 have t:=Hc h S i J
 have O:=Hc h.f1 S i J
 have s:=Hc h (bs o) i J
 have j:=Hc h.f1 (bs o) i J
 obtain⟨o,K⟩:=Mb.1 o
 unfold c tax
 by_cases L:l x'=l x
 ·rw[lU L,mul_one]
  have t:kt D e Y U i k x x'<=1:=Au F (λ_ _=>Au E (λ_ _=>(lB _).2))
  linarith[mul_le_mul_of_nonneg_left t (e5 I).le]
 rw[gf L,mul_zero]
 rcases h.OR _ (Nc _) hi x S x' o (Ne.symm L) with A|A
 ·linarith[t,O,j,OK h hi S o K.s F E I J A]
 have a:kt D e Y U i k x x'=kt D e U Y i k x x':=by
  unfold kt
  rw[AW]
  exact aq (λ_ _=>aq (λ_ _=>congrArg f3 (propext and_comm)))
 rw[a]
 linarith[O,t,s,OK h.f1 hi S o K.s E F I J A]
abbrev OE.d2(h:OE e i Y x x')(J:y∈Y):=show _≠_ by
 intro o
 rcases h with⟨b,c⟩|⟨b,c⟩
 ·exact(c y J).ne' (bq.1 o b)
 exact(c y J).ne (bq.1 o b)
def Clr e i y z x:=(pY e i (pA x y),pY e i (pA x z))
def RW D e(q:Nat->Complex->Set Complex) X i x y z:=rt D (lJ e) i (pA x y)*rt D (lJ e) i (pA x z)/rt X q i x
lemma RWR(h:Tc P D X Y U n T T₁ m e β q) (c:x∈X)(o:y∈Y)(J:z∈U)(i:Nat):0<RW D e q X i x y z:=div_pos (mul_pos (rO (h.Ht _ c _ o) _ _) (rO (h.f1.Ht _ c _ J) _ _)) (rO c _ _)
lemma Rwr D e q X i x y z:RW D e q X i x y z=RW D e q X i x z y:=by unfold RW;rw[mul_comm]
lemma Yn(h:HN e m)(H:i< m)(S:s∈D) (o:lJ e i s=lJ e i t):Bq (b1 D (lJ e i) t) (lJ e (i+1)) (lJ e (i+1) s)=rt D (lJ e) i s:=by
 rw[←bE o]
 exact ak S (λ_ _ c=>h.dwn i H _ _ c)
lemma rh(h:Tc P D X Y U n T T₁ m e β q)(hi:i< m)(E:x∈X)(O:y∈Y)(S:z∈U)
  (c:x'∈b1 (b1 X (q i) x) (C9 (lJ e i) y z) w):let A:=b1 X (q i) x
  let d:=C9 (lJ e i) y z
  let L:=b1 D (lJ e i) (pA w y)
  let M:=b1 D (lJ e i) (pA w z)
  m0 A d w*RW D e q X i x' y z<=o4 (b1 A d w) (C9 (lJ e (i+1)) y z) (L×ˢ M) (b5 (lJ e (i+1))) x':=by
 intro A d L M
 have o:=bs (bs c)
 let b:=C9 (lJ e (i+1)) y z;let f:=E;let g:∀a∈X,b a=b x'->q (i+1) a=q (i+1) x':=(λ_ I F=>(by
   by_contra t
   rcases h.OR _ (Nc _) hi _ I _ o t with c|c
   ·exact c.d2 O (Prod.mk.inj F).1
   exact c.d2 S (Prod.mk.inj F).2));have s:m0 (b1 X (q i) x) d w*m0 (b1 (b1 X (q i) x) d w) b x'<=rt X q i x':=by
  let A:=b1 X (q i) x
  let H:=b1 A d w
  have s:m0 A (q (i+1)) x'=rt X q i x':=by
   unfold A
   rw[←bE (Mb.1 (bs c)).2]
   exact ak (bs (bs c))
    (λ_ _ J=>h.p6.Vs _ _ (NC i) hi _ _ J)
  have j:b1 H b x'⊆b1 A (q (i+1)) x':=by
   intro a O
   obtain⟨o,t⟩:=Mb.1 O
   exact Mb.2 ⟨bs o,g _ (bs (bs o)) t⟩
  rw[←s,dF,dF,dF,div_mul_div_comm,mul_comm (#A:Real),mul_div_mul_left _ _ (dr (⟨_,c⟩)).ne']
  exact div_le_div_of_nonneg_right (by exact_mod_cast Fc j) (by positivity)
 obtain⟨K,J⟩:=Prod.mk.inj (Mb.1 c).2
 unfold o4 b5
 rw[show C9 (lJ e (i+1)) y z x'=(lJ e (i+1) (pA x' y),lJ e (i+1) (pA x' z)) from rfl,Vq]
 unfold L M
 rw[Yn h.n6 hi (h.Ht _ o _ O) K,Yn h.n6 hi (h.f1.Ht _ o _ S) J]
 rw[RW,←mul_div_assoc,div_le_div_iff₀ (rO o _ _) (mJ c _)]
 rw[mul_comm (m0 A d w),mul_assoc]
 exact mul_le_mul_of_nonneg_left s
  (mul_pos (rO (h.Ht _ o _ O) _ _) (rO (h.f1.Ht _ o _ S) _ _)).le
lemma wb(h:Tc P D X Y U n T T₁ m e β q)(hi:i< m)(Q:x∈X)(o:y∈Y)(J:z∈U)
  (F:Real->Real)(I:∀s,0<=F s)
  (E:∀s t,lJ e (i+1) s=lJ e (i+1) t->F s=F t)(ha:0<=a)
  (hh:∀s∈D,av (b1 D (lJ e i) s) F<=a):av (b1 X (q i) x) (λu=>RW D e q X i u y z*F (pA u y))<=16*a:=by
 let V:=b1 X (q i) x
 let d:=C9 (lJ e i) y z
 let l:=lJ e (i+1)
 have K (v)(hv:v∈V.image d):Bq V d v*av (P6 V d v) (λu=>RW D e q X i u y z*F (pA u y))<=a:=by
  obtain⟨w,A,rfl⟩:=Fi.1 hv
  let L:=b1 D (lJ e i) (pA w y)
  let M:=b1 D (lJ e i) (pA w z)
  have B:=h.Ht _ (bs A) _ o
  have c:=h.f1.Ht _ (bs A) _ J
  have O:=(show let L:=b1 D (lJ e i) (pA w y)
   let M:=b1 D (lJ e i) (pA w z)
   lW (b1 V (C9 (lJ e i) y z) w)
    (C9 (lJ e (i+1)) y z) (L×ˢ M) (b5 (lJ e (i+1))) by
   intro L M u C
   obtain⟨C,c⟩:=Mb.1 C
   obtain⟨c,I⟩:=Prod.mk.inj c
   exact⟨(pA u y,pA u z),Fp.2 ⟨Mb.2
    ⟨h.Ht _ (bs C) _ o,c⟩,Mb.2 ⟨h.f1.Ht _ (bs C) _ J,I⟩⟩,rfl⟩).m3 (f:=λu=>F (pA u y))
   (u:=λv=>F v.1) (λ_ _=>I _) (by
    intro u _ v _ S
    exact(E _ _ (Prod.mk.inj S).1).ge)
  rw[ZK L (show M.Nonempty from bn c _) F] at O
  apply le_trans _ (O.t (hh _ B))
  rw[←AM]
  refine AV ?_
  intro u C
  rw[←mul_assoc]
  exact mul_le_mul_of_nonneg_right (rh h hi Q o J C) (I _)
 rw[avl _ d]
 apply(Fs K).t
 rw[FN,nsmul_eq_mul]
 exact mul_le_mul_of_nonneg_right (by exact_mod_cast(let g:=hi.le;let j:=o;let k:=J;by
  have S:#((b1 X (q i) x).image (Clr e i y z))<=16:=lu _ |>.trans (by simp)
  refine le_trans (rZ ?_) S
  intro a o b J E
  obtain⟨o,B⟩:=Mb.1 o
  obtain⟨J,c⟩:=Mb.1 J
  obtain⟨E,O⟩:=Prod.mk.inj E
  exact Pe (h.c5 i g _ o _ J (B.t c.s) _ (Fu _ j) (Or.inl E))
   (h.c5 i g _ o _ J (B.t c.s) _ (Fr _ k) (Or.inl O)))) ha
lemma rW.m3(J:HN e m)(H:i< m)(C:lJ e (i+1) t=lJ e (i+1) u) (h:rW D e i k s t):rW D e i k s u:=by
 let⟨o,b,O,S⟩:=h
 let c:=bq.1 C b
 exact⟨o.t (J.dwn _ H _ _ C),b,by rwa[←c],by rwa[←mdq _ c]⟩
abbrev wD(h:Tc P D X Y U n T T₁ m e β q)(hi:i< m)(J:x∈X)(O:y∈Y)(S:z∈U)(c:32<=k):=show _<=6/(k:Real) by
 let s:0<k:=by omega
 let hp:=e5 s
 refine(wb h hi J O S (λt=>f3 (rW D e i k (pA x y) t)) (λ_=>(lB _).1) (λ_ _ F=>congrArg f3 (propext ⟨rW.m3 h.n6 hi F,rW.m3 h.n6 hi F.s⟩)) (by positivity:0<=8*e9 k) (λ_ _=>nrr D e i s ..)).t ?_
 let o:(32:Real)<=k:=by exact_mod_cast c
 unfold e9
 rw[←mul_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
 nlinarith only[mul_le_mul_of_nonneg_right o (by positivity:0<=(k:Real)),show(0:Real)<=k by positivity]
def Hd D e q X i a x y z:=Wr a (RW D e q X i x y z)
lemma spn(h:Tc P D X Y U n T T₁ m e β q) (H:i< m) (p:x∈X)(v:Y.Nonempty)(Q:U.Nonempty)(S:32<=k)(J:0<=a) (c:12*(a*RE a)<=k):let A:=b1 X (q i) x
  TA A Y U (Hd D e q X i a)<=17+a*av A (kt D e Y U i k x):=by
 intro A
 rw[r4,show av A (kt D e Y U i k x)=TA A Y U _ from rfl,r4 A Y U _]
 unfold TA Hd
 have O:=AV (X:=Y) (λy o=>AV (X:=U) (λz F=>(show let V:=b1 X (q i) x
   av V (λu=>Wr a (RW D e q X i u y z))<=17+a*av V (λu=>Lx D e i k x u y z) by
   intro V
   have t:=AV (X:=V) (λu Q=>JQ J (RWR h (bs Q) o F i) (rW D e i k (pA x y) (pA u y)) (rW D e i k (pA x z) (pA u z)))
   rw[AA,AA,AM,AM,AA] at t
   have O:=wD h.f1 H p F o S
   simp only[Rwr _ _ _ _ i _ z y] at O
   have w:a*RE a*(6/(k:Real)+6/k)<=1:=by
    rw[←add_div,←mul_div_assoc,div_le_iff₀ (by exact_mod_cast(by omega:0<k))]
    linarith
   have l:=(mul_le_mul_of_nonneg_left (add_le_add (wD h H p o F S) O) (by positivity)).t w
   unfold Lx
   linarith only[t,l,(by simpa only[mul_one] using wb h H p o F (λ_=>1) (λ_=>zero_le_one) (λ_ _ _=>rfl) zero_le_one (λ_ E=>(Av (bn E _) _).le))])))
 simpa only[AA,Av Q,Av v,AM] using O
lemma YX(h:Tc P D X Y U n T T₁ m e β q) (p:i< m) (S:X.Nonempty)(y:Y.Nonempty)(u:U.Nonempty)(t:0<T₁) (K:32<=k)(O:0<=a)(o:12*(a*RE a)<=k) (b:0<b₀)(hl:2*a<=T₁):TA X Y U (Hd D e q X i a)<=18+(3*a/e9 k)*av X (tax D e β Y U i b₀):=by
 have c:=AV (X:=X) (λx J=>spn h p J y u K O o)
 unfold TA at c
 rw[vR,AA,Av S,AM] at c
 apply c.t
 have Q:=e5 (by omega:0<k)
 have E:let l:=q i
  let c:=tax D e β Y U i b₀
  e9 k*av X (λx=>av (b1 X l x) (kt D e Y U i k x))<=e9 k*(2/T₁)+3*av X c:=by
  intro l c
  have E (x)(J:x∈X):e9 k*av (b1 X l x) (kt D e Y U i k x)<=e9 k*rt X q i x+2*c x+av (b1 X l x) c:=by
   have o:=AV (X:=b1 X l x) (λ_ S=>Rsk h p J S y u (by omega:0<k) b)
   rw[AM,AA,AA,AM,Av (bn J l),Xh h.p6 p J] at o
   exact o
  have o:=AV E
  rw[AM,AA,AA,AM,AM,vR] at o
  linarith only[o,mul_le_mul_of_nonneg_left (DB h.p6 p S t) (e5 (by omega:0<k)).le]
 have H:a*(2/(T₁:Real))<=1:=by
  rw[←mul_div_assoc,div_le_iff₀ (by bound)]
  linarith
 apply le_of_mul_le_mul_left _ Q
 rw[mul_add (e9 k) 18,←mul_assoc (e9 k) _,mul_div_cancel₀ _ Q.ne']
 linarith only[mul_le_mul_of_nonneg_left E O,mul_le_mul_of_nonneg_left H Q.le]
def HZ β m X Y:=av X (λx=>∑i∈range m,fog β Y i x)
lemma HO β m X Y:0<=HZ β m X Y:=vN (λ_ _=>sg (λ_ _=>XI ..))
lemma zV f π p m (o:X.Nonempty)(J:Y.Nonempty):av (range p) (λr=>HZ (Nj f p r π) m X Y)<=m*(2/(p:Real)):=by
 let c (i:Nat)(s:Real):av (range p) (λr=>f3 (Nj f p r π i s))<=2/(p:Real):=by
  rw[vf,cr]
  exact div_le_div_of_nonneg_right (by exact_mod_cast(by
   let L (b:Bool):=(range p).filter λr=>e3 p r (π i) (c6 b (f.L4 s))
   have J (b):#(L b)<=1:=by
    refine nD.2 ?_
    intro r h r' o
    obtain⟨O,c⟩:=Fm.1 h
    obtain⟨T,S⟩:=Fm.1 o
    exact yq (FR.1 O) (FR.1 T) c S
   refine le_trans (Fc ?_) ((FU (L true) (L false)).t (Na (J true) (J false)))
   intro r h
   obtain⟨h,_,b,c⟩:=Fm.1 h
   cases b
   ·exact Fr _ (Fm.2 ⟨h,c⟩)
   exact Fu _ (Fm.2 ⟨h,c⟩))) (by positivity)
 let h (x:Complex)(i:Nat):av (range p) (λr=>fog (Nj f p r π) Y i x)<=2/(p:Real):=by
  unfold fog
  rw[AW]
  exact Au J (λy _=>c i (pA x y))
 unfold HZ
 rw[AW]
 apply Au o
 intro x _
 rw[vm]
 simpa only[FN,cr,nsmul_eq_mul] using Fs (s:=range m) (λi _=>h x i)
def QT β m b X Y:=HZ β m X Y<=m*b
lemma QT.f1(h:QT β m b₀ X Y):QT β m b₀ Y X:=by unfold QT;rw[(λβ m X Y=>(by
 unfold HZ fog
 rw[vm,vm]
 exact fc rfl (λi _=>by
  rw[AW]
  exact aq (λy _=>aq (λx _=>by rw[pw x y]))):HZ β m X Y=HZ β m Y X))];exact h
lemma chr(h:Tc P D X Y U n T T₁ m e β q) (o:Tc P D Y X U' n T T₁ m e β q')(s:SP P D n C) (O:0<n)(H:C<=T)(w:OW m T k a b₀)(J:QT β m b₀ X Y):av X (λx=>∑i∈range m,rG D e β Y i b₀ x)<=4*m*b₀:=by
 have S (x)(F:x∈X):∑i∈range m,rG D e β Y i b₀ x<=2*m*b₀+2*∑i∈range m,fog β Y i x:=by
  have c:=pnp s o.sub (DN O o.d1) (h.Ht _ F) (Subset.refl _) H o.d1 (lJ e) h.n6.dwn (λ_ _ _ _=>h.n6.zero _ _) w.pos
  unfold rG
  rw[Fd,←fm]
  exact add_le_add (c.t (by linarith only[w.log])) le_rfl
 have c:=AV S
 rw[AA,Av (DN O h.d1),AM] at c
 unfold QT HZ at J
 linarith only[c,J]
def t5 D e q X m a x y z:=∑i∈range m,Hd D e q X i a x y z
lemma Xa D e q X m a x y z:0<=t5 D e q X m a x y z:=sg (λ_ _=>le_max_left ..)
def b3 D e (q:Nat->Complex->Set Complex) X x y z i:=Rl (m0 D (lJ e i) (pA x y))+Rl (m0 D (lJ e i) (pA x z))-Rl (m0 X (q i) x)
lemma PRF(h:Tc P D X Y U n T T₁ m e β q) (o:x∈X)(O:y∈Y)(S:z∈U) i:let b:=b3 D e q X x y z
  Rl (RW D e q X i x y z)=b (i+1)-b i:=by
 intro b
 have J:=h.Ht _ o _ O
 have c:=h.f1.Ht _ o _ S
 rw[RW,Rd (mul_pos (rO J _ _) (rO c _ _)).ne' (rO o _ _).ne',Rm (rO J _ _).ne' (rO c _ _).ne']
 unfold b b3 rt
 rw[Rd (mJ J _).ne' (mJ J _).ne',Rd (mJ c _).ne' (mJ c _).ne',Rd (mJ o _).ne' (mJ o _).ne']
 ring
section
variable{S:Nat}{u₁ u₂ u₃:Complex->Set Complex}{V₁:Finset P1}
section
open NY.Lb
lemma sbr(I:SP P D n C)(h:SJ P n B) (ha:F6 X u₁ T M)(hb:F6 Y u₂ T N) (F:X⊆P)(Q:Y⊆P)(hA:0<M)(hH:0<N) (hN:30*(M*N)^13<=n)(ht:0<T)(hn:2*T^3<=n) (hX:n<=T*#X)(hY:n<=T*#Y) (hv:V₁⊆X×ˢ Y)(hf:F3 V₁ u₁ u₂ l)(hk:LC n T C B (max M N)<k):T*#(rF V₁ D l k)<#X*#Y:=by
 by_contra! c
 let Z:=rF V₁ D l k
 let E:=Z∩P.offDiag
 have t:E⊆X×ˢ Y:=FL.t ((Ff ..).t hv)
 apply hk.ng
 refine VB I h ha hb F Q hA hH hN ht fR t (λi hi j O=>hf i (Ff _ _ (fi.1 hi).1) j (Ff _ _ (fi.1 O).1)) (λi hi=>(Fm.1 (fi.1 hi).1).2) ?_
 have S:#Z<=n+#E:=by
  have J:Z \ P.offDiag⊆P.diag:=by
   intro i hi
   obtain⟨hi,O⟩:=mem_sdiff.1 hi
   obtain⟨o,s⟩:=Fp.1 (hv (Fm.1 hi).1)
   exact Fk.2 ⟨F o,by_contra (λJ=>O (Fo.2 ⟨F o,Q s,J⟩))⟩
  rw[←ca Z P.offDiag]
  exact Nd ((Fc J).t (by rw[diag_card,I.basic.s3])) _
 have K:n^2<=T^3*(n+#E):=calc _<=T*#X*(T*#Y):=by rw[sq];exact NM hX hY
  _=T^2*(#X*#Y):=by ring
  _<=T^2*(T*#Z):=Nm _ c
  _=T^3*#Z:=by ring
  _<=_:=Nm _ S
 nlinarith only[K,Nl n hn]
end
lemma sbb(h:Gr P D n C B Z W)(s:Lb.SJ P n B)(c:En S T Z W) (Q:i<=S+1)(u:j<=S+1)(x:X⊆P)(y:Y⊆P) (m:V₁⊆b6 n X u₁ i×ˢ b6 n Y u₂ j)(f:Lb.F3 V₁ u₁ u₂ l):Am S*#(Lb.rF V₁ D l (rT S (2^i) (2^j)))<=n*n:=by
 let V:=b6 n X u₁ i
 let U:=b6 n Y u₂ j
 let H:=Am S
 let J:=Lb.rF V₁ D l (rT S (2^i) (2^j))
 have v:V⊆X:=Ff ..
 have w:U⊆Y:=Ff ..
 have a:=(Fc x).t h.card.le
 have b:=(Fc y).t h.card.le
 have o:=(Fc v).t a
 have O:=(Fc w).t b
 have g:#J<=#V*#U:=(Fc ((Ff ..).t m)).t (FC ..).le
 by_cases K:n<=H*#V
 ·by_cases d:n<=H*#U
  ·have p:=Jf h.pos a (Subset.refl V) (T:=2*H) (by rw[mul_assoc];omega)
   have q:=Jf h.pos b (Subset.refl U) (T:=2*H) (by rw[mul_assoc];omega)
   have hs:=c.bF
   have z:Z<=H:=c.bC.t (by have:=c.cQ;unfold H;omega)
   have t:=sbr h.uP s p q (v.t x) (w.t y) (by positivity) (by positivity) (c.l6 h Q u) (by have:=h.T4.t z;omega) (h.yi (show H<=W by have:=c.S5;unfold H;omega)) (by rw[mul_assoc];omega) (by rw[mul_assoc];omega) m f (k:=rT S (2^i) (2^j)) (h.pB z (by positivity) (c.log Q u))
   exact(Nl _ (by omega:H<=2*H)).t (t.le.trans (NM o O))
  exact(Nm H g).t (by rw[mul_left_comm];exact NM o ((not_le.1 d).le))
 exact(Nm H g).t (by rw[←mul_assoc];exact NM ((not_le.1 K).le) O)
lemma jJ(h:Gr P D n C B Z W)(hs:Lb.SJ P n B)(O:En S T Z W)
  (hx:X⊆P)(hy:Y⊆P)(hf:gR X Y u₁ u₂ e m)
  (o:n<=2*T*#X)(J:n<=2*T*#Y)
  (hu:Gl X u₁ n L)(hv:Gl Y u₂ n L)(hl:L<=2^S):av X (λx=>av Y (λy=>f3 (pF n S D X Y u₁ u₂ (lJ e m) x y)))<=1/25:=by
 let g (i:P1):=pF n S D X Y u₁ u₂ (lJ e m) i.1 i.2
 have c:av (X×ˢ Y) (λi=>f3 (g i))<=1/25:=by
  rw[vf,div_le_div_iff₀ (dr ((DN h.pos o).product (DN h.pos J)))
   (by simp),one_mul,mul_comm,FC,nc]
  exact_mod_cast(let k:=o;let l:=J;by
   let J:=(X×ˢ Y).filter (λa=>pF n S D X Y u₁ u₂ (lJ e m) a.1 a.2)
   let A:=range (S+2)×ˢ range (S+2)
   let v (i:P1):=(i5 n X u₁ i.1,i5 n Y u₂ i.2)
   have t (i)(hi:i∈J):v i∈A:=by
    obtain⟨hx,hy⟩:=Fp.1 (Fm.1 hi).1
    exact Fp.2 ⟨FR.2 (Nu (bX hu hl hx)),FR.2 (Nu (bX hv hl hy))⟩
   have s:Am S*#J<=#A*(4*(n*n)):=by
    refine Ph.Aj v t ?_
    rintro⟨i,j⟩ hij
    obtain⟨hi,K⟩:=Fp.1 hij
    apply le_trans _ ((let b:=(i,j).1;let d:=(i,j).2;let f:=O;(by
     let L:=b6 n X u₁ b×ˢ b6 n Y u₂ d
     let a (z:P1):=pY e m (s0 z)
     have E:#(nV:Finset (Bool×Bool))=4:=by simp
     rw[←E]
     apply Ph.Aj a (λ_ _=>FV _)
     intro c _
     let V:=L.filter (λz=>a z=c)
     have F:Lb.F3 V u₁ u₂ (lJ e m):=by
      rintro⟨x,y⟩ G ⟨x',y'⟩ o J O
      obtain⟨G,H⟩:=Fm.1 G
      obtain⟨o,I⟩:=Fm.1 o
      obtain⟨hx,hy⟩:=Fp.1 G
      obtain⟨M,p⟩:=Fp.1 o
      exact hf _ (Fm.1 hx).1 _ (Fm.1 hy).1 _ (Fm.1 M).1
       _ (Fm.1 p).1 J O (H.t I.s)
     refine le_trans ?_ (sbb h hs f (nf (FR.1 hi)) (nf (FR.1 K)) hx hy (Ff ..) F)
     apply Nm
     apply Fc
     intro z Q
     obtain⟨Q,q⟩:=Fm.1 Q
     exact Fm.2 ⟨Fm.2 ⟨(Fm.1 Q).1,q⟩,(Fm.1 Q).2⟩:Am S*(Lb.rF (b6 n X u₁ b×ˢ b6 n Y u₂ d) D (lJ e m) (rT S (2^b) (2^d))).card<=4*(n*n))))
    apply Nm
    apply Fc
    intro a F
    obtain⟨F,O⟩:=Fm.1 F
    obtain⟨F,w⟩:=Fm.1 F
    obtain⟨G,U⟩:=Fp.1 F
    obtain⟨c,o⟩:=Prod.mk.inj O
    refine Fm.2 ⟨Fp.2 ⟨Fm.2 ⟨G,c⟩,Fm.2 ⟨U,o⟩⟩,?_⟩
    unfold pF T9 at w
    rw[c,o] at w;exact w
   rw[show A=range (S+2)×ˢ range (S+2) from rfl,FC,cr] at s
   have u:=NM (k.t (Nl _ O.cQ))
    (l.t (Nl _ O.cQ))
   apply No _ O.Zs
   calc
    _=25*(Am S*#J):=by rw[mul_left_comm]
    _<=25*((S+2)*(S+2)*(4*(S*#X*(S*#Y)))):=Nm _ (s.t (Nm _ (Nm _ u)))
    _=100*((S+2)*(S+2))*(S*S)*(#X*#Y):=by ring
    _<=_:=Nl _ O.s5)
 unfold av at c⊢
 rw[fP,FC,nc,mul_comm,←div_div] at c
 rw[←iU]
 exact c
lemma QP(g:Tc P D X Y U n T T₁ m e β q)(h:x∈X)(c:y∈Y) (u:¬pF n S D X Y u₁ u₂ (lJ e m) x y):1<=(rT S (T9 n X u₁ x) (T9 n Y u₂ y):Real)*m0 D (lJ e m) (pA x y):=by
 rw[dF,←mul_div_assoc,le_div_iff₀ (dr ⟨_,g.Ht x h y c⟩),one_mul]
 exact_mod_cast(not_le.1 u).le
def P5 n S m D X Y e (q q':Nat->Complex->Set Complex) x y:=f3 (pF n S D X Y (q m) (q' m) (lJ e m) x y)
def TT n S m D X Y U e q q' q'' a x y z:=t5 D e q X m a x y z+m*a*(P5 n S m D X Y e q q' x y+P5 n S m D X U e q q'' x z)
lemma TC(h:0<=a):0<=TT n S m D X Y U e q q' q'' a x y z:=add_nonneg (Xa ..) (mul_nonneg (mul_nonneg (by simp) h) (add_nonneg (lB _).1 (lB _).1))
lemma TG(h:Gr P D n C B Z W)(o:En S T Z W) (g:Tc P D X Y U n T T₁ m e β q) (O:x∈X)(Q:y∈Y)(v:z∈U)(A:0<=a) (j:T9 n Y (q' m) y<=T9 n X (q m) x) (c:T9 n U (q'' m) z<=T9 n X (q m) x):m*a-162*Rl S<=TT n S m D X Y U e q q' q'' a x y z:=by
 let L:=P5 n S m D X Y e q q' x y
 let M:=P5 n S m D X U e q q'' x z
 have t:=Xa D e q X m a x y z
 have l:0<=L:=(lB _).1
 have V:0<=M:=(lB _).1
 have hp:=RG (by exact_mod_cast(by have:=o.rg;omega):1<=(S:Real))
 have J (E:1<=L+M):m*a-162*Rl S<=TT n S m D X Y U e q q' q'' a x y z:=by
  refine le_trans (b:=(m:Real)*a) (by linarith) ?_
  exact(le_mul_of_one_le_right (by positivity) E).t (le_add_of_nonneg_left t)
 by_cases H:pF n S D X Y (q m) (q' m) (lJ e m) x y
 ·exact J (by rw[show L=1 from lU H];linarith)
 by_cases p:pF n S D X U (q m) (q'' m) (lJ e m) x z
 ·exact J (by rw[show M=1 from lU p];linarith)
 refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by positivity:0<=(m:Real)*a) (add_nonneg l V)))
 linarith only[(show-(162*Rl S)<=b3 D e q X x y z m by
  have A:=QP g O Q H
  have w:=QP g.f1 O v p
  rw[rT,max_eq_left j] at A
  rw[rT,max_eq_left c] at w
  have hs:=o.rg
  refine QZ (by omega) (by unfold T9;positivity) (mJ (g.Ht x O y Q) _) (mJ (g.f1.Ht x O z v) _) (mJ O _) ?_ ?_ (tgm h o O g.sub g.d1 _)
  ·rwa[rT,max_self]
  rwa[rT,max_self]),(by
  let L:=b3 D e q X x y z
  have S:L 0<=0:=by
   unfold L b3
   rw[BX O (λu F=>g.p6.f0 u F x O),Ro,sub_zero]
   exact add_nonpos (Lj (g.Ht x O y Q) _) (Lj (g.f1.Ht x O z v) _)
  have O (i:Nat):L (i+1)-L i+a<=Hd D e q X i a x y z:=by
   have F:Rl (RW D e q X i x y z)=L (i+1)-L i:=PRF g O Q v i
   rw[←F];exact le_max_right ..
  have F:=Fs (s:=range m) (λi _=>O i)
  rw[Fd,sG,FN,nsmul_eq_mul,cr] at F
  exact le_trans (add_le_add (by linarith:L m<=L m-L 0) le_rfl) F:b3 D e q X x y z m+m*a<=t5 D e q X m a x y z)]
lemma TB(h:Gr P D n C B Z W)(v:Lb.SJ P n B)(O:En S T Z W) (l:LF (tW T₁ m)<=2^S)(w:OW m T k a b₀) (K:32<=k)(t:T<=T₁) (g:Tc P D X Y U n T T₁ m e β q) (o:Tc P D Y U X n T T₁ m e β q')(c:Tc P D U X Y n T T₁ m e β q'') (H:gR X Y (q m) (q' m) e m)(J:gR X U (q m) (q'' m) e m) (V:QT β m b₀ X Y)(Q:QT β m b₀ X U):TA X Y U (TT n S m D X Y U e q q' q'' a)<=26*m+m*a*(1/25+1/25):=by
 have ht:=h.T4.t O.bC
 have p:=(let b:=h.pos;let d:0<T:=(by omega);let f:=h.c4.t O.bC;show TA X Y U _<=26*m by
  have j:=DN b g.d1
  have p:=Fs (s:=range m) (λi hi=>YX g (FR.1 hi) j (DN b o.d1) (DN b c.d1) (d.te t) K w.n2 w.o6 w.pos (w.cQ.t (by exact_mod_cast t)))
  rw[Fd,FN,cr,nsmul_eq_mul,←fm,←vm X (range m) _] at p
  have u:0<k:=lt_of_lt_of_le (by decide) w.rg
  have l:0<=3*a/e9 k:=div_nonneg (mul_nonneg (by norm_num) w.n2) (e5 u).le
  have z:av X (λx=>∑i∈range m,tax D e β Y U i b₀ x)<=8*m*b₀:=by
   simp only[tax,Fd,AA]
   linarith only[chr g o.f1 h.uP b f w V,chr g.f1 c h.uP b f w Q]
  have A:=mul_le_mul_of_nonneg_left z l
  have O:=mul_le_mul_of_nonneg_left w.cT (by positivity:0<=(m:Real))
  have F:TA X Y U (t5 D e q X m a)=∑i∈range m,TA X Y U (Hd D e q X i a):=by
   unfold TA t5
   simp only[vm]
  rw[F]
  exact p.t (by linarith only[A,O]))
 have G:=add_le_add (jJ h v O g.sub o.sub H g.d1 o.d1 g.p6.sld o.p6.sld l) (jJ h v O g.sub c.sub J g.d1 c.d1 g.p6.sld c.p6.sld l)
 have E:=add_le_add p (mul_le_mul_of_nonneg_left G (mul_nonneg (by positivity:(0:Real)<=m) w.n2))
 have y:=DN h.pos o.d1
 have u:=DN h.pos c.d1
 unfold TA TT P5
 simpa only[TA,AA,AM,Av u,Av y] using E
lemma gR.f1(h:gR X Y u₁ u₂ e i):gR Y X u₂ u₁ e i:=by
 intro y p x P q O Q J H o c
 rw[pw y x,pw q Q] at c⊢
 exact h _ P _ p _ J _ O o H c
section
variable{d₀ R₀ H₀:Nat}{I J J':Bc}{A₀ A₁:Finset Complex}
structure Ry(p R T₀ T T₁ m S Z W:Nat):Prop where
 pln:PJ.PQ (bC p) R T₀ T T₁ m Z W
 pos:0<p
 span:En S T Z W
 t9:LF (tW T₁ m)<=2^S
 LVL:0< m
 ZD:Rl S<=1024*m
 prm:∃(k:Nat)(b:Real),32<=k∧6<=p*b∧OW m T k 1000000 b
lemma contradiction(h:Gr P D n C B Z W)(hs:Lb.SJ P n B)
  (hp:Ry p R₀ T₀ T T₁ m S Z W)(hf:Wy f P n T T₁ m (bC p)):False:=by
 let⟨k,b,O,c,K⟩:=hp.prm
 let u:=1000000;let v:=b;let w:=hp.span;let E:=hp.t9;let F:=O;let G:=hp.pln.bF;let H:=hp.pos;let I:=c;let o:m*u-162*Rl S<=3*(26*m+m*u*(1/25+1/25)):=by
  obtain⟨X,Y,U,a,q,M,Q,J,V,c,o⟩:=hf
  obtain⟨r,hx,hy,hu⟩:=(let b:=DN h.pos V.d1;let d:=DN h.pos c.d1;let e:=DN h.pos o.d1;show ∃r,QT (Nj f p r a) m v X Y/\QT (Nj f p r a) m v Y U/\QT (Nj f p r a) m v U X by
   let L (r:Nat):=HZ (Nj f p r a) m X Y+HZ (Nj f p r a) m Y U+HZ (Nj f p r a) m U X
   have w:av (range p) L<=m*v:=by
    unfold L
    rw[AA,AA]
    apply(add_le_add (add_le_add (zV f a p m b d) (zV f a p m d e))
     (zV f a p m e b)).t
    have hh:(6:Real)/p<=v:=(div_le_iff₀ (by positivity)).2 (by rwa[mul_comm])
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hh (show 0<=(m:Real) by positivity))
   have c:(range p).Nonempty:=⟨0,FR.2 H⟩
   obtain⟨r,hr,h⟩:=ei _ L c
   have E:=(aW c h).t w
   unfold L at E
   have V:=HO (Nj f p r a) m X Y
   have G:=HO (Nj f p r a) m Y U
   have S:=HO (Nj f p r a) m U X
   exact⟨r,by unfold QT;linarith,by unfold QT;linarith,by unfold QT;linarith⟩)
  let b:=l1 f p r a;let d:=G;let g:=TRC H J h.uP V c.sub o.sub r;let i:=TRC H J h.uP c o.sub V.sub r;let j:=TRC H J h.uP o V.sub c.sub r;let l:=Ag H V c.f1 le_rfl r;let s:=Ag H c o.f1 le_rfl r;let t:=Ag H o V.f1 le_rfl r;let A:=TT n S m D X Y U b q M Q u
  let B':=TT n S m D Y U X b M Q q u
  let C':=TT n S m D U X Y b Q q M u
  have hh (x)(hx:x∈X)(y)(hy:y∈Y)(z)(hz:z∈U):m*u-162*Rl S<=A x y z+B' y z x+C' z x y:=by
   have hu:0<=A x y z:=TC K.n2
   have J:0<=B' y z x:=TC K.n2
   have G:0<=C' z x y:=TC K.n2
   rcases lrg (T9 n X (q m) x) (T9 n Y (M m) y)
    (T9 n U (Q m) z) with⟨hj,F⟩|⟨hj,F⟩|⟨hj,F⟩
   ·exact(TG h w g hx hy hz K.n2 hj F).t (by
     change A x y z<=_;linarith only[J,G])
   ·exact(TG h w i hy hz hx K.n2 hj F).t (by
     change B' y z x<=_;linarith only[hu,G])
   exact(TG h w j hz hx hy K.n2 hj F).t (by
    change C' z x y<=_;linarith only[hu,J])
  have ht:m*u-162*Rl S<=TA X Y U (λx y z=>A x y z+B' y z x+C' z x y):=aW (DN h.pos g.d1) (λx hx=>aW (DN h.pos i.d1) (λy hy=>aW (DN h.pos j.d1) (hh x hx y hy)))
  rw[Hk] at ht
  exact ht.t ((add_le_add (add_le_add
   (TB h hs w E K F d g i j l t.f1 hx hu.f1)
   (TB h hs w E K F d i j g s l.f1 hy hx.f1))
   (TB h hs w E K F d j g i t s.f1 hu hy.f1)).t (by linarith))
 have hl:(0:Real)< m:=by exact_mod_cast hp.LVL
 linarith[o,hl,hp.ZD]
def DK f A A' n T S H:=∃K:Nat,T<=K∧K<=2^S∧¬SV f A A' n K (1/(K:Real)^H)
def i4 Z:=LF (Z^2)
def rI Z:=i4 Z*Z^2
def lY d Z:=d*gS Z
def cQ(m:Nat):Nat:=2^(512*m)
lemma IG Z:Z<=i4 Z:=(gw (by decide:0<2)).t u8
lemma Kg Z:i4 Z<=rI Z:=by
 by_cases z:0<Z
 ·exact Nr _ (pow_pos z _)
 rw[show Z=0 by omega]
 simp[i4,rI,LF,LD,lq,lQ]
lemma dY:RD.P2 rI:=by
 let h:RD.P2 i4:=by
  refine⟨2*(2^120),?_⟩
  intro Z c
  rw[pow_mul]
  exact LZ (by bound)
 exact h.mul (RD.P2.pow _ RD.P2.id)
lemma ys(h:2<=d₀) Z:gS Z+1<=lY d₀ Z:=by
 let c:0<gS Z:=Nc _
 have:=Nl (gS Z) h
 unfold lY;omega
lemma jo m:gS (cQ m)=512*m+1:=by rw[cQ,gS,nw (by decide:1<2)]
lemma QI m:d5 (cQ m)=m:=by rw[d5,jo];omega
lemma qw(h:2<=Z) d:cQ (lY d Z)<=Z^(1024*d):=by
 let u:2^gS Z<=Z^2:=by
  rw[gS,pow_succ,mul_comm,sq]
  exact NM h (Nw _ (by omega))
 unfold cQ lY
 rw[←mul_assoc,mul_comm (512*d),pow_mul]
 exact(Np u _).t (by rw[←pow_mul,←mul_assoc];exact le_rfl)
abbrev WX(h:2<=d₀)(Z:Nat):=by
 let o:=ys h Z
 have O:gS (2*2^Z)<=2^lY d₀ Z:=by
  rw[←pow_succ',gS,nw (by decide:1<2)]
  have t:=NL (by decide:0<2) o
  rw[pow_succ] at t
  have:=log_lt_self Z
  omega
 have S:=Te (T:=2^Z) (by simp) (show 512<=gS (cQ (lY d₀ Z)) by rw[jo];omega) (by rw[QI];exact O)
 rwa[SH.t9,QI] at S
structure Chc(p d Z:Nat):Prop where
 s3:2*rI Z<=cQ (lY d Z)
 o4:∃(k:Nat)(b:Real),32<=k∧6<=p*b∧OW (lY d Z) (rI Z) k 1000000 b
lemma choose:∃p d,0<p∧2<=d∧∀Z,2000000<=Z->Chc p d Z:=by
 let a:Real:=1000000
 obtain⟨k,T⟩:=exists_nat_gt (max 32 (12*(a*RE a)))
 have t:32<=k:=by exact_mod_cast((le_max_left ..).t T.le:(32:Real)<=k)
 have hp:=e5 (by omega:0<k)
 have S:0<a:=by unfold a;norm_num
 let b:=(3*a/e9 k)⁻¹
 have c:0<b:=by unfold b;positivity
 obtain⟨p,h⟩:=exists_nat_gt (6/b)
 have s:0<p:=by exact_mod_cast(lt_trans (by positivity:0<6/b) h)
 obtain⟨j,J⟩:=exists_nat_gt (1/(b*b))
 have o:0<j:=by exact_mod_cast(lt_trans (by positivity:0<1/(b*b)) J)
 have K:=((RD.P2.c2 6).mul dY).mul dY
 obtain⟨d,L,l⟩:∃d:Nat,2<=d∧∀Z:Nat,2<=Z->j*gS ((λk=>6*rI k*rI k) Z)<=lY d Z:=by
  obtain⟨d,h⟩:=K
  refine⟨2+j*(d+1),by omega,?_⟩
  intro Z O
  have c:=(Sign.LN (h _ O)).t (Bw _ _)
  have o:1<=gS Z:=Nc _
  apply le_trans (Nm j (c.t (NA o _)))
  unfold lY
  rw[add_mul _ (j*_)]
  apply le_trans _ (ND _ _)
  exact le_of_eq (by ring)
 refine⟨p,d,s,L,?_⟩
 intro Z A
 have O:=l Z (by omega)
 have B:=A.t ((IG _).t (Kg _))
 have C:=by
  have D:=(Nt _ o).t O
  have E:2*rI Z<=6*rI Z*rI Z:=(Nl _ (by decide:2<=6)).t (Nr _ (by omega))
  exact(E.t (log_lt_self _).le).t (NL (by decide) (D.t (Nt _ (by decide:0<512))))
 refine⟨C,k,b,t,((div_lt_iff₀ c).1 h).le,by omega,S.le,(le_max_right ..).t T.le,c,?_,?_,Gx c (by omega) ((div_lt_iff₀ (by positivity)).1 J).le O⟩
 ·have D:(2000000:Real)<=rI Z:=by exact_mod_cast B
  linarith
 exact(mul_inv_cancel₀ (by positivity:3*a/e9 k≠0)).le
lemma yp{g}(G:RD.P2 g):∀ᶠ n in FT,g (Ty n)<=Sign.step n:=by
 filter_upwards[oY G 1,Sign.pT.e (FE 0)] with n h c
 rw[one_mul] at h
 let O:=DW (Sign.step n)
 let hl:0<gS (Sign.step n):=Nc _
 exact(log_lt_self _).le.trans ((NL (by simp) (nf (show gS _<gS _ by omega))).t (Nw _ c.ne'))
lemma Cps d:∀ᶠ n in FT,2*Am (cQ (lY d (Ty n)))<=oO n∧2^(cQ (lY d (Ty n))+1)<=oO n:=by
 filter_upwards[(by
  filter_upwards[Tt.e (Fg 2),yp (RD.P2.pow (1024*d) RD.P2.id)] with n c h
  exact(qw c d).t h:∀ᶠ n in FT,cQ _<=Sign.step n),Sign.Hw,Sign.pT.e (Sign.py 6)] with n c O o
 let hm:=O.rg
 let h:2<=Sign.step n:=by omega
 refine⟨(Nm 2 (Np c 5)).t ((ud h (by decide:5<6)).t (o.t (Rb _))),?_⟩
 let t:=ud h (by decide:1<4)
 rw[pow_one] at t
 exact NL (by decide) (by omega:cQ _+1<=Sign.step n^4)
lemma g7(H:0<C):∃B,∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->Gr P D n C B (Ty n) (oO n)∧Lb.SJ P n B:=by
 let⟨B,c⟩:=Lb.IZ H
 refine⟨B,?_⟩
 filter_upwards[c,Sign.Hw,Tt.e (Fg (1000000+B+C)),yp RD.P2.id] with n O w hm o
 intro P D p g
 let h:=O P D p g
 exact⟨⟨p,Ph.Yy p h,Sign.Qf p h,by omega,by omega,by omega,le_rfl,(Gi w).1,o.t ((Nf (n:=Sign.step n)).le.trans (Rb n))⟩,h⟩
def SX f A A' n Z d H:=DK f A A' n (2^Z) (Z^d) H
lemma sX:∃(d H:Nat),0<d∧0<H∧∀ᶠ n in FT,∀P D C B,Gr P D n C B (Ty n) (oO n)->Lb.SJ P n B->∀f X A A',AK.Pq f P X A A' n (Ty n) i1->SX f A A' n (Ty n) d H:=by
 let⟨p,d,T,hd,h⟩:∃p d,0<p∧2<=d/\∀ᶠ n in FT,Ry p (2*d) (i4 (Ty n)) (rI (Ty n)) (2^Ty n) (lY d (Ty n)) (cQ (lY d (Ty n))) (Ty n) (oO n):=by
  let⟨p,d,T,c,t⟩:=choose
  refine⟨p,d,T,c,?_⟩
  filter_upwards[Tt.e (Fg 2000000),Cps d,(show ∀ᶠ n in Filter.atTop,8*(2*d)*rI (Ty n)<=2^Ty n by
    obtain⟨b,h⟩:=(RD.P2.c2 (8*(2*d))).mul dY
    filter_upwards[Tt.e (Fg 2),Tt.e (Sign.py b)] with n o c
    exact(h _ o).t c)] with n S s O
  let Z:=Ty n
  let m:=lY d Z
  have j:2<=Z:=by omega
  have o:=t Z S
  let k:=WX c Z
  let L:=lt_of_lt_of_le (Nc _) (ys c Z)
  let l:Z<=rI Z:=(IG _).t (Kg _)
  let E:=(Nt _ (by omega:0<8*(2*d))).t O
  have h:cQ m>=1000:=le_trans (by omega:1000<=Z) (by exact(log_lt_self Z).le.trans (NL (by decide) (by have:=ys c Z;omega)))
  refine⟨⟨le_trans (by decide) (BK T),by omega,IG _,Kg _,E,O,rsr (by omega) le_rfl j le_rfl _,k.t ((NL (by decide)
    (NC _)).t s.2)⟩,T,⟨h,s.1,s.2,l,o.s3⟩,k,L,?_,o.o4⟩
  apply(gg (by omega:0<cQ m)).t
  exact_mod_cast(show gS (cQ m)<=1024*m by rw[jo];omega)
 refine⟨1024*d,PJ.bd (bC p) (2*d)*2,by omega,by unfold PJ.bd;omega,?_⟩
 filter_upwards[h] with n O
 intro P D C B F s f X A A' G
 let⟨K,E,c,o⟩:DK f A A' n (2^Ty n) (cQ (lY d (Ty n))) (PJ.bd (bC p) (2*d)*2):=by
  obtain⟨r,I,J,J',c⟩:=xL F G le_rfl
   (O.pln.top.t (Ts.t (u8.t O.pln.eZa)))
  let a:=F;let b:=O;let e:=c;by_contra c
  apply contradiction a s b
  apply w9 a e b.pln _ b.LVL
  intro i _ g
  by_contra j
  exact c ⟨tW (2^Ty n) i,Ts,(Tm (b.pln.pos a.T4) g).t (u8.t b.t9),j⟩
 exact⟨K,E,c.t (NL (by decide) (qw F.T4 d)),o⟩
end
end
end
end NY.Brk
end
section
open Finset Filter Real
open scoped Classical ComplexConjugate
namespace NY.RK
open NY.Wv NY.Sw NY.Sw.oo NY.SH NY.PJ
open NY.Ph (cH)
open NY.DG (U uJ uh UN)
variable{n T:Nat->Nat}{H d k K N J B C:Nat} {w:SC Nat}{P X A Z:Nat->Finset Complex}{D:Nat->Finset Real}{f g:Nat->cH Complex}
structure R1(n T:Nat->Nat):Prop where
 top:fL n U FT
 L6:∀k:Nat,∀ᶠ i in U,Ty (n i)^k<=T i
 h0:∀k:Nat,∀ᶠ i in U,T i^k<=oO (n i)
lemma R1.bF(h:R1 n T):fL T U FT:=by
 apply tendsto_atTop_mono' _ _ (Tt.cp h.top)
 change ∀ᶠ i in U,Ty (n i)<=T i
 simpa[pow_one] using h.L6 1
lemma uw d k:∀ᶠ n in FT,∀t:Nat,t<=2^(Ty n^d)->t^k<=oO n:=by
 filter_upwards[Brk.yp ((RD.P2.pow d RD.P2.id).mul (RD.P2.c2 k))] with i H
 intro t h
 apply(Np h k).t
 rw[←pow_mul]
 exact(NL (by decide:0<2) H).t (Rb i)
def sV(e:R1 n T)(h:0<H):SC Nat where
 U:=Ultrafilter.of FT
 b4 i:={i}
 M1 i j:=by simp[eq_comm]
 n:=n
 L i:=H*log (T i)
 cn:=by simp_all
 cl:=by simp_all
 np:=e.top.e (FE 0)
 lp:=(RT.cp (tendsto_natCast_atTop_atTop.cp e.bF)).const_mul_atTop (by exact_mod_cast h)
lemma ANY{α}(e:R1 n T)(h:0<H)(x:Nat->α):(sV e h).Dy x:=by
 apply DO
 intro i j a
 exact congrArg x (singleton_inj.1 a)
def V3(f:cH Complex)(P:Finset Complex):Pu:=⟨P,f0 f,s4 f,f.L4⟩
lemma oC{f:cH Complex}{P:Finset Complex}(h:F1 f P):(V3 f P).oC:=λ_ x _ y=>(h.ok _ x _ y).s
lemma s5(e:R1 n T)(h:0<H)(k:Nat){b:Real}(a:b*H=k):∀ᶠ i in U,(sV e h).R b i=(T i:Real)^k:=by
 filter_upwards[e.bF.e (FE 0)] with i p
 rw[SC.RF,show(sV e h).L i=H*log (T i) from rfl,←mul_assoc,a,RN,Rp (by exact_mod_cast p:(0:Real)<T i)]
lemma t4(e:R1 n T)(h:0<H):∀ᶠ i in U,∀m:Nat,(sV e h).aJ 1 (-(1/H)) i<=m↔n i<=T i*m:=by
 let j:=by exact h
 filter_upwards[(sV e h).np,e.bF.e (FE 0),s5 e h 1 (b:=1/H) (by field_simp;simp)] with i c t s
 intro m
 rw[show(sV e h).aJ 1 (-(1/H)) i=n i*(sV e h).R (-(1/H)) i by
  simpa[show(sV e h).n=n from rfl] using Kt (a:=-(1/H)) c 1,Rk,s,pow_one,←div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast t:(0:Real)<T i),mul_comm]
 exact_mod_cast Iff.rfl
lemma main(W:w.JF)(m:∀ᶠ i in w.F,w.n i<=Ty (w.n i)*#(A i)):w.WM A:=by
 intro r c
 filter_upwards[W.Ty (-r) (by linarith),m,w.np] with i H h b
 change ‖(Ty (w.n i):Real)‖<=w.R (-r) i at H
 rw[Rn (by simp),Rk] at H
 rw[show w.aJ 1 r i=w.n i*w.R r i by simpa using Kt (a:=r) b 1]
 rw[←le_div_iff₀ (w.rP ..),div_eq_inv_mul]
 exact(by exact_mod_cast h:(w.n i:Real)<=Ty (w.n i)*(A i).card).t (mul_le_mul_of_nonneg_right H (by simp))
abbrev p8(P:Nat->Finset Complex)(f:Nat->cH Complex):=λi=>V3 (f i) (P i)
def r6(T H:Nat):=1/(T:Real)^H
structure Cnf(n T:Nat)(H C B:Nat)(P:Finset Complex)(D:Finset Real)(X A Z:Finset Complex) (f:cH Complex):Prop where
 hp:Gr P D n C B (Ty n) (oO n)
 hs:Lb.SJ P n B
 hf:AK.Pq f P X A Z n (Ty n) i1
 hc:¬SV f A Z n T (r6 T H)
lemma bnd{x p:Complex}(h:‖x-p‖<=i1)(hp:‖p‖<=1):‖x‖<=4:=by
 let e:i1<=1:=by unfold i1;norm_num
 linarith[norm_le_norm_sub_add x p]
lemma jZ(e:R1 n T)(h:0<H) (c:∀ᶠ i in U,Cnf (n i) (T i) H C B (P i) (D i) (X i) (A i) (Z i) (f i)):(sV e h).DT (p8 P f) A Z:=by
 have t:=(let d:=c.m λ_ g=>g.hp.oO;show(sV e h).JF by
  have m:(0:Real)<H:=by exact_mod_cast h
  constructor
  ·intro a
   obtain⟨k,b⟩:=exists_nat_gt (a*H)
   have p:=(lt_div_iff₀ m).2 b
   filter_upwards[(sV e h).YR p,s5 e h k (div_mul_cancel₀ _ m.ne'),e.h0 k,d] with i S l c q
   rw[l] at S
   exact S.le.trans (by exact_mod_cast c.t q)
  intro r d
  obtain⟨k,b⟩:=exists_nat_gt (1/(r*H))
  have j:(0:Real)<k:=(by positivity:(0:Real)<1/(r*H)).t b
  have c:1<k*(r*(H:Real)):=(div_lt_iff₀ (by positivity)).1 b
  filter_upwards[e.L6 k,e.bF.e (Fg 1),(Tt.cp e.top).e (FE 0)] with i S l z
  change ‖(Ty (n i):Real)‖<=(sV e h).R r i
  have s:(0:Real)<Ty (n i):=by exact_mod_cast(show 0<Ty (n i) from z)
  rw[Rn s.le,SC.RF,←log_le_iff_le_exp s]
  have L:=Rg (pow_pos s k) (by exact_mod_cast S:(Ty (n i):Real)^k<=T i)
  rw[rp] at L
  change log _<=r*(H*log ↑(T i))
  apply le_of_mul_le_mul_left _ j
  rw[←mul_assoc,←mul_assoc,mul_assoc (k:Real) r]
  exact L.t (le_mul_of_one_le_left (RG (by exact_mod_cast l)) c.le))
 refine⟨⟨t,ANY e h P,C,B,D,ANY e h D,c.m λ_ g=>⟨g.hp.uP,g.hs⟩⟩,c.m λ_ g=>oC g.hf.f8,main t (c.m λ_ g=>g.hf.m0),main t (c.m λ_ g=>g.hf.zm),?_,?_,?_⟩
 ·filter_upwards[c] with i S
  exact(uS S.hf.ll S.hf.right).t S.hf.sub
 ·filter_upwards[c] with i S
  intro x j
  rcases fU.1 j with j|j
  ·obtain⟨a,b⟩:=S.hf.zero x j
   exact⟨bnd a (by simp),bnd b (by simp)⟩
  obtain⟨a,b⟩:=S.hf.o2 x j
  exact⟨bnd a (by simp),bnd b (by simp)⟩
 filter_upwards[c] with i S
 intro x j y Y
 obtain⟨a,b⟩:=(Ue S.hf).op.c3 x j y Y
 have l:(1:Real)/4<=1/2:=by norm_num
 exact⟨l.t a.L6,l.t b.L6⟩
lemma clear(e:R1 n T)(h:0<H) (c:∀ᶠ i in U,Cnf (n i) (T i) H C B (P i) (D i) (X i) (A i) (Z i) (f i)):(sV e h).QC (p8 P f) A (1/H):=by
 filter_upwards[c,s5 e h H (b:=1) (by simp),t4 e h] with i p s t
 intro V v a
 rw[Rk,s] at a
 exact lt_of_not_ge λj=>p.hc (Or.inl ⟨V,v,(t #V).1 j,by rw[r6,one_div];exact a⟩)
def N7(f g:cH Complex)(S:Finset Complex) r:=∀x∈S,‖f0 g x-f0 f x‖<=r∧‖s4 g x-s4 f x‖<=r
def Gs f g S n T:=∃V⊆S,n<=T*#V∧∃a b:Complex,a≠0∧∀x∈V,f0 g x=a*f0 f x+b
lemma PRV(e:R1 n T)(h:0<H):∀ᶠ i in U,10^12*r6 (T i-1) H<=(sV e h).R (-(1/3)) i:=by
 filter_upwards[e.bF.e (Fg 2),s5 e h H (b:=1) (by simp),(sV e h).S5 0 (show(-1:Real)< -(1/3) by norm_num) _] with i hi s a
 change _*(sV e h).R (-1) i<(sV e h).R _ i at a
 rw[Rk,s,mul_assoc] at a
 exact(mul_le_mul_of_nonneg_left (let c:=T i;by
  have hp:(0:Real)<↑(c-1:Nat):=by exact_mod_cast(show 0<c-1 by omega)
  have e:(c:Real)<=2*↑(c-1:Nat):=by exact_mod_cast(show c<=2*(c-1) by omega)
  have l:=pow_le_pow_left₀ (by simp) e H
  rw[mul_pow] at l
  rw[r6,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact l) (by simp)).t a.le
lemma P9 t:lq t=t^(8100*8100):=by unfold lq lQ;rw[pow_mul]
lemma prv(e:R1 n T)(h:0<H)(l:2*(8100*8100)<H):∀ᶠ i in U,∀m:Nat,n i<=lq (T i)*m->(sV e h).aJ 1 (-(1/2)) i<=m:=by
 have p:(0:Real)<H:=by exact_mod_cast h
 let k:=8100*8100
 have c:(k:Real)/H<1/2:=by
  have b:2*(k:Real)<H:=by exact_mod_cast l
  rw[div_lt_iff₀ p]
  calc _=(1/2:Real)*(2*k):=by ring
   _<_:=mul_lt_mul_of_pos_left b (by simp)
 filter_upwards[s5 e h k (div_mul_cancel₀ _ p.ne'),(sV e h).YR c,(sV e h).np] with i s P j
 intro m M
 rw[s] at P
 rw[P9] at M
 have b:(n i:Real)<=(T i:Real)^(8100*8100)*m:=by exact_mod_cast M
 rw[show(sV e h).aJ 1 (-(1/2)) i=n i*(sV e h).R (-(1/2)) i by
  simpa[show(sV e h).n=n from rfl] using Kt (a:=-(1/2)) j 1,Rk,←div_eq_mul_inv,div_le_iff₀ ((sV e h).rP _ _),mul_comm]
 exact b.t (mul_le_mul_of_nonneg_right P.le (by simp))
def HL n T H C B:=∀P D X A a f g,Cnf n T H C B P D X A a f->(¬SV f A a n T (r6 (T-1) H))∧(F1 g P->N7 f g (A∪a) (r6 T (8*H))->Gs f g (A∪a) n T)
lemma u1 d C B (l:2*(8100*8100)<H):∃k:Nat,∀n≥k,∀T:Nat,Ty n^k<=T->T<=2^(Ty n^d)->HL n T H C B:=by
 apply let q:Nat->Nat->Prop:=(λn T=>HL n T H C B);λ(t7:∀n T,R1 n T->∀ᶠ i in U,q (n i) (T i))=>by
  by_contra! h
  choose n l T m hu b using h
  have a:fL n U FT:=(ta l ti).mono_left uJ
  have r:R1 n T:=by
   refine⟨a,λj=>?_,λj=>?_⟩
   ·filter_upwards[uJ (Fg j),(Tt.cp a).e
     (FE 0)] with i J c
    exact(NL c J).t (m i)
   filter_upwards[a.e (uw d j)] with i J
   exact J _ (hu i)
  obtain⟨i,J⟩:=(t7 n T r).exists
  exact b i J
 intro n T e
 let h:0<H:=by omega
 have:Nonempty (cH Complex):=⟨AK.Kc (Rr _)⟩
 unfold HL
 apply DG.Ua;intro P
 apply DG.Ua;intro D
 apply DG.Ua;intro X
 apply DG.Ua;intro A
 apply DG.Ua;intro K
 apply DG.Ua;intro f
 apply DG.Ua;intro g
 by_contra t
 let hu:=UN.1 t
 push Not at hu
 let L:=hu.m λ_ hu=>hu.1
 have E:∀ᶠ i in U,¬SV (f i) (A i) (K i) (n i) (T i) (r6 (T i-1) H):=by
  let s:=l;let u:=L
  have l:(0:Real)<1/H:=by positivity
  have m:=(jZ e h u).pack (clear e h u) l (neg_lt_zero.2 l)
  filter_upwards[m,u,e.L6 1,e.h0 (8100*8100),t4 e h,PRV e h,prv e h s] with i J a z F o G L
  obtain⟨S,hu,M,q⟩:=J
  rw[pow_one] at z
  rw[←P9] at F
  have p:=a.hp.T4.t z
  have r:0<r6 (T i-1) H:=by
   have a:0<T i-1:=by omega
   unfold r6;positivity
  intro b
  obtain⟨V,I,j,y⟩:=Gy a.hp ((Ue a.hf).r5 z) z F hu ((o _).1 M) r b
  exact(q V I (y.mono G)).ng (L _ j)
 have Q:=(hu.and E).m λ_ a=>a.1.2 a.2
 let b:∀ᶠ i in U,Gs (f i) (g i) (A i∪K i) (n i) (T i):=by
  have u:=jZ e h L
  have r:(sV e h).Cmp (p8 P f) (p8 P g) (λi=>A i∪K i):=by
   refine⟨u.g0.and ((Q.m λ_ h=>h.1).m λ_ g=>oC g),u.sub,?_,?_⟩
   ·intro a p
    filter_upwards[u.bound,(sV e h).VR p 4] with i J j
    exact λ_ x=>⟨(J _ x).1.t j.le,(J _ x).2.t j.le⟩
   filter_upwards[(Q.m λ_ h=>h.2.1),s5 e h (8*H) (b:=8) (by push_cast;rfl)] with i J j
   rw[Rk,j,←one_div]
   exact λ_ x=>max_le_iff.2 (J _ x)
  have o:(0:Real)<1/H:=by positivity
  filter_upwards[u.exact (clear e h L) o (neg_lt_zero.2 o) r,t4 e h] with i J q
  obtain⟨V,I,M,hu⟩:=J
  exact⟨V,I,(q _).1 M,hu⟩
 let⟨i,J,a⟩:=(b.and Q).exists
 exact a.2.2 J
lemma Dsc{T}{S:Nat->Prop}(i:T<=K)(c:S K) (s:∀t,T<t->t<=K->S t->S (t-1)):S T:=by
 let h:∃t,T<=t∧t<=K∧S t:=⟨K,i,le_rfl,c⟩
 let⟨a,b,C⟩:=tf h
 rcases a.eq_or_lt with e|e
 ·exact e.s ▸ C
 let j:=af h (m:=tN h-1) ⟨by omega,by omega,s _ e b C⟩
 omega
def GR P n k J:=∀(f:cH Complex) X A Z,AK.Pq f P X A Z n (Ty n) i1->(¬SV f A Z n (Ty n^k) (r6 (Ty n) J))∧∀g,F1 g P->N7 f g (A∪Z) (r6 (Ty n) (8*J))->Gs f g (A∪Z) n (Ty n^k)
lemma OQ(Y:0<C):∃k J:Nat,0<k∧0<J∧∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->GR P n k J:=by
 obtain⟨B,v⟩:=Brk.g7 Y
 obtain⟨d,H,o,V,G⟩:=Brk.sX
 let L:=H+2*(8100*8100)+1
 have M:2*(8100*8100)<L:=by unfold L;omega
 obtain⟨m,O⟩:=u1 d C B M
 let k:=m+1
 refine⟨k,k*L,by unfold k;omega,by unfold k;positivity,?_⟩
 filter_upwards[v,G,Fg m,Tt.e (Sign.py k)] with n y z S T
 intro P D E F f X A I Q
 obtain⟨h,u⟩:=y P D E F
 obtain⟨K,b,c,i⟩:=z P D C B h u f X A I Q
 have W:=T.t b
 have x:1<=K:=by have:=h.T4;have:=Nf (n:=Ty n);omega
 have w:∀t:Nat,Ty n^k<=t->t<=K->HL n t L C B:=λt q s=>O n S t ((p4 (by have:=h.T4;omega) (NC m)).t q) (s.t c)
 have l:¬SV f A I n K (r6 K L):=by
  intro q
  exact i (SV.i6 q le_rfl (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by exact_mod_cast x) (by unfold L;omega))))
 have o:Cnf n (Ty n^k) L C B P D X A I f:=by
  refine⟨h,u,Q,Dsc (S:=λt=>¬SV f A I n t (r6 t L)) W l ?_⟩
  intro t a b Y e
  exact(w t a.le b P D X A I f f ⟨h,u,Q,Y⟩).1 (SV.i6 e (by omega) le_rfl)
 have r (j:Nat):r6 (Ty n^k) j=r6 (Ty n) (k*j):=by
  simp only[r6,tw,pow_mul]
 constructor
 ·rw[←r]
  exact o.hc
 intro g p a
 rw[show 8*(k*L)=k*(8*L) by ring,←r] at a
 exact(w _ le_rfl W P D X A I f g o).2 p a
end NY.RK
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.KC
open NY.RD (Pt Q det lK Sg)
open NY.Ph NY.Sw NY.Sw.oo NY.SH NY.PJ
open NY.RK (r6 GR)
variable{P X Y U V A A':Finset Complex}{n C B T K L H M N Z W:Nat}{D:Finset Real} {i j:P1}{I J:Finset P1}{x y z w a b c e:Complex}{r s t:Real}{g l:Complex->Complex} {f:cH Complex}
structure JL(P:Finset Complex)(n T K:Nat):Prop where
 pos:0<n
 YM:T<=K
 S4:∀{g l:Complex->Complex}{X Y:Finset Complex}{r:Real},0<r-> X⊆P->Y⊆P->n<=T*#X->n<=T*#Y->Amb X Y g l r-> ∃U⊆X,n<=K*#U∧∀x∈U,∀y∈U,‖g x-g y‖<=2*r
lemma Lq(c:0<C) T:∃K:Nat,∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->JL P n T K:=by
 let⟨K,_,Q⟩:=PU.uH c (2*(T^2*2))
 refine⟨K+T,?_⟩
 filter_upwards[Q,FE (2*(T^2*2))] with n S w
 intro P D H W
 let h:0<n:=by omega
 refine⟨h,by omega,?_⟩
 intro g l X Y r t p u G O f
 let q (i:P1):=g i.1+l i.2
 let⟨J,m,c,F,k⟩:=PJ.o8 (J:=X×ˢ Y) q (λ_ hi _ d=>f _ (Fp.1 hi).1 _ (Fp.1 hi).2 _ (Fp.1 d).1 _ (Fp.1 d).2)
 rw[FC] at c
 let U:n^2<=T^2*2*#J:=calc _<=(T*#X)*(T*#Y):=by rw[sq];exact NM G O
  _=T^2*(#X*#Y):=by ring
  _<=T^2*(2*#J):=Nm _ c
  _=_:=by ring
 let⟨s,M⟩:=A6 H.basic.s3 (m.t (fp p u)) U w.le le_rfl
 let⟨V,v,j,z⟩:=S _ _ H W g l F r t _ s M (λi hi=>k i (mem_sdiff.1 hi).1)
 let o:=(v.t fS).t m
 let⟨y,_,U⟩:=pk H.basic.s3 h (o.t (fp p u)) j
 refine⟨_,λ_ hi=>(Fp.1 (o (Fm.1 hi).2)).1,U.t (Nl _ (NR ..)),?_⟩
 exact λ_ hi _ d=>(z _ (Fm.1 hi).2 _ (Fm.1 d).2).1
lemma JL.Ao(h:JL P n T K)(h':JL P n K L)(hf:F1 f P)
  (hx:X⊆P)(hy:Y⊆P)(hd:n<=T*#X)(he:n<=T*#Y)
  (S:Ap f X Y)(hr:0<r)(ht:S0 f Y r):∃U⊆X,n<=L*#U∧S0 f U (1000000*r):=by
 obtain⟨z,d⟩:=DN h.pos he
 let g (x:Complex):=du f x z*dv f x z
 have J:Amb X Y g (λ_=>0) (8*r):=by
  intro x o y k u p v m B
  left
  rw[add_zero,add_zero]
  have q:=S.d2 o k d (ht _ k _ d)
  rw[e6 hf (hx o) (hy k) (hx p) (hy m) B] at q
  have C:=(norm_sub_le ..).t (add_le_add q (S.d2 p m d (ht _ m _ d)))
  rw[sub_sub_sub_cancel_right] at C
  exact C.t (by linarith)
 obtain⟨U,O,C,c⟩:=h.S4
  (by positivity) hx hy hd he J
 obtain⟨w,G⟩:=DN h.pos C
 have D:PJ.B1 (g w):=(S.c3 _ (O G) _ d).1.mul (S.c3 _ (O G) _ d).2
 obtain⟨V,E,F,H⟩:=(let a:=U;let b:=g w;let e:=2*(8*r);let i:=O.t hx;let j:=C;let l:0<e:=(by positivity:0<2*(8*r));let s:=S.sub O (Subset.refl _);let t:=d;let A:∀x∈a,‖du f x z*dv f x z-b‖<=e:=(λx ha=>c _ ha _ G);show ∃U⊆a,n<=L*#U∧S0 f U (30000*e) by
  obtain⟨o,d⟩:=DN h'.pos j
  let g (x:Complex):=mG (du f x z/du f o z)
  have he {x y:Complex}(ha:x∈a)(S:y∈a):roo b (f.L4 (s0 (x,y))) (cx (g x-g y)) e:=by
   rw[show cx (g x-g y)=du f x z/du f y z from
    jk (s.rh ha d t) (s.rh S d t) (s.c3 _ d _ t).1]
   apply root (s.c3 _ S _ t).1 _ (A _ ha) (A _ S)
   ·rw[hf.Sq (i ha) (i S)]
    unfold du dv
    rw[sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
   change ‖f0 f x-f0 f z-(f0 f y-f0 f z)‖<=_
   rw[sub_sub_sub_cancel_right];exact(s.ll _ ha _ S).1
  have I {x y:Complex}(ha:x∈a)(S:y∈a):‖g x-g y‖<=1/10:=by
   refine(norm_sub_le ..).t ?_
   exact(add_le_add (s.rh ha d t).gA (s.rh S d t).gA).t (by norm_num)
  have J:Amb a a g (λy=>-g y) (800*e):=by
   intro x m y p v u w G B
   have M:=he m p
   rw[B] at M
   simp only[←sub_eq_add_neg]
   exact xW l.le D M (he u G) (I m p) (I u G)
  obtain⟨U,C,H,c⟩:=h'.S4 (by positivity) i i j j J
  refine⟨U,C,H,?_⟩
  intro x m y p
  have Q:=C m
  have q:=C p
  have W:‖du f x z-du f y z‖<=6400*e:=(kk (s.rh Q d t) (s.rh q d t) (s.c3 _ q _ t).1
    (s.c3 _ d _ t).1).t
    ((mul_le_mul_of_nonneg_left (c _ m _ p) (by norm_num:(0:Real)<=4)).t (le_of_eq (by ring)))
  have F:=rdv (s.c3 _ Q _ t).1 (s.c3 _ q _ t).2 (A _ Q) (A _ q) W
  rw[show du f x z-du f y z=du f x y from sub_sub_sub_cancel_right ..] at W
  rw[show dv f x z-dv f y z=dv f x y from sub_sub_sub_cancel_right ..] at F
  exact⟨by linarith,F⟩)
 exact⟨V,E.t O,F,H.mono (by linarith)⟩
lemma JL.D6(h:JL P n T K)(S:JL P n K L)(Q:F1 f P) (q:X⊆P)(O:Y⊆P)(hd:n<=T*#X)(he:n<=T*#Y) (ho:Ap f X Y)(hr:0<r)(ha:PJ.B1 a)(ht:Fit f X Y a r):PA f X n L (520*r^2):=by
 rcases le_or_gt r (1/2) with p|p
 ·let g (x:Complex):=s4 f x+a*f0 f x
  have heq (x y:Complex):g x+-g y=dv f x y+a*du f x y:=by unfold g du dv;ring
  have t:Amb X Y g (λy=>-g y) (4*r^2):=by
   intro x d y k z m w o s
   rw[heq,heq]
   exact QV p (ho.c3 x d y k).2 (ht _ d _ k) (ht _ m _ o) (e6 Q (q d) (O k) (q m) (O o) s)
  obtain⟨U,J,A,v⟩:=h.S4 (by positivity) q O hd he t
  have G:STR f U (-a) (2*(4*r^2)):=by
   intro x B y C
   rw[neg_mul,sub_neg_eq_add,←heq,←sub_eq_add_neg]
   exact v _ B _ C
  let b:=U;let c:=2*(4*r^2);let e:=J.t q;let i:=A;let j:0<c:=(by positivity);let u:B1 (-a):=(by rwa[PJ.B1,norm_neg]);let l:=G;obtain⟨V,D,E,F⟩:∃U⊆b,n<=L*#U∧S0 f U (65*c):=by
   have t:Amb b b (f0 f) (λy=>-f0 f y) (2*(4*c)):=by
    intro x d y k z m w o G
    simp only[←sub_eq_add_neg]
    exact UE j.le u (l _ d _ k) (l _ m _ o) (e6 Q (e d) (e k) (e m) (e o) G)
   obtain⟨U,A,F,t⟩:=S.S4 (by positivity) e e i i t
   refine⟨U,A,F,?_⟩
   intro x d y k
   have O:‖du f x y‖<=2*(2*(4*c)):=t _ d _ k
   refine⟨by linarith,?_⟩
   calc _=‖dv f x y-(-a)*du f x y+(-a)*du f x y‖:=by rw[sub_add_cancel]
    _<=_:=norm_add_le ..
    _<=c+4*(2*(2*(4*c))):=by
     rw[norm_mul]
     exact add_le_add (l _ (A d) _ (A k)) (mul_le_mul u.2 O (norm_nonneg _) (by norm_num))
    _=_:=by ring
  exact⟨V,D.t J,E,F.mono (by linarith)⟩
 exact⟨X,Subset.refl _,hd.t (Nl _ (h.YM.t S.YM)),ho.ll.mono (by nlinarith)⟩
def IMP P n T K m c:=∀(f:cH Complex),F1 f P->∀X⊆P,∀Y⊆P,n<=T*#X->n<=T*#Y-> Ap f X Y->∀r:Real,0<r->S0 f X r->PA f X n K (c*r^(2^m))
lemma Amp(hc:0<C) T m:∃(K:Nat)(c:Real),T<=K∧0<c∧∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->IMP P n T K m c:=by
 induction m with
 |zero=>
  refine⟨T,1,le_rfl,one_pos,Eventually.of_forall ?_⟩
  intro n P D J A f B X E Y F p q O r H G
  exact⟨X,Subset.rfl,p,by simpa using G⟩
 |succ m ih=>
  let⟨K,c,I,Q,u⟩:=ih
  let⟨W,h⟩:=Lq hc K
  let⟨L,d⟩:=Lq hc W
  let⟨M,k⟩:=Lq hc L
  let⟨N,o⟩:=Lq hc M
  refine⟨N+T,10^18*c^2,by omega,by positivity,?_⟩
  filter_upwards[u,h,d,k,o] with n u h d k o
  intro P D J A f B X E Y F p q O r H G
  let⟨V,v,w,Z⟩:=u _ _ J A _ B _ E _ F p q O _ H G
  let⟨U,z,hu,S⟩:=(let a:=c*r^2^m;let b:=h _ _ J A;let e:=d _ _ J A;let g:=k _ _ J A;let i:=o _ _ J A;let j:=v.t E;let l:=w;let s:=O.sub v (Subset.refl _);let t:0<a:=(by positivity);show PA f V n N (10^18*a^2) by
   obtain⟨V,v,w,p⟩:=b.Ao e B F j (q.t (Nl _ I)) l s.f1 t Z
   obtain⟨x,d⟩:=DN b.pos l
   obtain⟨y,k⟩:=DN b.pos w
   have o:=s.sub (Subset.refl _) v
   have Q:=Z.mono (show a<=1000000*a by linarith)
   have hl:=g.D6 i B j (v.t F) (l.t (Nl _ (b.YM.t e.YM))) w o (by positivity) (o.Slp d k) (o.jG d k Q p)
   exact hl.i6 le_rfl (by nlinarith[sq_nonneg a]))
  rw[pow_succ 2 m,pow_mul,mul_assoc]
  exact⟨U,z.t v,hu.t (Nl _ (NR ..)),by rwa[mul_pow] at S⟩
section
open NY.AK
def Aln P n T M:=∀(f:cH Complex),F1 f P->∀J⊆P.offDiag,n^2<=T*#J-> ∃U⊆J,n^2<=M*#U∧∃s t,∀i∈U,Xs f s t i
lemma aG(hC:0<C)(ht:4<=T):∃M:Nat,4<=M∧∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->Aln P n T M:=by
 let⟨K,l,h⟩:=PU.uH hC (T^9)
 let L:=K+4
 have Q:4<=L:=by unfold L;omega
 obtain⟨B,hb,o⟩:=PU.uH hC ((L^3)^6)
 refine⟨Qe (L^3) B+4,by omega,?_⟩
 filter_upwards[h,o,FE 0] with n h o q
 intro P D X Y f Z J p hd
 obtain⟨I,hi,hu,c,hc⟩:=(let w:=h _ _ X Y;let z:=X.basic.s3;let A:=q;let E:=p;let F:=hd;let H:=ht;show ∃U⊆J,n^2<=K*#U∧∃c:Real,∀i∈U,|t5 f (s0 i)-c|<=10 by
  obtain⟨I,hi,hu,a,b,G⟩:=Qs (u:=f0 f) Z.fst z A E F H
  obtain⟨L,o,r,c,d,hc⟩:=Qs (u:=s4 f) Z.snd z A (hi.t E) hu
   (H.t (gw (by decide)))
  have e (i)(g:i∈L):|(a+c) i.1+(b+d) i.2-t5 f (s0 i)|<=2:=by
   rw[←sum Z (E (hi (o g))),Pi.add_apply,Pi.add_apply]
   apply abs_le.2
   constructor<;>linarith[abs_le.1 (G _ (o g)),abs_le.1 (hc _ g)]
  rw[←pow_mul] at r
  obtain⟨U,q,Y,S⟩:=HV w (by norm_num:(0:Real)<2)
   (o.t (hi.t E)) r e
  obtain⟨j,E⟩:=fC.1 (Ns (lt_of_lt_of_le (pow_pos A _) Y))
  refine⟨U,q.t (o.t hi),Y,(a+c) j.1+(b+d) j.2,?_⟩
  intro i hi
  obtain⟨k,m⟩:=S i hi j E
  apply abs_le.2
  constructor<;>linarith[abs_le.1 k,abs_le.1 m,abs_le.1 (e i (q hi))])
 obtain⟨V,hv,hV,a,O|O⟩:=anc (u:=f0 f) Z.fst X.basic.s3 q (hi.t p)
  (hu.t (Nl _ (NR ..))) Q
 ·let⟨U,G,he,v⟩:=Ui (o _ _ X Y) X.basic.s3 q Z
   (Q.t (gw (by decide))) (hv.t (hi.t p)) hV (λ_ hx=>hc _ (hv hx)) O
  exact⟨U,G.t (hv.t hi),he.t (Nl _ (NR ..)),v⟩
 let W:=V.image Pr
 have hw:W⊆P.offDiag:=by
  intro i d
  obtain⟨j,m,rfl⟩:=Fi.1 d
  obtain⟨hx,hy,hxy⟩:=Fo.1 (p (hi (hv m)))
  exact Fo.2 ⟨hy,hx,hxy.s⟩
 have hm:n^2<=L^3*#W:=by rwa[FI _ PI]
 have hu' (i)(d:i∈W):|t5 f (s0 i)-c|<=10:=by
  obtain⟨⟨x,y⟩,m,rfl⟩:=Fi.1 d
  change |t5 f (s0 (y,x))-c|<=10
  rw[sy];exact hc _ (hv m)
 have S (i)(d:i∈W):|Am (f0 f) i-a i.1|<=1:=by
  obtain⟨⟨x,y⟩,m,rfl⟩:=Fi.1 d
  change |Am (f0 f) (y,x)-a y|<=1
  rw[AK.zR];exact O _ m
 obtain⟨U,G,he,s,t,v⟩:=Ui (o _ _ X Y) X.basic.s3 q Z
  (Q.t (gw (by decide))) hw hm hu' S
 refine⟨U.image Pr,?_,by rw[FI _ PI];exact he.t (Nl _ (NR ..)),s,t,?_⟩
 ·intro i d
  obtain⟨j,m,rfl⟩:=Fi.1 d
  obtain⟨k,l,rfl⟩:=Fi.1 (G m)
  exact hi (hv l)
 intro i d
 obtain⟨⟨x,y⟩,m,rfl⟩:=Fi.1 d
 change Xs f s t (y,x)
 rw[Xs,AK.zR,AK.zR (s4 f)]
 exact v _ m
end
section
structure KP(f:cH Complex)(P:Finset Complex)(J:Finset P1)(n T:Nat) (R:B2 Complex)(V:Finset P1):Prop where
 sub:V⊆J
 pos:V.Nonempty
 Gf:AK.Pq (Rc f R) P P (V.image Pf) (V.image Ps) n T i1
def Ed P n T M:=∀(f:cH Complex),F1 f P->∀J⊆P.offDiag,n^2<=T*#J-> ∃R V,KP f P J n M R V
set_option maxRecDepth 100000 in
lemma e4(v:0<C)(T:Nat):∃M:Nat,∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->Ed P n T M:=by
 let⟨K,hk,u⟩:=aG v (T:=T+4) (by omega)
 let d:=i1/2
 let j:0<d:=by unfold d i1;positivity
 refine⟨K^4*#(AK.XK d),?_⟩
 filter_upwards[u,FE 0] with n u G
 intro P D h L f A J k q
 let⟨I,p,v,s,t,S⟩:=u _ _ h L f A J k (q.t (Nl _ (NR ..)))
 let⟨z,V,B,E,hl⟩:=AK.Cls h.basic.s3 G (by omega:2<=K) A j (p.t k) v S
 let⟨i,F⟩:=fC.1 (Ns (lt_of_lt_of_le (pow_pos G _) E))
 let⟨R,m,o⟩:=AK.psd A (k (p (B F))) (S _ (B F)) j z
 let a:=K^4*#(AK.XK d);let b:=h.basic.s3;let c:=(B.t p).t k;obtain⟨H,Q,v,q⟩:V.image Pf⊆P∧V.image Ps⊆P∧n<=a*#(V.image Pf)∧n<=a*#(V.image Ps):=by
  let e:=ft.2 (λ_ F=>(Fo.1 (c F)).1)
  let g:=ft.2 (λ_ F=>(Fo.1 (c F)).2.1)
  let l:V⊆(V.image Pf)×ˢ (V.image Ps):=λ_ F=>Fp.2 ⟨FM _ F,FM _ F⟩
  have v:=E.t (Nm _ (Fc l))
  rw[FC] at v
  refine⟨e,g,NO ?_ G,NO ?_ G⟩
  ·rw[←sq,mul_assoc]
   exact v.t (Nm _ (Nm _ ((Fc g).t b.le)))
  rw[←sq,mul_assoc,mul_comm _ n]
  exact v.t (Nm _ (Nl _ ((Fc e).t b.le)))
 rw[show 2*d=i1 by unfold d;ring] at m o
 refine⟨R,V,B.t p,⟨i,F⟩,A.re R,Subset.rfl,H,Q,v,q,?_,?_⟩
 ·grind
 grind
variable{R:B2 Complex}{E:Finset P1}
lemma KP.s3(h:KP f P J n T R E)(H:i∈E):(‖R.u.a‖<=2*‖du f i.1 i.2‖∧‖du f i.1 i.2‖<=2*‖R.u.a‖)∧(‖R.v.a‖<=2*‖dv f i.1 i.2‖∧‖dv f i.1 i.2‖<=2*‖R.v.a‖):=by
 let⟨u,v⟩:=(Ue h.Gf).op.c3 i.1 (FM _ H) i.2 (FM _ H)
 rw[reu] at u
 rw[Rev] at v
 let d (x y:Complex)(m:JM (x/y))(k:y≠0):‖y‖<=2*‖x‖∧‖x‖<=2*‖y‖:=by
  let⟨o,d⟩:=m
  rw[norm_div,le_div_iff₀ (norm_pos_iff.2 k)] at o
  rw[norm_div,div_le_iff₀ (norm_pos_iff.2 k)] at d
  exact⟨by linarith,d⟩
 exact⟨d _ _ u R.u.ne,d _ _ v R.v.ne⟩
end
def QR(f:cH Complex)(J:Finset P1) r:=∀i∈J,∀j∈J,‖du f i.1 j.1‖<=r*‖du f i.1 i.2‖∧‖dv f i.1 j.1‖<=r*‖dv f i.1 i.2‖
end NY.KC
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.Tid
open NY.RD (Pt Q det lK Sg)
open NY.Ph NY.Sw NY.Sw.oo NY.SH NY.PJ
open NY.RK (r6 GR)
variable{P X Y U V A A':Finset Complex}{n C B T K L H M N Z W:Nat}{D:Finset Real} {i j:P1}{I J:Finset P1}{x y z w a b c e:Complex}{r s t:Real}{g l:Complex->Complex} {f:cH Complex}
open NY.KC
open Complex (log exp)
lemma lgd(hs:s<=1/100)(o:‖exp x-1‖<=s)(p:‖exp y-1‖<=s) (i:⌊x.im⌋=⌊y.im⌋):‖x-y‖<=6*s:=by
 have m:‖exp (x-y)-1‖<=4*s:=by
  rw[CE,div_sub_one (CZ y),norm_div,div_le_iff₀ (norm_pos_iff.2 (CZ y))]
  have P:=(show TF (exp y) from p.t (by linarith)).m5.L6
  have U:=norm_sub_le (exp x-1) (exp y-1)
  rw[sub_sub_sub_cancel_right] at U
  linarith[mul_le_mul_of_nonneg_left P ((norm_nonneg _).t o)]
 have k:=Ch (m.t (by linarith:4*s<=1/2))
 have h:=If x.im
 have d:=Il x.im
 rw[i] at h d
 have q:=If y.im
 have u:=Il y.im
 rw[add_sub_cancel,Complex.log_exp (by rw[Cs];linarith[Rt]) (by rw[Cs];linarith[Rt])] at k
 linarith
lemma sZd x y z:⌊(log x+log y-log z).im⌋∈Icc (-12:ℤ) 12:=by
 let h (u:Complex):-4<u.arg∧u.arg<4:=⟨by linarith[Complex.neg_pi_lt_arg u,Rf],(Complex.arg_le_pi u).tl Rf⟩
 rw[FK,Cs,oi,Cg,Cg,Cg]
 let d:=h x
 let k:=h y
 let m:=h z
 constructor
 ·apply IL.2
  push_cast;linarith
 apply Io
 apply IF.2
 push_cast;linarith
lemma UI(hs:s<=1/100)(k:x≠0)(h:y≠0) (d:‖log x-log y‖<=2*(6*s)):‖x-y‖<=24*s*‖y‖:=by
 have u:=cX (d.t (by linarith:2*(6*s)<=1))
 rw[CE,Ce k,Ce h,div_sub_one h,norm_div] at u
 rw[←div_le_iff₀ (norm_pos_iff.2 h)]
 linarith
def ORD(p:P1->Complex)(J:Finset P1) r:=∀i∈J,∀j∈J,s0 i=s0 j->‖p i/p j-1‖<=r∨‖p i*p j-1‖<=r
lemma o8{p}(h:ORD p J r):∃B⊆J,#J<=2*#B∧∃φ:Real->Complex,∀i∈B,‖p i/φ (s0 i)-1‖<=r:=by
 let u (d:Real):∃t,∀i∈J,s0 i=d->‖p i/t-1‖<=r∨‖p i*t-1‖<=r:=by
  by_cases D:∃j∈J,s0 j=d
  ·let⟨j,v,o⟩:=D
   exact⟨p j,λi hi k=>h i hi j v (k.t o.s)⟩
  exact⟨0,λ_ hi k=>(D ⟨_,hi,k⟩).elim⟩
 choose φ q using u
 rcases Et _ _ (λi (hi:i∈J)=>q _ _ hi rfl) with m|m
 ·exact⟨_,Ff ..,m,φ,λ_ hi=>(Fm.1 hi).2⟩
 exact⟨_,Ff ..,m,λd=>(φ d)⁻¹,λ_ hi=>by grind⟩
lemma product(h:PU.uG P n (50*T) K)(hn:0<n)(q:J⊆P.offDiag) (hd:n^2<=T*#J)(hr:0<r)(Q:r<=1/100) (hp:ORD (λi=>g i.1*l i.2) J r):∃V⊆J,n^2<=K*#V∧∀i∈V,∀j∈V,‖g i.1-g j.1‖<=24*r*‖g j.1‖∧‖l i.2-l j.2‖<=24*r*‖l j.2‖:=by
 obtain⟨B,s,v,φ,A⟩:=o8 hp
 let d (i:P1):=log (g i.1)+log (l i.2)-log (φ (s0 i))
 have G (i)(hi:i∈B):g i.1≠0∧l i.2≠0∧‖exp (d i)-1‖<=r:=by
  have b:=A _ hi
  have S:=(show TF _ from b.t (by linarith)).m5.ne
  have C:=left_ne_zero_of_mul (div_ne_zero_iff.1 S).1
  have v:=right_ne_zero_of_mul (div_ne_zero_iff.1 S).1
  refine⟨C,v,?_⟩
  rwa[show exp (d i)=g i.1*l i.2/φ (s0 i) by
   unfold d;rw[CE,CD,Ce C,Ce v,Ce (div_ne_zero_iff.1 S).2]]
 let a:=λi=>⌊(d i).im⌋
 obtain⟨m,_,c⟩:=PU.ua a (fC.1 (by simp[IC])) (λi (_:i∈B)=>sZd ..)
 rw[show #(Icc (-12:ℤ) 12)=25 by simp[IC]] at c
 let L:=B.filter λi=>a i=m
 have D:n^2<=50*T*#L:=calc _<=T*#J:=hd
  _<=T*(2*(25*#L)):=Nm _ (v.t (Nm _ c))
  _=_:=by ring
 obtain⟨j,u⟩:=fC.1 (Ns ((pow_pos hn _).te D))
 have p:=(show L⊆B from Ff ..)
 have E (i)(hi:i∈L):‖log (g i.1)+log (l i.2)-(log (φ (s0 i))+d j)‖<=6*r:=by
  rw[←sub_sub]
  exact lgd Q (G i (p hi)).2.2 (G j (p u)).2.2 ((Fm.1 hi).2.t (Fm.1 u).2.s)
 obtain⟨V,O,e,F⟩:=h (log∘g) (log∘l) (λt=>log (φ t)+d j) (6*r) (by positivity) L (p.t (s.t q)) D E
 refine⟨V,O.t (p.t s),e,?_⟩
 intro i hi j q
 have k:=G i (p (O hi))
 have o:=G j (p (O q))
 exact⟨UI Q k.1 o.1 (F _ hi _ q).1,UI Q k.2.1 o.2.1 (F _ hi _ q).2⟩
lemma Nrp(_hr:0<=r)(s:r<=1)(d:‖x-z‖<=r*‖z‖)(k:‖y-w‖<=r*‖w‖):‖x*y-z*w‖<=3*r*‖z*w‖:=by
 let h:‖x‖<=2*‖z‖:=by
  linarith[norm_le_norm_sub_add x z,mul_le_of_le_one_left (norm_nonneg z) s]
 rw[show x*y-z*w=x*(y-w)+(x-z)*w by ring]
 refine(norm_add_le ..).t ?_
 rw[norm_mul,norm_mul,norm_mul]
 exact(add_le_add (mul_le_mul h k (norm_nonneg _) (by simp)) (mul_le_mul_of_nonneg_right d (norm_nonneg _))).t (le_of_eq (by ring))
lemma Rlp(S:s<=1/2)(h:a≠0) (m:‖x-a‖<=s*‖a‖)(o:‖y-a‖<=s*‖a‖):‖x/y-1‖<=4*s:=by
 let k:‖a‖<=2*‖y‖:=by
  linarith[norm_le_norm_sub_add a y,norm_sub_rev a y,mul_le_mul_of_nonneg_right S (norm_nonneg a)]
 let d:0<‖y‖:=by linarith[norm_pos_iff.2 h]
 let p:=nonneg_of_mul_nonneg_left ((norm_nonneg _).t m) (norm_pos_iff.2 h)
 rw[div_sub_one (norm_pos_iff.1 d),norm_div,div_le_iff₀ d]
 have u:=norm_sub_le (x-a) (y-a)
 rw[sub_sub_sub_cancel_right] at u
 linarith[mul_le_mul_of_nonneg_left k p]
def WC(f:cH Complex)(J:Finset P1) r:=∀i∈J,∀j∈J,‖du f i.1 j.1‖<=r*‖du f i.1 i.2‖∧‖dv f i.2 j.2‖<=r*‖dv f i.1 i.2‖
end NY.Tid
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.VS
open NY.Ph NY.Sw NY.Sw.oo NY.SH NY.PJ NY.KC
open NY.Wv (RH sY Eg Mg uE)
variable{P X Y U V A S R:Finset Complex}{n C B T K L H M N Z W:Nat}{D:Finset Real} {i j:P1}{I J E:Finset P1}{x y z w a b c e:Complex}{r s t:Real}{g l:Complex->Complex} {f:cH Complex}
def byn(S:Finset Complex)(g:Complex->Complex) x y:=S.filter λz=>‖g x-g y‖<‖g x-g z‖
def uw S g K x y:=K*#(byn S g x y)<=#S
abbrev R4(S:Finset Complex)(g:Complex->Complex)(x:Complex)(q:0<K):=show #S<=K*#(S.filter (_)) by
 let A:=S.filter λy=>¬uw S g K x y
 rcases A.eN with h|p
 ·let k:=FO λy o=>by
    by_contra m
    exact(tp _ (h ▸ (show y∈A from Fm.2 ⟨o,m⟩)))
  rw[k]
  exact Nt _ q
 let⟨y,o,T⟩:=fe A (λy=>‖g x-g y‖) p
 let u:=not_le.1 (Fm.1 o).2
 apply u.le.trans
 apply Nm
 apply Fc
 intro z d
 let⟨d,k⟩:=Fm.1 d
 exact Fm.2 ⟨d,CB λm=>k.ng (T z (Fm.2 ⟨d,m⟩))⟩
lemma rank(H:S⊆P)(h:#P=n)(d:n<=2*#S) (o:0<K)(u:2*(4*K)<=n)(g:Complex->Complex):∃J⊆P.offDiag,n^2<=2*(4*K)*#J∧∀i∈J,i∈S×ˢ S∧uw S g K i.1 i.2:=by
 let I:=(S×ˢ S).filter λi=>uw S g K i.1 i.2
 let m:#I=∑x∈S,#(S.filter (uw S g K x)):=by
  simp only[I,fF,fP]
 let U:=Fs (s:=S) (λx _=>R4 S g x o)
 rw[←fm,←m,FN,smul_eq_mul] at U
 let k:n^2<=4*K*#I:=(Np d 2).t (by
  rw[mul_pow,sq #S,mul_assoc]
  exact Nm _ U)
 let⟨p,q⟩:=A6 h ((Ff ..).t (fp H H)) k u le_rfl
 exact⟨_,p,q,λ_ hi=>Fm.1 (mem_sdiff.1 hi).1⟩
def Du S(g:Complex->Complex) n B:=∃X⊆S,∃Y⊆S,n<=B*#X∧n<=B*#Y∧∀x∈X,∀y∈Y,1/2<=‖g x-g y‖
lemma Du.far(h:Du S g n B) x:∃X⊆S,n<=B*#X∧∀y∈X,1/4<=‖g x-g y‖:=by
 let⟨U,u,V,v,d,k,m⟩:=h
 by_cases e:∀y∈U,1/4<=‖g x-g y‖
 ·exact⟨U,u,d,e⟩
 push Not at e
 let⟨y,o,hg⟩:=e
 refine⟨V,v,k,λz p=>?_⟩
 linarith[m y o z p,norm_sub_le_norm_sub_add_norm_sub (g y) (g x) (g z),norm_sub_rev (g y) (g x)]
lemma yA(o:X⊆S)(k:n<=B*#X)(u:2*B*#(S\U)<=n):n<=2*B*#(X∩U):=by
 let m:#X<=#(X∩U)+#(S\U):=by
  refine le_trans (Fc ?_) (FU (X∩U) (S\U))
  grind
 have d:=k.t (Nm _ m)
 rw[mul_add] at d
 rw[mul_assoc] at u⊢
 omega
lemma Du.uT(h:Du S g n B)(u:2*B*#(S\U)<=n):Du U g n (2*B):=by
 let⟨X,p,Y,q,d,k,o⟩:=h
 exact⟨X∩U,fR,Y∩U,fR,yA p d u,yA q k u,λ_ hi _ m=>o _ (fi.1 hi).1 _ (fi.1 m).1⟩
lemma Du.mono(h:Du S g n B)(u:B<=K):Du S g n K:=by
 let⟨X,o,Y,p,d,k,m⟩:=h
 exact⟨X,o,Y,p,d.t (Nl _ u),k.t (Nl _ u),m⟩
def aX(g:Complex->Complex)(B:Ax Complex) x:=(g x-B.o)/B.a
lemma ZN g B x y:aX g B x-aX g B y=(g x-g y)/B.a:=by rw[aX,aX,←sub_div,sub_sub_sub_cancel_right]
def Gd K n M g S X:=X⊆S∧K*#(S\X)<=n∧(∀x∈X,‖g x‖<=4)∧Du X g n M
lemma Kx{R:B2 Complex}{B:Ax Complex} (h:KP f P J n M R E)(F:#S<=n) (Q:∀i∈J,i∈S×ˢ S∧uw S g K i.1 i.2) (k:∀x∈E.image Pf,‖aX g B x-0‖<=i1) (m:∀y∈E.image Ps,‖aX g B y-1‖<=i1):∃U,Gd K n M (aX g B) S U:=by
 let U:=S.filter λx=>‖aX g B x‖<=4
 have G (x)(p:x∈E.image Pf):‖aX g B x‖<=i1:=by simpa using k x p
 have O (x)(p:x∈E.image Ps):‖aX g B x‖<=1+i1:=by
  have q:=norm_le_norm_sub_add (aX g B x) 1
  rw[norm_one] at q
  linarith[m x p]
 have T:i1<=1/1000:=by unfold i1;norm_num
 have q (i)(hi:i∈E):=Q i (h.sub hi)
 have p:E.image Pf⊆U:=by
  grind
 have t:E.image Ps⊆U:=by
  grind
 refine⟨U,Ff ..,?_,λ_ hu=>(Fm.1 hu).2,_,p,_,t,h.Gf.m0,h.Gf.zm,λx d y o=>(Jc ((k x d).t T) ((m y o).t T)).L6⟩
 obtain⟨i,hi⟩:=h.pos
 have d:=FM Pf hi
 have o:=FM Ps hi
 have u:=(Jc ((k _ d).t T) ((m _ o).t T)).h0
 refine le_trans (Nm _ (Fc ?_)) ((q i hi).2.t F)
 intro x s
 obtain⟨p,v⟩:=mem_sdiff.1 s
 refine Fm.2 ⟨p,lt_of_not_ge ?_⟩
 intro j
 have L:‖aX g B i.1-aX g B x‖<=‖aX g B i.1-aX g B i.2‖:=by
  rw[ZN,ZN,norm_div,norm_div]
  exact div_le_div_of_nonneg_right j (norm_nonneg _)
 apply v (Fm.2 ⟨p,?_⟩)
 rw[norm_sub_rev] at L
 linarith[G _ d,norm_le_norm_sub_add (aX g B x) (aX g B i.1)]
structure Ry(f:cH Complex)(S X:Finset Complex)(n T B:Nat):Prop where
 sub:X⊆S
 uT:T*#(S\X)<=n
 norm:∀x∈X,‖f0 f x‖<=4∧‖s4 f x‖<=4
 u:Du X (f0 f) n B
 v:Du X (s4 f) n B
lemma N4(c:0<C)(ht:8<=T):∃B,0<B∧∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->∀S⊆P,7*n<=8*#S->∀f:cH Complex,F1 f P->∃(R:B2 Complex)(X:Finset Complex),Ry (Rc f R) S X n T B:=by
 let K:=2*T
 let⟨M,V⟩:=e4 c (2*(4*K))
 let L:=K+2*M
 let⟨N,w⟩:=e4 c (2*(4*L))
 refine⟨2*M+N+1,by omega,?_⟩
 let W:16<=K:=by unfold K;omega
 let l:K<=L:=NR ..
 filter_upwards[V,w,Fg (2*(4*L))] with n Q t z
 intro P D H g S s hd f u
 let U:=(Fc s).t H.basic.s3.le
 let⟨J,Z,a,j⟩:=rank s H.basic.s3 (by omega) (by omega:0<K) (by omega) (f0 f)
 let⟨B,E,q⟩:=Q _ _ H g _ u J Z a
 let⟨X,h,G,d,k⟩:=Kx (B:=B.u) q U j (λ_ h=>(q.Gf.zero _ h).1) (λ_ h=>(q.Gf.o2 _ h).1)
 let e:n<=2*#X:=by
  have:=(Nl _ W).t G
  have:=fa h
  omega
 let⟨I,A,r,i⟩:=rank (h.t s) H.basic.s3 e (by omega:0<L) z (s4 f)
 let⟨b,E',O⟩:=t _ _ H g _ u I A r
 let⟨Y,p,y,m,o⟩:=Kx (B:=b.v) O ((Fc h).t U) i (λ_ h=>(O.Gf.zero _ h).2) (λ_ h=>(O.Gf.o2 _ h).2)
 let F:=(k.uT ((Nl _ (ND ..)).t y)).mono (by omega:2*M<=2*M+N+1)
 refine⟨⟨B.u,b.v⟩,Y,p.t h,?_,λ_ hz=>⟨d _ (p hz),m _ hz⟩,F,o.mono (by omega)⟩
 let Q:#(S\Y)=#(S\X)+#(X\Y):=by
  have:=fa p
  have:=fa h
  have:=fa (p.t h)
  omega
 rw[Q,mul_add]
 let v:=(Nl _ l).t y
 unfold K at v G
 rw[mul_assoc] at v G
 omega
def MW K C n:=K*K*((C+1)*n)
def bd K C:=48*(K*K*(C+1))+8
def Rar(A S:Finset Complex) K C n x:=sY (MW K C n) #A S x
lemma vB(h:SP P D n C)(O:0<n)(F:S⊆P)(q:n<=2*#A) (v:bd K C*#(S\X)<=n)(Q:F1 f P) (p:∀z∈X,‖f0 f z‖<=r∧‖s4 f z‖<=r) (k:x∈S)(d:y∈S)(u:y∉Rar A S K C n x):‖du f x y‖*‖dv f x y‖<=(2*r)^2:=by
 let a:=q;let t:=‖x-y‖;let b:=le_of_not_gt λh=>u (Fm.2 ⟨d,h⟩);obtain⟨i,T,s,j⟩:∃i∈Eg S t,i.1∈X∧i.2∈X:=by
  by_contra! m
  have s:#(Eg S t)<=6*#(S\X):=by
   let J:=(Eg S t).filter λi=>i.2∉X
   have O:#J<=#(S\X)*3:=by
    refine cY Ps ?_ ?_
    ·intro i T
     obtain⟨T,a⟩:=Fm.1 T
     exact mem_sdiff.2 ⟨(Mg.1 T).1.2,a⟩
    intro x _
    refine(Fl Pf ?_ ?_).t (h.pA x t)
    ·intro i T
     obtain⟨T,d⟩:=Fm.1 T
     obtain⟨⟨m,_⟩,o⟩:=Mg.1 (Fm.1 T).1
     exact Fm.2 ⟨F m,by rw[←d];exact o⟩
    exact λ_ T _ b d=>Pe d ((Fm.1 T).2.t (Fm.1 b).2.s)
   have L:Eg S t⊆J∪J.image Pr:=by
    intro i T
    rcases(λi T=>or_iff_not_imp_left.2 λh=>m i T (not_not.1 h)) _ T with a|a
    ·obtain⟨⟨m,o⟩,O⟩:=Mg.1 T
     exact Fr _ (Fi.2 ⟨i.swap,Fm.2 ⟨Mg.2 ⟨⟨o,m⟩,(norm_sub_rev ..).t O⟩,a⟩,rfl⟩)
    exact Fu _ (Fm.2 ⟨T,a⟩)
   have d:=(Fc L).t (FU ..)
   rw[FI _ PI] at d
   omega
  have o:=b.t (Nm _ s)
  have d:2*n*n<=n*n:=calc _=2*n^2:=by ring
   _<=2*(2*#A)^2:=Nm _ (Np a 2)
   _=8*#A^2:=by ring
   _<=8*(MW K C n*(6*#(S\X))):=Nm _ o
   _=48*(K*K*(C+1))*#(S\X)*n:=by unfold MW;ring
   _<=_:=Nl _ ((Nl _ (NR ..)).t v)
  have:=NO d O
  omega
 obtain⟨⟨G,l⟩,B⟩:=Mg.1 T
 rw[←norm_mul,PJ.e6 Q (F k) (F d) (F G) (F l) B.s,norm_mul,sq]
 have c (g:Complex->Complex)(k:‖g i.1‖<=r)(d:‖g i.2‖<=r):‖g i.1-g i.2‖<=2*r:=(norm_sub_le ..).t ((add_le_add k d).t (two_mul _).ge)
 have m:=c _ (p _ s).1 (p _ j).1
 have o:=c _ (p _ s).2 (p _ j).2
 exact mul_le_mul m o (norm_nonneg _) ((norm_nonneg _).t m)
def O2(g:Complex->Complex)(S:Finset Complex) r:=S.filter λx=>r<‖g x‖
def TH(g l:Complex->Complex)(S X:Finset Complex):=∀x∈S,∀y∈S,∃z∈X,‖g x-g z‖*‖l x-l z‖<=(2*4:Real)^2∧‖g y-g z‖*‖l y-l z‖<=(2*4:Real)^2
lemma TH.f1(h:TH g l S X):TH l g S X:=by
 intro x d y k
 let⟨z,m,o,p⟩:=h _ d _ k
 exact⟨z,m,by rwa[mul_comm],by rwa[mul_comm]⟩
lemma Ot(h:4096<=r)(d:x∈O2 g S r)(k:‖g y‖<=4):r/2<=‖g x-g y‖:=by linarith[(Fm.1 d).2,norm_le_norm_sub_add (g x) (g y)]
lemma TH.Ot(h:TH g l S X)(d:∀x∈X,‖g x‖<=4)(m:4096<=r) (o:x∈O2 g S r)(p:y∈O2 g S r):‖l x-l y‖<=256/r:=by
 let⟨z,q,u,hc⟩:=h x (Fm.1 o).1 y (Fm.1 p).1
 have hu:=mul_le_mul_of_nonneg_right (VS.Ot m o (d _ q)) (norm_nonneg (l x-l z))
 have hv:=mul_le_mul_of_nonneg_right (VS.Ot m p (d _ q)) (norm_nonneg (l y-l z))
 have k:=norm_sub_le (l x-l z) (l y-l z)
 rw[sub_sub_sub_cancel_right] at k
 have P:0<r:=by linarith
 rw[le_div_iff₀ P]
 linarith[mul_le_mul_of_nonneg_left k P.le]
lemma TH.o3(h:TH g l S X)(m:∀x∈X,‖g x‖<=4) (G:Du X l n B)(q:4096<=r)(H:(O2 g S r).Nonempty):∃Y⊆X,n<=B*#Y∧∀y∈Y,∀x∈O2 g S r,y≠x∧∀z∈Y,∀w∈O2 g S r,‖g y-g z‖<=(4096/r)*‖g y-g x‖∧‖l x-l w‖<=(4096/r)*‖l y-l x‖:=by
 let⟨a,v⟩:=H
 let⟨Y,p,o,O⟩:=G.far a
 refine⟨Y,p,o,?_⟩
 intro y d x k
 let P:0<r:=by linarith
 let hu:=VS.Ot q k (m _ (p d))
 let o:1/8<=‖l y-l x‖:=by
  let u:=(h.Ot m q v k).t (show 256/r<=1/8 by rw[div_le_iff₀ P];linarith)
  linarith[O _ d,norm_sub_le_norm_sub_add_norm_sub (l a) (l x) (l y),norm_sub_rev (l y) (l x)]
 refine⟨λh=>?_,λz hz w hw=>?_⟩
 ·rw[h,sub_self,norm_zero] at o
  norm_num at o
 rw[norm_sub_rev (g y) (g x),div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ P]
 constructor
 ·linarith[mul_le_mul_of_nonneg_right ((norm_sub_le (g y) (g z)).t (add_le_add (m _ (p d)) (m _ (p hz)))) P.le]
 exact(h.Ot m q k hw).t (div_le_div_of_nonneg_right (by linarith) P.le)
def Ant P n T r:=∀f:cH Complex,F1 f P->∀J⊆P.offDiag,n^2<=T*#J->¬Tid.WC f J r
lemma r0(h:SP P D n C)(v:0<n)(Q:F1 f P)
  (F:RH P S 8 (MW 8 C n))(O:Ry f S X n (bd 8 C) B)
  (q:A⊆S)(G:4096<=r)(o:Ant P n (B*(2*L)) (4096/r)):∃V,L*#(A\V)<=n∧∀z∈V,‖f0 f z‖<=r∧‖s4 f z‖<=r:=by
 let a:=v;let b:=O;let c:=G;let g:=o;obtain⟨T,t⟩:(2*L)*#(O2 (f0 f) S r)<=n∧(2*L)*#(O2 (s4 f) S r)<=n:=by
  have s:TH (f0 f) (s4 f) S X:=by
   intro x k y m
   let V:=Rar P S 8 C n x∪Rar P S 8 C n y
   have J:#V<#X:=by
    have T:=FU (Rar P S 8 C n x) (Rar P S 8 C n y)
    have u:8*#(Rar P S 8 C n x)<=#P:=F.d1 _ k
    have v:8*#(Rar P S 8 C n y)<=#P:=F.d1 _ m
    have G:=fa b.sub
    have O:=(Nl _ (by unfold bd;omega:8<=bd 8 C)).t b.uT
    have h₇:=F.s3
    have h₈:=h.basic.s3
    unfold V
    omega
   obtain⟨z,o,t⟩:=eM J
   have p:n<=2*#P:=by rw[h.basic.s3];omega
   exact⟨z,o,vB h a F.sub p b.uT Q b.norm k (b.sub o)
    (λe=>t (Fu _ e)),vB h a F.sub p b.uT Q b.norm m (b.sub o)
    (λe=>t (Fr _ e))⟩
  constructor
  ·by_contra! G
   obtain⟨Y,K,O,d⟩:=s.o3 (λ_ hz=>(b.norm _ hz).1) b.v c
    (fC.1 (Ns (a.t G)))
   apply g f Q (Y×ˢ (O2 (f0 f) S r))
   ·intro i l
    obtain⟨T,t⟩:=Fp.1 l
    exact Fo.2 ⟨F.sub (b.sub (K T)),F.sub (Fm.1 t).1,(d _ T _ t).1⟩
   ·rw[FC,mul_mul_mul_comm,sq]
    exact NM O G.le
   intro i l j E
   obtain⟨T,t⟩:=Fp.1 l
   obtain⟨o,p⟩:=Fp.1 E
   exact(d _ T _ t).2 _ o _ p
  by_contra! G
  let V:=O2 (s4 f) S r
  obtain⟨Y,K,O,d⟩:=s.f1.o3 (λ_ hz=>(b.norm _ hz).2) b.u c
   (fC.1 (Ns (a.t G)))
  apply g f Q (V×ˢ Y)
  ·intro i l
   obtain⟨t,T⟩:=Fp.1 l
   exact Fo.2 ⟨F.sub (Fm.1 t).1,F.sub (b.sub (K T)),(d _ T _ t).1.s⟩
  ·rw[FC,mul_comm #V,mul_mul_mul_comm,sq]
   exact NM O G.le
  intro i l j E
  obtain⟨t,T⟩:=Fp.1 l
  obtain⟨p,o⟩:=Fp.1 E
  obtain⟨k,m⟩:=(d _ T _ t).2 _ o _ p
  rw[norm_sub_rev (f0 f i.2) (f0 f i.1)] at m
  rw[norm_sub_rev (s4 f i.2) (s4 f i.1)] at k
  exact⟨m,k⟩
 let V:=O2 (f0 f) S r∪O2 (s4 f) S r
 refine⟨S\V,?_,?_⟩
 ·have u:A\(S\V)⊆V:=by
   grind
  apply le_trans (Nm _ ((Fc u).t (FU ..)))
  rw[mul_add]
  rw[mul_assoc] at T t
  omega
 intro z m
 obtain⟨m,p⟩:=mem_sdiff.1 m
 exact⟨le_of_not_gt λh=>p (Fu _ (Fm.2 ⟨m,h⟩)),le_of_not_gt λh=>p (Fr _ (Fm.2 ⟨m,h⟩))⟩
def eU B:=8*B+8
def Lq B C:=B*(2*bd (eU B) C)
lemma uT(hs:#S<=n)(h:RH S A (eU B) L):eU B*#(S\A)<=n:=by
 let d:=congrArg (eU B*·) (fa h.sub)
 rw[mul_add] at d
 have:=h.s3
 omega
lemma prt(hn:0<n)(F:#S<=n)(p:RH S A (eU B) L) (G:X⊆S)(v:Du X g n B)(o:x∈A):∃y∈X,y∈A∧y∉sY L #S A x∧1/4<=‖g x-g y‖:=by
 obtain⟨Y,u,O,T⟩:=v.far x
 have t:#((S\A)∪sY L #S A x)<#Y:=by
  have q:=Nm (eU B) (FU (S\A) (sY L #S A x))
  rw[mul_add] at q
  have m:=q.t (Na (uT F p) ((p.d1 x o).t F))
  by_contra! h
  have s:=(Nm (eU B) h).t m
  unfold eU at s
  rw[add_mul,mul_assoc] at s
  omega
 obtain⟨y,d,k⟩:=eM t
 exact⟨y,u d,CB λm=>k (Fu _ (mem_sdiff.2 ⟨G (u d),m⟩)),λm=>k (Fr _ m),T y d⟩
lemma cQ(h:4096<=r)(k:‖b‖<=4)(d:1/4<=t)(hp:‖a-b‖*t<=(2*r)^2):‖a‖<=20*r^2:=by nlinarith[norm_le_norm_sub_add a b,mul_le_mul_of_nonneg_left d (norm_nonneg (a-b))]
structure rA(f:cH Complex)(P A:Finset Complex)(n B H:Nat):Prop where
 f8:F1 f P
 u:Du A (f0 f) n B
 v:Du A (s4 f) n B
 bound:∀r≥(4096:Real),Ant P n H (4096/r)->∀x∈A,‖f0 f x‖<=20*r^2∧‖s4 f x‖<=20*r^2
lemma YU(u:0<C):∃B H:Nat,0<B∧∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->∃A⊆P,n<=2*#A∧∀f:cH Complex,F1 f P->∃R:B2 Complex,rA (Rc f R) P A n B H:=by
 let⟨B,q,k⟩:=N4 u (T:=bd 8 C) (by unfold bd;omega)
 refine⟨2*B,Lq B C,by positivity,?_⟩
 filter_upwards[k,FE 0] with n k m
 intro P D t s
 let⟨S,J⟩:=uE t Subset.rfl m (by decide:0<8)
 let⟨A,h⟩:=uE t J.sub m (by unfold eU;omega:0<eU B)
 let u:=uT ((Fc J.sub).t t.basic.s3.le) h
 have p:7*n<=8*#S:=by have:=J.s3;have:=t.basic.s3;omega
 refine⟨A,h.sub.t J.sub,?_,?_⟩
 ·have:=(Nl _ (by unfold eU;omega:8<=eU B)).t u
  have:=fa h.sub
  omega
 intro f j
 let⟨R,X,d⟩:=k P D t s S J.sub p f j
 let o:=(NM (by unfold eU;omega:2*B<=eU B) (Fc (fK d.sub Subset.rfl))).t u
 exact⟨R,j.re R,d.u.uT o,d.v.uT o,λ_=>(let a:=m;let b:=j.re R;let c:=d;λv ht=>by
  obtain⟨V,K,l⟩:=r0 (L:=bd (eU B) C) t a b J c h.sub v ht
  have E:=(Fc J.sub).t t.basic.s3.le
  have e:n<=2*#S:=by grind
  intro x d
  have F {y:Complex}:=vB (y:=y) t a (h.sub.t J.sub) e K b l d
  obtain⟨y,G,g,m,o⟩:=prt a E h c.sub c.v d
  obtain⟨z,I,i,p,q⟩:=prt a E h c.sub c.u d
  exact⟨cQ v (c.norm _ G).1 o (F g m),cQ v (c.norm _ I).2 q ((mul_comm ..).le.trans (F i p))⟩)⟩
end NY.VS
end
section
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.KC
open NY.RD (Pt Q det lK Sg)
open NY.Ph NY.Sw NY.Sw.oo NY.SH NY.PJ
open NY.RK (r6 GR)
variable{P X Y U V A A':Finset Complex}{n C B T K L H M N Z W:Nat}{D:Finset Real} {i j:P1}{I J:Finset P1}{x y z w a b c e:Complex}{r s t:Real}{g l:Complex->Complex} {f:cH Complex}
lemma AY(hc:0<C):∃H:Nat,∀T m:Nat,∃c:Real,0<c∧∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P-> ∀f:cH Complex,F1 f P->∀J⊆P.offDiag,n^2<=T*#J-> ∀r>0,QR f J r->RK.r6 (Ty n) H<c*r^(2^m):=by
 let⟨k,H,t,hH,o⟩:=RK.OQ hc
 refine⟨H,λT m=>?_⟩
 let⟨M,q⟩:=e4 hc T
 let⟨L,c,K,O,d⟩:=Amp hc M m
 refine⟨c*2^(2^m),by positivity,?_⟩
 filter_upwards[o,q,d,Tt.e (Fg L)] with n o q d G
 intro P D l A f B J e S r F g
 let⟨R,E,h⟩:=q P D l A _ B J e S
 let p:=h.Gf
 let s:=Ue p
 let I:=d _ _ l A _ p.f8 _ s.sub _ s.Yu s.main s.o1 s.op _ (by positivity) (by
   intro x p y q
   obtain⟨i,Q,rfl⟩:=Fi.1 p
   obtain⟨j,m,rfl⟩:=Fi.1 q
   rw[UC,reu,Rev,norm_div,norm_div,div_le_iff₀ (norm_pos_iff.2 R.u.ne),div_le_iff₀ (norm_pos_iff.2 R.v.ne)]
   obtain⟨a,b⟩:=g _ (h.sub Q) _ (h.sub m)
   have d:=h.s3 Q
   rw[mul_comm (2:Real) r,mul_assoc,mul_assoc]
   exact⟨a.t (mul_le_mul_of_nonneg_left d.1.2 F.le),b.t (mul_le_mul_of_nonneg_left d.2.2 F.le)⟩:S0 (Rc f R) _ (2*r))
 let v:=K.t G
 by_contra! u
 rw[mul_assoc,←mul_pow] at u
 apply(o P D l A _ P _ _ ⟨p.f8,p.sub,p.ll,p.right,p.m0.t (Nl _ v),p.zm.t (Nl _ v),p.zero,p.o2⟩).1
 exact Or.inl (I.i6 (G.t (gw t)) u)
end NY.KC
namespace NY.Tid
open NY.KC
open NY.Ph NY.Sw NY.Sw.oo NY.SH NY.PJ
variable{C:Nat}
lemma AY(Y:0<C):∃H:Nat,∀T m:Nat,∃c:Real,0<c∧∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P-> ∀f:cH Complex,F1 f P->∀J⊆P.offDiag,n^2<=T*#J-> ∀r>0,r<=1/1200->WC f J r->RK.r6 (Ty n) H<c*r^(2^m):=by
 let⟨H,a⟩:=KC.AY Y
 refine⟨H,λT m=>?_⟩
 let⟨K,o,h⟩:=PU.uH Y (50*T)
 let⟨c,b,l⟩:=a K m
 refine⟨c*600^(2^m),by positivity,?_⟩
 filter_upwards[h,l,FE 0] with n h l g
 intro P D L E f F J j d r i hs k
 let⟨V,v,G,e⟩:=(let s:=j;let t:=d;let w:=i;let z:=k;let A:=h P D L E;let B:=g;show ∃V⊆J,n^2<=K*#V∧QR f V (600*r) by
  obtain⟨k,I⟩:=fC.1 (Ns ((pow_pos B _).te t))
  let a:=λx=>dv f x k.2
  let b:=λy=>du f k.1 y
  have S (i)(hi:i∈J):‖a i.1-dv f i.1 i.2‖<=r*‖dv f i.1 i.2‖:=by
   rw[show a i.1-dv f i.1 i.2=dv f i.2 k.2 by unfold a dv;ring]
   exact(z i hi k I).2
  have L (i)(hi:i∈J):‖a i.1*b i.2-f.L4 (s0 i)‖<=3*r*‖f.L4 (s0 i)‖:=by
   obtain⟨o,p,_⟩:=Fo.1 (s hi)
   rw[show f.L4 (s0 i)=dv f i.1 i.2*du f i.1 i.2 from (F.Sq o p).t (mul_comm ..)]
   apply Nrp w.le (by linarith) (S i hi)
   rw[show b i.2-du f i.1 i.2=-du f i.1 k.1 by unfold b du;ring,norm_neg]
   exact(z i hi k I).1
  have M:ORD (λi=>a i.1*b i.2) J (12*r):=by
   intro i hi j u Q
   left
   obtain⟨o,p,m⟩:=Fo.1 (s hi)
   have q:f.L4 (s0 i)≠0:=by
    rw[show f.L4 (s0 i)=_ from F.Sq o p]
    exact mul_ne_zero (sub_ne_zero.2 λA=>m (F.fst o p A)) (sub_ne_zero.2 λA=>m (F.snd o p A))
   have E:=L _ u
   rw[←Q] at E
   exact(Rlp (by linarith) q (L i hi) E).t (by linarith)
  obtain⟨V,v,G,W⟩:=product (g:=a) (l:=b) A B s t (by positivity) (by linarith) M
  refine⟨V,v,G,?_⟩
  intro i hi j s
  have E:=(W j s i hi).1
  rw[norm_sub_rev,show a i.1-a j.1=dv f i.1 j.1 from sub_sub_sub_cancel_right ..] at E
  have X:‖a i.1‖<=2*‖dv f i.1 i.2‖:=by
   linarith[S _ (v hi),norm_le_norm_sub_add (a i.1) (dv f i.1 i.2),mul_le_of_le_one_left (norm_nonneg (dv f i.1 i.2)) (by linarith:r<=1)]
  refine⟨(z _ (v hi) _ (v s)).1.t (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),?_⟩
  linarith[mul_le_mul_of_nonneg_left X w.le,mul_nonneg w.le (norm_nonneg (dv f i.1 i.2))])
 rw[mul_assoc,←mul_pow]
 exact l P D L E f F V (v.t j) G _ (by positivity) e
end NY.Tid
end
end
section
open Finset Filter Real
open scoped Classical ComplexConjugate
namespace NY.SF
open NY.Wv NY.Sw NY.Sw.oo NY.SH NY.VS
open NY.Ph (cH)
open NY.DG (U uJ uh UN Ua Uw US)
variable{α β:Type}{a b d e t:Real}{K T m:Nat}{r:Nat->Real}
section
structure SD where
 n:Nat->Nat
 top:fL n U FT
 C:Nat
 pos:0<C
 P:Nat->Finset Complex
 D:Nat->Finset Real
 ok:∀ᶠ i in U,SP (P i) (D i) (n i) C
 gen:∀ᶠ i in U,DG.Gn (P i)
 A:Nat->Finset Complex
 sub:∀ᶠ i in U,A i⊆P i
 s3:∀ᶠ i in U,n i<=2*#(A i) B:Nat
 H:Nat
abbrev Seq:=Nat->Complex
abbrev Go:=Nat->Finset Complex
abbrev F9:=Nat->cH Complex
abbrev LB:=Nat->Complex->Complex
def In{α:Type}(x:Nat->α)(X:Nat->Finset α):=∀ᶠ i in U,x i∈X i
def S9{α:Type}(X Y:Nat->Finset α):=∀ᶠ i in U,X i⊆Y i
abbrev ap(f:Nat->α->β)(x:Nat->α):=λi=>f i (x i)
abbrev UF(f:F9):=λi=>f0 (f i)
abbrev QS(f:F9):=λi=>s4 (f i)
def SD.VY(s:SD)(f:F9):=∀ᶠ i in U,rA (f i) (s.P i) (s.A i) (s.n i) s.B s.H
abbrev SD.Z(s:SD):=λi=>Ty (s.n i)
lemma SD.bF(s:SD):fL s.Z U FT:=Tt.cp s.top
lemma SD.np(s:SD):∀ᶠ i in U,0<s.n i:=s.top.e (FE 0)
def SD.w(s:SD):SC Nat where
 U:=Ultrafilter.of FT
 b4 i:={i}
 M1 i j:=by simp[eq_comm]
 n:=s.n
 L i:=log (s.Z i)
 cn:=by simp_all
 cl:=by simp_all
 np:=s.np
 lp:=RT.cp (tendsto_natCast_atTop_atTop.cp s.bF)
structure SD.Bt(s:SD)(X:Go):Prop where
 sub:SF.S9 X s.A
 s3:∃T:Nat,∀ᶠ i in U,s.n i<=T*#(X i)
def SD.My(s:SD)(J:Nat->Finset P1):=∃T:Nat,∀ᶠ i in U,s.n i^2<=T*#(J i)
variable{s:SD}{X Y V W:Go}{J L:Nat->Finset P1}{x y z p q c h:Seq} {f g:F9}{u v l:LB}
lemma In.up{x:Nat->α}{X Y}(H:In x X)(h:SF.S9 X Y):In x Y:=(H.and h).m λ_ e=>e.2 e.1
lemma S9.trans{X Y V:Nat->Finset α}(h:SF.S9 X Y)(H:SF.S9 Y V):SF.S9 X V:=(h.and H).m λ_ e=>e.1.t e.2
lemma S9.refl(X:Nat->Finset α):SF.S9 X X:=Eventually.of_forall λ_=>Subset.rfl
abbrev SD.Bt.points(H:s.Bt X):=H.sub.trans s.sub
lemma SD.Bt.ne(j:s.Bt X):∀ᶠ i in U,(X i).Nonempty:=by
 let⟨_,H⟩:=j.s3
 exact(s.np.and H).m λ_ h=>fC.1 (Ns (h.1.te h.2))
lemma SD.Bt.g4(H:s.Bt X):∃x,In x X:=uh H.ne
lemma SD.f4(s:SD):s.Bt s.A:=⟨S9.refl _,2,s.s3⟩
abbrev SD.Bt.XK(n:s.Bt X)(o:s.Bt Y):=show s.My _ by
 let⟨T,H⟩:=n.s3
 let⟨K,k⟩:=o.s3
 refine⟨T*K,?_⟩
 filter_upwards[H,k] with i t j
 rw[FC,mul_mul_mul_comm,sq]
 exact NM t j
end
section
variable{s:SD}{X Y V W:Go}{J L:Nat->Finset P1}{x y z p q c h:Seq} {f g:F9}{u v l:LB}
lemma SD.s5(s:SD)(k:Nat) i:s.w.R k i=(s.Z i:Real)^k:=by rw[SC.RF,show s.w.L i=log (s.Z i) from rfl,RN,Rp (by exact_mod_cast(Nc _))]
lemma SD.r6(s:SD) k i:RK.r6 (s.Z i) k=s.w.R (-(k:Real)) i:=by rw[RK.r6,Rk,s.s5,one_div]
lemma Rpw(w:SC α)(a:Real)(i:α)(k:Nat):(w.R a i)^k=w.R ((k:Real)*a) i:=by rw[SC.RF,SC.RF,←RN,mul_assoc]
lemma SD.Dft(S:s.w.S0 r)(n:∀ᶠ i in U,0<r i) K:∃m:Nat,∀b:Real,0<b->∀ᶠ i in U,b*(r i)^(2^m)<=RK.r6 (s.Z i) K:=by
 let⟨a,A,H⟩:=S
 let⟨t,o,D⟩:=exists_between A
 let⟨m,M⟩:=pow_unbounded_of_one_lt ((K:Real)/(-t)) (by norm_num:(1:Real)<2)
 let j:((2^m:Nat):Real)*t< -K:=by
  push_cast
  linarith[(div_lt_iff₀ (by linarith:0< -t)).1 M]
 refine⟨m,λb B=>?_⟩
 filter_upwards[n,H t o,s.w.S5 0 j b] with i h u k
 rw[Rn h.le] at u
 rw[s.r6]
 apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le u _) B.le)
 rw[Rpw]
 exact k.le
def SD.Ban(s:SD)(K:Nat)(r:Nat->Real):=∀ᶠ i in U,∀f:cH Complex,F1 f (s.P i)->∀J⊆(s.P i).offDiag,s.n i^2<=K*#J->¬KC.QR f J (r i)
lemma SD.A2(s:SD)(C:s.w.S0 r)(H:∀ᶠ i in U,0<r i)(T:Nat):∀ᶠ i in U,Ant (s.P i) (s.n i) T (r i):=by
 obtain⟨K,o⟩:=Tid.AY s.pos
 obtain⟨m,M⟩:=s.Dft C H K
 obtain⟨c,t,j⟩:=o T m
 filter_upwards[s.ok,s.gen,s.top.e j,H,M c t,C.lt (by norm_num:(0:Real)<1/1200)] with i S L h l A a
 rw[Rn l.le] at a
 exact λf hf J k D B=>(h _ _ S L f hf J k D _ l a.le B).ng A
abbrev XR(w:SC α)(a:Real):=OO (Eventually.of_forall λi=>(Rn (w.rP a i).le).le)
lemma SD.VY.bound(F:s.VY f)(G:0<a):∀ᶠ i in U,∀x∈s.A i,‖UF f i x‖<=s.w.R a i∧‖QS f i x‖<=s.w.R a i:=by
 let t:=a/4
 let n:0<t:=by unfold t;bound
 let k:t+t<a:=by unfold t;linarith
 let u:s.w.S0 (λi=>4096/s.w.R t i):=by
  have j:=((XR s.w (-t)).s6 (neg_lt_zero.2 n)).bm (Oc s.w (4096:Real))
  apply j.c1
  exact Eventually.of_forall λi=>by simp[div_eq_mul_inv]
 filter_upwards[F,s.A2 u (Eventually.of_forall λi=>div_pos (by simp) (s.w.rP t i)) s.H,s.w.VR n 4096,s.w.S5 0 k 20] with i h j o u
 intro x D
 let⟨k,B⟩:=h.bound _ o.le j x D
 let S:20*s.w.R t i^2<=s.w.R a i:=by rw[sq,←RB];exact u.le
 exact⟨k.t S,B.t S⟩
def SD.Bd(s:SD)(u:LB):=∀x,In x s.A->s.w.O (ap u x) 0
lemma SD.VY.ll(F:s.VY f):s.Bd (UF f):=λ_ H _ A=>(H.and (F.bound A)).m λ_ e=>(e.2 _ e.1).1
lemma SD.VY.right(F:s.VY f):s.Bd (QS f):=λ_ H _ A=>(H.and (F.bound A)).m λ_ e=>(e.2 _ e.1).2
abbrev SD.VY.f8(j:s.VY f):=j.m λ_ e=>e.f8
def SD.SX(s:SD)(u:LB):=∀c:Seq,∃X,s.Bt X∧∀x,In x X->s.w.I (ap u x-c) 0
lemma SD.sX(h:∀ᶠ i in U,Du (s.A i) (u i) (s.n i) s.B):s.SX u:=by
 intro c
 let G:∀ᶠ i in U,∃X⊆s.A i,s.n i<=s.B*#X∧∀x∈X,1/4<=‖u i x-c i‖:=by
  filter_upwards[h] with i p
  let⟨X,H,Y,o,D,f,P⟩:=p
  by_cases t:∀x∈X,1/4<=‖u i x-c i‖
  ·exact⟨X,H,D,t⟩
  push Not at t
  let⟨x,H,j⟩:=t
  refine⟨Y,o,f,λy o=>?_⟩
  linarith[P x H y o,norm_sub_le_norm_sub_add_norm_sub (u i x) (c i) (u i y),norm_sub_rev (u i y) (c i)]
 let⟨X,k⟩:=uh G
 refine⟨X,⟨k.m λ_ e=>e.1,s.B,k.m λ_ e=>e.2.1⟩,?_⟩
 intro x H
 apply(sW s.w _).rl
 intro h
 let⟨i,p,j,M⟩:=(k.and (H.and (h.lt (show(0:Real)<1/4 by simp)))).exists
 exact M.ng (p.2.2 _ j)
lemma SD.VY.w7(F:s.VY f):s.SX (UF f):=SD.sX (F.m λ_ e=>e.u)
lemma SD.VY.w6(F:s.VY f):s.SX (QS f):=SD.sX (F.m λ_ e=>e.v)
set_option maxHeartbeats 1000000 in
lemma diagonal{p:Nat->Real->Prop}(q:∀a>0,∀ᶠ i in U,p i a):∃r:Nat->Real,(∀ᶠ i in U,p i (r i))∧∀a>0,∀ᶠ i in U,r i<a:=by
 let e (k:Nat):=1/((k:Real)+1)
 let n (k:Nat):0<e k:=by unfold e;bound
 let V i:=(range (i+1)).filter λk=>p i (e k)
 let m i:=if h:(V i).Nonempty then(V i).max' h else 0
 let j (k:Nat):∀ᶠ i in U,k∈V i:=by
  filter_upwards[q _ (n k),uJ (Fg k)] with i P hu
  exact Fm.2 ⟨FR.2 (by omega),P⟩
 refine⟨λi=>e (m i),?_,?_⟩
 ·filter_upwards[j 0] with i P
  let H:=(show(V i).Nonempty from⟨0,P⟩)
  rw[show m i=(V i).max' H by exact dif_pos H]
  exact(Fm.1 ((V i).max'_mem H)).2
 intro a A
 let⟨k,o⟩:=exists_nat_gt (1/a)
 filter_upwards[j k] with i P
 let H:=(show(V i).Nonempty from⟨k,P⟩)
 let w:k<=m i:=by rw[show m i=(V i).max' H by exact dif_pos H];exact le_max' _ _ P
 unfold e
 rw[div_lt_iff₀ (by positivity)]
 rw[mul_comm,←div_lt_iff₀ A]
 exact o.t (lt_add_of_le_of_pos (by exact_mod_cast w) one_pos)
lemma SD.uf[Nonempty α]{E:Type}[NormedAddCommGroup E] {p:Nat->α->Prop}{g:Nat->α->E} (h:∀x:Nat->α,(∀ᶠ i in U,p i (x i))->s.w.S0 (ap g x)):∃a<0,∀ᶠ i in U,∀x,p i x->‖g i x‖<=s.w.R a i:=by
 apply let c:Nat->α->Real->Prop:=(λi x t=>p i x->‖g i x‖<=t);let d:∀i x,Monotone (c i x):=(λ_ _ _ _ e h H=>(h H).t e);λ(h:∀x:Nat->α,∃a<0,∀ᶠ i in U,c i (x i) (s.w.R a i))=>by
  by_contra o
  have H:∀a>0,∀ᶠ i in U,∃x,¬c i x (s.w.R (-a) i):=by
   intro a A
   exact(UN.1 (show ¬∀ᶠ i in U,∀x,c i x _ from λe=>o ⟨_,neg_lt_zero.2 A,e⟩)).m λ_ e=>not_forall.1 e
  obtain⟨r,n,T⟩:=diagonal H
  obtain⟨x,B⟩:=uh n
  obtain⟨a,A,H⟩:=h x
  obtain⟨i,S,k,j,D⟩:=(s.w.pos.and (B.and (H.and (T _ (neg_pos.2 A))))).exists
  apply k (d _ _ _ j)
  rw[SC.RF,SC.RF]
  exact Rx.2 (mul_le_mul_of_nonneg_right (by linarith) S.le)
 intro x
 rcases US (λi=>p i (x i)) with H|H
 ·let⟨a,A,k⟩:=h _ H
  let⟨b,B,j⟩:=exists_between A
  exact⟨b,j,(k b B).m λ_ e _=>e⟩
 exact⟨-1,by norm_num,H.m λ_ e h=>(e h).elim⟩
lemma SD.HR(s:SD)(A:a<0):s.w.S0 (s.w.R a):=(XR _ _).s6 A
lemma SD.Bt.HB(H:s.Bt X)(h:SF.S9 Y X) (j:∀ᶠ i in U,#(X i)<=2*#(Y i)):s.Bt Y:=by
 obtain⟨K,k⟩:=H.s3
 exact⟨h.trans H.sub,K*2,(k.and j).m λ_ e=>e.1.t (by rw[mul_assoc];exact Nm _ e.2)⟩
lemma SD.Bt.split(k:s.Bt X)(u:LB):(∃Y,SF.S9 Y X∧s.Bt Y∧∀x,In x Y->s.w.S0 (ap u x))∨(∃Y,SF.S9 Y X∧s.Bt Y∧∀x,In x Y->s.w.I (ap u x) 0):=by
 apply or_iff_not_imp_left.2
 intro D
 let V (i:Nat)(a:Real):=(X i).filter λx=>s.w.R (-a) i<=‖u i x‖
 let o:∀a>0,∀ᶠ i in U,#(X i)<=2*#(V i a):=by
  intro a A
  by_contra j
  let Y:=λi=>X i\V i a
  let P:SF.S9 Y X:=Eventually.of_forall λ_=>fS
  apply D ⟨Y,P,k.HB P ?_,?_⟩
  ·filter_upwards[UN.1 j] with i p
   have:=fa (show V i a⊆X i from Ff ..)
   unfold Y
   omega
  intro x h
  apply(s.HR (neg_lt_zero.2 A)).of_le
  filter_upwards[h] with i p
  let⟨p,H⟩:=mem_sdiff.1 p
  rw[Rn (s.w.rP ..).le]
  exact(lt_of_not_ge λe=>H (Fm.2 ⟨p,e⟩)).le
 let⟨r,G,H⟩:=diagonal o
 let Y:=λi=>V i (r i)
 let n:SF.S9 Y X:=Eventually.of_forall λ_=>Ff ..
 refine⟨Y,n,k.HB n G,?_⟩
 intro x h a A
 filter_upwards[h,H _ (neg_pos.2 A),s.w.pos] with i p j B
 refine le_trans ?_ (Fm.1 p).2
 rw[SC.RF,SC.RF]
 exact Rx.2 (mul_le_mul_of_nonneg_right (by linarith) B.le)
def SD.At(s:SD)(X:Go)(u:LB)(c:Seq):=∀x,In x X->s.w.S0 (ap u x-c)
def SD.GF(s:SD)(X:Go)(u:LB)(c:Seq):=∀x,In x X->s.w.I (ap u x-c) 0
lemma SD.Bt.Et(H:s.Bt X) u c:(∃Y,SF.S9 Y X∧s.Bt Y∧s.At Y u c)∨(∃Y,SF.S9 Y X∧s.Bt Y∧s.GF Y u c):=H.split λi x=>u i x-c i
lemma SD.At.dia(h:s.At X u c)(H:In x X)(i:In y X):s.w.S0 (ap u x-ap u y):=by simpa[sub_sub_sub_cancel_right] using(h _ H).sub (h _ i)
lemma SD.At.KB(h:s.At X u c)(H:s.GF Y u c)(j:In x X)(k:In y Y):s.w.I (ap u x-ap u y) 0:=by
 let⟨b,B,i⟩:=h _ j
 apply(H _ k).neg.a7 _ B
 simpa using i.f1
lemma SD.At.sub(h:s.At X u c)(e:SF.S9 Y X):s.At Y u c:=λ_x H=>h _ (H.up e)
lemma SD.GF.sub(h:s.GF X u c)(e:SF.S9 Y X):s.GF Y u c:=λ_x H=>h _ (H.up e)
lemma Qi[Nonempty α]{X}{p:Nat->α->Prop} (h:∀x,In x X->∀ᶠ i in U,p i (x i)):∀ᶠ i in U,∀x∈X i,p i x:=by
 apply Ua
 intro x
 rcases US _ with H|H
 ·exact(h x H).m λ_ e _=>e
 exact H.m λ_ e j=>(e j).elim
lemma SD.At.R7(h:s.At X u c)(n:s.GF Y u c):∃a<0,∀ᶠ i in U,∀x∈X i,∀y∈Y i,x≠y∧∀z∈X i,‖u i x-u i z‖<=s.w.R a i*‖u i x-u i y‖:=by
 let⟨a,D,A⟩:∃a<0,∀ᶠ i in U,∀x∈X i,∀y∈X i,‖u i x-u i y‖<=s.w.R a i:=by
  obtain⟨a,A,k⟩:=SD.uf (p:=λi (j:P1)=>j.1∈X i∧j.2∈X i) (g:=λi j=>u i j.1-u i j.2) (λj H=>h.dia (x:=λi=>(j i).1) (y:=λi=>(j i).2) (H.m λ_ e=>e.1) (H.m λ_ e=>e.2))
  exact⟨a,A,k.m λ_ e x n y o=>e (x,y) ⟨n,o⟩⟩
 let T:a/2<0:=by linarith
 have B:∀ᶠ i in U,∀x∈X i,∀y∈Y i,s.w.R (a/2) i<=‖u i x-u i y‖:=Qi λ_ H=>Qi λ_ k=>h.KB n H k _ T
 refine⟨a/2,T,?_⟩
 filter_upwards[A,B] with i t o
 intro x H y k
 let j:=o _ H _ k
 let S:=s.w.rP (a/2) i
 constructor
 ·intro rfl
  rw[sub_self,norm_zero] at j
  exact S.ng j
 intro z Z
 exact(t x H z Z).t (le_trans (le_of_eq (by rw[←RB,add_halves])) (mul_le_mul_of_nonneg_left j S.le))
lemma SD.VY.rel(w:s.VY f)(hx:s.Bt X)(hy:s.Bt Y) (hu:s.At X (UF f) p)(hu':s.GF Y (UF f) p) (hv:s.At X (QS f) q)(hv':s.GF Y (QS f) q):False:=by
 obtain⟨a,t,L⟩:=hu.R7 hu'
 obtain⟨b,l,S⟩:=hv.R7 hv'
 obtain⟨T,C⟩:=hx.XK hy
 let d:=max a b
 have E:=(let e:=Eventually.of_forall (s.w.rP d);show s.Ban T _ by
  obtain⟨K,n⟩:=KC.AY s.pos
  obtain⟨m,M⟩:=s.Dft (s.HR (max_lt t l)) e K
  obtain⟨c,F,j⟩:=n T m
  filter_upwards[s.ok,s.gen,s.top.e j,e,M c F] with i g I h P o
  exact λf w J k D A=>(h _ _ g I f w J k D _ P A).ng o)
 have Z:∀ᶠ i in U,False:=by
  filter_upwards[w.f8,hx.points,hy.points,L,S,E,C,s.w.pos] with i P A B o D G M O
  refine G _ P _ ?_ M ?_
  ·grind
  intro j n k Q
  obtain⟨n,H⟩:=Fp.1 n
  have hu:=(o _ n _ H).2 _ (Fp.1 Q).1
  have hv:=(D _ n _ H).2 _ (Fp.1 Q).1
  have S {a b:Real}(h:a<=b):s.w.R a i<=s.w.R b i:=by
   rw[SC.RF,SC.RF]
   exact Rx.2 (mul_le_mul_of_nonneg_right h O.le)
  exact⟨hu.t (mul_le_mul_of_nonneg_right (S (le_max_left ..)) (norm_nonneg _)),hv.t (mul_le_mul_of_nonneg_right (S (le_max_right ..)) (norm_nonneg _))⟩
 exact Z.exists.choose_spec
lemma SD.VY.c3(I:s.VY f)(w:s.Bt X)(P:s.Bt Y) (E:s.At X (UF f) p)(Q:s.GF Y (UF f) p) (F:s.At Y (QS f) q)(hv':s.GF X (QS f) q):False:=by
 obtain⟨a,t,J⟩:=E.R7 Q
 obtain⟨b,K,S⟩:=F.R7 hv'
 obtain⟨T,L⟩:=w.XK P
 let d:=max a b
 have l:=s.A2 (s.HR (max_lt t K)) (Eventually.of_forall (s.w.rP d)) T
 have Z:∀ᶠ i in U,False:=by
  filter_upwards[I.f8,w.points,P.points,J,S,l,L,s.w.pos] with i C A B o D G M O
  refine G _ C _ ?_ M ?_
  ·grind
  intro j n k c
  obtain⟨n,H⟩:=Fp.1 n
  have E:=(o _ n _ H).2 _ (Fp.1 c).1
  have F:=(D _ H _ n).2 _ (Fp.1 c).2
  rw[norm_sub_rev _ (QS f i j.1)] at F
  have S {a b:Real}(h:a<=b):s.w.R a i<=s.w.R b i:=by
   rw[SC.RF,SC.RF]
   exact Rx.2 (mul_le_mul_of_nonneg_right h O.le)
  exact⟨E.t (mul_le_mul_of_nonneg_right (S (le_max_left ..)) (norm_nonneg _)),F.t (mul_le_mul_of_nonneg_right (S (le_max_right ..)) (norm_nonneg _))⟩
 exact Z.exists.choose_spec
lemma SD.VY.p3(M:s.VY f)(B:s.Bt X) (C:s.At X (UF f) p)(F:s.At X (QS f) q):False:=by
 obtain⟨Y,D,k⟩:=M.w7 p
 obtain⟨V,n,H,i⟩:=(D.Et (QS f) q).rr (by
  rintro⟨V,n,H,i⟩
  exact M.rel B H C (SD.GF.sub k n) F i)
 obtain⟨W,T,j⟩:=M.w6 q
 rcases T.Et (UF f) p with⟨Z,o,A,w⟩|⟨Z,o,A,w⟩
 ·exact M.c3 A H w (SD.GF.sub k n) i (SD.GF.sub j o)
 exact M.rel B A C w F (SD.GF.sub j o)
lemma SD.VY.Esc(M:s.VY f) p q:∃V,s.Bt V∧s.GF V (UF f) p∧s.GF V (QS f) q:=by
 let⟨X,k,T⟩:=M.w7 p
 rcases k.Et (QS f) q with⟨V,_,t,h⟩|⟨V,j,t,h⟩
 ·let⟨Y,n,i⟩:=M.w6 q
  rcases n.Et (UF f) p with⟨W,_,S,H⟩|⟨W,w,S,H⟩
  ·exact(let a:=S;let b:=H;let c:=h;(by
   obtain⟨V,j,H,i⟩:=(a.Et (QS f) q).rl (by
    rintro⟨V,j,H,i⟩
    exact M.p3 H (b.sub j) i)
   rcases t.Et (UF f) p with⟨W,w,S,k⟩|⟨W,w,S,k⟩
   ·exact M.p3 S k (c.sub w)
   exact M.c3 H S (b.sub j) k (c.sub w) i:False)).elim
  exact⟨W,S,H,SD.GF.sub i w⟩
 exact⟨V,t,SD.GF.sub T j,h⟩
lemma SD.VY.esc(M:s.VY f)(p q:Seq)(_hx:s.Bt X) (C:∀Y,s.Bt Y->∃x,In x Y∧In x X):∃V,SF.S9 V X∧s.Bt V∧s.GF V (UF f) p∧s.GF V (QS f) q:=by
 obtain⟨V,T,t,S⟩:=M.Esc p q
 let W i:=V i∩X i
 have H:SF.S9 W V:=Eventually.of_forall λ_=>FL
 refine⟨W,Eventually.of_forall λ_=>fR,T.HB H ?_,t.sub H,S.sub H⟩
 by_contra n
 have h:s.Bt (λi=>V i\X i):=by
  refine T.HB (Eventually.of_forall λ_=>fS) ?_
  filter_upwards[UN.1 n] with i J
  grind
 obtain⟨x,o,j⟩:=C _ h
 obtain⟨_,J,k⟩:=(o.and j).exists
 exact(mem_sdiff.1 J).2 k
abbrev Rj(X Y:Go):=λi=>X i×ˢ Y i
abbrev A0(x y:Seq):=Wv.jn x y
def Sam(x y z p:Seq):=∀ᶠ i in U,s0 (x i,y i)=s0 (z i,p i)
abbrev SD.rd(s:SD)(u:LB)(x:Seq):=s.w.ev (ap u x)
lemma SD.My.o7(k:s.My J)(u:SF.S9 J (Rj s.A s.A)):∃L,SF.S9 L J∧SF.S9 L (λi=>(s.P i).offDiag)∧s.My L:=by
 let⟨T,o⟩:=k
 let L i:=J i\(s.P i).diag
 let H:∀ᶠ i in U,L i⊆(s.P i).offDiag∧s.n i^2<=2*T*#(L i):=by
  filter_upwards[o,u,s.sub,s.ok,s.top.e (Fg (2*T))] with i h H S p j
  exact Ph.A6 p.basic.s3 (H.t (fp S S)) h j le_rfl
 exact⟨L,Eventually.of_forall λ_=>fS,H.m λ_ e=>e.1,2*T,H.m λ_ e=>e.2⟩
lemma S9.Rj(v:SF.S9 V X)(w:SF.S9 W Y):SF.S9 (SF.Rj V W) (SF.Rj X Y):=(v.and w).m λ_ e=>fp e.1 e.2
lemma In.EU(H:In (A0 x y) (Rj X Y)):In x X∧In y Y:=⟨H.m λ_ e=>(Fp.1 e).1,H.m λ_ e=>(Fp.1 e).2⟩
lemma In.A0(H:In x X)(i:In y Y):In (SF.A0 x y) (Rj X Y):=(H.and i).m λ_ e=>Fp.2 ⟨e.1,e.2⟩
abbrev err(g:Nat->P1->P1->Complex)(x y z p:Seq):Seq:=λi=>g i (x i,y i) (z i,p i)
lemma SD.chc(s:SD) G H (h:∀x y,In (A0 x y) J->∀z p,In (A0 z p) J->Sam x y z p->s.w.S0 (err G x y z p)∨s.w.S0 (err H x y z p)):∃a<0,∀ᶠ i in U,∀j∈J i,∀k∈J i,s0 j=s0 k->‖G i j k‖<=s.w.R a i∨‖H i j k‖<=s.w.R a i:=by
 let R (i:Nat)(q:P1×P1):=q.1∈J i∧q.2∈J i∧s0 q.1=s0 q.2
 let F (i:Nat)(q:P1×P1):=min ‖G i q.1 q.2‖ ‖H i q.1 q.2‖
 let D:∀q:Nat->P1×P1,(∀ᶠ i in U,R i (q i))->s.w.S0 (ap F q):=by
  intro q o
  let u:∀i,‖ap F q i‖=F i (q i):=λi=>Rn (le_min (norm_nonneg _) (norm_nonneg _))
  rcases h (λi=>(q i).1.1) (λi=>(q i).1.2) (o.m λ_ e=>e.1) (λi=>(q i).2.1) (λi=>(q i).2.2) (o.m λ_ e=>e.2.1) (o.m λ_ e=>e.2.2) with n|n
  ·exact n.of_le (Eventually.of_forall λi=>(u i).le.trans (min_le_left ..))
  exact n.of_le (Eventually.of_forall λi=>(u i).le.trans (min_le_right ..))
 let⟨a,A,S⟩:=SD.uf D
 refine⟨a,A,?_⟩
 filter_upwards[S] with i P
 intro j M k O B
 let n:=P (j,k) ⟨M,O,B⟩
 rw[Rn (show 0<=F i (j,k) from le_min (norm_nonneg _) (norm_nonneg _))] at n
 exact min_le_iff.1 n
lemma SD.My.xU(j:s.My J)(M:SF.S9 J (Rj X Y)) (k:SF.S9 X s.A)(n:SF.S9 Y s.A) (h:∀x y,In (A0 x y) J->∀z p,In (A0 z p) J->s.w.S0 (ap u x-ap u z)):∃V,SF.S9 V X∧s.Bt V∧∃c,s.At V u c:=by
 obtain⟨V,y,i,T,H⟩:∃V y,SF.S9 V X∧s.Bt V∧∀x,In x V->In (A0 x y) J:=by
  obtain⟨K,B⟩:=j
  have j:=M.trans ((k.trans s.sub).Rj (n.trans s.sub))
  obtain⟨y,o⟩:=uh (R:=λi y=>s.n i<=K*#(eR (J i) (s.P i) y)) (show ∀ᶠ i in U,∃y,s.n i<=K*#(eR (J i) (s.P i) y) from by
    filter_upwards[s.np,s.ok,j,B] with i G t j D
    obtain⟨y,_,H⟩:=pk t.basic.s3 G j D
    exact⟨y,H⟩)
  let V i:=eR (J i) (s.P i) (y i)
  have H:SF.S9 V X:=M.m λ_ h _ H=>(Fp.1 (h (Fm.1 H).2)).1
  exact⟨V,y,H,⟨H.trans k,K,o⟩,λ_ h=>h.m λ_ e=>(Fm.1 e).2⟩
 obtain⟨z,Z⟩:=T.g4
 exact⟨V,i,T,ap u z,λ_ e=>h _ y (H _ e) z y (H _ Z)⟩
lemma SD.Bd.sub(h:s.Bd u)(k:s.Bd v):s.Bd (u-v):=λ_ e=>(h _ e).sub (k _ e)
lemma SD.Bd.mul(h:s.Bd u)(k:s.Bd v):s.Bd (u*v):=λ_ e=>(h _ e).t3 (k _ e)
lemma SD.At.c2(h:s.At X u c)(B:s.Bd u)(i:SF.S9 X s.A):∀x,In x X->s.rd u x=s.w.ev c:=by
 intro x H
 let U:=B x (H.up i)
 let C:=U.sub (h x H).rt
 rw[sub_sub_cancel] at C
 exact(U.eq C).2 (h x H)
lemma SD.My.aQ(Z:s.My J)(hl:SF.S9 J (Rj X Y))
  (hx:SF.S9 X s.A)(hy:SF.S9 Y s.A)(hu:s.Bd u)(hv:s.Bd v)
  (h:∀x y,In (A0 x y) J->∀z p,In (A0 z p) J->Sam x y z p->s.rd u x+s.rd v y=s.rd u z+s.rd v p∨s.rd u x+s.rd v y=-(s.rd u z+s.rd v p)):∃V,SF.S9 V X∧s.Bt V∧∃c,s.At V u c:=by
 have O:=hl.trans (hx.Rj hy)
 obtain⟨L,t,l,T,A⟩:=Z.o7 O
 let G (i:Nat)(j:P1):=u i j.1+v i j.2
 obtain⟨a,b,C⟩:=s.chc (J:=J) (λi j k=>G i j-G i k) (λi j k=>G i j+G i k)
  (by
   intro x y H z p o d
   obtain⟨F,f⟩:=(H.up O).EU
   obtain⟨g,I⟩:=(o.up O).EU
   have D:=(hu x F).add (hv y f)
   have B:=(hu z g).add (hv p I)
   have M:=h x y H z p o d
   unfold SD.rd at M
   rw[←(hu x F).P3 (hv y f),←(hu z g).P3 (hv p I),←B.o3] at M
   rcases M with M|M
   ·exact Or.inl ((D.eq B).1 M)
   have m:=(D.eq B.neg).1 M
   rw[sub_neg_eq_add] at m
   exact Or.inr m)
 obtain⟨K,_,M⟩:=PU.uH s.pos (T*2)
 have P:∀ᶠ i in U,∃E⊆L i,s.n i^2<=K*#E∧∀j∈E,∀k∈E,‖u i j.1-u i k.1‖<=2*s.w.R a i:=by
  filter_upwards[t,l,A,C,s.ok,s.gen,s.top.e M] with i H o m D Q q W
  obtain⟨V,w,hv,φ,r⟩:=PJ.o8 (J:=L i) (G i) (λj Z k M=>D j (H Z) k (H M))
  have B:=m.t (Nm _ hv)
  rw[←mul_assoc] at B
  obtain⟨E,S,n,hu⟩:=W _ _ Q q (u i) (v i) φ _ (s.w.rP a i) V (w.t o) B r
  exact⟨E,S.t w,n,λ_ e _ e'=>(hu _ e _ e').1⟩
 obtain⟨E,S⟩:=uh P
 have n:s.My E:=⟨K,S.m λ_ e=>e.2.1⟩
 have O:SF.S9 E L:=S.m λ_ e=>e.1
 apply n.xU (O.trans (t.trans hl)) hx hy
 intro x y H z p o
 apply((s.HR b).bm (Oc s.w (2:Real))).of_le
 filter_upwards[H,o,S] with i hi Z O
 simp only[Pi.mul_apply,Rn (mul_nonneg (by norm_num:(0:Real)<=2)
  (s.w.rP a i).le)]
 exact O.2.2 _ hi _ Z
def SD.UO(s:SD)(X:Go)(u:LB):=∀x,In x X->s.w.O (ap u x) 0∧s.w.I (ap u x) 0
lemma SD.UO.ne(h:s.UO X u)(H:In x X):s.rd u x≠0:=(h _ H).2.n3 (h _ H).1
lemma SD.My.product(hj:s.My J)(hl:SF.S9 J (Rj X Y)) (hx:SF.S9 X s.A)(hy:SF.S9 Y s.A)(hu:s.UO X u)(hv:s.UO Y v) (h:∀x y,In (A0 x y) J->∀z p,In (A0 z p) J->Sam x y z p->s.rd u x*s.rd v y=s.rd u z*s.rd v p∨(s.rd u x*s.rd v y)*(s.rd u z*s.rd v p)=1):∃V,SF.S9 V X∧s.Bt V∧∃c,s.At V u c:=by
 obtain⟨L,t,A,T,b⟩:=hj.o7 (hl.trans (hx.Rj hy))
 let G (i:Nat)(j:P1):=u i j.1*v i j.2
 obtain⟨a,C,d⟩:=s.chc (J:=J) (λi j k=>G i j/G i k-1) (λi j k=>G i j*G i k-1) (by
   intro x y H z p o F
   obtain⟨f,I⟩:=(H.up hl).EU
   obtain⟨Z,S⟩:=(o.up hl).EU
   have B:=(hu x f).1.t3 (hv y I).1
   have M:=(hu z Z).1.t3 (hv p S).1
   have m:=mul_ne_zero (hu.ne Z) (hv.ne S)
   have D:=h x y H z p o F
   unfold SD.rd at D m
   rw[←(hu x f).1.product (hv y I).1,←(hu z Z).1.product (hv p S).1] at D
   rw[←(hu z Z).1.product (hv p S).1] at m
   have b:s.w.O (1:Seq) 0:=Oc s.w (1:Complex)
   rcases D with D|D
   ·have P:=SC.uO m
    left
    refine((B.qB P).eq b).1 ?_
    rw[B.DVD M P,D,div_self m,s.w.vo]
   right
   refine((B.t3 M).eq b).1 ?_
   rw[B.product M,D,s.w.vo])
 obtain⟨K,_,D⟩:=PU.uH s.pos (50*T)
 have Q:∀ᶠ i in U,∃E⊆L i,s.n i^2<=K*#E∧∀j∈E,∀k∈E,‖u i j.1-u i k.1‖<=24*s.w.R a i*‖u i k.1‖:=by
  filter_upwards[t,A,b,d,s.ok,s.gen,s.np,s.top.e D,(s.HR C).lt (show(0:Real)<1/100 by norm_num)] with i H o P B q W w r n
  rw[Rn (s.w.rP a i).le] at n
  obtain⟨E,hE,hm,hu⟩:=Tid.product (g:=u i) (l:=v i) (r _ _ q W) w o P (s.w.rP a i)
   n.le (λj hj k D=>B j (H hj) k (H D))
  exact⟨E,hE,hm,λ_ e _ e'=>(hu _ e _ e').1⟩
 obtain⟨E,hE⟩:=uh Q
 have hm:s.My E:=⟨K,hE.m λ_ e=>e.2.1⟩
 have he:SF.S9 E (Rj X Y):=(show SF.S9 E L from hE.m λ_ e=>e.1).trans (t.trans hl)
 apply hm.xU he hx hy
 intro x y H z p o
 have hb:=(hu _ (o.up he).EU.1).1.of_le
  (Eventually.of_forall λ_=>(norm_norm _).le)
 apply(((s.HR C).bm (Oc s.w (24:Real))).mul hb).of_le
 filter_upwards[H,o,hE] with i m hj he
 rw[Pi.mul_apply,Pi.mul_apply,Rn (mul_nonneg (mul_nonneg
  (by norm_num:(0:Real)<=24) (s.w.rP a i).le) (norm_nonneg _))]
 exact he.2.2 _ m _ hj
end
end NY.SF
end
end

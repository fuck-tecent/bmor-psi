import Mathlib
import Conjectures.Erdos.P98.Part1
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
open Finset MvPolynomial
open scoped Classical
namespace NY.GK
section
variable{D:Nat}{F p:P2}{o v w u h:V}{T:Finset Real}{W:Real->V}
section
namespace cH
variable(J:cH)
abbrev fnb(f:B0 J.F D)(b:SW v u J.vQ) (L:Fan J.F D o v T W)(g:aG o v J.H≠0) (n:aG o v (J.snd v u)≠0)(l:aG o v (J.th v v u)=0):=by
 let e:aG o v (J.ben v u)=0:=J.Je f b L g n (J.Bb f v (J.Bb f v (J.Tb f v u u))) (by omega) (λt _ _ _ B d M i j=>let m:=AG L.bC t;let p:=AG l t;by
    rw[←J.xV m M p]
    exact J.kO m B.1 (J.xO f d i B) ((J.xS m M).trans_ne j) ((J.xh m M).t (EA p)))
 simp only[ben,th,J.Os L.bC] at e
 exact qI g (k:=3) e
end cH
end
end
section
variable{D:Nat}{o v w u h:V}{T:Finset Real}{W:Real->V}
section
def Pb v(S:Finset Real)(W:Real->V):=∃x:V,x 0=0∧∀t∈S,∃l a:Real,l≠0∧l•W t=x+a•v
def QB v(S:Finset Real)(W:Real->V):=∃x y:V,x 0=0∧y 0=0∧∃A B C:Real,∀t∈S,∃l:Real,l≠0∧l•W t=x+(-(A*t^2+B*t+C)/2)•v+t•y
namespace cH
variable(J:cH)
lemma Jg(V:aG o v J.F=0)(W:aG o w J.F=0) {a b:Real}(e:w=u+a•v+b•J.vQ):eval o (J.f0 u)=b*eval o J.H:=by
 let H:=EA (J.AO W)
 simp[e,Kr,Ai,Bv,map_add,map_mul,map_neg,eval_C,EA (J.AO V)] at H
 linear_combination H
lemma q0(n:B0 J.F D)(F:SW v u J.vQ) (M:Fan J.F D o v T W)(i:aG o v J.H≠0) (E:u 0=0)(V:J.vQ 0=0) (hi:aG o v (J.f0 u)=Polynomial.X*aG o v J.H):∃S⊆T,#T<=#S+D∧QB v S W:=by
 obtain⟨k,p⟩:aG o v (J.snd v u)=(aG o v J.H)^3∧aG o v (J.th v v u)=0:=by
  have F:aG o v (J.snd v u)=(aG o v J.H)^3:=by
   rw[snd,J.Os M.bC,hi,dd,PM,Polynomial.derivative_X,cO];ring
  refine⟨F,?_⟩
  rw[th,J.Os M.bC,F]
  simpa[one_mul,zero_mul] using XA _ 3 1
 obtain⟨a,b,c,q⟩:=J.fnb n F M i (k.trans_ne (pow_ne_zero 3 i)) p
 obtain⟨S,B,e,K⟩:=yg (J.Hb n) i T
 refine⟨S,B,e,u,J.vQ,E,V,a,b,c,?_⟩
 intro t f
 have m:=B f
 have A:=AG M.bC t
 obtain⟨r,s,l,L,g⟩:=J.Nk F A (K t f) (w:=W t) ⟨(M.BY t m).1,M.o1 t m⟩
 have C:=((M.BY t m).s5 L).1
 have h:=J.Jg A C g
 rw[←Ev,hi,Pm,PX,Ev] at h
 have j:t=s:=mul_right_cancel₀ (K t f) h
 have d:eval (o+t•v) (J.snd u u)+2*r*eval (o+t•v) (J.snd v u)=0:=by
  have H:=EA (J.a5 C)
  rw[show(l•W t)=(1:Real)•u+r•v+s•J.vQ by simpa only[one_smul] using g,J.SND,J.XJ u v] at H
  simp only[map_add,map_mul,map_pow,map_ofNat,eval_C,EA (J.a5 A)] at H
  linear_combination H
 simp only[←Ev,q,k,Pm,Polynomial.eval_add,Polynomial.eval_pow,PE,PX] at d
 have x:r=-(a*t^2+b*t+c)/2:=by
  have H:=K t f
  rw[←Ev] at H
  apply mul_right_cancel₀ (pow_ne_zero 3 H)
  linear_combination d/2
 exact⟨l,L,by rw[g,←j,x]⟩
lemma dtc(f:B0 J.F D)(y:SW v u J.vQ) (M:Fan J.F D o v T W)(i:aG o v J.H≠0) (Y:u 0=0)(V:J.vQ 0=0):∃S⊆T,#T<=#S+D∧(Pb v S W∨QB v S W):=by
 by_cases A:aG o v (J.snd v u)=0
 ·let⟨S,B,d,h⟩:=(by
  rw[snd,J.Os M.bC] at A
  obtain⟨c,C⟩:=DA i A
  rw[pow_one] at C
  obtain⟨S,B,e,E⟩:=yg (J.Hb f) i T
  refine⟨S,B,e,u+c•J.vQ,by simp[Y,V],?_⟩
  intro t f
  have m:=B f
  have F:=AG M.bC t
  obtain⟨a,b,l,L,g⟩:=J.Nk y F (E t f) (w:=W t) ⟨(M.BY t m).1,M.o1 t m⟩
  have h:=J.Jg F ((M.BY t m).s5 L).1 g
  rw[←Ev,C,Pm,PE,Ev] at h
  grind:∃S⊆T,#T<=#S+D∧Pb v S W)
  exact⟨S,B,d,Or.inl h⟩
 let⟨a,b,c,e,j,g,G⟩:∃a b c e:Real,a*e-b*c≠0∧let K:cH:=⟨J.F,c•u+a•J.vQ⟩
    aG o v K.H≠0∧aG o v (K.f0 (e•u+b•J.vQ))=Polynomial.X*aG o v K.H:=by
  obtain⟨a,b,c,e,t,g,d⟩:=J.kz f y M i A
  refine⟨a,b,c,e,t,?_⟩
  let K:cH:=⟨J.F,c•u+a•J.vQ⟩
  have k:aG o v K.H=Polynomial.C a*aG o v J.H-Polynomial.C c*aG o v (J.f0 u):=by
   simp only[K,H,f0,D7,dJ,map_mul,map_add,map_neg,VC]
   ring
  change aG o v K.H≠0∧_
  refine⟨k.trans_ne d,?_⟩
  change aG o v (J.f0 (e•u+b•J.vQ))=Polynomial.X*aG o v K.H
  rw[k,←g,J.Kr,J.Ai,J.Ai,J.Bv,map_add,map_mul,map_mul,VC,VC,map_neg]
  ring
 let K:cH:=⟨J.F,c•u+a•J.vQ⟩
 obtain⟨S,B,d,h⟩:=K.q0 f (by
  intro x
  obtain⟨r,s,t,rfl⟩:=y x
  let l:=(s*a-t*c)/(a*e-b*c)
  let m:=(t*e-s*b)/(a*e-b*c)
  have H:l*e+m*c=s:=by
   unfold l m
   rw[div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff j]
   ring
  have d:l*b+m*a=t:=by
   unfold l m
   rw[div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff j]
   ring
  refine⟨r,l,m,?_⟩
  calc
   _=r•v+(l*e+m*c)•u+(l*b+m*a)•J.vQ:=by rw[H,d]
   _=_:=by module) M g
  (by simp[Y,V]) (by simp[K,Y,V]) G
 exact⟨S,B,d,Or.inr h⟩
end cH
end
end
section
variable{m:Nat}
section
abbrev B2 m:=Fin 3->Fin (m+1)
def E1(a:B2 m):=eF.symm (λi=>(a i).1)
lemma Ej:fI (E1 (m:=m)):=by
 intro a b h
 exact funext λi=>iX (congrFun (eF.symm.injective h) i)
lemma dW i(n:Nat):B0 (X i^n) n:=by induction n with
 |zero=>simpa using B0.c2 1
 |succ n ih=>rw[pow_succ];exact ih.mul (.c6 i)
lemma xN(a:B2 m) r:B0 (monomial (E1 a) r) (3*m):=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_three]
 simp only[E1,Finsupp.equivFunOnFinite_symm_apply_apply]
 exact((((dW 0 (a 0)).mul (dW 1 (a 1))).mul (dW 2 (a 2))).s5 r).mono (by omega)
lemma B0.sum{ι}(s:_)(f:ι->P2) (h:∀i,B0 (f i) m):B0 (∑i∈s,f i) m:=by induction s using iO with
 |empty=>rw[sum_empty];exact .zero _
 |@insert i s hi ih=>rw[FH hi];exact(h i).add ih
variable{ι:Type*}{L:Finset ι}
lemma gI(P Q:ι->V)(s3:#L*(3*m+1)<(m+1)^3):∃F:P2,F≠0∧B0 F (3*m)∧∀i∈L,aG (P i) (Q i) F=0:=by
 let R:=↥L×Fin (3*m+1)
 let x:R->V:=λt=>P t.1+((t.2.1:Real)•Q t.1)
 let f:B2 m->R->Real:=λa t=>eval (x t) (monomial (E1 a) 1)
 have n:¬LinearIndependent Real f:=by
  intro T
  have S:=T.fintype_card_le_finrank
  rw[Module.finrank_pi] at S
  simp only[B2,nY,Fy,R,cP,cC] at S
  exact s3.ng S
 obtain⟨g,s,a,A⟩:=ny.1 n
 let F:P2:=∑b:B2 m,monomial (E1 b) (g b)
 have B:B0 F (3*m):=B0.sum _ _ (λb=>xN b (g b))
 have H:F≠0:=by
  intro h
  have e:=congrArg (λq:P2=>q.coeff (E1 a)) h
  simp only[F,coeff_sum,coeff_monomial,Ej.eq_iff,MvPolynomial.coeff_zero,Finsupp.coe_zero,Pi.zero_apply] at e
  exact A (by simpa using e)
 refine⟨F,H,B,?_⟩
 intro i T
 refine Pz _ (f:=λt:Fin (3*m+1)=>(t.1:Real)) ?_ ?_ ?_
 ·intro j k e
  exact iX (Ni e)
 ·intro t
  rw[Ev]
  simpa only[F,map_sum,eval_monomial,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,f,x,one_mul] using(congrFun s (⟨i,T⟩,t))
 ·rw[Fy]
  exact Nu (B.Ug _ _)
def eJ:V:=![0,1,0]
def eK:V:=![0,0,1]
lemma JK{v}(V:v 0=1):SW v eJ eK:=by
 intro x
 refine⟨x 0,x 1-x 0*v 1,x 2-x 0*v 2,?_⟩
 ext i
 simp
 fin_cases i
 ·change x 0=x 0*v 0+_*(0:Real)+_*(0:Real)
  rw[V];ring
 ·change x 1=x 0*v 1+(x 1-x 0*v 1)*1+(x 2-x 0*v 2)*0
  ring
 ·change x 2=x 0*v 2+(x 1-x 0*v 1)*0+(x 2-x 0*v 2)*1
  ring
lemma zt{o v}{F} (V:v 0=1)(h:aG o v F=0)(H:d eJ F=0)(e:d eK F=0):F=0:=by
 apply Mv
 intro x
 let⟨a,b,c,X⟩:=JK V (x-o)
 let y:=o+a•v
 let w:=b•eJ+c•eK
 let W:d w F=0:=by
  unfold w
  rw[D7,dJ,dJ,H,e];ring
 let z:Pd (aG y w F)=0:=by
  rw[←Zl,W,map_zero]
 have t:x=y+(1:Real)•w:=by
  unfold y w
  rw[one_smul,←sub_add_cancel x o,X];abel
 have f:eval x F=eval (o+a•v) F:=by
  change eval x F=eval y F
  have f:=Ev y w F 0
  rw[zero_smul,add_zero] at f
  rw[t,←Ev,←f,(PC z),PE,PE]
 rw[f,AZ.1 h,map_zero]
lemma JI(P Q:ι->V)(q:L.Nonempty) (M:∀i∈L,Q i 0=1)(s3:#L*(3*m+1)<(m+1)^3):∃(J:cH)(D:Nat)(u:V)(i:ι),i∈L∧D<=3*m∧B0 J.F D∧(∀j∈L,aG (P j) (Q j) J.F=0)∧SW (Q i) u J.vQ∧u 0=0∧J.vQ 0=0∧aG (P i) (Q i) J.H≠0:=by
 have f:∃n,(λn=>∃F:P2,F≠0∧B0 F n∧∀j∈L,aG (P j) (Q j) F=0) n:=⟨3*m,gI P Q s3⟩
 let D:=tN f
 have k:=af f (gI P Q s3)
 let⟨F,b,B,l⟩:=tf f
 let⟨T,a⟩:=q
 have hp:0<D:=by
  by_contra! h
  have g:=B.mono h
  obtain⟨c,rfl⟩:=g.zd
  have e:=l T a
  rw[VC,Polynomial.C_eq_zero] at e
  exact b (by rw[e,map_zero])
 have o:∀w,d w F≠0->∃j∈L,aG (P j) (Q j) (d w F)≠0:=by
  intro w t
  by_contra! H
  exact aT f (by omega) ⟨_,t,B.drv w,H⟩
 by_cases h:d eK F=0
 ·have r:=λp=>b (zt (M T a) (l T a) p h)
  obtain⟨i,S,e⟩:=o _ r
  exact⟨⟨F,eJ⟩,D,eK,i,S,k,B,l,(by
   intro x
   obtain⟨a,b,c,e⟩:=JK (M i S) x
   exact⟨a,c,b,by rw[e];abel⟩),rfl,rfl,e⟩
 ·obtain⟨i,S,e⟩:=o _ h
  exact⟨⟨F,eK⟩,D,eJ,i,S,k,B,l,JK (M i S),rfl,rfl,e⟩
end
end
end NY.GK
end
section
open Finset MvPolynomial
open scoped Classical
namespace NY.SK
open NY.GK
variable{A B S T U:Finset V}{W:Finset (Finset V)}{m:Nat}{p q:P2}
lemma zQ(P:Bl W)(M:#W<(m+1)^3):∃p:P2,p≠0∧B0 p (3*m)∧BS W (λx=>eval x p):=by
 let I:=Fin (#W+1)
 let e:Ft I<=Ft (B2 m):=by
  simpa[I,B2,nY] using M
 let⟨j⟩:=Function.Embedding.nonempty_of_card_le e
 let g (i:I):=E1 (j i)
 let G:fI g:=Ej.comp j.injective
 let a (x:V)(i:I):=eval x (monomial (g i) 1)
 let F (x:V):ow #W:=
  {toFun:=λv=>∑i:I,v i*a x i
   map_add':=λv w=>by simp[Pi.add_apply,add_mul,Fd]
   map_smul':=λc v=>by simp[fm,mul_assoc]}
 let⟨v,q,b⟩:=XM F rfl P
 let f:=∑i:I,monomial (g i) (v i)
 refine⟨f,?_,B0.sum _ _ (λi=>xN (j i) (v i)),?_⟩
 ·intro h
  apply q
  ext i
  let H:=congrArg (λq:P2=>q.coeff (g i)) h
  simp only[f,coeff_sum,coeff_monomial,G.eq_iff,MvPolynomial.coeff_zero,Finsupp.coe_zero,Pi.zero_apply] at H
  rw[sum_eq_single i (λj _ J=>by simp[J]) (by simp)] at H
  simpa using H
 let heq:=by
  funext x
  change eval x f=∑i:I,v i*a x i
  simp[f,map_sum,eval_monomial,a]
 rw[heq]
 exact b
section
structure ZC(A:Finset V)(W:Finset (Finset V))(p:P2)(N:Nat):Prop where
 Kw:#W<=N
 s6:∀B∈W,#B*N<=#A sub:∀B∈W,B⊆A
 clear:∀x∈bC W,eval x p≠0
 xv:∀x∈A,eval x p≠0->x∈bC W
 sep:∀B∈W,∀T∈W,B≠T->∀(o v:V)(a b:Real),a<=b-> o+a•v∈B->o+b•v∈T->∃t∈SO a b,eval (o+t•v) p=0
variable{N:Nat}
def p9(q:P2)(B:Finset V):Finset (Finset V):={B.filter (λx=>0<eval x q),B.filter (λx=>eval x q<0)}
lemma pW(a:BS W (λx=>eval x q))(b:B∈W)(h:T∈p9 q B):2*#T<=#B∧T⊆B∧∀x∈T,eval x q≠0:=by
 let H:=a B b
 simp[p9,fG] at h
 rcases h with rfl|rfl
 ·grind
 ·grind
lemma ZC.step(h:ZC A W p N)(g:BS W (λx=>eval x q)):ZC A (W.biUnion (p9 q)) (p*q) (2*N) where
 Kw:=calc
  _<=∑B∈W,#(p9 q B):=fB
  _<=∑ _B∈W,2:=Fs λB _=>by
   unfold p9
   exact(cL ..).t (by simp)
  _<=2*N:=by simpa[mul_comm] using Nl 2 h.Kw
 s6:=by
  intro T c
  obtain⟨B,H,d⟩:=Fb.1 c
  rw[←mul_assoc,mul_comm _ 2]
  exact(Nl N (pW g H d).1).t (h.s6 B H)
 sub:=by
  intro T c
  obtain⟨B,H,d⟩:=Fb.1 c
  exact(pW g H d).2.1.t (h.sub B H)
 clear:=by
  intro x X
  let⟨T,c,X⟩:=bS.1 X
  let⟨B,H,d⟩:=Fb.1 c
  let⟨_,J,n⟩:=pW g H d
  rw[map_mul]
  exact mul_ne_zero (h.clear _ (bS.2 ⟨B,H,J X⟩)) (n x X)
 xv:=by
  intro x X n
  rw[map_mul,mul_ne_zero_iff] at n
  obtain⟨B,H,i⟩:=bS.1 (h.xv x X n.1)
  apply bS.2
  rcases lt_or_gt_of_ne n.2 with e|e
  ·exact⟨B.filter (λy=>eval y q<0),Fb.2 ⟨B,H,by simp[p9]⟩,Fm.2 ⟨i,e⟩⟩
  exact⟨B.filter (λy=>0<eval y q),Fb.2 ⟨B,H,by simp[p9]⟩,Fm.2 ⟨i,e⟩⟩
 sep:=by
  intro T c U K n o v a b f r w
  let⟨B,H,d⟩:=Fb.1 c
  let⟨S,s,u⟩:=Fb.1 K
  by_cases k:B=S
  ·subst S
   let⟨t,c,e⟩:∃t∈SO a b,eval (o+t•v) q=0:=by
    have L:Continuous (λt:Real=>eval (o+t•v) q):=by
     simp_rw [←Ev]
     exact(aG o v q).continuous
    simp only[p9,fN,fG] at d u
    rcases d with rfl|rfl<;>rcases u with rfl|rfl
    ·exact(n rfl).elim
    ·exact intermediate_value_Ioo' f L.continuousOn ⟨(Fm.1 w).2,(Fm.1 r).2⟩
    ·exact intermediate_value_Ioo f L.continuousOn ⟨(Fm.1 r).2,(Fm.1 w).2⟩
    ·exact(n rfl).elim
   exact⟨t,c,by rw[map_mul,e,mul_zero]⟩
  let j:=(pW g H d).2.1 r
  obtain⟨t,c,e⟩:=h.sep B H S s k o v a b f j ((pW g s u).2.1 w)
  exact⟨t,c,by rw[map_mul,e,zero_mul]⟩
abbrev ZC.D3(h:ZC A W p N)(M:N<(m+1)^3):=show ∃(q:P2)(U:Finset (Finset V)),q≠0∧_∧ZC A U (p*q) (2*N) by
 let⟨q,e,b,H⟩:=zQ (by
  intro B b T a n
  refine FD.2 ?_
  intro x X y
  obtain⟨t,H,_⟩:=h.sep _ b _ a n x 0 0 0 le_rfl (by simpa) (by simpa)
  exact lt_asymm H.1 H.2:Bl W) (h.Kw.tl M)
 exact⟨q,_,e,b,h.step H⟩
end
section
lemma Par(A:Finset V)(r:Nat):∃(W:Finset (Finset V))(p:P2),ZC A W p ((2^r)^3)∧p≠0∧B0 p (18*2^r):=by induction r with
 |zero=>
  refine⟨{A},1,?_,one_ne_zero,?_⟩
  ·constructor<;>simp
  ·simpa using(B0.c2 1).mono (by simp)
 |succ r ih=>
  let⟨W,p,h,n,P⟩:=ih
  let m:=2^r
  let C:2*(2*m^3)<(2*m+1)^3:=by grind
  let⟨a,X,j,f,H⟩:=h.D3 (m:=2*m) (show m^3<(2*m+1)^3 from by omega)
  let⟨b,Y,k,g,d⟩:=H.D3 (m:=2*m) (show 2*m^3<(2*m+1)^3 from by omega)
  let⟨c,Z,C,i,e⟩:=d.D3 C
  rw[pow_succ 2 r,show(2^r*2)^3=2*(2*(2*(2^r)^3)) by ring]
  exact⟨Z,_,e,mul_ne_zero (mul_ne_zero (mul_ne_zero n j) k) C,(((P.mul f).mul g).mul i).mono (by unfold m;omega)⟩
def vH o v(B:Finset V):=∃t:Real,o+t•v∈B
variable{N:Nat}
lemma ZC.wU(h:ZC A W p N)(P:B0 p m)(o v:V):#(W.filter (vH o v))<=m+1:=by
 let R:=(aG o v p).roots.toFinset
 let r:=(Mt _).t ((Pc _).t (P.Ug o v))
 let H:=W.filter (vH o v)
 choose! f hf using show ∀B∈H,∃t:Real,o+t•v∈B from λ_ c=>(Fm.1 c).2
 let j (B):=#(R.filter (λt=>t<f B))
 let i (B)(c:B∈H)(T)(d:T∈H)(n:B≠T)(k:f B<=f T):j B<j T:=by
  let b:=(Fm.1 c).1
  let g:=(Fm.1 d).1
  let q:=λa=>h.clear _ (bS.2 ⟨B,b,hf B c⟩) (AZ.1 a _)
  let⟨t,K,a⟩:=h.sep _ b _ g n o v _ _ k (hf B c) (hf T d)
  apply card_lt_card
  apply(ssubset_iff_of_subset (λx X=>Fm.2 ⟨(Fm.1 X).1,lt_of_lt_of_le (Fm.1 X).2 k⟩)).2
  let M:=MF.2 ((PR q).2 (show(aG o v p).eval t=0 by rw[Ev,a]))
  exact⟨t,Fm.2 ⟨M,K.2⟩,λe=>lt_asymm K.1 (Fm.1 e).2⟩
 rw[←cr (m+1)]
 refine Fl j (λB _=>FR.2 (Nu ((FF ..).t r))) ?_
 intro B b T g a
 by_contra d
 rcases le_total (f B) (f T) with l|l
 ·exact(i B b T g d l).ne a
 exact(i T g B b (Ne.symm d) l).ne a.s
variable{ι:Type*}
def Tu(P Q:ι->V)(L:Finset ι) B:=L.filter λi=>vH (P i) (Q i) B
lemma ZC.bd(h:ZC A W p N)(H:B0 p m) P Q (L:Finset ι):∑B∈W,#(Tu P Q L B)<=#L*(m+1):=by
 simp only[Tu,fF]
 rw[fT]
 simpa only[FN,smul_eq_mul] using Fs (s:=L) (λi _=>show(∑B∈W,if vH (P i) (Q i) B then 1 else 0)<=m+1 by
   rw[←fF];exact h.wU H ..)
end
section
variable{ι:Type*}{L J:Finset ι}{P Q:ι->V}{k:Nat}
def tH(P Q:ι->V) x i:=∃t:Real,x=P i+t•Q i
def star P Q(L:Finset ι) x:=L.filter (tH P Q x)
def OD(P Q:_)(L:Finset ι):=∀x:V,∀i∈star P Q L x,∀j∈star P Q L x,∀k∈star P Q L x,i≠j->i≠k->j≠k->SW (Q i) (Q j) (Q k)
lemma OD.sub(h:OD P Q L)(s:J⊆L):OD P Q J:=λx i hi j H k K=>h x i (ff _ s hi) j (ff _ s H) k (ff _ s K)
lemma ons(h:OD P Q L)(u:B0 p m)(n:p≠0)
  (c:∀x∈A,eval x p=0):∑x∈A,(#(star P Q L x)-2)<=#L*m:=by
 induction m generalizing A p L with
 | zero=>
  obtain⟨a,e⟩:=u.zd
  have H:A=∅:=by
   by_contra d
   obtain⟨x,X⟩:=nonempty_iff_ne_empty.2 d
   have k:=c x X
   rw[e,eval_C] at k
   exact n (by rw[e,k,map_zero])
  simp[H]
 | succ m ih=>
  rcases A.eN with b|b
  ·simp[b]
  obtain⟨x,X⟩:=b
  obtain⟨w,T⟩:∃w:V,d w p≠0:=by
   by_contra! h
   apply n
   apply Mv
   intro y
   have z:Pd (aG x (y-x) p)=0:=by
    rw[←Zl,h,map_zero]
   have S:=PC z
   have H:(aG x (y-x) p).eval 1=(aG x (y-x) p).eval 0:=by
    rw[S,PE,PE]
   simpa[Ev,(c x X)] using H
  let s (i:ι):=aG (P i) (Q i) p=0
  let J:=L.filter s
  let K:=L.filter (λi=>¬s i)
  let B:=A.filter λx=>2<#(star P Q J x)
  have f:∑x∈A,#(star P Q K x)<=#K*(m+1):=(let l:=m+1;let q:∀i∈K,aG (P i) (Q i) p≠0:=(λi hi=>(Fm.1 hi).2);by
    simp only[star,fF]
    rw[fT]
    suffices ∀i∈K,(∑x∈A,if tH P Q x i then 1 else 0)<=l by
     simpa using Fs this
    intro i hi
    rw[←fF]
    let g:=aG (P i) (Q i) p
    let R:=g.roots.toFinset
    have r:#R<=l:=(Mt _).t ((Pc _).t (u.Ug _ _))
    refine le_trans (Fc (t:=R.image λt=>P i+t•Q i) ?_) (fl.trans r)
    intro x X
    obtain⟨h,t,rfl⟩:=Fm.1 X
    exact Fi.2 ⟨t,MF.2 ((PR (q i hi)).2
      (show g.eval t=0 by rw[show g=_ from rfl,Ev,c _ h])),rfl⟩)
  have j:∑ x∈B,(#(star P Q J x)-2)<=#J*m:=ih (h.sub (Ff ..)) (u.drv w) T (λy Y=>(let q:∀i∈(filter s L),aG (P i) (Q i) p=0:=(λi hi=>(Fm.1 hi).2);by
     have zero (i)(hi:i∈star P Q (filter s L) y):eval y (d (Q i) p)=0:=by
      obtain⟨n,t,g⟩:=Fm.1 hi
      rw[g]
      exact AZ.1 (zD (q i n)) t
     obtain⟨i,j,k,hi,l,K,H,e,f⟩:=fw.1 ((Fm.1 Y).2)
     obtain⟨a,b,c,g⟩:=(h.sub (Ff ..)) y i hi j l k K H e f w
     rw[g,D7,D7,dJ,dJ,dJ]
     simp only[map_add,map_mul,zero i hi,zero j l,zero k K,mul_zero,add_zero]))
  have C (y:V):#(star P Q J y)+#(star P Q K y)=#(star P Q L y):=by
   simp only[star,J,K,fF]
   exact sF _ _ _
  have S:#J+#K=#L:=FA _
  calc
   _<=∑ y∈A,((if 2<#(star P Q J y) then #(star P Q J y)-2 else 0)+#(star P Q K y)):=Fs λy _=>by rw[←C];split<;>omega
   _<=#J*m+#K*(m+1):=by
     rw[Fd,←sf]
     exact Na j f
   _<=#L*(m+1):=by rw[←S,add_mul];gcongr;omega
def Uq(P Q:_)(L:Finset ι):=∀i∈L,∀j∈L,i≠j->∀x y,tH P Q x i->tH P Q x j-> tH P Q y i->tH P Q y j->x=y
lemma Gp(A:Finset V):∃X:ow 2,SI X (A:Set V):=by
 let W:=((A×ˢ A).image λt=>t.1-t.2).erase 0
 let⟨X,H,_⟩:=A3 (d:=2) W (λ_ j=>(fE.1 j).1) 0 1 zero_lt_one
 refine⟨X,?_⟩
 intro x h y Y e
 by_contra n
 let j:x-y∈W:=fE.2 ⟨sub_ne_zero.2 n,Fi.2 ⟨(x,y),Fp.2 ⟨h,Y⟩,rfl⟩⟩
 exact H _ j (by rw[map_sub,e,sub_self])
def LX(P Q:ι->V)(X:ow 2) t i:=P i+((t-X (P i))/X (Q i))•Q i
lemma xX P Q X t(i:ι):tH P Q (LX P Q X t i) i:=⟨_,rfl⟩
lemma wX{x}{i}{X}(H:X (Q i)≠0)(h:tH P Q x i):LX P Q X (X x) i=x:=by
 obtain⟨t,rfl⟩:=h
 simp[LX,map_smul,smul_eq_mul,add_sub_cancel_left,mul_div_cancel_right₀ _ H]
end
end NY.SK
end
section
open Finset
open scoped Classical
namespace NY.Sw
section
variable{ι:Type*}
section
structure ED(ι:Type*) where
 a:ι->Nat
 b:ι->Nat
namespace ED
variable(d:ED ι)
def SPN i e:=d.a e<=i∧i<=d.b e
def End i e:=d.a e=i∨d.b e=i
def InG i e:=d.a e<=i∧i<d.b e
def VY(E:Finset ι) n:=∀e∈E,d.a e<d.b e∧d.b e<n
def YF(E:Finset ι):=∀e∈E,∀f∈E,d.a e=d.a f->d.b e=d.b f->e=f
def Dr(E:Finset ι)(F:Nat->ι->Real):=∀i,∀e∈E,∀f∈E,d.SPN i e->d.SPN i f->e≠f-> (F i e=F i f↔d.End i e∧d.End i f)
def Ly(E:Finset ι) i:=E.filter (d.InG i)
@[simp] lemma my{E}{i}{e}:e∈d.Ly E i↔e∈E∧d.a e<=i∧i<d.b e:=Fm
def ZF(F:Nat->ι->Real) i e f:=F i e<F i f∧F (i+1) f<F (i+1) e
def C5 E F i:=((d.Ly E i)×ˢ (d.Ly E i)).filter λp=>ZF F i p.1 p.2
def cT E F n:=∑i∈range n,#(d.C5 E F i)
@[simp] lemma MJ{E}{F}{i}{e f}:(e,f)∈d.C5 E F i↔e∈d.Ly E i∧f∈d.Ly E i∧ZF F i e f:=by simp[C5,Fm,Fp,and_assoc]
def CK E F:=∀i,∀e∈d.Ly E i,∀f∈d.Ly E i,¬ZF F i e f
def h3(F:Nat->ι->Real) i e:=F i e+F (i+1) e
variable{d}{E:Finset ι}{F:Nat->ι->Real}{i n:Nat}{e f:ι}
lemma VY.sub{T}(h:d.VY E n)(s:T⊆E):d.VY T n:=λe H=>h e (s H)
lemma Dr.sub{T}(h:d.Dr E F)(s:T⊆E):d.Dr T F:=λj e H f hf=>h j e (s H) f (s hf)
lemma YF.sub{T}(h:d.YF E)(s:T⊆E):d.YF T:=λe H f hf=>h e (s H) f (s hf)
lemma CK.o6(h:d.CK E F)(H:e∈d.Ly E i)(p:f∈d.Ly E i) (l:h3 F i e<=h3 F i f):F i e<=F i f∧F (i+1) e<=F (i+1) f:=by
 let a:=h i f p e H
 unfold h3 at l
 constructor
 ·by_contra! t
  exact a ⟨t,by linarith⟩
 ·by_contra! t
  exact(h i e H f p) ⟨by linarith,t⟩
abbrev Hj(S:d.YF E)(D:d.Dr E F)(h:d.CK E F):=show SI (h3 F i) _ by
 intro e H f T heq
 by_contra a
 let⟨b,c⟩:=h.o6 H T heq.le
 let⟨g,j⟩:=h.o6 T H heq.ge
 let⟨H,A,B⟩:=d.my.1 H
 let⟨T,t,m⟩:=d.my.1 T
 let k:=(D i e H f T ⟨A,B.le⟩ ⟨t,m.le⟩ a).1 (le_antisymm b g)
 let l:=(D (i+1) e H f T ⟨by omega,B⟩ ⟨by omega,m⟩ a).1 (le_antisymm c j)
 unfold End at k l
 exact a (S e H f T (by omega) (by omega))
end ED
end
section
def Nx(S:Finset ι)(f:ι->Real):=(S×ˢ S).filter λz=>f z.1<f z.2∧∀t∈S,f z.1<f t->f z.2<=f t
def bO(a:ι->Nat) S f:=(Nx S f).filter λz=>a z.1=a z.2
variable{S T:Finset ι}{a:ι->Nat}{f g h:ι->Real}{w:Real}{x y:ι}
@[simp] lemma eP:(x,y)∈Nx S f↔x∈S∧y∈S∧f x<f y∧∀t∈S,f x<f t->f y<=f t:=by simp[Nx,Fm,Fp,and_assoc]
@[simp] lemma Gb:(x,y)∈bO a S f↔(x,y)∈Nx S f∧a x=a y:=Fm
lemma yP(j:SI f (↑S:Set ι)):#S<=#(Nx S f)+1:=by
 rcases S.eN with h|h
 ·simp[h]
 let⟨m,M,X⟩:=S.mi f h
 let p:S⊆(Nx S f).image Pf∪{m}:=by
  intro x c
  by_cases E:x=m
  ·exact Fr _ (fG.2 E)
  let b:(S.filter λt=>f x<f t).Nonempty:=⟨m,Fm.2 ⟨M,lt_of_le_of_ne (X _ c) λe=>E (j c M e)⟩⟩
  let⟨y,Y,n⟩:=ei _ f b
  let⟨Y,H⟩:=Fm.1 Y
  refine Fu _ (Fi.2 ⟨(x,y),eP.2 ⟨c,Y,H,?_⟩,rfl⟩)
  exact λt b l=>n _ (Fm.2 ⟨b,l⟩)
 exact(Fc p).t ((FU ..).t (Na fl (by simp)))
lemma QU(j:SI f (↑S:Set ι)) p [DecidablePred p] (J:∀x∈S,∀y∈S,p x->¬p y->f x<f y):#((Nx S f).filter λz=>p z.1∧¬p z.2)<=1:=by
 rw[nD]
 intro⟨x,y⟩ X ⟨u,v⟩ hu
 let⟨i,X,k⟩:=Fm.1 X
 let⟨d,hu,P⟩:=Fm.1 hu
 let⟨h,Y,q,c⟩:=eP.1 i
 let⟨U,s,m,V⟩:=eP.1 d
 let H:=J _ h _ s X P
 let b:=J _ U _ Y hu k
 have e:=by
  apply j h U
  exact le_antisymm (le_of_not_gt λl=>H.ng (V x h l)) (le_of_not_gt λl=>b.ng (c u U l))
 subst u
 exact Pe rfl (j Y s (le_antisymm (c v s m) (V y Y q)))
end
end
section
variable{ι:Type*}{S T:Finset ι}{a:ι->Nat}{f g h:ι->Real}{w:Real}{x y:ι}
lemma Prs(u:∀x∈S,∀y∈S,g x<g y->f x<f y) (t:∀x∈S,∀y∈S,x≠y->g x=g y->g x=w) (b:∀x∈T,∀y∈T,h x<=h y->g x<=g y) (H:∀x,g x≠w->(x∈S↔x∈T)) (p:(x,y)∈bO a S f)(hw:g y<w∨w<g x):(x,y)∈bO a T h∧g x≠w:=by
 obtain⟨q,A⟩:=Gb.1 p
 obtain⟨J,s,j,k⟩:=eP.1 q
 have G:g x<g y:=by
  rcases lt_trichotomy (g x) (g y) with l|l|l
  ·exact l
  ·grind
  exact(j.not_gt (u _ s _ J l)).elim
 have n:g x≠w:=by grind
 have K:=(H _ n).1 J
 have Y:=(H _ (by grind)).1 s
 refine⟨Gb.2 ⟨eP.2 ⟨K,Y,?_,?_⟩,A⟩,n⟩
 ·exact lt_of_not_ge λr=>G.ng (b _ Y _ K r)
 intro z c L
 by_contra! d
 have e:=b x K z c L.le
 have l:=b z c y Y d.le
 have B:g z≠w:=by grind
 have Z:=(H _ B).2 c
 have C:=lt_of_le_of_ne e λeq=>n (t _ J _ Z (λi=>L.ne (congrArg h i)) eq)
 have D:=lt_of_le_of_ne l λeq=>B (t _ Z _ s (λi=>d.ne (congrArg h i)) eq)
 exact(u z Z y s D).ng (k z Z (u x J z Z C))
lemma step(i:SI f (↑S:Set ι))(c:SI h (↑T:Set ι)) (M:∀x∈S,∀y∈S,f x<=f y->g x<=g y) (e:∀x∈T,∀y∈T,h x<=h y->g x<=g y) (t:∀x∈S,∀y∈S,x≠y->g x=g y->g x=w) (F:∀x∈S,∀y∈S,x≠y->a x=a y->g x=w->g y≠w) (A:∀x∈T,∀y∈T,g x=w->g y=w->a x=a y) (n:∀x,g x≠w->(x∈S↔x∈T)):#(bO a S f)+#(T.filter λz=>g z=w)<=#(bO a T h)+3:=by
 let U:=(bO a S f).filter λz=>g z.2<w∨w<g z.1
 let V:=Nx (T.filter λz=>g z=w) h
 have H:∀z∈U,z∈bO a T h∧g z.1≠w:=by
  rintro⟨x,y⟩ Z
  obtain⟨p,v⟩:=Fm.1 Z
  exact Prs (λx X y Y l=>lt_of_not_ge λr=>l.ng (M y Y x X r)) t e n p v
 have b:∀z∈V,z∈bO a T h∧g z.1=w:=by
  rintro⟨x,y⟩ Z
  let q:=e;let B:=Z;obtain⟨X,b,J,s⟩:=eP.1 B
  obtain⟨K,C⟩:=Fm.1 X
  obtain⟨t,e⟩:=Fm.1 b
  refine⟨Gb.2 ⟨eP.2 ⟨K,t,J,?_⟩,A _ K _ t C e⟩,C⟩
  intro z Z D
  by_contra! Y
  have:=q _ K _ Z D.le
  have:=q _ Z _ t Y.le
  exact Y.ng (s z (Fm.2 ⟨Z,by linarith⟩) D)
 have j:#U+#V<=#(bO a T h):=by
  have d:Disjoint U V:=FD.2 λz u v=>(H z u).2 (b z v).2
  rw[←fD d]
  exact Fc (uS (λz Z=>(H z Z).1) (λz Z=>(b z Z).1))
 have k:#(bO a S f)<=#U+2:=by
  let L:=(Nx S f).filter λz=>g z.1<w∧¬g z.2<w
  let R:=(Nx S f).filter λz=>g z.1<=w∧¬g z.2<=w
  have d:#L<=1:=QU i (λx=>g x<w) (λx X y Y a b=>lt_of_not_ge λr=>b ((M y Y x X r).tl a))
  have i:#R<=1:=QU i (λx=>g x<=w) (λx X y Y a b=>lt_of_not_ge λr=>b ((M y Y x X r).t a))
  have E:bO a S f⊆ ((bO a S f).filter λz=>g z.2<w∨w<g z.1)∪(L∪R):=by
   rintro⟨x,y⟩ h
   obtain⟨H,A⟩:=Gb.1 h
   obtain⟨X,Y,l,_⟩:=eP.1 H
   by_cases B:g y<w∨w<g x
   ·exact Fu _ (Fm.2 ⟨h,B⟩)
   push Not at B
   refine Fr _ ?_
   rcases B.2.eq_or_lt with e|e
   ·have c:=F x X y Y (λeq=>l.ne (congrArg f eq)) A e
    exact Fr _ (Fm.2 ⟨H,e.le,not_le.2 (lt_of_le_of_ne B.1 c.s)⟩)
   exact Fu _ (Fm.2 ⟨H,e,not_lt.2 B.1⟩)
  exact(Fc E).t ((FU _ _).t (NA ((FU L R).t (Na d i)) _))
 have m:#(T.filter λz=>g z=w)<=#V+1:=yP (c.mono (Finset.coe_subset.2 (Ff _ _)))
 omega
end
end NY.Sw
end
section
open Finset
open scoped Classical
namespace NY.Sw.ED
variable{ι:Type*}(d:ED ι)
section
def Ko(E:Finset ι) i:=E.filter λe=>d.a e< i∧i<=d.b e
def pK(F:Nat->ι->Real) i:=h3 F (i-1)
def Po E F i:=#(bO d.a (d.Ko E i) (pK F i))
variable{d}{E:Finset ι}{F:Nat->ι->Real}{i n:Nat}{e:ι}
@[simp] lemma Mj:e∈d.Ko E i↔e∈E∧d.a e< i∧i<=d.b e:=Fm
lemma Xt:d.Ko E (i+1)=d.Ly E i:=by
 ext e
 rw[Mj,my]
 simp
lemma UZ(S:d.YF E)(D:d.Dr E F)(h:d.CK E F):SI (pK F i) (↑(d.Ko E i):Set ι)∧∀x∈d.Ko E i,∀y∈d.Ko E i,pK F i x<=pK F i y->F i x<=F i y:=by
 cases i with
 |zero=>
  have:d.Ko E 0=∅:=by ext;simp
  simp[this] |succ i=>
  rw[Xt]
  unfold pK
  rw[tB]
  exact⟨Hj S D h,λ_ X _ Y l=>(h.o6 X Y l).2⟩
lemma TRA(m:d.VY E n)(S:d.YF E)(D:d.Dr E F)
  (h:d.CK E F)(i:Nat):d.Po E F i+#(E.filter λx=>d.a x=i)<=d.Po E F (i+1)+3:=by
 let⟨w,T⟩:∃w,∀e∈E,d.SPN i e->(F i e=w↔d.End i e):=by
  by_cases t:∃x∈E,d.SPN i x∧d.End i x
  ·obtain⟨x,X,S,J⟩:=t
   refine⟨F i x,λe H s=>?_⟩
   by_cases h:e=x
   ·subst e
    exact iff_of_true rfl J
   rw[D i e H x X s S h,and_iff_left J]
  obtain⟨w,T⟩:=(E.image (F i)).exists_notMem
  exact⟨w,λe H s=>iff_of_false (λh=>T (Fi.2 ⟨e,H,h⟩))
   (λh=>t ⟨e,H,s,h⟩)⟩
 let K (x)(X:x∈d.Ko E i):x∈E∧d.SPN i x∧(F i x=w↔d.b x=i):=by
  let⟨X,l,u⟩:=Mj.1 X
  refine⟨X,⟨l.le,u⟩,?_⟩
  rw[T x X ⟨l.le,u⟩]
  unfold End
  omega
 let L (x)(X:x∈d.Ly E i):x∈E∧(F i x=w↔d.a x=i):=by
  let⟨X,l,u⟩:=my _ |>.mp X
  refine⟨X,?_⟩
  rw[T x X ⟨l,u.le⟩]
  unfold End
  omega
 let a:(E.filter λx=>d.a x=i)=((d.Ly E i).filter λz=>F i z=w):=by
  ext x
  rw[Fm,Fm]
  constructor
  ·rintro⟨c,A⟩
   let B:=(m x c).1
   let X:=(d.my).2 ⟨c,A.le,by omega⟩
   exact⟨X,(L x X).2.2 A⟩
  rintro⟨X,b⟩
  exact⟨(L x X).1,(L x X).2.1 b⟩
 let⟨C,G⟩:=UZ (i:=i) S D h
 unfold Po
 rw[Xt,a,show pK F (i+1)=h3 F i by simp[pK]]
 apply step C (Hj S D h) G (λ_ X _ Y l=>(h.o6 X Y l).1)
 ·intro x X y Y H c
  let⟨g,I,_⟩:=K x X
  let⟨j,k,_⟩:=K y Y
  exact(T x g I).2 ((D i x g y j I k H).1 c).1
 ·intro x X y Y H A W f
  exact H (S x (K x X).1 y (K y Y).1 A
   (((K x X).2.2.1 W).t ((K y Y).2.2.1 f).s))
 ·intro x X y Y W f
  exact((L x X).2.1 W).t ((L y Y).2.1 f).s
 intro x H
 constructor
 ·intro X
  have:=mt (K x X).2.2.2 H
  simp[Mj] at X
  rw[my]
  exact⟨X.1,by omega,by omega⟩
 intro X
 have:=mt (L x X).2.2 H
 rw[my] at X
 rw[Mj]
 exact⟨X.1,by omega,by omega⟩
end
end NY.Sw.ED
end
section
open Finset
open scoped Classical
namespace NY.Sw
variable{ι:Type*}
section
def jm(u v:ι->Real)(x y:ι):Nat:=if u x<u y∧v y<v x then 1 else 0
def Ir(S:Finset ι) u v:=∑e∈S,∑f∈S,jm u v e f
variable{S:Finset ι}{x y:ι}{u v:ι->Real}
lemma D8 S(x y:ι)(X:x∈S)(Y:y∈S)(h:x≠y) u v:let T:=(S.erase x).erase y
  Ir S u v=Ir T u v+(∑e∈T,(jm u v x e+jm u v y e))+(∑e∈T,(jm u v e x+jm u v e y))+jm u v x y+jm u v y x:=by
 let T:=(S.erase x).erase y
 have a:x∉T:=by simp[T]
 have b:y∉T:=by simp[T]
 have t:S=insert x (insert y T):=by
  grind
 change Ir S u v=Ir T u v+(∑e∈T,_)+(∑e∈T,_)+_+_
 rw[t]
 simp[Ir,FH (show x∉insert y T by simp[h,a]),FH b,Fd,show jm u v x x=0 by simp[jm],show jm u v y y=0 by simp[jm]]
 omega
lemma wT(X:x∈S)(Y:y∈S)(J:u x<u y)(L:v y<v x):Ir S u (v∘Es x y)<Ir S u v:=by
 have b:x≠y:=λe=>J.ne (congrArg u e)
 rw[D8 S x y X Y b,D8 S x y X Y b u v]
 let T:=(S.erase x).erase y
 let g:=v∘Es x y
 have H:g x=v y:=by simp[g]
 have a:g y=v x:=by simp[g]
 have j (z)(Z:z∈T):g z=v z:=by
  obtain⟨h,l⟩:=fE.1 Z
  simp[g,Ea (fE.1 l).1 h]
 have c:Ir T u g=Ir T u v:=by
  apply fc rfl
  intro z Z
  apply fc rfl
  intro t k
  simp[jm,j z Z,j t k]
 have d:∑z∈T,(jm u g x z+jm u g y z)<=∑z∈T,(jm u v x z+jm u v y z):=by
  apply Fs
  intro z Z
  simp[jm,H,a]
  split_ifs<;>first|omega|grind
 have f:∑z∈T,(jm u g z x+jm u g z y)<=∑z∈T,(jm u v z x+jm u v z y):=by
  apply Fs
  intro z Z
  simp only[jm,H,a,j z Z]
  split_ifs<;>first|omega|grind
 have i:jm u g x y+jm u g y x<jm u v x y+jm u v y x:=by
  simp[jm,H,a,J,L,J.not_gt,L.not_gt]
 grind
lemma I5(S:Finset ι) u v:Ir S v u=Ir S u v:=by
 unfold Ir
 rw[fT]
 apply fc rfl
 intro i _
 apply fc rfl
 intro j _
 simp[jm,and_comm]
lemma INV(H:x∈S↔y∈S) u v:Ir S (u∘Es x y) (v∘Es x y)=Ir S u v:=by
 let p (e):Es x y e∈S↔e∈S:=by
  by_cases h:e=x
  ·simp[h,H]
  by_cases g:e=y
  ·simp[g,H]
  rw[Ea h g]
 unfold Ir
 refine sum_equiv (Es x y) (λe=>(p e).symm) ?_
 intro e _
 exact sum_equiv (Es x y) (λf=>(p f).symm) (λf _=>rfl)
lemma ED.hQ(d:ED ι) E F i:#(d.C5 E F i)=Ir (d.Ly E i) (F i) (F (i+1)):=by
 rw[ED.C5,fF,fP]
 unfold Ir jm ZF
 grind
end
end NY.Sw
end
section
open Finset
open scoped Classical
namespace NY.Sw.ED
variable{ι:Type*}{d:ED ι}{E:Finset ι}{F:Nat->ι->Real} {i n:Nat}{x y:ι}
def Tr(F:Nat->ι->Real) x y(p:Nat->Prop) j:=if p j then F j∘Es x y else F j
lemma Dr.Tr{p}(h:d.Dr E F) (X:x∈E)(Y:y∈E) (hp:∀j,p j->(d.SPN j x↔d.SPN j y)∧(d.End j x↔d.End j y)):d.Dr E (ED.Tr F x y p):=by
 intro j u T v t s V ne
 by_cases S:p j
 ·have J (e)(H:e∈E)(se:d.SPN j e):Es x y e∈E∧d.SPN j (Es x y e)∧(d.End j (Es x y e)↔d.End j e):=by
   by_cases K:e=x
   ·grind
   by_cases k:e=y
   ·grind
   rw[Ea K k]
   exact⟨H,se,Iff.rfl⟩
  obtain⟨a,b,c⟩:=J u T s
  obtain⟨L,B,l⟩:=J v t V
  simp[ED.Tr,if_pos S]
  rw[h j _ a _ L b B ((Es x y).injective.ne ne),c,l]
 simpa[ED.Tr,if_neg S] using h j u T v t s V ne
lemma VW(v:d.VY E n) (X:x∈d.Ly E i)(Y:y∈d.Ly E i)(s:ZF F i x y) (p:Nat->Prop)(a:¬(p i↔p (i+1))) (P:∀j,j≠i->(p j↔p (j+1))) (m:∀j,j≠i->p j->(x∈d.Ly E j↔y∈d.Ly E j)):d.cT E (Tr F x y p) n<d.cT E F n:=by
 have M:#(d.C5 E (Tr F x y p) i)<#(d.C5 E F i):=by
  rw[hQ,hQ]
  by_cases h:p i
  ·have H:¬p (i+1):=λhi=>a (iff_of_true h hi)
   simp only[Tr,if_pos h,if_neg H]
   rw[I5 _ (F (i+1)),I5 _ (F (i+1)),Equiv.swap_comm x y]
   exact wT Y X s.2 s.1
  have H:p (i+1):=by_contra λb=>a (iff_of_false h b)
  simp only[Tr,if_neg h,if_pos H]
  exact wT X Y s.1 s.2
 have hi:i∈range n:=by
  rw[my] at X
  exact FR.2 (X.2.2.t (v x X.1).2)
 apply sum_lt_sum _ ⟨i,hi,M⟩
 intro j _
 by_cases e:j=i
 ·exact e.s ▸ M.le
 rw[hQ,hQ]
 by_cases h:p j
 ·simp only[Tr,if_pos h,if_pos ((P j e).1 h)]
  exact(INV (m j e h) _ _).le
 simp only[Tr,if_neg h,if_neg (mt (P j e).2 h),le_refl]
def HS(d:ED ι)(E:Finset ι)(F:Nat->ι->Real):=∀i,∀x∈d.Ly E i,∀y∈d.Ly E i,ZF F i x y-> d.a x≠d.a y∧d.b x≠d.b y
section
def pD(d:ED ι)(E:Finset ι)(V:Finset Nat):=∀x∈E,d.a x∈V∧d.b x∈V
variable{V:Finset Nat}
lemma Gj(M:d.VY E n)(S:d.YF E)(D:d.Dr E F)
  (h:d.CK E F)(m:d.pD E V):#E<=3*#V:=by
 have H (k:Nat):∑i∈range k,#(E.filter λx=>d.a x=i)<=d.Po E F k+3*#((range k).filter (·∈V)):=by
  induction k with
  | zero=>simp
  | succ k ih=>
   rw[sum_range_succ,range_add_one,filter_insert]
   by_cases t:k∈V
   ·rw[if_pos t,fo (by simp)]
    have:=TRA M S D h k
    omega
   rw[if_neg t]
   have f:∀x∈E,¬d.End k x:=by
    intro x X l
    obtain⟨a,b⟩:=m x X
    exact t (l.elim (λh=>h ▸ a) (λh=>h ▸ b))
   have T:E.filter λx=>d.a x=k=∅:=Fq λx X=>f x (Fm.1 X).1 (.inl (Fm.1 X).2)
   rw[T,cE]
   have:=(show d.Po E F k<=d.Po E F (k+1) by
    let⟨_,s⟩:=UZ (i:=k) S D h
    let⟨w,J⟩:∃w,∀x∈E,F k x<w:=by
     rcases E.eN with e|e
     ·exact⟨0,by simp[e]⟩
     let⟨z,_,Z⟩:=E.mi (F k) e
     exact⟨F k z+1,λx X=>(Z x X).tl (by linarith)⟩
    let e (z):z∈d.Ko E k↔z∈d.Ly E k:=by
     rw[Mj,my]
     by_cases Z:z∈E
     ·have H:=f z Z
      unfold End at H
      simp only[Z,true_and]
      constructor<;>intro l<;>constructor<;>omega
     simp[Z]
    unfold Po
    rw[Xt,show pK F (k+1)=h3 F k by simp[pK]]
    apply Fc
    intro⟨x,y⟩ hp
    refine(Prs (w:=w) (λu C v M l=>lt_of_not_ge λr=>l.ng (s v M u C r)) ?_ (λ_ X _ Y l=>(h.o6 X Y l).1)
     (λz _=>e z) hp (.inl (J y ?_))).1
    ·intro u C v M ne j
     let⟨C,l,r⟩:=Mj.1 C
     let⟨M,L,K⟩:=Mj.1 M
     exact False.elim (f u C ((D k u C v M ⟨l.le,r⟩ ⟨L.le,K⟩ ne).1 j).1)
    exact(Mj.1 ((eP.1 (Gb.1 hp).1).2.1)).1)
   omega
 have c:∀x∈E,d.a x∈range n:=λx X=>FR.2 ((M x X).1.t (M x X).2)
 have f:d.Ko E n=∅:=by
  apply Fq
  intro x X
  obtain⟨X,_,l⟩:=Mj.1 X
  exact(M x X).2.ng l
 have e:d.Po E F n=0:=by simp[Po,f,bO,Nx]
 have z:=H n
 rw[Fe,FO c,e,zero_add] at z
 exact z.t (Nm _ (Fc λ_ h=>(Fm.1 h).2))
lemma W0(j:d.VY E n)(S:d.YF E)(D:d.Dr E F) (m:d.pD E V):#E<=3*#V+d.cT E F n:=by
 let B:=(range n).biUnion λi=>(d.C5 E F i).image Pf
 have b:#B<=d.cT E F n:=fB.trans (Fs λ_ _=>fl)
 have t:E \ B⊆E:=fS
 have s:d.CK (E \ B) F:=by
  intro i e H f J h
  obtain⟨H,l,r⟩:=(d.my).1 H
  obtain⟨J,u,v⟩:=(d.my).1 J
  obtain⟨H,c⟩:=mem_sdiff.1 H
  have a:=(mem_sdiff.1 J).1
  exact c (Fb.2 ⟨i,FR.2 (r.t (j _ H).2),Fi.2 ⟨(e,f),(d.MJ).2 ⟨(d.my).2 ⟨H,l,r⟩,(d.my).2 ⟨a,u,v⟩,h⟩,rfl⟩⟩)
 have T:=Gj (j.sub t) (S.sub t) (D.sub t) s (V:=V) (λe H=>m e (t H))
 grind
end
end NY.Sw.ED
end
section
open Finset
open scoped Classical
namespace NY.Sw
variable{ι J:Type*}[Fintype J][DecidableEq J]{k r:Nat}
lemma m0(U:Finset ι)(S:ι->Finset J)(g:ι->J->Fin k) (p:(J->Fin k)->ι->Prop)[∀c,DecidablePred (p c)] (P:∀c,∀e∈U,p c e↔∀j∈S e,c j=g e j) (H:∀e∈U,#(S e)=r):(∑c,#(U.filter (p c)))*k^r=#U*k^Ft J:=by
 have h (c):#(U.filter (p c))=∑e∈U,if ∀j∈S e,c j=g e j then 1 else 0:=by
  rw[fF]
  apply fc rfl
  intro e h
  rw[if_congr (P c e h) rfl rfl]
 simp_rw [h]
 rw[fT,sM,←smul_eq_mul,←FN]
 apply fc rfl
 intro e h
 rw[←H e h]
 exact(let a:=S e;let b:=g e;(by
  let f (i:J)(u:Fin k):=if i∈a->u=b i then(1:Nat) else 0
  have h (c:J->Fin k):(if ∀j∈a,c j=b j then 1 else 0)=∏j,f j (c j):=by
   unfold f
   rw[prod_boole]
   simp
  simp_rw [h]
  rw[←Fintype.prod_sum f]
  have K:k^#a=∏i:J,if i∈a then k else 1:=by
   rw[←prod_filter,pc]
   simp
  rw[K,←pd]
  calc
   _=∏ _i:J,k:=by
    apply prod_congr rfl
    intro i _
    unfold f
    by_cases q:i∈a<;>simp[q]
   _=_:=by simp:(∑c:J->Fin k,if ∀j∈a,c j=b j then 1 else 0)*k^#a=k^Ft J))
abbrev yZ(U:Finset ι)(u:ι->J)(g:ι->Fin k):=by
 simpa using m0 (r:=1) U (λe=>{u e}) (λe _=>g e) (λc e=>c (u e)=g e) (by simp) (by simp)
lemma VX U (u v:ι->J)(g f:ι->Fin k) (h:∀e∈U,u e≠v e):(∑c:J->Fin k,#(U.filter λe=>c (u e)=g e∧c (v e)=f e))*k^2=#U*k^Ft J:=by
 apply m0 U (λe=>{u e,v e}) (λe j=>if j=u e then g e else f e)
 ·grind
 intro e H
 simp[h e H]
lemma frt U (u v w z:ι->J) a (h:∀e∈U,u e≠v e∧u e≠w e∧u e≠z e∧v e≠w e∧v e≠z e∧w e≠z e):(∑c:J->Fin k,(U.filter λe=>c (u e)=a∧c (v e)=a∧c (w e)=a∧c (z e)=a).card)*k^4=#U*k^Ft J:=by
 apply m0 U (λe=>{u e,v e,w e,z e}) (λ_ _=>a)
 ·simp
 grind
end NY.Sw
end
section
open Finset
open scoped Classical
namespace NY.Sw.ED
section
variable{ι:Type*}{d:ED ι}{E:Finset ι}{F:Nat->ι->Real} {i n t:Nat}{x y:ι}{V:Finset Nat}
def Wt(d:ED ι)(E:Finset ι) t:=∀i j,#(E.filter λx=>d.a x=i∧d.b x=j)<=t
lemma Wt.sub{T}(h:d.Wt E t)(s:T⊆E):d.Wt T t:=λi j=>(Fc (ff _ s)).t (h i j)
lemma HS.sub{T}(h:d.HS E F)(s:T⊆E):d.HS T F:=λi x X y Y=>h i x (ff _ s X) y (ff _ s Y)
def l4(n i:Nat):Fin (n+1):=⟨min i n,by omega⟩
lemma LU{i j}(H:i<n)(J:j<n)(e:i≠j):l4 n i≠l4 n j:=by
 intro h
 have:=congrArg Fin.val h
 simp[l4,min_eq_left H.le,min_eq_left J.le] at this
 exact e this
lemma gF p[DecidablePred p]:d.C5 (E.filter p) F i=(d.C5 E F i).filter λz=>p z.1∧p z.2:=by
 ext ⟨x,y⟩
 simp
 tauto
lemma WV(T:0<t)(C:d.Wt E t)(M:d.VY E n)
  (D:d.Dr E F)(v:d.HS E F)(m:d.pD E V):t*#E<=3*t^2*#V+d.cT E F n:=by
 obtain⟨g,S⟩:∃c:ι->Fin t,∀e∈E,∀f∈E,d.a e=d.a f->d.b e=d.b f->c e=c f->e=f:=by
  let B (i j):=E.filter λx=>d.a x=i∧d.b x=j
  have H (i j):∃c:ι->Fin t,SI c (↑(B i j):Set ι):=by
   let h:B i j ↪ Fin t:=(Fintype.equivFin (B i j)).toEmbedding.trans
     (Fin.castLEEmb (by simpa[B] using C i j))
   refine⟨λx=>if X:x∈B i j then h ⟨x,X⟩ else⟨0,T⟩,?_⟩
   intro x X y Y J
   dsimp only at J
   rw[dif_pos (show x∈B i j from X),dif_pos (show y∈B i j from Y)] at J
   exact congrArg Subtype.val (h.injective J)
  choose c hc using H
  refine⟨λx=>c (d.a x) (d.b x) x,?_⟩
  intro x X y Y g k J
  dsimp only at J
  rw[g,k] at J
  exact hc _ _ (Fm.2 ⟨X,g,k⟩) (Fm.2 ⟨Y,rfl,rfl⟩) J
 let u:=λe=>l4 n (d.a e)
 let A:=λc:Fin (n+1)->Fin t=>E.filter λe=>c (u e)=g e
 have H (c):#(A c)<=3*#V+d.cT (A c) F n:=by
  have K:A c⊆E:=Ff _ _
  apply W0 (M.sub K) _ (D.sub K) (λe j=>m e (K j))
  intro e j f a l r
  obtain⟨j,h⟩:=Fm.1 j
  obtain⟨a,b⟩:=Fm.1 a
  apply S _ j _ a l r
  unfold u at h b
  exact h.s.t ((congrArg (λx=>c (l4 n x)) l).t b)
 have hc:(∑c,d.cT (A c) F n)*t^2=d.cT E F n*t^(n+1):=by
  unfold cT A
  rw[fT,sM,sM]
  apply fc rfl
  intro i _
  simp_rw [gF]
  rw[VX (d.C5 E F i) (λz=>u z.1) (λz=>u z.2)
   (λz=>g z.1) (λz=>g z.2) ?_,Fy]
  rintro⟨x,y⟩ Z
  obtain⟨X,k,Y⟩:=(d.MJ).1 Z
  have h:=M x ((d.my).1 X).1
  have b:=M y ((d.my).1 k).1
  exact LU (h.1.t h.2) (b.1.t b.2) (v i x X y k Y).1
 have j:(∑ c,#(A c))*t=#E*t^(n+1):=by
  simpa[A] using yZ E u g
 have L:=Nl (t^2) (Fs (s:=nV) (λc _=>H c))
 rw[Fd,add_mul,hc,FN,cU,nY,Fy,Fy,smul_eq_mul] at L
 apply le_of_mul_le_mul_right _ (pow_pos T (n+1))
 calc
  _=(∑ c,#(A c))*t^2:=by rw[pow_two t,←mul_assoc,j];ring
  _<=_:=L
  _=_:=by ring
end
section
variable{ι:Type*}{d:ED ι}{E:Finset ι}{F:Nat->ι->Real} {i n t k:Nat}{x y:ι}
lemma CRS(T:0<t)(K:0<k)(hw:d.Wt E t)(U:d.VY E n)
  (D:d.Dr E F):t*#E*k^2<=3*t^2*n*k^3+d.cT E F n:=by
 obtain⟨G,J,C,I⟩:∃G,d.Dr E G/\d.HS E G/\d.cT E G n<=d.cT E F n:=by
  have h:∃k,∃G,d.Dr E G∧d.cT E G n=k:=⟨_,F,D,rfl⟩
  obtain⟨G,g,c⟩:=tf h
  have H (J)(a:d.Dr E J):d.cT E G n<=d.cT E J n:=by
   rw[c]
   exact af h ⟨J,a,rfl⟩
  refine⟨G,g,?_,H F D⟩
  intro i x X y b C
  obtain⟨e,ax,f⟩:=(d.my).1 X
  obtain⟨Y,A,B⟩:=(d.my).1 b
  constructor
  ·intro l
   apply(VW U X b C (λj=>j<=i) (by simp) (by intros;omega) ?_).ng
   ·apply H
    apply g.Tr e Y
    intro j a
    change j<=i at a
    unfold SPN End
    omega
   intro j q le
   change j<=i at le
   simp only[my,e,Y,true_and]
   omega
  intro m
  apply(VW U X b C (λj=>i<j) (by simp) (by intros;omega) ?_).ng
  ·apply H
   apply g.Tr e Y
   intro j a
   change i<j at a
   unfold SPN End
   omega
  intro j q le
  change i<j at le
  simp only[my,e,Y,true_and]
  omega
 let z:Fin k:=⟨0,K⟩
 let u:=λe=>l4 n (d.a e)
 let v:=λe=>l4 n (d.b e)
 let A:=λc:Fin (n+1)->Fin k=>E.filter λe=>c (u e)=z∧c (v e)=z
 let V:=λc:Fin (n+1)->Fin k=>(range n).filter λj=>c (l4 n j)=z
 have H (c):t*#(A c)<=3*t^2*#(V c)+d.cT (A c) G n:=by
  have P:A c⊆E:=Ff _ _
  apply WV T (hw.sub P) (U.sub P) (J.sub P) (C.sub P)
  intro e g
  obtain⟨g,h,f⟩:=Fm.1 g
  obtain⟨l,r⟩:=U _ g
  exact⟨Fm.2 ⟨FR.2 (l.t r),h⟩,Fm.2 ⟨FR.2 r,f⟩⟩
 have h:(∑ c,d.cT (A c) G n)*k^4=d.cT E G n*k^(n+1):=by
  unfold cT A
  rw[fT,sM,sM]
  apply fc rfl
  intro i _
  have Z (c:Fin (n+1)->Fin k):d.C5 (E.filter λe=>c (u e)=z∧c (v e)=z) G i=(d.C5 E G i).filter λp=>c (u p.1)=z∧c (v p.1)=z∧c (u p.2)=z∧c (v p.2)=z:=by
   rw[gF]
   simp only[and_assoc]
  simp_rw [Z]
  rw[frt (d.C5 E G i) (λp=>u p.1) (λp=>v p.1)
   (λp=>u p.2) (λp=>v p.2) z ?_,Fy]
  rintro⟨x,y⟩ Y
  obtain⟨X,o,Y⟩:=(d.MJ).1 Y
  obtain⟨w,B⟩:=C i x X y o Y
  obtain⟨X,Q,O⟩:=(d.my).1 X
  obtain⟨o,W,S⟩:=(d.my).1 o
  obtain⟨p,q⟩:=U x X
  obtain⟨r,s⟩:=U y o
  exact⟨LU (p.t q) q p.ne,LU (p.t q) (r.t s) w,LU (p.t q) s (Q.tl S).ne,LU q (r.t s) (W.tl O).ne',LU q s B,LU (r.t s) s r.ne⟩
 have f:=by
  have M (e)(g:e∈E):u e≠v e:=by
   obtain⟨l,r⟩:=U e g
   exact LU (l.t r) r l.ne
  simpa[A] using VX E u v (λ_=>z) (λ_=>z) M
 have m:(∑ c,#(V c))*k=n*k^(n+1):=by
  simpa[V] using yZ (range n) (l4 n) (λ_=>z)
 have L:=Nl (k^4) (Fs (s:=nV) (λc _=>H c))
 rw[←fm,Fd,←fm,add_mul,h] at L
 apply le_of_mul_le_mul_right _ (pow_pos K (n+1))
 calc
  _=t*((∑ c,#(A c))*k^2)*k^2:=by rw[f];ring
  _=t*(∑ c,#(A c))*k^4:=by ring
  _<=_:=L
  _=3*t^2*((∑ c,#(V c))*k)*k^3+d.cT E G n*k^(n+1):=by ring
  _=(3*t^2*n*k^3+d.cT E G n)*k^(n+1):=by rw[m];ring
  _<=_:=Nl _ (NA I _)
end
end NY.Sw.ED
end
section
open Finset
open scoped Classical
namespace NY.Sw
section
namespace WA
variable{ι:Type*}
abbrev edg(ι:Type*):=Σ _:ι,Nat×Nat
def d:ED (edg ι):=⟨λe=>e.2.1,λe=>e.2.2⟩
def e4(U:Finset ι)(H:ι->Finset Nat):=U.sigma λu=>Nx (H u) (λi:Nat=>(i:Real))
def OC(H:ι->Finset Nat) i u:=(∃x∈H u,x<=i)∧∃y∈H u,i<=y
def inG(H:ι->Finset Nat) i u:=(∃x∈H u,x<=i)∧∃y∈H u,i<y
def C7 H F i(u v:ι):=inG H i u∧inG H i v∧ED.ZF F i u v
def l0(F:Nat->ι->Real) i(e:edg ι):=F i e.1
variable{U:Finset ι}{H:ι->Finset Nat}{F:Nat->ι->Real} {e f:edg ι}{n i t k:Nat}
lemma m7:e∈e4 U H↔e.1∈U∧d.a e∈H e.1∧d.b e∈H e.1∧d.a e<d.b e∧∀z∈H e.1,d.a e<z->d.b e<=z:=by
 rcases e with⟨u,x,y⟩
 simp[e4,d]
lemma eqd(U:e.1=f.1)(h:d.a e=d.a f)(B:d.b e=d.b f):e=f:=by
 rcases e with⟨u,x,y⟩
 rcases f with⟨v,z,w⟩
 change u=v at U
 change x=z at h
 change y=w at B
 rw[U,h,B]
lemma VG(c:e∈e4 U H)(F:f∈e4 U H) (u:e.1=f.1)(p:d.a e<d.b f)(q:d.a f<d.b e):e=f:=by
 let⟨_,X,B,_,x⟩:=m7.1 c
 let⟨_,A,Y,_,y⟩:=m7.1 F
 rw[u] at X B x
 refine eqd u (le_antisymm ?_ ?_) (le_antisymm (x _ Y p) (y _ B q))
 ·exact le_of_not_gt λh=>p.ng (y _ X h)
 ·exact le_of_not_gt λh=>q.ng (x _ A h)
lemma col(a:e∈e4 U H)(s:d.SPN i e):OC H i e.1∧(i∈H e.1↔d.End i e):=by
 let⟨_,X,b,_,x⟩:=m7.1 a
 refine⟨⟨⟨_,X,s.1⟩,⟨_,b,s.2⟩⟩,?_,?_⟩
 ·intro p
  rcases s.1.eq_or_lt with h|h
  ·exact .inl h
  ·exact .inr (le_antisymm (x _ p h) s.2)
 ·rintro(rfl|rfl)
  ·exact X
  ·exact b
lemma KB(h:e∈d.Ly (e4 U H) i):e.1∈U∧inG H i e.1:=by
 let⟨h,l,r⟩:=d.my.1 h
 let⟨u,a,b,_⟩:=m7.1 h
 exact⟨u,⟨_,a,l⟩,⟨_,b,r⟩⟩
lemma yj(h:e∈d.Ly (e4 U H) i)(F:f∈d.Ly (e4 U H) i) (u:e.1=f.1):e=f:=by
 let⟨h,l,r⟩:=d.my.1 h
 let⟨F,L,p⟩:=d.my.1 F
 exact VG h F u (l.tl p) (L.tl r)
lemma sng i:#(d.C5 (e4 U H) (l0 F) i)<=#((U×ˢ U).filter λz=>C7 H F i z.1 z.2):=by
 apply Fl (λz=>(z.1.1,z.2.1))
 ·intro⟨e,f⟩ h
  let⟨a,p,h⟩:=d.MJ.1 h
  exact Fm.2 ⟨Fp.2 ⟨(KB a).1,(KB p).1⟩,(KB a).2,(KB p).2,h⟩
 ·intro⟨e,f⟩ h ⟨x,y⟩ b eq
  let⟨a,p,_⟩:=d.MJ.1 h
  let⟨X,Y,_⟩:=d.MJ.1 b
  exact Pe (yj a X (congrArg Pf eq)) (yj p Y (congrArg Ps eq))
lemma ID{s}(T:0<t)(K:0<k)
  (m:∀u∈U,∀i∈H u,i<n)
  (M:∀i j,i<j->#(U.filter λu=>i∈H u∧j∈H u)<=t)
  (h:∀i,∀u∈U,∀v∈U,OC H i u->OC H i v->u≠v->(F i u=F i v↔i∈H u∧i∈H v))
  (w:∀u∈U,∀v∈U,u≠v->#((range n).filter λi=>C7 H F i u v)<=s):t*k^2*(∑u∈U,#(H u))<=t*k^2*#U+3*t^2*n*k^3+s*#U^2:=by
 let a:=ED.CRS T K (by
  intro i j
  by_cases h:i<j
  ·refine le_trans (Fl Sigma.fst ?_ ?_) (M i j h)
   ·intro e c
    obtain⟨g,rfl,rfl⟩:=Fm.1 c
    obtain⟨J,A,B,_⟩:=m7.1 g
    exact Fm.2 ⟨J,A,B⟩
   ·intro e c f L C
    obtain⟨_,rfl,rfl⟩:=Fm.1 c
    obtain⟨_,A,B⟩:=Fm.1 L
    exact eqd C A.s B.s
  ·have l (e)(c:e∈e4 U H):¬(d.a e=i∧d.b e=j):=by
    rintro⟨rfl,rfl⟩
    exact h (m7.1 c).2.2.2.1
   rw[iT l,cE]
   exact Nz _) (by
  intro e h
  obtain⟨J,_,b,h,_⟩:=m7.1 h
  exact⟨h,m _ J _ b⟩) (by
  intro i e c f L s S ne
  obtain⟨x,D⟩:=col c s
  obtain⟨Y,y⟩:=col L S
  by_cases C:e.1=f.1
  ·have z:i∈H e.1:=by
    by_contra j
    have g:i∉H f.1:=by rwa[←C]
    have a:=mt D.2 j
    have b:=mt y.2 g
    unfold ED.End at a b
    unfold ED.SPN at s S
    exact ne (VG c L C (by omega) (by omega))
   exact iff_of_true (congrArg (F i) C) ⟨D.1 z,y.1 (C ▸ z)⟩
  ·exact(h i _ (m7.1 c).1 _ (m7.1 L).1 x Y C).t (and_congr D y):d.Dr (e4 U H) (l0 F))
 calc
  _<=t*k^2*(#(e4 U H)+#U):=Nm _ (by
    have x:#U=∑ _u∈U,(1:Nat):=by simp
    rw[e4,nT,x,←Fd]
    exact Fs λu _=>yP (Ni (R:=Real)).injOn)
  _=t*k^2*#U+t*#(e4 U H)*k^2:=by ring
  _<=_:=by have:=(by
   unfold ED.cT
   refine le_trans (Fs (λi _=>sng (H:=H) (U:=U) (F:=F) i)) ?_
   simp_rw [fF]
   rw[fT]
   calc
    _<=∑ _z∈U×ˢ U,s:=by
     apply Fs
     rintro⟨u,v⟩ V
     obtain⟨J,E⟩:=Fp.1 V
     by_cases h:u=v
     ·subst v
      simp[C7,ED.ZF]
     ·simpa only[fF] using w u J v E h
    _=_:=by simp[sq,mul_comm]:d.cT (e4 U H) (l0 F) n<=s*#U^2);omega
end WA
end
end NY.Sw
end
section
open Finset MvPolynomial
open scoped Classical
namespace NY.SK
open NY.GK
variable{A B S T U:Finset V}{W:Finset (Finset V)}{m:Nat}{p q:P2}
variable{ι:Type*}{L J:Finset ι}{P Q:ι->V}{k:Nat}
section
open NY.Sw
lemma zc(h:Uq P Q L)(G:∀i∈L,Q i≠0)(A:Finset V)(K:0<k):k^2*(∑x∈A,#(star P Q L x))<=k^2*#L+3*#A*k^3+#L^2:=by
 let⟨X,Y,s,y⟩:∃X Y:ow 2,SI X (A:Set V)∧∀x∈A,∀i∈L,∀j∈L,i≠j->(Y (LX P Q X (X x) i)=Y (LX P Q X (X x) j)↔tH P Q x i∧tH P Q x j):=by
  let J (i j:ι):∃z,∀x,i∈L->j∈L->i≠j->tH P Q x i->tH P Q x j->x=z:=by
   by_cases M:∃y,tH P Q y i∧tH P Q y j
   ·let⟨y,C,d⟩:=M
    exact⟨y,λx a b c u v=>h i a j b c x y u v C d⟩
   exact⟨0,λx _ _ _ a b=>(M ⟨x,a,b⟩).elim⟩
  choose z Z using J
  let U:=(L×ˢ L).image λt=>z t.1 t.2
  let⟨X,l⟩:=Gp (insert 0 ((A∪U)∪L.image Q))
  let E:=l.mono (λx H=>fO (Fu _ H))
  let n (i)(C:i∈L):X (Q i)≠0:=λf=>G i C (l (fO (Fr _ (FM Q C)))
    (mI ..) (f.t (map_zero X).s))
  let T (t:V×ι):=LX P Q X (X t.1) t.2
  let⟨Y,r⟩:=Gp ((A×ˢ L).image T)
  refine⟨X,Y,E.mono (λx H=>Fu _ H),?_⟩
  intro x H i C j d g
  constructor
  ·intro f
   let I:LX P Q X (X x) i=LX P Q X (X x) j:=r (Fi.2 ⟨(x,i),Fp.2 ⟨H,C⟩,rfl⟩)
     (Fi.2 ⟨(x,j),Fp.2 ⟨H,d⟩,rfl⟩) f
   let o:=xX P Q X (X x) i
   let e:=I.s ▸ xX P Q X (X x) j
   have w:=E (Fr _ (Fi.2 ⟨(i,j),Fp.2 ⟨C,d⟩,(Z i j _ C d g o e).s⟩)) (Fu _ H) (by
    simp only[LX,map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ (n i C)]
    ring)
   exact w ▸ And.intro o e
  ·intro⟨a,b⟩
   rw[wX (n _ C) a,wX (n _ d) b]
 let⟨f,W,l,O⟩:∃p:Nat->V,(∀i<#A,p i∈A)∧A=(range #A).image p/\∀i j,i<j->j<#A->X (p i)<X (p j):=by
  let S:=A.image X
  have e:#S=#A:=cI s
  let f:=S.orderEmbOfFin e
  have W (i:Fin #A):∃x∈A,X x=f i:=Fi.1 (S.orderEmbOfFin_mem e i)
  choose g hg a using W
  let p (i:Nat):=if C:i<#A then g ⟨i,C⟩ else 0
  have hp (i)(C:i<#A):p i∈A:=by simpa[p,C] using hg ⟨i,C⟩
  have H (i)(C:i<#A):X (p i)=f ⟨i,C⟩:=by
   simpa[p,C] using a ⟨i,C⟩
  refine⟨p,hp,?_,?_⟩
  ·apply Subset.antisymm
   ·intro z Z
    have d:X z∈Sr f:=by
     rw[show Sr f=(S:Set Real) from S.range_orderEmbOfFin e]
     exact FM _ Z
    obtain⟨i,C⟩:=d
    exact Fi.2 ⟨i.1,FR.2 i.2,s (hp _ i.2) Z
     ((H _ i.2).t C)⟩
   ·exact ft.2 λi C=>hp _ (FR.1 C)
  ·intro i j c b
   rw[H i (c.t b),H j b]
   exact f.strictMono c
 let H (u):=(range #A).filter λi=>tH P Q (f i) u
 let F (i)(u):=Y (LX P Q X (X (f i)) u)
 have M1 {u i}:i∈H u↔i<#A∧tH P Q (f i) u:=by simp[H]
 have hw (i j:Nat)(ij:i<j):#(L.filter λu=>i∈H u∧j∈H u)<=1:=by
  apply nD.2
  intro u hu v hv
  let⟨hu,C,a⟩:=Fm.1 hu
  let⟨hv,c,b⟩:=Fm.1 hv
  by_contra o
  exact(O i j ij (M1.1 a).1).ne (congrArg X (h u hu v hv o _ _ (M1.1 C).2 (M1.1 c).2 (M1.1 a).2 (M1.1 b).2))
 have D (i)(u)(hu:u∈L)(v)(hv:v∈L)(su:WA.OC H i u)
   (_sv:WA.OC H i v)(o:u≠v):F i u=F i v↔i∈H u∧i∈H v:=by
  let⟨j,a,d⟩:=su.2
  have C:=d.tl (M1.1 a).1
  rw[M1,M1,and_iff_right C,and_iff_right C]
  exact y _ (W i C) u hu v hv o
 have hc (u)(_:u∈L)(v)(_:v∈L)(_:u≠v):#((range #A).filter λi=>WA.C7 H F i u v)<=1:=by
  have WK (i j:Nat)(C:WA.C7 H F i u v)(a:WA.C7 H F j u v)
    (b:j<#A)(d:i<j):False:=by
   have g:=O i (i+1) (by omega) (by omega)
   have w:X (f (i+1))<=X (f j):=by
    rcases(show i+1<=j from d).eq_or_lt with rfl|e
    ·exact le_rfl
    exact(O _ _ e b).le
   exact lt_asymm ((let m:=X (f i);let p:=X (f (i+1));let q:=X (f j);let B:=g;(by
    let g (t:Real):=Y (LX P Q X t u)-Y (LX P Q X t v)
    have o:(g q-g p)*(p-m)=(g p-g m)*(q-p):=by
     simp only[g,LX,map_add,map_smul,smul_eq_mul,div_eq_mul_inv]
     ring
    have hp:g m<0:=sub_neg.2 C.2.2.1
    have l:0<g p:=sub_pos.2 C.2.2.2
    have f:0<=(g q-g p)*(p-m):=o.s ▸
     mul_nonneg (sub_nonneg.2 (hp.le.trans l.le)) (sub_nonneg.2 w)
    have e:=nonneg_of_mul_nonneg_left f (sub_pos.2 B)
    exact sub_pos.1 (l.te (sub_nonneg.1 e)):Y (LX P Q X q v)<Y (LX P Q X q u)))) a.2.2.1
  apply nD.2
  intro i C j a
  let⟨c,C⟩:=Fm.1 C
  let⟨b,a⟩:=Fm.1 a
  exact le_antisymm (not_lt.1 (WK j i a C (FR.1 c)))
   (not_lt.1 (WK i j C a (FR.1 b)))
 have C:=WA.ID (n:=#A) zero_lt_one K (λu _ i h=>(M1.1 h).1) hw D hc
 simp only[one_pow,mul_one,one_mul] at C
 refine le_trans (Nm _ ?_) C
 simp only[star,fF]
 rw[fT]
 apply Fs
 intro u _
 rw[←fF]
 apply le_trans (Fc (t:=(H u).image f) ?_) fl
 intro x r
 let⟨g,r⟩:=Fm.1 r
 rw[l] at g
 obtain⟨i,C,rfl⟩:=Fi.1 g
 exact Fi.2 ⟨i,Fm.2 ⟨C,r⟩,rfl⟩
end
def RH P Q(L:Finset ι)(A:Finset V) k:=∀x∈A,k<=#(star P Q L x)
lemma RH.sub(h:RH P Q L A k)(s:B⊆A):RH P Q L B k:=λx X=>h x (s X)
lemma Uq.sub(h:Uq P Q L)(s:J⊆L):Uq P Q J:=λi hi j H=>h i (s hi) j (s H)
lemma Uq.Rh(h:Uq P Q L)(f:∀i∈L,Q i≠0) (d:RH P Q L A k)(K:3<=k):#A*k^3<=343*(k^2*#L+#L^2):=by
 by_cases he:k=3
 ·subst k
  have:=(by
   have E (x)(X:x∈A):∃t:ι×ι,t∈L×ˢ L∧t.1≠t.2∧tH P Q x t.1∧tH P Q x t.2:=by
    obtain⟨i,j,_,T,a,_,e,_⟩:=fw.1 (K.t (d x X))
    exact⟨(i,j),Fp.2 ⟨(Fm.1 T).1,(Fm.1 a).1⟩,e,(Fm.1 T).2,(Fm.1 a).2⟩
   rcases A.eN with b|b
   ·simp[b]
   obtain⟨x,X⟩:=b
   obtain⟨t,_⟩:=E x X
   let:Nonempty (ι×ι):=⟨t⟩
   choose! f hf using E
   rw[sq,←FC]
   refine Fl f (λy Y=>(hf y Y).1) ?_
   intro y Y z Z c
   have H:=hf z Z
   rw[←c] at H
   obtain⟨M,n,T,a⟩:=hf y Y
   exact h _ (Fp.1 M).1 _ (Fp.1 M).2 n y z T a H.2.2.1 H.2.2.2:#A<=#L^2)
  simp
  omega
 let r:=k/4
 have S:0<r:=by unfold r;omega
 have a:4*r<=k:=by unfold r;omega
 have e:k<=7*r:=by unfold r;omega
 have H:=zc h f A S
 let l:#A*(4*r)<=∑x∈A,#(star P Q L x):=by
  simpa using Fs (s:=A) λx X=>a.t (d x X)
 let c:=(Nm _ l).t H
 calc _<=#A*(7*r)^3:=by gcongr
  _=343*(#A*r^3):=by ring
  _<=343*(r^2*#L+#L^2):=Nm _ (by nlinarith[c])
  _<=_:=by gcongr;omega
lemma cll(h:Uq P Q L)(a:∀i∈L,Q i≠0) (r:RH P Q L A k)(K:3<=k)(l:#(Tu P Q L A)<=38*k^2):#A*k<=13377*#(Tu P Q L A):=by
 let J:=Tu P Q L A
 have T:J⊆L:=Ff ..
 have H:=(h.sub T).Rh (λi hi=>a i (T hi)) (by
  intro x X
  refine le_trans (r x X) (Fc ?_)
  intro i hi
  obtain⟨l,H⟩:=Fm.1 hi
  refine Fm.2 ⟨Fm.2 ⟨l,?_⟩,H⟩
  obtain⟨t,rfl⟩:=H
  exact⟨t,X⟩) K
 apply NO _ (show 0<k^2 by bound)
 calc _=#A*k^3:=by ring
  _<=343*(k^2*#J+#J^2):=H
  _<=343*(k^2*#J+38*k^2*#J):=by
   rw[sq #J];gcongr
  _=13377*#J*k^2:=by ring
lemma bsc{α}(C:Finset (Finset α)):#(bC C)<=∑B∈C,#B:=fB
lemma vG{w:Finset V->Nat}{N:Nat}(M:0<N)(K:0<k) (e:∑B∈W,w B<=N*(19*k^2)) (F:∀B∈W,#B*N<=#A) (G:∀B∈W,w B<=38*k^2->#B*k<=13377*w B):2*(∑B∈W,#B)*k<=#A*k+26754*(∑B∈W,w B):=by
 let g (B):=w B<=38*k^2
 let H:=W.filter g
 let D:=W.filter (λB=>¬g B)
 have h:(∑B∈H,#B)*k<=13377*(∑B∈W,w B):=by
  rw[sM]
  refine le_trans (Fs (g:=λB=>13377*w B) (λB b=>G B (Fm.1 b).1 (Fm.1 b).2)) ?_
  rw[←fm]
  exact Nm _ (sO (Ff ..))
 have S:=calc
  _<=∑B∈D,w B:=by
   simpa using Fs (s:=D) (λB b=>(not_le.1 (show ¬w B<=38*k^2 from(Fm.1 b).2)).le)
  _<=_:=(sO (Ff ..)).t e
 have f:2*#D<=N:=by
  apply NO _ (show 0<19*k^2 by positivity)
  convert S using 1
  ring
 have a:2*(∑B∈D,#B)<=#A:=by
  apply NO _ M
  rw[mul_assoc,sM]
  have d:=by
   simpa using Fs (s:=D) (λB b=>F B (Fm.1 b).1)
  exact(Nm 2 d).t (by rw[←mul_assoc,mul_comm #A];gcongr)
 have c:(∑B∈H,#B)+(∑B∈D,#B)=∑B∈W,#B:=sF _ _ _
 rw[←c]
 nlinarith only[h,Nl k a]
lemma OH(h:OD P Q L)(H:B0 p m)(n:p≠0) (r:RH P Q L A k)(K:3<=k):#(A.filter λx=>eval x p=0)*k<=3*(#L*m):=by
 let Z:=A.filter λx=>eval x p=0
 calc _=∑ _x∈Z,k:=by simp[Z]
  _<=∑x∈Z,3*(#(star P Q L x)-2):=Fs λx X=>by
   have:=r x (Fm.1 X).1
   omega
  _<=_:=by rw[←fm];exact Nm _ (ons (A:=Z) h H n (λ_ X=>(Fm.1 X).2))
lemma OJ{N:Nat}(h:OD P Q L)(u:Uq P Q L) (c:∀i∈L,Q i≠0)(d:RH P Q L A k) (K:3<=k)(e:k<=N)(l:#L<=N^2):#A*k^2<=1016868*#L*N:=by
 obtain⟨r,H,a⟩:∃r:Nat,N<=2^r*k∧2^r*k<=2*N:=by
  have H:∃r:Nat,N<=2^r*k:=⟨N,(Nf (n:=N)).le.trans (Nr _ (by omega))⟩
  refine⟨tN H,tf H,?_⟩
  have e:tN H=0∨∃r,tN H=r+1:=Nat.eq_zero_or_eq_succ_pred _|>.imp_right λh=>⟨_,h⟩
  rcases e with a|⟨r,a⟩
  ·rw[a,pow_zero,one_mul];omega
  have lt:=not_le.1 (aT H (show r<tN H by omega))
  rw[a,pow_succ]
  nlinarith only[lt]
 have b:#A*k<=508434*#L*2^r:=by
  let j:=c;let o:=d;let q:=l.t (Np H 2)
  obtain⟨W,p,T,n,t⟩:=Par A r
  let m:=2^r
  have M:0< m:=by unfold m;positivity
  let w (B:Finset V):=#(Tu P Q L B)
  have c:∑B∈W,w B<=#L*(19*m):=by
   refine le_trans (T.bd t P Q L) (Nm _ ?_)
   change 18*m+1<=19*m
   omega
  have a:∑B∈W,w B<=m^3*(19*k^2):=calc
   _<=(m*k)^2*(19*m):=c.t (Nl _ q)
   _=_:=by ring
  have f:=vG (by positivity) (show 0<k by omega) a T.s6
   (λB d=>cll u j (o.sub (T.sub B d)) K)
  let Z:=A.filter λx=>eval x p=0
  have S:#Z*k<=3*(#L*(18*m)):=OH h t n o K
  have e:#A<=#Z+∑B∈W,#B:=by
   have H:A⊆Z∪bC W:=by
    intro x X
    by_cases s:eval x p=0
    ·exact Fu _ (Fm.2 ⟨X,s⟩)
    exact Fr _ (T.xv x X s)
   exact(Fc H).t ((FU ..).t (NA
    (bsc W) _))
  change #A*k<=508434*#L*m
  nlinarith only[Nl k e,S,f,c]
 rw[sq,←mul_assoc]
 refine(Nl k b).t ?_
 rw[mul_assoc]
 exact(Nm _ a).t (le_of_eq (by ring))
end NY.SK
end
section
open Finset MvPolynomial
open scoped Classical
namespace NY.GK
variable{ι:Type*}{L:Finset ι}{m:Nat}
section
def Mee(P Q:ι->V) i j(t:Real):=Q i≠Q j∧P i+t•Q i=P j+t•Q j
def My(P Q:_)(L:Finset ι) m:=∃i∈L,∃(S:Finset Real)(j:Real->ι),m<#S∧(∀t∈S,j t∈L∧Mee P Q i (j t) t)∧(Pb (Q i) S (λt=>Q (j t))∨QB (Q i) S (λt=>Q (j t)))
lemma yF(P Q:ι->V)(v:L.Nonempty) (Y:∀i∈L,Q i 0=1)(s3:#L*(3*m+1)<(m+1)^3) (T:ι->Finset Real)(d:∀i∈L,42*m<#(T i)) (g:∀i∈L,∀t∈T i,∃j∈L,Mee P Q i j t):My P Q L m:=by
 obtain⟨J,D,u,i,F,z,s,l,I,M,w,y⟩:=JI P Q v Y s3
 have x:∀j∈L,uY J.F D (P j) (Q j):=by
  intro j b
  refine⟨l _ b,λp X h=>i7 (T:=T j) X ?_ ?_⟩
  ·have q:=d j b
   omega
  intro t H
  obtain⟨k,K,e,o⟩:=g _ b t H
  apply h t (Q k)
  refine⟨by rw[o];exact AG (l k K) _,?_⟩
  intro a A
  have W:=congrFun A 0
  rw[Pi.smul_apply,smul_eq_mul,Y k K,Y j b,mul_one] at W
  exact e (by rw[A,←W,one_smul])
 let j:=λt=>if h:t∈T i then(g i F t h).choose else i
 have b (t:Real)(H:t∈T i):j t∈L∧Mee P Q i (j t) t:=by
  simp only[j,dif_pos H]
  exact(g i F t H).choose_spec
 have n:Fan J.F D (P i) (Q i) (T i) (λt=>Q (j t)):=by
  refine⟨l _ F,by have:=d i F;omega,?_,?_⟩
  ·intro t H
   obtain⟨c,-,r⟩:=b _ H
   rw[r]
   let C:=P (j t);let E:=Q (j t);let G:=t;refine⟨AG (x _ c).1 G,λp X h=>AG ((x _ c).2 p X ?_) G⟩
   intro t z Z
   have e:C+t•E=C+G•E+(t-G)•E:=by rw[add_assoc,←add_smul];ring_nf
   rw[e] at Z⊢
   exact h _ z Z
  ·intro t H a A
   obtain⟨c,e,-⟩:=b _ H
   have W:=congrFun A 0
   rw[Pi.smul_apply,smul_eq_mul,Y _ c,Y i F,mul_one] at W
   exact e (by rw[A,←W,one_smul])
 obtain⟨S,B,f,h⟩:=J.dtc s I n y M w
 exact⟨i,F,S,j,by have:=d i F;omega,λt H=>b t (B H),h⟩
structure oG(L:Finset ι)(P Q:ι->V)(E:ι->ι->Prop)(a:ι->ι->Real)
:Prop where
 unit:∀i∈L,Q i 0=1
 symm:∀i∈L,∀j∈L,E i j->E j i
 meet:∀i∈L,∀j∈L,E i j->Mee P Q i j (a i j)
 inj:∀i∈L,∀j∈L,E i j->∀k∈L,E i k->a i j=a i k->j=k
def EC(L:Finset ι)(E:ι->ι->Prop):Nat:=∑i∈L,#(L.filter (E i))
variable{P Q:ι->V}{E:ι->ι->Prop}{a:ι->ι->Real}
lemma oG.subset{K:Finset ι}(h:oG L P Q E a)(s:K⊆L):oG K P Q E a:=⟨λi hi=>h.unit i (s hi),λi hi j J=>h.symm i (s hi) j (s J),λi hi j J=>h.meet i (s hi) j (s J),λi hi j J H k b=>h.inj i (s hi) j (s J) H k (s b)⟩
lemma oG.erase(h:oG L P Q E a){i}(p:i∈L):EC L E<=EC (L.erase i) E+2*#(L.filter (E i)):=by
 let S:=L.erase i
 let s:=es i L
 let c:∀j∈S,#(L.filter (E j))=#(S.filter (E j))+if E i j then 1 else 0:=by
  intro j J
  let b:E j i↔E i j:=⟨h.symm j (s J) i p,h.symm i p j (s J)⟩
  rw[(ie p).s,filter_insert]
  by_cases e:E i j
  ·grind
  rw[if_neg (mt b.1 e),if_neg e,add_zero]
 let H:#(S.filter (E i))<=#(L.filter (E i)):=Fc (ff _ s)
 unfold EC
 rw[←add_sum_erase L _ p]
 change(L.filter (E i)).card+(∑j∈S,#(L.filter (E j)))<=(∑j∈S,#(S.filter (E j)))+2*#(L.filter (E i))
 rw[fc rfl c,Fd]
 have f:(∑j∈S,if E i j then 1 else 0)<=#(L.filter (E i)):=by
  simpa only[fF] using H
 omega
lemma kg(h:oG L P Q E a)(s3:4*#L<=m^2) (Kw:¬My P Q L m):EC L E<=84*m*#L:=by
 induction L using iE with
 |_ L ih=>
  by_cases s:L.Nonempty
  ·let e:#L*(3*m+1)<(m+1)^3:=by
    nlinarith[Nl (3*m+1) s3,Nz (m^3)]
   let⟨i,C,d⟩:∃i∈L,#(L.filter (E i))<=42*m:=by
    by_contra! g
    apply Kw
    apply yF P Q s h.unit e _
    ·intro i C
     have n:SI (a i) (L.filter (E i):Set ι):=by
      intro j b k d
      obtain⟨H,J⟩:=Fm.1 b
      obtain⟨c,K⟩:=Fm.1 d
      exact h.inj _ C _ H J _ c K
     rw[cI n];exact g i C
    ·intro i C t T
     obtain⟨j,b,rfl⟩:=Fi.1 T
     obtain⟨H,e⟩:=Fm.1 b
     exact⟨j,H,h.meet i C j H e⟩
   let b:=erase_ssubset C
   let H:=h.subset b.1
   let D:¬My P Q _ m:=by
    rintro⟨j,J,S,g,F,f,B⟩
    exact Kw ⟨j,b.1 J,S,g,F,λt T=>⟨b.1 (f _ T).1,(f _ T).2⟩,B⟩
   let l:=ih _ b H ((Nm 4 (Fc b.1)).t s3) D
   have A:=h.erase C
   rw[(card_erase_add_one C).s,mul_add,mul_one]
   omega
  ·simp[Fh.1 s,EC]
end
end NY.GK
end
section
open Finset Filter
open scoped Classical ComplexConjugate Topology
open Complex (I)
namespace NY.DG
section
def m5(x:P1):Complex:=(x.1+x.2)/2
def Tr(x:P1):Complex:=I*(x.2-x.1)/2
def pos(x:P1):GK.V:=![0,(m5 x).re,(m5 x).im]
def vL(x:P1):GK.V:=![1,(Tr x).re,(Tr x).im]
def f5(x:GK.V):Complex:=⟨x 1,x 2⟩
@[simp] theorem psz x:pos x 0=0:=rfl
@[simp] theorem V9 x:vL x 0=1:=rfl
@[simp] theorem Jl x:f5 (pos x)=m5 x:=rfl
@[simp] theorem vl x:f5 (vL x)=Tr x:=rfl
lemma Ga x y:f5 (x+y)=f5 x+f5 y:=rfl
lemma Bs(a:Real) x:f5 (a•x)=(a:Complex)*f5 x:=by apply Ct<;>simp[f5]
lemma Hx{x y}(h:x 0=y 0)(e:f5 x=f5 y):x=y:=by
 ext i
 fin_cases i
 ·exact h
 ·exact congrArg Complex.re e
 ·exact congrArg Complex.im e
lemma LY x:x.1=m5 x+I*Tr x:=by
 unfold m5 Tr
 linear_combination ((x.1-x.2)/2)*CQ
lemma gH x:x.2=m5 x-I*Tr x:=by
 unfold m5 Tr
 linear_combination ((x.2-x.1)/2)*CQ
abbrev GM:=GK.Mee pos vL
variable{x y:P1}{s t:Real}
abbrev qn(h:GM x y t):=by
 let e:=congrArg f5 h.2
 simpa[Ga,Bs,Jl,vl] using e
lemma Wu(h:GM x y t):Tr y-Tr x≠0:=λe=>h.1 (Hx rfl (sub_eq_zero.1 e).s)
lemma BZ(h:GM x y t)(H:GM x y s):t=s:=by
 apply CO
 apply mul_right_cancel₀ (Wu h)
 linear_combination-(qn h)+(qn H)
lemma Ee(h:GM x y t):y.1-x.1=(-(t:Complex)+I)*(Tr y-Tr x)∧y.2-x.2=(-(t:Complex)-I)*(Tr y-Tr x):=by
 constructor
 ·rw[LY y,LY x]
  linear_combination-(qn h)
 ·rw[gH y,gH x]
  linear_combination-(qn h)
lemma Qa(h:GM x y t):eu y x:=by
 let⟨H,a⟩:=Ee h
 unfold eu
 rw[H,a,norm_mul,norm_mul,←(show conj (-(t:Complex)+I)=-(t:Complex)-I by simp[sub_eq_add_neg]),Cc]
lemma OM(h:m5 x+(t:Complex)*Tr x=m5 y+(t:Complex)*Tr y) (e:x≠y):GM x y t:=by
 refine⟨?_,Hx (by simp) (by simpa only [Ga,Bs,Jl,vl] using h)⟩
 intro H
 let v:Tr x=Tr y:=congrArg f5 H
 rw[v] at h
 let m:=add_right_cancel h
 exact e (Pe (by rw[LY x,LY y,v,m]) (by rw[gH x,gH y,v,m]))
lemma IY{u}{l a:Real}(U:u 0=0) (h:l•vL y=u+a•vL x):(l:Complex)*(Tr y-Tr x)=f5 u:=by
 let e:=congrFun h 0
 simp[Pi.smul_apply,Pi.add_apply,smul_eq_mul,V9,mul_one,U,zero_add] at e
 subst a
 let H:=congrArg f5 h
 simp[Ga,Bs] at H
 linear_combination H
lemma YD{S}(g:S.Nonempty){j:Real->P1} (h:∀t∈S,GM x (j t) t) (B:GK.Pb (vL x) S (λt=>vL (j t))):∃f:MG,∀t∈S,f (j t).1=(j t).2:=by
 let⟨u,U,s⟩:=B
 let m:f5 u≠0:=by
  let⟨t,T⟩:=g
  let⟨l,a,L,e⟩:=s t T
  rw[←IY U e]
  exact mul_ne_zero (Cz.2 L) (Wu (h t T))
 let b:=f5 u/conj (f5 u)
 let C:b*conj (f5 u)=f5 u:=div_mul_cancel₀ _ (by simpa using m)
 refine⟨⟨0,b,x.2-b*conj x.1⟩,?_⟩
 intro t T
 let⟨l,a,L,e⟩:=s t T
 let n:=IY U e
 let⟨c,d⟩:=Ee (h t T)
 let i:(l:Complex)*((j t).1-x.1)=(-(t:Complex)+I)*f5 u:=by rw[c,←n];ring
 have k:(l:Complex)*((j t).2-x.2)=(-(t:Complex)-I)*f5 u:=by rw[d,←n];ring
 have H:=congrArg (conj:Complex->Complex) i
 simp only[map_mul,map_sub,map_add,map_neg,cR,cJ] at H
 change 0*(j t).1+b*conj (j t).1+(x.2-b*conj x.1)=(j t).2
 apply mul_left_cancel₀ (Cz.2 L)
 linear_combination b*H-k+(-(t:Complex)-I)*C
end
end NY.DG
end
section
open Finset Filter
open scoped Classical ComplexConjugate Topology
namespace NY.DG
open Complex (I)
section
def Gs(S:Finset Real)(f:Real->Complex):=∃A B C:Complex,∀t∈S,f t=A*(t:Complex)^2+B*t+C
lemma qo(p q r s:Fin 3->Complex):∃a b c e:Complex,(a≠0∨b≠0∨c≠0∨e≠0)∧∀i,a*p i+b*q i+c*r i+e*s i=0:=by
 let f:=![p,q,r,s]
 let h:¬LinearIndependent Complex f:=λhi=>have C:=hi.fintype_card_le_finrank;by simp at C
 let⟨g,G,i,hi⟩:=ny.1 h
 refine⟨g 0,g 1,g 2,g 3,?_,?_⟩
 ·by_contra! h
  apply hi
  let⟨d,k,l,m⟩:=h
  fin_cases i
  ·exact d
  ·exact k
  ·exact l
  ·exact m
 ·intro j
  let H:=congrFun G j
  rw[Fin.sum_univ_four] at H
  simpa[f,add_assoc] using H
lemma xf{S:Finset Real}{p q r s:Real->Complex}(P:Gs S p) (i:Gs S q)(j:Gs S r)(Q:Gs S s):∃a b c e:Complex,(a≠0∨b≠0∨c≠0∨e≠0)∧∀t∈S,a*p t+b*q t+c*r t+e*s t=0:=by
 let⟨A,B,C,P⟩:=P
 let⟨D,E,F,i⟩:=i
 let⟨G,H,K,j⟩:=j
 let⟨L,M,N,Q⟩:=Q
 let⟨a,b,c,e,n,g⟩:=qo ![A,B,C] ![D,E,F] ![G,H,K] ![L,M,N]
 let h:a*A+b*D+c*G+e*L=0:=g 0
 let d:a*B+b*E+c*H+e*M=0:=g 1
 have f:a*C+b*F+c*K+e*N=0:=g 2
 refine⟨a,b,c,e,n,λt T=>?_⟩
 grind
variable{P:Finset Complex}{S:Finset Real}{j:Real->P1}{x:P1}
lemma q2(p:Gn P)(H:∀t∈S,(j t).1∈P) (M:2<#(S.image (λt=>(j t).1))) (h:∀t∈S,GM x (j t) t) (i:GK.QB (vL x) S (λt=>vL (j t))):∃f:MG,∀t∈S,f (j t).1=(j t).2:=by
 let⟨u,v,J,K,A,B,C,D⟩:=i
 let l:=λt:Real=>-(A*t^2+B*t+C)/2
 let L:∀t∈S,l t≠0∧(l t:Complex)*(Tr (j t)-Tr x)=f5 u+(t:Complex)*f5 v:=by
  intro t T
  let⟨z,Z,e⟩:=D t T
  let E:=congrFun e 0
  simp only[Pi.smul_apply,Pi.add_apply,smul_eq_mul,V9,J,K,zero_add,add_zero,mul_one,mul_zero] at E
  change z=l t at E
  subst z
  refine⟨Z,?_⟩
  let d:=congrArg f5 e
  simp only[Ga,Bs,vl] at d
  change(l t:Complex)*Tr (j t)=f5 u+(l t:Complex)*Tr x+(t:Complex)*f5 v at d
  linear_combination d
 let g:Gs S (λt=>l t):=by
  refine⟨-(A:Complex)/2,-(B:Complex)/2,-(C:Complex)/2,λt _=>?_⟩
  unfold l
  push_cast
  ring
 let⟨a,b,c,e⟩:=g
 refine(let q:∀t∈S,l t≠0:=(λt T=>(L t T).1);let r:Gs S _:=⟨a,b,c,e⟩;let s:Gs S (λt=>(l t:Complex)*(j t).1):=(?_);let k:Gs S (λt=>(l t:Complex)*(j t).2):=(?_);show ∃f:MG,∀t∈S,f (j t).1=(j t).2 by
  obtain⟨a,b,c,e,o,m⟩:=xf s (show Gs S (λt=>conj ((λt=>↑(l t)*(j t).1) t)) by
   let⟨A,B,C,e⟩:=s
   exact⟨conj A,conj B,conj C,λt T=>by simp[e _ T]⟩) r k
  have g:∀t∈S,a*(j t).1+b*conj (j t).1+c+e*(j t).2=0:=by
   intro t T
   have h:=m _ T
   simp only[map_mul,cR] at h
   apply mul_left_cancel₀ (Cz.2 (q t T))
   linear_combination h
  have n:e≠0:=by
   rintro rfl
   have H:=ft.2 H
   obtain⟨rfl,rfl,rfl⟩:=p _ H M a b c (by
    intro z Z
    obtain⟨t,T,rfl⟩:=Fi.1 Z
    simpa using g _ T)
   simp at o
  refine⟨⟨-a/e,-b/e,-c/e⟩,λt T=>?_⟩
  change-a/e*(j t).1+-b/e*conj (j t).1+-c/e=(j t).2
  field_simp
  linear_combination-(g t T))
 ·refine⟨a*x.1-f5 v,b*x.1-f5 u+I*f5 v,c*x.1+I*f5 u,λt T=>?_⟩
  linear_combination (l t:Complex)*(Ee (h t T)).1+(-(t:Complex)+I)*(L t T).2+x.1*(e t T)
 ·refine⟨a*x.2-f5 v,b*x.2-f5 u-I*f5 v,c*x.2-I*f5 u,λt T=>?_⟩
  linear_combination (l t:Complex)*(Ee (h t T)).2+(-(t:Complex)-I)*(L t T).2+x.2*(e t T)
end
end NY.DG
end
section
open Finset
open scoped Classical ComplexConjugate
open Complex (I)
namespace NY.SK
open NY.GK NY.DG
variable{X Y:Finset Complex}{L:Finset P1}{k m N:Nat}{i j l:P1}{x y:V}
lemma Oi(hi:tH DG.pos vL x i):x=DG.pos i+x 0•vL i:=by
 obtain⟨t,rfl⟩:=hi
 simp
lemma Og(H:tH DG.pos vL x i)(h:tH DG.pos vL x j)(n:i≠j):GM i j (x 0):=by
 apply OM _ n
 simpa[Ga,Bs,Jl,vl] using congrArg f5 ((Oi H).s.t (Oi h))
lemma unique L:Uq DG.pos vL L:=λi _ j _ n x y hi h K J=>have e:=BZ (Og hi h n) (Og K J n);(Oi hi).t (by rw[e];exact(Oi K).s)
lemma uF(p:tH DG.pos vL x i)(J:tH DG.pos vL x j)(n:i≠j):i.1≠j.1:=by
 let h:=Og p J n
 let H:-(x 0:Complex)+I≠0:=by
  intro e
  have:=congrArg Complex.im e
  simp at this
 exact Ne.symm (sub_ne_zero.1 ((Ee h).1.s ▸ mul_ne_zero H (Wu h)))
lemma Spn(h:(Tr j-Tr i).re*(Tr l-Tr i).im-(Tr j-Tr i).im*(Tr l-Tr i).re≠0):SW (vL i) (vL j) (vL l):=by
 simp only[CR,Cs] at h
 let a:=(Tr j).re-(Tr i).re
 let b:=(Tr j).im-(Tr i).im
 let c:=(Tr l).re-(Tr i).re
 let e:=(Tr l).im-(Tr i).im
 let D:=a*e-b*c
 let n:D≠0:=h
 intro v
 let u:=v 1-v 0*(Tr i).re
 let w:=v 2-v 0*(Tr i).im
 let r:=(u*e-w*c)/D
 let s:=(a*w-b*u)/D
 let H:r*a+s*c=u:=by
  apply mul_right_cancel₀ n
  rw[add_mul,mul_right_comm r,mul_right_comm s,show r*D=_ from div_mul_cancel₀ _ n,show s*D=_ from div_mul_cancel₀ _ n]
  unfold D;ring
 let d:r*b+s*e=w:=by
  apply mul_right_cancel₀ n
  rw[add_mul,mul_right_comm r,mul_right_comm s,show r*D=_ from div_mul_cancel₀ _ n,show s*D=_ from div_mul_cancel₀ _ n]
  unfold D;ring
 refine⟨v 0-r-s,r,s,?_⟩
 ext t
 fin_cases t
 ·simp;ring
 ·change v 1=(v 0-r-s)*(Tr i).re+r*(Tr j).re+s*(Tr l).re
  unfold a c u at H
  linear_combination-H
 ·change v 2=(v 0-r-s)*(Tr i).im+r*(Tr j).im+s*(Tr l).im
  unfold b e w at d
  linear_combination-d
lemma nk(h:Gn X){a b c:Complex}(A:a∈X)(o:b∈X)(hc:c∈X) (B:a≠b)(d:a≠c)(f:b≠c):(c-a)*conj (b-a)≠(b-a)*conj (c-a):=by
 intro g
 have s:({a,b,c}:Finset Complex)⊆X:=by
  grind
 have H:=h _ s (by simp[B,d,f]) (conj (b-a)) (-(b-a)) ((b-a)*conj a-a*conj (b-a)) (by
   intro z Z
   simp only[fN,fG] at Z
   rcases Z with rfl|rfl|rfl
   ·ring
   ·rw[map_sub];ring
   ·simp only[map_sub] at g⊢
    linear_combination g)
 exact sub_ne_zero.2 (Ne.symm B) (neg_eq_zero.1 H.2.1)
lemma dbl{A:Finset V}(Z:RH DG.pos vL L A 2) (hl:#L<=N^2)(Q:¬My DG.pos vL L (2*N)):#A<=168*N*#L:=by
 have H (x)(r:x∈A):∃i j:P1,i∈L∧j∈L∧tH DG.pos vL x i∧tH DG.pos vL x j∧i≠j:=by
  obtain⟨i,s,j,J,w⟩:=oc.1 (Z x r)
  exact⟨i,j,(Fm.1 s).1,(Fm.1 J).1,(Fm.1 s).2,(Fm.1 J).2,w⟩
 choose! f g z using H
 let E (i j:P1):=∃x∈A,(f x=i∧g x=j)∨(f x=j∧g x=i)
 choose! b B using(show ∀i j,E i j->∃x∈A,(f x=i∧g x=j)∨(f x=j∧g x=i) from λi j u=>u)
 have u (i j:P1)(h:E i j):i∈L∧j∈L∧tH DG.pos vL (b i j) i∧tH DG.pos vL (b i j) j∧i≠j:=by
  obtain⟨r,u⟩:=B i j h
  obtain⟨c,n,o,p,q⟩:=z _ r
  rcases u with⟨s,J⟩|⟨J,s⟩
  ·simp only[s,J] at c n o p q
   exact⟨c,n,o,p,q⟩
  simp only[s,J] at c n o p q
  exact⟨n,c,p,o,Ne.symm q⟩
 have C:oG L DG.pos vL E (λi j=>b i j 0):=by
  constructor
  ·exact λ_ _=>rfl
  ·rintro i _ j _ ⟨x,r,e⟩
   exact⟨x,r,Or.symm e⟩
  ·intro i _ j _ e
   obtain⟨_,_,s,J,w⟩:=u _ _ e
   exact Og s J w
  ·intro i _ j _ e l _ d F
   have c:=(u _ _ e).2.2.1
   have n:=(u _ _ d).2.2.1
   have I:b i j=b i l:=(Oi c).t (by rw[F];exact(Oi n).s)
   have S:=(B _ _ d).2
   rw[←I] at S
   rcases(B _ _ e).2 with⟨s,J⟩|⟨J,s⟩<;>rcases S with⟨h,k⟩|⟨k,h⟩<;>grind
 have m:=kg C (by nlinarith) Q
 rw[show 84*(2*N)=168*N by ring] at m
 let T:=L.sigma (λi=>L.filter (E i))
 have W:#T=EC L E:=by
  simp only[T,nT,EC]
  refine fc rfl λa _=>congrArg card ?_
  ext
  simp only[Fm]
 refine le_trans (b:=#T) ?_ (W.le.trans m)
 refine Fl (λx=>(⟨f x,g x⟩:(_:P1)×P1)) ?_ ?_
 ·intro x r
  obtain⟨s,J,_⟩:=z x r
  exact fM.2 ⟨s,Fm.2 ⟨J,⟨x,r,Or.inl ⟨rfl,rfl⟩⟩⟩⟩
 intro x r y P k
 obtain⟨s,J,K,M,w⟩:=z x r
 have v:=z y P
 have D:f x=f y:=congrArg Sigma.fst k
 have G:g x=g y:=congrArg (λt:(_:P1)×P1=>t.2) k
 rw[←D,←G] at v
 exact unique L _ s _ J w _ _ K M v.2.2.1 v.2.2.2.1
lemma xJ{A:Finset V}(h:Gn X)(u:∀t∈L,t.1∈X) (r:RH DG.pos vL L A k)(K:2<=k)(H:k<=N) (a:#L<=N^2)(M:¬My DG.pos vL L (2*N)):#A*k^2<=1016868*#L*N:=by
 rcases K.eq_or_lt with e|e
 ·subst k
  have:=dbl r a M
  rw[mul_right_comm _ #L]
  norm_num
  nlinarith only[this,Nz #A]
 exact OJ (by
  intro x i T j d l f J c e
  obtain⟨T,H⟩:=Fm.1 T
  obtain⟨d,a⟩:=Fm.1 d
  obtain⟨f,b⟩:=Fm.1 f
  have n:=nk h (u i T) (u j d) (u l f) (uF H a J) (uF H b c) (uF a b e)
  apply Spn
  intro g
  have S:(Tr l-Tr i)*conj (Tr j-Tr i)=(Tr j-Tr i)*conj (Tr l-Tr i):=by
   apply Ct
   ·simp only[Cx,Cj,cj];ring
   ·simp only[Cu,Cj,cj]
    linear_combination 2*g
  apply n
  rw[(Ee (Og H a J)).1,(Ee (Og H b c)).1,map_mul,map_mul]
  linear_combination (-(x 0:Complex)+I)*conj _*S:OD DG.pos vL L) (unique L) (λi _ e=>by have:=congrFun e 0;simp at this) r e H a
section
structure Tw(τ:Complex->Complex):Prop where
 iso:∀z w,‖τ z-τ w‖=‖z-w‖
 p5:∀f:MG,∃g:MG,∀z:Complex,f z=τ (g z)
variable{τ:Complex->Complex}
lemma Tw.inj(h:Tw τ):fI τ:=λz w e=>sub_eq_zero.1 (norm_eq_zero.1 (by rw[←h.iso,e,sub_self,norm_zero]))
lemma Vw:Tw id:=⟨λ_ _=>rfl,λf=>⟨f,λ_=>rfl⟩⟩
lemma wj:Tw (conj:Complex->Complex):=by
 constructor
 ·intro z w
  rw[←map_sub,Cc]
 intro f
 refine⟨⟨conj f.b,conj f.a,conj f.c⟩,λz=>?_⟩
 simp
 ring
def T2(τ:Complex->Complex)(i:P1):P1:=(i.1,τ i.2)
lemma Tw.prn(h:Tw τ):fI (T2 τ):=λ_ _ e=>Pe (Prod.mk.inj e).1 (h.inj (Prod.mk.inj e).2)
lemma Tw.d9(_h:Tw τ)(hi:i∈L.image (T2 τ))(u:L⊆X×ˢ X):i.1∈X∧∃z∈X,τ z=i.2:=by
 obtain⟨t,h,rfl⟩:=Fi.1 hi
 let⟨a,b⟩:=Fp.1 (u h)
 exact⟨a,t.2,b,rfl⟩
lemma fwf{S}{a:Real->P1}(h:Tw τ) (p:rE X)(P:L⊆X×ˢ X) (e:∀t∈S,a t∈L.image (T2 τ)∧GM i (a t) t)
{o}(O:τ o=i.2):#S<=3*#(S.image λt=>(a t).1):=by
 let A:SI a _:=by
  let k:∀t∈S,GM i (a t) t:=λt T=>(e t T).2
  intro t T u U e
  exact BZ (k t T) (e.s ▸ k u U)
 choose! g hg using λt T=>(h.d9 (e t T).1 P).2
 apply cM
 intro z _
 refine(Fl g ?_ ?_).t (p o ‖z-i.1‖)
 ·intro t T
  let⟨H,b⟩:=Fm.1 T
  exact Fm.2 ⟨(hg t H).1,by rw[←b,←h.iso,O,(hg t H).2];exact(Qa (e t H).2).s⟩
 ·intro t T s U f
  let⟨H,b⟩:=Fm.1 T
  let⟨d,c⟩:=Fm.1 U
  exact A H d (Pe (b.t c.s) (by rw[←(hg t H).2,←(hg s d).2,f]))
end
end NY.SK
end
section
open Finset Filter
open scoped Classical ComplexConjugate Topology
namespace NY.DG
section
open Complex (I)
section
def yl z:=I*(z+1)/(z-1)
variable{x y t:P1}{P:Finset Complex}{z:Complex}
abbrev yy(Z:‖z‖=1)(e:z≠1):=show _=yl z by
 apply Complex.conj_eq_iff_re.1
 rw[yl,map_div₀,map_mul,map_add,map_sub,map_one,cJ]
 let T:conj z≠1:=λh=>e (by simpa[h] using uX Z)
 rw[div_eq_div_iff (sub_ne_zero.2 T) (sub_ne_zero.2 e)]
 linear_combination (-2*I)*uX Z
lemma cyl{w}(Z:z≠1)(W:w≠1)(h:yl z=yl w):z=w:=by
 rw[yl,yl,div_eq_div_iff (sub_ne_zero.2 Z) (sub_ne_zero.2 W)] at h
 apply mul_left_cancel₀ cZ
 linear_combination (-1/2:Complex)*h
end
end
end NY.DG
end
section
open Finset
open scoped Classical ComplexConjugate
namespace NY.Sw
section
namespace Circle
abbrev Lb:=Complex×Real
def Pa(u:Lb) z:=‖z-u.1‖=u.2
variable{u v:Lb}{x y z w:Complex}{B:Finset Complex}{U:Finset Lb}
lemma cpr(h:Pa u x):(x-u.1)*conj (x-u.1)=((u.2:Complex))^2:=by
 rw[Cm,Cn,show ‖x-u.1‖=u.2 from h]
 push_cast
 rfl
lemma SCN(X:Pa u x)(Y:Pa u y)(k:Pa v x)(K:Pa v y) (h:x≠y):(u.1-v.1)*conj (x-u.1)=(conj u.1-conj v.1)*(y-u.1):=by
 let p:=(cpr X).t (cpr Y).s
 let q:=(cpr k).t (cpr K).s
 grind
lemma wP{S}(ne:u≠v) (s:∀x∈S,Pa u x∧Pa v x):#S<=2:=by
 by_contra! h
 let⟨x,X,y,Y,z,Z,p,q,r⟩:=fW.1 h
 let⟨X,k⟩:=s _ X
 let⟨Y,K⟩:=s _ Y
 let⟨Z,b⟩:=s _ Z
 let H:=SCN X Y k K p
 let a:=SCN X Z k b q
 let n:u.1≠v.1:=by
  intro e
  unfold Pa at X k
  rw[e] at X
  exact ne (Pe e (X.s.t k))
 exact r (sub_left_inj.1 (mul_left_cancel₀ (sub_ne_zero.2 (λh=>n (by simpa using congrArg (conj:Complex->Complex) h))) (H.s.t a)))
def mts u v:={z:Complex|u≠v∧Pa u z∧Pa v z}
def X(w z:Complex):=(w*z).re
def Y(w z:Complex):=(w*z).im
def Gd w(U:Finset Lb)(B:Finset Complex):=∀u∈U,∀v∈U,u≠v->∀x∈B,∀z,Pa u z->Pa v z->X w z=X w x->z=x
lemma WY U (B:Finset Complex):∃w,w≠(0:Complex)∧SI (X w) (↑B:Set Complex)∧Gd w U B:=by
 let J:(⋃u∈(U:Set Lb),⋃v∈(U:Set Lb),mts u v).Finite:=U.finite_toSet.biUnion λu _=>U.finite_toSet.biUnion λv _=>by
   by_contra j
   obtain⟨s,J,h⟩:=Set.Infinite.exists_subset_card_eq j 3
   obtain⟨x,X⟩:=fC.1 (show 0<#s by omega)
   have:=wP (J X).1 (λz Z=>(J Z).2) (S:=s)
   omega
 let a:=B∪J.toFinset;let⟨w,K,h⟩:∃w,w≠(0:Complex)∧SI (X w) (↑a:Set Complex):=by
  let⟨t,T⟩:=((a×ˢ a).image λp=>(p.1.re-p.2.re)/(p.1.im-p.2.im)).exists_notMem
  refine⟨⟨1,t⟩,λh=>?_,?_⟩
  ·have:=congrArg Complex.re h
   simp at this
  intro x H y Y L
  simp only[X,Cx,one_mul] at L
  by_cases e:x.im=y.im
  ·rw[e] at L
   exact Ct (sub_left_inj.1 L) e
  apply False.elim
  apply T
  exact Fi.2 ⟨(x,y),Fp.2 ⟨H,Y⟩,(div_eq_iff (sub_ne_zero.2 e)).2 (by dsimp;linarith)⟩
 let e (x)(H:x∈B):x∈B∪J.toFinset:=Fu _ H
 refine⟨w,K,λx H y Y=>h (e x H) (e y Y),?_⟩
 intro u l v A ne x H z Z k L
 refine h (Fr _ (J.mem_toFinset.2 ?_)) (e x H) L
 exact SU l (SU A (⟨ne,Z,k⟩))
end Circle
end
end NY.Sw
end
section
open Finset
open scoped Classical ComplexConjugate
namespace NY.Sw.Circle
section
def dH w(u:Lb) t:=(‖w‖*u.2)^2-(t-X w u.1)^2
def g2 w(b:Bool) u t:=Y w u.1+(if b then Rs (dH w u t) else-Rs (dH w u t))
def mK w b u z:=Pa u z∧g2 w b u (X w z)=Y w z
def atX(w:Complex)(b:Bool)(u:Lb)(t:Real):Complex:=(⟨t,g2 w b u t⟩:Complex)/w
variable{u v:Lb}{w x y z:Complex}{s t:Real}{b:Bool}
lemma dsc w(u:Lb) z:(‖w‖*‖z-u.1‖)^2=(X w z-X w u.1)^2+(Y w z-Y w u.1)^2:=by
 rw[←norm_mul,mul_sub,Complex.sq_norm,cN]
 simp[X,Y,CR,Cs,sq]
lemma Zi(h:Pa u z):dH w u (X w z)=(Y w z-Y w u.1)^2:=by
 unfold dH
 rw[←show ‖z-u.1‖=u.2 from h,dsc w u z]
 ring
lemma yk(h:Pa u z) w:mK w true u z∨mK w false u z:=by
 rcases le_total (Y w u.1) (Y w z) with l|l
 ·left
  refine⟨h,?_⟩
  simp[g2,Zi h,RS,abs_of_nonneg (sub_nonneg.2 l)]
 ·right
  refine⟨h,?_⟩
  simp[g2,Zi h,RS,abs_of_nonpos (sub_nonpos.2 l)]
lemma dj(H:Pa u x)(Y:Pa u y) (l:X w x<=t)(r:t<=X w y):0<=dH w u t:=by
 have q:=le_of_eq (Zi (w:=w) Y).s
 have h:=(sq_nonneg _).t (le_of_eq (Zi (w:=w) H).s)
 have k:=(sq_nonneg _).t q
 unfold dH at h k⊢
 rcases le_total t (X w u.1) with m|m
 ·nlinarith[mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 m)]
 ·nlinarith[mul_nonneg (sub_nonneg.2 r) (sub_nonneg.2 m)]
lemma Gg w b u:Continuous (g2 w b u):=by cases b<;>unfold g2 dH<;>simp<;>fun_prop
lemma xy(hw:w≠0):X w (atX w b u t)=t∧Y w (atX w b u t)=g2 w b u t:=by
 unfold X Y atX
 grind
abbrev onr(j:w≠0)(r:0<=u.2)(d:0<=dH w u t):=show mK w b u _ by
 let⟨H,a⟩:=xy (b:=b) (u:=u) (t:=t) j
 refine⟨?_,by rw[H,a]⟩
 apply mul_left_cancel₀ (norm_ne_zero_iff.2 j)
 apply(sq_eq_sq₀ (by positivity) (by positivity)).1
 rw[dsc w u _,H,a]
 let h:(g2 w b u t-Y w u.1)^2=dH w u t:=by
  cases b<;>simp[g2,Rq d]
 rw[h]
 unfold dH
 ring
lemma common(W:w≠0)(U:0<=u.2)(V:0<=v.2) (d:0<=dH w u t)(D:0<=dH w v t) (h:g2 w b u t=g2 w b v t):∃z,mK w b u z∧mK w b v z∧X w z=t:=by
 refine⟨atX w b u t,onr W U d,?_,(xy W).1⟩
 rw[show atX w b u t=atX w b v t by rw[atX,atX,h]]
 exact onr W V D
end
section
open WA
section
structure Rw(B:Finset Complex)(U:Finset Lb) where
 w:Complex
 hw:w≠0
 g0:Gd w U B
 p:Nat->Complex
 M1:∀i<#B,p i∈B
 xv:B=(range #B).image p
 kT:∀i j,i<j->j<#B->X w (p i)<X w (p j)
lemma hsR B U:Nonempty (Rw B U):=by
 let⟨w,T,h,H⟩:=WY U B
 let⟨p,t,s,o⟩:∃p:Nat->Complex,(∀i<#B,p i∈B)∧B=(range #B).image p/\∀i j,i<j->j<#B->X w (p i)<X w (p j):=by
  let S:=B.image (X w)
  have e:#S=#B:=cI h
  let f:=S.orderEmbOfFin e
  have K (i:Fin #B):∃x∈B,X w x=f i:=Fi.1 (S.orderEmbOfFin_mem e i)
  choose g hg a using K
  let p (i:Nat):=if hi:i<#B then g ⟨i,hi⟩ else 0
  have t (i)(hi:i<#B):p i∈B:=by simpa[p,hi] using hg ⟨i,hi⟩
  have H (i)(hi:i<#B):X w (p i)=f ⟨i,hi⟩:=by
   simpa[p,hi] using a ⟨i,hi⟩
  refine⟨p,t,?_,?_⟩
  ·apply Subset.antisymm
   ·intro z Z
    have c:X w z∈Sr f:=by
     rw[show Sr f=(S:Set Real) from S.range_orderEmbOfFin e]
     exact FM _ Z
    obtain⟨i,hi⟩:=c
    exact Fi.2 ⟨i.1,FR.2 i.2,h (t _ i.2) Z ((H _ i.2).t hi)⟩
   ·exact ft.2 λi hi=>t _ (FR.1 hi)
  ·intro i j b J
   rw[H i (b.t J),H j J]
   exact f.strictMono b
 exact⟨⟨w,T,H,p,t,s,o⟩⟩
namespace Rw
variable{B:Finset Complex}{U:Finset Lb}(r:Rw B U) {b:Bool}{u v:Lb}{i j:Nat}
def hT b u:=(range #B).filter λi=>mK r.w b u (r.p i)
def Z i:=X r.w (r.p i)
def vZ b i u:=g2 r.w b u (r.Z i)
lemma MH:i∈r.hT b u↔i<#B∧mK r.w b u (r.p i):=by simp[hT]
lemma mono(h:i<=j)(J:j<#B):r.Z i<=r.Z j:=by
 rcases h.eq_or_lt with rfl|e
 ·exact le_rfl
 ·exact(r.kT i j e J).le
lemma bound(h:OC (r.hT b) i u):i<#B∧0<=dH r.w u (r.Z i):=by
 let⟨⟨x,X,l⟩,⟨y,Y,p⟩⟩:=h
 let⟨_,X,_⟩:=r.MH.1 X
 let⟨H,Y,_⟩:=r.MH.1 Y
 let P:=p.tl H
 exact⟨P,dj X Y (r.mono l P) (r.mono p H)⟩
lemma QH(h:inG (r.hT b) i u):i+1<#B∧∀t,r.Z i<t->t<r.Z (i+1)->0<=dH r.w u t:=by
 let⟨⟨x,X,l⟩,⟨y,Y,p⟩⟩:=h
 let⟨_,X,_⟩:=r.MH.1 X
 let⟨a,Y,_⟩:=r.MH.1 Y
 exact⟨(by omega),λt T H=>dj X Y ((r.mono l (by omega)).t T.le) (H.le.trans (r.mono p a))⟩
lemma clm(H:∀u∈U,0<=u.2)(P:u∈U)(V:v∈U) (s:OC (r.hT b) i u)(S:OC (r.hT b) i v)(ne:u≠v):r.vZ b i u=r.vZ b i v↔i∈r.hT b u∧i∈r.hT b v:=by
 constructor
 ·intro h
  let⟨p,d⟩:=r.bound s
  let⟨z,q,Q,Z⟩:=common r.hw (H _ P) (H _ V) d (r.bound S).2 h
  have:=r.g0 _ P _ V ne _ (r.M1 i p) z q.1 Q.1 Z
  subst z
  exact⟨r.MH.2 ⟨p,q⟩,r.MH.2 ⟨p,Q⟩⟩
 ·intro⟨h,k⟩
  exact(r.MH.1 h).2.2.t (r.MH.1 k).2.2.s
abbrev cZc(c:∀u∈U,0<=u.2)(M:u∈U)(d:v∈U)(ne:u≠v):=by
 let T:=(range #B).filter λi=>C7 (r.hT b) (r.vZ b) i u v
 let H (i)(hi:i∈T):∃z,i+1<#B∧Pa u z∧Pa v z∧r.Z i<X r.w z∧X r.w z<r.Z (i+1):=by
  let⟨_,S,V,p,q⟩:=Fm.1 hi
  let⟨h,s⟩:=r.QH S
  let⟨t,l,j,e⟩:∃a,(r.Z i)<a∧a<(r.Z i.succ)∧g2 r.w b u a=g2 r.w b v a:=by
   have e:=(Gg r.w b u).sub (Gg r.w b v)
   obtain⟨a,⟨A,B⟩,K⟩:=intermediate_value_Ioo (r.mono (NC i) h) e.continuousOn (show(0:Real)∈SO _ _ from⟨sub_neg.2 p,sub_pos.2 q⟩)
   exact⟨a,A,B,sub_eq_zero.1 K⟩
  let⟨z,k,L,a⟩:=common r.hw (c _ M) (c _ d) (s t l j) ((r.QH V).2 t l j) e
  exact⟨z,h,k.1,L.1,a.s ▸ l,a.s ▸ j⟩
 choose! f hf using H
 let lt (i)(hi:i∈T)(j)(J:j∈T)(h:i<j):X r.w (f i)<X r.w (f j):=(hf i hi).2.2.2.2.te (r.mono h (FR.1 (Fm.1 J).1))|>.trans (hf j J).2.2.2.1
 let C:SI f (↑T:Set Nat):=by
  intro i hi j J K
  rcases lt_trichotomy i j with l|m|l
  ·exact False.elim ((lt i hi j J l).ne (congrArg (X r.w) K))
  ·exact m
  ·exact False.elim ((lt j J i hi l).ne (congrArg (X r.w) K.s))
 change #T<=2
 rw[←cI C]
 refine wP ne ?_
 grind
end Rw
end
end
end NY.Sw.Circle
end
section
open Finset
open scoped Classical ComplexConjugate
namespace NY.Sw
section
namespace Circle
variable{B:Finset Complex}{U:Finset Lb}{t k:Nat}
lemma Crc B (T:0<t)(K:0<k) (a:∀u∈U,0<=u.2) (M:∀x y:Complex,x≠y->#(U.filter λu=>Pa u x∧Pa u y)<=t):t*k^2*(∑u∈U,#(B.filter (Pa u)))<=2*t*k^2*#U+6*t^2*#B*k^3+4*#U^2:=by
 obtain⟨r⟩:=hsR B U
 have S (b):t*k^2*(∑u∈U,#(r.hT b u))<=t*k^2*#U+3*t^2*#B*k^3+2*#U^2:=by
  refine WA.ID T K (F:=r.vZ b) (λu _ i hi=>(r.MH.1 hi).1) ?_ (λ_ _ l _ m=>r.clm a l m) (λ_ l _ m=>r.cZc a l m)
  intro i j c
  by_cases J:j<#B
  ·refine le_trans (Fc ?_) (M _ _ (λe=>(r.kT i j c J).ne (congrArg (X r.w) e)))
   intro u l
   obtain⟨l,hi,J⟩:=Fm.1 l
   exact Fm.2 ⟨l,(r.MH.1 hi).2.1,(r.MH.1 J).2.1⟩
  ·rw[iT (λu _ h=>J (r.MH.1 h.2).1),cE]
   exact Nz _
 have H:=Nm (t*k^2) (Fs (s:=U) λu _=>by
  have L:B.filter (Pa u)⊆(r.hT true u∪r.hT false u).image r.p:=by
   intro z Z
   obtain⟨Z,e⟩:=Fm.1 Z
   rw[r.xv] at Z
   obtain⟨i,hi,rfl⟩:=Fi.1 Z
   refine Fi.2 ⟨i,?_,rfl⟩
   rcases yk e r.w with h|h
   ·exact Fu _ (Fm.2 ⟨hi,h⟩)
   ·exact Fr _ (Fm.2 ⟨hi,h⟩)
  exact(Fc L).t (fl.trans (FU _ _)))
 rw[Fd,mul_add] at H
 refine H.t ((Na (S true) (S false)).t ?_)
 exact le_of_eq (by ring)
end Circle
open NY.Sw.Circle
def cQ(A:Finset Complex) t:=∀x y:Complex,x≠y->#(A.filter λa=>‖x-a‖=‖y-a‖)<=t
def gh(A:Finset Complex)(D:Finset Real)(x:Complex):=A.filter λa=>‖x-a‖∈D
def d3 A D x:=#(gh A D x)
def Ru(D:Finset Real):=∀d∈D,0<=d
variable{A B:Finset Complex}{D:Finset Real}{k t:Nat}
lemma ID B (T:0<t)(K:0<k) (a:cQ A t)(d:Ru D):t*k^2*(∑x∈B,d3 A D x)<=2*t*k^2*(#A*#D)+6*t^2*#B*k^3+4*(#A*#D)^2:=by
 have h:=Crc B T K (λu j=>d _ (Fp.1 j).2) (λx y h=>by
  refine le_trans (Fl Pf ?_ ?_) (a x y h)
  ·intro u j
   obtain⟨j,X,Y⟩:=Fm.1 j
   exact Fm.2 ⟨(Fp.1 j).1,Eq.trans X (Eq.symm Y)⟩
  ·intro u j v S e
   have j:=(Fm.1 j).2.1
   have S:=(Fm.1 S).2.1
   unfold Pa at j S
   rw[e] at j
   exact Pe e (j.s.t S))
 rwa[(λA B D=>(by
  simp only[d3,gh,fF,fP,Pa]
  rw[fT]
  apply fc rfl
  intro a _
  rw[fT]
  apply fc rfl
  intro x _
  simp[eq_comm]:(∑x∈B,d3 A D x)=∑u∈A×ˢ D,#(B.filter (Pa u)))),←FC]
end
end NY.Sw
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.Sw
section
variable{A B:Finset Complex}{D:Finset Real}{a n C h t l r k:Nat}
lemma rh(h:0<r)(g:r<=l):∃k:Nat,0<k∧r*k<=l∧l<=2*r*k:=by
 let k:=l/r
 have K:=vs g h
 refine⟨k,K,Nv ..,?_⟩
 let z:l<r*(k+1):=by rw[mul_comm];exact(NI h).1 (lS k)
 exact(z.le.trans (Nm r (show k+1<=2*k by omega))).t (le_of_eq (by ring))
lemma D9 A D x:d3 A D x<=#A:=FF ..
lemma RCH(T:0<t)(c:cQ A t)(g:Ru D) (j:12*t<=l)(d:∀x∈B,l<=d3 A D x):#B*l^3<=(24*t)^2*(4*t*l^2*(#A*#D)+8*(#A*#D)^2):=by
 obtain⟨k,K,H,b⟩:=rh (by omega) j
 have i:#B*l<=∑x∈B,d3 A D x:=by
  simpa using Fs d
 have e:=(Nm (t*k^2) i).t (ID B T K c g)
 have f:12*t^2*#B*k^3<=t*k^2*(#B*l):=by
  rw[show 12*t^2*#B*k^3=t*k^2*(#B*(12*t*k)) by ring]
  gcongr
 have p:t*k^2*(#B*l)<=4*t*k^2*(#A*#D)+8*(#A*#D)^2:=by
  linarith
 have L:k<=l:=(Nt _ (by omega)).t H
 calc _<=#B*l*(2*(12*t)*k)^2:=by rw[show #B*l^3=#B*l*l^2 by ring];gcongr
  _=(24*t)^2*(k^2*(#B*l)):=by ring
  _<=(24*t)^2*(t*k^2*(#B*l)):=by
   gcongr
   exact Nt _ T
  _<=_:=Nm _ (p.t (by gcongr))
def bound t a C:=(24*t)^2*(4*t*a^2*(a*C)+8*(a*C)^2)
lemma Uh(T:0<t)(c:cQ A t)(d:Ru D) (H:#A<=a*n)(e:#D<=C*n) (L:12*t<=l)(b:∀x∈B,l<=d3 A D x):#B*l^3<=bound t a C*n^4:=by
 rcases B.eN with h|⟨x,X⟩
 ·simp[h]
 let h:=(b _ X).t ((D9 ..).t H)
 calc _<=_:=RCH T c d L b
  _<=(24*t)^2*(4*t*(a*n)^2*(a*n*(C*n))+8*(a*n*(C*n))^2):=by gcongr
  _=_:=by unfold bound;ring
lemma rch(T:0<t)(f:cQ A t)(i:Ru D) (d:#A<=a*n)(e:#D<=C*n) (b:0<r)(m:12*t*r<=n)(g:∀x∈B,n<=r*d3 A D x):#B<=bound t a C*(2*r)^3*n:=by
 let k:=n/r
 have K:12*t<=k:=(NV b).2 m
 have H:r*k<=n:=Nv _ _
 have c:n<=2*r*k:=by
  have j:n<r*(k+1):=by rw[mul_comm];exact(NI b).1 (lS k)
  nlinarith
 have u:=Uh T f i d e K (B:=B) (λx X=>le_of_mul_le_mul_left (H.t (g _ X)) b)
 apply le_of_mul_le_mul_right _ (pow_pos (show n>0 by nlinarith) 3)
 calc _<=#B*(2*r*k)^3:=by gcongr
  _=#B*k^3*(2*r)^3:=by ring
  _<=_:=Nl _ u
  _=_:=by ring
end
section
variable{ι J:Type*}
section
lemma swt S(T:_)(p:ι->J->Prop)[∀i j,Decidable (p i j)]:(∑i∈S,#(T.filter (p i)))=∑j∈T,#(S.filter λi=>p i j):=by
 simp only[fF]
 exact fT
lemma uw S(f:ι->Nat){b}(h:∀i∈S,f i<=b):(∑i∈S,f i)<=#S*b:=by simpa using Fs h
lemma l7 S(f:ι->Nat){b}(h:∀i∈S,b<=f i):#S*b<=∑i∈S,f i:=by simpa using Fs h
structure YJ(D:Finset Real)(n:Nat)(A:Finset Complex):Prop where
 s3:#A=n
 f5:cQ A 2
 c5:∀x∈A,∀y∈A,‖x-y‖∈D
def wJ(F:Finset ι)(X:ι->Finset Complex) z:=#(F.filter λi=>z∈X i)
def Hv(F:Finset ι) X(U:Finset Complex) r:=U.filter λz=>#F<=r*wJ F X z
variable{F:Finset ι}{X:ι->Finset Complex}{U A B:Finset Complex} {D:Finset Real}{a n C h t l r k:Nat}
lemma t5(F:Finset ι) X V:(∑z∈V,wJ F X z)=∑i∈F,#(X i∩V):=by
 unfold wJ
 rw[swt V F _]
 exact fc rfl λi _=>by congr 1;ext z;simp[and_comm]
lemma yL(f:F.Nonempty)(x:∀i∈F,#(X i∩A)<=t) (w:∀z∈A,#F<=r*wJ F X z):#A<=r*t:=by
 apply le_of_mul_le_mul_right _ (fC.2 f)
 calc _<=_:=l7 _ _ w
  _=r*∑i∈F,#(X i∩A):=by rw[←fm,t5]
  _<=r*(#F*t):=Nm _ (uw _ _ x)
  _=_:=by ring
lemma Hs(f:F.Nonempty)(c:∀i∈F,YJ D n (X i)):#(Hv F X U r)<=r*n:=by
 apply yL f _ (λz Z=>(Fm.1 Z).2)
 exact λi hi=>(Fc FL).t (c i hi).s3.le
lemma vY(f:F.Nonempty)(c:∀i∈F,YJ D n (X i)):cQ (Hv F X U r) (2*r):=by
 intro x y e
 rw[mul_comm]
 apply yL f _ (λz Z=>(Fm.1 (Fm.1 Z).1).2)
 intro i h
 refine le_trans (Fc ?_) ((c _ h).f5 _ _ e)
 grind
lemma ql(F:Finset ι) X U r:r*(∑z∈U \ Hv F X U r,wJ F X z)<=#U*#F:=by
 rw[fm]
 refine(uw _ _ (b:=#F) ?_).t (Nl _ (Fc fS))
 intro z Z
 let⟨Z,e⟩:=mem_sdiff.1 Z
 exact le_of_not_gt λh=>e (Fm.2 ⟨Z,h.le⟩)
end
end
section
variable{ι:Type*}{F:Finset ι}{X:ι->Finset Complex}{U A:Finset Complex} {D:Finset Real}{a n C h t l r k:Nat}
def f6 C:=2*C+12+8*C^2
lemma Hy(F:Finset ι)(X:ι->Finset Complex)(U:Finset Complex)(h:r<=t):Hv F X U r⊆Hv F X U t:=by
 intro z Z
 obtain⟨Z,e⟩:=Fm.1 Z
 exact Fm.2 ⟨Z,e.t (Nl _ h)⟩
lemma yR(d:#D<=C*n)(b:Ru D)(hu:#U<=h^3*n) (J:F.Nonempty)(L:∀i∈F,YJ D n (X i))(c:0<h)(f:h<=n) (g:0<r)(H:A⊆Hv F X U (2*r))(M:∀x∈A,r*wJ F X x<=#F):(∑x∈A,wJ F X x*d3 U D x)<=2*f6 C*h^2*n^2*#F:=by
 have e:(∑x∈A,d3 U D x)<=f6 C*(2*r)*h^2*n^2:=by
  refine le_trans (sO H) ?_
  let a:=Hv F X U (2*r);let l:=2*r;let m:=b;let t:#a<=l*n:=Hs J L;let u:cQ a (2*l):=vY J L;let v:0<l:=(by positivity);let w:=f;obtain⟨k,K,H,b⟩:=rh c w
  rw[(λa B D=>(by
   unfold d3 gh
   rw[swt B a (λx y=>‖x-y‖∈D)]
   exact fc rfl λy _=>by simp_rw [norm_sub_rev y]:∑x∈B,d3 a D x=∑x∈a,d3 B D x))]
  apply le_of_mul_le_mul_left _ (show 0<2*l*k^2 by positivity)
  have f:=ID U (by positivity) K u m
  refine f.t ?_
  have p:2*(2*l)*k^2*(#a*#D)<=2*l*k^2*(2*C*l*h^2*n^2):=by
   calc _<=2*(2*l)*k^2*(l*n*(C*n))*h^2:=(Nm _ (NM t d)).t (Nr _ (by positivity))
    _=_:=by ring
  have q:6*(2*l)^2*#U*k^3<=2*l*k^2*(12*l*h^2*n^2):=by
   calc _<=6*(2*l)^2*(h^3*n)*k^3:=by gcongr
    _=6*(2*l)^2*(h^2*n)*k^2*(h*k):=by ring
    _<=6*(2*l)^2*(h^2*n)*k^2*n:=Nm _ H
    _=_:=by ring
  have s:4*(#a*#D)^2<=2*l*k^2*(8*C^2*l*h^2*n^2):=by
   calc _<=4*(l*n*(C*n))^2:=by gcongr
    _=4*(l*C*n)^2*n^2:=by ring
    _<=4*(l*C*n)^2*(2*h*k)^2:=by gcongr
    _=_:=by ring
  exact(Na (Na p q) s).t (le_of_eq (by unfold f6;ring))
 apply le_of_mul_le_mul_left _ g
 rw[fm]
 calc _<=∑x∈A,#F*d3 U D x:=Fs λx j=>by rw[←mul_assoc];exact Nl _ (M _ j)
  _=#F*∑x∈A,d3 U D x:=(fm _ _ _).s
  _<=_:=Nm _ e
  _=_:=by ring
end
section
variable{ι:Type*}{F:Finset ι}{X:ι->Finset Complex}{U A:Finset Complex} {D:Finset Real}{a n C h t l r k m j:Nat}
lemma shr(d:#D<=C*n)(b:Ru D)(v:#U<=(2^m)^3*n)
  (u:F.Nonempty)(J:∀i∈F,YJ D n (X i))(E:∀i∈F,X i⊆U)
  (c:2^m<=n):∃G⊆F,G.Nonempty∧#F<=2^(3*m+1)*#G∧∃V:Finset Complex,#V<=4*(3*m+2)*f6 C*(2^m)^2*n∧∀i∈G,X i⊆V:=by
 let⟨z,Z,h⟩:∃z∈Hv F X U (2^(3*m+1)),d3 U D z<=4*(3*m+2)*f6 C*(2^m)^2*n:=by
  let V:=Hv F X U (2^(3*m+1))
  have f:#F*n<=2*∑z∈V,wJ F X z:=by
   unfold V
   rw[pow_succ',mul_comm 3 m,pow_mul]
   exact(let a:=(2^m)^3;let e:0<a:=(by positivity);show #F*n<=2*(∑z∈Hv F X U (2*a),wJ F X z) by
    have H:2*(∑z∈U \ Hv F X U (2*a),wJ F X z)<=#F*n:=by
     apply le_of_mul_le_mul_left _ e
     calc
      _=2*a*(∑z∈U \ Hv F X U (2*a),wJ F X z):=by ring
      _<=_:=((ql F X U (2*a)).t (Nl _ v))
      _=_:=by ring
    let M:(∑z∈U \ Hv F X U (2*a),wJ F X z)+(∑z∈Hv F X U (2*a),wJ F X z)=#F*n:=(tF (Ff ..)).t (by
      rw[t5]
      exact(fc rfl (λi hi=>by rw[eL.2 (E _ hi),(J _ hi).s3])).t
       (by simp))
    omega)
  let a:=2^m;let g:0<a:=(by positivity);let l:=3*m+1;have T:(∑x∈Hv F X U (2^l),wJ F X x*d3 U D x)<=(l+1)*(2*f6 C*a^2*n^2*#F):=by
   induction l with
   | zero=>
    rw[Nat.zero_add,one_mul,pow_zero]
    exact yR d b v u J g c (r:=1) (by decide)
     (Hy _ _ _ (by decide)) (λx _=>by rw[one_mul];exact FF _ _)
   | succ l ih=>
    rw[pow_succ',add_mul _ 1,one_mul]
    have E:=Hy F X U (show 2^l<=2*(2^l) by omega)
    rw[←tF E,add_comm]
    refine Na ih (yR d b v u J g c (by positivity) fS ?_)
    intro x f
    obtain⟨z,e⟩:=mem_sdiff.1 f
    exact le_of_not_gt λa=>e (Fm.2 ⟨(Fm.1 z).1,a.le⟩)
  let L:=4*(3*m+2)*f6 C*(2^m)^2*n
  by_contra! h
  have H:∑z∈V,wJ F X z*(L+1)<=∑z∈V,wJ F X z*d3 U D z:=Fs λz Z=>Nm _ (h z Z)
  rw[←sM] at H
  have b:#F*n*(L+1)<=#F*n*L:=by
   calc
    _<=_:=Nl _ f
    _=2*((∑z∈V,wJ F X z)*(L+1)):=by ring
    _<=_:=Nm 2 (H.t T)
    _=_:=by unfold L;ring
  have:0<#F*n:=nP (fC.2 u) ((by positivity:0<2^m).te c)
  exact(Nat.not_succ_le_self L) (le_of_mul_le_mul_left b this)
 let M:=(Fm.1 Z).2
 refine⟨F.filter _,Ff _ _,fC.1 (Ns (lt_of_lt_of_le (fC.2 u) M)),M,gh U D z,h,?_⟩
 intro i hi x H
 let⟨hi,Z⟩:=Fm.1 hi
 exact Fm.2 ⟨E i hi H,(J i hi).c5 _ Z _ H⟩
lemma sqp(h:4<=m):m^2<=2^m:=by induction m,h using Nat.le_induction with
 |base=>simp |succ m hm ih=>
  rw[pow_succ 2 m]
  nlinarith
def sto C j:=(40*f6 C*(12*j+12)+4)*(12*j+12)
def t9 C j:=(2^sto C j)^3
lemma ke(h:sto C j<=m):∃a< m,4*(3*m+2)*f6 C*(2^m)^2<=(2^a)^3∧(3*m+1)*j+(9*j+3)*a<=(9*j+3)*m:=by
 let r:=12*j+12
 let v:=m/r
 let c:0<r:=by unfold r;omega
 let hv:40*f6 C*r+4<=v:=(NV c).2 h
 have x:4<=v:=by omega
 have M:r*v<=m:=Nv _ _
 have f:m<=2*r*v:=by
  have e:=(NI c).1 (lS v)
  nlinarith
 have H:4*(3*m+2)*f6 C<=2^v:=by
  refine le_trans ?_ (sqp x)
  have L:1<=m:=by nlinarith
  calc _<=20*m*f6 C:=Nl _ (by omega)
   _<=20*(2*r*v)*f6 C:=by gcongr
   _=40*f6 C*r*v:=by ring
   _<=v*v:=Nl _ (by omega)
   _=_:=by ring
 let a:=2*m/3+v
 have d:v+2*m<=a*3:=by unfold a;omega
 have b:a*3<=2*m+3*v:=by unfold a;omega
 unfold r at M
 refine⟨a,by nlinarith,?_,?_⟩
 ·rw[←pow_mul,←pow_mul]
  exact(Nl _ H).t ((pow_add 2 v (m*2)).ge.t (NL (by decide) (by omega)))
 ·nlinarith[Nm (3*j+1) b]
end
section
variable{ι J:Type*}{F:Finset ι}{X:ι->Finset Complex}{U A:Finset Complex} {D:Finset Real}{a n C h t l r k m j:Nat}
lemma pea(H:F.Nonempty)(f:ι->Nat){b} (h:#F*b<=r*(∑i∈F,f i)):∃i∈F,b<=r*f i:=by
 let⟨i,p,e⟩:=F.mi f H
 refine⟨i,p,le_of_mul_le_mul_left ?_ (fC.2 H)⟩
 exact h.t ((Nm r (uw _ _ e)).t (le_of_eq (by ring)))
def Ov(X:ι->Finset Complex)(z:ι×ι):=#(X z.1∩X z.2)
def pr(F:Finset ι) X n r:=(F×ˢ F).filter λz=>n<=r*Ov X z
lemma Px(H:0<n)(u:#U<=h*n) (L:∀i∈F,#(X i)<=n)(M:∀i∈F,n<=r*#(X i∩U)):#F^2<=2*(r^2*h)*#(pr F X n (2*(r^2*h))):=by
 rw[sq,←FC]
 apply let a:=F×ˢ F;let d:=r^2*h;let g:=H;let j:=Ov X;λ(B:∀i∈a,j i<=n)(h:#a*n<=d*(∑i∈a,j i))=>by
  let G:=a.filter λi=>n<=2*d*j i
  have H:G⊆a:=Ff _ _
  have x:2*d*(∑i∈a \ G,j i)<=#a*n:=by
   rw[fm]
   refine(uw _ _ (b:=n) ?_).t (Nl _ (Fc fS))
   intro i T
   obtain⟨T,e⟩:=mem_sdiff.1 T
   exact le_of_not_gt λh=>e (Fm.2 ⟨T,h.le⟩)
  have y:2*d*(∑i∈G,j i)<=2*d*#G*n:=by
   rw[mul_assoc _ #G]
   exact Nm _ (uw _ _ (λi T=>B _ (H T)))
  rw[←tF H] at h
  change #a<=2*d*#G
  exact le_of_mul_le_mul_right (by linarith[h,x,y]) g
 ·intro p t
  exact(Fc FL).t (L _ (Fp.1 t).1)
 let e:#F*n<=r*(∑z∈U,wJ F X z):=by
  rw[t5,fm]
  exact l7 _ _ M
 let Z:(∑z∈U,wJ F X z)^2<=#U*(∑z∈U,(wJ F X z)^2):=by simpa only[Nat.cast_id] using sq_sum_le_card_mul_sum_sq (s:=U) (f:=wJ F X)
 apply le_of_mul_le_mul_right _ H
 calc _=(#F*n)^2:=by rw[FC];ring
  _<=_:=Np e 2
  _<=r^2*(h*n*(∑p∈F×ˢ F,Ov X p)):=by
   rw[mul_pow]
   exact Nm _ (Z.t (NM u (by
    have e (z):(wJ F X z)^2=#((F×ˢ F).filter λp=>z∈X p.1∩X p.2):=by
     rw[sq,wJ,←FC]
     congr 1
     ext p
     simp only[Fm,Fp,fi]
     tauto
    simp_rw [e]
    rw[swt U _ _]
    exact Fs λp _=>Fc (λz Z=>(Fm.1 Z).2))))
  _=_:=by ring
def t6 C j:=2*(1^2*t9 C j)
lemma Ew(d:#D<=C*n)(b:Ru D) (u:∀i∈F,YJ D n (X i))(M:F.Nonempty) (f:∀i∈F,X i⊆U)(E:#U<=(2^m)^3*n) (H:2^m<=n)(j:Nat):∃G⊆F,G.Nonempty∧#F^j<=2^((9*j+3)*m)*#G^j∧∃i∈G,#G<=t6 C j*#(G.filter λk=>n<=t6 C j*#(X i∩X k)):=by
 let⟨G,g,J,T,V,v,K⟩:=(let l:=d;let p:=b;let t:=H;show ∃G⊆F,G.Nonempty/\#F^j<=2^((9*j+3)*m)*#G^j/\∃V:Finset Complex,#V<=t9 C j*n/\∀i∈G,X i⊆V by
  induction m using Nat.strong_induction_on generalizing F U with
  |ind m ih=>
   by_cases h:sto C j<=m
   ·obtain⟨a,c,b,B⟩:=ke h
    obtain⟨G,g,J,T,V,v,K⟩:=shr l p E M u f t
    obtain⟨S,s,q,H,L⟩:=ih a c (λi hi=>u i (g hi)) J K (v.t (Nl n b)) ((NL (by decide) c.le).t t)
    refine⟨S,s.t g,q,?_,L⟩
    calc _<=_:=Np T j
     _=2^((3*m+1)*j)*#G^j:=by rw[mul_pow,pow_mul]
     _<=_:=Nm _ H
     _=2^((3*m+1)*j+(9*j+3)*a)*#S^j:=by rw[pow_add,mul_assoc]
     _<=_:=Nl _ (NL (by decide) B)
   ·refine⟨F,Subset.rfl,M,Nt _ (by positivity),U,E.t ?_,f⟩
    exact Nl _ (Np (NL (by decide) (not_le.1 h).le) 3))
 refine⟨G,g,J,T,(let e:=t6 C j;let A:#G^2<=e*#(pr G X n e):=(Px (X:=X) (r:=1) ((by positivity:0<2^m).te H) v (λi hi=>(u i (g hi)).s3.le) ?_);by
  rw[pr,fF,fP,sq] at A
  unfold Ov at A
  simp only[fF]
  exact pea J _ A)⟩
 intro i hi
 rw[one_mul,eL.2 (K i hi),(u i (g hi)).s3]
end
section
variable{ι:Type*}{F:Finset ι}{X Y:ι->Finset Complex}{U A:Finset Complex} {D:Finset Real}{a n C h t l r k m j:Nat}
def lnd t a C r:=bound t a C*(2*r)^3
lemma vJ(T:0<t)(H:0<a)(hc:0<C)(b:0<r):0<lnd t a C r:=by unfold lnd bound;positivity
lemma ja(T:0<t)(H:cQ A t)(e:Ru D) (c:#A<=a*n)(d:#D<=C*n) (g:0<r)(f:12*t*r<=n)(u:∀i∈F,YJ D n (Y i)) (J:∀i∈F,n<=r*#(Y i∩A)):#(F.biUnion Y)<=lnd t a C r*n:=by
 apply rch T H e c d g f
 intro x b
 obtain⟨i,S,b⟩:=Fb.1 b
 refine(J i S).t (Nm _ (Fc ?_))
 intro z Z
 obtain⟨Z,H⟩:=fi.1 Z
 exact Fm.2 ⟨H,(u i S).c5 _ b _ Z⟩
def EB h C r:=lnd (2*(4*r*h)) (4*r*h) C (2*r)
def Xn h r:=12*(2*(4*r*h))*(2*r)
lemma Tra(e:0<h)(f:0<r)(c:Ru D)(d:#D<=C*n) (b:Xn h r<=n)(L:#U<=h*n)(J:F.Nonempty) (u:∀i∈F,YJ D n (X i))(M:∀i∈F,YJ D n (Y i)) (x:∀i∈F,X i⊆U)(y:∀i∈F,n<=r*#(Y i∩X i)):∃G⊆F,#F<=2*#G∧#(G.biUnion Y)<=EB h C r*n:=by
 have H:0<n:=lt_of_lt_of_le (by unfold Xn;positivity) b
 obtain⟨G,g,T,h⟩:∃G⊆F,#F<=2*#G∧∀i∈G,n<=2*r*#(Y i∩Hv F X U (4*r*h)):=by
  let a:=H;let j:=e
  let V:=Hv F X U (4*r*h)
  let G:=F.filter λi=>n<=2*r*#(Y i∩V)
  have b:G⊆F:=Ff _ _
  refine⟨G,b,?_,λi hi=>(Fm.1 hi).2⟩
  have d (i)(hi:i∈F \ G):n<=2*r*#(X i∩(U \ V)):=by
   obtain⟨hi,T⟩:=mem_sdiff.1 hi
   have u:#(Y i∩X i)<=#(Y i∩V)+#(X i∩(U \ V)):=by
    refine le_trans (Fc ?_) (FU _ _)
    intro z Z
    obtain⟨y,Z⟩:=fi.1 Z
    by_cases h:z∈V
    ·exact Fu _ (fi.2 ⟨y,h⟩)
    ·exact Fr _ (fi.2 ⟨Z,mem_sdiff.2 ⟨x i hi Z,h⟩⟩)
   have e:2*r*#(Y i∩V)<n:=lt_of_not_ge λh=>T (Fm.2 ⟨hi,h⟩)
   linarith only[e,(y i hi).t (Nm r u)]
  have c:=(ql F X U (4*r*h)).t (Nl _ L)
  have H:2*(2*r*(∑i∈F,#(X i∩(U \ V))))<=#F*n:=by
   apply le_of_mul_le_mul_left _ j
   rw[←t5]
   exact(le_of_eq (by ring:h*(2*(2*r*∑z∈U \ V,wJ F X z))=4*r*h*(∑z∈U \ V,wJ F X z))).t (c.t (le_of_eq (by ring)))
  have B:#(F \ G)*n<=2*r*(∑i∈F,#(X i∩(U \ V))):=by
   rw[fm]
   exact(l7 _ _ d).t (sO fS)
  have t:2*#(F \ G)<=#F:=le_of_mul_le_mul_right (by rw[mul_assoc];exact(Nm _ B).t H) a
  rw[cS b] at t
  omega
 exact⟨G,g,T,ja (by positivity) (vY J u) c (Hs J u) d (by positivity) b (λi hi=>M i (g hi)) h⟩
end
end NY.Sw
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.Sw.oo
section
abbrev M0:=Complex×Complex
def unit(g:M0):=‖g.1‖=1
def a0(g:M0) x:=g.1*x+g.2
def iJ g(P:Finset Complex):=P.image (a0 g)
def s7(t:Complex):M0:=(1,t)
def Tr(a c:Complex):M0:=(a,c-a*c)
def i2(g:M0):M0:=(g.1⁻¹,-g.1⁻¹*g.2)
def comp(g f:M0):M0:=(g.1*f.1,g.1*f.2+g.2)
def Ht P g:=#(iJ g P∩P)
structure SP(P:Finset Complex)(D:Finset Real)(n C:Nat):Prop where
 basic:YJ D n P
 pos:Ru D
 s6:#D<=C*n
 pA:∀c:Complex,∀d:Real,#(P.filter λx=>‖x-c‖=d)<=3
variable{P A B:Finset Complex}{D:Finset Real}{a b c t x y:Complex}{f g:M0}{n C r:Nat}
lemma unit.ne(h:unit g):g.1≠0:=norm_ne_zero_iff.1 (by rw[show ‖g.1‖=1 from h];exact one_ne_zero)
lemma unit.i2(h:unit g):unit (oo.i2 g):=by simp[unit,oo.i2,norm_inv,show ‖g.1‖=1 from h]
lemma unit.comp(h:unit g)(k:unit f):unit (oo.comp g f):=by
 unfold unit at*
 simp[oo.comp,h,k]
@[simp] lemma Us t:unit (s7 t):=by simp[unit,s7]
@[simp] lemma Act t x:a0 (s7 t) x=x+t:=by simp[a0,s7]
@[simp] lemma Vo g f x:a0 (comp g f) x=a0 g (a0 f x):=by
 unfold a0 comp
 dsimp
 ring
lemma u9(h:unit g) x:a0 (i2 g) (a0 g x)=x:=by
 unfold a0 i2
 dsimp
 field_simp [h.ne]
 ring
lemma rZa(h:unit g) x:a0 g (a0 (i2 g) x)=x:=by
 unfold a0 i2
 dsimp
 field_simp [h.ne]
 ring
abbrev inj(h:unit g):=Function.LeftInverse.injective (u9 h)
lemma pv(h:unit g) x y:‖a0 g x-a0 g y‖=‖x-y‖:=by simp[a0,←mul_sub,show ‖g.1‖=1 from h]
lemma EO(e:x≠y)(p:a0 f x=a0 g x)(q:a0 f y=a0 g y):f=g:=by
 unfold a0 at p q
 grind
@[simp] lemma gO g f P:iJ (comp g f) P=iJ g (iJ f P):=by
 unfold iJ
 rw[image_image,show a0 _=a0 g∘a0 f from funext (Vo g f)]
lemma IK(h:unit g) P:#(iJ g P)=#P:=FI _ (inj h)
lemma iW(h:unit g) A B:#(iJ g A∩iJ g B)=#(A∩B):=by
 rw[←IK h (A∩B)]
 unfold iJ
 rw[image_inter _ _ (inj h)]
lemma h9(h:unit g) P:Ht P g=#(P.filter λx=>a0 g x∈P):=by
 rw[Ht,←IK h (P.filter _)]
 congr 1
 unfold iJ
 ext z
 simp
 constructor
 ·grind
 ·grind
lemma cy(h:unit g)(u:YJ D n P):YJ D n (iJ g P):=by
 refine⟨(IK h P).t u.s3,?_,?_⟩
 ·intro x y j
  refine le_trans (Fl _ ?_ (inj h.i2).injOn) (u.f5 _ _ ((inj h.i2).ne j))
  intro z Z
  obtain⟨Z,d⟩:=Fm.1 Z
  obtain⟨a,H,e⟩:=Fi.1 Z
  exact Fm.2 ⟨by rw[←e,u9 h];exact H,by rw[pv h.i2,pv h.i2,d]⟩
 ·intro x X y Y
  obtain⟨a,H,rfl⟩:=Fi.1 X
  obtain⟨b,i,rfl⟩:=Fi.1 Y
  rw[pv h]
  exact u.c5 _ H _ i
end
end NY.Sw.oo
end
section
open Finset
open scoped Classical ComplexConjugate
open Complex (I)
namespace NY.SK
open NY.GK NY.DG
variable{X Y:Finset Complex}{L:Finset P1}{k m N:Nat}{i j l:P1}{x y:V}
open NY.Sw.oo
variable{τ:Complex->Complex}{f g:M0}{F:Finset M0}
def tim(g:M0):=(yl g.1).re
def sit g:=DG.pos (0,g.2)+tim g•vL (0,g.2)
lemma Yz g:sit g 0=tim g:=by simp[sit]
lemma Yj(u:unit g)(n:g.1≠1)(h:a0 g i.1=i.2):tH DG.pos vL (sit g) i:=by
 refine⟨tim g,Hx (by simp[Yz]) ?_⟩
 simp[sit,Ga,Bs,vl,tim,m5,DG.Tr]
 rw[yy u n,yl]
 let e:=sub_ne_zero.2 n
 rw[←h]
 unfold a0
 field_simp
 ring_nf
 simp only[CQ]
 ring
def hT(τ:Complex->Complex)(L:Finset P1)(g:M0):=L.filter λi=>a0 g i.1=τ i.2
lemma JH(h:Tw τ)(Q:rE X)(D:Gn X)
  (E:L⊆X×ˢ X)(U:∀i∈L,¬c7 X m i)
  (M:3<=m)(a:2*m<=N)(c:#L<=N^2)(K:2<=k)(e:k<=N)
  (P:∀g∈F,unit g)(n:∀g∈F,g.1≠1)
  (r:∀g∈F,k<=#(hT τ L g)):#F*k^2<=1016868*#L*N:=by
 have b:SI sit (F:Set M0):=λf hf g D=>(let j:=n _ hf;let l:=n _ D;λh=>(by
   have t:=congrArg (λx:V=>x 0) h
   simp only[Yz] at t
   have E:f.1=g.1:=by
    apply cyl j l
    rw[←yy (P _ hf) j,←yy (P _ D) l]
    exact congrArg _ t
   have b:=congrArg f5 h
   simp only[sit,Ga,Bs,Jl,vl,m5,DG.Tr,t] at b
   have n:1+(tim g:Complex)*I≠0:=by
    intro e
    have:=congrArg Complex.re e
    simp at this
   refine Pe E (mul_left_cancel₀ n ?_)
   linear_combination 2*b:f=g))
 have H:#(L.image (T2 τ))=#L:=FI _ h.prn
 have s:RH DG.pos vL (L.image (T2 τ)) (F.image sit) k:=by
  intro z Z
  obtain⟨g,D,rfl⟩:=Fi.1 Z
  exact(r _ D).t (by
   refine Fl (T2 τ) ?_ h.prn.injOn
   intro i s
   obtain⟨H,e⟩:=Fm.1 s
   exact Fm.2 ⟨FM _ H,Yj (P g D) (n g D) e⟩)
 simpa only[H,cI b] using xJ D
  (λ_ d=>(h.d9 d E).1) s K e (H.le.trans c) (by
   rintro⟨i,s,S,a,n,b,e⟩
   obtain⟨_,o,_,O⟩:=h.d9 s E
   have B:=fwf h Q E b O
   have c (t)(T:t∈S):=(b t T).2
   have r:S.Nonempty:=fC.1 (by omega)
   have A:∃f:MG,∀t∈S,f (a t).1=(a t).2:=by
    rcases e with p|u
    ·exact YD r c p
    exact q2 D (λt T=>(h.d9 (b t T).1 E).1) (by omega) c u
   obtain⟨f,hf⟩:=A
   obtain⟨g,D⟩:=h.p5 f
   have P (t)(T:t∈S):τ (g (a t).1)=(a t).2:=(D _).s.t (hf t T)
   have C:S.image (λt=>(a t).1)⊆g.aH X (i.1,o):=by
    intro z Z
    obtain⟨t,T,rfl⟩:=Fi.1 Z
    obtain⟨v,y,w,q⟩:=h.d9 (b t T).1 E
    refine Fm.2 ⟨v,h.inj (q.t (P t T).s) ▸ w,?_⟩
    change ‖g (a t).1-o‖=‖(a t).1-i.1‖
    rw[←h.iso,O,P _ T]
    exact(Qa (c t T)).s
   obtain⟨t,T⟩:=r
   obtain⟨j,J,d⟩:=Fi.1 (b t T).1
   apply U j J
   refine⟨g,(i.1,o),lt_of_lt_of_le (by omega) (Fc C),h.inj ?_⟩
   have H:=P t T
   rw[←d] at H
   exact H)
lemma UH(h:Tw τ)(v:rE X)(u:Gn X) (C:L⊆X×ˢ X)(D:∀i∈L,¬c7 X m i) (M:3<=m)(o:2*m<=N)(p:#L<=N^2)(K:2<=k) (E:∀g∈F,unit g)(r:∀g∈F,k<=#(hT τ L g)):#F*k^2<=2033736*#L*N:=by
 rcases F.eN with q|⟨g,c⟩
 ·simp[q]
 have e:k<=N:=(r g c).t ((by
  by_contra! H
  obtain⟨f,M,T⟩:∃f:MG,#(hT τ L g)<=#(f.aH X (0,f 0))∧∀i∈hT τ L g,f i.1=i.2:=by
   let⟨f,T⟩:=h.p5 ⟨g.1,0,g.2⟩
   let e (z):a0 g z=τ (f z):=by simpa[a0] using T z
   let H (i)(hi:i∈hT τ L g):f i.1=i.2:=h.inj ((e i.1).s.t (Fm.1 hi).2)
   refine⟨f,Fl Pf ?_ ?_,H⟩
   ·intro i hi
    let⟨A,b⟩:=Fp.1 (C (Fm.1 hi).1)
    refine Fm.2 ⟨A,(H _ hi).s ▸ b,?_⟩
    change ‖f i.1-f 0‖=‖i.1-0‖
    rw[←h.iso,←e,←e,pv (E g c)]
   ·intro i hi j J a
    exact Pe a ((H _ hi).s.t ((congrArg (λz:Complex=>f z) a).t (H _ J)))
  obtain⟨i,hi⟩:=fC.1 ((Nz _).tl H)
  exact D i (Fm.1 hi).1 ⟨f,(0,f 0),H.te M,T i hi⟩:#(hT τ L g)<=m).t (by omega))
 let A:=F.filter λf=>f.1≠1
 let B:=F.filter λf=>¬f.1≠1
 have d:#A*k^2<=1016868*#L*N:=JH h v u C D M o p K e (λf T=>E f (Fm.1 T).1)
   (λf T=>(Fm.1 T).2) (λf T=>r f (Fm.1 T).1)
 have H:#(B.image (-·))*k^2<=1016868*#L*N:=by
  refine JH (by
   constructor
   ·intro z w
    rw[show-τ z- -τ w=τ w-τ z by ring,h.iso,norm_sub_rev]
   intro f
   obtain⟨g,u⟩:=h.p5 ⟨-f.a,-f.b,-f.c⟩
   refine⟨g,λz=>?_⟩
   rw[←u z]
   simp only;ring) v u C D M o p K e ?_ ?_ ?_
  ·intro a b
   obtain⟨f,T,rfl⟩:=Fi.1 b
   simpa[unit] using E f (Fm.1 T).1
  ·intro a b
   obtain⟨f,T,rfl⟩:=Fi.1 b
   have s:=not_not.1 (Fm.1 T).2
   norm_num[s]
  intro a b
  obtain⟨f,T,rfl⟩:=Fi.1 b
  refine(r _ (Fm.1 T).1).t (Fc ?_)
  intro i hi
  obtain⟨hi,n⟩:=Fm.1 hi
  exact Fm.2 ⟨hi,by change a0 (-f) i.1=-τ i.2;rw[←n];simp[a0];ring⟩
 rw[FI _ neg_injective] at H
 have n:#A+#B=#F:=FA _
 rw[←n,add_mul]
 exact(Na d H).t (le_of_eq (by ring))
lemma tru{r:Nat}(h:Tw τ)(P:rE X)(G:Gn X) (s:L⊆X×ˢ X)(C:∀i∈L,¬c7 X m i) (M:3<=m)(n:2*m<=N)(d:#L<=N^2) (u:∀g∈F,unit g)(b:∀g∈F,#(hT τ L g)<=2^r):∑g∈F,#(hT τ L g).offDiag<=8134944*#L*N*r:=by
 induction r generalizing F with
 |zero=>
  rw[mul_zero]
  apply le_of_eq
  apply Fz
  intro g G
  have:=b g G
  rw[pow_zero] at this
  rw[oD]
  exact Nat.sub_eq_zero_of_le (by simpa using Nl #(hT τ L g) this)
 |succ r ih=>
  let p (g):=2^r<#(hT τ L g)
  let A:=F.filter p
  let B:=F.filter (λg=>¬p g)
  have H:=ih (F:=B) (λg e=>u g (Fm.1 e).1) (λg e=>not_lt.1 (Fm.1 e).2)
  have a:=UH h P G s C M n d (show 2<=2^r+1 from by have:0<2^r:=(by positivity);omega) (F:=A) (λg e=>u g (Fm.1 e).1) (λg e=>(Fm.1 e).2)
  have c:∑g∈A,#(hT τ L g).offDiag<=8134944*#L*N:=calc
   _<=∑ _g∈A,(2^(r+1))^2:=by
    apply Fs
    intro g e
    rw[oD,←sq]
    exact(NB ..).t (Np (b _ (Fm.1 e).1) _)
   _=4*(#A*(2^r)^2):=by simp only[FN,smul_eq_mul,pow_succ 2 r];ring
   _<=4*(#A*(2^r+1)^2):=by gcongr;omega
   _<=4*(2033736*#L*N):=Nm _ a
   _=_:=by ring
  rw[←sF F p]
  exact(Na c H).t (le_of_eq (by ring))
def M4(τ:Complex->Complex)(L:Finset P1)(J:Nat):=L.offDiag.filter λz=>∃g:M0,unit g∧z∈(hT τ L g).offDiag∧#(hT τ L g)<=J
lemma LH{J:Nat}(h:Tw τ)(b:rE X)(u:Gn X) (c:L⊆X×ˢ X)(C:∀i∈L,¬c7 X m i) (M:3<=m)(n:2*m<=N)(a:#L<=N^2):#(M4 τ L J)<=8134944*#L*N*(tg 2 J+1):=by
 let S:=M4 τ L J
 have H (z)(Z:z∈S):∃g:M0,unit g∧z∈(hT τ L g).offDiag∧#(hT τ L g)<=J:=(Fm.1 Z).2
 choose! f hf using H
 let T (g:M0):=(hT τ L g).offDiag
 refine(Fc (λz Z=>Fb.2 ⟨f z,FM _ Z,(hf z Z).2.1⟩)).t (fB.trans (tru h b u c C M n a ?_ ?_))
 ·grind
 intro g u
 obtain⟨z,Z,rfl⟩:=Fi.1 u
 exact(hf z Z).2.2.t (NW (by decide:1<2) J).le
end NY.SK
end
section
open Finset Filter
open scoped Classical Pointwise
namespace NY.Products
variable{G:Type*}[Group G][DecidableEq G]
variable{X Y Z A B:Finset G}{n k:Nat}{ε γ L K:Real}
def LK(X Y Z:Finset G):=(X×ˢ Y).filter λz=>z.1⁻¹*z.2∈Z
def eR(X Z:Finset G) y:=X.filter λx=>x⁻¹*y∈Z
def common(Y Z:Finset G) x u:=Y.filter λy=>x⁻¹*y∈Z∧u⁻¹*y∈Z
def pF Y Z γ(x u:G):=(#(common Y Z x u):Real)<γ
def bP Y Z γ(B:Finset G):=(B×ˢ B).filter λz=>pF Y Z γ z.1 z.2
lemma gJ{η:Real}(i:0<ε)(j:0<η)(g:0<γ)(T:γ<ε*η)
  (c:0<n)(x:#X<=n)(f:#Y<=n)
  (d:2*ε*(n:Real)^2<=#(LK X Y Z)):∃B⊆X,ε*n<=#B∧(#(bP Y Z (γ*n) B):Real)<=η*(n:Real)^2:=by
 by_contra! h
 have e:0<(n:Real):=by exact_mod_cast c
 have H:(#X:Real)^2<=(n:Real)^2:=by gcongr
 have b (y:G)(_:y∈Y):η*n*(#(eR X Z y):Real)<=η*ε*(n:Real)^2+(#(bP Y Z (γ*n) (eR X Z y)):Real):=by
  have s:eR X Z y⊆X:=Ff _ _
  rcases lt_or_ge (#(eR X Z y):Real) (ε*n) with l | l
  ·have a:=mul_le_mul_of_nonneg_left l.le (show 0<=η*(n:Real) by positivity)
   nlinarith
  ·have a:=mul_le_mul_of_nonneg_left
    (show(#(eR X Z y):Real)<=n by exact_mod_cast(Fc s).t x)
    (show 0<=η*(n:Real) by positivity)
   linarith[h (eR X Z y) s l,show 0<=η*ε*(n:Real)^2 by positivity]
 have s:=Fs b
 rw[←fm,(λX Y Z=>(by
  have e:∑y∈Y,#(eR X Z y)=#(LK X Y Z):=by
   unfold eR LK
   simp only[fF,fP]
   exact fT
  exact_mod_cast e:∑y∈Y,(#(eR X Z y):Real)=#(LK X Y Z))),Fd,FN,nsmul_eq_mul] at s
 have m:=mul_le_mul_of_nonneg_left d (show 0<=η*(n:Real) by positivity)
 have hc:=((let k:=γ*↑n;(by
  let W (y:G):=(X×ˢ X).filter λz=>y∈common Y Z z.1 z.2∧pF Y Z k z.1 z.2
  have w (y)(H:y∈Y):bP Y Z k (eR X Z y)=W y:=by
   ext z
   simp only[bP,eR,W,Fm,Fp,common,H]
   tauto
  have s:∑y∈Y,#(W y)=∑z∈X×ˢ X,#(Y.filter λy=>y∈common Y Z z.1 z.2∧pF Y Z k z.1 z.2):=by
   unfold W
   simp only[fF]
   exact fT
  have e:∑y∈Y,(#(bP Y Z k (eR X Z y)):Real)=∑z∈X×ˢ X,(#(Y.filter λy=>y∈common Y Z z.1 z.2∧pF Y Z k z.1 z.2):Real):=by
   simp_rw [←tc]
   rw[←s]
   congr 1
   exact fc rfl λy H=>congrArg card (w y H)
  rw[e]
  refine le_trans (Fs (g:=λ_=>k) ?_) ?_
  ·intro z _
   by_cases h:pF Y Z k z.1 z.2
   ·exact le_trans (nC.2 (Fc (λi hi=>(Fm.1 hi).2.1)))
     (le_of_lt h)
   ·simpa[h] using(show 0<=γ*n by positivity)
  ·rw[FN,nsmul_eq_mul,FC,nc]
   exact le_of_eq (by ring):∑y∈Y,(#(bP Y Z k (eR X Z y)):Real)<=k*(#X:Real)^2))).t
  (mul_le_mul_of_nonneg_left H (by positivity))
 have o:=mul_le_mul_of_nonneg_right (show(#Y:Real)<=n by exact_mod_cast f)
  (show 0<=η*ε*(n:Real)^2 by positivity)
 have hf:=mul_lt_mul_of_pos_right T (show 0<(n:Real)^3 by positivity)
 linarith
def pr Y Z(γ:Real)(B:Finset G)(x:G):=B.filter (pF Y Z γ x)
def clean Y Z γ(B:Finset G):=B.filter λx=>(#(pr Y Z γ B x):Real)<=#B/4
lemma Ql(hc:(#(bP Y Z γ B):Real)<=(#B:Real)^2/16):(#B:Real)/2<=#(clean Y Z γ B):=by
 let e:∑x∈B,#(pr Y Z γ B x)=#(bP Y Z γ B):=by
  simp only[pr,bP,fF,fP]
 let H (x:G)(a:x∈B):(#B:Real)/4<=#(pr Y Z γ B x)+(if x∈clean Y Z γ B then(#B:Real)/4 else 0):=by
  split_ifs with h
  ·linarith
  ·simp[clean,a] at h
   linarith
 let s:=Fs H
 rw[FN,nsmul_eq_mul,Fd,←tc,e,←sf,(show B.filter (·∈clean Y Z γ B)=clean Y Z γ B by ext;simp[clean]),FN,nsmul_eq_mul] at s
 by_contra! h
 let b:(0:Real)<#B:=by linarith
 nlinarith
def bG Y Z γ B(x u:G):=B \ (pr Y Z γ B x∪pr Y Z γ B u)
section
def paths Y Z γ B(x u:G):=(bG Y Z γ B x u).sigma (λz=>common Y Z x z×ˢ common Y Z u z)
lemma Ud(a:0<=γ){x u}(c:x∈clean Y Z γ B) (U:u∈clean Y Z γ B):(#B:Real)/2*γ^2<=#(paths Y Z γ B x u):=by
 rw[paths,nT,tc]
 refine le_trans (mul_le_mul_of_nonneg_right (by
  let S:=pr Y Z γ B x
  let T:=pr Y Z γ B u
  have s:#B<=#(B \ (S∪T))+(#S+#T):=by
   grind
  have b:(#B:Real)<=#(bG Y Z γ B x u)+((#(pr Y Z γ B x):Real)+#(pr Y Z γ B u)):=by exact_mod_cast s
  linarith[(Fm.1 c).2,(Fm.1 U).2]:(#B:Real)/2<=#(bG Y Z γ B x u)) (sq_nonneg γ)) ?_
 rw[←nsmul_eq_mul,←FN]
 refine Fs λz d=>?_
 let⟨b,p⟩:=mem_sdiff.1 d
 let t:=le_of_not_gt (λh=>p (fU.2 (Or.inl (Fm.2 ⟨b,h⟩))))
 let H:=le_of_not_gt (λh=>p (fU.2 (Or.inr (Fm.2 ⟨b,h⟩))))
 rw[FC,nc,sq]
 exact mul_le_mul t H a (by simp)
def delta(t:G×G×G×G):=t.1*t.2.1⁻¹*t.2.2.1*t.2.2.2⁻¹
def pack x u(q:Σ _:G,G×G):=(x⁻¹*q.2.1,q.1⁻¹*q.2.1,q.1⁻¹*q.2.2,u⁻¹*q.2.2)
lemma DC(h:0<=γ)(e:A=clean Y Z γ B):(#(A⁻¹*A):Real)*((#B:Real)/2*γ^2)<=(#Z:Real)^4:=by
 let T:=Z×ˢ Z×ˢ Z×ˢ Z
 let S:∑d∈A⁻¹*A,#(T.filter λt=>delta t=d)<=#T:=by
  rw[Fe]
  exact FF ..
 rw[←nsmul_eq_mul,←FN]
 refine le_trans (Fs (g:=λd=>(#(T.filter λt=>delta t=d):Real)) ?_) ?_
 ·intro d D
  obtain⟨x,H,u,s,rfl⟩:=mem_mul.1 D
  obtain⟨v,J,rfl⟩:=iS.1 H
  rw[e] at J s
  exact(Ud h J s).t (nC.2 (by
   refine Fl _ ?_ (show fI (pack v u) by
    rintro⟨z,y,v⟩⟨z',a,v'⟩ h
    simp[pack,Prod.mk.injEq,mul_right_inj] at h
    let⟨rfl,H,_,rfl⟩:=h
    rw[inv_injective (mul_right_cancel H)]).injOn
   rintro⟨z,y,v⟩ h
   obtain⟨_,j⟩:=fM.1 h
   obtain⟨H,J⟩:=Fp.1 j
   obtain⟨a,b⟩:=(Fm.1 H).2
   obtain⟨K,d⟩:=(Fm.1 J).2
   exact Fm.2 ⟨Fp.2 ⟨a,Fp.2 ⟨b,Fp.2 ⟨d,K⟩⟩⟩,by simp only[delta,pack];group⟩))
 ·rw[←tc]
  refine le_trans (nC.2 S) ?_
  unfold T
  simp
  exact le_of_eq (by ring)
lemma dG(r s:Real)(c:0<r)(hs:0<s)(h:0<n) (z:#Z<=n)(a:r*n<=(#A:Real))(b:r*n<=(#B:Real)/2) (e:A=clean Y Z (s*n) B):(#(A⁻¹*A):Real)<=(1/(r^2*s^2))*(#A:Real):=by
 have H:=by exact h
 have j:(#Z:Real)^4<=(n:Real)^4:=by gcongr
 have g:=DC (by bound) e
 have u:(#(A⁻¹*A):Real)*(r*n*(s*n)^2)<=(n:Real)^4:=le_trans (by gcongr) (g.t j)
 apply le_of_mul_le_mul_right _ (show 0<r*n*(s*n)^2 by bound)
 refine u.t ?_
 calc _=(1/(r^2*s^2)*(r*n))*(r*n*(s*n)^2):=by field_simp
  _<=_:=by gcongr
def gW(L:Real):=max 1 (1/((L/4)^2*((L/4)^3/4)^2))
lemma Dw(h:0<L)(H:0<n)(x:#X<=n)(y:#Y<=n) (z:#Z<=n)(d:L*(n:Real)^2<=#(LK X Y Z)):∃A⊆X,(L/4)*n<=(#A:Real)∧(#(A⁻¹*A):Real)<=gW L*#A:=by
 let⟨B,b,a,c⟩:∃B⊆X,(L/4)*n<=#(clean Y Z (((L/4)^3/4)*n) B)∧(L/4)*n<=(#B:Real)/2:=by
  let r:=L/4
  have c:0<r:=by unfold r;positivity
  obtain⟨B,h,b,T⟩:=gJ (ε:=2*r) (η:=r^2/4) (γ:=r^3/4) (by positivity) (by positivity) (by positivity) (by nlinarith[show 0<r^3 by positivity]) H x y (by unfold r;linarith:2*(2*r)*(n:Real)^2<=(LK X Y Z).card)
  have e:r^2/4*(n:Real)^2<=(#B:Real)^2/16:=by
   have:=pow_le_pow_left₀ (by positivity) b 2
   linarith
  have l:r*n<=(#B:Real)/2:=by linarith
  exact⟨B,h,l.t (Ql (T.t e)),l⟩
 refine⟨_,(Ff ..).t b,a,?_⟩
 exact(dG (L/4) _ (by positivity) (by positivity) H z a c rfl).t (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
end
end NY.Products
end
section
open Finset Filter
open scoped Classical Pointwise
namespace QL.Additive
variable{G:Type*}[AddCommGroup G][DecidableEq G]
variable{X Y Z A B:Finset G}{n k:Nat}{ε γ P K:Real}
def LK(X Y Z:Finset G):=(X×ˢ Y).filter λz=>z.1+z.2∈Z
section
def gW(P:Real):=max 1 (1/((P/4)^2*((P/4)^3/4)^2))
end
lemma DY(a:A.Nonempty)(c:1<=K)(h:(#(A-A):Real)<=K*#A) (l:Nat)(j:Fin l):∃F:Finset G,#F<=⌈K^l⌉₊∧∀x:A,∃t:F,j.1•x.1-t.1∈A-A:=by
 let b:(0:Real)<#A:=by exact_mod_cast fC.2 a
 let r:=(div_le_iff₀ b).2 h
 have p:=NNRat.cast_mono (K:=Real) (pluennecke_ruzsa_inequality_nsmul_sub a A (j.1+1))
 push_cast at p
 let e:(#((j.1•A)+A):Real)<=K^l*#A:=by
  rw[←succ_nsmul]
  exact p.t (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) r _).t (pow_le_pow_right₀ c j.2)) b.le)
 let⟨F,_,f,s⟩:=ruzsa_covering_add a e
 refine⟨F,nC.1 (f.t (Nat.le_ceil _)),?_⟩
 intro x
 let⟨t,T,u,U,H⟩:=mem_add.1 (s (nsmul_mem_nsmul x.2))
 exact⟨⟨t,T⟩,by simp only[←H,add_sub_cancel_left];exact U⟩
lemma Xi{x y t}(h:x-t∈A-A)(H:y-t∈A-A):x-y∈(2:Nat)•A-(2:Nat)•A:=by
 let⟨a,e,b,f,h⟩:=mem_sub.1 h
 let⟨c,C,d,D,H⟩:=mem_sub.1 H
 rw[two_nsmul]
 refine mem_sub.2 ⟨_,mem_add.2 ⟨_,e,_,D,rfl⟩,_,mem_add.2 ⟨_,C,_,f,rfl⟩,?_⟩
 calc _=(a-b)-(c-d):=by abel
  _=x-y:=by rw[h,H];abel
end QL.Additive
end
end

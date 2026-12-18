import Mathlib
import Conjectures.Erdos.P98.Part8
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
namespace NY.Ba
open NY.Ob NY.Sw NY.Sw.oo NY.Lb NY.DM
variable{P A:Finset Complex}{n C B K T:Nat}{D:Finset Real}{b q:Bool}{f g:M0} {x y z w:Complex}{i j:P1}{s t:Tp}{W E:Finset Tp}
section
variable{β:Type}{G:β->Finset Complex}{a:Tp->β}
lemma s8(p:SP P D n C)(d:0<n)(g:Vei.Cv n (T^2) B G) (w:∀t∈E,Hg P K t)(k:uo T B<=K) (c:∀t∈E,T^2*#(G (a t))<=n∧t.1.1∈G (a t)) (e:∀s∈E,∀t∈E,f7 b s=f7 b t->a s=a t):T*#E<=24*n^3:=t7 (a:=a) (b:=b) p d g (r:=id) Function.injective_id (λt H=>(w t H).toVY) (λt H=>k.t ((w t H).b5 _)) c (λ_ u _ H h _=>e _ u _ H h)
lemma t6(p:SP P D n C)(d:0<n)(g:Vei.Cv n (T^2) B G) (w:∀t∈E,Hg P K t)(k:uo T B<=K) (c:∀t∈E,T^2*#(G (a t))<=n∧t.1.2∈G (a t)) (e:∀s∈E,∀t∈E,f7 b s=f7 b t->a s=a t):T*#E<=24*n^3:=t7 (a:=a) (b:=b) p d g vV.injective (λt H=>(w t H).toVY.zR) (λt H=>k.t ((w t H).zR.b5 _)) c (λ_ u _ H h _=>e _ u _ H ((w _ u).toVY.VE (w _ H).toVY h))
lemma c3(p:SP P D n C)(l:0<n)(g:Vei.Cv n (T^2) B G) (w:∀t∈E,Hg P K t)(k:uo T B<=K) (d:∀t∈E,T^2*#(G (a t))<=n∧t.1.2∈G (a t)) (e:∀s∈E,∀t∈E,(f7 false s).1=(f7 false t).1->s.1.1=t.1.1->a s=a t):T*#E<=24*n^3:=by
 refine t7 (a:=a) (b:=false) p l g aia (λt h=>(w t h).toVY.a9) (λt h=>k.t (w t h).zR.s4) d ?_
 intro s S t h c Y
 have v:=(w s S).toVY
 have V:=(w t h).toVY
 refine e s S t h ?_ ?_
 ·have H:=v.f1.symm.VE V.f1.symm c
  rw[v.f1.Jw,V.f1.Jw] at H
  apply neg_injective
  rw[←zf,←zf,H]
 exact(v.a9.Ey false).s.t (by rw[c,Y];exact V.a9.Ey false)
end
end NY.Ba
end
section
open Finset Matrix Module
open scoped Classical ComplexConjugate
namespace NY.Ray
section
abbrev V0(ι:Type):=ι->Complex
abbrev M7(ι:Type):=Matrix ι ι Complex
variable{ι α β:Type}[Fintype ι][DecidableEq ι]{M T:M7 ι} {e x y z:V0 ι}{V:α->V0 ι}{A I J:Finset α}{m n r:Nat}
def square(x:V0 ι):=∑i,CS (x i)
def d4(x y:V0 ι):=star x ⬝ᵥ y
def xQ(x y:V0 ι):=square x*square y<=4*CS (d4 x y)
omit [DecidableEq ι]
lemma qr(x:V0 ι):(square x:Complex)=d4 x x:=by simp only[square,Complex.ofReal_sum,d4,dotProduct,Pi.star_apply,Cq,starRingEnd_apply]
lemma DJ(x y:V0 ι):d4 x y=conj (d4 y x):=star_dotProduct x y
lemma qD(x y:V0 ι):square (x+y)=square x+square y+2*(d4 x y).re:=by
 apply CO
 simp[CA,Complex.ofReal_mul,Complex.ofReal_ofNat,qr]
 rw[Complex.re_eq_add_conj]
 let h:=DJ y x
 unfold d4 at h⊢
 rw[star_add,add_dotProduct,dotProduct_add,dotProduct_add,h]
 ring
lemma qR(x:V0 ι):0<=square x:=sg λ_ _=>CN _
lemma qP(h:x≠0):0<square x:=by
 let⟨i,H⟩:=uc.1 h
 exact sum_pos' (λ_ _=>CN _) ⟨i,FV _,CX.2 H⟩
lemma xQ.symm(h:xQ x y):xQ y x:=by rw[xQ,mul_comm,DJ,Complex.normSq_conj];exact h
end
section
variable{ι α β:Type}[Fintype ι][DecidableEq ι]{M T:M7 ι} {e x y z:V0 ι}{V:α->V0 ι}{A I J:Finset α}{m n r:Nat}
section
omit [DecidableEq ι]
lemma Zt(x y z:V0 ι):d4 x (y+z)=d4 x y+d4 x z:=dotProduct_add ..
lemma jj(x:V0 ι):(d4 x x).re=square x:=by rw[←qr,oR]
lemma n8(h:¬xQ x y):4*(d4 x y).re<square x+square y∧-(square x+square y)<4*(d4 x y).re:=by
 let a:=lt_of_not_ge h
 let H:(4*(d4 x y).re)^2<(square x+square y)^2:=by
  rw[cN] at a
  nlinarith[sq_nonneg (square x-square y),sq_nonneg (d4 x y).im]
 constructor<;>nlinarith[qR x,qR y]
end
def S4(e:V0 ι):M7 ι:=1+replicateCol Unit ((-1/(2*(square e:Complex)))•e)*replicateRow Unit (star e)
lemma Jk(H:e≠0):(S4 e).det=1/2:=by
 rw[S4,det_one_add_replicateCol_mul_replicateRow,dotProduct_smul,smul_eq_mul,←d4,←qr]
 let h:(square e:Complex)≠0:=by exact_mod_cast(qP H).ne'
 field_simp
 ring
section
def f9(V:α->V0 ι)(a:ι->α):M7 ι:=Matrix.of λi j=>V (a j) i
omit [DecidableEq ι] in
lemma fnc(f:V0 ι→ₗ[Complex] Complex):∃c:V0 ι,∀x,f x=c ⬝ᵥ x:=by
 let b:=Pi.basisFun Complex ι
 refine⟨λi=>f (b i),λx=>?_⟩
 let h:=congrArg f (b.sum_repr x)
 simp[map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr,b] at h
 rw[←h]
 exact dotProduct_comm ..
def ES n I(V:α->V0 ι):=∀c:V0 ι,c≠0->∀A⊆I,(∀x∈A,c ⬝ᵥ V x=0)->Ft ι*#A<=n
lemma ES.f9(h:ES n I V)(l:n<Ft ι*#I):∃a:ι->α,fI a∧(∀i,a i∈I)∧(Ray.f9 V a).det≠0:=by
 obtain⟨c,a,H,T,S⟩:=exists_linearIndependent' Complex (λi:I=>V i)
 let:Finite c:=Finite.of_injective a H
 let:=iP c
 let b:=Basis.mk S (T.t (by
  by_contra t
  obtain⟨f,s,H⟩:=Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 t)
  obtain⟨c,J⟩:=fnc f
  have a:c≠0:=by
   rintro rfl
   apply s
   exact LinearMap.ext λx=>by rw[J,zero_dotProduct];rfl
  refine l.ng (h c a I (Subset.refl _) ?_)
  intro x X
  rw[←J]
  exact Lk.1 (H (Submodule.subset_span (Set.mem_range_self (f:=λi:I=>V i) ⟨x,X⟩))))).ge
 let d:=Fintype.equivOfCardEq ((finrank_pi Complex).s.t (finrank_eq_card_basis b))
 let p:=λi=>(a (d i)).1
 let f:Ray.f9 V p=(Pi.basisFun Complex ι).toMatrix (b.reindex d.symm):=by
  ext i j
  rw[Basis.toMatrix_apply,Pi.basisFun_repr,Basis.reindex_apply]
  unfold b
  rw[Basis.mk_apply]
  rfl
 refine⟨p,Subtype.val_injective.comp (H.comp d.injective),λi=>(a (d i)).2,?_⟩
 rw[f,←Basis.det_apply]
 exact((Pi.basisFun Complex ι).isUnit_det _).ne_zero
end
section
def Lq(ι:Type)[Fintype ι][DecidableEq ι]:Real:=(Ft (EP ι):Real)^2
lemma xY ι[Fintype ι][DecidableEq ι]:0<Lq ι:=by
 unfold Lq
 positivity
lemma kZ{a}(H:fI a)(v:(f9 V a).det≠0):∃B:Real,0<B∧∀T:M7 ι,B*CS T.det<=∏i∈nV.image a,square (T*ᵥ V i):=by
 refine⟨CS _/Lq ι,div_pos (CX.2 v) (xY _),λT=>?_⟩
 let h:=(let b:=T*f9 V a;(by
  let t (σg:EP ι):=Equiv.Perm.sign σg•∏i,b (σg i) i
  have a (σg:EP ι)(_:σg∈nV):‖t σg‖^2<=∏i,square (b.col i):=by
   have H:‖t σg‖=‖∏i,b (σg i) i‖:=by
    unfold t
    rcases Int.units_eq_one_or (Equiv.Perm.sign σg) with h|h<;>simp[h]
   rw[H,norm_prod,←prod_pow]
   refine prod_le_prod₀ (λ_ _=>sq_nonneg _) ?_
   intro i _
   rw[←Cn]
   exact iG (f:=λj=>CS (b.col i j)) (λ_ _=>CN _) (FV (σg i))
  rw[Cn,det_apply]
  refine(pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le nV t) 2).t ?_
  refine sq_sum_le_card_mul_sum_sq.t ((mul_le_mul_of_nonneg_left (Fs a) (Nn _)).t ?_)
  rw[FN,nsmul_eq_mul,cU,Lq,sq,mul_assoc]:CS b.det<=Lq ι*∏i,square (b.col i)))
 rw[det_mul,map_mul,(λV a M=>(by
  ext i j
  rw[MM];rfl:M*f9 V a=f9 (λi=>M*ᵥ V i) a))] at h
 rw[prod_image H.injOn,div_mul_eq_mul_div,div_le_iff₀ (xY _),mul_comm,mul_comm _ (Lq ι)]
 exact h
end
def product I(V:α->V0 ι)(T:M7 ι):=∏i∈I,square (T*ᵥ V i)
def wE(I:Finset α) V r:=∃B:Real,0<B∧∀T:M7 ι,B*CS T.det^r<=product I V T
lemma ES.Pck(h:ES n I V):∃J⊆I,∃r,#J=Ft ι*r∧Ft ι*(#I-#J)<=n∧wE J V r:=by
 induction I using iE with
 |_ I ih=>
  rcases le_or_gt _ n with l|l
  ·exact⟨∅,eS _,0,by simp,by simpa using l,1,by norm_num,by simp[product]⟩
  let⟨a,b,t,k⟩:=h.f9 l
  let A:=nV.image a
  let H:A⊆I:=ft.2 λi _=>t i
  let S:#A=Ft ι:=(FI _ b).t cU
  let K:#(I \ A)<#I:=by
   grind
  let⟨J,j,r,s,q,f⟩:=ih (I \ A) ⟨fS ..,λh=>K.ng (Fc h)⟩ ((λc S _ K=>h c S _ (K.t (fS ..)):ES n (I \ A) V))
  let d:=FD.2 λ_ p X=>(mem_sdiff.1 (j p)).2 X
  refine⟨J∪A,uS (j.t (fS ..)) H,r+1,?_,?_,(let e:wE A V 1:=(?_);by
   obtain⟨B,b,H⟩:=f
   obtain⟨C,c,S⟩:=e
   refine⟨B*C,mul_pos b c,λT=>?_⟩
   rw[pow_add,mul_mul_mul_comm,product,prod_union d]
   exact mul_le_mul (H T) (S T) (mul_nonneg c.le (pow_nonneg (CN _) _)) (prod_nonneg λ_ _=>qR _))⟩
  ·rw[fD d,s,S,mul_add,mul_one]
  ·rw[fD d,add_comm,←Nat.sub_sub]
   rwa[cS H] at q
  let⟨B,g,c⟩:=kZ b k
  exact⟨B,g,λT=>by rw[pow_one];exact c T⟩
def cZa(I:Finset α)(V:α->V0 ι)(T:M7 ι) e:=I.filter λi=>xQ (T*ᵥ V i) e
lemma Kk(h:e≠0)(I:Finset α) V(T:M7 ι):product I V (S4 e*T)<=(13/16)^#(cZa I V T e)*product I V T:=by
 let H (i:α)(_:i∈I):=(let c:=T*ᵥ V i;(by
  apply le_of_mul_le_mul_left _ (qP h)
  have b:square e*square (S4 e*ᵥ c)+3/4*CS (d4 e c)=square e*square c:=by
   let a:(square e:Complex)≠0:=by exact_mod_cast(qP h).ne'
   apply CO
   push_cast
   rw[(λe c=>(by
    rw[S4,add_mulVec,one_mulVec]
    congr 1
    ext i
    simp[Matrix.mul_apply,Matrix.replicateCol_apply,Matrix.replicateRow_apply,mulVec,d4,dotProduct,fm,mul_comm,mul_left_comm,mul_assoc]:S4 e*ᵥ c=c+(-1/(2*(square e:Complex))*d4 e c)•e)),qr (c+_),qr c,Cq]
   let f:=DJ c e
   let h:=(qr e).s
   unfold d4 at f h⊢
   simp only[star_add,add_dotProduct,dotProduct_add,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,f,h,Complex.star_def,map_mul,map_div₀,map_neg,map_one,map_ofNat,cR]
   field_simp
   ring
  split
  ·next h=>
    have a:=h.symm
    unfold xQ at a
    linarith
  linarith[CN (d4 e c)]:square (S4 e*ᵥ c)<=(if xQ c e then 13/16 else 1)*square c))
 let s:=prod_le_prod₀ (λ_ _=>qR _) H
 rw[pd,←prod_filter,pc] at s
 simp_rw [mulVec_mulVec] at s
 exact s
def vO(I:Finset α) V r(T:M7 ι):=product I V T/CS T.det^r
lemma wE.b3(h:wE J V r):∃T:M7 ι,T.det≠0∧∀e≠0,#(cZa J V T e)<=8*r:=by
 let⟨B,c,d⟩:=h
 let S:=(vO J V r) '' {T:M7 ι|T.det≠0}
 let t:S.Nonempty:=⟨_,1,by simp,rfl⟩
 let a (x)(X:x∈S):B<=x:=by
  obtain⟨T,g,rfl⟩:=X
  exact(le_div_iff₀ (pow_pos (CX.2 g) r)).2 (d T)
 let hi:=c.te (le_csInf t a)
 let f:sInf S<sInf S/(13/16):=by
  rw[lt_div_iff₀ (by norm_num:(0:Real)<13/16)]
  linarith
 let⟨_,⟨T,H,rfl⟩,s⟩:=exists_lt_of_csInf_lt t f
 refine⟨T,H,λe b=>?_⟩
 by_contra! h
 let j:vO J V r (S4 e*T)∈S:=by
  refine⟨_,?_,rfl⟩
  change(S4 e*T).det≠0
  rw[det_mul,Jk b]
  exact mul_ne_zero (by simp) H
 let l:=csInf_le (show BddBelow S from⟨B,a⟩) j
 rw[lt_div_iff₀ (by norm_num:(0:Real)<13/16),mul_comm] at s
 exact s.ng (l.t (by
  have a:=(Kk b J V T).t (mul_le_mul_of_nonneg_right (by calc _<=(13/16:Real)^(8*r+1):=pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    _=((13/16:Real)^8)^r*(13/16):=by rw[pow_succ,pow_mul]
    _<=_:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num):(13/16:Real)^(#(cZa J V T e))<=(1/4)^r*(13/16)) (prod_nonneg λ_ _=>qR _))
  have t:CS (S4 e).det=1/4:=by
   rw[Jk b,Cn,norm_div,norm_one]
   norm_num
  rw[vO,det_mul,map_mul,t,mul_pow]
  refine(div_le_div_of_nonneg_right a (mul_nonneg (by simp) (pow_nonneg (CN _) _))).t ?_
  rw[mul_assoc,mul_div_mul_left _ _ (by simp:(1/4:Real)^r≠0),vO,mul_div_assoc]))
lemma b3(h:ES n I V):∃T:M7 ι,T.det≠0∧∀e≠0,Ft ι*#(cZa I V T e)<=8*#I+n:=by
 let⟨J,j,r,d,c,b⟩:=h.Pck
 let⟨T,f,a⟩:=b.b3
 refine⟨T,f,λe h=>?_⟩
 let t:cZa I V T e⊆cZa J V T e∪(I \ J):=by
  intro x X
  obtain⟨X,H⟩:=Fm.1 X
  by_cases S:x∈J
  ·exact Fu _ (Fm.2 ⟨S,H⟩)
  exact Fr _ (mem_sdiff.2 ⟨X,S⟩)
 let s:=(Fc t).t (FU ..)
 rw[cS j] at s
 refine(Nm _ s).t ?_
 rw[mul_add]
 refine Na ((Nm _ (a e h)).t ?_) c
 rw[mul_left_comm,←d]
 exact Nm _ (Fc j)
section
open NY.Vei
section
variable{p q:α->β->Complex}{d:Nat}
section
def E0 d(p:α->β->Complex):=fk d (λx y=>(p x y).re)∧fk d (λx y=>(p x y).im)
lemma E0.ll(v:α->Complex):E0 1 (λx (_:β)=>v x):=⟨by simpa only[mul_one] using fk.pur _ (λ_:β=>1),by simpa only[mul_one] using fk.pur _ (λ_:β=>1)⟩
lemma E0.right(v:β->Complex):E0 1 (λ(_:α) y=>v y):=⟨by simpa only[one_mul] using fk.pur (λ_:α=>1) _,by simpa only[one_mul] using fk.pur (λ_:α=>1) _⟩
lemma E0.sub(h:E0 d p)(H:E0 m q):E0 (d+m) (λx y=>p x y-q x y):=by
 unfold E0
 simp only[CR,Cs]
 exact⟨h.1.sub H.1,h.2.sub H.2⟩
omit [DecidableEq ι] in
lemma E0.sum{p:ι->α->β->Complex}(h:∀i,E0 d (p i)):E0 (Ft ι*d) (λx y=>∑i,p i x y):=by
 unfold E0
 simp only[Complex.re_sum,Complex.im_sum]
 exact⟨fk.sum (g:=λi x y=>(p i x y).re) (λi=>(h i).1),fk.sum (g:=λi x y=>(p i x y).im) (λi=>(h i).2)⟩
def kq(m:Nat):=m*m+m*m
def kD(m d:Nat):=m*(d+d)
lemma E0.norm(h:E0 d p):fk (kq d) (λx y=>CS (p x y)):=by
 simp only[cN]
 exact(h.1.mul h.1).add (h.2.mul h.2)
omit [DecidableEq ι] in
lemma E0.d4{v:α->β->V0 ι}(h:∀i,E0 d (λx y=>v x y i)) (a:β->V0 ι):E0 (kD (Ft ι) d) (λx y=>a y ⬝ᵥ v x y):=E0.sum (p:=λi x y=>a y i*v x y i) (λi=>let b:=(h i);by
  unfold E0
  simp only[Cx,Cu]
  exact⟨(b.1.right _).sub (b.2.right _),(b.2.right _).add (b.1.right _)⟩)
end
end
section
abbrev oA ι:=V0 ι×Complex
abbrev BP ι:=M7 ι×V0 ι
def UY(I:Finset α)(V:α->V0 ι)(a:oA ι):=I.filter λx=>a.1 ⬝ᵥ V x=a.2
def cQ(I:Finset α) V(a:BP ι):=cZa I V a.1 a.2
def Wh m K:=wN (kq (kD m 1+1)+1) K
def WD m K:=let d:=kD m 1
 wN (m*kq d+kq (kD m d)+1) K
omit [DecidableEq ι]
lemma zJ I (V:α->V0 ι) K:Cv #I K (Wh (Ft ι) K) (UY I V):=by
 let b:=E0.d4 (v:=λx (_:oA ι)=>V x) (λi=>E0.ll _) Pf
 unfold Wh
 convert (b.sub (E0.right Ps)).norm.xv I K using 1
 funext a
 refine iF λx _=>?_
 constructor
 ·intro h
  simp[h]
 intro h
 exact sub_eq_zero.1 (Complex.normSq_eq_zero.1 (le_antisymm h (CN _)))
lemma jr I (V:α->V0 ι) K:Cv #I K (WD (Ft ι) K) (cQ I V):=by
 let v (x)(a:BP ι):=a.1*ᵥ V x
 let H (i:ι):E0 (kD (Ft ι) 1) (λx a=>v x a i):=E0.d4 (v:=λx _=>V x) (λj=>E0.ll (λx=>V x j)) _
 let b:=(E0.d4 (v:=v) H (λa=>star a.2)).norm.right (λ_=>4)
 let f:=(fk.sum (g:=λi x a=>CS (v x a i)) (λi=>(H i).norm)).right (λa=>square a.2)
 unfold WD
 convert ((f.sub b).xv I K) using 1
 funext a
 refine iF λx _=>?_
 change xQ (v x a) a.2↔square a.2*square (v x a)-4*CS _<=0
 rw[sub_nonpos]
 exact⟨xQ.symm,λh=>(show xQ a.2 (v x a) from h).symm⟩
end
end
end
end NY.Ray
end
section
open Finset Filter Matrix
open scoped Classical ComplexConjugate
namespace NY.GC
open NY.Ob NY.Sw.oo NY.Lb NY.Ba NY.Ray
variable{ι:Type}[Fintype ι]{Q:ι->Ob.Zy}{P S U:Finset Complex} {n C B H K T L R r m:Nat}{D:Finset Real}{b q:Bool}{f g:M0} {x y z w:Complex}{i j:ι}{s t:Tp}{W E:Finset Tp} {a d:oA ι}{c:V0 ι}{l:Tp->Complex}
def X(t:Tp):=t.1.1
def Z(t:Tp):=t.1.2
def Rh(P:Finset Complex)(E:Finset Tp)(l:Tp->Complex)(n H:Nat):=P.filter λx=>n^2<=H*#(E.filter λt=>l t=x)
lemma Gu:Rh P E l n H⊆P:=Ff ..
lemma LH(q:#P=n)(o:∀t∈E,l t∈P)(H:Nat):H*#(E.filter λt=>l t∉Rh P E l n H)<=n^3:=by
 let A:=P \ Rh P E l n H
 let p (x)(X:x∈A):H*#(E.filter λt=>l t=x)<=n^2:=by
  let⟨u,v⟩:=mem_sdiff.1 X
  exact le_of_not_gt λh=>v (Fm.2 ⟨u,h.le⟩)
 let c:=Fs p
 rw[←fm,Fe _ _ l,FN,smul_eq_mul] at c
 let s:#A<=n:=(Fc (fS ..)).t q.le
 let k:E.filter (λt=>l t∉Rh P E l n H)⊆E.filter (λt=>l t∈A):=by
  grind
 exact((Nm H (Fc k)).t c).t ((Nl _ s).t (le_of_eq (by ring)))
def mK(Q:ι->Ob.Zy)(q:Bool)(x:Complex):V0 ι:=λi=>Q i (BA q x)
def XW(c:V0 ι):=nV.filter λi=>c i≠0
lemma MQ:i∈XW c↔c i≠0:=by rw[XW,Fm,and_iff_right (FV _)]
lemma Slt(c:V0 ι):#(XW c)<=Ft ι:=(FF ..).t cU.le
def On Q q(a:oA ι) x:=a.1 ⬝ᵥ mK Q q x=a.2
def TH P Q n K r H:=∀(q:Bool)(a:oA ι),a.1≠0->#(XW a.1)<=r-> ∀E:Finset Tp,(∀t∈E,Hg P K t)-> (∀t∈E,On Q q a (X t))->H*#E<=n^3
lemma TH.Rh(h:TH P Q n K r (R*H))(u:0<n)(p:l=X∨l=Z) (A:a.1≠0)(v:#(XW a.1)<=r)(M:∀t∈E,Hg P K t) (J:S⊆GC.Rh P E l n H)(k:∀x∈S,On Q q a x):R*#S<=n:=by
 have o:=(let b:=E.filter λt=>l t∈S;let c:∀t∈b,Hg P K t:=(λt e=>M t (Fm.1 e).1);let d:∀t∈b,On Q q a (l t):=(λt e=>k _ (Fm.1 e).2);show(R*H)*#b<=n^3 by
  rcases p with rfl|rfl
  ·exact h _ _ A v _ c d
  rw[←FI b vV.injective]
  refine h q a A v _ ?_ ?_
  ·intro t e
   obtain⟨s,J,rfl⟩:=Fi.1 e
   exact(c s J).zR
  intro t e
  obtain⟨s,J,rfl⟩:=Fi.1 e
  exact d s J)
 apply NO _ (pow_pos u 2)
 rw[mul_assoc]
 exact(Nm R (by
  have e (x)(X:x∈S):n^2<=H*#(E.filter λt=>l t=x):=(Fm.1 (J X)).2
  have T:=Fs e
  rwa[←fm,Fe _ _ l,FN,smul_eq_mul] at T:#S*n^2<=H*#(E.filter λt=>l t∈S))).t (by rw[←mul_assoc];exact o.t (le_of_eq (by ring)))
section
omit [Fintype ι] in
lemma kN Q q (i:ι)(h:x≠0):mK Q q x i≠0:=(map_ne_zero_iff (Q i) (Q i).j).2 ((map_ne_zero_iff (BA q) (BA q).j).2 h)
omit [Fintype ι] in
lemma xk(s:ι->Ob.Zy) q x y:mK s q (x+y)=mK s q x+mK s q y:=by
 ext i
 simp[mK]
omit [Fintype ι] in
lemma km(s:ι->Ob.Zy) q x y:mK s q (x*y)=mK s q x*mK s q y:=by
 ext i
 simp[mK]
def rh Q q(i j:ι) x:=mK Q q x i/mK Q q x j
def p8(Q:ι->Ob.Zy)(q:Bool)(a:oA ι)(f:M0):oA ι:=let v:=a.1/mK Q q f.1
 (v,a.2+v ⬝ᵥ mK Q q f.2)
lemma coeff Q q a f(i:ι):(p8 Q q a f).1 i=a.1 i/mK Q q f.1 i:=rfl
lemma On.p8(h:On Q q a x)(F:unit f)(e:a0 f x=BA b z):On Q (q^^b) (GC.p8 Q q a f) z:=by
 rw[On,(λQ q b x=>(by cases b<;>cases q<;>ext i<;>simp[mK]:mK Q (q^^b) x=mK Q q (BA b x))),←e,a0,xk,km,dotProduct_add]
 change _+_=a.2+_
 congr 1
 rw[←show _=a.2 from h]
 refine fc rfl λi _=>?_
 rw[coeff,Pi.mul_apply]
 field_simp [kN Q q i F.ne]
lemma jI(hi:a.1 i≠0)(o:a.1 j≠0)(F:unit f)(H:unit g) (h:rh Q q i j f.1≠rh Q q i j g.1):(p8 Q q a g).1 j*(p8 Q q a f).1 i-(p8 Q q a f).1 j*(p8 Q q a g).1 i≠0:=by
 have k:=kN Q q i F.ne
 have J:=kN Q q j F.ne
 have gi:=kN Q q i H.ne
 have G:=kN Q q j H.ne
 simp[coeff]
 intro e
 apply h
 rw[sub_eq_zero] at e
 field_simp at e
 rw[rh,rh,div_eq_div_iff J G]
 simpa[mul_comm,mul_left_comm] using e.s
end
def c9(j:ι)(a d:oA ι):oA ι:=(d.1 j•a.1-a.1 j•d.1,d.1 j*a.2-a.1 j*d.2)
def tst U Q q b (a:oA ι) f:=UY U (mK Q (q^^b)) (p8 Q q a f)
lemma Kh{F G}{a b c}(h:E⊆W∪F∪G) (hw:T*#W<=a)(hf:T*#F<=b)(hg:T*#G<=c):T*#E<=a+b+c:=by
 let e:=(Fc h).t ((FU ..).t (Nd (FU ..) _))
 exact(Nm T e).t (by rw[mul_add,mul_add];omega)
def sZc U Q q(a:oA ι) n T b t:=n<=T^2*#(tst U Q q b a (f7 b t))
def d9(E:Finset Tp) U Q q (a:oA ι) n T b:=E.filter λt=>Z t∈U∧¬sZc U Q q a n T b t
def wc(E:Finset Tp) U Q q (a:oA ι) n T:=E.filter λt=>∀b,sZc U Q q a n T b t
def cT m T:=DM.uo T (Wh m (T^2))
lemma qQ(H:#P=n)(o:0<n)(p:Tp->Complex)(V:Tp->Finset Complex) (q:∀s∈W,V s⊆P)(k:∀s∈W,n<=L*#(V s)) (S:∀s∈W,∀t∈W,p s≠p t->2*L^2*#(V s∩V t)<=n):#(W.image p)<=2*L^2:=by
 let J:=W.image p
 let a:=λx=>if h:x∈J then ch (Fi.1 h) else 0
 have A (x)(X:x∈J):a x∈W∧p (a x)=x:=by
  grind
 by_contra! h
 have u:=AQ.crw (I:=J) _ (λx X=>q _ (A x X).1) H o h (λx X y Y v=>S _ (A x X).1 _ (A y Y).1 (by grind))
 have e:=Fs (s:=J) (λx X=>k _ (A x X).1)
 rw[FN,smul_eq_mul,←fm] at e
 exact u.ng e
def kK Q q(i j:ι) b t:=rh Q q i j (f7 b t).1
section
open NY.AQ
section
omit [Fintype ι]
lemma rtm Q q(i j:ι) x y:rh Q q i j (x*y)=rh Q q i j x*rh Q q i j y:=by simp[rh,km,Pi.mul_apply,div_mul_div_comm]
lemma ria Q q(i j:ι) x:rh Q q i j x⁻¹=(rh Q q i j x)⁻¹:=by simp[rh,mK,div_eq_mul_inv,mul_comm]
lemma Rtb Q(i j:ι) x y:rh Q true i j (br x y)=(rh Q false i j (br x y))⁻¹:=by
 let h:conj (br x y)=(br x y)⁻¹:=by
  simp[br,inv_div]
 rw[←ria]
 simp[rh,mK,h]
def T9 Q q(i j:ι) t:=(kK Q q i j false t,kK Q q i j true t)
def d8(q:Bool)(v:P1):=if q then v.1*v.2 else(v.1*v.2)⁻¹
def pR P(Q:ι->Ob.Zy) B:=∀i j,i≠j->∀A⊆P.offDiag,∀c:Complex,(∀p∈A,Q i (br p.1 p.2)=c*Q j (br p.1 p.2))->B*#A<#P^2
lemma pR.mono(h:pR P Q B)(e:L<=B):pR P Q L:=λi j o A k c hc=>(Nl _ e).tl (h i j o A k c hc)
def e3(t:Tp):P1:=(t.1.1,t.2.1)
lemma pR.l6(h:pR P Q B)(F:SP P D n C) (k:∀t∈E,VY P t)(M:i≠j){v:P1} (I:∀t∈E,T9 Q q i j t=v):B*#E<=3*n^3:=by
 let A:=E.image e3
 have T:A⊆P.offDiag:=by
  intro p G
  obtain⟨t,V,rfl⟩:=Fi.1 G
  have S:=k t V
  exact Fo.2 ⟨S.x,S.y,S.xy⟩
 have G:=h i j M A T (d8 q v) (by
  intro p X
  obtain⟨t,e,rfl⟩:=Fi.1 X
  have u:rh Q false i j (br t.1.1 t.2.1)=d8 q (T9 Q q i j t):=by
   have e:rh Q q i j (br t.1.1 t.2.1)=(kK Q q i j false t*kK Q q i j true t)⁻¹:=by
    rw[(k t e).br,ria,rtm];rfl
   cases q
   ·exact e
   rw[Rtb] at e
   exact inv_injective e
  rw[I t e] at u
  exact(div_eq_iff ((map_ne_zero_iff (Q j) (Q j).j).2 (BN (k t e).xy))).1 u)
 have K:#E<=#A*(3*n):=by
  refine RD.lK e3 (λ_ X=>FM e3 X) ?_
  intro p O
  let Y:=E.filter λt=>e3 t=p
  have L (g)(L:g∈Y.image (f7 false)):unit g:=by
   obtain⟨s,l,rfl⟩:=Fi.1 L
   exact(k s (Fm.1 l).1).unit _
  refine(Fl (f7 false) ?_ ?_).t (Kb F L false (Fo.1 (T O)).2.2)
  ·intro t Z
   obtain⟨e,o⟩:=Fm.1 Z
   exact Fm.2 ⟨FM _ Z,by rw[←o];exact(k _ e).src false⟩
  intro t e s l a
  obtain⟨e,o⟩:=Fm.1 e
  obtain⟨l,J⟩:=Fm.1 l
  have u:=o.t J.s
  have X:=congrArg Pf u
  exact(k t e).sJ (k s l) a (congrArg Ps u) X
 rw[F.basic.s3] at G
 refine(Nm _ K).t ?_
 rw[←mul_assoc]
 exact(Nl _ G.le).t (le_of_eq (by ring))
end
end
section
omit [Fintype ι] in
lemma pR.t5(h:pR P Q (3*R^2*T))(M:SP P D n C) (A:∀t∈E,VY P t)(k:i≠j)(G:0<R) (o:∀b,#(E.image (kK Q q i j b))<=R):T*#E<=n^3:=by
 let J:=E.image (T9 Q q i j)
 have S:#J<=R^2:=by
  rw[sq]
  refine le_trans (Fc ?_) ((FC ..).le.trans (NM (o false) (o true)))
  intro p s
  obtain⟨t,e,rfl⟩:=Fi.1 s
  exact Fp.2 ⟨FM _ e,FM _ e⟩
 have K (v)(_:v∈J):3*R^2*T*#(E.filter λt=>T9 Q q i j t=v)<=3*n^3:=h.l6 (q:=q) (v:=v) M (λt e=>A _ (Fm.1 e).1) k (λt e=>(Fm.1 e).2)
 have u:=Fs K
 rw[←fm,←FQ _ E,FN,smul_eq_mul] at u
 apply No _ (show 0<3*R^2 by positivity)
 rw[←mul_assoc]
 exact u.t ((Nl _ S).t (le_of_eq (by ring)))
lemma Thn(M:SP P D n C)(v:3*H<=n):TH P Q n K 1 H:=by
 intro q a A T E S u
 let J:=E.image Pf
 have L:#J<=n:=by
  rw[←M.basic.s3]
  refine Fl Ps ?_ ?_
  ·intro p l
   obtain⟨t,h,rfl⟩:=Fi.1 l
   exact(S t h).z
  intro p l G o e
  obtain⟨t,h,rfl⟩:=Fi.1 l
  obtain⟨s,k,rfl⟩:=Fi.1 o
  exact Pe (let b:=u s k;by
   obtain⟨i,B⟩:=uc.1 A
   have k:a.1 i≠0:=B
   have e (z:Complex):a.1 ⬝ᵥ mK Q q z=a.1 i*mK Q q z i:=by
    refine sum_eq_single_of_mem i (FV i) ?_
    intro j _ J
    have Z:a.1 j=0:=by
     by_contra h
     exact J (nD.1 T _ (MQ.2 h) _ (MQ.2 k))
    rw[Z,zero_mul]
   have o:=(e t.1.1).s.t ((show _=a.2 from(u t h)).t ((show _=a.2 from b).s.t (e s.1.1)))
   exact(BA q).j ((Q i).j (mul_left_cancel₀ k o))) e
 have e:E⊆jh P J:=λt h=>have l:=S t h;Fm.2 ⟨Fp.2 ⟨FM _ h,Fp.2 ⟨l.y,l.w⟩⟩,l.L4⟩
 calc _<=H*(n*(n*3)):=Nm _ ((Fc e).t ((Iu M J).t (Nl _ L)))
  _=3*H*n^2:=by ring
  _<=_:=(Nl _ v).t (le_of_eq (by ring))
end
def Am T:=2*(T^2)^2
def SPR T:=3*(Am T)^2*T
lemma TH.Mlt(h:TH P Q n K r (Am T*T))
  (I:pR P Q (SPR T))(hp:SP P D n C)(u:0<n)(e:0<T)
  (O:cT (Ft ι) T<=K)
  (Y:∀t∈E,Hg P K t)(v:∀t∈E,On Q q a (X t))
  (hi:a.1 i≠0)(M:a.1 j≠0)(J:i≠j)(V:#(XW a.1)<=r+1):T*#E<=50*n^3:=by
 let U:=GC.Rh P E Z n T
 let F:=E.filter λt=>Z t∉U
 let W:=wc E U Q q a n T
 let G:=d9 E U Q q a n T
 have S:T*#F<=n^3:=LH hp.basic.s3 (λt e=>(Y t e).z) T
 have L (b):T*#(G b)<=24*n^3:=let c:=u;by
  have o:=(zJ U (mK Q (q^^b)) (T^2)).mono
   ((Fc Gu).t hp.basic.s3.le)
  refine Ba.t6 (a:=λt=>p8 Q q a (f7 b t)) (b:=b) hp c o
   (λt e=>Y t (Fm.1 e).1) O ?_ ?_
  ·intro t h
   obtain⟨e,Z,u⟩:=Fm.1 h
   have B:=(Y t e).toVY
   exact⟨(lt_of_not_ge u).le,Fm.2 ⟨Z,(v t e).p8 (B.unit b) (B.wx b)⟩⟩
  intro s _ t _ h
  rw[h]
 have d:T*#(G false∪G true)<=24*n^3+24*n^3:=(Nm T (FU ..)).t
   (by rw[mul_add];exact Na (L _) (L _))
 have p:W⊆E:=Ff ..
 have A:T*#W<=n^3:=by
  refine pR.t5 (R:=Am T) (q:=q) I hp (λt e=>(Y t (p e)).toVY)
   J (by unfold Am;positivity) ?_
  intro b
  (refine qQ hp.basic.s3 u _ _
    (λt _=>(Ff ..).t ((Subset.refl _).t Gu)) (λt e=>(Fm.1 e).2 b) ?_
   intro s I t v o
   exact by
    refine h.Rh (q:=q^^b) u (Or.inr rfl) (λh=>jI hi M ((Y s (p I)).toVY.unit b) ((Y t (p v)).toVY.unit b) o (congrFun h i))
     (nf ((by
      apply card_lt_card
      constructor
      ·intro l o
       apply MQ.2
       intro e
       apply MQ.1 o
       simp[c9,coeff,e]
      intro I
      apply MQ.1 (I (MQ.2 M))
      simp[c9,mul_comm]:#(XW (c9 j (p8 Q q a (f7 b s)) (p8 Q q a (f7 b t))).1)<#(XW a.1)).te V)) Y ?_ ?_
    ·exact FL.t ((Ff ..).t (Subset.refl _))
    intro x X
    obtain⟨o,e⟩:=fi.1 X
    unfold On at*
    simp only[c9,sub_dotProduct,smul_dotProduct,smul_eq_mul,((Fm.1 o).2),((Fm.1 e).2)])
 have k:E⊆F∪W∪(G false∪G true):=by
  intro t e
  by_cases f:Z t∈U
  ·by_cases g:∀b,sZc U Q q a n T b t
   ·exact Fu _ (Fr _ (Fm.2 ⟨e,g⟩))
   apply Fr
   obtain⟨b,o⟩:=not_forall.1 g
   cases b
   ·exact Fu _ (Fm.2 ⟨e,f,o⟩)
   exact Fr _ (Fm.2 ⟨e,f,o⟩)
  exact Fu _ (Fu _ (Fm.2 ⟨e,f⟩))
 exact(Kh k S A d).t (by omega)
lemma f5 ι [Fintype ι] C r H (e:0<H):∃B K₀:Nat,0<B∧∀ᶠ n in FT,∀P D,SP P D n C->∀Q:ι->Ob.Zy,pR P Q B->∀K≥K₀,TH P Q n K r H:=by
 induction r generalizing H with
 |zero=>
  refine⟨1,0,by decide,Eo ?_⟩
  intro n P D _ Q _ K _ q a A u
  exact((by
   obtain⟨i,T⟩:=uc.1 A
   exact fC.2 ⟨i,MQ.2 T⟩:0<#(XW a.1)).ng u).elim
 |succ r ih=>
  obtain⟨B,K,v,h⟩:=ih _ (show 0<Am (50*H)*(50*H) by unfold Am;bound)
  refine⟨B+SPR (50*H),K+cT (Ft ι) (50*H),by omega,?_⟩
  filter_upwards[h,Fg (3*H)] with n o p
  intro P D t Q S k G
  let b:=o P D t Q (S.mono (NR ..)) k (by omega);let c:=e;let d:=p;let f:cT (Ft ι) (50*H)<=k:=(by omega);intro q a A G E s k
  rcases le_or_gt _ 1 with e|e
  ·exact Thn t d q a A e E s k
  obtain⟨i,T,j,p,J⟩:=oc.1 e
  have o:=b.Mlt (S.mono (ND ..)) t (by omega) (by omega) f s k (MQ.1 T) (MQ.1 p) J G
  rw[mul_assoc] at o
  exact No o (by simp)
end NY.GC
end
section
open Finset Matrix Module
open scoped Classical ComplexConjugate
namespace NY.Ray
variable{ι α β:Type}[Fintype ι][DecidableEq ι]{M T:M7 ι} {e x y z:V0 ι}{V:α->V0 ι}{A I J:Finset α}{m n r:Nat}
section
omit [DecidableEq ι]
variable[Nonempty ι]
def aX x:=if x=0 then(1:V0 ι) else x
lemma xI(x:V0 ι):aX x≠0:=by
 unfold aX
 split
 ·exact one_ne_zero
 trivial
omit [Nonempty ι] in
lemma xG(h:z=x+y):xQ x (aX y)∨xQ z (aX y)∨xQ z (aX x):=by
 by_cases p:x=0
 ·left
  rw[p,xQ]
  simp only[square,Pi.zero_apply,map_zero,sum_const_zero,zero_mul]
  exact mul_nonneg (by simp) (CN _)
 simp only[aX,if_neg p]
 by_cases P:y=0
 ·right;right
  rw[h,P,add_zero]
  rw[xQ,←qr,Complex.normSq_ofReal]
  nlinarith[sq_nonneg (square x)]
 rw[if_neg P]
 rcases(by
  subst z
  by_contra! H
  have X:=(n8 H.1).1
  have Y:=(n8 (mt xQ.symm H.2.2)).1
  have Z:=(n8 H.2.1).2
  rw[Zt,Cd,jj,qD] at X
  rw[Zt,Cd,jj,DJ y x,Cj,qD] at Y
  linarith:xQ x z∨xQ x y∨xQ z y) with h|h|h
 ·exact Or.inr (Or.inr h.symm)
 ·exact Or.inl h
 exact Or.inr (Or.inl h)
end
end NY.Ray
end
section
open Finset Filter Matrix
open scoped Classical ComplexConjugate
namespace NY.GC
open NY.Ob NY.Sw.oo NY.Lb NY.Ba NY.Ray
section
variable{ι:Type}[Fintype ι]{J:ι->Ob.Zy}{P S U:Finset Complex} {n C B H K T L R r m:Nat}{D:Finset Real}{b q:Bool}{f g:M0} {x y z w:Complex}{i j:ι}{s t:Tp}{W E:Finset Tp} {a d:oA ι}{c:V0 ι}{l:Tp->Complex}
section
def jE(J:ι->Ob.Zy) z:=Sum.elim (λx=>mK J false (z*x)) (mK J false)
end
section
def s5(J:ι->Ob.Zy)(z:Complex)(M:M7 ι):M7 ι:=Matrix.of λi j=>M i j*mK J false z j
lemma VH J x z(M:M7 ι):s5 J z M*ᵥ mK J false x=M*ᵥ mK J false (z*x):=by
 rw[km]
 ext i
 simp[s5,mulVec,dotProduct,mul_assoc]
def KA S U J n T z (M:M7 ι):=∀e≠0,T^2*#(cQ S (mK J false) (s5 J z M,e))<=n∧T^2*#(cQ U (mK J false) (M,e))<=n
lemma POS(F:#P=n)(Y:S⊆P)(I:U⊆P)(u:18*T^2<=Ft ι) (Q:ES (2*n) (S.disjSum U) (jE J z)):∃M,KA S U J n T z M:=by
 obtain⟨M,_,p⟩:=b3 Q
 refine⟨M,λe o=>?_⟩
 let A:=cZa (S.disjSum U) (jE J z) M e
 have k:T^2*#A<=n:=by
  apply No _ (show 0<18 by decide)
  rw[←mul_assoc]
  have v:#(S.disjSum U)<=2*n:=by
   rw[card_disjSum,two_mul]
   exact Na ((Fc Y).t F.le) ((Fc I).t F.le)
  exact(Nl _ u).t ((p e o).t (by omega))
 constructor
 ·refine(Nm _ (Fl Sum.inl ?_ (Sum.inl_injective ..).injOn)).t k
  intro x X
  obtain⟨X,h⟩:=Fm.1 X
  refine Fm.2 ⟨fj.2 X,?_⟩
  change xQ _ e at h
  rw[VH] at h
  exact h
 refine(Nm _ (Fl Sum.inr ?_ (Sum.inr_injective ..).injOn)).t k
 intro x X
 obtain⟨X,h⟩:=Fm.1 X
 exact Fm.2 ⟨nJ.2 X,h⟩
end
end
section
variable{ι:Type}[Fintype ι]{I:ι->Ob.Zy}{P S U:Finset Complex} {n C B H K T L R r m:Nat}{D:Finset Real}{b q:Bool}{f g:M0} {x y z w:Complex}{i j:ι}{s t:Tp}{W E:Finset Tp} {a d:oA ι}{c:V0 ι}{l:Tp->Complex} {M:Complex->M7 ι}
def left(I:ι->Ob.Zy)(M:Complex->M7 ι)(f:M0):BP ι:=(s5 I f.1 (M f.1),aX (M f.1*ᵥ mK I false f.2))
def right(I:ι->Ob.Zy)(M:Complex->M7 ι)(f:M0):BP ι:=(M f.1,aX (M f.1*ᵥ mK I false f.2))
def Ao(I:ι->Ob.Zy)(M:Complex->M7 ι)(z x:Complex):BP ι:=(M z,aX (s5 I z (M z)*ᵥ mK I false x))
lemma Tri I (M:Complex->M7 ι) (X:x∈S)(Z:z∈U)(u:a0 f x=z):x∈cQ S (mK I false) (left I M f)∨z∈cQ U (mK I false) (right I M f)∨z∈cQ U (mK I false) (Ao I M f.1 x):=by
 let e:M f.1*ᵥ mK I false z=s5 I f.1 (M f.1)*ᵥ mK I false x+M f.1*ᵥ mK I false f.2:=by
  rw[VH,←mulVec_add,←xk,←u];rfl
 rcases xG e with h|h|h
 ·exact Or.inl (Fm.2 ⟨X,h⟩)
 ·exact Or.inr (Or.inl (Fm.2 ⟨Z,h⟩))
 exact Or.inr (Or.inr (Fm.2 ⟨Z,h⟩))
def KT(E:Finset Tp) S I (M:Complex->M7 ι):=E.filter λt=>X t∈cQ S (mK I false) (left I M (f7 false t))
def HT(E:Finset Tp) U I (M:Complex->M7 ι):=E.filter λt=>Z t∈cQ U (mK I false) (right I M (f7 false t))
def VT(E:Finset Tp) U I (M:Complex->M7 ι):=E.filter λt=>Z t∈cQ U (mK I false) (Ao I M (f7 false t).1 (X t))
section
def bd m T:=DM.uo T (WD m (T^2))
variable[Nonempty ι]
end
lemma TH.t5[Nonempty ι]
  (h:TH P I n K (Ft ι) (Ft ι*T))(hp:SP P D n C)
  (k:0<n)(Q:∀t∈E,Hg P K t)
  (u:18*T^2<=Ft ι)(p:bd (Ft ι) T<=K):T*#E<=74*n^3:=by
 let S:=GC.Rh P E X n T
 let U:=GC.Rh P E Z n T
 obtain⟨M,o⟩:=(let a:=k;let b:=Subset.refl _;let c:=Subset.refl _;show ∃M:Complex->M7 ι,∀z≠0,KA S U I n T z (M z) by
  have p (z:Complex):∃M,z=0∨KA S U I n T z M:=by
   by_cases e:z=0
   ·exact⟨0,Or.inl e⟩
   obtain⟨M,k⟩:=GC.POS hp.basic.s3 (b.t Gu) (c.t Gu) u (let Y:=c;let J:=e;by
    intro c j A k o
    have M:Ft ι*#A.toLeft<=n:=by
     refine h.Rh (q:=false) (a:=(c*mK I false z,0)) a (Or.inl rfl)
      (by
       obtain⟨i,L⟩:=uc.1 j
       exact λh=>mul_ne_zero (show c i≠0 from L) (kN I false i J) (congrFun h i)) (Slt _) Q ?_ ?_
     ·exact λ_ e=>b (fj.1 (k (mem_toLeft.1 e)))
     intro x v
     change(c*mK I false z) ⬝ᵥ mK I false x=0
     rw[(λI c x z=>(by
      rw[km]
      simp[dotProduct,mul_assoc]:(c*mK I false z) ⬝ᵥ mK I false x=c ⬝ᵥ mK I false (z*x)))]
     exact o _ (mem_toLeft.1 v)
    have O:Ft ι*#A.toRight<=n:=by
     refine h.Rh (q:=false) (a:=(c,0)) a (Or.inr rfl) j (Slt _) Q ?_ ?_
     ·exact λ_ e=>Y (nJ.1 (k (mem_toRight.1 e)))
     exact λ_ e=>o _ (mem_toRight.1 e)
    rw[←card_toLeft_add_card_toRight (u:=A),mul_add]
    omega)
   exact⟨M,Or.inr k⟩
  choose M k using p
  exact⟨M,λz e=>(k z).rl e⟩)
 have j:=(let c:=k;let d:=p;let f:=o;show T*#(KT E S I M∪HT E U I M∪VT E U I M)<=72*n^3 by
  have j:=(jr S (mK I false) (T^2)).mono ((Fc Gu).t hp.basic.s3.le)
  have k:=(jr U (mK I false) (T^2)).mono ((Fc Gu).t hp.basic.s3.le)
  have B (t)(e:t∈E):=f _ ((Q t e).toVY.unit false).ne
  have o:T*#(KT E S I M)<=24*n^3:=by
   refine Ba.s8 (a:=λt=>left I M (f7 false t)) (b:=false)
    hp c j (λt e=>Q t (Fm.1 e).1) d ?_ ?_
   ·intro t h
    obtain⟨e,h⟩:=Fm.1 h
    exact⟨(B t e _ (xI _)).1,h⟩
   intro s _ t _ h
   rw[h]
  have p:T*#(HT E U I M)<=24*n^3:=by
   refine Ba.t6 (a:=λt=>right I M (f7 false t)) (b:=false)
    hp c k (λt e=>Q t (Fm.1 e).1) d ?_ ?_
   ·intro t h
    obtain⟨e,h⟩:=Fm.1 h
    exact⟨(B t e _ (xI _)).2,h⟩
   intro s _ t _ h
   rw[h]
  have u:T*#(VT E U I M)<=24*n^3:=by
   refine Ba.c3 (a:=λt=>Ao I M (f7 false t).1 t.1.1)
    hp c k (λt e=>Q t (Fm.1 e).1) d ?_ ?_
   ·intro t h
    obtain⟨e,h⟩:=Fm.1 h
    exact⟨(B t e _ (xI _)).2,h⟩
   intro s _ t _ h G
   rw[h,G]
  exact(Kh (Subset.refl _) o p u).t (by omega))
 have v:=LH (l:=X) hp.basic.s3 (λt e=>(Q t e).x) T
 have A:=LH (l:=Z) hp.basic.s3 (λt e=>(Q t e).z) T
 exact(Kh (by
  intro t e
  by_cases F:X t∈S
  ·by_cases g:Z t∈U
   ·apply Fr
    rcases Tri (f:=f7 false t) I M F g ((Q t e).toVY.wx false) with h|h|h
    ·exact Fu _ (Fu _ (Fm.2 ⟨e,h⟩))
    ·exact Fu _ (Fr _ (Fm.2 ⟨e,h⟩))
    exact Fr _ (Fm.2 ⟨e,h⟩)
   exact Fu _ (Fr _ (Fm.2 ⟨e,g⟩))
  exact Fu _ (Fu _ (Fm.2 ⟨e,F⟩))) v A j).t (by omega)
lemma VQ C H (J:0<H):∃K:Nat,0<K∧∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->∀E:Finset Tp,(∀t∈E,Hg P K t)->H*#E<=n^3:=by
 let T:=74*H
 let m:=18*T^2
 let G:0<T:=by unfold T;positivity
 have o:0< m:=by unfold m;positivity
 let _:NeZero m:=⟨o.ne'⟩
 obtain⟨B,K,p,h⟩:=f5 (Fin m) C m (m*T) (nP o G)
 let k:=K+bd m T+1
 refine⟨k,Nc _,?_⟩
 filter_upwards[h,(by
  filter_upwards[AQ.pack C m B p] with n p
  intro P D S s
  obtain⟨U,L,h⟩:=p _ _ S s
  let e:=(eO ((cC U).t L)).symm
  refine⟨λi=>(e i).1,λi j o=>?_⟩
  exact h _ (e i).2 _ (e j).2 (λh=>o (e.injective (Subtype.ext h))):∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->∃I:Fin m->Ob.Zy,pR P I B),FE 0] with n v l A
 intro P D S s E u
 let⟨I,e⟩:=l _ _ S s
 let hc:=v _ _ S I e k (by unfold k;omega)
 let a:=Fy m
 let L:TH P I n k (Ft (Fin m)) (Ft (Fin m)*T):=by
  rwa[a]
 let b:=L.t5 S A u (by rw[a]) (by rw[a];unfold k;omega)
 unfold T at b
 rw[mul_assoc] at b
 exact No b (by simp)
end
end NY.GC
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.PU
open NY.Sw NY.Sw.oo NY.Lb NY.Ba NY.SK
section
variable{P X Y:Finset Complex}{n C B H K T r m J:Nat}{D:Finset Real}{q:Bool} {i j:P1}{s t:Tp}{W E:Finset Tp}{A L:Finset P1} {G:Type*}[AddCommGroup G]{a b u v:Complex->G}{φ:Real->G}
lemma xv{α}{I}(f:α->Finset P1) (h:lst P m)(w:∀a∈I,#(f a)<=(2*m)^2) (F:∀t∈E,VY P t∧C4 P q t<=K) (M:∀t∈E,∃a∈I,t.1∈f a∧t.2∈f a):#(E \ Vl P m J)<=8134944*(∑a∈I,#(f a))*(2*m)*gS K:=by
 let Z (a):=M4 (BA q) (saf P m (f a)) K
 let d:E \ Vl P m J⊆I.biUnion Z:=by
  intro t k
  let⟨e,x⟩:=mem_sdiff.1 k
  let⟨a,c,T,g⟩:=M t e
  exact Fb.2 ⟨a,c,(let b:=f a;let n:=(F t e).1;let p:=(F t e).2;let r:=g;by
   obtain⟨l,g,_⟩:=uV (i:=t.1) (j:=t.2) (J:=J) (vF.1 n) x
   have c:t.1∈saf P m b:=mem_sdiff.2 ⟨fi.2 ⟨T,Fp.2 ⟨n.x,n.z⟩⟩,l⟩
   have d:t.2∈saf P m b:=mem_sdiff.2 ⟨fi.2 ⟨r,Fp.2 ⟨n.y,n.w⟩⟩,g⟩
   have M:t.1≠t.2:=λh=>n.xy (congrArg Pf h)
   refine Fm.2 ⟨Fo.2 ⟨c,d,M⟩,f7 q t,n.unit q,Fo.2 ⟨Fm.2 ⟨c,n.wx q⟩,Fm.2 ⟨d,n.wY q⟩,M⟩,?_⟩
   rw[C4,←SRC] at p
   exact(Fc (ff _ (fS.t fR))).t p)⟩
 refine(Fc d).t (fB.trans ?_)
 rw[fm,sM,sM]
 exact Fs (λa c=>let b:=w a c;by
  have c:=(h _ (fS.t fR) sdiff_disjoint (2*m) le_rfl ((YN ..).t b) _ (Ba.T2 q)).2 K
  exact c.t (Nl _ (Nl _ (Nm _ (YN ..)))))
end
section
variable{P X Y:Finset Complex}{n C B H K T r m J:Nat}{D:Finset Real}{q:Bool} {i j:P1}{s t:Tp}{W E:Finset Tp}{A L:Finset P1} {G:Type*}[AddCommGroup G]{a b u v:Complex->G}{φ:Real->G} {α:Type*}[DecidableEq α]{p d:P1->α}
section
def group X(a:Complex->G) r(p:P1->α) z:=(T3 X a r×ˢ X).filter λi=>p i=z
def vE(a:Complex->G)(p:P1->α):=∀i j,i.2=j.2->p i=p j->a i.1=a j.1
omit [AddCommGroup G] in
lemma qK X r z (h:vE a p):#(group X a r p z)<=#X*(#X/r^2):=by
 refine cY Ps (λi hi=>(Fp.1 (Fm.1 hi).1).2) ?_
 intro x _
 let Y:=(group X a r p z).filter (λi=>i.2=x)
 change #Y<=#X/r^2
 rcases Y.eN with y|⟨j,c⟩
 ·rw[y,cE];exact Nz _
 let⟨c,l⟩:=Fm.1 c
 let⟨P,g⟩:=Fm.1 c
 refine(Fl Pf ?_ ?_).t (Fm.1 (Fp.1 P).1).2
 ·intro i hi
  let⟨hi,f⟩:=Fm.1 hi
  let⟨s,e⟩:=Fm.1 hi
  exact Fm.2 ⟨(Fm.1 (Fp.1 s).1).1,h i j (f.t l.s) (e.t g.s)⟩
 intro i hi j c h
 exact Pe h ((Fm.1 hi).2.t (Fm.1 c).2.s)
omit [AddCommGroup G] in
lemma gQ X(a:Complex->G) r p(I:Finset α):∑z∈I,#(group X a r p z)<=#X^2:=by
 unfold group
 rw[Fe _ I p]
 exact(FF ..).t (by
  rw[FC,sq]
  exact Nl _ (FF ..))
omit [AddCommGroup G] in
lemma GB(P:SP X D n C)(h:Bg X n r B m J)(e:0<r) z(c:vE a p):#(group X a r p z)<=m^2:=by
 refine(qK _ _ _ c).t ?_
 rw[P.basic.s3]
 apply No _ (pow_pos e 2)
 calc _=n*(r^2*(n/r^2)):=by ring
  _<=n*n:=Nm _ (Nv ..)
  _<=r^2*m^2:=by rw[←sq,←mul_pow];exact Np h.L6 _
end
section
def Qe B K:=65079552*gS K+B
omit [AddCommGroup G] in
lemma s6(P:SP X D n C)(h:Bg X n r B m J)(e:0<r) (u:∀t∈E,VY X t∧C4 X q t<=K) (f:∀t∈E,t.1.1∈T3 X a r∧t.2.1∈T3 X b r) (g:vE a p)(k:vE b d)(l:∀t∈E,p t.1=d t.2):r*#E<=Qe B K*n^3:=by
 let L (z):=group X a r p z∪group X b r d z
 let I:=(X×ˢ X).image p
 have hc:∑z∈I,#(L z)<=2*n^2:=calc _<=∑z∈I,(#(group X a r p z)+#(group X b r d z)):=Fs λz _=>FU ..
  _<=_:=by
   rw[Fd,←P.basic.s3,two_mul]
   exact Na (gQ ..) (gQ ..)
 have S (z)(_:z∈I):#(L z)<=(2*m)^2:=by
  refine(FU ..).t ((Na (GB P h e z g) (GB P h e z k)).t ?_)
  nlinarith
 have o:#(E \ Vl X m J)<=8134944*(2*n^2)*(2*m)*gS K:=by
  refine(xv L h.vM S u ?_).t (by gcongr)
  intro t c
  have v:=(u t c).1
  exact⟨p t.1,FM _ (Fp.2 ⟨v.x,v.z⟩),Fu _ (Fm.2 ⟨Fp.2 ⟨(f _ c).1,v.z⟩,rfl⟩),Fr _ (Fm.2 ⟨Fp.2 ⟨(f _ c).2,v.w⟩,(l t c).s⟩)⟩
 refine(Nm _ (fA (s:=E) (t:=Vl X m J))).t ?_
 rw[mul_add]
 refine(Na (Nm _ o) h.DSC).t ?_
 calc _=32539776*n^2*(r*m)*gS K+B*n^3:=by ring
  _<=32539776*n^2*(2*n)*gS K+B*n^3:=by gcongr _*?_*_+_;exact h.h0
  _=_:=by unfold Qe;ring
def Ag(a b u v:Complex->G)(t:Tp):=a t.1.1+b t.2.1=u t.1.2+v t.2.2
lemma L6(P:SP X D n C)(h:Bg X n r B m J)(g:0<r) (U:∀t∈E,VY X t∧C4 X q t<=K) (k:∀t∈E,t.1.1∈T3 X a r∧t.2.1∈T3 X b r) (f:∀t∈E,a t.1.1+b t.2.1=u t.1.2+v t.2.2):r*#E<=Qe B K*n^3:=by
 refine s6 (p:=λi=>a i.1-u i.2) (d:=λj=>v j.2-b j.1) P h g U k ?_ ?_ ?_
 ·intro i j c e
  simp only[c] at e
  exact sub_left_inj.1 e
 ·intro i j c e
  simp only[c] at e
  exact sub_right_inj.1 e
 grind
end
section
universe w
def Uf X n r H:=∀(R:Type w)[AddCommGroup R](a b u v:Complex->R)(E:Finset Tp),(∀t∈E,VY X t)->(∀t∈E,t.1.1∈T3 X a r∧t.2.1∈T3 X b r)-> (∀t∈E,Ag a b u v t)->H*#E<=n^3
lemma uB(Z:SP X D n C)(h:Bg X n r B m J)(c:0<r)
  (g:2*H*(3*Qe B K)<=r)
  (U:∀F:Finset Tp,(∀t∈F,Hg X K t)->2*H*#F<=n^3):Uf.{w} X n r H:=by
 intro G _ a b u v E T k f
 let F:=E.filter λt=>Hg X K t
 let A:=E.filter λt=>¬Hg X K t
 have S:2*H*#F<=n^3:=U _ (λt z=>(Fm.1 z).2)
 have l:r*#A<=3*Qe B K*n^3:=(let p:=A;let x:=c;let y:∀t∈p,VY X t:=λt z=>T t (Fm.1 z).1;let I:∀t∈p,¬Hg X K t:=λt z=>(Fm.1 z).2;let L:∀t∈p,t.1.1∈T3 X a r∧t.2.1∈T3 X b r:=λt z=>k t (Fm.1 z).1;let M:∀t∈p,Ag a b u v t:=λt z=>f t (Fm.1 z).1;by
   let F (q):=p.filter λt=>C4 X q t<=K
   let A:=p.filter λt=>C4 X false (Ba.f1 t)<=K
   have c (q):r*#(F q)<=Qe B K*n^3:=by
    refine L6 (a:=a) (b:=b) (u:=u) (v:=v) (q:=q) Z h x
     (λt z=>⟨y t (Fm.1 z).1,(Fm.1 z).2⟩)
     (λt z=>L t (Fm.1 z).1) (λt z=>M t (Fm.1 z).1)
   have U:r*#A<=Qe B K*n^3:=let d:∀t∈A,VY X t∧C4 X false (Ba.f1 t)<=K:=(λt z=>⟨y t (Fm.1 z).1,(Fm.1 z).2⟩);let i:∀t∈A,t.1.1∈T3 X a r∧t.2.1∈T3 X b r:=(λt z=>L t (Fm.1 z).1);let j:∀t∈A,Ag a b u v t:=(λt z=>M t (Fm.1 z).1);by
    rw[←FI A kQ.injective]
    refine L6 (a:=a) (b:=b) (u:=v) (v:=u) (q:=false) Z h x ?_ ?_ ?_
    ·intro t c
     obtain⟨s,P,rfl⟩:=Fi.1 c
     exact⟨(d _ P).1.f1,(d _ P).2⟩
    ·intro t c
     obtain⟨s,P,rfl⟩:=Fi.1 c
     exact i s P
    intro t c
    obtain⟨s,P,rfl⟩:=Fi.1 c
    exact(j _ P).t (add_comm ..)
   have P:p⊆F false∪F true∪A:=by
    intro t z
    by_cases Q:C4 X false (Ba.f1 t)<=K
    ·exact Fr _ (Fm.2 ⟨z,Q⟩)
    apply Fu
    by_cases V:C4 X false t<=K
    ·exact Fu _ (Fm.2 ⟨z,V⟩)
    by_cases W:C4 X true t<=K
    ·exact Fr _ (Fm.2 ⟨z,W⟩)
    exact(I _ z ⟨y _ z,λq=>by cases q<;>omega,by omega⟩).elim
   exact(GC.Kh P (c false) (c true) U).t (le_of_eq (by ring)))
 have e:2*H*#A<=n^3:=by
  apply No _ c
  calc
   _=2*H*(r*#A):=by ring
   _<=2*H*(3*Qe B K*n^3):=Nm _ l
   _<=_:=by rw[←mul_assoc];exact Nl _ g
 have P:#F+#A=#E:=FA _
 rw[←P,mul_add]
 rw[mul_assoc] at e S
 omega
end
section
universe w
variable{R:Type w}[AddCommGroup R]{a b:Complex->R}{φ:Real->R}
def uU(a b:Complex->R)(φ:Real->R)(A:Finset P1):=∀i∈A,a i.1+b i.2=φ (s0 i)
end
section
universe w
variable{R:Type w}[AddCommGroup R]{a b:Complex->R}{φ:Real->R}
lemma Uf.d1(U:SP X D n C)(h:Uf.{w} X n r (9*T^2*C+1))(k:0<n)(M:0<r)
  (g:A⊆X.offDiag)(Q:uU a b φ A)(z:n^2<=T*#A):oH a b A n C (T*r^2):=by
 rcases(by
  let S:=A.filter λe=>e∈T3 X a r×ˢ T3 X b r
  let H:=A.filter λe=>a e.1∈rq X a r
  let K:=A.filter λe=>b e.2∈rq X b r
  have l:3*T*#S<n^2:=(let d:=(Ff ..).t g;let m:S⊆T3 X a r×ˢ T3 X b r:=λe g=>(Fm.1 g).2;let s:uU a b φ S:=λe g=>Q e (Fm.1 g).1;show 3*T*#S<n^2 by
    have e:(9*T^2*C+1)*#(RR S s0)<=n^3:=by
     refine h R a b a b _ ?_ ?_ ?_
     ·intro t J
      obtain⟨⟨p,q⟩,c,rfl⟩:=Fi.1 J
      obtain⟨e,heq⟩:=Fm.1 c
      exact vF.2 (AI (d (Fp.1 e).1)
       (d (Fp.1 e).2) heq)
     ·intro t J
      obtain⟨⟨p,q⟩,c,rfl⟩:=Fi.1 J
      exact Fp.1 (m (Fp.1 (Fm.1 c).1).1)
     intro t J
     obtain⟨⟨p,q⟩,c,rfl⟩:=Fi.1 J
     obtain⟨L,o⟩:=Fm.1 c
     exact(s p (Fp.1 L).1).t
      ((congrArg φ o).t (s q (Fp.1 L).2).s)
    have B:=qC U d
    rw[←FI (sJ S s0) kl.injective] at B
    by_contra! g
    have E:n^4<n^4:=calc
     _<=(3*T*#S)^2:=by rw[show n^4=(n^2)^2 by ring];exact Np g _
     _=(3*T)^2*#S^2:=mul_pow ..
     _<=_:=Nm _ B
     _=n*(9*T^2*C*#(RR S s0)):=by unfold Lb.RR;ring
     _<n*((9*T^2*C+1)*#(RR S s0)):=by
      have l:0<#S:=Ns (lt_of_lt_of_le (pow_pos k _) g)
      exact nF (nO (by omega) (Ns ((pow_pos l 2).te B))) k
     _<=n*n^3:=Nm _ e
     _=_:=by ring
    exact E.false)
  have B:#A<=#S+#H+#K:=by
   have J:A⊆S∪H∪K:=by
    intro e c
    obtain⟨x,y,_⟩:=Fo.1 (g c)
    by_cases F:zT X a (a e.1)<=#X/r^2
    ·by_cases G:zT X b (b e.2)<=#X/r^2
     ·exact Fu _ (Fu _ (Fm.2
       ⟨c,Fp.2 ⟨Fm.2 ⟨x,F⟩,Fm.2 ⟨y,G⟩⟩⟩))
     exact Fr _ (Fm.2 ⟨c,Fm.2
      ⟨FM _ y,not_le.1 G⟩⟩)
    exact Fu _ (Fr _ (Fm.2 ⟨c,Fm.2
     ⟨FM _ x,not_le.1 F⟩⟩))
   exact(Fc J).t ((FU ..).t
    (Nd (FU ..) _))
  have L:n^2<=3*T*#H∨n^2<=3*T*#K:=by
   have c:=Nm T B
   rw[mul_add,mul_add] at c
   simp only[mul_assoc] at l⊢
   omega
  rcases L with c|c
  ·left
   obtain⟨z,Z⟩:=Da (u:=Pf) A X a M
   exact⟨z,c.t ((Nm _ Z).t (by
    rw[←mul_assoc,mul_assoc 3 T (r^2)]
    exact Nl _ (Nm _ (NS (by decide:13≠0) _))))⟩
  right
  obtain⟨z,Z⟩:=Da (u:=Ps) A X b M
  exact⟨z,c.t ((Nm _ Z).t (by
    rw[←mul_assoc,mul_assoc 3 T (r^2)]
    exact Nl _ (Nm _ (NS (by decide:13≠0) _))))⟩:(∃z,n^2<=3*(T*r^2)^13*#(c0 A (a∘Pf) z))\/(∃z,n^2<=3*(T*r^2)^13*#(c0 A (b∘Ps) z))) with⟨x,l⟩|⟨y,o⟩
 ·have I (i)(hi:i∈c0 A (a∘Pf) x)
    (j)(e:j∈c0 A (a∘Pf) x)(c:s0 i=s0 j):b i.2=b j.2:=by
   obtain⟨hi,(eJ:a i.1=x)⟩:=Fm.1 hi
   obtain⟨e,(eK:a j.1=x)⟩:=Fm.1 e
   have f:=(Q _ hi).t ((congrArg φ c).t (Q _ e).s)
   rw[eJ,eK] at f
   exact add_left_cancel f
  obtain⟨y,o⟩:=wS (a:=b) U k ((Ff ..).t g) l
   (Or.inr rfl) I
  refine⟨_,(Ff ..).t (Ff ..),o,x,y,?_⟩
  intro i hi
  exact⟨(Fm.1 (Fm.1 hi).1).2,(Fm.1 hi).2⟩
 have I (i)(hi:i∈c0 A (b∘Ps) y)
   (j)(e:j∈c0 A (b∘Ps) y)(c:s0 i=s0 j):a i.1=a j.1:=by
  obtain⟨hi,(eJ:b i.2=y)⟩:=Fm.1 hi
  obtain⟨e,(eK:b j.2=y)⟩:=Fm.1 e
  have f:=(Q _ hi).t ((congrArg φ c).t (Q _ e).s)
  rw[eJ,eK] at f
  exact add_right_cancel f
 obtain⟨x,l⟩:=wS (a:=a) U k ((Ff ..).t g) o
  (Or.inl rfl) I
 refine⟨_,(Ff ..).t (Ff ..),l,x,y,?_⟩
 intro i hi
 exact⟨(Fm.1 hi).2,(Fm.1 (Fm.1 hi).1).2⟩
end
section
universe w
variable{R:Type w}[AddCommGroup R]{a b:Complex->R}{φ:Real->R}
def Jo(X:Finset Complex)(n T Q:Nat):=∀(G:Type w)[AddCommGroup G](a b:Complex->G)(φ:Real->G)(A:Finset P1),A⊆X.offDiag->uU a b φ A->n^2<=T*#A-> ∃S⊆A,n^2<=Q*#S∧∃x y,∀i∈S,a i.1=x∧b i.2=y
lemma xU(e:0<C) T:∃Q:Nat,0<Q∧∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P-> Jo.{w} P n T Q:=by
 let⟨r,x,h⟩:=(let d:=(9*T^2*C).succ;show ∃r:Nat,0<r∧∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->Uf.{w} P n r d by
  obtain⟨B,c⟩:=IZ e
  obtain⟨K,_,k⟩:=GC.VQ C (2*d) (by omega)
  let r:=2*d*(3*Qe B K)+1
  refine⟨r,Nc _,?_⟩
  filter_upwards[c,k,Fg (30*r^13)] with n c k f
  intro P D t s
  obtain⟨m,J,h⟩:=c _ _ t s r (Nc _) f
  exact uB t h (Nc _) (NC _) (k _ _ t s))
 refine⟨27*C*(T*r^2)^26+1,Nc _,?_⟩
 filter_upwards[h,FE 0] with n l o
 intro P D t s G _ a b φ A k j g
 let⟨S,L,f,c⟩:=(l _ _ t s).d1 t o x k j g
 exact⟨S,L,f.t (Nl _ (NC _)),c⟩
lemma ua{β γ}[DecidableEq γ]{E}{J}(g:β->γ) (c:J.Nonempty)(f:∀i∈E,g i∈J):∃j∈J,#E<=#J*#(E.filter λi=>g i=j):=by
 let⟨j,c,h⟩:=fe J (λj=>#(E.filter λi=>g i=j)) c
 exact⟨j,c,RD.lK g f h⟩
end
section
abbrev DH:=ℤ×ℤ
def gd(s:Real)(x:Complex):DH:=(⌊x.re/s⌋,⌊x.im/s⌋)
def sH:=Icc (-3:ℤ) 3×ˢ Icc (-3:ℤ) 3
variable{s:Real}{x y z:Complex}
lemma Yl{x y z:Real}(S:0<s)(h:|x+y-z|<=s):⌊x/s⌋+⌊y/s⌋-⌊z/s⌋∈Icc (-3:ℤ) 3:=by
 let l:|x/s+y/s-z/s|<=1:=by
  rw[←add_div,←sub_div,abs_div,abs_of_pos S,div_le_one S]
  exact h
 let⟨M,hu⟩:=abs_le.1 l
 let o:=If (x/s)
 let w:=If (y/s)
 let hc:=If (z/s)
 let f:=Il (x/s)
 let g:=Il (y/s)
 let k:=Il (z/s)
 rw[FK]
 have c:(-3:Real)<=(⌊x/s⌋:Real)+⌊y/s⌋-⌊z/s⌋:=by linarith
 have e:(⌊x/s⌋:Real)+⌊y/s⌋-⌊z/s⌋<=3:=by linarith
 exact⟨by exact_mod_cast c,by exact_mod_cast e⟩
lemma o5(S:0<s)(h:‖x+y-z‖<=s):gd s x+gd s y-gd s z∈sH:=by
 let c:=(Ca _).t h
 let i:=(Ci _).t h
 rw[CR,Cd] at c
 rw[Cs,oi] at i
 exact Fp.2 ⟨Yl S c,Yl S i⟩
lemma GJ{x y}(S:0<s)(e:⌊x/s⌋=⌊y/s⌋):|x-y|<=s:=by
 let h:|(x-y)/s|<=1:=by
  let u:=Il (x/s)
  let l:=If (x/s)
  rw[e] at u l
  rw[sub_div,abs_le]
  constructor<;>linarith[If (y/s),Il (y/s)]
 rwa[abs_div,abs_of_pos S,div_le_one S] at h
lemma eR(S:0<s)(e:gd s x=gd s y):‖x-y‖<=2*s:=by
 let h:=GJ S (x:=x.re) (y:=y.re) (congrArg Pf e)
 refine(Cl _).t ?_
 rw[CR,Cs,two_mul]
 exact add_le_add h (GJ S (x:=x.im) (y:=y.im) (congrArg Ps e))
end
def uG(P:Finset Complex)(n T Q:Nat):=∀(a b:Complex->Complex)(φ:Real->Complex)(s:Real),0<s-> ∀A⊆P.offDiag,n^2<=T*#A-> (∀i∈A,‖a i.1+b i.2-φ (s0 i)‖<=s)-> ∃S⊆A,n^2<=Q*#S∧∀i∈S,∀j∈S,‖a i.1-a j.1‖<=2*s∧‖b i.2-b j.2‖<=2*s
lemma Jo.uH(h:Jo.{0} P n (T*#sH) K):uG P n T K:=by
 intro a b φ s J A g f L
 have k:sH.Nonempty:=⟨(0,0),by simp[sH]⟩
 obtain⟨S,c,l,x,y,B⟩:=(let m:=gd s∘a;let p:=gd s∘b;let q:=gd s∘φ;let r:=g;let t:=f;let u:∀i∈A,(gd s∘a) i.1+(gd s∘b) i.2-(gd s∘φ) (s0 i)∈sH:=λi hi=>PU.o5 J (L i hi);(by
  let g (i:P1):=m i.1+p i.2-q (s0 i)
  obtain⟨z,_,l⟩:=ua g k u
  let F:=A.filter λi=>g i=z
  have e:n^2<=T*(#sH)*#F:=by
   rw[mul_assoc]
   exact t.t (Nm _ (l.t (Nl _ le_rfl)))
  have f:uU m p (λd=>z+q d) F:=λ_ h=>sub_eq_iff_eq_add.1 (Fm.1 h).2
  obtain⟨S,J,c⟩:=h DH m p _ F ((Ff ..).t r) f e
  exact⟨S,J.t (Ff ..),c⟩:∃S⊆A,n^2<=K*#S∧∃x y,∀i∈S,m i.1=x∧p i.2=y))
 exact⟨S,c,l,λi hi j e=>⟨eR J ((B _ hi).1.t (B _ e).1.s),eR J ((B _ hi).2.t (B _ e).2.s)⟩⟩
lemma uH(c:0<C) T:∃K:Nat,0<K∧∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P-> uG P n T K:=by
 let⟨K,k,h⟩:=xU.{0} c (T*#sH)
 refine⟨K,k,?_⟩
 filter_upwards[h] with n e
 exact λP D hp hg=>(e _ _ hp hg).uH
end
end NY.PU
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.AK
open NY.RD (Pt Q det lK Sg)
open NY.Ph NY.Sw NY.Sw.oo NY.SH
variable{P X Y U V:Finset Complex}{n C B T K L H M N:Nat}{D:Finset Real} {i j:P1}{I J A:Finset P1}{x y z:Complex}{c s t:Real}{a b:Complex->Real} {f:cH Complex}{u w:Complex->Complex}
def BE(r:P1->Real)(J:Finset P1) z:=J.filter (λi=>r (i.1,z)<=r i)
lemma slc r (F:#P=n)(v:0<n) (d:J⊆P×ˢ P)(O:n^2<=T*#J):∃z,n^2<=2*T^2*#(BE r J z):=by
 obtain⟨z,Z,g⟩:=fe P (λz=>#(BE r J z)) (fC.1 (F.s ▸ v))
 let I:=RD.sJ J Pf
 let L:=I.filter (λe=>r e.2<=r e.1)
 have t:#J^2<=n*#I:=by
  refine(RD.cw J Pf).t (Nl _ ?_)
  rw[←F]
  exact Fc (ft.2 (λ_ hi=>(Fp.1 (d hi)).1))
 have s:#I<=2*#L:=by
  apply kT _ (r)
  intro e h
  obtain⟨h,K⟩:=Fm.1 h
  obtain⟨hi,d⟩:=Fp.1 h
  exact Fm.2 ⟨Fp.2 ⟨d,hi⟩,K.s⟩
 have q:#L<=#P*#(BE r J z):=by
  refine lK (λe=>e.2.2) ?_ ?_
  ·intro e h
   exact(Fp.1 (d (Fp.1 (Fm.1 (Fm.1 h).1).1).2)).2
  intro a G
  refine le_trans (Fl Pf ?_ ?_) (g _ G)
  ·rintro⟨i,x,y⟩ h
   obtain⟨k,(W:y=a)⟩:=Fm.1 h
   obtain⟨l,K⟩:=Fm.1 k
   obtain⟨m,(S:i.1=x)⟩:=Fm.1 l
   exact Fm.2 ⟨(Fp.1 m).1,by rw[S,←W];exact K⟩
  intro i hi j d h
  obtain⟨hi,o⟩:=Fm.1 hi
  obtain⟨d,p⟩:=Fm.1 d
  have A:i.1.1=i.2.1:=(Fm.1 (Fm.1 hi).1).2
  exact Pe h (Pe (A.s.t ((congrArg Pf h).t (Fm.1 (Fm.1 d).1).2)) (o.t p.s))
 rw[F] at q
 refine⟨z,No ?_ (pow_pos v 2)⟩
 calc _<=(T*#J)^2:=by rw[←sq];exact Np O _
  _=T^2*#J^2:=mul_pow ..
  _<=T^2*(n*(2*(n*#(BE r J z)))):=Nm _ (t.t (Nm _ (s.t (Nm _ q))))
  _=_:=by ring
def radius(u:Complex->Complex)(i:P1):Real:=‖u i.1-u i.2‖
def Am(u:Complex->Complex)(i:P1):Real:=Rl (radius u i)
def t5(f:cH Complex)(t:Real):Real:=Rl ‖f.L4 t‖
lemma RPS(U:SI u (P:Set Complex))(H:i∈P.offDiag):0<radius u i:=by
 let⟨d,g,h⟩:=Fo.1 H
 exact norm_pos_iff.2 (sub_ne_zero.2 (λe=>h (U d g e)))
lemma sum(h:F1 f P)(H:i∈P.offDiag):Am (f0 f) i+Am (s4 f) i=t5 f (s0 i):=by
 rw[Am,Am,←Rm (RPS (u:=f0 f) h.fst H).ne' (RPS (u:=s4 f) h.snd H).ne']
 let⟨d,e,_⟩:=Fo.1 H
 rw[t5,show i=(i.1,i.2) from rfl,h.ok _ d _ e,Q,norm_mul]
 rfl
lemma uw(S:0<s)(e:0<t)(h:s<=2*t):Rl s-Rl t<=1:=by
 have d:=Rg S h
 rw[Rm (by simp) e.ne'] at d
 linarith[RL (by norm_num:(0:Real)<2)]
lemma c5(S:0<s)(h:s<=2*t)(k:t<=2*s):|Rl s-Rl t|<=1:=by
 let d:0<t:=by linarith
 exact abs_sub_le_iff.2 ⟨uw S d h,uw d S k⟩
lemma rlt(p:0<radius u (x,y))(h:radius u (x,z)<=radius u (x,y)):|Am u (x,y)-Am u (x,z)|<=1∨|Am u (x,y)-Am u (y,z)|<=1:=by
 by_cases H:radius u (x,y)<=2*radius u (x,z)
 ·exact Or.inl (c5 p H (by linarith))
 right
 apply c5 p
 ·simp only[radius] at*
  linarith[norm_sub_le_norm_sub_add_norm_sub (u x) (u z) (u y),norm_sub_rev (u z) (u y)]
 simp only[radius] at*
 linarith[norm_sub_le_norm_sub_add_norm_sub (u y) (u x) (u z),norm_sub_rev (u y) (u x)]
lemma OA(h:J⊆P.offDiag):J⊆P×ˢ P:=λ_ hi=>Fp.2 ⟨(Fo.1 (h hi)).1,(Fo.1 (h hi)).2.1⟩
lemma anc(H:SI u (P:Set Complex))(p:#P=n)(l:0<n) (e:J⊆P.offDiag)(g:n^2<=T*#J)(o:4<=T):∃U⊆J,n^2<=T^3*#U∧∃a:Complex->Real,(∀i∈U,|Am u i-a i.1|<=1)∨(∀i∈U,|Am u i-a i.2|<=1):=by
 let⟨z,Z⟩:=slc (radius u) p l (OA e) g
 let L:=BE (radius u) J z
 let a (x:Complex):=Am u (x,z)
 let k (i:P1)(hi:i∈L):|Am u i-a i.1|<=1∨|Am u i-a i.2|<=1:=rlt (u:=u) (x:=i.1) (y:=i.2) (z:=z) (RPS H (e (Fm.1 hi).1)) (Fm.1 hi).2
 let d (m:Nat)(h:#L<=2*m):n^2<=T^3*m:=calc _<=2*T^2*(2*m):=Z.t (Nm _ h)
  _=4*(T^2*m):=by ring
  _<=T*(T^2*m):=Nl _ o
  _=_:=by ring
 rcases Et _ _ k with h|h
 ·exact⟨_,(Ff ..).t (Ff ..),d _ h,a,Or.inl λ_ hi=>(Fm.1 hi).2⟩
 exact⟨_,(Ff ..).t (Ff ..),d _ h,a,Or.inr λ_ hi=>(Fm.1 hi).2⟩
lemma Qs(l:SI u (P:Set Complex))(F:#P=n)(g:0<n) (e:J⊆P.offDiag)(d:n^2<=T*#J)(k:4<=T):∃U⊆J,n^2<=T^3*#U∧∃a b:Complex->Real,∀i∈U,|a i.1+b i.2-Am u i|<=1:=by
 obtain⟨U,l,m,a,h|h⟩:=anc l F g e d k
 ·exact⟨U,l,m,a,λ_=>0,λ_ hi=>by rw[add_zero,abs_sub_comm];exact h _ hi⟩
 exact⟨U,l,m,λ_=>0,a,λ_ hi=>by rw[zero_add,abs_sub_comm];exact h _ hi⟩
lemma HV(h:PU.uG P n T K){φ:Real->Real}(H:0<s)(g:J⊆P.offDiag) (d:n^2<=T*#J)(e:∀i∈J,|a i.1+b i.2-φ (s0 i)|<=s):∃S⊆J,n^2<=K*#S∧∀i∈S,∀j∈S,|a i.1-a j.1|<=2*s∧|b i.2-b j.2|<=2*s:=by
 simpa only[←CA,←CM,Cr,Re] using h (λx=>a x) (λx=>b x) (λt=>φ t) s H J g d (by
   simp only[←CA,←CM,Cr,Re]
   exact e)
lemma zR u x y:Am u (x,y)=Am u (y,x):=by simp only[Am,radius,norm_sub_rev (u x) (u y)]
lemma jw(U:SI u (P:Set Complex))(d:(x,z)∈P.offDiag) (g:(y,z)∈P.offDiag)(h:Am u (y,z)+1<Am u (x,z)):|Am u (x,y)-Am u (x,z)|<=1:=by
 have p:=RPS U d
 have k:¬radius u (x,z)<=2*radius u (y,z):=λe=>not_le_of_gt (show 1<Am u (x,z)-Am u (y,z) by linarith) (uw p (RPS U g) e)
 rw[abs_sub_comm]
 apply c5 p
 ·simp only[radius] at*
  linarith[norm_sub_le_norm_sub_add_norm_sub (u x) (u y) (u z)]
 simp only[radius] at*
 linarith[norm_sub_le_norm_sub_add_norm_sub (u x) (u z) (u y),norm_sub_rev (u y) (u z)]
lemma B4(F:F1 f P)(g:(x,z)∈P.offDiag)(k:(y,z)∈P.offDiag) (C:|t5 f (s0 (x,z))-c|<=10)(d:|t5 f (s0 (y,z))-c|<=10) (h:Am (f0 f) (y,z)+21<Am (f0 f) (x,z)):|Am (f0 f) (x,z)+(c-Am (f0 f) (y,z))-t5 f (s0 (x,y))|<=12:=by
 rw[←sum F g] at C
 rw[←sum F k] at d
 let m:Am (s4 f) (x,z)+1<Am (s4 f) (y,z):=by
  grind
 let U:(x,y)∈P.offDiag:=Fo.2 ⟨(Fo.1 g).1,(Fo.1 k).1,λe=>by grind⟩
 rw[←sum F U,zR (s4 f)]
 let o:=jw (u:=f0 f) F.fst g k (by linarith)
 apply abs_le.2
 constructor<;>linarith[abs_le.1 o,abs_le.1 (jw (u:=s4 f) F.snd k g m),abs_le.1 d]
def Xs f s t i:=|Am (f0 f) i-s|<=36∧|Am (s4 f) i-t|<=36
def Qe(T K:Nat):=(T^6+K)*T^2
lemma Ui(h:PU.uG P n (T^6) K)(hp:#P=n)(p:0<n)(hf:F1 f P)
  (S:4<=T)(k:J⊆P.offDiag)(r:n^2<=T*#J)
  (hc:∀i∈J,|t5 f (s0 i)-c|<=10)
  (o:∀i∈J,|Am (f0 f) i-a i.1|<=1):∃U⊆J,n^2<=Qe T K*#U∧∃s t,∀i∈U,Xs f s t i:=by
 obtain⟨I,L,D,O⟩:=Gw hp (by omega) (OA k) r
 obtain⟨z,_,q⟩:=pk hp p (L.t (OA k)) D
 let X:=eR I P z
 have m (x)(e:x∈X):(x,z)∈I:=(Fm.1 e).2
 obtain⟨U,l,E,t,G⟩:=(let u:=T^2;let w:PU.uG P n (u^3) K:=(by rwa[←pow_mul]);let A:∀x∈X,(x,z)∈P.offDiag:=(λ_ e=>k (L (m _ e)));let B:∀x∈X,|t5 f (s0 (x,z))-c|<=10:=(λ_ e=>hc _ (L (m _ e)));let C:=q;show ∃U⊆X,n<=(u^3+K)*#U/\∃t,∀x∈U,|Am (f0 f) (x,z)-t|<=24 by
  let a (x:Complex):=Am (f0 f) (x,z)
  have G:X⊆P:=λ_ q=>(Fo.1 (A _ q)).1
  let I:=(X×ˢ X).filter λi=>a i.2<=a i.1
  have W:#X^2<=2*#I:=by
   rw[sq,←FC]
   exact kT (λ_ L=>Fp.2 ⟨(Fp.1 L).2,(Fp.1 L).1⟩) a
  have M (m:Nat)(k:#I<=2*m):n^2<=u^3*m:=calc
   _<=(u*#X)^2:=Np C _
   _<=u^2*(2*(2*m)):=by rw[mul_pow];exact Nm _ (W.t
    (Nm _ k))
   _=4*(u^2*m):=by ring
   _<=u*(u^2*m):=Nl _ (S.t (gw (by decide)))
   _=_:=by ring
  have Q:I⊆X×ˢ P:=(Ff ..).t (fp (Subset.refl _) G)
  have d:I⊆P×ˢ P:=Q.t (fp G (Subset.refl _))
  have V (i:P1)(_:i∈I):a i.1<=a i.2+21∨a i.2+21<a i.1:=le_or_gt ..
  rcases Et _ _ V with k|k
  ·obtain⟨y,_,r⟩:=pk hp p ((Ff ..).t d) (M _ k)
   refine⟨_,λ_ A=>(Fp.1 (Q (Fm.1 (Fm.1 A).2).1)).1,r.t (Nl _ (NR ..)),a y,?_⟩
   intro x A
   obtain⟨L,(l:a x<=a y+21)⟩:=Fm.1 (Fm.1 A).2
   have E:a y<=a x:=(Fm.1 L).2
   change |a x-a y|<=24
   rw[abs_le]
   constructor<;>linarith
  let F:=I.filter (λi=>a i.2+21<a i.1)
  have H (i)(L:i∈F):|a i.1+(c-a i.2)-t5 f (s0 i)|<=12:=by
   obtain⟨L,l⟩:=Fm.1 L
   obtain⟨D,Y⟩:=Fp.1 (Fm.1 L).1
   exact B4 hf (A _ D) (A _ Y) (B _ D) (B _ Y) l
  have O:F⊆P.offDiag:=by
   intro i L
   obtain⟨L,l⟩:=Fm.1 L
   obtain⟨D,Y⟩:=Fp.1 (d L)
   exact Fo.2 ⟨D,Y,λe=>by rw[e] at l;linarith⟩
  obtain⟨U,D,v,o⟩:=HV w (a:=a) (b:=λx=>c-a x) (φ:=t5 f)
   (by norm_num) O (M _ k) H
  obtain⟨j,Z⟩:=fC.1 (Ns (lt_of_lt_of_le (pow_pos p _) v))
  obtain⟨y,_,r⟩:=pk hp p (D.t ((Ff ..).t d)) v
  refine⟨_,λ_ A=>(Fp.1 (Q (Fm.1 (D (Fm.1 A).2)).1)).1,r.t (Nl _ (ND ..)),a j.1,?_⟩
  intro x A
  exact(o _ (Fm.1 A).2 _ Z).1.t (by norm_num))
 have hs:=yr (J:=J) (K:=T^2) (λx e=>O _ (m x (l e))) E
 rw[←pow_mul] at hs
 refine⟨_,Ff ..,hs,t,c-t,?_⟩
 intro i d
 obtain⟨d,e⟩:=Fm.1 d
 have v:=L (m _ (l e))
 have g:|Am (f0 f) i-t|<=26:=by
  apply abs_le.2
  constructor<;>linarith[abs_le.1 (o _ d),abs_le.1 (o _ v),abs_le.1 (G _ e)]
 refine⟨g.t (by norm_num),abs_le.2 ?_⟩
 constructor<;>linarith[abs_le.1 g,abs_le.1 (hc _ d),sum hf (k d)]
section
open PU (DH gd)
def Sqr(s R:Real):Finset DH:=let Z:=Icc ⌊-R/s⌋ ⌊R/s⌋
 Z×ˢ Z
lemma i0(S:0<s)(h:‖x‖<=t):gd s x∈Sqr s t:=by
 have H (a:Real)(d:|a|<=t):⌊a/s⌋∈Icc _ ⌊t/s⌋:=FK.2 ⟨IM (div_le_div_of_nonneg_right (abs_le.1 d).1 S.le),IM (div_le_div_of_nonneg_right (abs_le.1 d).2 S.le)⟩
 exact Fp.2 ⟨H _ ((Ca x).t h),H _ ((Ci x).t h)⟩
def sh(s:Real)(x:Complex):Complex:=x/(RE (s-36):Complex)
lemma Bu(s:Real) x y:sh s (x-y)=sh s x-sh s y:=sub_div ..
def R:Real:=RE 72
lemma Aw(U:SI u (P:Set Complex))(H:i∈P.offDiag) (h:|Am u i-s|<=36):1<=‖sh s (u i.1-u i.2)‖∧‖sh s (u i.1-u i.2)‖<=R:=by
 let e:‖sh s (u i.1-u i.2)‖=RE (Am u i-(s-36)):=by
  rw[sh,norm_div,Cr,Re,abs_of_pos (RP _),Real.exp_sub (Am u i),Am,Rp (RPS U H)]
  rfl
 rw[e,R,RO,Rx]
 constructor<;>linarith[abs_le.1 h]
def c8 s t(u:Complex->Complex) z x:=gd t (sh s (u x-u z))
lemma jH(d:0<t)(e:c8 s t u z x=c8 s t u z y):‖sh s (u x-u y)‖<=2*t:=have h:=PU.eR d e;by rwa[←Bu,sub_sub_sub_cancel_right] at h
def je t:=Sqr t (2*R)
def b5 t:=je t×ˢ je t
def XK t:=b5 t×ˢ b5 t
lemma QX(g:0<t)(U:SI u (P:Set Complex))(H:i∈P.offDiag) (Z:(i.1,z)∈P.offDiag)(h:|Am u i-s|<=36)(k:|Am u (i.1,z)-s|<=36):c8 s t u z i.1∈je t∧c8 s t u z i.2∈je t:=by
 have e:=(Aw U Z k).2
 have d:=(Aw U H h).2
 refine⟨i0 g (e.t (by have:=(RP 72);unfold R;linarith)),i0 g ?_⟩
 rw[show u i.2-u z=u i.1-u z-(u i.1-u i.2) by ring,Bu]
 exact(norm_sub_le ..).t ((add_le_add e d).t (two_mul R).ge)
end
section
def T9 f s t d z x:=(c8 s d (f0 f) z x,c8 t d (s4 f) z x)
variable{d:Real}
lemma Cls(F:#P=n)(O:0<n)(Q:2<=T)(E:F1 f P)(h:0<d) (e:J⊆P.offDiag)(S:n^2<=T*#J)(v:∀i∈J,Xs f s t i):∃z,∃V⊆J,n^2<=T^4*#(XK d)*#V∧∀i∈V,∀j∈V,T9 f s t d z i.1=T9 f s t d z j.1∧T9 f s t d z i.2=T9 f s t d z j.2:=by
 let⟨z,U,k,L,Z⟩:∃z,∃V⊆J,n^2<=T^4*#V∧∀i∈V,(i.1,z)∈J:=by
  obtain⟨I,A,k,l⟩:=Gw F Q (OA e) S
  obtain⟨z,_,g⟩:=pk F O (A.t (OA e)) k
  let X:=eR I P z
  have m (x)(d:x∈X):(x,z)∈I:=(Fm.1 d).2
  have a:=yr (J:=J) (K:=T^2) (λx d=>l _ (m x d)) g
  rw[←pow_add] at a
  exact⟨z,_,Ff ..,a,λ_ h=>A (m _ (Fm.1 h).2)⟩
 let g (i:P1):=(T9 f s t d z i.1,T9 f s t d z i.2)
 let B (i)(A:i∈U):g i∈XK d:=by
  let G:=v i (k A)
  let l:=v _ (Z _ A)
  let⟨m,o⟩:=QX (u:=f0 f) h E.fst (e (k A)) (e (Z _ A)) G.1 l.1
  let⟨p,q⟩:=QX (u:=s4 f) h E.snd (e (k A)) (e (Z _ A)) G.2 l.2
  exact Fp.2 ⟨Fp.2 ⟨m,p⟩,Fp.2 ⟨o,q⟩⟩
 let⟨i,A⟩:=fC.1 (Ns (lt_of_lt_of_le (pow_pos O _) L))
 let⟨j,_,e⟩:=PU.ua g ⟨_,B i A⟩ B
 refine⟨z,_,(Ff ..).t k,by rw[mul_assoc];exact L.t (Nm _ e),?_⟩
 grind
end
section
variable{d:Real}{w':Complex}
lemma DV{x y}(e:‖sh s x‖<=d)(g:1<=‖sh s y‖):‖x/y‖<=d:=by
 let h:x/y=sh s x/sh s y:=by
  symm
  apply div_div_div_cancel_right₀
  exact_mod_cast(RP (s-36)).ne'
 rw[h,norm_div]
 exact(div_le_self (norm_nonneg _) g).t e
lemma POS(U:SI u (P:Set Complex))(H:i∈P.offDiag) (h:|Am u i-s|<=36)(g:0<d):∃B:Ax Complex,(∀x,c8 s d u z x=c8 s d u z i.1->‖(u x-B.o)/B.a‖<=2*d)∧(∀x,c8 s d u z x=c8 s d u z i.2->‖(u x-B.o)/B.a-1‖<=2*d):=by
 let⟨p,r,m⟩:=Fo.1 H
 let k:=sub_ne_zero.2 λh=>m (U p r h.s)
 let l:1<=‖sh s _‖:=by
  rw[Bu,norm_sub_rev,←Bu]
  exact(Aw U H h).1
 refine⟨⟨u i.1,u i.2-u i.1,k⟩,λ_ e=>DV (jH g e) l,?_⟩
 intro x e
 change ‖(u x-u i.1)/(u i.2-u i.1)-1‖<=2*d
 rw[div_sub_one k,sub_sub_sub_cancel_right]
 exact DV (jH g e) l
def B5 f(p:Complex) s x:=‖f0 f x-p‖<=s∧‖s4 f x-p‖<=s
lemma psd(F:F1 f P)(H:i∈P.offDiag)(h:Xs f s t i)(o:0<d)(z:Complex):∃A:B2 Complex,(∀x,T9 f s t d z x=T9 f s t d z i.1->B5 (Rc f A) 0 (2*d) x)∧(∀x,T9 f s t d z x=T9 f s t d z i.2->B5 (Rc f A) 1 (2*d) x):=by
 let⟨B,g,k⟩:=POS (z:=z) (u:=f0 f) F.fst H h.1 o
 let⟨C,l,m⟩:=POS (z:=z) (u:=s4 f) F.snd H h.2 o
 refine⟨⟨B,C⟩,?_,λ_ e=>⟨k _ (congrArg Pf e),m _ (congrArg Ps e)⟩⟩
 intro x e
 rw[B5,sub_zero,sub_zero]
 exact⟨g _ (congrArg Pf e),l _ (congrArg Ps e)⟩
structure Pq(f:cH Complex)(P X U V:Finset Complex)(n T:Nat)(s:Real):Prop where
 f8:F1 f P
 sub:X⊆P
 ll:U⊆X
 right:V⊆X
 m0:n<=T*#U zm:n<=T*#V zero:∀x∈U,B5 f 0 s x
 o2:∀x∈V,B5 f 1 s x
end
def Kc(σ:Complex≃+*Complex):cH Complex:=⟨λx=>(σ x,σ (conj x)),λt=>σ ((t:Complex)^2)⟩
lemma f8(G:DG.Gn P) σ:F1 (Kc σ) P:=by
 constructor
 ·intro x _ y _
  change σ ((s0 (x,y):Complex)^2)=(σ x-σ y)*(σ (conj x)-σ (conj y))
  rw[OF.qM,map_mul,map_sub,map_sub]
 ·exact σ.j.injOn
 ·exact(σ.j.comp (starRingEnd Complex).injective).injOn
 intro x g y k z l h Z d e
 apply SK.nk G g k l h Z d
 apply σ.j
 simp only[Kc,det,PF,PS,sub_eq_zero] at e
 grind
end NY.AK
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.PJ
open NY.RD (Pt Q det lK Sg)
open NY.Ph NY.Sw NY.Sw.oo NY.SH
open NY.PU (gd sH)
section
variable{P X Y U V A A':Finset Complex}{n C B T K L H M N Z W:Nat}{D:Finset Real} {i j:P1}{I J:Finset P1}{x y z w a b c e:Complex}{r s t:Real}{g l:Complex->Complex} {f:cH Complex}
def Amb(X Y:Finset Complex)(g l:Complex->Complex) r:=∀x∈X,∀y∈Y,∀z∈X,∀w∈Y,s0 (x,y)=s0 (z,w)-> ‖g x+l y-(g z+l w)‖<=r∨‖g x+l y+(g z+l w)‖<=r
lemma o8(q:P1->Complex)(h:∀i∈J,∀j∈J,s0 i=s0 j-> ‖q i-q j‖<=r∨‖q i+q j‖<=r):∃B⊆J,#J<=2*#B∧∃φ:Real->Complex,∀i∈B,‖q i-φ (s0 i)‖<=r:=by
 let u (d:Real):∃t,∀i∈J,s0 i=d->‖q i-t‖<=r∨‖q i+t‖<=r:=by
  by_cases D:∃j∈J,s0 j=d
  ·let⟨j,v,o⟩:=D
   exact⟨q j,λi hi k=>h i hi j v (k.t o.s)⟩
  exact⟨0,λ_ hi k=>(D ⟨_,hi,k⟩).elim⟩
 choose φ p using u
 rcases Et _ _ (λi (hi:i∈J)=>p _ _ hi rfl) with m|m
 ·exact⟨_,Ff ..,m,φ,λ_ hi=>(Fm.1 hi).2⟩
 exact⟨_,Ff ..,m,λd=>-φ d,λ_ hi=>by rw[sub_neg_eq_add];exact(Fm.1 hi).2⟩
lemma Yt:#sH=49:=by simp[PU.sH,IC]
lemma S4(h:Gr P D n C B Z W)(u:Z<=T)(Q:T^3<=W)(q:0<r) (d:X⊆P)(k:Y⊆P)(m:n<=T*#X)(o:n<=T*#Y) (hg:Amb X Y g l r):∃U⊆X,n<=T^90*#U∧∀x∈U,∀y∈U,‖g x-g y‖<=2*r:=by
 obtain⟨V,v,S,K⟩:∃V⊆X×ˢ Y,n^2<=T^90*#V∧∀i∈V,∀j∈V,‖g i.1-g j.1‖<=2*r∧‖l i.2-l j.2‖<=2*r:=by
  let c:=u;let e:=q;let f:=d;let s:=k;let t:=m;let w:=o
  let q (i:P1):=g i.1+l i.2
  obtain⟨J,G,S,φ,u⟩:=PJ.o8 (J:=X×ˢ Y) q (λ_ hi _ k=>hg _ (Fp.1 hi).1 _ (Fp.1 hi).2 _ (Fp.1 k).1 _ (Fp.1 k).2)
  rw[FC] at S
  let o (i:P1):=gd r (g i.1)+gd r (l i.2)-gd r (φ (s0 i))
  have A:sH.Nonempty:=fC.1 (by rw[Yt];decide)
  obtain⟨j,_,k⟩:=PU.ua o A (λi hi=>PU.o5 e (u i hi))
  let L:=J.filter λi=>o i=j
  have E:n^2<=T^3*#L:=calc _<=(T*#X)*(T*#Y):=by rw[sq];exact NM t w
   _=T^2*(#X*#Y):=by ring
   _<=T^2*(2*(#sH*#L)):=Nm _ (S.t (Nm _ k))
   _=T^2*(2*#sH)*#L:=by ring
   _<=_:=by
    rw[pow_succ T 2]
    exact Nl _ (Nm _ (by rw[Yt];have:=h.rg;omega))
  have v:L⊆X×ˢ Y:=(Ff ..).t G
  obtain⟨V,O,m,_,_,K⟩:=h.F8 (a:=gd r∘g) (b:=gd r∘l) (φ:=λd=>j+gd r (φ d)) (c.t (gw (by decide))) Q (v.t (fp f s)) E (λ_ hi=>sub_eq_iff_eq_add.1 (Fm.1 hi).2)
  refine⟨V,O.t v,by rw[←pow_mul] at m;exact m,?_⟩
  exact λ_ hi _ k=>⟨PU.eR e ((K _ hi).1.t (K _ k).1.s),PU.eR e ((K _ hi).2.t (K _ k).2.s)⟩
 obtain⟨y,_,F⟩:=pk h.card h.pos (v.t (fp d k)) S
 exact⟨_,λ_ hi=>(Fp.1 (v (Fm.1 hi).2)).1,F,λ_ hi _ p=>(K _ (Fm.1 hi).2 _ (Fm.1 p).2).1⟩
def UC(f:cH Complex) r x y:=‖du f x y‖<=r∧‖dv f x y‖<=r
def S0 f(X:Finset Complex) r:=∀x∈X,∀y∈X,UC f r x y
def STR f(X:Finset Complex)(a:Complex) r:=∀x∈X,∀y∈X,‖dv f x y-a*du f x y‖<=r
def B1(a:Complex):=1/4<=‖a‖∧‖a‖<=4
lemma S0.mono(h:S0 f X r)(S:r<=s):S0 f X s:=λ_ d _ k=>⟨(h _ d _ k).1.t S,(h _ d _ k).2.t S⟩
lemma roots{p q}(m:0<=r)(d:p*q<=(p+q)*r):p<=2*r∨q<=2*r:=by
 by_contra! h
 let hp:=mul_lt_mul_of_pos_left h.1 (by linarith:0<q)
 let k:=mul_lt_mul_of_pos_left h.2 (by linarith:0<p)
 linarith
lemma UE(m:0<=r)(k:B1 a)(u:‖z-a*x‖<=r) (d:‖w-a*y‖<=r)(h:x*z=y*w):‖x-y‖<=2*(4*r)∨‖x+y‖<=2*(4*r):=by
 let o:‖a‖*(‖x-y‖*‖x+y‖)<=(‖x-y‖+‖x+y‖)*r:=calc
  _=‖y*(w-a*y)-x*(z-a*x)‖:=by
   rw[show y*(w-a*y)-x*(z-a*x)=a*((x-y)*(x+y)) by linear_combination-h,norm_mul,norm_mul]
  _<=‖y*(w-a*y)‖+‖x*(z-a*x)‖:=norm_sub_le ..
  _<=(‖x‖+‖y‖)*r:=by
   rw[norm_mul,norm_mul,add_comm,add_mul]
   exact add_le_add (mul_le_mul_of_nonneg_left u (norm_nonneg _)) (mul_le_mul_of_nonneg_left d (norm_nonneg _))
  _<=_:=mul_le_mul_of_nonneg_right (by
   have h:=norm_add_le (x-y) (x+y)
   have d:=norm_sub_le (x+y) (x-y)
   rw[show x-y+(x+y)=2*x by ring,norm_mul,Co] at h
   rw[show x+y-(x-y)=2*y by ring,norm_mul,Co] at d
   linarith) m
 apply roots (by bound)
 linarith[mul_le_mul_of_nonneg_right k.1 (mul_nonneg (norm_nonneg (x-y)) (norm_nonneg (x+y)))]
lemma e6(F:F1 f P)(d:x∈P)(k:y∈P)(m:z∈P)(W:w∈P) (h:s0 (x,y)=s0 (z,w)):du f x y*dv f x y=du f z w*dv f z w:=(F.Sq d k).s.t ((congrArg f.L4 h).t (F.Sq m W))
structure JM(a:Complex):Prop where
 L6:1/2<=‖a‖
 h0:‖a‖<=2
lemma JM.pos(h:JM a):0<‖a‖:=lt_of_lt_of_le (by simp) h.L6
lemma JM.ne(h:JM a):a≠0:=norm_pos_iff.1 h.pos
lemma JM.mul(h:JM a)(d:JM b):B1 (a*b):=by
 rw[B1,norm_mul]
 constructor
 ·exact(by norm_num:(1:Real)/4<=1/2*(1/2)).t (mul_le_mul h.L6 d.L6 (by simp) h.pos.le)
 exact(mul_le_mul h.h0 d.h0 (norm_nonneg _) (by simp)).t (by norm_num)
lemma JM.div(d:JM a)(h:JM b):B1 (a/b):=by
 rw[div_eq_mul_inv]
 apply d.mul
 constructor<;>rw[norm_inv]
 ·rw[←one_div ‖b‖,le_div_iff₀ h.pos]
  linarith[h.h0]
 rw[inv_le_iff_one_le_mul₀ h.pos]
 linarith[h.L6]
def TF(a:Complex):=‖a-1‖<=1/50
lemma TF.m5(h:TF a):JM a:=by
 let d:=abs_norm_sub_norm_le a 1
 rw[norm_one] at d
 constructor<;>linarith[abs_le.1 (d.t h)]
lemma JM.Ty(h:JM b)(d:‖a-b‖<=1/100):TF (a/b):=by
 rw[TF,div_sub_one h.ne,norm_div,div_le_iff₀ h.pos]
 linarith[h.L6]
structure roo(c d x:Complex)(r:Real):Prop where
 eR:TF x
 Gf:‖c*(x-1)^2+d*x‖<=‖x-1‖*(3*r)
lemma root(k:JM y)(o:‖x-y‖<=1/100) (q:‖x*z-c‖<=r)(h:‖y*w-c‖<=r)(m:e=(x-y)*(z-w)):roo c e (x/y) r:=by
 have d:=k.Ty o
 refine⟨d,?_⟩
 have p:=k.ne
 rw[m,show c*(x/y-1)^2+(x-y)*(z-w)*(x/y)=(x/y-1)*((x*z-c)-(x/y)*(y*w-c)) by field_simp;ring,norm_mul]
 apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
 apply(norm_sub_le ..).t
 rw[norm_mul]
 linarith[mul_le_mul d.m5.h0 h (norm_nonneg _) (by norm_num:(0:Real)<=2)]
lemma TF.KB(h:TF x) y:‖x-1‖<=2*‖x-y‖+‖x*y-1‖:=by
 let k:1<=‖x+1‖:=by
  let d:=norm_sub_le (x+1) (x-1)
  rw[show x+1-(x-1)=2 by ring,Co] at d
  unfold TF at h
  linarith
 calc _<=‖x-1‖*‖x+1‖:=le_mul_of_one_le_right (norm_nonneg _) k
  _=‖x*(x-y)+(x*y-1)‖:=by rw[←norm_mul,show(x-1)*(x+1)=x*(x-y)+(x*y-1) by ring]
  _<=_:=norm_add_le ..
  _<=_:=by
   rw[norm_mul]
   exact add_le_add (mul_le_mul_of_nonneg_right h.m5.h0 (norm_nonneg _)) le_rfl
section
open Complex (exp log)
lemma TF.gA(h:TF x):‖log x‖<=1/20:=by
 unfold TF at h
 let d:=Ch (h.t (by norm_num:(1:Real)/50<=1/2))
 rw[add_sub_cancel] at d
 linarith
lemma Exp(h:‖x‖<=1/2):‖x‖<=2*‖exp x-1‖:=by
 let k:=Complex.norm_exp_sub_one_sub_id_le (h.t (by norm_num:(1:Real)/2<=1))
 let d:=norm_sub_le (exp x-1) (exp x-1-x)
 rw[sub_sub_cancel] at d
 nlinarith[norm_nonneg x]
lemma xW(k:0<=r)(C:B1 c)(p:roo c e (exp x) r)(m:roo c e (exp y) r) (hu:‖x‖<=1/10)(hv:‖y‖<=1/10):‖x-y‖<=800*r∨‖x+y‖<=800*r:=by
 rcases(let a:=exp x;let b:=exp y;let f:=k;let g:=p;show ‖a-b‖<=2*(96*r)∨‖a*b-1‖<=2*(96*r) by
  have o:=g.eR.KB b
  have k:=m.eR.KB a
  rw[norm_sub_rev b a,mul_comm b a] at k
  have q:‖c‖*(‖a-b‖*‖a*b-1‖)<=2*((‖a-1‖+‖b-1‖)*(3*r)):=calc
   _=‖b*(c*(a-1)^2+e*a)-a*(c*(b-1)^2+e*b)‖:=by
    rw[show b*(c*(a-1)^2+e*a)-a*(c*(b-1)^2+e*b)=c*((a-b)*(a*b-1)) by ring,norm_mul,norm_mul]
   _<=_:=norm_sub_le ..
   _<=_:=by
    rw[norm_mul,norm_mul,add_mul,mul_add 2]
    exact add_le_add (mul_le_mul m.eR.m5.h0 g.Gf (norm_nonneg _) (by norm_num)) (mul_le_mul g.eR.m5.h0 m.Gf (norm_nonneg _) (by norm_num))
  apply roots (by positivity)
  have p:=add_le_add o k
  linarith[mul_le_mul_of_nonneg_right C.1 (mul_nonneg (norm_nonneg (a-b)) (norm_nonneg (a*b-1))),mul_le_mul_of_nonneg_right p f,mul_nonneg (norm_nonneg (a*b-1)) f]) with o|o
 ·have h:=Exp (x:=x-y) (by linarith[norm_sub_le x y])
  have d:=m.eR.m5
  rw[CE,div_sub_one d.ne,norm_div] at h
  left
  have q:‖exp x-exp y‖/‖exp y‖<=2*(2*(96*r)):=by
   rw[div_le_iff₀ d.pos]
   linarith[mul_le_mul_of_nonneg_left d.L6 k]
  linarith
 right
 have h:=Exp (x:=x+y) (by linarith[norm_add_le x y])
 rw[CD] at h
 linarith
abbrev kk(k:TF (a/c))(m:TF (b/c))(h:JM b)(u:JM c):=show ‖a-b‖<=4*_ by
 let o:‖log (a/c)-log (b/c)‖<=1:=by
  linarith[k.gA,m.gA,norm_sub_le (log (a/c)) (log (b/c))]
 let d:=cX o
 rw[CE,Ce k.m5.ne,Ce m.m5.ne,div_div_div_cancel_right₀ u.ne,div_sub_one h.ne,norm_div,div_le_iff₀ h.pos] at d
 exact d.t ((mul_le_mul_of_nonneg_left h.h0 (by simp)).t (le_of_eq (by ring)))
lemma jk(h:TF (a/c))(d:TF (b/c))(C:JM c):exp (log (a/c)-log (b/c))=a/b:=by rw[CE,Ce h.m5.ne,Ce d.m5.ne,div_div_div_cancel_right₀ C.ne]
end
structure Ap(f:cH Complex)(X Y:Finset Complex):Prop where
 ll:S0 f X (1/100)
 right:S0 f Y (1/100)
 c3:∀x∈X,∀y∈Y,JM (du f x y)∧JM (dv f x y)
lemma JM.symm(h:JM (g x-g y)):JM (g y-g x):=by
 constructor<;>rw[norm_sub_rev]
 ·exact h.L6
 exact h.h0
lemma Ap.f1(h:Ap f X Y):Ap f Y X:=by
 refine⟨h.right,h.ll,?_⟩
 intro x d y k
 exact⟨JM.symm (g:=f0 f) (h.c3 y k x d).1,JM.symm (g:=s4 f) (h.c3 y k x d).2⟩
lemma Ap.sub(h:Ap f X Y)(m:U⊆X)(o:V⊆Y):Ap f U V:=⟨λ_ d _ k=>h.ll _ (m d) _ (m k),λ_ d _ k=>h.right _ (o d) _ (o k),λ_ d _ k=>h.c3 _ (m d) _ (o k)⟩
lemma Ap.ne(h:Ap f X Y)(k:x∈X)(m:y∈Y):x≠y:=λd=>(h.c3 _ k _ m).1.ne (sub_eq_zero.2 (congrArg (f0 f) d))
lemma TE(d:‖x-z‖<=1/1000)(k:‖y-z‖<=1/1000):‖x-y‖<=1/100:=by
 let h:=norm_sub_le (x-z) (y-z)
 rw[sub_sub_sub_cancel_right] at h
 linarith
lemma Jc(d:‖x-0‖<=1/1000)(k:‖y-1‖<=1/1000):JM (x-y):=by
 let h:TF (y-x):=by
  unfold TF
  rw[show y-x-1=(y-1)-(x-0) by ring]
  linarith[norm_sub_le (y-1) (x-0)]
 constructor<;>rw[norm_sub_rev]
 ·exact h.m5.L6
 exact h.m5.h0
structure Qz(f:cH Complex)(P A A':Finset Complex)(n T:Nat):Prop where
 f8:F1 f P
 op:Ap f A A'
 sub:A⊆P
 Yu:A'⊆P
 main:n<=T*#A o1:n<=T*#A'
lemma Qz.f1(h:Qz f P A A' n T):Qz f P A' A n T:=⟨h.f8,h.op.f1,h.Yu,h.sub,h.o1,h.main⟩
lemma Qz.r5(h:Qz f P A A' n T)(k:T<=K):Qz f P A A' n K:=⟨h.f8,h.op,h.sub,h.Yu,h.main.t (Nl _ k),h.o1.t (Nl _ k)⟩
lemma Qx(h:AK.Pq f P X A A' n T (1/1000)):Qz f P A A' n T:=by
 refine⟨h.f8,⟨?_,?_,?_⟩,h.ll.t h.sub,h.right.t h.sub,h.m0,h.zm⟩
 ·intro _ d _ k
  exact⟨TE (h.zero _ d).1 (h.zero _ k).1,TE (h.zero _ d).2 (h.zero _ k).2⟩
 ·intro _ d _ k
  exact⟨TE (h.o2 _ d).1 (h.o2 _ k).1,TE (h.o2 _ d).2 (h.o2 _ k).2⟩
 intro x d y k
 exact⟨Jc (h.zero _ d).1 (h.o2 _ k).1,Jc (h.zero _ d).2 (h.o2 _ k).2⟩
lemma Ap.rh(o:Ap f X Y)(d:x∈X)(h:y∈X)(k:z∈Y):TF (du f x z/du f y z):=(o.c3 _ h _ k).1.Ty (by
  rw[show du f x z-du f y z=du f x y from sub_sub_sub_cancel_right ..]
  exact(o.ll _ d _ h).1)
abbrev Ap.d2(o:Ap f X Y)(d:x∈X)(k:y∈Y)(m:z∈Y) (h:UC f t y z):=show ‖_-du f x y*dv f x y‖<=4*t by
 rw[show du f x z*dv f x z-du f x y*dv f x y=du f x z*dv f y z+du f y z*dv f x y by unfold du dv;ring]
 refine(norm_add_le ..).t ?_
 rw[norm_mul,norm_mul]
 let T:=(o.c3 _ d _ m).1.h0
 exact(add_le_add (mul_le_mul T h.2 (norm_nonneg _) (by simp)) (mul_le_mul h.1 (o.c3 _ d _ k).2.h0 (norm_nonneg _) ((norm_nonneg _).t h.1))).t (le_of_eq (by ring))
lemma rdv(d:JM x)(W:JM w)(C:‖x*z-c‖<=r)(h:‖y*w-c‖<=r) (u:‖x-y‖<=6400*r):‖z-w‖<=30000*r:=by
 let k:‖x‖*‖z-w‖<=(r+r)+6400*r*2:=calc _=‖((x*z-c)-(y*w-c))-(x-y)*w‖:=by rw[←norm_mul];congr 1;ring
  _<=_:=norm_sub_le ..
  _<=_:=by
   rw[norm_mul]
   exact add_le_add ((norm_sub_le ..).t (add_le_add C h)) (mul_le_mul u W.h0 (norm_nonneg _) ((norm_nonneg _).t u))
 linarith[mul_le_mul_of_nonneg_right d.L6 (norm_nonneg (z-w)),norm_nonneg (x-y)]
def PA f X n T r:=∃U⊆X,n<=T*#U∧S0 f U r
def SV f A A' n T r:=PA f A n T r∨PA f A' n T r
lemma PA.i6(h:PA f X n T r)(d:T<=K)(k:r<=t):PA f X n K t:=by
 let⟨U,u,c,s⟩:=h
 exact⟨U,u,c.t (Nl _ d),s.mono k⟩
lemma SV.i6(h:SV f A A' n T r)(d:T<=K)(k:r<=t):SV f A A' n K t:=h.imp (λu=>PA.i6 u d k) (λu=>PA.i6 u d k)
lemma Snd(h:Gr P D n C B Z W)(hf:Qz f P A A' n T)
  (q:Z<=T)(hw:lQ T<=W)(d:X⊆A)(k:n<=T*#X)
  (o:0<r)(hc:PA f A' n T r):PA f X n (lQ T) (1000000*r):=by
 obtain⟨U,Y,m,p⟩:=hc
 let a:=U;let b:=q;let c:=d.t hf.sub;let e:=Y.t hf.Yu;let i:=k;let j:=m;let l:=hf.op.sub d Y;let s:=o;let t:=p;obtain⟨z,d⟩:=DN h.pos j
 have hp:=h.T4.t b
 let g (x:Complex):=du f x z*dv f x z
 have hg:Amb X a g (λ_=>0) (8*r):=by
  intro x o y k u p v m hh
  left
  rw[add_zero,add_zero]
  have q:=l.d2 o k d (t _ k _ d)
  have h₆:=l.d2 p m d (t _ m _ d)
  rw[e6 hf.f8 (c o) (e k) (c p) (e m) hh] at q
  have Y:=(norm_sub_le ..).t (add_le_add q h₆)
  rw[sub_sub_sub_cancel_right] at Y
  exact Y.t (by linarith)
 obtain⟨U,O,Y,hg'⟩:=S4 h b ((p4 (by omega) (by decide:3<=8100)).t hw)
  (by positivity) c e i j hg
 obtain⟨w,G⟩:=DN h.pos Y
 have hc:B1 (g w):=(l.c3 _ (O G) _ d).1.mul (l.c3 _ (O G) _ d).2
 let E:=U;let F:=g w;let H:=2*(8*r);let I:=b.t (gw (by decide:0<90));let J:(T^90)^3<=W:=(by rw[←pow_mul];exact(p4 (by omega) (by decide:90*3<=8100)).t hw);let K:=O.t c;let L:=Y;let M:0<H:=(by positivity:0<2*(8*r));let N:=l.sub O (Subset.refl _);let Q:=d;let R:∀x∈E,‖du f x z*dv f x z-F‖<=H:=λx ha=>hg' _ ha _ G;obtain⟨V,hV,hv,hc'⟩:∃U⊆E,n<=(T^90)^90*#U∧S0 f U (30000*H):=by
  obtain⟨o,d⟩:=DN h.pos L
  let g (x:Complex):=mG (du f x z/du f o z)
  have he {x y:Complex}(ha:x∈E)(S:y∈E):roo F (f.L4 (s0 (x,y))) (cx (g x-g y)) H:=by
   rw[show cx (g x-g y)=du f x z/du f y z from
    jk (N.rh ha d Q) (N.rh S d Q) (N.c3 _ d _ Q).1]
   apply root (N.c3 _ S _ Q).1 _ (R _ ha) (R _ S)
   ·rw[hf.f8.Sq (K ha) (K S)]
    unfold du dv
    rw[sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
   change ‖f0 f x-f0 f z-(f0 f y-f0 f z)‖<=_
   rw[sub_sub_sub_cancel_right];exact(N.ll _ ha _ S).1
  have hs {x y:Complex}(ha:x∈E)(S:y∈E):‖g x-g y‖<=1/10:=by
   refine(norm_sub_le ..).t ?_
   exact(add_le_add (N.rh ha d Q).gA (N.rh S d Q).gA).t (by norm_num)
  have hg:Amb E E g (λy=>-g y) (800*H):=by
   intro x m y p v u w G hh
   have hh':=he m p
   rw[hh] at hh'
   simp only[←sub_eq_add_neg]
   exact xW M.le hc hh' (he u G) (hs m p) (hs u G)
  obtain⟨U,Y,hc',hg'⟩:=S4 h I J (by positivity) K K L L hg
  refine⟨U,Y,hc',?_⟩
  intro x m y p
  have hx':=Y m
  have q:=Y p
  have hl:‖du f x z-du f y z‖<=6400*H:=(kk (N.rh hx' d Q) (N.rh q d Q) (N.c3 _ q _ Q).1
    (N.c3 _ d _ Q).1).t
    ((mul_le_mul_of_nonneg_left (hg' _ m _ p) (by norm_num:(0:Real)<=4)).t (le_of_eq (by ring)))
  have hv:=rdv (N.c3 _ hx' _ Q).1 (N.c3 _ q _ Q).2 (R _ hx') (R _ q) hl
  rw[show du f x z-du f y z=du f x y from sub_sub_sub_cancel_right ..] at hl
  rw[show dv f x z-dv f y z=dv f x y from sub_sub_sub_cancel_right ..] at hv
  exact⟨by linarith,hv⟩
 rw[←pow_mul] at hv
 rw[show 90*90=8100 from rfl,←lQ] at hv
 exact⟨V,hV.t O,hv,hc'.mono (by linarith)⟩
lemma fan(h:Gr P D n C B Z W)(F:Qz f P A A' n T) (k:Z<=T)(w:lq T<=W)(p:X⊆A)(m:n<=T*#X) (o:0<r)(c:SV f A A' n T r):PA f X n (lq T) (10^12*r):=by
 have d:lQ T<=W:=UP.t w
 rcases c with c|c
 ·have q:=Snd h (F.r5 UP) (k.t UP) w p (m.t (Nl _ UP)) (by bound) (Snd h F.f1 k d (Subset.refl _) F.o1 o c)
  exact q.i6 le_rfl (by linarith)
 exact(Snd h F k d p m o c).i6 UP (by linarith)
lemma Gy(h:Gr P D n C B Z W)(F:Qz f P A A' n T) (o:Z<=T)(w:lq T<=W)(p:X⊆A∨X⊆A')(k:n<=T*#X) (m:0<r)(c:SV f A A' n T r):PA f X n (lq T) (10^12*r):=p.elim (λd=>fan h F o w d k m c) (λd=>fan h F.f1 o w d k m (Or.symm c))
def Fit f(X Y:Finset Complex)(a:Complex) r:=∀x∈X,∀y∈Y,‖dv f x y-a*du f x y‖<=r
lemma QV(v:r<=1/2)(p:JM z)(U:‖z-a*x‖<=r) (k:‖w-a*y‖<=r)(h:x*z=y*w):‖(z+a*x)-(w+a*y)‖<=4*r^2∨‖(z+a*x)+(w+a*y)‖<=4*r^2:=by
 let q:‖(z+a*x)-(w+a*y)‖*‖(z+a*x)+(w+a*y)‖<=2*r^2:=by
  rw[←norm_mul,show(z+a*x-(w+a*y))*(z+a*x+(w+a*y))=(z-a*x)^2-(w-a*y)^2 by
   linear_combination 4*a*h]
  refine(norm_sub_le ..).t ?_
  rw[norm_pow,norm_pow,two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) U _) (pow_le_pow_left₀ (norm_nonneg _) k _)
 let u:1/2<=‖z+a*x‖:=by
  let o:=norm_add_le (z-a*x) (z+a*x)
  rw[show z-a*x+(z+a*x)=2*z by ring,norm_mul,Co] at o
  linarith[p.L6]
 let o:1<=‖(z+a*x)-(w+a*y)‖+‖(z+a*x)+(w+a*y)‖:=by
  let V:=norm_add_le ((z+a*x)-(w+a*y)) ((z+a*x)+(w+a*y))
  rw[show z+a*x-(w+a*y)+(z+a*x+(w+a*y))=2*(z+a*x) by ring,norm_mul,Co] at V
  linarith
 by_contra! m
 rcases le_total ‖(z+a*x)-(w+a*y)‖ ‖(z+a*x)+(w+a*y)‖ with d|d
 ·linarith[mul_lt_mul_of_pos_left m.1 (by linarith:0<‖(z+a*x)+(w+a*y)‖),mul_le_mul_of_nonneg_right (by linarith:1/2<=‖(z+a*x)+(w+a*y)‖) (sq_nonneg r)]
 linarith[mul_lt_mul_of_pos_left m.2 (by linarith:0<‖(z+a*x)-(w+a*y)‖),mul_le_mul_of_nonneg_right (by linarith:1/2<=‖(z+a*x)-(w+a*y)‖) (sq_nonneg r)]
lemma D6(h:Gr P D n C B Z W)(Q:F1 f P)(S:Z<=T)(hw:lQ T<=W)
  (q:X⊆P)(O:Y⊆P)(hd:n<=T*#X)(he:n<=T*#Y)
  (ho:Ap f X Y)(hr:0<r)(ha:B1 a)(ht:Fit f X Y a r):PA f X n (lQ T) (520*r^2):=by
 have hp:=h.T4.t S
 rcases le_or_gt r (1/2) with p|p
 ·let g (x:Complex):=s4 f x+a*f0 f x
  have heq (x y:Complex):g x+-g y=dv f x y+a*du f x y:=by unfold g du dv;ring
  have t:Amb X Y g (λy=>-g y) (4*r^2):=by
   intro x d y k z m w o J
   rw[heq,heq]
   exact QV p (ho.c3 x d y k).2 (ht _ d _ k) (ht _ m _ o)
    (e6 Q (q d) (O k) (q m) (O o) J)
  obtain⟨U,K,L,v⟩:=S4 h S ((p4 (by omega) (by decide:3<=8100)).t hw)
   (by positivity) q O hd he t
  have G:STR f U (-a) (2*(4*r^2)):=by
   intro x A y E
   rw[neg_mul,sub_neg_eq_add,←heq,←sub_eq_add_neg]
   exact v _ A _ E
  let b:=U;let c:=2*(4*r^2);let e:(T^90)^3<=W:=(by rw[←pow_mul];exact(p4 (by omega) (by decide:90*3<=8100)).t hw);let i:=K.t q;let j:=L;let l:0<c:=(by positivity);let u:B1 (-a):=(by rwa[B1,norm_neg]);let s:=G;obtain⟨V,F,H,I⟩:∃U⊆b,n<=(T^90)^90*#U∧S0 f U (65*c):=by
   have t:Amb b b (f0 f) (λy=>-f0 f y) (2*(4*c)):=by
    intro x d y k z m w o G
    simp only[←sub_eq_add_neg]
    exact UE l.le u (s _ d _ k) (s _ m _ o)
     (e6 Q (i d) (i k) (i m) (i o) G)
   obtain⟨U,L,I,t⟩:=S4 h (S.t (gw (by decide:0<90))) e (by positivity) i i j j t
   refine⟨U,L,I,?_⟩
   intro x d y k
   have O:‖du f x y‖<=2*(2*(4*c)):=t _ d _ k
   refine⟨by linarith,?_⟩
   calc
    _=‖dv f x y-(-a)*du f x y+(-a)*du f x y‖:=by rw[sub_add_cancel]
    _<=_:=norm_add_le ..
    _<=c+4*(2*(2*(4*c))):=by
     rw[norm_mul]
     exact add_le_add (s _ (L d) _ (L k)) (mul_le_mul u.2 O (norm_nonneg _) (by norm_num))
    _=_:=by ring
  rw[←pow_mul,show 90*90=8100 from rfl,←lQ] at H
  exact⟨V,F.t K,H,I.mono (by linarith)⟩
 exact⟨X,Subset.refl _,hd.t (Nl _ UP),ho.ll.mono (by nlinarith)⟩
lemma Ap.Slp(h:Ap f X Y)(d:x∈X)(k:y∈Y):B1 (iH f x y):=(h.f1.c3 y k x d).2.div (h.f1.c3 y k x d).1
lemma jT(c:B1 a)(h:UC f r x y):‖dv f x y-a*du f x y‖<=5*r:=by
 apply(norm_sub_le ..).t
 rw[norm_mul]
 exact(add_le_add h.2 (mul_le_mul c.2 h.1 (norm_nonneg _) (by simp))).t (le_of_eq (by ring))
lemma Ap.jG(h:Ap f X Y)(d:x∈X)(k:y∈Y) (u:S0 f X r)(v:S0 f Y r):Fit f X Y (iH f x y) (10*r):=by
 intro b o c C
 let a:=iH f x y
 have p:a*du f y x=dv f y x:=div_mul_cancel₀ _ (h.f1.c3 _ k _ d).1.ne
 have q:dv f b c-a*du f b c=(dv f b x-a*du f b x)-(dv f c y-a*du f c y):=by
  unfold du dv at*
  linear_combination p
 rw[q]
 have m:=h.Slp d k
 exact((norm_sub_le ..).t (add_le_add (jT m (u _ o _ d)) (jT m (v _ C _ k)))).t (by ring_nf;exact le_rfl)
lemma Ap.AE(h:Ap f A A')(p:x∈A)(q:y∈A') (d:∀z∈X∪Y,‖TR f x y z‖<=r):Fit f X Y (iH f x y) (4*r):=by
 intro b m c C
 have o:=(norm_sub_le ..).t (add_le_add (d b (Fu _ m)) (d c (Fr _ C)))
 have u:=(h.f1.c3 _ q _ p).1
 have k:TR f x y b-TR f x y c=du f y x*(dv f b c-iH f x y*du f b c):=by
  have d:=u.ne
  unfold SH.TR iH
  field_simp
  unfold du dv;ring
 rw[k,norm_mul] at o
 linarith[mul_le_mul_of_nonneg_right u.L6 (norm_nonneg (dv f b c-iH f x y*du f b c))]
lemma square(h:Gr P D n C B Z W)(F:Qz f P A A' n T) (v:Z<=T)(E:LD T<=W)(Q:0<r) (hc:SV f A A' n T r):SV f A A' n (LD T) (10^29*r^2):=by
 have d:lq T<=W:=u6.t E
 obtain⟨X,u,G,o⟩:=fan h F v d (Subset.refl _) F.main Q hc
 obtain⟨Y,t,S,p⟩:=fan h F.f1 v d (Subset.refl _) F.o1 Q (Or.symm hc)
 obtain⟨x,k⟩:=DN h.pos G
 obtain⟨y,m⟩:=DN h.pos S
 have O:=F.op.sub u t
 obtain⟨U,s,q,J⟩:=D6 h F.f8 (v.t u6) (UP.t E) (u.t F.sub) (t.t F.Yu) G S O (by positivity) (O.Slp k m) (O.jG k m o p)
 exact Or.inl ⟨U,s.t u,q.t (Nl _ UP),J.mono (by nlinarith[sq_nonneg r])⟩
lemma Ka{M:Finset Real}{H:Real->Prop}(m:∃t,H t) (d:∀t,H t->∃w∈M,H w∧w<=t):∃r,H r∧∀t,H t->r<=t:=by
 let⟨t,p⟩:=m
 let⟨w,W,g,_⟩:=d _ p
 let⟨q,o,h⟩:=ei _ id ⟨w,Fm.2 ⟨W,g⟩⟩
 refine⟨q,(Fm.1 o).2,?_⟩
 intro u U
 let⟨s,S,v,k⟩:=d _ U
 exact(h s (Fm.2 ⟨S,v⟩)).t k
def XP(f:cH Complex) A A' n T r:=∃x∈A,∃y∈A',∃X⊆A,∃Y⊆A',n<=T*#X∧n<=T*#Y∧∀z∈X∪Y,‖SH.TR f x y z‖<=r
lemma LEA(S:0<n)(d:XP f A A' n T s):∃r,r<=s∧XP f A A' n T r∧∀t,XP f A A' n T t->r<=t:=by
 let M:=((A×ˢ A')×ˢ (A∪A')).image (λi=>‖SH.TR f i.1.1 i.1.2 i.2‖)
 let⟨r,P,h⟩:=Ka (H:=XP f A A' n T) (M:=M) ⟨s,d⟩ (by
  intro u ⟨x,q,y,v,X,m,Y,o,p,O,F⟩
  let⟨a,d⟩:=DN S p
  let⟨z,G,k⟩:=fe (X∪Y) (λz=>‖SH.TR f x y z‖) ⟨a,Fu _ d⟩
  exact⟨_,Fi.2 ⟨((x,y),z),Fp.2 ⟨Fp.2 ⟨q,v⟩,uu m o G⟩,rfl⟩,⟨x,q,y,v,X,m,Y,o,p,O,k⟩,F z G⟩)
 exact⟨r,h s d,P,h⟩
section
def i1:Real:=1/10^102
def h3:Real:=1/10^100
lemma Ue(h:AK.Pq f P X A A' n T i1):Qz f P A A' n T:=by
 apply Qx (X:=X)
 have k:i1<=1/1000:=by unfold i1;norm_num
 exact⟨h.f8,h.sub,h.ll,h.right,h.m0,h.zm,λ_ d=>⟨(h.zero _ d).1.t k,(h.zero _ d).2.t k⟩,λ_ d=>⟨(h.o2 _ d).1.t k,(h.o2 _ d).2.t k⟩⟩
lemma ZZ{p}(h:AK.B5 f p i1 x)(d:AK.B5 f p i1 y):UC f (i1+i1) x y:=by
 let k (u:Complex->Complex)(m:‖u x-p‖<=i1)(o:‖u y-p‖<=i1):‖u x-u y‖<=i1+i1:=by
  simpa[sub_sub_sub_cancel_right] using(norm_sub_le ..).t (add_le_add m o)
 exact⟨k _ h.1 d.1,k _ h.2 d.2⟩
lemma VV(h:Ap f A A')(k:x∈A)(m:y∈A') (d:UC f (i1+i1) z x):‖SH.TR f x y z‖<=h3:=by
 obtain⟨T,t⟩:=h.f1.c3 y m x k
 unfold SH.TR
 apply(norm_sub_le ..).t
 rw[norm_mul,norm_mul]
 exact(add_le_add (mul_le_mul T.h0 d.2 (norm_nonneg _) (by simp)) (mul_le_mul t.h0 d.1 (norm_nonneg _) (by simp))).t (by unfold h3 i1;norm_num)
structure PAR(f:cH Complex)(A A':Finset Complex)(n T:Nat)(r:Real)(I:Bc):Prop where
 wH:I.pG⊆A∨I.pG⊆A'
 d1:n<=T*#I.pG center:I.m5∈I.pG
 c5:S0 f I.pG (r^2)
structure T0(f:cH Complex)(P A A':Finset Complex)(n T:Nat) (r:Real)(I J K:Bc):Prop where
 b4:Qz f P A A' n T
 pos:0<r
 L6:r<=h3
 i:PAR f A A' n T r I
 j:PAR f A A' n T r J
 k:PAR f A A' n T r K
 AE:r<=‖SH.TR f I.m5 J.m5 K.m5‖
variable{F G H':Bc}
abbrev PAR.sub(h:PAR f A A' n T r F):=h.wH.elim (λd=>d.t nB) (λd=>d.t sU)
lemma T0.rB(h:T0 f P A A' n T r F G H'):T0 f P A A' n T r G H' F:=⟨h.b4,h.pos,h.L6,h.j,h.k,h.i,by rw[←Trc];exact h.AE⟩
lemma T0.swap(h:T0 f P A A' n T r F G H'):T0 f P A A' n T r G F H':=⟨h.b4,h.pos,h.L6,h.j,h.i,h.k,by rw[Vv,norm_neg];exact h.AE⟩
lemma T0.sta(h:T0 f P A A' n T r F G H'):SV f A A' n T (r^2):=h.i.wH.imp (λu=>⟨_,u,h.i.d1,h.i.c5⟩) (λu=>⟨_,u,h.i.d1,h.i.c5⟩)
set_option maxRecDepth 100000 in
lemma xL(h:Gr P D n C B Z W)(hf:AK.Pq f P X A A' n T i1)
  (hz:Z<=T)(hw:LF (T^2)<=W):∃r I J K,T0 f P A A' n (LF (T^2)) r I J K:=by
 have t:=h.T4.t hz
 have s:T<=T^2:=gw (by decide)
 have j:=(Ue hf).r5 s
 have l:T^2<n:=by
  have:=h.l6
  have E:=u8.t hw
  have hh:=h.pos
  omega
 obtain⟨r,F,H,M⟩:=LEA h.pos ((by
  have Q:=Ue hf
  obtain⟨x,k⟩:=DN h.pos hf.m0
  obtain⟨y,m⟩:=DN h.pos hf.zm
  refine⟨x,k,y,m,A,Subset.refl _,A',Subset.refl _,(Q.r5 s).main,(Q.r5 s).o1,?_⟩
  intro z d
  rcases fU.1 d with d|d
  ·exact VV Q.op k m (ZZ (hf.zero _ d) (hf.zero _ k))
  rw[Vv,norm_neg]
  exact VV Q.op.f1 m k (ZZ (hf.o2 _ d) (hf.o2 _ m))))
 have E:0<r:=by
  obtain⟨x,p,y,k,X,o,Y,G,q,O,s⟩:=H
  obtain⟨z,m,d⟩:=EX l q x
  have w:SH.TR f x y z≠0:=j.f8.gen _ (j.sub p) _ (j.Yu k) _ (j.sub (o m))
   (j.op.ne p k) d (j.op.ne (o m) k).s
  exact(norm_pos_iff.2 w).te (s z (Fu _ m))
 let L:=LD (lQ (T^2))
 have o:lq L<=LF (T^2):=UP
 have Q:SV f A A' n L (r^2/10^12):=let a:=hz.t s;let b:=(u6.t o).t hw;by
  have o:SV f A A' n (lQ (T^2)) (10^4*r^2):=by
   obtain⟨x,o,y,p,X,d,Y,m,q,v,s⟩:=H
   obtain⟨U,u,H,k⟩:=D6 h j.f8 a (u4.t b) (d.t j.sub) (m.t j.Yu) q v
    (j.op.sub d m) (by positivity) (j.op.Slp o p) (j.op.AE o p s)
   exact Or.inl ⟨U,u.t d,H,k.mono (by nlinarith[sq_nonneg r])⟩
  refine(square h (j.r5 UP) (a.t UP) b (by positivity) o).i6 le_rfl ?_
  have p:=pow_le_pow_left₀ E.le F 2
  have d:=mul_le_mul_of_nonneg_right p (sq_nonneg r)
  unfold h3 at d
  norm_num at d
  linarith only[d,sq_nonneg r]
 have hd:T^2<=L:=UP.t u4
 have u:=(hz.t s).t hd
 have d:=j.r5 hd
 obtain⟨V,hv,hv',hv''⟩:=Gy h d u (o.t hw)
  (Or.inl (Subset.refl _)) d.main (by positivity) Q
 obtain⟨Y,hy,hy',hy''⟩:=Gy h d u (o.t hw)
  (Or.inr (Subset.refl _)) d.o1 (by positivity) Q
 obtain⟨x,hx'⟩:=DN h.pos hv'
 obtain⟨y,m⟩:=DN h.pos hy'
 obtain⟨U,O,hu'',hc'⟩:=(let b:=(Ue hf);let c:=h.pos;let e:=t;let i:=hy m;show ∃U,(U⊆A∨U⊆A')∧n<=T^2*#U∧∀z∈U,r<=‖SH.TR f x y z‖ by
  let g (z:Complex):=‖SH.TR f x y z‖<r
  rcases Ji (p:=g) b.main e with k|k
  ·rcases Ji (p:=g) b.o1 e with o|o
   ·obtain⟨a,m⟩:=DN c k
    obtain⟨z,d,q⟩:=fe (A.filter g∪A'.filter g)
     (λz=>‖SH.TR f x y z‖) ⟨a,Fu _ m⟩
    have v:g z:=(fU.1 d).elim (λb=>(Fm.1 b).2)
     (λb=>(Fm.1 b).2)
    exact(v.ng (M _ ⟨x,(hv hx'),y,i,_,Ff ..,_,Ff ..,k,o,q⟩)).elim
   exact⟨_,Or.inr (Ff ..),o,λ_ d=>le_of_not_gt (Fm.1 d).2⟩
  exact⟨_,Or.inl (Ff ..),k,λ_ d=>le_of_not_gt (Fm.1 d).2⟩)
 obtain⟨S,p,k,q⟩:=Gy h d u (o.t hw) O
  (hu''.t (Nl _ hd)) (by positivity) Q
 obtain⟨z,hz'⟩:=DN h.pos k
 have v:10^12*(r^2/10^12)<=r^2:=by norm_num;linarith
 refine⟨r,⟨V,x⟩,⟨Y,y⟩,⟨S,z⟩,j.r5 u8,E,F,⟨Or.inl hv,hv'.t (Nl _ o),hx',hv''.mono v⟩,⟨Or.inr hy,hy'.t (Nl _ o),m,hy''.mono v⟩,⟨O.imp (λh=>p.t h) (λh=>p.t h),k.t (Nl _ o),hz',q.mono v⟩,hc' z (p hz')⟩
end
end
section
variable{P X Y U V A E:Finset Complex}{n C B T K L H M N Z W:Nat}{D:Finset Real} {i j:P1}{I J H':Bc}{x y z w a b c e:Complex}{r s t:Real}{g l:Complex->Complex} {f:cH Complex}
variable{d:Complex->Complex->Real}{m i₀ j₀ k p:Nat}{u v:Real}
def s3(f:cH Complex) x y:=max ‖du f x y‖ ‖dv f x y‖
lemma szl:s3 f x y<=t↔UC f t x y:=max_le_iff
lemma szn f x y:0<=s3 f x y:=le_max_of_le_left (norm_nonneg _)
lemma Ap.qi(h:Ap f A E):S0 f (A∪E) 2:=by
 intro x o y q
 rcases fU.1 o with o|o<;>rcases fU.1 q with q|q
 ·exact h.ll.mono (by norm_num) _ o _ q
 ·exact⟨(h.c3 _ o _ q).1.h0,(h.c3 _ o _ q).2.h0⟩
 ·exact⟨(h.f1.c3 _ o _ q).1.h0,(h.f1.c3 _ o _ q).2.h0⟩
 exact h.right.mono (by norm_num) _ o _ q
def sh(f:cH Complex) I J H' x y:=max ‖bl f I J x y‖ ‖bl f I H' x y‖
lemma Wc f I J H' x y:sh f I J H' x y=sh f I H' J x y:=max_comm ..
structure GG(d:Complex->Complex->Real):Prop where
 zero:∀x,d x x=0
 swap:∀x y,d x y=d y x
 T8:∀x y z,d x z<=d x y+d z y
lemma tk f I J H':GG (sh f I J H'):=by
 constructor
 ·intro x
  simp[sh,bl,du,dv]
 ·intro x y
  unfold sh
  rw[bw _ _ J x y,bw _ _ H' x y,norm_neg,norm_neg]
 intro x y z
 let h (K:Bc):bl f I K x z=bl f I K x y-bl f I K z y:=by
  unfold bl du dv;ring
 unfold sh
 rw[h J,h H']
 exact max_le ((norm_sub_le ..).t (add_le_add (le_max_left ..) (le_max_left ..))) ((norm_sub_le ..).t (add_le_add (le_max_right ..) (le_max_right ..)))
lemma Dh f I J H' x y:0<=sh f I J H' x y:=le_max_of_le_left (norm_nonneg _)
lemma Td(h:‖x‖<=2)(o:‖y‖<=r)(q:‖z‖<=2)(W:‖w‖<=r):‖x*y+z*w‖<=4*r:=by
 refine(norm_add_le ..).t ?_
 rw[norm_mul,norm_mul]
 exact(add_le_add (mul_le_mul h o (norm_nonneg _) (by simp)) (mul_le_mul q W (norm_nonneg _) (by simp))).t (le_of_eq (by ring))
abbrev T0.e3(h:T0 f P A E n T r I J H'):=h.b4.op.qi _ (h.i.sub h.i.center) _ (h.j.sub h.j.center)
lemma T0.l7(h:T0 f P A E n T r I J H')(x y:Complex):r*s3 f x y<=4*sh f I J H' x y:=by
 obtain⟨t,S⟩:=h.e3
 obtain⟨o,q⟩:=h.swap.rB.e3
 have G:‖bl f I J x y‖<=sh f I J H' x y:=le_max_left ..
 have O:‖bl f I H' x y‖<=sh f I J H' x y:=le_max_right ..
 apply le_trans (mul_le_mul_of_nonneg_right h.AE (szn ..))
 rw[s3,mul_max_of_nonneg _ _ (norm_nonneg _),←norm_mul,←norm_mul]
 apply max_le
 ·rw[show SH.TR f I.m5 J.m5 H'.m5*du f x y=du f I.m5 J.m5*bl f I H' x y-du f I.m5 H'.m5*bl f I J x y by
    unfold bl SH.TR du dv;ring,sub_eq_add_neg,←neg_mul]
  exact Td t O (by rw[norm_neg];exact o) G
 rw[show SH.TR f I.m5 J.m5 H'.m5*dv f x y=dv f I.m5 H'.m5*bl f I J x y-dv f I.m5 J.m5*bl f I H' x y by
   unfold bl SH.TR du dv;ring,sub_eq_add_neg,←neg_mul]
 exact Td q G (by rw[norm_neg];exact S) O
abbrev T0.sub(h:T0 f P A E n T r I J H'):=h.i.wH.elim (λF=>F.t h.b4.sub) (λF=>F.t h.b4.Yu)
lemma T0.vK(h:T0 f P A E n T r I J H')(S:x∈I.pG) (Y:y∈I.pG)(G:z∈J.pG):‖Dd f x y z-bl f I J x y‖<=sh f I J H' x y/100:=by
 let O {x:Complex}(q:x∈I.pG):=h.i.c5 _ q _ h.i.center
 let⟨l,m⟩:=h.j.c5 _ G _ h.j.center
 rw[Dd,h.b4.f8.Sq (h.sub S) (h.rB.sub G),h.b4.f8.Sq (h.sub Y) (h.rB.sub G)]
 rw[show du f x z*dv f x z-du f y z*dv f y z-bl f I J x y=(dv f x I.m5-dv f z J.m5)*du f x y+(du f y I.m5-du f z J.m5)*dv f x y by
  unfold bl du dv;ring]
 let q:=(norm_sub_le ..).t (add_le_add (O S).2 m)
 let b:=(norm_sub_le ..).t (add_le_add (O Y).1 l)
 let u:‖du f x y‖<=s3 f x y:=le_max_left ..
 have v:‖dv f x y‖<=s3 f x y:=le_max_right ..
 apply(norm_add_le ..).t
 rw[norm_mul,norm_mul]
 apply(add_le_add (mul_le_mul q u (norm_nonneg _) (by positivity)) (mul_le_mul b v (norm_nonneg _) (by positivity))).t
 have o:=mul_le_mul_of_nonneg_right h.L6 (Dh f I J H' x y)
 unfold h3 at o
 linarith only[(mul_le_mul_of_nonneg_left (h.l7 x y) h.pos.le),o,Dh f I J H' x y]
lemma T0.wk(h:T0 f P A E n T r I J H')(q:x∈I.pG) (G:y∈I.pG)(O:z∈J.pG):‖Dd f x y z‖<=2*sh f I J H' x y:=by
 let o:=norm_sub_norm_le (Dd f x y z) (bl f I J x y)
 have u:‖bl f I J x y‖<=sh f I J H' x y:=le_max_left ..
 linarith only[o,h.vK q G O,u,Dh f I J H' x y]
def c6(b:Bool)(x:Complex):Real:=if b then x.re else x.im
lemma QO b x y:c6 b (x-y)=c6 b x-c6 b y:=by cases b<;>rfl
lemma jP b x:|c6 b x|<=‖x‖:=by
 cases b
 ·exact Ci _
 exact Ca _
def Ris(f:cH Complex)(X:Finset Complex)(x y:Complex)(t:Real):=∃b,∀z∈X,t<=c6 b (f.L4 (s0 (x,z)))-c6 b (f.L4 (s0 (y,z)))
def O0 f X x y t:=Ris f X x y t∨Ris f X y x t
lemma T0.ldn(h:T0 f P A E n T r I J H')(S:x∈I.pG) (F:y∈I.pG)(G:sh f I J H' x y<=‖bl f I J x y‖):O0 f J.pG x y (sh f I J H' x y/3):=by
 have O:∃b,sh f I J H' x y/2<=|c6 b (bl f I J x y)|:=by
  have hu:=G.t (Cl _)
  by_cases t:sh f I J H' x y/2<=|(bl f I J x y).re|
  ·exact⟨true,t⟩
  exact⟨false,show _<=|(bl f I J x y).im|by linarith⟩
 obtain⟨b,q⟩:=O
 have s (z:Complex)(o:z∈J.pG):=(jP b _).t (h.vK S F o)
 simp[QO,Dd,abs_le] at s
 rcases le_total 0 (c6 b _) with j|j
 ·rw[abs_of_nonneg j] at q
  exact Or.inl ⟨b,λz o=>by linarith[q,(s z o).1,Dh f I J H' x y]⟩
 rw[abs_of_nonpos j] at q
 exact Or.inr ⟨b,λz o=>by linarith[q,(s z o).2,Dh f I J H' x y]⟩
structure Qn(f:cH Complex)(A E:Finset Complex)(n K:Nat) (t:Real):Prop where
 h5:SV f A E n K t
 L6:∀s,SV f A E n K s->t<=s
lemma PA.r2(h:PA f X n K t)(H:0<n):∃x∈X,∃y∈X,PA f X n K (s3 f x y)∧s3 f x y<=t:=by
 let⟨U,u,c,r⟩:=h
 let o:=DN H c
 let⟨i,p,S⟩:=fe _ (λi=>s3 f i.1 i.2) (o.product o)
 let⟨q,G⟩:=Fp.1 p
 exact⟨i.1,u q,i.2,u G,⟨U,u,c,λa o b O=>szl.1 (S (a,b) (Fp.2 ⟨o,O⟩))⟩,szl.2 (r _ q _ G)⟩
lemma PA.p7(h:PA f X n K t)(q:K<n)(F:F1 f P)(G:X⊆P):0<t:=by
 let⟨U,u,c,r⟩:=h
 let⟨x,o⟩:=DN (NZ q) c
 let⟨y,O,S⟩:=EX q c x
 apply lt_of_lt_of_le (norm_pos_iff.2 (sub_ne_zero.2 ?_)) (r _ o _ O).1
 exact λh=>S (F.fst (G (u o)) (G (u O)) h)
lemma SV.qL(h:SV f A E n K t)(p:0<n):∃w,Qn f A E n K w:=by
 let M:=((A∪E)×ˢ (A∪E)).image (λi=>s3 f i.1 i.2)
 let⟨r,P,G⟩:=Ka (H:=SV f A E n K) (M:=M) ⟨t,h⟩ (by
  rintro u (F|F)
  ·let⟨x,O,y,S,o,q⟩:=PA.r2 F p
   exact⟨_,Fi.2 ⟨(x,y),Fp.2 ⟨Fu _ O,Fu _ S⟩,rfl⟩,Or.inl o,q⟩
  let⟨x,O,y,S,o,q⟩:=PA.r2 F p
  exact⟨_,Fi.2 ⟨(x,y),Fp.2 ⟨Fr _ O,Fr _ S⟩,rfl⟩,Or.inr o,q⟩)
 exact⟨r,P,G⟩
lemma Qn.pos(q:Qn f A E n K t)(F:Qz f P A E n T)(o:K<n):0<t:=q.h5.elim (λh=>h.p7 o F.f8 F.sub) (λh=>h.p7 o F.f8 F.Yu)
lemma Qn.Kw(F:Qn f A E n K t)(hn:0<n) (Q:U⊆A∨U⊆E)(hr:∀x∈U,∀y∈U,s3 f x y<t):K*#U<n:=by
 by_contra! h
 have O:=DN hn h
 obtain⟨i,T,s⟩:=fe _ (λi=>s3 f i.1 i.2) (O.product O)
 obtain⟨q,G⟩:=Fp.1 T
 have S:=λx q y G=>szl.1 (s (x,y) (Fp.2 ⟨q,G⟩))
 exact(hr _ q _ G).ng (F.L6 _ (Q.imp (λo=>⟨U,o,h,S⟩) (λo=>⟨U,o,h,S⟩)))
def HL(d:Complex->Complex->Real) X n K L s:=∀Y⊆X,n<=K*#Y->∃U⊆Y,n<=L*#U∧∀x∈U,∀y∈U,d x y<=s
lemma T0.h4(F:T0 f P A E n T r I J H')(h:Gr P D n C B Z W) (O:Z<=K)(Q:LF K<=W)(q:T<=K) (ht:0<t)(hq:Qn f A E n K t):HL (sh f I J H') I.pG n K (LF K) (10^42*t^2):=by
 intro X G s
 have o:=square h (F.b4.r5 q) O (u4.t Q) ht hq.h5
 obtain⟨U,j,k,L⟩:=Gy h (F.b4.r5 (q.t u4)) (O.t u4) (u6.t Q) (F.i.wH.imp (λh=>G.t h) (λh=>G.t h)) (s.t (Nl _ u4)) (by positivity) o
 refine⟨U,j,k.t (Nl _ u6),?_⟩
 intro x S y l
 apply(max_le (Td F.e3.1 (le_max_right ..) F.e3.2 (le_max_left ..)) (Td F.swap.rB.e3.1 (le_max_right ..) F.swap.rB.e3.2 (le_max_left ..)):sh f I J H' x y<=4*s3 f x y).t
 linarith only[szl.2 (L _ S _ l),sq_nonneg t]
section
variable{R G a₀ b₀ l₀:Nat}{F:Nat->Real}{Y' W':Finset Complex}
def i0(d:Complex->Complex->Real)(X:Finset Complex) t x:=X.filter (λy=>d x y<=t)
lemma iQ(d:Complex->Complex->Real)(X:Finset Complex)(x:Complex)(h:s<=t):#(i0 d X s x)<=#(i0 d X t x):=Fc (monotone_filter_right _ λ_ _ o=>o.t h)
def Lst d X(G:Nat) s x:=2*#(i0 d X (s/G) x)<=#(i0 d X (G*s) x)
def G0(d:Complex->Complex->Real)(X:Finset Complex)(G:Nat) s:=∀x∈X,∀y∈X,d x y<=G*s/2->d x y<=2*s/G
def kI d(X:Finset Complex) G s:=X.filter (λx=>¬Lst d X G s x)
lemma G0.sub(h:G0 d X G s)(u:U⊆X):G0 d U G s:=λx o y q=>h x (u o) y (u q)
lemma Vn(g:4<=G)(S:0<=s):4*(s/G)<=G*s/2:=by
 let h:(4:Real)<=G:=by exact_mod_cast g
 rw[←mul_div_assoc,div_le_div_iff₀ (by linarith:0<(G:Real)) (by simp)]
 nlinarith only[mul_le_mul_of_nonneg_right (show(8:Real)<=G*G by nlinarith) S]
lemma GG.eR(h:GG d)(g:4<=G)(H:0<=s)(O:d x y<=G*s/2):i0 d X (s/G) x∪i0 d X (s/G) y⊆i0 d X (G*s) x:=by
 let S:=Vn g H
 let hu:0<=s/G:=by bound
 intro z o
 rcases fU.1 o with o|o
 ·let⟨o,O⟩:=Fm.1 o
  exact Fm.2 ⟨o,by linarith⟩
 let⟨o,q⟩:=Fm.1 o
 rw[h.swap y z] at q
 exact Fm.2 ⟨o,(h.T8 _ y _).t (by linarith)⟩
lemma GG.KB(h:GG d)(X:Finset Complex)(g:4<=G)(H:0<=s):G0 d (kI d X G s) G s:=by
 intro x p y Y O
 have a:=(Fm.1 p).2
 have b:=(Fm.1 Y).2
 unfold Lst at a b
 by_contra! hh
 have u:Disjoint (i0 d X (s/G) x) (i0 d X (s/G) y):=by
  refine FD.2 ?_
  intro z Z S
  rw[mul_div_assoc] at hh
  exact hh.ng ((h.T8 _ z _).t (by linarith[(Fm.1 Z).2,(Fm.1 S).2]))
 have o:=Fc (h.eR (X:=X) g H O)
 rw[h.swap] at O
 have q:=Fc (h.eR (X:=X) g H O)
 rw[fD u] at o
 rw[fD u.symm] at q
 omega
def TH d(X:Finset Complex) n L t:=X.filter (λx=>L*#(i0 d X t x)<n)
structure DM(G N:Nat)(F:Nat->Real)(s t:Real):Prop where
 h0:∀i<N,G*F i<=t
 L6:∀i<N,s<=F i/G
 sep:∀i,G*F (i+1)<=F i/G
lemma DM.mul(h:DM G N F s t)(g:4<=G)(H:0<s)(d:Complex->Complex->Real) (X:Finset Complex)(x:Complex)(o:m<=N):2^#((range m).filter (λi=>Lst d X G (F i) x))*#(i0 d X (if m=0 then t else F (m-1)/G) x)<=#X:=by
 induction m with
 |zero=>simpa using (show(i0 d X _ x).card<=#X from FF ..)
 |succ m ih=>
  let S:G*F m<=(if m=0 then t else F (m-1)/G):=by
   split
   ·exact h.h0 _ o
   ·cases m with
    |zero=>contradiction |succ m=>exact h.sep m
  let u:=iQ d X x S
  let p:=H.le.trans (h.L6 m o)
  let l:=iQ d X x (show F m/G<=G*F m by
   let O:(0:Real)<G:=by exact_mod_cast(by omega)
   let hh:=Vn g (by simpa using(le_div_iff₀ O).1 p)
   linarith)
  rw[fF,sum_range_succ,←fF,if_neg (tn m),Nat.succ_sub_one]
  apply le_trans _ (ih (aE o))
  split
  ·rename_i q
   rw[pow_succ,mul_assoc]
   exact Nm _ (le_trans q u)
  rw[add_zero]
  exact Nm _ (l.t u)
def zi d(X:Finset Complex) G t:=#(X.filter (Lst d X G t))
def yX d X G R N(F:Nat->Real):=(range N).filter (λi=>#X<R*zi d X G (F i))
lemma DM.skip(h:DM G N F s t)(Q:4<=G)(hs:0<s) (q:0<n)(hx:#X<=n)(o:n<=T*#X)(hy:X⊆Y) (ha:HL d Y n K L s)(hk:8*R*T<=K)(hl:8*R*gS L<=N):4*#(yX d X G R N F)<=N:=by
 have J:0<T:=Ng (q.te o)
 have O:0<#X:=Ns (q.te o)
 have j:8*R*#(TH d X n L s)<=#X:=by
  apply No _ J
  rw[←mul_assoc,mul_comm T]
  exact(Nl _ hk).t ((by
   by_contra! O
   obtain⟨U,k,l,S⟩:=ha _ ((Ff ..).t hy) O
   obtain⟨x,o⟩:=DN q l
   exact(Fm.1 (k o)).2.ng (l.t (Nm _ (Fc (λy q=>Fm.2 ⟨(Fm.1 (k q)).1,S x o y q⟩)))):K*#(TH d X n L s)<n).le.trans o)
 have A:#(yX d X G R N F)*#X<=R*∑i∈range N,zi d X G (F i):=by
  rw[←smul_eq_mul,←FN,fm]
  exact(Fs (λi hi=>(Fm.1 hi).2.le)).t (sO (Ff ..))
 have k:=Nm 8 (A.t (Nm R (by
  unfold zi
  simp only[fF]
  rw[fT]
  have O (x)(o:x∈X):∑i∈range N,(if Lst d X G (F i) x then 1 else 0:Nat)<=gS L+(if x∈TH d X n L s then 1 else 0)*N:=by
   rw[←fF]
   split
   ·rw[one_mul];exact le_trans ((FF ..).t (cr N).le) (ND ..)
   rw[zero_mul,add_zero]
   let a:=o;let b:x∉TH d X n L s:=‹_›;by_cases B:N=0
   ·simp[B]
   have O:=h.mul Q hs d X x le_rfl
   rw[if_neg B] at O
   have l:n<=L*#(i0 d X (F (N-1)/G) x):=le_trans (le_of_not_gt λo=>b (Fm.2 ⟨a,o⟩)) (Nm _ (iQ d X x (h.L6 _ (by omega))))
   have J:=Ns (q.te l)
   by_contra! o
   exact(log_lt_self L).ng ((NL (by decide:0<2) o.le).t (NO (O.t (hx.t l)) J))
  have q:=Fs O
  rw[Fd,FN,smul_eq_mul,←sM,←fF,fQ,inter_eq_right.2 (show TH d X n L s⊆X from Ff ..)] at q
  simpa only[TH,fF] using q:∑i∈range N,zi d X G (F i)<=#X*gS L+#(TH d X n L s)*N)))
 have S:=Na (Nl #X hl) (Nl N j)
 apply NO _ O
 rw[mul_assoc]
 have hl':=by
  rw[mul_comm #X N] at S
  exact k.t ((le_of_eq (by ring)).t S)
 omega
lemma ZL{a b c}(S:0<N)(q:4*#a<=N) (O:4*#b<=N)(hc:4*#c<=N):∃i<N,i∉a∧i∉b∧i∉c:=by
 let o:#(a∪b∪c)<#(range N):=by
  grind
 let⟨i,hi,h⟩:=eM o
 grind
def Rtn(X U:Finset Complex) R:=U⊆X∧(R-1)*#X<=R*#U
lemma yX.Gt(h:i₀∉yX d X G R N F)(i:i₀<N):Rtn X (kI d X G (F i₀)) R:=by
 refine⟨Ff ..,?_⟩
 let O:=le_of_not_gt λo=>h (Fm.2 ⟨FR.2 i,o⟩)
 have o:zi d X G (F i₀)+#(kI d X G (F i₀))=#X:=FA _
 have q:=congrArg (R*·) o
 rw[mul_add] at q
 rw[Nat.sub_mul,one_mul]
 omega
def ph(G i:Nat):Real:=1/(G:Real)^i
lemma PP(hg:0<G) i:0<ph G i:=by unfold ph;bound
lemma zh(g:1<G){i j}:ph G i<=ph G j↔j<=i:=by
 let h:1<(G:Real):=by exact_mod_cast g
 let o:0<(G:Real):=by linarith
 rw[ph,ph,one_div_le_one_div (by bound) (by bound),pow_le_pow_iff_right₀ h]
lemma PW(hg:0<G) i:G*ph G (i+1)=ph G i:=by
 let h:0<(G:Real):=by bound
 unfold ph
 rw[pow_succ]
 field_simp
lemma yK(hg:4<=G)(O:0<t)(S:t<=1)(Q:0<=s) (hh:s*(G:Real)^(2*N+3)<=t):∃j,DM G N (λi=>ph G (j+2+2*i)) s t:=by
 have o:1<(G:Real):=by exact_mod_cast(by omega)
 have T:0<G:=by omega
 have h:0<(G:Real):=by positivity
 obtain⟨j,J,q⟩:=exists_nat_pow_near ((one_le_div O).2 S) o
 rw[le_div_iff₀ O] at J
 rw[div_lt_iff₀ O] at q
 refine⟨j,?_,?_,?_⟩
 ·intro i K
  rw[show j+2+2*i=j+1+2*i+1 by omega,PW T]
  exact((zh (by omega:1<G)).2 (by omega:j+1<=j+1+2*i)).t ((div_le_iff₀ (by positivity)).2 (by rw[mul_comm];exact q.le))
 ·intro i K
  rw[ph,le_div_iff₀ h,le_div_iff₀ (by positivity),mul_assoc,←pow_succ']
  rw[show j+2+2*i+1=2*i+3+j by omega,pow_add,←mul_assoc]
  have k:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ o.le (show 2*i+3<=2*N+3 by omega)) Q
  exact(mul_le_mul_of_nonneg_right (k.t hh) (by simp)).t (by rwa[mul_comm])
 intro i
 rw[show j+2+2*(i+1)=(j+2+2*i+1)+1 by omega,PW T,le_div_iff₀ h,mul_comm,PW T]
def Tl R K:=8*R*gS (LF K)
def bd G R:=200+2*G*(16*R*2^120+3)
section
variable{E₀ T₀ T₁:Nat}{π:Nat->Nat}{ρ:Nat->Real}
def VQ(G R K:Nat):Real:=1/(K:Real)^(bd G R*2)
set_option maxRecDepth 100000 in
lemma RIC(g:4<=G)(k:2<=K)(H:0<r)(o:r<=h3) (q:0<t)(h:t<=r^2)(S:t<=VQ G R K):∃j,DM G (Tl R K) (λi=>ph G (j+2+2*i)) (10^42*t^2) (r*t/100):=by
 have p:(0:Real)<K:=by exact_mod_cast(show 0<K by omega)
 have he:r<=1:=o.t (by unfold h3;norm_num)
 have u:t<=1:=h.t (by nlinarith)
 apply yK g (by positivity) (by nlinarith) (by positivity)
 have w:t*(K:Real)^bd G R<=r:=by
  rw[VQ,le_div_iff₀ (by positivity),pow_mul] at S
  apply(pow_le_pow_iff_left₀ (by positivity) H.le (show(2:Nat)≠0 by decide)).1
  rw[mul_pow,sq t,mul_assoc]
  exact(mul_le_of_le_one_right q.le S).t h
 have O:(10:Real)^44*G^(2*Tl R K+3)<=(K:Real)^bd G R:=by
  exact_mod_cast(by
   let p:0<K:=by omega
   let u:2^gS K<=K^2:=by
    rw[gS,pow_succ,mul_comm,sq]
    exact NM k (Nw _ p.ne')
   let v:G^gS K<=K^(2*G):=by
    apply(Np (Nf (n:=G)).le _).t
    rw[←pow_mul,mul_comm G,pow_mul,pow_mul]
    exact Np u _
   let S:=(Sign.LN (LZ p)).t (Lb.Lw _ (by decide))
   let O:2*Tl R K+3<=gS K*(16*R*2^120+3):=by
    unfold Tl
    have q:1<=gS K:=Nc _
    nlinarith only[Nm (16*R) S,q]
   rw[bd,pow_add K,pow_mul _ (2*G)]
   apply NM (le_trans (by decide:10^44<=2^200) (Np k _))
   by_cases g:G=0
   ·simp[g]
   apply(NL (nZ g) O).t
   rw[pow_mul]
   exact Np v _)
 have y:=mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left O q.le).t w) q.le
 linarith only[y]
structure SLT(G:Nat)(r t:Real)(k:Nat):Prop where
 h0:G*ph G k<=r*t/100
 L6:10^42*t^2<=ph G k/G
lemma SLT.O4(h:SLT G r s i₀)(o:SLT G r t j₀)(hg:4<=G) (O:r<=h3)(S:0<t)(q:t<=10^29*s^2):i₀<=j₀:=by
 have p:0<G:=by omega
 have v:(1:Real)<=G:=by exact_mod_cast(show 1<=G by omega)
 apply(zh (by omega:1<G)).1
 apply le_trans (le_mul_of_one_le_left (PP p _).le v)
 apply o.h0.t
 apply le_trans _ (div_le_self (PP p i₀).le v)
 apply le_trans _ h.L6
 linarith[(mul_le_of_le_one_left S.le (O.t (by unfold h3;norm_num))),q,sq_nonneg s]
structure ZC(G R:Nat)(d:Complex->Complex->Real)(X:Finset Complex)(k:Nat)(U:Finset Complex):Prop where
 Gt:Rtn X U R
 KB:G0 d U G (ph G k)
lemma T0.skip(g:T0 f P A E n T₀ r I J H')(h:Gr P D n C B Z W) (z:Z<=K)(w:LF K<=W)(k:T₀<=K) (H:0<t)(Q:Qn f A E n K t)(q:4<=G) (m:DM G (Tl R K) F (10^42*t^2) (r*t/100)) (O:8*R*T<=K)(o:X⊆I.pG)(S:n<=T*#X):4*#(yX (sh f I J H') X G R (Tl R K) F)<=Tl R K:=m.skip q (by bound) h.pos ((Fc (o.t g.sub)).t h.uP.basic.s3.le) S o (g.h4 h z w k H Q) O le_rfl
lemma yX.uT(h:i₀∉yX d X G R N (λi=>ph G (k+2+2*i))) (H:i₀<N)(o:GG d)(g:4<=G):∃V,ZC G R d X (k+2+2*i₀) V:=⟨_,yX.Gt h H,o.KB _ g (PP (by omega) _).le⟩
lemma T0.RND(Q:T0 f P A E n T₀ r I J H')(h:Gr P D n C B Z W) (hz:Z<=K)(hw:LF K<=W)(hk:T₀<=K) (ht:0<t)(hq:Qn f A E n K t)(q:4<=G) (hl:t<=VQ G R K)(hR:8*R*T<=K)(hr:0<R) (hx:X⊆I.pG)(hd:n<=T*#X) (hy:Y⊆J.pG)(he:n<=T*#Y) (hu:U⊆H'.pG)(ha:n<=T*#U):∃k V V' o,SLT G r t k∧ZC G R (sh f I J H') X k V∧ZC G R (sh f J H' I) Y k V'∧ZC G R (sh f H' I J) U k o:=by
 obtain⟨k,s⟩:=RIC q (h.T4.t hz) Q.pos Q.L6 ht (hq.L6 _ (Q.sta.i6 hk le_rfl):t<=r^2) hl
 have j:0<Tl R K:=nP (by omega) (Nc _)
 obtain⟨i,L,S,l,a⟩:=ZL j (Q.skip h hz hw hk ht hq q s hR hx hd) (Q.rB.skip h hz hw hk ht hq q s hR hy he) (Q.rB.rB.skip h hz hw hk ht hq q s hR hu ha)
 obtain⟨V,b⟩:=yX.uT S L (tk ..) q
 obtain⟨V',c⟩:=yX.uT l L (tk ..) q
 obtain⟨o,O⟩:=yX.uT a L (tk ..) q
 exact⟨_,V,V',o,(⟨s.h0 _ L,s.L6 _ L⟩),b,c,O⟩
def Jr R T₀ n m(X:Finset Complex):=(R-1)^m*n<=R^m*T₀*#X
def ZR R T₀ T m:=∀i≤ m,R^i*T₀<=(R-1)^i*T
lemma Jr.step(h:Jr R T₀ n m X)(u:Rtn X U R):Jr R T₀ n (m+1) U:=by
 unfold Jr
 rw[pow_succ',pow_succ',mul_assoc]
 apply le_trans (Nm _ h)
 exact(le_of_eq (by ring)).t ((Nm (R^m*T₀) u.2).t (le_of_eq (by ring)))
lemma Jr.d1(h:Jr R T₀ n i₀ X)(o:2<=R)(u:ZR R T₀ T m) (i:i₀<=m):n<=T*#X:=by
 apply No _ (pow_pos (show 0<R-1 by omega) i₀)
 rw[←mul_assoc]
 exact h.t (Nl _ (u _ i))
lemma Pwr(O:2<=R)(o:2*k<=R):R^k<=(R-1)^k*2:=by
 have p:(0:Real)<R:=by exact_mod_cast(show 0<R by omega)
 have S:(2:Real)<=R:=by exact_mod_cast O
 have hh:(2:Real)*k<=R:=by exact_mod_cast o
 have s:-(2:Real)<=-1/R:=(le_div_iff₀ p).2 (by linarith)
 have q:=one_add_mul_le_pow s k
 have h:(1:Real)/2<=(1+-1/R)^k:=by
  apply le_trans _ q
  rw[←mul_div_assoc]
  have u:-(1:Real)/2<=k*(-1)/R:=by
   rw[div_le_div_iff₀ (by simp) p]
   linarith
  linarith
 rw[show(1:Real)+-1/R=(R-1)/R by field_simp;ring,div_pow,div_le_div_iff₀ (by simp) (by bound),one_mul] at h
 have u:(R:Real)-1=↑(R-1:Nat):=by rw[cb (by omega),cO]
 rw[u] at h
 exact_mod_cast h
lemma rsr(q:2<=R)(h:2*k<=R)(O:2<=Z)(o:m<=k*gS Z) T₀:ZR R T₀ (T₀*Z^2) m:=by
 intro i T
 let t:2^gS Z<=Z^2:=by
  rw[gS,pow_succ,mul_comm,sq]
  exact NM O (Nw _ (by omega))
 rw[mul_comm T₀,←mul_assoc]
 exact Nl _ (((by
  have S:=Np (Pwr q h) (gS Z)
  rw[←pow_mul,mul_pow,←pow_mul] at S
  obtain⟨j,o⟩:=Nat.exists_eq_add_of_le (T.t o)
  rw[o,pow_add,pow_add] at S
  apply NO _ (pow_pos (show 0<R-1 by omega) j)
  rw[mul_right_comm _ _]
  exact(Nm _ (Np (by omega:R-1<=R) j)).t S:R^i<=(R-1)^i*2^(gS Z))).t (Nm _ t))
structure PQ(G R T₀ T T₁ m Z W:Nat):Prop where
 bC:4<=G
 uT:2<=R
 ini:Z<=T₀
 den:T₀<=T
 bF:T<=T₁
 kI:8*R*T<=T₁
 sav:ZR R T₀ T m
 eZa:LF (tW T₁ m)<=W
def jA f A E G R T₁ n m:=∀i,0< i->i<=m->SV f A E n (tW T₁ i) (VQ G R (tW T₁ i))
def JS f A E G T₁ n m r(π:Nat->Nat):=∀i,0< i->i<=m-> ∃t,Qn f A E n (tW T₁ i) t∧0<t∧SLT G r t (π i)
structure SQ(d:Complex->Complex->Real)(Y X:Finset Complex)(G R T₀ n m:Nat)(π:Nat->Nat):Prop where
 sub:X⊆Y
 qc:Jr R T₀ n m X
 g6:∀i,0< i->i<=m->G0 d X G (ph G (π i))
def eZb(π:Nat->Nat) j k i:=if i=j then k else π i
lemma SQ.bgn d(h:n<=T₀*#X) G R π:SQ d X X G R T₀ n 0 π:=⟨Subset.refl _,by simpa[Jr,pow_zero,one_mul] using h,λi hi o=>by omega⟩
lemma SQ.step(h:SQ d Y X G R T₀ n m π)(c:ZC G R d X k U):SQ d Y U G R T₀ n (m+1) (eZb π (m+1) k):=by
 refine⟨c.Gt.1.t h.sub,h.qc.step c.Gt,?_⟩
 intro i H o
 unfold eZb
 split
 ·exact c.KB
 exact(h.g6 i H (by omega)).sub c.Gt.1
lemma T0.rnd(g:T0 f P A E n T₀ r I J H')(h:Gr P D n C B Z W) (p:PQ G R T₀ T T₁ m Z W)(a:jA f A E G R T₁ n m)(H:i₀<=m):∃Q X Y U,JS f A E G T₁ n i₀ r Q∧SQ (sh f I J H') I.pG X G R T₀ n i₀ Q∧SQ (sh f J H' I) J.pG Y G R T₀ n i₀ Q∧SQ (sh f H' I J) H'.pG U G R T₀ n i₀ Q:=by
 induction i₀ with
 |zero=>exact⟨λ_=>0,_,_,_,λi H hh=>by omega,SQ.bgn _ g.i.d1 ..,SQ.bgn _ g.j.d1 ..,SQ.bgn _ g.k.d1 ..⟩
 |succ i ih=>
  let o:=aE H
  let⟨Q,X,Y,U,w,x,y,K⟩:=ih o
  have q:=p.den.t p.bF
  have O:=p.ini.t q
  let b:0<T₁:=lt_of_lt_of_le (by decide) (h.T4.t O)
  let S:=a (i+1) (Nc _) H
  let⟨t,u⟩:=S.qL h.pos
  let l:=u.pos g.b4 (h.sZb p.eZa b H)
  let⟨k,V,V',V'',s,c,z,v⟩:=g.RND h (O.t Ts) ((Qm (Tm b H)).t p.eZa) (q.t Ts) l u p.bC (u.L6 _ S) (p.kI.t Ts) (lt_of_lt_of_le (by decide) p.uT) x.sub (x.qc.d1 p.uT p.sav o) y.sub (y.qc.d1 p.uT p.sav o) K.sub (K.qc.d1 p.uT p.sav o)
  refine⟨_,_,_,_,?_,x.step c,y.step z,K.step v⟩
  intro j d hh
  by_cases e:j=i+1
  ·subst j
   exact⟨_,u,l,by rw[eZb,if_pos rfl];exact s⟩
  simp only[eZb,if_neg e]
  exact w j d (by omega)
def Zn(d:Complex->Complex->Real)(X:Finset Complex)(G:Nat)(s:Real) x:={y|x∈X∧y∈X∧d x y<=G*s/2}
def zN d X G(π:Nat->Nat) i x:=if i=0 then(∅:Set Complex) else Zn d X G (ph G (π i)) x
lemma zE(O:GG d)(g:4<=G)(P:0<=s)(h:G0 d X G s) (H:x∈X)(Y:y∈X):Zn d X G s x=Zn d X G s y↔d x y<=G*s/2:=by
 constructor
 ·intro S
  have u:y∈Zn d X G s y:=⟨Y,Y,by rw[O.zero];bound⟩
  rw[←S] at u
  exact u.2.2
 have p {a b z:Complex}(ha:a∈X)(hb:b∈X)(S:d a b<=G*s/2) (Q:z∈Zn d X G s a):z∈Zn d X G s b:=by
  refine⟨hb,Q.2.1,(O.T8 _ a _).t ?_⟩
  rw[O.swap b,O.swap z]
  have o:=h _ ha _ hb S
  have q:=h _ ha _ Q.2.1 Q.2.2
  rw[mul_div_assoc] at o q
  linarith[o,q,Vn g P]
 intro S
 ext z
 exact⟨p H Y S,p Y H (by rwa[O.swap])⟩
lemma zF(q:GG d)(g:4<=G)(Q:0<=s)(T:0<=t)(p:t<=s) (h:G0 d X G s)(U:G0 d X G t)(O:Zn d X G t x=Zn d X G t y):Zn d X G s x=Zn d X G s y:=by
 have P {a b:Complex}(ha:a∈X)(hl:Zn d X G t a=Zn d X G t b):b∈X:=by
  have u:a∈Zn d X G t a:=⟨ha,ha,by rw[q.zero];bound⟩
  rw[hl] at u
  exact u.1
 by_cases H:x∈X
 ·have o:=P H O
  exact(zE q g Q h H o).2 (((zE q g T U H o).1 O).t (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left p (by simp)) (by simp)))
 have o:y∉X:=λS=>H (P S O.s)
 simp[Zn,H,o]
lemma PQ.top(p:PQ G R T₀ T T₁ m Z W):T₀<=T₁:=p.den.t p.bF
lemma PQ.root(p:PQ G R T₀ T T₁ m Z W):Z<=T₁:=p.ini.t p.top
lemma PQ.pos(p:PQ G R T₀ T T₁ m Z W)(h:2<=Z):0<T₁:=lt_of_lt_of_le (by simp) (h.t p.root)
lemma PQ.pZa(p:PQ G R T₀ T T₁ m Z W):0<G:=lt_of_lt_of_le (by simp) p.bC
lemma PQ.cT(p:PQ G R T₀ T T₁ m Z W)(h:2<=Z)(i:i₀<=m):LF (tW T₁ i₀)<=W:=(Qm (Tm (p.pos h) i)).t p.eZa
lemma JS.mono(o:JS f A E G T₁ n m r π) (hg:T0 f P A E n T₀ r I J H')(h:Gr P D n C B Z W) (Q:PQ G R T₀ T T₁ m Z W)(hi:0< i₀)(hij:i₀<=j₀)(hj:j₀<=m):π i₀<=π j₀:=by
 rcases hij.eq_or_lt with j|S
 ·rw[j]
 have K:=Q.pos h.T4
 obtain⟨s,k,L,q⟩:=o _ hi (S.le.trans hj)
 obtain⟨t,l,a,O⟩:=o _ (hi.t S) hj
 have b:LD _<=W:=u4.t (Q.cT h.T4 (S.le.trans hj))
 have j:=square h (hg.b4.r5 (Q.top.t Ts)) (Q.root.t Ts) b L k.h5
 apply q.O4 O Q.bC hg.L6 a
 have c:LD _<=tW T₁ j₀:=u4.t ((gw (by decide:0<2)).t ((Tx K i₀).t (Tm K S)))
 exact l.L6 _ (j.i6 c le_rfl)
lemma SQ.TQ(O:SQ (sh f I J H') I.pG X G R T₀ n m π) (hg:T0 f P A E n T₀ r I J H')(h:Gr P D n C B Z W) (Q:PQ G R T₀ T T₁ m Z W)(q:JS f A E G T₁ n m r π) (hi:0< i₀)(o:i₀<=m):TK X (zN (sh f I J H') X G π i₀) n (tW T₁ i₀) (LF (tW T₁ i₀)):=by
 obtain⟨t,S,s,j⟩:=q _ hi o
 rw[show zN _ X G π i₀=Zn (sh f I J H') X G _ by
  funext x;rw[zN,if_neg hi.ne']]
 exact(let a:=ph G (π i₀);let b:=(PP Q.pZa _).le;let c:=O.g6 _ hi o;let e:=hg.h4 h (Q.root.t Ts) (Q.cT h.T4 o) (Q.top.t Ts) s S;let g:=O.sub;show TK X _ n _ _ by
  intro V K k
  obtain⟨U,L,q,l⟩:=e V (K.t g) k
  refine⟨U,L,q,?_⟩
  intro x g y O
  exact(zE (tk ..) Q.bC b c (K (L g)) (K (L O))).2 ((l _ g _ O).t (j.L6.t (by linarith[Vn Q.bC b,show 0<=a/G by positivity]))))
lemma SQ.Vs(Q:SQ (sh f I J H') I.pG X G R T₀ n m π) (g:T0 f P A E n T₀ r I J H')(h:Gr P D n C B Z W) (p:PQ G R T₀ T T₁ m Z W)(S:JS f A E G T₁ n m r π) (o:i₀<=j₀)(O:j₀<=m)(x y:Complex):let a:=zN (sh f I J H') X G π
  a j₀ x=a j₀ y->a i₀ x=a i₀ y:=by
 intro a
 by_cases H:i₀=0
 ·simp[a,zN,H]
 have i:=nZ H
 have q:=i.te o
 simp only[a,zN,if_neg H,if_neg q.ne']
 have u:1<G:=lt_of_lt_of_le (by simp) p.bC
 exact zF (tk ..) p.bC (PP p.pZa _).le (PP p.pZa _).le ((zh u).2 (S.mono g h p i o O)) (Q.g6 _ i (o.t O)) (Q.g6 _ q O)
lemma SQ.Drp(hx:SQ (sh f I J H') I.pG X G R T₀ n m π)
  (hg:T0 f P A E n T₀ r I J H')(h:Gr P D n C B Z W)
  (hp:PQ G R T₀ T T₁ m Z W)(q:JS f A E G T₁ n m r π)
  (Q:V⊆X)(hd:n<=2*T₁*#V)(hi:i₀< m):let g:=zN (sh f I J H') X G π
  ∃U⊆V,T₁*#U<=#V∧∀x∈V,x∉U->T₁*wJ V (g (i₀+1)) (g (i₀+1) x)<=wJ V (g i₀) (g i₀ x):=by
 intro g
 have S:=hp.pos h.T4
 have s (x:Complex):tW T₁ (i₀+1)*wJ V (g (i₀+1)) (g (i₀+1) x)<n:=by
  obtain⟨t,j,o,K⟩:=q _ (Nc _) hi
  rw[show g (i₀+1)=Zn (sh f I J H') X G (ph G (π (i₀+1))) by
   funext y;simp[g,zN]]
  (let b:=V;let c:=h.pos;let d:=o;let e:=Q
   let a:=Zn (sh f I J H') X G (ph G (π i₀.succ))
   let V:=b.filter (λy=>a y=a x)
   have Q:V⊆I.pG:=(Ff ..).t (e.t hx.sub)
   refine j.Kw c (hg.i.wH.imp (λh=>Q.t h) (λh=>Q.t h)) ?_
   intro y o z q
   have k:a y=a z:=(Fm.1 o).2.t (Fm.1 q).2.s
   have S:=(zE (tk ..) hp.bC ((PP hp.pZa _).le) (hx.g6 _ (Nc _) hi) (e (Fm.1 o).1) (e (Fm.1 q).1)).1 k
   exact(mul_lt_mul_iff_right₀ hg.pos).1 ((hg.l7 y z).tl
    (by linarith only[S,K.h0,mul_pos hg.pos d])))
 have L:=Xb (l:=g i₀) S (Ts.t u8) (Tx S i₀) s
 by_cases O:i₀=0
 ·subst i₀
  refine⟨∅,eS _,by simp,?_⟩
  intro x h₁ _
  have o:wJ V (g 0) (g 0 x)=#V:=congrArg ir (FO (λy hy=>by simp[g,zN]))
  exact L x (by rw[o];exact hd.t (Nl _ (TW.t u8)))
 have K:=(hx.TQ hg h hp q (nZ O) hi.le).sub Q
 let U:=sY V (g i₀) n (LF (tW T₁ i₀))
 refine⟨U,Ff ..,?_,?_⟩
 ·apply No _ (show 0<2*T₁ by omega)
  rw[←mul_assoc]
  have o:=(Nm (2*T₁) (by omega:T₁<=2*T₁)).t (yw S (nZ O))
  exact(Nl _ o).t ((K.Iy h.pos).le.trans hd)
 intro x Q O
 exact L x (le_of_not_gt (λo=>O (Fm.2 ⟨Q,o⟩)))
lemma SQ.p6(q:SQ (sh f I J H') I.pG X G R T₀ n m π) (hg:T0 f P A E n T₀ r I J H')(h:Gr P D n C B Z W) (Q:PQ G R T₀ T T₁ m Z W)(o:JS f A E G T₁ n m r π)(hm:0< m):∃V⊆X,n<=2*T*#V∧SH.Zh V (zN (sh f I J H') X G π) n T₁ m:=by
 have S:=q.TQ hg h Q o hm le_rfl
 obtain⟨V,t,s,j⟩:=S.uk h.pos (q.qc.d1 Q.uT Q.sav le_rfl) ((Nm 2 Q.bF).t TW)
 have O:=s.t (Nl _ (Nm 2 Q.bF))
 exact⟨V,t,s,O,λ_ _ _ _=>by simp[zN],λ_ _ hi hj=>q.Vs hg h Q o hi hj,λ_=>q.Drp hg h Q o t O,j⟩
section
variable{q q' q'':Nat->Complex->Set Complex}{X' U':Finset Complex}
end
end
end
end
end NY.PJ
end
end

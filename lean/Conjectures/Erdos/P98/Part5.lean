import Mathlib
import Conjectures.Erdos.P98.Part4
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
open Finset Filter Real
open scoped Classical ComplexConjugate
namespace NY.Wv
section
variable{ι I α β γ τ:Type}
variable{w:SC ι}{v:SC I}{x:ι->α}{y:ι->β}{z:ι->γ} {i j k:ι}{s t:Set ι}{d a e b r c:Real}
variable{p q:I->ι}{X Y Z W:ι->Complex}
variable{f g h k l m:ι->Complex}{F G:Real->Real}{C:ι->Pu}
section
open TrivSqZeroExt
variable{M:ι->AF}{U V T S:ι->Complex}
variable{j₁ j₂ j₃ j₄:ι->Jt}
def SC.pt(w:SC ι)(C:ι->Pu)(M:ι->AF)(X:ι->Complex):ue w.KR:=⟨w.ev (cu C X),w.ev (cv C X),w.ev (fu M X),w.ev (fv M X)⟩
lemma SC.AR.Hr(h:w.AR C M X F)(e:(w.o0 x).Dy X):(w.pt C M X).In (w.o0 x).Hr:=⟨((h.wL.pN.du _).mj e).Hr h.wL.bu,((h.wL.pN.dv _).mj e).Hr h.wL.bv,(h.vL.df.mj e).Hr h.bu,(h.vL.dg.mj e).Hr h.bv⟩
lemma SC.Ed.N8(h:w.Ed C X Y F) M:(w.pt C M X).y-(w.pt C M Y).y≠0:=by
 simp[SC.pt,←h.ll.bv.m1 h.right.bv]
 exact h.iv.n3 (h.ll.bv.sub h.right.bv)
lemma SC.Th.TR(h:w.Th C X Y Z F) M:NY.Wv.TR (w.pt C M X) (w.pt C M Y) (w.pt C M Z)≠0:=by
 let u:=h.e3.ll.bu.sub h.e3.right.bu
 let v:=h.e3.ll.bv.sub h.e3.right.bv
 let l:=h.E3.bu.sub h.e3.right.bu
 let m:=h.E3.bv.sub h.e3.right.bv
 let n:=h.AE.n3 ((u.t3 m).sub (v.t3 l))
 rw[(u.t3 m).m1 (v.t3 l),u.product m,v.product l,h.e3.ll.bu.m1 h.e3.right.bu,h.e3.ll.bv.m1 h.e3.right.bv,h.E3.bu.m1 h.e3.right.bu,h.E3.bv.m1 h.e3.right.bv] at n
 exact n
lemma SC.Du.br(h:w.Du C M X Y F):w.ev (bC (js C M X Y))=NY.Wv.br (w.pt C M X) (w.pt C M Y):=by
 rw[jb,sl,(h.e3.ll.bu.sub h.e3.right.bu).DVD (h.e3.ll.bv.sub h.e3.right.bv) h.e3.iv,h.e3.ll.bu.m1 h.e3.right.bu,h.e3.ll.bv.m1 h.e3.right.bv]
 rfl
lemma SC.Du.T2(h:w.Du C M X Y F):w.ev (d4 (js C M X Y))=NY.Wv.T2 (w.pt C M X) (w.pt C M Y):=by
 rw[js,(h.ll.ou.sub h.right.ou).jR (h.ll.ov.sub h.right.ov) h.iv]
 simp only[ju,jv,bb,Dt,lj,LJ,h.ll.bu.m1 h.right.bu,h.ll.bv.m1 h.right.bv,h.e3.ll.bu.m1 h.e3.right.bu,h.e3.ll.bv.m1 h.e3.right.bv]
 rfl
structure SC.Fit(w:SC ι)(C:ι->Pu)(M:ι->AF)(X Y Z W:ι->Complex) (P:lH w.KR):Prop where
 f2:P.In (w.o0 (f9 X Y Z W)).Hr
 o2:P.Af (w.pt C M X)
 T4:P.Af (w.pt C M Y)
 T7:P.Af (w.pt C M Z)
 yW:P.Af (w.pt C M W)
lemma SC.Qr.Gf(h:w.Qr C M F X Y Z W):∃P:lH w.KR,w.Fit C M X Y Z W P:=by
 let L:=f9 X Y Z W
 have T:(w.o0 L).Dy X:=DO _ _ λe=>congrArg (λu=>u.1.1.1) (Oe.1 e).2
 have t:(w.o0 L).Dy Y:=DO _ _ λe=>congrArg (λu=>u.1.1.2) (Oe.1 e).2
 have S:(w.o0 L).Dy Z:=DO _ _ λe=>congrArg (λu=>u.1.2) (Oe.1 e).2
 have s:(w.o0 L).Dy W:=DO _ _ λe=>congrArg Ps (Oe.1 e).2
 obtain⟨P,B,H,n,o,A⟩:=(h.o2.Hr T).Gf (h.T4.Hr t) (h.T7.Hr S) (h.yW.Hr s) (h.AE.swap.TR M) (h.f1.m5.f1.AE.swap.TR M) (h.f1.AE.swap.TR M) (h.swap.m5.f1.m5.AE.TR M)
 exact⟨P,⟨B,H,n,o,A⟩⟩
lemma SC.Qt.sgh(h:w.Qt C M F X Y Z W T){P:lH w.KR} (H:P.Af (w.pt C M X))(n:P.Af (w.pt C M Y))(o:P.Af (w.pt C M Z)) (A:P.Af (w.pt C M W)):let t:=w.pt C M T
  let x:=w.pt C M X
  (t.u-P.U t.x t.y)*(x.y-t.y)=(t.v-P.V t.x t.y)*(x.x-t.x):=lH.sgh H n o A (by
  have H:sK (w.ev (bC (js C M X Y))) (w.ev (bC (js C M X Z))) (w.ev (bC (js C M X W))) (w.ev (bC (js C M X T))) (w.ev (d4 (js C M X Y))) (w.ev (d4 (js C M X Z))) (w.ev (d4 (js C M X W))) (w.ev (d4 (js C M X T))):=(h.rQ.M8 h.f0.AE h.f0.f1.AE h.f0.m5.f1.AE).dff h.rh.2
  rw[h.rQ.xy.br,h.rQ.xz.br,h.rQ.xw.br,h.rQ.xt.br,h.rQ.xy.T2,h.rQ.xz.T2,h.rQ.xw.T2,h.rQ.xt.T2] at H
  exact H) (h.f0.AE.swap.TR M) (h.f0.f1.m5.f1.AE.swap.TR M) (h.f0.f1.AE.swap.TR M) (h.rQ.xy.e3.N8 M) (h.rQ.xz.e3.N8 M) (h.rQ.xw.e3.N8 M) (h.rQ.xt.e3.N8 M)
lemma SC.Qt.p8(h:w.Qt C M F X Y Z W T){P:lH w.KR} (s:w.Fit C M X Y Z W P):P.Af (w.pt C M T):=(let a:=w.pt C M X;let b:=w.pt C M Y;let c:=w.pt C M T;let d:=h.sgh s.o2 s.T4 s.T7 s.yW;let e:=h.swap.sgh s.T4 s.o2 s.T7 s.yW;let f:=h.rQ.pnY.swap.r4.TR M;(by
  unfold TR at f
  constructor
  ·grind
  apply sub_eq_zero.1
  apply mul_left_cancel₀ f
  rw[mul_zero]
  linear_combination (a.y-c.y)*e-(b.y-c.y)*d:P.Af c))
end
section
variable{M:ι->AF}{U V T S:ι->Complex}
variable{u v':ι->Complex}{A B D E:w.KR}
structure SC.Ste(v:SC I)(p q:I->ι)(u v':ι->Complex)(a:Real):Prop where
 dx:v.O (u∘p-u∘q) a
 dy:v.O (v'∘p-v'∘q) a
 dist:v.O ((u*v')∘p-(u*v')∘q) (a+a)
structure SC.R2(w:SC ι)(u v' f g:ι->Complex):Prop where
 hf:w.O f 0
 hg:w.O g 0
 flw:∀{I:Type}{v:SC I}{p q:I->ι}{a:Real},v.pE w p q->a<=0->v.Ste p q u v' a->v.O (f∘p-f∘q) a∧v.O ((f∘p-f∘q)*(u∘p)-(u∘p-u∘q)*(g∘p)) (a+a)
def SC.CW(w:SC ι)(u v':ι->Complex)(A B:w.KR):=∃f g,w.R2 u v' f g∧w.ev f=A∧w.ev g=B
lemma SC.R2.calc(h:w.R2 u v' f g):w.CW u v' (w.ev f) (w.ev g):=⟨f,g,h,rfl,rfl⟩
lemma SC.R2.add(h:w.R2 u v' f g)(e:w.R2 u v' k l):w.R2 u v' (f+k) (g+l):=by
 refine⟨h.hf.add e.hf,h.hg.add e.hg,?_⟩
 intro I v p q a gl H n
 obtain⟨T,t⟩:=h.flw gl H n
 obtain⟨S,s⟩:=e.flw gl H n
 constructor
 ·apply(T.add S).c1
  exact Eventually.of_forall λi=>by simp only[Fa,Pi.add_apply,Pi.sub_apply];ring
 apply(t.add s).c1
 exact Eventually.of_forall λi=>by
  simp only[Fa,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  ring
lemma SC.R2.mul(h:w.R2 u v' f g)(e:w.R2 u v' k l):w.R2 u v' (f*k) (g*k+f*l):=by
 refine⟨h.hf.t3 e.hf,(h.hg.t3 e.hf).add (h.hf.t3 e.hg),?_⟩
 intro I v p q a gl n H
 obtain⟨T,t⟩:=h.flw gl n H
 obtain⟨S,s⟩:=e.flw gl n H
 constructor
 ·have o:=T.Xj S (h.hf.l0 gl.right) (e.hf.l0 gl.ll)
  rw[add_zero] at o
  exact o
 have J:=(t.t3 (e.hf.l0 gl.ll)).add (s.t3 (h.hf.l0 gl.ll))
 have j:=(H.dx.t3 (h.hg.l0 gl.ll)).add (t.mono (by linarith))
 rw[add_sub_cancel] at j
 apply(J.sub (j.mul S)).c1
 exact Eventually.of_forall λi=>by
  simp only[Fa,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
  ring
lemma SC.CW.add(h:w.CW u v' A B)(e:w.CW u v' D E):w.CW u v' (A+D) (B+E):=by
 obtain⟨f,g,h,rfl,rfl⟩:=h
 obtain⟨k,l,e,rfl,rfl⟩:=e
 rw[←h.hf.P3 e.hf,←h.hg.P3 e.hg]
 exact(h.add e).calc
lemma SC.CW.mul(h:w.CW u v' A B)(e:w.CW u v' D E):w.CW u v' (A*D) (B*D+A*E):=by
 obtain⟨f,g,h,rfl,rfl⟩:=h
 obtain⟨k,l,e,rfl,rfl⟩:=e
 rw[←h.hf.product e.hf,←h.hg.product e.hf,←h.hf.product e.hg,←(h.hg.t3 e.hf).P3 (h.hf.t3 e.hg)]
 exact(h.mul e).calc
lemma SC.CW.f2(H:A∈w.Hr):w.CW u v' A 0:=by
 obtain⟨f,T,t,rfl⟩:=SC.VD H
 refine⟨f,0,⟨t,Oz _ _,?_⟩,rfl,w.EZ⟩
 intro I v p q a gl _ _
 refine⟨(Oz v a).c1 ((gl.sJ T).m λ_ T=>(sub_eq_zero.2 T).s),(Oz v _).c1 ?_⟩
 filter_upwards[gl.sJ T] with i S
 simp only[Pi.sub_apply,Pi.mul_apply,S,sub_self,zero_mul,Fa,Pi.zero_apply,mul_zero]
lemma SC.CW.dx(h:w.O u 0):w.CW u v' (w.ev u) (w.ev u):=by
 refine⟨u,u,⟨h,h,?_⟩,rfl,rfl⟩
 intro I v p q a gl _ H
 exact⟨H.dx,by rw[sub_self];exact Oz _ _⟩
lemma SC.CW.dy(h:w.O v' 0):w.CW u v' (w.ev v') (-w.ev v'):=by
 refine⟨v',-v',⟨h,h.neg,?_⟩,rfl,h.o3⟩
 intro I v p q a gl _ H
 refine⟨H.dy,(H.dist.add (H.dx.mul H.dy)).c1 ?_⟩
 exact Eventually.of_forall λi=>by
  simp only[Fa,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply]
  ring
abbrev SC.CW.s5(h:w.CW u v' A B)(e:D∈w.Hr):=by simpa only[zero_mul,zero_add] using(SC.CW.f2 e).mul h
abbrev SC.CW.rewrite(h:w.CW u v' A B)(e:A=D)(g:B=E):=e ▸ g ▸ h
lemma SC.R2.iq(h:w.R2 u v' f g)(ig:w.I g 0)(U:w.O u 0)(P:w.I u 0) (V:w.O v' 0)(gl:v.pE w p q)(J:a<=0)(o:v.Ste p q u v' a) (F:v.O (f∘p-f∘q) (a+a)):v.O (u∘p-u∘q) (a+a)∧v.O (v'∘p-v'∘q) (a+a):=by
 have H:=(F.t3 (U.l0 gl.ll)).sub (h.flw gl J o).2
 rw[sub_sub_cancel] at H
 have n:=H.c9 (ig.l0 gl.ll)
 refine⟨n,SC.O.c9 (g:=u∘p) ?_ (P.l0 gl.ll)⟩
 apply(o.dist.sub (n.t3 (V.l0 gl.right))).c1
 exact Eventually.of_forall λi=>by
  simp only[Fa,Pi.sub_apply,Pi.mul_apply]
  ring
abbrev SC.dtl(w:SC ι) u v' f a:=Wv.jn (w.p0 a (u*v') f) (w.p0 (a/4) u v')
lemma SC.R2.D3(h:w.R2 u v' f g)(P:w.I g 0)(U:w.O u 0)(Q:w.I u 0) (V:w.O v' 0)(gl:v.pE w p q)(L:0<a) (J:w.dtl u v' f a∘p=w.dtl u v' f a∘q):v.O (u∘p-u∘q) (-a)∧v.O (v'∘p-v'∘q) (-a):=by
 have H:=gl.p9 (f:=u*v') (g:=f) (a:=a) (funext λi=>congrArg Pf (congrFun J i))
 have n:=gl.p9 (f:=u) (g:=v') (a:=a/4) (funext λi=>congrArg Ps (congrFun J i))
 have o:=h.iq P U Q V gl (a:=-(a/4)) (by linarith) ⟨n.1,n.2,H.1.mono (by linarith)⟩ (H.2.mono (by linarith))
 rw[show-(a/4)+-(a/4)=-(a/2) by ring] at o
 have K:=h.iq P U Q V gl (a:=-(a/2)) (by linarith) ⟨o.1,o.2,H.1.mono (by linarith)⟩ (H.2.mono (by linarith))
 rwa[show-(a/2)+-(a/2)=-a by ring] at K
lemma SC.R2.rk(h:w.R2 u v' f g)(i:w.I g 0)(U:w.O u 0)(p:w.I u 0) (v:w.O v' 0)(H:0<a):w.RA (w.p0 a u v') (w.dtl u v' f a):=(dT (λgl e=>(h.D3 i U p v gl H e).1)).p0 (dT λgl e=>(h.D3 i U p v gl H e).2)
structure SC.Lvl(w:SC ι)(u v':ι->Complex)(d:Real):Prop where
 hu:w.O u 0
 hv:w.O v' 0
 iu:w.I u 0
 iv:w.I v' 0
 pos:0<d
 s3:∀a>0,w.SZ (w.p0 a u v') 0 (d*a)
 Ki:∀a>0,a<=1->w.Hi (w.c0 a (u*v')) 0 (d*a/2)
def SC.XC(w:SC ι)(u v':ι->Complex)(d:Real)(A:w.KR):=∃h,w.O h 0∧w.ev h=A∧∀a>0,a<=1->w.Hi (w.p0 a (u*v') h) 0 (d*a/2)
lemma SC.Lvl.jU(h:w.Lvl u v' d)(P:w.XC u v' d A)(H:w.CW u v' A B):B=0:=by
 obtain⟨f,g,H,rfl,rfl⟩:=H
 let⟨k,L,K,n⟩:=P
 by_contra o
 let⟨b,J,T⟩:=(H.hf.eq L).1 K.s
 let a:=min 1 (-b)
 have t:0<a:=lt_min one_pos (by linarith)
 have O:=T.mono (show b<=-a by grind)
 have S:=(n a t (min_le_left _ _)).uz ((LR _ _ _).p0 (O.rk.C8 _))
 let c:=SC.uO o;have n:=S.p0 (h.s3 (a/4) (by linarith)).hi
 rw[zero_add] at n
 have o:=(h.s3 a t).lo.le (n.uz (H.rk c h.hu h.iu h.hv t))
 linarith only[mul_pos h.pos t,o]
lemma SC.Lvl.zero(h:w.Lvl u v' d)(n:w.CW u v' A B)(H:A=0):B=0:=h.jU (by rw[H];exact by refine⟨0,Oz w _,w.EZ,λa H n=>(h.Ki a H n).a6 ((show w.Dy _ from DO _ _ λ_=>rfl).kn _ _)⟩) n
lemma SC.CW.neg(h:w.CW u v' A B):w.CW u v' (-A) (-B):=by simpa only[neg_one_mul] using h.s5 (w.Hr.neg_mem w.Hr.one_mem)
lemma SC.Lvl.w3{H:w.KR}(h:w.Lvl u v' d) (O:w.CW u v' A (2*A))(P:w.CW u v' B ((-2)*B)) (c:w.CW u v' D D)(q:w.CW u v' E (-E))(Q:w.CW u v' H 0) (z:w.XC u v' d (A+B+D+E+H)):A=0∧B=0∧D=0∧E=0:=by
 have n:(2:w.KR)∈w.Hr:=by simp
 have o:(4:w.KR)∈w.Hr:=by convert w.Hr.add_mem n n using 1;norm_num
 have K:(8:w.KR)∈w.Hr:=by convert w.Hr.add_mem o o using 1;norm_num
 have e:=h.jU z ((((O.add P).add c).add q).add Q)
 rw[add_zero] at e
 have p:=h.zero (((((O.s5 n).add (P.s5 (w.Hr.neg_mem n))).add c).add q.neg).rewrite rfl (show 2*(2*A)+(-2)*(-2*B)+D+- -E=4*A+4*B+D+E by ring)) e
 have J:=h.zero (((((O.s5 o).add (P.s5 o)).add c).add q).rewrite rfl (show 4*(2*A)+4*(-2*B)+D+-E=8*A+(-8)*B+D+-E by ring)) p
 have L:=h.zero (((((O.s5 K).add (P.s5 (w.Hr.neg_mem K))).add c).add q.neg).rewrite rfl (show 8*(2*A)+(-8)*(-2*B)+D+- -E=16*A+16*B+D+E by ring)) J
 let a:=w.KR;let b:=L;have L:A=0:=by
  apply mul_left_cancel₀ (show(24:a)≠0 by norm_num)
  linear_combination 2*J-2*e+b-p
 have O:B=0:=by
  apply mul_left_cancel₀ (show(24:a)≠0 by norm_num)
  linear_combination 2*e-2*J+b-p
 rw[L,O] at e p
 refine⟨L,O,?_,?_⟩
 ·apply mul_left_cancel₀ (show(2:a)≠0 by norm_num)
  linear_combination e+p
 apply mul_left_cancel₀ (show(2:a)≠0 by norm_num)
 linear_combination p-e
def r3{K:Type}[Field K](p q:ue K):=(p.u-q.u)*(p.y-q.y)+(p.v-q.v)*(p.x-q.x)
def lH.diagonal{K:Type}[Field K](P:lH K):=P.e=0∧P.c=0∧P.g=0∧P.h=0
lemma lH.r3{K}[Field K]{P:lH K}{p q:ue K} (h:P.Af p)(H:P.Af q){x y:K}(n:x=p.x-q.x)(o:y=p.y-q.y):NY.Wv.r3 p q=(P.e+q.y*P.g)*(x*x)+(P.c+q.x*P.h)*(y*y)+(2*P.g)*(x*(x*y))+(2*P.h)*(y*(x*y))+(P.b+P.f+3*(q.x*P.g+q.y*P.h))*(x*y):=by
 rw[NY.Wv.r3,h.1,h.2,H.1,H.2,n,o]
 unfold lH.U lH.V
 ring
lemma SC.Lvl.diagonal{P:lH w.KR}{z z':ue w.KR} (h:w.Lvl u v' d)(Q:P.In w.Hr)(J:z'.In w.Hr) (n:P.Af z)(o:P.Af z')(hx:w.ev u=z.x-z'.x)(hy:w.ev v'=z.y-z'.y) (L:w.XC u v' d (r3 z z')):P.diagonal:=by
 rw[lH.r3 n o hx hy] at L
 let H:=w.Hr
 have K:(2:w.KR)∈w.Hr:=by simp
 have O:(3:w.KR)∈w.Hr:=by simp
 obtain⟨T,t,S,s⟩:(P.e+z'.y*P.g)=0∧(P.c+z'.x*P.h)=0∧(2*P.g)=0∧(2*P.h)=0:=by
  have x:w.CW u v' (w.ev u) (w.ev u):=SC.CW.dx h.hu
  have y:w.CW u v' (w.ev v') (-w.ev v'):=SC.CW.dy h.hv
  have z:w.CW u v' (w.ev u*w.ev v') 0:=((SC.CW.dx h.hu).mul (SC.CW.dy h.hv)).rewrite rfl (by ring)
  have n:=h.w3 (((x.mul x).s5 (H.add_mem Q.e (H.mul_mem J.y Q.g))).rewrite rfl (by ring)) (((y.mul y).s5 (H.add_mem Q.c (H.mul_mem J.x Q.h))).rewrite rfl (by ring)) (((x.mul z).s5 (H.mul_mem K Q.g)).rewrite rfl (by ring)) (((y.mul z).s5 (H.mul_mem K Q.h)).rewrite rfl (by ring)) ((z.s5 (H.add_mem (H.add_mem Q.b Q.f) (H.mul_mem O (H.add_mem (H.mul_mem J.x Q.g) (H.mul_mem J.y Q.h))))).rewrite rfl (by ring)) L
  have j:=h.iu.n3 h.hu
  have k:=h.iv.n3 h.hv
  exact⟨(mul_eq_zero.1 n.1).rr (mul_ne_zero j j),(mul_eq_zero.1 n.2.1).rr (mul_ne_zero k k),(mul_eq_zero.1 n.2.2.1).rr (mul_ne_zero j (mul_ne_zero j k)),(mul_eq_zero.1 n.2.2.2).rr (mul_ne_zero k (mul_ne_zero j k))⟩
 have g:=(mul_eq_zero.1 S).rl (by norm_num)
 have f:=(mul_eq_zero.1 s).rl (by norm_num)
 exact⟨by simpa only[g,mul_zero,add_zero] using T,by simpa only[f,mul_zero,add_zero] using t,g,f⟩
abbrev SC.Dy.YI(h:w.Dy g)(f:ι->Complex)(a:Real):=show w.iK (w.c0 a f) _ by
 refine⟨?_,rD (Sf _ _) (h.kn _ _)⟩
 let H:=dA (Sf w (w.c0 a (f-g))) (h.kn _ _)
 rwa[sub_add_cancel] at H
abbrev SC.Ed.l3(h:w.Ed C X Y F):=show(w.o0 Y).Lvl _ _ (F 1) by
 refine⟨h.ou,h.ov,h.iu,h.iv,h.ll.pos _ one_pos,?_,?_⟩
 ·intro a H
  rw[←h.l8 H.le]
  exact(h.O7.s3 a H.le).uz ((let b:=h.ll.pN.du Y;let c:=h.ll.pN.dv Y;let d:=cu C X;let e:=cv C X;⟨((b.YI d a).1.S8 _).p0 ((c.YI e a).1.C8 _),((b.YI d a).2.S8 _).p0 ((c.YI e a).2.C8 _)⟩))
 intro a H _
 rw[←h.l8 H.le]
 exact(h.Ki H.le).hi.o0 _
def V2 C M (X Y:ι->Complex):=vK C X Y (fu M X) (fv M X) (fu M Y) (fv M Y)
lemma SC.Du.eval(h:w.Du C M X Y F):w.ev (V2 C M X Y)=r3 (w.pt C M X) (w.pt C M Y):=by
 let u:=h.ll.bu.sub h.right.bu
 let v:=h.ll.bv.sub h.right.bv
 rw[V2,vK,(u.t3 h.e3.ov).P3 (v.t3 h.e3.ou),u.product h.e3.ov,v.product h.e3.ou,h.ll.bu.m1 h.right.bu,h.ll.bv.m1 h.right.bv,h.e3.ll.bu.m1 h.e3.right.bu,h.e3.ll.bv.m1 h.e3.right.bv]
 rfl
lemma lH.In.o0{P:lH w.KR}(h:P.In w.Hr)(x:ι->α):P.In (w.o0 x).Hr:=⟨SC.Ho h.a x,SC.Ho h.b x,SC.Ho h.c x,SC.Ho h.d x,SC.Ho h.e x,SC.Ho h.f x,SC.Ho h.g x,SC.Ho h.h x⟩
set_option maxHeartbeats 1500000 in
lemma SC.Du.diagonal(h:w.Du C M X Y F){P:lH w.KR} (p:P.In w.Hr)(H:P.Af (w.pt C M X))(n:P.Af (w.pt C M Y)):P.diagonal:=h.e3.l3.diagonal (w:=w.o0 Y) (P:=P) (z:=w.pt C M X) (z':=w.pt C M Y) (p.o0 Y) (h.right.Hr (va w Y)) H n ((h.e3.ll.bu.o0 Y).m1 (h.e3.right.bu.o0 Y)) ((h.e3.ll.bv.o0 Y).m1 (h.e3.right.bv.o0 Y)) (by
   refine⟨V2 C M X Y,((h.ll.bu.sub h.right.bu).t3 h.e3.ov).add ((h.ll.bv.sub h.right.bv).t3 h.e3.ou),h.eval,?_⟩
   intro a H n
   rw[←h.e3.l8 H.le]
   exact(h.p6.V7 H.le n).hi.o0 _)
lemma SC.Du.o0(h:w.Du C M X Y F)(e:(w.o0 x).Lo (Wv.jn X Y) 2 0):(w.o0 x).Du C M X Y F:=by
 have k:=(h.e3.Zo.o0 e).rH
 exact⟨h.ll.o0 k.p3.lo,h.right.o0 k.swap.p3.lo,e⟩
lemma SC.Qr.t7(h:w.Qr C M F X Y Z W) (e:w.Du C M T U F)(L:(w.o0 (f9 X Y Z W)).Lo (Wv.jn T U) 2 0) {P:lH w.KR}(f:w.Fit C M X Y Z W P):P.Af (w.pt C M T)∧P.Af (w.pt C M U):=by
 have k:=(e.e3.Zo.o0 L).rH
 exact⟨(show w.Qt C M F X Y Z W T from⟨h,e.ll,k.p3.lo⟩).p8 f,(show w.Qt C M F X Y Z W U from⟨h,e.right,k.swap.p3.lo⟩).p8 f⟩
def vu(f g h k l m:ι->Complex):=(f-g)*(m-l)-(h-g)*(k-l)
def SC.zX(w:SC ι) C M (X Y Z:ι->Complex):=w.S0 (vu (fu M X) (fu M Y) (fu M Z) (cu C X) (cu C Y) (cu C Z))∧w.S0 (vu (fv M X) (fv M Y) (fv M Z) (cv C X) (cv C Y) (cv C Z))
lemma SC.S0.b7(h:v.S0 (f∘p))(gl:v.L0 w p):w.S0 f:=(sW w f).rr λe=>h.n5 (e.l0 gl)
lemma SC.zX.b7(h:v.zX (C∘p) (M∘p) (X∘p) (Y∘p) (Z∘p)) (gl:v.L0 w p):w.zX C M X Y Z:=⟨SC.S0.b7 (f:=vu (fu M X) (fu M Y) (fu M Z) (cu C X) (cu C Y) (cu C Z)) h.1 gl,SC.S0.b7 (f:=vu (fv M X) (fv M Y) (fv M Z) (cv C X) (cv C Y) (cv C Z)) h.2 gl⟩
lemma DZ(F:w.O f 0)(G:w.O g 0)(H:w.O h 0)(K:w.O k 0) (L:w.O l 0)(n:w.O m 0)(E:w.ev f=A+B*w.ev k) (p:w.ev g=A+B*w.ev l)(e:w.ev h=A+B*w.ev m):w.S0 (vu f g h k l m):=by
 apply(((F.sub G).t3 (n.sub L)).eq ((H.sub G).t3 (K.sub L))).1
 rw[(F.sub G).product (n.sub L),(H.sub G).product (K.sub L),F.m1 G,n.m1 L,H.m1 G,K.m1 L,E,p,e]
 ring
lemma lH.diagonal.Smp{K:Type}[Field K]{P:lH K}{z:ue K} (d:P.diagonal)(e:P.Af z):z.u=P.a+P.b*z.x∧z.v=P.d+P.f*z.y:=by simpa[lH.Af,lH.U,lH.V,d.1,d.2.1,d.2.2.1,d.2.2.2,zero_mul,mul_zero,add_zero,zero_add] using e
lemma SC.Fit.JN{P:lH w.KR}(h:w.Fit C M X Y Z W P) (k:w.Qr C M F X Y Z W)(H:P.diagonal):w.zX C M X Y Z:=by
 obtain⟨a,b⟩:=H.Smp h.o2
 obtain⟨c,d⟩:=H.Smp h.T4
 obtain⟨e,f⟩:=H.Smp h.T7
 exact⟨DZ k.o2.bu k.T4.bu k.T7.bu k.o2.wL.bu k.T4.wL.bu k.T7.wL.bu a c e,DZ k.o2.bv k.T4.bv k.T7.bv k.o2.wL.bv k.T4.wL.bv k.T7.wL.bv b d f⟩
set_option maxHeartbeats 1500000 in
lemma SC.Qr.F8(h:w.Qr C M F X Y Z W) (e:w.Du C M T U F)(L:(w.o0 (f9 X Y Z W)).Lo (Wv.jn T U) 2 0):w.zX C M X Y Z:=by
 let⟨P,H⟩:=h.Gf
 let⟨n,u⟩:=h.t7 e L H
 apply H.JN h
 exact(e.o0 L).diagonal (w:=w.o0 _) (P:=P) H.f2 n u
lemma SC.Qr.JN(h:w.Qr C M F X Y Z W):w.zX C M X Y Z:=by
 let⟨S,v,p,T,U,gl,H,L⟩:∃(S:Type)(v:SC S)(p:S->ι)(T U:S->Complex),v.L0 w p/\v.Du (C∘p) (M∘p) T U F∧(v.o0 p).Lo (Wv.jn T U) 2 0:=by
  obtain⟨S,v,p,q,gl,o,L⟩:=h.o2.Zo
  obtain⟨τ,l,t,r,n,J,s⟩:=o.Zo
  have K:=L.l0 (n.ll.o0 p)
  have H:=s.lV n.ll (Wv.jn p (X∘q))
  change(l.o0 _).Lo (X∘q∘r) 1 0 at H
  rw[oj] at H
  have j:=K.C2 H
  norm_num at j
  exact⟨τ,l,p∘t,X∘q∘t,X∘q∘r,gl.ll.comp n.ll,⟨o.l0 n.ll,J,j.F5⟩,j⟩
 exact((h.l0 gl).F8 H (L.lV gl (f9 X Y Z W))).b7 gl
lemma SC.Th.JN(h:w.Th C X Y Z F) (H:w.AR C M X F)(J:w.AR C M Y F)(K:w.AR C M Z F):w.zX C M X Y Z:=by
 obtain⟨I,v,p,q,gl,o,L⟩:=H.Zo
 have T:=(h.xL.l0 gl.ll).C2 (L.lV gl.ll _)
 norm_num at T
 have n:v.Qr (C∘p) (M∘p) F (X∘p) (Y∘p) (Z∘p) (X∘q):=⟨H.l0 gl.ll,J.l0 gl.ll,K.l0 gl.ll,o,T⟩
 exact n.JN.b7 gl.ll
end
section
variable{M:ι->AF}
variable{A B S:ι->Finset Complex}{U V:ι->Finset α}
def SC.Ae(w:SC ι)(U:ι->Finset α)(d a:Real):=∀r<a,∀ᶠ i in w.F,w.aJ d r i<=#(U i)
abbrev SC.WM(w:SC ι)(U:ι->Finset α):=w.Ae U 1 0
lemma SC.Ae.l0(h:w.Ae U d a)(gl:v.L0 w p):v.Ae (U∘p) d a:=by
 intro r H
 filter_upwards[gl.l5.e (h r H)] with i P
 rw[gl.aJ]
 exact P
lemma SC.Ae.up(h:w.Ae U d a)(H:∀ᶠ i in w.F,U i⊆V i):w.Ae V d a:=by
 intro r o
 filter_upwards[H,h _ o] with i p n
 exact n.t (nC.2 (Fc p))
abbrev SC.Ae.Pck(h:w.Ae U d a):=smp h
lemma SC.Ae.nonempty(h:w.Ae U d a):∀ᶠ i in w.F,(U i).Nonempty:=by
 filter_upwards[h (a-1) (by linarith)] with i H
 exact fC.1 (tP.1 ((ay ..).te H))
abbrev SC.Ae.p0(h:w.Ae U d a){V:ι->Finset β}(e:w.Ae V b c):=show w.Ae _ (d+b) (a+c) by
 intro r H
 let t:=(a+c-r)/2
 filter_upwards[h (a-t) (by unfold t;linarith),e (c-t) (by unfold t;linarith)] with i T J
 rw[show r=a-t+(c-t) by unfold t;ring,Ym,FC,nc]
 exact mul_le_mul T J (ay ..).le (by simp)
lemma SC.Ae.s5(h:w.Ae U d a) c (e:∀ᶠ i in w.F,(#(U i):Real)<=c*#(V i)):w.Ae V d a:=by
 intro r u
 let⟨b,n,H⟩:=exists_between u
 filter_upwards[h _ H,w.S5 d n (|c|+1),e] with i p o v
 apply le_of_mul_le_mul_left _ (show 0< |c|+1 by grind)
 exact o.le.trans (p.t (v.t (mul_le_mul_of_nonneg_right ((le_abs_self c).t (by linarith)) (by simp))))
lemma SC.Lo.r0(h:w.Lo x d a)(D:∀ᶠ i in w.F,x i∈U i)(H:w.Dy U):w.Ae U d a:=by
 let⟨s,T,g⟩:=H
 intro r o
 filter_upwards[T,h _ o _ (iM T D)] with i t n
 refine n.t (nC.2 (Fc ?_))
 intro u S
 obtain⟨j,⟨H,J⟩,rfl⟩:=MB.1 S
 rw[g _ t _ J.1 H]
 exact J.2
lemma SC.PH.S3(h:w.PH C)(n:∀ᶠ i in w.F,X i∈(C i).points) (L:w.Lo X 1 0)(u:w.O (cu C X) 0)(v:w.O (cv C X) 0):∃F,w.Pp C X F:=by
 choose! F hf using λa (H:0<=a)=>(UW u v H).s3
 exact⟨F,h,n,L,u,v,hf⟩
structure SC.GS(w:SC ι)(C:ι->Pu)(S:ι->Finset Complex)(F:Real->Real):Prop where
 s3:w.WM S
 sub:∀ᶠ i in w.F,S i⊆(C i).points
 l5:∀{I:Type}{v:SC I}{p:I->ι}{T:I->Complex},v.L0 w p-> (∀i,T i∈S (p i))->(v.o0 p).Lo T 1 0->(v.o0 p).Wd (C∘p) T F
lemma SC.GS.P6(h:w.GS C S F)(e:∀i,A i⊆S i)(H:w.WM A):w.GS C A F:=⟨H,h.sub.m λi g=>(e i).t g,λgl n=>h.l5 gl (λi=>e _ (n i))⟩
lemma SC.GS.l0(h:w.GS C S F)(gl:v.L0 w p):v.GS (C∘p) (S∘p) F:=by
 refine⟨h.s3.l0 gl,gl.l5.e h.sub,?_⟩
 intro τ l u T n J L
 have o:=h.l5 (gl.comp n) J (L.lV n p)
 have H:=ABS l u p
 have D:=o.o0 (x:=u) (by rwa[H])
 rwa[H] at D
lemma SC.PK.map{T:I->Finset ι}(h:v.PK w p T)(X:ι->Complex) (e:w.Wd C X F):v.GS (C∘p) (λi=>(T i).image X) F:=by
 refine⟨h.m9 _ e.f4,?_,?_⟩
 ·filter_upwards[h.h4 _ e.Lv] with i t
  intro x K
  obtain⟨j,J,rfl⟩:=Fi.1 K
  rw[Fa,e.pN.f2 ((w.M1 _ _).1 (h.sJ _ J))]
  exact t J
 intro τ l u Y D O L
 choose q o n using λi=>Fi.1 (O i)
 have H:=h.p5 D
 have gl:=H.iZa (q:=q) o
 have S:C∘p∘u=C∘q:=e.pN.f2.eq ⟨H.l0,gl,λi=>(w.M1 _ _).1 (H.sJ i (o i))⟩
 rw[uN,S,←show X∘q=Y from funext n]
 exact(e.l0 gl).o0 (by rw[show X∘q=Y from funext n];exact L)
lemma SC.Wd.shl(h:w.Wd C X F)(n:w.Kj A)(o:∀ᶠ i in w.F,X i∈A i):∃(I:Type)(v:SC I)(p:I->ι)(S:I->Finset Complex),v.L0 w p∧v.GS (C∘p) S F∧∀i,S i⊆A (p i):=by
 let⟨I,v,p,T,g⟩:=zU w
 let e:=g.map X h
 let S i:=(T i).image X∩A (p i)
 refine⟨I,v,p,S,g.l0,e.P6 (λ_=>FL) ?_,λ_=>fR⟩
 apply e.s3.up
 filter_upwards[g.h4 _ o] with i t
 intro z H
 refine fi.2 ⟨H,?_⟩
 obtain⟨j,J,rfl⟩:=Fi.1 H
 rw[n ((w.M1 ..).1 (g.sJ i J))]
 exact t J
end
end
section
open NY.Sw NY.Sw.oo
variable{P A S T:Finset Complex}{D:Finset Real}{x y:Complex}{r:Real}
variable{n C L K m:Nat}
def Eg(S:Finset Complex) r:=(S×ˢ S).filter λz=>‖z.1-z.2‖=r
lemma Mg{a}:a∈Eg S r↔(a.1∈S∧a.2∈S)∧‖a.1-a.2‖=r:=by simp[Eg,Fm,Fp]
def TO D L m S:=∑r∈D,min (m^2) (L*#(Eg S r))
def sY L m(S:Finset Complex) x:=S.filter λy=>L*#(Eg S ‖x-y‖)< m^2
structure RH(A S:Finset Complex)(K L:Nat):Prop where
 sub:S⊆A
 s3:K*#A<=K*#S+#A d1:∀x∈S,K*#(sY L #A S x)<=#A
lemma Prn(f:∀x∈A,∀y∈A,‖x-y‖∈D)
  (d:#D<=L)(l:0<L)(k:0<K):∃S,RH A S K (K*K*L):=by
 by_cases T:#A=0
 ·rw[FZ.1 T]
  exact⟨∅,⟨Subset.rfl,by simp,by simp⟩⟩
 let a:=K*L
 let b:=K*K*L
 let t (U:Finset Complex):=a*#A*#U+(#D*#A^2-TO D b #A U)
 let⟨S,s,h⟩:=A.powerset.mi t ⟨A,FW.2 (Subset.rfl)⟩
 let s:=FW.1 s
 let H (U):TO D b #A U<=#D*#A^2:=let n:=#A;by
  have e:#D*n^2=∑ _∈D,n^2:=by rw[FN,smul_eq_mul]
  rw[e]
  exact Fs (λr _=>min_le_left (n^2) (b*#(Eg U r)))
 refine⟨S,s,?_,?_⟩
 ·let e:=h A (FW.2 (Subset.rfl))
  let c:a*#A*#A<=a*#A*#S+L*#A^2:=(NR ..).t (e.t (NA
    ((NB ..).t (Nl _ d)) _))
  apply No _ (nP l (nZ T))
  unfold a at c
  convert c using 1<;>ring
 intro x X
 let e:=h (S.erase x) (FW.2 ((es x S).t s))
 let g:=(let n:=#A;let p:∀a∈S,∀b∈S,‖a-b‖∈D:=(λ_ i _ j=>f _ (s i) _ (s j));show TO D b n (S.erase x)+b*#(sY b n S x)<=TO D b n S by
  have e:∑r∈D,#((sY b n S x).filter λy=>‖x-y‖=r)=#(sY b n S x):=Fe _ D (λy=>‖x-y‖) |>.trans
    (congrArg ir (FO λy Y=>p _ X _ (Fm.1 Y).1))
  rw[←e,TO,TO,fm,←Fd]
  apply Fs
  intro r _
  have c:=Nm b (show #(Eg (S.erase x) r)+#(S.filter λy=>‖x-y‖=r)<=#(Eg S r) by
   let B:=(S.filter λy=>‖x-y‖=r).image (Prod.mk x)
   let H:#B=#(S.filter λy=>‖x-y‖=r):=FI _ λ_ _ e=>congrArg Ps e
   let d:Disjoint (Eg (S.erase x) r) B:=by
    refine FD.2 ?_
    intro z Z h
    obtain⟨y,_,rfl⟩:=Fi.1 h
    exact FJ x _ (Mg.1 Z).1.1
   rw[←H,←fD d]
   apply Fc
   intro z Z
   rcases fU.1 Z with h|h
   ·let⟨⟨a,b⟩,H⟩:=Mg.1 h
    exact Mg.2 ⟨⟨oe a,oe b⟩,H⟩
   obtain⟨y,Y,rfl⟩:=Fi.1 h
   exact Mg.2 ⟨⟨X,(Fm.1 Y).1⟩,(Fm.1 Y).2⟩)
  rw[mul_add] at c
  by_cases h:b*#(Eg S r)<n^2
  ·rw[min_eq_right h.le]
   exact(Na (min_le_right ..) (Nm _
    (Fc (ff _ (Ff _ _))))).t c
  have z:((sY b n S x).filter λy=>‖x-y‖=r)=∅:=by
   apply Fq
   intro y Y
   obtain⟨Y,f⟩:=Fm.1 Y
   have H:=(Fm.1 Y).2
   rw[f] at H
   exact h H
  rw[z,cE,mul_zero,add_zero,min_eq_left (le_of_not_gt h)]
  exact min_le_left ..)
 unfold t at e
 rw[cm X,mB,Nat.mul_one] at e
 let M:=Nr (a*#A) (fC.2 ⟨x,X⟩)
 let c:b*#(sY b #A S x)<=a*#A:=by
  have:=H S
  have:=H (S.erase x)
  omega
 apply No _ (nP k l)
 unfold a b at c
 rw[←mul_assoc,mul_right_comm K L K]
 exact c
lemma uE(h:SP P D n C)(X:A⊆P)(H:0<n)(k:0<K):∃S,RH A S K (K*K*((C+1)*n)):=Prn (D:=D) (λ_ a _ b=>h.basic.c5 _ (X a) _ (X b)) (h.s6.t (Nl _ (NC C))) (by bound) k
def pr(S:Finset Complex) x:=(S×ˢ (S×ˢ S)).filter λp=>‖x-p.1‖=‖p.2.1-p.2.2‖
lemma kr S x:#(pr S x)=∑y∈S,#(Eg S ‖x-y‖):=by
 simp only[pr,Eg,fF,fP]
 simp_rw [eq_comm (a:=‖x-_‖)]
lemma RH.m9(h:RH A S 4 L)(X:x∈S):#A^3<=2*L*#(pr S x):=by
 let U:=S \ sY L #A S x
 let hu:#U+#(sY L #A S x)=#S:=fa (Ff ..)
 have e:#U*#A^2<=L*#(pr S x):=by
  rw[kr,fm]
  calc _=∑ _∈U,#A^2:=by rw[FN,smul_eq_mul]
   _<=∑y∈U,L*#(Eg S ‖x-y‖):=by
    apply Fs
    intro y Y
    obtain⟨Y,e⟩:=mem_sdiff.1 Y
    exact le_of_not_gt λH=>e (Fm.2 ⟨Y,H⟩)
   _<=_:=sL fS λ_ _ _=>Nz _
 calc _=#A*#A^2:=by ring
  _<=2*#U*#A^2:=Nl _ (by have:=h.s3;have:=h.d1 x X;omega)
  _<=_:=by rw[mul_assoc,mul_assoc];exact Nm _ e
end
section
variable{ι κ α β γ τ:Type}
variable{w:SC ι}{v:SC κ}{x:ι->α}{y:ι->β}{z:ι->γ} {i j k:ι}{s t:Set ι}{d a e b r c:Real}
variable{p q:κ->ι}{X Y Z W:ι->Complex}
variable{f g h k l m:ι->Complex}{F G:Real->Real}{C:ι->Pu}
variable{M:ι->AF}
variable{A B S:ι->Finset Complex}{U V:ι->Finset α}
open NY.Sw NY.Sw.oo
variable{P:ι->Finset Complex}{T R₁ R₂:ι->Complex}
structure SC.CY(w:SC ι)(C:ι->Pu)(S:ι->Finset Complex)(F:Real->Real)
:Prop extends w.GS C S F where
 RWS:∀a<0,∀ᶠ i in w.F,∀x∈S i,w.aJ 2 a i<=#(pr (S i) x)
lemma SC.CY.l0(h:w.CY C S F)(e:v.L0 w p):v.CY (C∘p) (S∘p) F:=by
 refine⟨h.toGS.l0 e,?_⟩
 intro a H
 filter_upwards[e.l5.e (h.RWS a H)] with i P
 rw[e.aJ]
 exact P
lemma SC.GS.Trm(h:w.GS C A F)(o:w.Mk (YP C)):∃S,(∀i,S i⊆A i)∧w.CY C S F:=by
 let⟨_,_,c,b,D,_,g⟩:=o
 let L (i):=4*4*((c+1)*w.n i)
 let e (i):∃T⊆A i,SP _ (D i) (w.n i) c->A i⊆(C i).points->0<w.n i->NY.Wv.RH (A i) T 4 (L i):=by
  by_cases z:SP (C i).points (D i) (w.n i) c∧A i⊆(C i).points∧0<w.n i
  ·let⟨T,H⟩:=uE z.1 z.2.1 z.2.2 (by decide:0<4)
   exact⟨T,H.sub,λ_ _ _=>H⟩
  exact⟨∅,eS _,λa b c=>(z ⟨a,b,c⟩).elim⟩
 choose S hs O using e
 let J:∀ᶠ i in w.F,NY.Wv.RH (A i) (S i) 4 (L i):=by
  filter_upwards[g,h.sub,w.np] with i p u K
  exact O i p.1 u K
 refine⟨S,hs,h.P6 hs (h.s3.s5 2 ?_),?_⟩
 ·filter_upwards[J] with i p
  have:=p.s3
  exact_mod_cast(by omega)
 intro a ha
 let k:=2*(4*4*(c+1))
 filter_upwards[J,(by
  filter_upwards[h.s3 (a/4) (by linarith),w.S5 3 (show a<a/4+a/4+a/4 by linarith) k,w.np] with i p H o
  calc
   _=(k:Real)*w.aJ 3 a i:=by
    rw[mul_assoc,←WE o,Vy,zero_add,show(1:Real)+2=3 by norm_num]
   _<=_:=H.le
   _=w.aJ 1 (a/4) i^3:=by
    rw[pow_succ,sq,Vy,Vy,show(1:Real)+1+1=3 by norm_num]
   _<=_:=pow_le_pow_left₀ (ay _ _ _ _).le p _:∀ᶠ i in w.F,(k:Real)*(w.n i)*w.aJ 2 a i<=(#(A i):Real)^3),w.np] with i p o K x X
 let H:=nC (α:=Real)|>.mpr (p.m9 X)
 rw[tw,nc] at H
 have l:(2*L i:Nat)=k*w.n i:=by unfold L k;ring
 rw[l,nc] at H
 exact le_of_mul_le_mul_left (o.t H) (by unfold k;positivity)
lemma SC.Mk.s0(h:w.Mk P)(n:w.Kj X)(o:∀ᶠ i in w.F,Y i∈P i) (u:∀ᶠ i in w.F,Z i∈P i)(H:∀ᶠ i in w.F,W i∈P i) (e:gD X Y=gD Z W)(m:w.Lo (Wv.jn Y (Wv.jn Z W)) 2 0):w.eH P Y Z:=by
 have D:w.RA W (Wv.jn Y Z):=by
  refine(h.pA H Z).trans ((rR _ _ _).p0 ?_)
  rw[←e]
  exact(rdD w X Y).trans (SC.RA.p0 (n.dep.s3.hi.o0 _) (LR _ _ _))
 exact⟨h,o,u,m.uz ((LR _ _ _).p0 ((rR _ _ _).p0 D))⟩
lemma SC.CY.Bm(h:w.CY C S F)(e:w.Mk (YP C)) (K:∀ᶠ i in w.F,X i∈S i):∃(κ:Type)(v:SC κ)(p:κ->ι)(Y Z W:κ->Complex),v.L0 w p∧(∀i,Y i∈S (p i))∧(∀i,Z i∈S (p i))∧(∀i,W i∈S (p i))∧gD (X∘p) Y=gD Z W∧(v.o0 p).Lo Y 1 0∧(v.o0 p).Lo Z 1 0∧(v.o0 p).Lo W 1 0:=by
 let H:w.Ae _ 2 0:=by
  intro a H
  filter_upwards[h.RWS _ H,K] with i P U
  exact P _ U
 let⟨κ,v,p,q,G,u,L⟩:=H.Pck
 let Y:=λj=>(q j).1
 let Z:=λj=>(q j).2.1
 let W:=λj=>(q j).2.2
 let s (j):=Fp.1 (Fm.1 (u j)).1
 let D (j):Y j∈S (p j):=(s j).1
 let J (j):Z j∈S (p j):=(Fp.1 (s j).2).1
 let Q (j):W j∈S (p j):=(Fp.1 (s j).2).2
 let o:=funext λj=>(Fm.1 (u j)).2
 let n:=G.l5.e h.sub
 refine⟨κ,v,p,Y,Z,W,G,D,J,Q,o,?_⟩
 let b:=((e.l0 G).o0 p);let c:(v.o0 p).Kj _:=λ_ _ g=>congrArg X (Oe.1 g).2;let d:=n.m λi P=>P (D i);let f:=n.m λi P=>P (J i);let k:=n.m λi P=>P (Q i)
 have D:=b.s0 c d f k o L
 have l:=Sf (v.o0 p) (Wv.jn Y (Wv.jn W Z))
 have J:=b.s0 c d k f (o.t (GW Z W)) (L.uz (l.fst.p0 (l.snd.snd.p0 l.snd.fst)))
 exact⟨D.p3.lo,D.swap.p3.lo,J.swap.p3.lo⟩
lemma SC.GS.A5(h:w.GS C S F)(e:w.Mk (YP C)):∃(κ:Type)(v:SC κ)(p:κ->ι)(X Y:κ->Complex),v.L0 w p∧(∀i,X i∈S (p i))∧(∀i,Y i∈S (p i))∧(v.o0 p).Ed (C∘p) X Y F:=by
 have o:=h.s3.p0 h.s3
 norm_num at o
 let⟨κ,v,p,q,g,u,L⟩:=o.Pck
 let X:=λj=>(q j).1
 let Y:=λj=>(q j).2
 let H (j):X j∈S (p j):=(Fp.1 (u j)).1
 let n (j):Y j∈S (p j):=(Fp.1 (u j)).2
 let D:=g.l5.e h.sub
 let f:(v.o0 p).eH _ X Y:=⟨(e.l0 g).o0 p,D.m λi hi=>hi (H i),D.m (λi hi=>hi (n i)),L⟩
 exact⟨κ,v,p,X,Y,g,H,n,h.l5 g H f.p3.lo,h.l5 g n f.swap.p3.lo,L⟩
abbrev RAT C M(X Y:ι->Complex):=(fu M X-fu M Y)/(cu C X-cu C Y)
abbrev rtV C M(X Y:ι->Complex):=(fv M X-fv M Y)/(cv C X-cv C Y)
def XU C M(X Y Z:ι->Complex):=(fu M Z-fu M Y)-RAT C M X Y*(cu C Z-cu C Y)
def XV C M(X Y Z:ι->Complex):=(fv M Z-fv M Y)-rtV C M X Y*(cv C Z-cv C Y)
def SC.Cy(w:SC ι) C M(X Y Z:ι->Complex):=w.S0 (XU C M X Y Z)∧w.S0 (XV C M X Y Z)
lemma SC.I.Err(p:w.I (k-l) 0)(s:w.S0 (vu f g h k l m)):w.S0 ((h-g)-(f-g)/(k-l)*(m-l)):=by
 apply SC.S0.c9 (n:=k-l) _ p
 apply s.neg.c1
 filter_upwards[p.ne] with i H
 simp only[vu,Pi.neg_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply] at H⊢
 field_simp
 ring
lemma SC.Wd.F8(h:w.Wd C X F)(q:w.Dy f)(d:w.Dy g) (o:w.O f 0)(Q:w.O g 0)(D:w.Dy l)(P:w.Dy k)(U:w.O l 0)(V:w.O k 0) (H:w.S0 (f*(k-cv C X)+g*(l-cu C X))):w.S0 f∧w.S0 g:=by
 rcases sW w f with p|p
 ·have s:=H.sub (p.mul (V.sub h.bv))
  rw[add_sub_cancel_left] at s
  have u:=(h.SEP D).neg
  rw[neg_sub] at u
  exact⟨p,s.c9 u⟩
 rcases sW w g with G|G
 ·have s:=H.sub (G.mul (U.sub h.bu))
  rw[add_sub_cancel_right] at s
  have v:=(h.spv P).neg
  rw[neg_sub] at v
  exact⟨s.c9 v,G⟩
 exact False.elim (H.n5 (by
  have n:=h.AE D P q (d.op d λa _=>-a) p G.neg o Q.neg
  apply n.c1
  exact Eventually.of_forall λi=>by simp[Pi.mul_apply,Pi.add_apply];ring))
structure SC.Tap(w:SC ι)(C:ι->Pu)(M:ι->AF)(S:ι->Finset Complex):Prop where
 a2:∀ᶠ i in w.F,(M i).vM (C i) (w.R (-1) i)
 Lv:∀ᶠ i in w.F,S i⊆(M i).Lv
 s3:∀ᶠ i in w.F,∀x∈S i,‖(M i).u x‖<=1∧‖(M i).v x‖<=1
lemma SC.Tap.l0(t:w.Tap C M S)(e:v.L0 w p):v.Tap (C∘p) (M∘p) (S∘p):=by
 refine⟨?_,e.l5.e t.Lv,e.l5.e t.s3⟩
 filter_upwards[e.l5.e t.a2] with i h
 rw[e.R];exact h
lemma SC.Tap.bound(t:w.Tap C M S)(H:∀ᶠ i in w.F,X i∈S i):w.O (fu M X) 0∧w.O (fv M X) 0:=⟨Of ((t.s3.and H).m λ_ h=>(h.1 _ h.2).1),Of ((t.s3.and H).m λ_ h=>(h.1 _ h.2).2)⟩
lemma SC.Tap.ACT(t:w.Tap C M S)(x:w.Wd C X F) (H:∀ᶠ i in w.F,X i∈S i)(n:w.Kj M):w.AR C M X F:=⟨x,n,t.a2,(t.Lv.and H).m λ_ h=>h.1 h.2,(t.bound H).1,(t.bound H).2⟩
def rmD C M(X Y T Z:ι->Complex):=(XU C M X Y T-XU C M X Y Z)*(cv C T-cv C Z)+(XV C M X Y T-XV C M X Y Z)*(cu C T-cu C Z)
lemma rDe C M(X Y T Z:ι->Complex):rmD C M X Y T Z=V2 C M T Z-(RAT C M X Y+rtV C M X Y)*cd C T Z:=by
 unfold rmD XU XV V2 vK cd
 ring
lemma SC.Tap.rk(t:w.Tap C M S)(H:∀ᶠ i in w.F,X i∈S i) (n:∀ᶠ i in w.F,Y i∈S i):w.S0 (V2 C M X Y-λi=>(M i).d (gD X Y i)):=by
 refine SC.O.s6 (a:=-1) (OO ?_) (by simp)
 filter_upwards[t.a2,t.Lv,H,n] with i h L u v
 exact h _ (L u) _ (L v)
lemma SC.PH.e6(h:w.PH C)(n:∀ᶠ i in w.F,X i∈(C i).points) (o:∀ᶠ i in w.F,Y i∈(C i).points):cd C X Y=ᶠ[w.F](λi=>(C i).vO (gD X Y i)):=by
 filter_upwards[n,o,h.g0] with i p J H
 exact H _ p _ J
lemma SC.Tap.sJ(t:w.Tap C M S)(c:w.PH C) (s:∀ᶠ i in w.F,S i⊆(C i).points) (L:∀ᶠ i in w.F,T i∈S i)(O:∀ᶠ i in w.F,Z i∈S i) (u:∀ᶠ i in w.F,R₁ i∈S i)(D:∀ᶠ i in w.F,R₂ i∈S i) (J:gD T Z=gD R₁ R₂)(X Y:ι->Complex):w.S0 (rmD C M X Y T Z-rmD C M X Y R₁ R₂):=by
 have o (U:ι->Complex)(e:∀ᶠ i in w.F,U i∈S i):∀ᶠ i in w.F,U i∈(C i).points:=(s.and e).m λ_ h=>h.1 h.2
 have H:=c.e6 (o _ L) (o _ O)
 have n:=c.e6 (o _ u) (o _ D)
 rw[J] at H
 have K:=(t.rk L O).sub (t.rk u D)
 rw[J,sub_sub_sub_cancel_right] at K
 rw[rDe,rDe]
 apply K.c1
 filter_upwards[H.trans n.symm] with i p
 simp only[Pi.sub_apply,Pi.mul_apply,p,sub_sub_sub_cancel_right]
lemma SC.Cy.r8(h:w.Cy C M X Y Z)(p:w.Wd C Z F) (u:w.O (cu C T) 0)(v:w.O (cv C T) 0)(n:w.S0 (rmD C M X Y T Z)) (d:w.Dy (XU C M X Y T))(D:w.Dy (XV C M X Y T)) (o:w.O (XU C M X Y T) 0)(P:w.O (XV C M X Y T) 0) (q:w.Dy (cu C T))(Q:w.Dy (cv C T)):w.Cy C M X Y T:=by
 refine p.F8 d D o P q Q u v ?_
 have H:=n.add ((h.1.mul (v.sub p.bv)).add (h.2.mul (u.sub p.bu)))
 unfold rmD at H
 apply H.c1
 exact Eventually.of_forall λi=>by simp;ring
section
variable{X₀ Y₀ T₀:κ->Complex}{r':SC τ}{u:τ->κ}{Z₀:τ->Complex}
structure SC.UR(v:SC κ)(w:SC ι)(p:κ->ι)(C:ι->Pu) (M:ι->AF)(S:ι->Finset Complex)(X₀ Y₀:κ->Complex)(F:Real->Real):Prop where
 COR:w.CY C S F
 tap:w.Tap C M S
 bC:w.Mk (YP C)
 l0:v.L0 w p
 lx:∀i,X₀ i∈S (p i)
 ly:∀i,Y₀ i∈S (p i)
 xy:(v.o0 p).Ed (C∘p) X₀ Y₀ F
lemma SC.Tap.o0(h:w.Tap C M S)(x:ι->α):(w.o0 x).Tap C M S:=⟨h.a2,h.Lv,h.s3⟩
lemma SC.UR.f8(h:v.UR w p C M S X₀ Y₀ F) (g:r'.L0 v u)(J:∀i,Z₀ i∈S (p (u i)))(L:(r'.o0 u).Lo Z₀ 1 0):r'.Cy (C∘p∘u) (M∘p∘u) (X₀∘u) (Y₀∘u) Z₀:=by
 have D:=h.l0.comp g
 have n:=h.xy.l0 (g.o0 p)
 have H:=h.COR.l5 D J (L.lV g p)
 have K:((r'.o0 (p∘u)).o0 (Wv.jn (X₀∘u) (Y₀∘u))).Lo Z₀ 1 0:=by
  rw[←oj]
  exact L.lV g (Wv.jn p (Wv.jn X₀ Y₀))
 have O:(r'.o0 (p∘u)).Th (C∘p∘u) (X₀∘u) (Y₀∘u) Z₀ F:=⟨n,H,K⟩
 have t:=(h.tap.l0 D).o0 (p∘u)
 have o:(r'.o0 (p∘u)).Kj (M∘p∘u):=λ_ _ e=>congrArg M (Oe.1 e).2
 exact let a:=(O.JN (t.ACT n.ll (Eventually.of_forall (λi=>h.lx (u i))) o) (t.ACT n.right (Eventually.of_forall (λi=>h.ly (u i))) o) (t.ACT H (Eventually.of_forall J) o));⟨n.iu.Err a.1,n.iv.Err a.2⟩
lemma QE(o:w.O f 0)(H:w.O g 0)(p:w.O h 0)(_ok:w.O k 0) (P:w.O l 0)(q:w.O m 0)(i:w.I (k-l) 0):w.O ((h-g)-(f-g)/(k-l)*(m-l)) 0:=(p.sub H).sub (((o.sub H).qB i).t3 (q.sub P))
lemma rX(w:SC ι) x(f:α->β):(w.o0 x).Dy (f∘x):=DO _ _ λe=>congrArg f (Oe.1 e).2
lemma Gz{A B C:ι->Complex} (H:w.S0 (f-A-B*(k-C)))(o:w.S0 (g-A-B*(l-C))) (D:w.S0 (h-A-B*(m-C)))(e:f=ᶠ[w.F] 0)(E:g=ᶠ[w.F] 0) (p:w.I (k-l) 0)(P:w.O k 0)(q:w.O m 0):w.S0 h:=by
 have J:w.S0 B:=by
  refine SC.S0.c9 (n:=k-l) ?_ p
  apply(o.sub H).c1
  filter_upwards[e,E] with i p K
  simp[Pi.mul_apply,p,K]
  ring
 apply((D.sub H).add (J.mul (q.sub P))).c1
 filter_upwards[e] with i p
 simp only[Pi.mul_apply,Pi.add_apply,Pi.sub_apply,p,Pi.zero_apply]
 ring
structure SC.BM(w:SC ι)(C:ι->Pu)(S:ι->Finset Complex)(X:ι->Complex):Prop where
 Lv:∀ᶠ i in w.F,X i∈S i
 bu:w.O (cu C X) 0
 bv:w.O (cv C X) 0
def Hz(w:SC ι) M X:=fu M X=ᶠ[w.F] 0∧fv M X=ᶠ[w.F] 0
lemma SC.UR.p3(s:v.UR w p C M S X₀ Y₀ F)(e:w.BM C S T):v.Cy (C∘p) (M∘p) X₀ Y₀ (T∘p):=(let a:=T∘p;let b:=s.l0.l5.e e.Lv;let c:=e.bu.l0 s.l0;let d:=e.bv.l0 s.l0;by
  let A:=C∘p
  let B:=M∘p
  let E:v.O (XU (C∘p) (M∘p) X₀ Y₀ a) 0∧v.O (XV (C∘p) (M∘p) X₀ Y₀ a) 0:=by
   have t:=s.tap.l0 s.l0
   have H:=t.bound (X:=X₀) (Eventually.of_forall s.lx)
   have n:=t.bound (X:=Y₀) (Eventually.of_forall s.ly)
   have W:=t.bound b
   exact⟨QE H.1 n.1 W.1 s.xy.ll.bu s.xy.right.bu c s.xy.iu,QE H.2 n.2 W.2 s.xy.ll.bv s.xy.right.bv d s.xy.iv⟩
  let h:=s.COR.l0 s.l0
  let⟨τ,l,u,Z,r,P,n,L,D,J,g,q,H,o⟩:=h.Bm (s.bC.l0 s.l0) b
  let z:=s.f8 n L q
  let Q:=s.f8 n D H
  let U:=s.f8 n J o
  let y:=h.l5 n L q
  let V:=h.l5 n D H
  have k:=h.l5 n J o
  have j:(l.o0 u).S0 (rmD (C∘p∘u) (M∘p∘u) (X₀∘u) (Y₀∘u) r P):=((Q.1.sub U.1).mul (V.bv.sub k.bv)).add ((Q.2.sub U.2).mul (V.bu.sub k.bu))
  let G:=((s.tap.l0 s.l0).l0 n).o0 u
  let m:=G.sJ y.pN (n.l5.e h.sub) (n.l5.e b)
   (Eventually.of_forall L) (Eventually.of_forall D) (Eventually.of_forall J) g (X₀∘u) (Y₀∘u)
  let K:=m.add j
  simp only[uN,sub_add_cancel] at K
  let x:=z.r8 (w:=l.o0 u) y (c.l0 (v:=l) n) (d.l0 (v:=l) n) K
   (rX _ u (XU A B X₀ Y₀ a)) (rX _ u (XV A B X₀ Y₀ a))
   (E.1.l0 (v:=l) n) (E.2.l0 (v:=l) n) (rX _ u (cu A a)) (rX _ u (cv A a))
  exact⟨SC.S0.b7 (v:=l) (f:=XU A B X₀ Y₀ a) x.1 n,SC.S0.b7 (v:=l) (f:=XV A B X₀ Y₀ a) x.2 n⟩)
section
variable{E J:ι->Pu}{δ:ι->Complex}
section
def VU(C E:Pu)(x y:Complex):=(C.u x-C.u y)/(E.u x-E.u y)
def tlt(C E:Pu)(x y:Complex):=(C.v x-C.v y)/(E.v x-E.v y)
def Jj(C E:Pu)(x y:Complex):Pu:=⟨E.points,λz=>C.u y+VU C E x y*(E.u z-E.u y),λz=>C.v y+tlt C E x y*(E.v z-E.v y),λr=>VU C E x y*tlt C E x y*E.vO r⟩
def sam(C E:Pu)(S:Finset Complex):=∃a b:Complex,a≠0∧∀z∈S,E.u z=a*C.u z+b
section
variable{C E:Pu}{x y z:Complex}
lemma tnk(h:E.oC):(Jj C E x y).oC:=by
 intro u U v V
 simp[Jj]
 rw[←h u U v V];ring
lemma tnl(u:E.u x-E.u y≠0)(v:E.v x-E.v y≠0) C:(Jj C E x y).u x=C.u x∧(Jj C E x y).v x=C.v x:=by simp[Jj,VU,tlt,div_mul_cancel₀ _ u,div_mul_cancel₀ _ v,add_sub_cancel,and_self]
lemma tnr C E x y:(Jj C E x y).u y=C.u y∧(Jj C E x y).v y=C.v y:=by simp[Jj]
lemma tns{Q}(u:E.u x-E.u y≠0)(c:C.u x-C.u y≠0) (h:∀z∈Q,(Jj C E x y).u z=C.u z):sam C E Q:=by
 have n:VU C E x y≠0:=div_ne_zero c u
 refine⟨(VU C E x y)⁻¹,E.u y-(VU C E x y)⁻¹*C.u y,inv_ne_zero n,?_⟩
 intro z H
 rw[←h z H,Jj]
 dsimp only
 field_simp
 ring
end
abbrev tnd(C E:ι->Pu)(X Y:ι->Complex) i:=Jj (C i) (E i) (X i) (Y i)
lemma UM{F G H:ι->Complex}(p:w.O f 0)(q:w.O g 0)(u:w.O h 0) (i:w.I (f-g) 0)(U:w.O (F-f) (-8))(Q:w.O (G-g) (-8)) (n:w.O (H-h) (-8)):w.I (F-G) 0∧w.O (g+(f-g)/(F-G)*(H-G)-h) (-8):=by
 have e:=U.sub Q
 rw[sub_sub_sub_comm] at e
 have P:=i.a7 e.f1 (by simp)
 refine⟨P,SC.O.c9 (g:=F-G) ?_ P⟩
 apply(((n.sub Q).t3 (p.sub q)).sub (e.t3 (u.sub q))).c1
 filter_upwards[P.ne] with j o
 simp only[Pi.mul_apply,Pi.sub_apply,Pi.div_apply,Pi.add_apply] at o⊢
 field_simp
 ring
end
section
def DS(C E:Pu)(z:Complex):=max ‖E.u z-C.u z‖ ‖E.v z-C.v z‖
def tpr C E(Q:Finset Complex) z:=z∈Q∧∀x∈Q,DS C E x<=DS C E z
def speed(C E:Pu)(Q:Finset Complex)(r:Real):AF:=⟨Q,λx=>(E.u x-C.u x)/(r:Complex),λx=>(E.v x-C.v x)/(r:Complex),λt=>(E.vO t-C.vO t)/(r:Complex)⟩
section
variable{C E:Pu}{Q:Finset Complex}{z:Complex}{r:Real}
lemma UD(H:0<r)(z:Complex):max ‖(speed C E Q r).u z‖ ‖(speed C E Q r).v z‖=DS C E z/r:=by simp[speed,Cr,Rn H.le,DS,max_div_div_right H.le]
lemma Xd(H:0<r)(h:∀x∈Q,DS C E x<=r):∀x∈Q,‖(speed C E Q r).u x‖<=1∧‖(speed C E Q r).v x‖<=1:=by
 intro x n
 rw[←max_le_iff,UD H]
 exact(div_le_one H).2 (h x n)
lemma spd(c:C.oC)(L:E.oC)(s:Q⊆C.points)(O:Q⊆E.points) (o:0<r)(h:∀x∈Q,DS C E x<=r)(hu:4*r<=a):(speed C E Q r).vM C a:=by
 intro x D y K
 rw[(show let M:=speed C E Q r
  (M.u x-M.u y)*(C.v x-C.v y)+(M.v x-M.v y)*(C.u x-C.u y)-M.d ‖x-y‖=-(r:Complex)*(M.u x-M.u y)*(M.v x-M.v y) by
  simp only[speed,←c x (s D) y (s K),←L x (O D) y (O K)]
  have L:=by exact o.ne'
  field_simp
  ring),norm_mul,norm_mul,norm_neg,Cr,Rn o.le]
 have H:=Xd o h x D
 have n:=Xd o h y K
 refine le_trans (b:=r*2*2) (mul_le_mul (mul_le_mul_of_nonneg_left ((norm_sub_le ..).t ?_) o.le) ((norm_sub_le ..).t ?_) (norm_nonneg _) (by bound)) (by linarith)
 ·grind
 ·grind
end
end
structure SC.Cmp(w:SC ι)(C E:ι->Pu)(S:ι->Finset Complex):Prop where
 g0:∀ᶠ i in w.F,(C i).oC∧(E i).oC
 sub:∀ᶠ i in w.F,S i⊆(E i).points
 bound:∀a>0,∀ᶠ i in w.F,∀z∈S i,‖(C i).u z‖<=w.R a i∧‖(C i).v z‖<=w.R a i
 eR:∀ᶠ i in w.F,∀z∈S i,DS (C i) (E i) z<=w.R (-8) i
lemma SC.Cmp.P6(h:w.Cmp C E S)(e:∀i,A i⊆S i):w.Cmp C E A:=⟨h.g0,h.sub.m λi g=>(e i).t g,λa n=>(h.bound a n).m λi g z H=>g z (e i H),h.eR.m λi g z H=>g z (e i H)⟩
lemma SC.Cmp.l0(h:w.Cmp C E S)(gl:v.L0 w p):v.Cmp (C∘p) (E∘p) (S∘p):=by
 refine⟨gl.l5.e h.g0,gl.l5.e h.sub,?_,?_⟩
 ·intro a H
  filter_upwards[gl.l5.e (h.bound a H)] with i P
  simp only[gl.R];exact P
 filter_upwards[gl.l5.e h.eR] with i P
 simp only[gl.R];exact P
lemma SC.Cmp.Mw(h:w.Cmp C E S)(e:∀ᶠ i in w.F,X i∈S i):w.BM C S X:=⟨e,λa n=>((h.bound a n).and e).m λ_i H=>(H.1 _ H.2).1,λa n=>((h.bound a n).and e).m λ_i H=>(H.1 _ H.2).2⟩
lemma SC.Cmp.c5(h:w.Cmp C E S)(e:w.BM C S X):w.O (cu E X-cu C X) (-8)∧w.O (cv E X-cv C X) (-8):=⟨OO ((h.eR.and e.Lv).m λ_i H=>(max_le_iff.1 (H.1 _ H.2)).1),OO ((h.eR.and e.Lv).m λ_i H=>(max_le_iff.1 (H.1 _ H.2)).2)⟩
abbrev yd(C E:ι->Pu)(S:ι->Finset Complex)(Z:ι->Complex) i:=speed (C i) (E i) (S i) (DS (C i) (E i) (Z i))
lemma yd.zero C E S Z X (h:∀ᶠ i in w.F,(E i).u (X i)=(C i).u (X i)∧(E i).v (X i)=(C i).v (X i)):Hz w (yd C E S Z) X:=by constructor<;>filter_upwards[h] with i H<;>
  simp only[fu,fv,yd,speed,H.1,H.2,sub_self,zero_div,Pi.zero_apply]
lemma SC.CY.Exc(s:w.CY C S F)(e:w.Mk (YP C))
  (h:w.Cmp C E S)(hx:w.BM C S X)(hy:w.BM C S Y)
  (hu:w.I (cu C X-cu C Y) 0)(hv:w.I (cv C X-cv C Y) 0):∀ᶠ i in w.F,sam (C i) (E i) (S i):=by
 let J:=tnd C E X Y
 choose! Z hZ using λi (hi:(S i).Nonempty)=>(S i).mi (DS (C i) (J i)) hi
 have K:=s.s3.nonempty.m λi hs=>hZ i hs
 have T:=h.Mw (X:=Z) (K.m λ_ L=>L.1)
 obtain⟨j,k,L⟩:w.I _ 0/\w.I _ 0/\∀ᶠ i in w.F,4*DS (C i) (tnd C E X Y i) (Z i)<=w.R (-1) i:=by
  obtain⟨L,l⟩:=UM hx.bu hy.bu T.bu hu (h.c5 hx).1 (h.c5 hy).1 (h.c5 T).1
  obtain⟨O,A⟩:=UM hx.bv hy.bv T.bv hv (h.c5 hx).2 (h.c5 hy).2 (h.c5 T).2
  refine⟨L,O,?_⟩
  filter_upwards[l (-2) (by norm_num),A (-2) (by norm_num),w.S5 0 (show(-2:Real)< -1 by norm_num) 4]
   with i hi K D
  exact(mul_le_mul_of_nonneg_left (max_le hi K) (by norm_num:(0:Real)<=4)).t D.le
 by_contra B
 let r:=λi=>DS (C i) (J i) (Z i)
 have O:∀ᶠ i in w.F,0<r i:=by
  filter_upwards[a9 B,K,hu.ne,j.ne] with i hi c H n
  by_contra! h'
  apply hi (tns n H ?_)
  intro z d
  exact sub_eq_zero.1 (norm_le_zero_iff.1
   ((max_le_iff.1 ((c.2 z d).t h')).1))
 let M:=yd C J S Z
 have t:w.Tap C M S:=by
  refine⟨?_,Eventually.of_forall λ_=>Subset.rfl,?_⟩
  ·filter_upwards[h.g0,s.sub,h.sub,O,K,L] with i hi hs f H n D
   exact spd hi.1 (tnk hi.2) hs f H n.2 D
  filter_upwards[O,K] with i hi G
  exact Xd hi G.2
 have I:Hz w M X:=yd.zero _ _ _ _ _ (by
  filter_upwards[j.ne,k.ne] with i hi m
  exact tnl hi m _)
 have P:Hz w M Y:=yd.zero _ _ _ _ _ (Eventually.of_forall λi=>tnr ..)
 obtain⟨a,b⟩:w.S0 (fu M Z)∧w.S0 (fv M Z):=by
  obtain⟨Q,v,p,L,N,g⟩:∃(Q:Type)(v:SC Q)(p:Q->ι)(X₀ Y₀:Q->Complex),v.UR w p C M S X₀ Y₀ F:=by
   let⟨Q,v,p,X₀,Y₀,gl,n,o,H⟩:=s.A5 e
   exact⟨Q,v,p,X₀,Y₀,s,t,e,gl,n,o,H⟩
  have H:=g.p3 hx
  have n:=g.p3 hy
  have o:=g.p3 T
  have gl:=g.l0
  constructor
  ·apply SC.S0.b7 (gl:=gl)
   exact Gz H.1 n.1 o.1 (gl.l5.e I.1)
    (gl.l5.e P.1) (hu.l0 gl) (hx.bu.l0 gl) (T.bu.l0 gl)
  apply SC.S0.b7 (gl:=gl)
  exact Gz H.2 n.2 o.2 (gl.l5.e I.2)
   (gl.l5.e P.2) (hv.l0 gl) (hx.bv.l0 gl) (T.bv.l0 gl)
 obtain⟨i,hi,hu,hv⟩:=(O.and ((a.lt one_pos).and (b.lt one_pos))).exists
 have o:=max_lt hu hv
 change max _
  _<1 at o
 rw[UD hi] at o
 exact(div_self hi.ne').not_lt o
abbrev SC.GS.a2(s:w.GS C S F)(e:w.Mk (YP C))(h:w.Cmp C E S):=show ∃A,(_)∧w.WM A∧∀ᶠ i in w.F,sam (C i) (E i) (A i) by
 let⟨A,n,H⟩:=s.Trm e
 exact⟨A,n,H.s3,(let a:=H;let b:=h.P6 n;by
  obtain⟨κ,v,p,X,Y,gl,n,o,H⟩:=a.A5 e
  have g:=b.l0 gl
  apply gl.e8.1
  exact(a.l0 gl).Exc (e.l0 gl) g (g.Mw (X:=X) (Eventually.of_forall n)) (g.Mw (X:=Y) (Eventually.of_forall o)) H.iu H.iv)⟩
end
def iB(C:Pu)(S:Finset Complex)(r:Real):=∀x∈S,∀y∈S,‖C.u x-C.u y‖<=r∧‖C.v x-C.v y‖<=r
lemma SC.Wd.pac(e:w.Wd C X F)(o:w.Kj A)(he:∀ᶠ i in w.F,X i∈A i)
  (hb:0<b)(O:-2*b<a):∃(κ:Type)(v:SC κ)(p:κ->ι)(S:κ->Finset Complex),v.L0 w p∧v.WM S∧(∀i,S i⊆A (p i))∧∀ᶠ i in v.F,∀U⊆S i,iB (C (p i)) U (v.R (-b) i)->(#U:Real)<v.aJ 1 a i:=by
 let⟨κ,v,p,L,g⟩:=zU w
 let S i:=(L i).image X∩A (p i)
 let T:v.WM S:=by
  apply(g.map X e).s3.up
  filter_upwards[g.h4 _ he] with i s
  intro z H
  refine fi.2 ⟨H,?_⟩
  obtain⟨j,J,rfl⟩:=Fi.1 H
  rw[o ((w.M1 ..).1 (g.sJ i J))]
  exact s J
 refine⟨κ,v,p,S,g.l0,T,λ_=>fR,?_⟩
 by_contra k
 have E:=a9 k
 push Not at E
 let G (i)(U:Finset Complex):=U⊆S i∧iB (C (p i)) U (v.R (-b) i)∧v.aJ 1 a i<=#U
 let h (i):∃U⊆S i,(∃U,G i U)->G i U:=by
  by_cases H:∃U,G i U
  ·exact⟨H.choose,H.choose_spec.1,λ_=>H.choose_spec⟩
  exact⟨∅,eS _,λh=>(H h).elim⟩
 choose B D n using h
 have K:=E.m λi h=>n i h
 refine O.ng ((let c:∀i,B i⊆(L i).image X:=(λi=>(D i).t FL);let d:v.Ae B 1 a:=(?_);let f:=K.m λ_ h=>h.2.1;by
  obtain⟨τ,l,t,z,gl,H,I⟩:=d.Pck
  choose q hq D using λi=>Fi.1 (c _ (H i))
  have M:=g.p5 gl
  have o:=M.iZa (q:=q) hq
  have P:X∘q=z:=funext D
  have Q:C∘q=C∘p∘t:=e.pN.f2.eq
   ⟨o,M.l0,λi=>((w.M1 _ _).1 (M.sJ i (hq i))).s⟩
  have E:=(e.hi.a4 (e.s3 b hb.le).lo (e.pN.px b X)).l0
   (o.o0 (w.px C b X))
  rw[←o.px,P,Q] at E
  let m i:=if g:(B i).Nonempty then JP (B i) g else 0
  have K i (g:(B i).Nonempty):m i∈B i:=by
   rw[show m i=JP (B i) g from dif_pos g]
   exact CL g
  have d:l.O (cu (C∘p∘t) z-cu (C∘p) m∘t) (-b)∧l.O (cv (C∘p∘t) z-cv (C∘p) m∘t) (-b):=by
   constructor<;>apply OO<;>filter_upwards[gl.l5.e f] with i s<;>
    rw[gl.R]
   ·exact(s _ (H i) _ (K _ ⟨_,H i⟩)).1
   exact(s _ (H i) _ (K _ ⟨_,H i⟩)).2
  have V:l.RA (l.px (C∘p∘t) b z) t:=by
   have E:=d.1.rk
   have x:=d.2.rk
   rw[gl.c0] at E x
   exact(E.trans (rX _ _ _).rk).p0 (x.trans (rX _ _ _).rk)
  have M:=I.le (E.C6 V)
  rw[e.l8 hb.le] at M
  linarith only[M,mul_le_mul_of_nonneg_right (show 2<=F 1 by
   obtain⟨κ,v,p,Y,Z,W,_,H⟩:=(let a:=Wv.VL∘C;let b:=VL e;show ∃(κ:Type)(v:SC κ)(p:κ->ι)(Y Z W:κ->Complex),v.L0 w p/\v.Qr (C∘p) (a∘p) F (X∘p) Y Z W by
    obtain⟨κ,v,p,q,gl,H,L⟩:=b.Zo
    have y:=(b.wL.f4.l0 gl.ll).C2 (L.lV gl.ll X)
    norm_num at y
    have D:v.Du (C∘p) (a∘p) (X∘p) (X∘q) F:=⟨b.l0 gl.ll,H,y⟩
    obtain⟨τ,l,u,Z,W,n,o⟩:=D.tou
    exact⟨τ,l,p∘u,X∘q∘u,Z,W,gl.ll.comp n,o⟩)
   obtain⟨τ,l,u,r,n,o,L⟩:=H.o2.Zo
   have A:l.Qt (C∘p∘u) (NY.Wv.VL∘C∘p∘u) F
     (X∘p∘u) (Y∘u) (Z∘u) (W∘u) (X∘p∘r):=⟨H.l0 n.ll,o,L.lV n.ll (f9 (X∘p) Y Z W)⟩
   linarith only[A.rh.1]) hb.le]))
 intro r V
 filter_upwards[K,v.lt V 1] with i s hh
 exact hh.le.trans s.2.2
def blb(C:Pu)(S:Finset Complex) z r:=S.filter λx=>‖C.u x-C.u z‖<=r∧‖C.v x-C.v z‖<=r
def SC.QC(w:SC ι)(C:ι->Pu)(S:ι->Finset Complex)(a:Real):=∀ᶠ i in w.F,∀U⊆S i,iB (C i) U (w.R (-1) i)->(#U:Real)<w.aJ 1 (-a) i
lemma SC.QC.l0(h:w.QC C S a)(gl:v.L0 w p):v.QC (C∘p) (S∘p) a:=by
 filter_upwards[gl.l5.e h] with i H
 simp only[gl.R,gl.aJ]
 exact H
lemma SC.Pp.p7(h:w.Pp C X F)(e:w.QC C S a) (E:w.Kj S)(I:∀ᶠ i in w.F,X i∈S i):a<=F 2:=by
 have D:=h.f4.HI (h.s3 2 (by norm_num)).hi
 rw[sub_zero,zero_sub] at D
 obtain⟨κ,v,p,q,gl,o,O⟩:=dR D
 have T:=gl.p9 o
 let L i:=blb (C i) (S i) (X i) (w.R (-3/2) i)
 have o:(v.o0 p).Ae (L∘p) 1 (-F 2):=by
  refine O.r0 ?_ (rX _ _ _)
  have t:=h.pN.f2.eq gl
  have s:=E.eq gl
  filter_upwards[gl.right.l5.e I,T.1.f1 _ (show(-2:Real)< -3/2 by norm_num),T.2.f1 _ (show(-2:Real)< -3/2 by norm_num)] with i j k l
  have H:C (q i)=C (p i):=congrFun t.s i
  have n:S (q i)=S (p i):=congrFun s.s i
  simp only[cu,cv,Fa,Pi.sub_apply,H,n,gl.ll.R] at j k l
  exact Fm.2 ⟨j,k,l⟩
 by_contra! J
 obtain⟨i,j,K,hr⟩:=(show ∀ᶠ i in v.F,v.aJ 1 (-a) i<=#(L (p i))∧(∀U⊆S (p i),iB (C (p i)) U _->(#U:Real)<w.aJ 1 (-a) (p i))∧2*w.R (-3/2) (p i)<w.R (-1) (p i) from(o _ (neg_lt_neg J)).and ((gl.ll.l5.e e).and (gl.ll.l5.e
     (w.S5 0 (show(-3:Real)/2< -1 by norm_num) 2)))).exists
 rw[gl.ll.aJ] at j
 exact(K _ (Ff _ _) (let c:=C (p i);let d:=X (p i);by
  intro x H y n
  obtain⟨s,k⟩:=(Fm.1 H).2
  obtain⟨l,L⟩:=(Fm.1 n).2
  constructor
  ·rw[←sub_sub_sub_cancel_right (c.u x) (c.u y) (c.u d)]
   exact(norm_sub_le ..).t ((add_le_add s l).t (by linarith))
  rw[←sub_sub_sub_cancel_right (c.v x) (c.v y) (c.v d)]
  exact(norm_sub_le ..).t ((add_le_add k L).t (by linarith)))).ng j
structure SC.DT(w:SC ι)(C:ι->Pu)(A B:ι->Finset Complex):Prop where
 MK:w.Mk (YP C)
 g0:∀ᶠ i in w.F,(C i).oC
 ll:w.WM A
 right:w.WM B
 sub:∀ᶠ i in w.F,A i∪B i⊆(C i).points
 bound:∀ᶠ i in w.F,∀z∈A i∪B i,‖(C i).u z‖<=4∧‖(C i).v z‖<=4
 apr:∀ᶠ i in w.F,∀x∈A i,∀y∈B i,1/4<=‖(C i).u x-(C i).u y‖∧1/4<=‖(C i).v x-(C i).v y‖
lemma Ifx(h:∀ᶠ i in w.F,a<=‖f i‖)(H:0<a):w.I f 0:=(sW w f).rl λe=>by
  obtain⟨_,T,J⟩:=(h.and (e.lt H)).exists
  exact J.ng T
lemma SC.DT.S3(s:w.DT C A B)(e:w.QC C A a)(O:0<a):∃(κ:Type)(v:SC κ)(p:κ->ι)(X:κ->Complex)(F:Real->Real),v.L0 w p∧(v.o0 p).Wd (C∘p) X F∧((∀i,X i∈A (p i))∨(∀i,X i∈B (p i))):=by
 have o:=s.ll.p0 s.right
 norm_num at o
 let⟨κ,v,p,q,h,K,L⟩:=o.Pck
 let X:=λj=>(q j).1
 let Y:=λj=>(q j).2
 let H (j):X j∈A (p j):=(Fp.1 (K j)).1
 let n (j):Y j∈B (p j):=(Fp.1 (K j)).2
 let J:=h.l5.e s.sub
 let D:=h.l5.e s.bound
 let c:(v.o0 p).PH (C∘p):=⟨(s.MK.l0 h).o0 p,λ_ _ g=>congrArg C (Oe.1 g).2,h.l5.e s.g0⟩
 let f:(v.o0 p).eH (YP (C∘p)) X Y:=⟨c.MK,J.m (λi hi=>hi (Fu _ (H i))),J.m (λi hi=>hi (Fr _ (n i))),L⟩
 let⟨F,u⟩:=c.S3 f.fst f.p3.lo (Of (a:=4) (D.m λi g=>(g _ (Fu _ (H i))).1)) (Of (a:=4) (D.m λi g=>(g _ (Fu _ (H i))).2))
 let⟨G,y⟩:=c.S3 f.snd f.swap.p3.lo (Of (a:=4) (D.m λi g=>(g _ (Fr _ (n i))).1)) (Of (a:=4) (D.m λi g=>(g _ (Fr _ (n i))).2))
 let P:=h.l5.e s.apr
 have E:(v.o0 p).oU (C∘p) X Y F G:=⟨u,y,L⟩
 rcases E.S3 (Ifx (a:=1/4) (P.m λi g=>(g _ (H i) _ (n i)).1) (by norm_num)) (Ifx (a:=1/4) (P.m λi g=>(g _ (H i) _ (n i)).2) (by norm_num)) (by norm_num:(0:Real)<=2) (O.te (u.p7 (S:=A∘p) (e.l0 (v:=v) h) (λ_ _ g=>congrArg A (Oe.1 g).2) (Eventually.of_forall H))) with W|W
 ·exact⟨κ,v,p,X,F,h,W,Or.inl H⟩
 exact⟨κ,v,p,Y,G,h,W,Or.inr n⟩
section
lemma SC.DT.pack(s:w.DT C A B)(e:w.QC C A a)(D:0<a)(L:r<0):∀ᶠ i in w.F,∃S:Finset Complex,(S⊆A i∨S⊆B i)∧w.aJ 1 r i<=#S∧∀U⊆S,iB (C i) U (w.R (-(1/3)) i)->(#U:Real)<w.aJ 1 (-(1/2)) i:=by
 obtain⟨κ,v,p,X,F,gl,h,H⟩:=s.S3 e D
 have K:∃U,(U=A∨U=B)∧∀i,X i∈U (p i):=H.elim (λg=>⟨A,Or.inl rfl,g⟩) (λg=>⟨B,Or.inr rfl,g⟩)
 obtain⟨U,T,H⟩:=K
 obtain⟨τ,l,t,S,g,j,n,J⟩:=h.pac (λ_ _ g=>congrArg U (Oe.1 g).2) (Eventually.of_forall H) (show(0:Real)<1/3 by simp) (show-2*(1/3:Real)< -(1/2) by norm_num)
 apply gl.e8.1
 apply g.e8.1
 filter_upwards[j r L,J] with i k o
 rw[g.aJ,show(v.o0 p).aJ=v.aJ from rfl,gl.aJ] at k
 simp only[g.aJ,g.R,show(v.o0 p).aJ=v.aJ from rfl,show(v.o0 p).R=v.R from rfl,gl.aJ,gl.R] at o
 refine⟨S i,?_,k,o⟩
 rcases T with rfl|rfl
 ·exact Or.inl (n i)
 exact Or.inr (n i)
variable{E:ι->Pu}
lemma SC.Cmp.o0(h:w.Cmp C E S)(x:ι->α):(w.o0 x).Cmp C E S:=⟨h.g0,h.sub,h.bound,h.eR⟩
lemma SC.DT.exact(s:w.DT C A B)(e:w.QC C A a)(o:0<a) (L:r<0)(c:w.Cmp C E (λi=>A i∪B i)):∀ᶠ i in w.F,∃S⊆A i∪B i,w.aJ 1 r i<=#S∧sam (C i) (E i) S:=by
 let⟨κ,v,p,X,F,gl,h,H⟩:=s.S3 e o
 let U:=λi=>A i∪B i
 let H:∀i,X i∈U (p i):=H.elim (λg i=>Fu _ (g i)) (λg i=>Fr _ (g i))
 obtain⟨τ,l,t,S,g,T,n⟩:=h.shl (λ_ _ g=>congrArg U (Oe.1 g).2) (Eventually.of_forall H)
 let⟨W,j,K,D⟩:=T.a2 (((s.MK.l0 gl).o0 p).l0 g) ((((c.l0 gl).o0 p).l0 g).P6 n)
 apply gl.e8.1
 apply g.e8.1
 filter_upwards[K r L,D] with i k J
 rw[g.aJ,show(v.o0 p).aJ=v.aJ from rfl,gl.aJ] at k
 exact⟨W i,(j i).t (n i),k,J⟩
end
end
end
end NY.Wv
end
section
open Finset
open scoped Classical
namespace NY.Sign
variable{F:Type*}[Field F][Fintype F][DecidableEq F]{a b d t r s:F}
def Qc(a:F):Real:=quadraticChar F a
@[simp] lemma jz:Qc (0:F)=0:=by simp[Qc]
@[simp] lemma Chn:Qc (1:F)=1:=by simp[Qc]
lemma Gm(a b:F):Qc (a*b)=Qc a*Qc b:=by
 unfold Qc
 rw[map_mul,Int.cast_mul]
lemma Jq(h:a≠0):Qc a^2=1:=by
 unfold Qc
 exact_mod_cast quadraticChar_sq_one h
lemma Wq(h:a≠0):Qc (a^2)=1:=by rw[sq,Gm,←sq,Jq h]
lemma bU(a:F):|Qc a|<=1:=by
 by_cases A:a=0
 ·simp[A]
 rcases sq_eq_one_iff.1 (Jq A) with h|h<;>simp[h]
lemma chs(o:ringChar F≠2):∑a:F,Qc a=0:=by
 unfold Qc
 exact_mod_cast quadraticChar_sum_zero o
lemma chp(o:ringChar F≠2) r s:∑d:F,Qc (d-r)*Qc (d-s)=(if r=s then(Ft F:Real) else 0)-1:=by
 by_cases h:r=s
 ·subst s
  rw[if_pos rfl,←sum_erase_add _ _ (FV r)]
  simp only[sub_self,jz,mul_zero,add_zero]
  let e (x:F)(X:x∈nV.erase r):Qc (x-r)*Qc (x-r)=1:=(sq _).s.t (Jq (sub_ne_zero.2 (fE.1 X).1))
  rw[fc rfl e,FN,cm (FV r),cU,nsmul_eq_mul,mul_one,cb (iY.2 ⟨r⟩),cO]
 rw[if_neg h,zero_sub,(by
  have H (x:F)(X:x≠s):(x-r)/(x-s)≠1:=by
   intro e
   rw[div_eq_iff (sub_ne_zero.2 X),one_mul] at e
   exact h (sub_right_injective e)
  have e (y:F)(Y:y≠1):(y*s-r)/(y-1)≠s:=by
   intro e
   apply h
   rw[div_eq_iff (sub_ne_zero.2 Y)] at e
   linear_combination-e
  rw[←sum_erase_add _ _ (FV s)]
  simp only[sub_self,jz,mul_zero,add_zero]
  have l:∑z∈nV.erase (1:F),Qc z=-1:=by
   rw[sum_erase_eq_sub (FV _),chs o,Chn,zero_sub]
  refine Eq.trans ?_ l
  refine sum_bij' (λd _=>(d-r)/(d-s)) (λy _=>(y*s-r)/(y-1)) ?_ ?_ ?_ ?_ ?_
  ·intro x X
   exact fE.2 ⟨H x (fE.1 X).1,FV _⟩
  ·intro y Y
   exact fE.2 ⟨e y (fE.1 Y).1,FV _⟩
  ·intro x X
   have u:=(fE.1 X).1
   rw[div_eq_iff (sub_ne_zero.2 (H x u))]
   field_simp [sub_ne_zero.2 u]
   ring
  ·intro y Y
   have u:=(fE.1 Y).1
   rw[div_eq_iff (sub_ne_zero.2 (e y u))]
   field_simp [sub_ne_zero.2 u]
   ring
  intro x X
  have u:=sub_ne_zero.2 (fE.1 X).1
  rw[←Gm,show(x-r)*(x-s)=(x-r)/(x-s)*(x-s)^2 by field_simp,Gm,Wq u,mul_one]:∑d:F,Qc (d-r)*Qc (d-s)=-1)]
section
def UA(d a t:F):=4*d*a-(d+a-t)^2
def root(a u:F):=(a+u)^2/(4*a)
def kh(a d t:F):=Qc (UA d a t)
def Xo a b:=∑d:F,∑t:F,kh a d t*kh b d t
omit [Fintype F][DecidableEq F] in
lemma yW(o:ringChar F≠2):(4:F)≠0:=by
 rw[show(4:F)=2*2 by ring]
 exact mul_ne_zero (Ring.two_ne_zero o) (Ring.two_ne_zero o)
abbrev sli(o:ringChar F≠2)(h:a≠0)(u d:F):=show kh a d (d-u)=_ by
 let e:UA d a (d-u)=2^2*(a*(d-root a u)):=by
  unfold UA root
  field_simp [yW o]
  ring
 rw[kh,e,Gm,Wq (Ring.two_ne_zero o),one_mul,Gm]
abbrev ki(a b:F):=show Xo a b=∑u:F,∑d:F,_ by
 rw[Xo,fT (s:=nV) (t:=nV) (f:=λu d=>kh a d (d-u)*kh b d (d-u))]
 exact fc rfl λd _=>((Equiv.subLeft d).sum_comp _).s
lemma Uz(o:ringChar F≠2)(h:b≠0):Xo 0 b=0:=by
 rw[ki]
 apply Fz
 intro u _
 let e (d:F):kh 0 d (d-u)=Qc (-u^2):=by
  unfold kh UA
  congr 1;ring
 let l:∑d:F,Qc (d-root b u)=0:=by
  rw[←chs o]
  exact(Equiv.subRight _).sum_comp Qc
 simp[e,sli o h,←fm,l,mul_zero]
lemma cor(o:ringChar F≠2)(h:a≠b):|Xo a b|<=Ft F:=by
 by_cases A:a=0
 ·subst a
  rw[Uz o (Ne.symm h),abs_zero];simp
 by_cases B:b=0
 ·subst b
  rw[(λa b=>(by simp[Xo,mul_comm]:Xo a b=Xo b a)),Uz o h,abs_zero];simp
 rw[(by
  rw[ki]
  let e (u:F):∑d:F,kh a d (d-u)*kh b d (d-u)=Qc (a*b)*((if u^2=a*b then(Ft F:Real) else 0)-1):=by
   simp[←(λu=>(by
    unfold root
    rw[div_eq_div_iff (mul_ne_zero (yW o) A) (mul_ne_zero (yW o) B)]
    constructor
    ·intro e
     apply mul_left_cancel₀ (mul_ne_zero (yW o) (sub_ne_zero.2 h))
     linear_combination-e
    intro e
    linear_combination 4*(b-a)*e:root a u=root b u↔u^2=a*b))]
   rw[←chp o,Gm,fm]
   exact fc rfl λd _=>by rw[sli o A,sli o B,mul_mul_mul_comm]
  rw[fc rfl (λu _=>e u),←fm,tb,←sf,FN,nsmul_eq_mul,(λa=>(by
    have e:nV.filter (λx:F=>x^2=a)={x:F|x^2=a}.toFinset:=by
     ext x;simp
    rw[e,Qc]
    exact_mod_cast quadraticChar_card_sqrts o a:(#(nV.filter (λx:F=>x^2=a)):Real)=Qc a+1)),FN,cU,nsmul_eq_mul]
  linear_combination (Ft F:Real)*(Jq (mul_ne_zero A B)):Xo a b=Ft F),abs_of_nonneg (by simp)]
lemma CRR(a:F):|Xo a a|<=(Ft F:Real)^2:=by
 unfold Xo
 refine(nb ..).t ?_
 let h (d t:F):|kh a d t*kh a d t|<=1:=by
  rw[abs_mul]
  exact mul_le_one₀ (bU _) (abs_nonneg _) (bU _)
 let e:=Fs (s:=nV) λd _=>(nb ..).t (Fs (s:=nV) λt _=>h d t)
 exact e.t (by simp[sq])
end
def proj(g:F->Real)(z:F×F):=∑a:F,g a*kh a z.1 z.2
lemma kS(o:ringChar F≠2){B}{g}(G:∀a,|g a|<=B):∑z:F×F,(proj g z)^2<=B^2*(2*(Ft F:Real)^3):=by
 let q:Real:=Ft F
 let e (a b:F):g a*g b*Xo a b<=B^2*(q+if a=b then q^2 else 0):=by
  refine(le_abs_self _).t ?_
  rw[abs_mul,abs_mul,sq]
  exact mul_le_mul (mul_le_mul (G _) (G _) (abs_nonneg _) ((abs_nonneg _).t (G 0))) (by
    by_cases h:a=b
    ·subst b
     rw[if_pos rfl]
     exact(CRR a).t (le_add_of_nonneg_left (by positivity))
    rw[if_neg h,add_zero]
    exact cor o h) (abs_nonneg _) (sq_nonneg B|>.trans_eq (sq B))
 unfold proj
 rw[(let c:F->(F×F)->Real:=(λa z=>kh a z.1 z.2);show ∑i:(F×F),(∑j:F,g j*c j i)^2=∑a:F,∑b:F,g a*g b*(∑i:(F×F),c a i*c b i) by
  simp only[sq,fJ]
  rw[fT]
  refine fc rfl λa _=>?_
  rw[fT]
  refine fc rfl λb _=>?_
  rw[fm]
  exact fc rfl λi _=>mul_mul_mul_comm ..)]
 let h (a b:F):∑z:F×F,kh a z.1 z.2*kh b z.1 z.2=Xo a b:=FY _
 simp only[h]
 refine(Fs (s:=nV) (λa _=>Fs (s:=nV) λb _=>e a b)).t ?_
 simp only[←fm,Fd,FN,cU,nsmul_eq_mul,sum_ite_eq,FV,if_true]
 unfold q
 exact le_of_eq (by ring)
def TR(f g h:F->Real):=∑d:F,∑a:F,∑t:F,f d*g a*h t*kh a d t
lemma trq f g h:TR f g h=∑z:F×F,(f z.1*h z.2)*proj g z:=by
 rw[TR,FY]
 refine fc rfl λd _=>?_
 rw[fT]
 refine fc rfl λt _=>?_
 simp[proj,fm]
 exact fc rfl λa _=>by ring
end NY.Sign
end
section
open Finset
open scoped Classical Pointwise
namespace NY.RD
variable{α β:Type*}{k n m s K:Nat}
def sJ[DecidableEq β](S:Finset α)(F:α->β):=(S×ˢ S).filter λz=>F z.1=F z.2
lemma cw[DecidableEq β] S (F:α->β):#S^2<=#(S.image F)*#(sJ S F):=by
 let L:=S.image F
 let G:=λi=>S.filter (λx=>F x=i)
 let D:=L.sigma (λi=>G i×ˢ G i)
 let c:#D<=#(sJ S F):=by
  refine Fl (λt:(_:β)×α×α=>t.2) ?_ ?_
  ·intro⟨i,x,y⟩ T
   let⟨X,Y⟩:=Fp.1 (fM.1 T).2
   let⟨a,h⟩:=Fm.1 X
   let⟨b,H⟩:=Fm.1 Y
   exact Fm.2 ⟨Fp.2 ⟨a,b⟩,h.t H.s⟩
  ·intro⟨i,t⟩ T ⟨j,u⟩ hu (e:t=u)
   subst u
   let p:=(Fm.1 (Fp.1 (fM.1 T).2).1).2
   have:i=j:=p.s.t (Fm.1 (Fp.1 (fM.1 hu).2).1).2
   subst j
   rfl
 have B:(∑i∈L,#(G i))^2<=#L*∑i∈L,#(G i)^2:=by
  simpa using(sq_sum_le_card_mul_sum_sq (s:=L) (f:=λi=>#(G i)))
 rw[(FQ F S)]
 refine B.t (Nm _ (le_trans ?_ c))
 simp only[D,nT,FC,sq,le_refl]
lemma lK[DecidableEq β]{A}{B}(f:α->β) (t:∀a∈A,f a∈B)(F:∀b∈B,#(A.filter λa=>f a=b)<=k):#A<=#B*k:=have h:=Fs F;by rwa[Fe,FO t,FN,smul_eq_mul] at h
lemma Sg{A}(H:A.Nonempty){w:α->Nat} (h:n<=K*∑a∈A,w a):∃a∈A,n<=K*#A*w a:=by
 let⟨a,H,b⟩:=fe A w H
 exact⟨a,H,h.t (by rw[mul_assoc];exact Nm _ (by simpa using Fs b))⟩
lemma t4{A}{w:α->Nat}(h:#A*n<=K*∑a∈A,w a) (W:∀a∈A,w a<=m):#A*n<=2*K*m*#(A.filter λx=>n<=2*K*w x):=by
 let l (a)(H:a∈A):2*K*w a<=n+if n<=2*K*w a then 2*K*m else 0:=by
  split
  ·exact le_add_left (Nm _ (W a H))
  omega
 let b:=Fs l
 rw[←fm,Fd,←sf,FN,FN,smul_eq_mul,smul_eq_mul,mul_comm _ (2*K*m),mul_assoc 2] at b
 omega
end NY.RD
end
section
open Finset
open scoped Classical
namespace NY.Sign
variable{F:Type*}[Field F][Fintype F][DecidableEq F]{a b d t r s:F}
variable{x y z:F×F}
section
def F7 a(x:F×F):=x.1^2+a*x.1*x.2+x.2^2
def delta(a:F) x y:=F7 a (x-y)
def AE(x y z:F×F):=(y.1-x.1)*(z.2-x.2)-(y.2-x.2)*(z.1-x.1)
def sign(c d a t:F):=Qc (4-c^2)*kh a d t
def s9(c d a t:F):Real:=if d=0∨a=0∨t=0 then 0 else sign c d a t
lemma oB(c d a t:F):|s9 c d a t|<=1:=by
 unfold s9
 split
 ·simp
 rw[sign,abs_mul]
 exact mul_le_one₀ (bU _) (abs_nonneg _) (bU _)
omit [Fintype F][DecidableEq F] in
lemma qa(a:F) x y:delta a x y=delta a y x:=by simp[delta,F7];ring
omit [Fintype F][DecidableEq F] in
lemma hrn(a:F) x y z:UA (delta a x y) (delta a x z) (delta a y z)=(4-a^2)*(AE x y z)^2:=by
 simp[delta,F7,AE,UA]
 ring
lemma Bz(A:a^2-4≠0) x y z:sign a (delta a x y) (delta a x z) (delta a y z)=if AE x y z=0 then 0 else 1:=by
 rw[sign,kh,hrn,Gm,←mul_assoc,←sq,Jq (sub_ne_zero.2 (sub_ne_zero.1 A).s),one_mul]
 split
 ·rename_i h;simp[h]
 exact Wq (by trivial)
omit [DecidableEq F] in
lemma UB{A:Finset (F×F)}{p q r}(h:p≠0∨q≠0) (c:∀x∈A,p*x.1+q*x.2=r):#A<=Ft F:=by
 rw[←cU]
 rcases h with P|f
 ·refine Fl Ps (λ_ _=>FV _) ?_
  intro x X y Y e
  let H:=(c x X).t (c y Y).s
  rw[e] at H
  exact Pe (mul_left_cancel₀ P (add_right_cancel H)) e
 refine Fl Pf (λ_ _=>FV _) ?_
 intro x X y Y e
 let H:=(c x X).t (c y Y).s
 rw[e] at H
 exact Pe e (mul_left_cancel₀ f (add_left_cancel H))
lemma ZU(A:a^2-4≠0)(h:x≠y):#(nV.filter (λz:F×F=>delta a x z=delta a y z))<=Ft F:=by
 let p:=2*(x.1-y.1)+a*(x.2-y.2)
 let q:=a*(x.1-y.1)+2*(x.2-y.2)
 refine UB (p:=p) (q:=q) (r:=F7 a x-F7 a y) ?_ ?_
 ·by_contra! c
  grind
 intro z Z
 let e:=(Fm.1 Z).2
 simp only[p,q,delta,F7,PF,PS] at e⊢
 linear_combination-e
lemma Yd a t x:#(nV.filter (λz:F×F=>delta a z x=t))<=Ft F*2:=by
 rw[←cU]
 refine RD.lK Pf (λ_ _=>FV _) ?_
 intro b _
 set Z:=(nV.filter (λz:F×F=>delta a z x=t)).filter (λz=>z.1=b)
 rcases Z.eN with c|⟨y,Y⟩
 ·simp[c]
 refine(Fc ?_).t (card_le_two (a:=y) (b:=(b,2*x.2-y.2-a*(b-x.1))))
 intro z e
 let⟨Y,B⟩:=Fm.1 Y
 let⟨e,H⟩:=Fm.1 e
 let f:=(Fm.1 e).2.t (Fm.1 Y).2.s
 simp only[delta,F7,PF,PS,B,H] at f
 let T:(z.2-y.2)*(z.2-(2*x.2-y.2-a*(b-x.1)))=0:=by
  linear_combination f
 simp only[fN,fG]
 rcases mul_eq_zero.1 T with h|h
 ·exact Or.inl (Pe (H.t B.s) (sub_eq_zero.1 h))
 exact Or.inr (Pe H (sub_eq_zero.1 h))
end
end NY.Sign
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.Lb
open NY.Sw NY.Sw.oo NY.SK
open NY.DG (eX eu Gn)
variable{X Y:Finset Complex}{D:Finset Real}{C n r m k N J B:Nat} {E L U W:Finset P1}{i j:P1}
section
variable{T:Nat}
variable{M d R p q:Nat}{S:Finset Tp}
variable{α β γ:Type*}[DecidableEq α][DecidableEq β] {a:Complex->α}{b:Complex->β}{P:Finset Complex}{Q:Real->γ}
structure F6(X:Finset Complex)(a:Complex->α)(T M:Nat):Prop where
 range:#(X.image a)<=M
 XH:∀z,M*#(X.filter (λx=>a x=z))<=T*#X
lemma F6.Wz(A:F6 X a T M)(h:#X<=n):M*#(sJ X a)<=T*n^2:=by
 let L:=X.image a
 let F (z):=X.filter (λx=>a x=z)
 let e:#(sJ X a)<=∑z∈L,#(F z)*#(F z):=by
  refine le_trans (Fc (t:=L.biUnion λz=>F z×ˢ F z) ?_) (fB.trans (by simp))
  rintro⟨x,y⟩ H
  let⟨c,(e:a x=a y)⟩:=Fm.1 H
  let⟨h,f⟩:=Fp.1 c
  exact Fb.2 ⟨a x,FM _ h,Fp.2 ⟨Fm.2 ⟨h,rfl⟩,Fm.2 ⟨f,e.s⟩⟩⟩
 refine(Nm _ e).t ?_
 rw[fm]
 calc
  _<=∑z∈L,T*#X*#(F z):=Fs λz _=>by rw[←mul_assoc];exact Nl _ (A.XH _)
  _=T*#X^2:=by rw[←fm,(FQ a X).s];ring
  _<=_:=by gcongr
def R5(a:Complex->α)(b:Complex->β) i:=((a i.1,b i.2),s0 i)
def F3(E:Finset P1)(a:Complex->α)(b:Complex->β)(Q:Real->γ):=∀i∈E,∀j∈E,a i.1=a j.1->b i.2=b j.2->Q (s0 i)=Q (s0 j)
lemma Yr(e:E⊆P.offDiag)(u:E⊆X×ˢ Y){t} (g:t∈RR E (R5 a b)):a1 P t∧t.1∈sJ X a∧t.2∈sJ Y b:=by
 obtain⟨⟨i,j⟩,T,rfl⟩:=Fi.1 g
 let⟨h,(heq:R5 a b i=R5 a b j)⟩:=Fm.1 T
 let⟨S,f⟩:=Fp.1 h
 let⟨x,y⟩:=Fp.1 (u S)
 let⟨H,c⟩:=Fp.1 (u f)
 simp only[R5,Prod.mk.injEq] at heq
 exact⟨AI (e S) (e f) heq.2,Fm.2 ⟨Fp.2 ⟨x,H⟩,heq.1.1⟩,Fm.2 ⟨Fp.2 ⟨y,c⟩,heq.1.2⟩⟩
section
variable{A H:Nat}
def Bo T J B:=195238656*T^2*gS J+B
lemma Crs(h:Bg P n (A*H) B m J)(s:0<A)(u:0<H) (l:0<R)(c:R^2<=max A H)(g:R<=n)(o:0<T) (p:A*#U<=T*n^2)(w:H*#W<=T*n^2) (q:∀t∈S,a1 P t)(f:∀t∈S,t.1∈U∧t.2∈W):R*(min A H)*#S<=Bo T J B*n^3:=by
 rcases le_total H A with e|e
 ·rw[max_eq_left e] at c
  rw[min_eq_right e]
  exact Jb h u e l c g o p w q (λt hi=>Or.inl (f _ hi))
 rw[max_eq_right e] at c
 rw[min_eq_left e]
 rw[mul_comm A H] at h
 exact Jb h s e l c g o w p q (λt hi=>Or.inr (f _ hi))
def LC n T C B M:=16*T^6*Nq M*C*(195238656*T^2*(B+12*gS M+gS (gS n))+B)
lemma VB(hp:SP P D n C)(h:SJ P n B)
  (K:F6 X a T A)(V:F6 Y b T H)
  (hx:X⊆P)(hy:Y⊆P)(s:0<A)(u:0<H)
  (G:30*(A*H)^13<=n)(I:0<T)
  (he:E⊆P.offDiag)(hs:E⊆X×ˢ Y)(hf:F3 E a b Q)
  (hu:∀i∈E,k*#(D.filter (λz=>Q z=Q (s0 i)))<=#D)
  (Z:n^2<=2*T^3*#E):k<=LC n T C B (max A H):=by
 let M:=max A H
 let R:=Nq M
 have w:0<R:=sP.2 (s.te (le_max_left ..))
 have L:M<=A*H:=max_le (Nr _ u) (Nt _ s)
 have y:R<=n:=(Nat.sqrt_le_self _).t (L.t ((NS
  (by decide:13≠0) _).t (by omega)))
 have v:=w.te y
 obtain⟨m,J,c⟩:=h _ (nP s u) G
 have e:k*R*#E^2<=max A H*C*Bo T J B*n^4:=by
  let S:=RR E (R5 a b)
  have d:R*min A H*#S<=Bo T J B*n^3:=Crs c s u w (nQ M) y I (K.Wz ((Fc hx).t hp.basic.s3.le))
    (V.Wz ((Fc hy).t hp.basic.s3.le))
    (λt I=>(Yr he hs I).1) (λt I=>(Yr he hs I).2)
  have x (i)(hi:i∈E):s0 i∈D:=by
   obtain⟨G,w,_⟩:=Fo.1 (he hi)
   exact hp.basic.c5 _ G _ w
  have g:k*#(E.image (R5 a b))<=#(X.image a)*#(Y.image b)*#D:=by
   let H:=E.image (R5 a b)
   let W:=(X.image a)×ˢ (Y.image b)
   let Z (u:α×β):=H.filter (λt=>t.1=u)
   have e:∑u∈W,#(Z u)=#H:=by
    unfold Z
    rw[Fe _ _ Pf]
    congr 1
    apply FO
    intro t c
    obtain⟨i,hi,rfl⟩:=Fi.1 c
    let⟨x,y⟩:=Fp.1 (hs hi)
    exact Fp.2 ⟨FM _ x,FM _ y⟩
   have v (u):k*#(Z u)<=#D:=by
    rcases(Z u).eN with F|⟨t,c⟩
    ·simp[F]
    let⟨c,g⟩:=Fm.1 c
    obtain⟨i,hi,rfl⟩:=Fi.1 c
    refine le_trans (Nm _ (Fl Ps ?_ ?_)) (hu i hi)
    ·intro t c
     let⟨c,f⟩:=Fm.1 c
     obtain⟨j,l,rfl⟩:=Fi.1 c
     obtain⟨p,q⟩:=Prod.mk.inj (f.t g.s)
     exact Fm.2 ⟨x _ l,hf j l i hi p q⟩
    intro s hs t c e
    exact Pe ((Fm.1 hs).2.t (Fm.1 c).2.s) e
   change k*#H<=_
   rw[←e,fm,←FC]
   simpa only[FN,smul_eq_mul] using Fs (s:=W) (λu _=>v u)
  let Z:=E.image (R5 a b)
  have y:k*#Z<=max A H*min A H*(C*n):=calc
   _<=_:=g
   _<=A*H*(C*n):=NM (NM K.range V.range) hp.s6
   _=_:=by
    rcases le_total H A with e|e
    ·rw[max_eq_left e,min_eq_right e]
    rw[max_eq_right e,min_eq_left e,mul_comm A H]
  apply No _ (lt_min s u)
  calc
   _<=min A H*(k*R*(#Z*#S)):=Nm _ (Nm _ (CLL E (R5 a b)))
   _=(k*#Z)*(R*min A H*#S):=by ring
   _<=_:=NM y d
   _=_:=by ring
 have f:k*R<=4*T^6*M*C*Bo T J B:=by
  apply NO _ (pow_pos v 4)
  calc
   _=k*R*(n^2)^2:=by ring
   _<=k*R*(2*T^3*#E)^2:=Nm _ (Np Z _)
   _=4*T^6*(k*R*#E^2):=by ring
   _<=4*T^6*(M*C*Bo T J B*n^4):=Nm _ e
   _=_:=by ring
 have g:M<=4*R^2:=by
  have x:M<(R+1)^2:=tq M
  have:=Np (show R+1<=2*R by omega) 2
  nlinarith only[x,this]
 have l:gS J<=B+12*gS M+gS (gS n):=by
  have hl:gS (A*H)<=gS A+gS H:=Lu ..
  have O:gS A<=gS M:=tS (NH (le_max_left ..))
  have x:gS H<=gS M:=tS (NH (le_max_right ..))
  have hh':=c.uo
  omega
 apply NO _ w
 exact f.t ((NM (Nl C (Nm _ g)) (Nd (Nm _ l) _)).t
  (le_of_eq (by unfold LC M R;ring)))
def rF(P:Finset P1) D(Q:Real->γ) k:=P.filter λi=>k*#(D.filter (λz=>Q z=Q (s0 i)))<=#D
lemma Hu(F:SP P D n C)(h:SJ P n B) (G:F6 X a T A)(K:F6 Y b T H) (x:X⊆P)(o:Y⊆P)(s:0<A)(u:0<H) (v:30*(A*H)^13<=n)(I:0<T)(hn:2*T^3<=n) (w:n<=T*#X)(z:n<=T*#Y) (hf:F3 (X×ˢ Y) a b Q)(V:LC n T C B (max A H)<k):T*#(rF (X×ˢ Y) D Q k)<#X*#Y:=by
 by_contra! y
 let Z:=rF (X×ˢ Y) D Q k
 let E:=Z∩P.offDiag
 have t:E⊆X×ˢ Y:=FL.t (Ff ..)
 apply V.ng
 refine VB F h G K x o s u v I fR t (λi hi j g=>hf i (t hi) j (t g)) (λi hi=>(Fm.1 (fi.1 hi).1).2) ?_
 have O:#Z<=n+#E:=by
  have f:Z \ P.offDiag⊆P.diag:=by
   intro i hi
   obtain⟨hi,g⟩:=mem_sdiff.1 hi
   obtain⟨c,l⟩:=Fp.1 (Fm.1 hi).1
   exact Fk.2 ⟨x c,by_contra (λf=>g (Fo.2 ⟨x c,o l,f⟩))⟩
  rw[←ca Z P.offDiag]
  exact Nd ((Fc f).t (by rw[diag_card,F.basic.s3])) _
 have e:n^2<=T^3*(n+#E):=calc _<=T*#X*(T*#Y):=by rw[sq];exact NM w z
  _=T^2*(#X*#Y):=by ring
  _<=T^2*(T*#Z):=Nm _ y
  _=T^3*#Z:=by ring
  _<=_:=Nm _ O
 nlinarith only[e,Nl n hn]
def ER(E:Finset P1)(Q:Real->γ) k:=E.filter λi=>k*#(E.filter (λj=>Q (s0 j)=Q (s0 i)))<=#E
lemma tZa E (Q:Real->γ) (K:0<k)(h:T*#(rF E D Q k)<#E):T*#(ER E Q (k*T))<2*#E:=by
 let Z:=ER E Q (k*T) \ rF E D Q k
 let I:=Z.image (λi=>Q (s0 i))
 have t (i)(hi:i∈Z):i∈E∧#D<k*#(D.filter (λz=>Q z=Q (s0 i)))∧k*T*#(E.filter (λj=>Q (s0 j)=Q (s0 i)))<=#E:=by
  let⟨l,g⟩:=mem_sdiff.1 hi
  let⟨e,K⟩:=Fm.1 l
  exact⟨e,not_le.1 (λh=>g (Fm.2 ⟨e,h⟩)),K⟩
 have S:#I<=k:=by
  rcases Z.eN with s|⟨i,hi⟩
  ·simp[I,s]
  have J:0<#D:=by
   by_contra! h
   have c:=(t i hi).2.1
   rw[FZ.1 (ez h)] at c
   simp at c
  apply NO _ J
  calc _=∑ _u∈I,#D:=by simp
   _<=∑u∈I,k*#(D.filter λz=>Q z=u):=by
     apply Fs
     intro u L
     obtain⟨i,hi,rfl⟩:=Fi.1 L
     exact(t i hi).2.1.le
   _<=_:=by
     rw[←fm,Fe _ _ Q]
     exact Nm _ (FF ..)
 have e:T*#Z<=#E:=by
  apply No _ K
  rw[(FQ (λi=>Q (s0 i)) Z),←mul_assoc,fm]
  calc
   _<=∑ _u∈I,#E:=by
    apply Fs
    intro u L
    obtain⟨i,hi,rfl⟩:=Fi.1 L
    refine le_trans (Nm _ (Fc ?_)) (t i hi).2.2
    intro j f
    exact Fm.2 ⟨(t _ (Fm.1 f).1).1,(Fm.1 f).2⟩
   _<=_:=by simpa using Nl #E S
 have c:#(ER E Q (k*T))<=#Z+#(rF E D Q k):=fA
 have:=Nm T c
 rw[mul_add] at this
 omega
lemma F6.IH(h:F6 X a T A):F6 X a (2*T) A:=⟨h.range,λz=>(h.XH z).t (Nl _ (by omega))⟩
lemma Eb(p:SP P D n C)(h:SJ P n B) (g:F6 X a T A)(l:F6 Y b T H) (s:X⊆P)(u:Y⊆P)(c:0<A)(e:0<H) (f:30*(A*H)^13<=n)(v:0<T)(o:2*(2*T)^3<=n) (x:n<=T*#X)(y:n<=T*#Y) (F:F3 (X×ˢ Y) a b Q)(K:LC n (2*T) C B (max A H)<k):T*#(ER (X×ˢ Y) Q (k*(2*T)))<#X*#Y:=by
 have O:0<2*T:=by omega
 have w:=Hu p h g.IH l.IH s u c e f O o (x.t (Nl _ (by omega))) (y.t (Nl _ (by omega))) F K
 rw[←FC] at w⊢
 have H:=tZa _ _ ((Nz _).tl K) w
 rw[mul_assoc] at H
 exact tL H
end
end
section
variable{G:Type*}[AddCommGroup G]{a b:Complex->G}{φ:Real->G}
def zT(X:Finset Complex)(a:Complex->G) z:=#(X.filter λx=>a x=z)
def T3(X:Finset Complex)(a:Complex->G) r:=X.filter λx=>zT X a (a x)<=#X/r^2
def d2(a:Complex->G)(i:P1):=a i.1-a i.2
def b6 X a r(z:G):=((T3 X a r)×ˢ (T3 X a r)).filter λi=>d2 a i=z
def R2(a b:Complex->G)(φ:Real->G)(E:Finset P1):=∀i∈E,a i.1-b i.2=φ (s0 i)
lemma Bns X a r(z:G):#(b6 X a r z)<=#X*(#X/r^2):=by
 refine cY Pf (λi hi=>(Fm.1 (Fp.1 (Fm.1 hi).1).1).1) ?_
 intro x _
 let Y:=(b6 X a r z).filter (λi=>i.1=x)
 change #Y<=#X/r^2
 rcases Y.eN with y|⟨j,c⟩
 ·rw[y,cE];exact Nz _
 let⟨c,l⟩:=Fm.1 c
 let⟨p,f⟩:=Fm.1 c
 refine(Fl Ps ?_ ?_).t (Fm.1 (Fp.1 p).2).2
 ·intro i hi
  let⟨hi,e⟩:=Fm.1 hi
  let⟨s,d⟩:=Fm.1 hi
  refine Fm.2 ⟨(Fm.1 (Fp.1 s).2).1,?_⟩
  let H:=d.t f.s
  rw[d2,d2,l,e] at H
  exact sub_right_inj.1 H
 intro i hi j c h
 exact Pe ((Fm.1 hi).2.t (Fm.1 c).2.s) h
lemma OX X a r (I:Finset G):∑z∈I,#(b6 X a r z)<=#X^2:=by
 simp only[b6]
 rw[Fe _ I (d2 a)]
 exact(FF ..).t (by
  rw[FC,sq]
  exact NM (FF ..) (FF ..))
lemma BO(p:SP X D n C)(h:Bg X n r B m J)(H:0<r) a(z:G):#(b6 X a r z)<=m^2:=by
 refine(Bns ..).t ?_
 rw[p.basic.s3]
 apply No _ (pow_pos H 2)
 calc _=n*(r^2*(n/r^2)):=by ring
  _<=n*n:=Nm _ (Nv ..)
  _<=r^2*m^2:=by rw[←sq,←mul_pow];exact Np h.L6 _
section
variable{T:Nat}
structure gM(C B T n:Nat):Prop where
 bF:1000000<=T
 c4:C<=T
 err:B<=T
 log:gS (gS n)<=T
 wN:30*(T^6)^13<=n
lemma gM.pos(h:gM C B T n):0<T:=lt_of_lt_of_le (by simp) h.bF
lemma gM.nonempty(h:gM C B T n):0<n:=by
 have:=h.pos
 exact lt_of_lt_of_le (by bound) h.wN
lemma thn(M:SP X D n C)(h:SJ X n B)(t:gM C B T n)
  (p:E⊆X.offDiag)(A:R2 a b φ E)
  (F:E⊆T3 X a (T^6)×ˢ T3 X b (T^6)):3*T*#E<n^2:=by
 obtain⟨m,J,e⟩:=h _ (pow_pos t.pos 6) t.wN
 let r:=T^6;let i:=e;let j:=pow_pos t.pos 6;let k:=p;let v:=F;have c:r*#E^2<=C*(65079552*gS J+B)*n^4:=by
  have c:#(RR E s0 \ Vl X m J)<=8134944*(2*n^2)*(2*m)*gS J:=by
   let L (z):=b6 X a r z∪b6 X b r z
   let I:=(X×ˢ X).image (d2 a)
   have S:∑z∈I,#(L z)<=2*n^2:=calc
    _<=∑z∈I,(#(b6 X a r z)+#(b6 X b r z)):=Fs λz _=>FU ..
    _<=_:=by
     rw[Fd,←M.basic.s3,two_mul]
     exact Na (OX ..) (OX ..)
   have F (z)(_:z∈I):#(L z)<=(2*m)^2:=by
    refine(FU ..).t ((Na (BO M i j a z)
     (BO M i j b z)).t ?_)
    nlinarith
   refine le_trans (xv L i.vM le_rfl F (X:=X) (J:=J) ?_ ?_) (by gcongr)
   ·intro t T
    obtain⟨l,x⟩:=mem_sdiff.1 T
    obtain⟨⟨p,q⟩,j,rfl⟩:=Fi.1 l
    obtain⟨g,heq⟩:=Fm.1 j
    exact⟨AI (k (Fp.1 g).1) (k (Fp.1 g).2) heq,x⟩
   intro t T
   obtain⟨⟨p,q⟩,j,rfl⟩:=Fi.1 (mem_sdiff.1 T).1
   obtain⟨g,(heq:s0 p=s0 q)⟩:=Fm.1 j
   obtain⟨(hi:p∈E),(u:q∈E)⟩:=Fp.1 g
   obtain⟨H,k⟩:=Fp.1 (v hi)
   obtain⟨c,v⟩:=Fp.1 (v u)
   refine⟨d2 a (p.1,q.1),FM _ (Fp.2
    ⟨(Fm.1 H).1,(Fm.1 c).1⟩),Fu _ (Fm.2 ⟨Fp.2 ⟨H,c⟩,rfl⟩),Fr _ (Fm.2 ⟨Fp.2 ⟨k,v⟩,?_⟩)⟩
   have K:=(A _ hi).t ((congrArg φ heq).t (A _ u).s)
   change b p.2-b q.2=a p.1-a q.1
   apply sub_eq_zero.1
   rw[show b p.2-b q.2-(a p.1-a q.1)=(a q.1-b q.2)-(a p.1-b p.2) by abel,K,sub_self]
  have H:r*#(RR E s0)<=(65079552*gS J+B)*n^3:=by
   refine le_trans (Nm _ (fA
    (s:=RR E s0) (t:=Vl X m J))) ?_
   rw[mul_add]
   refine le_trans (Na (Nm _ c) i.DSC) ?_
   calc
    _=32539776*n^2*(r*m)*gS J+B*n^3:=by ring
    _<=32539776*n^2*(2*n)*gS J+B*n^3:=by gcongr _*?_*_+_;exact i.h0
    _=_:=by ring
  let K:=qC M k
  rw[←FI (sJ E s0) kl.injective] at K
  calc
   _<=r*(C*n*#(RR E s0)):=Nm _ K
   _=C*n*(r*#(RR E s0)):=by ring
   _<=C*n*((65079552*gS J+B)*n^3):=Nm _ H
   _=_:=by ring
 have f:gS J<=74*T:=by
  have:=Lw T (by decide:0<6)
  have H:gS T<=T+1:=tS (Nat.log_le_self _ _)
  have g:=t.log
  have l:=t.err
  have o:=e.uo
  have:=t.pos
  omega
 have H:9*C*(65079552*gS J+B)<T^4:=by
  have d:9*(65079552*74+1)<T^2:=by
   exact lt_of_lt_of_le (by simp) (Np t.bF 2)
  calc
   _<=9*T*(65079552*(74*T)+T):=by gcongr;exact t.c4;exact t.err
   _=9*(65079552*74+1)*T^2:=by ring
   _<T^2*T^2:=nO d (pow_pos t.pos _)
   _=_:=by ring
 by_contra! O
 have S:T^4*n^4<T^4*n^4:=calc
  _=T^4*(n^2)^2:=by ring
  _<=T^4*(3*T*#E)^2:=by gcongr
  _=9*(T^6*#E^2):=by ring
  _<=9*(C*(65079552*gS J+B)*n^4):=Nm _ c
  _=9*C*(65079552*gS J+B)*n^4:=by ring
  _<T^4*n^4:=nO H (pow_pos t.nonempty _)
 exact lt_irrefl _ S
section
def c0(E:Finset P1)(F:P1->G) z:=E.filter λe=>F e=z
lemma pea E (F:P1->G):∃z,∀w,#(c0 E F w)<=#(c0 E F z):=by
 let⟨z,_,Z⟩:=fe (insert 0 (E.image F)) (λw=>#(c0 E F w)) (insert_nonempty ..)
 refine⟨z,λw=>?_⟩
 rcases(c0 E F w).eN with h|⟨e,H⟩
 ·rw[h,cE];exact Nz _
 exact Z w (fO (Fi.2 ⟨e,(Fm.1 H).1,(Fm.1 H).2⟩))
def rq(X:Finset Complex)(a:Complex->G) r:=(X.image a).filter λz=>#X/r^2<zT X a z
lemma Da{u} E X (a:Complex->G)(h:0<r):∃z,#(E.filter λp=>a (u p)∈rq X a r)<=r^2*#(c0 E (a∘u) z):=by
 let⟨z,Z⟩:=pea E (a∘u)
 refine⟨z,le_trans (b:=#(rq X a r)*#(c0 E (a∘u) z)) ?_ (Nl _ (by
   let I:=rq X a r
   let d:=#X/r^2+1
   have x:#I*d<=#X:=calc
    _<=∑z∈I,zT X a z:=by
     simpa using Fs (s:=I) λz Z=>show d<=zT X a z from(Fm.1 Z).2
    _<=_:=by
     unfold zT
     rw[Fe _ I a]
     exact FF ..
   exact(Nat.lt_of_mul_lt_mul_right (x.tl (au _ (pow_pos h 2)))).le))⟩
 apply cY (a∘u) (λ_ x=>(Fm.1 x).2)
 intro w _
 refine(Fc ?_).t (Z w)
 intro i H
 exact Fm.2 ⟨(Fm.1 (Fm.1 H).1).1,(Fm.1 H).2⟩
end
lemma wS(l:SP X D n C)(c:0<n)(e:E⊆X.offDiag) (d:n^2<=3*T^13*#E){f:P1->Complex}(h:f=Pf∨f=Ps) (heq:∀i∈E,∀j∈E,s0 i=s0 j->a (f i)=a (f j)):∃z,n^2<=27*C*T^26*#(c0 E (a∘f) z):=by
 let⟨z,Z⟩:=pea E (a∘f)
 let S:=(let k:=a∘f;let m:=e;let p:=f;let q:=h;let r:∀t∈sJ E s0,k t.1=a (p t.2):=(λt H=>heq _ (Fp.1 (Fm.1 H).1).1 _ (Fp.1 (Fm.1 H).1).2 (Fm.1 H).2);let s:=Z;show #E^2<=C*n*(n*((#(c0 E (a∘f) z))*3)) by
  refine(qC l m).t (Nm _ ?_)
  rw[←l.basic.s3]
  refine cY (λt=>p t.2) ?_ ?_
  ·intro t h
   obtain⟨A,d,_⟩:=Fo.1 (m (Fp.1 (Fm.1 h).1).2)
   rcases q with rfl|rfl<;>assumption
  intro z _
  refine le_trans (b:=#(E.filter λe=>k e=a z)*3) (cY Pf ?_ ?_) (Nl _ (s _))
  ·intro t h
   obtain⟨h,c⟩:=Fm.1 h
   exact Fm.2 ⟨(Fp.1 (Fm.1 h).1).1,by rw[←c,r t h]⟩
  intro e _
  let Y:=((sJ E s0).filter λt=>p t.2=z).filter λt=>t.1=e
  have H (t:Tp)(h:t∈Y):t.1=e∧p t.2=z∧t.2.1∈X∧t.2.2∈X∧‖t.2.1-t.2.2‖=s0 e:=by
   obtain⟨h,c⟩:=Fm.1 h
   obtain⟨h,Z⟩:=Fm.1 h
   obtain⟨f,J⟩:=Fm.1 h
   obtain⟨A,d,_⟩:=Fo.1 (m (Fp.1 f).2)
   exact⟨c,Z,A,d,J.s.t (congrArg s0 c)⟩
  rcases q with rfl|rfl
  ·refine(Fl (λt=>t.2.2) ?_ ?_).t (l.pA z (s0 e))
   ·intro t h
    obtain⟨_,Z,_,d,c⟩:=H t h
    exact Fm.2 ⟨d,by rw[←Z,norm_sub_rev];exact c⟩
   intro t h u r e
   exact Pe ((H _ h).1.t (H _ r).1.s) (Pe ((H _ h).2.1.t (H _ r).2.1.s) e)
  refine(Fl (λt=>t.2.1) ?_ ?_).t (l.pA z (s0 e))
  ·intro t h
   obtain⟨_,Z,A,_,c⟩:=H t h
   exact Fm.2 ⟨A,by rw[←Z];exact c⟩
  intro t h u r e
  exact Pe ((H _ h).1.t (H _ r).1.s) (Pe e ((H _ h).2.1.t (H _ r).2.1.s)))
 refine⟨z,No ?_ (pow_pos c 2)⟩
 calc _<=(3*T^13*#E)^2:=by rw[←sq];exact Np d _
  _=(3*T^13)^2*#E^2:=mul_pow ..
  _<=_:=Nm _ S
  _=_:=by ring
def oH(a b:Complex->G)(E:Finset P1) n C T:=∃S⊆E,n^2<=27*C*T^26*#S∧∃x y,∀i∈S,a i.1=x∧b i.2=y
lemma Zb(v:SP X D n C)(h:SJ X n B)(f:gM C B T n)
  (e:E⊆X.offDiag)(M:R2 a b φ E)(o:n^2<=T*#E):oH a b E n C T:=by
 rcases(let k:=f;let m:=e;show(∃z,n^2<=3*T^13*#(c0 E (a∘Pf) z))∨(∃z,n^2<=3*T^13*#(c0 E (b∘Ps) z)) by
  let r:=T^6
  let f:0<r:=pow_pos k.pos 6
  let S:=E.filter λe=>e∈T3 X a r×ˢ T3 X b r
  let H:=E.filter λe=>a e.1∈rq X a r
  let K:=E.filter λe=>b e.2∈rq X b r
  let l:3*T*#S<n^2:=thn v h k ((Ff ..).t m) ((λi hi=>M i ((Ff ..) hi):R2 a b φ S))
    (λe m=>(Fm.1 m).2)
  let t:#E<=#S+#H+#K:=by
   let s:E⊆S∪H∪K:=by
    intro e c
    obtain⟨x,y,_⟩:=Fo.1 (m c)
    by_cases J:zT X a (a e.1)<=#X/r^2
    ·by_cases L:zT X b (b e.2)<=#X/r^2
     ·exact Fu _ (Fu _ (Fm.2
       ⟨c,Fp.2 ⟨Fm.2 ⟨x,J⟩,Fm.2 ⟨y,L⟩⟩⟩))
     exact Fr _ (Fm.2 ⟨c,Fm.2
      ⟨FM _ y,not_le.1 L⟩⟩)
    exact Fu _ (Fr _ (Fm.2 ⟨c,Fm.2
     ⟨FM _ x,not_le.1 J⟩⟩))
   exact(Fc s).t ((FU ..).t
    (Nd (FU ..) _))
  let A:n^2<=3*T*#H∨n^2<=3*T*#K:=by
   have c:=Nm T t
   rw[mul_add,mul_add] at c
   simp only[mul_assoc] at l⊢
   omega
  rcases A with c|c
  ·left
   let⟨z,Z⟩:=Da (u:=Pf) E X a f
   exact⟨z,c.t ((Nm _ Z).t (le_of_eq (by unfold r;ring)))⟩
  right
  let⟨z,Z⟩:=Da (u:=Ps) E X b f
  exact⟨z,c.t ((Nm _ Z).t (le_of_eq (by unfold r;ring)))⟩) with⟨x,g⟩|⟨y,l⟩
 ·have F (i)(hi:i∈c0 E (a∘Pf) x)
    (j)(c:j∈c0 E (a∘Pf) x)(H:s0 i=s0 j):b i.2=b j.2:=by
   obtain⟨hi,(eJ:a i.1=x)⟩:=Fm.1 hi
   obtain⟨c,(eK:a j.1=x)⟩:=Fm.1 c
   have d:=(M _ hi).t ((congrArg φ H).t (M _ c).s)
   rw[eJ,eK] at d
   exact sub_right_inj.1 d
  obtain⟨y,l⟩:=wS (a:=b) v f.nonempty ((Ff ..).t e) g
   (Or.inr rfl) F
  refine⟨_,(Ff ..).t (Ff ..),l,x,y,?_⟩
  intro i hi
  exact⟨(Fm.1 (Fm.1 hi).1).2,(Fm.1 hi).2⟩
 have F (i)(hi:i∈c0 E (b∘Ps) y)
   (j)(c:j∈c0 E (b∘Ps) y)(H:s0 i=s0 j):a i.1=a j.1:=by
  obtain⟨hi,(eJ:b i.2=y)⟩:=Fm.1 hi
  obtain⟨c,(eK:b j.2=y)⟩:=Fm.1 c
  have d:=(M _ hi).t ((congrArg φ H).t (M _ c).s)
  rw[eJ,eK] at d
  exact sub_left_inj.1 d
 obtain⟨x,g⟩:=wS (a:=a) v f.nonempty ((Ff ..).t e) l
  (Or.inl rfl) F
 refine⟨_,(Ff ..).t (Ff ..),g,x,y,?_⟩
 intro i hi
 exact⟨(Fm.1 hi).2,(Fm.1 (Fm.1 hi).1).2⟩
lemma aQ(u:SP X D n C)(h:SJ X n B)(t:gM C B T n) (e:E⊆X.offDiag)(l:∀i∈E,a i.1+b i.2=φ (s0 i)) (d:n^2<=T*#E):oH a b E n C T:=by
 have c:R2 a (-b) φ E:=by
  intro i J
  simpa using l i J
 obtain⟨S,j,s,x,y,H⟩:=Zb u h t e c d
 exact⟨S,j,s,x,-y,λi J=>⟨(H i J).1,by simpa using congrArg Neg.neg (H i J).2⟩⟩
end
end
section
open EuclideanGeometry
section
universe u v w
def AB(P:Finset Complex) n C B:=∀(T:Nat),gM C B T n->∀(G:Type u)[AddCommGroup G] (a b:Complex->G)(φ:Real->G)(E:Finset P1),E⊆P.offDiag-> (∀i∈E,a i.1+b i.2=φ (s0 i))->n^2<=T*#E-> oH a b E n C T
def IB P D n C B:=∀(α:Type u)(β:Type v)(γ:Type w)[DecidableEq α][DecidableEq β] (X Y:Finset Complex)(a:Complex->α)(b:Complex->β)(π:Real->γ)(A H T:Nat),F6 X a T A->F6 Y b T H->X⊆P->Y⊆P->0<A->0<H-> 30*(A*H)^13<=n->0<T->2*(2*T)^3<=n-> n<=T*#X->n<=T*#Y->F3 (X×ˢ Y) a b π-> (∀k:Nat,LC n T C B (max A H)<k-> T*#(rF (X×ˢ Y) D π k)<#X*#Y)∧(∀k:Nat,LC n (2*T) C B (max A H)<k-> T*#(ER (X×ˢ Y) π (k*(2*T)))<#X*#Y)
end
end
end NY.Lb
end
section
open Finset
open scoped Classical
namespace NY.Sign
section
open NY.Sw NY.Sw.oo
variable{X Y U P:Finset Complex}{n C B T K M N L r k m:Nat} {D:Finset Real}{E:Finset P1}
section
def Ck{α β:Type*}[DecidableEq β](X:Finset α)(v:α->β)(M h:Nat):=∀z,M*#(X.filter (λx=>v x=z))<=h
section GC
variable{α β:Type*}[DecidableEq β]{A V:Finset α}{v:α->β}
lemma Ck.r0(h:Ck A v M n)(u:V⊆A):Ck V v M n:=λz=>(Nm _ (Fc (ff _ u))).t (h z)
lemma Ck.wZ(h:Ck A v M n)(e:n<=m):Ck A v M m:=λz=>(h z).t e
lemma Ck.t5(h:Ck A v M n) Y:M*#(A.filter (λx=>v x∈Y))<=#Y*n:=have H:=Fs (s:=Y) λz _=>h z;by rwa[←fm,Fe _ _ v,FN,smul_eq_mul] at H
lemma Ck.s3(h:Ck A v M n):M*#A<=#(A.image v)*n:=by simpa only[FO (λ_ x=>FM v x)] using h.t5 (A.image v)
end GC
structure Pl where
 F:Type
 [field:Field F] [fnt:Fintype F] O9:ringChar F≠2
 c:F
 dH:c^2-4≠0
 X:Finset Complex
 V:Complex->F×F
 R:Real->F
 eval:∀x∈X,∀y∈X,R (s0 (x,y))=delta c (V x) (V y)
instance (u:Pl):Field u.F:=u.field
instance (u:Pl):Fintype u.F:=u.fnt
namespace Pl
variable{u:Pl}{x y:Complex}
def q(u:Pl):=Ft u.F
lemma pos(u:Pl):0<u.q:=fY
def g0(u:Pl)(n K:Nat):=Ck u.X u.V (u.q^2) (K*n)
end Pl
variable{ι:Type}{p:ι->Pl}{I J:Finset ι}{i j:ι}
def LV(p:ι->Pl)(I:Finset ι) Y:=∀i∈I,Y⊆(p i).X
def m2(p:ι->Pl) I:=∏i∈I,(p i).q
abbrev V0(p:ι->Pl)(I:Finset ι):=∀i:I,(p i.1).F×(p i.1).F
abbrev Den(p:ι->Pl)(I:Finset ι):=∀i:I,(p i.1).F
def L3 p(I:Finset ι)(x:Complex):V0 p I:=λi=>(p i.1).V x
def val p(I:Finset ι)(d:Real):Den p I:=λi=>(p i.1).R d
lemma Yq{x y}:L3 p I x=L3 p I y↔∀i∈I,(p i).V x=(p i).V y:=⟨λh i hi=>congrFun h ⟨i,hi⟩,λh=>funext (λi=>h _ i.2)⟩
lemma v3{x y}:val p I x=val p I y↔∀i∈I,(p i).R x=(p i).R y:=⟨λh i hi=>congrFun h ⟨i,hi⟩,λh=>funext (λi=>h _ i.2)⟩
lemma KN(h:LV p I Y):Lb.F3 (Y×ˢ Y) (L3 p I) (L3 p I) (val p I):=by
 intro t b u U H a
 let⟨x,y⟩:=Fp.1 b
 let⟨z,w⟩:=Fp.1 U
 refine v3.2 λi hi=>?_
 rw[(p i).eval _ (h _ hi x) _ (h _ hi y),(p i).eval _ (h _ hi z) _ (h _ hi w),Yq.1 H i hi,Yq.1 a i hi]
lemma dU p(I:Finset ι):0< m2 p I:=prod_pos λi _=>(p i).pos
lemma dnc p(I:Finset ι):Ft (Den p I)=m2 p I:=by
 rw[iy]
 exact fh I (λi=>(p i).q)
lemma vcc p(I:Finset ι):Ft (V0 p I)=(m2 p I)^2:=by
 rw[iy,m2,←prod_pow]
 simp[cP,sq]
 exact fh I (λi=>(p i).q*(p i).q)
end
section
variable{ι:Type}{p:ι->Pl}{I J:Finset ι}{i j:ι}
def Bi p(I:Finset ι)(y:Complex)(d:Den p I):Finset (V0 p I):=Fintype.piFinset (λi:I=>nV.filter (λz=>delta (p i.1).c z ((p i.1).V y)=d i))
lemma Ve p (I:Finset ι) y d:#(Bi p I y d)<=m2 p I*2^#I:=by
 unfold Bi
 rw[Fintype.card_piFinset]
 calc _<=∏i:I,(p i.1).q*2:=Fj (λi _=>Yd ..)
  _=_:=by
   rw[pd,pc,cU,cC]
   exact congrArg (·*2^#I) (fh I (λi=>(p i).q))
lemma Xm{x y}(h:LV p I Y)(H:x∈Y)(a:y∈Y):L3 p I x∈Bi p I y (val p I (s0 (x,y))):=by
 refine Fintype.mem_piFinset.2 λi=>Fm.2 ⟨FV _,?_⟩
 exact((p i).eval _ (h _ i.2 H) _ (h _ i.2 a)).s
lemma eca(h:LV p I Y)(c:#Y<=n) (u:Ck Y (L3 p I) ((m2 p I)^2) (K*n)):Ck (Y×ˢ Y) (λt=>val p I (s0 t)) (m2 p I) (2^#I*K*n^2):=by
 intro d
 let Z:=(Y×ˢ Y).filter (λt=>val p I (s0 t)=d)
 let L (y:Complex):=Y.filter (λx=>val p I (s0 (x,y))=d)
 let b:#Z<=#(Y.sigma L):=by
  refine Fl (λt=>⟨t.2,t.1⟩) ?_ ?_
  ·intro t H
   let⟨H,T⟩:=Fm.1 H
   let⟨f,a⟩:=Fp.1 H
   exact fM.2 ⟨a,Fm.2 ⟨f,T⟩⟩
  intro⟨x,y⟩ H ⟨g,l⟩ u e
  simpa[Sigma.mk.injEq,and_comm] using e
 refine(Nm _ b).t ?_
 rw[nT,fm]
 calc
  _<=∑ _y∈Y,2^#I*(K*n):=Fs λy a=>by
   have e:Y.filter (λx=>val p I (s0 (x,y))=d)⊆ Y.filter (λx=>L3 p I x∈Bi p I y d):=by
    intro x H
    obtain⟨H,e⟩:=Fm.1 H
    exact Fm.2 ⟨H,e ▸ Xm h H a⟩
   apply No _ (dU p I)
   rw[←mul_assoc,←sq,←mul_assoc _]
   exact(Nm _ (Fc e)).t ((u.t5 _).t (Nl _ (Ve ..)))
  _=#Y*(2^#I*(K*n)):=by simp
  _<=n*(2^#I*(K*n)):=Nl _ c
  _=_:=by ring
def rcd p(I J:Finset ι) e:=(e.2,val p I (s0 e),L3 p J e.1)
def men p(I J:Finset ι)(E:Finset P1):=E.image (rcd p I J)
lemma mnc(h:LV p I Y)(f:J⊆I)(c:E⊆Y×ˢ Y):#(men p I J E)<=#Y*#(E.image (λt=>val p I (s0 t)))*(m2 p J*2^#J):=by
 let L:=E.image (λt=>val p I (s0 t))
 let Z:=men p I J E
 let T (t:Complex×Den p I×V0 p J):=(t.1,t.2.1)
 let q (t)(a:t∈Z):T t∈Y×ˢ L:=by
  obtain⟨e,H,rfl⟩:=Fi.1 a
  exact Fp.2 ⟨(Fp.1 (c H)).2,FM _ H⟩
 change #Z<=#Y*#L*_
 rw[←FC]
 refine RD.lK T q ?_
 rintro⟨y,d⟩ _
 refine(Fl (λt=>t.2.2) ?_ ?_).t (Ve p J y (λj=>d ⟨j.1,f j.2⟩))
 ·intro t a
  let⟨a,b⟩:=Fm.1 a
  obtain⟨e,H,rfl⟩:=Fi.1 a
  change(e.2,val p I (s0 e))=(y,d) at b
  let⟨rfl,rfl⟩:=Prod.mk.inj b
  let⟨x,w⟩:=Fp.1 (c H)
  exact Xm (λj l=>h j (f l)) x w
 intro t a u hu e
 grind
lemma Ck.cq{α}[DecidableEq α]{v:Complex->α}(u:Ck Y v M K):M*#(RD.sJ Y v)<=#Y*K:=by
 let L x:=Y.filter (λy=>v y=v x)
 let H:#(RD.sJ Y v)<=#(Y.sigma L):=by
  refine Fl (λt=>⟨t.1,t.2⟩) ?_ ?_
  ·intro t h
   let⟨h,V⟩:=Fm.1 h
   let⟨a,b⟩:=Fp.1 h
   exact fM.2 ⟨a,Fm.2 ⟨b,V.s⟩⟩
  intro⟨x,y⟩ h ⟨c,d⟩ u e
  simpa[Sigma.mk.injEq] using e
 refine(Nm _ H).t ?_
 rw[nT,fm]
 exact(Fs (s:=Y) (λx _=>u (v x))).t (by simp)
def JW p(I J:Finset ι) Y:=(RD.sJ Y (L3 p J)).filter (λt=>L3 p I t.1≠L3 p I t.2)
def eqp(u:Pl)(Y:Finset Complex)(t:P1):=Y.filter (λz=>u.R (s0 (t.1,z))=u.R (s0 (t.2,z)))
lemma xq(hi:i∈I)(a:∀j∈I,j≠i->j∈J)(h:LV p I Y) (u:Ck Y (L3 p J) (N^2) (T*n))(d:#Y<=n)(F:(p i).g0 n T):N^2*(p i).q*#((JW p I J Y).sigma (eqp (p i) Y))<=T^2*n^3:=by
 let Z:=JW p I J Y
 let e (t:P1)(H:t∈Z):(p i).q*#(eqp (p i) Y t)<=T*n:=by
  let⟨H,b⟩:=Fm.1 H
  let⟨H,e⟩:=Fm.1 H
  let⟨x,y⟩:=Fp.1 H
  let f:=p i;let g:=h _ hi;let k:f.V t.1≠f.V t.2:=(λl=>b (Yq.2 ?_));let L:=nV.filter (λz=>delta f.c (f.V t.1) z=delta f.c (f.V t.2) z)
  have S:#L<=f.q:=ZU f.dH k
  have s:(Y.filter (λz=>f.R (s0 (t.1,z))=f.R (s0 (t.2,z))))⊆ Y.filter (λz=>f.V z∈L):=by
   intro z Z
   obtain⟨Z,H⟩:=Fm.1 Z
   rw[f.eval _ (g x) _ (g Z),f.eval _ (g y) _ (g Z)] at H
   exact Fm.2 ⟨Z,Fm.2 ⟨FV _,H⟩⟩
  apply No _ f.pos
  rw[←mul_assoc,←sq]
  exact(Nm _ (Fc s)).t (((Ck.r0 F g).t5 L).t (Nl _ S))
  intro j c
  by_cases K:j=i
  ·exact K.s ▸ l
  exact Yq.1 e _ (a j c K)
 let S:N^2*#Z<=n*(T*n):=(Nm _ (FF ..)).t (u.cq.t (Nl _ d))
 rw[nT,mul_assoc,fm]
 calc _<=_:=Nm _ (Fs e)
  _=N^2*#Z*(T*n):=by simp[mul_assoc]
  _<=_:=Nl _ S
  _=_:=by ring
structure R1(n C B T:Nat):Prop where
 rg:1000000<=T
 num:C<=T
 uT:B<=T
 log:gS n<=T
 l6:2*(2*T)^3<=n
lemma R1.pos(h:R1 n C B T):0<T:=lt_of_lt_of_le (by simp) h.rg
lemma LN(e:m<=n):gS m<=gS n:=tS (NH e)
lemma Sml(h:R1 n C B T)(a:0<M)(b:M<=n):Lb.LC n (2*T) C B M<T^16*Nq M:=by
 let g:=h.pos
 let c:=(LN b).t h.log
 let d:=(LN (show gS n<=n by
  exact ts (tG 2 (a.te b).ne'))).t h.log
 let H:B<=T^3:=h.uT.t (NS (by decide) _)
 let e:195238656*(2*T)^2*(B+12*gS M+gS (gS n))+B<=12000000000*T^3:=by
  have f:B+12*gS M+gS (gS n)<=14*T:=by have:=h.uT;omega
  refine(Na (Nm _ f) H).t ?_
  nlinarith only[Nz (T^3)]
 let hp:=sP.2 a
 unfold Lb.LC
 calc _<=16*(2*T)^6*Nq M*T*(12000000000*T^3):=NM (Nm _ h.num) e
  _=(16*2^6*12000000000)*(T^10*Nq M):=by ring
  _<T^6*(T^10*Nq M):=nO (lt_of_lt_of_le (by decide:16*2^6*12000000000<(1000000:Nat)^6) (Np h.rg _)) (by positivity)
  _=_:=by ring
lemma Vu{γ} E(π:Real->γ) k:#((E \ Lb.ER E π k).image (λt=>π (s0 t)))<=k:=by
 rcases E.eN with h|h
 ·simp[h]
 let L:=(E \ Lb.ER E π k).image (λt=>π (s0 t))
 apply NO _ (fC.2 h)
 calc _=∑ _v∈L,#E:=by simp[L]
  _<=∑v∈L,k*#(E.filter (λt=>π (s0 t)=v)):=by
   refine Fs ?_
   intro v T
   obtain⟨t,H,rfl⟩:=Fi.1 T
   let⟨H,a⟩:=mem_sdiff.1 H
   exact(lt_of_not_ge (λe=>a (Fm.2 ⟨H,e⟩))).le
  _<=_:=by
   rw[←fm,Fe _ _ (λt=>π (s0 t))]
   exact Nm _ (FF ..)
lemma JG{α β γ:Type}[DecidableEq α][DecidableEq β] {a:Complex->α}{b:Complex->β}{p:Real->γ}{A H:Nat} (i:Lb.IB.{0,0,0} P D n C B)(h:R1 n C B T) (l:Lb.F6 X a T A)(o:Lb.F6 Y b T H)(u:X⊆P)(v:Y⊆P) (c:0<A)(d:0<H)(g:30*(A*H)^13<=n) (x:n<=T*#X)(y:n<=T*#Y)(F:Lb.F3 (X×ˢ Y) a b p):∃E⊆X×ˢ Y,#X*#Y<=2*#E∧#(E.image (λe=>p (s0 e)))<=T^18*Nq (max A H):=by
 let k:=T^16*Nq (max A H)
 have Q:0< max A H:=c.te (le_max_left ..)
 have q:max A H<=n:=(max_le (Nr _ d) (Nt _ c)).t ((NS (by decide:13≠0) _).t (by omega))
 let Z:=Lb.ER (X×ˢ Y) p (k*(2*T))
 have s:T*#Z<#X*#Y:=(i _ _ _ X Y a b p A H T l o u v c d g h.pos h.l6 x y F).2 k (Sml h Q q)
 refine⟨(X×ˢ Y) \ Z,fS,?_,(Vu ..).t ?_⟩
 ·have f:=(Nl #Z (show 2<=T from(by decide:2<=1000000).t h.rg)).t s.le
  rw[cS (show Z⊆X×ˢ Y from Ff ..),FC]
  omega
 calc _<=k*(T*T):=Nm _ (Nl _ (le_trans (by decide) h.rg))
  _=_:=by unfold k;ring
end
section
variable{q W Z R e:Nat}
section
lemma sqz(h:4<=T)(b:0<n)(H:0<N) (u:n^2<=2*T^2*e)(w:W<=n*T^19*R*N) (l:e^2<=W*Z) (z:M*(N^2*q)*Z<=N^2*q*(T*n^3)+M*(T^2*n^3)):M*N*q<=T^26*R*(N^2*q+M):=by
 have c:0<T:=by omega
 have a:T<=T^2:=NS (by simp) _
 have s:M*(N^2*q)*Z<=(N^2*q+M)*(T^2*n^3):=by
  rw[add_mul]
  exact z.t (Na (by gcongr) (le_refl _))
 apply NO _ (show 0<n^4*N by bound)
 calc _=M*(N^2*q)*(n^2)^2:=by ring
  _<=_:=Nm _ (Np u 2)
  _=M*(N^2*q)*((2*T^2)^2*e^2):=by rw[mul_pow]
  _<=_:=Nm _ (Nm _ (l.t (Nl _ w)))
  _=4*(T^23*n*R*N)*(M*(N^2*q)*Z):=by ring
  _<=_:=NM (Nl _ h) s
  _=_:=by ring
lemma plr(d:4<=T)(a:0<M)(b:0<N)(c:0<q) (H:R^2<=M)(C:M*N*q<=T^26*R*(N^2*q+M)):M<=T^54*N^2∨(N*q)^2<=T^54*M:=by
 have f:0<T:=by omega
 have i:2*T^26<=T^27:=by rw[pow_succ' T 26];exact Nl _ (by omega)
 rw[mul_add] at C
 by_cases he:T^26*R*M<=T^26*R*(N^2*q)
 ·left
  have h:M<=T^27*R*N:=by
   apply NO _ (nP b c)
   calc _=M*N*q:=by ring
    _<=_:=C
    _<=2*(T^26*R*(N^2*q)):=by omega
    _=2*T^26*(R*N*(N*q)):=by ring
    _<=_:=Nl _ i
    _=_:=by ring
  apply NO _ a
  calc _=M^2:=(sq _).s
   _<=_:=Np h 2
   _=T^54*N^2*R^2:=by ring
   _<=_:=Nm _ H
 right
 have h:N*q<=T^27*R:=by
  apply NO _ a
  calc _=M*N*q:=by ring
   _<=_:=C
   _<=2*(T^26*R*M):=by omega
   _=2*T^26*(R*M):=by ring
   _<=_:=Nl _ i
   _=_:=by ring
 exact(Np h 2).t (by rw[mul_pow,←pow_mul];exact Nm _ H)
lemma xM(t:4<=T)(d:0<r)(b:0<N)(c:T^32*r<=q) (h:(N*q)^2<=T^2*M*r^2):¬M<=T^54*N^2:=by
 intro H
 let f:0<T:=by omega
 let a:T^64<=T^56:=by
  apply NO _ (show 0<N^2*r^2 by bound)
  calc _=(N*(T^32*r))^2:=by ring
   _<=(N*q)^2:=by gcongr
   _<=_:=h
   _<=_:=Nl _ (Nm _ H)
   _=_:=by ring
 exact(Nh (by omega:1<T) (by decide:56<64)).ng a
variable{ι:Type}{p:ι->Pl}{I J:Finset ι}{i j:ι}
lemma SAT(hi:Lb.IB.{0,0,0} P D n C B)(h:R1 n C B T)
  (y:Y⊆P)(g:#Y<=n)(o:0<n)(d:n<=T*#Y)
  (f:0<M)(w:30*(M*M)^13<=n)
  (A:Lb.F6 Y (L3 p I) T M)(l:LV p I Y)
  (Ht:i∈I)(G:J⊆I)(v:∀j∈I,j≠i->j∈J)(hc:#J<=4)
  (Q:Ck Y (L3 p J) ((m2 p J)^2) (T*n))
  (hg:(p i).g0 n T)(S:0<r)(O:T^32*r<=(p i).q)
  (hw:(m2 p J*(p i).q)^2<=T^2*M*r^2):(m2 p J*(p i).q)^2<=T^54*M:=by
 obtain⟨E,u,b,H⟩:=JG hi h A A y y f f w d d (KN l)
 rw[max_self] at H
 have c:n^2<=2*T^2*#E:=calc
  _<=_:=Np d 2
  _=T^2*(#Y*#Y):=by ring
  _<=_:=Nm _ b
  _=_:=by ring
 have a:#(E.image (λe=>val p I (s0 e)))<=T^18*Nq M:=(by rwa[Subsingleton.elim (λa b=>Fintype.decidablePiFintype a b) (λa b=>Classical.propDecidable (a=b))])
 have K:#(men p I J E)<=n*T^19*Nq M*m2 p J:=by
  calc
   _<=_:=mnc l G u
   _<=n*(T^18*Nq M)*(m2 p J*T):=NM (NM g a) (Nm (m2 p J) ((NL (by decide) hc).t ((by decide:2^4<=1000000).t h.rg)))
   _=_:=by ring
 have x:Ck Y (L3 p I) M (T*n):=λz=>(A.XH z).t (Nm _ g)
 have s:=le_trans (by decide:4<=1000000) h.rg
 have V:=sqz s o (dU p J) c K
  (RD.cw E (rcd p I J)) (by
   let W:=RD.sJ E (rcd p I J)
   let A:=W.filter (λt=>L3 p I t.1.1=L3 p I t.2.1)
   let B:=W.filter (λt=>¬L3 p I t.1.1=L3 p I t.2.1)
   have d:#A+#B=#W:=FA _
   have k (t:P1×P1)(a:t∈W):t.1.1∈Y∧t.2.1∈Y∧t.1.2∈Y∧t.1.2=t.2.2∧val p I (s0 t.1)=val p I (s0 t.2)∧L3 p J t.1.1=L3 p J t.2.1:=by
    obtain⟨a,L⟩:=Fm.1 a
    obtain⟨G,F⟩:=Fp.1 a
    obtain⟨y,g⟩:=Prod.mk.inj L
    exact⟨(Fp.1 (u G)).1,(Fp.1 (u F)).1,(Fp.1 (u G)).2,y,Prod.mk.inj g⟩
   have w:#A<=#((RD.sJ Y (L3 p I))×ˢ Y):=by
    refine Fl (λt=>((t.1.1,t.2.1),t.1.2)) ?_ ?_
    ·intro t a
     obtain⟨a,o⟩:=Fm.1 a
     obtain⟨x,Z,y,_⟩:=k t a
     exact Fp.2 ⟨Fm.2 ⟨Fp.2 ⟨x,Z⟩,o⟩,y⟩
    intro t a u Q e
    obtain⟨b,H⟩:=Prod.mk.inj e
    obtain⟨x,Z⟩:=Prod.mk.inj b
    exact Pe (Pe x H) (Pe Z
     ((k _ (Fm.1 a).1).2.2.2.1.s.t (H.t (k _ (Fm.1 Q).1).2.2.2.1)))
   have S:#B<=#((JW p I J Y).sigma (eqp (p i) Y)):=by
    refine Fl (λt=>⟨(t.1.1,t.2.1),t.1.2⟩) ?_ ?_
    ·intro t a
     obtain⟨a,o⟩:=Fm.1 a
     obtain⟨x,Z,y,L,g,V⟩:=k t a
     refine fM.2 ⟨Fm.2 ⟨Fm.2 ⟨Fp.2 ⟨x,Z⟩,V⟩,o⟩,Fm.2 ⟨y,?_⟩⟩
     change(p i).R (s0 (t.1.1,t.1.2))=(p i).R (s0 (t.2.1,t.1.2))
     conv_rhs=>rw[L]
     exact v3.1 g _ Ht
    intro t a u Q e
    have b:(t.1.1,t.2.1)=(u.1.1,u.2.1):=congrArg Sigma.fst e
    have H:t.1.2=u.1.2:=congrArg (λz:(_:P1)×Complex=>z.2) e
    obtain⟨x,Z⟩:=Prod.mk.inj b
    exact Pe (Pe x H) (Pe Z
     ((k _ (Fm.1 a).1).2.2.2.1.s.t (H.t (k _ (Fm.1 Q).1).2.2.2.1)))
   rw[FC] at w
   have c:M*#A<=T*n^3:=calc
    _<=_:=Nm _ w
    _=M*#(RD.sJ Y (L3 p I))*#Y:=(mul_assoc ..).s
    _<=_:=NM (x.cq.t (Nl _ g)) g
    _=_:=by ring
   have f:=(Nm _ S).t (xq Ht v l Q g hg)
   rw[←d,mul_add,mul_assoc M _ #A,mul_assoc M _ #B]
   exact Na (by rw[mul_left_comm];exact Nm _ c)
    (Nm _ f))
 exact(plr s f (dU p J) (p i).pos (nQ M) V).rl
  (xM s S (dU p J) O hw)
end
end
section
variable{α:Type}[DecidableEq α]{v:Complex->α}{x:Complex}
def l3(Y:Finset Complex)(v:Complex->α) x:=tg 2 #(Y.filter (λy=>v y=v x))
def b6(Y:Finset Complex)(v:Complex->α) j:=Y.filter λx=>l3 Y v x=j
def TQ(Y:Finset Complex)(v:Complex->α) n T:=Y.filter λx=>n<=T*#(b6 Y v (l3 Y v x))
lemma WQ Y(v:Complex->α) k:b6 Y v k⊆Y:=Ff ..
lemma Vk Y(v:Complex->α) n T:TQ Y v n T⊆Y:=Ff ..
lemma bnc(v:Complex->α)(T:Nat)(b:#Y<=n):#(Y \ TQ Y v n T)*T<=gS n*n:=by
 let Z:=Y \ TQ Y v n T
 have a (x:Complex)(H:x∈Z):l3 Y v x∈range (gS n):=FR.2 (Nu (NH ((FF ..).t b)))
 let e (j:Nat):#(Z.filter _)*T<=n:=by
  let W:=Z.filter (λx=>l3 Y v x=j)
  rcases W.eN with h|⟨x,H⟩
  ·change #W*T<=_
   simp[h]
  let⟨H,J⟩:=Fm.1 H
  let⟨H,a⟩:=mem_sdiff.1 H
  have u:T*#(b6 Y v _)<n:=lt_of_not_ge (λh=>a (Fm.2 ⟨H,h⟩))
  rw[J] at u
  rw[mul_comm]
  exact(Nm _ (Fc (ff _ fS))).t u.le
 have l:=Fs (s:=range (gS n)) (λj _=>e j)
 rwa[←sM,Fe,FO a,FN,smul_eq_mul,cr] at l
abbrev bf{k:Nat}(h:x∈b6 Y v k):=show(b6 Y v k).filter (λy=>v y=v x)=_ by
 refine Subset.antisymm (ff _ (WQ ..)) ?_
 intro y H
 let⟨H,T⟩:=Fm.1 H
 let e:l3 Y v y=l3 Y v x:=by unfold l3;rw[T]
 exact Fm.2 ⟨Fm.2 ⟨H,e.t (Fm.1 h).2⟩,T⟩
lemma ZT(Y:Finset Complex)(v:Complex->α)(k:Nat)(b:2<=T):Lb.F6 (b6 Y v k) v T #((b6 Y v k).image v):=by
 let Z:=b6 Y v k
 let W:=Z.image v
 have t:#W*2^k<=#Z:=by
  (let d:∀x∈Z,v x∈W:=λ_ h=>FM _ h;let g:∀y∈W,(2^k)<=#(Z.filter λx=>v x=y):=?_
   have e:=Fs g
   rwa[FN,smul_eq_mul,Fe,FO d] at e)
  intro z H
  obtain⟨x,h,rfl⟩:=Fi.1 H
  rw[bf h,←(Fm.1 h).2]
  have e:x∈Y.filter (λy=>v y=v x):=Fm.2 ⟨(Fm.1 h).1,rfl⟩
  exact Nw _ (fC.2 ⟨x,e⟩).ne'
 refine⟨le_rfl,?_⟩
 intro z
 by_cases H:z∈W
 ·obtain⟨x,h,rfl⟩:=Fi.1 H
  have a:#(Z.filter (λy=>v y=v x))<=2^k*2:=by
   rw[bf h,←pow_succ]
   rw[←(Fm.1 h).2]
   exact(NW (by decide:1<2) _).le
  exact(Nm #W a).t (by rw[←mul_assoc,mul_comm _ 2];exact NM b t)
 have e:Z.filter _=∅:=Fq (λy c=>H (Fi.2 ⟨y,Fm.1 c⟩))
 change #W*#(Z.filter _)<=_
 simp[e]
lemma thc(e:#Y<=n)(f:2<=T) (h:∀k,n<=T*#(b6 Y v k)->N<=K*#((b6 Y v k).image v)):Ck (TQ Y v n T) v N (K*(T*n)):=by
 intro z
 set Z:=(TQ Y v n T).filter (λy=>v y=z)
 rcases Z.eN with a|⟨x,g⟩
 ·simp[a]
 obtain⟨H,rfl⟩:=Fm.1 g
 let k:=l3 Y v x
 have d:=h k (Fm.1 H).2
 have c:x∈b6 Y v k:=Fm.2 ⟨(Fm.1 H).1,rfl⟩
 have b:Z⊆(b6 Y v k).filter (λy=>v y=v x):=by
  rw[bf c]
  exact ff _ (Vk ..)
 refine(NM d (Fc b)).t ?_
 rw[mul_assoc]
 exact Nm _ (((ZT Y v k f).XH _).t (Nm _ ((Fc (WQ ..)).t e)))
end
section
variable{ι:Type}{p:ι->Pl}{I J:Finset ι}{i j:ι}
lemma LV.sub(h:LV p I Y)(x:X⊆Y)(H:J⊆I):LV p J X:=λi hi=>x.t (h i (H hi))
lemma uI p(hi:i∈I):m2 p (I.erase i)*(p i).q=m2 p I:=prod_erase_mul _ _ hi
def r0 p(h:J⊆I)(v:V0 p I):V0 p J:=λj=>v ⟨j.1,h j.2⟩
def Gf p(I:Finset ι) n:=30*((m2 p I)^2*(m2 p I)^2)^13<=n
lemma Gf.sub(h:Gf p I n)(H:J⊆I):Gf p J n:=by
 let a:m2 p J<=m2 p I:=tV (dU p I) (prod_dvd_prod_of_subset _ _ _ H)
 unfold Gf at*
 exact le_trans (by gcongr) h
def gN(K:Nat) d:=K^(5*55^d)
lemma Qj K d:gN K (d+1)=gN K d^55:=by rw[gN,gN,pow_succ 55,←mul_assoc,pow_mul]
lemma GO(H:0<K){a b}(h:a<=b):gN K a<=gN K b:=NL H (Nm _ (NL (by decide:0<55) h))
lemma qG(h:0<K) m:K^5<=gN K m:=by simpa[gN,pow_zero,mul_one] using GO h (Nz m)
lemma gB(h:0<K) m:K<=gN K m:=(NS (by decide:5≠0) _).t (qG h m)
structure P8(n C B K:Nat):Prop where
 range:R1 n C B K
 l6:2*(2*gN K 4)^3<=n
lemma P8.pos(h:P8 n C B K):0<K:=h.range.pos
lemma P8.psn(h:P8 n C B K):0<n:=by
 have:=h.pos
 exact lt_of_lt_of_le (by bound) h.range.l6
lemma P8.up(h:P8 n C B K)(H:m<=4):R1 n C B (gN K m):=by
 have e:=gB h.pos m
 exact⟨h.range.rg.t e,h.range.num.t e,h.range.uT.t e,h.range.log.t e,(Nm _ (Np (Nm _ (GO h.pos H)) _)).t h.l6⟩
def S7(p:ι->Pl)(I:Finset ι) K:=∀i∈I,∀j∈I,i≠j-> gN K 4*(p j).q<=(p i).q∨gN K 4*(p i).q<=(p j).q
lemma S7.sub(h:S7 p I K)(H:J⊆I):S7 p J K:=λi hi j a=>h i (H hi) j (H a)
lemma Wl(h:#I<=1)(H:0<K)(f:#Y<=n) (l:LV p I Y)(g:∀i∈I,(p i).g0 n K):Ck Y (L3 p I) ((m2 p I)^2) (gN K m*n):=by
 rcases I.eN with b|⟨i,hi⟩
 ·subst I
  intro z
  rw[m2,prod_empty,one_pow,one_mul]
  exact((FF ..).t f).t (Nt _ (H.te (gB H m)))
 let e:=eq_singleton_iff_unique_mem.2 ⟨hi,λ_ d=>nD.1 h _ d _ hi⟩
 have c:m2 p I=(p i).q:=by rw[e,m2,prod_singleton]
 intro z
 rw[c]
 refine le_trans ?_ ((Ck.r0 (g _ hi) (l _ hi)).wZ (Nl n (gB H m)) (z ⟨i,hi⟩))
 exact Nm _ (Fc (λx a=>Fm.2 ⟨(Fm.1 a).1,congrFun (Fm.1 a).2 ⟨i,hi⟩⟩))
lemma dlt(h:X⊆Y)(u:U⊆Y)(Z:P⊆X∩U) (x:#(Y \ X)*K^4<=3^m*n)(hu:#(Y \ U)*K^4<=3^m*n) (z:#((X∩U) \ P)*K^4<=n):#(Y \ P)*K^4<=3^(m+1)*n:=by
 have e:#(Y \ P)<=#(Y \ X)+#(Y \ U)+#((X∩U) \ P):=by
  rw[cS h,cS u,cS Z,cS (Z.t (FL.t h))]
  have a:=card_union_add_card_inter X U
  have hc:=Fc (uS h u)
  omega
 have hp:n<=3^m*n:=Nt _ (by simp)
 have H:=Nl (K^4) e
 rw[add_mul,add_mul] at H
 rw[pow_succ' 3 m,mul_assoc]
 omega
lemma jn(o:Lb.IB.{0,0,0} P D n C B)(h:P8 n C B K)
  (y:Y⊆P)(a:#Y<=n)
  (e:Gf p I n)(l:LV p I Y)(Q:∀i∈I,(p i).g0 n K)
  (hs:S7 p I K)(hc:#I<=m)(f:m<=4):∃Z⊆Y,#(Y \ Z)*K^4<=3^m*n∧Ck Z (L3 p I) ((m2 p I)^2) (gN K m*n):=by
 induction m generalizing I with
 | zero=>exact⟨Y,Subset.refl _,by simp,Wl (by omega) h.pos a l Q⟩
 | succ m ih=>
  by_cases T:#I<=1
  ·exact⟨Y,Subset.refl _,by simp,Wl T h.pos a l Q⟩
  obtain⟨i,S,j,H,v⟩:=(let k:=h.pos;show ∃i∈I,∃j∈I,gN K m^32*(p j).q<=(p i).q by
   obtain⟨i,S,j,a,H⟩:=oc.1 (lt_of_not_ge T)
   have c:gN K m^32<=gN K 4:=by
    refine le_trans ?_ (GO k f)
    rw[Qj]
    exact NL (k.te (gB k _)) (by decide)
   rcases hs i S j a H with e|e
   ·exact⟨i,S,j,a,(Nl _ c).t e⟩
   exact⟨j,a,i,S,(Nl _ c).t e⟩)
  have d (i:ι)(S:i∈I):=ih (I:=I.erase i)
   (e.sub (es ..)) (l.sub (Subset.refl _) (es ..))
   (λj H=>Q _ (fE.1 H).2) (hs.sub (es ..))
   (by rw[cm S];omega) (by omega)
  obtain⟨X,x,c,g⟩:=d _ S
  obtain⟨U,L,b,u⟩:=d _ H
  have M:X∩U⊆Y:=FL.t x
  obtain⟨Z,z,s,q⟩:=(let r:=X∩U;let t:=gN K m;let w:=h.up (show m<=4 by omega);let A:=(Fc M).t a;let E:=e;let F:=l.sub M (Subset.refl _);let G:=g.r0 FL;let J:=Ck.wZ (Q _ S) (Nl _ (gB h.pos m));show ∃Z⊆r,#(r \ Z)*t<=gS n*n∧Ck Z (L3 p I) ((m2 p I)^2) (t^55*n) by
   refine⟨TQ r (L3 p I) n t,Vk ..,bnc _ _ A,?_⟩
   have d:=le_trans (by decide:2<=1000000) w.rg
   rw[pow_succ t 54,mul_assoc]
   apply thc A d
   intro k b
   let X:=b6 r (L3 p I) k
   have x:X⊆r:=WQ ..
   have a:0<#X:=Ns (h.psn.te b)
   have e:(m2 p I)^2<=t^2*#(X.image (L3 p I))*(p j).q^2:=by
    rw[←uI p H,mul_pow]
    apply Nl
    apply NO _ a
    calc
     _<=_:=((u.r0 fR).r0 x).s3
     _<=_:=NM ((by
      refine(Fc ?_).t (fl (s:=X.image (L3 p I)) (f:=r0 p (es j I)))
      intro z Z
      obtain⟨x,H,rfl⟩:=Fi.1 Z
      exact Fi.2 ⟨_,FM _ H,rfl⟩)) (Nm _ b)
     _=_:=by ring
   rw[←uI p S] at e⊢
   have s:=fC.2 ((fC.1 a).image (L3 p I))
   exact SAT o w (x.t (M.t y)) ((Fc x).t A) h.psn b s (by
    have H:#(X.image (L3 p I))<=(m2 p I)^2:=(lu _).t (vcc p I).le
    unfold Gf at*
    exact le_trans (by gcongr) E)
    (ZT _ _ _ d) (F.sub x (Subset.refl _)) S (es _ _)
    (λ_ G e=>fE.2 ⟨e,G⟩) ((Fc (es i I)).t (hc.t f))
    (G.r0 x) J (p j).pos v e)
  exact⟨Z,z.t M,dlt x L z c b (by
   apply NO _ h.pos
   rw[mul_assoc,←pow_succ]
   exact((Nm _ (qG h.pos m)).t s).t
    ((Nl _ h.range.log).t (mul_comm ..).le)),by rw[Qj];exact q⟩
end
end
section
variable{α β γ:Type*}{A:Finset α}{N H n:Nat}
abbrev Th α:=α×α×α
def ub(A:Finset α):=A×ˢ A×ˢ A
def Em(v:α->β)(z:Th α):=(v z.1,v z.2.1,v z.2.2)
lemma yJ{z:Th α}:z∈ub A↔z.1∈A∧z.2.1∈A∧z.2.2∈A:=by simp[ub,Fp]
lemma qb[DecidableEq β](A:Finset α) v(y:Th β):(ub A).filter (λz=>Em v z=y)=A.filter (λx=>v x=y.1)×ˢ A.filter (λx=>v x=y.2.1)×ˢ A.filter (λx=>v x=y.2.2):=by
 ext z
 simp[Fm,yJ,Fp,Em,pe]
 tauto
def wt[DecidableEq β][DecidableEq γ] (A:Finset α)(v:α->β)(w:α->γ)(y:β)(t:γ):Real:=#(A.filter (λx=>(v x,w x)=(y,t)))
lemma rwg[Fintype β][Fintype γ][DecidableEq β][DecidableEq γ] (A:Finset α) v w (f:Th β->Th γ->Real):∑z∈ub A,f (Em v z) (Em w z)=∑y:Th β,∑t:Th γ,wt A v w y.1 t.1*wt A v w y.2.1 t.2.1*wt A v w y.2.2 t.2.2*f y t:=by
 rw[←sum_fiberwise (ub A) (λz=>(Em v z,Em w z)),FY]
 refine fc rfl λy _=>fc rfl λt _=>?_
 let h:∀z∈(ub A).filter (λz=>(Em v z,Em w z)=(y,t)),f (Em v z) (Em w z)=f y t:=by
  grind
 rw[fc rfl h,FN,nsmul_eq_mul,(λA v w y t=>(by
  ext z
  simp[Em,pe]
  tauto:(ub A).filter (λz=>(Em v z,Em w z)=(y,t))=(ub A).filter (λz=>Em (λx=>(v x,w x)) z=((y.1,t.1),(y.2.1,t.2.1),(y.2.2,t.2.2))))),qb,FC,FC,nc,nc,←mul_assoc]
 rfl
end
section
variable{F:Type*}[Field F][Fintype F][DecidableEq F]{a b d t r s:F}
variable{α β γ:Type*}{A:Finset α}{N H n:Nat}
section
def Trm(f:F->Real) x:=if x=0 then 0 else f x
def hK c(z:Th F):=s9 c z.1 z.2.1 z.2.2
omit [Fintype F] in
lemma tri{f}{M}(h:∀a,|f a|<=M)(x:F):|Trm f x|<=M:=by
 unfold Trm
 split
 ·rw[abs_zero];exact(abs_nonneg _).t (h x)
 exact h x
lemma ONS(o:ringChar F≠2){f g h:F->Real} c{A M}(e:|A|<=1)
  (J:∀a,|f a|<=M)(l:∀a,|g a|<=M)(i:∀a,|h a|<=M):|∑t:Th F,f t.1*g t.2.1*h t.2.2*(A*hK c t)| *Rs (Ft F)<=2*((Ft F:Real)*M)^3:=by
 rw[(λf g h c A=>(by
  rw[FY,TR,fm]
  refine fc rfl λd _=>?_
  rw[FY,fm]
  refine fc rfl λa _=>?_
  rw[fm]
  refine fc rfl λt _=>?_
  by_cases p:d=0
  ·simp[p,hK,s9,Trm]
  by_cases P:a=0
  ·simp[P,hK,s9,Trm]
  by_cases T:t=0
  ·simp[T,hK,s9,Trm]
  simp[hK,s9,sign,p,P,T,Trm]
  ring:∑t:Th F,f t.1*g t.2.1*h t.2.2*(A*hK c t)=A*Qc (4-c^2)*TR (Trm f) (Trm g) (Trm h))),abs_mul,abs_mul,mul_assoc]
 exact(mul_le_of_le_one_left (by positivity) (mul_le_one₀ e (abs_nonneg _) (bU (4-c^2)))).t
  (by
   let b:=Trm f;let d:=Trm h;let j:=tri J
   let q:Real:=Ft F
   have H:=(abs_nonneg _).t (j 0)
   have C:∑z:F×F,(b z.1*d z.2)^2<=q^2*M^4:=by
    have u (z:F×F):(b z.1*d z.2)^2<=(M*M)^2:=by
     rw[←sq_abs,abs_mul]
     exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (j _) ((tri i) _) (abs_nonneg _) H) _
    refine(Fs (λz _=>u z)).t ?_
    simp only[FN,cU,cP,nsmul_eq_mul,nc]
    unfold q
    exact le_of_eq (by ring)
   have D:(TR b (Trm g) d)^2<=q^2*M^4*(M^2*(2*q^3)):=by
    rw[trq]
    exact(fq _ _ _).t
     (mul_le_mul C (kS o (tri l)) (by positivity) (by positivity))
   apply le_of_sq_le_sq _ (by positivity)
   rw[mul_pow,sq_abs,Rq (by positivity)]
   exact(mul_le_mul_of_nonneg_right D (by positivity)).t (by
    change q^2*M^4*(M^2*(2*q^3))*q<=(2*(q*M)^3)^2
    have e:0<=q:=by unfold q;positivity
    nlinarith only[show 0<=q^6*M^6 by positivity]))
lemma SLC(o:ringChar F≠2)[Fintype β][DecidableEq β]{v:α->β}{w:α->F} (c:F){f:Th β->Real}(p:∀y,|f y|<=1) (h:Ck A (λx=>(v x,w x)) (Ft β*Ft F) H):|∑z∈ub A,f (Em v z)*hK c (Em w z)| *Rs (Ft F)<=2*(H:Real)^3:=by
 by_cases B:Ft β=0
 ·let i:A=∅:=Fq λa _=>(iY.2 ⟨v a⟩).ne' B
  simp only[i,ub,empty_product,sum_empty,abs_zero,zero_mul]
  simp
 let g:=by exact nZ B
 let q:=by exact(fY:0<Ft F)
 let e (y:β):=(let b:=Fintype.card β*Fintype.card F;λt=>(by
  rw[le_div_iff₀ (by exact_mod_cast(nP (nZ B) fY):0<(b:Real)),wt,abs_of_nonneg (by simp),mul_comm]
  exact_mod_cast h (y,t):|wt A v w y t|<=(H:Real)/b))
 rw[rwg A v w (λy t=>f y*hK c t)]
 refine(mul_le_mul_of_nonneg_right (nb ..) (Real.sqrt_nonneg _)).t ?_
 rw[sM]
 let l:=Fs (s:=nV) (λy _=>ONS o c (p y) (e y.1) (e y.2.1) (e y.2.2))
 refine l.t ?_
 rw[FN,nsmul_eq_mul,cU,(by rw[cP,cP];ring:Ft (Th β)=Ft β^3),tw,nc]
 exact le_of_eq (by field_simp)
end
end
section
open NY.Sw NY.Sw.oo
variable{X Y U P:Finset Complex}{n C B T K M N L r k m:Nat} {D:Finset Real}{E:Finset P1}
section
variable{ι:Type}{p:ι->Pl}{I J:Finset ι}{i j:ι}
def sx(P:Finset Complex):=ub (P×ˢ P)
lemma xr P:#(sx P)=#P^6:=by rw[sx,(λA=>(by rw[ub,FC,FC];ring:#(ub A)=#A^3)),FC];ring
lemma xT(x:X⊆Y):sx X⊆sx Y:=let b:=fp x x;by
 intro t T
 obtain⟨l,r⟩:=Fp.1 T
 obtain⟨m,a⟩:=Fp.1 r
 exact Fp.2 ⟨b l,Fp.2 ⟨b m,b a⟩⟩
lemma Sxt X Y:sx (X∩Y)=sx X∩sx Y:=by
 ext t
 simp[sx,yJ,Fp,fi]
 tauto
namespace Pl
def ZO(u:Pl) t:=hK u.c (Em (λe=>u.R (s0 e)) t)
def t7(u:Pl)(t:Th P1):=if t∈sx u.X then u.ZO t else 0
lemma Ws(u:Pl) t:|u.t7 t|<=1:=by
 unfold t7
 split
 ·exact oB ..
 simp
lemma TST{u:Pl}{t:Th P1}(h:t∈sx u.X):u.t7 t=u.ZO t:=if_pos h
end Pl
def Eh(u:Pl)(K:Nat):=(2*K^4*(16*gN K 4)^3)^2<=u.q
section
variable{a b d e:ι}
def term(p:ι->Pl) i a b d z:=(p i).t7 z*(p a).t7 z*(p b).t7 z*(p d).t7 z
lemma pX{x y:Real}(h:|x|<=1)(H:|y|<=1):|x*y|<=1:=by
 rw[abs_mul]
 exact mul_le_one₀ h (abs_nonneg _) H
lemma ter p (i a b d:ι) z:|term p i a b d z|<=1:=pX (pX (pX ((p i).Ws _) ((p a).Ws _)) ((p b).Ws _)) ((p d).Ws _)
def Ko p hi v:=hK (p i).c (Em (λt:Den p I=>t ⟨i,hi⟩) v)
lemma YV p(hi:i∈I) v:|Ko p hi v|<=1:=oB ..
lemma HK(hi:i∈I)(A:a∈I.erase i)(c:b∈I.erase i)
  (g:d∈I.erase i)(v:#I<=4)(h:LV p I Y)(o:#Y<=n)
  (F:Ck Y (L3 p I) ((m2 p I)^2) (gN K 4*n))(q:Eh (p i) K):|∑z∈sx Y,term p i a b d z| *(K:Real)^4<=(n:Real)^6:=by
 let f (z:Th _):=Ko p A z*Ko p c z*Ko p g z
 have T (z):|f z|<=1:=pX (pX (YV ..) (YV ..)) (YV ..)
 refine le_trans (le_of_eq ?_) (show |∑z∈sx Y,f (Em (λe=>val p (I.erase i) (s0 e)) z)*(p i).ZO z| *(K:Real)^4<=(n:Real)^6 by
  let W:=gN K 4
  let a:Ck (Y×ˢ Y) (λt=>val p I (s0 t)) (m2 p I) (16*W*n^2):=by
   refine(eca h o F).wZ ?_
   exact Nl _ (Nl _
    (NL (by decide:0<2) v))
  have H:=SLC (p i).O9 (p i).c T (by
   rw[dnc,show Ft (p i).F=(p i).q from rfl,uI p hi]
   intro z
   let f (t:P1):=(val p (I.erase i) (s0 t),(p i).R (s0 t))
   set W:=(Y×ˢ Y).filter (λt=>f t=z)
   rcases W.eN with H|⟨t,g⟩
   ·change m2 p I*#W<=_
    simp[H]
   refine le_trans (Nm _ (Fc ?_)) (a (val p I (s0 t)))
   intro u F
   obtain⟨F,c⟩:=Fm.1 F
   obtain⟨a,o⟩:=Prod.mk.inj (c.t (Fm.1 g).2.s)
   refine Fm.2 ⟨F,v3.2 ?_⟩
   intro j d
   by_cases e:j=i
   ·subst j;exact o
   exact v3.1 a _ (fE.2 ⟨e,d⟩))
  have S:(0:Real)<Ft (p i).F:=by exact_mod_cast(p i).pos
  have s:2*(K:Real)^4*(16*(W:Real))^3<=Rs (Ft (p i).F):=by
   apply(Real.le_sqrt (by positivity) S.le).2
   exact_mod_cast q
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 S)
  rw[mul_right_comm]
  refine(mul_le_mul_of_nonneg_right H (by positivity:0<=(K:Real)^4)).t ?_
  push_cast
  calc
   _=(n:Real)^6*(2*K^4*(16*(W:Real))^3):=by ring
   _<=_:=mul_le_mul_of_nonneg_left s (by positivity))
 congr 2
 refine fc rfl λz Z=>?_
 have H (j)(l:j∈I):=Pl.TST (xT (h j l) Z)
 rw[term,H i hi,H a (fE.1 A).2,H b (fE.1 c).2,H d (fE.1 g).2]
 change _=(p a).ZO z*(p b).ZO z*(p d).ZO z*(p i).ZO z
 ring
lemma xD(o:Lb.IB.{0,0,0} P D n C B)(h:P8 n C B K) (S:#P<=n)(u:Gf p I n)(Q:S7 p I K) (F:#I<=4)(hg:∀i∈I,(p i).g0 n K) (V:Eh (p i) K)(hi:i∈I)(A:a∈I.erase i)(w:b∈I.erase i) (G:d∈I.erase i)(l:I⊆{i,a,b,d}):|∑z∈sx P,term p i a b d z| *(K:Real)^4<=487*(n:Real)^6:=by
 let X:=P∩((p i).X∩((p a).X∩((p b).X∩(p d).X)))
 have T:X⊆P:=FL
 have g:LV p I X:=by
  intro j O
  have H:=l O
  simp only[fN,fG] at H
  rcases H with rfl|rfl|rfl|rfl<;>unfold X<;>simp only[subset_iff,fi]<;>tauto
 have H:∑z∈sx X,term p i a b d z=∑z∈sx P,term p i a b d z:=by
  apply sum_subset (xT T)
  intro z Z q
  simp only[X,Sxt,fi,Z,true_and] at q
  unfold term Pl.t7
  split_ifs<;>simp_all only[zero_mul,mul_zero]
  tauto
 have x:=(Fc T).t S
 obtain⟨Y,y,f,v⟩:=jn o h T x u g hg Q F (le_refl 4)
 have c:=HK hi A w G F (g.sub y (Subset.refl _)) ((Fc y).t x) v V
 have W:|∑z∈sx X \ sx Y,term p i a b d z|<=#(sx X \ sx Y):=by
  refine(nb ..).t ?_
  simpa using Fs (s:=sx X \ sx Y) (λz _=>ter p i a b d z)
 rw[←H,←tF (xT y)]
 refine(mul_le_mul_of_nonneg_right (abs_add_le ..) (by positivity)).t ?_
 rw[add_mul]
 have t:(#(sx X \ sx Y):Real)*(K:Real)^4<=486*(n:Real)^6:=by
  exact_mod_cast(show #(sx X \ sx Y)*K^4<=486*n^6 by
   let g:=(Fc y).t x
   let c:#(sx X \ sx Y)<=#(X \ Y)*(6*n^5):=by
    let J:#(sx X)=#(sx Y)+#(sx X \ sx Y):=by
     rw[add_comm,fa (xT y)]
    rw[xr,xr] at J
    refine Nat.le_of_add_le_add_left (a:=#(sx Y)) ?_
    rw[xr,←J]
    calc
     _=#Y^6+#(X \ Y)*(#X^5+#X^4*#Y+#X^3*#Y^2+#X^2*#Y^3+#X*#Y^4+#Y^5):=by rw[←(fa y)];ring
     _<=#Y^6+#(X \ Y)*(n^5+n^4*n+n^3*n^2+n^2*n^3+n*n^4+n^5):=by gcongr
     _=_:=by ring
   calc
    _<=_:=Nl _ c
    _=#(X \ Y)*K^4*(6*n^5):=by ring
    _<=_:=Nl _ f
    _=_:=by ring)
 exact(add_le_add ((mul_le_mul_of_nonneg_right W (by positivity)).t t) c).t
  (le_of_eq (by ring))
structure Ry(p:ι->Pl)(I:Finset ι)(n K:Nat):Prop where
 KB:S7 p I K
 A1:∀i∈I,(p i).g0 n K
 prime:∀i∈I,Eh (p i) K
 s6:∀J⊆I,#J<=4->Gf p J n
def GY(a b d e:ι):=a=b∧d=e∨a=d∧b=e∨a=e∧b=d
lemma Ia(o:Lb.IB.{0,0,0} P D n C B)(h:P8 n C B K) (f:#P<=n)(H:Ry p I n K)(A:a∈I)(g:b∈I)(l:d∈I) (q:e∈I)(u:a≠b∧a≠d∧a≠e):|∑z∈sx P,term p a b d e z| *(K:Real)^4<=487*(n:Real)^6:=by
 let J:Finset ι:={a,b,d,e}
 have c:J⊆I:=by
  grind
 have Q:#J<=4:=(cL ..).t (Nd ((cL ..).t (Nd card_le_two _)) _)
 exact xD o h f (H.s6 _ c Q) (H.KB.sub c) Q (λi hi=>H.A1 _ (c hi)) (H.prime _ A) (by simp[J]) (by simp[J,Ne.symm u.1]) (by simp[J,Ne.symm u.2.1]) (by simp[J,Ne.symm u.2.2]) (Subset.refl _)
lemma R8 p P(a b d e:ι):∑z∈sx P,term p a b d e z=∑z∈sx P,term p b d e a z:=fc rfl λz _=>by unfold term;ring
lemma u7(o:Lb.IB.{0,0,0} P D n C B)(h:P8 n C B K) (g:#P<=n)(l:Ry p I n K)(A:a∈I)(H:b∈I)(c:d∈I) (f:e∈I)(U:¬GY a b d e):|∑z∈sx P,term p a b d e z| *(K:Real)^4<=487*(n:Real)^6:=by
 by_cases q:a≠b∧a≠d∧a≠e
 ·exact Ia o h g l A H c f q
 rw[R8]
 by_cases Q:b≠d∧b≠e∧b≠a
 ·exact Ia o h g l H c f A Q
 rw[R8]
 by_cases u:d≠e∧d≠a∧d≠b
 ·exact Ia o h g l c f A H u
 rw[R8]
 apply Ia o h g l f A H c
 unfold GY at U
 grind
abbrev ur ι:=(ι×ι)×(ι×ι)
def qd(I:Finset ι):=(I×ˢ I)×ˢ (I×ˢ I)
def qv(I:Finset ι):=(qd I).filter λz=>GY z.1.1 z.1.2 z.2.1 z.2.2
lemma q1(I:Finset ι):#(qd I)=I.card^4:=by rw[qd,FC,FC];ring
lemma XK(I:Finset ι):#(qv I)<=3*I.card^2:=by
 let X:=I×ˢ I
 let A (t:ι×ι):=((t.1,t.1),(t.2,t.2))
 let B (t:ι×ι):=(t,t)
 let C (t:ι×ι):=(t,(t.2,t.1))
 let s:qv I⊆X.image A∪X.image B∪X.image C:=by
  rintro⟨⟨a,b⟩,d,e⟩ c
  let⟨c,p⟩:=Fm.1 c
  let⟨h,H⟩:=Fp.1 c
  change GY a b d e at p
  rcases p with⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  ·exact Fu _ (Fu _ (Fi.2 ⟨(a,d),Fp.2 ⟨(Fp.1 h).1,(Fp.1 H).1⟩,rfl⟩))
  ·exact Fu _ (Fr _ (Fi.2 ⟨_,h,rfl⟩))
  exact Fr _ (Fi.2 ⟨_,h,rfl⟩)
 refine(Fc s).t ((FU ..).t ?_)
 refine(Na ((FU ..).t (Na fl fl)) fl).t ?_
 rw[(show #X=I.card^2 by unfold X;rw[FC,sq])];omega
end
def ga(p:ι->Pl) I z:=∑i∈I,(p i).t7 z
def TRM p(t:ur ι):=term p t.1.1 t.1.2 t.2.1 t.2.2
lemma E5 p (I:Finset ι) z:(ga p I z)^4=∑t∈qd I,TRM p t z:=by
 let f (t:ι×ι):=(p t.1).t7 z*(p t.2).t7 z
 let e:ga p I z^2=∑t∈I×ˢ I,f t:=by
  rw[sq,ga,fJ,fP]
 rw[show 4=2*2 by decide,pow_mul,e,sq,fJ,qd,fP _ (I×ˢ I)]
 exact fc rfl λt _=>fc rfl λu _=>by simp only[f,TRM,term,mul_assoc]
end
end
end NY.Sign
end
end

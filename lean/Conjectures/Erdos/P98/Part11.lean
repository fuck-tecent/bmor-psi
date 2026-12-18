import Mathlib
import Conjectures.Erdos.P98.Part10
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
namespace NY.SF
open NY.Wv NY.Sw NY.Sw.oo NY.SH NY.VS
open NY.Ph (cH)
open NY.DG (U uJ uh UN Ua Uw US)
variable{α β:Type}{a b d e t:Real}{K T m:Nat}{r:Nat->Real}
section
variable{s:SD}{X Y V W:Go}{J L:Nat->Finset P1}{x y z p q c h:Seq} {f g:F9}{u v l:LB}
structure SD.M6(s:SD)(u v:LB):Prop where
 ll:s.Bd u
 right:s.Bd v
 e6:∀{x y z p},In x s.A->In y s.A->In z s.A->In p s.A->Sam x y z p-> (s.rd u x-s.rd u y)*(s.rd v x-s.rd v y)=(s.rd u z-s.rd u p)*(s.rd v z-s.rd v p)
 p3:∀{X p q},s.Bt X->s.At X u p->s.At X v q->False
 Esc:∃X,s.Bt X∧s.UO X u∧s.UO X v
abbrev s7(u:LB)(p:Seq):LB:=λi x=>u i x-p i
lemma SD.Bd.s7(U:s.Bd u)(P:s.w.O p 0):s.Bd (SF.s7 u p):=λ_ e=>(U _ e).sub P
lemma SD.GF.s7(h:s.GF X u p)(U:s.Bd u) (H:SF.S9 X s.A)(P:s.w.O p 0):s.UO X (SF.s7 u p):=λ_ e=>⟨U.s7 P _ (e.up H),h _ e⟩
lemma SD.At.u3(h:s.At X (s7 u p) c):s.At X u (p+c):=by
 intro x H
 rw[←sub_sub]
 exact h x H
abbrev SD.VY.m3(M:s.VY f)(C:s.w.O p 0)(i:s.w.O q 0):=show s.M6 (s7 (UF f) p) _ by
 refine⟨M.ll.s7 C,M.right.s7 i,?_,λe h n=>M.p3 e h.u3 n.u3,?_⟩
 ·intro x y z t H k Z j o
  let T (x)(H:In x s.A):s.rd (s7 (UF f) p) x=s.rd (UF f) x-s.w.ev p:=(M.ll _ H).m1 C
  let S (x)(H:In x s.A):s.rd (s7 (QS f) q) x=s.rd (QS f) x-s.w.ev q:=(M.right _ H).m1 i
  rw[T x H,T y k,T z Z,T t j,S x H,S y k,S z Z,S t j]
  simp only[sub_sub_sub_cancel_right]
  let g:=H;let l:=k;let m:=j;unfold SD.rd
  rw[←(M.ll _ g).m1 (M.ll _ l),←(M.right _ g).m1 (M.right _ l),←(M.ll _ Z).m1 (M.ll _ m),←(M.right _ Z).m1 (M.right _ m)]
  have H:=(M.ll _ g).sub (M.ll _ l)
  have j:=(M.right _ g).sub (M.right _ l)
  have k:=(M.ll _ Z).sub (M.ll _ m)
  have n:=(M.right _ Z).sub (M.right _ m)
  rw[←H.product j,←k.product n]
  apply((H.t3 j).eq (k.t3 n)).2
  apply(S6 s.w).c1
  filter_upwards[M.f8,g.up s.sub,l.up s.sub,Z.up s.sub,m.up s.sub,o] with i J a b c d h
  exact(sub_eq_zero.2 (PJ.e6 J a b c d h)).s
 let⟨X,H,T,S⟩:=M.Esc p q
 exact⟨X,H,T.s7 M.ll H.sub C,S.s7 M.right H.sub i⟩
lemma SD.Bd.A1(U:s.Bd u)(H:SF.S9 X s.A)(h:∀x,In x X->s.rd u x=s.w.ev p) (P:s.w.O p 0):s.At X u p:=λ_ e=>((U _ (e.up H)).eq P).1 (h _ e)
lemma SD.M6.f2(M:s.M6 u v)(H:s.Bt X) (j:∀x,In x X->∀y,In y X->s.rd u x=s.rd u y) (k:∀x,In x X->∀y,In y X->s.rd v x=s.rd v y):False:=by
 obtain⟨y,i⟩:=H.g4
 exact M.p3 H (M.ll.A1 H.sub (λx e=>j x e y i) (M.ll _ (i.up H.sub))) (M.right.A1 H.sub (λx e=>k x e y i) (M.right _ (i.up H.sub)))
lemma SD.Bd.m1(h:s.Bd u)(H:In x s.A):s.rd (-u) x=-s.rd u x:=(h _ H).o3
lemma SD.M6.l1(M:s.M6 u v)(j:s.Bt X){A B C:s.w.KR} (S:A≠0)(Z:B≠0) (D:∀x,In x X->A*s.rd u x+B*s.rd v x=C):False:=by
 have O (x y)(j:In x X)(F:In y X):A*(s.rd u x-s.rd u y)^2=-B*((s.rd u x-s.rd u y)*(s.rd v x-s.rd v y)):=by
  linear_combination (s.rd u x-s.rd u y)*(D x j-D y F)
 have T:∀x y,In (A0 x y) (Rj X X)->∀z p,In (A0 z p) (Rj X X)->Sam x y z p->s.rd u x+s.rd (-u) y=s.rd u z+s.rd (-u) p∨s.rd u x+s.rd (-u) y=-(s.rd u z+s.rd (-u) p):=by
  intro x y H z p i o
  obtain⟨H,k⟩:=H.EU
  obtain⟨i,n⟩:=i.EU
  rw[M.ll.m1 (k.up j.sub),M.ll.m1 (n.up j.sub),←sub_eq_add_neg,←sub_eq_add_neg,←sq_eq_sq_iff_eq_or_eq_neg]
  apply mul_left_cancel₀ S
  rw[O x y H k,O z p i n,M.e6 (H.up j.sub) (k.up j.sub) (i.up j.sub) (n.up j.sub) o]
 obtain⟨V,G,t,c,T⟩:=(j.XK j).aQ (S9.refl _) j.sub j.sub M.ll (λ_ e=>(M.ll _ e).neg) T
 have o:=T.c2 M.ll t.sub
 refine M.f2 t (λx e y e'=>(o x e).t (o y e').s) ?_
 intro x e y e'
 apply mul_left_cancel₀ Z
 have J:=(D x (e.up G)).t (D y (e'.up G)).s
 rw[o x e,o y e'] at J
 exact add_left_cancel J
lemma SD.M6.U7(M:s.M6 u v){A B:s.w.KR} (k:A≠0)(n:B≠0) (h:∀x,In x s.A->s.rd l x=A*s.rd u x+B*s.rd v x):∃V,s.Bt V∧∀x,In x V->s.w.I (ap l x) 0:=by
 rcases s.f4.split l with⟨V,j,p,H⟩|⟨V,_,p,H⟩
 ·exact(M.l1 p k n (C:=0) (λx i=>(h _ (i.up j)).s.t (H x i).ev)).elim
 exact⟨V,p,H⟩
abbrev ri{F:Type}[Field F]{a b:F}(A:a≠0)(B:b≠0) (h:2-a-a⁻¹=2-b-b⁻¹):=by
 let H:(a-b)*(a*b-1)=0:=by
  calc _=a*b*((2-b-b⁻¹)-(2-a-a⁻¹)):=by field_simp;ring
   _=0:=by rw[h,sub_self,mul_zero]
 exact(mul_eq_zero.1 H).imp sub_eq_zero.1 sub_eq_zero.1
lemma Qd{F:Type}[Field F]{x y z p C:F}(H:x*z=C)(i:y*p=C) (a:x≠0)(b:y≠0):(x-y)*(z-p)=C*(2-(x*y⁻¹)-(x*y⁻¹)⁻¹):=by
 rw[mul_inv,InvolutiveInv.inv_inv]
 calc _=(x*z+y*p)-x*y⁻¹*(y*p)-y*x⁻¹*(x*z):=by field_simp;ring
  _=_:=by rw[H,i];ring
lemma SD.Bd.Xj(U:s.Bd u)(V:s.Bd v)(H:In x s.A):s.rd (u*v) x=s.rd u x*s.rd v x:=(U x H).product (V x H)
lemma SD.M6.frb(M:s.M6 u v)(B:s.Bt X)(F:s.UO X u)(C:s.UO X v) (D:s.My J)(o:SF.S9 J (Rj X X)) (h:∀x y,In (A0 x y) J->∀z p,In (A0 z p) J->Sam x y z p->s.rd (u*v) x+s.rd (u*v) y=s.rd (u*v) z+s.rd (u*v) p):False:=by
 have i:=M.ll.mul M.right
 obtain⟨V,n,H,c,T⟩:=D.aQ o B.sub B.sub i i (λ_ _ j _ _ k hi=>Or.inl (h _ _ j _ _ k hi))
 have A (x)(e:In x V):s.rd u x*s.rd v x=s.w.ev c:=(M.ll.Xj M.right (e.up H.sub)).s.t (T.c2 i H.sub x e)
 obtain⟨x,i⟩:=H.g4
 have o:s.w.ev c≠0:=by
  rw[←A x i]
  exact mul_ne_zero (F.ne (i.up n)) (C.ne (i.up n))
 let a:=V;let b:=H;let d:s.UO V u:=λ_ h=>F _ (h.up n);let T:=o;let f:=A
 have D (x)(o:In x a):s.rd u⁻¹ x=(s.rd u x)⁻¹:=(d x o).2.i3 (d x o).1
 obtain⟨V,A,C,c,T⟩:=(b.XK b).product (S9.refl _) b.sub b.sub d (show s.UO V u⁻¹ by
  intro x H
  let⟨F,C⟩:=d _ H
  refine⟨C.Rz,SC.uO ?_⟩
  change s.w.ev (ap u x)⁻¹≠0
  rw[C.i3 F]
  exact inv_ne_zero (d.ne H)) (by
  intro x y o z p B G
  obtain⟨H,i⟩:=o.EU
  obtain⟨k,j⟩:=B.EU
  rw[D y i,D p j]
  apply ri (mul_ne_zero (d.ne H) (inv_ne_zero (d.ne i)))
   (mul_ne_zero (d.ne k) (inv_ne_zero (d.ne j)))
  apply mul_left_cancel₀ T
  rw[←Qd (f _ H) (f _ i) (d.ne H) (d.ne i),←Qd (f _ k) (f _ j) (d.ne k) (d.ne j)]
  exact M.e6 (H.up b.sub) (i.up b.sub) (k.up b.sub) (j.up b.sub) G)
 have o (x)(H:In x V)(y)(i:In y V):s.rd u x=s.rd u y:=(T.c2 M.ll C.sub x H).t (T.c2 M.ll C.sub y i).s
 refine M.f2 C o ?_
 intro x H y i
 apply mul_left_cancel₀ (d.ne (H.up A))
 rw[f x (H.up A),o x H y i,f y (i.up A)]
section
variable{E F:LB}{A B:s.w.KR}
def SD.EM(s:SD)(u v E F:LB) A B x:=A*s.rd u x+B*s.rd v x=A*s.rd E x+B*s.rd F x
lemma SD.M6.Nfl(Q:s.M6 u v)(hn:s.M6 E F) (o:s.Bt X)(D:s.Bt Y)(P:s.UO X l)(I:s.UO Y l) (M:∀x,In x s.A->s.rd l x=A*s.rd u x-B*s.rd v x) (H:∀x,In x X->s.EM u v E F A B x∧A*s.rd E x-B*s.rd F x=s.rd l x) (i:∀y,In y Y->s.EM u v E F A B y∧A*s.rd E y-B*s.rd F y=-s.rd l y):False:=by
 have O (x y)(e:In (A0 x y) (Rj X Y)):s.rd l x*s.rd l y=A*B*((s.rd u x-s.rd u y)*(s.rd v x-s.rd v y)-(s.rd E x-s.rd E y)*(s.rd F x-s.rd F y)):=by
  obtain⟨S,Z⟩:=e.EU
  let d:=(H x S).1;let f:=(i y Z).1;let g:=(H x S).2;let m:=(i y Z).2;have H:4*(A*B*(((s.rd u x)-(s.rd u y))*((s.rd v x)-(s.rd v y))))=(A*(s.rd u x)+B*(s.rd v x)-(A*(s.rd u y)+B*(s.rd v y)))^2-((s.rd l x)-(s.rd l y))^2:=by rw[(M x (S.up o.sub)),(M y (Z.up D.sub))];ring
  have i:4*(A*B*(((s.rd E x)-(s.rd E y))*((s.rd F x)-(s.rd F y))))=(A*(s.rd E x)+B*(s.rd F x)-(A*(s.rd E y)+B*(s.rd F y)))^2-((s.rd l x)- -(s.rd l y))^2:=by
   rw[←g,←m];ring
  apply mul_left_cancel₀ (show(4:s.w.KR)≠0 by norm_num)
  rw[mul_sub (A*B),mul_sub (4:s.w.KR),H,i,d,f]
  ring
 obtain⟨x,w⟩:=o.g4
 obtain⟨y,G⟩:=D.g4
 have T:=mul_ne_zero (P.ne w) (I.ne G)
 rw[O x y (w.A0 G)] at T
 have n:=mul_ne_zero_iff.1 (left_ne_zero_of_mul T)
 obtain⟨V,J,I,c,K⟩:=(o.XK D).product (S9.refl _) o.sub D.sub P I (by
  intro x y h z p L e
  have P:=o.sub.Rj D.sub
  obtain⟨H,i⟩:=(h.up P).EU
  obtain⟨j,k⟩:=(L.up P).EU
  left
  rw[O x y h,O z p L,Q.e6 H i j k e,hn.e6 H i j k e])
 obtain⟨t,a⟩:=I.g4
 refine Q.l1 I n.1 (neg_ne_zero.2 n.2) (C:=s.rd l t) ?_
 intro z b
 rw[neg_mul,←sub_eq_add_neg,←M _ (b.up I.sub)]
 exact((P _ (b.up J)).1.eq (P _ (a.up J)).1).2 (K.dia b a)
end
end
end NY.SF
end
section
open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
namespace NY.Jm
variable{α β γ:Type}{S:Finset α}{Y:Finset β}{I J:Finset γ} {f g h d:α->Complex}{a b c t r:Real}{K m n:Nat}{u:β->α->Complex} {M:γ->α->Complex}
def en S(f:α->Complex):=𝔼 x∈S,‖f x‖^2
def d4 S(f g:α->Complex):=𝔼 x∈S,f x*g x
def cp(f:α->Complex):=λx=>conj (f x)
lemma EN(S:Finset α)(f:α->Complex):0<=en S f:=expect_nonneg λ_ _=>sq_nonneg _
lemma EK(h:∀x∈S,f x=g x):en S f=en S g:=ec rfl λx X=>by rw[h x X]
lemma enb(s:S.Nonempty)(F:∀x∈S,‖f x‖<=a):en S f<=a^2:=nX s λx X=>pow_le_pow_left₀ (norm_nonneg _) (F x X) _
lemma enn(S:Finset α) f:en S (-f)=en S f:=by simp[en]
lemma ye(S:Finset α) f z:en S (λx=>z*f x)=‖z‖^2*en S f:=by simp[en,fX,mul_pow]
lemma qm(S:Finset α) f g:d4 S f g=d4 S g f:=ec rfl λ_ _=>mul_comm ..
lemma Dt(S:Finset α) f g h:d4 S (f-g) h=d4 S f h-d4 S g h:=by simp[d4,Pi.sub_apply,sub_mul,Fx]
lemma jx S(f:α->Complex):conj (𝔼 x∈S,f x)=𝔼 x∈S,conj (f x):=by simp[FX,map_div₀,map_sum,map_natCast]
lemma dK(S:Finset α) f:d4 S f (cp f)=(en S f:Complex):=by simp[d4,cp,Cm,Cn,en,CF]
lemma vg{f:α->Complex}:‖𝔼 x∈S,f x‖<=𝔼 x∈S,‖f x‖:=RCLike.norm_expect_le (K:=Real)
lemma dh(S:Finset α) f g:‖d4 S f g‖^2<=en S f*en S g:=by
 apply le_trans (pow_le_pow_left₀ (norm_nonneg _) vg 2)
 simp_rw [norm_mul]
 exact expect_mul_sq_le_sq_mul_sq S ..
lemma vc(s:S.Nonempty) f:‖𝔼 x∈S,f x‖^2<=en S f:=by simpa[d4,en,eC s] using dh S f 1
def rem(S:Finset α) d f:=λx=>f x-d4 S d f*conj (d x)
lemma rmn(S:Finset α) d f:en S (rem S d f)=en S f-2*‖d4 S d f‖^2+‖d4 S d f‖^2*en S d:=by
 apply CO
 push_cast
 rw[←dK,←dK,←dK,←Cw,←Cn,←Cm]
 let e:d4 S (rem S d f) (cp (rem S d f))=d4 S f (cp f)-conj _*d4 S d f-d4 S d f*conj _+(d4 S d f*conj _)*d4 S d (cp d):=by
  let t:=d4 S d f
  calc
   _=𝔼 x∈S,(f x*conj (f x)-conj t*(d x*f x)-t*(conj (d x)*conj (f x))+(t*conj t)*(d x*conj (d x))):=by
      refine ec rfl ?_
      intro x _
      change(f x-t*conj (d x))*conj (f x-t*conj (d x))=_
      rw[map_sub,map_mul,starRingEnd_self_apply]
      ring
   _=d4 S f (cp f)-conj t*d4 S d f-t*d4 S (cp d) (cp f)+(t*conj t)*d4 S d (cp d):=by
      rw[eA,Fx,Fx,←fX,←fX,←fX]
      rfl
   _=_:=by rw[←(λS f g=>(by simp only[d4,jx,map_mul,cp]:conj (d4 S f g)=d4 S (cp f) (cp g)))]
 rw[e]
 ring
lemma rmd(h:en S d<=1) f:en S (rem S d f)+‖d4 S d f‖^2<=en S f:=by
 rw[rmn]
 nlinarith[mul_le_mul_of_nonneg_left h (sq_nonneg ‖d4 S d f‖)]
def BB(n:Nat):=Icc (-(n:ℤ)) (n:ℤ)
def BI n:=(BB n)×ˢ (BB n)
def cT n:=(2*n+1)^2
lemma QY n(h:|a|<=1):⌊a/(1/(n:Real))⌋∈BB n:=by
 rw[one_div,div_inv_eq_mul,BB,FK]
 let⟨l,u⟩:=abs_le.1 h
 constructor
 ·apply IL.2
  push_cast
  simpa using mul_le_mul_of_nonneg_right l (Nn (α:=Real) n)
 apply Io
 apply IF.2
 push_cast
 linarith[mul_le_mul_of_nonneg_right u (Nn (α:=Real) n)]
lemma OZ n:#(BI n)=cT n:=by rw[BI,FC,(show #(BB n)=2*n+1 by rw[BB,IC];omega),cT,sq]
lemma S3(F:γ->Complex)(p:0<n)(h:∀i∈I,‖F i‖<=1):∃J⊆I,#I<=cT n*#J∧∀i∈J,∀j∈J,‖F i-F j‖<=2*(1/(n:Real)):=by
 let o:(BI n).Nonempty:=by
  rw[←fC,OZ,cT]
  simp
 let G i:=PU.gd (1/(n:Real)) (F i)
 let l (i)(hi:i∈I):G i∈BI n:=Fp.2 ⟨QY _ ((Ca _).t (h i hi)),QY _ ((Ci _).t (h i hi))⟩
 let⟨k,_,H⟩:=PU.ua G o l
 rw[OZ] at H
 exact⟨_,Ff ..,H,λ_ e _ e'=>PU.eR (by bound) ((Fm.1 e).2.t (Fm.1 e').2.s)⟩
def sX S(I:Finset γ)(M:γ->α->Complex):=∀i∈I,∀j∈I,en S (M i-M j)<=1
lemma sX.S3(q:sX S I M){i:γ}(h:i∈I)(s:0<n)(D:en S d<=1):∃J⊆I,#I<=cT n*#J∧∀j∈J,∀k∈J,‖d4 S (M j-M k) (cp d)‖<=2*(1/(n:Real)):=by
 let F j:=d4 S (M j-M i) (cp d)
 let P (j)(H:j∈I):‖F j‖<=1:=by
  have u:=dh S (M j-M i) (cp d)
  rw[(λS f=>(by simp[en,cp]:en S (cp f)=en S f))] at u
  let e:=u.t (mul_le_mul (q j H i h) D (EN ..) zero_le_one)
  unfold F
  nlinarith
 let⟨J,o,c,e⟩:=Jm.S3 F s P
 refine⟨J,o,c,?_⟩
 intro j H k p
 let l:=e j H k p
 unfold F at l
 rwa[←Dt,sub_sub_sub_cancel_right] at l
lemma jq(h:a<=b+t*c)(T:0<=t)(A:0<=a) (hu:a^2<=r)(hv:c^2<=r):a^2<=b^2+2*t*r:=by nlinarith[mul_le_mul_of_nonneg_left (show a*c<=r by nlinarith[sq_nonneg (a-c)]) T,mul_le_mul_of_nonneg_left h A,sq_nonneg (a-b)]
lemma Dtl(h:en S g<=1) f:‖d4 S g f‖^2<=en S f:=(dh ..).t (mul_le_of_le_one_left (EN ..) h)
lemma step(D:en S d<=1)(G:en S g<=1)(e:‖d4 S g (cp d)‖<=t) f:‖d4 S g f‖^2<=‖d4 S g (rem S d f)‖^2+2*t*en S f:=by
 apply jq _ ((norm_nonneg _).t e) (norm_nonneg _) (Dtl G f) (Dtl D f)
 rw[(λS d f g=>(by
  unfold rem cp d4
  rw[fX,←Fx]
  exact ec rfl λ_ _=>by ring:d4 S g (rem S d f)=d4 S g f-d4 S d f*d4 S g (cp d)))]
 apply le_trans (norm_le_norm_sub_add _ _)
 rw[norm_mul]
 rw[mul_comm t]
 exact add_le_add_right (mul_le_mul_of_nonneg_left e (norm_nonneg _)) _
def BL S Y(u:β->α->Complex):=𝔼 y∈Y,en S (u y)
def rsp S(u:β->α->Complex) f:=λy=>d4 S f (u y)
lemma Bil(S:Finset α)(Y:Finset β)(u:β->α->Complex):0<=BL S Y u:=expect_nonneg λ_ _=>EN ..
lemma bil(h:en S g<=1) u:en Y (rsp S u g)<=BL S Y u:=ee λ_ _=>Dtl h _
lemma bll(h:en S d<=1) u:BL S Y (rem S d∘u)+en Y (rsp S u d)<=BL S Y u:=by
 unfold BL en rsp
 rw[←eA]
 exact ee λ_ _=>rmd h _
lemma Bll(D:en S d<=1)(G:en S g<=1)(e:‖d4 S g (cp d)‖<=t) u:en Y (rsp S u g)<=en Y (rsp S (rem S d∘u) g)+2*t*BL S Y u:=by
 unfold BL en rsp
 rw[fX,←eA]
 exact ee λ_ _=>step D G e _
def Qe(K:Nat):Real:=2*(2*(1/((K^4:Nat):Real)))*K
def pB K:=cT (K^4)^(K^2)
def w1 S(Y:Finset β) u(M:γ->α->Complex) I(K m:Nat):=∃J⊆I,#I<=cT (K^4)^m*#J∧∀j∈J,∀k∈J,en Y (rsp S u (M j-M k))<=1/(K:Real)+m*Qe K
lemma w8(h:∀j∈I,∀k∈I,en Y (rsp S u (M j-M k))<=1/K) m:w1 S Y u M I K m:=by
 exact⟨I,Subset.rfl,Nt _ (pow_pos (by unfold cT;simp) m),λ_ e _ e'=>(h _ e _ e').t (le_add_of_nonneg_right (by unfold Qe;bound))⟩
lemma I6(y:0<K)(p:sX S I M)(U:BL S Y u<=(K:Real)) (s:BL S Y u<=m*(1/K)):w1 S Y u M I K m:=by
 induction m generalizing u I with
 |zero=>
  apply w8
  intro i P j q
  exact(bil (p i P j q) u).t (s.t (by simp))
 |succ m ih=>
  by_cases h:∀i∈I,∀j∈I,en Y (rsp S u (M i-M j))<=1/(K:Real)
  ·exact w8 h _
  push Not at h
  let⟨i,P,j,q,h⟩:=h
  let d:=M i-M j
  let D:=p i P j q
  let hv:=bll (Y:=Y) D u
  let⟨J,l,c,v⟩:=p.S3 P (by positivity:0<K^4) D
  rw[NU,add_mul,one_mul] at s
  let⟨L,o,Q,w⟩:=ih (I:=J) (u:=rem S d∘u) (λ_ a _ b=>p _ (l a) _ (l b)) (by unfold d;linarith[EN Y (rsp S u (M i-M j))]) (by unfold d;linarith)
  refine⟨L,o.t l,c.t ?_,?_⟩
  ·rw[pow_succ' (cT _) m,mul_assoc]
   exact Nm _ Q
  intro j H k e
  have x:=Bll (Y:=Y) D (p j (l (o H)) k (l (o e))) (v j (o H) k (o e)) u
  apply x.t
  rw[NU,add_mul,one_mul,←add_assoc]
  exact add_le_add (w _ H _ e) (mul_le_mul_of_nonneg_left U (by positivity))
section
open NY.Sw NY.Sw.oo
variable{A P:Finset Complex}{D:Finset Real}{C:Nat}{F G:P1->Complex} {φ V:Complex->Complex}{x y:Complex}{i j:P1}
abbrev square(A:Finset Complex):=A×ˢ A
def Kd A(F:P1->Complex):=∀i∈square A,∀j∈square A,s0 i=s0 j->F i=F j
def M5 A t:=(square A).filter λj=>s0 j=t
def F2 A(F:P1->Complex) i:=𝔼 j∈M5 A (s0 i),F j
lemma Xu A F:Kd A (F2 A F):=λ_ _ _ _ h=>by rw[F2,F2,h]
lemma Kd.sub(h:Kd A F)(H:Kd A G):Kd A (F-G):=λ_ e _ e' t=>congrArg₂ (·-·) (h _ e _ e' t) (H _ e _ e' t)
lemma Kd.mul(h:Kd A F) c:Kd A (λj=>c*F j):=λ_ e _ e' t=>congrArg (c*·) (h _ e _ e' t)
lemma Kd.onm(h:Kd A F) G t:∑i∈M5 A t,F i*F2 A G i=∑i∈M5 A t,F i*G i:=by
 rcases(M5 A t).eN with T|T
 ·simp[T]
 let⟨j,H⟩:=T
 let e (i)(hi:i∈M5 A t):F i=F j:=h i (Fm.1 hi).1 j (Fm.1 H).1 ((Fm.1 hi).2.t (Fm.1 H).2.s)
 calc
  _=∑ _∈M5 A t,F j*(𝔼 i∈M5 A t,G i):=fc rfl λi hi=>by rw[e i hi,F2,(Fm.1 hi).2]
  _=F j*(∑i∈M5 A t,G i):=by
   rw[FN,←mul_smul_comm,card_smul_expect]
  _=_:=by rw[fm];exact fc rfl λi hi=>by rw[e i hi]
lemma Kd.uQ(h:Kd A F) G:d4 (square A) F (F2 A G)=d4 (square A) F G:=by
 let e (i)(hi:i∈square A):s0 i∈(square A).image s0:=FM _ hi
 rw[d4,d4,FX,FX,←sT e,←sT e _]
 exact congrArg (·/_) (fc rfl λ_ _=>h.onm G _)
lemma Kd.Rsd(h:Kd A F) G:d4 (square A) F (G-F2 A G)=0:=by rw[qm,Dt,qm _ G,qm _ (F2 A G),h.uQ,sub_self]
lemma kX A F:cp (F2 A F)=F2 A (cp F):=funext λ_=>jx ..
lemma fcs A F:(en (square A) (F2 A F):Complex)=d4 (square A) (F2 A F) (cp F):=by rw[←dK,kX,(Xu A F).uQ]
def Sk(A:Finset Complex)(V:Complex->Complex) x(i:P1):=if i.1=x then(#A:Complex)*V i.2 else 0
def rep A V x:=F2 A (Sk A V x)
def t7 A(V:Complex->Complex)(F:P1->Complex):=λx=>𝔼 y∈A,F (x,y)*V y
lemma kV(f:Complex->Complex)(z:Complex)(X:x∈A):(𝔼 y∈A,f y*(if y=x then(#A:Complex)*z else 0))=f x*z:=by
 let e:(#A:Complex)≠0:=by exact_mod_cast(fC.2 (show A.Nonempty from⟨x,X⟩)).ne'
 rw[FX,div_eq_iff e]
 simp[mul_ite,tQ,if_pos X]
 ring
lemma Kd.t7(c:Kd A F) V (X:x∈A):rsp (square A) (rep A V) F x=Jm.t7 A V F x:=by
 change d4 _ F (F2 A _)=_
 rw[c.uQ,d4,square,ep,ix]
 change _=𝔼 y∈A,F (x,y)*V y
 refine ec rfl λy _=>?_
 simp only[Sk]
 simpa only[eq_comm] using kV (λt=>F (t,y)) (V y) X
lemma Msk(p:SP P D n C)(k:A⊆P) t x:#((M5 A t).filter λj=>j.1=x)<=3:=by
 refine(Fl Ps ?_ ?_).t (p.pA x t)
 ·intro j H
  let⟨H,l⟩:=Fm.1 H
  let⟨H,s⟩:=Fm.1 H
  exact Fm.2 ⟨k (Fp.1 H).2,by rw[←l,norm_sub_rev];exact s⟩
 exact λ_ e _ e' h=>Pe ((Fm.1 e).2.t (Fm.1 e').2.s) h
abbrev Ri(l:SP P D n C)(e:A⊆P):=show ∑j∈square A,(1:Real)/#(_)<=#D by
 let k (j)(H:j∈square A):s0 j∈D:=l.basic.c5 _ (e (Fp.1 H).1) _ (e (Fp.1 H).2)
 rw[←sT k]
 calc
  _<=∑ _∈D,(1:Real):=by
   apply Fs
   intro t _
   change ∑j∈M5 A t,(1:Real)/#(M5 A (s0 j))<=1
   calc _=∑ _∈M5 A t,(1:Real)/#(M5 A t):=fc rfl λ_ H=>by rw[(Fm.1 H).2]
    _<=_:=by
     rw[FN,nsmul_eq_mul,mul_one_div]
     by_cases h:#(M5 A t)=0
     ·simp[h]
     exact(div_self (by exact_mod_cast h:((M5 A t).card:Real)≠0)).le
  _=_:=by simp
lemma BLL(h:SP P D n C)(H:A⊆P)(l:n<=2*#A) (o:A.Nonempty)(p:0<=r)(u:∀x∈A,‖V x‖<=r):BL (square A) A (rep A V)<=6*C*r^2:=by
 have q:(0:Real)<#A:=by exact_mod_cast fC.2 o
 rw[←Rn (Bil ..),←Cr,(λA V=>(by
  rw[BL,CF]
  calc _=𝔼 x∈A,𝔼 j∈square A,rep A V x j*conj (Sk A V x j):=ec rfl λ_ _=>fcs ..
   _=_:=by
    rw[ix]
    refine ec rfl λj H=>?_
    simp only[Sk,apply_ite (starRingEnd Complex),map_mul,map_natCast,map_zero]
    simpa only[eq_comm] using kV (λx=>rep A V x j) _ (Fp.1 H).1:(BL (square A) A (rep A V):Complex)=𝔼 j∈square A,rep A V j.1 j*conj (V j.2)))]
 apply vg.t
 rw[FX,square,FC,nc,div_le_iff₀ (by positivity)]
 have e:(#D:Real)<=C*(2*(#A:Real)):=by exact_mod_cast h.s6.t (Nm _ l)
 calc
  _<=∑j∈square A,3*(#A*r)*r*((1:Real)/#(M5 A (s0 j))):=by
   apply Fs
   intro j k
   rw[norm_mul,Cc]
   apply le_trans (mul_le_mul (by
    rw[rep,F2,FX,norm_div,CT]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have e:(∑i∈M5 A (s0 j),Sk A V j.1 i)=∑i∈(M5 A (s0 j)).filter (λi=>i.1=j.1),(#A:Complex)*V i.2:=by rw[sf];rfl
    rw[e]
    refine(norm_sum_le ..).t ?_
    calc
     _<=∑ _∈(M5 A (s0 j)).filter _,(#A:Real)*r:=by
      apply Fs
      intro i Q
      rw[norm_mul,CT]
      exact mul_le_mul_of_nonneg_left (u _ (Fp.1
       (Fm.1 (Fm.1 Q).1).1).2) (by positivity)
     _<=_:=by
      rw[FN,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Msk h H (s0 j) j.1) (by positivity):‖rep A V j.1 j‖<=(3*(#A*r))/#(M5 A (s0 j))) (u _ (Fp.1 k).2)
    (norm_nonneg _) (by positivity))
   rw[div_mul_eq_mul_div,mul_one_div]
  _<=3*(#A*r)*r*(C*(2*(#A:Real))):=by
   rw[←fm]
   exact mul_le_mul_of_nonneg_left ((Ri h H).t e) (by positivity)
  _=_:=by ring
lemma Tst A F V z:t7 A V (λj=>z*F j)=λx=>z*t7 A V F x:=by
 ext1 x
 simp[t7,fX,mul_assoc]
lemma Tes A F G V:t7 A V (F-G)=t7 A V F-t7 A V G:=by
 ext1 x
 simp[t7,Pi.sub_apply,sub_mul,Fx]
lemma rsc(S:Finset α) f(T:0<t) b:en S (λx=>(t:Complex)⁻¹*f x)<=b↔en S f<=b*t^2:=by rw[ye,norm_inv,Cr,Rn T.le,inv_pow,inv_mul_le_iff₀ (by bound),mul_comm (t^2)]
lemma PCK{M:γ->P1->Complex} (U:SP P D n C)(o:A⊆P)(v:n<=2*#A)(w:A.Nonempty) (z:0<=r)(Q:∀x∈A,‖V x‖<=r)(q:0<K)(B:6*C*r^2<=K) (T:0<t)(Z:∀i∈I,Kd A (M i)) (s:∀i∈I,∀j∈I,en (square A) (M i-M j)<=t^2):∃J⊆I,#I<=pB K*#J∧∀i∈J,∀j∈J,en A (t7 A V (M i)-t7 A V (M j))<=(5/(K:Real))*t^2:=by
 let L:=λi j=>(t:Complex)⁻¹*M i j
 have l (i j):L i-L j=λx=>(t:Complex)⁻¹*(M i-M j) x:=by
  ext1 x
  simp[L,mul_sub]
 have S:sX (square A) I L:=by
  intro i d j H
  rw[l,rsc _ _ T,one_mul]
  exact s i d j H
 obtain⟨J,e,k,p⟩:=(let a:=square A;let b:=rep A V;let c:=(BLL U o v w z Q).t B;show ∃J⊆I,#I<=pB K*#J/\∀j∈J,∀k∈J,en A _<=5/(K:Real) by
  have U:(0:Real)<K:=by exact_mod_cast q
  have i:BL a A b<=((K^2:Nat):Real)*(1/(K:Real)):=c.t (by push_cast;field_simp;exact le_rfl)
  have e:=I6 q S c i
  have l:1/(K:Real)+((K^2:Nat):Real)*Qe K=5/(K:Real):=by
   unfold Qe
   push_cast
   field_simp
   ring
  unfold w1 at e
  rwa[l] at e)
 refine⟨J,e,k,?_⟩
 intro i d j H
 have Q:=p i d j H
 have E:=((Z _ (e d)).sub (Z _ (e H))).mul ((t:Complex)⁻¹)
 rwa[l,(λV=>EK (λ_ X=>E.t7 V X)),Tst,rsc _ _ T,Tes] at Q
end
end NY.Jm
end
section
open Finset Filter Real
open scoped Classical ComplexConjugate
namespace NY.SF
open NY.Wv NY.Sw NY.Sw.oo NY.SH NY.VS
open NY.Ph (cH)
open NY.DG (U uJ uh UN Ua Uw US)
variable{α β:Type}{a b d e t:Real}{K T m:Nat}{r:Nat->Real}
variable{s:SD}{X Y V W:Go}{J L:Nat->Finset P1}{x y z p q c h:Seq} {f g:F9}{u v l:LB}
open scoped BigOperators
open NY.Jm (en EN EK enb enn ye dh vc vg
  square t7 F2 Kd cp)
variable{S:Nat->Finset α}{F G H D:Nat->α->Complex} {φ I u' v':LB}
abbrev HM:=Nat->P1->Complex
abbrev Gq(X:Go):=λi=>square (X i)
abbrev P9(S:Nat->Finset α)(F:Nat->α->Complex):=λi=>en (S i) (F i)
abbrev cV(x:Seq):Nat->α->Complex:=λi _=>x i
abbrev m4(S:Nat->Finset α)(F:Nat->α->Complex):Seq:=λi=>𝔼 x∈S i,F i x
structure SD.L2(s:SD)(S:Nat->Finset α)(F:Nat->α->Complex)(a:Real):Prop where
 rt:s.w.O (P9 S F) (a+a)
def SD.B0(s:SD) S(F:Nat->α->Complex):=∀x,In x S->s.w.O (ap F x) 0
lemma SD.L2.le(h:s.L2 S F a)(B:a<b):∀ᶠ i in U,en (S i) (F i)<=s.w.R b i^2:=by
 filter_upwards[h.rt (b+b) (by linarith)] with i H
 rw[sq,←RB]
 rwa[Rn (EN ..)] at H
lemma SD.L2.of_le(h:∀ᶠ i in U,en (S i) (F i)<=s.w.R a i^2):s.L2 S F a:=by
 refine⟨OO ?_⟩
 filter_upwards[h] with i H
 rw[Rn (EN ..),RB,←sq]
 exact H
lemma SD.L2.c1(h:s.L2 S F a)(j:∀ᶠ i in U,∀x∈S i,F i x=G i x):s.L2 S G a:=⟨h.rt.c1 (j.m λ_ e=>EK e)⟩
lemma SD.L2.avg(h:s.L2 S F a)(j:∀ᶠ i in U,(S i).Nonempty):s.w.O (m4 S F) a:=by
 intro b B
 filter_upwards[h.le B,j] with i H k
 exact le_of_sq_le_sq ((vc k _).t H) (s.w.rP b i).le
lemma SD.B0.le[Nonempty α](h:s.B0 S F)(B:0<b):∀ᶠ i in U,∀x∈S i,‖F i x‖<=s.w.R b i:=Qi λ_ e=>h _ e b B
lemma SD.B0.l2[Nonempty α](h:s.B0 S F)(j:∀ᶠ i in U,(S i).Nonempty):s.L2 S F 0:=by
 refine⟨λb B=>?_⟩
 filter_upwards[h.le (show 0<b/2 by linarith),j] with i H k
 rw[Rn (EN ..)]
 exact(enb k H).t (by rw[sq,←RB,add_halves])
abbrev SD.Bd.le(h:s.Bd u)(B:0<b):=SD.B0.le h B
abbrev SD.Bd.l2(h:s.Bd u):=SD.B0.l2 h s.f4.ne
abbrev SD.Bd.avg(h:s.Bd u):=h.l2.avg s.f4.ne
lemma SD.Bd.c2(h:s.w.O c 0):s.Bd (cV c):=λ_ _=>h
lemma SD.Bd.o2(s:SD):s.Bd 1:=λ_ _=>Oc s.w (1:Complex)
lemma ena(A:Finset α) f g:en A (f+g)<=2*(en A f+en A g):=by
 unfold en
 rw[←eA,fX]
 apply ee
 intro x _
 refine(pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).t ?_
 nlinarith[sq_nonneg (‖f x‖-‖g x‖)]
lemma SD.L2.add(h:s.L2 S F a)(k:s.L2 S G a):s.L2 S (F+G) a:=by
 refine⟨((Oc s.w (2:Real)).bL (h.rt.add k.rt)).of_le ?_⟩
 filter_upwards with i
 rw[Rn (EN ..)]
 exact(ena ..).t (Real.le_norm_self _)
lemma SD.L2.sub(h:s.L2 S F a)(k:s.L2 S G a):s.L2 S (F-G) a:=by
 rw[sub_eq_add_neg]
 exact h.add (⟨k.rt.c1 (Eventually.of_forall λ_=>(enn ..).s)⟩:s.L2 S (-G) a)
lemma SD.L2.c2(h:s.w.O c a)(j:∀ᶠ i in U,(S i).Nonempty):s.L2 S (cV c) a:=by
 refine⟨λb B=>?_⟩
 filter_upwards[j,h (b/2) (by linarith)] with i H u
 rw[Rn (EN ..)]
 exact(enb (f:=cV c i) H (λ_ _=>u)).t (by rw[sq,←RB,add_halves])
lemma SD.L2.mul[Nonempty α](h:s.L2 S F a)(k:s.B0 S G):s.L2 S (F*G) a:=by
 refine⟨λb B=>?_⟩
 let d:=(b-(a+a))/4
 have j:0<d:=by unfold d;linarith
 filter_upwards[h.rt (b-(d+d)) (by unfold d;linarith),k.le j] with i H n
 rw[Rn (EN ..)] at H⊢
 calc
  _<=en (S i) (F i)*s.w.R d i^2:=by
   unfold en
   rw[nx]
   refine ee ?_
   intro x o
   simp only[Pi.mul_apply,norm_mul,mul_pow]
   exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (n _ o) _) (sq_nonneg _)
  _<=_:=(mul_le_mul_of_nonneg_right H (sq_nonneg _)).t (by rw[sq,←RB,←RB,sub_add_cancel])
lemma SD.L2.bm[Nonempty α](h:s.L2 S F a)(k:s.B0 S G):s.L2 S (G*F) a:=by
 rw[mul_comm]
 exact h.mul k
abbrev left(u:LB):HM:=λi j=>u i j.1
abbrev right(u:LB):HM:=λi j=>u i j.2
def delta(u:LB):HM:=left u-right u
def m6(u v:LB):HM:=delta u*delta v
def P3(u:LB):HM:=left u+right u
def c3(u v:LB):HM:=left u*right v+left v*right u
abbrev SD.R4(s:SD)(I:LB)(F:HM):LB:=λi=>t7 (s.A i) (I i) (F i)
abbrev SD.c4(s:SD)(I u:LB):=m4 s.A (u*I)
lemma M9 u v:m6 u v=P3 (u*v)-c3 u v:=by
 ext i j
 simp[m6,delta,P3,c3,left,right,Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
 ring
lemma SD.Xy(s:SD):∀ᶠ i in U,(Gq s.A i).Nonempty:=s.f4.ne.m λ_ e=>e.product e
lemma SD.L2.ll(h:s.L2 s.A u a):s.L2 (Gq s.A) (SF.left u) a:=by
 refine⟨h.rt.c1 ?_⟩
 filter_upwards[s.f4.ne] with i H
 simp only[P9,en,Gq,square,ep,SF.left,eC H]
lemma SD.L2.right(h:s.L2 s.A u a):s.L2 (Gq s.A) (SF.right u) a:=by
 refine⟨h.rt.c1 ?_⟩
 filter_upwards[s.f4.ne] with i H
 simp only[P9,en,Gq,square,ep,SF.right,eC H]
lemma SD.L2.delta(h:s.L2 s.A u a):s.L2 (Gq s.A) (SF.delta u) a:=h.ll.sub h.right
lemma SD.L2.P3(h:s.L2 s.A u a):s.L2 (Gq s.A) (SF.P3 u) a:=h.ll.add h.right
lemma SD.Bd.ll(h:s.Bd u):s.B0 (Gq s.A) (SF.left u):=λx e=>h (λi=>(x i).1) (e.m λ_ t=>(Fp.1 t).1)
lemma SD.Bd.right(h:s.Bd u):s.B0 (Gq s.A) (SF.right u):=λx e=>h (λi=>(x i).2) (e.m λ_ t=>(Fp.1 t).2)
lemma SD.Bd.delta(h:s.Bd u):s.B0 (Gq s.A) (SF.delta u):=λ_ e=>(h.ll _ e).sub (h.right _ e)
lemma SD.Bd.P3(h:s.Bd u):s.B0 (Gq s.A) (SF.P3 u):=λ_ e=>(h.ll _ e).add (h.right _ e)
lemma SD.L2.m6(h:s.L2 s.A (u-u') a)(k:s.L2 s.A (v-v') a) (U:s.Bd u')(V:s.Bd v):s.L2 (Gq s.A) (SF.m6 u v-SF.m6 u' v') a:=by
 have w (u v:LB):SF.delta (u-v)=SF.delta u-SF.delta v:=by
  ext1 i;ext1 j
  simp only[SF.delta,SF.left,SF.right,Pi.sub_apply]
  abel
 have n:=h.delta
 have o:=k.delta
 rw[w] at n o
 exact(let b:=SF.delta u;let c:=SF.delta u';let d:=SF.delta v;let e:=SF.delta v';(by
  rw[show b*d-c*e=(b-c)*d+c*(d-e) by rw[sub_mul,mul_sub];abel]
  exact(n.mul V.delta).add (o.bm U.delta):s.L2 (Gq s.A) (b*d-c*e) a))
lemma SD.L2.c4(h:s.L2 s.A (u-u') a)(p:s.Bd I):s.w.O (s.c4 I u-s.c4 I u') a:=by
 apply((h.mul p).avg s.f4.ne).c1
 exact Eventually.of_forall λi=>by simp[SD.c4,m4,Pi.mul_apply,sub_mul,Fx]
lemma SD.Bd.c4(h:s.Bd u)(p:s.Bd I):s.w.O (s.c4 I u) 0:=(h.mul p).avg
abbrev SD.center(s:SD) u:=s7 u (m4 s.A u)
abbrev SD.Uc(s:SD) f:=s.center (UF f)
abbrev SD.Vc(s:SD) f:=s.center (QS f)
structure SD.CK(s:SD)(u v:LB):Prop extends s.M6 u v where
 col:∀ᶠ i in U,Kd (s.A i) (m6 u v i)
 mea:m4 s.A u=ᶠ[U] 0
 mnV:m4 s.A v=ᶠ[U] 0
lemma SD.CNT(s:SD) u:m4 s.A (s.center u)=ᶠ[U] 0:=by
 filter_upwards[s.f4.ne] with i h
 simp only[m4,SD.center,s7,Fx,eC h,sub_self,Pi.zero_apply]
lemma SD.VY.clean(F:s.VY f):s.CK (s.Uc f) (s.Vc f):=by
 refine⟨F.m3 F.ll.avg F.right.avg,?_,s.CNT _,s.CNT _⟩
 filter_upwards[F.f8,s.sub] with i h B
 intro j O k Z M
 let⟨n,o⟩:=Fp.1 O
 let⟨w,A⟩:=Fp.1 Z
 simp only[m6,delta,SF.left,SF.right,SD.Uc,SD.Vc,SD.center,SF.s7,Pi.mul_apply,Pi.sub_apply,sub_sub_sub_cancel_right]
 exact PJ.e6 h (B n) (B o) (B w) (B A) M
def mix(p q:Seq)(u v:LB):LB:=cV p*u+cV q*v
def skw(p q:Seq)(u v:LB):LB:=cV p*u-cV q*v
abbrev SD.YW(s:SD)(I u v:LB):=mix (s.c4 I v) (s.c4 I u) u v
abbrev SD.Tr(s:SD)(I u v:LB):=skw (s.c4 I v) (s.c4 I u) u v
lemma SD.rwq(s:SD) I u v:s.R4 I (m6 u v)=cV (m4 s.A I)*(u*v)+cV (s.c4 I (u*v))-s.YW I u v:=by
 rw[M9]
 ext i x
 simp[SD.R4,t7,P3,c3,left,right,SD.YW,mix,cV,SD.c4,m4,Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
 rw[nx,←eA,nx,nx,←eA,←Fx]
 exact ec rfl λ_ _=>by ring
lemma SD.CK.Rwn(h:s.CK u v):∀ᶠ i in U,∀x,s.R4 1 (m6 u v) i x=(u*v) i x+m4 s.A (u*v) i:=by
 rw[s.rwq]
 filter_upwards[h.mea,h.mnV,s.f4.ne] with i H V j
 intro x
 simp[SD.YW,mix,SD.c4,cV,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,mul_one]
 rw[H,V]
 simp[m4,eC j]
lemma SD.L2.diag(h:s.L2 s.A (s.R4 1 (SF.m6 u v)-s.R4 1 (SF.m6 u' v')) a) (p:s.CK u v)(V:s.CK u' v'):s.L2 s.A (u*v-u'*v') a:=by
 let L:=s.R4 1 (SF.m6 u v)-s.R4 1 (SF.m6 u' v')
 let F:=u*v-u'*v'
 have j:∀ᶠ i in U,∀x,L i x=F i x+m4 s.A F i:=by
  filter_upwards[p.Rwn,V.Rwn] with i H n
  intro x
  change s.R4 1 _ i x-s.R4 1 _ i x=_
  rw[H,n]
  simp[m4,F,Fx]
  abel
 have k:s.w.O (m4 s.A F) a:=by
  refine((h.avg s.f4.ne).t3 (Oc s.w ((2:Complex)⁻¹))).c1 ?_
  filter_upwards[j,s.f4.ne] with i H o
  change(𝔼 x∈s.A i,L i x)*(2:Complex)⁻¹=_
  simp_rw [H]
  rw[eA,eC o]
  change(m4 s.A F i+m4 s.A F i)*(2:Complex)⁻¹=_
  ring
 apply(h.sub (SD.L2.c2 k s.f4.ne)).c1
 filter_upwards[j] with i H
 intro x _
 exact sub_eq_of_eq_add (H x)
lemma SD.Bd.mix(U:s.Bd u)(V:s.Bd v)(P:s.w.O p 0)(i:s.w.O q 0):s.Bd (SF.mix p q u v):=λ_ e=>((SD.Bd.c2 P).mul U _ e).add ((SD.Bd.c2 i).mul V _ e)
structure SD.RU(s:SD)(I u v u' v':LB)(a:Real):Prop where
 YW:s.L2 s.A (s.YW I u v-s.YW I u' v') a
 Cff:s.w.O (s.c4 I v-s.c4 I v') a
 cff:s.w.O (s.c4 I u-s.c4 I u') a
def SD.I0(s:SD) u v φ I:=s.w.I (s.c4 φ v*s.c4 I u-s.c4 φ u*s.c4 I v) 0
lemma SD.RU.mix(h:s.RU I u v u' v' a)(U:s.Bd u')(V:s.Bd v'):s.L2 s.A (SF.mix (s.c4 I v) (s.c4 I u) (u-u') (v-v')) a:=by
 let j:=h.YW.sub (((SD.L2.c2 h.Cff s.f4.ne).mul U).add ((SD.L2.c2 h.cff s.f4.ne).mul V))
 convert j using 1
 ext1 i;ext1 x
 simp only[SD.YW,SF.mix,cV,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
 ring
lemma SD.L2.c9(h:s.L2 s.A (cV p*u) a)(P:s.w.I p 0):s.L2 s.A u a:=by
 apply(h.bm (SD.Bd.c2 P.Rz)).c1
 filter_upwards[P.ne] with i H
 intro x _
 exact inv_mul_cancel_left₀ H _
section
variable{E T₀ T₁:Nat->Finset α}
abbrev D0(S E:Nat->Finset α):=λi=>(#(E i):Real)/#(S i)
abbrev m1(S E:Nat->Finset α):=λi=>S i\E i
abbrev b5(S E:Nat->Finset α):=λi=>S i∩E i
structure SD.Kp(s:SD)(S E:Nat->Finset α):Prop where
 sub:SF.S9 E S
 zi:s.w.S0 (D0 S (m1 S E))
lemma SD.Kp.I7(h:s.Kp S T₀)(k:s.Kp S T₁):s.Kp S (b5 T₀ T₁):=by
 refine⟨(show SF.S9 _ T₀ from Eventually.of_forall λ_=>FL).trans h.sub,(h.zi.add k.zi).of_le ?_⟩
 filter_upwards with i
 have n:S i\(T₀ i∩T₁ i)⊆(S i\T₀ i)∪(S i\T₁ i):=by
  grind
 simp only[D0,m1,b5,Pi.add_apply,←add_div]
 rw[Rn (by positivity),Rn (by positivity)]
 exact div_le_div_of_nonneg_right (by exact_mod_cast(Fc n).t (FU ..)) (by positivity)
lemma SD.L2.kI(h:s.L2 S F a)(k:a<b):∃E,s.Kp S E∧∀ᶠ i in U,∀x∈E i,‖F i x‖<=s.w.R b i:=by
 let E i:=(S i).filter λx=>‖F i x‖<=s.w.R b i
 refine⟨E,⟨Eventually.of_forall λ_=>Ff ..,?_⟩,Eventually.of_forall λ_ _ e=>(Fm.1 e).2⟩
 let⟨t,o,A⟩:=exists_between k
 apply(s.HR (show(t+t)-(b+b)<0 by linarith)).of_le
 filter_upwards[h.le o] with i H
 have n:(#(S i \ E i):Real)/#(S i)*(s.w.R b i)^2<=en (S i) (F i):=by
  let c:∀x∈(S i \ E i),(s.w.R b i)<=‖(F i) x‖:=λx j=>(lt_of_not_ge (λe=>(mem_sdiff.1 j).2 (Fm.2 ⟨(mem_sdiff.1 j).1,e⟩))).le
  rw[en,FX,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by simp)
  rw[←nsmul_eq_mul,←FN]
  exact(Fs (λx j=>pow_le_pow_left₀ ((s.w.rP b i).le) (c x j) _)).t (sL (show S i\E i⊆S i from fS) (λ_ _ _=>sq_nonneg _))
 rw[Rn (by unfold D0;positivity),Rn (s.w.rP _ _).le,Rsb,le_div_iff₀ (s.w.rP _ _),RB,RB,←sq,←sq]
 exact n.t H
lemma Ib{x}:In x (b5 S E)↔In x S∧In x E:=by simp[In,b5,fi,eventually_and]
lemma QA(S E:Nat->Finset α):SF.S9 (b5 S E) S:=Eventually.of_forall λ_=>FL
lemma SD.uw(s:SD):∀ᶠ i in U,#(s.A i)<=s.n i:=(s.sub.and s.ok).m λ_ e=>(Fc e.1).t e.2.basic.s3.le
lemma SD.Kp.HB(h:s.Kp S E)(n:∀ᶠ i in U,(S i).Nonempty) (w:SF.S9 T₀ S)(k:∀ᶠ i in U,#(S i)<=K*#(T₀ i)):∀ᶠ i in U,#(T₀ i)<=2*#(b5 T₀ E i):=by
 filter_upwards[(show ∀ᶠ i in U,2*K*#(S i\E i)<#(S i) from let a:=n;let b:=2*K;by
  filter_upwards[h.zi.lt (show(0:Real)<1/(b+1:Real) by positivity),a] with i H n
  have o:(0:Real)<#(S i):=by exact_mod_cast fC.2 n
  change ‖(#(S i\E i):Real)/#(S i)‖<1/((b:Real)+1) at H
  rw[Rn (by positivity),div_lt_div_iff₀ o (by positivity)] at H
  have k:(b:Real)*#(S i\E i)<#(S i):=by linarith[Nn (α:=Real) #(S i\E i)]
  exact_mod_cast k),w,k] with i H u o
 let j:=((Nm _ (Fc (fK u Subset.rfl))).tl H).te o
 rw[mul_comm 2,mul_assoc] at j
 have:=tL j
 have:=ca (T₀ i) (E i)
 unfold b5
 omega
lemma SD.Bt.kI(h:s.Bt X)(i:s.Kp s.A Y):s.Bt (b5 X Y):=by
 let⟨K,k⟩:=h.s3
 exact h.HB (QA ..) (i.HB s.f4.ne h.sub
  ((s.uw.and k).m λ_ e=>e.1.t e.2))
lemma SD.ks(h:s.w.S0 (P9 S F)):∃E,s.Kp S E∧∀x,In x E->s.w.S0 (ap F x):=by
 let⟨a,A,n⟩:=h
 let o:s.L2 S F (a/2):=⟨n.mono (by linarith)⟩
 let⟨E,k,j⟩:=o.kI (show a/2<a/4 by linarith)
 refine⟨E,k,λx e=>(s.HR (show a/4<0 by linarith)).of_le ?_⟩
 filter_upwards[j,e] with i H u
 rw[Rn (s.w.rP ..).le]
 exact H _ u
abbrev SD.L2.ks(h:s.L2 S F a)(A:a<0):=s.ks (h.rt.s6 (by linarith))
lemma SD.Kp.rg(h:s.Kp s.A X):s.Bt X:=by
 obtain⟨T,i⟩:=(s.f4.kI h).s3
 exact⟨h.sub,T,(i.and (Eventually.of_forall λ_=>fR)).m λ_ e=>e.1.t (Nm _ (Fc e.2))⟩
def f3(E:Nat->Finset α)(i:Nat)(x:α):Complex:=if x∈E i then 1 else 0
lemma flg(h:SF.S9 E S):m4 S (f3 E)=ᶠ[U] O3 (D0 S E):=by
 filter_upwards[h] with i hi
 simp only[m4,f3,FX,←sf,(show(S i).filter (·∈E i)=E i by grind),FN,nsmul_eq_mul,mul_one,O3,D0,Complex.ofReal_div,Complex.ofReal_natCast]
lemma pwr(h:SF.S9 E S):P9 S (f3 E)=ᶠ[U] D0 S E:=by
 filter_upwards[h] with i hi
 simp only[P9,en,f3,FX,apply_ite norm,norm_one,norm_zero,ite_pow,one_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,←sf,(show(S i).filter (·∈E i)=E i by grind),FN,nsmul_eq_mul,mul_one,D0]
lemma SD.Xg[Nonempty α](j:∀ᶠ i in U,(S i).Nonempty) (h:∀x,In x S->s.w.S0 (ap F x)):s.w.S0 (m4 S F):=by
 let⟨a,A,k⟩:=SD.uf (p:=λi x=>x∈S i) (g:=F) h
 refine(s.HR A).of_le ?_
 filter_upwards[j,k] with i H u
 rw[Rn (s.w.rP ..).le]
 exact vg.t (nX H u)
lemma SD.Kp.m4[Nonempty α](h:s.Kp S E)(k:∀ᶠ i in U,(S i).Nonempty) (C:s.B0 S F)(w:∀x,In x E->s.w.S0 (ap F x)):s.w.S0 (SF.m4 S F):=by
 let G:=f3 (m1 S E)
 obtain⟨a,O,n⟩:=h.zi.c1 (pwr (show SF.S9 _ S from Eventually.of_forall λ_=>fS)).symm
 have T:s.L2 S G (a/2):=⟨n.mono (by linarith)⟩
 have A:=((T.mul C).avg k).s6 (by linarith)
 have B:s.w.S0 (SF.m4 S (F-G*F)):=by
  apply s.Xg k
  intro x M
  rcases US (λi=>x i∈E i) with j|j
  ·refine(w _ j).c1 ?_
   filter_upwards[j] with i t
   simp[ap,G,f3,m1,t]
  refine(S6 s.w).c1 ?_
  filter_upwards[j,M] with i t o
  simp[ap,G,f3,m1,t,o]
 apply(B.add A).c1
 exact Eventually.of_forall λi=>by simp[SF.m4,Fx]
lemma SD.Bd.f3(s:SD)(X:Go):s.Bd (SF.f3 X):=by
 intro x _
 apply Of (a:=1)
 exact Eventually.of_forall λi=>by simp[ap,SF.f3];split<;>simp
abbrev SD.proj(s:SD)(G:HM):HM:=λi=>F2 (s.A i) (G i)
def SD.res(s:SD)(u:LB):HM:=P3 u-s.proj (P3 u)
abbrev SD.dua(s:SD)(u:LB):HM:=λi=>cp (s.res u i)
lemma SD.B0.proj{F:HM}(h:s.B0 (Gq s.A) F):s.B0 (Gq s.A) (s.proj F):=by
 intro x n a j
 filter_upwards[h.le j,n] with i H k
 exact vg.t (nX ⟨x i,(Fm.2 ⟨k,rfl⟩)⟩ λ_ e=>H _ (Fm.1 e).1)
lemma SD.Bd.res(h:s.Bd u):s.B0 (Gq s.A) (s.res u):=λ_ e=>(h.P3 _ e).sub (h.P3.proj _ e)
lemma SD.Bd.dua(h:s.Bd u):s.B0 (Gq s.A) (s.dua u):=λ_ e=>(h.res _ e).of_le (Eventually.of_forall λ_=>(Cc _).le)
lemma SD.M6.s8(C:s.M6 u v):s.w.I (P9 (Gq s.A) (s.res (u*v))) 0:=by
 apply(sW s.w _).rl
 intro h
 let⟨L,T,t⟩:=s.ks h
 let⟨X,j,S,l⟩:=C.Esc
 have A:=(let J:=λi=>X i×ˢ X i;show s.My _ by
  obtain⟨K,k⟩:=(j.XK j)
  have w:∀ᶠ i in U,#(Gq s.A i)<=K*#(J i):=by
   filter_upwards[s.uw,k] with i a j
   rw[Gq,square,FC,←sq]
   exact(Np a _).t j
  refine⟨K*2,?_⟩
  filter_upwards[k,T.HB s.Xy (j.sub.Rj j.sub) w] with i a j
  rw[mul_assoc]
  exact a.t (Nm _ j))
 apply C.frb j S l A (QA ..)
 intro x y k z p n b
 let⟨M,O⟩:=((Ib.1 k).1.up (j.sub.Rj j.sub)).EU
 let⟨Z,o⟩:=((Ib.1 n).1.up (j.sub.Rj j.sub)).EU
 let B:=C.ll.mul C.right
 unfold SD.rd
 rw[←(B _ M).P3 (B _ O),←(B _ Z).P3 (B _ o)]
 apply(((B _ M).add (B _ O)).eq ((B _ Z).add (B _ o))).2
 apply((t (A0 x y) (Ib.1 k).2).sub (t (A0 z p) (Ib.1 n).2)).c1
 filter_upwards[b] with i a
 simp only[ap,SD.res,P3,SD.proj,F2,A0,jn,Pi.sub_apply,Pi.add_apply,a,sub_sub_sub_cancel_right]
abbrev SD.amp(s:SD)(u:LB):=O3 (P9 (Gq s.A) (s.res u))
lemma zz{A}{F}(h:Kd A F) G:Jm.d4 (square A) F (cp (G-F2 A G))=0:=by
 let i:cp (G-F2 A G)=cp G-F2 A (cp G):=by
  rw[←Jm.kX];ext x;simp[cp,Pi.sub_apply,map_sub]
 rw[i,h.Rsd]
abbrev SD.CK.CMP(M:s.CK u v)(n:s.Bd l) (h:s.L2 s.A (l-u*v) a):=show s.w.O (s.amp l-m4 (Gq s.A) (_)) a by
 refine((h.P3.mul n.dua).avg s.Xy).c1 ?_
 rw[(λu=>(by
  ext1 i
  change(en _ _:Complex)=Jm.d4 _ _ _
  rw[←Jm.dK]
  change Jm.d4 _ (P3 u i-F2 (s.A i) (P3 u i)) _=_
  rw[Jm.Dt]
  exact sub_eq_self.2 (zz (Jm.Xu (s.A i) (P3 u i)) (P3 u i)):s.amp u=m4 (Gq s.A) (P3 u*s.dua u)))]
 filter_upwards[(by
  filter_upwards[M.col] with i T
  have j:=zz T (P3 l i)
  rw[M9,Pi.sub_apply,Jm.Dt] at j
  exact sub_eq_zero.1 j:m4 (Gq s.A) (P3 (u*v)*s.dua l)=ᶠ[U] m4 (Gq s.A) (c3 u v*s.dua l))] with i T
 rw[Pi.sub_apply,←T]
 let k:P3 (l-u*v)=P3 l-P3 (u*v):=by
  ext1 i;ext1 j
  simp only[P3,SF.left,SF.right,Pi.add_apply,Pi.sub_apply];abel
 rw[k,sub_mul]
 simp only[m4,Pi.sub_apply,Fx]
lemma Slc A(u v:Complex->Complex)(F:P1->Complex) x:(𝔼 y∈A,(u x*v y+v x*u y)*F (x,y))=u x*(𝔼 y∈A,v y*F (x,y))+v x*(𝔼 y∈A,u y*F (x,y)):=by
 rw[fX,fX,←eA]
 exact ec rfl λ_ _=>by ring
abbrev sli(F:HM)(x:Seq):LB:=λi y=>F i (x i,y)
lemma SD.B0.sli{F:HM}(h:s.B0 (Gq s.A) F)(i:In x s.A):s.Bd (SF.sli F x):=λ_ j=>h _ (i.A0 j)
lemma SD.kA(u:s.w.I x 0)(i:s.w.S0 (x-y)):s.w.I y 0:=by
 let⟨_,A,j⟩:=i
 exact u.a7 j A
section
variable{M N:Nat->α->Complex->Complex}
abbrev SD.E4(s:SD)(M N:Nat->α->Complex->Complex)(l:LB)(i:Nat)(j:α)(x:Complex):=𝔼 y∈s.A i,(M i j x*N i j y+N i j x*M i j y)*s.dua l i (x,y)
def SD.YC(s:SD) I u v:=s.w.I (s.c4 I v) 0∨s.w.I (s.c4 I u) 0
lemma SD.CK.FRS[Nonempty α](O:s.CK u v)
  (hn:∀ᶠ i in U,(S i).Nonempty)(w:a<0)
  (h:∀j,In j S->s.CK (ap M j) (ap N j))
  (P:∀j,In j S->s.L2 s.A (u*v-ap M j*ap N j) a):∃I,s.Bd I∧∃E,SF.S9 E S∧s.w.I (D0 S E) 0∧∀j,In j E->s.YC I (ap M j) (ap N j):=by
 have T:=O.ll.mul O.right
 obtain⟨x,Z,J⟩:∃x,In x s.A∧s.w.I _ 0:=by
  let G i j:=𝔼 x∈s.A i,s.E4 M N (u*v) i j x
  let H i x:=𝔼 j∈S i,s.E4 M N (u*v) i j x
  have k (j)(o:In j S):s.w.S0 (ap (cV (s.amp (u*v))-G) j):=by
   refine((λj o=>((h j o).CMP T (P j o)).s6 w) _ o).c1 ?_
   filter_upwards with i
   simp only[m4,Gq,square,ep,c3,left,right,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,ap,cV,G,SD.E4]
  have K:s.w.I (m4 s.A H) 0:=by
   refine SD.kA O.toM6.s8.O8 ((s.Xg hn k).c1 ?_)
   filter_upwards[hn] with i K
   simp only[m4,Pi.sub_apply,Fx,cV,eC K,G,H]
   rw[ix (S i) (s.A i)]
  by_contra! j
  exact(s.Xg s.f4.ne (λx k=>(sW s.w _).rr (j x k))).n5 K
 let I:=sli (s.dua (u*v)) x
 have L:=T.dua.sli Z
 let F i j:=s.E4 M N (u*v) i j (x i)
 have B (j:Nat->α):ap F j=ap (ap M j) x*s.c4 I (ap N j)+ap (ap N j) x*s.c4 I (ap M j):=(funext λi=>Slc (s.A i) (M i (j i)) (N i (j i)) (s.dua (u*v) i) (x i))
 have l:s.B0 S F:=by
  intro j o
  rw[B]
  have A:=h j o
  exact((A.ll _ Z).t3 (A.right.c4 L)).add ((A.right _ Z).t3 (A.ll.c4 L))
 obtain⟨E,b,O,C⟩:∃E,SF.S9 E S∧s.w.I (D0 S E) 0∧∀x,In x E->s.w.I (ap F x) 0:=by
  let E i:=(S i).filter λx=>‖m4 S F i‖<=2*‖F i x‖
  let G:=f3 E*F
  have o (i):E i⊆S i:=Ff ..
  have n (i x)(j:x∈S i):‖F i x-G i x‖<=‖m4 S F i‖/2:=by
   by_cases h:x∈E i
   ·simp[G,f3,h];positivity
   have k:=not_le.1 (λt=>h (Fm.2 ⟨j,t⟩))
   simp only[G,f3,Pi.mul_apply,if_neg h,zero_mul,sub_zero]
   linarith
  have O:s.w.I (m4 S G) 0:=by
   apply(sW s.w _).rl
   intro k
   apply(k.bm (Oc s.w (2:Complex))).n5
   apply J.of_le
   filter_upwards[hn] with i K
   have J:‖m4 S F i-m4 S G i‖<=‖m4 S F i‖/2:=by
    conv_lhs=>unfold m4
    rw[←Fx]
    exact vg.t (nX K (n i))
   rw[Pi.mul_apply,norm_mul,Co]
   linarith[norm_le_norm_sub_add (m4 S F i) (m4 S G i)]
  refine⟨E,Eventually.of_forall o,?_,?_⟩
  ·apply(sW s.w _).rl
   intro B
   have M:s.Kp S (m1 S E):=by
    refine⟨Eventually.of_forall λ_=>fS,B.c1 ?_⟩
    filter_upwards with i
    have n:S i\(S i\E i)=E i:=by
     ext x
     rw[tD,tD]
     exact⟨λh=>CB λe=>h.2 ⟨h.1,e⟩,λh=>⟨o i h,λe=>e.2 h⟩⟩
    simp only[D0,m1,n]
   have A:s.B0 S G:=by
    intro x j
    apply(l x j).of_le
    filter_upwards with i
    simp only[ap,G,f3,Pi.mul_apply]
    split<;>simp
   apply(M.m4 hn A ?_).n5 O
   intro x j
   apply(S6 s.w).c1
   filter_upwards[j] with i K
   simp[ap,G,f3,(mem_sdiff.1 K).2]
  intro x j
  apply(sW s.w _).rl
  intro k
  apply(k.bm (Oc s.w (2:Complex))).n5
  apply J.of_le
  filter_upwards[j] with i K
  rw[Pi.mul_apply,norm_mul,Co]
  exact(Fm.1 K).2
 refine⟨I,L,E,b,O,?_⟩
 intro j o
 have c:=C j o
 rw[B] at c
 have A:=h _ (o.up b)
 rcases sW s.w (s.c4 I (ap N j)) with k|k
 ·rcases sW s.w (s.c4 I (ap M j)) with n|n
  ·exact(((k.bm (A.ll _ Z)).add (n.bm (A.right _ Z))).n5 c).elim
  exact Or.inr n
 exact Or.inl k
abbrev SD.cf(s:SD) I u:=s.w.ev (s.c4 I u)
lemma SD.CK.Zu(h:s.CK u v)(p:s.Bd I):s.Bd (s.Tr I u v):=((SD.Bd.c2 (h.right.c4 p)).mul h.ll).sub ((SD.Bd.c2 (h.ll.c4 p)).mul h.right)
lemma SD.CK.TU(h:s.CK u v)(p:s.Bd I)(i:In x s.A):s.rd (s.Tr I u v) x=s.cf I v*s.rd u x-s.cf I u*s.rd v x:=(let a:=h.right.c4 p;let b:=h.ll.c4 p;by
  refine((a.t3 (h.ll _ i)).m1 (b.t3 (h.right _ i))).t ?_
  rw[a.product (h.ll _ i),b.product (h.right _ i)])
lemma SD.CK.QN(h:s.CK u v)(p:s.Bd I)(i:In x s.A):s.rd (s.YW I u v) x=s.cf I v*s.rd u x+s.cf I u*s.rd v x:=(let a:=h.right.c4 p;let b:=h.ll.c4 p;by
  refine((a.t3 (h.ll _ i)).P3 (b.t3 (h.right _ i))).t ?_
  rw[a.product (h.ll _ i),b.product (h.right _ i)])
lemma SD.CK.U4(h:s.CK u v)(p:s.Bd I)(c:s.YC I u v):∃X,s.Bt X∧s.UO X (s.Tr I u v):=by
 let o:=c.imp (λe=>e.n3 (h.right.c4 p)) (λe=>e.n3 (h.ll.c4 p))
 let k:=h.Zu p
 let⟨X,j,U,H⟩:=h.Esc
 by_cases a:s.cf I v=0
 ·refine⟨X,j,λx i=>⟨k _ (i.up j.sub),SC.uO ?_⟩⟩
  change s.rd _ x≠0
  rw[h.TU p (i.up j.sub),a,zero_mul,zero_sub]
  exact neg_ne_zero.2 (mul_ne_zero (o.rl (not_not.2 a)) (H.ne i))
 by_cases B:s.cf I u=0
 ·refine⟨X,j,λx i=>⟨k _ (i.up j.sub),SC.uO ?_⟩⟩
  change s.rd _ x≠0
  rw[h.TU p (i.up j.sub),B,zero_mul,sub_zero]
  exact mul_ne_zero a (U.ne i)
 let⟨V,n,i⟩:=h.toM6.U7 (l:=s.Tr I u v) a (neg_ne_zero.2 B) (λx j=>by rw[h.TU p j,neg_mul,sub_eq_add_neg])
 exact⟨V,n,λ_ e=>⟨k _ (e.up n.sub),i _ e⟩⟩
lemma SKW{K:Type}[CommRing K]{A B x y z p:K} (h:A*x+B*y=A*z+B*p)(e:x*y=z*p):(A*x-B*y)^2=(A*z-B*p)^2:=by calc _=(A*x+B*y)^2-4*A*B*(x*y):=by ring
  _=_:=by rw[h,e];ring
lemma SD.L2.Bm(h:s.L2 s.A (u-v) a)(j:a<0)(U:s.Bd u)(V:s.Bd v):∃Y,s.Kp s.A Y∧∀x,In x Y->s.rd u x=s.rd v x:=by
 let⟨Y,i,k⟩:=h.ks j
 exact⟨Y,i,λx e=>((U _ (e.up i.sub)).eq (V _ (e.up i.sub))).2 (k x e)⟩
lemma SD.RU.vZ(h:s.RU I u v u' v' a)(A:a<0) (U:s.CK u v)(V:s.CK u' v')(p:s.Bd I):s.cf I v=s.cf I v'∧s.cf I u=s.cf I u':=⟨((U.right.c4 p).eq (V.right.c4 p)).2 (h.Cff.s6 A),((U.ll.c4 p).eq (V.ll.c4 p)).2 (h.cff.s6 A)⟩
structure SD.Sgn(s:SD)(I u v u' v':LB)(Y:Go):Prop where
 uk:s.Kp s.A Y
 mtc:∀x,In x Y->s.EM u v u' v' (s.cf I v) (s.cf I u) x
 TRN:∀x,In x Y->s.rd (s.Tr I u' v') x=s.cf I v*s.rd u' x-s.cf I u*s.rd v' x
 chc:∀x,In x Y->s.rd (s.Tr I u' v') x=s.rd (s.Tr I u v) x∨s.rd (s.Tr I u' v') x=-s.rd (s.Tr I u v) x
lemma qW{x}:In x (m1 S E)↔In x S∧¬In x E:=by simp only[In,m1,tD,eventually_and,UN]
lemma gY(h:In x X):ap (f3 X) x=ᶠ[U] 1:=h.m λ_ e=>if_pos e
lemma Oa(h:¬In x X):ap (f3 X) x=ᶠ[U] 0:=(UN.1 h).m λ_ e=>if_neg e
structure Chc(X V W:Go):Prop where
 ll:SF.S9 V X
 right:SF.S9 W X
 t5:∀ᶠ i in U,#(V i)+#(W i)=#(X i) o1:∀x,In x W↔In x X∧¬In x V
lemma SD.jB(U:s.Bd u)(p:s.Bd v)(B:SF.S9 X s.A) (h:∀x,In x X->s.rd u x=s.rd v x∨s.rd u x=-s.rd v x):∃V W,Chc X V W∧(∀x,In x V->s.rd u x=s.rd v x)∧(∀x,In x W->s.rd u x=-s.rd v x):=by
 let V i:=(X i).filter λx=>‖u i x-v i x‖<=‖u i x- -v i x‖
 have O (i):V i⊆X i:=Ff ..
 refine⟨V,(m1 X V),⟨Eventually.of_forall O,Eventually.of_forall λ_=>fS,Eventually.of_forall (λi=>(add_comm ..).t (fa (O i))),λ_=>qW⟩,?_,?_⟩
 ·intro x w
  let n:=w.up (Eventually.of_forall O)
  let k:=U _ (n.up B)
  have j:=p _ (n.up B)
  rcases h _ n with o|o
  ·exact o
  unfold SD.rd at o⊢
  rw[←j.o3] at o
  exact(k.eq j).2 (((k.eq j.neg).1 o).of_le (w.m λ_ e=>(Fm.1 e).2))
 intro x w
 have n:=(qW.1 w).1
 have k:=U _ (n.up B)
 have j:=p _ (n.up B)
 rcases h _ n with o|o
 ·unfold SD.rd at o⊢
  rw[←j.o3]
  refine(k.eq j.neg).2 (((k.eq j).1 o).of_le ?_)
  filter_upwards[w] with i H
  let⟨H,Z⟩:=mem_sdiff.1 H
  exact le_of_not_ge λe=>Z (Fm.2 ⟨H,e⟩)
 exact o
lemma SD.Sgn.imb(h:s.Sgn I u v u' v' Y) (A:s.CK u v)(P:s.CK u' v')(w:s.Bd I) (Z:s.Bt X)(o:s.UO X (s.Tr I u v)) (C:Chc (b5 X Y) V W) (k:∀x,In x V->s.rd (s.Tr I u' v') x=s.rd (s.Tr I u v) x) (n:∀x,In x W->s.rd (s.Tr I u' v') x=-s.rd (s.Tr I u v) x):s.w.I (m4 s.A (f3 V-f3 W)) 0:=by
 apply(sW s.w _).rl
 intro i
 obtain⟨B,O⟩:=(let a:=(Z.kI h.uk);let b:=C.ll;let c:=C.right;let d:=C.t5;let f:=i;show s.Bt V∧s.Bt W by
  obtain⟨K,o⟩:=a.s3
  have j:s.w.S0 (D0 s.A V-D0 s.A W):=by
   refine f.of_le ?_
   filter_upwards[flg (b.trans a.sub),flg (c.trans a.sub)] with i T t
   have A:m4 s.A (f3 V-f3 W) i=m4 s.A (f3 V) i-m4 s.A (f3 W) i:=Fx ..
   rw[A,T,t,Pi.sub_apply,O3,O3,←CM,Cr]
  have O:∀ᶠ i in U,s.n i<=4*K*#(V i)∧s.n i<=4*K*#(W i):=by
   filter_upwards[s.uw,s.f4.ne,d,o,j.lt (show(0:Real)<1/(2*((K:Real)+1)) by positivity)] with i A w B o T
   have d:(0:Real)<#(s.A i):=by exact_mod_cast fC.2 w
   rw[Pi.sub_apply,D0,D0,←sub_div,Re,abs_div,abs_of_pos d,div_lt_div_iff₀ d (by positivity),one_mul] at T
   have j:=abs_lt.1 (show|((#(V i):Real)-#(W i))*(2*(K+1:Real))|<#(s.A i) by
    rwa[abs_mul,abs_of_pos (by positivity:0<2*(K+1:Real))])
   have Z:#(V i)+#(W i)=#((b5 X Y) i):=B
   have C:#(V i)*(2*(K+1))<=#(s.A i)+#(W i)*(2*(K+1)):=by exact_mod_cast(show(V i).card*(2*(K+1:Real))<=#(s.A i)+#(W i)*(2*(K+1:Real)) by linarith[j.2])
   have hd:#(W i)*(2*(K+1))<=#(s.A i)+#(V i)*(2*(K+1)):=by exact_mod_cast(show(W i).card*(2*(K+1:Real))<=#(s.A i)+#(V i)*(2*(K+1:Real)) by linarith[j.1])
   rw[←B] at o
   constructor<;>nlinarith
  exact⟨⟨b.trans a.sub,4*K,O.m λ_ e=>e.1⟩,⟨c.trans a.sub,4*K,O.m λ_ e=>e.2⟩⟩)
 apply A.toM6.Nfl P.toM6 B O (λ_ e=>o _ (Ib.1 (e.up C.ll)).1) (λ_ e=>o _ (Ib.1 (e.up C.right)).1) (λ_ e=>A.TU w e)
 ·intro x i
  have j:=(Ib.1 (i.up C.ll)).2
  exact⟨h.mtc x j,(h.TRN x j).s.t (k _ i)⟩
 intro x i
 have j:=(Ib.1 (i.up C.right)).2
 exact⟨h.mtc x j,(h.TRN x j).s.t (n _ i)⟩
def Ri(X:Go)(u:LB):LB:=λi x=>if x∈X i then(u i x)⁻¹ else 0
lemma SD.UO.t7(h:s.UO X u):s.Bd (Ri X u):=by
 intro x _
 rcases US _ with e|e
 ·exact(h x e).2.Rz.c1 (e.m λ_ j=>(if_pos j).s)
 exact(Oz s.w (E:=Complex) 0).c1 (e.m λ_ j=>(if_neg j).s)
lemma SD.gY(s:SD)(j:In x X)(i:In x s.A):s.rd (f3 X) x=1:=((((Bd.f3 s X) _ i).eq ((Bd.o2 s) _ i)).2 ((S6 s.w).c1 ((SF.gY j).m λ_ e=>(sub_eq_zero.2 e).s))).t s.w.vo
lemma SD.Oa(s:SD)(i:¬In x X):s.rd (f3 X) x=0:=((S6 s.w).c1 (SF.Oa i).symm).ev
lemma SD.UO.avr(h:s.UO X u)(p:s.Bd v)(n:s.Kp s.A Y) (c:Chc (b5 X Y) V W) (P:∀x,In x V->s.rd v x=s.rd u x) (O:∀x,In x W->s.rd v x=-s.rd u x) (H:s.w.I (m4 s.A (f3 V-f3 W)) 0):s.w.I (s.c4 (Ri X u) v) 0:=by
 have B:=(SD.Bd.f3 s V).sub (SD.Bd.f3 s W)
 have j:=p.mul h.t7
 have o:∀x,In x Y->s.w.S0 (ap (f3 V-f3 W-v*Ri X u) x):=by
  intro x k
  have U:=k.up n.sub
  refine((B _ U).eq (j _ U)).1 ?_
  change s.rd (f3 V-f3 W) x=s.rd (v*Ri X u) x
  rw[p.Xj h.t7 U]
  refine(((SD.Bd.f3 s V) _ U).m1 ((SD.Bd.f3 s W) _ U)).t ?_
  change s.rd (f3 V) x-s.rd (f3 W) x=_
  by_cases z:In x X
  ·rw[(by
   refine Eq.trans (((h.t7 x U).eq (h x z).2.Rz).2 ?_) ((h x z).2.i3 (h x z).1)
   apply(S6 s.w).c1
   filter_upwards[z] with i H
   simp[ap,Ri,H]:s.rd (Ri X u) x=(s.rd u x)⁻¹)]
   by_cases t:In x V
   ·rw[s.gY t U,s.Oa (show ¬In x W from λe=>((c.o1 x).1 e).2 t),P _ t,mul_inv_cancel₀ (h.ne z),sub_zero]
   have i:=(c.o1 x).2 ⟨Ib.2 ⟨z,k⟩,t⟩
   rw[s.Oa t,s.gY i U,O x i,neg_mul,mul_inv_cancel₀ (h.ne z),zero_sub]
  rw[(by
   apply SC.S0.ev
   apply(S6 s.w).c1
   filter_upwards[UN.1 z] with i H
   simp[ap,Ri,H]:s.rd (Ri X u) x=0),s.Oa (show ¬In x V from λe=>z (Ib.1 (e.up c.ll)).1),s.Oa (show ¬In x W from λe=>z (Ib.1 (e.up c.right)).1),sub_zero,mul_zero]
 apply SD.kA H
 apply(n.m4 s.f4.ne (B.sub j) o).c1
 exact Eventually.of_forall λ_=>by simp[m4,SD.c4,Fx]
lemma SD.dtr(s:SD) u v φ I:s.c4 I (s.Tr φ u v)=s.c4 φ v*s.c4 I u-s.c4 φ u*s.c4 I v:=by
 ext1 i
 simp[SD.c4,SD.Tr,skw,m4,cV,Pi.sub_apply,Pi.mul_apply]
 rw[fX,fX,←Fx]
 exact ec rfl λ_ _=>by ring
lemma SD.CK.Scn(C:s.CK u v)(A:s.Bd φ)(P:s.YC φ u v):∃I,s.Bd I∧∀u' v' a,a<0->s.CK u' v'->s.L2 s.A (u*v-u'*v') a->s.RU φ u v u' v' a->s.I0 u' v' φ I:=by
 let⟨X,w,n⟩:=C.U4 A P
 refine⟨Ri X (s.Tr φ u v),n.t7,?_⟩
 intro u' v' a B T Z t
 let⟨Y,k⟩:∃Y,s.Sgn φ u v u' v' Y:=by
  obtain⟨j,k⟩:=t.vZ B C T A
  obtain⟨V,Z,S⟩:=Z.Bm B (C.ll.mul C.right) (T.ll.mul T.right)
  obtain⟨W,J,K⟩:=t.YW.Bm B (C.ll.mix C.right (C.right.c4 A) (C.ll.c4 A)) (T.ll.mix T.right (T.right.c4 A) (T.ll.c4 A))
  have n:=Z.I7 J
  have B (x)(i:In x (b5 V W)):s.EM u v u' v' (s.cf φ v) (s.cf φ u) x:=by
   have L:=i.up n.sub
   have o:=K _ (Ib.1 i).2
   rwa[C.QN A L,T.QN A L,←j,←k] at o
  have o (x)(i:In x (b5 V W)):s.rd (s.Tr φ u' v') x=s.cf φ v*s.rd u' x-s.cf φ u*s.rd v' x:=by
   rw[T.TU A (i.up n.sub),j,k]
  refine⟨b5 V W,n,B,o,?_⟩
  intro x i
  have L:=i.up n.sub
  have O:=S _ (Ib.1 i).1
  rw[C.ll.Xj C.right L,T.ll.Xj T.right L] at O
  rw[←sq_eq_sq_iff_eq_or_eq_neg,o x i,C.TU A L]
  exact(SKW (B x i) O).s
 let⟨V,W,o,i,j⟩:=SD.jB (T.Zu A) (C.Zu A) (w.kI k.uk).sub (λ_ e=>k.chc _ (Ib.1 e).2)
 have O:=n.avr (T.Zu A) k.uk o i j (k.imb C T A w n o i j)
 rwa[s.dtr] at O
section
open NY.Jm (cT pB)
variable{j k:Nat->α}
def SD.BI(s:SD) i:=⌊s.w.R (1/16) i⌋₊
def SD.LQ(s:SD)(S:Nat->Finset α):=∀m:Nat,∀ᶠ i in U,2^(s.BI i^4*m)<=#(S i)
lemma SD.bW(s:SD):fL s.BI U FT:=by
 apply tendsto_atTop.2
 intro m
 filter_upwards[s.w.VR (show(0:Real)<1/16 by simp) m] with i h
 exact NK h.le
lemma SD.BW(s:SD):∀ᶠ i in U,s.w.R (1/20) i<=s.BI i:=by
 filter_upwards[s.w.S5 0 (show(1:Real)/20<1/16 by norm_num) 2,s.w.VR (show(0:Real)<1/20 by simp) 1] with i h n
 change 2*s.w.R (1/20) i<s.w.R (1/16) i at h
 unfold SD.BI
 linarith[lF (s.w.R (1/16) i)]
abbrev SD.BNS(s:SD)(i:Nat):=by
 let n:=pow_le_pow_left₀ (Nn (α:=Real) (s.BI i)) (tR (s.w.rP (1/16) i).le) 16
 rw[Rpw,show((16:Nat):Real)*(1/16)=((1:Nat):Real) by norm_num,s.s5,pow_one] at n
 exact_mod_cast n
lemma Pri(o:12<=K):pB K<=2^(K^4):=by
 let i:0<K:=by omega
 let w:2*K^4+1<=K^6:=calc _<=3*K^4:=by have:=pow_pos i 4;omega
  _<=K^2*K^4:=Nl _ (by nlinarith)
  _=_:=by ring
 unfold pB cT
 apply(Np (Np (w.t (Np (Nf (n:=K)).le 6)) 2) (K^2)).t
 simp only[←pow_mul]
 apply NL (by simp)
 calc _=12*K^3:=by ring
  _<=K*K^3:=Nl _ o
  _=_:=by ring
lemma SD.LQ.T3(h:s.LQ S)(n:∀ᶠ i in U,#(S i)<=2^(s.BI i^4)*#(E i)):s.LQ E:=by
 intro m
 filter_upwards[h (m+1),n] with i H o
 rw[mul_add,mul_one,add_comm,pow_add] at H
 exact No (H.t o) (by simp)
abbrev SD.LQ.ne(h:s.LQ S):=(h 0).m λ_ e=>fC.1 ((pow_pos (by decide:0<(2:Nat)) _).te e)
lemma SD.LQ.g4[Nonempty α](h:s.LQ S):∃j,In j S:=uh h.ne
lemma SD.LQ.p0[Nonempty α](h:s.LQ S):∃j k,In j S∧In k S∧∀ᶠ i in U,j i≠k i:=by
 let o:∀ᶠ i in U,∃q:α×α,q.1∈S i∧q.2∈S i∧q.1≠q.2:=by
  filter_upwards[h 1,s.bW.e (FE 0)] with i T O
  obtain⟨j,w,k,A,B⟩:=oc.1 ((one_lt_pow₀ (by decide:1<(2:Nat)) (by positivity)).te T)
  exact⟨(j,k),w,A,B⟩
 let⟨q,n⟩:=uh o
 exact⟨λi=>(q i).1,λi=>(q i).2,n.m λ_ e=>e.1,n.m λ_ e=>e.2.1,n.m λ_ e=>e.2.2⟩
lemma SD.LQ.pack[Nonempty α]{R:Nat->α->P1->Complex} (H:s.LQ S)(P:s.Bd I) (c:∀j,In j S->∀ᶠ i in U,Kd (s.A i) (R i (j i))) (l:∀j,In j S->∀k,In k S->s.L2 (Gq s.A) (ap R j-ap R k) a):∃E,SF.S9 E S∧s.LQ E∧∀j,In j E->∀k,In k E->s.L2 s.A (s.R4 I (ap R j)-s.R4 I (ap R k)) (a-1/100):=by
 let o:∀ᶠ i in U,∀j∈S i,∀k∈S i,en (square (s.A i)) (R i j-R i k)<=s.w.R (a+1/100) i^2:=Qi λj B=>Qi λk n=>(l _ B _ n).le (by linarith)
 have Z:∀ᶠ i in U,∀j∈S i,Kd (s.A i) (R i j):=Qi c
 have p:∀ᶠ i in U,∃E⊆S i,#(S i)<=pB (s.BI i)*#E∧∀j∈E,∀k∈E,en (s.A i) (t7 (s.A i) (I i) (R i j)-t7 (s.A i) (I i) (R i k))<=(5/(s.BI i:Real))*s.w.R (a+1/100) i^2:=by
  filter_upwards[s.ok,s.sub,s.s3,s.f4.ne,(by
   filter_upwards[P.le (show(0:Real)<1/100 by norm_num),s.BW,s.w.S5 0 (show(1:Real)/100+1/100<1/20 by norm_num) (6*s.C)] with i h n u
   rw[sq,←RB]
   exact⟨h,u.le.trans n⟩:∀ᶠ i in U,(∀x∈s.A i,‖I i x‖<=s.w.R (1/100) i)/\6*(s.C:Real)*s.w.R (1/100) i^2<=s.BI i),s.bW.e (FE 0),Z,o] with i h u H q r n c o
  exact Jm.PCK h u H q (s.w.rP ..).le r.1 n r.2 (s.w.rP ..) c o
 let⟨E,O⟩:=uh p
 refine⟨E,O.m λ_ e=>e.1,(by
  apply H.T3
  filter_upwards[(O.m λ_ e=>e.2.1),s.bW.e (Fg 12)] with i h o
  exact h.t (Nl _ (Pri o))),?_⟩
 intro j B k n
 apply SD.L2.of_le
 filter_upwards[B,n,O,(by
  filter_upwards[s.BW,s.w.S5 0 (show a+1/100+(a+1/100)< (a-1/100+(a-1/100))+1/20 by linarith) 5] with i h n
  apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num:(0:Real)<=5) (s.w.rP _ _) h) (sq_nonneg _))
  rw[div_mul_eq_mul_div,div_le_iff₀ (s.w.rP _ _),sq,sq,←RB,←RB,←RB]
  exact n.le:∀ᶠ i in U,(5/(s.BI i:Real))*s.w.R (a+1/100) i^2<=s.w.R (a-1/100) i^2)] with i B n p o
 exact(p.2.2 _ B _ n).t o
lemma SD.LQ.Scl[Nonempty α](H:s.LQ S) (h:∀j,In j S->∀k,In k S->s.w.O (ap F j-ap F k) a):∃E,SF.S9 E S∧s.LQ E∧∀j,In j E->∀k,In k E->s.w.O (ap F j-ap F k) (a-1/100):=by
 let R (i:Nat)(j:α)(_:P1):=F i j
 let⟨E,A,B,Z⟩:=H.pack (R:=R) (SD.Bd.o2 s) (λ_ _=>Eventually.of_forall λ_ _ _ _ _ _=>rfl) (λj n k o=>SD.L2.c2 (h _ n _ o) s.Xy)
 refine⟨E,A,B,?_⟩
 intro j n k o
 apply((Z _ n _ o).avg s.f4.ne).c1
 filter_upwards[s.f4.ne] with i p
 simp[m4,SD.R4,ap,t7,R,eC p]
abbrev Dst(M N:Nat->α->Complex->Complex) i j(q:P1):=(M i j q.1-M i j q.2)*(N i j q.1-N i j q.2)
abbrev jL(s:SD)(I:LB)(M:Nat->α->Complex->Complex) i j:=𝔼 x∈s.A i,M i j x*I i x
structure SD.TM(s:SD)(S:Nat->Finset α)(M N:Nat->α->Complex->Complex)(a:Real):Prop where
 loa:s.LQ S
 clean:∀j,In j S->s.CK (ap M j) (ap N j)
 c5:∀j,In j S->∀k,In k S->s.L2 s.A (ap M j-ap M k) a∧s.L2 s.A (ap N j-ap N k) a
lemma SD.TM.sub(h:s.TM S M N a)(i:SF.S9 E S)(o:s.LQ E):s.TM E M N a:=⟨o,λj n=>h.clean j (n.up i),λ_j n _k w=>h.c5 _ (n.up i) _ (w.up i)⟩
lemma SD.TM.R4[Nonempty α](h:s.TM S M N a)(p:s.Bd I):∃E,SF.S9 E S∧s.LQ E∧∀j,In j E->∀k,In k E->s.L2 s.A (s.R4 I (m6 (ap M j) (ap N j))-s.R4 I (m6 (ap M k) (ap N k))) (a-1/100):=by
 refine h.loa.pack (R:=Dst M N) p (λj i=>(h.clean j i).col) ?_
 intro j i k n
 let⟨u,v⟩:=h.c5 j i k n
 exact u.m6 v (h.clean _ n).ll (h.clean _ i).right
def SD.A4(s:SD)(S:Nat->Finset α) M N a:=∀j,In j S->∀k,In k S->s.L2 s.A (ap M j*ap N j-ap M k*ap N k) a
lemma SD.A4.sub(h:s.A4 S M N a)(i:SF.S9 E S):s.A4 E M N a:=λ_ n _ o=>h _ (n.up i) _ (o.up i)
lemma SD.TM.diag[Nonempty α](h:s.TM S M N a):∃E,SF.S9 E S∧s.TM E M N a∧s.A4 E M N (a-1/100):=by
 let⟨E,n,A,B⟩:=h.R4 (SD.Bd.o2 s)
 have i:=h.sub n A
 exact⟨E,n,i,λj o k w=>(B _ o _ w).diag (i.clean _ o) (i.clean _ w)⟩
lemma SD.TM.YG[Nonempty α](h:s.TM S M N a) (d:s.A4 S M N (a-1/100))(p:s.Bd I):∃E,SF.S9 E S∧s.TM E M N a∧∀j,In j E->∀k,In k E->s.RU I (ap M j) (ap N j) (ap M k) (ap N k) (a-1/100):=by
 let⟨V,O,v,w⟩:=h.R4 p
 let⟨W,Z,P,A⟩:=v.Scl (F:=jL s I N) (a:=a) (λ_ i _ n=>(h.c5 _ (i.up O) _ (n.up O)).2.c4 p)
 let t:=Z.trans O
 let⟨E,o,e,B⟩:=P.Scl (F:=jL s I M) (a:=a) (λ_ i _ n=>(h.c5 _ (i.up t) _ (n.up t)).1.c4 p)
 let H:=o.trans t
 refine⟨E,H,h.sub H e,?_⟩
 intro j i k n
 exact⟨(let b:=(w _ (i.up (o.trans Z)) _ (n.up (o.trans Z)));let c:=d _ (i.up H) _ (n.up H);by
  have n:=c.bm (SD.Bd.c2 p.avg)
  have j:=(n.add (SD.L2.c2 (c.c4 p) s.f4.ne)).sub b
  rw[s.rwq,s.rwq] at j
  convert j using 1
  unfold cV
  ext1 i;ext1 x
  simp[Pi.mul_apply,Pi.add_apply]
  ring),A _ (i.up o) _ (n.up o),B _ i _ n⟩
structure SD.Lck(s:SD)(S:Nat->Finset α)(M N:Nat->α->Complex->Complex)(φ I:LB):Prop where
 bd1:s.Bd φ
 bd2:s.Bd I
 ok:∀j,In j S->s.I0 (ap M j) (ap N j) φ I
lemma SD.TM.iq[Nonempty α](h:s.TM S M N a)(o:s.Lck S M N φ I):∃E,SF.S9 E S∧s.TM E M N (a-1/100):=by
 let⟨V,v,p,d⟩:=h.diag
 let⟨W,Z,H,f⟩:=p.YG d o.bd1
 let⟨E,B,w,g⟩:=H.YG (d.sub Z) o.bd2
 let t:=B.trans (Z.trans v)
 refine⟨E,t,w.loa,w.clean,?_⟩
 intro j A k O
 let i:=w.clean j A
 let n:=w.clean k O
 let h:=(o.ok j (A.up t))
 have H:=(f j (A.up B) k (O.up B)).mix n.ll n.right
 have Z:=(g j A k O).mix n.ll n.right
 have n:=(H.bm (SD.Bd.c2 (i.ll.c4 o.bd2))).sub (Z.bm (SD.Bd.c2 (i.ll.c4 o.bd1)))
 have o:=(Z.bm (SD.Bd.c2 (i.right.c4 o.bd1))).sub (H.bm (SD.Bd.c2 (i.right.c4 o.bd2)))
 constructor
 ·refine SD.L2.c9 ?_ h
  convert n using 1
  ext1 i;ext1 x
  simp[mix,cV,Pi.add_apply,Pi.sub_apply]
  ring
 refine SD.L2.c9 ?_ h
 convert o using 1
 ext1 i;ext1 x
 simp[mix,cV,Pi.add_apply,Pi.sub_apply]
 ring
lemma SD.TM.I2[Nonempty α](h:s.TM S M N 0)(m:Nat):∃E,SF.S9 E S∧s.TM E M N (-(m:Real)/100):=by
 let⟨V,o,v,f,y,B⟩:∃E,SF.S9 E S∧s.TM E M N 0∧∃f y,s.Lck E M N f y:=by
  let⟨V,P,v,B⟩:=h.diag
  let⟨j,Z⟩:=v.loa.g4
  let O:(0:Real)-1/100<0:=by norm_num
  let⟨f,F,W,w,H,c⟩:=(v.clean j Z).FRS v.loa.ne O v.clean (B j Z)
  let q:=v.sub w (by
   apply v.loa.T3
   filter_upwards[v.loa.ne,H (-(1/20)) (by norm_num),s.BW] with i Q o B
   have p:(0:Real)<#(V i):=by exact_mod_cast fC.2 Q
   rw[Rk,D0,Rn (by positivity),inv_le_iff_one_le_mul₀ (s.w.rP _ _),mul_comm _ (s.w.R _ _),←mul_div_assoc,le_div_iff₀ p,one_mul] at o
   have u:#(V i)<=s.BI i*#(W i):=by
    exact_mod_cast o.t (mul_le_mul_of_nonneg_right B (Nn _))
   exact u.t (Nl _ ((gw (by decide:0<4)).t (Nf (n:=_)).le)):s.LQ W)
  let⟨E,A,n,U⟩:=q.YG (B.sub w) F
  let⟨k,o⟩:=n.loa.g4
  let⟨y,p,L⟩:=(n.clean k o).Scn F (c _ (o.up A))
  exact⟨E,A.trans (w.trans P),n,f,y,F,p,λl i=>L _ _ _ O (n.clean l i) ((B.sub (A.trans w)) _ o _ i) (U _ o _ i)⟩
 suffices A:∃E,SF.S9 E V∧s.TM E M N (-(m:Real)/100) by
  let⟨E,i,n⟩:=A
  exact⟨E,i.trans o,n⟩
 induction m with
 |zero=>exact⟨V,S9.refl _,by simpa using v⟩
 |succ m ih=>
  let⟨W,w,H⟩:=ih
  let⟨E,i,n⟩:=H.iq (⟨B.bd1,B.bd2,λ_ e=>B.ok _ (e.up w)⟩)
  rw[NU,show-((m:Real)+1)/100=-m/100-1/100 by ring]
  exact⟨E,i.trans w,n⟩
def Oh(f:cH Complex) r x y:=r<=‖du f x y‖∧r<=‖dv f x y‖
def VK f r A:=(square A).filter λj=>Oh f r j.1 j.2
lemma jQ f r A:#(VK f r A)=∑x∈A,#(A.filter (Oh f r x)):=by simp only[VK,square,fF,fP]
lemma SD.VY.VK(h:s.VY f)(o:s.Kp s.A V):∃J,s.My J∧SF.S9 J (λi=>(s.P i).offDiag)∧SF.S9 J (Gq V)∧∀ᶠ i in U,∀j∈J i,Oh (f i) (s.w.R (-1) i) j.1 j.2:=by
 let r:=s.w.R (-1)
 let J i:=SF.VK (f i) (r i) (V i)
 let n:SF.S9 J (Gq V):=Eventually.of_forall λ_=>Ff ..
 refine⟨J,?_,?_,n,Eventually.of_forall λ_ _ e=>(Fm.1 e).2⟩
 ·let t i x:=(V i).filter (Oh (f i) (r i) x)
  let⟨x,S⟩:=uh (R:=λi x=>x∈V i∧∀y∈V i,#(t i x)<=#(t i y)) (o.rg.ne.m λi e=>ei (V i) (λx=>#(t i x)) e)
  let⟨X,K,k,L,l⟩:=h.esc (ap (UF f) x) (ap (QS f) x) o.rg
   (λ_ e=>by
    obtain⟨y,e⟩:=(e.kI o).g4
    exact⟨y,Ib.1 e⟩)
  let A:SF.S9 X _:=by
   let A:∀ᶠ i in U,∀y∈X i,Oh (f i) (r i) (x i) y:=by
    apply Qi
    intro y Z
    filter_upwards[L y Z (-1) (by simp),l y Z (-1) (by simp)] with i a n
    rw[Oh,du,dv,norm_sub_rev,norm_sub_rev (s4 (f i) (x i))]
    exact⟨a,n⟩
   filter_upwards[K,A] with i a n
   exact λ_ e=>Fm.2 ⟨a e,n _ e⟩
  let⟨T,b⟩:=o.rg.XK k
  refine⟨T,?_⟩
  filter_upwards[b,S,A] with i a n C
  apply a.t
  apply Nm
  rw[FC,show J i=SF.VK (f i) (r i) (V i) from rfl,jQ]
  exact(by simpa only[FN,smul_eq_mul] using Fs (s:=V i) (λy Z=>(Fc C).t (n.2 y Z)))
 filter_upwards[o.rg.points] with i a
 intro j c
 let⟨c,C⟩:=Fm.1 c
 let⟨B,O⟩:=Fp.1 c
 refine Fo.2 ⟨a B,a O,λh=>?_⟩
 let n:=C.1
 rw[du,h,sub_self,norm_zero] at n
 exact(s.w.rP ..).ng n
section
open NY.Ph (B2 Ax)
open NY.RK (Gs N7 GR)
lemma p5{f g}{B R}{A V}{n L} (h:Gs (Rc f B) (Rc g R) A n L)(w:A⊆V):Gs f g V n L:=by
 let⟨X,H,m,c,d,C,O⟩:=h
 let a:=R.u.a*c/B.u.a
 have p:=R.u.ne
 refine⟨X,H.t w,m,a,R.u.o+R.u.a*d-a*B.u.o,div_ne_zero (mul_ne_zero p C) B.u.ne,?_⟩
 intro x i
 let Z:(f0 g x-R.u.o)/R.u.a=c*((f0 f x-B.u.o)/B.u.a)+d:=O _ i
 rw[sub_eq_iff_eq_add.1 ((div_eq_iff p).1 Z)]
 unfold a
 ring
def o5(B:B2 Complex)(p q:Complex):B2 Complex:=⟨⟨B.u.o+p,B.u.a,B.u.ne⟩,⟨B.v.o+q,B.v.a,B.v.ne⟩⟩
lemma oX{x y a b p q:Complex}{d r t:Real}(B:b≠0)(i:0<=d) (n:r<=2*‖b‖)(o:2*t<=d*r)(e:‖x-p-(y-q)‖<=t):‖(x-(a+(p-q)))/b-(y-a)/b‖<=d:=by
 rw[show x-(a+(p-q))=x-p-(a-q) by abel,show y-a=y-q-(a-q) by abel]
 rw[←sub_div,sub_sub_sub_cancel_right,norm_div,div_le_iff₀ (norm_pos_iff.2 B)]
 linarith[mul_le_mul_of_nonneg_left n i]
lemma KI{f g:cH Complex}{B}{p q x y:Complex}
{A}{r d t:Real}(i:0<=d) (o:r<=2*‖B.u.a‖)(s:r<=2*‖B.v.a‖)(n:2*t<=d*r) (e:∀z∈A,‖f0 g z-p-(f0 f z-x)‖<=t∧‖s4 g z-q-(s4 f z-y)‖<=t):N7 (Rc f B) (Rc g (o5 B (p-x) (q-y))) A d:=λ_ h=>⟨oX B.u.ne i o n (e _ h).1,oX B.v.ne i s n (e _ h).2⟩
end
end
end
end
end NY.SF
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.ZG
open NY.Sw NY.Sw.oo NY.SH NY.SK NY.Lb
open NY.DG (Gn eX)
open NY.Ph (cH)
section
variable{P X V:Finset Complex}{n C B T K L H M N Z W a b r m J:Nat}{D:Finset Real}
lemma exc(h:V⊆P) m:eX V m⊆eX P m:=by
 intro i H
 let⟨H,f,o,C,e⟩:=Fm.1 H
 refine Fm.2 ⟨fp h h H,f,o,C.te (Fc ?_),e⟩
 intro x c
 let⟨c,y,z⟩:=Fm.1 c
 exact Fm.2 ⟨h c,h y,z⟩
def TO C a b T N:=6*a*T^13+128*oo.star C*T^3+gS (b+2)+Ty N
lemma r0(d:0<C):∃a b:Nat,∀ᶠ N in FT,∀P D,SP P D N C->Gn P->∀V⊆P,∀T,N<=T*#V->SJ V #V (TO C a b T N):=by
 obtain⟨a,A⟩:=wu d
 obtain⟨b,_,g⟩:=Yg d (show 0<1 by decide)
 refine⟨a,b,?_⟩
 filter_upwards[A,g] with N A g
 intro P D t S V s T e r f q
 let n:=#V
 let m:=n/r+1
 let J:=(b+2)*r^6*gS N
 have i:=(Nm 30 (NS (by decide:13≠0) r)).t q
 obtain⟨h,c⟩:=i9 f (by omega:r<=n)
 have p:30<=m:=No (by rw[mul_comm];exact i.t h) f
 have k:2<=J:=by
  refine le_trans (b:=b+2) (by omega) ?_
  exact(Nr _ (pow_pos f 6)).t (Nr _ (gP N))
 have K:=Ob.S4 t s e
 have x:=(Fc (exc s m)).t (A P D t S m _ p (by rw[mul_assoc];exact e.t (Nm _ h))).1
 have o:=LST K.pA (show Gn V from λ_ u=>S _ (u.t s)) (by omega:3<=m)
 refine⟨m,J,h,c,o,?_,?_⟩
 ·have H:gS J<=gS (b+2)+6*gS r+gS (gS N):=(Lu _ _).t (Nd ((Lu _ _).t (NA (Lw r (by decide:0<6)) _)) _)
  unfold TO Ty
  omega
 have j:=g P P D t t r J f k (by unfold J;norm_num;gcongr;omega)
 rw[pow_one] at j
 have u:r*LP V V J<=128*oo.star C*T^3*n^3:=by
  rw[mul_assoc,←mul_pow]
  exact(Nm _ (by
   unfold LP
   apply le_trans _ (sL (Dm s) λ_ _ _=>Nz _)
   apply Fs
   intro i _
   apply Fc
   intro f L
   obtain⟨L,c⟩:=Fm.1 L
   exact Fm.2 ⟨iI (ff _ (Dm s)) L,c.t (Fc (inter_subset_inter (iI s) s))⟩)).t
   (j.t (Nm _ (Np e _)))
 have l:r*(6*#(eX V m)*n)<=6*a*T^13*n^3:=calc
  _<=r*(6*(a*(T*r)^12*(T*n))*n):=by gcongr;exact x.t (Nm _ e)
  _=6*a*T^13*r^13*n^2:=by ring
  _<=6*a*T^13*n*n^2:=by
   have:r^13<=n:=by omega
   gcongr
  _=_:=by ring
 refine(Nm _ (xu K m J)).t ?_
 rw[mul_add]
 apply(Na l u).t
 rw[←add_mul]
 exact Nl _ (by unfold TO;omega)
def Am C K H:=4*H*K*(80*oo.star C*H+1)^5
def qt C K T r:=Am C K (T^3*(54*r))*2
lemma Zw(j:0<C):∃K:Nat,∀ᶠ n in FT,∀P D,SP P D n C-> ∀V⊆P,∀T,n<=T*#V->n<=#V^2-> ∀r,Sign.KS V #V r (qt C K T r):=by
 let⟨K,h⟩:∃K:Nat,∀ᶠ n in FT,∀P D,SP P D n C->∀H:Nat,∀A⊆oo.TR P,n^3<=H*#A->n^3<=Am C K H*gS n*#(A.image S2):=by
  obtain⟨K,_,e⟩:=th j (by decide:0<1)
  refine⟨K,?_⟩
  filter_upwards[e] with n f
  intro P D t H A d h
  let r:=80*oo.star C*H+1
  let k:=K*r^(4*1+1)*gS n
  have x:=f _ _ t r (by unfold r;omega)
  rw[pow_one] at x
  have z:2*H*#(cW P k)<=n^3:=by
   have j:0<40*oo.star C:=by unfold oo.star;positivity
   apply le_of_mul_le_mul_left _ j
   exact le_trans (le_of_eq (by ring:40*oo.star C*(2*H*(cW P k).card)=80*oo.star C*H*(cW P k).card)) ((Nl _ (NC _)).t x)
  have c:=h.t (Nm H (Yp d k))
  change n^3<=4*H*K*r^(4*1+1)*gS n*#(A.image S2)
  rw[show 4*H*K*r^(4*1+1)*gS n*#(A.image S2)=4*H*k*#(A.image S2) by
   unfold k;ring]
  linarith only[c,z]
 refine⟨K,?_⟩
 filter_upwards[h] with n c
 intro P D t V S T d f r Z g z
 let H:=T^3*(54*r)
 let e:n^3<=H*#Z:=by
  refine(Np d 3).t ?_
  rw[mul_pow];unfold H;rw[mul_assoc]
  exact Nm _ z
 let A:=c P D t H Z (g.t (fp (Dm S) S)) e
 refine(Np ((Fc S).t t.basic.s3.le) 3).t (A.t ?_)
 rw[qt,mul_assoc _ 2]
 exact Nl _ (Nm _ ((Sign.LN f).t (Lb.Lw _ (by decide:0<2))))
section
open NY.Sign
variable{d s:Nat}
def HP C B H L:=1000000+C+B+Sign.l6 C H L
lemma b1(F:SP P D n C)(E:0<C)(o:SJ P n B) (z:KS P n (Sign.cT C H) L)(G:30<=n) (e:gK n s K (HP C B H L) H d):∃r:Nat,BD s r∧¬HG P n C H K d r:=by
 by_contra! h
 have O:=Sign.pack e.w1 e.sep e.bound.1 (λ_ u=>u.X⊆P∧n<=H*#u.X∧u.g0 n K∧27*Sign.cT C H*#(n1 P u)<=n^3) h
 obtain⟨I,p,T,t,S⟩:=O
 have J (i)(T:i∈I):BG P (p i) n C H K∧Eh (p i) K∧Jd (p i) n:=by
  obtain⟨r,j,⟨x,q,k,b⟩,a,A,f,v⟩:=S i T
  have S:=e.P4 j v A f
  exact⟨⟨⟨x,q,k,S.1⟩,b⟩,S.2⟩
 have l:=e.bC
 unfold HP at l
 have k:=e.w1.uw.t e.rg
 have c:=e.bound.2
 have w:0<K:=by omega
 have g:=gB w 4
 have j:P8 n C B K:=⟨⟨by omega,by omega,by omega,k,(Nm _ (Np (Nm _ g) _)).t c⟩,c⟩
 have y:=Sign.r9 t (λi T=>(J i T).1.A1) (λi T=>(J i T).2.1) (λi T=>(J i T).2.2) G
 have x:=Sign.t4 F E (Sign.Qf F o) j (λi T=>(J i T).1) y z
 rcases min_le_iff.1 x with x|x
 ·exact T.ng (x.t (Nl _ (ND _ _)))
 have A:K^4<=K^2:=x.t ((NM (by omega:Sign.l6 C H L<=K) k).t (sq _).s.le)
 exact(Nh (by omega:1<K) (by decide:2<4)).ng A
end
section
open NY.Sign (step BD)
open NY.Ph (SG)
open NY.Flw (En OW)
variable{d p:Nat}
def f6 C d:=Ph.Xn C (d+1)
def rt C d:=Sign.cT C (f6 C d)
def OV C B d L:=HP C B (f6 C d) L
structure PQ(n C B d Z L K:Nat):Prop where
 rg:30<=n
 w1:Sign.gK n (step n) (K^2) (OV C B d L) (f6 C d) (d+1)
 shp:2*(1+(1+d*2)*2*13)<step n
 pB:Ph.pB C K<=2^step n
 wL:1000000+B+C+Ph.uo C (d+1)<=Z
 L6:Ty n<=Z
 h0:Z<=K
 span:gS n<=K
 WN:SH.Wn n K Z (oO n)
 Eh:En (step n) (bR Z) Z (oO n)
 bound:SH.t9 (bR Z) (step n)<=2^step n
 D6:0<d5 (step n)
 o4:∃k b,OW (d5 (step n)) (bR Z) k 1000000 b
lemma fnt(I:SP P D n C)(Q:0<C)(g:SJ P n B) (A:Sign.KS P n (rt C d) L)(h:PQ n C B d Z L K):∃p,BD (step n) p∧∀{E F:Type}[Field E][Field F][Fintype F](S:SG E F)(f:cH E),ringChar F=p->rW S f P p d->¬F1 f P:=by
 let⟨p,c,x⟩:=b1 I Q g A h.rg h.w1
 let T:=h.w1.w1
 let O:=wA T c
 let hu:=h.wL
 let w:=h.h0
 let z:Gr P D n C B Z (oO n):=⟨I,Ph.Yy I g,Sign.Qf I g,by omega,by omega,by omega,h.L6,(Gi T).1,w.t h.WN.oO⟩
 let t:=Ph.zG T c (d:=d+1) (by have:=h.w1.Gf;omega) h.pB (by omega:1000000+B+C<=K) h.span
 refine⟨p,c,?_⟩
 intro E F _ _ _ S f j v J
 let q:=SH.bd T c h.shp j v h.WN.oO
 let l:Ph.Dat S f P D n C B p (d+1) K:=⟨I,t,z.add,z.I3,J.ok⟩
 let s:=q.S5
 let u:0<2^step n*2^step n:=by simp
 let e:ringChar F≠2:=by omega
 let G:∃Y⊆P,n<=Ph.uo C (d+1)*#Y∧∀R,¬Ph.VY S f Y n K p (d+1) R:=by
  by_contra! o
  exact x (l.t7 (by omega) e o)
 let⟨Y,y,i,o⟩:=G
 rcases z.Ia (S:=S) J y q (i.t (Nl _ (by omega))) h.WN with
  ⟨R,U⟩|he'
 ·exact o R U
 obtain⟨k,b,g⟩:=h.o4
 exact Flw.Ub z h.Eh h.bound (by omega) g h.D6 S (z.for J (twV S e) (he'.mono y le_rfl) (h.bound.t (Rb n)) h.D6)
end
end
section
open NY.Sign (step Hw pT Ld)
variable{n N a b c d B C T Z L:Nat->Nat}{P V:Nat->Finset Complex}{D:Nat->Finset Real} {j H K k:Nat}
def SL(n a:Nat->Nat):=∀j:Nat,∀ᶠ i in FT,j*gS (a i)<=Ty (n i)
lemma sw(h:fL n FT FT) k:SL n (λ_=>k):=λ_j=>(Tt.cp h).e (Fg _)
lemma wy(h:fL n FT FT):SL n (λi=>Ty (n i)):=λj=>(Tt.cp h).e (zg j)
lemma lgs a b:gS (a+b)<=gS a+gS b:=by
 apply ts
 by_cases e:a+b=0
 ·rw[e,nh]
  exact(gP a).te (NR ..)
 apply lP e
 rw[pow_add]
 let h:=log_lt_self a
 exact lt_of_lt_of_le (by nlinarith:a+b<(a+1)*(b+1)) (NM h (log_lt_self b))
lemma SL.b5(h:SL n a)(g:SL n b)(e:∀i,gS (c i)<=gS (a i)+gS (b i)):SL n c:=by
 intro j
 filter_upwards[h (2*j),g (2*j)] with i hi J
 apply(Nm _ (e i)).t
 grind
lemma SL.add(h:SL n a)(g:SL n b):SL n (λi=>a i+b i):=h.b5 g (λ_=>lgs ..)
lemma SL.mul(h:SL n a)(g:SL n b):SL n (λi=>a i*b i):=h.b5 g (λ_=>Lu ..)
lemma SL.pow(h:SL n a) k:SL n (λi=>a i^k):=by
 intro j
 filter_upwards[h (j*(k+1))] with i H
 rw[mul_assoc] at H
 apply(Nm _ (Bw (a i) k)).t
 apply le_trans _ H
 apply Nm
 rw[add_mul,one_mul,mul_comm k]
 exact NA (gP _) _
lemma SL.ply{g}(h:SL n a)(G:RD.P2 g) (t:∀ᶠ i in FT,2<=a i):SL n (λi=>g (a i)):=by
 let⟨k,e⟩:=G
 exact(let c:=t.m λ_ hi=>e _ hi;by
  intro j
  filter_upwards[(h.pow k) j,c] with i hi f
  exact(Nm j (Sign.LN f)).t hi)
lemma SL.d5(h:SL n a)(t:fL n FT FT) j:∀ᶠ i in FT,j*gS (a i)<=d5 (step (n i)):=by
 filter_upwards[h (5120*j),t.e Hw] with i H f
 let g:=(tny f).2
 rw[mul_assoc] at H
 unfold SH.d5
 exact(NV (by decide:0<512)).2 (by rw[mul_comm];omega)
lemma SL.lt(h:SL n a)(f:fL n FT FT):∀ᶠ i in FT,a i<step (n i):=by
 filter_upwards[h.d5 f 1,(pT.cp f).e (FE 0)] with i hi l
 let hu:=DW (step (n i))
 let m:=gP (a i)
 exact(log_lt_self _).te ((NL (by simp) (nf (show gS (a i)<gS _ by omega))).t (Nw _ l.ne'))
lemma SL.f6(h:SL n C)(g:SL n d)(t:fL n FT FT):SL n (λi=>f6 (C i) (d i)):=have K:=sw t;(K 2).mul ((K 2).mul (((K 24).mul h).mul ((g.add (K 1)).add (K 1))))
lemma SL.rt(h:SL n C)(g:SL n d)(t:fL n FT FT):SL n (λi=>rt (C i) (d i)):=let b:=h.f6 g t;((sw t 4).mul (b.pow 3)).mul ((((sw t 16).mul h).mul (b.pow 3)).pow 3)
lemma SL.qt(h:SL n T)(g:SL n a)(f:fL n FT FT)(C K:Nat):SL n (λi=>qt C K (T i) (a i)):=have t:=sw f;have e:=(h.pow 3).mul ((t 54).mul g);((((t 4).mul e).mul (t K)).mul ((((t _).mul e).add (t 1)).pow 5)).mul (t 2)
lemma SL.OV(h:SL n C)(g:SL n d)(l:SL n B)(m:SL n L) (f:fL n FT FT):SL n (λi=>OV (C i) (B i) (d i) (L i)):=by
 have t:=sw f
 have e:=(((t 2).mul (h.rt g f)).pow 4).mul (t (27^3))
 exact(((t 1000000).add h).add l).add (((t 490).mul m).mul e)
lemma SL.change(h:SL N a)(m:∀ᶠ i in FT,N i<=n i^2):SL n a:=by
 intro j
 filter_upwards[h (3*j),m] with i H f
 have l:=(Sign.LN ((Sign.LN f).t (Lb.Lw _ (by decide:0<2)))).t (Lu ..)
 rw[show gS 2=2 from rfl] at l
 let hp:=gP (gS (n i))
 rw[mul_assoc] at H
 unfold Ty at*
 omega
lemma bdg(b:Nat):∀ᶠ s:Nat in FT,Sign.bd s (s^b)<=2^s:=by
 apply Sign.Py
 let K:=RD.P2.pow b RD.P2.id
 let G:=RD.P2.pow (5*55^4) K
 have h:=(RD.P2.c2 2).mul G
 have e:=(RD.P2.c2 2).mul (RD.P2.pow 3 h)
 have g:=RD.P2.pow 2 (((RD.P2.c2 2).mul (RD.P2.pow 4 K)).mul (RD.P2.pow 3 ((RD.P2.c2 16).mul G)))
 exact((h.add e).add (((RD.P2.c2 32).mul K).mul (RD.P2.pow 3 RD.P2.id))).add g
lemma PRC b:∀ᶠ s in FT,Ph.pB s (s^b)<=2^s:=by
 apply Sign.Py
 let K:=RD.P2.pow b RD.P2.id
 let t:=RD.P2.c2 2
 let F:=RD.P2.c2 4
 let L:=t.mul (RD.P2.pow 2 (t.mul K))
 let h:=(RD.P2.c2 30).mul (RD.P2.pow 13 (RD.P2.pow 6 L))
 let e:=t.mul (RD.P2.pow 3 (t.mul (RD.P2.pow 7 K)))
 let f:=(t.mul (((RD.P2.c2 27).mul RD.P2.id).mul (RD.P2.pow 26 L))).mul K
 let g:=F.mul (RD.P2.pow 2 K)
 let i:=(t.mul K).mul (RD.P2.pow 6 K)
 exact((((((L.add h).add e).add f).add g).add i).add ((F.mul ((RD.P2.pow 18 (RD.P2.pow 7 K)).add (RD.P2.c2 1))).mul (RD.P2.pow 2 K))).add (RD.P2.c2 1)
lemma pB(h:SL n C)(t:fL n FT FT) k:∀ᶠ i in FT,Ph.pB (C i) (step (n i)^k)<=2^step (n i):=by
 filter_upwards[h.lt t,(pT.cp t).e (PRC k)] with i hi f
 refine le_trans ?_ f
 simp only[Ph.pB,Ph.TO,Fa]
 gcongr
section
open NY.Flw (En OW Gx e9 e5)
lemma WN(h:SL n Z)(g:fL n FT FT) (v:∀ᶠ i in FT,Ty (n i)<=Z i):∃k:Nat,9<=k∧∀ᶠ i in FT,SH.Wn (n i) (step (n i)^k) (Z i) (oO (n i)):=by
 let⟨e,s⟩:=Eu
 let k:=10*e+9
 refine⟨k,by unfold k;omega,?_⟩
 filter_upwards[g.e Hw,(h.pow 442261).lt g,g.e yH,v,(Tt.cp g).e (Fg 2),(pT.cp g).e (Sign.py k)] with i w A r g u P
 let m:=w.rg
 let U:gS (n i)+1<=step (n i)^10:=by
  let f:=ud (by omega:2<=step (n i)) (by decide:9<10)
  let o:=w.uw
  let p:0<step (n i)^9:=pow_pos w.pos _
  omega
 let l (T:Nat)(g:2<=T)(q:T<=gS (n i)+1):Ex T<=step (n i)^k:=(s _ g).t ((Np (q.t U) _).t ((pow_mul ..).ge.t (NL w.pos (NR ..))))
 let f:2<=Z i^442261:=(u.t g).t (gw (by decide))
 let S:=A.le.trans ((gw (by decide:0<8)).t (w.l7.t (NC _)))
 let z{a b d k:Nat}(h:a<=b)(e:d<a^k):d<b^k:=e.te (Np h k)
 exact⟨S,z g r,l _ (f.t S) le_rfl,l _ f S,P.t (NL (by decide) (gw (by decide:0<4)))⟩
lemma jW(h:SL n Z)(l:fL n FT FT) (z:∀ᶠ i in FT,2<=Z i):∀ᶠ i in FT,En (step (n i)) (bR (Z i)) (Z i) (oO (n i))∧SH.t9 (bR (Z i)) (step (n i))<=2^step (n i):=by
 let f:=(sw l 2).mul (h.ply Bp z)
 have m:=pT.cp l
 filter_upwards[z,f.lt l,f.d5 l 1,m.e (Fg 1000),m.e (Sign.py 6),(Ld.cp m).e (Fg 512)] with i z c o p q r
 change 1000<=step (n i) at p
 rw[one_mul] at o
 refine⟨⟨p,(ud (by omega) (by decide:5<6)).t (q.t (Rb _)),?_,bh,c.le⟩,Te (lt_of_lt_of_le (by decide:0<2) (z.t bh)) r (o.t (Nf (n:=_)).le)⟩
 have g:=ud (by omega:2<=step (n i)) (by decide:1<4)
 rw[pow_one] at g
 exact NL (by simp) (by omega:step (n i)+1<=step (n i)^4)
lemma o4(h:SL n Z)(p:fL n FT FT) (z:∀ᶠ i in FT,2000000<=Z i):∀ᶠ i in FT,∃k b,OW (d5 (step (n i))) (bR (Z i)) k 1000000 b:=by
 let a:Real:=1000000
 let⟨k,l⟩:=exists_nat_gt (max 6 (12*(a*RE a)))
 have f:=by exact_mod_cast((le_max_left ..).t l.le:(6:Real)<=k)
 have hp:=e5 (by omega:0<k)
 have A:0<a:=by unfold a;norm_num
 let b:=(3*a/e9 k)⁻¹
 have g:0<b:=by unfold b;positivity
 let⟨j,J⟩:=exists_nat_gt (1/(b*b))
 have u:=h.ply Bp (z.m λ_ e=>le_trans (by decide:2<=2000000) e)
 have G:=((sw p 6).mul u).mul u
 have e:=(div_lt_iff₀ (by positivity)).1 J|>.le
 filter_upwards[G.d5 p j,z] with i q o
 refine⟨k,b,f,A.le,(le_max_right ..).t l.le,g,?_,?_,Gx g (lt_of_lt_of_le (by decide:0<2000000) (o.t bh)) e q⟩
 ·have e:(2000000:Real)<=bR (Z i):=by exact_mod_cast o.t bh
  linarith only[e]
 exact(mul_inv_cancel₀ (by positivity:3*a/e9 k≠0)).le
end
section
lemma PLN(h:SL n C)(g:SL n d)(s:SL n B)(w:SL n L)
  (f:fL n FT FT):∀ᶠ i in FT,∃Z K,PQ (n i) (C i) (B i) (d i) Z (L i) K:=by
 let Z:=λi=>1000000+B i+C i+Ph.uo (C i) (d i+1)+Ty (n i)
 let q:=((((sw f 1000000).add s).add h).add
  (((sw f 4).add (h.f6 g f)).add ((sw f 216).mul (h.rt g f)))).add (wy f)
 let z:∀ᶠ i in FT,Ty (n i)<=Z i:=Eventually.of_forall λ_=>ND ..
 let p (j:Nat):∀ᶠ i in FT,j<=Z i:=(((Tt.cp f).e (Fg j)).and z).m
   λ_ o=>o.1.t o.2
 let⟨k,v,r⟩:=WN q f z
 let t:=sw f
 let S:=(t 2).mul ((t 1).add ((((t 1).add (g.mul (t 2))).mul (t 2)).mul (t 13)))
 filter_upwards[r,f.e (Fg 30),(by
  let t:=sw f
  let H:=h.OV g s w f
  let m:=g.add (t 1)
  let l:=((t 256).mul H).mul ((m.add (t 1)).pow 2)
  let F:=(t 2).mul ((t 1).add ((m.mul (t 16)).mul (t 13)))
  filter_upwards[f.e Hw,(by
   filter_upwards[(h.f6 g f).lt f,(pT.cp f).e (bdg (k*2))] with i H f
   rw[←pow_mul]
   refine le_trans ?_ f
   simp only[Sign.bd,Fa]
   gcongr:∀ᶠ i in FT,Sign.bd ((λi=>f6 (C i) (d i)) i) ((step (n i)^k)^2)<=2^step (n i)),H.lt f,l.lt f,F.lt f] with i W p H l F
  let U:step (n i)^9<=(step (n i)^k)^2:=by
   rw[←pow_mul];exact NL W.pos (by omega)
  exact⟨W,p,l,F,U,H.le.trans ((gw (by decide:0<9)).t U)⟩:∀ᶠ i in FT,Sign.gK (n i) (step (n i)) ((step (n i)^k)^2)
  (OV (C i) (B i) (d i) (L i)) (f6 (C i) (d i)) (d i+1)),S.lt f,pB h f k,z,q.lt f,jW q f (p 2),(DX.cp f).e (FE 0),o4 q f (p 2000000)] with i W M l S P z H u x O
 let o:=l.w1
 exact⟨Z i,_,M,l,S,P,NR ..,z,H.le.trans (gw (by omega)),o.uw.t (NL o.pos v),W,u.1,u.2,x,O⟩
open NY.Ob
lemma XN{V}{D}{n C L d B K Z:Nat} (u:SP V D n C)(J:0<C)(M:Gn V) (l:SJ V n B)(m:Sign.KS V n (rt C (2*d^3+1)) L) (h:PQ n C B (2*d^3+1) Z L K):∀a b:Complex,a≠0->¬∀x∈V,S0 d (m3 a b x):=by
 intro a b A i
 obtain⟨L,_,g⟩:=common i
 have t:HX L V a b:=g
 obtain⟨T,s⟩:=t.bou i
 obtain⟨p,f,o⟩:=fnt u J l m h
 obtain⟨F,_,_,⟨S⟩,e,_⟩:=OF.vI L f.prime
 let _:Fact p.Prime:=⟨f.prime⟩
 let _:CharP F p:=e ▸ (inferInstance:CharP F (ringChar F))
 exact o S _ e (n8 S T s) (t.f8 A M)
end
section
open NY.Ob
lemma SL.a4(h:SL id T)(t:fL N FT FT):SL N (λi=>T (N i)):=λj=>t.e (h j)
end
end
end NY.ZG
end
section
open Finset WithZero
open scoped Classical ComplexConjugate
namespace NY.Ob
open NY.SH NY.Ph NY.Sw NY.Sw.oo
open Filter
variable{E F:Type}[Field E][Field F]{K:Type}[Field K][CharZero K] {P V:Finset Complex}{n C d p:Nat}{D:Finset Real}{S:SG K F}
variable{ι:Type}[Fintype ι]{G:ι->Zy}{x y:Complex}
variable{I τ:Zy}{B k:Nat}{a b:Complex}
def ri(P:Finset Complex):=P.offDiag×ˢ P
def n0(t:P1×Complex):=(t.2-t.1.1)/(t.1.2-t.1.1)
def a2(I τ:Zy) t:=I (n0 t)=τ (n0 t)
def s9 P I τ:=#((ri P).filter (a2 I τ))
lemma Rv P:#(ri P)=#P*(#P-1)*#P:=by rw[ri,FC,oD,←Nb]
def rF P d:=(ri P).filter (λt=>S0 d (n0 t))
lemma TJ{α:Type}(A:Finset α) f[DecidablePred f]:#(A.filter f)=∑x∈A,if f x then 1 else 0:=by rw[←sf,FN,smul_eq_mul,mul_one]
def Gd P d(G:ι->Zy):=∀x∈(ri P).image n0,My d x-> ∀y,d*#(nV.filter (λi=>G i x=y))<=2*Ft ι
lemma Gd.t5(h:Gd P d G)(r:d*#(rF P d)<=#(ri P))(τ:Zy):d*(∑i,s9 P (G i) τ)<=3*Ft ι*#(ri P):=by
 let A:=ri P
 let m:=Ft ι
 let c (t)(T:t∈A):d*(∑i,if a2 (G i) τ t then 1 else 0)<=2*m+d*m*(if S0 d _ then 1 else 0):=by
  rw[←TJ]
  split_ifs with H
  ·rw[mul_one]
   exact((Nm _ (FF ..)).t (Nm _ cU.le)).t (ND ..)
  rw[mul_zero,add_zero]
  exact h _ (FM n0 T) (m9 H) _
 have s:=Fs c
 rw[←fm,Fd,FN,←fm,←TJ,smul_eq_mul] at s
 let e:d*m*#(rF P d)<=m*#A:=by
  rw[mul_comm d,mul_assoc]
  exact Nm _ r
 simp only[s9,TJ]
 rw[fT]
 exact s.t ((Na le_rfl e).t (by unfold A m;ring_nf;exact le_rfl))
def Df P B I τ:=2*B^3*s9 P I τ<#(ri P)
lemma Df.ne(h:Df P B I τ)(H:0<B):I≠τ:=by
 intro rfl
 let e:=congrArg ir (show(ri P).filter (a2 I I)=ri P from FO λ_ _=>rfl)
 exact h.ng (e.ge.t (Nt _ (by bound)))
lemma Df.l6(h:Df P B I τ)(u:2*B<=#P) (j:V⊆P)(A:a≠0)(e:∀x∈V,I x=a*τ x+b):B*#V<#P:=by
 by_contra! H
 let c:0<B:=by
  by_contra! f
  have z:#P=0:=by rw[show B=0 by omega,zero_mul] at H;omega
  unfold Df at h
  rw[Rv,z] at h
  simp at h
 let hu:=No ((mul_comm ..).le.trans (u.t H)) c
 apply h.ng
 rw[Rv]
 calc _<=(B*#V)*(B*#V)*(B*#V):=NM (NM H (by omega)) H
  _<=(B*#V)*(B*(2*(#V-1)))*(B*#V):=Nl _ (Nm _ (Nm _ (by omega)))
  _=2*B^3*(#V*(#V-1)*#V):=by ring
  _<=_:=Nm _ (by
   rw[←Rv]
   apply Fc
   intro t T
   obtain⟨h,z⟩:=Fp.1 T
   obtain⟨X,H,Y⟩:=Fo.1 h
   refine Fm.2 ⟨Fp.2 ⟨Fo.2 ⟨j X,j H,Y⟩,j z⟩,?_⟩
   simp[a2,n0,map_div₀,e _ X,e _ H,e _ z,add_sub_add_right_eq_sub,←mul_sub,mul_div_mul_left _ _ A])
lemma Gd.pack[Nonempty ι](h:Gd P d G)(r:d*#(rF P d)<=#(ri P)) (u:0<#(ri P))(f:0<B)(c:6*B^3*k<d):∃T:Finset Zy,#T=k∧(T:Set Zy).Pairwise (Df P B):=by
 induction k with
 |zero=>exact⟨∅,cE,by simp⟩
 |succ k ih=>
  let⟨T,t,e⟩:=ih ((Nm _ (NC k)).tl c)
  let⟨S,H⟩:=(let a:=(t.s ▸ (Nm _ (NC k)).tl c);show ∃S,∀τ∈T,Df P B S τ by
   have J:=Fs (s:=T) λτ _=>h.t5 r τ
   rw[←fm,FN,smul_eq_mul,fT] at J
   by_contra! j
   have A (i:ι)(_:i∈nV):#(ri P)<=2*B^3*(∑τ∈T,s9 P (G i) τ):=by
    obtain⟨τ,H,g⟩:=j (G i)
    exact(not_lt.1 g).t (Nm _ (iG (f:=λm=>s9 P (G i) m) (λ_ _=>Nz _) H))
   have c:=Fs A
   rw[FN,cU,smul_eq_mul,←fm] at c
   have l:=nO a (nP (fY (α:=ι)) u)
   exact l.ng (calc _<=d*(2*B^3*(∑i,∑τ∈T,s9 P (G i) τ)):=Nm _ c
    _=2*B^3*(d*(∑i,∑τ∈T,s9 P (G i) τ)):=by ring
    _<=_:=Nm _ J
    _=_:=by ring))
  refine⟨insert S T,by rw[fo (λi=>(H S i).ne f rfl),t],?_⟩
  intro x X y j Y
  rcases fN.1 X with rfl|l<;>rcases fN.1 j with rfl|L
  ·exact(Y rfl).elim
  ·exact H y L
  ·(let b:=H x l;rwa[Df,(λP y x=>(by
    have b:a2 y x=a2 x y:=funext λ_=>propext eq_comm
    rw[s9,s9,b]:s9 P y x=s9 P x y))])
  exact e l L Y
end NY.Ob
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.ZG
open NY.Sw NY.Sw.oo NY.SH NY.SK NY.Lb
open NY.DG (Gn eX)
open NY.Ph (cH)
open NY.Sign (step Hw pT Ld)
variable{n N a b c d B C T Z L:Nat->Nat}{P V:Nat->Finset Complex}{D:Nat->Finset Real} {j H K k:Nat}
section
open NY.Ob
lemma T6{C}(X:0<C)(h:SL id d):∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->d n*#(rF P (d n))<=#(ri P):=by
 filter_upwards[(show ∀ᶠ n in FT,∀P D,SP P D n C->Gn P->∀V⊆P,∀a b:Complex,a≠0->(∀x∈V,S0 (d n) (m3 a b x))->d n*#V<n by
  let⟨a,b,J⟩:=ZG.r0 X
  let⟨K,y⟩:=Zw X
  rw[eT]
  by_contra! h
  choose N G P D v using h
  let q:=ta G ti
  choose V hv f g hf hg M using λi=>(v i).2.2
  let m i:=#(V i)
  let A i:=C*d (N i)+1
  let e i:=2*d (N i)^3+1
  let B i:=TO C a b (d (N i)) (N i)
  let L i:=qt C K (d (N i)) (rt (A i) (e i))
  let T:=h.a4 q
  let⟨l,o⟩:fL m FT FT∧∀ᶠ i in FT,N i<=m i^2:=by
   have m:∀ᶠ i in FT,N i<=m i^2:=by
    filter_upwards[(Eventually.of_forall M),(T.pow 2).lt q,q.e Hw] with i j f c
    have E:=f.le.trans ((Nf (n:=_)).le.trans c.erl)
    have F:(λi=>d (N i)) i<=m i:=by nlinarith
    exact j.t ((Nl _ F).t (sq _).ge)
   refine⟨tendsto_atTop.2 ?_,m⟩
   intro k
   filter_upwards[m,q.e (Fg (k^2))] with i j f
   exact le_of_not_gt λl=>(nW l (by decide:2≠0)).ng (f.t j)
  let s:=T.change o
  let t:=sw l
  let u:=((t C).mul s).add (t 1)
  let E:=((t 2).mul (((h.a4 q).change o).pow 3)).add (t 1)
  let w:=by
   have t:=sw l
   exact((((t (6*a)).mul (s.pow 13)).add ((t (128*oo.star C)).mul (s.pow 3))).add
    (t (gS (b+2)))).add ((wy q).change o)
  obtain⟨i,⟨Z,k,H⟩,F,W,S⟩:=((PLN u E w (s.qt (u.rt E l) l C K) l).and
   ((q.e J).and ((q.e y).and o))).exists
  let⟨p,r,_⟩:=v i
  exact XN (Ob.S4 p (hv i) (M i)) (Nc _)
   (λ_ Y=>r _ (Y.t (hv i))) (F _ _ p r _ (hv i) _ (M i))
   (W _ _ p _ (hv i) _ (M i) S _) H _ _ (hf i) (hg i))] with n g
 let d:=d n
 intro P D F hg
 let f (t:P1)(i:t∈P.offDiag):d*#(P.filter (λz=>S0 d (n0 (t,z))))<=#P:=by
  rw[F.basic.s3]
  apply(g P D F hg _ (Ff ..) _ (-(t.1/(t.2-t.1))) (inv_ne_zero (sub_ne_zero.2 (Fo.1 i).2.2.s)) ?_).le
  intro z l
  rw[m3,inv_mul_eq_div,←sub_eq_add_neg,←sub_div]
  exact(Fm.1 l).2
 let A:=Fs f
 rw[←fm,FN,smul_eq_mul] at A
 let e:#(rF P d)=∑ t∈P.offDiag,#(P.filter (λz=>S0 d (n0 (t,z)))):=by
  simp only[Ob.rF,ri,TJ,fP]
 rw[e,ri,FC]
 exact A
def pR P(S:Finset Zy) n B:=∀s∈S,∀τ∈S,s≠τ->∀V⊆P,∀a b:Complex,a≠0-> (∀x∈V,s x=a*τ x+b)->B*#V<n
lemma pack{C:Nat}(c:0<C)(e:SL id T)(v:SL id a) (H:∀ᶠ n in FT,0<T n):∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->∃S:Finset Zy,#S=a n∧pR P S n (T n):=by
 let d:=λn=>6*T n^3*a n+1
 let t:=sw (n:=id) ti
 filter_upwards[T6 c ((((t 6).mul (e.pow 3)).mul v).add (t 1)),H,((t 2).mul e).lt ti,Hw] with n u q U w
 let f:=U.le.trans ((Nf (n:=_)).le.trans w.erl)
 let d:=d n
 let B:=T n
 let k:=a n
 intro P D H Q
 let f:=f.t H.basic.s3.ge
 let s:0<#(ri P):=by
  rw[Rv]
  let l:0<#P:=by omega
  let m:0<#P-1:=by omega
  positivity
 let⟨I,_,_,G,o⟩:=Ob.smp ((ri P).image n0) (Nc (6*B^3*k))
 let U:Gd P d G:=o
 let⟨T,e,p⟩:=U.pack (u _ _ H Q) s q (lS _)
 exact⟨T,e,λ_ g _ i h _ J _ _ A M=>((p g i h).l6 f J A M).te H.basic.s3.le⟩
end
def XW n:=2^Nq (Ty n)
lemma slw:SL id XW:=by
 intro j
 filter_upwards[(Sign.rj.cp Tt).e (Fg (2*j+1))] with n h
 change 2*j+1<=Nq (Ty n) at h
 change j*gS (XW n)<=Ty n
 rw[XW,gS,nw (by decide:1<2)]
 exact le_trans (by nlinarith:j*(Nq (Ty n)+1)<=Nq (Ty n)^2) (nQ _)
lemma spp{C}(c:0<C) k:∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P-> ∃S:Finset Ob.Zy,#S=XW n∧pR P S n (Ty n^k):=pack c ((wy ti).pow k) slw (Eventually.of_forall λ_=>pow_pos (gP _) _)
end NY.ZG
end
section
open Finset Filter Real
open scoped Classical ComplexConjugate
namespace NY.SF
open NY.Wv NY.Sw NY.Sw.oo NY.SH NY.VS
open NY.Ph (cH)
open NY.DG (U uJ uh UN Ua Uw US)
variable{α β:Type}{a b d e t:Real}{K T m:Nat}{r:Nat->Real}
variable{s:SD}{X Y V W:Go}{J L:Nat->Finset P1}{x y z p q c h:Seq} {f g:F9}{u v l:LB}
open scoped BigOperators
open NY.Jm (en EN EK enb enn ye dh vc vg
  square t7 F2 Kd cp)
variable{S:Nat->Finset α}{F G H D:Nat->α->Complex} {φ ψ u' v':LB}
variable{E T₀ T₁:Nat->Finset α}
variable{M N:Nat->α->Complex->Complex}
open NY.Jm (cT pB)
variable{j k:Nat->α}
open NY.Ph (B2 Ax)
open NY.RK (Gs N7 GR)
lemma u5{C}(hc:0<C):∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->False:=by
 by_contra K
 rw[eT] at K
 push Not at K
 choose n K P D hp hg _ using K
 let G:=(ta K ti).mono_left uJ
 let⟨k,H,_,_,I⟩:=RK.OQ hc
 let⟨B,L,_,Q⟩:=VS.YU hc
 obtain⟨A,v⟩:=uh ((G.e Q).m λi e=>e _ _ (hp i) (hg i))
 let s:SD:=⟨n,G,C,hc,P,D,Eventually.of_forall hp,Eventually.of_forall hg,A,v.m λ_ e=>e.1,v.m λ_ e=>e.2.1,B,L⟩
 obtain⟨S,W⟩:=uh ((G.e (ZG.spp hc k)).m λi e=>e _ _ (hp i) (hg i))
 have z:s.LQ S:=by
  intro m
  filter_upwards[(W.m λ_ e=>e.1),s.bW.e (Fg m)] with i u o
  rw[u]
  apply NL (by decide)
  apply Nat.le_sqrt.2
  have n:=o.t (gw (by decide:0<4))
  apply(NM (Nm (s.BI i^4) n)
   (Nm (s.BI i^4) n)).t
  exact(le_of_eq (by ring)).t (s.BNS i)
 have:Nonempty (B2 Complex):=⟨⟨⟨0,1,one_ne_zero⟩,⟨0,1,one_ne_zero⟩⟩⟩
 have hR:∀ᶠ i in U,∃R:Ob.Zy->B2 Complex,∀σ,rA (Rc (AK.Kc σ) (R σ)) (P i) (A i) (n i) B L:=by
  filter_upwards[v] with i u
  exact Classical.axiomOfChoice (λσ=>u.2.2 _ (AK.f8 (hg i) σ))
 obtain⟨R,hR⟩:=uh hR
 let F i σ:=Rc (AK.Kc σ) (R i σ)
 let r:∀j,In j S->s.VY (ap F j):=λj _=>hR.m λi e=>e (j i);let t:=(G.e I).m λi e=>e _ _ (hp i) (hg i);obtain⟨σ,τ,O,hτ,w,o⟩:∃j l,In j S∧In l S∧(∀ᶠ i in U,j i≠l i)∧∀ᶠ i in U,Gs (F i (j i)) (F i (l i)) (s.P i) (s.n i) (s.Z i^k):=by
  let M i j x:=f0 (F i j) x-𝔼 y∈s.A i,f0 (F i j) y
  let N i j x:=s4 (F i j) x-𝔼 y∈s.A i,s4 (F i j) y
  let G:s.TM S M N 0:=let a:∀j,In j S->s.CK (ap M j) (ap N j):=(λj o=>(r _ o).clean);by
   refine⟨z,a,?_⟩
   intro j i k n
   exact⟨(a j i).ll.l2.sub (a k n).ll.l2,(a j i).right.l2.sub (a k n).right.l2⟩
  let⟨j,l,o,w,O,V,B,h⟩:=(let b:=-((8*H:Nat):Real)-2;show ∃j k,In j S∧In k S∧(∀ᶠ i in U,j i≠k i)/\∃V,s.Kp s.A V∧∀ᶠ i in U,∀x∈V i,‖M i (k i) x-M i (j i) x‖<=s.w.R b i∧‖N i (k i) x-N i (j i) x‖<=s.w.R b i by
   obtain⟨m,hm⟩:=exists_nat_gt (-100*b)
   obtain⟨E,B,n⟩:=G.I2 m
   obtain⟨j,k,O,Z,Q⟩:=n.loa.p0
   obtain⟨t,hv⟩:=n.c5 k Z j O
   obtain⟨X,o,hX⟩:=t.kI (show-(m:Real)/100<b by linarith)
   obtain⟨Y,hy,hY⟩:=hv.kI (show-(m:Real)/100<b by linarith)
   refine⟨j,k,O.up B,Z.up B,Q,b5 X Y,o.I7 hy,?_⟩
   filter_upwards[hX,hY] with i u n
   intro x o
   exact⟨u _ (fi.1 o).1,n _ (fi.1 o).2⟩)
  exact⟨j,l,o,w,O,(let b:=ap F j;let c:=λi=>F i (l i);let e:=(r _ o);let m:=r _ w;let n:=B;by
   obtain⟨J,⟨T,hd⟩,o,hV,he⟩:=e.VK n
   obtain⟨M,hm⟩:=KC.e4 s.pos T
   let a:=-((8*H:Nat):Real)
   have hb:∀ᶠ i in U,2*s.w.R (a-2) i<=RK.r6 (s.Z i) (8*H)*s.w.R (-1) i:=by
    filter_upwards[s.w.S5 0 (show a-2<a+-1 by linarith) 2] with i u
    rw[s.r6,←RB]
    exact u.le
   filter_upwards[e.f8,m.f8,s.ok,s.gen,t,h,hd,o,hV,he,s.top.e hm,s.bF.e (Fg M),hb] with i e m hp ha t h hd o hV he hm hz hb
   obtain⟨B,E,O⟩:=hm _ _ hp ha _ e _ o hd
   obtain⟨j,o⟩:=O.pos
   have I:=he _ (O.sub o)
   have Q:=O.s3 o
   have p:=O.Gf
   have h₁:=I.1.t Q.1.2
   have h₂:=I.2.t Q.2.2
   have hc:E.image Pf∪E.image Ps⊆V i:=by
    intro x hx
    rcases fU.1 hx with hx|hx<;>obtain⟨j,o,rfl⟩:=Fi.1 hx
    ·exact(Fp.1 (hV (O.sub o))).1
    exact(Fp.1 (hV (O.sub o))).2
   have I:=KI (f:=b i) (g:=c i) (B:=B) (p:=m4 s.A (UF c) i)
    (q:=m4 s.A (QS c) i) (x:=m4 s.A (UF b) i) (y:=m4 s.A (QS b) i)
    (A:=E.image Pf∪E.image Ps) (d:=RK.r6 (s.Z i) (8*H))
    (by unfold RK.r6;positivity) h₁ h₂ hb (λ_ hx=>h _ (hc hx))
   have hu':=(t (Rc (b i) B) (s.P i) (E.image Pf) (E.image Ps)
    ⟨p.f8,p.sub,p.ll,p.right,p.m0.t (Nl _ hz),p.zm.t (Nl _ hz),p.zero,p.o2⟩).2 _ (m.re _) I
   exact p5 hu' (uS p.ll p.right))⟩
 let⟨i,O,hτ,w,o,W⟩:=(O.and (hτ.and (w.and (o.and W)))).exists
 let⟨V,hV,hm,a,b,ha,he⟩:=p5 (f:=AK.Kc (σ i)) (g:=AK.Kc (τ i))
  (B:=R i (σ i)) (R:=R i (τ i)) o Subset.rfl
 exact(W.2 _ hτ _ O w.s _ hV a b ha he).ng hm
end NY.SF
end
section
open Filter Finset EuclideanGeometry
open scoped Classical
namespace NY.Lnd
lemma spr:fL (λn:Nat=>(Erdos98.h n:Real)/(n:Real)) FT FT:=by
 apply tendsto_atTop.2
 intro a
 let⟨C,c⟩:=exists_nat_gt a
 filter_upwards[(by
  filter_upwards[SF.u5 (Nc C),FE 0] with n H a
  intro P T t
  by_contra! h
  exact H _ _ (SK.tos T a t h) (SK.KO t):∀ᶠ n in FT,∀P:Finset (EuclideanSpace ℝ (Fin 2)),#P=n->EG _->C*n<distinctDistances P),FE 0] with n H b
 let⟨P,T,t,e⟩:∃P:Finset (EuclideanSpace ℝ (Fin 2)),#P=n∧EG (P:Set (EuclideanSpace ℝ (Fin 2)))/\Erdos98.h n=distinctDistances P:=by
  obtain⟨P,T,t⟩:=G6 n
  exact Nat.sInf_mem (s:={k:ℕ|∃Q:Finset (EuclideanSpace ℝ (Fin 2)),#Q=n∧EG (Q:Set (EuclideanSpace ℝ (Fin 2)))∧k=distinctDistances Q}) ⟨_,P,T,t,rfl⟩
 apply c.le.trans
 rw[e,le_div_iff₀ (by bound)]
 exact_mod_cast(H _ T t).le
end NY.Lnd
end
end

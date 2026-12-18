import Mathlib
import Conjectures.Erdos.P98.Part3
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
variable{ι κ α β γ τ:Type}
variable{w:SC ι}{v:SC κ}{x:ι->α}{y:ι->β}{z:ι->γ} {i j k:ι}{s t:Set ι}{d a e b r c:Real}
section
variable{p q:κ->ι}{X Y Z W:ι->Complex}
variable{f g h k l m:ι->Complex}{F G:Real->Real}{C:ι->Pu}
section
variable{L:κ->β}{A:κ->γ}{H K t₀ r₀:Real}
lemma SC.O.d2(n:w.O (f-g) a)(o:w.O (l-k) a):w.O ((f-l)-(g-k)) a:=by rw[show(f-l)-(g-k)=(f-g)-(l-k) by abel];exact n.sub o
lemma SC.ro.RY(h:v.ro w p q C X Y F a):v.O (sl C X Y∘p-sl C X Y∘q) (-a):=((h.topE.p9 h.f0).1.d2 (h.topE.p9 h.L8).1).CMP ((h.topE.p9 h.f0).2.d2 (h.topE.p9 h.L8).2) (h.e4.ou.l0 h.right) (h.e4.iv.l0 h.ll) (h.e4.iv.l0 h.right)
abbrev SC.ro.change(h:v.ro w p q C X Y F a)(e:b<=a):=show v.iK (w.l1 C b X Y∘p) (_∘q) by
 let t:=(h.RY.mono (neg_le_neg e)).lnk
 let⟨S,s⟩:=h.topE.p9 h.f0
 let T:=h.RY.Xj s (h.e4.os.l0 h.right) (h.e4.ll.bv.l0 h.ll)
 rw[add_zero] at T
 let n:=(S.d2 T).mono (neg_le_neg e)
 rw[←h.ll.l1,←h.right.l1]
 exact⟨(t.1.S8 _).p0 (n.lnk.1.C8 _),(t.2.S8 _).p0 (n.lnk.2.C8 _)⟩
lemma SC.ro.Prf(h:v.ro w p q C X Y F a):v.ro w p q C Y X F a:=by
 refine⟨h.topE,h.e4.swap,h.L8,h.f0,?_,h.f4.swap⟩
 filter_upwards[h.vM] with i T
 obtain⟨M,o,n,t⟩:=T
 refine⟨o,M,Ne.symm n,?_⟩
 change gD Y X (p i)=gD Y X (q i)
 rw[GW];exact t
lemma SC.ro.cpc(h:v.ro w p q C X Y F a)(u:0<=a) (B:v.iK L (w.l1 C b X Y∘p))(H:v.Lo L 0 c) (D:(w.o0 X).Hi (w.l1 C b X Y) 0 d):(v.o0 L).Hi (Wv.jn (X∘p) (X∘q)) 2 (d-c-F a):=by
 have n:=((h.e4.ll.hi.C2 D).swap.l0 h.ll)
 change v.Hi (Wv.jn _ (X∘p)) _ _ at n
 have T:=(n.uz ((B.1.S8 _).p0 (rR _ _ _))).RZ H
 rw[add_zero,sub_zero,zero_add] at T
 have o:=(h.e4.ll.hi.a4 (h.e4.ll.s3 a u).lo (h.e4.ll.pN.px a X)).l0 (h.right.o0 _)
 rw[←h.f0,zero_sub] at o
 have U:=o.C6 (((h.e4.ll.pN.px a X).l0 h.ll).C8 L)
 rw[oj] at U
 simpa only[one_add_one_eq_two,sub_eq_add_neg] using T.C2 U
lemma ZX{f j}(hc:d+e<=c) (h:min ((f+c-d+max j H)/2+(f+c-e+j)) ((f+c-e+j)/2+(f+c-d+max j H)) <=3*f/2+(c+j)):H<=max d e:=by grind
lemma SC.ro.trd(h:v.ro w p q C X Y F a)(u:0<=a)(eb:b<=a)
  (D:v.iK L (w.l1 C b X Y∘p))(P:v.SZ L 0 c)
  (O:(w.o0 X).Hi (w.l1 C b X Y) 0 d)
  (T:(w.o0 Y).Hi (w.l1 C b X Y) 0 e)(B:d+e<=c)
  (rx:w.RA x (Wv.jn (w.l1 C b X Y) X))
  (I:(w.o0 (Wv.jn Y (w.px C a X))).Lo x 0 H)
  (Q:v.RA (x∘q) (Wv.jn (Wv.jn L A) (X∘p)))
  (S:v.Hi A 0 K)
  (n:v.RA A (Wv.jn L (Wv.jn (X∘p) (X∘q))))
  (o:v.RA A (Wv.jn L (Wv.jn (Y∘p) (Y∘q)))):H<=max d e:=by
 obtain⟨j,J⟩:=(S.o0 L).s3
 have t:=(h.cpc u D P.lo O).a4 J.lo n.To
 have s:=(h.Prf.cpc u ((let i:=(h.e4.cmm b).l0 h.ll;⟨D.1.trans i.1,i.2.trans D.2⟩)) P.lo
  (T.uz ((h.e4.cmm b).2.o0 _))).a4 J.lo o.To
 rw[←oj] at t s
 have V:(v.o0 (Wv.jn L A)).Hi (Wv.jn (X∘p) (X∘q)) 2 (d-c-F a-H):=by
  have T:=(h.e4.ll.hi.C2 O).swap.l0 h.ll
  change v.Hi _ _ _ at T
  have l:=(T.uz ((D.1.S8 _).p0 (rR _ _ _))).RZ P.lo
  rw[add_zero,sub_zero,zero_add] at l
  have t:=(let g:=h.e4;let k:=u;show(w.o0 (Wv.jn (Wv.jn (w.l1 C b X Y) (w.px C a X)) x)).Hi X 1 (-F a-H) by
   let L:=w.l1 C b X Y
   let A:=w.px C a X
   let n:=(g.ll.hi.a4 (g.ll.s3 a k).lo (g.ll.pN.px a X)).C6
    (rR w L A)
   rw[zero_sub] at n
   let u:=I.C6 ((g.ZD eb).p0 (rR _ _ _))
   let B:(w.o0 (Wv.jn L A)).RA x X:=by
    apply SC.RA.To
    exact rx.trans ((LR _ _ _).fst.p0 (rR _ _ _))
   rw[oj (x:=Wv.jn L A)]
   exact n.a4 u B).l0
   (h.right.o0 (Wv.jn (Wv.jn (w.l1 C b X Y) (w.px C a X)) x))
  have B:=(h.change eb).2.trans D.2
  have n:=(h.e4.ll.pN.px a X).l0 h.ll
  rw[h.f0] at n
  have E:=t.C6 (((B.trans (LR _ _ _).fst).p0 (n.C8 (Wv.jn L A))).p0 Q)
  rw[oj (x:=Wv.jn L A)] at E
  have J:=(l.C6 (LR v L A)).C2 E
  rwa[one_add_one_eq_two,show d-c+(-F a-H)=d-c-F a-H by ring] at J
 have G:(v.o0 (Wv.jn L A)).Hi (Wv.jn (X∘p) (X∘q)) 2 (-(F a+c-d+max j H)):=by
  rcases max_choice j H with M|M
  ·rw[M,show-(F a+c-d+j)=d-c-F a-j by ring];exact t
  rw[M,show-(F a+c-d+H)=d-c-F a-H by ring];exact V
 rw[show e-c-F a-j=-(F a+c-e+j) by ring] at s
 have M:=(((h.e4.ll.pN.MK.l0 h.ll).o0 (Wv.jn L A)).LST G s h.vM)
 have E:=h.f4.HI (P.hi.C2 J.hi)
 rw[zero_add,sub_zero] at E
 apply ZX (j:=j) (f:=F a) B
 linarith only[E.le M]
structure SC.SY(w:SC ι)(C:ι->Pu)(X Y:ι->Complex)(F:Real->Real) (a b:Real)(x:ι->α):Prop where
 rk:w.RA x (Wv.jn (w.l1 C b X Y) X)
 l4:∀{κ:Type}{v:SC κ}{p q:κ->ι},v.ro w p q C X Y F a->∃(γ:Type)(A:κ->γ)(K:Real),v.Hi A 0 K∧v.RA (x∘q) (Wv.jn (Wv.jn (w.l1 C b X Y∘p) A) (X∘p))∧v.RA A (Wv.jn (w.l1 C b X Y∘p) (Wv.jn (X∘p) (X∘q)))∧v.RA A (Wv.jn (w.l1 C b X Y∘p) (Wv.jn (Y∘p) (Y∘q)))
lemma SC.SY.cT(g:w.SY C X Y F a b x) (h:w.Ed C X Y F)(B:0<b)(e:b<=a)(n:b<=t₀):(w.o0 (Wv.jn Y (w.px C a X))).Hi x 0 ((F (t₀+b)-F t₀)/2):=let f:=n;by
   obtain⟨c,d,e',t,J,n,O⟩:=h.Jz B
   obtain⟨s,v,p,q,gl⟩:∃(s:Type)(v:SC s)(p q:s->ι),v.ro w p q C X Y F a:=by
    let⟨s,v,p,q,gl,n,j,u⟩:=h.rH.g5 (h.Kw (B.le.trans e))
    exact⟨s,v,p,q,gl,h,funext λi=>congrArg Pf (congrFun n i),funext λi=>congrArg Ps (congrFun n i),j,u⟩
   obtain⟨γ,A,K,M,S,o,u⟩:=g.l4 gl
   apply pH
   intro H T
   refine(gl.trd (B.le.trans e) e (SC.iK.refl _ _) (t.l0 gl.ll) J.hi n.hi O g.rk T S M o u).t (max_le ?_ ?_)
   ·exact J.lo.le ((h.bound B f (h.YM (B.le.trans f))).uz (h.lnk b).1)
   exact n.lo.le (((h.swap.bound B f (h.YM (B.le.trans f))).uz (h.swap.lnk b).1).uz ((h.cmm b).1.o0 _))
abbrev mY(p q:κ->ι)(f:ι->Complex):=f∘q-f∘p
lemma Jv{B:ι->β}(e:v.pE w p q)(D:v.RA (B∘q) (B∘p)) (F:w.RA (w.c0 r f) (Wv.jn B x)):v.RA (v.c0 r (mY p q f)) (Wv.jn (B∘p) (Wv.jn (x∘p) (x∘q))):=by
 have n:=F.l0 e.ll
 have o:=F.l0 e.right
 rw[←e.ll.c0] at n
 rw[←e.right.c0] at o
 have u:=LR v (B∘p) (Wv.jn (x∘p) (x∘q))
 have g:=rR v (B∘p) (Wv.jn (x∘p) (x∘q))
 exact rD (o.trans ((D.trans u).p0 g.snd)) (n.trans (u.p0 g.fst))
lemma Shr(e:b<=a)(h:w.RA (w.c0 r f) (Wv.jn (w.l1 C b X Y) X)) (H:w.RA (w.c0 r g) (Wv.jn (w.l1 C b X Y) Y))(U:w.O f d)(D:0<=d+r) (T:∀{κ:Type}{v:SC κ}{p q:κ->ι},v.ro w p q C X Y F a->v.O (mY p q f-mY p q g) (-r)):w.SY C X Y F a b (w.c0 r f):=by
 refine⟨h,?_⟩
 intro κ v p q G
 let A:=v.c0 r (mY p q f)
 let L:=w.l1 C b X Y∘p
 have u:=(G.change e).2
 refine⟨_,A,_,Ks ((U.l0 G.right).sub (U.l0 G.ll)) D,?_,Jv G.topE u h,(T G).rk.trans (Jv G.topE u H)⟩
 have P:=h.l0 G.ll
 rw[←G.ll.c0] at P
 have o:=LR v (Wv.jn L A) (X∘p)
 have n:=dA o.snd (P.trans (o.fst.p0 (rR _ _ _)))
 unfold mY at n
 rw[sub_add_cancel,G.right.c0] at n
 exact n
lemma Kl(h:w.Ed C X Y F)(D:(w.o0 x).Dy f)(H:(w.o0 x).Dy g) (p:w.O g d)(e:r+d<=b):w.RA (w.c0 r (f+sl C X Y*g)) (Wv.jn (w.l1 C b X Y) x):=by
 let L:=w.l1 C b X Y
 have o:=LR w L x
 have n:=rR w L x
 refine dA (((D.c0 r).rk).trans n) ?_
 exact rU (Yo o.fst e) ((H.c0 _).rk.trans n) h.os p
lemma SC.ro.l8(h:v.ro w p q C X Y F a)(o:w.O g d) (n:r+d<=a):v.O (mY p q (f+sl C X Y*g)-(mY p q f+sl C X Y∘p*mY p q g)) (-r):=by
 apply((h.RY.f1.mul (o.l0 h.right)).mono (by linarith)).c1
 exact Eventually.of_forall λi=>by
  simp only[mY,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Fa]
  ring
structure SC.O1(w:SC ι)(x:ι->α)(a:Real)(f g:ι->Complex):Prop where
 f2:(w.o0 x).Dy (f-g)
 rt:w.O g (-a)
lemma SC.O1.mak(e:(w.o0 x).Dy (w.c0 a f)):∃g,w.O1 x a f g:=by
 let⟨g,G,n⟩:=r7 w a f
 exact⟨f-g,by rw[sub_sub_cancel];exact G.mj e,n⟩
lemma SC.O1.m3(h:w.O1 x a f g)(e:v.pE w p q)(n:x∘p=x∘q):mY p q g=ᶠ[v.F] mY p q f:=by
 filter_upwards[e.f2 h.f2 n] with i H
 simp at H⊢
 linear_combination H
lemma SC.O1.kn(h:w.O1 x a f g)(d:(w.o0 y).Dy f) (e:(w.o0 y).Dy x):(w.o0 y).Dy g:=by
 have n:(w.o0 y).Dy (f-(f-g)):=d.op (h.f2.mj e) (·-·)
 rwa[sub_sub_cancel] at n
structure SC.Lcl(w:SC ι)(C:ι->Pu)(X:ι->Complex)(a:Real)(f g:ι->Complex):Prop where
 u:w.O1 (w.px C a X) a (cu C X) f
 v':w.O1 (w.px C a X) a (cv C X) g
lemma Qp(w:SC ι) C X (a:Real):∃f g,w.Lcl C X a f g:=by
 obtain⟨f,T⟩:=SC.O1.mak (a:=a) (f:=cu C X) (x:=w.px C a X) (DO _ _ λe=>congrArg Pf (Oe.1 e).2)
 obtain⟨g,t⟩:=SC.O1.mak (a:=a) (f:=cv C X) (x:=w.px C a X) (DO _ _ λe=>congrArg Ps (Oe.1 e).2)
 exact⟨f,g,T,t⟩
lemma SC.PH.c6(h:w.PH C) a X:(w.o0 X).Dy (w.px C a X):=((h.du X).c0 a).p0 ((h.dv X).c0 a)
lemma SC.Lcl.l8(h:w.Lcl C X a f g)(e:w.Ed C Y Z F)(b:Real):w.RA (w.c0 (a+b) (f+sl C Y Z*g)) (Wv.jn (w.l1 C b Y Z) X):=have n:=e.ll.pN;Kl e (h.u.kn (n.du _) (n.c6 _ _)) (h.v'.kn (n.dv _) (n.c6 _ _)) h.v'.rt (by linarith)
lemma SC.ro.s7(h:v.ro w p q C X Y F a):v.O ((mY p q (cu C X)+sl C X Y∘p*mY p q (cv C X))-(mY p q (cu C Y)+sl C X Y∘p*mY p q (cv C Y))) (-(a+a)):=by
 let⟨U,V⟩:=h.topE.p9 h.f0
 let⟨u,o⟩:=h.topE.p9 h.L8
 let n:=((U.d2 u).mul (V.d2 o)).neg.qB (h.e4.iv.l0 h.ll)
 rw[←neg_add] at n
 apply n.c1
 filter_upwards[(by
  have n:=h.e4.ll.pN
  have P:=n.g0.and (h.e4.rH.fst.and h.e4.rH.snd)
  filter_upwards[h.ll.l5.e P,h.right.l5.e P,h.L5] with i H J T
  have o:C (p i)=C (q i):=n.f2 (h.a2 i)
  exact(H.1 _ H.2.1 _ H.2.2).t ((congrArg₂ _ o T).t (J.1 _ J.2.1 _ J.2.2).s):cd C X Y∘p=ᶠ[v.F] cd C X Y∘q),(h.e4.iv.l0 h.ll).ne] with i H J
 simp only[mY,sl,cd,Fa,Pi.mul_apply,Pi.div_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply] at H J⊢
 grind
lemma SC.Lcl.sha(h:w.Lcl C X a f g)(M:w.Ed C X Y F)(V:0<=b)(e:b<=a):w.SY C X Y F a b (w.c0 (a+b) (f+sl C X Y*g)):=by
 obtain⟨l,k,J⟩:=Qp w C Y a
 refine Shr e (h.l8 M _) (J.l8 M _) (h.u.rt.add (M.os.bL h.v'.rt)) (by linarith) ?_
 intro κ v p q m
 have T:=m.l8 h.v'.rt (show a+b+-a<=a by linarith) (f:=f)
 have O:=m.l8 J.v'.rt (show a+b+-a<=a by linarith) (f:=l)
 have S:=T.d2 O
 rw[←sub_zero (mY p q _-mY p q _)]
 refine S.TR ?_
 apply(m.s7.mono (show-(a+a)<=-(a+b) by linarith)).c1
 filter_upwards[h.u.m3 m.topE m.f0,h.v'.m3 m.topE m.f0,J.u.m3 m.topE m.L8,J.v'.m3 m.topE m.L8] with i n o B D
 simp only[Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.zero_apply,n,o,B,D,sub_zero]
lemma SC.Lcl.Xk(h:w.Lcl C X a f g)(n:w.Ed C X Y F) (B:0<b)(e:b<=a):(w.o0 (Wv.jn Y (w.px C a X))).SZ (w.c0 (a+b) (f+sl C X Y*g)) 0 ((F (a+b)-F a)/2):=⟨(n.Kz (B.le.trans e) (show a<=a+b by linarith)).lo.uz (by
  let L:=Wv.jn Y (w.px C a X)
  let u:=w.o0 L
  let U:=(cu C X-f)-cu C Y
  let V:=(cv C X-g)-cv C Y
  have T:u.Dy Y:=DO _ _ λg=>congrArg Pf (Oe.1 g).2
  have p:u.Dy (w.px C a X):=DO _ _ λg=>congrArg Ps (Oe.1 g).2
  have J:u.Dy U:=(h.u.f2.mj p).op ((n.ll.pN.du _).mj T) (·-·)
  have B:u.Dy V:=(h.v'.f2.mj p).op ((n.ll.pN.dv _).mj T) (·-·)
  have D:-a<=0:=by linarith
  have o:u.O V 0:=(n.ll.bv.sub (h.v'.rt.mono D)).sub n.right.bv
  have M:u.O (f+sl C X Y*g) 0:=(h.u.rt.add (n.os.bL h.v'.rt)).mono D
  have v:=dA ((J.op B (·*·)).kn (a+b) (u.c0 (a+b) (f+sl C X Y*g))) (RM (B.kn _ _) (Sf u _) o M)
  apply rY v
  have S:=(n.os.bL (h.v'.rt.mul h.v'.rt)).neg.mono (show-a+-a<=-(a+b) by linarith)
  apply SC.O.c1 (w:=w) S
  filter_upwards[n.iv.ne] with i H
  simp only[U,V,cd,sl,Pi.add_apply,Pi.mul_apply,Pi.neg_apply,Pi.div_apply,Pi.sub_apply] at H⊢
  field_simp
  ring),(h.sha n B.le e).cT n B e e⟩
lemma SC.Ed.I1(h:w.Ed C X Y F)(B:0<b)(e:b<=a)(E:b<=c):F (a+b)-F a<=F (c+b)-F c:=by
 let⟨f,g,u⟩:=Qp w C X a
 linarith[(u.Xk h B e).lo.le ((u.sha h B.le e).cT h B e E)]
lemma SC.Ed.YL(h:w.Ed C X Y F)(B:0<b)(e:b<=a)(n:Nat):F (a+n*b)-F a=F (b+n*b)-F b:=by
 induction n with
 |zero=>simp |succ n ih=>
  rw[NU,add_mul,one_mul,←add_assoc,←add_assoc]
  let o:0<=(n:Real)*b:=by bound
  linarith only[ih,le_antisymm (h.I1 B (show b<=a+n*b by linarith) (show b<=b+n*b by linarith)) (h.I1 B (show b<=b+n*b by linarith) (show b<=a+n*b by linarith))]
lemma SC.Ed.aZa(h:w.Ed C X Y F)(B:0<b)(e:b<=a):F (a+b)=F a+F b:=by
 refine le_antisymm ?_ (h.r5 B e (h.YM (B.le.trans e)))
 by_contra! S
 let d:=F (a+b)-(F a+F b)
 have M:0<d:=sub_pos.2 S
 obtain⟨n,D⟩:=exists_nat_gt (4*b/d)
 have o:0<(n:Real):=lt_trans (by bound) D
 have u:1<=(n:Real):=by
  exact_mod_cast(show 1<=n by exact(tP.1 o:0<n))
 let t:=b/n
 have T:0<t:=div_pos B o
 have O:t<=b:=div_le_self B.le u
 have J:t<d/4:=(div_lt_div_iff₀ o (by norm_num:(0:Real)<4)).2 (by linarith[(div_lt_iff₀ M).1 D])
 have s:=h.YL T (O.t e) n
 rw[show(n:Real)*t=b from mul_div_cancel₀ _ o.ne'] at s
 unfold d at J
 linarith[J,s,h.ll.nn T.le,h.ll.wk B.le (show b<=t+b by linarith)]
lemma SC.Ed.add(h:w.Ed C X Y F)(o:0<=a)(B:0<=b):F (a+b)=F a+F b:=by
 rcases o.eq_or_lt with e|e
 ·rw[←e,h.ll.zero,zero_add,zero_add]
 rcases B.eq_or_lt with E|E
 ·rw[←E,h.ll.zero,add_zero,add_zero]
 rcases le_total b a with n|n
 ·exact h.aZa E n
 rw[add_comm,h.aZa e n,add_comm]
lemma SC.Ed.N5(h:w.Ed C X Y F)(o:0<=a)(n:Nat):F (n*a)=n*F a:=by induction n with
 |zero=>simp[h.ll.zero] |succ n ih=>rw[NU,add_mul,add_mul,one_mul,one_mul,h.add (by bound) o,ih]
lemma SC.Ed.l8(h:w.Ed C X Y F)(o:0<=a):F a=F 1*a:=by
 by_contra e
 obtain⟨n,u⟩:=exists_nat_gt (F 1/|F a-F 1*a|)
 linarith[(let M:=o;show|F a-F 1*a| *(n:Real)<=F 1 by
  let k:=⌊(n:Real)*a⌋₊
  let B:(k:Real)<=n*a:=tR (by positivity)
  let D:(n:Real)*a<=k+1:=(lF _).le
  let o:=h.ll.mono (by positivity) B
  let u:=h.ll.mono (by positivity) D
  rw[h.N5 M] at o u
  let J:F k=k*F 1:=by simpa using h.N5 zero_le_one k
  rw[h.add (by positivity) zero_le_one,J] at u
  rw[J] at o
  rw[←abs_of_nonneg (Nn n:(0:Real)<=n),←abs_mul,abs_le]
  let T:=h.ll.nn (a:=1) zero_le_one
  constructor<;>linarith only[o,u,mul_le_mul_of_nonneg_left B T,mul_le_mul_of_nonneg_left D T]),(div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 e))).1 u]
lemma SC.Wd.l8(h:w.Wd C X F)(n:0<=a):F a=F 1*a:=by
 let⟨_,_,_,_,_,e,_⟩:=h.Zo
 exact e.l8 n
abbrev SC.Ed.Slp(h:w.Ed C X Y F)(n:0<a):=show(w.o0 X).SZ _ 0 (F a/2) by
 refine⟨h.l7 n.le,?_⟩
 let T:=h.bound n le_rfl (h.YM n.le)
 rwa[h.add n.le n.le,add_sub_cancel_left] at T
section
variable{f' g' k' l':ι->Complex}
lemma SC.Lcl.obt(h:w.Lcl C X a l k)(o:w.Ed C X Y F)(B:0<b)(e:b<=a)
  (hz:w.RA z (Wv.jn (w.px C a X) (w.px C a Y)))
  (hf:w.RA (w.c0 r f) (Wv.jn (w.l1 C b X Y) X))
  (hg:w.RA (w.c0 r g) (Wv.jn (w.l1 C b X Y) Y))(hu:w.O f d)(T:0<=d+r)
  (ht:∀{κ:Type}{v:SC κ}{p q:κ->ι},v.ro w p q C X Y F a->z∘p=z∘q->v.O (mY p q f-mY p q g) (-r)):w.RA (w.c0 r f) (Wv.jn Y (w.px C (a+b) X)):=by
 let j:=o;let m:=B;let s:=h.sha o B.le e;let y:=T;have n:(w.o0 (Wv.jn Y (w.px C a X))).Hi (Wv.jn (w.c0 (a+b) (l+sl C X Y*k)) (w.c0 r f)) 0 (F b/2):=by
  obtain⟨c,D,E,K,G,H,V⟩:=j.Jz m
  obtain⟨κ,v,p,q,gl,I⟩:∃(κ:Type)(v:SC κ)(p q:κ->ι),v.ro w p q C X Y F a∧z∘p=z∘q:=by
   let B:=Wv.jn (w.px C a X) (w.px C a Y)
   have u:=((j.Kw (m.le.trans e)).a6 (hz.S8 (gD X Y))).uz
    (((LR _ _ _).fst.p0 (rR _ _ _)).p0 (LR _ _ _).snd)
   obtain⟨κ,v,p,q,gl,m,hf,D⟩:=j.rH.g5 u
   have m (i):=congrFun m i
   exact⟨κ,v,p,q,⟨gl,j,funext λi=>congrArg Pf (congrArg Pf (m i)),funext λi=>congrArg Ps (congrArg Pf (m i)),hf,D⟩,funext λi=>congrArg Ps (m i)⟩
  obtain⟨τ,A,J,P,Q,u,M⟩:=s.l4 gl
  let L:=w.l1 C b X Y∘p
  let B:=v.c0 r (mY p q f)
  have W:=(gl.change e).2
  have x:v.Hi B 0 (2*(d+r)):=Ks ((hu.l0 gl.right).sub (hu.l0 gl.ll)) y
  have S:=Jv gl.topE W hf
  have T:=(ht gl I).rk.trans (Jv gl.topE W hg)
  have Z:=hf.l0 gl.ll
  rw[←gl.ll.c0] at Z
  have U:=LR v (Wv.jn L (Wv.jn A B)) (X∘p)
  have o:=rR v (Wv.jn L (Wv.jn A B)) (X∘p)
  have hj:=dA U.snd.snd (Z.trans (U.fst.p0 o))
  unfold mY at hj
  rw[sub_add_cancel,gl.right.c0] at hj
  have ha:=Q.trans ((U.fst.p0 U.snd.fst).p0 o)
  have hk:=P.p0 x
  rw[zero_add] at hk
  apply pH
  intro t hh
  refine(gl.trd (m.le.trans e) e (SC.iK.refl _ _) (K.l0 gl.ll)
   G.hi H.hi V (s.rk.p0 hf) hh (ha.p0 hj) hk (u.p0 S) (M.p0 T)).t
   (max_le ?_ ?_)
  ·exact G.lo.le ((j.Slp m).hi.uz (j.lnk b).1)
  exact H.lo.le (((j.swap.Slp m).hi.uz (j.swap.lnk b).1).uz ((j.cmm b).1.o0 _))
 have J:=(h.Xk o B e).lo
 rw[o.add (B.le.trans e) B.le,add_sub_cancel_left] at J
 have S:=n.RZ J
 rw[sub_self,sub_self,←oj] at S
 have D:=rR w Y (w.px C (a+b) X)
 have M:=LR w Y (w.px C (a+b) X)
 have U:=((pQ w (cu C X) (cv C X) (by linarith:a<=a+b))).trans D
 have V:=(o.ZD e).trans (M.p0 U)
 have Q:w.RA (w.c0 (a+b) (l+sl C X Y*k)) (Wv.jn Y (w.px C (a+b) X)):=by
  have rr:w.RA (w.c0 (a+b) l) (Wv.jn Y (w.px C (a+b) X)):=by
   have n:=rD D.fst ((h.u.f2.c0 (a+b)).rk.trans U)
   rw[sub_sub_cancel] at n
   exact n
  have rs:w.RA (w.c0 (a+b) k) (Wv.jn Y (w.px C (a+b) X)):=by
   have n:=rD D.snd ((h.v'.f2.c0 (a+b)).rk.trans U)
   rw[sub_sub_cancel] at n
   exact n
  exact dA rr (rU (Yo V.fst (by linarith)) (by rwa[add_zero])
   o.os h.v'.rt)
 exact S.C6 ((M.p0 U).p0 Q)
structure SC.V1(w:SC ι)(X f g:ι->Complex):Prop where
 df:(w.o0 X).Dy f
 dg:(w.o0 X).Dy g
 O5:w.O f 0
 og:w.O g 0
def vK(C:ι->Pu) X Y f g h k:=(f-h)*(cv C X-cv C Y)+(g-k)*(cu C X-cu C Y)
def SC.Vrs(w:SC ι) C X Y f g h k:=∃D:ι->Complex,(w.o0 (gD X Y)).Dy D∧w.O (vK C X Y f g h k-D) (-1)
structure SC.Zh(w:SC ι)(C:ι->Pu)(X Y:ι->Complex)(F:Real->Real) (f g h k:ι->Complex):Prop where
 ed:w.Ed C X Y F
 ll:w.V1 X f g
 right:w.V1 Y h k
 d2:w.Vrs C X Y f g h k
lemma SC.V1.l0(u:w.V1 X f g)(e:v.L0 w p):v.V1 (X∘p) (f∘p) (g∘p):=⟨u.df.l0 (e.o0 X),u.dg.l0 (e.o0 X),u.O5.l0 e,u.og.l0 e⟩
lemma SC.Zh.swap(u:w.Zh C X Y F f g h k):w.Zh C Y X F h k f g:=by
 let⟨D,n,o⟩:=u.d2
 refine⟨u.ed.swap,u.right,u.ll,D,by rw[GW];exact n,?_⟩
 rw[show vK C Y X h k f g=vK C X Y f g h k by unfold vK;ring]
 exact o
abbrev SC.ro.Ul(gl:v.ro w p q C X Y F a)(u:w.Zh C X Y F f g h k):=show v.O (mY p q _) (-1) by
 let⟨D,o,n⟩:=u.d2
 apply((n.l0 gl.right).sub (n.l0 gl.ll)).c1
 filter_upwards[(let b:=gl.topE;(by
  obtain⟨s,T,g⟩:=o
  filter_upwards[b.ll.l5.e T,b.right.l5.e T,gl.L5] with i t J n
  exact g _ t _ J (Oe.2 ⟨b.a2 i,n⟩):D∘p=ᶠ[v.F] D∘q))] with i t
 simp only[mY,Fa,Pi.sub_apply] at t⊢
 rw[t]
 abel
structure SC.V5(w:SC ι)(c:Real)(f g f' g':ι->Complex):Prop where
 u:w.O1 (w.p0 c f g) c f f'
 v':w.O1 (w.p0 c f g) c g g'
lemma yQ(w:SC ι) c f g:∃F G,w.V5 c f g F G:=by
 let⟨F,h⟩:=SC.O1.mak (a:=c) (f:=f) (x:=w.p0 c f g) (DO _ _ λe=>congrArg Pf (Oe.1 e).2)
 let⟨G,H⟩:=SC.O1.mak (a:=c) (f:=g) (x:=w.p0 c f g) (DO _ _ λe=>congrArg Ps (Oe.1 e).2)
 exact⟨F,G,h,H⟩
lemma SC.V5.kn(l:w.V5 c f g f' g')(u:w.V1 X f g):(w.o0 X).Dy f'∧(w.o0 X).Dy g':=have n:=(u.df.c0 c).p0 (u.dg.c0 c);⟨l.u.kn u.df n,l.v'.kn u.dg n⟩
lemma SC.Zh.r5(u:w.Zh C X Y F f g h k)(P:0<b)(hc:0<=c) (I:c+b<=1)(Q:w.RA (w.p0 c f g) (w.px C (c+b) X)) (hy:w.RA (w.p0 c h k) (w.px C (c+b) Y)) (m:w.V5 c f g f' g'):w.RA (w.c0 (c+b) (f'+sl C X Y*g')) (Wv.jn Y (w.px C (c+b+b) X)):=by
 obtain⟨t,s,n⟩:=yQ w c h k
 obtain⟨U,V,L⟩:=Qp w C X (c+b)
 obtain⟨j,K⟩:=m.kn u.ll
 obtain⟨l,A⟩:=n.kn u.right
 have e:b<=c+b:=by linarith
 refine L.obt u.ed P e ((Q.S8 _).p0 (hy.C8 _)) (Kl u.ed j K m.v'.rt (by linarith)) (Kl u.ed l A n.v'.rt (by linarith)) (m.u.rt.add (u.ed.os.bL m.v'.rt)) (by linarith) ?_
 intro κ v p q gl T
 have S:w.p0 c f g∘p=w.p0 c f g∘q:=funext λi=>congrArg Pf (congrFun T i)
 have o:w.p0 c h k∘p=w.p0 c h k∘q:=funext λi=>congrArg Ps (congrFun T i)
 have a:=gl.l8 m.v'.rt (show c+b+-c<=c+b by linarith) (f:=f')
 have O:=gl.l8 n.v'.rt (show c+b+-c<=c+b by linarith) (f:=t)
 rw[←sub_zero (mY p q (f'+sl C X Y*g')-mY p q (t+sl C X Y*s))]
 refine(a.d2 O).TR ?_
 apply(by
  obtain⟨d,E⟩:=gl.topE.p9 gl.f0
  obtain⟨B,M⟩:=gl.topE.p9 gl.L8
  have o:=((gl.Ul u).mono (neg_le_neg I)).add (((E.d2 M).t3 ((u.ll.O5.sub u.right.O5).l0 gl.right)).add ((d.d2 B).t3 ((u.ll.og.sub u.right.og).l0 gl.right)))
  apply(o.qB (u.ed.iv.l0 gl.ll)).c1
  filter_upwards[(u.ed.iv.l0 gl.ll).ne] with i G
  simp only[mY,vK,sl,Fa,Pi.mul_apply,Pi.div_apply,Pi.add_apply,Pi.sub_apply] at G⊢
  field_simp
  ring:v.O ((mY p q f+sl C X Y∘p*mY p q g)-(mY p q h+sl C X Y∘p*mY p q k)) (-(c+b))).c1
 filter_upwards[m.u.m3 gl.topE S,m.v'.m3 gl.topE S,n.u.m3 gl.topE o,n.v'.m3 gl.topE o] with i B D J M
 simp only[Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.zero_apply,B,D,J,M,sub_zero]
abbrev SC.Th.Ao(u:w.Th C X Y Z F):=u.swap.r4.e3
lemma SC.Th.Tr(u:w.Th C X Y Z F):w.I (sl C X Y-sl C X Z) 0:=by
 have T:=u.e3.iv.mul u.Ao.iv
 rw[zero_add] at T
 apply(u.AE.neg.qB (u.e3.ov.t3 u.Ao.ov) T).c1
 filter_upwards[u.e3.iv.ne,u.Ao.iv.ne] with i h J
 simp at h J⊢
 field_simp
 ring
lemma Jn(n:w.RA (w.c0 a (f+l*g)) x) (o:w.RA (w.c0 a (f+k*g)) x)(B:w.RA (w.c0 a l) x) (J:w.RA (w.c0 a k) x)(h:w.O l 0)(p:w.O k 0) (H:w.O g 0)(i:w.I (l-k) 0):w.RA (w.p0 a f g) x:=by
 have T:=rD n o
 rw[show f+l*g-(f+k*g)=g*(l-k) by ring] at T
 have D:=rK T (rD B J) i H (h.sub p)
 have u:=rD n (RM B D h H)
 rw[add_sub_cancel_right] at u
 exact u.p0 D
lemma SC.Th.U6(u:w.Th C X Y Z F)(e:w.V1 X f g)(V:0<=a)(J:a<=b) (n:w.RA (w.c0 a (f+sl C X Y*g)) (Wv.jn Y (w.px C b X))) (o:w.RA (w.c0 a (f+sl C X Z*g)) (Wv.jn Z (w.px C b X))):w.RA (w.p0 a f g) (w.px C b X):=by
 let R:=Wv.jn (Wv.jn Y Z) (w.px C b X)
 have M:=LR w (Wv.jn Y Z) (w.px C b X)
 have T:=rR w (Wv.jn Y Z) (w.px C b X)
 have O:=M.fst.p0 T
 have S:=M.snd.p0 T
 have B:=((u.e3.ZD J).trans O).fst
 have D:=((u.Ao.ZD J).trans S).fst
 have s:=Jn (n.trans O) (o.trans S) B D u.e3.os u.Ao.os e.og u.Tr
 let x:=w.p0 a f g;let y:=w.px C b X;let c:=u.r4.jn;let j:=u.e3.ll.hi;let d:=u.e3.ll.pN.px b X;let K:=(u.e3.ll.s3 b (V.t J)).hi;obtain⟨b,B⟩:=K.s3
 have u:=(B.hi.o0 (Wv.jn Y Z)).a6 s.To
 have T:w.Hi (Wv.jn y x) 0 b:=pH λt D=>(c.ZW j (d.p0 (((e.df.c0 a).rk).p0 (e.dg.c0 a).rk)) D).le u
 have n:=T.RZ B.lo
 rw[sub_self,sub_self] at n
 exact n
lemma SC.Zh.U2(u:w.Zh C X Y F f g h k)(M:0<b)(E:0<=c)
  (D:c+b<=1)(V:w.RA (w.p0 c f g) (w.px C (c+b) X))
  (P:w.RA (w.p0 c h k) (w.px C (c+b) Y)):w.RA (w.p0 (c+b) f g) (w.px C (c+b+b) X):=by
 let⟨κ,v,p,q,gl,B,t,_⟩:=u.ed.T8
 let a:=V;have s:w.RA (w.c0 (c+b) (f+sl C X Y*g)) (Wv.jn Y (w.px C (c+b+b) X)):=by
  obtain⟨U,V,m⟩:=yQ w c f g
  have o:=u.r5 M E D a P m
  have n:=pQ w (cu C X) (cv C X) (show c+b<=c+b+b by linarith)
  have j:=(u.ed.rys (c+b)).trans
   ((n.C8 Y).p0 ((u.ed.ll.pN.px (c+b) Y).S8 _))
  have B:=(a.trans n).C8 Y
  have T:=(m.u.f2.c0 (c+b)).rk.trans B
  have K:=(m.v'.f2.c0 (c+b)).rk.trans B
  have S:=u.ll.og.sub (m.v'.rt.mono (by linarith))
  have O:=dA o (dA T (RM j K u.ed.os S))
  rwa[show U+sl C X Y*V+(f-U+sl C X Y*(g-V))=f+sl C X Y*g by ring] at O
 have n:=s.l0 gl.ll
 have o:=s.l0 gl.right
 change v.RA _ (Wv.jn (Y∘p) (w.px C (c+b+b) X∘p)) at n
 change v.RA _ (Wv.jn (Y∘q) (w.px C (c+b+b) X∘q)) at o
 rw[←gl.ll.px,←gl.ll.c0] at n
 rw[←gl.right.px,←gl.right.c0] at o
 have S:v.RA (v.c0 (c+b) (f∘p+sl (C∘p) (X∘p) (Y∘q)*(g∘p)))
   (Wv.jn (Y∘q) (v.px (C∘p) (c+b+b) (X∘p))):=by
  rw[B,u.ed.ll.pN.f2.eq gl]
  refine SC.RA.trans (SC.O.rk ?_) o
  apply(Oz v _).c1
  filter_upwards[gl.f2 u.ll.df B,gl.f2 u.ll.dg B] with i L J
  simp only[sl,cu,cv,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.div_apply,Fa,Pi.zero_apply] at L J⊢
  rw[L,J,sub_self]
 have T:=t.U6 (u.ll.l0 gl.ll) (by linarith) (by linarith) n S
 rw[gl.ll.p0,gl.ll.px] at T
 exact SC.Hi.d6 T (gl.ll.o0 _)
lemma SC.Zh.I6(u:w.Zh C X Y F f g h k)(B:0<b)(n:Nat)(o:n*b<=1):w.RA (w.p0 (n*b) f g) (w.px C (n*b+b) X)∧w.RA (w.p0 (n*b) h k) (w.px C (n*b+b) Y):=by
 induction n with
 |zero=>
  rw[cz,zero_mul,zero_add]
  exact⟨((oZ u.ll.O5).zb (oZ u.ll.og)).o0 _,((oZ u.right.O5).zb (oZ u.right.og)).o0 _⟩
 |succ n ih=>
  rw[NU,add_mul,one_mul] at o⊢
  let⟨D,J⟩:=ih (by linarith)
  exact⟨u.U2 B (by bound) o D J,u.swap.U2 B (by positivity) o J D⟩
lemma SC.Zh.smt(u:w.Zh C X Y F f g h k)(S:0<=a)(E:a<=1):w.RA (w.p0 a f g) (w.px C a X):=by
 rcases S.eq_or_lt with D|D
 ·subst a
  exact((oZ u.ll.O5).zb (oZ u.ll.og)).o0 _
 apply pH
 intro t s
 by_contra! B
 obtain⟨n,M⟩:=exists_nat_gt (4*a/t)
 have o:0<(n:Real):=lt_trans (by positivity) M
 let b:=a/n
 have T:0<b:=div_pos D o
 have V:b<t/4:=(div_lt_div_iff₀ o (by norm_num:(0:Real)<4)).2 (by linarith only[(div_lt_iff₀ B).1 M])
 have O:(n:Real)*b=a:=mul_div_cancel₀ _ o.ne'
 have J:=(u.I6 T n (O.le.trans E)).1
 rw[O] at J
 have j:=UX w (cu C X) (cv C X) (show a<=a+b by linarith)
 exact(show 4*(a+b-a)<t by linarith).ng (s.le (j.uz (J.o0 _)))
abbrev SC.V8(w:SC ι) C a X Y f g h k:=w.p0 a (cd C X Y) (vK C X Y f g h k)
lemma SC.Zh.V7(u:w.Zh C X Y F f g h k)(n:0<=a)(o:a<=1):w.SZ (w.V8 C a X Y f g h k) 0 (F a/2):=by
 refine⟨(u.ed.Ki n).lo.uz (LR _ _ _),?_⟩
 let T:=u.ed.ll.pN
 exact u.ed.rH.vO (T.px a X) (T.px a Y) (u.ed.ll.s3 a n).hi (u.ed.right.s3 a n).hi ((T.bD u.ed.rH a).p0 (by
   obtain⟨D,n,B⟩:=u.d2
   exact(B.mono (neg_le_neg o)).rk.trans (n.c0 _).rk)) (let b:=o;by
   have o:=LR w (w.px C a X) (w.px C a Y)
   have B:=rR w (w.px C a X) (w.px C a Y)
   have T:=(u.smt n b).trans o
   have J:=(u.swap.smt n b).trans B
   exact(u.ed.Zo.b5 n).p0 (dA (RM (rD T.fst J.fst) (rD o.snd B.snd) (u.ll.O5.sub u.right.O5) u.ed.ov) (RM (rD T.snd J.snd) (rD o.fst B.fst) (u.ll.og.sub u.right.og) u.ed.ou)))
lemma SC.Zh.FIN(u:w.Zh C X Y F f g h k)(n:0<=a)(B:0<=b)(o:a+b<=1):(w.o0 (Wv.jn Y (w.px C a X))).Hi (w.V8 C (a+b) X Y f g h k) 0 (F b/2):=by
 let v:=(u.V7 (add_nonneg n B) o).hi.a4 (u.ed.Ki n).lo ((Hf _ _ (by linarith:a<=a+b)).S8 _)
 rw[u.ed.add n B,show(F a+F b)/2-F a/2=F b/2 by ring] at v
 exact v.C6 (u.ed.bY n).ofv
end
end
end
section
open TrivSqZeroExt
variable{p q:κ->ι}
variable{f g h k l m u:ι->Jt}{t₀ H:Real}
structure SC.Axs(w:SC ι)(a H:Real)(f g:ι->Jt):Prop where
 x:w.Hi (w.ob a f) 0 H
 y:w.Hi (w.ob a g) 0 H
 f4:w.Lo (Wv.jn (w.ob a f) (w.ob a g)) 0 (H+H)
def SC.Gd(w:SC ι) a H f g k:=w.Hi (w.ob a (f+k*g)) 0 H
lemma SC.Gd.ll(e:w.Gd a H f g k)(c:v.pE w p q):v.Gd a H (f∘p) (g∘p) (k∘p):=SC.Hi.ob (f:=f+k*g) e c.ll
lemma SC.Gd.right(e:w.Gd a H f g k)(c:v.pE w p q) (C:w.CV k)(E:w.ob a g∘p=w.ob a g∘q):v.Gd a H (f∘q) (g∘p) (k∘p):=by
 have n:=SC.Hi.ob e c.right
 apply n.uz
 apply SC.O.ob
 apply((C.rt.l0 c.ll).bL (c.ob E)).c1
 filter_upwards[c.sJ C.f2] with i h
 simp only[Fa,Pi.mul_apply,Pi.sub_apply,Pi.add_apply] at h⊢
 rw[h];ring
lemma scn(L:(w.o0 (Wv.jn (w.ob a f) (w.ob a g))).Lo (w.ob a h) 0 H) (K:w.CV k)(U:w.CV u)(e:w.Hi (w.ob a (f-k*h)) 0 H) (E:w.Gd a H h g u):w.Gd a H f g (k*u):=by
 let p:=e.p0 E
 rw[zero_add] at p
 refine Hd p ?_ ((Ja (LR _ _ _) ((K.mul U).rk (rR _ _ _)))) L ?_
 ·let n:=Ja (f:=(f-k*h)) (g:=k*(h+u*g)) (a:=a) (LR w _ _) (K.rk (rR w _ _))
  rw[show f-k*h+k*(h+u*g)=f+k*u*g by ring] at n
  exact n
 ·have n:=dB ((rR w (w.ob a (f-k*h)) (w.ob a (h+u*g))).C8 (Wv.jn (w.ob a f) (w.ob a g))) (U.rk ((rR w _ _).S8 _))
  rwa[add_sub_cancel_right] at n
lemma SC.Axs.f6(G:w.Axs a H f g)(K:w.CV k)(M:w.CV m) (C:w.CV u)(im:w.I (bC m) 0)(eJ:w.Gd a H f g (k*m)) (eK:w.Gd a H f g m)(e₃:w.Gd a H f g u):w.Gd a H f g (k*u):=by
 obtain⟨κ,v,p,q,gl,J,L⟩:=dR (by simpa only[sub_zero,add_sub_cancel_right] using G.f4.swap.RZ G.y)
 have A:=G.f4.l0 gl.ll
 change v.Lo _ 0 (H+H) at A
 have n:=L.lV gl.ll (Wv.jn (w.ob a f) (w.ob a g))
 change(v.o0 (Wv.jn (w.ob a f∘p) (w.ob a g∘p))).Lo (w.ob a f∘q) 0 H at n
 have B:=(let b:=w.ob a f∘p;let c:=w.ob a g∘p;let d:=w.ob a f∘q;show(v.o0 (Wv.jn b d)).Lo c 0 H by
  have o:=(A.C2 n).uz (((LR v b d).S8 c|>.p0 (rR _ _ _)).p0 ((rR v b d).S8 c))
  have T:=o.RZ ((G.x.l0 gl.ll).p0 (G.x.l0 gl.right))
  simpa only[add_zero,sub_zero,show H+H+H-(H+H)=H by ring] using T)
 rw[←gl.ll.ob,←gl.right.ob,←gl.ll.ob] at B n
 have D:=(let b:=f∘p;let c:=g∘p;let d:=f∘q;let e:=k∘p;let i:=m∘p;let j:=K.l0 gl.ll;show v.Hi (v.ob a (b-e*d)) 0 H by
  have t:=SC.Hi.p0 (eJ.ll gl) (eK.right gl M J)
  rw[zero_add] at t
  refine Hd t ?_ (dB (LR _ _ _) (j.rk (rR _ _ _))) B ?_
  ·have n:=dB (f:=(b+e*i*c)) (g:=e*(d+i*c)) (a:=a) (LR v _ _) (j.rk (rR v _ _))
   rw[show b+e*i*c-e*(d+i*c)=b-e*d by ring] at n
   exact n
  ·apply(M.l0 gl.ll).r8 (im.l0 gl.ll)
   have n:=dB ((rR v (v.ob a (b+e*i*c)) (v.ob a (d+i*c))).C8 (Wv.jn (v.ob a b) (v.ob a d))) ((rR v (v.ob a b) (v.ob a d)).S8 (Wv.jn (v.ob a (b+e*i*c)) (v.ob a (d+i*c))))
   rwa[add_sub_cancel_left] at n)
 have o:=scn n (K.l0 gl.ll) (C.l0 gl.ll) D (e₃.right gl C J)
 change v.Hi (v.ob a ((f+(k*u)*g)∘p)) _ _ at o
 rw[gl.ll.ob] at o
 exact o.d6 gl.ll
structure SC.PL(w:SC ι)(a H:Real)(f g:ι->Jt):Prop extends w.Axs a H f g where
 sum:w.Hi (w.ob a (f+g)) 0 H
structure SC.Ok(w:SC ι)(a H:Real)(f g k:ι->Jt):Prop extends w.CV k where
 s6:w.Gd a H f g k
lemma SC.Gd.c1(h:w.Gd a H f g k)(e:k=ᶠ[w.F] l):w.Gd a H f g l:=by
 apply SC.Hi.uz h
 exact(UU (EventuallyEq.rfl (f:=f).add (e.mul (EventuallyEq.rfl (f:=g)))) _).2
lemma SC.PL.o2(h:w.PL a H f g):w.Ok a H f g 1:=by
 refine⟨SC.CV.c2 _ 1,?_⟩
 rw[SC.Gd,one_mul]
 exact h.sum
lemma SC.PL.zero(h:w.PL a H f g):w.Ok a H f g 0:=by
 refine⟨SC.CV.c2 _ 0,?_⟩
 rw[SC.Gd,zero_mul,add_zero]
 exact h.x
lemma Ij(w:SC ι):w.I (bC 1) 0:=IJ (Eventually.of_forall λ_=>by simp)
lemma SC.Ok.mul(K:w.Ok a H f g k)(L:w.Ok a H f g l)(h:w.PL a H f g):w.Ok a H f g (k*l):=by
 exact⟨K.toCV.mul L.toCV,h.toAxs.f6 K.toCV h.o2.toCV L.toCV (Ij _) (by rw[mul_one];exact K.s6) h.o2.s6 L.s6⟩
lemma SC.Ok.i2(K:w.Ok a H f g k)(i:w.I (bC k) 0)(h:w.PL a H f g):w.Ok a H f g k⁻¹:=by
 have c:=K.toCV.i2 i
 refine⟨c,?_⟩
 have n:w.Gd a H f g (k⁻¹*k):=by
  rw[mul_comm]
  exact h.o2.s6.c1 i.jM.symm
 simpa[mul_one] using h.toAxs.f6 c K.toCV h.o2.toCV i n K.s6 h.o2.s6
lemma SC.PL.o1(h:w.PL a H f g):w.PL a H (f+g) (-g):=by
 refine⟨⟨h.sum,h.y.uz (Vb (Sf _ _)),h.f4.uz ?_⟩,?_⟩
 ·have n:=Ja (a:=a) (f:=f+g) (g:=-g) (LR w _ _) (rR w _ _)
  rw[add_neg_cancel_right] at n
  let G:=Vb (rR w (w.ob a (f+g)) (w.ob a (-g)))
  rw[neg_neg] at G
  exact n.p0 G
 ·rw[add_neg_cancel_right];exact h.x
lemma SC.Ok.o1(K:w.Ok a H f g k):w.Ok a H (f+g) (-g) (1-k):=by
 refine⟨(SC.CV.c2 w 1).sub K.toCV,?_⟩
 rw[SC.Gd,show f+g+(1-k)*(-g)=f+k*g by ring]
 exact K.s6
lemma SC.Ok.b7(K:w.Ok a H (f+g) (-g) k):w.Ok a H f g (1-k):=have n:=K.o1;by rwa[neg_neg,add_neg_cancel_right] at n
lemma SC.Ok.sign(K:w.Ok a H f g k)(i:w.I (bC k) 0)(p:w.I (bC (1-k)) 0) (h:w.PL a H f g):w.Ok a H f g (-1):=by
 have n:=(by
  have n:=h.o1.f6 (h.o2.toCV.add K.toCV) K.o1.toCV h.o1.o2.toCV p (by rw[show(1+k)*(1-k)=1-k*k by ring];exact(K.mul K h).o1.s6) K.o1.s6 h.o1.o2.s6
  rw[mul_one] at n
  have F:w.Ok a H (f+g) (-g) (1+k):=⟨h.o2.toCV.add K.toCV,n⟩
  have G:=F.b7
  rwa[show 1-(1+k)=-k by ring] at G:w.Ok a H f g (-k)).mul (K.i2 i h) h
 refine⟨h.o2.toCV.neg,n.s6.c1 ?_⟩
 rw[neg_mul]
 exact i.jM.neg
structure SC.RH(w:SC ι)(a H:Real)(f g:ι->Jt):Prop extends w.PL a H f g where
 sign:w.Ok a H f g (-1)
 ZS:w.Ok a H (f+g) (-g) (-1)
abbrev SC.RH.T4(h:w.RH a H f g):=by
 let n:=h.ZS.b7
 rwa[show(1:ι->Jt)- -1=2 by ring] at n
lemma SC.Ok.neg(K:w.Ok a H f g k)(h:w.RH a H f g):w.Ok a H f g (-k):=by simpa[neg_one_mul] using h.sign.mul K h.toPL
lemma Iw(w:SC ι):w.I (bC 2) 0:=by
 apply IJ
 apply Eventually.of_forall
 intro i
 rw[Rzr,show(2:ι->Jt)=1+1 by ring,bB,ZQ]
 change(1:Real)<=‖(1:Complex)+1‖
 rw[←Cf,←CA,Cr,Re]
 norm_num
lemma SC.Ok.step(K:w.Ok a H f g k)(h:w.RH a H f g):w.Ok a H f g (1+k):=by
 let n:=(h.ZS.mul ((h.T4.mul K h.toPL).neg h).o1 h.o1).b7
 rw[show 1- -1*(1- -(2*k))=(1+k)*2 by ring] at n
 let o:=n.mul (h.T4.i2 (Iw _) h.toPL) h.toPL
 refine⟨h.o2.toCV.add K.toCV,o.s6.c1 ?_⟩
 rw[mul_assoc]
 exact(Iw w).jM.m λi e=>by rw[Pi.mul_apply,e,Pi.one_apply,mul_one]
lemma SC.Ok.ZI(K:w.Ok a H f g k)(L:w.Ok a H f g l) (ik:w.I (bC k) 0)(h:w.RH a H f g):w.Ok a H f g (k+l):=by
 have n:=K.mul ((L.mul (K.i2 ik h.toPL) h.toPL).step h) h.toPL
 refine⟨K.toCV.add L.toCV,n.s6.c1 ?_⟩
 rw[show k*(1+l*k⁻¹)=k+l*(k*k⁻¹) by ring]
 exact ik.jM.m λi e=>by
  simp at e⊢
  rw[e,mul_one]
lemma SC.Ok.add(K:w.Ok a H f g k)(L:w.Ok a H f g l)(h:w.RH a H f g):w.Ok a H f g (k+l):=by
 rcases(by
  rcases bo w (bC k) 0 with⟨t,T,n⟩|hu
  ·right
   apply(Ij w).a7 _ T
   simpa[bB] using n.neg
  ·exact Or.inl hu:w.I (bC k) 0∨w.I (bC (1+k)) 0) with e|e
 ·exact K.ZI L e h
 ·have n:=((((K.step h).ZI L e h).neg h).step h).neg h
  rwa[show-(1+-(1+k+l))=k+l by ring] at n
lemma SC.Ok.sub(K:w.Ok a H f g k)(L:w.Ok a H f g l)(h:w.RH a H f g):w.Ok a H f g (k-l):=by rw[sub_eq_add_neg];exact K.add (L.neg h) h
end
section
variable{p q:κ->ι}{f g h k l m:ι->Complex}{H t₀:Real}
lemma rdr(h:w.O (f+k*g) (-a))(F:w.RA (w.c0 a f) x) (G:w.RA (w.c0 a g) x)(o:w.O f 0)(H:w.I g 0):w.RA (w.c0 a k) x:=by
 refine rY (Uv (RX F) G o.neg H) ?_
 apply SC.O.c9 _ H
 apply h.neg.c1
 filter_upwards[H.ne] with i p
 simp only[Pi.mul_apply,Pi.sub_apply,Pi.div_apply,Pi.neg_apply,Pi.add_apply,sub_mul,div_mul_cancel₀ _ p]
 abel
lemma slp(h:w.O (f+k*g) (-a))(A:0<a)(o:w.O k 0) (e:w.I f 0∨w.I g 0):w.I g 0:=by
 rcases e with u|u
 ·rcases bo w g 0 with⟨b,B,G⟩|hu
  ·let n:=(h.mono (le_max_left (-a) b)).sub
    ((o.bL G).mono (le_max_right (-a) b))
   rw[add_sub_cancel_right] at n
   exact False.elim ((max_lt (neg_lt_zero.2 A) B).ng (u.le n))
  ·exact hu
 ·exact u
lemma SC.HJ.dsp(gl:v.HJ w p q x y z H)(K:(w.o0 x).Dy k) (e:(w.o0 y).Dy (w.c0 a (f+k*g))):v.O ((f∘p-f∘q)+k∘p*(g∘p-g∘q)) (-a):=by
 let n:=gl.topE.f2 e gl.vZ
 rw[←gl.ll.c0,←gl.right.c0] at n
 apply(Br n).c1
 filter_upwards[gl.topE.f2 K gl.pA] with i h
 simp only[Fa,Pi.add_apply,Pi.sub_apply,Pi.mul_apply] at h⊢
 rw[h]
 ring
structure SC.PG(w:SC ι)(x:ι->α)(y:ι->β)(z:ι->γ) (f g k:ι->Complex)(a H:Real):Prop where
 pos:0<a
 fb:w.O f 0
 gb:w.O g 0
 kb:w.O k 0
 f2:(w.o0 x).Dy k
 res:(w.o0 y).Dy (w.c0 a (f+k*g))
 lnk:w.RA (w.p0 a f g) z
 t5:w.Hi z 0 (H+H)
 m0:(w.o0 x).Lo z 0 (H+H)
 s6:(w.o0 x).Hi y 0 H
 gw:∀r>0,∃t b,0<t∧t<=r∧b<H∧(w.o0 (Wv.jn x (Wv.jn y (w.p0 t f g)))).Hi z 0 b
abbrev SC.PG.d8(e:w.PG x y z f g k a H)(gl:v.HJ w p q x y z H):=show v.RA (w.c0 a k∘p) _ by
 let T:=e.lnk.l0 gl.ll
 let t:=e.lnk.l0 gl.right
 rw[←gl.ll.p0] at T
 rw[←gl.right.p0] at t
 rw[←gl.ll.c0]
 exact rdr (gl.dsp e.f2 e.res) (rD (T.fst.S8 _) (t.fst.C8 _)) (rD (T.snd.S8 _) (t.snd.C8 _)) ((e.fb.l0 gl.ll).sub (e.fb.l0 gl.right)) (slp (gl.dsp e.f2 e.res) e.pos (e.kb.l0 gl.ll) (gl.Gp e.gw))
lemma direction(e:w.PG x y z f g k a H):w.Hi (w.c0 a k) 0 H:=by
 obtain⟨T,v,p,q,gl⟩:∃(T:Type)(v:SC T)(p q:T->ι),v.HJ w p q x y z H:=by
  have t:=e.m0.HI e.s6
  rw[sub_zero,add_sub_cancel_right,←oj] at t
  obtain⟨T,v,p,q,gl,n,o⟩:=dR t
  exact⟨T,v,p,q,gl,funext (λi=>congrArg Pf (congrFun n i)),funext (λi=>congrArg Ps (congrFun n i)),o⟩
 let b:=w.c0 a k;have L:=(e.m0.C6 ((e.f2.c0 a).rk)).l0 (gl.ll.o0 b)
 have n:=gl.h0.lV gl.ll (Wv.jn b z)
 change(v.o0 _).Lo _ _ _ at n
 rw[oj] at n
 have S:=L.C2 n
 have s:=(e.t5.l0 gl.ll).p0 (e.t5.l0 gl.right)
 have o:=s.Hd S (e.d8 gl)
 rw[zero_add,sub_zero,show H+H+(H+H)-(H+H+H)=H by ring] at o
 exact o.d6 gl.ll
lemma bg(h:w.Hi y 0 H)(Y:w.RA x y)(X:w.Lo x 0 b):(w.o0 x).Hi y 0 (H-b):=by
 have n:=(h.a6 Y).swap.RZ X
 rwa[sub_zero] at n
lemma kY(X:w.Hi x 0 H)(Y:w.Hi y 0 H):w.Hi (Wv.jn x y) 0 (H+H):=by simpa[zero_add] using X.p0 Y
lemma axs(A:0<a)(O5:w.O f 0)(og:w.O g 0)(ok:w.O k 0) (K:(w.o0 x).Dy k)(Y:(w.o0 y).Dy (w.c0 a (f+k*g))) (Z:w.iK (w.p0 a f g) z)(J:w.Hi (w.c0 a g) 0 H) (M:w.Hi z 0 (H+H))(L:(w.o0 x).Lo z 0 (H+H)) (h:(w.o0 x).Hi y 0 H)(u:∀b,0<b->b<=a-> ∃c>0,w.Lo (w.c0 b g) 0 c):w.PG x y z f g k a H:=by
 refine⟨A,O5,og,ok,K,Y,Z.1,M,L,h,?_⟩
 intro r o
 have B:=lt_min o A
 obtain⟨c,hc,n⟩:=u _ B (min_le_right _ _)
 exact⟨_,H-c,B,min_le_left _ _,by linarith,(let d:=min r a;let e:=Z.2;let i:=n;by
   let Z:=Wv.jn x (Wv.jn y (w.p0 d f g))
   have o:w.RA z (Wv.jn Z (w.c0 a g)):=((show w.RA z (Wv.jn (Wv.jn x y) (w.c0 a g)) by
     let Z:=Wv.jn (Wv.jn x y) (w.c0 a g)
     have n:w.RA (w.c0 a g) Z:=rR _ _ _
     have o:w.RA (w.c0 a k) Z:=(K.c0 a).rk.trans ((LR _ _ _).S8 _)
     have u:=rD ((Y.rk.C8 x).S8 (w.c0 a g)) (RM o n ok og)
     rw[add_sub_cancel_right] at u
     exact e.trans (u.p0 n))).trans ((((LR w x _).p0 ((LR w y _).C8 x)).S8 _).p0 (rR _ _ _))
   have n:=(bg J (Hf w g (min_le_right _ _)) i).C6 (((rR w (w.c0 d f) (w.c0 d g)).C8 y).C8 x)
   exact n.uz o.To)⟩
end
section
open TrivSqZeroExt
variable{p q:κ->ι}
variable{f g h k l m u:ι->Jt}{t₀ H:Real}
lemma Kv{u v}(V:(w.o0 x).Dy v)(P:w.I v (b-a)) (h:w.RA (w.c0 a (v*u)) x):w.RA (w.c0 b u) x:=by
 apply SC.RA.trans (y:=Wv.jn x _) _ ((Sf _ _).p0 h)
 apply dT
 intro κ l p q c e
 let o:x∘p=x∘q:=funext λ_=>congrArg Pf (congrFun e _)
 have A:l.O ((u∘p-u∘q)*(v∘p)) (-a):=by
  apply(c.eq (funext λ_=>congrArg Ps (congrFun e _))).c1
  filter_upwards[c.f2 V o] with i H
  simp only[Fa,Pi.sub_apply,Pi.mul_apply] at H⊢
  rw[H];ring
 let g:=A.d9 (P.l0 c.ll)
 rwa[show-a-(b-a)=-b by ring] at g
abbrev G3(L:(w.o0 (w.c0 a (bC f))).Lo (w.c0 a (bC g)) 0 H) (Y:w.Hi (w.c0 a (bC g)) 0 H)(J:w.Hi (w.ob a f) 0 H) (X:w.Lo (w.c0 a (bC f)) 0 H)(e:b<=a) (M:w.Lo (w.c0 b (bC g)) 0 c):=show(w.o0 _).Lo _ 0 c by
 let D:=bg J (LR _ _ _) X
 rw[sub_self] at D
 let S:=L.C6 D
 apply pV
 intro t T
 let o:=(bg Y (Hf w _ e) M).C6 (rR w (w.ob a f) _)
 rw[oj] at o
 let n:=o.wO T
 rw[zero_add] at n
 linarith[S.le n]
section
variable{S:ι->Finset Jt}{T:κ->Finset Jt}
inductive SC.E0 (w:SC ι)(S:ι->Finset Jt):(ι->Jt)->Prop | Mw {k:ι->Jt}(h:∀ᶠ i in w.F,k i∈S i):E0 w S k | zero:E0 w S 0 | o2:E0 w S 1 | add{k l:ι->Jt}:E0 w S k->E0 w S l->E0 w S (k+l) | sub {k l:ι->Jt}:E0 w S k->E0 w S l->E0 w S (k-l) | mul {k l:ι->Jt}:E0 w S k->E0 w S l->E0 w S (k*l) | i2 {k:ι->Jt}:E0 w S k->w.I (bC k) 0->E0 w S k⁻¹ | yB {k l:ι->Jt}:E0 w S k->k=ᶠ[w.F] l->E0 w S l
lemma SC.E0.l0(e:w.E0 S k)(h:v.L0 w p):v.E0 (S∘p) (k∘p):=by
 induction e with
 |Mw e=>exact .Mw (h.l5.e e)
 |o2=>exact .o2
 |zero=>exact .zero
 |add _ _ h g=>exact h.add g
 |sub _ _ h g=>exact h.sub g
 |mul _ _ h g=>exact h.mul g
 |i2 _ e g=>exact g.i2 (e.l0 h)
 |yB _ e g=>exact g.yB (h.l5.e e)
lemma SC.E0.ok(e:w.E0 S k)(h:v.L0 w p){f g} (m:(v.o0 p).RH a H f g) (n:∀l,(∀ᶠ i in w.F,l i∈S i)->(v.o0 p).Ok a H f g (l∘p)):(v.o0 p).Ok a H f g (k∘p):=by induction e with
 |Mw e=>exact n _ e
 |o2=>exact m.o2
 |zero=>exact m.zero
 |add _ _ u v=>exact u.add v m
 |sub _ _ u v=>exact u.sub v m
 |mul _ _ u v=>exact u.mul v m.toPL
 |i2 _ e u=>exact u.i2 ((e.l0 h).o0 p) m.toPL
 |@yB k l _ e u=>exact⟨⟨DO _ _ (λg=>congrArg l (Oe.1 g).2),u.rt.c1 (h.l5.e e)⟩,u.s6.c1 (h.l5.e e)⟩
lemma SC.E0.T4(w:SC ι) S:w.E0 S 2:=by rw[show(2:ι->Jt)=1+1 by ring];exact .add .o2 .o2
lemma SC.E0.neg(e:w.E0 S k):w.E0 S (-k):=by simpa[zero_sub] using SC.E0.sub .zero e
lemma SC.E0.N5(w:SC ι) S(m:Nat):w.E0 S (λ_=>(m:Jt)):=by induction m with
 |zero=>simp[cz];exact .zero
 |succ m ih=>exact(ih.add .o2).yB (Eventually.of_forall λ_=>(NU (R:=Jt) m).s)
lemma SC.E0.int(w:SC ι) S(m:ℤ):w.E0 S (λ_=>(m:Jt)):=by cases m with
 |ofNat m=>simpa using N5 w S m
 |negSucc m=>exact(N5 w S (m+1)).neg.yB (Eventually.of_forall λ_=>by simp)
lemma SC.O.d6{E}[Norm E]{k:ι->E}(e:v.O (k∘p) a) (gl:v.L0 w p):w.O k a:=by
 intro r n
 apply gl.e8.1
 filter_upwards[e r n] with i h
 rwa[gl.R] at h
lemma xo(h:w.Lo (Wv.jn x y) 0 (H+H))(Y:w.Hi y 0 H):w.Lo x 0 H:=by simpa[add_sub_cancel_right] using(h.swap.RZ Y).F5
section
variable{A:Real}
structure SC.jS(w:SC ι)(x:ι->α)(f g:ι->Jt)(d A:Real):Prop where
 dim:0<d
 pos:0<A
 fb:w.O f 0
 gb:w.O g 0
 u:∀a,0<a->a<=A->w.Hi (w.c0 a (bC f)) 0 (d*a)
 v:∀a,0<a->a<=A->w.Hi (w.c0 a (bC g)) 0 (d*a)
 jn:∀a,0<a->a<=A->(w.o0 x).Lo (w.p0 a (bC f) (bC g)) 0 (d*a+d*a)
 YA:∀a,0<a->a<=A->(w.o0 x).RH a (d*a) f g
def SC.Wt(w:SC ι)(d A:Real)(k:ι->Jt):=∀a,0<a->a<=A->w.Hi (w.c0 a (bC k)) 0 (d*a)∧(w.O (bC k) (-a)->w.O k (-a))
lemma SC.jS.wN(h:w.jS x f g d A)
  (e:∀a,0<a->a<=A->(w.o0 x).Ok a (d*a) f g k):w.Wt d A k:=by
 intro r B n
 let S:=e r B n
 let G:=h.jn r B n
 have Y:=(h.v r B n).o0 x
 have L:=xo G Y
 have J:((w.o0 x).o0 (w.c0 r (bC f))).Lo (w.c0 r (bC g)) 0 (d*r):=by simpa using G.RZ ((h.u r B n).o0 x)
 let s (b:Real)(D:0<b)(o:b<=r):(w.o0 x).Lo _ 0 (d*b):=xo (h.jn b D (o.t n)).swap ((h.u b D (o.t n)).o0 x)
 constructor
 ·have C:(w.o0 x).Dy (bC k):=S.f2.map fst
  exact direction (axs B h.fb.b0 h.gb.b0 S.rt.b0 C (va _ _)
   ⟨Sf _ _,Sf _ _⟩ (h.v r B n) (kY (h.u r B n) (h.v r B n)) G (SC.Hi.f0 S.s6) (λb D o=>⟨_,mul_pos h.dim D,(s b D o).F5⟩))
 ·exact(let c:=w.o0 x;let i:=r;let K:=S;let j:=B;let l:=L;let m:∀r,0<r->r<=i->∃t>0,(c.o0 (c.ob i f)).Lo (c.c0 r (bC g)) 0 t:=(λb D o=>⟨_,mul_pos h.dim D,G3 J Y (h.YA r B n).x L o (s b D o)⟩);λe=>by
  refine Oj e ?_
  intro r o
  by_contra T
  let b:=min (r+i) i
  have B:0<b:=lt_min (by linarith) j
  have E:c.I (d4 k) (b-i):=by
   refine(IJ (a:=r) ((a9 T).m λ_ e=>(not_le.1 e).le)).mono ?_
   dsimp [b]
   linarith only[min_le_left (r+i) i]
  obtain⟨t,T,L⟩:=m b B (min_le_right _ _)
  apply T.ng
  apply L.le
  exact Kv ((K.f2.map snd).o0 _) E (by
   let z:=c.ob i (f+k*g)
   have o:c.O (bC (f+k*g)-bC f) (-i):=by
    rw[bB,bA,add_sub_cancel_left]
    exact e.t3 h.gb.b0
   have j:c.RA (c.c0 i (bC f)) z:=o.f1.rk.trans (LR _ _ _)
   have S:c.RA z (c.ob i f):=by
    have m:=bg K.s6 j l
    rw[sub_self] at m
    exact m.C6 (LR _ _ _)
   have m:=rD S.snd (rR c (c.c0 i (bC f)) (c.c0 i (d4 f)))
   change c.RA (c.c0 i (d4 (f+k*g)-d4 f)) (c.ob i f) at m
   apply rY m
   rw[Zt,Zm,add_sub_cancel_left,add_sub_cancel_right]
   exact e.t3 h.gb.d0:c.RA (c.c0 i (d4 k*bC g)) (c.ob i f)))
lemma SC.Wt.d6(h:v.Wt d A (k∘p))(gl:v.L0 w p):w.Wt d A k:=by
 intro a D B
 let⟨n,o⟩:=h a D B
 change v.Hi (v.c0 a (bC k∘p)) _ _ at n
 rw[gl.c0] at n
 exact⟨n.d6 gl,λe=>(o (e.l0 gl)).d6 gl⟩
structure SC.fk(w:SC ι)(S:ι->Finset Jt)(d A:Real):Prop where
 dim:0<d
 pos:0<A
 l5:∀{κ:Type}{v:SC κ}{p:κ->ι},v.L0 w p->∀{k:κ->Jt},v.E0 (S∘p) k-> v.O k 0∧v.Wt d A k
 m9:∀{κ:Type}{v:SC κ}{p:κ->ι},v.L0 w p-> ∃(τ:Type)(l:SC τ)(q:τ->κ)(k:τ->Jt),l.L0 v q∧(∀ᶠ i in l.F,k i∈S (p (q i)))∧∀a,0<a->a<=A->(l.o0 q).Lo (l.c0 a (bC k)) 0 (d*a)
lemma SC.L0.refl(w:SC ι):w.L0 w id:=⟨ti,λ_ _=>Iff.rfl,λ_=>rfl,λ_=>rfl⟩
lemma SC.fk.p5(h:w.fk S d A)(gl:v.L0 w p):v.fk (S∘p) d A where
 dim:=h.dim
 pos:=h.pos
 l5 g:=h.l5 (gl.comp g)
 m9 g:=h.m9 (gl.comp g)
lemma SC.fk.rt(h:w.fk S d A)(e:w.E0 S k):w.O k 0:=(h.l5 (SC.L0.refl _) e).1
abbrev SC.fk.wN(h:w.fk S d A)(e:w.E0 S k):=(h.l5 (SC.L0.refl _) e).2
lemma SC.fk.tak(h:w.fk S d A):∃(κ:Type)(v:SC κ)(p:κ->ι)(k:κ->Jt),v.L0 w p∧(∀ᶠ i in v.F,k i∈S (p i))∧∀a,0<a->a<=A-> (v.o0 p).Lo (v.c0 a (bC k)) 0 (d*a):=h.m9 (SC.L0.refl _)
lemma mkl(gl:v.L0 w p){f g:κ->Jt}(s:v.jS p f g d A) (o:∀l,(∀ᶠ i in w.F,l i∈S i)->∀a,0<a->a<=A->(v.o0 p).Ok a (d*a) f g (l∘p))(e:w.E0 S k):w.O k 0∧w.Wt d A k:=by
 have u (a:Real)(n:0<a)(ea:a<=A):=e.ok gl (s.YA a n ea) (λl h=>o l h a n ea)
 have B:v.O (k∘p) 0:=(u A s.pos le_rfl).rt
 exact⟨B.d6 gl,(s.wN u).d6 gl⟩
lemma aca{u v}(B:b<=a)(hu:w.O u (-b)) (V:(w.o0 (w.c0 a u)).Lo (w.c0 a v) 0 H) (K:w.Hi (w.c0 a v) 0 H) (C:w.Lo (w.c0 b v) 0 c)(s:w.Hi (w.c0 a (u+v)) 0 H):w.Hi (w.c0 a u) 0 (H-c):=by
 have D:w.O ((u+v)-v) (-b):=by rwa[add_sub_cancel_right]
 have J:=bg s (D.f1.rk.trans (Hf _ _ B)) C
 apply pH
 intro t L
 have n:=(L.C2 V).swap.RZ K
 rw[zero_add,sub_zero,add_sub_cancel_right] at n
 apply n.le
 have G:=J.C6 (Hf _ _ B)
 have o:=rD (LR w _ _) (rR w (w.c0 a (u+v)) (w.c0 a v))
 rw[add_sub_cancel_right] at o
 exact G.uz (o.trans ((rR _ _ _).p0 (LR _ _ _))).To
lemma SC.L0.s8(_gl:v.L0 w p)(x:ι->α):v.RA (x∘p) p:=(DO _ _ λe=>congrArg x (Oe.1 e).2).rk
structure SC.Qz(w:SC ι)(x:ι->α)(S:ι->Finset Jt)(f g:ι->Jt) (d A:Real):Prop where
 M1:∀ᶠ i in w.F,f i∈S i
 MEM:∀ᶠ i in w.F,g i∈S i
 f4:∀a,0<a->a<=A->(w.o0 x).Lo (w.p0 a (bC f) (bC g)) 0 (d*a+d*a)
 rH:∀a,0<a->a<=A->w.Lo (w.c0 a (bC g)) 0 (d*a)
lemma KX(o:(w.o0 x).Lo z 0 (H+H))(Y:w.Hi y 0 H) {u:ι->τ}(U:w.RA z (Wv.jn (Wv.jn x y) u)):(w.o0 (Wv.jn x y)).Lo u 0 H:=by
 have n:=o.HI (Y.o0 x)
 rw[sub_zero,add_sub_cancel_right,←oj] at n
 exact n.uz U.To
lemma rtr(h:w.fk S d A)(G:w.Qz x S f g d A)
  (ek:w.E0 S k)(el:w.E0 S l)
  (ok:w.O (bC k) (-b))(ol:w.O (bC l) (-b))(il:w.I (bC l) (-b))
  (ds:∀i j,x i=x j->S i=S j)
  (dk:(w.o0 x).Dy k)(dl:(w.o0 x).Dy l)
  (D:0<a)(Z:0<=b)(hu:a+b<=A):∃(κ:Type)(v:SC κ)(p q:κ->ι),v.pE w p q∧x∘p=x∘q∧v.I (bC (g∘p-g∘q)) 0∧v.O (l∘p*(f∘q-f∘p)-k∘p*(g∘p-g∘q)) (-(a+b)):=by
 have M:w.E0 S f:=.Mw G.M1
 have J:w.E0 S g:=.Mw G.MEM
 let u:=l*f+k*g
 have e:w.E0 S u:=(el.mul M).add (ek.mul J)
 have T:=(h.rt M).b0
 have H:=(h.rt J).b0
 have P:w.Hi (w.c0 (a+b) (bC u)) 0 (d*a):=by
  rcases Z.eq_or_lt with rfl|Z
  ·rw[add_zero]
   exact(h.wN e a D (by simpa using hu)).1
  obtain⟨κ,v,p,f,g,Q,U⟩:=h.tak
  have hp:=h.p5 g
  have o:v.E0 (S∘p) f:=.Mw Q
  have G:=hp.wN o
  have J:=hp.wN ((e.l0 g).add o)
  have hc:=(U _ (add_pos D Z) hu).C6 (g.s8 (w.c0 (a+b) (bC u)))
  rw[←g.c0] at hc
  have D:=aca (show b<=a+b by linarith) (((ol.t3 T).add (ok.t3 H)).l0 g)
   hc (G _ (add_pos D Z) hu).1 (U b Z (by linarith)).F5 (J _ (add_pos D Z) hu).1
  rw[g.c0,show d*(a+b)-d*b=d*a by ring] at D
  exact D.d6 g
 have n:a<=A:=by linarith
 have hs:=KX (G.f4 a D n) P
  ((by
   let m:ι->Complex:=λi=>(k i).1;let t:ι->Complex:=λi=>(l i).1;let y:=bC f;let C:=bC g
   let z:=Wv.jn (Wv.jn x (w.c0 (a+b) (t*y+m*C))) (w.c0 a C)
   have B:w.RA (w.c0 a C) z:=rR _ _ _
   have X:w.RA x z:=(LR _ _ _).S8 _
   have hv:w.RA (w.c0 (a+b) (m*C)) z:=by
    refine rU (a:=a+b) (((dk.map fst).c0 _).rk.trans X) ?_ ok H
    rwa[show a+b+-b=a by ring]
   have hu:=rD ((rR w x (w.c0 (a+b) (t*y+m*C))).S8 (w.c0 a C)) hv
   rw[add_sub_cancel_right] at hu
   refine SC.RA.p0 (Kv ?_ ?_ hu) B
   ·obtain⟨s,hs,h⟩:=(dl.map fst)
    exact⟨s,hs,λi hi j J e=>h _ hi _ J (Oe.2 ⟨(Oe.1 e).1,congrArg (λp=>p.1.1) (Oe.1 e).2⟩)⟩
   ·rwa[show a-(a+b)=-b by ring]))
 let E:=jn x (w.c0 (a+b) (bC u));let F:=(h.wN J a D n).1;let I:=D;let N:∀b,0<b->b<=a->∃t>0,w.Lo (w.c0 b (bC g)) 0 t:=λr W X=>⟨_,mul_pos h.dim W,G.rH r W (X.t n)⟩;obtain⟨κ,v,p,q,c,e',hi⟩:∃(κ:Type)(v:SC κ)(p q:κ->ι),v.pE w p q∧E∘p=E∘q∧v.I (bC (g∘p-g∘q)) 0:=by
  let⟨κ,v,p,q,c,ex,M⟩:=dR hs
  refine⟨κ,v,p,q,c,ex,?_⟩
  rcases bo v (bC (g∘p-g∘q)) 0 with⟨b,W,n⟩|hi
  ·let r:=min (-b) a
   let⟨t,V,D⟩:=N r (lt_min (by linarith) I) (min_le_right ..)
   let G:v.O (bC g∘p-bC g∘q) (-r):=n.mono (by dsimp [r];linarith[min_le_left (-b) a])
   have B:=G.f1.rk
   rw[c.ll.c0,c.right.c0] at B
   let J:=(bg F (Hf w _ (show r<=a from min_le_right _ _)) D).l0
    (c.right.o0 _)
   linarith only[V,(M.le (J.C6 (B.trans (c.ll.s8 _))))]
  ·exact hi
 have B:x∘p=x∘q:=funext λ_=>congrArg Pf (congrFun e' _)
 have ev:w.c0 (a+b) (bC u)∘p=w.c0 (a+b) (bC u)∘q:=funext λ_=>congrArg Ps (congrFun e' _)
 have L:=(c.eq ev).f1
 have Y:S∘q=S∘p:=funext λ_=>ds _ _ (congrFun B.s _)
 have o:=e.l0 c.right
 rw[Y] at o
 have K:=(h.p5 c.ll).wN (o.sub (e.l0 c.ll))
 have ed:=(K (a+b) (by linarith) hu).2 L
 refine⟨κ,v,p,q,c,B,hi,ed.c1 ?_⟩
 filter_upwards[c.f2 dk B,c.f2 dl B] with i hi V
 simp only[u,Fa,Pi.sub_apply,Pi.add_apply,Pi.mul_apply] at hi V⊢
 rw[hi,V]
 ring
def e3(E:Finset Jt):=(E×ˢ E).image (λx=>x.1-x.2)
def qu E s:=(e3 E×ˢ (e3 E).filter λz=>s<=‖z.fst‖).image (λx=>x.1*x.2⁻¹)
lemma Wg{E}{x}:x∈e3 E↔∃a∈E,∃b∈E,a-b=x:=by
 simp[e3,Fi,Fp,Prod.exists]
 aesop
lemma qs{E}{s:Real}{x:Jt}:x∈qu E s↔∃k∈e3 E,∃l∈e3 E,s<=‖l.fst‖∧k*l⁻¹=x:=by
 simp[qu,Fi,Fm,Prod.exists]
 aesop
lemma SC.Dy.s8{p}(v:SC κ)(f:ι->α):(v.o0 p).Dy (f∘p):=DO _ _ λn=>congrArg f (Oe.1 n).2
lemma EH{r}(h:w.I (bC k) r):k*k⁻¹=ᶠ[w.F] 1:=h.ne.m λ_ e=>TrivSqZeroExt.mul_inv_cancel e
lemma XB(L:w.O l 0)(h:w.I (bC l) (-b))(B:0<=b) (o:w.O u 0)(H:w.I (bC u) 0)(n:w.O (l*m-k*u) (-(a+b))):w.O (m*u⁻¹-k*l⁻¹) (b-a):=by
 let g:=(n.mul (by
  have n:=h.i2
  rw[neg_neg] at n
  apply Oj
  ·exact n.mono (by linarith)
  ·rw[two_mul,XD]
   exact((n.t3 L.d0).mul n).neg:w.O l⁻¹ (2*b))).t3 (o.ji H)
 rw[show-(a+b)+2*b=b-a by ring] at g
 rw[show(l*m-k*u)*l⁻¹*u⁻¹=m*u⁻¹*(l*l⁻¹)-k*l⁻¹*(u*u⁻¹) by ring] at g
 apply g.c1
 filter_upwards[EH h,EH H] with i p J
 rw[Pi.sub_apply,Pi.mul_apply,Pi.mul_apply (k*l⁻¹),p,J,Pi.one_apply,mul_one,mul_one]
 rfl
lemma SC.fk.dX(h:∀ᶠ i in w.F,k i∈e3 (S i)):w.E0 S k:=by
 let P (i:ι)(a b:Jt):=k i∈e3 (S i)->a∈S i∧b∈S i∧a-b=k i
 have o (i):∃a b,P i a b:=by
  by_cases T:k i∈e3 (S i)
  ·obtain⟨a,n,b,B,t⟩:=Wg.1 T
   exact⟨a,b,λ_=>⟨n,B,t⟩⟩
  ·exact⟨0,0,λe=>(T e).elim⟩
 choose f g hf using o
 exact((SC.E0.Mw (k:=f) (h.m λi e=>(hf i e).1)).sub
  (.Mw (k:=g) (h.m λi e=>(hf i e).2.1))).yB (h.m λi e=>(hf i e).2.2)
section
variable{η:Real}
def SC.Zj(w:SC ι)(S:ι->Finset Jt)(η:Real)(i:ι):=qu (S i) (w.R (-η) i)
lemma SC.fk.Dx(h:w.fk S d A)(Z:0<η)(hs:η<=A/16)
  (ek:w.E0 S k)(el:w.E0 S l)
  (il:w.I (bC l) (-η))(ok:w.O (bC (k*l⁻¹)) 0):∃(κ:Type)(v:SC κ)(p:κ->ι)(m:κ->Jt),v.L0 w p∧(∀ᶠ i in v.F,m i∈w.Zj S η (p i))∧v.E0 (S∘p) m∧v.O (m-(k*l⁻¹)∘p) (-(A/3)):=by
 let⟨r,o,n⟩:=gW il (h.rt el).b0
 let W:=n.le (h.rt el).b0
 let Y:=il.le o
 let b:=-r
 have K:r=-b:=by unfold b;ring
 rw[K] at o n
 let G:0<=b:=by unfold b;linarith
 let L:b<=η:=by unfold b;linarith
 let V:w.O (bC k) (-b):=by
  apply(ok.bL o).c1
  filter_upwards[EH n] with i T
  simp only[Pi.mul_apply,Pi.one_apply,Pi.inv_apply] at T
  change fst (k i*(l i)⁻¹)*fst (l i)=_
  rw[←fst_mul,mul_assoc,mul_comm (l i)⁻¹,T,mul_one]
  rfl
 let⟨κ,v,p,m,u,g,B,C,X⟩:∃(κ:Type)(v:SC κ)(p:κ->ι)(m u:κ->Jt),v.L0 w p∧(∀ᶠ i in v.F,m i∈e3 (S (p i))∧u i∈e3 (S (p i)))∧v.I (bC u) 0∧v.O (l∘p*m-k∘p*u) (-((A/2)+b)):=by
  let j:=o;let x:=n;let y:(A/2)+b<=A:=(by linarith)
  obtain⟨κ,v,p,f,g,gl,n⟩:∃(κ:Type)(v:SC κ)(p:κ->ι)(f g:κ->Jt),v.L0 w p∧v.Qz p (S∘p) f g d A:=by
   let⟨κ,v,p,f,e,E,K⟩:=h.tak
   let⟨τ,l,q,g,F,H,G⟩:=(h.p5 e).tak
   refine⟨τ,l,p∘q,f∘q,g,e.comp F,F.l5.e E,H,?_,λ_ D B=>(G _ D B).F5⟩
   intro a D B
   let o:=(K a D B).l0 (F.o0 p)
   rw[←F.c0] at o
   let n:=(G a D B).C6 (F.s8 (Wv.jn p (v.c0 a (bC f))))
   change(l.o0 (Wv.jn (p∘q) (v.c0 a (bC f)∘q))).Lo _ _ _ at n
   rw[←F.c0,oj] at n
   let J:=o.C2 n
   rw[zero_add] at J
   exact J
  obtain⟨τ,r,o,q,c,B,T,J⟩:=rtr (h.p5 gl) n (ek.l0 gl) (el.l0 gl)
   (V.l0 gl) (j.l0 gl) (x.l0 gl) (λ_ _ e=>congrArg S e)
   (SC.Dy.s8 _ _) (SC.Dy.s8 _ _) (show 0<A/2 by linarith) G y
  refine⟨τ,r,p∘o,f∘q-f∘o,g∘o-g∘q,gl.comp c.ll,?_,T,J⟩
  filter_upwards[c.ll.l5.e n.M1,c.ll.l5.e n.MEM,c.right.l5.e n.M1,c.right.l5.e n.MEM] with i u v s t
  change _∈S (p (q i)) at s t
  rw[←show p (o i)=p (q i) from congrFun B i] at s t
  exact⟨Wg.2 ⟨_,s,_,u,rfl⟩,Wg.2 ⟨_,v,_,t,rfl⟩⟩
 let D:=dX (B.m λ_ e=>e.2)
 let I:=dX (B.m λ_ e=>e.1)
 let M:=XB ((h.rt el).l0 g) (n.l0 g) G
  ((h.p5 g).rt D) C X
 refine⟨κ,v,p,m*u⁻¹,g,?_,I.mul (D.i2 C),M.mono (by linarith)⟩
 filter_upwards[B,C (-η) (by linarith)] with i T J
 rw[g.R] at J
 exact qs.2 ⟨_,T.1,_,T.2,J,rfl⟩
lemma SC.fk.RND(h:w.fk S d A)(o:0<η)(s:η<=A/16) (e:w.E0 S k)(E:w.E0 S l) (H:w.I (bC l) (-η))(P:w.O (bC (k*l⁻¹)) 0):∀ᶠ i in w.F,∃m∈w.Zj S η i,‖m-(k*l⁻¹) i‖<=w.R (-(A/4)) i:=by
 let⟨κ,v,p,m,g,n,_,B⟩:=h.Dx o s e E H P
 apply g.e8.1
 filter_upwards[n,B (-(A/4)) (by linarith)] with i q J
 rw[g.R] at J
 exact⟨_,q,J⟩
abbrev SC.fk.rst(h:w.fk S d A)(o:0<η)(J:η<=A/16) (ek:w.E0 S k):=by
 let n:(1:ι->Jt)⁻¹=1:=funext λ_=>by
  change(1:Jt)⁻¹=1
  simpa only[one_mul] using TrivSqZeroExt.mul_inv_cancel (x:=(1:Jt)) (show(1:Complex)≠0 from one_ne_zero)
 simpa only[n,mul_one] using h.RND o J ek .o2 ((Ij _).mono (by linarith)) (by rw[n,mul_one];exact(h.rt ek).b0)
lemma SC.fk.rtc(h:w.fk S d A)(B:0<η)(J:η<=A/16) (ek:w.E0 S k)(el:w.E0 S l) (il:w.I (bC l) (-η))(ok:w.O (bC (k*l⁻¹)) 0):w.Hi (w.c0 (A/4) (bC (k*l⁻¹))) 0 (d*(A/4)):=by
 obtain⟨κ,v,p,m,g,_,T,D⟩:=h.Dx B J ek el il ok
 have o:v.O (bC m-bC _∘p) (-(A/4)):=D.b0.mono (by linarith)
 have n:=((h.p5 g).wN T (A/4) (by linarith) (by linarith)).1.uz o.f1.rk
 rw[g.c0] at n
 exact n.d6 g
abbrev Bh[Nonempty β]{P:ι->β->Prop}(h:∀ᶠ i in w.F,∃y,P i y):=show ∃_,_ by
 choose! f hf using λi (h:∃z,P i z)=>h
 exact⟨f,h.m hf⟩
def SC.QF(w:SC ι) S (η:Real) k:=∃f g,w.E0 S f∧w.E0 S g∧w.I (bC g) (-η)∧k=ᶠ[w.F] f*g⁻¹
lemma Xf(G:∀ᶠ i in w.F,k i∈w.Zj S η i):w.QF S η k:=by
 let⟨r,n⟩:=Bh (P:=λi (r:Jt×Jt)=>r.1∈e3 (S i)∧r.2∈e3 (S i)∧w.R (-η) i<=‖r.2.fst‖∧r.1*r.2⁻¹=k i) (G.m λi hi=>by
   let⟨a,o,b,B,c,D⟩:=qs.1 hi
   exact⟨(a,b),o,B,c,D⟩)
 exact⟨λi=>(r i).1,λi=>(r i).2,SC.fk.dX (n.m λ_ e=>e.1),SC.fk.dX (n.m λ_ e=>e.2.1),IJ (n.m λ_ e=>e.2.2.1),n.m λ_ e=>e.2.2.2.s⟩
lemma SC.QF.mul(e:w.QF S η k)(h:w.E0 S l):w.QF S η (l*k):=by
 let⟨f,g,F,G,i,n⟩:=e
 exact⟨l*f,g,h.mul F,G,i,by rw[mul_assoc];exact(EventuallyEq.rfl (f:=l)).mul n⟩
lemma SC.QF.add(e:w.QF S η k)(h:w.E0 S l):w.QF S η (k+l):=by
 let⟨f,g,F,G,H,n⟩:=e
 refine⟨f+l*g,g,F.add (h.mul G),G,H,?_⟩
 rw[add_mul,mul_assoc]
 apply n.add
 filter_upwards[EH H] with i H
 rw[Pi.mul_apply,H,Pi.one_apply,mul_one]
lemma SC.QF.sub(e:w.QF S η k)(h:w.E0 S l):w.QF S η (k-l):=by
 rw[sub_eq_add_neg]
 exact e.add h.neg
lemma SC.fk.rfr(h:w.fk S d A)(B:0<η)(s:η<=A/16) (E:w.QF S η k)(H:w.O (bC k) 0):∀ᶠ i in w.F,∃m∈w.Zj S η i,‖m-k i‖<=w.R (-(A/4)) i:=by
 let⟨f,g,F,G,p,o⟩:=E
 filter_upwards[o,h.RND B s F G p (H.c1 (o.m λ_ e=>congrArg fst e))] with i e e'
 rwa[e]
lemma aea[Nonempty α]{P Q:ι->α->Prop} (h:∀f:ι->α,(∀ᶠ i in w.F,P i (f i))->∀ᶠ i in w.F,Q i (f i)):∀ᶠ i in w.F,∀x,P i x->Q i x:=by
 by_contra o
 let n:=(a9 o).m λ_ e=>by simpa using e
 let⟨f,F⟩:=Bh n
 let⟨i,H,J⟩:=(F.and (h f (F.m λ_ e=>e.1))).exists
 exact H.2 J
lemma bZ(f:Jt):‖f.fst‖<=‖f‖:=by rw[TrivSqZeroExt.norm_def];exact le_add_of_nonneg_right (norm_nonneg _)
lemma SC.fk.H4(h:w.fk S d A)(G:0<η)(s:η<=A/16) (j:Nat):∀ᶠ i in w.F,∀k∈w.Zj S η i,‖k.fst‖<=4->∃m∈w.Zj S η i,‖m.fst-(k.fst+j)/2‖<=w.R (-(A/4)) i:=by
 let o:∀ᶠ i in w.F,∀k:Jt,(k∈w.Zj S η i∧‖k.fst‖<=4)->∃m∈w.Zj S η i,‖m.fst-(k.fst+j)/2‖<=w.R (-(A/4)) i:=by
  apply aea
  intro k K
  let c:=Xf (K.m λ_ e=>e.1)
  let J:=Of (a:=4) (K.m λ_ e=>e.2)
  let u:=(SC.E0.T4 w S).i2 (Iw _)
  let L:=(c.add (.N5 w S j)).mul u
  filter_upwards[h.rfr G s L ((h.rt u).b0.t3 (J.add (h.rt (.N5 w S j)).b0))] with i H
  let⟨m,M,D⟩:=H
  refine⟨m,M,?_⟩
  let g:=(bZ _).t D
  rw[fst_sub,Pi.mul_apply,Pi.add_apply,Pi.inv_apply,fst_mul,fst_inv,fst_add,fst_natCast] at g
  have n:fst ((2:ι->Jt) i)=2:=congrFun (by
   rw[show(2:ι->Jt)=1+1 by ring,bB,ZQ]
   ring:bC _=2) i
  rwa[n,mul_comm,←div_eq_mul_inv] at g
 exact o.m λ_ e _ K B=>e _ ⟨K,B⟩
lemma bnr{E:Finset Jt}{d:Real}(O:0<d)(u:d<=1/2) (K:∃m∈E,‖m‖<=d) (h:∀j:Nat,j<=1->∀k∈E,‖k.fst‖<=4->∃m∈E,‖m.fst-(k.fst+j)/2‖<=d):∀x:Real,0<=x->x<=1->∃m∈E,‖m.fst-(x:Complex)‖<=3*d:=by
 let B (n:Nat):∀x:Real,0<=x->x<=1->∃m∈E,‖m.fst-(x:Complex)‖<=2*d+(1/2:Real)^n:=by
  induction n with
  |zero=>
   intro x X o
   let⟨m,M,B⟩:=K
   refine⟨m,M,(norm_sub_le ..).t ?_⟩
   rw[Cr,Re,abs_of_nonneg X,pow_zero]
   linarith only[(bZ m).t B,o,O] |succ n ih=>
   intro x X o
   let⟨j,W,D,G⟩:∃j:Nat,j<=1∧0<=2*x-j∧2*x-j<=1:=by
    rcases le_total (2*x) 1 with B|B
    ·exact⟨0,by decide,by simp;linarith,by simp;linarith⟩
    ·exact⟨1,by decide,by simp;linarith,by simp;linarith⟩
   let⟨k,Y,J⟩:=ih _ D G
   let V:‖k.fst‖<=4:=by
    let B:=norm_le_norm_sub_add k.fst ((2*x-(j:Real):Real):Complex)
    rw[Cr,Re,abs_of_nonneg D] at B
    linarith only[J,u,G,B,(pow_le_one₀ (by norm_num:(0:Real)<=1/2) (by norm_num) (n:=n))]
   let⟨m,M,L⟩:=h j W k Y V
   refine⟨m,M,(norm_sub_le_norm_sub_add_norm_sub _ ((k.fst+j)/2) _).t ?_⟩
   rw[show(k.fst+j)/2-(x:Complex)=(k.fst-((2*x-(j:Real):Real):Complex))/2 by push_cast;ring,norm_div,show ‖(2:Complex)‖=(2:Real) by norm_num,pow_succ]
   linarith only[L,J]
 let⟨n,Z⟩:=exists_pow_lt_of_lt_one O (by norm_num:(1/2:Real)<1)
 intro x X o
 let⟨m,M,L⟩:=B n x X o
 exact⟨m,M,by linarith only[L,Z]⟩
lemma SC.fk.xv(h:w.fk S d A)(B:0<η)(s:η<=A/16):∀ᶠ i in w.F,∀x:Real,0<=x->x<=1-> ∃m∈w.Zj S η i,‖m.fst-(x:Complex)‖<=3*w.R (-(A/4)) i:=by
 filter_upwards[h.rst B s .zero,h.H4 B s 0,h.H4 B s 1,w.VR (show 0<A/4 by linarith) 2] with i H n o u
 let D:w.R (-(A/4)) i<=1/2:=by
  rw[Rk,←one_div]
  exact one_div_le_one_div_of_le (by simp) u.le
 apply bnr (w.rP ..) D (by simpa using H)
 intro j J
 interval_cases j
 ·exact n
 ·exact o
lemma sgm w a:∃(κ:Type)(v:SC κ)(p:κ->ι)(f:κ->Real),v.L0 w p∧(∀j,0<=f j∧f j<=1)∧v.Lo (v.c0 a (λj=>(f j:Complex))) 0 a:=by
 let E i:=Finset.range (⌊w.R a i⌋₊+1)
 let n:∀r<a,∀ᶠ i in w.F,w.aJ 0 r i<=#(E i):=by
  intro r B
  filter_upwards[w.YR B] with i H
  simp only[E,cr,tC,cO]
  exact H.le.trans (lF _).le
 let⟨κ,v,p,q,g,o,L⟩:=smp n
 let f (i:κ):=(q i:Real)/v.R a i
 refine⟨κ,v,p,f,g,?_,L.F5.uz ?_⟩
 ·intro j
  let u:=nf (FR.1 (o j))
  let J:(q j:Real)<=v.R a j:=by
   rw[g.R]
   exact(nC.2 u).t (tR (w.rP ..).le)
  exact⟨div_nonneg (Nn _) (v.rP ..).le,(div_le_one (v.rP ..)).2 J⟩
 ·apply SC.Dy.rk
  apply DO
  intro i j h
  simpa only[SC.c0,SC.d7,jn,f,oR,div_mul_cancel₀ _ (v.rP _ _).ne',Int.floor_natCast,Nat.cast_inj] using(congrArg Pf (Oe.1 h).2)
lemma D1(h:w.fk S d A):1<=d:=by
 let t:=A/4
 let η:=A/16
 have J:0<t:=by unfold t;linarith[h.pos]
 have D:0<η:=by grind
 obtain⟨T,v,p,f,gl,s,L⟩:=sgm w t
 have o:=h.p5 gl
 obtain⟨k,K⟩:=Bh ((o.xv D le_rfl).m λi hi=>hi (f i) (s i).1 (s i).2)
 let x (i:T):=(f i:Complex)
 have n:v.O (bC k-x) (-t):=Oof (b:=3) (K.m λ_ e=>e.2)
 have G:v.O x 0:=Of (a:=1) (Eventually.of_forall λi=>by
  rw[show x i=(f i:Complex) from rfl,Cr,Re,abs_of_nonneg (s i).1]
  exact(s i).2)
 have B:=(n.mono (show-t<=0 by linarith)).add G
 rw[sub_add_cancel] at B
 have l:v.Hi (v.c0 (A/4) (bC k)) 0 (d*(A/4)):=by
  let c:=o;let j:=Xf (K.m λ_ e=>e.1)
  obtain⟨f,g,s,C,hi,o⟩:=j
  have n:=c.rtc D le_rfl s C hi (B.c1 (o.m λ_ e=>congrArg fst e))
  have E:v.O _ (-(A/4)):=(Oz v _).c1 (o.m λ_ e=>(sub_eq_zero.2 (congrArg fst e)).s)
  exact n.uz E.rk
 have M:t<=d*t:=L.le (l.uz n.f1.rk)
 exact(mul_le_mul_iff_left₀ J).1 (by rwa[one_mul])
section
variable{j:ι->Jt}{z:ι->Complex}
section
def SC.S0(w:SC ι){E:Type}[Norm E](f:ι->E):=∃a<0,w.O f a
section
variable{E F:Type}[NormedAddCommGroup E][NormedAddCommGroup F]{m n:ι->E}{u:ι->F}
lemma SC.O.s6(h:w.O m a)(e:a<0):w.S0 m:=⟨a,e,h⟩
lemma SC.S0.rt(h:w.S0 m):w.O m 0:=by
 let⟨a,o,B⟩:=h
 exact B.mono o.le
lemma SC.S0.lt(h:w.S0 m){b}(D:0<b):∀ᶠ i in w.F,‖m i‖<b:=by
 let⟨a,B,h⟩:=h
 let⟨r,G,o⟩:=exists_between B
 filter_upwards[h r G,w.VR (neg_pos.2 o) (b⁻¹)] with i H u
 rw[Rk] at u
 exact H.tl ((inv_lt_inv₀ D (w.rP ..)).1 u)
lemma SC.S0.neg(h:w.S0 m):w.S0 (-m):=by
 let⟨a,o,h⟩:=h
 exact⟨a,o,h.neg⟩
lemma SC.S0.add(h:w.S0 m)(g:w.S0 n):w.S0 (m+n):=by
 let⟨a,o,h⟩:=h
 let⟨b,B,g⟩:=g
 exact⟨_,max_lt o B,(h.mono (le_max_left a b)).add (g.mono (le_max_right a b))⟩
lemma SC.S0.sub(h:w.S0 m)(g:w.S0 n):w.S0 (m-n):=by
 rw[sub_eq_add_neg]
 exact h.add g.neg
lemma SC.S0.of_le(h:w.S0 m)(e:∀ᶠ i in w.F,‖u i‖<=‖m i‖):w.S0 u:=by
 let⟨a,o,h⟩:=h
 exact⟨_,o,h.of_le e⟩
lemma SC.S0.c1(h:w.S0 m)(e:m=ᶠ[w.F] n):w.S0 n:=by
 let⟨a,o,h⟩:=h
 exact⟨_,o,h.c1 e⟩
lemma S6(w:SC ι):w.S0 (0:ι->E):=⟨-1,by norm_num,Oz _ _⟩
lemma SC.S0.n5(h:w.S0 m):¬w.I m 0:=by
 let⟨a,o,h⟩:=h
 exact λe=>o.ng (e.le h)
lemma sW(w:SC ι)(m:ι->E):w.S0 m∨w.I m 0:=bo ..
end
section
variable{E:Type}[NormedRing E]{m n:ι->E}
lemma SC.S0.mul(h:w.S0 m)(g:w.O n 0):w.S0 (m*n):=by
 let⟨a,o,h⟩:=h
 exact⟨_,o,h.t3 g⟩
lemma SC.S0.bm(h:w.S0 m)(g:w.O n 0):w.S0 (n*m):=by
 let⟨a,o,h⟩:=h
 exact⟨_,o,g.bL h⟩
end
section
variable{E:Type}[NormedField E]{m n:ι->E}
lemma SC.S0.c9(h:w.S0 (m*n))(e:w.I n 0):w.S0 m:=by
 let⟨a,o,h⟩:=h
 exact⟨_,o,h.c9 e⟩
lemma SC.S0.div(h:w.S0 m)(e:w.I n 0):w.S0 (m/n):=by
 let⟨a,o,h⟩:=h
 exact⟨_,o,h.qB e⟩
end
def reC(z:ι->Complex) i:=(z i).re
def I8(z:ι->Complex) i:=(z i).im
def O3(t:ι->Real) i:=(t i:Complex)
lemma SC.O.Rec(h:w.O z a):w.O (reC z) a:=h.of_le (Eventually.of_forall λ_=>Ca _)
lemma SC.S0.im(h:w.S0 z):w.S0 (I8 z):=h.of_le (Eventually.of_forall λ_=>Ci _)
lemma SC.S0.re(h:w.S0 z):w.S0 (reC z):=h.of_le (Eventually.of_forall λ_=>Ca _)
lemma SC.S0.O8{t}(h:w.S0 t):w.S0 (O3 t):=h.of_le (Eventually.of_forall λ_=>(Cr _).le)
lemma SC.I.O8{t}(h:w.I t a):w.I (O3 t) a:=h.of_le (Eventually.of_forall λ_=>(Cr _).ge)
lemma SC.S0.B8(h:w.S0 f):w.S0 (bC f):=h.of_le (Eventually.of_forall λ_=>bZ _)
lemma SC.S0.Dot(h:w.S0 f):w.S0 (d4 f):=h.of_le (Eventually.of_forall λ_=>by rw[TrivSqZeroExt.norm_def];exact le_add_of_nonneg_left (norm_nonneg _))
end
def tY(k z:Jt):=z.fst.im/k.fst.im
def tX k z:=z.fst.re-tY k z*k.fst.re
def Dc k z:=z.snd-(tY k z:Complex)*k.snd
def wh k z t:=|tX k z|<=t∧|tY k z|<=t
structure SC.rA(w:SC ι)(k:ι->Jt):Prop where
 rt:w.O k 0
 unit:w.I (I8 (bC k)) 0
lemma tYs k z w:tY k (z-w)=tY k z-tY k w:=by simp[tY,sub_div]
lemma SC.rA.c5(e:w.rA k)(h:w.S0 (m-l)):w.S0 ((λi=>tX (k i) (m i))-λi=>tX (k i) (l i))∧w.S0 ((λi=>tY (k i) (m i))-λi=>tY (k i) (l i))∧w.S0 ((λi=>Dc (k i) (m i))-λi=>Dc (k i) (l i)):=by
 simpa only[Pi.sub_apply,(λk z w=>(by
  simp only[tX,tYs,fst_sub,CR]
  ring:tX k (z-w)=tX k z-tX k w)),tYs,(λk z w=>(by
  simp only[Dc,tYs,snd_sub,CM]
  ring:Dc k (z-w)=Dc k z-Dc k w)),Pi.sub_def] using(by
  have n:=h.B8.im.div e.unit
  exact⟨h.B8.re.sub (n.mul e.rt.b0.Rec),n,h.Dot.sub (n.O8.mul e.rt.d0)⟩:w.S0 (λi=>tX (k i) ((m-l) i))∧w.S0 (λi=>tY (k i) ((m-l) i))/\w.S0 (λi=>Dc (k i) ((m-l) i)))
lemma UQ{x y:Real}(h:|x-y|<1)(g:|y|<=3):|x|<=4:=by grind
lemma SC.rA.i0(e:w.rA k)(h:w.S0 (m-l)) (L:∀ᶠ i in w.F,wh (k i) (l i) 3):∀ᶠ i in w.F,wh (k i) (m i) 4:=by
 let⟨X,Y,_⟩:=e.c5 h
 filter_upwards[X.lt one_pos,Y.lt one_pos,L] with i H J n
 exact⟨UQ H n.1,UQ J n.2⟩
lemma rpr{z k}(h:k.fst.im≠0):z.fst=(tX k z:Complex)+(tY k z:Complex)*k.fst:=by apply Ct<;>simp[tX,tY,h]
lemma SC.rA.s3(e:w.rA k)(h:∀ᶠ i in w.F,wh (k i) (l i) 4):w.O (bC l) 0:=by
 have X:=Of (a:=4) (h.m λ_ n=>by
  rw[Cr,Re]
  exact n.1)
 have Y:=Of (a:=4) (h.m λ_ n=>by
  rw[Cr,Re]
  exact n.2)
 exact(X.add (Y.t3 e.rt.b0)).c1 (e.unit.ne.m λ_ n=>(rpr n).s)
lemma zH{s:ι->Real}(h:∀ᶠ i in w.F,|s i|<=4):∃n:ℤ,∀ᶠ i in w.F,|2*s i-n|<=3:=by
 by_contra D
 let o (n:ℤ):∀ᶠ i in w.F,¬|2*s i-n|<=3:=a9 (λe=>D ⟨n,e⟩)
 obtain⟨i,T,J⟩:=(h.and ((lv _).2 (λ_ _=>o _))).exists
 let⟨n,L,t,B⟩:=(let a:=s i;show ∃n:ℤ,-6<=n∧n<=6∧|2*a-n|<=3 by
  obtain⟨L,t⟩:=abs_le.1 T
  rcases le_total (2*a) (-3) with e|e
  ·exact⟨-6,by decide,by decide,by rw[abs_le];simp;constructor<;>linarith⟩
  rcases le_total (2*a) 3 with f|f
  ·exact⟨0,by decide,by decide,by rw[abs_le];simp;constructor<;>linarith⟩
  exact⟨6,by decide,by decide,by rw[abs_le];simp;constructor<;>linarith⟩)
 exact J n (FK.2 ⟨L,t⟩) B
def h6 k z(j r:ℤ):=2*z-(j:Jt)-(r:Jt)*k
lemma h8{k}(e:k.fst.im≠0) z j r:tY k (h6 k z j r)=2*tY k z-r:=by
 simp[tY,h6,show(2:Jt)=1+1 by ring]
 field_simp
 ring
lemma H9{k}(e:k.fst.im≠0) z j r:tX k (h6 k z j r)=2*tX k z-j:=by
 simp[tX,h8 e]
 simp[h6,show(2:Jt)=1+1 by ring]
 ring
lemma H8{k}(e:k.fst.im≠0) z j r:Dc k (h6 k z j r)=2*Dc k z:=by
 simp[Dc,h8 e]
 simp[h6,show(2:Jt)=1+1 by ring]
 ring
def SC.JA(w:SC ι) S(η:Real) k:=w.E0 S k∨∀ᶠ i in w.F,∀m∈w.Zj S η i,|tY (k i) m|<=1
lemma jy{x y:Complex}(h:‖y‖<=‖x‖):‖x‖<=‖y-2*x‖:=by
 let n:=norm_le_norm_sub_add (2*x) y
 rw[norm_mul,show ‖(2:Complex)‖=(2:Real) by norm_num,norm_sub_rev] at n
 linarith
lemma SC.rA.cZb(e:w.rA k)(h:w.fk S d A)
  (o:0<η)(F:η<=A/16)(B:w.JA S η k)(el:w.E0 S l)
  (L:∀ᶠ i in w.F,wh (k i) (l i) 3):w.S0 (λi=>Dc (k i) (l i)):=by
 obtain⟨m,M⟩:=Bh (h.rst o F el)
 have n:w.S0 (m-l):=⟨-(A/4),by linarith,OO (M.m λ_ e=>e.2)⟩
 have D:w.S0 (λi=>Dc (k i) (m i)):=by
  let a:=m;let b:=B;let c:=(M.m λ_ e=>e.1).and (e.i0 n L)
  let B i:=(w.Zj S η i).filter (λz=>wh (k i) z 4)
  have n:∀ᶠ i in w.F,a i∈B i:=c.m λ_ e=>Fm.2 e
  obtain⟨m,M⟩:=Bh (n.m λi e=>fe (B i) (λz=>‖Dc (k i) z‖) ⟨_,e⟩)
  have T:=M.m λ_ e=>Fm.1 e.1
  let g:=m;let p:=o;let q:=T.m λ_ e=>e.1;let s:=T.m λ_ e=>e.2;obtain⟨u,t,D⟩:∃m:ι->Jt,(∀ᶠ i in w.F,m i∈w.Zj S η i∧wh (k i) (m i) 4)∧w.S0 ((λi=>Dc (k i) (m i))-2*(λi=>Dc (k i) (g i))):=by
   let⟨j,J⟩:=zH (s.m λ_ hi=>hi.1)
   let⟨r,o,B⟩:∃r:ℤ,w.E0 S ((λ_=>(r:Jt))*k)/\∀ᶠ i in w.F,|2*tY (k i) (g i)-r|<=3:=by
    rcases b with p|n
    ·obtain⟨r,o⟩:=zH (s.m λ_ hi=>hi.2)
     exact⟨_,(SC.E0.int _ _ r).mul p,o⟩
    ·refine⟨0,?_,?_⟩
     ·convert SC.E0.zero (w:=w) (S:=S) using 1
      ext i:1
      simp
     ·filter_upwards[n,q] with i hi J
      rw[Int.cast_zero,sub_zero,abs_mul,abs_of_pos (by norm_num:(0:Real)<2)]
      linarith only[hi _ J]
   let f (i:ι):=h6 (k i) (g i) j r
   have C:=(((Xf q).mul (SC.E0.T4 _ _)).sub (.int _ _ j)).sub o
   have E:∀ᶠ i in w.F,wh (k i) (f i) 3:=by
    filter_upwards[e.unit.ne,J,B] with i hi J B
    simp only[wh,f,H9 (show(k i).fst.im≠0 from hi),h8 (show(k i).fst.im≠0 from hi)]
    exact⟨J,B⟩
   have t:=e.s3 (l:=f) (E.m λ_ n=>⟨n.1.t (by norm_num),n.2.t (by norm_num)⟩)
   obtain⟨m,M⟩:=Bh (h.rfr p F C t)
   have n:w.S0 (m-f):=⟨-(A/4),by linarith,(OO (M.m λ_ e=>e.2))⟩
   refine⟨m,((M.m λ_ h=>h.1).and (e.i0 n E)),?_⟩
   apply(e.c5 n).2.2.c1
   filter_upwards[e.unit.ne] with i hi
   simp only[Pi.sub_apply,Pi.mul_apply,Pi.ofNat_apply,f,H8 (show(k i).fst.im≠0 from hi)]
  apply D.of_le
  filter_upwards[t,M,n] with i hi J K
  exact(J.2 _ K).t (jy (J.2 _ (Fm.2 hi)))
 have T:=D.sub (e.c5 n).2.2
 rwa[sub_sub_cancel] at T
lemma yx{x}(h:x.fst.im≠0):tY x (x*x)=2*x.fst.re:=by
 simp[tY]
 field_simp
 ring
lemma qU{x}(h:x.fst.im≠0)(e:‖x.fst‖<=1):wh x (x*x) 3:=by
 let n:=(Ca x.fst).t e
 have o:x.fst.re^2<=1:=by
  obtain⟨L,T⟩:=abs_le.1 n
  nlinarith
 have B:x.fst.im^2<=1:=by
  obtain⟨L,T⟩:=abs_le.1 ((Ci x.fst).t e)
  nlinarith
 unfold wh tX
 rw[yx h,fst_mul,Cx,abs_le,abs_le]
 let⟨D,G⟩:=abs_le.1 n
 constructor
 ·constructor<;>nlinarith[sq_nonneg x.fst.re,sq_nonneg x.fst.im]
 ·constructor<;>linarith
lemma qF{x}(h:x.fst.im≠0):Dc x (x*x)=x.snd*((x.fst.im:Complex)*(2*Complex.I)):=by
 rw[Dc,yx h,DualNumber.snd_mul]
 push_cast
 linear_combination-2*x.snd*Complex.re_add_im x.fst
def rB:Jt:=inl Complex.I
lemma EDG(h:∀ᶠ i in w.F,∀k∈S i,|k.fst.im|<=w.R a i) (e:∀ᶠ i in w.F,f i∈e3 (S i)):w.O (I8 (bC f)) a:=by
 apply Oof (b:=2)
 filter_upwards[h,e] with i H n
 let⟨x,X,y,Y,n⟩:=Wg.1 n
 simp only[I8,bC,←n,fst_sub,Cs,Re,two_mul]
 exact(abs_sub ..).t (add_le_add (H _ X) (H _ Y))
lemma SC.fk.adp(h:w.fk S d A)(L:0<η)(e:a+2*η<0) (n:∀ᶠ i in w.F,∀k∈S i,|k.fst.im|<=w.R a i):w.JA S η (λ_=>rB):=by
 right
 apply aea
 intro k K
 obtain⟨u,T⟩:=Bh (P:=λi (u:Jt×Jt)=>u.1∈e3 (S i)∧u.2∈e3 (S i)∧w.R (-η) i<=‖u.2.fst‖∧u.1*u.2⁻¹=k i) (K.m λi hi=>by
   obtain⟨a,o,b,B,t,D⟩:=qs.1 hi
   exact⟨(a,b),o,B,t,D⟩)
 let f (i):=(u i).1
 let g (i):=(u i).2
 have s:=T.m λ_ e=>e.1
 have j:=T.m λ_ e=>e.2.1
 have M:w.I (bC g) (-η):=IJ (T.m λ_ e=>e.2.2.1)
 have G:=(let c:=bC g;show w.O _ (a+2*η) by
  have D:w.I (λi=>CS (c i)) (-η+-η):=by
   apply(M.mul M).of_le
   exact Eventually.of_forall λ_=>by rw[Pi.mul_apply,norm_mul,Cn,Re,abs_of_nonneg (sq_nonneg _),sq]
  have hi:w.O (I8 c⁻¹) (a+2*η):=by
   rw[show(a+2*η)=a-(-η+-η) by ring]
   apply((EDG n j).neg.div D).c1
   exact Eventually.of_forall λ_=>(Complex.inv_im _).s
  have B:=M.i2
  rw[neg_neg] at B
  apply((((h.rt (dX s)).b0).Rec.bL hi).add (((EDG n s).mul B.Rec).mono (by linarith))).c1
  exact Eventually.of_forall λ_=>(Cu _ _).s)
 filter_upwards[T,(G.s6 e).lt one_pos] with i hi J
 rw[←hi.2.2.2,tY,show rB.fst.im=1 by simp[rB],div_one]
 exact J.le
lemma SC.rA.rea(e:w.rA k)(h:w.fk S d A) (D:0<η)(s:η<=A/16)(o:w.JA S η k) (L:w.E0 S l)(H:∀ᶠ i in w.F,‖bC l i‖<=1)(p:w.S0 (I8 (bC l))):w.S0 (d4 l):=by
 have n:=p.div e.unit
 have B:=n.mul e.rt.b0.Rec
 have W:∀ᶠ i in w.F,wh (k i) (l i) 3:=by
  filter_upwards[H,n.lt one_pos,B.lt one_pos] with i P J G
  have u:=(Ca _).t P
  refine⟨(abs_sub _ _).t ?_,le_trans J.le (by simp)⟩
  change|tY (k i) (l i)*(k i).fst.re|<1 at G
  change|(l i).fst.re|<=1 at u
  linarith
 have g:=(e.cZb h D s o L W).add (n.O8.mul e.rt.d0)
 apply g.c1
 exact Eventually.of_forall λi=>sub_add_cancel _ _
lemma SC.fk.bounded(h:w.fk S d A)(L:w.E0 S l) (ol:∀ᶠ i in w.F,‖bC l i‖<=1):w.S0 (d4 l):=by
 rcases sW w (I8 (bC l)) with e|e
 ·by_cases T:∀k,w.E0 S k->¬w.I (I8 (bC k)) 0
  ·obtain⟨η,B,t,n⟩:=(by
   obtain⟨κ,v,p,k,gl,K,_⟩:=h.tak
   have s:∀ᶠ i in w.F,(S i).Nonempty:=gl.e8.1 (K.m λ_ e=>⟨_,e⟩)
   obtain⟨m,M⟩:=Bh (s.m λi e=>fe (S i) (λz=>|z.fst.im|) e)
   obtain⟨a,B,O⟩:=(sW w _).rr (T m (.Mw (M.m λ_ e=>e.1)))
   let η:=min (A/16) (-a/8)
   have o:0<η:=lt_min (by linarith[h.pos]) (by linarith)
   refine⟨η,o,min_le_left _ _,h.adp o (a:=a/2) (by unfold η;linarith[min_le_right (A/16) (-a/8)]) ?_⟩
   filter_upwards[M,O (a/2) (by linarith)] with i j J
   exact λ_ e=>(j.2 _ e).t J:∃η,0<η∧η<=A/16∧w.JA S η (λ_=>rB))
   exact(⟨Oc _ _,IJ (Eventually.of_forall λ_=>by simp[I8,bC,rB])⟩:w.rA (λ_=>rB)).rea h B t n L ol e
  ·obtain⟨k,K⟩:=not_forall.1 T
   obtain⟨K,o⟩:=CI.1 K
   have C:w.rA k:=⟨h.rt K,not_not.1 o⟩
   exact C.rea h (by linarith[h.pos]:0<A/16) le_rfl (Or.inl K) L ol e
 ·exact(let b:=e;show w.S0 (d4 l) by
  have e:w.rA l:=⟨h.rt L,b⟩
  have t:=e.cZb h (show 0<A/16 by linarith[h.pos]) le_rfl (Or.inl L) (L.mul L) ((b.ne.and ol).m λ_ e=>qU e.1 e.2)
  have n:w.S0 (d4 l*(O3 (I8 (bC l))*λ_=>2*Complex.I)):=t.c1 (b.ne.m λ_ e=>qF e)
  apply n.c9
  have s:w.I (λ_=>2*Complex.I) 0:=IJ (Eventually.of_forall λ_=>by rw[Rzr,norm_mul,Complex.norm_I];norm_num)
  simpa only[zero_add] using b.O8.mul s)
lemma rgd(h:w.fk S d A)(L:w.E0 S l):w.S0 (d4 l):=by
 by_cases u:∀ᶠ i in w.F,‖bC l i‖<=1
 ·exact h.bounded L u
 have o:=a9 u
 have D:w.I (bC l) 0:=IJ (o.m λi e=>by rw[Rzr];exact(not_le.1 e).le)
 have B:=h.bounded (L.i2 D) (o.m λi e=>by
  rw[ZP,Pi.inv_apply,norm_inv]
  exact inv_le_one_of_one_le₀ (not_le.1 e).le)
 rw[XD] at B
 have G:w.I (bC l⁻¹) 0:=by
  have n:w.I (bC l⁻¹*bC l) 0:=(Ij _).c1 (D.jM.symm.m λi e=>by rw[Pi.mul_apply,mul_comm];exact congrArg fst e)
  simpa using n.c9 (h.rt L).b0
 have n:w.I _ 0:=G
 have X:=B.neg
 rw[neg_neg] at X
 have g:=X.c9 n
 rw[mul_comm] at g
 exact g.c9 n
end
end
end
end
end
section
variable{p q:κ->ι}{l:SC τ}{u:τ->κ}{T:κ->Finset ι}
lemma SC.eqb{u w:SC ι}(h:u.U=w.U)(H:u.b4=w.b4) (g:u.n=w.n)(f:u.L=w.L):u=w:=by
 cases u
 cases w
 simp only at*
 congr
lemma OVR(w:SC ι)(x:ι->α)(y:ι->β):(w.o0 x).o0 y=(w.o0 y).o0 x:=by
 refine SC.eqb rfl ?_ rfl rfl
 ext i j
 rw[((w.o0 x).o0 y).M1,((w.o0 y).o0 x).M1,Oe,Oe,Oe,Oe]
 tauto
lemma SC.L0.o1(gl:v.L0 w p)(e:fL q v.F w.F) (h:∀i,w.b4 (p i)=w.b4 (q i)):v.L0 w q:=⟨e,λi j=>by rw[gl.F4,h i,h j],λi=>(gl.n i).t (w.cn (h i)),λi=>(gl.L i).t (w.cl (h i))⟩
lemma SC.PK.Drw(h:v.PK w p T)(X:w.Lo x d a):∃(τ:Type)(l:SC τ)(u:τ->κ)(q:τ->ι),l.L0 v u∧(∀i,q i∈T (u i))∧(l.o0 u).Lo (x∘q) d a:=by
 let H:∀r<a,∀s∈w.F,∀ᶠ i in v.F,v.aJ d r i<=#(((T i).filter (·∈s)).image x):=by
  intro r g s S
  filter_upwards[h.h4 s S,h.m9 x X _ g] with i P hu
  rwa[FO (λj J=>P J)]
 let⟨τ,l,u,q,Q,_,f,L⟩:=E9 (A:=T) (G:=w.F) H
 exact⟨τ,l,u,q,Q,f,L⟩
section
variable{f:ι->Jt}{A:Real}
def SC.PK.all(p:κ->ι)(T:κ->Finset ι) j:=insert (p j) (T j)
lemma SC.PK.E5(h:v.PK w p T):v.PK w p (SC.PK.all p T):=by
 refine⟨h.l0,λi=>FB ((w.M1 ..).2 rfl) (h.sJ _),?_,?_⟩
 ·intro s S
  filter_upwards[h.l0.l5.e S,h.h4 s S] with i P H
  intro j J
  rcases fN.1 J with rfl|e
  ·exact P
  exact H e
 intro α x d a X r g
 filter_upwards[h.m9 x X r g] with i P
 exact P.t (nC.2 (Fc (iI (ib ..))))
structure SC.Fan(w:SC ι)(x:ι->α)(f:ι->Jt)(d A:Real):Prop where
 dim:0<d
 pos:0<A
 f4:w.SZ x 1 0
 m9:∀a,0<a->a<=A-> w.Lo (w.c0 a (bC f)) 0 (d*a)∧w.RA (w.c0 a (bC f)) x
 AXS:∀{κ:Type}{v:SC κ}{p:κ->ι},v.L0 w p-> ∃(τ:Type)(l:SC τ)(u:τ->κ)(g h:τ->Jt),l.L0 v u∧l.jS u g h d A∧∀{q:κ->ι},v.pE w p q->∀a,0<a->a<=A-> (l.o0 u).Ok a (d*a) g h (f∘q∘u)
lemma SC.PK.pck(h:v.PK w p T)(hp:∀i,p i∈T i)
{k}(K:∀ᶠ i in v.F,k i∈(T i).image f):∃q,v.pE w p q∧(f∘q)=ᶠ[v.F] k:=by
 let n (i:κ):∃j∈T i,k i∈(T i).image f->f j=k i:=by
  grind
 choose q o g using n
 exact⟨q,(⟨h.l0,h.iZa o,λi=>(w.M1 _ _).1 (h.sJ _ (o i))⟩),K.m λi e=>g i e⟩
lemma SC.Fan.rsl(h:w.Fan x f d A):1<=d∧w.S0 (d4 f):=by
 let⟨S,v,p,T,g⟩:=zU w
 let s (i:S):p i∈SC.PK.all p T i:=mI ..
 let H:v.fk (λi=>((PK.all p T) i).image f) d A:=by
  refine⟨h.dim,h.pos,?_,?_⟩
  ·intro τ l u G k L
   have C:=g.E5.p5 G
   obtain⟨c,m,b,j,r,B,E,K⟩:=h.AXS C.l0
   refine mkl B E ?_ L
   intro t J a D o
   obtain⟨q,n,H⟩:=C.pck (λi=>s (u i)) (f:=f) J
   have F:=K n a D o
   exact⟨⟨DO _ _ λe=>congrArg t (Oe.1 e).2,F.rt.c1 (B.l5.e H)⟩,F.s6.c1 (B.l5.e H)⟩
  intro τ l u G
  have C:=g.E5.p5 G
  obtain⟨c,m,b,q,B,n,M⟩:=C.Drw h.f4.lo
  have H:=(C.p5 B).iZa n
  refine⟨c,m,b,f∘q,B,Eventually.of_forall (λi=>FM f (n i)),?_⟩
  intro a D o
  have F:=h.m9 a D o
  have J:=M.ZW (h.f4.hi.l0 H) (F.2.l0 H) (F.1.l0 H)
  change(m.o0 b).Lo (m.c0 a (bC f∘q)) 0 (d*a)
  rwa[H.c0]
 let⟨a,m,n⟩:=rgd H (SC.E0.Mw (k:=f∘p) (Eventually.of_forall λi=>FM f (s i)))
 exact⟨D1 H,a,m,SC.O.d6 (k:=d4 f) n g.l0⟩
end
end
section
open TrivSqZeroExt
variable{p q:κ->ι}{f g h k l m u r':ι->Jt}{A H:Real}
abbrev GN(f g h k:ι->Jt):=(k-f)*(g-h)
abbrev cK(f g h k:ι->Jt):=(g-k)*(h-f)
abbrev rJ(f g h k:ι->Jt):=GN f g h k*(cK f g h k)⁻¹
abbrev xi(f g h u l:ι->Jt):=(g-h)*(u+f*l)
abbrev xB(f g h u l:ι->Jt):=(h-f)*(u+g*l)
lemma SC.I.t3(h:w.I (bC f) 0)(G:w.I (bC g) 0):w.I (bC (f*g)) 0:=by simpa using h.mul G
lemma SC.I.tak(h:w.I (bC (f*g)) 0)(o:w.O g 0):w.I (bC f) 0:=by simpa[sub_zero] using(show w.I (bC f*bC g) 0 from h).c9 o.b0
lemma SC.I.R9(h:w.I (bC f) 0)(e:f=ᶠ[w.F] g):w.I (bC g) 0:=h.c1 (e.m λ_ n=>congrArg fst n)
structure SC.TY(w:SC ι)(f g h:ι->Jt):Prop where
 x:w.CV f
 y:w.CV g
 z:w.CV h
 xy:w.I (bC (g-f)) 0
 yz:w.I (bC (g-h)) 0
 zx:w.I (bC (h-f)) 0
structure SC.ur(w:SC ι)(f g h k:ι->Jt):Prop extends w.TY f g h where
 rt:w.O k 0
 fx:w.I (bC (k-f)) 0
 fy:w.I (bC (g-k)) 0
 fz:w.I (bC (h-k)) 0
lemma SC.TY.l0(t:w.TY f g h)(e:v.L0 w p):v.TY (f∘p) (g∘p) (h∘p):=⟨t.x.l0 e,t.y.l0 e,t.z.l0 e,t.xy.l0 e,t.yz.l0 e,t.zx.l0 e⟩
lemma SC.ur.l0(t:w.ur f g h k)(e:v.L0 w p):v.ur (f∘p) (g∘p) (h∘p) (k∘p):=⟨t.toTY.l0 e,t.rt.l0 e,t.fx.l0 e,t.fy.l0 e,t.fz.l0 e⟩
lemma SC.CV.o0(c:w.CV f)(x:ι->α):(w.o0 x).CV f:=⟨c.f2.o0 _,c.rt⟩
lemma SC.TY.o0(t:w.TY f g h)(x:ι->α):(w.o0 x).TY f g h:=⟨t.x.o0 _,t.y.o0 _,t.z.o0 _,t.xy,t.yz,t.zx⟩
lemma SC.ur.o0(t:w.ur f g h k)(x:ι->α):(w.o0 x).ur f g h k:=⟨t.toTY.o0 _,t.rt,t.fx,t.fy,t.fz⟩
lemma SC.ur.den(t:w.ur f g h k):w.I (bC (cK f g h k)) 0:=t.fy.t3 t.zx
lemma SC.ur.bdn(t:w.ur f g h k):w.O (cK f g h k) 0:=(t.y.rt.sub t.rt).t3 (t.z.rt.sub t.x.rt)
lemma SC.ur.num(t:w.ur f g h k):w.I (bC (GN f g h k)) 0:=t.fx.t3 t.yz
lemma SC.ur.c3(t:w.ur f g h k):rJ f g h k*cK f g h k=ᶠ[w.F] GN f g h k:=by
 unfold rJ
 rw[mul_assoc,mul_comm (cK f g h k)⁻¹]
 exact t.den.jM.m λi n=>by rw[Pi.mul_apply,n,Pi.one_apply,mul_one]
lemma SC.ur.c4(t:w.ur f g h k)(d:w.Dy k):w.CV (rJ f g h k):=by
 have K:w.CV k:=⟨d,t.rt⟩
 exact((K.sub t.x).mul (t.y.sub t.z)).mul (((t.y.sub K).mul (t.z.sub t.x)).i2 t.den)
abbrev SC.ur.tra(t:w.ur f g h k)(K:w.Ok a H u l k):=show w.Ok a H _ _ (rJ f g h k) by
 refine⟨t.c4 K.f2,?_⟩
 let E:=(g-h)*(h-f)*(g-f)
 let T:=((t.y.sub t.z).mul (t.z.sub t.x)).mul (t.y.sub t.x)
 let D:=(t.y.sub K.toCV).mul (t.z.sub t.x)
 refine SC.Hi.uz K.s6 (D.r8 t.den (((UU (?_) _).2.trans (T.rk (Sf _ _)))))
 change E*(u+k*l)=ᶠ[w.F] cK f g h k*(xi f g h u l+rJ f g h k*xB f g h u l)
 rw[mul_add (cK f g h k),mul_comm (cK f g h k) (rJ f g h k*_),mul_right_comm (rJ f g h k) _ (cK f g h k)]
 filter_upwards[t.c3] with i S
 rw[Pi.add_apply,Pi.mul_apply (rJ f g h k*cK f g h k),S]
 simp only[E,xi,xB,GN,cK,Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
 ring
abbrev SC.TY.b7(t:w.TY f g h)(ou:w.O u 0)(ol:w.O l 0)(a:Real):=by
 let Z:=w.p0 a (bC (xi f g h u l)) (bC (xB f g h u l))
 let X:w.RA _ Z:=LR _ _ _
 let Y:w.RA _ Z:=rR _ _ _
 let T:=(t.x.f2.map fst).kn a Z
 let S:=(t.y.f2.map fst).kn a Z
 let B:=(t.z.f2.map fst).kn a Z
 unfold xi at X
 unfold xB at Y
 simp only[bA,bb,bB] at X Y
 rw[mul_comm (bC g-bC h)] at X
 rw[mul_comm (bC h-bC f)] at Y
 let n:=rK X (rD S B) t.yz (ou.b0.add (t.x.rt.b0.t3 ol.b0)) (t.y.rt.b0.sub t.z.rt.b0)
 let o:=rK Y (rD B T) t.zx (ou.b0.add (t.y.rt.b0.t3 ol.b0)) (t.z.rt.b0.sub t.x.rt.b0)
 exact Jn o n S T t.y.rt.b0 t.x.rt.b0 ol.b0 t.xy
structure SC.SX(w:SC ι)(x:ι->α)(u l:ι->Jt)(d A:Real):Prop where
 dim:0<d
 pos:0<A
 ou:w.O u 0
 ol:w.O l 0
 m0:∀a,0<a->a<=A->(w.o0 x).Lo (w.p0 a (bC u) (bC l)) 0 (d*a+d*a)
structure SC.Lh(w:SC ι)(u l f:ι->Jt)(d A:Real):Prop extends w.CV f where
 proj:∀a,0<a->a<=A->w.Gd a (d*a) u l f
lemma SC.Lh.ok(h:w.Lh u l f d A)(n:0<a)(e:a<=A):w.Ok a (d*a) u l f:=⟨h.toCV,h.proj _ n e⟩
lemma SC.ur.S5(t:w.ur f g h k)(s:w.SX x u l d A) (L:w.Lh u l f d A)(H:w.Lh u l g d A)(P:w.Lh u l h d A) (q:(w.o0 x).Lh u l k d A):w.jS x (xi f g h u l) (xB f g h u l) d A:=by
 have o (a:Real)(J:0<a)(n:a<=A):w.Hi (w.ob a (xi f g h u l)) 0 (d*a):=SC.Hi.uz (L.proj _ J n) ((t.y.sub t.z).rk (Sf _ _))
 have B (a:Real)(J:0<a)(n:a<=A):w.Hi (w.ob a (xB f g h u l)) 0 (d*a):=SC.Hi.uz (H.proj _ J n) ((t.z.sub t.x).rk (Sf _ _))
 have S (a:Real)(J:0<a)(n:a<=A):(w.o0 x).Lo _ 0 (d*a+d*a):=(s.m0 a J n).uz ((t.toTY.b7 s.ou s.ol a).o0 x)
 refine⟨s.dim,s.pos,(t.y.rt.sub t.z.rt).t3 (s.ou.add (t.x.rt.t3 s.ol)),(t.z.rt.sub t.x.rt).t3 (s.ou.add (t.y.rt.t3 s.ol)),λa p e=>(o a p e).f0,λa p e=>(B a p e).f0,S,?_⟩
 intro a J n
 have T:=t.o0 x
 refine let c:=?_;let i:=T.tra (q.ok J n);let j:=(T.num.R9 T.c3.symm).tak T.bdn;let m:=(let b:=w.o0 x;by
   have n:(1-rJ f g h k)*cK f g h k=ᶠ[b.F](g-f)*(h-k):=by
    rw[sub_mul,one_mul,show(g-f)*(h-k)=cK f g h k-GN f g h k by
     unfold cK GN;ring]
    exact(EventuallyEq.rfl (f:=cK f g h k)).sub T.c3
   exact((T.xy.t3 T.fz).R9 n.symm).tak T.bdn);⟨c,i.sign j m c,i.o1.sign m (by rwa[sub_sub_cancel]) c.o1⟩
 refine⟨⟨(o a J n).o0 x,(B a J n).o0 x,(S _ J n).uz ((LR _ _ _).fst.p0 (rR _ _ _).fst)⟩,?_⟩
 rw[show xi f g h u l+xB f g h u l=(g-f)*(u+h*l) by unfold xi xB;ring]
 exact(SC.Hi.uz (P.proj _ J n) ((t.y.sub t.x).rk (Sf _ _))).o0 x
lemma SC.ur.cpy(t:w.ur f g h k)(gl:v.pE w p q):v.ur (f∘p) (g∘p) (h∘p) (k∘q):=by
 let T:=t.l0 gl.right
 refine⟨t.toTY.l0 gl.ll,T.rt,T.fx.R9 ?_,T.fy.R9 ?_,T.fz.R9 ?_⟩
 ·exact EventuallyEq.rfl (f:=k∘q).sub (gl.sJ t.x.f2).symm
 ·exact(gl.sJ t.y.f2).symm.sub EventuallyEq.rfl
 ·exact(gl.sJ t.z.f2).symm.sub EventuallyEq.rfl
lemma SC.ur.Oq(t:w.ur f g h k)(gl:v.pE w p q):rJ (f∘p) (g∘p) (h∘p) (k∘q)=ᶠ[v.F] rJ f g h k∘q:=by
 filter_upwards[gl.sJ t.x.f2,gl.sJ t.y.f2,gl.sJ t.z.f2] with i H J K
 simp only[rJ,GN,cK,Fa,Pi.mul_apply,Pi.sub_apply,Pi.inv_apply] at H J K⊢
 rw[H,J,K]
structure SC.WS(w:SC ι)(x:ι->α)(f g h k:ι->Jt)(d A:Real):Prop where
 dim:0<d
 pos:0<A
 f4:w.SZ x 1 0
 M8:w.ur f g h k
 pA:(w.o0 x).Dy k
 m9:∀a,0<a->a<=A->w.Lo (w.c0 a (bC k)) 0 (d*a)
 L7:∀{κ:Type}{v:SC κ}{p:κ->ι},v.L0 w p-> ∃(τ:Type)(l:SC τ)(u:τ->κ)(U V:τ->Jt),l.L0 v u∧l.SX u U V d A∧l.Lh U V (f∘p∘u) d A∧l.Lh U V (g∘p∘u) d A∧l.Lh U V (h∘p∘u) d A∧∀{q:κ->ι},v.pE w p q->(l.o0 u).Lh U V (k∘q∘u) d A
lemma SC.WS.fan(s:w.WS x f g h k d A):w.Fan x (rJ f g h k) d A:=by
 refine⟨s.dim,s.pos,s.f4,λa o n=>⟨(s.m9 a o n).uz (let b:=s.M8;by
   apply dT
   intro K v p q H B
   have T:=H.eq B
   have u:=b.l0 H.ll
   have Q:=b.l0 H.right
   let D:=(g-h)*(h-f)*(g-f)
   have G:v.I (bC (D∘p)) 0:=((b.yz.t3 b.zx).t3 b.xy).l0 H.ll
   apply SC.O.c9 _ G
   apply(T.t3 (u.bdn.b0.t3 Q.bdn.b0)).c1
   filter_upwards[H.sJ b.x.f2,H.sJ b.y.f2,H.sJ b.z.f2,u.c3,Q.c3] with i F P n W o
   have e:(rJ f g h k (p i)-rJ f g h k (q i))*(cK f g h k (p i)*cK f g h k (q i))=(k (p i)-k (q i))*D (p i):=by
    change rJ f g h k (p i)*cK f g h k (p i)=GN f g h k (p i) at W
    change rJ f g h k (q i)*cK f g h k (q i)=GN f g h k (q i) at o
    rw[show(rJ f g h k (p i)-rJ f g h k (q i))*(cK f g h k (p i)*cK f g h k (q i))=rJ f g h k (p i)*cK f g h k (p i)*cK f g h k (q i)-rJ f g h k (q i)*cK f g h k (q i)*cK f g h k (p i) by ring,W,o]
    simp only[D,GN,cK,Pi.mul_apply,Pi.sub_apply,Fa] at F P n⊢
    rw[F,P,n]
    ring
   exact congrArg fst e),(((((s.M8.o0 x).c4 s.pA).f2.map fst).c0 a).rk)⟩,?_⟩
 intro K v p H
 let⟨τ,l,j,U,V,J,L,F,P,G,T⟩:=s.L7 H
 have D:=((s.M8.l0 H).l0 J).S5 L F P G (T ⟨H,H,λ_=>rfl⟩)
 refine⟨_,_,_,_,_,J,D,?_⟩
 intro q B a o n
 let u:=(((s.M8.cpy B).l0 J).o0 j).tra ((T B).ok o n)
 let c:=J.l5.e (s.M8.Oq B)
 exact⟨⟨DO _ _ λe=>congrArg (rJ f g h k∘q) (Oe.1 e).2,u.rt.c1 c⟩,u.s6.c1 c⟩
abbrev SC.WS.rsl(s:w.WS x f g h k d A):=s.fan.rsl
end
section
variable{p q:κ->ι}{X Y Z W:ι->Complex}
variable{f g h k l m:ι->Complex}{F G:Real->Real}{C:ι->Pu}
section
structure AF where
 Lv:Finset Complex
 u:Complex->Complex
 v:Complex->Complex
 d:Real->Complex
variable{M:ι->AF}
abbrev fu(M:ι->AF)(X:ι->Complex) i:=(M i).u (X i)
abbrev fv(M:ι->AF)(X:ι->Complex) i:=(M i).v (X i)
def AF.vM(M:AF)(C:Pu)(r:Real):=∀x∈M.Lv,∀y∈M.Lv,‖(M.u x-M.u y)*(C.v x-C.v y)+(M.v x-M.v y)*(C.u x-C.u y)-M.d ‖x-y‖‖<=r
structure SC.AR(w:SC ι)(C:ι->Pu)(M:ι->AF) (X:ι->Complex)(F:Real->Real):Prop where
 wL:w.Wd C X F
 f2:w.Kj M
 Ag:∀ᶠ i in w.F,(M i).vM (C i) (w.R (-1) i)
 Lv:∀ᶠ i in w.F,X i∈(M i).Lv
 bu:w.O (fu M X) 0
 bv:w.O (fv M X) 0
def VL(C:Pu):AF:=⟨C.points,λ_=>0,λ_=>0,λ_=>0⟩
lemma SC.Wd.VL(h:w.Wd C X F):w.AR C (NY.Wv.VL∘C) X F:=by
 refine⟨h,λ_ _ e=>congrArg NY.Wv.VL (h.pN.f2 e),?_,h.Lv,Oz _ _,Oz _ _⟩
 apply Eventually.of_forall
 intro i x _ y _
 simpa[NY.Wv.VL] using(w.rP (-1) i).le
lemma SC.AR.l0(h:w.AR C M X F)(e:v.L0 w p):v.AR (C∘p) (M∘p) (X∘p) F:=by
 refine⟨h.wL.l0 e,h.f2.l0 e,?_,e.l5.e h.Lv,h.bu.l0 e,h.bv.l0 e⟩
 filter_upwards[e.l5.e h.Ag] with i H
 rw[e.R];exact H
lemma SC.AR.cpy(h:w.AR C M X F)(e:v.pE w p q):v.AR (C∘p) (M∘p) (X∘q) F:=by
 rw[h.wL.pN.f2.eq e,h.f2.eq e]
 exact h.l0 e.right
lemma SC.AR.o0(h:w.AR C M X F)(e:(w.o0 x).Lo X 1 0):(w.o0 x).AR C M X F:=⟨h.wL.o0 e,h.f2.o0 x,h.Ag,h.Lv,h.bu,h.bv⟩
lemma SC.AR.vL(h:w.AR C M X F):w.V1 X (fu M X) (fv M X):=by
 refine⟨DO _ _ ?_,DO _ _ ?_,h.bu,h.bv⟩
 ·intro i j e
  unfold fu
  rw[h.f2 (Oe.1 e).1,(Oe.1 e).2]
 intro i j e
 unfold fv
 rw[h.f2 (Oe.1 e).1,(Oe.1 e).2]
lemma SC.AR.p6(H:w.AR C M X F)(n:w.AR C M Y F) (o:w.Lo (Wv.jn X Y) 2 0):w.Zh C X Y F (fu M X) (fv M X) (fu M Y) (fv M Y):=by
 refine⟨⟨H.wL,n.wL,o⟩,H.vL,n.vL,(λi=>(M i).d (gD X Y i)),DO _ _ ?_,OO ?_⟩
 ·intro i j e
  rw[H.f2 (Oe.1 e).1,(Oe.1 e).2]
 filter_upwards[H.Lv,n.Lv,H.Ag] with i p J h
 exact h _ p _ J
abbrev SC.V4(w:SC ι) M a X:=w.p0 a (fu M X) (fv M X)
abbrev SC.mK(w:SC ι) C M a X:=Wv.jn (w.px C a X) (w.V4 M a X)
lemma SC.AR.mK(h:w.AR C M X F)(A:0<=a)(H:a<=1):w.SZ (w.mK C M a X) 0 (F a):=⟨(h.wL.s3 a A).lo.uz (LR _ _ _),(h.wL.s3 a A).hi.a6 (by
  obtain⟨κ,v,p,q,gl,n,_⟩:=h.wL.Zo
  have T:=((h.l0 gl.ll).p6 (h.cpy gl) n.f4).smt A H
  rw[gl.ll.px] at T
  change v.RA (v.p0 a (fu M X∘p) (fv M X∘p)) _ at T
  rw[gl.ll.p0] at T
  exact SC.Hi.d6 T (gl.ll.o0 _))⟩
lemma SC.AR.Zo(h:w.AR C M X F):∃(κ:Type)(v:SC κ)(p q:κ->ι),v.pE w p q∧v.AR (C∘p) (M∘p) (X∘q) F∧(v.o0 p).Lo (X∘q) 1 0:=by
 let⟨κ,v,p,q,g,L⟩:=D4 h.wL.f4
 exact⟨κ,v,p,q,g,h.cpy g,L⟩
end
section
open TrivSqZeroExt
variable{M:ι->AF}{U V T S:ι->Complex}
variable{j₁ j₂ j₃ j₄:ι->Jt}
abbrev ju C M (X:ι->Complex):=tj (cu C X) (fu M X)
abbrev jv C M (X:ι->Complex):=tj (cv C X) (fv M X)
abbrev js C M(X Y:ι->Complex):=(ju C M X-ju C M Y)*(jv C M X-jv C M Y)⁻¹
abbrev jd C M(X Y:ι->Complex):=(ju C M X-ju C M Y)*(jv C M X-jv C M Y)
@[simp] lemma jb(C:ι->Pu) M X Y:bC (js C M X Y)=sl C X Y:=by simp[js,ju,jv,sl,div_eq_mul_inv]
@[simp] lemma jV(C:ι->Pu) M X Y:bC (jd C M X Y)=cd C X Y:=by simp
@[simp] lemma jY C M (X Y:ι->Complex):d4 (jd C M X Y)=vK C X Y (fu M X) (fv M X) (fu M Y) (fv M Y):=by
 simp only[jd,ju,jv,Zm,bb,Dt,lj,LJ,vK]
 ring
lemma SC.Dy.tj(h:w.Dy f)(e:w.Dy g):w.Dy (NY.Wv.tj f g):=h.op e (λx y=>inl x+inr y)
lemma SC.AR.ou(h:w.AR C M X F):w.O (ju C M X) 0:=Oj (by simpa only[ju,lj] using h.wL.bu) (by simpa only[ju,LJ] using h.bu)
lemma SC.AR.ov(h:w.AR C M X F):w.O (jv C M X) 0:=Oj (by simpa only[jv,lj] using h.wL.bv) (by simpa only[jv,LJ] using h.bv)
lemma SC.AR.du(h:w.AR C M X F):(w.o0 X).Dy (ju C M X):=(h.wL.pN.du _).tj h.vL.df
lemma SC.AR.dv(h:w.AR C M X F):(w.o0 X).Dy (jv C M X):=(h.wL.pN.dv _).tj h.vL.dg
structure SC.Du(w:SC ι)(C:ι->Pu)(M:ι->AF) (X Y:ι->Complex)(F:Real->Real):Prop where
 ll:w.AR C M X F
 right:w.AR C M Y F
 f4:w.Lo (Wv.jn X Y) 2 0
lemma SC.Du.e3(e:w.Du C M X Y F):w.Ed C X Y F:=⟨e.ll.wL,e.right.wL,e.f4⟩
abbrev SC.Du.p6(e:w.Du C M X Y F):=e.ll.p6 e.right e.f4
lemma SC.Du.l0(e:w.Du C M X Y F)(gl:v.L0 w p):v.Du (C∘p) (M∘p) (X∘p) (Y∘p) F:=⟨e.ll.l0 gl,e.right.l0 gl,e.f4.l0 gl⟩
lemma SC.Du.iv(e:w.Du C M X Y F):w.I (bC (jv C M X-jv C M Y)) 0:=by simpa using e.e3.iv
lemma SC.Du.c4(e:w.Du C M X Y F)(i:(w.o0 x).Dy X)(j:(w.o0 x).Dy Y):(w.o0 x).CV (js C M X Y):=by
 have a:(w.o0 x).CV _:=⟨e.ll.du.mj i,e.ll.ou⟩
 have B:(w.o0 x).CV _:=⟨e.right.du.mj j,e.right.ou⟩
 have A:(w.o0 x).CV _:=⟨e.ll.dv.mj i,e.ll.ov⟩
 have b:(w.o0 x).CV _:=⟨e.right.dv.mj j,e.right.ov⟩
 exact(a.sub B).mul ((A.sub b).i2 e.iv)
lemma SC.Du.FIN(e:w.Du C M X Y F) (A:0<=a)(B:0<=b)(H:a+b<=1):(w.o0 (Wv.jn Y (w.px C a X))).Hi (w.ob (a+b) (jd C M X Y)) 0 (F b/2):=by
 rw[SC.ob,jV,jY]
 exact e.p6.FIN A B H
abbrev SC.zq(w:SC ι) a:=tj (O3 (w.R a)) 0
lemma SC.zA(w:SC ι)(a:Real):w.Dy (w.zq a):=by
 apply DO
 intro i j e
 simp only[SC.zq,tj,O3,SC.R,Pi.zero_apply,bx e]
lemma SC.zr(w:SC ι) a:w.O (w.zq a) a:=by
 apply Oj
 ·rw[SC.zq,lj]
  exact(XR w _).of_le (Eventually.of_forall λ_=>(Cr _).le)
 rw[SC.zq,LJ]
 exact Oz _ _
lemma zI(w:SC ι) j a b:w.RA (w.ob b (w.zq a*j)) (w.ob (a+b) j):=by
 apply kj
 intro κ v p q g n
 let H:=((w.zr a).l0 g.ll).mul (g.ob n)
 rw[show a+-(a+b)=-b by ring] at H
 apply H.c1
 filter_upwards[g.sJ (w.zA a)] with i h
 simp only[Fa,Pi.mul_apply,Pi.sub_apply] at h⊢
 rw[h,mul_sub]
lemma zB(w:SC ι) a b f g (u:w.Dy g):w.RA (w.c0 (a+b) f) (w.c0 b (bC (w.zq a)*(f-g))):=by
 apply dT
 intro κ v p q G H
 let n:v.O ((f∘p-f∘q)*(bC (w.zq a)∘p)) (-b):=by
  apply(G.eq H).c1
  filter_upwards[G.sJ u,G.sJ ((w.zA a).map fst)] with i h J
  change bC (w.zq a) (p i)=bC (w.zq a) (q i) at J
  simp only[Fa,Pi.mul_apply,Pi.sub_apply] at h⊢
  rw[h,J]
  ring
 simpa only[show-b-a=-(a+b) by ring] using n.d9 ((by
  rw[SC.zq,lj]
  exact(U5 _ _).O8:w.I (bC (w.zq a)) a).l0 G.ll)
abbrev SC.zu(w:SC ι) C M a Z X:=w.zq a*(ju C M Z-ju C M X)
abbrev SC.zv(w:SC ι) C M a Z X:=w.zq a*(jv C M Z-jv C M X)
structure SC.BF(w:SC ι)(C:ι->Pu)(M:ι->AF)(F:Real->Real) (a:Real)(Z X:ι->Complex):Prop where
 center:w.AR C M X F
 rH:w.AR C M Z F
 co:w.mK C M a Z=w.mK C M a X
lemma SC.BF.px(h:w.BF C M F a Z X):w.px C a Z=w.px C a X:=funext λi=>congrArg Pf (congrFun h.co i)
lemma SC.BF.u(h:w.BF C M F a Z X):w.O (ju C M Z-ju C M X) (-a):=by
 apply Oj
 ·rw[bb,ju,lj,lj]
  exact Br (Eventually.of_forall λi=>congrArg Pf (congrFun h.px i))
 rw[Dt,ju,LJ,LJ]
 exact Br (Eventually.of_forall λi=>congrArg Pf (congrArg Ps (congrFun h.co i)))
lemma SC.BF.vv(h:w.BF C M F a Z X):w.O (jv C M Z-jv C M X) (-a):=by
 apply Oj
 ·rw[bb,jv,lj,lj]
  exact Br (Eventually.of_forall λi=>congrArg Ps (congrFun h.px i))
 rw[Dt,jv,LJ,LJ]
 exact Br (Eventually.of_forall λi=>congrArg Ps (congrArg Ps (congrFun h.co i)))
lemma SC.BF.zu(h:w.BF C M F a Z X):w.O (w.zu C M a Z X) 0:=by simpa[add_neg_cancel] using(w.zr a).mul h.u
lemma SC.BF.zv(h:w.BF C M F a Z X):w.O (w.zv C M a Z X) 0:=by simpa[add_neg_cancel] using(w.zr a).mul h.vv
lemma SC.BF.sX(h:w.BF C M F a Z X)(e:(w.o0 x).Dy X) (u:(w.o0 x).Lo Z 1 (-(F a)))(A:0<a):w.SX x (w.zu C M a Z X) (w.zv C M a Z X) (F 1/2) a:=by
 refine⟨half_pos (h.center.wL.pos 1 one_pos),A,h.zu,h.zv,λb B _=>?_⟩
 let H:(w.o0 x).Lo (w.p0 b (bC (w.zu C M a Z X)) (bC (w.zv C M a Z X))) 0 (F b):=by
  apply SC.Lo.uz _ (by
   simp only[SC.zu,SC.zv,bA,bb,ju,jv,lj]
   have H:=zB (w.o0 x) a b (cu C Z) (cu C X) ((h.center.wL.pN.du X).mj e)
   have n:=zB (w.o0 x) a b (cv C Z) (cv C X) ((h.center.wL.pN.dv X).mj e)
   have o:=(H.S8 ((w.o0 x).c0 b (bC ((w.o0 x).zq a)*(cv C Z-cv C X)))).p0 (n.C8 ((w.o0 x).c0 b (bC ((w.o0 x).zq a)*(cu C Z-cu C X))))
   simp only[SC.zq,lj,Ovr] at o
   exact o)
  let n:=h.rH.wL.hi.a4 (h.rH.wL.s3 (a+b) (add_nonneg A.le B.le)).lo (h.rH.wL.pN.px _ _)
  let H:=n.C6 (rR w x _)
  rw[oj] at H
  let o:=u.yv H
  let⟨_,_,_,_,_,g,_⟩:=h.rH.wL.Zo
  rwa[sub_self,zero_sub,g.add A.le B.le,show-F a- -(F a+F b)=F b by ring] at o
 rwa[h.center.wL.l8 B.le,show F 1*b=F 1/2*b+F 1/2*b by ring] at H
lemma SC.BF.LH(h:w.BF C M F a Z X)(e:w.Du C M X Y F) (E:w.Du C M Z Y F)(H:(w.o0 x).Dy X)(n:(w.o0 x).Dy Y) (A:0<=a)(D:a+a<=1):(w.o0 x).Lh (w.zu C M a Z X) (w.zv C M a Z X) (js C M X Y) (F 1/2) a:=by
 refine⟨e.c4 H n,?_⟩
 intro b B o
 have p:=(E.FIN A B.le (by linarith)).uT (n.p0 (by rw[h.px];exact(e.ll.wL.pN.c6 _ _).mj H))
 rw[e.ll.wL.l8 B.le,show F 1*b/2=F 1/2*b by ring] at p
 have v:(w.o0 x).CV _:=⟨(e.ll.dv.mj H).op (e.right.dv.mj n) (·-·),e.ll.ov.sub e.right.ov⟩
 apply SC.Hi.uz p
 apply v.r8 e.iv
 have u:=dB (Sf (w.o0 x) (w.ob (a+b) (jd C M Z Y))) (SC.Hi.o0 ((((e.ll.du.mj H).op (e.right.du.mj n) (·-·)).op ((e.ll.dv.mj H).op (e.right.dv.mj n) (·-·)) (·*·))|>.ob (a+b)).s3.hi _)
 exact((show w.O ((jv C M X-jv C M Y)*(w.zu C M a Z X+js C M X Y*w.zv C M a Z X)-w.zq a*(jd C M Z Y-jd C M X Y)) (-b) by
  let H:=((w.zr a).mul (h.u.mul h.vv)).neg
  apply(H.mono (by linarith)).c1
  filter_upwards[e.iv.jM] with i P
  simp only[SC.zu,SC.zv,jd,js,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.inv_apply,Pi.one_apply] at P⊢
  linear_combination-(w.zq a i*(ju C M X i-ju C M Y i)*(jv C M Z i-jv C M X i))*P).ob.o0 _).trans (((zI w _ a b).o0 _).trans u)
lemma SC.BF.Zo(h:w.BF C M F a Z X)(e:w.Du C M X Y F) (d:(w.o0 x).Dy X)(p:(w.o0 x).Dy Y)(A:0<=a) (D:(w.o0 x).Lo Z 1 (-(F a))):w.Du C M Z Y F:=by
 refine⟨h.rH,e.right,?_⟩
 let B:=w.px C a X
 have o:(w.o0 x).Dy B:=(h.center.wL.pN.c6 _ _).mj d
 have u:=D.uT (p.p0 o)
 have H:=(e.right.wL.f4.C2 (e.e3.O7.s3 _ A).lo).C2 u
 rw[add_zero,one_add_one_eq_two,zero_add,add_neg_cancel] at H
 have n:=h.rH.wL.pN.px a Z
 rw[h.px] at n
 exact H.uz (((rR _ _ _).p0 (n.S8 _)).p0 (LR _ _ _))
lemma ABS(v:SC κ) p(x:ι->α):(v.o0 (x∘p)).o0 p=v.o0 p:=by
 rw[OVR]
 let a:=v.o0 p;let b:=x∘p;let c:a.Kj b:=(λ_ _ h=>congrArg x (Oe.1 h).2);refine SC.eqb rfl ?_ rfl rfl
 ext i j
 rw[(a.o0 b).M1,Oe,a.M1]
 exact and_iff_left_of_imp (λe=>c e)
lemma SC.AR.HB(h:w.AR C M X F)(A:0<=a)(H:a<=1):(w.o0 (w.mK C M a X)).Lo X 1 (-F a):=by simpa using h.wL.f4.HI (h.mK A H).hi
structure SC.RJ(w:SC ι)(C:ι->Pu)(M:ι->AF)(F:Real->Real) (x:ι->α)(X Y Z W T:ι->Complex):Prop where
 xy:w.Du C M X Y F
 xz:w.Du C M X Z F
 xw:w.Du C M X W F
 xt:w.Du C M X T F
 dx:(w.o0 x).Kj X
 dy:(w.o0 x).Dy Y
 dz:(w.o0 x).Dy Z
 dw:(w.o0 x).Dy W
 rH:(w.o0 x).Lo T 1 0
lemma SC.BF.Xc(h:w.BF C M F a T X)(n:a+a<=1)(A:0<=a) (d:(w.o0 x).Dy X)(D:(w.o0 x).Dy Y)(o:(w.o0 y).Lo T 1 (-F a)) (H:(w.o0 y).Dy x)(e:w.Du C M X Y F):(w.o0 x).Lh (w.zu C M a T X) (w.zv C M a T X) (js C M X Y) (F 1/2) a:=h.LH e (h.Zo e d D A (o.uT H)) d D A n
lemma SC.RJ.L7(s:w.RJ C M F x X Y Z W T)
  (gl:v.L0 (w.o0 x) p)(A:0<a)(O:a+a<=1):∃(τ:Type)(l:SC τ)(u:τ->κ)(U V:τ->Jt),l.L0 v u∧l.SX u U V (F 1/2) a∧l.Lh U V (js C M X Y∘p∘u) (F 1/2) a∧l.Lh U V (js C M X Z∘p∘u) (F 1/2) a∧l.Lh U V (js C M X W∘p∘u) (F 1/2) a∧∀{q:κ->ι},v.pE (w.o0 x) p q->(l.o0 u).Lh U V (js C M X T∘q∘u) (F 1/2) a:=by
 obtain⟨r,S,rfl⟩:∃r:SC κ,r.L0 w p∧v=r.o0 (x∘p):=by
  let d (i:ι):Finset κ:=if h:∃j,p j=i then v.b4 h.choose else ∅
  let I (i:κ):=(w.b4 (p i)).biUnion d
  have H (i j):j∈I i↔w.b4 (p i)=w.b4 (p j):=by
   constructor
   ·intro h
    obtain⟨k,K,J⟩:=Fb.1 h
    by_cases Q:∃j,p j=k
    ·rw[show d k=v.b4 Q.choose from dif_pos Q,v.M1,gl.F4,Oe,Q.choose_spec] at J
     exact((w.M1 _ _).1 K).t J.1
    rw[show d k=∅ from dif_neg Q] at J
    exact False.elim (tp _ J)
   intro h
   have Q:∃k,p k=p j:=⟨j,rfl⟩
   refine Fb.2 ⟨p j,(w.M1 _ _).2 h,?_⟩
   rw[show d (p j)=v.b4 Q.choose from dif_pos Q,v.M1,gl.F4,Q.choose_spec]
  have B (i j:κ):I i=I j↔w.b4 (p i)=w.b4 (p j):=by
   constructor
   ·intro h
    exact(H _ _).1 (h.s ▸ ((H j j).2 rfl):j∈I i)
   intro h
   unfold I
   rw[h]
  let r:SC κ:=⟨v.U,I,λi j=>(H i j).t (B i j).symm,v.n,v.L,λ{i j} e=>(gl.n i).t ((w.cn ((B i j).1 e)).t (gl.n j).s),λ{i j} e=>(gl.L i).t ((w.cl ((B i j).1 e)).t (gl.L j).s),v.np,v.lp⟩
  have f:r.L0 w p:=⟨gl.l5,B,gl.n,gl.L⟩
  refine⟨r,f,SC.eqb rfl ?_ rfl rfl⟩
  ext i j
  rw[v.M1,(r.o0 (x∘p)).M1,Oe,f.F4,gl.F4,Oe];rfl
 obtain⟨τ,l,u,U,y,hf,L⟩:=(let b:=s.xy.ll;let c:a<=1:=(by linarith);show ∃(τ:Type)(l:SC τ)(u:τ->κ)(T:τ->Complex),l.L0 r u/\l.BF (C∘p∘u) (M∘p∘u) F a T (X∘p∘u)∧(l.o0 u).Lo T 1 (-F a) by
  let t:=r;let z:=w.mK C M a X;let E:=(b.HB A.le c);obtain⟨τ,l,u,q,n,hc,B,L⟩:∃(τ:Type)(l:SC τ)(u:τ->κ)(q:τ->ι),l.L0 t u∧l.pE w (p∘u) q∧z∘(p∘u)=z∘q∧(l.o0 u).Lo (X∘q) 1 (-F a):=by
   let A (i:κ):=(w.o0 z).b4 (p i)
   let m:∀r<(-F a),∀s∈w.F,∀ᶠ i in t.F,t.aJ 1 r i<=#(((A i).filter (·∈s)).image X):=by
    intro r o s hs
    filter_upwards[S.l5.e (E _ o s hs)] with i hi
    rw[S.aJ]
    exact hi
   let⟨τ,l,u,q,g,f,n,L⟩:=E9 (A:=A) (G:=w.F) m
   let H (i:τ):=Oe.1 (((w.o0 z).M1 ..).1 (n i))
   let Q (i:τ):=(H i).1
   exact⟨τ,l,u,q,g,⟨S.comp g,(S.comp g).o1 f Q,Q⟩,funext λi=>(H i).2,L⟩
  refine⟨τ,l,u,X∘q,n,⟨b.l0 hc.ll,b.cpy hc,?_⟩,L⟩
  have H:l.mK (C∘(p∘u)) (M∘(p∘u)) a (X∘(p∘u))=w.mK C M a X∘(p∘u):=by
   unfold SC.mK
   rw[hc.ll.px,show l.V4 (M∘(p∘u)) a (X∘(p∘u))=w.V4 M a X∘(p∘u)
    from hc.ll.p0 a (fu M X) (fv M X)]
   rfl
  rw[H,B,b.wL.pN.f2.eq hc,b.f2.eq hc]
  unfold SC.mK
  rw[hc.right.px,show l.V4 (M∘q) a (X∘q)=w.V4 M a X∘q
   from hc.right.p0 a (fu M X) (fv M X)]
  rfl)
 let P:=p∘u
 let B:=x∘P
 have n:=S.comp y
 have dx:(l.o0 B).Dy (X∘P):=s.dx.dep.l0 (n.o0 x)
 have dy:=s.dy.l0 (n.o0 x)
 have dz:=s.dz.l0 (n.o0 x)
 have dw:=s.dw.l0 (n.o0 x)
 have D:(l.o0 u).Dy B:=DO _ _ λe=>congrArg (x∘p) (Oe.1 e).2
 let o:=l.zu (C∘P) (M∘P) a U (X∘P)
 let J:=l.zv (C∘P) (M∘P) a U (X∘P)
 have hb:(l.o0 B).o0 u=l.o0 u:=ABS l u (x∘p)
 refine⟨τ,l.o0 B,u,o,J,y.o0 (x∘p),?_,hf.Xc O A.le dx dy L D (s.xy.l0 n),hf.Xc O A.le dx dz L D (s.xz.l0 n),hf.Xc O A.le dx dw L D (s.xw.l0 n),?_⟩
 ·have hs:=hf.sX (dx.mj D) L A
  refine⟨hs.dim,hs.pos,hs.ou,hs.ol,?_⟩
  rw[hb]
  exact hs.m0
 intro q hq
 rw[hb]
 obtain⟨hc,he⟩:r.pE w p q∧x∘p=x∘q:=by
  have H i:=Oe.1 (hq.a2 i)
  exact⟨⟨S,S.o1 hq.right.l5 (λi=>(H i).1),λi=>(H i).1⟩,funext λi=>(H i).2⟩
 have gx:X∘p=X∘q:=funext λi=>s.dx (Oe.2 ⟨hc.a2 i,congrFun he i⟩)
 have hu:l.pE w (p∘u) (q∘u):=⟨hc.ll.comp y,hc.right.comp y,λ_i=>hc.a2 _⟩
 have K:X∘P=X∘(q∘u):=funext λi=>congrFun gx (u i)
 have hy:(l.o0 u).Dy (T∘q∘u):=DO _ _ λe=>congrArg (T∘q) (Oe.1 e).2
 have H:l.Du (C∘P) (M∘P) (X∘P) (T∘(q∘u)) F:=by
  rw[s.xt.ll.wL.pN.f2.eq hu,s.xt.ll.f2.eq hu,K]
  exact s.xt.l0 hu.right
 have hv:=hf.LH H (hf.Zo H (dx.mj D) hy A.le L) (dx.mj D) hy A.le O
 have he':js (C∘P) (M∘P) (X∘P) (T∘q∘u)=js C M X T∘q∘u:=by
  rw[K,show C∘P=C∘(q∘u) from s.xt.ll.wL.pN.f2.eq hu,show M∘P=M∘(q∘u) from s.xt.ll.f2.eq hu]
  rfl
 rw[←he']
 exact hv
lemma SC.Th.d2(h:w.Th C X Y Z F) M:w.I (bC (js C M X Y-js C M X Z)) 0:=by rw[bb,jb,jb];exact h.Tr
lemma SC.RJ.pnY(s:w.RJ C M F x X Y Z W T):w.Th C X Y T F:=⟨s.xy.e3,s.xt.right.wL,s.rH.uT (s.dx.dep.p0 s.dy)⟩
lemma SC.RJ.pnZ(s:w.RJ C M F x X Y Z W T):w.Th C X Z T F:=⟨s.xz.e3,s.xt.right.wL,s.rH.uT (s.dx.dep.p0 s.dz)⟩
lemma SC.RJ.L8(s:w.RJ C M F x X Y Z W T):w.Th C X W T F:=⟨s.xw.e3,s.xt.right.wL,s.rH.uT (s.dx.dep.p0 s.dw)⟩
lemma SC.RJ.M8(s:w.RJ C M F x X Y Z W T)(H:w.Th C X Y Z F) (n:w.Th C X Y W F)(o:w.Th C X Z W F):(w.o0 x).ur (js C M X Y) (js C M X Z) (js C M X W) (js C M X T):=by
 refine⟨⟨s.xy.c4 s.dx.dep s.dy,s.xz.c4 s.dx.dep s.dz,s.xw.c4 s.dx.dep s.dw,H.swap.r4.d2 M,o.d2 M,n.swap.r4.d2 M⟩,(let a:=s.xt;(a.ll.ou.sub a.right.ou).t3 ((a.ll.ov.sub a.right.ov).ji a.iv)),s.pnY.swap.r4.d2 M,s.pnZ.d2 M,s.L8.d2 M⟩
abbrev rtt C M (X Y Z W T:ι->Complex):=rJ (js C M X Y) (js C M X Z) (js C M X W) (js C M X T)
lemma SC.RJ.rsl(s:w.RJ C M F x X Y Z W T)(H:w.Th C X Y Z F) (n:w.Th C X Y W F)(o:w.Th C X Z W F):1<=F 1/2∧w.S0 (d4 (rtt C M X Y Z W T)):=by
 have u:(w.o0 x).WS T (js C M X Y) (js C M X Z) (js C M X W) (js C M X T) (F 1/2) (1/2):=by
  refine⟨half_pos (s.xy.ll.wL.pos 1 one_pos),by norm_num,⟨s.rH,s.xt.right.wL.hi.o0 _⟩,s.M8 H n o,?_,λa A _=>let b:=s.xt;by
    rw[jb,show F 1/2*a=F 1*a/2 by ring,←b.ll.wL.l8 A.le]
    have o:=((b.e3.rys a).trans (((b.ll.wL.pN.px a X).S8 T).p0 ((b.ll.wL.pN.px a T).C8 X))).To
    have H:=(b.right.wL.hi.o0 X).a4 (b.e3.Slp A).lo o
    rw[←oj,zero_sub] at H
    have n:=H.C6 ((s.dx.dep.rk.S8 (w.RY C a X T)).p0 (rR _ _ _))
    rw[oj] at n
    have g:=s.rH.yv n
    rw[sub_self,zero_sub,neg_neg] at g
    exact g,λgl=>s.L7 gl (by norm_num) (by norm_num)⟩
  rw[←oj]
  exact(s.xt.c4 (by rw[oj];exact s.dx.dep.o0 T) (DO _ _ λe=>congrArg Ps (Oe.1 e).2)).f2
 exact u.rsl
abbrev f9(X Y Z W:ι->Complex):=Wv.jn (Wv.jn (Wv.jn X Y) Z) W
structure SC.Qr(w:SC ι)(C:ι->Pu)(M:ι->AF)(F:Real->Real) (X Y Z W:ι->Complex):Prop where
 o2:w.AR C M X F
 T4:w.AR C M Y F
 T7:w.AR C M Z F
 yW:w.AR C M W F
 f4:w.Lo (f9 X Y Z W) 4 0
structure SC.Qt(w:SC ι)(C:ι->Pu)(M:ι->AF)(F:Real->Real) (X Y Z W T:ι->Complex):Prop where
 f0:w.Qr C M F X Y Z W
 E3:w.AR C M T F
 rH:(w.o0 (f9 X Y Z W)).Lo T 1 0
lemma SC.Qr.swap(h:w.Qr C M F X Y Z W):w.Qr C M F Y X Z W:=by
 have r:=Sf w (f9 Y X Z W)
 exact⟨h.T4,h.o2,h.T7,h.yW,h.f4.uz (((r.fst.fst.snd.p0 r.fst.fst.fst).p0 r.fst.snd).p0 r.snd)⟩
lemma SC.Qr.m5(h:w.Qr C M F X Y Z W):w.Qr C M F X Z Y W:=by
 have r:=Sf w (f9 X Z Y W)
 exact⟨h.o2,h.T7,h.T4,h.yW,h.f4.uz (((r.fst.fst.fst.p0 r.fst.snd).p0 r.fst.fst.snd).p0 r.snd)⟩
lemma SC.Qr.f1(h:w.Qr C M F X Y Z W):w.Qr C M F X Y W Z:=by
 have r:=Sf w (f9 X Y W Z)
 exact⟨h.o2,h.T4,h.yW,h.T7,h.f4.uz ((r.fst.fst.p0 r.snd).p0 r.fst.snd)⟩
lemma SC.Qr.l0(h:w.Qr C M F X Y Z W)(gl:v.L0 w p):v.Qr (C∘p) (M∘p) F (X∘p) (Y∘p) (Z∘p) (W∘p):=⟨h.o2.l0 gl,h.T4.l0 gl,h.T7.l0 gl,h.yW.l0 gl,h.f4.l0 gl⟩
abbrev SC.Qr.TRI(h:w.Qr C M F X Y Z W):=show w.Lo _ 3 0 by
 let H:=(h.f4.swap.RZ h.yW.wL.hi).F5
 norm_num at H
 exact H
lemma SC.Qr.p0(h:w.Qr C M F X Y Z W):w.Du C M X Y F:=by
 have H:=(h.TRI.swap.RZ h.T7.wL.hi).F5
 norm_num at H
 exact⟨h.o2,h.T4,H⟩
lemma SC.Qr.AE(h:w.Qr C M F X Y Z W):w.Th C X Y Z F:=by
 let H:=h.TRI.RZ (h.o2.wL.hi.p0 h.T4.wL.hi)
 norm_num at H
 exact⟨h.p0.e3,h.T7.wL,H⟩
lemma SC.Qt.swap(h:w.Qt C M F X Y Z W T):w.Qt C M F Y X Z W T:=by
 have r:=Sf w (f9 X Y Z W)
 exact⟨h.f0.swap,h.E3,h.rH.C6 (((r.fst.fst.snd.p0 r.fst.fst.fst).p0 r.fst.snd).p0 r.snd)⟩
abbrev SC.Qt.rQ(h:w.Qt C M F X Y Z W T):=show w.RJ C M F _ X Y Z W T by
 let t:=h.f0.o2.wL.f4.C2 (h.rH.C6 (Sf w (f9 X Y Z W)).fst.fst.fst)
 norm_num at t
 refine⟨h.f0.p0,h.f0.m5.p0,h.f0.f1.m5.p0,⟨h.f0.o2,h.E3,t⟩,λ_ _ e=>congrArg (λu=>u.1.1.1) (Oe.1 e).2,DO _ _ λe=>congrArg (λu=>u.1.1.2) (Oe.1 e).2,DO _ _ λe=>congrArg (λu=>u.1.2) (Oe.1 e).2,DO _ _ λe=>congrArg Ps (Oe.1 e).2,h.rH⟩
abbrev SC.Qt.rh(h:w.Qt C M F X Y Z W T):=h.rQ.rsl h.f0.AE h.f0.f1.AE h.f0.m5.f1.AE
lemma SC.Du.tou(h:w.Du C M X Y F):∃(κ:Type)(v:SC κ)(p:κ->ι)(Z W:κ->Complex),v.L0 w p∧v.Qr (C∘p) (M∘p) F (X∘p) (Y∘p) Z W:=by
 let⟨κ,v,p,q,gl,B,H⟩:∃(κ:Type)(v:SC κ)(p q:κ->ι),v.pE w p q/\v.Th (C∘p) (X∘p) (Y∘p) (X∘q) F∧v.AR (C∘p) (M∘p) (X∘q) F:=by
  obtain⟨κ,v,p,q,gl,H,L⟩:=h.ll.Zo
  exact⟨κ,v,p,q,gl,⟨h.e3.l0 gl.ll,H.wL,L.lV gl.ll (Wv.jn X Y)⟩,H⟩
 let⟨τ,l,u,r,n,A,L⟩:=H.Zo
 let T:=(B.xL.l0 n.ll).C2 (L.lV n.ll (Wv.jn ((Wv.jn (X∘p) (Y∘p))) (X∘q)))
 norm_num at T
 let o:=gl.ll.comp n.ll
 exact⟨τ,l,p∘u,X∘q∘u,X∘q∘r,o,⟨h.ll.l0 o,h.right.l0 o,H.l0 n.ll,A,T⟩⟩
def SC.dom(w:SC ι):Subring (ι->Complex) where
 carrier:={f|w.O f 0}; add_mem':=λu hg=>SC.O.add u hg
 mul_mem':=λu hg=>SC.O.t3 u hg
 one_mem':=Oc w (1:Complex)
 zero_mem':=Oz _ _
 neg_mem':=λu=>SC.O.neg u
def SC.N9(w:SC ι):Ideal w.dom where
 carrier:={f|w.S0 (f:ι->Complex)}; add_mem':=λu hg=>SC.S0.add u hg
 zero_mem':=S6 _
 smul_mem':=λc _ u=>SC.S0.bm u c.2
lemma SC.I.Rz(h:w.I f 0):w.O f⁻¹ 0:=by simpa[neg_zero] using h.i2
lemma SC.I.Prd(h:w.I f 0):w.S0 (1-f⁻¹*f):=by
 apply(S6 w).c1
 filter_upwards[h.ne] with i H
 simp[H]
instance (w:SC ι):w.N9.IsMaximal:=by
 apply Ideal.isMaximal_iff.2
 constructor
 ·intro h
  obtain⟨_,H⟩:=(show w.S0 (1:ι->Complex) from h).lt one_pos|>.exists
  simp at H
 intro J f h T o
 have n:=(sW w f.1).rl T
 let g:w.dom:=⟨f.1⁻¹,n.Rz⟩
 have u:1-g*f∈w.N9:=n.Prd
 simpa only[sub_add_cancel] using J.add_mem (h u) (J.mul_mem_left g o)
def SC.KR(w:SC ι):=w.dom ⧸ w.N9
instance (w:SC ι):Field w.KR:=Ideal.Quotient.field _
def SC.red(w:SC ι):w.dom→+*w.KR:=Ideal.Quotient.mk _
def SC.Cns(w:SC ι):Complex→+*w.dom where
 toFun z:=⟨λ_=>z,Oc w z⟩
 map_zero':=rfl
 map_one':=rfl
 map_add' _ _:=rfl
 map_mul' _ _:=rfl
instance (w:SC ι):CharZero w.KR:=by
 let m:=w.red.comp w.Cns
 constructor
 intro i j h
 have H:m (i:Complex)=m (j:Complex):=by simpa only[map_natCast] using h
 exact_mod_cast m.injective H
def SC.ev(w:SC ι)(f:ι->Complex):w.KR:=if h:w.O f 0 then w.red ⟨f,h⟩ else 0
lemma SC.O.ev(h:w.O f 0):w.ev f=w.red ⟨f,h⟩:=dif_pos h
lemma SC.O.eq(h:w.O f 0)(e:w.O g 0):w.ev f=w.ev g↔w.S0 (f-g):=by
 rw[h.ev,e.ev]
 exact Ideal.Quotient.eq
lemma SC.O.eq0(h:w.O f 0):w.ev f=0↔w.S0 f:=by
 rw[h.ev]
 exact Ideal.Quotient.eq_zero_iff_mem
abbrev SC.S0.ev(h:w.S0 f):=h.rt.eq0.2 h
lemma SC.I.n3(h:w.I f 0)(F:w.O f 0):w.ev f≠0:=λe=>(F.eq0.1 e).n5 h
lemma SC.uO(h:w.ev f≠0):w.I f 0:=(sW w f).rl λe=>h e.ev
@[simp] lemma SC.EZ(w:SC ι):w.ev 0=0:=(S6 w).ev
@[simp] lemma SC.vo(w:SC ι):w.ev 1=1:=(SC.O.ev (w:=w) (f:=1) _).t w.red.map_one
lemma SC.O.P3(h:w.O f 0)(e:w.O g 0):w.ev (f+g)=w.ev f+w.ev g:=by
 rw[(h.add e).ev,h.ev,e.ev,←map_add]
 rfl
lemma SC.O.m1(h:w.O f 0)(e:w.O g 0):w.ev (f-g)=w.ev f-w.ev g:=by
 rw[(h.sub e).ev,h.ev,e.ev,←map_sub]
 rfl
lemma SC.O.o3(h:w.O f 0):w.ev (-f)=-w.ev f:=by
 rw[h.neg.ev,h.ev,←map_neg]
 rfl
lemma SC.O.product(h:w.O f 0)(e:w.O g 0):w.ev (f*g)=w.ev f*w.ev g:=by
 rw[(h.t3 e).ev,h.ev,e.ev,←map_mul]
 rfl
lemma SC.I.i3(h:w.I f 0)(F:w.O f 0):w.ev f⁻¹=(w.ev f)⁻¹:=by
 apply eq_inv_of_mul_eq_one_left
 rw[←h.Rz.product F]
 let H:=((show w.O _ 0 from Oc _ _).eq (h.Rz.t3 F)).2 h.Prd
 exact H.s.t w.vo
lemma SC.O.DVD(h:w.O f 0)(e:w.O g 0)(k:w.I g 0):w.ev (f/g)=w.ev f/w.ev g:=by rw[div_eq_mul_inv,div_eq_mul_inv,h.product k.Rz,k.i3 e]
def SC.Hr(w:SC ι):Subfield w.KR where
 carrier:={u|∃f:ι->Complex,w.Dy f∧w.O f 0∧w.ev f=u}
 zero_mem':=⟨0,DO _ _ λ_=>rfl,Oz _ _,w.EZ⟩
 one_mem':=⟨1,DO _ _ λ_=>rfl,Oc w (1:Complex),w.vo⟩; add_mem':=by
  rintro _ _ ⟨f,df,J,rfl⟩⟨g,dg,L,rfl⟩
  exact⟨f+g,df.op dg (·+·),J.add L,J.P3 L⟩
 neg_mem':=by
  rintro _ ⟨f,df,J,rfl⟩
  exact⟨-f,df.op df (λa _=>-a),J.neg,J.o3⟩
 mul_mem':=by
  rintro _ _ ⟨f,df,J,rfl⟩⟨g,dg,L,rfl⟩
  exact⟨f*g,df.op dg (·*·),J.t3 L,J.product L⟩
 inv_mem':=by
  rintro _ ⟨f,df,J,rfl⟩
  by_cases z:w.ev f=0
  ·rw[z,inv_zero]
   exact⟨0,DO _ _ λ_=>rfl,Oz _ _,w.EZ⟩
  have U:=SC.uO z
  exact⟨f⁻¹,df.op df (λa _=>a⁻¹),U.Rz,U.i3 J⟩
lemma SC.Dy.Hr(h:w.Dy f)(e:w.O f 0):w.ev f∈w.Hr:=⟨f,h,e,rfl⟩
lemma SC.VD{u}(h:u∈w.Hr):∃f:ι->Complex,w.Dy f∧w.O f 0∧w.ev f=u:=h
lemma SC.Ho{u:w.KR}(h:u∈w.Hr)(x:ι->α):u∈(w.o0 x).Hr:=by
 obtain⟨f,T,t,rfl⟩:=SC.VD h
 exact(T.o0 x).Hr t
def sK{K:Type}[Field K](x y z t u v a b:K):=((t-x)*(v-a)+(b-u)*(y-z))*((y-t)*(z-x))=((t-x)*(y-z))*((y-t)*(a-u)+(v-b)*(z-x))
lemma SC.O.jR(h:w.O j₁ 0)(e:w.O j₂ 0)(u:w.I (bC j₂) 0):w.ev (d4 (j₁*j₂⁻¹))=(w.ev (d4 j₁)-w.ev (bC j₁)/w.ev (bC j₂)*w.ev (d4 j₂))/w.ev (bC j₂):=by
 rw[Zm,(h.b0.t3 (e.ji u).d0).P3 (h.d0.t3 (e.ji u).b0),h.b0.product (e.ji u).d0,h.d0.product (e.ji u).b0,XD,ZP,((u.Rz.t3 e.d0).t3 u.Rz).o3,(u.Rz.t3 e.d0).product u.Rz,u.Rz.product e.d0,u.i3 e.b0]
 simp[div_eq_mul_inv]
 ring
abbrev SC.O.uj(h:w.O j₁ 0)(e:w.O j₂ 0):=show w.ev (d4 _)=_ by rw[Zm,(h.b0.t3 e.d0).P3 (h.d0.t3 e.b0),h.b0.product e.d0,h.d0.product e.b0]
lemma SC.ur.dff(h:w.ur j₁ j₂ j₃ j₄)(H:w.S0 (d4 (rJ j₁ j₂ j₃ j₄))):sK (w.ev (bC j₁)) (w.ev (bC j₂)) (w.ev (bC j₃)) (w.ev (bC j₄)) (w.ev (d4 j₁)) (w.ev (d4 j₂)) (w.ev (d4 j₃)) (w.ev (d4 j₄)):=by
 let a:=h.rt.sub h.x.rt
 let b:=h.y.rt.sub h.z.rt
 let c:=h.y.rt.sub h.rt
 let d:=h.z.rt.sub h.x.rt
 let s:w.ev _*w.ev (bC ((j₂-j₄)*(j₃-j₁)))=w.ev (bC _)*w.ev (d4 ((j₂-j₄)*(j₃-j₁))):=by
  have H:=H.ev
  have n:=h.den.n3 (c.t3 d).b0
  rw[(a.t3 b).jR (c.t3 d) h.den,div_eq_zero_iff] at H
  have A:=sub_eq_zero.1 (H.rr n)
  rw[A]
  field_simp
 rw[a.uj b,c.uj d,bA,bA,a.b0.product b.b0,c.b0.product d.b0] at s
 simpa only[sK,Dt,bb,h.rt.b0.m1 h.x.rt.b0,h.rt.d0.m1 h.x.rt.d0,h.y.rt.b0.m1 h.z.rt.b0,h.y.rt.d0.m1 h.z.rt.d0,h.y.rt.b0.m1 h.rt.b0,h.y.rt.d0.m1 h.rt.d0,h.z.rt.b0.m1 h.x.rt.b0,h.z.rt.d0.m1 h.x.rt.d0] using s
end
end
end
section
variable{K:Type}[Field K]
section
structure ue(K:Type) where
 x:K
 y:K
 u:K
 v:K
structure lH(K:Type) where
 a:K
 b:K
 c:K
 d:K
 e:K
 f:K
 g:K
 h:K
variable{p q r s t:ue K}{A:Subfield K}{P:lH K}
structure ue.In(p:ue K)(A:Subfield K):Prop where
 x:p.x∈A
 y:p.y∈A
 u:p.u∈A
 v:p.v∈A
structure lH.In(P:lH K)(A:Subfield K):Prop where
 a:P.a∈A
 b:P.b∈A
 c:P.c∈A
 d:P.d∈A
 e:P.e∈A
 f:P.f∈A
 g:P.g∈A
 h:P.h∈A
def lH.U(P:lH K)(x y:K):=P.a+P.b*x+P.c*y+x*(P.g*x+P.h*y)
def lH.V(P:lH K)(x y:K):=P.d+P.e*x+P.f*y+y*(P.g*x+P.h*y)
def lH.Af(P:lH K)(t:ue K):=t.u=P.U t.x t.y∧t.v=P.V t.x t.y
def TR(p q r:ue K):=(p.x-q.x)*(r.y-q.y)-(p.y-q.y)*(r.x-q.x)
lemma vP{a b c d e f}(h:a∈A)(B:b∈A)(C:c∈A) (D:d∈A)(H:e∈A)(F:f∈A)(n:a*d-b*c≠0):∃i j:K,i∈A∧j∈A∧e=a*i+b*j∧f=c*i+d*j:=have m:=A.sub_mem (A.mul_mem h D) (A.mul_mem B C);by refine⟨(e*d-b*f)/(a*d-b*c),(a*f-e*c)/(a*d-b*c),A.div_mem (A.sub_mem (A.mul_mem H D) (A.mul_mem B F)) m,A.div_mem (A.sub_mem (A.mul_mem h F) (A.mul_mem H C)) m,?_,?_⟩<;>
  rw[←mul_div_assoc,←mul_div_assoc,←add_div,eq_div_iff n]<;>ring
lemma ue.In.A9(P:p.In A)(H:q.In A)(d:r.In A) (h:TR q p r≠0){u v w:K}(U:u∈A)(V:v∈A)(W:w∈A):∃a b c:K,a∈A∧b∈A∧c∈A∧u=a+b*p.x+c*p.y∧v=a+b*q.x+c*q.y∧w=a+b*r.x+c*r.y:=by
 let⟨b,c,B,C,e,f⟩:=vP (A.sub_mem H.x P.x) (A.sub_mem H.y P.y) (A.sub_mem d.x P.x) (A.sub_mem d.y P.y) (A.sub_mem V U) (A.sub_mem W U) h
 refine⟨u-b*p.x-c*p.y,b,c,A.sub_mem (A.sub_mem U (A.mul_mem B P.x)) (A.mul_mem C P.y),B,C,by ring,?_,?_⟩
 ·linear_combination e
 ·linear_combination f
lemma aj{i j a b c u v w z x y X Y U V:K} (h:x=X+i*(U-X)+j*(u-X))(H:y=Y+i*(V-Y)+j*(v-Y)) (W:w=a+b*X+c*Y)(Z:z=a+b*U+c*V):a+b*x+c*y=w+i*(z-w)+j*((a+b*u+c*v)-w):=by rw[h,H,W,Z];ring
end
section
variable{p q r s t:ue K}{A:Subfield K}{P:lH K}
lemma ue.In.com(J:p.In A)(D:q.In A)(G:r.In A) (h:TR q p r≠0){i j l m:K} (X:s.x=p.x+i*(q.x-p.x)+j*(r.x-p.x))(Y:s.y=p.y+i*(q.y-p.y)+j*(r.y-p.y)) (L:l∈A)(M:m∈A) {u v w z b c d:K}(C:u∈A)(F:v∈A)(E:w∈A) (B:b∈A)(y:c∈A) (Z:z-(u+i*(v-u)+j*(w-u))=(d-b)*(i*l)+(d-c)*(j*m)):∃a e f:K,a∈A∧e∈A∧f∈A∧u=a+e*p.x+f*p.y∧v-l*b=a+e*q.x+f*q.y∧w-m*c=a+e*r.x+f*r.y∧z-(i*l+j*m)*d=a+e*s.x+f*s.y:=by
 obtain⟨a,e,f,n,o,hf,H,g,k⟩:=J.A9 D G h C (A.sub_mem F (A.mul_mem L B)) (A.sub_mem E (A.mul_mem M y))
 grind
lemma ue.In.Gf(hp:p.In A)(n:q.In A)(o:r.In A)(hs:s.In A)
  (H:TR q p r≠0)(O:TR s p r≠0)(S:TR q p s≠0)
  (T:TR q s r≠0):∃P:lH K,P.In A∧P.Af p∧P.Af q∧P.Af r∧P.Af s:=by
 obtain⟨i,j,t,W,C,E,Z,F⟩:∃i j:K,i∈A∧j∈A∧i≠0∧j≠0/\s.x=p.x+i*(q.x-p.x)+j*(r.x-p.x)∧s.y=p.y+i*(q.y-p.y)+j*(r.y-p.y):=by
  obtain⟨i,j,t,J,e,I⟩:=vP (A.sub_mem n.x hp.x) (A.sub_mem o.x hp.x)
   (A.sub_mem n.y hp.y) (A.sub_mem o.y hp.y) (A.sub_mem hs.x hp.x) (A.sub_mem hs.y hp.y)
   (by rw[mul_comm (r.x-p.x)];exact H)
  refine⟨i,j,t,J,?_,?_,?_,?_⟩
  ·intro h
   apply O
   unfold TR
   rw[e,I,h]
   ring
  ·intro h
   apply S
   unfold TR
   rw[e,I,h]
   ring
  ·linear_combination e
  ·linear_combination I
 have Q:(s.x-q.x)*(s.y-r.y)-(s.x-r.x)*(s.y-q.y)≠0:=by
  convert T using 2
  unfold TR
  ring
 obtain⟨L,M,V,v,hu,hv⟩:=vP (A.sub_mem hs.x n.x) (A.sub_mem hs.x o.x)
  (A.sub_mem hs.y n.y) (A.sub_mem hs.y o.y)
  (A.sub_mem hs.u (A.add_mem (A.add_mem hp.u (A.mul_mem t (A.sub_mem n.u hp.u)))
   (A.mul_mem W (A.sub_mem o.u hp.u))))
  (A.sub_mem hs.v (A.add_mem (A.add_mem hp.v (A.mul_mem t (A.sub_mem n.v hp.v)))
   (A.mul_mem W (A.sub_mem o.v hp.v)))) Q
 let l:=L/i
 let m:=M/j
 have X:l∈A:=A.div_mem V t
 have Y:m∈A:=A.div_mem v W
 have x:i*l=L:=mul_div_cancel₀ _ C
 have y:j*m=M:=mul_div_cancel₀ _ E
 obtain⟨k,g,h,U,u,hh,k₁,k₂,w⟩:=hp.A9 n o H A.zero_mem X Y
 have B:i*l+j*m=k+g*s.x+h*s.y:=by
  rw[aj Z F k₁ k₂,←w];ring
 obtain⟨a,b,c,ha,hb,hc,eJ,eK,G,J⟩:=hp.com n o H Z F X Y
  hp.u n.u o.u n.x o.x (d:=s.x) (z:=s.u) (by rwa[x,y])
 obtain⟨d,e,f,hd,he,I,d₁,d₂,d₃,D⟩:=hp.com n o H Z F X Y
  hp.v n.v o.v n.y o.y (d:=s.y) (z:=s.v) (by rwa[x,y])
 refine⟨⟨a,b+k,c,d,e,f+k,g,h⟩,⟨ha,A.add_mem hb U,hc,hd,he,A.add_mem I U,u,hh⟩,?_,?_,?_,?_⟩
 ·simp only[lH.Af,lH.U,lH.V]
  constructor
  ·linear_combination eJ+p.x*k₁
  ·linear_combination d₁+p.y*k₁
 ·simp only[lH.Af,lH.U,lH.V]
  constructor
  ·linear_combination eK+q.x*k₂
  ·linear_combination d₂+q.y*k₂
 ·simp only[lH.Af,lH.U,lH.V]
  constructor
  ·linear_combination G+r.x*w
  ·linear_combination d₃+r.y*w
 simp only[lH.Af,lH.U,lH.V]
 constructor
 ·linear_combination J+s.x*B
 ·linear_combination D+s.y*B
def br(p q:ue K):=(p.x-q.x)/(p.y-q.y)
def T2(p q:ue K):=(p.u-q.u-br p q*(p.v-q.v))/(p.y-q.y)
def lH.Tr(P:lH K)(p:ue K)(x:K):=P.b*x+P.c-x*(P.e*x+P.f)+(p.x-x*p.y)*(P.g*x+P.h)
lemma lH.Trn(P:lH K)(p q:ue K)(n:p.y-q.y≠0):P.U p.x p.y-P.U q.x q.y-br p q*(P.V p.x p.y-P.V q.x q.y)=P.Tr p (br p q)*(p.y-q.y):=by
 have H:br p q*(p.y-q.y)=p.x-q.x:=div_mul_cancel₀ _ n
 unfold lH.Tr lH.U lH.V
 linear_combination-(P.b-br p q*P.e+(p.x-br p q*p.y)*P.g+(P.g*q.x+P.h*q.y))*H
abbrev lH.ang(j:P.Af p)(h:P.Af q)(n:p.y-q.y≠0):=show T2 p q=_ by
 unfold T2
 rw[j.1,j.2,h.1,h.2,div_eq_iff n]
 exact P.Trn p q n
lemma lH.trn(P:lH K)(p:ue K)(x y z t:K):sK x y z t (P.Tr p x) (P.Tr p y) (P.Tr p z) (P.Tr p t):=by
 let H (v:K):P.Tr p v=(P.c+p.x*P.h)+(P.b-P.f+p.x*P.g-p.y*P.h)*v+(-P.e-p.y*P.g)*v^2:=by unfold lH.Tr;ring
 simp only[H]
 unfold sK
 ring
lemma sK.unique{x y z t a b c d e:K}(h:sK x y z t a b c d) (g:sK x y z t a b c e)(H:y-x≠0)(f:y-z≠0)(i:z-x≠0):d=e:=by
 apply sub_eq_zero.1
 apply(mul_left_cancel₀ (mul_ne_zero (mul_ne_zero H f) i))
 rw[mul_zero]
 unfold sK at h g
 linear_combination h-g
def cZa(p q r s t:ue K):=sK (br p q) (br p r) (br p s) (br p t) (T2 p q) (T2 p r) (T2 p s) (T2 p t)
lemma BN(h:TR q p r≠0)(H:p.y-q.y≠0)(a:p.y-r.y≠0):br p r-br p q≠0:=by
 intro e
 apply h
 unfold TR
 linear_combination-(div_eq_div_iff a H).1 (sub_eq_zero.1 e)
lemma lH.sgh(Q:P.Af p)(c:P.Af q)(d:P.Af r)(S:P.Af s) (h:cZa p q r s t)(H:TR q p r≠0)(a:TR s p r≠0) (b:TR q p s≠0)(n:p.y-q.y≠0)(u:p.y-r.y≠0) (U:p.y-s.y≠0)(v:p.y-t.y≠0):(t.u-P.U t.x t.y)*(p.y-t.y)=(t.v-P.V t.x t.y)*(p.x-t.x):=by
 unfold cZa at h
 rw[lH.ang Q c n,lH.ang Q d u,lH.ang Q S U] at h
 have e:=h.unique (P.trn p _ _ _ _) (BN H n u) (BN a U u) (BN b n U)
 rw[T2,div_eq_iff v,←P.Trn p t v,Q.1,Q.2] at e
 have f:br p t*(p.y-t.y)=p.x-t.x:=div_mul_cancel₀ _ v
 linear_combination-(p.y-t.y)*e+(t.v-P.V t.x t.y)*f
end
end
end NY.Wv
end
end

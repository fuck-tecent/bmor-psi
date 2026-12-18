import Mathlib
import Conjectures.Erdos.P98.Part5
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
open Finset
open scoped Classical
namespace NY.Sign
section
open NY.Sw NY.Sw.oo
variable{X Y U P:Finset Complex}{n C B T K M N L r k m:Nat} {D:Finset Real}{E:Finset P1}
section
variable{ι:Type}{p:ι->Pl}{I J:Finset ι}{i j:ι}
lemma trm(o:Lb.IB.{0,0,0} P D n C B)(h:P8 n C B K) (a:#P<=n)(g:Ry p I n K)(t:ur ι)(b:t∈qd I):(∑z∈sx P,TRM p t z)*(K:Real)^4<=487*(n:Real)^6+if t∈qv I then(n:Real)^6*K^4 else 0:=by
 split
 ·exact(mul_le_mul_of_nonneg_right (by
  refine(Fs (λz _=>(le_abs_self _).t (ter p t.1.1 t.1.2 t.2.1 t.2.2 z))).t ?_
  rw[FN,nsmul_eq_mul,mul_one,xr,tw]
  exact pow_le_pow_left₀ (by simp) (by exact_mod_cast a) _) (by simp)).t (le_add_of_nonneg_left (by simp))
 rename_i c
 rw[add_zero]
 let u:=λF=>c (Fm.2 ⟨b,F⟩)
 let⟨l,H⟩:=Fp.1 b
 let⟨A,d⟩:=Fp.1 l
 let⟨e,f⟩:=Fp.1 H
 exact(mul_le_mul_of_nonneg_right (le_abs_self _) (by simp)).t (u7 o h a g A d e f u)
end
section
variable{w:Th Real}{u:Pl}{H G:Nat}{t:JT}{z:Th P1}
def e3(X:Finset Complex) d:=(X×ˢ X).filter (λt=>s0 t=d)
def T6(X:Finset Complex):=(X×ˢ X)×ˢ X
def Ur P(w:Th Real):=(sx P).filter (λz=>Em s0 z=w)
def Zk(u:Pl) w:=hK u.c (Em u.R w)
def n1 P u:=(oo.TR P).filter λt=>Zk u (S2 t)<0
def m0 P(u:Pl) w:=∑z∈Ur P w,u.t7 z
lemma trs P:oo.TR P⊆T6 P:=fp (λ_ h=>Fp.2 ⟨(Fo.1 h).1,(Fo.1 h).2.1⟩) (Subset.refl _)
lemma Wi P:#(T6 P)=#P^3:=by rw[T6,FC,FC];ring
lemma TP:t∈T6 P↔t.1.1∈P∧t.1.2∈P∧t.2∈P:=by simp[T6,Fp,and_assoc]
lemma Eb(h:SP P D n C) r:#(e3 P r)<=3*n:=by
 rw[mul_comm,←h.basic.s3]
 refine RD.lK Ps (λ_ a=>(Fp.1 (Fm.1 a).1).2) ?_
 intro x _
 refine(Fl Pf ?_ ?_).t (h.pA x r)
 ·intro t a
  let⟨a,c⟩:=Fm.1 a
  let⟨a,b⟩:=Fm.1 a
  exact Fm.2 ⟨(Fp.1 a).1,by rw[←c];exact b⟩
 intro t a v V e
 exact Pe e ((Fm.1 a).2.t (Fm.1 V).2.s)
lemma Uy P w:#(Ur P w)=#(e3 P w.1)*#(e3 P w.2.1)*#(e3 P w.2.2):=by
 rw[Ur,sx,qb,FC,FC,←mul_assoc]
 rfl
lemma HW(h:SP P D n C) w:#(Ur P w)<=27*n^3:=by
 rw[Uy]
 exact(NM (NM (Eb h _) (Eb h _)) (Eb h _)).t (le_of_eq (by ring))
lemma rpl(h:X⊆P) w:Ur X w⊆Ur P w:=ff _ (xT h)
lemma Mss(U:u.X⊆P) w:m0 P u w=#(Ur u.X w)*Zk u w:=by
 rw[m0,←sum_subset (rpl U w) (f:=u.t7) (λz Z b=>if_neg λh=>b (Fm.2 ⟨h,(Fm.1 Z).2⟩))]
 let a (z)(Z:z∈Ur u.X w):u.t7 z=Zk u w:=by
  let⟨Z,e⟩:=Fm.1 Z
  rw[Pl.TST Z,←e]
  rfl
 rw[fc rfl a,FN,nsmul_eq_mul]
lemma xj(h:SP P D n C) u w:|m0 P u w|<=27*(n:Real)^3:=by
 refine(nb ..).t ?_
 refine(Fs (s:=Ur P w) λz _=>u.Ws z).t ?_
 rw[FN,nsmul_eq_mul,mul_one]
 exact_mod_cast HW h w
def rF(X:Finset Complex) n G:=(X×ˢ X).filter (λt=>G*#(e3 X (s0 t))<n)
def ui(u:Pl):=(u.X×ˢ u.X).filter λt=>u.R (s0 t)=0
def f5(u:Pl):=(T6 u.X).filter (λt=>u.V t.1.1≠u.V t.1.2∧AE (u.V t.1.1) (u.V t.1.2) (u.V t.2)=0)
def WK u n G:=rF u.X n G∪ui u
lemma Hu(p:SP P D n C)(x:X⊆P) G:G*#(rF X n G)<=C*n^2:=by
 let W:=rF X n G
 let f (t)(a:t∈W):s0 t∈D:=by
  let⟨l,g⟩:=Fp.1 (Fm.1 a).1
  exact p.basic.c5 _ (x l) _ (x g)
 let e (d:Real):G*#(W.filter (λt=>s0 t=d))<=n:=by
  rcases(W.filter (λt=>s0 t=d)).eN with h|⟨t,a⟩
  ·simp[h]
  let⟨b,rfl⟩:=Fm.1 a
  exact(Nm _ (Fc (ff _ (Ff ..)))).t (Fm.1 b).2.le
 let c:=Fs (s:=D) (λd _=>e d)
 rw[←fm,Fe,FO f,FN,smul_eq_mul] at c
 exact c.t ((Nl _ p.s6).t (le_of_eq (by ring)))
lemma pnn(j:u.g0 n K){x}(b:x∈u.X):u.q*#(u.X.filter λy=>u.R (s0 (y,x))=0)<=2*(K*n):=by
 let L:=nV.filter (λz=>delta u.c z (u.V x)=0)
 let e:u.X.filter (λy=>u.R _=0)⊆u.X.filter (λy=>u.V y∈L):=by
  intro y h
  obtain⟨h,a⟩:=Fm.1 h
  exact Fm.2 ⟨h,Fm.2 ⟨FV _,(u.eval _ h _ b).s.t a⟩⟩
 apply No _ u.pos
 rw[←mul_assoc,←sq,←mul_assoc]
 exact(Nm _ (Fc e)).t ((Ck.t5 j L).t (Nl _ (Yd ..)))
lemma Flt(U:u.g0 n K)(f:#u.X<=n):u.q*#(f5 u)<=K*n^3:=by
 let Y:=u.X×ˢ u.X
 let i (t:P1):u.q*#((f5 u).filter λz=>z.1=t)<=K*n:=by
  rcases((f5 u).filter λz=>z.1=t).eN with h|⟨s,J⟩
  ·simp[h]
  let⟨c,rfl⟩:=Fm.1 J
  let b:=(Fm.1 c).2.1
  let L:=nV.filter (λz=>AE (u.V s.1.1) (u.V s.1.2) z=0)
  let C:#((f5 u).filter λz=>z.1=s.1)<=#(u.X.filter λy=>u.V y∈L):=by
   refine Fl Ps ?_ ?_
   ·intro t a
    let⟨a,v⟩:=Fm.1 a
    let⟨a,g⟩:=Fm.1 a
    exact Fm.2 ⟨(TP.1 a).2.2,Fm.2 ⟨FV _,by rw[←v];exact g.2⟩⟩
   intro t a z Z e
   exact Pe ((Fm.1 a).2.t (Fm.1 Z).2.s) e
  apply No _ u.pos
  rw[←mul_assoc,←sq]
  exact(Nm _ C).t ((Ck.t5 U L).t (Nl _ (let j:=u.V s.1.1;let k:=u.V s.1.2;by
    refine UB (p:=j.2-k.2) (q:=k.1-j.1) (r:=j.2*k.1-j.1*k.2) ?_ ?_
    ·by_contra! H
     exact b (Pe (sub_eq_zero.1 H.2).s (sub_eq_zero.1 H.1))
    intro z Z
    have e:=(Fm.1 Z).2
    unfold AE at e
    linear_combination e)))
 let b (t)(a:t∈f5 u):t.1∈Y:=(Fp.1 (Fm.1 a).1).1
 let d:=Fs (s:=Y) (λt _=>i t)
 rw[←fm,Fe,FO b,FN,smul_eq_mul,show #Y=#u.X*#u.X from FC ..] at d
 exact d.t ((Nl _ (NM f f)).t (le_of_eq (by ring)))
def qt C H:=16*C*H^3
lemma bdb(j:SP P D n C)(l:0<C)(J:u.g0 n K) (x:u.X⊆P)(a:0<K)(b:32*K*H^3<=u.q):8*H^3*#(WK u n (qt C H))<=n^2:=by
 have c:16*H^3*#(rF u.X n (qt C H))<=n^2:=by
  apply No _ l
  exact(le_of_eq (by unfold qt;ring:C*(16*H^3*(rF u.X n (qt C H)).card)=qt C H*(rF u.X n (qt C H)).card)).t (Hu j x _)
 have T:16*H^3*#(ui u)<=n^2:=by
  apply No _ (nP (by decide:0<2) a)
  have h:u.q*#(ui u)<=2*K*n^2:=by
   let L x:=u.X.filter λy=>u.R (s0 (y,x))=0
   have b:#(ui u)<=#(u.X.sigma L):=by
    refine Fl (λt=>⟨t.2,t.1⟩) ?_ ?_
    ·intro t h
     obtain⟨h,c⟩:=Fm.1 h
     obtain⟨f,a⟩:=Fp.1 h
     exact fM.2 ⟨a,Fm.2 ⟨f,c⟩⟩
    rintro⟨x,y⟩ h ⟨g,i⟩ J e
    simpa[Sigma.mk.injEq,and_comm] using e
   refine(Nm _ b).t ?_
   rw[nT,fm]
   exact(Fs (λx a=>pnn J a)).t (by rw[FN,smul_eq_mul];exact(Nl _ ((Fc x).t j.basic.s3.le)).t (le_of_eq (by ring)))
  exact(le_of_eq (by ring:2*K*(16*H^3*(ui u).card)=32*K*H^3*(ui u).card)).t ((Nl _ b).t h)
 unfold WK
 refine(Nm _ (FU ..)).t ?_
 nlinarith only[c,T]
def p7 u n G:=(T6 u.X).filter λt=>t.1∉WK u n G∧(t.2,t.1.1)∉WK u n G∧(t.2,t.1.2)∉WK u n G∧t∉f5 u
lemma Cnt u n G:#u.X^3<=#(p7 u n G)+#(f5 u)+3*#(WK u n G)*#u.X:=by
 let Z:=WK u n G×ˢ u.X
 let f (t:JT):JT:=((t.1.2,t.2),t.1.1)
 let g (t:JT):JT:=((t.2,t.1.2),t.1.1)
 let e:T6 u.X⊆(p7 u n G∪f5 u)∪(Z∪Z.image f∪Z.image g):=by
  intro t a
  let⟨x,y,b⟩:=TP.1 a
  by_cases h:t∈f5 u
  ·exact Fu _ (Fr _ h)
  by_cases A:t.1∈WK u n G
  ·exact Fr _ (Fu _ (Fu _ (Fp.2 ⟨A,b⟩)))
  by_cases B:(t.2,t.1.1)∈WK u n G
  ·exact Fr _ (Fu _ (Fr _ (Fi.2 ⟨((t.2,t.1.1),t.1.2),Fp.2 ⟨B,y⟩,rfl⟩)))
  by_cases c:(t.2,t.1.2)∈WK u n G
  ·exact Fr _ (Fr _ (Fi.2 ⟨((t.2,t.1.2),t.1.1),Fp.2 ⟨c,x⟩,rfl⟩))
  exact Fu _ (Fu _ (Fm.2 ⟨a,A,B,c,h⟩))
 rw[←Wi]
 refine(Fc e).t ((FU ..).t (Na (FU ..) ?_))
 refine(FU ..).t ((Na ((FU ..).t (Na (le_refl _) fl)) fl).t ?_)
 rw[show #Z=#(WK u n G)*#u.X from FC ..]
 exact le_of_eq (by ring)
structure Lrg(P:Finset Complex)(u:Pl)(n H K:Nat):Prop where
 sub:u.X⊆P
 d1:n<=H*#u.X A1:u.g0 n K
 bF:32*K*H^3<=u.q
lemma u2{e:P1}(a:e∈u.X×ˢ u.X)(b:e∉WK u n G):u.R (s0 e)≠0∧n<=G*#(e3 u.X (s0 e)):=⟨λh=>b (Fr _ (Fm.2 ⟨a,h⟩)),le_of_not_gt λh=>b (Fu _ (Fm.2 ⟨a,h⟩))⟩
lemma vT(x:u.X⊆P)(d:t∈p7 u n G):t∈oo.TR P∧Zk u (S2 t)=1∧(n:Real)^3<=(G:Real)^3*m0 P u (S2 t):=by
 let⟨d,A,g,c,o⟩:=Fm.1 d
 let⟨l,a,Z⟩:=TP.1 d
 let⟨A,f⟩:=u2 (e:=(t.1.1,t.1.2)) (Fp.2 ⟨l,a⟩) A
 let⟨g,i⟩:=u2 (e:=(t.2,t.1.1)) (Fp.2 ⟨Z,l⟩) g
 let⟨c,j⟩:=u2 (e:=(t.2,t.1.2)) (Fp.2 ⟨Z,a⟩) c
 let b:u.V t.1.1≠u.V t.1.2:=λb=>A (by rw[u.eval _ l _ a,b];simp[delta,F7])
 have s:Zk u (S2 t)=1:=by
  change s9 u.c (u.R (s0 (t.1.1,t.1.2))) (u.R (s0 (t.2,t.1.1))) (u.R (s0 (t.2,t.1.2)))=1
  rw[s9,if_neg (not_or.2 ⟨A,not_or.2 ⟨g,c⟩⟩),u.eval _ l _ a,u.eval _ Z _ l,u.eval _ Z _ a,qa _ (u.V t.2) (u.V t.1.1),qa _ (u.V t.2) (u.V t.1.2),Bz u.dH,if_neg (λh=>o (Fm.2 ⟨d,b,h⟩))]
 refine⟨Fp.2 ⟨Fo.2 ⟨x l,x a,λh=>b (congrArg u.V h)⟩,x Z⟩,s,?_⟩
 rw[Mss x,s,mul_one,Uy]
 let w:n^3<=G^3*(#(e3 u.X (S2 t).1)*#(e3 u.X (S2 t).2.1)*#(e3 u.X (S2 t).2.2)):=by
  change n^3<=G^3*(#(e3 u.X (s0 (t.1.1,t.1.2)))*#(e3 u.X (s0 (t.2,t.1.1)))*#(e3 u.X (s0 (t.2,t.1.2))))
  exact le_trans (le_of_eq (by ring:n^3=n*n*n)) ((NM (NM f i) j).t (le_of_eq (by ring)))
 exact_mod_cast w
section
def cT C H:=4*H^3*(qt C H)^3
structure BG(P:Finset Complex)(u:Pl)(n C H K:Nat):Prop extends Lrg P u n H K where
 Kw:27*cT C H*#(n1 P u)<=n^3
lemma bia(p:SP P D n C)(q:0<C)(h:BG P u n C H K)(c:0<K):(n:Real)^6<=(cT C H:Real)*(∑t∈oo.TR P,m0 P u (S2 t)):=by
 have b:=(let i:=h.sub;let j:=qt C H;show(#(p7 u n j):Real)*n^3<=(j:Real)^3*((∑t∈oo.TR P,m0 P u (S2 t))+#(n1 P u)*(27*(n:Real)^3)) by
  let f (t:JT):=m0 P u (S2 t)
  let g (t:JT):=f t+if t∈n1 P u then 27*(n:Real)^3 else 0
  have e (t:JT)(a:t∈oo.TR P):0<=g t:=by
   unfold g
   split
   ·exact neg_le_iff_add_nonneg.1 (neg_le_of_abs_le (xj p u (S2 t)))
   rename_i c
   rw[add_zero]
   exact(let k:=le_of_not_gt λh=>c (Fm.2 ⟨a,h⟩);show 0<=m0 P u (S2 t) by rw[Mss i];positivity)
  have s:p7 u n j⊆oo.TR P:=λt a=>(vT i a).1
  have b (t)(a:t∈p7 u n j):(n:Real)^3<=(j:Real)^3*g t:=by
   refine(vT i a).2.2.t (mul_le_mul_of_nonneg_left ?_ (by positivity))
   exact le_add_of_nonneg_right (by split<;>positivity)
  have q:∑t∈oo.TR P,g t=(∑t∈oo.TR P,f t)+#(n1 P u)*(27*(n:Real)^3):=by
   have b:(oo.TR P).filter (λt=>t∈n1 P u)=n1 P u:=by
    ext t;simp[n1]
   unfold g
   rw[Fd,←sf,b,FN,nsmul_eq_mul]
  have w:=Fs b
  rw[FN,nsmul_eq_mul,←fm] at w
  exact w.t (mul_le_mul_of_nonneg_left ((sL s (λt a _=>e t a)).t q.le) (by positivity)))
 have e:(n:Real)^3<=2*(H:Real)^3*#(p7 u n (qt C H)):=by
  exact_mod_cast(let f:=h.toLrg;let g:=c;by
   have b:=(Fc f.sub).t p.basic.s3.le
   have c:=bdb p q f.A1 f.sub g f.bF
   have F:8*H^3*#(f5 u)<=n^3:=by
    apply No _ g
    have d:K*(8*H^3)<=u.q:=(le_trans (le_of_eq (by ring:K*(8*H^3)=8*K*H^3)) ((Nl _ (Nl _ (by decide))).t f.bF))
    rw[←mul_assoc]
    exact(Nl _ d).t (Flt f.A1 b)
   have e:=Np f.d1 3
   rw[mul_pow] at e
   have l:=Nm (H^3) (Cnt u n (qt C H))
   nlinarith only[e,l,F,NM c b])
 have v:27*(cT C H:Real)*#(n1 P u)<=(n:Real)^3:=by exact_mod_cast h.Kw
 have a:=mul_le_mul_of_nonneg_left b (show 0<=2*(H:Real)^3 by positivity)
 have d:=mul_le_mul_of_nonneg_right e (show 0<=(n:Real)^3 by positivity)
 have U:=mul_le_mul_of_nonneg_right v (show 0<=(n:Real)^3 by positivity)
 have w:(cT C H:Real)=4*(H:Real)^3*(qt C H)^3:=by unfold cT;push_cast;rfl
 rw[w] at U⊢
 linarith only[a,d,U]
variable{ι:Type}{p:ι->Pl}{I J:Finset ι}{i j:ι}
def r3 p(I:Finset ι) P w:=∑z∈Ur P w,ga p I z
lemma Hq p(I:Finset ι) P w:r3 p I P w=∑i∈I,m0 P (p i) w:=fT
end
end
section
variable{ι:Type}{p:ι->Pl}{I J:Finset ι}{i j:ι}
variable{w:Th Real}{u:Pl}{H G:Nat}{t:JT}{z:Th P1}
def h0 p(I:Finset ι) P(n r:Nat):=(oo.TR P).filter (λt=>(#I:Real)*n^3<=2*(r:Real)*r3 p I P (S2 t))
def P5 r:=(2*r)^4*27^3
lemma dmn(l:SP P D n C)(b:0<n) (f:w∈(h0 p I P n r).image S2):(#I:Real)^4*n^3<=(P5 r:Real)*(∑z∈Ur P w,(ga p I z)^4):=by
 obtain⟨t,a,rfl⟩:=Fi.1 f
 let T:=(Fm.1 a).2
 let e:(#(Ur P (S2 t)):Real)<=27*(n:Real)^3:=by exact_mod_cast HW l (S2 t)
 let h:=(let c:=Ur P (S2 t);let d:=ga p I;show(∑z∈c,d z)^4<=(#c:Real)^3*∑z∈c,d z^4 by
  have T (g:(Th P1)->Real):(∑z∈c,g z)^2<=(#c:Real)*∑z∈c,g z^2:=by
   simpa using fq c (λ_=>(1:Real)) g
  calc _=((∑z∈c,d z)^2)^2:=by ring
   _<=_:=pow_le_pow_left₀ (by positivity) (T d) 2
   _=(#c:Real)^2*(∑z∈c,d z^2)^2:=by rw[mul_pow]
   _<=_:=mul_le_mul_of_nonneg_left (T (λz=>d z^2)) (sq_nonneg _)
   _=_:=by simp only[←pow_mul];ring)
 apply le_of_mul_le_mul_right _ (show(0:Real)<(n:Real)^9 by positivity)
 calc _=((#I:Real)*n^3)^4:=by ring
  _<=_:=pow_le_pow_left₀ (by positivity) T 4
  _=(2*(r:Real))^4*(r3 p I P (S2 t))^4:=mul_pow ..
  _<=_:=mul_le_mul_of_nonneg_left h (by positivity)
  _<=_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e 3) (by positivity)) (by positivity)
  _=_:=by unfold P5;push_cast;ring
def KS P n r L:=∀Z⊆oo.TR P,n^3<=54*r*#Z->n^3<=L*gS n*#(Z.image S2)
def l6 C H L:=490*L*P5 (cT C H)
lemma t4(Q:SP P D n C)(U:0<C)
  (o:Lb.IB.{0,0,0} P D n C B)(h:P8 n C B K)
  (V:∀i∈I,BG P (p i) n C H K)(q:Ry p I n K)
  (S:KS P n (cT C H) L):min (I.card^2) (K^4)<=l6 C H L*gS n:=by
 rcases I.eN with b|l
 ·simp[b]
 let R:=L*gS n*P5 (cT C H)
 have c:=(let j:=h.pos;let k:=h.psn;let m:=l;show(#I:Real)^4*n^6<=(L*gS n*P5 (cT C H):Nat)*(∑z∈sx P,(ga p I z)^4) by
  let r:=cT C H
  let A:=h0 p I P n r
  let W:=A.image S2
  have e:n^3<=L*gS n*#W:=S A (Ff ..) (by
   let r:=cT C H
   let W:=h0 p I P n r
   let s:=(#I:Real)*(n:Real)^3
   have g (t:JT)(d:t∈oo.TR P):2*(r:Real)*r3 p I P (S2 t)<=s+if t∈W then 54*r*s else 0:=by
    split
    ·refine(mul_le_mul_of_nonneg_left (let j:=S2 t;(by
     rw[Hq]
     exact(Fs (λi _=>(le_abs_self _).t (xj Q (p i) j))).t (by simp):r3 p I P j<=#I*(27*(n:Real)^3))) (by positivity)).t ?_
     refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (by unfold s;positivity))
     unfold s;ring
    rename_i h
    rw[add_zero]
    exact(lt_of_not_ge (λe=>h (Fm.2 ⟨d,e⟩))).le
   have b:=Fs g
   have u:(oo.TR P).filter (λt=>t∈W)=W:=by
    ext t;simp[W,h0]
   rw[←fm,Fd,←sf,u,FN,FN,nsmul_eq_mul,nsmul_eq_mul] at b
   have d:(#(oo.TR P):Real)<=(n:Real)^3:=by
    exact_mod_cast(Fc (trs P)).t ((Wi P).le.trans
     (Np Q.basic.s3.le 3))
   have S:0<s:=mul_pos (by exact_mod_cast fC.2 m) (by positivity)
   have a:=b.t (add_le_add (mul_le_mul_of_nonneg_right d S.le) le_rfl)
   have f:(#I:Real)*n^6<=(cT C H:Real)*(∑t∈oo.TR P,r3 p I P (S2 t)):=by
    have h:=Fs (λi hi=>bia Q U (V i hi) j)
    rw[FN,nsmul_eq_mul,←fm,fT] at h
    simp only[Hq]
    exact h
   have c:(n:Real)^3<=54*(r:Real)*#W:=by
    apply le_of_mul_le_mul_right _ S
    change(#I:Real)*n^6<=(r:Real)*(∑t∈oo.TR P,r3 p I P (S2 t)) at f
    unfold s at a⊢
    linarith only[a,f]
   exact_mod_cast c)
  have h:(n:Real)^3<=L*gS n*(#W:Real):=by exact_mod_cast e
  have b:=Fs (s:=W) (λw u=>dmn Q k u)
  rw[FN,nsmul_eq_mul,←fm] at b
  have x:∑ w∈W,∑ z∈Ur P w,(ga p I z)^4<=∑ z∈sx P,(ga p I z)^4:=by
   unfold Ur
   rw[sum_fiberwise_eq_sum_filter _ _ (Em s0)]
   exact sL (Ff ..) (λ_ _ _=>by positivity)
  have a:=b.t (mul_le_mul_of_nonneg_left x (by positivity))
  calc
   _=(n:Real)^3*((#I:Real)^4*n^3):=by ring
   _<=_:=mul_le_mul_of_nonneg_right h (by positivity)
   _=L*(gS n:Real)*((#W:Real)*((#I:Real)^4*n^3)):=by ring
   _<=_:=mul_le_mul_of_nonneg_left a (by positivity)
   _=_:=by unfold r;push_cast;ring)
 have d:(∑ z∈sx P,(ga p I z)^4)*(K:Real)^4<=(487*(#I:Real)^4+3*(#I:Real)^2*K^4)*(n:Real)^6:=by
  simp only[E5]
  rw[fT,sM]
  refine(Fs (trm o h Q.basic.s3.le q)).t ?_
  rw[Fd,←sf,FN,FN,nsmul_eq_mul,nsmul_eq_mul,q1,tw]
  have e:(#(qv I):Real)<=3*(#I:Real)^2:=by exact_mod_cast XK I
  have q:(qd I).filter (λa=>a∈qv I)=qv I:=by
   ext x;simp[qv]
  rw[q]
  exact(add_le_add (le_refl _) (mul_le_mul_of_nonneg_right e (by positivity))).t
   (le_of_eq (by ring))
 have v:=h.psn
 have f:(#I:Real)^4*K^4<=(R:Real)*(487*(#I:Real)^4+3*I.card^2*K^4):=by
  apply le_of_mul_le_mul_right _ (show(0:Real)<(n:Real)^6 by positivity)
  rw[mul_right_comm _ ((K:Real)^4),mul_assoc (R:Real)]
  exact(mul_le_mul_of_nonneg_right c (by positivity)).t (by
   rw[mul_assoc];exact mul_le_mul_of_nonneg_left d (by positivity))
 have g:=by exact_mod_cast f
 have hi:=fC.2 l
 have s:=h.pos
 have a:I.card^2*K^4<=R*(487*I.card^2+3*K^4):=by
  apply No _ (pow_pos hi 2)
  rw[←mul_assoc,←pow_add]
  exact g.t (le_of_eq (by ring))
 rw[show l6 C H L*gS n=490*R by unfold l6 R;ring]
 rcases le_total (I.card^2) (K^4) with e|e
 ·rw[min_eq_left e]
  apply NO _ (pow_pos s 4)
  nlinarith only[a,Nm R e]
 rw[min_eq_right e]
 apply No _ (pow_pos hi 2)
 nlinarith only[a,Nm R e]
section
open Filter
def Jd(u:Pl)(n:Nat):=30*(u.q^16)^13<=n
lemma r9(s:S7 p I K)(g:∀i∈I,(p i).g0 n K) (e:∀i∈I,Eh (p i) K)(d:∀i∈I,Jd (p i) n) (f:30<=n):Ry p I n K:=by
 refine⟨s,g,e,?_⟩
 intro J c C
 rcases J.eN with h|b
 ·simpa only[Gf,h,m2,prod_empty,one_pow,mul_one] using f
 let⟨i,H,u⟩:=fe J (λi=>(p i).q) b
 let b:m2 p J<=(p i).q^4:=by
  refine le_trans (Fj u) ?_
  rw[pc]
  exact NL (p i).pos C
 exact(Nm 30 (Np ((NM (Np b 2) (Np b 2)).t (le_of_eq (by ring))) 13)).t (d i (c H))
lemma Qf(p:SP P D n C)(h:Lb.SJ P n B):Lb.IB.{0,0,0} P D n C B:=λα β γ v O X Y a b π A H T f g q s c d e o l x y hf=>⟨λ_=>Lb.Hu p h f g q s c d e o ((Nm 2 (Np (by omega) _)).t l) x y hf,λ_=>Lb.Eb p h f g q s c d e o l x y hf⟩
lemma u1(u:0<C) H:∃B:Nat,∀ᶠ n:Nat in FT,∀(P:Finset Complex)(D:Finset Real),SP P D n C->DG.Gn P->∀(K:Nat),B<=K->gS n<=K->2*(2*gN K 4)^3<=n->∀(ι:Type)(p:ι->Pl)(I:Finset ι),S7 p I K->(∀i∈I,BG P (p i) n C H K)->(∀i∈I,Eh (p i) K)->(∀i∈I,Jd (p i) n)->I.card^2<=B*gS n:=by
 let⟨B,c⟩:=Lb.IZ u
 let⟨L,l⟩:=yE u (54*cT C H)
 refine⟨1000000+C+B+l6 C H L,?_⟩
 filter_upwards[c,l,Fg 30] with n d g q
 intro P D Q G K y b h ι p I s U e o
 have f:0<K:=by omega
 have a:=gB f 4
 let v:P8 n C B K:=⟨⟨by omega,by omega,by omega,b,(Nm _ (Np (Nm _ a) _)).t h⟩,h⟩
 have x:=t4 Q u (Qf Q (d _ _ Q G)) v U (r9 s (λi hi=>(U i hi).A1) e o q) (g _ _ Q)
 rcases min_le_iff.1 x with x|x
 ·exact x.t (Nl _ (ND ..))
 let A:=x.t ((NM (by omega:l6 C H L<=K) b).t (sq _).s.le)
 exact False.elim ((Nh (by omega:1<K) (by decide:2<4)).ng A)
end
end
end
section
open NY.Sw NY.Sw.oo
variable{X Y U P:Finset Complex}{n C B T K M N L r k m:Nat} {D:Finset Real}{E:Finset P1}
open Filter
variable{s d b l a:Nat}
def step n:=Nq (Nq (Nq (gS n)))
structure Wn(n s:Nat):Prop where
 rg:256<=s
 l7:s^8<=gS n
 uw:gS n<=s^9
structure BD(s p:Nat):Prop where
 prime:NJ p
 l7:2^(s^6)<=p
 uw:p<=2^(2*s^6)
lemma Ld:fL gS FT FT:=by
 apply tendsto_atTop.2
 intro m
 filter_upwards[Fg (2^m)] with n h
 exact aF (Nat.le_log_of_pow_le (by decide:1<2) h)
lemma rj:fL Nq FT FT:=by
 apply tendsto_atTop.2
 intro m
 filter_upwards[Fg (m*m)] with n H
 exact le_of_not_gt (λh=>H.not_gt (Nat.sqrt_lt.1 h))
lemma pT:fL step FT FT:=rj.cp (rj.cp (rj.cp Ld))
lemma Hw:∀ᶠ n in FT,Wn n (step n):=by
 filter_upwards[pT.e (Fg 256)] with n h
 refine⟨h,(by
  let a:=(gS n).sqrt
  let b:=a.sqrt
  calc _=((step n^2)^2)^2:=by ring
   _<=(b^2)^2:=Np (Np (nQ b) _) _
   _<=a^2:=Np (nQ a) _
   _<=gS n:=nQ _),(by
  have e (k:Nat):k+1<=(k.sqrt+1)^2:=by rw[sq];exact Nat.lt_succ_sqrt _
  let a:=(gS n).sqrt
  let b:=a.sqrt
  calc _<(a+1)^2:=e _
   _<=((b+1)^2)^2:=Np (e a) _
   _<=(((step n+1)^2)^2)^2:=Np (Np (e b) _) _
   _=_:=by ring:gS n<(step n+1)^8).le.trans ?_⟩
 calc _<=(2*step n)^8:=Np (by omega) _
  _=256*step n^8:=by ring
  _<=_:=by rw[pow_succ' (step n) 8];exact Nl _ h
lemma Wn.pos(h:Wn n s):0<s:=lt_of_lt_of_le (by simp) h.rg
lemma Wn.Zp(h:Wn n s):0<n:=by
 by_contra! H
 let c:=h.l7
 let hs:=Np h.rg 8
 simp only[ez H,gS,nh] at c
 omega
lemma Wn.pow(h:Wn n s)(e:a<s^8):2^a<=n:=by
 have H:=e.te h.l7
 exact(NL (by simp) (nf H)).t (Nw _ h.Zp.ne')
lemma Wn.erl(h:Wn n s):2^s<=n:=by
 apply h.pow
 let H:=h.rg
 exact(pow_one s).s.le.trans_lt (Nh (by omega) (by decide:1<8))
lemma py d:∀ᶠ s:Nat in FT,s^d<=2^s:=by
 let H:=(tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num:(1:Real)<2)).e (gt_mem_nhds (by norm_num:(0:Real)<1))
 filter_upwards[H] with s h
 let c:=(div_lt_one (by simp)).1 h|>.le
 exact_mod_cast c
lemma BD.ply(h:BD s b):2^s<=b:=(NL (by decide:0<2) (NS (by decide:6≠0) _)).t h.l7
lemma BD.P9(h:BD s b)(w:Wn n s)(H:2*d<s):b^d<=n:=by
 refine(Np h.uw _).t ?_
 rw[←pow_mul]
 apply w.pow
 calc _=(2*d)*s^6:=by ring
  _<s*s^6:=nO H (pow_pos w.pos 6)
  _=s^7:=by ring
  _<=s^8:=NL w.pos (by simp)
def EXP(s j:Nat):=s^6+s*j
lemma vw(H:0<a)(S:2*K<=2^s)(c:2^s*n<=2*m):K*n^a<=m^a:=by
 have h:K*n<=m:=No (by rw[←mul_assoc];exact(Nl _ S).t c) (by decide:0<2)
 exact(Nl _ (NS H.ne' K)).t ((mul_pow K n a).s.le.trans (Np h _))
lemma pack(h:Wn n s)(O:256*B*(d+1)^2<s)(z:2*gN K 4<=2^s)
  (e:Nat->Pl->Prop)
  (u:∀b:Nat,BD s b->∃t:Pl,e b t∧∃a:Nat,0<a∧a<=d∧t.q=b^a):∃(I:Finset Nat)(p:Nat->Pl),B*gS n<I.card^2∧S7 p I K∧∀i∈I,∃b,BD s b∧e b (p i)∧∃a:Nat,0<a∧a<=d∧(p i).q=b^a:=by
 let⟨r,w,H⟩:∃r:Nat->Nat,(∀j<s^5,BD s (r j))/\∀i j,i<j->2^s*r i<=2*r j:=by
  have e (j:Nat):=Nat.exists_prime_lt_and_le_two_mul (2^EXP s j) (by positivity)
  choose r c using e
  refine⟨r,?_,?_⟩
  ·intro j f
   obtain⟨T,g,S⟩:=c j
   refine⟨T,(NL (by decide:0<2)
    (NR _ _)).t g.le,S.t ?_⟩
   rw[←pow_succ']
   apply NL (by decide)
   have H:=Nm s f
   rw[tU,←pow_succ'] at H
   change s*j+s<=s^6 at H
   unfold EXP
   omega
  intro i j J
  have h:s+EXP s i<=EXP s j:=by
   have H:=Nm s J
   rw[tU] at H
   unfold EXP;omega
  calc
   _<=_:=Nm (2^s) (c i).2.2
   _=2*2^(s+EXP s i):=by rw[pow_add];ring
   _<=_:=Nm _ ((NL (by decide) h).t (c j).2.1.le)
 let g:0<s^5:=pow_pos h.pos _
 let V:Nonempty Pl:=by let⟨t,_⟩:=u _ (w _ g);exact⟨t⟩
 let f (j:Nat)(J:j<s^5):∃t:Pl,∃a:Nat,e (r j) t∧0<a∧a<=d∧t.q=(r j)^a:=by
  let⟨t,c,a,G⟩:=u _ (w _ J)
  exact⟨t,a,c,G⟩
 choose! p A T using f
 let⟨I,y,C,k,x⟩:=(let l:=range (s^5);let m:l.Nonempty:=⟨0,FR.2 g⟩;let q:∀i∈l,A i<=d:=(λj J=>(T j (FR.1 J)).2.2.1);show ∃I⊆l,#l<=(d+1)*#I∧∃k,∀i∈I,A i=k by
  let L:=l.image A
  let w (k:Nat):=#(l.filter λi=>A i=k)
  have e:#l<=1*∑k∈L,w k:=by
   rw[one_mul]
   exact(FQ A l).le
  obtain⟨k,_,c⟩:=RD.Sg (m.image A) e
  have H:#L<=d+1:=by
   rw[←cr (d+1)]
   exact Fc (ft.2 (λi hi=>FR.2
    (Nu (q i hi))))
  exact⟨_,Ff (λi=>A i=k) l,c.t
   (Nl _ ((one_mul _).le.trans H)),k,λi hi=>(Fm.1 hi).2⟩)
 let c (i)(hi:i∈I):=T i (FR.1 (y hi))
 refine⟨I,p,?_,?_,λi hi=>⟨r i,w _ (FR.1 (y hi)),(c i hi).1,A i,(c i hi).2⟩⟩
 ·rw[cr] at C
  apply lt_of_mul_lt_mul_left' (a:=(d+1)^2)
  calc
   _=B*(d+1)^2*gS n:=by ring
   _<=256*B*(d+1)^2*s^9:=NM
    (by rw[mul_assoc 256];exact Nt _ (by decide)) h.uw
   _<s*s^9:=nO O (pow_pos h.pos 9)
   _=(s^5)^2:=by ring
   _<=_:=Np C _
   _=_:=mul_pow ..
 intro i hi j J v
 let S (i)(hi:i∈I):(p i).q=r i^k:=by rw[(c i hi).2.2.2,x _ hi]
 let o:=(x _ hi) ▸ (c _ hi).2.1
 rw[S i hi,S j J]
 rcases lt_or_gt_of_ne v with h|h
 ·exact Or.inr (vw o z (H _ _ h))
 exact Or.inl (vw o z (H _ _ h))
end
end NY.Sign
end
section
open Finset
open scoped Classical Pointwise
namespace NY.RD
variable{α β:Type*}{k n m s K:Nat}
lemma IX[DecidableEq β](A:Finset α)(B:Finset β) f (h:∀i∈A,f i∈B):#(sJ A f)=∑t∈B,#(A.filter λi=>f i=t)^2:=by
 let G (t):=(sJ A f).filter λz=>f z.1=t
 let W (t):=A.filter λi=>f i=t
 let e (t):G t=W t×ˢ W t:=by
  ext z
  simp[G,sJ,W,Fp]
  grind
 let M:(sJ A f).filter _=sJ A f:=FO (λz Z=>h _ (Fp.1 (Fm.1 Z).1).1)
 let c:∑t∈B,#(G t)=#(sJ A f):=by
  unfold G
  rw[Fe _ _ _,M]
 rw[←c]
 exact fc rfl λt _=>by rw[e,FC,sq]
lemma Hm[DecidableEq β](I:Finset α)(X:Finset β)(f:α->Finset β) (h:∀a∈I,f a⊆X):(∑i∈I,#(f i))^2<=#X*∑p∈I×ˢ I,#(f p.1∩f p.2):=by
 let Z:=I.sigma f
 let g (t:(_:α)×β):=t.2
 let H (t)(T:t∈Z):g t∈X:=h _ (fM.1 T).1 (fM.1 T).2
 let l:=(cw Z g).t (Nl _ (Fc (ft.2 H)))
 rw[←nT]
 refine l.t (Nm _ ?_)
 rw[←nT]
 refine Fl (λp=>⟨(p.1.1,p.2.1),p.1.2⟩) ?_ ?_
 ·rintro⟨⟨a,x⟩,b,y⟩ T
  let⟨M,(e:x=y)⟩:=Fm.1 T
  subst y
  grind
 rintro⟨⟨a,x⟩,b,y⟩ T ⟨⟨c,z⟩,d,w⟩ hu e
 let j:=(Fm.1 T).2
 let Y:=(Fm.1 hu).2
 simp at e⊢
 grind
end NY.RD
end
section
open Finset
open scoped Classical Pointwise
namespace NY.Products
section
variable{G:Type*}[Group G][DecidableEq G]
variable{X Y Z A B H:Finset G}{n k m K:Nat}
open NY.RD
def Rps(A:Finset G) g:=A.filter λx=>g*x∈A
def g0 A K(g:G):=#A<=2*K*#(Rps A g)
def rq(A:Finset G) K:=(A*A⁻¹).filter (g0 A K)
lemma qV{g}(h:g∈rq A K):g⁻¹∈rq A K:=by
 let⟨M,T⟩:=Fm.1 h
 refine Fm.2 ⟨?_,T.t (Nm _ (by
  refine Fl _ ?_ (mul_right_injective g).injOn
  intro x h
  obtain⟨l,r⟩:=Fm.1 h
  exact Fm.2 ⟨r,by simpa⟩))⟩
 obtain⟨x,a,y,b,rfl⟩:=mem_mul.1 M
 obtain⟨z,c,rfl⟩:=iS.1 b
 rw[mul_inv_rev,inv_inv]
 exact mem_mul.2 ⟨z,c,x⁻¹,iS.2 ⟨x,a,rfl⟩,rfl⟩
lemma m9(d:A.Nonempty)(h:#(A⁻¹*A)<=K*#A):∃b∈A,#A<=2*K*#(A.filter (λx=>x*b⁻¹∈rq A K)):=by
 let a:=t4 (by
  let Z:=A×ˢ A
  let f (z:G×G):=z.1⁻¹*z.2
  have S:#(Z.image f)<=K*#A:=by
   refine le_trans (Fc ?_) h
   intro g s
   obtain⟨⟨x,y⟩,j,rfl⟩:=Fi.1 s
   obtain⟨i,c⟩:=Fp.1 j
   exact mem_mul.2 ⟨x⁻¹,iS.2 ⟨x,i,rfl⟩,y,c,rfl⟩
  let D:=Z.sigma (λt=>Rps A (t.1*t.2⁻¹))
  have p:#(sJ Z f)<=#D:=by
   let w (a:(G×G)×G×G):(_:G×G)×G:=⟨(a.1.1,a.2.1),a.2.2⟩
   refine Fl w ?_ ?_
   ·rintro⟨⟨x,y⟩,u,v⟩ T
    obtain⟨b,(e:x⁻¹*y=u⁻¹*v)⟩:=Fm.1 T
    obtain⟨i,c⟩:=Fp.1 (Fp.1 b).1
    obtain⟨k,L⟩:=Fp.1 (Fp.1 b).2
    refine fM.2 ⟨Fp.2 ⟨i,k⟩,Fm.2 ⟨L,?_⟩⟩
    change x*u⁻¹*v∈A
    rwa[mul_assoc,←e,mul_inv_cancel_left]
   ·rintro⟨⟨x,y⟩,u,v⟩ T ⟨⟨J,q⟩,r,v'⟩ d e
    simp[w,Prod.mk.injEq,heq_eq_eq] at e
    obtain⟨⟨rfl,rfl⟩,rfl⟩:=e
    have c:x⁻¹*y=u⁻¹*v:=(Fm.1 T).2
    have l:x⁻¹*q=u⁻¹*v:=(Fm.1 d).2
    rw[mul_left_cancel (c.t l.s)]
  have e:=(cw Z f).t (NM S p)
  apply No _ (fC.2 d)
  calc
   _=#Z^2:=by simp only[Z,FC];ring
   _<=_:=e
   _=_:=by simp only[D,Z,nT];ring:#(A×ˢ A)*#A<=K*∑t∈A×ˢ A,#(Rps A (t.1*t.2⁻¹))) (m:=#A) (λ_ _=>FF ..)
 let f (b):=#(A.filter (λx=>x*b⁻¹∈rq A K))
 let i:#((A×ˢ A).filter λt=>#A<=2*K*#(Rps A (t.1*t.2⁻¹)))=∑b∈A,f b:=by
  simp only[f,fF,fP]
  rw[fT]
  apply fc rfl
  intro b e
  apply fc rfl
  intro x j
  simp only[rq,g0,Fm,(mem_mul.2 ⟨x,j,b⁻¹,iS.2 ⟨b,e,rfl⟩,rfl⟩),true_and]
 let c:#(A×ˢ A)*#A<=2*K*#A*(∑ b∈A,f b):=i ▸
  (show #(A×ˢ A)*#A<=2*K*#A*#((A×ˢ A).filter λt=>#A<=2*K*#(Rps A (t.1*t.2⁻¹))) from a)
 let⟨b,e,g⟩:=Sg d c
 refine⟨b,e,?_⟩
 apply No _ (pow_pos (fC.2 d) 2)
 calc
  _=#(A×ˢ A)*#A:=by rw[FC,sq]
  _<=_:=g
  _=#A^2*(2*K*f b):=by ring
end
section
universe u
variable{G:Type u}[Group G][DecidableEq G]
variable{X Y Z A B H:Finset G}{n k m K:Nat}
lemma KQ(b:A.Nonempty)(h:#(A⁻¹*A)<=K*#A)(n:Nat):#((rq A K)^n)<=#A*(2*K^2)^n:=by
 let⟨c,J⟩:=b
 let⟨ι,S,f,e,k⟩:∃(ι:Type u)(S:Finset ι)(f:ι->G),#S=#A*#(A⁻¹*A)^n/\∀g∈(rq A K)^n,∀c∈A,#A^n<=(2*K)^n*#(S.filter λi=>f i=g*c):=by
  induction n with
  | zero=>
   refine⟨G,A,id,by simp,?_⟩
   intro g C c J
   have d:g=1:=by simpa using C
   rw[d,one_mul,pow_zero,pow_zero,one_mul]
   exact fC.2 ⟨c,Fm.2 ⟨J,rfl⟩⟩
  | succ n ih=>
   let⟨ι,S,f,J,D⟩:=ih
   let Z:=S×ˢ (A⁻¹*A)
   let e (i:ι×G):=f i.1*i.2
   refine⟨ι×G,Z,e,by rw[show Z=_ from rfl,FC,J,pow_succ,mul_assoc],?_⟩
   intro g C c x
   rw[pow_succ] at C
   obtain⟨u,E,v,F,rfl⟩:=mem_mul.1 C
   let B (b):=S.filter λi=>f i=u*(v*b)
   let T:=(Rps A v).sigma B
   have H:#T<=#(Z.filter λi=>e i=u*v*c):=by
    refine Fl (λt:(_:G)×ι=>(t.2,t.1⁻¹*c)) ?_ ?_
    ·rintro⟨b,i⟩ hi
     obtain⟨a,hi⟩:=fM.1 hi
     obtain⟨w,(h:f i=u*(v*b))⟩:=Fm.1 hi
     have M:=mem_mul.2 ⟨b⁻¹,iS.2 ⟨b,(Fm.1 a).1,rfl⟩,c,x,rfl⟩
     exact Fm.2 ⟨Fp.2 ⟨w,M⟩,by
      change f i*(b⁻¹*c)=u*v*c
      rw[h];group⟩
    rintro⟨b,i⟩ _ ⟨o,j⟩ _ h
    simp only[Prod.mk.injEq,mul_left_inj,inv_inj] at h
    obtain⟨rfl,rfl⟩:=h
    rfl
   have L:#(Rps A v)*#A^n<=(2*K)^n*#T:=by
    unfold T
    rw[nT,fm]
    simpa only[FN,smul_eq_mul] using Fs (s:=Rps A v) (λb a=>D u E (v*b) (Fm.1 a).2)
   calc
    _=#A*#A^n:=pow_succ' ..
    _<=2*K*#(Rps A v)*#A^n:=Nl _ (Fm.1 F).2
    _=2*K*(#(Rps A v)*#A^n):=mul_assoc ..
    _<=2*K*((2*K)^n*#T):=Nm _ L
    _=(2*K)^(n+1)*#T:=by rw[pow_succ'];ring
    _<=_:=Nm _ H
 let L:=(rq A K)^n
 let a:#L*#A^n<=(2*K)^n*#S:=by
  let l:=Fs (s:=L) (λg C=>k _ C _ J)
  rw[FN,smul_eq_mul,←fm] at l
  refine l.t (Nm _ ?_)
  let hi:=mul_left_injective c
  rw[←sum_image (g:=(λg=>g*c)) (f:=λx=>#(S.filter λi=>f i=x)) hi.injOn,Fe _ _ f]
  exact FF ..
 apply NO _ (pow_pos (fC.2 ⟨_,J⟩) n)
 rw[e] at a
 exact a.t ((Nm _ (Nm _
  (Np h n))).t (le_of_eq (by simp only[mul_pow,←pow_mul];ring)))
end
section
variable{G:Type*}[Group G][DecidableEq G]
variable{X Y Z A B H:Finset G}{n k m K:Nat}
structure ZE(H:Finset G):Prop where
 o2:1∈H
 i2:∀{g},g∈H->g⁻¹∈H
def gC k:=2*(4^10*k^8)^2
lemma bsg(g:0<k)(c:0<n)(d:#X<=n) (y:#Y<=n)(z:#Z<=n)(h:n^2<=k*#(LK X Y Z)):∃(H:Finset G)(f:G),ZE H∧(∀j:Nat,#(H^j)<=n*(gC k)^j)∧n<=gC k*#(X.filter (λx=>x*f⁻¹∈H)):=by
 let⟨A,T,l,r⟩:=(let i:=g;let m:=c;let p:=d;show ∃A⊆X,n<=4*k*#A∧#(A⁻¹*A)<=4^10*k^8*#A by
  have t:(0:Real)<k:=by exact_mod_cast i
  have d:(1/(k:Real))*n^2<=#(LK X Y Z):=by
   rw[one_div,inv_mul_le_iff₀ t]
   exact_mod_cast h
  obtain⟨A,T,l,r⟩:=Dw (by positivity) m p y z d
  refine⟨A,T,?_,?_⟩
  ·have S:(n:Real)<=4*k*#A:=by
    field_simp at l
    linarith
   exact_mod_cast S
  have e:gW (1/(k:Real))<=4^10*(k:Real)^8:=by
   unfold gW
   refine max_le ?_ ?_
   ·have H:(1:Real)<=k:=by exact_mod_cast i
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ H)
   exact le_of_eq (by field_simp)
  have:=r.t (mul_le_mul_of_nonneg_right e (Nn _))
  exact_mod_cast this)
 let K:=4^10*k^8
 let a:=fC.1 (Ns (c.te l))
 let⟨b,_,e⟩:=m9 a r
 have t:0<K:=by unfold K;positivity
 refine⟨rq A K,b,⟨(by
  obtain⟨x,a⟩:=a
  refine Fm.2 ⟨mem_mul.2 ⟨x,a,x⁻¹,iS.2 ⟨x,a,rfl⟩,mul_inv_cancel _⟩,?_⟩
  have e:Rps A 1=A:=by ext;simp[Rps]
  unfold g0
  rw[e]
  exact Nt _ (by omega)),λh=>qV h⟩,λj=>(KQ a r j).t (Nl _ ((Fc T).t d)),?_⟩
 let M:4*k<=K:=NM (by decide) (NS (by decide:8≠0) k)
 refine l.t ((Nm _ e).t ?_)
 rw[←mul_assoc]
 refine NM ?_ (Fc (ff _ T))
 exact(Nl (2*K) M).t (le_of_eq (by change K*(2*K)=2*K^2;ring))
lemma ZE.mono(h:ZE H)(e:n<=m):H^n⊆H^m:=by
 intro g G
 rw[←Nat.add_sub_of_le e,pow_add]
 exact mem_mul.2 ⟨g,G,1,(let a:=m-n;(by induction a with
   |zero=>simp |succ a ih=>
    rw[pow_succ]
    exact mem_mul.2 ⟨1,ih,1,h.o2,one_mul _⟩:1∈H^a)),mul_one _⟩
lemma ZE.sub(h:ZE H)(e:0<n):H⊆H^n:=by simpa[pow_one] using h.mono (show 1<=n from e)
lemma ZE.wV{g}(h:ZE H)(j:g∈H^n):g⁻¹∈H^n:=by induction n generalizing g with
 |zero=>
  have:g=1:=by simpa using j
  simp[this] |succ n ih=>
  rw[pow_succ] at j
  obtain⟨x,a,y,b,rfl⟩:=mem_mul.1 j
  rw[pow_succ',mul_inv_rev]
  exact mem_mul.2 ⟨_,h.i2 b,_,ih a,rfl⟩
end
end NY.Products
end
section
open Finset
open scoped Classical Pointwise
namespace NY.RD
section
variable{F:Type*}[Field F]
abbrev Pt F:=F×F
def Q(x:Pt F):F:=x.1*x.2
def dist(x y:Pt F):F:=Q (x-y)
def rB(a:Fˣ)(x:Pt F):Pt F:=((a:F)*x.1,(↑a⁻¹:F)*x.2)
lemma Zr(a b:Fˣ) x:rB (a*b) x=rB a (rB b x):=by
 simp only[rB,Units.val_mul,mul_inv_rev]
 congr 1<;>ring
@[simp] lemma Rot(x:Pt F):rB 1 x=x:=by simp[rB]
@[simp] lemma rtz(a:Fˣ):rB a 0=0:=by simp[rB]
lemma rtd(a:Fˣ) x y:rB a (x+y)=rB a x+rB a y:=by ext<;>simp[rB,mul_add]
lemma rtn(a:Fˣ) x:rB a (-x)=-rB a x:=by ext<;>simp[rB]
lemma RTN{x}(X:x≠0):fI (λa:Fˣ=>rB a x):=by
 intro a b e
 by_cases u:x.1=0
 ·let v:=λh=>X (Pe u h)
  exact inv_injective (Units.ext (mul_right_cancel₀ v (Prod.mk.inj e).2))
 exact Units.ext (mul_right_cancel₀ u (Prod.mk.inj e).1)
@[simp] lemma Qw(a:Fˣ) x:Q (rB a x)=Q x:=by
 change(a:F)*x.1*((↑a⁻¹:F)*x.2)=x.1*x.2
 rw[mul_mul_mul_comm,a.mul_inv,one_mul]
structure oV(F:Type*)[Field F] where
 a:Fˣ
 v:Pt F
namespace oV
lemma ext{g h:oV F}(A:g.a=h.a)(hv:g.v=h.v):g=h:=by
 cases g
 cases h
 simp_all
def a0(g:oV F) x:=rB g.a x+g.v
instance:One (oV F):=⟨⟨1,0⟩⟩
instance:Mul (oV F):=⟨λg f=>⟨g.a*f.a,rB g.a f.v+g.v⟩⟩
instance:Inv (oV F):=⟨λg=>⟨g.a⁻¹,-rB g.a⁻¹ g.v⟩⟩
@[simp] lemma aon:(1:oV F).a=1:=rfl
@[simp] lemma Von:(1:oV F).v=0:=rfl
@[simp] lemma OI(g h:oV F):(g*h).a=g.a*h.a:=rfl
@[simp] lemma vml(g h:oV F):(g*h).v=rB g.a h.v+g.v:=rfl
@[simp] lemma anv(g:oV F):g⁻¹.a=g.a⁻¹:=rfl
@[simp] lemma vnv(g:oV F):g⁻¹.v=-rB g.a⁻¹ g.v:=rfl
instance:Group (oV F) where
 mul_assoc g h f:=by apply oV.ext<;>simp[mul_assoc,Zr,rtd,add_assoc]
 one_mul g:=by apply oV.ext<;>simp
 mul_one g:=by apply oV.ext<;>simp
 inv_mul_cancel g:=by apply oV.ext<;>simp
@[simp] lemma a8(x:Pt F):a0 1 x=x:=by simp[a0]
lemma Uu(g h:oV F) x:(g*h).a0 x=g.a0 (h.a0 x):=by simp[a0,Zr,rtd,add_assoc]
lemma yO{g h:oV F}{x:Pt F}(A:g.a=h.a)(e:g.a0 x=h.a0 x):g=h:=by
 unfold a0 at e
 rw[A] at e
 exact oV.ext A (add_left_cancel e)
lemma Vj(g:oV F):fI g.a0:=Function.LeftInverse.injective (g:=g⁻¹.a0) (λx=>by rw[←Uu,inv_mul_cancel,a8])
lemma VZ(g:oV F) x y:g.a0 x-g.a0 y=rB g.a (x-y):=by rw[a0,a0,add_sub_add_right_eq_sub,(λa x y=>(by ext<;>simp[rB,mul_sub]:rB a (x-y)=rB a x-rB a y))]
lemma iso(g:oV F) x y:dist (g.a0 x) (g.a0 y)=dist x y:=by simp only[dist,VZ,Qw]
lemma T4{g h:oV F}{x y}(Y:x≠y) (X:g.a0 x=h.a0 x)(H:g.a0 y=h.a0 y):g=h:=by
 refine yO (RTN (sub_ne_zero.2 Y) ?_) X
 exact(VZ ..).s.t (by rw[X,H,VZ])
def s7(x:Pt F):oV F:=⟨1,x⟩
@[simp] lemma shi(x:Pt F):(s7 x).a=1:=rfl
@[simp] lemma SHI(x:Pt F):(s7 x).v=x:=rfl
@[simp] lemma Zz:s7 (0:Pt F)=1:=rfl
lemma shf(x y:Pt F):s7 (x+y)=s7 x*s7 y:=by apply oV.ext<;>simp[add_comm]
lemma Shi(x:Pt F):s7 (-x)=(s7 x)⁻¹:=by apply oV.ext<;>simp
lemma C3 g(x:Pt F):s7 (rB g.a x)=g*s7 x*g⁻¹:=by apply oV.ext<;>simp[rtn,←Zr]
lemma vh{g h:oV F}(e:g.a=h.a):s7 (g.v-h.v)=g*h⁻¹:=by apply oV.ext<;>simp[e,rtn,←Zr,sub_eq_add_neg,add_comm]
end oV
section
variable{A:Finset (Pt F)}{D:Finset F}{s k m n K:Nat} {x y z:Pt F}{g h:oV F}
section
structure ro(F:Type*)[Field F] where
 a:Fˣ
 b:F
namespace ro
lemma ext{g h:ro F}(H:g.a=h.a)(hv:g.b=h.b):g=h:=by
 cases g
 cases h
 simp_all
variable{l r:ro F}
def f1(l:ro F)(x:Pt F):Pt F:=((↑l.a⁻¹:F)*(x.2-l.b),(l.a:F)*x.1+l.b)
@[simp] lemma wc(l:ro F) x:l.f1 (l.f1 x)=x:=by ext<;>simp[f1]
abbrev injective(l:ro F):=(show nv l.f1 from wc l).injective
lemma f2:l.f1 x=x↔(l.a:F)*x.1+l.b=x.2:=by
 refine⟨λh=>(Prod.mk.inj h).2,λh=>Pe ?_ h⟩
 change(↑l.a⁻¹:F)*(x.2-l.b)=x.1
 rw[←h,add_sub_cancel_right,←mul_assoc,Units.inv_mul,one_mul]
lemma Zd:l.f1 y=z↔(l.a:F)*y.1+l.b=z.2∧(l.a:F)*z.1+l.b=y.2:=by
 constructor
 ·intro h
  exact⟨(Prod.mk.inj h).2,(Prod.mk.inj (show l.f1 z=y by rw[←h,wc])).2⟩
 rintro⟨h,H⟩
 refine Pe ?_ h
 change(↑l.a⁻¹:F)*(y.2-l.b)=z.1
 rw[←H,add_sub_cancel_right,←mul_assoc,Units.inv_mul,one_mul]
lemma pq{u v w t}(h:u.1≠v.1) (U:l.f1 u=w)(V:l.f1 v=t)(k:r.f1 u=w)(K:r.f1 v=t):l=r:=by
 let H:(l.a:F)=r.a:=by
  apply mul_right_cancel₀ (sub_ne_zero.2 h)
  linear_combination (Zd.1 U).1-(Zd.1 V).1-(Zd.1 k).1+(Zd.1 K).1
 refine ro.ext (Units.ext H) ?_
 let e:=(Zd.1 U).1.t (Zd.1 k).1.s
 rw[H] at e
 exact add_left_cancel e
lemma Wx(e:x≠y)(X:l.f1 x=x)(Y:l.f1 y=y) (H:r.f1 x=x)(a:r.f1 y=y):l=r:=by
 refine pq ?_ X Y H a
 intro h
 apply e
 exact Pe h (by rw[←f2.1 X,←f2.1 Y,h])
lemma unique(b:y≠z)(L:l.f1 y=z)(c:r.f1 y=z):l=r:=by
 let⟨H,a⟩:=Zd.1 L
 let h:=λe=>b (Pe e (by rw[←H,←a,e]))
 exact pq h L (by rw[←L,wc]) c (by rw[←c,wc])
lemma iss(f:y≠z)(e:dist x y=dist x z)(j:dist x y≠0):∃l:ro F,l.f1 x=x∧l.f1 y=z:=by
 change(x.1-y.1)*(x.2-y.2)=(x.1-z.1)*(x.2-z.2) at e
 change(x.1-y.1)*(x.2-y.2)≠0 at j
 obtain⟨c,d⟩:=mul_ne_zero_iff.1 j
 have H:z.1-y.1≠0:=by
  grind
 have i:y.2-z.2≠0:=by
  grind
 let a:=Units.mk0 _ (div_ne_zero i H)
 let b:=z.2-(a:F)*y.1
 have T:(a:F)*(z.1-y.1)=y.2-z.2:=div_mul_cancel₀ _ H
 refine⟨⟨a,b⟩,f2.2 ?_,Zd.2 ⟨by change(a:F)*y.1+b=z.2;unfold b;ring,?_⟩⟩
 ·grind
 change(a:F)*z.1+b=y.2
 unfold b
 linear_combination T
def Xj(l r:ro F):oV F:=⟨l.a⁻¹*r.a,((↑l.a⁻¹:F)*(r.b-l.b),l.b-((↑l.a:F)*(↑r.a⁻¹:F))*r.b)⟩
lemma Pg(l r:ro F) x:(l.Xj r).a0 x=l.f1 (r.f1 x):=by ext<;>simp only[Xj,oV.a0,rB,f1,Prod.fst_add,Prod.snd_add,Units.val_mul,mul_inv_rev,inv_inv]<;>ring
lemma prd{p}(h:l.Xj r=l.Xj p):r=p:=by
 let H:=congrArg oV.a h
 let c:=mul_left_cancel H
 let e:=congrArg (λg:oV F=>g.v.1) h
 change(↑l.a⁻¹:F)*(r.b-l.b)=(↑l.a⁻¹:F)*(p.b-l.b) at e
 exact ro.ext c (sub_left_inj.1 (mul_left_cancel₀ (l.a⁻¹).ne_zero e))
lemma zZ(e:l≠r):l.Xj r≠1:=by
 intro h
 let L:l.Xj l=1:=by apply oV.ext<;>simp[Xj]
 exact e (prd (L.t h.s))
end ro
end
section
def e4(A:Finset (Pt F))(D:Finset F):=(A×ˢ A).filter λz=>dist z.1 z.2∈D
lemma onx(h:0∉D)(X:dist x z∈D)(H:dist x z=dist y z) (c:x.1=y.1∨x.2=y.2):x=y:=by
 let d:=λe=>h ((show dist x z=0 from e) ▸ X)
 let⟨a,b⟩:=mul_ne_zero_iff.1 d
 change(x.1-z.1)*(x.2-z.2)=(y.1-z.1)*(y.2-z.2) at H
 rcases c with l|l
 ·rw[←l] at H
  exact Pe l (sub_left_inj.1 (mul_left_cancel₀ a H))
 rw[←l] at H
 exact Pe (sub_left_inj.1 (mul_right_cancel₀ b H)) l
def Hv(A:Finset (Pt F))(f:Pt F->F)(m:Nat):=(A.image f).filter λt=>m<#(A.filter λx=>f x=t)
def wL A(D:Finset F) f m:=(e4 A D).filter λt=>f t.1∈Hv A f m
lemma WB(h:0∉D)(b:#A<=s^2) (d:#D<=K*s){f:Pt F->F}(p:f=Pf∨f=Ps):8*K*#(wL A D f (8*K^2*s))<=s^4:=by
 let L:=Hv A f (8*K^2*s)
 let e:#(wL A D f (8*K^2*s))<=#L*(#A*#D):=by
  refine lK _ (λ_ T=>(Fm.1 T).2) ?_
  intro z _
  rw[←FC]
  refine Fl (λt=>(t.2,dist t.1 t.2)) ?_ ?_
  ·intro t T
   let⟨M,d⟩:=Fm.1 (Fm.1 (Fm.1 T).1).1
   exact Fp.2 ⟨(Fp.1 M).2,d⟩
  intro⟨x,y⟩ T ⟨X,Y⟩ a e
  let⟨(e:y=Y),(c:dist x y=dist X Y)⟩:=Prod.mk.inj e
  subst Y
  let H:=(Fm.1 T).2.t (Fm.1 a).2.s
  exact Pe (onx h (Fm.1 (Fm.1 (Fm.1 T).1).1).2 c (by rcases p with rfl|rfl;exact Or.inl H;exact Or.inr H)) rfl
 calc _<=8*K*(#L*(s^2*(K*s))):=Nm _ (e.t (Nm _ (NM b d)))
  _=#L*(8*K^2*s)*s^2:=by ring
  _<=s^2*s^2:=Nl _ ((let g:=8*K^2*s;(by
   have H (t)(T:t∈Hv A f g):g<=#(A.filter λx=>f x=t):=(Fm.1 T).2.le
   have e:=Fs H
   rw[FN,smul_eq_mul,Fe _ _ f] at e
   exact e.t (FF ..):#(Hv A f g)*g<=#A)).t b)
  _=_:=by ring
def TH(A:Finset (Pt F)) m:=∀c:F,#(A.filter (λx=>x.1=c))<=m∧#(A.filter (λx=>x.2=c))<=m
lemma Prn(h:0∉D)(H:#A<=s^2) (d:#D<=K*s)(e:s^4<=K*#(e4 A D)):∃B⊆A,TH B (8*K^2*s)∧s^4<=2*K*#(e4 B D):=by
 let m:=8*K^2*s
 let B:=A.filter λx=>x.1∉Hv A Pf m∧x.2∉Hv A Ps m
 let l (f:Pt F->F)(j:f=Pf∨f=Ps)(t:F):#(B.filter λx=>f x=t)<=m:=by
  by_cases p:t∈Hv A f m
  ·let b (x)(X:x∈B):f x≠t:=by
    intro e
    rw[←e] at p
    rcases j with rfl|rfl
    ·exact(Fm.1 X).2.1 p
    exact(Fm.1 X).2.2 p
   simp[iT b]
  refine(Fc (ff _ (show B⊆A from Ff ..))).t ?_
  by_contra! o
  let⟨x,X⟩:=fC.1 ((Nz _).tl o)
  exact p (Fm.2 ⟨Fi.2 ⟨x,(Fm.1 X).1,(Fm.1 X).2⟩,o⟩)
 refine⟨B,Ff ..,λt=>⟨l _ (Or.inl rfl) t,l _ (Or.inr rfl) t⟩,?_⟩
 let T:=wL A D Pf m∪wL A D Ps m
 let c:8*K*#T<=s^4+s^4:=by
  refine le_trans (Nm _ (FU ..)) ?_
  rw[mul_add]
  exact Na (WB h H d (Or.inl rfl)) (WB h H d (Or.inr rfl))
 let i {x y:Pt F}(Y:(x,y)∈e4 A D)(X:(x,y)∉T):x∈B:=Fm.2 ⟨(Fp.1 (Fm.1 Y).1).1,λk=>X (Fu _ (Fm.2 ⟨Y,k⟩)),λk=>X (Fr _ (Fm.2 ⟨Y,k⟩))⟩
 let S:e4 A D⊆T∪T.image Pr∪e4 B D:=by
  rintro⟨x,y⟩ Y
  by_cases X:(x,y)∈T
  ·exact Fu _ (Fu _ X)
  by_cases P:(y,x)∈T
  ·exact Fu _ (Fr _ (Fi.2 ⟨(y,x),P,rfl⟩))
  exact Fr _ (Fm.2 ⟨Fp.2 ⟨i Y X,i (let g:=(x,y).2;by
    let⟨H,h⟩:=Fm.1 Y
    exact Fm.2 ⟨Fp.2 (Fp.1 H).symm,(by
     change(x.1-g.1)*(x.2-g.2)=(g.1-x.1)*(g.2-x.2)
     ring:dist x g=dist g x) ▸ h⟩) P⟩,(Fm.1 Y).2⟩)
 let a:=(Fc S).t ((FU ..).t (Nd ((FU ..).t (NA fl _)) _))
 nlinarith only[e,c,Nm K a]
end
section
variable{R:Finset (ro F)}{l r:ro F}
def l4(u:Pt F×Pt F):=(u.1,dist u.1 u.2)
def wG A(D:Finset F):=sJ (e4 A D) l4
def f2(A:Finset (Pt F))(l:ro F):=A.filter λx=>l.f1 x=x
def vD(A:Finset (Pt F))(l:ro F):=A.filter λx=>l.f1 x∈A∧x≠l.f1 x
def i6 A(l:ro F):=#(f2 A l)-1
def sH A(l:ro F):=#(vD A l)
lemma Ut A(R:Finset (ro F)):∑l∈R,sH A l<=#A^2:=by
 simp[sH,←nT]
 rw[sq,←FC]
 refine Fl (λa:(_:ro F)×Pt F=>(a.2,a.1.f1 a.2)) ?_ ?_
 ·rintro⟨l,x⟩ X
  let⟨H,b,_⟩:=Fm.1 (fM.1 X).2
  exact Fp.2 ⟨H,b⟩
 rintro⟨l,x⟩ X ⟨r,y⟩ Y c
 let⟨(e:x=y),(p:l.f1 x=r.f1 y)⟩:=Prod.mk.inj c
 subst y
 let d:x≠l.f1 x:=(Fm.1 (fM.1 X).2).2.2
 rw[ro.unique d rfl p.s]
lemma INC A(R:Finset (ro F)):∑l∈R,i6 A l^2<=#A^2:=by
 let e (l:ro F):i6 A l^2<=#(f2 A l).offDiag:=by
  rw[oD,←Nb,sq]
  exact Nl _ (NB ..)
 apply le_trans (Fs (s:=R) λl _=>e l)
 rw[←nT,sq,←FC]
 refine Fl (λt:(_:ro F)×Pt F×Pt F=>t.2) ?_ ?_
 ·rintro⟨l,x,y⟩ T
  let⟨X,Y,_⟩:=Fo.1 (fM.1 T).2
  exact Fp.2 ⟨(Fm.1 X).1,(Fm.1 Y).1⟩
 rintro⟨l,a⟩ T ⟨r,b⟩ H (i:a=b)
 subst b
 let⟨X,Y,f⟩:=Fo.1 (fM.1 T).2
 let⟨c,d,_⟩:=Fo.1 (fM.1 H).2
 have:l=r:=ro.Wx f (Fm.1 X).2 (Fm.1 Y).2 (Fm.1 c).2 (Fm.1 d).2
 rw[this]
lemma wC(A:Finset (Pt F))(h:0∉D):∃R:Finset (ro F),#(wG A D)<=2*#A^2+∑l∈R,i6 A l*sH A l:=by
 let T:=wG A D
 let B:=T.filter λt=>t.1.2≠t.2.2
 have i:#T<=#A^2+#B:=by
  have S:#(T \ B)<=#(A×ˢ A):=by
   refine Fl Pf ?_ ?_
   ·intro t a
    exact(Fm.1 (Fp.1 (Fm.1 (mem_sdiff.1 a).1).1).1).1
   have b (t)(a:t∈T \ B):t.1=t.2:=Pe (Prod.mk.inj (Fm.1 (mem_sdiff.1 a).1).2).1 (by_contra (λc=>(mem_sdiff.1 a).2 (Fm.2 ⟨(mem_sdiff.1 a).1,c⟩)))
   intro t a u s e
   exact Pe e ((b _ a).s.t (e.t (b _ s)))
  rw[FC,←sq] at S
  exact fA.t (Nd S _)
 have K (t)(a:t∈B):∃l:ro F,t.1.1∈f2 A l∧t.1.2∈vD A l∧t.2=(t.1.1,l.f1 t.1.2):=by
  rcases t with⟨⟨x,y⟩,X,z⟩
  obtain⟨a,(c:y≠z)⟩:=Fm.1 a
  obtain⟨M,i⟩:=Fm.1 a
  obtain⟨(j:x=X),(heq:dist x y=dist X z)⟩:=Prod.mk.inj i
  subst X
  obtain⟨k,J⟩:=Fp.1 M
  obtain⟨b,(p:dist x y∈D)⟩:=Fm.1 k
  have d:dist x y≠0:=by rintro o;exact h (o ▸ p)
  obtain⟨l,j,Y⟩:=ro.iss c heq d
  exact⟨l,Fm.2 ⟨(Fp.1 b).1,j⟩,Fm.2 ⟨(Fp.1 b).2,Y.s ▸ (Fp.1 (Fm.1 J).1).2,Y.s ▸ c⟩,Pe rfl Y.s⟩
 let:Nonempty (ro F):=⟨⟨1,0⟩⟩
 choose! f hf using K
 let R:=B.image f
 let L:=R.sigma λl=>f2 A l×ˢ vD A l
 have v:#B<=#L:=by
  refine Fl (λt=>⟨f t,t.1⟩) ?_ ?_
  ·intro t a
   exact fM.2 ⟨FM _ a,Fp.2 ⟨(hf _ a).1,(hf _ a).2.1⟩⟩
  intro t a u s e
  simp at e
  exact Pe e.2 (by rw[(hf t a).2.2,(hf u s).2.2,e.1,e.2])
 have q:#L<=∑l∈R,(i6 A l*sH A l+sH A l):=by
  rw[show L=_ from rfl,nT]
  apply Fs
  intro l _
  rw[FC,←NX]
  exact Nl _ (by unfold i6;omega)
 rw[Fd] at q
 refine⟨R,?_⟩
 have H:=Ut A R
 change #T<=_
 omega
lemma UJ(H:#A<=s^2) R:(∑l∈R,i6 A l*sH A l)^2<=s^6*∑l∈R,sH A l:=by
 let a:∑l∈R,sH A l^2<=s^2*∑l∈R,sH A l:=by
  rw[fm]
  apply Fs
  intro l _
  rw[sq]
  exact Nl _ ((FF ..).t H)
 refine(fq ..).t ?_
 exact(NM ((INC A R).t (Np H 2)) a).t (le_of_eq (by ring))
lemma WL(h:0∉D)(j:0<s)(H:#A<=s^2):#(wG A D)<=3*s^5:=by
 obtain⟨R,b⟩:=wC A h
 have a:(∑l∈R,i6 A l*sH A l)^2<=(s^5)^2:=(UJ H R).t ((Nm _ ((Ut A R).t (Np H 2))).t (le_of_eq (by ring)))
 have c:∑l∈R,i6 A l*sH A l<=s^5:=by
  by_contra! T
  exact(nW T (by decide:2≠0)).ng a
 have hu:#A^2<=s^5:=(Np H 2).t (by rw[←pow_mul];exact NL j (by simp))
 omega
structure MY(A:Finset (Pt F))(R:Finset (ro F))(s m:Nat):Prop where
 s3:#R<=m^2*s^2
 Rh:∀l∈R,s<=m*i6 A l
 t5:s^4<=m^2*∑l∈R,sH A l
lemma JE(S:0<s)(H:#A<=s^2) (a:s^5<=K*(2*#A^2+∑l∈R,i6 A l*sH A l)) (c:8*K<=s):∃B,MY A B s (4*K):=by
 let B:=R.filter λl=>s<=4*K*i6 A l
 let T:=R.filter λl=>¬s<=4*K*i6 A l
 have b (l)(L:l∈B):s<=4*K*i6 A l:=(Fm.1 L).2
 have C:#B<=(4*K)^2*s^2:=by
  apply NO _ (pow_pos S 2)
  calc _=∑ _l∈B,s^2:=by simp
   _<=∑l∈B,(4*K)^2*i6 A l^2:=Fs λl L=>by rw[←mul_pow];exact Np (b l L) _
   _<=_:=by
    rw[←fm]
    exact(Nm _ ((INC A B).t (Np H 2))).t (le_of_eq (by ring))
 have L:4*K*∑l∈T,i6 A l*sH A l<=s^5:=by
  rw[fm]
  calc
   _<=∑l∈T,s*sH A l:=Fs λl L=>by
     rw[←mul_assoc]
     exact Nl _ (not_le.1 (Fm.1 L).2).le
   _<=_:=by
    rw[←fm]
    exact(Nm _ ((Ut A T).t (Np H 2))).t (le_of_eq (by ring))
 have u:8*K*#A^2<=s^5:=(NM c (Np H 2)).t (le_of_eq (by ring))
 have e:(∑l∈B,i6 A l*sH A l)+(∑l∈T,i6 A l*sH A l)=∑l∈R,i6 A l*sH A l:=sF ..
 rw[←e] at a
 refine⟨B,C,b,No ?_ (pow_pos S 6)⟩
 calc _=(s^5)^2:=by ring
  _<=_:=Np (by nlinarith[a,L,u,S]) 2
  _=(4*K)^2*(∑l∈B,i6 A l*sH A l)^2:=mul_pow ..
  _<=_:=Nm _ (UJ H B)
  _=_:=by ring
lemma yM(h:0∉D)(u:0<s)(H:#A<=s^2) (d:#D<=K*s)(e:s^4<=2*K*#(e4 A D))(b:32*K^3<=s):∃B,MY A B s (16*K^3):=by
 let⟨R,a⟩:=wC A h
 let T:=(by
  have S:#((e4 A D).image l4)<=s^2*(K*s):=by
   refine le_trans (Fc (t:=A×ˢ D) ?_) (by rw[FC];exact NM H d)
   intro w J
   obtain⟨i,j,rfl⟩:=Fi.1 J
   exact Fp.2 ⟨(Fp.1 (Fm.1 j).1).1,(Fm.1 j).2⟩
  apply NO _ (pow_pos u 3)
  calc _=(s^4)^2:=by ring
   _<=(2*K*#(e4 A D))^2:=Np e _
   _=(2*K)^2*#(e4 A D)^2:=mul_pow ..
   _<=(2*K)^2*(s^2*(K*s)*#(wG A D)):=Nm _ ((cw _ l4).t (Nl _ S))
   _=_:=by ring:s^5<=4*K^3*#(wG A D)).t (Nm _ a)
 simpa[show 4*(4*K^3)=16*K^3 by ring] using JE u H T (by omega)
end
section
variable{S H:Finset (oV F)}
def hT(A:Finset (Pt F))(g:oV F):=A.filter λx=>g.a0 x∈A
def m9 A s m(g:oV F):=s^2<=m*#(hT A g)
def vZ(A:Finset (Pt F)):=((A×ˢ A).image (λt=>dist t.1 t.2)).erase 0
def Bm(A:Finset (Pt F)):=sJ (e4 A (vZ A)) (λt=>dist t.1 t.2)
lemma yG(H:0<s)(a:#A<=s^2):#(Bm A)<=3*s^7:=by
 let D:=vZ A
 let b:=(let c:=e4 A D;let d:(Pt F×Pt F)->F:=λt=>dist t.1 t.2;let h:∀i∈(e4 A D),Pf i∈A:=λ_ T=>(Fp.1 (Fm.1 T).1).1;let j:∀i∈(e4 A D),(λt=>dist t.1 t.2) i∈D:=λ_ T=>(Fm.1 T).2;(by
  rw[IX c D d j,IX c (A×ˢ D) _ (λi hi=>Fp.2 ⟨h i hi,j i hi⟩),fP,fT,fm]
  apply Fs
  intro t _
  let S:=c.filter λi=>d i=t
  have C:#S=∑u∈A,#(S.filter λi=>Pf i=u):=by
   rw[Fe _ _ Pf,FO (λi hi=>h i (Fm.1 hi).1)]
  have e (u):c.filter (λi=>(Pf i,d i)=(u,t))=S.filter λi=>Pf i=u:=by
   ext i
   simp[S,and_assoc,and_comm]
  simp_rw [e]
  change #S^2<=_
  rw[C]
  simpa using sq_sum_le_card_mul_sum_sq (s:=A) (f:=λu=>#(S.filter λi=>Pf i=u)):#(sJ c d)<=#A*#(sJ c (λx=>(Pf x,d x)))))
 exact b.t ((NM a (WL (FJ _ _) H a)).t (le_of_eq (by ring)))
def XL A(g:oV F):=(hT A g×ˢ hT A g).filter λz=>dist z.1 z.2≠0
lemma KZ(T:TH A k) g:#(hT A g)^2<=#(XL A g)+#(hT A g)*(2*k):=by
 let B:=hT A g
 let Z:=(B×ˢ B).filter λz=>¬dist z.1 z.2≠0
 let a:#(XL A g)+#Z=#(B×ˢ B):=FA _
 let c:#Z<=#B*(2*k):=by
  refine lK Pf (λ_ b=>(Fp.1 (Fm.1 b).1).1) ?_
  intro x _
  let U:=A.filter (λy=>y.1=x.1)
  let W:=A.filter (λy=>y.2=x.2)
  let H:=(FU ..).t ((Na (T x.1).1 (T x.2).2).t (two_mul _).s.le)
  refine(Fl Ps ?_ ?_).t H
  ·rintro⟨y,z⟩ h
   let⟨h,(e:y=x)⟩:=Fm.1 h
   subst y
   let⟨h,c⟩:=Fm.1 h
   let b:=(Fm.1 (Fp.1 h).2).1
   rcases mul_eq_zero.1 (not_not.1 c) with a|a
   ·exact Fu _ (Fm.2 ⟨b,(sub_eq_zero.1 a).s⟩)
   exact Fr _ (Fm.2 ⟨b,(sub_eq_zero.1 a).s⟩)
  intro t T u H e
  exact Pe ((Fm.1 T).2.t (Fm.1 H).2.s) e
 rw[FC,←sq] at a
 exact a.s.le.trans (NA c _)
def Snd(g:oV F)(z:Pt F×Pt F):=(g.a0 z.1,g.a0 z.2)
lemma KY(Z:(x,y)∈XL A g):((x,y),Snd g (x,y))∈Bm A:=by
 let⟨c,(e:dist x y≠0)⟩:=Fm.1 Z
 let⟨X,a⟩:=Fm.1 (Fp.1 c).1
 let⟨Y,b⟩:=Fm.1 (Fp.1 c).2
 let M:dist x y∈vZ A:=fE.2 ⟨e,Fi.2 ⟨(x,y),Fp.2 ⟨X,Y⟩,rfl⟩⟩
 exact Fm.2 ⟨Fp.2 ⟨Fm.2 ⟨Fp.2 ⟨X,Y⟩,M⟩,Fm.2 ⟨Fp.2 ⟨a,b⟩,(g.iso x y).s ▸ M⟩⟩,(g.iso x y).s⟩
lemma Vx A(S:Finset (oV F)):∑g∈S,#(XL A g)<=#(Bm A):=by
 rw[←nT]
 refine Fl (λt=>(t.2,Snd t.1 t.2)) ?_ ?_
 ·rintro⟨g,x,y⟩ T
  exact KY (fM.1 T).2
 rintro⟨g,x,y⟩ T ⟨h,u,v⟩ hu e
 change((x,y),Snd g (x,y))=((u,v),Snd h (u,v)) at e
 simp[Snd] at e
 let⟨⟨rfl,rfl⟩,E,H⟩:=e
 let a:x≠y:=by
  intro b
  exact(Fm.1 (fM.1 T).2).2 (by simp[b,dist,Q])
 rw[oV.T4 a E H]
lemma Ou(h:0<s)(b:#A<=s^2) (T:TH A (k*s))(l:4*m*k<=s)(a:∀g∈S,m9 A s m g):#S<=6*m^2*s^3:=by
 apply NO _ (pow_pos h 4)
 calc _=∑ _g∈S,s^4:=by simp
  _<=∑g∈S,2*m^2*#(XL A g):=Fs λg hg=>let c:=a g hg;by
    have a:4*k*s<=#(hT A g):=by
     have M:0< m:=Ng ((pow_pos h 2).te c)
     apply No _ M
     exact(le_of_eq (show m*(4*k*s)=4*m*k*s by ring)).t ((Nl _ l).t (by rw[←sq];exact c))
    have b:#(hT A g)^2<=2*#(XL A g):=by
     nlinarith[KZ T g,Nm #(hT A g) a]
    calc _=(s^2)^2:=by ring
     _<=_:=Np (show s^2<=m*#(hT A g) from c) 2
     _=_:=mul_pow ..
     _<=_:=Nm _ b
     _=_:=by ring
  _<=_:=by
   rw[←fm]
   exact(Nm _ ((Vx A S).t (yG h b))).t (le_of_eq (by ring))
end
section
variable{R:Finset (ro F)}{l r:ro F}
abbrev BR F[Field F]:=ro F×ro F
def product(t:BR F):=t.1.Xj t.2
def points A(g:oV F)(t:BR F):=(f2 A t.2).filter λz=>g.a0 z≠z
lemma Kq{t u} (T:product t=g)(U:product u=g) (X:x∈points A g t)(b:x∈points A g u):t=u:=by
 let⟨L,c⟩:=Fm.1 X
 let H:t.1.f1 x=g.a0 x:=by
  rw[←T,product,ro.Pg,(Fm.1 L).2]
 let a:u.1.f1 x=g.a0 x:=by
  rw[←U,product,ro.Pg,(Fm.1 (Fm.1 b).1).2]
 let e:=ro.unique (Ne.symm c) H a
 exact Pe e (ro.prd (show t.1.Xj t.2=t.1.Xj u.2 from T.t (by rw[e];exact U.s)))
lemma KU(h:MY A R s m)(j:0<s)(f:#A<=s^2) {U:Finset (BR F)}(b:U⊆R×ˢ R)(e:g≠1) (T:∀t∈U,product t=g):#U<=m*s:=by
 let B:=U.sigma (points A g)
 have c:#B<=#A:=by
  refine Fl (λt=>t.2) ?_ ?_
  ·intro t d
   exact(Fm.1 (Fm.1 (fM.1 d).2).1).1
  rintro⟨t,x⟩ H ⟨u,y⟩ a (c:x=y)
  subst y
  obtain⟨H,X⟩:=fM.1 H
  obtain⟨a,Y⟩:=fM.1 a
  have b:t=u:=Kq (T _ H) (T _ a) X Y
  rw[b]
 apply NO _ j
 calc _=∑ _t∈U,s:=by simp
  _<=∑t∈U,m*#(points A g t):=Fs λt T=>(h.Rh _ (Fp.1 (b T)).2).t (Nm _ (by
     let L:=(f2 A t.2).filter λz=>g.a0 z=z
     have a:#L<=1:=by
      refine nD.2 ?_
      intro x X y Y
      by_contra H
      exact e (oV.T4 H ((Fm.1 X).2.t (oV.a8 _).s) ((Fm.1 Y).2.t (oV.a8 _).s))
     have H:#L+#(points A g t)=#(f2 A t.2):=FA _
     unfold i6
     omega))
  _=m*#B:=by rw[←fm,←nT]
  _<=m*s^2:=Nm _ (c.t f)
  _=_:=by ring
def Ov A(t:BR F):=#(vD A t.1∩vD A t.2)
lemma OL A(t:BR F):Ov A t<=#(hT A (product t)):=by
 refine Fl _ ?_ t.2.injective.injOn
 intro x X
 let⟨a,b⟩:=fi.1 X
 exact Fm.2 ⟨(Fm.1 b).2.1,by rw[product,ro.Pg,ro.wc];exact(Fm.1 a).2.1⟩
lemma WG{α}{Z:Finset α}{u:α->Nat}{a b d W:Nat} (B:0<b)(H:0<d) (h:a*b<=W*∑x∈Z,u x)(C:#Z<=d*a)(S:∀x∈Z,u x<=b):a<=2*W*#(Z.filter λx=>b<=2*d*W*u x):=by
 let L:=Z.filter λx=>b<=2*d*W*u x
 let M:=Z.filter λx=>¬b<=2*d*W*u x
 have c:∑x∈Z,u x=(∑x∈L,u x)+(∑x∈M,u x):=(sF ..).s
 have e:∑x∈L,u x<=#L*b:=by
  simpa using Fs (s:=L) (λx X=>S x (Fm.1 X).1)
 have f:2*W*(∑x∈M,u x)<=a*b:=by
  apply No _ H
  rw[←mul_assoc,show d*(2*W)=2*d*W by ring,fm]
  calc _<=∑ _x∈M,b:=Fs λx X=>(not_le.1 (Fm.1 X).2).le
   _=#M*b:=by simp
   _<=d*a*b:=Nl _ ((FF ..).t C)
   _=_:=mul_assoc ..
 rw[c] at h
 apply NO _ B
 change a*b<=2*W*#L*b
 nlinarith only[h,f,Nm W e]
lemma Yw(h:MY A R s m)(c:0<s)(M:0< m)
  (a:#A<=s^2)(L:2*m^3<=s):∃S:Finset (oV F),s^3<=4*m^8*#S∧∀g∈S,m9 A s (4*m^8) g:=by
 let⟨U,J,j,e⟩:∃U⊆R×ˢ R,s^4<=4*m^4*#U∧∀t∈U,t.1≠t.2∧m9 A s (2*m^8) (product t):=by
  let Z:=R×ˢ R
  let W:=Z.filter λt=>s^2<=2*m^4*m^4*Ov A t
  have j:#Z<=m^4*s^4:=by
   unfold Z
   rw[FC,←sq]
   exact(Np h.s3 2).t (le_of_eq (by ring))
  have o:s^4*s^2<=m^4*∑t∈Z,Ov A t:=(le_of_eq (by ring:s^4*s^2=s^6)).t (by
    have L:=Hm R A (vD A) (λ_ _=>Ff ..)
    apply No _ (pow_pos c 2)
    calc
     _=(s^4)^2:=by ring
     _<=_:=Np h.t5 2
     _=m^4*(∑l∈R,#(vD A l))^2:=by unfold sH;ring
     _<=_:=Nm _ (L.t (Nl _ a))
     _=_:=by unfold Ov;ring)
  have b:s^4<=2*m^4*#W:=WG (pow_pos c 2) (pow_pos M 4) o j
   (λt _=>(OL _ t).t ((FF ..).t a))
  let U:=W.filter (λt=>t.1≠t.2)
  have u:U⊆Z:=(Ff ..).t (Ff ..)
  have J:#W<=#U+#R:=by
   refine le_trans (Fc (t:=U∪R.diag) ?_) ((FU ..).t (by rw[diag_card]))
   rintro⟨l,r⟩ T
   by_cases e:l=r
   ·exact Fr _ (Fk.2 ⟨(Fp.1 (Fm.1 T).1).1,e⟩)
   exact Fu _ (Fm.2 ⟨T,e⟩)
  have H:4*m^4*#R<=s^4:=calc
   _<=4*m^4*(m^2*s^2):=Nm _ h.s3
   _=(2*m^3)^2*s^2:=by ring
   _<=s^2*s^2:=Nl _ (Np L _)
   _=_:=by ring
  refine⟨U,u,by nlinarith only[b,H,Nm (m^4) J],?_⟩
  intro t T
  obtain⟨T,e⟩:=Fm.1 T
  have J:s^2<=2*m^4*m^4*Ov A t:=(Fm.1 T).2
  rw[show 2*m^4*m^4=2*m^8 by ring] at J
  exact⟨e,J.t (Nm _ (OL _ _))⟩
 let S:=U.image product
 refine⟨S,?_,?_⟩
 ·let H:#U<=#S*(m*s):=by
   refine lK product (λ_ T=>FM _ T) ?_
   intro g K
   obtain⟨t,T,rfl⟩:=Fi.1 K
   exact KU h c a ((Ff ..).t J)
    (ro.zZ (e _ T).1) (λ_ T=>(Fm.1 T).2)
  apply NO _ c
  calc
   _=s^4:=by ring
   _<=4*m^4*(#S*(m*s)):=j.t (Nm _ H)
   _=4*m^5*#S*s:=by ring
   _<=_:=by gcongr;simp
 intro g K
 obtain⟨t,T,rfl⟩:=Fi.1 K
 exact(e _ T).2.t (Nl _ (Nl _ (by decide)))
end
section
variable{S H:Finset (oV F)}
@[simp] lemma oV.cnc(g:oV F) x:g.a0 (g⁻¹.a0 x)=x:=by rw[←oV.Uu,mul_inv_cancel,oV.a8]
@[simp] lemma oV.ZY(g:oV F) x:g⁻¹.a0 (g.a0 x)=x:=by rw[←oV.Uu,inv_mul_cancel,oV.a8]
lemma hts A(g:oV F):#(hT A g)<=#(hT A g⁻¹):=by
 refine Fl g.a0 ?_ g.Vj.injOn
 intro x X
 let⟨X,e⟩:=Fm.1 X
 exact Fm.2 ⟨e,by simpa⟩
lemma jO A(g h:oV F):#(hT A g⁻¹∩hT A h⁻¹)<=#(hT A (g⁻¹*h)):=by
 refine Fl _ ?_ h⁻¹.Vj.injOn
 intro x X
 let⟨X,e⟩:=fi.1 X
 exact Fm.2 ⟨(Fm.1 e).2,by rw[oV.Uu,oV.cnc];exact(Fm.1 X).2⟩
def wB:Nat:=5000
structure Bn(A:Finset (Pt F))(S H:Finset (oV F))(f:oV F) (s K:Nat):Prop where
 group:Products.ZE H
 gw:∀j:Nat,j<=wB->#(H^j)<=K*s^3
 s3:s^3<=K*#S Rh:∀g∈S,m9 A s K g
 CST:∀g∈S,g*f⁻¹∈H
 T3:TH A (K*s)
 bound:#A<=s^2
def s5 m:=6*(72*m^8)^2
def rG k m:=k+4*(72*m^8)*k+m+s5 m*Products.gC (2*m^4*(s5 m)^2)^wB
lemma G7(Q:0<s)(M:0< m)
  (a:#A<=s^2)(T:TH A (k*s))(L:rG k m<=s)
  (hc:s^3<=m*#S)(l:∀g∈S,m9 A s m g):∃U H f,Bn A U H f s (rG k m):=by
 let b:=s5 m
 let d:=2*m^4*b^2
 let c:=Products.gC d
 let K:=rG k m
 have e:K=k+4*(72*m^8)*k+m+b*c^wB:=rfl
 have B:0<b:=by unfold b s5;positivity
 have r:0<d:=by unfold d;positivity
 have C:0<c:=by unfold c Products.gC;positivity
 have D:m<=72*m^8:=(NS (by decide:8≠0) m).t
  (Nt _ (by decide))
 have E:4*(72*m^8)*k<=s:=le_trans (show _<=K by rw[e];omega) L
 have G:=Ou Q a T ((Nl _ (Nm _ D)).t E) l
 obtain⟨Z,v,u⟩:∃Z:Finset (oV F),s^6<=2*m^4*#(Products.LK S S Z)/\∀g∈Z,m9 A s (72*m^8) g:=by
  let W:=S×ˢ S
  let v (t:oV F×oV F):=#(hT A (t.1⁻¹*t.2))
  have e:s^5<=m^2*∑g∈S,#(hT A g⁻¹):=calc
   _=s^3*s^2:=by ring
   _<=m*#S*s^2:=Nl _ hc
   _=m*∑ _g∈S,s^2:=by simp[mul_assoc]
   _<=m*∑g∈S,m*#(hT A g⁻¹):=Nm _ (Fs
    λg E=>(l g E).t (Nm _ (hts ..)))
   _=_:=by rw[←fm,←mul_assoc,sq]
  have l:=Hm S A (λg=>hT A g⁻¹) (λ_ _=>Ff ..)
  have T:s^6*s^2<=m^4*∑t∈W,v t:=by
   apply No _ (pow_pos Q 2)
   calc
    _=(s^5)^2:=by ring
    _<=_:=Np e 2
    _=m^4*(∑g∈S,#(hT A g⁻¹))^2:=by ring
    _<=_:=Nm _ (l.t
      (NM a (Fs λt _=>jO A t.1 t.2)))
    _=_:=by unfold W v;ring
  have I:#W<=(6*m^2)^2*s^6:=by
   unfold W
   rw[FC,←sq]
   exact(Np G 2).t (le_of_eq (by ring))
  have b:=WG (pow_pos Q 2) (by positivity) T I
   (λt _=>(FF ..).t a)
  let Z:=(W.image λt=>t.1⁻¹*t.2).filter (m9 A s (72*m^8))
  refine⟨Z,b.t (Nm _ (Fc ?_)),λ_ E=>(Fm.1 E).2⟩
  intro t l
  obtain⟨T,l⟩:=Fm.1 l
  rw[show 2*(6*m^2)^2*m^4=72*m^8 by ring] at l
  exact Fm.2 ⟨T,Fm.2 ⟨FM _ T,l⟩⟩
 have Y:#S<=b*s^3:=G.t (Nl _
  (Nm _ (Np D _)))
 have o:#Z<=b*s^3:=Ou Q a T E u
 have X:(b*s^3)^2<=d*#(Products.LK S S Z):=by
  calc
   _=b^2*s^6:=by ring
   _<=_:=Nm _ v
   _=_:=by unfold d;ring
 obtain⟨H,f,q,w,P⟩:=Products.bsg r (nP B (pow_pos Q 3)) Y Y o X
 have i:c<=K:=by
  refine le_trans (NS (by decide:wB≠0) c) ?_
  exact(Nt _ B).t (by rw[e];omega)
 have p:k*s<=K*s:=Nl _ (by rw[e];omega)
 refine⟨S.filter (λg=>g*f⁻¹∈H),H,f,q,?_,?_,?_,λ_ h=>(Fm.1 h).2,λx=>⟨((T x).1.t p),((T x).2.t p)⟩,a⟩
 ·intro j J
  refine(w j).t ?_
  rw[mul_right_comm]
  exact Nl _ ((Nm b
   (NL C J)).t (show b*c^wB<=K by rw[e];omega))
 ·exact(Nt _ B).t (P.t (Nl _ i))
 intro g h
 exact(l g (Fm.1 h).1).t
  (Nl _ (show m<=K by rw[e];omega))
section
variable{f:oV F}{a b:Fˣ}{i j:Nat}
def R(H:Finset (oV F)):=H.image oV.a
lemma Tj(H:Finset (oV F)):∃B:Nat->Finset (Pt F),∀j x,x∈B j↔oV.s7 x∈H^j:=by
 refine⟨λj=>((H^j).filter (λg=>g.a=1)).image oV.v,λj x=>?_⟩
 constructor
 ·intro X
  obtain⟨g,T,rfl⟩:=Fi.1 X
  let⟨c,e⟩:=Fm.1 T
  rwa[show oV.s7 g.v=g from oV.ext e.s rfl]
 exact λX=>Fi.2 ⟨_,Fm.2 ⟨X,rfl⟩,rfl⟩
def V(H:Finset (oV F)) j:=(Tj H).choose j
lemma BV:x∈V H j↔oV.s7 x∈H^j:=(Tj H).choose_spec j x
lemma mmR:a∈R H↔∃g∈H,g.a=a:=Fi
lemma P7(G:g∈H^i)(c:h∈H^j):g*h∈H^(i+j):=by
 rw[pow_add]
 exact mem_mul.2 ⟨g,G,h,c,rfl⟩
lemma Vm(h:Products.ZE H)(e:i<=j):V H i⊆V H j:=λ_ X=>BV.2 (h.mono e (BV.1 X))
lemma VA(X:x∈V H i)(Y:y∈V H j):x+y∈V H (i+j):=by
 rw[BV,oV.shf]
 exact P7 (BV.1 X) (BV.1 Y)
lemma VO(h:Products.ZE H)(d:a∈R H)(X:x∈V H j):rB a x∈V H (j+2):=by
 obtain⟨g,T,rfl⟩:=mmR.1 d
 rw[BV,oV.C3,show j+2=1+j+1 by omega]
 let c:=h.sub (show 0<1 by simp) T
 exact P7 (P7 c (BV.1 X)) (h.wV c)
lemma Bn.qB(u:Bn A S H f s K)(G:g∈S)(c:h∈S):g*h⁻¹∈H^2:=by
 rw[sq]
 exact mem_mul.2 ⟨_,u.CST _ G,_,u.group.i2 (u.CST _ c),by group⟩
lemma Bn.Vh(u:Bn A S H f s K):s^5<=K^2*#(S.sigma (hT A)):=by calc _=s^3*s^2:=by ring
  _<=K*#S*s^2:=Nl _ u.s3
  _=K*∑ _g∈S,s^2:=by simp[mul_assoc]
  _<=K*∑g∈S,K*#(hT A g):=Nm _ (Fs (λg J=>u.Rh g J))
  _=_:=by rw[←fm,←nT,←mul_assoc,sq]
lemma Bn.oW(u:Bn A S H f s K)(l:0<s):s<=K^2*#(R H):=by
 let Z:=S.sigma (NY.RD.hT A)
 let J:#Z<=#((R H)×ˢ (A×ˢ A)):=by
  refine Fl (λt=>((t.1*f⁻¹).a,t.2,t.1.a0 t.2)) ?_ ?_
  ·intro t T
   let⟨j,X⟩:=fM.1 T
   exact Fp.2 ⟨FM _ (u.CST _ j),Fp.2 (Fm.1 X)⟩
  rintro⟨g,x⟩ T ⟨h,y⟩ hu e
  let⟨(c:(g*f⁻¹).a=(h*f⁻¹).a),L⟩:=Prod.mk.inj e
  obtain⟨(rfl:x=y),M⟩:=Prod.mk.inj L
  rw[oV.OI,oV.OI] at c
  have:g=h:=oV.yO (mul_right_cancel c) M
  rw[this]
 rw[FC,FC] at J
 apply NO _ (pow_pos l 4)
 calc _=s^5:=by ring
  _<=_:=u.Vh
  _<=K^2*(#(R H)*(s^2*s^2)):=Nm _ (J.t (Nm _ (NM u.bound u.bound)))
  _=_:=by ring
def g0 A z(g:oV F):=(hT A g).filter (λx=>dist (g.a0 x) z≠0)
lemma g8(T:TH A (K*s))(l:4*K^2<s)(c:m9 A s K g) z:s^2<=2*K*#(g0 A z g):=by
 let L:=A.filter (λy=>y.1=z.1)
 let M:=A.filter (λy=>y.2=z.2)
 let D:=(hT A g).filter λx=>¬dist (g.a0 x) z≠0
 let e:#(g0 A z g)+#D=#(hT A g):=FA _
 let d:#D<=#(L∪M):=by
  refine Fl g.a0 ?_ g.Vj.injOn
  intro x X
  let⟨X,c⟩:=Fm.1 X
  let Y:=(Fm.1 X).2
  let c:=not_not.1 c
  rcases mul_eq_zero.1 c with h|h
  ·exact Fu _ (Fm.2 ⟨Y,sub_eq_zero.1 h⟩)
  exact Fr _ (Fm.2 ⟨Y,sub_eq_zero.1 h⟩)
 unfold m9 at c
 rw[←e] at c
 nlinarith[c,Nm K (d.t ((FU ..).t (Na (T z.1).1 (T z.2).2))),Nl s l.le]
lemma Bn.f2(u:Bn A S H f s K)(l:4*K^2<s)(z:Pt F):∃(g:oV F)(y:Pt F),g∈H^2∧g.a≠1∧g.a0 y=y∧dist y z≠0:=by
 have J:0<s:=NZ l
 let Z:=S.sigma (g0 A z)
 have d:s^5<=2*K^2*#Z:=calc _=s^3*s^2:=by ring
  _<=K*#S*s^2:=Nl _ u.s3
  _=K*∑ _g∈S,s^2:=by simp[mul_assoc]
  _<=K*∑g∈S,2*K*#(g0 A z g):=Nm _ (Fs (λg L=>g8 u.T3 l (u.Rh _ L) z))
  _=_:=by rw[←fm,←nT,←mul_assoc,show K*(2*K)=2*K^2 by ring]
 by_contra T
 have j:#Z<=#(A×ˢ A):=by
  refine Fl (λt=>(t.2,t.1.a0 t.2)) ?_ ?_
  ·intro t h
   exact Fp.2 (Fm.1 (Fm.1 (fM.1 h).2).1)
  rintro⟨g,x⟩ L ⟨h,y⟩ Y e
  obtain⟨(rfl:x=y),(c:g.a0 x=h.a0 x)⟩:=Prod.mk.inj e
  by_cases k:g.a=h.a
  ·rw[oV.yO k c]
  obtain⟨L,X⟩:=fM.1 L
  exact False.elim (T ⟨g*h⁻¹,g.a0 x,u.qB L (fM.1 Y).1,by rwa[oV.OI,oV.anv,ne_eq,mul_inv_eq_one],by rw[oV.Uu,c,oV.ZY,c],(Fm.1 X).2⟩)
 rw[FC] at j
 have c:=d.t (Nm _ (j.t (NM u.bound u.bound)))
 have B:s<=2*K^2:=NO (by rw[show s*s^4=s^5 by ring,show s^4=s^2*s^2 by ring];exact c) (pow_pos J 4)
 omega
lemma Bn.v5(u:Bn A S H f s K)(L:4*K^2<s):∃x∈V H 8,Q x≠0:=by
 obtain⟨g,x,T,c,X,_⟩:=u.f2 L 0
 obtain⟨h,y,l,d,Y,o⟩:=u.f2 L x
 refine⟨(h*g).v-(g*h).v,?_,?_⟩
 ·rw[BV,oV.vh (show(h*g).a=(g*h).a from mul_comm ..)]
  exact P7 (P7 l T) (u.group.wV (P7 T l))
 have ne {a:Fˣ}(h:a≠1):1-(a:F)≠0:=sub_ne_zero.2 (λe=>h (Units.ext e.s))
 rw[(by
  have c:=eq_sub_of_add_eq' Y
  have d:=eq_sub_of_add_eq' X
  rw[oV.vml,oV.vml,show h.v=y-rB h.a y from c,show g.v=x-rB g.a x from d]
  ext<;>simp[rB]<;>ring:(h*g).v-(g*h).v=((1-(h.a:F))*(1-(g.a:F))*(y.1-x.1),(1-(↑h.a⁻¹:F))*(1-(↑g.a⁻¹:F))*(y.2-x.2)))]
 have t:=mul_ne_zero_iff.1 o
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (ne d) (ne c)) t.1) (mul_ne_zero (mul_ne_zero (ne (inv_ne_one.2 d)) (ne (inv_ne_one.2 c))) t.2)
lemma Ow{α}[DecidableEq α] x y:#({x,y}:Finset α)<=2:=(cL x {y}).t (by simp)
lemma YZ(a b:Fˣ):((↑a⁻¹:F)+↑b⁻¹)*((a:F)*b)=(a:F)+b:=by rw[add_mul,←mul_assoc,a.inv_mul,one_mul,mul_comm (a:F),←mul_assoc,b.inv_mul,one_mul,add_comm]
lemma pq{c d:Fˣ}(l:(a:F)+b≠0) (u:(a:F)+b=(c:F)+d)(v:(↑a⁻¹:F)+↑b⁻¹=(↑c⁻¹:F)+↑d⁻¹):(c,d)=(a,b)∨(c,d)=(b,a):=by
 have p:(↑a⁻¹:F)+↑b⁻¹≠0:=λe=>l (by rw[←YZ,e,zero_mul])
 have e:(a:F)*b=(c:F)*d:=mul_left_cancel₀ p (by rw[YZ,v,YZ,u])
 have o:((c:F)-a)*((c:F)-b)=0:=by linear_combination e-(c:F)*u
 rcases mul_eq_zero.1 o with h|h
 ·have C:c=a:=Units.ext (sub_eq_zero.1 h)
  subst c
  exact Or.inl (Pe rfl (Units.ext (add_left_cancel u.s)))
 have C:c=b:=Units.ext (sub_eq_zero.1 h)
 subst c
 rw[add_comm (a:F)] at u
 exact Or.inr (Pe rfl (Units.ext (add_left_cancel u.s)))
def WR x(z:Fˣ×Fˣ):=rB z.1 x+rB z.2 x
lemma orb(h:Products.ZE H)(X:x∈V H 8)(w:Q x≠0) (G:2<=#(R H)):#(R H)^2<=4*#(V H 20):=by
 let Z:=R H×ˢ R H
 let W:=Z.filter λt=>(t.1:F)+t.2≠0
 let D:=Z.filter λt=>¬(t.1:F)+t.2≠0
 have p:#W+#D=#(R H)^2:=(FA _).t (by rw[FC,sq])
 have v:#D<=#(R H):=by
  refine Fl Pf ?_ ?_
  ·exact λ_ T=>(Fp.1 (Fm.1 T).1).1
  intro t T u S e
  have l:=not_not.1 (Fm.1 T).2
  have q:=not_not.1 (Fm.1 S).2
  rw[e] at l
  exact Pe e (Units.ext (add_left_cancel (l.t q.s)))
 have s:#W<=#(V H 20)*2:=by
  refine lK (WR x) ?_ ?_
  ·intro t T
   obtain⟨r,B⟩:=Fp.1 (Fm.1 T).1
   exact VA (H:=H) (i:=10) (j:=10) (x:=rB t.1 x) (y:=rB t.2 x) (VO (j:=8) h r X) (VO (j:=8) h B X)
  intro z _
  set Y:=W.filter (λt=>WR x t=z)
  rcases Y.eN with o|⟨⟨a,b⟩,T⟩
  ·simp[o]
  refine(Fc ?_).t (Ow (a,b) (b,a))
  rintro⟨c,d⟩ S
  obtain⟨l,p⟩:=Fm.1 T
  simpa only[fN,fG] using(let f:=p.t (Fm.1 S).2.s;by
   obtain⟨S,J⟩:=mul_ne_zero_iff.1 w
   refine pq (show(a:F)+b≠0 from(Fm.1 l).2) (mul_right_cancel₀ S ?_) (mul_right_cancel₀ J ?_)
   ·rw[add_mul,add_mul];exact congrArg Pf f
   rw[add_mul,add_mul];exact congrArg Ps f)
 nlinarith only[p,v,s,Nl #(R H) G]
lemma Bn.vol(u:Bn A S H f s K)(J:j<wB):#(R H)*#(V H j)<=K*s^3:=(by
 have k:∀a∈R H,∃g:oV F,g∈H∧g.a=a:=λ_ c=>mmR.1 c
 choose! r e using k
 rw[←FC]
 refine Fl (λt=>oV.s7 t.2*r t.1) ?_ ?_
 ·intro t T
  obtain⟨c,X⟩:=Fp.1 T
  rw[pow_succ]
  exact mem_mul.2 ⟨_,BV.1 X,_,(e _ c).1,rfl⟩
 rintro⟨a,x⟩ T ⟨b,y⟩ hu (l:oV.s7 x*r a=oV.s7 y*r b)
 have d:=congrArg oV.a l
 simp[oV.OI,oV.shi,one_mul,(e a (Fp.1 T).1).2,(e b (Fp.1 hu).1).2] at d
 subst b
 exact Pe rfl (congrArg oV.v (mul_right_cancel l)):#(R H)*#(V H j)<=#(H^(j+1))).t (u.gw (j+1) J)
lemma Bn.v7(u:Bn A S H f s K)(h:0<s)(J:j<wB):#(V H j)<=K^3*s^2:=by
 apply No _ h
 calc _<=_:=Nl _ (u.oW h)
  _=K^2*(#(R H)*#(V H j)):=mul_assoc ..
  _<=_:=Nm _ (u.vol J)
  _=_:=by ring
lemma Bn.yT(u:Bn A S H f s K)(l:4*K^2<s):4<#(R H):=by
 by_contra! h
 nlinarith[l,(u.oW (NZ l)),Nm (K^2) h]
def tr(a:Fˣ):F:=(a:F)+↑a⁻¹
def t8(H:Finset (oV F)):=(R H).image tr
lemma Vt{t}(h:Products.ZE H)(T:t∈t8 H)(X:x∈V H j):t•x∈V H (2*j+4):=by
 obtain⟨a,c,rfl⟩:=Fi.1 T
 rw[(λa x=>(by ext<;>simp[rB,tr,add_mul,add_comm]:tr a•x=rB a x+rB a⁻¹ x)),show 2*j+4=(j+2)+(j+2) by omega]
 exact VA (VO h c X) (VO h (by
  obtain⟨g,S,rfl⟩:=mmR.1 c
  exact mmR.2 ⟨g⁻¹,h.i2 S,rfl⟩:a⁻¹∈R H) X)
lemma xR(r:2<#(R H)):∃a∈R H,(a:F)≠↑a⁻¹:=by
 by_contra! h
 refine Nat.not_le.2 r ((Fc ?_).t (Ow 1 (-1:Fˣ)))
 intro a c
 rcases sq_eq_one_iff.1 (by simpa[sq,←h a c] using a.mul_inv) with e|e
 ·exact fN.2 (Or.inl (Units.ext e))
 exact fN.2 (Or.inr (fG.2 (Units.ext e)))
def det(x y:Pt F):F:=x.1*y.2-x.2*y.1
lemma VF(c:(a:F)≠↑a⁻¹)(X:Q x≠0):det x (rB a x)≠0:=by
 let e:det x (rB a x)=(↑a⁻¹-(a:F))*Q x:=by simp[det,rB,Q];ring
 exact e.s ▸ mul_ne_zero (sub_ne_zero.2 c.s) X
def ZH(x y:Pt F)(z:F×F):=z.1•x+z.2•y
lemma oJ(h:det x y≠0):fI (ZH x y):=by
 intro⟨p,q⟩⟨r,t⟩ e
 let E:p*x.1+q*y.1=r*x.1+t*y.1:=congrArg Pf e
 let H:p*x.2+q*y.2=r*x.2+t*y.2:=congrArg Ps e
 refine Pe (mul_right_cancel₀ h ?_) (mul_right_cancel₀ h ?_)
 ·change p*det x y=r*det x y
  unfold det
  linear_combination y.2*E-y.1*H
 change q*det x y=t*det x y
 unfold det
 linear_combination x.1*H-x.2*E
lemma Bn.Tf(u:Bn A S H f s K)(J:0<s):s<=4*K^2*#(t8 H):=calc _<=_:=u.oW J
 _<=_:=Nm _ (show #(R H)<=#(t8 H)*2 by
  refine lK tr (λ_ c=>FM _ c) ?_
  intro z Z
  obtain⟨a,c,rfl⟩:=Fi.1 Z
  refine(Fc ?_).t (Ow a a⁻¹)
  intro b B
  simpa using(let d:=(Fm.1 B).2.s;by
   have c:((b:F)-a)*((b:F)-↑a⁻¹)=0:=by
    unfold tr at d
    linear_combination a.mul_inv-b.mul_inv-(b:F)*d
   rcases mul_eq_zero.1 c with h|h
   ·exact Or.inl (Units.ext (sub_eq_zero.1 h))
   exact Or.inr (Units.ext (sub_eq_zero.1 h))))
 _=2*K^2*#(t8 H):=by ring
 _<=_:=by gcongr;simp
section
variable{p q r t:F}{B:Finset F}
def d2(B:Finset F):=(B×ˢ B).image (λz=>z.1-z.2)
lemma M3:t∈d2 B↔∃a∈B,∃b∈B,a-b=t:=by
 simp[d2]
 aesop
lemma V6(h:Products.ZE H)(T:t∈d2 (t8 H))(X:x∈V H j):t•x∈V H (4*j+8):=by
 obtain⟨p,S,q,c,rfl⟩:=M3.1 T
 rw[sub_smul,show 4*j+8=(2*j+4)+(2*j+4) by omega]
 rw[sub_eq_add_neg]
 exact VA (Vt h S X) (by
  rw[BV,oV.Shi]
  exact h.wV (BV.1 (Vt h c X)))
def aK(H:Finset (oV F))(t:F):=∀x∈V H 24,t•x∈V H 848
lemma aK.o2(h:Products.ZE H):aK H 1:=by
 intro x X
 rw[one_smul]
 exact Vm h (by decide:24<=848) X
lemma aK.KD(h:Products.ZE H)(T:t∈d2 (t8 H)):aK H t:=λ_ X=>Vm h (by decide:4*24+8<=848) (V6 h T X)
lemma aK.p0(h:Products.ZE H) (P:p∈d2 (t8 H))(c:q∈d2 (t8 H)):∀x∈V H 24,(p*q)•x∈V H 424:=by
 intro x X
 rw[mul_smul]
 exact V6 h P (V6 h c X)
lemma aK.mul(h:Products.ZE H) (P:p∈d2 (t8 H))(c:q∈d2 (t8 H)):aK H (p*q):=λ_ X=>Vm h (by decide:424<=848) (aK.p0 h P c _ X)
def aff t(z:F×F):=z.1+t*z.2
def s6(B:Finset F) N t:=#((B×ˢ B).image (aff t))<=N
lemma Bn.s6(u:Bn A S H f s K)(l:4*K^2<s) (M:aK H p)(d:aK H q)(c:q≠0)(e:q*t=p):s6 (t8 H) (4*K^2*s) t:=by
 let L:=((t8 H)×ˢ (t8 H)).image (aff t)
 have T:#(L.image (q*·))=#L:=cI (λ_ _ _ _ h=>mul_left_cancel₀ c h)
 change #L<=_
 rw[←T]
 apply let g:=image (λx=>q*x) L;λ(e:∀x∈V H 10,∀b∈g,b•x∈V H 1696)=>by
  have J:0<s:=NZ l
  obtain⟨x,X,w⟩:=u.v5 l
  obtain⟨a,o,v⟩:=xR ((by decide:2<4).t (u.yT l))
  have T:#(g×ˢ g)<=#(V H 3392):=by
   refine Fl (ZH x (rB a x)) ?_ (oJ (VF v w)).injOn
   intro z Z
   obtain⟨c,d⟩:=Fp.1 Z
   exact VA (e x (Vm u.group (by decide:8<=10) X) _ c) (e _ (VO u.group o X) _ d)
  rw[FC,←sq] at T
  apply(pI (by decide:2≠0)).1
  refine T.t ((u.v7 J (by decide)).t ?_)
  rw[mul_pow,mul_pow,←pow_mul]
  exact Nl _ ((NL (by
   by_contra! h
   have:=u.oW J
   simp[ez h] at this
   omega) (by decide:3<=2*2)).t (Nt _ (by decide)))
 intro x X z Z
 obtain⟨r,o,rfl⟩:=Fi.1 Z
 let a:=d;let b:=e;obtain⟨z,e,rfl⟩:=Fi.1 o
 obtain⟨c,d⟩:=Fp.1 e
 rw[aff,mul_add,←mul_assoc q,b,add_smul,mul_smul,mul_smul]
 exact VA (a _ (Vt u.group c X)) (M _ (Vt u.group d X))
def ri(B:Finset F):=(d2 B×ˢ (d2 B).erase 0).image (λz=>z.1/z.2)
lemma mW:t∈ri B↔∃p∈d2 B,∃q∈d2 B,q≠0∧q*t=p:=by
 constructor
 ·intro T
  obtain⟨⟨p,q⟩,S,rfl⟩:=Fi.1 T
  grind
 rintro⟨p,S,q,d,c,e⟩
 exact Fi.2 ⟨(p,q),Fp.2 ⟨S,fE.2 ⟨c,d⟩⟩,(div_eq_iff c).2 (by rw[mul_comm,e])⟩
abbrev pvt(L:n<#B^2)(T:s6 B n t):=by
 by_contra l
 let o:SI (aff t) ↑(B×ˢ B):=by
  rintro⟨p,q⟩ X ⟨a,b⟩ Y (e:p+t*q=a+t*b)
  by_cases h:q=b
  ·subst b
   exact Pe (add_right_cancel e) rfl
  let⟨S,u⟩:=Fp.1 X
  let⟨c,d⟩:=Fp.1 Y
  exact False.elim (l (mW.2 ⟨_,M3.2 ⟨a,c,p,S,rfl⟩,_,M3.2 ⟨q,u,b,d,rfl⟩,sub_ne_zero.2 h,by linear_combination e⟩))
 unfold s6 at T
 rw[cI o,FC,←sq] at T
 exact L.ng T
lemma Bn.pvt(u:Bn A S H f s K)(l:4*K^2<s) (c:4*K^2*s<#(t8 H)^2)(P:aK H p)(o:aK H q) (d:q≠0)(e:q*t=p):t∈ri (t8 H):=NY.RD.pvt c (u.s6 l P o d e)
def cq B (t:F):=(sJ (B×ˢ B) (aff t)).filter λz=>z.1≠z.2
lemma Xw(d:2*n<#B^2)(T:s6 B n t):#B^4<=2*n*#(cq B t):=by
 let L:=B×ˢ B
 let Z:=sJ L (aff t)
 let W:=Z.filter λz=>¬z.1≠z.2
 let e:#(cq B t)+#W=#Z:=FA _
 let w:#W<=#L:=by
  refine Fl Pf ?_ ?_
  ·exact λ_ h=>(Fp.1 (Fm.1 (Fm.1 h).1).1).1
  intro x X y Y e
  exact Pe e ((not_not.1 (Fm.1 X).2).s.t (e.t (not_not.1 (Fm.1 Y).2)))
 let c:=(cw L (aff t)).t (Nl _ T)
 rw[←e] at c
 have l:#L=#B^2:=by unfold L;rw[FC,←sq]
 rw[l] at w c
 nlinarith only[c,Nm n w,Nl (#B^2) d.le]
lemma oQ{z}(u:z∈cq B p) (o:z∈cq B q):p=q:=by
 obtain⟨u,l⟩:=Fm.1 u
 have e:z.1.1+p*z.1.2=z.2.1+p*z.2.2:=(Fm.1 u).2
 have e':z.1.1+q*z.1.2=z.2.1+q*z.2.2:=(Fm.1 (Fm.1 o).1).2
 grind
lemma fws{W}(c:2*n<#B^2)(d:∀t∈W,s6 B n t):#W<=2*n:=by
 have C:#(W.sigma (cq B))<=#((B×ˢ B)×ˢ (B×ˢ B)):=by
  refine Fl (λt=>t.2) ?_ ?_
  ·exact λ_ h=>(Fm.1 (Fm.1 (fM.1 h).2).1).1
  rintro⟨p,z⟩ P ⟨q,y⟩ o (h:z=y)
  subst y
  have e:p=q:=oQ (fM.1 P).2 (fM.1 o).2
  rw[e]
 have l:0<#B^4:=by
  rw[show 4=2*2 by decide,pow_mul]
  exact pow_pos (NZ c) _
 apply NO _ l
 calc _=∑ _t∈W,#B^4:=by simp
  _<=_:=Fs (λt T=>Xw c (d t T))
  _=2*n*#(W.sigma (cq B)):=by rw[←fm,←nT]
  _<=_:=Nm _ C
  _=_:=by simp only[FC];ring
def oO K:=2*(4*K^2)^5
lemma Um(l:oO K<s):4*K^2<s:=((NS (by decide:5≠0) _).t (Nt _ (by decide:0<2))).tl l
end
section
variable{L:Subfield F}{B:Finset F}
def i0(L:Subfield F)(x y z:_):=∃a∈L,∃b∈L,z=ZH x y (a,b)
def xL x y z(t:(F×F)×F):=ZH x y t.1+t.2•z
lemma trp(d:∀a∈B,a∈L)(v:det x y≠0)(G:¬i0 L x y z):SI (xL x y z) ↑((B×ˢ B)×ˢ B):=by
 intro⟨⟨a,b⟩,c⟩ t ⟨⟨p,q⟩,r⟩ hu (e:ZH x y (a,b)+c•z=ZH x y (p,q)+r•z)
 by_cases h:c=r
 ·subst r
  exact Pe (oJ v (add_right_cancel e)) rfl
 let⟨t,C⟩:=Fp.1 t
 let⟨u,o⟩:=Fp.1 t
 let⟨hu,M⟩:=Fp.1 hu
 let⟨P,J⟩:=Fp.1 hu
 let w:(c-r)•z=(p-a)•x+(q-b)•y:=by
  change a•x+b•y+c•z=p•x+q•y+r•z at e
  rw[sub_smul,sub_smul,sub_smul]
  exact sub_eq_iff_eq_add.2 (by grind)
 let l:=L.inv_mem (L.sub_mem (d c C) (d r M))
 exact False.elim (G ⟨(c-r)⁻¹*(p-a),L.mul_mem l (L.sub_mem (d p P) (d a u)),(c-r)⁻¹*(q-b),L.mul_mem l (L.sub_mem (d q J) (d b o)),by
   change z=((c-r)⁻¹*(p-a))•x+((c-r)⁻¹*(q-b))•y
   rw[mul_smul,mul_smul,←smul_add,←w,inv_smul_smul₀ (sub_ne_zero.2 h)]⟩)
lemma Bn.span(u:Bn A S H f s K)(l:oO K<s) (c:∀t∈t8 H,t∈L)(X:x∈V H 10)(Y:y∈V H 10) (p:det x y≠0)(Z:z∈V H 2):i0 L x y z:=by
 by_contra q
 let B:=t8 H
 have e:#((B×ˢ B)×ˢ B)<=#(V H 72):=by
  refine Fl _ ?_ (trp c p q)
  intro t T
  obtain⟨T,J⟩:=Fp.1 T
  obtain⟨o,c⟩:=Fp.1 T
  have d:=Vm u.group (by decide:2<=10) Z
  exact VA (VA (Vt u.group o X) (Vt u.group c Y)) (Vt u.group J d)
 rw[FC,FC,←sq,←pow_succ] at e
 exact(by
  have j:=NZ l
  have c:=u.Tf j
  have hp:=Ng (j.te (u.oW j))
  have e:0<K:=Ng (show 0<K*K by rwa[←sq])
  have d:K^3<=(4*K^2)^2:=calc _<=(K^2)^2:=by rw[←pow_mul];exact NL (by positivity) (by decide)
   _<=_:=Np (Nt _ (by decide)) _
  apply lt_of_mul_lt_mul_left' (a:=(4*K^2)^3)
  calc _<=_:=Nm ((4*K^2)^3) (Nl (s^2) d)
   _=(4*K^2)^5*s^2:=by ring
   _<=oO K*s^2:=Nl _ (Nt _ (by decide:0<2))
   _<s*s^2:=nO l (pow_pos j _)
   _=s^3:=by ring
   _<=_:=Np c 3
   _=_:=mul_pow ..:K^3*s^2<#(t8 H)^3).ng (e.t (u.v7 (NZ l) (by decide)))
lemma Bn.fld(u:Bn A S H f s K)(l:oO K<s):∃L:Subfield F,Finite L∧s<=4*K^2*td L∧td L<=2*(4*K^2*s)∧∀t∈t8 H,t∈L:=by
 let o:2*(4*K^2*s)<#(t8 H)^2:=by
  have j:=NZ l
  have c:=u.Tf j
  have d:0<4*K^2:=Ng (j.te c)
  apply lt_of_mul_lt_mul_left' (a:=(4*K^2)^2)
  calc
   _=2*(4*K^2)^3*s:=by ring
   _<=oO K*s:=Nl _
    (Nm _ (NL d (by decide:3<=5)))
   _<s*s:=nO l j
   _=s^2:=by ring
   _<=_:=Np c 2
   _=_:=mul_pow ..
 let M:=Um l;let g:=((Nt _
   (by decide:0<2)).tl o);let⟨L,d,e⟩:∃L:Subfield F,(∀t,t∈L↔t∈ri (t8 H))∧∀t∈t8 H,t∈L:=by
  let W:=ri (t8 H)
  have V:=u.pvt M g (aK.o2 u.group) (aK.o2 u.group)
   one_ne_zero (one_mul _)
  have Z:(0:F)∈W:=by
   obtain⟨p,k,q,l,G,_⟩:=mW.1 V
   obtain⟨a,o,_,_,_⟩:=M3.1 k
   exact mW.2 ⟨0,M3.2 ⟨a,o,a,o,sub_self _⟩,q,l,G,mul_zero _⟩
  have J:∀{t:F},t∈W->-t∈W:=by
   intro t T
   obtain⟨p,k,q,l,G,w⟩:=mW.1 T
   obtain⟨a,o,b,g,rfl⟩:=M3.1 k
   exact mW.2 ⟨_,M3.2 ⟨b,g,a,o,rfl⟩,q,l,G,by
    rw[mul_neg,w,neg_sub]⟩
  have B:∀{t:F},t∈W->t⁻¹∈W:=by
   intro t T
   by_cases w:t=0
   ·simpa only[w,inv_zero] using Z
   obtain⟨p,k,q,l,G,rfl⟩:=mW.1 T
   exact mW.2 ⟨q,l,_,k,mul_ne_zero G w,mul_inv_cancel_right₀ w _⟩
  have C:∀{x y:F},x∈W->y∈W->x*y∈W:=by
   intro x y X Y
   obtain⟨p,k,q,l,c,e⟩:=mW.1 X
   obtain⟨r,O,t,T,d,D⟩:=mW.1 Y
   exact u.pvt M g (aK.mul u.group k O) (aK.mul u.group l T) (mul_ne_zero c d)
    (by rw[mul_mul_mul_comm,e,D])
  have o:∀{x y:F},x∈W->y∈W->x+y∈W:=by
   intro x y X Y
   obtain⟨p,k,q,l,c,e⟩:=mW.1 X
   obtain⟨r,O,t,T,d,D⟩:=mW.1 Y
   exact u.pvt M g (by
    intro x X
    rw[add_smul]
    exact VA (aK.p0 u.group k T _ X) (aK.p0 u.group O l _ X):aK H (p*t+r*q)) (aK.mul u.group l T)
    (mul_ne_zero c d) (by rw[←e,←D];ring)
  let L:Subfield F:={
   carrier:=↑W, add_mem':=o
   zero_mem':=Z
   neg_mem':=J
   mul_mem':=C
   one_mem':=V
   inv_mem':=λ_ h=>B h}
  exact⟨L,λ_=>Iff.rfl,λ_ T=>u.pvt M g (λ_ X=>Vm u.group (by decide:2*24+4<=848) (Vt u.group T X))
   (aK.o2 u.group) one_ne_zero (one_mul _)⟩
 let E:td L=#(ri _):=by
  change td ↥(L:Set F)=_
  rw[(Set.ext d),Nat.card_coe_set_eq,Sc]
 let p:t8 H⊆ri (t8 H):=λt T=>(d _).1 (e _ T)
 let c:=(u.Tf (NZ l)).t
  (Nm _ (E.s ▸ Fc p))
 exact⟨L,Nat.finite_of_card_ne_zero (Ns
  ((NZ l).te c)).ne',c,E.le.trans (by
   apply fws o
   intro t T
   obtain⟨p,k,q,o,d,e⟩:=mW.1 T
   exact u.s6 (Um l) (aK.KD u.group k) (aK.KD u.group o) d e),e⟩
abbrev HJ F[Field F]:=(_:oV F)×Pt F
def kK f(t:HJ F):=((t.1*f⁻¹).a,t.2)
lemma smk{t T}(e:kK f t=kK f T):t.1.a=T.1.a∧t.2=T.2:=by
 let⟨c,X⟩:=Prod.mk.inj e
 rw[oV.OI,oV.OI] at c
 exact⟨mul_right_cancel c,X⟩
def ptc(A:Finset (Pt F)) L x y z:=A.filter λw=>i0 L x y (w-z)
lemma Bn.ptc(u:Bn A S H f s K)(v:4*K^2<s) (G:∀z∈V H 2,i0 L x y z):∃z∈A,s^2<=4*K^3*#(ptc A L x y z):=by
 let⟨U,J,j,r⟩:∃U⊆S.sigma (hT A),s^2<=4*K^3*#U/\∀t∈U,∀t'∈U,kK f t=kK f t':=by
  let Z:=S.sigma (hT A)
  let W:=Z.image (kK f)
  let w (a:Fˣ×Pt F):=#(Z.filter λt=>kK f t=a)
  have k:0<s:=NZ v
  have B:W.Nonempty:=(fC.1 (Ns ((pow_pos k 5).te u.Vh))).image _
  have c:s^5<=K^2*(∑a∈W,w a):=by
   rw[show(∑a∈W,w a)=#Z from(FQ (kK f) Z).s]
   exact u.Vh
  obtain⟨a,d,e⟩:=Sg B c
  have j:#W<=#(R H×ˢ A):=by
   refine Fc (ft.2 ?_)
   intro t T
   obtain⟨b,X⟩:=fM.1 T
   exact Fp.2 ⟨FM _ (u.CST _ b),(Fm.1 X).1⟩
  rw[FC] at j
  refine⟨Z.filter λt=>kK f t=a,Ff ..,?_,λ_ T _ J=>(Fm.1 T).2.t (Fm.1 J).2.s⟩
  apply NO _ (pow_pos k 3)
  calc _=s^5:=by ring
   _<=_:=e
   _<=K^2*(4*K*s*s^2)*w a:=Nl _ (Nm _ (j.t (NM (by
     let⟨x,X,d⟩:=u.v5 v
     apply(pI (by decide:3≠0)).1
     calc _=#(R H)*#(R H)^2:=by ring
      _<=_:=Nm _ (orb u.group X d (le_trans (by decide:2<=4) (u.yT v).le))
      _=4*(#(R H)*#(V H 20)):=by ring
      _<=4*(K*s^3):=Nm _ (u.vol (by decide))
      _=(4*K)*s^3:=by ring
      _<=_:=by rw[mul_pow];exact Nl _ (NS (by decide) _)) u.bound)))
   _=4*K^3*w a*s^3:=by ring
 obtain⟨t,T⟩:=fC.1 (Ns ((pow_pos (NZ v) 2).te j))
 refine⟨t.1.a0 t.2,(Fm.1 (fM.1 (J T)).2).2,j.t (Nm _ ?_)⟩
 refine Fl (λa=>a.1.a0 a.2) ?_ ?_
 ·intro a l
  let⟨b,X⟩:=fM.1 (J l)
  let⟨c,o⟩:=smk (r _ l _ T)
  refine Fm.2 ⟨(Fm.1 X).2,G _ ?_⟩
  change a.1.a0 a.2-t.1.a0 t.2∈V H 2
  simp only[oV.a0]
  rw[o,c,add_sub_add_left_eq_sub,BV,oV.vh c]
  exact u.qB b (fM.1 (J T)).1
 rintro⟨g,p⟩ l ⟨h,q⟩ w (e:g.a0 p=h.a0 q)
 obtain⟨(d:g.a=h.a),(rfl:p=q)⟩:=smk (r _ l _ w)
 rw[oV.yO d e]
def jF A s C:=∃L:Subfield F,Finite L∧s<=C*td L∧td L<=C*s∧∃z∈A,∃x y:Pt F,det x y≠0∧Q x≠0∧(∃t∈L,t^2-4≠0∧∀p q:F,Q (ZH x y (p,q))=Q x*(p^2+t*p*q+q^2))∧s^2<=C*#(ptc A L x y z)
lemma jF.mono{a}(h:jF A s n)(l:A⊆a) (e:n<=m):jF a s m:=by
 let⟨L,o,c,d,z,Z,x,y,X,Y,q,C⟩:=h
 exact⟨L,o,c.t (Nl _ e),d.t (Nl _ e),z,l Z,x,y,X,Y,q,C.t (NM e (Fc (ff _ l)))⟩
lemma Bn.fnd(u:Bn A S H f s K)(l:oO K<s):jF A s (8*K^3):=by
 have J:0<K:=by
  by_contra! h
  have:=u.oW (NZ l)
  simp[ez h] at this
  omega
 let e:=Um l
 let⟨L,w,c,d,p⟩:=u.fld l
 let⟨x,X,v⟩:=u.v5 e
 let⟨a,o,r⟩:=xR ((by decide:2<4).t (u.yT e))
 let q:=VF r v
 let⟨z,Z,C⟩:=u.ptc e (λ_ Z=>u.span l p (Vm u.group (by decide:8<=10) X) (VO u.group o X) q Z)
 refine⟨L,w,c.t (Nl _ (by gcongr<;>decide)),d.t ?_,z,Z,x,rB a x,q,v,⟨tr a,p _ (FM _ o),(by
   have e:tr a^2-4=((a:F)-↑a⁻¹)^2:=by
    unfold tr
    linear_combination 4*a.mul_inv
   exact e.s ▸ pow_ne_zero _ (sub_ne_zero.2 r)),(λp q=>by
   change(p*x.1+q*((a:F)*x.1))*(p*x.2+q*((↑a⁻¹:F)*x.2))=_
   unfold Q tr
   linear_combination x.1*x.2*q^2*a.mul_inv)⟩,C.t (Nl _ (Nl _ (by decide)))⟩
 rw[show 2*(4*K^2*s)=8*K^2*s by ring]
 gcongr;simp
end
section
def cT K:=rG (8*K^2) (4*(16*K^3)^8)
def aw K:=32*K^3+2*(16*K^3)^3+cT K+oO (cT K)+8*(cT K)^3
lemma vX(h:0∉D)(G:0<K)(r:#A<=s^2) (q:#D<=K*s)(u:s^4<=K*#(e4 A D))(l:aw K<s):jF A s (aw K):=by
 have t:0<s:=NZ l
 obtain⟨B,p,w,e⟩:=Prn h r q u
 have c:=(Fc p).t r
 obtain⟨T,M⟩:=yM h t c q e (by unfold aw at l;omega)
 obtain⟨S,J,v⟩:=Yw M t (by positivity) c (by unfold aw at l;omega)
 have d:cT K<=s:=by unfold aw at l;omega
 obtain⟨U,H,f,j⟩:=G7 t (by positivity) c w d J v
 have o:oO (cT K)<s:=by unfold aw at l;omega
 exact(j.fnd o).mono p (ND _ _)
def P2(f:Nat->Nat):=∃d:Nat,∀k:Nat,2<=k->f k<=k^d
namespace P2
variable{f g:Nat->Nat}
lemma id:P2 (λk=>k):=⟨1,by simp⟩
lemma c2 c:P2 (λ_=>c):=⟨c,λ_ d=>(Nf (n:=c)).le.trans (Np d _)⟩
lemma mul(F:P2 f)(G:P2 g):P2 (λk=>f k*g k):=by
 let⟨d,F⟩:=F
 let⟨e,G⟩:=G
 exact⟨d+e,λk h=>(NM (F k h) (G k h)).t (pow_add ..).s.le⟩
lemma add(F:P2 f)(G:P2 g):P2 (λk=>f k+g k):=by
 let⟨d,F⟩:=F
 let⟨e,G⟩:=G
 refine⟨d+e+1,?_⟩
 intro k c
 let p:0<k:=by omega
 calc _<=k^(d+e)+k^(d+e):=Na ((F _ c).t (NL p (by omega))) ((G _ c).t (NL p (by omega)))
  _=k^(d+e)*2:=(mul_two _).s
  _<=k^(d+e)*k:=Nm _ c
  _=_:=(pow_succ ..).s
lemma pow n(u:P2 f):P2 (λk=>(f k)^n):=by
 let⟨d,u⟩:=u
 exact⟨d*n,λk h=>(Np (u k h) _).t (pow_mul ..).s.le⟩
end P2
lemma yc:P2 cT:=by
 let c:=(P2.c2 8).mul (P2.pow 2 P2.id)
 let M:=(P2.c2 4).mul (P2.pow 8 ((P2.c2 16).mul (P2.pow 3 P2.id)))
 let t:=(P2.c2 72).mul (P2.pow 8 M)
 let B:=(P2.c2 6).mul (P2.pow 2 t)
 let d:=((P2.c2 2).mul (P2.pow 4 M)).mul (P2.pow 2 B)
 exact((c.add (((P2.c2 4).mul t).mul c)).add M).add (B.mul (P2.pow wB ((P2.c2 2).mul (P2.pow 2 ((P2.pow 10 (P2.c2 4)).mul (P2.pow 8 d))))))
lemma Pw:P2 aw:=have c:=(P2.c2 32).mul (P2.pow 3 P2.id);have d:=(P2.c2 2).mul (P2.pow 3 ((P2.c2 16).mul (P2.pow 3 P2.id)));have e:=(P2.c2 2).mul (P2.pow 5 ((P2.c2 4).mul (P2.pow 2 yc)));have l:=(P2.c2 8).mul (P2.pow 3 yc);((((c.add d).add yc).add e).add l)
end
end
end
end
end
section
universe u
end
end NY.RD
end
section
open Finset
open scoped Classical
namespace NY.Sign
open NY.Sw NY.Sw.oo
variable{X Y U P:Finset Complex}{n C B T K M N L r k m:Nat} {D:Finset Real}{E:Finset P1}
open Filter
variable{s d b l a:Nat}
section
open NY.RD (P2)
lemma Py{f:Nat->Nat}(h:P2 f):∀ᶠ s in FT,f s<=2^s:=by
 let⟨d,h⟩:=h
 filter_upwards[py d,Fg 2] with s H S
 exact(h s S).t H
def bd H K:=2*gN K 4+2*(2*gN K 4)^3+32*K*H^3+(2*K^4*(16*gN K 4)^3)^2
lemma BD.Jd{p:Nat}{u:Pl}(h:BD s p)(w:Wn n s) (U:u.q=p^a)(A:a<=d)(H:2*(1+d*16*13)<s):Jd u n:=by
 have hp:=w.rg
 have e:30<=p:=le_trans (by omega:30<=s) ((Nf (n:=s)).le.trans h.ply)
 rw[Sign.Jd,U,←pow_mul,←pow_mul]
 calc _<=p*p^(d*16*13):=NM e (NL (by omega) (by omega))
  _=p^(1+d*16*13):=by rw[pow_add,pow_one]
  _<=n:=h.P9 w H
structure gK(n s K B H d:Nat):Prop where
 w1:Wn n s
 cQ:bd H K<=2^s
 sep:256*B*(d+1)^2<s
 Gf:2*(1+d*16*13)<s
 rg:s^9<=K
 bC:B<=K
lemma OY H B d b (c:9<=b):∀ᶠ n in FT,gK n (step n) (step n^b) B H d:=by
 filter_upwards[Hw,pT.e (by
  apply Py
  have K:=RD.P2.pow b RD.P2.id
  have G:=RD.P2.pow (5*55^4) K
  have h:=(RD.P2.c2 2).mul G
  have c:=(RD.P2.c2 2).mul (RD.P2.pow 3 h)
  have e:=((RD.P2.c2 32).mul K).mul (RD.P2.c2 (H^3))
  have f:=RD.P2.pow 2 (((RD.P2.c2 2).mul (RD.P2.pow 4 K)).mul (RD.P2.pow 3 ((RD.P2.c2 16).mul G)))
  exact((h.add c).add e).add f),pT.e (FE (256*B*(d+1)^2)),pT.e (FE (2*(1+d*16*13))),pT.e (Fg B)] with n h C s F f
 exact⟨h,C,s,F,NL h.pos c,f.t (NS (by omega) _)⟩
lemma gK.bound{H}(h:gK n s K B H d):2*gN K 4<=2^s∧2*(2*gN K 4)^3<=n:=by
 let e:=h.cQ
 unfold bd at e
 exact⟨by omega,le_trans (by omega) h.w1.erl⟩
lemma gK.P4{p:Nat}{u:Pl}{H:Nat}(h:gK n s K B H d) (P:BD s p)(U:u.q=p^a)(A:0<a)(c:a<=d):32*K*H^3<=u.q∧Eh u K∧Jd u n:=by
 have f:2^s<=u.q:=U.s ▸ P.ply.t (NS A.ne' _)
 have e:=h.cQ.t f
 unfold bd at e
 exact⟨by omega,by unfold Eh;omega,P.Jd h.w1 U c h.Gf⟩
end
section
variable{H:Nat}
def HG P n C H K d b:=∃u:Pl,(u.X⊆P∧n<=H*#u.X∧u.g0 n K∧27*cT C H*#(n1 P u)<=n^3)∧∃a:Nat,0<a∧a<=d∧u.q=b^a
lemma yV(V:0<C) H d b (j:9<=b):∀ᶠ n:Nat in FT,∀(P:Finset Complex)(D:Finset Real),SP P D n C->DG.Gn P->∃r:Nat,BD (step n) r∧¬HG P n C H (step n^b) d r:=by
 let⟨B,g⟩:=u1 V H
 filter_upwards[g,OY H B d b j] with n f c
 intro P D k G
 by_contra! h
 let w:=pack c.w1 c.sep c.bound.1 (λ_ u=>u.X⊆P∧n<=H*#u.X∧u.g0 n _∧27*cT C H*#(n1 P u)<=n^3) h
 let⟨I,p,Q,s,U⟩:=w
 let W (i)(Q:i∈I):BG P (p i) n C H _∧Eh (p i) _∧Jd (p i) n:=by
  let⟨r,v,⟨x,o,q,F⟩,a,A,e,f⟩:=U i Q
  let U:=c.P4 v f A e
  exact⟨⟨⟨x,o,q,U.1⟩,F⟩,U.2⟩
 exact Q.ng (f P D k G _ c.bC (c.w1.uw.t c.rg) c.bound.2 Nat p I s (λi Q=>(W i Q).1) (λi Q=>(W i Q).2.1) (λi Q=>(W i Q).2.2))
end
end NY.Sign
end
section
open Finset
open scoped Classical
namespace NY.Ph
open NY.RD (Pt Q ZH det oJ)
open NY.Sign (F7 delta AE Ck)
variable{F:Type}[Field F]
section
structure rA(F:Type)[Field F] where
 L:Subfield F
 o:Pt F
 u:Pt F
 v:Pt F
 c:F
 M1:c∈L
 dH:c^2-4≠0
 I9:det u v≠0
 unit:Q u≠0
 val:∀a b:F,Q (ZH u v (a,b))=Q u*(a^2+c*a*b+b^2)
variable{B:rA F}{x y z w:Pt F}{p q r t:F}
namespace rA
def c6(B:rA F)(z:Pt F):Pt F:=(det (z-B.o) B.v/det B.u B.v,det B.u (z-B.o)/det B.u B.v)
def l0(B:rA F)(p:Pt F):Pt F:=B.o+ZH B.u B.v p
lemma lft(B:rA F):fI B.l0:=λ_ _ h=>oJ B.I9 (add_left_cancel h)
lemma Lz(B:rA F)(z:Pt F):B.l0 (B.c6 z)=z:=by
 let e:=B.I9
 let H (a b c d t:F)(T:t≠0):a/t*c+b/t*d=(a*c+b*d)/t:=by
  field_simp
 let h (w:Pt F):ZH B.u B.v (det w B.v/det B.u B.v,det B.u w/det B.u B.v)=w:=by
  apply Pe
  ·change det w B.v/det B.u B.v*B.u.1+det B.u w/det B.u B.v*B.v.1=w.1
   rw[H _ _ _ _ _ e,div_eq_iff e]
   unfold det;ring
  change det w B.v/det B.u B.v*B.u.2+det B.u w/det B.u B.v*B.v.2=w.2
  rw[H _ _ _ _ _ e,div_eq_iff e]
  unfold det;ring
 rw[l0,c6,h,add_sub_cancel]
lemma Er(B:rA F) z:B.c6 (B.l0 z)=z:=B.lft (B.Lz _)
def on(B:rA F)(x:Pt F):=(B.c6 x).1∈B.L∧(B.c6 x).2∈B.L
lemma onf:B.on x↔RD.i0 B.L B.u B.v (x-B.o):=by
 constructor
 ·intro h
  exact⟨_,h.1,_,h.2,sub_eq_iff_eq_add'.2 (B.Lz x).s⟩
 rintro⟨a,A,b,H,h⟩
 let e:x=B.l0 (a,b):=sub_eq_iff_eq_add'.1 h
 simpa[on,e,Er] using And.intro A H
def p3(B:rA F)(p:Pt B.L):=B.l0 (↑p.1,↑p.2)
lemma Dj(B:rA F):fI B.p3:=by
 intro p q e
 let h:=B.lft e
 exact Pe (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
def l4(B:rA F)(x:Pt F):Pt B.L:=if h:B.on x then(⟨(B.c6 x).1,h.1⟩,⟨(B.c6 x).2,h.2⟩) else 0
lemma pb(h:B.on x):B.p3 (B.l4 x)=x:=by
 rw[l4,dif_pos h]
 exact B.Lz _
lemma Bj(h:B.on x)(Y:B.on y)(e:B.l4 x=B.l4 y):x=y:=(pb h).s.t ((congrArg B.p3 e).t (pb Y))
lemma Lft(B:rA F) x y:B.l0 x-B.l0 y=ZH B.u B.v (x-y):=by ext<;>simp[l0,ZH]<;>ring
lemma N2(B:rA F)(x y:Pt F):Q (B.l0 x-B.l0 y)=Q B.u*delta B.c x y:=by
 rw[Lft]
 exact B.val ..
abbrev n9(B:rA F)(x y:Pt F):=by simpa only[Lz] using B.N2 (B.c6 x) (B.c6 y)
def coeff(B:rA F):B.L:=⟨B.c,B.M1⟩
lemma Zf(B:rA F):B.coeff^2-4≠0:=by
 intro e
 let h:=congrArg B.L.subtype e
 rw[map_sub,map_pow,map_ofNat,map_zero] at h
 exact B.dH h
lemma Nrm(B:rA F) x y:Q (B.p3 x-B.p3 y)=Q B.u*↑(delta B.coeff x y):=by
 rw[p3,p3,N2]
 simp[delta,F7,coeff]
def s3(B:rA F):=td B.L
lemma pos[Finite F](B:rA F):0<B.s3:=Nat.card_pos
lemma Xq[Fintype F](B:rA F):B.s3=Ft B.L:=Ny
end rA
end
section
variable{B:rA F}{x y z w:Pt F}{p q r t:F}
lemma Yx(T:t≠0)(X:Q (x-w)=t)(Y:Q (y-w)=t)(h:x≠y):x.1-w.1≠y.1-w.1:=by
 intro e
 have H:=X.t Y.s
 simp only[Q,PF,PS,←e] at H
 exact h (Pe (sub_left_inj.1 e) (sub_left_inj.1 (mul_left_cancel₀ (left_ne_zero_of_mul (X.s ▸ T:Q (x-w)≠0)) H)))
namespace rA
lemma arl(B:rA F) x y z:AE (B.l0 x) (B.l0 y) (B.l0 z)=det B.u B.v*AE x y z:=by
 simp[AE,l0,det,ZH]
 ring
lemma plr(B:rA F)(X:Q (B.l0 x-w)=t)(Y:Q (B.l0 y-w)=t):(y.1-x.1)*(2*(B.c6 w).1+B.c*(B.c6 w).2)+(y.2-x.2)*(B.c*(B.c6 w).1+2*(B.c6 w).2)=F7 B.c y-F7 B.c x:=by
 let e:=X.t Y.s
 rw[B.n9,B.n9,Er,Er] at e
 let h:=mul_left_cancel₀ B.unit e
 simp[delta,F7,PF] at h⊢
 linear_combination h
lemma center(B:rA F)(T:t≠0) (X:Q (B.l0 x-w)=t)(e:Q (B.l0 y-w)=t)(f:Q (B.l0 z-w)=t) (a:x.1∈B.L∧x.2∈B.L)(b:y.1∈B.L∧y.2∈B.L)(C:z.1∈B.L∧z.2∈B.L)
  (Y:B.l0 x≠B.l0 y)(Z:B.l0 x≠B.l0 z)
  (H:B.l0 y≠B.l0 z):B.on w:=by
 let n:=B.l0 x;let p:=B.l0 y;let q:=B.l0 z;let i:=H;have d:AE n p q≠0:=by
  have m (a b c d e f:F)(A:a*d=t)(l:b*e=t)(C:c*f=t):a*b*c*((b-a)*(f-d)-(e-d)*(c-a))=t*(b-a)*(c-a)*(c-b):=by
   linear_combination b*c*(c-b)*A-a*c*(c-a)*l+a*b*(b-a)*C
  have H:=m (n.1-w.1) (p.1-w.1) (q.1-w.1) (n.2-w.2) (p.2-w.2) (q.2-w.2) X e f
  have k:=mul_ne_zero (mul_ne_zero (mul_ne_zero T
   (sub_ne_zero.2 (Yx T e X (Ne.symm Y))))
   (sub_ne_zero.2 (Yx T f X (Ne.symm Z))))
   (sub_ne_zero.2 (Yx T f e (Ne.symm i)))
  rw[←H] at k
  simpa only[AE,sub_sub_sub_cancel_right] using right_ne_zero_of_mul k
 rw[arl] at d
 have v (u:Pt F)(J:u.1∈B.L∧u.2∈B.L):F7 B.c u∈B.L:=B.L.add_mem (B.L.add_mem (B.L.pow_mem J.1 2)
   (B.L.mul_mem (B.L.mul_mem B.M1 J.1) J.2)) (B.L.pow_mem J.2 2)
 let L:=B.L;let g:=right_ne_zero_of_mul d;let i:=a;let j:=b;let A:=(B.plr X e).s ▸ B.L.sub_mem (v y b) (v x a);let k:=(B.plr X f).s ▸ B.L.sub_mem (v z C) (v x a);have h:(2*(B.c6 w).1+B.c*(B.c6 w).2)∈L∧(B.c*(B.c6 w).1+2*(B.c6 w).2)∈L:=by
  have a:=L.sub_mem j.1 i.1
  have b:=L.sub_mem j.2 i.2
  have c:=L.sub_mem C.1 i.1
  have d:=L.sub_mem C.2 i.2
  have e:AE x y z∈L:=L.sub_mem (L.mul_mem a d) (L.mul_mem b c)
  constructor
  ·have V:=L.div_mem (L.sub_mem (L.mul_mem A d) (L.mul_mem k b)) e
   convert V using 1
   rw[eq_div_iff g]
   unfold AE;ring
  have f:=L.div_mem (L.sub_mem (L.mul_mem k a) (L.mul_mem A c)) e
  convert f using 1
  rw[eq_div_iff g]
  unfold AE;ring
 have P:(2:F)∈B.L:=by simp_all
 have U:(4:F)∈B.L:=by convert B.L.add_mem P P using 1;norm_num
 have e:=B.L.sub_mem (B.L.pow_mem B.M1 2) U
 constructor
 ·have h:=B.L.div_mem (B.L.sub_mem (B.L.mul_mem B.M1 h.2) (B.L.mul_mem P h.1)) e
  convert h using 1
  rw[eq_div_iff B.dH];ring
 have h:=B.L.div_mem (B.L.sub_mem (B.L.mul_mem B.M1 h.1) (B.L.mul_mem P h.2)) e
 convert h using 1
 rw[eq_div_iff B.dH];ring
end rA
section
def lin(p q:F)(x:Pt F):F:=p*x.1+q*x.2
def diag(a b:Pt F)(x:Pt F):Pt F:=(a.1*x.1+b.1,a.2*x.2+b.2)
lemma Dgn{a b:Pt F}(h:Q a≠0):fI (diag a b):=by
 intro x y e
 let⟨u,v⟩:=Prod.mk.inj e
 exact Pe (mul_left_cancel₀ (left_ne_zero_of_mul h) (add_right_cancel u)) (mul_left_cancel₀ (right_ne_zero_of_mul h) (add_right_cancel v))
lemma qy(x y:Pt F):Q (x-y)=Q (y-x):=by rw[←(λx=>(by simp[Q]:Q (-x)=Q x)),neg_sub]
namespace rA
variable[Fintype F]{A:Finset (Pt B.L)}
lemma ka(k:∀x∈A,Q (B.p3 x-w)=t):#A<=B.s3*2:=by
 rw[Xq,←cU]
 refine RD.lK Pf (λ_ _=>FV _) ?_
 intro b _
 by_contra! h
 let⟨x,y,z,X,m,n,Y,Z,i⟩:=fw.1 h
 let⟨X,d⟩:=Fm.1 X
 let e (a:Pt B.L)(f:a∈{u∈A|u.1=b})(g:x≠a):(a.2:F)=2*(B.c6 w).2-(x.2:F)-B.c*((b:F)-(B.c6 w).1):=by
  let⟨f,j⟩:=Fm.1 f
  let l:=(k a f).t (k x X).s
  rw[n9,n9,p3,p3,Er,Er] at l
  let U:=mul_left_cancel₀ B.unit l
  simp only[delta,F7,PF,PS,d,j] at U
  grind
 exact i (Pe ((Fm.1 m).2.t (Fm.1 n).2.s) (Subtype.ext ((e _ m Y).t (e _ n Z).s)))
lemma Ak(n:p≠0∨q≠0)(H:∀x∈A,lin p q (B.p3 x)=r):#A<=B.s3:=by
 let u:lin p q B.u≠0∨lin p q B.v≠0:=by
  by_contra! h
  let⟨u,v⟩:=h
  unfold lin at u v
  let d:=B.I9
  unfold det at d
  rcases n with P|a
  ·apply mul_ne_zero d P
   linear_combination B.v.2*u-B.u.2*v
  apply mul_ne_zero d a
  linear_combination B.u.1*v-B.v.1*u
 let h (x:Pt B.L)(X:x∈A):lin p q B.u*(x.1:F)+lin p q B.v*(x.2:F)=r-lin p q B.o:=by
  rw[←H x X]
  simp[p3,l0,lin,ZH]
  ring
 rw[Xq,←cU]
 rcases u with u|v
 ·refine Fl Ps (λ_ _=>FV _) ?_
  intro x X y Y e
  let s:=(h x X).t (h y Y).s
  rw[e] at s
  exact Pe (Subtype.ext (mul_left_cancel₀ u (add_right_cancel s))) e
 refine Fl Pf (λ_ _=>FV _) ?_
 intro x X y Y e
 let s:=(h x X).t (h y Y).s
 rw[e] at s
 exact Pe e (Subtype.ext (mul_left_cancel₀ v (add_left_cancel s)))
lemma diag_card{a b}(c:a.1≠0∨a.2≠0)(T:t≠0) (e:∀x∈A,Q (diag a b (B.p3 x)-w)=t):#A<=B.s3*2:=by
 by_cases n:Q a≠0
 ·apply ka (w:=((w.1-b.1)/a.1,(w.2-b.2)/a.2)) (t:=t/Q a)
  intro x X
  rw[eq_div_iff n,mul_comm,←(let f:=B.p3 x;show Q (diag a b f-w)=Q a*Q (f-((w.1-b.1)/a.1,(w.2-b.2)/a.2)) by
   let A:=left_ne_zero_of_mul n
   let H:=right_ne_zero_of_mul n
   simp[diag,Q,PF,PS]
   field_simp
   ring),e x X]
 rcases A.eN with h|⟨y,Y⟩
 ·simp[h]
 let d:=(e _ Y).s ▸ T
 apply le_trans (b:=B.s3) _ (by omega)
 rcases mul_eq_zero.1 (not_ne_iff.1 n:Q a=0) with h|h
 ·have C:b.1-w.1≠0:=by
   simpa only[diag,PF,h,zero_mul,zero_add] using (left_ne_zero_of_mul d:(diag a b _-w).1≠0)
  apply Ak (p:=0) (q:=1) (r:=(B.p3 y).2) (Or.inr one_ne_zero)
  intro x X
  have g:=(e _ X).t (e _ Y).s
  simp only[Q,diag,PF,PS,h,zero_mul,zero_add] at g
  simpa[lin] using mul_left_cancel₀ (c.rl (not_not.2 h)) (add_right_cancel (sub_left_inj.1 (mul_left_cancel₀ C g)))
 have C:b.2-w.2≠0:=by
  simpa only[diag,PS,h,zero_mul,zero_add] using (right_ne_zero_of_mul d:(diag a b (B.p3 y)-w).2≠0)
 apply Ak (p:=1) (q:=0) (r:=(B.p3 y).1) (Or.inl one_ne_zero)
 intro x X
 have g:=(e _ X).t (e _ Y).s
 simp only[Q,diag,PF,PS,h,zero_mul,zero_add] at g
 simpa[lin] using mul_left_cancel₀ (c.rr (not_not.2 h)) (add_right_cancel (sub_left_inj.1 (mul_right_cancel₀ C g)))
end rA
end
section
variable[Fintype F]{v:Complex->Pt F}{X Y:Finset Complex}{H M K n:Nat}
section
section
variable{α β:Type*}[DecidableEq α][DecidableEq β]{f:Complex->α}{g:Complex->β}
lemma Ep(h:Ck X f M H)(F:∀x∈X,∀y∈X,g x=g y->f x=f y):Ck X g M H:=by
 intro z
 rcases(X.filter (λx=>g x=z)).eN with a|⟨y,b⟩
 ·simp[a]
 let⟨b,e⟩:=Fm.1 b
 exact(Nm M (Fc (show({x∈X|g x=z})⊆X.filter _ from λ_ a=>Fm.2 ⟨(Ff ..) a,(λx c=>F x (Fm.1 c).1 y b ((Fm.1 c).2.t e.s)) _ a⟩))).t (h (f y))
end
structure pD(B:rA F)(X:Finset Complex)(v:Complex->Pt F)(H:Nat):Prop where
 M1:∀x∈X,B.on (v x)
 bound:Ck X v (B.s3^2) H
namespace pD
variable(h:pD B X v H)
include h
omit [Fintype F] in
lemma Qs:Ck X (B.l4∘v) (B.s3^2) H:=Ep h.bound λ_ a _ b=>rA.Bj (h.M1 _ a) (h.M1 _ b)
lemma C4 P[DecidablePred P] (j:#(nV.filter (λx:Pt B.L=>P (B.p3 x)))<=K):B.s3^2*#(X.filter (λx=>P (v x)))<=K*H:=by
 apply le_trans _ (Nl _ j)
 apply le_trans _ (h.Qs.t5 _)
 apply Nm
 apply Fc
 intro x a
 let⟨a,p⟩:=Fm.1 a
 refine Fm.2 ⟨a,Fm.2 ⟨FV _,?_⟩⟩
 simpa[Fa,rA.pb (h.M1 _ a)] using p
lemma LH P[DecidablePred P] (j:#(nV.filter (λx:Pt B.L=>P (B.p3 x)))<=B.s3*K):B.s3*#(X.filter (λx=>P (v x)))<=K*H:=by
 let e:=h.C4 P j
 rw[sq,mul_assoc,mul_assoc] at e
 exact No e B.pos
abbrev l1(a:p≠0∨q≠0):=show Ck X _ B.s3 H by
 intro r
 simpa only[one_mul] using h.LH (K:=1) (λx=>lin p q x=r) (by rw[mul_one];exact rA.Ak a (λ_ b=>(Fm.1 b).2))
abbrev f0:=by simpa[lin] using h.l1 (p:=1) (q:=0) (Or.inl one_ne_zero)
abbrev s4:=by simpa[lin] using h.l1 (p:=0) (q:=1) (Or.inr one_ne_zero)
lemma CON w:Ck X (λx=>Q (v x-w)) B.s3 (2*H):=λt=>h.LH (λx=>Q (x-w)=t) (rA.ka (λ_ a=>(Fm.1 a).2))
abbrev Ot(j:¬B.on w)(T:t≠0):=h.C4 (λx=>Q (x-w)=t) (by
  by_contra! h
  obtain⟨x,y,z,X,a,b,Y,Z,H⟩:=fw.1 h
  apply j
  exact B.center (x:=((x.1:F),(x.2:F))) (y:=((y.1:F),(y.2:F))) (z:=((z.1:F),(z.2:F))) T (Fm.1 X).2 (Fm.1 a).2 (Fm.1 b).2 ⟨x.1.2,x.2.2⟩ ⟨y.1.2,y.2.2⟩ ⟨z.1.2,z.2.2⟩ (B.Dj.ne Y) (B.Dj.ne Z) (B.Dj.ne H))
end pD
end
end
end
section
open WithZero
variable{E:Type}[Field E]
section
structure SG (E F : Type) [Field E] [Field F] where
  v : Valuation E ℤᵐ⁰
  r : E → F
  sub : ∀ {x y : E}, v x ≤ 1 → v y ≤ 1 → r (x-y) = r x-r y
  mul : ∀ {x y : E}, v x ≤ 1 → v y ≤ 1 → r (x*y) = r x*r y
  nz : ∀ x : E, r x ≠ 0 ↔ v x = 1
structure Ax(E:Type)[Field E] where
 o:E
 a:E
 ne:a≠0
namespace SG
variable{S:SG E F}{A B C:Ax E}{a b d x y:E}
lemma zero(S:SG E F):S.r 0=0:=by
 by_contra h
 simpa using(S.nz _).1 h
lemma o9(h:S.v x<1):S.r x=0:=by
 by_contra e
 exact h.ne ((S.nz _).1 e)
lemma sml(X:S.v x<=1):S.r x=0↔S.v x<1:=by refine⟨λh=>X.lt_of_ne (λe=>(S.nz _).2 e h),o9⟩
lemma o2(S:SG E F):S.r 1=1:=by
 have e:=S.mul (map_one S.v).le (map_one S.v).le
 rw[one_mul] at e
 exact mul_left_cancel₀ ((S.nz 1).2 (map_one S.v)) (by rw[mul_one,←e])
lemma add(h:S.v x<=1)(Y:S.v y<=1):S.r (x+y)=S.r x+S.r y:=by rw[←sub_neg_eq_add,S.sub h (by rwa[S.v.map_neg]),(by
 have h:=S.sub (show S.v 0<=1 by simp) Y
 simpa[S.zero] using h:S.r (-y)=-S.r y),sub_neg_eq_add]
lemma Dv(H:b≠0)(h:S.v x<=S.v b):S.v (x/b)<=1:=by rwa[S.v.map_div,div_le_one₀ (S.v.pos_iff.2 H)]
abbrev DV(H:b≠0)(h:S.v x<S.v b):=by
 apply S.o9
 rwa[S.v.map_div,div_lt_one₀ (S.v.pos_iff.2 H)]
lemma vz(S:SG E F)(x:E)(h:b≠0):S.r (x/b)≠0↔S.v x=S.v b:=by rw[S.nz,S.v.map_div,div_eq_one_iff_eq (S.v.pos_iff.2 h).ne']
def Hl(S:SG E F)(A:Ax E)(x:E):=S.v (x-A.o)<=S.v A.a
def L3(S:SG E F)(A:Ax E)(x:E):=S.r ((x-A.o)/A.a)
def Af(S:SG E F)(A B:Ax E):=S.Hl B A.o∧S.v A.a<=S.v B.a
def Ht(S:SG E F)(A B:Ax E):=S.v (A.o-B.o)<=max (S.v A.a) (S.v B.a)
lemma symm(S:SG E F) x y:S.v (x-y)=S.v (y-x):=by rw[←S.v.map_neg,neg_sub]
lemma d2(h:S.Hl A x)(Y:S.Hl A y):S.v (x-y)<=S.v A.a:=by simpa[sub_sub_sub_cancel_right] using S.v.map_sub_le h Y
lemma LW(h:S.Hl A x)(Y:S.Hl A y):S.r ((x-y)/A.a)=S.L3 A x-S.L3 A y:=by
 simpa only[L3,←sub_div,sub_sub_sub_cancel_right] using S.sub (S.Dv A.ne h) (S.Dv A.ne Y)
lemma Ht.swap(h:S.Ht A B):S.Ht B A:=by rwa[Ht,S.symm,max_comm]
lemma Ht.Af(h:S.Ht A B)(H:S.v A.a<=S.v B.a):S.Af A B:=⟨by simpa[Hl,Ht,max_eq_right H] using h,H⟩
lemma Af.h4(h:S.Af A B)(X:S.Hl A x):S.Hl B x:=by
 simpa only[Hl,sub_add_sub_cancel] using (S.v.map_add (x-A.o) (A.o-B.o)).t (max_le (LE.le.trans X h.2) h.1)
def rh(S:SG E F)(A B:Ax E):=S.r (A.a/B.a)
def s7(S:SG E F)(A B:Ax E):=S.L3 B A.o
lemma Dz(S:SG E F) A B:S.rh A B≠0↔S.v A.a=S.v B.a:=S.vz _ B.ne
lemma Af.L3(h:S.Af A B)(X:S.Hl A x):S.L3 B x=S.rh A B*S.L3 A x+S.s7 A B:=by
 unfold s7 rh SG.L3
 let e:(x-B.o)/B.a=A.a/B.a*((x-A.o)/A.a)+(A.o-B.o)/B.a:=have f:=A.ne;have g:=B.ne;by field_simp;ring
 let H:=S.Dv B.ne h.2
 let c:=S.Dv A.ne X
 rw[e,S.add (by rw[map_mul];exact mul_le_one₀ H zero_le c) (S.Dv B.ne h.1),S.mul H c]
lemma Af.d9(h:S.Af A B)(H:S.v A.a<S.v B.a)(X:S.Hl A x):S.L3 B x=S.s7 A B:=by rw[h.L3 X,rh,S.DV B.ne H,zero_mul,zero_add]
end SG
end
section
structure B2(E:Type)[Field E] where
 u:Ax E
 v:Ax E
def B2.s5(A:B2 E):=A.u.a*A.v.a
lemma B2.vM(A:B2 E):A.s5≠0:=mul_ne_zero A.u.ne A.v.ne
namespace SG
variable{S:SG E F}{A B C:B2 E}{x y:Pt E}
def i0(S:SG E F)(A:B2 E)(x:Pt E):=S.Hl A.u x.1∧S.Hl A.v x.2
def r2(S:SG E F)(A:B2 E)(x:Pt E):=(S.L3 A.u x.1,S.L3 A.v x.2)
def vO(S:SG E F)(A:B2 E)(t:E):=S.r (t/A.s5)
def l3(S:SG E F)(A:B2 E):=S.v A.s5
lemma vq(S:SG E F) A:S.l3 A=S.v A.u.a*S.v A.v.a:=map_mul ..
lemma ve(h:S.i0 A x)(Y:S.i0 A y):S.vO A (Q (x-y))=Q (S.r2 A x-S.r2 A y):=by
 simp only[vO,B2.s5,r2,Q,PF,PS,←div_mul_div_comm,S.mul (S.Dv A.u.ne (S.d2 h.1 Y.1)) (S.Dv A.v.ne (S.d2 h.2 Y.2)),S.LW h.1 Y.1,S.LW h.2 Y.2]
def ri(S:SG E F)(A B:B2 E):Pt F:=(S.rh A.u B.u,S.rh A.v B.v)
def sH(S:SG E F)(A B:B2 E):Pt F:=(S.s7 A.u B.u,S.s7 A.v B.v)
structure b8(S:SG E F)(A B:B2 E):Prop where
 ll:S.Af A.u B.u
 right:S.Af A.v B.v
 sJ:S.v A.u.a=S.v B.u.a∨S.v A.v.a=S.v B.v.a
namespace b8
variable(h:S.b8 A B)
include h
lemma le:S.l3 A<=S.l3 B:=by
 rw[vq,vq]
 exact mul_le_mul' h.ll.2 h.right.2
lemma h4(X:S.i0 A x):S.i0 B x:=⟨h.ll.h4 X.1,h.right.h4 X.2⟩
lemma gq(X:S.i0 A x):S.r2 B x=diag (S.ri A B) (S.sH A B) (S.r2 A x):=Pe (h.ll.L3 X.1) (h.right.L3 X.2)
lemma uV:(S.ri A B).1≠0∨(S.ri A B).2≠0:=h.sJ.imp (S.Dz ..).2 (S.Dz ..).2
lemma e6(e:S.l3 B<=S.l3 A):S.v A.u.a=S.v B.u.a∧S.v A.v.a=S.v B.v.a:=by
 let H:=e
 rw[vq,vq] at H
 exact⟨h.ll.2.antisymm ((mul_le_mul_iff_left₀ (S.v.pos_iff.2 A.v.ne)).1 ((mul_le_mul_right h.right.2 _).t H)),h.right.2.antisymm ((mul_le_mul_iff_right₀ (S.v.pos_iff.2 A.u.ne)).1 ((mul_le_mul_left h.ll.2 _).t H))⟩
lemma inj(H:S.l3 B<=S.l3 A)(X:S.i0 A x)(Y:S.i0 A y) (e:S.r2 B x=S.r2 B y):S.r2 A x=S.r2 A y:=by
 rw[h.gq X,h.gq Y] at e
 let n:Q (S.ri A B)≠0:=mul_ne_zero ((S.Dz ..).2 (h.e6 H).1) ((S.Dz ..).2 (h.e6 H).2)
 exact Dgn n e
end b8
abbrev u0(h:S.b8 A B∨S.b8 B A)(H:S.l3 A<=S.l3 B):=h.elim id λe=>by
 obtain⟨T,t⟩:=e.e6 H
 exact⟨⟨by rw[Hl,S.symm,T];exact e.ll.1,T.ge⟩,⟨by rw[Hl,S.symm,t];exact e.right.1,t.ge⟩,Or.inl T.s⟩
end SG
end
section
namespace SG
variable{d:E}{A B:Ax E}{S:SG E F}
def RV(S:SG E F)(A B:Ax E):=max (S.v A.a) (S.v B.a)
lemma Uk(S:SG E F)(A B:Ax E):0<S.RV A B:=lt_of_lt_of_le (S.v.pos_iff.2 A.ne) (le_max_left ..)
lemma kM(S:SG E F)(x y:E):∃t,S.v t=max (S.v x) (S.v y):=(le_total (S.v x) (S.v y)).elim (λh=>⟨y,(max_eq_right h).s⟩) (λh=>⟨x,(max_eq_left h).s⟩)
def c4(S:SG E F)(A:Ax E)(e d:E):=S.r (e*A.a/d)
lemma QM{e}(D:d≠0)(h:S.v e*S.RV A B=S.v d):S.c4 A e d≠0∨S.c4 B e d≠0:=by
 rw[RV] at h
 simp only[c4,S.vz _ D,map_mul]
 rcases le_total (S.v A.a) (S.v B.a) with H|H
 ·grind
 exact Or.inl (by rwa[max_eq_left H] at h)
lemma lnn{e x}(D:d≠0)(h:S.v e*S.v A.a<=S.v d)(X:S.Hl A x):S.v (e*(x-A.o)/d)<=1∧S.r (e*(x-A.o)/d)=S.c4 A e d*S.L3 A x:=by
 constructor
 ·apply S.Dv D
  rw[map_mul]
  exact(mul_le_mul_right X _).t h
 let H:e*(x-A.o)/d=e*A.a/d*((x-A.o)/A.a):=have b:=A.ne;by field_simp
 rw[H,S.mul (S.Dv D (by rwa[map_mul])) (S.Dv A.ne X)]
 rfl
section
variable{A B C:B2 E}{x y:Pt E}
def o7(A B:B2 E):Pt E:=(A.u.o-B.u.o,A.v.o-B.v.o)
def err(A:B2 E)(x:Pt E):Pt E:=(x.1-A.u.o,x.2-A.v.o)
def l1(S:SG E F)(A:B2 E)(e:Pt E)(d:E):Pt F:=(S.c4 A.u e.2 d,S.c4 A.v e.1 d)
def d4(e x:Pt E):=e.2*x.1+e.1*x.2
lemma lnr{e:Pt E}(D:d≠0) (u:S.v e.2*S.v A.u.a<=S.v d)(v:S.v e.1*S.v A.v.a<=S.v d) (X:S.i0 A x):S.v (d4 e (err A x)/d)<=1∧S.r (d4 e (err A x)/d)=lin (S.l1 A e d).1 (S.l1 A e d).2 (S.r2 A x):=by
 let⟨h,p⟩:=S.lnn D u X.1
 let⟨H,P⟩:=S.lnn D v X.2
 simp[d4,err,add_div]
 exact⟨(S.v.map_add ..).t (max_le h H),by rw[S.add h H,p,P];rfl⟩
end
end SG
end
section
variable[Fintype F]
section
def Lh(a:Pt F->F):=∀{V:rA F}{X:Finset Complex}{v:Complex->Pt F}{H:Nat},pD V X v H->Ck X (a∘v) V.s3 (2*H)
omit [Fintype F] in
lemma Lh.neg{a:Pt F->F}(h:Lh a):Lh (λx=>-a x):=by
 intro V X v H b
 exact Ep (h b) (λ_ _ _ _ e=>neg_inj.1 e)
lemma Hh{p q:F}(P:p≠0∨q≠0):Lh (lin p q):=λ{_ _ _ _} h=>(h.l1 P).wZ (by omega)
namespace SG
variable{S:SG E F}{A B C:B2 E}{x y:Pt E}
def bk(S:SG E F)(A B:B2 E):=∃(a b:Pt F->F)(g:E->F),((Lh a∨Lh b)∧∀x y,S.i0 A x->S.i0 B y-> a (S.r2 A x)+b (S.r2 B y)=g (Q (x-y)))∨(Lh a∧Lh b∧∀x y,S.i0 A x->S.i0 B y-> a (S.r2 A x)*b (S.r2 B y)=g (Q (x-y)))
omit [Fintype F] in
lemma bk.swap(h:S.bk A B):S.bk B A:=by
 let⟨a,b,g,h⟩:=h
 refine⟨b,a,g,?_⟩
 rcases h with⟨l,e⟩|⟨H,c,e⟩
 ·left
  refine⟨l.symm,λx y X Y=>?_⟩
  rw[add_comm,e _ _ Y X,qy]
 right
 refine⟨c,H,λx y X Y=>?_⟩
 rw[mul_comm,e _ _ Y X,qy]
lemma far(h:¬(S.Ht A.u B.u∧S.Ht A.v B.v)):S.bk A B:=by
 let e:=o7 A B
 let U:=S.RV A.u B.u
 let V:=S.RV A.v B.v
 let p:0<U:=S.Uk ..
 let q:0<V:=S.Uk ..
 let⟨u,P⟩:=S.kM A.u.a B.u.a
 let⟨v,w⟩:=S.kM A.v.a B.v.a
 let⟨d,D⟩:=S.kM (e.2*u) (e.1*v)
 rw[map_mul,map_mul,P,w] at D
 change S.v d=max (S.v e.2*U) (S.v e.1*V) at D
 let H:=(le_max_left ..).t D.ge
 let c:=(le_max_right ..).t D.ge
 let l:U*V<S.v d:=by
  by_contra! g
  apply h
  constructor
  ·exact(mul_le_mul_iff_left₀ q).1 (c.t g)
  exact(mul_le_mul_iff_left₀ p).1 ((H.t g).t (mul_comm U V).le)
 let n:=S.v.pos_iff.1 ((mul_pos p q).t l)
 let a:=S.l1 A e d
 let b:=S.l1 B e d
 refine⟨lin a.1 a.2,λx=>-lin b.1 b.2 x,λt=>S.r ((t-Q e)/d),Or.inl ⟨?_,?_⟩⟩
 ·rcases le_total (S.v e.1*V) (S.v e.2*U) with f|f
  ·rw[max_eq_left f] at D
   rcases S.QM (A:=A.u) (B:=B.u) n D.s with h|h
   ·exact Or.inl (Hh (Or.inl h))
   exact Or.inr (Lh.neg (Hh (Or.inl h)))
  rw[max_eq_right f] at D
  rcases S.QM (A:=A.v) (B:=B.v) n D.s with h|h
  ·exact Or.inl (Hh (Or.inr h))
  exact Or.inr (Lh.neg (Hh (Or.inr h)))
 intro x y X Y
 simpa only[a,b,e,sub_eq_add_neg] using(show let a:=S.l1 A (o7 A B) d
  let b:=S.l1 B (o7 A B) d
  S.r ((Q (x-y)-Q (o7 A B))/d)=lin a.1 a.2 (S.r2 A x)-lin b.1 b.2 (S.r2 B y) by
  let⟨h,E⟩:=S.lnr n ((mul_le_mul_right (le_max_left ..) _).t H)
   ((mul_le_mul_right (le_max_left ..) _).t c) X
  let⟨H,W⟩:=S.lnr n ((mul_le_mul_right (le_max_right ..) _).t H)
   ((mul_le_mul_right (le_max_right ..) _).t c) Y
  have c:S.v (Q (err A x-err B y))<S.v d:=by
   rw[Q,map_mul]
   exact lt_of_le_of_lt (mul_le_mul' (S.v.map_sub _ _) (S.v.map_sub _ _))
    (lt_of_le_of_lt (mul_le_mul' (max_le_max X.1 Y.1) (max_le_max X.2 Y.2)) l)
  rw[(λA B x y d=>(by
   simp only[Q,o7,d4,err,PF,PS,div_eq_mul_inv]
   ring:(Q (x-y)-Q (o7 A B))/d=(d4 (o7 A B) (err A x)/d-d4 (o7 A B) (err B y)/d)+Q (err A x-err B y)/d)),S.add (S.v.map_sub_le h H) (S.Dv n c.le),S.DV n c,add_zero,S.sub h H,E,W]).s
lemma inn(U:S.Ht A.u B.u)(p:S.Ht A.v B.v)(u:S.v A.u.a<S.v B.u.a) (v:S.v A.v.a<S.v B.v.a):S.bk A B:=by
 let w:=S.sH A B
 refine⟨λ_=>0,λx=>Q (x-w),S.vO B,Or.inl ⟨Or.inr ?_,?_⟩⟩
 ·intro V X f H h
  exact h.CON w
 intro x y b Y
 have W:S.r2 B x=w:=Pe ((U.Af u.le).d9 u b.1) ((p.Af v.le).d9 v b.2)
 rw[zero_add,S.ve ⟨(U.Af u.le).h4 b.1,(p.Af v.le).h4 b.2⟩ Y,W,qy]
lemma c3(U:S.Ht A.u B.u)(p:S.Ht A.v B.v)(u:S.v A.u.a<S.v B.u.a) (v:S.v B.v.a<S.v A.v.a):S.bk A B:=by
 let C:B2 E:=⟨B.u,A.v⟩
 refine⟨λx=>x.2-S.s7 B.v A.v,λy=>S.s7 A.u B.u-y.1,S.vO C,Or.inr ⟨?_,?_,?_⟩⟩
 ·intro V X f H h
  exact Ep (h.s4.wZ (by omega:H<=2*H)) λ_ _ _ _ e=>sub_left_inj.1 e
 ·intro V X f H h
  exact Ep (h.f0.wZ (by omega:H<=2*H)) λ_ _ _ _ e=>sub_right_inj.1 e
 intro x y b Y
 have c:S.i0 C x:=⟨(U.Af u.le).h4 b.1,b.2⟩
 have d:S.i0 C y:=⟨Y.1,(p.swap.Af v.le).h4 Y.2⟩
 rw[S.ve c d,mul_comm]
 simp only[C,r2,Q,PF,PS,(U.Af u.le).d9 u b.1,(p.swap.Af v.le).d9 v Y.2]
lemma COM(h:¬S.bk A B):S.b8 A B∨S.b8 B A:=by
 let⟨U,V⟩:=of_not_not λe=>h (far e)
 rcases lt_trichotomy _ (S.v B.u.a) with u|u|u
 ·rcases lt_trichotomy _ (S.v B.v.a) with v|v|v
  ·exact(h (inn U V u v)).elim
  ·exact Or.inl ⟨U.Af u.le,V.Af v.le,Or.inr v⟩
  exact(h (c3 U V u v)).elim
 ·rcases le_total (S.v A.v.a) (S.v B.v.a) with v|v
  ·exact Or.inl ⟨U.Af u.le,V.Af v,Or.inl u⟩
  exact Or.inr ⟨U.swap.Af u.ge,V.swap.Af v,Or.inl u.s⟩
 rcases lt_trichotomy (S.v A.v.a) (S.v B.v.a) with v|v|v
 ·exact(h (c3 U.swap V.swap u v).swap).elim
 ·exact Or.inr ⟨U.swap.Af u.le,V.swap.Af v.ge,Or.inr v.s⟩
 exact(h (inn U.swap V.swap u v).swap).elim
end SG
end
end
end
section
open NY.Sw NY.Sw.oo
variable{X Y U P:Finset Complex}{n C B T K M N L H d p r k m:Nat} {D:Finset Real}{J:Finset P1}
def TO C T:=27*C*T^26
lemma A6(p:#P=n)(j:J⊆P×ˢ P)(a:n^2<=L*#J) (l:2*L<=n)(b:2*L<=T):(J \ P.diag)⊆P.offDiag∧n^2<=T*#(J \ P.diag):=by
 constructor
 ·grind
 let h:#J<=#(J \ P.diag)+n:=by
  simpa[p] using fA (s:=J) (t:=P.diag)
 let S:=a.t (Nm L h)
 let e:=Nl n l
 rw[mul_add] at S
 nlinarith only[e,(Nl #(J \ P.diag) b),S]
lemma gT(p:#P=n)(x:X⊆P)(a:Y⊆P) (h:n<=L*#X)(y:n<=L*#Y)(l:2*L^2<=n)(t:2*L^2<=T):(X×ˢ Y \ P.diag)⊆P.offDiag∧n^2<=T*#(X×ˢ Y \ P.diag):=by
 refine A6 p (fp x a) ?_ l t
 rw[FC]
 rw[sq,sq,mul_mul_mul_comm L]
 exact NM h y
def UL(a:F):Additive Fˣ:=if h:a≠0 then Additive.ofMul (Units.mk0 a h) else 0
def raw(a:Additive Fˣ):F:=↑(Additive.toMul a)
lemma rwn{a:F}(h:a≠0):raw (UL a)=a:=by
 rw[UL,dif_pos h]
 rfl
lemma Pj(H:Lb.AB.{0} P n C B) (t:Lb.gM C B T n)(f:J⊆P.offDiag)
{a b}{g:Real->F} (p:∀i∈J,a i.1≠0∧b i.2≠0∧a i.1*b i.2=g (s0 i)) (e:n^2<=T*#J):Lb.oH a b J n C T:=by
 let j (i)(H:i∈J):(UL∘a) i.1+(UL∘b) i.2=(UL∘g) (s0 i):=by
  let⟨A,c,G⟩:=p i H
  simpa only[Fa,G] using(let d:=a i.1;let k:=b i.2;(by
   rw[UL,dif_pos A,UL,dif_pos c,UL,dif_pos (mul_ne_zero A c)]
   simp_all:UL d+UL k=UL (d*k)))
 let⟨Z,z,s,x,y,q⟩:=H T t _ _ _ _ _ f j e
 refine⟨Z,z,s,raw x,raw y,?_⟩
 intro i h
 let⟨A,c,_⟩:=p _ (z h)
 let⟨l,o⟩:=q i h
 rw[←l,←o]
 exact⟨(rwn A).s,(rwn c).s⟩
lemma Ez{G:Type}[AddCommGroup G][DecidableEq G]{a b:Complex->G} (g:0<n)(o:#X<=n)(q:#Y<=n) (j:J⊆X×ˢ Y)(l:Lb.oH a b J n C T):(∃x,n<=TO C T*#(X.filter (λz=>a z=x)))∧(∃y,n<=TO C T*#(Y.filter (λz=>b z=y))):=by
 let⟨Z,s,S,x,y,hc⟩:=l
 let f:Z⊆X.filter (λz=>a z=x)×ˢ Y.filter (λz=>b z=y):=by
  grind
 have e:=S.t (Nm _ (Fc f))
 rw[FC,sq] at e
 constructor
 ·refine⟨x,NO ?_ g⟩
  rw[mul_assoc]
  exact e.t (Nm _ (Nm _ ((FF ..).t q)))
 refine⟨y,NO ?_ g⟩
 rw[mul_assoc,mul_comm #(Y.filter (λz=>b z=y)) n]
 exact e.t (Nm _ (Nl _ ((FF ..).t o)))
end
section
open WithZero
variable{E:Type}[Field E]
open NY.Sw NY.Sw.oo
variable{X Y U P:Finset Complex}{n C B T K M N L H d p r k m:Nat} {D:Finset Real}{J:Finset P1}
section
structure cH(E:Type)[Field E] where
 m:Complex->Pt E
 L4:Real->E
def cH.Ag(f:cH E)(P:Finset Complex):=∀x∈P,∀y∈P,f.L4 (s0 (x,y))=Q (f.m x-f.m y)
structure TL(E F:Type)[Field E][Field F] where
 X:Finset Complex
 b4:B2 E
 gd:rA F
 deg:Nat
namespace TL
def q(A:TL E F):=A.gd.s3
def lJ(A:TL E F)(S:SG E F)(f:cH E):=S.r2 A.b4∘f.m
def l3(A:TL E F)(S:SG E F):=S.l3 A.b4
def e3(A:TL E F)(S:SG E F)(f:cH E):=S.vO A.b4∘f.L4
def on(A:TL E F) S f x:=A.gd.on (A.lJ S f x)
lemma XE(A:TL E F)(S:SG E F)(f:cH E)(t:Real):A.e3 S f t≠0↔S.v (f.L4 t)=A.l3 S:=let a:=f.L4 t;S.vz a A.b4.vM
lemma EE{A:TL E F}{S:SG E F}{f:cH E}{x y:Complex} (H:f.Ag P)(h:x∈P)(a:y∈P) (u:S.i0 A.b4 (f.m x))(v:S.i0 A.b4 (f.m y)):A.e3 S f (s0 (x,y))=Q (A.lJ S f x-A.lJ S f y):=by rw[e3,Fa,H _ h _ a,S.ve u v];rfl
end TL
structure VY(S:SG E F)(f:cH E)(P:Finset Complex)(n K p d:Nat) (A:TL E F):Prop where
 sub:A.X⊆P
 d1:n<=K*#A.X i0:∀x∈A.X,S.i0 A.b4 (f.m x)
 sup:pD A.gd A.X (A.lJ S f) (K*n)
 pos:0<A.deg
 deg:A.deg<=d
 pow:A.q=p^A.deg
def Ef K:=2*(2*K)^2
structure gE(n C B p d K:Nat):Prop where
 rg:1000000<=K
 wN:Ef K<=n
 add:Lb.gM C B (Ef K) n
 I3:Sign.R1 n C B (K^7)
 cQ:30*((p^d)^2*(p^d)^2)^13<=n
 Hv:2*TO C (Ef K)*K<p
 zero:4*K^2<=p
 T3:2*K*K^6<=p
 ZD:4*((K^7)^18+1)*K^2<p
variable[Fintype F]{S:SG E F}{f:cH E}{A A' R:TL E F}
namespace gE
lemma kP(h:gE n C B p d K):0<K:=by have:=h.rg;omega
lemma Zp(h:gE n C B p d K):0<n:=h.add.nonempty
lemma pps(h:gE n C B p d K):0<p:=lt_trans (by simp) (by
 have a:=Np h.rg 2
 have e:=h.zero
 omega:2<p)
end gE
namespace VY
variable(h:VY S f P n K p d A)
include h
omit [Fintype F] in
lemma L6:p<=A.q:=h.pow.s ▸ NS h.pos.ne' p
omit [Fintype F] in
lemma h0(P:0<p):A.q<=p^d:=h.pow.le.trans (NL P h.deg)
omit [Fintype F] in
abbrev rg(a:0<n):=fC.1 (Ns (a.te h.d1))
omit [Fintype F] in
lemma cQ{a}(b:Lh a):Ck A.X (a∘A.lJ S f) p (2*(K*n)):=λz=>(Nl _ h.L6).t (b h.sup z)
end VY
end
section
namespace gE
variable{a b:Complex->F}{g:Real->F}(t:gE n C B p d K)
include t
omit [Field F] in
lemma C7(A:Ck X a p (2*(K*n)))(h:∃v,n<=TO C (Ef K)*#(X.filter (λx=>a x=v))):False:=by
 let⟨v,V⟩:=h
 let e:p*n<=2*TO C (Ef K)*K*n:=calc _<=p*(TO C (Ef K)*#(X.filter _)):=Nm _ V
  _=TO C (Ef K)*(p*#(X.filter _)):=by ring
  _<=TO C (Ef K)*(2*(K*n)):=Nm _ (A v)
  _=_:=by ring
 exact t.Hv.ng (NO e t.Zp)
lemma Gt(c:n<=K*#X)(A:Ck X a p (2*(K*n))):n<=2*K*#(X.filter (λx=>a x≠0)):=by
 let h:=(Nl _ t.zero).t (A 0)
 rw[sq] at h
 let e:2*K*#(X.filter _)<=n:=by
  refine No ?_ (show 0<2*K by have:=t.kP;bound)
  nlinarith only[h]
 rw[←FA (s:=X) (λx=>a x=0),mul_add] at c
 grind
lemma nfl(v:#P=n)(hi:Lb.AB.{0} P n C B) (f:X⊆P)(j:Y⊆P)(l:n<=2*K*#X)(o:n<=2*K*#Y) (A:Ck X a p (2*(K*n))∨Ck Y b p (2*(K*n))) (w:∀x∈X,∀y∈Y,a x+b y=g (s0 (x,y))):False:=by
 let⟨s,q⟩:=gT v f j l o t.wN (le_refl (Ef K))
 have u:=hi _ t.add _ a b g _ s (λi hi=>w i.1 (Fp.1 (mem_sdiff.1 hi).1).1 i.2 (Fp.1 (mem_sdiff.1 hi).1).2) q
 obtain⟨c,e⟩:=Ez t.Zp ((Fc f).t v.le) ((Fc j).t v.le) fS u
 exact A.elim (λh=>t.C7 h c) λh=>t.C7 h e
lemma npr(i:#P=n)(hi:Lb.AB.{0} P n C B) (c:X⊆P)(f:Y⊆P)(q:n<=K*#X)(s:n<=K*#Y) (A:Ck X a p (2*(K*n)))(u:Ck Y b p (2*(K*n))) (hf:∀x∈X,∀y∈Y,a x*b y=g (s0 (x,y))):False:=by
 have e:=(Ff (λx=>a x≠0) X).t c
 have j:=(Ff (λx=>b x≠0) Y).t f
 obtain⟨l,v⟩:=gT i e j (t.Gt q A) (t.Gt s u) t.wN (le_refl (Ef K))
 have w:=Pj (a:=a) (b:=b) (g:=g) hi t.add l (by grind) v
 have h:=Ez t.Zp ((Fc e).t i.le) ((Fc j).t i.le) fS w
 exact t.C7 (A.r0 (Ff ..)) h.1
variable[Fintype F]{S:SG E F}{f:cH E}{A A' R:TL E F}
end gE
end
section
lemma ug{α β}[DecidableEq β]{A:Finset α}{L:Finset β}(v:α->β) (h:∀t∈L,M*#(A.filter (λx=>v x=t))<=H):M*#(A.filter (λx=>v x∈L))<=#L*H:=by
 have e:=Fs h
 rwa[←fm,Fe _ _ v,FN,smul_eq_mul] at e
lemma Aj{α β}[DecidableEq β]{A}{L}(v:α->β) (e:∀x∈A,v x∈L) (h:∀t∈L,M*#(A.filter (λx=>v x=t))<=H):M*#A<=#L*H:=by simpa[FO e] using ug v h
lemma bY(a:J⊆X×ˢ Y)(h:∀y∈Y,M*#(X.filter (λx=>(x,y)∈J))<=H):M*#J<=#Y*H:=by
 refine Aj Ps (λi hi=>(Fp.1 (a hi)).2) ?_
 intro y c
 refine le_trans (Nm _ (Fl Pf ?_ ?_)) (h _ c)
 ·intro⟨x,z⟩ b
  grind
 intro i hi j a e
 exact Pe e ((Fm.1 hi).2.t (Fm.1 a).2.s)
lemma byf(a:J⊆X×ˢ Y)(h:∀x∈X,M*#(Y.filter (λy=>(x,y)∈J))<=H):M*#J<=#X*H:=by
 refine Aj Pf (λi hi=>(Fp.1 (a hi)).1) ?_
 intro x c
 refine le_trans (Nm _ (Fl Ps ?_ ?_)) (h _ c)
 ·intro⟨z,y⟩ b
  grind
 intro i hi j a e
 exact Pe ((Fm.1 hi).2.t (Fm.1 a).2.s) e
variable[Fintype F]{V:rA F}{v:Complex->Pt F}{w:Pt F}{Z:Finset F}
lemma pD.Zj(h:pD V X v H)(W:¬V.on w)(C:#Z<=L*V.s3):V.s3*#(X.filter (λx=>Q (v x-w)∈Z))<=(L+1)*(2*H):=by
 let g (x:Complex):=Q (v x-w)
 let e:=ug (A:=X) (L:=Z.erase 0) g (λt b=>h.Ot W (fE.1 b).1)
 let q:=e.t (Nl _ ((ic ..).t C))
 rw[sq,mul_assoc,mul_comm L,mul_assoc] at q
 let c:=No q V.pos
 let u:X.filter (λx=>g x∈Z)⊆ X.filter (λx=>g x∈Z.erase 0)∪X.filter (λx=>g x=0):=by
  grind
 apply le_trans (Nm _ ((Fc u).t (FU ..)))
 rw[mul_add,add_mul,one_mul]
 exact Na c (h.CON w 0)
lemma pD.f5(h:pD V X v H)(e:H<=T*#X):Lb.F6 X (V.l4∘v) T (V.s3^2):=by
 refine⟨?_,h.Qs.wZ e⟩
 simpa[cP,sq,rA.Xq] using lu (X.image (V.l4∘v))
end
section
variable[Fintype F]{S:SG E F}{f:cH E}{A A' R:TL E F}
section
namespace VY
variable(G:VY S f P n K p d A)(I:VY S f P n K p d R)
include G I
omit [Fintype F] in
lemma Qo{x y:Complex}(H:f.Ag P)(h:S.b8 R.b4 A.b4) (a:x∈A.X)(b:y∈R.X):A.e3 S f (s0 (x,y))=Q (A.lJ S f x-A.lJ S f y):=TL.EE H (G.sub a) (I.sub b) (G.i0 _ a) (h.h4 (I.i0 _ b))
lemma ZD(w:gE n C B p d K)(hi:Lb.IB.{0,0,0} P D n C B) (q:f.Ag P)(h:S.b8 R.b4 A.b4)(g:R.q<=A.q)(y:Y⊆R.X) (b:n<=K^6*#Y):∃J⊆A.X×ˢ Y,#A.X*#Y<=2*#J∧#(J.image (λi=>A.e3 S f (s0 i)))<=(K^7)^18*A.q:=by
 let x:=G.d1.t (Nl _ (NS (by decide:6≠0) _))
 let c (m:Nat)(a:n<=K^6*m):K*n<=K^7*m:=by
  rw[show 7=6+1 from rfl,pow_succ',mul_assoc]
  exact Nm _ a
 let l (m:Nat)(a:n<=K^6*m):n<=K^7*m:=a.t (Nl _ (NL w.kP (by decide)))
 let j:30*((A.gd.s3^2)*(R.gd.s3^2))^13<=n:=le_trans (Nm _ (Np (NM (Np (G.h0 w.pps) _) (Np (I.h0 w.pps) _)) _)) w.cQ
 let e:=Sign.JG hi w.I3 (G.sup.f5 (c _ x)) ((⟨λ_ b=>I.sup.M1 _ (y b),I.sup.bound.r0 y⟩:pD R.gd Y (R.lJ S f) (K*n)).f5 (c _ b)) G.sub (y.t I.sub) (pow_pos A.gd.pos 2) (pow_pos R.gd.pos 2) j (l _ x) (l _ b) (let k:=y;by
   rintro⟨x,y⟩ e ⟨u,v⟩ V (l:A.gd.l4 _=A.gd.l4 _) (c:R.gd.l4 _=R.gd.l4 _)
   obtain⟨j,a⟩:=Fp.1 e
   obtain⟨T,t⟩:=Fp.1 V
   have g:=rA.Bj (G.sup.M1 _ j) (G.sup.M1 _ T) l
   have i:=rA.Bj (I.sup.M1 _ (k a)) (I.sup.M1 _ (k t)) c
   have s (z)(Z:z∈R.X):A.lJ S f z=diag (S.ri R.b4 A.b4) (S.sH R.b4 A.b4) (R.lJ S f z):=h.gq (I.i0 _ Z)
   change A.e3 S f (s0 (x,y))=A.e3 S f (s0 (u,v))
   change A.lJ S f x=A.lJ S f u at g
   change R.lJ S f y=R.lJ S f v at i
   rw[G.Qo I q h j (k a),G.Qo I q h T (k t),g,s y (k a),s v (k t),i])
 unfold TL.q at g
 rw[max_eq_left (Np g 2),Nat.sqrt_eq'] at e
 exact e
end VY
end
end
end
end NY.Ph
end
end

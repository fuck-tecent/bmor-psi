import Mathlib
import Conjectures.Erdos.P98.Part6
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
namespace NY.Ph
open NY.RD (Pt Q ZH det oJ)
open NY.Sign (F7 delta AE Ck)
variable{F:Type}[Field F]
section
open WithZero
variable{E:Type}[Field E]
open NY.Sw NY.Sw.oo
variable{X Y U P:Finset Complex}{n C B T K M N L H d p r k m:Nat} {D:Finset Real}{J:Finset P1}
section
variable[Fintype F]{S:SG E F}{f:cH E}{A A' R:TL E F}
section
namespace VY
variable(G:VY S f P n K p d A)(I:VY S f P n K p d R)
include G I
lemma Hn(w:gE n C B p d K)(hi:Lb.IB.{0,0,0} P D n C B) (t:f.Ag P)(h:S.b8 R.b4 A.b4)(u:R.q<=A.q):K^6*#(R.X.filter (λy=>¬A.on S f y))<=n:=by
 let Y:=R.X.filter (λy=>¬A.on S f y)
 by_contra! g
 have j:Y⊆R.X:=Ff ..
 obtain⟨J,o,l,T⟩:=G.ZD I w hi t h u j g.le
 let Z:=J.image (λi=>A.e3 S f (s0 i))
 have v:A.q*#J<=#Y*(((K^7)^18+1)*(2*(K*n))):=by
  refine bY o ?_
  intro y a
  apply le_trans _ (G.sup.Zj (Fm.1 a).2 T)
  refine Nm _ (Fc ?_)
  intro x b
  obtain⟨b,e⟩:=Fm.1 b
  exact Fm.2 ⟨b,Fi.2 ⟨(x,y),e,G.Qo I t h b (j a)⟩⟩
 have c:p*(n*#Y)<=(4*((K^7)^18+1)*K^2)*(n*#Y):=by
  calc _<=A.q*(K*#A.X*#Y):=NM G.L6 (Nl _ G.d1)
   _=K*(A.q*(#A.X*#Y)):=by ring
   _<=K*(A.q*(2*#J)):=Nm _ (Nm _ l)
   _=2*K*(A.q*#J):=by ring
   _<=2*K*(#Y*(((K^7)^18+1)*(2*(K*n)))):=Nm _ v
   _=_:=by ring
 exact w.ZD.ng (NO c (nP w.Zp (Ns (w.Zp.t g))))
end VY
end
section
namespace rA
variable{V:rA F}{a:F}
def d8(V:rA F)(a:F):V.L:=if ha:a/Q V.u∈V.L then⟨_,ha⟩ else 0
def AH(V:rA F):=(nV.image (λz:V.L=>Q V.u*(z:F))).erase 0
lemma pZ(V:rA F):#V.AH<=V.s3:=by
 rw[Xq]
 exact(ic ..).t (fl.trans cU.le)
omit [Fintype F] in
lemma dcd{x y}(b:V.on x)(c:V.on y):V.d8 (Q (x-y))=delta V.coeff (V.l4 x) (V.l4 y):=by
 let e:Q (x-y)/Q V.u=↑(delta V.coeff _ (V.l4 y)):=by
  rw[div_eq_iff V.unit,mul_comm _ (Q V.u),←V.Nrm,(pb b),(pb c)]
 rw[d8,dif_pos (e.s ▸ (delta V.coeff _ _).2)]
 exact Subtype.ext e
lemma qe(h:V.d8 a≠0):a∈V.AH:=by
 unfold d8 at h
 split at h
 ·rename_i b
  refine fE.2 ⟨?_,Fi.2 ⟨⟨_,b⟩,FV _,?_⟩⟩
  ·intro e
   apply h
   apply Subtype.ext
   change a/Q V.u=(0:F)
   rw[e,zero_div]
  exact mul_div_cancel₀ _ V.unit
 exact False.elim (h rfl)
end rA
namespace TL
def rk(A:TL E F) S f t:=A.gd.d8 (A.e3 S f t)
def r9(A:TL E F)(S:SG E F)(f:cH E)(x:Complex):=S.i0 A.b4 (f.m x)∧A.on S f x
def c8(A:TL E F)(S:SG E F)(f:cH E):=A.gd.l4∘A.lJ S f
omit [Fintype F] in
lemma Iq{x y}(H:f.Ag P)(h:x∈P)(a:y∈P) (u:A.r9 S f x)(v:A.r9 S f y):A.rk S f (s0 (x,y))=delta A.gd.coeff (A.c8 S f x) (A.c8 S f y):=by
 rw[rk,EE H h a u.1 v.1]
 exact rA.dcd u.2 v.2
def DR(A:TL E F)(S:SG E F)(f:cH E)(P:Finset Complex)(R:TL E F):=if A.l3 S<R.l3 S then (R.X×ˢ P).filter (λi=>Q (R.lJ S f i.1-R.lJ S f i.2)=0) else if A.q<R.q then (R.X×ˢ P).filter (λi=>Q (A.lJ S f i.1-A.lJ S f i.2)∈A.gd.AH) else R.X.filter (λx=>¬A.on S f x)×ˢ P
end TL
end
section
namespace gE
lemma Ty(s:gE n C B p d K)(h:p*m<=2*(K*n)):K^6*m<=n:=by
 refine No ?_ (show 0<2*K by have:=s.kP;bound)
 rw[←mul_assoc]
 exact((Nl _ s.T3).t h).t (mul_assoc ..).ge
end gE
namespace VY
variable(t:VY S f P n K p d A)(j:VY S f P n K p d R)
include j in
lemma A3(s:gE n C B p d K) y:K^6*#(R.X.filter (λx=>Q (R.lJ S f x-R.lJ S f y)=0))<=n:=s.Ty ((Nl _ j.L6).t (j.sup.CON _ 0))
include t j
end VY
end
section
variable{Γ:Finset (TL E F)}{W:Nat}
section
lemma sy x y:s0 (x,y)=s0 (y,x):=norm_sub_rev ..
namespace VY
variable{x y:Complex}(s:VY S f P n K p d R)
include s
lemma tpl(F:f.Ag P)(a:x∈R.X)(c:y∈P) (b:S.i0 R.b4 (f.m y))(i:A.rk S f (s0 (x,y))≠0) (o:(x,y)∉A.DR S f P R):R.l3 S<=A.l3 S:=by
 by_contra! h
 let e:R.e3 S f _=0:=by
  by_contra g
  exact h.ne ((let d:=s0 (x,y);(A.XE S f d).1 (fE.1 (rA.qe i)).1).s.t ((R.XE ..).1 g))
 rw[TL.EE F (s.sub a) c (s.i0 _ a) b] at e
 apply o
 rw[TL.DR,if_pos h]
 exact Fm.2 ⟨Fp.2 ⟨a,c⟩,e⟩
lemma saf(F:f.Ag P)(b:x∈R.X)(c:y∈P)(e:S.i0 A.b4 (f.m y)) (h:S.b8 R.b4 A.b4)(t:A.rk S f (s0 (x,y))≠0) (o:(x,y)∉A.DR S f P R):A.r9 S f x:=by
 have a:=h.h4 (s.i0 _ b)
 refine⟨a,?_⟩
 rw[TL.DR,if_neg (not_lt.2 (show R.l3 S<=A.l3 S from h.le))] at o
 split at o
 ·have g:=rA.qe t
  rw[TL.EE F (s.sub b) c a e] at g
  exact(o (Fm.2 ⟨Fp.2 ⟨b,c⟩,g⟩)).elim
 exact of_not_not λi=>o (Fp.2 ⟨Fm.2 ⟨b,i⟩,c⟩)
end VY
structure Dat(S:SG E F)(f:cH E)(P:Finset Complex)(D:Finset Real) (n C B p d K:Nat):Prop where
 uP:SP P D n C
 Dg:gE n C B p d K
 add:Lb.AB.{0} P n C B
 I3:Lb.IB.{0,0,0} P D n C B
 Ag:f.Ag P
def c7(Γ:Finset (TL E F)):=Γ.biUnion TL.X
structure Cv(S:SG E F)(f:cH E)(P:Finset Complex) (n K p d W:Nat)(Γ:Finset (TL E F)):Prop where
 vM:∀R∈Γ,VY S f P n K p d R
 card:#Γ<=K
 RZ:W*#(P \ c7 Γ)<=n
namespace Dat
variable(h:Dat S f P D n C B p d K)
include h
omit [Fintype F] in
lemma card:#P=n:=h.uP.basic.s3
lemma cmp(a:VY S f P n K p d A)(b:VY S f P n K p d R):S.b8 A.b4 R.b4∨S.b8 R.b4 A.b4:=let k:=h.Dg;let m:=h.card;let r:=h.add;let s:=h.Ag;let t:=a;let u:=b;by
 apply SG.COM
 rintro⟨a,b,g,⟨q,j⟩|⟨l,o,j⟩⟩
 ·have e:n<=2*K*#A.X:=by have:=t.d1;rw[mul_assoc];omega
  have i:n<=2*K*#R.X:=by have:=u.d1;rw[mul_assoc];omega
  apply k.nfl (a:=a∘A.lJ S f) (b:=b∘R.lJ S f) (g:=g∘f.L4) m r t.sub u.sub e i (q.imp t.cQ u.cQ)
  intro x e y i
  simp only[Fa,s _ (t.sub e) _ (u.sub i)]
  exact j _ _ (t.i0 _ e) (u.i0 _ i)
 apply k.npr (g:=g∘f.L4) m r t.sub u.sub t.d1 u.d1 (t.cQ l) (u.cQ o)
 intro x e y i
 simp only[Fa,s _ (t.sub e) _ (u.sub i)]
 exact j _ _ (t.i0 _ e) (u.i0 _ i)
lemma u0(a:VY S f P n K p d A)(b:VY S f P n K p d R) (e:A.l3 S<=R.l3 S):S.b8 A.b4 R.b4:=SG.u0 (h.cmp a b) e
end Dat
end
section
lemma Ys{α β}[DecidableEq β]{I}{u:α->Finset β} (H:#I<=K)(h:0<K)(w:W<=K) (U:∀i∈I,K^6*#(u i)<=M):W*#(I.biUnion u)<=M:=by
 apply No _ h
 have e:K*W<=K^6:=(Nm _ w).t ((sq K).ge.t (NL h (by simp)))
 calc _<=K^6*∑i∈I,#(u i):=by rw[←mul_assoc];exact NM e fB
  _<=∑ _i∈I,M:=by rw[fm];exact Fs U
  _<=K*M:=by rw[FN,smul_eq_mul];exact Nl _ H
namespace TL
def jc(A:TL E F) S f P Γ:=((P \ c7 Γ)×ˢ P)∪Γ.biUnion (A.DR S f P)
def uD(A:TL E F)(S:SG E F)(f:cH E)(P:Finset Complex)(Γ:Finset (TL E F)):=A.jc S f P Γ∪(A.jc S f P Γ).image Pr
lemma w2{x y}(a:x∈P)(c:y∈P) (e:(x,y)∉A.jc S f P Γ):∃R∈Γ,x∈R.X∧(x,y)∉A.DR S f P R:=by
 let h:=of_not_not λh=>e (fU.2 (Or.inl (Fp.2 ⟨mem_sdiff.2 ⟨a,h⟩,c⟩)))
 let⟨R,b,a⟩:=Fb.1 h
 exact⟨R,b,a,λh=>e (fU.2 (Or.inr (Fb.2 ⟨R,b,h⟩)))⟩
end TL
namespace Dat
variable(h:Dat S f P D n C B p d K)(I:Cv S f P n K p d W Γ) (V:VY S f P n K p d A)
include h I V
lemma rjc(w:W<=K):W*#(A.jc S f P Γ)<=2*n^2:=by
 let G:=Ys I.card h.Dg.kP w λR a=>(let g:=I.vM R a;let j:=h.Dg;let k:=h.I3;let l:=h.Ag;let m:=h.card;let r:=h.cmp V (I.vM R a);show K^6*#(A.DR S f P R)<=n^2 by
   rw[TL.DR,sq]
   split
   ·have b:=bY (Ff (λi=>Q (R.lJ S f i.1-R.lJ S f i.2)=0)
      (R.X×ˢ P)) (M:=K^6) (H:=n) (by
     intro y c
     refine le_trans (Nm _ (Fc ?_)) (g.A3 j y)
     intro x a
     exact Fm.2 ⟨(Fm.1 a).1,(Fm.1 (Fm.1 a).2).2⟩)
    rwa[m] at b
   rename_i e
   have h:=SG.u0 r.symm (le_of_not_gt e)
   split
   ·rename_i q
    refine le_trans (bY (Ff ..) (H:=n) ?_) (by rw[m])
    intro y _
    refine le_trans (Nm _ (Fc ?_)) (let u:=g;by
     let g (x:Complex):=Q (A.lJ S f x-A.lJ S f y)
     let e (t:F)(j:t∈A.gd.AH):R.q*#(R.X.filter (λx=>g x=t))<=2*(K*n):=by
      refine le_trans (Nm _ (Fc ?_))
       ((u.sup.LH (λx=>Q (diag (S.ri R.b4 A.b4) (S.sH R.b4 A.b4) x-(A.lJ S f y))=t) (rA.diag_card h.uV ((fE.1 j).1) (λ_ c=>(Fm.1 c).2))))
      intro x a
      let⟨a,G⟩:=Fm.1 a
      refine Fm.2 ⟨a,?_⟩
      change Q (diag _ _ (S.r2 R.b4 (f.m x))-A.lJ S f y)=t
      rw[←h.gq (u.i0 _ a)]
      exact G
     have c:=ug g e
     apply j.Ty
     refine No ?_ A.gd.pos
     rw[←mul_assoc,mul_comm A.gd.s3 p]
     exact((Nl _ (by
      rw[V.pow,u.pow] at q⊢
      rw[←pow_succ']
      apply NL j.pps
      exact lt_of_not_ge (λe=>q.ng (NL j.pps e)):p*A.q<=R.q)).t c).t
      (Nl _ A.gd.pZ))
    intro x a
    exact Fm.2 ⟨(Fm.1 a).1,(Fm.1 (Fm.1 a).2).2⟩
   rename_i q
   rw[FC,m,←mul_assoc]
   exact Nl _ (V.Hn g j k l h (le_of_not_gt q)))
 rw[TL.jc]
 refine le_trans (Nm _ (FU ..)) ?_
 rw[mul_add,FC,h.card,←mul_assoc,two_mul]
 exact Na ((Nl _ I.RZ).t (sq n).ge) G
lemma A7{x y}(b:x∈P)(c:y∈P) (t:A.rk S f (s0 (x,y))≠0)(o:(x,y)∉A.uD S f P Γ):A.r9 S f x∧A.r9 S f y:=by
 let⟨R,j,b,g⟩:=TL.w2 b c (show(x,y)∉A.jc S f P Γ from λe=>o (fU.2 (Or.inl e)))
 let⟨T,i,c,a⟩:=TL.w2 c ((I.vM R j).sub b) (show(y,x)∉A.jc S f P Γ from λe=>o (fU.2 (Or.inr (Fi.2 ⟨(y,x),e,rfl⟩))))
 let k:=I.vM R j;let m:=I.vM T i;let r:=t;let u:=g;let v:=a;have j:A.rk S f (s0 (y,x))≠0:=by rwa[sy]
 have o:R.l3 S<=A.l3 S∧T.l3 S<=A.l3 S:=by
  rcases h.cmp k m with e|e
  ·have g:=m.tpl h.Ag c (k.sub b) (e.h4 (k.i0 _ b)) j v
   exact⟨e.le.trans g,g⟩
  have g:=k.tpl h.Ag b (m.sub c) (e.h4 (m.i0 _ c)) r u
  exact⟨g,e.le.trans g⟩
 have q:=h.u0 k V o.1
 have s:=h.u0 m V o.2
 exact⟨k.saf h.Ag b (m.sub c) (s.h4 (m.i0 _ c)) q r u,m.saf h.Ag c (k.sub b) (q.h4 (k.i0 _ b)) s j v⟩
end Dat
end
section
structure PV(S:SG E F)(f:cH E)(P:Finset Complex)(A:TL E F) (X:Finset Complex):Prop where
 O9:ringChar F≠2
 Ag:f.Ag P
 sub:X⊆P
 M1:∀x∈X,A.r9 S f x
def PV.P4(e:PV S f P A X):Sign.Pl where
 F:=A.gd.L
 O9:=by rw[ringChar.eq _ (ringChar F)];exact e.O9
 c:=A.gd.coeff
 dH:=A.gd.Zf
 X:=X
 V:=A.c8 S f
 R:=A.rk S f
 eval:=λ_ x _ y=>TL.Iq e.Ag (e.sub x) (e.sub y) (e.M1 _ x) (e.M1 _ y)
namespace Dat
variable(h:Dat S f P D n C B p d K)(s:Cv S f P n K p d W Γ) (j:VY S f P n K p d A)(e:PV S f P A X)
include h s j
def R8(t:JT):JT:=((t.1.2,t.2),t.1.1)
lemma wv(u:W<=K):W*#(Sign.n1 P e.P4)<=8*n^3:=by
 let G:=A.uD S f P Γ×ˢ P
 let g:Sign.n1 P e.P4⊆G∪G.image R8:=by
  rintro⟨⟨x,y⟩,z⟩ b
  let⟨b,T⟩:=Fm.1 b
  let⟨i,c,Z⟩:=Sign.TP.1 (Sign.trs _ b)
  by_cases a:(x,y)∈A.uD S f P Γ
  ·exact fU.2 (Or.inl (Fp.2 ⟨a,Z⟩))
  by_cases t:(z,x)∈A.uD S f P Γ
  ·exact fU.2 (Or.inr (Fi.2 ⟨((z,x),y),Fp.2 ⟨t,c⟩,rfl⟩))
  exact((let d:=((x,y),z).1.1;let k:=((x,y),z).1.2;let m:=((x,y),z).2;let p:=c;let r:=a;(by
   let _:DecidableEq A.gd.L:=λa b=>Cp (a=b)
   simp only[Sign.Zk,Sign.hK,Sign.Em,S2,PV.P4]
   change 0<=Sign.s9 A.gd.coeff _ (A.rk S f (s0 (m,d))) (A.rk S f (s0 (m,k)))
   unfold Sign.s9
   split
   ·exact le_rfl
   rename_i c
   push Not at c
   obtain⟨l,o⟩:=h.A7 s j i p c.1 r
   obtain⟨q,_⟩:=h.A7 s j Z i c.2.1 t
   rw[sy m d,sy m k,TL.Iq e.Ag i p l o,TL.Iq e.Ag i Z l q,TL.Iq e.Ag p Z o q,Sign.Bz A.gd.Zf]
   split<;>norm_num:0<=Sign.Zk e.P4 _)).not_gt T).elim
 let hc:W*#G<=4*n^3:=by
  rw[show G=_×ˢ P from rfl,FC,h.card,←mul_assoc]
  exact(Nl _ (by
   have a:=h.rjc s j u
   rw[TL.uD]
   refine le_trans (Nm _ (FU ..)) ?_
   apply le_trans (Nm _ (NA fl _))
   rw[mul_add]
   omega:W*#(A.uD S f P Γ)<=4*n^2)).t (by ring_nf;exact le_rfl)
 let a:=((Fc g).t (FU ..)).t (NA fl _)
 apply le_trans (Nm _ a)
 rw[mul_add]
 omega
end Dat
end
end
section
def TL.zU(A:TL E F)(S:SG E F)(f:cH E)(P:Finset Complex):=P.filter (λx=>S.i0 A.b4 (f.m x))
def Vg(S:SG E F)(f:cH E)(D:Finset ℝ) s:=D.filter λt=>S.v (f.L4 t)=s
def Rh(S:SG E F) f D n s:=n<=24*#(Vg S f D s)
namespace Dat
variable(h:Dat S f P D n C B p d K)(I:VY S f P n K p d A)
include h
omit [Fintype F] in
lemma wK s (e:J⊆X×ˢ P)(g:X⊆P) (c:∀i∈J,S.v (f.L4 (s0 i))=s):#J<=#X*(#(Vg S f D s)*3):=by
  rw[←one_mul #J]
  refine byf e ?_
  intro x b
  rw[one_mul]
  refine RD.lK (λy=>s0 (x,y)) ?_ ?_
  · intro y a
    let⟨a,j⟩:=Fm.1 a
    exact Fm.2 ⟨h.uP.basic.c5 _ (g b) _ a,c _ j⟩
  intro t _
  apply le_trans _ (h.uP.pA x t)
  apply Fc
  intro y a
  let⟨a,(e:s0 (x,y)=t)⟩:=Fm.1 a
  exact Fm.2 ⟨(Fm.1 a).1,(sy y x).t e⟩
omit [Fintype F] in
lemma Rch{L}(l:∀s∈L,Rh S f D n s):#L<=24*C:=by
  apply NO _ h.Dg.Zp
  let e:=Fs (s:=L) (λs j=>(l s j:n<=24*(D.filter _).card))
  unfold Vg at e
  rw[FN,smul_eq_mul,←fm,Fe _ _ _] at e
  rw[mul_assoc]
  exact e.t (Nm _ ((FF ..).t h.uP.s6))
include I
abbrev vW(u:Y⊆A.zU S f P):=show #A.X*#Y<=_ by
 let G:=(A.X×ˢ Y).filter (λi=>A.e3 S f (s0 i)≠0)
 let J:=(A.X×ˢ Y) \ G
 let o:K^6*#J<=#Y*n:=by
  refine bY fS ?_
  intro y g
  let⟨j,e⟩:=Fm.1 (u g)
  refine le_trans (Nm _ (Fc ?_)) (I.A3 h.Dg y)
  intro x a
  let⟨a,c⟩:=Fm.1 a
  let⟨s,T⟩:=mem_sdiff.1 c
  refine Fm.2 ⟨a,?_⟩
  rw[←TL.EE h.Ag (I.sub a) j (I.i0 _ a) e]
  exact of_not_not λb=>T (Fm.2 ⟨s,b⟩)
 let l:=h.Dg.kP
 let q:2*K<=K^6:=calc _<=K*K:=Nl _ (by have:=h.Dg.rg;omega)
  _<=_:=by rw[←sq];exact NL l (by simp)
 let v:2*#J<=#A.X*#Y:=by
  refine No ?_ l
  calc _=2*K*#J:=by ring
   _<=#Y*n:=(Nl _ q).t o
   _<=#Y*(K*#A.X):=Nm _ I.d1
   _=_:=by ring
 let w:#A.X*#Y<=#J+#G:=by
  rw[←FC];exact fA
 change _<=2*#G
 omega
end Dat
end
section
variable{G:Finset (TL E F)}{W:Nat}
section
def group C d:=2*(24*C*(d+1))
def Xn C d:=2*group C d
def uo C d:=4+Xn C d+216*Sign.cT C (Xn C d)
def h0(S:SG E F)(f:cH E)(D:Finset Real)(n:Nat)(G:Finset (TL E F)):=G.filter (λR=>Rh S f D n (R.l3 S))
omit [Fintype F] in
lemma Wj{α:Type*}[DecidableEq α](g:TL E F->α)(o:0<n) (e:n<=M*#(c7 G))(l:#(G.image g)<=L):∃A∈G,n<=M*L*#(c7 (G.filter (λR=>g R=g A))):=by
 have i:G.Nonempty:=by
  by_contra! h
  simp[c7,h] at e
  omega
 let V (t:α):=c7 (G.filter (λR=>g R=t))
 have T:c7 G⊆(G.image g).biUnion V:=by
  intro x a
  obtain⟨R,b,a⟩:=Fb.1 a
  exact Fb.2 ⟨g R,FM _ b,Fb.2 ⟨R,Fm.2 ⟨b,rfl⟩,a⟩⟩
 obtain⟨t,j,S⟩:=RD.Sg (i.image g) (e.t (Nm _ ((Fc T).t fB)))
 obtain⟨A,c,rfl⟩:=Fi.1 j
 exact⟨A,c,S.t (Nl _ (Nm _ l))⟩
namespace Dat
variable(h:Dat S f P D n C B p d K)(Q:Cv S f P n K p d W G)
include h Q
lemma sbs(u:4<=W):n<=2*#(c7 (h0 S f D n G)):=by
 let Y:=G.filter (λR=>¬Rh S f D n (R.l3 S))
 let j:4*#(c7 Y)<=n:=by
  rcases Y.eN with y|y
  ·simp[y,c7]
  let⟨A,g,b⟩:=fe Y (λR=>R.l3 S) y
  let⟨g,T⟩:=Fm.1 g
  let J:c7 Y⊆A.zU S f P:=by
   intro x a
   let⟨R,c,a⟩:=Fb.1 a
   have K:=Q.vM R (Fm.1 c).1
   exact Fm.2 ⟨K.sub a,(h.u0 K (Q.vM A g) (b _ c)).h4 (K.i0 _ a)⟩
  exact(Nm _ (Fc J)).t (le_of_not_ge (λe=>T (let d:=Q.vM A g;let k:=e;by
    let Y:=A.zU S f P
    have e:=h.vW d (Subset.refl Y)
    have J:=h.wK (A.l3 S) ((Ff _ (A.X×ˢ Y)).t (fp (Subset.refl A.X) (Ff ..))) d.sub
     (λi hi=>(A.XE _ _ _).1 (Fm.1 hi).2)
    apply No _ (fC.2 (d.rg h.Dg.Zp))
    calc _<=#A.X*(4*#Y):=Nm _ k
     _=4*(#A.X*#Y):=by ring
     _<=4*(2*(#A.X*(#(Vg S f D (A.l3 S))*3))):=Nm _ (e.t (Nm _ J))
     _=#A.X*(24*#(Vg S f D (A.l3 S))):=by ring)))
 let L:c7 G⊆c7 (h0 S f D n G)∪c7 Y:=by
  intro x a
  obtain⟨R,c,a⟩:=Fb.1 a
  apply fU.2
  by_cases e:Rh S f D n (R.l3 S)
  ·exact Or.inl (Fb.2 ⟨R,Fm.2 ⟨c,e⟩,a⟩)
  exact Or.inr (Fb.2 ⟨R,Fm.2 ⟨c,e⟩,a⟩)
 let e:=(Fc L).t (FU ..)
 let J:=(Nl _ u).t Q.RZ
 have i:=fA (s:=P) (t:=c7 G)
 rw[h.card] at i
 omega
lemma choose(j:4<=W):∃A∈G,∃I⊆G,n<=group C d*#(c7 I)∧∀R∈I,R.l3 S=A.l3 S∧R.deg=A.deg:=by
 let Y:=h0 S f D n G
 let g (R:TL E F):=(R.l3 S,R.deg)
 let L:=Y.image (λR=>R.l3 S)
 have l:#L<=24*C:=by
  apply h.Rch
  intro t c
  obtain⟨R,a,rfl⟩:=Fi.1 c
  exact(Fm.1 a).2
 have e:Y.image g⊆L×ˢ range (d+1):=by
  intro i T
  obtain⟨R,a,rfl⟩:=Fi.1 T
  exact Fp.2 ⟨FM _ a,FR.2 (Nu (Q.vM _ (Fm.1 a).1).deg)⟩
 have s:#(Y.image g)<=24*C*(d+1):=by
  apply le_trans (Fc e)
  rw[FC,cr]
  exact Nl _ l
 let⟨A,b,J⟩:=Wj g h.Dg.Zp (h.sbs Q j) s
 refine⟨A,(Fm.1 b).1,Y.filter _,(Ff ..).t (Ff ..),J,?_⟩
 exact λ_ a=>Prod.mk.inj (Fm.1 a).2
end Dat
end
section
def kc(A:TL E F) S f(I:Finset (TL E F)):=(c7 I).filter (λx=>A.on S f x)
namespace Dat
variable(h:Dat S f P D n C B p d K)(j:Cv S f P n K p d W G) (Q:VY S f P n K p d A){I:Finset (TL E F)}(q:I⊆G) (V:∀R∈I,R.l3 S=A.l3 S∧R.deg=A.deg)
include h j Q q V
lemma DNS(u:W<=K)(c:Xn C d<=W)(g:n<=group C d*#(c7 I)):n<=Xn C d*#(kc A S f I):=by
 let L (R:TL E F):=R.X.filter (λx=>¬A.on S f x)
 let T:W*#(I.biUnion L)<=n:=by
  refine Ys ((Fc q).t j.card) h.Dg.kP u ?_
  intro R a
  have t:=j.vM R (q a)
  apply Q.Hn t h.Dg h.I3 h.Ag (h.u0 t Q (V _ a).1.le)
  rw[t.pow,Q.pow,(V _ a).2]
 have s:c7 I⊆kc A S f I∪I.biUnion L:=by
  intro x b
  apply fU.2
  by_cases J:A.on S f x
  ·exact Or.inl (Fm.2 ⟨b,J⟩)
  obtain⟨R,a,b⟩:=Fb.1 b
  exact Or.inr (Fb.2 ⟨R,a,Fm.2 ⟨b,J⟩⟩)
 have i:=g.t (Nm _ ((Fc s).t (FU ..)))
 have e:=(Nl _ c).t T
 rw[mul_add] at i
 rw[Xn,mul_assoc] at e⊢
 omega
lemma sX:Ck (kc A S f I) (A.c8 S f) (A.q^2) (K^2*n):=by
 intro z
 let L (R:TL E F):=R.X.filter (λx=>A.lJ S f x=A.gd.p3 z)
 let u:(kc A S f I).filter (λx=>A.c8 S f x=z)⊆I.biUnion L:=by
  intro x a
  let⟨a,Z⟩:=Fm.1 a
  let⟨a,e⟩:=Fm.1 a
  let⟨R,b,a⟩:=Fb.1 a
  refine Fb.2 ⟨R,b,Fm.2 ⟨a,?_⟩⟩
  rw[←Z]
  exact(rA.pb e).s
 let C (R)(b:R∈I):A.q^2*#(L R)<=K*n:=by
  have v:=j.vM R (q b)
  have l:=h.u0 v Q (V R b).1.le
  let i:A.q=R.q:=by rw[v.pow,Q.pow,(V _ b).2]
  let g:=Ep v.sup.bound λ_ a _ y=>l.inj (V R b).1.ge (v.i0 _ a) (v.i0 _ y)
  rw[i]
  exact g _
 let c:=Fs C
 rw[←fm,FN,smul_eq_mul] at c
 refine((Nm _ ((Fc u).t fB)).t c).t ?_
 rw[sq,mul_assoc]
 exact Nl _ ((Fc q).t j.card)
end Dat
end
section
def ET(S:SG E F) f P n K p d W:=∀Y⊆P,n<=W*#Y->∃R,VY S f Y n K p d R
omit [Fintype F] in
lemma ET.I2(h:ET S f P n K p d W)(l:0<n)(y:Y⊆P):∃I:Finset (TL E F),(∀R∈I,VY S f P n K p d R)∧#I*n<=K*#Y∧W*#(Y \ c7 I)<=n:=by
 induction Y using iE with
 |_ Y ih=>
  by_cases m:n<=W*#Y
  ·let⟨R,c⟩:=h Y y m
   let e:=c.rg l
   let j:Y \ R.X⊂Y:=by
    refine⟨fS,?_⟩
    let⟨x,a⟩:=e
    exact λu=>(mem_sdiff.1 (u (c.sub a))).2 a
   let⟨I,H,g,u⟩:=ih _ j (fS.t y)
   refine⟨insert R I,?_,?_,?_⟩
   ·intro A b
    rcases fN.1 b with rfl|b
    ·exact{c with sub:=c.sub.t y}
    exact H _ b
   ·have o:=Na g c.d1
    rw[←mul_add,fa c.sub] at o
    apply le_trans (Nl _ (cL ..))
    rwa[add_mul,one_mul]
   apply le_trans _ u
   refine Nm _ (Fc ?_)
   intro x a
   let⟨a,e⟩:=mem_sdiff.1 a
   refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨a,λi=>e (Fb.2 ⟨R,mI ..,i⟩)⟩,?_⟩
   intro i
   let⟨A,b,a⟩:=Fb.1 i
   exact e (Fb.2 ⟨A,fO b,a⟩)
  exact⟨∅,by simp,by simp,by simpa[c7] using(le_of_not_ge m)⟩
lemma chn{α β:Type}{d e}{Z}{v} (h:@Ck α β d Z v K n):@Ck α β e Z v K n:=by rwa[Subsingleton.elim e d]
namespace Dat
variable(h:Dat S f P D n C B p d K)
include h
lemma t7(u:uo C d<=K)(o:ringChar F≠2) (l:ET S f P n K p d (uo C d)):Sign.HG P n C (Xn C d) (K^2) d p:=by
 let⟨I,i⟩:∃I,Cv S f P n K p d (uo C d) I:=by
  obtain⟨I,T,a,u⟩:=l.I2 h.Dg.Zp (Subset.refl P)
  rw[h.card] at a
  exact⟨I,T,NO a h.Dg.Zp,u⟩
 let⟨A,c,U,t,s,a⟩:=h.choose i (by unfold uo;omega)
 let J:=i.vM A c
 let k:=J;let m:=a;let e:PV S f P A (kc A S f U):=by
  refine⟨o,h.Ag,?_,?_⟩
  ·intro x a
   let⟨R,b,a⟩:=Fb.1 (Fm.1 a).1
   exact(i.vM R (t b)).sub a
  intro x a
  let⟨a,c⟩:=Fm.1 a
  let⟨R,b,a⟩:=Fb.1 a
  let J:=i.vM R (t b)
  exact⟨(h.u0 J k (m R b).1.le).h4 (J.i0 _ a),c⟩
 let g:=h.DNS i J t a u (by unfold uo;omega) s
 let L:=h.sX i J t a
 have b:e.P4.q=A.q:=A.gd.Xq.s
 refine⟨e.P4,⟨e.sub,g,?_,?_⟩,A.deg,J.pos,J.deg,b.t J.pow⟩
 ·rw[Sign.Pl.g0,b]
  exact chn L
 let j:=h.wv i J e u
 refine No ?_ (show 0<8 by simp)
 rw[←mul_assoc]
 apply le_trans _ j
 exact Nl _ (by unfold uo;omega)
end Dat
end
end
end
section
open Filter
open NY.Sign (Wn BD step pT Hw)
variable{s b:Nat}
def pB C K:=Ef K+30*((Ef K)^6)^13+2*(2*K^7)^3+2*TO C (Ef K)*K+4*K^2+2*K*K^6+4*((K^7)^18+1)*K^2+1
lemma zY C b:∀ᶠ s in FT,pB C (s^b)<=2^s:=by
 apply Sign.Py
 let K:=RD.P2.pow b RD.P2.id
 let t:=RD.P2.c2 2
 let F:=RD.P2.c2 4
 let L:=t.mul (RD.P2.pow 2 (t.mul K))
 let h:=(RD.P2.c2 30).mul (RD.P2.pow 13 (RD.P2.pow 6 L))
 let a:=t.mul (RD.P2.pow 3 (t.mul (RD.P2.pow 7 K)))
 let c:=(t.mul ((RD.P2.c2 (27*C)).mul (RD.P2.pow 26 L))).mul K
 let e:=F.mul (RD.P2.pow 2 K)
 let f:=(t.mul K).mul (RD.P2.pow 6 K)
 exact((((((L.add h).add a).add c).add e).add f).add ((F.mul ((RD.P2.pow 18 (RD.P2.pow 7 K)).add (RD.P2.c2 1))).mul (RD.P2.pow 2 K))).add (RD.P2.c2 1)
lemma zG(w:Wn n s)(P:BD s p)(a:2*(1+d*4*13)<s) (h:pB C K<=2^s)(l:1000000+B+C<=K)(e:gS n<=K):gE n C B p d K:=by
 have c:=h.t w.erl
 have u:=h.t P.ply
 unfold pB at c u
 have i:K<=Ef K:=by
  unfold Ef
  have:=NS (by decide:2≠0) (2*K)
  omega
 have f:=NS (by decide:7≠0) K
 have g:gS (gS n)<=K:=(Sign.LN (ts (tG 2 w.Zp.ne'))).t e
 exact⟨by omega,by omega,⟨by omega,by omega,by omega,by omega,by omega⟩,⟨by omega,by omega,by omega,by omega,by omega⟩,(let b:=a;by
   have a:=w.rg
   have l:30<=p:=le_trans (by omega:30<=s) ((Nf (n:=s)).le.trans P.ply)
   calc _<=p*((p^d)^2*(p^d)^2)^13:=Nl _ l
    _=p^(1+d*4*13):=by rw[pow_add,pow_one,←pow_mul];ring
    _<=n:=P.P9 w b),by omega,by omega,by omega,by omega⟩
lemma Yy(p:SP P D n C)(h:Lb.SJ P n B):Lb.AB.{0} P n C B:=by
 intro T t G g a b π J e f c
 exact Lb.aQ p h t e f c
lemma qk(H:0<C) d b (i:9<=b):∀ᶠ n in FT,∀(P:Finset Complex)(D:Finset Real),SP P D n C->DG.Gn P->∃p,BD (step n) p∧∀{E F:Type}[Field E][Field F][Fintype F](S:SG E F)(f:cH E),ringChar F≠2->f.Ag P->∃Y⊆P,n<=uo C d*#Y∧∀R,¬VY S f Y n (step n^b) p d R:=by
 let⟨B,g⟩:=Lb.IZ H
 filter_upwards[g,(by
  filter_upwards[Hw,pT.e (zY C b),pT.e (FE (2*(1+d*4*13))),pT.e (Fg (1000000+B+C+uo C d))] with n w c a l
  have f:=l.t (NS (by omega:b≠0) _)
  exact⟨by omega,λ_ j=>zG w j a c (by omega) (w.uw.t (NL w.pos i))⟩:∀ᶠ n in FT,uo C d<=step n^b/\∀p,BD (step n) p->gE n C B p d (step n^b)),Sign.yV H (Xn C d) d (b*2) (by omega)] with n l s o
 intro P D j G
 let⟨p,c,e⟩:=o P D j G
 refine⟨p,c,?_⟩
 intro E F _ _ _ S f a q
 let t:=l _ _ j G
 let u:Dat S f P D n C B p d (step n^b):=⟨j,s.2 p c,Yy j t,Sign.Qf j t,q⟩
 by_contra! h
 rw[pow_mul] at e
 exact e (u.t7 s.1 a h)
end
end
end NY.Ph
end
section
open Finset WithZero
open scoped Classical
namespace NY.SH
open NY.RD (Pt Q det lK Sg)
open NY.Ph NY.Sw NY.Sw.oo
variable{E F:Type}[Field E][Field F]{S:SG E F}{f:cH E} {X Y U V P:Finset Complex}{n C B T K M N L H d p r k m Z W:Nat} {D:Finset Real}{J J':Finset P1}
section
structure Gr(P:Finset Complex)(D:Finset Real)(n C B Z W:Nat):Prop where
 uP:SP P D n C
 add:Lb.AB.{0} P n C B
 I3:Lb.IB.{0,0,0} P D n C B
 rg:1000000<=Z
 c4:C<=Z
 uT:B<=Z
 log:gS (gS n)<=Z
 wN:30*((2*W)^6)^13<=n
 sX:Z<=W
lemma ud(h:2<=K){a b}(e:a<b):2*K^a<=K^b:=(Nl _ h).t ((pow_succ' K a).ge.t (NL (by omega) e))
lemma p4(h:1<=K){a b}(e:a<=b):K^a<=K^b:=NL h e
lemma gw{a}(e:0<a):K<=K^a:=NS e.ne' K
namespace Gr
variable(h:Gr P D n C B Z W)
include h
lemma card:#P=n:=h.uP.basic.s3
lemma T4:2<=Z:=(by decide:2<=1000000).t h.rg
lemma l6:2*W<=n:=((gw (by decide:0<6)).t (gw (by decide:0<13))).t (le_trans (Nt _ (by decide:0<30)) h.wN)
lemma oO:W<=n:=by have:=h.l6;omega
lemma pos:0<n:=by have:=h.T4.t (h.sX.t h.oO);omega
lemma range(z:Z<=T)(hw:T<=W):Lb.gM C B (2*T) n:=⟨h.rg.t (by omega),h.c4.t (by omega),h.uT.t (by omega),h.log.t (by omega),(Nm _ (Np (Np (by omega) _) _)).t h.wN⟩
lemma rG(z:Z<=T):TO C (2*T)<=T^30:=by
 let b:=h.rg.t z
 calc _=(27*2^26)*C*T^26:=by unfold TO;ring
  _<=T^2*T*T^26:=Nl _ (NM (le_trans (by decide:27*2^26<=(1000000:Nat)^2) (Np b _)) (h.c4.t z))
  _=T^29:=by ring
  _<=_:=p4 (by omega) (by simp)
lemma F8{G:Type}[AddCommGroup G]{a b:Complex->G}{φ:Real->G} (z:Z<=T)(u:T<=W)(l:J⊆P×ˢ P)(e:n^2<=T*#J) (A:∀i∈J,a i.1+b i.2=φ (s0 i)):∃U⊆J,n^2<=T^30*#U∧∃x y,∀i∈U,a i.1=x∧b i.2=y:=by
 obtain⟨g,c⟩:=A6 h.card l e (by have:=h.l6;omega) (le_refl (2*T))
 obtain⟨U,t,j,S⟩:=h.add _ (h.range z u) G a b φ _ g (λi hi=>A i (mem_sdiff.1 hi).1) c
 exact⟨U,t.t fS,j.t (Nl _ (h.rG z)),S⟩
end Gr
end
section
variable {v : Valuation E ℤᵐ⁰} {u w : ℂ → E}
lemma Et{α}{A:Finset α} P Q[DecidablePred P][DecidablePred Q] (h:∀i∈A,P i∨Q i):#A<=2*#(A.filter P)∨#A<=2*#(A.filter Q):=by
 classical
 let a:A⊆A.filter P∪A.filter Q:=λi hi=>fU.2 ((h i hi).imp (λe=>Fm.2 ⟨hi,e⟩) λe=>Fm.2 ⟨hi,e⟩)
 have:=(Fc a).t (FU ..)
 omega
lemma kT{α β}[DecidableEq α][LinearOrder β]{A:Finset (α×α)} (s:∀i∈A,i.swap∈A)(f:α->β):#A<=2*#(A.filter (λi=>f i.2<=f i.1)):=by
 rcases Et _ _ (λi (_:i∈A)=>le_total (f i.2) (f i.1)) with h|h
 ·exact h
 refine h.t (Nm _ (Fl Pr ?_ PI.injOn))
 intro i H
 exact Fm.2 ⟨s i (Fm.1 H).1,(Fm.1 H).2⟩
def val (v : Valuation E ℤᵐ⁰) (u : ℂ → E) (i : P1) := v (u i.1-u i.2)
lemma vy v (u:ℂ->E) x y:val v u (x,y)=val v u (y,x):=by
  change v (_-_)=v (_-_)
  rw[←v.map_neg,neg_sub]
def Jh v (u:ℂ->E)(J:Finset P1) z:=J.filter (λi=>val v u (i.1,z)<=val v u i)
structure F1(f:cH E)(P:Finset Complex):Prop where
 ok:f.Ag P
 fst:SI (λx=>(f.m x).1) (P:Set Complex)
 snd:SI (λx=>(f.m x).2) (P:Set Complex)
 gen:∀x∈P,∀y∈P,∀z∈P,x≠y->x≠z->y≠z->det (f.m y-f.m x) (f.m z-f.m x)≠0
def f0(f:cH E) x:=(f.m x).1
def s4(f:cH E) x:=(f.m x).2
def a3 (v : Valuation E ℤᵐ⁰) (u : ℂ → E) (i : P1) : ℤ := (val v u i).log
def Va (f : cH E) (v : Valuation E ℤᵐ⁰) (t : ℝ) : ℤ := (v (f.L4 t)).log
lemma Vr v {i:P1}(hi:i∈P.offDiag) (j:SI u (P:Set ℂ)):val v u i≠0:=(v.pos_iff.2 (sub_ne_zero.2 λh=>(Fo.1 hi).2.2 (j (Fo.1 hi).1 (Fo.1 hi).2.1 h))).ne'
lemma F1.sum(h:F1 f P) v {i:P1}(hi:i∈P.offDiag):a3 v (f0 f) i+a3 v (s4 f) i=Va f v (s0 i):=by
  rw[a3,a3,←WithZero.log_mul (Vr (u:=f0 f) v hi h.fst) (Vr (u:=s4 f) v hi h.snd)]
  let⟨x,y,_⟩:=Fo.1 hi
  rw[Va,show i=(i.1,i.2) from rfl,h.ok _ x _ y,Q,map_mul]
  rfl
lemma vC v (u:ℂ->E)(Q:#P=n)(g:0<n)
    (j:J⊆P×ˢ P)(c:n^2<=T*#J)(l:4<=T):∃U⊆J,n^2<=T^3*#U∧∃a:ℂ->ℤ,(∀i∈U,a3 v u i=a i.1)∨(∀i∈U,a3 v u i=a i.2):=by
  obtain⟨z,o⟩:∃z,n^2<=2*T^2*#(Jh v u J z):=by
   let d:=g;let b:=j;let f:=c
   obtain⟨z,hz,c⟩:=fe P (λz=>#(Jh v u J z))
     (fC.1 (Q.s ▸ d))
   let I:=RD.sJ J Pf
   let L:=I.filter (λe=>val v u e.2<=val v u e.1)
   have t:#J^2<=n*#I:=by
     refine(RD.cw J Pf).t (Nl _ ?_)
     rw[←Q]
     exact Fc (ft.2 (λ_ hi=>(Fp.1 (b hi)).1))
   have S:#I<=2*#L:=by
     apply kT _ (val v u)
     intro e h
     obtain⟨h,s⟩:=Fm.1 h
     obtain⟨hi,b⟩:=Fp.1 h
     exact Fm.2 ⟨Fp.2 ⟨b,hi⟩,s.s⟩
   have G:#L<=#P*#(Jh v u J z):=by
     refine lK (λe=>e.2.2) ?_ ?_
     · intro e h
       exact(Fp.1 (b (Fp.1 (Fm.1 (Fm.1 h).1).1).2)).2
     intro a K
     refine le_trans (Fl Pf ?_ ?_) (c _ K)
     · rintro⟨i,x,y⟩ h
       obtain⟨g,(hy:y=a)⟩:=Fm.1 h
       obtain⟨l,s⟩:=Fm.1 g
       obtain⟨o,(ht:i.1=x)⟩:=Fm.1 l
       exact Fm.2 ⟨(Fp.1 o).1,by rw[ht,←hy];exact s⟩
     intro i hi j b h
     obtain⟨hi,q⟩:=Fm.1 hi
     obtain⟨b,A⟩:=Fm.1 b
     have k:i.1.1=i.2.1:=(Fm.1 (Fm.1 hi).1).2
     have B:j.1.1=j.2.1:=(Fm.1 (Fm.1 b).1).2
     exact Pe h (Pe (k.s.t ((congrArg Pf h).t B)) (q.t A.s))
   rw[Q] at G
   refine⟨z,No ?_ (pow_pos d 2)⟩
   calc
     _<=(T*#J)^2:=by rw[←sq];exact Np f _
     _=T^2*#J^2:=mul_pow ..
     _<=T^2*(n*(2*(n*#(Jh v u J z)))):=Nm _
       (t.t (Nm _ (S.t (Nm _ G))))
     _=_:=by ring
  let L:=Jh v u J z
  let a (x:ℂ):=a3 v u (x,z)
  have e (i:P1)(hi:i∈L):a3 v u i=a i.1∨a3 v u i=a i.2:=(by
     rcases((mem_filter.mp hi).right).eq_or_lt with e|l
     ·exact Or.inl e.s
     right
     have e:=v.map_sub_eq_of_lt_left (show v (u i.1-u z)<v (u i.1-u i.2) from l)
     rw[sub_sub_sub_cancel_left] at e
     exact e.s.t (vy v u z i.2):val v u (i.1,i.2)=val v u (i.1,z)∨val v u (i.1,i.2)=val v u (i.2,z)).imp
      (congrArg WZ) (congrArg WZ)
  have b (m:ℕ)(h:#L<=2*m):n^2<=T^3*m:=calc
    _<=2*T^2*(2*m):=o.t (Nm _ h)
    _=4*(T^2*m):=by ring
    _<=T*(T^2*m):=Nl _ l
    _=_:=by ring
  rcases Et _ _ e with h|h
  ·exact⟨_,(Ff ..).t (Ff ..),b _ h,a,Or.inl λ_ hi=>(Fm.1 hi).2⟩
  exact⟨_,(Ff ..).t (Ff ..),b _ h,a,Or.inr λ_ hi=>(Fm.1 hi).2⟩
lemma Wb v (u:ℂ->E)(g:#P=n)(e:0<n) (j:J⊆P×ˢ P)(c:n^2<=T*#J)(t:4<=T):∃U⊆J,n^2<=T^3*#U∧∃a b:ℂ->ℤ,∀i∈U,a3 v u i=a i.1+b i.2:=by
  obtain⟨U,l,A,a,h|h⟩:=vC v u g e j c t
  ·exact⟨U,l,A,a,λ_=>0,λ_ hi=>by rw[h _ hi,add_zero]⟩
  exact⟨U,l,A,λ_=>0,a,λ_ hi=>by rw[h _ hi,zero_add]⟩
lemma Gr.f2(h:Gr P D n C B Z W)(Q:F1 f P) v (q:J⊆P.offDiag)(hd:n^2<=T*#J)(A:Z<=T)(hw:T^9<=W):∃U⊆J,n^2<=T^270*#U∧∃c:ℤ,∀i∈U,Va f v (s0 i)=c:=by
  have o:J⊆P×ˢ P:=λi hi=>Fp.2 ⟨(Fo.1 (q hi)).1,(Fo.1 (q hi)).2.1⟩
  have e:4<=T:=(by simp:4<=1000000).t (h.rg.t A)
  obtain⟨I,hi,t,a,b,O⟩:=Wb v (f0 f) h.card h.pos o hd e
  obtain⟨L,l,z,c,d,S⟩:=Wb v _ h.card h.pos (hi.t o) t (e.t (gw (by decide)))
  have g:∀i∈L,(a+c) i.1+(b+d) i.2=Va f v (s0 i):=by
    intro i j
    rw[←Q.sum v (q (hi (l j))),O _ (l j),S _ j,Pi.add_apply,Pi.add_apply]
    ring
  rw[←pow_mul] at z
  obtain⟨U,s,K,x,y,G⟩:=h.F8 (A.t (gw (by decide:0<9))) hw (l.t (hi.t o)) z g
  rw[←pow_mul,show 9*30=270 from rfl] at K
  refine⟨U,s.t (l.t hi),K,x+y,?_⟩
  intro i hi
  rw[←g i (s hi),(G i hi).1,(G i hi).2]
def Ze(J:Finset P1) x:=J.filter (λi=>i.1=x)
def eR(J:Finset P1)(P:Finset Complex) y:=P.filter (λx=>(x,y)∈J)
lemma pk(l:#P=n)(h:0<n)(j:J⊆P×ˢ P)(a:n^2<=T*#J):∃y∈P,n<=T*#(eR J P y):=by
 obtain⟨y,b,x⟩:=fe P (λy=>#(eR J P y)) (fC.1 (l.s ▸ h))
 have e:=bY j (M:=1) (H:=#(eR J P y)) λz c=>by rw[one_mul];exact x z c
 rw[l,one_mul] at e
 refine⟨y,b,No ?_ h⟩
 rw[←sq,mul_left_comm n T]
 exact a.t (Nm _ e)
lemma kL{α:Type*}(a:Complex->α)(A:#P=n)(g:0<n) (b:X⊆P)(j:J⊆X×ˢ P)(c:n^2<=T*#J){t:α} (e:∀i∈J,a i.1=t):∃U⊆X,n<=T*#U∧∀x∈U,a x=t:=by
 obtain⟨y,l,h⟩:=pk A g (j.t (fp b (Subset.refl _))) c
 exact⟨_,λx b=>(Fp.1 (j (Fm.1 b).2)).1,h,λx b=>e _ (Fm.1 b).2⟩
lemma ADD v{x y z}(b:u x≠u z)(c:u y≠u z) (h:a3 v u (y,z)<a3 v u (x,z)):a3 v u (x,y)=a3 v u (x,z):=by
  let a:=(WithZero.log_lt_log (v.pos_iff.2 (sub_ne_zero.2 c)).ne' (v.pos_iff.2 (sub_ne_zero.2 b)).ne').1 h
  let e:=v.map_sub_eq_of_lt_left a
  rw[sub_sub_sub_cancel_right] at e
  exact congrArg WZ e
lemma F1.B4(F:F1 f P){x y z}{c} (a:(x,z)∈P.offDiag)(b:(y,z)∈P.offDiag) (C:Va f v (s0 (x,z))=c)(g:Va f v (s0 (y,z))=c) (h:a3 v (f0 f) (y,z)<a3 v (f0 f) (x,z)):a3 v (f0 f) (x,z)+(c-a3 v (f0 f) (y,z))=Va f v (s0 (x,y)):=by
 let ne {i:P1}(hi:i∈P.offDiag){u:Complex->E}(A:SI u _):u i.1≠u i.2:=by
  let⟨hi,q,j⟩:=Fo.1 hi
  exact λe=>j (A hi q e)
 let s:=(F.sum v a).t C
 let o:=(F.sum v b).t g
 let l:a3 v (s4 f) (x,z)<a3 v (s4 f) (y,z):=by omega
 let A:(x,y)∈P.offDiag:=Fo.2 ⟨(Fo.1 a).1,(Fo.1 b).1,λe=>by grind⟩
 rw[←F.sum v A,ADD (x:=x) (y:=y) (u:=f0 f) (z:=z) v (ne a F.fst) (ne b F.fst) h,show a3 v (s4 f) (x,y)=a3 v (s4 f) (y,x) from congrArg WZ (vy ..),ADD (x:=y) (y:=x) (u:=s4 f) (z:=z) v (ne b F.snd) (ne a F.snd) l]
 omega
lemma Gw(p:#P=n)(g:2<=T)(j:J⊆P×ˢ P)(c:n^2<=T*#J):∃U⊆J,n^2<=T^2*#U∧∀i∈U,n<=T^2*#(Ze J i.1):=by
 let X:=J.filter (λi=>n<=2*T*#(Ze J i.1))
 let e:2*T*#(J \ X)<=#P*n:=by
  refine Aj Pf (λi hi=>(Fp.1 (j (mem_sdiff.1 hi).1)).1) ?_
  intro x _
  by_cases h:n<=2*T*#(Ze J x)
  ·let a:(J \ X).filter (λi=>i.1=x)=∅:=by
    grind
   simp[a]
  exact(Nm _ (Fc (ff _ fS))).t (le_of_not_ge h)
 let b:2*T<=T^2:=by rw[sq];exact Nl _ g
 refine⟨X,Ff ..,le_trans ?_ (Nl _ b),λ_ hi=>(Fm.1 hi).2.t (Nl _ b)⟩
 have C:=c.t (Nm _ (fA (t:=X)))
 rw[p,←sq,mul_assoc] at e
 rw[mul_add] at C
 rw[mul_assoc]
 omega
lemma yr(h:∀x∈X,n<=K*#(Ze J x))(a:n<=L*#X):n^2<=L*K*#(J.filter (λi=>i.1∈X)):=by
 let e:=Fs h
 unfold Ze at e
 rw[FN,smul_eq_mul,←fm,Fe _ _ Pf] at e
 rw[sq,mul_assoc]
 exact((Nl _ a).t (mul_assoc ..).le).t (Nm _ e)
lemma xx(S:SG E F){z:Complex}{a:ℤ}(l:J.Nonempty) (U:SI u (P:Set Complex))(G:∀i∈J,i∈P.offDiag∧a3 S.v u i=a∧(i.1,z)∈P.offDiag∧a3 S.v u (i.1,z)=a):∃A:Ax E,∀i∈J,S.Hl A (u i.1)∧S.Hl A (u i.2)∧S.L3 A (u i.1)≠S.L3 A (u i.2):=by
 let⟨j,l⟩:=l
 let⟨g,q,_⟩:=G j l
 let A:Ax E:=⟨u z,u j.1-u j.2,S.v.pos_iff.1 (lt_of_le_of_ne zero_le (Ne.symm (Vr S.v g U)))⟩
 let H {i:P1}(hi:i∈P.offDiag)(h:a3 S.v u i=a):val S.v u i=S.v A.a:=by
  have b:=congrArg WithZero.exp (h.t q.s)
  unfold a3 at b
  rw[We (Vr _ hi U),We (Vr _ g U)] at b
  exact b
 refine⟨A,?_⟩
 intro i hi
 let⟨g,c,Z,e⟩:=G _ hi
 let x:S.Hl A (u i.1):=(H Z e).le
 let y:=H g c
 let O:=by
  simpa using S.v.map_sub_le (show S.v _<=S.v A.a from x) y.le
 refine⟨x,O,?_⟩
 rw[←sub_ne_zero,←S.LW x O]
 exact(S.vz _ A.ne).2 y
def mK(S:SG E F)(f:cH E) A(x:Complex):=S.r2 A (f.m x)
def GE(V:Finset Complex)(v:Complex->Pt F):=(V×ˢ V).filter λi=>Q (v i.1-v i.2)≠0
def pR(S:SG E F) f Y n T:=∃(A:B2 E)(V:Finset Complex),V⊆Y∧(∀x∈V,S.i0 A (f.m x))∧n^2<=T*#(GE V (mK S f A))
end
lemma Gr.S7(h:Gr P D n C B Z W)(S:SG E F)(hf:F1 f P)
  (y:Y⊆P)(x:n<=Z*#Y)(hw:Z^442260<=W):pR S f Y n (Z^442260):=by
 have ht:=h.T4
 have q:0<Z:=by omega
 have hi:2*Z^2<=Z^3:=ud ht (by decide)
 obtain⟨G,o⟩:=gT h.card y y x x (hi.t ((p4 q (by decide:3<=442260)).t (hw.t h.oO))) hi
 have e:Y×ˢ Y \ P.diag⊆Y.offDiag:=by
  intro i hi
  obtain⟨hx,y⟩:=Fp.1 (mem_sdiff.1 hi).1
  exact Fo.2 ⟨hx,y,(Fo.1 (G hi)).2.2⟩
 obtain⟨U,hu,w,c,hc⟩:=h.f2 hf S.v G o (gw (by decide)) (by rw[←pow_mul];exact(p4 q (by decide:3*9<=442260)).t hw)
 rw[←pow_mul,show 3*270=810 from rfl] at w
 obtain⟨L,O,u,b,a,A⟩:∃U⊆Y.offDiag,n^2<=(Z^810)^3*#U∧(∀i∈U,Va f S.v (s0 i)=c)∧∃a:ℂ->ℤ,∀i∈U,a3 S.v (f0 f) i=a i.1:=by
  let e:=hu.t e
  have l:U⊆P×ˢ P:=λi hi=>Fp.2 ⟨y (Fo.1 (e hi)).1,y (Fo.1 (e hi)).2.1⟩
  have o:4<=(Z^810):=(by decide:4<=1000000).t (h.rg.t (gw (by decide)))
  obtain⟨U,hu,l,a,A|A⟩:=vC S.v (f0 f) h.card h.pos l w o
  ·exact⟨U,hu.t e,l,λ_ hi=>hc _ (hu hi),a,A⟩
  refine⟨U.image Pr,?_,by rwa[FI _ PI],?_,a,?_⟩
  · intro i hi
    obtain⟨j,b,rfl⟩:=Fi.1 hi
    obtain⟨O,y,q⟩:=Fo.1 (e (hu b))
    exact Fo.2 ⟨y,O,q.s⟩
  · intro i hi
    obtain⟨⟨x,y⟩,b,rfl⟩:=Fi.1 hi
    change Va f S.v (s0 (y,x))=c
    rw[sy];exact hc _ (hu b)
  intro i hi
  obtain⟨⟨x,y⟩,b,rfl⟩:=Fi.1 hi
  exact(congrArg WZ (vy S.v (f0 f) y x)).t (A _ b)
 rw[←pow_mul,show 810*3=2430 from rfl] at u
 have j:(Z^2430)^6<=W:=by
  rw[←pow_mul];exact(p4 q (by decide:2430*6<=442260)).t hw
 let T:=Z^2430;let v:=S.v;let M:=O;let hd:=u;let N:Z<=T:=gw (by decide);let Q:=j;let R:=b;let ha:=A;obtain⟨z,I,hi,s,t,l⟩:∃z,∃U⊆L,n^2<=T^182*#U∧∃t,∀i∈U,(i.1,z)∈L∧a i.1=t:=by
  have e:L⊆P×ˢ P:=λi hi=>Fp.2 ⟨y (Fo.1 (M hi)).1,y (Fo.1 (M hi)).2.1⟩
  obtain⟨I,hi,hu,hl⟩:=Gw h.card (h.T4.t N) e hd
  obtain⟨z,G,O⟩:=pk h.card h.pos (hi.t e) hu
  let X:=eR I P z
  have j (x)(b:x∈X):(x,z)∈I:=(Fm.1 b).2
  have g (x)(b:x∈X):(x,z)∈P.offDiag:=by
   obtain⟨b,G,e⟩:=Fo.1 (M (hi (j x b)))
   exact Fo.2 ⟨y b,y G,e⟩
  obtain⟨U,q,hg,t,hh⟩:=(let d:=T^2;let k:=N.t (gw (by decide:0<2));let p:d^3<=W:=(by rw[←pow_mul];exact Q);let r:=g;let s:∀x∈X,Va f v (s0 (x,z))=c:=(λx b=>R _ (hi (j x b)));let u:=O;show ∃U⊆X,n<=d^90*#U/\∃t,∀x∈U,a3 v (f0 f) (x,z)=t by
   let a (x:Complex):=a3 v (f0 f) (x,z)
   have M:X⊆P:=λ_ N=>(Fo.1 (r _ N)).1
   let I:=(X×ˢ X).filter λi=>a i.2<=a i.1
   have hh:#X^2<=2*#I:=by
    rw[sq,←FC]
    exact kT (λ_ hi=>Fp.2 ⟨(Fp.1 hi).2,(Fp.1 hi).1⟩) a
   have l:4<=d:=(by decide:4<=1000000).t (h.rg.t k)
   have bound (m:Nat)(g:#I<=2*m):n^2<=d^3*m:=calc
    _<=(d*#X)^2:=Np u _
    _<=d^2*(2*(2*m)):=by rw[mul_pow];exact Nm _ (hh.t
     (Nm _ g))
    _=4*(d^2*m):=by ring
    _<=d*(d^2*m):=Nl _ l
    _=_:=by ring
   have sub:I⊆X×ˢ P:=(Ff ..).t (fp (Subset.refl _) M)
   have e:I⊆P×ˢ P:=sub.t (fp M (Subset.refl _))
   have split (i:P1)(hi:i∈I):a i.2=a i.1∨a i.2<a i.1:=(Fm.1 hi).2.eq_or_lt
   rcases Et _ _ split with g|g
   ·obtain⟨y,_,G⟩:=pk h.card h.pos ((Ff ..).t e) (bound _ g)
    exact⟨_,λ_ r=>(Fp.1 (sub (Fm.1 (Fm.1 r).2).1)).1,G.t (Nl _ (p4 (by omega) (by decide))),a y,λx r=>(Fm.1 (Fm.1 r).2).2.s⟩
   have H (i)(hi:i∈I.filter (λi=>a i.2<a i.1)):a i.1+(c-a i.2)=Va f v (s0 i):=by
    obtain⟨hi,hl⟩:=Fm.1 hi
    obtain⟨hu,hv⟩:=Fp.1 (Fm.1 hi).1
    exact hf.B4 (r _ hu) (r _ hv) (s _ hu) (s _ hv) hl
   obtain⟨U,hu,O,t,_,q⟩:=h.F8 (a:=a) (b:=λx=>c-a x) (φ:=Va f v)
    (k.t (gw (by decide))) p ((Ff ..).t e) (bound _ g) H
   rw[←pow_mul] at O
   obtain⟨Y,G,hY,g⟩:=kL a h.card h.pos M (hu.t ((Ff ..).t sub))
    O (t:=t) (λ_ h=>(q _ h).1)
   exact⟨Y,G,hY,t,g⟩)
  have hs:=yr (J:=L) (K:=T^2) (λx b=>hl _ (j x (q b))) hg
  rw[←pow_mul,←pow_add] at hs
  refine⟨z,_,Ff ..,hs,t,?_⟩
  intro i l
  have b:=(Fm.1 l).2
  have e:=hi (j _ (q b))
  exact⟨e,(ha _ e).s.t (hh _ b)⟩
 rw[←pow_mul,show 2430*182=442260 from rfl] at s
 let J:=L;let d:=y;let hn:=h.pos;let hj:=O;let ha:=A;let k:=hi;let hd:=s;let m:=l;have y:=fC.1 (Ns (lt_of_lt_of_le (pow_pos hn 2) hd))
 have q (i)(hi:i∈J):i∈P.offDiag:=by
  obtain⟨hx,hy',hne⟩:=Fo.1 (hj hi)
  exact Fo.2 ⟨d hx,d hy',hne⟩
 obtain⟨A,hA⟩:=xx (u:=f0 f) (z:=z) (a:=t) S y hf.fst (λi hi=>⟨q _ (k hi),(ha _ (k hi)).t (m _ hi).2,q _ (m _ hi).1,(ha _ (m _ hi).1).t (m _ hi).2⟩)
 have s (i)(hi:i∈J):a3 S.v (s4 f) i=c-a i.1:=by
  have h:=(hf.sum S.v (q _ hi)).t (b i hi)
  rw[ha i hi] at h;omega
 obtain⟨R,hR⟩:=xx (u:=s4 f) (z:=z) (a:=c-t) S y hf.snd (λi hi=>⟨q _ (k hi),(s _ (k hi)).t (congrArg (c-·) (m _ hi).2),q _ (m _ hi).1,(s _ (m _ hi).1).t (congrArg (c-·) (m _ hi).2)⟩)
 let L:B2 E:=⟨A,R⟩
 let V:=Y.filter (λx=>S.i0 L (f.m x))
 refine⟨L,V,Ff ..,λ_ hv=>(Fm.1 hv).2,hd.t (Nm _ (Fc ?_))⟩
 intro i hi
 obtain⟨hx,d,_⟩:=Fo.1 (hj (k hi))
 obtain⟨e,j,G⟩:=hA i hi
 obtain⟨g,l,O⟩:=hR i hi
 exact Fm.2 ⟨Fp.2 ⟨Fm.2 ⟨hx,e,g⟩,Fm.2 ⟨d,j,l⟩⟩,mul_ne_zero (sub_ne_zero.2 G) (sub_ne_zero.2 O)⟩
section
variable{v:Complex->Pt F}{A:B2 E}{G:rA F}{b e j s:Nat}
section
namespace Gr
variable(h:Gr P D n C B Z W)
include h
lemma pB(c:Z<=T)(q:0<M)(u:gS M<=T):Lb.LC n (2*T) C B M<T^16*Nq M:=by
 let i:=h.uT.t c
 let g:=h.log.t c
 let a:=h.rg.t c
 have l:195238656*(2*T)^2*(B+12*gS M+gS (gS n))+B<=12000000000*T^3:=by
  refine(Na (Nm _ (show B+12*gS M+gS (gS n)<=14*T by omega)) (i.t (gw (by decide:0<3)))).t ?_
  nlinarith only[Nz (T^3)]
 let p:=sP.2 q
 unfold Lb.LC
 calc _<=16*(2*T)^6*Nq M*T*(12000000000*T^3):=NM (Nm _ (h.c4.t c)) l
  _=(16*2^6*12000000000)*(T^10*Nq M):=by ring
  _<T^6*(T^10*Nq M):=nO (lt_of_lt_of_le (by decide:16*2^6*12000000000<(1000000:Nat)^6) (Np a _)) (nP (pow_pos (by omega) _) p)
  _=_:=by ring
lemma yi(hw:T<=W):2*(2*T)^3<=n:=by
 apply le_trans _ h.wN
 rw[←pow_mul]
 exact NM (by simp) ((Np (by omega:2*T<=2*W) _).t (NL (by have:=h.T4.t h.sX;omega) (by simp)))
end Gr
end
end
section
variable{α:Type*}[DecidableEq α]{a:Complex->α}{x:Complex}{w:α}{j:Nat}
def wJ(V:Finset Complex)(a:Complex->α) w:=#(V.filter (λx=>a x=w))
def i5 n V(a:Complex->α) x:=gS (n/wJ V a (a x))
def b6 n(V:Finset Complex)(a:Complex->α) j:=V.filter (λx=>i5 n V a x=j)
lemma w0(h:x∈V):0<wJ V a (a x):=fC.2 ⟨x,Fm.2 ⟨h,rfl⟩⟩
lemma qX n V(a:Complex->α) x:i5 n V a x<=gS n:=Sign.LN (Nat.div_le_self ..)
lemma Ix(h:n<=T*wJ V a (a x)):i5 n V a x<=gS T:=Sign.LN (aV (h.t (mul_comm ..).le))
abbrev bnh(u:#V<=n)(h:x∈b6 n V a j):=show 2^j*_<=2*n by
 let⟨h,e⟩:=Fm.1 h
 let T:wJ V a (a x)<=n:=(FF ..).t u
 let b:=vs T (w0 h)
 rw[←e,i5,gS,pow_succ',mul_assoc]
 exact Nm _ ((NV (w0 h)).1 (Nw _ b.ne'))
lemma Zc(v:#V<=n)(b:X⊆b6 n V a j):Sign.Ck X a (2^j) (2*n):=by
 intro w
 rcases(X.filter (λx=>a x=w)).eN with h|⟨x,h⟩
 ·simp[h]
 let⟨c,rfl⟩:=Fm.1 h
 exact(Nm _ (Fc (ff _ (b.t (Ff ..))))).t (bnh v (b c))
lemma yb{A}(b:A⊆(b6 n V a j).image a):#A*n<=2^j*#(V.filter (λx=>a x∈A)):=by
 let e (v)(u:v∈A):n<=2^j*wJ V a v:=by
  obtain⟨x,c,rfl⟩:=Fi.1 (b u)
  obtain⟨c,e⟩:=Fm.1 c
  rw[←e]
  exact((NI (w0 c)).1 (NW (by decide:1<2) _)).le
 let h:=Fs e
 unfold wJ at h
 rwa[FN,smul_eq_mul,←fm,Fe] at h
lemma Jf(c:0<n)(v:#V<=n)(h:X⊆b6 n V a j) (b:2*n<=T*#X):Lb.F6 X a T (2^j):=⟨(by
   apply NO _ c
   exact(yb (image_mono a h)).t (Nm _ ((FF ..).t v))),(Zc v h).wZ b⟩
end
section
variable{v:Complex->Pt F}{A:B2 E}{G:rA F}{b e j s:Nat}
section
def SX X(v:Complex->Pt F):=(∀t,8*#(X.filter (λx=>(v x).1=t))<=#X)∧(∀t,8*#(X.filter (λx=>(v x).2=t))<=#X)
omit [Field F] in
lemma gU(g:Complex->F)(h:∀t,8*#(X.filter (λx=>g x=t))<=#X):8*#(RD.sJ X g)<=#X^2:=by
 rw[sq]
 apply bY (Ff ..)
 intro y _
 refine(Nm _ (Fc ?_)).t (h (g y))
 intro x a
 let⟨a,c⟩:=Fm.1 a
 exact Fm.2 ⟨a,(Fm.1 c).2⟩
end
def IND:=ch RD.Pw
def EI:=18*IND
lemma i3{L:Finset (Pt F)}{R:Finset F}(c:2<=T)(i:0∉R) (q:#L<=s^2)(O:#R<=T^18*s)(h:s^4<=T^3*#(RD.e4 L R)):s<=T^EI∨∃G:rA F,G.s3<=T^EI*s∧s^2<=T^EI*#(L.filter G.on):=by
 have a:RD.aw (T^18)<=T^EI:=by
  rw[EI,pow_mul]
  exact CL RD.Pw _ (c.t (gw (by simp)))
 by_cases S:s<=T^EI
 ·exact Or.inl S
 have g:0<T^18:=pow_pos (by omega) _
 have J:=RD.vX i g q O (h.t (Nl _ (p4 (by omega) (by simp)))) (a.tl (lt_of_not_ge S))
 obtain⟨k,_,_,o,z,hz,x,y,j,K,⟨t,c,l,w⟩,A⟩:=J
 let G:rA F:=⟨k,z,x,y,t,c,l,j,K,w⟩
 refine Or.inr ⟨G,o.t (Nl _ a),A.t (NM a ?_)⟩
 apply Fc
 intro u J
 obtain⟨J,h⟩:=Fm.1 J
 exact Fm.2 ⟨J,rA.onf.2 h⟩
lemma Gr.i3{sπ:Real->F}(h:Gr P D n C B Z W)(w:Z<=T)(hw:T<=W)
  (z:0<M)(q:gS M<=T)(hx:X⊆P)(y:n<=T*#X)
  (x:Lb.F6 X v T M)(hc:Sign.Ck X v M (2*n))
  (hN:30*(M*M)^13<=n)(hf:∀i∈X×ˢ X,Q (v i.1-v i.2)=sπ (s0 i))
  (hs:SX X v):M<=(T^EI)^2∨∃G:rA F,G.s3^2<=4*(T^EI)^2*M∧M<=T^EI*#((X.image v).filter G.on):=by
 have O:Lb.F3 (X×ˢ X) v v sπ:=by
  intro i S j K l o
  rw[←hf i S,←hf j K,l,o]
 obtain⟨I,S,hI,A⟩:∃J⊆X×ˢ X,#X^2<=2*#J/\#(J.image _)<=T^18*Nq M:=by
  let k:=T^16*Nq M
  have c:=h.T4.t w
  let Y:=Lb.ER (X×ˢ X) sπ (k*(2*T))
  have y:T*#Y<#X*#X:=(h.I3 _ _ _ X X v v sπ M M T x x hx hx z z hN (by omega)
    (h.yi hw) y y O).2 k (by rw[max_self];exact h.pB w z q)
  refine⟨(X×ˢ X) \ Y,fS,?_,(Sign.Vu ..).t ?_⟩
  ·have z:=(Nl #Y c).t y.le
   rw[cS (show Y⊆X×ˢ X from Ff ..),FC,sq]
   omega
  calc
   _<=k*(T*T):=Nm _ (Nl _ c)
   _=_:=by unfold k;ring
 let J:=I.filter (λi=>Q (v i.1-v i.2)≠0)
 let R:=(I.image (λi=>sπ (s0 i))).erase 0
 have l (i)(c:i∈J):Q (v i.1-v i.2)∈R:=by
  obtain⟨c,u⟩:=Fm.1 c
  exact fE.2 ⟨u,Fi.2 ⟨i,c,(hf i (S c)).s⟩⟩
 have E:=(let d:=(Ff ..).t S;(by
  refine Aj (λi:P1=>(v i.1,v i.2)) ?_ ?_
  ·intro i S
   obtain⟨h,y⟩:=Fp.1 (d S)
   exact Fm.2 ⟨Fp.2 ⟨FM _ h,FM _ y⟩,l i S⟩
  rintro⟨a,b⟩ _
  refine le_trans (Nm _ (Fc
   (t:=(X.filter (λx=>v x=a))×ˢ (X.filter (λx=>v x=b))) ?_)) ?_
  ·intro i S
   obtain⟨S,c⟩:=Fm.1 S
   obtain⟨h,y⟩:=Fp.1 (d S)
   exact Fp.2 ⟨Fm.2 ⟨h,(Prod.mk.inj c).1⟩,Fm.2 ⟨y,(Prod.mk.inj c).2⟩⟩
  rw[FC,sq,sq,mul_mul_mul_comm M]
  exact NM (hc a) (hc b):M^2*#J<=#(RD.e4 (X.image v) R)*(2*n)^2))
 have ht':=h.rg.t w
 have a:=(tq M).le
 have g:(M.sqrt+1)^2<=4*M:=by
  have c:=sP.2 z
  have a:=Np (by omega:M.sqrt+1<=2*M.sqrt) 2
  rw[mul_pow] at a
  exact a.t (Nm _ (nQ M))
 let m:=#(RD.e4 (image v X) R);let s:=M.sqrt+1;let e:256<=T:=(by omega:256<=T);have f:s^4<=T^3*m:=by
  apply NO _ (pow_pos h.pos 2)
  calc
   _=(s^2)^2*n^2:=by ring
   _<=(4*M)^2*(T*#X)^2:=NM (Np g _) (Np y _)
   _=16*T^2*M^2*#X^2:=by ring
   _<=16*T^2*M^2*(4*#J):=Nm _ (let b:=S;by
   let U:=RD.sJ X (λx=>(v x).1)
   let V:=RD.sJ X (λx=>(v x).2)
   let L:=I.filter (λi=>Q (v i.1-v i.2)≠0)
   have g:I⊆L∪(U∪V):=by
    intro i S
    apply fU.2
    by_cases H:Q (v i.1-v i.2)≠0
    ·exact Or.inl (Fm.2 ⟨S,H⟩)
    right
    apply fU.2
    exact(mul_eq_zero.1 (not_ne_iff.1 H:Q (v i.1-v i.2)=0)).imp
     (λa=>Fm.2 ⟨b S,sub_eq_zero.1 a⟩)
     λa=>Fm.2 ⟨b S,sub_eq_zero.1 a⟩
   have hc:=(Fc g).t (FU ..)
   have a:=FU U V
   have hu:8*#U<=#X^2:=gU _ hs.1
   have hv:8*#V<=#X^2:=gU _ hs.2
   change _<=4*#L
   omega)
   _=64*T^2*(M^2*#J):=by ring
   _<=64*T^2*(m*(2*n)^2):=Nm _ E
   _=256*(T^2*m*n^2):=by ring
   _<=T*(T^2*m*n^2):=Nl _ e
   _=_:=by ring
 rcases SH.i3 (R:=R) (h.T4.t w) (FJ _ _) (x.range.t a) ((ic ..).t (A.t (Nm _ (NC ..)))) f
  with q|⟨G,hG,E⟩
 ·exact Or.inl (a.t (Np q _))
 refine Or.inr ⟨G,(Np hG 2).t ?_,a.t E⟩
 rw[mul_pow]
 exact(Nm _ g).t (by ring_nf;exact le_rfl)
section
variable[Fintype F]
section
def rW(S:SG E F) f P p d:=∀(V:Finset Complex),V⊆P->∀A:B2 E,(∀x∈V,S.i0 A (f.m x))-> #(V.image (mK S f A))<=(p^d)^2
structure RI(S:SG E F)(f:cH E)(P:Finset Complex)(n K W p d:Nat):Prop where
 Chr:ringChar F=p
 card:rW S f P p d
 wN:K<=W
 S5:2*W<=p
 cQ:30*((p*(p^d)^2)*(p*(p^d)^2))^13<=n
structure B3(S:SG E F)(f:cH E)(Y:Finset Complex)(A:B2 E)(V:Finset Complex):Prop where
 sub:V⊆Y
 i0:∀x∈V,S.i0 A (f.m x)
def QG(S:SG E F) f Y n K p d:=∃R,VY S f Y n K p d R
namespace B3
variable(h:B3 S f Y A V)
include h
omit [Fintype F] in
lemma L5(p:f.Ag P)(y:Y⊆P)(x:X⊆V)(i:P1)(H:i∈X×ˢ X):Q (mK S f A i.1-mK S f A i.2)=S.vO A (f.L4 (s0 i)):=by
 let⟨H,a⟩:=Fp.1 H
 rw[show i=(i.1,i.2) from rfl,p _ (y (h.sub (x H))) _ (y (h.sub (x a)))]
 exact(S.ve (h.i0 _ (x H)) (h.i0 _ (x a))).s
lemma l0(o:RI S f P n K W p d)(Q:2^j<=p*(p^d)^2)(hv:#V<=n) (l:8*(T^EI)^2<=K)(i:X⊆b6 n V (mK S f A) j) (I:G.s3^2<=4*(T^EI)^2*2^j) (hc:2^j<=T^EI*#((X.image (mK S f A)).filter G.on)):QG S f Y n K p (d+1):=by
 let v:=mK S f A
 let U:=(X.image v).filter G.on
 let R:=V.filter (λx=>v x∈U)
 have O:T^EI<=K:=calc _<=(T^EI)^2:=gw (by decide)
  _<=_:=(Nt _ (by decide:0<8)).t l
 have s:U⊆(b6 n V v j).image v:=(Ff ..).t (image_mono _ i)
 obtain⟨a,w,z,J⟩:∃a:Nat,0<a∧a<=d+1∧G.s3=p^a:=by
  let _:CharP F p:=o.Chr ▸ (inferInstance:CharP F (ringChar F))
  obtain⟨a,g,c⟩:=FiniteField.card G.L p
  refine⟨a,a.prop,?_,G.Xq.t c⟩
  apply(Nat.pow_le_pow_iff_right g.one_lt).1
  rw[←c,←G.Xq]
  have hw:=o.wN
  have hp:=o.S5
  have i:G.s3^2<=(p^(d+1))^2:=by
   refine I.t ((NM (by omega:4*(T^EI)^2<=p) Q).t ?_)
   rw[pow_succ];ring_nf;exact le_rfl
  exact le_of_not_gt (λo=>i.not_gt (nW o (by decide)))
 refine⟨⟨R,A,G,a⟩,(Ff ..).t h.sub,?_,λ_ o=>h.i0 _ (Fm.1 o).1,⟨?_,?_⟩,w,z,J⟩
 ·apply No _ (show 0<2^j by positivity)
  calc _<=T^EI*#U*n:=Nl _ hc
   _=T^EI*(#U*n):=mul_assoc ..
   _<=K*(2^j*#R):=NM O (yb s)
   _=2^j*(K*#R):=by ring
 ·exact λ_ i=>(Fm.1 (Fm.1 i).2).2
 have g:R⊆b6 n V v j:=by
  intro x c
  obtain⟨c,k⟩:=Fm.1 c
  obtain⟨y,L,q⟩:=Fi.1 (Fm.1 k).1
  have u:=(Fm.1 (i L)).2
  exact Fm.2 ⟨c,by unfold i5 at u⊢;rw[←q];exact u⟩
 intro t
 let m:=#(R.filter (λx=>v x=t))
 change G.s3^2*m<=K*n
 calc _<=4*(T^EI)^2*2^j*m:=Nl _ I
  _=4*(T^EI)^2*(2^j*m):=mul_assoc ..
  _<=4*(T^EI)^2*(2*n):=Nm _ (Zc hv g t)
  _=8*(T^EI)^2*n:=by ring
  _<=_:=Nl _ l
end B3
end
end
section
def aY(X:Finset Complex)(v:Complex->Pt F):=(∃t,∀x∈X,(v x).1=t)∨∃t,∀x∈X,(v x).2=t
def lea T:=8*(T^EI)^2
lemma kB(t:0<T):8<=lea T:=Nr _ (by bound)
omit [Field F] in
lemma Wf(x:X.Nonempty)(u:#(X.image v)<=M):∃U⊆X,#X<=M*#U∧aY U v:=by
 let⟨U,T,t,z,h⟩:∃U⊆X,#X<=M*#U∧∃x,∀y∈U,v y=x:=by
  have c:#X<=1*∑i∈X.image v,#(X.filter (λx=>v x=i)):=by
   rw[one_mul];exact(FQ v X).le
  obtain⟨i,hi,h⟩:=Sg (x.image v) c
  rw[one_mul] at h
  exact⟨_,Ff ..,h.t (Nl _ u),i,λ_ o=>(Fm.1 o).2⟩
 exact⟨U,T,t,Or.inl ⟨z.1,λ_ y=>congrArg Pf (h _ y)⟩⟩
variable[Fintype F]
lemma Gr.l1(h:Gr P D n C B Z W)(I:f.Ag P)(y:Y⊆P) (l:RI S f P n K W p d)(g:B3 S f Y A V)(Q:¬QG S f Y n K p (d+1)) (w:Z<=T)(i:T<=W)(hk:lea T<=K) (x:X⊆b6 n V (mK S f A) j)(O:2*n<=T*#X)(hj:j+1<=T):∃U⊆X,#X<=lea T*#U∧aY U (mK S f A):=by
 have q:0<T:=lt_of_lt_of_le (by decide) (h.T4.t w)
 by_cases s:SX X (mK S f A)
 ·have J:=(Fc (g.sub.t y)).t h.card.le
  have u:=Jf h.pos J x O
  have c:n<=T*#X:=by omega
  have o:=x.t (Ff ..)
  have k:=(Fc (image_mono (mK S f A) o)).t (l.card V (g.sub.t y) A g.i0)
  have a:=(let e:=mK S f A;show 2^j<=2*T*#(X.image e) by
   apply NO _ (pos h)
   calc _<=2^j*(T*#X):=Nm _ c
    _=T*(2^j*#X):=by ring
    _<=T*(#(X.image e)*(2*n)):=Nm _ (Zc J x).s3
    _=_:=by ring).t (NM ((Nm _ i).t l.S5) k)
  have z:=(Nm _ (Np (NM a a) _)).t l.cQ
  rcases h.i3 w i (by positivity) (by rwa[gS,nw (by decide:1<2)]) (o.t (g.sub.t y)) c u (Zc J x) z (sπ:=λt=>S.vO A (f.L4 t)) (g.L5 I y o) s with L|⟨G,he,k⟩
  ·exact Wf (fC.1 (Ns (h.pos.te c))) (u.range.t (L.t (Nt _ (by decide:0<8))))
  exact(Q (g.l0 l a J hk x he k)).elim
 let b:=s;unfold SX at b
 rw[not_and_or] at b
 rcases b with b|b
 ·push Not at b
  obtain⟨t,a⟩:=b
  exact⟨_,Ff ..,a.le.trans (Nl _ (kB q)),Or.inl ⟨t,λ_ x=>(Fm.1 x).2⟩⟩
 push Not at b
 obtain⟨t,a⟩:=b
 exact⟨_,Ff ..,a.le.trans (Nl _ (kB q)),Or.inr ⟨t,λ_ x=>(Fm.1 x).2⟩⟩
end
section
def atm(J:Finset P1)(v:Complex->Pt F):=∃x y,∀i∈J,v i.1=x∧v i.2=y
abbrev eY(a:0<n)(h:n^2<=T*#J):=fC.1 (Ns ((pow_pos a _).te h))
namespace Gr
variable{g:Real->F}(h:Gr P D n C B Z W)
include h
lemma Ye(O:Z<=T)(I:T<=W)(z:J⊆P×ˢ P)(q:n^2<=T*#J) (w:∀i∈J,Q (v i.1-v i.2)≠0∧Q (v i.1-v i.2)=g (s0 i)) {c:F}(l:∀i∈J,(v i.1).1=c) (hy:(∃d,∀i∈J,(v i.2).1=d)∨∃d,∀i∈J,(v i.2).2=d):∃U⊆J,n^2<=T^30*#U∧atm U v:=by
 rcases hy with⟨d,S⟩|⟨d,S⟩
 ·have s:c-d≠0:=by
   obtain⟨i,K⟩:=eY h.pos q
   rw[←l i K,←S i K]
   exact left_ne_zero_of_mul (w i K).1
  have H (i)(K:i∈J):(v i.1).2+(-(v i.2).2)=g (s0 i)/(c-d):=by
   rw[eq_div_iff s,←(w i K).2]
   simp only[Q,PF,PS,l i K,S i K]
   ring
  obtain⟨U,L,u,x,y,A⟩:=h.F8 (a:=λx=>(v x).2) (b:=λy=>-(v y).2) (φ:=λt=>g t/(c-d)) O I z q H
  refine⟨U,L,u,(c,x),(d,-y),?_⟩
  intro i K
  exact⟨Pe (l _ (L K)) (A _ K).1,Pe (S _ (L K)) (by rw[←(A _ K).2,neg_neg])⟩
 have H (i)(K:i∈J):(v i.1).2-d≠0∧c-(v i.2).1≠0∧((v i.1).2-d)*(c-(v i.2).1)=g (s0 i):=by
  have o:=w i K
  simp only[Q,PF,PS,l i K,S i K] at o
  exact⟨right_ne_zero_of_mul o.1,left_ne_zero_of_mul o.1,(mul_comm ..).t o.2⟩
 obtain⟨U,L,u,x,y,A⟩:=(let f:Complex->F:=(λx=>(v x).2-d);let k:Complex->F:=(λy=>c-(v y).1);show ∃U⊆J,n^2<=T^30*#U∧∃x y,∀i∈U,f i.1=x∧k i.2=y by
  obtain⟨j,c⟩:=A6 h.card z q (by have:=h.l6;omega) (le_refl (2*T))
  obtain⟨U,L,l,A⟩:=Pj (a:=f) (b:=k) (g:=g) h.add (h.range O I) j (λi K=>H i (mem_sdiff.1 K).1) c
  exact⟨U,L.t fS,l.t (Nl _ (h.rG O)),A⟩)
 refine⟨U,L,u,(c,x+d),(c-y,d),?_⟩
 intro i K
 exact⟨Pe (l _ (L K)) (sub_eq_iff_eq_add.1 (A _ K).1),Pe (by rw[←(A _ K).2,sub_sub_cancel]) (S _ (L K))⟩
lemma Lns(w:Z<=T)(I:T<=W)(t:J⊆P×ˢ P)(l:n^2<=T*#J) (q:∀i∈J,Q (v i.1-v i.2)≠0∧Q (v i.1-v i.2)=g (s0 i)) (a:J⊆X×ˢ Y)(hx:aY X v)(hy:aY Y v):∃U⊆J,n^2<=T^30*#U∧atm U v:=by
 have o:(∃d,∀i∈J,(v i.2).1=d)∨∃d,∀i∈J,(v i.2).2=d:=hy.imp (λ⟨d,l⟩=>⟨d,λ_ hi=>l _ (Fp.1 (a hi)).2⟩) λ⟨d,l⟩=>⟨d,λ_ hi=>l _ (Fp.1 (a hi)).2⟩
 rcases hx with⟨c,S⟩|⟨c,S⟩
 ·exact h.Ye w I t l q (c:=c) (λ_ hi=>S _ (Fp.1 (a hi)).1) o
 let u:=Pr∘v
 have O (i)(hi:i∈J):Q (u i.1-u i.2)≠0∧Q (u i.1-u i.2)=g (s0 i):=by
  rw[show Q (u i.1-u i.2)=Q (v i.1-v i.2) from mul_comm _ _]
  exact q _ hi
 obtain⟨U,s,z,x,y,S⟩:=h.Ye w I t l O (c:=c) (λ_ hi=>S _ (Fp.1 (a hi)).1) o.symm
 exact⟨U,s,z,x.swap,y.swap,λ_ hi=>⟨congrArg Pr (S _ hi).1,congrArg Pr (S _ hi).2⟩⟩
end Gr
end
section
variable[Fintype F]
def R4 T:=T^2*lea (T^3)*T^2
def Ex T:=R4 (R4 (T^3))^30
lemma Rws(t:0<T):T^3<=R4 T:=have h:=kB (pow_pos t 3);by calc _<=T^4:=p4 t (by simp)
  _=T^2*1*T^2:=by ring
  _<=R4 T:=Nl _ (Nm _ (by omega))
lemma wI(h:0<T):T<=R4 T:=(gw (by simp)).t (Rws h)
lemma EY{t}(h:RD.P2 t):RD.P2 (λm=>Ex (t m)):=by
 let s {u:Nat->Nat}(l:RD.P2 u):RD.P2 _:=((RD.P2.pow 2 l).mul ((RD.P2.c2 8).mul (RD.P2.pow 2 (RD.P2.pow EI (RD.P2.pow 3 l))))).mul (RD.P2.pow 2 l)
 exact RD.P2.pow 30 (s (s (RD.P2.pow 3 h)))
lemma Gr.RWS(h:Gr P D n C B Z W)(Q:f.Ag P)(hy:Y⊆P) (hr:RI S f P n K W p d)(hb:B3 S f Y A V)(hg:¬QG S f Y n K p (d+1)) (w:Z<=T)(hw:R4 T<=W)(hk:R4 T<=K) (q:J⊆P×ˢ P)(hd:n^2<=T*#J) (l:∀i∈J,i.1∈b6 n V (mK S f A) j)(hl:j+1<=T):∃U⊆J,n^2<=R4 T*#U∧∃X,aY X (mK S f A)∧∀i∈U,i.1∈X:=by
 have a:=h.T4.t w
 have c:0<T:=by omega
 obtain⟨I,t,s,he⟩:=Gw h.card a q hd
 let L:=I.image Pf
 have y:=ft.2 λ_ h=>l _ (t h)
 have u:n<=(T^2)*#(I.image Pf):=by
  let b:=h.card;let e:=h.pos;let k:=t.t q
  have E:I⊆(I.image Pf)×ˢ P:=λi t=>Fp.2 ⟨FM _ t,(Fp.1 (k t)).2⟩
  have h:=s.t (Nm _ (Fc E))
  rw[FC,b,←mul_assoc,sq] at h
  exact NO h e
 have F:2*n<=T^3*#L:=calc _<=2*(T^2*#L):=Nm _ u
  _=2*T^2*#L:=(mul_assoc ..).s
  _<=_:=Nl _ (ud a (by decide))
 obtain⟨X,l,z,O⟩:=h.l1 Q hy hr hb hg (w.t (gw (by decide:0<3))) ((Rws c).t hw) (((Nt _ (pow_pos c 2)).t (Nr _ (pow_pos c 2))).t hk) y F (hl.t (gw (by decide)))
 have G (x)(o:x∈X):n<=T^2*#(Ze J x):=by
  grind
 have g:=yr G (show n<=T^2*lea (T^3)*#X from by
  rw[mul_assoc];exact u.t (Nm _ z))
 exact⟨_,Ff ..,g,X,O,λ_ t=>(Fm.1 t).2⟩
section
omit [Fintype F][Field F] in
lemma bnp(h:∀i∈J,i5 n V v i.1<T∧i5 n V v i.2<T) (u:0<n)(o:n^2<=T*#J):∃U⊆J,n^2<=T^3*#U∧∃a b,a<T∧b<T∧∀i∈U,i5 n V v i.1=a∧i5 n V v i.2=b:=by
 let g (i:P1):=(i5 n V v i.1,i5 n V v i.2)
 let c:J.image g⊆range T×ˢ range T:=ft.2 λi hi=>Fp.2 ⟨FR.2 (h _ hi).1,FR.2 (h _ hi).2⟩
 let q:n^2<=T*∑z∈J.image g,#(J.filter _):=by
  rwa[←FQ]
 let⟨z,w,C⟩:=Sg ((eY u o).image g) q
 let l:=Fc c
 rw[FC,cr] at l
 let H:=Fp.1 (c w)
 refine⟨_,Ff ..,C.t (Nl _ ?_),z.1,z.2,FR.1 H.1,FR.1 H.2,λ_ hi=>Prod.mk.inj (Fm.1 hi).2⟩
 exact(Nm _ l).t (by ring_nf;exact le_rfl)
lemma Gr.Atm(h:Gr P D n C B Z W)(hf:f.Ag P)(hy:Y⊆P)
  (hr:RI S f P n K W p d)(y:B3 S f Y A V)(hg:¬QG S f Y n K p (d+1))
  (ht:Z<=T)(hw:Ex T<=W)(hk:Ex T<=K)
  (hj:J⊆GE V (mK S f A))(hd:n^2<=T*#J)
  (hl:∀i∈J,i5 n V (mK S f A) i.1<T∧i5 n V (mK S f A) i.2<T):∃i∈J,n<=Ex T*wJ V (mK S f A) (mK S f A i.1)∧n<=Ex T*wJ V (mK S f A) (mK S f A i.2):=by
 let v:=mK S f A
 have s:=y.sub.t hy
 have E:=hj.t (Ff ..)
 have F:=E.t (fp s s)
 obtain⟨I,G,H,a,b,M,hb',hc⟩:=bnp hl h.pos hd
 let L:=R4 (T^3)
 let N:=R4 L
 have ht':0<T:=lt_of_lt_of_le (by decide) (h.T4.t ht)
 have q:T<=T^3:=gw (by decide)
 have hu:T^3<=L:=wI (pow_pos ht' 3)
 have w:L<=N:=wI ((pow_pos ht' 3).te hu)
 have hm:N<=Ex T:=gw (by decide:0<30)
 obtain⟨U,hU,hu',X,hx,hX⟩:=h.RWS hf hy hr y hg (ht.t q)
  (w.t (hm.t hw)) (w.t (hm.t hk)) (G.t F) H
  (j:=a) (λi c=>Fm.2 ⟨(Fp.1 (E (G c))).1,(hc i c).1⟩) (M.te q)
 let z:=U.image Pr
 have hI':n^2<=L*#z:=by
  rw[show z=U.image _ from rfl,FI _ PI]
  exact hu'
 have u (i)(c:i∈z):i.swap∈U:=by
  obtain⟨j,hj,rfl⟩:=Fi.1 c;exact hj
 have l (i)(c:i∈z):i.swap∈I:=hU (u i c)
 have o:z⊆V×ˢ V:=by
  intro i c
  obtain⟨M,y⟩:=Fp.1 (E (G (l i c)))
  exact Fp.2 ⟨y,M⟩
 obtain⟨J',x,hd',Y',hy',hY⟩:=h.RWS hf hy hr y hg (ht.t (q.t hu))
  (hm.t hw) (hm.t hk) (o.t (fp s s)) hI'
  (j:=b) (λi c=>Fm.2 ⟨(Fp.1 (o c)).1,(hc _ (l i c)).2⟩) (hb'.te (q.t hu))
 have hs (i)(c:i∈J'):Q (v i.1-v i.2)≠0∧Q (v i.1-v i.2)=S.vO A (f.L4 (s0 i)):=by
  refine⟨?_,y.L5 hf hy (Subset.refl _) _ (o (x c))⟩
  rw[qy]
  exact(Fm.1 (hj (G (l i (x c))))).2
 obtain⟨O,hO,hO',hO''⟩:=h.Lns (g:=λt=>S.vO A (f.L4 t))
  (ht.t (q.t (hu.t w))) (hm.t hw)
  (x.t (o.t (fp s s))) hd' hs (X:=Y') (Y:=X)
  (λi c=>Fp.2 ⟨hY _ c,hX _ (u i (x c))⟩) hy' hx
 obtain⟨i,c⟩:=eY h.pos hO'
 have hh:=(let e:=hO'';let k:=(Fc s).t h.card.le;let m:=h.pos;let r:=hO.t (x.t o);show n<=(N^30)*wJ V v (v i.1)∧n<=(N^30)*wJ V v (v i.2) by
  obtain⟨x,y,e⟩:=e
  rw[(e i c).1,(e i c).2]
  constructor
  ·have hs:O⊆V.filter (λo=>v o=x)×ˢ V:=λj a=>Fp.2
    ⟨Fm.2 ⟨(Fp.1 (r a)).1,(e _ a).1⟩,(Fp.1 (r a)).2⟩
   have hc:=hO'.t (Nm _ (Fc hs))
   rw[sq,FC,←mul_assoc] at hc
   exact NO (hc.t (Nm _ k)) m
  have hs:O⊆V×ˢ V.filter (λq=>v q=y):=λj a=>Fp.2
   ⟨(Fp.1 (r a)).1,Fm.2 ⟨(Fp.1 (r a)).2,(e _ a).2⟩⟩
  have hc:=hO'.t (Nm _ (Fc hs))
  rw[sq,FC,mul_comm #V,←mul_assoc] at hc
  exact NO (hc.t (Nm _ k)) m)
 exact⟨i.swap,G (l _ (x (hO c))),hh.2,hh.1⟩
end
section
def H3 V(v:Complex->Pt F)(n T:Nat)(i:P1):=n<=T*wJ V v (v i.1)∧n<=T*wJ V v (v i.2)
def DU(S:SG E F) f Y n T:=∃(A:B2 E)(V:Finset Complex),B3 S f Y A V∧∃i∈GE V (mK S f A),H3 V (mK S f A) n T i
structure Wn(n K Z W:Nat):Prop where
 sta:Z^442261<=gS n+1
 finish:gS (Ex (gS n+1))<Z^442261
 d1:Ex (gS n+1)<=K
 Dns:Ex (Z^442261)<=K
 oO:K<=W
omit [Fintype F] in
lemma DU.mono(h:DU S f Y n T)(y:Y⊆P)(g:T<=K):DU S f P n K:=by
 let⟨A,V,c,i,H,x,a⟩:=h
 exact⟨A,V,⟨c.sub.t y,c.i0⟩,i,H,x.t (Nl _ g),a.t (Nl _ g)⟩
lemma Gr.Ia(h:Gr P D n C B Z W)(Q:F1 f P)(y:Y⊆P) (x:RI S f P n K W p d)(hd:n<=Z*#Y)(I:Wn n K Z W):QG S f Y n K p (d+1)∨DU S f Y n (Ex (Z^442261)):=by
 by_cases t:QG S f Y n K p (d+1)
 ·exact Or.inl t
 right
 let T:=Z^442261
 let M:=gS n+1
 have q:Z<=T:=gw (by decide)
 have w:2*Z^442260<=T:=ud h.T4 (by decide)
 have u:Z^442260<=W:=by
  have s:T<=Ex T:=have g:0<T:=lt_of_lt_of_le (by decide) (h.T4.t q);have a:=wI (pow_pos g 3);have l:=wI ((pow_pos g 3).te a);(gw (by decide:0<3)).t (a.t (l.t (gw (by decide:0<30))))
  exact(Nt _ (by decide:0<2)).t (w.t (s.t (I.Dns.t I.oO)))
 obtain⟨A,V,O,j,z⟩:=h.S7 S Q y hd u
 have o:B3 S f Y A V:=⟨O,j⟩
 let v:=mK S f A
 let J:=GE V v
 let k:=H3 V v n (Ex M)
 have g (L:Nat)(hl:#J<=2*L):n^2<=T*L:=by
  apply z.t
  exact(Nm _ hl).t (by rw[mul_left_comm,←mul_assoc];exact Nl _ w)
 rcases Et _ _ (λi (_:i∈J)=>Classical.em (k i)) with c|c
 ·obtain⟨i,b,s⟩:=h.Atm Q.ok y x o t q (I.Dns.t I.oO) I.Dns (Ff ..) (g _ c) (λi b=>⟨(Ix (Fm.1 b).2.1).tl I.finish,(Ix (Fm.1 b).2.2).tl I.finish⟩)
  exact⟨A,V,o,i,(Fm.1 b).1,s⟩
 obtain⟨i,b,s⟩:=h.Atm Q.ok y x o t (q.t I.sta) (I.d1.t I.oO) I.d1 (Ff ..) ((g _ c).t (Nl _ I.sta)) (λi b=>⟨Nu (qX ..),Nu (qX ..)⟩)
 exact((Fm.1 b).2 s).elim
end
end
section
open Filter
open NY.Sign (BD step pT Hw Ld)
def Ty n:=gS (gS n)
def oO(n:Nat):=2^(step n^4)
def Lq Z:=Ex (Z^442261)
lemma Tt:fL Ty FT FT:=Ld.cp Ld
lemma log_lt_self n:n<2^(gS n):=NW (by simp) _
lemma Eu:∃e,∀T:Nat,2<=T->Ex T<=T^e:=EY RD.P2.id
lemma yH:∀ᶠ n in FT,gS (Ex (gS n+1))<Ty n^442261:=by
 let⟨e,a⟩:=Eu
 filter_upwards[Tt.e (FE (e+1))] with n g
 let h:0<Ty n:=by omega
 have c:Ex (gS n+1)<=2^(Ty n*e):=(a _ (by have:=Nc (tg 2 n);unfold gS;omega)).t ((Np (log_lt_self _) _).t (pow_mul ..).ge)
 let u:=Sign.LN c
 rw[show gS (2^(Ty n*e))=Ty n*e+1 by rw[gS,nw (by decide:1<2)]] at u
 let i:=nF g h
 rw[mul_add,mul_one] at i
 apply lt_of_lt_of_le _ (p4 h (by decide:2<=442261))
 rw[sq];omega
lemma Gi{n:Nat}(h:Sign.Wn n (step n)):30*((2*oO n)^6)^13<=n∧2*oO n<=2^(step n^6):=by
 let s:=step n
 have l:256<=s:=h.rg
 have p:0<s:=h.pos
 have i:5+(s^4+1)*6*13<=s^6:=by
  have hu:=Nl (s^4) l
  let g:1<=s^4:=pow_pos p _
  let a:s^5<=s^6:=p4 p (by simp)
  rw[show s^5=s*s^4 from pow_succ' ..] at a
  omega
 unfold oO
 rw[←pow_succ',←pow_mul,←pow_mul,←mul_assoc]
 constructor
 ·let c:=Nl (2^((s^4+1)*6*13)) (by decide:30<=2^5)
  rw[←pow_add] at c
  apply le_trans c
  apply h.pow
  exact i.tl (Nh (by omega) (by simp))
 exact NL (by simp) (by grind)
lemma we:∃b:Nat,9<=b∧∀ᶠ n in FT,Wn n (step n^b) (Ty n) (oO n):=by
 let⟨e,w⟩:=Eu
 let b:=10*e+9
 refine⟨b,by unfold b;omega,?_⟩
 filter_upwards[Hw,(show ∀ᶠ n in Filter.atTop,Ty n^442261<=(gS n).succ by
  filter_upwards[Tt.e (Sign.py 442262),Tt.e (Fg 2),FE 0] with n h g i
  have a:=ud g (by decide:442261<442262)
  have l:0<gS n:=Nc _
  have c:2^Ty n<=2*gS n:=by
   unfold Ty gS
   rw[pow_succ']
   exact Nm _ (Nw _ l.ne')
  exact aF (No ((a.t h).t c) (by decide))),yH,Tt.e (Fg 2),pT.e (Sign.py b)] with n W a u h p
 let c:=W.rg
 let U:gS n+1<=step n^10:=by
  let g:=ud (by omega:2<=step n) (by decide:9<10)
  let i:=W.uw
  let o:0<step n^9:=pow_pos W.pos _
  omega
 let l (T:Nat)(h:2<=T)(q:T<=gS n+1):Ex T<=step n^b:=(w _ h).t ((Np (q.t U) _).t ((pow_mul ..).ge.t (NL W.pos (NR ..))))
 have z:2<=Ty n^442261:=h.t (gw (by decide))
 exact⟨a,u,l _ (z.t a) le_rfl,l _ z a,p.t (NL (by decide) (gw (by decide:0<4)))⟩
lemma bd(w:Sign.Wn n (step n))(H:BD (step n) p) (a:2*(1+(1+d*2)*2*13)<step n)[Fintype F] (c:ringChar F=p)(h:rW S f P p d)(g:K<=oO n):RI S f P n K (oO n) p d:=by
 refine⟨c,h,g,(Gi w).2.t H.l7,?_⟩
 have i:=w.rg
 have l:30<=p:=le_trans (by omega:30<=step n) (Nf (n:=step n).le.trans H.ply)
 calc _<=p*((p*(p^d)^2)*(p*(p^d)^2))^13:=Nl _ l
  _=p^(1+(1+d*2)*2*13):=by
   rw[pow_add,pow_one,pow_mul p _,pow_mul p (1+d*2),pow_add,pow_one,pow_mul,sq (p*_)]
  _<=n:=H.P9 w a
end
end
end NY.SH
end
section
open Finset WithZero
open scoped Classical ComplexConjugate
namespace NY.Ob
open NY.SH NY.Ph NY.Sw NY.Sw.oo
open Filter
variable{E F:Type}[Field E][Field F]{K:Type}[Field K][CharZero K] {P V:Finset Complex}{n C d p:Nat}{D:Finset Real}{S:SG K F}
section
omit [CharZero K] in
lemma GX(S:SG K F)(z:Nat):S.v z<=1∧S.r z=z:=by induction z with
 |zero=>simp[S.zero] |succ z ih=>
  rw[NU,NU,S.add ih.1 (map_one S.v).le,ih.2,S.o2]
  exact⟨(S.v.map_add ..).t (max_le ih.1 (map_one _).le),rfl⟩
omit [CharZero K] in
lemma irb(S:SG K F)(z:ℤ):S.v z<=1∧S.r z=z:=by
 obtain⟨a,b,rfl⟩:=(show ∃a b:Nat,z=(a:ℤ)-(b:ℤ) from⟨z.toNat,(-z).toNat,by omega⟩)
 rw[IS,IS,Ic,Ic,Ic,Ic,S.sub (GX S a).1 (GX S b).1,(GX S a).2,(GX S b).2]
 exact⟨S.v.map_sub_le (GX S a).1 (GX S b).1,rfl⟩
end
section
def Low d x:=∃a:Fin (d+1)->ℚ,(∑i,(a i:K)*x^i.1)=0∧∃i,a i≠0
open Polynomial
variable[Fact p.Prime][CharP F p]
def pol(F:Type)[Field F][CharP F p](a:Fin (d+1)->ZMod p):=∑i,monomial i.1 (ZMod.castHom (dvd_refl p) F (a i))
def AH F[Field F] p d[Fact p.Prime][CharP F p]:=(nV:Finset (Fin (d+1)->ZMod p)).biUnion λa=>(pol F a).roots.toFinset
lemma pZ d:#(AH F p d)<=p^(2*d+1):=by
 let h:=(Nf (n:=d)).le.trans (Np (Fact.out:p.Prime).two_le d)
 calc _<=∑ _:Fin (d+1)->ZMod p,d:=fB.trans (Fs λa _=>(Mt _).t ((card_roots' _).t (by
     rw[natDegree_le_iff_coeff_eq_zero]
     intro j h
     rw[pol,finsetSum_coeff]
     exact Fz λi _=>by rw[coeff_monomial_apply,if_neg (by omega)])))
  _=p^(d+1)*d:=by rw[FN,cU,smul_eq_mul,nY,ZMod.card,Fy]
  _<=p^(d+1)*p^d:=Nm _ h
  _=_:=by rw[←pow_add];congr 1;omega
lemma Low.M1{x}(h:Low d x)(P:S.v x<=1):S.r x∈AH F p d:=by
 let⟨a,A,j,J⟩:=h
 let⟨m,_,M⟩:=nV.mi (λi=>S.v (a i:K)) (univ_nonempty (α:=Fin (d+1)))
 let H:=S.v.pos_iff.1 ((S.v.pos_iff.2 (Rat.cast_ne_zero.2 J)).te (M j (FV _)))
 let b (i:Fin (d+1)):=a i/a m
 let B (i):S.v (b i:K)<=1:=by
  rw[show(b i:K)=(a i:K)/a m from Rat.cast_div ..]
  exact S.Dv H (M i (FV _))
 choose c hc using λi=>(let k:=b i;(by
  have b:=GX S k.den
  have m:=irb S k.num
  have e:=S.mul (B i) b.1
  have c:(k.den:K)≠0:=tz.2 k.den_nz
  rw[show(k:K)*k.den=k.num by rw[Rat.cast_def,div_mul_cancel₀ _ c],b.2,m.2] at e
  have A:(k.den:F)≠0:=by
   intro z
   rw[z,mul_zero] at e
   have u:=(CharP.intCast_eq_zero_iff F p _).1 e
   have H:=Nat.dvd_gcd (Int.natCast_dvd_natCast.1 (Int.dvd_natAbs.2 u)) ((CharP.cast_eq_zero_iff F p _).1 z)
   rw[k.reduced.gcd_eq_one] at H
   exact(Fact.out:p.Prime).not_dvd_one H
  refine⟨(k.num:ZMod p)/k.den,?_⟩
  rw[map_div₀,map_intCast,map_natCast,div_eq_iff A,e]:∃a:ZMod p,ZMod.castHom (dvd_refl p) F a=S.r k))
 let f:pol F c≠0:=by
  intro u
  let e:=congrArg (λq:F[X]=>q.coeff m.1) u
  simp only[pol,finsetSum_coeff,coeff_monomial_apply,Fin.val_inj,tQ,FV,if_true,coeff_zero,hc] at e
  rw[show(b m:K)=(a m:K)/a m from Rat.cast_div ..,div_self H,S.o2] at e
  exact one_ne_zero e
 refine Fb.2 ⟨c,FV _,MF.2 ((mem_roots f).2 ?_)⟩
 let g:(∑i,(b i:K)*x^i.1)=0:=by
  simp only[b,Rat.cast_div,div_mul_eq_mul_div,←iU,A,zero_div]
 let w (i:Fin (d+1)):S.v (x^i.1)<=1:=by rw[map_pow];exact pow_le_one₀ zero_le P
 let s:=(let k:=nV;let l:∀i,S.v _<=1:=(λi=>by rw[map_mul];exact mul_le_one₀ (B i) zero_le (w i));show S.r (∑i∈k,(λi=>(b i:K)*x^i.1) i)=∑i∈k,S.r ((λi=>(b i:K)*x^i.1) i) by
  induction k using iO with
  |empty=>simp[S.zero]
  |@insert a k ha ih=>rw[FH ha,S.add (l a) (S.v.map_sum_le λi _=>l i),FH ha,ih])
 rw[g,S.zero] at s
 rw[IsRoot,pol,eval_finsetSum,s]
 exact fc rfl λi _=>by rw[eval_monomial,hc,S.mul (B i) (w i),(λi=>(by induction i with
   |zero=>simp[S.o2]
   |succ i ih=>
    have u:S.v (x^i)<=1:=by rw[map_pow];exact pow_le_one₀ zero_le P
    rw[pow_succ,pow_succ,S.mul u P,ih]:S.r (x^i)=(S.r x)^i))]
end
section
def Th d(u:Complex->K)(P:Finset Complex):=∀x∈P,∀y∈P,∀z∈P,Low d ((u x-u y)/(u z-u y))
variable[Fact p.Prime][CharP F p]
lemma Th.C4{u:Complex->K}(h:Th d u P)(l:V⊆P){A:Ax K} (hi:∀x∈V,S.Hl A (u x)):#(V.image (λx=>S.L3 A (u x)))<=p^(2*d+1):=by
 by_cases s:∃z∈V,∃y∈V,S.L3 A (u z)≠S.L3 A (u y)
 ·obtain⟨z,Z,y,Y,e⟩:=s
  let a:=u z-u y
  have J:=(S.vz a A.ne).1 (by rw[show a=u z-u y from rfl,S.LW (hi z Z) (hi y Y)];exact sub_ne_zero.2 e)
  have H:a≠0:=S.v.pos_iff.1 (J.s ▸ S.v.pos_iff.2 A.ne)
  let g (t:F):=t*(S.L3 A (u z)-S.L3 A (u y))+S.L3 A (u y)
  apply le_trans _ (fl.trans (pZ (F:=F) (p:=p) d):#((AH F p d).image g)<=_)
  apply Fc
  refine ft.2 ?_
  intro x X
  have k:=S.d2 (hi x X) (hi y Y)
  have j:=S.Dv H (k.t J.ge)
  have T:=Low.M1 (S:=S) (p:=p) (h _ (l X) _ (l Y) _ (l Z)) j
  refine Fi.2 ⟨_,T,?_⟩
  change S.r _*(S.L3 A (u z)-S.L3 A (u y))+S.L3 A (u y)=_
  rw[←S.LW (hi z Z) (hi y Y),←S.mul j (S.Dv A.ne J.le),show(u x-u y)/a*((u z-u y)/A.a)=(u x-u y)/A.a from by
    change _*(a/A.a)=_;field_simp,S.LW (hi x X) (hi y Y),sub_add_cancel]
 have L:#(V.image (λx=>S.L3 A (u x)))<=1:=by
  refine nD.2 ?_
  grind
 exact L.t (Nat.one_le_pow _ _ (Fact.out:p.Prime).pos)
lemma n8{f}(S:SG K F) (u:Th d (f0 f) P)(v:Th d (s4 f) P):rW S f P p (2*d+1):=by
 intro V H A i
 let a (x):=S.L3 A.u (f0 f x)
 let b (x):=S.L3 A.v (s4 f x)
 let e:V.image (mK S f A)⊆(V.image a)×ˢ (V.image b):=ft.2 λ_ h=>Fp.2 ⟨FM a h,FM b h⟩
 refine(Fc e).t ?_
 rw[FC,sq]
 exact NM (u.C4 H λx h=>(i _ h).1) (v.C4 H λx h=>(i _ h).2)
end
section
def S0 d x:=∃(L:IntermediateField ℚ K)(_:FiniteDimensional ℚ L),Module.finrank ℚ L<=d∧x∈L
variable{x y z:K}{u:Complex->Complex}
lemma S0.I4(h:S0 d x):IsIntegral ℚ x:=by
 let⟨L,_,_,X⟩:=h
 exact(IsIntegral.of_finite ℚ (⟨x,X⟩:L)).map L.val
lemma S0.rh(X:S0 d x)(Y:S0 d y)(Z:S0 d z):Low (d^3) ((x-y)/(z-y)):=by
 let⟨A,_,b,X⟩:=X
 let⟨B,_,c,Y⟩:=Y
 let⟨C,_,T,Z⟩:=Z
 let L:=A ⊔ B ⊔ C
 let e:Module.finrank ℚ L<=d^3:=((A ⊔ B).finrank_sup_le C).t ((NM ((A.finrank_sup_le B).t (NM b c)) T).t (by rw[pow_succ,sq]))
 let H:A<=L:=le_sup_left.t le_sup_left
 let h:B<=L:=le_sup_right.t le_sup_left
 have a:C<=L:=le_sup_right
 let v (i:Fin ((d^3)+1)):=(⟨((x-y)/(z-y)),(L.div_mem (L.sub_mem (H X) (h Y)) (L.sub_mem (a Z) (h Y)))⟩:L)^i.1
 have e:¬LinearIndependent ℚ v:=by
  intro l
  have H:=l.fintype_card_le_finrank.t e
  rw[Fy] at H
  omega
 obtain⟨a,A,b⟩:=ny.1 e
 refine⟨a,?_,b⟩
 have H:=congrArg L.val A
 simp only[Rat.smul_def,map_sum,map_mul,map_ratCast,map_pow,v,map_zero] at H
 exact H
variable[CharZero E]
lemma wM(f:K→+*E) x:Low d (f x)↔Low d x:=by
 unfold Low
 refine exists_congr λa=>and_congr_left' ?_
 conv_rhs=>rw[←map_eq_zero_iff f f.injective]
 simp
lemma common(h:∀x∈P,S0 d (u x)):∃(L:Subfield Complex)(_:NumberField L),∀x∈P,u x∈L∧conj (u x)∈L:=by
 let W:=(P.image u)∪P.image (λx=>conj (u x))
 let T:∀w∈(W:Set Complex),IsIntegral ℚ w:=by
  intro w S
  rcases fU.1 S with X|X<;>obtain⟨x,a,rfl⟩:=Fi.1 X
  ·exact(h x a).I4
  exact(h x a).I4.map (starRingEnd Complex).toRatAlgHom
 let L:=IntermediateField.adjoin ℚ (W:Set Complex)
 let _:=IntermediateField.finiteDimensional_adjoin T
 let t:∀w∈W,w∈L.toSubfield:=λ_ h=>IntermediateField.subset_adjoin ℚ _ h
 refine⟨L.toSubfield,?_,λx X=>⟨t _ (Fu _ (FM u X)),t _ (Fr _ (FM _ X))⟩⟩
 let _:=let f:L.toSubfield→+L:=⟨⟨λx=>x,rfl⟩,λ_ _=>rfl⟩;FiniteDimensional.of_injective f.toRatLinearMap (λx y h=>h)
 exact NumberField.mk
end
section
open Cardinal
lemma yD(R E F:Type)[CommRing R][Nontrivial R][Countable R] [Field E][Field F][IsAlgClosed E][IsAlgClosed F] [Algebra R E][Algebra R F][FaithfulSMul R E][FaithfulSMul R F] (H:ℵ₀<#E)(p:#E=#F):∃σ:E≃+*F,∀x:R,σ (algebraMap R E x)=algebraMap R F x:=by
  let⟨s,S⟩:=exists_isTranscendenceBasis R E
  let⟨t,h⟩:=exists_isTranscendenceBasis R F
  let a:=IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ S mk_le_aleph0 H
  let b:=IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ h mk_le_aleph0 (H.trans_eq p)
  let⟨e⟩:=Cardinal.eq.1 (a.s.t (p.t b))
  let _:=IsAlgClosed.isAlgClosure_of_transcendence_basis _ S
  let _:=IsAlgClosed.isAlgClosure_of_transcendence_basis _ h
  let f:=(S.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv R e)).trans h.1.aevalEquiv
  refine⟨IsAlgClosure.equivOfEquiv E F f.toRingEquiv,λx=>?_⟩
  let A:=Algebra.adjoin R (Sr (Subtype.val:s->E))
  let B:=Algebra.adjoin R (Sr (Subtype.val:t->F))
  let c:=IsAlgClosure.equivOfEquiv_algebraMap E F f.toRingEquiv (algebraMap R A x)
  exact c.t (congrArg (algebraMap B F) (f.commutes x))
lemma E9(R:Type)[CommRing R][Nontrivial R][Countable R] (f g:R→+*Complex)(F:fI f)(G:fI g):∃s:Complex≃+*Complex,∀x,s (f x)=g x:=by
 let t (a:R→+*Complex)(h:fI a):let _:=a.toAlgebra
   FaithfulSMul R Complex:=let _:=a.toAlgebra;(faithfulSMul_iff_algebraMap_injective _ _).2 h
 exact @yD R Complex Complex _ _ _ _ _ _ _ f.toAlgebra g.toAlgebra (t f F) (t g G) (mk_complex ▸ aleph0_lt_continuum) rfl
end
section
open IntermediateField Polynomial Cardinal
open scoped IntermediateField
abbrev Zy:=Complex≃+*Complex
def My d x:=∃s:Fin d->Zy,fI (λi=>(s i) x)
lemma m9{x}(h:¬S0 d x):My d x:=by
 by_cases T:IsAlgebraic ℚ x
 ·exact(by
  let L:=ℚ⟮x⟯
  let _:FiniteDimensional ℚ L:=IntermediateField.adjoin.finiteDimensional T.isIntegral
  have _:Countable L:=mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ L).t (max_le mk_le_aleph0 le_rfl))
  have l:Ft (Fin d)<=Ft (L→ₐ[ℚ] Complex):=by
   rw[AlgHom.card,Fy]
   exact le_of_not_ge (λH=>h ⟨L,‹_›,H,IntermediateField.subset_adjoin ℚ _ rfl⟩)
  obtain⟨f⟩:=Function.Embedding.nonempty_of_card_le l
  choose σ e using λi=>E9 L L.val.toRingHom (f i).toRingHom L.val.injective (f i).injective
  refine⟨σ,λi j heq=>f.injective ?_⟩
  apply IntermediateField.adjoin_algHom_ext ℚ
  intro y b
  have Y:y=x:=b
  subst y
  exact((e i _).s.t heq).t (e j (AdjoinSimple.gen ℚ x)):My d x)
 have _:Countable ℚ[X]:=mk_le_aleph0_iff.1 (Polynomial.cardinalMk_le_max.t (max_le mk_le_aleph0 le_rfl))
 have H (i:Fin d):Transcendental ℚ (x+i.1):=by
  intro e
  have l:=e.sub (isIntegral_algebraMap (R:=ℚ) (A:=Complex) (x:=(i.1:ℚ))).isAlgebraic
  rw[map_natCast,add_sub_cancel_right] at l
  exact T l
 choose σ e using λi=>E9 ℚ[X] (aeval x).toRingHom _ (transcendental_iff_injective.1 T) (transcendental_iff_injective.1 (H i))
 have t (i:Fin d):(σ i) x=x+i.1:=by simpa using e i X
 refine⟨σ,λi j h=>iX ?_⟩
 change(σ i) x=(σ j) x at h
 rw[t,t,add_right_inj] at h
 exact Ni (R:=Complex) h
end
section
variable{ι:Type}[Fintype ι]{G:ι->Zy}{x y:Complex}
def YH(G:ι->Zy) x:=nV.image λi=>G i x
def m0(G:ι->Zy) x y:=(∑i,if G i x=y then(1:Real) else 0)/Ft ι
def square(G:ι->Zy) x:=∑' y,(m0 G x y)^2
def BJ(G:ι->Zy)(σ:Zy)(i:Bool×ι):Zy:=if i.1 then G i.2 else(G i.2).trans σ
lemma Vf(h:y∉YH G x):m0 G x y=0:=by
 let H (i:ι):G i x≠y:=λe=>h (Fi.2 ⟨i,FV _,e⟩)
 simp[m0,H]
lemma BQ(G:ι->Zy) σ x y:m0 (BJ G σ) x y=(m0 G x y+m0 G x (σ.symm y))/2:=by
 simp only[m0,FY,Fintype.sum_bool,BJ,if_true,Bf,if_false,RingEquiv.trans_apply,σ.eq_symm_apply,cP,Fintype.card_bool,nc,NN]
 grind
def cT(G:ι->Zy) V:=∑x∈V,square G x
abbrev cst(G:ι->Zy)(σ:Zy)(X:x∈V)(y:Complex):=show 4*cT (BJ G σ) V+_<=4*cT G V by
 let h:=Fs (s:=V) (λu _=>(by
  let U:=insert y (YH G u∪(YH G u).image σ)
  have T (w)(h:w∉U):m0 G u w=0∧m0 G u (σ.symm w)=0:=by
   refine⟨Vf (λj=>h (fO (Fu _ j))),Vf (λj=>h (fO (Fr _ ?_)))⟩
   exact Fi.2 ⟨_,j,σ.apply_symm_apply _⟩
  have S:(∑z∈U,(m0 G u (σ.symm z))^2)=square G u:=by
   unfold square
   rw[←σ.symm.toEquiv.tsum_eq (λz=>(m0 G u z)^2)]
   exact(tsum_eq_sum (f:=λz=>(m0 G u (σ.symm z))^2) (s:=U) (λw h=>by rw[(T w h).2];norm_num)).s
  have t:(∑z∈U,(m0 G u z)^2)=square G u:=(tsum_eq_sum (f:=λz=>(m0 G u z)^2) (s:=U) (λw h=>by rw[(T w h).1];norm_num)).s
  have H:square (BJ G σ) u=∑z∈U,(m0 (BJ G σ) u z)^2:=tsum_eq_sum (λw h=>by rw[BQ,(T w h).1,(T w h).2];norm_num)
  rw[H]
  apply le_trans (add_le_add_right (iG (f:=λz=>(m0 G u z-m0 G u (σ.symm z))^2) (λz _=>sq_nonneg _) (show y∈U from mI ..)) _)
  rw[fm,←Fd]
  calc _=∑z∈U,(2*(m0 G u z)^2+2*(m0 G u (σ.symm z))^2):=fc rfl λz _=>by rw[BQ];ring
   _<=4*square G u:=by rw[Fd,←fm,←fm,S,t];linarith:4*square (BJ G σ) u+(m0 G u y-m0 G u (σ.symm y))^2<=4*square G u))
 rw[Fd,←fm,←fm] at h
 exact le_trans (add_le_add_right (iG (f:=λu=>(m0 G u y-m0 G u (σ.symm y))^2) (λz _=>sq_nonneg _) X) _) h
lemma smp(V:Finset Complex)(H:0<d):∃(I:Type)(_:Fintype I)(_:Nonempty I)(G:I->Zy),∀x∈V,My d x->∀y,d*#(nV.filter (λi=>G i x=y))<=2*Ft I:=by
 obtain⟨I,f,b,G,T⟩:∃(I:Type)(_:Fintype I)(_:Nonempty I)(G:I->Zy),∀x∈V,∀(σ:Zy)(y:Complex),m0 G x y-m0 G x (σ.symm y)<=(1/↑d):=by
  let A:={a:Real | ∃(I:Type)(_:Fintype I)(_:Nonempty I)(G:I->Zy),a=cT G V}
  have H:A.Nonempty:=⟨_,Unit,inferInstance,inferInstance,λ_=>Rr _,rfl⟩
  have b:BddBelow A:=by
   refine⟨0,?_⟩
   rintro a ⟨I,_,_,G,rfl⟩
   exact sg λx _=>tsum_nonneg λy=>sq_nonneg _
  obtain⟨a,⟨I,i,g,G,rfl⟩,e⟩:=exists_lt_of_csInf_lt H
   (show sInf A<sInf A+(1/↑d)^2/4 by exact lt_add_of_pos_right _ (by positivity))
  refine⟨I,i,g,G,λx X σ y=>?_⟩
  have t:=csInf_le b (show cT (BJ G σ) V∈A from
   ⟨Bool×I,inferInstance,inferInstance,BJ G σ,rfl⟩)
  have f:=cst G σ X y
  by_contra! h
  nlinarith only[f,t,e,(show(0:Real)<1/d by positivity),h]
 refine⟨I,f,b,G,λx X m y=>?_⟩
 rcases(nV.filter (λi=>G i x=y)).eN with e|⟨j,J⟩
 ·simp[e]
 obtain⟨σ,a⟩:∃σ:Zy,m0 G x (σ x)<=1/(d:Real):=by
  let⟨f,S⟩:=m
  let U:=nV.image λi=>f i x
  let K:#U=d:=by
   rw[show U=nV.image _ from rfl,FI _ S,cU,Fy]
  let k:∑y∈U,m0 G x y<=1:=by
   rw[←(by
    rw[tsum_eq_sum (s:=YH G x) (λ_ m=>Vf m)]
    have e (i:I):G i x∈YH G x:=FM _ (FV i)
    have K:(Ft I:Real)≠0:=by exact_mod_cast fY.ne'
    unfold m0
    rw[←iU,fT]
    simp[e,K]:∑' y,m0 G x y=1)]
   exact Summable.sum_le_tsum U (λy _=>(by unfold m0;positivity))
    (summable_of_ne_finset_zero (s:=YH G x) λ_ m=>Vf m)
  by_contra! e
  let H:=sum_lt_sum_of_nonempty (s:=U) (fC.1 (K.s ▸ H))
   (show ∀y∈U,1/(d:Real)< m0 G x y from λy Y=>by
    obtain⟨i,_,rfl⟩:=Fi.1 Y
    exact e (f i))
  rw[FN,nsmul_eq_mul,K,mul_one_div,div_self (by positivity)] at H
  exact H.ng k
 have e:=T x X (σ.symm.trans (G j)) y
 rw[show(σ.symm.trans (G j)).symm y=σ x from by
  rw[←(Fm.1 J).2];simp] at e
 have h:m0 G x y<=2/(d:Real):=by rw[show(2:Real)=1+1 by norm_num,add_div];linarith
 rw[m0,←sf,FN,nsmul_eq_mul,mul_one,div_le_div_iff₀ (by exact_mod_cast fY) (by positivity),mul_comm] at h
 exact_mod_cast h
end
end NY.Ob
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.AQ
open NY.Ob NY.Sw NY.Sw.oo NY.SH NY.Ph
variable{P V:Finset Complex}{n C d e B k m:Nat}{D:Finset Real} {x y z w t a b c r s:Complex}{i j:P1}
def eW d x:=∃A:Finset Complex,#A<=d∧∀s:Zy,s x∈A
lemma eW.s6(h:eW d x):S0 (d+1) x:=by
 by_contra g
 let⟨f,F⟩:=m9 g
 let⟨A,H,l⟩:=h
 let s:(nV.image _)⊆A:=ft.2 λi _=>l (f i)
 let c:=(Fc s).t H
 rw[FI _ F,cU,Fy] at c
 omega
lemma eW.mono(h:eW d x)(le:d<=e):eW e x:=let⟨A,H,f⟩:=h
 ⟨A,H.t le,f⟩
lemma eW.BA(h:eW d x):eW d (conj x):=let⟨A,H,f⟩:=h
 ⟨A,H,λσ=>f ((starRingAut:Zy).trans σ)⟩
lemma eW.neg(h:eW d x):eW d (-x):=by
 let⟨A,H,f⟩:=h
 exact⟨A.image (-·),fl.trans H,λσ=>by grind⟩
lemma eW.comp(X:eW d x)(Y:eW e y)(f:Complex->Complex->Complex) (F:∀σ:Zy,σ (f x y)=f (σ x) (σ y)):eW (d*e) (f x y):=by
 let⟨A,g,h⟩:=X
 let⟨B,l,H⟩:=Y
 exact⟨(A×ˢ B).image (Function.uncurry f),fl.trans ((FC ..).le.trans (NM g l)),λσ=>by rw[F];exact Fi.2 ⟨(σ x,σ y),Fp.2 ⟨h σ,H σ⟩,rfl⟩⟩
abbrev eW.add(h:eW d x)(Y:eW e y):=h.comp Y (·+·) λσ=>map_add σ x y
abbrev eW.sub(h:eW d x)(Y:eW e y):=h.comp Y (·-·) λσ=>map_sub σ x y
abbrev eW.mul(h:eW d x)(Y:eW e y):=h.comp Y (·*·) λσ=>map_mul σ x y
abbrev eW.div(h:eW d x)(Y:eW e y):=h.comp Y (·/·) λσ=>map_div₀ σ x y
lemma fwn(n:Nat):eW 1 (n:Complex):=⟨{(n:Complex)},by simp,λσ=>by simp⟩
lemma yN(h:¬eW d x):My d x:=by
 by_contra q
 apply h
 let l (A:Finset Complex)(J:∀a∈A,∃σ:Zy,σ x=a):#A<d:=by
  choose! f hf using J
  by_contra! u
  let⟨g⟩:=Function.Embedding.nonempty_of_card_le (α:=Fin d) (β:=A) (by simpa)
  apply q
  refine⟨λi=>f (g i),λi j heq=>g.injective (Subtype.ext ?_)⟩
  exact(hf _ (g i).2).s.t (heq.t (hf _ (g j).2))
 let R:=Sr (λσ:Zy=>σ x)
 let H:R.Finite:=by
  by_contra o
  let⟨A,p,c⟩:=Set.Infinite.exists_subset_card_eq o d
  exact(l A (λ_ X=>p X)).ne c
 exact⟨H.toFinset,(l _ (λ_ X=>H.mem_toFinset.1 X)).le,λσ=>H.mem_toFinset.2 ⟨σ,rfl⟩⟩
end NY.AQ
end
section
open Finset WithZero
open scoped Classical
namespace NY.SH
open NY.RD (Pt Q det lK Sg)
open NY.Ph NY.Sw NY.Sw.oo
variable{E F:Type}[Field E][Field F]{S:SG E F}{f:cH E} {X Y U V P:Finset Complex}{n C B T K M N L H d p k m Z W:Nat} {D:Finset Real}{J J':Finset P1}
variable {v : Valuation E ℤᵐ⁰} {r t w : ℤᵐ⁰}
  {a b c u u' l l' : E} {x y z : ℂ} {A A' : Finset ℂ}
lemma twV(S:SG E F)(o:ringChar F≠2):S.v 2=1:=by
 apply(S.nz _).1
 rw[←one_add_one_eq_two,S.add (map_one S.v).le (map_one S.v).le,S.o2,one_add_one_eq_two]
 exact Ring.two_ne_zero o
lemma v9(h:v a=1):a≠0:=v.pos_iff.1 (h.s ▸ zero_lt_one:0<v a)
def dH (v : Valuation E ℤᵐ⁰) (r : ℤᵐ⁰) : AddSubgroup E where
  carrier := {x | v x ≤ r}; add_mem' := λh e => v.map_add_le h e
  zero_mem' := by simp
  neg_mem' := λ{x} h => by change v (-x) ≤ r; rwa [v.map_neg]
def abel (v : Valuation E ℤᵐ⁰) r := QuotientAddGroup.mk' (dH v r)
lemma Aq:abel v r a=abel v r b↔v (a-b)<=r:=QuotientAddGroup.eq_iff_sub_mem (N:=dH v r)
def yt (v : Valuation E ℤᵐ⁰) (r : ℤᵐ⁰) : Subgroup Eˣ where
  carrier := {x | v x.val = 1 ∧ v (x.val-1) ≤ r}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    refine⟨by rw [Units.val_mul,map_mul,hx.1,hy.1,mul_one],?_⟩
    rw [Units.val_mul, show x.val*y.val-1=x.val*(y.val-1)+(x.val-1) by ring]
    exact v.map_add_le (by rw [map_mul,hx.1,one_mul];exact hy.2) hx.2
  inv_mem' {x} hx := by
    let u:=hx.1
    refine⟨by rw [Units.val_inv_eq_inv_val,v.map_inv,u,inv_one],?_⟩
    rw [Units.val_inv_eq_inv_val,← one_div,div_sub_one (v9 u),v.map_div,u,div_one,
      ← v.map_neg,neg_sub]
    exact hx.2
def Un(a:E):=if h:a≠0 then Units.mk0 a h else 1
lemma vA(h:v a=1):(Un a).val=a:=by rw[Un,dif_pos (v9 h),Units.val_mk0]
def JX v r (a:E):=Additive.ofMul (QuotientGroup.mk' (yt v r) (Un a))
lemma Qq(e:v a=1)(h:v b=1):JX v r a=JX v r b↔v (a-b)<=r:=by
 change(↑(Un a):Eˣ ⧸ yt v r)=↑(Un b)↔_
 rw[QuotientGroup.eq_iff_div_mem]
 change(v _=1∧v _<=r)↔_
 rw[Units.val_div_eq_div_val,vA e,vA h,div_sub_one (v9 h),v.map_div,v.map_div,e,h,div_one,div_one,and_iff_right rfl]
lemma Xr r (h:v a=1)(e:v b=1):JX v r (a/b)=JX v r a-JX v r b:=by
  let g:Un (a/b)=Un a/Un b:=by
    apply Units.ext
    rw[Units.val_div_eq_div_val,vA h,vA e,vA (v:=v) (a:=a/b) (by rw[v.map_div,h,e,div_one])]
  unfold JX
  rw[g,map_div]
  rfl
section
variable{G:Type}[AddCommGroup G]{g:Complex->G}
def amb(X Y:Finset Complex)(g:Complex->G):=∀x∈X,∀y∈Y,∀z∈X,∀w∈Y,s0 (x,y)=s0 (z,w)-> g x-g y=g z-g w∨g x-g y=g w-g z
lemma Gr.L7(h:Gr P D n C B Z W)(hz:Z<=T)(hw:T^3<=W) (I:X⊆P)(Q:Y⊆P)(hd:n<=T*#X)(he:n<=T*#Y) (hg:amb X Y g):∃U⊆X,n<=T^90*#U∧∀x∈U,∀y∈U,g x=g y:=by
 let q (i:P1):=g i.1-g i.2
 obtain⟨J,S,s,φ,K⟩:=(let c:=X×ˢ Y;let f:∀i∈c,∀j∈c,s0 i=s0 j->q i=q j∨q i=-q j:=(by
   rintro⟨x,y⟩ k ⟨z,w⟩ hj hh
   obtain⟨j,o⟩:=Fp.1 k
   obtain⟨O,L⟩:=Fp.1 hj
   rw[show-q (z,w)=g w-g z from neg_sub ..]
   exact hg _ j _ o _ O _ L hh);show ∃B⊆c,#c<=2*#B∧∃φ:Real->G,∀i∈B,q i=φ (s0 i) by
  have he (d:Real):∃t,∀i∈c,s0 i=d->q i=t∨q i=-t:=by
   by_cases hd:∃j∈c,s0 j=d
   ·obtain⟨j,hj,O⟩:=hd
    exact⟨q j,λi k e=>f i k j hj (e.t O.s)⟩
   exact⟨0,λi k e=>(hd ⟨i,k,e⟩).elim⟩
  choose φ K using he
  rcases Et _ _ (λi (k:i∈c)=>K _ _ k rfl) with o|o
  ·exact⟨_,Ff ..,o,φ,λ_ k=>(Fm.1 k).2⟩
  exact⟨_,Ff ..,o,λd=>-φ d,λ_ k=>(Fm.1 k).2⟩)
 rw[FC] at s
 have hh:n^2<=T^3*#J:=by
  calc _<=(T*#X)*(T*#Y):=by rw[sq];exact NM hd he
   _=T^2*(#X*#Y):=by ring
   _<=T^2*(2*#J):=Nm _ s
   _<=_:=by
    rw[←mul_assoc,mul_comm (T^2)]
    exact Nl _ (ud (h.T4.t hz) (by decide))
 obtain⟨V,l,A,a,b,E⟩:=h.F8 (a:=g) (b:=λz=>-g z) (φ:=φ) (hz.t (gw (by decide))) hw (S.t (fp I Q)) hh (λi k=>by rw[←sub_eq_add_neg];exact K i k)
 obtain⟨U,F,H,e⟩:=kL g h.card h.pos I (l.t (S.t (fp (Subset.refl _) Q))) A (λi k=>(E _ k).1)
 exact⟨U,F,by rw[←pow_mul] at H;exact H,λx I y Q=>(e _ I).t (e _ Q).s⟩
end
def du(f:cH E) x y:=f0 f x-f0 f y
def dv(f:cH E) x y:=s4 f x-s4 f y
def r6 (v : Valuation E ℤᵐ⁰) f x y := max (v (du f x y)) (v (dv f x y))
def uM v (f:cH E)(X:Finset ℂ) r:=∀x∈X,∀y∈X,r6 v f x y<=r
def Tub (v : Valuation E ℤᵐ⁰) f (X : Finset ℂ) a r :=
  ∀ x ∈ X, ∀ y ∈ X, v (dv f x y - a*du f x y) ≤ r
lemma F1.Sq(F:F1 f P)(h:x∈P)(e:y∈P):f.L4 (s0 (x,y))=du f x y*dv f x y:=F.ok x h y e
lemma Ww{s} (h:t*w<=s*r)(S:s<=max t w):t<=r∨w<=r:=by
  let g:=h.t (mul_le_mul_left S _)
  by_contra! e
  rcases le_total t w with i|i
  · rw[max_eq_right i,mul_comm w] at g
    exact e.1.ng ((mul_le_mul_iff_left₀ (lt_of_le_of_lt zero_le e.2)).1 g)
  rw[max_eq_left i] at g
  exact e.2.ng ((mul_le_mul_iff_right₀ (lt_of_le_of_lt zero_le e.1)).1 g)
lemma XT(i:v 2=1)(q:v a=1) (U:v (l-a*u)<=r)(o:v (l'-a*u')<=r)(h:u*l=u'*l'):v (u-u')<=r∨v (u+u')<=r:=by
 apply Ww (s:=max (v u) (v u'))
 ·have e:=v.map_sub_le (g:=max (v u) (v u')*r) (x:=u'*(l'-a*u')) (y:=u*(l-a*u)) (by rw[map_mul];exact mul_le_mul' (le_max_right ..) o) (by rw[map_mul];exact mul_le_mul' (le_max_left ..) U)
  rw[show u'*(l'-a*u')-u*(l-a*u)=a*((u-u')*(u+u')) by
   linear_combination-h,map_mul,q,one_mul,map_mul] at e
  exact e
 apply max_le
 ·have j:=v.map_add (u-u') (u+u')
  rwa[show u-u'+(u+u')=2*u by ring,map_mul,i,one_mul] at j
 have j:=v.map_sub (u+u') (u-u')
 rwa[show u+u'-(u-u')=2*u' by ring,map_mul,i,one_mul,max_comm] at j
section
variable{G s q:E}
structure AJ (v : Valuation E ℤᵐ⁰) (c G q : E) (r : ℤᵐ⁰) : Prop where
  norm : v q = 1
  eR : v (q-1) < 1
  Gf : v (c*(q-1)^2+G*q) ≤ v (q-1)*r
lemma Rtr(U:v u=1)(h:v u'=1)(g:v (u-u')<1) (j:v (u*l-c)<=r)(o:v (u'*l'-c)<=r) (e:G=(u-u')*(l-l')):AJ v c G (u/u') r:=by
 have i:=v9 h
 have V:v (u/u')=1:=by rw[v.map_div,U,h,div_one]
 refine⟨V,by rw[div_sub_one i,v.map_div,h,div_one];exact g,?_⟩
 rw[e,show c*(u/u'-1)^2+(u-u')*(l-l')*(u/u')=(u/u'-1)*((u*l-c)-(u/u')*(u'*l'-c)) by field_simp;ring,map_mul]
 exact mul_le_mul_right (v.map_sub_le j (by rw[map_mul,V,one_mul];exact o)) _
lemma AJ.KB(h:AJ v c G q r)(e:v 2=1) s:v (q-1)<=max (v (q-s)) (v (q*s-1)):=by
 let u:=by
  let g:=v.map_sub_eq_of_lt_right (show v (-(q-1))<v 2 by
   rw[v.map_neg,e];exact h.eR)
  rw[show-(q-1)-(2:E)=-(q+1) by ring,v.map_neg,e] at g
  exact g
 let i:=v.map_add (q*(q-s)) (q*s-1)
 rwa[show q*(q-s)+(q*s-1)=(q-1)*(q+1) by ring,map_mul,u,mul_one,map_mul,h.norm,one_mul] at i
lemma rts(h:v 2=1)(C:v c=1) (i:AJ v c G q r)(S:AJ v c G s r):v (q-s)<=r∨v (q-s⁻¹)<=r:=by
 have j:v (q-s⁻¹)=v (q*s-1):=by
  rw[←mul_one (v _),←S.norm,←map_mul,sub_mul,inv_mul_cancel₀ (v9 S.norm)]
 rw[j]
 apply Ww (s:=max (v (q-1)) (v (s-1)))
 ·have o:=v.map_sub_le (g:=max (v (q-1)) (v (s-1))*r) (x:=s*(c*(q-1)^2+G*q)) (y:=q*(c*(s-1)^2+G*s)) (by rw[map_mul,S.norm,one_mul];exact i.Gf.t (mul_le_mul_left (le_max_left ..) _)) (by rw[map_mul,i.norm,one_mul];exact S.Gf.t (mul_le_mul_left (le_max_right ..) _))
  rwa[show s*(c*(q-1)^2+G*q)-q*(c*(s-1)^2+G*s)=c*((q-s)*(q*s-1)) by ring,map_mul,C,one_mul,map_mul] at o
 apply max_le (i.KB h _)
 have e:=S.KB h q
 rwa[←v.map_neg (s-q),neg_sub,mul_comm s] at e
end
structure OB (v : Valuation E ℤᵐ⁰) (f : cH E) (X Y : Finset ℂ) : Prop where
  ll : ∀ x ∈ X, ∀ y ∈ X, r6 v f x y < 1
  right : ∀ x ∈ Y, ∀ y ∈ Y, r6 v f x y < 1
  c3 : ∀ x ∈ X, ∀ y ∈ Y, v (du f x y)=1 ∧ v (dv f x y)=1
lemma v8 (v : Valuation E ℤᵐ⁰) a b : v (a-b)=v (b-a) := by
  rw [← v.map_neg,neg_sub]
lemma OB.f1(h:OB v f X Y):OB v f Y X:=by
 refine⟨h.right,h.ll,?_⟩
 intro x e y g
 rw[du,dv,v8 v,v8 v (s4 f x)]
 exact h.c3 _ g _ e
lemma OB.sub(h:OB v f X Y)(i:U⊆X)(j:V⊆Y):OB v f U V:=⟨λ_ e _ g=>h.ll _ (i e) _ (i g),λ_ e _ g=>h.right _ (j e) _ (j g),λ_ e _ g=>h.c3 _ (i e) _ (j g)⟩
lemma Gr.S4{G:Type}[AddCommGroup G]{g l:Complex->G}{φ:Real->G} (h:Gr P D n C B Z W)(I:Z<=T)(Q:T^2<=W) (j:X⊆P)(o:Y⊆P)(hd:n<=T*#X)(he:n<=T*#Y) (hg:∀x∈X,∀y∈Y,g x+l y=φ (s0 (x,y))):∃U⊆X,n<=T^60*#U∧∀x∈U,∀y∈U,g x=g y:=by
 have t:n^2<=T^2*#(X×ˢ Y):=by
  rw[sq,sq,FC,mul_mul_mul_comm]
  exact NM hd he
 obtain⟨V,S,q,a,b,s⟩:=h.F8 (a:=g) (b:=l) (φ:=φ) (I.t (gw (by decide))) Q (fp j o) t (λ_ hi=>hg _ (Fp.1 hi).1 _ (Fp.1 hi).2)
 obtain⟨U,O,hu,e⟩:=kL g h.card h.pos j (S.t (fp (Subset.refl _) o)) q (λi hi=>(s _ hi).1)
 exact⟨U,O,by grind,λx j y o=>(e _ j).t (e _ o).s⟩
abbrev DN(e:0<n)(h:n<=T*#X):=fC.1 (Ns (e.te h))
def Fit (v : Valuation E ℤᵐ⁰) f (X Y : Finset ℂ) a r :=
  ∀ x ∈ X, ∀ y ∈ Y, v (dv f x y - a*du f x y) ≤ r
lemma Gr.D6(h:Gr P D n C B Z W)(hf:F1 f P)(j:v 2=1)
  (hz:Z<=T)(hw:T^270<=W)(O:X⊆P)(hy:Y⊆P)
  (hd:n<=T*#X)(he:n<=T*#Y)(ho:OB v f X Y)
  (ha:v a=1)(hr:r<1)(ht:Fit v f X Y a r):∃U⊆X,n<=T^8100*#U∧uM v f U (r^2):=by
 let g (x:Complex):=abel v (r^2) (s4 f x+a*f0 f x)
 have heq (x y:Complex):g x-g y=abel v (r^2) (dv f x y+a*du f x y):=by
  unfold g
  rw[←map_sub];congr 1;unfold du dv;ring
 have S:amb X Y g:=by
  intro x i y e z o w q G
  have J:=(hf.Sq (O i) (hy e)).s.t
   ((congrArg f.L4 G).t (hf.Sq (O o) (hy q)))
  rw[←neg_sub (g z) (g w),heq,heq,Aq,←map_neg,Aq,sub_neg_eq_add]
  let b:=du f x y;let c:=du f z w;let d:=dv f x y;let k:=dv f z w;let m:=(ho.c3 _ i _ e).1;let p:=ht _ i _ e;let t:=ht _ o _ q;apply Ww (s:=1)
  ·have g:=v.map_sub_le
    (show v ((d-a*b)^2)<=r^2 by rw[map_pow];exact pow_le_pow_left₀ zero_le p _)
    (show v ((k-a*c)^2)<=r^2 by rw[map_pow];exact pow_le_pow_left₀ zero_le t _)
   rwa[show(d-a*b)^2-(k-a*c)^2=(d+a*b-(k+a*c))*(d+a*b+(k+a*c)) by
     linear_combination-4*a*J,map_mul,←one_mul (r^2)] at g
  have q:v (d+a*b)=1:=by
   have g:=v.map_sub_eq_of_lt_left (show v (-(d-a*b))<v (2*(a*b)) by
    rw[v.map_neg,map_mul,j,one_mul,map_mul,ha,m,mul_one];exact p.tl hr)
   rwa[show 2*(a*b)- -(d-a*b)=d+a*b by ring,map_mul,j,one_mul,map_mul,ha,m,mul_one] at g
  have g:=v.map_add (d+a*b-(k+a*c)) (d+a*b+(k+a*c))
  rwa[show d+a*b-(k+a*c)+(d+a*b+(k+a*c))=2*(d+a*b) by ring,map_mul,j,q,mul_one] at g
 have hp:=h.T4.t hz
 obtain⟨U,K,J,L⟩:=h.L7 hz ((p4 (by omega) (by decide)).t hw)
  O hy hd he S
 have A:Tub v f U (-a) (r^2):=by
  intro x E y F
  rw[neg_mul,sub_neg_eq_add]
  have G:=sub_eq_zero.2 (L _ E _ F)
  rw[heq,←map_zero (abel v (r^2)),Aq,sub_zero] at G
  exact G
 obtain⟨V,H,I,M⟩:=(let b:=U;let c:=r^2;let d:=j;let k:(T^90)^3<=W:=(by rw[←pow_mul,show 90*3=270 from rfl];exact hw);let l:=K.t O;let m:=J;let p:v (-a)=1:=(by rw[v.map_neg,ha]);let s:=A;show ∃U⊆b,n<=(T^90)^90*#U∧uM v f U c by
  let g (x:Complex):=abel v c (f0 f x)
  have he:amb b b g:=by
   intro x i y e z j w o Q
   have J:=(hf.Sq (l i) (l e)).s.t
    ((congrArg f.L4 Q).t (hf.Sq (l j) (l o)))
   unfold g
   simp only[←map_sub,Aq]
   rcases XT d p (s _ i _ e) (s _ j _ o) J with O|O
   ·exact Or.inl O
   right
   rw[←neg_sub (f0 f z) (f0 f w),sub_neg_eq_add]
   exact O
  obtain⟨U,J,M,S⟩:=h.L7 (hz.t (gw (by decide:0<90))) k l l m m he
  refine⟨U,J,M,?_⟩
  intro x i y e
  have u:v (du f x y)<=c:=Aq.1 (S _ i _ e)
  apply max_le u
  have he':v ((-a)*du f x y)<=c:=by rw[map_mul,p,one_mul];exact u
  simpa only[sub_add_cancel] using v.map_add_le (s _ (J i) _ (J e)) he')
 rw[←pow_mul,show 90*90=8100 from rfl] at I
 exact⟨V,H.t K,I,M⟩
structure BC (v : Valuation E ℤᵐ⁰) (f : cH E) (P A A' : Finset ℂ) (n T : ℕ) : Prop where
  f8 : F1 f P
  op : OB v f A A'
  sub : A ⊆ P
  Yu : A' ⊆ P
  main : n ≤ T*#A
  o1 : n ≤ T*#A'
lemma BC.f1(h:BC v f P A A' n T):BC v f P A' A n T:=⟨h.f8,h.op.f1,h.Yu,h.sub,h.o1,h.main⟩
lemma BC.r5(h:BC v f P A A' n T)(e:T<=K):BC v f P A A' n K:=⟨h.f8,h.op,h.sub,h.Yu,h.main.t (Nl _ e),h.o1.t (Nl _ e)⟩
lemma BC.qi(h:BC v f P A A' n T):uM v f (A∪A') 1:=by
 intro x e y g
 rcases fU.1 e with e|e<;>rcases fU.1 g with g|g
 ·exact(h.op.ll _ e _ g).le
 ·exact max_le (h.op.c3 _ e _ g).1.le (h.op.c3 _ e _ g).2.le
 ·exact max_le (h.op.f1.c3 _ e _ g).1.le (h.op.f1.c3 _ e _ g).2.le
 exact(h.op.right _ e _ g).le
def Rc(f:cH E)(A:B2 E):cH E:=⟨λx=>((f0 f x-A.u.o)/A.u.a,(s4 f x-A.v.o)/A.v.a),λt=>f.L4 t/A.s5⟩
lemma reu(f:cH E) A x y:du (Rc f A) x y=du f x y/A.u.a:=by
 change(f0 f x-A.u.o)/A.u.a-(f0 f y-A.u.o)/A.u.a=_
 rw[←sub_div,sub_sub_sub_cancel_right];rfl
lemma Rev(f:cH E) A x y:dv (Rc f A) x y=dv f x y/A.v.a:=by
 change(s4 f x-A.v.o)/A.v.a-(s4 f y-A.v.o)/A.v.a=_
 rw[←sub_div,sub_sub_sub_cancel_right];rfl
lemma F1.re(F:F1 f P) A:F1 (Rc f A) P:=by
 constructor
 ·intro x h y e
  change f.L4 _/A.s5=du (Rc f A) x y*dv (Rc f A) x y
  rw[reu,Rev,F.Sq h e,div_mul_div_comm];rfl
 ·intro x h y e g
  exact F.fst h e (sub_left_inj.1 ((div_left_inj' A.u.ne).1 g))
 ·intro x h y e g
  exact F.snd h e (sub_left_inj.1 ((div_left_inj' A.v.ne).1 g))
 intro x h y e z q i j o
 change du (Rc f A) y x*dv (Rc f A) z x-dv (Rc f A) y x*du (Rc f A) z x≠0
 rw[reu,reu,Rev,Rev,div_mul_div_comm,div_mul_div_comm,mul_comm A.v.a,←sub_div]
 exact div_ne_zero (F.gen _ h _ e _ q i j o) A.vM
section
variable{R:B2 E}
lemma B3.d7(h:B3 S f P R V)(o:x∈V)(q:y∈V):S.r (du (Rc f R) x y)=(mK S f R x).1-(mK S f R y).1∧S.r (dv (Rc f R) x y)=(mK S f R x).2-(mK S f R y).2∧r6 S.v (Rc f R) x y<=1:=by
 unfold r6
 rw[reu,Rev]
 let⟨e,g⟩:=h.i0 _ o
 let⟨i,j⟩:=h.i0 _ q
 exact⟨S.LW e i,S.LW g j,max_le (S.Dv R.u.ne (S.d2 e i)) (S.Dv R.v.ne (S.d2 g j))⟩
lemma B3.eR(h:B3 S f P R V)(i:x∈V)(j:y∈V) (g:mK S f R x=mK S f R y):r6 S.v (Rc f R) x y<1:=by
 let⟨u,v,e⟩:=h.d7 i j
 rw[g,sub_self] at u v
 exact max_lt ((S.sml (max_le_iff.1 e).1).1 u) ((S.sml (max_le_iff.1 e).2).1 v)
end
def lQ(T:Nat):=T^8100
def lq T:=lQ (lQ T)
def LD T:=lq (lq T)
def LF T:=LD (LD T)
lemma UP:T<=lQ T:=gw (by simp)
lemma u6:T<=lq T:=UP.t UP
lemma u4:T<=LD T:=u6.t u6
lemma u8:T<=LF T:=u4.t u4
def CY v (f:cH E) X n T r:=∃U⊆X,n<=T*#U∧uM v f U r
def see v (f:cH E) A A' n T r:=CY v f A n T r∨CY v f A' n T r
lemma CY.i6(h:CY v f X n T r)(e:T<=K):CY v f X n K r:=by
 let⟨U,u,c,g⟩:=h
 exact⟨U,u,c.t (Nl _ e),g⟩
lemma see.i6(h:see v f A A' n T r)(e:T<=K):see v f A A' n K r:=h.imp (λj=>CY.i6 j e) (λj=>CY.i6 j e)
lemma Gr.Snd(h:Gr P D n C B Z W)(hf:BC v f P A A' n T)(g:v 2=1)
  (o:Z<=T)(hw:lQ T<=W)(j:X⊆A)(q:n<=T*#X)
  (hc:CY v f A' n T r):CY v f X n (lQ T) r:=by
 obtain⟨U,S,s,G⟩:=hc
 have Q:=h.T4.t o
 let c:=g;let F:=o;let H:=(p4 (by omega) (by decide:180<=8100)).t hw;let I:=j.t hf.sub;let J:=S.t hf.Yu;let K:=q;let L:=s;let M:=hf.op.sub j S;let N:=G;obtain⟨V,Y,i,e⟩:∃U⊆X,n<=T^5400*#U∧uM v f U r:=by
  obtain⟨z,e⟩:=DN h.pos L
  have Q:=h.T4.t F
  let g (x:Complex):=abel v r (du f x z*dv f x z)
  obtain⟨U,j,S,hg⟩:=h.S4 (g:=g) (l:=λ_=>0) (φ:=abel v r∘f.L4) F
   ((p4 (by omega) (by decide)).t H) I J K L (by
    intro x q y s
    rw[add_zero,Fa,hf.f8.Sq (I q) (J s)]
    exact Aq.2 ((by
     rw[show du f x z*dv f x z-du f x y*dv f x y=du f x z*dv f y z+du f y z*dv f x y by unfold du dv;ring]
     exact v.map_add_le (by rw[map_mul,(M.c3 _ q _ e).1,one_mul];exact le_max_right ..)
      (by rw[map_mul,(M.c3 _ q _ s).2,mul_one];exact le_max_left ..):v (du f x z*dv f x z-du f x y*dv f x y)<=r6 v f y z).t (N _ s _ e)))
  obtain⟨w,i⟩:=DN h.pos S
  have hc:v (du f w z*dv f w z)=1:=by
   rw[map_mul,(M.c3 _ (j i) _ e).1,(M.c3 _ (j i) _ e).2,mul_one]
  obtain⟨V,hV,Y,G⟩:=(let a:=U;let b:=du f w z*dv f w z;let d:=c;let k:(T^60)^3<=W:=(by rw[←pow_mul];exact H);let m:=j.t I;let p:=S;let u:=M.sub j (Subset.refl _);let A:=e;let E:∀x∈a,v (du f x z*dv f x z-b)<=r:=(λx q=>Aq.1 (hg _ q _ i));show ∃U⊆a,n<=(T^60)^90*#U∧uM v f U r by
   let g (x:Complex):=JX v r (du f x z)
   have G {x}(M:x∈a):=(u.c3 x M z A).1
   have q (x y:Complex):du f x z-du f y z=du f x y:=sub_sub_sub_cancel_right ..
   have s (x y:Complex):dv f x z-dv f y z=dv f x y:=sub_sub_sub_cancel_right ..
   have L {x y:Complex}(M:x∈a)(hb:y∈a):AJ v b (f.L4 (s0 (x,y))) (du f x z/du f y z) r:=by
    refine Rtr (G M) (G hb) ?_ (E x M) (E y hb) ?_
    ·rw[q];exact(max_lt_iff.1 (u.ll _ M _ hb)).1
    rw[q,s,hf.f8.Sq (m M) (m hb)]
   have hg:amb a a g:=by
    intro x i y e t j w c hh
    have S:=L i e
    rw[hh] at S
    have Y {x y}(M:x∈a)(hb:y∈a):v (du f x z/du f y z)=1:=(L M hb).norm
    unfold g
    rw[←Xr _ (G i) (G e),←Xr _ (G j) (G c),←Xr _ (G c) (G j),Qq (Y i e) (Y j c),Qq (Y i e) (Y c j)]
    simpa only[inv_div] using rts d hc S (L j c)
   obtain⟨U,S,hc',hg'⟩:=h.L7 (F.t (gw (by decide:0<60))) k m m p p hg
   refine⟨U,S,hc',?_⟩
   intro x i y e
   have hl:=(Qq (G (S i)) (G (S e))).1 (hg' _ i _ e)
   rw[q] at hl
   apply max_le hl
   have Y:=v.map_sub_le (E _ (S i)) (E _ (S e))
   have Q:=v.map_sub_le Y (x:=_) (y:=du f x y*dv f y z)
    (by rw[map_mul,(u.c3 y (S e) z A).2,mul_one];exact hl)
   rwa[sub_sub_sub_cancel_right,←q x y,show du f x z*dv f x z-du f y z*dv f y z-(du f x z-du f y z)*dv f y z=du f x z*(dv f x z-dv f y z) by ring,s,map_mul,G (S i),one_mul] at Q)
  rw[←pow_mul,show 60*90=5400 from rfl] at Y
  exact⟨V,hV.t j,Y,G⟩
 exact⟨V,Y,i.t (Nl _ (p4 (by omega) (by decide:5400<=8100))),e⟩
lemma Gr.fan(h:Gr P D n C B Z W)(F:BC v f P A A' n T)(e:v 2=1) (i:Z<=T)(w:lq T<=W)(o:X⊆A)(j:n<=T*#X) (c:see v f A A' n T r):CY v f X n (lq T) r:=by
 have g:lQ T<=W:=UP.t w
 rcases c with c|c
 ·exact h.Snd (F.r5 UP) e (i.t UP) w o (j.t (Nl _ UP)) (h.Snd F.f1 e i g (Subset.refl _) F.o1 c)
 exact(h.Snd F e i g o j c).i6 UP
lemma Gr.Gy(h:Gr P D n C B Z W)(F:BC v f P A A' n T)(e:v 2=1) (j:Z<=T)(w:lq T<=W)(o:X⊆A∨X⊆A')(i:n<=T*#X) (c:see v f A A' n T r):CY v f X n (lq T) r:=o.elim (λg=>h.fan F e j w g i c) (λg=>h.fan F.f1 e j w g i (Or.symm c))
def TR(f:cH E) x y z:=du f y x*dv f z x-dv f y x*du f z x
def iH(f:cH E) x y:=dv f y x/du f y x
lemma Trc(f:cH E) x y z:TR f x y z=TR f y z x:=by unfold TR du dv;ring
lemma Vv(f:cH E) x y z:TR f y x z=-TR f x y z:=by unfold TR du dv;ring
lemma OB.iH(h:OB v f X Y)(e:x∈X)(g:y∈Y):v (SH.iH f x y)=1:=by
 let⟨u,V⟩:=h.f1.c3 _ g _ e
 rw[SH.iH,v.map_div,u,V,div_one]
lemma OB.byr(h:OB v f A A')(o:x∈A)(q:y∈A') (e:∀z∈X∪Y,v (TR f x y z)<=r):Fit v f X Y (SH.iH f x y) r:=by
 intro b i c C
 have j:=v.map_sub_le (e b (Fu _ i)) (e c (Fr _ C))
 have u:=(h.f1.c3 _ q _ o).1
 have g:TR f x y b-TR f x y c=du f y x*(dv f b c-SH.iH f x y*du f b c):=by
  have e:=v9 u
  unfold TR SH.iH
  field_simp
  unfold du dv;ring
 rwa[g,map_mul,u,one_mul] at j
lemma Ka {M : Finset ℤᵐ⁰} {H : ℤᵐ⁰ → Prop} (i : ∃ t, H t)
    (e : ∀ t, H t → ∃ w ∈ M, H w ∧ w ≤ t) :
    ∃ r, H r ∧ ∀ t, H t → r ≤ t := by
  let⟨t,o⟩ := i
  let⟨w,W,G,_⟩ := e _ o
  let⟨q,j,h⟩ := ei (M.filter H) id ⟨w,Fm.2 ⟨W,G⟩⟩
  refine⟨q,(Fm.1 j).2,?_⟩
  intro u U
  let⟨s,S,v,g⟩ := e _ U
  exact(h s (Fm.2 ⟨S,v⟩)).t g
def TH (v : Valuation E ℤᵐ⁰) f A A' n T r :=
  ∃ x ∈ A, ∃ y ∈ A', ∃ X ⊆ A, ∃ Y ⊆ A', n ≤ T*#X ∧ n ≤ T*#Y ∧
    ∀ z ∈ X ∪ Y, v (TR f x y z) ≤ r
lemma BC.T3(h:BC v f P A A' n T)(i:0<n):∃r,r<1∧TH v f A A' n T r:=by
 let⟨x,e⟩:=DN i h.main
 let⟨y,j⟩:=DN i h.o1
 let⟨z,o,g⟩:=fe (A∪A') (λz=>v (TR f x y z)) ⟨x,Fu _ e⟩
 exact⟨_,(by
  have i {U V}(o:OB v f U V){a b}(g:a∈U)(s:b∈V)(I:z∈U):v (TR f a b z)<1:=by
   obtain⟨hu,hv⟩:=o.f1.c3 _ s _ g
   obtain⟨G,hs⟩:=max_lt_iff.1 (o.ll _ I _ g)
   apply lt_of_le_of_lt (v.map_sub ..)
   grind
  rcases fU.1 o with o|o
  ·exact i h.op e j o
  rw[←v.map_neg,←Vv]
  exact i h.op.f1 j e o),x,e,y,j,A,Subset.refl _,A',Subset.refl _,h.main,h.o1,g⟩
lemma EX(j:T<n)(g:n<=T*#X) x:∃y∈X,x≠y:=by
 by_contra! h
 have e:=g.t (Nm _ (Fc (λy o=>fG.2 (h y o).s)))
 grind
abbrev Ji{p:Complex->Prop}[DecidablePred p][DecidablePred λz=>¬p z] (h:n<=T*#X)(i:2<=T):=by
 let e {k}(g:#X<=2*k):n<=T^2*k:=by
  refine h.t ((Nm _ g).t ?_)
  rw[←mul_assoc,sq]
  exact Nl _ (Nm _ i)
 exact(Et p _ (λz (_:z∈X)=>Classical.em (p z))).imp e e
section
structure Bc where
 pG:Finset Complex
 m5:Complex
variable{I J₁ J₂ I':Bc}
structure XS (v : Valuation E ℤᵐ⁰) (f : cH E) (A A' : Finset ℂ)
    (n T : ℕ) (r : ℤᵐ⁰) (I : Bc) : Prop where
  wH : I.pG ⊆ A ∨ I.pG ⊆ A'
  d1 : n ≤ T*#I.pG
  center : I.m5 ∈ I.pG
  c5 : uM v f I.pG (r^2)
structure Ti (v : Valuation E ℤᵐ⁰) (f : cH E) (P A A' : Finset ℂ)
    (n T : ℕ) (r : ℤᵐ⁰) (I J₁ J₂ : Bc) : Prop where
  Vp : BC v f P A A' n T
  pos : 0 < r
  lt : r < 1
  i : XS v f A A' n T r I
  j : XS v f A A' n T r J₁
  k : XS v f A A' n T r J₂
  AE : r ≤ v (TR f I.m5 J₁.m5 J₂.m5)
abbrev XS.sub(h:XS v f A A' n T r I):=h.wH.elim (λe=>e.t nB) (λe=>e.t sU)
lemma Ti.rB(h:Ti v f P A A' n T r I J₁ J₂):Ti v f P A A' n T r J₁ J₂ I:=⟨h.Vp,h.pos,h.lt,h.j,h.k,h.i,by rw[←Trc];exact h.AE⟩
lemma Ti.swap(h:Ti v f P A A' n T r I J₁ J₂):Ti v f P A A' n T r J₁ I J₂:=⟨h.Vp,h.pos,h.lt,h.j,h.i,h.k,by rw[Vv,v.map_neg];exact h.AE⟩
lemma Ti.SEE(h:Ti v f P A A' n T r I J₁ J₂):see v f A A' n T (r^2):=h.i.wH.imp (λj=>⟨_,j,h.i.d1,h.i.c5⟩) (λj=>⟨_,j,h.i.d1,h.i.c5⟩)
lemma Gr.TRI(h:Gr P D n C B Z W)(hf:BC v f P A A' n T)(e:v 2=1)
  (hz:Z<=T)(hw:LD (T^2)<=W):∃r I J₁ J₂,Ti v f P A A' n (LD (T^2)) r I J₁ J₂:=by
 have S:=h.T4.t hz
 have J:T<=T^2:=gw (by decide)
 have q:=hf.r5 J
 have K:T^2<n:=by
  have:=h.l6
  have k:=u4.t hw
  have l:=h.pos
  omega
 obtain⟨r,E,F,m⟩:∃r,r<1/\TH v f A A' n (T^2) r/\∀t,TH v f A A' n (T^2) t->r<=t:=by
  let M:=((A×ˢ A')×ˢ (A∪A')).image (λi=>v (TR f i.1.1 i.1.2 i.2))
  obtain⟨t,S,Q⟩:=q.T3 h.pos
  obtain⟨r,E,e⟩:=Ka (H:=TH v f A A' n (T^2)) (M:=M) ⟨t,Q⟩ (by
   rintro u ⟨x,G,y,O,X,j,Y,o,q,he,J⟩
   obtain⟨a,w⟩:=DN h.pos q
   obtain⟨z,hz,g⟩:=fe (X∪Y) (λz=>v (TR f x y z))
    ⟨a,Fu _ w⟩
   exact⟨_,Fi.2 ⟨((x,y),z),Fp.2 ⟨Fp.2 ⟨G,O⟩,uu j o hz⟩,rfl⟩,⟨x,G,y,O,X,j,Y,o,q,he,g⟩,J z hz⟩)
  exact⟨r,(e t Q).tl S,E,e⟩
 have k:0<r:=by
  let c:=q
  obtain⟨x,G,y,g,X,j,Y,hY,hd,o,J⟩:=F
  obtain⟨z,i,e⟩:=EX K hd x
  have q {a b}(O:a∈A)(hb:b∈A'):a≠b:=by
   intro o
   have l:=v9 (c.op.c3 a O b hb).1
   exact l (sub_eq_zero.2 (congrArg (f0 f) o))
  have Q:TR f x y z≠0:=c.f8.gen _ (c.sub G) _ (c.Yu g) _ (c.sub (j i))
   (q G g) e (q (j i) g).s
  exact(v.pos_iff.2 Q).te (J z (Fu _ i))
 let L:=lQ (T^2)
 have hk:L<=LD (T^2):=UP.t u6
 obtain⟨X,hx,hd,i⟩:=(let a:=q;let b:=hz.t J;let c:=hk.t hw;let d:=F;show CY v f A n (lQ (T^2)) (r^2) by
  obtain⟨x,o,y,q,X,g,Y,j,O,he,J⟩:=d
  have k:=h.T4.t b
  obtain⟨U,G,F,i⟩:=h.D6 a.f8 e b
   ((p4 (by omega) (by decide:270<=8100)).t c) (g.t a.sub)
   (j.t a.Yu) O he (a.op.sub g j) (a.op.iH o q) E
   (a.op.byr o q J)
  exact⟨U,G.t g,F,i⟩)
 have hs:see v f A A' n L (r^2):=Or.inl ⟨X,hx,hd,i⟩
 have g:lq L<=LD (T^2):=UP
 have s:=(hz.t J).t UP
 have j:=q.r5 UP
 obtain⟨Y,hy,o,h₃⟩:=h.Gy j e s (g.t hw) (Or.inr (Subset.refl _)) j.o1 hs
 obtain⟨x,hx'⟩:=DN h.pos hd
 obtain⟨y,hy'⟩:=DN h.pos o
 obtain⟨U,G,O,hc'⟩:∃U,(U⊆A∨U⊆A')∧n<=T^2*#U∧∀z∈U,r<=v (TR f x y z):=by
  let g (z:Complex):=v (TR f x y z)<r
  rcases Ji (p:=g) hf.main S with i|i
  ·rcases Ji (p:=g) hf.o1 S with o|o
   ·obtain⟨a,j⟩:=DN h.pos i
    obtain⟨z,e,q⟩:=fe (A.filter g∪A'.filter g)
     (λz=>v (TR f x y z)) ⟨a,Fu _ j⟩
    have G:g z:=(fU.1 e).elim (λhf=>(Fm.1 hf).2)
     (λhf=>(Fm.1 hf).2)
    exact(G.ng (m _ ⟨x,(hx hx'),y,(hy hy'),_,Ff ..,_,Ff ..,i,o,q⟩)).elim
   exact⟨_,Or.inr (Ff ..),o,λ_ e=>le_of_not_gt (Fm.1 e).2⟩
  exact⟨_,Or.inl (Ff ..),i,λ_ e=>le_of_not_gt (Fm.1 e).2⟩
 obtain⟨V,hv,hv',hv''⟩:=h.Gy j e s (g.t hw) G
  (O.t (Nl _ UP)) hs
 obtain⟨z,hz'⟩:=DN h.pos hv'
 refine⟨r,⟨X,x⟩,⟨Y,y⟩,⟨V,z⟩,q.r5 u4,k,E,⟨Or.inl hx,hd.t (Nl _ hk),hx',i⟩,⟨Or.inr hy,o.t (Nl _ g),hy',h₃⟩,⟨G.imp (λh=>hv.t h) (λh=>hv.t h),hv'.t (Nl _ g),hz',hv''⟩,hc' z (hv hz')⟩
end
section
variable{I J₁ J₂ I':Bc}
def bl(f:cH E)(I J₁:Bc)(x y:Complex):=du f I.m5 J₁.m5*dv f x y+dv f I.m5 J₁.m5*du f x y
def gV (v : Valuation E ℤᵐ⁰) f I J₁ J₂ x y :=
  max (v (bl f I J₁ x y)) (v (bl f I J₂ x y))
lemma gj v (f:cH E) I J₁ J₂ x y:gV v f I J₁ J₂ x y=gV v f I J₂ J₁ x y:=max_comm ..
lemma bw(f:cH E)(I j:Bc)(x y:Complex):bl f I j x y=-bl f I j y x:=by unfold bl du dv;ring
lemma GU v (f:cH E) I J₁ J₂ x y z:gV v f I J₁ J₂ x z<=max (gV v f I J₁ J₂ x y) (gV v f I J₁ J₂ z y):=by
  let e (J:Bc):bl f I J x z=bl f I J x y-bl f I J z y:=by
    unfold bl du dv;ring
  unfold gV
  rw[e J₁,e J₂]
  exact max_le ((v.map_sub ..).t (max_le_max (le_max_left ..) (le_max_left ..))) ((v.map_sub ..).t (max_le_max (le_max_right ..) (le_max_right ..)))
lemma uX{a b}(h:v a<=1)(e:v b<=t):v (a*b)<=t:=(map_mul ..).le.trans ((mul_le_mul' h e).t (one_mul _).le)
abbrev Ti.e3(h:Ti v f P A A' n T r I J₁ J₂):=h.Vp.qi _ (h.i.sub h.i.center) _ (h.j.sub h.j.center)
lemma Ti.uw(h:Ti v f P A A' n T r I J₁ J₂) x y:gV v f I J₁ J₂ x y<=r6 v f x y:=by
 let⟨u,V⟩:=max_le_iff.1 h.e3
 let⟨e,g⟩:=max_le_iff.1 h.swap.rB.e3
 unfold gV bl r6
 exact max_le (v.map_add_le (uX u (le_max_right ..)) (uX V (le_max_left ..))) (v.map_add_le (uX e (le_max_right ..)) (uX g (le_max_left ..)))
lemma Ti.l7(h:Ti v f P A A' n T r I J₁ J₂)(x y:Complex):r*r6 v f x y<=gV v f I J₁ J₂ x y:=by
 obtain⟨t,S⟩:=max_le_iff.1 h.e3
 obtain⟨e,g⟩:=max_le_iff.1 h.swap.rB.e3
 have i:v _<=gV v f I J₁ J₂ x y:=le_max_left ..
 have j:v _<=gV v f I J₁ J₂ x y:=le_max_right ..
 apply le_trans (mul_le_mul_left h.AE _)
 rw[r6,mul_max,←map_mul,←map_mul]
 apply max_le
 ·rw[show TR f I.m5 J₁.m5 J₂.m5*du f x y=du f I.m5 J₁.m5*bl f I J₂ x y-du f I.m5 J₂.m5*bl f I J₁ x y by
    unfold bl TR du dv;ring]
  exact v.map_sub_le (uX t j) (uX e i)
 rw[show TR f I.m5 J₁.m5 J₂.m5*dv f x y=dv f I.m5 J₂.m5*bl f I J₁ x y-dv f I.m5 J₁.m5*bl f I J₂ x y by
   unfold bl TR du dv;ring]
 exact v.map_sub_le (uX g i) (uX S j)
def Dd(f:cH E) x y z:=f.L4 (s0 (x,z))-f.L4 (s0 (y,z))
abbrev dDr(f:cH E)(x y z:Complex):=show Dd f x y z=_ by rw[Dd,sy x,sy y]
abbrev Ti.sub(h:Ti v f P A A' n T r I J₁ J₂):=h.i.sub.t (uS h.Vp.sub h.Vp.Yu:A∪A'⊆P)
lemma Ti.vK(h:Ti v f P A A' n T r I J₁ J₂) (o:x∈I.pG)(q:y∈I.pG)(e:z∈J₁.pG):v (Dd f x y z-bl f I J₁ x y)<=r*gV v f I J₁ J₂ x y:=by
 let g {x:Complex}(s:x∈I.pG):=max_le_iff.1 (h.i.c5 _ s _ h.i.center)
 let⟨G,O⟩:=max_le_iff.1 (h.j.c5 _ e _ h.j.center)
 rw[Dd,h.Vp.f8.Sq (h.sub o) (h.rB.sub e),h.Vp.f8.Sq (h.sub q) (h.rB.sub e)]
 rw[show du f x z*dv f x z-du f y z*dv f y z-bl f I J₁ x y=(dv f x I.m5-dv f z J₁.m5)*du f x y+(du f y I.m5-du f z J₁.m5)*dv f x y by
  unfold bl du dv;ring]
 refine le_trans (b:=r^2*r6 v f x y) (v.map_add_le ?_ ?_) ?_
 ·rw[map_mul]
  exact mul_le_mul' (v.map_sub_le (g o).2 O) (le_max_left ..)
 ·rw[map_mul]
  exact mul_le_mul' (v.map_sub_le (g q).1 G) (le_max_right ..)
 rw[sq,mul_assoc]
 exact mul_le_mul_right (h.l7 ..) _
lemma Ti.wk(h:Ti v f P A A' n T r I J₁ J₂) (g:x∈I.pG)(i:y∈I.pG)(j:z∈J₁.pG):v (Dd f x y z)<=gV v f I J₁ J₂ x y:=by
 have e:=(h.vK g i j).t ((mul_le_mul_left h.lt.le _).t (one_mul _).le)
 simpa[sub_add_cancel] using v.map_add_le e (show v _<=gV v f I J₁ J₂ x y from le_max_left ..)
def KL (v : Valuation E ℤᵐ⁰) f (X : Finset ℂ) x y t :=
  ∃ a : E, v a=t ∧ ∀ z ∈ X, v (Dd f x y z-a) < t
lemma Ti.Lea(h:Ti v f P A A' n T r I J₁ J₂)(j:x∈I.pG)(o:y∈I.pG) (q:0<gV v f I J₁ J₂ x y):KL v f J₁.pG x y (gV v f I J₁ J₂ x y)∨KL v f J₂.pG x y (gV v f I J₁ J₂ x y):=by
 have g:=mul_lt_mul_of_pos_right h.lt q
 rw[one_mul] at g
 rcases le_total _ (v _) with e|e
 ·right
  exact⟨_,(max_eq_right e).s,λ_ i=>(h.swap.rB.vK j o i).tl (by rw[gj];exact g)⟩
 exact Or.inl ⟨_,(max_eq_left e).s,λ_ i=>(h.vK j o i).tl g⟩
lemma KL.vO(g:KL v f X x y t)(i:z∈X):v (Dd f x y z)=t:=by
 let⟨a,h,u⟩:=g
 let e:=v.map_sub_eq_of_lt_left (show v (-(Dd f x y z-a))<v a by
  rw[v.map_neg,h];exact u _ i)
 rwa[show a- -(Dd f x y z-a)=Dd f x y z by ring,h] at e
structure Qn (v : Valuation E ℤᵐ⁰) (f : cH E) (A A' : Finset ℂ) (n K : ℕ)
    (t : ℤᵐ⁰) : Prop where
  h5 : see v f A A' n K t
  L6 : ∀ s, see v f A A' n K s → t ≤ s
lemma CY.r2(h:CY v f X n K t)(s:0<n):∃x∈X,∃y∈X,CY v f X n K (r6 v f x y)∧r6 v f x y<=t:=by
 let⟨U,u,c,G⟩:=h
 let e:=DN s c
 let⟨i,H,q⟩:=fe _ (λi=>r6 v f i.1 i.2) (e.product e)
 let⟨g,j⟩:=Fp.1 H
 exact⟨i.1,u g,i.2,u j,⟨U,u,c,λa e b o=>q (a,b) (Fp.2 ⟨e,o⟩)⟩,G _ g _ j⟩
lemma CY.p7(h:CY v f X n K t)(g:K<n)(F:F1 f P)(i:X⊆P):0<t:=by
 let⟨U,u,c,q⟩:=h
 let⟨x,e⟩:=DN (NZ g) c
 let⟨y,j,o⟩:=EX g c x
 exact lt_of_not_ge (λs=>o ((by
   apply F.fst (i (u e)) (i (u j))
   exact sub_eq_zero.1 (not_ne_iff.1 (λh=>(max_le_iff.1 ((q _ e _ j).t s)).1.not_gt (v.pos_iff.2 h))):x=y)))
lemma see.qL(h:see v f A A' n K t)(s:0<n):∃w,Qn v f A A' n K w:=by
 let M:=((A∪A')×ˢ (A∪A')).image (λi=>r6 v f i.1 i.2)
 let⟨r,G,j⟩:=Ka (H:=see v f A A' n K) (M:=M) ⟨t,h⟩ (by
  rintro u (Q|Q)
  ·let⟨x,o,y,q,e,g⟩:=CY.r2 Q s
   exact⟨_,Fi.2 ⟨(x,y),Fp.2 ⟨Fu _ o,Fu _ q⟩,rfl⟩,Or.inl e,g⟩
  let⟨x,o,y,q,e,g⟩:=CY.r2 Q s
  exact⟨_,Fi.2 ⟨(x,y),Fp.2 ⟨Fr _ o,Fr _ q⟩,rfl⟩,Or.inr e,g⟩)
 exact⟨r,G,j⟩
lemma Qn.pos(q:Qn v f A A' n K t)(F:BC v f P A A' n T)(e:K<n):0<t:=q.h5.elim (λh=>h.p7 e F.f8 F.sub) (λh=>h.p7 e F.f8 F.Yu)
lemma Ti.s5(h:Ti v f P A A' n T r I J₁ J₂)(e:T<=K) (q:Qn v f A A' n K t):t<r:=by
 apply lt_of_le_of_lt (q.L6 _ (h.SEE.i6 e))
 rw[sq]
 exact(mul_lt_mul_of_pos_right h.lt h.pos).trans_eq (one_mul _)
lemma Qn.Kw(O:Qn v f A A' n K t)(G:0<n) (Q:U⊆A∨U⊆A')(hr:∀x∈U,∀y∈U,r6 v f x y<t):K*#U<n:=by
 by_contra! h
 have o:=DN G h
 obtain⟨i,T,s⟩:=fe _ (λi=>r6 v f i.1 i.2) (o.product o)
 obtain⟨g,j⟩:=Fp.1 T
 have q:=λx g y j=>s (x,y) (Fp.2 ⟨g,j⟩)
 exact(hr _ g _ j).ng (O.L6 _ (Q.imp (λe=>⟨U,e,h,q⟩) (λe=>⟨U,e,h,q⟩)))
def c0 (d : ℂ → ℂ → ℤᵐ⁰) (t : _) x := {y | d y x < t}
def RSD (v : Valuation E ℤᵐ⁰) (t : _) a := {b | v (b-a) < t}
lemma Dq(i:0<t):c0 (gV v f I J₁ J₂) t x=c0 (gV v f I J₁ J₂) t y↔gV v f I J₁ J₂ x y<t:=by
 constructor
 ·intro e
  let g:x∈c0 (gV v f I J₁ J₂) t x:=by
   change gV _ _ _ _ _ x x<t;rwa[(λv f I J₁ J₂ x=>(by simp[gV,bl,du,dv]:gV v f I J₁ J₂ x x=0))]
  rw[e] at g
  exact g
 intro e
 ext z
 exact⟨λh=>(GU v f I J₁ J₂ z x y).tl (max_lt h (by rw[(λv f I J₁ J₂ x y=>(by
   unfold gV
   rw[bw _ _ J₁ x y,bw _ _ J₂ x y,v.map_neg,v.map_neg]:gV v f I J₁ J₂ x y=gV v f I J₁ J₂ y x))];exact e)),λh=>(GU v f I J₁ J₂ z y x).tl (max_lt h e)⟩
lemma rsd(j:0<t):RSD v t a=RSD v t b↔v (a-b)<t:=by
 constructor
 ·intro g
  let e:a∈RSD v t a:=by
   change v (a-a)<t;rwa[sub_self,map_zero]
  rw[g] at e;exact e
 intro g
 let e {x y z:E}(h:v (x-y)<t)(i:v (z-y)<t):v (z-x)<t:=by
  simpa[sub_sub_sub_cancel_right] using(v.map_sub ..).tl (max_lt i h)
 ext z
 exact⟨e (by rw[v8 v];exact g),e g⟩
section
variable{α:Type}[DecidableEq α]{g:Complex->α}
section
def sY(X:Finset Complex)(g:Complex->α) n L:=X.filter (λx=>L*wJ X g (g x)<n)
def TK X(g:Complex->α) n K L:=∀Y⊆X,n<=K*#Y->∃U⊆Y,n<=L*#U∧∀x∈U,∀y∈U,g x=g y
omit [DecidableEq α] in
lemma TK.sub(h:TK X g n K L)(e:Y⊆X):TK Y g n K L:=λ_ hu=>h _ (hu.t e)
lemma TK.Iy(h:TK X g n K L)(q:0<n):K*#(sY X g n L)<n:=by
 by_contra! j
 let⟨U,u,c,o⟩:=h _ (Ff ..) j
 let⟨x,e⟩:=DN q c
 exact(Fm.1 (u e)).2.ng (c.t (Nm _ (Fc (λy i=>Fm.2 ⟨(Fm.1 (u i)).1,o y i x e⟩))))
def Gl X(g:Complex->α) n L:=∀x∈X,n<=L*wJ X g (g x)
abbrev Gl.s3(h:Gl X g n L)(j:0<n)(Q:#X<=n):=by
 let i (z)(q:z∈X.image g):n<=L*wJ X g z:=by
  obtain⟨x,o,rfl⟩:=Fi.1 q;exact h _ o
 let e:=Fs i
 unfold wJ at e
 rw[FN,smul_eq_mul,←fm,←FQ] at e
 exact NO (e.t (Nm _ Q)) j
lemma TK.uk(h:TK X g n K L)(G:0<n)(hd:n<=T*#X) (O:2*T<=K):∃U⊆X,n<=2*T*#U∧Gl U g n L:=by
 let V:=sY X g n L
 let U:=X \ V
 have t:V⊆X:=Ff ..
 refine⟨U,fS,?_,?_⟩
 ·have i:=(Nl #V O).tl (h.Iy G)
  have e:T*#U+T*#V=T*#X:=by
   rw[←mul_add,fa t]
  rw[mul_assoc] at i⊢
  omega
 intro x j
 obtain⟨j,i⟩:=mem_sdiff.1 j
 have q:=le_of_not_gt (λh=>i (Fm.2 ⟨j,h⟩))
 apply q.t (Nm _ (Fc ?_))
 intro y o
 obtain⟨o,e⟩:=Fm.1 o
 refine Fm.2 ⟨mem_sdiff.2 ⟨o,?_⟩,e⟩
 intro s
 have S:=(Fm.1 s).2
 rw[e] at S
 exact S.ng q
lemma Gr.TQ(h:Gr P D n C B Z W)(hg:Ti v f P A A' n T r I J₁ J₂) (e:v 2=1)(G:Z<=K)(hw:LF K<=W)(j:T<=K) (o:0<t)(q:Qn v f A A' n K t):TK I.pG (c0 (gV v f I J₁ J₂) (r*t)) n K (LF K):=λ_ s i=>let a:=o;by
  have o:=hg.s5 j q
  let d:=hg.Vp.r5 j;let k:=G;let l:=u4.t hw;let m:=o.t hg.lt;let p:=q.h5;have g:see v f A A' n (LD K) (t^2):=by
   have i:=u6.t l
   obtain⟨X,S,J,q⟩:=h.fan d e k i (Subset.refl _) d.main p
   obtain⟨Y,L,E,g⟩:=h.fan d.f1 e k i (Subset.refl _) d.o1 (Or.symm p)
   obtain⟨x,j⟩:=DN h.pos J
   obtain⟨y,o⟩:=DN h.pos E
   have hp:=h.T4.t (k.t u6)
   have F:=d.op.sub S L
   obtain⟨U,H,O,G⟩:=h.D6 d.f8 e (k.t u6) ((p4 (by omega) (by decide:270<=8100)).t (UP.t l)) (S.t d.sub) (L.t d.Yu) J E F (F.iH j o) m (let c:=o;by
     have o {U V}(O:OB v f U V){a b z}(j:a∈U)(q:b∈V) (e:z∈U)(p:uM v f U t):v (TR f a b z)<=t:=by
      obtain⟨k,G⟩:=O.f1.c3 _ q _ j
      obtain⟨m,M⟩:=max_le_iff.1 (p _ e _ j)
      apply v.map_sub_le
      ·rw[map_mul,k,one_mul];exact M
      rw[map_mul,G,one_mul];exact m
     apply F.byr j c
     intro z e
     rcases fU.1 e with e|e
     ·exact o F j c e q
     rw[←v.map_neg,←Vv]
     exact o F.f1 c j e g)
   exact Or.inl (CY.i6 (T:=lQ (lq K)) ⟨U,H.t S,O,G⟩ UP)
  obtain⟨U,H,Q,w⟩:=h.Gy (hg.Vp.r5 (j.t u4)) e (G.t u4) (u6.t hw) (hg.i.wH.imp (λh=>s.t h) (λh=>s.t h)) (i.t (Nl _ u4)) g
  refine⟨U,H,Q.t (Nl _ u6),?_⟩
  intro x u y hb
  apply(Dq (mul_pos hg.pos a)).2
  exact((hg.uw _ _).t (w _ u _ hb)).tl (by rw[sq];exact mul_lt_mul_of_pos_right o a)
end
end
section
variable{i j:Nat}
section
def tW T i:=(2*T)^(2^(128*i))
lemma WT(h:T<=K):lQ T<=lQ K:=by
 unfold lQ
 exact pow_le_pow_left₀ (Nz T) h 8100
lemma wm(h:T<=K):lq T<=lq K:=WT (WT h)
lemma xm(h:T<=K):LD T<=LD K:=wm (wm h)
lemma Qm(h:T<=K):LF T<=LF K:=xm (xm h)
lemma Tm(h:0<T)(H:i<=j):tW T i<=tW T j:=NL (by omega) (NL (by simp) (Nm _ H))
lemma LZ(h:0<T):LF T<=T^(2^120):=by
 unfold LF LD lq lQ
 simp[←pow_mul]
 apply NL h;simp
lemma TW:2*T<=tW T i:=gw (pow_pos (by simp) _)
lemma Ts:T<=tW T i:=(Nt _ (by decide:0<2)).t TW
lemma Tx(h:0<T) i:LF (tW T i)^2<=tW T (i+1):=by
 apply le_trans (Np (LZ (h.te Ts)) 2)
 unfold tW
 rw[←pow_mul,←pow_mul]
 apply NL (by omega)
 rw[mul_add,mul_one,pow_add 2 _ 128]
 exact Nm _ (by simp)
def kR v (f : cH E) A A'
 n T (u : ℕ → ℤᵐ⁰) := ∀ j, Qn v f A A' n (tW T j) (u j)
def t4 r (u : ℕ → ℤᵐ⁰) j := if j=0 then 1 else r*u j
variable {s : ℕ → ℤᵐ⁰}
lemma Gr.sZb(h:Gr P D n C B Z W)(w:LF (tW T m)<=W) (e:0<T)(H:i<=m):tW T i<n:=by
 let g:=(Tm e H).t (u8.t w)
 have:=h.l6
 have:=h.pos
 omega
lemma Ti.TZ(h:Ti v f P A A' n T r I J₁ J₂) (g:0<T)(e:kR v f A A' n T s)(H:i<=j):t4 r s j<=t4 r s i:=by
 by_cases J:j=0
 ·rw[show i=j by omega]
 rw[t4,if_neg J,t4]
 split
 ·exact(mul_le_mul' h.lt.le ((h.s5 Ts (e _)).t h.lt).le).t (one_mul _).le
 exact mul_le_mul_right ((e j).L6 _ ((e i).h5.i6 (Tm g H)):(s j)<=(s i)) _
end
end
end
end NY.SH
end
end

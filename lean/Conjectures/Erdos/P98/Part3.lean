import Mathlib
import Conjectures.Erdos.P98.Part2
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
open scoped Classical Pointwise
namespace QL.Additive
variable{G:Type*}[AddCommGroup G][DecidableEq G]
variable{X Y Z A B:Finset G}{n k:Nat}{ε γ P K:Real}
section
def TH(A:Finset G) k:=∀x d:G,d≠0->∀S:Finset Nat,(∀j∈S,x-j•d∈A)->#S<=k
lemma fbr(e:TH A k)(l:Nat){d:G}(D:d≠0)(x:G):#((A×ˢ range l).filter (λt=>t.1+t.2•d=x))<=k:=by
 let T:=(A×ˢ range l).filter (λt=>t.1+t.2•d=x)
 let f:SI Ps (T:Set (G×Nat)):=by
  rintro⟨a,j⟩ h ⟨b,i⟩ c (J:j=i)
  subst i
  let S:=(Fm.1 h).2
  let s:=(Fm.1 c).2
  exact Pe (add_right_cancel (S.t s.s)) rfl
 change #T<=k
 rw[←cI f]
 refine e x d D _ ?_
 intro j g
 obtain⟨⟨a,i⟩,H,rfl⟩:=Fi.1 g
 rw[←(Fm.1 H).2,add_sub_cancel_right]
 exact(Fp.1 (Fm.1 H).1).1
lemma bounded(a:A.Nonempty)(b:1<=K)(h:(#(A-A):Real)<=K*#A) (T:TH A k){l:Nat}(L:(k:Real)*K^5<l):#A<=⌈K^l⌉₊^l:=by
 by_contra! e
 obtain⟨d,D,S⟩:∃d:G,d≠0∧∀j<l,j•d∈(2:Nat)•A-(2:Nat)•A:=by
  choose F hf t using DY a b h l
  choose f m using t
  have B:Ft ((j:Fin l)->↥(F j))<Ft A:=by
   rw[iy,cC]
   simp_rw [cC]
   refine lt_of_le_of_lt ?_ e
   have:=Fj (s:=(nV:Finset (Fin l))) (λj _=>hf j)
   simpa using this
  obtain⟨x,y,e,g⟩:=Fintype.exists_ne_map_eq_of_card_lt (λx:A=>λj=>f j x) B
  refine⟨x.1-y.1,sub_ne_zero.2 (λh=>e (Subtype.ext h)),?_⟩
  intro i C
  let j:Fin l:=⟨i,C⟩
  have H:f j x=f j y:=congrFun g j
  have a:=m j y
  rw[←H] at a
  rw[smul_sub]
  exact Xi (m j x) a
 have H:(0:Real)<#A:=by exact_mod_cast fC.2 a
 have c:(#A:Real)*l<=(k:Real)*#((3:Nat)•A-(2:Nat)•A):=by exact_mod_cast(let f:=T;by
   have h (t:G×Nat)(h:t∈A×ˢ range l):t.1+t.2•d∈(3:Nat)•A-(2:Nat)•A:=by
    obtain⟨f,J⟩:=Fp.1 h
    obtain⟨u,E,v,I,e⟩:=mem_sub.1 (S _ (FR.1 J))
    rw[show(3:Nat)•A=(2:Nat)•A+A from succ_nsmul A 2]
    exact mem_sub.2 ⟨_,mem_add.2 ⟨_,E,_,f,rfl⟩,_,I,by rw[←e];abel⟩
   have H:=card_le_mul_card_image_of_maps_to h k (λx _=>fbr f l D x)
   simpa only[FC,cr] using H)
 have M:=NNRat.cast_mono (K:=Real) (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub a A 3 2)
 push_cast at M
 have E:(#((3:Nat)•A-(2:Nat)•A):Real)<=K^5*#A:=M.t (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ H).2 h) 5) H.le)
 linarith[c.t (mul_le_mul_of_nonneg_left E (by positivity)),mul_lt_mul_of_pos_left L H]
lemma restriction(k:Nat)(c:0<P):∀ᶠ n:Nat in FT,∀{G:Type*}[AddCommGroup G][DecidableEq G](X Y Z:Finset G),#X<=n->#Y<=n->#Z<=n->TH X k->
   (#(LK X Y Z):Real)<P*(n:Real)^2:=by
 obtain⟨l,L⟩:=exists_nat_gt ((k:Real)*(gW P)^5)
 let b:=⌈(gW P)^l⌉₊^l
 obtain⟨N,f⟩:=exists_nat_gt ((b:Real)/(P/4))
 refine eT.2 ⟨N+1,?_⟩
 intro n j G _ _ X Y Z x y z t
 by_contra! h
 have H:0<n:=by omega
 obtain⟨A,e,o,i⟩:∃A⊆X,(P/4)*n<=(#A:Real)∧(#(A-A):Real)<=gW P*#A:=by
  let T:Finset (Multiplicative G):=-Y
  let U:Finset (Multiplicative G):=-Z
  have E:#(LK X Y Z)<=#(NY.Products.LK (G:=Multiplicative G) X T U):=by
    refine card_le_card_of_injOn (fun p:G×G=>(p.1,-p.2)) ?_ ?_
    · intro p K
      obtain⟨K,C⟩:=mem_filter.mp K
      refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp K).1,?_⟩,?_⟩
      · change-p.2∈-Y
        simpa using(mem_product.mp K).2
      · change-p.1+-p.2∈-Z
        simpa[add_comm] using C
    · rintro⟨p,q⟩ _ ⟨r,s⟩ _ e
      change(p,-q)=(r,-s) at e
      simpa using e
  obtain⟨A,a,b,H⟩:=NY.Products.Dw (G:=Multiplicative G) c H (X:=X)
    x (Y:=T) (Z:=U) (by exact(card_neg Y).le.trans y)
    (by exact(card_neg Z).le.trans z) (h.trans (by exact_mod_cast E))
  let B:Finset G:=A
  refine⟨B,a,b,le_trans (Nat.cast_le.mpr (card_le_card ?_)) H⟩
  intro t F
  obtain⟨u,I,v,M,rfl⟩:=mem_sub.mp F
  change(show Multiplicative G from u-v)∈A⁻¹*A
  refine Finset.mem_mul.mpr ⟨_,Finset.mem_inv.mpr ⟨(v:Multiplicative G),M,rfl⟩,(u:Multiplicative G),I,?_⟩
  change-v+u=u-v
  abel
 have d:=by exact H
 have g:=fC.1 (tP.1 ((show 0<P/4*n by positivity).te o))
 have m:#A<=b:=bounded g (le_max_left _ _) i (λx d D S m=>t x d D S (λj J=>e (m j J)):TH A k) L
 have a:(N:Real)<=n:=by exact_mod_cast(by omega)
 have hc:=(div_lt_iff₀ (by positivity)).1 (f.te a)
 linarith[show(#A:Real)<=b by exact_mod_cast m]
end
end QL.Additive
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.Sw.oo
section
open QL.Additive
section
variable{P A B:Finset Complex}{D:Finset Real}{a b c t x y:Complex}{f g:M0}{n C r j m:Nat}
lemma T3(h:cQ P 2)(o:∀t∈A,x+t∈P):TH A 2:=by
 intro z d l S s
 let p:x+z+Complex.I*d≠x+z-Complex.I*d:=by
  intro H
  exact(mul_ne_zero (mul_ne_zero two_ne_zero cZ) l) (by linear_combination H)
 refine le_trans (Fl (λi=>x+(z-i•d)) ?_ ?_) (h _ _ p)
 ·intro i q
  refine Fm.2 ⟨o _ (s i q),?_⟩
  simp only[nsmul_eq_mul]
  rw[show x+z+Complex.I*d-(x+(z-i*d))=((i:Complex)+Complex.I)*d by ring,show x+z-Complex.I*d-(x+(z-i*d))=((i:Complex)-Complex.I)*d by ring]
  let H:‖(i:Complex)+Complex.I‖=‖(i:Complex)-Complex.I‖:=by
   simpa[sub_eq_add_neg] using(Cc ((i:Complex)+Complex.I)).s
  rw[norm_mul,norm_mul,H]
 ·intro i _ k _ e
  simp only[add_right_inj,sub_right_inj,nsmul_eq_mul] at e
  exact Ni (R:=Complex) (mul_right_cancel₀ l e)
def sH(P:Finset Complex) n r:=((P×ˢ P).image λp=>p.1-p.2).filter λt=>n<=r*Ht P (s7 t)
lemma Ih(d:0<n):t∈sH P n r↔n<=r*Ht P (s7 t):=by
 refine⟨λh=>(Fm.1 h).2,λh=>Fm.2 ⟨?_,h⟩⟩
 let H:=Ns (d.te h)
 rw[h9 (Us _)] at H
 let⟨z,Z⟩:=fC.1 H
 let⟨Z,p⟩:=Fm.1 Z
 exact Fi.2 ⟨(a0 (s7 t) z,z),Fp.2 ⟨p,Z⟩,by simp⟩
def Sh P t:=iJ (s7 t) P
lemma OS P a b:#(Sh P a∩Sh P b)=Ht P (s7 (a-b)):=by
 rw[Sh,Sh,←iW (Us (-b)),←gO,←gO]
 rw[show comp _ (s7 a)=s7 (a-b) by simp[comp,s7,sub_eq_add_neg],show comp _ (s7 b)=s7 0 by simp[comp,s7]]
 let e:iJ (s7 0) P=P:=by
  rw[iJ,show a0 (s7 0)=id by funext z;simp,image_id]
 rw[e]
 rfl
lemma JV C j:0<t6 C j:=by unfold t6 t9;simp
lemma Gh(u:SP P D n C)(d:2^m<=n) j (J:#(A.biUnion (Sh P))<=(2^m)^3*n):#A^j<=2^((9*j+3)*m)*(t6 C j*#(sH P n (t6 C j)))^j:=by
 rcases A.eN with h|h
 ·subst A
  rcases NQ j with e|e
  ·simp[e];exact Nat.one_le_iff_ne_zero.2 (by simp)
  ·simp[zero_pow e.ne']
 obtain⟨G,_,_,H,i,S,k⟩:=Ew u.s6 u.pos (λi _=>cy (Us i) u.basic) h (λi S z Z=>Fb.2 ⟨i,S,Z⟩) J d j
 refine H.t (Nm _ (Np (k.t (Nm _ (Fl (λt=>i-t) ?_ ?_))) j))
 ·intro t T
  change i-t∈sH P n _
  rw[Ih ((by simp:0<2^m).te d),←OS]
  exact(Fm.1 T).2
 ·intro s _ t _ H
  exact sub_right_inj.1 H
lemma jf(p:SP P D n C)(j:Nat)(e:0<r) (d:12*2*r<=n)(H:2^lnd 2 1 C r<=n):#(sH P n r)^j<=2^((9*j+3)*lnd 2 1 C r)*(t6 C j*#(sH P n (t6 C j)))^j:=by
 let h:=ja (by decide:0<2) p.basic.f5 p.pos (a:=1) (by rw[p.basic.s3,one_mul]) p.s6 e d (F:=sH P n r) (Y:=Sh P) (λi _=>cy (Us i) p.basic) (λi hi=>(Fm.1 hi).2)
 apply Gh p H
 refine h.t (Nl _ (Nf.le.trans ?_))
 exact NS (by simp) _
end
section
open scoped Pointwise
variable{P A B:Finset Complex}{D:Finset Real}{a b c t x y:Complex}{f g:M0}{n C r j m:Nat}
def DF(P U:Finset Complex):=(P×ˢ P).filter λz=>z.1-z.2∈U
lemma wF(A C:Nat)(s:0<A):∀ᶠ n:Nat in FT,∀(P U:Finset Complex),#P<=n->#U<=C*n->TH P 2-> A*#(DF P U)<n^2:=by
 let T:Real:=1/((A:Real)*(C+1:Real)^2)
 have H:0<T:=by unfold T;bound
 obtain⟨N,k⟩:=eT.1 (restriction.{0} 2 H)
 filter_upwards[Fg N] with n p
 intro P U t hu S
 have M:n<=(C+1)*n:=by rw[add_mul,one_mul];omega
 have X:=t.t M
 have Y:#(-P)<=(C+1)*n:=by rw[card_neg];exact X
 have q:=k _ (p.t M) P (-P) U X Y (by rw[add_mul];omega) S
 have o:#(DF P U)<=#(LK P (-P) U):=by
  apply Fl (λz=>(z.1,-z.2))
  ·intro z h
   obtain⟨h,e⟩:=Fm.1 h
   obtain⟨l,r⟩:=Fp.1 h
   exact Fm.2 ⟨Fp.2 ⟨l,mem_neg.2 ⟨_,r,rfl⟩⟩,by
    change z.1+-z.2∈U
    rwa[←sub_eq_add_neg]⟩
  ·intro a _ b _ J
   simpa[neg_inj,pe] using J
 have d:(#(DF P U):Real)<T*(((C+1)*n:Nat):Real)^2:=lt_of_le_of_lt (by exact_mod_cast o) q
 have i:T*(((C+1)*n:Nat):Real)^2=(n:Real)^2/A:=by
  unfold T
  push_cast
  field_simp
 rw[i,lt_div_iff₀ (by bound),mul_comm] at d
 exact_mod_cast d
lemma SHF(p:SP P D n C)(d:0<n):∃T⊆sH P n r,TH T 2∧#(sH P n r)<=r*#T:=by
 let S:=sH P n r
 let e:#S*n<=r*∑x∈P,#(S.filter λt=>x+t∈P):=by
  rw[swt P S _,fm]
  apply l7
  intro t H
  have:=(Ih d).1 H
  rwa[h9 (Us _),show a0 (s7 t)=(λx=>x+t) from funext (Act t)] at this
 rw[←p.basic.s3,mul_comm #S] at e
 let⟨x,X,h⟩:=pea (F:=P) (fC.1 (by rw[p.basic.s3];exact d)) _ e
 exact⟨_,Ff ..,T3 p.basic.f5 (x:=x) (λt H=>(Fm.1 H).2),h⟩
def t4 r:=2*(r^2*1)
lemma dns(p:SP P D n C)(H:0<n)(d:A⊆sH P n r):#A^2<=t4 r*#(DF A (sH P n (t4 r))):=by
 let e:=Px (F:=A) (X:=Sh P) (r:=r) (h:=1) H (by rw[one_mul];exact p.basic.s3.le:P.card<=1*n) (λi _=>(cy (Us i) p.basic).s3.le) (λi hi=>(Ih H).1 (d hi))
 refine e.t (Nm _ (Fc ?_))
 intro z Z
 let⟨Z,hi⟩:=Fm.1 Z
 exact Fm.2 ⟨Z,(Ih H).2 (by rw[←OS];exact hi)⟩
lemma YT(C:Nat)(J:0<j):∃K:Nat,∀ᶠ n:Nat in FT,∀(P:Finset Complex)(D:Finset Real),SP P D n C->#(sH P n (t6 C j))<=K:=by
 let r:=t6 C j
 let b:=t4 r
 let L:=2^((9*j+3)*lnd 2 1 C b)
 have q:0<r:=JV _ _
 have d:0<b:=by unfold b t4;positivity
 obtain⟨K,o⟩:=eT.1 (wF (r^2*b) (L*r) (nP (pow_pos q _) d))
 refine⟨K,?_⟩
 filter_upwards[Fg (12*2*b),Fg _] with n k e
 intro P D t
 have Y:0<n:=(nP (by decide:0<12*2) d).te k
 let S:=sH P n r
 let Z:=sH P n b
 have p:#Z<=L*r*#S:=by
  have s:#Z^j<=L*(r*#S)^j:=jf t j d k e
  apply le_of_pow_le_pow_left₀ J.ne' (Nz _)
  rw[mul_assoc,mul_pow]
  exact s.t (Nl _ (NS J.ne' _))
 change #S<=K
 by_contra! h
 obtain⟨T,l,H,i⟩:=SHF (r:=r) t Y
 have z:=o #S h.le T Z (Fc l) p H
 apply z.ng
 calc _<=(r*#T)^2:=Np i _
  _=r^2*#T^2:=by rw[mul_pow]
  _<=_:=Nm _ (dns t Y l)
  _=_:=by rw[←mul_assoc]
end
end
section
variable{ι J:Type*}
section
lemma cY{S}{T}[DecidableEq J]{k}(f:ι->J) (t:∀i∈S,f i∈T)(h:∀x∈T,#(S.filter λi=>f i=x)<=k):#S<=#T*k:=have e:=uw _ _ h;by rwa[Fe,FO t] at e
variable{P A B:Finset Complex}{D:Finset Real}{a b c t x y:Complex}{f g:M0}{n C r j m:Nat} {F:Finset M0}
def Rh P n r g:=unit g∧n<=r*Ht P g
lemma Fxd(M:SP P D n C)(v:2*r<=n)(p:0<n) (k:∀g∈F,Rh P n r g)(l:∀g∈F,a0 g c=t):#F<=6*r:=by
 let V:=P.erase c
 let H:=λx g=>a0 g x∈P
 have u (x)(X:x∈V):#(F.filter (H x))<=3:=by
  refine le_trans (Fl (λg=>a0 g x) ?_ ?_) (M.pA t ‖x-c‖)
  ·intro g d
   obtain⟨d,h⟩:=Fm.1 d
   exact Fm.2 ⟨h,by rw[←l g d,pv (k g d).1]⟩
  ·intro f T g k e
   exact EO (fE.1 X).1 e ((l f (Fm.1 T).1).t (l g (Fm.1 k).1).s)
 have L (g)(o:g∈F):n<=2*r*#(V.filter λx=>H x g):=by
  obtain⟨h,q⟩:=k g o
  rw[h9 h] at q
  have i:P.filter (λx=>a0 g x∈P)⊆insert c (V.filter λx=>H x g):=by
   grind
  linarith only[v,q.t (Nm r ((Fc i).t (cL _ _)))]
 apply le_of_mul_le_mul_right _ p
 calc _<=_:=l7 F _ L
  _=2*r*∑x∈V,#(F.filter (H x)):=by rw[←fm,swt]
  _<=_:=Nm _ (uw _ _ u)
  _<=2*r*(n*3):=Nm _ (Nl 3 ((Fc (es _ _)).t M.basic.s3.le))
  _=_:=by ring
def delta a c g:=(1-a)*(a0 g c-c)
def C3 a c g:=Tr a (a0 g c)
lemma Cnj a c g:comp (C3 a c g) g=comp g (Tr a c):=by
 simp[C3,Tr,comp,a0,mul_comm]
 ring
lemma ya(l:SP P D n C)(i:2*r<=n)(H:0<n) (L:∀g∈F,Rh P n r g)(d:a≠1) c:#F<=#(F.image (delta a c))*(6*r):=by
 refine cY _ (λg h=>FM _ h) ?_
 intro z Z
 obtain⟨g,e,rfl⟩:=Fi.1 Z
 apply Fxd (c:=c) (t:=a0 g c) l i H (λf u=>L _ (Fm.1 u).1)
 intro f u
 exact sub_left_inj.1 (mul_left_cancel₀ (sub_ne_zero.2 d.s) (Fm.1 u).2)
lemma JY P(F:Finset M0)(a c:Complex):(F.image (delta a c)).biUnion (Sh (iJ (Tr a c) P))=F.biUnion (λg=>iJ (C3 a c g) P):=by
 ext x
 simp only[Fb,Fi,Sh,(λa c g=>(by
  simp[C3,delta,Tr,comp,s7]
  ring:C3 a c g=comp (s7 (delta a c g)) (Tr a c))),gO]
 constructor
 ·grind
 ·grind
end
end
section
variable{P A B:Finset Complex}{D:Finset Real}{a b c t x y:Complex}{f g:M0}{n C r j m:Nat} {F:Finset M0}
def bz C r:=lnd 2 1 C r
def xE C r:=EB (bz C r) C r
def Iz C r:=EB (xE C r) C r
def tll C r:=12*2*r+Xn (bz C r) r+Xn (xE C r) r
lemma yI(M:SP P D n C)(o:0<C)(k:0<r)
  (i:tll C r<=n)(U:∀g∈F,Rh P n r g):∃Q A:Finset Complex,SP Q D n C∧#F<=(24*r)*#A∧#(A.biUnion (Sh Q))<=(bz C r+Iz C r)*n:=by
 have d:12*2*r<=n:=by unfold tll at i;omega
 by_cases J:∀g∈F,g.1=1
 ·obtain⟨A,e,h⟩:=(show ∃A:Finset Complex,#F=#A∧#(A.biUnion (Sh P))<=bz C r*n by
  have K:∀g∈F,s7 g.2=g:=λg H=>Pe (J _ H).s rfl
  refine⟨F.image Ps,(cI ?_).s,?_⟩
  ·intro g H f L h
   exact Pe ((J _ H).t (J _ L).s) h
  ·refine ja (by decide:0<2) M.basic.f5 M.pos
    (a:=1) (by rw[M.basic.s3,one_mul]) M.s6 k d
    (λi _=>cy (Us _) M.basic) ?_
   intro z Z
   obtain⟨g,H,rfl⟩:=Fi.1 Z
   rw[Sh,K _ H]
   exact(U g H).2)
  exact⟨P,A,M,e.le.trans (Nt _ (by positivity)),h.t (Nl _ (NR ..))⟩
 push Not at J
 let⟨g,h,e⟩:=J
 let⟨c,B⟩:∃c,g=Tr g.1 c:=by
  refine⟨g.2/(1-g.1),Pe rfl ?_⟩
  change g.2=g.2/(1-g.1)-g.1*(g.2/(1-g.1))
  rw[←one_sub_mul,mul_div_cancel₀ _ (sub_ne_zero.2 e.s)]
 let E:=B ▸ U g h
 let m:=g.1;let t:=o;let v:=i;let x:F.Nonempty:=⟨g,h⟩;let T:=E;let⟨G,p,H,l⟩:∃G⊆F,#F<=4*#G∧#((G.image (delta m c)).biUnion (Sh (iJ (Tr m c) P)))<=Iz C r*n:=by
  let X:=λg=>iJ g P
  let Y:=λg=>iJ g (iJ (Tr m c) P)
  let Z:=λg=>iJ (C3 m c g) P
  have H:0<bz C r:=vJ (by decide) (by decide) t k
  have d:0<xE C r:=vJ (by positivity) (by positivity) t (by positivity)
  unfold tll at v
  have E:=(ja (by decide) M.basic.f5 M.pos (by rw[M.basic.s3,one_mul]) M.s6 k (by omega)
    (λg h=>cy ((λg h=>(U g h).1) g h) M.basic) (λg h=>(U g h).2))
  have B:∀g∈F,YJ D n (X g):=λg h=>cy (U g h).1 M.basic
  have l:∀g∈F,YJ D n (Y g):=λg h=>cy (U g h).1 (cy T.1 M.basic)
  have w:∀g∈F,YJ D n (Z g):=λg _=>cy (show unit (C3 m c g) from T.1) M.basic
  obtain⟨S,s,K,p⟩:=Tra H k M.pos M.s6 (by omega) E x B l
   (λg U z h=>Fb.2 ⟨g,U,h⟩) (λg h=>by
    unfold X Y
    rw[iW (U g h).1]
    exact T.2)
  have i:S.Nonempty:=fC.1 (Ns ((fC.2 x).te K))
  obtain⟨G,o,u,q⟩:=Tra d k M.pos M.s6 (by omega) p i
   (Y:=Z) (X:=Y) (λg h=>l g (s h)) (λg h=>w g (s h))
   (λg U z h=>Fb.2 ⟨g,U,h⟩) (λg h=>by
    unfold Y Z
    rw[(λg=>(by
     rw[←gO,←Cnj,gO,iW (show unit (C3 m c g) from T.1),inter_comm]
     rfl:#(iJ (C3 m c g) P∩iJ g (iJ (Tr m c) P))=Ht P g))]
    exact(U g (s h)).2)
  exact⟨G,o.t s,by omega,by rw[JY];exact q⟩
 have I:=ya M (by omega) (by omega) (λf L=>U f (p L)) e c
 exact⟨_,_,(let b:=Tr g.1 c;let j:=E.1;by
  refine⟨cy j M.basic,M.pos,M.s6,?_⟩
  intro c d
  refine le_trans (Fl (a0 (i2 b)) ?_ (inj j.i2).injOn)
   (M.pA (a0 (i2 b) c) d)
  intro z Z
  obtain⟨Z,H⟩:=Fm.1 Z
  obtain⟨a,i,e⟩:=Fi.1 Z
  exact Fm.2 ⟨by rw[←e,u9 j];exact i,by rw[pv j.i2,H]⟩),H.t ((Nm 4 I).t (le_of_eq (by ring))),l.t (Nl _ (ND ..))⟩
abbrev qH(h:unit f)(g:M0)(P:Finset Complex):=show Ht P (comp (i2 f) g)=_ by rw[Ht,gO,←iW h,(λP=>(by
 unfold iJ
 rw[image_image,show a0 f∘a0 (i2 f)=id from funext (rZa h),image_id]:iJ f _=P)),inter_comm]
def uZ P(F:Finset M0):=F.biUnion λg=>iJ g P
lemma dyd(o:0<C)(J:0<j):∃K:Nat,∀ᶠ n:Nat in FT,∀(P:Finset Complex)(D:Finset Real),SP P D n C-> ∀(m:Nat),2^m<=n->∀F:Finset M0,(∀g∈F,unit g)-> #(uZ P F)<=(2^m)^3*n->#F^j<=2^((9*j+3)*m)*K:=by
 let r:=t6 C j;let⟨K,p⟩:∃K:Nat,∀ᶠ n:Nat in FT,∀(P:Finset Complex)(D:Finset Real),SP P D n C-> ∀F:Finset M0,(∀g∈F,Rh P n r g)->#F<=K:=by
  let⟨K,k⟩:∃K:Nat,∀ᶠ n:Nat in FT,∀(P:Finset Complex)(D:Finset Real),SP P D n C->∀(m:Nat),2^m<=n->∀A:Finset Complex,#(A.biUnion (Sh P))<=(2^m)^3*n->#A^1<=2^((9*1+3)*m)*K:=by
   obtain⟨K,k⟩:=YT C (show 0<1 by decide)
   refine⟨(t6 C 1*K)^1,?_⟩
   filter_upwards[k] with n H
   intro P D T m M A h
   exact(Gh T M 1 h).t (Nm _ (Np (Nm _ (H _ _ T)) _))
  let m:=bz C r+Iz C r
  refine⟨24*r*(2^((9*1+3)*m)*K),?_⟩
  filter_upwards[k,Fg (tll C r),Fg (2^m)] with n l H M
  intro P D T F t
  let⟨Q,A,q,h,i⟩:=yI T o (JV C j) H t
  let e:=l _ _ q m M A (i.t (Nl _ (Nf.le.trans (NS (by decide:(3:Nat)≠0) _))))
  rw[pow_one] at e
  exact h.t (Nm _ e)
 refine⟨(t6 C j*K)^j,?_⟩
 filter_upwards[p] with n s
 intro P D T m M F t L
 rcases F.eN with h|h
 ·simp[h,zero_pow J.ne']
 obtain⟨G,l,_,q,i,B,d⟩:=Ew T.s6 T.pos (λi h=>cy (t i h) T.basic) h (λi B z Z=>Fb.2 ⟨i,B,Z⟩) L M j
 let S:=G.filter λk=>n<=t6 C j*#(iJ i P∩iJ k P)
 let H:=t i (l B)
 let Z:#(S.image _)<=K:=by
  refine s P D T _ ?_
  intro z Z
  obtain⟨k,e,rfl⟩:=Fi.1 Z
  let⟨e,d⟩:=Fm.1 e
  exact⟨H.i2.comp (t k (l e)),by rw[qH H];exact d⟩
 rw[FI _ ((by
  intro a b e
  have c (x:Complex):a0 a x=a0 b x:=inj H.i2 ((Vo _ _ _).s.t ((congrArg (λf=>a0 f x) e).t (Vo _ _ _)))
  exact EO zero_ne_one (c 0) (c 1)))] at Z
 exact q.t (Nm _ (Np (d.t (Nm _ Z)) _))
end
section
variable{P A B:Finset Complex}{D:Finset Real}{a b c t x y:Complex}{f g:M0}{n C r j m u:Nat} {F:Finset M0}
lemma Wk(H:0<n)(h:n<=u):∃m:Nat,u<=(2^m)^3*n∧(2^m)^3*n<=8*u:=by
 let e:∃m:Nat,u<=(2^m)^3*n:=⟨u,Nf.le.trans ((NS (by simp) _).t (Nr _ H))⟩
 let m:=tN e
 refine⟨m,tf e,?_⟩
 rcases NQ m with z|z
 ·rw[z,pow_zero,one_pow,one_mul]
  omega
 ·let l:=lt_of_not_ge (aT e (show m-1< m by omega))
  calc
   _=8*((2^(m-1))^3*n):=by
    conv=>lhs;rw[←Nat.sub_add_cancel z,pow_succ]
    ring
   _<=_:=Nm _ l.le
lemma gW(d:0<C)(J:0<j):∃K:Nat,∀ᶠ n:Nat in FT,∀(P:Finset Complex)(D:Finset Real),SP P D n C->∀F:Finset M0,(∀g∈F,unit g)->#F<=n^9->#F^j*n^(3*j+1)<=K*#(uZ P F)^(3*j+1):=by
 obtain⟨K,k⟩:=dyd d J
 refine⟨(K+1)*8^(3*j+1),?_⟩
 filter_upwards[k,Fg 1] with n l H
 intro P D T F t e
 rcases F.eN with h|h
 ·simp[h,zero_pow J.ne']
 obtain⟨m,S,o⟩:=Wk H (by
  obtain⟨g,s⟩:=h
  have e:iJ g P⊆uZ P F:=λ_ z=>Fb.2 ⟨g,s,z⟩
  exact(cy (t g s) T.basic).s3.ge.t (Fc e))
 let i:#F^j<=2^((9*j+3)*m)*(K+1):=by
  rcases le_total (2^m) n with M|M
  ·exact(l P D T m M F t S).t (Nm _ (NC _))
  apply le_trans _ (Nr _ (Nc K))
  calc _<=((2^m)^9)^j:=Np (e.t (Np M _)) _
   _=2^((9*j)*m):=by rw[←pow_mul,←pow_mul];ring_nf
   _<=_:=NL (by decide) (Nl _ (by omega))
 calc _<=_:=Nl _ i
  _=(K+1)*((2^m)^3*n)^(3*j+1):=by
   ring
  _<=(K+1)*(8*#(uZ P F))^(3*j+1):=by gcongr
  _=_:=by rw[mul_pow,mul_assoc]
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
open Filter NY.Sw
variable{D:Finset Real}{C n r K:Nat}
def JO τ(X:Finset Complex) m:=(X×ˢ X).filter λi=>∃g:M0,unit g∧a0 g i.1=τ i.2∧m<=#(iJ g X∩X.image τ)
lemma Ha{f:MG}(h:i∈X×ˢ X)(u:unit g) (e:∀z,a0 g z=τ (f z)){o}(M:m<#(f.aH X o)) (hi:f i.1=i.2):i∈JO τ X m:=by
 refine Fm.2 ⟨h,g,u,by rw[e,hi],M.le.trans ?_⟩
 apply Fl (a0 g) _ (inj u).injOn
 intro z Z
 obtain⟨H,a,_⟩:=Fm.1 Z
 exact fi.2 ⟨FM _ H,Fi.2 ⟨_,a,(e _).s⟩⟩
def G1 n C K:=∀(P:Finset Complex)(D:Finset Real),SP P D n C-> ∀F:Finset M0,(∀g∈F,unit g)->#F<=n^9-> #F*n^4<=K*#(uZ P F)^4
lemma Wo(h:Tw τ)(E:nv τ)(u:SP X D n C) (b:0<n)(A:G1 n C K)(M:30<=m)(s:n<=r*m):#(JO τ X m)<=K*(bound 2 1 C)^4*r^12*n:=by
 let S:=JO τ X m
 have H (i)(hi:i∈S):∃g:M0,unit g∧a0 g i.1=τ i.2∧m<=#(iJ g X∩X.image τ):=(Fm.1 hi).2
 choose! f hf using H
 let F:=S.image f
 have T (g)(A:g∈F):unit g∧m<=#(iJ g X∩X.image τ):=by
  obtain⟨i,hi,rfl⟩:=Fi.1 A
  exact⟨(hf i hi).1,(hf i hi).2.2⟩
 have B:#F<=n^9:=by
  refine fl.trans ((Fc (Ff ..)).t ?_)
  rw[FC,u.basic.s3,←sq]
  exact NL b (by decide)
 have e:=A X D u F (λg A=>(T g A).1) B
 have q:#(uZ X F)*m^3<=bound 2 1 C*n^4:=by
  apply Uh (by decide) (by
   intro z w Z
   refine(Fl τ ?_ h.inj.injOn).t (u.basic.f5 _ _ (h.inj.ne Z))
   intro y H
   obtain⟨M,e⟩:=Fm.1 H
   obtain⟨x,a,rfl⟩:=Fi.1 M
   exact Fm.2 ⟨by rwa[E],by rwa[h.iso,h.iso]⟩) u.pos (by rw[FI _ h.inj,u.basic.s3,one_mul]) u.s6 (by omega)
  intro x d
  obtain⟨g,A,d⟩:=Fb.1 d
  refine(T g A).2.t (Fc ?_)
  intro y o
  obtain⟨o,c⟩:=fi.1 o
  exact Fm.2 ⟨c,(cy (T g A).1 u.basic).c5 _ d _ o⟩
 have p:#(uZ X F)<=bound 2 1 C*n*r^3:=by
  apply NO _ (pow_pos b 3)
  calc _<=#(uZ X F)*(r*m)^3:=by gcongr
   _=#(uZ X F)*m^3*r^3:=by ring
   _<=bound 2 1 C*n^4*r^3:=Nl _ q
   _=_:=by ring
 have t:#F<=K*(bound 2 1 C)^4*r^12:=by
  apply NO _ (pow_pos b 4)
  refine e.t (le_trans (Nm _ (Np p 4)) ?_)
  exact le_of_eq (by ring)
 have a:#S<=#(F×ˢ X):=by
  refine Fl (λi=>(f i,i.1)) ?_ ?_
  ·intro i hi
   exact Fp.2 ⟨FM _ hi,(Fp.1 (Fm.1 hi).1).1⟩
  intro i hi j J k
  obtain⟨e,z⟩:=Prod.mk.inj k
  exact Pe z (h.inj (by rw[←(hf i hi).2.1,←(hf j J).2.1,e,z]))
 rw[FC,u.basic.s3] at a
 exact a.t (Nl _ t)
def Am K C:=JC.xd 1+2*K*(bound 2 1 C)^4
lemma YK(u:SP X D n C)(H:Gn X)(d:0<n)(v:G1 n C K) (M:30<=m)(c:n<=r*m):#(eX X m)<=Am K C*r^12*n:=by
 have a:=Wo Vw (λ_=>rfl) u d v M c
 have b:=Wo wj (λ_=>starRingEnd_self_apply _) u d v M c
 have h:=xp H u.pA M (u.basic.s3.le.trans c)
 have o:JC.xd r=JC.xd 1*r^10:=by
  unfold JC.xd
  ring
 have e:0<r:=Ng (d.te c)
 rw[u.basic.s3,o] at h
 have B:=(Fc (by
  intro i T
  obtain⟨t,f,o,h,S⟩:=Fm.1 T
  rw[fU,fU]
  rcases f.gX u.pA o (by omega) with(⟨J,E⟩|⟨E,J⟩)|hm'
  ·exact Or.inl (Or.inr (Ha t (g:=(f.a,f.c)) E (by intro z;simp[a0,J]) h S))
  ·exact Or.inr (Ha t (g:=(conj f.b,conj f.c)) (by simpa[unit] using J) (by intro z;simp[a0,E]) h S)
  exact Or.inl (Or.inl (Fm.2 ⟨t,f,o,hm',h,S⟩)):eX X m⊆xP X m∪JO id X m∪JO conj X m)).t ((FU ..).t (Nd ((FU ..).t (Na h a)) _))
 refine B.t ((NA b _).t ?_)
 have A:=Nl n (Nm (JC.xd 1) (NL e (by decide:10<=12)))
 unfold Am
 nlinarith[A]
def lst X m:=∀L⊆X×ˢ X,Disjoint L (eX X m)-> ∀N:Nat,2*m<=N->#L<=N^2-> ∀τ:Complex->Complex,Tw τ-> (∀k:Nat,2<=k->∀F:Finset M0,(∀g∈F,unit g)-> (∀g∈F,k<=#(hT τ L g))->#F*k^2<=2033736*#L*N)∧(∀J:Nat,#(M4 τ L J)<=8134944*#L*N*(tg 2 J+1))
lemma LST(p:rE X)(H:Gn X)(M:3<=m):lst X m:=by
 intro L a d N b s τ h
 let C:∀i∈L,¬c7 X m i:=λi hi e=>FD.1 d hi (Fm.2 ⟨a hi,e⟩)
 exact⟨λ_ c _ u o=>UH h p H a C M b s c u o,λ_=>LH h p H a C M b s⟩
lemma wu(c:0<C):∃B:Nat,∀ᶠ n:Nat in FT,∀(X:Finset Complex)(D:Finset Real),SP X D n C->Gn X->∀m r:Nat,30<=m->n<=r*m-> #(eX X m)<=B*r^12*n∧lst X m:=by
 let⟨K,a⟩:∃K:Nat,∀ᶠ n in FT,G1 n C K:=by
  obtain⟨K,H⟩:=gW c (show 0<1 by simp)
  refine⟨K,?_⟩
  filter_upwards[H] with n a
  intro P D T F t e
  simpa using a P D T F t e
 refine⟨Am K C,?_⟩
 filter_upwards[a,Fg 1] with n h b
 intro X D T H m r M d
 exact⟨YK T H b h M d,LST T.pA H (by omega)⟩
end NY.SK
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.Sw.oo
section
open NY.Sw.Circle
variable{P A B:Finset Complex}{D:Finset Real}{a b c t x y:Complex}{f g:M0}{l n C r j m u:Nat}
lemma prc(H:∀x∈B,2<=d3 P D x):#B<=((#P*#D)^2)*2:=by
 let L:=P×ˢ D
 let s (x)(X:x∈B):∃p∈L×ˢ L,p.1≠p.2∧Pa p.1 x∧Pa p.2 x:=by
  let⟨a,d,b,H,h⟩:=oc.1 (H x X)
  let⟨d,i⟩:=Fm.1 d
  let⟨H,k⟩:=Fm.1 H
  refine⟨((a,‖x-a‖),(b,‖x-b‖)),Fp.2 ⟨Fp.2 ⟨d,i⟩,Fp.2 ⟨H,k⟩⟩,λe=>h (congrArg Pf e),rfl,rfl⟩
 choose! p hp hv using s
 rw[←FC,sq,←FC]
 refine cY p hp ?_
 intro q w
 by_cases n:q.1=q.2
 ·let v (x)(X:x∈B):p x≠q:=λe=>(hv x X).1 (by rw[e,n])
  rw[iT v,cE]
  simp
 apply wP n
 grind
def star C:=bound 2 1 C+24^3*2*C^2
lemma Jx(q:SP P D n C)(j:Nat)(L:2<=l) (k:∀x∈B,l<=d3 P D x)(o:∀x∈B,d3 P D x<2^j*l):l*(∑x∈B,(d3 P D x)^2)<=8*star C*n^4∧(∑x∈B,(d3 P D x)^3)<=8*star C*n^4*j∧(∑x∈B,(d3 P D x)^4)+16*star C*n^4*l<=16*star C*n^4*(2^j*l):=by
 induction j generalizing B l with
 |zero=>
  let h:=Fq λx X=>(k x X).not_gt (by simpa using o x X)
  simp[h] |succ j ih=>
  let T:=B.filter λx=>2*l<=d3 P D x
  let S:T⊆B:=Ff ..
  let⟨d,e,i⟩:=ih (B:=T) (l:=2*l) (by omega) (λx h=>(Fm.1 h).2) (λx h=>by rw[←mul_assoc,←pow_succ];exact o x (S h))
  let H (s:Nat):(∑x∈B \ T,(d3 P D x)^s)<=#B*(2*l)^s:=by
   refine(uw _ _ (b:=(2*l)^s) ?_).t (Nl _ (Fc fS))
   intro x X
   let⟨X,p⟩:=mem_sdiff.1 X
   exact Np (le_of_not_gt λh=>p (Fm.2 ⟨X,h.le⟩)) _
  let z:#B*l^3<=star C*n^4:=by
   by_cases h:12*2<=l
   ·exact(Uh (by decide) q.basic.f5 q.pos (a:=1) (by rw[one_mul,q.basic.s3]) q.s6 h k).t (Nl _ (NR _ _))
   have e:=prc (B:=B) (λx X=>L.t (k x X))
   rw[q.basic.s3] at e
   calc
    _<=((n*(C*n))^2)*2*24^3:=NM (e.t (by have:=q.s6;gcongr)) (Np (by omega) _)
    _=24^3*2*C^2*n^4:=by ring
    _<=_:=Nl _ (ND _ _)
  refine⟨?_,?_,?_⟩
  ·rw[←tF S]
   linarith only[d,z,Nm l (H 2)]
  ·rw[←tF S]
   linarith only[e,z,H 3]
  ·rw[←tF S,pow_succ 2 j]
   linarith only[i,Nm l z,H 4]
def gS n:=tg 2 n+1
abbrev XY(J:SP P D n C)(L:2<=l)(e:∀x∈B,l<=d3 P D x):=show _∧(∑x∈B,(d3 P D x)^3)<=8*star C*n^4*gS n∧(∑x∈B,(d3 P D x)^4)<=32*star C*n^5 by
 let i (t:Nat)(h:2<=t)(x)(_:x∈B):d3 P D x<2^(tg 2 n)*t:=by
  let z:=(D9 P D x).t J.basic.s3.le
  let k:=NW (by decide:1<2) n
  rw[pow_succ] at k
  exact z.tl (k.te (Nm _ h))
 refine⟨(Jx J _ L e (i l L)).1,?_⟩
 let⟨d,H⟩:=(Jx J _ (le_refl 2) (λx X=>L.t (e x X)) (i 2 le_rfl)).2
 refine⟨d.t (Nm _ (NC _)),?_⟩
 rcases NQ n with h|h
 ·grind
 exact(NR _ _).t (H.t ((Nm _ (Nl 2 (Nw 2 h.ne'))).t (le_of_eq (by ring))))
end
section
abbrev P1:=Complex×Complex
abbrev JT:=P1×Complex
abbrev QD:=JT×Complex
def TR(P:Finset Complex):=P.offDiag×ˢ P
def qd P:=TR P×ˢ P
def sj(g:M0)(s:P1):P1:=(a0 g s.1,a0 g s.2)
def Sv(g:M0)(s:JT):JT:=(sj g s.1,a0 g s.2)
def Js(g:M0)(s:QD):QD:=(Sv g s.1,a0 g s.2)
def s0(s:P1):=‖s.1-s.2‖
def P4(s t:P1):M0:=let a:=(t.1-t.2)/(s.1-s.2)
 (a,t.1-a*s.1)
def XZ(Q:Finset Complex) s:=(Q.offDiag.filter λt=>s0 s=s0 t).image (P4 s)
def Af Q(s:JT):=(XZ Q s.1).filter λf=>a0 f s.2∈Q
def xe Q(s:QD):=(Af Q s.1).filter λf=>a0 f s.2∈Q
variable{P A B Q:Finset Complex}{D:Finset Real}{a b c t x y:Complex}{f g:M0}{l n C r j:Nat} {p q:P1}{s:JT}{z:QD}
lemma Vd f g s:Sv (comp f g) s=Sv f (Sv g s):=by simp[Sv,(λf g p=>show sj (comp f g) p=sj f (sj g p) by simp[sj])]
lemma UG(h:unit g) s:Sv (i2 g) (Sv g s)=s:=by
 simp[Sv,(λp=>(by simp[sj,u9 h]:sj (i2 g) (sj g p)=p)),u9 h]
lemma Xl(h:p.1≠p.2) q:sj (P4 p q) p=q:=by
 unfold sj P4 a0
 dsimp
 ext1
 ·ring
 ·field_simp;ring
lemma PY(h:p.1≠p.2)(e:s0 p=s0 q):unit (P4 p q):=by
 unfold s0 at e
 simp[unit,P4,←e,norm_ne_zero_iff.2 (sub_ne_zero.2 h)]
lemma Gv(h:p.1≠p.2):g∈XZ Q p↔unit g∧sj g p∈Q.offDiag:=by
 constructor
 ·intro T
  obtain⟨q,H,rfl⟩:=Fi.1 T
  let⟨H,e⟩:=Fm.1 H
  exact⟨PY h e,by rwa[Xl h]⟩
 ·rintro⟨T,H⟩
  exact Fi.2 ⟨sj g p,Fm.2 ⟨H,(pv T ..).s⟩,(let a:=Xl h _;EO h (congrArg Pf a) (congrArg Ps a))⟩
lemma Kf(h:s.1.1≠s.1.2):g∈Af Q s↔unit g∧Sv g s∈TR Q:=by
 rw[Af,Fm,Gv h,TR,Fp]
 exact and_assoc
lemma Bx(h:z.1.1.1≠z.1.1.2):g∈xe Q z↔unit g∧Js g z∈qd Q:=by
 rw[xe,Fm,Kf h,qd,Fp]
 exact and_assoc
lemma Tq(h:s∈TR P):s.1.1≠s.1.2:=(Fo.1 (Fp.1 h).1).2.2
lemma qN(h:z∈qd P):z.1.1.1≠z.1.1.2:=Tq (Fp.1 h).1
lemma Yh(P:SP Q D n C) p:#(XZ Q p)<=3*n:=by
 refine fl.trans ?_
 rw[mul_comm,←P.basic.s3]
 refine cY Pf (λq H=>(Fo.1 (Fm.1 H).1).1) ?_
 intro x X
 refine le_trans (Fl Ps ?_ ?_) (P.pA x (s0 p))
 ·intro q H
  let⟨H,d⟩:=Fm.1 H
  let⟨H,h⟩:=Fm.1 H
  exact Fm.2 ⟨(Fo.1 H).2.1,by rw[h,s0,norm_sub_rev,d]⟩
 ·intro q H z Z e
  exact Pe ((Fm.1 H).2.t (Fm.1 Z).2.s) e
lemma htd(p:SP P D n C)(h:unit g)(X:x∈iJ g P) Q:#(iJ g P∩Q)<=d3 Q D x:=by
 apply Fc
 intro z Z
 let⟨Z,H⟩:=fi.1 Z
 exact Fm.2 ⟨H,(cy h p.basic).c5 _ X _ Z⟩
end
section
variable{P A B Q:Finset Complex}{D:Finset Real}{a b c t x y:Complex}{f g:M0}{l n C r j k H:Nat} {p q:P1}{s:JT}{z:QD}
lemma Off(P:Finset Complex):#P.offDiag<=#P^2:=by
 rw[sq,←FC]
 exact Fc λ_ h=>Fp.2 ⟨(Fo.1 h).1,(Fo.1 h).2.1⟩
lemma OFF(h:p∈P.offDiag):2<=#P:=by
 let⟨x,y,z⟩:=Fo.1 h
 exact oc.2 ⟨_,x,_,y,z⟩
lemma Trl P:#(TR P)<=#P^3:=by
 rw[TR,FC,pow_succ]
 exact Nl _ (Off _)
lemma q3 P:#(qd P)<=#P^4:=by
 rw[qd,FC,pow_succ]
 exact Nl _ (Trl _)
lemma bK(J:SP P D n C)(h:unit f)(Y:y∈iJ (i2 f) P) (X:x∈P)(e:a0 f x∈P):x∈gh P D y:=by
 obtain⟨u,T,rfl⟩:=Fi.1 Y
 refine Fm.2 ⟨X,?_⟩
 rw[←pv h,rZa h]
 exact J.basic.c5 _ T _ e
def b7 P z:=uZ P ((xe P z).image i2)
lemma qE(u:SP P D n C)(Z:z∈qd P)(h:y∈b7 P z):z∈qd (gh P D y):=by
 let⟨g,T,h⟩:=Fb.1 h
 obtain⟨f,t,rfl⟩:=Fi.1 T
 let⟨t,S⟩:=(Bx (qN Z)).1 t
 simp[qd,TR,Fo,Js,Sv,sj] at S Z⊢
 let⟨⟨⟨d,e,o⟩,i⟩,m⟩:=Z
 let⟨⟨⟨s,J,_⟩,j⟩,G⟩:=S
 exact⟨⟨⟨bK u t h d s,bK u t h e J,o⟩,bK u t h i j⟩,bK u t h m G⟩
lemma inv_inv(h:unit f):i2 (i2 f)=f:=by
 ext1
 ·simp[i2]
 ·simp[i2]
  field_simp [h.ne]
lemma inv_inj(h:unit f)(k:unit g)(e:i2 f=i2 g):f=g:=by rw[←inv_inv h,←inv_inv k,e]
def wd P k:=(qd P).filter λz=>k<#(xe P z)
lemma Frt(o:0<C)(J:0<j):∃K:Nat,0<K∧∀ᶠ n:Nat in FT,∀(P:Finset Complex)(D:Finset Real),SP P D n C->∀r:Nat,r^j*#(wd P (K*r^(3*j+1)))<=32*star C*n^4:=by
 obtain⟨K,u⟩:=gW o J
 refine⟨K+1,by omega,?_⟩
 filter_upwards[u,Fg 3] with n w i
 intro P D t r
 let A:=wd P ((K+1)*r^(3*j+1))
 have L (z)(Z:z∈A):r^j*n<=#(b7 P z):=by
  obtain⟨Z,v⟩:=Fm.1 Z
  have S (f)(M:f∈xe P z):unit f:=((Bx (qN Z)).1 M).1
  have k:=cI λ_ h _ g=>inv_inj (S _ h) (S _ g)
  have e:#(xe P z)<=n^9:=by
   refine(FF _ _).t ((FF _ _).t ((Yh t _).t ?_))
   exact(Nl n i).t ((sq n).ge.t (NL (by omega) (by decide)))
  have m:=w P D t _ (by
   intro g l
   obtain⟨f,M,rfl⟩:=Fi.1 l
   exact(S f M).i2) (k.le.trans e)
  rw[k] at m
  by_contra! h
  have d:=(NC K).t (NS J.ne' _)
  apply(nW v J.ne').ng
  apply le_of_mul_le_mul_right _ (pow_pos (show 0<n by omega) (3*j+1))
  calc _<=_:=m
   _<=(K+1)^j*(r^j*n)^(3*j+1):=NM d (Np h.le _)
   _=_:=by rw[mul_pow,mul_pow,←pow_mul,←pow_mul,mul_comm j,mul_assoc]
 apply le_of_mul_le_mul_right _ (show 0<n by omega)
 calc
  _=#A*(r^j*n):=by unfold A;ring
  _<=_:=l7 _ _ L
  _<=_:=sO (Ff _ _)
  _<=_:=by
   let V:=(qd P).biUnion (b7 P)
   have e (z)(Z:z∈qd P):b7 P z⊆V:=λy Y=>Fb.2 ⟨z,Z,Y⟩
   have T (y)(Y:y∈V):2<=d3 P D y:=by
    obtain⟨z,Z,h⟩:=Fb.1 Y
    exact OFF (Fp.1 (Fp.1 (qE t Z h)).1).1
   have a (y):wJ (qd P) (b7 P) y<=(d3 P D y)^4:=by
    refine le_trans (Fc ?_) (q3 _)
    intro z Z
    obtain⟨Z,h⟩:=Fm.1 Z
    exact qE t Z h
   refine le_trans ?_ (XY t (le_refl 2) T).2.2
   have h:=Fs (s:=V) (λy _=>a y)
   rw[t5] at h
   exact le_trans (le_of_eq (fc rfl λz Z=>by rw[eL.2 (e _ Z)])) h
  _=_:=by ring
end
section
variable{ι J:Type*}
def RR[DecidableEq ι](S:Finset ι)(G:ι->Finset M0)(Snd:M0->ι->ι):=(S.sigma G).image λt=>Snd t.2 t.1
lemma Jp[DecidableEq ι](S:Finset ι)(G:ι->Finset M0) Snd (M:ι->Finset M0){k:Nat} (L:∀x∈S,∀g∈G x,unit g) (v:∀x∈S,#(M x)<=k) (C:∀x∈S,∀g:M0,unit g->Snd g x∈S->g∈M x) (p:∀g f x,Snd (comp g f) x=Snd g (Snd f x)) (o:∀{g},unit g->∀x,Snd (i2 g) (Snd g x)=x):(∑x∈S,#(G x))<=#(RR S G Snd)*k:=by
 rw[←nT]
 let φ:=λt:Σ _:ι,M0=>Snd t.2 t.1
 refine cY φ (λi hi=>FM _ hi) ?_
 intro y Y
 obtain⟨⟨x,g⟩,X,rfl⟩:=Fi.1 Y
 obtain⟨X,s⟩:=fM.1 X
 have h:=L _ X _ s
 refine le_trans (Fl (λt=>comp (i2 t.2) g) ?_ ?_) (v x X)
 ·rintro⟨z,f⟩ T
  obtain⟨T,l⟩:=Fm.1 T
  obtain⟨Z,J⟩:=fM.1 T
  have n:=L _ Z _ J
  apply C _ X _ (n.i2.comp h)
  change Snd f z=Snd g x at l
  rw[p,←l,o n]
  exact Z
 ·rintro⟨z,f⟩ T ⟨w,d⟩ j l
  obtain⟨T,b⟩:=Fm.1 T
  obtain⟨Z,J⟩:=fM.1 T
  obtain⟨j,c⟩:=Fm.1 j
  obtain⟨K,D⟩:=fM.1 j
  have H:unit f:=L _ Z _ J
  have q:unit d:=L _ K _ D
  change comp (i2 f) g=comp (i2 d) g at l
  have m (a):a0 (i2 f) a=a0 (i2 d) a:=by
   have m:=congrArg (λu=>a0 u (a0 (i2 g) a)) l
   simp only[Vo,rZa h] at m
   exact m
  have r:=inv_inj H q (EO zero_ne_one (m 0) (m 1))
  subst d
  have e:Snd f z=Snd f w:=b.t c.s
  rw[←o H z,e,o H]
lemma OT S (H:Complex->Finset ι)(d:Complex->Nat)
{k l}(h:∀t∈S,t.1∈H t.2∧l<=d t.2) (b:∀x,#(H x)<=(d x)^k):(∀x∈S.image Ps,l<=d x)∧#S<=∑x∈S.image Ps,(d x)^k:=by
 constructor
 ·grind
 let a:∀x∈S.image Ps,#(S.filter λi=>Ps i=x)<=(λx=>(d x)^k) x:=(?_);have e:=Fs a
 rwa[Fe,FO (λi hi=>FM Ps hi)] at e
 intro x _
 refine le_trans (Fl Pf ?_ ?_) (b x)
 ·intro t T
  let⟨T,e⟩:=Fm.1 T
  exact e ▸ (h _ T).1
 ·intro s p t T e
  exact Pe e ((Fm.1 p).2.t (Fm.1 T).2.s)
end
section
variable{P A B Q:Finset Complex}{D:Finset Real}{a b c t x y:Complex}{f g:M0}{l n C r j k H:Nat} {p q:P1}{s:JT}{z:QD}
lemma Ge(p:SP P D n C)(h:unit f)(Y:y∈P) (X:x∈P)(e:a0 f x∈Q):a0 f x∈gh Q D (a0 f y):=Fm.2 ⟨e,by rw[pv h];exact p.basic.c5 _ Y _ X⟩
def cW P k:=(TR P).filter λz=>k<#(Af P z)
lemma ZB(u:SP P D n C) b k:b*(#(cW P b)*n)<=8*star C*n^4*gS n*k+b*#(wd P k):=by
 let A:=cW P b
 let S:=(A×ˢ P).filter λz=>#(xe P z)<=k
 let J:A×ˢ P⊆qd P:=fp (Ff ..) Subset.rfl
 let j:S⊆qd P:=(Ff ..).t J
 let e:=(let a:=xe P;let c:∀x∈A,b<=#((Af P) x):=(λz Z=>(Fm.1 Z).2.le);show b*(#A*#P)<=(∑z∈A×ˢ P with #(a z)<=k,#((Af P) z.1))+b*#((A×ˢ P).filter λz=>k<#(a z)) by
  let V:=(A×ˢ P).filter λz=>#(a z)<=k
  let W:=(A×ˢ P).filter λz=>k<#(a z)
  have e:#V+#W=#A*#P:=by
   simpa[V,W] using FA (s:=A×ˢ P) (λz=>#(a z)<=k)
  rw[←e,mul_add,mul_comm b #V]
  exact Nd (l7 V _ (λz Z=>c _ (Fp.1 (Fm.1 Z).1).1)) _)
 rw[u.basic.s3] at e
 refine e.t (Na ?_ (Nm _ (Fc (ff _ J))))
 refine le_trans (Jp S (λz=>Af P z.1) Js (xe P) ?_ (λz Z=>(Fm.1 Z).2) ?_ (λf g s=>by simp[Js,Vd]) (λh s=>by simp[Js,UG h,u9 h])) (Nl _ (by
   let T:=RR S (λz=>Af P z.1) Js
   have i (t)(d:t∈T):t.1∈TR (gh P D t.2)∧2<=d3 P D t.2:=by
    obtain⟨⟨z,f⟩,Z,rfl⟩:=Fi.1 d
    obtain⟨Z,K⟩:=fM.1 Z
    obtain⟨Z,Y⟩:=Fp.1 (j Z)
    obtain⟨h,K⟩:=(Kf (Tq Z)).1 K
    have L:Sv f z.1∈TR (gh P D (a0 f z.2)):=by
     change z.1∈TR P at Z
     change Sv f z.1∈TR P at K
     simp only[TR,Fp,Fo,Sv,sj] at Z K⊢
     obtain⟨⟨a,b,_⟩,c⟩:=Z
     obtain⟨⟨p,q,e⟩,r⟩:=K
     exact⟨⟨Ge u h Y a p,Ge u h Y b q,e⟩,Ge u h Y c r⟩
    exact⟨L,OFF (Fp.1 L).1⟩
   obtain⟨d,l⟩:=OT T _ (d3 P D) (k:=3) i (λx=>Trl _)
   exact l.t (XY u (le_refl 2) d).2.1))
 ·intro z Z f K
  exact((Kf (qN (j Z))).1 K).1
 ·intro z Z f K h
  exact(Bx (qN (j Z))).2 ⟨K,j h⟩
lemma th(d:0<C)(J:0<j):∃K:Nat,0<K∧∀ᶠ n:Nat in FT,∀(P:Finset Complex)(D:Finset Real),SP P D n C->∀r:Nat,0<r->r^j*#(cW P (K*r^(4*j+1)*gS n))<=40*star C*n^3:=by
 let⟨K,e,i⟩:=Frt d J
 refine⟨K,e,?_⟩
 filter_upwards[i,Fg 1] with n m h
 intro P D p r o
 rw[show 4*j+1=3*j+1+j by omega,pow_add,←mul_assoc K]
 let a:=r^j;let c:=K*r^(3*j+1);let b:=c*a*gS n
 have L:0<gS n:=Nc _
 apply le_of_mul_le_mul_right _ (show 0<b*n by positivity)
 calc _=a*(b*(#(cW P b)*n)):=by unfold b;ring
  _<=_:=Nm _ (ZB p b c)
  _=8*star C*n^4*b+b*(a*#(wd P c)):=by unfold b;ring
  _<=_:=NA (Nm b (m _ _ p r)) _
  _=_:=by ring
def BY P Q k p:=(XZ Q p).filter λf=>k<=#(iJ f P∩Q)
def LP P Q k:=∑p∈P.offDiag,#(BY P Q k p)
lemma prb(u:SP P D n C)(d:SP Q D n C)(K:2<=k)(b:Nat):k*(LP P Q k*n)<=8*star C*n^4*b+k*(#(cW P b)*(3*n)):=by
 let S:=(TR P).filter λz=>#(Af P z)<=b
 let a:=λz:JT=>#(BY P Q k z.1)
 have J:S⊆TR P:=Ff _ _
 have X:LP P Q k*n=(∑z∈S,a z)+(∑z∈cW P b,a z):=by
  have j:∑z∈TR P,a z=LP P Q k*n:=by
   simp only[TR,a,LP,fP,FN,smul_eq_mul,u.basic.s3,sM]
   exact fc rfl λ_ _=>mul_comm _ _
  rw[←j]
  symm
  simpa[S,cW] using(sF (s:=TR P) (λz=>#(Af P z)<=b) a)
 rw[X,mul_add]
 refine Na ?_ (Nm _ (uw _ _ (λz _=>(FF _ _).t (Yh d _))))
 have e:=by
  refine Jp S (λz=>BY P Q k z.1) Sv (Af P) ?_ (λz Z=>(Fm.1 Z).2) ?_ Vd UG
  ·intro z Z f L
   exact((Gv (Tq (J Z))).1 (Fm.1 L).1).1
  ·intro z Z f L h
   exact(Kf (Tq (J Z))).2 ⟨L,J h⟩
 exact(Nm k e).t (by rw[←mul_assoc];exact Nl _ (by
  let T:=RR S (λz=>BY P Q k z.1) Sv
  have m (t)(i:t∈T):t.1∈(gh Q D t.2).offDiag∧k<=d3 Q D t.2:=by
   obtain⟨⟨z,f⟩,Z,rfl⟩:=Fi.1 i
   obtain⟨Z,L⟩:=fM.1 Z
   obtain⟨d,Y⟩:=Fp.1 (J Z)
   obtain⟨L,K⟩:=Fm.1 L
   obtain⟨h,L⟩:=(Gv (Fo.1 d).2.2).1 L
   obtain⟨a,b,_⟩:=Fo.1 d
   obtain⟨p,q,e⟩:=Fo.1 L
   exact⟨Fo.2 ⟨Ge u h Y a p,Ge u h Y b q,e⟩,K.t (htd u h (FM _ Y) Q)⟩
  obtain⟨i,l⟩:=OT T (λx=>(gh Q D x).offDiag) (d3 Q D) (k:=2) m (λx=>Off _)
  exact(Nm k l).t (XY d K i).1))
lemma Yg(d:0<C)(J:0<j):∃K:Nat,0<K∧∀ᶠ n:Nat in FT,∀(P Q:Finset Complex)(D:Finset Real),SP P D n C->SP Q D n C->∀r k:Nat,0<r->2<=k-> K*r^(5*j+1)*gS n<=k->r^j*LP P Q k<=128*star C*n^3:=by
 let⟨K,e,i⟩:=th d J
 refine⟨K,e,?_⟩
 filter_upwards[i,Fg 1] with n o h
 intro P Q D p u r k v m L
 let a:=r^j;let c:=K*r^(4*j+1)*gS n;let f:a*c<=k:=(?_);apply le_of_mul_le_mul_right _ (nP (by omega:0<k) h)
 calc _=a*(k*(LP P Q k*n)):=by ring
  _<=_:=Nm _ (prb p u m c)
  _=8*star C*n^4*(a*c)+k*((a*#(cW P c))*(3*n)):=by ring
  _<=8*star C*n^4*k+k*((40*star C*n^3)*(3*n)):=Na (Nm _ f) (Nm _ (Nl _ (o P D p r v)))
  _=_:=by ring
 rw[show 5*j+1=j+(4*j+1) by omega,pow_add] at L
 exact le_trans (le_of_eq (by ring)) L
end
section
open NY.Sw.Circle
variable{P A B Q:Finset Complex}{D:Finset Real}{a b c t x y:Complex}{f g:M0}{l n C r j k H:Nat} {p q:P1}{s:JT}{z:QD}
def S2(s:JT):=(s0 s.1,‖s.2-s.1.1‖,‖s.2-s.1.2‖)
lemma Yp{A:Finset JT}(d:A⊆TR P)(k:Nat):#A<=#(A.image S2)*(2*k)+#(cW P k):=by
 let S:=A.filter λt=>#(Af P t)<=k
 let j:S⊆A:=Ff ..
 let i:A⊆S∪cW P k:=by
  intro t T
  rcases le_or_gt #(Af P t) k with h|h
  ·exact Fu _ (Fm.2 ⟨T,h⟩)
  ·exact Fr _ (Fm.2 ⟨d T,h⟩)
 refine(Fc i).t ((FU ..).t (Nd
  (cY S2 (λt T=>FM _ (j T)) ?_) _))
 intro e h
 rcases(S.filter λt=>S2 t=e).eN with h|⟨t,T⟩
 ·rw[h,cE];exact Nz _
 let s:=t;let a:Finset JT:={i∈S | S2 i=e};let b:a⊆TR P:=(Ff ..).t (j.t d);let K:∀t∈a,#(Af P t)<=k:=λz Z=>(Fm.1 (Fm.1 Z).1).2;let c:∀t∈a,S2 t=S2 s:=λz Z=>(Fm.1 Z).2.t (Fm.1 T).2.s;let m:=T;let G (t:JT):Finset M0:={P4 t.1 s.1}
 have L (t)(T:t∈a)(f)(M:f∈G t):unit f:=by
  rw[show f=P4 t.1 s.1 from fG.1 M]
  exact PY (Tq (b T)) (congrArg Pf (c _ T))
 have o:=Jp a G Sv (Af P) L K
  (λt T f M F=>(Kf (Tq (b T))).2 ⟨M,b F⟩) Vd UG
 have w:#(RR a G Sv)<=2:=by
  let V:=RR a G Sv
  let u:Lb:=(s.1.1,‖s.2-s.1.1‖)
  let v:Lb:=(s.1.2,‖s.2-s.1.2‖)
  have l (t)(T:t∈V):t.1=s.1∧Pa u t.2∧Pa v t.2:=by
   obtain⟨⟨q,f⟩,i,rfl⟩:=Fi.1 T
   obtain⟨i,M⟩:=fM.1 i
   have d:=L _ i _ M
   have F:sj f q.1=s.1:=by
    rw[show f=P4 q.1 s.1 from fG.1 M,Xl (Tq (b i))]
   have B:a0 f q.1.1=s.1.1:=congrArg Pf F
   have C:a0 f q.1.2=s.1.2:=congrArg Ps F
   have X:=congrArg Ps (c q i)
   change(‖q.2-q.1.1‖,‖q.2-q.1.2‖)=(‖s.2-s.1.1‖,‖s.2-s.1.2‖) at X
   refine⟨F,?_,?_⟩
   ·change ‖a0 f q.2-s.1.1‖=‖s.2-s.1.1‖
    rw[←B,pv d,show ‖q.2-q.1.1‖=‖s.2-s.1.1‖ from congrArg Pf X,B]
   ·change ‖a0 f q.2-s.1.2‖=‖s.2-s.1.2‖
    rw[←C,pv d,show ‖q.2-q.1.2‖=‖s.2-s.1.2‖ from congrArg Ps X,C]
  have J:u≠v:=λe=>Tq (b m) (congrArg Pf e)
  have D:SI Ps (↑V:Set JT):=λ_ c _ g=>Pe ((l _ c).1.t (l _ g).1.s)
  change #V<=2
  rw[←cI D]
  apply wP J
  intro y Y
  obtain⟨t,T,rfl⟩:=Fi.1 Y
  exact(l _ T).2
 exact le_trans (le_of_eq (by simp[G]:a.card=∑ t∈a,(G t).card))
  (o.t (Nl _ w))
lemma yE(e:0<C)(H:Nat):∃L:Nat,∀ᶠ n:Nat in FT,∀(P:Finset Complex)(D:Finset Real),SP P D n C->∀A⊆TR P,n^3<=H*#A->n^3<=L*gS n*#(A.image S2):=by
 let⟨K,_,m⟩:=th e (by decide:0<1)
 let r:=80*star C*H+1
 refine⟨4*H*K*r^(4*1+1),?_⟩
 filter_upwards[m] with n o
 intro P D p A i h
 let k:=K*r^(4*1+1)*gS n
 let X:=o _ _ p r (by unfold r;omega)
 rw[pow_one] at X
 let Z:2*H*#(cW P k)<=n^3:=by
  apply le_of_mul_le_mul_left _ (show 0<40*star C by unfold star;positivity)
  exact le_trans (le_of_eq (by ring:40*star C*(2*H*(cW P k).card)=80*star C*H*(cW P k).card)) ((Nl _ (NC _)).t X)
 let d:=h.t (Nm H (Yp i k))
 change n^3<=4*H*K*r^(4*1+1)*gS n*#(A.image S2)
 rw[show 4*H*K*r^(4*1+1)*gS n*#(A.image S2)=4*H*k*#(A.image S2) by
  unfold k;ring]
 linarith only[d,Z]
end
end NY.Sw.oo
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.Sw.Pln
open EuclideanGeometry AffineSubspace oo
section
abbrev cH:=(EuclideanSpace ℝ (Fin 2))≃ᵢ ℂ
def Xx:cH:=cB.repr.symm.toIsometryEquiv
variable{P:Finset (EuclideanSpace ℝ (Fin 2))}{x y:(EuclideanSpace ℝ (Fin 2))}{n C:ℕ}
lemma KH{Z}(h:x≠y) (z:∀a∈Z,dist x a=dist y a):Collinear ℝ Z:=by
 let e:=affineSpan_le.2 λa A=>mem_perpBisector_iff_dist_eq'.2 (z a A)
 let H:vectorSpan ℝ Z≠⊤:=by
  intro t
  let u:=direction_le e
  rw[direction_affineSpan,t] at u
  have v:x-ᵥ midpoint ℝ x y∈(perpBisector x y).direction:=u Submodule.mem_top
  have w:=vadd_mem_of_mem_direction v (midpoint_mem_perpBisector x y)
  rw[vsub_vadd,left_mem_perpBisector] at w
  exact h w
 have:=Submodule.finrank_lt H
 rw[finrank_euclideanSpace,Fy] at this
 exact collinear_iff_finrank_le_one.2 (by omega)
lemma ZV(G:NonTrilinear (P:Set (EuclideanSpace ℝ (Fin 2))))(h:x≠y):#(P.filter λa=>dist x a=dist y a)<=2:=by
 by_contra! H
 let⟨a,A,b,B,c,C,p,q,r⟩:=fW.1 H
 let⟨A,e⟩:=Fm.1 A
 let⟨B,f⟩:=Fm.1 B
 let⟨C,g⟩:=Fm.1 C
 apply G A B C p r q
 refine KH h ?_
 intro z Z
 simp at Z
 rcases Z with rfl|rfl|rfl
 ·exact e
 ·exact f
 ·exact g
lemma wh(e:cH) x y:‖e x-e y‖=dist x y:=(dist_eq_norm (e x) (e y)).s.t (e.dist_eq x y)
lemma ima(e:cH){z}(h:z∈P.image e):e.symm z∈P:=by
 obtain⟨x,X,rfl⟩:=Fi.1 h
 rwa[e.symm_apply_apply]
def spc(P:Finset (EuclideanSpace ℝ (Fin 2))):=insert 0 (distanceSet P)
lemma uP(e:cH)(u:#P=n)(f:0<n) (j:EG (P:Set (EuclideanSpace ℝ (Fin 2))))(D:distinctDistances P<=C*n):SP (P.image e) (spc P) n (C+1):=by
 refine⟨⟨(FI _ e.injective).t u,?_,?_⟩,?_,?_,?_⟩
 ·intro x y b
  refine le_trans (Fl e.symm ?_ e.symm.injective.injOn) (ZV j.1 (e.symm.injective.ne b))
  intro z Z
  let⟨Z,h⟩:=Fm.1 Z
  exact Fm.2 ⟨ima e Z,by rw[e.symm.dist_eq,e.symm.dist_eq,dist_eq_norm,dist_eq_norm,h]⟩
 ·intro x X y Y
  obtain⟨x,H,rfl⟩:=Fi.1 X
  obtain⟨y,a,rfl⟩:=Fi.1 Y
  rw[wh]
  by_cases h:x=y
  ·simp[spc,h]
  exact fN.2 (.inr (Fi.2 ⟨(x,y),Fo.2 ⟨H,a,h⟩,rfl⟩))
 ·intro d D
  rcases fN.1 D with rfl|h
  ·exact le_rfl
  obtain⟨_,_,rfl⟩:=Fi.1 h
  exact dist_nonneg
 ·rw[add_mul,one_mul]
  exact(cL _ _).t (Na D f)
 ·intro c d
  refine le_trans (Fl e.symm ?_ e.symm.injective.injOn) ((let g:=e.symm c;by
    by_contra! h
    obtain⟨T,t,S⟩:=eE (show 4<=#(P.filter λx=>dist x g=d) from h)
    apply j.2 _ (λ_ X=>(Fm.1 (t X)).1) (by rw[Sc,S])
    exact⟨g,d,λ_ X=>(Fm.1 (t X)).2⟩))
  intro z Z
  obtain⟨Z,h⟩:=Fm.1 Z
  exact Fm.2 ⟨ima e Z,by rw[e.symm.dist_eq,dist_eq_norm,h]⟩
end
end NY.Sw.Pln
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
open Filter NY.Sw
variable{D:Finset Real}{C n r K:Nat}
open EuclideanGeometry
def c6:(EuclideanSpace ℝ (Fin 2))≃ₗᵢ[ℝ] ℂ:=cB.repr.symm
def UY(X:Finset (EuclideanSpace ℝ (Fin 2))):=X.image c6
lemma Xe{X}{z}(h:z∈UY X):c6.symm z∈X:=by
 obtain⟨x,H,rfl⟩:=Fi.1 h
 rwa[LinearIsometryEquiv.symm_apply_apply]
lemma KO{X:Finset (EuclideanSpace ℝ (Fin 2))}(g:EG (X:Set (EuclideanSpace ℝ (Fin 2)))):Gn (UY X):=by
 intro S P G a b c f
 let⟨x,p,y,v,z,w,d,Z,s⟩:=fW.1 G
 let h:a*(y-x)+b*conj (y-x)=0:=by
  rw[map_sub]
  linear_combination f y v-f x p
 let o:a*(z-x)+b*conj (z-x)=0:=by
  rw[map_sub]
  linear_combination f z w-f x p
 let U:=sub_ne_zero.2 (Ne.symm d)
 have q:b=0:=by
  by_contra B
  have J:conj ((z-x)/(y-x))=(z-x)/(y-x):=by
   rw[map_div₀,div_eq_div_iff ((map_ne_zero _).2 U) U]
   apply mul_left_cancel₀ B
   linear_combination (y-x)*o-(z-x)*h
  let⟨t,T⟩:=CP.1 J
  let e:c6.symm z=t•c6.symm (y-x)+c6.symm x:=by
   rw[←map_smul,←map_add,Complex.real_smul,←(div_eq_iff U).1 T,sub_add_cancel]
  refine g.1 (Xe (P p)) (Xe (P v)) (Xe (P w)) (c6.symm.injective.ne d) (c6.symm.injective.ne s) (c6.symm.injective.ne Z) ?_
  apply(collinear_iff_exists_forall_eq_smul_vadd _).2
  refine⟨c6.symm x,c6.symm (y-x),?_⟩
  intro u H
  simp only[St,SM] at H
  rcases H with rfl|rfl|rfl
  ·exact⟨0,by simp⟩
  ·exact⟨1,by simp⟩
  exact⟨t,e⟩
 grind
lemma tos{P}(p:#P=n)(h:0<n) (g:EG (P:Set (EuclideanSpace ℝ (Fin 2))))(d:distinctDistances P<=C*n):SP (UY P) (Pln.spc P) n (C+1):=Pln.uP Pln.Xx p h g d
end NY.SK
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.Lb
open NY.Sw NY.Sw.oo NY.SK
open NY.DG (eX eu Gn)
variable{X Y:Finset Complex}{D:Finset Real}{C n r m k N J B:Nat} {E L U W:Finset P1}{i j:P1}
abbrev Tp:=P1×P1
def Ek(t:Tp):Tp:=((t.1.1,t.2.1),(t.1.2,t.2.2))
lemma kl:nv Ek:=λ_=>rfl
def a1(X:Finset Complex)(t:Tp):=t.1∈X×ˢ X∧t.2∈X×ˢ X∧t.1.1≠t.2.1∧eu t.1 t.2
def jh X(U:Finset P1):=(U×ˢ (X×ˢ X)).filter λt=>eu t.1 t.2
lemma Iu(p:SP X D n C) U:#(jh X U)<=#U*(n*3):=by
 apply cY Pf (λ_ h=>(Fp.1 (Fm.1 h).1).1)
 intro x _
 rw[←p.basic.s3]
 refine cY (λt:Tp=>t.2.1) ?_ ?_
 ·grind
 intro y _
 refine(Fl (λt=>t.2.2) ?_ ?_).t (p.pA x.2 ‖x.1-y‖)
 ·intro t h
  let⟨h,H⟩:=Fm.1 h
  let⟨h,c⟩:=Fm.1 h
  let⟨M,b⟩:=Fm.1 h
  refine Fm.2 ⟨(Fp.1 (Fp.1 M).2).2,?_⟩
  rw[←c,←H,norm_sub_rev]
  exact b.s
 intro t h s hs e
 grind
def AU(X:Finset Complex) J:=(X.offDiag.sigma (BY X X J)).image λt=>Ek (t.1,sj t.2 t.1)
def Vl X m J:=let Z:=jh X (eX X m)
 Z∪Z.image Pr∪AU X J
lemma xu(p:SP X D n C) m J:#(Vl X m J)<=6*#(eX X m)*n+LP X X J:=by
 let a:=Iu p (eX X m)
 let e:#(AU X J)<=LP X X J:=by
  refine fl.trans ?_
  rw[nT]
  exact le_rfl
 refine(FU ..).t (Na (le_trans (FU ..) ?_) e)
 exact(Na a (fl.trans a)).t (le_of_eq (by ring))
lemma uV(H:a1 X (i,j))(l:(i,j)∉Vl X m J):i∉eX X m∧j∉eX X m∧∃g:M0,unit g∧a0 g i.1=i.2∧a0 g j.1=j.2∧Ht X g<J:=by
 obtain⟨(hi:i∈X×ˢ X),(b:j∈X×ˢ X),(a:i.1≠j.1),(H:eu i j)⟩:=H
 refine⟨λh=>l (Fu _ (Fu _ (Fm.2 ⟨Fp.2 ⟨h,b⟩,H⟩))),λh=>l (Fu _ (Fr _ (Fi.2 ⟨(j,i),Fm.2 ⟨Fp.2 ⟨h,hi⟩,(by
     unfold eu
     rwa[norm_sub_rev j.1,norm_sub_rev j.2])⟩,rfl⟩))),?_⟩
 let p:P1:=(i.1,j.1)
 let q:P1:=(i.2,j.2)
 let g:=P4 p q
 have T:unit g:=PY a H
 have t:sj g p=q:=Xl a q
 refine⟨g,T,congrArg Pf t,congrArg Ps t,?_⟩
 by_contra! d
 have A:p∈X.offDiag:=Fo.2 ⟨(Fp.1 hi).1,(Fp.1 b).1,a⟩
 have c:sj g p∈X.offDiag:=by
  rw[t]
  refine Fo.2 ⟨(Fp.1 hi).2,(Fp.1 b).2,?_⟩
  exact(show i.2≠j.2 by
   intro e
   exact a (inj T (by rw[show a0 g i.1=i.2 from congrArg Pf t,show a0 g j.1=j.2 from congrArg Ps t,e])))
 apply l
 refine Fr _ (Fi.2 ⟨⟨p,g⟩,fM.2 ⟨A,(Fm.2 ⟨(Gv a).2 ⟨T,c⟩,d⟩)⟩,?_⟩)
 change Ek _=(i,j)
 rw[t]
 rfl
def U0 X m J t:=a1 X t∧t∉Vl X m J
def saf X m(L:Finset P1):=(L∩(X×ˢ X)) \ eX X m
lemma YN X m L:#(saf X m L)<=#L:=Fc (fS.t FL)
lemma IA(a:U0 X m J (i,j))(hi:i∈L)(l:j∈L):(i,j)∈M4 id (saf X m L) J:=by
 let⟨b,c,g,T,h,H,o⟩:=uV a.1 a.2
 let⟨x,y,f,_⟩:=a.1
 let A:=mem_sdiff.2 ⟨fi.2 ⟨hi,x⟩,b⟩
 let d:=mem_sdiff.2 ⟨fi.2 ⟨l,y⟩,c⟩
 let t:=λe=>f (congrArg Pf e)
 exact Fm.2 ⟨Fo.2 ⟨A,d,t⟩,g,T,Fo.2 ⟨Fm.2 ⟨A,h⟩,Fm.2 ⟨d,H⟩,t⟩,(by
   refine Fl Ps ?_ ?_
   ·intro i hi
    obtain⟨l,e⟩:=Fm.1 hi
    obtain⟨x,y⟩:=Fp.1 (fi.1 (mem_sdiff.1 l).1).2
    exact fi.2 ⟨Fi.2 ⟨i.1,x,e⟩,y⟩
   intro i hi j h e
   obtain⟨_,hi⟩:=Fm.1 hi
   obtain⟨_,h⟩:=Fm.1 h
   exact Pe (inj T (hi.t (e.t h.s))) e:#(hT id _ g)<=Ht X g).t o.le⟩
lemma yY(l:lst X m)(H:2*m<=N)(s:#L<=N^2):#(M4 id (saf X m L) J)<=8134944*#L*N*gS J:=by
 let e:=YN X m L
 let h:=(l _ (fS.t fR) sdiff_disjoint N H (e.t s) _ Vw).2 J
 exact h.t (by unfold gS;gcongr;exact fS.t FL)
lemma xv{α:Type*}{I:Finset α}(f:α->Finset P1){S:Finset Tp} (l:lst X m)(H:2*m<=N)(u:∀a∈I,#(f a)<=N^2) (M:∀t∈S,U0 X m J t) (d:∀t∈S,∃a∈I,t.1∈f a∧t.2∈f a):#S<=8134944*(∑a∈I,#(f a))*N*gS J:=by
 let Z (a):=M4 id (saf X m (f a)) J
 have b:S⊆I.biUnion Z:=by
  rintro⟨i,j⟩ T
  obtain⟨a,h,s,c⟩:=d _ T
  exact Fb.2 ⟨a,h,IA (M _ T) s c⟩
 refine(Fc b).t (fB.trans ?_)
 rw[fm,sM,sM]
 exact Fs (λa h=>yY l H (u a h))
section
variable{α β:Type*}
def sJ[DecidableEq β](S:Finset α)(F:α->β):=(S×ˢ S).filter λz=>F z.1=F z.2
lemma cw[DecidableEq β] S (F:α->β):#S^2<=#(S.image F)*#(sJ S F):=by
 let L:=S.image F
 let G:=λi=>S.filter (λx=>F x=i)
 let D:=L.sigma (λi=>G i×ˢ G i)
 let C:#D<=#(sJ S F):=by
  refine Fl (λt:(_:β)×α×α=>t.2) ?_ ?_
  ·intro⟨i,x,y⟩ T
   let⟨g,l⟩:=Fp.1 (fM.1 T).2
   let⟨a,h⟩:=Fm.1 g
   let⟨b,H⟩:=Fm.1 l
   exact Fm.2 ⟨Fp.2 ⟨a,b⟩,h.t H.s⟩
  ·intro⟨i,t⟩ T ⟨j,u⟩ hu (e:t=u)
   subst u
   let p:=(Fm.1 (Fp.1 (fM.1 T).2).1).2
   have:i=j:=p.s.t (Fm.1 (Fp.1 (fM.1 hu).2).1).2
   subst j
   rfl
 have c:(∑i∈L,#(G i))^2<=#L*∑i∈L,#(G i)^2:=by
  simpa using(sq_sum_le_card_mul_sum_sq (s:=L) (f:=λi=>#(G i)))
 rw[(FQ F S)]
 refine c.t (Nm _ (le_trans ?_ C))
 simp only[D,nT,FC,sq,le_refl]
def RR[DecidableEq α] E(φ:P1->α):=(sJ E φ).image Ek
lemma CLL[DecidableEq α] E(φ:P1->α):#E^2<=#(E.image φ)*#(RR E φ):=by
 rw[RR,FI _ kl.injective]
 exact cw E φ
lemma AI{e f:P1}(h:e∈X.offDiag)(F:f∈X.offDiag) (H:s0 e=s0 f):a1 X (Ek (e,f)):=by
 let⟨h,x,a⟩:=Fo.1 h
 let⟨F,y,_⟩:=Fo.1 F
 exact⟨Fp.2 ⟨h,F⟩,Fp.2 ⟨x,y⟩,a,H⟩
lemma qC(u:SP X D n C)(h:E⊆X.offDiag):#E^2<=C*n*#(sJ E s0):=by
 refine(cw E s0).t (Nl _ ((Fc ?_).t u.s6))
 intro d H
 obtain⟨e,a,rfl⟩:=Fi.1 H
 let⟨x,y,_⟩:=Fo.1 (h a)
 exact u.basic.c5 _ x _ y
end
lemma gP n:0<gS n:=Nc _
lemma Lu a b:gS (a*b)<=gS a+gS b:=by
 apply ts
 by_cases h:a*b=0
 ·rw[h,nh]
  exact(gP a).te (NR ..)
 apply lP h
 rw[pow_add]
 exact Nat.mul_lt_mul_of_lt_of_lt (NW (by decide:1<2) a) (NW (by decide:1<2) b)
lemma Lw a{b}(H:0<b):gS (a^b)<=b*gS a:=by induction b with
 |zero=>omega |succ b ih=>
  by_cases h:b=0
  ·simp[h]
  rw[pow_succ,add_mul,one_mul]
  exact(Lu ..).t (Nd (ih (by omega)) _)
lemma i9(h:0<r)(H:r<=n):n<=r*(n/r+1)∧r*(n/r+1)<=2*n:=by
 refine⟨(au n h).le,?_⟩
 rw[mul_add,mul_one]
 have:=Nv n r
 omega
structure Bg(X:Finset Complex)(n r K m J:Nat):Prop where
 L6:n<=r*m
 h0:r*m<=2*n
 vM:lst X m
 uo:gS J<=K+6*gS r+gS (gS n)
 DSC:r*#(Vl X m J)<=K*n^3
def SJ X n K:=∀r:Nat,0<r->30*r^13<=n->∃m J,Bg X n r K m J
lemma IZ(g:0<C):∃B:Nat,∀ᶠ n:Nat in FT,∀(X:Finset Complex)(D:Finset Real),SP X D n C->Gn X->SJ X n B:=by
 obtain⟨a,A⟩:=wu g
 obtain⟨b,_,e⟩:=Yg g (show 0<1 by simp)
 refine⟨6*a+128*oo.star C+gS (b+2),?_⟩
 filter_upwards[A,e] with n A e
 intro X D t S r d q
 let m:=n/r+1
 let J:=(b+2)*r^6*gS n
 have f:=(Nm 30 (NS (by decide:13≠0) r)).t q
 obtain⟨h,c⟩:=i9 d (by omega:r<=n)
 have M:30<=m:=No (by rw[mul_comm];exact f.t h) d
 have l:2<=J:=by
  refine le_trans (b:=b+2) (by omega) ?_
  exact(Nr _ (pow_pos d 6)).t (Nr _ (gP n))
 obtain⟨hc,p⟩:=A X D t S m r M h
 refine⟨m,J,h,c,p,?_,?_⟩
 ·have H:gS J<=gS (b+2)+6*gS r+gS (gS n):=(Lu _ _).t (Nd ((Lu _ _).t (NA (Lw r (by decide:0<6)) _)) _)
  omega
 have T:=e X X D t t r J d l (by unfold J;simp;gcongr;omega)
 rw[pow_one] at T
 have o:r*(6*#(eX X m)*n)<=6*a*n^3:=calc _<=r*(6*(a*r^12*n)*n):=by gcongr
  _=6*a*r^13*n^2:=by ring
  _<=6*a*n*n^2:=by
   have:r^13<=n:=by omega
   gcongr
  _=_:=by ring
 refine(Nm _ (xu t m J)).t ?_
 rw[mul_add]
 exact(Na o T).t (by rw[←add_mul];exact Nl _ (NR _ _))
section
variable{T:Nat}
variable{M d R p q:Nat}{S:Finset Tp}
def Ao(U W:Finset P1)(t:Tp):=(t.1∈U∧t.2∈W)∨(t.1∈W∧t.2∈U)
lemma CHN(x:lst X m)(s:2*m<=N)(z:2*q<=N^2) (hu:#U<=q)(w:#W<=p*q) (F:∀t∈S,U0 X m J t)(l:∀t∈S,Ao U W t):#S<=8134944*(p*#U+#W)*N*gS J:=by
 induction p generalizing W S with
 |zero=>
  have u:S=∅:=Fq λt h=>by simpa[Ao,FZ.1 (by simpa using w)] using l t h
  simp[u] |succ p ih=>
  obtain⟨A,o,hc⟩:=eE (min_le_left #W q)
  let B:=W \ A
  have e:#B+#A=#W:=fa o
  have v:#B<=p*q:=by
   rw[add_mul,one_mul] at w
   omega
  let V:=S.filter (Ao U A)
  have a:#V<=8134944*(#U+#A)*N*gS J:=by
   have b:V⊆M4 id (saf X m (U∪A)) J:=by
    rintro⟨i,j⟩ h
    obtain⟨h,e⟩:=Fm.1 h
    rcases e with⟨T,H⟩|⟨T,H⟩
    ·exact IA (F _ h) (Fu _ T) (Fr _ H)
    exact IA (F _ h) (Fr _ T) (Fu _ H)
   have y:=FU U A
   exact(Fc b).t ((yY x s (by omega:(U∪A).card<=N^2)).t (by gcongr))
  have c:#(S \ V)<=8134944*(p*#U+#B)*N*gS J:=by
   refine ih v (λt h=>F t (mem_sdiff.1 h).1) ?_
   intro t h
   obtain⟨h,K⟩:=mem_sdiff.1 h
   rcases l _ h with⟨T,H⟩|⟨T,H⟩
   ·exact Or.inl ⟨T,mem_sdiff.2 ⟨H,λg=>K (Fm.2 ⟨h,Or.inl ⟨T,g⟩⟩)⟩⟩
   exact Or.inr ⟨mem_sdiff.2 ⟨T,λf=>K (Fm.2 ⟨h,Or.inr ⟨f,H⟩⟩)⟩,H⟩
  rw[←fa (show V⊆S from Ff ..)]
  exact(Na c a).t (le_of_eq (by rw[←e];ring))
lemma Jb(h:Bg X n (M*d) B m J)(c:0<d)(e:d<=M) (s:0<R)(o:R^2<=M)(y:R<=n)(H:0<T) (q:M*#U<=T*n^2)(Q:d*#W<=T*n^2) (K:∀t∈S,a1 X t)(A:∀t∈S,Ao U W t):R*d*#S<=(195238656*T^2*gS J+B)*n^3:=by
 let p:=M/d+1
 let Z:=T*(n/R+1)
 have V:M<=d*p∧d*p<=2*M:=i9 c e
 have g:n<=R*(n/R+1)∧R*(n/R+1)<=2*n:=i9 s y
 have u:0<M:=c.te e
 have a:R<=M:=(NS (by decide:2≠0) _).t o
 have b:R*d<=M*d:=Nl _ a
 have z:n<=R*Z:=g.1.t (Nm _ (Nt _ H))
 have l:R*Z<=2*T*n:=by
  unfold Z
  rw[mul_left_comm]
  exact(Nm _ g.2).t (le_of_eq (by ring))
 have G:m<=2*Z:=by
  apply No _ s
  calc _<=M*d*m:=Nl _ (a.t (Nr _ c))
   _<=2*n:=h.h0
   _<=2*(R*Z):=Nm _ z
   _=_:=by ring
 have C:T*n^2<=M*Z^2:=calc
  _<=T^2*(R*(n/R+1))^2:=NM (NS (by decide) _) (Np g.1 _)
  _=R^2*Z^2:=by unfold Z;ring
  _<=_:=Nl _ o
 have v:#U<=Z^2:=No (q.t C) u
 have w:#W<=p*Z^2:=by
  apply No _ c
  rw[←mul_assoc]
  exact Q.t (C.t (Nl _ V.1))
 have f:d*(p*#U+#W)<=3*T*n^2:=by
  rw[mul_add,←mul_assoc]
  nlinarith only[Q,q,Nl #U V.2]
 let k:=S \ Vl X m J
 have x:#k<=8134944*(p*#U+#W)*(4*Z)*gS J:=CHN h.vM (by omega) (by nlinarith) v w (λt H=>⟨K t (mem_sdiff.1 H).1,(mem_sdiff.1 H).2⟩) (λt H=>A t (mem_sdiff.1 H).1)
 have P:R*d*#k<=195238656*T^2*gS J*n^3:=calc _<=_:=Nm (R*d) x
  _=32539776*(d*(p*#U+#W))*(R*Z)*gS J:=by ring
  _<=32539776*(3*T*n^2)*(2*T*n)*gS J:=Nl _
   (NM (Nm _ f) l)
  _=_:=by ring
 have j:R*d*#(Vl X m J)<=B*n^3:=(Nl _ b).t h.DSC
 rw[add_mul]
 refine le_trans (Nm _ (fA (t:=Vl X m J))) ?_
 rw[mul_add]
 exact Na P j
end
end NY.Lb
end
section
open Finset Filter Real
open scoped Classical ComplexConjugate
namespace NY.Wv
section
variable{ι κ α β γ τ:Type}
variable{w:SC ι}{v:SC κ}{x:ι->α}{y:ι->β}{z:ι->γ} {i j k:ι}{s t:Set ι}{d a e b r c:Real}
section
open NY.Sw NY.Sw.oo NY.SK
variable{P:ι->Finset Complex}{p q:κ->ι}{X Y Z W:ι->Complex}
structure SC.JF(w:SC ι):Prop where
 gw:∀a,∀ᶠ i in w.F,w.R a i<=w.n i
 Ty:w.O (λi=>(gS (gS (w.n i)):Real)) 0
def SC.Mk(w:SC ι)(P:ι->Finset Complex):=w.JF∧w.Dy P∧∃(C B:Nat)(D:ι->Finset Real),w.Dy D∧∀ᶠ i in w.F,SP (P i) (D i) (w.n i) C∧Lb.SJ (P i) (w.n i) B
lemma SC.JF.o0(m:w.JF)(x:ι->α):(w.o0 x).JF:=⟨m.gw,m.Ty⟩
lemma SC.JF.l0(m:w.JF)(g:v.L0 w p):v.JF:=by
 constructor
 ·intro a
  filter_upwards[g.l5.e (m.gw a)] with i hi
  rwa[g.R,g.n]
 ·apply(m.Ty.l0 g).c1
  exact Eventually.of_forall λi=>by simp[g.n]
lemma SC.Mk.o0(m:w.Mk P)(x:ι->α):(w.o0 x).Mk P:=by
 let⟨h,g,C,B,D,H,f⟩:=m
 exact⟨h.o0 x,g.o0 x,C,B,D,H.o0 x,f⟩
lemma SC.Mk.l0(m:w.Mk P)(g:v.L0 w p):v.Mk (P∘p):=by
 let⟨h,e,C,B,D,H,f⟩:=m
 refine⟨h.l0 g,e.l0 g,C,B,D∘p,H.l0 g,?_⟩
 filter_upwards[g.l5.e f] with i q
 rw[g.n]
 exact q
lemma WE(h:0<w.n i):w.aJ 1 0 i=w.n i:=by simp[SC.aJ,Rp (by exact_mod_cast h:(0:Real)<w.n i)]
lemma Kt(h:0<w.n i)(k:Nat):w.aJ k a i=(w.n i:Real)^k*w.R a i:=by rw[SC.RF,SC.aJ,Ra,RN,Rp (by exact_mod_cast h:(0:Real)<w.n i)]
lemma SC.JF.KB(h:w.JF) a b:∀ᶠ i in w.F,w.R a i<w.aJ 1 b i:=by
 filter_upwards[h.gw (a-b+1),w.YR (show a-b<a-b+1 by linarith),w.np] with i f H g
 rw[Rsb] at H
 rw[show w.aJ 1 b i=w.n i*w.R b i by simpa using Kt (a:=b) g 1]
 exact(div_lt_iff₀ (w.rP ..)).1 (H.te f)
lemma h7{S}(g:w.Dy S)(m:∀ᶠ i in w.F,x i∈S i) (h:∀r>a,∀ᶠ i in w.F,(#(S i):Real)<=w.aJ d r i):w.Hi x d a:=by
 let⟨s,T,hg⟩:=g
 intro r l
 refine⟨s∩{i|x i∈S i},iM T m,?_⟩
 filter_upwards[T,h _ l] with i hi f
 refine le_trans (nC.2 (Fc ?_)) f
 intro u t
 obtain⟨j,⟨H,J⟩,rfl⟩:=MB.1 t
 grind
lemma SC.Mk.cQ(m:w.Mk P)(f:∀ᶠ i in w.F,X i∈P i):w.Hi X 1 0:=by
 let⟨_,g,C,B,D,_,h⟩:=m
 apply h7 g f
 intro r H
 filter_upwards[h,w.np,w.lt H 1] with i p n T
 rw[p.1.basic.s3,←WE n]
 exact T.le
abbrev gD(X Y:ι->Complex) i:=‖X i-Y i‖
lemma SC.Mk.L5(m:w.Mk P)(o:∀ᶠ i in w.F,X i∈P i) (u:∀ᶠ i in w.F,Y i∈P i):w.Hi (gD X Y) 1 0:=by
 let⟨_,_,C,B,D,f,H⟩:=m
 refine h7 f ?_ ?_
 ·filter_upwards[o,u,H] with i a b h
  exact h.1.basic.c5 _ a _ b
 intro r l
 filter_upwards[H,w.np,w.S5 1 l C] with i p g T
 rw[WE g] at T
 exact le_trans (by exact_mod_cast p.1.s6:((D i).card:Real)<=C*w.n i) T.le
lemma SC.Mk.pA(m:w.Mk P)(u:∀ᶠ i in w.F,Y i∈P i) X:w.RA Y (Wv.jn X (gD X Y)):=by
 let⟨_,⟨s,t,h⟩,C,B,D,A,l⟩:=m
 let S:=λi=>(P i).filter λz=>‖z-X i‖=gD X Y i
 let f:(w.o0 (Wv.jn X (gD X Y))).Dy S:=by
  refine⟨s,t,λi hi j J g=>?_⟩
  obtain⟨H,o,K⟩:=(by simpa only[Oe,jn,Prod.mk.injEq] using g)
  unfold S
  rw[h i hi j J H,o,K]
 refine h7 f ?_ ?_
 ·filter_upwards[u] with i hi
  exact Fm.2 ⟨hi,norm_sub_rev ..⟩
 intro r n
 filter_upwards[l,w.VR n 3] with i hi T
 exact le_trans (by exact_mod_cast hi.1.pA (X i) _:((S i).card:Real)<=3) T.le
lemma SC.O_L(w:SC ι):w.O w.L 0:=by
 intro r H
 filter_upwards[w.pos,w.lp.e (Fg (2/r^2))] with i p h
 rw[Re,abs_of_pos p,SC.RF]
 refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (mul_pos H p).le 2)
 rw[mul_pow,Nat.factorial_two,NN]
 nlinarith[mul_le_mul_of_nonneg_right ((div_le_iff₀ (by bound:0<r^2)).1 h) p.le]
def SC.Yk(w:SC ι) a i:=⌊w.R a i⌋₊
lemma Tk(w:SC ι)(a:Real)(i:ι):(w.Yk a i:Real)<=w.R a i:=tR (w.rP ..).le
lemma kp(h:0<w.L i)(e:0<=a):0<w.Yk a i:=by
 apply Nat.floor_pos.2
 rw[SC.RF]
 exact RO.2 (mul_nonneg e h.le)
lemma Rtc(H:0<w.L i)(e:0<=a):w.R a i<=2*w.Yk a i:=by
 have hp:(1:Real)<=w.Yk a i:=by exact_mod_cast kp H e
 have h:w.R a i<w.Yk a i+1:=lF _
 linarith
abbrev kd(w:SC ι)(a b:Real)(i:ι):=show _<=w.Yk (a+b) i by
 apply NK
 rw[nc,RB]
 exact mul_le_mul (Tk ..) (Tk ..) (by simp) (w.rP ..).le
lemma Tck(w:SC ι) a i:w.Yk (a/2) i^2<=w.Yk a i:=by simpa only[sq,add_halves] using kd w (a/2) (a/2) i
lemma Rpw(w:SC ι) a i(k:Nat):w.R a i^k=w.R (k*a) i:=by rw[SC.RF,SC.RF,mul_assoc,RN]
lemma SC.JF.uo(m:w.JF) B(h:0<=a):w.O (λi=>(↑(B+6*gS (w.Yk a i)+gS (gS (w.n i))):Real)) 0:=by
 apply(((Oc w (B:Real)).add ((Oc w (6:Real)).t3 (by
  apply((w.O_L.t3 (Oc w (a/log 2))).add (Oc w 1)).of_le
  filter_upwards[w.pos] with i p
  have H:(2:Real)^(tg 2 _)<=w.R a i:=le_trans (by exact_mod_cast Nw 2 (kp p h).ne':(2:Real)^(tg 2 _)<=w.Yk a i) (Tk ..)
  have h:=Rg (by positivity) H
  rw[rp,SC.RF,log_exp] at h
  simp only[Re,Pi.add_apply,Pi.mul_apply]
  refine le_trans ?_ (le_abs_self _)
  rw[abs_of_nonneg (by positivity),gS,tC,cO,←mul_div_assoc,mul_comm (w.L i)]
  exact add_le_add_left ((le_div_iff₀ (log_pos (by norm_num:(1:Real)<2))).2 h) _:w.O (λi=>(gS (w.Yk a i):Real)) 0))).add m.Ty).c1
 exact Eventually.of_forall λi=>by simp
section
lemma wW(p:0<w.L i)(g:0<w.n i)(H:0<e) {k:Nat}(h:k<=w.aJ 2 (-a+e) i):w.Yk a i*k<=2*w.Yk e i*w.n i^2:=by
 have f:=calc _<=w.R a i*w.aJ 2 (-a+e) i:=mul_le_mul (Tk ..) h (by simp) (w.rP _ _).le
  _=w.R e i*(w.n i:Real)^2:=by
   rw[show w.aJ 2 (-a+e) i=(w.n i:Real)^2*w.R (-a+e) i by
    simpa using Kt (a:=-a+e) g 2,RB,Rk]
   field_simp [(w.rP a i).ne']
  _<=_:=mul_le_mul_of_nonneg_right (Rtc p H.le) (by simp)
 exact_mod_cast f
variable{u v':ι->P1}{f:ι->Lb.Tp}
lemma SC.Mk.aY(m:w.Mk P)(hb:0<=b)(ha:b<=a)
  (hu:w.Hi u 2 (-a))(hv:w.Hi v' 2 (-b))
  (hf:∀ᶠ i in w.F,Lb.a1 (P i) (f i))
  (hg:∀i,f i=(u i,v' i)∨f i=(v' i,u i)):w.Hi f 3 (-(a/2+b)):=by
 obtain⟨M,⟨s,k,g⟩,C,B,D,_,E⟩:=m
 intro r hr
 let e:=(r+(a/2+b))/4
 have l:0<e:=by unfold e;linarith
 obtain⟨F,I,G⟩:=hu (-a+e) (by linarith)
 obtain⟨p,Q,V⟩:=hv (-b+e) (by linarith)
 let t:=(s∩{i | Lb.a1 (P i) (f i)})∩(F∩p)
 refine⟨t,iM (iM k hf) (iM I Q),?_⟩
 filter_upwards[E,w.np,w.pos,(show ∀ᶠ i in w.F,30*w.Yk (a+b) i^13<=w.n i by
  filter_upwards[w.VR one_pos 30,M.gw (1+(13:Nat)*(a+b))] with i q h
  rw[RB,←Rpw] at h
  have T:(30:Real)*(w.Yk (a+b) i:Real)^13<=w.n i:=le_trans (mul_le_mul q.le (pow_le_pow_left₀ (Nn _) (Tk ..) 13)
    (by positivity) (w.rP _ _).le) h
  exact_mod_cast T),w.VR l (4000000000+4*B),M.uo B (show 0<=a+b by linarith) e l,k,G,V,M.gw (a/2)]
  with i M L q v hw X T hu hv Y
 let U:=w.b6 F u i
 let W:=w.b6 p v' i
 let S:=w.b6 t f i
 have K:=kp q hb
 have y:w.Yk b i<=w.Yk a i:=by
  apply Nat.floor_mono
  rw[SC.RF,SC.RF]
  exact Rx.2 (mul_le_mul_of_nonneg_right ha q.le)
 have Z:=kp q (show 0<=a/2 by linarith)
 obtain⟨m,J,z⟩:=M.2 _ (nP (K.te y) K) ((Nm _ (Np (kd ..) _)).t v)
 have H:=by
  rw[Re,abs_of_nonneg (by positivity)] at X
  exact(nC.2 (z.uo.t (Nd
   (NA (Nm _ (tS (NH
    (kd ..)))) _) _))).t X
 have O:=nC.1 ((Tk ..).t Y)
 have o (x)(hx:x∈S):Lb.a1 (P i) x:=by
  obtain⟨j,⟨h,H⟩,rfl⟩:=MB.1 hx
  rw[g i T j H.1.1 h]
  exact H.1.2
 have A (x)(hx:x∈S):Lb.Ao U W x:=by
  obtain⟨j,⟨h,H⟩,rfl⟩:=MB.1 hx
  have hu:u j∈U:=MB.2 ⟨j,⟨h,H.2.1⟩,rfl⟩
  have hv:v' j∈W:=MB.2 ⟨j,⟨h,H.2.2⟩,rfl⟩
  rcases hg j with e|e
  ·rw[e];exact Or.inl ⟨hu,hv⟩
  rw[e];exact Or.inr ⟨hv,hu⟩
 rw[show r=-(a/2+b)+(e+e+e+e) by unfold e;ring]
 let c:=#(w.b6 t f i);let d:=(Lb.Jb z K y Z (Tck ..) O (nP (by decide)
   (kp q l.le)) (wW q L l hu) (wW q L l hv) o A);have hu:1<=w.R e i:=by linarith[(Nn (α:=Real) B)]
 have g:(0:Real)<w.R e i:=w.rP _ _
 have H:1<=w.R e i^2*w.R e i:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) hu
 have X:w.R (a/2+b) i*c<=(w.n i:Real)^3*w.R (e+e+e+e) i:=calc
  _<=4*((w.Yk (a/2) i:Real)*w.Yk b i*c):=by
   rw[RB,show 4*((w.Yk (a/2) i:Real)*w.Yk b i*c)=(2*w.Yk (a/2) i)*(2*w.Yk b i)*c by ring]
   exact mul_le_mul_of_nonneg_right (mul_le_mul (Rtc q (by linarith)) (Rtc q hb)
    (w.rP _ _).le (by positivity)) (by positivity)
  _<=4*((195238656*(2*(w.Yk e i:Real))^2*gS J+B)*(w.n i:Real)^3):=by
   exact mul_le_mul_of_nonneg_left (by exact_mod_cast d) (by norm_num)
  _<=4*((195238656*(2*w.R e i)^2*w.R e i+B*(w.R e i^2*w.R e i))*(w.n i:Real)^3):=by
   have l:=Nn (α:=Real) B
   have o:=le_mul_of_one_le_right l H
   gcongr
   exact Tk ..
  _=(w.n i:Real)^3*((3123818496+4*B)*(w.R e i^2*w.R e i)):=by ring
  _<=(w.n i:Real)^3*(w.R e i*(w.R e i^2*w.R e i)):=by
   gcongr
   linarith
  _=_:=by simp only[RB];ring
 rw[show w.aJ 3 (-(a/2+b)+(e+e+e+e)) i=(w.n i:Real)^3*w.R (-(a/2+b)+(e+e+e+e)) i by
   simpa using Kt (a:=-(a/2+b)+(e+e+e+e)) L 3,RB,Rk]
 rw[inv_mul_eq_div,←mul_div_assoc]
 exact(le_div_iff₀ (w.rP _ _)).2 (by rw[mul_comm];exact X)
lemma SC.Mk.LST(m:w.Mk P) (U:w.Hi u 2 (-a))(v:w.Hi v' 2 (-b)) (f:∀ᶠ i in w.F,Lb.a1 (P i) (u i,v' i)):w.Hi (Wv.jn u v') 3 (-(min (a/2+b) (b/2+a))):=by
 have c (u:ι->P1)(h:∀ᶠ i in w.F,u i∈P i×ˢ P i) (a:Real)(U:w.Hi u 2 (-a)):w.Hi u 2 (-(max a 0)):=by
  rcases le_total 0 a with A|A
  ·rwa[max_eq_left A]
  rw[max_eq_right A,neg_zero]
  have l:=m.cQ (X:=λi=>(u i).1) (h.m λ_ e=>(Fp.1 e).1)
  have n:=m.cQ (X:=λi=>(u i).2) (h.m λ_ e=>(Fp.1 e).2)
  have T:=l.p0 n
  norm_num at T
  exact T
 have H:=c u (f.m λ_ e=>e.1) a U
 have g:=c v' (f.m λ_ e=>e.2.1) b v
 rcases le_total b a with h|h
 ·apply(m.aY (le_max_right b 0) (max_le_max h le_rfl) H g f (λ_=>Or.inl rfl)).mono
  linarith[le_max_left a (0:Real),le_max_left b (0:Real),min_le_left (a/2+b) (b/2+a)]
 apply(m.aY (le_max_right a 0) (max_le_max h le_rfl) g H f (λ_=>Or.inr rfl)).mono
 linarith[le_max_left a (0:Real),le_max_left b (0:Real),min_le_right (a/2+b) (b/2+a)]
end
end
section
variable{p q:κ->ι}{f g h k l m:ι->Complex}{H t₀:Real}
structure SC.HJ(v:SC κ)(w:SC ι)(p q:κ->ι)(x:ι->α) (y:ι->β)(z:ι->γ)(H:Real):Prop extends v.pE w p q where
 pA:x∘p=x∘q
 vZ:y∘p=y∘q
 h0:(v.o0 p).Lo (z∘q) 0 H
lemma SC.pE.f2(gl:v.pE w p q)(h:(w.o0 x).Dy z)(e:x∘p=x∘q):z∘p=ᶠ[v.F] z∘q:=by
 obtain⟨s,T,g⟩:=h
 filter_upwards[gl.ll.l5.e T,gl.right.l5.e T] with i t J
 exact g _ t _ J (Oe.2 ⟨gl.a2 i,congrFun e i⟩)
lemma SC.pE.s8(_gl:v.pE w p q)(m:ι->τ):v.RA (m∘p) p:=(DO _ _ λe=>congrArg m (Oe.1 e).2).rk
abbrev SC.HJ.Gp(gl:v.HJ w p q x y z H) (h:∀r>0,∃t b,0<t∧t<=r∧b<H∧(w.o0 (Wv.jn x (Wv.jn y (w.p0 t f g)))).Hi z 0 b):=show _∨v.I _ 0 by
 rcases bo v (f∘p-f∘q) 0 with⟨d,D,S⟩|hu
 ·rcases bo v (g∘p-g∘q) 0 with⟨e,u,s⟩|hu
  ·let⟨t,b,_,T,B,A⟩:=h (-(max d e)) (by simp[D,u])
   let n:=(S.mono (show d<=-t by linarith[le_max_left d e])).f1.rk
   let o:=(s.mono (show e<=-t by linarith[le_max_right d e])).f1.rk
   rw[gl.right.c0,gl.ll.c0] at n o
   exact False.elim ((by
    have n:v.RA ((Wv.jn x (Wv.jn y (w.p0 t f g)))∘q) p:=by
     change v.RA (Wv.jn (x∘q) (Wv.jn (y∘q) ((w.p0 t f g)∘q))) p
     rw[←gl.pA,←gl.vZ]
     exact(DO (v.o0 p) _ λe=>congrArg x (Oe.1 e).2).rk.p0 ((DO (v.o0 p) _ λe=>congrArg y (Oe.1 e).2).rk.p0 ((n.trans (gl.topE.s8 _)).p0 (o.trans (gl.topE.s8 _))))
    exact B.ng (gl.h0.le ((A.l0 (gl.right.o0 _)).C6 n)):False))
  ·exact Or.inr hu
 ·exact Or.inl hu
end
section
open NY.Sw NY.Sw.oo NY.SK
variable{P:ι->Finset Complex}{p q:κ->ι}{X Y Z W:ι->Complex}
structure SC.eH(w:SC ι)(P:ι->Finset Complex)(X Y:ι->Complex):Prop where
 MK:w.Mk P
 fst:∀ᶠ i in w.F,X i∈P i
 snd:∀ᶠ i in w.F,Y i∈P i
 f4:w.Lo (Wv.jn X Y) 2 0
lemma SC.eH.swap(m:w.eH P X Y):w.eH P Y X:=⟨m.MK,m.snd,m.fst,m.f4.swap⟩
abbrev SC.eH.hi(m:w.eH P X Y):=m.MK.cQ m.fst
lemma SC.eH.g1(m:w.eH P X Y):(w.o0 Y).Lo X 1 0:=by
 let h:=m.f4.swap.RZ m.swap.hi
 norm_num at h
 exact h
lemma SC.eH.p3(m:w.eH P X Y):w.SZ X 1 0:=⟨m.g1.F5,m.hi⟩
lemma rdD(w:SC ι) X Y:w.RA (gD X Y) (Wv.jn X Y):=(DO _ _ λh=>congrArg (λz:P1=>‖z.1-z.2‖) (Oe.1 h).2).rk
lemma GW(X Y:ι->Complex):gD X Y=gD Y X:=funext λ_=>norm_sub_rev ..
lemma SC.eH.radius(m:w.eH P X Y):(w.o0 X).SZ (gD X Y) 1 0:=⟨m.swap.g1.uz (m.MK.pA m.snd X).To,(m.MK.L5 m.fst m.snd).o0 _⟩
lemma SC.eH.L5(m:w.eH P X Y):w.SZ (gD X Y) 1 0:=⟨m.radius.lo.F5,m.MK.L5 m.fst m.snd⟩
def GD(X Y Z W:ι->Complex):=Wv.jn (Wv.jn X Z) (Wv.jn Y W)
lemma SC.eH.g5(m:w.eH P X Y)(A:w.Hi (Wv.jn x (gD X Y)) 1 c):∃(κ:Type)(v:SC κ)(p q:κ->ι),v.pE w p q∧x∘p=x∘q∧(∀ᶠ i in v.F,Lb.a1 (P (p i)) (GD (X∘p) (Y∘p) (X∘q) (Y∘q) i))∧v.Lo (GD (X∘p) (Y∘p) (X∘q) (Y∘q)) 3 (-c):=by
 let⟨κ,v,p,q,gl,n,u⟩:=dR (m.f4.HI A)
 refine⟨κ,v,p,q,gl,funext λi=>congrArg Pf (congrFun n i),?_,?_⟩
 ·filter_upwards[gl.ll.l5.e m.fst,gl.ll.l5.e m.snd,gl.right.l5.e m.fst,gl.right.l5.e m.snd,gl.ll.l5.e (show ∀ᶠ i in w.F,X i≠Y i by
    by_contra e
    let H:=(a9 e).m λ_ h=>not_not.1 h
    let D:(w.o0 Y).Dy X:=by
     refine⟨{i|X i=Y i},H,λi hi j J g=>?_⟩
     exact Eq.trans hi (((Oe.1 g).2).t (Eq.symm J))
    exact(let c:=D.s3.hi;(by
     obtain⟨s,t,f⟩:=c (0+1) (by linarith)
     obtain⟨i,hi,c,H⟩:=((m.g1 (0-1) (by linarith) s t).and (f.and ((m.MK.1.o0 Y).KB (0+1) (0-1)))).exists
     exact H.ng (hi.t c):False))),gl.sJ m.MK.2.1] with i g l H f D T
  rw[←show P (p i)=P (q i) from T] at H f
  exact⟨Fp.2 ⟨g,H⟩,Fp.2 ⟨l,f⟩,D,congrArg Ps (congrFun n i)⟩
 let o:=(m.f4.l0 gl.ll).C2 (u.lV gl.ll _)
 norm_num at o
 exact o.g1 (DO _ _ λh=>congrArg Lb.Ek (Oe.1 h).2)
lemma SC.Hi.a4(H:w.Hi x d a)(f:w.Lo y 0 b)(h:w.RA y x):(w.o0 y).Hi x d (a-b):=by simpa[sub_zero] using(H.a6 h).swap.RZ f
lemma SC.Hi.SHR(h:w.Hi x d a)(H:w.Hi y e b)(f:w.Lo z 0 c) (r:w.RA z x)(p:w.RA z y):w.Hi (Wv.jn x y) (d+e) (a+b-c):=by
 rw[add_sub_assoc]
 exact h.C2 ((H.a4 f p).C6 r)
lemma SC.eH.vO(m:w.eH P X Y)(rx:w.RA x X)(ry:w.RA y Y) (f:w.Hi x 0 r)(g:w.Hi y 0 r) (rz:w.RA z (gD X Y))(h:w.RA z (Wv.jn x y)):w.Hi z 0 (r/2):=by
 obtain⟨a,A⟩:=f.s3
 obtain⟨b,B⟩:=g.s3
 have l:w.Lo (Wv.jn (Wv.jn x y) (gD X Y)) 1 (min (a/2+b) (b/2+a)):=by
  apply pV
  intro c T
  obtain⟨κ,v,p,q,gl,f,t,l⟩:=m.g5 T
  have h:=(m.hi.l0 gl.ll).SHR (m.hi.l0 gl.right) (A.lo.l0 gl.ll) (rx.l0 gl.ll)
    (by rw[show x∘p=x∘q from funext λi=>congrArg Pf (congrFun f i)]
        exact rx.l0 gl.right)
  have H:=(m.swap.hi.l0 gl.ll).SHR (m.swap.hi.l0 gl.right) (B.lo.l0 gl.ll) (ry.l0 gl.ll)
    (by rw[show y∘p=y∘q from funext λi=>congrArg Ps (congrFun f i)]
        exact ry.l0 gl.right)
  norm_num at h H
  exact neg_le_neg_iff.1 (l.le ((m.MK.l0 gl.ll).LST h H t))
 apply pH
 intro c T
 have S:=(A.hi.p0 B.hi).SHR m.L5.hi T h rz
 rw[zero_add,zero_add,add_zero] at S
 rcases min_choice (a/2+b) (b/2+a) with H|H<;>
  linarith only[H,l.le S,A.lo.le f,B.lo.le g]
lemma SC.eH.Kw(m:w.eH P X Y)(H:w.Hi x 0 a)(f:w.Hi y 0 b) (g:w.Lo z 0 c)(r:w.RA z (gD X Y))(h:w.RA z (Wv.jn x y)):w.Hi (Wv.jn (Wv.jn x y) (gD X Y)) 1 (a+b-c):=by simpa only[zero_add,add_zero] using(H.p0 f).SHR m.L5.hi g h r
structure SC.EM(w:SC ι)(P:ι->Finset Complex)(X Y Z W:ι->Complex):Prop where
 MK:w.Mk P
 vM:∀ᶠ i in w.F,Lb.a1 (P i) (GD X Y Z W i)
 f4:w.Lo (GD X Y Z W) 3 0
abbrev SC.EM.pA(m:w.EM P X Y Z W):=show w.RA W _ by
 refine(m.MK.pA (m.vM.m λ_ e=>(Fp.1 e.2.1).2) Z).trans ?_
 refine((LR w (Wv.jn X Z) Y).snd).p0 (SC.Dy.rk ?_)
 refine⟨{i|Lb.a1 (P i) _},m.vM,λi hi j J h=>?_⟩
 let e:=(Oe.1 h).2
 let H:=congrArg (λz:P1×Complex=>‖z.1.1-z.2‖) e
 exact Eq.trans (Eq.symm hi.2.2.2) (H.t J.2.2.2)
lemma SC.EM.rH(m:w.EM P X Y Z W):w.eH P X Z:=by
 refine⟨m.MK,m.vM.m λ_ e=>(Fp.1 e.1).1,m.vM.m λ_ e=>(Fp.1 e.1).2,?_⟩
 apply pV
 intro t T
 have H:=m.MK.cQ (X:=Y) (m.vM.m λ_ e=>(Fp.1 e.2.1).1)
 have h:w.Hi _ (2+1) (t+0):=((T.p0 H).a6 m.pA).uz ((LR _ _ _).fst.p0 (((LR _ _ _).snd).p0 (rR _ _ _)))
 norm_num at h
 exact m.f4.le h
lemma SC.eH.aQ(m:w.eH P X Y){f g:ι->Complex}
  (E:w.RA (w.c0 a f) X)(F:w.RA (w.c0 a g) Y)(I:w.Hi (w.c0 a f) 0 b)
  (o:w.RA (w.c0 a (f+g)) (gD X Y)):w.Hi (w.c0 a f) 0 0:=by
 obtain⟨S,v,p,q,gl,l,M⟩:∃(S:Type)(v:SC S)(p q:S->ι),v.pE w p q/\(w.c0 a (f+g))∘p=(w.c0 a (f+g))∘q∧v.EM (P∘p) (X∘p) (Y∘p) (X∘q) (Y∘q):=by
  obtain⟨S,v,p,q,gl,H,E,l⟩:=m.g5 (m.L5.hi.a6 o).swap
  rw[neg_zero] at l
  exact⟨S,v,p,q,gl,H,m.MK.l0 gl.ll,E,l⟩
 have K:v.O ((f∘p-f∘q)-(g∘q-g∘p)) (-a):=by
  apply(gl.eq l).c1
  exact Eventually.of_forall λi=>by
   simp only[Fa,Pi.add_apply,Pi.sub_apply]
   ring
 have A:=E.l0 gl.ll
 have B:=E.l0 gl.right
 have C:=F.l0 gl.ll
 have D:=F.l0 gl.right
 rw[←gl.ll.c0] at A C
 rw[←gl.right.c0] at B D
 have u:=rD (A.S8 (X∘q)) (B.C8 (X∘p))
 have G:=K.rk.trans (rD (D.C8 (Y∘p)) (C.S8 (Y∘q)))
 have h:=(I.l0 gl.ll).p0 (I.l0 gl.right)
 rw[←gl.ll.c0,←gl.right.c0,zero_add] at h
 have J:=(let d:=v.c0 a (f∘p-f∘q);let j:=X∘p;let k:=Y∘p;let r:=Y∘q;let s:=h.uz (rD (LR _ _ _) (rR _ _ _));show v.Hi d 0 0 by
  obtain⟨c,C⟩:=s.s3
  have g:v.Hi (Wv.jn j (X∘q)) 2 0:=by
   simpa only[one_add_one_eq_two,add_zero] using M.rH.hi.p0 M.rH.swap.hi
  have F:v.Hi (Wv.jn k r) 2 0:=by
   have H:=M.MK.cQ (X:=k) (M.vM.m λ_ e=>(Fp.1 e.2.1).1)
   have f:=M.MK.cQ (X:=r) (M.vM.m λ_ e=>(Fp.1 e.2.1).2)
   simpa only[one_add_one_eq_two,add_zero] using H.p0 f
  have A:=g.a4 C.lo u
  have B:=F.a4 C.lo G
  rw[zero_sub] at A B
  have T:=(M.MK.o0 d).LST A B M.vM
  have l:=M.f4.HI C.hi
  rw[sub_zero,zero_sub] at l
  rw[min_self] at T
  exact C.hi.mono (by linarith only[l.le T]))
 have H:(v.o0 (X∘q)).Hi (v.c0 a (f∘p)) 0 0:=by
  have n:=dA (Sf (v.o0 (X∘q)) (v.c0 a (f∘p-f∘q)))
   (show(v.o0 (X∘q)).RA (v.c0 a (f∘q)) _ from SC.Hi.o0 B _)
  rw[sub_add_cancel] at n
  exact(J.o0 _).uz n
 rw[gl.ll.c0] at H
 exact pH λt L=>((let c:=w.c0 a f∘p;let d:=X∘q;(by
  have I:=(M.rH.hi.a6 (E.l0 gl.ll)).swap.RZ (L.l0 gl.ll)
  rw[sub_zero,zero_sub] at I
  have F:=I.C6 (rR v d c)
  rw[oj] at F
  have l:=M.rH.g1.yv F
  rwa[sub_self,zero_sub,neg_neg] at l:(v.o0 d).Lo c 0 t))).le H
section
structure Pu where
 points:Finset Complex
 u:Complex->Complex
 v:Complex->Complex
 vO:Real->Complex
def Pu.oC(C:Pu):=∀x∈C.points,∀y∈C.points,(C.u x-C.u y)*(C.v x-C.v y)=C.vO ‖x-y‖
abbrev YP(C:ι->Pu) i:=(C i).points
abbrev cu(C:ι->Pu)(X:ι->Complex) i:=(C i).u (X i)
abbrev cv(C:ι->Pu)(X:ι->Complex) i:=(C i).v (X i)
abbrev cd(C:ι->Pu) X Y:=(cu C X-cu C Y)*(cv C X-cv C Y)
abbrev SC.px(w:SC ι) C t X:=w.p0 t (cu C X) (cv C X)
abbrev SC.bD(w:SC ι)(C:_) t X Y:=w.c0 t (cd C X Y)
variable{C:ι->Pu}
def SC.Kj(w:SC ι)(x:ι->α):=∀⦃i j⦄,w.b4 i=w.b4 j->x i=x j
structure SC.PH(w:SC ι)(C:ι->Pu):Prop where
 MK:w.Mk (YP C)
 f2:w.Kj C
 g0:∀ᶠ i in w.F,(C i).oC
lemma SC.Kj.dep(h:w.Kj x):w.Dy x:=DO _ _ λe=>h e
lemma SC.Kj.o0(h:w.Kj x)(y:ι->β):(w.o0 y).Kj x:=λ_ _ e=>h (Oe.1 e).1
lemma SC.Kj.l0(h:w.Kj x)(g:v.L0 w p):v.Kj (x∘p):=λ_ _ e=>h ((g.F4 ..).1 e)
lemma SC.Kj.eq(h:w.Kj x)(g:v.pE w p q):x∘p=x∘q:=funext λi=>h (g.a2 i)
lemma SC.PH.o0(h:w.PH C)(y:ι->β):(w.o0 y).PH C:=⟨h.MK.o0 y,h.f2.o0 y,h.g0⟩
lemma SC.PH.l0(h:w.PH C)(g:v.L0 w p):v.PH (C∘p):=⟨h.MK.l0 g,h.f2.l0 g,g.l5.e h.g0⟩
lemma SC.PH.du(h:w.PH C) X:(w.o0 X).Dy (cu C X):=by
 apply DO
 intro i j e
 unfold cu
 rw[h.f2 (Oe.1 e).1,(Oe.1 e).2]
lemma SC.PH.dv(h:w.PH C) X:(w.o0 X).Dy (cv C X):=by
 apply DO
 intro i j e
 unfold cv
 rw[h.f2 (Oe.1 e).1,(Oe.1 e).2]
lemma SC.PH.px(h:w.PH C)(a:Real)(X:ι->Complex):w.RA (w.px C a X) X:=(((h.du X).c0 a).p0 ((h.dv X).c0 a)).rk
lemma SC.PH.bD(h:w.PH C)(m:w.eH (YP C) X Y)(a:Real):w.RA (w.bD C a X Y) (gD X Y):=by
 have H:(w.o0 (gD X Y)).Dy (cd C X Y):=by
  refine⟨{i| (C i).oC∧X i∈(C i).points∧Y i∈(C i).points},h.g0.and (m.fst.and m.snd),?_⟩
  intro i p j J e
  change(C i).oC∧X i∈(C i).points∧Y i∈(C i).points at p
  change(C j).oC∧X j∈(C j).points∧Y j∈(C j).points at J
  exact(p.1 _ p.2.1 _ p.2.2).t ((congrArg₂ _ (h.f2 (Oe.1 e).1) (Oe.1 e).2).t (J.1 _ J.2.1 _ J.2.2).s)
 exact(H.c0 _).rk
lemma SC.PH.aQ(h:w.PH C)(m:w.eH (YP C) X Y){f g:ι->Complex} (A:0<=a)(F:w.RA (w.c0 a f) X)(G:w.RA (w.c0 a g) Y) (u:w.O f 0)(e:w.RA (w.c0 a (f+g)) (w.bD C b X Y)):w.Hi (w.c0 a f) 0 0:=m.aQ F G (Db u A) (e.trans (h.bD m b))
end
end
section
variable{p q:κ->ι}{X Y Z W:ι->Complex}
variable{f g h k l m:ι->Complex}{F G:Real->Real}{C:ι->Pu}
structure SC.Pp(w:SC ι)(C:ι->Pu)(X:ι->Complex)(F:Real->Real):Prop where
 pN:w.PH C
 Lv:∀ᶠ i in w.F,X i∈(C i).points
 f4:w.Lo X 1 0
 bu:w.O (cu C X) 0
 bv:w.O (cv C X) 0
 s3:∀a,0<=a->w.SZ (w.px C a X) 0 (F a)
abbrev SC.Pp.hi(h:w.Pp C X F):=h.pN.MK.cQ h.Lv
lemma SC.Pp.l0(h:w.Pp C X F)(e:v.L0 w p):v.Pp (C∘p) (X∘p) F:=by
 refine⟨h.pN.l0 e,e.l5.e h.Lv,h.f4.l0 e,h.bu.l0 e,h.bv.l0 e,?_⟩
 intro a A
 have T:=(h.s3 a A).l0 e
 unfold SC.px at T
 rw[←e.p0] at T
 exact T
lemma SC.Lo.ZW(h:(w.o0 x).Lo y d a)(g:w.Hi y d a) (r:w.RA z y)(H:w.Lo z 0 b):(w.o0 x).Lo z 0 b:=by
 have G:=(g.a4 H r).C6 (rR w x z)
 rw[oj] at G
 simpa using h.yv G
lemma SC.Pp.o0(h:w.Pp C X F)(e:(w.o0 x).Lo X 1 0):(w.o0 x).Pp C X F:=by
 refine⟨h.pN.o0 x,h.Lv,e,h.bu,h.bv,?_⟩
 intro a A
 exact⟨e.ZW h.hi (h.pN.px a X) (h.s3 a A).lo,(h.s3 a A).hi.o0 x⟩
lemma SC.Pp.nn(h:w.Pp C X F)(A:0<=a):0<=F a:=(h.s3 a A).hi.nn
abbrev SC.Pp.mono(h:w.Pp C X F)(A:0<=a)(e:a<=b):=(h.s3 a A).lo.le ((h.s3 b (A.t e)).hi.uz (pQ w _ _ e))
lemma SC.Pp.gN(h:w.Pp C X F)(A:0<=a)(e:a<=b):(w.o0 (w.px C a X)).SZ (w.px C b X) 0 (F b-F a):=by
 have L:=(h.s3 b (A.t e)).lo.HI (h.s3 a A).hi
 rw[sub_zero] at L
 exact⟨L,(h.s3 b (A.t e)).hi.a4 (h.s3 a A).lo (pQ w _ _ e)⟩
abbrev SC.Pp.wk(h:w.Pp C X F)(A:0<=a)(e:a<=b):=(h.gN A e).lo.le (UX w _ _ e)
abbrev SC.Pp.top(h:w.Pp C X F)(A:0<=a):=(h.s3 a A).lo.le (UW h.bu h.bv A)
lemma SC.Pp.zero(h:w.Pp C X F):F 0=0:=le_antisymm (by simpa using h.top le_rfl) (h.nn le_rfl)
structure SC.oU(w:SC ι)(C:ι->Pu)(X Y:ι->Complex) (F G:Real->Real):Prop where
 ll:w.Pp C X F
 right:w.Pp C Y G
 f4:w.Lo (Wv.jn X Y) 2 0
lemma SC.oU.rH(h:w.oU C X Y F G):w.eH (YP C) X Y:=⟨h.ll.pN.MK,h.ll.Lv,h.right.Lv,h.f4⟩
lemma SC.oU.swap(h:w.oU C X Y F G):w.oU C Y X G F:=⟨h.right,h.ll,h.f4.swap⟩
lemma SC.oU.o0(h:w.oU C X Y F G)(e:(w.o0 x).Lo (Wv.jn X Y) 2 0):(w.o0 x).oU C X Y F G:=by
 have H:(w.o0 x).eH (YP C) X Y:=⟨h.ll.pN.MK.o0 x,h.ll.Lv,h.right.Lv,e⟩
 exact⟨h.ll.o0 H.p3.lo,h.right.o0 H.swap.p3.lo,e⟩
abbrev SC.oU.O7(h:w.oU C X Y F G):=h.ll.o0 h.rH.g1
lemma SC.Pp.Zo(h:w.Pp C X F):∃(κ:Type)(v:SC κ)(p q:κ->ι),v.pE w p q∧v.oU (C∘p) (X∘p) (X∘q) F F∧(v.o0 p).Lo (X∘q) 1 0:=by
 let⟨κ,v,p,q,g,L⟩:=D4 h.f4
 let T:=(h.f4.l0 g.ll).C2 (L.lV g.ll X)
 norm_num at T
 exact⟨κ,v,p,q,g,⟨h.l0 g.ll,(by rw[h.pN.f2.eq g];exact h.l0 g.right),T⟩,L⟩
lemma SC.oU.b5(h:w.oU C X Y F G)(_ha:0<=a):w.RA (w.bD C a X Y) (Wv.jn (w.px C a X) (w.px C a Y)):=have H:=LR w _ _;have n:=rR w _ _;RM (rD H.fst n.fst) (rD H.snd n.snd) (h.ll.bu.sub h.right.bu) (h.ll.bv.sub h.right.bv)
abbrev SC.oU.l6(h:w.oU C X Y F G)(A:0<=a)(e:G a<=F a):=h.rH.vO (h.ll.pN.px a X) (h.ll.pN.px a Y) (h.ll.s3 a A).hi ((h.right.s3 a A).hi.mono e) (h.ll.pN.bD h.rH a) (h.b5 A)
def JP(s:Finset ι)(h:s.Nonempty):=ch h
def SC.rep(w:SC ι) i:=JP (w.b4 i) ⟨i,(w.M1 i i).2 rfl⟩
lemma SC.rps(H:w.b4 i=w.b4 j):w.rep i=w.rep j:=by
 unfold SC.rep
 simp[H]
lemma r7(w:SC ι) a f:∃g,(w.o0 (w.c0 a f)).Dy g∧w.O (f-g) (-a):=by
 let u:=w.o0 (w.c0 a f)
 refine⟨f∘u.rep,DO _ _ (λh=>congrArg f (SC.rps h)),Br ?_⟩
 apply Eventually.of_forall
 intro i
 have H:=Oe.1 ((u.M1 _ _).1 (CL _):u.b4 i=u.b4 (u.rep i))
 apply H.2.t
 simp only[SC.c0,SC.d7,jn,Fa,SC.R,bx H.1]
lemma SC.O.kE(h:w.O ((f-g)*(f+g)) a)(e:w.I f 0):w.O (f-g) a∨w.O (f+g) a:=by
 rcases bo w (f+g) 0 with⟨b,B,H⟩|hu
 ·let u:w.I (f-g) 0:=by
   rcases bo w (f-g) 0 with⟨c,C,n⟩|T
   ·let K:=(H.mono (le_max_left b c)).add (n.mono (le_max_right b c))
    let hu:=K.t3 (Oc w (1/2:Complex))
    let o:=hu.c1 (Eventually.of_forall λi=>by
     simp
     ring)
    exact False.elim ((max_lt B C).ng (e.le o))
   exact T
  rw[mul_comm] at h
  exact Or.inr (h.c9 u)
 ·exact Or.inl (h.c9 hu)
lemma VI (n:∀{κ}{v:SC κ}{p q},v.pE w p q->x∘p=x∘q->v.O (f∘p-f∘q) (-a)∨v.O (f∘p+f∘q) (-a)):w.RA (w.c0 a f) x:=by
 apply pH
 intro r o
 let⟨κ,v,p,q,g,G,L⟩:=dR o
 let H:v.RA (v.c0 a (f∘p)) p:=by
  rw[g.ll.c0]
  exact g.s8 _
 rw[←g.right.c0] at L
 rcases n g G with h|h
 ·exact L.le (h.f1.rk.trans H)
 rw[add_comm,←sub_neg_eq_add] at h
 exact L.le (h.rk.trans (RX H))
lemma Rds(w:SC ι) f a:w.RA (w.c0 a f) (w.c0 (a+a) (f*f)):=by
 apply VI
 intro κ v p q g h
 let H:v.O ((f∘p-f∘q)*(f∘p+f∘q)) (-(a+a)):=by
  apply(g.eq h).c1
  exact Eventually.of_forall λi=>by
   simp only[Fa,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
   ring
 rw[neg_add] at H
 rcases Km v (f∘p-f∘q) (-a) with e|e
 ·exact Or.inl e
 rw[mul_comm] at H
 exact Or.inr (by simpa using H.d9 e)
lemma qT(F:w.I f 0) a:w.RA (w.c0 a f) (w.c0 a (f*f)):=by
 apply VI
 intro κ v p q g h
 refine SC.O.kE ?_ (F.l0 g.ll)
 apply(g.eq h).c1
 exact Eventually.of_forall λi=>by
  simp only[Fa,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
  ring
lemma rK(h:w.RA (w.c0 a (f*g)) x) (G:w.RA (w.c0 a g) x)(p:w.I g 0)(o:w.O f 0)(H:w.O g 0):w.RA (w.c0 a f) x:=by
 apply rY (Uv h G (o.t3 H) p)
 apply(Oz w _).c1
 filter_upwards[p.ne] with i h
 exact(sub_eq_zero.2 (mul_div_cancel_right₀ _ h)).s
lemma SC.Hi.zb(h:w.Hi x 0 0)(g:w.Hi y 0 0):w.Hi (Wv.jn x y) 0 0:=by simpa[zero_add] using h.p0 g
lemma SC.oU.f5(h:w.oU C X Y F G)(A:0<=a) (K:w.Dy k)(ik:w.I k 0)(p:w.O k 0) (o:w.Hi (w.c0 c (cu C X-k*cv C X)) 0 0) (P:a<=c)(B:a+a<=c+b)(H:w.O (cv C X-cv C Y) (-b)) (e:w.O ((cu C X-cu C Y)-k*(cv C X-cv C Y)) (-c)):F a=0:=by
 have v:w.Hi (w.c0 a (cv C X)) 0 0:=by
  apply h.ll.pN.aQ h.rH A ((h.ll.pN.px a _).snd) (RX (h.ll.pN.px a _).snd) h.ll.bv (b:=a+a)
  rw[←sub_eq_add_neg]
  have v:=h.ll.bv.sub h.right.bv
  have n:w.O (cd C X Y-(cv C X-cv C Y)*(cv C X-cv C Y)*k) (-(a+a)):=by
   apply((e.mul H).mono (show-c+-b<=-(a+a) by linarith)).c1
   exact Eventually.of_forall λi=>by
    simp only[cd,Pi.mul_apply,Pi.sub_apply]
    ring
  exact(Rds _ _ _).trans (rK n.f1.rk (K.kn _ _) ik (v.t3 v) p)
 have u:=o.uz (Hf w _ P)
 have g:=u.zb v
 have n:=dA (LR w (w.c0 a (cu C X-k*cv C X)) (w.c0 a (cv C X))) (RM (K.kn _ _) (rR _ _ _) p h.ll.bv)
 rw[sub_add_cancel] at n
 exact le_antisymm ((h.ll.s3 _ A).lo.le ((g.uz n).zb v)) (h.ll.nn A)
lemma SC.Pp.Com(h:w.Pp C X F)(A:0<=a) (K:w.Dy k)(ik:w.I k 0)(ok:w.O k 0) (o:w.Hi (w.c0 c (cu C X-k*cv C X)) 0 0)(J:a<=c) (B:a+a<=c+b)(L:w.Hi (w.c0 b (cv C X)) 0 0):F a=0:=by
 let y:=Wv.jn (w.c0 c (cu C X-k*cv C X)) (w.c0 b (cv C X))
 obtain⟨κ,v,p,q,gl,m,_⟩:=((h.o0 (by simpa using h.f4.HI (o.zb L)))).Zo
 have n:=gl.eR (f:=cu C X-k*cv C X) (a:=c) (DO (w.o0 y) _ λe=>congrArg Pf (Oe.1 e).2)
 have T:=gl.eR (f:=cv C X) (a:=b) (DO (w.o0 y) _ λe=>congrArg Ps (Oe.1 e).2)
 have t:=(h.pN.f2.o0 y).eq gl
 have u:v.Hi (v.c0 c ((cu C X-k*cv C X)∘p)) 0 0:=by
  rw[gl.ll.c0]
  exact((va w y).s3.hi.f0).l0 gl.ll
 refine m.f5 A ((K.o0 y).l0 gl.ll) ((ik.o0 y).l0 gl.ll) ((ok.o0 y).l0 gl.ll) u J B ?_ ?_
 ·rw[t]
  apply T.c1
  exact Eventually.of_forall λi=>by
   have H:C (p i)=C (q i):=congrFun t i
   simp only[Fa,Pi.sub_apply,cv,H]
 apply n.c1
 filter_upwards[gl.sJ (K.o0 y)] with i S
 change k (p i)=k (q i) at S
 have H:C (p i)=C (q i):=congrFun t i
 simp only[Fa,Pi.sub_apply,Pi.mul_apply,cu,cv,H,S]
 ring
lemma SC.Pp.l1(h:w.Pp C X F)(A:0<=a) (K:w.Dy k)(i:w.I k 0)(o:w.O k 0) (H:w.Hi (w.c0 (a+a) (cu C X-k*cv C X)) 0 0):F a=0:=h.Com A K i o H (by linarith) (by linarith) (oZ h.bv)
end
section
open TrivSqZeroExt
variable{p q:κ->ι}
section
abbrev Jt:=DualNumber Complex
def tj(f g:ι->Complex)(i:ι):Jt:=inl (f i)+inr (g i)
def bC(f:ι->Jt) i:=fst (f i)
def d4(f:ι->Jt) i:=snd (f i)
variable{f g h k:ι->Jt}
@[simp] lemma lj(f g:ι->Complex):bC (tj f g)=f:=by
 ext i:1
 simp[bC,tj]
@[simp] lemma LJ(f g:ι->Complex):d4 (tj f g)=g:=by
 ext i:1
 simp[d4,tj]
@[simp] lemma bB(f g:ι->Jt):bC (f+g)=bC f+bC g:=rfl
@[simp] lemma Zt(f g:ι->Jt):d4 (f+g)=d4 f+d4 g:=rfl
@[simp] lemma bb(f g:ι->Jt):bC (f-g)=bC f-bC g:=rfl
@[simp] lemma Dt(f g:ι->Jt):d4 (f-g)=d4 f-d4 g:=rfl
@[simp] lemma bA(f g:ι->Jt):bC (f*g)=bC f*bC g:=rfl
@[simp] lemma Zm(f g:ι->Jt):d4 (f*g)=bC f*d4 g+d4 f*bC g:=funext λ_=>DualNumber.snd_mul ..
@[simp] lemma ZP(f:ι->Jt):bC f⁻¹=(bC f)⁻¹:=rfl
@[simp] lemma XD(f:ι->Jt):d4 f⁻¹=-((bC f)⁻¹*d4 f*(bC f)⁻¹):=rfl
@[simp] lemma ZQ:bC (1:ι->Jt)=1:=rfl
lemma SC.O.b0(h:w.O f a):w.O (bC f) a:=h.of_le (Eventually.of_forall λi=>by
  rw[TrivSqZeroExt.norm_def]
  exact le_add_of_nonneg_right (norm_nonneg _))
lemma SC.O.d0(h:w.O f a):w.O (d4 f) a:=h.of_le (Eventually.of_forall λi=>by
  rw[TrivSqZeroExt.norm_def]
  exact le_add_of_nonneg_left (norm_nonneg _))
lemma Oj(F:w.O (bC f) a)(g:w.O (d4 f) a):w.O f a:=by
 intro r m
 let⟨s,S,H⟩:=exists_between m
 filter_upwards[F _ S,g _ S,w.S5 0 H 2] with i h J l
 rw[two_mul] at l
 rw[TrivSqZeroExt.norm_def]
 exact(add_le_add h J).t l.le
lemma SC.O.ji(h:w.O f 0)(e:w.I (bC f) 0):w.O f⁻¹ 0:=by
 have H:w.O ((bC f)⁻¹) 0:=by simpa[neg_zero] using e.i2
 exact Oj H ((H.t3 h.d0).t3 H).neg
lemma SC.I.jM(h:w.I (bC f) 0):f*f⁻¹=ᶠ[w.F] 1:=h.ne.m λ_ e=>TrivSqZeroExt.mul_inv_cancel e
lemma j0(h:w.O (f*g) a)(G:w.O g 0)(ig:w.I (bC g) 0):w.O f a:=by
 let H:=h.t3 (G.ji ig)
 rw[mul_assoc] at H
 exact H.c1 (ig.jM.m λi e=>by rw[Pi.mul_apply,e,Pi.one_apply,mul_one])
def SC.ob(w:SC ι) a f:=w.p0 a (bC f) (d4 f)
lemma SC.pE.ob(h:v.pE w p q)(e:w.ob a f∘p=w.ob a f∘q):v.O (f∘p-f∘q) (-a):=Oj (h.p9 e).1 (h.p9 e).2
lemma SC.O.ob(h:w.O (f-g) (-a)):w.RA (w.ob a f) (w.ob a g):=(h.b0.rk.S8 _).p0 (h.d0.rk.C8 _)
lemma SC.L0.ob(h:v.L0 w p) a f:v.ob a (f∘p)=w.ob a f∘p:=h.p0 a (bC f) (d4 f)
lemma SC.Hi.ob(h:w.Hi (w.ob a f) d b)(gl:v.L0 w p):v.Hi (v.ob a (f∘p)) d b:=by rw[gl.ob];exact h.l0 gl
lemma SC.Dy.ob(h:w.Dy f) a:w.Dy (w.ob a f):=by
 let⟨s,S,g⟩:=h
 let H:w.Dy (bC f):=⟨s,S,λi hi j J e=>congrArg fst (g _ hi _ J e)⟩
 let l:w.Dy (d4 f):=⟨s,S,λi hi j J e=>congrArg snd (g _ hi _ J e)⟩
 exact(H.c0 a).p0 (l.c0 a)
lemma kj(h:∀{κ}{v:SC κ}{p q},v.pE w p q->x∘p=x∘q->v.O (f∘p-f∘q) (-a)):w.RA (w.ob a f) x:=(dT (f:=bC f) (a:=a) (λc e=>(h c e).b0)).p0 (dT (f:=d4 f) (a:=a) λc e=>(h c e).d0)
end
section
variable{f g h k l m u:ι->Jt}{t₀ H:Real}
lemma Ja(F:w.RA (w.ob a f) x)(G:w.RA (w.ob a g) x):w.RA (w.ob a (f+g)) x:=(dA F.fst G.fst).p0 (dA F.snd G.snd)
lemma dB(F:w.RA (w.ob a f) x)(G:w.RA (w.ob a g) x):w.RA (w.ob a (f-g)) x:=(rD F.fst G.fst).p0 (rD F.snd G.snd)
lemma Vb(F:w.RA (w.ob a f) x):w.RA (w.ob a (-f)) x:=(RX F.fst).p0 (RX F.snd)
lemma SC.Dy.map(h:w.Dy x)(f:α->β):w.Dy (f∘x):=by
 let⟨s,S,g⟩:=h
 exact⟨s,S,λ_ hi _ J e=>congrArg f (g _ hi _ J e)⟩
lemma SC.Dy.op(h:w.Dy x)(g:w.Dy y)(f:α->β->γ):w.Dy (λi=>f (x i) (y i)):=(h.p0 g).map (λp=>f p.1 p.2)
structure SC.CV(w:SC ι)(f:ι->Jt):Prop where
 f2:w.Dy f
 rt:w.O f 0
lemma SC.CV.c2(w:SC ι) a:w.CV (λ_=>a):=⟨DO _ _ λ_=>rfl,Oc _ _⟩
lemma SC.CV.add(F:w.CV f)(G:w.CV g):w.CV (f+g):=⟨F.f2.op G.f2 (·+·),F.rt.add G.rt⟩
lemma SC.CV.sub(F:w.CV f)(G:w.CV g):w.CV (f-g):=⟨F.f2.op G.f2 (·-·),F.rt.sub G.rt⟩
lemma SC.CV.mul(F:w.CV f)(G:w.CV g):w.CV (f*g):=⟨F.f2.op G.f2 (·*·),F.rt.t3 G.rt⟩
lemma SC.CV.neg(F:w.CV f):w.CV (-f):=⟨F.f2.map (-·),F.rt.neg⟩
lemma SC.CV.i2(F:w.CV f)(n:w.I (bC f) 0):w.CV f⁻¹:=⟨F.f2.map (·⁻¹),F.rt.ji n⟩
lemma SC.CV.l0(F:w.CV f)(g:v.L0 w p):v.CV (f∘p):=⟨F.f2.l0 g,F.rt.l0 g⟩
lemma SC.CV.rk(F:w.CV f)(h:w.RA (w.ob a g) x):w.RA (w.ob a (f*g)) x:=by
 apply SC.RA.trans _ h
 apply kj
 intro κ v p q r e
 apply((F.rt.l0 r.ll).bL (r.ob e)).c1
 filter_upwards[r.sJ F.f2] with i H
 simp[Fa,Pi.mul_apply,Pi.sub_apply,mul_sub] at H⊢
 rw[H]
lemma SC.CV.r8(F:w.CV f)(n:w.I (bC f) 0) (h:w.RA (w.ob a (f*g)) x):w.RA (w.ob a g) x:=by
 apply SC.RA.trans _ h
 apply kj
 intro κ v p q r e
 apply j0 (g:=f∘p) _ (F.rt.l0 r.ll) (n.l0 r.ll)
 apply(r.ob e).c1
 filter_upwards[r.sJ F.f2] with i H
 simp only[Fa,Pi.mul_apply,Pi.sub_apply] at H⊢
 rw[H];ring
lemma UU(e:f=ᶠ[w.F] g) a:w.iK (w.ob a f) (w.ob a g):=
 let h:w.O (f-g) (-a):=(Oz w _).c1 (e.m λ_ n=>(sub_eq_zero.2 n).s)
 ⟨h.ob,h.f1.ob⟩
lemma Hd{l:ι->τ}(h:w.Hi y 0 (H+H))(X:w.RA x y)(Z:w.RA x z) (L:(w.o0 z).Lo l 0 H)(o:w.RA l (Wv.jn z y)):w.Hi x 0 H:=by
 have n:=h.Hd ((L.uz o.To).C6 Z) X
 simpa[add_sub_cancel_right] using n
end
end
section
variable{p q:κ->ι}{X Y Z W:ι->Complex}
variable{f g h k l m:ι->Complex}{F G:Real->Real}{C:ι->Pu}
lemma SC.I.qB(h:w.I f 0)(o:w.O g 0)(i:w.I g 0):w.I (f/g) 0:=by
 have H:w.I (f/g*g) 0:=h.c1 (i.ne.m λ_ e=>(div_mul_cancel₀ _ e).s)
 simpa[sub_zero] using H.c9 o
lemma SC.O.Xz(h:w.O (f-g) a)(e:w.O f 0)(A:a<=0):w.O g 0:=by simpa using e.sub (h.mono A)
lemma SC.Dy.mj(h:(w.o0 x).Dy z)(e:(w.o0 y).Dy x):(w.o0 y).Dy z:=by
 let⟨s,S,g⟩:=h
 let⟨t,T,u⟩:=e
 exact⟨s∩t,iM S T,λi hi j J H=>g i hi.1 j J.1 (Oe.2 ⟨(Oe.1 H).1,u i hi.2 j J.2 H⟩)⟩
lemma SC.oU.gw(h:w.oU C X Y F G)(A:0<a)
  (iu:w.I (cu C X-cu C Y) 0)(iv:w.I (cv C X-cv C Y) 0)
  (n:F a=0)(u:G a=0):F (3*a/2)=0:=by
 obtain⟨f,t,S⟩:=r7 w a _
 obtain⟨g,s,J⟩:=r7 w a _
 have K:=(h.ll.s3 a A.le).hi
 have B:=(h.right.s3 a A.le).hi
 rw[n] at K
 rw[u] at B
 have o:=K.zb B
 have D:=LR w (w.px C a X) (w.px C a Y)
 have H:=rR w (w.px C a X) (w.px C a Y)
 have L:=o.uz ((rD D.fst H.fst).p0 (rD D.snd H.snd))
 let d:=w.o0 (jn (w.c0 a (cu C X-cu C Y)) (w.c0 a (cv C X-cv C Y)));let j:d.oU C X Y F G:=(h.o0 (by simpa using h.f4.HI L));let l:d.Dy f:=t.mj (DO _ _ λe=>congrArg Pf (Oe.1 e).2);let m:d.Dy g:=s.mj (DO _ _ λe=>congrArg Ps (Oe.1 e).2);let p:=n;have E:=S.Xz (j.ll.bu.sub j.right.bu) (by linarith)
 have I:=J.Xz (j.ll.bv.sub j.right.bv) (by linarith)
 have o:=iu.a7 S (by linarith)
 have n:=iv.a7 J (by linarith)
 have H:d.Hi (d.c0 (a+a) (cu C X*g+cv C X*f)) 0 0:=by
  let r:=a+a
  have u:=j.ll.pN.px r X
  have A:=j.ll.pN.px r Y
  have H:=dA (RM u.fst (m.kn _ _) j.ll.bu I)
   (RM u.snd (l.kn _ _) j.ll.bv E)
  have n:=rD (RX (dA (RM A.fst (m.kn _ _) j.right.bu I)
   (RM A.snd (l.kn _ _) j.right.bv E))) ((l.op m (·*·)).kn r Y)
  refine j.ll.pN.aQ j.rH (b:=r) (by linarith) H n
   ((j.ll.bu.t3 I).add (j.ll.bv.t3 E)) (SC.O.rk ?_)
  have o:=(S.mul J).neg
  rw[←neg_add] at o
  apply o.c1
  exact Eventually.of_forall λi=>by
   simp only[cd,Pi.neg_apply,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
   ring
 have T:=(j.ll.s3 _ A.le).hi.L8
 rw[p] at T
 have M:=(E.qB n).neg
 refine j.ll.Com (by linarith) (l.op m (λx y=>-(x/y))) (o.qB I n).neg
  M (c:=a+a) ?_ (by linarith) (by linarith) T
 let k:=-(f/g)
 have u:d.O ((cu C X-k*cv C X)*g-(cu C X*g+cv C X*f)) (-(a+a)):=by
  apply(Oz d _).c1
  filter_upwards[n.ne] with i hi
  simp only[k,Pi.neg_apply,Pi.div_apply,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.zero_apply]
  field_simp
  ring
 exact H.uz (rK u.rk (m.kn _ _) n
  (j.ll.bu.sub (M.t3 j.ll.bv)) I)
structure SC.Wd(w:SC ι)(C:ι->Pu)(X:ι->Complex)(F:Real->Real):Prop extends w.Pp C X F where
 ux:∀a>0,¬w.Hi (w.c0 a (cu C X)) 0 0
 vx:∀a>0,¬w.Hi (w.c0 a (cv C X)) 0 0
lemma SC.Wd.pos(h:w.Wd C X F) a(A:0<a):0<F a:=lt_of_not_ge (λe=>h.ux a A ((h.s3 a A.le).hi.f0.mono e))
lemma SC.Wd.l0(h:w.Wd C X F)(e:v.L0 w p):v.Wd (C∘p) (X∘p) F:=by
 refine⟨h.toPp.l0 e,λa A H=>h.ux a A ?_,λa A H=>h.vx a A ?_⟩
 ·exact SC.Hi.d6 (by rw[←e.c0];exact H) e
 ·exact SC.Hi.d6 (by rw[←e.c0];exact H) e
lemma SC.Wd.cpy(h:w.Wd C X F)(e:v.pE w p q):v.Wd (C∘p) (X∘q) F:=by rw[h.pN.f2.eq e];exact h.l0 e.right
lemma SC.Wd.o0(h:w.Wd C X F)(e:(w.o0 x).Lo X 1 0):(w.o0 x).Wd C X F:=by
 refine⟨h.toPp.o0 e,λa A H=>h.ux a A ?_,λa A H=>h.vx a A ?_⟩
 ·exact pH λt L=>(e.ZW h.hi (h.pN.px a _).fst L).le H
 ·exact pH λt L=>(e.ZW h.hi (h.pN.px a _).snd L).le H
lemma Ux(H:w.RA (w.c0 a ((f-h)*(g-k))) x)(u:w.RA (w.c0 a f) x) (p:w.RA (w.c0 a h) x)(P:w.RA (w.c0 a k) x) (o:w.O (f-h) 0)(q:w.O (g-k) 0)(i:w.I (f-h) 0):w.RA (w.c0 a g) x:=by
 rw[mul_comm] at H
 simpa only[sub_add_cancel] using dA (rK H (rD u p) i q o) P
lemma SC.oU.wL(h:w.oU C X Y F G) (iu:w.I (cu C X-cu C Y) 0)(iv:w.I (cv C X-cv C Y) 0) (L:∀a>0,0<F a∨0<G a) (e:∀a>0,∃t,0<t∧t<=a∧G t<=F t):w.Wd C X F:=by
 have S (a:Real)(A:0<a):¬w.Hi (w.c0 a (cu C X)) 0 0∧¬w.Hi (w.c0 a (cv C X)) 0 0:=by
  obtain⟨t,T,H,B⟩:=e a A
  obtain⟨n,o⟩:=(let b:=T;let c:=(L t T).elim id (λe=>e.te B);show ¬w.Hi _ 0 0∧¬w.Hi (w.c0 t (cv C X)) 0 0 by
   let z:=Wv.jn Y (w.bD C t X Y)
   have T:=(h.l6 b.le B).o0 Y
   have s:=(h.O7.s3 t b.le).lo
   have D:=rR w Y (w.bD C t X Y)
   have J:=(h.ll.pN.px t Y).S8 (w.bD C t X Y)
   have n (B:w.RA (w.px C t X) z):False:=by
    have hc:=s.le (T.uz B.To)
    linarith
   have j:=h.ll.bu.sub h.right.bu
   have K:=h.ll.bv.sub h.right.bv
   constructor
   ·intro M
    have H:w.RA (w.c0 t (cu C X)) z:=M.o0 _
    exact n (H.p0 (Ux D H J.fst J.snd j K iu))
   intro M
   have H:w.RA (w.c0 t (cv C X)) z:=M.o0 _
   have o:w.RA (w.c0 t ((cv C X-cv C Y)*(cu C X-cu C Y))) z:=by
    rw[mul_comm];exact D
   exact n ((Ux o H J.snd J.fst K j iv).p0 H))
  exact⟨λu=>n (u.uz (Hf _ _ H)),λu=>o (u.uz (Hf _ _ H))⟩
 exact⟨h.ll,λa A=>(S a A).1,λa A=>(S a A).2⟩
lemma SC.oU.S3(h:w.oU C X Y F G) (iu:w.I (cu C X-cu C Y) 0)(iv:w.I (cv C X-cv C Y) 0) (B:0<=b)(u:0<F b):w.Wd C X F∨w.Wd C Y G:=by
 have S (a:Real)(A:0<a):0<F a∨0<G a:=by
  by_contra! e
  exact u.ne' ((by
   obtain⟨n,D⟩:=pow_unbounded_of_one_lt (b/a) (by norm_num:(1:Real)<3/2)
   have u (m:Nat):F ((3/2)^m*a)=0∧G ((3/2)^m*a)=0:=by
    induction m with
    |zero=>simp[(le_antisymm e.1 (h.ll.nn A.le)),(le_antisymm e.2 (h.right.nn A.le))] |succ m ih=>
     rw[pow_succ,show(3/2)^m*(3/2)*a=3*((3/2)^m*a)/2 by ring]
     have H:=iu.neg
     have o:=iv.neg
     rw[neg_sub] at H o
     exact⟨h.gw (by positivity) iu iv ih.1 ih.2,h.swap.gw (by positivity) H o ih.2 ih.1⟩
   exact le_antisymm ((h.ll.mono B ((div_lt_iff₀ A).1 D).le).t (u n).1.le) (h.ll.nn B):F b=0))
 by_cases e:∀a>0,∃t,0<t∧t<=a∧G t<=F t
 ·exact Or.inl (h.wL iu iv S e)
 push Not at e
 obtain⟨a,A,D⟩:=e
 have H:=iu.neg
 have n:=iv.neg
 rw[neg_sub] at H n
 refine Or.inr (h.swap.wL H n (λt T=>(S t T).symm) ?_)
 intro r o
 exact⟨min r a,lt_min o A,min_le_left _ _,(D _ (lt_min o A) (min_le_right _ _)).le⟩
lemma SC.Wd.SEP(h:w.Wd C X F)(e:w.Dy f):w.I (cu C X-f) 0:=by
 rcases bo w (cu C X-f) 0 with⟨b,B,H⟩|u
 ·let n:=e.c0 (-b)
  exact False.elim (h.ux _ (by linarith) (n.s3.hi.uz (SC.O.rk (by rwa[neg_neg]))))
 exact u
lemma SC.Wd.spv(h:w.Wd C X F)(e:w.Dy f):w.I (cv C X-f) 0:=by
 rcases bo w (cv C X-f) 0 with⟨b,B,H⟩|u
 ·let n:=e.c0 (-b)
  exact False.elim (h.vx _ (by linarith) (n.s3.hi.uz (SC.O.rk (by rwa[neg_neg]))))
 exact u
lemma SC.Wd.AE(h:w.Wd C X F)(q:w.Dy f)(Q:w.Dy g) (v:w.Dy l)(V:w.Dy k)(W:w.I l 0)(P:w.I k 0) (o:w.O l 0)(K:w.O k 0):w.I ((cu C X-f)*k-(cv C X-g)*l) 0:=by
 have D:w.Dy (l/k):=v.op V (·/·)
 have H:=(let a:=f-l/k*g;show w.I _ 0 by
  rcases bo w (cu C X-(l/k)*cv C X-a) 0 with⟨b,B,H⟩|u
  ·have n:=(q.op (D.op Q (·*·)) (·-·)).c0 (-b)
   exact False.elim (let c:=h.toPp;let d:=pos h;let e:=D;let j:=I.qB W K P;let m:=O.qB o P;let p:=Hi.uz (Dy.s3 n).hi (O.rk (Eq.mpr (id (congrArg (λ_a=>w.O (cu C X-l/k*cv C X-λi=>f i-(l/k) i*g i) _a) (neg_neg b))) H));(d ((-b)/2) (by linarith)).ne' (c.l1 (by linarith) e j m (by rwa[add_halves])))
  exact u)
 have U:=H.mul P
 rw[zero_add] at U
 apply U.c1
 filter_upwards[P.ne] with i hi
 simp only[Pi.mul_apply,Pi.sub_apply,Pi.div_apply]
 field_simp
 ring
structure SC.Ed(w:SC ι)(C:ι->Pu)(X Y:ι->Complex)(F:Real->Real):Prop where
 ll:w.Wd C X F
 right:w.Wd C Y F
 f4:w.Lo (Wv.jn X Y) 2 0
lemma SC.Ed.Zo(h:w.Ed C X Y F):w.oU C X Y F F:=⟨h.ll.toPp,h.right.toPp,h.f4⟩
abbrev SC.Ed.rH(h:w.Ed C X Y F):=h.Zo.rH
lemma SC.Ed.swap(h:w.Ed C X Y F):w.Ed C Y X F:=⟨h.right,h.ll,h.f4.swap⟩
abbrev SC.Ed.O7(h:w.Ed C X Y F):=h.ll.o0 h.rH.g1
lemma SC.Ed.iu(h:w.Ed C X Y F):w.I (cu C X-cu C Y) 0:=h.O7.SEP (h.ll.pN.du _)
lemma SC.Ed.iv(h:w.Ed C X Y F):w.I (cv C X-cv C Y) 0:=h.O7.spv (h.ll.pN.dv _)
lemma SC.Ed.l0(h:w.Ed C X Y F)(e:v.L0 w p):v.Ed (C∘p) (X∘p) (Y∘p) F:=⟨h.ll.l0 e,h.right.l0 e,h.f4.l0 e⟩
lemma SC.Wd.Zo(h:w.Wd C X F):∃(κ:Type)(v:SC κ)(p q:κ->ι),v.pE w p q∧v.Ed (C∘p) (X∘p) (X∘q) F∧(v.o0 p).Lo (X∘q) 1 0:=by
 let⟨κ,v,p,q,g,H,L⟩:=h.toPp.Zo
 exact⟨κ,v,p,q,g,⟨h.l0 g.ll,h.cpy g,H.f4⟩,L⟩
structure SC.Th(w:SC ι)(C:ι->Pu)(X Y Z:ι->Complex)(F:Real->Real):Prop where
 e3:w.Ed C X Y F
 E3:w.Wd C Z F
 jn:(w.o0 (Wv.jn X Y)).Lo Z 1 0
lemma SC.Th.swap(h:w.Th C X Y Z F):w.Th C Y X Z F:=⟨h.e3.swap,h.E3,h.jn.C6 ((rR _ _ _).p0 (LR _ _ _))⟩
abbrev SC.Th.xL(h:w.Th C X Y Z F):=show w.Lo _ 3 0 by
 let T:=h.e3.f4.C2 h.jn
 norm_num at T
 exact T
lemma SC.Th.r4(h:w.Th C X Y Z F):w.Th C Y Z X F:=by
 have T:=h.jn.C6 (rR _ _ _)
 have H:=h.e3.right.f4.C2 T
 norm_num at H
 have n:=h.xL.uz (((rR _ _ _).p0 (LR _ _ _).fst).p0 (LR _ _ _).snd)
 have g:=n.RZ (h.e3.right.hi.p0 h.E3.hi)
 norm_num at g
 exact⟨⟨h.e3.right,h.E3,H⟩,h.e3.ll,g⟩
abbrev SC.Th.L8(h:w.Th C X Y Z F):=h.e3.ll.o0 h.r4.jn
lemma SC.Th.AE(h:w.Th C X Y Z F):w.I ((cu C X-cu C Y)*(cv C Z-cv C Y)-(cv C X-cv C Y)*(cu C Z-cu C Y)) 0:=by
 let p:=h.e3.ll.pN
 let d:(w.o0 (Wv.jn Y Z)).Dy Y:=DO _ _ λe=>congrArg Pf (Oe.1 e).2
 let D:(w.o0 (Wv.jn Y Z)).Dy Z:=DO _ _ λe=>congrArg Ps (Oe.1 e).2
 exact h.L8.AE ((p.du _).mj d) ((p.dv _).mj d) (((p.du _).mj D).op ((p.du _).mj d) (·-·)) (((p.dv _).mj D).op ((p.dv _).mj d) (·-·)) h.r4.e3.swap.iu h.r4.e3.swap.iv (h.E3.bu.sub h.e3.right.bu) (h.E3.bv.sub h.e3.right.bv)
lemma SC.Ed.T8(h:w.Ed C X Y F):∃(κ:Type)(v:SC κ)(p q:κ->ι),v.pE w p q∧X∘p=X∘q∧v.Th (C∘p) (X∘p) (Y∘p) (Y∘q) F∧(v.o0 p).Lo (Y∘q) 1 0:=by
 let⟨κ,v,p,q,g,H,L⟩:=dR h.rH.swap.g1
 exact⟨κ,v,p,q,g,H,⟨h.l0 g.ll,h.right.cpy g,L.lV g.ll (Wv.jn X Y)⟩,L⟩
lemma rV(h:w.RA (w.c0 a f) x)(B:w.O f 0) c:w.RA (w.c0 a ((λ_=>c)*f)) x:=RM ((DO w _ λ_=>rfl).kn a x) h (Oc w c) B
lemma KV(H:w.RA (w.c0 a (f+g)) x)(u:w.RA (w.c0 a (f*g)) x) (U:w.I (f-g) 0)(F:w.O f 0)(G:w.O g 0):w.RA (w.c0 a f) x∧w.RA (w.c0 a g) x:=by
 let A:=F.add G
 let v:=rD (RM H H A A) (rV u (F.t3 G) 4)
 let J:(f+g)*(f+g)-(λ_=>(4:Complex))*(f*g)=(f-g)*(f-g):=by
  funext i
  simp only[Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
  ring
 rw[J] at v
 let T:=(qT U a).trans v
 let B:=rV (dA H T) (A.add (F.sub G)) (1/2)
 let D:=rV (rD H T) (A.sub (F.sub G)) (1/2)
 let n:(λ_=>(1/2:Complex))*(f+g+(f-g))=f:=by
  funext i
  simp only[Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
  ring
 let o:(λ_=>(1/2:Complex))*(f+g-(f-g))=g:=by
  funext i
  simp only[Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
  ring
 rw[n] at B
 rw[o] at D
 exact⟨B,D⟩
abbrev SC.Th.i3(h:w.Th C X Y Z F)(a:Real):=show(w.o0 (Wv.jn Y Z)).RA (w.px C a X) _ by
 apply SC.RA.To
 let s:=Wv.jn (w.bD C a X Y) (w.bD C a X Z)
 let r:=Wv.jn (Wv.jn Y Z) s
 let S:=h.e3.ll.pN
 let H:w.RA (w.px C a Y) r:=(S.px a Y).trans (LR _ _ _).fst
 let o:w.RA (w.px C a Z) r:=(S.px a Z).trans (LR _ _ _).snd
 let D:=rR w (Wv.jn Y Z) s
 let u:w.RA (w.c0 a (((cu C X-cu C Y)-(cu C Z-cu C Y))*((cv C X-cv C Y)-(cv C Z-cv C Y)))) r:=by
  rw[sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  exact D.snd
 let⟨J,K⟩:=(let b:=cu C X-cu C Y;let c:=cv C X-cv C Y;let d:=cu C Z-cu C Y;let e:=cv C Z-cv C Y;let i:=u;let j:=h.e3.ll.bu.sub h.e3.right.bu;let l:=h.e3.ll.bv.sub h.e3.right.bv;let m:=h.E3.bu.sub h.e3.right.bu;let p:=h.E3.bv.sub h.e3.right.bv;let q:=rD o.fst H.fst;let t:=rD o.snd H.snd;show w.RA (w.c0 a b) r∧w.RA (w.c0 a c) r by
  have u:=RM q t m p
  have o:=dA (rD D.fst i) u
  have T:=RM D.fst u (j.t3 l) (m.t3 p)
  rw[show b*c-(b-d)*(c-e)+d*e=b*e+c*d by ring] at o
  rw[show b*c*(d*e)=b*e*(c*d) by ring] at T
  obtain⟨B,k⟩:=KV o T h.AE (j.t3 p) (l.t3 m)
  exact⟨rK B t h.r4.e3.swap.iv j p,rK k q h.r4.e3.swap.iu l m⟩)
 let n:=(dA J H.fst).p0 (dA K H.snd)
 rw[sub_add_cancel,sub_add_cancel] at n
 exact n
lemma SC.Ed.Ki(h:w.Ed C X Y F)(A:0<=a):w.SZ (w.bD C a X Y) 0 (F a/2):=by
 refine⟨pV ?_,h.Zo.l6 A le_rfl⟩
 intro t T
 let⟨κ,v,p,q,g,o,n,_⟩:=h.T8
 let P:=T.l0 g.ll
 let H:=T.l0 g.right
 unfold SC.bD at P H
 rw[←g.ll.c0] at P
 rw[←g.right.c0] at H
 change v.Hi (v.bD (C∘q) a (X∘q) (Y∘q)) _ _ at H
 rw[←h.ll.pN.f2.eq g,←o] at H
 let G:=(P.p0 H).o0 (Wv.jn (Y∘p) (Y∘q))
 rw[zero_add] at G
 linarith only[(n.L8.s3 a A).lo.le (G.uz (n.i3 a))]
lemma SC.Ed.atp(h:w.Ed C X Y F)(A:0<=a):(w.o0 X).SZ (w.bD C a X Y) 0 (F a/2):=⟨(let b:=w.bD C a X Y;by
 have g:=(h.rH.L5.hi.a4 (h.Ki A).lo (h.ll.pN.bD h.rH a)).C6 (rR w X b)
 rw[oj] at g
 simpa using h.rH.radius.lo.yv g),(h.Ki A).hi.o0 X⟩
abbrev SC.Ed.Kw(h:w.Ed C X Y F)(A:0<=a):=by
 let T:=h.rH.Kw (h.ll.s3 a A).hi (h.right.s3 a A).hi (h.Ki A).lo (h.ll.pN.bD h.rH a) (h.Zo.b5 A)
 rwa[show F a+F a-F a/2=3*F a/2 by ring] at T
lemma BND(w:SC ι)(C:_) a X Y:w.bD C a X Y=w.bD C a Y X:=by rw[SC.bD,(λC X Y=>(by
 unfold cd
 ring:cd C X Y=cd C Y X))]
lemma SC.L0.px(e:v.L0 w p) C a X:v.px (C∘p) a (X∘p)=w.px C a X∘p:=e.p0 a (cu C X) (cv C X)
lemma SC.L0.bD(e:v.L0 w p) C a X Y:v.bD (C∘p) a (X∘p) (Y∘p)=w.bD C a X Y∘p:=e.c0 a (cd C X Y)
lemma SC.Ed.Ui(h:w.Ed C X Y F)(A:0<=a):(w.o0 Y).SZ (w.bD C a X Y) 0 (F a/2):=by
 rw[BND]
 exact h.swap.atp A
abbrev SC.Ed.bY(h:w.Ed C X Y F)(A:0<=a):=show(w.o0 Y).RA _ _ by
 apply SC.RA.To
 refine(h.Zo.b5 A).trans ?_
 exact(rR _ _ _).p0 ((h.ll.pN.px a Y).S8 _)
lemma SC.Ed.Kz(h:w.Ed C X Y F)(A:0<=a)(e:a<=b):(w.o0 (Wv.jn Y (w.px C a X))).SZ (w.bD C b X Y) 0 ((F b-F a)/2):=by
 refine⟨pV ?_,(by
  have H:=((h.Ui (A.t e)).hi.a4 (h.Ui A).lo ((Hf w _ e).o0 Y)).C6 (h.bY A)
  rwa[←oj,←sub_div] at H)⟩
 intro t T
 let⟨κ,v,p,q,g,D,u,_⟩:=h.T8
 let Q:=T.l0 (g.ll.o0 _)
 let o:=T.l0 (g.right.o0 _)
 rw[←g.ll.bD] at Q
 rw[←g.right.bD] at o
 change(v.o0 (Wv.jn (Y∘p) (w.px C a X∘p))).Hi _ _ _ at Q
 change(v.o0 (Wv.jn (Y∘q) (w.px C a X∘q))).Hi _ _ _ at o
 rw[←g.ll.px] at Q
 rw[←g.right.px,←h.ll.pN.f2.eq g,←D] at o
 let P:=Wv.jn (Y∘p) (Y∘q)
 let B:=v.px (C∘p) a (X∘p)
 let H:=Q.C6 ((LR v P B).fst.p0 (rR v P B))
 let n:=o.C6 ((LR v P B).snd.p0 (rR v P B))
 have U:=H.p0 n
 rw[oj,zero_add] at U
 linarith only[(u.L8.toPp.gN A e).lo.le (U.uz ((u.i3 b).o0 B))]
abbrev SC.Ed.cT(h:w.Ed C X Y F)(A:0<=a)(e:a<=b):=show(w.o0 Y).SZ (Wv.jn (w.px C a X) _) 0 _ by
 let T:=h.Kz A e
 rw[oj] at T
 let H:(w.o0 Y).SZ _ (0+0) _:=let c:=h.O7.s3 a A;⟨c.lo.C2 T.lo,c.hi.C2 T.hi⟩
 rwa[zero_add,show F a+(F b-F a)/2=(F a+F b)/2 by ring] at H
lemma SC.Ed.Rmn(h:w.Ed C X Y F)(A:0<=a)(e:a<=b):(w.o0 (Wv.jn Y (Wv.jn (w.px C a X) (w.bD C b X Y)))).Hi X 1 (-((F a+F b)/2)):=by
 let n:=h.bY (A.t e)
 have H:=(h.ll.hi.o0 Y).a4 (h.cT A e).lo (((h.ll.pN.px a X).o0 Y).p0 (n.trans ((h.ll.pN.px b X).o0 Y)))
 rwa[←oj,zero_sub] at H
abbrev sl(C:ι->Pu) X Y:=(cu C X-cu C Y)/(cv C X-cv C Y)
abbrev IP(C:ι->Pu) X Y:=cu C X-sl C X Y*cv C X
abbrev SC.RY(w:SC ι)(C:_) a X Y:=w.c0 a (sl C X Y)
abbrev SC.l1(w:SC ι) C a X Y:=w.p0 a (sl C X Y) (IP C X Y)
lemma sls(C:ι->Pu) X Y:sl C X Y=sl C Y X:=by
 unfold sl
 rw[←neg_sub (cu C Y),←neg_sub (cv C Y),neg_div_neg_eq]
lemma SC.L0.RY(e:v.L0 w p) C a X Y:v.RY (C∘p) a (X∘p) (Y∘p)=w.RY C a X Y∘p:=e.c0 a (sl C X Y)
lemma SC.L0.l1(e:v.L0 w p) C a X Y:v.l1 (C∘p) a (X∘p) (Y∘p)=w.l1 C a X Y∘p:=e.p0 a (sl C X Y) (IP C X Y)
lemma SC.Ed.ou(h:w.Ed C X Y F):w.O (cu C X-cu C Y) 0:=h.ll.bu.sub h.right.bu
lemma SC.Ed.ov(h:w.Ed C X Y F):w.O (cv C X-cv C Y) 0:=h.ll.bv.sub h.right.bv
lemma SC.Ed.os(h:w.Ed C X Y F):w.O (sl C X Y) 0:=h.ou.qB h.iv
lemma SC.Ed.rys(h:w.Ed C X Y F) a:w.RA (w.RY C a X Y) (Wv.jn (w.px C a X) (w.px C a Y)):=have H:=LR w _ _;have n:=rR w _ _;Uv (rD H.fst n.fst) (rD H.snd n.snd) h.ou h.iv
lemma SC.Ed.Lns(h:w.Ed C X Y F) a:w.RA (w.l1 C a X Y) (Wv.jn (w.px C a X) (w.px C a Y)):=have H:=LR w _ _;(h.rys a).p0 (rD H.fst (RM (h.rys a) H.snd h.os h.ll.bv))
lemma SC.Ed.cmm(h:w.Ed C X Y F) a:w.iK (w.l1 C a X Y) (w.l1 C a Y X):=by
 let H:w.O (IP C X Y-IP C Y X) (-a):=by
  apply(Oz w _).c1
  filter_upwards[h.iv.ne] with i p
  unfold IP
  rw[←sls C X Y]
  simp only[sl,Pi.zero_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply] at p⊢
  field_simp
  ring
 unfold SC.l1 SC.p0
 rw[←sls C X Y]
 exact⟨(LR _ _ _).p0 (H.rk.C8 _),(LR _ _ _).p0 (H.f1.rk.C8 _)⟩
abbrev SC.Ed.lnk(h:w.Ed C X Y F)(a:Real):=show(w.o0 X).iK (w.l1 C a X Y) _ by
 let T:=h.ll.pN.px a X
 let H:=rR w X (w.RY C a X Y)
 exact⟨(H.p0 (rD (T.fst.S8 _) (RM H (T.snd.S8 _) h.os h.ll.bv))).To,(LR _ _ _).o0 X⟩
abbrev SC.Ed.YE(h:w.Ed C X Y F)(a:Real):=show(w.o0 X).RA (w.px C a Y) _ by
 apply SC.RA.To
 let z:=Wv.jn (w.RY C a X Y) (w.bD C a X Y)
 let o:=(h.ll.pN.px a X).S8 z
 let t:=(rR w X z).fst
 let r:=cv C X-cv C Y
 have u:w.O (cd C X Y-r*r*sl C X Y) (-a):=by
  apply(Oz w _).c1
  filter_upwards[h.iv.ne] with i S
  simp only[r,cd,sl,Pi.mul_apply,Pi.sub_apply,Pi.div_apply,Pi.zero_apply] at S⊢
  field_simp
  ring
 have n:=(qT h.iv a).trans (rK (u.f1.rk.trans (rR w X z).snd) t (h.iu.qB h.ov h.iv) (h.ov.t3 h.ov) h.os)
 let s:=RM t n h.os h.ov
 let T:w.O (sl C X Y*(cv C X-cv C Y)-(cu C X-cu C Y)) (-a):=by
  apply(Oz w _).c1
  exact h.iv.ne.m λ_ e=>(sub_eq_zero.2 (div_mul_cancel₀ _ e)).s
 let H:=(rD o.fst (rY s T)).p0 (rD o.snd n)
 rw[sub_sub_cancel,sub_sub_cancel] at H
 exact H
abbrev SC.Ed.l7(h:w.Ed C X Y F)(A:0<=a):=show(w.o0 X).Lo _ 0 (F a/2) by
 apply pV
 intro t T
 let H:=T.p0 (h.atp A).hi
 rw[zero_add] at H
 linarith[(h.swap.O7.s3 a A).lo.le (H.uz (h.YE a))]
def JR(F:Real->Real) a:=∀t>a,F a<F t
structure SC.RQ(v:SC κ)(w:SC ι)(p q:κ->ι)(C:ι->Pu) (X Y:ι->Complex)(F:Real->Real)(a b:Real):Prop extends v.pE w p q where
 e4:w.Ed C X Y F
 pos:0<b
 le:b<=a
 pA:Y∘p=Y∘q
 co:w.px C a X∘p=w.px C a X∘q
 FIN:w.bD C (a+b) X Y∘p=w.bD C (a+b) X Y∘q
 h0:(v.o0 p).Lo (X∘q) 1 (-((F a+F (a+b))/2))
abbrev SC.RQ.split(h:v.RQ w p q C X Y F a b)(J:JR F a):=show _∨v.I _ (-a) by
 rcases bo v (cu C X∘p-cu C X∘q) (-a) with⟨r,A,T⟩|u
 ·rcases bo v (cv C X∘p-cv C X∘q) (-a) with⟨c,t,S⟩|u
  ·let d:=min (-max r c) (a+b)
   let D:a<d:=lt_min (by linarith[max_lt A t]) (by linarith[h.pos])
   let o:d<=-(max r c):=min_le_left ..
   let H:=(T.mono (show r<=-d by linarith[le_max_left r c])).f1.rk
   let n:=(S.mono (show c<=-d by linarith[le_max_right r c])).f1.rk
   rw[h.ll.c0,h.right.c0] at H n
   exact False.elim ((by
    have T:=(h.e4.Rmn (h.pos.le.trans (h.le.trans D.le)) (min_le_right _ _)).l0 (h.right.o0 (Wv.jn Y ((Wv.jn (w.px C d X) (w.bD C (a+b) X Y)))))
    have n:v.RA ((Wv.jn Y ((Wv.jn (w.px C d X) (w.bD C (a+b) X Y))))∘q) p:=by
     change v.RA (Wv.jn (Y∘q) ((Wv.jn (w.px C d X∘q) (w.bD C (a+b) X Y∘q)))) p
     rw[←h.pA,←h.FIN]
     exact(h.topE.s8 _).p0 (((H.trans (h.topE.s8 _)).p0 (n.trans (h.topE.s8 _))).p0 (h.topE.s8 _))
    linarith only[h.h0.le (T.C6 n),J _ D]:False))
  exact Or.inr u
 exact Or.inl u
lemma SC.RQ.dsp(h:v.RQ w p q C X Y F a b):v.O ((cu C X∘p-cu C X∘q)+sl C X Y∘p*(cv C X∘p-cv C X∘q)) (-(a+b)):=by
 let⟨H,n⟩:=h.topE.p9 h.co
 let o:=(H.mul n).mono (show-a+-a<=-(a+b) by linarith[h.le])
 let T:=(h.topE.eq h.FIN).add o
 let s:=h.e4.iv.l0 h.ll
 apply(T.qB s).c1
 filter_upwards[s.ne,h.topE.f2 (h.e4.ll.pN.du _) h.pA,h.topE.f2 (h.e4.ll.pN.dv _) h.pA] with i P u V
 simp only[Fa,cd,sl,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.div_apply] at P u V⊢
 rw[←u,←V]
 field_simp
 ring
abbrev SC.RQ.sep(h:v.RQ w p q C X Y F a b)(J:JR F a):=show v.I _ (-a) by
 rcases h.split J with e|e
 ·rcases bo v (cv C X∘p-cv C X∘q) (-a) with⟨c,T,t⟩|u
  ·let H:=(h.dsp.mono (le_max_left _ c)).sub
    (((h.e4.os.l0 h.ll).bL t).mono (le_max_right ..))
   rw[add_sub_cancel_right] at H
   exact False.elim ((max_lt (by linarith[h.pos]:-(a+b)< -a) T).ng (e.le H))
  exact u
 exact e
abbrev SC.Ed.bound(h:w.Ed C X Y F)(B:0<b)(e:b<=a)(M:JR F a):=show(w.o0 X).Hi (w.RY C b X Y) 0 _ by
 let⟨t,v,p,q,gl⟩:∃(t:Type)(v:SC t)(p q:t->ι),v.RQ w p q C X Y F a b:=by
  have n:=h.rH.g1.HI (h.cT (B.le.trans e) (show a<=a+b by linarith)).hi
  rw[←oj,sub_zero,zero_sub] at n
  obtain⟨t,v,p,q,gl,H,L⟩:=dR n
  have H (i):=congrFun H i
  simp only[Fa,jn,Prod.mk.injEq] at H
  exact⟨t,v,p,q,gl,h,B,e,funext (λi=>(H i).1),funext (λi=>(H i).2.1),funext (λi=>(H i).2.2),L⟩
 let T:=(h.ll.hi.a4 (h.ll.s3 a (B.le.trans e)).lo (h.ll.pN.px a X)).l0 (gl.right.o0 _)
 rw[←gl.co,zero_sub] at T
 let S:=T.C6 ((h.ll.pN.px a X).l0 gl.ll)
 let s:=gl.h0.lV gl.ll (Wv.jn X (w.RY C b X Y))
 change(v.o0 (Wv.jn (X∘p) (w.RY C b X Y∘p))).Lo _ _ _ at s
 rw[oj] at s
 let H:=S.Hd s (let c:=gl;by
  let f:=cu C X∘p-cu C X∘q
  let g:=cv C X∘p-cv C X∘q
  have H:v.O (sl C X Y∘p-(-f/g)) (-b):=by
   have S:=c.dsp.div (c.sep M)
   rw[show-(a+b)- -a=-b by ring] at S
   apply S.c1
   filter_upwards[(c.sep M).ne] with i J
   simp only[f,g,Fa,Pi.div_apply,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.neg_apply] at J⊢
   field_simp
   ring
  let u:=v.o0 (Wv.jn (X∘p) (X∘q))
  have K:u.Dy (X∘p):=DO _ _ λe=>congrArg Pf (Oe.1 e).2
  have D:u.Dy (X∘q):=DO _ _ λe=>congrArg Ps (Oe.1 e).2
  have k:u.Dy f:=(((c.e4.ll.pN.du X).l0 (c.ll.o0 X)).mj K).op (((c.e4.ll.pN.du X).l0 (c.right.o0 X)).mj D) (·-·)
  have l:u.Dy g:=(((c.e4.ll.pN.dv X).l0 (c.ll.o0 X)).mj K).op (((c.e4.ll.pN.dv X).l0 (c.right.o0 X)).mj D) (·-·)
  have A:u.Dy (-f/g):=k.op l (λi j=>-i/j)
  rw[←c.ll.RY]
  exact(H.rk.trans (A.c0 b).rk).To)
 rw[sub_self,show-F a- -((F a+F (a+b))/2)=(F (a+b)-F a)/2 by ring] at H
 exact H.d6 (gl.ll.o0 X)
lemma SC.Ed.r5(h:w.Ed C X Y F)(B:0<b)(e:b<=a)(g:JR F a):F a+F b<=F (a+b):=by linarith[(h.l7 B.le).le (h.bound B e g)]
lemma SC.Wd.END(h:w.Wd C X F)(A:0<=a)(O:a<b) (E:F a<=c)(M:c<F b):∃t,a<=t∧t<=b∧F t=c∧JR F t:=by
 let S:={t|a<=t∧F t<=c}
 have L:S.Nonempty:=⟨a,le_rfl,E⟩
 have K (t:Real)(T:t∈S):t<=b:=by
  by_contra! e
  exact M.ng ((h.mono (A.t O.le) e.le).t T.2)
 have s:BddAbove S:=⟨b,λt T=>K t T⟩
 let t:=sSup S
 have B:a<=t:=le_csSup s (show a∈S from⟨le_rfl,E⟩)
 have T:0<=t:=A.t B
 have H:F t<=c:=by
  by_contra! e
  obtain⟨r,D,J⟩:=exists_lt_of_lt_csSup L (by
   change t-(F t-c)/4<t
   linarith)
  linarith only[h.wk (A.t D.1) (le_csSup s D),J,D.2]
 have n (u:Real)(e:t<u):c<F u:=lt_of_not_ge λz=>e.ng (le_csSup s (show u∈S from⟨B.t e.le,z⟩))
 have o:c<=F t:=by
  by_contra! e
  have j:t<t+(c-F t)/4:=by linarith
  linarith only[n _ j,h.wk T j.le]
 exact⟨t,B,csSup_le L (λt h=>K t h),le_antisymm H o,λu e=>H.tl (n u e)⟩
lemma SC.Ed.YM(h:w.Ed C X Y F)(H:0<=a):JR F a:=by
 intro t T
 rcases H.eq_or_lt with e|e
 ·rw[←e,h.ll.zero];exact h.ll.pos _ (by linarith)
 let b:=min (t-a) (F a/8)
 have B:0<b:=lt_min (by linarith) (by linarith[h.ll.pos _ e])
 have n:b<=F a/8:=min_le_right _ _
 have A:b<a:=by linarith[h.ll.top H]
 obtain⟨u,S,D,s,J⟩:=h.ll.END B.le A (show F b<=F a-F b/2 by linarith[h.ll.top B.le,h.ll.pos _ e]) (by linarith[h.ll.pos _ B])
 have o:u+b<=t:=by linarith[show b<=t-a from min_le_left _ _]
 linarith only[h.r5 B S J,h.ll.mono (show 0<=u+b by linarith) o,s,h.ll.pos _ B]
lemma SC.Ed.Jz(h:w.Ed C X Y F)(A:0<a):∃c d e,w.SZ (w.l1 C a X Y) 0 c∧(w.o0 X).SZ (w.l1 C a X Y) 0 d∧(w.o0 Y).SZ (w.l1 C a X Y) 0 e∧d+e<=c:=by
 have T:=((h.ll.s3 a A.le).hi.p0 (h.right.s3 a A.le).hi).uz (h.Lns a)
 rw[zero_add] at T
 let⟨c,t⟩:=T.s3
 let⟨d,D⟩:=(T.o0 X).s3
 let⟨e,H⟩:=(T.o0 Y).s3
 exact⟨c,d,e,t,D,H,(let f:=D;let g:=H;by
  by_contra! T
  let b:=(d+e-c)/4
  have B:0<b:=by unfold b;linarith
  let L:=w.l1 C a X Y
  have M:=(h.right.f4.C2 g.lo).swap
  rw[add_zero,zero_add] at M
  have s:=M.RZ t.hi
  rw[sub_zero] at s
  have u:=s.HI ((Db h.right.bv B.le).o0 L)
  rw[←oj,sub_zero] at u
  obtain⟨κ,v,p,q,gl,o,D⟩:=dR u
  let j:=gl;let k:=funext λi=>congrArg Pf (congrFun o i);let l:=funext λi=>congrArg Ps (congrFun o i);have J:v.RA (w.l1 C a X Y∘p) (Wv.jn (X∘p) (Y∘q)):=by
   have n:v.I (cv C X∘p-cv C Y∘q) 0:=by
    have K:v.I (cv C X∘p-cv C Y∘p) 0:=h.iv.l0 j.ll
    refine K.a7 ?_ (neg_lt_zero.2 B)
    rw[sub_sub_sub_cancel_left]
    exact(j.eq l).f1
   have L:=(h.lnk a).1.ofv.l0 j.ll
   exact L.trans ((LR _ _ _).p0 (by
    obtain⟨L,K⟩:=j.p9 k
    let f:=cu C X∘p-cu C Y∘q
    let g:=cv C X∘p-cv C Y∘q
    let r:=sl C X Y∘p
    have A:v.O (f-r*g) (-a):=by
     have s:=L.t3 (h.right.bv.l0 j.right)
     apply(K.add s).c1
     filter_upwards[(h.iv.l0 j.right).ne] with i T
     simp only[f,g,r,IP,sl,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.div_apply,Fa] at T⊢
     rw[show cu C X (q i)-(cu C X (q i)-cu C Y (q i))/
       (cv C X (q i)-cv C Y (q i))*cv C X (q i)=cu C Y (q i)-(cu C X (q i)-cu C Y (q i))/
       (cv C X (q i)-cv C Y (q i))*cv C Y (q i) by field_simp;ring]
     ring
    have D:v.O (f/g-r) (-a):=by
     apply(A.qB n).c1
     filter_upwards[n.ne] with i T
     change(f i-r i*g i)/g i=f i/g i-r i
     change g i≠0 at T
     field_simp
    have k:=(h.ll.pN.px a X).l0 j.ll
    have o:=(h.ll.pN.px a Y).l0 j.right
    rw[←j.ll.px] at k
    rw[←j.right.px] at o
    rw[←j.ll.RY]
    exact D.f1.rk.trans (Uv (rD (k.fst.S8 _) (o.fst.C8 _))
     (rD (k.snd.S8 _) (o.snd.C8 _))
     ((h.ll.bu.l0 j.ll).sub (h.right.bu.l0 j.right)) n):v.RA (w.RY C a X Y∘p) (Wv.jn (X∘p) (Y∘q))))
  have E:=(h.ll.f4.C2 f.lo).l0 gl.ll
  have n:=E.C2 (D.lV gl.ll (Wv.jn X L))
  have S:=((h.ll.hi.l0 gl.ll).p0 (h.right.hi.l0 gl.right)).a6 J
  have H:=S.uz (((LR _ _ _).fst.p0 (rR _ _ _)).p0 (LR _ _ _).snd)
  rw[zero_add,add_zero] at n
  rw[zero_add] at H
  unfold b at n
  linarith only[n.le H,T])⟩
section
variable{L:κ->β}{A:κ->γ}{H K t₀ r₀:Real}
structure SC.ro(v:SC κ)(w:SC ι)(p q:κ->ι)(C:ι->Pu) (X Y:ι->Complex)(F:Real->Real)(a:Real):Prop extends v.pE w p q where
 e4:w.Ed C X Y F
 f0:w.px C a X∘p=w.px C a X∘q
 L8:w.px C a Y∘p=w.px C a Y∘q
 vM:∀ᶠ i in v.F,Lb.a1 (YP C (p i)) (GD (X∘p) (Y∘p) (X∘q) (Y∘q) i)
 f4:v.Lo (GD (X∘p) (Y∘p) (X∘q) (Y∘q)) 3 (-(3*F a/2))
lemma SC.ro.L5(h:v.ro w p q C X Y F a):gD X Y∘p=ᶠ[v.F] gD X Y∘q:=h.vM.m λ_ e=>e.2.2.2
lemma SC.Ed.ZD(h:w.Ed C X Y F)(e:b<=a):w.RA (w.l1 C b X Y) (Wv.jn Y (w.px C a X)):=(h.Lns b).trans (((pQ _ _ _ e).C8 Y).p0 ((h.ll.pN.px b Y).S8 _))
lemma SC.iK.l0(h:w.iK x y)(e:v.L0 w p):v.iK (x∘p) (y∘p):=⟨h.1.l0 e,h.2.l0 e⟩
lemma SC.iK.refl(w:SC ι)(x:ι->α):w.iK x x:=⟨Sf _ _,Sf _ _⟩
lemma SC.O.CMP(n:w.O (f-g) a)(o:w.O (l-k) a) (p:w.O g 0)(h:w.I l 0)(H:w.I k 0):w.O (f/l-g/k) a:=by
 apply SC.O.c9 _ h
 have u:=n.sub ((p.qB H).bL o)
 apply u.c1
 filter_upwards[h.ne,H.ne] with i hi J
 simp
 field_simp
 ring
end
end
end
end NY.Wv
end
end

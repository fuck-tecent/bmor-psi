import Mathlib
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

namespace Set

variable {α : Type*} {r : α → α → α → Prop} {s t : Set α} {x : α}

/-- The ternary relation `r` holds for all distinct `x y z ∈ s`. -/
protected def Triplewise (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

theorem Triplewise.mono (h : t ⊆ s) (hs : s.Triplewise r) :
    t.Triplewise r :=
  fun _ hx _ hy _ hz hxy hyz hxz ↦ hs (h hx) (h hy) (h hz) hxy hyz hxz

theorem triplewise_insert :
    (insert x s).Triplewise r ↔ s.Triplewise r ∧
    ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → r x y z ∧ r y x z ∧ r y z x := by
  refine ⟨fun hxs ↦ ?_, fun ⟨hs, hxs⟩ ↦ ?_⟩
  · refine ⟨hxs.mono (subset_insert x s), fun y hy z hz hxy hxz hyz ↦ ⟨?_, ?_, ?_⟩⟩
    · exact hxs (mem_insert x s) (mem_insert_of_mem x hy) (mem_insert_of_mem x hz) hxy hyz hxz
    · exact hxs (mem_insert_of_mem x hy) (mem_insert x s) (mem_insert_of_mem x hz) hxy.symm hxz hyz
    · exact hxs (mem_insert_of_mem x hy) (mem_insert_of_mem x hz)
        (mem_insert x s) hyz hxz.symm hxy.symm
  · intro w hw y hy z hz hwy hyz hwz
    rw [mem_insert_iff] at hw hy hz
    obtain rfl | hw := hw
    · refine (hxs y ?_ z ?_ hwy hwz hyz).1
      · simpa [hwy.symm] using hy
      · simpa [hwz.symm] using hz
    obtain rfl | hy := hy
    · exact (hxs w hw z (by simpa [hyz.symm] using hz) hwy.symm hyz hwz).2.1
    obtain rfl | hz := hz
    · exact (hxs w hw y hy hwz.symm hyz.symm hwy).2.2
    exact hs hw hy hz hwy hyz hwz

protected theorem Triplewise.insert (hs : s.Triplewise r)
    (h : ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → r x y z ∧ r y x z ∧ r y z x) :
    (insert x s).Triplewise r :=
  Set.triplewise_insert.mpr ⟨hs, h⟩

end Set

namespace EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- No three points of `A` lie on a common line. -/
def NonTrilinear (A : Set P) : Prop :=
  A.Triplewise (fun x y z ↦ ¬ Collinear ℝ {x, y, z})

/-- No four points of `X` lie on a common circle. -/
def NoFourConcyclic (X : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬Cospherical T

/-- No three points collinear and no four concyclic. -/
def InGeneralPosition (X : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  NonTrilinear X ∧ NoFourConcyclic X

end EuclideanGeometry

open scoped Classical in
/-- The set of distances determined by a finite set of points. -/
noncomputable def distanceSet {X : Type*} [MetricSpace X] (points : Finset X) : Finset ℝ :=
  points.offDiag.image fun (pair : X × X) => dist pair.1 pair.2

/-- The number of distinct distances determined by a finite set of points. -/
noncomputable def distinctDistances {X : Type*} [MetricSpace X] (points : Finset X) : ℕ :=
  (distanceSet points).card

namespace Erdos98

open EuclideanGeometry in
/-- The least number of distinct distances among `n` points in general position. -/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ points : Finset (EuclideanSpace ℝ (Fin 2)), points.card = n ∧
    InGeneralPosition (points : Set (EuclideanSpace ℝ (Fin 2))) ∧ k = distinctDistances points}

end Erdos98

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
alias LE.le.t:=LE.le.trans
alias Eq.s:=Eq.symm
alias Eq.t:=Eq.trans
alias Filter.Eventually.m:=Filter.Eventually.mono
alias Filter.Tendsto.e:=Filter.Tendsto.eventually
alias LT.lt.te:=LT.lt.trans_le
alias LT.lt.ng:=LT.lt.not_ge
alias LE.le.tl:=LE.le.trans_lt
alias Finset.eN:=Finset.eq_empty_or_nonempty
alias Or.rl:=Or.resolve_left
alias LT.lt.t:=LT.lt.trans
alias Filter.Tendsto.cp:=Filter.Tendsto.comp
alias Ne.s:=Ne.symm
alias Or.rr:=Or.resolve_right
alias RingEquiv.j:=RingEquiv.injective
alias Iff.t:=Iff.trans
alias Finset.mi:=Finset.exists_max_image
section
open EuclideanGeometry Filter Finset
open scoped Classical Topology
namespace NY.Lnd
section
def XO(T:Finset (EuclideanSpace ℝ (Fin 2)))(s:Sphere (EuclideanSpace ℝ (Fin 2))):=∀p∈T,dist p s.center=s.radius
def cs T:=if h:∃s,XO T s then h.choose else⟨0,0⟩
variable{P T U:Finset (EuclideanSpace ℝ (Fin 2))}
lemma uq(gp:EG (P:Set (EuclideanSpace ℝ (Fin 2))))(h:T∈P.powersetCard 3):∃! s,XO T s:=by
 let⟨B,d⟩:=Fw.1 h
 obtain⟨a,b,c,H,e,f,rfl⟩:=card_eq_three.1 d
 let t:Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)):=⟨![a,b,c],affineIndependent_iff_not_collinear_set.2 (gp.1 (B (by simp:a∈({a,b,c}:Finset (EuclideanSpace ℝ (Fin 2))))) (B (by simp:b∈({a,b,c}:Finset (EuclideanSpace ℝ (Fin 2))))) (B (by simp:c∈({a,b,c}:Finset (EuclideanSpace ℝ (Fin 2))))) H f e)⟩
 let g:affineSpan ℝ _=⊤:=by
  rw[t.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one]
  simp
 refine⟨t.circumsphere,?_,?_⟩
 ·intro p S
  simp at S
  rcases S with rfl|rfl|rfl
  ·exact t.mem_circumsphere 0
  ·exact t.mem_circumsphere 1
  ·exact t.mem_circumsphere 2
 ·intro s J
  refine t.circumsphere_unique_dist_eq.2 s ⟨by rw[g];trivial,?_⟩
  rintro _ ⟨i,rfl⟩
  exact J _ (by fin_cases i<;>simp[t])
lemma Wm(a b:(EuclideanSpace ℝ (Fin 2))):Dense ((line[ℝ,a,b]:Set (EuclideanSpace ℝ (Fin 2)))ᶜ):=by
 apply interior_eq_empty_iff_dense_compl.1
 rw[←Set.not_nonempty_iff_eq_empty,(line[ℝ,a,b]).convex.interior_nonempty_iff_affineSpan_eq_top,AffineSubspace.affineSpan_coe]
 intro h
 let H:=(collinear_pair ℝ a b).finrank_le_one
 rw[AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) h] at H
 simp at H
lemma EXT{P:Finset (EuclideanSpace ℝ (Fin 2))}(gp:EG (P:Set (EuclideanSpace ℝ (Fin 2)))):∃x∉P,EG (insert x (P:Set (EuclideanSpace ℝ (Fin 2)))):=by
 let L:(↥P×↥P)->Set (EuclideanSpace ℝ (Fin 2)):=λt=>(line[ℝ,(t.1:(EuclideanSpace ℝ (Fin 2))),(t.2:(EuclideanSpace ℝ (Fin 2)))]:Set (EuclideanSpace ℝ (Fin 2)))ᶜ
 let C:↥(P.powersetCard 3)->Set (EuclideanSpace ℝ (Fin 2)):=λt=>(Mh (cs t).center (cs t).radius)ᶜ
 have l:∀i,IsOpen (L i):=λ_=>AffineSubspace.closed_of_finiteDimensional _|>.isOpen_compl
 have J:∀i,IsOpen (C i):=λ_=>Metric.isClosed_sphere.isOpen_compl
 have D:Dense (⋂i,L i):=dense_iInter_of_isOpen l (λ_=>Wm _ _)
 have K:Dense (⋂i,C i):=dense_iInter_of_isOpen J (λ_=>interior_eq_empty_iff_dense_compl.1 (interior_sphere' _ _))
 obtain⟨x,m,k⟩:=(D.inter_of_isOpen_left K (isOpen_iInter_of_finite l)).nonempty
 have X:=λa A b c=>SN.1 m (⟨a,A⟩,⟨b,c⟩)
 refine⟨x,λh=>X x h x h (left_mem_affineSpan_pair _ _ _),?_,?_⟩
 ·apply Set.Triplewise.insert gp.1
  intro a A b c _ _ B
  refine⟨?_,?_,?_⟩<;>intro H<;>
   exact X a A b c (H.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) B)
 ·intro S s d E
  rcases Set.subset_insert_iff.1 s with h| ⟨h,e⟩
  ·exact gp.2 S h d E
  have F:=P.finite_toSet.subset e
  let T:=F.toFinset
  have g:T∈P.powersetCard 3:=by
   refine Fw.2 ⟨λ_ u=>e (F.mem_toFinset.1 u),?_⟩
   change F.toFinset.card=3
   rw[←Set.ncard_eq_toFinset_card _ F,Set.ncard_sdiff_singleton_of_mem h,d]
  obtain⟨a,r,f⟩:=E
  have j:cs T=⟨a,r⟩:=((uq gp g).unique (show XO T (cs T) by
    let e:=(uq gp g).exists
    rw[cs,dif_pos e]
    exact e.choose_spec) (λp u=>f p (F.mem_toFinset.1 u).1))
  have H:x∉Mh (cs T).center (cs T).radius:=SN.1 k ⟨T,g⟩
  rw[j] at H
  exact H (f x h)
lemma G6 n:∃P:Finset (EuclideanSpace ℝ (Fin 2)),#P=n∧EG (P:Set (EuclideanSpace ℝ (Fin 2))):=by induction n with
 |zero=>
  refine⟨∅,rfl,?_,?_⟩
  ·intro a A
   simp at A
  ·intro S h H
   simp at h
   simp[h] at H
 |succ n ih=>
  let⟨P,b,p⟩:=ih
  let⟨x,X,hg⟩:=EXT p
  exact⟨insert x P,by rw[fo X,b],by rwa[coe_insert]⟩
end
end NY.Lnd
end
section
open Finset Filter Real
open scoped Classical ComplexConjugate
namespace NY.Wv
variable{ι W α β γ τ:Type}
section
structure SC(ι:Type) where
 U:Ultrafilter ι
 b4:ι->Finset ι
 M1:∀i j,j∈b4 i↔b4 i=b4 j
 n:ι->Nat
 L:ι->Real
 cn:∀{i j},b4 i=b4 j->n i=n j
 cl:∀{i j},b4 i=b4 j->L i=L j
 np:∀ᶠ i in (U:Filter ι),0<n i
 lp:fL L (U:Filter ι) FT
abbrev SC.F(w:SC ι):=(w.U:Filter ι)
abbrev jn(x:ι->α)(y:ι->β) i:=(x i,y i)
variable{w:SC ι}{x:ι->α}{y:ι->β}{z:ι->γ} {i j k:ι}{s t:Set ι}{d a e b r c:Real}
lemma a9{p:ι->Prop}(P:¬∀ᶠ i in w.F,p i):∀ᶠ i in w.F,¬p i:=(Ultrafilter.eventually_or.1 (Eventually.of_forall (λi=>em (p i)):∀ᶠ i in w.F,p i∨¬p i)).rl P
def SC.o0(w:SC ι)(x:ι->α):SC ι where
 U:=w.U
 b4 i:=(w.b4 i).filter λj=>x i=x j
 M1 i j:=by
  constructor
  ·simp[Fm,w.M1]
   intro h e
   rw[h,e]
  ·intro h
   rw[h,Fm,w.M1]
   exact⟨rfl,rfl⟩
 n:=w.n
 L:=w.L
 cn:=by
  intro i j h
  apply w.cn
  rw[←w.M1]
  apply fZ (p:=λk=>x i=x k)
  rw[h,Fm,w.M1]
  exact⟨rfl,rfl⟩
 cl:=by
  intro i j h
  apply w.cl
  rw[←w.M1]
  apply fZ (p:=λk=>x i=x k)
  rw[h,Fm,w.M1]
  exact⟨rfl,rfl⟩
 np:=w.np
 lp:=w.lp
@[simp] lemma Oe:(w.o0 x).b4 i=(w.o0 x).b4 j↔w.b4 i=w.b4 j∧x i=x j:=by
 rw[←(w.o0 x).M1]
 exact(Fm.t (and_congr (w.M1 ..) Iff.rfl))
lemma oj:w.o0 (Wv.jn x y)=(w.o0 x).o0 y:=by
 have h:(w.o0 (Wv.jn x y)).b4=((w.o0 x).o0 y).b4:=by
  ext i j
  simp[SC.o0,Fm,jn,and_assoc]
 simp[SC.o0] at h⊢
 congr
def SC.ABx(w:SC ι)(p:ι->ι->Prop):Prop:=∃s∈w.F,∀i∈s,∀j∈s,w.b4 i=w.b4 j->p i j
def SC.Dy(w:SC ι)(x:ι->α):=w.ABx (λi j=>x i=x j)
lemma abx(w:SC ι) p (h:∀i j,w.b4 i=w.b4 j->p i j):w.ABx p:=⟨Su,um,λi _ j _=>h i j⟩
lemma va(w:SC ι)(x:ι->α):(w.o0 x).Dy x:=abx _ _ λ_ _ h=>(Oe.1 h).2
lemma DO(w:SC ι)(x:ι->α) (h:∀{i j},w.b4 i=w.b4 j->x i=x j):w.Dy x:=abx _ _ λ_ _ e=>h e
lemma SC.Dy.o0(h:w.Dy x)(y:ι->β):(w.o0 y).Dy x:=by
 let⟨s,S,h⟩:=h
 exact⟨s,S,λi a j b e=>h i a j b (Oe.1 e).1⟩
lemma SC.Dy.p0(h:w.Dy x)(g:w.Dy y):w.Dy (Wv.jn x y):=by
 let⟨s,S,h⟩:=h
 let⟨t,T,g⟩:=g
 exact⟨s∩t,iM S T,λi a j b e=>Pe (h i a.1 j b.1 e) (g i a.2 j b.2 e)⟩
def SC.Pck(w:SC ι)(s:Set ι) i:=(w.b4 i).filter (·∈s)
def SC.b6(w:SC ι)(s:_)(x:ι->α) i:=(w.Pck s i).image x
@[simp] lemma Bk:j∈w.Pck s i↔w.b4 i=w.b4 j∧j∈s:=by simp[SC.Pck,w.M1]
lemma MB{u}:u∈w.b6 s x i↔∃j,(w.b4 i=w.b4 j∧j∈s)∧x j=u:=Fi.t (exists_congr λ_j=>and_congr Bk Iff.rfl)
lemma bV(e:t⊆s)(x:ι->α) i:w.b6 t x i⊆w.b6 s x i:=iI λ_ h=>Bk.2 ⟨(Bk.1 h).1,e (Bk.1 h).2⟩
def SC.aJ(w:SC ι) d a i:=exp (d*log (w.n i)+a*w.L i)
lemma ay(w:SC ι) d a i:0<w.aJ d a i:=RP _
lemma bx(h:w.b4 i=w.b4 j):w.aJ d a i=w.aJ d a j:=by rw[SC.aJ,SC.aJ,w.cn h,w.cl h]
lemma Ym:w.aJ (d+e) (a+b) i=w.aJ d a i*w.aJ e b i:=by
 simp only[SC.aJ,←Ra]
 ring_nf
abbrev Vy:=show _=w.aJ (d+e) (a+b) i from Ym.s
@[simp] lemma ze(w:SC ι) i:w.aJ 0 0 i=1:=by simp[SC.aJ]
lemma SC.pos(w:SC ι):∀ᶠ i in w.F,0<w.L i:=w.lp.e (FE 0)
lemma SC.lt(w:SC ι){a b:Real}(h:a<b)(d:Real):∀ᶠ i in w.F,w.aJ d a i<w.aJ d b i:=by
 filter_upwards[w.pos] with i H
 exact exp_lt_exp.2 (add_lt_add_right (mul_lt_mul_of_pos_right h H) _)
lemma SC.S5(w:SC ι)(d:Real)(h:a<b)(c:Real):∀ᶠ i in w.F,c*w.aJ d a i<w.aJ d b i:=by
 let⟨k,K⟩:∃k:Real,c<exp k:=⟨log (|c|+1),by rw[Rp (by grind)];linarith[le_abs_self c]⟩
 filter_upwards[w.lp.e (FE (k/(b-a)))] with i H
 apply(mul_lt_mul_of_pos_right K (ay ..)).t
 unfold SC.aJ
 rw[←Ra,exp_lt_exp]
 linarith[(div_lt_iff₀ (by linarith:0<b-a)).1 H]
end
section
variable{w:SC ι}{v:SC W}{x:ι->α}{y:ι->β}{z:ι->γ} {i j k:ι}{s t:Set ι}{d a e b r c:Real}
def SC.Lo(w:SC ι)(x:ι->α)(d a:Real):=∀r<a,∀s∈w.F,∀ᶠ i in w.F,w.aJ d r i<=#(w.b6 s x i)
def SC.Hi(w:SC ι)(x:ι->α)(d a:Real):=∀r>a,∃s∈w.F,∀ᶠ i in w.F,(#(w.b6 s x i):Real)<=w.aJ d r i
structure SC.SZ(w:SC ι)(x:ι->α)(d a:Real):Prop where
 lo:w.Lo x d a
 hi:w.Hi x d a
lemma SC.Lo.le(h:w.Lo x d a)(g:w.Hi x d b):a<=b:=by
 by_contra! e
 let⟨p,P,H⟩:=exists_between e
 let⟨q,m,f⟩:=exists_between H
 let⟨s,S,l⟩:=g p P
 let⟨i,Q,u,L⟩:=((w.lt m d).and (l.and (h q f s S))).exists
 exact Q.ng (L.t u)
lemma SC.Hi.mono(h:w.Hi x d a)(e:a<=b):w.Hi x d b:=λ_ H=>h _ (e.tl H)
lemma yh(w:SC ι)(x:ι->α) d a:w.Lo x d a∨w.Hi x d a:=by
 apply or_iff_not_imp_left.2
 unfold SC.Lo
 intro H b B
 let⟨r,f⟩:=not_forall.1 H
 let⟨f,H⟩:=CI.1 f
 let⟨s,H⟩:=not_forall.1 H
 let⟨S,h⟩:=CI.1 H
 refine⟨s,S,?_⟩
 filter_upwards[a9 h,w.lt (f.t B) d] with i p u
 exact(not_le.1 p).le.trans u.le
lemma zW(h:w.Lo x d a)(g:w.Hi x d b):∃t,w.SZ x d t:=by
 let S:={t|w.Lo x d t}
 have B:BddAbove S:=⟨b,λ_ e=>SC.Lo.le e g⟩
 refine⟨sSup S,?_,?_⟩
 ·intro r f
  obtain⟨u,T,H⟩:=exists_lt_of_lt_csSup ⟨a,h⟩ f
  exact(T) r H
 ·intro r f
  let⟨u,T,H⟩:=exists_between f
  exact(yh w x d u).rl (λh=>T.ng (le_csSup B h)) r H
lemma zO(w:SC ι)(x:ι->α):w.Lo x 0 0:=by
 intro r h s S
 filter_upwards[w.lt h 0,S] with i H u
 rw[ze] at H
 exact H.le.trans (by exact_mod_cast fC.2 (show(w.b6 s x i).Nonempty from ⟨_,MB.2 ⟨i,⟨rfl,u⟩,rfl⟩⟩):(1:Real)<=(w.b6 s x i).card)
abbrev SC.Hi.s3(h:w.Hi x 0 b):=zW (zO w x) h
lemma SC.Hi.nn(h:w.Hi x 0 b):0<=b:=(zO w x).le h
lemma SC.Dy.s3(h:w.Dy x):w.SZ x 0 0:=by
 let⟨s,t,h⟩:=h
 refine⟨zO _ _,?_⟩
 intro r f
 refine⟨s,t,?_⟩
 filter_upwards[t,w.lt f 0] with i S H
 rw[ze] at H
 refine le_trans ?_ H.le
 let T:w.b6 s x i⊆{x i}:=by
  intro a A
  obtain⟨j,⟨H,J⟩,rfl⟩:=MB.1 A
  exact fG.2 (h i S j J H).s
 exact_mod_cast(Fc T).t (iR _).le
lemma SC.Lo.F5(h:(w.o0 y).Lo x d a):w.Lo x d a:=by
 intro r f s T
 filter_upwards[h r f s T] with i t
 apply t.t
 norm_cast
 apply Fc
 intro u S
 obtain⟨j,⟨H,J⟩,rfl⟩:=MB.1 S
 exact MB.2 ⟨j,⟨(Oe.1 H).1,J⟩,rfl⟩
lemma SC.Hi.o0(h:w.Hi x d a)(y:ι->β):(w.o0 y).Hi x d a:=by
 intro r f
 let⟨s,T,h⟩:=h r f
 refine⟨s,T,?_⟩
 filter_upwards[h] with i t
 apply le_trans _ t
 norm_cast
 apply Fc
 intro u S
 obtain⟨j,⟨H,J⟩,rfl⟩:=MB.1 S
 exact MB.2 ⟨j,⟨(Oe.1 H).1,J⟩,rfl⟩
lemma SC.Hi.g1(h:w.Hi x d a)(g:(w.o0 x).Dy y):w.Hi y d a:=by
 let⟨s,L,g⟩:=g
 intro r m
 let⟨t,T,h⟩:=h r m
 refine⟨s∩t,iM L T,?_⟩
 filter_upwards[h] with i B
 apply le_trans _ B
 norm_cast
 let S:=w.b6 (s∩t) (Wv.jn x y) i
 have H:w.b6 (s∩t) y i⊆S.image Ps:=by
  intro a A
  obtain⟨j,J,rfl⟩:=MB.1 A
  exact Fi.2 ⟨(x j,y j),MB.2 ⟨j,J,rfl⟩,rfl⟩
 refine(Fc H).t (fl.trans (Fl Pf ?_ ?_))
 ·intro u b
  obtain⟨j,⟨e,J⟩,rfl⟩:=MB.1 b
  exact MB.2 ⟨j,⟨e,J.2⟩,rfl⟩
 ·intro u b v C e
  obtain⟨j,⟨f,J⟩,rfl⟩:=MB.1 b
  obtain⟨k,⟨K,l⟩,rfl⟩:=MB.1 C
  exact Pe e (g j J.1 k l.1 (Oe.2 ⟨f.s.t K,e⟩))
lemma SC.Lo.g1(h:w.Lo y d a)(g:(w.o0 x).Dy y):w.Lo x d a:=by
 intro r m s S
 by_contra f
 let⟨b,B,H⟩:=exists_between m
 let l:w.Hi x d b:=by
  intro t T
  refine⟨s,S,?_⟩
  filter_upwards[a9 f,w.lt (B.t T) d] with i p u
  exact(not_le.1 p).le.trans u.le
 exact H.ng (h.le (l.g1 g))
lemma bns(w:SC ι)(x:ι->α)(y:ι->β) s i:(#(w.b6 s (Wv.jn x y) i):Real)=∑u∈w.b6 s x i,((#((w.b6 s (Wv.jn x y) i).filter (λp=>p.1=u)):Nat):Real):=by
 norm_cast
 symm
 refine(Fe _ _ Pf).t (congrArg ir ?_)
 apply FO
 intro p T
 obtain⟨j,h,rfl⟩:=MB.1 T
 exact MB.2 ⟨j,h,rfl⟩
lemma bf(h:w.b4 i=w.b4 j):#((w.b6 s (Wv.jn x y) i).filter (λp=>p.1=x j))=#((w.o0 x).b6 s y j):=by
 apply card_bij (λp _=>p.2)
 ·intro p T
  let⟨T,H⟩:=Fm.1 T
  obtain⟨k,⟨K,t⟩,rfl⟩:=MB.1 T
  exact MB.2 ⟨k,⟨Oe.2 ⟨h.s.t K,H.s⟩,t⟩,rfl⟩
 ·intro p T q f H
  exact Pe ((Fm.1 T).2.t (Fm.1 f).2.s) H
 ·intro u S
  obtain⟨k,⟨K,t⟩,rfl⟩:=MB.1 S
  let⟨K,H⟩:=Oe.1 K
  exact⟨_,Fm.2 ⟨MB.2 ⟨k,⟨h.t K,t⟩,rfl⟩,H.s⟩,rfl⟩
lemma SC.Hi.C2(h:w.Hi x d a)(g:(w.o0 x).Hi y e b):w.Hi (Wv.jn x y) (d+e) (a+b):=by
 intro r m
 let p:=(r-(a+b))/2
 let hp:0<p:=by unfold p;linarith
 let⟨s,S,h⟩:=h (a+p) (by linarith)
 let⟨t,T,g⟩:=g (b+p) (by linarith)
 let A:=s∩t∩{j| (#((w.o0 x).b6 t y j):Real)<=w.aJ e (b+p) j}
 refine⟨A,iM (iM S T) g,?_⟩
 filter_upwards[h] with i K
 rw[show r=a+p+(b+p) by unfold p;ring,Ym,bns]
 refine le_trans (b:=∑ _u∈w.b6 A x i,w.aJ e (b+p) i) (Fs ?_) ?_
 ·intro u k
  obtain⟨j,⟨H,J⟩,rfl⟩:=MB.1 k
  rw[bf H,bx H]
  exact le_trans (nC.2 (Fc (bV (s:=t) (λ_ l=>by exact l.1.2) _ _))) J.2
 ·rw[FN,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_trans (nC.2 (Fc (bV (λ_ J=>by exact J.1.1) _ _))) K) (ay ..).le
lemma SC.Lo.C2(h:w.Lo x d a)(g:(w.o0 x).Lo y e b):w.Lo (Wv.jn x y) (d+e) (a+b):=by
 intro r l s T
 let p:=(a+b-r)/2
 let hp:0<p:=by unfold p;linarith
 let A:=s∩{j|w.aJ e (b-p) j<=(#((w.o0 x).b6 s y j):Real)}
 filter_upwards[h (a-p) (by linarith) A (iM T (g (b-p) (by linarith) s T))] with i S
 rw[show r=a-p+(b-p) by unfold p;ring,Ym,bns]
 refine le_trans (b:=∑ _u∈w.b6 A x i,w.aJ e (b-p) i) ?_ ((Fs ?_).t (sL (bV (w:=w) (t:=A) (s:=s) (λ_ J=>J.1) x i) (λ_ _ _=>by simp)))
 ·rw[FN,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right S (ay ..).le
 ·intro u K
  obtain⟨j,⟨H,J⟩,rfl⟩:=MB.1 K
  rw[bf H,bx H]
  exact J.2
abbrev SC.Hi.p0(h:w.Hi x d a)(g:w.Hi y e b):=h.C2 (g.o0 x)
lemma pH(h:∀b,w.Lo x d b->b<=a):w.Hi x d a:=by
 intro r f
 let⟨b,B,H⟩:=exists_between f
 exact(yh w x d b).rl (λg=>B.ng (h b g)) r H
lemma pV(h:∀b,w.Hi x d b->a<=b):w.Lo x d a:=by
 intro r f
 let⟨b,B,H⟩:=exists_between f
 exact(yh w x d b).rr (λg=>H.ng (h b g)) r B
lemma SC.Lo.RZ(h:w.Lo (Wv.jn x y) d a)(g:w.Hi x e b):(w.o0 x).Lo y (d-e) (a-b):=by
 apply pV
 intro t T
 let p:=g.C2 T
 rw[add_sub_cancel] at p
 linarith only[h.le p]
lemma SC.Hi.RZ(h:w.Hi (Wv.jn x y) d a)(g:w.Lo x e b):(w.o0 x).Hi y (d-e) (a-b):=by
 apply pH
 intro t T
 let p:=g.C2 T
 rw[add_sub_cancel] at p
 linarith only[p.le h]
lemma SC.Hi.f0(h:w.Hi (Wv.jn x y) d a):w.Hi x d a:=h.g1 (DO _ _ λe=>congrArg Pf (Oe.1 e).2)
lemma SC.Hi.L8(h:w.Hi (Wv.jn x y) d a):w.Hi y d a:=h.g1 (DO _ _ λe=>congrArg Ps (Oe.1 e).2)
lemma SC.Lo.swap(h:w.Lo (Wv.jn x y) d a):w.Lo (Wv.jn y x) d a:=h.g1 (DO _ _ λe=>congrArg Pr (Oe.1 e).2)
lemma SC.Hi.swap(h:w.Hi (Wv.jn x y) d a):w.Hi (Wv.jn y x) d a:=h.g1 (DO _ _ λe=>congrArg Pr (Oe.1 e).2)
section
structure SC.L0(v:SC W)(w:SC ι)(p:W->ι):Prop where
 l5:fL p v.F w.F
 F4:∀i j,v.b4 i=v.b4 j↔w.b4 (p i)=w.b4 (p j)
 n:∀i,v.n i=w.n (p i)
 L:∀i,v.L i=w.L (p i)
variable{p:W->ι}{u:SC τ}{q:τ->W}
lemma SC.L0.aJ(h:v.L0 w p) d a i:v.aJ d a i=w.aJ d a (p i):=by rw[SC.aJ,SC.aJ,h.n,h.L]
lemma SC.L0.comp(h:v.L0 w p)(g:u.L0 v q):u.L0 w (p∘q):=⟨h.l5.cp g.l5,λi j=>(g.F4 i j).t (h.F4 _ _),λi=>(g.n i).t (h.n _),λi=>(g.L i).t (h.L _)⟩
lemma SC.L0.o0(h:v.L0 w p)(x:ι->α):(v.o0 (x∘p)).L0 (w.o0 x) p:=⟨h.l5,λi j=>by rw[Oe,Oe,h.F4];rfl,h.n,h.L⟩
abbrev SC.L0.e8(h:v.L0 w p){s:ι->Prop}:=show _↔∀ᶠ j in w.F,s j by
 refine⟨λg=>?_,h.l5.e⟩
 by_contra e
 let⟨i,T,t⟩:=(g.and (h.l5.e (a9 e))).exists
 exact t T
lemma SC.L0.b6(h:v.L0 w p) S(x:ι->α) i:v.b6 S (x∘p) i=w.b6 (p '' S) x (p i):=by
 ext a
 rw[MB,MB]
 constructor
 ·rintro⟨j,⟨H,J⟩,rfl⟩
  exact⟨_,⟨(h.F4 i j).1 H,So _ J⟩,rfl⟩
 ·rintro⟨_,⟨H,j,J,rfl⟩,rfl⟩
  exact⟨j,⟨(h.F4 i j).2 H,J⟩,rfl⟩
lemma SC.Dy.l0(X:w.Dy x)(h:v.L0 w p):v.Dy (x∘p):=by
 let⟨s,S,g⟩:=X
 exact⟨p ⁻¹' s,h.l5 S,λi hi j J H=>g _ hi _ J ((h.F4 i j).1 H)⟩
lemma SC.Lo.l0(X:w.Lo x d a)(h:v.L0 w p):v.Lo (x∘p) d a:=by
 intro r H s S
 filter_upwards[h.l5.e (X _ H _ (h.e8.1 (mem_of_superset S λ_i hi=>So _ hi):p '' s∈w.F))] with i hi
 rwa[h.b6,h.aJ]
lemma SC.Hi.l0(X:w.Hi x d a)(h:v.L0 w p):v.Hi (x∘p) d a:=by
 intro r H
 let⟨s,S,g⟩:=X r H
 refine⟨p ⁻¹' s,h.l5 S,?_⟩
 filter_upwards[h.l5.e g] with i P
 rw[h.b6,h.aJ]
 exact le_trans (nC.2 (Fc (bV (Set.image_preimage_subset ..) ..))) P
lemma SC.SZ.l0(X:w.SZ x d a)(h:v.L0 w p):v.SZ (x∘p) d a:=⟨X.lo.l0 h,X.hi.l0 h⟩
abbrev SC.Hi.d6(h:v.Hi (x∘p) d a)(g:v.L0 w p):=pH λ_ lo=>(lo.l0 g).le h
lemma SC.Lo.uT(h:(w.o0 x).Lo y d a)(g:(w.o0 x).Dy z):(w.o0 z).Lo y d a:=by
 let⟨t,T,g⟩:=g
 intro r f s S
 filter_upwards[T,h r f (s∩t) (iM S T)] with i K e
 apply e.t
 norm_cast
 apply Fc
 intro u k
 obtain⟨j,⟨H,J⟩,rfl⟩:=MB.1 k
 exact MB.2 ⟨j,⟨Oe.2 ⟨(Oe.1 H).1,g i K j J.2 H⟩,J.1⟩,rfl⟩
abbrev SC.Hi.uT(h:(w.o0 z).Hi y d a)(g:(w.o0 x).Dy z):=pH λ_ lo=>(lo.uT g).le h
lemma SC.Lo.lV{x:W->α}(h:(v.o0 p).Lo x d a)(_g:v.L0 w p)(z:ι->γ):(v.o0 (z∘p)).Lo x d a:=h.uT (DO _ _ λH=>congrArg z (Oe.1 H).2)
end
section
abbrev ow(A:ι->Finset β):=Σ i:ι,↥(A i)
def up{A:ι->Finset β}(j:ow A):ι:=j.1
def GA{A:ι->Finset β}(j:ow A):β:=j.2.1
def Bi(A:ι->Finset β)(i:ι):Finset (ow A):=(A i).attach.image (λa=>Sigma.mk i a)
lemma Gc{A:ι->Finset β}{j}:j∈Bi A i↔up j=i:=by
 constructor
 ·intro h
  obtain⟨a,_,rfl⟩:=Fi.1 h
  rfl
 ·intro rfl
  exact Fi.2 ⟨j.2,mem_attach ..,rfl⟩
variable{A:ι->Finset β}{f:β->γ}{G:Filter β}
def sZc A(f:β->γ)(S:Set (ow A))(i:ι):=((Bi A i).filter (·∈S)).image (f∘GA)
lemma GQ{S}{u}:u∈sZc A f S i↔∃j∈Bi A i,j∈S∧f (GA j)=u:=by simp[sZc,Fi,Fm,Fa,and_assoc]
def LH(w:SC ι) A(f:β->γ)(d a:Real) S:=∃r<a,∀ᶠ i in w.F,(#(sZc A f S i):Real)<=w.aJ d r i
variable{S T:Set (ow A)}
lemma LH.sub(h:LH w A f d a S)(e:T⊆S):LH w A f d a T:=by
 let⟨r,H,h⟩:=h
 exact⟨r,H,h.m λ_ hi=>le_trans (nC.2 (Fc (iI λ_ H=>Fm.2 ⟨(Fm.1 H).1,e (Fm.1 H).2⟩))) hi⟩
lemma LH.uZ(g:LH w A f d a S)(h:LH w A f d a T):LH w A f d a (S∪T):=by
 let⟨r,n,g⟩:=g
 let⟨t,o,h⟩:=h
 let⟨u,s,m⟩:=exists_between (max_lt n o)
 refine⟨u,m,?_⟩
 filter_upwards[g,h,w.S5 d (lt_of_le_of_lt (le_max_left ..) s) 2,w.S5 d (lt_of_le_of_lt (le_max_right ..) s) 2] with i K J H l
 have k:=(Fc (by
  intro u s
  obtain⟨j,J,h,rfl⟩:=GQ.1 s
  apply fU.2
  rcases h with h|h
  ·exact Or.inl (Fi.2 ⟨_,Fm.2 ⟨J,h⟩,rfl⟩)
  ·exact Or.inr (Fi.2 ⟨_,Fm.2 ⟨J,h⟩,rfl⟩):sZc A f (S∪T) i⊆sZc A f S i∪sZc A f T i)).t (FU _ _)
 apply le_trans (nC.2 k)
 rw[tC]
 linarith only[K,J,H,l]
lemma wg(h:∀ᶠ i in w.F,∀j∈Bi A i,j∉S):LH w A f d a S:=by
 refine⟨a-1,by linarith,?_⟩
 filter_upwards[h] with i p
 let H:sZc A f S i=∅:=by
  apply Fq
  intro u U
  let⟨j,J,_⟩:=Fi.1 U
  exact p _ (Fm.1 J).1 (Fm.1 J).2
 rw[H,cE,cz]
 exact(ay ..).le
def AU(w:SC ι)(A:ι->Finset β)(f:β->γ)(G:Filter β) (d a:Real):Filter (ow A) where
 sets:={S|∃t∈G,LH w A f d a ((GA ⁻¹' t) \ S)}
 univ_sets:=⟨Su,um,wg (Eventually.of_forall λ_ _ _ l=>l.2 trivial)⟩
 sets_of_superset:=by
  intro S T ⟨t,H,h⟩ e
  exact⟨t,H,h.sub λ_ hu=>⟨hu.1,λu=>hu.2 (e u)⟩⟩
 inter_sets:=by
  intro S T ⟨s,u,g⟩⟨t,H,h⟩
  refine⟨s∩t,iM u H,(g.uZ h).sub ?_⟩
  intro j J
  by_cases p:j∈S
  ·exact Or.inr ⟨J.1.2,λe=>J.2 ⟨p,e⟩⟩
  ·exact Or.inl ⟨J.1.1,p⟩
lemma KE:fL GA (AU w A f G d a) G:=λt H=>⟨t,H,wg (Eventually.of_forall λ_ _ _ h=>h.2 h.1)⟩
end
section
variable{A:ι->Finset β}{f:β->γ}{G:Filter β}
def b1(w:SC ι)(A:ι->Finset β)(i:ow A):=(w.b4 (up i)).biUnion (Bi A)
lemma Ik{i j}:j∈b1 w A i↔w.b4 (up i)=w.b4 (up j):=by
 rw[←w.M1]
 simp[b1,Gc]
lemma bE{i j}:b1 w A i=b1 w A j↔w.b4 (up i)=w.b4 (up j):=by
 refine⟨λh=>Ik.1 (h.s ▸ (Ik.2 rfl:j∈b1 w A j)),?_⟩
 intro h
 unfold b1
 rw[h]
lemma E9(h:∀r<a,∀s∈G,∀ᶠ i in w.F,w.aJ d r i<=#(((A i).filter (·∈s)).image f)):∃(W:Type)(v:SC W)(p:W->ι)(q:W->β),v.L0 w p∧fL q v.F G∧(∀j,q j∈A (p j))∧(v.o0 p).Lo (f∘q) d a:=by
 have:=(by
  rw[neBot_iff,Ne,←empty_mem_iff_bot]
  rintro⟨t,o,r,n,g⟩
  obtain⟨b,B,H⟩:=exists_between n
  obtain⟨i,S,L,m⟩:=((w.lt B d).and (g.and (h b H t o))).exists
  apply S.ng
  refine m.t (le_trans (nC.2 (Fc ?_)) L)
  intro x X
  obtain⟨j,J,rfl⟩:=Fi.1 X
  obtain⟨J,l⟩:=Fm.1 J
  exact GQ.2 ⟨⟨i,j,J⟩,Gc.2 rfl,⟨l,λe=>e⟩,rfl⟩:(AU w A f G d a).NeBot)
 let U:=Ultrafilter.of (AU w A f G d a)
 let H:(U:Filter (ow A))<=AU w A f G d a:=Ultrafilter.of_le _
 let C:=(by
  intro s c
  refine⟨Su,um,wg ?_⟩
  filter_upwards[c] with i S
  intro j J h
  exact h.2 (show up j∈s by rwa[Gc.1 J]):fL up _ w.F).mono_left H
 let v:SC (ow A):=⟨U,b1 w A,λ_ _=>Ik.t bE.symm,w.n∘up,w.L∘up,λg=>w.cn (bE.1 g),λg=>w.cl (bE.1 g),C.e w.np,w.lp.cp C⟩
 have gl:v.L0 w up:=⟨C,λ_ _=>bE,λ_=>rfl,λ_=>rfl⟩
 refine⟨_,v,up,GA,gl,KE.mono_left H,λj=>j.2.2,?_⟩
 intro r O s c
 by_contra T
 have E:¬∀ᶠ i in w.F,w.aJ d r i<=#(sZc A f s i):=by
  intro g
  apply T
  filter_upwards[C.e g] with j J
  refine J.t (nC.2 (Fc ?_))
  intro u F
  obtain⟨k,K,o,rfl⟩:=GQ.1 F
  let F:=(Gc.1 K).s
  exact MB.2 ⟨k,⟨Oe.2 ⟨(gl.F4 j k).2 (congrArg _ F),F⟩,o⟩,rfl⟩
 let D:LH w A f d a s:=⟨r,O,(a9 E).m λ_ e=>(not_le.1 e).le⟩
 let M:=H (show sᶜ∈AU w A f G d a from ⟨Su,um,D.sub (λ_ e=>by exact not_not.1 e.2)⟩)
 let⟨j,J,l⟩:=(show ∀ᶠ j in v.F,j∈s∧j∈sᶜ from iM c M).exists
 exact l J
lemma smp{A:ι->Finset β} (h:∀r<a,∀ᶠ i in w.F,w.aJ d r i<=#(A i)):∃(W:Type)(v:SC W)(p:W->ι)(q:W->β),v.L0 w p∧(∀j,q j∈A (p j))∧(v.o0 p).Lo q d a:=by
 let g:∀r<a,∀s∈(⊤:Filter β),∀ᶠ i in w.F,w.aJ d r i<=#(((A i).filter (·∈s)).image id):=by
  simp_all
 let⟨W,v,p,q,G,_,H,l⟩:=E9 g
 exact⟨W,v,p,q,G,H,l⟩
end
section
abbrev BT(w:SC ι):=Finset {s:Set ι//s∈w.F}
def A8(A:BT w):={i:ι|∀s∈A,i∈s.1}
structure SC.PK(v:SC W)(w:SC ι)(p:W->ι) (S:W->Finset ι):Prop where
 l0:v.L0 w p
 sJ:∀j,S j⊆w.b4 (p j)
 h4:∀s∈w.F,∀ᶠ j in v.F,(S j:Set ι)⊆s
 m9:∀{α:Type}(x:ι->α){d a:Real},w.Lo x d a-> ∀r<a,∀ᶠ j in v.F,v.aJ d r j<=#((S j).image x)
lemma zU w:∃(W:Type)(v:SC W)(p:W->ι)(S:W->Finset ι),v.PK w p S:=by
 let B i:=(w.b4 i).powerset
 let g (A:BT w)(i:ι):ow B:=⟨i,w.Pck (A8 A) i,FW.2 (Ff ..)⟩
 let⟨v,V,H⟩:=(let b:∀A i,up (g A i)=i:=(λ_ _=>rfl);show ∃(v:SC (ow B)),v.L0 w up∧∀P:ow B->Prop,(∀ᶠ A:BT w in FT,∀ᶠ i in w.F,P (g A i))->∀ᶠ j in v.F,P j by
  let U:=(Ultrafilter.of (FT:Filter (BT w))).bind (λA=>w.U.map (g A))
  have H (P:ow B->Prop)(h:∀ᶠ A:BT w in FT,∀ᶠ i in w.F,P (g A i)):∀ᶠ j in (U:Filter (ow B)),P j:=(Ultrafilter.of_le _) h
  have q:fL up (U:Filter (ow B)) w.F:=by
   intro s Q
   apply H _
   exact Eventually.of_forall λA=>by simpa only[b] using(show ∀ᶠ i in w.F,i∈s from Q)
  let v:SC (ow B):=⟨U,b1 w B,λ_ _=>Ik.t bE.symm,w.n∘up,w.L∘up,λg=>w.cn (bE.1 g),λg=>w.cl (bE.1 g),q.e w.np,w.lp.cp q⟩
  exact⟨v,⟨q,λ_ _=>bE,λ_=>rfl,λ_=>rfl⟩,H⟩)
 refine⟨ow B,v,up,GA,V,λj=>FW.1 j.2.2,?_,?_⟩
 ·intro s Q
  apply H
  filter_upwards[(by
   filter_upwards[Fg ({⟨s,Q⟩}:BT w)] with A h
   exact λ_ e=>e _ (fH.1 h):∀ᶠ A:BT w in FT,A8 A⊆s)] with A f
  exact Eventually.of_forall λ_ _ e=>f (Bk.1 e).2
 ·intro α x d a h r l
  apply H
  apply Eventually.of_forall
  intro A
  filter_upwards[h r l _ ((lv A).2 (λs _=>s.2))] with i u
  rw[V.aJ]
  exact u
variable{p q:W->ι}{S:W->Finset ι}{l:SC τ}{T:τ->W}
lemma SC.PK.iZa(h:v.PK w p S)(f:∀i,q i∈S i):v.L0 w q:=by
 let H (i):=(w.M1 ..).1 (h.sJ _ (f i))
 refine⟨?_,λi j=>by rw[h.l0.F4,H i,H j],λi=>(h.l0.n i).t (w.cn (H i)),λi=>(h.l0.L i).t (w.cl (H i))⟩
 intro s P
 exact(h.h4 s P).m λi hi=>hi (f i)
lemma SC.PK.p5(h:v.PK w p S)(g:l.L0 v T):l.PK w (p∘T) (S∘T):=by
 refine⟨h.l0.comp g,λ_=>h.sJ _,λ_ hs=>g.l5.e (h.h4 _ hs),?_⟩
 intro α x d a X r H
 filter_upwards[g.l5.e (h.m9 x X _ H)] with j J
 rw[g.aJ]
 exact J
end
def SC.RA(w:SC ι)(x:ι->α)(y:ι->β):=(w.o0 y).Hi x 0 0
def SC.iK(w:SC ι)(x:ι->α)(y:ι->β):=w.RA x y∧w.RA y x
lemma SC.Dy.rk(h:(w.o0 y).Dy x):w.RA x y:=h.s3.hi
lemma SC.Hi.a6(h:w.Hi y d a)(g:w.RA x y):w.Hi (Wv.jn y x) d a:=by simpa[add_zero] using h.C2 g
abbrev SC.Hi.uz(h:w.Hi y d a)(g:w.RA x y):=(h.a6 g).L8
abbrev SC.Lo.uz(h:w.Lo x d a)(g:w.RA x y):=pV λ_ hi=>h.le (hi.uz g)
lemma SC.RA.l0(h:w.RA x y){p}(g:v.L0 w p):v.RA (x∘p) (y∘p):=SC.Hi.l0 h (g.o0 y)
lemma SC.RA.o0(h:w.RA x y)(z:ι->γ):(w.o0 z).RA x y:=by
 unfold SC.RA
 rw[←oj]
 exact SC.Hi.uT h (DO _ _ λe=>congrArg Ps (Oe.1 e).2)
lemma SC.RA.trans(h:w.RA x y)(g:w.RA y z):w.RA x z:=SC.Hi.uz g (h.o0 z)
lemma SC.RA.p0(h:w.RA x z)(g:w.RA y z):w.RA (Wv.jn x y) z:=by simpa[SC.RA,add_zero] using SC.Hi.p0 h g
lemma SC.RA.fst(h:w.RA (Wv.jn x y) z):w.RA x z:=SC.Hi.f0 h
lemma SC.RA.snd(h:w.RA (Wv.jn x y) z):w.RA y z:=SC.Hi.L8 h
lemma Sf(w:SC ι)(x:ι->α):w.RA x x:=(va w x).rk
lemma LR(w:SC ι)(x:ι->α)(y:ι->β):w.RA x (Wv.jn x y):=(Sf w _).fst
lemma rR(w:SC ι)(x:ι->α)(y:ι->β):w.RA y (Wv.jn x y):=(Sf w _).snd
lemma SC.RA.C8(h:w.RA x y)(z:ι->γ):w.RA x (Wv.jn z y):=h.trans (rR _ _ _)
lemma SC.RA.S8(h:w.RA x y)(z:ι->γ):w.RA x (Wv.jn y z):=h.trans (LR _ _ _)
abbrev SC.Hi.C6(h:(w.o0 x).Hi z d a)(g:w.RA x y):=by
 let H:((w.o0 y).o0 x).Hi z d a:=by
  rw[←oj]
  exact h.uT (DO _ _ λe=>congrArg Ps (Oe.1 e).2)
 simpa[zero_add] using(SC.Hi.C2 g H).L8
abbrev SC.Lo.C6(h:(w.o0 y).Lo z d a)(g:w.RA x y):=pV λ_ hi=>h.le (hi.C6 g)
abbrev SC.Lo.HI(h:w.Lo y d a)(g:w.Hi x e b):=(h.uz (rR w x y)).RZ g
abbrev SC.Hi.wO(h:(w.o0 x).Hi y d a)(g:w.Hi x e b):=(g.C2 h).L8
abbrev SC.Lo.Gt(h:w.Lo x d a)(g:(w.o0 x).Lo y e b)(H:w.RA x y):=(h.C2 g).uz (H.p0 (Sf w y))
lemma SC.Hi.Hd(h:w.Hi y d a)(g:(w.o0 x).Lo y e b)(H:w.RA x y):w.Hi x (d-e) (a-b):=by
 apply pH
 intro t T
 let G:=T.Gt g H
 rw[sub_add_cancel] at G
 linarith only[G.le h]
lemma SC.Lo.yv(h:w.Lo x d a)(g:(w.o0 y).Hi x e b):w.Lo y (d-e) (a-b):=by
 apply pV
 intro t T
 let G:=g.wO T
 rw[sub_add_cancel] at G
 linarith only[h.le G]
lemma SC.SZ.uz(h:w.SZ x d a)(g:w.iK x y):w.SZ y d a:=⟨h.lo.uz g.1,h.hi.uz g.2⟩
lemma SC.RA.To(h:w.RA x (Wv.jn z y)):(w.o0 z).RA x y:=by
 unfold SC.RA
 rwa[←oj]
lemma SC.RA.ofv(h:(w.o0 z).RA x y):w.RA x (Wv.jn z y):=by
 unfold SC.RA at*
 rwa[oj]
section
variable{E F:Type}{p q:W->ι}
section
def SC.R(w:SC ι) a i:=w.aJ 0 a i
lemma SC.RF(w:SC ι) a i:w.R a i=exp (a*w.L i):=by simp[SC.R,SC.aJ]
lemma SC.rP(w:SC ι)(a:Real)(i:ι):0<w.R a i:=ay w _ _ _
lemma SC.L0.R(h:v.L0 w p) a i:v.R a i=w.R a (p i):=h.aJ ..
lemma RB:w.R (a+b) i=w.R a i*w.R b i:=by rw[SC.RF,SC.RF,SC.RF,add_mul,Ra]
lemma Rsb:w.R (a-b) i=w.R a i/w.R b i:=by rw[SC.RF,SC.RF,SC.RF,sub_mul,exp_sub]
@[simp] lemma Rzr(w:SC ι) i:w.R 0 i=1:=ze ..
@[simp] lemma Rk(w:SC ι) a i:w.R (-a) i=(w.R a i)⁻¹:=by rw[SC.RF,SC.RF,neg_mul,exp_neg]
lemma SC.VR(w:SC ι)(h:0<a)(b:Real):∀ᶠ i in w.F,b<w.R a i:=by
 filter_upwards[w.S5 0 h b] with i H
 rwa[ze,mul_one] at H
lemma SC.YR(w:SC ι)(h:a<b):∀ᶠ i in w.F,w.R a i<w.R b i:=w.lt h 0
def SC.O(w:SC ι){E:Type}[Norm E](x:ι->E)(a:Real):=∀r>a,∀ᶠ i in w.F,‖x i‖<=w.R r i
def SC.I(w:SC ι){E:Type}[Norm E](x:ι->E)(a:Real):=∀r<a,∀ᶠ i in w.F,w.R r i<=‖x i‖
section
variable[Norm E][Norm F]{f:ι->E}{g:ι->F}
lemma SC.O.l0(h:w.O f a)(gl:v.L0 w p):v.O (f∘p) a:=by
 intro r H
 filter_upwards[gl.l5.e (h _ H)] with j J
 rw[gl.R]
 exact J
lemma SC.I.l0(h:w.I f a)(gl:v.L0 w p):v.I (f∘p) a:=by
 intro r H
 filter_upwards[gl.l5.e (h _ H)] with j J
 rw[gl.R]
 exact J
lemma SC.O.o0(h:w.O f a)(x:ι->α):(w.o0 x).O f a:=h
lemma SC.I.o0(h:w.I f a)(x:ι->α):(w.o0 x).I f a:=h
lemma SC.O.mono(h:w.O f a)(e:a<=b):w.O f b:=λ_ H=>h _ (e.tl H)
lemma SC.I.mono(h:w.I f a)(e:b<=a):w.I f b:=λ_ H=>h _ (H.te e)
lemma SC.O.of_le(h:w.O f a)(e:∀ᶠ i in w.F,‖g i‖<=‖f i‖):w.O g a:=λ_ H=>(e.and (h _ H)).m λ_ e=>e.1.t e.2
lemma SC.I.of_le(h:w.I f a)(e:∀ᶠ i in w.F,‖f i‖<=‖g i‖):w.I g a:=λ_ H=>((h _ H).and e).m λ_ e=>e.1.t e.2
lemma SC.O.c1{F}(h:w.O f a)(e:f=ᶠ[w.F] F):w.O F a:=h.of_le (e.m λ_ e=>le_of_eq (congrArg _ e.s))
lemma SC.I.c1{F}(h:w.I f a)(e:f=ᶠ[w.F] F):w.I F a:=h.of_le (e.m λ_ e=>le_of_eq (congrArg _ e))
lemma SC.I.le(h:w.I f a)(g:w.O f b):a<=b:=by
 by_contra! e
 obtain⟨r,m,H⟩:=exists_between e
 obtain⟨s,T,l⟩:=exists_between H
 obtain⟨i,t,S,L⟩:=((w.YR T).and ((g r m).and (h s l))).exists
 exact t.ng (L.t S)
lemma Km(w:SC ι)(f:ι->E)(a:Real):w.O f a∨w.I f a:=by
 apply or_iff_not_imp_left.2
 intro h
 obtain⟨r,H⟩:=not_forall.1 h
 obtain⟨H,m⟩:=CI.1 H
 intro t T
 filter_upwards[a9 m,w.YR (T.t H)] with i S l
 exact l.le.trans (not_le.1 S).le
lemma bo(w:SC ι)(f:ι->E) a:(∃b<a,w.O f b)∨w.I f a:=by
 apply or_iff_not_imp_right.2
 intro h
 let⟨r,H⟩:=not_forall.1 h
 let⟨H,l⟩:=CI.1 H
 exact⟨r,H,λt T=>((a9 l).and (w.YR T)).m λ_ e=>(not_le.1 e.1).le.trans e.2.le⟩
lemma gW(h:w.I f a)(g:w.O f b):∃t,w.O f t∧w.I f t:=by
 let S:={t|w.I f t}
 let A:S.Nonempty:=⟨a,h⟩
 refine⟨sSup S,?_,?_⟩
 ·intro r l
  obtain⟨u,T,H⟩:=exists_between l
  exact(Km w f u).rr (λh=>T.ng (le_csSup ⟨b,λ_ e=>SC.I.le e g⟩ h)) r H
 ·intro r l
  let⟨u,T,H⟩:=exists_lt_of_lt_csSup A l
  exact(T) r H
lemma Oc(w:SC ι)(x:E):w.O (λ_=>x) 0:=λ_ H=>(w.VR H ‖x‖).m λ_ h=>h.le
lemma Of(h:∀ᶠ i in w.F,‖f i‖<=a):w.O f 0:=λ_ H=>(h.and (w.VR H a)).m λ_ e=>e.1.t e.2.le
lemma Oof(h:∀ᶠ i in w.F,‖f i‖<=b*w.R a i):w.O f a:=λ_ H=>(h.and (w.S5 0 H b)).m λ_ e=>e.1.t e.2.le
lemma OO(h:∀ᶠ i in w.F,‖f i‖<=w.R a i):w.O f a:=λ_ H=>(h.and (w.YR H)).m λ_ e=>e.1.t e.2.le
lemma IJ(h:∀ᶠ i in w.F,w.R a i<=‖f i‖):w.I f a:=λ_ H=>((w.YR H).and h).m λ_ e=>e.1.le.trans e.2
end
end
section
section
variable[NormedAddCommGroup E]{f g:ι->E}
lemma Oz(w:SC ι)(a:Real):w.O (0:ι->E) a:=λ_ _=>Eventually.of_forall λi=>by simpa using (w.rP _ i).le
lemma SC.I.ne(h:w.I f a):∀ᶠ i in w.F,f i≠0:=by
 filter_upwards[h (a-1) (by linarith)] with i H
 exact norm_pos_iff.1 ((w.rP ..).te H)
lemma SC.O.neg(h:w.O f a):w.O (-f) a:=h.of_le (Eventually.of_forall λ_=>(norm_neg _).le)
lemma SC.I.neg(h:w.I f a):w.I (-f) a:=h.of_le (Eventually.of_forall λ_=>(norm_neg _).ge)
lemma SC.O.add(h:w.O f a)(G:w.O g a):w.O (f+g) a:=by
 intro r m
 let⟨s,S,H⟩:=exists_between m
 filter_upwards[h _ S,G _ S,w.S5 0 H 2] with i p J l
 rw[two_mul] at l
 exact(norm_add_le ..).t ((add_le_add p J).t l.le)
lemma SC.O.sub(h:w.O f a)(G:w.O g a):w.O (f-g) a:=by
 rw[sub_eq_add_neg]
 exact h.add G.neg
lemma SC.O.f1(h:w.O (f-g) a):w.O (g-f) a:=by simpa[neg_sub] using h.neg
lemma SC.O.TR{l}(h:w.O (f-g) a)(H:w.O (g-l) a):w.O (f-l) a:=by simpa[sub_add_sub_cancel] using h.add H
lemma SC.I.a7(h:w.I f a)(l:w.O (f-g) b)(e:b<a):w.I g a:=by
 rcases bo w g a with⟨c,C,G⟩|hu
 ·let H:=(l.mono (le_max_left b c)).add (G.mono (le_max_right b c))
  rw[sub_add_cancel] at H
  exact False.elim ((max_lt e C).ng (h.le H))
 ·exact hu
end
section
variable[NormedRing E]{f g S K:ι->E}
lemma SC.O.mul(h:w.O f a)(G:w.O g b):w.O (f*g) (a+b):=by
 intro r H
 let t:=(r-(a+b))/2
 let T:0<t:=by unfold t;linarith
 filter_upwards[h (a+t) (by linarith),G (b+t) (by linarith)] with i p J
 rw[show r=a+t+(b+t) by unfold t;ring,RB]
 exact(norm_mul_le ..).t (mul_le_mul p J (norm_nonneg _) (w.rP ..).le)
lemma SC.O.t3(h:w.O f a)(G:w.O g 0):w.O (f*g) a:=by simpa[add_zero] using h.mul G
lemma SC.O.bL(h:w.O f 0)(G:w.O g a):w.O (f*g) a:=by simpa[zero_add] using h.mul G
lemma SC.O.Xj(h:w.O (f-S) a)(k:w.O (g-K) a)(F:w.O S b)(G:w.O g b):w.O (f*g-S*K) (a+b):=by
 have H:=F.mul k
 rw[add_comm b a] at H
 rw[show f*g-S*K=(f-S)*g+S*(g-K) by rw[sub_mul,mul_sub];abel]
 exact(h.mul G).add H
end
section
variable[NormedField E]{f g:ι->E}
lemma SC.I.mul(h:w.I f a)(G:w.I g b):w.I (f*g) (a+b):=by
 intro r H
 let t:=(a+b-r)/2
 let T:0<t:=by unfold t;linarith
 filter_upwards[h (a-t) (by linarith),G (b-t) (by linarith)] with i p J
 rw[show r=a-t+(b-t) by unfold t;ring,RB,Pi.mul_apply,norm_mul]
 exact mul_le_mul p J (w.rP ..).le (norm_nonneg _)
lemma SC.I.i2(h:w.I f a):w.O f⁻¹ (-a):=by
 intro r H
 filter_upwards[h (-r) (by linarith)] with i p
 rw[Pi.inv_apply,norm_inv]
 rw[Rk] at p
 exact(inv_le_comm₀ (lt_of_lt_of_le (inv_pos.2 (w.rP ..)) p) (w.rP ..)).2 p
lemma SC.O.div(h:w.O f a)(G:w.I g b):w.O (f/g) (a-b):=by
 rw[div_eq_mul_inv,sub_eq_add_neg]
 exact h.mul G.i2
lemma SC.O.qB(h:w.O f a)(G:w.I g 0):w.O (f/g) a:=by simpa[sub_zero] using h.div G
lemma SC.O.d9(h:w.O (f*g) a)(G:w.I g b):w.O f (a-b):=by
 apply(h.div G).c1
 filter_upwards[G.ne] with i H
 exact mul_div_cancel_right₀ _ H
lemma SC.O.c9(h:w.O (f*g) a)(G:w.I g 0):w.O f a:=by simpa[sub_zero] using h.d9 G
lemma SC.I.c9(h:w.I (f*g) a)(G:w.O g b):w.I f (a-b):=by
 rcases bo w f (a-b) with⟨t,T,H⟩|hu
 ·linarith[h.le (H.mul G),T]
 ·exact hu
end
end
end
section
variable{f g:ι->Complex}{u L:ι->Real}{m:ι->ℤ}{p q:W->ι}
lemma Cst(h:w.O (λi=>(m i:Real)) a)(G:0<=a):w.Hi m 0 a:=by
 intro r K
 obtain⟨b,H,l⟩:=exists_between K
 let S:={j|‖(m j:Real)‖<=w.R b j}
 refine⟨S,h b H,?_⟩
 filter_upwards[w.VR (G.tl H) 1,w.S5 0 l 3] with i t s
 let B:=⌊w.R b i⌋
 have T:w.b6 S m i⊆Icc (-B) B:=by
  intro x X
  obtain⟨j,⟨n,J⟩,rfl⟩:=MB.1 X
  have A:‖(m j:Real)‖<=w.aJ 0 b j:=J
  rw[←bx n,Re,abs_le] at A
  exact FK.2 ⟨neg_le.1 (IL.2 (by rw[Int.cast_neg];exact neg_le.1 A.1)),IL.2 A.2⟩
 apply le_trans (nC.2 (Fc T))
 have H:0<=B:=Int.floor_nonneg.2 (w.rP _ _).le
 have n:((#(Icc (-B) B):Nat):ℤ)=B+1-(-B):=Int.card_Icc_of_le _ _ (by omega)
 have o:(#(Icc (-B) B):Real)=(B:Real)+1-(-(B:Real)):=by exact_mod_cast n
 rw[o]
 change 3*w.R b i<_ at s
 have D:(B:Real)<=w.R b i:=If _
 linarith[D,t,s]
abbrev DH:=ℤ×ℤ
def SC.d7(w:SC ι) a(u:ι->Real) i:=⌊u i*w.R a i⌋
def SC.c0(w:SC ι)(a:Real)(f:ι->Complex):=Wv.jn (w.d7 a (λi=>(f i).re)) (w.d7 a (λi=>(f i).im))
lemma XR(w:SC ι)(a:Real):w.O (w.R a) a:=OO (Eventually.of_forall λi=>by rw[Re,abs_of_pos (w.rP ..)])
lemma U5(w:SC ι) a:w.I (w.R a) a:=IJ (Eventually.of_forall λi=>by rw[Re,abs_of_pos (w.rP ..)])
lemma QW(w:SC ι)(a:Real) u:w.O ((λi=>(w.d7 a u i:Real))-u*w.R a) 0:=by
 apply Of (a:=1)
 exact Eventually.of_forall λi=>by
  simp[SC.d7,Pi.mul_apply,Re,abs_le]
  constructor<;>linarith[If (u i*w.R a i),Il (u i*w.R a i)]
lemma vi(h:w.O (u-L) b)(A:0<=b+a):w.Hi (w.d7 a u-w.d7 a L) 0 (b+a):=by
 apply Cst _ A
 let g:=((QW w a u).sub (QW w a L)).mono A
 let H:=g.add (h.mul (XR w a))
 apply H.c1
 exact Eventually.of_forall λi=>by
  simp
  ring
lemma QJ(h:w.O (f-g) b)(A:0<=b+a):w.Hi (w.c0 a f-w.c0 a g) 0 (2*(b+a)):=by
 let H:w.O ((λi=>(f i).re)-λi=>(g i).re) b:=h.of_le (Eventually.of_forall λi=>by simpa using Ca (f i-g i))
 let l:w.O ((λi=>(f i).im)-λi=>(g i).im) b:=h.of_le (Eventually.of_forall λi=>by simpa using Ci (f i-g i))
 let n:=(vi H A).p0 (vi l A)
 rw[zero_add,←two_mul] at n
 exact n
lemma Ks(h:w.O f b)(A:0<=b+a):w.Hi (w.c0 a f) 0 (2*(b+a)):=by
 let G:=QJ (g:=0) (f:=f) (w:=w) (b:=b) (by rwa[sub_zero]) A
 let Z:w.c0 a 0=0:=by
  ext i<;>simp[SC.c0,SC.d7,jn]
 rwa[Z,sub_zero] at G
lemma SC.L0.c0(h:v.L0 w p) a f:v.c0 a (f∘p)=w.c0 a f∘p:=by ext j<;>simp[SC.c0,SC.d7,jn,h.R]
lemma SC.Dy.c0(h:w.Dy f) a:w.Dy (w.c0 a f):=by
 let⟨s,S,h⟩:=h
 refine⟨s,S,?_⟩
 intro i p j J H
 simp[SC.c0,jn,SC.d7,SC.R,h i p j J H,bx H]
lemma Br(h:w.c0 a f=ᶠ[w.F] w.c0 a g):w.O (f-g) (-a):=by
 apply Oof (b:=2)
 filter_upwards[h] with i p
 let u {x y:Real}(n:⌊x*w.R a i⌋=⌊y*w.R a i⌋):|x-y|<=w.R (-a) i:=by
  rw[Rk,←one_div,le_div_iff₀ (w.rP ..),←abs_of_pos (w.rP a i),←abs_mul,sub_mul,abs_le]
  let H:=If (x*w.R a i)
  let l:=Il (x*w.R a i)
  rw[n] at H l
  constructor<;>linarith[If (y*w.R a i),Il (y*w.R a i)]
 refine(Cl _).t ?_
 rw[Pi.sub_apply,CR,Cs,two_mul]
 exact add_le_add (u (congrArg Pf p)) (u (congrArg Ps p))
end
section
variable{f g h k:ι->Complex}{p q:W->ι}
structure SC.pE(v:SC W)(w:SC ι)(p q:W->ι):Prop where
 ll:v.L0 w p
 right:v.L0 w q
 a2:∀i,w.b4 (p i)=w.b4 (q i)
lemma SC.pE.sJ(h:v.pE w p q)(e:w.Dy x):x∘p=ᶠ[v.F] x∘q:=by
 obtain⟨s,T,g⟩:=e
 filter_upwards[h.ll.l5.e T,h.right.l5.e T] with i t J
 exact g _ t _ J (h.a2 i)
lemma SC.pE.eq(h:v.pE w p q)(e:w.c0 a f∘p=w.c0 a f∘q):v.O (f∘p-f∘q) (-a):=Br (by rw[h.ll.c0,h.right.c0,e])
lemma SC.pE.eR(h:v.pE w p q)(e:w.Dy (w.c0 a f)):v.O (f∘p-f∘q) (-a):=Br (by rw[h.ll.c0,h.right.c0];exact h.sJ e)
lemma D4(h:w.Lo x d a):∃(W:Type)(v:SC W)(p q:W->ι),v.pE w p q∧(v.o0 p).Lo (x∘q) d a:=by
 let⟨W,v,p,q,g,m,B,l⟩:=E9 (A:=w.b4) (G:=w.F) (f:=x) (w:=w) h
 let H (j):=(w.M1 ..).1 (B j)
 refine⟨W,v,p,q,⟨g,⟨m,?_,?_,?_⟩,H⟩,l⟩
 ·intro i j
  rw[g.F4,H i,H j]
 ·exact λi=>(g.n i).t (w.cn (H i))
 ·exact λi=>(g.L i).t (w.cl (H i))
lemma dR(h:(w.o0 x).Lo y d a):∃(W:Type)(v:SC W)(p q:W->ι),v.pE w p q∧x∘p=x∘q∧(v.o0 p).Lo (y∘q) d a:=by
 let⟨W,v,p,q,l,m,H,X,Y⟩:∃(W:Type)(v:SC W)(p q:W->ι),v.L0 w p∧v.L0 w q/\(∀j,w.b4 (p j)=w.b4 (q j))∧x∘p=x∘q∧(v.o0 p).Lo (y∘q) d a:=by
  obtain⟨W,v,p,q,gl,g,B,l⟩:=E9 (A:=(w.o0 x).b4) (G:=w.F) (f:=y) (w:=w) h
  have H (j):=Oe.1 (((w.o0 x).M1 _ _).1 (B j))
  refine⟨W,v,p,q,gl,⟨g,?_,?_,?_⟩,λj=>(H j).1,funext (λj=>(H j).2),l⟩
  ·intro i j
   rw[gl.F4,(H i).1,(H j).1]
  ·exact λi=>(gl.n i).t (w.cn (H i).1)
  ·exact λi=>(gl.L i).t (w.cl (H i).1)
 exact⟨W,v,p,q,⟨l,m,H⟩,X,Y⟩
lemma SC.Hi.sbt[AddCommGroup α]{m n:ι->α}(g:w.Dy n) (h:w.Hi (m-n) d a):w.Hi m d a:=by
 refine h.g1 ?_
 let⟨s,S,H⟩:=g
 refine⟨s,S,?_⟩
 intro i p j J e
 let⟨e,g⟩:=Oe.1 e
 rwa[Pi.sub_apply,Pi.sub_apply,H i p j J e,sub_left_inj] at g
@[simp] lemma Ovr(w:SC ι)(x:ι->α):(w.o0 x).c0=w.c0:=rfl
lemma Zv(F:w.O (f-g) b)(A:0<=b+a)(G:w.Dy (w.c0 a g)):w.Hi (w.c0 a f) 0 (2*(b+a)):=(QJ F A).sbt G
lemma SC.O.rk(h:w.O (f-g) (-a)):w.RA (w.c0 a f) (w.c0 a g):=by
 let H:=Zv (h.o0 (w.c0 a g)) (a:=a) (by linarith) (va ..)
 rw[neg_add_cancel,mul_zero] at H
 exact H
lemma SC.O.lnk(h:w.O (f-g) (-a)):w.iK (w.c0 a f) (w.c0 a g):=⟨h.rk,h.f1.rk⟩
lemma dT (h:∀{W}{v:SC W}{p q},v.pE w p q->x∘p=x∘q->v.O (f∘p-f∘q) (-a)):w.RA (w.c0 a f) x:=by
 apply pH
 intro t T
 let⟨W,v,p,q,r,X,l⟩:=dR T
 let H:=(h r X).f1.rk
 rw[r.ll.c0,r.right.c0] at H
 exact l.le (H.uT (DO _ _ λe=>congrArg (w.c0 a f) (Oe.1 e).2))
lemma Hf(w:SC ι) f (A:a<=b):w.RA (w.c0 a f) (w.c0 b f):=dT λh e=>(h.eq e).mono (neg_le_neg A)
lemma QK(w:SC ι) f (A:a<=b):(w.o0 (w.c0 a f)).Hi (w.c0 b f) 0 (2*(-a+b)):=(let c:=w.o0 (w.c0 a f);let d:0<=(-a)+b:=(by linarith);let e:∀{W}{v:SC W}{p q},v.pE c p q->v.O (f∘p-f∘q) (-a):=λh=>h.eR (va ..);by
  apply pH
  intro t T
  let⟨W,v,p,q,r,m⟩:=D4 T
  have F:=Zv ((e r).f1.o0 p) d (by
   change(v.o0 p).Dy (v.c0 b (f∘p))
   rw[r.ll.c0]
   exact DO _ _ λH=>congrArg (c.c0 b f) (Oe.1 H).2)
  change(v.o0 p).Hi (v.c0 b (f∘q)) _ _ at F
  rw[r.right.c0] at F
  exact m.le F)
lemma oZ(h:w.O f 0):w.Hi (w.c0 0 f) 0 0:=by simpa using Ks (a:=0) h (by linarith)
lemma Db(h:w.O f 0)(A:0<=a):w.Hi (w.c0 a f) 0 (2*a):=by simpa[zero_add] using Ks (a:=a) h (by linarith)
abbrev Yo(h:w.RA (w.c0 b f) x)(e:a<=b):=(Hf w _ e).trans h
lemma dA(F:w.RA (w.c0 a f) x)(G:w.RA (w.c0 a g) x):w.RA (w.c0 a (f+g)) x:=by
 refine SC.RA.trans (y:=Wv.jn _ _) (dT ?_) (F.p0 G)
 intro W v p q c h
 let H:=(c.eq (congrArg (λz i=>(z i:DH×DH).1) h:w.c0 a f∘p=w.c0 a f∘q)).add (c.eq (congrArg (λz i=>(z i:DH×DH).2) h:w.c0 a g∘p=w.c0 a g∘q))
 apply H.c1
 exact Eventually.of_forall λi=>by
  simp only[Fa,Pi.add_apply,Pi.sub_apply]
  abel
lemma RX(F:w.RA (w.c0 a f) x):w.RA (w.c0 a (-f)) x:=by
 refine SC.RA.trans (dT ?_) F
 intro W v p q c h
 let H:=(c.eq h).neg
 rw[neg_sub] at H
 apply H.c1
 exact Eventually.of_forall λi=>by simp[sub_eq_add_neg,add_comm]
lemma rD(F:w.RA (w.c0 a f) x)(G:w.RA (w.c0 a g) x):w.RA (w.c0 a (f-g)) x:=by simpa[sub_eq_add_neg] using dA F (RX G)
lemma rU(F:w.RA (w.c0 (a+c) f) x)(G:w.RA (w.c0 (a+b) g) x) (P:w.O f b)(Q:w.O g c):w.RA (w.c0 a (f*g)) x:=by
 refine SC.RA.trans (y:=Wv.jn _ _) (dT ?_) (F.p0 G)
 intro W v p q e h
 let l:=(e.eq (congrArg (λz i=>(z i:DH×DH).1) h:w.c0 (a+c) f∘p=w.c0 (a+c) f∘q)).mul (Q.l0 e.ll)
 let H:=(P.l0 e.right).mul (e.eq (congrArg (λz i=>(z i:DH×DH).2) h:w.c0 (a+b) g∘p=w.c0 (a+b) g∘q))
 rw[show-(a+c)+c=-a by ring] at l
 rw[show b+-(a+b)=-a by ring] at H
 apply(l.add H).c1
 exact Eventually.of_forall λi=>by
  simp only[Fa,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
  ring
abbrev RM(hf:w.RA (w.c0 a f) x)(hg:w.RA (w.c0 a g) x) (fb:w.O f 0)(gc:w.O g 0):=rU (a:=a) (by rwa[add_zero]) (by rwa[add_zero]) fb gc
lemma Uv(F:w.RA (w.c0 a f) x)(P:w.RA (w.c0 a g) x) (Q:w.O f 0)(G:w.I g 0):w.RA (w.c0 a (f/g)) x:=by
 rw[div_eq_mul_inv]
 exact RM F (by
  refine SC.RA.trans (dT ?_) P
  intro W v p q c h
  have H:=(c.eq h).f1.qB (show v.I _ 0 by
   simpa using(G.l0 c.ll).mul (G.l0 c.right))
  apply H.c1
  filter_upwards[(G.l0 c.ll).ne,(G.l0 c.right).ne] with i u J
  change(g (q i)-g (p i))/(g (p i)*g (q i))=(g (p i))⁻¹-(g (q i))⁻¹
  simp[Fa] at u J
  field_simp) Q (by simpa[neg_zero] using G.i2)
lemma SC.Dy.kn(h:w.Dy f)(a:Real)(x:ι->α):w.RA (w.c0 a f) x:=((h.c0 a).o0 x).rk
abbrev rY(h:w.RA (w.c0 a f) x)(g':w.O (f-g) (-a)):=g'.f1.rk.trans h
def SC.p0(w:SC ι)(a:Real)(f g:ι->Complex):=Wv.jn (w.c0 a f) (w.c0 a g)
lemma SC.L0.p0(gl:v.L0 w p) a f g:v.p0 a (f∘p) (g∘p)=w.p0 a f g∘p:=by rw[SC.p0,gl.c0,gl.c0];rfl
abbrev SC.pE.p9(e:v.pE w p q)(h:w.p0 a f g∘p=w.p0 a f g∘q):=show _∧_ from⟨e.eq (funext λi=>congrArg Pf (congrFun h i)),e.eq (funext λi=>congrArg Ps (congrFun h i))⟩
lemma pQ(w:SC ι) f g (h:a<=b):w.RA (w.p0 a f g) (w.p0 b f g):=((Hf _ f h).S8 _).p0 ((Hf _ g h).C8 _)
lemma UW(F:w.O f 0)(G:w.O g 0)(A:0<=a):w.Hi (w.p0 a f g) 0 (4*a):=by
 simpa[SC.p0,zero_add,show 2*a+2*a=4*a by ring] using (Db F A).p0 (Db G A)
lemma UX(w:SC ι) f g(A:a<=b):(w.o0 (w.p0 a f g)).Hi (w.p0 b f g) 0 (4*(b-a)):=by
 let H:=((QK w f A).C6 (LR _ _ _)).p0 ((QK w g A).C6 (rR _ _ _))
 rw[zero_add,show 2*(-a+b)+2*(-a+b)=4*(b-a) by ring] at H
 exact H
end
end
end NY.Wv
end
section
open Finset Filter
open scoped Classical ComplexConjugate Topology
namespace NY.DG
section
abbrev P1:=Complex×Complex
def Gn P:=∀S⊆P,2<#S->∀a b c:Complex,(∀z∈S,a*z+b*conj z+c=0)-> a=0∧b=0∧c=0
def rE(P:Finset Complex):=∀x:Complex,∀r:Real,#(P.filter (λy=>‖y-x‖=r))<=3
structure MG where
 a:Complex
 b:Complex
 c:Complex deriving DecidableEq
instance:CoeFun MG (λ_=>Complex->Complex):=⟨λf z=>f.a*z+f.b*conj z+f.c⟩
namespace MG
def g2(f:MG)(P:Finset Complex):=P.filter (λz=>f z∈P)
def aH(f:MG)(P:Finset Complex)(o:P1):=P.filter (λz=>f z∈P∧‖f z-o.2‖=‖z-o.1‖)
lemma GH(f:MG) P:f.g2 P⊆P:=Ff ..
lemma Qb(f:MG) P o:f.aH P o⊆f.g2 P:=by
 intro z Z
 obtain⟨h,H,-⟩:=Fm.1 Z
 exact Fm.2 ⟨h,H⟩
end MG
def c7(P:_) m(x:P1):=∃(f:MG)(o:P1),m<#(f.aH P o)∧f x.1=x.2
def eX(P:Finset Complex) m:=(P×ˢ P).filter (c7 P m)
def eu(x y:P1):=‖x.1-y.1‖=‖x.2-y.2‖
variable{P:Finset Complex}
end
end NY.DG
end
section
open Finset Matrix
open scoped Classical ComplexConjugate
namespace NY.DG.JC
section
abbrev V:=Fin 3->Complex
abbrev M:=Matrix (Fin 3) (Fin 3) Complex
def p3(z:Complex):V:=![z,conj z,1]
def vn(Q:M) z:=p3 z ⬝ᵥ Q*ᵥ p3 z=0
def p5 (F Q : M) : M := Fᵀ * Q * F
lemma uy{Q} (h : Q.IsSymm) F :
    (p5 F Q).IsSymm := by
  show (p5 F Q)ᵀ = p5 F Q
  rw [p5, transpose_mul, transpose_mul, transpose_transpose, h.eq, MC]
lemma Pv F Q(v w:V):v ⬝ᵥ (p5 F Q)*ᵥ w=F*ᵥ v ⬝ᵥ Q*ᵥ F*ᵥ w:=by rw[p5,←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
lemma HQ F Q:(p5 F Q).det=F.det^2*Q.det:=by
 rw[p5,det_mul,det_mul,det_transpose]
 ring
variable{P S:Finset Complex}
lemma iZ(h:Gn P)(s:S⊆P)(c:2<#S) (u:V)(U:∀z∈S,u ⬝ᵥ p3 z=0):u=0:=by
 let⟨H,a,b⟩:=h S s c (u 0) (u 1) (u 2) (λz Z=>by simpa[dotProduct,p3,Fv,add_assoc] using U z Z)
 funext i
 fin_cases i
 ·exact H
 ·exact a
 ·exact b
lemma f9(h:Gn P)(hs:S⊆P)(C:2<#S):∃(F:M)(x:Fin 3->Complex),IsUnit F.det∧(∀i,x i∈S)∧∀i j,F j i=p3 (x i) j:=by
 let⟨x,y,z,X,c,d,Y,Z,H⟩:=fw.1 C
 let u:=![x,y,z]
 let F:=Matrix.of λj i=>p3 (u i) j
 refine⟨F,u,?_,?_,λi j=>rfl⟩
 ·rw[←isUnit_iff_isUnit_det,←vecMul_injective_iff_isUnit]
  intro a b B
  change a ᵥ*F=b ᵥ*F at B
  have A (i:Fin 3):(a-b) ⬝ᵥ p3 (u i)=0:=congrFun (show(a-b) ᵥ*F=0 by rw[sub_vecMul,B,sub_self]) i
  apply sub_eq_zero.1
  apply iZ h (S:={x,y,z})
  ·grind
  ·simp[Y,Z,H]
  ·intro p q
   simp only[fN,fG] at q
   rcases q with rfl|rfl|rfl
   ·exact A 0
   ·exact A 1
   ·exact A 2
 ·intro i
  fin_cases i
  ·exact X
  ·exact c
  ·exact d
lemma Uj{Q F:M}{x:Fin 3->Complex}(v:∀z∈S,vn Q z) (h:∀i,x i∈S)(p:∀i j,F j i=p3 (x i) j)(i:Fin 3):p5 F Q i i=0:=by
 have e:F*ᵥ Pi.single i 1=p3 (x i):=by
  funext j
  simp[mulVec,p]
 have H:=Pv F Q (Pi.single i 1) (Pi.single i 1)
 rw[e,show p3 (x i) ⬝ᵥ Q*ᵥ p3 (x i)=0 from v _ (h i)] at H
 simpa[mulVec] using H
lemma jX{A:M}(s:A.IsSymm)(z:∀i,A i i=0):A.det=2*A 0 1*A 0 2*A 1 2:=by
 rw[det_fin_three,z,z,z,s.apply 0 1,s.apply 0 2,s.apply 1 2]
 ring
lemma f6{A:M}(s:A.IsSymm)(z:∀i,A i i=0) (d:A.det=0):∃(u v:V),∀w:V,w ⬝ᵥ A*ᵥ w=(u ⬝ᵥ w)*(v ⬝ᵥ w):=by
 rw[jX s z] at d
 rcases mul_eq_zero.1 d with h|h
 ·rcases mul_eq_zero.1 h with h|h
  ·refine⟨![0,0,2],![A 0 2,A 1 2,0],?_⟩
   intro w
   simp[mulVec,dotProduct,Fv,z,s.apply 0 1,s.apply 0 2,s.apply 1 2,((mul_eq_zero.1 h).rl (by simp))]
   ring
  ·refine⟨![0,2,0],![A 0 1,0,A 1 2],?_⟩
   intro w
   simp[mulVec,dotProduct,Fv,z,s.apply 0 1,s.apply 0 2,s.apply 1 2,h]
   ring
 ·refine⟨![2,0,0],![0,A 0 1,A 0 2],?_⟩
  intro w
  simp[mulVec,dotProduct,Fv,z,s.apply 0 1,s.apply 0 2,s.apply 1 2,h]
  ring
lemma qz{Q:M}(s:Q.IsSymm)(z:∀v:V,v ⬝ᵥ Q*ᵥ v=0):Q=0:=by
 ext i j
 let p:=z (Pi.single i 1+Pi.single j 1)
 rw[mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,z _,z _] at p
 simp[s.apply i j] at p
 change Q i j=0
 exact p
lemma nln(h:Gn P)(p:S⊆P)(hc:4<#S) (u v:V)(U:∀z∈S,(u ⬝ᵥ p3 z)*(v ⬝ᵥ p3 z)=0):u=0∨v=0:=by
 let g:=λz=>u ⬝ᵥ p3 z=0
 let d:=FA (s:=S) g
 by_cases a:2<#(S.filter g)
 ·exact Or.inl (iZ h ((Ff ..).t p) a u (λz Z=>(Fm.1 Z).2))
 ·right
  have H:2<#(S.filter (λz=>¬g z)):=by omega
  apply iZ h ((Ff _ _).t p) H
  intro z Z
  let⟨a,b⟩:=Fm.1 Z
  exact(mul_eq_zero.1 (U z a)).rl b
lemma n7(h:Gn P)(j:S⊆P)(l:4<#S){Q:M} (q:Q.IsSymm)(J:∀z∈S,vn Q z)(n:Q≠0):Q.det≠0:=by
 obtain⟨F,x,T,X,t⟩:=f9 h j (by omega)
 intro d
 obtain⟨u,v,H⟩:=f6 (uy q F) (Uj J X t) (by rw[HQ,d,mul_zero])
 have e (w:V):w ⬝ᵥ Q*ᵥ w=((u ᵥ*F⁻¹) ⬝ᵥ w)*((v ᵥ*F⁻¹) ⬝ᵥ w):=by
  have a:=H (F⁻¹*ᵥ w)
  rw[Pv,mulVec_mulVec,mul_nonsing_inv F T,one_mulVec,dotProduct_mulVec u,dotProduct_mulVec v] at a
  exact a
 have Z:=nln h j l _ _ (λz Z=>by rw[←e];exact J z Z)
 apply n
 apply qz q
 intro w
 rw[e]
 rcases Z with h|h<;>simp[h]
lemma oZa(h:Gn P)(s:S⊆P)(c:4<#S) {F:M}{x:Fin 3->Complex}(f:IsUnit F.det)(X:∀i,x i∈S) (p:∀i j,F j i=p3 (x i) j){Q:M}(q:Q.IsSymm) (v:∀z∈S,vn Q z)(n:Q≠0):p5 F Q 0 1≠0:=by
 have d:(p5 F Q).det≠0:=by
  rw[HQ]
  exact mul_ne_zero (pow_ne_zero _ f.ne_zero) (n7 h s c q v n)
 intro e
 apply d
 rw[jX (uy q F) (Uj v X p),e]
 ring
lemma Wa(h:Gn P)(j:S⊆P)(u:4<#S) {Q R:M}(q:Q.IsSymm)(r:R.IsSymm) (J:∀z∈S,vn Q z)(l:∀z∈S,vn R z)(n:Q≠0):∃c:Complex,R=c•Q:=by
 obtain⟨F,x,T,X,t⟩:=f9 h j (by omega)
 have e:=oZa h j u T X t q J n
 let c:=p5 F R 0 1/p5 F Q 0 1
 refine⟨c,sub_eq_zero.1 ?_⟩
 have Z (z)(A:z∈S):vn (R-c•Q) z:=by
  have a:=J z A
  unfold vn at*
  rw[sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,a,(l z A),smul_zero,sub_zero]
 by_contra H
 apply oZa h j u T X t (r.sub (q.smul c)) Z H
 have s:p5 F (R-c•Q)=p5 F R-c•p5 F Q:=by
  rw[p5,p5,p5,mul_sub,MT,sub_mul,tx]
 rw[s,Matrix.sub_apply,Ms,smul_eq_mul,show c=_ from rfl,div_mul_cancel₀ _ e,sub_self]
end
end NY.DG.JC
end
section
open Finset Filter
open scoped Classical ComplexConjugate Topology
namespace NY.DG
section
abbrev U:Filter Nat:=↑(Ultrafilter.of (FT:Filter Nat))
lemma uJ:U<=FT:=Ultrafilter.of_le _
lemma UN{p:Nat->Prop}:(¬∀ᶠ n in U,p n)↔∀ᶠ n in U,¬p n:=by
 rw[Filter.not_eventually]
 exact Ultrafilter.frequently_iff_eventually
lemma Uw{p q:Nat->Prop}:(∀ᶠ n in U,p n∨q n)↔(∀ᶠ n in U,p n)∨∀ᶠ n in U,q n:=Ultrafilter.eventually_or
lemma US(p:Nat->Prop):(∀ᶠ n in U,p n)∨∀ᶠ n in U,¬p n:=Uw.1 (Eventually.of_forall λ_=>em _)
lemma uh{α:Type*}[Nonempty α]{R:Nat->α->Prop} (h:∀ᶠ n in U,∃x,R n x):∃f:Nat->α,∀ᶠ n in U,R n (f n):=⟨λn=>Classical.epsilon (R n),h.m λ_ e=>Classical.epsilon_spec e⟩
abbrev Ua{α:Type*}[Nonempty α]{R:Nat->α->Prop} (h:∀f:Nat->α,∀ᶠ n in U,R n (f n)):=by
 by_contra H
 let⟨f,T⟩:=uh (R:=λn x=>¬R n x) ((UN.1 H).m (λ_ e=>not_forall.1 e))
 exact(UN.2 T) (h f)
variable{a b d e:Nat->Nat}
end
section
variable{P S:Nat->Finset Complex}
lemma uX{z:Complex}(h:‖z‖=1):z*conj z=1:=by rw[Cm,Cn,h,one_pow,Cf]
end
section
namespace MG
def sZa(f:MG):Prop:=(f.b=0∧‖f.a‖=1)∨(f.a=0∧‖f.b‖=1)
def xD(f:MG):=f.a≠0∧f.b≠0
def Zg(f:MG)(P:Finset Complex)(o:P1):=(f.aH P o).image f
lemma Ta(f:MG) P o:f.Zg P o⊆P:=by
 intro y Y
 obtain⟨x,h,rfl⟩:=Fi.1 Y
 exact(Fm.1 h).2.1
end MG
variable{P S:Nat->Finset Complex}{f:Nat->MG}{o:Nat->P1}
end
end NY.DG
end
section
open Finset Matrix
open scoped Classical ComplexConjugate
namespace NY.DG.JC
def l9(f:MG):M:=!![f.a,f.b,f.c;conj f.b,conj f.a,conj f.c;0,0,1]
def Be(z:Complex):M:=!![0,1,-conj z;1,0,-z;-conj z,-z,2*z*conj z]
def jC(f:MG):=f.a*conj f.a-f.b*conj f.b
def s5(f:MG):=f.a*conj f.a+f.b*conj f.b
def s8(f:MG)(o:P1):M:=p5 (l9 f) (Be o.2)-Be o.1
def t6(f:MG)(o:P1):M:=p5 (l9 f).adjugate (Be o.1)-(jC f^2)•Be o.2
lemma L9 f z:l9 f*ᵥ p3 z=p3 (f z):=by
 funext i
 fin_cases i<;>simp[mulVec,dotProduct,p3,l9,Fv]<;>ring
lemma wQ f:(l9 f).det=jC f:=by simp[det_fin_three,l9,jC]
lemma qj f:conj (jC f)=jC f:=by
 simp[jC,map_sub,map_mul]
 ring
lemma jN{P}(h:Gn P){f}(j:f.xD)
{o}(u:2<#(f.Zg P o)):jC f≠0:=by
 intro d
 apply j.2
 let e:=h _ (f.Ta P o) u (conj f.a) (-f.b) (f.b*conj f.c-conj f.a*f.c) (by
   intro z Z
   obtain⟨x,_,rfl⟩:=Fi.1 Z
   simp only[map_add,map_mul,starRingEnd_self_apply]
   unfold jC at d
   linear_combination x*d)
 exact neg_eq_zero.1 e.2.1
lemma Xv z w:p3 w ⬝ᵥ Be z*ᵥ p3 w=2*(‖w-z‖:Complex)^2:=by
 let h:(w-z)*conj (w-z)=(‖w-z‖:Complex)^2:=by
  rw[Cm,Cn,Cw]
 simp[p3,Be,mulVec,dotProduct,Fv]
 grind
lemma Ay z : (Be z).IsSymm := by
  show (Be z)ᵀ = Be z
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
lemma oy f o:(s8 f o).IsSymm:=(uy (Ay _) _).sub (Ay _)
lemma gy f o:(t6 f o).IsSymm:=(uy (Ay _) _).sub ((Ay _).smul _)
lemma pg f o:p5 (l9 f) (t6 f o)=-(jC f^2)•s8 f o:=by
 let a (F Q:M):p5 F _=F.det^2•Q:=by
  let e:p5 F (p5 F.adjugate Q)=p5 (F.adjugate*F) Q:=by
   simp only[p5,transpose_mul,MC]
  rw[e,adjugate_mul,p5,transpose_smul,transpose_one,tx,MT,Matrix.one_mul,Matrix.mul_one,smul_smul,sq]
 let s (F Q R:M)(c:Complex):p5 F (Q-c•R)=p5 F Q-c•p5 F R:=by
  rw[p5,p5,p5,mul_sub,MT,sub_mul,tx]
 rw[t6,s,a,wQ,s8,neg_smul,smul_sub,neg_sub]
lemma uv{f}{P}{o}{z} (h:z∈f.aH P o):vn (s8 f o) z:=by rw[vn,s8,sub_mulVec,dotProduct_sub,Pv,L9,Xv,Xv,(Fm.1 h).2.2,sub_self]
lemma Yv{f}{P}{o}{z} (Z:z∈f.Zg P o):vn (t6 f o) z:=by
 obtain⟨x,X,rfl⟩:=Fi.1 Z
 unfold vn at*
 rw[←L9,←Pv,pg,smul_mulVec,dotProduct_smul,(uv X),smul_zero]
lemma Ju f o:s8 f o 0 0=2*f.a*conj f.b:=by
 simp[s8,p5,l9,Be,MM,Fv]
 ring
lemma VJ f o:s8 f o 1 1=2*f.b*conj f.a:=by
 simp[s8,p5,l9,Be,MM,Fv]
 ring
lemma Ku f o:s8 f o 0 1=s5 f-1:=by
 simp[s8,p5,l9,Be,s5,MM,Fv]
 ring
lemma tK f o:t6 f o 1 1=-2*f.a*f.b:=by
 simp[t6,p5,l9,Be,adjugate_fin_three_of,MM,Fv]
 ring
lemma VP f o:t6 f o 0 1=s5 f-jC f^2:=by
 simp[t6,p5,l9,Be,adjugate_fin_three_of,s5,MM,Fv]
 ring
lemma uR f o:s8 f o 0 0*s8 f o 1 1=s5 f^2-jC f^2:=by
 rw[Ju,VJ,s5,jC]
 ring
lemma TX f o:t6 f o 0 0*t6 f o 1 1=s5 f^2-jC f^2:=by
 rw[(λf o=>(by
  simp[t6,p5,l9,Be,adjugate_fin_three_of,MM,Fv]
  ring:t6 f o 0 0=-2*conj f.a*conj f.b)),tK,s5,jC]
 ring
lemma Uo{f}(F:f.xD):s5 f^2-jC f^2≠0:=by
 rw[←uR f (0,0),Ju,VJ]
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp) F.1) ((map_ne_zero _).2 F.2)) (mul_ne_zero (mul_ne_zero (by simp) F.2) ((map_ne_zero _).2 F.1))
lemma Oo{f}(F:f.xD) o:s8 f o≠0:=by
 intro h
 apply Uo F
 rw[←uR f o,h]
 simp
lemma DE{f}(d:jC f≠0) o:(t6 f o).det=-(jC f^4)*(s8 f o).det:=by
 let e:=congrArg Matrix.det (pg f o)
 rw[HQ,wQ,det_smul,Fy] at e
 apply mul_left_cancel₀ (pow_ne_zero 2 d)
 linear_combination e
section
theorem cpl{a b d e:Complex}(A:a≠0) (D:d≠0)(r:conj d=d)(j:conj e=e) (u:b^2=a^2)(q:b^3*d^4=a^3*e^4):b=a∧e^2=d^2:=by
 obtain⟨x,X⟩:=CP.1 r
 obtain⟨y,Y⟩:=CP.1 j
 rw[X,Y] at q⊢
 rw[X] at D
 have n:x≠0:=by exact_mod_cast D
 rcases sq_eq_sq_iff_eq_or_eq_neg.1 u with h|h
 ·rw[h] at q
  have T:=mul_left_cancel₀ (pow_ne_zero _ A) q
  have t:x^4=y^4:=by exact_mod_cast T
  refine⟨h,?_⟩
  have r:(x^2)^2=(y^2)^2:=by simpa[←pow_mul] using t
  have j:=(sq_eq_sq₀ (sq_nonneg x) (sq_nonneg y)).1 r
  exact_mod_cast j.s
 ·rw[h] at q
  have T:(x:Complex)^4=-(y:Complex)^4:=by
   apply mul_left_cancel₀ (pow_ne_zero 3 A)
   linear_combination-q
  have t:x^4=-y^4:=by exact_mod_cast T
  have H:0<x^4:=by positivity
  linarith[show 0<=y^4 by positivity]
theorem N1{a x y D:Complex}(A:a≠0)(n:x^2-D≠0) (p:y^2-D=a^2*(x^2-D))(u:y-1=a*(x-1)) (v:y-D=a*(x-D)):a=1:=by
 have h:(a-1)*(D-1)=0:=by linear_combination v-u
 rcases mul_eq_zero.1 h with h|h
 ·exact sub_eq_zero.1 h
 ·have e:=sub_eq_zero.1 h
  subst D
  have X:x-1≠0:=by
   intro X
   apply n
   rw[sub_eq_zero.1 X]
   norm_num
  apply sub_eq_zero.1
  apply mul_left_cancel₀ (mul_ne_zero A X)
  linear_combination ((y+1+a*(x-1))*u-p)/2
structure SY(P:Finset Complex)(f g:MG)(o p:P1):Prop where
 ll:f.xD
 right:g.xD
 dom:4<#(f.aH P o∩g.aH P p) ran:4<#(f.Zg P o∩g.Zg P p)
variable{P:Finset Complex}{f g:MG}{o p:P1}
abbrev SY.jl(r:SY P f g o p)(h:Gn P):=jN h r.ll (o:=o) (lt_of_lt_of_le (lt_trans (by decide:2<4) r.ran) (Fc FL))
lemma SY.n4(r:SY P f g o p)(h:Gn P):s8 g p=s8 f o∧t6 g p=t6 f o∧jC g^2=jC f^2:=by
 let S:f.aH P o∩g.aH P p⊆P:=FL.t ((f.Qb P o).t (f.GH P))
 let T:f.Zg P o∩g.Zg P p⊆P:=FL.t (f.Ta P o)
 let e:=jN h r.right (o:=p) (lt_of_lt_of_le (lt_trans (by decide:2<4) r.ran) (Fc fR))
 let J:=λz (Z:z∈f.aH P o∩g.aH P p)=>uv (fi.1 Z).1
 let n:=n7 h S r.dom (oy f o) J (Oo r.ll o)
 let K:t6 f o≠0:=by
  let K:(t6 f o).det≠0:=by
   rw[DE (r.jl h)]
   exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (r.jl h))) n
  intro H
  rw[H,det_zero] at K
  exact K rfl
 let⟨a,A⟩:=Wa h S r.dom (oy f o) (oy g p) J (λz Z=>uv (fi.1 Z).2) (Oo r.ll o)
 let⟨b,B⟩:=Wa h T r.ran (gy f o) (gy g p) (λz Z=>Yv (fi.1 Z).1) (λz Z=>Yv (fi.1 Z).2) K
 let c:=r.ll;let i:=r.jl h;let k:=n;let l:=A;let s:=B;have A:a≠0:=by
  intro n
  rw[n,zero_smul] at l
  exact Oo r.right p l
 have L:s5 g^2-jC g^2=a^2*(s5 f^2-jC f^2):=by
  rw[←uR g p,←uR f o,l,Ms,Ms,smul_eq_mul,smul_eq_mul]
  ring
 have m:b^2=a^2:=by
  apply mul_right_cancel₀ (Uo c)
  rw[←L,←TX g p,←TX f o,s,Ms,Ms,smul_eq_mul,smul_eq_mul]
  ring
 have t:=DE e p
 rw[s,l,det_smul,det_smul,Fy,DE i] at t
 have h:b^3*jC f^4=a^3*jC g^4:=by
  apply mul_right_cancel₀ k
  linear_combination-t
 obtain⟨rfl,j⟩:=cpl A i (qj f) (qj g) m h
 have K:s5 g-1=b*(s5 f-1):=by
  rw[←Ku g p,←Ku f o,l,Ms,smul_eq_mul]
 have J:s5 g-jC g^2=b*(s5 f-jC f^2):=by
  rw[←VP g p,←VP f o,s,Ms,smul_eq_mul]
 rw[j] at L J
 have B:=N1 A (Uo c) L K J
 rw[B,one_smul] at l s
 exact⟨l,s,j⟩
lemma Npr(h:Gn P){S:Finset Complex}(j:S⊆P)(u:2<#S) (Q:M)(q:Q.IsSymm)(n:Q.det≠0)(v:V)(J:v 2=0) (k:∀z∈S,(p3 z+v) ⬝ᵥ Q*ᵥ (p3 z+v)=p3 z ⬝ᵥ Q*ᵥ p3 z):v=0:=by
 let w:=Q*ᵥ v
 have T (z)(Z:z∈S):2*(w ⬝ᵥ p3 z)+(w ⬝ᵥ v)=0:=by
  have H:=k z Z
  rw[mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_mulVec v,←mulVec_transpose,q.eq,dotProduct_comm (p3 z) (Q*ᵥ v),dotProduct_comm v _] at H
  unfold w
  linear_combination H
 have A:=h _ j u (2*w 0) (2*w 1) (2*w 2+w ⬝ᵥ v) (by
  intro z Z
  have H:=T z Z
  simp[dotProduct,p3,Fv] at H⊢
  linear_combination H)
 obtain⟨a,b,c⟩:=A
 have d:=(mul_eq_zero.1 a).rl (by simp)
 have e:=(mul_eq_zero.1 b).rl (by simp)
 apply(mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det Q).2 (isUnit_iff_ne_zero.2 n)))
 rw[mulVec_zero]
 show w=0
 funext i
 fin_cases i
 ·exact d
 ·exact e
 ·exact(by simpa[dotProduct,Fv,d,e,J] using c)
lemma SY.eq(r:SY P f g o p)(h:Gn P)(A:g.a=f.a):g=f:=by
 let⟨t,H,j⟩:=r.n4 h
 have B:=by
  have X:-2*g.a*g.b=-2*f.a*f.b:=by rw[←tK f o,←tK g p,H]
  rw[A] at X
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) r.ll.1) X
 have d:(t6 f o).det≠0:=by
  rw[DE (r.jl h)]
  apply mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (r.jl h)))
  apply n7 h ((f.Qb P o).t (f.GH P)) (lt_of_lt_of_le r.dom (Fc FL)) (oy f o) (λ_ Z=>uv Z) (Oo r.ll o)
 let v:V:=![g.c-f.c,conj g.c-conj f.c,0]
 have Z:v=0:=by
  apply Npr h (f.Ta P o) (lt_of_lt_of_le (lt_trans (by decide:2<4) r.ran) (Fc FL)) (t6 f o) (gy f o) d v rfl
  intro z Z
  obtain⟨x,_,rfl⟩:=Fi.1 Z
  have T:p3 (f x)+v=p3 (g x):=by
   funext i
   fin_cases i<;>simp[p3,v,A,B]
  rw[T,←L9 g,←L9 f,←Pv,←Pv,←H,pg,H,pg,t,j]
 have e:=sub_eq_zero.1 (congrFun Z 0)
 cases f
 cases g
 simp_all only
end
end NY.DG.JC
end
section
open Finset Filter
open scoped Classical ComplexConjugate Topology
namespace NY.DG
section
variable{T S P:Finset Complex}{a b:Complex}
lemma OG(p:rE P)(j:S⊆P)(n:3<#S) (r c e:Complex)(i:conj r=r) (f:∀z∈S,r*z*conj z+c*z+conj c*conj z+e=0):r=0:=by
 by_contra h
 let u:=-conj c/r
 have T:r*u=-conj c:=mul_div_cancel₀ _ h
 have d:r*conj u=-c:=by
  simpa only[map_mul,map_neg,starRingEnd_self_apply,i] using congrArg (conj:Complex->Complex) T
 have t:∀z∈S,r*((z-u)*conj (z-u))=r*u*conj u-e:=by
  intro z Z
  rw[map_sub]
  linear_combination f z Z-conj z*T-z*d
 obtain⟨x,X⟩:=fC.1 (by omega:0<S.card)
 have g:S⊆P.filter (λz=>‖z-u‖=‖x-u‖):=by
  intro z Z
  refine Fm.2 ⟨j Z,?_⟩
  have heq:=mul_left_cancel₀ h ((t z Z).t (t x X).s)
  rw[Cm,Cm,CJ,Cn,Cn] at heq
  exact(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 heq
 exact n.ng ((Fc g).t (p _ _))
lemma MG.gX(f:MG)(p:rE P)(o:P1) (n:3<#(f.aH P o)):f.sZa∨f.xD:=by
 by_cases m:f.xD
 ·exact Or.inr m
 left
 let A:=f.a
 let B:=f.b
 let C:=f.c-o.2
 have g:A*conj B=0:=by
  by_cases h:f.a=0
  ·simp[A,h]
  simp[B,by_contra (λd=>m ⟨h,d⟩)]
 have d:B*conj A=0:=by
  simpa[mul_comm] using congrArg (conj:Complex->Complex) g
 have r:A*conj A+B*conj B-1=0:=by
  apply OG p (S:=f.aH P o) (Ff _ _) n _ (A*conj C+C*conj B+conj o.1) (C*conj C-o.1*conj o.1)
  ·simp[mul_comm]
  intro z Z
  have H:‖A*z+B*conj z+C‖=‖z-o.1‖:=by
   change ‖f.a*z+f.b*conj z+(f.c-o.2)‖=_
   rw[←add_sub_assoc]
   exact(Fm.1 Z).2.2
  have i:(A*z+B*conj z+C)*conj (A*z+B*conj z+C)=(z-o.1)*conj (z-o.1):=by
   rw[Cm,Cm,Cn,Cn,H]
  simp only[map_add,map_sub,map_mul,starRingEnd_self_apply] at i⊢
  linear_combination i-z^2*g-(conj z)^2*d
 have u (z:Complex)(h:z*conj z=1):‖z‖=1:=by
  rw[Cm,←Cf,CJ,Cn] at h
  nlinarith[norm_nonneg z]
 by_cases h:A=0
 ·exact Or.inr ⟨h,u B (by simpa[h,sub_eq_zero] using r)⟩
 have e:B=0:=by simpa using(mul_eq_zero.1 g).rl h
 exact Or.inl ⟨e,u A (by simpa[e,sub_eq_zero] using r)⟩
end
section
instance:Inhabited MG:=⟨⟨0,0,0⟩⟩
def xP(P:Finset Complex) m:=(P×ˢ P).filter (λx=>∃f:MG,∃o:P1,f.xD∧m<#(f.aH P o)∧f x.1=x.2)
variable{P:Nat->Finset Complex}{m:Nat->Nat}{c:Real}
end
end NY.DG
end
section
open Finset Matrix
open scoped Classical ComplexConjugate
namespace NY.DG.JC
lemma YO{α β:Type*}[DecidableEq β]{S:Finset α}{U:Finset β} (B:α->Finset β)(s:∀i∈S,B i⊆U) {A K:Nat}(h:∀i∈S,#U<=A*#(B i)) (k:∀x∈U,#(S.filter (λi=>x∈B i))<=K) (n:0<#U):#S<=A*K:=by
 apply le_of_mul_le_mul_right _ n
 calc _=∑ _∈S,#U:=by simp
  _<=∑i∈S,A*#(B i):=Fs h
  _=A*∑x∈U,#(S.filter _):=by
   rw[←fm]
   congr 1
   have e:∀i∈S,#(B i)=#(U.filter (λx=>x∈B i)):=by
    intro i H
    congr 1
    rw[fQ,inter_eq_right.2 (s i H)]
   rw[fc rfl e]
   simp only[fF]
   rw[fT]
  _<=A*∑ _∈U,K:=Nm _ (Fs k)
  _=_:=by simp;ring
lemma Vi{n m k r}(M:2*r<=m)(h:n<=k*m):n.choose r<=((2*k)^r*r.factorial)*m.choose r:=by
 calc _<=n^r:=Nat.choose_le_pow _ _
  _<=((2*k)*(m+1-r))^r:=Np (by
   refine h.t ?_
   calc k*m<=k*(2*(m+1-r)):=Nm _ (by omega)
    _=_:=by ring) _
  _<=(2*k)^r*m.descFactorial r:=by
   rw[mul_pow]
   exact Nm _ (Nat.pow_sub_le_descFactorial ..)
  _=_:=by rw[Nat.descFactorial_eq_factorial_mul_choose,mul_assoc]
lemma wq{α:Type*}{S:Finset α}(z:α->Complex) (h:∀i∈S,∀j∈S,(z i)^2=(z j)^2):#(S.image z)<=2:=by
 rcases S.eN with H| ⟨i,hi⟩
 ·simp[H]
 have s:S.image z⊆{z i,-z i}:=by
  grind
 exact(Fc s).t (by simpa using cL (z i) {-z i})
lemma WJ{P:Finset Complex}(h:Gn P) {F:Finset MG}(o:MG->P1) (j:∀f∈F,∀g∈F,SY P f g (o f) (o g)):#F<=4:=by
 have D:=wq (S:=F) jC λf hf g hg=>((j g hg f hf).n4 h).2.2
 suffices b:#F<=2*#(F.image jC) by omega
 apply cM
 intro d _
 let T:=F.filter λf=>jC f=d
 have H (f)(hf:f∈T):=Fm.1 hf
 have s:=λf hf g hg e=>(j g (H g hg).1 f (H f hf).1).eq h e
 change #T<=2
 rw[←cI s]
 apply wq
 intro f hf g hg
 let a:=o g;let c:=o f;let i:=(j g (H g hg).1 f (H f hf).1);let k:=(H f hf).2.t (H g hg).2.s;obtain⟨j,t,_⟩:=i.n4 h
 have e:s5 f-1=s5 g-1:=by rw[←Ku g a,←Ku f c,j]
 have B:f.b*conj f.b=g.b*conj g.b:=by
  unfold s5 at e
  unfold jC at k
  linear_combination (e-k)/2
 have x:2*f.a*conj f.b=2*g.a*conj g.b:=by rw[←Ju g a,←Ju f c,j]
 have y:-2*f.a*f.b=-2*g.a*g.b:=by rw[←tK g a,←tK f c,t]
 apply mul_right_cancel₀ (mul_ne_zero i.ll.2 ((map_ne_zero (conj:Complex→+*Complex)).2 i.ll.2))
 calc _=-(2*f.a*conj f.b)*(-2*f.a*f.b)/4:=by rw[←B];ring
  _=_:=by rw[x,y];ring
def xd k:=((2*(k*3))^5*ct 5)^2*4
end NY.DG.JC
end
section
open Finset
open scoped Classical ComplexConjugate
namespace NY.SK
open NY.DG NY.DG.JC
lemma mps{P}(n:Gn P)(C:rE P){m k:Nat}
  (M:30<=m)(K:#P<=k*m){F:Finset MG}
  (w:∀f∈F,∃o,f.xD∧m<#(f.aH P o)):#F<=xd k:=by
 rcases F.eN with h | ⟨g,E⟩
 ·simp[h]
 choose! o O using w
 let A (f:MG):=f.aH P (o f)
 let B (f:MG):=f.Zg P (o f)
 have p (f):A f⊆P:=(f.Qb P (o f)).t (f.GH P)
 have s (f):B f⊆P:=f.Ta P (o f)
 have i (f)(L:f∈F):m<#(A f):=(O f L).2
 have y (f)(L:f∈F):m<3*#(B f):=(i f L).te (let z:=o f;by
   apply cM
   intro y _
   refine(Fc ?_).t (C z.1 ‖y-z.2‖)
   intro x X
   obtain⟨m,rfl⟩:=Fm.1 X
   obtain⟨Y,-,e⟩:=Fm.1 m
   exact Fm.2 ⟨Y,e.s⟩)
 have q:5<=#P:=by
  have:=(i g E).te (Fc (p g))
  omega
 let S (f:MG):=(A f).powersetCard 5×ˢ (B f).powersetCard 5
 let U:=P.powersetCard 5×ˢ P.powersetCard 5
 apply YO (U:=U) S
 ·intro f _
  exact fp (iw (p f)) (iw (s f))
 ·intro f L
  have l:=i f L
  have r:=y f L
  have J (d:Nat)(D:m<3*d):P.card.choose 5<=((2*(k*3))^5*ct 5)*d.choose 5:=by
   apply Vi (by omega)
   rw[mul_assoc]
   exact K.t (Nm _ D.le)
  simp only[U,S,FC,pC]
  simpa only[sq,mul_mul_mul_comm] using NM (J #(A f) (by omega))
   (J #(B f) r)
 ·intro x j
  obtain⟨h,l⟩:=Fp.1 j
  have u:=(Fw.1 h).2
  have v:=(Fw.1 l).2
  apply WJ n o
  intro f L t T
  obtain⟨L,X⟩:=Fm.1 L
  obtain⟨T,e⟩:=Fm.1 T
  obtain⟨a,b⟩:=Fp.1 X
  obtain⟨H,c⟩:=Fp.1 e
  refine⟨(O f L).1,(O t T).1,?_,?_⟩
  ·exact lt_of_lt_of_le (by omega)
    (Fc (subset_inter (Fw.1 a).1 (Fw.1 H).1))
  ·exact lt_of_lt_of_le (by omega)
    (Fc (subset_inter (Fw.1 b).1 (Fw.1 c).1))
 ·rw[show U=_ from rfl,FC,pC]
  exact nP (nH q) (nH q)
lemma xp{P}(n:Gn P)(j:rE P){m k:Nat} (M:30<=m)(K:#P<=k*m):#(xP P m)<=xd k*#P:=by
 let S:=xP P m
 have H:∀x∈S,∃f:MG,∃o:P1,f.xD∧m<#(f.aH P o)∧f x.1=x.2:=λx h=>(Fm.1 h).2
 choose! f o hf using H
 have T:=by
  apply mps n j M K
  intro g T
  obtain⟨x,h,rfl⟩:=Fi.1 T
  exact⟨o x,(hf x h).1,(hf x h).2.1⟩
 let t:=λy:MG×Complex=>(y.2,y.1 y.2)
 have s:S⊆(S.image f×ˢ P).image t:=λx h=>Fi.2 ⟨(f x,x.1),Fp.2 ⟨FM f h,(Fp.1 (Fm.1 h).1).1⟩,Pe rfl (hf x h).2.2⟩
 refine(Fc s).t (fl.trans ?_)
 rw[FC]
 exact Nl _ T
end NY.SK
end
section
open Finset
open scoped Classical
namespace NY.SK
variable{α:Type*}{A B S T U:Finset α}{C:Finset (Finset α)}
abbrev B7:=ZMod 2
lemma wc(x:B7):x+x=0:=by grind
def B6(p:Prop):B7:=if p then 1 else 0
lemma bj{p q}(h:p↔q):B6 p=B6 q:=congrArg B6 (propext h)
def Bl(C:Finset (Finset α)):=∀a∈C,∀b∈C,a≠b->Disjoint a b
def bC(C:Finset (Finset α)):=C.biUnion id
@[simp] lemma bS{x}:x∈bC C↔∃a∈C,x∈a:=Fb
@[simp] lemma bI:bC (insert A C)=A∪bC C:=by
 ext x
 simp
lemma Bl.rH(h:Bl (insert A C))(d:A∉C):Disjoint A (bC C):=by
 refine FD.2 ?_
 intro x X c
 let⟨b,a,H⟩:=bS.1 c
 exact FD.1 (h A (mI ..) b (fO a) (λe=>d (e.s ▸ a))) X H
def TN(C:Finset (Finset α)):=(bC C).powerset.filter λT=>∀a∈C,#(a∩T)=1
@[simp] lemma er:T∈TN C↔T⊆bC C∧∀a∈C,#(a∩T)=1:=by simp[TN,Fm,FW]
lemma Tv(h:Bl C)(i:T∈TN C):#T=#C:=by
 let⟨t,f⟩:=er.1 i
 let g:C.biUnion (λa=>a∩T)=T:=by
  ext x
  simp
  exact⟨λ⟨_,_,_,e⟩=>e,λX=>by
   let⟨a,H,y⟩:=bS.1 (t X)
   exact⟨a,H,y,X⟩⟩
 calc #T=_:=congrArg card g.s
    _=∑a∈C,#(a∩T):=card_biUnion (λa H b c ne=>(h a H b c ne).mono FL FL)
    _=∑ _∈C,1:=fc rfl f
    _=_:=by simp
lemma TV(h:Disjoint A (bC C))(c:T∈TN C) {x:α}(X:x∈A):insert x T∈TN (insert A C):=by
 obtain⟨t,b⟩:=er.1 c
 refine er.2 ⟨?_,?_⟩
 ·rw[bI]
  exact FB (Fu _ X) (t.t sU)
 intro a H
 rcases fN.1 H with rfl|H
 ·have S:a∩insert x T={x}:=by
   ext y
   simp only[fi,fN,fG]
   exact⟨λ⟨Y,e⟩=>e.rr (λk=>FD.1 h Y (t k)),by rintro rfl;exact⟨X,.inl rfl⟩⟩
  rw[S,iR]
 ·have S:a∩insert x T=a∩T:=by
   ext y
   simp only[fi,fN]
   exact and_congr_right λY=>or_iff_right (by
    rintro rfl
    exact FD.1 h X (bS.2 ⟨a,H,Y⟩))
  rw[S,b _ H]
lemma JZ(h:Disjoint A (bC C))(f:Finset α->B7):∑S∈TN (insert A C),f S=∑T∈TN C,∑x∈A,f (insert x T):=by
 symm
 rw[←sum_product']
 apply sum_bij _
 ·intro p s
  exact TV h (Fp.1 s).1 (Fp.1 s).2
 ·rintro⟨T,x⟩ s ⟨U,y⟩ q e
  let⟨t,X⟩:=Fp.1 s
  obtain⟨J,Y⟩:=Fp.1 q
  change insert x T=insert y U at e
  have j:=λk=>FD.1 h X ((er.1 J).1 k)
  have ex:=(fN.1 (e ▸ mI x T:x∈insert y U)).rr j
  subst y
  have n:=λk=>FD.1 h X ((er.1 t).1 k)
  have b:=congrArg (λw:Finset α=>w.erase x) e
  simp only[erase_insert n,erase_insert j] at b
  exact Pe b rfl
 ·intro S L
  obtain⟨l,d⟩:=er.1 L
  obtain⟨x,X⟩:=card_eq_one.1 (d _ (mI ..))
  have H:=fi.1 (show x∈A∩S by rw[X];simp)
  refine⟨(S.erase x,x),Fp.2 ⟨er.2 ⟨?_,?_⟩,H.1⟩,ie H.2⟩
  ·intro y Y
   rw[bI] at l
   refine(fU.1 (l (oe Y))).rl λK=>?_
   exact(fE.1 Y).1 (fG.1 (X ▸ fi.2 ⟨K,oe Y⟩))
  ·intro a c
   have j:=λk=>FD.1 h H.1 (bS.2 ⟨a,c,k⟩)
   have b:a∩S.erase x=a∩S:=by
    ext y
    simp only[fi,fE]
    exact and_congr_right λk=>and_iff_right (by rintro rfl;exact j k)
   rw[b,d _ (fO c)]
 ·exact λ_ _=>rfl
def b9(U P:Finset α)(t:α->Real) x:=U.filter λy=>if t y<t x then y∉P else y∈P
def gG(S:Finset α) x:=if x∈S then S.erase x else insert x S
def pos(U:Finset α)(w:α->Real):=U.filter (λa=>0<w a)
def b3(C:Finset (Finset α)) P:=∀c∈C,2*#(c∩P)+1=#c
def jm(g:Finset α->B7)(P:Finset α)(x:α):B7:=g P+g (insert x P)
lemma pth g (a b:α->Real)
  (f:∀x∈U,b x≠0)(t:α->Real)
  (i:∀x∈U,a x+t x*b x=0)
  (hi:SI t (U:Set α)):∑x∈U,jm g (pos U (λy=>a y+t x*b y)) x=g (pos U (λy=>-b y))+g (pos U b):=by
 let P:=pos U (λy=>-b y)
 have l:pos U b=U \ P:=by
  ext x
  simp only[pos,P,mem_sdiff,Fm,neg_pos]
  exact and_congr_right λh=>by simp[h,lt_iff_le_and_ne (a:=0) (b:=b x),Ne.symm (f x h)]
 have T:P⊆U:=Ff _ _
 rw[l]
 change _=g P+g (U \ P)
 rw[←(by
  let f (S:Finset α):=U.filter λy=>if y∈S then y∉P else y∈P
  suffices o:∀S:Finset α,S⊆U->(∑x∈S,(g (f (S.filter λy=>t y<t x))+g _))=g P+g (f S) by
   have s:f U=U \ P:=by ext;simp[f]
   rw[←s,←o U (Subset.rfl)]
   apply fc rfl
   intro x _
   have m:b9 U P t x=f (U.filter λy=>t y<t x):=by
    ext y
    simp only[b9,f,Fm]
    exact and_congr_right (λk=>by simp[k])
   rw[m]
  intro S h
  induction S using iE with
  | _ S ih=>
   rcases S.eN with rfl|p
   ·have n:f ∅=P:=by
     ext y
     simp only[f,Fm,tp,if_false]
     exact and_iff_right_of_imp λk=>T k
    simp[n,wc]
   obtain⟨x,X,max⟩:=S.mi t p
   have H:S.filter (λy=>t y<t x)=S.erase x:=by
    ext y
    simp only[Fm,fE]
    exact⟨λ⟨Y,e⟩=>⟨ne_of_apply_ne t e.ne,Y⟩,λ⟨e,Y⟩=>⟨Y,(max y Y).lt_of_ne (λk=>e (hi (h Y) (h X) k))⟩⟩
   have d:gG (f (S.erase x)) x=f S:=by
    have J:x∈U:=h X
    ext y
    by_cases K:y=x
    ·subst y
     by_cases k:x∈P<;>simp[gG,f,k,J,X]
    unfold gG
    split_ifs<;>simp[f,K]
   rw[←S.add_sum_erase _ X,H,d]
   have i:(∑ y∈S.erase x,(g (f (S.filter λz=>t z<t y))+g (gG (f (S.filter λz=>t z<t y)) y)))=g P+g (f (S.erase x)):=by
    rw[←ih _ (erase_ssubset X) ((es x S).t h)]
    apply fc rfl
    intro y Y
    have j:=max y (oe Y)
    have e:S.filter (λz=>t z<t y)=(S.erase x).filter (λz=>t z<t y):=by
     ext z
     simp only[Fm,fE]
     exact⟨λ⟨l,Z⟩=>⟨⟨by rintro rfl;exact j.not_gt Z,l⟩,Z⟩,λ⟨⟨_,l⟩,Z⟩=>⟨l,Z⟩⟩
    rw[e]
   rw[i,show ∀a b c:B7,a+b+(c+a)=c+b from λa b c=>by
    calc _=c+b+(a+a):=by ac_rfl
       _=_:=by rw[wc,add_zero]]:∑ x∈U,(g (b9 U P t x)+g (gG (b9 U P t x) x))=g P+g (U \ P))]
 apply fc rfl
 intro x X
 let V:=pos U (λy=>a y+t x*b y)
 have d:(b9 U P t x).erase x=V:=by
  ext y
  simp only[b9,V,pos,P,fE,Fm,neg_pos]
  by_cases h:y∈U
  ·by_cases K:y=x
   ·subst y;simp[i x X]
   have j:=i y h
   have c:a y+t x*b y=(t x-t y)*b y:=by linarith
   rcases lt_or_gt_of_ne (λk=>K (hi h X k)) with H|H
   ·simp[K,h,H,c,mul_pos_iff_of_pos_left (sub_pos.2 H),not_lt,le_iff_lt_or_eq,Ne.symm (f y h)]
   ·simp[K,h,H.not_gt,c,mul_pos_iff,sub_neg.2 H,(sub_neg.2 H).not_gt]
  ·simp[h]
 change jm g V x=g (b9 U P t x)+g (gG (b9 U P t x) x)
 rw[←d]
 by_cases k:x∈b9 U P t x
 ·rw[jm,gG,if_pos k,ie k,add_comm]
 ·simp[jm,gG,k]
def s9(C:Finset (Finset α)) A P:=B6 (b3 C P∧#A<2*#(A∩P))
lemma Qv{w}(h:∀x∈T,w x=0):pos (U \ T) w=pos U w:=by
 ext x
 simp only[pos,Fm,mem_sdiff]
 exact⟨λ⟨⟨k,_⟩,e⟩=>⟨k,e⟩,λ⟨k,e⟩=>⟨⟨k,λr=>(h x r).not_gt e⟩,e⟩⟩
lemma PO{w}(h:A⊆U):A∩pos U w=A.filter λx=>0<w x:=by
 ext x
 simp only[pos,Fm,fi]
 exact and_congr_right (λk=>and_iff_right (h k))
abbrev pj{w:α->Real}(h:A⊆U)(z:∀x∈A,w x=0↔x∈T):=show _+#(A∩T)=#A by
 let e:A.filter (λx=>w x=0)=A∩T:=by
  grind
 rw[←e,(by
  rw[PO h,PO h]
  have b:A.filter (λx=>¬0<w x)=A.filter (λx=>0< -w x)∪A.filter (λx=>w x=0):=by
   ext x;simp[le_iff_lt_or_eq,and_or_left]
  have d:Disjoint (A.filter (λx=>0< -w x)) (A.filter λx=>w x=0):=by
   refine FD.2 λx X y=>?_
   have H:=(Fm.1 X).2
   have a:=(Fm.1 y).2
   simp[a] at H
  rw[add_assoc,←fD d,←b,FA]:#(A∩pos U w)+#(A∩pos U (λx=>-w x))+#(A.filter λx=>w x=0)=#A)]
lemma bH{w}(b:bC C⊆U)(c:T∈TN C) (z:∀x∈bC C,w x=0↔x∈T):b3 C (pos U (λx=>-w x))↔b3 C (pos U w):=by
 apply forall_congr';intro a
 apply forall_congr';intro H
 have s:a⊆bC C:=λx h=>bS.2 ⟨a,H,h⟩
 have e:=pj (s.t b) (w:=w) (T:=T) λx h=>z x (s h)
 rw[(er.1 c).2 a H] at e
 omega
lemma Scr{w}(j:bC C⊆U)(a:A⊆U) (d:Disjoint A (bC C))(o:Odd #A)(t:T∈TN C) (z:∀x∈U,w x=0↔x∈T):s9 C A (pos U λx=>-w x)+s9 C A (pos U w)=B6 (b3 C (pos U w)):=by
 have e:=pj a (w:=w) (T:=T) λx X=>z x (a X)
 have H:=bH j t (w:=w) λx X=>z x (j X)
 rw[disjoint_iff_inter_eq_empty.1 (d.mono_right (er.1 t).1),cE] at e
 obtain⟨k,K⟩:=o
 have S:#A<2*#(A∩pos U λx=>-w x)↔¬#A<2*#(A∩pos U w):=by omega
 by_cases h:#A<2*#(A∩pos U w)<;>simp[s9,B6,H,S,h]
lemma ru{P}{x:α}(hp:x∉P) B:#(B∩insert x P)=#(B∩P)+if x∈B then 1 else 0:=by
 by_cases hx:x∈B
 ·grind
 grind
lemma scr{x:α}{P:Finset α}(d:Disjoint A (bC C)) (o:Odd #A)(X:x∈A)(j:x∉P):jm (s9 C A) P x=B6 (b3 (insert A C) P):=by
 have e:b3 C (insert x P)↔b3 C P:=by
  apply forall_congr';intro a
  apply forall_congr';intro h
  have n:x∉a:=λk=>FD.1 d X (bS.2 ⟨a,h,k⟩)
  rw[ru j,if_neg n,add_zero]
 have H:b3 (insert A C) P↔2*#(A∩P)+1=#A∧b3 C P:=by
  simp[b3]
 obtain⟨k,K⟩:=o
 unfold jm s9
 rw[ru j A,if_pos X]
 rcases lt_trichotomy #(A∩P) k with h|h|h
 ·simp[B6,e,H,show ¬#A<2*#(A∩P) by omega,show ¬#A<2*(#(A∩P)+1) by omega,show 2*#(A∩P)+1≠#A by omega]
 ·simp[B6,e,H,show ¬#A<2*#(A∩P) by omega,show #A<2*(#(A∩P)+1) by omega,show 2*#(A∩P)+1=#A by omega]
 ·simp[B6,e,H,show #A<2*#(A∩P) by omega,show #A<2*(#(A∩P)+1) by omega,show 2*#(A∩P)+1≠#A by omega,wc]
section
variable{d:Nat}
section
abbrev V0 d:=Fin (d+1)->Real
abbrev ow d:=V0 d→ₗ[Real] Real
variable{F:α->ow d}
def reg(F:α->ow d) U:=∀S⊆U,#S<=d+1->∀g:α->Real,∃v,∀x∈S,F x v=g x
def O6(F:α->ow d)(S:Finset α):V0 d→ₗ[Real](↥S->Real):=LinearMap.pi λi=>F i.1
lemma ox(F:α->ow d)(s:#S<=d):∃v:V0 d,v≠0∧∀x∈S,F x v=0:=by
 let h:Module.finrank Real (↥S->Real)<Module.finrank Real (V0 d):=by
  simpa using aU.2 s
 let⟨v,V,n⟩:=Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt h (f:=O6 F S))
 exact⟨v,n,λx X=>congrFun (Lk.1 V) ⟨x,X⟩⟩
lemma reg.unique(h:reg F U)(u:S⊆U)(j:#S=d+1)
{v w}(e:∀x∈S,F x v=F x w):v=w:=by
 have D:Module.finrank Real (V0 d)=Module.finrank Real (↥S->Real):=by
  simp[V0,j]
 have o:Function.Surjective (O6 F S):=by
  intro g
  obtain⟨v,T⟩:=h S u j.le λx=>if k:x∈S then g ⟨x,k⟩ else 0
  exact⟨v,funext λi=>(T _ i.2).t (dif_pos i.2)⟩
 apply(LinearMap.injective_iff_surjective_of_finrank_eq_finrank D).2 o
 exact funext λi=>e i.1 i.2
def n4(F:_)(S:Finset α):=if h:#S<=d then(ox F h).choose else 0
def e7(F:α->ow d) S x:=F x (n4 F S)
lemma nK(F:α->ow d)(s:#S<=d):n4 F S≠0∧∀x∈S,e7 F S x=0:=by
 unfold n4 e7
 simp[n4,dif_pos s]
 exact(ox F s).choose_spec
lemma reg.zj(h:reg F U)(u:S⊆U)(s:#S=d) {x:α}(X:x∈U):e7 F S x=0↔x∈S:=by
 refine⟨λz=>?_,λY=>(nK F s.le).2 _ Y⟩
 by_contra n
 apply(nK F s.le).1
 apply h.unique (FB X u) (by rw[fo n,s])
 intro y Y
 rw[map_zero]
 rcases fN.1 Y with rfl|k
 ·exact z
 ·exact(nK F s.le).2 _ k
def Pol(F:α->ow d) e S:=(e7 F S e)⁻¹•n4 F S
def aX(F:α->ow d) e S x:=F x (Pol F e S)
lemma AX(F:α->ow d) e S x:aX F e S x=(e7 F S e)⁻¹*e7 F S x:=by simp[aX,Pol,e7]
lemma reg.xZ(h:reg F U)(u:S⊆U)(s:#S=d)
{e}(H:e∈U)(E:e∉S){x}(X:x∈U):aX F e S x=0↔x∈S:=by
 rw[AX,mul_eq_zero,inv_eq_zero,h.zj u s H,h.zj u s X]
 simp[E]
lemma reg.ZM(h:reg F U)(u:S⊆U)(s:#S=d) {e:α}(H:e∈U)(E:e∉S):aX F e S e=1:=by rw[AX,inv_mul_cancel₀ ((h.zj u s H).not.2 E)]
lemma reg.YA(h:reg F U)(L:S⊆U)(M:#S+1=d) (f:T⊆U)(D:Disjoint T S){e:α}(g:e∈U)(en:e∉S) (et:e∉T)(u:T.Nonempty):∃(a t:α->Real),SI t (T:Set α)∧∀x∈T,∀y,a y+t x*e7 F (insert e S) y=aX F e (insert x S) y:=by
 obtain⟨r,i⟩:=u
 have H (x)(X:x∈T):#(insert x S)=d:=(fo (FD.1 D X)).t M
 have c (x)(X:x∈T):e∉insert x S:=by
  simp[en,show e≠x by rintro rfl;exact et X]
 let a:=aX F e (insert r S)
 let b:=e7 F (insert e S)
 have s:#(insert e S)=d:=(fo en).t M
 have q (x)(X:x∈T):b x≠0:=(h.zj (FB g L) s (f X)).not.2 (by
  simp[FD.1 D X,show x≠e by rintro rfl;exact et X])
 let t (x:α):=-a x/b x
 have heq (x)(X:x∈T)(y):a y+t x*b y=aX F e (insert x S) y:=by
  have J:Pol F e (insert r S)+t x•n4 F (insert e S)=Pol F e (insert x S):=by
   apply h.unique (FB g (FB (f X) L)) (by rw[fo (c x X),H x X])
   intro z Z
   rw[map_add,map_smul,smul_eq_mul]
   change a z+t x*b z=aX F e (insert x S) z
   rcases fN.1 Z with rfl|Z
   ·have O:a z=1:=h.ZM (FB (f i) L) (H r i) g (c r i)
    have o:b z=0:=(nK F s.le).2 _ (mI ..)
    rw[O,o,h.ZM (FB (f X) L) (H x X) g (c x X),mul_zero,add_zero]
   have l:=(h.xZ (FB (f X) L) (H x X) g (c x X) (FB (f X) L Z)).2 Z
   rw[l]
   rcases fN.1 Z with rfl|Y
   ·dsimp [t]
    rw[div_mul_cancel₀ _ (q z X),add_neg_cancel]
   have m:a z=0:=(h.xZ (FB (f i) L) (H r i) g (c r i) (L Y)).2 (fO Y)
   have o:b z=0:=(nK F s.le).2 _ (fO Y)
   rw[m,o,mul_zero,add_zero]
  have j:=congrArg (F y) J
  rw[map_add,map_smul,smul_eq_mul] at j
  exact j
 refine⟨a,t,?_,heq⟩
 intro x X y Y k
 have m:=heq x X y
 rw[k,heq y Y] at m
 have n:=(h.xZ (FB (f Y) L) (H y Y) g (c y Y) (f Y)).2 (mI ..)
 have p:=(h.xZ (FB (f X) L) (H x X) g (c x X)
  (f Y)).1 (m.s.t n)
 exact((fN.1 p).rr (FD.1 D Y)).s
end
section
variable{F:α->ow d}
section
def vS(C:Finset (Finset α)) w:=B6 (b3 C (pos (bC C) w))
lemma bc w(j:bC C⊆U):B6 (b3 C (pos U w))=vS C w:=by
 apply bj
 unfold b3
 apply forall_congr';intro a
 apply forall_congr';intro h
 let k:a⊆bC C:=λx X=>bS.2 ⟨a,h,X⟩
 rw[PO k,PO (k.t j)]
lemma reg.SCL(h:reg F U)(u:S⊆U)(s:#S=d) {e:α}(H:e∈U)(p:e∉S)(c:bC C⊆U)(a:T∈TN C) (z:∀x∈bC C,x∈S↔x∈T):vS C (aX F e S)=vS C (e7 F S):=by
 have n:=inv_ne_zero ((h.zj u s H).not.2 p)
 rcases n.lt_or_gt with n|n
 ·have E:pos (bC C) (aX F e S)=pos (bC C) (λx=>-e7 F S x):=by
   ext x
   simp[pos,AX,mul_pos_iff,n,n.not_gt]
  unfold vS
  rw[E]
  exact bj (bH (Subset.rfl) a λx X=>(h.zj u s (c X)).t (z x X))
 ·have E:pos (bC C) (aX F e S)=pos (bC C) (e7 F S):=by
   ext x
   simp[pos,AX,mul_pos_iff_of_pos_left n]
  rw[vS,E];rfl
def e8(F:α->ow d) e S C A T x:=jm (s9 C A) (pos (A∪bC C) (aX F e (insert x (S∪T)))) x
variable{e:α}
lemma reg.lns(h:reg F U)(M:S⊆U)(u:A∪bC C⊆U) (E:#S+#C+1=d)(q:Disjoint S (A∪bC C)) (m:e∈U)(en:e∉S)(ew:e∉A∪bC C) (w:Bl C)(r:Disjoint A (bC C))(O:Odd #A)(o:T∈TN C):∑x∈(A∪bC C) \ T,e8 F e S C A T x=vS C (e7 F (insert e S∪T)):=by
 let W:=A∪bC C
 have J:T⊆W:=(er.1 o).1.t sU
 have f:S∪T⊆U:=uS M (J.t u)
 have c:e∉S∪T:=λk=>(fU.1 k).elim en (λv=>ew (J v))
 have H:#(S∪T)+1=d:=by
  rw[fD (q.mono_right J),Tv w o,E]
 have D:Disjoint (W \ T) (S∪T):=by
  refine FD.2 λx X n=>?_
  obtain⟨k,v⟩:=mem_sdiff.1 X
  exact FD.1 q.symm k ((fU.1 n).rr v)
 have s:(W \ T).Nonempty:=by
  obtain⟨k,K⟩:=O
  obtain⟨x,X⟩:=fC.1 (show 0<#A by omega)
  exact⟨x,mem_sdiff.2 ⟨Fu _ X,λv=>FD.1 r X ((er.1 o).1 v)⟩⟩
 have g:W \ T⊆U:=fS.t u
 obtain⟨a,t,L,p⟩:=h.YA f H g D m c (λk=>ew (mem_sdiff.1 k).1) s
 let b:=e7 F (insert e (S∪T))
 have l (x)(X:x∈W):b x=0↔x∈T:=by
  unfold b
  rw[h.zj (FB m f) ((fo c).t H) (u X)]
  simp[show x≠e by rintro rfl;exact ew X,FD.1 q.symm X]
 have i (x)(X:x∈W \ T):a x+t x*b x=0:=by
  rw[show a x+t x*b x=aX F e (insert x (S∪T)) x from p x X x]
  exact(h.xZ (FB (g X) f) ((fo (FD.1 D X)).t H) m (by simp[c,show e≠x by rintro rfl;exact ew (mem_sdiff.1 X).1]) (g X)).2 (mI ..)
 have j (x)(X:x∈W \ T)(y)(Y:y∈T):a y+t x*b y=0:=by
  have K:=(fo (FD.1 D X)).t H
  rw[show a y+t x*b y=aX F e (insert x (S∪T)) y from p x X y]
  exact(h.xZ (FB (g X) f) K m (by simp[c,show e≠x by rintro rfl;exact ew (mem_sdiff.1 X).1]) (u (J Y))).2 (fO (Fr _ Y))
 have n:=pth (s9 C A) a b (λx X=>(l x (mem_sdiff.1 X).1).not.2 (mem_sdiff.1 X).2) t i L
 rw[Qv (T:=T) (λx X=>neg_eq_zero.2 ((l x (J X)).2 X)),Qv (T:=T) (λx X=>(l x (J X)).2 X),Scr sU nB r O o l,bc _ sU] at n
 rw[insert_union]
 refine Eq.trans ?_ n
 apply fc rfl
 intro x X
 rw[Qv (T:=T) (j x X)]
 rw[(funext (p x X))];rfl
end
end
end
section
variable{d:Nat}{F:α->ow d}{e x y:α}
lemma zy A(f:α->α->B7)(h:∀x∈A,∀y∈A,x≠y-> f x y=f y x):∑x∈A,∑y∈A.erase x,f x y=0:=by
 let G:=(A×ˢ A).filter λp=>p.1≠p.2
 let H:∑p∈G,f p.1 p.2=0:=by
  refine sum_involution (λp _=>(p.2,p.1)) ?_ ?_ ?_ ?_
  ·grind
  ·rintro⟨x,y⟩ hp _ e
   exact(Fm.1 hp).2 (congrArg Ps e)
  ·grind
  ·exact λ_ _=>rfl
 rw[←H]
 unfold G
 rw[sf,fP]
 apply fc rfl
 intro x _
 rw[←sf]
 congr 1
 ext y
 simp[ne_comm,and_comm]
lemma evn(P:Bl C)(i:Disjoint A (bC C)) (b:B∈C)(X:x∈B)(Y:y∈B) (g:T∈TN (C.erase B))(D:Disjoint S (A∪bC C)) (s:#S+#C+1=d)(ne:x≠y):e8 F e S C A (insert x T) y=e8 F e S C A (insert y T) x:=by
 have c:Disjoint B (bC (C.erase B)):=by
  apply Bl.rH (C:=C.erase B) (A:=B) _ (by simp)
  rw[ie b]
  exact P
 have f:=by
  have h:=TV c g X
  rwa[ie b] at h
 have q:=(er.1 f).1
 have a:y∉insert x T:=by
  exact λk=>FD.1 c Y ((er.1 g).1 ((fN.1 k).rl ne.s))
 have H:y∉S:=FD.1 D.symm (Fr A (bS.2 ⟨B,b,Y⟩))
 let J:=insert y (S∪insert x T)
 have j:#J=d:=by
  unfold J
  rw[fo (by rw[fU];exact not_or.2 ⟨H,a⟩),fD (D.mono_right (q.t sU)),Tv P f,s]
 have Z (z)(h:z∈J):z∉pos (A∪bC C) (aX F e J):=by
  simp only[pos,Fm,AX,(nK F j.le).2 z h,mul_zero,lt_self_iff_false,and_false,not_false_eq_true]
 have E:insert x (S∪insert y T)=J:=by
  ext z;simp[J];tauto
 unfold e8
 rw[E]
 let l:=pos (A∪bC C) (aX F e (insert y (S∪insert x T)));let m:=Z y (mI ..);let p:=Z x (fO (Fr _ (mI ..)));have e (a:Finset α)(H:a∈C):#(a∩insert y l)=#(a∩insert x l):=by
  rw[ru m,ru p]
  by_cases h:B=a
  ·subst a;simp[Y,X]
  have c:=FD.1 (P B b a H h)
  simp[c Y,c X]
 have n:=FD.1 i.symm
 have s:#(A∩insert y l)=#(A∩insert x l):=by
  rw[ru m,ru p,if_neg (n (bS.2 ⟨B,b,Y⟩)),if_neg (n (bS.2 ⟨B,b,X⟩))]
 unfold jm s9
 rw[s]
 congr 1
 apply bj
 apply and_congr_left'
 unfold b3
 exact forall_congr' (λa=>forall_congr' λH=>by rw[e a H])
lemma XG(F:α->ow d) e (u:Bl C)(c:Disjoint A (bC C)) (D:Disjoint S (A∪bC C))(J:#S+#C+1=d):∑T∈TN C,∑x∈bC C \ T,e8 F e S C A T x=0:=by
 let f:=e8 F e S C A
 let l (T:Finset α):bC C \ T=C.biUnion λB=>B \ T:=by
  ext x;simp[←exists_and_right,and_assoc]
 let h (T:Finset α):∑x∈bC C \ T,f T x=∑B∈C,∑x∈B \ T,f T x:=by
  rw[l]
  exact sum_biUnion (λa c b j k=>(u a c b j k).mono fS fS)
 change ∑T∈TN C,∑x∈bC C \ T,f T x=_
 simp_rw [h]
 rw[fT]
 apply Fz
 intro B H
 let q:Disjoint B _:=by
  apply Bl.rH (C:=C.erase B) (A:=B) _ (by simp)
  rw[ie H];exact u
 let i:=JZ q λT=>∑y∈B \ T,f T y
 rw[ie H] at i
 rw[i]
 apply Fz
 intro T t
 let g (x:α):B \ insert x T=B.erase x:=by
  ext y
  simp only[mem_sdiff,fN,fE]
  let n:y∈B->y∉T:=λY K=>FD.1 q Y ((er.1 t).1 K)
  tauto
 simp_rw [g]
 exact zy B _ λx X y Y k=>evn u c H X Y t D J k
end
section
variable{d:Nat}{F:α->ow d}{e:α}
lemma reg.cnt(h:reg F U)(u:S⊆U)(w:A∪bC C⊆U) (s:#S+#C+1=d)(D:Disjoint S (A∪bC C)) (l:e∈U)(E:e∉S)(P:e∉A∪bC C) (q:Bl C)(b:Disjoint A (bC C))(o:Odd #A)(j:T∈TN C) {x:α}(X:x∈A):e8 F e S C A T x=vS (insert A C) (e7 F (S∪insert x T)):=by
 let V:=insert x T
 have m:=TV b j X
 have H:V⊆A∪bC C:=by simpa only[bI] using(er.1 m).1
 have c:#(S∪V)=d:=by
  rw[fD (D.mono_right H)]
  unfold V
  rw[fo (λk=>FD.1 b X ((er.1 j).1 k)),Tv q j,←add_assoc,s]
 have p:S∪V⊆U:=uS u (H.t w)
 have f:e∉S∪V:=λk=>(fU.1 k).elim E (λv=>P (H v))
 have z:∀a∈bC (insert A C),a∈S∪V↔a∈V:=by
  rw[bI]
  exact λa b=>fU.t (or_iff_right (FD.1 D.symm b))
 have Q:x∉pos (A∪bC C) (aX F e (S∪V)):=by
  have i:=(h.xZ p c l f (w (Fu _ X))).2 (Fr S (show x∈V from mI ..))
  simp[pos,i]
 have heq:insert x (S∪T)=S∪V:=by unfold V;rw[union_insert]
 unfold e8
 rw[heq,scr b o X Q]
 exact(bc _ (by rw[bI])).t (h.SCL p c l f (by rw[bI];exact w) m z)
lemma reg.pY(h:reg F U)(L:S⊆U)(u:bC C⊆U) (J:#S+#C=d)(D:Disjoint S (bC C)) (g:e∈U)(en:e∉S)(ew:e∉bC C) (M:Bl C)(o:∀A∈C,Odd #A):(∑T∈TN C,vS C (e7 F (S∪T)))=1:=by
 induction C using iO generalizing e S with
 |empty=>simp[(by
  ext S
  simp[bC]:TN (∅:Finset (Finset α))={∅}),vS,B6,b3] |@insert A C hn ih=>
  rw[bI] at u D ew
  rw[fo hn,←add_assoc] at J
  have f:=M.rH hn
  have H:Bl C:=λa H b c=>M a ((ib A C) H) b ((ib A C) c)
  have c:=o A (mI ..)
  obtain⟨k,K⟩:=c
  obtain⟨x,X⟩:=fC.1 (show 0<#A by omega)
  rw[(let j:=g;let l:=o A (mI ..);show(∑T∈TN (insert A C),vS (insert A C) _)=∑T∈TN C,vS C _ by
   rw[JZ f]
   let g:=e8 F e S C A
   have b (T)(t:T∈TN C):vS C (e7 F (insert e S∪T))=(∑x∈A,g T x)+∑x∈bC C \ T,g T x:=by
    rw[←h.lns L u J D j en ew H f l t]
    have s:(A∪bC C) \ T=A∪(bC C \ T):=by
     ext x
     simp only[mem_sdiff,fU]
     have n:x∈A->x∉T:=λk m=>FD.1 f k ((er.1 t).1 m)
     tauto
    rw[s,sum_union (f.mono_right fS)]
   rw[fc rfl b,Fd,show(∑T∈TN C,∑x∈bC C \ T,g T x)=0 from XG F e H f D J,add_zero]
   exact fc rfl λT t=>fc rfl λx X=>(h.cnt L u J D j en ew H f l t X).s)]
  apply ih (FB g L) (sU.t u) _ _ (u (Fu _ X))
  ·simp[show x≠e by rintro rfl;exact ew (Fu _ X),FD.1 D.symm (Fu (bC C) X)]
  ·exact FD.1 f X
  ·exact H
  ·exact λa i=>o a (fO i)
  ·rw[fo en];omega
  ·exact FD.2 λy Y b=>(fN.1 Y).elim (λk=>ew (Fr _ (k ▸ b))) (λk=>FD.1 D k (Fr _ b))
def BS(C:Finset (Finset α))(w:α->Real):=∀A∈C,2*#(A.filter λx=>0<w x)<=#A∧2*#(A.filter λx=>w x<0)<=#A
lemma A3(W:Finset (V0 d))(h:∀w∈W,w≠0)(R:ow d)(ε:Real) (u:0<ε):∃L:ow d,(∀w∈W,L w≠0)∧∀v:V0 d,‖v‖=1->|L v-R v|<=ε:=by
 induction W using iO generalizing ε with
 |empty=>exact⟨R,by simp,λ_ _=>by simpa using u.le⟩
 |@insert w W hw ih=>
  let⟨L,l,f⟩:=ih (λz Z=>h _ (fO Z)) (ε/2) (half_pos u)
  let⟨i,T⟩:=uc.1 (h w (mI ..))
  change w i≠0 at T
  obtain⟨t,b,n⟩:=(Set.Ioo_infinite (half_pos u)).exists_notMem_finset ((insert w W).image λx=>-L x/x i)
  let⟨H,a⟩:=b
  refine⟨L+t•LinearMap.proj i,?_,?_⟩
  ·intro z Z c
   let g:L z+t*z i=0:=c
   by_cases k:z i=0
   ·let m:=(fN.1 Z).rl (by rintro rfl;exact T k)
    apply l z m;simpa[k] using g
   apply n
   exact Fi.2 ⟨z,Z,(div_eq_iff k).2 (by linarith)⟩
  intro v S
  let K:=by
   simpa only[Re,S] using norm_le_pi_norm v i
  change|L v+t*v i-R v|<=ε
  let j:|t*v i|<=ε/2:=by
   rw[abs_mul,abs_of_pos H]
   exact(mul_le_of_le_one_right H.le K).t a.le
  rw[add_sub_right_comm]
  exact(abs_add_le ..).t (by linarith[f v S])
lemma G4(F:α->ow d)(U:Finset α)(ε:Real)(u:0<ε):∃G:α->ow d,reg G U∧∀x∈U,∀v:V0 d,‖v‖=1->|G x v-F x v|<=ε:=by
 induction U using iO with
 |empty=>
  refine⟨F,?_,by simp⟩
  intro T h _ g
  exact⟨0,λ_ X=>(tp _ (h X)).elim⟩
 |@insert x U X ih=>
  let⟨G,t,hc⟩:=ih
  let H:=U.powerset.filter λT=>#T<=d
  let c (T)(h:T∈H):#T<=d:=(Fm.1 h).2
  let⟨L,f,l⟩:=A3 (H.image (n4 G)) (by
   intro w s
   obtain⟨T,h,rfl⟩:=Fi.1 s
   exact(nK _ (c T h)).1) (F x) ε u
  let J (z:α):=if z=x then L else G z
  refine⟨J,?_,?_⟩
  ·intro S j K g
   let b:S.erase x⊆U:=λz Z=>(fN.1 (j (oe Z))).rl (fE.1 Z).1
   let⟨v,A⟩:=t _ b ((ic ..).t K) g
   by_cases B:x∈S
   ·let h:S.erase x∈H:=by
     refine Fm.2 ⟨FW.2 b,?_⟩
     rw[cm B];omega
    let w:=n4 G (S.erase x)
    refine⟨v+((g x-L v)/L w)•w,λy Y=>?_⟩
    rw[map_add,map_smul,smul_eq_mul]
    by_cases k:y=x
    ·subst y
     simp only[J,if_true,div_mul_cancel₀ _ (f w (FM _ h))];ring
    let a:=fE.2 ⟨k,Y⟩
    have s:G y w=0:=(nK G (c _ h)).2 y a
    simp[J,k,A _ a,s]
   refine⟨v,λy Y=>?_⟩
   let n:y≠x:=λk=>B (k ▸ Y)
   simpa[J,n] using A y (fE.2 ⟨n,Y⟩)
  ·grind
end
end NY.SK
end
section
open Filter Topology
open Finset
open scoped Classical
namespace NY.SK
variable{α:Type*}{A B S T U:Finset α}{C:Finset (Finset α)}
variable{d:Nat}{F:α->ow d}{e:α}
lemma XQ w(g:Nat->α->Real)(h:∀n,BS C (g n)) (t:∀x∈bC C,fL (λn=>g n x) FT (𝓝 (w x))):BS C w:=by
 intro A a
 let c:∀ᶠ n in FT,∀x∈A,(0<w x->0<g n x)∧(w x<0->g n x<0):=by
  refine(Finset.eventually_all _).2 ?_
  intro x X
  let q:=t x (bS.2 ⟨A,a,X⟩)
  rcases lt_trichotomy 0 (w x) with k|k|k
  ·exact(q.e (eventually_gt_nhds k)).m λ_ e=>⟨λ_=>e,λf=>(k.ng f.le).elim⟩
  ·simp_all
  ·exact(q.e (eventually_lt_nhds k)).m λ_ e=>⟨λf=>(k.ng f.le).elim,λ_=>e⟩
 let⟨n,b⟩:=c.exists
 let H:=h n A a
 exact⟨le_trans (Nm 2 (Fc λx X=>Fm.2 ⟨(Fm.1 X).1,(b x (Fm.1 X).1).1 (Fm.1 X).2⟩)) H.1,le_trans (Nm 2 (Fc λx X=>Fm.2 ⟨(Fm.1 X).1,(b x (Fm.1 X).1).2 (Fm.1 X).2⟩)) H.2⟩
lemma ODD[Infinite α](F:α->ow d)
  (L:#C=d)(M:Bl C)(o:∀A∈C,Odd #A):∃v:V0 d,v≠0∧BS C (λx=>F x v):=by
 obtain⟨e,j⟩:=(bC C).exists_notMem
 let U:=insert e (bC C)
 let ε (n:Nat):=1/((n:Real)+1)
 choose G hg k using λn=>G4 F U (ε n) (by unfold ε;positivity)
 choose u hu i using λn=>(let m:=G n;let p:=ib _ _;show ∃v:V0 d,v≠0∧BS C (λx=>m x v) by
  have q:=(hg n).pY (eS _) p (by simpa using L) (by simp) (mI ..) (by simp) j M o
  simp only[empty_union] at q
  have X:∃T∈TN C,b3 C (pos (bC C) (e7 m T)):=by
   by_contra! o
   have k:∑T∈TN C,vS C (e7 m T)=0:=Fz λT b=>by simp[vS,B6,o T b]
   exact zero_ne_one (k.s.t q)
  obtain⟨T,b,i⟩:=X
  have D:=(Tv M b).t L
  refine⟨n4 m T,(nK m D.le).1,λA c=>?_⟩
  have S:=i A c
  have a:A⊆bC C:=λx f=>bS.2 ⟨A,c,f⟩
  have z:=pj a (w:=e7 m T) (T:=T) λx f=>(hg n).zj ((er.1 b).1.t p) D (p (a f))
  rw[(er.1 b).2 A c,PO a,PO a] at z
  simp only[neg_pos,e7] at z
  rw[PO a] at S
  unfold e7 at S
  have H:=z.t S.s
  have E:=S.le
  have le:=le_trans (NC _) E
  refine⟨le,?_⟩
  have s:=Nat.add_right_cancel H
  rw[two_mul] at s
  have g:=Nat.add_left_cancel s
  exact le_trans (Nm 2 g.le) le)
 let v (n:Nat):=‖u n‖⁻¹•u n
 have S (n):0<‖u n‖:=norm_pos_iff.2 (hu n)
 have J (n):‖v n‖=1:=by
  rw[show v n=_ from rfl,norm_smul,Re,abs_of_pos (inv_pos.2 (S n)),inv_mul_cancel₀ (S n).ne']
 have a (n):BS C (λx=>G n x (v n)):=by
  intro A g
  have K (t:Real):‖u n‖⁻¹*t<0↔t<0:=by
   simpa using(mul_lt_mul_iff_right₀ (inv_pos.2 (S n)):‖u n‖⁻¹*t<‖u n‖⁻¹*0↔t<0)
  simpa only[v,map_smul,smul_eq_mul,mul_pos_iff_of_pos_left (inv_pos.2 (S n)),K] using i n A g
 obtain⟨z,Z,φ,f,b⟩:=(isCompact_sphere (0:V0 d) 1).tendsto_subseq
  (x:=v) (λn=>by simpa[Metric.mem_sphere] using J n)
 refine⟨z,(by rintro rfl;simp at Z),XQ _ _ (λn=>a (φ n)) ?_⟩
 intro x X
 have h:fL (λn=>G (φ n) x (v (φ n))-F x (v (φ n))) FT (𝓝 0):=by
  rw[tendsto_iff_norm_sub_tendsto_zero]
  have l:fL ε FT (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
   (l.cp f.tendsto_atTop) (λn=>norm_nonneg _) ?_
  intro n
  simpa[Re] using k (φ n) x (fO X) (v (φ n)) (J _)
 simpa[cD] using h.add (((F x).continuous_of_finiteDimensional.tendsto z).cp b)
def pad(A:Finset α):Finset (α ⊕ Finset α):=if Odd #A then A.image .inl else insert (.inr A) (A.image .inl)
@[simp] lemma PZ{x}:Sum.inl x∈pad A↔x∈A:=by unfold pad;split<;>simp
@[simp] lemma UV:Sum.inr B∈pad A↔B=A∧¬Odd #A:=by unfold pad;split<;>simp_all
lemma zC(A:Finset α):Odd #(pad A)∧#(pad A)<=#A+1:=by
 let h:#(A.image (@Sum.inl α (Finset α)))=#A:=FI A Sum.inl_injective
 unfold pad
 split
 ·grind
 ·grind
lemma XM[Infinite α](F:α->ow d) (j:#C=d)(u:Bl C):∃v:V0 d,v≠0∧BS C (λx=>F x v):=by
 let G:α ⊕ Finset α->ow d:=Sum.elim F (λ_=>0)
 have g:Bl (C.image pad):=by
  intro X a Y b y
  obtain⟨A,c,rfl⟩:=Fi.1 a
  obtain⟨B,f,rfl⟩:=Fi.1 b
  refine FD.2 ?_
  rintro(x|Z) a b
  ·exact FD.1 (u A c B f (ne_of_apply_ne pad y)) (PZ.1 a) (PZ.1 b)
  exact y (congrArg pad ((UV.1 a).1.s.t (UV.1 b).1))
 have o:∀X∈C.image pad,Odd #X:=by
  intro X a
  obtain⟨A,_,rfl⟩:=Fi.1 a
  exact(zC A).1
 obtain⟨v,T,f⟩:=ODD G ((FI _ (by
  intro X Y e
  ext x
  rw[←PZ,e,PZ])).t j) g o
 refine⟨v,T,λA c=>?_⟩
 have h:=f _ (FM pad c)
 have l (P:α ⊕ Finset α->Prop)[DecidablePred P] (k:2*#((pad A).filter P)<=#(pad A)):2*#(A.filter λx=>P (.inl x))<=#A:=by
  have H:=(Nm 2 (by
   rw[←FI _ (@Sum.inl_injective α (Finset α))]
   apply Fc
   intro z Z
   obtain⟨x,h,rfl⟩:=Fi.1 Z
   exact Fm.2 ⟨PZ.2 (Fm.1 h).1,(Fm.1 h).2⟩:#(A.filter λx=>P (.inl x))<=#((pad A).filter P))).t k
  by_cases t:Odd #A
  ·simpa only[pad,if_pos t,FI _ (@Sum.inl_injective α (Finset α))] using H
  have:=H.t (zC A).2
  rw[oI] at t
  omega
 exact⟨l (λx=>0<G x v) h.1,l (λx=>G x v<0) h.2⟩
end NY.SK
end
section
open Finset MvPolynomial
open scoped Classical
namespace NY.GK
section
abbrev V:=Fin 3->Real
abbrev P2:=MvPolynomial (Fin 3) Real
abbrev uK:=Polynomial Real
def d(v:V):Derivation Real P2 P2:=MvPolynomial.mkDerivation Real (λi=>C (v i))
@[simp] theorem d_X v i:d v (X i)=C (v i):=MvPolynomial.mkDerivation_X ..
@[simp] theorem d_C v r:d v (C r)=0:=(d v).map_algebraMap r
lemma D5 v p q:d v (p*q)=d v p*q+p*d v q:=by
 rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul]
 ring
@[simp] theorem dnt v(n:Nat):d v n=0:=by simp_all
lemma wa v w p:d v (d w p)=d w (d v p):=by induction p using MP with
 |C a=>simp |add p q hp hq=>simp[map_add,hp,hq] |mul_X p i hp=>simp only[D5,map_add,d_X,d_C,hp];ring
lemma D7 v w p:d (v+w) p=d v p+d w p:=by induction p using MP with
 |C a=>simp |add p q hp hq=>simp[map_add,hp,hq];ring |mul_X p i hp=>simp[d_X,hp,Pi.add_apply,map_add];ring
lemma dJ a v p:d (a•v) p=C a*d v p:=by induction p using MP with
 |C r=>simp |add p q hp hq=>simp[map_add,hp,hq];ring |mul_X p i hp=>simp[d_X,hp,Pi.smul_apply,smul_eq_mul,map_mul];ring
inductive B0:P2->Nat->Prop | c2 (a:Real):B0 (C a) 0 | c6 (i:Fin 3):B0 (X i) 1 | add{p q:P2}{k:Nat}:B0 p k->B0 q k->B0 (p+q) k | mul {p q:P2}{k l:Nat}:B0 p k->B0 q l->B0 (p*q) (k+l) | mono {p:P2}{k l:Nat}:B0 p k->k<=l->B0 p l
variable{p q:P2}{k l:Nat}
lemma B0.zero k:B0 0 k:=by simpa using(B0.c2 0).mono (Nz k)
lemma B0.s5(P:B0 p k) a:B0 (C a*p) k:=by simpa[zero_add] using(B0.c2 a).mul P
lemma B0.N6(P:B0 p k)(n:Nat):B0 ((n:P2)*p) k:=by simpa[map_natCast] using P.s5 (n:Real)
lemma B0.neg(P:B0 p k):B0 (-p) k:=by simpa using P.s5 (-1)
lemma B0.sub(P:B0 p k)(h:B0 q k):B0 (p-q) k:=by
 rw[sub_eq_add_neg]
 exact P.add h.neg
abbrev B0.zd(j:B0 p 0):=by
 suffices ∀{q:P2}{k:Nat},B0 q k->k=0->∃a:Real,q=C a from this j rfl
 intro q k h
 induction h with
 |c2 a=>exact λ_=>⟨a,rfl⟩
 |c6 i=>simp |add _ _ h₁ h₂=>
  intro e
  obtain⟨a,rfl⟩:=h₁ e
  obtain⟨b,rfl⟩:=h₂ e
  exact⟨a+b,(map_add ..).s⟩
 |mul _ _ h₁ h₂=>
  intro e
  obtain⟨a,rfl⟩:=h₁ (by omega)
  obtain⟨b,rfl⟩:=h₂ (by omega)
  exact⟨a*b,(map_mul ..).s⟩
 |mono _ _ h=>exact λ_=>h (by omega)
lemma B0.drv v (j:B0 p k):B0 (d v p) (k-1):=by
 induction j with
 |c2 a=>rw[d_C];exact .zero _
 |c6 i=>rw[d_X];exact .c2 _
 |add _ _ h₁ h₂=>rw[map_add];exact h₁.add h₂
 |@mul p q k l j hq h₁ h₂=>
  rw[D5]
  apply B0.add
  ·by_cases T:k=0
   ·subst k
    obtain⟨a,rfl⟩:=j.zd
    rw[d_C,zero_mul]
    exact .zero _
   exact(h₁.mul hq).mono (by omega)
  ·by_cases T:l=0
   ·subst l
    obtain⟨a,rfl⟩:=hq.zd
    rw[d_C,mul_zero]
    exact .zero _
   exact(j.mul h₂).mono (by omega)
 |mono _ _ h=>exact h.mono (by omega)
lemma B0.d2(P:B0 p k) v:B0 (d v p) k:=(P.drv _).mono (NB ..)
def aG(o v:V):P2→ₐ[Real] uK:=MV (λi=>Polynomial.C (o i)+Polynomial.X*Polynomial.C (v i))
@[simp] theorem aln o v i:aG o v (X i)=Polynomial.C (o i)+Polynomial.X*Polynomial.C (v i):=MvPolynomial.aeval_X ..
@[simp] theorem VC o v a:aG o v (C a)=Polynomial.C a:=MvPolynomial.aeval_C ..
lemma B0.Ug(P:B0 p k) o v:(aG o v p).natDegree<=k:=by
 induction P with
 |c2 a=>simp |c6 i=>
  rw[aln]
  exact Pn (by simp) (PN.trans (by simp))
 |add _ _ h₁ h₂=>
  rw[map_add]
  exact Pn h₁ h₂
 |mul _ _ h₁ h₂=>
  rw[map_mul]
  exact PN.trans (Na h₁ h₂)
 |mono _ h h'=>exact h'.t h
lemma Ev o v p t:(aG o v p).eval t=eval (o+t•v) p:=by induction p using MP with
 |C a=>simp |add p q hp hq=>simp[hp,hq] |mul_X p i hp=>simp[hp];exact Or.inl (mul_comm ..)
lemma Zl o v p:aG o v (d v p)=Pd (aG o v p):=by induction p using MP with
 |C a=>simp |add p q hp hq=>simp[hp,hq] |mul_X p i hp=>simp[hp,PM];ring
lemma AZ{o v}:aG o v p=0↔∀t:Real,eval (o+t•v) p=0:=by
 simp[←Ev]
 exact⟨λh t=>by rw[h];simp,λh=>Polynomial.funext (λt=>by simp[h])⟩
lemma zD{o v}(h:aG o v p=0):aG o v (d v p)=0:=by rw[Zl,h,map_zero]
lemma EA{o v}(h:aG o v p=0):eval o p=0:=by simpa using AZ.1 h 0
lemma AG{o v}(h:aG o v p=0)(t:Real):aG (o+t•v) v p=0:=by
 apply AZ.2
 intro u
 rw[add_assoc,←add_smul]
 exact AZ.1 h _
lemma gv{o v}(h:aG o v p=0)(a:Real):aG o (a•v) p=0:=by
 apply AZ.2
 intro u
 rw[smul_smul]
 exact AZ.1 h _
end
section
structure cH where
 F:P2
 vQ:V
namespace cH
variable(J:cH)
def H:=d J.vQ J.F
def Tg v p:=J.H*d v p-d v J.F*d J.vQ p
def step v(k:Nat) p:=J.H*J.Tg v p-(k:P2)*J.Tg v J.H*p
lemma Tng v p q:J.Tg v (p-q)=J.Tg v p-J.Tg v q:=by simp[Tg,map_sub];ring
lemma tng v p q:J.Tg v (p*q)=J.Tg v p*q+p*J.Tg v q:=by simp[Tg];ring
lemma Tan v(k:Nat):J.Tg v k=0:=by simp only[Tg,dnt,mul_zero,sub_zero]
lemma VN v w p:J.H*(J.Tg v (J.Tg w p)-J.Tg w (J.Tg v p))=J.Tg v J.H*J.Tg w p-J.Tg w J.H*J.Tg v p:=by
 simp[Tg,H,map_sub,wa w v,wa J.vQ v,wa J.vQ w]
 ring
lemma Om v w k p:J.step v (k+2) (J.step w k p)=J.step w (k+2) (J.step v k p):=by
 simp only[step,Tng,tng,Tan,tC,NN]
 linear_combination J.H*J.VN v w p-(k:P2)*p*J.VN v w J.H
lemma Wp v k p q:J.step v k (p+q)=J.step v k p+J.step v k q:=by simp[step,(λv p q=>(by simp[Tg];ring:J.Tg v (p+q)=J.Tg v p+J.Tg v q))];ring
lemma STP v k p q:J.step v k (p-q)=J.step v k p-J.step v k q:=by simp[step,Tng];ring
lemma stp v k l p q:J.step v (k+l) (p*q)=J.step v k p*q+p*J.step v l q:=by simp only[step,tng,tC];ring
lemma STE v k(n:Nat) p:J.step v k ((n:P2)*p)=(n:P2)*J.step v k p:=by simp only[step,Tg,D5,dnt];ring
lemma Ei v w k p:J.step (v+w) k p=J.step v k p+J.step w k p:=by simp[step,Tg,D7];ring
lemma Sx v a k p:J.step (a•v) k p=C a*J.step v k p:=by simp[step,Tg,dJ];ring
lemma vt k p:J.step J.vQ k p=0:=by simp only[step,Tg,H];ring
def f0 v:=-d v J.F
def snd v w:=J.step v 1 (J.f0 w)
def th u v w:=J.step u 3 (J.snd v w)
lemma XJ v w:J.snd v w=J.snd w v:=by
 simp[snd,step,f0,Tg,H,map_neg,cO,wa w v,wa J.vQ v,wa J.vQ w]
 ring
lemma TS u v w:J.th u v w=J.th v u w:=J.Om u v 1 _
lemma TD u v w:J.th u v w=J.th u w v:=by rw[th,J.XJ v w];rfl
variable{D k:Nat}{p:P2}{o u v:V}
lemma Hb(h:B0 J.F D):B0 J.H D:=h.d2 _
lemma JU(h:B0 J.F D)(v:V)(P:B0 p k):B0 (J.Tg v p) (D+k):=((J.Hb h).mul (P.d2 v)).sub ((h.d2 v).mul (P.d2 _))
lemma Bb(h:B0 J.F D) v (j:B0 p (k*D)):B0 (J.step v k p) ((k+2)*D):=by
 apply B0.sub
 ·exact((J.Hb h).mul (J.JU h v j)).mono (by nlinarith)
 ·exact(((J.JU h v (J.Hb h)).N6 k).mul j).mono (by nlinarith)
lemma db(h:B0 J.F D) v w:B0 (J.snd v w) (3*D):=J.Bb h v (by rw[one_mul];exact(h.d2 w).neg)
lemma Tb(h:B0 J.F D) u v w:B0 (J.th u v w) (5*D):=J.Bb h u (J.db h v w)
lemma Bv:J.f0 J.vQ=-J.H:=rfl
lemma Kr u v:J.f0 (u+v)=J.f0 u+J.f0 v:=by simp[f0,D7];ring
lemma Ai u a:J.f0 (a•u)=C a*J.f0 u:=by simp only[f0,dJ];ring
lemma snd_add u v w:J.snd (u+v) w=J.snd u w+J.snd v w:=J.Ei ..
lemma Ya u w a:J.snd (a•u) w=C a*J.snd u w:=J.Sx ..
lemma JJ w:J.snd J.vQ w=0:=J.vt ..
lemma Tz u v w x:J.th (u+v) w x=J.th u w x+J.th v w x:=J.Ei ..
lemma TI u w x a:J.th (a•u) w x=C a*J.th u w x:=J.Sx ..
lemma tZ v w:J.th J.vQ v w=0:=J.vt ..
lemma oq(h:aG o v J.F=0) k p:aG o v (J.step v k p)=(aG o v J.H)^2*Pd (aG o v p) -(k:uK)*aG o v J.H*Pd (aG o v J.H)*aG o v p:=by
 simp[step,Tg,map_sub,map_mul,map_natCast,zD h,Zl]
 ring
lemma AP(h:aG o v J.F=0) k(j:aG o v p=0):aG o v (J.step v k p)=0:=by rw[J.oq h,j,map_zero];ring
lemma AO(h:aG o v J.F=0):aG o v (J.f0 v)=0:=by rw[f0,map_neg,zD h,neg_zero]
lemma a5(h:aG o v J.F=0):aG o v (J.snd v v)=0:=J.AP h 1 (J.AO h)
lemma Ah(h:aG o v J.F=0):aG o v (J.th v v v)=0:=J.AP h 3 (J.a5 h)
end cH
end
section
def SW u v w:=∀x:V,∃a b c:Real,x=a•u+b•v+c•w
def WC F x v w:=aG x w F=0∧∀a:Real,w≠a•v
def uY F D o v:=aG o v F=0∧∀p:P2,B0 p (12*D)-> (∀(t:Real)(w:V),WC F (o+t•v) v w->eval (o+t•v) p=0)-> aG o v p=0
namespace cH
variable(J:cH)
def qx v w:=4*(J.th v v v*J.snd v w*J.snd v w) -6*(J.snd v v*J.th w v v*J.snd v w)+3*(J.snd v v*J.snd v v*J.th w w v)
lemma flx{D}(h:B0 J.F D) v w:B0 (J.qx v w) (11*D):=by
 apply B0.add
 ·apply B0.sub
  ·simpa only[NN] using ((((J.Tb h v v v).mul (J.db h v w)).mul (J.db h v w)).N6 4).mono (by omega)
  ·simpa only[NN] using ((((J.db h v v).mul (J.Tb h w v v)).mul (J.db h v w)).N6 6).mono (by omega)
 ·simpa only[NN] using ((((J.db h v v).mul (J.db h v v)).mul (J.Tb h w w v)).N6 3).mono (by omega)
lemma SND v w (a b c:Real):J.snd (a•v+b•w+c•J.vQ) (a•v+b•w+c•J.vQ)=C a^2*J.snd v v+2*C a*C b*J.snd v w+C b^2*J.snd w w:=by
 simp only[snd_add,Ya,JJ]
 rw[J.XJ v (_+_),J.XJ w (_+_)]
 simp only[snd_add,Ya,JJ,J.XJ w v]
 ring
lemma evl{x v w z:V}(s:SW v w J.vQ)(j:eval x J.H≠0) (W:aG x w J.F=0)(Z:WC J.F x w z):eval x (J.qx v w)=0:=by
 let⟨a,b,c,e⟩:=s z
 let⟨d,f⟩:=Z
 have A:a≠0:=by
  rintro rfl
  have H:=EA (J.AO d)
  rw[e,zero_smul,zero_add,J.Kr,J.Ai,J.Ai,J.Bv,map_add,map_mul,map_mul,map_neg,eval_C,eval_C,EA (J.AO W),mul_zero,zero_add] at H
  exact f b (by rw[e,((mul_eq_zero.1 H).rr (neg_ne_zero.2 j))];simp)
 have p:=EA (J.a5 d)
 have h:=EA (J.Ah d)
 rw[e,J.SND] at p
 rw[e,(λv w a b c=>(by
  simp only[Tz,TI,tZ]
  rw[J.TS v (_+_),J.TS w (_+_)]
  simp only[Tz,TI,tZ]
  have h (u z:V):J.th u z (a•v+b•w+c•J.vQ)=C a*J.th v u z+C b*J.th w u z:=by
   rw[J.TD u z _,J.TS u (_+_)]
   simp only[Tz,TI,tZ]
   ring
  simp only[h,J.TS v w,J.TD w v w,J.TD v v w]
  ring:J.th (a•v+b•w+c•J.vQ) (a•v+b•w+c•J.vQ) (a•v+b•w+c•J.vQ)=C a^3*J.th v v v+3*C a^2*C b*J.th w v v+3*C a*C b^2*J.th w w v+C b^3*J.th w w w))] at h
 simp only[map_add,map_mul,map_pow,map_ofNat,eval_C,EA (J.a5 W),EA (J.Ah W),mul_zero,add_zero] at p h
 have g:a*eval x (J.snd v v)+2*b*eval x (J.snd v w)=0:=by
  apply mul_left_cancel₀ A
  linear_combination p
 have i:a^2*eval x (J.th v v v)+3*a*b*eval x (J.th w v v)+3*b^2*eval x (J.th w w v)=0:=by
  apply mul_left_cancel₀ A
  linear_combination h
 simp only[qx,map_add,map_sub,map_mul,map_ofNat]
 apply mul_left_cancel₀ (pow_ne_zero 2 A)
 linear_combination 4*(eval x (J.snd v w))^2*i+(-6*a*eval x (J.th w v v)*eval x (J.snd v w)+3*(a*eval x (J.snd v v)-2*b*eval x (J.snd v w))*eval x (J.th w w v))*g
lemma xO{D}(f:B0 J.F D){o v w:V} (s:SW v w J.vQ)(a:eval o J.H≠0) (b:uY J.F D o w):aG o w (J.qx v w)=0:=by
 let e:=by
  refine b.2 _ (((J.Hb f).mul (J.flx f v w)).mono (by omega)) ?_
  intro t z Z
  rw[map_mul]
  by_cases h:eval (o+t•w) J.H=0
  ·exact mul_eq_zero_of_left h _
  rw[J.evl s h (AG b.1 t) Z,mul_zero]
 rw[map_mul] at e
 exact(mul_eq_zero.1 e).rl (λh=>a (EA h))
end cH
end
section
namespace cH
variable(J:cH)
lemma ON{x:V} w {p:P2} k l q (h:eval x p=0):eval x (J.step w (k+l) (p*q))=eval x (J.step w k p)*eval x q:=by rw[J.stp,map_add,map_mul,map_mul,h];ring
lemma twt{x:V}(w:V){p:P2} k l q (h:eval x p=0)(H:eval x (J.step w k p)=0):eval x (J.step w (k+l+2) (J.step w (k+l) (p*q)))=eval x (J.step w (k+2) (J.step w k p))*eval x q:=by
 rw[J.stp,J.Wp,map_add]
 conv_lhs=>
  lhs
  rw[show k+l+2=k+2+l by omega,J.ON w (k+2) l q H]
 rw[show k+l+2=k+(l+2) by omega,J.ON w k (l+2) _ h,H]
 ring
lemma Stp w k(n:Nat)[n.AtLeastTwo] p:J.step w k ((ofNat(n):P2)*p)=(ofNat(n):P2)*J.step w k p:=by simpa[NN] using J.STE w k (ofNat(n):Nat) p
lemma xb v w:J.qx v w=4*(J.th v v v*(J.snd v w*J.snd v w)) -6*(J.snd v v*(J.th w v v*J.snd v w))+3*(J.snd v v*(J.snd v v*J.th w w v)):=by simp[qx,mul_assoc]
lemma xF{o v w:V}(p:aG o v J.F=0)(W:aG o w J.F=0) (e:aG o w (J.qx v w)=0)(n:eval o (J.snd v w)≠0):2*eval o (J.step w 5 (J.th v v v))*eval o (J.snd v w)=3*(eval o (J.th w v v))^2:=by
 let h:=EA (J.AP W 11 e)
 let H:=EA (J.a5 p)
 simp only[J.xb,J.Wp,J.STP,J.Stp,map_add,map_sub,map_mul,map_ofNat] at h
 rw[J.ON w 5 6 _ (EA (J.Ah p)),J.ON w 3 8 _ H,J.ON w 3 8 _ H] at h
 simp only[map_mul,H,show J.step w 3 (J.snd v v)=J.th w v v from rfl] at h
 apply mul_left_cancel₀ (mul_ne_zero (show(2:Real)≠0 by norm_num) n)
 linear_combination h
lemma kO{o v w:V}(p:aG o v J.F=0)(W:aG o w J.F=0) (e:aG o w (J.qx v w)=0)(n:eval o (J.snd v w)≠0) (h:eval o (J.th w v v)=0):eval o (J.step w 7 (J.step w 5 (J.th v v v)))=0:=by
 have a:=EA (J.AP W 13 (J.AP W 11 e))
 have b:=EA (J.a5 p)
 have c:=EA (J.Ah p)
 have d:=by
  have H:=J.xF p W e n
  rw[h,zero_pow (by decide:2≠0),mul_zero] at H
  exact(mul_eq_zero.1 ((mul_eq_zero.1 H).rr n)).rl (by simp)
 simp only[J.xb,J.Wp,J.STP,J.Stp,map_add,map_sub,map_mul,map_ofNat] at a
 rw[J.twt w 5 6 _ c d,J.twt w 3 8 _ b h,J.twt w 3 8 _ b h] at a
 simp only[map_mul,b,h] at a
 apply mul_left_cancel₀ (mul_ne_zero (show(4:Real)≠0 by simp) (mul_ne_zero n n))
 linear_combination a
def wz v u:=2*(J.step v 5 (J.th v v u)*J.snd v u)-3*(J.th v v u*J.th v v u)
def ben v u:=J.step v 7 (J.step v 5 (J.th v u u))
lemma uW w v u:J.step w 5 (J.th v v u)=J.step v 5 (J.th v w u):=by
 rw[th,J.Om w v 3,J.TS v w u]
 rfl
abbrev Qu(u v:V):=show J.step u 5 _=_ by rw[J.uW,J.TD v u v]
variable{o v w u:V}{a b:Real}
lemma xS(V:aG o v J.F=0)(e:w=u+a•v+b•J.vQ):eval o (J.snd v w)=eval o (J.snd v u):=by
 rw[J.XJ v w,e]
 simp[snd_add,Ya,JJ,map_add,map_mul,EA (J.a5 V),J.XJ u v,mul_zero,add_zero]
lemma xh(V:aG o v J.F=0)(e:w=u+a•v+b•J.vQ):eval o (J.th w v v)=eval o (J.th v v u):=by
 rw[e]
 simp[Tz,TI,tZ,map_mul,EA (J.Ah V),J.TS u v,J.TD v u v,mul_zero,add_zero]
lemma xA(V:aG o v J.F=0)(e:w=u+a•v+b•J.vQ):eval o (J.step w 5 (J.th v v v))=eval o (J.step v 5 (J.th v v u)):=by
 rw[e]
 simp[Ei,Sx,vt,map_add,map_mul,EA (J.AP V 5 (J.Ah V)),J.Qu u v,mul_zero,add_zero]
lemma xV(V:aG o v J.F=0)(e:w=u+a•v+b•J.vQ) (t:aG o v (J.th v v u)=0):eval o (J.step w 7 (J.step w 5 (J.th v v v)))=eval o (J.ben v u):=by
 let c:=J.AP V 5 (J.Ah V)
 let h:eval o (J.step v 7 (J.step u 5 (J.th v v v)))=0:=by
  rw[J.Qu]
  exact EA (J.AP V 7 (J.AP V 5 t))
 let H:eval o (J.step u 7 _)=0:=by
  rw[J.Om u v 5]
  exact h
 rw[e]
 simp[Ei,Sx,vt,Wp,(λv k a p=>(by simp only[step,Tg,D5,d_C];ring:J.step v k (C a*p)=C a*J.step v k p)),map_add,map_mul,EA (J.AP V 7 c),h,H,(by rw[J.Qu,J.Om u v 5,J.uW];rfl:J.step u 7 (J.step u 5 (J.th v v v))=J.ben v u),mul_zero,add_zero]
end cH
end
end NY.GK
end
section
open Polynomial
open scoped Classical
namespace NY.GK
variable{p q H:uK}
lemma Kn(d:q≠0)(e:derivative p*q-p*derivative q=0):∃c:Real,p=C c*q:=by
 let g:=gcd p q
 let u:=p/g
 let v:=q/g
 have T:g≠0:=gcd_ne_zero_of_right d
 have b:g*u=p:=EuclideanDomain.mul_div_cancel' T (gcd_dvd_left p q)
 have a:g*v=q:=EuclideanDomain.mul_div_cancel' T (gcd_dvd_right p q)
 have m:IsCoprime u v:=isCoprime_div_gcd_div_gcd d
 have t:u.wronskian v=0:=by
  rw[←b,←a,derivative_mul,derivative_mul] at e
  unfold Polynomial.wronskian
  apply mul_left_cancel₀ (pow_ne_zero 2 T)
  linear_combination-e
 obtain⟨S,s⟩:=m.wronskian_eq_zero_iff.1 t
 have f:=PC S
 have V:=PC s
 have n:v.coeff 0≠0:=by
  grind
 refine⟨u.coeff 0/v.coeff 0,?_⟩
 rw[←b,←a]
 conv_lhs=>rw[f]
 conv_rhs=>rhs;rw[V]
 rw[mul_left_comm,←map_mul,div_mul_cancel₀ _ n]
def dd(H:uK)(k:Nat)(p:uK):uK:=H^2*derivative p-(k:uK)*H*derivative H*p
lemma Dds H k p q:dd H k (p-q)=dd H k p-dd H k q:=by simp[dd,map_sub];ring
lemma XA H k p:dd H k (p*H^k)=derivative p*H^(k+2):=by cases k with
 |zero=>simp[dd,mul_comm] |succ k=>
  rw[dd,derivative_mul,derivative_pow,tB,map_natCast,pow_succ H k]
  ring
lemma DA(a:H≠0){k}(e:dd H k p=0):∃c:Real,p=C c*H^k:=by
 apply Kn (pow_ne_zero k a)
 apply mul_left_cancel₀ (pow_ne_zero 2 a)
 let h:=XA H k 1
 simp[one_mul,derivative_one,zero_mul,dd] at h e
 linear_combination (H^k)*e-p*h
lemma DQ(h:H≠0){k}(e:dd H (k+2) (dd H k p)=0):∃a b:Real,p=(C a*X+C b)*H^k:=by
 let⟨a,A⟩:=DA h e
 let c:dd H k (p-C a*X*H^k)=0:=by
  rw[Dds,A,XA,derivative_C_mul,derivative_X]
  ring
 let⟨b,B⟩:=DA h c
 exact⟨a,b,by linear_combination B⟩
lemma qI(h:H≠0){k} (e:dd H (k+2+2) (dd H (k+2) (dd H k p))=0):∃a b c:Real,p=(C a*X^2+C b*X+C c)*H^k:=by
 let⟨a,b,A⟩:=DQ h e
 let Q:=C (a/2)*X^2+C b*X
 let d:derivative Q=C a*X+C b:=by
  let T:(2:uK)*C (a/2)=C a:=by
   rw[←map_ofNat C 2,←map_mul];congr 1;ring
  simp only[Q,map_add,derivative_C_mul,derivative_pow,derivative_X,rS,pow_one,NN,map_ofNat]
  linear_combination X*T
 obtain⟨c,T⟩:=DA h (show dd H k (p-Q*H^k)=0 by rw[Dds,A,XA,d,sub_self])
 grind
lemma ddr{u v}(V:v≠0) (h:dd H 3 u=v)(e:2*dd H 5 v*u=3*v^2):∃a:Real,(X-C a)*v+2*u*H^2=0:=by
 let R:=X*v+2*u*H^2
 let w:derivative R*v-R*derivative v=0:=by
  simp only[R,derivative_mul,map_add,derivative_X,derivative_pow,rS,pow_one,NN,map_ofNat,derivative_ofNat]
  simp[dd,NN] at h e
  linear_combination 2*v*h-e
 let⟨a,A⟩:=Kn V w
 grind
lemma ddX H p k(a:Real):dd H k ((X-C a)*p)=(X-C a)*dd H k p+H^2*p:=by rw[dd,derivative_mul,map_sub,derivative_X,derivative_C,dd];ring
lemma dds(d:H≠0)(f:dd H 1 p≠0) (g:2*dd H 5 (dd H 3 (dd H 1 p))*dd H 1 p=3*(dd H 3 (dd H 1 p))^2):∃a b c e:Real,a*e-b*c≠0∧C e*p-C b*H=X*(C a*H-C c*p)∧C a*H-C c*p≠0:=by
 by_cases q:dd H 3 (dd H 1 p)=0
 ·let⟨a,b,P⟩:=DQ d (k:=1) q
  rw[pow_one] at P
  let A:a≠0:=by
   intro h
   subst a
   simp only[map_zero,zero_mul,zero_add] at P
   exact f (by rw[P,dd,derivative_C_mul,cO];ring)
  refine⟨a,b,0,1,by simpa,?_,?_⟩
  ·rw[P,map_one,map_zero];ring
  ·simpa only[map_zero,zero_mul,sub_zero] using mul_ne_zero (C_ne_zero.2 A) d
 let⟨r,i⟩:=ddr q rfl g
 let z:dd H 3 (dd H 1 ((X-C r)*p))=0:=by
  rw[ddX,show 3=1+2 by decide]
  let D (a b:uK):dd H (1+2) (a+b)=dd H (1+2) a+dd H (1+2) b:=by
   simp only[dd,map_add];ring
  rw[D,ddX,(λH p k=>(by simp only[dd,derivative_mul,derivative_pow,rS,pow_one,map_ofNat,tC,NN];ring:dd H (k+2) (H^2*p)=H^2*dd H k p))]
  linear_combination i
 let⟨a,b,P⟩:=DQ d (k:=1) z
 rw[pow_one] at P
 let n:C a*H-C 1*p≠0:=by
  intro h
  rw[map_one,one_mul,sub_eq_zero] at h
  apply f
  rw[←h,dd,derivative_C_mul,cO];ring
 refine⟨a,b,1,-r,?_,?_,n⟩
 ·intro h
  have B:b=-a*r:=by linarith
  apply n
  apply mul_left_cancel₀ (X_sub_C_ne_zero r)
  rw[B,map_mul,map_neg] at P
  rw[map_one]
  linear_combination-P
 ·rw[map_neg,map_one]
  linear_combination P
end NY.GK
end
section
open Finset MvPolynomial
open scoped Classical
namespace NY.GK
section
variable{D:Nat}{F p:P2}{o v w u h:V}{T:Finset Real}{W:Real->V}
section
lemma i7{p}(P:B0 p D)(H:D<#T) (e:∀t∈T,eval (o+t•v) p=0):aG o v p=0:=by
 apply Pz _ (f:=λt:T=>(t:Real)) Subtype.val_injective
 ·intro t
  rw[Ev];exact e _ t.2
 ·rw[cC]
  exact(P.Ug o v).tl H
lemma yg(P:B0 p D)(b:aG o v p≠0)(T:Finset Real):∃S⊆T,#T<=#S+D∧∀t∈S,eval (o+t•v) p≠0:=by
 let S:=T.filter (λt=>eval (o+t•v) p≠0)
 let hs:S⊆T:=Ff _ T
 let d:#(T \ S)<=D:=by
  by_contra! h
  apply b (i7 P h ?_)
  intro t H
  let⟨a,n⟩:=mem_sdiff.1 H
  exact by_contra λe=>n (Fm.2 ⟨a,e⟩)
 grind
lemma uY.s5(b:uY F D o v){a:Real}(A:a≠0):uY F D o (a•v):=by
 refine⟨gv b.1 a,λp hp h=>gv (b.2 p hp ?_) a⟩
 intro t z Z
 have e:o+t•v=o+(t/a)•a•v:=by rw[smul_smul,div_mul_cancel₀ _ A]
 rw[e] at Z⊢
 exact h _ z ⟨Z.1,λc hc=>Z.2 (c*a) (by rwa[smul_smul] at hc)⟩
structure Fan(F:P2)(D:Nat)(o v:V)(T:Finset Real)(W:Real->V):Prop where
 bC:aG o v F=0
 m9:14*D<#T BY:∀t∈T,uY F D (o+t•v) (W t)
 o1:∀t∈T,∀a:Real,W t≠a•v
namespace cH
variable(J:cH)
lemma Nk(s:SW v u J.vQ)(V:aG o v J.F=0) (d:eval o J.H≠0)(W:WC J.F o v w):∃a b l:Real,l≠0∧l•w=u+a•v+b•J.vQ:=by
 let⟨a,b,c,e⟩:=s w
 let B:b≠0:=by
  intro rfl
  let H:=EA (J.AO W.1)
  rw[e,zero_smul,add_zero,J.Kr,J.Ai,J.Ai,J.Bv,map_add,map_mul,map_mul,map_neg,eval_C,eval_C,EA (J.AO V),mul_zero,zero_add] at H
  exact W.2 a (by rw[e,(mul_eq_zero.1 H).rr (neg_ne_zero.2 d)];simp)
 refine⟨b⁻¹*a,b⁻¹*c,b⁻¹,inv_ne_zero B,?_⟩
 rw[e,smul_add,smul_add,inv_smul_smul₀ B,smul_smul,smul_smul]
 abel
lemma Je{k:Nat}(f:B0 J.F D) (M:SW v u J.vQ)(m:Fan J.F D o v T W) (d:aG o v J.H≠0)(n:aG o v (J.snd v u)≠0) (C:B0 p k)(K:k<=10*D) (t7:∀(t a b:Real)(w:V),uY J.F D (o+t•v) w->SW v w J.vQ->w=u+a•v+b•J.vQ->eval (o+t•v) J.H≠0->eval (o+t•v) (J.snd v u)≠0->eval (o+t•v) p=0):aG o v p=0:=by
 have hg:=m.m9
 have e:aG o v (J.H*J.snd v u*p)=0:=by
  refine i7 (T:=T) (((J.Hb f).mul (J.db f v u)).mul C) (by omega) ?_
  intro t c
  rw[map_mul,map_mul]
  by_cases S:eval (o+t•v) J.H=0
  ·simp[S]
  by_cases j:eval (o+t•v) (J.snd v u)=0
  ·simp[j]
  obtain⟨a,b,l,L,e⟩:=J.Nk M (AG m.bC t) S (w:=W t) ⟨(m.BY t c).1,m.o1 t c⟩
  rw[t7 _ _ _ _ ((m.BY t c).s5 L) (by
   intro x
   obtain⟨r,s,t,rfl⟩:=M x
   exact⟨r-s*a,s,t-s*b,by rw[e];module⟩) e S j,mul_zero]
 rw[map_mul,map_mul] at e
 exact(mul_eq_zero.1 e).rl (mul_ne_zero d n)
abbrev Os(h:aG o v J.F=0)(k:Nat)(p:P2):=show _=dd _ k _ from J.oq h k p
abbrev kz(f:B0 J.F D)(M:SW v u J.vQ) (L:Fan J.F D o v T W)(i:aG o v J.H≠0) (n:aG o v (J.snd v u)≠0):=by
 let g:aG o v (J.wz v u)=0:=J.Je f M L i n (by
   apply B0.sub
   ·simpa only[NN] using (((J.Bb f v (J.Tb f v v u)).mul (J.db f v u)).N6 2).mono (show(5+2)*D+3*D<=10*D by omega)
   ·simpa only[NN] using (((J.Tb f v v u).mul (J.Tb f v v u)).N6 3).mono (show 5*D+5*D<=10*D by omega)) le_rfl (λt _ _ _ B d m j k=>(let l:=AG L.bC t;by
     have h:=J.xF l B.1 (J.xO f d j B) ((J.xS l m).trans_ne k)
     rw[J.xA l m,J.xS l m,J.xh l m] at h
     simp[wz,map_mul,map_ofNat]
     linear_combination h))
 rw[snd,J.Os L.bC] at n
 apply dds i n
 simp[wz,th,snd,map_sub,map_mul,map_ofNat,J.Os L.bC] at g
 linear_combination g
end cH
end
end
end NY.GK
end
end

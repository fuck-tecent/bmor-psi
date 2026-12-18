import Mathlib
import Conjectures.Erdos.P98.Part7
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
open Finset WithZero
open scoped Classical
namespace NY.SH
open NY.RD (Pt Q det lK Sg)
open NY.Ph NY.Sw NY.Sw.oo
variable{E F:Type}[Field E][Field F]{S:SG E F}{f:cH E} {X Y U V P:Finset Complex}{n C B T K M N L H d p k m Z W:Nat} {D:Finset Real}{J J':Finset P1}
variable {v : Valuation E ℤᵐ⁰} {r t w : ℤᵐ⁰}
section
variable{I J₁ J₂ I':Bc}
section
variable{i j:Nat}
section
variable {s : ℕ → ℤᵐ⁰}
lemma Gr.tJ{A A':Finset Complex}(h:Gr P D n C B Z W)(G:Ti v f P A A' n T r I J₁ J₂) (g:0<T)(e:kR v f A A' n T s) (w:LF (tW T m)<=W)(H:i<=m):0<t4 r s i:=by
 unfold t4
 split
 ·exact zero_lt_one
 exact mul_pos G.pos ((e i).pos G.Vp (h.sZb w g H))
end
end
section
variable {i j : ℕ} {ρ : ℕ → ℤᵐ⁰}
structure Zh(X:Finset Complex)(g:Nat->Complex->Set Complex)(n T m:Nat):Prop where
 d1:n<=2*T*#X f0:∀x∈X,∀y∈X,g 0 x=g 0 y
 Vs:∀i j,i<=j->j<=m->∀x y,g j x=g j y->g i x=g i y
 Drp:∀i< m,∃U⊆X,T*#U<=#X∧∀x∈X,x∉U->T*wJ X (g (i+1)) (g (i+1) x)<=wJ X (g i) (g i x)
 sld:Gl X (g m) n (LF (tW T m))
def KG v (f : cH E) I J₁ J₂ (θ : ℕ → ℤᵐ⁰)
 j := c0 (gV v f I J₁ J₂) (θ j)
lemma Ti.i1 {A A' : Finset Complex} {x y} (g : Ti v f P A A' n T r I J₁ J₂) (H : ℕ → ℤᵐ⁰)
    (h : x ∈ I.pG) (e : y ∈ I.pG) :
    KG v f I J₁ J₂ (t4 r H) 0 x = KG v f I J₁ J₂ (t4 r H) 0 y := by
  simp only [KG,t4,if_true]
  apply(Dq zero_lt_one).2
  exact((g.uw _ _).t (g.i.c5 _ h _ e)).tl
    (by rw [sq];exact((mul_lt_mul_of_pos_right g.lt g.pos).trans_eq (one_mul _)).t g.lt)
lemma Xb{g l:Complex->Set Complex}(o:0<T)(h:T<=K) (u:K^2<=L)(q:∀x,L*wJ X g (g x)<n)(x:Complex) (e:n<=K*wJ X l (l x)):T*wJ X g (g x)<=wJ X l (l x):=by
 apply No _ (o.te h)
 rw[←mul_assoc]
 exact(Nl _ ((Nm _ h).t ((sq _).ge.t u))).t ((q x).le.trans e)
lemma yw(h:0<T)(H:0< i):2*T*(2*T)<=tW T i:=by
 rw[←sq]
 exact(Np (TW.t u8) 2).t ((Tx h 0).t (Tm h H))
lemma Gr.drp{A A':Finset Complex}(h:Gr P D n C B Z W)(H:Ti v f P A A' n T r I J₁ J₂)
  (O:v 2=1)(u:Z<=T)(e:kR v f A A' n T ρ)
  (w:LF (tW T m)<=W)(q:X⊆I.pG)(V:n<=2*T*#X)
  (Q:i< m):let g:=KG v f I J₁ J₂ (t4 r ρ)
  ∃U⊆X,T*#U<=#X∧∀x∈X,x∉U->T*wJ X (g (i+1)) (g (i+1) x)<=wJ X (g i) (g i x):=by
 intro g
 have o:0<T:=lt_of_lt_of_le (by decide) (h.T4.t u)
 have E (x:Complex):tW T (i+1)*wJ X (g (i+1)) (g (i+1) x)<n:=by
  simp only[g,KG,t4,if_neg (tn i)]
  exact(let b:=ρ i.succ;let c:=(e _).pos H.Vp (h.sZb w o Q);let d:=e _;show(tW T i.succ)*wJ X (c0 (gV v f I J₁ J₂) (r*b)) (c0 (gV v f I J₁ J₂) (r*b) x)<n by
   let a:=c0 (gV v f I J₁ J₂) (r*b)
   let U:=X.filter (λy=>a y=a x)
   have e:U⊆I.pG:=(Ff ..).t q
   refine d.Kw h.pos (H.i.wH.imp (λh=>e.t h) (λh=>e.t h)) ?_
   intro y G z O
   have g:a y=a z:=(Fm.1 G).2.t (Fm.1 O).2.s
   exact(mul_lt_mul_iff_right₀ H.pos).1
    ((H.l7 y z).tl ((Dq (mul_pos H.pos c)).1 g)))
 have k:=Xb (l:=g i) o (Ts.t u8) (Tx o i) E
 by_cases p:i=0
 ·subst i
  refine⟨∅,eS _,by simp,?_⟩
  intro x G _
  have s:wJ X (g 0) (g 0 x)=#X:=congrArg ir (FO (λy hy=>H.i1 ρ (q hy) (q G)))
  exact k x (by rw[s];exact V.t (Nl _ (TW.t u8)))
 have S:TK X (g i) n (tW T i) (LF (tW T i)):=by
  simp only[g,KG,t4,if_neg p]
  exact(h.TQ H O (u.t Ts)
   ((Qm (Tm o Q.le)).t w) Ts
   ((e _).pos H.Vp (h.sZb w o Q.le)) (e _)).sub q
 let U:=sY X (g i) n (LF (tW T i))
 refine⟨U,Ff ..,?_,?_⟩
 ·apply No _ (show 0<2*T by omega)
  rw[←mul_assoc]
  have s:=(Nm (2*T) (by omega:T<=2*T)).t (yw o (nZ p))
  exact(Nl _ s).t ((S.Iy h.pos).le.trans V)
 intro x q p
 exact k x (le_of_not_gt (λs=>p (Fm.2 ⟨q,s⟩)))
lemma Gr.p6{A A':Finset Complex}(h:Gr P D n C B Z W)(Q:Ti v f P A A' n T r I J₁ J₂) (g:v 2=1)(G:Z<=T)(e:kR v f A A' n T ρ) (hw:LF (tW T m)<=W)(hm:0< m):∃U⊆I.pG,Zh U (KG v f I J₁ J₂ (t4 r ρ)) n T m:=by
 have q:0<T:=lt_of_lt_of_le (by decide) (h.T4.t G)
 have t (i)(hi:i<=m):=(e i).pos Q.Vp (h.sZb hw q hi)
 have S:TK I.pG (KG v f I J₁ J₂ (t4 r ρ) m) n (tW T m) (LF (tW T m)):=by
  rw[KG,t4,if_neg hm.ne']
  exact h.TQ Q g (G.t Ts) hw Ts (t m le_rfl) (e _)
 obtain⟨U,J,K,k⟩:=S.uk h.pos Q.i.d1 TW
 refine⟨U,J,K,λx hx y hy=>Q.i1 ρ (J hx) (J hy),?_,λi hi=>h.drp Q g G e hw J K hi,k⟩
 intro i j o O x y s
 exact(Dq (h.tJ Q q e hw (o.t O))).2 (((Dq (h.tJ Q q e hw O)).1 s).te (Q.TZ q e o))
end
section
open Filter
open NY.Sign (BD step pT Hw Ld)
variable{i j s e:Nat}
def bR Z:=LD ((Lq Z+Z)^2)
def d5 s:=gS s/512
def t9 T s:=LF (tW T (d5 s))
lemma bh:Z<=bR Z:=(ND ..).t ((gw (by decide:0<2)).t u4)
lemma Bp:RD.P2 bR:=by
 have h:=RD.P2.pow 2 ((EY (RD.P2.pow _ RD.P2.id):RD.P2 Lq).add RD.P2.id)
 unfold bR LD lq lQ
 exact RD.P2.pow _ (RD.P2.pow _ (RD.P2.pow _ (RD.P2.pow _ h)))
lemma Bw i j:gS (i^j)<=gS i*j+1:=by
 let h:i^j<=2^(gS i*j):=by
  rw[pow_mul]
  exact Np (log_lt_self _).le _
 apply(Sign.LN h).t
 rw[gS,nw (by decide:1<2)]
lemma tny(w:Sign.Wn n s):gS s<=Ty n∧Ty n<=10*gS s:=have hu:=(Sign.LN w.uw).t (Bw _ _);have h:0<gS s:=Nc _;⟨Sign.LN ((gw (by decide:0<8)).t w.l7),by unfold Ty;omega⟩
lemma DW s:512*d5 s<=gS s:=Nv ..
lemma qh s:gS s<512*(d5 s+1):=by unfold d5;omega
lemma Te(q:0<T)(S:512<=gS s)(p:gS (2*T)<=2^(d5 s)):t9 T s<=2^s:=by
 apply(LZ (q.te Ts)).t
 unfold tW
 refine(Np (Np (log_lt_self (2*T)).le _) (2^120)).t ?_
 rw[←pow_mul,←pow_mul]
 apply NL (by simp)
 apply(Nl _ p).t
 rw[←mul_assoc,←pow_add,←pow_add]
 let G:=DW s
 have o:d5 s+128*d5 s+120<gS s:=by omega
 exact(NL (by simp) (nf o)).t (Nw _ (by rintro rfl;revert S;decide))
lemma zg a:∀ᶠ i in FT,a*gS i<=i:=by
 filter_upwards[Ld.e (Fg (2*a)),Ld.e (Sign.py 2),FE 0] with i H p g
 let h:2^gS i<=2*i:=by
  unfold gS
  rw[pow_succ']
  exact Nm _ (Nw _ g.ne')
 apply No _ (by decide:0<2)
 rw[←mul_assoc]
 exact(Nl _ H).t ((sq _).ge.t (p.t h))
lemma oY{g:Nat->Nat}(G:RD.P2 g)(a:Nat):∀ᶠ n in FT,a*gS (g (Ty n))<=d5 (step n):=by
 let⟨d,h⟩:=G
 filter_upwards[Hw,Tt.e (Fg 2),Tt.e (zg _)] with n w O q
 let o:=(Sign.LN (h _ O)).t (Bw ..)
 let hl:=(tny w).2
 let hu:0<gS (Ty n):=Nc _
 apply nf
 apply tL (a:=5120)
 calc _<=5120*(a*(gS (Ty n)*(d+1))):=Nm _ (Nm _ (o.t (by rw[mul_add,mul_one];omega)))
  _=5120*a*(d+1)*gS (Ty n):=by ring
  _<_:=q.tl (by have:=qh (step n);omega)
abbrev By:=show ∀ᶠ n in FT,_ by
 filter_upwards[Tt.e (FE 0),(Ld.cp pT).e (Fg 512),oY ((RD.P2.c2 2).mul Bp) 1] with n g h T
 rw[one_mul] at T
 exact Te (g.te bh) h (T.t (Nf (n:=_)).le)
lemma DX:fL (λn=>d5 (step n)) FT FT:=by
 apply tendsto_atTop.2
 intro i
 filter_upwards[(Ld.cp pT).e (Fg (512*i))] with n h
 change 512*i<=gS (step n) at h
 unfold d5
 omega
lemma Rb(n:Nat):2^step n<=oO n:=NL (by simp) (gw (by decide:0<4))
lemma wA(w:Sign.Wn n s)(P:BD s p):4*((2^s)*(2^s))<p:=by
 have o:=ud (by have:=w.rg;omega:2<=s) (by decide:2<6)
 have hs:=gw (K:=s) (by decide:0<2)
 have h:2*s+2<s^6:=by
  have:=w.rg
  have g:4*s<=s^2:=by rw[sq];exact Nl _ (by omega)
  omega
 apply lt_of_lt_of_le _ P.l7
 rw[show(4:Nat)=2^2 from rfl,←pow_add,←pow_add]
 exact Nh (by simp) (by omega)
end
section
variable {θ : ℕ → ℤᵐ⁰} {δ δ' δ'' : ℂ → ℂ → ℤᵐ⁰}
def LA δ (θ : ℕ → ℤᵐ⁰) i := c0 δ (θ i)
structure T5 (v : Valuation E ℤᵐ⁰) (f : cH E) (P X Y U : Finset ℂ) (n T m : ℕ)
    (θ : ℕ → ℤᵐ⁰) (δ : ℂ → ℂ → ℤᵐ⁰) : Prop where
  sub : X ⊆ P
  pos : ∀ i ≤ m, 0 < θ i
  A2 : Antitone θ
  p6 : Zh X (LA δ θ) n T m
  t7 : ∀ x y, ∀ i ≤ m, LA δ θ i x = LA δ θ i y ↔ δ x y < θ i
  wk : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ Y ∪ U, v (Dd f x y z) ≤ δ x y
  Lea : ∀ x ∈ X, ∀ y ∈ X, 0 < δ x y → KL v f Y x y (δ x y) ∨ KL v f U x y (δ x y)
lemma KL.sub{x y}(h:KL v f X x y t)(i:Y⊆X):KL v f Y x y t:=by let⟨a,e,g⟩:=h;exact⟨a,e,λz j=>g z (i j)⟩
lemma T5.f1(h:T5 v f P X Y U n T m θ δ):T5 v f P X U Y n T m θ δ:=⟨h.sub,h.pos,h.A2,h.p6,h.t7,by rw[uC];exact h.wk,λ_ g _ i e=>(h.Lea _ g _ i e).symm⟩
lemma Ti.tre{A A':Finset Complex}(h:Ti v f P A A' n T r I J₁ J₂)(j:X⊆I.pG) (G:Y⊆J₁.pG)(u:U⊆J₂.pG)(p:Zh X (KG v f I J₁ J₂ θ) n T m) (s:∀i≤ m,0<θ i)(O:Antitone θ):T5 v f P X Y U n T m θ (gV v f I J₁ J₂):=by
 refine⟨j.t h.sub,s,O,p,λ_ _ _ hi=>Dq (s _ hi),?_,λ_ e _ g ht=>(h.Lea (j e) (j g) ht).imp (λq=>q.sub G) (λq=>q.sub u)⟩
 intro x e y g z o
 rcases fU.1 o with o|o
 ·exact h.wk (j e) (j g) (G o)
 rw[gj]
 exact h.swap.rB.wk (j e) (j g) (u o)
def XF v P n T m :=
  ∃ (f : cH E) (X Y U : Finset ℂ) (θ : ℕ → ℤᵐ⁰) (δ δ' δ'' : ℂ → ℂ → ℤᵐ⁰),
    T5 v f P X Y U n T m θ δ ∧ T5 v f P Y U X n T m θ δ' ∧ T5 v f P U X Y n T m θ δ''
lemma Gr.for(h:Gr P D n C B Z W)(hf:F1 f P)(e:S.v 2=1) (hd:DU S f P n (Lq Z))(hw:LF (tW (bR Z) m)<=W)(G:0< m):XF S.v P n (bR Z) m:=by
 obtain⟨g,A,T,t⟩:∃(g:cH E)(A T:Finset Complex),BC S.v g P A T n (Lq Z):=by
  obtain⟨R,V,G,i,J,K,k⟩:=hd
  let L:=mK S f R
  let l (x:Complex):=V.filter (λy=>L y=L x)
  have O (z)(x)(e:x∈l z)(y)(j:y∈l z):r6 S.v (Rc f R) x y<1:=by
   obtain⟨e,O⟩:=Fm.1 e
   obtain⟨j,a⟩:=Fm.1 j
   exact G.eR e j (O.t a.s)
  refine⟨Rc f R,l i.1,l i.2,hf.re R,⟨O _,O _,?_⟩,(Ff ..).t G.sub,(Ff ..).t G.sub,K,k⟩
  intro x e y j
  obtain⟨e,b⟩:=Fm.1 e
  obtain⟨j,c⟩:=Fm.1 j
  obtain⟨o,q,_⟩:=G.d7 e j
  have d:Q (L x-L y)≠0:=by rw[b,c];exact(Fm.1 J).2
  rw[←S.nz,←S.nz,o,q]
  exact⟨left_ne_zero_of_mul d,right_ne_zero_of_mul d⟩
 obtain⟨r,I,J₁,J₂,F⟩:=h.TRI (t.r5 (NR _ Z)) e (ND _ _) (Ts.t (u8.t hw))
 obtain⟨H,j⟩:∃H,kR S.v g A T n _ H:=by
  have g (j):=(F.SEE.i6 (Ts (i:=j))).qL h.pos
  choose H e using g
  exact⟨H,e⟩
 have o:=bh (Z:=Z)
 obtain⟨X,O,M⟩:=h.p6 F e o j hw G
 obtain⟨Y,p,v⟩:=h.p6 F.rB e o j hw G
 obtain⟨U,K,w⟩:=h.p6 F.rB.rB e o j hw G
 have u:=lt_of_lt_of_le (by decide:0<2) (h.T4.t o)
 have s (i)(J:i<=m):=h.tJ F u j hw J
 have q:Antitone _:=λ_ _ J=>F.TZ u j J
 exact⟨g,X,Y,U,_,_,_,_,F.tre O p K M s q,F.rB.tre p K O v s q,F.rB.rB.tre K O p w s q⟩
end
section
open Filter
open NY.Sign (BD step pT Hw Ld)
variable{i j s e:Nat}
lemma twg(Q:0<C) d:∃B,∀ᶠ n in FT,∀(P:Finset Complex)(D:Finset Real),SP P D n C->DG.Gn P->Gr P D n C B (Ty n) (oO n)∧t9 (bR (Ty n)) (step n)<=2^step n∧∃p,BD (step n) p∧4*(2^step n*2^step n)<p∧∀{E F:Type}[Field E][Field F][Fintype F](S:SG E F)(f:cH E),ringChar F=p->rW S f P p d->F1 f P->XF S.v P n (bR (Ty n)) (d5 (step n)):=by
 let⟨B,O⟩:∃B,∀ᶠ n in FT,∀(P:Finset Complex)(D:Finset Real),SP P D n C->DG.Gn P->Gr P D n C B (Ty n) (oO n)∧∃p,BD (step n) p/\∀{E F:Type}[Field E][Field F][Fintype F](S:SG E F)(f:cH E),ringChar F=p->rW S f P p d->F1 f P->DU S f P n (Lq (Ty n)):=by
  obtain⟨b,q,i⟩:=we
  obtain⟨B,x⟩:=Lb.IZ Q
  refine⟨B,?_⟩
  filter_upwards[Hw,x,i,qk Q (d+1) b q,Tt.e (Fg (1000000+B+C+uo C (d+1))),pT.e (FE (2*(1+(1+d*2)*2*13)))]
   with n T u c t hm s
  intro P D h a
  have J:Ty n<=oO n:=by
   have j:Ty n<=gS n:=ts (tG 2 (tn _))
   exact j.t (T.uw.t ((p4 T.pos q).t c.oO))
  have w:Gr P D n C B (Ty n) (oO n):=⟨h,Yy h (u _ _ h a),Sign.Qf h (u _ _ h a),by omega,by omega,by omega,le_rfl,(Gi T).1,J⟩
  obtain⟨p,K,k⟩:=t P D h a
  refine⟨w,p,K,?_⟩
  intro E F _ _ _ S f o z L
  have g:=bd T K s o z c.oO
  have hu':=g.S5
  obtain⟨Y,y,l,O⟩:=k S f (by omega) L.ok
  rcases w.Ia (S:=S) L y g (l.t (Nl _ (by omega))) c with
   ⟨R,hR⟩|he'
  ·exact(O R hR).elim
  exact he'.mono y le_rfl
 refine⟨B,?_⟩
 filter_upwards[O,By,DX.e (FE 0),Hw] with n A q s T
 intro P D e H
 let⟨h,p,K,k⟩:=A P D e H
 let g:=wA T K
 refine⟨h,q,p,K,g,?_⟩
 intro E F _ _ _ S f o I L
 let G:0<2^step n*2^step n:=by positivity
 exact h.for L (twV S (by omega)) (k S f o I L) (q.t (Rb n)) s
end
end
end NY.SH
end
section
open Finset WithZero
open scoped Classical
namespace NY.Flw
open NY.SH NY.Ph NY.Sw NY.Sw.oo
section
variable{α β γ η:Type}{X U V:Finset α}{Y:Finset β}{R:Finset γ} {a b c t u:Real}{m n p k:Nat}{f g:α->Real}{x y:α}
def av(X:Finset α)(f:α->Real):Real:=(∑x∈X,f x)/(#X:Real)
def f3(p:Prop):Real:=if p then 1 else 0
def UT(f:α->Real):=∀x,0<=f x∧f x<=1
lemma lU{p}(P:p):f3 p=1:=if_pos P
lemma gf{p}(P:¬p):f3 p=0:=if_neg P
lemma lB p:0<=f3 p∧f3 p<=1:=by unfold f3;split<;>simp
lemma vf(X:Finset α) p[DecidablePred p]:av X (λx=>f3 (p x))=(#(X.filter p):Real)/#X:=by
 unfold av
 congr 1
 rw[←sum_boole (R:=Real) p X]
 exact fc rfl (λx _=>by by_cases h:p x<;>simp[f3,h])
lemma dr(h:X.Nonempty):(0:Real)<#X:=by exact_mod_cast fC.2 h
lemma aq(h:∀x∈X,f x=g x):av X f=av X g:=congrArg (λr:Real=>r/#X) (fc rfl h)
lemma AV(h:∀x∈X,f x<=g x):av X f<=av X g:=div_le_div_of_nonneg_right (Fs h) (by simp)
lemma vN(h:∀x∈X,0<=f x):0<=av X f:=div_nonneg (sg h) (by simp)
lemma Av(h:X.Nonempty) a:av X (λ_=>a)=a:=by rw[av,FN,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (dr h).ne']
lemma Au(H:X.Nonempty)(h:∀x∈X,f x<=a):av X f<=a:=(AV (g:=λ_=>a) h).trans_eq (Av H a)
lemma aW(H:X.Nonempty)(h:∀x∈X,a<=f x):a<=av X f:=(Av H a).s.le.trans (AV h)
lemma AA(X:Finset α) f g:av X (λx=>f x+g x)=av X f+av X g:=by rw[av,Fd,add_div];rfl
lemma vb(X:Finset α) f g:av X (λx=>f x-g x)=av X f-av X g:=by rw[av,tb,sub_div];rfl
lemma AM(X:Finset α) a f:av X (λx=>a*f x)=a*av X f:=by rw[av,←fm,mul_div_assoc];rfl
lemma AW X Y(f:α->β->Real):av X (λx=>av Y (f x))=av Y (λy=>av X (λx=>f x y)):=by
 unfold av
 rw[←iU,←iU,fT,div_right_comm]
lemma vm X Y(f:α->β->Real):av X (λx=>∑y∈Y,f x y)=∑y∈Y,av X (λx=>f x y):=by unfold av;rw[fT,iU]
section
variable{G:Type}[AddCommGroup G]{d:α->G}{q w:G}{L:Finset G}
open scoped Pointwise
def Sj X(d:α->G) q a:=∀h:G->Real,UT h->av X (λx=>h (d x))<=av X (λx=>h (d x+q))+a
lemma Zz X(d:α->G)(A:0<=a):Sj X d 0 a:=by
 intro h _
 grind
def i8(L:Finset G):Nat->Finset G
 | 0=>{0}
 |m+1=>i8 L m+L
lemma Vz(l:(0:G)∈L) m:(0:G)∈i8 L m:=by induction m with
 |zero=>simp[i8] |succ m ih=>rw[i8];exact mem_add.2 ⟨0,ih,0,l,add_zero _⟩
lemma IW(h:∀q∈L,Sj X d q a) m u(j:u∈i8 L m):Sj X d u (m*a):=by induction m generalizing u with
 |zero=>
  rw[i8,fG] at j
  subst u
  exact Zz _ _ (by simp)
 |succ m ih=>
  rw[i8] at j
  obtain⟨v,T,w,S,rfl⟩:=mem_add.1 j
  rw[NU,add_mul,one_mul]
  exact(by
   intro u j
   have i:=(h _ S) u j
   have e:=(ih _ T) (λt=>u (t+w)) (λt=>j _)
   simp only[add_assoc] at e
   linarith)
lemma qZ(P:(p:ℕ∞)<=AddMonoid.minOrder G)(l:(0:G)∈L)(k:ℕ):p<=#(i8 L k)∨1+k*(#L-1)<=#(i8 L k):=by
 induction k with
 |zero=>simp[i8] |succ k i=>
  rw[i8]
  have H:0<#L:=fC.2 ⟨_,l⟩
  have h:=cauchy_davenport_minOrder_add (show(i8 L k).Nonempty from⟨_,Vz l _⟩) (⟨_,l⟩)
  rcases min_le_iff.1 h with h|h
  ·exact Or.inl (by exact_mod_cast P.t h)
  have e:=by exact_mod_cast h
  rcases i with q|q
  ·exact Or.inl (by omega)
  right
  rw[NX];omega
lemma Qg(j:X.Nonempty)(g:∀q∈L,Sj X d q a) B:#L*(av X (λx=>f3 (d x∈B))-a)<=(#B:Real):=by
 calc _=∑ _q∈L,(av X _-a):=by rw[FN,nsmul_eq_mul]
  _<=∑q∈L,av X _:=by
   exact Fs (λq H=>sub_le_iff_le_add.2 (g q H _ (λ_=>lB _)))
  _=av X _:=(vm X L _).s
  _<=_:=by
   apply Au j
   intro x _
   let e:#(L.filter _)<=#B:=Fl (λq=>d x+q) (λq H=>(Fm.1 H).2) (λ_ _ _ _ h=>add_left_cancel h)
   let i:=sum_boole (R:=Real) (λq=>d x+q∈B) L
   exact le_trans (Fs (λq (_:q∈L)=>by
    change f3 (d x+q∈B)<=if d x+q∈B then(1:Real) else 0
    by_cases h:d x+q∈B<;>simp[h,f3])) (i.le.trans (by exact_mod_cast e))
abbrev itr(h:X.Nonempty)(j:∀q∈L,Sj X d q a) (K:k*a<=1/2):=by
 let H:=Qg h (IW j k) (X.image d)
 rw[(aq (g:=λ_=>1) (λx h=>lU (FM d h))).t (Av h _)] at H
 let l:=(mul_le_mul_of_nonneg_left (by linarith:(1:Real)/2<=1-k*a) (Nn (α:=Real) _)).t H
 have T:(#(i8 L k):Real)<=2*#(X.image d):=by linarith
 exact_mod_cast T
def e9(k:Nat):Real:=1/(k:Real)^2
lemma e5(h:0<k):0<e9 k:=by unfold e9;bound
lemma Shf(o:x∈X)(K:6<=k)
  (C:(p:ℕ∞)<=AddMonoid.minOrder G)(F:2*#(X.image d)<p):k*#(X.filter (λy=>d x≠d y∧Sj X d (d x-d y) (e9 k)))<=6*#(X.filter (λy=>d x≠d y)):=by
 let Z:=X.filter (λy=>Sj X d (d x-d y) (e9 k))
 let B:=Z.image d
 let g (w:G):=d x-w
 let L:=B.image g
 have D (y)(r:y∈X)(h:d x=d y):y∈Z:=Fm.2 ⟨r,by rw[h,sub_self];exact Zz _ _ (e5 (by omega)).le⟩
 have A:d x∈B:=FM d (D _ o rfl)
 have s:(0:G)∈L:=Fi.2 ⟨_,A,sub_self _⟩
 let H:=X.filter (λy=>d x≠d y∧Sj X d (d x-d y) (e9 k))
 rcases H.eN with h|⟨y,r⟩
 ·rw[show(X.filter _)=∅ from h]
  simp
 have T (q)(l:q∈L):Sj X d q (e9 k):=by
  obtain⟨u,t,rfl⟩:=Fi.1 l
  obtain⟨z,e,rfl⟩:=Fi.1 t
  exact(Fm.1 e).2
 have M:2<=#L:=by
  obtain⟨t,i,T⟩:=Fm.1 r
  exact oc.2 ⟨_,FM g (FM d
   (show y∈Z from Fm.2 ⟨t,T⟩)),0,s,sub_ne_zero.2 i⟩
 have v:#L=#B:=FI B (λ_ _ h=>sub_right_inj.1 h)
 let Y:=X.filter (λy=>d y∈B)
 have i:k*#Y<=3*#X:=by
  have t:k*av X (λx=>f3 (d x∈B))<=3:=by
   have h:(2:ℝ)<=k:=by exact_mod_cast(by omega:2<=k)
   have i:k*(k*e9 k)=1:=by unfold e9;field_simp
   have j:k*e9 k<=1/2:=by
    have:=mul_le_mul_of_nonneg_right h (show 0<=k*e9 k from
     mul_nonneg (by positivity) (e5 (by omega)).le)
    linarith
   have H:=(itr ⟨_,o⟩ T j).tl F
   have D:=(qZ C s k).rl H.ng
   have t:k*#B<=2*#(i8 L k):=by
    have:=Nm k (by omega:B.card<=2*(L.card-1))
    rw[mul_left_comm] at this;omega
   have S:(k:ℝ)*#B<=2*#(i8 L k):=by exact_mod_cast t
   have a:=mul_le_mul_of_nonneg_left (Qg ⟨_,o⟩ (IW T k) B)
    (Nn (α:=ℝ) k)
   have b:=dr (show(i8 L k).Nonempty from⟨_,Vz s _⟩)
   apply le_of_mul_le_mul_left _ b
   linarith only[a,S,congrArg (λz:ℝ=>#(i8 L k)*z) i]
  rw[vf,←mul_div_assoc,div_le_iff₀ (dr ⟨_,o⟩)] at t
  exact_mod_cast t
 have j:H⊆Y:=by
  grind
 have l:X⊆Y∪X.filter (λy=>d x≠d y):=by
  grind
 have J:=(Fc l).t (FU ..)
 have t:=(Nl _ K).t i
 exact(Nm k (Fc j)).t (by omega)
end
end
section
variable {E F : Type} [Field E] [Field F] {S : SG E F} {f : cH E}
  {X Y U V P : Finset ℂ} {n C B T K M N L H d p k m Z W i j : ℕ}
  {D R R' : Finset ℝ} {v : Valuation E ℤᵐ⁰} {r t w : ℤᵐ⁰} {x y z : ℂ}
variable {θ : ℕ → ℤᵐ⁰} {δ δ' δ'' : ℂ → ℂ → ℤᵐ⁰}
variable{a b c e:E}{s I l:Real}{τ:Real->E}
def iB (v : Valuation E ℤᵐ⁰) (t : ℤᵐ⁰) : AddSubgroup E where
  carrier := {a | v a < t ∨ a=0}; add_mem' {x y} g o := by
    rcases g with g|g <;> rcases o with o|o
    · exact Or.inl ((v.map_add ..).tl (max_lt g o))
    · rw [o,add_zero];exact Or.inl g
    · rw [g,zero_add];exact Or.inl o
    exact Or.inr (by rw [g,o,add_zero])
  zero_mem' := Or.inr rfl
  neg_mem' {x} g := g.imp (λh => by rw [v.map_neg];exact h) (λh => neg_eq_zero.2 h)
def uA (v : Valuation E ℤᵐ⁰) t := QuotientAddGroup.mk' (iB v t)
abbrev R6(g:0<t):=by
 let h:uA v t a=0↔v a<t∨a=0:=QuotientAddGroup.eq_zero_iff (N:=iB v t) _
 exact h.t (or_iff_left_of_imp (by intro rfl;rwa[map_zero]))
lemma Rnd(h:0<t):uA v t a=uA v t b↔v (a-b)<t:=by rw[←sub_eq_zero,←map_sub,R6 h]
def EL v (τ:ℝ->E) r s:=RSD v r (τ s)
def d7 v (τ:ℝ->E) t s:=uA v t (τ s)
def N3 (v : Valuation E ℤᵐ⁰) (τ : ℝ → E) (R : Finset ℝ) t s :=
  R.filter (λl => v (τ l-τ s) ≤ t)
def YS v (τ:ℝ->E) R t k s l:=Sj (N3 v τ R t s) (d7 v τ t) (d7 v τ t s-d7 v τ t l) (e9 k)
def g3 v (τ:ℝ->E) R r k s l:=let t:=v (τ s-τ l)
  r<=t∧YS v τ R t k s l
lemma EE(h:0<r):EL v τ r s=EL v τ r l↔v (τ s-τ l)<r:=rsd h
lemma dQ(h:0<t):d7 v τ t s=d7 v τ t l↔v (τ s-τ l)<t:=Rnd h
lemma yU(S:s∈R):s∈N3 v τ R t s:=Fm.2 ⟨S,by simp⟩
lemma Zq(h:v (τ s-τ l)<=t) R:N3 v τ R t s=N3 v τ R t l:=by
 ext u
 simp only[N3,Fm]
 apply and_congr_right
 intro _
 constructor
 ·intro U
  simpa[sub_sub_sub_cancel_right] using v.map_sub_le U (show v (τ l-τ s)<=t by rw[v8];exact h)
 intro U
 simpa[sub_sub_sub_cancel_right] using v.map_sub_le U h
lemma rZ{α β γ:Type}[DecidableEq β][DecidableEq γ]{A:Finset α} {u:α->β}{w:α->γ}(O:∀x∈A,∀y∈A,w x=w y->u x=u y):#(A.image u)<=#(A.image w):=by
 by_cases n:A.Nonempty
 ·have H (t)(o:t∈A.image u):=Fi.1 o
  let _:Nonempty α:=⟨n.choose⟩
  choose! g hg J using H
  exact Fl _ (λt o=>FM w (hg t o)) (λa q b G h=>(J _ q).s.t ((O _ (hg a q) _ (hg b G) h).t (J b G)))
 simp[Fh.1 n]
lemma qJ(o:0<r)(q:EL v τ r l=EL v τ r I) (G:g3 v τ R r k s l):g3 v τ R r k s I:=by
 let g:=(EE o).1 q
 let u:=G.1
 let h:=v.map_sub_eq_of_lt_left (show v (τ I-τ l)<v (τ s-τ l) by
  rw[v8];exact g.te u)
 rw[sub_sub_sub_cancel_right] at h
 unfold g3
 dsimp only
 rw[h,YS,←(dQ (o.te u)).2 (g.te u)]
 exact G
end
section
variable{α β γ η:Type}{X U V:Finset α}{Y:Finset β}{R:Finset γ} {a b c t u:Real}{m n p k:Nat}{f g:α->Real}{x y:α}
variable[DecidableEq β]{l:α->β}{z:β}
def P6(X:Finset α)(l:α->β) z:=X.filter λx=>l x=z
def b1 X(l:α->β) x:=P6 X l (l x)
lemma m8:x∈P6 X l z↔x∈X∧l x=z:=Fm
lemma yu:P6 X l z⊆X:=Ff ..
lemma Mb:y∈b1 X l x↔y∈X∧l y=l x:=Fm
lemma bs:b1 X l x⊆X:=Ff ..
lemma Ik(h:x∈X)(l:α->β):x∈b1 X l x:=Mb.2 ⟨h,rfl⟩
lemma bn(h:x∈X)(l:α->β):(b1 X l x).Nonempty:=⟨_,Ik h l⟩
lemma bE(e:l x=l y) X:b1 X l x=b1 X l y:=by unfold b1;rw[e]
lemma GZ X(l:α->β)(f:α->Real):∑z∈X.image l,∑x∈P6 X l z,f x=∑x∈X,f x:=sT (λ_ h=>FM l h) f
lemma vr(l:α->β)(h:∀x∈X,av (b1 X l x) f<=av (b1 X l x) g):av X f<=av X g:=by
 apply div_le_div_of_nonneg_right _ (by simp:0<=(X.card:Real))
 rw[←GZ X l f,←GZ X l g]
 apply Fs
 intro z Z
 obtain⟨x,H,rfl⟩:=Fi.1 Z
 exact(div_le_div_iff_of_pos_right (dr (bn H l))).1 (h _ H)
abbrev vR(X:Finset α)(l:α->β)(f:α->Real):=by
 let e (x)(h:x∈X):av _ (λy=>av (b1 X l y) f)=av _ f:=(aq (g:=λ_=>av _ f) (λ_ H=>by rw[bE (Mb.1 H).2])).t (Av (bn h l) _)
 exact le_antisymm (vr l (λx h=>(e x h).le)) (vr l (λx h=>(e x h).ge))
end
section
variable {E F : Type} [Field E] [Field F] {S : SG E F} {f : cH E}
  {X Y U V P : Finset ℂ} {n C B T K M N L H d p k m Z W i j : ℕ}
  {D R R' : Finset ℝ} {v : Valuation E ℤᵐ⁰} {r t w : ℤᵐ⁰} {x y z : ℂ}
variable {θ : ℕ → ℤᵐ⁰} {δ δ' δ'' : ℂ → ℂ → ℤᵐ⁰}
variable{a b c e:E}{s s' l:Real}{τ:Real->E}
lemma ndn(h:t<w) l:N3 v τ R t l⊆b1 R (EL v τ w) l:=by
 intro u U
 let⟨U,g⟩:=Fm.1 U
 exact Mb.2 ⟨U,(EE (zero_le.trans_lt h)).2 (g.tl h)⟩
lemma G9(S:SG E F)(u:0<r)(G:6<=k)(Q:s∈R)
  (hc:2*#(R.image (EL S.v τ r))<ringChar F)
  (O:t<w):let L:=b1 R (EL S.v τ w) s
  let a (l:Real):=S.v (τ s-τ l)
  k*#(P6 (L.filter (g3 S.v τ R r k s)) a t)<=6*#(P6 L a t):=by
 intro L a
 by_cases T:r<=t
 ·have j:=u.te T
  let _:DecidableEq (E ⧸ iB S.v t):=λa b=>Cp (a=b)
  let A:=N3 S.v τ R t s
  have q:=Shf (d:=d7 S.v τ t) (yU (v:=S.v) (τ:=τ) (t:=t) Q) G (by
   rw[AddMonoid.le_minOrder]
   intro q O g
   have h:=addOrderOf_pos_iff.2 g
   suffices J:ringChar F<=addOrderOf q from by exact_mod_cast J
   by_contra! G
   let n:=addOrderOf q
   have K:S.v (n:E)=1:=by
    apply(S.nz _).1
    rw[(show S.v (n:E)<=1∧S.r (n:E)=(n:F) by induction n with
     | zero=>simp[S.zero]
     | succ n ih=>
      rw[NU,NU]
      exact⟨S.v.map_add_le ih.1 (map_one S.v).le,by rw[S.add ih.1 (map_one S.v).le,S.o2,ih.2]⟩).2]
    exact λI=>G.ng (tV h (ringChar.dvd I))
   obtain⟨a,A⟩:=QuotientAddGroup.mk'_surjective (iB S.v t) q
   change uA S.v t a=q at A
   have o:uA S.v t ((n:E)*a)=0:=by
    rw[←nsmul_eq_mul,map_nsmul,A]
    exact addOrderOf_nsmul_eq_zero _
   rw[R6 j,map_mul,K,one_mul] at o
   exact O (A.s.t ((R6 j).2 o)))
   ((Nm 2 ((by
    apply le_trans _ (Fc (image_mono (EL S.v τ r) (show A⊆R from Ff ..)))
    let _:DecidableEq (E ⧸ iB S.v t):=λa b=>Cp (a=b)
    apply rZ
    intro x _ y _ h
    exact(dQ (u.te T)).2 (((EE u).1 h).te T)))).tl hc)
  refine le_trans (Nm _ (Fc ?_))
   (q.t (Nm _ (Fc ?_)))
  ·intro l g
   obtain⟨g,o⟩:=m8.1 g
   obtain⟨g,I⟩:=Fm.1 g
   change S.v (τ s-τ l)=t at o
   refine Fm.2 ⟨Fm.2 ⟨bs g,by rw[v8,o]⟩,(λh=>o.not_lt ((dQ j).1 h)),?_⟩
   have q:=I.2
   rw[o] at q
   exact q
  intro l g
  obtain⟨g,J⟩:=Fm.1 g
  have o:=(Fm.1 g).2
  rw[v8] at o
  exact m8.2 ⟨ndn O _ g,le_antisymm o
   (le_of_not_gt (λh=>J ((dQ j).2 h)))⟩
 have o:P6 (L.filter (g3 S.v τ R r k s)) a t=∅:=by
  apply Fq
  intro l g
  obtain⟨g,o⟩:=m8.1 g
  exact T (((Fm.1 g).2.1).trans_eq o)
 rw[o,cE,mul_zero]
 exact Nz _
end
section
variable{α β γ η:Type}{X U V:Finset α}{Y:Finset β}{R:Finset γ} {a b c t u:Real}{m n p k:Nat}{f g:α->Real}{x y:α}
variable[DecidableEq β]{l:α->β}{z:β}
variable{d:γ->β}
def Bq(X:Finset α)(l:α->β)(z:β):Real:=(#(P6 X l z):Real)/#X
def m0(X:Finset α)(l:α->β)(x:α):Real:=Bq X l (l x)
def o4 X l R(d:γ->β)(x:α):=Bq R d (l x)/m0 X l x
lemma qg(X:Finset α) l (z:β):0<=Bq X l z:=div_nonneg (by simp) (by simp)
lemma qS(h:x∈X)(Z:l x=z):0<Bq X l z:=div_pos (dr ⟨x,m8.2 ⟨h,Z⟩⟩) (dr ⟨x,h⟩)
lemma mJ(h:x∈X)(l:α->β):0< m0 X l x:=qS h rfl
lemma dF X(l:α->β) x:m0 X l x=(#(b1 X l x):Real)/#X:=rfl
lemma mss{d}[DecidableEq d]{q:α->d} (h:∀y∈X,l y=l x↔q y=q x):m0 X l x=m0 X q x:=by rw[dF,dF,show b1 X l x=b1 X q x from iF h]
lemma BX(h:x∈X)(e:∀y∈X,l y=l x):m0 X l x=1:=by rw[dF,b1,P6,FO e,div_self (dr ⟨_,h⟩).ne']
lemma ak{d}[DecidableEq d]{q:α->d}(i:x∈X) (e:∀y∈X,l y=l x->q y=q x):m0 (b1 X q x) l x=m0 X l x/m0 X q x:=by
 let H:b1 (b1 X q x) l x=b1 X l x:=by
  ext y
  simp only[Mb]
  exact⟨λh=>⟨h.1.1,h.2⟩,λh=>⟨⟨h.1,e y h.1 h.2⟩,h.2⟩⟩
 change(#(b1 _ l x):Real)/_=(#(b1 X l x):Real)/#X/ ((#(b1 X q x):Real)/#X)
 rw[H,div_div_div_cancel_right₀ (dr ⟨_,i⟩).ne']
lemma Frq(X:Finset α) l(z:β) f:Bq X l z*av (P6 X l z) f=(∑x∈P6 X l z,f x)/#X:=by
 unfold Bq av
 rcases(P6 X l z).eN with h|h
 ·rw[h];simp
 rw[div_mul_div_comm,mul_comm (#X:Real),mul_div_mul_left _ _ (dr h).ne']
lemma avl X(l:α->β) f:av X f=∑z∈X.image l,Bq X l z*av (P6 X l z) f:=by simp[Frq,←iU,GZ];rfl
abbrev Vq{δ:Type}[DecidableEq δ](X:Finset α)(l:α->β) (R:Finset γ)(o:γ->δ)(a:β)(b:δ):=show Bq _ _ (a,b)=Bq X l a*Bq R o b by
 let e:P6 (X×ˢ R) (λi=>(l i.1,o i.2)) (a,b)=P6 X l a×ˢ P6 R o b:=by
  ext x;simp only[m8,Fp,Prod.mk.injEq];tauto
 rw[Bq,e,FC,FC,nc,nc,←div_mul_div_comm]
 rfl
section
def lW(X:Finset α)(l:α->β)(R:Finset γ)(d:γ->β):=∀x∈X,∃y∈R,d y=l x
lemma lW.pos(h:lW X l R d)(H:x∈X):0<o4 X l R d x:=by
 let⟨y,i,e⟩:=h x H
 exact div_pos (qS i e) (mJ H l)
omit [DecidableEq β] in
lemma lW.ne(h:lW X l R d)(H:X.Nonempty):R.Nonempty:=by
 let⟨x,H⟩:=H
 let⟨y,e,_⟩:=h x H
 exact⟨y,e⟩
lemma lW.m3(h:lW X l R d){u:γ->Real}(J:∀y∈R,0<=u y) (o:∀x∈X,∀y∈R,d y=l x->f x<=u y):av X (λx=>o4 X l R d x*f x)<=av R u:=by
 rw[avl X l,avl R d]
 have T:X.image l⊆R.image d:=by
  intro z Z
  obtain⟨x,e,rfl⟩:=Fi.1 Z
  exact Fi.2 (h x e)
 refine le_trans (Fs ?_) (sL T ?_)
 ·intro z Z
  rw[(λf R d=>(by
   have e:0<Bq X l z:=by obtain⟨x,h,e⟩:=Fi.1 Z;exact qS h e
   rw[aq (g:=λx=>Bq R d z/Bq X l z*f x) (λx h=>by rw[o4,m0,(m8.1 h).2]),AM,←mul_assoc,mul_div_cancel₀ _ e.ne']:Bq X l z*av _ (λx=>o4 X l R d x*f x)=Bq R d z*av _ f))]
  apply mul_le_mul_of_nonneg_left _ (qg ..)
  obtain⟨x,e,H⟩:=Fi.1 Z
  obtain⟨y,i,j⟩:=h x e
  apply Au (show(P6 X l z).Nonempty from⟨x,m8.2 ⟨e,H⟩⟩)
  intro a A
  apply aW (show(P6 R d z).Nonempty from⟨y,m8.2 ⟨i,j.t H⟩⟩)
  intro b B
  exact o _ (yu A) _ (yu B) ((m8.1 B).2.t (m8.1 A).2.s)
 exact λ_ _ _=>mul_nonneg (qg ..) (vN (λ_ i=>J _ (yu i)))
end
lemma rtl(h:0<a)(U:0<=u)(v:u<=1)(T:0<t):a*u<=t*(1+a*u)-1-Rl t+a^2:=by
 let H:=mul_nonneg h.le U
 let i:=(let b:=a*u;(by
  have p:0<1+b:=by linarith
  have h:=RL (inv_pos.2 p)
  rw[Real.log_inv] at h
  have e:(1+b)⁻¹<=1-b+b^2:=by
   rw[inv_le_iff_one_le_mul₀ p]
   linarith[show 0<=b^3 by bound]
  linarith:b-b^2<=Rl (1+b)))
 have p:0<1+a*u:=by linarith
 have e:=RL (mul_pos T p)
 rw[Rm T.ne' p.ne'] at e
 let L:=pow_le_pow_left₀ H (mul_le_of_le_one_right h.le v) 2
 linarith
def Qe a(X:Finset α) l R(d:γ->β):=a-av X (λx=>Rl (o4 X l R d x))/a
lemma lW.uw(h:lW X l R d)(H:X.Nonempty)(A:0<a)
{u}(F:UT f)(U:UT u) (o:∀x∈X,∀y∈R,d y=l x->f x=u y):av X f<=av R u+Qe a X l R d:=by
 have j:=h.m3 (f:=λx=>1+a*f x) (u:=λy=>1+a*u y) (λy _=>add_nonneg zero_le_one (mul_nonneg A.le (U y).1)) (λx H y q e=>by rw[o x H y q e])
 have T:=AV (X:=X) (λx i=>rtl A (F x).1 (F x).2 (h.pos i))
 rw[AM,AA,vb,vb,Av H,Av H] at T
 rw[AA,Av (h.ne H),AM] at j
 unfold Qe
 apply le_of_mul_le_mul_left _ A
 linarith only[mul_div_cancel₀ (av X (λx=>Rl (o4 X l R d x))) A.ne',T,j]
lemma lW.l7(h:lW X l R d)(H:X.Nonempty)(A:0<a)
{u}(F:UT f)(U:UT u) (i:∀x∈X,∀y∈R,d y=l x->f x=u y):av R u<=av X f+Qe a X l R d:=by
 let j:=h.uw H A (f:=λx=>1-f x) (u:=λy=>1-u y) (λx=>⟨sub_nonneg.2 (F x).2,sub_le_self _ (F x).1⟩) (λy=>⟨sub_nonneg.2 (U y).2,sub_le_self _ (U y).1⟩) (λx H y o e=>by rw[i x H y o e])
 rw[vb,Av H,vb,Av (h.ne H)] at j
 linarith
lemma lW.f8(h:lW X l R d)(H:X.Nonempty)(A:0<a):0<=Qe a X l R d:=by
 have e:=h.uw H A (f:=λ_=>0) (u:=λ_=>0) (λ_=>⟨le_rfl,zero_le_one⟩) (λ_=>⟨le_rfl,zero_le_one⟩) (λ_ _ _ _ _=>rfl)
 simpa only[Av H,Av (h.ne H),zero_add] using e
end
section
variable {E F : Type} [Field E] [Field F] {S : SG E F} {f : cH E}
  {X Y U V P : Finset ℂ} {n C B T K M N L H d p k m Z W i j : ℕ}
  {D R R' : Finset ℝ} {v : Valuation E ℤᵐ⁰} {r t w : ℤᵐ⁰} {x y z : ℂ}
variable {θ : ℕ → ℤᵐ⁰} {δ δ' δ'' : ℂ → ℂ → ℤᵐ⁰}
section
variable{a b c e:E}{s s' l:Real}{τ:Real->E}
def Rsp{α β:Type}(l:α->β) g:=UT g∧∀x y,l x=l y->g x=g y
abbrev Gk(h:t<w)(g:l∈b1 R (EL v τ w) s):=show b1 _ (λu=>abel v t (τ u)) l=N3 v τ R t l by
 ext u
 rw[Mb,Aq]
 exact⟨λh=>Fm.2 ⟨bs h.1,h.2⟩,λJ=>⟨by
  rw[←bE (Mb.1 g).2]
  exact ndn h _ J,(Fm.1 J).2⟩⟩
section
variable{A:Finset Complex}{Q:Real}{d d':Complex->Real}
def qY Q(A:Finset Complex) d R(g:Real->Set E):=Qe Q A (g∘d) R g
lemma Eps(g:0<k):e9 k<=1:=by
 let h:(1:Real)<=k:=by exact_mod_cast g
 unfold e9
 exact div_le_one_of_le₀ (one_le_pow₀ h) (sq_nonneg _)
lemma due(hr:0<r)(ht:r<=t)(hw:t<w)(ha:v a=t)(hk:0<k)
  (hb:0<Q)(hA:A.Nonempty)
  (h:∀x∈A,v (τ (d x)-τ (d' x)-a)<t)
  (o:R'=b1 R (EL v τ w) s)
  (hd:lW A (EL v τ r∘d) R' (EL v τ r))
  (hd':lW A (EL v τ r∘d') R' (EL v τ r)):e9 k*av A (λx=>f3 (¬g3 v τ R r k (d x) (d' x)))<=2*qY Q A d R' (EL v τ r)+qY Q A d' R' (EL v τ r):=by
 obtain⟨F,G,H,T,S,j,K,b⟩:∃F G H:Real->Real,Rsp (EL v τ r) F∧Rsp (EL v τ r) G∧Rsp (EL v τ r) H∧(∀s l,v (τ s-τ l-a)<t->F s=G l∧H s=f3 (¬g3 v τ R r k s l))∧(∀s,let B:=b1 R (EL v τ w) s
     e9 k*av B H<=av B F-av B G):=by
  let q:=uA v t a
  let g:=d7 v τ t
  let L:=N3 v τ R t
  choose ψ J O using(λA=>(by
   by_cases C:Sj A g q (e9 k)
   ·refine⟨λ_=>0,λ_=>⟨le_rfl,zero_le_one⟩,?_⟩
    rw[gf (not_not.2 C),mul_zero,sub_self]
   rw[lU C,mul_one]
   unfold Sj at C
   push Not at C
   obtain⟨h,o,u⟩:=C
   exact⟨h,o,by linarith⟩:∃h:(E ⧸ iB v t)->Real,UT h∧e9 k*f3 (¬Sj A g q (e9 k))<=av A (λl=>h (g l))-av A (λl=>h (g l+q))))
  let F (s):=ψ (L s) (g s)
  let G (s):=ψ (L s) (g s+q)
  let H (s):=f3 (¬Sj (L s) g q (e9 k))
  have c (s l)(h:EL v τ r s=EL v τ r l):L s=L l∧g s=g l:=have o:=((EE hr).1 h).te ht;⟨Zq o.le R,(dQ (hr.te ht)).2 o⟩
  refine⟨F,G,H,⟨λ_=>J _ _,?_⟩,⟨λ_=>J _ _,?_⟩,⟨λ_=>lB _,?_⟩,?_,?_⟩
  ·intro s l h;unfold F;rw[(c _ _ h).1,(c _ _ h).2]
  ·intro s l h;unfold G;rw[(c _ _ h).1,(c _ _ h).2]
  ·intro s l h;unfold H;rw[(c _ _ h).1]
  ·intro s l o
   have h:=by
    have D:=v.map_sub_eq_of_lt_left (show v (-(τ s-τ l-a))<v a by
     rw[v.map_neg,ha];exact o)
    rwa[show a- -(τ s-τ l-a)=τ s-τ l by ring,ha] at D
   have e:L s=L l:=Zq h.le _
   have b:g s-g l=q:=by
    unfold g d7 q
    rw[←map_sub]
    exact(Rnd (hr.te ht)).2 o
   constructor
   ·unfold F G
    rw[e,←b,add_sub_cancel]
   unfold g3
   dsimp only
   rw[h,and_iff_right ht]
   unfold H
   rw[←b]
   rfl
  intro s B
  rw[←AM,←vb]
  apply vr (λu=>abel v t (τ u))
  intro l I
  have o (u)(D:u∈L l):L u=L l:=Zq (Fm.1 D).2 _
  rw[(Gk hw I)]
  refine le_trans (AV (g:=λ_=>e9 k*H l) ?_) ?_
  ·intro u D;unfold H;rw[o _ D]
  rw[Av ⟨_,yU (bs I)⟩]
  refine le_trans (O (L l)) ?_
  rw[←vb]
  exact AV (λu D=>by unfold F G;rw[o _ D])
 have q:=hd.l7 hA hb (f:=F∘d) (λ_=>T.1 _) T.1
  (λx _ y _ o=>T.2 _ _ o.s)
 have u:=hd'.uw hA hb (f:=G∘d') (λ_=>S.1 _) S.1
  (λx _ y _ o=>S.2 _ _ o.s)
 have J:=hd.uw hA hb (f:=H∘d) (λ_=>j.1 _) j.1
  (λx _ y _ o=>j.2 _ _ o.s)
 have O:av A (F∘d)=av A (G∘d'):=aq (λ_ hx=>(K _ _ (h _ hx)).1)
 have i:av A (H∘d)=av A _:=aq (λ_ hx=>(K _ _ (h _ hx)).2)
 have g:=b s
 rw[←i]
 unfold qY
 change e9 k*av (b1 R (EL v τ w) s) H<=_ at g
 rw[←o] at g
 linarith only[q,u,mul_le_mul_of_nonneg_left J (e5 hk).le,O,g,(mul_le_of_le_one_left (hd.f8 hA hb) (Eps hk))]
section
variable{g l:Real->Set E}
section
def qA Q A d R(g l:Real->Set E) x:=qY Q (b1 A (g∘d) x) d (b1 R g (d x)) l
def zG Q A d R(g l:Real->Set E):=av A (qA Q A d R g l)
omit [Field E] in
lemma IQ(o:∀x∈A,d x∈R){s}(q:g (d x)=g s)(l:Real->Set E):lW (b1 A (g∘d) x) (l∘d) (b1 R g s) l:=λy h=>⟨d y,Mb.2 ⟨o y (bs h),(Mb.1 h).2.t q⟩,rfl⟩
omit [Field E] in
lemma qf Q R l (q:x∈A):av (b1 A (g∘d) x) (qA Q A d R g l)=qA Q A d R g l x:=by
 refine Eq.trans ?_ (Av (bn q (g∘d)) _)
 apply aq
 intro y h
 let o:g (d y)=g (d x):=(Mb.1 h).2
 rw[qA,qA,bE (Mb.1 h).2,bE o]
omit [Field E] in
lemma pyp(h:0<Q)(o:∀x∈A,d x∈R)(g l:Real->Set E):0<=zG Q A d R g l:=vN (λx q=>(IQ o (g:=g) (x:=x) rfl l).f8 (bn q _) h)
lemma Prt(H:0<r)(T:r<=t)(W:t<w)(p:v a=t)(K:0<k) (b:0<Q)(D:∀x∈A,d x∈R)(J:∀x∈A,d' x∈R) (h:∀x∈A,v (τ (d x)-τ (d' x)-a)<t):let g:=EL v τ w
  let l:=EL v τ r
  e9 k*av A (λx=>f3 (¬g3 v τ R r k (d x) (d' x)))<=2*zG Q A d R g l+zG Q A d' R g l:=by
 intro g l
 have G (x)(o:x∈A):g (d x)=g (d' x):=by
  apply(EE ((H.te T).t W)).2
  apply lt_of_le_of_lt _ W
  simpa only[sub_add_cancel] using v.map_add_le (h _ o).le p.le
 have u (x)(o:x∈A):b1 A (g∘d) x=b1 A (g∘d') x:=by
  ext y
  rw[Mb,Mb]
  exact and_congr_right (λO=>by rw[Fa,Fa,Fa,Fa,G y O,G x o])
 unfold zG
 rw[←AM,←AM,←AA]
 apply vr (g∘d)
 intro x o
 rw[AM,AA,AM,qf _ _ _ o,u _ o,qf _ _ _ o,←u _ o]
 have q:=IQ J (g:=g) (x:=x) (G x o).s l
 rw[←u x o] at q
 unfold qA
 rw[←u x o,←bE (G x o)]
 exact due H T W p K b (bn o _) (λ_ O=>h _ (bs O)) rfl (IQ D (g:=g) (x:=x) rfl l) q
end
section
def Yi A d R(g:Real->Set E)(x:Complex):=Rl (m0 A (g∘d) x)-Rl (m0 R g (d x))
omit [Field E] in
lemma Lgd(O:∀x∈A,d x∈R)(J:∀x y,l x=l y->g x=g y) (Y:y∈b1 A (g∘d) x):Rl (o4 (b1 A (g∘d) x) (l∘d) (b1 R g (d x)) l y)=Yi A d R g y-Yi A d R l y:=by
 let⟨o,G⟩:=Mb.1 Y
 rw[←bE G,←bE (show g (d y)=g (d x) from G)]
 let u:=O y o
 change Rl (m0 _ l (d y)/ m0 _ (l∘d) y)=_
 rw[Rd (mJ (Ik u _) _).ne' (mJ (Ik o _) _).ne',ak u (λ_ _ h=>J _ _ h),ak (l:=l∘d) (q:=g∘d) o (λ_ _ h=>J _ _ h),Rd (mJ u _).ne' (mJ u _).ne',Rd (mJ o _).ne' (mJ o _).ne']
 unfold Yi;ring
omit [Field E] in
lemma pyq(h:A.Nonempty)(o:∀x∈A,d x∈R)(q:∀x y,l x=l y->g x=g y) Q:zG Q A d R g l=Q-(av A (Yi A d R g)-av A (Yi A d R l))/Q:=by
 let f (x:Complex):=Yi A d R g x-Yi A d R l x
 let u (x)(_:x∈A):qA Q A d R g l x=Q-av _ f/Q:=by
  unfold qA qY Qe
  rw[aq (g:=f) (λy G=>Lgd o q G)]
 unfold zG
 rw[aq u,vb,Av h,(λX f a=>(by rw[av,←iU,div_right_comm];rfl:av X (λx=>f x/a)=av X f/a)),vR]
 unfold f;rw[vb]
end
end
section
def pA x y:=s0 (x,y)
lemma pw x y:pA x y=pA y x:=sy ..
omit [Field E] in
lemma Pnt(h:SP P D n C)(hy:Y⊆P)(o:∀u∈Y,pA x u∈R) (O:R⊆D)(hc:C<=T)(q:n<=2*T*#Y)(g:Real->Set E)(I:y∈Y):Yi Y (pA x) R g y<=Rl (6*(T:Real)*T):=by
 have G:#(b1 Y (g∘pA x) y)<=#(b1 R g (pA x y))*3:=by
  refine RD.lK (pA x) (λu hu=>Mb.2 ⟨o u (bs hu),(Mb.1 hu).2⟩) ?_
  intro z _
  apply le_trans _ (h.pA x z)
  apply Fc
  intro u hu
  obtain⟨hu,q⟩:=Fm.1 hu
  exact Fm.2 ⟨hy (bs hu),by rw[←q,pw];rfl⟩
 have J:#(b1 Y (g∘pA x) y)*#R<=6*T*T*(#(b1 R g (pA x y))*#Y):=by
  refine(NM G ((Fc O).t (h.s6.t (NM hc q)))).t ?_
  exact le_of_eq (by ring)
 rw[Yi,←Rd (mJ I _).ne' (mJ (o y I) _).ne']
 apply Rg (div_pos (mJ I _) (mJ (o y I) _))
 rw[div_le_iff₀ (mJ (o y I) _),dF,dF,←mul_div_assoc,div_le_div_iff₀ (dr ⟨_,I⟩) (dr ⟨_,o y I⟩),mul_assoc (6*(T:Real)*T)]
 exact_mod_cast J
omit [Field E] in
lemma pnp(h:SP P D n C)(q:Y⊆P)(G:Y.Nonempty) (o:∀u∈Y,pA x u∈R)(r:R⊆D)(c:C<=T)(O:n<=2*T*#Y) (e:Nat->Real->Set E)(H:∀i< m,∀x y,e (i+1) x=e (i+1) y->e i x=e i y) (g:∀u∈Y,∀y∈Y,e 0 (pA x u)=e 0 (pA x y))(J:0<Q):(∑i∈range m,zG Q Y (pA x) R (e i) (e (i+1)))<=m*Q+Rl (6*(T:Real)*T)/Q:=by
 rw[(let a:=pA x;λQ=>(by
  let L (i):=av Y (Yi Y a R (e i))
  trans ∑i∈range m,(Q+(L (i+1)-L i)/Q)
  ·apply fc rfl
   intro i p
   rw[pyq G o (H i (FR.1 p))]
   unfold L;ring
  rw[Fd,FN,nsmul_eq_mul,cr,←iU,sG]:(∑i∈range m,zG Q Y a R (e i) (e (i+1)))=m*Q+(av Y _-av Y (Yi Y a R (e 0)))/Q))]
 refine add_le_add (le_refl _) (div_le_div_of_nonneg_right ?_ J.le)
 refine sub_le_self _ ?_|>.trans (Au G (λ_ I=>Pnt h q o r c O _ I))
 apply vN
 intro u U
 rw[Yi,BX (l:=e 0∘pA x) U (λy q=>g _ q _ U),Ro]
 refine sub_nonneg.2 (rN (mJ (o _ U) _).le ?_)
 rw[dF,div_le_one (dr ⟨_,o _ U⟩)]
 exact_mod_cast Fc bs
end
end
end
section
variable{b₀:Real}{a s l:Real}{R₁ R₂ R₃:Finset Real}{X' Y' U':Finset Complex}
def c8 v (f : cH E) (θ : ℕ → ℤᵐ⁰) i :=
  EL v f.L4 (θ i)
lemma EW(A:Antitone θ)(J:0<θ j)(H:i<=j) (h:c8 v f θ j a=c8 v f θ j s):c8 v f θ i a=c8 v f θ i s:=(EE (J.te (A H))).2 (((EE J).1 h).te (A H))
lemma pJ(h:T5 v f P X Y U n T m θ δ)(c:x∈X)(e:y∈X) (g:z∈Y)(H:i<=m)(b:LA δ θ i x=LA δ θ i y):c8 v f θ i (pA x z)=c8 v f θ i (pA y z):=(EE (h.pos _ H)).2 ((h.wk _ c _ e _ (Fu _ g)).tl ((h.t7 _ _ i H).1 b))
abbrev EJ(h:T5 v f P X Y U n T m θ δ) (q:T5 v f P Y X U' n T m θ δ')(hi:i<=m):=show Lb.F3 (X×ˢ Y) _ _ _ by
 intro⟨x,y⟩ b ⟨z,w⟩ c u e
 let⟨A,g⟩:=Fp.1 b
 let⟨o,t⟩:=Fp.1 c
 apply(pJ h A o g hi u).t
 change c8 v f θ i (pA z y)=c8 v f θ i (pA z w)
 rw[pw z y,pw z w]
 exact pJ q g t o hi e
structure R3 (S : SG E F) (f : cH E) (θ : ℕ → ℤᵐ⁰) (m : ℕ)
    (D : Finset ℝ) (X Y : Finset ℂ) (R : Finset ℝ) : Prop where
  sub : R ⊆ D
  Ht : ∀ x ∈ X, ∀ y ∈ Y, pA x y ∈ R
  all : ∀ s ∈ R, b1 D (c8 S.v f θ m) s ⊆ R
  Ty : 2*#(R.image (c8 S.v f θ m)) < ringChar F
lemma R3.f1(h:R3 S f θ m D X Y R):R3 S f θ m D Y X R:=⟨h.sub,λx b y c=>by rw[pw];exact h.Ht _ c _ b,h.all,h.Ty⟩
lemma R3.Zx(S:SG E F)(h:T5 S.v f P X Y U n T m θ δ) (c:T5 S.v f P Y X U' n T m θ δ')(p:SP P D n C)(o:0<n) (Q:2*(LF (tW T m)*LF (tW T m))<ringChar F):∃R,R3 S f θ m D X Y R:=by
 let g:=c8 S.v f θ m
 let L:=(X×ˢ Y).image (λj=>g (s0 j))
 let R:=D.filter (λt=>g t∈L)
 refine⟨R,Ff ..,?_,?_,?_⟩
 ·intro x q y A
  exact Fm.2 ⟨p.basic.c5 _ (h.sub q) _ (c.sub A),Fi.2 ⟨(x,y),Fp.2 ⟨q,A⟩,rfl⟩⟩
 ·intro s e u H
  exact Fm.2 ⟨bs H,by rw[show g u=g s from(Mb.1 H).2];exact(Fm.1 e).2⟩
 have G:R.image g⊆L:=ft.2 (λ_ I=>(Fm.1 I).2)
 have v:=EJ h c (le_refl m)
 let a:=LA δ θ m
 let b:=LA δ' θ m
 have O:=rZ (λi hi j J h=>v i hi j J (Prod.mk.inj h).1 (Prod.mk.inj h).2)
 have l:(X×ˢ Y).image (λj=>(a j.1,b j.2))⊆X.image a×ˢ Y.image b:=ft.2 (λ_ J=>Fp.2 ⟨FM _ (Fp.1 J).1,FM _ (Fp.1 J).2⟩)
 have H:=(Fc G).t (O.t (Fc l))
 rw[FC] at H
 exact(Nm _ (H.t (NM (h.p6.sld.s3 o ((Fc h.sub).t p.basic.s3.le)) (c.p6.sld.s3 o ((Fc c.sub).t p.basic.s3.le))))).tl Q
section
variable{x' y' z':Complex}{g:Real->Set E}
def rt{α β}[DecidableEq β] A(q:Nat->α->β) i x:=m0 A (q (i+1)) x/m0 A (q i) x
lemma rO{α β}[DecidableEq β]{A}{x}(h:x∈A) (q:Nat->α->β) i:0<rt A q i x:=div_pos (mJ h _) (mJ h _)
def gN v (f:cH E) θ δ X R R' i x y z:=rt R (c8 v f θ) i (pA x y)*rt R' (c8 v f θ) i (pA x z)/rt X (LA δ θ) i x
def C9(g:Real->Set E) y z x:=(g (pA x y),g (pA x z))
def b5(g:Real->Set E)(t:Real×Real):=(g t.1,g t.2)
lemma Dtc(h:T5 v f P X Y U n T m θ δ)(u:x∈X)(b:x'∈X) (A:y∈Y)(G:z∈U)(H:i<=m):LA δ θ i x=LA δ θ i x'↔C9 (c8 v f θ i) y z x=C9 (c8 v f θ i) y z x':=by
 constructor
 ·intro e
  exact Pe (pJ h u b A H e) (pJ h.f1 u b G H e)
 intro e
 apply(h.t7 _ _ i H).2
 by_contra! c
 let⟨p,V⟩:=Prod.mk.inj e
 rcases h.Lea _ u _ b ((h.pos _ H).te c) with q|q
 ·exact c.not_gt ((q.vO A).s.trans_lt ((EE (h.pos _ H)).1 p))
 exact c.not_gt ((q.vO G).s.trans_lt ((EE (h.pos _ H)).1 V))
lemma yo(h:T5 S.v f P X Y U n T m θ δ) (u:R3 S f θ m D X Y R)(A:x∈X)(c:y∈Y) (b:x'∈b1 X (LA δ θ i) x)(H:i< m):Bq (b1 R (c8 S.v f θ i) (pA x y)) (c8 S.v f θ (i+1)) (c8 S.v f θ (i+1) (pA x' y))=rt R (c8 S.v f θ) i (pA x' y):=by
 rw[←bE (pJ h (bs b) A c H.le (Mb.1 b).2)]
 exact ak (q:=c8 S.v f θ i) (l:=c8 S.v f θ (i+1)) (u.Ht _ (bs b) _ c) (λ_ _ e=>EW h.A2 (h.pos _ H) (NC i) e)
lemma xg(h:T5 S.v f P X Y U n T m θ δ) (G:R3 S f θ m D X Y R)(c:R3 S f θ m D X U R')(H:i< m) (e:x∈X)(o:y∈Y)(u:z∈U)(b:x'∈b1 X (LA δ θ i) x):let l:=c8 S.v f θ (i+1)
  let L:=b1 R (c8 S.v f θ i) (pA x y)
  let M:=b1 R' (c8 S.v f θ i) (pA x z)
  o4 (b1 X (LA δ θ i) x) (C9 l y z) (L×ˢ M) (b5 l) x'=gN S.v f θ δ X R R' i x' y z:=by
 dsimp only[o4,C9]
 unfold b5
 rw[Vq,yo h G e o b H,yo h.f1 c e u b H]
 have A:m0 (b1 X (LA δ θ i) x) (C9 (c8 S.v f θ (i+1)) y z) x'=rt X (LA δ θ) i x':=by
  refine(mss (q:=LA δ θ (i+1)) (λ_ J=>(Dtc h (bs J) (bs b) o u H).symm)).t ?_
  rw[←bE (Mb.1 b).2]
  exact ak (bs b) (λ_ _=>h.p6.Vs _ _ (NC i) H _ _)
 rw[A];rfl
def pss v (f : cH E) (θ : ℕ → ℤᵐ⁰)
 R i k (x x' y : ℂ) :=
  g3 v f.L4 R (θ (i+1)) k (pA x y) (pA x' y)
lemma wR(h:T5 S.v f P X Y U n T m θ δ) (u:R3 S f θ m D X Y R)(b:R3 S f θ m D X U R')(hi:i< m) (c:x∈X)(o:y∈Y)(q:z∈U):let l:=c8 S.v f θ (i+1)
  let L:=b1 R (c8 S.v f θ i) (pA x y)
  let M:=b1 R' (c8 S.v f θ i) (pA x z)
  lW (b1 X (LA δ θ i) x) (C9 l y z) (L×ˢ M) (b5 l):=by
 intro l L M w t
 obtain⟨t,e⟩:=Mb.1 t
 exact⟨(pA w y,pA w z),Fp.2 ⟨Mb.2 ⟨u.Ht _ t _ o,pJ h t c o hi.le e⟩,Mb.2 ⟨b.Ht _ t _ q,pJ h.f1 t c q hi.le e⟩⟩,rfl⟩
lemma ZK{α β}(R:Finset α){M:Finset β}(b:M.Nonempty) h:av (R×ˢ M) (λu=>h u.1)=av R h:=by
 rw[av,fP,FC,nc]
 simp only[FN,nsmul_eq_mul,←fm]
 rw[mul_comm (#R:Real),mul_div_mul_left _ _ (dr b).ne'];rfl
lemma Qy(h:T5 S.v f P X Y U n T m θ δ) (c:R3 S f θ m D X Y R)(b:R3 S f θ m D X U R')(hi:i< m) (e:x∈X)(o:y∈Y)(G:z∈U)(Q:6<=k):av (b1 X (LA δ θ i) x) (λu=>gN S.v f θ δ X R R' i u y z*f3 (pss S.v f θ R i k x u y))<=6/(k:Real):=by
 let L:=b1 R (c8 S.v f θ i) (pA x y)
 let M:=b1 R' (c8 S.v f θ i) (pA x z)
 let B:=g3 S.v f.L4 R (θ (i+1)) k (pA x y)
 let A:=b1 X (LA δ θ i) x
 have J:=wR h c b hi e o G
 have s:=J.m3 (f:=λu=>f3 _) (u:=λv=>f3 (B v.1)) (λ_ _=>(lB _).1) (by
   intro u _ v _ q
   by_cases K:pss S.v f θ R i k x u y
   ·rw[lU K,lU (show B v.1 from qJ (h.pos _ hi) (Prod.mk.inj q).1.s K)]
   rw[gf K];exact(lB _).1)
 apply le_trans (le_of_eq (aq (X:=A) (λu hu=>congrArg (λz:Real=>z*f3 (pss S.v f θ R i k x u y)) (xg h c b hi e o G hu).s)))
 apply le_trans s
 change av (L×ˢ M) _<=_
 rw[ZK L (show M.Nonempty from bn (b.Ht _ e _ G) _) (λt=>f3 (B t)),vf,div_le_div_iff₀ (dr (bn (c.Ht _ e _ o) _)) (by exact_mod_cast(by omega:0<k)),mul_comm _ (k:Real)]
 let d:=pA x y;let j:=f.L4;let p:=h.pos _ hi;let C:=h.A2 (NC i);let H:=c.Ht _ e _ o;let I:=(Nm _ (rZ (λ_ _ _ _ e=>EW h.A2 (h.pos m le_rfl) hi e))).tl c.Ty;have O:let L:=b1 R (EL S.v j (θ i)) d
  k*#(L.filter (g3 S.v j R (θ i.succ) k d))<=6*#L:=by
  intro L
  let a (l:Real):=S.v (j d-j l)
  have u (t)(o:t∈L.image a):t<(θ i):=by
   obtain⟨l,g,rfl⟩:=Fi.1 o
   rw[show a l=S.v (j d-j l) from rfl,v8]
   exact(EE (p.te C)).1 (Mb.1 g).2
  have h:=Fs (λt o=>G9 S p Q H I (u t o))
  unfold P6 at h
  rw[←fm,←fm,Fe,←FQ] at h
  rwa[FO (λl g=>FM a (show l∈L from(Fm.1 g).1))] at h
 exact_mod_cast O
def Wr a t:=max 0 (Rl t+a)
lemma JQ{t:Real}(A:0<=a)(e:0<t) p q:Wr a t<=t+a*f3 (¬p∧¬q)+(a*RE a)*(t*f3 p+t*f3 q):=by
 let hn:=RL e
 let o:=(lB p).1
 let u:=(lB q).1
 let b:=(lB (¬p∧¬q)).1
 let G:0<=(a*RE a)*(t*f3 p+t*f3 q):=by bound
 let J:=mul_nonneg A b
 apply max_le (by linarith)
 by_cases hh:Rl t+a<=0
 ·linarith
 by_cases E:¬p∧¬q
 ·rw[lU E];linarith
 let l:1<=f3 p+f3 q:=by
  by_cases h:p
  ·rw[lU h];linarith
  rw[lU (not_not.1 (λO=>E ⟨h,O⟩))]
  linarith
 let c:1<=RE a*t:=by
  have:=Rx.2 (by linarith:0<=a+Rl t)
  rwa[Real.exp_zero,Ra,Rp e] at this
 let hu:a<=(a*RE a)*(t*f3 p+t*f3 q):=by
  rw[←mul_add,←mul_assoc,mul_assoc a (RE a)]
  exact(le_mul_of_one_le_right A c).t (le_mul_of_one_le_right (by bound) l)
 linarith
def fai v (f:cH E) θ R R' i k x x' y z:=f3 (¬pss v f θ R i k x x' y∧¬pss v f θ R' i k x x' z)
lemma g9(h:R3 S f θ m D X Y R)(c:R3 S f θ m D X U R')(b:x∈X) (e:y∈Y)(o:z∈U)(i:ℕ) δ:0<gN S.v f θ δ X R R' i x y z:=div_pos (mul_pos (rO (h.Ht _ b _ e) _ _) (rO (c.Ht _ b _ o) _ _)) (rO b _ _)
lemma G5 v (f:cH E) θ δ X R R' i x y z:gN v f θ δ X R R' i x y z=gN v f θ δ X R' R i x z y:=by
  unfold gN;rw[mul_comm]
lemma SCR(h:T5 S.v f P X Y U n T m θ δ) (c:R3 S f θ m D X Y R)(b:R3 S f θ m D X U R')(p:i< m) (q:x∈X)(e:y∈Y)(o:z∈U)(J:6<=k)(Q:0<=a) (hk':12*(a*RE a)<=k):let A:=b1 X (LA δ θ i) x
  av A (λu=>Wr a (gN S.v f θ δ X R R' i u y z))<=2+a*av A (λu=>fai S.v f θ R R' i k x u y z):=by
 intro A
 have O:=AV (X:=A) (λu I=>JQ Q (g9 c b (bs I) e o i δ) (pss S.v f θ R i k x u y) (pss S.v f θ R' i k x u z))
 rw[AA,AA,AM,AM,AA] at O
 have G:=Qy h.f1 b c p q o e J
 simp only[G5 _ _ _ _ _ R' R i _ z y] at G
 have v:a*RE a*(6/(k:Real)+6/k)<=1:=by
  rw[←add_div,←mul_div_assoc,div_le_iff₀ (by exact_mod_cast(by omega:0<k))]
  linarith
 have l:=(mul_le_mul_of_nonneg_left (add_le_add (Qy h c b p q e o J) G) (by positivity)).t v
 unfold fai
 linarith only[O,l,(by
  rw[←aq (λ_ I=>xg h c b p q e o I)]
  exact(by
   let H:=(wR h c b p q e o).m3 (f:=λ_=>1) (u:=λ_=>1) (λ_ _=>zero_le_one) (λ_ _ _ _ _=>le_rfl)
   simpa only[mul_one,Av ((wR h c b p q e o).ne (bn q _))] using H):av (b1 X (LA δ θ i) x) _<=1)]
def HA v (f:cH E) θ R Y i b₀ x:=zG b₀ Y (pA x) R (c8 v f θ i) (c8 v f θ (i+1))
def ko v (f:cH E) θ R R' Y U i b₀ x:=HA v f θ R Y i b₀ x+HA v f θ R' U i b₀ x
lemma Pk(h:R3 S f θ m D X Y R)(c:x∈X) i(b:0<b₀):0<=HA S.v f θ R Y i b₀ x:=pyp b (h.Ht x c) ..
lemma Yf(h:T5 S.v f P X Y U n T m θ δ) (o:R3 S f θ m D X Y R)(hi:i< m) (J:x∈X)(c:x'∈X)(I:U.Nonempty)(e:0<k)(q:0<b₀) (u:θ (i+1)<=δ x x')(G:δ x x'<θ i) (b:KL S.v f Y x x' (δ x x')):e9 k*av Y (λy=>av U (fai S.v f θ R R' i k x x' y))<=2*HA S.v f θ R Y i b₀ x+HA S.v f θ R Y i b₀ x':=by
 obtain⟨a,A,b⟩:=b
 refine le_trans (mul_le_mul_of_nonneg_left (AV ?_) (e5 e).le) (Prt (τ:=f.L4) (h.pos _ hi) u G A e q (o.Ht x J) (o.Ht x' c) b)
 intro y _
 apply Au I
 intro z _
 change fai S.v f θ R R' i k x x' y z<=f3 (¬pss S.v f θ R i k x x' y)
 by_cases t:pss S.v f θ R i k x x' y<;>simp[fai,t,f3]
 split<;>simp
lemma fls(h:T5 S.v f P X Y U n T m θ δ) (I:R3 S f θ m D X Y R)(q:R3 S f θ m D X U R')(hi:i< m) (A:x∈X)(b:x'∈b1 X (LA δ θ i) x)(hy:Y.Nonempty) (hu:U.Nonempty)(Q:0<k)(u:0<b₀):let l:=LA δ θ (i+1)
  let c:=ko S.v f θ R R' Y U i b₀
  e9 k*av Y (λy=>av U (fai S.v f θ R R' i k x x' y))<=e9 k*f3 (l x'=l x)+2*c x+c x':=by
 intro l c
 have J:=Pk I A i u
 have O:=Pk q A i u
 have t:=Pk I (bs b) i u
 have s:=Pk q (bs b) i u
 obtain⟨b,j⟩:=Mb.1 b
 unfold c ko
 by_cases K:l x'=l x
 ·rw[lU K,mul_one]
  have J:=Au (f:=λy=>av U (fai S.v f θ R R' i k x x' y)) hy (a:=1) (λ_ _=>Au hu (λ_ _=>(lB _).2))
  linarith[mul_le_mul_of_nonneg_left J (e5 Q).le]
 rw[gf K,mul_zero]
 have e:=le_of_not_gt (λh'=>K ((h.t7 _ _ _ hi).2 h').s)
 have o:=(h.t7 x x' _ hi.le).1 j.s
 rcases h.Lea _ A _ b ((h.pos _ hi).te e) with G|G
 ·linarith only[O,s,Yf (R':=R') h I hi A b hu Q u e o G]
 have L:=Yf (R':=R) h.f1 q hi A b hy Q u e o G
 have B:av Y (λy=>av U (fai S.v f θ R R' i k x x' y))=av U (λz=>av Y (fai S.v f θ R' R i k x x' z)):=by
  rw[AW]
  exact aq (λ_ _=>aq (λ_ _=>congrArg f3 (propext and_comm)))
 rw[B]
 linarith only[J,t,L]
section
variable{q:Nat->Complex->Set Complex}
lemma Xh(h:SH.Zh X q n T m)(H:i< m)(b:x∈X):av (b1 X (q i) x) (λu=>f3 (q (i+1) u=q (i+1) x))=rt X q i x:=by
 rw[vf]
 exact ak b (λ_ _=>h.Vs _ _ (NC i) H _ _)
lemma DB(h:SH.Zh X q n T m)(hi:i< m)(c:X.Nonempty)(J:0<T):av X (rt X q i)<=2/(T:Real):=by
 obtain⟨A,_,e,u⟩:=h.Drp i hi
 have o (x)(b:x∈X):rt X q i x<=1/(T:Real)+f3 (x∈A):=by
  by_cases t:x∈A
  ·rw[lU t,←Xh h hi b]
   exact(Au (bn b (q i)) (λ_ _=>(lB _).2)).t (le_add_of_nonneg_left (by positivity))
  rw[gf t,add_zero,rt,dF,dF,div_div_div_cancel_right₀ (dr c).ne',div_le_div_iff₀ (dr (bn b _)) (by positivity),one_mul,mul_comm _ (T:Real)]
  exact_mod_cast u x b t
 refine(AV o).t ?_
 rw[AA,Av c,vf,fQ]
 have G:=(Nm T (Fc (show X∩A⊆A from fR))).t e
 have S:(#(X∩A):Real)/#X<=1/T:=by
  rw[div_le_div_iff₀ (dr c) (by positivity),one_mul,mul_comm]
  exact_mod_cast G
 exact(add_le_add le_rfl S).t (by rw[←add_div,one_add_one_eq_two])
end
def TA X Y U(f:Complex->Complex->Complex->Real):=av X (λx=>av Y (λy=>av U (f x y)))
lemma r4 X Y U f:TA X Y U f=TA Y U X (λy z x=>f x y z):=by
 unfold TA
 rw[AW]
 exact aq (λ_ _=>AW ..)
def RSK v (f:cH E) θ R R' Y U i k x x':=av Y (λy=>av U (fai v f θ R R' i k x x' y))
def Sk v (f:cH E) θ δ X R R' i a x y z:=Wr a (gN v f θ δ X R R' i x y z)
lemma kG(h:T5 S.v f P X Y U n T m θ δ) (u:R3 S f θ m D X Y R)(b:R3 S f θ m D X U R')(H:i< m) (G:X.Nonempty)(J:Y.Nonempty)(Q:U.Nonempty)(t:0<T) (K:6<=k)(A:0<=a)(o:12*(a*RE a)<=k) (O:0<b₀)(hl:2*a<=T):TA X Y U (Sk S.v f θ δ X R R' i a)<=3+(3*a/e9 k)*av X (ko S.v f θ R R' Y U i b₀):=by
 have e:=AV (X:=X) (λx q=>(let d:=q;let g:=A;show let A:=b1 X (LA δ θ i) x
  TA A Y U (Sk S.v f θ δ X R R' i a)<=2+a*av A (RSK S.v f θ R R' Y U i k x) by
  intro A
  rw[r4,show av A (RSK S.v f θ R R' Y U i k x)=TA A Y U (fai S.v f θ R R' i k x) from rfl,r4 A Y U (fai S.v f θ R R' i k x)]
  unfold TA Sk
  have q:=AV (X:=Y) (λy e=>AV (X:=U) (λz I=>SCR h u b H d e I K g o))
  simpa only[AA,Av Q,Av J,AM] using q))
 unfold TA at e
 rw[vR,AA,Av G,AM] at e
 apply e.t
 have p:=e5 (by omega:0<k)
 let d:=u;let g:=b;let s:=J;let j:0<k:=(by omega:0<k);have E:let l:=LA δ θ i
  let c:=ko S.v f θ R R' Y U i b₀
  e9 k*av X (λx=>av (b1 X l x) (RSK S.v f θ R R' Y U i k x))<=e9 k*(2/T)+3*av X c:=by
  intro l c
  have J (x)(o:x∈X):e9 k*av (b1 X l x) (RSK S.v f θ R R' Y U i k x)<=e9 k*rt X (LA δ θ) i x+2*c x+av (b1 X l x) c:=by
   have b:=AV (X:=b1 X l x) (λ_ u=>fls h d g H o u s Q j O)
   rw[AM,AA,AA,AM,Av (bn o l),Xh h.p6 H o] at b
   exact b
  have b:=AV J
  rw[AM,AA,AA,AM,AM,vR] at b
  linarith only[b,mul_le_mul_of_nonneg_left (DB h.p6 H G t) (e5 j).le]
 have c:a*(2/(T:Real))<=1:=by
  rw[←mul_div_assoc,div_le_iff₀ (by bound)]
  linarith
 apply le_of_mul_le_mul_left _ p
 rw[mul_add (e9 k) 3,←mul_assoc (e9 k) _,mul_div_cancel₀ _ p.ne']
 linarith only[mul_le_mul_of_nonneg_left E A,mul_le_mul_of_nonneg_left c p.le]
structure OW(m T k:Nat)(a b:Real):Prop where
 rg:6<=k
 n2:0<=a
 o6:12*(a*RE a)<=k
 pos:0<b
 cQ:2*a<=T
 cT:3*a/e9 k*b<=1
 log:Rl (6*(T:Real)*T)/b<=m*b
lemma VM(h:T5 S.v f P Y X U n T m θ δ) (b:R3 S f θ m D X Y R)(s:SP P D n C) (A:0<n)(H:C<=T)(w:OW m T k a b₀)(c:x∈X):(∑i∈range m,HA S.v f θ R Y i b₀ x)<=2*m*b₀:=by
 have o (u)(J:u∈Y)(y)(e:y∈Y):c8 S.v f θ 0 (pA x u)=c8 S.v f θ 0 (pA x y):=by
  rw[pw x u,pw x y]
  exact pJ h J e c (Nz _) (h.p6.f0 _ J _ e)
 have q:=pnp s h.sub (DN A h.p6.d1) (b.Ht x c) b.sub H h.p6.d1 _ (m:=m) (λi hi _ _=>EW h.A2 (h.pos _ hi) (NC i)) o w.pos
 exact q.t (by linarith only[w.log])
def Xk v (f:cH E) θ δ X R R' m a x y z:=∑i∈range m,Sk v f θ δ X R R' i a x y z
lemma Xp v (f:cH E) θ δ X R R' m a x y z:0<=Xk v f θ δ X R R' m a x y z:=sg (λ_ _=>le_max_left ..)
def Po v (f:cH E) θ δ X R R' x y z i:=Rl (m0 R (c8 v f θ i) (pA x y))+Rl (m0 R' (c8 v f θ i) (pA x z))-Rl (m0 X (LA δ θ i) x)
lemma Lj{α β}[DecidableEq β]{A}{x} (h:x∈A)(l:α->β):Rl (m0 A l x)<=0:=by
 apply rN (mJ h l).le
 rw[dF,div_le_one (dr ⟨_,h⟩)]
 exact_mod_cast Fc bs
lemma pro(q:R3 S f θ m D X Y R)(o:R3 S f θ m D X U R') (c:x∈X)(u:y∈Y)(A:z∈U)(i:ℕ) δ:let b:=Po S.v f θ δ X R R' x y z
    Rl (gN S.v f θ δ X R R' i x y z)=b (i+1)-b i:=by
  intro b
  have e:=q.Ht _ c _ u
  have h:=o.Ht _ c _ A
  rw[gN,Rd (mul_pos (rO e _ _) (rO h _ _)).ne' (rO c _ _).ne',Rm (rO e _ _).ne' (rO h _ _).ne']
  unfold b Po rt
  rw[Rd (mJ e _).ne' (mJ e _).ne',Rd (mJ h _).ne' (mJ h _).ne',Rd (mJ c _).ne' (mJ c _).ne']
  ring
end
end
section
variable{X' Y' U':Finset Complex}{s:Nat}{u u' u'':Complex->Set Complex}{l:Real->Set E}{x':Complex} {a b₀:Real}
section
def Am(s:Nat):=s^5
def T9(n:Nat)(X:Finset Complex)(u:Complex->Set Complex)(x:Complex):Nat:=2^i5 n X u x
def rT(s M N:Nat):=(Am s)^16*(max M N).sqrt
def pF n s D X Y u u' (l:Real->Set E) x y:=rT s (T9 n X u x) (T9 n Y u' y)*#(b1 D l (pA x y))<=#D
structure En(s T Z W:Nat):Prop where
 rg:1000<=s
 S5:2*Am s<=W
 KB:2^(s+1)<=W
 bC:Z<=T
 cQ:2*T<=s
lemma En.bF(h:En s T Z W):s+2<=Am s:=by
 let b:=h.rg
 let e:=ud (by omega:2<=s) (by decide:1<5)
 rw[pow_one] at e
 unfold Am;omega
lemma En.log(h:En s T Z W)(H:i<=s+1)(J:j<=s+1):gS (max (2^i) (2^j))<=Am s:=by
 refine(Sign.LN (max_le (NL (by simp) H) (NL (by simp) J))).t ?_
 rw[gS,nw (by decide:1<2)]
 exact h.bF
lemma En.l6(h:En s T Z W)(p:Gr P D n C B Z W) (H:i<=s+1)(J:j<=s+1):30*(2^i*2^j)^13<=n:=by
 apply le_trans _ p.wN
 have e:=h.KB
 apply Nm
 apply Np
 calc
  _<=(2*W)*(2*W):=NM ((NL (by simp) H).t (by omega:2^(s+1)<=2*W)) ((NL (by simp) J).t (by omega:2^(s+1)<=2*W))
  _<=_:=by
   have b:=p.T4.t p.sX
   rw[←sq]
   exact p4 (by omega) (by simp)
end
section
abbrev bX(h:Gl X u n L)(b:L<=2^s)(c:x∈X):=show _<=s+1 by
 apply(Ix (h _ c)).t ((Sign.LN b).t ?_)
 rw[gS,nw (by decide:1<2)]
lemma En.Zs(h:En s T Z W):0<Am s:=lt_of_lt_of_le (by omega:0<s+2) h.bF
lemma En.s5(h:En s T Z W):100*((s+2)*(s+2))*(s*s)<=Am s:=by
 let b:=h.rg
 let e:s+2<=2*s:=by omega
 calc _<=100*(2*s*(2*s))*(s*s):=Nl _ (Nm _ (NM e e))
  _=400*s^4:=by ring
  _<=s*s^4:=Nl _ (by omega)
  _=_:=(pow_succ' s 4).s
omit [Field E] in
lemma Prc(h:Gr P D n C B Z W)(e:En s T Z W)
  (hx:X⊆P)(hy:Y⊆P)(hf:Lb.F3 (X×ˢ Y) u u' l)
  (hX:n<=2*T*#X)(hY:n<=2*T*#Y)
  (hu:Gl X u n L)(hv:Gl Y u' n L)(hl:L<=2^s):100*#((X×ˢ Y).filter (λa=>pF n s D X Y u u' l a.1 a.2))<=#X*#Y:=by
 let J:=(X×ˢ Y).filter (λa=>pF n s D X Y u u' l a.1 a.2)
 let A:=range (s+2)×ˢ range (s+2)
 let v (i:P1):=(i5 n X u i.1,i5 n Y u' i.2)
 have O (i)(hi:i∈J):v i∈A:=by
  obtain⟨hx,hy⟩:=Fp.1 (Fm.1 hi).1
  exact Fp.2 ⟨FR.2 (Nu (bX hu hl hx)),FR.2 (Nu (bX hv hl hy))⟩
 have t:Am s*#J<=#A*(n*n):=by
  refine Aj v O ?_
  rintro⟨i,j⟩ hij
  obtain⟨hi,S⟩:=Fp.1 hij
  apply le_trans _ ((let d:=(i,j).1;let f:=(i,j).2;let k:=nf (FR.1 hi);let m:=nf (FR.1 S);by
   let V:=b6 n X u d
   let U:=b6 n Y u' f
   let H:=Am s
   let J:=Lb.rF (V×ˢ U) D l (rT s (2^d) (2^f))
   have hv:V⊆X:=Ff ..
   have hu:U⊆Y:=Ff ..
   have A:=(Fc hx).t h.card.le
   have G:=(Fc hy).t h.card.le
   have c:=(Fc hv).t A
   have g:=(Fc hu).t G
   have K:#J<=#V*#U:=(Fc (Ff ..)).t (FC ..).le
   by_cases F:n<=H*#V
   ·by_cases I:n<=H*#U
    ·have o:=Jf h.pos A (Subset.refl V) (T:=2*H) (by rw[mul_assoc];omega)
     have q:=Jf h.pos G (Subset.refl U) (T:=2*H) (by rw[mul_assoc];omega)
     have hs:=e.bF
     have M:Z<=H:=e.bC.t (by have:=e.cQ;unfold H;omega)
     have p:0<2*H:=by have:=h.T4.t M;omega
     have Q:=fp hv hu
     have t:=(h.I3 _ _ _ V U u u' l _ _ _ o q (hv.t hx) (hu.t hy)
      (by positivity) (by positivity) (e.l6 h k m) p (h.yi e.S5)
      (by rw[mul_assoc];omega) (by rw[mul_assoc];omega)
      (λa A b G=>hf a (Q A) b (Q G))).1 _
      (h.pB M (by positivity) (e.log k m))
     exact(Nl _ (by omega:H<=2*H)).t (t.le.trans (NM c g))
    exact(Nm H K).t
     (by rw[mul_left_comm];exact NM c ((not_le.1 I).le))
   exact(Nm H K).t
    (by rw[←mul_assoc];exact NM ((not_le.1 F).le) g)))
  apply Nm
  apply Fc
  intro a g
  obtain⟨g,e⟩:=Fm.1 g
  obtain⟨g,G⟩:=Fm.1 g
  obtain⟨o,q⟩:=Fp.1 g
  obtain⟨b,c⟩:=Prod.mk.inj e
  refine Fm.2 ⟨Fp.2 ⟨Fm.2 ⟨o,b⟩,Fm.2 ⟨q,c⟩⟩,?_⟩
  unfold pF T9 at G
  rw[b,c] at G;exact G
 rw[show A=range (s+2)×ˢ range (s+2) from rfl,FC,cr] at t
 have w:=NM (hX.t (Nl _ e.cQ))
  (hY.t (Nl _ e.cQ))
 apply No _ e.Zs
 calc
  _=100*(Am s*#J):=by rw[mul_left_comm]
  _<=100*((s+2)*(s+2)*(s*#X*(s*#Y))):=Nm _ (t.t (Nm _ w))
  _=100*((s+2)*(s+2))*(s*s)*(#X*#Y):=by ring
  _<=_:=Nl _ e.s5
end
lemma qO(h:R3 S f θ m D X Y R)(b:x∈X)(c:y∈Y) (U:¬pF n s D X Y u u' (c8 S.v f θ m) x y):1<=(rT s (T9 n X u x) (T9 n Y u' y):Real)*m0 R (c8 S.v f θ m) (pA x y):=by
 let g:=c8 S.v f θ m
 have o:=(Fc h.sub).t ((not_le.1 U).le.trans (Nm _ (Fc (λz e=>Mb.2 ⟨h.all _ (h.Ht x b y c) e,(Mb.1 e).2⟩))))
 rw[dF,←mul_div_assoc,le_div_iff₀ (dr ⟨_,h.Ht x b y c⟩),one_mul]
 exact_mod_cast o
lemma tgm(h:Gr P D n C B Z W)(g:En s T Z W) (b:x∈X)(c:X⊆P)(e:n<=2*T*#X) u:(T9 n X u x:Real)*m0 X u x<=2*s:=by
 have o:=bnh ((Fc c).t h.card.le) (show x∈b6 n X u _ from Fm.2 ⟨b,rfl⟩)
 rw[dF,←mul_div_assoc,div_le_iff₀ (dr ⟨_,b⟩),mul_assoc]
 exact_mod_cast o.t (Nm 2 (e.t (Nl _ g.cQ)))
lemma QZ{u v w:Real}(S:2<=s)(A:0<M)(U:0<u)(V:0<v)(W:0<w) (h:1<=(rT s M M:Real)*u)(b:1<=(rT s M M:Real)*v) (c:(M:Real)*w<=2*s):-(162*Rl s)<=Rl u+Rl v-Rl w:=by
 have g:=by
  have C:(rT s M M:Real)*rT s M M<=(s:Real)^160*M:=by exact_mod_cast(by
   unfold rT Am
   rw[max_self,mul_mul_mul_comm,←sq _,←pow_mul,←pow_mul]
   exact Nm _ (Nat.sqrt_le _))
  have e:=mul_le_mul h b zero_le_one (by positivity)
  rw[one_mul,mul_mul_mul_comm] at e
  exact e.t (mul_le_mul_of_nonneg_right C (by positivity))
 have q:(2:Real)<=s:=by exact_mod_cast S
 have hp:(0:Real)<s:=by linarith
 have e:w<=(s:Real)^162*(u*v):=by
  apply le_of_mul_le_mul_left _ (show(0:Real)<M by positivity)
  calc _<=(2:Real)*s:=c
   _<=(s:Real)*s:=by gcongr
   _<=((s:Real)*s)*(s^160*M*(u*v)):=le_mul_of_one_le_right (by positivity) g
   _=(M:Real)*(s^162*(u*v)):=by ring
 have o:=Rg W e
 rw[Rm (by positivity) (by positivity),Rm U.ne' V.ne',rp,NN] at o
 linarith
def ej n s m D X Y θ δ δ' v (f:cH E) x y:=f3 (pF n s D X Y (LA δ θ m) (LA δ' θ m) (c8 v f θ m) x y)
def BL n s m D X Y U θ δ δ' δ'' v (f:cH E) R R' a x y z:=Xk v f θ δ X R R' m a x y z+m*a*(ej n s m D X Y θ δ δ' v f x y+ej n s m D X U θ δ δ'' v f x z)
lemma bt(h:0<=a):0<=BL n s m D X Y U θ δ δ' δ'' v f R R' a x y z:=add_nonneg (Xp ..) (mul_nonneg (mul_nonneg (by simp) h) (add_nonneg (lB _).1 (lB _).1))
lemma BH(h:Gr P D n C B Z W)(g:En s T Z W) (Q:T5 S.v f P X Y U n T m θ δ) (q:R3 S f θ m D X Y R)(c:R3 S f θ m D X U R') (A:x∈X)(G:y∈Y)(J:z∈U)(ha:0<=a) (O:T9 n Y (LA δ' θ m) y<=T9 n X (LA δ θ m) x)
  (e:T9 n U (LA δ'' θ m) z<=T9 n X (LA δ θ m) x):m*a-162*Rl s<=BL n s m D X Y U θ δ δ' δ'' S.v f R R' a x y z:=by
 let L:=ej n s m D X Y θ δ δ' S.v f x y
 let M:=ej n s m D X U θ δ δ'' S.v f x z
 have t:=Xp S.v f θ δ X R R' m a x y z
 have l:0<=L:=(lB _).1
 have v:0<=M:=(lB _).1
 have hp:=RG (by exact_mod_cast(show 1<=s by have:=g.rg;omega):1<=(s:Real))
 have o (hc:1<=L+M):m*a-162*Rl s<=BL n s m D X Y U θ δ δ' δ'' S.v f R R' a x y z:=by
  refine le_trans (b:=(m:Real)*a) (by linarith) ?_
  exact(le_mul_of_one_le_right (by positivity) hc).t (le_add_of_nonneg_left t)
 by_cases H:pF n s D X Y (LA δ θ m) (LA δ' θ m) (c8 S.v f θ m) x y
 ·exact o (by rw[show L=1 from lU H];linarith)
 by_cases p:pF n s D X U (LA δ θ m) (LA δ'' θ m) (c8 S.v f θ m) x z
 ·exact o (by rw[show M=1 from lU p];linarith)
 refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by positivity:0<=(m:Real)*a) (add_nonneg l v)))
 linarith only[(let d:=O;show-(162*Rl s)<=Po S.v f θ δ X R R' x y z m by
  have O:=qO q A G H
  have V:=qO c A J p
  rw[rT,max_eq_left d] at O
  rw[rT,max_eq_left e] at V
  have hs:=g.rg
  refine QZ (by omega) (by unfold T9;positivity)
   (mJ (q.Ht x A y G) _) (mJ (c.Ht x A z J) _)
   (mJ A _) ?_ ?_ (tgm h g A Q.sub Q.p6.d1 _)
  ·rwa[rT,max_self]
  rwa[rT,max_self]),(let d:=A;let j:=G;show Po S.v f θ δ X R R' x y z m+m*a<=Xk S.v f θ δ X R R' m a x y z by
  let L:=Po S.v f θ δ X R R' x y z
  have G:L 0<=0:=by
   unfold L Po
   rw[BX d (λu I=>Q.p6.f0 u I x d),Ro,sub_zero]
   exact add_nonpos (Lj (q.Ht x d y j) _) (Lj (c.Ht x d z J) _)
  have A (i:Nat):L (i+1)-L i+a<=Sk S.v f θ δ X R R' i a x y z:=by
   rw[←(pro q c d j J i δ)];exact le_max_right ..
  have I:=Fs (s:=range m) (λi _=>A i)
  rw[Fd,sG,FN,nsmul_eq_mul,cr] at I
  exact le_trans (add_le_add (by linarith:L m<=L m-L 0) le_rfl) I)]
lemma kH(h:Gr P D n C B Z W)(e:En s T Z W) (G:T5 v f P X Y U n T m θ δ)(b:T5 v f P Y X U' n T m θ δ') (c:LF (tW T m)<=2^s):av X (λx=>av Y (ej n s m D X Y θ δ δ' v f x))<=1/100:=by
   let g (i:P1):=pF n s D X Y (LA δ θ m) (LA δ' θ m) (c8 v f θ m) i.1 i.2
   have b:av (X×ˢ Y) (λi=>f3 (g i))<=1/100:=by
    rw[vf,div_le_div_iff₀ (dr ((DN h.pos G.p6.d1).product (DN h.pos b.p6.d1))) (by norm_num),one_mul,mul_comm,FC,nc]
    exact_mod_cast Prc h e G.sub b.sub (EJ G b le_rfl) G.p6.d1 b.p6.d1 G.p6.sld b.p6.sld c
   unfold av at b⊢
   rw[fP,FC,nc,mul_comm,←div_div] at b
   rw[←iU]
   exact b
lemma BU(h:Gr P D n C B Z W)(e:En s T Z W) (H:T5 S.v f P X Y U n T m θ δ) (c:T5 S.v f P Y U X n T m θ δ')(b:T5 S.v f P U X Y n T m θ δ'') (G:R3 S f θ m D X Y R)(o:R3 S f θ m D X U R') (q:LF (tW T m)<=2^s)(w:OW m T k a b₀):TA X Y U (BL n s m D X Y U θ δ δ' δ'' S.v f R R' a)<=7*m+m*a*(1/100+1/100):=by
 have O:=h.T4.t e.bC
 have A:=(let d:=o;let j:=h.pos;let l:0<T:=(by omega);let p:=h.c4.t e.bC;show TA X Y U _<=7*m by
  have o:=DN j H.p6.d1
  have A:=Fs (s:=range m) (λi hi=>kG H G d (FR.1 hi) o (DN j c.p6.d1) (DN j b.p6.d1) l w.rg w.n2 w.o6 w.pos w.cQ)
  rw[Fd,FN,cr,nsmul_eq_mul,←fm,←vm X (range m) _] at A
  have u:0<k:=lt_of_lt_of_le (by decide) w.rg
  have L:0<=3*a/e9 k:=div_nonneg (mul_nonneg (by norm_num) w.n2) (e5 u).le
  have O (x)(o:x∈X):∑i∈range m,ko S.v f θ R R' Y U i b₀ x<=4*m*b₀:=by
   unfold ko
   rw[Fd]
   linarith only[VM c.f1 G h.uP j p w o,VM b d h.uP j p w o]
  have J:=mul_le_mul_of_nonneg_left (Au o O) L
  have q:=mul_le_mul_of_nonneg_left w.cT (by positivity:0<=(m:Real))
  have v:TA X Y U (Xk S.v f θ δ X R R' m a)=∑i∈range m,TA X Y U (Sk S.v f θ δ X R R' i a):=by
   unfold TA Xk
   simp only[vm]
  rw[v]
  exact A.t (by linarith only[J,q]))
 have Q:=add_le_add (kH h e H c.f1 q) (kH h e H.f1 b q)
 have g:=add_le_add A (mul_le_mul_of_nonneg_left Q (mul_nonneg (by positivity:(0:Real)<=m) w.n2))
 have J:=DN h.pos c.p6.d1
 have u:=DN h.pos b.p6.d1
 unfold TA BL
 simpa only[TA,AA,AM,Av u,Av J] using g
lemma Hk X Y U A B C:TA X Y U (λx y z=>A x y z+B y z x+C z x y)=TA X Y U A+TA Y U X B+TA U X Y C:=by
 rw[r4 Y U X B,r4 U X Y _,r4 U X Y C]
 unfold TA
 simp[AA]
lemma lrg(i j k:Nat):j<=i∧k<=i∨k<=j∧i<=j∨i<=k∧j<=k:=by omega
section
open Filter
open NY.Sign (BD step pT Hw Ld)
lemma gg(h:0<n):Rl n<=(gS n:Real):=by
 let e:(n:Real)<=2^gS n:=by exact_mod_cast(log_lt_self n).le
 apply(Rg (by bound) e).t
 rw[rp]
 exact mul_le_of_le_one_right (by simp) ((RL (by norm_num:(0:Real)<2)).t (by norm_num))
lemma EV:∀ᶠ n in FT,En (step n) (bR (Ty n)) (Ty n) (oO n):=by
 filter_upwards[oY ((RD.P2.c2 2).mul Bp) 1,pT.e (Fg 1000),pT.e (Sign.py 6)] with n b g c
 rw[one_mul] at b
 let o:=DW (step n)
 let C:=by
  let hu:0<gS (step n):=Nc _
  have h:gS (2*bR (Ty n))<gS (step n):=by omega
  exact(log_lt_self _).le.trans ((NL (by decide) (nf h)).t (Nw _ (by omega:step n≠0)))
 refine⟨g,(ud (by omega) (by decide:5<6)).t (c.t (Rb _)),?_,bh,C⟩
 have h:=ud (by omega:2<=step n) (by decide:1<4)
 rw[pow_one] at h
 exact NL (by decide) (by omega:step n+1<=step n^4)
lemma Gx(b:0<b₀)(hp:0<T)(e:1<=(j:Real)*(b₀*b₀)) (h:j*gS (6*T*T)<=m):Rl (6*(T:Real)*T)/b₀<=m*b₀:=by
 let c:=by
  simpa using gg (show 0<6*T*T by bound)
 rw[div_le_iff₀ b,mul_assoc (m:Real)]
 exact c.t ((le_mul_of_one_le_right (by simp) e).t (by rw[←mul_assoc,mul_comm _ (j:Real)];exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by bound)))
lemma Oy:∃(k:Nat)(b:Real),∀ᶠ n in FT,OW (d5 (step n)) (bR (Ty n)) k 1000000 b:=by
 let a:Real:=1000000
 let⟨k,c⟩:=exists_nat_gt (max 6 (12*(a*RE a)))
 have q:=by exact_mod_cast((le_max_left ..).t c.le:(6:Real)<=k)
 have hp:=e5 (by omega:0<k)
 have A:0<a:=by unfold a;norm_num
 let b:=(3*a/e9 k)⁻¹
 have h:0<b:=by unfold b;positivity
 refine⟨k,b,?_⟩
 filter_upwards[(show ∀ᶠ n in Filter.atTop,Real.log (6*(bR (Ty n):Real)*(bR (Ty n):Real))/b<=(d5 (Sign.step n):Real)*b from let d:=h;by
  obtain⟨j,J⟩:=exists_nat_gt (1/(b*b))
  have T:=((RD.P2.c2 6).mul Bp).mul Bp
  have h:1<=(j:Real)*(b*b):=(div_lt_iff₀ (by positivity)).1 J|>.le
  filter_upwards[oY T j,Tt.e (FE 0)] with n c g
  exact Gx d (g.te bh) h c),Tt.e (Fg 2000000)] with n g o
 refine⟨q,A.le,(le_max_right ..).t c.le,h,?_,?_,g⟩
 ·have G:(2000000:Real)<=bR (Ty n):=by exact_mod_cast o.t bh
  linarith
 exact(mul_inv_cancel₀ (by positivity:3*a/e9 k≠0)).le
lemma Ub(h:Gr P D n C B Z W)(e:En s T Z W) (g:SH.t9 T s<=2^s)(hp:2*(2^s*2^s)<ringChar F) (hw:OW (d5 s) T k 1000000 b₀)(o:0<d5 s)(S:SG E F) (hf:XF S.v P n T (d5 s)):False:=by
 have c:=(let d:=d5 s;let i:=1000000;let j:=e;let l:=g;show d*i-162*Rl s<=3*(7*d+d*i*(1/100+1/100)) by
  obtain⟨f,X,Y,U,t,K,a,H,b,c,e⟩:=hf
  have I:=(Nm 2 (NM l l)).tl hp
  obtain⟨R,M⟩:=R3.Zx S b c.f1 h.uP h.pos I
  obtain⟨V,m⟩:=R3.Zx S c e.f1 h.uP h.pos I
  obtain⟨L,g⟩:=R3.Zx S e b.f1 h.uP h.pos I
  let A:=BL n s d D X Y U t K a H S.v f R L i
  let p:=BL n s d D Y U X t a H K S.v f V R i
  let Q:=BL n s d D U X Y t H K a S.v f L V i
  have v (x)(hx:x∈X)(y)(hy:y∈Y)(z)(hz:z∈U):d*i-162*Rl s<=A x y z+p y z x+Q z x y:=by
   have w:0<=A x y z:=bt hw.n2
   have u:0<=p y z x:=bt hw.n2
   have o:0<=Q z x y:=bt hw.n2
   rcases lrg (T9 n X (LA K t d) x) _ _ with⟨J,G⟩|⟨J,G⟩|⟨J,G⟩
   ·exact(BH h j b M g.f1 hx hy hz hw.n2 J G).t (by change A x y z<=_;linarith only[u,o])
   ·exact(BH h j c m M.f1 hy hz hx hw.n2 J G).t (by change p y z x<=_;linarith only[w,o])
   exact(BH h j e g m.f1 hz hx hy hw.n2 J G).t (by change Q z x y<=_;linarith only[w,u])
  have r:d*i-162*Rl s<=TA X Y U _:=aW (DN h.pos b.p6.d1) (λx hx=>aW (DN h.pos c.p6.d1) (λy hy=>aW (DN h.pos e.p6.d1) (v x hx y hy)))
  rw[Hk] at r
  exact r.t ((add_le_add (add_le_add (BU h j b c e M g.f1 l hw) (BU h j c e b m M.f1 l hw)) (BU h j e b c g m.f1 l hw)).t (by linarith)))
 have q:=e.rg
 have hs:Rl s<=1024*d5 s:=(gg (by omega:0<s)).t (by exact_mod_cast(by have:=qh s;omega))
 have b:(0:Real)<d5 s:=by exact_mod_cast o
 linarith only[c,hs,b]
lemma kU(H:0<C) d:∀ᶠ n in FT,∀(P:Finset Complex)(D:Finset Real),SP P D n C->DG.Gn P-> ∃p,BD (step n) p∧∀{E F:Type}[Field E][Field F][Fintype F](S:SG E F)(f:cH E),ringChar F=p->rW S f P p d->¬F1 f P:=by
 let⟨B,A⟩:=twg H d
 let⟨k,b,K⟩:=Oy
 filter_upwards[A,K,EV,DX.e (FE 0)] with n O w J m
 intro P D Q u
 let⟨h,l,p,o,q,U⟩:=O P D Q u
 refine⟨p,o,?_⟩
 intro E F _ _ _ S f g G c
 exact Ub h J l (by omega) w m S (U S f g G c)
end
end
end
end NY.Flw
end
section
open Finset WithZero
open scoped Classical
namespace NY.OF
open NY.SH NY.Ph NY.Sw NY.Sw.oo
open Filter NumberField IsDedekindDomain
open scoped NumberField
section
variable{R:Type}[CommRing R][IsDedekindDomain R]{K:Type}[Field K] [Algebra R K][IsFractionRing R K]{F:Type}[Field F]
lemma hvs
  (v:HeightOneSpectrum R)(π:R→+*F)(J:∀a,π a≠0↔a∉v.asIdeal):Nonempty (SG K F):=by
 let w:=v.valuation K
 let j:=algebraMap R K
 have T (x:K)(X:w x<=1):∃a b:R,π b≠0∧x*j b=j a:=by
  obtain⟨a,b,e⟩:=v.exists_primeCompl_mul_eq_of_integer x X
  exact⟨a,b,(J b).2 b.prop,e⟩
 have S(x:K):∃c:F,(1<w x->c=0)∧∀a b,π b≠0->x*j b=j a->c*π b=π a:=by
  by_cases X:w x<=1
  ·obtain⟨a,b,B,e⟩:=T x X
   refine⟨π a/π b,λh=>(X.not_gt h).elim,?_⟩
   intro u t _ s
   have f:a*t=u*b:=by
    apply IsFractionRing.injective R K
    change j (a*t)=j (u*b)
    rw[map_mul,map_mul,←e,←s,mul_right_comm]
   rw[div_mul_eq_mul_div,div_eq_iff B,←map_mul,←map_mul,f]
  refine⟨0,λ_=>rfl,?_⟩
  intro a b B e
  have f:=congrArg w e
  rw[map_mul,v.valuation_eq_one_iff_notMem.2 ((J b).1 B),mul_one] at f
  exact(X (f.le.trans (v.valuation_le_one a))).elim
 choose r H using S
 refine⟨w,r,?_,?_,?_⟩
 ·intro x y X Y
  obtain⟨a,b,B,e⟩:=T x X
  obtain⟨c,d,D,s⟩:=T y Y
  have n:π (b*d)≠0:=by rw[map_mul];exact mul_ne_zero B D
  apply mul_right_cancel₀ n
  rw[(H _).2 (a*d-c*b) (b*d) n (by
   rw[map_sub,map_mul,map_mul,map_mul,←e,←s];ring),map_sub,map_mul,map_mul,map_mul,←(H _).2 a b B e,←(H _).2 c d D s]
  ring
 ·intro x y X Y
  obtain⟨a,b,B,e⟩:=T x X
  obtain⟨c,d,D,s⟩:=T y Y
  have n:π (b*d)≠0:=by rw[map_mul];exact mul_ne_zero B D
  apply mul_right_cancel₀ n
  rw[(H _).2 (a*c) (b*d) n (by
   rw[map_mul,map_mul,←e,←s];ring),map_mul,map_mul,←(H _).2 a b B e,←(H _).2 c d D s]
  ring
 intro x
 by_cases X:w x<=1
 ·obtain⟨a,b,B,e⟩:=T x X
  have f:=congrArg w e
  rw[map_mul,(v.valuation_eq_one_iff_notMem.2 ((J b).1 B)),mul_one] at f
  rw[f,v.valuation_eq_one_iff_notMem,←J,←(H _).2 a b B e,mul_ne_zero_iff,and_iff_left B]
 exact iff_of_false (not_not.2 ((H _).1 (not_le.1 X))) (not_le.1 X).ne'
end
section
variable{E F:Type}[Field E][Field F]{K:Type}[Field K][NumberField K] {P:Finset Complex}{n C d p:Nat}{D:Finset Real}
lemma vI(K:Type)[Field K][NumberField K](j:NJ p):∃(F:Type)(_:Field F)(_:Fintype F),Nonempty (SG K F)∧ringChar F=p∧Ft F<=p^Module.finrank ℚ K:=by
 let⟨v,T,H⟩:∃v:HeightOneSpectrum (𝓞 K),(p:𝓞 K)∈v.asIdeal/\v.asIdeal.absNorm∣p^Module.finrank ℚ K:=by
  let I:=Ideal.span {(p:𝓞 K)}
  have H:I.absNorm=p^Module.finrank ℚ K:=by rw[show I=Ideal.span _ from rfl,Ideal.absNorm_span_natCast,RingOfIntegers.rank]
  have t:I≠⊤:=by
   intro e
   have S:=one_lt_pow₀ j.one_lt (Module.finrank_pos (R:=ℚ) (M:=K)).ne'
   rw[←H,e,Ideal.absNorm_top] at S
   exact(lt_irrefl _ S)
  obtain⟨M,m,h⟩:=Ideal.exists_le_maximal I t
  have s:(p:𝓞 K)∈M:=(Ideal.span_singleton_le_iff_mem M).1 h
  have a:M≠⊥:=by
   intro e
   rw[e,Ideal.mem_bot] at s
   exact(tz.2 j.ne_zero) s
  exact⟨⟨M,m.isPrime,a⟩,s,H ▸ Ideal.absNorm_dvd_absNorm_of_le h⟩
 let F:=𝓞 K ⧸ v.asIdeal
 let _:Field F:=Ideal.Quotient.field _
 let b:v.asIdeal.absNorm≠0:=by
  intro e
  rw[e,zero_dvd_iff] at H
  exact(pow_ne_zero _ j.ne_zero) H
 let _:=(Ideal.absNorm_ne_zero_iff _).1 b
 let _:=iP F
 refine⟨F,‹_›,‹_›,hvs v _ (λ_=>not_congr Ideal.Quotient.eq_zero_iff_mem),?_,?_⟩
 ·let a:=(Ideal.Quotient.eq_zero_iff_mem (I:=v.asIdeal)).2 T
  rw[map_natCast] at a
  rcases(Nat.dvd_prime j).1 (ringChar.dvd (R:=F) a) with e|e
  ·let h:(ringChar F:F)=0:=CharP.cast_eq_zero ..
   rw[e,cO] at h
   exact(one_ne_zero h).elim
  exact e
 let e:=tV (pow_pos j.pos _) H
 rw[Ideal.absNorm_apply,Submodule.cardQuot_apply] at e
 rw[←Ny]
 exact e
section
open scoped ComplexConjugate
section
open NY.RD (Q det)
variable{L:Subfield Complex}{x y:Complex}
def E4(L:Subfield Complex)(x:Complex):L:=if h:x∈L then⟨x,h⟩ else 0
lemma eV(h:x∈L):((E4 L x:L):Complex)=x:=by rw[E4,dif_pos h]
lemma qM x y:((s0 (x,y):Complex)^2)=(x-y)*(conj x-conj y):=by
 rw[←map_sub,Cm,Cn,Cw]
 rfl
end
end
end
end NY.OF
end
section
open Finset WithZero
open scoped Classical ComplexConjugate
namespace NY.Ob
open NY.SH NY.Ph NY.Sw NY.Sw.oo
open Filter
variable{E F:Type}[Field E][Field F]{K:Type}[Field K][CharZero K] {P V:Finset Complex}{n C d p:Nat}{D:Finset Real}{S:SG K F}
section
open NY.OF
open NY.RD (Q det)
variable{L:Subfield Complex}{a b x y:Complex}
def m3(a b x:Complex):=a*x+b
lemma vU a b x y:m3 a b x-m3 a b y=a*(x-y):=by rw[m3,m3,add_sub_add_right_eq_sub,mul_sub]
def Gf(L:Subfield Complex)(a b:Complex):cH L:=⟨λx=>(E4 L (m3 a b x),E4 L (conj (m3 a b x))),λt=>E4 L (a*conj a*(t:Complex)^2)⟩
def HX(L:Subfield Complex)(P:Finset Complex) a b:=∀x∈P,m3 a b x∈L∧conj (m3 a b x)∈L
lemma HX.f8(h:HX L P a b)(A:a≠0)(G:DG.Gn P):F1 (Gf L a b) P:=by
 let i:fI (m3 a b):=λ_ _ e=>mul_left_cancel₀ A (add_right_cancel e)
 constructor
 ·intro x X y Y
  let H:=L.mul_mem (L.sub_mem (h x X).1 (h y Y).1) (L.sub_mem (h x X).2 (h y Y).2)
  apply Subtype.ext
  let e:a*conj a*(s0 (x,y):Complex)^2=(m3 a b x-m3 a b y)*(conj _-conj (m3 a b y)):=by rw[qM,←map_sub,←map_sub,vU,map_mul];ring
  rw[←e] at H
  simp only[Gf,Q,PF,PS,L.coe_mul,L.coe_sub,eV H,eV (h x X).1,eV (h x X).2,eV (h y Y).1,eV (h y Y).2]
  exact e
 ·intro x X y Y e
  exact i ((eV (h x X).1).s.t ((congrArg Subtype.val e).t (eV (h y Y).1)))
 ·intro x X y Y e
  exact i ((starRingEnd Complex).injective ((eV (h x X).2).s.t ((congrArg Subtype.val e).t (eV (h y Y).2))))
 intro x X y Y z g c Z f e
 let H:=congrArg Subtype.val e
 simp only[Gf,det,PF,PS,L.coe_sub,L.coe_mul,L.coe_zero,eV (h x X).1,eV (h x X).2,eV (h y Y).1,eV (h y Y).2,eV (h z g).1,eV (h z g).2,sub_eq_zero] at H
 rw[←map_sub,←map_sub,vU,vU,map_mul,map_mul] at H
 apply SK.nk G X Y g c Z f
 apply mul_left_cancel₀ (mul_ne_zero A ((map_ne_zero_iff _ (starRingEnd Complex).injective).2 A))
 linear_combination-H
lemma HX.bou(h:HX L P a b)(e:∀x∈P,S0 d (m3 a b x)):Th (d^3) (f0 (Gf L a b)) P∧Th (d^3) (s4 (Gf L a b)) P:=by
 constructor<;>intro x X y Y z Z<;>
  apply(wM L.subtype _).1<;>
  let t:=(e x X).rh (e y Y) (e z Z)
 ·simpa only[f0,Gf,map_div₀,map_sub,Sa,eV (h x X).1,eV (h y Y).1,eV (h z Z).1] using t
 simpa only[s4,Gf,map_div₀,map_sub,Sa,eV (h x X).2,eV (h y Y).2,eV (h z Z).2] using(wM (starRingEnd Complex) _).2 t
end
lemma S4{B:Nat}(h:SP P D n C)(v:V⊆P)(s:n<=B*#V):SP V D #V (C*B+1):=⟨⟨rfl,λx y Y=>(Fc (ff _ v)).t (h.basic.f5 x y Y),λ_ X _ H=>h.basic.c5 _ (v X) _ (v H)⟩,h.pos,h.s6.t ((Nm _ s).t (by grind)),λc t=>(Fc (ff _ v)).t (h.pA c t)⟩
end NY.Ob
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.AQ
open NY.Ob NY.Sw NY.Sw.oo NY.SH NY.Ph
variable{P V:Finset Complex}{n C d e B k m:Nat}{D:Finset Real} {x y z w t a b c r s:Complex}{i j:P1}
section
open NY.OF
open NY.RD (Q det)
variable{u v:Complex->Complex}{L:Subfield Complex}
structure Pu(P:Finset Complex)(u v:Complex->Complex):Prop where
 e6:∀x∈P,∀y∈P,∀z∈P,∀w∈P,s0 (x,y)=s0 (z,w)-> (u x-u y)*(v x-v y)=(u z-u w)*(v z-v w)
 fst:∀x∈P,∀y∈P,x≠y->u x-u y≠0
 snd:∀x∈P,∀y∈P,x≠y->v x-v y≠0
 gen:∀x∈P,∀y∈P,∀z∈P,x≠y->x≠z->y≠z-> (u y-u x)*(v z-v x)-(v y-v x)*(u z-u x)≠0
def GI L(u:Complex->Complex):=λx=>E4 L (u x)
lemma HU(h:∀x∈P,u x∈L)(U:∀x∈P,eW d (u x)):Th ((d+1)^3) (GI L u) P:=by
 intro x X y Y z Z
 apply(wM L.subtype _).1
 simpa only[GI,map_div₀,map_sub,Sa,eV (h x X),eV (h y Y),eV (h z Z)] using (U x X).s6.rh (U y Y).s6 (U z Z).s6
lemma npc(U:0<C) d:∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->∀u v,(∀x∈P,eW d (u x))->(∀x∈P,eW d (v x))->¬Pu P u v:=by
 filter_upwards[Flw.kU U (2*(d+1)^3+1)] with n M
 intro P D s k u v B c h
 let K (z:Complex)(Z:z∈P.image u∪P.image v):S0 (d+1) (id z):=by
  rcases fU.1 Z with q|q<;>obtain⟨x,X,rfl⟩:=Fi.1 q
  ·exact(B x X).s6
  exact(c x X).s6
 let⟨L,_,A⟩:=common K
 let H (x)(X:x∈P):u x∈L:=(A _ (Fu _ (FM u X))).1
 let g (x)(X:x∈P):v x∈L:=(A _ (Fr _ (FM v X))).1
 let⟨f,E,G,J⟩:=(let a:=H;let b:=g;show ∃f:cH L,F1 f P∧f0 f=GI L u∧s4 f=GI L v by
  let R (t:Real)(i:P1):=i∈P×ˢ P∧s0 i=t
  let e (t:Real):=if s:∃i,R t i then s.choose else(0,0)
  let m:=λx=>(GI L u x,GI L v x)
  let q:=λi:P1=>Q (m i.1-m i.2)
  refine⟨⟨m,λt=>q (e t)⟩,⟨?_,?_,?_,?_⟩,rfl,rfl⟩
  ·intro x X y Y
   have k:∃i,R (s0 (x,y)) i:=⟨(x,y),Fp.2 ⟨X,Y⟩,rfl⟩
   have T:R (s0 (x,y)) (e (s0 (x,y))):=by
    unfold e
    rw[dif_pos k]
    exact k.choose_spec
   let j:=e (s0 (x,y))
   obtain⟨Z,I⟩:=Fp.1 T.1
   change q j=q (x,y)
   apply Subtype.ext
   simp only[q,m,Q,PF,PS,L.coe_mul,L.coe_sub,GI,eV (a _ X),eV (a _ Y),eV (b _ X),eV (b _ Y)]
   have H:=h.e6 _ Z _ I x X y Y T.2
   simp only[j,eV (a _ Z),eV (a _ I),eV (b _ Z),eV (b _ I)]
   exact H
  ·intro x X y Y H
   by_contra g
   exact h.fst x X y Y g (sub_eq_zero.2 ((eV (a _ X)).s.t
    ((congrArg Subtype.val H).t (eV (a _ Y)))))
  ·intro x X y Y H
   by_contra g
   exact h.snd x X y Y g (sub_eq_zero.2 ((eV (b _ X)).s.t
    ((congrArg Subtype.val H).t (eV (b _ Y)))))
  intro x X y Y z Z l o p H
  apply h.gen _ X _ Y _ Z l o p
  simpa only[m,det,PF,PS,L.coe_sub,L.coe_mul,L.coe_zero,GI,eV (a _ X),eV (a _ Y),eV (a _ Z),eV (b _ X),eV (b _ Y),eV (b _ Z)] using congrArg Subtype.val H)
 let⟨p,o,O⟩:=M P D s k
 let⟨F,_,_,⟨S⟩,l,_⟩:=vI L o.prime
 let _:Fact p.Prime:=⟨o.prime⟩
 let _:CharP F p:=l ▸ (inferInstance:CharP F (ringChar F))
 exact O S f l (n8 S (G.s ▸ HU H B) (J.s ▸ HU g c)) E
end
section
open Polynomial
def qd(a b c:Complex):=Polynomial.C a*X^2+Polynomial.C b*X+Polynomial.C c
def zj a b c:=(qd a b c).roots.toFinset
lemma zM(Z:a*t^2+b*t+c=0)(q:a≠0∨b≠0∨c≠0):t∈zj a b c:=by
 let o:qd a b c≠0:=by
  intro h
  let l (i:Nat):=congrArg (λp:Complex[X]=>p.coeff i) h
  let H:=l 0
  let f:=l 1
  let g:=l 2
  simp[qd,coeff_add,coeff_C_mul,coeff_X_pow] at H f g
  exact q.elim (λh=>h g) (λh=>h.elim (λh=>h f) (λh=>h H))
 exact MF.2 ((mem_roots o).2 (by simpa[IsRoot,qd] using Z))
lemma q4(u:eW d a)(v:eW e b)(M:eW m c) (T:¬eW (d*e*m*2) t)(Z:a*t^2+b*t+c=0)(s:Complex):a*s^2+b*s+c=0:=by
 by_contra J
 obtain⟨A,o,H⟩:=u
 obtain⟨B,p,g⟩:=v
 obtain⟨L,q,l⟩:=M
 let R:=A×ˢ B×ˢ L
 let f (z:Complex×Complex×Complex):=zj z.1 z.2.1 z.2.2
 apply T
 refine⟨R.biUnion f,?_,λσ=>Fb.2 ⟨(σ a,σ b,σ c),Fp.2 ⟨H _,Fp.2 ⟨g _,l _⟩⟩,?_⟩⟩
 ·have G:#R<=d*e*m:=by
   rw[show R=_ from rfl,FC,FC,mul_assoc]
   exact NM o (NM p q)
  refine fB.trans ((Fs (λz (_:z∈R)=>by
    refine(Mt _).t ((card_roots' _).t ?_)
    unfold qd
    compute_degree!)).t ?_)
  rw[FN,smul_eq_mul]
  exact Nl _ G
 refine zM (a:=σ a) (b:=σ b) (c:=σ c) ?_ ?_
 ·simpa only[map_add,map_mul,map_pow,map_zero] using congrArg σ Z
 simp only[ne_eq,map_eq_zero_iff σ σ.j]
 by_contra! h
 simp[h.1,h.2.1,h.2.2] at J
end
section
lemma qN(H:a*t^2+b*t+c≠0):∀ᶠ n:Nat in FT,a*(n:Complex)^2+b*(n:Complex)+c≠0:=by
 let g:a≠0∨b≠0∨c≠0:=by
  grind
 rw[←Nat.cofinite_eq_atTop]
 filter_upwards[((zj a b c).finite_toSet.preimage (Ni (R:=Complex)).injOn).eventually_cofinite_notMem] with n f
 exact λZ=>f (zM Z g)
def RY d(u:Complex->Complex):=∃x y:Complex,eW d x∧eW d y∧∀t,u t=x+t*y
variable{u v f g l:Complex->Complex}
lemma RY.vO(h:RY d u)(T:eW e t):eW (d*(e*d)) (u t):=by
 let⟨x,y,X,Y,U⟩:=h
 rw[U]
 exact X.add (T.mul Y)
lemma RY.Lv(h:RY d u)(H:u t≠0):∀ᶠ n:Nat in FT,u n≠0:=by
 let⟨x,y,_,_,U⟩:=h
 simpa[U,mul_comm,add_comm] using(qN (a:=0) (b:=y) (c:=x) (t:=t) (by grind))
def HC(d:Nat):=d*d*(d*d)
def yC d:=HC d*HC d
def xC d:=HC d*yC d*HC d*2
lemma RY.E5(h:RY d u)(k:RY d v)(i:RY d f)(j:RY d g):∃a b c,eW (HC d) a∧eW (yC d) b∧eW (HC d) c∧∀t,u t*v t-f t*g t=a*t^2+b*t+c:=by
 let⟨a,b,J,K,H⟩:=h
 let⟨c,e,C,L,o⟩:=k
 let⟨p,q,P,M,A⟩:=i
 let⟨r,s,O,S,G⟩:=j
 exact⟨b*e-q*s,(a*e+b*c)-(p*s+q*r),a*c-p*r,(K.mul L).sub (M.mul S),((J.mul L).add (K.mul C)).sub ((P.mul S).add (M.mul O)),(J.mul C).sub (P.mul O),λt=>by rw[H,o,A,G];ring⟩
end
section
def PL d(u:Complex->Complex->Complex)(P:Finset Complex):=∀x∈P,RY d (λt=>u t x)
variable{u v:Complex->Complex->Complex}
lemma PL.d2(h:PL d u P)(X:x∈P)(Y:y∈P):RY (d*d) (λt=>u t x-u t y):=(by
   let c:=(h _ X);let e:=h _ Y
   obtain⟨x,y,X,Y,T⟩:=c
   obtain⟨a,b,A,H,S⟩:=e
   exact⟨x-a,y-b,X.sub A,Y.sub H,λt=>by simp only[T,S];ring⟩)
lemma PL.injective(h:PL d u P)(i:∀x∈P,∀y∈P,x≠y->u t x-u t y≠0):∀ᶠ n:Nat in FT,∀x∈P,∀y∈P,x≠y->u n x-u n y≠0:=by
 refine(P.eventually_all).2 λx X=>P.eventually_all.2 λy Y=>?_
 by_cases p:x=y
 ·exact Eventually.of_forall λ_ H=>(H p).elim
 exact((h.d2 X Y).Lv (i _ X _ Y p)).m λ_ f _=>f
def Qe d:=d*((xC (d*d)+1)*d)
lemma Pu.g4(h:Pu P (u t) (v t))(L:PL d u P)(M:PL d v P):∃a:Complex,Pu P (u a) (v a)∧(∀x∈P,eW (Qe d) (u a x))∧(∀x∈P,eW (Qe d) (v a x)):=by
 let⟨a,A,H⟩:∃a,Pu P (u a) (v a)∧eW (xC (d*d)+1) a:=by
  by_cases T:eW (xC (d*d)) t
  ·exact⟨t,h,T.mono (NC _)⟩
  let⟨n,f⟩:=(show ∀ᶠ n:Nat in FT,Pu P (u n) (v n) by
   have o:∀ᶠ n:Nat in FT,∀x∈P,∀y∈P,∀z∈P,x≠y->x≠z->y≠z->(u n y-u n x)*(v n z-v n x)-(v n y-v n x)*(u n z-u n x)≠0:=by
    refine P.eventually_all.2 λx X=>P.eventually_all.2 λy Y=>P.eventually_all.2 λz Z=>?_
    by_cases S:x≠y∧x≠z∧y≠z
    ·exact((let e:=h.gen _ X _ Y _ Z S.1 S.2.1 S.2.2;show ∀ᶠ n:Nat in FT,(λt=>u t y-u t x) n*(λt=>v t z-v t x) n-(λt=>v t y-v t x) n*(λt=>u t z-u t x) n≠0 by
     obtain⟨a,b,c,_,_,_,o⟩:=(L.d2 Y X).E5 (M.d2 Z X) (M.d2 Y X) (L.d2 Z X)
     simp only[o] at e⊢
     exact qN e)).m λ_ l _ _ _=>l
    exact Eventually.of_forall λ_ H f g=>(S ⟨H,f,g⟩).elim
   filter_upwards[o,L.injective h.fst,M.injective h.snd] with n l H f
   refine⟨?_,H,f,l⟩
   intro x X y Y z Z w s q
   obtain⟨a,b,c,A,o,J,H⟩:=(L.d2 X Y).E5 (M.d2 X Y) (L.d2 Z s) (M.d2 Z s)
   rw[←sub_eq_zero,H]
   exact q4 A o J T ((H t).s.t (sub_eq_zero.2 (h.e6 _ X _ Y _ Z _ s q))) n).exists
  exact⟨n,f,(fwn _).mono (by omega)⟩
 exact⟨a,A,λx X=>(L _ X).vO H,λx X=>(M _ X).vO H⟩
end
section
def br(x y:Complex):=(x-y)/conj (x-y)
lemma BN(h:x≠y):br x y≠0:=div_ne_zero (sub_ne_zero.2 h) ((map_ne_zero _).2 (sub_ne_zero.2 h))
lemma bQ(h:x≠y):br x y*conj (br x y)=1:=by
 rw[br,map_div₀,starRingEnd_self_apply]
 let A:=sub_ne_zero.2 h
 let H:conj (x-y)≠0:=(map_ne_zero _).2 A
 field_simp
def pA p s x:=br x p/s
def rh(p q x:Complex):=(x-p)/(q-p)
def YY p q s:=s/br q p
def o7 p q s x:=pA p s x/(pA p s x-pA q s x)
def arm p q s x:=-o7 p q s x*pA q s x
variable{p q:Complex}
lemma Phs(h:p≠q)(S:s≠0):YY p q s≠0:=div_ne_zero S (BN h.s)
lemma n3(hs:s*conj s=1):s≠0:=λh=>by grind
lemma Oq(o:pA p s x-pA q s x≠0)(h:p≠q) (g:x≠p)(l:x≠q)(hs:s≠0):rh p q x=o7 p q s x+YY p q s*arm p q s x:=by
 let H:rh p q x=YY p q s*pA p s x*conj (rh p q x):=by
  have A:=sub_ne_zero.2 h.s
  have f:=sub_ne_zero.2 g
  have c:conj (q-p)≠0:=(map_ne_zero _).2 A
  have g:conj (x-p)≠0:=(map_ne_zero _).2 f
  rw[rh,YY,pA,br,br,map_div₀]
  field_simp
 have f:rh p q x-1=YY p q s*pA q s x*(conj (rh p q x)-1):=by
  have f:rh p q x-1=(x-q)/(q-p):=by
   rw[rh,div_sub_one (sub_ne_zero.2 h.s),sub_sub_sub_cancel_right]
  have A:=sub_ne_zero.2 h.s
  have g:=sub_ne_zero.2 l
  have c:conj (q-p)≠0:=(map_ne_zero _).2 A
  have l:conj (x-q)≠0:=(map_ne_zero _).2 g
  rw[←map_one (starRingEnd Complex),←map_sub,f,map_one,f,YY,pA,br,br,map_div₀]
  field_simp
 unfold arm o7
 field_simp
 linear_combination-(pA q s x)*H+(pA p s x)*f
end
section
variable{p q:Complex}{u v:Complex->Complex}
lemma yf x y p q:rh p q x-rh p q y=(x-y)/(q-p):=by rw[rh,rh,←sub_div,sub_sub_sub_cancel_right]
lemma YB(Q:DG.Gn V)(g:p≠q)(T:t≠0) (U:∀x∈V,u x=rh p q x) (P:∀x∈V,v x=t*conj (rh p q x)):Pu V u v:=by
 let A:=sub_ne_zero.2 g.s
 let J:conj (q-p)≠0:=(map_ne_zero _).2 A
 let d (x)(h:x∈V)(y)(Y:y∈V):u x-u y=(x-y)/(q-p):=by
  rw[U x h,U y Y,yf]
 let D (x)(h:x∈V)(y)(Y:y∈V):v x-v y=t*(conj (x-y)/conj (q-p)):=by
  rw[P x h,P y Y,←mul_sub,←map_sub,yf,map_div₀]
 constructor
 ·intro x h y Y z Z w W f
  let G:=congrArg (λb:Real=>(b:Complex)^2) f
  simp[OF.qM,←map_sub] at G
  rw[d _ h _ Y,D _ h _ Y,d _ Z _ W,D _ Z _ W]
  field_simp
  linear_combination G
 ·intro x h y Y H
  rw[d _ h _ Y]
  exact div_ne_zero (sub_ne_zero.2 H) A
 ·grind
 intro x h y Y z Z H l o f
 rw[d _ Y _ h,D _ Y _ h,d _ Z _ h,D _ Z _ h] at f
 apply SK.nk Q h Y Z H l o
 field_simp at f
 apply mul_left_cancel₀ T
 linear_combination-f
def o2 p q s t x:=o7 p q s x+t*arm p q s x
def T4 p q s t x:=conj (arm p q s x)+t*conj (o7 p q s x)
def See p q s d x:=x≠p∧x≠q∧eW d (pA p s x)∧eW d (pA q s x)
def KF d:=d*(d*d)*(d+1)
end
lemma crw{α β:Type*}[DecidableEq α][DecidableEq β]{I:Finset α}
{X}(W:α->Finset β)(w:∀i∈I,W i⊆X) (f:#X=n)(H:0<n)(l:2*B^2<#I) (T:∀i∈I,∀j∈I,i≠j->2*B^2*#(W i∩W j)<=n):B*(∑i∈I,#(W i))<#I*n:=by
 let k:=#I
 have K:0<k:=lt_of_le_of_lt (by omega) l
 have s:2*B^2*(∑p∈I×ˢ I,#(W p.1∩W p.2))<=k*(k*n+2*B^2*n):=by
  rw[fP,fm]
  refine le_trans (Fs (g:=λ_=>k*n+2*B^2*n) ?_) ?_
  ·intro i P
   rw[fm]
   calc
    _<=∑j∈I,(n+if j=i then 2*B^2*n else 0):=by
     refine Fs λj J=>?_
     by_cases h:j=i
     ·rw[if_pos h]
      exact(Nm _ ((Fc (FL.t (w i P))).t f.le)).t (ND ..)
     grind
    _=_:=by rw[Fd,FN,smul_eq_mul,tQ,if_pos P]
  rw[FN,smul_eq_mul]
 have c:=RD.Hm I X W w
 rw[f] at c
 by_contra! o
 have F:2*(k*n)^2<2*(k*n)^2:=calc _<=2*(B*∑i∈I,#(W i))^2:=Nm _ (Np o _)
  _=2*B^2*(∑i∈I,#(W i))^2:=by rw[mul_pow,mul_assoc]
  _<=_:=Nm _ c
  _=n*(2*B^2*(∑p∈I×ˢ I,#(W p.1∩W p.2))):=by ring
  _<=n*(k*(k*n+2*B^2*n)):=Nm _ s
  _<n*(k*(k*n+k*n)):=nF (nF (Nat.add_lt_add_left (nO l H) _) K) H
  _=_:=by ring
 exact F.false
def fan(P:Finset Complex)(s:Complex) d p:=P.filter λx=>x≠p∧eW d (pA p s x)
def Sy(P:Finset Complex)(s:Complex) d:=P.offDiag.filter λi=>eW d (br i.1 i.2/s)
lemma ZJ P(s:Complex) d:#(Sy P s d)=∑p∈P,#(fan P s d p):=by
 let h:Sy P s d=(P×ˢ P).filter (λi=>i.1≠i.2∧eW d (pA i.2 s i.1)):=by
  ext i
  rw[Sy,Fm,Fm,Fo,Fp]
  simp[pA,and_assoc]
 let w (p:Complex):#(fan P s d p)=∑x∈P,if x≠p∧eW d _ then 1 else 0:=by
  rw[←sf,FN,smul_eq_mul,mul_one];rfl
 simp_rw [w]
 let S (A:Finset P1)(f:P1->Prop)[DecidablePred f]:#(A.filter f)=∑i∈A,if f i then 1 else 0:=by
  rw[←sf,FN,smul_eq_mul,mul_one]
 rw[h,S,fP,fT]
lemma Td C B d:∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->∀s:Complex,s*conj s=1->∀p∈P,∀q∈P,p≠q->B*#(fan P s d p∩fan P s d q)<n:=by
 let⟨m,M⟩:=eT.1 (npc (Nc (C*B)) (Qe (KF d)))
 filter_upwards[FE (B*m)] with n J
 intro P D T t s S p f q g l
 let V:=fan P s d p∩fan P s d q
 let j:V⊆P:=FL.t (Ff ..)
 let o (x)(X:x∈V):See p q s d x:=by
  let⟨X,Y⟩:=fi.1 X
  let⟨_,X,K⟩:=Fm.1 X
  let⟨_,Y,k⟩:=Fm.1 Y
  exact⟨X,Y,K,k⟩
 let b:=f;let c:=g;let e:=l;let h:Pu V (o2 p q s (YY p q s)) (T4 p q s (YY p q s)):=by
  let l (x)(X:x∈V):rh p q x=o2 p q s (YY p q s) x:=by
   let⟨f,g,_⟩:=o x X
   exact Oq (let a:=g;by
    apply sub_ne_zero.2
    rw[ne_eq,pA,pA,div_left_inj' (n3 S),br,br,div_eq_div_iff ((map_ne_zero _).2 (sub_ne_zero.2 f)) ((map_ne_zero _).2 (sub_ne_zero.2 a))]
    intro g
    apply SK.nk t (j X) c b a f e.s
    rw[←neg_sub x q,←neg_sub x p,map_neg,map_neg]
    simpa only[neg_mul,mul_neg,neg_neg,mul_comm] using g) e f g (n3 S)
  refine AQ.YB (λU K=>t U (K.t j)) e (Phs e (n3 S)) (λx X=>(l x X).s) ?_
  intro x X
  rw[l x X,o2,T4,map_add,map_mul,mul_add,←mul_assoc,(by rw[YY,map_div₀,div_mul_div_comm,S,bQ e.s,div_one]:YY p q s*conj (YY p q s)=1),one_mul,add_comm]
 let⟨A,v⟩:PL (KF d) (o2 p q s) V∧PL (KF d) (T4 p q s) V:=by
  have l (x)(X:x∈V):eW (KF d) (o7 p q s x)∧eW (KF d) (arm p q s x):=by
   obtain⟨_,_,H,f⟩:=o x X
   have g:eW (d*(d*d)) _:=H.div (H.sub f)
   exact⟨g.mono (Nr _ (Nc d)),(g.neg.mul f).mono (Nm _ (NC d))⟩
  exact⟨λx X=>⟨_,_,(l x X).1,(l x X).2,λ_=>rfl⟩,λx X=>⟨_,_,(l x X).2.BA,(l x X).1.BA,λ_=>rfl⟩⟩
 let⟨_,L,K,k⟩:=h.g4 A v
 by_contra! H
 let G:=lt_of_not_ge λu=>J.ng (H.trans (Nm _ u))
 exact M _ G.le V D (S4 T j H) (λU K=>t U (K.t j)) _ _ K k L
lemma Ky C B d:∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P-> ∀s:Complex,s*conj s=1->B*#(Sy P s d)<n^2:=by
 filter_upwards[Td C (2*B^2) d,FE (2*B^2)] with n l g
 intro P D Q G s S
 rw[ZJ,sq,←Q.basic.s3]
 rw[←Q.basic.s3] at g
 exact crw _ (λi _=>Ff ..) rfl (by omega) g (λp h q H f=>(l _ _ Q G _ S p h q H f).le.trans Q.basic.s3.ge)
section
variable{ι:Type}[Fintype ι]{G:ι->Zy} {T τ:Zy}
def Tl(P:Finset Complex):=P.offDiag×ˢ P.offDiag
def n0(t:P1×P1):=br t.1.1 t.1.2/br t.2.1 t.2.2
def a2(T τ:Zy) t:=T (n0 t)=τ (n0 t)
def s9 P T τ:=#((Tl P).filter (a2 T τ))
def rF P d:=(Tl P).filter (λt=>eW d (n0 t))
lemma Za P:#(Tl P)=#P.offDiag^2:=by rw[Tl,FC,sq]
lemma TJ{α:Type}(A:Finset α) f[DecidablePred f]:#(A.filter f)=∑x∈A,if f x then 1 else 0:=by rw[←sf,FN,smul_eq_mul,mul_one]
end
section
variable{ι:Type}[Fintype ι]{G:ι->Zy}{x y:Complex}
variable{K τ:Zy}{a b:Complex}
def Gd P d(G:ι->Zy):=∀x∈(Tl P).image n0,My d x-> ∀y,d*#(nV.filter (λi=>G i x=y))<=2*Ft ι
lemma Gd.t5(h:Gd P d G)(l:d*#(rF P d)<=#(Tl P))(τ:Zy):d*(∑i,s9 P (G i) τ)<=3*Ft ι*#(Tl P):=by
 let A:=Tl P
 let m:=Ft ι
 let g (t)(T:t∈A):d*(∑i,if a2 (G i) τ t then 1 else 0)<=2*m+d*m*(if eW d _ then 1 else 0):=by
  rw[←TJ]
  split_ifs with H
  ·rw[mul_one]
   exact((Nm _ (FF ..)).t (Nm _ cU.le)).t (ND ..)
  rw[mul_zero,add_zero]
  exact h _ (FM n0 T) (yN H) _
 have s:=Fs g
 rw[←fm,Fd,FN,←fm,←TJ,smul_eq_mul] at s
 let f:d*m*#(rF P d)<=m*#A:=by
  rw[mul_comm d,mul_assoc]
  exact Nm _ l
 simp only[s9,TJ]
 rw[fT]
 exact s.t ((Na le_rfl f).t (by unfold A m;ring_nf;exact le_rfl))
def Df P B K τ:=2*B^2*s9 P K τ<#(Tl P)
lemma Df.ne(h:Df P B K τ)(f:0<B):K≠τ:=by
 intro rfl
 let H:=congrArg ir (show(Tl P).filter (a2 K K)=Tl P from FO λ_ _=>rfl)
 exact h.ng (H.ge.t (Nt _ (by bound)))
lemma Gd.pack[Nonempty ι](h:Gd P d G)(v:d*#(rF P d)<=#(Tl P)) (J:0<#(Tl P))(p:0<B)(f:6*B^2*k<d):∃T:Finset Zy,#T=k∧(T:Set Zy).Pairwise (Df P B):=by
 induction k with
 |zero=>exact⟨∅,cE,by simp⟩
 |succ k ih=>
  let⟨T,g,o⟩:=ih ((Nm _ (NC k)).tl f)
  let⟨t,H⟩:∃t,∀τ∈T,Df P B t τ:=by
   let a:=v;let b:=g.s ▸ (Nm _ (NC k)).tl f
   have S:=Fs (s:=T) λτ _=>h.t5 a τ
   rw[←fm,FN,smul_eq_mul,fT] at S
   by_contra! p
   have A (i:ι)(_:i∈nV):#(Tl P)<=2*B^2*(∑τ∈T,s9 P (G i) τ):=by
    obtain⟨τ,H,o⟩:=p (G i)
    exact(not_lt.1 o).t (Nm _ (iG (f:=λv=>s9 P (G i) v) (λ_ _=>Nz _) H))
   have g:=Fs A
   rw[FN,cU,smul_eq_mul,←fm] at g
   have u:=nO b (nP (fY (α:=ι)) J)
   exact u.ng (calc _<=d*(2*B^2*(∑i,∑τ∈T,s9 P (G i) τ)):=Nm _ g
    _=2*B^2*(d*(∑i,∑τ∈T,s9 P (G i) τ)):=by ring
    _<=_:=Nm _ S
    _=_:=by ring)
  refine⟨insert t T,by rw[fo (λu=>(H t u).ne p rfl),g],?_⟩
  intro x X y A Y
  rcases fN.1 X with rfl|l<;>rcases fN.1 A with rfl|L
  ·exact(Y rfl).elim
  ·exact H y L
  ·(let c:=H x l;rwa[Df,(λP y x=>(by
    have c:a2 y x=a2 x y:=funext λ_=>propext eq_comm
    rw[s9,s9,c]:s9 P y x=s9 P x y))])
  exact o l L Y
def Pac P B(T:Finset Zy):=∀s∈T,∀τ∈T,s≠τ->∀E⊆P.offDiag,∀c:Complex,(∀i∈E,s (br i.1 i.2)=c*τ (br i.1 i.2))->B*#E<#P^2
lemma Df.l6(h:Df P B K τ){E:Finset P1}(H:E⊆P.offDiag) (u:∀i∈E,K (br i.1 i.2)=c*τ (br i.1 i.2)):B*#E<#P^2:=by
 by_contra! f
 apply h.ng
 rw[Za]
 calc _<=(#P^2)^2:=Np (by rw[oD,sq];omega) _
  _<=_:=Np f 2
  _=B^2*#E^2:=mul_pow ..
  _<=_:=NM (by omega) (let a:=H;by
   by_cases S:c=0
   ·have H:E=∅:=Fq λi hi=>by
     have H:=u i hi
     rw[S,zero_mul,map_eq_zero_iff K K.j] at H
     exact BN (Fo.1 (a hi)).2.2 H
    simp[H]
   rw[sq,←FC]
   apply Fc
   intro t T
   obtain⟨hi,J⟩:=Fp.1 T
   refine Fm.2 ⟨Fp.2 ⟨a hi,a J⟩,?_⟩
   simp[a2,n0,u _ hi,u _ J,mul_div_mul_left _ _ S])
lemma pack C k B (q:0<B):∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->∃T:Finset Zy,#T=k∧Pac P B T:=by
 let d:=6*B^2*k+1
 filter_upwards[(by
  filter_upwards[Ky C (2*d) d,Fg 2] with n h f
  intro P D Q U
  have H (i:P1)(hi:i∈P.offDiag):d*#(P.offDiag.filter (λj=>eW d (n0 (j,i))))<=#P.offDiag:=by
   have V:=h P D Q U _ (bQ (Fo.1 hi).2.2)
   rw[oD,Q.basic.s3]
   change d*#(Sy P (br i.1 i.2) d)<=n*n-n
   rw[mul_assoc,sq] at V
   have hw:2*n<=n*n:=Nl _ f
   apply Nat.le_sub_of_add_le
   omega
  have c:=Fs H
  rw[←fm,FN,smul_eq_mul] at c
  simp only[rF,Tl,TJ,fP,FC]
  rw[fT]
  simpa only[TJ] using c:∀ᶠ n in FT,∀P D,SP P D n C->DG.Gn P->d*#(rF P d)<=#(Tl P)),Fg 2] with n v A
 intro P D Q U
 rw[←Q.basic.s3] at A
 let u:0<#(Tl P):=by
  rw[Za,oD,←Nb]
  let g:0<#P:=by omega
  let l:0<#P-1:=by omega
  positivity
 let⟨I,_,_,G,o⟩:=smp ((Tl P).image n0) (Nc (6*B^2*k))
 let V:Gd P d G:=o
 let⟨T,J,p⟩:=V.pack (v _ _ Q U) u q (lS _)
 exact⟨T,J,λ_ H _ f h _ L _ M=>(p H f h).l6 L M⟩
end
end NY.AQ
end
section
open Finset
open scoped Classical
namespace NY.Vei
variable{α β γ:Type}{I:Finset α}{U:Finset (α×α)} {G H:β->Finset α}{d m n l K J B:Nat} {p:α->β->Real}{a:β->Real}{y:β}
def Cv n K B(G:β->Finset α):=∃L:Finset (Finset α),#L<=B∧∀y,∃U∈L,G y⊆U∧K*#U<=K*#(G y)+n
lemma Cv.add(h:Cv n K B G)(g:Cv m K J H)(D:∀y,Disjoint (G y) (H y)):Cv (n+m) K (B*J) (λy=>G y∪H y):=by
 let⟨L,e,b⟩:=h
 let⟨M,f,c⟩:=g
 refine⟨(L×ˢ M).image (λi=>i.1∪i.2),fl.trans ((FC ..).le.trans (NM e f)),λy=>?_⟩
 let⟨U,u,p,j⟩:=b y
 let⟨V,v,k,hf⟩:=c y
 refine⟨U∪V,Fi.2 ⟨(U,V),Fp.2 ⟨u,v⟩,rfl⟩,uu p k,?_⟩
 refine(Nm K (FU ..)).t ?_
 rw[fD (D y),mul_add,mul_add]
 omega
def S3(I:Finset α)(p:α->β->Real)(a:β->Real) y:=I.filter λx=>p x y<a y
def OR(I:Finset α)(p:α->β->Real) y:=(I×ˢ I).filter λz=>p z.1 y<p z.2 y
def bF(I:Finset α)(U:Finset (α×α))(K:Nat):=I.filter λx=>#I<K*#(U.filter (λz=>z.1=x))
lemma bgs(u:K^2*#U<=#I*#I):K*#(bF I U K)<=#I:=by
 by_cases n:#I=0
 ·let b:=FF I (λx=>#I<K*#(U.filter (λz=>z.1=x)))
  unfold bF
  rw[show(I.filter _).card=0 by omega]
  simp
 let e (x)(h:x∈bF I U K):#I<=K*#(U.filter _):=(Fm.1 h).2.le
 let s:=Fs e
 rw[FN,smul_eq_mul,←fm,Fe _ _ (λz:α×α=>z.1)] at s
 apply NO _ (nZ n)
 rw[mul_assoc]
 refine(Nm _ s).t ?_
 rw[←mul_assoc,←sq]
 exact(Nm _ (FF ..)).t u
lemma bnl(K n m:Nat)(h:m<=n):K*m/n<=K:=by
 rcases NQ n with rfl|b
 ·simp
 exact aV (by rw[mul_comm n];exact Nm _ h)
lemma smb(M:m<=n)(_hl:l<=n)(e:K*m/n=K*l/n):K*m<=K*l+n:=by
 rcases NQ n with rfl|f
 ·simp[show m=0 by omega]
 let h:=tO (K*m) n
 have b:=tO (K*l) n
 have c:=Nat.mod_lt (K*m) f
 rw[e] at h
 omega
def uw(I:Finset α) p(a:β->Real)(K:Nat) U(m:Nat):=I.filter λx=>∃z,OR I p z⊆U∧K*#(S3 I p a z)/#I=m∧p x z<a z
lemma U8(h:OR I p y⊆U) (hu:K^2*#U<=K^2*#(OR I p y)+#I*#I) (A:K*#(S3 I p a y)/#I=m):K*#(uw I p a K U m)<=K*#(S3 I p a y)+3*#I:=by
 let L:=uw I p a K U m
 let R:=U \ OR I p y
 let T:=bF I R K
 have O:K*#T<=#I:=bgs (by
  rw[cS h,mB]
  omega)
 rcases(L \ T).eN with b|b
 ·have c:=(Nm _ (Fc (sdiff_eq_empty_iff_subset.1 b))).t O
  change K*#L<=_
  omega
 obtain⟨x,X,r⟩:=(L \ T).mi (λx=>p x y) b
 obtain⟨X,o⟩:=mem_sdiff.1 X
 obtain⟨l,z,Z,q,B⟩:=Fm.1 X
 let J:=R.filter λw=>w.1=x
 have V:K*#J<=#I:=not_lt.1 λD=>o (Fm.2 ⟨l,D⟩)
 have C:#(L \ T)<=#(S3 I p a z)+#J:=by
  have c:(L \ T) \ S3 I p a z⊆J.image Ps:=by
   intro i k
   obtain⟨c,d⟩:=mem_sdiff.1 k
   have l:i∈I:=(Fm.1 (mem_sdiff.1 c).1).1
   have g:=le_of_not_gt λf=>d (Fm.2 ⟨l,f⟩)
   have M:(x,i)∈R:=mem_sdiff.2 ⟨Z (Fm.2 ⟨Fp.2 ⟨(Fm.1 X).1,l⟩,B.te g⟩),λf=>(not_lt.2 (r _ c)) (Fm.1 f).2⟩
   exact Fi.2 ⟨(x,i),Fm.2 ⟨M,rfl⟩,rfl⟩
  have v:=(Fc c).t fl
  have u:=le_card_sdiff (s:=S3 I p a z) (t:=L \ T)
  omega
 have d:=smb (FF I (λi=>p i z<a z)) (FF I (λi=>p i y<a y)) (q.t A.s)
 change K*#(S3 I p a z)<=K*#(S3 I p a y)+#I at d
 have S:=le_card_sdiff (s:=T) (t:=L)
 have j:#L<=#T+#(L \ T):=by omega
 have e:=Nm K (j.t (NA C #T))
 rw[mul_add,mul_add] at e
 change K*#L<=_
 omega
lemma Cv.IU(h:Cv (#I*#I) ((3*K)^2) B (OR I p)) a:Cv #I K (B*(3*K+1)) (S3 I p a):=by
 let⟨L,e,c⟩:=h
 let f (z:Finset _×Nat):=uw I p a (3*K) z.1 z.2
 refine⟨(L×ˢ range (3*K+1)).image f,fl.trans ?_,λy=>?_⟩
 ·rw[FC,cr]
  exact Nl _ e
 let⟨U,u,b,w⟩:=c y
 let m:=3*K*#(S3 I p a y)/#I
 refine⟨f (U,m),FM f (Fp.2 ⟨u,FR.2 (Nu (bnl _ _ _ (FF ..)))⟩),λx X=>Fm.2 ⟨(Fm.1 X).1,y,b,rfl,(Fm.1 X).2⟩,?_⟩
 let hc:=U8 (a:=a) (m:=m) b w rfl
 grind
section
def fk r(f:α->β->Real):=∃(g:Fin r->α->Real)(h:Fin r->β->Real),∀x y,f x y=∑i,g i x*h i y
variable{f g:α->β->Real}
lemma fk.ofs{ι:Type}[Fintype ι](u:ι->α->Real)(v:ι->β->Real) (H:Ft ι=d)(h:∀x y,f x y=∑i,u i x*v i y):fk d f:=let e:=(eO H).symm;⟨u∘e,v∘e,λx y=>(h x y).t (Equiv.sum_comp e _).s⟩
lemma fk.add(F:fk m f)(G:fk n g):fk (m+n) (λx y=>f x y+g x y):=by
 let⟨u,v,b⟩:=F
 let⟨c,V,h⟩:=G
 refine fk.ofs (Sum.elim u c) (Sum.elim v V) (by simp) ?_
 intro x y
 simp only[Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,b,h]
lemma fk.mul(F:fk m f)(G:fk n g):fk (m*n) (λx y=>f x y*g x y):=by
 let⟨u,v,b⟩:=F
 let⟨c,V,h⟩:=G
 refine fk.ofs (ι:=Fin m×Fin n) (λi x=>u i.1 x*c i.2 x) (λi y=>v i.1 y*V i.2 y) (by simp) ?_
 intro x y
 simp only[FY,b,h,sM,fm]
 rw[fT]
 refine fc rfl λ_ _=>fc rfl λ_ _=>?_
 ring
lemma fk.ll(F:fk m f)(a:α->Real):fk m (λx y=>a x*f x y):=by
 let⟨u,v,h⟩:=F
 refine⟨λi x=>a x*u i x,v,λx y=>?_⟩
 simp[h,fm,mul_assoc]
lemma fk.right(F:fk m f)(a:β->Real):fk m (λx y=>a y*f x y):=by
 let⟨u,v,h⟩:=F
 refine⟨u,λi y=>a y*v i y,λx y=>?_⟩
 simp[h,fm,mul_left_comm]
lemma fk.sub(F:fk m f)(G:fk n g):fk (m+n) (λx y=>f x y-g x y):=by simpa only[sub_eq_add_neg] using F.add (by simpa[neg_one_mul] using G.ll (λ_=>-1))
lemma fk.pur(u:α->Real)(v:β->Real):fk 1 (λx y=>u x*v y):=⟨λ_=>u,λ_=>v,λ_ _=>by simp⟩
lemma fk.sum{ι:Type}[Fintype ι]{g:ι->α->β->Real}(G:∀i,fk m (g i)):fk (Ft ι*m) (λx y=>∑i,g i x y):=by
 choose u v h using G
 refine fk.ofs (ι:=ι×Fin m) (λi=>u i.1 i.2) (λi=>v i.1 i.2) (by simp) ?_
 intro x y
 simp only[FY,h]
lemma fk.succ(F:fk (m+1) f):∃(u:α->Real)(v:β->Real)(r:α->β->Real),fk m r∧∀x y,f x y=u x*v y+r x y:=by
 let⟨u,v,h⟩:=F
 refine⟨u 0,v 0,λx y=>∑i:Fin m,u i.succ x*v i.succ y,⟨λi=>u i.succ,λi=>v i.succ,λ_ _=>rfl⟩,λx y=>?_⟩
 rw[h,Fv]
end
section
def neg(I:Finset α)(f:α->β->Real)(y:β):=I.filter λx=>f x y<0
def wN:Nat->Nat->Nat
 | 0,_=>1
 |r+1,K=>let b:=wN r ((3*K)^2)*(3*K+1);wN r K*(b*b)
def gE m:=∀{α β:Type}(I:Finset α)(f:α->β->Real),fk m f->∀K,Cv #I K (wN m K) (neg I f)
variable{f r:α->β->Real}
lemma gE.dwn(h:gE m)(b:fk m r)(u:α->Real)(v:β->Real) (j:∀x∈I,0<u x)(e:∀x∈I,∀y,f x y=r x y-u x*v y)(K:Nat):Cv #I K (wN m ((3*K)^2)*(3*K+1)) (neg I f):=by
 let g (x)(y):=(u x)⁻¹*r x y
 have A:neg I f=S3 I g v:=by
  funext y
  apply iF
  intro x X
  rw[e x X y,sub_lt_zero]
  exact(inv_mul_lt_iff₀ (j x X)).symm
 have T:neg (I×ˢ I) (λz y=>g z.1 y-g z.2 y)=OR I g:=by
  ext y z
  simp only[neg,OR,Fm,sub_lt_zero]
 have t:fk m g:=b.ll λx=>(u x)⁻¹
 have S:=h (I×ˢ I) _ (by
  obtain⟨u,v,h⟩:=t
  refine⟨λi z=>u i z.1-u i z.2,v,λz y=>?_⟩
  simp[h,sub_mul]:fk m (λz:α×α=>λy=>g z.1 y-g z.2 y)) ((3*K)^2)
 rw[T,FC] at S
 rw[A]
 exact S.IU v
abbrev Cv.split(R:α->Prop)[DecidablePred R] (h:Cv #(I.filter R) K B (neg (I.filter R) f)) (g:Cv #(I.filter λx=>¬R x) K J (neg (I.filter λx=>¬R x) f)):=by
 let D (y):Disjoint (neg (I.filter R) f y) (neg (I.filter λx=>¬R x) f y):=FD.2 λ_ b c=>(Fm.1 (Fm.1 c).1).2 (Fm.1 (Fm.1 b).1).2
 let j:(λy=>neg (I.filter R) f y∪neg (I.filter λx=>¬R x) f y)=neg I f:=by
  ext y i
  simp only[neg,fU,Fm]
  tauto
 let e:=h.add g D
 rw[j,FA] at e
 exact e
lemma Dg(m:Nat):gE m:=by
 induction m with
 |zero=>
  intro α β I f T K
  obtain⟨g,h,e⟩:=T
  have b (y):neg I f y=∅:=by simp[neg,e]
  exact⟨{∅},by simp[wN],λy=>⟨∅,by simp,by simp[b],by simp⟩⟩
 |succ m ih=>
  intro α β I f T K
  obtain⟨u,v,r,c,e⟩:=T.succ
  rw[wN]
  refine Cv.split (λx=>u x=0) ?_ (Cv.split (λx=>0<u x) ?_ ?_)
  ·let A:=I.filter λx=>u x=0
   have b:neg A f=neg A r:=by
    funext y
    exact iF λx X=>by rw[e,(Fm.1 X).2,zero_mul,zero_add]
   rw[show neg _ f=_ from b]
   exact ih A r c K
  ·refine ih.dwn c u (λy=>-v y) (λ_ X=>(Fm.1 X).2) ?_ _
   intro x _ y
   rw[e];ring
  refine ih.dwn c (λx=>-u x) v ?_ ?_ _
  ·intro x X
   obtain⟨b,i⟩:=Fm.1 X
   have j:=(Fm.1 b).2
   exact neg_pos.2 (lt_of_le_of_ne (le_of_not_gt i) j)
  intro x _ y
  rw[e];ring
end
def w4(I:Finset α)(f:α->β->Real) y:=I.filter λx=>f x y<=0
lemma Cv.mono(h:Cv m K B G)(f:m<=n):Cv n K B G:=by
 let⟨L,c,h⟩:=h
 refine⟨L,c,λy=>?_⟩
 let⟨S,s,e,b⟩:=h y
 exact⟨S,s,e,b.t (NA f _)⟩
lemma fk.xv(j:fk d p) I K:Cv #I K (wN (d+1) K) (w4 I p):=by
 choose e h using λy=>(let a:α->Real:=(λx=>p x y);(by
  let S:=I.filter (λx=>0<a x)
  by_cases T:S.Nonempty
  ·obtain⟨i,t,h⟩:=ei S a T
   refine⟨a i,λx X=>⟨λb=>b.tl (Fm.1 t).2,λb=>?_⟩⟩
   exact le_of_not_gt λc=>b.ng (h x (Fm.2 ⟨X,c⟩))
  refine⟨1,λx X=>⟨λh=>h.tl zero_lt_one,λ_=>?_⟩⟩
  exact le_of_not_gt λh=>T ⟨x,Fm.2 ⟨X,h⟩⟩:∃e:Real,∀x∈I,a x<=0↔a x<e))
 convert Dg (d+1) I _ (j.sub (fk.pur (λ_=>1) e)) K using 1
 funext y
 refine iF λx X=>?_
 simp only[one_mul,sub_lt_zero]
 exact h y x X
end NY.Vei
end
section
open Finset
open scoped Classical
namespace NY.DM
open NY.Vei
variable{α β γ ι:Type}{P A S W:Finset α}{G:β->Finset α} {F:Finset γ}{V:γ->Finset α}{J n T B k r s:Nat} {E:Finset ι}{u:ι->γ}{x y:ι->α}{L:Finset (Finset α)}
def Sk T n(A S:Finset α):=if 2<=#(A∩S)∧T*#A*#S<n*#(A∩S) then T*#(A∩S) else 0
lemma o7(a:2<=#A):#A^2<=2*#A.offDiag:=by
 let h:=Nl #A a
 rw[oD,sq]
 omega
def OP P F(V:γ->Finset α) n:=∀S⊆P,∑f∈F,#(V f∩S).offDiag<=3*n*#S^2
lemma OP.SPL(p:OP P F V n)(s:S⊆P) T:∑f∈F,#(V f)*Sk T n (V f) S<=6*n^2*#S:=by
 rcases NQ #S with h|h
 ·rw[FZ.1 h]
  simp[Sk]
 apply No _ h
 rw[fm]
 refine(Fs (λf _=>(let a:=V f;(by
  unfold Sk
  split
  ·next h=>calc _=(T*#a*#S)*#(a∩S):=by ring
     _<=n*#(a∩S)*#(a∩S):=Nl _ h.2.le
     _=n*#(a∩S)^2:=by ring
     _<=n*(2*#(a∩S).offDiag):=Nm _ (o7 h.1)
     _=_:=by ring
  simp:#S*(#a*Sk T n a S)<=2*n*#(a∩S).offDiag)))).t ?_
 rw[←fm]
 exact(Nm _ (p S s)).t (le_of_eq (by ring))
def c8(L:Finset (Finset α)) a:=L.filter λW=>a∈W
def c0 L(P:Finset α) c:=P.filter λa=>c8 L a=c
def KG(L:Finset (Finset α)) W:=L.powerset.filter λc=>W∈c
lemma jH L(a:α):c8 L a∈L.powerset:=FW.2 (Ff ..)
lemma Cll L (P:Finset α):∑c∈L.powerset,#(c0 L P c)=#P:=(iA (s:=P) (f:=c8 L) (t:=L.powerset) (λa _=>jH L a)).s
lemma Yc(h:W∈L) P:∑c∈KG L W,#(c0 L P c)=#(P∩W):=by
 unfold c0
 rw[Fe]
 congr 1
 ext a
 rw[Fm,KG,Fm,fi]
 rw[and_iff_right (jH L a)]
 simp[true_and,c8,Fm,h]
def cT L P T n(A:Finset α):=3*#A+∑c∈L.powerset,Sk T n A (c0 L P c)
lemma ym(e:0<n)(d:A⊆P)(h:W∈L)(w:T^2*#W<=2*n) (K:T*2^#L<=#A):T*#(A∩W)<=cT L P T n A:=by
 have b:=Fs (s:=KG L W) (λc _=>(let f:=c0 L P c;(by
  unfold Sk
  split
  ·exact ND ..
  next h=>
   by_cases p:2<=#(A∩f)
   ·have H:=le_of_not_gt λH=>h ⟨p,H⟩
    calc _=T*(n*#(A∩f)):=by ring
     _<=T*(T*#A*#f):=Nm _ H
     _=#A*T^2*#f:=by ring
     _<=_:=by omega
   have C:#(A∩f)<=1:=by omega
   have b:=Nm n (Nm T C)
   rw[mul_one] at b
   omega:n*(T*#(A∩f))<=#A*T^2*#f+n*T+n*Sk T n A f)))
 rw[←fm,←fm,(by
  have e (c):A∩c0 L P c=c0 L A c:=by
   ext a
   simp only[fi,c0,Fm]
   exact⟨λH=>⟨H.1,H.2.2⟩,λH=>⟨H.1,d H.1,H.2⟩⟩
  simp_rw [e]
  exact Yc h A:∑c∈KG L W,#(A∩c0 L P c)=#(A∩W)),Fd,Fd,←fm,Yc h,FN,smul_eq_mul,←fm] at b
 have H:#A*T^2*#(P∩W)<=n*(2*#A):=by
  rw[mul_assoc]
  exact(Nm _ ((Nm _ (Fc fR)).t w)).t (le_of_eq (by ring))
 have S:KG L W⊆L.powerset:=Ff ..
 have a:#(KG L W)*(n*T)<=n*#A:=by
  rw[show #(KG L W)*(n*T)=n*(T*#(KG L W)) by ring]
  exact Nm _ ((Nm T (Fc S)).t ((by rw[card_powerset]:T*L.powerset.card<=T*2^L.card).t K))
 apply No _ e
 refine b.t ((Na (Na H a) (Nm n (sO S))).t ?_)
 unfold cT
 exact le_of_eq (by ring)
def SQ(E:Finset ι)(V:γ->Finset α)(u:ι->γ)(x y:ι->α):=(∀t∈E,x t∈V (u t)∧y t∈V (u t))∧(∀t∈E,∀s∈E,u t=u s->y t=y s->x t=x s->t=s)
def MRK(E:Finset ι)(G:β->Finset α)(u:ι->γ)(x y:ι->α) n T:=∀t∈E,∃b,T^2*#(G b)<=n∧∀s∈E,u s=u t->y s=y t->x s∈G b
def uo T B:=2+T*2^B
lemma bound[DecidableEq γ](a:0<n)(hc:#P=n)
  (hp:OP P (E.image u) V n)(hv:∀f∈E.image u,V f⊆P)
  (K:∀t∈E,uo T B<=#(V (u t)))
  (Q:SQ E V u x y)(m:MRK E G u x y n T)
  (U:Cv n (T^2) B G):T*#E<=24*n^3:=by
 obtain⟨L,h,l⟩:=U
 have S (f)(I:f∈E.image u):2<=#(V f)∧T*2^#L<=#(V f):=by
  obtain⟨t,b,rfl⟩:=Fi.1 I
  have H:=K t b
  have e:=Nm T (NL (by decide:2>0) h)
  unfold uo at H
  omega
 rw[FQ u E,fm]
 exact(Fs (λf I=>(let M:=m;let O:=a;let z:=l;let k:=hv f I;let r:=(S f I).2;show T*#(E.filter λt=>u t=f)<=#(V f)*cT L P T n (V f) by
  let D:=E.filter λt=>u t=f
  have l (t)(c:t∈D):t∈E∧u t=f:=Fm.1 c
  have Y:Set.MapsTo y ↑D ↑(V f):=λt c=>by
   rw[←(l t c).2];exact(Q.1 t (l t c).1).2
  change T*#D<=_
  rw[iA Y,fm,←smul_eq_mul,←FN]
  refine Fs λa _=>?_
  let H:=D.filter λt=>y t=a
  rcases H.eN with h|⟨t,c⟩
  ·rw[show D.filter _=_ from h];simp
  have d (s)(Z:s∈H):s∈E∧u s=f∧y s=a:=let b:=Fm.1 Z
   ⟨(l s b.1).1,(l s b.1).2,b.2⟩
  obtain⟨b,X,S⟩:=M t (d t c).1
  obtain⟨W,p,U,e⟩:=z b
  refine le_trans (Nm T (Fl x ?_ ?_))
   (ym O k p (by omega) r)
  ·intro s h
   obtain⟨m,I,q⟩:=d s h
   apply fi.2
   exact⟨I ▸ (Q.1 s m).1,U (S s m (I.t (d t c).2.1.s)
    (q.t (d t c).2.2.s))⟩
  intro v o w e m
  obtain⟨g,i,j⟩:=d v o
  obtain⟨J,A,C⟩:=d w e
  exact Q.2 v g w J (i.t A.s) (j.t C.s) m))).t ((by
   have e (f):#(V f)*DM.cT L P T n (V f)=3*#(V f)^2+∑c∈L.powerset,#(V f)*Sk T n (V f) (c0 L P c):=by
    rw[DM.cT,mul_add,fm];ring
   simp_rw [e]
   have h (c)(_:c∈L.powerset):∑f∈(image u E),#(V f)*Sk T n (V f) _<=6*n^2*#(c0 L P c):=hp.SPL (Ff ..) T
   have a:=Fs h
   rw[←fm,Cll,hc] at a
   rw[Fd,←fm,fT]
   exact(Na (Nm 3 ((show ∑f∈(image u E),#(V f)^2<=6*n^3 by
    let e (f)(I:f∈(image u E)):#(V f)^2<=2*#(V f∩P).offDiag:=by
     rw[eL.2 (hv f I)]
     exact o7 ((λf I=>(S f I).1) f I)
    refine(Fs e).t ?_
    rw[←fm]
    exact(Nm _ (hp P (Subset.refl _))).t (le_of_eq (by rw[hc];ring))))) a).t (le_of_eq (by ring))))
end NY.DM
end
section
open Finset Filter
open scoped Classical ComplexConjugate
namespace NY.Ba
open NY.Ob NY.Sw NY.Sw.oo NY.Lb NY.DM
variable{P A:Finset Complex}{n C B K T:Nat}{D:Finset Real}{b q:Bool}{f g:M0} {x y z w:Complex}{i j:P1}{s t:Tp}{W E:Finset Tp}
def BA:Bool->Zy
 | false=>Rr _
 |true=>starRingAut
@[simp] lemma brf z:BA false z=z:=rfl
@[simp] lemma brt z:BA true z=conj z:=rfl
@[simp] lemma bJ b z:BA b (BA b z)=z:=by cases b<;>simp
@[simp] lemma brn b z:‖BA b z‖=‖z‖:=by cases b<;>simp
lemma T2 b:SK.Tw (BA b):=by
 cases b
 ·exact SK.Vw
 exact SK.wj
def m3 b f x:=BA b (a0 f x)
def b7(b:Bool)(f:M0):M0:=(BA b (i2 f).1,BA b (i2 f).2)
def src(P:Finset Complex) b f:=P.filter λx=>m3 b f x∈P
lemma Mvn b(h:unit f):fI (m3 b f):=(BA b).j.comp (inj h)
lemma kC b f x:m3 b (b7 b f) x=a0 (i2 f) (BA b x):=by simp[m3,b7,a0]
lemma vd b (h:unit f) x:m3 b (b7 b f) (m3 b f x)=x:=by rw[kC,m3,bJ,u9 h]
lemma UK b(h:unit f) x:m3 b f (m3 b (b7 b f) x)=x:=by rw[kC,m3,rZa h,bJ]
lemma Src b(u:unit f) P:#(src P b (b7 b f))=#(src P b f):=by
 let e:src P b _=(src P b f).image _:=by
  ext x
  simp[src,Fm,Fi]
  constructor
  ·exact λh=>⟨_,⟨h.2,by rw[UK b u];exact h.1⟩,UK b u _⟩
  rintro⟨y,⟨h,H⟩,rfl⟩
  exact⟨H,by rwa[vd b u]⟩
 rw[e,FI _ (Mvn b u)]
lemma SRC b f P:#(SK.hT (BA b) (P×ˢ P) f)=#(src P b f):=by
 let e:SK.hT (BA b) (P×ˢ P) f=(src P b f).image λx=>(x,m3 b f x):=by
  ext i
  simp only[SK.hT,src,Fm,Fi,Fp]
  constructor
  ·intro⟨⟨h,H⟩,a⟩
   exact⟨i.1,⟨h,by rwa[m3,a,bJ]⟩,Pe rfl (by simp[m3,a])⟩
  rintro⟨x,⟨h,H⟩,rfl⟩
  exact⟨⟨h,H⟩,by simp[m3]⟩
 rw[e,FI _ (λ_ _ h=>(Prod.mk.inj h).1)]
section
variable{F:Finset M0}
def Hn P b(i:P1) f:=i.1∈src P b f∧i.2∈src P b f
lemma Kb(p:SP P D n C)(q:∀f∈F,unit f) b(hi:i.1≠i.2):#(F.filter (Hn P b i))<=3*n:=by
 rw[mul_comm,←p.basic.s3]
 refine RD.lK _ (λf h=>(Fm.1 (Fm.1 h).2.1).2) ?_
 intro z _
 refine(Fl (λf=>m3 b f i.2) ?_ ?_).t (p.pA z ‖i.2-i.1‖)
 ·intro f h
  let⟨h,e⟩:=Fm.1 h
  let⟨H,_,h⟩:=Fm.1 h
  exact Fm.2 ⟨(Fm.1 h).2,by rw[←e,(λx y=>(by rw[m3,m3,←map_sub,brn,pv (q f H)]:‖m3 b f x-m3 b f y‖=‖x-y‖))]⟩
 intro f h g a e
 exact EO hi ((BA b).j ((Fm.1 h).2.t (Fm.1 a).2.s)) ((BA b).j e)
end
structure VY(P:Finset Complex)(t:Tp):Prop where
 x:t.1.1∈P
 y:t.2.1∈P
 z:t.1.2∈P
 w:t.2.2∈P
 xy:t.1.1≠t.2.1
 L4:‖t.1.1-t.2.1‖=‖t.1.2-t.2.2‖
lemma vF:VY P t↔a1 P t:=by
 simp[a1,Fp,DG.eu]
 exact⟨λh=>⟨⟨h.x,h.z⟩,⟨h.y,h.w⟩,h.xy,h.L4⟩,λh=>⟨h.1.1,h.2.1.1,h.1.2,h.2.1.2,h.2.2.1,h.2.2.2⟩⟩
lemma VY.zw(h:VY P t):t.1.2≠t.2.2:=by
 intro e
 let H:=h.L4
 rw[e,sub_self,norm_zero] at H
 exact h.xy (sub_eq_zero.1 (norm_eq_zero.1 H))
def f1(t:Tp):Tp:=((t.1.1,t.2.2),(t.2.1,t.1.2))
def zR(t:Tp):Tp:=(t.1.swap,t.2.swap)
def a9(t:Tp):Tp:=zR (f1 t).swap
lemma vV:nv zR:=λ_=>rfl
lemma kQ:nv f1:=λ_=>rfl
lemma aia:fI a9:=vV.injective.comp (PI.comp kQ.injective)
lemma VY.f1(h:VY P t):VY P (Ba.f1 t):=⟨h.x,h.y,h.w,h.z,h.xy,h.L4.t (norm_sub_rev ..)⟩
lemma VY.zR(h:VY P t):VY P (Ba.zR t):=⟨h.z,h.w,h.x,h.y,h.zw,h.L4.s⟩
lemma VY.symm(h:VY P t):VY P t.swap:=⟨h.y,h.x,h.w,h.z,h.xy.s,(norm_sub_rev ..).t (h.L4.t (norm_sub_rev ..))⟩
lemma VY.a9(h:VY P t):VY P (Ba.a9 t):=h.f1.symm.zR
def f7(b:Bool)(t:Tp):M0:=P4 (t.1.1,t.2.1) (BA b t.1.2,BA b t.2.2)
lemma VY.unit(h:VY P t) b:oo.unit (f7 b t):=PY (p:=(t.1.1,t.2.1)) (q:=(BA b t.1.2,BA b t.2.2)) h.xy (h.L4.t ((T2 b).iso ..).s)
lemma VY.wx(h:VY P t) b:a0 (f7 b t) t.1.1=BA b t.1.2:=congrArg Pf (Xl (p:=(t.1.1,t.2.1)) h.xy _)
lemma VY.wY(h:VY P t) b:a0 (f7 b t) t.2.1=BA b t.2.2:=congrArg Ps (Xl (p:=(t.1.1,t.2.1)) h.xy _)
lemma VY.Ox(h:VY P t) b:m3 b (f7 b t) t.1.1=t.1.2:=by rw[m3,h.wx,bJ]
lemma VY.Ey(h:VY P t) b:m3 b (f7 b t) t.2.1=t.2.2:=by rw[m3,h.wY,bJ]
lemma VY.sJ(h:VY P t)(H:VY P s)(e:f7 b t=f7 b s) (Y:t.2.1=s.2.1)(X:t.1.1=s.1.1):t=s:=Pe (Pe X (by rw[←h.Ox b,←H.Ox b,e,X])) (Pe Y (by rw[←h.Ey b,←H.Ey b,e,Y]))
lemma VY.src(h:VY P t) b:t.1.1∈Ba.src P b (f7 b t)∧t.2.1∈Ba.src P b (f7 b t):=⟨Fm.2 ⟨h.x,by rw[h.Ox];exact h.z⟩,Fm.2 ⟨h.y,by rw[h.Ey];exact h.w⟩⟩
abbrev VY.Dk(h:VY P t)(b:Bool):=by
 apply EO h.zw
 ·apply(BA b).j
  change m3 b _ (Ba.zR t).1.1=m3 b _ t.1.2
  rw[h.zR.Ox]
  exact(by rw[show t.1.2=m3 b _ t.1.1 from(h.Ox b).s,vd b (h.unit b)];rfl)
 apply(BA b).j
 change m3 b _ (Ba.zR t).2.1=m3 b _ t.2.2
 rw[h.zR.Ey]
 exact(by rw[show t.2.2=m3 b _ t.2.1 from(h.Ey b).s,vd b (h.unit b)];rfl)
abbrev VY.Jw(h:VY P t)(b:Bool):=by
 apply EO h.xy
 ·exact(h.symm.wY b).t (h.wx b).s
 exact(h.symm.wx b).t (h.wY b).s
lemma VY.VE(h:VY P t)(H:VY P s)(e:f7 b (Ba.zR t)=f7 b (Ba.zR s)):f7 b t=f7 b s:=by rw[←vV t,←vV s,h.zR.Dk,H.zR.Dk,e]
lemma zf t:(f7 false (Ba.f1 t)).1=-(f7 false t).1:=by
 simp[f7,P4,f1]
 rw[←neg_div,neg_sub]
lemma VY.br(h:VY P t):AQ.br t.1.1 t.2.1=((f7 false t).1*(f7 true t).1)⁻¹:=by
 let H:(t.1.1-t.2.1)*conj (t.1.1-t.2.1)=(t.1.2-t.2.2)*conj (t.1.2-t.2.2):=by
  simp only[Cm,Cn,h.L4]
 let X:=sub_ne_zero.2 h.xy
 let Z:=sub_ne_zero.2 h.zw
 simp only[AQ.br,f7,P4,brf,brt,←map_sub]
 rw[div_mul_div_comm,←H,inv_div]
 field_simp
def C4 P b t:=#(src P b (f7 b t))
lemma VY.QQ(h:VY P t) b:C4 P b (Ba.zR t)=C4 P b t:=by rw[C4,h.Dk,Src b (h.unit b)];rfl
structure Hg(P:Finset Complex)(K:Nat)(t:Tp):Prop extends VY P t where
 b5:∀b,K<=C4 P b t
 s4:K<=C4 P false (Ba.f1 t)
lemma Hg.zR(h:Hg P K t):Hg P K (Ba.zR t):=by
 refine⟨h.toVY.zR,λb=>?_,?_⟩
 ·rw[h.toVY.QQ];exact h.b5 _
 change K<=C4 P false (Ba.a9 t)
 rw[(let a:=h.toVY;λb=>(by rw[Ba.a9,a.f1.symm.QQ,C4,a.f1.Jw];rfl:C4 P b _=C4 P b (Ba.f1 t)))];exact h.s4
section
variable{β:Type}{G:β->Finset Complex}{a:Tp->β}
lemma t7(L:SP P D n C)(m:0<n)(M:Vei.Cv n (T^2) B G) {r:Tp->Tp}(o:fI r) (h:∀t∈E,VY P (r t))(l:∀t∈E,uo T B<=C4 P b (r t)) (c:∀t∈E,T^2*#(G (a t))<=n∧(r t).1.1∈G (a t)) (e:∀s∈E,∀t∈E,f7 b (r s)=f7 b (r t)->(r s).2.1=(r t).2.1->a s=a t):T*#E<=24*n^3:=by
 let u:=λt=>f7 b (r t)
 have J (f)(d:f∈E.image u):unit f:=by
  obtain⟨t,H,rfl⟩:=Fi.1 d
  exact(h t H).unit b
 refine DM.bound (u:=u) (V:=src P b) (x:=λt=>(r t).1.1) (y:=λt=>(r t).2.1) m L.basic.s3 (let g:=image u E;by
   intro S _
   have e (f):(src P b f∩S).offDiag=S.offDiag.filter (λi=>Hn P b i f):=by
    ext i
    rw[Fm]
    simp[Fo,Hn]
    tauto
   simp_rw [e,AQ.TJ]
   rw[fT]
   have l (i)(hi:i∈S.offDiag):∑f∈g,(if Hn P b i f then 1 else 0)<=3*n:=by
    rw[←AQ.TJ]
    exact Kb L J b (Fo.1 hi).2.2
   refine(Fs l).t ?_
   rw[FN,smul_eq_mul,mul_comm]
   exact Nm _ (Off _)) (λf _=>Ff ..) l ⟨λt H=>(h t H).src b,?_⟩ ?_ M
 ·intro t H s j k Y X
  exact o ((h t H).sJ (h s j) k Y X)
 intro t H
 grind
end
end NY.Ba
end
end

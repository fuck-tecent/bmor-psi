import Mathlib
import New.Main
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift
import Conjectures.Goldbach.MoebiusGoldbachComplement

/-
Adapted from Conjectures.Goldbach.MoebiusGoldbachComplement (commit 15193f84, author wlwlw,
Apache-2.0): removes the unused Even N hypothesis from GoldbachMod8Comp.mod8_main_theorem_comp
by estimating the prime count on Icc 1 (N - 1) directly.
-/


open AddChar renaming map_add_eq_mul->t3,sum_eq_zero_of_ne_one->o5
open ArithmeticFunction renaming moebius->wq,abs_moebius_le_one->yh,vonMangoldt_nonneg->yj,vonMangoldt_le_log->n4,moebius_eq_zero_of_not_squarefree->xs,vonMangoldt_eq_zero_iff->e6,moebius_mul_coe_zeta->ej,coe_mul_zeta_apply->et,vonMangoldt_sum->i4
open Classical renaming choose_spec->wp,choose->y8
open Complex renaming norm_real->ve,exp->wo,cpow_def_of_ne_zero->zs,norm_natCast_cpow_of_pos->yg,ofReal_natCast->yt,continuous_ofReal->g7,ofReal_one->gl,norm_natCast->bh,continuous_exp->bu,norm_cpow_eq_rpow_re_of_pos->c7,ofReal_ne_zero->cc,ofReal_pow->dr,ofReal_mul->dz,ofReal_zero->fm,ofReal_re->fv,exp_add->kb,norm_conj->kc,ofReal_log->kg,normSq_eq_norm_sq->kt,ofReal_sum->ml,mul_cpow_ofReal_nonneg->n5,cpow_add->nl,abs_re_le_norm->ns,abs_im_le_norm->nu,exp_int_mul_two_pi_mul_I->nv,ofReal_exp->pk,norm_exp_ofReal_mul_I->pt,norm_ofNat->t4,norm_intCast->tn,re_le_norm->uh
open Complex renaming ofReal_im->um,ofReal_div->xz,ofReal_neg->a5,re_sum->a6,norm_le_of_forall_mem_frontier_norm_le->ap,exp_conj->av,ofReal_inv->i5,ofReal_sub->i6,exp_zero->o1,norm_I->ok,ofReal_intCast->j9
open DirichletCharacter renaming changeLevel->qj,changeLevel_eq_cast_of_dvd->ft,card_eq_totient_of_hasEnoughRootsOfUnity->pc,sum_char_inv_mul_char_eq->e5,changeLevel_one->i7
open ENNReal renaming ofReal->y5,ofReal_natCast->r9,ofReal_mul->rh,ofReal_le_ofReal->ub,ofReal_ne_top->x5,ofReal_add->i8,sum_ne_top->i9,ofReal_sum_of_nonneg->o9
open Equiv renaming Perm->ws,swap->lr,swap_apply_of_ne_of_ne->nk,sum_comp->sl,prod_comp->ue
open Equiv.Perm renaming mem_support->lz,support_eq_empty_iff->x3
open Filter renaming atTop->u4,Tendsto->a7
open Filter.Eventually renaming of_forall->qn
open Filter.Tendsto renaming const_mul_atTop->sm
open Fin renaming last->v5,ext->y7,prod_univ_castSucc->kx,succ->mf,prod_univ_succ->ri,castSucc_ne_last->xf,prod_univ_succAbove->aw,cons_zero->ey
open Finset renaming mem_filter->q4,sum_congr->q6,Ioc->q8,Icc->q9,univ->qa,sum_le_sum->qc,mul_sum->qd,mem_univ->qe,mem_powersetCard->qh,range->qi,mem_Icc->qk,sum_comm->qo,mem_Ioc->qr,mem_insert_of_mem->qv,sum_nonneg->qw,sum_eq_zero->qx,sum_const->qz,mem_product->v9,sum_mul->vj,mem_image->vl,mem_insert_self->vo,prod_pos->vp,dvd_prod_of_mem->vr,mem_range->vv,prod_congr->vx,mem_biUnion->w6,sum_filter->wb,card_univ->wj,card_le_card->wk,disjoint_left->wr
open Finset renaming sum_le_sum_of_subset_of_nonneg->wu,mem_insert->wz,induction_on->z5,sum_add_distrib->zc,mem_sdiff->zg,prod_mul_distrib->zi,mem_singleton->zl,prod_insert->zm,filter_subset->zp,prod_const->zr,prod_nonneg->zt,abs_sum_le_sum_abs->zv,mem_coe->zx,card_le_card_of_injOn->zy,sum_product->y4,sum_sub_distrib->ym,sum_eq_single->yo,not_nonempty_iff_eq_empty->yu,sum_insert->yv,mem_of_mem_erase->yy,mem_union_right->g3,mem_singleton_self->g9,single_le_sum->gn,mem_erase->gq,mem_union_left->b7,sum_image->ba,sum_subset->bj,prod_inv_distrib->bk,mem_union->bp,card_union_le->br
open Finset renaming eq_empty_iff_forall_notMem->bs,sum_coe_sort->bv,sum_filter_add_sum_filter_not->bw,Ico->bz,prod_eq_zero->ca,card_filter->cd,mem_image_of_mem->ch,prod_le_prod'->co,sum_const_zero->cp,card_empty->cr,sum_bij->cu,card_bij->cz,mem_sigma->d8,sum_mul_sq_le_sq_mul_sq->d9,card_image_le->dh,mul_prod_erase->dw,prod_le_prod₀->f0,sum_empty->fc,card_product->fo,prod_filter_mul_prod_filter_not->fs,card_insert_of_notMem->fy,card_pos->fz,sum_biUnion->k3,card_biUnion_le->k6,card_range->ky,mem_Ico->kz,mem_sort->lm,sum_div->ls,nonempty_iff_ne_empty->m5,mem_inter->m8
open Finset renaming prod_const_one->mb,prod_singleton->mc,sum_card_fiberwise_eq_card_filter->md,prod_dvd_prod_of_dvd->mg,sum_fiberwise_of_maps_to->mj,add_sum_erase->mm,filter_eq_empty_iff->mo,prod_eq_one->mq,prod_empty->na,measurable_sum->ng,sum_range_succ->nh,card_powersetCard->ni,insert_subset->nm,sum_le_univ_sum_of_nonneg->nw,card_le_univ->p4,prod_bij->p7,prod_pow->p8,card_insert_le->pd,card_union_of_disjoint->pu,prod_div_distrib->py,card_eq_zero->r6,card_sdiff_of_subset->ra,sum_neg_distrib->rb,card_image_of_injOn->rj,sum_ite_eq'->rk,prod_coe_sort->rv,sum_sigma'->rx,card_biUnion->sh,mem_powerset->sj,card_image_of_injective->sn
open Finset renaming eq_of_subset_of_card_le->so,prod_ne_zero_iff->sp,card_eq_one->t5,card_erase_of_mem->uc,card_le_one->ui,ne_of_mem_erase->un,prod_union->uo,card_singleton->x6,sum_union->x7,product_subset_product->xg,erase_subset->xq,filter_subset_filter->xu,sum_range_eq_add_Ico->xv,prod_image->aj,sum_ite_eq->ak,sum_boole->ax,card_filter_le->ef,prod_eq_single->eg,card_filter_add_card_filter_not->el,prod_biUnion->ew,prod_filter->ia,sum_Ico_sub->ib,sum_mul_sum->ic,card_eq_sum_card_fiberwise->ik,card_sdiff_add_card_inter->il,range_mono->io,sum_eq_single_of_mem->oe,sum_le_sum_of_subset->og,filter_mem_eq_inter->ol,card_erase_add_one->ot
open Finset renaming inter_subset_left->ow,univ_eq_empty_iff->ox,sum_filter_of_ne->j7,sum_sdiff_eq_sub->j8,disjoint_filter->jc,sum_range_succ'->jd,image_eq_empty->jo,sum_range_sub'->jp
open Fintype renaming card_fin->wn,sum_prod_type->yq,mem_piFinset->bc,prod_sum->dl,card_prod->l3,card_coe->lu,card_piFinset->pe,sum_equiv->ry,card_finset->u9,card_perm->uq,sum_prod_type'->ur,card_fun->x8,prod_prod_type->e7,card_pi->eb,sum_prod_type_right->oh
open Function renaming mem_support->xh
open Int renaming cast_natCast->zd,ofNat_dvd->yz,natAbs_of_nonneg->g8,mul_ediv_cancel_left->d7,dvd_natAbs->f7,isCoprime_iff_nat_coprime->km,toNat_of_nonneg->kr,natCast_natAbs->lb,mul_ediv_cancel'->lw,lt_floor_add_one->mr,cast_abs->n6,cast_neg->po,cast_mul->rc,floor_le->t6,fract_nonneg->x9,card_Icc->xw,cast_sub->xx,natAbs_mul->a8,natAbs_pos->a9,gcd_dvd_right->al,cast_ne_zero->ay,gcd_dvd_left->az,emod_nonneg->ec,ofNat_dvd_left->ie,ediv_one->iq,isCoprime_iff_gcd_eq_one->oa,one_le_abs->om,cast_zero->oy,cast_add->je,cast_sum->jf
open Int renaming fract_add_intCast->jq
open List renaming pairwise_iff_getElem->ku,mem_cons_self->ld,mem_cons_of_mem->mu,mem_ofFn->nt,mem_toFinset->tj,getD_eq_getElem->tp,map_cons->xc,prod_cons->aa,mem_map->e8,mem_filter->ed,mem_range->en,mem_iff_get->o2,ofFn_eq_map->o3,toFinset_card_of_nodup->oi,mem_cons->oz
open MeasureTheory renaming integral_const_mul->wf,Integrable->wl,volume->z0,integral_congr_ae->zq,IntegrableOn->ga,setIntegral_congr_fun->gp,norm_integral_le_integral_norm->gx,setIntegral_mono_on->bm,integral_mul_const->ck,integral_add->f8,measure_mono->kh,integral_add_right_eq_self->me,integral_nonneg->p9,integral_mono_of_nonneg->rt,integral_Iic_eq_integral_Iio->t7,integral_add_compl->us,integral_Icc_eq_integral_Ioc->e9,integral_add_left_eq_self->ek,setIntegral_le_integral->eu,setIntegral_congr_set->ez,integrable_zero->o6,integral_sub->on,ae_eq_univ->j3
open Metric renaming ball_mem_nhds->nn,mem_closedBall->eh
open MulChar renaming map_nonunit->r7
open Nat renaming cast_nonneg->qf,Coprime->qy,mul_div_cancel'->vd,Prime->vm,prime_of_mem_primeFactors->w5,factorial->wa,cast_pos->wc,mem_divisors->ww,pos_of_ne_zero->z6,cast_mul->zj,floor_le->zu,prime_dvd_prime_iff_eq->zz,eq_of_mul_eq_mul_left->yc,mul_le_mul_left->ye,mul_pos->yf,succ_pos->yn,gcd_dvd_right->yp,mul_le_mul_right->yw,gcd_dvd_left->g5,le_of_dvd->g6,lt_floor_add_one->gb,pow_le_pow_right->gc,mem_primeFactors->gu,cast_one->b8,gcd->bl,dvd_gcd->bo,dvd_of_mem_primeFactors->bq,sub_add_cancel->c5,add_le_add_right->c8,ceil_lt_add_one->cb
open Nat renaming coprime_of_dvd->ce,one_le_iff_ne_zero->cf,coprime_iff_gcd_eq_one->ci,mod_eq_of_lt->cn,div_lt_iff_lt_mul->cq,cast_prod->d4,choose->da,coprime_mul_iff_right->db,gcd_pos_of_pos_left->df,cast_sub->di,factorial_pos->dj,div_add_mod->dp,cast_ne_zero->ds,div_le_div_right->du,div_pos->dy,cast_sum->f9,lt_of_lt_of_eq->fa,mul_div_cancel_left->fd,log->fg,succ_le_of_lt->fh,div_le_self->fp,div_mul_le_self->fq,add_sub_cancel_left->fw,div_dvd_of_dvd->k4,cast_zero->k7,cast_pow->kj,cast_le->kn,cast_ofNat->l4,cast_add->li,mul_add_mod->ln
open Nat renaming card_Icc->m3,le_mul_of_pos_left->m4,totient_pos->m6,coprime_primes->mv,mul_le_mul->mw,pow_pos->mx,div_eq_of_lt->no,dvd_mul_left->np,pow_le_pow_left->p5,mul_add_div->pa,factorial_ne_zero->pj,coprime_mul_iff_left->pp,lt_pow_succ_log_self->ps,pow_log_le_self->r8,add_mul_mod_self_right->rl,add_sub_cancel->rm,mul_div_le->rn,one_le_two_pow->ro,le_div_iff_mul_le->rq,pos_of_dvd_of_pos->rr,two_pow_pos->ru,gcd_pos_of_pos_right->sf,add_le_add->ss,strong_induction_on->su,dvd_one->sy,card_Ioc->t8,ne_of_gt->t9,squarefree_mul->tc,coprime_prod_right_iff->tq,mul_dvd_mul_left->tr
open Nat renaming primeFactors_mul->ts,coprime_prod_left_iff->u8,add_le_add_left->ua,prod_primeFactors_of_squarefree->ud,ceil_le->uk,div_div_eq_div_mul->ut,dvd_of_mod_eq_zero->uu,gcd_comm->uw,totient_eq_mul_prod_factors->x4,le_of_not_lt->xa,succ_ne_zero->xb,lt_succ_iff->xp,prod_primeFactors_dvd->ag,dvd_add_right->am,card_eq_fintype_card->aq,floor_pos->ar,ceil_eq_zero->e0,dvd_add_left->e3,le_mul_of_pos_right->e4,coprime_one_right->ei,coprime_one_left->eo,floor_mono->ep,one_mem_divisors->er,lt_mul_div_succ->ex,div_mul_cancel->ig,mul_div_cancel->ii,zero_lt_succ->o4,exists_eq_succ_of_ne_zero->o7,mul_sub->o8,gcd_le_left->ob
open Nat renaming le_self_pow->oc,coprime_div_gcd_div_gcd->oj,eq_of_mul_eq_mul_right->oo,le_of_mul_le_mul_left->ou,sub_lt_left_of_lt_add->ov,choose_eq_zero_of_lt->j4,mul_dvd_mul_iff_left->j5,add_sub_add_right->jr
open Nat.Coprime renaming prod_right->n7,prod_left->pg
open Prod renaming ext->yk,swap_prod_mk->tk,fst_mul->ir,snd_mul->it
open Rat renaming cast_prod->j6,cast_inv->jg
open Real renaming log->q3,exp->qb,rpow_le_rpow_of_exponent_le->qg,rpow_natCast->qq,pi->v4,norm_eq_abs->vb,rpow_nonneg->vg,rpow_add->vh,sqrt->vq,log_nonneg->w7,exp_le_exp->w9,log_le_log->we,rpow_pos_of_pos->wx,exp_pos->z1,rpow_le_rpow->z2,rpow_mul->z3,rpow_neg->z8,rpow_one->za,one_le_rpow->y9,exp_nat_mul->gd,rpow_le_one_of_one_le_of_nonpos->gf,rpow_def_of_pos->gv,log_pow->bf,exp_one_lt_d9->bn,rpow_lt_one_of_one_lt_of_neg->bt,exp_add->bx,sqrt_nonneg->c6,rpow_zero->cj,exp_log->cl,log_exp->cm
open Real renaming rpow_le_rpow_of_nonpos->cw,tendsto_log_atTop->cx,add_one_le_exp->dg,log_le_sub_one_of_pos->dm,log_mul->dv,log_pos->fb,continuous_fourierChar->fi,rpow_two->k8,one_sub_inv_le_log_of_pos->ka,rpow_neg_one->ke,sqrt_le_sqrt->kf,sum_le_exp_of_nonneg->kv,log_div->l5,sq_sqrt->l6,norm_of_nonneg->lj,log_lt_log->lq,log_le_rpow_div->lx,rpow_sub->m9,sin->nx,exp_nonneg->pb,exp_mul->rz,exp_neg->s7,sqrt_mul->sg,one_le_exp->tf,pi_ne_zero->tg,sqrt_sq->u5,norm_fourier_le_integral_norm->uj,sqrt_eq_rpow->ux,log_rpow->xd,pi_pos->xj
open Real renaming continuous_sin->xr,cos->ac,sqrt_mul_self->ad,summable_nat_pow_inv->ah,sqrt_pos->au,log_le_iff_le_exp->ea,log_two_lt_d9->ij,log_inv->iu,rpow_intCast->iv,exp_lt_exp->od,summable_nat_rpow_inv->oq,exp_sum->jh,le_log_iff_exp_le->jj
open Set renaming Icc->wg,Ico->go,Ioi->be,mem_Ioi->k5,InjOn->ko,mem_Icc->l7,mem_Iio->lh,disjoint_left->mh,mem_setOf_eq->nq,PairwiseDisjoint->pv,mem_inter_iff->pz,mem_iUnion₂->s8,mem_union->th,MapsTo->tt,sdiff_subset->u6,mem_iUnion->uy,mem_Ico->xk,uIcc->xl,mem_compl_iff->an,mem_univ->jk,union_sdiff_cancel->jl
open Subtype renaming ext->y3,ext_iff->ee
open ZMod renaming intCast_zmod_eq_zero_iff_dvd->ze,stdAddChar->zw,isUnit_iff_coprime->ya,natCast_zmod_val->yl,castHom->yr,val_natCast_of_lt->g4,natCast_self->gy,natCast_eq_zero_iff->nj,intCast_surjective->nr,natCast_eq_natCast_iff'->r5,inv_mul_of_unit->s9,card_units_eq_totient->tu,cast_natCast->iw
open intervalIntegral renaming integral_congr->bd,integral_eq_sub_of_hasDerivAt->dn,integral_add_adjacent_intervals->kw,norm_integral_le_of_norm_le_const->my,integral_const_mul->rf,norm_integral_le_integral_norm_uIoc->xy,integral_mul_deriv_eq_deriv_mul->ai


namespace KcMoebiusAllN
open scoped ComplexOrder Classical Topology
open Complex Filter Metric Set MeasureTheory ArithmeticFunction
open GoldbachQuasiRh GoldbachTypeI GoldbachVaughan GoldbachMod8a
open GoldbachTypeIComp GoldbachVaughanComp GoldbachQuasiRhComp GoldbachMod8aComp GoldbachMod8bComp
noncomputable section
private lemma qck:(1/2:ℝ)<=q3 2:=by{
have i:qb (1/2:ℝ)<=2:=by
 have l:qb (1/2:ℝ)*qb (1/2:ℝ)=qb 1:=by rw[<-bx];norm_num
 nlinarith [bn,z1 (1/2:ℝ)]
calc (1/2:ℝ)=q3 (qb (1/2:ℝ)):=(cm _).symm
 _ <=q3 2:=we (z1 _) i}
private lemma qhp:q3 2<=1:=by
 calc q3 2<=q3 (qb 1):=
       we (by norm_num) (by linarith [dg (1:ℝ)])
  _ = 1:=cm 1
private lemma qgi {x ε:ℝ} (hx:0< x) (i:0< ε) :q3 x<=x^ε/ε:=by
 have l:q3 (x^ε)<=x^ε - 1:=dm (wx hx ε);rw[xd hx] at l;rw[wd i];linarith
private lemma qex (n:ℕ):(Nat.sqrt n:ℝ)<=(n:ℝ)^(1/2:ℝ):=by{
have i:(Nat.sqrt n:ℝ)^2<=(n:ℝ):=by
 exact_mod_cast (show Nat.sqrt n^2<=n by rw[sq];exact Nat.sqrt_le n)
calc (Nat.sqrt n:ℝ)=((Nat.sqrt n:ℝ)^2)^(1/2:ℝ):=by{
rw[<-qq,<-z3 (qf _)];norm_num}
 _ <=(n:ℝ)^(1/2:ℝ):=z2 (z4 _) i (by norm_num)}
private lemma qjx {n:ℕ} (v:4<=n) :((fg 2 n+1:ℕ):ℝ)<=3*q3 (n:ℝ):=by{
have i:(2:ℝ)^(fg 2 n)<=(n:ℝ):=by
 exact_mod_cast r8 2 (by omega:n≠0)
have l:=we (by positivity) i
rw[bf] at l
have o:1<=q3 (n:ℝ):=by
 calc (1:ℝ)=q3 (qb 1):=(cm 1).symm
  _ <=q3 (n:ℝ):=we (z1 1)
       (by linarith [bn,show (4:ℝ)<=(n:ℝ) by exact_mod_cast v])
push_cast;nlinarith [qck]}
private lemma qnt {t:ℝ} (v:0<=t) (m:ℕ) :t^m<=(wa m:ℝ)*qb t:=by{
have l:t^m/(wa m:ℝ)<=qb t:=(gn (f:=fun i=>t^i/(wa i:ℝ))
 (fun _ _=>by positivity) (vv.mpr (Nat.lt_succ_self m))).trans
 (kv v (m+1))
have o:(0:ℝ)<(wa m:ℝ):=by exact_mod_cast dj m
simpa[wy] using (vy o).mp l}
private lemma q54 (C A δ:ℝ) (hC:0<=C) (h7:0< δ) :∃ x0:ℕ,16<=x0/\∀ x:ℕ,x0<=x->C*(q3 (x:ℝ))^A<=(x:ℝ)^δ:=by{
let m:ℕ:=⌈max A 0⌉₊+1;have l:(0:ℝ)<(m:ℝ):=by positivity
let ε:ℝ:=δ/(2*(m:ℝ));have h8:0< ε:=by positivity
let K:ℝ:=C*(1/ε)^m;let x0:ℕ:=max 16 (⌈(K+1)^(2/δ)⌉₊+1);refine ⟨x0,vk _ _,fun x hx=>?_⟩;have h4:16<=x:=(vk _ _).trans hx;have i:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
have h5:1<=q3 (x:ℝ):=by
 calc (1:ℝ)=q3 (qb 1):=(cm 1).symm
  _ <=q3 (x:ℝ):=we (z1 1)
       (by linarith [bn,show (16:ℝ)<=(x:ℝ) by exact_mod_cast h4])
have h6:(q3 (x:ℝ))^A<=(q3 (x:ℝ))^m:=by
 rw[<-qq];refine qg h5 ?_;have : max A 0<=(⌈max A 0⌉₊:ℝ):=Nat.le_ceil _;have : (⌈max A 0⌉₊:ℝ)<=(m:ℝ):=by dsimp[m];push_cast;linarith
 linarith [vk A 0]
have z:q3 (x:ℝ)<=(1/ε)*(x:ℝ)^ε:=by simpa[z7,wy] using qgi i h8
have h3:(q3 (x:ℝ))^m<=(1/ε)^m*(x:ℝ)^(δ/2):=by
 have h1:=qp (by linarith) z m
 rw[b6,<-qq ((x:ℝ)^ε) m,<-z3 i.le] at h1;have h0:ε*(m:ℝ)=δ/2:=by dsimp[ε];field_simp [l.ne']
 rwa[h0] at h1
have o:K<=(x:ℝ)^(δ/2):=by{
have v:(K+1)^(2/δ)<=(x:ℝ):=
 (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(K+1)^(2/δ)⌉₊<=x by
  have:=(vf 16 (⌈(K+1)^(2/δ)⌉₊+1)).trans hx;omega))
have h2:K+1<=(x:ℝ)^(δ/2):=by
 calc K+1=((K+1)^(2/δ))^(δ/2):=by{
rw[<-z3 (by dsimp[K];positivity)]
have : (2/δ)*(δ/2)=1:=(by field_simp [h7.ne']);rw[this,za]}
  _ <=(x:ℝ)^(δ/2):=z2 (by dsimp[K];positivity) v (by positivity)
linarith}
calc C*(q3 (x:ℝ))^A
  <= C*(q3 (x:ℝ))^m:=q5 h6 hC
 _ <=C*((1/ε)^m*(x:ℝ)^(δ/2)):=q5 h3 hC
 _ = K*(x:ℝ)^(δ/2):=by dsimp[K];ring
 _ <=(x:ℝ)^(δ/2)*(x:ℝ)^(δ/2):=q7 o (vg i.le _)
 _ = (x:ℝ)^δ:=by rw[<-vh i];congr 1;ring}
private lemma qd6 (C A α:ℝ) (hC:0<=C) (h3:0< α) :∃ x0:ℕ,16<=x0/\∀ x:ℕ,x0<=x->C*(q3 (x:ℝ))^A<=qb ((q3 (x:ℝ))^α):=by{
let m:ℕ:=⌈(max A 0+1)/α⌉₊+1;let B:ℝ:=(C+1)*(wa m:ℝ);let x0:ℕ:=max 16 (⌈qb (B+2)⌉₊+1);refine ⟨x0,vk _ _,fun x hx=>?_⟩
have o:qb (B+2)<=(x:ℝ):=
 (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈qb (B+2)⌉₊<=x by
  have:=(vf 16 (⌈qb (B+2)⌉₊+1)).trans hx;omega))
have hL_ge:B+2<=q3 (x:ℝ):=by
 calc B+2=q3 (qb (B+2)):=(cm _).symm
  _ <=q3 (x:ℝ):=we (z1 _) o
have z:0< B:=by positivity
have h0:1<=q3 (x:ℝ):=by linarith
have i:0< q3 (x:ℝ):=by linarith
have hf:(0:ℝ)<(wa m:ℝ):=by exact_mod_cast dj m
have l:(q3 (x:ℝ))^(α*(m:ℝ))/(wa m:ℝ)<=qb ((q3 (x:ℝ))^α):=by
 rw[vy hf,z3 i.le,qq];simpa[wy] using qnt (vg i.le α) m
have h4:max A 0+1<=α*(m:ℝ):=by
 have h1:(max A 0+1)/α<=(m:ℝ):=by
  have:=Nat.le_ceil ((max A 0+1)/α);have : (⌈(max A 0+1)/α⌉₊:ℝ)<=(m:ℝ):=(by dsimp[m];push_cast;linarith);linarith
 simpa[wy] using (vy h3).mp h1
have v:(q3 (x:ℝ))^(A+1)<=(q3 (x:ℝ))^(α*(m:ℝ)):=
 qg h0 (by linarith [vk A 0])
calc C*(q3 (x:ℝ))^A
  <= (q3 (x:ℝ)/(wa m:ℝ))*(q3 (x:ℝ))^A:=by{
refine q7 ?_ (vg i.le _);rw[wd hf];dsimp[B] at hL_ge;nlinarith}
 _ = (q3 (x:ℝ))^(A+1)/(wa m:ℝ):=by rw[vh i,za];ring
 _ <=(q3 (x:ℝ))^(α*(m:ℝ))/(wa m:ℝ):=qm v hf.le
 _ <=qb ((q3 (x:ℝ))^α):=l}
private lemma q9x (C α δ:ℝ)
  (hC:0<=C) (hg:0< α) (hi:α<1) (ha:0< δ) :
  ∃ x0:ℕ,16<=x0/\∀ x:ℕ,x0<=x->C*qb ((q3 (x:ℝ))^α)<=(x:ℝ)^δ:=by
 let i:ℝ:=1 - α;have h8:0< i:=by dsimp[i];linarith
 let B:ℝ:=max (2/δ) (q3 (C+1)*(2/δ));let L0:ℝ:=max 2 ((max B 1)^(1/i)+2/δ+2);let x0:ℕ:=max 16 (⌈qb L0⌉₊+1);refine ⟨x0,vk _ _,fun x hx=>?_⟩;have hf:16<=x:=(vk _ _).trans hx;have h0:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have h5:qb L0<=(x:ℝ):=
  (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈qb L0⌉₊<=x by
   have:=(vf 16 (⌈qb L0⌉₊+1)).trans hx;omega))
 have hL_ge:L0<=q3 (x:ℝ):=by
  calc L0=q3 (qb L0):=(cm _).symm
   _ <=q3 (x:ℝ):=we (z1 _) h5
 have hl:2<=q3 (x:ℝ):=(vk 2 _).trans hL_ge;have v:0< q3 (x:ℝ):=by linarith
 have o:max B 1<=(q3 (x:ℝ))^i:=by{
have h1:(max B 1)^(1/i)<=q3 (x:ℝ):=by
 have : (max B 1)^(1/i)+2/δ+2<=L0:=vf _ _;have : 0<2/δ:=(by positivity);linarith
calc max B 1=((max B 1)^(1/i))^i:=by{
rw[<-z3 (by positivity)]
have : (1/i)*i=1:=(by field_simp [h8.ne']);rw[this,za]}
 _ <=(q3 (x:ℝ))^i:=z2 (by positivity) h1 h8.le}
 have hb:(q3 (x:ℝ))^α<=(δ/2)*q3 (x:ℝ):=by{
have h2:2/δ<=(q3 (x:ℝ))^i:=(vk _ _).trans ((vk _ _).trans o);have z:=q5 h2 (vg v.le α);rw[<-vh v,show α+i=1 by dsimp[i];ring,za] at z
have h4:(2/δ)*(δ/2)=1:=by field_simp [ha.ne']
have h3:=q7 z (by positivity:0<=δ/2)
rw[w8,h4,wh] at h3;linarith}
 have h6:q3 (C+1)<=(δ/2)*q3 (x:ℝ):=by{
have h1:q3 (C+1)*(2/δ)<=(q3 (x:ℝ))^i:=(vf _ _).trans ((vk _ _).trans o)
have l:(q3 (x:ℝ))^i<=q3 (x:ℝ):=by
 have h9:i<=1:=by dsimp[i];linarith
 have h1:(q3 (x:ℝ))^i<=(q3 (x:ℝ))^(1:ℝ):=
     qg (by linarith) h9
 rwa[za] at h1
have h3:=q7 (h1.trans l) (by positivity:0<=δ/2)
have h4:(2/δ)*(δ/2)=1:=by field_simp [ha.ne']
rw[w8,h4,wh] at h3;linarith}
 calc C*qb ((q3 (x:ℝ))^α)
   <= (C+1)*qb ((q3 (x:ℝ))^α):=
       q7 (by linarith) (z1 _).le
  _ = qb (q3 (C+1)+(q3 (x:ℝ))^α):=by{
rw[bx,cl (by linarith)]}
  _ <=qb (δ*q3 (x:ℝ)):=w9.mpr (by linarith)
  _ = (x:ℝ)^δ:=by rw[gv h0,wy]
private lemma qdk (m:ℕ) (hm:1<=m) :∃ x0:ℕ,16<=x0/\∀ x:ℕ,x0<=x->(q3 (q3 (x:ℝ)))^m<=q3 (x:ℝ):=by{
let ε:ℝ:=1/(2*(m:ℝ));have h5:0< ε:=by positivity
let K:ℝ:=(1/ε)^m;let L0:ℝ:=max 4 (K^2+1);let x0:ℕ:=max 16 (⌈qb L0⌉₊+1);refine ⟨x0,vk _ _,fun x hx=>?_⟩
have v:qb L0<=(x:ℝ):=
 (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈qb L0⌉₊<=x by
  have:=(vf 16 (⌈qb L0⌉₊+1)).trans hx;omega))
have hL_ge:L0<=q3 (x:ℝ):=by
 calc L0=q3 (qb L0):=(cm _).symm
  _ <=q3 (x:ℝ):=we (z1 _) v
have h7:4<=q3 (x:ℝ):=(vk 4 _).trans hL_ge;have i:0< q3 (x:ℝ):=by linarith
have l:0<=q3 (q3 (x:ℝ)):=w7 (by linarith)
have h0:q3 (q3 (x:ℝ))<=(1/ε)*(q3 (x:ℝ))^ε:=by simpa[z7,wy] using qgi i h5
have h3:(q3 (q3 (x:ℝ)))^m<=K*(q3 (x:ℝ))^(1/2:ℝ):=by
 have h1:=qp l h0 m;rw[b6,<-qq ((q3 (x:ℝ))^ε) m,<-z3 i.le] at h1
 have h2:ε*(m:ℝ)=1/2:=by
  dsimp[ε];have h4:(m:ℝ)≠0:=(by positivity);field_simp [h4]
 rwa[h2] at h1
have o:K<=(q3 (x:ℝ))^(1/2:ℝ):=by
 have z:K^2<=q3 (x:ℝ):=by linarith [vf 4 (K^2+1)]
 calc K=(K^2)^(1/2:ℝ):=by{
rw[<-qq,<-z3 (by dsimp[K];positivity)];norm_num}
  _ <=(q3 (x:ℝ))^(1/2:ℝ):=z2 (z4 _) z (by norm_num)
calc (q3 (q3 (x:ℝ)))^m
  <= K*(q3 (x:ℝ))^(1/2:ℝ):=h3
 _ <=(q3 (x:ℝ))^(1/2:ℝ)*(q3 (x:ℝ))^(1/2:ℝ):=q7 o (vg i.le _)
 _ = q3 (x:ℝ):=by rw[<-vh i];norm_num}
private lemma qbd (x:ℕ) (hx:2<=x) :(∑ n∈(q9 1 x).filter (fun n=>¬ vm n),vonMangoldt n)<=((Nat.sqrt x*(fg 2 x+1):ℕ):ℝ)*q3 (x:ℝ):=by{
let S:=(q9 1 x).filter (fun n=>¬ vm n/\IsPrimePow n);let B:=((q9 1 (Nat.sqrt x)) ×ˢ (q9 2 (fg 2 x))).image (fun pm=>pm.1^pm.2)
have h4:S⊆B:=by{
intro n v
rcases q4.mp v with ⟨hnIcc,hnNP,hnPP⟩
have h3:n<=x:=(qk.mp hnIcc).2;obtain ⟨p,k,i,h7,rfl⟩:=(isPrimePow_nat_iff n).mp hnPP
have h0:2<=k:=by
 by_contra hlt;have h6:k=1:=by omega
 subst h6;rw[pow_one] at hnNP;exact hnNP i
have z:p<=Nat.sqrt x:=Nat.le_sqrt.mpr <|
 (show p*p=p^2 by rw[sq]).trans_le ((gc i.pos h0).trans h3)
have o:k<=fg 2 x:=Nat.le_log_of_pow_le (by norm_num) <|
 (p5 i.two_le k).trans h3
exact vl.mpr ⟨(p,k),v9.mpr ⟨qk.mpr ⟨i.pos,z⟩,qk.mpr ⟨h0,o⟩⟩,rfl⟩}
have l:S.card<=Nat.sqrt x*(fg 2 x+1):=by
 calc S.card<=B.card:=wk h4
  _ <=((q9 1 (Nat.sqrt x)) ×ˢ (q9 2 (fg 2 x))).card:=dh
  _ = (q9 1 (Nat.sqrt x)).card*(q9 2 (fg 2 x)).card:=fo _ _
  _ <=Nat.sqrt x*(fg 2 x+1):=mw (by simp) (by simp;omega)
have h5:(∑ n∈(q9 1 x).filter (fun n=>¬ vm n),vonMangoldt n)=∑ n∈S,vonMangoldt n:=by{
symm
refine bj (fun n v=>by
 rcases q4.mp v with ⟨h1,h2,_⟩;exact q4.mpr ⟨h1,h2⟩)
 (fun n v hnS=>by
 rcases q4.mp v with ⟨h1,h2⟩
 exact e6.mpr fun hpp=>hnS (q4.mpr ⟨h1,h2,hpp⟩))}
rw[h5]
calc ∑ n∈S,vonMangoldt n
  <= ∑ _n∈S,q3 (x:ℝ):=qc fun n v=>by{
have h1:=qk.mp (q4.mp v).1
exact n4.trans
 (we (by exact_mod_cast h1.1) (by exact_mod_cast h1.2))}
 _ = (S.card:ℝ)*q3 (x:ℝ):=by rw[qz,w4]
 _ <=((Nat.sqrt x*(fg 2 x+1):ℕ):ℝ)*q3 (x:ℝ):=
      q7 (by exact_mod_cast l)
       (w7 (by exact_mod_cast (by omega:1<=x)))}
private lemma qpb {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1) (z:q7f Θ) :∃ x0:ℕ,16<=x0/\∀ x:ℕ,x0<=x->(3/4:ℝ)*(x:ℝ)<=(∑ n∈q9 1 x,vonMangoldt n)/\(∑ n∈q9 1 x,vonMangoldt n)<=(5/4:ℝ)*(x:ℝ):=by{
obtain ⟨C,h6,h5⟩:=qbb hΘlo hΘhi z;let δ:ℝ:=9*(1 - Θ)/20;have h8:0< δ:=by dsimp[δ];linarith
obtain ⟨x1,hd,h2⟩:=q54 (16*C) 2 δ (by positivity) h8
refine ⟨max 16 x1,vk _ _,fun x hx=>?_⟩;have ha:16<=x:=(vk _ _).trans hx;have l:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
have h1:=h5 1 1 x (by norm_num) (eo 1) (by omega)
have o:(qi (x+1)).filter (fun k=>k % 1=1 % 1)=qi (x+1):=by ext k;simp[Nat.mod_one]
have i:(∑ k∈qi (x+1),vonMangoldt k)=∑ k∈q9 1 x,vonMangoldt k:=by
 have h1:qi (x+1)=insert 0 (q9 1 x):=by ext k;simp only[vv,wz,qk];omega
 rw[h1,yv (by simp),ArithmeticFunction.map_zero,m7]
rw[o,i,Nat.totient_one,b8,div_one,wh] at h1
have v:q3 (2*(x:ℝ))<=2*q3 (x:ℝ):=by
 rw[dv (by norm_num) l.ne']
 linarith [we (by norm_num) (by exact_mod_cast (by omega:2<=x):(2:ℝ)<=(x:ℝ))]
have h0:C*(x:ℝ)^(q11 Θ)*(q3 (2*(x:ℝ)))^2<=(1/4:ℝ)*(x:ℝ):=by{
have h7:(q3 (2*(x:ℝ)))^2<=4*(q3 (x:ℝ))^2:=by
 have : 0<=q3 (2*(x:ℝ)):=w7 (by exact_mod_cast (by omega:1<=2*x))
 nlinarith
have hL:=h2 x ((vf 16 x1).trans hx);have h3:q11 Θ+δ=1:=by dsimp[q11,δ];ring
calc C*(x:ℝ)^(q11 Θ)*(q3 (2*(x:ℝ)))^2
  <= C*(x:ℝ)^(q11 Θ)*(4*(q3 (x:ℝ))^2):=
      q5 h7 (by positivity)
 _ = (1/4:ℝ)*(x:ℝ)^(q11 Θ)*(16*C*(q3 (x:ℝ))^(2:ℝ)):=by rw[k8];ring
 _ <=(1/4:ℝ)*(x:ℝ)^(q11 Θ)*(x:ℝ)^δ:=
      q5 hL (by positivity)
 _ = (1/4:ℝ)*(x:ℝ)^(q11 Θ+δ):=by rw[w8,<-vh l]
 _ = (1/4:ℝ)*(x:ℝ):=by rw[h3,za]}
have h9:=d5.mp (h1.trans h0);exact ⟨by linarith,by linarith⟩}
private lemma qko {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1) (h7:q7f Θ) :∃ x0:ℕ,16<=x0/\∀ x:ℕ,x0<=x->(x:ℝ)/(2*q3 (x:ℝ))<=(((q9 1 x).filter vm).card:ℝ)/\(((q9 1 x).filter vm).card:ℝ)<=4*(x:ℝ)/q3 (x:ℝ):=by{
obtain ⟨x1,hz,hd⟩:=qpb hΘlo hΘhi h7;obtain ⟨x2,j0,z⟩:=q54 16 2 (1/2:ℝ) (by norm_num) (by norm_num)
refine ⟨max (max 16 x1) x2,(vk 16 x1).trans (vk _ _),fun x hx=>?_⟩;have hg:16<=x:=((vk 16 x1).trans (vk _ _)).trans hx;have i:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
have v:0< q3 (x:ℝ):=fb (by exact_mod_cast (by omega:1< x))
have hw:1<=q3 (x:ℝ):=by{
calc (1:ℝ)=q3 (qb 1):=(cm 1).symm
 _ <=q3 (x:ℝ):=we (z1 1)
      (by linarith [bn,show (16:ℝ)<=(x:ℝ) by exact_mod_cast hg])}
obtain ⟨hl,hj⟩:=hd x (((vf 16 x1).trans (vk _ _)).trans hx)
have hi:(∑ n∈(q9 1 x).filter (fun n=>¬ vm n),vonMangoldt n)<=(1/4:ℝ)*(x:ℝ):=by{
have hq:=qbd x (by omega)
have h3:=z x ((vf _ _).trans hx)
calc ∑ n∈(q9 1 x).filter (fun n=>¬ vm n),vonMangoldt n
  <= (Nat.sqrt x:ℝ)*((fg 2 x+1:ℕ):ℝ)*q3 (x:ℝ):=by simpa[zj,w8] using hq
 _ <=(x:ℝ)^(1/2:ℝ)*(3*q3 (x:ℝ))*q3 (x:ℝ):=by{
have h1:=qex x;have h2:=qjx (by omega:4<=x)
gcongr}
 _ = (3/16:ℝ)*(x:ℝ)^(1/2:ℝ)*(16*(q3 (x:ℝ))^(2:ℝ)):=by rw[k8];ring
 _ <=(3/16:ℝ)*(x:ℝ)^(1/2:ℝ)*(x:ℝ)^(1/2:ℝ):=
      q5 h3 (by positivity)
 _ = (3/16:ℝ)*(x:ℝ):=by rw[w8,<-vh i];norm_num
 _ <=(1/4:ℝ)*(x:ℝ):=by linarith}
have hm:(∑ n∈q9 1 x,vonMangoldt n)=(∑ p∈(q9 1 x).filter vm,vonMangoldt p)+(∑ n∈(q9 1 x).filter (fun n=>¬ vm n),vonMangoldt n):=(bw _ _ _).symm;constructor
. have h5:(∑ p∈(q9 1 x).filter vm,vonMangoldt p)<=(((q9 1 x).filter vm).card:ℝ)*q3 (x:ℝ):=by
   calc ∑ p∈(q9 1 x).filter vm,vonMangoldt p
        <= ∑ _p∈(q9 1 x).filter vm,q3 (x:ℝ):=qc fun p hp=>by{
have h1:=qk.mp (q4.mp hp).1
exact n4.trans
 (we (by exact_mod_cast h1.1) (by exact_mod_cast h1.2))}
    _ = (((q9 1 x).filter vm).card:ℝ)*q3 (x:ℝ):=by rw[qz,w4]
  rw[vy (by positivity:0<2*q3 (x:ℝ))]
  nlinarith
. let S_lo:=((q9 1 x).filter vm).filter (fun p=>p<=Nat.sqrt x);let S_hi:=((q9 1 x).filter vm).filter (fun p=>¬ (p<=Nat.sqrt x));have l:((q9 1 x).filter vm).card=S_lo.card+S_hi.card:=(el _).symm
  have h9:(S_lo.card:ℝ)<=(x:ℝ)^(1/2:ℝ):=by{
have he:S_lo⊆q9 1 (Nat.sqrt x):=fun p hp=>by
 have h1:=q4.mp hp;exact qk.mpr ⟨(qk.mp (q4.mp h1.1).1).1,h1.2⟩
exact (show (S_lo.card:ℝ)<=(Nat.sqrt x:ℝ) by
 exact_mod_cast (wk he).trans (by simp)).trans (qex x)}
  have h6:(S_hi.card:ℝ)*((1/2:ℝ)*q3 (x:ℝ))<=∑ n∈q9 1 x,vonMangoldt n:=by{
calc (S_hi.card:ℝ)*((1/2:ℝ)*q3 (x:ℝ))
     = ∑ _p∈S_hi,((1/2:ℝ)*q3 (x:ℝ)):=by rw[qz,w4]
 _ <=∑ p∈S_hi,vonMangoldt p:=qc fun p hp=>by{
have h1:=q4.mp hp;have hr:vm p:=(q4.mp h1.1).2;rw[ArithmeticFunction.vonMangoldt_apply_prime hr]
have hb:(x:ℝ)^(1/2:ℝ)<=(p:ℝ):=by
 have hy:Nat.sqrt x< p:=Nat.lt_of_not_ge h1.2;have hv:x<=p^2:=(by rw[sq];have:=Nat.lt_succ_sqrt x;nlinarith)
 calc (x:ℝ)^(1/2:ℝ)<=((p:ℝ)^2)^(1/2:ℝ):=
       z2 i.le (by exact_mod_cast hv) (by norm_num)
  _ = (p:ℝ):=by rw[<-qq,<-z3 (qf _)];norm_num
have ho:=we (wx i _) hb;rw[xd i] at ho;linarith}
 _ <=∑ n∈q9 1 x,vonMangoldt n:=wu
       ((zp _ _).trans (zp _ _))
       (fun _ _ _=>yj)}
  have o:(x:ℝ)^(1/2:ℝ)<=(x:ℝ)/q3 (x:ℝ):=by{
rw[wd v];have h3:=z x ((vf _ _).trans hx);have h4:q3 (x:ℝ)<=16*(q3 (x:ℝ))^(2:ℝ):=(by rw[k8];nlinarith)
calc (x:ℝ)^(1/2:ℝ)*q3 (x:ℝ)
     <= (x:ℝ)^(1/2:ℝ)*(16*(q3 (x:ℝ))^(2:ℝ)):=
      q5 h4 (by positivity)
 _ <=(x:ℝ)^(1/2:ℝ)*(x:ℝ)^(1/2:ℝ):=
      q5 h3 (by positivity)
 _ = (x:ℝ):=by rw[<-vh i];norm_num}
  rw[l,li];have h8:(S_hi.card:ℝ)<=(5/2:ℝ)*(x:ℝ)/q3 (x:ℝ):=(by rw[wd v];linarith);have hf:=zb (h9.trans o) h8;have ha:0<=(x:ℝ)/q3 (x:ℝ):=yx i.le v.le
  have ht:(x:ℝ)/q3 (x:ℝ)+5/2*(x:ℝ)/q3 (x:ℝ)=
    (7/2:ℝ)*((x:ℝ)/q3 (x:ℝ)):=by ring
  have hu:4*(x:ℝ)/q3 (x:ℝ)=4*((x:ℝ)/q3 (x:ℝ)):=(by ring);linarith}
private lemma qcp {u h:ℕ} (hu:16<=u)
  (v:(((q9 1 (2*u)).filter vm).card:ℝ)<=4*((2*u:ℕ):ℝ)/q3 ((2*u:ℕ):ℝ)) :
  |∑ p∈(q8 u (2*u)).filter vm,(moebius (h-p):ℝ)|<=
   |∑ n∈q8 u (2*u),vonMangoldt n*(moebius (h-n):ℝ)| / q3 (u:ℝ)+
   ((Nat.sqrt (2*u)*(fg 2 (2*u)+1):ℕ):ℝ)*q3 ((2*u:ℕ):ℝ)/q3 (u:ℝ)+
   8*(u:ℝ)/(q3 (u:ℝ))^2:=by
 have o:(0:ℝ)<(u:ℝ):=by exact_mod_cast (by omega:0< u)
 have i:0< q3 (u:ℝ):=fb (by exact_mod_cast (by omega:1< u))
 have ha:(∑ n∈q8 u (2*u),vonMangoldt n*(moebius (h-n):ℝ))=(∑ p∈(q8 u (2*u)).filter vm,vonMangoldt p*(moebius (h-p):ℝ))+(∑ n∈(q8 u (2*u)).filter (fun n=>¬ vm n),vonMangoldt n*(moebius (h-n):ℝ)):=(bw _ _ _).symm
 have z:(∑ p∈(q8 u (2*u)).filter vm,(moebius (h-p):ℝ))=(∑ p∈(q8 u (2*u)).filter vm,vonMangoldt p*(moebius (h-p):ℝ))/q3 (u:ℝ)+(∑ p∈(q8 u (2*u)).filter vm,(1-vonMangoldt p/q3 (u:ℝ))*(moebius (h-p):ℝ)):=by
  rw[ls,<-zc];exact q6 rfl fun _ _=>by ring
 have hd:|∑ p∈(q8 u (2*u)).filter vm,(moebius (h-p):ℝ)|<=
   |∑ p∈(q8 u (2*u)).filter vm,vonMangoldt p*(moebius (h-p):ℝ)| / q3 (u:ℝ)+
   |∑ p∈(q8 u (2*u)).filter vm,(1-vonMangoldt p/q3 (u:ℝ))*(moebius (h-p):ℝ)|:=by
  rw[z]
  calc _ <=|((∑ p∈(q8 u (2*u)).filter vm,vonMangoldt p*(moebius (h-p):ℝ))/q3 (u:ℝ))|+
        |∑ p∈(q8 u (2*u)).filter vm,(1-vonMangoldt p/q3 (u:ℝ))*(moebius (h-p):ℝ)|:=
        lf _ _
   _ = _:=by rw[fu,wi i]
 have h3:|∑ p∈(q8 u (2*u)).filter vm,vonMangoldt p*(moebius (h-p):ℝ)|<=
   |∑ n∈q8 u (2*u),vonMangoldt n*(moebius (h-n):ℝ)|+
   |∑ n∈(q8 u (2*u)).filter (fun n=>¬ vm n),vonMangoldt n*(moebius (h-n):ℝ)|:=by
  have : (∑ p∈(q8 u (2*u)).filter vm,vonMangoldt p*(moebius (h-p):ℝ))=(∑ n∈q8 u (2*u),vonMangoldt n*(moebius (h-n):ℝ)) -
    (∑ n∈(q8 u (2*u)).filter (fun n=>¬ vm n),vonMangoldt n*(moebius (h-n):ℝ)):=by linarith
  rw[this];exact abs_sub _ _
 have hb:|∑ n∈(q8 u (2*u)).filter (fun n=>¬ vm n),vonMangoldt n*(moebius (h-n):ℝ)|<=((Nat.sqrt (2*u)*(fg 2 (2*u)+1):ℕ):ℝ)*q3 ((2*u:ℕ):ℝ):=by{
calc _ <=∑ n∈(q8 u (2*u)).filter (fun n=>¬ vm n),|vonMangoldt n*(moebius (h-n):ℝ)|:=zv _ _
 _ <=∑ n∈(q8 u (2*u)).filter (fun n=>¬ vm n),vonMangoldt n:=qc fun n _=>by{
rw[gk,vz yj];have h6:|(moebius (h-n):ℝ)|<=1:=(by exact_mod_cast yh (n:=h-n));nlinarith [yj (n:=n)]}
 _ <=∑ n∈(q9 1 (2*u)).filter (fun n=>¬ vm n),vonMangoldt n:=wu
        (xu _ (fun n hn=>qk.mpr ⟨by have:=(qr.mp hn).1;omega,(qr.mp hn).2⟩))
        (fun _ _ _=>yj)
 _ <=((Nat.sqrt (2*u)*(fg 2 (2*u)+1):ℕ):ℝ)*q3 ((2*u:ℕ):ℝ):=
       qbd (2*u) (by omega)}
 have h4:|∑ p∈(q8 u (2*u)).filter vm,(1-vonMangoldt p/q3 (u:ℝ))*(moebius (h-p):ℝ)|<=8*(u:ℝ)/(q3 (u:ℝ))^2:=by{
have h9:(q8 u (2*u)).filter vm⊆(q9 1 (2*u)).filter vm:=
 xu _ (fun p hp=>qk.mpr ⟨by have:=(qr.mp hp).1;omega,(qr.mp hp).2⟩)
calc _ <=∑ p∈(q8 u (2*u)).filter vm,|(1-vonMangoldt p/q3 (u:ℝ))*(moebius (h-p):ℝ)|:=zv _ _
 _ <=∑ _p∈(q8 u (2*u)).filter vm,(1/q3 (u:ℝ)):=qc fun p hp=>by{
have h0:=(q4.mp hp).1;have h7:vm p:=(q4.mp hp).2;rw[ArithmeticFunction.vonMangoldt_apply_prime h7,gk];have h6:|(moebius (h-p):ℝ)|<=1:=(by exact_mod_cast yh (n:=h-p))
have h8:q3 (u:ℝ)<=q3 (p:ℝ):=
 we o (by exact_mod_cast (qr.mp h0).1.le)
have he:q3 (p:ℝ)<=q3 (u:ℝ)+q3 2:=by
 calc q3 (p:ℝ)<=q3 ((2*u:ℕ):ℝ):=
       we (by exact_mod_cast h7.pos) (by exact_mod_cast (qr.mp h0).2)
   _ = q3 (u:ℝ)+q3 2:=by{
rw[zj,l4,dv (by norm_num) o.ne'];ring}
have h2:|1-q3 (p:ℝ)/q3 (u:ℝ)|<=1/q3 (u:ℝ):=by{
rw[d5];constructor
. have : q3 (p:ℝ)/q3 (u:ℝ)<=1+1/q3 (u:ℝ):=by
   rw[show 1+1/q3 (u:ℝ)=(q3 (u:ℝ)+1)/q3 (u:ℝ) by field_simp [i.ne']]
   exact qm (by linarith [qhp]) i.le
  linarith
. have : 1<=q3 (p:ℝ)/q3 (u:ℝ):=(lg i).mpr h8;linarith [show (0:ℝ)<=1/q3 (u:ℝ) by positivity]}
exact (q5 h6 (z9 _)).trans (by simpa using h2)}
 _ = (((q8 u (2*u)).filter vm).card:ℝ)*(1/q3 (u:ℝ)):=by rw[qz,w4]
 _ <=(((q9 1 (2*u)).filter vm).card:ℝ)*(1/q3 (u:ℝ)):=
       q7 (by exact_mod_cast wk h9) (by positivity)
 _ <=(4*((2*u:ℕ):ℝ)/q3 ((2*u:ℕ):ℝ))*(1/q3 (u:ℝ)):=
       q7 v (by positivity)
 _ <=(4*(2*(u:ℝ))/q3 (u:ℝ))*(1/q3 (u:ℝ)):=by{
have l:=we o (by exact_mod_cast (by omega:u<=2*u):(u:ℝ)<=((2*u:ℕ):ℝ))
have h1:4*((2*u:ℕ):ℝ)/q3 ((2*u:ℕ):ℝ)<=4*(2*(u:ℝ))/q3 (u:ℝ):=by
 rw[show ((2*u:ℕ):ℝ)=2*(u:ℝ) by push_cast;ring] at l ⊢
 exact yd (by positivity) i l
exact q7 h1 (by positivity)}
 _ = 8*(u:ℝ)/(q3 (u:ℝ))^2:=by ring}
 have h5:=qm (h3.trans (zb zo hb)) i.le;rw[add_div] at h5;linarith
private lemma qew {x h:ℕ} (hx:16<=x) {L:List ℕ}
  (hL:∀ j∈L,j< q6j x) :
  ∀ a∈q15 x h L,a<=(q1n x)^L.length:=by
 induction L with
 | nil=>intro a i;rw[q15,zl] at i;subst i;simp
 | cons j rest ih=>
  intro a i;rw[q15,vl] at i;obtain ⟨⟨p,b⟩,hmem,rfl⟩:=i;rw[v9] at hmem;rw[List.length_cons,pow_succ']
  exact mw (q9q hx (hL j ld) hmem.1)
   (ih (fun j' hj'=>hL j' (mu _ hj')) b hmem.2)
private lemma qgv {x h k:ℕ} (hx:16<=x) {J:Finset ℕ}
  (v:J∈(qi (q6j x)).powersetCard (3*k)) :
  ∀ a∈jx x h k J,a<=(q1n x)^k:=by
 have l:=(qh.mp v).1;have i:=(qh.mp v).2;have o:((q0i J k).sort (·<=·)).length=k:=by rw[Finset.length_sort,qb3 i]
 intro a ha;have z:=qew hx (L:=(q0i J k).sort (·<=·)) (fun j hj=>vv.mp (l (q5m i ((lm (·<=·)).mp hj)))) a ha;rwa[o] at z
private lemma qnr {x h k:ℕ} {J:Finset ℕ}
  (v:J∈(qi (q6j x)).powersetCard (3*k))
  (l:∀ j <  q6j x,(1/8:ℝ)<=(∑ p∈q02 x h j,(1/(p:ℝ)))/\(∑ p∈q02 x h j,(1/(p:ℝ)))<=3) :
  0< q27 x h k J/\q27 x h k J<=(3:ℝ)^k:=by
 have o:=(qh.mp v).1;have i:=(qh.mp v).2;unfold q27;refine ⟨vp fun j hj=>by linarith [(l j (vv.mp (o (q5m i hj)))).1],?_⟩
 calc (∏ j∈q0i J k,∑ p∈q02 x h j,(1/(p:ℝ)))
   <= ∏ _j∈q0i J k,(3:ℝ):=by{
refine f0 (fun j hj=>?_) (fun j hj=>?_)
. have z:=(l j (vv.mp (o (q5m i hj)))).1;linarith
. exact (l j (vv.mp (o (q5m i hj)))).2}
  _ = (3:ℝ)^k:=by rw[zr,qb3 i]
private lemma qem {U N:ℕ} (hU:1<=U) (f:ℕ->ℝ)
  (z:∀ n,N< n->f n=0) :
  (∑ n∈q8 U N,f n)=∑ i∈qi (fg 2 (N/U+1)+1),∑ n∈q8 (2^i*U) (2*(2^i*U)),f n:=by
 let I:ℕ:=fg 2 (N/U+1)+1
 have v:N<=2^I*U:=by{
have h0:N/U+1<2^I:=ps (by norm_num) _
have o:N<(N/U+1)*U:=by have:=dp N U;have:=Nat.mod_lt N hU;nlinarith
exact (o.le.trans (yw U h0.le))}
 have l:∀ m:ℕ,(∑ i∈qi m,∑ n∈q8 (2^i*U) (2*(2^i*U)),f n)=∑ n∈q8 U (2^m*U),f n:=fun m=>by{
induction m with
| zero=>rw[pow_zero,one_mul,Finset.Ioc_eq_empty_of_le le_rfl];simp
| succ m ih=>
 rw[nh,ih];have h1:U<=2^m*U:=m4 U (mx (by norm_num))
 have h2:2^m*U<=2^(m+1)*U:=
  yw U (gc (by norm_num) (Nat.le_succ m))
 rw[show 2*(2^m*U)=2^(m+1)*U by rw[pow_succ'];ring,<-x7]
 . congr 1;ext n;simp only[bp,qr];omega
 . rw[wr];intro n h3 h4;have:=(qr.mp h3).2;have:=(qr.mp h4).1;omega}
 rw[l I];refine bj (Finset.Ioc_subset_Ioc_right v) fun n hn hnNot=>?_;have h1:=qr.mp hn;exact z n (by by_contra hle;exact hnNot (qr.mpr ⟨h1.1,by omega⟩))
private lemma qj4 (Z h m:ℕ) (v0:ℝ) :((((moebius m:ℝ)*q07 Z h m:ℝ):ℂ)*(m:ℂ)^((v0:ℂ)*I))=(if m.Coprime h then (1:ℂ) else 0)*((moebius m:ℤ):ℂ)*q25 Z m*(m:ℂ)^((v0:ℂ)*I):=by
 unfold q07 q2z q25
 split_ifs <;> push_cast <;> ring
private lemma qmb
  {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1)
  {k x h M N:ℕ} {J:Finset ℕ} {C_pre A_box:ℝ}
  (k2:256<=x) (hk:1<=k) (hN:1<=N)
  (h6:x<=4*(M*N)) (h0:M*N<=2*x)
  (hb:((M*N:ℕ):ℝ)^(q0z Θ/2)<=(N:ℝ))
  (hJ:J∈(qi (q6j x)).powersetCard (3*k))
  (ho:16<=C_pre) (jt:1<=A_box)
  (ht:4<=q3 (x:ℝ))
  (hq:q3 ((M*N:ℕ):ℝ)<=2*q3 (x:ℝ))
  (hl:0< q3 ((M*N:ℕ):ℝ))
  (h7:∀ j <  q6j x,(∑ p∈q02 x h j,(1/(p:ℝ)))<=3)
  (hL_exp10:(12*(k:ℝ)*(C_pre+1)+1)*(q3 (x:ℝ))^(A_box+8)<=qb ((q3 (x:ℝ))^(1/10:ℝ)))
  (jb:4*(C_pre+1)*qb ((q3 (x:ℝ))^(3/10:ℝ))<=(x:ℝ)^(q0z Θ/4))
  (v:16*(C_pre+1)*(q3 (x:ℝ))^(A_box+8)<=(x:ℝ)^(q0z Θ/4)) :
  2*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*((M:ℝ)*(N:ℝ)*(∑ j∈q0i J k,∑ p∈q02 x h j,(1/((p:ℝ)^2)))+(M:ℝ)*(((q0i J k).biUnion (fun j=>q02 x h j)).card:ℝ))<=(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by
 have l:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have i:0< q3 (x:ℝ):=by linarith
 have h4:=(qh.mp hJ).1;have o:=(qh.mp hJ).2;have hr:(q3 ((M*N:ℕ):ℝ))^(2:ℝ)<=4*(q3 (x:ℝ))^(2:ℝ):=by rw[k8,k8];nlinarith
 have j1:(∑ j∈q0i J k,∑ p∈q02 x h j,(1/((p:ℝ)^2)))<=3*(k:ℝ)/qb ((q3 (x:ℝ))^(1/10:ℝ)):=by{
have z:∀ j∈q0i J k,(∑ p∈q02 x h j,(1/((p:ℝ)^2)))<=3/qb ((q3 (x:ℝ))^(1/10:ℝ)):=fun j hj=>by{
have k1:=vv.mp (h4 (q5m o hj))
calc ∑ p∈q02 x h j,(1/((p:ℝ)^2))
     <= ∑ p∈q02 x h j,(1/qb ((q3 (x:ℝ))^(1/10:ℝ)))*(1/(p:ℝ)):=qc fun p hp=>by{
have hf:=(qr.mp (q4.mp hp).1).1
have he:qb ((q3 (x:ℝ))^(1/10:ℝ))<=(p:ℝ):=by
 have h1:(q3 (x:ℝ))^(1/10:ℝ)<=q12 x j:=by
  dsimp[q12];have : (1:ℝ)<=(2:ℝ)^j:=gi (by norm_num)
  nlinarith [vg i.le (1/10:ℝ)]
 exact (w9.mpr h1).trans ((gb _).trans_le (by exact_mod_cast hf)).le
rw[show 1/(p:ℝ)^2=(1/(p:ℝ))*(1/(p:ℝ)) by ring]
exact q7 (gh (z1 _) he) (by positivity)}
 _ = (1/qb ((q3 (x:ℝ))^(1/10:ℝ)))*∑ p∈q02 x h j,(1/(p:ℝ)):=(qd _ _ _).symm
 _ <=(1/qb ((q3 (x:ℝ))^(1/10:ℝ)))*3:=
      q5 (h7 j k1) (by positivity)
 _ = 3/qb ((q3 (x:ℝ))^(1/10:ℝ)):=by ring}
calc ∑ j∈q0i J k,∑ p∈q02 x h j,(1/((p:ℝ)^2))
  <= ∑ _j∈q0i J k,(3/qb ((q3 (x:ℝ))^(1/10:ℝ))):=qc z
 _ = 3*(k:ℝ)/qb ((q3 (x:ℝ))^(1/10:ℝ)):=by rw[qz,qb3 o,w4];ring}
 have hn:(((q0i J k).biUnion (fun j=>q02 x h j)).card:ℝ)<=qb ((q3 (x:ℝ))^(3/10:ℝ)):=by{
have j2:(q0i J k).biUnion (fun j=>q02 x h j)⊆q9 1 (q1n x):=fun p hp=>by
 obtain ⟨j,k0,hy⟩:=w6.mp hp
 exact qk.mpr ⟨(q1z hy).pos,
  q9q (by omega) (vv.mp (h4 (q5m o k0))) hy⟩
exact (show (((q0i J k).biUnion (fun j=>q02 x h j)).card:ℝ)<=(q1n x:ℝ) by
 exact_mod_cast (wk j2).trans (by simp)).trans (zu (z1 _).le)}
 have hm:(M:ℝ)*(N:ℝ)<=2*(x:ℝ):=by exact_mod_cast h0
 have u2:2*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*((M:ℝ)*(N:ℝ)*(∑ j∈q0i J k,∑ p∈q02 x h j,(1/((p:ℝ)^2))))<=(1/2:ℝ)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by{
have hv:1/qb ((q3 (x:ℝ))^(1/10:ℝ))<=(1/(12*(k:ℝ)*(C_pre+1)+1))*(q3 (x:ℝ))^(-(A_box+8)):=by{
rw[z8 i.le,vy (z1 _)]
have h1:=q5 hL_exp10
 (by positivity:0<=((12*(k:ℝ)*(C_pre+1)+1)*(q3 (x:ℝ))^(A_box+8))⁻¹)
rw[fj (by positivity)] at h1
simpa[z7,mul_inv,w8,n3,wy] using h1}
have h8:2*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*((M:ℝ)*(N:ℝ)*(∑ j∈q0i J k,∑ p∈q02 x h j,(1/((p:ℝ)^2))))<=(48*(k:ℝ)*(x:ℝ)*(q3 (x:ℝ))^(2:ℝ))*(1/qb ((q3 (x:ℝ))^(1/10:ℝ))):=by
 calc _ <=2*(4*(q3 (x:ℝ))^(2:ℝ))*
       (2*(x:ℝ)*(3*(k:ℝ)/qb ((q3 (x:ℝ))^(1/10:ℝ)))):=by gcongr
  _ = _:=by ring
have ji:48*(k:ℝ)/(12*(k:ℝ)*(C_pre+1)+1)<=1/2:=by
 rw[vy (by positivity)];nlinarith [show (1:ℝ)<=(k:ℝ) by exact_mod_cast hk]
have hg:(q3 (x:ℝ))^(2:ℝ)*(q3 (x:ℝ))^(-(A_box+8))<=(q3 (x:ℝ))^(-(A_box+5)):=by
 rw[<-vh i];exact qg (by linarith) (by linarith)
calc _ <=(48*(k:ℝ)*(x:ℝ)*(q3 (x:ℝ))^(2:ℝ))*((1/(12*(k:ℝ)*(C_pre+1)+1))*(q3 (x:ℝ))^(-(A_box+8))):=
      h8.trans (q5 hv (by positivity))
 _ = (48*(k:ℝ)/(12*(k:ℝ)*(C_pre+1)+1))*(x:ℝ)*
       ((q3 (x:ℝ))^(2:ℝ)*(q3 (x:ℝ))^(-(A_box+8))):=by ring
 _ <=(1/2:ℝ)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by gcongr}
 have u3:2*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*((M:ℝ)*(((q0i J k).biUnion (fun j=>q02 x h j)).card:ℝ))<=(1/2:ℝ)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by{
have hN_pos:(0:ℝ)<(N:ℝ):=by exact_mod_cast hN
have h5:(x:ℝ)^(q0z Θ/2)/4<=(N:ℝ):=by{
have kd:(x:ℝ)/4<=((M*N:ℕ):ℝ):=by
 rw[vy (by norm_num)]
 linarith [show (x:ℝ)<=4*((M*N:ℕ):ℝ) by exact_mod_cast h6]
have h1:((x:ℝ)/4)^(q0z Θ/2)<=(N:ℝ):=
 (z2 (by positivity) kd (by have:=qb4 hΘhi;linarith)).trans hb
have h2:(4:ℝ)^(q0z Θ/2)<=4:=by
 have hd:q0z Θ/2<=1:=by have:=qm3 hΘlo;linarith
 have hz:(4:ℝ)^(q0z Θ/2)<=(4:ℝ)^(1:ℝ):=
     qg (by norm_num) hd
 rwa[za] at hz
rw[Real.div_rpow l.le (by norm_num)] at h1
exact (yd (by positivity) (by positivity) h2).trans h1}
have ha:(M:ℝ)=((M*N:ℕ):ℝ)/(N:ℝ):=by rw[zj];field_simp [hN_pos.ne']
have h1:2*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*((M:ℝ)*(((q0i J k).biUnion (fun j=>q02 x h j)).card:ℝ))<=16*(x:ℝ)*(q3 (x:ℝ))^(2:ℝ)*(qb ((q3 (x:ℝ))^(3/10:ℝ))/(N:ℝ)):=by{
rw[ha]
calc _ <=2*(4*(q3 (x:ℝ))^(2:ℝ))*((2*(x:ℝ)/(N:ℝ))*qb ((q3 (x:ℝ))^(3/10:ℝ))):=by{
have ug:((M*N:ℕ):ℝ)/(N:ℝ)<=2*(x:ℝ)/(N:ℝ):=
 qm (by exact_mod_cast h0) hN_pos.le
gcongr}
 _ = _:=by ring}
have j0:qb ((q3 (x:ℝ))^(3/10:ℝ))/(N:ℝ)<=(1/(C_pre+1))*(x:ℝ)^(-(q0z Θ/4)):=by{
have hw:4*qb ((q3 (x:ℝ))^(3/10:ℝ))<=(1/(C_pre+1))*(x:ℝ)^(q0z Θ/4):=by
 rw[show (1/(C_pre+1))*(x:ℝ)^(q0z Θ/4)=(x:ℝ)^(q0z Θ/4)/(C_pre+1) by ring,
     wd (by positivity)]
 linarith
calc qb ((q3 (x:ℝ))^(3/10:ℝ))/(N:ℝ)
     <= qb ((q3 (x:ℝ))^(3/10:ℝ))/((x:ℝ)^(q0z Θ/2)/4):=
      yd (z1 _).le (by positivity) h5
 _ = (4*qb ((q3 (x:ℝ))^(3/10:ℝ)))/(x:ℝ)^(q0z Θ/2):=by ring
 _ <=((1/(C_pre+1))*(x:ℝ)^(q0z Θ/4))/(x:ℝ)^(q0z Θ/2):=
      qm hw (by positivity)
 _ = (1/(C_pre+1))*(x:ℝ)^(-(q0z Θ/4)):=by rw[fe,<-m9 l];congr 2;ring}
have ja:16*(q3 (x:ℝ))^(2:ℝ)*((1/(C_pre+1))*(x:ℝ)^(-(q0z Θ/4)))<=(1/2:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by{
have h9:=qg (by linarith:1<=q3 (x:ℝ)) (by linarith:A_box+7<=A_box+8)
have hi:32*(q3 (x:ℝ))^(A_box+7)<=(C_pre+1)*(x:ℝ)^(q0z Θ/4):=by{
have z:16*(C_pre+1)*(q3 (x:ℝ))^(A_box+7)<=(x:ℝ)^(q0z Θ/4):=
    (q5 h9 (by positivity)).trans v
have h1:32*(q3 (x:ℝ))^(A_box+7)<=16*(C_pre+1)*(q3 (x:ℝ))^(A_box+7):=
    q7 (by linarith) (vg i.le _)
have h2:(x:ℝ)^(q0z Θ/4)<=(C_pre+1)*(x:ℝ)^(q0z Θ/4):=
    kk (vg l.le _) (by linarith)
exact h1.trans (z.trans h2)}
rw[z8 l.le,z8 i.le]
have hu:(q3 (x:ℝ))^(2:ℝ)*(q3 (x:ℝ))^(A_box+5)=
     (q3 (x:ℝ))^(A_box+7):=by rw[<-vh i];congr 1;ring
rw[show 16*(q3 (x:ℝ))^(2:ℝ)*((1/(C_pre+1))*((x:ℝ)^(q0z Θ/4))⁻¹)=16*(q3 (x:ℝ))^(2:ℝ)/((C_pre+1)*(x:ℝ)^(q0z Θ/4)) by
     simp only[z7,mul_inv];ring,
 show (1/2:ℝ)*((q3 (x:ℝ))^(A_box+5))⁻¹=1/(2*(q3 (x:ℝ))^(A_box+5)) by
     simp only[z7,mul_inv];ring,
 gs (by positivity) (by positivity)]
calc 16*(q3 (x:ℝ))^(2:ℝ)*(2*(q3 (x:ℝ))^(A_box+5))
     = 32*((q3 (x:ℝ))^(2:ℝ)*(q3 (x:ℝ))^(A_box+5)):=by ring
 _ = 32*(q3 (x:ℝ))^(A_box+7):=by rw[hu]
 _ <=(C_pre+1)*(x:ℝ)^(q0z Θ/4):=hi
 _ = 1*((C_pre+1)*(x:ℝ)^(q0z Θ/4)):=(zf _).symm}
calc _ <=(x:ℝ)*(16*(q3 (x:ℝ))^(2:ℝ)*((1/(C_pre+1))*(x:ℝ)^(-(q0z Θ/4)))):=by{
have:=h1.trans (q5 j0 (by positivity));linarith}
 _ <=(x:ℝ)*((1/2:ℝ)*(q3 (x:ℝ))^(-(A_box+5))):=q5 ja l.le
 _ = (1/2:ℝ)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by ring}
 linarith
private lemma qll
  {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1)
  {Ch k x h M N K:ℕ} {J:Finset ℕ} {i β:ℕ->ℂ} {C_pre A_box:ℝ}
  (j2:256<=x) (uv:1<=Ch) (hk:1<=k) (hM:1<=M) (hN:1<=N)
  (h5:x<=4*(M*N)) (h4:M*N<=2*x) (hq:h<=Ch*x)
  (ht:((M*N:ℕ):ℝ)^(q0z Θ/2)<=(N:ℝ))
  (hJ:J∈(qi (q6j x)).powersetCard (3*k))
  (ha:16<=C_pre) (hp:1<=A_box)
  (z:4<=q3 (x:ℝ))
  (hd:(1/2:ℝ)*q3 (x:ℝ)<=q3 ((M*N:ℕ):ℝ))
  (hb:q3 ((M*N:ℕ):ℝ)<=2*q3 (x:ℝ))
  (hV_pos:0< q27 x h k J) (hv:q27 x h k J<=(3:ℝ)^k)
  (hn:∀ j <  q6j x,(∑ p∈q02 x h j,(1/(p:ℝ)))<=3)
  (ja:∀ a∈jx x h k J,a<2^K)
  (jt:((K+2:ℕ):ℝ)<=4*(k:ℝ)*q3 (x:ℝ)+4)
  (h0:(2:ℝ)^K<=((M*N:ℕ):ℝ))
  (hL_exp10:(12*(k:ℝ)*(C_pre+1)+1)*(q3 (x:ℝ))^(A_box+8)<=qb ((q3 (x:ℝ))^(1/10:ℝ)))
  (ho:4*(C_pre+1)*qb ((q3 (x:ℝ))^(3/10:ℝ))<=(x:ℝ)^(q0z Θ/4))
  (v:16*(C_pre+1)*(q3 (x:ℝ))^(A_box+8)<=(x:ℝ)^(q0z Θ/4))
  (hf:∀ m∈q8 M (2*M),‖i m‖<=1)
  (hg:∀ n∈q8 N (2*N),‖β n‖<=(q3 ((M*N:ℕ):ℝ))^(2:ℝ))
  (h9:∀ m∈q8 M (2*M),i m≠0->∀ p∈m.primeFactors,q1n x< p)
  (h7:∀ j∈q9 (-1:ℤ) (K:ℤ),q68_comp x h k J M N i β j<=2*((M*N:ℕ):ℝ)*(2:ℝ)^j*(q3 ((M*N:ℕ):ℝ))^(-(2*A_box+20))) :
  ‖q5t_comp x h k J M N i β‖<=(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^(2*A_box+20)))*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by
 let A_q:ℝ:=2*A_box+20;have uf:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have l:0< q3 (x:ℝ):=by linarith
 have h6:0< q3 ((M*N:ℕ):ℝ):=by linarith
 have hr:=(qh.mp hJ).1;have hi:=(qh.mp hJ).2
 have ji:=qmo_comp (hx:=by omega) hM hN hr hi wm
  (by positivity:0<=(q3 ((M*N:ℕ):ℝ))^(2:ℝ))
  hf hg h9 hV_pos ja
 have he:=qmb hΘlo hΘhi j2 hk hN h5 h4 ht hJ
  ha hp z hb h6 hn hL_exp10 ho v
 have hz:q27 x h k J*∑ j∈q9 (-1:ℤ) (K:ℤ),vq ((((⌊((4*M*N+h:ℕ):ℝ)/(2:ℝ)^j⌋₊+1:ℕ):ℝ))*q68_comp x h k J M N i β j)<=(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by{
have j1:∀ j∈q9 (-1:ℤ) (K:ℤ),vq ((((⌊((4*M*N+h:ℕ):ℝ)/(2:ℝ)^j⌋₊+1:ℕ):ℝ))*q68_comp x h k J M N i β j)<=vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10)):=fun j hj=>by{
have o:(0:ℝ)<(2:ℝ)^j:=zpow_pos (by norm_num) j
have h2:(2:ℝ)^j<=((M*N:ℕ):ℝ):=
 ((zpow_le_zpow_right₀ (by norm_num) (qk.mp hj).2).trans_eq (zpow_natCast 2 K)).trans h0
have h8:(((⌊((4*M*N+h:ℕ):ℝ)/(2:ℝ)^j⌋₊+1:ℕ):ℝ))<=(5+4*(Ch:ℝ))*((M*N:ℕ):ℝ)/(2:ℝ)^j:=by{
have k1:=zu (by positivity:0<=((4*M*N+h:ℕ):ℝ)/(2:ℝ)^j)
have k2:(h:ℝ)<=4*(Ch:ℝ)*((M*N:ℕ):ℝ):=by
    have : (h:ℝ)<=(Ch:ℝ)*(4*((M*N:ℕ):ℝ)):=(by exact_mod_cast hq.trans (ye Ch h5));linarith
have h1:(1:ℝ)<=((M*N:ℕ):ℝ)/(2:ℝ)^j:=(lg o).mpr h2
have ug:(4*((M*N:ℕ):ℝ)+(h:ℝ))/(2:ℝ)^j<=(4+4*(Ch:ℝ))*((M*N:ℕ):ℝ)/(2:ℝ)^j:=
    qm (by linarith) o.le
have hw:((4*M*N+h:ℕ):ℝ)=4*((M*N:ℕ):ℝ)+(h:ℝ):=by push_cast;ring
have jb:(4+4*(Ch:ℝ))*((M*N:ℕ):ℝ)/(2:ℝ)^j+((M*N:ℕ):ℝ)/(2:ℝ)^j=
     (5+4*(Ch:ℝ))*((M*N:ℕ):ℝ)/(2:ℝ)^j:=by ring
rw[li,b8];rw[hw] at k1 ⊢;linarith}
have hm:(q3 ((M*N:ℕ):ℝ))^(-A_q)<=(2:ℝ)^A_q*(q3 (x:ℝ))^(-A_q):=by{
calc (q3 ((M*N:ℕ):ℝ))^(-A_q)
     <= ((1/2:ℝ)*q3 (x:ℝ))^(-A_q):=
      cw (by positivity) hd (by dsimp[A_q];linarith)
    _ = (1/2:ℝ)^(-A_q)*(q3 (x:ℝ))^(-A_q):=Real.mul_rpow (by norm_num) l.le
    _ = (2:ℝ)^A_q*(q3 (x:ℝ))^(-A_q):=by{
rw[de,Real.inv_rpow (by norm_num),z8 (by norm_num),inv_inv]}}
have j0:(((⌊((4*M*N+h:ℕ):ℝ)/(2:ℝ)^j⌋₊+1:ℕ):ℝ))*q68_comp x h k J M N i β j<=(2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*(((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10)))^2:=by
 have hu:0<=q68_comp x h k J M N i β j:=(by unfold q68_comp;exact qs (vg hV_pos.le _) (qw fun _ _=>z4 _));have u2:=ql h8 ((h7 j hj).trans (q5 hm (by positivity))) hu (by positivity)
 have kd:((5+4*(Ch:ℝ))*((M*N:ℕ):ℝ)/(2:ℝ)^j)*(2*((M*N:ℕ):ℝ)*(2:ℝ)^j*((2:ℝ)^A_q*(q3 (x:ℝ))^(-A_q)))=(2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*(((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10)))^2:=by{
have u1:((q3 (x:ℝ))^(-(A_box+10)))^2=(q3 (x:ℝ))^(-A_q):=(by rw[<-qq,<-z3 l.le];congr 1;dsimp[A_q];push_cast;ring);rw[b6,u1];field_simp [o.ne']}
 linarith
calc vq _
     <= vq ((2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*(((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10)))^2):=kf j0
 _ = vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10)):=by{
rw[sg (by positivity),u5 (by positivity),<-w8]}}
have h3:((q9 (-1:ℤ) (K:ℤ)).card:ℝ)=((K+2:ℕ):ℝ):=by
 rw[xw];have u3:((K:ℤ)+1 - -1).toNat=K+2:=(by omega);rw[u3]
have hl:((K+2:ℕ):ℝ)*((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10))<=(4*(k:ℝ)+4)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by{
have v1:((K+2:ℕ):ℝ)<=(4*(k:ℝ)+4)*q3 (x:ℝ):=by nlinarith
have up:q3 (x:ℝ)*(q3 (x:ℝ))^(-(A_box+10))<=(1/2:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by{
have hy:q3 (x:ℝ)*(q3 (x:ℝ))^(-(A_box+10))=(q3 (x:ℝ))^(-4:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by{
calc q3 (x:ℝ)*(q3 (x:ℝ))^(-(A_box+10))
  = (q3 (x:ℝ))^(1:ℝ)*(q3 (x:ℝ))^(-(A_box+10)):=by rw[za]
 _ = (q3 (x:ℝ))^(1+-(A_box+10)):=(vh l _ _).symm
 _ = (q3 (x:ℝ))^(-4+-(A_box+5)):=by congr 1;ring
 _ = (q3 (x:ℝ))^(-4:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=vh l _ _}
rw[hy];refine q7 ?_ (vg l.le _);rw[show (-4:ℝ)=-(4:ℕ) by norm_num,z8 l.le,qq]
refine (l9 (by positivity) (by norm_num)).mpr ?_
calc (1/2:ℝ)⁻¹=(2:ℝ):=by norm_num
    _ <=(4:ℝ)^4:=by norm_num
    _ <=(q3 (x:ℝ))^4:=qp (by norm_num) z 4}
have k0:((M*N:ℕ):ℝ)<=2*(x:ℝ):=by exact_mod_cast h4
calc ((K+2:ℕ):ℝ)*((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10))
     <= ((4*(k:ℝ)+4)*q3 (x:ℝ))*(2*(x:ℝ))*(q3 (x:ℝ))^(-(A_box+10)):=by gcongr
 _ = 2*(4*(k:ℝ)+4)*(x:ℝ)*(q3 (x:ℝ)*(q3 (x:ℝ))^(-(A_box+10))):=by ring
 _ <=2*(4*(k:ℝ)+4)*(x:ℝ)*((1/2:ℝ)*(q3 (x:ℝ))^(-(A_box+5))):=by gcongr
 _ = (4*(k:ℝ)+4)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by ring}
calc q27 x h k J*∑ j∈q9 (-1:ℤ) (K:ℤ),vq ((((⌊((4*M*N+h:ℕ):ℝ)/(2:ℝ)^j⌋₊+1:ℕ):ℝ))*q68_comp x h k J M N i β j)
  <= (3:ℝ)^k*∑ _j∈q9 (-1:ℤ) (K:ℤ),(vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10))):=
      ql hv (qc j1) (qw fun _ _=>c6 _) (by positivity)
 _ = (3:ℝ)^k*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*(((K+2:ℕ):ℝ)*((M*N:ℕ):ℝ)*(q3 (x:ℝ))^(-(A_box+10))):=by rw[qz,w4,h3];ring
 _ <=(3:ℝ)^k*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*((4*(k:ℝ)+4)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5))):=
      q5 hl (by positivity)
 _ = _:=by ring}
 calc ‖q5t_comp x h k J M N i β‖
   <= (x:ℝ)*(q3 (x:ℝ))^(-(A_box+5))+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=ji.trans (zb he hz)
  _ = _:=by ring
private lemma qgw
  {Ch k x M N:ℕ} {C_rm C_pre A_box B_pure:ℝ}
  (j1:256<=x) (h7:M*N<=2*x)
  (hm:0< C_rm) (j0:1<=A_box) (h9:0<=B_pure)
  (l:C_pre=6*5*C_rm*(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^(2*A_box+20)))+6*5*C_rm*4+72*8+16)
  (v:B_pure=(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^(2*A_box+20)))*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)))
  (h8:C_pre+16<=q3 (x:ℝ))
  (hq:(1/2:ℝ)*q3 (x:ℝ)<=q3 ((M*N:ℕ):ℝ))
  (hp:q3 ((M*N:ℕ):ℝ)<=2*q3 (x:ℝ))
  (z:256*(C_pre+1)*(q3 (x:ℝ))^(A_box+8)<=(x:ℝ)^(1/2:ℝ)) :
  6*(1+q3 (((x:ℝ)^(3:ℕ))*q3 (x:ℝ)))*(C_rm*B_pure+C_rm*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)/((x:ℝ)^(2:ℕ)))+72*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*(x:ℝ)/((x:ℝ)^(3:ℕ))<=(x:ℝ)/(q3 (x:ℝ))^A_box:=by
 let A_q:ℝ:=2*A_box+20;have o:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have hn:16<=C_pre:=by{
rw[l]
linarith [show 0<=6*5*C_rm*(1+(3:ℝ)^k*(4*(k:ℝ)+4)*
 vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^(2*A_box+20)))+6*5*C_rm*4+72*8 by positivity]}
 have hr:4<=q3 (x:ℝ):=by linarith
 have i:0< q3 (x:ℝ):=by linarith
 have hj:1+q3 (((x:ℝ)^(3:ℕ))*q3 (x:ℝ))<=5*q3 (x:ℝ):=by{
have h1:(x:ℝ)^(3:ℕ)*q3 (x:ℝ)<=(x:ℝ)^(4:ℕ):=by
 calc (x:ℝ)^(3:ℕ)*q3 (x:ℝ)<=(x:ℝ)^(3:ℕ)*(x:ℝ):=
       q5 ((dm o).trans (by linarith)) (by positivity)
  _ = (x:ℝ)^(4:ℕ):=by ring
have hu:=we (by positivity) h1;rw[bf] at hu;push_cast at hu;linarith}
 have jb:(M:ℝ)*(N:ℝ)<=2*(x:ℝ):=by exact_mod_cast h7
 have ha:(q3 ((M*N:ℕ):ℝ))^(2:ℝ)<=4*(q3 (x:ℝ))^(2:ℝ):=by rw[k8,k8];nlinarith
 have h6:(q3 (x:ℝ))^(3:ℝ)=q3 (x:ℝ)*(q3 (x:ℝ))^(2:ℝ):=by{
calc (q3 (x:ℝ))^(3:ℝ)=(q3 (x:ℝ))^((1:ℝ)+2):=by congr 1;norm_num
 _ = (q3 (x:ℝ))^(1:ℝ)*(q3 (x:ℝ))^(2:ℝ):=vh i 1 2
 _ = q3 (x:ℝ)*(q3 (x:ℝ))^(2:ℝ):=by rw[za]}
 have h3:6*(5*q3 (x:ℝ))*(C_rm*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)/((x:ℝ)^(2:ℕ)))+72*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*(x:ℝ)/((x:ℝ)^(3:ℕ))<=(1/2:ℝ)*(x:ℝ)/(q3 (x:ℝ))^A_box:=by{
have h1:6*(5*q3 (x:ℝ))*(C_rm*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)/((x:ℝ)^(2:ℕ)))<=240*C_rm*(q3 (x:ℝ))^(3:ℝ)/(x:ℝ):=by{
have h5:C_rm*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)<=C_rm*(2*(x:ℝ))*(4*(q3 (x:ℝ))^(2:ℝ)):=by
 rw[show C_rm*(M:ℝ)*(N:ℝ)*1=C_rm*((M:ℝ)*(N:ℝ)) by ring];gcongr
calc _ <=30*q3 (x:ℝ)*(C_rm*(2*(x:ℝ))*(4*(q3 (x:ℝ))^(2:ℝ))/(x:ℝ)^(2:ℕ)):=by{
linarith [q5 (qm h5 (by positivity:0<=(x:ℝ)^(2:ℕ))) (by positivity:0<=30*q3 (x:ℝ))]}
 _ = 240*C_rm*(q3 (x:ℝ))^(3:ℝ)/(x:ℝ):=by rw[h6];field_simp [o.ne'];ring}
have h2:72*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*(x:ℝ)/((x:ℝ)^(3:ℕ))<=576*(q3 (x:ℝ))^(3:ℝ)/(x:ℝ):=by{
have ho:=qg (by linarith:1<=q3 (x:ℝ)) (by norm_num:(2:ℝ)<=3)
have h5:72*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)*(x:ℝ)<=72*(2*(x:ℝ))*(4*(q3 (x:ℝ))^(3:ℝ))*(x:ℝ):=by
 rw[show 72*(M:ℝ)*(N:ℝ)*1=72*((M:ℝ)*(N:ℝ)) by ring]
 gcongr;exact ha.trans (q5 ho (by norm_num))
exact (qm h5 (by positivity)).trans_eq (by field_simp [o.ne'];ring)}
have he:240*C_rm+576<=2*C_pre:=by
 rw[l];linarith [show 0<=6*5*C_rm*(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)) by positivity]
have hz:2*C_pre*(q3 (x:ℝ))^(3:ℝ)/(x:ℝ)<=(1/2:ℝ)*(x:ℝ)/(q3 (x:ℝ))^A_box:=by{
rw[gs o (wx i _)];have ht:(q3 (x:ℝ))^(3:ℝ)*(q3 (x:ℝ))^A_box=(q3 (x:ℝ))^(A_box+3):=(by rw[<-vh i];congr 1;ring);have hb:=qg (by linarith:1<=q3 (x:ℝ)) (by linarith:A_box+3<=A_box+8)
have hw:(x:ℝ)^(1/2:ℝ)<=(x:ℝ)*(x:ℝ):=by
 have hv:(x:ℝ)^(1/2:ℝ)<=(x:ℝ)^(1:ℝ):=
  qg (by exact_mod_cast (by omega:1<=x)) (by norm_num)
 rw[za] at hv;nlinarith [show (1:ℝ)<=(x:ℝ) by exact_mod_cast (by omega:1<=x)]
have hl:=(q5 hb (by positivity:0<=256*(C_pre+1))).trans z
have h4:4*C_pre*(q3 (x:ℝ))^(A_box+3)<=(x:ℝ)*(x:ℝ):=
 (q7 (by linarith) (vg i.le _)).trans (hl.trans hw)
calc 2*C_pre*(q3 (x:ℝ))^(3:ℝ)*(q3 (x:ℝ))^A_box
  = 2*C_pre*(q3 (x:ℝ))^(A_box+3):=by rw[w8,ht]
 _ <=(1/2:ℝ)*((x:ℝ)*(x:ℝ)):=by linarith
 _ = (1/2:ℝ)*(x:ℝ)*(x:ℝ):=by ring}
have ji:240*C_rm*(q3 (x:ℝ))^(3:ℝ)/(x:ℝ)+576*(q3 (x:ℝ))^(3:ℝ)/(x:ℝ)<=2*C_pre*(q3 (x:ℝ))^(3:ℝ)/(x:ℝ):=by
 rw[<-add_div,<-lk];exact qm (q7 he (by positivity)) o.le
linarith}
 have h0:6*(5*q3 (x:ℝ))*(C_rm*B_pure)<=(1/2:ℝ)*(x:ℝ)/(q3 (x:ℝ))^A_box:=by{
have jt:6*5*C_rm*(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q))<=C_pre:=by
 rw[l];linarith [show 0<=6*5*C_rm*4+72*8+16 by positivity]
rw[show 6*(5*q3 (x:ℝ))*(C_rm*B_pure)=(6*5*C_rm*(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q)))*
   (x:ℝ)*(q3 (x:ℝ)*(q3 (x:ℝ))^(-(A_box+5))) by rw[v];ring]
have hf:q3 (x:ℝ)*(q3 (x:ℝ))^(-(A_box+5))=(q3 (x:ℝ))^(-4:ℝ)*(q3 (x:ℝ))^(-A_box):=by{
calc q3 (x:ℝ)*(q3 (x:ℝ))^(-(A_box+5))
  = (q3 (x:ℝ))^(1:ℝ)*(q3 (x:ℝ))^(-(A_box+5)):=by rw[za]
 _ = (q3 (x:ℝ))^(1+-(A_box+5)):=(vh i _ _).symm
 _ = (q3 (x:ℝ))^(-4+-A_box):=by congr 1;ring
 _ = (q3 (x:ℝ))^(-4:ℝ)*(q3 (x:ℝ))^(-A_box):=vh i _ _}
rw[hf]
have hy:C_pre*(q3 (x:ℝ))^(-4:ℝ)<=1/2:=by{
rw[show (-4:ℝ)=-(4:ℕ) by norm_num,z8 i.le,qq,
 ← z7,vy (by positivity)]
have k0:q3 (x:ℝ)<=q3 (x:ℝ)^4:=by
 calc q3 (x:ℝ)=q3 (x:ℝ)^1:=(pow_one _).symm
  _ <=q3 (x:ℝ)^4:=gg (by linarith) (by norm_num)
have ja:(q3 (x:ℝ))^2<=(q3 (x:ℝ))^4:=
 gg (by linarith) (by norm_num)
have js:2*C_pre<=(q3 (x:ℝ))^2:=(by nlinarith);linarith}
calc _ <=C_pre*(x:ℝ)*((q3 (x:ℝ))^(-4:ℝ)*(q3 (x:ℝ))^(-A_box)):=by gcongr
 _ = (C_pre*(q3 (x:ℝ))^(-4:ℝ))*(x:ℝ)*(q3 (x:ℝ))^(-A_box):=by ring
 _ <=(1/2:ℝ)*(x:ℝ)*(q3 (x:ℝ))^(-A_box):=by gcongr
 _ = (1/2:ℝ)*(x:ℝ)/(q3 (x:ℝ))^A_box:=by rw[z8 i.le];ring}
 have hd:=q7 (q5 hj (by norm_num:(0:ℝ)<=6))
  (by positivity:0<=C_rm*B_pure+C_rm*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)/((x:ℝ)^(2:ℕ)))
 have hg:6*(5*q3 (x:ℝ))*(C_rm*B_pure+C_rm*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)/((x:ℝ)^(2:ℕ)))=6*(5*q3 (x:ℝ))*(C_rm*B_pure)+
   6*(5*q3 (x:ℝ))*(C_rm*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)/((x:ℝ)^(2:ℕ))):=by ring
 have hi:(1/2:ℝ)*(x:ℝ)/(q3 (x:ℝ))^A_box+
   (1/2:ℝ)*(x:ℝ)/(q3 (x:ℝ))^A_box=(x:ℝ)/(q3 (x:ℝ))^A_box:=by ring
 linarith only [hd,hg,h0,h3,hi]
private lemma qpt {k x M N:ℕ} (h5:256<=x) (hk:1<=k) (h1:x<=4*(M*N))
   (h6:4<=q3 (x:ℝ))
   (hb:8*qb ((q3 (x:ℝ))^(3/10:ℝ))<=(x:ℝ)^(1/(4*(k:ℝ)))) :
   let K:ℕ:=fg 2 ((q1n x)^k)+1
   ((K+2:ℕ):ℝ)<=4*(k:ℝ)*q3 (x:ℝ)+4/\(2:ℝ)^K<=((M*N:ℕ):ℝ):=by
 intro K;have h0:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have v:0< q3 (x:ℝ):=by linarith
 have z:0<(q1n x)^k:=mx (ar.mpr (tf (vg v.le _)));have i:(q1n x:ℝ)<=qb ((q3 (x:ℝ))^(3/10:ℝ)):=zu (z1 _).le;have o:(2:ℝ)^(fg 2 ((q1n x)^k))<=(q1n x:ℝ)^k:=by exact_mod_cast r8 2 z.ne'
 constructor
 {
have l:((q1n x:ℝ)^k)<=qb ((k:ℝ)*(q3 (x:ℝ))^(3/10:ℝ)):=(qp (qf _) i k).trans_eq (gd _ k).symm
have hf:=we (by positivity) (o.trans l)
rw[bf,cm] at hf
have ha:(q3 (x:ℝ))^(3/10:ℝ)<=q3 (x:ℝ):=by
 have h7:(q3 (x:ℝ))^(3/10:ℝ)<=(q3 (x:ℝ))^(1:ℝ):=
  qg (by linarith) (by norm_num)
 rwa[za] at h7
dsimp[K];push_cast;nlinarith [qck,show (0:ℝ)<=(k:ℝ) by positivity]}
 {
have hd:(2:ℝ)^K<=2*(2:ℝ)^(fg 2 ((q1n x)^k)):=by dsimp[K];rw[pow_succ']
have h2:qb ((q3 (x:ℝ))^(3/10:ℝ))<=(x:ℝ)^(1/(4*(k:ℝ))):=by linarith [z1 ((q3 (x:ℝ))^(3/10:ℝ))]
have h4:(qb ((q3 (x:ℝ))^(3/10:ℝ)))^k<=(x:ℝ)^(1/4:ℝ):=by
 calc _ <=((x:ℝ)^(1/(4*(k:ℝ))))^k:=qp (z1 _).le h2 k
  _ = (x:ℝ)^(1/4:ℝ):=by{
rw[<-qq,<-z3 h0.le];congr 1;have he:(k:ℝ)≠0:=(by positivity);field_simp [he]}
have h8:2*(x:ℝ)^(1/4:ℝ)<=(x:ℝ)/4:=by{
have h9:8<=(x:ℝ)^(3/4:ℝ):=by
 have : (256:ℝ)^(3/4:ℝ)=64:=by{
rw[show (256:ℝ)=(4:ℝ)^(4:ℕ) by norm_num,<-qq,<-z3 (by norm_num)];norm_num}
 linarith [z2 (by norm_num) (by exact_mod_cast h5:(256:ℝ)<=(x:ℝ)) (by norm_num:(0:ℝ)<=3/4)]
have h3:=q7 h9 (by positivity:0<=(x:ℝ)^(1/4:ℝ))
rw[<-vh h0] at h3;norm_num at h3;linarith}
calc (2:ℝ)^K<=2*(q1n x:ℝ)^k:=hd.trans (q5 o (by norm_num))
 _ <=2*(qb ((q3 (x:ℝ))^(3/10:ℝ)))^k:=
      q5 (qp (qf _) i k) (by norm_num)
 _ <=2*(x:ℝ)^(1/4:ℝ):=q5 h4 (by norm_num)
 _ <=(x:ℝ)/4:=h8
 _ <=((M*N:ℕ):ℝ):=by{
rw[vy (by norm_num)]
linarith [show (x:ℝ)<=4*((M*N:ℕ):ℝ) by exact_mod_cast h1]}}
private lemma qma
  {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1) (a4:q7f Θ)
  (Ch k:ℕ) (dq:1<=Ch) (hk:1<=k) (A0:ℝ) (hA0:0<=A0)
  (A_box:ℝ) (v3:1<=A_box)
  (hb:ℕ)
  (f5:∀ x h M N:ℕ,∀ J:Finset ℕ,∀ α β:ℕ->ℂ,∀ j:ℤ,hb<=x->1<=h->x<=2*h->h<=Ch*x->1<=M->1<=N->x<=4*(M*N)->M*N<=2*x->((M*N:ℕ):ℝ)^(q0z Θ/2)<=(M:ℝ)->((M*N:ℕ):ℝ)^(q0z Θ/2)<=(N:ℝ)->J∈(qi (q6j x)).powersetCard (3*k)->(∀ m∈q8 M (2*M),‖α m‖<=1)->(∀ m∈q8 M (2*M),α m≠0->m.Coprime h/\∀ p∈m.primeFactors,q1n x< p)->(∀ n∈q8 N (2*N),‖β n‖<=(q3 ((M*N:ℕ):ℝ))^(2:ℝ))->(∀ n∈q8 N (2*N),β n≠0->n.Coprime h/\∀ p∈n.primeFactors,q1n x< p)->‖q5c_comp x h k J M N α β j A0‖<=((M*N:ℕ):ℝ)*(2:ℝ)^j*(q3 ((M*N:ℕ):ℝ))^(-(2*A_box+20))) :
  ∃ x0:ℕ,16<=x0/\∀ x h M N:ℕ,∀ J:Finset ℕ,x0<=x->1<=h->x<=2*h->h<=Ch*x->1<=M->1<=N->x<=4*(M*N)->M*N<=2*x->((M*N:ℕ):ℝ)^(q0z Θ/2)<=(M:ℝ)->((M*N:ℕ):ℝ)^(q0z Θ/2)<=(N:ℝ)->J∈(qi (q6j x)).powersetCard (3*k)->
   |∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),if x< m*n/\m*n<=2*x then (moebius m:ℝ)*q07 (q1n x) h m*(q5i (q6k Θ x) n*q07 (q1n x) h n)*(moebius (h-m*n):ℝ)*q1f x h k J (h-m*n)
    else 0|<=
    (x:ℝ)/(q3 (x:ℝ))^A_box:=by
 let A_q:ℝ:=2*A_box+20;obtain ⟨C_rm,ug,va⟩:=qks
 obtain ⟨hl,_,e2⟩:=
  qfx_comp hΘlo hΘhi a4 Ch k dq hk hA0 (by norm_num:(0:ℝ)<=2)
   (by norm_num:(0:ℝ)<=5) A_q
 obtain ⟨ho,_,k1⟩:=q56 hΘlo hΘhi a4;set C_pre:ℝ:=6*5*C_rm*(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q))+6*5*C_rm*4+72*8+16 with hCpre_def
 obtain ⟨u2,_,hL_exp10⟩:=
  qd6 (12*(k:ℝ)*(C_pre+1)+1) (A_box+8) (1/10:ℝ) (by positivity) (by norm_num)
 obtain ⟨u3,_,w0⟩:=
  q9x (4*(C_pre+1)) (3/10:ℝ) (q0z Θ/4) (by positivity) (by norm_num) (by norm_num) (by have:=qb4 hΘhi;linarith)
 obtain ⟨uf,_,w1⟩:=
  q9x 8 (3/10:ℝ) (1/(4*(k:ℝ))) (by norm_num) (by norm_num) (by norm_num) (by positivity)
 obtain ⟨h6,_,jb⟩:=
  q54 (256*(C_pre+1)) (A_box+8) (1/2:ℝ) (by positivity) (by norm_num)
 obtain ⟨u1,_,hr⟩:=
  q54 (16*(C_pre+1)) (A_box+8) (q0z Θ/4) (by positivity) (by have:=qb4 hΘhi;linarith)
 set hg:ℕ:=⌈qb (C_pre+16)⌉₊+1 with hc_exp_def
 set x0:ℕ:=max (max (max (max hb hl) (max ho Ch)) (max (max u2 u3) (max uf h6)))
  (max u1 (max 256 hg)) with hx0_def
 have k2:16<=x0:=by
  have h08:256<=x0:=(vk 256 hg).trans ((vf u1 _).trans (vf _ _));omega
 refine ⟨x0,k2,fun x h M N J hx hh hxh hCh_x hM hN hMN_lo hMN_hi hM_ge hN_ge hJ=>?_⟩;have cs:max (max (max hb hl) (max ho Ch)) (max (max u2 u3) (max uf h6))<=x:=(vk _ _).trans hx;have jt:max u1 (max 256 hg)<=x:=(vf _ _).trans hx;have hy:max (max hb hl) (max ho Ch)<=x:=(vk _ _).trans cs;have hz:max (max u2 u3) (max uf h6)<=x:=(vf _ _).trans cs;have wv:hb<=x:=(vk _ _).trans ((vk _ _).trans hy);have wt:hl<=x:=(vf _ _).trans ((vk _ _).trans hy);have kd:ho<=x:=(vk _ _).trans ((vf _ _).trans hy);have dt:Ch<=x:=(vf _ _).trans ((vf _ _).trans hy);have cv:u2<=x:=(vk _ _).trans ((vk _ _).trans hz);have d1:u3<=x:=(vf _ _).trans ((vk _ _).trans hz);have d2:uf<=x:=(vk _ _).trans ((vf _ _).trans hz);have vu:h6<=x:=(vf _ _).trans ((vf _ _).trans hz);have ct:u1<=x:=(vk _ _).trans jt;have h4:256<=x:=(vk _ _).trans ((vf _ _).trans jt);have vt:hg<=x:=(vf _ _).trans ((vf _ _).trans jt);clear cs jt hy hz hx0_def k2 hx;have js:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have up:(0:ℝ)<((M*N:ℕ):ℝ):=by exact_mod_cast yf hM hN
 have hp:16<=C_pre:=by
  rw[hCpre_def];linarith [show 0<=6*5*C_rm*(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q))+6*5*C_rm*4+72*8 by positivity]
 have h5:C_pre+16<=q3 (x:ℝ):=by{
have h1:qb (C_pre+16)<=(x:ℝ):=
 (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈qb (C_pre+16)⌉₊<=x by rw[hc_exp_def] at vt;omega))
calc C_pre+16=q3 (qb (C_pre+16)):=(cm _).symm
 _ <=q3 (x:ℝ):=we (z1 _) h1}
 have hu:4<=q3 (x:ℝ):=by linarith
 have hv:0< q3 (x:ℝ):=by linarith
 have h3:(1/2:ℝ)*q3 (x:ℝ)<=q3 ((M*N:ℕ):ℝ):=by{
have h03:q3 4<=(1/2:ℝ)*q3 (x:ℝ):=by
 have h1:(4:ℝ)<=(256:ℝ)^(1/2:ℝ):=by
  rw[show (256:ℝ)=(16:ℝ)^(2:ℕ) by norm_num,<-qq,<-z3 (by norm_num)];norm_num
 have h2:=h1.trans (z2 (by norm_num) (by exact_mod_cast h4:(256:ℝ)<=(x:ℝ)) (by norm_num))
 have ji:=we (by norm_num) h2;rwa[xd js] at ji
have hx4:(x:ℝ)/4<=((M*N:ℕ):ℝ):=by
 rw[vy (by norm_num)]
 linarith [show (x:ℝ)<=4*((M*N:ℕ):ℝ) by exact_mod_cast hMN_lo]
have ji:=we (by positivity) hx4
rw[l5 js.ne' (by norm_num)] at ji;linarith}
 have hq:q3 ((M*N:ℕ):ℝ)<=2*q3 (x:ℝ):=by
  have ji:=we up (by exact_mod_cast (show M*N<=x^2 by rw[sq];nlinarith only [hMN_hi,h4]):((M*N:ℕ):ℝ)<=(x:ℝ)^(2:ℕ))
  rwa[bf] at ji
 have vc:h<=x^2:=by rw[sq];exact hCh_x.trans (yw x dt)
 obtain ⟨hV_pos,b4⟩:=qnr hJ (k1 x h kd hh vc);let j1:ℕ->ℂ:=fun m=>(((moebius m:ℝ)*q07 (q1n x) h m:ℝ):ℂ);let j2:ℕ->ℂ:=fun n=>((q5i (q6k Θ x) n*q07 (q1n x) h n:ℝ):ℂ);let W:ℕ->ℕ->ℂ:=fun m n=>((moebius (h-m*n):ℤ):ℂ)*(q1f x h k J (h-m*n):ℂ)
 have z:∀ m∈q8 M (2*M),‖j1 m‖<=1:=fun m _=>by{
dsimp[j1];rw[ve,vb,gk]
exact (ql (by exact_mod_cast yh (n:=m))
 (q8u _ _ _) (z9 _) wm).trans_eq (wh 1)}
 have h9:∀ n∈q8 N (2*N),‖j2 n‖<=(q3 ((M*N:ℕ):ℝ))^(2:ℝ):=fun n hn=>by{
dsimp[j2];rw[ve,vb,gk];have c1:1<=n:=by have:=(qr.mp hn).1;omega
have h1:|q5i (q6k Θ x) n|<=q3 (n:ℝ):=by rw[vz (qp7 _ _)];exact qp6 c1
have c2:n<=4*x:=by have:=(qr.mp hn).2;have : N<=M*N:=m4 N hM;omega
have w2:n<=x^4:=by
 calc n<=4*x:=c2
  _ <=x*x:=yw x (by omega)
  _ = x^2:=(sq x).symm
  _ <=x^4:=gc (by omega) (by norm_num)
have bi:q3 (n:ℝ)<=4*q3 (x:ℝ):=by
 have ji:=we (by exact_mod_cast c1) (by exact_mod_cast w2:(n:ℝ)<=(x:ℝ)^(4:ℕ))
 rwa[bf] at ji
calc |q5i (q6k Θ x) n| * |q07 (q1n x) h n|
  <= q3 (n:ℝ)*1:=ql h1 (q8u _ _ _) (z9 _) (w7 (by exact_mod_cast c1))
 _ <=8*q3 ((M*N:ℕ):ℝ):=by linarith only [bi,h3]
 _ <=(q3 ((M*N:ℕ):ℝ))^(2:ℝ):=by{
rw[k8];have h8:8<=q3 ((M*N:ℕ):ℝ):=(by linarith only [h3,h5,hp]);nlinarith only [h8]}}
 have hw:∀ m∈q8 M (2*M),∀ n∈q8 N (2*N),‖W m n‖<=1:=fun m _ n _=>by
  dsimp[W];rw[vn,tn,ve,vb];have h2:|q1f x h k J (h-m*n)|<=1:=by unfold q1f;split_ifs <;> norm_num
  exact (ql (by exact_mod_cast yh (n:=h-m*n)) h2 (z9 _) wm).trans_eq (wh 1)
 let K:ℕ:=fg 2 ((q1n x)^k)+1
 have e1:∀ a∈jx x h k J,a<2^K:=fun a ha=>
  (qgv (by omega) hJ a ha).trans_lt (ps (by norm_num) _)
 obtain ⟨b0,ja⟩:=qpt h4 hk hMN_lo hu (w1 x d2);set B_pure:ℝ:=(1+(3:ℝ)^k*(4*(k:ℝ)+4)*vq (2*(5+4*(Ch:ℝ))*(2:ℝ)^A_q))*(x:ℝ)*(q3 (x:ℝ))^(-(A_box+5)) with hBpure_def;have h7:0<=B_pure:=by positivity
 let T:ℝ:=(x:ℝ)^(3:ℕ);let T_rm:ℝ:=(x:ℝ)^(2:ℕ);let B_mellin:ℝ:=C_rm*B_pure+C_rm*(M:ℝ)*(N:ℝ)*1*(q3 ((M*N:ℕ):ℝ))^(2:ℝ)/T_rm
 have hi:∀ t∈wg (-T) T,
   let s:ℂ:=((1/q3 (x:ℝ):ℝ):ℂ)+(t:ℂ)*I
   ‖∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),(j1 m*(m:ℂ)^(-s))*(j2 n*(n:ℂ)^(-s))*W m n‖<=B_mellin:=by
  intro t ht;dsimp only;let σ:ℝ:=1/q3 (x:ℝ);let hf:ℕ->ℂ:=fun m=>j1 m*(m:ℂ)^(-(t:ℂ)*I);let l:ℕ->ℂ:=fun n=>j2 n*(n:ℂ)^(-(((σ:ℝ):ℂ)+(t:ℂ)*I))
  have g1:(∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),(j1 m*(m:ℂ)^(-(((σ:ℝ):ℂ)+(t:ℂ)*I)))*(j2 n*(n:ℂ)^(-(((σ:ℝ):ℂ)+(t:ℂ)*I)))*W m n)=∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),(hf m*(m:ℂ)^(-(σ:ℂ)))*l n*W m n:=q6 rfl fun m hm=>q6 rfl fun n _=>by{
have v:0< m:=by have:=(qr.mp hm).1;omega
have bb:(m:ℂ)^(-(((σ:ℝ):ℂ)+(t:ℂ)*I))=(m:ℂ)^(-(t:ℂ)*I)*(m:ℂ)^(-(σ:ℂ)):=by
    rw[<-nl _ _ (by exact_mod_cast v.ne')];congr 1;ring
dsimp[hf,l];rw[bb];ring}
  rw[g1]
  have k0:∀ m∈q8 M (2*M),‖hf m‖<=1:=fun m hm=>by
   have v:0< m:=(by have:=(qr.mp hm).1;omega);dsimp[hf];rw[vn,yg v];simp only[neg_mul,neg_re,mul_I_re,ofReal_im,neg_zero,cj,wh];exact z m hm
  have o:∀ n∈q8 N (2*N),‖l n‖<=(q3 ((M*N:ℕ):ℝ))^(2:ℝ):=fun n hn=>by{
have vi:0< n:=(by have:=(qr.mp hn).1;omega);dsimp[l];rw[vn,yg vi];rw[show (-(((σ:ℝ):ℂ)+(t:ℂ)*I)).re=-σ by simp]
have c3:(n:ℝ)^(-σ)<=1:=
 gf (by exact_mod_cast vi) (by dsimp[σ];linarith [px.mpr hv])
exact (ql (h9 n hn) c3 (by positivity) (by positivity)).trans_eq (wh _)}
  have he:∀ n∈q8 N (2*N),l n≠0->n.Coprime h/\∀ p∈n.primeFactors,q1n x< p:=fun n _ hne=>by{
have c4:q07 (q1n x) h n≠0:=fun h0=>hne (by dsimp[l,j2];rw[h0];simp)
unfold q07 q2z at c4
exact ⟨by by_contra hnc;apply c4;rw[qu hnc,zk],
       by by_contra hnr;apply c4;rw[qu hnr,zn]⟩}
  refine va hM hN (by dsimp[σ];positivity) (by dsimp[σ];rw[gm hv];linarith)
   wm (by positivity) (gi (by exact_mod_cast (by omega:1<=x))) h7
   k0 o hw fun ξ hξ=>?_
  let v0:ℝ:=ξ - t;let i:ℕ->ℂ:=fun m=>(if m.Coprime h then (1:ℂ) else 0)*((moebius m:ℤ):ℂ)*q25 (q1n x) m*(m:ℂ)^((v0:ℂ)*I)
  have vs:(∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),(hf m*(m:ℂ)^((ξ:ℂ)*I))*l n*W m n)=q5t_comp x h k J M N i l:=by{
unfold q5t_comp;refine q6 rfl fun m hm=>q6 rfl fun n _=>?_;have v:0< m:=(by have:=(qr.mp hm).1;omega)
have bb:(m:ℂ)^(-(t:ℂ)*I)*(m:ℂ)^((ξ:ℂ)*I)=(m:ℂ)^(((v0:ℝ):ℂ)*I):=by
 rw[<-nl _ _ (by exact_mod_cast v.ne')];congr 1;dsimp[v0];push_cast;ring
dsimp[hf,i,W,j1];rw[<-qj4 (q1n x) h m v0,<-bb];ring}
  rw[vs]
  have hv0:|v0|<=((M*N:ℕ):ℝ)^(5:ℝ):=by{
have vw:(x:ℝ)/4<=((M*N:ℕ):ℝ):=by
 rw[vy (by norm_num)]
 linarith only [show (x:ℝ)<=4*((M*N:ℕ):ℝ) by exact_mod_cast hMN_lo]
have jt:(256:ℝ)<=(x:ℝ):=by exact_mod_cast h4
calc |ξ - t|<=|ξ|+|t|:=abs_sub ξ t
 _ <=(x:ℝ)^(2:ℕ)+(x:ℝ)^(3:ℕ):=zb (d5.mpr hξ) (d5.mpr ht)
 _ <=((x:ℝ)/4)^(5:ℕ):=by{
have hx2:(2048:ℝ)<=(x:ℝ)^(2:ℕ):=by nlinarith only [jt]
have hx3:(x:ℝ)^(2:ℕ)<=(x:ℝ)^(3:ℕ):=by
  rw[pow_succ];exact ny (z4 (x:ℝ)) (show (1:ℝ)<=(x:ℝ) by linarith only [jt])
have d3:2048*(x:ℝ)^(3:ℕ)<=(x:ℝ)^(5:ℕ):=by
  rw[show (5:ℕ)=2+3 by norm_num,pow_add]
  exact q7 hx2 (gj js.le 3)
have f6:((x:ℝ)/4)^(5:ℕ)=(x:ℝ)^(5:ℕ)/1024:=(by ring);linarith only [hx3,d3,f6]}
 _ <=((M*N:ℕ):ℝ)^(5:ℝ):=by{
rw[show (5:ℝ)=((5:ℕ):ℝ) by norm_num,qq]
exact qp (by positivity) vw 5}}
  have j0:∀ m∈q8 M (2*M),‖i m‖<=1:=fun m hm=>by
   have v:0< m:=(by have:=(qr.mp hm).1;omega);dsimp[i];rw[<-qj4 (q1n x) h m v0,vn,yg v];simp only[mul_I_re,ofReal_im,neg_zero,cj,wh];exact z m hm
  have hd:∀ m∈q8 M (2*M),i m≠0->∀ p∈m.primeFactors,q1n x< p:=fun m _ hne=>by
   by_contra hnot;apply hne;dsimp[i,q25];rw[qu hnot];ring
  have a0:∀ m∈q8 M (2*M),i m≠0->m.Coprime h/\∀ p∈m.primeFactors,q1n x< p:=
   fun m hm hne=>⟨by by_contra hnc;apply hne;dsimp[i];rw[qu hnc];ring,hd m hm hne⟩
  refine qll hΘlo hΘhi h4 dq hk hM hN hMN_lo hMN_hi hCh_x hN_ge hJ
   hp v3 hu h3 hq hV_pos b4 (fun j hj=>(k1 x h kd hh vc j hj).2)
   e1 b0 ja (hL_exp10 x cv) (w0 x d1) (hr x ct)
   j0 o hd fun j _=>?_
  have g2:=e2 x h M N J l j v0 wt hh hxh hCh_x hM hN hMN_lo hMN_hi hM_ge hN_ge hJ hv0 o he;have h00:=f5 x h M N J i l j wv hh hxh hCh_x hM hN hMN_lo hMN_hi hM_ge hN_ge hJ j0 a0 o he;have h1:(q68_comp x h k J M N i l j:ℝ)=(q71_comp x h k J M N i l j A0+q5c_comp x h k J M N i l j A0).re:=by rw[<-qe7_comp];simp
  rw[h1];exact (uh _).trans ((k9 _ _).trans (by linarith))
 have f4:=qno (hx:=by omega) hM hN wm (by positivity)
  (gi (by exact_mod_cast (by omega:1<=x))) (by dsimp[B_mellin];positivity)
  z h9 hw hi
 have uv:|∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),if x< m*n/\m*n<=2*x then (moebius m:ℝ)*q07 (q1n x) h m*(q5i (q6k Θ x) n*q07 (q1n x) h n)*(moebius (h-m*n):ℝ)*q1f x h k J (h-m*n)
   else 0| =
   ‖∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),if x< m*n/\m*n<=2*x then j1 m*j2 n*W m n else 0‖:=by
  rw[<-vb,<-ve];congr 1;push_cast;refine q6 rfl fun m _=>q6 rfl fun n _=>?_
  split_ifs
  . dsimp[j1,j2,W];push_cast;ring
  . simp
 rw[uv];exact f4.trans (qgw (Ch:=Ch) (k:=k) h4 hMN_hi ug v3 h7 hCpre_def hBpure_def h5 h3 hq (jb x vu))
private lemma qgx
  {Θ:ℝ} (hΘhi:Θ<1) {k x h:ℕ} {J:Finset ℕ} {A_pat A_box:ℝ}
  (hn:64<=x) (h6:A_box=A_pat+4) (hl:16<=q3 (x:ℝ))
  (l:1<=q6k Θ x) (h1:(2*(x:ℝ))^(q0z Θ/2)<=(q6k Θ x:ℝ))
  (v:((fg 2 (2*x/q6k Θ x+1)+1:ℕ):ℝ)<=4*q3 (x:ℝ))
  (h7:∀ M N:ℕ,1<=M->1<=N->x<=4*(M*N)->M*N<=2*x->((M*N:ℕ):ℝ)^(q0z Θ/2)<=(M:ℝ)->((M*N:ℕ):ℝ)^(q0z Θ/2)<=(N:ℝ)->
    |∑ m∈q8 M (2*M),∑ n∈q8 N (2*N),if x< m*n/\m*n<=2*x then (moebius m:ℝ)*q07 (q1n x) h m*(q5i (q6k Θ x) n*q07 (q1n x) h n)*(moebius (h-m*n):ℝ)*q1f x h k J (h-m*n)
     else 0|<=(x:ℝ)/(q3 (x:ℝ))^A_box) :
  |∑ d∈q8 (q6k Θ x) (2*x),∑ r∈q8 (q6k Θ x) (2*x),if x< d*r/\d*r<=2*x then (moebius d:ℝ)*q07 (q1n x) h d*(q5i (q6k Θ x) r*q07 (q1n x) h r)*(moebius (h-d*r):ℝ)*q1f x h k J (h-d*r)
    else 0|<=(x:ℝ)/(q3 (x:ℝ))^A_pat:=by
 have hg:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have z:0< q3 (x:ℝ):=by linarith
 let I_max:ℕ:=fg 2 (2*x/q6k Θ x+1)+1
 let F2:ℕ->ℕ->ℝ:=fun d r=>if x< d*r/\d*r<=2*x then (moebius d:ℝ)*q07 (q1n x) h d*(q5i (q6k Θ x) r*q07 (q1n x) h r)*(moebius (h-d*r):ℝ)*q1f x h k J (h-d*r)
  else 0
 have h4:(∑ d∈q8 (q6k Θ x) (2*x),∑ r∈q8 (q6k Θ x) (2*x),F2 d r)=∑ i∈qi I_max,∑ j∈qi I_max,∑ d∈q8 (2^i*q6k Θ x) (2*(2^i*q6k Θ x)),∑ r∈q8 (2^j*q6k Θ x) (2*(2^j*q6k Θ x)),F2 d r:=by{
rw[qem l (fun d=>∑ r∈q8 (q6k Θ x) (2*x),F2 d r) (fun d hd=>qx fun r hr=>by
   have he:1<=r:=by have:=(qr.mp hr).1;omega
   dsimp[F2];rw[qu (by intro hc;nlinarith)])]
refine q6 rfl fun i _=>?_
rw[q6 rfl fun d hd=>qem l (F2 d) (fun r hr=>by
  have hb:1<=d:=by have:=(qr.mp hd).1;omega
  dsimp[F2];rw[qu (by intro hc;nlinarith)]),qo]}
 change |∑ d∈q8 (q6k Θ x) (2*x),∑ r∈q8 (q6k Θ x) (2*x),F2 d r|<=_;rw[h4]
 have h2:∀ i∈qi I_max,∀ j∈qi I_max,
    |∑ d∈q8 (2^i*q6k Θ x) (2*(2^i*q6k Θ x)),∑ r∈q8 (2^j*q6k Θ x) (2*(2^j*q6k Θ x)),F2 d r|<=
    (x:ℝ)/(q3 (x:ℝ))^A_box:=fun i _ j _=>by
  let M:=2^i*q6k Θ x;let N:=2^j*q6k Θ x
  by_cases o:x<=4*(M*N)/\M*N<=2*x
  {
have hM1:1<=M:=yf (mx (by norm_num)) l
have hN1:1<=N:=yf (mx (by norm_num)) l
have h0:((M*N:ℕ):ℝ)^(q0z Θ/2)<=(2*(x:ℝ))^(q0z Θ/2):=
 z2 (qf _) (by exact_mod_cast o.2) (by have:=qb4 hΘhi;linarith)
have h9:(q6k Θ x:ℝ)<=(M:ℝ):=by
 exact_mod_cast m4 (q6k Θ x) (mx (by norm_num):0<2^i)
have ha:(q6k Θ x:ℝ)<=(N:ℝ):=by
 exact_mod_cast m4 (q6k Θ x) (mx (by norm_num):0<2^j)
exact h7 M N hM1 hN1 o.1 o.2 (h0.trans (h1.trans h9)) (h0.trans (h1.trans ha))}
  {
have h5:(∑ d∈q8 M (2*M),∑ r∈q8 N (2*N),F2 d r)=0:=qx fun d hd=>qx fun r hr=>by
   have hb:=qr.mp hd;have he:=qr.mp hr;dsimp[F2];rw[qu];rintro ⟨hlo,hhi⟩;exact o ⟨by nlinarith,by nlinarith⟩
rw[h5,tv];positivity}
 calc _ <=∑ i∈qi I_max,∑ j∈qi I_max,
       |∑ d∈q8 (2^i*q6k Θ x) (2*(2^i*q6k Θ x)),∑ r∈q8 (2^j*q6k Θ x) (2*(2^j*q6k Θ x)),F2 d r|:=
     (zv _ _).trans (qc fun _ _=>zv _ _)
  _ <=∑ _i∈qi I_max,∑ _j∈qi I_max,((x:ℝ)/(q3 (x:ℝ))^A_box):=qc fun i hi=>qc fun j hj=>h2 i hi j hj
  _ = (I_max:ℝ)^2*((x:ℝ)/(q3 (x:ℝ))^A_box):=by simp[qz,w4,sq,w8]
  _ <=(16*(q3 (x:ℝ))^2)*((x:ℝ)/(q3 (x:ℝ))^A_box):=
     q7 (by have:=qp (qf _) v 2;linarith) (by positivity)
  _ <=(x:ℝ)/(q3 (x:ℝ))^A_pat:=by{
have h8:16*(q3 (x:ℝ))^2<=(q3 (x:ℝ))^(4:ℝ):=by
  rw[show (4:ℝ)=(4:ℕ) by norm_num,qq]
  have hf:(16:ℝ)<=(q3 (x:ℝ))^2:=(by nlinarith);have hm:=q7 hf (z4 (q3 (x:ℝ)));linarith [show (q3 (x:ℝ))^2*(q3 (x:ℝ))^2=(q3 (x:ℝ))^4 by ring]
have h3:(q3 (x:ℝ))^(4:ℝ)*((x:ℝ)/(q3 (x:ℝ))^A_box)=(x:ℝ)/(q3 (x:ℝ))^A_pat:=by
  have : (q3 (x:ℝ))^A_box=(q3 (x:ℝ))^A_pat*(q3 (x:ℝ))^(4:ℝ):=(by rw[<-vh z,h6]);rw[this];field_simp [(wx z (4:ℝ)).ne']
exact (q7 h8 (by positivity)).trans_eq h3}
private lemma qg2
  {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1) (z:q7f Θ)
  (Ch:ℕ) (hg:1<=Ch) (η:ℝ) (k2:0< η) :
  ∃ x0:ℕ,16<=x0/\∀ x h:ℕ,x0<=x->2*x< h->h<=Ch*x->
   |∑ n∈q8 x (2*x),vonMangoldt n*(moebius (h-n):ℝ)|<=η*(x:ℝ):=by
 let A_pat:ℝ:=6;let A_box:ℝ:=10
 obtain ⟨k,hk,A0,uf,hp,_,j2⟩:=
  qfy_comp hΘlo hΘhi z Ch hg wm (by norm_num:(0:ℝ)<=2) (2*A_box+20)
 obtain ⟨ho,_,j0⟩:=qea_comp hΘlo hΘhi z k (η/2) (by linarith)
 obtain ⟨hq,_,ja⟩:=qfs_comp hΘlo hΘhi z Ch k hg A_pat
 obtain ⟨hn,_,hy⟩:=
  qma hΘlo hΘhi z Ch k hg hk A0 uf A_box (by dsimp[A_box];norm_num) hp j2
 obtain ⟨v3,_,h3⟩:=
  q54 4 0 (q0z Θ/2) (by norm_num) (by have:=qb4 hΘhi;linarith)
 obtain ⟨kd,_,up⟩:=qdk (3*k) (by omega)
 let x0:ℕ:=max (max (max ho hq) (max hn v3))
  (max kd (max Ch (max 64 (⌈qb (64/η+16)⌉₊+1))))
 refine ⟨x0,by omega,fun x h hx h2xh hCh_x=>?_⟩
 have k1:64<=x:=by omega
 have i:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have hL_ge:64/η+16<=q3 (x:ℝ):=by{
have h1:qb (64/η+16)<=(x:ℝ):=
 (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈qb (64/η+16)⌉₊<=x by omega))
calc 64/η+16=q3 (qb (64/η+16)):=(cm _).symm
 _ <=q3 (x:ℝ):=we (z1 _) h1}
 have uv:1<=q3 (x:ℝ):=by linarith [show 0<64/η by positivity]
 have o:0< q3 (x:ℝ):=by linarith
 have hj:h<=x^2:=by
  have hz:Ch<=x:=by omega
  rw[sq];exact hCh_x.trans (yw x hz)
 have l:(∑ n∈q8 x (2*x),vonMangoldt n*(moebius (h-n):ℝ))=(∑ n∈q8 x (2*x),vonMangoldt n*(moebius (h-n):ℝ)*(if qhl x h k (h-n) then 1 else 0))+(∑ n∈q8 x (2*x),vonMangoldt n*(moebius (h-n):ℝ)*(if q6p x h k (h-n) then 1 else 0)):=by{
rw[<-zc];refine q6 rfl fun n _=>?_;unfold qhl q6p
by_cases ji:3*k<=(q9h x h (h-n)).card
. rw[v8 ji,qu (by omega)];ring
. rw[qu ji,v8 (by omega)];ring}
 have ht:|∑ n∈q8 x (2*x),vonMangoldt n*(moebius (h-n):ℝ)*(if q6p x h k (h-n) then 1 else 0)|<=(η/2)*(x:ℝ):=by{
calc _ <=∑ n∈q8 x (2*x),|vonMangoldt n*(moebius (h-n):ℝ)*(if q6p x h k (h-n) then 1 else 0)|:=zv _ _
 _ <=∑ n∈q8 x (2*x),(if q6p x h k (h-n) then vonMangoldt n else 0):=qc fun n _=>by{
split_ifs
. rw[wh,gk,vz yj];have vu:|(moebius (h-n):ℝ)|<=1:=(by exact_mod_cast yh (n:=h-n));nlinarith [yj (n:=n)]
. simp}
 _ <=(η/2)*(x:ℝ):=j0 x h (by omega) h2xh hj}
 have hb:(∑ n∈q8 x (2*x),vonMangoldt n*(moebius (h-n):ℝ)*(if qhl x h k (h-n) then 1 else 0))=∑ J∈(qi (q6j x)).powersetCard (3*k),∑ n∈q8 x (2*x),vonMangoldt n*(moebius (h-n):ℝ)*q1f x h k J (h-n):=by simp_rw[ql3,qd];exact qo
 have hi:(2*(x:ℝ))^(q0z Θ/2)<=(q6k Θ x:ℝ):=by{
have h4:=h3 x (by omega);rw[cj,wh] at h4
have u3:(2:ℝ)^(q0z Θ/2)<=2:=by
 have hd:q0z Θ/2<=1:=by have:=qm3 hΘlo;linarith
 have ha:(2:ℝ)^(q0z Θ/2)<=(2:ℝ)^(1:ℝ):=
  qg (by norm_num) hd
 rwa[za] at ha
have jt:(2*(x:ℝ))^(q0z Θ/2)<=2*(x:ℝ)^(q0z Θ/2):=by
 rw[Real.mul_rpow (by norm_num) i.le];exact q7 u3 (by positivity)
have jb:(x:ℝ)^(q0z Θ/2)*(x:ℝ)^(q0z Θ/2)=(x:ℝ)^(q0z Θ):=by rw[<-vh i];congr 1;ring
have v1:=gb ((x:ℝ)^(q0z Θ));have hm:=vg i.le (q0z Θ/2);unfold q6k;nlinarith only [h4,jt,jb,v1,hm]}
 have hf:1<=q6k Θ x:=by{
have h1:(1:ℝ)<=(2*(x:ℝ))^(q0z Θ/2):=
 y9 (by exact_mod_cast (by omega:1<=2*x)) (by have:=qb4 hΘhi;linarith)
exact_mod_cast (show (1:ℝ)<=(q6k Θ x:ℝ) by linarith)}
 have h0:((fg 2 (2*x/q6k Θ x+1)+1:ℕ):ℝ)<=4*q3 (x:ℝ):=by{
have ha:(2:ℝ)^(fg 2 (2*x/q6k Θ x+1))<=3*(x:ℝ):=by
 have h1:2^fg 2 (2*x/q6k Θ x+1)<=2*x/q6k Θ x+1:=r8 2 (xb _);have h2:2*x/q6k Θ x<=2*x:=fp _ _;exact_mod_cast (show 2^fg 2 (2*x/q6k Θ x+1)<=3*x by omega)
have js:=we (by positivity) ha
rw[bf,dv (by norm_num) i.ne'] at js
have hl:2*q3 3<=q3 (x:ℝ):=by
 have h9:=we (by norm_num) (by exact_mod_cast (by omega:9<=x):(9:ℝ)<=(x:ℝ))
 rw[show (9:ℝ)=(3:ℝ)^(2:ℕ) by norm_num,bf] at h9;push_cast at h9;linarith
have hm:(0:ℝ)<=(fg 2 (2*x/q6k Θ x+1):ℝ):=qf _;have j1:16<=q3 (x:ℝ):=by linarith [show 0<64/η by positivity]
push_cast;nlinarith only [js,hl,j1,hm,qck]}
 have he:∀ J∈(qi (q6j x)).powersetCard (3*k),
   |∑ n∈q8 x (2*x),vonMangoldt n*(moebius (h-n):ℝ)*q1f x h k J (h-n)|<=2*(x:ℝ)/(q3 (x:ℝ))^A_pat:=fun J hJ=>by
  have hv:=ja x h J (by omega) h2xh hCh_x hJ
  have v:=qgx (J:=J) (A_pat:=A_pat) (A_box:=A_box)
   hΘhi k1 (by dsimp[A_box,A_pat];norm_num) (by linarith [show 0<64/η by positivity])
   hf hi h0 (fun M N hM hN hlo hhi hMg hNg=>
    hy x h M N J (by omega) (by omega) (by omega) hCh_x hM hN hlo hhi hMg hNg hJ)
  have k0:=abs_sub_abs_le_abs_sub
   (∑ n∈q8 x (2*x),vonMangoldt n*(moebius (h-n):ℝ)*q1f x h k J (h-n))
   (∑ d∈q8 (q6k Θ x) (2*x),∑ r∈q8 (q6k Θ x) (2*x),if x< d*r/\d*r<=2*x then (moebius d:ℝ)*q07 (q1n x) h d*(q5i (q6k Θ x) r*q07 (q1n x) h r)*(moebius (h-d*r):ℝ)*q1f x h k J (h-d*r) else 0)
  have hw:2*(x:ℝ)/(q3 (x:ℝ))^A_pat=
    (x:ℝ)/(q3 (x:ℝ))^A_pat+(x:ℝ)/(q3 (x:ℝ))^A_pat:=by ring
  linarith [hv,v,k0,hw]
 have h8:(((qi (q6j x)).powersetCard (3*k)).card:ℝ)<=q3 (x:ℝ):=by{
rw[ni,ky];have h1:(da (q6j x) (3*k):ℝ)<=(q6j x:ℝ)^(3*k):=by exact_mod_cast Nat.choose_le_pow (q6j x) (3*k)
have h2:(q6j x:ℝ)<=q3 (q3 (x:ℝ)):=by
 have u1:0<=q3 (q3 (x:ℝ)):=w7 (by linarith)
 linarith [q8b (by omega:16<=x)]
exact h1.trans ((qp (qf _) h2 (3*k)).trans (up x (by omega)))}
 have hu:|∑ n∈q8 x (2*x),vonMangoldt n*(moebius (h-n):ℝ)*(if qhl x h k (h-n) then 1 else 0)|<=(η/2)*(x:ℝ):=by{
rw[hb]
calc _ <=∑ J∈(qi (q6j x)).powersetCard (3*k),
      |∑ n∈q8 x (2*x),vonMangoldt n*(moebius (h-n):ℝ)*q1f x h k J (h-n)|:=
   zv _ _
 _ <=∑ _J∈(qi (q6j x)).powersetCard (3*k),(2*(x:ℝ)/(q3 (x:ℝ))^A_pat):=qc he
 _ = (((qi (q6j x)).powersetCard (3*k)).card:ℝ)*(2*(x:ℝ)/(q3 (x:ℝ))^A_pat):=by rw[qz,w4]
 _ <=q3 (x:ℝ)*(2*(x:ℝ)/(q3 (x:ℝ))^A_pat):=
   q7 h8 (by positivity)
 _ = (2/(q3 (x:ℝ))^(5:ℝ))*(x:ℝ):=by{
have ug:(q3 (x:ℝ))^A_pat=q3 (x:ℝ)*(q3 (x:ℝ))^(5:ℝ):=by{
calc (q3 (x:ℝ))^A_pat=(q3 (x:ℝ))^((1:ℝ)+5):=by congr 1;dsimp[A_pat];norm_num
 _ = (q3 (x:ℝ))^(1:ℝ)*(q3 (x:ℝ))^(5:ℝ):=vh o 1 5
 _ = q3 (x:ℝ)*(q3 (x:ℝ))^(5:ℝ):=by rw[za]}
rw[ug];field_simp [o.ne']}
 _ <=(η/2)*(x:ℝ):=by{
refine q7 ?_ i.le;rw[vy (wx o _)]
have h5:4/η<=(q3 (x:ℝ))^(5:ℝ):=by{
rw[show (5:ℝ)=(5:ℕ) by norm_num,qq]
have vc:4/η<=64/η:=qm (by norm_num) k2.le
have h1:4/η<=q3 (x:ℝ):=by linarith
have h2:q3 (x:ℝ)<=q3 (x:ℝ)^5:=by
 calc q3 (x:ℝ)=q3 (x:ℝ)^1:=(pow_one _).symm
  _ <=q3 (x:ℝ)^5:=gg uv (by norm_num)
linarith}
have h6:=q5 h5 (by linarith:0<=η/2)
have h7:(η/2)*(4/η)=2:=(by field_simp [k2.ne'];ring);linarith}}
 rw[l];exact (lf _ _).trans (by linarith)
private lemma qlk
   {x h u sr:ℕ} {η:ℝ} (hg:0< η) (j2:64<=u) (h0:u<=x)
   (hy:2*u<=sr) (hw:sr<=2*u+1)
   (hv:32/η+16<=q3 (u:ℝ))
   (l:(1/2:ℝ)*q3 (x:ℝ)<=q3 (u:ℝ))
   (hq:0< q3 (x:ℝ))
   (hi:|∑ n∈q8 u (2*u),vonMangoldt n*(moebius (h-n):ℝ)|<=η*(u:ℝ))
   (o:(((q9 1 (2*u)).filter vm).card:ℝ)<=4*((2*u:ℕ):ℝ)/q3 ((2*u:ℕ):ℝ))
   (hj:(16/η)*(q3 (u:ℝ))^(2:ℝ)<=(u:ℝ)^(1/2:ℝ))
   (h7:(16/η)*(q3 ((2*u:ℕ):ℝ))^(2:ℝ)<=((2*u:ℕ):ℝ)^(1/2:ℝ)) :
   |∑ p∈(q8 u sr).filter vm,(moebius (h-p):ℝ)|<=12*η*(x:ℝ)/(2*q3 (x:ℝ)):=by
 have hf:(0:ℝ)<(u:ℝ):=by exact_mod_cast (by omega:0< u)
 have i:0< q3 (u:ℝ):=by linarith [show 0<32/η by positivity]
 have hb:|∑ p∈(q8 u sr).filter vm,(moebius (h-p):ℝ)|<=
     |∑ p∈(q8 u (2*u)).filter vm,(moebius (h-p):ℝ)|+1:=by
   by_cases heq:sr=2*u
   . rw[heq];linarith
   {
have hu:sr=2*u+1:=by omega
rw[hu,show q8 u (2*u+1)=insert (2*u+1) (q8 u (2*u)) by
  ext n;simp only[qr,wz];omega,Finset.filter_insert]
split_ifs
. rw[yv (by simp)]
  have k0:|(moebius (h-(2*u+1)):ℝ)|<=1:=(by exact_mod_cast yh (n:=h-(2*u+1)));exact (lf _ _).trans (by linarith)
. linarith}
 have hm:=qcp (h:=h) (by omega) o
 have ha:=qm hi i.le
 have hl:((Nat.sqrt (2*u)*(fg 2 (2*u)+1):ℕ):ℝ)*q3 ((2*u:ℕ):ℝ)/q3 (u:ℝ)<=η*(u:ℝ)/q3 (u:ℝ):=by{
have z:(0:ℝ)<((2*u:ℕ):ℝ):=by exact_mod_cast (by omega:0<2*u)
have hr:((Nat.sqrt (2*u)*(fg 2 (2*u)+1):ℕ):ℝ)*q3 ((2*u:ℕ):ℝ)<=η*(u:ℝ):=by{
have hd:3*(q3 ((2*u:ℕ):ℝ))*q3 ((2*u:ℕ):ℝ)=(3*η/16)*((16/η)*(q3 ((2*u:ℕ):ℝ))^(2:ℝ)):=by rw[k8];field_simp [hg.ne']
calc _ = (Nat.sqrt (2*u):ℝ)*((fg 2 (2*u)+1:ℕ):ℝ)*q3 ((2*u:ℕ):ℝ):=by push_cast;ring
  _ <=((2*u:ℕ):ℝ)^(1/2:ℝ)*(3*q3 ((2*u:ℕ):ℝ))*q3 ((2*u:ℕ):ℝ):=by{
have h1:=qex (2*u);have h2:=qjx (by omega:4<=2*u);gcongr}
  _ = (3*η/16)*((2*u:ℕ):ℝ)^(1/2:ℝ)*((16/η)*(q3 ((2*u:ℕ):ℝ))^(2:ℝ)):=by rw[w8,hd];ring
  _ <=(3*η/16)*((2*u:ℕ):ℝ)^(1/2:ℝ)*((2*u:ℕ):ℝ)^(1/2:ℝ):=
      q5 h7 (by positivity)
  _ = (3*η/16)*((2*u:ℕ):ℝ):=by rw[w8,<-vh z];norm_num
  _ <=η*(u:ℝ):=by{
have j1:(3*η/16)*((2*u:ℕ):ℝ)=(3/8:ℝ)*(η*(u:ℝ)):=(by push_cast;ring);have k1:0<=η*(u:ℝ):=(by positivity);linarith}}
exact qm hr i.le}
 have h8:8*(u:ℝ)/(q3 (u:ℝ))^2<=(η/2)*(u:ℝ)/q3 (u:ℝ):=by{
rw[gs (xe i) i];have jb:16/η<=32/η:=qm (by norm_num) hg.le
have h1:=q5 (by linarith:16/η<=q3 (u:ℝ)) (by linarith:0<=η/2)
have h2:(η/2)*(16/η)=8:=(by field_simp [hg.ne'];ring);have h3:8<=(η/2)*q3 (u:ℝ):=(by linarith);have h4:=q7 h3 (b9 hf i).le;linarith}
 have h9:(1:ℝ)<=(η/2)*(u:ℝ)/q3 (u:ℝ):=by{
rw[wd i];have jt:1<=q3 (u:ℝ):=by linarith [show 0<32/η by positivity]
have hp:q3 (u:ℝ)<=(q3 (u:ℝ))^(2:ℝ):=by rw[k8];nlinarith
have h3:(16/η)*q3 (u:ℝ)<=(u:ℝ)^(1/2:ℝ):=
  (q5 hp (by positivity)).trans hj
have he:(u:ℝ)^(1/2:ℝ)<=(u:ℝ):=by{
have ht:(u:ℝ)^(1/2:ℝ)<=(u:ℝ)^(1:ℝ):=
  qg (by exact_mod_cast (by omega:1<=u)) (by norm_num)
rwa[za] at ht}
have h4:=q5 (h3.trans he) (by linarith:0<=η/2)
have h5:(η/2)*(16/η)=8:=(by field_simp [hg.ne'];ring);have h6:8*q3 (u:ℝ)<=(η/2)*(u:ℝ):=(by rw[<-w8,h5] at h4;exact h4);linarith}
 have v:(u:ℝ)<=(x:ℝ):=by exact_mod_cast h0
 have hn:η*(u:ℝ)/q3 (u:ℝ)+η*(u:ℝ)/q3 (u:ℝ)+(η/2)*(u:ℝ)/q3 (u:ℝ)+(η/2)*(u:ℝ)/q3 (u:ℝ)=
     3*η*(u:ℝ)/q3 (u:ℝ):=by ring
 calc |∑ p∈(q8 u sr).filter vm,(moebius (h-p):ℝ)|
     <= 3*η*(u:ℝ)/q3 (u:ℝ):=by linarith [hb,hm,ha,hl,h8,h9,hn]
   _ <=3*η*(x:ℝ)/((1/2:ℝ)*q3 (x:ℝ)):=
       div_le_div₀ (by positivity) (q5 v (by positivity)) (by positivity) l
   _ = 12*η*(x:ℝ)/(2*q3 (x:ℝ)):=by ring
private lemma qns (x h R:ℕ) :
  let s:ℕ->ℕ:=fun r=>x/2^r
  (∑ p∈(q9 1 x).filter vm,(moebius (h-p):ℝ))=(∑ p∈(q9 1 (s R)).filter vm,(moebius (h-p):ℝ))+∑ r∈qi R,∑ p∈(q8 (s (r+1)) (s r)).filter vm,(moebius (h-p):ℝ):=by
 intro s
 have o:∀ r,s (r+1)<=s r:=fun r=>by
  dsimp[s];rw[pow_succ,<-ut];exact fp _ _
 have i:∀ m:ℕ,(∑ p∈(q9 1 (s m)).filter vm,(moebius (h-p):ℝ))+∑ r∈qi m,∑ p∈(q8 (s (r+1)) (s r)).filter vm,(moebius (h-p):ℝ)=∑ p∈(q9 1 x).filter vm,(moebius (h-p):ℝ):=fun m=>by{
induction m with
| zero=>simp[s]
| succ m ih=>
 rw[nh,<-p6];have h3:s (m+1)<=s m:=o m
 have l:(∑ p∈(q9 1 (s (m+1))).filter vm,(moebius (h-p):ℝ))+(∑ p∈(q8 (s (m+1)) (s m)).filter vm,(moebius (h-p):ℝ))=∑ p∈(q9 1 (s m)).filter vm,(moebius (h-p):ℝ):=by{
rw[<-x7]
. congr 1;ext p;simp only[bp,q4,qk,qr];constructor
  . rintro (⟨⟨h1,h2⟩,hp⟩ | ⟨⟨h1,h2⟩,hp⟩) <;> exact ⟨⟨by omega,by omega⟩,hp⟩
  {
rintro ⟨⟨h1,h2⟩,hp⟩
by_cases v:p<=s (m+1)
. exact Or.inl ⟨⟨h1,v⟩,hp⟩
. exact Or.inr ⟨⟨by omega,h2⟩,hp⟩}
. rw[wr];intro p z h0;have:=(qk.mp (q4.mp z).1).2;have:=(qr.mp (q4.mp h0).1).1;omega}
 rw[add_right_comm,l];exact ih}
 exact (i R).symm

private lemma qtop_tail {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1) (jb:q7f Θ)
  (R:ℕ) (hR:4<=R) :
  ∃ N0:ℕ,64<=N0/\∀ N:ℕ,N0<=N->
    let Xtop:=N-N/2^R
    (((q8 Xtop (N-1)).filter vm).card:ℝ)<=(8/(2:ℝ)^R)*((N:ℝ)/(2*q3 (N:ℝ))):=by
 obtain ⟨Cap,hCap,hAP⟩:=qbb hΘlo hΘhi jb
 have h1m:0<1-q11 Θ:=by have:=qbn hΘhi;linarith
 obtain ⟨N1,_,hN1⟩:=q54 (4*Cap*(2:ℝ)^R) 2 ((1-q11 Θ)/2) (by positivity) (by linarith)
 obtain ⟨N2,_,hN2⟩:=q54 (4:ℝ) 0 ((1-q11 Θ)/2) (by norm_num) (by linarith)
 refine ⟨max (max 64 (2^(R+2))) (max N1 N2),by omega,fun N hN=>?_⟩
 dsimp only
 set Xtop:ℕ:=N-N/2^R
 have hN64:64<=N:=by omega
 have h2R4:4<=2^R:=by calc 4=2^2:=rfl
   _ <=2^R:=gc (by norm_num) (by omega)
 have hXtop_lo:N/2<=Xtop:=by
   have h1:N/2^R<=N/4:=Nat.div_le_div_left h2R4 (by norm_num)
   omega
 have hXtop_ge2:2<=Xtop:=by omega
 have hXtop_leN:Xtop<=N:=Nat.sub_le N _
 have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have hLpos:0< q3 (N:ℝ):=fb (by exact_mod_cast (by omega:1< N))
 have hlog_half:(1/2:ℝ)*q3 (N:ℝ)<=q3 ((Xtop:ℕ):ℝ):=by
   have h1:(N:ℝ)/2<=(Xtop:ℝ):=by
     have hdiv4:N/2^R<=N/4:=Nat.div_le_div_left h2R4 (by norm_num)
     have hnat:N<=2*Xtop:=by omega
     have hR2:(N:ℝ)<=2*(Xtop:ℝ):=by exact_mod_cast hnat
     linarith
   have h2:=we (by positivity) h1
   rw[l5 hNpos.ne' (by norm_num)] at h2
   have h3:q3 2<=(1/2:ℝ)*q3 (N:ℝ):=by
     have h64:(4:ℝ)<=(N:ℝ):=by exact_mod_cast (by omega:4<=N)
     have hlog4:2*q3 2<=q3 (N:ℝ):=by
       have h2sq:(2:ℝ)^2<=(N:ℝ):=by linarith [h64]
       have hq:=we (by norm_num) h2sq
       rw[bf] at hq;push_cast at hq;linarith
     linarith
   linarith
 have hcard_le:(((q8 Xtop (N-1)).filter vm).card:ℝ)*((1/2:ℝ)*q3 (N:ℝ))<=∑ k∈q8 Xtop N,vonMangoldt k:=by
   have hsum_ge:(((q8 Xtop (N-1)).filter vm).card:ℝ)*((1/2:ℝ)*q3 (N:ℝ))<=∑ p∈(q8 Xtop (N-1)).filter vm,vonMangoldt p:=by
     rw[<-w4,<-qz]
     refine qc fun p hp=>?_
     have hpr:vm p:=(q4.mp hp).2
     have hp_gt:Xtop< p:=(qr.mp (q4.mp hp).1).1
     rw[ArithmeticFunction.vonMangoldt_apply_prime hpr]
     exact hlog_half.trans (we (by exact_mod_cast (by omega:0< Xtop)) (by exact_mod_cast hp_gt.le))
   have hsub:(q8 Xtop (N-1)).filter vm⊆q8 Xtop N:=fun p hp=>by
     have:=qr.mp (q4.mp hp).1;exact qr.mpr ⟨this.1,by omega⟩
   exact hsum_ge.trans (wu hsub fun _ _ _=>yj)
 have hsum_eq:(∑ k∈q8 Xtop N,vonMangoldt k)=(∑ k∈(qi (N+1)).filter (fun k=>k % 1=1 % 1),vonMangoldt k)-(∑ k∈(qi (Xtop+1)).filter (fun k=>k % 1=1 % 1),vonMangoldt k):=by
   have hf1:(qi (N+1)).filter (fun k=>k % 1=1 % 1)=qi (N+1):=by ext k;simp[Nat.mod_one]
   have hf2:(qi (Xtop+1)).filter (fun k=>k % 1=1 % 1)=qi (Xtop+1):=by ext k;simp[Nat.mod_one]
   rw[hf1,hf2]
   have hdiff:q8 Xtop N=qi (N+1) \ qi (Xtop+1):=by ext k;simp only[qr,zg,vv];omega
   rw[hdiff,j8 (io (by omega))]
 have hAP_N:=hAP 1 1 N (by omega) (Nat.coprime_one_right 1) (by omega)
 have hAP_X:=hAP 1 1 Xtop (by omega) (Nat.coprime_one_right 1) hXtop_ge2
 simp only[Nat.totient_one,b8,div_one,zj,wh] at hAP_N hAP_X
 have hpsi_diff:(∑ k∈q8 Xtop N,vonMangoldt k)<=((N-Xtop:ℕ):ℝ)+2*Cap*(N:ℝ)^(q11 Θ)*(q3 (2*(N:ℝ)))^2:=by
   rw[hsum_eq]
   have h1:=(d5.mp hAP_N).2
   have h2:=(d5.mp hAP_X).1
   have hX_pow:(Xtop:ℝ)^(q11 Θ)<=(N:ℝ)^(q11 Θ):=z2 (qf Xtop) (by exact_mod_cast hXtop_leN) (by dsimp[q11];linarith)
   have hX_log:q3 (2*(Xtop:ℝ))<=q3 (2*(N:ℝ)):=we (by positivity) (by
     have hXN:(Xtop:ℝ)<=(N:ℝ):=by exact_mod_cast hXtop_leN
     linarith)
   have hX_log_nn:0<=q3 (2*(Xtop:ℝ)):=w7 (by
     have hX2:(2:ℝ)<=(Xtop:ℝ):=by exact_mod_cast hXtop_ge2
     linarith)
   have hX_err:Cap*(Xtop:ℝ)^(q11 Θ)*(q3 (2*(Xtop:ℝ)))^2<=Cap*(N:ℝ)^(q11 Θ)*(q3 (2*(N:ℝ)))^2:=
     ql (q5 hX_pow hCap.le) (qp hX_log_nn hX_log 2) (z4 _) (by positivity)
   have hsub_cast:((N-Xtop:ℕ):ℝ)=(N:ℝ)-(Xtop:ℝ):=Nat.cast_sub hXtop_leN
   linarith
 have hdiv_le:((N-Xtop:ℕ):ℝ)<=(N:ℝ)/(2:ℝ)^R:=by
   have hnat:N-Xtop=N/2^R:=by dsimp[Xtop];omega
   rw[hnat,wd (by positivity)];exact_mod_cast fq N (2^R)
 have herr_le:2*Cap*(N:ℝ)^(q11 Θ)*(q3 (2*(N:ℝ)))^2<=(N:ℝ)/(2:ℝ)^R:=by
   have hlog2:q3 (2*(N:ℝ))<=2*q3 (N:ℝ):=by
     rw[dv (by norm_num) hNpos.ne']
     have h2:q3 2<=q3 (N:ℝ):=we (by norm_num) (by exact_mod_cast (by omega:2<=N))
     linarith
   have hlog2_nn:0<=q3 (2*(N:ℝ)):=w7 (by linarith [show (2:ℝ)<=(N:ℝ) by exact_mod_cast (by omega:2<=N)])
   have hsq:(q3 (2*(N:ℝ)))^2<=4*(q3 (N:ℝ))^2:=by
     calc (q3 (2*(N:ℝ)))^2<=(2*q3 (N:ℝ))^2:=qp hlog2_nn hlog2 2
      _ = 4*(q3 (N:ℝ))^2:=by ring
   have h4cap:=hN1 N (by omega)
   rw[show (q3 (N:ℝ))^(2:ℝ)=(q3 (N:ℝ))^2 by exact_mod_cast qq (q3 (N:ℝ)) 2] at h4cap
   have hpow4:=hN2 N (by omega);rw[cj,wh] at hpow4
   have hmul:2*Cap*(N:ℝ)^(q11 Θ)*(q3 (2*(N:ℝ)))^2*(2:ℝ)^R<=(N:ℝ):=by
     have hstep1:2*Cap*(N:ℝ)^(q11 Θ)*(q3 (2*(N:ℝ)))^2*(2:ℝ)^R<=2*(4*Cap*(2:ℝ)^R*(q3 (N:ℝ))^2)*(N:ℝ)^(q11 Θ):=by
       have:0<=2*Cap*(N:ℝ)^(q11 Θ)*(2:ℝ)^R:=by positivity
       nlinarith [q5 hsq this]
     have hstep2:2*(4*Cap*(2:ℝ)^R*(q3 (N:ℝ))^2)*(N:ℝ)^(q11 Θ)<=2*(N:ℝ)^((1-q11 Θ)/2)*(N:ℝ)^(q11 Θ):=by
       exact q7 (q5 h4cap (by norm_num)) (by positivity)
     have hstep3:2*(N:ℝ)^((1-q11 Θ)/2)*(N:ℝ)^(q11 Θ)<=(N:ℝ)^((1-q11 Θ)/2)*(N:ℝ)^((1-q11 Θ)/2)*(N:ℝ)^(q11 Θ):=by
       have h2le:(2:ℝ)<=(N:ℝ)^((1-q11 Θ)/2):=by linarith
       exact q7 (q7 h2le (by positivity)) (by positivity)
     have hstep4:(N:ℝ)^((1-q11 Θ)/2)*(N:ℝ)^((1-q11 Θ)/2)*(N:ℝ)^(q11 Θ)=(N:ℝ):=by
       rw[<-vh hNpos,<-vh hNpos,show (1-q11 Θ)/2+(1-q11 Θ)/2+q11 Θ=1 by ring,za]
     linarith
   rw[wd (by positivity)];exact hmul
 have htot:(((q8 Xtop (N-1)).filter vm).card:ℝ)*((1/2:ℝ)*q3 (N:ℝ))<=2*(N:ℝ)/(2:ℝ)^R:=by
   have hsum2:(N:ℝ)/(2:ℝ)^R+(N:ℝ)/(2:ℝ)^R=2*(N:ℝ)/(2:ℝ)^R:=by ring
   linarith [hcard_le,hpsi_diff,hdiv_le,herr_le,hsum2]
 have hpos_hl:(0:ℝ)<(1/2:ℝ)*q3 (N:ℝ):=by positivity
 rw[<-mul_le_mul_iff_left₀ hpos_hl]
 have hrhs:(8/(2:ℝ)^R)*((N:ℝ)/(2*q3 (N:ℝ)))*((1/2:ℝ)*q3 (N:ℝ))=2*(N:ℝ)/(2:ℝ)^R:=by
   field_simp [hLpos.ne'];ring
 rw[hrhs];exact htot

set_option maxHeartbeats 800000 in
lemma mod8_main_theorem_all {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1) (jb:q7f Θ)
  {ε:ℝ} (ab:0< ε) :
  ∃ N₀:ℕ,∀ N:ℕ,N₀<=N->
   |∑ p∈(qi N).filter vm,(moebius (N-p):ℝ)|<=ε*(((qi N).filter vm).card:ℝ):=by
 let l:ℝ:=min ε 1;have ha:0< l:=lt_min ab zero_lt_one;have hv:l<=ε:=la _ _
 let R:ℕ:=fg 2 (⌈128/l⌉₊+2)+4;have vt:4<=R:=by dsimp[R];omega
 have hy:128/l<=(2:ℝ)^R:=by{
  have h1:=ps (by norm_num:1<2) (⌈128/l⌉₊+2)
  have h2:=gc (by norm_num:1<=2) (by dsimp[R];omega:fg 2 (⌈128/l⌉₊+2)+1<=R)
  have h3:(128/l:ℝ)<=((⌈128/l⌉₊+2:ℕ):ℝ):=by push_cast;linarith [Nat.le_ceil (128/l)]
  exact h3.trans (by exact_mod_cast h1.le.trans h2)}
 let Ch:ℕ:=2^(R+3);have w0:1<=Ch:=mx (by norm_num)
 let η:ℝ:=l/(96*(R:ℝ));have vi:0< η:=by positivity
 obtain ⟨hw,_,hp⟩:=qko hΘlo hΘhi jb
 obtain ⟨js,_,w1⟩:=qg2 hΘlo hΘhi jb Ch w0 η vi
 obtain ⟨jt,_,h8⟩:=q54 (16/η) 2 (1/2:ℝ) (by positivity) (by norm_num)
 obtain ⟨Ntop,_,htop⟩:=qtop_tail hΘlo hΘhi jb R vt
 set h7:ℕ:=⌈qb (32/η+16)⌉₊+1 with hu_ceil_def
 set i:ℕ:=max (max hw js) (max jt (max 64 h7)) with hu_min_def
 have hd:hw<=i:=(vk _ _).trans (vk _ _)
 have u3:js<=i:=(vf _ _).trans (vk _ _)
 have ht:jt<=i:=(vk _ _).trans (vf _ _)
 have z:64<=i:=(vk _ _).trans ((vf _ _).trans (vf _ _))
 have h5:h7<=i:=(vf _ _).trans ((vf _ _).trans (vf _ _))
 clear hu_min_def
 set N₀:ℕ:=max (max (2^(R+3)*i) (2^(R+3)*(⌈(16*(R:ℝ))/l⌉₊+16))) (max Ntop 64) with hN0_def
 refine ⟨N₀,fun N hN=>?_⟩
 have oN:2^(R+3)*i<=N:=(vk _ _).trans ((vk _ _).trans hN)
 have hNtop:Ntop<=N:=(vk _ _).trans ((vf _ _).trans hN)
 have hN64:64<=N:=(vf _ _).trans ((vf _ _).trans hN)
 clear hN0_def hN
 set Xtop:ℕ:=N-N/2^R
 have h2R4:4<=2^R:=by calc 4=2^2:=rfl
   _ <=2^R:=gc (by norm_num) (by omega)
 have hXtop_lt:Xtop< N:=by
   have:1<=N/2^R:=Nat.div_pos (by calc 2^R<=2^(R+3)*1:=by rw[wh];exact gc (by norm_num) (by omega)
     _ <=2^(R+3)*i:=ye _ (by omega)
     _ <=N:=oN) (mx (by norm_num))
   omega
 have hXtop_ge_half:N/2<=Xtop:=by
   have:N/2^R<=N/4:=Nat.div_le_div_left h2R4 (by norm_num);omega
 have o:2^(R+2)*i<=Xtop:=by
   have h1:2^(R+2)*i<=N/2:=by
     have:2*(2^(R+2)*i)=2^(R+3)*i:=by rw[pow_succ'];ring
     omega
   omega
 have hu:(0:ℝ)<(Xtop:ℝ):=by
   have:1<=2^(R+2):=mx (by norm_num)
   exact_mod_cast (show 0< Xtop by nlinarith only [o,z,this])
 have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast (by omega:0< N)
 have ho:0< q3 (Xtop:ℝ):=fb (by
   have:1<=2^(R+2):=mx (by norm_num)
   exact_mod_cast (show 1< Xtop by nlinarith only [o,z,this]))
 have hoN:0< q3 (N:ℝ):=fb (by exact_mod_cast (by omega:1< N))
 have hrange_eq:(qi N).filter vm=(q9 1 (N-1)).filter vm:=by
   ext p;simp only[q4,vv,qk];constructor
   . rintro ⟨h1,hp⟩;exact ⟨⟨hp.one_le,by omega⟩,hp⟩
   . rintro ⟨⟨_,h2⟩,hp⟩;exact ⟨by omega,hp⟩
 have j0:(3/4:ℝ)*((N:ℝ)/(2*q3 (N:ℝ)))<=(((qi N).filter vm).card:ℝ):=by
   rw[hrange_eq]
   have h2R:2<=2^(R+3):=by
     have hpow:2^1<=2^(R+3):=Nat.pow_le_pow_right (by norm_num) (by omega)
     omega
   have hNi1:i<=N-1:=by
     have hmul:2*i<=2^(R+3)*i:=Nat.mul_le_mul_right i h2R
     omega
   have hhp:=(hp (N-1) (hd.trans hNi1)).1
   have hN1_pos:(0:ℝ)<((N-1:ℕ):ℝ):=by exact_mod_cast (by omega:0< N-1)
   have hN1_gt1:(1:ℝ)<((N-1:ℕ):ℝ):=by exact_mod_cast (by omega:1< N-1)
   have hlog1_pos:0< q3 ((N-1:ℕ):ℝ):=fb hN1_gt1
   have hlog_le:q3 ((N-1:ℕ):ℝ)<=q3 (N:ℝ):=we hN1_pos (by exact_mod_cast (by omega:N-1<=N))
   have hnum:(3/4:ℝ)*(N:ℝ)<=((N-1:ℕ):ℝ):=by
     have hnat:3*N<=4*(N-1):=by omega
     have hreal:(3:ℝ)*(N:ℝ)<=4*((N-1:ℕ):ℝ):=by exact_mod_cast hnat
     linarith
   have hstep:(3/4:ℝ)*((N:ℝ)/(2*q3 (N:ℝ)))<=((N-1:ℕ):ℝ)/(2*q3 ((N-1:ℕ):ℝ)):=by
     have heq:(3/4:ℝ)*((N:ℝ)/(2*q3 (N:ℝ)))=((3/4:ℝ)*(N:ℝ))/(2*q3 (N:ℝ)):=by ring
     rw[heq]
     exact div_le_div₀ (by positivity) hnum (by positivity) (by linarith)
   exact hstep.trans hhp
 have hXtop_div_log:(Xtop:ℝ)/(2*q3 (Xtop:ℝ))<=2*((N:ℝ)/(2*q3 (N:ℝ))):=by
   have hlog_half:(1/2:ℝ)*q3 (N:ℝ)<=q3 (Xtop:ℝ):=by
     have h1:(N:ℝ)/2<=(Xtop:ℝ):=by
       have hdiv4:N/2^R<=N/4:=Nat.div_le_div_left h2R4 (by norm_num)
       have hnat:N<=2*Xtop:=by omega
       have hR2:(N:ℝ)<=2*(Xtop:ℝ):=by exact_mod_cast hnat
       linarith
     have h2:=we (by positivity) h1
     rw[l5 hNpos.ne' (by norm_num)] at h2
     have h3:q3 2<=(1/2:ℝ)*q3 (N:ℝ):=by
       have hlog4:2*q3 2<=q3 (N:ℝ):=by
         have h64R:(4:ℝ)<=(N:ℝ):=by exact_mod_cast (by omega:4<=N)
         have h2sq:(2:ℝ)^2<=(N:ℝ):=by linarith [h64R]
         have hq:=we (by norm_num) h2sq
         rw[bf] at hq;push_cast at hq;linarith
       linarith
     linarith
   calc (Xtop:ℝ)/(2*q3 (Xtop:ℝ))<=(N:ℝ)/(2*((1/2:ℝ)*q3 (N:ℝ))):=
          div_le_div₀ (by positivity) (by exact_mod_cast hXtop_lt.le) (by positivity) (by linarith)
    _ = 2*((N:ℝ)/(2*q3 (N:ℝ))):=by ring
 have hn:(2:ℝ)^(R+1)<=(Xtop:ℝ)^(1/2:ℝ):=by{
  have vc:2^R<=i:=by{
   have kd:q3 ((2:ℝ)^R)<=32/η+16:=by{
    rw[bf]
    have vw:32/η=3072*(R:ℝ)/l:=by
     dsimp[η];have up:(R:ℝ)≠0:=(by positivity);field_simp [ha.ne',up];ring
    have ji:(0:ℝ)<=(R:ℝ):=qf R;have ug:(R:ℝ)<=3072*(R:ℝ)/l:=(by rw[wd ha];nlinarith only [ha,fx ε 1,ji]);nlinarith only [qhp,vw,ug,ji]}
   have he:(2:ℝ)^R<=qb (32/η+16):=by{
    calc (2:ℝ)^R=qb (q3 ((2:ℝ)^R)):=(cl (by positivity)).symm
     _ <=qb (32/η+16):=w9.mpr kd}
   have hb:2^R<=⌈qb (32/η+16)⌉₊:=by
    have k1:((2^R:ℕ):ℝ)<=((⌈qb (32/η+16)⌉₊:ℕ):ℝ):=(by push_cast;exact he.trans (Nat.le_ceil _));exact kn.mp k1
   have : ⌈qb (32/η+16)⌉₊<=h7:=(by rw[hu_ceil_def];omega);exact (hb.trans this).trans h5}
  have h1:(2:ℝ)^(2*R+2)<=(Xtop:ℝ):=by
   exact_mod_cast (calc 2^(2*R+2)=2^(R+2)*2^R:=by rw[<-pow_add];congr 1;omega
       _ <=2^(R+2)*i:=ye _ vc
       _ <=Xtop:=o)
  calc (2:ℝ)^(R+1)=((2:ℝ)^(2*R+2))^(1/2:ℝ):=by{
   rw[<-qq (2:ℝ) (2*R+2),<-z3 (by norm_num),← qq (2:ℝ) (R+1)]
   congr 1;push_cast;ring}
   _ <=(Xtop:ℝ)^(1/2:ℝ):=z2 (by positivity) h1 (by norm_num)}
 let s:ℕ->ℕ:=fun r=>Xtop/2^r
 have hi:∀ r ≤ R,i<=s r:=fun r hr=>
  (rq (mx (by norm_num))).mpr
   ((ye i (gc (by norm_num) (by omega:r<=R+2))).trans
       (by rw[wy];exact o))
 have hf:∀ r,2*s (r+1)<=s r/\s r<=2*s (r+1)+1:=fun r=>by
  dsimp[s];rw[pow_succ,<-ut];omega
 have v:∀ r ≤ R,(1/2:ℝ)*q3 (Xtop:ℝ)<=q3 ((s r:ℕ):ℝ):=fun r hr=>by{
  have u1:(Xtop:ℝ)/(2:ℝ)^(R+1)<=(s r:ℝ):=by{
   have h1:s R<=s r:=Nat.div_le_div_left (gc (by norm_num) hr) (mx (by norm_num))
   have h2:Xtop<(s R+1)*2^R:=by{
    dsimp[s];have wt:=dp Xtop (2^R);have a4:=Nat.mod_lt Xtop (mx (by norm_num):0<2^R)
    have k2:2^R*(Xtop/2^R)=(Xtop/2^R)*2^R:=wy _ _;linarith}
   have h3:1<=s R:=by have:=hi R zo;omega
   have v3:Xtop<=s r*(2*2^R):=by{
    calc Xtop<=(s R+1)*2^R:=h2.le
     _ <=(2*s R)*2^R:=yw _ (by omega)
     _ <=(2*s r)*2^R:=yw _ (by omega)
     _ = s r*(2*2^R):=by ring}
   rw[vy (by positivity),show (2:ℝ)^(R+1)=2*(2:ℝ)^R by rw[pow_succ']]
   exact_mod_cast v3}
  have a0:=we (by positivity) u1
  rw[l5 hu.ne' (by positivity)] at a0
  have v1:=we (by positivity) hn;rw[xd hu] at v1
  linarith}
 have hsplit_top:(∑ p∈(q9 1 (N-1)).filter vm,(moebius (N-p):ℝ))=(∑ p∈(q9 1 Xtop).filter vm,(moebius (N-p):ℝ))+(∑ p∈(q8 Xtop (N-1)).filter vm,(moebius (N-p):ℝ)):=by
   rw[<-x7]
   . congr 1;ext p;simp only[bp,q4,qk,qr];constructor
     . rintro ⟨⟨h1,h2⟩,hp⟩
       by_cases hpX:p<=Xtop
       . exact Or.inl ⟨⟨h1,hpX⟩,hp⟩
       . exact Or.inr ⟨⟨by omega,h2⟩,hp⟩
     . rintro (⟨⟨h1,h2⟩,hp⟩ | ⟨⟨h1,h2⟩,hp⟩) <;> exact ⟨⟨by omega,by omega⟩,hp⟩
   . rw[wr];intro p z1 h0;have:=(qk.mp (q4.mp z1).1).2;have:=(qr.mp (q4.mp h0).1).1;omega
 have u2:=qns Xtop N R
 have htop_bd:|∑ p∈(q8 Xtop (N-1)).filter vm,(moebius (N-p):ℝ)|<=(l/4)*((N:ℝ)/(2*q3 (N:ℝ))):=by
   calc |∑ p∈(q8 Xtop (N-1)).filter vm,(moebius (N-p):ℝ)|
      <= ∑ p∈(q8 Xtop (N-1)).filter vm,|(moebius (N-p):ℝ)|:=zv _ _
    _ <= ∑ _p∈(q8 Xtop (N-1)).filter vm,(1:ℝ):=qc fun p _=>by exact_mod_cast yh (n:=N-p)
    _ = (((q8 Xtop (N-1)).filter vm).card:ℝ):=by simp
    _ <= (8/(2:ℝ)^R)*((N:ℝ)/(2*q3 (N:ℝ))):=htop N hNtop
    _ <= (l/4)*((N:ℝ)/(2*q3 (N:ℝ))):=by
        refine q7 ?_ (by positivity)
        rw[vy (by positivity)]
        have:=q5 hy (by linarith:0<=l/4)
        have h1:(l/4)*(128/l)=32:=(by field_simp [ha.ne'];ring);linarith
 have j1:|∑ p∈(q9 1 (s R)).filter vm,(moebius (N-p):ℝ)|<=(l/4)*((N:ℝ)/(2*q3 (N:ℝ))):=by{
  have j2:=hi R zo
  have ja:(s R:ℝ)<=(Xtop:ℝ)/(2:ℝ)^R:=by dsimp[s];rw[wd (by positivity)];exact_mod_cast fq Xtop (2^R)
  calc |∑ p∈(q9 1 (s R)).filter vm,(moebius (N-p):ℝ)|
       <= ∑ p∈(q9 1 (s R)).filter vm,|(moebius (N-p):ℝ)|:=zv _ _
   _ <=∑ _p∈(q9 1 (s R)).filter vm,(1:ℝ):=qc fun p _=>by exact_mod_cast yh (n:=N-p)
   _ = (((q9 1 (s R)).filter vm).card:ℝ):=by simp
   _ <=4*(s R:ℝ)/q3 ((s R:ℕ):ℝ):=(hp (s R) (hd.trans j2)).2
   _ <=4*((Xtop:ℝ)/(2:ℝ)^R)/((1/2:ℝ)*q3 (Xtop:ℝ)):=
        div_le_div₀ (by positivity) (q5 ja (by norm_num)) (by positivity) (v R zo)
   _ = (16/(2:ℝ)^R)*((Xtop:ℝ)/(2*q3 (Xtop:ℝ))):=by ring
   _ <= (16/(2:ℝ)^R)*(2*((N:ℝ)/(2*q3 (N:ℝ)))):=q5 hXtop_div_log (by positivity)
   _ = (32/(2:ℝ)^R)*((N:ℝ)/(2*q3 (N:ℝ))):=by ring
   _ <=(l/4)*((N:ℝ)/(2*q3 (N:ℝ))):=by{
      refine q7 ?_ (by positivity)
      rw[vy (by positivity)]
      have:=q5 hy (by linarith:0<=l/4)
      have h1:(l/4)*(128/l)=32:=(by field_simp [ha.ne'];ring);linarith}}
 have hj:∀ r∈qi R,
   |∑ p∈(q8 (s (r+1)) (s r)).filter vm,(moebius (N-p):ℝ)|<=(l/(4*(R:ℝ)))*((N:ℝ)/(2*q3 (N:ℝ))):=by
  intro r hr;have bi:r< R:=vv.mp hr;let u:=s (r+1);have h6:i<=u:=hi (r+1) (by omega)
  have va:64<=u:=z.trans h6;have vu:(0:ℝ)<(u:ℝ):=by exact_mod_cast (show 0< u by omega)
  have hz:32/η+16<=q3 (u:ℝ):=by{
   have k0:⌈qb (32/η+16)⌉₊<=u:=by
    have h0:⌈qb (32/η+16)⌉₊<=h7:=(by rw[hu_ceil_def];omega);exact (h0.trans h5).trans h6
   have h1:qb (32/η+16)<=(u:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast k0)
   calc 32/η+16=q3 (qb (32/η+16)):=(cm _).symm
    _ <=q3 (u:ℝ):=we (z1 _) h1}
  have uf:0< q3 (u:ℝ):=by linarith [show 0<32/η by positivity]
  have h2u_lt_N:2*u< N:=by
    have h1:2*u<=s r:=(hf r).1
    have h2:s r<=Xtop:=fp Xtop (2^r)
    omega
  have hg:N<=Ch*u:=by{
   have h1:Xtop<(u+1)*2^(r+1):=by{
    dsimp[u,s];have wt:=dp Xtop (2^(r+1));have a4:=Nat.mod_lt Xtop (mx (by norm_num):0<2^(r+1))
    have k2:2^(r+1)*(Xtop/2^(r+1))=(Xtop/2^(r+1))*2^(r+1):=wy _ _;linarith}
   have h2:1<=u:=(by omega);have h4:=gc (by norm_num:1<=2) (by omega:r+1<=R)
   calc N<=2*Xtop+1:=by omega
    _ <=2*((u+1)*2^(r+1)):=by omega
    _ <=2*((2*u)*2^(r+1)):=ye 2 (yw _ (by omega))
    _ = 4*u*2^(r+1):=by ring
    _ <=4*u*2^R:=ye _ h4
    _ <=8*u*2^R:=by nlinarith
    _ = Ch*u:=by dsimp[Ch];ring}
  have h9:u<=2*u:=by omega
  have uv:=qlk vi va (fp Xtop (2^(r+1)))
   (hf r).1 (hf r).2 hz (v (r+1) (by omega)) ho
   (w1 u N (u3.trans h6) h2u_lt_N hg)
   (hp (2*u) ((hd.trans h6).trans h9)).2
   (h8 u (ht.trans h6))
   (h8 (2*u) ((ht.trans h6).trans h9))
  calc |∑ p∈(q8 (s (r+1)) (s r)).filter vm,(moebius (N-p):ℝ)|
     <= 12*η*(Xtop:ℝ)/(2*q3 (Xtop:ℝ)):=uv
   _ = (12*η)*((Xtop:ℝ)/(2*q3 (Xtop:ℝ))):=by ring
   _ <= (12*η)*(2*((N:ℝ)/(2*q3 (N:ℝ)))):=q5 hXtop_div_log (by positivity)
   _ = (l/(4*(R:ℝ)))*((N:ℝ)/(2*q3 (N:ℝ))):=by dsimp[η];ring
 have hq:|∑ r∈qi R,∑ p∈(q8 (s (r+1)) (s r)).filter vm,(moebius (N-p):ℝ)|<=(l/4)*((N:ℝ)/(2*q3 (N:ℝ))):=by{
  calc _ <=∑ r∈qi R,|∑ p∈(q8 (s (r+1)) (s r)).filter vm,(moebius (N-p):ℝ)|:=zv _ _
   _ <=∑ _r∈qi R,((l/(4*(R:ℝ)))*((N:ℝ)/(2*q3 (N:ℝ)))):=qc hj
   _ = (l/4)*((N:ℝ)/(2*q3 (N:ℝ))):=by{
      rw[qz,ky,w4];have w2:(R:ℝ)≠0:=(by positivity);field_simp [w2]}}
 conv_lhs => rw[hrange_eq,hsplit_top,u2]
 calc |(∑ p∈(q9 1 (s R)).filter vm,(moebius (N-p):ℝ)+∑ r∈qi R,∑ p∈(q8 (s (r+1)) (s r)).filter vm,(moebius (N-p):ℝ))+∑ p∈(q8 Xtop (N-1)).filter vm,(moebius (N-p):ℝ)|
    <= |∑ p∈(q9 1 (s R)).filter vm,(moebius (N-p):ℝ)+∑ r∈qi R,∑ p∈(q8 (s (r+1)) (s r)).filter vm,(moebius (N-p):ℝ)|+|∑ p∈(q8 Xtop (N-1)).filter vm,(moebius (N-p):ℝ)|:=lf _ _
  _ <= (|∑ p∈(q9 1 (s R)).filter vm,(moebius (N-p):ℝ)|+|∑ r∈qi R,∑ p∈(q8 (s (r+1)) (s r)).filter vm,(moebius (N-p):ℝ)|)+|∑ p∈(q8 Xtop (N-1)).filter vm,(moebius (N-p):ℝ)|:=zb (lf _ _) zo
  _ <= (3*l/4)*((N:ℝ)/(2*q3 (N:ℝ))):=by linarith [j1,hq,htop_bd]
  _ <= l*(((qi N).filter vm).card:ℝ):=by
      have h1:=mul_le_mul_of_nonneg_left j0 ha.le
      have heq:(3*l/4)*((N:ℝ)/(2*q3 (N:ℝ)))=l*((3/4:ℝ)*((N:ℝ)/(2*q3 (N:ℝ)))):=by ring
      linarith
  _ <= ε*(((qi N).filter vm).card:ℝ):=mul_le_mul_of_nonneg_right hv (qf _)

end
end KcMoebiusAllN

theorem Conjectures.Goldbach.KcRadicalMoebiusOnPrimes : (by
  classical
  exact
    let rad : ℕ → ℝ := fun N => ((N.primeFactors.prod id : ℕ) : ℝ)
    ∀ As : ℝ, 1 ≤ As → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      rad N ≤ (Real.log (N : ℝ)) ^ As →
      |∑ p ∈ (Finset.range N).filter Nat.Prime, ((ArithmeticFunction.moebius (N - p) : ℤ) : ℝ)| ≤
        ε * (Nat.primeCounting' N : ℝ)) := by
  classical
  have hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := by
    intro Q _ χ z _ hpos hlt hzero
    exact (New.zeros_on_line New.grh Q χ z hpos hlt hzero).le
  intro rad As _ ε hε
  obtain ⟨N₀, hN₀⟩ := KcMoebiusAllN.mod8_main_theorem_all (by norm_num) (by norm_num) hGRH hε
  refine ⟨max N₀ 3, le_max_right _ _, fun N hN _ => ?_⟩
  have hbound := hN₀ N ((le_max_left _ _).trans hN)
  have hpc : (Nat.primeCounting' N : ℝ) = (((qi N).filter vm).card : ℝ) := by
    calc (Nat.primeCounting' N : ℝ)
        = (((Finset.range N).filter Nat.Prime).card : ℝ) := by
            rw [Nat.primeCounting', Nat.count_eq_card_filter_range]
      _ = (((qi N).filter vm).card : ℝ) :=
            congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext p; simp only [Finset.mem_filter, q4])
  have hsum : (∑ p ∈ (Finset.range N).filter Nat.Prime, ((ArithmeticFunction.moebius (N - p) : ℤ) : ℝ)) =
      ∑ p ∈ (qi N).filter vm, (ArithmeticFunction.moebius (N - p) : ℝ) :=
    Finset.sum_congr (by ext p; simp only [Finset.mem_filter, q4]) (fun _ _ => rfl)
  rw [hsum, hpc]
  exact hbound

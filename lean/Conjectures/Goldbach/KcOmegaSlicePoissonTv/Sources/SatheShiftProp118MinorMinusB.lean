import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftProp118MinorMinusA

-- Source: KcOmegaSatheShift.Prop118MinorMinusB by whyself.
section
section Prop118MinorMinusBSec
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

noncomputable section
namespace KcSatheShift.MinorMinus
open scoped Real Classical FourierTransform
open Complex MeasureTheory Filter Topology
open GoldbachQuasiRh GoldbachTypeI GoldbachVaughan GoldbachMod8a
open GoldbachVaughanComp GoldbachQuasiRhComp GoldbachMod8aComp GoldbachMod8bComp

private lemma qoj (i:Mod8bDynCfg) {Ch:ℕ}
  {δ0 C_alpha C_beta A_pos C_exp E0 c_crude C_rem C_br lamMin:ℝ}
  (h0:Mod8bSec6Asym i.k Ch δ0 C_alpha C_beta A_pos C_exp E0 i.A0 c_crude C_rem C_br i.b.C_hat i.L)
  (h5:0<=C_beta) (he:0<=i.A0)
  (h9:(i.J_aux+1:ℝ)<=2*i.L^(1/10:ℝ))
  (hb:(1/4:ℝ)*qb (5*i.L^(1/10:ℝ))<=i.Y)
  (v:(1/2:ℝ)*i.L^(1/10:ℝ)<=lamMin) :
  let sup_f:ℝ:=max C_alpha 1*i.L^C_beta
  270*(2*(((i.J_aux+1)^i.k:ℕ):ℝ)*(⌊i.Y^(1/5:ℝ)⌋₊:ℝ)*i.Y^(-(7/10:ℝ))+(2^i.k:ℝ)*200*(((i.J_aux+1)^i.k:ℕ):ℝ)^2*qb (-(5/28:ℝ)*lamMin))<=(1/8:ℝ)*i.L^(-A_pos-1)/(2*sup_f^2*(1+88*i.L^i.A0*(i.L^i.A0)^2)+1):=by
 intro sup_f;have hL64:64<=i.L:=h0.hL64;have ha:1<=i.L:=by linarith only [hL64]
 have l:0< i.L:=by linarith only [hL64]
 have hf:(((i.J_aux+1)^i.k:ℕ):ℝ)<=(2:ℝ)^i.k*i.L^((i.k:ℝ)/10):=by{
push_cast
calc ((i.J_aux:ℝ)+1)^i.k<=(2*i.L^(1/10:ℝ))^i.k:=qp (by positivity) h9 _
 _ = (2:ℝ)^i.k*(i.L^(1/10:ℝ))^i.k:=b6 _ _ _
 _ = (2:ℝ)^i.k*i.L^((i.k:ℝ)/10):=by rw[<-qq (i.L^(1/10:ℝ)),<-z3 l.le];congr 2;ring}
 have hg:(((i.J_aux+1)^i.k:ℕ):ℝ)^2<=(4:ℝ)^i.k*i.L^((i.k:ℝ)/5):=by{
calc (((i.J_aux+1)^i.k:ℕ):ℝ)^2
     <= ((2:ℝ)^i.k*i.L^((i.k:ℝ)/10))^2:=qp (qf _) hf 2
 _ = ((2:ℝ)^2)^i.k*(i.L^((i.k:ℝ)/10))^2:=by rw[b6,<-pow_mul,wy i.k 2,pow_mul]
 _ = (4:ℝ)^i.k*i.L^((i.k:ℝ)/5):=by{
rw[show (2:ℝ)^2=4 by norm_num,<-qq (i.L^((i.k:ℝ)/10)) 2,
 ← z3 l.le,show ((i.k:ℝ)/10)*((2:ℕ):ℝ)=(i.k:ℝ)/5 by push_cast;ring]}}
 have h2:(((i.J_aux+1)^i.k:ℕ):ℝ)<=(2:ℝ)^i.k*i.L^((i.k:ℝ)/5):=
  hf.trans (q5 (qg ha (by linarith only [qf (α:=ℝ) i.k])) (by positivity))
 have h3:(⌊i.Y^(1/5:ℝ)⌋₊:ℝ)*i.Y^(-(7/10:ℝ))<=2*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=by{
have h8:(⌊i.Y^(1/5:ℝ)⌋₊:ℝ)*i.Y^(-(7/10:ℝ))<=i.Y^(-(1/2:ℝ)):=by
 calc _ <=i.Y^(1/5:ℝ)*i.Y^(-(7/10:ℝ)):=
       q7 (zu (by have:=i.Y_pos;positivity)) (by have:=i.Y_pos;positivity)
     _ = i.Y^(-(1/2:ℝ)):=by rw[<-vh i.Y_pos];congr 1;norm_num
have hl:i.Y^(-(1/2:ℝ))<=2*qb (-(5/2:ℝ)*i.L^(1/10:ℝ)):=by{
calc i.Y^(-(1/2:ℝ))
     <= ((1/4:ℝ)*qb (5*i.L^(1/10:ℝ)))^(-(1/2:ℝ)):=
      cw (by positivity) hb (by norm_num)
    _ = (1/4:ℝ)^(-(1/2:ℝ))*(qb (5*i.L^(1/10:ℝ)))^(-(1/2:ℝ)):=
      Real.mul_rpow (by norm_num) (z1 _).le
    _ = 2*qb (-(5/2:ℝ)*i.L^(1/10:ℝ)):=by{
rw[show (1/4:ℝ)^(-(1/2:ℝ))=2 by
 rw[de,Real.inv_rpow (by norm_num),z8 (by norm_num),inv_inv,
  show (4:ℝ)=2^(2:ℕ) by norm_num,<-qq,<-z3 (by norm_num)];norm_num,
 ← rz];congr 2;ring}}
exact h8.trans (hl.trans (q5
 (w9.mpr (by nlinarith only [vg l.le (1/10:ℝ)])) (by norm_num)))}
 have z:qb (-(5/28:ℝ)*lamMin)<=qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=
  w9.mpr (by nlinarith only [v,vg l.le (1/10:ℝ)])
 have h4:270*(2*(((i.J_aux+1)^i.k:ℕ):ℝ)*(⌊i.Y^(1/5:ℝ)⌋₊:ℝ)*i.Y^(-(7/10:ℝ))+(2^i.k:ℝ)*200*(((i.J_aux+1)^i.k:ℕ):ℝ)^2*qb (-(5/28:ℝ)*lamMin))<=270*(4*(2:ℝ)^i.k+200*(8:ℝ)^i.k)*i.L^((i.k:ℝ)/5)*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=by{
have hm:2*(((i.J_aux+1)^i.k:ℕ):ℝ)*(⌊i.Y^(1/5:ℝ)⌋₊:ℝ)*i.Y^(-(7/10:ℝ))<=4*(2:ℝ)^i.k*i.L^((i.k:ℝ)/5)*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=by
 calc _ = 2*(((i.J_aux+1)^i.k:ℕ):ℝ)*((⌊i.Y^(1/5:ℝ)⌋₊:ℝ)*i.Y^(-(7/10:ℝ))):=by ring
     _ <=2*((2:ℝ)^i.k*i.L^((i.k:ℝ)/5))*(2*qb (-(1/12:ℝ)*i.L^(1/10:ℝ))):=
       ql (q5 h2 (by norm_num)) h3 (by have:=i.Y_pos;positivity) (by positivity)
     _ = _:=by ring
have hn:(2^i.k:ℝ)*200*(((i.J_aux+1)^i.k:ℕ):ℝ)^2*qb (-(5/28:ℝ)*lamMin)<=200*(8:ℝ)^i.k*i.L^((i.k:ℝ)/5)*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=by
 calc _ <=(2:ℝ)^i.k*200*((4:ℝ)^i.k*i.L^((i.k:ℝ)/5))*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=
       ql (q5 hg (by positivity)) z (by positivity) (by positivity)
     _ = 200*((2:ℝ)^i.k*(4:ℝ)^i.k)*i.L^((i.k:ℝ)/5)*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=by ring
     _ = 200*(8:ℝ)^i.k*i.L^((i.k:ℝ)/5)*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=by rw[<-b6];norm_num
linarith only [hm,hn]}
 have h1:2*sup_f^2*(1+88*i.L^i.A0*(i.L^i.A0)^2)+1<=(178*(max C_alpha 1)^2+1)*i.L^(2*C_beta+3*i.A0):=by{
have hi:i.L^i.A0*(i.L^i.A0)^2=i.L^(3*i.A0):=by
 rw[show i.L^i.A0*(i.L^i.A0)^2=(i.L^i.A0)^(3:ℕ) by ring,
     ← qq,<-z3 l.le];congr 1;push_cast;ring
have hd:sup_f^2=(max C_alpha 1)^2*i.L^(2*C_beta):=by dsimp[sup_f];rw[b6,<-qq (i.L^C_beta) 2,<-z3 l.le];congr 2;push_cast;ring
have h7:1<=i.L^(2*C_beta+3*i.A0):=y9 ha (by linarith only [h5,he])
have h6:1<=i.L^(3*i.A0):=y9 ha (by linarith only [he])
rw[hd,w8 88,hi]
have h8:2*((max C_alpha 1)^2*i.L^(2*C_beta))*(1+88*i.L^(3*i.A0))<=178*(max C_alpha 1)^2*i.L^(2*C_beta+3*i.A0):=by
 calc _ <=2*((max C_alpha 1)^2*i.L^(2*C_beta))*(89*i.L^(3*i.A0)):=
       q5 (by linarith only [h6]) (by positivity)
     _ = 178*(max C_alpha 1)^2*(i.L^(2*C_beta)*i.L^(3*i.A0)):=by ring
     _ = 178*(max C_alpha 1)^2*i.L^(2*C_beta+3*i.A0):=by rw[<-vh l]
linarith only [h8,h7]}
 have o:0<2*sup_f^2*(1+88*i.L^i.A0*(i.L^i.A0)^2)+1:=by positivity
 rw[wd o]
 calc _ <=(270*(4*(2:ℝ)^i.k+200*(8:ℝ)^i.k)*i.L^((i.k:ℝ)/5)*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)))*((178*(max C_alpha 1)^2+1)*i.L^(2*C_beta+3*i.A0)):=
       ql h4 h1 o.le (by positivity)
  _ = (1/8:ℝ)*i.L^(-A_pos-1)*((8*270*(4*(2:ℝ)^i.k+200*(8:ℝ)^i.k)*(178*(max C_alpha 1)^2+1)*i.L^((i.k:ℝ)/5+2*C_beta+3*i.A0+A_pos+1))*qb (-(1/12:ℝ)*i.L^(1/10:ℝ))):=by{
have hj:i.L^(-A_pos-1)*i.L^((i.k:ℝ)/5+2*C_beta+3*i.A0+A_pos+1)=i.L^((i.k:ℝ)/5)*i.L^(2*C_beta+3*i.A0):=by rw[<-vh l,<-vh l];congr 1;ring
calc _ = 270*(4*(2:ℝ)^i.k+200*(8:ℝ)^i.k)*(178*(max C_alpha 1)^2+1)*(i.L^((i.k:ℝ)/5)*i.L^(2*C_beta+3*i.A0))*
      qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=by ring
 _ = _:=by rw[<-hj];ring}
  _ <=(1/8:ℝ)*i.L^(-A_pos-1)*1:=by{
refine q5 ?_ (by positivity)
calc _ <=qb ((1/12:ℝ)*i.L^(1/10:ℝ))*qb (-(1/12:ℝ)*i.L^(1/10:ℝ)):=q7 h0.hBad_le (z1 _).le
 _ = 1:=by rw[<-bx];simp}
  _ = (1/8:ℝ)*i.L^(-A_pos-1):=wh _
private lemma qkw (l:Mod8bDynCfg) (G:Mod8bGrid) (lam:Fin l.k->ℝ)
  {Ch M0:ℕ} {δ0 C_alpha C_beta A_pos C_exp E0 c_crude C_rem C_br pMin lamMin:ℝ}
  (v:Mod8bSec6Asym l.k Ch δ0 C_alpha C_beta A_pos C_exp E0 l.A0 c_crude C_rem C_br l.b.C_hat l.L)
  (hE0:0<=E0) (uf:0<=l.A0) (hl:l.A0=E0+7)
  (k1:1<=l.L^l.A0) (k2:1<=l.Y) (hY_big:4*(l.L^l.A0)^5<=l.Y)
  (js:(1/4:ℝ)*qb (5*l.L^(1/10:ℝ))<=l.Y)
  (ji:l.Y<=qb (2*(l.k:ℝ)*l.L^(1/5:ℝ)))
  (hi:1<=M0) (hM0_le:(M0:ℝ)<=l.L^(2/5:ℝ))
  (j1:l.L^(1/10:ℝ)<=(l.J_aux+1:ℝ))
  (h0:qb ((1/2:ℝ)*l.L^(1/10:ℝ))<=pMin)
  (hb:∀ (i:Fin l.k) (p:q01 l.P i),pMin<=(p.1:ℝ))
  (jb:∀ i:Fin l.k,(1/8:ℝ)<=l.P.V i)
  (ja:∀ i:Fin l.k,l.P.V i<=3)
  (h8:∀ (i:Fin l.k) (p:q01 l.P i),qb (lam i)<=(p.1:ℝ))
  (h5:∀ i,lamMin<=lam i) (h6:(1/2:ℝ)*l.L^(1/10:ℝ)<=lamMin) :
  (∀ Q:G.Cell,q0x (jz l.P (ju l)) (q7w l G Q lam (M0:=M0)) (l.L^(-(E0+5))/3))/\
  (∀ Q:G.Cell,q0x (jz l.P (ju l)) (q7e l G Q lam (M0:=M0)) (l.L^(-(E0+5))/3))/\
  (∀ Q:G.Cell,q0x (jz l.P (ju l)) (q7d l G Q lam (M0:=M0)) (l.L^(-(E0+5))/3)):=by
 have hL64:64<=l.L:=v.hL64;have j2:1<=l.L:=by linarith only [hL64]
 have o:0< l.L:=by linarith only [hL64]
 have h9:0< pMin:=y6 (z1 _) h0;have hu:max (M0:ℝ) 1=(M0:ℝ):=ul (by exact_mod_cast hi)
 have hg:(l.L^l.A0)^3=l.L^(3*l.A0):=by rw[<-qq,<-z3 o.le];congr 1;push_cast;ring
 have ha:1<=l.L^(3*l.A0):=y9 j2 (by linarith only [uf])
 have hr:(3*((10:ℝ)^(18:ℕ)))*(8:ℝ)^l.k*l.b.C_hat*(1+q3 (l.Y+1))/l.L^l.A0<=l.L^(-(E0+5))/6:=by{
have jt:1+q3 (l.Y+1)<=l.L:=by{
have ug:l.Y+1<=qb (2+2*(l.k:ℝ)*l.L^(1/5:ℝ)):=by
 have u3:(2:ℝ)<=qb 2:=by linarith only [dg (2:ℝ)]
 calc l.Y+1<=2*l.Y:=by linarith only [k2]
     _ <=qb 2*qb (2*(l.k:ℝ)*l.L^(1/5:ℝ)):=ql u3 ji l.Y_pos.le (by positivity)
     _ = qb (2+2*(l.k:ℝ)*l.L^(1/5:ℝ)):=(bx _ _).symm
have kd:=we (by linarith only [k2]) ug
rw[cm] at kd;linarith only [kd,v.hY_log,hL64]}
have k0:l.L^(-(E0+5))*l.L^l.A0=l.L^(2:ℝ):=by rw[<-vh o,hl];congr 1;ring
rw[gs (by positivity) (by norm_num),k0]
calc (3*((10:ℝ)^(18:ℕ)))*(8:ℝ)^l.k*l.b.C_hat*(1+q3 (l.Y+1))*6
  <= 18*((10:ℝ)^(18:ℕ))*(8:ℝ)^l.k*l.b.C_hat*l.L^(1:ℝ):=by{
rw[za];have up:0<=18*((10:ℝ)^(18:ℕ))*(8:ℝ)^l.k*l.b.C_hat:=(by have:=l.b.hC_hat;positivity);have u1:=q5 jt up;linarith only [u1]}
 _ <=l.L^(2:ℝ):=v.hU1}
 have ht:(l.k:ℝ)*(8/pMin)*(17+1496*(l.L^l.A0)^3)<=l.L^(-(E0+5))/6:=by{
rw[hg,wd (by norm_num),z8 o.le,<-de,
 wd (wx o _)]
have hv:1/pMin<=qb (-((1/2:ℝ)*l.L^(1/10:ℝ))):=by
 rw[s7,<-de];exact gh (z1 _) h0
have h1:l.L^(3*l.A0)*l.L^(E0+5)=l.L^(3*l.A0+E0+5):=
 by rw[<-vh o];congr 1;ring
calc (l.k:ℝ)*(8/pMin)*(17+1496*l.L^(3*l.A0))*6*l.L^(E0+5)
  <= (l.k:ℝ)*(8*(1/pMin))*(1513*l.L^(3*l.A0))*6*l.L^(E0+5):=by{
rw[pw]
refine q7 (q7
 (q5 (by linarith only [ha]) (by positivity)) (by norm_num)) (by positivity)}
 _ = (6*(l.k:ℝ)*8*1513*l.L^(3*l.A0+E0+5))*(1/pMin):=by rw[<-h1];ring
 _ <=qb ((1/2:ℝ)*l.L^(1/10:ℝ))*qb (-((1/2:ℝ)*l.L^(1/10:ℝ))):=
      ql v.hU2 hv (by positivity) (by positivity)
 _ = 1:=by rw[<-bx];simp}
 have h2:((2:ℝ)^(2*l.k))^2=(16:ℝ)^l.k:=by rw[<-pow_mul,wy (2*l.k) 2,<-w8,pow_mul];norm_num
 have h4:(l.L^(-(E0+5)))^2=l.L^(-(2*(E0+5))):=by rw[<-qq (l.L^(-(E0+5))) 2,<-z3 o.le];congr 1;push_cast;ring
 have hf:(8*max (M0:ℝ) 1)^l.k<=(8:ℝ)^l.k*l.L^((2/5:ℝ)*(l.k:ℝ)):=by{
rw[hu,b6];refine q5 ?_ (by positivity)
calc (M0:ℝ)^l.k<=(l.L^(2/5:ℝ))^l.k:=qp (qf _) hM0_le _
 _ = l.L^((2/5:ℝ)*(l.k:ℝ)):=by rw[<-qq,<-z3 o.le]}
 have hq:(24:ℝ)^l.k*(17*(8:ℝ)^l.k*(M0:ℝ)/((l.J_aux+1:ℝ)^l.k)+17*(8*max (M0:ℝ) 1)^l.k*qb (-lamMin/4))<=min 1 ((l.L^(-(E0+5))/(3*(2:ℝ)^(2*l.k)))^2/((24:ℝ)^l.k*17)):=by{
set T_R:ℝ:=(l.L^(-(E0+5))/(3*(2:ℝ)^(2*l.k)))^2/((24:ℝ)^l.k*17);have z:T_R=l.L^(-(2*(E0+5)))/(9*(16:ℝ)^l.k*(24:ℝ)^l.k*17):=by dsimp[T_R];rw[ev,b6,h2,h4,div_div];norm_num;ring
have h3:T_R<=1:=by{
rw[z,gm (by positivity)]
have he:l.L^(-(2*(E0+5)))<=1:=gf j2 (by linarith only [hE0])
have hy:(1:ℝ)<=(16:ℝ)^l.k:=gi (by norm_num)
have hz:(1:ℝ)<=(24:ℝ)^l.k:=gi (by norm_num)
nlinarith only [he,hy,hz]}
have hm:l.L^((l.k:ℝ)/10)<=(l.J_aux+1:ℝ)^l.k:=by
 calc l.L^((l.k:ℝ)/10)=(l.L^(1/10:ℝ))^l.k:=by{
rw[<-qq,<-z3 o.le];congr 1;ring}
  _ <=(l.J_aux+1:ℝ)^l.k:=qp (by positivity) j1 _
have ho:(24:ℝ)^l.k*(17*(8:ℝ)^l.k*(M0:ℝ)/((l.J_aux+1:ℝ)^l.k))<=T_R/2:=by{
rw[z,div_div,<-fe,gs (by positivity) (by positivity)]
have h1:l.L^(2/5:ℝ)*l.L^(2*(E0+5))=l.L^(2/5+2*(E0+5)):=
 by rw[<-vh o]
calc (24:ℝ)^l.k*(17*(8:ℝ)^l.k*(M0:ℝ))*(9*(16:ℝ)^l.k*(24:ℝ)^l.k*17*2)
     <= (24:ℝ)^l.k*(17*(8:ℝ)^l.k*l.L^(2/5:ℝ))*(9*(16:ℝ)^l.k*(24:ℝ)^l.k*17*2):=
      q7 (q5 (q5 hM0_le (by positivity)) (by positivity)) (by positivity)
 _ = l.L^(-(2*(E0+5)))*((2*9*(16:ℝ)^l.k*(24:ℝ)^l.k*17*(24:ℝ)^l.k*17*(8:ℝ)^l.k)*l.L^(2/5+2*(E0+5))):=by rw[<-h1,z8 o.le];field_simp [(wx o _).ne']
 _ <=l.L^(-(2*(E0+5)))*l.L^((l.k:ℝ)/10):=
       q5 v.hR1a (by positivity)
 _ <=l.L^(-(2*(E0+5)))*(l.J_aux+1:ℝ)^l.k:=
       q5 hm (by positivity)}
have hp:(24:ℝ)^l.k*(17*(8*max (M0:ℝ) 1)^l.k*qb (-lamMin/4))<=T_R/2:=by{
rw[z,div_div,wd (by positivity)]
have hj:qb (-lamMin/4)<=qb (-((1/8:ℝ)*l.L^(1/10:ℝ))):=
 w9.mpr (by linarith only [h6])
have h1:l.L^((2/5:ℝ)*(l.k:ℝ))*l.L^(2*(E0+5))=
     l.L^((2/5:ℝ)*(l.k:ℝ)+2*(E0+5)):=by rw[<-vh o]
calc (24:ℝ)^l.k*(17*(8*max (M0:ℝ) 1)^l.k*qb (-lamMin/4))*(9*(16:ℝ)^l.k*(24:ℝ)^l.k*17*2)
     <= (24:ℝ)^l.k*(17*((8:ℝ)^l.k*l.L^((2/5:ℝ)*(l.k:ℝ)))*qb (-((1/8:ℝ)*l.L^(1/10:ℝ))))*(9*(16:ℝ)^l.k*(24:ℝ)^l.k*17*2):=q7 (q5
       (ql (q5 hf (by norm_num)) hj (z1 _).le (by positivity))
       (by positivity)) (by positivity)
 _ = l.L^(-(2*(E0+5)))*(((2*9*(16:ℝ)^l.k*(24:ℝ)^l.k*17*(24:ℝ)^l.k*17*(8:ℝ)^l.k)*l.L^((2/5:ℝ)*(l.k:ℝ)+2*(E0+5)))*qb (-((1/8:ℝ)*l.L^(1/10:ℝ)))):=by rw[<-h1,z8 o.le];field_simp [(wx o _).ne']
 _ <=l.L^(-(2*(E0+5)))*(qb ((1/8:ℝ)*l.L^(1/10:ℝ))*qb (-((1/8:ℝ)*l.L^(1/10:ℝ)))):=
      q5 (q7 v.hR1b (z1 _).le) (by positivity)
 _ = l.L^(-(2*(E0+5))):=by rw[<-bx];simp}
have h7:(24:ℝ)^l.k*(17*(8:ℝ)^l.k*(M0:ℝ)/((l.J_aux+1:ℝ)^l.k)+17*(8*max (M0:ℝ) 1)^l.k*qb (-lamMin/4))<=T_R:=by rw[sb];linarith only [ho,hp]
exact tx (h7.trans h3) h7}
 have hn:(24:ℝ)^l.k*69696*(l.L^l.A0)^3*(8*max (M0:ℝ) 1)^l.k*(pMin⁻¹+l.Y^(-(1/10:ℝ)))<=min 1 ((l.L^(-(E0+5))/(3*(2:ℝ)^(2*l.k)))^2/((24:ℝ)^l.k*1496*(l.L^l.A0)^3)):=by{
set T_M:ℝ:=(l.L^(-(E0+5))/(3*(2:ℝ)^(2*l.k)))^2/((24:ℝ)^l.k*1496*(l.L^l.A0)^3);have z:T_M=l.L^(-(2*(E0+5)))/(9*(16:ℝ)^l.k*(24:ℝ)^l.k*1496*l.L^(3*l.A0)):=by dsimp[T_M];rw[ev,b6,h2,h4,hg,div_div];norm_num;ring
have h3:T_M<=1:=by{
rw[z,gm (by positivity)]
have he:l.L^(-(2*(E0+5)))<=1:=gf j2 (by linarith only [hE0])
have hy:(1:ℝ)<=(16:ℝ)^l.k:=gi (by norm_num)
have hz:(1:ℝ)<=(24:ℝ)^l.k:=gi (by norm_num)
have hw:(1:ℝ)<=(16:ℝ)^l.k*(24:ℝ)^l.k:=ql hy hz wm (by positivity) |> fun h=>by simpa using h
nlinarith only [he,hw,ha]}
have hd:pMin⁻¹+l.Y^(-(1/10:ℝ))<=3*qb (-((1/2:ℝ)*l.L^(1/10:ℝ))):=by{
have he:pMin⁻¹<=qb (-((1/2:ℝ)*l.L^(1/10:ℝ))):=by rw[s7];exact inv_anti₀ (z1 _) h0
have u2:l.Y^(-(1/10:ℝ))<=2*qb (-((1/2:ℝ)*l.L^(1/10:ℝ))):=by{
have j0:(1/4:ℝ)^(-(1/10:ℝ))<=2:=by{
rw[de,Real.inv_rpow (by norm_num),z8 (by norm_num),inv_inv]
calc (4:ℝ)^(1/10:ℝ)<=(4:ℝ)^(1/2:ℝ):=
      qg (by norm_num) (by norm_num)
 _ = 2:=by{
rw[show (4:ℝ)=(2:ℝ)^(2:ℕ) by norm_num,<-qq,<-z3 (by norm_num)]
norm_num}}
calc l.Y^(-(1/10:ℝ))
     <= ((1/4:ℝ)*qb (5*l.L^(1/10:ℝ)))^(-(1/10:ℝ)):=
      cw (by positivity) js (by norm_num)
    _ = (1/4:ℝ)^(-(1/10:ℝ))*(qb (5*l.L^(1/10:ℝ)))^(-(1/10:ℝ)):=
      Real.mul_rpow (by norm_num) (z1 _).le
    _ = (1/4:ℝ)^(-(1/10:ℝ))*qb (-((1/2:ℝ)*l.L^(1/10:ℝ))):=by rw[<-rz];congr 2;ring
    _ <=2*qb (-((1/2:ℝ)*l.L^(1/10:ℝ))):=q7 j0 (z1 _).le}
linarith only [he,u2]}
have h7:(24:ℝ)^l.k*69696*(l.L^l.A0)^3*(8*max (M0:ℝ) 1)^l.k*(pMin⁻¹+l.Y^(-(1/10:ℝ)))<=T_M:=by{
rw[z,hg,wd (by positivity)]
have h1:l.L^((2/5:ℝ)*(l.k:ℝ))*l.L^(3*l.A0)*l.L^(3*l.A0)*l.L^(2*(E0+5))=l.L^((2/5:ℝ)*(l.k:ℝ)+6*l.A0+2*(E0+5)):=by rw[<-vh o,<-vh o,<-vh o];congr 1;ring
calc _ <=(24:ℝ)^l.k*69696*l.L^(3*l.A0)*((8:ℝ)^l.k*l.L^((2/5:ℝ)*(l.k:ℝ)))*(3*qb (-((1/2:ℝ)*l.L^(1/10:ℝ))))*(9*(16:ℝ)^l.k*(24:ℝ)^l.k*1496*l.L^(3*l.A0)):=q7
       (ql (q5 hf (by positivity)) hd (by positivity) (by positivity))
       (by positivity)
 _ = l.L^(-(2*(E0+5)))*(((9*(16:ℝ)^l.k*(24:ℝ)^l.k*1496*(24:ℝ)^l.k*69696*(8:ℝ)^l.k*3)*l.L^((2/5:ℝ)*(l.k:ℝ)+6*l.A0+2*(E0+5)))*qb (-((1/2:ℝ)*l.L^(1/10:ℝ)))):=by rw[<-h1,z8 o.le];field_simp [(wx o _).ne']
 _ <=l.L^(-(2*(E0+5)))*(qb ((1/2:ℝ)*l.L^(1/10:ℝ))*qb (-((1/2:ℝ)*l.L^(1/10:ℝ)))):=
      q5 (q7 v.hM1 (z1 _).le) (by positivity)
 _ = l.L^(-(2*(E0+5))):=by rw[<-bx];simp}
exact tx (h7.trans h3) h7}
 exact qnx l G lam M0 k1 hY_big h9 hb jb ja h8 h5
  hr ht hq hn
private lemma qh4 (l:Mod8bDynCfg) (G:Mod8bGrid)
  (lam:Fin l.k->ℝ) {Ch pMax:ℕ}
  {x_ag δ0 C_alpha C_beta A_pos C_exp E0 c_crude C_rem C_br pMin lamMin:ℝ}
  (o:Mod8bSec6Asym l.k Ch δ0 C_alpha C_beta A_pos C_exp E0 l.A0 c_crude C_rem C_br l.b.C_hat l.L)
  (h6:0< δ0) (_dq:δ0<=1)
  (_d3:0<=C_alpha) (vi:0<=C_beta) (u1:0<=A_pos) (wv:0<=C_exp)
  (hE0:0<=E0) (kd:0<=l.A0) (g2:0<=c_crude) (a0:0< C_rem) (e2:0< C_br)
  (vs:E0=A_pos+4*C_exp+2) (vc:l.A0=E0+7)
  (hy:G=q65 x_ag δ0)
  (h2:16<=x_ag) (k0:qb (l.L/2)<=x_ag)
  (w1:(l.h:ℝ)<=2*x_ag) (dt:2<=l.A_box) (e1:2<=l.B_box)
  (hxA:x_ag^δ0<=l.A_box) (hxB:x_ag^δ0<=l.B_box)
  (w2:(l.h:ℝ)< l.A_box*l.B_box)
  (w0:16<=l.R) (hR_le:(l.R:ℝ)<=l.L^(7/20:ℝ))
  (bi:l.L^(1/10:ℝ)<=(l.R:ℝ))
  (ab:l.L^(1/10:ℝ)<=(l.J_aux+1:ℝ))
  (ho:(l.J_aux+1:ℝ)<=2*l.L^(1/10:ℝ))
  (a4:1<=l.D) (ht:(1/4:ℝ)*qb (5*l.L^(1/10:ℝ))<=l.Y)
  (c1:l.Y<=qb (2*(l.k:ℝ)*l.L^(1/5:ℝ)))
  (hw:l.D*l.Y<=qb (7*(l.k:ℝ)*l.L^(3/10:ℝ)))
  (ja:(l.D*l.Y)^(1/(2*(l.R:ℝ)))<=2)
  (hb:∀ i:Fin l.k,(1/8:ℝ)<=l.P.V i)
  (uv:∀ i:Fin l.k,l.P.V i<=3)
  (h4:qb ((1/2:ℝ)*l.L^(1/10:ℝ))<=pMin)
  (hf:∀ (i:Fin l.k) (p:q01 l.P i),pMin<=(p.1:ℝ))
  (jt:(pMax:ℝ)<=qb (2*l.L^(1/5:ℝ)))
  (h9:∀ i:Fin l.k,∀ p∈l.P.pool i,p<=pMax)
  (hp:((∏ i:Fin l.k,(l.P.pool i).card:ℕ):ℝ)<=qb (2*(l.k:ℝ)*l.L^(1/5:ℝ)))
  (v3:∀ i,0<=lam i) (ji:∀ i1 i2:Fin l.k,i1< i2->8*lam i1<=lam i2)
  (hu:∀ i,((l.P.pool i).card:ℝ)<=qb (2*lam i))
  (hv:∀ (i:Fin l.k) (p:q01 l.P i),qb (lam i)<=(p.1:ℝ))
  (h7:∀ i,lamMin<=lam i) (h8:(1/2:ℝ)*l.L^(1/10:ℝ)<=lamMin)
  (hz:∀ v∈l.physGoodV,‖l.cV v‖<=max C_alpha 1*l.L^C_beta)
  (g1:∀ (G':Mod8bGrid) (cfg':Mod8bDynCfg) (x_ag':ℝ) (lam':Fin cfg'.k->ℝ) {lamMin' sup_f':ℝ} {pMax':ℕ},
   let c:=δ0/100;let h1:=x_ag'^(-(c/5));let h3:=x_ag'^(-(c/10))
   16<=x_ag'->(cfg'.h:ℝ)<=2*x_ag'->2<=cfg'.A_box->2<=cfg'.B_box->
   x_ag'^δ0<=cfg'.A_box->x_ag'^δ0<=cfg'.B_box->(cfg'.h:ℝ)< cfg'.A_box*cfg'.B_box->
   15/(G'.N1:ℝ)<=h1->1/(G'.N2:ℝ)<=h1->1/(G'.N3:ℝ)<=h3->
   0<=sup_f'->(∀ v∈cfg'.physGoodV,‖cfg'.cV v‖<=sup_f')->
   1<=cfg'.L^cfg'.A0->1<=cfg'.Y->
   (∀ i,0<=lam' i)->(∀ i1 i2:Fin cfg'.k,i1< i2->8*lam' i1<=lam' i2)->
   (∀ i,((cfg'.P.pool i).card:ℝ)<=qb (2*lam' i))->
   (∀ i,lamMin'<=lam' i)->(∀ i:Fin cfg'.k,∀ p∈cfg'.P.pool i,p<=pMax')->
   10*cfg'.D*cfg'.Y/(G'.N3:ℝ)<=1/16->
   let Dmax:ℕ:=⌊8*cfg'.D*cfg'.Y⌋₊+1;let Lmax:ℕ:=⌊cfg'.Y^(1/5:ℝ)⌋₊;let Pcard:ℕ:=∏ i:Fin cfg'.k,(cfg'.P.pool i).card;let BndMax:ℕ:=4*((cfg'.J_aux+1)^cfg'.k*Lmax*(⌈((Lmax*Dmax:ℕ):ℝ)⌉₊+2)+2^cfg'.k*((cfg'.J_aux+1)^cfg'.k*Pcard)^2*Pcard*(⌈((Dmax*pMax'^cfg'.k:ℕ):ℝ)⌉₊+2));let BadMeas:ℝ:=2*(((cfg'.J_aux+1)^cfg'.k:ℕ):ℝ)*(Lmax:ℝ)*cfg'.Y^(-(7/10:ℝ))+(2^cfg'.k:ℝ)*200*(((cfg'.J_aux+1)^cfg'.k:ℕ):ℝ)^2*qb (-(5/28:ℝ)*lamMin');let Smax:ℝ:=2*cfg'.D*(4*cfg'.Y)^2;let W1max:ℕ:=16+⌊10*cfg'.D*cfg'.Y⌋₊+1
   ‖q2c (fun _ : cfg'.PhysState=>cfg'.κ_J) cfg'.fD
        (q0k (fun _ : cfg'.PhysState=>cfg'.κ_J) cfg'.TD cfg'.fD) -
    q2c (fun _ : cfg'.PhysState=>cfg'.κ_J) cfg'.fD
        (q0k (fun _ : cfg'.PhysState=>cfg'.κ_J) (q5q cfg' lam') cfg'.fD)‖/
        (cfg'.A_box*cfg'.B_box)<=
    2*sup_f'^2*(1+88*cfg'.L^cfg'.A0*(cfg'.L^cfg'.A0)^2)*(270*BadMeas+810*((BndMax:ℝ)/(G'.N3:ℝ))+8*C_rem*cfg'.κ_J*(1/cfg'.V_tot)*(Pcard:ℝ)^(cfg'.J_aux+2)*((2*W1max+1:ℕ):ℝ)*((G'.N1*G'.N2*G'.N3:ℕ):ℝ)*Smax^3*(Smax^2*x_ag'^(-c)+h1^2*h3*x_ag'^(-(c/10)))))
  (hBr:∀ (G':Mod8bGrid) (cfg':Mod8bDynCfg) (x_ag':ℝ) (lam':Fin cfg'.k->ℝ) {M0' pMax':ℕ},
   let c:=δ0/100;let h1:=x_ag'^(-(c/5));let h3:=x_ag'^(-(c/10))
   16<=x_ag'->(cfg'.h:ℝ)<=2*x_ag'->2<=cfg'.A_box->2<=cfg'.B_box->
   x_ag'^δ0<=cfg'.A_box->x_ag'^δ0<=cfg'.B_box->(cfg'.h:ℝ)< cfg'.A_box*cfg'.B_box->
   15/(G'.N1:ℝ)<=h1->1/(G'.N2:ℝ)<=h1->1/(G'.N3:ℝ)<=h3->
   2*cfg'.R*cfg'.k<=M0'->1<=cfg'.L^cfg'.A0->1<=cfg'.Y->
   (∀ i:Fin cfg'.k,∀ p∈cfg'.P.pool i,p<=pMax')->
   (q1c cfg':ℝ)/(G'.N3:ℝ)<=1/64->
   let Wbd:ℕ:=q1c cfg';let Pcard:ℕ:=∏ i:Fin cfg'.k,(cfg'.P.pool i).card;let dMax:ℕ:=pMax'^(cfg'.k*cfg'.J_aux);let Lmax:ℕ:=⌊cfg'.Y^(1/5:ℝ)⌋₊;let BndG:ℕ:=4*((cfg'.J_aux+1)^cfg'.k*Lmax*(⌈((Lmax*dMax:ℕ):ℝ)*4096⌉₊+2)+2^cfg'.k*((cfg'.J_aux+1)^cfg'.k*Pcard)^2*Pcard*(⌈((dMax*pMax'^cfg'.k:ℕ):ℝ)*4096⌉₊+2));let Smax:ℝ:=(pMax':ℝ)^((2*cfg'.R+1)*cfg'.k*(cfg'.J_aux+1));let Wtot:ℝ:=((((2*Wbd+1:ℕ):ℝ)^2*(Pcard:ℝ)^(cfg'.J_aux+1))^(2*cfg'.R+1))*(cfg'.κ_J*(1/cfg'.V_tot)^(2*cfg'.R))*((1+8*(cfg'.L^cfg'.A0)^3)^(2*cfg'.R))
   |qbg cfg' lam'/(cfg'.D*cfg'.Y*(cfg'.M:ℝ)*(cfg'.N:ℝ)) - (∑ σ:ws (Fin (q0y cfg')),((Equiv.Perm.sign σ:ℤ):ℂ)*q6h cfg' G' lam' M0' σ).re|<=Wtot*(30*((2*cfg'.R+1:ℝ)*(11000*(Wbd:ℝ)*(1/(G'.N1:ℝ)+1/(G'.N2:ℝ)+1/(G'.N3:ℝ))+(BndG:ℝ)/(G'.N3:ℝ)))+8*C_br*((G'.N1*G'.N2*G'.N3:ℕ):ℝ)*Smax^3*(Smax^2*x_ag'^(-c)+h1^2*h3*x_ag'^(-(c/10))))) :
  ‖q2c (fun _ : l.PhysState=>l.κ_J) l.fD
    (q0k (fun _ : l.PhysState=>l.κ_J) l.TD l.fD)/(l.D:ℂ)‖<=
   (1/2:ℝ)*((l.M*l.N:ℕ):ℝ)*l.Y*l.L^(-A_pos-1):=by
 have hL64:64<=l.L:=o.hL64;have f6:2<=l.L:=by linarith only [hL64]
 have jb:1<=l.L:=by linarith only [hL64]
 have z:0< l.L:=by linarith only [hL64]
 have he:1<=l.L^l.A0:=y9 jb kd
 have hY_big:4*(l.L^l.A0)^5<=l.Y:=by
  have h02:(l.L^l.A0)^5=l.L^(5*l.A0):=by rw[<-qq,<-z3 z.le];congr 1;push_cast;ring
  rw[h02];linarith only [ht,o.hY_big,qf (α:=ℝ) Ch]
 have hr:1<=l.Y:=by have h5:(1:ℝ)<=(l.L^l.A0)^5:=gi he;linarith only [h5,hY_big]
 have hd:0< pMin:=y6 (z1 _) h4;set M0:ℕ:=2*l.R*l.k;set lam1:ℝ:=(1/2:ℝ)*l.L^(1/10:ℝ);set Δ:ℝ:=8/pMin;set sup_f:ℝ:=max C_alpha 1*l.L^C_beta;set C0:ℝ:=2*(2*c_crude+E0+5);set κ0:ℕ:=⌈C0*(2*(l.R:ℝ)*q3 l.L)/lam1⌉₊;have h0:0< lam1:=by dsimp[lam1];positivity
 have hl:1<=M0:=by dsimp[M0];have:=l.hk;nlinarith only [w0,this]
 have hM0_le:(M0:ℝ)<=l.L^(2/5:ℝ):=by{
dsimp[M0];push_cast
calc 2*(l.R:ℝ)*(l.k:ℝ)<=2*l.L^(7/20:ℝ)*(l.k:ℝ):=
      q7 (q5 hR_le (by norm_num)) (qf _)
 _ = 2*(l.k:ℝ)*l.L^(7/20:ℝ):=by ring
 _ <=l.L^(2/5:ℝ):=o.hM0_le}
 have vt:max (M0:ℝ) 1=(M0:ℝ):=ul (by exact_mod_cast hl)
 have hnB_le:(q0y l:ℝ)<=l.L:=by{
unfold q0y;push_cast;have uf:l.L^(1/10:ℝ)<=l.L^(7/20:ℝ):=qg jb (by norm_num)
have hi:(l.k:ℝ)*((l.J_aux:ℝ)+1)<=2*(l.k:ℝ)*l.L^(7/20:ℝ):=by
 calc _ <=(l.k:ℝ)*(2*l.L^(1/10:ℝ)):=q5 ho (qf _)
  _ <=(l.k:ℝ)*(2*l.L^(7/20:ℝ)):=q5 (by linarith only [uf]) (qf _)
  _ = 2*(l.k:ℝ)*l.L^(7/20:ℝ):=by ring
have h2':2*(l.R:ℝ)*(l.k:ℝ)<=2*(l.k:ℝ)*l.L^(7/20:ℝ):=by
 have hm:=q5 hR_le (by positivity:(0:ℝ)<=2*(l.k:ℝ))
 linarith only [hm]
linarith only [hi,h2',o.hnB_le]}
 have v1:((q1c l:ℕ):ℝ)<=qb (9*(l.k:ℝ)*l.L^(3/10:ℝ)):=by{
unfold q1c;push_cast;have hfl:=zu (by have:=l.D_pos;have:=l.Y_pos;positivity:(0:ℝ)<=82000*(l.R:ℝ)*l.D*l.Y)
have hR1:(1:ℝ)<=(l.R:ℝ):=by exact_mod_cast (by omega:1<=l.R)
have f4:1<=l.D*l.Y:=by nlinarith only [a4,hr]
have hk1:(1:ℝ)<=(l.k:ℝ):=by exact_mod_cast l.hk
have cv:82032*(l.R:ℝ)<=qb (2*(l.k:ℝ)*l.L^(3/10:ℝ)):=by
 calc 82032*(l.R:ℝ)<=82032*l.L^(7/20:ℝ):=q5 hR_le (by norm_num)
  _ <=qb (2*l.L^(3/10:ℝ)):=o.hWbd_pref
  _ <=qb (2*(l.k:ℝ)*l.L^(3/10:ℝ)):=
       w9.mpr (by nlinarith only [hk1,vg z.le (3/10:ℝ)])
calc (⌊82000*(l.R:ℝ)*l.D*l.Y⌋₊:ℝ)+32
  <= (82032*(l.R:ℝ))*(l.D*l.Y):=by nlinarith only [hfl,hR1,f4]
 _ <=qb (2*(l.k:ℝ)*l.L^(3/10:ℝ))*qb (7*(l.k:ℝ)*l.L^(3/10:ℝ)):=
      ql cv hw (by positivity) (by positivity)
 _ = qb (9*(l.k:ℝ)*l.L^(3/10:ℝ)):=by rw[<-bx];congr 1;ring}
 have hsup2_LA3:2*sup_f^2*(1+88*l.L^l.A0*(l.L^l.A0)^2)<=qb (l.L^(7/10:ℝ)):=by{
have ug:l.L^l.A0*(l.L^l.A0)^2=l.L^(3*l.A0):=by
 rw[show l.L^l.A0*(l.L^l.A0)^2=(l.L^l.A0)^(3:ℕ) by ring,
  ← qq,<-z3 z.le];congr 1;push_cast;ring
have hg:1<=l.L^(3*l.A0):=y9 jb (by linarith only [kd])
have d2:sup_f^2=(max C_alpha 1)^2*l.L^(2*C_beta):=by dsimp[sup_f];rw[b6,<-qq (l.L^C_beta) 2,<-z3 z.le];congr 2;push_cast;ring
rw[d2,w8 88,ug]
calc 2*((max C_alpha 1)^2*l.L^(2*C_beta))*(1+88*l.L^(3*l.A0))
  <= 2*((max C_alpha 1)^2*l.L^(2*C_beta))*(89*l.L^(3*l.A0)):=
      q5 (by linarith only [hg]) (by positivity)
 _ = 2*(max C_alpha 1)^2*89*(l.L^(2*C_beta)*l.L^(3*l.A0)):=by ring
 _ = 2*(max C_alpha 1)^2*89*l.L^(2*C_beta+3*l.A0):=by rw[<-vh z]
 _ <=qb (l.L^(7/10:ℝ)):=o.hsup2_LA3}
 have hconst_env:((10:ℝ)^(13:ℕ))*(1+C_rem+C_br)*(1+l.L^A_pos)*l.L<=qb (l.L^(7/10:ℝ)):=by{
have b0:1<=l.L^A_pos:=y9 jb u1
calc _ <=((10:ℝ)^(13:ℕ))*(1+C_rem+C_br)*(2*l.L^A_pos)*l.L:=by{
refine q7 (q5 (by linarith only [b0]) (by positivity)) z.le}
 _ = 2*((10:ℝ)^(13:ℕ))*(1+C_rem+C_br)*(l.L^A_pos*l.L^(1:ℝ)):=by rw[za];ring
 _ = 2*((10:ℝ)^(13:ℕ))*(1+C_rem+C_br)*l.L^(A_pos+1):=by rw[<-vh z]
 _ <=qb (l.L^(7/10:ℝ)):=o.hconst_env}
 have hBad_le:=qoj l o vi kd ho ht h8
 have hxag_beat:qb (20*l.L^(7/10:ℝ))<=x_ag^(δ0/1000):=by{
have hi:20*l.L^(7/10:ℝ)<=(δ0/2000)*l.L:=by
 have h:=o.hxag_beat;rw[za,div_mul_eq_mul_div,vy h6] at h;linarith only [h]
calc qb (20*l.L^(7/10:ℝ))
  <= qb ((l.L/2)*(δ0/1000)):=w9.mpr (by linarith only [hi])
 _ = (qb (l.L/2))^(δ0/1000):=rz _ _
 _ <=x_ag^(δ0/1000):=z2 (z1 _).le k0 (by positivity)}
 have u3:=qnf l G x_ag δ0 (pMax:=pMax)
  (C_rem:=C_rem) (C_br:=C_br) (E0:=E0) (A_pos:=A_pos) (sup_f:=sup_f) (lamMin:=lamMin)
  f6 hE0 u1 (by dsimp[sup_f];positivity) a0 e2 h6 he hr a4 hb
  hy h2 (by simpa using o.hL_exp10)
  ho hR_le hw v1 jt hp hsup2_LA3 o.hsub_env hconst_env hBad_le hxag_beat
 dsimp only at u3
 rcases u3 with ⟨h10DY_N3,hWbd_N3,hRem_rhs,hBr_rhs⟩
 have f5:=qbz h2 h6;rw[<-hy] at f5
 rcases f5 with ⟨hN1_le,hN2_le,hN3_le,_,_,_,_⟩
 have hq:=(g1 G l x_ag lam (lamMin':=lamMin) (sup_f':=sup_f) (pMax':=pMax)
  h2 w1 dt e1 hxA hxB w2 hN1_le hN2_le hN3_le (by dsimp[sup_f];positivity) hz
  he hr v3 ji hu h7 h9 h10DY_N3).trans hRem_rhs
 have j2:=(hBr G l x_ag lam (M0':=M0) (pMax':=pMax) h2 w1 dt e1 hxA hxB w2 hN1_le hN2_le hN3_le zo he hr h9 hWbd_N3).trans hBr_rhs
 have b4:=qkw l G lam (M0:=M0) o hE0 kd vc he hr hY_big
  ht c1 hl hM0_le ab h4 hf hb uv hv h7 h8
 have j1:(C0*(2*(l.R:ℝ)*q3 l.L))/lam1<=(κ0:ℝ)/\(1<=κ0->((κ0:ℝ)*(2*q3 (max (q0y l:ℝ) 1)+2*(c_crude+(E0+5))*q3 l.L))+q3 (κ0:ℝ)<=2*(l.R:ℝ)*q3 l.L):=by{
have j0:1<=q3 l.L:=by
 rw[jj z];have he1:=bn;linarith only [he1,hL64]
have js:q3 l.L<=20*l.L^(1/20:ℝ):=by
 have hi:=dm (wx z (1/20:ℝ));rw[xd z] at hi;linarith only [hi]
have h00:(2*(2*c_crude+E0+5)*(2*(l.R:ℝ)*q3 l.L)/lam1+1)*((2+2*(c_crude+(E0+5)))*q3 l.L+1)<=2*(l.R:ℝ)*q3 l.L:=by{
have hj:1<=2*(l.R:ℝ)*q3 l.L/lam1:=(by rw[lg h0];dsimp[lam1];nlinarith only [bi,j0,vg z.le (1/10:ℝ)]);have c3:2*(2*c_crude+E0+5)*(2*(l.R:ℝ)*q3 l.L)/lam1+1<=(2*(2*c_crude+E0+5)+1)*(2*(l.R:ℝ)*q3 l.L/lam1):=(by rw[fe];nlinarith only [hj])
have c4:(2+2*(c_crude+(E0+5)))*q3 l.L+1<=
     (3+2*(c_crude+(E0+5)))*q3 l.L:=by nlinarith only [j0]
have vu:(2*(2*c_crude+E0+5)+1)*(3+2*(c_crude+(E0+5)))*q3 l.L/lam1<=1:=by
 rw[gm h0];dsimp[lam1];have hnn:0<=(2*(2*c_crude+E0+5)+1)*(3+2*(c_crude+(E0+5))):=(by positivity);have d1:=q5 js hnn;linarith only [d1,o.hκ_dom]
calc _ <=((2*(2*c_crude+E0+5)+1)*(2*(l.R:ℝ)*q3 l.L/lam1))*((3+2*(c_crude+(E0+5)))*q3 l.L):=
      ql c3 c4 (by positivity) (by positivity)
 _ = (2*(l.R:ℝ)*q3 l.L)*
       ((2*(2*c_crude+E0+5)+1)*(3+2*(c_crude+(E0+5)))*q3 l.L/lam1):=by ring
 _ <=(2*(l.R:ℝ)*q3 l.L)*1:=q5 vu (by positivity)
 _ = 2*(l.R:ℝ)*q3 l.L:=wh _}
exact qng f6 hE0 g2 h0 (by omega:1<=l.R) hnB_le h00}
 have hΔ_ge:∀ (i:Fin l.k) (p:q01 l.P i),q00 l.P i p.1<=Δ:=fun i p=>by{
unfold q00;dsimp[Δ]
have hi:(1/8:ℝ)*pMin<=l.P.V i*((p.1:ℝ)+1):=
 ql (hb i) (by linarith only [hf i p]) hd.le (by linarith only [hb i])
calc 1/(l.P.V i*((p.1:ℝ)+1))<=1/((1/8:ℝ)*pMin):=
      gh (by positivity) hi
 _ = 8/pMin:=by field_simp [hd.ne']}
 have h_small_q:1*((q0y l:ℝ)^2)*Δ<=qb (-(lam1/2)):=by{
have hΔ_le:Δ<=8*qb (-lam1):=by
 dsimp[Δ,lam1];rw[s7,<-z7];exact yd (by norm_num) (z1 _) h4
have hsq:l.L^(2:ℕ)=l.L^(2:ℝ):=(qq l.L 2).symm
calc 1*((q0y l:ℝ)^2)*Δ<=l.L^2*(8*qb (-lam1)):=by{
rw[zf];exact ql (qp (qf _) hnB_le 2) hΔ_le (by dsimp[Δ];positivity) (by positivity)}
 _ = (8*l.L^(2:ℝ))*qb (-lam1):=by rw[<-hsq];ring
 _ <=qb ((1/4:ℝ)*l.L^(1/10:ℝ))*qb (-lam1):=q7 o.hsmall_q (z1 _).le
 _ = qb (-(lam1/2)):=by rw[<-bx];congr 1;dsimp[lam1];ring}
 have h_half:qb (-(lam1/2))<=1/2:=by{
have cs:q3 2<=1:=by
 rw[ea (by norm_num)];linarith only [dg (1:ℝ)]
have h1:q3 2<=lam1/2:=by dsimp[lam1];linarith only [cs,o.hL10_ge4]
calc qb (-(lam1/2))<=qb (-Real.log 2):=w9.mpr (by linarith only [h1])
 _ = 1/2:=by rw[s7,cl (by norm_num),de]}
 have va:(15:ℝ)<=l.L^c_crude:=by{
have k2:(1:ℝ)<=(768:ℝ)^l.k:=gi (by norm_num)
have ct:(1:ℝ)<=l.L^((2/5:ℝ)*(l.k:ℝ)+3*l.A0):=y9 jb (by positivity)
exact (by nlinarith only [k2,ct]:(15:ℝ)<=_).trans o.hCrude}
 have hn:((4:ℝ)^l.k)*((24:ℝ)^l.k)*(8*max (M0:ℝ) 1)^l.k*(17+1496*(l.L^l.A0)^3)<=l.L^c_crude:=by{
have ug:(l.L^l.A0)^3=l.L^(3*l.A0):=by rw[<-qq,<-z3 z.le];congr 1;push_cast;ring
have hg:1<=l.L^(3*l.A0):=y9 jb (by linarith only [kd])
have wt:(8*max (M0:ℝ) 1)^l.k<=(8:ℝ)^l.k*l.L^((2/5:ℝ)*(l.k:ℝ)):=by
 rw[vt,b6];refine q5 ?_ (by positivity)
 calc (M0:ℝ)^l.k<=(l.L^(2/5:ℝ))^l.k:=qp (qf _) hM0_le _
  _ = l.L^((2/5:ℝ)*(l.k:ℝ)):=by rw[<-qq,<-z3 z.le]
have k2:((4:ℝ)^l.k)*((24:ℝ)^l.k)*((8:ℝ)^l.k)=(768:ℝ)^l.k:=by rw[<-b6,<-b6];norm_num
rw[ug]
calc ((4:ℝ)^l.k)*((24:ℝ)^l.k)*(8*max (M0:ℝ) 1)^l.k*(17+1496*l.L^(3*l.A0))
  <= ((4:ℝ)^l.k)*((24:ℝ)^l.k)*((8:ℝ)^l.k*l.L^((2/5:ℝ)*(l.k:ℝ)))*(1513*l.L^(3*l.A0)):=
      ql (q5 wt (by positivity)) (by linarith only [hg]) (by positivity) (by positivity)
 _ = ((4:ℝ)^l.k*(24:ℝ)^l.k*(8:ℝ)^l.k)*1513*
       (l.L^((2/5:ℝ)*(l.k:ℝ))*l.L^(3*l.A0)):=by ring
 _ = (768:ℝ)^l.k*1513*l.L^((2/5:ℝ)*(l.k:ℝ)+3*l.A0):=by rw[k2,<-vh z]
 _ <=l.L^c_crude:=o.hCrude}
 have bb:=qh0 l G lam M0 κ0 hE0 wv g2 (by dsimp[Δ];positivity) h0
  (by dsimp[sup_f];positivity) (by nlinarith only [a4,hr]) w0 he hr hb uv hΔ_ge hz o.hsup_le
  ja h_small_q h_half j1.1 zo j1.2 va hn b4.1 b4.2.1 b4.2.2 j2
 have up:‖q2c (fun _ : l.PhysState=>l.κ_J) l.fD
    (q0k (fun _ : l.PhysState=>l.κ_J) (q5q l lam) l.fD)/(l.D:ℂ)‖<=
   (1/4:ℝ)*((l.M*l.N:ℕ):ℝ)*l.Y*l.L^(-A_pos-1):=by
  have h01:4*C_exp-(E0+4)=(-A_pos-1)-5:=by rw[vs];ring
  have hL5:(4608:ℝ)<=l.L^(5:ℝ):=by{
rw[show (5:ℝ)=((5:ℕ):ℝ) by norm_num,qq]
have k1:(64:ℝ)^5<=l.L^5:=qp (by norm_num) hL64 5
norm_num at k1;linarith only [k1]}
  have c2:1152*l.L^(4*C_exp-(E0+4))<=(1/4:ℝ)*l.L^(-A_pos-1):=by{
rw[h01,sub_eq_add_neg,vh z,z8 z.le,<-z7,
 show 1152*(l.L^(-A_pos-1)/l.L^(5:ℝ))=(1152/l.L^(5:ℝ))*l.L^(-A_pos-1) by ring]
refine q7 ?_ (vg z.le _);rw[vy (wx z _)];linarith only [hL5]}
  calc _ <=1152*(l.Y*(l.M:ℝ)*(l.N:ℝ))*l.L^(4*C_exp-(E0+4)):=bb
   _ = ((l.M*l.N:ℕ):ℝ)*l.Y*(1152*l.L^(4*C_exp-(E0+4))):=by push_cast;ring
   _ <=((l.M*l.N:ℕ):ℝ)*l.Y*((1/4:ℝ)*l.L^(-A_pos-1)):=
        q5 c2 (by have:=l.Y_pos;positivity)
   _ = (1/4:ℝ)*((l.M*l.N:ℕ):ℝ)*l.Y*l.L^(-A_pos-1):=by ring
 have u2:‖(q2c (fun _ : l.PhysState=>l.κ_J) l.fD (q0k (fun _ : l.PhysState=>l.κ_J) l.TD l.fD) - q2c (fun _ : l.PhysState=>l.κ_J) l.fD (q0k (fun _ : l.PhysState=>l.κ_J) (q5q l lam) l.fD))/(l.D:ℂ)‖<=(1/4:ℝ)*((l.M*l.N:ℕ):ℝ)*l.Y*l.L^(-A_pos-1):=by{
rw[iz,ve,vb,wi l.D_pos];have hAB:l.A_box*l.B_box=l.D*(((l.M*l.N:ℕ):ℝ)*l.Y):=by unfold Mod8bDynCfg.A_box Mod8bDynCfg.B_box;push_cast;ring
have ha:0<((l.M*l.N:ℕ):ℝ)*l.Y:=by have:=l.Y_pos;have:=yf l.hM l.hN;positivity
have h03:‖q2c (fun _ : l.PhysState=>l.κ_J) l.fD
      (q0k (fun _ : l.PhysState=>l.κ_J) l.TD l.fD) -
  q2c (fun _ : l.PhysState=>l.κ_J) l.fD
      (q0k (fun _ : l.PhysState=>l.κ_J) (q5q l lam) l.fD)‖/l.D=
  (‖q2c (fun _ : l.PhysState=>l.κ_J) l.fD (q0k (fun _ : l.PhysState=>l.κ_J) l.TD l.fD) - q2c (fun _ : l.PhysState=>l.κ_J) l.fD (q0k (fun _ : l.PhysState=>l.κ_J) (q5q l lam) l.fD)‖/(l.A_box*l.B_box))*(((l.M*l.N:ℕ):ℝ)*l.Y):=by
 rw[hAB,<-div_div,div_mul_cancel₀ _ ha.ne']
rw[h03]
calc _ <=((1/4:ℝ)*l.L^(-A_pos-1))*(((l.M*l.N:ℕ):ℝ)*l.Y):=q7 hq ha.le
 _ = (1/4:ℝ)*((l.M*l.N:ℕ):ℝ)*l.Y*l.L^(-A_pos-1):=by ring}
 have vw:q2c (fun _ : l.PhysState=>l.κ_J) l.fD
    (q0k (fun _ : l.PhysState=>l.κ_J) l.TD l.fD)/(l.D:ℂ)=
   (q2c (fun _ : l.PhysState=>l.κ_J) l.fD (q0k (fun _ : l.PhysState=>l.κ_J) l.TD l.fD) -
   q2c (fun _ : l.PhysState=>l.κ_J) l.fD
    (q0k (fun _ : l.PhysState=>l.κ_J) (q5q l lam) l.fD))/(l.D:ℂ)+
   q2c (fun _ : l.PhysState=>l.κ_J) l.fD
    (q0k (fun _ : l.PhysState=>l.κ_J) (q5q l lam) l.fD)/(l.D:ℂ):=by ring
 rw[vw];exact (k9 _ _).trans (by linarith only [u2,up])
private lemma qm1 {x h k M N J_aux R_pow D_cnt Ch:ℕ}
  (hx:16<=x) (hh:1<=h) (hk:1<=k) (hM:1<=M) (hN:1<=N)
  (J:Finset ℕ) (l:(q0i J k).card=k)
  (hl:∀ j0∈q0i J k,j0< q6j x)
  (o:∀ j0∈q0i J k,(1/8:ℝ)<=∑ p∈q02 x h j0,(1/(p:ℝ))/\(∑ p∈q02 x h j0,(1/(p:ℝ)))<=3)
  (α β:ℕ->ℂ) (j:ℤ)
  {δ0 C_alpha C_beta A_pos C_exp E0 A0 c_crude C_rem C_br pMin:ℝ}
  (h2:Mod8bSec6Asym k Ch δ0 C_alpha C_beta A_pos C_exp E0 A0 c_crude C_rem C_br q4y.C_hat (q3 ((M*N:ℕ):ℝ)))
  (hi:0<=C_beta) (hw:0<=A_pos) (k2:0<=A0)
  (kd:1<=(2:ℝ)^j) (ja:(2:ℝ)^j<=qb (2*(k:ℝ)*(q3 ((M*N:ℕ):ℝ))^(1/5:ℝ)))
  (h7:5*(2:ℝ)^j<(q1n x:ℝ))
  (h3:(J_aux:ℝ)<=(q3 ((M*N:ℕ):ℝ))^(1/10:ℝ))
  (hj:∀ d:ℕ,(∀ i:Fin k,∀ p,p ∣ d->
     p∈(q3s (by omega:1<=x) J l (fun j0 hj0=>y6 (by norm_num) (o j0 hj0).1)).pool i->True)->
   (d:ℝ)<=(∏ i:Fin k,(⌊qb (2*q12 x (q4k J l i))⌋₊:ℝ)^J_aux)->
   (d:ℝ)<(2:ℝ)^D_cnt)
  (h1:qb ((1/2:ℝ)*(q3 ((M*N:ℕ):ℝ))^(1/10:ℝ))<=pMin)
  (h0:∀ j0∈q0i J k,∀ p∈q02 x h j0,pMin<=(p:ℝ))
  (ht:∀ m∈q8 M (2*M),‖α m‖<=C_alpha)
  (hu:∀ n∈q8 N (2*N),‖β n‖<=(q3 ((M*N:ℕ):ℝ))^C_beta)
  (h9:∀ m∈q8 M (2*M),α m≠0->m.Coprime h/\∀ p∈m.primeFactors,q1n x< p)
  (ha:∀ n∈q8 N (2*N),β n≠0->n.Coprime h/\∀ p∈n.primeFactors,q1n x< p) :
  let hVpos:∀ j0∈q0i J k,0< ∑ p∈q02 x h j0,(1/(p:ℝ)):=
   fun j0 hj0=>y6 (by norm_num) (o j0 hj0).1
  let P:=q3s (by omega:1<=x) J l hVpos
  let cfgOf:ℕ->Mod8bDynCfg:=fun D_idx=>
   { x:=x,h:=h,k:=k,M:=M,N:=N,J_aux:=J_aux,R_pow:=R_pow,D_idx:=D_idx,
     hx:=hx,hh:=hh,hk:=hk,hM:=hM,hN:=hN,P:=P,
     hV_eq:=fun _=>rfl,hPoolCopH:=fun _ _ hp=>q5k hp,
     j:=j,A0:=A0,L:=q3 ((M*N:ℕ):ℝ),hL:=by linarith only [h2.hL64],
     b:=q4y,α:=α,β:=β }
  ‖q5c_comp x h k J M N α β j A0 - ∑ D_idx∈qi D_cnt,q2c (fun _ : (cfgOf D_idx).PhysState=>(cfgOf D_idx).κ_J) (cfgOf D_idx).fD
        (q0k (fun _ : (cfgOf D_idx).PhysState=>(cfgOf D_idx).κ_J) (cfgOf D_idx).TD (cfgOf D_idx).fD)/
        ((cfgOf D_idx).D:ℂ)‖<=
   (1/4:ℝ)*((M*N:ℕ):ℝ)*(2:ℝ)^j*(q3 ((M*N:ℕ):ℝ))^(-A_pos):=by
 intro hVpos P cfgOf;set L:ℝ:=q3 ((M*N:ℕ):ℝ);set Y:ℝ:=(2:ℝ)^j;have hL64:64<=L:=h2.hL64;have jt:2<=L:=by linarith only [hL64]
 have hy:1<=L:=by linarith only [hL64]
 have hd:0< L:=by linarith only [hL64]
 have hv:1<=L^A0:=y9 hy k2;have v:0< pMin:=y6 (z1 _) h1;have h5:(0:ℝ)<((M*N:ℕ):ℝ):=wc.mpr (yf hM hN);have j1:∀ i:Fin k,∀ p∈P.pool i,pMin<=(p:ℝ):=fun i p hp=>h0 _ (q4v J l i) p hp;have h6:∀ i:Fin k,(1/8:ℝ)<=P.V i:=fun i=>(o _ (q4v J l i)).1
 have z:=qf2 (J_aux:=J_aux) (R_pow:=R_pow) (D_cnt:=D_cnt)
  hx hh hk hM hN J l hl hVpos α β j (A0:=A0) (Cα:=max C_alpha 1) (Cβ:=L^C_beta)
  (pMin:=pMin) (Vmin:=1/8) jt hv (by positivity) (by positivity) v (by norm_num)
  h7 hj j1 h6
  (fun m hm=>(ht m hm).trans (vk _ _)) hu h9 ha
 dsimp only at z
 have h4:(1/8:ℝ)^k<=q27 x h k J:=by{
rw[<-q8r (by omega:1<=x) J l hVpos]
calc (1/8:ℝ)^k=∏ _i:Fin k,(1/8:ℝ):=by rw[zr,wj,wn]
 _ <=∏ i:Fin k,P.V i:=f0 (fun _ _=>by norm_num) fun i _=>h6 i}
 have hn:Y<=((M*N:ℕ):ℝ)^(1/4:ℝ):=by
  have he:((M*N:ℕ):ℝ)=qb L:=(cl h5).symm;rw[he,<-rz];exact ja.trans (w9.mpr (by linarith only [h2.hY_log]))
 have hf:1+q3 (4*((M*N:ℕ):ℝ))<=4*L:=by{
rw[dv (by norm_num) h5.ne']
have h8:q3 2<=1:=by
 rw[ea (by norm_num)];linarith only [dg (1:ℝ)]
have ji:q3 4<=2:=by
 rw[show (4:ℝ)=2^(2:ℕ) by norm_num,bf];push_cast;linarith only [h8]
linarith only [ji,hL64]}
 have hq:((64:ℝ)^k+1)*(1+(k:ℝ))^2*(1+(max C_alpha 1)^2*(L^C_beta)^2)*((10:ℝ)^(9:ℕ))*L^(3*A0+6+A_pos)<=pMin:=by{
have hz:(L^C_beta)^2=L^(2*C_beta):=by rw[<-qq,<-z3 hd.le];congr 1;push_cast;ring
have hb:1<=L^(2*C_beta):=y9 hy (by linarith only [hi])
have k0:L^(2*C_beta)*L^(3*A0+6+A_pos)=L^(2*C_beta+3*A0+6+A_pos):=
 by rw[<-vh hd];congr 1;ring
calc _ <=((64:ℝ)^k+1)*(1+(k:ℝ))^2*((1+(max C_alpha 1)^2)*L^(2*C_beta))*((10:ℝ)^(9:ℕ))*L^(3*A0+6+A_pos):=by{
rw[hz]
refine q7 (q7
 (q5 (by nlinarith only [hb]) (by positivity)) (by positivity)) (by positivity)}
 _ = ((64:ℝ)^k+1)*(1+(k:ℝ))^2*(1+(max C_alpha 1)^2)*((10:ℝ)^(9:ℕ))*
       L^(2*C_beta+3*A0+6+A_pos):=by rw[<-k0];ring
 _ <=qb ((1/2:ℝ)*L^(1/10:ℝ)):=h2.hRecon
 _ <=pMin:=h1}
 have j2:∑ p∈(q0i J k).biUnion (fun i=>q02 x h i),(1/((p:ℝ)^2))<=3*(k:ℝ)/pMin:=by{
have jb:pv (↑(q0i J k):Set ℕ) (fun i=>q02 x h i):=fun i1 _ i2 _ hne=>
 q3c (by omega:1<=x) hne
rw[k3 jb]
calc ∑ j0∈q0i J k,∑ p∈q02 x h j0,(1/((p:ℝ)^2))
   <= ∑ _j0∈q0i J k,(3/pMin):=qc fun j0 hj0=>by{
have k1:∑ p∈q02 x h j0,(1/((p:ℝ)^2))<=(1/pMin)*∑ p∈q02 x h j0,(1/(p:ℝ)):=by
 rw[qd];refine qc fun p hp=>?_;have hg:pMin<=(p:ℝ):=h0 j0 hj0 p hp;have hr:(0:ℝ)<(p:ℝ):=y6 v hg;rw[one_div_mul_one_div,sq];exact gh (by positivity) (q7 hg hr.le)
calc _ <=(1/pMin)*3:=k1.trans (q5 (o j0 hj0).2 (by positivity))
 _ = 3/pMin:=by ring}
 _ = (k:ℝ)*(3/pMin):=by rw[qz,l,w4]
 _ = 3*(k:ℝ)/pMin:=by ring}
 have js:=qkx (L:=L) (Y:=Y) (MN:=((M*N:ℕ):ℝ)) (pMin:=pMin)
  (activeV_val:=q27 x h k J) (Cα:=max C_alpha 1) (Cβ:=L^C_beta) (A0:=A0) (A_pos:=A_pos)
  (k:=k) (J_aux:=J_aux) jt kd (by exact_mod_cast yf hM hN) v (by positivity) (by positivity)
  hv hw h4 hn hf (h3.trans ((qg hy (by norm_num)).trans_eq (za _)))
  hq _ (qw fun _ _=>by positivity) j2
 refine z.trans ?_;have ho:((4*(M*N):ℕ):ℝ)=4*((M*N:ℕ):ℝ):=by push_cast;ring
 simpa only [ho] using js
theorem qfy_comp_subexp {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1)
   (h0x:q7f Θ) (Ch C_eta:ℕ) (hCh:1<=Ch) (hCeta:4<=C_eta)
   {C_alpha C_beta:ℝ} (bi:0<=C_alpha) (hf:0<=C_beta) (A:ℝ) :
   let k:ℕ:=⌈20*(max A 0+4*(C_beta+1)+2+6)⌉₊+10
   ∃ A0:ℝ,0<=A0/\∃ x0:ℕ,16<=x0/\∀ x h M N:ℕ,∀ J:Finset ℕ,∀ α β:ℕ->ℂ,∀ j:ℤ,x0<=x->1<=h->h<=Ch*x->1<=M->1<=N->x<=C_eta*(M*N)->M*N<=2*x->((M*N:ℕ):ℝ)^(q0z Θ/2)<=(M:ℝ)->((M*N:ℕ):ℝ)^(q0z Θ/2)<=(N:ℝ)->J∈(qi (q6j x)).powersetCard (3*k)->(∀ m∈q8 M (2*M),‖α m‖<=C_alpha)->(∀ m∈q8 M (2*M),α m≠0->m.Coprime h/\∀ p∈m.primeFactors,q1n x< p)->(∀ n∈q8 N (2*N),‖β n‖<=(q3 ((M*N:ℕ):ℝ))^C_beta)->(∀ n∈q8 N (2*N),β n≠0->n.Coprime h/\∀ p∈n.primeFactors,q1n x< p)->‖q5c_comp x h k J M N α β j A0‖<=((M*N:ℕ):ℝ)*(2:ℝ)^j*(q3 ((M*N:ℕ):ℝ))^(-A):=by
 let A_pos:ℝ:=max A 0;let C_exp:ℝ:=C_beta+1;let E0:ℝ:=A_pos+4*C_exp+2;let A0:ℝ:=E0+7;intro k;have hk_def:k=⌈20*(E0+6)⌉₊+10:=rfl;let δ0:ℝ:=q0z Θ/4;let c_crude:ℝ:=(k:ℝ)+3*A0+10;have j1:0<=A_pos:=vf A 0;have c1:0<=C_exp:=by dsimp[C_exp];linarith only [hf]
 have hE0:0<=E0:=by dsimp[E0];linarith only [j1,c1]
 have bb:0<=A0:=by dsimp[A0];linarith only [hE0]
 have cv:1<=k:=by rw[hk_def];omega
 have h16:10<=k:=by rw[hk_def];omega
 have h0:0< δ0:=by dsimp[δ0];have hdp:=qb4 hΘhi;linarith only [hdp]
 have ht:δ0<=1:=by dsimp[δ0];have hdl:=qm3 hΘlo;linarith only [hdl]
 have hcc:(2/5:ℝ)*(k:ℝ)+3*A0< c_crude:=by dsimp[c_crude];linarith only [qf (α:=ℝ) k]
 have h03:0<=c_crude:=c9 (by positivity) hcc.le
 have h04:2/5+2*(E0+5)<(k:ℝ)/10:=by
   have h1:20*(E0+6)<=(⌈20*(E0+6)⌉₊:ℝ):=Nat.le_ceil _;have h0o:(k:ℝ)=(⌈20*(E0+6)⌉₊:ℝ)+10:=(by rw[hk_def];push_cast;ring);linarith only [h1,h0o]
 obtain ⟨up,_,g1⟩:=q56 hΘlo hΘhi h0x;obtain ⟨C_rem,c2,h11⟩:=qff h0 ht;obtain ⟨C_br,h06,hBr⟩:=qjj h0 ht
 let Ch_eff:ℕ:=C_eta*Ch
 have hCh_eff:1<=Ch_eff:=Nat.mul_pos (by omega) hCh
 obtain ⟨L0,e1,w2⟩:=qne (k:=k) (Ch:=Ch_eff) (δ0:=δ0)
   (C_alpha:=C_alpha) (C_beta:=C_beta) (A_pos:=A_pos) (C_exp:=C_exp) (E0:=E0) (A0:=A0)
   (c_crude:=c_crude) (C_rem:=C_rem) (C_br:=C_br) (C_hat:=q4y.C_hat)
   h0 hf j1 (by dsimp[C_exp];linarith only [hf]) hE0 bb hcc h04 c2 h06 q4y.hC_hat
 let L_cut:ℝ:=max (2*L0) (2*q3 (C_eta:ℝ)); let x0:ℕ:=max (max up 64) (max (C_eta*C_eta*Ch_eff+1) (⌈qb L_cut⌉₊+1));refine ⟨A0,bb,x0,by dsimp[x0];omega,?_⟩
 intro x h M N J α β j hx hh hCh_x hM hN hMN_lo hMN_hi hM_ge hN_ge hJ hα_bd hα_supp hβ_bd hβ_supp;have he:16<=x:=by dsimp[x0] at hx;omega
 have h05:up<=x:=by dsimp[x0] at hx;omega
 have h1i:C_eta*C_eta*Ch_eff+1<=x:=by dsimp[x0] at hx;omega
 have h1g:⌈qb L_cut⌉₊+1<=x:=by dsimp[x0] at hx;omega
 have h0s:(0:ℝ)<(x:ℝ):=by exact_mod_cast (by omega:0< x)
 have ha:(0:ℝ)<((M*N:ℕ):ℝ):=wc.mpr (yf hM hN);set Lx:ℝ:=q3 (x:ℝ);set L:ℝ:=q3 ((M*N:ℕ):ℝ);set Y:ℝ:=(2:ℝ)^j
 have vu_cut:L_cut<=Lx:=by{
have h6:qb L_cut<=(x:ℝ):=
  (Nat.le_ceil _).trans (by exact_mod_cast (by omega:⌈qb L_cut⌉₊<=x))
calc L_cut=q3 (qb L_cut):=(cm _).symm
  _ <=Lx:=we (z1 _) h6}
 have vu:2*L0<=Lx:=(le_max_left _ _).trans vu_cut
 have vuc:2*q3 (C_eta:ℝ)<=Lx:=(le_max_right _ _).trans vu_cut
 have js:8<=Lx:=by linarith only [e1,vu]
 have ji:=qnv he hCeta hMN_lo hMN_hi js vuc;have wt:L0<=L:=by linarith only [vu,ji.1]
 have h7:=w2 L wt;have hL64:64<=L:=h7.hL64;have hL2:2<=L:=by linarith only [hL64]
 have jb:1<=L:=by linarith only [hL64]
 have h8:0< L:=by linarith only [hL64]
 have k1:0< Y:=by dsimp[Y];positivity
 by_cases hq:∀ a∈jx x h k J,jv j a=0
 . rw[qca (by omega:1<=x) hh hM hN J α β j A0 hq,gr]
   positivity
 push Not at hq
 obtain ⟨a0,ha0,h0m⟩:=hq;have h0f:J⊆qi (q6j x):=(qh.mp hJ).1;have ja:J.card=3*k:=(qh.mp hJ).2;have o:(q0i J k).card=k:=qb3 ja;have h4:∀ j0∈q0i J k,j0< q6j x:=fun j0 hj0=>vv.mp (h0f (q5m ja hj0))
 have hCh_le_x:Ch<=x:=by
   have h1:Ch<=Ch_eff:=Nat.le_mul_of_pos_left Ch (by omega)
   have h2:Ch_eff<=C_eta*C_eta*Ch_eff:=Nat.le_mul_of_pos_left Ch_eff (Nat.mul_pos (by omega) (by omega))
   omega
 have h0n:h<=x^2:=by
   rw[sq];exact hCh_x.trans (yw x hCh_le_x)
 have hb:∀ j0∈q0i J k,(1/8:ℝ)<=∑ p∈q02 x h j0,(1/(p:ℝ))/\(∑ p∈q02 x h j0,(1/(p:ℝ)))<=3:=fun j0 hj0=>g1 x h h05 hh h0n j0 (h4 j0 hj0)
 have c4:∀ j0∈q0i J k,0< ∑ p∈q02 x h j0,(1/(p:ℝ)):=fun j0 hj0=>
   y6 (by norm_num) (hb j0 hj0).1
 have vw:=qg6 he J o h4 c4 ha0 h0m;have jt:(1/2:ℝ)*L<=Lx:=by linarith only [ji.2]
 have f5:Lx<=2*L:=by linarith only [ji.1]
 have hl:(1/2:ℝ)*L^(1/10:ℝ)<=Lx^(1/10:ℝ):=
   (qj8 h8.le (by norm_num) (by norm_num)).trans
     (z2 (by positivity) jt (by norm_num))
 have h9:Lx^(1/5:ℝ)<=2*L^(1/5:ℝ):=
   (z2 (by linarith only [js]) f5 (by norm_num)).trans
     (qh2 h8.le (by norm_num) (by norm_num))
 have wv:(1/2:ℝ)*L^(3/10:ℝ)<=Lx^(3/10:ℝ):=
   (qj8 h8.le (by norm_num) (by norm_num)).trans
     (z2 (by positivity) jt (by norm_num))
 have va:(1/4:ℝ)*qb (5*L^(1/10:ℝ))<=Y:=by{
have u3:(10:ℝ)<=(k:ℝ):=by exact_mod_cast h16
have h14:5*L^(1/10:ℝ)<=(k:ℝ)*Lx^(1/10:ℝ):=by
  have d3:0<=L^(1/10:ℝ):=vg h8.le _;nlinarith only [u3,hl,d3]
exact (q5 (w9.mpr h14) (by norm_num)).trans vw.1}
 have k0:Y<=qb (2*(k:ℝ)*L^(1/5:ℝ)):=by
   refine vw.2.trans (w9.mpr ?_);have hm:=q5 h9 (qf (α:=ℝ) k);linarith only [hm]
 have h07:1<=L^(5*A0):=y9 jb (by linarith only [bb])
 have hY1:1<=Y:=by linarith only [h07,va,h7.hY_big,qf (α:=ℝ) Ch_eff]
 have uv:4*(Ch_eff:ℝ)< Y:=by linarith only [h07,va,h7.hY_big]
 have w0:5*Y<(q1n x:ℝ):=by{
have h0l:qb (Lx^(3/10:ℝ))-1<(q1n x:ℝ):=by unfold q1n;linarith only [gb (qb (Lx^(3/10:ℝ)))]
have h0a:(6:ℝ)<=qb 2:=by
  have h2:=kv (by norm_num:(0:ℝ)<=2) 4
  simp[nh,wa] at h2;norm_num at h2;linarith only [h2]
have e2:1<=L^(1/5:ℝ):=y9 jb (by norm_num)
have ct:2+2*(k:ℝ)*L^(1/5:ℝ)<=Lx^(3/10:ℝ):=by
  have h6:2+2*(k:ℝ)*L^(1/5:ℝ)<=2*((k:ℝ)+1)*L^(1/5:ℝ):=(by nlinarith only [e2]);linarith only [h6,h7.hZ_cut,wv]
have h51:5*Y+1<=qb (Lx^(3/10:ℝ)):=
  calc 5*Y+1<=6*Y:=by linarith only [hY1]
   _ <=qb 2*qb (2*(k:ℝ)*L^(1/5:ℝ)):=ql h0a k0 k1.le (by positivity)
   _ = qb (2+2*(k:ℝ)*L^(1/5:ℝ)):=(bx _ _).symm
   _ <=qb (Lx^(3/10:ℝ)):=w9.mpr ct
linarith only [h51,h0l]}
 have hn:(1/2:ℝ)<=q3 2:=by{
rw[jj (by norm_num)]
have hsq:(qb (1/2:ℝ))^2<=(2:ℝ)^2:=by
  rw[sq,<-bx,show (1/2:ℝ)+1/2=1 by norm_num]
  have he1:=bn;norm_num;linarith only [he1]
nlinarith only [hsq,z1 (1/2:ℝ)]}
 have z:0< q3 2:=by linarith only [hn]
 have hu:q3 2<=1:=by
   rw[ea (by norm_num)];linarith only [dg (1:ℝ)]
 set J_aux:ℕ:=⌊L^(1/10:ℝ)⌋₊;set D_cnt:ℕ:=⌈(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)/q3 2⌉₊+1;set R_target:ℕ:=max 16 (⌈14*(k:ℝ)*L^(3/10:ℝ)/q3 2⌉₊+1);set R_pow:ℕ:=Nat.clog 2 R_target;set R:ℕ:=2^R_pow;set P:=q3s (by omega:1<=x) J o c4
 set l:ℕ->Mod8bDynCfg:=fun D_idx=>
   { x:=x,h:=h,k:=k,M:=M,N:=N,J_aux:=J_aux,R_pow:=R_pow,D_idx:=D_idx,
     hx:=he,hh:=hh,hk:=cv,hM:=hM,hN:=hN,P:=P,
     hV_eq:=fun _=>rfl,hPoolCopH:=fun _ _ hp=>q5k hp,
     j:=j,A0:=A0,L:=L,hL:=hL2,b:=q4y,α:=α,β:=β }
 have h0e:L^(1/10:ℝ)<=(J_aux+1:ℝ):=(gb (L^(1/10:ℝ))).le;have h3:(J_aux:ℝ)<=L^(1/10:ℝ):=zu (by positivity)
 have h0d:(J_aux+1:ℝ)<=2*L^(1/10:ℝ):=by{
have h10:(1:ℝ)<=L^(1/10:ℝ):=y9 jb (by norm_num)
linarith only [h3,h10]}
 have j2:(D_cnt:ℝ)<=L:=by{
dsimp[D_cnt];push_cast;have vi:L^(1/10:ℝ)*L^(1/5:ℝ)=L^(3/10:ℝ):=(by rw[<-vh h8];congr 1;norm_num)
have h1b:(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)/q3 2<=4*(k:ℝ)*L^(3/10:ℝ):=by{
rw[vy z]
calc (k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)
  <= (k:ℝ)*L^(1/10:ℝ)*(2*L^(1/5:ℝ)):=
      ql (q5 h3 (qf _)) h9 (by positivity) (by positivity)
 _ = 2*(k:ℝ)*L^(3/10:ℝ):=by rw[<-vi];ring
 _ <=4*(k:ℝ)*L^(3/10:ℝ)*q3 2:=by{
have d1:0<=(k:ℝ)*L^(3/10:ℝ):=(by positivity);nlinarith only [hn,d1]}}
have vc:=cb (by positivity:(0:ℝ)<=(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)/q3 2)
have h5:1<=L^(3/10:ℝ):=y9 jb (by norm_num)
linarith only [h1b,vc,h5,h7.hD_cnt]}
 have h0y:16<=R:=c9 (vk _ _) (Nat.le_pow_clog (by norm_num:1<2) R_target)
 have u1:(R_target:ℝ)<=(R:ℝ):=by exact_mod_cast (Nat.le_pow_clog (by norm_num:1<2) R_target)
 have h0j:L^(1/10:ℝ)<=(R:ℝ):=by{
have h6:14*(k:ℝ)*L^(3/10:ℝ)/q3 2<=(R_target:ℝ):=(Nat.le_ceil _).trans (kn.mpr (c9 (Nat.le_succ _) (vf 16 _)));have b4:L^(1/10:ℝ)<=L^(3/10:ℝ):=qg jb (by norm_num)
have h3':L^(3/10:ℝ)<=14*(k:ℝ)*L^(3/10:ℝ)/q3 2:=by
  rw[wd z];have u3:(1:ℝ)<=(k:ℝ):=(by exact_mod_cast cv);nlinarith only [u3,hu,vg h8.le (3/10:ℝ)]
linarith only [h6,b4,h3',u1]}
 have hR_le:(R:ℝ)<=L^(7/20:ℝ):=by{
have h0i:R<=2*R_target:=by{
dsimp[R]
cases hRp:R_pow with
| zero=>dsimp[R_target];omega
| succ m=>
 have hlt:2^m< R_target:=by
  by_contra hle;push Not at hle;have h1r:=(Nat.clog_le_iff_le_pow (by norm_num:1<2)).mpr hle
  dsimp[R_pow] at hRp;omega
 rw[pow_succ];omega}
have vc:=cb (by positivity:(0:ℝ)<=14*(k:ℝ)*L^(3/10:ℝ)/q3 2)
have h13:14*(k:ℝ)*L^(3/10:ℝ)/q3 2<=28*(k:ℝ)*L^(3/10:ℝ):=by
  rw[vy z];have d1:0<=(k:ℝ)*L^(3/10:ℝ):=(by positivity);nlinarith only [hn,d1]
have g2:(R_target:ℝ)<=(28*(k:ℝ)+18)*L^(3/10:ℝ):=by
  have h5:1<=L^(3/10:ℝ):=y9 jb (by norm_num)
  have h0p:(0:ℝ)<=(k:ℝ):=qf _;dsimp[R_target];push_cast;exact ty (by nlinarith only [h5,h0p]) (by nlinarith only [vc,h13,h5])
have h0z:(R:ℝ)<=2*(R_target:ℝ):=(by exact_mod_cast h0i);linarith only [h0z,g2,h7.hR_le]}
 have dt:∀ d:ℕ,(∀ i:Fin k,∀ p,p ∣ d->p∈P.pool i->True)->(d:ℝ)<=(∏ i:Fin k,(⌊qb (2*q12 x (q4k J o i))⌋₊:ℝ)^J_aux)->(d:ℝ)<(2:ℝ)^D_cnt:=fun d _ hd=>by{
have b0:(∏ i:Fin k,(⌊qb (2*q12 x (q4k J o i))⌋₊:ℝ)^J_aux)<=qb ((k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)):=by{
calc _ <=∏ _i:Fin k,(qb (Lx^(1/5:ℝ)))^J_aux:=
      f0 (fun _ _=>by positivity) fun i _=>
       qp (qf _)
        ((zu (z1 _).le).trans (w9.mpr (q57 he (h4 _ (q4v J o i))))) _
 _ = ((qb (Lx^(1/5:ℝ)))^J_aux)^k:=by rw[zr,wj,wn]
 _ = qb ((k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)):=by rw[<-gd,<-gd];congr 1;ring}
have d2:(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)<(D_cnt:ℝ)*q3 2:=by
  have h6:(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)/q3 2<(D_cnt:ℝ):=(by dsimp[D_cnt];push_cast;linarith only [Nat.le_ceil ((k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)/q3 2)]);exact (ma z).mp h6
have h08:(2:ℝ)^D_cnt=qb ((D_cnt:ℝ)*q3 2):=by
  rw[wy,rz,cl (by norm_num),qq]
rw[h08];exact sv (hd.trans b0) (od.mpr d2)}
 set pMin:ℝ:=qb (Lx^(1/10:ℝ));set pMax:ℕ:=⌊qb (Lx^(1/5:ℝ))⌋₊;have hv:qb ((1/2:ℝ)*L^(1/10:ℝ))<=pMin:=w9.mpr hl;have hr:∀ j0∈q0i J k,∀ p∈q02 x h j0,pMin<=(p:ℝ):=fun j0 hj0 p hp=>(q6e he (h4 j0 hj0) hp).2.2.1;have h0g:∀ i:Fin k,∀ p∈P.pool i,pMin<=(p:ℝ):=fun i p hp=>hr _ (q4v J o i) p hp;have h01:∀ i:Fin k,(1/8:ℝ)<=P.V i:=fun i=>(hb _ (q4v J o i)).1;have h00:∀ i:Fin k,P.V i<=3:=fun i=>(hb _ (q4v J o i)).2
 have u2:‖q5c_comp x h k J M N α β j A0 - ∑ D_idx∈qi D_cnt,q2c (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).fD
       (q0k (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).TD (l D_idx).fD)/
       ((l D_idx).D:ℂ)‖<=(1/4:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos):=
   qm1 (J_aux:=J_aux) (R_pow:=R_pow) (D_cnt:=D_cnt) (Ch:=Ch_eff)
     he hh cv hM hN J o h4 hb α β j h7 hf j1 bb hY1 k0 w0
     h3 dt hv hr hα_bd hβ_bd hα_supp hβ_supp
 set x_ag:ℝ:=(Ch_eff:ℝ)*(x:ℝ);set G:Mod8bGrid:=q65 x_ag δ0;set lam:Fin k->ℝ:=fun i=>q12 x (q4k J o i);set lamMin:ℝ:=Lx^(1/10:ℝ)
 have hg:16<=x_ag:=by{
dsimp[x_ag];have ho:(1:ℝ)<=(Ch_eff:ℝ):=by exact_mod_cast hCh_eff
have h1d:(16:ℝ)<=(x:ℝ):=(by exact_mod_cast he);nlinarith only [ho,h1d]}
 have hw:qb (L/2)<=x_ag:=by{
have h0r:qb (L/2)<=(x:ℝ):=by
  rw[<-cl h0s];exact w9.mpr (by linarith only [jt])
have ho:(1:ℝ)<=(Ch_eff:ℝ):=(by exact_mod_cast hCh_eff);dsimp[x_ag];nlinarith only [h0r,ho,z1 (L/2)]}
 have hy:x_ag<=((M*N:ℕ):ℝ)^2:=by{
have h0t:(C_eta:ℝ)*(Ch_eff:ℝ)<=((M*N:ℕ):ℝ):=by
  have h1a:C_eta*(C_eta*Ch_eff)<=C_eta*(M*N):=by nlinarith only [h1i, hMN_lo]
  have h1b:C_eta*Ch_eff<=M*N:=Nat.le_of_mul_le_mul_left h1a (by omega)
  exact_mod_cast h1b
have vs:(x:ℝ)<=(C_eta:ℝ)*((M*N:ℕ):ℝ):=(by exact_mod_cast hMN_lo);dsimp[x_ag]
calc (Ch_eff:ℝ)*(x:ℝ)<=(Ch_eff:ℝ)*((C_eta:ℝ)*((M*N:ℕ):ℝ)):=q5 vs (qf _)
  _ = ((C_eta:ℝ)*(Ch_eff:ℝ))*((M*N:ℕ):ℝ):=by ring
  _ <=((M*N:ℕ):ℝ)*((M*N:ℕ):ℝ):=q7 h0t ha.le
  _ = ((M*N:ℕ):ℝ)^2:=(sq _).symm}
 have hi:x_ag^δ0<=(M:ℝ):=by{
calc x_ag^δ0<=(((M*N:ℕ):ℝ)^2)^δ0:=z2 (by linarith only [hg]) hy h0.le
  _ = ((M*N:ℕ):ℝ)^(q0z Θ/2):=by rw[<-qq,<-z3 ha.le];congr 1;dsimp[δ0];ring
  _ <=(M:ℝ):=hM_ge}
 have hj:x_ag^δ0<=(N:ℝ):=by{
calc x_ag^δ0<=(((M*N:ℕ):ℝ)^2)^δ0:=z2 (by linarith only [hg]) hy h0.le
  _ = ((M*N:ℕ):ℝ)^(q0z Θ/2):=by rw[<-qq,<-z3 ha.le];congr 1;dsimp[δ0];ring
  _ <=(N:ℝ):=hN_ge}
 have hz:2<=x_ag^δ0:=by{
have h6:qb (δ0*(L/2))<=x_ag^δ0:=by
  rw[show δ0*(L/2)=(L/2)*δ0 by ring,rz]
  exact z2 (z1 _).le hw h0.le
have h1e:(1:ℝ)<=δ0*(L/2):=(by linarith only [h7.hδL]);linarith only [h6,h1e,dg (δ0*(L/2))]}
 have h0c:∀ D_idx∈qi D_cnt,‖q2c (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).fD
       (q0k (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).TD (l D_idx).fD)/
       ((l D_idx).D:ℂ)‖<=(1/2:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos-1):=fun D_idx hDmem=>by
   have h0w:D_idx< D_cnt:=vv.mp hDmem
   have hD1:1<=(l D_idx).D:=by{
change (1:ℝ)<=(2:ℝ)^D_idx;exact gi (by norm_num)}
   have vt:(l D_idx).D*(l D_idx).Y<=qb (7*(k:ℝ)*L^(3/10:ℝ)):=by{
change (2:ℝ)^D_idx*Y<=qb (7*(k:ℝ)*L^(3/10:ℝ))
have kd:(D_idx:ℝ)<=(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)/q3 2+1:=by
 have h6:D_idx<=⌈(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)/q3 2⌉₊:=(by dsimp[D_cnt] at h0w;omega);exact (kn.mpr h6).trans (cb (by positivity)).le
have dq:(2:ℝ)^D_idx<=qb (5*(k:ℝ)*L^(3/10:ℝ)):=by{
have h2p:(2:ℝ)^D_idx=qb ((D_idx:ℝ)*q3 2):=by
 rw[wy,rz,cl (by norm_num),qq]
rw[h2p];apply w9.mpr;have vi:L^(1/10:ℝ)*L^(1/5:ℝ)=L^(3/10:ℝ):=(by rw[<-vh h8];congr 1;norm_num)
have h6:(D_idx:ℝ)*q3 2<=(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)+q3 2:=by
 have hm:=q7 kd z.le;rwa[lk,div_mul_cancel₀ _ z.ne',zf] at hm
have b4:(k:ℝ)*(J_aux:ℝ)*Lx^(1/5:ℝ)<=2*(k:ℝ)*L^(3/10:ℝ):=by
 calc _ <=(k:ℝ)*L^(1/10:ℝ)*(2*L^(1/5:ℝ)):=
       ql (q5 h3 (qf _)) h9 (by positivity) (by positivity)
     _ = 2*(k:ℝ)*L^(3/10:ℝ):=by rw[<-vi];ring
have h5:1<=L^(3/10:ℝ):=y9 jb (by norm_num)
have u3:(1:ℝ)<=(k:ℝ):=(by exact_mod_cast cv);nlinarith only [h6,b4,hu,h5,u3]}
have h02:Y<=qb (2*(k:ℝ)*L^(3/10:ℝ)):=k0.trans (w9.mpr (q5
  (qg jb (by norm_num)) (by positivity)))
calc (2:ℝ)^D_idx*Y<=qb (5*(k:ℝ)*L^(3/10:ℝ))*qb (2*(k:ℝ)*L^(3/10:ℝ)):=
      ql dq h02 k1.le (by positivity)
 _ = qb (7*(k:ℝ)*L^(3/10:ℝ)):=by rw[<-bx];congr 1;ring}
   have w1:((l D_idx).D*(l D_idx).Y)^(1/(2*((l D_idx).R:ℝ)))<=2:=by{
have h1f:(0:ℝ)<(R:ℝ):=wc.mpr (by omega)
have f6:14*(k:ℝ)*L^(3/10:ℝ)/q3 2<=(R:ℝ):=((Nat.le_ceil _).trans (kn.mpr (c9 (Nat.le_succ _) (vf 16 _)))).trans u1
have cs:7*(k:ℝ)*L^(3/10:ℝ)*(1/(2*(R:ℝ)))<=q3 2:=by
 rw[pw,vy (by positivity)]
 have h19:=(vy z).mp f6;have d1:0<=(k:ℝ)*L^(3/10:ℝ):=(by positivity);linarith only [h19,d1]
calc ((l D_idx).D*(l D_idx).Y)^(1/(2*(R:ℝ)))
  <= (qb (7*(k:ℝ)*L^(3/10:ℝ)))^(1/(2*(R:ℝ))):=
      z2 (qs (l D_idx).D_pos.le (l D_idx).Y_pos.le) vt (by positivity)
 _ = qb (7*(k:ℝ)*L^(3/10:ℝ)*(1/(2*(R:ℝ)))):=(rz _ _).symm
 _ <=qb (q3 2):=w9.mpr cs
 _ = 2:=cl (by norm_num)}
   have k2:(M:ℝ)<=(l D_idx).A_box:=by{
change (M:ℝ)<=(l D_idx).D*Y*(M:ℝ);have h0v:1<=(l D_idx).D*Y:=(by nlinarith only [hD1,hY1]);nlinarith only [h0v,qf (α:=ℝ) M]}
   have h15:(h:ℝ)<(l D_idx).A_box*(l D_idx).B_box:=by{
change (h:ℝ)<((l D_idx).D*Y*(M:ℝ))*(N:ℝ)
have h6:(h:ℝ)<=4*(Ch_eff:ℝ)*((M*N:ℕ):ℝ):=by
 have ho:(h:ℝ)<=(Ch:ℝ)*(x:ℝ):=(by exact_mod_cast hCh_x)
 have vs:(x:ℝ)<=(C_eta:ℝ)*((M*N:ℕ):ℝ):=(by exact_mod_cast hMN_lo)
 have hce:(Ch_eff:ℝ)=(C_eta:ℝ)*(Ch:ℝ):=by dsimp[Ch_eff];push_cast;ring
 nlinarith only [ho,vs,hce,qf (α:=ℝ) Ch,qf (α:=ℝ) C_eta,ha]
have b4:4*(Ch_eff:ℝ)*((M*N:ℕ):ℝ)< Y*((M*N:ℕ):ℝ):=mul_lt_mul_of_pos_right uv ha;have h3':Y*((M*N:ℕ):ℝ)<=(l D_idx).D*Y*((M*N:ℕ):ℝ):=(by nlinarith only [hD1,b9 k1 ha]);have h4':(l D_idx).D*Y*((M*N:ℕ):ℝ)=((l D_idx).D*Y*(M:ℝ))*(N:ℝ):=(by push_cast;ring);linarith only [h6,b4,h3',h4']}
   have ab:(pMax:ℝ)<=qb (2*L^(1/5:ℝ)):=(zu (z1 _).le).trans (w9.mpr h9);have ug:∀ i:Fin k,∀ p∈P.pool i,p<=pMax:=fun i p hp=>Nat.le_floor (q6e he (h4 _ (q4v J o i)) hp).2.2.2
   have v3:((∏ i:Fin k,(P.pool i).card:ℕ):ℝ)<=qb (2*(k:ℝ)*L^(1/5:ℝ)):=by{
rw[d4]
calc ∏ i:Fin k,((P.pool i).card:ℝ)
  <= ∏ _i:Fin k,qb (2*L^(1/5:ℝ)):=f0 (fun _ _=>qf _) fun i _=>(qes x h (q4k J o i)).trans
        (w9.mpr ((q57 he (h4 _ (q4v J o i))).trans h9))
 _ = (qb (2*L^(1/5:ℝ)))^k:=by rw[zr,wj,wn]
 _ = qb (2*(k:ℝ)*L^(1/5:ℝ)):=by rw[<-gd];congr 1;ring}
   have a4:∀ i1 i2:Fin k,i1< i2->8*lam i1<=lam i2:=fun i1 i2 hlt=>by{
dsimp[lam];unfold q12;have h0q:=qpk ja o hlt
have h1c:(8:ℝ)*(2:ℝ)^(q4k J o i1)<=(2:ℝ)^(q4k J o i2):=by
 calc (8:ℝ)*(2:ℝ)^(q4k J o i1)
      = (2:ℝ)^(q4k J o i1+3):=by rw[pow_add];norm_num;ring
  _ <=(2:ℝ)^(q4k J o i2):=gg (by norm_num) h0q
have d3:0<=Lx^(1/10:ℝ):=vg (by linarith only [js]) _
nlinarith only [h1c,d3]}
   have uf:∀ i:Fin k,lamMin<=lam i:=fun i=>by{
dsimp[lamMin,lam];unfold q12;have h6:(1:ℝ)<=(2:ℝ)^(q4k J o i):=gi (by norm_num)
have d3:0<=Lx^(1/10:ℝ):=vg (by linarith only [js]) _
nlinarith only [h6,d3]}
   exact qh4 (l D_idx) G lam (Ch:=Ch_eff) (pMax:=pMax)
     (x_ag:=x_ag) (δ0:=δ0) (C_alpha:=C_alpha) (C_beta:=C_beta) (A_pos:=A_pos)
     (C_exp:=C_exp) (E0:=E0) (c_crude:=c_crude) (C_rem:=C_rem) (C_br:=C_br)
     (pMin:=pMin) (lamMin:=lamMin) h7 h0 ht bi hf j1 c1
     hE0 bb h03 c2 h06 rfl rfl rfl hg hw
     (by
      change (h:ℝ)<=2*((Ch_eff:ℝ)*(x:ℝ))
      have h6:(h:ℝ)<=(Ch:ℝ)*(x:ℝ):=(by exact_mod_cast hCh_x)
      have hle_c:(Ch:ℝ)<=(Ch_eff:ℝ):=by exact_mod_cast Nat.le_mul_of_pos_left Ch (by omega)
      have h6':(h:ℝ)<=(Ch_eff:ℝ)*(x:ℝ):=by nlinarith only [h6,hle_c,h0s]
      linarith only [h6',hg])
     (hz.trans (hi.trans k2)) (hz.trans hj)
     (hi.trans k2) hj h15 h0y hR_le h0j h0e h0d hD1 va k0
     vt w1 h01 h00 hv (fun i p=>h0g i p.1 p.2) ab ug
     v3 (fun i=>by dsimp[lam];unfold q12;positivity) a4
     (fun i=>qes x h (q4k J o i))
     (fun i p=>(q6e he (h4 _ (q4v J o i)) p.2).1)
     uf hl
     (fun v _=>qov (l D_idx) (by positivity) (by positivity)
      (fun m hm=>(hα_bd m hm).trans (vk _ _)) hβ_bd v)
     h11 hBr
 have c3:‖∑ D_idx∈qi D_cnt,q2c (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).fD
      (q0k (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).TD (l D_idx).fD)/
      ((l D_idx).D:ℂ)‖<=(1/2:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos):=by
   have v1:L*L^(-A_pos-1)=L^(-A_pos):=by{
calc L*L^(-A_pos-1)=L^(1:ℝ)*L^(-A_pos-1):=by rw[za]
 _ = L^(1+(-A_pos-1)):=by rw[<-vh h8]
 _ = L^(-A_pos):=by congr 1;ring}
   calc _ <=∑ D_idx∈qi D_cnt,‖q2c (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).fD
            (q0k (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).TD (l D_idx).fD)/
            ((l D_idx).D:ℂ)‖:=zh _ _
     _ <=∑ _D_idx∈qi D_cnt,((1/2:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos-1)):=qc h0c
     _ = (D_cnt:ℝ)*((1/2:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos-1)):=by rw[qz,ky,w4]
     _ <=L*((1/2:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos-1)):=
       q7 j2 (by positivity)
     _ = (1/2:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos):=by rw[<-v1];ring
 have h0h:q5c_comp x h k J M N α β j A0=(q5c_comp x h k J M N α β j A0 - ∑ D_idx∈qi D_cnt,q2c (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).fD (q0k (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).TD (l D_idx).fD)/((l D_idx).D:ℂ))+∑ D_idx∈qi D_cnt,q2c (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).fD
       (q0k (fun _ : (l D_idx).PhysState=>(l D_idx).κ_J) (l D_idx).TD (l D_idx).fD)/
       ((l D_idx).D:ℂ):=by ring
 have f4:L^(-A_pos)<=L^(-A):=
   qg jb (by dsimp[A_pos];linarith only [vk A 0])
 calc ‖q5c_comp x h k J M N α β j A0‖
     <= (1/4:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos)+(1/2:ℝ)*((M*N:ℕ):ℝ)*Y*L^(-A_pos):=by rw[h0h];exact (k9 _ _).trans (zb u2 c3)
   _ <=((M*N:ℕ):ℝ)*Y*L^(-A_pos):=by nlinarith only [b9 ha k1,vg h8.le (-A_pos)]
   _ <=((M*N:ℕ):ℝ)*Y*L^(-A):=q5 f4 (by positivity)
end KcSatheShift.MinorMinus
end
end Prop118MinorMinusBSec

end

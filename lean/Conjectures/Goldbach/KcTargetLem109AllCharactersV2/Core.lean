import Mathlib
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.FareyHyperbolaRectangles

/- Exact accepted source, original lines 1-1879, closed at GoldbachQuasiRh.
Source: Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift
Official LF SHA256: 5d84a89c2947a26476d954611268767d4790f2428bdc7f6ca98b26cf5bbd9abe
Copied without changing any declaration or proof. The added notice is the only change.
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
alias q5:=mul_le_mul_of_nonneg_left
alias q7:=mul_le_mul_of_nonneg_right
alias ql:=mul_le_mul
alias qm:=div_le_div_of_nonneg_right
alias qp:=pow_le_pow_left₀
alias qs:=mul_nonneg
alias qt:=congrArg
alias qu:=if_neg
alias v6:=dvd_mul_right
alias v7:=norm_nonneg
alias v8:=if_pos
alias vf:=le_max_right
alias vk:=le_max_left
alias vn:=norm_mul
alias vy:=div_le_iff₀
alias vz:=abs_of_nonneg
alias w3:=lt_of_lt_of_eq
alias w4:=nsmul_eq_mul
alias w8:=mul_assoc
alias wd:=le_div_iff₀
alias wh:=mul_one
alias wi:=abs_of_pos
alias wm:=zero_le_one
alias wy:=mul_comm
alias z4:=sq_nonneg
alias z7:=div_eq_mul_inv
alias z9:=abs_nonneg
alias zb:=add_le_add
alias zf:=one_mul
alias zh:=norm_sum_le
alias zk:=mul_zero
alias zn:=zero_mul
alias zo:=le_rfl
alias y6:=lt_of_lt_of_le
alias yb:=dvd_mul_of_dvd_right
alias yd:=div_le_div_of_nonneg_left
alias yx:=div_nonneg
alias gg:=pow_le_pow_right₀
alias gh:=one_div_le_one_div_of_le
alias gi:=one_le_pow₀
alias gj:=pow_nonneg
alias gk:=abs_mul
alias gm:=div_le_one
alias gr:=norm_zero
alias gs:=div_le_div_iff₀
alias gw:=mul_ne_zero
alias gz:=dvd_mul_left
alias b5:=measurableSet_Ioi
alias b6:=mul_pow
alias b9:=mul_pos
alias bg:=true_and
alias c9:=le_trans
alias cg:=mul_le_of_le_one_right
alias cy:=absurd
alias d5:=abs_le
alias d6:=mul_left_cancel₀
alias dc:=dif_pos
alias dd:=map_mul
alias de:=one_div
alias dk:=add_zero
alias dx:=mul_le_of_le_one_left
alias fe:=mul_div_assoc
alias ff:=mul_le_one₀
alias fj:=inv_mul_cancel₀
alias fk:=add_nonneg
alias fl:=inv_nonneg
alias fr:=dvd_mul_of_dvd_left
alias fu:=abs_div
alias fx:=min_le_right
alias k9:=norm_add_le
alias ki:=lt_of_le_of_ne
alias kk:=le_mul_of_one_le_left
alias kl:=max_eq_right
alias kp:=map_intCast
alias kq:=smul_eq_mul
alias ks:=sub_self
alias l8:=div_eq_inv_mul
alias l9:=inv_le_comm₀
alias la:=min_le_left
alias lf:=abs_add_le
alias lg:=one_le_div
alias lk:=add_mul
alias ll:=dif_neg
alias ly:=mul_eq_zero
alias m7:=zero_add
alias ma:=div_lt_iff₀
alias mi:=abs_neg
alias mz:=sub_eq_zero
alias n3:=mul_left_comm
alias n8:=pow_pos
alias n9:=not_le
alias nb:=div_pos
alias nc:=map_natCast
alias nd:=mul_inv_cancel₀
alias nf:=norm_sub_le
alias ny:=le_mul_of_one_le_right
alias nz:=zero_dvd_iff
alias p6:=add_assoc
alias pl:=one_div_mul_cancel
alias pn:=sub_nonneg
alias pw:=mul_one_div
alias px:=one_div_pos
alias r4:=eq_sub_of_add_eq'
alias rd:=not_lt
alias rg:=neg_lt_zero
alias sb:=mul_add
alias sc:=norm_pow
alias sd:=sub_ne_zero
alias sk:=add_sub_cancel_left
alias sv:=lt_of_le_of_lt
alias sx:=one_le_mul_of_one_le_of_one_le
alias sz:=le_abs_self
alias td:=le_of_mul_le_mul_right
alias te:=not_le_of_gt
alias tm:=sq_pos_of_ne_zero
alias tv:=abs_zero
alias tx:=le_min
alias ty:=max_le
alias tz:=pow_ne_zero
alias u7:=mul_sub
alias ul:=max_eq_left
alias uz:=inv_mul_cancel
alias xe:=sq_pos_of_pos
alias xm:=add_comm
alias xn:=le_antisymm
alias xo:=norm_one
alias af:=norm_neg
alias ao:=sub_pos
alias es:=sub_add_cancel
alias ev:=div_pow
alias iz:=norm_div
alias o0:=sub_mul
alias os:=lt_trans
alias jm:=abs_one
alias jn:=inv_pos

namespace GoldbachQuasiRh
open Complex Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Classical Interval Topology ArithmeticFunction.Moebius
noncomputable section
private lemma qc7 (k:ℕ) :Summable (fun n:ℕ=>(((n+k:ℕ):ℝ)^2)⁻¹):=(summable_nat_add_iff (f:=fun n:ℕ=>((n:ℝ)^2)⁻¹) k).mpr
 (ah.mpr (by decide))
private lemma qgt :(∑' n:ℕ,(((n+2:ℕ):ℝ)^2)⁻¹)<=(3/4:ℝ):=by{
let u:ℕ->ℝ:=fun n=>((n+2:ℕ):ℝ)⁻¹
have l:(∑' n:ℕ,(((n+3:ℕ):ℝ)^2)⁻¹)<=(1/2:ℝ):=by{
apply le_of_tendsto' (qc7 3).hasSum.tendsto_sum_nat;intro n
calc
 _ <=∑ m∈qi n,(u m-u (m+1)):=by{
apply qc;intro m _;have v:0<(m:ℝ)+2:=(by positivity);have o:0<(m:ℝ)+3:=(by positivity)
calc
 _ <=(((m:ℝ)+2)*((m:ℝ)+3))⁻¹:=by
  rw[li,l4];apply inv_anti₀ (b9 v o);rw[pow_two];exact q7 (by linarith) o.le
 _ = _:=by
  simp only[u,li,b8,l4];rw[show (m:ℝ)+1+2=(m:ℝ)+3 by ring]
  field_simp [v.ne',o.ne'];ring}
 _ = u 0-u n:=jp u n
 _ <=_:=(sub_le_self _ (by dsimp[u];positivity)).trans_eq (by norm_num [u])}
have i:=(qc7 2).sum_add_tsum_nat_add 1
simp only[Finset.sum_range_one,Nat.zero_add,Nat.add_assoc,
 show (1+2:ℕ)=3 by decide,l4] at i
rw[<-i,show ((2:ℝ)^2)⁻¹=1/4 by norm_num]
linarith only [l]}
private lemma qei {q:ℕ} [NeZero q]
  (χ:DirichletCharacter ℂ q) {s:ℂ} (hs:2<=s.re) :
  ‖χ.LFunction s-1‖<=(3/4:ℝ):=by
 let term:ℕ->ℂ:=LSeries.term (fun n:ℕ=>χ (n:ZMod q)) s;have h2:1< s.re:=by linarith
 have v:Summable term:=χ.LSeriesSummable_of_one_lt_re h2;have l:χ.LFunction s=∑' n:ℕ,term n:=χ.LFunction_eq_LSeries h2
 have z:(∑ n∈qi 2,term n)=1:=by
  rw[show (2:ℕ)=1+1 by decide,nh,Finset.sum_range_one]
  simp[term]
 have o:=v.sum_add_tsum_nat_add 2;rw[z] at o;have i:Summable (fun n:ℕ=>term (n+2)):=(summable_nat_add_iff (f:=term) 2).mpr v
 have hTermNorm (n:ℕ):‖term (n+2)‖<=(((n+2:ℕ):ℝ)^2)⁻¹:=by{
dsimp[term];rw[LSeries.norm_term_eq,ite_eq_right (by omega:n+2≠0)]
have h4:(1:ℝ)<=((n+2:ℕ):ℝ):=by exact_mod_cast (by omega:1<=n+2)
have h1:(((n+2:ℕ):ℝ)^2)<=((n+2:ℕ):ℝ)^s.re:=by
 rw[<-qq];exact qg h4 (by simpa using hs)
calc
 ‖χ ((n+2:ℕ):ZMod q)‖/((n+2:ℕ):ℝ)^s.re
  <= 1/((n+2:ℕ):ℝ)^s.re:=
   qm (χ.norm_le_one _) (by positivity)
 _ <=1/(((n+2:ℕ):ℝ)^2):=
   yd wm (by positivity) h1
 _ = (((n+2:ℕ):ℝ)^2)⁻¹:=de _}
 have h3:χ.LFunction s-1=∑' n:ℕ,term (n+2):=by rw[l,<-o,sk]
 rw[h3]
 exact (norm_tsum_le_tsum_norm i.norm).trans
  ((i.norm.tsum_le_tsum hTermNorm (qc7 2)).trans qgt)
lemma q3x {q:ℕ} [NeZero q]
  (l:DirichletCharacter ℂ q) {s:ℂ} (hs:2<=s.re) :
  ‖l.LFunction s‖<=2:=by
 have h:=qei l hs;have i:‖l.LFunction s‖<=‖(1:ℂ)‖+‖l.LFunction s-1‖:=by simpa only [add_sub_cancel] using k9 (1:ℂ) (l.LFunction s-1)
 rw[xo] at i;linarith
lemma q5w {q:ℕ} [NeZero q]
  (i:DirichletCharacter ℂ q) {s:ℂ} (hs:2<=s.re) :
  (1/4:ℝ)<=‖i.LFunction s‖:=by
 have h:=qei i hs
 have l:(1:ℝ)<=‖i.LFunction s‖+‖i.LFunction s-1‖:=by{
calc
 (1:ℝ)=‖(1:ℂ)‖:=xo.symm
 _ = ‖i.LFunction s-(i.LFunction s-1)‖:=by ring_nf
 _ <=‖i.LFunction s‖+‖i.LFunction s-1‖:=nf _ _}
 linarith
lemma qdu {g:ℂ->ℂ} {R:ℝ} (hR:0< R)
  (hg:AnalyticOnNhd ℂ g (ball (0:ℂ) R))
  (v:∀ z∈ball (0:ℂ) R,g z≠0) :
  ∃ J:ℂ->ℂ,J 0=0/\(∀ z∈ball (0:ℂ) R,HasDerivAt J (logDeriv g z) z)/\(∀ z∈ball (0:ℂ) R,(J z).re=q3 ‖g z‖ - q3 ‖g 0‖):=by
 let U:Set ℂ:=ball 0 R
 have h3:DifferentiableOn ℂ (logDeriv g) U:=by
  intro z i;change DifferentiableWithinAt ℂ (fun w=>deriv g w/g w) U z;exact ((hg z i).deriv.differentiableAt.div (hg z i).differentiableAt (v z i)).differentiableWithinAt
 obtain ⟨J,h2,hJ⟩:=h3.isExactOn_ball.with_val_at 0 0;refine ⟨J,h2,hJ,?_⟩;let k:ℂ->ℂ:=fun z=>exp (-J z)*g z
 have hk (z:ℂ) (i:z∈U):HasDerivAt k 0 z:=by{
have hD:=(hJ z i).neg.cexp.mul (hg z i).differentiableAt.hasDerivAt
convert hD using 1
simp only[logDeriv_apply];field_simp [v z i];norm_num}
 have hc:(0:ℂ)∈U:=mem_ball_self hR
 have o:EqOn k (fun _=>g 0) U:=by{
refine isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
 (fun z i=>(hk z i).differentiableAt.differentiableWithinAt)
 (differentiableOn_const (g 0)) ?_ hc (by simp[k,h2])
intro z i;rw[(hk z i).deriv,deriv_const]}
 intro z i;have h0:=o i;change exp (-J z)*g z=g 0 at h0;have h1:exp (J z)*g 0=g z:=by rw[<-h0,<-w8,<-exp_add,add_neg_cancel,exp_zero,zf]
 have l:=qt norm h1;rw[vn,norm_exp] at l;have h4:=qt q3 l;rw[dv (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr (v 0 hc)),cm] at h4;linarith
lemma qgr {g:ℂ->ℂ} {c:ℂ} {R:ℝ} (hR:0< R)
  (hg:AnalyticOnNhd ℂ g (ball c R))
  (h2:∀ z∈ball c R,g z≠0) :
  ∃ J:ℂ->ℂ,J c=0/\(∀ z∈ball c R,DifferentiableAt ℂ J z)/\(∀ z∈ball c R,(J z).re=q3 ‖g z‖ - q3 ‖g c‖):=by
 let g0:ℂ->ℂ:=fun w=>g (c+w);have hmem (w:ℂ) (hw:w∈ball (0:ℂ) R):c+w∈ball c R:=by simpa[mem_ball,Complex.dist_eq] using hw
 have h1:AnalyticOnNhd ℂ g0 (ball (0:ℂ) R):=by
  intro w hw;exact (hg (c+w) (hmem w hw)).comp (analyticAt_const.add analyticAt_id)
 have l:∀ w∈ball (0:ℂ) R,g0 w≠0:=fun w hw=>h2 (c+w) (hmem w hw);obtain ⟨J0,v,h0,i⟩:=qdu hR h1 l;refine ⟨fun z=>J0 (z-c),by simp[v],?_,?_⟩
 . intro z hz;have o:z-c∈ball (0:ℂ) R:=(by simpa[mem_ball,Complex.dist_eq] using hz);exact (h0 (z-c) o).differentiableAt.comp z ((differentiableAt_id).sub (differentiableAt_const c))
 . intro z hz;have o:z-c∈ball (0:ℂ) R:=(by simpa[mem_ball,Complex.dist_eq] using hz);have h:=i (z-c) o;simpa[g0,add_sub_cancel] using h
lemma qej {J:ℂ->ℂ} {c:ℂ} {R A:ℝ}
  (hA:0< A) (hR:0< R) (hJ:DifferentiableOn ℂ J (ball c R))
  (h1:∀ z∈ball c R,(J z).re<=A) (o:J c=0)
  {w:ℂ} (hw:w∈ball c R) :
  ‖J w‖<=2*A*‖w-c‖/(R-‖w-c‖):=by
 let F:ℂ->ℂ:=fun u=>J (c+u);have hmem (u:ℂ) (hu:u∈ball (0:ℂ) R):c+u∈ball c R:=by simpa[mem_ball,Complex.dist_eq] using hu
 have hF:DifferentiableOn ℂ F (ball (0:ℂ) R):=by{
intro u hu
exact (hJ (c+u) (hmem u hu)).comp u
 ((differentiableAt_const c).add differentiableAt_id).differentiableWithinAt
 (fun v hv=>hmem v hv)}
 have i:MapsTo F (ball (0:ℂ) R) {z:ℂ | z.re<=A}:=fun u hu=>h1 (c+u) (hmem u hu);have l:F 0=0:=by simpa[F] using o
 have h2:w-c∈ball (0:ℂ) R:=by simpa[mem_ball,Complex.dist_eq] using hw
 have h0:=Complex.borelCaratheodory_zero hA hF i hR h2 l;simpa[F,add_sub_cancel] using h0
lemma qkj {c:ℂ} {r1 r3:ℝ} :frontier (ball c r3 \ closedBall c r1)⊆sphere c r3∪sphere c r1:=by{
let U:Set ℂ:=ball c r3 \ closedBall c r1;have h1:IsOpen U:=isOpen_ball.sdiff isClosed_closedBall;have l:closure U⊆closedBall c r3:=closure_minimal (u6.trans ball_subset_closedBall) isClosed_closedBall
have i:closure U⊆(ball c r1)ᶜ:=by
  refine closure_minimal ?_ isOpen_ball.isClosed_compl;intro w hw h7;exact hw.2 (ball_subset_closedBall h7)
intro w hw;have h0:w∈closure U:=hw.1
have z:w ∉ U:=by
  have h:=hw.2;rwa[h1.interior_eq] at h
have v:dist w c<=r3:=mem_closedBall.mp (l h0);have o:r1<=dist w c:=rd.mp (by simpa[mem_ball] using i h0)
by_cases h4:dist w c< r3
. right
  have h6:dist w c<=r1:=by
   by_contra hgt;exact z ⟨mem_ball.mpr h4,by simpa[mem_closedBall] using n9.mp hgt⟩
  exact mem_sphere.mpr (xn h6 o)
. left;exact mem_sphere.mpr (xn v (rd.mp h4))}
private lemma qjs {a b c:ℝ} (hc:0<=c)
  (h:∀ n:ℕ,0< n->a<=b+c/(n:ℝ)):a<=b:=by
 by_contra hlt;have l:0< a-b:=ao.mpr (lt_of_not_ge hlt);obtain ⟨n,hn⟩:=exists_nat_gt (c/(a-b));have i:0< n+1:=yn n;have z:0<((n+1:ℕ):ℝ):=by exact_mod_cast i
 have h0:=h (n+1) i;have v:c/(a-b)<((n+1:ℕ):ℝ):=y6 hn (by exact_mod_cast Nat.le_succ n)
 have h1:c<(a-b)*((n+1:ℕ):ℝ):=by linarith [(ma l).mp v]
 have o:c/((n+1:ℕ):ℝ)< a-b:=(ma z).mpr (by linarith)
 linarith
private lemma q9w {f:ℂ->ℂ} {u:ℂ}
  (i:DifferentiableAt ℂ f u) (l:f u≠0) (p:ℤ) :
  DifferentiableAt ℂ (fun v=>(f v)^p) u:=by
 cases p with
 | ofNat n=>
  change DifferentiableAt ℂ (fun v=>(f v)^n) u;exact i.pow n
 | negSucc n=>
  change DifferentiableAt ℂ (fun v=>((f v)^(n+1))⁻¹) u;exact (i.pow (n+1)).inv (tz (n+1) l)
private lemma qh7 {r:ℝ} (i:0< r) (p:ℤ) :q3 (r^p)=(p:ℝ)*q3 r:=by{
cases p with
| ofNat n=>
 simp[bf]
| negSucc n=>
 simp[zpow_negSucc,iu,bf];ring}
private lemma q88 {r:ℝ} (i:0< r) (p:ℤ):0< r^p:=by{
cases p with
| ofNat n=>
 change 0< r^n;exact n8 i n
| negSucc n=>
 change 0<(r^(n+1))⁻¹;exact jn.mpr (n8 i (n+1))}
private lemma qoq {o:Type*} (s:Finset o) (f:o->ℝ) (e:ℝ)
  (l:∀ i∈s,0<=f i) :
  (∏ i∈s,f i)^e=∏ i∈s,(f i)^e:=by
 induction s using z5 with
 | empty=>simp[Real.one_rpow]
 | insert a s ha ih=>
  rw[zm ha,zm ha,Real.mul_rpow (l a (vo a s)) (zt fun i hi=>l i (qv hi)),ih (fun i hi=>l i (qv hi))]
lemma qlg {g:ℂ->ℂ} {c:ℂ} {r1 r2 r3 M1 M3:ℝ}
  (l:0< r1) (ho:r1< r2) (hf:r2< r3)
  (hM1:0< M1) (he:0< M3)
  (hg:DifferentiableOn ℂ g (ball c r3))
  (hl:ContinuousOn g (closedBall c r3))
  (v1:∀ w∈sphere c r1,‖g w‖<=M1)
  (v3:∀ w∈sphere c r3,‖g w‖<=M3)
  {z:ℂ} (hz:z∈closedBall c r2) :
  ‖g z‖<=M1^(1-q3 (r2/r1)/q3 (r3/r1))*M3^(q3 (r2/r1)/q3 (r3/r1)):=by
 have h6:0< r2:=l.trans ho;have hm:0< r3:=h6.trans hf;have h9:0< q3 (r2/r1):=fb ((one_lt_div l).mpr ho);have h4:0< q3 (r3/r1):=fb ((one_lt_div l).mpr (ho.trans hf));let lam:ℝ:=q3 (r2/r1)/q3 (r3/r1);let B:ℝ:=M1^(1-lam)*M3^lam;have hy:0< B:=b9 (wx hM1 _) (wx he _)
 have hj:∀ w∈sphere c r2,‖g w‖<=B:=by{
intro w hw
by_cases u1:g w=0
. rw[u1,gr];exact hy.le
have h3:0<‖g w‖:=norm_pos_iff.mpr u1;let U:Set ℂ:=ball c r3 \ closedBall c r1;have up:IsOpen U:=isOpen_ball.sdiff isClosed_closedBall;have kd:Bornology.IsBounded U:=isBounded_ball.subset u6;have h0:closure U⊆closedBall c r3:=closure_minimal (u6.trans ball_subset_closedBall) isClosed_closedBall
have ha:closure U⊆(ball c r1)ᶜ:=by
 refine closure_minimal ?_ isOpen_ball.isClosed_compl;intro u hu vi;exact hu.2 (ball_subset_closedBall vi)
let i:ℝ:=-Real.log (M3/M1)/q3 (r3/r1)
have h7:q3 ‖g w‖<=(1-lam)*q3 M1+lam*q3 M3:=by{
apply qjs h9.le;intro q hq;have jt:(0:ℝ)<(q:ℝ):=(by exact_mod_cast hq);let p:ℤ:=⌊(q:ℝ)*i⌋;let H:ℂ->ℂ:=fun u=>(u-c)^p*(g u)^q
have hSubNe (u:ℂ) (hu:u∈closure U):u-c≠0:=by
 intro k0;have h8:dist u c=0:=(by simpa[Complex.dist_eq,k0]);have vw:r1<=dist u c:=rd.mp (by simpa[mem_ball] using ha hu)
 linarith
have k1:DiffContOnCl ℂ H U:=by{
refine ⟨?_,?_⟩
. intro u hu
  have h1:DifferentiableAt ℂ (fun v=>(v-c)^p) u:=q9w ((differentiableAt_id).sub (differentiableAt_const c))
    (hSubNe u (subset_closure hu)) p
  have h2:DifferentiableWithinAt ℂ (fun v=>(g v)^q) U u:=((hg u hu.1).mono u6).pow q;exact h1.differentiableWithinAt.mul h2
. intro u hu;have h1:ContinuousAt (fun v=>(v-c)^p) u:=(q9w ((differentiableAt_id).sub (differentiableAt_const c)) (hSubNe u hu) p).continuousAt;have h2:ContinuousWithinAt (fun v=>(g v)^q) (closure U) u:=(continuous_pow q).continuousAt.comp_continuousWithinAt ((hl u (h0 hu)).mono h0);exact h1.continuousWithinAt.mul h2}
have hi:r3^p*M3^q<=r1^p*M1^q:=by
 have js:0< r3^p*M3^q:=b9 (q88 hm p) (n8 he q);have ji:0< r1^p*M1^q:=b9 (q88 l p) (n8 hM1 q);apply (Real.log_le_log_iff js ji).mp;rw[dv (q88 hm p).ne' (n8 he q).ne',dv (q88 l p).ne' (n8 hM1 q).ne',qh7 hm,qh7 l,bf,bf];have uf:(p:ℝ)<=(q:ℝ)*i:=t6 ((q:ℝ)*i);have u2:(p:ℝ)*q3 (r3/r1)<=((q:ℝ)*i)*q3 (r3/r1):=q7 uf h4.le
 have h5:((q:ℝ)*i)*q3 (r3/r1)=-((q:ℝ)*q3 (M3/M1)):=by
   dsimp[i];field_simp [h4.ne']
 rw[l5 hm.ne' l.ne'] at u2 h5;rw[l5 he.ne' hM1.ne'] at h5;linarith
have hr:∀ u∈frontier U,‖H u‖<=r1^p*M1^q:=by{
intro u hu
rcases qkj hu with hu3 | hu1
. have ja:‖u-c‖=r3:=(by simpa[mem_sphere,Complex.dist_eq] using hu3);have j2:‖g u‖<=M3:=v3 u hu3
  calc
   ‖H u‖=‖u-c‖^p*‖g u‖^q:=by simp[H,vn,norm_zpow,sc]
   _ = r3^p*‖g u‖^q:=by rw[ja]
   _ <=r3^p*M3^q:=q5 (qp (v7 _) j2 q) (zpow_nonneg hm.le p)
   _ <=r1^p*M1^q:=hi
. have ja:‖u-c‖=r1:=(by simpa[mem_sphere,Complex.dist_eq] using hu1);have j2:‖g u‖<=M1:=v1 u hu1
  calc
   ‖H u‖=‖u-c‖^p*‖g u‖^q:=by simp[H,vn,norm_zpow,sc]
   _ = r1^p*‖g u‖^q:=by rw[ja]
   _ <=r1^p*M1^q:=q5 (qp (v7 _) j2 q) (zpow_nonneg l.le p)}
have vs:w∈closure U:=by
 apply subset_closure;have h8:dist w c=r2:=mem_sphere.mp hw
 exact ⟨mem_ball.mpr (by rw[h8];exact hf),
   by rw[mem_closedBall,h8];exact n9.mpr ho⟩
have k2:=ap kd k1 hr vs;have vc:‖w-c‖=r2:=(by simpa[mem_sphere,Complex.dist_eq] using hw);have j0:r2^p*‖g w‖^q<=r1^p*M1^q:=(by simpa[H,vn,norm_zpow,sc,vc] using k2);have hb:=(Real.log_le_log_iff (b9 (q88 h6 p) (n8 h3 q)) (b9 (q88 l p) (n8 hM1 q))).mpr j0;rw[dv (q88 h6 p).ne' (n8 h3 q).ne',dv (q88 l p).ne' (n8 hM1 q).ne',qh7 h6,qh7 l,bf,bf] at hb
have u3:(q:ℝ)*i-1<(p:ℝ):=by
 have va:=mr ((q:ℝ)*i);change (q:ℝ)*i<(p:ℝ)+1 at va;linarith
have jb:((q:ℝ)*i-1)*q3 (r2/r1)<=(p:ℝ)*q3 (r2/r1):=q7 u3.le h9.le
have hd:(q:ℝ)*q3 ‖g w‖<=(q:ℝ)*q3 M1-((q:ℝ)*i-1)*q3 (r2/r1):=by
 rw[l5 h6.ne' l.ne'] at jb ⊢;linarith
have o:i*q3 (r2/r1)=-(lam*q3 (M3/M1)):=by
 dsimp[i,lam];field_simp [h4.ne']
rw[l5 he.ne' hM1.ne'] at o;have ht:=qm hd jt.le
have j1:((q:ℝ)*q3 M1-((q:ℝ)*i-1)*q3 (r2/r1))/(q:ℝ)=(1-lam)*q3 M1+lam*q3 M3+q3 (r2/r1)/(q:ℝ):=by
 have h1:(q:ℝ)*i*q3 (r2/r1)=(q:ℝ)*(-(lam*(q3 M3-q3 M1))):=(by rw[w8,o]);field_simp [jt.ne'];linarith
rw[mul_div_cancel_left₀ _ jt.ne',j1] at ht;exact ht}
have hv:=w9.mpr h7;rw[cl h3,bx] at hv;simpa only [B,gv hM1,gv he,wy] using hv}
 have hp:DiffContOnCl ℂ g (ball c r2):=by
  refine ⟨hg.mono (ball_subset_ball hf.le),?_⟩;rw[closure_ball c h6.ne'];exact hl.mono (closedBall_subset_closedBall hf.le)
 apply ap isBounded_ball hp
 . rw[frontier_ball c h6.ne'];exact hj
 . rwa[closure_ball c h6.ne']
lemma qmq {lam i:ℝ} (h0:0< lam) (hlam1:lam<1) (l:0< i) :∃ C:ℝ,0< C/\∀ u:ℝ,0<=u->u^lam<=i*u+C:=by{
have h2:0<1-lam:=ao.mpr hlam1;let U0:ℝ:=(1/i)^(1/(1-lam));have h3:0< U0:=wx (px.mpr l) _;refine ⟨U0^lam+1,by positivity,?_⟩
intro u hu
by_cases z:u<=U0
. have o:u^lam<=U0^lam:=z2 hu z h0.le;have h7:0<=i*u:=qs l.le hu;linarith
. push_neg at z;have h1:0< u:=h3.trans z;have o:U0^(1-lam)<=u^(1-lam):=z2 h3.le z.le h2.le
  have v:U0^(1-lam)=1/i:=by
   dsimp[U0];rw[<-z3 (px.mpr l).le,pl h2.ne',za]
  rw[v,vy l,wy] at o
  have h5:u^lam<=i*u:=by{
calc
 u^lam=1*u^lam:=(zf _).symm
 _ <=(i*u^(1-lam))*u^lam:=q7 o (vg hu _)
 _ = i*(u^(1-lam)*u^lam):=by ring
 _ = i*u:=by rw[<-vh h1,es,za]}
  have h4:0<=U0^lam+1:=(by positivity);linarith}
lemma qfo {o l:ℝ} (z:0< o) (h3:0< l) :∃ C:ℝ,0< C/\∀ (q:ℕ) [NeZero q],(∏ p∈q.primeFactors,(1-(p:ℝ)^(-o))⁻¹)<=C*(q:ℝ)^l:=by{
let B:ℝ:=max ((2:ℝ)^(1/o)) ((2:ℝ)^(1/l));have he:0< B:=y6 (wx (by norm_num) _) (vk _ _)
let N:ℕ:=⌊B⌋₊+1;have hd:(2:ℝ)^(-o)<1:=bt (by norm_num) (rg.mpr z)
let c0:ℝ:=(1-(2:ℝ)^(-o))⁻¹
have hg:1<=c0:=by
 dsimp[c0]
 exact (one_le_inv₀ (ao.mpr hd)).mpr
  (by linarith [vg (by norm_num:(0:ℝ)<=2) (-o)])
refine ⟨c0^N,n8 (zero_lt_one.trans_le hg) N,?_⟩;intro q _;let S:=q.primeFactors.filter (fun p:ℕ=>(p:ℝ)< B);let L:=q.primeFactors.filter (fun p:ℕ=>¬ ((p:ℝ)< B));have hb:(∏ p∈q.primeFactors,(1-(p:ℝ)^(-o))⁻¹)=(∏ p∈S,(1-(p:ℝ)^(-o))⁻¹)*(∏ p∈L,(1-(p:ℝ)^(-o))⁻¹):=(fs q.primeFactors (fun p:ℕ=>(p:ℝ)< B) _).symm
have ha:(∏ p∈S,(1-(p:ℝ)^(-o))⁻¹)<=c0^N:=by{
have v:∀ p∈S,(1-(p:ℝ)^(-o))⁻¹<=c0:=by{
intro p hp;have i:=w5 (q4.mp hp).1;have hn:(2:ℝ)<=(p:ℝ):=(by exact_mod_cast i.two_le)
have hu:(p:ℝ)^(-o)<=(2:ℝ)^(-o):=by
 rw[z8 (by positivity),z8 (by norm_num)]
 exact inv_anti₀ (wx (by norm_num) o) (z2 (by norm_num) hn z.le)
exact inv_anti₀ (ao.mpr hd) (by linarith)}
have hl:S⊆qi N:=by
 intro p hp;have h6:(p:ℝ)< B:=(q4.mp hp).2;rw[vv];have ht:p<=⌊B⌋₊:=Nat.le_floor h6.le;omega
have hf:S.card<=N:=(wk hl).trans (by simp)
calc
 (∏ p∈S,(1-(p:ℝ)^(-o))⁻¹)<=∏ _p∈S,c0:=by
  refine f0 (fun p hp=>?_) v;have i:=w5 (q4.mp hp).1;have h5:(1:ℝ)<(p:ℝ):=(by exact_mod_cast i.one_lt);exact fl.mpr (pn.mpr (bt h5 (rg.mpr z)).le)
 _ = c0^S.card:=zr c0
 _ <=c0^N:=gg hg hf}
have h9:(∏ p∈L,(1-(p:ℝ)^(-o))⁻¹)<=(q:ℝ)^l:=by{
have v:∀ p∈L,(1-(p:ℝ)^(-o))⁻¹<=(p:ℝ)^l:=by{
intro p hp;have h6:B<=(p:ℝ):=rd.mp (q4.mp hp).2;have h7:0<(p:ℝ):=he.trans_le h6;have h1:(2:ℝ)^(1/o)<=(p:ℝ):=(vk _ _).trans h6;have h2:(2:ℝ)^(1/l)<=(p:ℝ):=(vf _ _).trans h6
have hj:(2:ℝ)<=(p:ℝ)^o:=by
 have h:=z2 (vg (by norm_num) _) h1 z.le
 rwa[<-z3 (by norm_num),pl z.ne',za] at h
have ho:(p:ℝ)^(-o)<=1/2:=by
 rw[z8 h7.le];exact (l9 (wx h7 o) (by norm_num)).mpr (by simpa using hj)
have h8:(1-(p:ℝ)^(-o))⁻¹<=2:=by
 rw[l9 (by linarith) (by norm_num)]
 linarith
have hi:(2:ℝ)<=(p:ℝ)^l:=by
 have h:=z2 (vg (by norm_num) _) h2 h3.le
 rwa[<-z3 (by norm_num),pl h3.ne',za] at h
exact h8.trans hi}
have h0:(∏ p∈L,p)<=q:=by
 have hm:(∏ p∈L,p) ∣ q:=(Finset.prod_dvd_prod_of_subset L q.primeFactors id (zp _ _)).trans
   (ag q)
 exact g6 (NeZero.pos q) hm
calc
 (∏ p∈L,(1-(p:ℝ)^(-o))⁻¹)<=∏ p∈L,(p:ℝ)^l:=by
  refine f0 (fun p hp=>?_) v;have i:=w5 (q4.mp hp).1;have h5:(1:ℝ)<(p:ℝ):=(by exact_mod_cast i.one_lt);exact fl.mpr (pn.mpr (bt h5 (rg.mpr z)).le)
 _ = ((∏ p∈L,(p:ℝ)))^l:=(qoq L _ l (fun p _=>qf p)).symm
 _ = (((∏ p∈L,p):ℕ):ℝ)^l:=by rw[d4]
 _ <=(q:ℝ)^l:=z2 (qf _) (by exact_mod_cast h0) h3.le}
rw[hb]
exact ql ha h9
 (zt fun p hp=>by
  have i:=w5 (q4.mp hp).1;have h5:(1:ℝ)<(p:ℝ):=(by exact_mod_cast i.one_lt)
  exact fl.mpr (pn.mpr (bt h5 (rg.mpr z)).le))
 (gj (wm.trans hg) N)}
lemma qm4 {σ h2:ℝ} (h8:0< σ) (h3:0< h2) :∃ C:ℝ,0< C/\∀ (q:ℕ) [NeZero q] (f:ℕ->ℂ),(∀ p,‖f p‖<=1)->∀ s:ℂ,σ<=s.re->‖(∏ p∈q.primeFactors,(1-f p*(p:ℂ)^(-s)))⁻¹‖<=C*(q:ℝ)^h2:=by{
obtain ⟨C,hC,z⟩:=qfo h8 h3;refine ⟨C,hC,?_⟩;intro q _ f hf s hs;rw[norm_inv,norm_prod,<-bk];refine (f0 (fun _ _=>fl.mpr (v7 _)) ?_).trans (z q);intro p hp;have i:=w5 hp;have h0:(0:ℝ)<(p:ℝ):=by exact_mod_cast i.pos
have h5:(1:ℝ)<(p:ℝ):=by exact_mod_cast i.one_lt
have l:‖(p:ℂ)^(-s)‖=(p:ℝ)^(-s.re):=by simpa[neg_re] using yg i.pos (-s)
have v:(p:ℝ)^(-s.re)<=(p:ℝ)^(-σ):=qg h5.le (neg_le_neg hs)
have h6:‖f p*(p:ℂ)^(-s)‖<=(p:ℝ)^(-σ):=by
 rw[vn,l];exact (dx (vg h0.le _) (hf p)).trans v
have o:0<1-(p:ℝ)^(-σ):=ao.mpr (bt h5 (rg.mpr h8))
have h4:1-(p:ℝ)^(-σ)<=‖1-f p*(p:ℂ)^(-s)‖:=by
 have h7:=norm_sub_norm_le (1:ℂ) (f p*(p:ℂ)^(-s));rw[xo] at h7;linarith
exact inv_anti₀ o h4}
def q7f (Θ:ℝ):Prop:=∀ (Q:ℕ) [NeZero Q] (χ:DirichletCharacter ℂ Q) (z:ℂ),χ.IsPrimitive->0< z.re->z.re<1->DirichletCharacter.LFunction χ z=0->z.re<=Θ
def q0a (Θ:ℝ):ℝ:=(1+Θ)/2
lemma q58 {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1) :3/4<=q0a Θ/\Θ< q0a Θ/\q0a Θ<1:=by
 dsimp[q0a];exact ⟨by linarith,by linarith,by linarith⟩
lemma q5l {Θ:ℝ} (h5:q7f Θ)
  {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
  {s:ℂ} (hs:0< s.re) (hz:Goldbach.regularizedL χ s=0) :
  s.re<=Θ:=by
 have h3:s≠1:=fun h=>Goldbach.regularizedL_ne_zero_at_one χ (h ▸ hz)
 have l:χ.LFunction s=0:=by{
by_cases ha:χ=1
. subst χ;have h2:DirichletCharacter.LFunctionTrivChar₁ q s=0:=(by simpa[Goldbach.regularizedL] using hz);rw[DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne h3,ly] at h2;exact h2.resolve_left (sd.mpr h3)
. simpa[Goldbach.regularizedL,ha] using hz}
 have h7:s.re<1:=lt_of_not_ge fun hge=>DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr h3) hge l;let i:=χ.primitiveCharacter
 haveI:NeZero χ.conductor:=⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) χ.conductor_dvd_level⟩
 have o:=DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level i (Or.inr h3);rw[DirichletCharacter.changeLevel_primitiveCharacter] at o;rw[o,ly] at l
 have h1:(∏ p∈q.primeFactors,(1-i (p:ZMod χ.conductor)*(p:ℂ)^(-s)))≠0:=by{
apply sp.mpr;intro p hp;have v:=w5 hp;have h8:(1:ℝ)<(p:ℝ):=by exact_mod_cast v.one_lt
have h4:‖(p:ℂ)^(-s)‖<1:=by
 have h:=yg v.pos (-s);rw[neg_re] at h;rw[h];exact bt h8 (rg.mpr hs)
apply sd.mpr;intro heq
have h6:‖i (p:ZMod χ.conductor)*(p:ℂ)^(-s)‖<1:=by
 rw[vn];exact (dx (v7 _) (i.norm_le_one _)).trans_lt h4
rw[<-heq,xo] at h6;exact lt_irrefl _ h6}
 have z:i.LFunction s=0:=l.resolve_right h1;exact h5 χ.conductor i s χ.primitiveCharacter_isPrimitive hs h7 z
noncomputable def qph {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (s:ℂ):ℂ:=if χ=1 then (s-1)/DirichletCharacter.LFunctionTrivChar₁ q s
 else (DirichletCharacter.LFunction χ s)⁻¹
lemma q9i {q:ℕ} [NeZero q] (i:DirichletCharacter ℂ q)
  {s:ℂ} (hs:s≠1) :
  qph i s=(DirichletCharacter.LFunction i s)⁻¹:=by
 by_cases o:i=1
 . subst i;have l:s-1≠0:=sd.mpr hs;simp only[qph,ite_true,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hs];change (s-1)/((s-1)*(1:DirichletCharacter ℂ q).LFunction s)=((1:DirichletCharacter ℂ q).LFunction s)⁻¹;rw[div_mul_eq_div_div,div_self l,de]
 . simp[qph,o]
lemma qkl {q:ℕ} [NeZero q] (i:DirichletCharacter ℂ q)
  {s:ℂ} (hs:1< s.re) :
  qph i s=LSeries (fun n:ℕ=>i (n:ZMod q)*((μ n:ℤ):ℂ)) s:=by
 have o:s≠1:=fun h=>by rw[h,one_re] at hs;exact lt_irrefl _ hs
 rw[q9i i o,DirichletCharacter.LFunction_eq_LSeries i hs];have l:=i.LSeries_ne_zero_of_one_lt_re hs;have heq:=DirichletCharacter.LSeries.mul_mu_eq_one i hs;apply d6 l;simpa only [nd l,Pi.mul_def] using heq.symm
lemma qj0 {Θ:ℝ} (hΘlo:1/2<=Θ) (h3:q7f Θ)
   {q:ℕ} [NeZero q] (o:DirichletCharacter ℂ q) :
   AnalyticOnNhd ℂ (qph o) {s:ℂ | Θ< s.re}:=by
 intro s hs;have h0:0< s.re:=by linarith [show Θ< s.re from hs]
 have i:Goldbach.regularizedL o s≠0:=fun hz=>(te hs) (q5l h3 o h0 hz)
 by_cases h1:o=1
 {
subst o
have l:DirichletCharacter.LFunctionTrivChar₁ q s≠0:=by simpa[Goldbach.regularizedL] using i
have v:qph (1:DirichletCharacter ℂ q)=fun z=>(z-1)/DirichletCharacter.LFunctionTrivChar₁ q z:=by
 funext z;simp[qph]
rw[v]
exact (analyticAt_id.sub analyticAt_const).div
 ((DirichletCharacter.differentiable_LFunctionTrivChar₁ q).analyticAt s) l}
 {
have h2:o.LFunction s≠0:=by simpa[Goldbach.regularizedL,h1] using i
have v:qph o=fun z=>(o.LFunction z)⁻¹:=by
 funext z;simp[qph,h1]
rw[v];exact ((DirichletCharacter.differentiable_LFunction h1).analyticAt s).inv h2}
private lemma qjr {Θ eps:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1) (va:0< eps) :∃ C:ℝ,0< C/\∀ (q:ℕ) [NeZero q] (t:ℝ) (F:ℂ->ℂ),
    let c:ℂ:=⟨3,t⟩;let R:ℝ:=2+3*(1 - Θ)/4
    AnalyticOnNhd ℂ F (ball c R)->
    (∀ w∈ball c R,F w≠0)->
    (1/4:ℝ)<=‖F c‖->
    ‖F c‖<=2->
    (∀ w∈ball c 1,‖F w‖<=2)->
    (∀ w∈ball c R,‖F w‖<=50*(q:ℝ)*(1+‖w‖)^2)->
    ∀ σ:ℝ,q0a Θ<=σ->σ<=2->‖F (⟨σ,t⟩:ℂ)‖<=C*((q:ℝ)*(2+|t|))^eps/\‖(F (⟨σ,t⟩:ℂ))⁻¹‖<=C*((q:ℝ)*(2+|t|))^eps:=by
 have up:0<1 - Θ:=ao.mpr hΘhi;let r1:ℝ:=1/2;let r2:ℝ:=2+(1 - Θ)/2;let r3:ℝ:=2+5*(1 - Θ)/8;let R:ℝ:=2+3*(1 - Θ)/4;have hb:0< r1:=by dsimp[r1];norm_num
 have ho:r1< r2:=by dsimp[r1,r2];linarith
 have hp:r2< r3:=by dsimp[r2,r3];linarith
 have hq:r3< R:=by dsimp[r3,R];linarith
 have jt:1< R:=by dsimp[R];linarith
 have bi:R<3:=by dsimp[R];linarith
 let lam:ℝ:=q3 (r2/r1)/q3 (r3/r1);have hz:0< q3 (r2/r1):=fb ((one_lt_div hb).mpr ho);have h6:0< q3 (r3/r1):=fb ((one_lt_div hb).mpr (ho.trans hp));have k1:0< lam:=nb hz h6
 have hlam1:lam<1:=(div_lt_one h6).mpr
   (lq (nb (hb.trans ho) hb) (div_lt_div_of_pos_right hp hb))
 let M1:ℝ:=6*q3 2;have hM1:0< M1:=b9 (by norm_num) (fb (by norm_num))
 let κ:ℝ:=768/(1 - Θ);have u2:0< κ:=nb (by norm_num) up
 let Aconst:ℝ:=M1^(1-lam)*κ^lam;have l:0< Aconst:=b9 (wx hM1 _) (wx u2 _);obtain ⟨C0,hC0,hy⟩:=qmq k1 hlam1 (nb va l);refine ⟨4*qb (Aconst*C0)*(2:ℝ)^eps,by positivity,?_⟩
 intro q _ t F c R' hF hFne hFcLo hFcHi hBall1 hBallR σ hσlo hσhi;change AnalyticOnNhd ℂ F (ball c R) at hF;change ∀ w∈ball c R,F w≠0 at hFne;change ∀ w∈ball c R,‖F w‖<=50*(q:ℝ)*(1+‖w‖)^2 at hBallR;have hi:0< R:=(by norm_num:(0:ℝ)<1).trans jt
 obtain ⟨J,v1,hu,hg⟩:=qgr hi hF hFne;have i:DifferentiableOn ℂ J (ball c R):=fun w hw=>(hu w hw).differentiableWithinAt;have hf:DifferentiableOn ℂ J (ball c 1):=i.mono (ball_subset_ball jt.le);have ji:0< q3 8:=fb (by norm_num)
 have h9:∀ w∈ball c 1,(J w).re<=q3 8:=by{
intro w hw;have j2:w∈ball c R:=ball_subset_ball jt.le hw;rw[hg w j2];have h1:q3 ‖F w‖<=q3 2:=we (norm_pos_iff.mpr (hFne w j2)) (hBall1 w hw)
have h2:q3 (1/4:ℝ)<=q3 ‖F c‖:=
 we (by norm_num) hFcLo
have vt:q3 2-q3 (1/4:ℝ)=q3 8:=by
 rw[<-l5 (by norm_num) (by norm_num)]
 norm_num
linarith}
 have h0:∀ w∈sphere c r1,‖J w‖<=M1:=by{
intro w hw;have hm:‖w-c‖=r1:=(by simpa[mem_sphere,Complex.dist_eq] using hw)
have wv:w∈ball c 1:=by
 rw[mem_ball,Complex.dist_eq,hm];dsimp[r1];norm_num
have hj:=qej ji zero_lt_one hf h9 v1 wv;rw[hm] at hj
have h8:q3 8=3*q3 2:=by
 rw[show (8:ℝ)=(2:ℝ)^(3:ℕ) by norm_num,bf]
 norm_num
calc
 ‖J w‖<=2*q3 8*r1/(1-r1):=hj
 _ = M1:=by dsimp[M1,r1];rw[h8];ring}
 let K:ℝ:=2+|t|
 let L:ℝ:=q3 (2*(q:ℝ)*K);have wt:(1:ℝ)<=(q:ℝ):=by exact_mod_cast cf.mpr (NeZero.ne q)
 have ab:2<=K:=le_add_of_nonneg_right (z9 t)
 have w1:1<=L:=by{
have k2:=ka (show (0:ℝ)<2 by norm_num)
norm_num at k2
have kd:(1:ℝ)<=q3 4:=by
 rw[show (4:ℝ)=2*2 by norm_num,dv (by norm_num) (by norm_num)]
 linarith
exact kd.trans (we (by norm_num) (by nlinarith))}
 have z:0< L:=zero_lt_one.trans_le w1
 have vs:‖c‖<=3+|t|:=by{
have v3:c=(3:ℂ)+(t:ℂ)*I:=(by apply Complex.ext <;> simp[c]);rw[v3]
calc
 ‖(3:ℂ)+(t:ℂ)*I‖<=‖(3:ℂ)‖+‖(t:ℂ)*I‖:=k9 _ _
 _ = 3+|t|:=by simp[ve,vb]}
 have ha:∀ w∈ball c R,(J w).re<=16*L:=by{
intro w hw;rw[hg w hw];have w2:‖w-c‖< R:=(by simpa[mem_ball,Complex.dist_eq] using hw)
have j1:1+‖w‖<=4*K:=by
 have a0:=norm_le_norm_sub_add w c;dsimp[K];linarith
have w0:‖F w‖<=800*(q:ℝ)*K^2:=by{
calc
 ‖F w‖<=50*(q:ℝ)*(1+‖w‖)^2:=hBallR w hw
 _ <=50*(q:ℝ)*(4*K)^2:=
  q5 (qp (by positivity) j1 2) (by positivity)
 _ = 800*(q:ℝ)*K^2:=by ring}
have hv:‖F w‖/‖F c‖<=3200*(q:ℝ)*K^2:=by
 calc
  ‖F w‖/‖F c‖<=(800*(q:ℝ)*K^2)/(1/4:ℝ):=
   div_le_div₀ (by positivity) w0 (by norm_num) hFcLo
  _ = 3200*(q:ℝ)*K^2:=by ring
have js:q3 ‖F w‖ - q3 ‖F c‖<=q3 (3200*(q:ℝ)*K^2):=by
 rw[<-l5 (norm_pos_iff.mpr (hFne w hw)).ne' (by linarith)]
 exact we (nb (norm_pos_iff.mpr (hFne w hw)) (by linarith)) hv
have vw:q3 3200<=12*q3 2:=by
 calc
  q3 3200<=q3 ((2:ℝ)^(12:ℕ)):=we (by norm_num) (by norm_num)
  _ = 12*q3 2:=by rw[bf];norm_num
have u3:L=q3 2+q3 (q:ℝ)+q3 K:=by
 dsimp[L];rw[dv (by positivity) (by positivity),dv (by norm_num) (by positivity)]
have uf:q3 (3200*(q:ℝ)*K^2)=q3 3200+q3 (q:ℝ)+2*q3 K:=by
 rw[dv (by positivity) (by positivity),dv (by norm_num) (by positivity),
  bf]
 norm_num
have bb:0<=q3 (q:ℝ):=w7 wt;have b4:0<=q3 K:=w7 (by linarith)
have b0:0<=q3 2:=w7 (by norm_num)
linarith}
 have h3:∀ w∈sphere c r3,‖J w‖<=κ*L:=by{
intro w hw;have hm:‖w-c‖=r3:=(by simpa[mem_sphere,Complex.dist_eq] using hw);have j2:w∈ball c R:=(by rw[mem_ball,Complex.dist_eq,hm];exact hq);have hj:=qej (b9 (by norm_num) z) hi i ha v1 j2
rw[hm] at hj;have k0:R-r3=(1 - Θ)/8:=(by dsimp[R,r3];ring);have u1:r3<=3:=(by dsimp[r3];linarith)
calc
 ‖J w‖<=2*(16*L)*r3/(R-r3):=hj
 _ <=2*(16*L)*3/((1 - Θ)/8):=by
  rw[k0];exact qm (q5 u1 (by positivity)) (by positivity)
 _ = κ*L:=by dsimp[κ];field_simp [up.ne'];ring}
 let s:ℂ:=⟨σ,t⟩
 have hn:s∈closedBall c r2:=by{
have vi:s-c=((σ - 3:ℝ):ℂ):=by apply Complex.ext <;> simp[s,c]
rw[mem_closedBall,Complex.dist_eq,vi,ve,vb,
 abs_of_nonpos (by linarith)]
dsimp[r2,q0a] at hσlo ⊢;linarith}
 have he:ContinuousOn J (closedBall c r3):=(i.mono (closedBall_subset_ball hq)).continuousOn
 have uv:=qlg hb ho hp hM1 (b9 u2 z)
   (i.mono (ball_subset_ball hq.le)) he h0 h3 hn
 have hd:‖J s‖<=eps*L+Aconst*C0:=by{
calc
 ‖J s‖<=M1^(1-lam)*(κ*L)^lam:=uv
 _ = Aconst*L^lam:=by
  dsimp[Aconst];rw[Real.mul_rpow u2.le z.le];ring
 _ <=Aconst*((eps/Aconst)*L+C0):=q5 (hy L z.le) l.le
 _ = eps*L+Aconst*C0:=by field_simp [l.ne']}
 have vc:s∈ball c R:=closedBall_subset_ball (hp.trans hq) hn;have jb:=hg s vc
 have h5:|q3 ‖F s‖ - q3 ‖F c‖|<=‖J s‖:=by
   rw[<-jb];exact ns (J s)
 have o:qb ‖J s‖<=qb (Aconst*C0)*(2:ℝ)^eps*((q:ℝ)*K)^eps:=by{
calc
 qb ‖J s‖<=qb (eps*L+Aconst*C0):=w9.mpr hd
 _ = qb (Aconst*C0)*qb (eps*L):=by rw[bx,wy]
 _ = qb (Aconst*C0)*(2*(q:ℝ)*K)^eps:=by
  dsimp[L];rw[gv (by positivity:0<2*(q:ℝ)*K),wy eps]
 _ = qb (Aconst*C0)*(2:ℝ)^eps*((q:ℝ)*K)^eps:=by
  rw[w8 (2:ℝ),Real.mul_rpow (by norm_num) (by positivity)]
  ring}
 have hr:0<‖F s‖:=norm_pos_iff.mpr (hFne s vc);have v:0<‖F c‖:=by linarith
 constructor
 {
have j0:q3 ‖F s‖<=q3 ‖F c‖+‖J s‖:=by
 linarith [(d5.mp h5).2]
calc
 ‖F s‖=qb (q3 ‖F s‖):=(cl hr).symm
 _ <=qb (q3 ‖F c‖+‖J s‖):=w9.mpr j0
 _ = ‖F c‖*qb ‖J s‖:=by rw[bx,cl v]
 _ <=4*(qb (Aconst*C0)*(2:ℝ)^eps*((q:ℝ)*K)^eps):=
  ql (by linarith) o (pb _) (by norm_num)
 _ = 4*qb (Aconst*C0)*(2:ℝ)^eps*((q:ℝ)*(2+|t|))^eps:=by dsimp[K];ring}
 {
have vu:q3 ‖F c‖ - ‖J s‖<=q3 ‖F s‖:=by
 linarith [(d5.mp h5).1]
have hl:q3 ‖(F s)⁻¹‖<=q3 (‖F c‖⁻¹)+‖J s‖:=by
 rw[norm_inv,iu,iu];linarith
calc
 ‖(F s)⁻¹‖=qb (q3 ‖(F s)⁻¹‖):=(cl (by rw[norm_inv];positivity)).symm
 _ <=qb (q3 (‖F c‖⁻¹)+‖J s‖):=w9.mpr hl
 _ = ‖F c‖⁻¹*qb ‖J s‖:=by rw[bx,cl (jn.mpr v)]
 _ <=4*(qb (Aconst*C0)*(2:ℝ)^eps*((q:ℝ)*K)^eps):=by{
have ht:‖F c‖⁻¹<=4:=by
 rw[l9 v (by norm_num)]
 linarith
exact ql ht o (pb _) (by norm_num)}
 _ = 4*qb (Aconst*C0)*(2:ℝ)^eps*((q:ℝ)*(2+|t|))^eps:=by dsimp[K];ring}
lemma qfh {Θ eps:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1)
  (h3:q7f Θ) (h6:0< eps) :
  ∃ C:ℝ,0< C/\∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q),χ≠1->∀ σ t:ℝ,q0a Θ<=σ->σ<=2->‖χ.LFunction ((σ:ℂ)+(t:ℂ)*I)‖<=C*((q:ℝ)*(2+|t|))^eps:=by
 obtain ⟨C,hC,v⟩:=qjr hΘlo hΘhi h6;refine ⟨C,hC,?_⟩;intro q _ χ h1 σ t h0 z;let c:ℂ:=⟨3,t⟩;let R:ℝ:=2+3*(1 - Θ)/4
 have hReBall (w:ℂ) (hw:w∈ball c R):Θ< w.re:=by
  have l:‖w-c‖< R:=by simpa[mem_ball,Complex.dist_eq] using hw
  have i:=ns (w-c);rw[sub_re,show c.re=3 from rfl] at i;have hb:=neg_le_abs (w.re-3);dsimp[R] at l;linarith
 have hRe1 (w:ℂ) (hw:w∈ball c 1):2<=w.re:=by
  have l:‖w-c‖<1:=by simpa[mem_ball,Complex.dist_eq] using hw
  have i:=ns (w-c);rw[sub_re,show c.re=3 from rfl] at i;linarith [neg_le_abs (w.re-3)]
 have hF:AnalyticOnNhd ℂ χ.LFunction (ball c R):=fun w _=>(DirichletCharacter.differentiable_LFunction h1).analyticAt w
 have h2:∀ w∈ball c R,χ.LFunction w≠0:=by
  intro w hw hz;have i:=hReBall w hw;have h5:Goldbach.regularizedL χ w=0:=by simpa[Goldbach.regularizedL,h1] using hz
  exact (te i) (q5l h3 χ (by linarith) h5)
 have o:∀ w∈ball c R,‖χ.LFunction w‖<=50*(q:ℝ)*(1+‖w‖)^2:=by
  intro w hw;have i:1/8<=w.re:=by linarith [hReBall w hw]
  have h4:=GoldbachGrhGrowth.norm_regularizedLFunction_le χ i;rw[qu h1] at h4;have h8:0<=(q:ℝ):=qf q;linarith [qs h8 (z4 (1+‖w‖))]
 have h7:(⟨σ,t⟩:ℂ)=(σ:ℂ)+(t:ℂ)*I:=by apply Complex.ext <;> simp
 rw[<-h7]
 exact (v q t χ.LFunction hF h2
  (q5w χ (by norm_num [c]))
  (q3x χ (by norm_num [c]))
  (fun w hw=>q3x χ (hRe1 w hw))
  o σ h0 z).1
lemma qpv {Θ eps:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1)
   (hb:q7f Θ) (j2:0< eps) :
   ∃ C:ℝ,0< C/\∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q) (σ t:ℝ),q0a Θ<=σ->σ<=2->‖qph χ ((σ:ℂ)+(t:ℂ)*I)‖<=C*((q:ℝ)*(2+|t|))^eps:=by
 have h5:0< eps/2:=half_pos j2;obtain ⟨C1,u2,h9⟩:=qjr hΘlo hΘhi h5;have hm:0< q0a Θ:=by linarith [(q58 hΘlo hΘhi).1]
 obtain ⟨C2,k1,h7⟩:=qm4 hm h5;let Krect:Set ℂ:=Icc (q0a Θ) 2 ×ℂ Icc (-3) 3;have hj:IsCompact Krect:=isCompact_Icc.reProdIm isCompact_Icc
 have hl:ContinuousOn (qph (1:DirichletCharacter ℂ 1)) Krect:=by
   refine (qj0 hΘlo hb (1:DirichletCharacter ℂ 1)).continuousOn.mono ?_;intro z hz;have i:q0a Θ<=z.re:=(mem_reProdIm.mp hz).1.1;exact (q58 hΘlo hΘhi).2.1.trans_le i
 obtain ⟨Mbox,hq⟩:=hj.exists_bound_of_continuousOn hl;let Ctot:ℝ:=max (max C1 (max Mbox 1)) 1*C2;refine ⟨Ctot,by dsimp[Ctot];positivity,?_⟩
 intro q _ χ σ t o h6;let s:ℂ:=(σ:ℂ)+(t:ℂ)*I;have j1:(⟨σ,t⟩:ℂ)=s:=by apply Complex.ext <;> simp[s]
 have ho:s.re=σ:=by simp[s]
 have jb:s.im=t:=by simp[s]
 have uf:(1:ℝ)<=(q:ℝ):=by exact_mod_cast cf.mpr (NeZero.ne q)
 have u3:(2:ℝ)<=2+|t|:=le_add_of_nonneg_right (z9 t);have v:(1:ℝ)<=(q:ℝ)*(2+|t|):=by nlinarith
 by_cases hn:χ=1
 {
subst χ;change ‖qph (1:DirichletCharacter ℂ q) s‖<=Ctot*((q:ℝ)*(2+|t|))^eps
by_cases he:s=1
. rw[he];simp only[qph,ite_true,ks,zero_div,gr];positivity
have h3:=DirichletCharacter.LFunction_changeLevel (one_dvd q)
 (1:DirichletCharacter ℂ 1) (Or.inr he)
rw[i7] at h3;have h4:qph (1:DirichletCharacter ℂ q) s=qph (1:DirichletCharacter ℂ 1) s*(∏ p∈q.primeFactors,(1-(1:DirichletCharacter ℂ 1) (p:ZMod 1)*(p:ℂ)^(-s)))⁻¹:=(by rw[q9i _ he,q9i _ he,h3,mul_inv])
have hf:‖qph (1:DirichletCharacter ℂ 1) s‖<=max C1 (max Mbox 1)*(2+|t|)^(eps/2):=by{
by_cases js:|t|<=3
. have kd:s∈Krect:=by
   rw[mem_reProdIm,ho,jb];exact ⟨⟨o,h6⟩,d5.mp js⟩
  have hr:(1:ℝ)<=(2+|t|)^(eps/2):=
   y9 (by linarith) h5.le
  calc
   ‖qph (1:DirichletCharacter ℂ 1) s‖<=Mbox:=hq s kd
   _ <=max C1 (max Mbox 1):=c9 (vk _ _) (vf _ _)
   _ = max C1 (max Mbox 1)*1:=(wh _).symm
   _ <=max C1 (max Mbox 1)*(2+|t|)^(eps/2):=q5 hr (c9 wm (c9 (vf _ _) (vf _ _)))
. push_neg at js
  let c:ℂ:=⟨3,t⟩;let R:ℝ:=2+3*(1 - Θ)/4;have u1:R<5/2:=(by dsimp[R];linarith)
  have hImBall (w:ℂ) (hw:w∈ball c R):1/2 < |w.im|:=by
   have l:‖w-c‖< R:=(by simpa[mem_ball,Complex.dist_eq] using hw);have ht:=abs_im_le_norm (w-c);rw[sub_im,show c.im=t from rfl] at ht;have jt:=abs_sub_abs_le_abs_sub t w.im;rw[abs_sub_comm] at jt;linarith
  have hNe1Ball (w:ℂ) (hw:w∈ball c R):w≠1:=by
   intro h1;have h:=hImBall w hw;rw[h1,one_im,tv] at h;linarith
  have hReBall (w:ℂ) (hw:w∈ball c R):Θ< w.re:=by
   have l:‖w-c‖< R:=(by simpa[mem_ball,Complex.dist_eq] using hw);have i:=ns (w-c);rw[sub_re,show c.re=3 from rfl] at i;dsimp[R] at l;linarith [neg_le_abs (w.re-3)]
  have hRe1 (w:ℂ) (hw:w∈ball c 1):2<=w.re:=by
   have l:‖w-c‖<1:=(by simpa[mem_ball,Complex.dist_eq] using hw);have i:=ns (w-c);rw[sub_re,show c.re=3 from rfl] at i;linarith [neg_le_abs (w.re-3)]
  have hF:AnalyticOnNhd ℂ (1:DirichletCharacter ℂ 1).LFunction (ball c R):=by
   intro w hw;have hp:DifferentiableOn ℂ (1:DirichletCharacter ℂ 1).LFunction ({1}ᶜ:Set ℂ):=fun u hu=>(DirichletCharacter.differentiableAt_LFunction _ u (Or.inl hu)).differentiableWithinAt;exact (hp.analyticOnNhd isOpen_compl_singleton) w (hNe1Ball w hw)
  have ha:∀ w∈ball c R,(1:DirichletCharacter ℂ 1).LFunction w≠0:=by{
intro w hw hz;have i:=hReBall w hw
have hd:Goldbach.regularizedL (1:DirichletCharacter ℂ 1) w=0:=by
 simp only[Goldbach.regularizedL,ite_true,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne (hNe1Ball w hw)];have hv:DirichletCharacter.LFunctionTrivChar 1 w=(1:DirichletCharacter ℂ 1).LFunction w:=rfl;rw[hv,hz,zk]
exact (te i) (q5l hb _ (by linarith) hd)}
  have h2:∀ w∈ball c R,‖(1:DirichletCharacter ℂ 1).LFunction w‖<=50*((1:ℕ):ℝ)*(1+‖w‖)^2:=by{
intro w hw;have i:1/8<=w.re:=(by linarith [hReBall w hw]);have h8:=GoldbachGrhGrowth.norm_regularizedLFunction_le (1:DirichletCharacter ℂ 1) i;rw[v8 rfl,DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne (hNe1Ball w hw),vn] at h8
have ji:(1/2:ℝ)<=‖w-1‖:=by
 have ht:=abs_im_le_norm (w-1);rw[sub_im,one_im,sub_zero] at ht;linarith [hImBall w hw]
have ja:(1/2:ℝ)*‖(1:DirichletCharacter ℂ 1).LFunction w‖<=25*((1:ℕ):ℝ)*(1+‖w‖)^2:=(q7 ji (v7 _)).trans h8;simp only[b8,wh] at ja ⊢;linarith}
  have h0:=(h9 1 t (1:DirichletCharacter ℂ 1).LFunction hF ha
   (q5w _ (by norm_num [c]))
   (q3x _ (by norm_num [c]))
   (fun w hw=>q3x _ (hRe1 w hw))
   h2 σ o h6).2
  rw[j1,<-q9i _ he] at h0;simp only[b8,zf] at h0;exact h0.trans (q7 (vk _ _) (by positivity))}
have j0:=h7 q (fun p=>(1:DirichletCharacter ℂ 1) (p:ZMod 1))
 (fun p=>(1:DirichletCharacter ℂ 1).norm_le_one _) s (by rw[ho];exact o)
rw[h4,vn]
calc
 ‖qph (1:DirichletCharacter ℂ 1) s‖*‖(∏ p∈q.primeFactors,(1-(1:DirichletCharacter ℂ 1) (p:ZMod 1)*(p:ℂ)^(-s)))⁻¹‖
   <= (max C1 (max Mbox 1)*(2+|t|)^(eps/2))*(C2*(q:ℝ)^(eps/2)):=
    ql hf j0 (v7 _) (by positivity)
 _ <=Ctot*((q:ℝ)*(2+|t|))^(eps/2):=by{
rw[Real.mul_rpow (by positivity) (by positivity)]
have hM:max C1 (max Mbox 1)<=max (max C1 (max Mbox 1)) 1:=vk _ _;have h1:max C1 (max Mbox 1)*C2<=Ctot:=q7 hM k1.le
calc
 _ = (max C1 (max Mbox 1)*C2)*((q:ℝ)^(eps/2)*(2+|t|)^(eps/2)):=by ring
 _ <=Ctot*((q:ℝ)^(eps/2)*(2+|t|)^(eps/2)):=
  q7 h1 (by positivity)}
 _ <=Ctot*((q:ℝ)*(2+|t|))^eps:=by{
refine q5 ?_ (by dsimp[Ctot];positivity)
exact qg v (by linarith)}}
 ·
   let c:ℂ:=⟨3,t⟩;let R:ℝ:=2+3*(1 - Θ)/4
   have hReBall (w:ℂ) (hw:w∈ball c R):Θ< w.re:=by
    have l:‖w-c‖< R:=(by simpa[mem_ball,Complex.dist_eq] using hw);have i:=ns (w-c);rw[sub_re,show c.re=3 from rfl] at i;dsimp[R] at l;linarith [neg_le_abs (w.re-3)]
   have hRe1 (w:ℂ) (hw:w∈ball c 1):2<=w.re:=by
    have l:‖w-c‖<1:=(by simpa[mem_ball,Complex.dist_eq] using hw);have i:=ns (w-c);rw[sub_re,show c.re=3 from rfl] at i;linarith [neg_le_abs (w.re-3)]
   have hF:AnalyticOnNhd ℂ χ.LFunction (ball c R):=fun w _=>(DirichletCharacter.differentiable_LFunction hn).analyticAt w
   have ha:∀ w∈ball c R,χ.LFunction w≠0:=by
    intro w hw hz;have i:=hReBall w hw;have hd:Goldbach.regularizedL χ w=0:=(by simpa[Goldbach.regularizedL,hn] using hz);exact (te i) (q5l hb χ (by linarith) hd)
   have h2:∀ w∈ball c R,‖χ.LFunction w‖<=50*(q:ℝ)*(1+‖w‖)^2:=by
    intro w hw;have i:1/8<=w.re:=(by linarith [hReBall w hw]);have h8:=GoldbachGrhGrowth.norm_regularizedLFunction_le χ i;rw[qu hn] at h8;linarith [qs (qf q) (z4 (1+‖w‖))]
   have h0:=(h9 q t χ.LFunction hF ha
    (q5w χ (by norm_num [c]))
    (q3x χ (by norm_num [c]))
    (fun w hw=>q3x χ (hRe1 w hw))
    h2 σ o h6).2
   rw[j1] at h0;have hi:qph χ s=(χ.LFunction s)⁻¹:=(by simp[qph,hn])
   have hg:1<=C2:=by{
have h1:=h7 1 (fun _=>0) (fun _=>by simp) (σ:ℂ) (by simpa using o)
simp at h1;exact h1}
   have hy:C1<=Ctot:=by{
dsimp[Ctot]
calc
  C1<=max (max C1 (max Mbox 1)) 1:=c9 (vk _ _) (vk _ _)
  _ = max (max C1 (max Mbox 1)) 1*1:=(wh _).symm
  _ <=max (max C1 (max Mbox 1)) 1*C2:=q5 hg (c9 wm (vf _ _))}
   rw[hi]
   calc
    ‖(χ.LFunction s)⁻¹‖<=C1*((q:ℝ)*(2+|t|))^(eps/2):=h0
    _ <=Ctot*((q:ℝ)*(2+|t|))^(eps/2):=
      q7 hy (by positivity)
    _ <=Ctot*((q:ℝ)*(2+|t|))^eps:=
      q5 (qg v (by linarith))
       (by dsimp[Ctot];positivity)
lemma qdo {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1)
  (h0:q7f Θ) :
  ∃ C:ℝ,0< C/\∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q) (σ t:ℝ),q0a Θ<=σ->σ<=2->‖logDeriv (Goldbach.regularizedL χ) ((σ:ℂ)+(t:ℂ)*I)‖<=C*q3 (2*(q:ℝ)*(2+|t|)):=by
 obtain ⟨C0,hC0,h1⟩:=Goldbach.norm_logDeriv_regularizedL_le;let d:ℝ:=(1 - Θ)/2;have hd:0< d:=by dsimp[d];linarith
 refine ⟨C0*(1+d⁻¹),b9 hC0 (by positivity),?_⟩
 intro q _ χ σ t v o;have h4:(⟨σ,t⟩:ℂ)=(σ:ℂ)+(t:ℂ)*I:=by apply Complex.ext <;> simp
 rw[<-h4];have z:9/20<=σ:=by linarith [(q58 hΘlo hΘhi).1]
 have h2:∀ ρ:ℂ,0< ρ.re->Goldbach.regularizedL χ ρ=0->d<=‖(⟨σ,t⟩:ℂ) - ρ‖:=by
  intro ρ l i;have h5:ρ.re<=Θ:=q5l h0 χ l i;have h3:=uh ((⟨σ,t⟩:ℂ) - ρ);rw[sub_re] at h3;change σ - ρ.re<=‖(⟨σ,t⟩:ℂ) - ρ‖ at h3;dsimp[d,q0a] at v ⊢;linarith
 have hb:=h1 q χ t σ d z o hd h2
 linarith [show C0*q3 (2*(q:ℝ)*(2+|t|))*(1+d⁻¹)=
  C0*(1+d⁻¹)*q3 (2*(q:ℝ)*(2+|t|)) by ring]
lemma qfi {x h i l:ℝ} (hx:2<=x) (hh:0< h) (hp:h<=x)
   (hg:1/2<=i) (hj:i<=1) (he:0< l) (hf:l<1) (t:ℝ) :
   ‖GoldbachSmoothing.kernel x h ((i:ℂ)+(t:ℂ)*I)‖<=32*x^i*(x/h)^l*(1+|t|)^(-(1+l)):=by
 let u:ℝ:=1+|t|
 let s:ℂ:=(i:ℂ)+(t:ℂ)*I;have z:0< x:=by linarith
 have hu:0< u:=by dsimp[u];positivity
 have v:s.re=i:=by simp[s]
 have h5:s.im=t:=by simp[s]
 have hn:u/3<=‖s‖:=by
   have hr:(1/2:ℝ)<=‖s‖:=hg.trans (v ▸ uh s);have hi:|t|<=‖s‖:=(by simpa only [h5] using nu s);dsimp[u];linarith
 have hm:u/2<=‖s+1‖:=by{
have hr:(3/2:ℝ)<=‖s+1‖:=by
 have h:=uh (s+1);simp only[add_re,v,one_re] at h;linarith
have hi:|t|<=‖s+1‖:=(by simpa only [add_im,h5,one_im,dk] using nu (s+1));dsimp[u];linarith}
 have h4:x+h<=2*x:=by linarith
 have hd:‖GoldbachSmoothing.kernel x h s‖<=6*x^i/u:=by{
have h0:(x+h)^s.re<=2*x^i:=by{
rw[v]
calc
 (x+h)^i<=(2*x)^i:=z2 (by positivity) h4 (by linarith)
 _ = (2:ℝ)^i*x^i:=Real.mul_rpow (by norm_num) z.le
 _ <=2*x^i:=q7
  (by simpa only [za] using qg (by norm_num) hj)
  (vg z.le i)}
calc
 ‖GoldbachSmoothing.kernel x h s‖<=(x+h)^s.re/‖s‖:=
  GoldbachSmoothing.norm_kernel_le z hh (by rw[v];linarith)
 _ <=(2*x^i)/(u/3):=(qm h0 (v7 _)).trans
   (yd (by positivity) (by positivity) hn)
 _ = 6*x^i/u:=by rw[div_div_eq_mul_div];ring}
 have h7:‖GoldbachSmoothing.kernel x h s‖<=30*x^i*(x/h)/u^2:=by{
have h0:(x+h)^(s.re+1)+x^(s.re+1)<=5*x^(i+1):=by{
rw[v]
have h6:(2:ℝ)^(i+1)<=4:=by
 calc
  (2:ℝ)^(i+1)<=(2:ℝ)^(2:ℝ):=
   qg (by norm_num) (by linarith)
  _ = 4:=by norm_num [k8]
have h1:(x+h)^(i+1)<=4*x^(i+1):=by{
calc
 (x+h)^(i+1)<=(2*x)^(i+1):=
  z2 (by positivity) h4 (by linarith)
 _ = (2:ℝ)^(i+1)*x^(i+1):=Real.mul_rpow (by norm_num) z.le
 _ <=4*x^(i+1):=q7 h6 (vg z.le _)}
linarith}
have ha:h*(u/3)*(u/2)<=h*‖s‖*‖s+1‖:=
 ql (q5 hn hh.le) hm (by positivity) (by positivity)
calc
 ‖GoldbachSmoothing.kernel x h s‖<=((x+h)^(s.re+1)+x^(s.re+1))/(h*‖s‖*‖s+1‖):=GoldbachSmoothing.norm_kernel_le_tail z hh
 _ <=(5*x^(i+1))/(h*(u/3)*(u/2)):=
  (qm h0 (by positivity)).trans
   (yd (by positivity) (by positivity) ha)
 _ = 30*(x^i*x)/(h*u^2):=by
  rw[Real.rpow_add_one z.ne'];field_simp [hh.ne',hu.ne'];ring
 _ = 30*x^i*(x/h)/u^2:=by field_simp [hh.ne',hu.ne']}
 change ‖GoldbachSmoothing.kernel x h s‖<=32*x^i*(x/h)^l*u^(-(1+l));have o:0< x/h:=nb z hh
 by_cases hb:u<=x/h
 {
have h2:u^l<=(x/h)^l:=z2 hu.le hb he.le
have h3:u⁻¹=u^l*u^(-(1+l)):=by
 rw[<-vh hu,show l+-(1+l)=(-1:ℝ) by ring,ke]
calc
 ‖GoldbachSmoothing.kernel x h s‖<=6*x^i/u:=hd
 _ <=32*x^i/u:=
  qm (q7 (by norm_num) (by positivity)) hu.le
 _ = 32*x^i*u^l*u^(-(1+l)):=by rw[z7,h3];ring
 _ <=32*x^i*(x/h)^l*u^(-(1+l)):=
  q7 (q5 h2 (by positivity)) (by positivity)}
 {
have hl:x/h< u:=lt_of_not_ge hb
have h2:(x/h)^(1-l)<=u^(1-l):=z2 o.le hl.le (ao.mpr hf).le;have h8:x/h=(x/h)^l*(x/h)^(1-l):=(by rw[<-vh o,add_sub_cancel,za])
have h3:u^(1-l)/u^2=u^(-(1+l)):=by
 rw[<-k8,<-m9 hu];congr 1;ring
calc
 ‖GoldbachSmoothing.kernel x h s‖<=30*x^i*(x/h)/u^2:=h7
 _ <=32*x^i*(x/h)/u^2:=qm
   (q7 (q7 (by norm_num) (by positivity)) o.le)
   (z4 u)
 _ = (32*x^i*(x/h)^l)*(x/h)^(1-l)/u^2:=by
  conv_lhs=>rw[h8]
  ring
 _ <=(32*x^i*(x/h)^l)*u^(1-l)/u^2:=
  qm (q5 h2 (by positivity)) (z4 u)
 _ = 32*x^i*(x/h)^l*u^(-(1+l)):=by rw[fe,h3]}
lemma qcz {v1 i l:ℝ}
  (ja:v1< i) (k2:1/2<=i) (hp:i<1)
  (hj:0< l) (vw:l<1/4) :
  ∃ D:ℝ,0< D/\∀ (a:ℕ->ℂ) (F:ℂ->ℂ) (M B:ℝ) (X:ℕ),a 0=0->0<=M->0<=B->2<=X->(∀ n:ℕ,‖a n‖<=M)->AnalyticOnNhd ℂ F {z:ℂ | v1< z.re}->(∀ z:ℂ,1< z.re->F z=LSeries a z)->(∀ σ∈Icc i 2,∀ t:ℝ,‖F ((σ:ℂ)+(t:ℂ)*I)‖<=B*(2+|t|)^l)->‖∑ n∈q9 1 X,a n‖<=M*(X:ℝ)^i+D*B*(X:ℝ)^(i+2*l):=by
 let w:ℝ->ℝ:=fun t=>(1+|t|)^(-(1+l));have hwNonneg (t:ℝ):0<=w t:=by dsimp[w];positivity
 have hm:wl w:=by
  simpa only [w,vb] using
    integrable_one_add_norm (E:=ℝ) (r:=1+l) (by simp;linarith)
 have w2:0<=∫ t:ℝ,w t:=p9 hwNonneg;let D:ℝ:=(1/(2*v4))*(64*(1+∫ t:ℝ,w t));refine ⟨D,by dsimp[D];positivity,?_⟩
 intro a F M B X ha0 hM hB hX ha hF hFL hFbound;let x:ℝ:=(X:ℝ);let h:ℝ:=x^i;have wt:2<=x:=by dsimp[x];exact_mod_cast hX
 have h3:0< x:=by linarith
 have v:0< h:=wx h3 i
 have w0:h<=x:=by
  dsimp[h];simpa only [za] using qg (by linarith:(1:ℝ)<=x) hp.le
 have he:Summable fun n:ℕ=>‖LSeries.term a (2:ℂ) n‖:=by{
have h1:Summable (fun n:ℕ=>M*((n:ℝ)^2)⁻¹):=
  (ah.mpr (by decide)).mul_left M
refine h1.of_nonneg_of_le (fun _=>v7 _) (fun n=>?_);rw[LSeries.norm_term_eq]
by_cases hn:n=0
. simp[hn]
. simp only[hn,↓reduceIte,Complex.re_ofNat]
  rw[show (2:ℝ)=((2:ℕ):ℝ) by norm_num,qq,z7]
  exact q7 (ha n) (by positivity)}
 have h5:=GoldbachSmoothing.cutoff_tsum_eq_vertical a ha0 h3 v (by norm_num:(0:ℝ)<2) he
 have js:wl (fun t:ℝ=>LSeries a ((2:ℂ)+(t:ℂ)*I)*GoldbachSmoothing.kernel x h ((2:ℂ)+(t:ℂ)*I)):=
  GoldbachSmoothing.integrable_LSeries_mul_kernel a h3 v (by norm_num) he
 let K:=GoldbachSmoothing.kernel x h;let G (z:ℂ):ℂ:=F z*K z;let lo (n:ℕ):ℝ:=-((n:ℝ)+1);let up (n:ℕ):ℝ:=(n:ℝ)+1
 have h6:Tendsto lo atTop atBot:=by
  simpa only [lo,Function.comp_def] using tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
 have h8:Tendsto up atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds;let Lbound:ℝ:=64*(1+∫ t:ℝ,w t)*B*x^(i+2*l)
 have hLeftBound (n:ℕ):‖∫ t:ℝ in lo n..up n,G ((i:ℂ)+(t:ℂ)*I)‖<=Lbound:=by{
let Cvert:ℝ:=64*B*x^(i+2*l);have hv:0<=Cvert:=by dsimp[Cvert];positivity
have k1:(x/h)^(2*l)<=x^(2*l):=by{
have h1:x/h<=x:=by
 have ug:1<=h:=y9 (by linarith) (by linarith)
 exact div_le_self h3.le ug
exact z2 (yx h3.le v.le) h1 (by positivity)}
have hPoint (t:ℝ):‖G ((i:ℂ)+(t:ℂ)*I)‖<=Cvert*w t:=by{
let u:ℝ:=1+|t|
have hu:0< u:=by dsimp[u];positivity
have vc:(2+|t|)^l<=2*u^l:=by{
calc
 (2+|t|)^l<=(2*u)^l:=
  z2 (by positivity) (by dsimp[u];linarith [z9 t]) hj.le
 _ = (2:ℝ)^l*u^l:=Real.mul_rpow (by norm_num) hu.le
 _ <=2*u^l:=q7
  (by simpa only [za] using
    qg (by norm_num:(1:ℝ)<=2) (by linarith:l<=1))
  (vg hu.le l)}
have vs:‖F ((i:ℂ)+(t:ℂ)*I)‖<=2*B*u^l:=
 (hFbound i ⟨zo,by linarith⟩ t).trans
  (by linarith [q5 vc hB])
have vu:=qfi wt v w0 k2 hp.le (by positivity:0<2*l)
 (by linarith:2*l<1) t
have hi:x^i*x^(2*l)=x^(i+2*l):=(vh h3 _ _).symm
have j1:u^l*u^(-(1+2*l))=w t:=by
 dsimp[w,u];rw[<-vh hu];congr 1;ring
change ‖F ((i:ℂ)+(t:ℂ)*I)*K ((i:ℂ)+(t:ℂ)*I)‖<=Cvert*w t;rw[vn]
calc
 _ <=(2*B*u^l)*(32*x^i*(x/h)^(2*l)*u^(-(1+2*l))):=
  ql vs vu (v7 _) (by positivity)
 _ <=(2*B*u^l)*(32*x^i*x^(2*l)*u^(-(1+2*l))):=q5
   (q7 (q5 k1 (by positivity)) (by positivity))
   (by positivity)
 _ = 64*B*(x^i*x^(2*l))*(u^l*u^(-(1+2*l))):=by ring
 _ = Cvert*w t:=by rw[hi,j1]}
have ht:Continuous (fun t:ℝ=>G ((i:ℂ)+(t:ℂ)*I)):=by{
have hl:Continuous (fun t:ℝ=>(i:ℂ)+(t:ℂ)*I):=continuous_const.add (continuous_ofReal.mul continuous_const)
have vi:Continuous (fun t:ℝ=>F ((i:ℂ)+(t:ℂ)*I)):=continuous_iff_continuousAt.mpr fun t=>
  (hF _ (by simpa using ja)).continuousAt.comp hl.continuousAt
have vt:Continuous (fun t:ℝ=>K ((i:ℂ)+(t:ℂ)*I)):=continuous_iff_continuousAt.mpr fun t=>
  (GoldbachSmoothing.kernel_analytic h3 v _ (by simp;linarith)).continuousAt.comp hl.continuousAt
exact vi.mul vt}
have hg:wl (fun t:ℝ=>G ((i:ℂ)+(t:ℂ)*I)):=(hm.const_mul Cvert).mono' ht.aestronglyMeasurable (Eventually.of_forall hPoint)
calc
  ‖∫ t:ℝ in lo n..up n,G ((i:ℂ)+(t:ℂ)*I)‖
   <= ∫ t in Ι (lo n) (up n),‖G ((i:ℂ)+(t:ℂ)*I)‖:=xy
  _ <=∫ t:ℝ,‖G ((i:ℂ)+(t:ℂ)*I)‖:=setIntegral_le_integral hg.norm (ae_of_all _ fun _=>v7 _)
  _ <=∫ t:ℝ,Cvert*w t:=integral_mono hg.norm (hm.const_mul Cvert) hPoint
  _ = Cvert*∫ t:ℝ,w t:=wf Cvert w
  _ <=Cvert*(1+∫ t:ℝ,w t):=q5 (by linarith) hv
  _ = Lbound:=by dsimp[Lbound,Cvert];ring}
 let horiz (u:ℝ):ℂ:=∫ σ:ℝ in i..2,G ((σ:ℂ)+(u:ℂ)*I)
 have hHorizBound (u:ℝ) (hu1:1<=|u|) :‖horiz u‖<=((2-i)*(3*B*((x+h)^3+x^3)/h))/|u|:=by{
have k0:0 < |u|:=zero_lt_one.trans_le hu1
have hr:∀ σ∈uIoc i 2,‖G ((σ:ℂ)+(u:ℂ)*I)‖<=(3*B*((x+h)^3+x^3)/h)/|u|:=by{
intro σ ho;rw[uIoc_of_le (by linarith:i<=2)] at ho
let z:ℂ:=(σ:ℂ)+(u:ℂ)*I
have jb:‖F z‖<=3*B*|u|:=by{
have h1:=hFbound σ ⟨ho.1.le,ho.2⟩ u
have h2:(2+|u|)^l<=3*|u|:=by{
calc
 (2+|u|)^l<=(3*|u|)^l:=
   z2 (by positivity) (by linarith) hj.le
 _ <=(3*|u|)^(1:ℝ):=
   qg (by linarith) (by linarith)
 _ = 3*|u|:=za _}
exact h1.trans (by linarith [q5 h2 hB])}
have ji:‖K z‖<=((x+h)^3+x^3)/(h*|u|^2):=by{
have w1:|u|<=‖z‖:=(by simpa[z] using nu z);have uv:|u|<=‖z+1‖:=(by simpa[z] using nu (z+1));have h9:z.re=σ:=(by simp[z])
have u3:(x+h)^(z.re+1)+x^(z.re+1)<=(x+h)^3+x^3:=by{
have h1:(x+h)^(z.re+1)<=(x+h)^(3:ℝ):=
 qg (by linarith:(1:ℝ)<=x+h) (by rw[h9];linarith [ho.2])
have h2:x^(z.re+1)<=x^(3:ℝ):=
 qg (by linarith:(1:ℝ)<=x) (by rw[h9];linarith [ho.2])
have h:=zb h1 h2;simpa only [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,qq] using h}
have u1:h*|u|^2<=h*‖z‖*‖z+1‖:=by
 calc
  h*|u|^2=h*(|u| * |u|):=by rw[pow_two]
  _ <=h*(‖z‖*‖z+1‖):=q5 (ql w1 uv (z9 _) (v7 _)) v.le
  _ = h*‖z‖*‖z+1‖:=by ring
calc
 ‖K z‖<=((x+h)^(z.re+1)+x^(z.re+1))/(h*‖z‖*‖z+1‖):=GoldbachSmoothing.norm_kernel_le_tail h3 v
 _ <=((x+h)^3+x^3)/(h*‖z‖*‖z+1‖):=
  qm u3 (by positivity)
 _ <=((x+h)^3+x^3)/(h*|u|^2):=
  yd (by positivity) (by positivity) u1}
change ‖F z*K z‖<=_;rw[vn]
calc
 ‖F z‖*‖K z‖<=(3*B*|u|)*(((x+h)^3+x^3)/(h*|u|^2)):=
  ql jb ji (v7 _) (by positivity)
 _ = (3*B*((x+h)^3+x^3)/h)/|u|:=by field_simp [v.ne',k0.ne']}
calc
  ‖horiz u‖<=((3*B*((x+h)^3+x^3)/h)/|u|)*|2-i|:=my hr
  _ = ((2-i)*(3*B*((x+h)^3+x^3)/h))/|u|:=by
   rw[vz (by linarith:0<=2-i)];ring}
 have hHorizZero (u:ℕ->ℝ) (hu:Tendsto (fun n=>|u n|) atTop atTop) :Tendsto (fun n=>horiz (u n)) atTop (𝓝 0):=by{
let Ch:=(2-i)*(3*B*((x+h)^3+x^3)/h)
have u2:Tendsto (fun n=>Ch/|u n|) atTop (𝓝 0):=by
  simpa only [z7,zk,Function.comp_def] using (tendsto_const_nhds:Tendsto (fun _ : ℕ=>Ch) atTop (𝓝 Ch)).mul
    (tendsto_inv_atTop_zero.comp hu)
refine squeeze_zero_norm' ?_ u2
filter_upwards [hu.eventually_ge_atTop 1] with n hn
exact hHorizBound (u n) hn}
 have hf:Tendsto (fun n=>I*(horiz (lo n)-horiz (up n))) atTop (𝓝 0):=by{
have hy:Tendsto (fun n=>|lo n|) atTop atTop:=tendsto_abs_atBot_atTop.comp h6;have j0:Tendsto (fun n=>|up n|) atTop atTop:=tendsto_abs_atTop_atTop.comp h8
simpa only [sub_zero,zk] using (tendsto_const_nhds:Tendsto (fun _ : ℕ=>I) atTop (𝓝 I)).mul
   ((hHorizZero lo hy).sub (hHorizZero up j0))}
 have hRect (n:ℕ) :(∫ t:ℝ in lo n..up n,LSeries a ((2:ℂ)+(t:ℂ)*I)*K ((2:ℂ)+(t:ℂ)*I))=(∫ t:ℝ in lo n..up n,G ((i:ℂ)+(t:ℂ)*I))+(2*v4) • ((0:ℂ)-0)+I*(horiz (lo n)-horiz (up n)):=by{
have hw:DifferentiableOn ℂ G (uIcc i 2 ×ℂ uIcc (lo n) (up n)):=by{
intro z hz
have h9:i<=z.re:=by
 have h1:=(mem_reProdIm.mp hz).1;rw[uIcc_of_le (by linarith:i<=2)] at h1
 exact h1.1
have jb:DifferentiableAt ℂ F z:=(hF z (ja.trans_le h9)).differentiableAt
have ji:DifferentiableAt ℂ K z:=
 (GoldbachSmoothing.kernel_analytic h3 v z (by change 0< z.re;linarith)).differentiableAt
exact (jb.mul ji).differentiableWithinAt}
have jt:Goldbach.rectBoundaryIntegral G i 2 (lo n) (up n)=2*(v4:ℂ)*I*0:=by
  rw[zk];simpa only [Goldbach.rectBoundaryIntegral,kq] using Complex.integral_boundary_rect_eq_zero_of_differentiableOn G ⟨i,lo n⟩ ⟨2,up n⟩ hw
have h7:=Goldbach.right_vertical_integral_of_rect jt
have hd:(∫ t:ℝ in lo n..up n,G (((2:ℝ):ℂ)+(t:ℂ)*I))=∫ t:ℝ in lo n..up n,LSeries a ((2:ℂ)+(t:ℂ)*I)*K ((2:ℂ)+(t:ℂ)*I):=by
  refine bd fun t _=>?_;simp only[G,ofReal_ofNat];rw[hFL _ (by simp)]
rw[hd] at h7;simpa[horiz] using h7}
 have h0:=Goldbach.vertical_contour_error_le js h6 h8 hf
  (Eventually.of_forall hRect) (Eventually.of_forall hLeftBound)
  (Eventually.of_forall fun _ : ℕ=>(by simp:‖(0:ℂ)‖<=0))
 rw[sub_zero,dk] at h0
 have o:‖∑' n,a n*GoldbachSmoothing.cutoff x h n‖<=D*B*x^(i+2*l):=by{
rw[h5]
calc
  ‖(1/(2*v4)) • ∫ t:ℝ,LSeries a (((2:ℝ):ℂ)+(t:ℂ)*I)*K (((2:ℝ):ℂ)+(t:ℂ)*I)‖
   <= (1/(2*v4))*Lbound:=by simpa only [ofReal_ofNat] using h0
  _ = D*B*x^(i+2*l):=by dsimp[D,Lbound];ring}
 have h4:=GoldbachSmoothing.norm_cutoff_sub_sharp a X v hM (fun n _=>ha n)
 have hb:(∑ n∈qi (X+1),a n)=∑ n∈q9 1 X,a n:=by
  have uf:qi (X+1)=insert 0 (q9 1 X):=by ext n;simp;omega
  rw[uf,yv (by simp),ha0,m7]
 rw[<-hb]
 calc
  ‖∑ n∈qi (X+1),a n‖
    <= ‖(∑' n,a n*GoldbachSmoothing.cutoff x h n) - ∑ n∈qi (X+1),a n‖+‖∑' n,a n*GoldbachSmoothing.cutoff x h n‖:=by{
have j2:=k9
 ((∑ n∈qi (X+1),a n) - ∑' n,a n*GoldbachSmoothing.cutoff x h n)
 (∑' n,a n*GoldbachSmoothing.cutoff x h n)
rw[es,norm_sub_rev] at j2;exact j2}
  _ <=h*M+D*B*x^(i+2*l):=zb h4 o
  _ = M*x^i+D*B*x^(i+2*l):=by dsimp[h];ring
lemma q5y {q H:ℕ} (χ:DirichletCharacter ℂ q) (n:ℕ) :(χ.changeLevel (v6 q H)) (n:ZMod (q*H))=χ (n:ZMod q)*(if n.Coprime H then (1:ℂ) else 0):=by{
by_cases i:n.Coprime (q*H)
. have hq:n.Coprime q:=(db.mp i).1;have hH:n.Coprime H:=(db.mp i).2;rw[v8 hH,wh]
  have l:=ft χ (v6 q H)
   (ZMod.unitOfCoprime n i)
  rw[ZMod.coe_unitOfCoprime,iw (v6 q H)] at l;exact l
. have v:(χ.changeLevel (v6 q H)) (n:ZMod (q*H))=0:=r7 _ (fun hu=>i ((ya n (q*H)).mp hu));rw[v]
  by_cases hH:n.Coprime H
  . have o:¬ n.Coprime q:=fun hq=>i (db.mpr ⟨hq,hH⟩);have z:χ (n:ZMod q)=0:=r7 _ (fun hu=>o ((ya n q).mp hu));simp[z]
  . simp[hH]}
lemma qgq {q M:ℕ} [NeZero q] [NeZero M] (z:q ∣ M)
  {l:DirichletCharacter ℂ q} (o:l≠1) :
  l.changeLevel z≠1:=by
 intro v
 have hc:l.conductor=1:=by
  have h:=qt DirichletCharacter.conductor v;rwa[DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_one] at h
 have i:l.primitiveCharacter=1:=by{
ext x
have hx:x=1:=by
 haveI:Unique (ZMod l.conductor):=by rw[hc];infer_instance
 exact Subsingleton.elim x 1
simp[hx]}
 apply o;rw[<-DirichletCharacter.changeLevel_primitiveCharacter l,i,i7]
lemma q9r {Θ eps:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1)
   (hi:q7f Θ) (ha:0< eps) :
   ∃ C:ℝ,1<=C/\∀ (q H X:ℕ) [NeZero q] [NeZero H],1<=X->∀ (χ:DirichletCharacter ℂ q) (t0:ℝ),‖∑ n∈q9 1 X,χ (n:ZMod q)*(if n.Coprime H then (1:ℂ) else 0)*((μ n:ℤ):ℂ)*(n:ℂ)^((t0:ℂ)*I)‖<=C*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(X:ℝ)^(q0a Θ+eps):=by
 let e1:ℝ:=min (eps/2) (1/8);have l:0< e1:=lt_min (half_pos ha) (by norm_num)
 have hp:e1<1/4:=sv (fx _ _) (by norm_num)
 have hv:2*e1<=eps:=by
   have h:e1<=eps/2:=la _ _;linarith
 have hb:=q58 hΘlo hΘhi;obtain ⟨Cinv,hj,hm⟩:=qpv hΘlo hΘhi hi l;obtain ⟨Dp,k2,h8⟩:=qcz hb.2.1 (by linarith) hb.2.2 l hp
 refine ⟨max 1 (1+Dp*Cinv),vk _ _,?_⟩;intro q H X _ _ hX χ t0;have k0:(1:ℝ)<=(q:ℝ):=by exact_mod_cast cf.mpr (NeZero.ne q)
 have ja:(1:ℝ)<=(H:ℝ):=by exact_mod_cast cf.mpr (NeZero.ne H)
 have u1:(2:ℝ)<=2+|t0|:=le_add_of_nonneg_right (z9 t0)
 have i:(1:ℝ)<=(q:ℝ)*(H:ℝ)*(2+|t0|):=
   sx (sx k0 ja) (by linarith)
 have hu:(1:ℝ)<=(X:ℝ):=by exact_mod_cast hX
 by_cases ho:X=1
 {
subst ho;simp only[Finset.Icc_self,Finset.sum_singleton,b8,one_cpow,wh,Real.one_rpow]
have h7:‖χ (1:ZMod q)*(if qy 1 H then (1:ℂ) else 0)*((μ 1:ℤ):ℂ)‖<=1:=by{
rw[vn,vn];have h1:‖χ (1:ZMod q)‖<=1:=χ.norm_le_one _;have h2:‖(if qy 1 H then (1:ℂ) else 0)‖<=1:=(by split_ifs <;> simp);have h3:‖((μ 1:ℤ):ℂ)‖<=1:=(by simp)
calc
 ‖χ (1:ZMod q)‖*‖(if qy 1 H then (1:ℂ) else 0)‖*‖((μ 1:ℤ):ℂ)‖
   <= (1*1)*1:=ql (ql h1 h2 (v7 _) wm) h3
    (v7 _) (by norm_num)
 _ = 1:=by norm_num}
have h9:(1:ℝ)<=((q:ℝ)*(H:ℝ)*(2+|t0|))^eps:=y9 i ha.le
calc
  _ <=1:=h7
  _ <=max 1 (1+Dp*Cinv)*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps:=sx (vk _ _) h9}
 have jb:2<=X:=by omega
 haveI:NeZero (q*H):=⟨gw (NeZero.ne q) (NeZero.ne H)⟩
 let v:DirichletCharacter ℂ (q*H):=χ.changeLevel (v6 q H);let a:ℕ->ℂ:=fun n=>if n=0 then 0 else v (n:ZMod (q*H))*((μ n:ℤ):ℂ)*(n:ℂ)^((t0:ℂ)*I);let F:ℂ->ℂ:=fun z=>qph v (z-(t0:ℂ)*I);have ji:a 0=0:=by simp[a]
 have hg:∀ n:ℕ,‖a n‖<=1:=by{
intro n;dsimp[a]
split_ifs with hn
. simp
. rw[vn,vn]
  have h1:‖v (n:ZMod (q*H))‖<=1:=v.norm_le_one _;have h2:‖((μ n:ℤ):ℂ)‖<=1:=(by rw[tn];exact_mod_cast (yh (n:=n)))
  have h3:‖(n:ℂ)^((t0:ℂ)*I)‖=1:=by
   rw[yg (z6 hn)];simp[cj]
  rw[h3,wh];exact (ql h1 h2 (v7 _) wm).trans_eq (wh 1)}
 have hl:AnalyticOnNhd ℂ F {z:ℂ | Θ< z.re}:=by
   intro z hz;have o:Θ<(z-(t0:ℂ)*I).re:=(by simpa using hz);exact (qj0 hΘlo hi v _ o).comp (analyticAt_id.sub analyticAt_const)
 have j2:∀ z:ℂ,1< z.re->F z=LSeries a z:=by{
intro z hz;have o:1<(z-(t0:ℂ)*I).re:=(by simpa using hz);dsimp[F];rw[qkl v o];unfold LSeries;refine tsum_congr fun n=>?_
by_cases hn:n=0
. simp[hn]
. simp only[LSeries.term_of_ne_zero hn,a,qu hn];have jt:(n:ℂ)≠0:=(by exact_mod_cast hn);rw[cpow_sub _ _ jt,div_div_eq_mul_div]}
 let B:ℝ:=Cinv*((q:ℝ)*(H:ℝ)*(2+|t0|))^e1
 have h6:∀ σ∈Icc (q0a Θ) 2,∀ t:ℝ,‖F ((σ:ℂ)+(t:ℂ)*I)‖<=B*(2+|t|)^e1:=by{
intro σ hb t;have hr:((σ:ℂ)+(t:ℂ)*I)-(t0:ℂ)*I=(σ:ℂ)+((t-t0:ℝ):ℂ)*I:=(by push_cast;ring);dsimp[F];rw[hr];have hw:=hm (q*H) v σ (t-t0) hb.1 hb.2
have ht:2+|t-t0|<=(2+|t0|)*(2+|t|):=by
  have h1:|t-t0|<=|t|+|t0|:=(by simpa[sub_eq_add_neg] using lf t (-t0));nlinarith [z9 t,z9 t0]
have hq:((q*H:ℕ):ℝ)*(2+|t-t0|)<=((q:ℝ)*(H:ℝ)*(2+|t0|))*(2+|t|):=by
  rw[zj,w8 ((q:ℝ)*(H:ℝ))];exact q5 ht (qs (qf q) (qf H))
calc
  ‖qph v ((σ:ℂ)+((t-t0:ℝ):ℂ)*I)‖
   <= Cinv*(((q*H:ℕ):ℝ)*(2+|t-t0|))^e1:=hw
  _ <=Cinv*(((q:ℝ)*(H:ℝ)*(2+|t0|))*(2+|t|))^e1:=
     q5 (z2 (by positivity) hq l.le) hj.le
  _ = B*(2+|t|)^e1:=by{
dsimp[B];rw[Real.mul_rpow (by positivity) (by positivity)]
ring}}
 have hd:(∑ n∈q9 1 X,χ (n:ZMod q)*(if n.Coprime H then (1:ℂ) else 0)*((μ n:ℤ):ℂ)*(n:ℂ)^((t0:ℂ)*I))=∑ n∈q9 1 X,a n:=by
   refine q6 rfl fun n hn=>?_;have js:n≠0:=(by have:=(qk.mp hn).1;omega);simp only[a,qu js,v,q5y]
 rw[hd];have hP:=h8 a F 1 B X ji wm (by dsimp[B];positivity) jb hg hl j2 h6
 have he:(X:ℝ)^(q0a Θ)<=(X:ℝ)^(q0a Θ+eps):=
   qg hu (by linarith)
 have hf:(X:ℝ)^(q0a Θ+2*e1)<=(X:ℝ)^(q0a Θ+eps):=
   qg hu (by linarith)
 have h5:((q:ℝ)*(H:ℝ)*(2+|t0|))^e1<=((q:ℝ)*(H:ℝ)*(2+|t0|))^eps:=
   qg i (by linarith)
 have h4:(1:ℝ)<=((q:ℝ)*(H:ℝ)*(2+|t0|))^eps:=y9 i ha.le
 calc
   ‖∑ n∈q9 1 X,a n‖
     <= 1*(X:ℝ)^(q0a Θ)+Dp*B*(X:ℝ)^(q0a Θ+2*e1):=hP
   _ <=((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(X:ℝ)^(q0a Θ+eps)+Dp*Cinv*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(X:ℝ)^(q0a Θ+eps):=by{
apply zb
. rw[zf];exact he.trans (kk (by positivity) h4)
. dsimp[B]
  calc
   Dp*(Cinv*((q:ℝ)*(H:ℝ)*(2+|t0|))^e1)*(X:ℝ)^(q0a Θ+2*e1)
    = Dp*Cinv*((q:ℝ)*(H:ℝ)*(2+|t0|))^e1*(X:ℝ)^(q0a Θ+2*e1):=by ring
   _ <=Dp*Cinv*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(X:ℝ)^(q0a Θ+eps):=
     ql (q5 h5 (by positivity)) hf
      (by positivity) (by positivity)}
   _ = (1+Dp*Cinv)*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(X:ℝ)^(q0a Θ+eps):=by ring
   _ <=max 1 (1+Dp*Cinv)*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(X:ℝ)^(q0a Θ+eps):=q7
        (q7 (vf _ _) (by positivity)) (by positivity)
lemma qd8 {Θ eps:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1)
   (hl:q7f Θ) (h7:0< eps) :
   ∃ C:ℝ,1<=C/\∀ (q H X:ℕ) [NeZero q] [NeZero H],1<=X->∀ (χ:DirichletCharacter ℂ q),χ≠1->‖∑ n∈q9 1 X,χ (n:ZMod q)*(if n.Coprime H then (1:ℂ) else 0)‖<=C*((q:ℝ)*(H:ℝ))^eps*(X:ℝ)^(q0a Θ+eps):=by
 let v:ℝ:=min (eps/2) (1/8);have o:0< v:=lt_min (half_pos h7) (by norm_num)
 have hj:v<1/4:=sv (fx _ _) (by norm_num)
 have ho:2*v<=eps:=by
   have h:v<=eps/2:=la _ _;linarith
 have h8:=q58 hΘlo hΘhi;obtain ⟨CL,hy,hq⟩:=qfh hΘlo hΘhi hl o;obtain ⟨Dp,j0,h6⟩:=qcz h8.2.1 (by linarith) h8.2.2 o hj
 refine ⟨max 1 (1+Dp*CL),vk _ _,?_⟩;intro q H X _ _ hX χ hχ;have ja:(1:ℝ)<=(q:ℝ):=by exact_mod_cast cf.mpr (NeZero.ne q)
 have j1:(1:ℝ)<=(H:ℝ):=by exact_mod_cast cf.mpr (NeZero.ne H)
 have i:(1:ℝ)<=(q:ℝ)*(H:ℝ):=by nlinarith
 have hm:(1:ℝ)<=(X:ℝ):=by exact_mod_cast hX
 by_cases hi:X=1
 {
subst hi;simp only[Finset.Icc_self,Finset.sum_singleton,b8,Real.one_rpow,wh]
have h5:‖χ (1:ZMod q)*(if qy 1 H then (1:ℂ) else 0)‖<=1:=by
 rw[vn];have h1:‖χ (1:ZMod q)‖<=1:=χ.norm_le_one _;have h2:‖(if qy 1 H then (1:ℂ) else 0)‖<=1:=(by split_ifs <;> simp);exact (ql h1 h2 (v7 _) wm).trans_eq (wh 1)
exact h5.trans (sx (vk _ _) (y9 i h7.le))}
 have hr:2<=X:=by omega
 haveI:NeZero (q*H):=⟨gw (NeZero.ne q) (NeZero.ne H)⟩
 let l:DirichletCharacter ℂ (q*H):=χ.changeLevel (v6 q H);have hf:l≠1:=qgq (v6 q H) hχ;let a:ℕ->ℂ:=fun n=>if n=0 then 0 else l (n:ZMod (q*H));have ht:a 0=0:=by simp[a]
 have hd:∀ n:ℕ,‖a n‖<=1:=by{
intro n;dsimp[a];split_ifs
. simp
. exact l.norm_le_one _}
 have hg:AnalyticOnNhd ℂ l.LFunction {z:ℂ | Θ< z.re}:=fun z _=>(DirichletCharacter.differentiable_LFunction hf).analyticAt z
 have hp:∀ z:ℂ,1< z.re->l.LFunction z=LSeries a z:=by
   intro z hz;rw[DirichletCharacter.LFunction_eq_LSeries l hz];exact LSeries_congr (fun hn=>by simp[a,hn]) z
 let B:ℝ:=CL*((q:ℝ)*(H:ℝ))^v
 have h4:∀ σ∈Icc (q0a Θ) 2,∀ t:ℝ,‖l.LFunction ((σ:ℂ)+(t:ℂ)*I)‖<=B*(2+|t|)^v:=by{
intro σ h8 t;have he:=hq (q*H) l hf σ t h8.1 h8.2;rw[zj,Real.mul_rpow (by positivity) (by positivity)] at he
simpa[B,w8] using he}
 have h9:(∑ n∈q9 1 X,χ (n:ZMod q)*(if n.Coprime H then (1:ℂ) else 0))=∑ n∈q9 1 X,a n:=by
   refine q6 rfl fun n hn=>?_;have hu:n≠0:=(by have:=(qk.mp hn).1;omega);simp only[a,qu hu,l,q5y]
 rw[h9]
 have hP:=h6 a l.LFunction 1 B X ht wm (by dsimp[B];positivity) hr
   hd hg hp h4
 have ha:(X:ℝ)^(q0a Θ)<=(X:ℝ)^(q0a Θ+eps):=
   qg hm (by linarith)
 have hb:(X:ℝ)^(q0a Θ+2*v)<=(X:ℝ)^(q0a Θ+eps):=
   qg hm (by linarith)
 have h3:((q:ℝ)*(H:ℝ))^v<=((q:ℝ)*(H:ℝ))^eps:=
   qg i (by linarith)
 have h0:(1:ℝ)<=((q:ℝ)*(H:ℝ))^eps:=y9 i h7.le
 calc
   ‖∑ n∈q9 1 X,a n‖
    <= 1*(X:ℝ)^(q0a Θ)+Dp*B*(X:ℝ)^(q0a Θ+2*v):=hP
   _ <=((q:ℝ)*(H:ℝ))^eps*(X:ℝ)^(q0a Θ+eps)+Dp*CL*((q:ℝ)*(H:ℝ))^eps*(X:ℝ)^(q0a Θ+eps):=by{
apply zb
. rw[zf];exact ha.trans (kk (by positivity) h0)
. dsimp[B]
  calc
   Dp*(CL*((q:ℝ)*(H:ℝ))^v)*(X:ℝ)^(q0a Θ+2*v)
    = Dp*CL*((q:ℝ)*(H:ℝ))^v*(X:ℝ)^(q0a Θ+2*v):=by ring
   _ <=Dp*CL*((q:ℝ)*(H:ℝ))^eps*(X:ℝ)^(q0a Θ+eps):=
     ql (q5 h3 (by positivity)) hb
      (by positivity) (by positivity)}
   _ = (1+Dp*CL)*((q:ℝ)*(H:ℝ))^eps*(X:ℝ)^(q0a Θ+eps):=by ring
   _ <=max 1 (1+Dp*CL)*((q:ℝ)*(H:ℝ))^eps*(X:ℝ)^(q0a Θ+eps):=q7
       (q7 (vf _ _) (by positivity)) (by positivity)
private lemma qlh {x q:ℝ} (hx:2<=x) (hq:1<=q) (t:ℝ) :q3 (2*q*(2+|t|))<=21*q3 (2*q*x)^2*(1+|t|)^(1/20:ℝ):=by{
let u:=1+|t|
let L:=q3 (2*q*x);have h2:1<=u:=by dsimp[u];linarith [z9 t]
have hu:0< u:=zero_lt_one.trans_le h2;have h0:0<2*q:=by linarith
have h5:0< x:=by linarith
have hL:1<=L:=by{
have l:=ka (show (0:ℝ)<2 by norm_num)
norm_num at l
have o:(1:ℝ)<=q3 4:=by
 rw[show (4:ℝ)=2*2 by norm_num,dv (by norm_num) (by norm_num)]
 linarith
exact o.trans (we (by norm_num) (by nlinarith))}
have i:L<=L^2:=by nlinarith [wm.trans hL]
have v:1<=u^(1/20:ℝ):=y9 h2 (by norm_num)
have z:2+|t|<=x*u:=by
 calc
  2+|t|<=2*u:=by dsimp[u];linarith [z9 t]
  _ <=x*u:=q7 hx hu.le
have h7:q3 (2*q*(2+|t|))<=L+q3 u:=by
 have h1:=q5 z h0.le;rw[<-w8] at h1;have hp:=we (by positivity:0<2*q*(2+|t|)) h1
 rwa[dv (gw h0.ne' h5.ne') hu.ne'] at hp
have h3:q3 u<=20*u^(1/20:ℝ):=by
 have h:=lx hu.le (show (0:ℝ)<1/20 by norm_num)
 convert h using 1;ring
have h9:L<=L^2*u^(1/20:ℝ):=i.trans (ny (z4 L) v)
have h8:20*u^(1/20:ℝ)<=20*(L^2*u^(1/20:ℝ)):=
 q5 (kk (by positivity) (hL.trans i)) (by norm_num)
change _ <=21*L^2*u^(1/20:ℝ);linarith}
def q11 (Θ:ℝ):ℝ:=1-9*(1 - Θ)/20
lemma qnl (Θ:ℝ) :q11 Θ=q0a Θ+(1-q0a Θ)/10:=by dsimp[q11,q0a];ring
lemma qbn {Θ:ℝ} (hΘhi:Θ<1):q11 Θ<1:=by dsimp[q11];linarith
set_option maxHeartbeats 6000000 in
private lemma qfu {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1)
  (hQRH:q7f Θ) {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) :
  Continuous (fun t:ℝ=>Goldbach.contourLog χ ((q0a Θ:ℂ)+(t:ℂ)*I)):=by
 have hσ:=q58 hΘlo hΘhi;let z (t:ℝ):ℂ:=(q0a Θ:ℂ)+(t:ℂ)*I;have hcz:Continuous z:=continuous_const.add (continuous_ofReal.mul continuous_const);have hzr (t:ℝ):(z t).re=q0a Θ:=by simp only[z,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,dk]
 have hnz (t:ℝ):Goldbach.regularizedL χ (z t)≠0:=fun hz=>
  (te (by rw[hzr];exact hσ.2.1))
   (q5l hQRH χ (by rw[hzr];linarith) hz)
 have ho (t:ℝ):z t-1≠0:=by
  apply sd.mpr;intro h;have hh:=qt Complex.re h;rw[hzr,one_re] at hh;linarith [hσ.2.2]
 apply continuous_iff_continuousAt.mpr;intro t;have hF:AnalyticAt ℂ (Goldbach.regularizedL χ) (z t):=Goldbach.analytic_regularizedL χ (z t) (jk _);have hLog:AnalyticAt ℂ (logDeriv (Goldbach.regularizedL χ)) (z t):=by simpa only [logDeriv,Pi.div_apply] using hF.deriv.div hF (hnz t)
 have hDen:AnalyticAt ℂ (fun w:ℂ=>w-1) (z t):=analyticAt_id.sub analyticAt_const;have hFlag:AnalyticAt ℂ (fun _ : ℂ=>Goldbach.principalFlag χ) (z t):=analyticAt_const;have hPole:AnalyticAt ℂ (fun w:ℂ=>Goldbach.principalFlag χ/(w-1)) (z t):=hFlag.div hDen (ho t);have hContour:AnalyticAt ℂ (Goldbach.contourLog χ) (z t):=hLog.neg.add hPole;exact hContour.continuousAt.comp (hcz.continuousAt:ContinuousAt z t)
set_option maxHeartbeats 1000000 in
theorem q9s {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1)
  (hQRH:q7f Θ) :
  ∃ C:ℝ,0< C/\∀ (q:ℕ) [NeZero q] (χ:DirichletCharacter ℂ q) (X:ℕ),2<=X->‖GoldbachProgression.twistedVonMangoldt χ X-GoldbachProgression.principalMainTerm χ X‖<=C*(X:ℝ)^(q11 Θ)*(q3 (2*(q:ℝ)*(X:ℝ)))^2:=by
 have hσ:=q58 hΘlo hΘhi;obtain ⟨Clog,hClog,hLD⟩:=qdo hΘlo hΘhi hQRH;let w:ℝ->ℝ:=fun t=>(1+|t|)^(-(21/20:ℝ))
 have hwInt:wl w:=by
  simpa only [w,vb] using
   integrable_one_add_norm (E:=ℝ) (r:=21/20) (by simp;norm_num)
 have hwPos:0<=∫ t:ℝ,w t:=p9 fun t=>by dsimp[w];positivity
 let A:ℝ:=Clog+2/(1 - Θ);have hA:0< A:=by dsimp[A];positivity
 let Dvert:ℝ:=(1/(2*v4))*(672*A*(1+∫ t:ℝ,w t));refine ⟨Dvert+2,by dsimp[Dvert];positivity,?_⟩
 intro q _ χ X hX;let x:ℝ:=(X:ℝ);let σL:ℝ:=q0a Θ;let h:ℝ:=x^σL;let K:=GoldbachSmoothing.kernel x h;let F:=Goldbach.regularizedL χ;let δ:=Goldbach.principalFlag χ;let G (z:ℂ):ℂ:=Goldbach.contourLog χ z*K z;have hx2:2<=x:=by dsimp[x];exact_mod_cast hX
 have hx0:0< x:=by linarith
 have hh0:0< h:=wx hx0 σL
 have hhx:h<=x:=by
  dsimp[h];simpa only [za] using qg (by linarith:(1:ℝ)<=x) hσ.2.2.le
 have hq1:(1:ℝ)<=(q:ℝ):=by exact_mod_cast cf.mpr (NeZero.ne q)
 have hL1:1<=q3 (2*(q:ℝ)*x):=by{
have hlog2:=ka (show (0:ℝ)<2 by norm_num)
norm_num at hlog2
have hlog4:(1:ℝ)<=q3 4:=by
 rw[show (4:ℝ)=2*2 by norm_num,dv (by norm_num) (by norm_num)]
 linarith
exact hlog4.trans (we (by norm_num) (by nlinarith))}
 have hLsq:q3 (2*(q:ℝ)*x)<=q3 (2*(q:ℝ)*x)^2:=by nlinarith [wm.trans hL1]
 have hFlag:‖δ‖<=1:=by by_cases hχ:χ=1 <;> simp[δ,Goldbach.principalFlag,hχ]
 have hClogLeft (t:ℝ) :‖Goldbach.contourLog χ ((σL:ℂ)+(t:ℂ)*I)‖<=A*q3 (2*(q:ℝ)*(2+|t|)):=by{
have hLogGe1:1<=q3 (2*(q:ℝ)*(2+|t|)):=Goldbach.logHeight_ge_one q t
have hSub:(1 - Θ)/2<=‖((σL:ℂ)+(t:ℂ)*I)-1‖:=by
 have hre:=ns (((σL:ℂ)+(t:ℂ)*I)-1);simp only[sub_re,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,dk,one_re] at hre;rw[abs_of_nonpos (by dsimp[σL,q0a];linarith)] at hre
 dsimp[σL,q0a] at hre ⊢;linarith
have hPole:‖δ/(((σL:ℂ)+(t:ℂ)*I)-1)‖<=2/(1 - Θ):=by{
rw[iz]
calc
 ‖δ‖/‖((σL:ℂ)+(t:ℂ)*I)-1‖<=1/((1 - Θ)/2):=
   div_le_div₀ wm hFlag (by linarith) hSub
 _ = 2/(1 - Θ):=by field_simp [sd.mpr hΘhi.ne']}
calc
 ‖-logDeriv F ((σL:ℂ)+(t:ℂ)*I)+δ/(((σL:ℂ)+(t:ℂ)*I)-1)‖
  <= ‖-logDeriv F ((σL:ℂ)+(t:ℂ)*I)‖+‖δ/(((σL:ℂ)+(t:ℂ)*I)-1)‖:=k9 _ _
 _ <=Clog*q3 (2*(q:ℝ)*(2+|t|))+(2/(1 - Θ))*q3 (2*(q:ℝ)*(2+|t|)):=by{
rw[af]
exact zb (hLD q χ σL t zo (by linarith))
  (hPole.trans (ny (by positivity) hLogGe1))}
 _ = A*q3 (2*(q:ℝ)*(2+|t|)):=by dsimp[A];ring}
 have hClogHoriz (u:ℝ) (hu:1<=|u|) (σ:ℝ) (hσmem:σ∈Icc σL 2) :‖Goldbach.contourLog χ ((σ:ℂ)+(u:ℂ)*I)‖<=A*q3 (2*(q:ℝ)*(2+|u|))^2:=by{
have hLogGe1:1<=q3 (2*(q:ℝ)*(2+|u|)):=Goldbach.logHeight_ge_one q u;have hLogSq:q3 (2*(q:ℝ)*(2+|u|))<=q3 (2*(q:ℝ)*(2+|u|))^2:=by nlinarith [wm.trans hLogGe1]
have hSub:1<=‖((σ:ℂ)+(u:ℂ)*I)-1‖:=by
 have him:=abs_im_le_norm (((σ:ℂ)+(u:ℂ)*I)-1);simp only[sub_im,add_im,ofReal_im,mul_I_im,ofReal_re,m7,one_im,sub_zero] at him;linarith
have hPole:‖δ/(((σ:ℂ)+(u:ℂ)*I)-1)‖<=2/(1 - Θ):=by{
rw[iz]
have h1:‖δ‖/‖((σ:ℂ)+(u:ℂ)*I)-1‖<=1:=
 (gm (by linarith)).mpr (hFlag.trans hSub)
have h2:(1:ℝ)<=2/(1 - Θ):=(lg (by linarith)).mpr (by linarith)
exact h1.trans h2}
calc
 ‖-logDeriv F ((σ:ℂ)+(u:ℂ)*I)+δ/(((σ:ℂ)+(u:ℂ)*I)-1)‖
  <= ‖-logDeriv F ((σ:ℂ)+(u:ℂ)*I)‖+‖δ/(((σ:ℂ)+(u:ℂ)*I)-1)‖:=k9 _ _
 _ <=Clog*q3 (2*(q:ℝ)*(2+|u|))+(2/(1 - Θ))*q3 (2*(q:ℝ)*(2+|u|)):=by{
rw[af]
exact zb (hLD q χ σ u hσmem.1 hσmem.2)
  (hPole.trans (ny (by positivity) hLogGe1))}
 _ = A*q3 (2*(q:ℝ)*(2+|u|)):=by dsimp[A];ring
 _ <=A*q3 (2*(q:ℝ)*(2+|u|))^2:=q5 hLogSq hA.le}
 let lo (n:ℕ):ℝ:=-((n:ℝ)+1);let up (n:ℕ):ℝ:=(n:ℝ)+1
 have hLoLim:Tendsto lo atTop atBot:=by
  simpa only [lo,Function.comp_def] using tendsto_neg_atTop_atBot.comp
   (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
 have hUpLim:Tendsto up atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds;let right (t:ℝ):ℂ:=(-logDeriv (DirichletCharacter.LFunction χ) (2+(t:ℂ)*I))*K (2+(t:ℂ)*I)
 have hRight (t:ℝ):G ((2:ℂ)+(t:ℂ)*I)=right t:=by{
let s:ℂ:=2+(t:ℂ)*I;have hsr:s.re=2:=by simp[s]
have hne:s≠1:=fun h1=>by rw[h1,one_re] at hsr;norm_num at hsr
have hLne:=DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne) (by rw[hsr];norm_num)
change (-logDeriv F s+δ/(s-1))*K s=(-logDeriv (DirichletCharacter.LFunction χ) s)*K s;rw[Goldbach.logDeriv_regularizedL_eq χ hne hLne];ring}
 have hRint:wl right:=GoldbachSmoothing.integrable_twist_vertical χ hx0 hh0;let Lbound:ℝ:=672*A*(1+∫ t:ℝ,w t)*x^(q11 Θ)*q3 (2*(q:ℝ)*x)^2
 have hLeftBound (n:ℕ):‖∫ t:ℝ in lo n..up n,G ((σL:ℂ)+(t:ℂ)*I)‖<=Lbound:=by{
let Cvert:ℝ:=672*A*x^(q11 Θ)*q3 (2*(q:ℝ)*x)^2;have hCvert:0<=Cvert:=by dsimp[Cvert];positivity
have hPowEq:x^σL*(x/h)^(1/10:ℝ)=x^(q11 Θ):=by
 have hxh:x/h=x^(1 - σL):=(by dsimp[h];rw[m9 hx0,za]);rw[hxh,<-z3 hx0.le,<-vh hx0,qnl];congr 1;dsimp[σL];ring
have hPoint (t:ℝ):‖G ((σL:ℂ)+(t:ℂ)*I)‖<=Cvert*w t:=by{
let u:ℝ:=1+|t|
have hu:0< u:=by dsimp[u];positivity
have h1:=(hClogLeft t).trans
 (q5 (qlh hx2 hq1 t) hA.le)
have h2:=qfi hx2 hh0 hhx (by linarith) hσ.2.2.le
 (by norm_num:(0:ℝ)<1/10) (by norm_num:(1/10:ℝ)<1) t
have huEq:u^(1/20:ℝ)*u^(-(1+(1/10:ℝ)))=w t:=(by dsimp[w,u];rw[<-vh hu];congr 1;norm_num);change ‖Goldbach.contourLog χ ((σL:ℂ)+(t:ℂ)*I)*K ((σL:ℂ)+(t:ℂ)*I)‖<=Cvert*w t;rw[vn]
calc
 _ <=(A*(21*q3 (2*(q:ℝ)*x)^2*u^(1/20:ℝ)))*(32*x^σL*(x/h)^(1/10:ℝ)*u^(-(1+(1/10:ℝ)))):=
   ql h1 h2 (v7 _) (by positivity)
 _ = 672*A*(x^σL*(x/h)^(1/10:ℝ))*q3 (2*(q:ℝ)*x)^2*
     (u^(1/20:ℝ)*u^(-(1+(1/10:ℝ)))):=by ring
 _ = Cvert*w t:=by rw[hPowEq,huEq]}
have hContG:Continuous (fun t:ℝ=>G ((σL:ℂ)+(t:ℂ)*I)):=by{
have hline:Continuous (fun t:ℝ=>(σL:ℂ)+(t:ℂ)*I):=continuous_const.add (continuous_ofReal.mul continuous_const);have hFcont:Continuous (fun t:ℝ=>Goldbach.contourLog χ ((σL:ℂ)+(t:ℂ)*I)):=qfu hΘlo hΘhi hQRH χ
have hKcont:Continuous (fun t:ℝ=>K ((σL:ℂ)+(t:ℂ)*I)):=continuous_iff_continuousAt.mpr fun t=>ContinuousAt.comp (g:=K) (f:=fun u:ℝ=>(σL:ℂ)+(u:ℂ)*I)
    (GoldbachSmoothing.kernel_analytic hx0 hh0 _ (by simp;linarith)).continuousAt
    hline.continuousAt
exact hFcont.mul hKcont}
have hIntG:wl (fun t:ℝ=>G ((σL:ℂ)+(t:ℂ)*I)):=(hwInt.const_mul Cvert).mono' hContG.aestronglyMeasurable (Eventually.of_forall hPoint)
calc
 ‖∫ t:ℝ in lo n..up n,G ((σL:ℂ)+(t:ℂ)*I)‖
  <= ∫ t in Ι (lo n) (up n),‖G ((σL:ℂ)+(t:ℂ)*I)‖:=xy
 _ <=∫ t:ℝ,‖G ((σL:ℂ)+(t:ℂ)*I)‖:=setIntegral_le_integral hIntG.norm (ae_of_all _ fun _=>v7 _)
 _ <=∫ t:ℝ,Cvert*w t:=integral_mono hIntG.norm (hwInt.const_mul Cvert) hPoint
 _ = Cvert*∫ t:ℝ,w t:=wf Cvert w
 _ <=Cvert*(1+∫ t:ℝ,w t):=q5 (by linarith) hCvert
 _ = Lbound:=by dsimp[Lbound,Cvert];ring}
 let horiz (u:ℝ):ℂ:=∫ σ:ℝ in σL..2,G ((σ:ℂ)+(u:ℂ)*I)
 have hHorizLo:Tendsto (fun n=>horiz (lo n)) atTop (𝓝 0):=
  Goldbach.tendsto_horizontal_kernel_integral_zero hx2 hh0 (by linarith) hq1 hA.le
   (Goldbach.contourLog χ) lo (tendsto_abs_atBot_atTop.comp hLoLim)
   (Eventually.of_forall fun n σ hσm=>hClogHoriz (lo n)
    (by dsimp[lo];rw[mi,vz (by positivity)];linarith [qf (α:=ℝ) n]) σ hσm)
 have hHorizUp:Tendsto (fun n=>horiz (up n)) atTop (𝓝 0):=
  Goldbach.tendsto_horizontal_kernel_integral_zero hx2 hh0 (by linarith) hq1 hA.le
   (Goldbach.contourLog χ) up (tendsto_abs_atTop_atTop.comp hUpLim)
   (Eventually.of_forall fun n σ hσm=>hClogHoriz (up n)
    (by dsimp[up];rw[vz (by positivity)];linarith [qf (α:=ℝ) n]) σ hσm)
 have hErrLim:Tendsto (fun n=>I*(horiz (lo n)-horiz (up n))) atTop (𝓝 0):=by simpa only [sub_zero,zk] using (tendsto_const_nhds:Tendsto (fun _ : ℕ=>I) atTop (𝓝 I)).mul (hHorizLo.sub hHorizUp)
 have hRect (n:ℕ):(∫ t:ℝ in lo n..up n,right t)=(∫ t:ℝ in lo n..up n,G ((σL:ℂ)+(t:ℂ)*I))+(2*v4) • (δ*K 1-0)+I*(horiz (lo n)-horiz (up n)):=by{
have hFana:AnalyticOnNhd ℂ F (Icc σL 2 ×ℂ Icc (lo n) (up n)):=(Goldbach.analytic_regularizedL χ).mono (subset_univ _)
have hKana:AnalyticOnNhd ℂ K (Icc σL 2 ×ℂ Icc (lo n) (up n)):=(GoldbachSmoothing.kernel_analytic hx0 hh0).mono fun z hz=>by
  have hre:σL<=z.re:=(mem_reProdIm.mp hz).1.1;change 0< z.re;linarith [hσ.1]
have hNoZeros:∀ z∈Icc σL 2 ×ℂ Icc (lo n) (up n),F z=0<->z∈(∅:Finset ℂ):=by
 intro z hz;simp only[Finset.notMem_empty,iff_false];intro hFz;have hzRe:σL<=z.re:=(mem_reProdIm.mp hz).1.1
 exact (te (hσ.2.1.trans_le hzRe))
  (q5l hQRH χ (by linarith) hFz)
have hr:=Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul F K ∅ δ
 hσ.2.2 (by norm_num:(1:ℝ)<2)
 (by dsimp[lo];linarith [qf (α:=ℝ) n])
 (by dsimp[up];linarith [qf (α:=ℝ) n])
 hFana hKana hNoZeros (by simp) (by simp) (Goldbach.regularizedL_ne_zero_at_one χ)
simp only[fc] at hr;have hr':=Goldbach.right_vertical_integral_of_rect hr;change (∫ t:ℝ in lo n..up n,G (((2:ℝ):ℂ)+(t:ℂ)*I))=_ at hr';have hIntEq:(∫ t:ℝ in lo n..up n,G (((2:ℝ):ℂ)+(t:ℂ)*I))=∫ t:ℝ in lo n..up n,right t:=by simp only[ofReal_ofNat,hRight]
rw[hIntEq] at hr';simpa only [Complex.real_smul,ofReal_mul,ofReal_ofNat,horiz,G,Goldbach.contourLog] using hr'}
 have hContour:=Goldbach.vertical_contour_error_le hRint hLoLim hUpLim hErrLim
  (Eventually.of_forall hRect) (Eventually.of_forall hLeftBound)
  (Eventually.of_forall fun _ : ℕ=>(by simp:‖(0:ℂ)‖<=0))
 rw[dk] at hContour;let Asum:ℂ:=∑' n,GoldbachSmoothing.twistedCoefficient χ n*GoldbachSmoothing.cutoff x h n;let Mterm:ℂ:=δ*K 1;let Ssum:ℂ:=GoldbachProgression.twistedVonMangoldt χ X;let Pterm:ℂ:=GoldbachProgression.principalMainTerm χ X
 have hAM:‖Asum-Mterm‖<=Dvert*x^(q11 Θ)*q3 (2*(q:ℝ)*x)^2:=by
  rw[show Asum=(1/(2*v4)) • ∫ t:ℝ,right t from GoldbachSmoothing.smoothed_twist_eq_vertical χ hx0 hh0];exact hContour.trans_eq (by dsimp[Dvert,Lbound];ring)
 have hPowGe:h<=x^(q11 Θ):=by{
dsimp[h]
exact qg (by linarith:(1:ℝ)<=x)
 (by rw[qnl];dsimp[σL];linarith)}
 have hSA:‖Ssum-Asum‖<=x^(q11 Θ)*q3 (2*(q:ℝ)*x)^2:=by{
have hSub:=GoldbachSmoothing.norm_cutoff_sub_sharp
 (GoldbachSmoothing.twistedCoefficient χ) X hh0 (w7 (by linarith:(1:ℝ)<=2*x))
 (fun n hn=>by
  by_cases hn0:n=0
  . simp[GoldbachSmoothing.twistedCoefficient,hn0];exact w7 (by linarith:(1:ℝ)<=2*x)
  . simp only[GoldbachSmoothing.twistedCoefficient,Pi.mul_apply,vn,ve,vb,vz yj];have h1:‖χ (n:ZMod q)‖<=1:=χ.norm_le_one _
    have h2:vonMangoldt n<=q3 (2*x):=n4.trans
      (we (by exact_mod_cast z6 hn0) (by linarith))
    exact (dx yj h1).trans h2)
rw[norm_sub_rev]
have hLogLe:q3 (2*x)<=q3 (2*(q:ℝ)*x)^2:=
 (we (by linarith) (by nlinarith)).trans hLsq
calc
 ‖Asum-Ssum‖<=h*q3 (2*x):=hSub
 _ <=x^(q11 Θ)*q3 (2*(q:ℝ)*x)^2:=
  ql hPowGe hLogLe (w7 (by linarith)) (by positivity)}
 have hMP:‖Mterm-Pterm‖<=x^(q11 Θ)*q3 (2*(q:ℝ)*x)^2:=by{
have hPeq:Pterm=δ*(x:ℂ):=by
 by_cases hχ:χ=1 <;> simp[Pterm,GoldbachProgression.principalMainTerm,δ,Goldbach.principalFlag,x,hχ]
have hKeq:K 1-(x:ℂ)=((h/2:ℝ):ℂ):=by simp only[K,GoldbachSmoothing.kernel_at_one hh0,Complex.ofReal_add,sk]
rw[show Mterm-Pterm=δ*(K 1-(x:ℂ)) by rw[hPeq];dsimp[Mterm];ring,
 hKeq,vn,ve,vb,vz (by positivity)]
calc
 ‖δ‖*(h/2)<=1*(h/2):=q7 hFlag (by positivity)
 _ <=h:=by linarith
 _ <=x^(q11 Θ):=hPowGe
 _ <=x^(q11 Θ)*q3 (2*(q:ℝ)*x)^2:=
  ny (by positivity) (hL1.trans hLsq)}
 calc
  ‖Ssum-Pterm‖<=‖Ssum-Asum‖+(‖Asum-Mterm‖+‖Mterm-Pterm‖):=(norm_sub_le_norm_sub_add_norm_sub Ssum Asum Pterm).trans
    (zb zo (norm_sub_le_norm_sub_add_norm_sub Asum Mterm Pterm))
  _ <=x^(q11 Θ)*q3 (2*(q:ℝ)*x)^2+(Dvert*x^(q11 Θ)*q3 (2*(q:ℝ)*x)^2+x^(q11 Θ)*q3 (2*(q:ℝ)*x)^2):=(zb hSA (zb hAM hMP))
  _ = (Dvert+2)*x^(q11 Θ)*q3 (2*(q:ℝ)*x)^2:=by ring
lemma qbb {Θ:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1)
  (h6:q7f Θ) :
  ∃ C:ℝ,0< C/\∀ q a X:ℕ,0< q->qy a q->2<=X->
   |(∑ k∈(qi (X+1)).filter (fun k=>k % q=a % q),ArithmeticFunction.vonMangoldt k)-(X:ℝ)/(Nat.totient q:ℝ)|<=C*(X:ℝ)^(q11 Θ)*(q3 (2*(q:ℝ)*(X:ℝ)))^2:=by
 obtain ⟨C,hC,z⟩:=q9s hΘlo hΘhi h6;refine ⟨C,hC,?_⟩;intro q a X hq ha hX
 haveI:NeZero q:=⟨t9 hq⟩
 have h0:IsUnit (a:ZMod q):=(ya a q).mpr ha;have h5:IsUnit ((a:ZMod q)⁻¹):=isUnit_of_dvd_one ⟨(a:ZMod q),(s9 _ h0).symm⟩;have h1:(0:ℝ)<(q.totient:ℝ):=by exact_mod_cast m6.mpr hq
 have h3:Fintype.card (DirichletCharacter ℂ q)=q.totient:=by simpa only [aq] using pc ℂ q
 let weight (χ:DirichletCharacter ℂ q):ℂ:=χ ((a:ZMod q)⁻¹);let i:ℝ:=∑ k∈(qi (X+1)).filter (fun k=>k % q=a % q),vonMangoldt k;let bound:ℝ:=C*(X:ℝ)^(q11 Θ)*(q3 (2*(q:ℝ)*(X:ℝ)))^2;have v:i=∑ k∈qi (X+1),vonMangoldt.residueClass (a:ZMod q) k:=by simp only[i,wb,vonMangoldt.residueClass,Set.indicator_apply,Set.mem_ofPred_eq,r5]
 have o:(i:ℂ)=(q.totient:ℂ)⁻¹*∑ χ:DirichletCharacter ℂ q,weight χ*GoldbachProgression.twistedVonMangoldt χ X:=by{
calc
 (i:ℂ)=∑ k∈qi (X+1),(vonMangoldt.residueClass (a:ZMod q) k:ℂ):=by
  change Complex.ofRealHom i=_;rw[v,map_sum];simp only[Complex.ofRealHom_eq_coe]
 _ = ∑ k∈qi (X+1),(q.totient:ℂ)⁻¹*∑ χ:DirichletCharacter ℂ q,weight χ*(χ (k:ZMod q)*(vonMangoldt k:ℂ)):=by
  apply q6 rfl;intro k _;simpa only [weight,w8] using vonMangoldt.residueClass_apply h0 k
 _ = _:=by
  rw[<-qd,qo];simp only[GoldbachProgression.twistedVonMangoldt,qd]}
 have h4:(∑ χ:DirichletCharacter ℂ q,weight χ*GoldbachProgression.principalMainTerm χ X)=(X:ℂ):=by{
rw[oe (1:DirichletCharacter ℂ q) (qe _)]
. simp[weight,GoldbachProgression.principalMainTerm,MulChar.one_apply h5]
. intro χ _ h7;simp[GoldbachProgression.principalMainTerm,h7]}
 have l:((i-(X:ℝ)/(q.totient:ℝ):ℝ):ℂ)=(q.totient:ℂ)⁻¹*∑ χ:DirichletCharacter ℂ q,weight χ*(GoldbachProgression.twistedVonMangoldt χ X-GoldbachProgression.principalMainTerm χ X):=by
  rw[i6,xz];simp only[yt,o,u7,ym,h4,l8]
 have h2:‖(q.totient:ℂ)⁻¹*∑ χ:DirichletCharacter ℂ q,weight χ*(GoldbachProgression.twistedVonMangoldt χ X-GoldbachProgression.principalMainTerm χ X)‖<=bound:=by{
rw[vn,norm_inv,bh,<-l8,vy h1]
calc
 ‖∑ χ:DirichletCharacter ℂ q,weight χ*(GoldbachProgression.twistedVonMangoldt χ X-GoldbachProgression.principalMainTerm χ X)‖
  <= ∑ χ:DirichletCharacter ℂ q,‖weight χ*(GoldbachProgression.twistedVonMangoldt χ X-GoldbachProgression.principalMainTerm χ X)‖:=zh _ _
 _ <=∑ _ : DirichletCharacter ℂ q,bound:=by
  refine qc fun χ _=>?_;rw[vn];exact (dx (v7 _) (χ.norm_le_one _)).trans (z q χ X hX)
 _ = bound*(q.totient:ℝ):=by simp only[qz,wj,h3,w4,wy]}
 change |i-(X:ℝ)/(q.totient:ℝ)|<=bound;rw[<-vb,<-ve,l];exact h2
def q3i (Z a:ℕ):Prop:=a≠0/\∀ p∈a.primeFactors,p<=Z
instance (Z a:ℕ):Decidable (q3i Z a):=by unfold q3i;infer_instance
def q25 (Z n:ℕ):ℂ:=if ∀ p∈n.primeFactors,Z< p then 1 else 0
private lemma qfn {p:ℕ} (l:vm p) (s:Finset ℕ) (f:ℕ->ℕ)
  (h:p ∣ ∏ q∈s,f q):∃ q∈s,p ∣ f q:=by
 induction s using z5 with
 | empty=>
  rw[na] at h;exact False.elim (l.not_dvd_one h)
 | insert a t ha ih=>
  rw[zm ha] at h
  rcases l.dvd_mul.mp h with h1 | h2
  . exact ⟨a,vo a t,h1⟩
  . obtain ⟨q,i,o⟩:=ih h2;exact ⟨q,qv i,o⟩
lemma qag (Z n:ℕ) :((μ n:ℤ):ℂ)*q25 Z n=∑ a∈n.divisors.filter (q3i Z),((μ (n/a):ℤ):ℂ):=by{
by_cases hn:n=0
. subst hn;simp[q25]
let S:=n.primeFactors.filter (fun p:ℕ=>p<=Z);let R:=n.primeFactors.filter (fun p:ℕ=>¬ (p<=Z));let s:ℕ:=∏ p∈S,p^(n.factorization p);let r:ℕ:=∏ p∈R,p^(n.factorization p)
have h3:s*r=n:=by{
have h1:=fs n.primeFactors (fun p:ℕ=>p<=Z)
  (fun p=>p^(n.factorization p))
have h2:(∏ p∈n.primeFactors,p^(n.factorization p))=n:=(by simpa[Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn);exact h1.trans h2}
have h0:s≠0:=fun h=>hn (by rw[<-h3,h,zn])
have k1:r≠0:=fun h=>hn (by rw[<-h3,h,zk])
have v:∀ p:ℕ,vm p->p ∣ s->p<=Z:=by
  intro p o hl;obtain ⟨q,hq,hj⟩:=qfn o S (fun q=>q^n.factorization q) hl;have l:=w5 (q4.mp hq).1;have h6:p=q:=(zz o l).mp (o.dvd_of_dvd_pow hj);rw[h6];exact (q4.mp hq).2
have i:∀ p:ℕ,vm p->p ∣ r->Z< p:=by
  intro p o h7;obtain ⟨q,hq,hj⟩:=qfn o R (fun q=>q^n.factorization q) h7;have l:=w5 (q4.mp hq).1;have h6:p=q:=(zz o l).mp (o.dvd_of_dvd_pow hj);rw[h6];exact n9.mp (q4.mp hq).2
have h9:qy s r:=by
  apply ce;intro p o hl h7;exact (te (i p o h7)) (v p o hl)
have he:n.divisors.filter (q3i Z)=s.divisors:=by{
ext a;rw[q4,ww,ww];constructor
. rintro ⟨⟨han,_⟩,ha0,haSmooth⟩;refine ⟨?_,h0⟩
  have h8:qy a r:=by
    apply ce;intro p o hpa h7;have hw:p<=Z:=haSmooth p (gu.mpr ⟨o,hpa,ha0⟩);exact (te (i p o h7)) hw
  rw[<-h3] at han;exact h8.dvd_of_dvd_mul_right han
. rintro ⟨has,_⟩
  have ha0:a≠0:=fun h=>h0 (nz.mp (h ▸ has));refine ⟨⟨has.trans (by rw[<-h3];exact v6 s r),hn⟩,ha0,?_⟩
  intro p o;have hpa:=bq o;exact v p (w5 o) (hpa.trans has)}
rw[he]
have hTerm (a:ℕ) (ha:a∈s.divisors) :((μ (n/a):ℤ):ℂ)=((μ (s/a):ℤ):ℂ)*((μ r:ℤ):ℂ):=by
  have has:a ∣ s:=(ww.mp ha).1;have ht:n/a=(s/a)*r:=(by rw[<-h3,(Nat.div_mul_right_comm has r).symm]);have hr:qy (s/a) r:=h9.coprime_dvd_left (k4 has);rw[ht,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hr,rc]
rw[q6 rfl hTerm,<-vj]
have h5:(∑ a∈s.divisors,((μ (s/a):ℤ):ℂ))=(((1:ArithmeticFunction ℤ) s:ℤ):ℂ):=by{
have ho:(∑ a∈s.divisors,μ (s/a))=∑ d∈s.divisors,μ d:=by{
refine cu (fun a _=>s/a) ?_ ?_ ?_ (fun _ _=>rfl)
. intro a ha;exact ww.mpr ⟨k4 (ww.mp ha).1,h0⟩
. intro a ha b hb j2;have has:=(ww.mp ha).1;have jb:=(ww.mp hb).1;have j1:=vd has;have ja:=vd jb
  have hy:0< s/a:=dy (g6 (z6 h0) has)
   (z6 (fun h=>h0 (nz.mp (h ▸ has))))
  exact oo hy
   (calc a*(s/a)=s:=j1
    _ = b*(s/b):=ja.symm
    _ = b*(s/a):=by rw[j2])
. intro d hd;have hu:=(ww.mp hd).1;refine ⟨s/d,ww.mpr ⟨k4 hu,h0⟩,?_⟩;exact Nat.div_div_self hu h0}
have hi:(∑ d∈s.divisors,μ d)=(1:ArithmeticFunction ℤ) s:=(by rw[<-coe_mul_zeta_apply (f:=μ),moebius_mul_coe_zeta]);rw[<-jf,ho,hi]}
rw[h5]
by_cases hg:s=1
. have j0:r=n:=by rw[<-h3,hg,zf]
  have hf:∀ p∈n.primeFactors,Z< p:=by
    intro p o;exact i p (w5 o) (j0.symm ▸ bq o)
  rw[hg,j0,q25,v8 hf,ArithmeticFunction.one_apply];simp
. have z:¬ ∀ p∈n.primeFactors,Z< p:=by
    intro hm
    have h4:S=∅:=by{
ext p;simp only[S,q4,Finset.notMem_empty,iff_false,not_and];intro o;exact n9.mpr (hm p o)}
    apply hg;simp[s,h4]
  rw[q25,qu z,ArithmeticFunction.one_apply,qu hg];simp}
private lemma qo1 (P:Finset ℕ) (hP:∀ p∈P,vm p)
  (N:ℕ) {i:ℝ} (z:0< i) :
  (∑ a∈(q9 1 N).filter (fun a=>a.primeFactors⊆P),(a:ℝ)^(-i))<=∏ p∈P,(1-(p:ℝ)^(-i))⁻¹:=by
 induction P using z5 with
 | empty=>
  simp only[na]
  have hf:(q9 1 N).filter (fun a=>a.primeFactors⊆∅)⊆{1}:=by{
intro a o;rw[q4,qk] at o;rw[zl];have hm:a.primeFactors=∅:=Finset.subset_empty.mp o.2;by_contra ha1;obtain ⟨p,hp,hu⟩:=Nat.exists_prime_and_dvd ha1;have h5:p∈a.primeFactors:=gu.mpr ⟨hp,hu,by omega⟩
rw[hm] at h5;exact Finset.notMem_empty p h5}
  calc
   (∑ a∈(q9 1 N).filter (fun a=>a.primeFactors⊆∅),(a:ℝ)^(-i))
    <= ∑ a∈({1}:Finset ℕ),(a:ℝ)^(-i):=
     wu hf fun _ _ _=>by positivity
   _ = 1:=by simp[Real.one_rpow]
 | insert p S hpNot ih=>
  have l:vm p:=hP p (vo p S);have hS:∀ q∈S,vm q:=fun q hq=>hP q (qv hq);have hr:=ih hS;rw[zm hpNot];let A:=(q9 1 N).filter (fun a=>a.primeFactors⊆insert p S);let B:=(q9 1 N).filter (fun b=>b.primeFactors⊆S);let g:ℕ->ℕ × ℕ:=fun a=>(a.factorization p,a/p^(a.factorization p))
  have h0:∀ a∈A,g a∈(qi (N+1)) ×ˢ B:=by{
intro a o;rw[q4,qk] at o;rw[v9,vv,q4,qk];have h4:p^(a.factorization p) ∣ a:=Nat.ordProj_dvd a p;have hn:p^(a.factorization p)<=a:=g6 o.1.1 h4;have hz:a.factorization p<2^(a.factorization p):=Nat.lt_two_pow_self;have j0:2^(a.factorization p)<=p^(a.factorization p):=p5 l.two_le _;have h7:1<=a/p^(a.factorization p):=dy hn (n8 l.pos _);have hj:a/p^(a.factorization p)<=N:=(fp a _).trans o.1.2;have v:¬ p ∣ (a/p^(a.factorization p)):=Nat.not_dvd_ordCompl l (by omega)
have hl:(a/p^(a.factorization p)).primeFactors⊆S:=by{
intro q hq;have hd:q ∣ a:=(bq hq).trans (k4 h4)
have he:q∈a.primeFactors:=
 gu.mpr ⟨w5 hq,hd,by omega⟩
rcases wz.mp (o.2 he) with rfl | hqS
. exact False.elim (v (bq hq))
. exact hqS}
exact ⟨by dsimp[g];omega,⟨h7,hj⟩,hl⟩}
  have h8:ko g A:=by
   intro a o b hb hi;have h1:a.factorization p=b.factorization p:=qt Prod.fst hi;have h2:a/p^(a.factorization p)=b/p^(b.factorization p):=qt Prod.snd hi;rw[<-vd (Nat.ordProj_dvd a p),<-vd (Nat.ordProj_dvd b p),h2,h1]
  have h9:∀ a∈A,(a:ℝ)^(-i)=((p:ℝ)^(-i))^(g a).1*((g a).2:ℝ)^(-i):=by{
intro a o;have hg:a=p^(g a).1*(g a).2:=(vd (Nat.ordProj_dvd a p)).symm
conv_lhs=>rw[hg]
rw[zj,Real.mul_rpow (by positivity) (by positivity),kj,
 ← qq,<-z3 (qf p),wy ((g a).1:ℝ),
 z3 (qf p),qq]}
  have h6:(∑ k∈qi (N+1),((p:ℝ)^(-i))^k)<=(1-(p:ℝ)^(-i))⁻¹:=by
   have ht:(1:ℝ)<(p:ℝ):=(by exact_mod_cast l.one_lt);let r:ℝ:=(p:ℝ)^(-i);have hv:0<=r:=(by dsimp[r];positivity);have h3:r<1:=bt ht (rg.mpr z);rw[geom_sum_eq h3.ne];have ho:(r^(N+1)-1)/(r-1)=(1-r^(N+1))/(1-r):=(by field_simp [sd.mpr h3.ne',sd.mpr h3.ne];ring);rw[ho,<-de];exact qm (by linarith [gj hv (N+1)]) (ao.mpr h3).le
  let F:ℕ × ℕ->ℝ:=fun x=>((p:ℝ)^(-i))^x.1*(x.2:ℝ)^(-i)
  calc
   (∑ a∈A,(a:ℝ)^(-i))
    = ∑ a∈A,F (g a):=q6 rfl h9
   _ = ∑ x∈A.image g,F x:=(ba (f:=F) (fun a o b hb h=>h8 o hb h)).symm
   _ <=∑ x∈(qi (N+1)) ×ˢ B,F x:=wu
      (fun x hx=>by obtain ⟨a,o,rfl⟩:=vl.mp hx;exact h0 a o)
      (fun _ _ _=>by dsimp[F];positivity)
   _ = (∑ k∈qi (N+1),((p:ℝ)^(-i))^k)*(∑ b∈B,(b:ℝ)^(-i)):=by{
rw[y4,vj];refine q6 rfl fun k _=>?_;simpa only [F] using (qd B (fun b=>(b:ℝ)^(-i)) (((p:ℝ)^(-i))^k)).symm}
   _ <=(1-(p:ℝ)^(-i))⁻¹*∏ q∈S,(1-(q:ℝ)^(-i))⁻¹:=
     ql h6 hr (qw fun _ _=>by positivity)
      (fl.mpr (pn.mpr (bt
       (by exact_mod_cast l.one_lt) (rg.mpr z)).le))
lemma qiz {Z T N:ℕ} (hZ:8<=Z) (hT:1<=T) :(∑ a∈(q8 T N).filter (q3i Z),(1/(a:ℝ)))<=64*qb 6*(Z:ℝ)^6*(T:ℝ)^(-(1/q3 (Z:ℝ))):=by{
have hr:(0:ℝ)<(Z:ℝ):=by exact_mod_cast (by omega:0< Z)
have ja:(8:ℝ)<=(Z:ℝ):=by exact_mod_cast hZ
have j1:2< q3 (Z:ℝ):=by{
have kd:qb 1<2.72:=by linarith [bn]
have jb:qb 2<8:=by
 rw[show (2:ℝ)=1+1 by norm_num,bx]
 nlinarith [z1 1]
have h1:2< q3 8:=by
 rw[<-cm 2];exact lq (z1 2) jb
exact h1.trans_le (we (by norm_num) ja)}
have v:0< q3 (Z:ℝ):=by linarith
let l:ℝ:=1/q3 (Z:ℝ);let i:ℝ:=1-l;have hd:0< l:=px.mpr v;have hn:l<1/2:=(ma v).mpr (by linarith)
have ht:1/2< i:=by dsimp[i];linarith
have h0:0< i:=by linarith
have h4:(0:ℝ)<(T:ℝ):=by exact_mod_cast hT
have hb :(∑ a∈(q8 T N).filter (q3i Z),(1/(a:ℝ)))<=(T:ℝ)^(-l)*∑ a∈(q9 1 N).filter (q3i Z),(a:ℝ)^(-i):=by{
rw[qd]
have h5:(q8 T N).filter (q3i Z)⊆(q9 1 N).filter (q3i Z):=by
 intro a ha;rw[q4,qr] at ha;rw[q4,qk];exact ⟨⟨by omega,ha.1.2⟩,ha.2⟩
refine (qc fun a ha=>?_).trans
 (wu h5 fun a _ _=>by positivity)
have hm:(T:ℝ)<(a:ℝ):=by exact_mod_cast (qr.mp (q4.mp ha).1).1
have h8:(0:ℝ)<(a:ℝ):=h4.trans hm;have h1:(1:ℝ)<=((a:ℝ)/(T:ℝ))^l:=y9 ((lg h4).mpr hm.le) hd.le
calc
 1/(a:ℝ)=1*(a:ℝ)^(-1:ℝ):=by rw[zf,ke,de]
 _ <=((a:ℝ)/(T:ℝ))^l*(a:ℝ)^(-1:ℝ):=q7 h1 (vg h8.le _)
 _ = (T:ℝ)^(-l)*(a:ℝ)^(-i):=by
   rw[Real.div_rpow h8.le h4.le,z7,<-z8 h4.le];rw[wy ((a:ℝ)^l),w8,<-vh h8];congr 2;dsimp[i];ring}
let P:Finset ℕ:=(q9 1 Z).filter vm
have h7 :(∑ a∈(q9 1 N).filter (q3i Z),(a:ℝ)^(-i))<=∏ p∈P,(1-(p:ℝ)^(-i))⁻¹:=by{
have hi:(q9 1 N).filter (q3i Z)=(q9 1 N).filter (fun a=>a.primeFactors⊆P):=by
 ext a;simp only[q4,qk,q3i,P];constructor
 . rintro ⟨⟨ha1,haN⟩,_,hsm⟩;refine ⟨⟨ha1,haN⟩,fun p hp=>?_⟩;have o:=w5 hp;exact q4.mpr ⟨qk.mpr ⟨o.one_lt.le,hsm p hp⟩,o⟩
 . rintro ⟨⟨ha1,haN⟩,hsub⟩;refine ⟨⟨ha1,haN⟩,by omega,fun p hp=>(qk.mp (q4.mp (hsub hp)).1).2⟩
rw[hi];exact qo1 P (fun p hp=>(q4.mp hp).2) N h0}
let Psmall:=P.filter (fun p:ℕ=>p<=6);let Plarge:=P.filter (fun p:ℕ=>¬ (p<=6));have h9:(∏ p∈P,(1-(p:ℝ)^(-i))⁻¹)=(∏ p∈Psmall,(1-(p:ℝ)^(-i))⁻¹)*(∏ p∈Plarge,(1-(p:ℝ)^(-i))⁻¹):=(fs P (fun p:ℕ=>p<=6) _).symm
have hg:(2:ℝ)^(-(1/2:ℝ))<=3/4:=by
 have jt:((2:ℝ)^(-(1/2:ℝ)))^2<=(3/4:ℝ)^2:=by
  rw[<-qq,<-z3 (by norm_num)]
  norm_num [ke]
 exact (sq_le_sq₀ (by positivity) (by norm_num)).mp jt
have h3:(∏ p∈Psmall,(1-(p:ℝ)^(-i))⁻¹)<=64:=by{
have h5:Psmall⊆({2,3,5}:Finset ℕ):=by{
intro p hp;have hu:=(q4.mp hp).1;have u1:=(q4.mp hp).2;have o:=(q4.mp hu).2;have hy:=o.two_le;simp only[wz,zl]
interval_cases p
. left;rfl
. right;left;rfl
. exfalso;exact (by decide:¬ vm 4) o
. right;right;rfl
. exfalso;exact (by decide:¬ vm 6) o}
have ho:Psmall.card<=3:=(wk h5).trans (by decide)
have h6:∀ p∈Psmall,(1-(p:ℝ)^(-i))⁻¹<=4:=by{
intro p hp;have o:=(q4.mp (q4.mp hp).1).2;have hy:(2:ℝ)<=(p:ℝ):=(by exact_mod_cast o.two_le)
have hz:(p:ℝ)^(-i)<=3/4:=by{
calc
 (p:ℝ)^(-i)<=(p:ℝ)^(-(1/2:ℝ)):=
  qg (by linarith) (by linarith)
 _ <=(2:ℝ)^(-(1/2:ℝ)):=by
  rw[z8 (by positivity),z8 (by norm_num)]
  exact inv_anti₀ (by positivity) (z2 (by norm_num) hy (by norm_num))
 _ <=3/4:=hg}
rw[l9 (by linarith) (by norm_num)]
linarith}
calc
 (∏ p∈Psmall,(1-(p:ℝ)^(-i))⁻¹)<=∏ _p∈Psmall,(4:ℝ):=by
  refine f0 (fun p hp=>?_) h6;have he:(1:ℝ)<(p:ℝ):=(by exact_mod_cast (q4.mp (q4.mp hp).1).2.one_lt);exact fl.mpr (pn.mpr (bt he (rg.mpr h0)).le)
 _ = (4:ℝ)^Psmall.card:=zr (4:ℝ)
 _ <=(4:ℝ)^(3:ℕ):=gg (by norm_num) ho
 _ = 64:=by norm_num}
have h2:(∏ p∈Plarge,(1-(p:ℝ)^(-i))⁻¹)<=qb 6*(Z:ℝ)^6:=by{
have h6:∀ p∈Plarge,(1-(p:ℝ)^(-i))⁻¹<=qb (6/(p:ℝ)):=by{
intro p hp;have hu:=(q4.mp hp).1;have ji:6< p:=n9.mp (q4.mp hp).2;have u2:(7:ℝ)<=(p:ℝ):=by exact_mod_cast (by omega:7<=p)
have js:(p:ℝ)<=(Z:ℝ):=(by exact_mod_cast (qk.mp (q4.mp hu).1).2);have z:(0:ℝ)<(p:ℝ):=(by linarith)
have hf:(p:ℝ)^l<=3:=by
 rw[gv z]
 have h1:q3 (p:ℝ)*l<=1:=by
  dsimp[l];rw[pw,gm v];exact we z js
 exact (w9.mpr h1).trans (by linarith [bn])
have hz:(p:ℝ)^(-i)<=3/(p:ℝ):=by
 have hl:(p:ℝ)^(-i)=(p:ℝ)^l/(p:ℝ):=by
  dsimp[i];rw[show -(1-l)=l-1 by ring,m9 z,za]
 rw[hl];exact qm hf z.le
have j0:(p:ℝ)^(-i)<=1/2:=hz.trans (by
 rw[gs z (by norm_num)];linarith)
have hj:(1-(p:ℝ)^(-i))⁻¹<=1+2*(p:ℝ)^(-i):=by
 rw[<-de,vy (by linarith)]
 nlinarith [vg z.le (-i)]
have k0:2*(p:ℝ)^(-i)<=6/(p:ℝ):=by
 calc
  2*(p:ℝ)^(-i)<=2*(3/(p:ℝ)):=by linarith
  _ = 6/(p:ℝ):=by ring
calc
 (1-(p:ℝ)^(-i))⁻¹<=1+2*(p:ℝ)^(-i):=hj
 _ <=1+6/(p:ℝ):=by linarith
 _ <=qb (6/(p:ℝ)):=by linarith [dg (6/(p:ℝ))]}
have hq:(∑ p∈Plarge,(6/(p:ℝ)))<=6*(1+q3 (Z:ℝ)):=by{
have h5:Plarge⊆q9 1 Z:=(zp _ _).trans (zp _ _);have hH:=harmonic_le_one_add_log Z;rw[harmonic_eq_sum_Icc] at hH;push_cast at hH
calc
 (∑ p∈Plarge,(6/(p:ℝ)))=6*∑ p∈Plarge,(p:ℝ)⁻¹:=by simp_rw[z7,qd]
 _ <=6*∑ n∈q9 1 Z,(n:ℝ)⁻¹:=q5
   (wu h5 fun _ _ _=>by positivity) (by norm_num)
 _ <=6*(1+q3 (Z:ℝ)):=q5 hH (by norm_num)}
calc
 (∏ p∈Plarge,(1-(p:ℝ)^(-i))⁻¹)<=∏ p∈Plarge,qb (6/(p:ℝ)):=by
  refine f0 (fun p hp=>?_) h6;have he:(1:ℝ)<(p:ℝ):=(by exact_mod_cast (q4.mp (q4.mp hp).1).2.one_lt);exact fl.mpr (pn.mpr (bt he (rg.mpr h0)).le)
 _ = qb (∑ p∈Plarge,(6/(p:ℝ))):=(jh Plarge _).symm
 _ <=qb (6*(1+q3 (Z:ℝ))):=w9.mpr hq
 _ = qb 6*(Z:ℝ)^6:=by
  rw[sb,wh,bx,show 6*q3 (Z:ℝ)=((6:ℕ):ℝ)*q3 (Z:ℝ) by norm_num,
   ← bf,cl (n8 hr 6)]}
calc
 (∑ a∈(q8 T N).filter (q3i Z),(1/(a:ℝ)))
  <= (T:ℝ)^(-l)*(∏ p∈P,(1-(p:ℝ)^(-i))⁻¹):=
   hb.trans (q5 h7 (by positivity))
 _ = (T:ℝ)^(-l)*((∏ p∈Psmall,(1-(p:ℝ)^(-i))⁻¹)*
    (∏ p∈Plarge,(1-(p:ℝ)^(-i))⁻¹)):=by rw[h9]
 _ <=(T:ℝ)^(-l)*(64*(qb 6*(Z:ℝ)^6)):=q5
    (ql h3 h2 (zt fun p hp=>by
      have he:(1:ℝ)<(p:ℝ):=by exact_mod_cast (q4.mp (q4.mp hp).1).2.one_lt
      exact fl.mpr (pn.mpr (bt he (rg.mpr h0)).le))
     (by norm_num)) (by positivity)
 _ = 64*qb 6*(Z:ℝ)^6*(T:ℝ)^(-(1/q3 (Z:ℝ))):=by dsimp[l];ring}
lemma qdp {Θ eps:ℝ} (hΘlo:1/2<=Θ) (hΘhi:Θ<1)
  (hr:q7f Θ) (hv:0< eps) :
  ∃ C:ℝ,1<=C/\∀ (q H X Z T:ℕ) [NeZero q] [NeZero H],1<=X->8<=Z->1<=T->T<=X->∀ (χ:DirichletCharacter ℂ q) (t0:ℝ),‖∑ n∈q9 1 X,χ (n:ZMod q)*(if n.Coprime H then (1:ℂ) else 0)*((μ n:ℤ):ℂ)*q25 Z n*(n:ℂ)^((t0:ℂ)*I)‖<=C*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(T:ℝ)*(X:ℝ)^(q0a Θ+eps)+64*qb 6*(X:ℝ)*(Z:ℝ)^6*(T:ℝ)^(-(1/q3 (Z:ℝ))):=by
 obtain ⟨C,hC,ho⟩:=q9r hΘlo hΘhi hr hv;refine ⟨C,hC,?_⟩;intro q H X Z T _ _ hX hZ hT hTX χ t0;let f (n:ℕ):ℂ:=χ (n:ZMod q)*(if n.Coprime H then (1:ℂ) else 0)*(n:ℂ)^((t0:ℂ)*I)
 have hfMul (a m:ℕ) (ha:a≠0) (hm:m≠0):f (a*m)=f a*f m:=by{
dsimp[f];have hg:χ ((a*m:ℕ):ZMod q)=χ (a:ZMod q)*χ (m:ZMod q):=by rw[zj,dd]
have hu:(if (a*m).Coprime H then (1:ℂ) else 0)=(if a.Coprime H then (1:ℂ) else 0)*(if m.Coprime H then (1:ℂ) else 0):=by
  split_ifs <;> simp_all [pp]
have hy:((a*m:ℕ):ℂ)^((t0:ℂ)*I)=(a:ℂ)^((t0:ℂ)*I)*(m:ℂ)^((t0:ℂ)*I):=by rw[zj,<-yt,<-yt,n5 (qf a) (qf m),yt,yt]
rw[hg,hu,hy];ring}
 have hfNorm (n:ℕ) (hn:n≠0):‖f n‖<=1:=by{
dsimp[f];rw[vn,vn];have v:‖χ (n:ZMod q)‖<=1:=χ.norm_le_one _;have z:‖(if n.Coprime H then (1:ℂ) else 0)‖<=1:=by split_ifs <;> simp
have h3:‖(n:ℂ)^((t0:ℂ)*I)‖=1:=by
  rw[yg (z6 hn)];simp[cj]
rw[h3,wh];exact (ql v z (v7 _) wm).trans_eq (wh 1)}
 have he :(∑ n∈q9 1 X,χ (n:ZMod q)*(if n.Coprime H then (1:ℂ) else 0)*((μ n:ℤ):ℂ)*q25 Z n*(n:ℂ)^((t0:ℂ)*I))=∑ a∈(q9 1 X).filter (q3i Z),f a*∑ m∈q9 1 (X/a),f m*((μ m:ℤ):ℂ):=by{
have v :(∑ n∈q9 1 X,χ (n:ZMod q)*(if n.Coprime H then (1:ℂ) else 0)*((μ n:ℤ):ℂ)*q25 Z n*(n:ℂ)^((t0:ℂ)*I))=∑ n∈q9 1 X,∑ a∈n.divisors.filter (q3i Z),f n*((μ (n/a):ℤ):ℂ):=by{
refine q6 rfl fun n _=>?_;have hz:=qag Z n
calc
  χ (n:ZMod q)*(if n.Coprime H then (1:ℂ) else 0)*((μ n:ℤ):ℂ)*q25 Z n*(n:ℂ)^((t0:ℂ)*I)
   = f n*(((μ n:ℤ):ℂ)*q25 Z n):=by dsimp[f];ring
  _ = f n*∑ a∈n.divisors.filter (q3i Z),((μ (n/a):ℤ):ℂ):=by rw[hz]
  _ = ∑ a∈n.divisors.filter (q3i Z),f n*((μ (n/a):ℤ):ℂ):=qd _ _ _}
rw[v]
have h5 :(∑ n∈q9 1 X,∑ a∈n.divisors.filter (q3i Z),f n*((μ (n/a):ℤ):ℂ))=∑ a∈(q9 1 X).filter (q3i Z),∑ m∈q9 1 (X/a),f (a*m)*((μ m:ℤ):ℂ):=by{
rw[rx,rx]
refine cu
  (fun p _=>(⟨p.2,p.1/p.2⟩:Σ _ : ℕ,ℕ)) ?_ ?_ ?_ ?_
. intro ⟨n,a⟩ hp
  rw[d8,qk,q4,ww] at hp;dsimp only at hp;rw[d8,q4,qk,qk];dsimp only;have i:0< a:=z6 hp.2.2.1;have ht:a<=n:=g6 (by omega) hp.2.1.1
  refine ⟨⟨⟨i,ht.trans hp.1.2⟩,hp.2.2⟩,⟨dy ht i,du hp.1.2⟩⟩
. intro ⟨n1,a1⟩ v ⟨n2,a2⟩ z heq;rw[d8,q4,ww] at v z;dsimp only at v z heq;have h9:a1=a2:=qt Sigma.fst heq
  have hl:n1/a1=n2/a2:=by
   have:=qt Sigma.snd heq;simpa using this
  have hj:n1=n2:=(by rw[<-vd v.2.1.1,<-vd z.2.1.1,hl,h9]);exact Sigma.ext hj (heq_of_eq h9)
. intro ⟨a,m⟩ hq;rw[d8,q4,qk,qk] at hq;dsimp only at hq
  have ja:a*m<=X:=by
   rw[wy];exact (rq hq.1.1.1).mp hq.2.2
  have h8:1<=a*m:=yf hq.1.1.1 hq.2.1;refine ⟨⟨a*m,a⟩,?_,?_⟩
  . rw[d8,qk,q4,ww];dsimp only;exact ⟨⟨h8,ja⟩,⟨v6 a m,by omega⟩,hq.1.2⟩
  . exact Sigma.ext rfl (heq_of_eq (fd m hq.1.1.1))
. intro ⟨n,a⟩ hp;rw[d8,q4,ww] at hp;dsimp only at hp ⊢;rw[vd hp.2.1.1]}
rw[h5];refine q6 rfl fun a ha=>?_;rw[qd];refine q6 rfl fun m hm=>?_;have j0:a≠0:=(q4.mp ha).2.1;have hi:m≠0:=by have:=(qk.mp hm).1;omega
rw[hfMul a m j0 hi,w8]}
 rw[he]
 have hd:Disjoint ((q9 1 T).filter (q3i Z)) ((q8 T X).filter (q3i Z)):=by
  rw[wr];intro a v z;have hw:=(qk.mp (q4.mp v).1).2;have k0:=(qr.mp (q4.mp z).1).1;omega
 have h6:(q9 1 X).filter (q3i Z)=(q9 1 T).filter (q3i Z)∪(q8 T X).filter (q3i Z):=by{
ext a;simp only[bp,q4,qk,qr];constructor
. rintro ⟨⟨v,z⟩,hs⟩
  by_cases hw:a<=T
  . left;exact ⟨⟨v,hw⟩,hs⟩
  . right;exact ⟨⟨by omega,z⟩,hs⟩
. rintro (⟨⟨v,z⟩,hs⟩ | ⟨⟨v,z⟩,hs⟩)
  . exact ⟨⟨v,z.trans hTX⟩,hs⟩
  . exact ⟨⟨by omega,z⟩,hs⟩}
 rw[h6,x7 hd];refine (k9 _ _).trans (zb ?_ ?_)
 ·
  calc
    ‖∑ a∈(q9 1 T).filter (q3i Z),f a*∑ m∈q9 1 (X/a),f m*((μ m:ℤ):ℂ)‖
      <= ∑ a∈(q9 1 T).filter (q3i Z),‖f a*∑ m∈q9 1 (X/a),f m*((μ m:ℤ):ℂ)‖:=zh _ _
    _ <=∑ _a∈(q9 1 T).filter (q3i Z),C*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(X:ℝ)^(q0a Θ+eps):=by{
refine qc fun a ha=>?_;have j1:1<=a:=(qk.mp (q4.mp ha).1).1;have j2:a<=T:=(qk.mp (q4.mp ha).1).2;have h7:1<=X/a:=dy (j2.trans hTX) j1;have hf:((X/a:ℕ):ℝ)<=(X:ℝ):=(by exact_mod_cast fp X a)
have h0:(∑ m∈q9 1 (X/a),f m*((μ m:ℤ):ℂ))=∑ m∈q9 1 (X/a),χ (m:ZMod q)*(if m.Coprime H then (1:ℂ) else 0)*((μ m:ℤ):ℂ)*(m:ℂ)^((t0:ℂ)*I):=by
 refine q6 rfl fun m _=>by dsimp[f];ring
rw[vn,h0]
calc
 ‖f a‖*‖∑ m∈q9 1 (X/a),χ (m:ZMod q)*(if m.Coprime H then (1:ℂ) else 0)*((μ m:ℤ):ℂ)*(m:ℂ)^((t0:ℂ)*I)‖
  <= 1*(C*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*((X/a:ℕ):ℝ)^(q0a Θ+eps)):=
   ql (hfNorm a (by omega)) (ho q H (X/a) h7 χ t0) (v7 _) wm
 _ <=C*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(X:ℝ)^(q0a Θ+eps):=by{
rw[zf];refine q5 ?_ (by positivity)
exact z2 (qf _) hf
 (by linarith [(q58 hΘlo hΘhi).1])}}
    _ = (((q9 1 T).filter (q3i Z)).card:ℝ)*(C*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(X:ℝ)^(q0a Θ+eps)):=by simp only[qz,w4]
    _ <=(T:ℝ)*(C*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(X:ℝ)^(q0a Θ+eps)):=by{
have hb:((q9 1 T).filter (q3i Z)).card<=T:=
 (ef _ _).trans (by simp[m3])
exact q7 (by exact_mod_cast hb) (by positivity)}
    _ = C*((q:ℝ)*(H:ℝ)*(2+|t0|))^eps*(T:ℝ)*(X:ℝ)^(q0a Θ+eps):=by ring
 ·
  have o :‖∑ a∈(q8 T X).filter (q3i Z),f a*∑ m∈q9 1 (X/a),f m*((μ m:ℤ):ℂ)‖<=(X:ℝ)*∑ a∈(q8 T X).filter (q3i Z),(1/(a:ℝ)):=by{
rw[qd];refine (zh _ _).trans (qc fun a ha=>?_);have ji:T< a:=(qr.mp (q4.mp ha).1).1;have i:(0:ℝ)<(a:ℝ):=by exact_mod_cast (by omega:0< a)
have l:‖∑ m∈q9 1 (X/a),f m*((μ m:ℤ):ℂ)‖<=((X/a:ℕ):ℝ):=by{
calc
 ‖∑ m∈q9 1 (X/a),f m*((μ m:ℤ):ℂ)‖
  <= ∑ m∈q9 1 (X/a),‖f m*((μ m:ℤ):ℂ)‖:=zh _ _
 _ <=∑ _m∈q9 1 (X/a),(1:ℝ):=by
   refine qc fun m hm=>?_;have hi:m≠0:=(by have:=(qk.mp hm).1;omega);rw[vn];have jb:‖((μ m:ℤ):ℂ)‖<=1:=(by rw[tn];exact_mod_cast (yh (n:=m)));exact (ql (hfNorm m hi) jb (v7 _) wm).trans_eq (wh 1)
 _ = ((X/a:ℕ):ℝ):=by simp[m3]}
have h4:((X/a:ℕ):ℝ)<=(X:ℝ)*(1/(a:ℝ)):=by
  rw[pw,wd i];exact_mod_cast fq X a
rw[vn]
exact (dx (v7 _) (hfNorm a (by omega))).trans
  (l.trans h4)}
  calc
    ‖∑ a∈(q8 T X).filter (q3i Z),f a*∑ m∈q9 1 (X/a),f m*((μ m:ℤ):ℂ)‖
      <= (X:ℝ)*∑ a∈(q8 T X).filter (q3i Z),(1/(a:ℝ)):=o
    _ <=(X:ℝ)*(64*qb 6*(Z:ℝ)^6*(T:ℝ)^(-(1/q3 (Z:ℝ)))):=q5 (qiz hZ hT) (qf X)
    _ = 64*qb 6*(X:ℝ)*(Z:ℝ)^6*(T:ℝ)^(-(1/q3 (Z:ℝ))):=by ring
end
end GoldbachQuasiRh

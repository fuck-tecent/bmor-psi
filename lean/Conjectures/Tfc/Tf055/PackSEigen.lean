import Mathlib
import Conjectures.Tfc.Tf079Part01
import Conjectures.Tfc.Tf046SmoothTests.Centered
import Conjectures.Tfc.Tf015
import Conjectures.Tfc.SharedTwoMomentCrossing
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation

-- Conjectures.Tfc.Tf055.Radial
section UnitConjecturesTfcTf055Radial
-- Adapted from Goldbach Proofs Tf011SmoothTests (Apache-2.0), radial spectral part.
-- Uses kamyururi's TF079 planar and angular lemmas, TF015 profiles and TF046 estimates,
-- and the two-moment argument of seancorliss39-maker.
-- New steps include the volume shift, strict row bounds and continuation of the second mode.
noncomputable section
open MeasureTheory TfcTf000 Filter Set Topology
namespace N55
open TF079Planar renaming Vals → Vs, dualForm → DF
abbrev R:=ℝ
alias mL:=mul_le_mul_of_nonneg_left
alias mR:=mul_le_mul_of_nonneg_right
alias tL:=mul_lt_mul_of_pos_left
alias tR:=mul_lt_mul_of_pos_right
alias mP:=mul_pos
alias mN:=mul_nonneg
alias mG:=mul_neg_of_pos_of_neg
alias mD:=mul_nonpos_of_nonneg_of_nonpos
alias mPL:=mul_pos_iff_of_pos_left
alias tML:=lt_of_mul_lt_mul_left
alias mA:=mul_assoc
alias mLC:=mul_left_comm
alias mC:=mul_comm
alias mZ:=mul_zero
alias zm:=zero_mul
alias mO:=mul_one
alias om:=one_mul
alias aZ:=add_zero
alias aP:=add_pos
alias aPN:=add_pos_of_pos_of_nonneg
alias aR:=le_add_of_nonneg_right
alias sZ:=sub_zero
alias lelt:=lt_of_le_of_lt
alias lene:=lt_of_le_of_ne
alias lng:=lt_of_not_ge
alias lngt:=le_of_not_gt
alias sP:=sq_pos_of_pos
alias sN:=sq_nonneg
alias absN:=abs_nonneg
alias absP:=abs_of_pos
alias abs0:=abs_of_nonneg
alias nN:=norm_nonneg
alias minR:=min_le_right
alias minEL:=min_eq_left
alias maxER:=max_eq_right
alias maxEL:=max_eq_left
alias maxL:=le_max_left
alias divLT:=div_lt_iff₀
alias dP:=div_pos
alias mdA:=mul_div_assoc
alias dm:=div_mul_cancel₀
alias md:=mul_div_cancel₀
alias im:=inv_mul_cancel₀
alias powLT:=pow_lt_pow_iff_left₀
alias smm:=smul_eq_mul
alias ms:=map_smul
alias psm:=Pi.smul_apply
alias psb:=Pi.sub_apply
alias lsm:=LinearMap.smul_apply
alias lsb:=LinearMap.sub_apply
alias lad:=LinearMap.add_apply
alias isr:=inner_sub_right
alias rP:=Real.rpow_pos_of_pos
alias rn:=Real.rpow_nonneg
alias rle:=Real.rpow_le_rpow
alias rA:=Real.rpow_add
alias sqt:=Real.sq_sqrt
alias rtP:=Real.sqrt_pos_of_pos
alias n0:=Real.norm_of_nonneg
alias nabs:=Real.norm_eq_abs
alias ia:=Real.inner_apply
alias ca:=Nat.cast_add
alias cz:=Nat.cast_zero
alias msum:=Finset.mul_sum
alias summ:=Finset.sum_mul
alias sumLE:=Finset.sum_le_sum
alias sumLT:=Finset.sum_lt_sum
alias sc:=Finset.sum_congr
alias sC:=Finset.sum_comm
alias ss1:=Finset.sum_eq_single_of_mem
alias sng:=Finset.sum_neg_distrib
alias ssb:=Finset.sum_sub_distrib
alias sr:=Finset.sum_range_succ
alias mu:=Finset.mem_univ
alias snn:=Finset.sum_nonneg
alias sumL:=Fin.sum_univ_castSucc
alias sumR:=Fin.sum_univ_succ
alias fpos:=Fin.pos_of_ne_zero
alias mVL:=Matrix.mulVecLin_apply
alias mV:=Matrix.mulVec_apply
alias mo:=Matrix.of_apply
alias caa:=Function.comp_apply
alias cpA:=TF079Angular.c_pos
alias dsym:=TF079Planar.dual_symm
alias ic:=integral_congr_ae
alias imul:=integral_const_mul
alias iL2:=MeasureTheory.L2.inner_def
alias rae:=ae_restrict_of_ae
alias ram:=ae_restrict_mem
alias aa:=ae_of_all
alias imem:=indicator_of_mem
alias mbll:=measurableSet_ball
alias iNz:=Integrable.of_integral_ne_zero
alias lpm:=Lp.memLp
alias lps:=Lp.coeFn_smul
alias tof:=ENNReal.toReal_ofReal
alias ofn:=ENNReal.ofReal_ne_top
alias cct:=continuous_const
alias csnd:=continuous_snd
alias tc:=tendsto_const_nhds
alias tU:=tendsto_nhds_unique
alias tInv:=tendsto_one_div_add_atTop_nhds_zero_nat
alias dZ:=dist_zero_right
alias gnh:=gt_mem_nhds
alias lnh:=lt_mem_nhds
alias ⟨_,sp⟩:=sub_pos
alias ⟨_,snp⟩:=sub_nonpos
alias ⟨_,snn0⟩:=sub_nonneg
alias ⟨_,ip⟩:=inv_pos
alias ⟨lmi,_⟩:=lt_min_iff
alias ⟨nnz,_⟩:=norm_ne_zero_iff
alias ⟨tpi,_⟩:=tendsto_pi_nhds
alias ⟨mbz,_⟩:=mem_ball_zero_iff
open MeasureTheory renaming volume → dv
open Spectral079 renaming coreMeasure → cM
open TfcTf000 renaming rieszKernel → rK
open TF079Planar renaming Sites → Ix
abbrev X:=TfcTf000.Space
abbrev H (n:ℕ):=Spectral079.radial (dv:Measure (X n))
abbrev Op (n:ℕ):=H n→L[R] H n
def wt (p q:R) (u:R→R) (r:R):=
 p*(u r)^(2*p-2)/(2-p+(q-p)*(u r)^(q-2))
structure Wt (N:ℕ) (a:R) (w:R→R):Prop where
 dim:1≤N
 ap:0<a
 alt:a< min 2 (N:R)
 pos:∀r∈Ici (0:R),0<w r
 bound:∃D:R,∀r∈Ici (0:R),w r≤D
 cont:ContinuousOn w (Ici (0:R))
 lp:∃t:R,1<t∧t<(N:R)/a∧
  MemLp (fun x:X N=>w ‖x‖) (ENNReal.ofReal t) dv
structure Acts {N:ℕ} (a:R) (w:R→R) (T:Op N):Prop where
 sym:T.toLinearMap.IsSymmetric
 cp:IsCompactOperator T
 act:∀f:H N,∀ᵐ x∂dv,(T f).val x=
  √(w ‖x‖)*∫y:X N,rK N a (x-y)*√(w ‖y‖)*f.val y
def Neg {N:ℕ} (T:Op N):=Spectral079.Gal.Negative (ContinuousLinearMap.id R (H N)-T)
namespace C11
open Spectral079 Metric
variable {N:ℕ} {a:R} {w:R→R}
abbrev V (N:ℕ):=X N→R
def Van (k u:V N):=
 ∃c:ℕ→R,Tendsto c atTop (𝓝 0)∧∀ (n:ℕ) x,
  Integrable (fun y=>k (x-y)*u y) dv∧
  (∫y in (ball 0 (n:R))ᶜ,k (x-y)*u y)≤c n
lemma pair {k u:V N} {p q:R} (h:p.HolderConjugate q)
  (K:MemLp k (ENNReal.ofReal p) dv) (U:MemLp u (ENNReal.ofReal q) dv)
  (hn:∀x,0≤k x) (hv:∀x,0≤u x):Van k u:=by
 let S (n:ℕ):=(ball (0:X N) (n:R))ᶜ
 have Q:=h.symm.pos
 have hi:Integrable (fun y=>u y^q) dv:=by
  simpa only[tof Q.le,n0 (hv _)] using
   U.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr Q) ofn
 have T:Tendsto (fun n=>∫y in S n,u y^q) atTop (𝓝 0):=by
  have M:Antitone S:=fun i j h=>compl_subset_compl.mpr
   (ball_subset_ball (Nat.cast_le.mpr h))
  simpa only[S,←compl_iUnion,iUnion_ball_nat,compl_univ,setIntegral_empty] using
   M.tendsto_setIntegral (fun _=>mbll.compl) hi.integrableOn
 let C:=(∫y,k y^p)^(1/p)
 refine ⟨fun n=>C*(∫y in S n,u y^q)^(1/q),?_,?_⟩
 ·have hp:=one_div_pos.mpr Q
  simpa only[Real.zero_rpow hp.ne',mZ] using
   (T.rpow_const (p:=1/q) (Or.inr hp.le)).const_mul C
 intro n x
 have hx:=K.comp_measurePreserving (Measure.measurePreserving_sub_left dv x)
 have:=h.ennrealOfReal
 refine ⟨hx.integrable_mul U,?_⟩
 have M:MeasurableSet (S n):=mbll.compl
 have G:0≤ᵐ[dv] (S n).indicator u:=aa _ (indicator_nonneg fun y _=>hv y)
 have B:=integral_mul_le_Lp_mul_Lq_of_nonneg h (aa _ fun y=>hn (x-y)) G hx
  (U.indicator M.nullMeasurableSet)
 have e (y):(S n).indicator u y^q=(S n).indicator (fun z=>u z^q) y:=by
  by_cases Y:y∈S n<;> simp[Y,Real.zero_rpow Q.ne']
 simp only[←indicator_mul_right (S n) (fun y=>k (x-y)) u,e,integral_indicator M]at B
 unfold C
 rwa[←integral_sub_left_eq_self (fun y=>k y^p) dv x]
lemma add {u k j:V N} (h:Van k u) (g:Van j u):
  Van (fun x=>k x+j x) u:=by
 obtain ⟨b,B,h⟩:=h
 obtain ⟨c,C,g⟩:=g
 refine ⟨fun n=>b n+c n,by simpa using B.add C,?_⟩
 intro n x
 obtain ⟨hi,J⟩:=h n x
 obtain ⟨gi,gj⟩:=g n x
 simp only[add_mul]
 exact ⟨hi.add gi,(integral_add hi.integrableOn gi.integrableOn).trans_le (add_le_add J gj)⟩
lemma higher {u:V N} {p q C:R} (hp:0<p) (Q:p<q)
  (U:MemLp u (ENNReal.ofReal p) dv) (B:∀x,0<u x∧u x≤C):
  MemLp u (ENNReal.ofReal q) dv:=by
 apply (integrable_norm_rpow_iff U.aestronglyMeasurable
  (ENNReal.ofReal_ne_zero_iff.mpr (hp.trans Q)) ofn).mp
 have hi:=U.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ofn
 refine (hi.const_mul (C^(q-p))).mono'
  (U.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
 filter_upwards with x
 obtain ⟨X,hc⟩:=B x
 rw[tof hp.le,tof (hp.trans Q).le,
  n0 X.le,n0 (rn X.le _)]
 have L:=mR (rle X.le hc (sp Q).le)
  (rn X.le p)
 rwa[←rA X,sub_add_cancel]at L
lemma vanish (hw:Wt N a w):Van (rK N a) (fun x=>w ‖x‖):=by
 obtain ⟨t,T,B,h⟩:=hw.lp
 have A:=hw.ap
 have hn:=hw.alt.trans_le (minR _ _)
 let r:=(N:R)/a+1
 have htr:t<r:=by dsimp[r];linarith
 obtain ⟨D,hD⟩:=hw.bound
 have H:=higher (zero_lt_one.trans T) htr h (C:=D) fun x=>
  ⟨hw.pos _ (nN _),hD _ (nN _)⟩
 have h1:=(Real.HolderConjugate.conjExponent (T.trans htr)).symm
 have h2:=(Real.HolderConjugate.conjExponent T).symm
 have F:(N:R)<(N-a)*(t/(t-1)):=by
  rw[←mdA,lt_div_iff₀ (sp T)]
  nlinarith [(lt_div_iff₀ A).mp B]
 have E:(N-a)*(r/(r-1))<(N:R):=by
  rw[←mdA,divLT (sp (T.trans htr))]
  have L:(N:R)<r*a:=(divLT A).mp (by dsimp[r];linarith)
  nlinarith
 have V (x:X N):=(hw.pos _ (show ‖x‖∈Ici (0:R) from nN _)).le
 rw[rieszKernel_eq_near_add_far]
 exact add (pair h1 (rieszNearKernel_memLp hw.dim A hn h1.pos E) H
  (indicator_nonneg fun x _=>rieszKernel_nonneg A hn x) V)
  (pair h2 (rieszFarKernel_memLp hw.dim A hn h2.pos F) h
   (indicator_nonneg fun x _=>rieszKernel_nonneg A hn x) V)
open TF046S (Schur weighted riesz_sym)
open ContinuousLinearMap
lemma cut (N:ℕ) (W:R):
  ∃P:Op N,adjoint P=P∧‖P‖≤1∧
   ∀f:H N,(P f).val=ᵐ[dv] (ball 0 W).indicator f.val:=by
 let B:=ball (0:X N) W
 have h (x:X N):‖B.indicator (fun _=>(1:R)) x‖≤1:=by
  by_cases e:x∈B<;> simp[e]
 obtain ⟨P,S,hP⟩:=mul_radial (μ:=dv)
  (measurable_const.indicator mbll).aestronglyMeasurable (aa _ h)
  ⟨fun r=> if r<W then 1 else 0,aa _ fun x=>by simp[indicator]⟩
 refine ⟨P,(isSelfAdjoint_iff_isSymmetric.mpr S:IsSelfAdjoint P),?_,?_⟩
 ·apply P.opNorm_le_bound zero_le_one
  intro f
  rw[om]
  apply Lp.norm_le_norm_of_ae_le (f:=(P f).val) (g:=f.val)
  filter_upwards[hP f]with x hx
  rw[hx,norm_mul]
  exact mul_le_of_le_one_left (nN _) (h _)
 intro f
 filter_upwards[hP f]with x hx
 rw[hx,←indicator_mul_left]
 simp
lemma tail {S:Schur N} {P T:Op N} {W b t:R}
  (hT:∀f,(T f).val=S.operator f.val)
  (hp:∀f:H N,(P f).val=ᵐ[dv] (ball 0 W).indicator f.val)
  (B:∀y,(∫x in (ball 0 W)ᶜ,S.B y x)≤b)
  (ht:0<t) (C:S.c*b≤t^2):‖T-P.comp T‖≤t:=by
 apply opNorm_le_bound _ ht.le
 intro f
 let D:=(ball (0:X N) W)ᶜ
 have hi:=(S.Q_int f.val).mono_measure
  (Measure.prod_mono (Measure.restrict_le_self (s:=D)) le_rfl)
 apply le_of_sq_le_sq _ (by positivity)
 change ‖(T f).val-(P (T f)).val‖^2≤(t*‖f.val‖)^2
 rw[Schur.L_sq,mul_pow,Schur.L_sq]
 have e:(∫x,((T f).val-(P (T f)).val) x^2)=∫x in D,S.op f.val x^2:=by
  rw[←integral_indicator mbll.compl]
  apply ic
  filter_upwards[hp (T f),Lp.coeFn_sub (T f).val (P (T f)).val,
   (hT f) ▸ S.operator_ae f.val]with x hx Y Z
  rw[Y,psb,hx]
  by_cases h:x∈ball 0 W<;> simp[h,Z]
 rw[e]
 refine (integral_mono_ae (S.op_mem f.val).integrable_sq.integrableOn
  (hi.integral_prod_left.const_mul S.c) (rae (S.op_sq f.val))).trans ?_
 rw[imul,←integral_prod _ hi,integral_prod_symm _ hi]
 refine le_trans ?_ (mR C (integral_nonneg fun x=> sN _))
 rw[mA,←imul b]
 apply mL _ S.cp.le
 apply integral_mono hi.integral_prod_right ((lpm f.val).integrable_sq.const_mul _)
 intro y
 simp only[Schur.Q,integral_mul_const]
 exact mR (B _) (sN _)
lemma both {E:Type} [NormedAddCommGroup E] [InnerProductSpace R E] [CompleteSpace E]
  {P T:E→L[R] E} {t:R} (hp:adjoint P=P) (ht:T.toLinearMap.IsSymmetric)
  (hn:‖P‖≤1) (h:‖T-P.comp T‖≤t):‖T-P.comp (T.comp P)‖≤t+t:=by
 apply (norm_sub_le_norm_sub_add_norm_sub T (P.comp T) _).trans
 refine add_le_add h ?_
 rw[←comp_sub]
 refine (P.opNorm_comp_le _).trans ((mul_le_of_le_one_left (nN _) hn).trans ?_)
 have e:adjoint T=T:=isSelfAdjoint_iff_isSymmetric.mpr ht
 rwa[←adjoint.norm_map,←star_eq_adjoint,star_sub,star_eq_adjoint,star_eq_adjoint,adjoint_comp,e,hp]
lemma measurable (hw:Wt N a w):Measurable (fun x:X N=>w ‖x‖):=
 (hw.cont.comp_continuous continuous_norm fun x=>nN x).measurable
def BallPair (a:R) (w:R→R) (W:R) (T:Op N):=
 ∃E:H N→L[R] radial (cM N W),
  (∀f:H N,∀ᵐ x∂cM N W,(E f).val x=√(w ‖x‖)*f.val x)∧
  ∀x y:H N,inner R x (T y)=Gal.pairing a (E x) (E y)
def Approx (a:R) (w:R→R) (T:Op N):=
 ∀ε:R,0<ε→∃ (W:R) (U:Op N),0<W∧IsCompactOperator U∧
  BallPair a w W U∧‖T-U‖<ε
lemma pairCompact (hw:Wt N a w) {W:R} {Q:Op N} (hq:BallPair a w W Q):
  IsCompactOperator Q:=by
 obtain ⟨E,-,h⟩:=hq
 obtain ⟨U,-,C,hU⟩:=actual_riesz hw.dim hw.ap (hw.alt.trans_le (minR _ _)) W
 have he:Q=(adjoint E).comp (U.comp E):=by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left R
  intro x
  change inner R x (Q y)=inner R x (adjoint E (U (E y)))
  rw[h,adjoint_inner_right]
  change _=inner R (E x).val (U (E y)).val
  rw[iL2]
  apply ic
  filter_upwards[hU (E y)]with z Z
  rw[ia,Z,mC]
  rfl
 rw[he]
 exact (C.comp_clm E).clm_comp (adjoint E)
lemma localCompact (hw:Wt N a w) {W:R} {P T:Op N}
  (hp:∀f:H N,(P f).val=ᵐ[dv] (ball 0 W).indicator f.val)
  (ht:∀f:H N,∀ᵐ x∂dv,(T f).val x=√(w ‖x‖)*
   ∫y,rK N a (x-y)*√(w ‖y‖)*f.val y):
  BallPair a w W (P.comp (T.comp P)):=by
 let μ:=cM N W
 let B:=ball (0:X N) W
 obtain ⟨D,hD⟩:=hw.bound
 have hb:∀ᵐ x∂μ,‖√(w ‖x‖)‖≤√D:=by
  filter_upwards with x
  rw[n0 (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hD _ (nN x))
 obtain ⟨M,-,hM⟩:=mul_radial (μ:=μ) (measurable hw).sqrt.aestronglyMeasurable hb
  ⟨fun r=>√(w r),aa _ fun _=>rfl⟩
 let F:=LpToLpRestrictCLM (X N) R R dv 2 B
 have h (f) (hf:f∈H N):F f∈radial μ:=by
  obtain ⟨g,G⟩:=hf
  exact ⟨g,(LpToLpRestrictCLM_coeFn R _ f).trans (rae G)⟩
 let J:=F.restrict h
 let E:=M.comp J
 have hE (f:H N):∀ᵐ x∂μ,(E f).val x=√(w ‖x‖)*f.val x:=by
  filter_upwards[hM (J f),LpToLpRestrictCLM_coeFn R B f.val]with x hx Y
  exact hx.trans (congrArg (√(w ‖x‖)* ·) Y)
 have h (f:H N) (k:X N→R):
   (∫z,k z*(P f).val z)=∫z in B,k z*f.val z:=by
  rw[←integral_indicator mbll]
  apply ic
  filter_upwards[hp f]with z Z
  rw[Z,indicator_mul_right]
 refine ⟨E,hE,fun x y=>?_⟩
 change inner R x.val (P (T (P y))).val=_
 simp only[iL2,ia]
 rw[h]
 apply ic
 filter_upwards[rae (ht (P y)),hE x]with z Z hx
 rw[Z,hx,h]
 have e:(∫q in B,rK N a (z-q)*√(w ‖q‖)*y.val q)=
   Osc.field a W (E y).val z:=by
  apply ic
  filter_upwards[hE y]with q Q
  rw[Q,mA]
 rw[e]
 ring
lemma make (hw:Wt N a w):
  ∃S:Schur N,S.A=weighted a (fun x=>w ‖x‖)∧∃b:ℕ→R,
   Tendsto b atTop (𝓝 0)∧∀ (n:ℕ) y,(∫x in (ball 0 (n:R))ᶜ,S.B y x)≤b n:=by
 obtain ⟨b,hb,hr⟩:=vanish hw
 let c:=|b 0|+1
 let u (x:X N):=w ‖x‖
 have C:0<c:=by unfold c;positivity
 have hp (x:X N):=(hw.pos _ (show ‖x‖∈Ici (0:R) from nN _)).le
 have M:=measurable hw
 let B:=fun x y=>rK N a (x-y)*u y
 have hK:Measurable (fun z:X N × X N=>rK N a (z.1-z.2)):=
  (rieszKernel_measurable N a).comp (measurable_fst.sub measurable_snd)
 refine ⟨⟨weighted a u,B,c,C,((M.comp measurable_fst).sqrt.mul hK).mul
  (M.comp measurable_snd).sqrt,hK.mul (M.comp measurable_snd),?_,?_,?_,
  fun x=>(hr 0 x).1,?_⟩,rfl,b,hb,fun n y=>(hr n y).2⟩
 ·intro x y
  unfold weighted
  rw[riesz_sym a x y]
  ring
 ·exact fun x y=> mN (rieszKernel_nonneg hw.ap (hw.alt.trans_le (minR _ _)) _) (hp y)
 ·intro x y
  change (√(u x)*TF046.riesz N a (x-y)*√(u y))^2=
   TF046.riesz N a (x-y)*u y*(TF046.riesz N a (y-x)*u x)
  rw[riesz_sym a y x,mul_pow,mul_pow,sqt (hp x),sqt (hp y)]
  ring
 intro x
 have h:=(hr 0 x).2
 simp only[cz,ball_zero,compl_empty,setIntegral_univ]at h
 exact h.trans ((le_abs_self _).trans (aR zero_le_one))
lemma restrict (S:Schur N) (h:S.A=weighted a (fun x=>w ‖x‖)):
  ∃T:Op N,T.toLinearMap.IsSymmetric∧∀f,(T f).val=S.operator f.val:=by
 have hs (f:TF046S.L N) (F:f∈H N):S.operator f∈H N:=by
  obtain ⟨g,G⟩:=F
  have E:Function.FactorsThrough (S.op f) (fun x=>‖x‖):=by
   intro x z hxz
   let e:X N ≃ₗᵢ[R] X N:=(R ∙ (x-z))ᗮ.reflection
   have E:e x=z:=Submodule.reflection_sub hxz
   have M:=e.measurePreserving
   unfold Schur.op
   rw[←M.integral_comp e.toMeasurableEquiv.measurableEmbedding (fun y=>S.A z y*f y)]
   apply ic
   filter_upwards[G,M.quasiMeasurePreserving.ae G]with y Y hy'
   rw[h,Y,hy',←E]
   simp only[weighted,e.norm_map,←map_sub]
   unfold TF046.riesz
   simp only[map_eq_zero_iff e e.injective,e.norm_map]
  obtain ⟨b,B⟩:=(Function.factorsThrough_iff _).mp E
  exact ⟨b,(S.operator_ae f).mono fun x hx=>hx.trans (congrFun B x)⟩
 exact ⟨S.operator.restrict hs,fun f g=>S.symmetric f.val g.val,fun _=>rfl⟩
lemma formula {S:Schur N} {T:Op N} {u:V N} (h:S.A=weighted a u)
  (ht:∀f,(T f).val=S.operator f.val) (f:H N):
  ∀ᵐ x∂dv,(T f).val x=√(u x)*
   ∫y,rK N a (x-y)*√(u y)*f.val y:=by
 rw[ht]
 filter_upwards[S.operator_ae f.val]with x X
 rw[X,Schur.op,h,←imul]
 apply ic
 filter_upwards with y
 change √(u x)*rK N a (x-y)*√(u y)*f.val y=_
 ring
lemma construct (hw:Wt N a w):∃T:Op N,Acts a w T∧Approx a w T:=by
 obtain ⟨S,hS,b,B,hr⟩:=make hw
 obtain ⟨T,hs,hT⟩:=restrict S hS
 have A:=formula hS hT
 have h:Approx a w T:=by
  intro ε E
  have L:Tendsto (fun n=>S.c*b n) atTop (𝓝 0):=by simpa using B.const_mul S.c
  obtain ⟨n,hn,hp⟩:=((L.eventually_lt_const (by positivity:0<(ε/3)^2)).and
   (eventually_gt_atTop (0:ℕ))).exists
  obtain ⟨P,hs',hn',hp'⟩:=cut N n
  have hE:=localCompact hw hp' A
  exact ⟨n,_,Nat.cast_pos.mpr hp,pairCompact hw hE,hE,(both hs' hs hn'
   (tail hT hp' (hr n) (by positivity:0<ε/3) hn.le)).trans_lt (by linarith)⟩
 refine ⟨T,⟨hs,?_,A⟩,h⟩
 have H:T∈closure {U:Op N | IsCompactOperator U}:=by
  refine (Metric.mem_closure_iff (a:=T) (s:={U:Op N | IsCompactOperator U})).mpr ?_
  intro ε E
  obtain ⟨_,U,_,hu,_,D⟩:=h ε E
  exact ⟨U,hu,(dist_eq_norm T U).trans_lt D⟩
 rwa[isClosed_setOfPred_isCompactOperator.closure_eq]at H
end C11
lemma compact {N:ℕ} {a:R} {w:R→R} (hw:Wt N a w):
  ∃T:Op N,Acts a w T:=(C11.construct hw).imp fun _ h=>h.1

def One {N:ℕ} (f:H N):Prop:=
 ∃S:Set (X N),(∀ᵐ x∂dv,x∈S)∧Spectral079.Osc.NoPeak S (fun x => ‖x‖) f.val
end N55
end
end UnitConjecturesTfcTf055Radial

-- Conjectures.Tfc.Tf055.SBridge
section UnitConjecturesTfcTf055SBridge
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero N55
-- Adapted from the TF045 spectral transfer for bounded radial weights.
namespace TF55.S
variable {N : ℕ} {w : ℝ → ℝ} {a : ℝ} {T : N55.Op N}

def ρ (w : ℝ → ℝ) (x : N55.H N) (y : Space N) := Real.sqrt (w ‖y‖)*x.val y

theorem rho_mem (hw : Wt N a w) (x : N55.H N) : MemLp (ρ w x) 2 volume := by
  obtain ⟨D,hD⟩ := hw.bound
  refine (Lp.memLp x.val).of_le_mul (c:=Real.sqrt D)
    ((C11.measurable hw).sqrt.aestronglyMeasurable.mul (Lp.memLp x.val).aestronglyMeasurable) ?_
  filter_upwards with y
  simp only [ρ,norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hD _ (norm_nonneg y))) (abs_nonneg _)

theorem rho_inner (hw : Wt N a w) (x y : N55.H N) :
    Integrable (fun z => ρ w x z*ρ w y z/w ‖z‖) volume ∧
    (∫ z, ρ w x z*ρ w y z/w ‖z‖)=inner ℝ x y := by
  have eq (z : Space N) : ρ w x z*ρ w y z/w ‖z‖ = x.val z*y.val z := by
    have hp := hw.pos _ (show ‖z‖ ∈ Set.Ici (0:ℝ) from norm_nonneg _)
    unfold ρ
    rw [mul_mul_mul_comm,←sq,Real.sq_sqrt hp.le,mul_div_cancel_left₀ _ hp.ne']
  simp only [eq]
  refine ⟨(Lp.memLp x.val).integrable_mul (Lp.memLp y.val),?_⟩
  change _ = inner ℝ x.val y.val
  simp only [L2.inner_def,Real.inner_apply]

theorem rho_int (hw : Wt N a w) (x : N55.H N) :
    Integrable (fun z => (ρ w x z)^2/w ‖z‖) volume := by
  simpa only [sq] using (rho_inner hw x x).1

theorem rho_norm (hw : Wt N a w) (x : N55.H N) :
    (∫ z, (ρ w x z)^2/w ‖z‖)=‖x‖^2 := by
  simpa only [real_inner_self_eq_norm_sq,sq] using (rho_inner hw x x).2

theorem rho_lin (w : ℝ → ℝ) (x y : N55.H N) (c d : ℝ) :
    ρ w (c • x+d • y) =ᵐ[volume] fun z => c*ρ w x z+d*ρ w y z := by
  filter_upwards [Lp.coeFn_add (c • x.val) (d • y.val),Lp.coeFn_smul c x.val,
    Lp.coeFn_smul d y.val] with z hz hx hy
  change Real.sqrt (w ‖z‖)*((c • x.val+d • y.val) z) = _
  rw [hz,Pi.add_apply,hx,hy,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  unfold ρ
  ring

theorem rho_onto (hw : Wt N a w) {f : Profile N} (hm : AEMeasurable f volume)
    (hr : ∃ F:ℝ→ℝ,∀ᵐ x ∂volume,f x=F ‖x‖)
    (hi : Integrable (fun x => f x^2/w ‖x‖) volume) : ∃ x:N55.H N, ρ w x =ᵐ[volume] f := by
  let g := fun x => f x/Real.sqrt (w ‖x‖)
  have hg : MemLp g 2 volume := by
    refine (memLp_two_iff_integrable_sq (hm.div (C11.measurable hw).sqrt.aemeasurable).aestronglyMeasurable).mpr ?_
    apply hi.congr
    filter_upwards with z
    rw [Pi.div_apply,div_pow, Real.sq_sqrt (hw.pos _ (norm_nonneg z)).le]
  obtain ⟨F,hF⟩ := hr
  have he : hg.toLp g ∈ N55.H N := by
    refine ⟨fun r => F r/Real.sqrt (w r),?_⟩
    filter_upwards [hg.coeFn_toLp,hF] with x hx hx'
    rw [hx]; unfold g; rw [hx']
  refine ⟨⟨_,he⟩,?_⟩
  filter_upwards [hg.coeFn_toLp] with z hz
  change Real.sqrt (w ‖z‖)*(hg.toLp g z) = _
  rw [hz]
  exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hw.pos _ (norm_nonneg z))).ne'

theorem rho_pair (hw : Wt N a w) (ht : Acts a w T) (x y : N55.H N) :
    Integrable (pairIntegrand (rieszKernel N a) (ρ w x) (ρ w y)) (volume.prod volume) ∧
    pairEnergy (rieszKernel N a) (ρ w x) (ρ w y) = inner ℝ x (T y) := by
  obtain ⟨S,hS,-⟩ := C11.make hw
  have hi : Integrable (pairIntegrand (rieszKernel N a) (ρ w x) (ρ w y)) (volume.prod volume) := by
    apply (S.bilinear y.val x.val).congr
    filter_upwards with z
    change S.A z.1 z.2 * x.val z.1 * y.val z.2 = _
    rw [hS]
    change Real.sqrt (w ‖z.1‖)*rieszKernel N a (z.1-z.2)*Real.sqrt (w ‖z.2‖) *
      x.val z.1 * y.val z.2 = _
    unfold pairIntegrand ρ
    ring
  refine ⟨hi,?_⟩
  change _ = inner ℝ x.val (T y).val
  rw [pairEnergy, lebesgue, integral_prod _ hi,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht.act y] with z hz
  rw [Real.inner_apply,hz,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  unfold pairIntegrand ρ
  ring
theorem scaleMode {v : N55.H N} {b : ℝ} (hb : 0 < b) (h : N55.One v) : N55.One (b • v) := by
  obtain ⟨S,hs,ho⟩ := h
  have e : ∀ᵐ x ∂volume, (b • v).val x = b*v.val x := N55.lps _ _
  refine ⟨{x | x ∈ S ∧ (b • v).val x = b*v.val x},hs.and e,?_⟩
  intro x hx y hy z hz hxy hyz px ny pz
  rw [hx.2] at px
  rw [hy.2] at ny
  rw [hz.2] at pz
  exact ho x hx.1 y hy.1 z hz.1 hxy hyz ((mul_pos_iff_of_pos_left hb).mp px)
    (lt_of_not_ge (fun hn => ny.not_ge (mul_nonneg hb.le hn))) ((mul_pos_iff_of_pos_left hb).mp pz)
end TF55.S
end
end UnitConjecturesTfcTf055SBridge

-- Conjectures.Tfc.Tf055.SEigen
section UnitConjecturesTfcTf055SEigen
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero
-- Adapted from the TF045 spectral transfer for bounded radial weights.
namespace TF55.S
variable {N : ℕ} {w V : ℝ → ℝ} {a l : ℝ} {T : N55.Op N} {x : N55.H N}

def One (h : Profile N) : Prop :=
  ∃ S : Set (Space N), (∀ᵐ x ∂volume,x∈S) ∧
    Spectral079.Osc.NoPeak S (fun x => ‖x‖) h

theorem rho_rad (w : ℝ → ℝ) (x : N55.H N) : ∃ F:ℝ→ℝ,∀ᵐ y ∂volume, ρ w x y=F ‖y‖ := by
  obtain ⟨g,hg⟩ := x.property
  refine ⟨fun r => Real.sqrt (w r)*g r,?_⟩
  filter_upwards [hg] with y hy
  rw [ρ,hy]

theorem rho_one (hw : N55.Wt N a w) (ho : N55.One x) : One (ρ w x) := by
  obtain ⟨S,hS,h⟩ := ho
  refine ⟨S,hS,?_⟩
  intro u hu y hy z hz huy hyz pu ny pz
  exact h u hu y hy z hz huy hyz
    ((mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr (hw.pos _ (norm_nonneg u)))).mp pu)
    (lt_of_not_ge (fun h0 => ny.not_ge (mul_nonneg (Real.sqrt_nonneg _) h0)))
    ((mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr (hw.pos _ (norm_nonneg z)))).mp pz)

theorem rho_pos (hw : N55.Wt N a w) (hx : x≠0) : 0 < massL2 (ρ w x) := by
  rw [massL2,lebesgue]
  simp only [sq_abs]
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) ?_
  intro h
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (rho_mem hw x).integrable_sq).mp h.symm
  have hn : ‖x‖^2 = 0 := by
    rw [←rho_norm hw x]
    apply integral_eq_zero_of_ae
    filter_upwards [he] with y hy
    change ρ w x y ^ 2 = 0 at hy
    rw [hy,zero_div]; rfl
  exact (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne hn.symm

theorem rho_scale (w : ℝ → ℝ) (x : N55.H N) (c : ℝ) :
    massL2 (ρ w (c • x))=c^2*massL2 (ρ w x) := by
  simp only [massL2,lebesgue,sq_abs]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c x.val] with z hz
  change (Real.sqrt (w ‖z‖)*(c • x.val) z)^2 = _
  rw [hz,Pi.smul_apply,smul_eq_mul,ρ]
  ring

theorem rho_test (hw : N55.Wt N a w) (ht : N55.Acts a w T) (he : T x=l • x)
    (g:Profile N) (hr : ∃ F:ℝ→ℝ,∀ᵐ y ∂volume,g y=F ‖y‖)
    (hm : AEMeasurable g volume) (hi : Integrable (fun y => g y^2/w ‖y‖) volume) :
    Integrable (pairIntegrand (rieszKernel N a) (ρ w x) g) (volume.prod volume) ∧
    pairEnergy (rieszKernel N a) (ρ w x) g=l * ∫ y,ρ w x y*g y/w ‖y‖ ∧
    Integrable (fun y => ρ w x y*g y/w ‖y‖) volume := by
  obtain ⟨y,hy⟩ := rho_onto hw hm hr hi
  have ep : pairIntegrand (rieszKernel N a) (ρ w x) (ρ w y) =ᵐ[volume.prod volume]
      pairIntegrand (rieszKernel N a) (ρ w x) g := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=volume) (ν:=volume)).ae hy] with z hz
    simp only [pairIntegrand,hz]
  have ei : (fun r => ρ w x r * ρ w y r / w ‖r‖) =ᵐ[volume] fun r => ρ w x r * g r / w ‖r‖ := by
    filter_upwards [hy] with r hr
    rw [hr]
  obtain ⟨ip,eq⟩ := rho_pair hw ht x y
  obtain ⟨ii,ee⟩ := rho_inner hw x y
  refine ⟨ip.congr ep,?_,ii.congr ei⟩
  rw [←integral_congr_ae ei,ee]
  exact (integral_congr_ae ep.symm).trans (eq.trans ((ht.sym x y).symm.trans (by
    change inner ℝ (T x) y = _
    rw [he]; exact real_inner_smul_left x y l)))

theorem normalized (hw : N55.Wt N a w) (hx : ‖x‖=1) (he : T x=l • x) (ho : N55.One x) :
    ∃ z : N55.H N, T z=l • z ∧ N55.One z ∧ massL2 (ρ w z)=1 := by
  have hn : x≠0 := norm_ne_zero_iff.mp (hx.symm ▸ one_ne_zero)
  have hp := rho_pos hw hn
  let c : ℝ := (Real.sqrt (massL2 (ρ w x)))⁻¹
  have cp : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  refine ⟨c • x,?_,scaleMode cp ho,?_⟩
  · rw [map_smul,he,smul_comm]
  rw [rho_scale]
  unfold c
  rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

theorem rho_cost (hw : N55.Wt N a (fun r => 1/(1+a*V r))) (z : N55.H N) :
    Integrable (fun y => V ‖y‖ * (ρ (fun r => 1/(1+a*V r)) z y)^2) volume := by
  let w := fun r => 1/(1+a*V r)
  have e : ∀ y:Space N, ((ρ w z y)^2/w ‖y‖-(ρ w z y)^2)/a = V ‖y‖*(ρ w z y)^2 := by
    intro y
    have hh (u v : ℝ) : (u/(1/(1+a*v))-u)/a=v*u := by
      rw [div_div_eq_mul_div,div_one]
      have ha := hw.ap
      field_simp
      ring
    exact hh _ _
  exact (((rho_int hw z).sub (rho_mem hw z).integrable_sq).div_const a).congr (Filter.Eventually.of_forall e)

theorem eigenAux (hw : N55.Wt N a w)
    (ht : N55.Acts a w T) (hcost : ∀ z : N55.H N, Integrable (fun y => V ‖y‖ * (ρ w z y)^2) volume)
    (hx : ‖x‖=1) (he : T x=l • x) (ho : N55.One x) :
    ∃ h:Profile N, MemLp h 2 volume ∧ massL2 h=1 ∧ One h ∧
      (∃ F:ℝ→ℝ,∀ᵐ y ∂volume,h y=F ‖y‖) ∧
      Integrable (fun y => V ‖y‖ * h y^2) volume ∧
      Integrable (pairIntegrand (rieszKernel N a) h h) (volume.prod volume) ∧
      ∀ g:Profile N, (∃ F:ℝ→ℝ,∀ᵐ y ∂volume,g y=F ‖y‖) → AEMeasurable g volume →
      Integrable (fun y => g y^2/w ‖y‖) volume →
      Integrable (pairIntegrand (rieszKernel N a) h g) (volume.prod volume) ∧
      pairEnergy (rieszKernel N a) h g=l * ∫ y,h y*g y / w ‖y‖ ∧
      Integrable (fun y => h y*g y/w ‖y‖) volume := by
  obtain ⟨z,hz,hzo,hzm⟩ := normalized (x:=x) (T:=T) hw hx he ho
  exact ⟨ρ w z,rho_mem hw z,hzm,rho_one (x:=z) hw hzo,rho_rad w z,hcost z,
    (rho_pair hw ht z z).1,rho_test (x:=z) hw ht hz⟩

theorem eigen (hw : N55.Wt N a (fun r => 1/(1+a*V r)))
    (ht : N55.Acts a (fun r => 1/(1+a*V r)) T) (_hl : 0<l)
    (hx : ‖x‖=1) (he : T x=l • x) (ho : N55.One x) :
    ∃ h:Profile N, MemLp h 2 volume ∧ massL2 h=1 ∧ One h ∧
      (∃ F:ℝ→ℝ,∀ᵐ y ∂volume,h y=F ‖y‖) ∧
      Integrable (fun y => V ‖y‖ * h y^2) volume ∧
      Integrable (pairIntegrand (rieszKernel N a) h h) (volume.prod volume) ∧
      ∀ g:Profile N, (∃ F:ℝ→ℝ,∀ᵐ y ∂volume,g y=F ‖y‖) → AEMeasurable g volume →
      Integrable (fun y => g y^2/(1/(1+a*V ‖y‖))) volume →
      Integrable (pairIntegrand (rieszKernel N a) h g) (volume.prod volume) ∧
      pairEnergy (rieszKernel N a) h g=l * ∫ y,h y*g y / (1/(1+a*V ‖y‖)) ∧
      Integrable (fun y => h y*g y/(1/(1+a*V ‖y‖))) volume := by
  exact eigenAux (N:=N) (w:=fun r => 1/(1+a*V r)) (V:=V) (a:=a) (l:=l) (T:=T) (x:=x) hw ht (rho_cost (N:=N) (V:=V) (a:=a) hw) hx he ho

end TF55.S
end
end UnitConjecturesTfcTf055SEigen

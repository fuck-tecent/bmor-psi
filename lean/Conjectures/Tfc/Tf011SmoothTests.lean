import Mathlib
import Conjectures.Tfc.Tf079Part01
import Conjectures.Tfc.Tf046SmoothTests
import Conjectures.Tfc.Tf015
import Conjectures.Tfc.SharedTwoMomentCrossing
-- Uses kamyururi's TF079 planar and angular lemmas, TF015 profiles and TF046 estimates,
-- and the two-moment argument of seancorliss39-maker.
-- New steps include the volume shift, strict row bounds and continuation of the second mode.
noncomputable section
open MeasureTheory TfcTf000 Filter Set Topology
namespace N11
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
 anti:StrictAntiOn w (Ici (0:R))
 cont:ContinuousOn w (Ici (0:R))
 lp:∃t:R,1<t∧t<(N:R)/a∧
  MemLp (fun x:X N=>w ‖x‖) (ENNReal.ofReal t) dv
structure Acts {N:ℕ} (a:R) (w:R→R) (T:Op N):Prop where
 sym:T.toLinearMap.IsSymmetric
 cp:IsCompactOperator T
 act:∀f:H N,∀ᵐ x∂dv,(T f).val x=
  √(w ‖x‖)*∫y:X N,rK N a (x-y)*√(w ‖y‖)*f.val y
def One {N:ℕ} (f:H N):Prop:=
 ∃S:Set (X N),(∀ᵐ x∂dv,x∈S)∧
  ∀x∈S,∀y∈S,‖x‖<‖y‖→f.val x<0→0<f.val y→False
def Neg {N:ℕ} (T:Op N):=Spectral079.Gal.Negative (ContinuousLinearMap.id R (H N)-T)
def Moment {N:ℕ} (p q:R) (u:R→R) (f:H N) (t:R):Prop:=
 let G:=fun x:X N=>u ‖x‖^t*√(wt p q u ‖x‖)*f.val x
 Integrable G dv∧(∫x,G x)=0
def Ch (N:ℕ) (a:R) (j:ℕ) (x y:R):=
 TF079Angular.c N (((N:R)-a)/2) 1 j*
 (min x y)^(2*(j:R)/N)*(max x y)^((a-(N:R)-2*j)/N)
def Sh (N:ℕ) (a:R) (M:ℕ) (x y:R):=
 ∑j∈Finset.range (M+1),Ch N a j x y
def Shift (N:ℕ) (a:R) (M:ℕ):Prop:=
 ∀ {l:ℕ} (x f:Fin l→R),(∀i,0<x i)→∀z:R,0≤z→
  (∑i,∑j,f i*Sh N a M (x i+z) (x j+z)*f j)≤
   ∑i,∑j,f i*Sh N a M (x i) (x j)*f j
open TfcTf000.OriginalPositiveInverse TfcTf000.BoundaryScalar in
lemma ucont {P:Parameters} {u v:R→R} (hP:P.IsAdmissible)
  (hp:P.p<2) (U:Slide015.Full P u v):
  ContinuousOn u (Ici 0):=by
 have M:=boundary_strictMonoOn_le_two hp.le hP.q_gt_p
 have C:=branchInverse_continuousOn M
  (boundary_continuous_le_two hp.le hP.q_gt_p).continuousOn hP.q_gt_p
 rw[boundary_zero_p_lt_two hp hP.q_gt_p]at C
 refine (C.comp U.cts fun x X=>(U.vpos x X).le).congr fun r hr=>?_
 rw[caa,U.law r hr]
 exact (branchInverse_left M (U.pos r hr).le).symm
lemma weight {P:Parameters} {u v:R→R} (hP:P.IsAdmissible)
  (hp:P.p<2) (Q:P.q≤2*P.p) (A:P.alpha< min 2 (P.N:R))
  (U:Slide015.Full P u v):Wt P.N P.alpha (wt P.p P.q u):=by
 have h1:=hP.p_gt_one
 have h2:=hP.q_gt_p
 have hp0:0<P.p:=by linarith
 have h (r:R) (hr:r∈Ici (0:R)):
   0<2-P.p+(P.q-P.p)*(u r)^(P.q-2):=
  aP (sp hp) (mP (sp h2) (rP (U.pos r hr) _))
 have hw (r:R) (hr:r∈Ici (0:R)):0<wt P.p P.q u r:=
  dP (mP hp0 (rP (U.pos r hr) _)) (h r hr)
 have C:=ucont hP hp U
 have hc':ContinuousOn (wt P.p P.q u) (Ici (0:R)):=by
  have cc (d:R):ContinuousOn (fun x=>(u x)^d) (Ici (0:R)):=
   C.rpow_const fun r hr=>Or.inl (U.pos r hr).ne'
  exact (continuousOn_const.mul (cc _)).div
   (continuousOn_const.add (continuousOn_const.mul (cc _))) fun r hr=>(h r hr).ne'
 refine ⟨hP.1,hP.alpha_pos,A,hw,?_,hc',?_⟩
 ·have eq (r:R) (hr:r∈Ici (0:R)):P.p/wt P.p P.q u r=
    (2-P.p)*(u r)^(2-2*P.p)+(P.q-P.p)*(u r)^(P.q-2*P.p):=by
   have h0:=U.pos r hr
   unfold wt
   rw[div_div_eq_mul_div,mul_div_mul_left _ _ hp0.ne',add_div,mdA,
    ←Real.rpow_sub h0,show P.q-2-(2*P.p-2)=P.q-2*P.p by ring,
    show 2-2*P.p= -(2*P.p-2) by ring,Real.rpow_neg h0.le,div_eq_mul_inv]
  intro x hx y Y hxy
  have hu':=U.anti hx Y hxy
  apply lng
  intro hi
  have E:=div_le_div_of_nonneg_left hp0.le (hw x hx) hi
  rw[eq y Y,eq x hx]at E
  exact E.not_gt (add_lt_add_of_lt_of_le
   (tL (Real.rpow_lt_rpow_of_neg (U.pos y Y) hu' (by linarith))
    (sp hp))
   (mL (Real.rpow_le_rpow_of_nonpos (U.pos y Y) hu'.le
    (snp Q)) (sp h2).le))
 ·let t:=1/(P.p-1)
  have T:1<t:=(one_lt_div (sp h1)).mpr (by linarith)
  have hn:=hP.N_pos_real
  have hpa:=(divLT hn).mp hP.2.2.2.1
  refine ⟨t,T,(div_lt_div_iff₀ (sp h1) hP.alpha_pos).mpr (by linarith),?_⟩
  have M:=SolutionRegularity.absPow_memLp (a:=2*P.p-2) U.L2.aestronglyMeasurable
   (zero_lt_one.trans T) (by
    have e:(2*P.p-2)*t=2:=by unfold t;field_simp
    rw[e]
    change Integrable (fun x:X P.N=> |u ‖x‖|^(2:R)) dv
    simpa only[Real.rpow_two,sq_abs]using U.L2.integrable_sq)
  have hm':Continuous (fun x:X P.N=>wt P.p P.q u ‖x‖):=
   hc'.comp_continuous continuous_norm fun x=>nN x
  refine M.of_le_mul (c:=P.p/(2-P.p)) hm'.aestronglyMeasurable ?_
  filter_upwards with x
  have hx:=U.pos ‖x‖ (nN x)
  rw[nabs,absP (hw _ (nN x)),nabs]
  unfold absPow wt
  rw[absP hx,absP (rP hx _),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mP hp0 (rP hx _)).le
   (sp hp) (aR (mP (sp h2)
    (rP hx _)).le)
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
 have H:=higher (zero_lt_one.trans T) htr h (C:=w 0) fun x=>
  ⟨hw.pos _ (nN _),hw.anti.antitoneOn (mem_Ici.mpr le_rfl) (nN _) (nN _)⟩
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
 have hb:∀ᵐ x∂μ,‖√(w ‖x‖)‖≤√(w 0):=by
  filter_upwards with x
  rw[n0 (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hw.anti.antitoneOn (mem_Ici.mpr le_rfl) (nN x) (nN x))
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
namespace Morse
open Spectral079
variable {Y:Type} [MeasurableSpace Y] {μ:Measure Y}
 {a b:Y→R} {B:R}
def I (μ:Measure Y) (a b:Y→R) (k t:R):=
 ∫x,a x*(1+t*b x)^k∂μ
def J (μ:Measure Y) (a b:Y→R) (k t:R):=
 ∫x,a x*((1+t*b x)^(k-1)*b x)∂μ
lemma power (A:Integrable a μ) (hp:∀x,0≤a x)
  (hb:AEMeasurable b μ) (hB:0≤B) (H:∀ᵐ x∂μ, |b x| ≤B) (k:R):
  (∀ᶠ t in 𝓝 (0:R),HasDerivAt (I μ a b k) (k*J μ a b k t) t)∧
  HasDerivAt (J μ a b k) ((k-1)*∫x,a x*b x^2∂μ) 0:=by
 let ν:=μ.withDensity (fun x=>ENNReal.ofReal (a x))
 let:IsFiniteMeasure ν:=isFiniteMeasure_withDensity (by
  rw[←ofReal_integral_eq_lintegral_ofReal A (aa μ hp)]
  exact ofn)
 have V:=withDensity_absolutelyContinuous μ (fun x=>ENNReal.ofReal (a x))
 have E (f:Y→R):(∫x,f x∂ν)=∫x,a x*f x∂μ:=by
  rw[integral_withDensity_eq_integral_toReal_smul₀ A.aemeasurable.ennreal_ofReal
   (aa μ fun _=>ENNReal.ofReal_lt_top)]
  simp only[tof (hp _),smm]
 have d (r t:R) (T: |t| <1/(2*(B+1))) (g:Y→R) (G:AEMeasurable g μ)
   (M:R) (hM:0≤M) (hgm:∀ᵐ x∂μ, |g x| ≤M):=
  chain_deriv (μ:=ν) (ρ:=fun _=>1) (g:=fun x=>x^r)
   (g':=fun x=>r*x^(r-1)) zero_lt_one hB hM
   (b:=1) (aa _ fun _=>⟨le_rfl,le_rfl⟩)
   (H.filter_mono V.ae_le) (hgm.filter_mono V.ae_le)
   aemeasurable_const (hb.mono_ac V) (G.mono_ac V)
   (by fun_prop) (by fun_prop) (fun _ Z=>Real.hasDerivAt_rpow_const (.inl Z.ne'))
   (continuousOn_const.mul (continuousOn_id.rpow_const (fun _ X=> .inl (ne_of_gt X)))) t T
 constructor
 ·have h:∀ᶠ t:R in 𝓝 0, |t| <1/(2*(B+1)):=
   continuous_abs.continuousAt.eventually (gnh (by rw[abs_zero];positivity))
  filter_upwards[h]with t T
  have h':=d k t T (fun _=>1) aemeasurable_const 1 zero_le_one (by simp)
  simp only[mO,mA k,imul]at h'
  simp only[E]at h'
  exact h'
 ·have h':=d (k-1) 0 (by rw[abs_zero];positivity) b hb B hB H
  simp only[zm,aZ,Real.one_rpow,mO,mA (k-1),←sq,imul]at h'
  simp only[E]at h'
  exact h'
def cost (μ:Measure Y) (p q:R) (a c b:Y→R) (t:R):=
 I μ a b (2/p) t/2+I μ c b (q/p) t/q
variable {P:Parameters} {U:Profile P.N} {w:R→R} {T:Op P.N}
 {r f:H P.N} {h:Profile P.N}
lemma pay (ht:Acts P.alpha w T) (e:∀ᵐ x∂dv,
  |U x|^P.p=√(w ‖x‖)*r.val x):
  interaction P U=inner R r (T r):=by
 change (∫x,(∫y,rK P.N P.alpha (x-y)*|U y|^P.p)*|U x|^P.p)=
  inner R r.val (T r).val
 rw[iL2]
 apply ic
 filter_upwards[e,ht.act r]with x X hx'
 rw[ia,X,hx']
 have E:(∫y,rK P.N P.alpha (x-y)*|U y|^P.p)=
   ∫y,rK P.N P.alpha (x-y)*√(w ‖y‖)*r.val y:=by
  apply ic
  filter_upwards[e]with y Y
  rw[Y,mA]
 rw[E]
 ring
def wave (P:Parameters) (U h:Profile P.N) (t:R) (x:X P.N):=
 U x*(1+t*h x)^(P.p⁻¹)
lemma trial (hp:0<P.p) (hu:AdmissibleFunction P U) (hn:NonzeroAE U)
  (H:AEMeasurable h dv) (hB:0≤B) (hb:∀ᵐ x∂dv, |h x| ≤B)
  {t:R} (T: |t| <1/(2*(B+1))):
  let z:=wave P U h t
  (AdmissibleFunction P z∧NonzeroAE z)∧
   localEnergy P z=cost dv P.p P.q (absPow 2 U) (absPow P.q U) h t∧
   ∀ᵐ x∂dv, |z x|^P.p= |U x|^P.p*(1+t*h x):=by
 intro z
 have hp':∀ᵐ x∂dv,0<1+t*h x∧1+t*h x≤2:=by
  filter_upwards[hb]with x X
  have h1:=variation_bound zero_lt_one hB (b:=1) ⟨le_rfl,le_rfl⟩ X T
  constructor<;>linarith [h1.1,h1.2]
 have Z:AEMeasurable z dv:=by
  have M:AEMeasurable U dv:=hu.1.aemeasurable
  unfold z wave
  exact M.mul ((aemeasurable_const.add (H.const_mul t)).pow_const _)
 have M {s:ENNReal} (S:MemLp U s dv):MemLp z s dv:=by
  refine S.of_le_mul (c:=2^(P.p⁻¹)) Z.aestronglyMeasurable ?_
  filter_upwards[hp']with x X
  unfold z wave
  rw[norm_mul,mC]
  exact mR (by
   rw[n0 ((rP X.1 _).le)]
   exact rle X.1.le X.2 (inv_nonneg.mpr hp.le)) (nN _)
 have hpw (k:R):∀ᵐ x∂dv, |z x|^k= |U x|^k*(1+t*h x)^(k/P.p):=by
  filter_upwards[hp']with x X
  simp only[z,wave,abs_mul,absP (rP X.1 _)]
  rw[Real.mul_rpow (absN _) (rP X.1 _).le,
   ←Real.rpow_mul X.1.le,div_eq_inv_mul]
 refine ⟨⟨⟨M hu.1,M hu.2⟩,?_⟩,?_,?_⟩
 ·intro E
  apply hn
  filter_upwards[E,hp']with x X hx'
  exact (mul_eq_zero.mp X).resolve_right (rP hx'.1 _).ne'
 ·change (∫x, |z x|^2)/2+(∫x, |z x|^P.q)/P.q=_
  simp_rw[←Real.rpow_two]
  rw[ic (hpw 2),ic (hpw _)]
  rfl
 ·simpa only[div_self hp.ne',Real.rpow_one]using hpw P.p
structure Law (P:Parameters) (U:Profile P.N) (w:R→R)
  (T:Op P.N) (r:H P.N):Prop where
 hg:IsGroundState P U
 ht:Acts P.alpha w T
 dens:∀ᵐ x∂dv, |U x|^P.p=√(w ‖x‖)*r.val x
 lin:∀ᵐ x∂dv,r.val x*(T r).val x=absPow 2 U x+absPow P.q U x
 sqr:∀ᵐ x∂dv,r.val x^2=
  (2/P.p-1)*absPow 2 U x+(P.q/P.p-1)*absPow P.q U x
lemma local_d (s:Law P U w T r) (H:AEMeasurable h dv)
  (hB:0≤B) (hb:∀ᵐ x∂dv, |h x| ≤B)
  (E:∀ᵐ x∂dv,f.val x=r.val x*h x)
  (ht:inner R f (T r)=0):
  HasDerivWithinAt (fun t=>cost dv P.p P.q (absPow 2 U) (absPow P.q U) h
   (√t)) (‖f‖^2/(2*P.p)) (Ioi 0) 0:=by
 have a:=s.hg.isAdmissible
 have i:=s.hg.isSolution.1
 have ha:Integrable (absPow 2 U) dv:=i.absPow_integrable_between a le_rfl a.q_gt_two.le
 have C:Integrable (absPow P.q U) dv:=i.localLq_integrable a.q_pos
 let p:=P.p
 let q:=P.q
 let A:=absPow 2 U
 let D:=absPow P.q U
 have hp:0<p:=a.p_pos
 have Q:0<q:=a.q_pos
 have non (k:R) (x:X P.N):0≤absPow k U x:=rn (absN _) _
 obtain ⟨ua,va⟩:=power ha (non _) H hB hb (2/p)
 obtain ⟨uc,vc⟩:=power C (non _) H hB hb (q/p)
 let F t:=(J dv A h (2/p) t+J dv D h (q/p) t)/p
 have hd:∀ᶠ t in 𝓝 (0:R),HasDerivAt (cost dv p q A D h) (F t) t:=by
  filter_upwards[ua,uc]with t h1 h₂
  exact ((h1.div_const 2).add (h₂.div_const q)).congr_deriv (by unfold F A D;field_simp)
 have e:F 0=0:=by
  simp only[F,J,zm,aZ,Real.one_rpow,om,div_eq_zero_iff,hp.ne',or_false]
  have hb':∀ᵐ x∂dv,‖h x‖≤B:=by simpa only[nabs]
  unfold A D
  rw[←integral_add (ha.mul_bdd H.aestronglyMeasurable hb')
   (C.mul_bdd H.aestronglyMeasurable hb'),←ht]
  change _=inner R f.val (T r).val
  rw[iL2]
  apply ic
  filter_upwards[s.lin,E]with x hx Y
  rw[ia,Y,←add_mul,←hx]
  ring
 apply (sqrt_parameter e hd ((va.add vc).div_const p)).congr_deriv
 have h2:(2/p-1)*(∫x,A x*h x^2)+(q/p-1)*(∫x,D x*h x^2)=‖f‖^2:=by
  have hb':∀ᵐ x∂dv,‖h x^2‖≤B^2:=by
   filter_upwards[hb]with x hx
   simpa only[norm_pow,nabs]using pow_le_pow_left₀ (absN _) hx 2
  have M:AEStronglyMeasurable (fun x=>h x^2) dv:=(H.pow_const _).aestronglyMeasurable
  unfold A D
  rw[←imul,←imul,←integral_add ((ha.mul_bdd M hb').const_mul _)
   ((C.mul_bdd M hb').const_mul _),show ‖f‖=‖f.val‖ from rfl,norm_sq_integral]
  apply ic
  filter_upwards[s.sqr,E]with x hx Y
  rw[Y,mul_pow,hx]
  unfold p q
  ring
 rw[←h2]
 unfold p q A D
 ring
lemma tangent (s:Law P U w T r) (hh:AEMeasurable h dv)
  (hB:0≤B) (hb:∀ᵐ x∂dv, |h x| ≤B)
  (E:∀ᵐ x∂dv,f.val x=r.val x*h x)
  (ht:inner R f (T r)=0):
  0≤ inner R f ((ContinuousLinearMap.id R (H P.N)-T) f):=by
 let C t:=cost dv P.p P.q (absPow 2 U) (absPow P.q U) h (√t)
 let z t:=wave P U h (√t)
 have a:=s.hg.isAdmissible
 have u:=s.hg.isPohozaevCompetitor
 have et:∀ᶠ t in 𝓝[>] (0:R), |√t| <1/(2*(B+1)):=
  ((Real.continuous_sqrt.abs.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
   (gnh (by rw[Real.sqrt_zero,abs_zero];positivity))
 have e:=et.mono fun t h'=>trial a.p_pos u.1 u.2.1 hh hB hb h'
 have hc:=(hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.mpr le_rfl)).mp
  (local_d s hh hB hb E ht)
 change Tendsto (fun t=> slope C 0 t) _ _ at hc
 simp only[slope_def_field,sZ]at hc
 have h0:C 0=localEnergy P U:=by
  simp only[C,cost,I,Real.sqrt_zero,zm,aZ,Real.one_rpow,mO,
   absPow,Real.rpow_two,localEnergy,massL2,localLq,lebesgue]
 have H:0≤‖f‖^2/(2*P.p)-inner R f (T f)/(2*P.p):=by
  refine s.hg.normalized_first_variation_nonnegative (w:=z) (m:=id)
   (e.mono fun _ X=>X.1) self_mem_nhdsWithin nhdsWithin_le_nhds
   (hc.congr' (e.mono fun t X=>by dsimp;rw[X.2.1,←h0])) ?_
  apply tc.congr'
  filter_upwards[e,self_mem_nhdsWithin]with t h' ht0
  have eq:interaction P (z t)=inner R (r+√t•f) (T (r+√t•f)):=by
   apply pay s.ht
   filter_upwards[h'.2.2,s.dens,E,Lp.coeFn_add r.val (√t•f.val),
    lps (√t) f.val]with x X Y hy' h1 h2
   change |wave P U h (√t) x|^P.p=_*(r.val+√t•f.val) x
   rw[X,Y,h1,Pi.add_apply,h2,psm,smm,hy']
   ring
  have h0':=mem_Ioi.mp ht0
  rw[eq,symmetric_expand T s.ht.sym,ht,pay s.ht s.dens,sqt h0'.le]
  simp[h0'.ne']
 rw[←sub_div,le_div_iff₀ (mP two_pos a.p_pos),zm]at H
 simpa only[sub_apply,ContinuousLinearMap.id_apply,isr,real_inner_self_eq_norm_sq]
  using H
lemma dense {N:ℕ} (r f:H N):
  ∃g:ℕ→H N,Tendsto g atTop (𝓝 f)∧
   ∀k,∀ᵐ x∂dv, |(g k).val x/r.val x| ≤(k:R):=by
 let S n:={x | |f.val x/r.val x| ≤(n:ℕ)}
 have M (k):MeasurableSet (S k):=measurableSet_le
  ((Lp.stronglyMeasurable f.val).measurable.div (Lp.stronglyMeasurable r.val).measurable).abs
  measurable_const
 have h k:=(lpm f.val).indicator (M k).nullMeasurableSet
 have hr k:(h k).toLp _∈radial dv:=by
  obtain ⟨a,A⟩:=f.property
  obtain ⟨b,B⟩:=r.property
  refine ⟨fun s=> if |a s/b s| ≤(k:R) then a s else 0,?_⟩
  filter_upwards[(h k).coeFn_toLp,A,B]with x X Y Z
  simp only[X,S,indicator,mem_ofPred_eq,Y,Z]
 let g k:H N:=⟨_,hr k⟩
 refine ⟨g,?_,?_⟩
 ·have hm':Antitone (fun k=>(S k)ᶜ):=
   fun i j h=>compl_subset_compl.mpr fun x X=>le_trans (show |f.val x/r.val x| ≤(i:R) from X) (Nat.cast_le.mpr h)
  have hh:(⋂ k,(S k)ᶜ)= ∅:=by
   ext x
   simp only[mem_iInter,mem_compl_iff,not_forall,not_not,iff_false,notMem_empty]
   exact ⟨_,Nat.le_ceil |f.val x/r.val x|⟩
  have T:=hm'.tendsto_setIntegral (fun k=>(M k).compl) (lpm f.val).integrable_sq.integrableOn
  rw[hh,setIntegral_empty]at T
  have E k:‖(g k).val-f.val‖^2=∫x in (S k)ᶜ,f.val x^2:=by
   rw[norm_sq_integral,←integral_indicator (M k).compl]
   apply ic
   filter_upwards[Lp.coeFn_sub (g k).val f.val,(h k).coeFn_toLp]with x X Y
   rw[X,psb,show (g k).val x=(S k).indicator f.val x from Y]
   by_cases e:x∈S k<;> simp[e]
  rw[tendsto_subtype_rng,tendsto_iff_norm_sub_tendsto_zero]
  simpa only[Function.comp_def,←E,Real.sqrt_sq (nN _),Real.sqrt_zero]using T.sqrt
 ·intro k
  filter_upwards[(h k).coeFn_toLp]with x X
  rw[show (g k).val x=(S k).indicator f.val x from X]
  by_cases e:x∈S k
  ·rwa[imem e]
  simp[e]
lemma all_tangent (s:Law P U w T r) (hr:∀ᵐ x∂dv,0<r.val x)
  (ht:inner R f (T r)=0):
  0≤ inner R f ((ContinuousLinearMap.id R (H P.N)-T) f):=by
 have hn:0< inner R r (T r):=by
  rw[←pay s.ht s.dens]
  exact s.hg.isPohozaevCompetitor.interaction_pos s.hg.isAdmissible
 obtain ⟨g,G,hb⟩:=dense r f
 let c k:=inner R (g k) (T r)/inner R r (T r)
 let v k:=g k-c k•r
 have V:Tendsto v atTop (𝓝 f):=by
  have h:Tendsto c atTop (𝓝 0):=by
   simpa only[ht,zero_div,c] using
    (G.inner (tc (x:=T r))).div_const (inner R r (T r))
  simpa only[v,zero_smul,sZ]using G.sub (h.smul (tc (x:=r)))
 let L:=ContinuousLinearMap.id R (H P.N)-T
 refine ge_of_tendsto (V.inner (L.continuous.continuousAt.tendsto.comp V)) ?_
 filter_upwards with k
 let h x:=(g k).val x/r.val x-c k
 refine tangent (f:=v k) (h:=h) (B:=(k:R)+|c k|) s
  (((lpm _).aemeasurable.div (lpm _).aemeasurable).sub aemeasurable_const)
  (by positivity) ?_ ?_ ?_
 ·filter_upwards[hb k]with x X using
   (abs_sub _ _).trans (add_le_add_left X _)
 ·filter_upwards[hr,Lp.coeFn_sub (g k).val (c k•r.val),lps (c k) r.val]
   with x X h1 h2
  change ((g k).val-c k•r.val) x=_
  rw[h1,psb,h2,psm,smm]
  unfold h
  field_simp
 ·rw[show v k=g k-c k•r from rfl,inner_sub_left]
  exact sub_eq_zero.mpr ((real_inner_smul_left r (T r) (c k)).trans (dm _ hn.ne')).symm
lemma scalar {p q u s:R} (hp:0<p) (hp':p<2) (Q:p<q)
  (U:0<u) (S:0< s)
  (hw:s^2=p*u^(2*p-2)/(2-p+(q-p)*u^(q-2))):
  let W:=u^p/s
  let a:=u^(2-p)*s
  let b:=u^(q-p)*s
  W=(2/p-1)*a+(q/p-1)*b∧W*a=u^(2:R)∧W*b=u^q:=by
 have h (k:R):u^p/s*(u^(k-p)*s)=u^k:=by
  rw[Real.rpow_sub U]
  field_simp
 refine ⟨(div_eq_iff S.ne').mpr ?_,h _,h _⟩
 have d:=aP (sp hp') (mP (sp Q) (rP U (q-2)))
 symm
 calc
  _=u^(2-p)*s^2*(2-p+(q-p)*u^(q-2))/p:=by
   rw[show q-p=q-2+(2-p) by ring,rA U]
   field_simp
   ring
  _=u^(2-p)*u^(2*p-2):=by rw[hw];field_simp
  _=_:=by rw[←rA U,show 2-p+(2*p-2)=p by ring]
def co (P:Parameters) (u:R→R) (k:R) (x:X P.N):=
 u ‖x‖^k*√(wt P.p P.q u ‖x‖)
lemma build {u v:R→R} (hp:P.p<2) (U:Slide015.Full P u v)
  (G:IsGroundState P (fun x=>u ‖x‖))
  (hw:Wt P.N P.alpha (wt P.p P.q u)) (ht:Acts P.alpha (wt P.p P.q u) T):
  ∃r,Law P (fun x=>u ‖x‖) (wt P.p P.q u) T r∧
   (∀ᵐ x∂dv,0<r.val x)∧
   ∀ᵐ x∂dv,r.val x=
    (2/P.p-1)*co P u (2-P.p) x+(P.q/P.p-1)*co P u (P.q-P.p) x∧
    (T r).val x=co P u (2-P.p) x+co P u (P.q-P.p) x:=by
 let V (x:X P.N):=u ‖x‖
 let s (x:X P.N):=√(wt P.p P.q u ‖x‖)
 let W x:=V x^P.p/s x
 let a:=co P u (2-P.p)
 let b:=co P u (P.q-P.p)
 have pu (x:X P.N):0<V x:=U.pos _ (nN x)
 have ps (x:X P.N):0< s x:=rtP (hw.pos _ (nN x))
 have C:=G.isAdmissible
 have eq (x):W x=(2/P.p-1)*a x+(P.q/P.p-1)*b x∧
   W x*a x=absPow 2 V x∧W x*b x=absPow P.q V x:=by
  simp only[absPow,absP (pu x)]
  exact scalar C.p_pos hp C.q_gt_p (pu x) (ps x) (sqt (hw.pos _ (nN x)).le)
 have e (x):W x^2=(2/P.p-1)*absPow 2 V x+(P.q/P.p-1)*absPow P.q V x:=by
  rw[←(eq x).2.1,←(eq x).2.2]
  linear_combination W x*(eq x).1
 have hR:MemLp W 2 dv:=by
  have M:Measurable W:=((U.bounded.comp measurable_norm).pow_const _).div (C11.measurable hw).sqrt
  apply (memLp_two_iff_integrable_sq M.aestronglyMeasurable).mpr
  simp_rw[e]
  have h:=G.isSolution.1
  exact ((h.absPow_integrable_between C le_rfl C.q_gt_two.le).const_mul _).add
   ((h.localLq_integrable C.q_pos).const_mul _)
 let r:H P.N:=⟨hR.toLp W,fun y=>u y^P.p/√(wt P.p P.q u y),hR.coeFn_toLp⟩
 have hr:∀ᵐ x∂dv,r.val x=W x:=hR.coeFn_toLp
 have h0:∀ᵐ x∂dv,V x^P.p=s x*r.val x:=by
  filter_upwards[hr]with x hx
  rw[hx,show W x=V x^P.p/s x from rfl,md _ (ps x).ne']
 have h1:∀ᵐ x∂dv,(T r).val x=a x+b x:=by
  filter_upwards[ht.act r]with x hx
  have hi:(∫y,rK P.N P.alpha (x-y)*s y*r.val y)=v ‖x‖:=by
   rw[U.potential]
   apply ic
   filter_upwards[h0]with y Y
   rw[mA,←Y]
  rw[hx,hi,U.law _ (nN x)]
  unfold a b co
  ring
 refine ⟨r,⟨G,ht,?_,?_,?_⟩,?_,?_⟩
 ·filter_upwards[h0]with x hx
  rw[absP (pu x)]
  exact hx
 ·filter_upwards[hr,h1]with x hx Y
  rw[hx,Y,mul_add,(eq x).2.1,(eq x).2.2]
 ·filter_upwards[hr]with x hx using (congrArg (·^(2:ℕ)) hx).trans (e x)
 ·filter_upwards[hr]with x hx
  rw[hx]
  exact dP (rP (pu _) _) (ps _)
 ·filter_upwards[hr,h1]with x hx Y using ⟨hx.trans (eq x).1,Y⟩
lemma conclude {a b:Profile P.N} (Q:P.q≤2*P.p)
  (s:Law P U w T r) (hr:∀ᵐ x∂dv,0<r.val x)
  (ha:Measurable a) (hb:Measurable b) (pa:∀x,0<a x) (pb:∀x,0<b x)
  (E:∀ᵐ x∂dv,r.val x=(2/P.p-1)*a x+(P.q/P.p-1)*b x∧
   (T r).val x=a x+b x):
  Neg T∧∀f:H P.N,T f=f→
   (Integrable (fun x=>a x*f.val x) dv∧(∫x,a x*f.val x)=0)∧
   (Integrable (fun x=>b x*f.val x) dv∧(∫x,b x*f.val x)=0):=by
 have h (x):=(pa x).trans (lt_add_of_pos_right (a x) (pb x))
 have ma:MemLp a 2 dv:=by
  apply (lpm (T r).val).mono ha.aestronglyMeasurable
  filter_upwards[E]with x X
  rw[X.2,n0 (pa x).le,n0 (h x).le]
  exact aR (pb x).le
 have mb:MemLp b 2 dv:=by
  apply (lpm (T r).val).mono hb.aestronglyMeasurable
  filter_upwards[E]with x X
  rw[X.2,n0 (pb x).le,n0 (h x).le]
  exact le_add_of_nonneg_left (pa x).le
 let A:=moment (H P.N) a ma
 let B:=moment (H P.N) b mb
 let L:=ContinuousLinearMap.id R (H P.N)-T
 have S:L.toLinearMap.IsSymmetric:=LinearMap.IsSymmetric.id.sub s.ht.sym
 have ec (x:H P.N):inner R x (T r)=(A+B) x:=by
  have ht:=pairing_of_ae (H P.N) ma mb 1 1 (T r)
   (E.mono fun y Y=>by simpa only[om]using Y.2) x
  simpa only[om,lad,A,B]using ht
 have eh (x:H P.N):inner R x (L r)=(2/P.p-2)*A x+(P.q/P.p-2)*B x:=by
  have e:inner R x r=(2/P.p-1)*A x+(P.q/P.p-1)*B x:=
   pairing_of_ae (H P.N) ma mb _ _ r (E.mono fun _ Y=>Y.1) x
  change inner R x (r-T r)=_
  rw[isr,e,ec,lad]
  ring
 have C:=s.hg.isAdmissible
 have hp:=C.p_pos
 have hn:inner R r (L r)<0:=by
  have fa:0<A r:=moment_pos _ (NeZero.ne _) a ma (aa _ pa) r hr
  have fb:0<B r:=moment_pos _ (NeZero.ne _) b mb (aa _ pb) r hr
  rw[eh]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos
   (sub_neg.mpr ((divLT hp).mpr (by linarith [C.p_gt_one]))) fa)
   (mul_nonpos_of_nonpos_of_nonneg (snp ((div_le_iff₀ hp).mpr Q)) fb.le)
 have htan (x:H P.N) (X:(A+B) x=0):0≤ inner R x (L x):=
  all_tangent s hr ((ec x).trans X)
 refine ⟨Gal.of_index (L:=L) S ⟨r,hn⟩ (negative_rank_one _ _ htan),?_⟩
 intro x X
 have hne:=(div_lt_div_of_pos_right C.q_gt_two hp).ne
 have Z:L.toLinearMap x=0:=sub_eq_zero.mpr X.symm
 obtain ⟨e1,e2⟩:=two_null_moments hne A B L.toLinearMap S htan r hn eh x Z
 exact ⟨⟨ma.integrable_mul (lpm _),(moment_apply _ _ ma x).symm.trans e1⟩,
  ⟨mb.integrable_mul (lpm _),(moment_apply _ _ mb x).symm.trans e2⟩⟩
end Morse
lemma morse {P:Parameters} {u v:R→R} (hp:P.p<2) (Q:P.q≤2*P.p)
  (U:Slide015.Full P u v) (G:IsGroundState P (fun x=>u ‖x‖))
  {T:Op P.N} (hw:Wt P.N P.alpha (wt P.p P.q u))
  (ht:Acts P.alpha (wt P.p P.q u) T):
  Neg T∧∀f:H P.N,T f=f→
   Moment P.p P.q u f (2-P.p)∧Moment P.p P.q u f (P.q-P.p):=by
 obtain ⟨r,s,hr,E⟩:=Morse.build hp U G hw ht
 have M (k):Measurable (Morse.co P u k):=
  ((U.bounded.comp measurable_norm).pow_const k).mul
   ((hw.cont.comp_continuous continuous_norm fun x:X P.N=>nN x).sqrt.measurable)
 have h (k) (x:X P.N):0<Morse.co P u k x:=
  mP (rP (U.pos _ (nN x)) _)
   (rtP (hw.pos _ (nN x)))
 exact Morse.conclude Q s hr (M _) (M _) (h _) (h _) E
namespace VolShift
open Real
variable {l:ℕ}
abbrev Vec (l:ℕ):=Fin l→R
def q (f:Vec l) (K:Fin l→Vec l):=
 ∑i,∑j,f i*K i j*f j
lemma qmul (f:Vec l) (v:R) (K:Fin l→Vec l):
  q f (fun i j=>v*K i j)=v*q f K:=by
 simp only[q,msum,mLC,mA]
lemma qint (f:Vec l) (μ:Measure R) (K:R→Fin l→Fin l→R)
  (h:∀i j,Integrable (fun t=>K t i j) μ):
  q f (fun i j=>∫t,K t i j∂μ)=∫t,q f (K t)∂μ:=by
 have hi (i j):=((h i j).const_mul (f i)).mul_const (f j)
 unfold q
 rw[integral_finsetSum _ (fun i _=> integrable_finsetSum _ fun j _=>hi i j)]
 exact sc rfl fun i _=>by
  rw[integral_finsetSum _ (fun j _=>hi i j)]
  simp only[integral_mul_const,imul]
def blk (v d b x y:R):=v*min x y^b*max x y^(-d-b-1)
def lam (d b:R):=b+(d+1)/2
def ray (d b x:R):=
 (Ioc 0 x).indicator (fun t=>lam d b*x^(-d-b-1)*t^(lam d b-1/2))
lemma gram (f:Vec l) (g:Fin l→R→R) {K:Fin l→Vec l}
  (h:∀i j,Integrable (fun t=>g i t*g j t) dv∧
   (∫t,g i t*g j t)=K i j):0≤q f K:=by
 rw[show K=_ from funext fun i=>funext fun j=>(h i j).2.symm,
  qint f dv (fun t i j=>g i t*g j t) (fun i j=>(h i j).1)]
 refine integral_nonneg fun t=>?_
 convert sN (∑i,f i*g i t) using 1
 simp only[q,sq,Finset.sum_mul_sum,mLC,mC]
variable {D p r x y:R}
lemma hit (hp:0<lam D p) (hr:0<lam D r) (X:0<x) (h:x≤y):
  Integrable (fun t=>ray D p x t*ray D r y t) dv∧
  (∫t,ray D p x t*ray D r y t)=
   lam D p/(lam D p+lam D r)*blk (lam D r) D r x y:=by
 have Y:=X.trans_le h
 have e:(fun t=>ray D p x t*ray D r y t)=(Ioc 0 x).indicator
   (fun t=>(lam D p*x^(-D-p-1)*(lam D r*y^(-D-r-1)))*
    t^(lam D p+lam D r-1)):=by
  funext t
  by_cases T:t∈Ioc 0 x
  ·simp only[ray,imem T,
    imem (show t∈Ioc 0 y from ⟨T.1,T.2.trans h⟩)]
   rw[show lam D p+lam D r-1=(lam D p-1/2)+(lam D r-1/2) by ring,
    rpow_add T.1]
   ring
  simp[ray,T]
 have S:=aP hp hr
 have H:(∫t,ray D p x t*ray D r y t)=
   lam D p/(lam D p+lam D r)*blk (lam D r) D r x y:=by
  rw[e,integral_indicator measurableSet_Ioc,imul,
   ←intervalIntegral.integral_of_le X.le,integral_rpow (Or.inl (by linarith)),
   sub_add_cancel,zero_rpow S.ne',sZ,blk,minEL h,maxER h]
  rw[show x^r=x^(-D-p-1)*x^(lam D p+lam D r) by
   rw[←rpow_add X];unfold lam;ring_nf]
  ring
 refine ⟨iNz ?_,H⟩
 rw[H,blk,minEL h,maxER h]
 positivity
def val (x f:Vec l) (d b:R):=q f (fun i j=>blk (lam d b) d b (x i) (x j))
lemma combo (x f:Vec l) (X:∀i,0<x i)
  (hp:0<lam D p) (hr:0<lam D r) (s:R):
  0≤(1/2-s*lam D r/(lam D p+lam D r))*val x f D p+
    (s^2/2-s*lam D p/(lam D p+lam D r))*val x f D r:=by
 have plus (a b:Fin l→Vec l):
   q f a+q f b=q f (fun i j=>a i j+b i j):=by
  simp only[q,mul_add,add_mul,Finset.sum_add_distrib]
 unfold val
 rw[←qmul,←qmul,plus]
 apply gram f (fun i t=>ray D p (x i) t-s*ray D r (x i) t)
 intro i j
 wlog h:x i≤x j generalizing i j
 ·simpa only[blk,min_comm (x j),max_comm (x j),mC (ray D p (x j) _-_) _] using
   this j i (le_of_not_ge h)
 obtain ⟨A,ea⟩:=hit hp hp (X i) h
 obtain ⟨B,eb⟩:=hit hp hr (X i) h
 obtain ⟨C,ec⟩:=hit hr hp (X i) h
 obtain ⟨hd,ed⟩:=hit hr hr (X i) h
 have e (a b c d:R):(a-s*b)*(c-s*d)=
   (a*c-s*(a*d))-(s*(b*c)-s^2*(b*d)):=by ring
 simp only[e]
 have h1:=A.sub (B.const_mul s)
 have h2:=(C.const_mul s).sub (hd.const_mul (s^2))
 refine ⟨h1.sub h2,?_⟩
 refine (integral_sub h1 h2).trans ?_
 simp only[psb]
 rw[integral_sub A (B.const_mul _),
  integral_sub (C.const_mul _) (hd.const_mul _)]
 simp only[imul,ea,eb,ec,ed]
 have e' {z:R} (Z:0<z):z/(z+z)=1/2:=by field_simp;ring
 rw[e' hp,e' hr,add_comm (lam D r) (lam D p)]
 ring
lemma nn (x f:Vec l) (X:∀i,0<x i)
  (hp:0<lam D p):0≤val x f D p:=by
 have h:=combo x f X hp hp 0
 simp at h
 linarith
lemma mono (x f:Vec l) (X:∀i,0<x i)
  (hr:0<lam D r) (h:lam D r≤lam D p):
  val x f D r≤val x f D p:=by
 rcases h.eq_or_lt with E|E
 ·unfold lam at E
  rw[add_right_cancel E]
 have S:=aP (hr.trans E) hr
 have C:=combo x f X (hr.trans E) hr 1
 field_simp at C
 exact le_of_mul_le_mul_left (a:=lam D p-lam D r) (by linarith) (sp E)
lemma blk_q (x f:Vec l) (v:R) (hp:0<lam D p):
  q f (fun i j=>blk v D p (x i) (x j))=v/lam D p*val x f D p:=by
 unfold val
 rw[←qmul]
 congr 1
 funext i j
 unfold blk
 field_simp
def d (N:ℕ) (a:R):=((N:R)-a)/N
def b (N j:ℕ):=2*(j:R)/N
def c (N:ℕ) (a:R):=TF079Angular.c N (((N:R)-a)/2) 1
def up (N:ℕ) (a:R) (j:ℕ):=blk
 (c N a j*(d N a+b N j)) (d N a) (b N j)
def dn (N:ℕ) (a:R) (j:ℕ):=blk
 (c N a j*b N j) (d N a) (b N j-1)
def down (N:ℕ) (a:R) (M:ℕ) (x y:R):=
 ∑j∈Finset.range (M+1),(up N a j x y-dn N a j x y)
variable {N:ℕ} {a:R}
lemma cp (hn:0<(N:R)) (A:a< min 2 (N:R)) (j:ℕ):0<c N a j:=
 cpA hn
  (by linarith [A.trans_le (minR _ _)]) (by linarith [A.trans_le (min_le_left _ _)])
  one_pos j
lemma crel (hn:0<(N:R)) (a:R) (j:ℕ):
  c N a (j+1)*b N (j+1)=
   c N a j*(d N a+b N j)*(d N a+b N (j+1)-1)/(b N j+1):=by
 unfold c b d
 rw[TF079Angular.c,TF079Angular.ratio]
 push_cast
 field_simp
 ring
lemma step (hn:2≤N) (A:0<a) (B:a< min 2 (N:R))
  (x f:Vec l) (X:∀i,0<x i) (j:ℕ):
  q f (fun i k=>dn N a (j+1) (x i) (x k))≤
  q f (fun i k=>up N a j (x i) (x k)):=by
 have h2:(2:R)≤N:=by exact_mod_cast hn
 have hn':0<(N:R):=by linarith
 have D:0<d N a:=dP (sp (B.trans_le (minR _ _))) hn'
 have hd':d N a<1:=by unfold d;rw[div_lt_one hn'];linarith
 have T:0<d N a+b N (j+1)-1:=by
  unfold d b
  push_cast
  field_simp
  linarith [B.trans_le (min_le_left _ _),Nat.cast_nonneg (α:=R) j]
 let U:=lam (d N a) (b N j)
 let V:=lam (d N a) (b N (j+1)-1)
 have hv:d N a+b N (j+1)-1≤V:=by unfold V lam;linarith
 have hv0:=T.trans_le hv
 have hvu:V≤U:=by
  unfold V U lam b
  push_cast
  field_simp
  linarith
 have hu0:=hv0.trans_le hvu
 have hu:U≤b N j+1:=by unfold U lam;linarith
 have C:=cp hn' B j
 have hb0:0≤b N j:=by unfold b;positivity
 have hp:0<c N a j*(d N a+b N j):=by positivity
 unfold dn up
 rw[blk_q x f _ hv0,blk_q x f _ hu0]
 refine mul_le_mul ?_ (mono x f X hv0 hvu) (nn x f X hv0) (div_nonneg hp.le hu0.le)
 rw[crel hn',div_div,div_le_div_iff₀ (by positivity) hu0]
 have h:=mul_le_mul hv hu hu0.le hv0.le
 rw[mC V]at h
 simpa only[mA]using mL h hp.le
lemma higher (hn:2≤N) (A:0<a) (B:a< min 2 (N:R))
  (x f:Vec l) (X:∀i,0<x i) (M:ℕ):
  0≤q f (fun i j=>down N a M (x i) (x j)):=by
 have bound (m:ℕ):q f (fun i j=>up N a m (x i) (x j))≤
   q f (fun i j=>down N a m (x i) (x j)):=by
  induction m with
  | zero=>
   simp[down,dn,blk,b]
  | succ m ih=>
   have h:=(step hn A B x f X m).trans ih
   simp only[q,down]at h ⊢
   simp only[sr (n:=m+1),mul_add,mul_sub,add_mul,sub_mul,
    Finset.sum_add_distrib,ssb]at h ⊢
   linarith only[h]
 refine le_trans ?_ (bound M)
 have hn':0<(N:R):=by exact_mod_cast (show 0<N by omega)
 have D:0<d N a:=dP (sp (B.trans_le (minR _ _))) hn'
 have hb0:0≤b N M:=by unfold b;positivity
 have U:0<lam (d N a) (b N M):=by unfold lam;positivity
 have C:=cp hn' B M
 unfold up
 rw[blk_q _ _ _ U]
 exact mN (by positivity) (nn _ _ X U)
lemma channel_deriv (N:ℕ) (a:R) (j:ℕ) {x y z:R}
  (X:0<x) (Y:0<y) (Z:0≤z):
  HasDerivAt (fun w=>Ch N a j (x+w) (y+w))
   (-(up N a j (x+z) (y+z)-dn N a j (x+z) (y+z))) z:=by
 have hp:0< min x y+z:=aPN (lt_min X Y) Z
 have Q:0< max x y+z:=aPN (X.trans_le (maxL _ _)) Z
 have h1:=((hasDerivAt_id' z).const_add (min x y)).rpow_const
  (p:=b N j) (Or.inl hp.ne')
 have h2:=((hasDerivAt_id' z).const_add (max x y)).rpow_const
  (p:=-d N a-b N j) (Or.inl Q.ne')
 unfold Ch up dn blk
 simp only[min_add_add_right,max_add_add_right]
 rw[show (a-(N:R)-2*j)/N= -d N a-b N j by unfold d b;ring,
  show -d N a-(b N j-1)-1= -d N a-b N j by ring]
 convert (h1.const_mul (c N a j)).mul h2 using 1
 ·rfl
 ring
lemma of_down (N:ℕ) (a:R) (M:ℕ)
  (h:∀ {l:ℕ} (x f:Vec l),(∀i,0<x i)→
   0≤q f (fun i j=>down N a M (x i) (x j))):Shift N a M:=by
 intro l x f X z Z
 let F:=fun w=>q f (fun i j=>Sh N a M (x i+w) (x j+w))
 suffices F z≤F 0 by simpa only[F,q,aZ]using this
 let D:=fun w=> -q f (fun i j=>down N a M (x i+w) (x j+w))
 have hd (w) (hw:0≤w):HasDerivAt F (D w) w:=by
  simp only[D,F,q,down,Sh,←sng,←neg_mul (_*_:R),←mul_neg]
  refine HasDerivAt.fun_sum fun i _=>HasDerivAt.fun_sum fun j _=>?_
  exact ((HasDerivAt.fun_sum fun k _=>channel_deriv N a k (X i) (X j) hw).const_mul
   (f i)).mul_const (f j)
 refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
  (fun w hw=>(hd w hw).continuousAt.continuousWithinAt)
  (fun w hw=>(hd w (interior_subset hw)).hasDerivWithinAt)
  (fun w hw=>neg_nonpos.mpr (h _ f fun i=>
   aPN (X i) (interior_subset hw))) self_mem_Ici Z Z
namespace Line
def w (a:R) (j:ℕ):=c 1 a j/Gamma (d 1 a+2*j)
def term (a t x:R) (j:ℕ):=w a j*
 (x^(2*(j:R))*t^(d 1 a+2*j)-2*j*x^(2*(j:R)-1)*t^(d 1 a+2*j-1))
def G (a:R) (M:ℕ) (t x:R):=exp (x*t)*∑j∈Finset.range (M+1),term a t x j
variable {t:R}
lemma rec (D:0<d 1 a) (j:ℕ):
  w a (j+1)*(2*(j+1:R))*(2*(j+1:R)-1)=w a j:=by
 have h:=crel (N:=1) (by norm_num) a j
 simp only[b,Nat.cast_one,div_one,ca]at h
 have hp:0<d 1 a+2*j:=by positivity
 unfold w
 push_cast
 rw[show d 1 a+2*((j:R)+1)=d 1 a+2*j+1+1 by ring,
  Gamma_add_one (by positivity),Gamma_add_one hp.ne',div_mul_eq_mul_div,h]
 rw[show d 1 a+2*((j:R)+1)-1=d 1 a+2*j+1 by ring]
 have G:=Gamma_pos_of_pos hp
 field_simp
 ring
lemma deriv (D:0<d 1 a) (T:0<t) (M:ℕ) (x:R):
  HasDerivAt (G a M t)
   (exp (x*t)*t*w a M*x^(2*(M:R))*t^(d 1 a+2*M)) x:=by
 have E:=((hasDerivAt_id' x).mul_const t).exp
 induction M with
 | zero=>
  convert E.mul_const (w a 0*t^(d 1 a)) using 1
  ·funext y
   simp[G,term]
  simp
  ring
 | succ j ih=>
  let k:=2*((j:R)+1)
  have K:2≤k:=by unfold k;linarith [Nat.cast_nonneg (α:=R) j]
  have h1:=((hasDerivAt_id' x).rpow_const (p:=k) (Or.inr (by linarith))).mul_const (t^(d 1 a+k))
  have h2:=(((hasDerivAt_id' x).rpow_const (p:=k-1)
   (Or.inr (by linarith))).const_mul k).mul_const (t^(d 1 a+k-1))
  have V:=ih.add (E.mul ((h1.sub h2).const_mul (w a (j+1))))
  convert V using 1
  ·funext y
   simp only[Pi.add_apply,Pi.mul_apply,psb,G,sr (n:=j+1),term,mul_add,k,ca,Nat.cast_one]
  ·simp only[psb,ca,Nat.cast_one]
   rw[show k-1-1=2*(j:R) by unfold k;ring,
    show d 1 a+k-1=d 1 a+2*j+1 by unfold k;ring,
    show d 1 a+k=d 1 a+2*j+1+1 by unfold k;ring,
    rpow_add_one T.ne',rpow_add_one T.ne',←rec D j]
   unfold k
   ring
lemma repr (D:0<d 1 a) (j:ℕ) (x y:R) (Y:0<y):
  let F:=fun t=>term a t x j*exp (-(y*t))
  IntegrableOn F (Ioi 0)∧
   (∫t in Ioi 0,F t)=c 1 a j*(d 1 a+2*j)*x^(2*(j:R))*y^(-d 1 a-2*j-1)
    - c 1 a j*(2*j)*x^(2*(j:R)-1)*y^(-d 1 a-2*j):=by
 intro F
 have L {s:R} (S:0< s):
   ∫t in Ioi 0,t^(s-1)*exp (-(y*t))=y^(-s)*Gamma s:=by
  rw[integral_rpow_mul_exp_neg_mul_Ioi S Y,one_div,inv_rpow Y.le,rpow_neg Y.le]
 have hi {s:R} (S:0< s):
   IntegrableOn (fun t=>t^(s-1)*exp (-(y*t))) (Ioi 0):=
  iNz ((L S).trans_ne
   (mP (rpow_pos_of_pos Y _) (Gamma_pos_of_pos S)).ne')
 have h:0<d 1 a+2*j:=by positivity
 have h':=aP h one_pos
 have h1:=(hi h').integrable.const_mul (x^(2*(j:R)))
 have h2:=(hi h).integrable.const_mul (2*j*x^(2*(j:R)-1))
 unfold F term
 simp only[add_sub_cancel_right]at h1
 have e (w a b c d e:R):w*(a*b-c*d)*e=w*(a*(b*e)-c*(d*e)):=by ring
 simp only[e]
 refine ⟨(h1.sub h2).const_mul _,?_⟩
 rw[imul,integral_sub h1 h2,imul,imul,
  L h]
 have E:=L h'
 rw[add_sub_cancel_right,Gamma_add_one h.ne']at E
 rw[E,w]
 have G:=Gamma_pos_of_pos h
 field_simp
 ring_nf
lemma pos (A:a< min 2 ((1:ℕ):R)) (M:ℕ) (x f:Vec l)
  (X:∀i,0<x i):0≤q f (fun i j=>down 1 a M (x i) (x j)):=by
 have D:0<d 1 a:=dP (sp (A.trans_le (minR _ _))) (by norm_num)
 let K:=fun t i j=>(∑n∈Finset.range (M+1),term a t (min (x i) (x j)) n)*
  exp (-(max (x i) (x j)*t))
 have H (i j n):=repr D n (min (x i) (x j)) (max (x i) (x j))
  ((X i).trans_le (maxL _ _))
 have hi (i j):IntegrableOn (fun t=>K t i j) (Ioi 0):=by
  simp only[K,summ]
  exact integrable_finsetSum _ fun n _=>(H i j n).1
 have E:(fun i j=>down 1 a M (x i) (x j))=
   fun i j=>∫t in Ioi 0,K t i j:=by
  funext i j
  simp only[K,summ]
  rw[integral_finsetSum _ (fun n _=>(H i j n).1)]
  refine sc rfl fun n _=>?_
  rw[(H i j n).2]
  unfold up dn blk b
  push_cast
  ring_nf
 rw[E,qint f _ K hi]
 refine setIntegral_nonneg measurableSet_Ioi fun t T=>?_
 change 0<t at T
 have hw (j:ℕ):0<w a j:=dP (cp (N:=1) (by norm_num) A j)
  (Gamma_pos_of_pos (by positivity))
 have hm:Monotone (G a M t):=by
  apply monotone_of_hasDerivAt_nonneg (deriv D T M)
  intro y
  dsimp only[Pi.zero_apply]
  rw[show 2*(M:R)=((2*M:ℕ):R) by push_cast;rfl,rpow_natCast,pow_mul]
  have h:=hw M
  positivity
 have h0:0<G a M t 0:=by
  unfold G
  apply mP (exp_pos _)
  rw[ss1 0 (Finset.mem_range.mpr (Nat.succ_pos M))]
  ·simpa[term]using mP (hw 0) (rpow_pos_of_pos T (d 1 a))
  ·intro j _ J
   have hj1:(1:R)≤j:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr J
   simp[term,zero_rpow (by linarith:2*(j:R)≠0),
    zero_rpow (by linarith:2*(j:R)-1≠0)]
 let y:=fun i=>G a M t (x i)
 have Y (i):0<y i:=h0.trans_le (hm (X i).le)
 let g:=fun i=>f i*exp (-(x i*t))
 have hn:=nn y g Y (show 0<lam (-2) 1 by norm_num [lam])
 refine le_trans (mN (show (0:R)≤2 by norm_num) hn) (le_of_eq ?_)
 change 2*val y g (-2) 1=q f (K t)
 simp only[q,val,msum]
 simp only[blk,lam,y,←hm.map_min]
 simp only[G,g,K]
 refine sc rfl fun i _=>sc rfl fun j _=>?_
 rw[show -(max (x i) (x j)*t)= -(x i*t)+min (x i) (x j)*t+ -(x j*t) by
  linear_combination -t*min_add_max (x i) (x j),exp_add,exp_add]
 norm_num
 ring
end Line
end VolShift
lemma shift {N:ℕ} {a:R} (hn:1≤N) (A:0<a)
  (B:a< min 2 (N:R)) (M:ℕ):Shift N a M:=by
 apply VolShift.of_down
 rcases hn.eq_or_lt with h|h
 ·subst N
  exact VolShift.Line.pos B M
 exact fun x f X=>VolShift.higher h A B x f X M
open TF079Planar
open Spectral079.Gal hiding H
open scoped Matrix
def SO {m:ℕ} (v:Vs m):=∀i j,i<j→v i<0→0<v j→False
def Rule {m:ℕ} (K:Vs m→ₗ[R] Vs m):Prop:=
 ∀t:R,0<t→IndexOne (DF K t)→(∃v,Null (DF K t) v∧v≠0)→
  ∃v,K v=t•v∧v≠0∧SO v
abbrev IdH (N:ℕ):=ContinuousLinearMap.id R (H N)
def Grid {N:ℕ} (T:Op N):Prop:=
 ∀δ:R,0<δ→∃ (m:ℕ) (D:Projection (IdH N) m) (K:Vs m→ₗ[R] Vs m),
  (∀x y,K x⬝ᵥy=K y⬝ᵥx)∧Rule K∧Close (IdH N-T) D K δ∧
   ∀v,SO v→One (D.J v)
def pt {m:ℕ} (B d:R) (i:Ix m):=(B+1+(i.val:R))*d
def wd {m:ℕ} (B:R) (i:Ix m):=if i=0 then B+1 else 1
def mat {m:ℕ} (k:Ix m→Ix m→R) (b:Vs m):Vs m→ₗ[R] Vs m:=
 Matrix.mulVecLin (Matrix.of fun i j=>b i*k i j*b j)
def gridK {m:ℕ} (N:ℕ) (a:R) (M:ℕ) (B d:R) (b:Vs m):=
 mat (fun i j:Ix m=>Sh N a M (pt B d i) (pt B d j)) b
structure Decr {m:ℕ} (B:R) (b:Vs m):Prop where
 pos:∀i,0<b i
 anti:StrictAnti (fun i=>b i^2/wd B i)
def SampleRule (N:ℕ) (a:R):Prop:=
 ∀M:ℕ,∃B:R,0≤B∧∀ (m:ℕ),0< m→∀d:R,0<d→
  ∀b:Vs m,Decr B b→Rule (gridK N a M B d b)
lemma closedOne {N:ℕ} {v:ℕ→H N} {f:H N}
  (V:∀i,One (v i)) (T:Tendsto v atTop (𝓝 f)):One f:=by
 choose S hs O using V
 have U:Tendsto (fun n=>(v n).val) atTop (𝓝 f.val):=
  continuous_subtype_val.continuousAt.tendsto.comp T
 obtain ⟨φ,-,hφ⟩:=(tendstoInMeasure_of_tendsto_Lp U).exists_seq_tendsto_ae
 refine ⟨{x | (∀i,x∈S i)∧Tendsto (fun n=>(v (φ n)).val x) atTop (𝓝 (f.val x))},
  (ae_all_iff.mpr hs).and hφ,?_⟩
 intro x X y Y hxy hfx hfy
 obtain ⟨i,hi,J⟩:=((X.2.eventually (gnh hfx)).and
  (Y.2.eventually (lnh hfy))).exists
 exact O (φ i) x (X.1 _) y (Y.1 _) hxy hi J
lemma scaleOne {N:ℕ} {v:H N} {b:R} (B:0<b) (h:One v):One (b•v):=by
 obtain ⟨S,hs,O⟩:=h
 have E:∀ᵐ x∂dv,(b•v).val x=b*v.val x:=lps _ _
 refine ⟨{x | x∈S∧(b•v).val x=b*v.val x},hs.and E,?_⟩
 intro x X y Y hxy F G
 rw[X.2]at F
 rw[Y.2]at G
 exact O x X.1 y Y.1 hxy (tML (by rwa[mZ]) B.le)
  ((mPL B).mp G)
lemma smallMode {N:ℕ} {T:Op N} (S:T.toLinearMap.IsSymmetric)
  (hn:Neg T) (hk:∃k,T k=k∧k≠0) (hM:Grid T) {ε:R} (E:0<ε):
  ∃f:H N,‖f‖=1∧‖(IdH N-T) f‖≤ε∧One f:=by
 have hp:Positive (IdH N) 1:=
  ⟨fun _ _=>rfl,one_pos,fun x=>by simp[quad,IdH]⟩
 have hL:(IdH N-T).toLinearMap.IsSymmetric:=hp.1.sub S
 obtain ⟨g,G,htan⟩:=hn
 obtain ⟨k,hk,hk'⟩:=hk
 have hk0:(IdH N-T) k=0:=sub_eq_zero.mpr hk.symm
 obtain ⟨s,δ,S,hs',hδ,hδ',ht,hneg⟩:=choose_tol hp G E
 obtain ⟨m,D,K,M,hk,hd,hlift⟩:=hM δ hδ
 obtain ⟨t,ht',hi,hh⟩:=threshold hp hL G htan hk0 hk' S hs' hδ' hneg M hd
 obtain ⟨v,V,hv',O⟩:=hk t ((sp hs').trans_le ht'.1) hi hh
 have Z:=norm_pos_iff.mpr (proj_ne D v hv')
 refine ⟨‖D.J v‖⁻¹•D.J v,?_,?_,scaleOne (ip Z) (hlift v O)⟩
 ·rw[norm_smul,nabs,absP (ip Z),im Z.ne']
 ·rw[ms,norm_smul,nabs,absP (ip Z),inv_mul_eq_div]
  exact (div_le_iff₀ Z).mpr ((mode_estimate V ht' hd hδ).trans
   (mR ht Z.le))
lemma gridMode {N:ℕ} {T:Op N} (hs:T.toLinearMap.IsSymmetric) (C:IsCompactOperator T)
  (hn:Neg T) (E:∃f:H N,T f=f∧f≠0) (h:Grid T):
  ∃f:H N,T f=f∧f≠0∧One f:=by
 choose v V he' O using fun n:ℕ=>
  smallMode hs hn E h (show 0<(1:R)/((n:R)+1) by positivity)
 have Z:Tendsto (fun i=>v i-T (v i)) atTop (𝓝 0):=
  squeeze_zero_norm he' tInv
 obtain ⟨S,hS,hsub⟩:=IsCompactOperator.image_closedBall_subset_compact
  (f:=T.toLinearMap) C 1
 obtain ⟨y,-,φ,hφ,hlim⟩:=hS.tendsto_subseq (x:=fun i=>T (v i))
  (fun i=>hsub ⟨v i,by simp[V],rfl⟩)
 have ht:Tendsto (fun i=>v (φ i)) atTop (𝓝 y):=by
  simpa only[Function.comp_def,sub_add_cancel,zero_add] using
   (Z.comp hφ.tendsto_atTop).add hlim
 have h1:‖y‖=1:=tU ht.norm (by simpa only[V] using
  (tc (x:=(1:R)) (f:=atTop (α:=ℕ))))
 refine ⟨y,tU (T.continuous.continuousAt.tendsto.comp ht) hlim,?_,
  closedOne (fun i=>O (φ i)) ht⟩
 exact nnz (by rw[h1];norm_num)
namespace LogSites
open Real Metric
variable {m r n N:ℕ} {a t:R}
def Pick (K:TF079Planar.Op m) (b:Vs m) (P:Vs m→Prop:=RowNoThree):Prop:=
 ∀t:R,0<t→IndexOne (DF K t)→(∃v,Null (DF K t) v∧v≠0)→
  ∃f,K f=t•f∧f≠0∧P f∧b⬝ᵥf≤0
lemma padded (I:Ix m ↪o Ix r) (q c:Vs n) (w:Vs m)
  (Q:∀j,0<q j) (hq':∀j,q j<1) (hmax:∀j,j≠0→q j<q 0)
  (C:∀j,0<c j) (hw:∀i,0≤w i):
  Pick (mix (crop I (fun j=>free (q j))) c w)
   (fun i=>(q 0)⁻¹^(I i).val*w i):=by
 intro s S hi hn
 let D:=fun j=>(free (q j):Chain r)
 have hp (i):0≤place I w i:=
  snn fun j _=>by split;exact hw j;exact le_rfl
 obtain ⟨g,G,hg',hr,T⟩:=free_select q c (place I w) s Q hq' hmax
  (fun j=>(C j).le) (C 0) hp S (place_index I D c w S hi) (place_null I D c w s hn)
 rw[place_K]at G
 refine ⟨g∘I,?_,?_,fun i j k hij hjk=>hr _ _ _ (I.strictMono hij) (I.strictMono hjk),?_⟩
 ·funext i
  have h:=congrFun G (I i)
  rw[place_apply]at h
  exact h
 ·intro h
  rw[h,map_zero,show place I (0:Vs m)=0 by funext i;simp[place]]at G
  exact smul_ne_zero S.ne' hg' G.symm
 ·have h:=place_dot I w (fun l=>(q 0)⁻¹^l.val*g l)
  simp only[dotProduct,caa,mLC,←mA,mC]at h T ⊢
  exact h.ge.trans T
lemma pick_limit {K:TF079Planar.Op m} {L:ℕ→TF079Planar.Op m} {b:Vs m}
  {w:ℕ→Vs m} (hw:Tendsto w atTop (𝓝 b)) (P:Vs m→Prop)
  (sm:∀ {u c},P u→0<(c:R)→P (c•u))
  (cl:∀ {u:ℕ→Vs m} {f},Tendsto u atTop (𝓝 f)→(∀i,P (u i))→P f)
  (h:Moves L K) (S:∀x y,K x⬝ᵥy=K y⬝ᵥx)
  (hs':∀l x y,L l x⬝ᵥy=L l y⬝ᵥx) (p:∀l,Pick (L l) (w l) P):Pick K b P:=by
 intro t T hi hn
 obtain ⟨ε,-,hε,hε'⟩:=exists_seq_strictAnti_tendsto (0:R)
 have near (r:ℕ):∃l≥r,∃s:R,dist s t<ε r∧∃u:Vs m,
   u∈sphere (0:Vs m) 1∧L l u=s•u∧P u∧w l⬝ᵥu≤0:=by
  obtain ⟨l,hl,s,hs1,hs2,hidx,hnull⟩:=crossing_window h (dsym S)
   (fun l=>dsym (hs' l)) T hi hn (hε r) r
  obtain ⟨f,F,hf',hrow,M⟩:=p l s hs1 hidx hnull
  let c:=‖f‖⁻¹
  have C:0<c:=ip (norm_pos_iff.mpr hf')
  refine ⟨l,hl,s,hs2,c•f,?_,?_,sm hrow C,?_⟩
  ·rw[mem_sphere,dZ,norm_smul,nabs,absP C]
   exact im (norm_ne_zero_iff.mpr hf')
  ·rw[ms,F,smul_comm]
  ·rw[dotProduct_smul]
   exact mD C.le M
 choose l hl s hs0 u U E hr M using near
 have htend:Tendsto s atTop (𝓝 t):=by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards[hε'.eventually (gnh hδ)]with r hδ'
  exact (hs0 r).trans hδ'
 obtain ⟨f,F,φ,hφ,hlim⟩:=(isCompact_sphere (0:Vs m) 1).tendsto_subseq U
 have hl':Tendsto (l∘φ) atTop atTop:=
  (tendsto_atTop_mono (f:=id) hl tendsto_id).comp hφ.tendsto_atTop
 rw[mem_sphere,dZ]at F
 refine ⟨f,?_,nnz (F.trans_ne one_ne_zero),cl hlim (fun j=>hr (φ j)),?_⟩
 ·exact tU (h hl' hlim)
   (((htend.comp hφ.tendsto_atTop).smul hlim).congr (fun j=>(E (φ j)).symm))
 ·exact le_of_tendsto (tendsto_finsetSum _ fun i _=>
   (tpi (hw.comp hl') i).mul (tpi hlim i)) (Eventually.of_forall fun j=>M (φ j))
def lam (N:ℕ) (a:R) (j:ℕ):=(2*j+((N:R)-a)/2)/N
def coeff (N:ℕ) (a:R) (j:ℕ):=TF079Angular.c N (((N:R)-a)/2) 1 j
def geo (N:ℕ) (a:R) (M:ℕ) (z b:Vs m):=
 mat (fun i k=>∑j:Ix M,coeff N a j.val*exp (-lam N a j.val* |z i-z k|))
  (fun i=>b i*exp (-lam N a 0*z i))
lemma sym (N:ℕ) (a:R) (M:ℕ) (z b x y:Vs m):
  geo N a M z b x⬝ᵥy=geo N a M z b y⬝ᵥx:=by
 simp only[geo,mat,mVL,mV,dotProduct,Matrix.row_apply,
  mo,summ]
 rw[sC]
 refine sc rfl fun i _=>sc rfl fun k _=>?_
 rw[abs_sub_comm (z i) (z k)]
 ring
lemma moves (N:ℕ) (a:R) (M:ℕ) (b:Vs m) {Z:ℕ→Vs m} {z:Vs m}
  (hz:Tendsto Z atTop (𝓝 z)):
  Moves (fun n=>geo N a M (Z n) b) (geo N a M z b):=by
 intro l L u u0 U
 have c:Continuous fun p:Vs m × Vs m=>geo N a M p.1 b p.2:=by
  apply continuous_pi
  intro i
  simp only[geo,mat,mVL,mV,dotProduct,Matrix.row_apply,
   mo]
  fun_prop
 simpa only[Function.comp_def]using (c.tendsto (z,u0)).comp ((hz.comp L).prodMk_nhds U)
lemma channel {x y:R} (X:0<x) (Y:0<y) (j:ℕ):
  Ch N a j x y=
  exp (-lam N a 0*log x)*(coeff N a j*exp (-lam N a j* |log x-log y|))*
   exp (-lam N a 0*log y):=by
 unfold Ch coeff lam
 have pack (c x y z:R):exp x*(c*exp y)*exp z=c*exp (x+y+z):=by
  rw[exp_add,exp_add]
  ring
 rcases le_total x y with h|h<;>first
  | rw[minEL h,maxER h,abs_of_nonpos (snp (log_le_log X h))]
  | rw[min_eq_right h,maxEL h,abs0 (snn0 (log_le_log Y h))]
 all_goals
  simp only[rpow_def_of_pos X,rpow_def_of_pos Y,cz]
  rw[pack,mA,←exp_add]
  congr 2
  ring
lemma as_geo (N:ℕ) (a:R) (M:ℕ) (B d:R) (b:Vs m)
  (hp:∀i:Ix m,0<pt B d i):
  gridK N a M B d b=geo N a M (fun i=>log (pt B d i)) b:=by
 unfold gridK geo mat
 apply congrArg Matrix.mulVecLin
 ext i k
 simp only[mo,Sh,←Fin.sum_univ_eq_sum_range]
 simp only[msum,summ]
 refine sc rfl fun j _=>?_
 rw[channel (hp i) (hp k)]
 ring
lemma gap (x d:R) (D:0<d) (i k:ℕ):
  |(x+i*d)-(x+k*d)| =(Nat.dist i k:R)*d:=by
 rcases le_total i k with h|h
 ·rw[Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_of_nonpos]
  ·ring
  exact snp (by gcongr)
 ·rw[Nat.dist_comm,Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs0]
  ·ring
  exact snn0 (by gcongr)
lemma on_grid (N:ℕ) (a:R) (M:ℕ) (b:Vs m)
  (I:Ix m ↪o Ix r) (x d:R) (D:0<d):
  geo N a M (fun i=>x+(I i).val*d) b=
  mix (crop I (fun j:Ix M=>free (exp (-lam N a j.val*d))))
   (fun j=>coeff N a j.val) (fun i=>b i*exp (-lam N a 0*(x+(I i).val*d))):=by
 apply LinearMap.ext
 intro v
 funext i
 simp only[geo,mat,mVL,mV,dotProduct,Matrix.row_apply,
  mo,obs_sum,crop,free,msum,summ]
 rw[sC]
 refine sc rfl fun j _=>sc rfl fun k _=>?_
 rw[gap _ _ D, ←exp_nat_mul,mLC (-lam N a j.val)]
 ring
lemma pick_grid (A:0<a) (B:a< min 2 (N:R)) (M:ℕ) (b:Vs m)
  (hp:∀i,0<b i) (I:Ix m ↪o Ix r) (x d:R) (D:0<d):
  Pick (geo N a M (fun i=>x+(I i).val*d) b) b:=by
 have hN:=A.trans (lmi B).2
 have h:0<((N:R)-a)/2:=by linarith [(lmi B).2]
 let q:Vs M:=fun j=>exp (-lam N a j.val*d)
 let w:Vs m:=fun i=>b i*exp (-lam N a 0*(x+(I i).val*d))
 have Q (j):q j<1:=by
  have hr:0<lam N a j.val:=by unfold lam;positivity
  exact exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hr) D)
 have hm (j) (J:j≠0):q j<q 0:=by
  refine exp_lt_exp.mpr (tR (neg_lt_neg ?_) D)
  have hj':(0:R)<j.val:=by exact_mod_cast fpos J
  unfold lam
  simp only[Fin.val_zero,cz]
  exact div_lt_div_of_pos_right (by linarith) hN
 have C (j:Ix M):0<coeff N a j.val:=
  cpA hN h (by linarith [(lmi B).1]) one_pos _
 have E:(fun i=>(q 0)⁻¹^(I i).val*w i)=exp (-lam N a 0*x)•b:=by
  funext i
  simp only[q,w,Fin.val_zero,psm,smm]
  rw[←exp_neg,←exp_nat_mul,mC (b i),←mA,←exp_add]
  ring_nf
 rw[on_grid N a M b I x d D]
 intro t T hi hn
 obtain ⟨f,F,hf',hr,S⟩:=padded I q _ w (fun _=>exp_pos _) Q hm C
  (fun i=>(mP (hp i) (exp_pos _)).le) t T hi hn
 rw[E,smul_dotProduct]at S
 exact ⟨f,F,hf',hr,nonpos_of_mul_nonpos_right S (exp_pos _)⟩
lemma all_grids (A:0<a) (B:a< min 2 (N:R)) (M:ℕ) (b:Vs m)
  (hp:∀i,0<b i) (z:Vs m) (hz:StrictMono z):Pick (geo N a M z b) b:=by
 let d (n:ℕ):=1/((n:R)+1)
 have D (n):0<d n:=by unfold d;positivity
 let J (n:ℕ) (i:Ix m):=⌊(z i-z 0)/d n⌋₊ +i.val
 let Z (n:ℕ) (i:Ix m):=z 0+(J n i:R)*d n
 have hZ:Tendsto Z atTop (𝓝 z):=by
  apply tendsto_pi_nhds.mpr
  intro i
  have lim (c:R):Tendsto (fun n=>z i+c*d n) atTop (𝓝 (z i)):=by
   simpa[d]using ((tInv (𝕜:=R)).const_mul c).const_add (z i)
  refine (lim (i.val-1:R)).squeeze (lim i.val) ?_ ?_
  ·intro n
   have h:=(divLT (D n)).mp (Nat.lt_floor_add_one ((z i-z 0)/d n))
   simp only[Z,J,ca]
   linarith
  ·intro n
   have h:=(le_div_iff₀ (D n)).mp (Nat.floor_le (div_nonneg
    (snn0 (hz.monotone (Fin.zero_le i))) (D n).le))
   simp only[Z,J,ca]
   linarith
 refine pick_limit (tc (x:=b)) RowNoThree (fun h g=>row_scale h g.le)
  row_closed (moves N a M b hZ) (sym N a M z b) (fun n=> sym N a M (Z n) b) ?_
 intro n
 have hJ:StrictMono (J n):=by
  intro i k h
  exact Nat.add_lt_add_of_le_of_lt (Nat.floor_mono (div_le_div_of_nonneg_right
   (sub_le_sub (hz h).le le_rfl) (D n).le)) h
 let F (i:Ix m):Ix (J n (Fin.last m)):=
  ⟨J n i,Nat.lt_succ_of_le (hJ.monotone (Fin.le_last i))⟩
 exact pick_grid A B M b hp (OrderEmbedding.ofStrictMono F (fun _ _ h=>hJ h))
  (z 0) (d n) (D n)
end LogSites
lemma selectRows {N:ℕ} {a:R} (A:0<a)
  (hb:a< min 2 (N:R)) (M:ℕ) {m:ℕ} (B d:R) (hB:0≤B) (D:0<d)
  (b:Vs m) (hp:∀i,0<b i):LogSites.Pick (gridK N a M B d b) b:=by
 have X (i:Ix m):0<pt B d i:=by unfold pt;positivity
 have hz':StrictMono (fun i:Ix m=>Real.log (pt B d i)):=by
  intro i j hij
  apply Real.log_lt_log (X i)
  exact tR (add_lt_add_right (Nat.cast_lt.mpr hij) _) D
 rw[LogSites.as_geo N a M B d b X]
 exact LogSites.all_grids A hb M b hp _ hz'
namespace Rows
open VolShift Real
variable {N m:ℕ} {a B δ:R}
def s (n:ℕ) (a:R) (j:ℕ):=-d n a-b n j
def g (p s t:R):=(1-t^s)/(p+1)-(1-t^p)/(s+1)
lemma neg (hN:0<(N:R)) (B:a< min 2 (N:R)) (j:ℕ):
  s N a (j+1)+1<0:=by
 unfold s d b
 push_cast
 field_simp
 linarith [B.trans_le (min_le_left _ _)]
lemma deriv (hN:0<(N:R)) (B:a< min 2 (N:R)) (M:ℕ):
  HasDerivAt (fun t=>∑j∈Finset.range (M+1),c N a j*g (b N j) (s N a j) t)
   (c N a M*(-s N a M/(b N M+1))) 1:=by
 have h (k:R):HasDerivAt (fun t:R=>1-t^k) (-k) 1:=by
  simpa using (hasDerivAt_rpow_const (x:=1) (p:=k) (.inl one_ne_zero)).const_sub 1
 have D (j:ℕ):=((((h (s N a j)).div_const (b N j+1)).sub
  ((h (b N j)).div_const (s N a j+1))).const_mul (c N a j))
 induction M with
 | zero=>
  simp only[zero_add,Finset.sum_range_one]
  exact (D 0).congr_deriv (by simp[b])
 | succ j ih=>
  simp only[sr _ (j+1)]
  apply (ih.add (D (j+1))).congr_deriv
  rw[mul_sub,neg_div _ (b N (j+1)),mul_neg,
   ←mdA (c N a (j+1)) (b N (j+1)),crel hN]
  rw[show d N a+b N (j+1)-1= -(s N a (j+1)+1) by unfold s;ring]
  have E:=(neg hN B j).ne
  have hp:0<b N j+1:=by unfold b;positivity
  rw[show -s N a j=d N a+b N j by unfold s;ring]
  field_simp
  ring
lemma sec {u z A k V W:R} (h:u<z) (U:0≤u) (hv:0≤V)
  (hw:0≤W) (K:k+1≠0)
  (S:(0≤k∧0≤A∧V≤W)∨(0<u∧k≤0∧A≤0∧W≤V)):
  V*(A/(k+1)*z^(k+1)-A/(k+1)*u^(k+1))≤A*z^k*(W*(z-u)):=by
 have C:ContinuousOn (fun t:R=>t^(k+1)) (Icc u z):=
  continuousOn_id.rpow_const fun t T=>S.elim (fun h=> .inr (by linarith [h.1]))
   (fun h=> .inl (h.1.trans_le T.1).ne')
 obtain ⟨t,T,e⟩:=exists_hasDerivAt_eq_slope _ _ h C fun t T=>
  hasDerivAt_rpow_const (.inl (U.trans_lt T.1).ne')
 rw[add_sub_cancel_right,eq_div_iff (sp h).ne']at e
 rw[←mul_sub,←e,←mA (A/(k+1)),←mA (A/(k+1)),dm _ K]
 have ht0:=U.trans_lt T.1
 suffices A*(V*t^k)≤A*(W*z^k) by
  simpa only[mLC,mA,mC] using
   mR this (snn0 h.le)
 rcases S with⟨K,ha,hle⟩|⟨-,K,ha,hle⟩
 ·apply mL _ ha
  gcongr
  exact T.2.le
 exact mul_le_mul_of_nonpos_left (mul_le_mul hle (rpow_le_rpow_of_nonpos ht0 T.2.le K)
  (rpow_nonneg (U.trans h.le) _) hv) ha
lemma inc (B:R) (h:0<δ):StrictMono (fun j:Ix m=>pt B δ j):=
 fun _ _ hij=> tR (add_lt_add_right (Nat.cast_lt.mpr hij) _) h
lemma bound (hN:0<(N:R)) (A:0<a) (hb:a< min 2 (N:R))
  (hB:0≤B) (D:0<δ) {w:Vs m} (h:Decr B w) (i:Fin m) (n:ℕ):
  let x:=pt B δ i.castSucc
  let y:=pt B δ i.succ
  w i.castSucc^2/wd B i.castSucc*x^(a/(N:R))*
   (c N a n*g (b N n) (s N a n) (y/x))≤
   ∑j,(Ch N a n x (pt B δ j)-Ch N a n y (pt B δ j))*(w j^2*δ):=by
 intro x y
 let p:=b N n
 let r:=s N a n
 have X:0<x:=by unfold x pt;positivity
 have Y:x≤y:=(inc B D Fin.castSucc_lt_succ).le
 have hp:0≤p:=by unfold p b;positivity
 have hr:r<0:=by
  have T:0<d N a:=dP (sp (hb.trans_le (minR _ _))) hN
  exact sub_neg.mpr ((neg_neg_of_pos T).trans_le hp)
 have T:r+1≠0∧(p=0∨r+1<0):=by
  cases n with
  | zero=>
   refine ⟨ne_of_gt ?_,Or.inl (by simp[p,b])⟩
   unfold r s d b;push_cast;field_simp;linarith
  | succ n=>exact ⟨(neg hN hb n).ne,Or.inr (neg hN hb n)⟩
 let v:=fun j:Ix m=>w j^2/wd B j
 have hw (j:Ix m):0<wd B j:=by unfold wd;split<;>positivity
 have V (j):0≤v j:=div_nonneg (sN _) (hw _).le
 let F (z:R):=(x^r-y^r)/(p+1)*(min x z)^(p+1)+(x^p-y^p)/(r+1)*(max x z)^(r+1)
 have last {z:R} (Z:x≤z):x^(a/(N:R))*g p r (y/x)≤F z-F 0:=by
  have h0:0≤(x^p-y^p)/(r+1)*z^(r+1):=by
   rcases T.2 with h|h
   ·simp[h]
   exact mN (div_nonneg_of_nonpos (snp
    (rpow_le_rpow X.le Y hp)) h.le) (rpow_nonneg (X.le.trans Z) _)
  unfold F g
  rw[show a/(N:R)=r+p+1 by unfold r s p d;field_simp;ring,
   minEL Z,maxER Z,min_eq_right X.le,maxEL X.le,
   zero_rpow (by positivity:p+1≠0),div_rpow (X.le.trans Y) X.le,
   div_rpow (X.le.trans Y) X.le,rpow_add X,rpow_add X,rpow_add X,rpow_add X,rpow_one]
  apply le_of_sub_nonneg
  convert h0 using 1
  field_simp
  ring
 let z:=fun j:Ix m=>pt B δ j
 let u:=fun j=>z j-wd B j*δ
 have prev (l:Fin m):u l.succ=z l.castSucc:=by simp[z,u,wd,pt];ring
 have tel:∑j,(F (z j)-F (u j))=F (z (Fin.last m))-F 0:=by
  rw[ssb,sumL,sumR (fun j=>F (u j))]
  simp only[prev,show u 0=0 by simp[u,z,pt,wd]]
  ring
 rw[mLC _ (c N a n),mA (_/wd B _)]
 refine (mL (mL
  (last ((inc B D).monotone (Fin.le_last i.castSucc))) (V _)) (cp hN hb n).le).trans ?_
 rw[←tel,msum,msum]
 refine sumLE fun j _=>?_
 have U:0≤u j:=by
  unfold u z pt wd;split<;>nlinarith [mN (Nat.cast_nonneg (α:=R) j.val) D.le]
 have L:u j<z j:=sub_lt_self _ (mP (hw _) D)
 rw[show w j^2*δ=v j*(z j-u j) by unfold u v;rw[sub_sub_cancel,←mA,dm _ (hw _).ne']]
 unfold Ch
 rw[show (a-(N:R)-2*n)/N=r by unfold r s d b;ring,
  mA (TF079Angular.c _ _ _ _),mA (TF079Angular.c _ _ _ _),←mul_sub,mA]
 apply mL _ (cp hN hb n).le
 unfold F
 rcases le_or_gt j i.castSucc with J|J
 ·have Z:z j≤x:=(inc B D).monotone J
  have hu':=L.le.trans Z
  rw[min_eq_right Z,maxEL Z,min_eq_right hu',maxEL hu',
   min_eq_right (Z.trans Y),maxEL (Z.trans Y),add_sub_add_right_eq_sub,←mul_sub (z j^(_:R)),
   mC (z j^(_:R)) (_-_)]
  exact sec L U (V _) (V _) (by positivity:p+1≠0)
   (.inl ⟨hp,snn0 (rpow_le_rpow_of_nonpos X Y hr.le),h.anti.antitone J⟩)
 ·have hsu:i.succ≤j:=Nat.succ_le_of_lt J
  have Z:y≤z j:=(inc B D).monotone hsu
  have hu':x≤u j:=by
   obtain ⟨l,rfl⟩:=Fin.exists_succ_eq_of_ne_zero ((Fin.zero_le _).trans_lt J).ne'
   rw[prev]
   exact (inc B D).monotone (Nat.le_of_succ_le_succ hsu)
  rw[minEL (Y.trans Z),maxER (Y.trans Z),minEL hu',maxER hu',
   minEL Z,maxER Z,add_sub_add_left_eq_sub,←sub_mul]
  exact sec L U (V _) (V _) T.1
   (.inr ⟨X.trans_le hu',hr.le,snp (rpow_le_rpow X.le Y hp),(h.anti J).le⟩)
end Rows
open Rows VolShift in
lemma decRows {N:ℕ} {a:R} (hn:1≤N) (A:0<a)
  (hb:a< min 2 (N:R)) (M:ℕ):
  ∃B:R,0≤B∧∀ (m:ℕ),0< m→∀d:R,0<d→
  ∀b:Vs m,Decr B b→StrictAnti (fun i:Ix m=>
   ∑j:Ix m,Sh N a M (pt B d i) (pt B d j)*b j^2):=by
 have hN:0<(N:R):=by exact_mod_cast hn
 let T (n:ℕ):=1+1/((n:R)+1)
 have ht (n):1<T n:=by unfold T;simp;positivity
 have E:Tendsto T atTop (𝓝[≠] 1):=by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n=>(ht n).ne'⟩
  simpa[T]using (tInv (𝕜:=R)).const_add 1
 have hp:0<c N a M*(-s N a M/(b N M+1)):=by
  have D:0<d N a:=dP (sp (hb.trans_le (minR _ _))) hN
  have C:=cp hN hb M
  unfold s b
  rw[neg_sub,sub_neg_eq_add]
  positivity
 obtain ⟨B,hB⟩:=eventually_atTop.mp (((Rows.deriv hN hb M).tendsto_slope.comp E).eventually
  (lnh hp))
 refine ⟨B,by positivity,fun m _ d D w h=>Fin.strictAnti_iff_succ_lt.mpr ?_⟩
 intro i
 let x:=pt B d i.castSucc
 let y:=pt B d i.succ
 have X:0<x:=by unfold x pt;positivity
 have e:T (B+i.val)=y/x:=by
  simp[T,x,y,pt]
  field_simp
  ring
 have V:=hB (B+i.val) (Nat.le_add_right _ _)
 simp only[caa,slope_def_field]at V
 have Q:=(div_pos_iff_of_pos_right (sp (ht _))).mp V
 simp[e,g]at Q
 have hw:0<wd B i.castSucc:=by unfold wd;split<;>positivity
 have U:=mP (mP (dP (sP (h.pos i.castSucc)) hw)
  (rP X (a/(N:R)))) Q
 rw[msum]at U
 apply lt_of_sub_pos
 apply pos_of_mul_pos_left _ D.le
 refine lt_of_lt_of_le U ((sumLE (fun j _=>
  Rows.bound hN A hb (by positivity) D h i j)).trans_eq ?_)
 rw[sC,←ssb,summ]
 refine sc rfl fun l _=>?_
 rw[←summ,ssb]
 unfold Sh
 ring
namespace J11
open Metric
variable {m:ℕ} {k:Ix m→Vs m} {b f g:Vs m} {t B:R}
def fW (b:Vs m) (r:R):Vs m:=fun i=> if i.val≤1 then b i else r*b i
def row (k:Ix m→Vs m) (b f:Vs m) (i:Ix m):=∑j,k i j*(b j*f j)
def Bound (Q:Form (Vs m)):=
 ∀u v,Q u u<0→Q u u*Q v v≤Q u v^2
lemma mv (k:Ix m→Vs m) (b f:Vs m) (i:Ix m):
  mat k b f i=b i*row k b f i:=by
 simp only[mat,mVL,Matrix.mulVec,mo,dotProduct,row,msum,
  mA]
structure Kern (k:Ix m→Vs m):Prop where
 pos:∀i j,0<k i j
 sym:∀i j,k i j=k j i
 corner:∃j:Ix m,j.val=1∧k 0 j≤k j j∧k j j<k 0 0
lemma quad (k:Ix m→Vs m) (b f v:Vs m):
  mat k b f⬝ᵥv=∑i,∑j,b i*v i*k i j*(b j*f j):=by
 simp only[dotProduct,mv,row,summ,msum]
 exact sc rfl fun i _=>sc rfl fun j _=>by ring
lemma sym (K:Kern k) (b f v:Vs m):
  mat k b f⬝ᵥv=mat k b v⬝ᵥf:=by
 rw[quad,quad,sC]
 exact sc rfl fun i _=>sc rfl fun j _=>by rw[K.sym];ring
lemma bound {Q:Form (Vs m)} (S:∀u v,Q u v=Q v u) (hi:IndexOne Q):
  Bound Q:=by
 intro u v U
 have h:0≤Q (orth Q u v) (orth Q u v):=by
  by_contra! h
  obtain ⟨r,s,hr,E⟩:=null_of_split S hi U.le h.le (orth_zero Q u v)
  have hr':=E u
  have hs':=E (orth Q u v)
  simp only[map_add,ms,lad,lsm,smm,
   S (orth Q u v) u,orth_zero,mZ,aZ,zero_add,mul_eq_zero,U.ne,h.ne,
   or_false]at hr' hs'
  exact hr.elim (· hr') (· hs')
 have e:Q (orth Q u v) (orth Q u v)=Q u u*(Q u u*Q v v-Q u v^2):=by
  simp only[orth,map_sub,ms,lsb,lsm,smm,S v u]
  ring
 exact sub_nonpos.mp (nonpos_of_mul_nonneg_right (e ▸ h) U)
lemma findPos (B:∀i,0<b i) (F:f≠0) (hp:0≤b⬝ᵥf):∃i,0<f i:=by
 by_contra! h
 have A (i) (_:i∈Finset.univ):=mD (B i).le (h i)
 have Z:=(Finset.sum_eq_zero_iff_of_nonpos A).mp (le_antisymm (Finset.sum_nonpos A) hp)
 exact F (funext fun i=>(mul_eq_zero.mp (Z i (mu i))).resolve_left (B i).ne')
lemma mixNeg (K:Kern k) (B:∀i,0<b i) (F:f≠0)
  (hp:0≤b⬝ᵥf) (hn:∃i,row k b f i≤0)
  (E:Null (DF (mat k b) t) f):
  DF (mat k b) t |f| |f| <0∧∃j,f j<0:=by
 obtain ⟨i,hi⟩:=findPos B F hp
 obtain ⟨l,L⟩:=hn
 have h:0≤(fun j=>k l j*b j)⬝ᵥ(-f):=by
  simpa only[dotProduct,Pi.neg_apply,mul_neg,mA,sng,
   neg_nonneg,row]using L
 obtain ⟨j,J⟩:=findPos (fun j=> mP (K.pos l j) (B j)) (neg_ne_zero.mpr F) h
 simp only[Pi.neg_apply,neg_pos]at J
 refine ⟨?_,j,J⟩
 have Z: |f| ⬝ᵥ |f| =f⬝ᵥf:=by simp only[dotProduct,Pi.abs_apply,←abs_mul,abs0 (mul_self_nonneg (_:R))]
 apply lt_of_lt_of_eq _ (E f)
 rw[dual_apply,dual_apply,Z,quad,quad]
 apply sub_lt_sub_left
 have hle (u v:Ix m):
   b u*f u*k u v*(b v*f v)≤b u* |f| u*k u v*(b v* |f| v):=by
  simpa only[abs_mul,absP (B _),absP (K.pos _ _),Pi.abs_apply] using
   le_abs_self (b u*f u*k u v*(b v*f v))
 refine sumLT (fun u _=>sumLE fun v _=>hle u v)
  ⟨i,mu _,sumLT (fun v _=>hle i v) ⟨j,mu _,?_⟩⟩
 refine lt_of_lt_of_le (mG (mP (mP (B i) hi) (K.pos i j))
  (mG (B j) J)) ?_
 simp only[Pi.abs_apply]
 exact mN (mN (mN (B i).le (absN _)) (K.pos i j).le)
  (mN (B j).le (absN _))
def left (b:Vs m):Vs m→ₗ[R] Vs m where
 toFun v:=Fin.snoc (α:=fun _:Ix m=>R) (fun i=>b i.succ*v i.succ/b i.castSucc) 0
 map_add' v w:=by
  ext i
  cases i using Fin.lastCases<;> simp[mul_add,add_div]
 map_smul' r v:=by
  ext i
  cases i using Fin.lastCases<;> simp;ring
lemma drop (B:∀i,0<b i) (A:StrictAnti b) (F:f≠0) (Z:f 0=0):
  left b f⬝ᵥleft b f<f⬝ᵥf:=by
 have h (i:Fin m):left b f i.castSucc*left b f i.castSucc≤f i.succ*f i.succ∧
   (f i.succ≠0→left b f i.castSucc*left b f i.castSucc<f i.succ*f i.succ):=by
  simp only[left,LinearMap.coe_mk,AddHom.coe_mk,Fin.snoc_castSucc,←sq,div_pow,mul_pow]
  have h1:=sq_lt_sq' (by linarith [B i.succ,B i.castSucc]) (A (Fin.castSucc_lt_succ (i:=i)))
  have h2:=sP (B i.castSucc)
  rw[divLT h2,div_le_iff₀ h2,mC (f i.succ^2)]
  exact ⟨mR h1.le (sN _),
   fun e=> tR h1 (sq_pos_of_ne_zero e)⟩
 have E:∃i:Fin m,f i.succ≠0:=by
  by_contra! h'
  apply F
  exact funext fun j=>Fin.cases Z h' j
 obtain ⟨i,hi⟩:=E
 have e:left b f (Fin.last m)=0:=by simp[left]
 unfold dotProduct
 rw[sumL,sumR (fun j=>f j*f j),e,Z,zm,aZ,zero_add]
 exact sumLT (fun j _=>(h j).1) ⟨i,mu _,(h i).2 hi⟩
def Slide (k:Ix m→Vs m):=∀v:Fin m→R,
  (∑i,∑j,v i*k i.succ j.succ*v j)≤∑i,∑j,v i*k i.castSucc j.castSucc*v j
lemma fall (S:Slide k) (B:∀i,0<b i) (A:StrictAnti b) (T:0<t)
  (F:f≠0) (Z:f 0=0):
  DF (mat k b) t (left b f) (left b f)<DF (mat k b) t f f:=by
 rw[dual_apply,dual_apply]
 apply lt_of_lt_of_le (sub_lt_sub_right (tL (drop B A F Z) T) _)
 apply sub_le_sub_left
 have e:left b f (Fin.last m)=0:=by simp[left]
 have h (i:Fin m):b i.castSucc*left b f i.castSucc=b i.succ*f i.succ:=by
  simp[left]
  field_simp[(B i.castSucc).ne']
 rw[quad,quad,sumR,sumL (n:=m) (fun i=>
  ∑j,b i*left b f i*k i j*(b j*left b f j))]
 simp only[e,Z,mZ,zm,Finset.sum_const_zero,zero_add,aZ]
 conv_lhs=> simp only[sumR (n:=m),Z,mZ,zero_add]
 simpa only[sumL (n:=m),e,mZ,aZ,h] using
  S (fun i=>b i.succ*f i.succ)
lemma simple (K:Kern k) (S:Slide k) (B:∀i,0<b i) (A:StrictAnti b)
  (T:0<t) (hi:IndexOne (DF (mat k b) t))
  (E:Null (DF (mat k b) t) f) (Z:f 0=0):f=0:=by
 by_contra F
 let Q:=DF (mat k b) t
 have h:Q |f| |f| <0:=by
  have a:=congrFun ((dual_null_iff f).mp E) 0
  rw[mv,psm,Z,smul_zero]at a
  have d:=(mul_eq_zero.mp a).resolve_left (B 0).ne'
  rcases le_total 0 (b⬝ᵥf) with hp|hp
  ·exact (mixNeg K B F hp ⟨0,d.le⟩ E).1
  have e:Null Q (-f):=fun v=>by rw[map_neg,LinearMap.neg_apply,E,neg_zero]
  have e':=mixNeg K B (neg_ne_zero.mpr F) (by rwa[dotProduct_neg,neg_nonneg])
   ⟨0,by simp[row,show (∑j,k 0 j*(b j*f j))=0 from d]⟩ e
  simpa only[abs_neg]using e'.1
 obtain ⟨u,U,hw⟩:=hi
 let g:=Q u (left b f) • |f| - Q u (left b |f|)•f
 have hr:Q u (left b f)≠0:=
  fun h'=>(fall S B A T F Z).not_ge ((E f).le.trans (hw _ h'))
 have G:Q g g<0:=by
  have h1:Q |f| f=0:=(dsym (sym K b) t _ _).trans (E _)
  simp only[g,map_sub,ms,lsb,lsm,smm,
   show Q f |f| =0 from E _,show Q f f=0 from E _,h1,mZ,sZ]
  rw[←mA,←sq]
  exact mG (sq_pos_of_ne_zero hr) h
 have hn:g≠0:=by intro a;simp[a]at G
 have h0:g 0=0:=by simp[g,Pi.abs_apply,Z]
 apply ((fall S B A T hn h0).trans G).not_ge
 apply hw
 change Q u (left b g)=0
 simp only[g,map_sub,ms,smm,mC,sub_self]
lemma mass (K:Kern k) (B:∀i,0<b i)
  (A:StrictAnti (fun i=>∑j,k i j*b j^2)) (E:mat k b f=t•f)
  (h:SO f) (F:0<f 0) (hn:∃j,f j<0) (M:b⬝ᵥf=0):False:=by
 let S:=Finset.univ.filter fun i=>f i<0
 obtain ⟨j,J⟩:=hn
 let a:=S.min' ⟨j,by simp[S,J]⟩
 have ha':f a<0:=(Finset.mem_filter.mp (S.min'_mem _)).2
 have C:0<a:=fpos (by intro A;rw[A]at ha';exact F.not_ge ha'.le)
 let W:=fun i=>∑j,k i j*b j^2
 have L:W a*(b⬝ᵥf)< mat k b b⬝ᵥf:=by
  have eq (i):mat k b b i=W i*b i:=by simp[mv,row,W,sq,mC]
  simp only[dotProduct,msum,eq,mA]
  refine sumLT ?_ ⟨0,mu _,tR (A C) (mP (B 0) F)⟩
  intro i _
  rcases lt_or_ge (f i) 0 with hi|hi
  ·have h':a≤ i:=Finset.min'_le S i (Finset.mem_filter.mpr ⟨mu _,hi⟩)
   exact mul_le_mul_of_nonpos_right (A.antitone h') (mD (B i).le hi.le)
  ·rcases hi.eq_or_lt with hi|hi
   ·simp[←hi]
   ·exact mR (A.antitone (lngt fun e=>h a i e ha' hi))
     (mP (B i) hi).le
 rw[sym K,E,smul_dotProduct,smm,dotProduct_comm f b,M,mZ,mZ]at L
 exact L.false
lemma unique (K:Kern k) (S:Slide k) (B:∀i,0<b i) (A:StrictAnti b)
  (hr:StrictAnti (fun i=>∑j,k i j*b j^2))
  (T:0<t) (hi:IndexOne (DF (mat k b) t))
  (E:mat k b f=t•f) (F:f≠0) (O:SO f) (M:b⬝ᵥf≤0)
  (G:mat k b g=t•g) (hp:0<g 0) (hn:∃i,g i<0)
  (Q:0≤b⬝ᵥg):False:=by
 have U:g 0•f=f 0•g:=by
  apply sub_eq_zero.mp
  apply simple K S B A T hi
  ·rw[dual_null_iff,map_sub,ms,ms,E,G,smul_sub,smul_comm t,smul_comm t (f 0)]
  ·simp[mC]
 have h0:0<f 0:=by
  have h0:f 0≠0:=fun e=>F (simple K S B A T hi ((dual_null_iff f).mpr E) e)
  refine lng fun h=>?_
  obtain ⟨i,hi⟩:=hn
  have e:=congrFun U i
  simp only[psm,smm]at e
  exact O 0 i (fpos (by intro a;rw[a]at hi;exact hp.not_ge hi.le))
   (lene h h0)
   ((mPL hp).mp (e.symm ▸ mul_pos_of_neg_of_neg (lene h h0) hi))
 apply mass K B hr E O h0
 ·obtain ⟨i,hi⟩:=hn
  have e:=congrFun U i
  simp only[psm,smm]at e
  exact ⟨i,tML (by rw[mZ,e];exact mG h0 hi) hp.le⟩
 ·have h:=congrArg (fun v=>b⬝ᵥv) U
  simp only[dotProduct_smul,smm]at h
  exact M.antisymm (nonneg_of_mul_nonneg_right (h.symm ▸ mN h0.le Q) hp)
lemma fadeDecr (hw:Decr B b) {r:R} (hr:0<r) (hr':r≤1):
  Decr B (fW b r):=by
 constructor
 ·intro i
  unfold fW
  split
  ·exact hw.pos _
  ·exact mP hr (hw.pos _)
 intro i j hij
 have h:=hw.anti hij
 simp only[fW]
 split_ifs with a c c
 ·exact h
 ·have:=Fin.lt_def.mp hij
  omega
 ·refine lelt ?_ h
  have J:j≠0:=(lelt (Fin.zero_le _) hij).ne'
  simp only[wd,ite_eq_right J,div_one]
  exact sq_le_sq' (by linarith [mP hr (hw.pos j),hw.pos j])
   (mul_le_of_le_one_left (hw.pos j).le hr')
 ·rw[mul_pow,mul_pow,mdA,mdA (r^2)]
  exact tL h (sP hr)
lemma decreasing (hB:0≤B) (hw:Decr B b):StrictAnti b:=by
 intro i j hij
 have h:=hw.anti hij
 have J:j≠0:=(lelt (Fin.zero_le _) hij).ne'
 simp only[wd,ite_eq_right J,div_one]at h
 have h':b j^2<b i^2:=by
  refine h.trans_le (div_le_self (sN _) ?_)
  split<;>linarith
 exact lng fun E=>h'.not_ge (pow_le_pow_left₀ (hw.pos i).le E _)
def Bad (k:Ix m→Vs m) (b:Vs m) (r:R) (f:Vs m):=
 let u:=fW b r
 let v:=mat k u f
 0≤f 0∧0≤u⬝ᵥf∧(∃i,row k u f i≤0)∧v=‖v‖•f∧
  Bound (DF (mat k u) ‖v‖)
lemma fc (b:Vs m):Continuous (fW b):=by
 apply continuous_pi
 intro i
 unfold fW
 split<;>fun_prop
lemma mc (k:Ix m→Vs m):Continuous (fun p:Vs m × Vs m=> mat k p.1 p.2):=by
 apply continuous_pi
 intro i
 simp only[mv,row]
 fun_prop
lemma closedQ {Y:Type} [TopologicalSpace Y] (Q:Y→Form (Vs m))
  (h:∀x y,Continuous fun p=>Q p x y):IsClosed {p | Bound (Q p)}:=by
 simp only[Bound,imp_iff_not_or,not_lt,ofPred_forall,ofPred_or]
 apply isClosed_iInter
 intro x
 apply isClosed_iInter
 intro y
 exact (isClosed_le cct (h x x)).union
  (isClosed_le ((h x x).mul (h y y)) ((h x y).pow 2))
lemma rc (k:Ix m→Vs m) (i):
  Continuous (fun p:Vs m × Vs m=>row k p.1 p.2 i):=by
 unfold row
 fun_prop
lemma closedBad (k:Ix m→Vs m) (b:Vs m):
  IsClosed {p:R × Vs m | Bad k b p.1 p.2}:=by
 let u (p:R × Vs m):=fW b p.1
 let v (p:R × Vs m):=mat k (u p) p.2
 have U:Continuous u:=(fc b).comp continuous_fst
 have V:Continuous v:=by
  change Continuous ((fun p:Vs m × Vs m=> mat k p.1 p.2)∘fun p:R × Vs m=>(u p,p.2))
  exact (mc k).comp (U.prodMk csnd)
 have h1:IsClosed {p:R × Vs m | 0≤p.2 0}:=
  isClosed_le cct ((continuous_apply 0).comp csnd)
 have h2:IsClosed {p | 0≤u p⬝ᵥp.2}:=isClosed_le cct (U.dotProduct csnd)
 have h3:IsClosed {p | ∃i,row k (u p) p.2 i≤0}:=by
  rw[ofPred_exists]
  exact isClosed_iUnion_of_finite fun i=> isClosed_le ((rc k i).comp
   (U.prodMk csnd)) cct
 have h4:IsClosed {p | v p=‖v p‖•p.2}:=
  isClosed_eq V (V.norm.smul csnd)
 have h5:IsClosed {p | Bound (DF (mat k (u p)) ‖v p‖)}:=by
  apply closedQ (fun p=>DF (mat k (u p)) ‖v p‖)
  intro x y
  simp only[dual_apply]
  exact (V.norm.mul cct).sub (((mc k).comp (U.prodMk
   (cct (y:=x)))).dotProduct cct)
 exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
lemma buildBad (K:Kern k) (b:Vs m) {r:R} (T:0<t)
  (hi:IndexOne (DF (mat k (fW b r)) t))
  (F:mat k (fW b r) f=t•f) (U:‖f‖=1)
  (h0:0≤f 0) (hp:0≤fW b r⬝ᵥf)
  (hn:∃i,row k (fW b r) f i≤0):Bad k b r f:=by
 have h:‖mat k (fW b r) f‖=t:=by
  rw[F,norm_smul,U,mO,nabs,absP T]
 unfold Bad
 dsimp only
 rw[h]
 exact ⟨h0,hp,hn,F,bound (dsym (sym K _) t) hi⟩
abbrev Good (k:Ix m→Vs m) (b:Vs m):=LogSites.Pick (mat k b) b SO
lemma good (K:Kern k) (S:Slide k) {r:R} (B:∀i,0<fW b r i)
  (A:StrictAnti (fW b r)) (hp:LogSites.Pick (mat k (fW b r)) (fW b r))
  (D:∀f,‖f‖=1→Bad k b r f→False):Good k (fW b r):=by
 intro t T hi hn
 obtain ⟨v,V,hv',hr,M⟩:=hp t T hi hn
 let c:=‖v‖⁻¹
 have C:0<c:=ip (norm_pos_iff.mpr hv')
 let f:=c•v
 have E:mat k (fW b r) f=t•f:=by rw[show f=c•v from rfl,ms,V,smul_comm]
 have U:‖f‖=1:=by
  rw[norm_smul,nabs,absP C]
  exact im (norm_ne_zero_iff.mpr hv')
 have h0:f 0≠0:=fun e=>
  (nnz (U.trans_ne one_ne_zero)) (simple K S B A T hi
   ((dual_null_iff f).mpr E) e)
 have hm':fW b r⬝ᵥf≤0:=by
  rw[dotProduct_smul]
  exact mD C.le M
 refine ⟨f,E,nnz (U.trans_ne one_ne_zero),?_,hm'⟩
 intro i j hij hi' J
 rcases lt_or_gt_of_ne h0 with h|h
 ·apply D (-f) (by rwa[norm_neg])
  apply buildBad K b T hi (by rw[map_neg,E,smul_neg]) (by rwa[norm_neg])
   (by simpa using h.le) (by rwa[dotProduct_neg,neg_nonneg])
  refine ⟨j,?_⟩
  have H:=congrFun E j
  rw[mv,psm,smm]at H
  have hh':=(mPL (B j)).mp (H.symm ▸ mP T J)
  simpa only[row,Pi.neg_apply,mul_neg,sng,neg_nonpos]using hh'.le
 ·exact row_scale hr C.le 0 i j
   (fpos (by intro a;rw[a]at hi';exact h.not_ge hi'.le)) hij h hi' J
lemma goodLim (K:Kern k) {r:R} {w:ℕ→R} (hw:Tendsto w atTop (𝓝 r))
  (h:∀n,Good k (fW b (w n))):Good k (fW b r):=by
 let L:=fun n=> mat k (fW b (w n))
 have F:Tendsto (fun n=>fW b (w n)) atTop (𝓝 (fW b r)):=
  (fc b).continuousAt.tendsto.comp hw
 have M:Moves L (mat k (fW b r)):=by
  intro l hl u u0 U
  have e:=((mc k).tendsto (fW b r,u0)).comp ((F.comp hl).prodMk_nhds U)
  simpa only[Function.comp_def,L]using e
 refine LogSites.pick_limit F SO ?_ ?_ M (sym K _) (fun n=> sym K _) h
 ·intro u c O C i j hij hi J
  simp only[psm,smm]at hi J
  exact O i j hij (tML (by rwa[mZ]) C.le)
   ((mPL C).mp J)
 intro u f ht' O i j hij hi J
 obtain ⟨n,hn,hj'⟩:=(((tpi ht' i).eventually (gnh hi)).and
  ((tpi ht' j).eventually (lnh J))).exists
 exact O n i j hij hn hj'
lemma shellData {N:ℕ} {a:R} (hn:1≤N) (A:0<a)
  (hb:a< min 2 (N:R)) (M:ℕ) (hm:0< m) {d:R} (hB:0≤B) (D:0<d):
  Kern (fun i j:Ix m=>Sh N a M (pt B d i) (pt B d j)):=by
 have hN:0<(N:R):=by exact_mod_cast hn
 have h:=hb.trans_le (minR _ _)
 have C (j:ℕ):0<TF079Angular.c N (((N:R)-a)/2) 1 j:=
  cpA hN (by linarith) (by linarith [hb.trans_le (min_le_left _ _)]) one_pos _
 have X (i:Ix m):0<pt B d i:=by unfold pt;positivity
 let l:Ix m:=⟨1,by omega⟩
 have L:pt B d (0:Ix m)<pt B d l:=
  tR (add_lt_add_right (Nat.cast_lt.mpr (show (0:ℕ)<1 by decide)) _) D
 have S:(Finset.range (M+1)).Nonempty:=⟨0,by simp⟩
 refine ⟨?_,?_,l,rfl,?_,?_⟩
 ·intro i j
  exact Finset.sum_pos (fun j _=> mP (mP (C j)
   (rP (lt_min (X _) (X _)) _))
   (rP (lt_max_of_lt_left (X _)) _)) S
 ·intro i j
  simp only[Sh,Ch,min_comm (pt B d i),max_comm (pt B d i)]
 ·apply sumLE
  intro j _
  simp only[Ch,min_self,max_self,minEL L.le,maxER L.le]
  exact mR (mL
   (rle (X _).le L.le (div_nonneg (by positivity) (A.trans h).le)) (C j).le)
   (rP (X _) _).le
 ·refine Finset.sum_lt_sum_of_nonempty S fun j _=>?_
  simp only[Ch,min_self,max_self,mA,←rA (X l),←rA (X 0)]
  refine tL (Real.rpow_lt_rpow_of_neg (X 0) L ?_) (C j)
  rw[←add_div]
  exact div_neg_of_neg_of_pos (by linarith) hN
lemma crossPos (K:Kern k) (B:∀i,0<b i) (r:R) (T:0≤t)
  (hi:Bound (DF (mat k (fW b r)) t)):0<t:=by
 rcases T.eq_or_lt with h|h
 ·subst t
  obtain ⟨j,J,h1,h2⟩:=K.corner
  let e (i:Ix m):Vs m:=Pi.single i 1
  have H (i l:Ix m):DF (mat k (fW b r)) 0 (e i) (e l)=
    -(fW b r l*(k l i*fW b r i)):=by
   rw[TF079Planar.dual_apply,zm,zero_sub]
   simp[e,mv,row,Pi.single_apply]
  have h0:fW b r 0=b 0:=by simp[fW]
  have h':fW b r j=b j:=by simp[fW,J]
  have U:=hi (e 0) (e j) (by
   rw[H,h0]
   exact neg_neg_of_pos (mP (B _) (mP (K.pos _ _) (B _))))
  rw[H,H,H,h0,h',K.sym j 0]at U
  have hdet:k 0 j*k 0 j<k 0 0*k j j:=
   (tR (h1.trans_lt h2) (K.pos 0 j)).trans_le
    (mL h1 (K.pos _ _).le)
  linarith only[U,tL hdet
   (mP (sP (B 0)) (sP (B j)))]
 exact h
lemma start (K:Kern k) (B:∀i,0<b i) (A:StrictAnti b)
  (T:0<t) (F:mat k (fW b 0) f=t•f)
  (G:0≤f 0) (Z:f≠0) (hp:0≤fW b 0⬝ᵥf)
  (hn:∃i,row k (fW b 0) f i≤0):False:=by
 obtain ⟨j,J,h₁,h2⟩:=K.corner
 have hj':0<j:=by change 0<j.val;omega
 have pair (v:Vs m):fW b 0⬝ᵥv=b 0*v 0+b j*v j:=by
  rw[dotProduct,←Finset.sum_subset (Finset.subset_univ {0,j}) ?_,Finset.sum_pair hj'.ne]
  ·simp[fW,J]
  ·intro i _ hi
   simp only[Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,Fin.val_zero]at hi
   have L: ¬ i.val≤1:=by omega
   simp[fW,L]
 have mass (i):row k (fW b 0) f i=k i 0*(b 0*f 0)+k i j*(b j*f j):=by
  simpa only[row,dotProduct,mLC,mA,mC] using
   pair (fun l=>k i l*f l)
 have ev (i):=congrFun F i
 simp only[mv,mass,psm,smm]at ev
 have e0:=ev 0
 have e1:=ev j
 simp[fW,J,K.sym j 0]at e0 e1
 rw[pair]at hp
 have h0:0<f 0:=by
  refine G.lt_of_ne ?_
  intro E
  simp[←E,(B 0).ne',(B j).ne',(K.pos 0 j).ne']at e0
  apply Z
  funext i
  simpa[←E,e0,T.ne']using (ev i).symm
 have h1:f j<0:=by
  obtain ⟨i,hi⟩:=hn
  rw[mass]at hi
  by_contra! h
  exact hi.not_gt (aPN
   (mP (K.pos _ _) (mP (B _) h0))
   (mN (K.pos _ _).le (mN (B _).le h)))
 have hlo:b 0^2*(k 0 0-k 0 j)≤t:=by
  apply (mul_le_mul_iff_left₀ h0).mp
  linarith only[e0,mN (mP (B 0) (K.pos 0 j)).le hp]
 have hup:t≤b j^2*(k j j-k 0 j):=by
  apply (mul_le_mul_iff_left₀ (neg_pos.mpr h1)).mp
  linarith only[e1,mN (mP (B j) (K.pos 0 j)).le hp]
 exact (hlo.trans hup).not_gt (mul_lt_mul_of_nonneg_of_pos
  ((sq_lt_sq₀ (B j).le (B 0).le).mpr (A hj')) (sub_le_sub h2.le le_rfl)
  (sN _) (sp (h₁.trans_lt h2)))
lemma path (K:Kern k) (hs:Slide k) (hB:0≤B) (hb:Decr B b)
  (hp:∀b:Vs m,(∀i,0<b i)→LogSites.Pick (mat k b) b)
  (hr:∀b:Vs m,Decr B b→StrictAnti (fun i=>∑j,k i j*b j^2)):
  Rule (mat k b):=by
 let S:=(Icc (0:R) 1 ×ˢ sphere (0:Vs m) 1)∩{p | Bad k b p.1 p.2}
 have C:IsCompact S:=(isCompact_Icc.prod (isCompact_sphere _ _)).inter_right (closedBad k b)
 have hgood (r:R) (h:r∈Ioc (0:R) 1) (M:∀p∈S,r<p.1):
   Good k (fW b r):=by
  have hw:=fadeDecr hb h.1 h.2
  apply good K hs hw.pos (decreasing hB hw) (hp _ hw.pos)
  intro f F E
  exact (lt_irrefl r) (M (r,f) ⟨⟨⟨h.1.le,h.2⟩,by simpa[mem_sphere]using F⟩,E⟩)
 by_cases h:S.Nonempty
 ·obtain ⟨⟨r,g⟩,⟨⟨X,U⟩,h0,M,hn,E,hi⟩,hmin⟩:=
   C.exists_isMinOn h continuous_fst.continuousOn
  change r∈Icc (0:R) 1 at X
  change g∈sphere (0:Vs m) 1 at U
  rw[mem_sphere,dZ]at U
  have G:=nnz (U.trans_ne one_ne_zero)
  let t:=‖mat k (fW b r) g‖
  have T:0<t:=crossPos K hb.pos r (nN _) hi
  have hr':0<r:=by
   rcases X.1.eq_or_lt with e|e
   ·subst r
    exact (start K hb.pos (decreasing hB hb) T E h0 G M hn).elim
   ·exact e
  have hw:=fadeDecr hb hr' X.2
  have A:=decreasing hB hw
  have Z:Null (DF (mat k (fW b r)) t) g:=(dual_null_iff g).mpr E
  obtain ⟨hneg,J⟩:=mixNeg K hw.pos G M hn Z
  have hidx:IndexOne (DF (mat k (fW b r)) t):=by
   refine ⟨|g|,hneg,?_⟩
   intro v V
   have e:=hi |g| v hneg
   rw[V,zero_pow (by decide:2≠0)]at e
   exact nonneg_of_mul_nonpos_right e hneg
  have h0':0<g 0:=lene h0 fun e=>
   G (simple K hs hw.pos A T hidx Z e.symm)
  obtain ⟨w,-,hw',hw''⟩:=exists_seq_strictMono_tendsto' hr'
  have hlim:Good k (fW b r):=goodLim K hw'' fun n=>
   hgood _ ⟨(hw' n).1,(hw' n).2.le.trans X.2⟩ fun p hp'=>
    (hw' n).2.trans_le (hmin hp')
  obtain ⟨f,F,U,O,hf'⟩:=hlim t T hidx ⟨g,Z,G⟩
  exact (unique K hs hw.pos A (hr _ hw) T hidx F
   U O hf' E h0' J M).elim
 ·have G:=hgood 1 ⟨one_pos,le_rfl⟩ fun p hp=>(h ⟨p,hp⟩).elim
  rw[show fW b 1=b by ext i;simp[fW]]at G
  intro t T hi hn
  obtain ⟨f,F,U,O,-⟩:=G t T hi hn
  exact ⟨f,F,U,O⟩
end J11
lemma sample {N:ℕ} {a:R} (hn:1≤N) (A:0<a)
  (hb:a< min 2 (N:R)) (S:∀M,Shift N a M):SampleRule N a:=by
 intro M
 obtain ⟨B,hB,hr⟩:=decRows hn A hb M
 refine ⟨B,hB,?_⟩
 intro m hm d D b hw
 apply J11.path (J11.shellData hn A hb M hm hB D) _ hB hw _ (hr m hm d D)
 ·intro f
  have e (i:Fin m):pt B d i.castSucc+d=pt B d i.succ:=by
   simp only[pt,Fin.val_castSucc,Fin.val_succ,ca,Nat.cast_one]
   ring
  have h:=S M (fun i:Fin m=>pt B d i.castSucc) f
   (by intro i;unfold pt;positivity) d D.le
  simpa only[e]using h
 ·exact selectRows A hb M B d hB D
namespace A11
open TF079Angular
lemma expand {N:ℕ} {a:R} (hn:1≤N) (B:a< min 2 (N:R))
  {e:X N} (E:‖e‖=1) {r:R} (hr:r∈Ico (0:R) 1):
  HasSum (fun j=>c N (((N:R)-a)/2) 1 j*r^(2*j))
   (((sph N).real univ)⁻¹*∫θ:S N,‖e-r•(θ:X N)‖^(a-(N:R))∂sph N):=by
 let b:=((N:R)-a)/2
 let M:=(σ N).real univ
 have h1:1≤(N:R):=by exact_mod_cast hn
 have hn':0<(N:R):=zero_lt_one.trans_le h1
 have hb':0<b:=half_pos (sp (B.trans_le (minR _ _)))
 have A:0<b+1-(N:R)/2:=by unfold b;linarith [(lmi B).1]
 have hM:0<M:=sphere_mass hn
 have hom (j:ℕ):c N b M j=M*c N b 1 j:=by
  induction j with
  | zero=> simp[c]
  | succ j ih=>rw[c,c,ih,mLC]
 have h (t:R) (T:t∈Ico (0:R) 1): |t| <1:=by
  rw[abs0 T.1];exact T.2
 have heq:F e b r=model N b M r:=
  system_unique h1 (fun t T=>actual_system E (h t T) b)
   (fun t T=> model_system hn' hb' A hM t (h t T)) (G_zero e b) (by simp[companion])
   ((F_zero e b).trans (model_zero _ _ M).symm)
   (fun t T=> model_pos hn' hb' A hM (h t T)) hr.1 hr.2
 have hker (θ:S N):‖e-r•(θ:X N)‖^(a-(N:R))=den r (cosine e θ)^(-b):=by
  rw[den_norm E,←Real.rpow_two,←Real.rpow_mul (nN _)]
  congr 1
  unfold b;ring
 have hx: |r^2| <1:=by rw[abs_pow];nlinarith [absN r,h r hr]
 simp_rw[hker,pow_mul r 2]
 change HasSum _ (M⁻¹*F e b r)
 rw[heq]
 have H:HasSum (fun j=>M⁻¹*(c N b M j*(r^2)^j)) (M⁻¹*model N b M r):=
  (series_summable (c_good hn' hb' A hM) hx).hasSum.mul_left M⁻¹
 simp only[hom,mA,inv_mul_cancel_left₀ hM.ne']at H
 exact H
lemma channel {N:ℕ} {x y:R} (hn:1≤N) (X:0<x) (Y:0<y)
  (a:R) (j:ℕ):
  Ch N a j (x^N) (y^N)=(max x y)^(a-(N:R))*
   (c N (((N:R)-a)/2) 1 j*(min x y/max x y)^(2*j)):=by
 have dn:(N:R)≠0:=by positivity
 have L:=lt_min X Y
 have K:=X.trans_le (maxL x y)
 rw[Ch,←min_pow_of_nonneg X.le Y.le,←max_pow_of_nonneg X.le Y.le,
  ←Real.rpow_natCast_mul L.le,←Real.rpow_natCast_mul K.le,
  md _ dn,md _ dn,Real.rpow_sub K,←Real.rpow_natCast
  (min x y/max x y),Real.div_rpow L.le K.le,Nat.cast_mul,Nat.cast_ofNat]
 ring
end A11
open TF079Angular in
lemma meshAngular {N:ℕ} {a:R} (hn:1≤N) (_ha:0<a) (B:a< min 2 (N:R)):
  ∀z y:X N,0<‖z‖→0<‖y‖→‖z‖≠‖y‖→
  HasSum (fun j=>rieszConstant N a*Ch N a j (‖z‖^N) (‖y‖^N)) (meanK a z y):=by
 intro z y Z Y hne
 let e:=‖z‖⁻¹•z
 have E:‖e‖=1:=by
  unfold e
  rw[norm_smul,nabs,absP (ip Z),im Z.ne']
 let l:=min ‖z‖ ‖y‖
 let m:=max ‖z‖ ‖y‖
 have M:0< m:=Z.trans_le (maxL _ _)
 have hlm:l< m:=min_lt_max.mpr hne
 have hs:=A11.expand hn B E (show l/m∈Ico (0:R) 1 from
  ⟨(dP (lt_min Z Y) M).le,(div_lt_one M).mpr hlm⟩)
 have h (θ:S N):‖z-‖y‖•(θ:X N)‖=m*‖e-(l/m)•(θ:X N)‖:=by
  have H:=angle_norm Z Y E (theta_norm θ)
  rwa[show ‖z‖•e=z from smul_inv_smul₀ Z.ne' z]at H
 have h1:=hs.mul_left (m^(a-(N:R)))
 have h2:=h1.mul_left (rieszConstant N a)
 unfold meanK Spectral079.Gal.average
 simp_rw[A11.channel hn Z Y,
  rieszKernel_eq_norm_rpow (B.trans_le (minR _ _)),h,
  Real.mul_rpow M.le (nN _),←mA (rieszConstant N a) (m^(a-(N:R))),imul]
 convert h2 using 1
 ring
lemma meshC11 {N:ℕ} {a:R} {w:R→R} (hw:Wt N a w) {T:Op N}
  (ht:Acts a w T) {δ:R} (D:0<δ):
  ∃ (W:R) (E:H N→L[R] Spectral079.Gal.H N W),0<W∧
   (∀f:H N,∀ᵐ x∂cM N W,
    (E f).val x=√(w ‖x‖)*f.val x)∧
   ∀x y:H N, |inner R x (T y)-pairing a (E x) (E y)| ≤δ*‖x‖*‖y‖:=by
 obtain ⟨S,hs,ap⟩:=C11.construct hw
 have e:S=T:=by
  apply ContinuousLinearMap.ext
  intro f
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards[hs.act f,ht.act f]with x X Y using X.trans Y.symm
 subst S
 obtain ⟨W,U,hR,-,⟨E,hE,hp⟩,hu⟩:=ap δ D
 refine ⟨W,E,hR,hE,fun x y=>?_⟩
 rw[←hp,←isr]
 exact (bound_inner (W:=T-U) x y).trans
  (mR (mR hu.le (nN _)) (nN _))
namespace M11
open Spectral079 Metric
abbrev F (N:ℕ) (W:R):=Spectral079.Gal.H N W
variable {N m:ℕ} {W a B d:R} {w:R→R}
def cube (N:ℕ) (t:R):={x:X N | ‖x‖^N<t}
def unit (N:ℕ):=dv.real (ball (0:X N) 1)
lemma cube_ball (hN:1≤N) {t:R} (T:0≤t):
  cube N t=ball 0 (t^((N:R)⁻¹)):=by
 ext x
 rw[mem_ball_zero_iff,←powLT (nN x)
  (rn T _) (show N≠0 by omega),Real.rpow_inv_natCast_pow T (by omega)]
 rfl
lemma vol (hN:1≤N) {t:R} (T:0≤t):
  dv.real (cube N t)=t*unit N:=by
 let:NeZero N:=⟨by omega⟩
 rw[cube_ball hN T,Measure.real,Measure.addHaar_ball _ _ (rn T _),
  ENNReal.toReal_mul,tof (by positivity)]
 simp only[X,TfcTf000.Space,finrank_euclideanSpace_fin,Real.rpow_inv_natCast_pow T
  (show N≠0 by omega),unit,Measure.real]
lemma unitPos (N):0<unit N:=
 ENNReal.toReal_pos (measure_ball_pos dv _ zero_lt_one).ne' measure_ball_ne_top
structure Cells (N:ℕ) (W:R) where
 m:ℕ
 B:R
 d:R
 hn:1≤N
 hr:0<W
 hm:0< m
 hb:0≤B
 hd:0<d
 last:(B+1+(m:R))*d=W^N
namespace Cells
variable (C:Cells N W)
def loc (i:Ix C.m):=pt C.B C.d i
def low (i):=C.loc i-wd C.B i*C.d
def cut (i):={r:R | 0≤r∧r^N∈Ico (C.low i) (C.loc i)}
def cell (i):={x:X N | ‖x‖∈C.cut i}
lemma wp (i:Ix C.m):0<wd C.B i:=by
 have:=C.hb;unfold wd;split<;>positivity
lemma wl (i:Ix C.m):wd C.B i≤C.B+1:=by
 unfold wd;split
 ·exact le_rfl
 exact le_add_of_nonneg_left C.hb
lemma sub (i):C.cell i⊆ball 0 W:=by
 intro x X
 apply mem_ball_zero_iff.mpr
 apply (powLT (nN x) C.hr.le (by have:=C.hn;omega:N≠0)).mp
 rw[←C.last]
 exact X.2.2.trans_le (mR
  (add_le_add_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) _) C.hd.le)
lemma measure (i):(cM N W).real (C.cell i)=wd C.B i*(C.d*unit N):=by
 have h:0≤C.low i:=snn0 (mR
  ((C.wl i).trans (aR (by positivity))) C.hd.le)
 have h':C.low i<C.loc i:=sub_lt_self _ (mP (C.wp i) C.hd)
 have E:C.cell i=cube N (C.loc i) \ cube N (C.low i):=by
  ext x
  simp only[cell,cut,mem_ofPred_eq,mem_Ico,cube,Set.mem_sdiff,not_lt,true_and,nN,and_comm]
 have hf:dv (cube N (C.loc i))≠ ⊤:=by
  rw[cube_ball C.hn (h.trans h'.le)]
  exact measure_ball_ne_top
 rw[Measure.real,cM,Measure.restrict_apply' mbll,inter_eq_left.mpr (C.sub i),
  ←Measure.real,E,measureReal_sdiff (fun _ X=>lt_trans X h')
   (by rw[cube_ball C.hn h];exact mbll) hf,
  vol C.hn (h.trans h'.le),vol C.hn h,low]
 ring
def S:Shells N W C.m where
 cut:=C.cut
 meas _:=measurableSet_Ici.inter (measurableSet_Ico.preimage (measurable_id.pow_const N))
 ordered i j hij r hr s hs:=by
  have J:j≠0:=(lelt (Fin.zero_le _) hij).ne'
  have L:(i.val:R)+1≤j.val:=by exact_mod_cast Nat.succ_le_of_lt hij
  have h:C.loc i≤C.low j:=by
   simp only[low,wd,ite_eq_right J,loc,pt]
   nlinarith [mR L C.hd.le]
  exact lng fun E=>
   (hr.2.2.trans_le (h.trans hs.2.1)).not_ge (pow_le_pow_left₀ hs.1 E N)
 thick i:=(ENNReal.toReal_pos_iff.mp
  ((mP (C.wp i) (mP C.hd (unitPos N))).trans_eq (C.measure i).symm)).1
def atR (r:R):Ix C.m:=by
 classical
 exact if h:∃i,r∈C.cut i then h.choose else 0
def idx (x:X N):=C.atR ‖x‖
def sample (x:X N):=C.loc (C.idx x)
lemma inside {x:X N} (hx:‖x‖<W):x∈C.S.cell (C.idx x):=by
 classical
 have F:‖x‖^N<(C.B+1+(C.m:R))*C.d:=by
  rw[C.last]
  exact (powLT (nN x) C.hr.le (by have:=C.hn;omega)).mpr hx
 have E:∃j:ℕ,‖x‖^N<(C.B+1+(j:R))*C.d:=⟨_,F⟩
 let i:Ix C.m:=⟨Nat.find E,Nat.lt_succ_of_le (Nat.find_min' E F)⟩
 have V:∃i,‖x‖∈C.cut i:=by
  refine ⟨i,nN x,?_,Nat.find_spec E⟩
  by_cases h:i=0
  ·rw[h]
   simp[low,wd,loc,pt]
  have hi:1≤ i.val:=fpos h
  have L:=lngt (Nat.find_min E (m:=i.val-1) (show i.val-1< i.val by omega))
  rw[Nat.cast_sub hi,Nat.cast_one]at L
  simp only[low,wd,ite_eq_right h,loc,pt]
  linarith
 rw[idx,atR,dite_eq_left V]
 exact V.choose_spec
lemma index {x:X N} {i} (hi:x∈C.S.cell i):C.idx x=i:=
 C.S.unique (C.inside (mbz (C.sub i hi))) hi
lemma fits {x:X N} (hx:‖x‖<W):
  ‖x‖^N<C.sample x∧C.sample x≤‖x‖^N+(C.B+1)*C.d:=by
 have h:‖x‖^N∈Ico (C.low (C.idx x)) (C.sample x):=(C.inside hx).2
 exact ⟨h.2,(sub_le_iff_le_add.mp h.1).trans
  (add_le_add_right (mR (C.wl _) C.hd.le) _)⟩
def mass (w:R→R) (i:Ix C.m):=
 ∫x in C.S.cell i,w ‖x‖∂cM N W
def len (w:R→R) (i:Ix C.m):=√(C.mass w i)
lemma strict (i:Ix C.m) {f g:X N→R}
  (hf:Integrable f (cM N W)) (G:Integrable g (cM N W))
  (h:∀x∈C.S.cell i,f x<g x):
  (∫x in C.S.cell i,f x∂cM N W)<∫x in C.S.cell i,g x∂cM N W:=by
 rw[←sub_pos,←integral_sub G.integrableOn hf.integrableOn]
 have hp:∀ᵐ x∂(cM N W).restrict (C.S.cell i),0≤g x-f x:=by
  filter_upwards[ram (C.S.measurable i)]with x hx using (sp (h x hx)).le
 apply (integral_pos_iff_support_of_nonneg_ae hp (G.integrableOn.sub hf.integrableOn)).mpr
 rw[Measure.restrict_apply' (C.S.measurable i)]
 exact (C.S.thick i).trans_le (measure_mono fun x hx=>⟨(sp (h x hx)).ne',hx⟩)
lemma wint (hw:Wt N a w) (W:R):Integrable (fun x:X N=>w ‖x‖) (cM N W):=by
 apply Integrable.of_bound (C11.measurable hw).aestronglyMeasurable (w 0)
 filter_upwards with x
 rw[n0 (hw.pos _ (nN x)).le]
 exact hw.anti.antitoneOn (mem_Ici.mpr le_rfl) (nN _) (nN _)
lemma massPos (hw:Wt N a w) (i):0<C.mass w i:=by
 simpa only[integral_zero,mass]using C.strict i (integrable_const 0) (wint hw W)
  (fun x _=>hw.pos _ (nN x))
lemma lenPos (hw:Wt N a w) (i):0<C.len w i:=rtP (C.massPos hw i)
lemma decay (hw:Wt N a w) {c:R} (hc:0<c):
  Decr C.B (fun i=>c*C.len w i):=by
 refine ⟨fun i=> mP hc (C.lenPos hw i),?_⟩
 intro i j hij
 let μ:=cM N W
 have V:=wint hw W
 have h:(μ.real (C.S.cell i))*C.mass w j<μ.real (C.S.cell j)*C.mass w i:=by
  unfold mass
  rw[←imul,←smm,←setIntegral_const]
  apply C.strict j (V.const_mul _) (integrable_const _)
  intro y Y
  rw[←smm,←setIntegral_const]
  exact C.strict i (integrable_const _) V fun x X=>
   hw.anti (nN _) (nN _) (C.S.ordered i j hij _ X _ Y)
 rw[show μ.real (C.S.cell i)=_ from C.measure i,show μ.real (C.S.cell j)=_ from C.measure j]at h
 have L:wd C.B i*C.mass w j<wd C.B j*C.mass w i:=by
  apply lt_of_mul_lt_mul_right _ (mP C.hd (unitPos N)).le
  linarith only[h]
 dsimp only[len]
 rw[mul_pow,mul_pow,sqt (C.massPos hw _).le,sqt (C.massPos hw _).le,
  div_lt_div_iff₀ (C.wp _) (C.wp _)]
 linarith only[tL L (pow_pos hc 2)]
def diag (b:Vs m):=LinearMap.mul R (Vs m) b
lemma onePos:∀r,0<(1:C(R,R)) r:=fun _=>zero_lt_one
def put:=(C.S.inject onePos).comp (diag (C.S.weight 1))
lemma putVal (v):∀ᵐ x∂cM N W,(C.put v).val x=v (C.idx x):=by
 filter_upwards[C.S.inject_val onePos (diag (C.S.weight 1) v),
  ram mbll]with x X Y
 have hi:=C.inside (mbz Y)
 refine X.trans ?_
 rw[ss1 (C.idx x) (mu _)]
 ·rw[Shells.row,imem hi]
  change _⁻¹*(C.S.weight 1 (C.idx x)*v (C.idx x))*(1:R)⁻¹=_
  rw[inv_mul_cancel_left₀ (C.S.weight_pos onePos _).ne',inv_one,mO]
 intro j _ J
 rw[Shells.row,indicator_of_notMem (show x∉C.S.cell j from fun h=>J (C.index h).symm),mZ]
lemma read (v:Vs C.m) (f:F N W):
  Integrable (fun x=>v (C.idx x)*f.val x) (cM N W)∧
  (∫x,v (C.idx x)*f.val x∂cM N W)=∑i,v i*C.S.slice i f:=by
 let g i:=fun x=>v i*(C.S.atoms i x*f.val x)
 have G (i):Integrable (g i) (cM N W):=
  ((C.S.atom_mem i).integrable_mul (lpm f.val)).const_mul _
 have E:(fun x=>v (C.idx x)*f.val x)=ᵐ[cM N W] fun x=>∑i,g i x:=by
  filter_upwards[ram mbll]with x X
  rw[ss1 (C.idx x) (mu _)]
  ·simp only[g,Shells.atoms,imem (C.inside (mbz X)),om]
  intro j _ J
  simp only[g,Shells.atoms,indicator_of_notMem (show x∉C.S.cell j from fun h=>
   J (C.index h).symm),zm,mZ]
 refine ⟨(integrable_finsetSum _ (fun i _=>G i)).congr E.symm,?_⟩
 rw[ic E,integral_finsetSum _ (fun i _=>G i)]
 simp only[g,imul,C.S.atom_integral]
lemma dual (f:F N W) (v):inner R f (C.put v)=∑i,v i*C.S.slice i f:=by
 change inner R f.val (C.put v).val=_
 rw[iL2,←(C.read v f).2]
 apply ic
 filter_upwards[C.putVal v]with x X
 rw[ia,X,mC]
open ContinuousLinearMap
variable (hw:Wt N a w) {E:H N→L[R] F N W}
 (hE:∀f:H N,∀ᵐ x∂cM N W,(E f).val x=√(w ‖x‖)*f.val x)
def inject (w:R→R) (E:H N→L[R] F N W):=
 (adjoint E).toLinearMap.comp (C.put.comp (diag fun i=>(C.len w i)⁻¹))
include hw hE in
lemma injVal (v):∀ᵐ x∂dv,(C.inject w E v).val x=
  (ball 0 W).indicator (fun z=>√(w ‖z‖)*((C.len w (C.idx z))⁻¹*v (C.idx z))) x:=by
 let g (x:X N):=√(w ‖x‖)*((C.len w (C.idx x))⁻¹*v (C.idx x))
 let u:=C.put (diag (fun i=>(C.len w i)⁻¹) v)
 have he:(fun x=>√(w ‖x‖)*u.val x)=ᵐ[cM N W] g:=by
  filter_upwards[C.putVal (diag (fun i=>(C.len w i)⁻¹) v)]with x hx
  unfold u;rw[hx];rfl
 have M:MemLp ((ball 0 W).indicator g) 2 dv:=by
  rw[memLp_indicator_iff_restrict mbll.nullMeasurableSet]
  refine (memLp_congr_ae he).mp ?_
  apply (lpm u.val).of_le_mul (c:=√(w 0))
   ((C11.measurable hw).sqrt.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
  filter_upwards with x
  rw[Pi.mul_apply,norm_mul,n0 (Real.sqrt_nonneg _)]
  exact mR (Real.sqrt_le_sqrt
   (hw.anti.antitoneOn (mem_Ici.mpr le_rfl) (nN x) (nN x))) (nN _)
 have hr:M.toLp _∈H N:=by
  refine ⟨fun r=> if r<W then √(w r)*((C.len w (C.atR r))⁻¹*v (C.atR r)) else 0,?_⟩
  filter_upwards[M.coeFn_toLp]with x hx
  rw[hx]
  simp only[indicator,mem_ball_zero_iff,idx,g]
 suffices C.inject w E v=⟨_,hr⟩ by rw[this];exact M.coeFn_toLp
 apply ext_inner_left R
 intro f
 change inner R f (adjoint E u)=inner R f.val (M.toLp _)
 rw[adjoint_inner_right]
 change inner R (E f).val u.val=_
 simp only[iL2,ia]
 have h:(fun x=>f.val x*(M.toLp _) x)=ᵐ[dv]
   (ball 0 W).indicator (fun x=>f.val x*g x):=by
  filter_upwards[M.coeFn_toLp]with x hx
  rw[hx,←indicator_mul_right]
 rw[ic h,integral_indicator mbll]
 apply ic
 filter_upwards[hE f,he]with x hx Y
 rw[hx,←Y];ring
include hE in
def projection:Projection (IdH N) C.m where
 P:=LinearMap.pi fun i=>(C.len w i)⁻¹•((C.S.shellsLinear i).comp E.toLinearMap)
 J:=C.inject w E
 retract v:=by
  ext i
  let d:=(C.len w i)⁻¹*v i
  have hi:C.S.slice i (E (C.inject w E v))=C.len w i^2*d:=by
   rw[Shells.slice,len,sqt (C.massPos hw i).le,mass,←integral_mul_const]
   apply ic
   filter_upwards[ram (C.S.measurable i),rae (hE (C.inject w E v)),
    rae (rae (C.injVal hw hE v))]with x X he F
   rw[he,F,imem (C.sub _ X),C.index X,←mA,←sq,
    sqt (hw.pos _ (nN _)).le]
  change (C.len w i)⁻¹*C.S.shellsLinear i (E (C.inject w E v))=v i
  rw[Shells.shellsLinear_apply,hi]
  have:=C.lenPos hw i
  unfold d;field_simp
 adj f v:=by
  let z:=diag (fun i=>(C.len w i)⁻¹) v
  change inner R f (adjoint E (C.put z))=_
  rw[adjoint_inner_right,C.dual,dotProduct]
  apply sc rfl
  intro i _
  change ((C.len w i)⁻¹*v i)*C.S.slice i (E f)=
   ((C.len w i)⁻¹*C.S.shellsLinear i (E f))*v i
  rw[Shells.shellsLinear_apply];ring
include hE in
lemma project (f:H N) (i):C.len w i*(C.projection hw hE).P f i=C.S.slice i (E f):=by
 change C.len w i*((C.len w i)⁻¹*C.S.shellsLinear i (E f))=_
 rw[mul_inv_cancel_left₀ (C.lenPos hw i).ne',Shells.shellsLinear_apply]
include hw hE in
lemma signs (v) (V:SO v):One (C.inject w E v):=by
 let g (z:X N):=√(w ‖z‖)*((C.len w (C.idx z))⁻¹*v (C.idx z))
 let Z:={x | (C.inject w E v).val x=(ball 0 W).indicator g x}
 refine ⟨Z,C.injVal hw hE v,?_⟩
 intro x hx y Y hxy fx fy
 have h {z} (hz:z∈Z) (hn:(C.inject w E v).val z≠0):
   z∈C.S.cell (C.idx z)∧∃c:R,0<c∧(C.inject w E v).val z=c*v (C.idx z):=by
  change (C.inject w E v).val z=_ at hz
  rw[hz]at hn
  have h0:=mem_of_indicator_ne_zero hn
  rw[imem h0]at hz
  exact ⟨C.inside (mbz h0),_,mP
   (rtP (hw.pos _ (nN _))) (ip (C.lenPos hw _)),
   hz.trans (mA _ _ _).symm⟩
 obtain ⟨hi,b,B,he⟩:=h hx fx.ne
 obtain ⟨J,c,hc,F⟩:=h Y fy.ne'
 rw[he]at fx
 rw[F]at fy
 have vi:v (C.idx x)<0:=tML (by rwa[mZ]) B.le
 have vj:=(mPL hc).mp fy
 exact V _ _ (lng fun h=>(lt_or_eq_of_le h).elim
  (fun h=>hxy.not_ge (C.S.ordered _ _ h _ J _ hi).le)
  (fun h=>vi.not_ge (h ▸ vj.le))) vi vj
end Cells
abbrev Lin (N:ℕ) (W:R):=F N W→ₗ[R] F N W
abbrev Ker (N:ℕ):=X N→X N→R
structure Has (A:Lin N W) (k:Ker N):Prop where
 sym:A.IsSymmetric
 act:∀f:F N W,∀ᵐ x∂cM N W,
  Integrable (fun y=>k x y*f.val y) (cM N W)∧
  (A f).val x=∫y,k x y*f.val y∂cM N W
namespace Cells
variable (C:Cells N W) (K:R→R→R)
def key (i j:Ix C.m):=K (pt C.B C.d i) (pt C.B C.d j)
def form (f g:F N W):=
 ∑i,∑j,C.key K i j*C.S.slice j g*C.S.slice i f
def kernel (x y:X N):=K (C.sample x) (C.sample y)
def row (i:Ix C.m):F N W→ₗ[R] R:=
 ∑j,C.key K i j•C.S.shellsLinear j
lemma row_val (i) (f:F N W):C.row K i f=∑j,C.key K i j*C.S.slice j f:=by
 simp only[row,LinearMap.sum_apply,lsm,smm,Shells.shellsLinear_apply]
lemma realize (S:∀x y,K x y=K y x):
  ∃A:Lin N W,Has A (C.kernel K)∧∀f g,inner R f (A g)=C.form K f g:=by
 let V:=LinearMap.pi (C.row K)
 let A:=C.put.comp V
 have hf (f g:F N W):inner R f (A g)=C.form K f g:=by
  rw[show A g=C.put (V g) from rfl,C.dual,form]
  simp only[V,LinearMap.pi_apply,C.row_val,summ]
 refine ⟨A,⟨?_,?_⟩,hf⟩
 ·intro f g
  rw[real_inner_comm,hf,hf,form,form,sC]
  apply sc rfl
  intro i _
  apply sc rfl
  intro j _
  unfold key
  rw[S]
  ring
 intro f
 filter_upwards[C.putVal (V f)]with x X
 have hr:=C.read (C.key K (C.idx x)) f
 exact ⟨hr.1,X.trans ((C.row_val K _ f).trans hr.2.symm)⟩
lemma matrix {E:H N→L[R] F N W} (hw:Wt N a w)
  (hE:∀f:H N,∀ᵐ x∂cM N W,(E f).val x=√(w ‖x‖)*f.val x)
  {M:ℕ} (hr:∀b:Vs C.m,Decr C.B b→Rule (gridK N a M C.B C.d b))
  {c:R} (hc:0<c):
  ∃ (D:Projection (IdH N) C.m) (K:Vs C.m→ₗ[R] Vs C.m),
   (∀x y,K x⬝ᵥy=K y⬝ᵥx)∧Rule K∧
   (∀x y,K (D.P y)⬝ᵥD.P x=C.form (fun r s=>c*Sh N a M r s) (E x) (E y))∧
   ∀v,SO v→One (D.J v):=by
 let b (i):=√c*C.len w i
 let D:=C.projection hw hE
 refine ⟨D,gridK N a M C.B C.d b,?_,hr b (C.decay hw (rtP hc)),?_,C.signs hw hE⟩
 ·intro x y
  simp only[gridK,mat,mVL,Matrix.mulVec,dotProduct,mo,
   summ]
  rw[sC]
  apply sc rfl
  intro i _
  apply sc rfl
  intro j _
  have hh (r s):Sh N a M r s=Sh N a M s r:=by
   simp only[Sh,Ch,min_comm r s,max_comm r s]
  rw[hh]
  ring
 intro x y
 simp only[gridK,mat,mVL,Matrix.mulVec,dotProduct,mo,
  summ,form,key]
 apply sc rfl
 intro i _
 apply sc rfl
 intro j _
 rw[←C.project hw hE y j,←C.project hw hE x i]
 unfold b
 have h:=sqt hc.le
 dsimp only[D]
 linear_combination (Sh N a M (pt C.B C.d i) (pt C.B C.d j)*
  C.len w i*C.len w j*(C.projection hw hE).P y j*(C.projection hw hE).P x i)*h
end Cells
def Dist (A B:Lin N W) (δ:R):Prop:=∀x y,
 |inner R x (A y)-inner R x (B y)| ≤δ*‖x‖*‖y‖
variable {U:F N W→L[R] F N W} {K:Ker N} {δ:R}
lemma approx (hU:Has U.toLinearMap K) (hc:IsCompactOperator U)
  {A:ℕ→Lin N W} {k:ℕ→Ker N} (ha:∀i,Has (A i) (k i))
  (hb:∀ᵐ z∂cM N W,∀ᵐ t∂cM N W,
   Below (fun i=>k i z t) (K z t)) (D:0<δ):
  ∃i,Dist U.toLinearMap (A i) δ:=by
 have hp (x y:F N W) (X:NN x) (Y:NN y):
   Below (fun i=> inner R x (A i y)) (inner R x (U y)):=by
  change Below (fun i=> inner R x.val (A i y).val) (inner R x.val (U y).val)
  simp only[iL2,ia,mC (x.val _)]
  apply integrate_below (fun i=>(lpm (A i y).val).integrable_mul (lpm x.val))
   ((lpm (U y).val).integrable_mul (lpm x.val))
  filter_upwards[X,hb,hU.act y,ae_all_iff.mpr (fun i=>(ha i).act y)]with z Z hzt hu V
  change Below (fun i=>(A i y).val z*x.val z) ((U.toLinearMap y).val z*x.val z)
  have S:=integrate_below (f:=fun i t=>k i z t*y.val t)
   (fun i=>(V i).1) hu.1 (by filter_upwards[hzt,Y]with t T ht' using T.mul_right ht')
  simp_rw[fun i=>(V i).2,hu.2]
  exact S.mul_right Z
 let B i:=U.toLinearMap-A i
 have hd':Dom U B:=by
  refine ⟨fun i=>hU.sym.sub (ha i).sym,?_,?_,?_⟩
  ·intro i y Y
   apply cone_dual
   intro x X
   rw[show B i y=U y-A i y from rfl,isr]
   exact snn0 ((hp x y X Y).1 i).2
  ·intro i y Y
   apply cone_dual
   intro x X
   rw[show B i y=U y-A i y from rfl,sub_sub_cancel]
   exact ((hp x y X Y).1 i).1
  intro x y X Y
  simp only[B,lsb,ContinuousLinearMap.coe_coe,isr]
  simpa only[sub_self]using ((hp x y X Y).2.const_sub (inner R x (U y)))
 obtain ⟨i,hi⟩:=hd'.norm hc D
 exact ⟨i,fun x y=>by rw[←isr];exact hi x y⟩
variable {A B D E:Lin N W} {k:Ker N}
lemma Has.sub (ha:Has A K) (hb:Has B k):
  Has (A-B) (fun x y=>K x y-k x y):=by
 refine ⟨ha.sym.sub hb.sym,fun f=>?_⟩
 filter_upwards[ha.act f,hb.act f,Lp.coeFn_sub (A f).val (B f).val]with z Z Y E
 simp only[sub_mul,lsb,Submodule.coe_sub,E,psb,Z.2,Y.2]
 exact ⟨Z.1.sub Y.1,(integral_sub Z.1 Y.1).symm⟩
lemma aePairs (hn:1≤N) {P:X N→X N→Prop}
  (h:∀x y,0<‖x‖→0<‖y‖→‖x‖≠‖y‖→‖x‖<W→‖y‖<W→P x y):
  ∀ᵐ z∂cM N W,∀ᵐ t∂cM N W,P z t:=by
 filter_upwards[norm_ne hn W 0,ram mbll]with z Z hz'
 filter_upwards[norm_ne hn W 0,norm_ne hn W ‖z‖,ram mbll]
  with t T E ht'
 exact h z t (lene (nN _) Z.symm)
  (lene (nN _) T.symm) E.symm
  (mbz hz') (mbz ht')
lemma Has.scale (A:Has U.toLinearMap K) (c:R):
  Has (c•U).toLinearMap (fun x y=>c*K x y):=by
 constructor
 ·intro x y
  change inner R (c•U x) y=inner R x (c•U y)
  exact (real_inner_smul_left _ _ _).trans ((congrArg (c* ·) (A.sym x y)).trans
   (real_inner_smul_right _ _ _).symm)
 intro f
 filter_upwards[A.act f,lps c (U f).val]with x X T
 simp only[mA,imul]
 refine ⟨X.1.const_mul c,?_⟩
 change (c•(U f).val:Lp R 2 (cM N W)) x=_
 rw[T,psm,smm,←X.2]
 rfl
open Spectral079.Gal.Mesh
def coeff (N:ℕ) (a:R):=TF079Angular.c N (((N:R)-a)/2) 1
def price (N:ℕ) (a:R) (n:ℕ):=∑j∈Finset.range (n+1),coeff N a j
def J (N:ℕ) (a l h:R) (j:ℕ):=rieszConstant N a*
 (coeff N a j*l^(2*(j:R)/N)*h^((a-(N:R)-2*j)/N))
def pref (N:ℕ) (a:R) (n:ℕ) (l h:R):=∑j∈Finset.range (n+1),J N a l h j
def topK (N:ℕ) (a:R) (n:ℕ) (x y:R):=pref N a n (min x y) (max x y)
def botK (N:ℕ) (a:R) (n:ℕ) (d x y:R):=pref N a n (max 0 (min x y-d)) (max x y)
lemma top_eq (N:ℕ) (a:R) (n:ℕ):
  topK N a n=fun x y=>rieszConstant N a*Sh N a n x y:=by
 ext x y
 rw[Sh,msum]
 rfl
section
variable (hw:Wt N a w)
include hw
lemma an:a<(N:R):=hw.alt.trans_le (minR _ _)
lemma rp:0<rieszConstant N a:=rieszConstant_pos hw.ap (an hw)
lemma cp (j:ℕ):0<coeff N a j:=by
 have hn:0<(N:R):=hw.ap.trans (an hw)
 exact cpA hn (half_pos (sp (an hw)))
  (by linarith [(lmi hw.alt).1]) zero_lt_one j
variable {l h r s t:R}
lemma jpos (L:0≤l) (H:0<h) (j:ℕ):0≤J N a l h j:=
 mN (rp hw).le (mN (mN (cp hw j).le (rn L _))
  (rn H.le _))
lemma widen (L:0≤l) (H:0<h) (hr:l≤r) (S:h≤ s) (j:ℕ):
  J N a l s j≤J N a r h j:=by
 have V:(a-(N:R)-2*j)/N≤0:=div_nonpos_of_nonpos_of_nonneg
  (by linarith [(an hw).le,show 0≤(j:R) by positivity]) (by positivity)
 exact mL (mul_le_mul
  (mL (rle L hr (by positivity)) (cp hw j).le)
  (Real.rpow_le_rpow_of_nonpos H S V) (rn (H.trans_le S).le _)
  (mN (cp hw j).le (rn (L.trans hr) _))) (rp hw).le
lemma major (L:0<l) (H:0<h) (hr:0≤r) (hrs:r≤ s) (S:h≤ s)
  (T:HasSum (J N a l h) t) (n:ℕ):pref N a n r s≤price N a n*t:=by
 have M:=H.trans_le S
 have h0:J N a l h 0≤t:=by
  rw[←T.tsum_eq]
  exact T.summable.le_tsum 0 (fun j _=>jpos hw L.le H j)
 rw[price,summ]
 apply sumLE
 intro j _
 apply le_trans (widen hw hr M hrs le_rfl j)
 apply le_trans _ (mL ((widen hw L.le H le_rfl S 0).trans h0) (cp hw j).le)
 have E:2*(j:R)/N+(a-(N:R)-2*j)/N=(a-(N:R))/N:=by ring
 simp only[J,cz,mZ,zero_div,sZ,Real.rpow_zero,
  show coeff N a 0=1 from rfl,om,mO]
 rw[mA (coeff N a j),←rA M,E,mLC]
omit hw in
lemma cont {l h:R} (L:0<l) (H:0<h) {r s:ℕ→R}
  (hr:Tendsto r atTop (𝓝 l)) (S:Tendsto s atTop (𝓝 h)) (j):
  Tendsto (fun i=>J N a (r i) (s i) j) atTop (𝓝 (J N a l h j)):=
 ((((hr.rpow_const (Or.inl L.ne')).const_mul (coeff N a j)).mul
  (S.rpow_const (Or.inl H.ne'))).const_mul _)
lemma scalar (L:0<l) (H:0<h) (T:HasSum (J N a l h) t)
  (r s d:ℕ→R) (hr:∀i,l≤r i∧r i≤l+d i) (S:∀i,h≤ s i∧s i≤h+d i)
  (hrs:∀i,r i≤ s i) (D:Tendsto d atTop (𝓝 0)) (n:ℕ):
  Below (fun i=>pref N a i (max 0 (r i-d i)) (s i)) t∧
  Below (fun i=>price N a n*t-(pref N a n (r i) (s i) -
   pref N a n (max 0 (r i-d i)) (s i))) (price N a n*t):=by
 let b i:=max 0 (r i-d i)
 have lo (i):0≤b i:=maxL _ _
 have hi (i):b i≤l:=max_le L.le (sub_le_iff_le_add.mpr (hr i).2)
 have hp (i):=H.trans_le (S i).1
 have B (i):0≤pref N a i (b i) (s i)∧pref N a i (b i) (s i)≤t:=by
  refine ⟨snn fun j _=>jpos hw (lo i) (hp i) j,?_⟩
  rw[←T.tsum_eq]
  exact (sumLE (s:=Finset.range (i+1))
   (fun j _=>widen hw (lo i) H (hi i) (S i).1 j)).trans
   (T.summable.sum_le_tsum _ (fun j _=>jpos hw L.le H j))
 have lim {x:R} {f:ℕ→R} (F:∀i,x≤f i∧f i≤x+d i):
   Tendsto f atTop (𝓝 x):=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tc
   (by simpa only[aZ] using! D.const_add x) (fun i=>(F i).1) (fun i=>(F i).2)
 have hl':Tendsto b atTop (𝓝 l):=by
  simpa only[b,sZ,maxER L.le] using!
   (tc (x:=0)).max ((lim hr).sub D)
 have cvg {f:ℕ→R} (F:Tendsto f atTop (𝓝 l)) (m:ℕ):=
  tendsto_finsetSum (Finset.range m) (fun j _=>cont (N:=N) (a:=a) L H F (lim S) j)
 refine ⟨⟨B,tendsto_order.mpr ⟨fun v V=>?_,fun v V=>
  Eventually.of_forall fun i=>(B i).2.trans_lt V⟩⟩,fun i=>?_,?_⟩
 ·obtain ⟨m,M⟩:=(T.tendsto_sum_nat.eventually (lnh V)).exists
  filter_upwards[eventually_ge_atTop m,(cvg hl' m).eventually (lnh M)]with i hi' hi''
  exact hi''.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
   (Finset.range_mono (hi'.trans (Nat.le_succ _)))
   (fun j _ _=>jpos hw (lo i) (hp i) j))
 ·refine ⟨snn0 ((sub_le_self _ (snn fun j _=>
   jpos hw (lo i) (hp i) j)).trans
   (major hw L H (L.le.trans (hr i).1) (hrs i) (S i).1 T n)),?_⟩
  exact sub_le_self _ (snn0 (sumLE fun j _=>
   widen hw (lo i) (hp i) ((hi i).trans (hr i).1) le_rfl j))
 simpa only[sub_self,sZ] using!
  (((cvg (lim hr) (n+1)).sub (cvg hl' (n+1))).const_sub (price N a n*t))
def wid (C:Cells N W):=(C.B+1)*C.d
def bot (a:R) (n:ℕ) (C:Cells N W):=botK N a n (wid C)
lemma sequence {C:ℕ→Cells N W} (hC:∀i,wid (C i)≤ step i) (n:ℕ):
  ∀ᵐ z∂cM N W,∀ᵐ t∂cM N W,
   Below (fun i=>(C i).kernel (bot a i (C i)) z t) (meanK a z t)∧
   Below (fun i=>price N a n*meanK a z t-((C i).kernel (topK N a n) z t -
    (C i).kernel (bot a n (C i)) z t)) (price N a n*meanK a z t):=by
 apply aePairs hw.dim
 intro x y X Y hne hx' hy'
 have px:=pow_pos X N
 have py:=pow_pos Y N
 have S:=meshAngular hw.dim hw.ap hw.alt x y X Y hne
 have D:Tendsto (fun i=>wid (C i)) atTop (𝓝 0):=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tc step_zero
   (fun i=> mN (add_nonneg (C i).hb zero_le_one) (C i).hd.le) hC
 apply scalar hw (lt_min px py) (px.trans_le (maxL _ _)) S
  (fun i=> min ((C i).sample x) ((C i).sample y))
  (fun i=> max ((C i).sample x) ((C i).sample y))
  _ _ _ (fun _=>min_le_max) D
 ·intro i
  rw[←min_add_add_right]
  exact ⟨min_le_min ((C i).fits hx').1.le ((C i).fits hy').1.le,
   min_le_min ((C i).fits hx').2 ((C i).fits hy').2⟩
 intro i
 rw[←max_add_add_right]
 exact ⟨max_le_max ((C i).fits hx').1.le ((C i).fits hy').1.le,
  max_le_max ((C i).fits hx').2 ((C i).fits hy').2⟩
def Ready (a:R) (n:ℕ) (C:Cells N W):Prop:=
 ∀b:Vs C.m,Decr C.B b→Rule (gridK N a n C.B C.d b)
lemma choose (hr:SampleRule N a) (hR:0<W) (n i:ℕ):
  ∃C:Cells N W,Ready a n C∧wid C≤ step i∧wid C≤ step n:=by
 obtain ⟨B,hB,hb⟩:=hr n
 let ε:=min (step i) (step n)
 have E:0<ε:=lt_min (step_pos i) (step_pos n)
 obtain ⟨m,M⟩:=exists_nat_gt ((B+1)*W^N/ε)
 have hmp:0< m:=Nat.cast_pos.mp ((by positivity:0<(B+1)*W^N/ε).trans M)
 have H:0<B+1+(m:R):=by positivity
 refine ⟨⟨m,B,W^N/(B+1+m),hw.dim,hR,hmp,hB,by positivity,md _ H.ne'⟩,
  hb m hmp _ (by positivity),le_min_iff.mp ?_⟩
 change (B+1)*(W^N/(B+1+m))≤ε
 rw[←mdA,div_le_iff₀ H]
 nlinarith [(divLT E).mp M]
omit hw in
lemma botOp (n) (C:Cells N W):
  ∃A:Lin N W,Has A (C.kernel (bot a n C))∧∀f g,
   inner R f (A g)=C.form (bot a n C) f g:=by
 apply C.realize
 intro x y
 simp only[bot,botK,min_comm x y,max_comm x y]
lemma select (hr:SampleRule N a) (hR:0<W)
  (hu:Has U.toLinearMap (meanK a)) (hc:IsCompactOperator U) (D:0<δ) (n:ℕ):
  ∃C:Cells N W,Ready a n C∧wid C≤ step n∧∀x y,
   |C.form (topK N a n) x y-C.form (bot a n C) x y| ≤δ*‖x‖*‖y‖:=by
 choose C hC hi hn using (choose hw hr hR n)
 have h:=sequence hw hi n
 choose V hv hv' using fun i=>(C i).realize (topK N a n)
  (fun x y=>by simp only[topK,min_comm x y,max_comm x y])
 choose L hl hl' using fun i=>botOp (a:=a) n (C i)
 have A:=hu.scale (price N a n)
 obtain ⟨i,H⟩:=approx A (hc.smul (price N a n)) (fun i=>A.sub ((hv i).sub (hl i)))
  (h.mono fun _ Z=>Z.mono fun _ T=>T.2) D
 refine ⟨C i,hC i,hn i,fun x y=>?_⟩
 have e:=H x y
 rw[lsb,lsb,isr,sub_sub_cancel,isr,hv',hl']at e
 exact e
lemma approxGrid (hr:SampleRule N a) (hR:0<W)
  (hu:Has U.toLinearMap (meanK a)) (hc:IsCompactOperator U) (D:0<δ):
  ∃ (n:ℕ) (C:Cells N W),Ready a n C∧∀x y,
   |inner R x (U y)-C.form (topK N a n) x y| ≤δ*‖x‖*‖y‖:=by
 choose C hC hi h using select hw hr hR hu hc (half_pos D)
 choose A ha ha' using fun n=>botOp (a:=a) n (C n)
 obtain ⟨n,hn⟩:=approx hu hc ha
  ((sequence hw hi 0).mono fun _ Z=>Z.mono fun _ T=>T.1) (half_pos D)
 refine ⟨n,C n,hC n,fun x y=>?_⟩
 have G:=h n x y
 rw[abs_sub_comm,←ha']at G
 exact (abs_sub_le _ _ _).trans ((add_le_add (hn x y) G).trans_eq (by ring))
lemma pairGrid (hr:SampleRule N a) (hR:0<W) (D:0<δ):
  ∃ (n:ℕ) (C:Cells N W),Ready a n C∧∀x y,
   |pairing a x y-C.form (topK N a n) x y| ≤δ*‖x‖*‖y‖:=by
 obtain ⟨U,S,hc,T⟩:=actual_riesz hw.dim hw.ap (an hw) W
 have hu:Has U.toLinearMap (meanK a):=by
  refine ⟨S,fun f=>?_⟩
  filter_upwards[T f,mean_rows hw.dim hw.ap (an hw) f]with z Z ht'
  exact ⟨ht'.1,Z.trans ht'.2.symm⟩
 obtain ⟨n,C,hr',h⟩:=approxGrid hw hr hR hu hc D
 refine ⟨n,C,hr',fun x y=>?_⟩
 have E:inner R x (U y)=pairing a x y:=by
  change inner R x.val (U y).val=_
  rw[iL2,pairing]
  apply ic
  filter_upwards[T y]with z Z
  rw[ia,Z,mC]
  rfl
 rw[←E]
 exact h x y
end
end M11
open M11 in
lemma mesh {N:ℕ} {a:R} {w:R→R} (hw:Wt N a w)
  {T:Op N} (ht:Acts a w T) (hr:SampleRule N a):Grid T:=by
 intro δ hd
 obtain ⟨W,E,hR,hE,h⟩:=meshC11 hw ht (half_pos hd)
 let L:=‖E‖+1
 have hp:0<L:=by unfold L;positivity
 have hl (x):‖E x‖≤L*‖x‖:=(E.le_opNorm x).trans
  (mR (aR zero_le_one) (nN _))
 have he:=dP (half_pos hd) (sP hp)
 obtain ⟨n,C,hr',hn⟩:=pairGrid hw hr hR he
 obtain ⟨D,K,S,hk,F,V⟩:=C.matrix hw hE hr' (rp hw)
 simp_rw[←top_eq]at F
 refine ⟨C.m,D,K,S,hk,?_,V⟩
 intro x y
 have G: |pairing a (E x) (E y)-C.form (M11.topK N a n) (E x) (E y)| ≤
   δ/2*‖x‖*‖y‖:=by
  apply (hn (E x) (E y)).trans
  apply le_trans (mul_le_mul
   (mL (hl x) he.le) (hl y) (nN _) (by positivity))
  exact le_of_eq (by field_simp)
 rw[sub_apply,isr,F,sub_sub_sub_cancel_left,abs_sub_comm]
 exact (abs_sub_le _ _ _).trans ((add_le_add (h x y) G).trans_eq (by ring))
lemma sign {N:ℕ} {a:R} {w:R→R} (hw:Wt N a w)
  {T:Op N} (ht:Acts a w T) (hn:Neg T)
  (S:∀M,Shift N a M)
  (E:∃f:H N,T f=f∧f≠0):
  ∃f:H N,T f=f∧f≠0∧One f:=by
 exact gridMode ht.sym ht.cp hn E (mesh hw ht (sample hw.dim hw.ap hw.alt S))
lemma two {P:Parameters} {u v:R→R}
  (U:Slide015.Full P u v) (hw:Wt P.N P.alpha (wt P.p P.q u))
  (Q:2<P.q) {f:H P.N} (O:One f)
  (h:Moment P.p P.q u f (2-P.p)) (k:Moment P.p P.q u f (P.q-P.p)):f=0:=by
 have:NeZero P.N:=⟨Nat.ne_of_gt hw.dim⟩
 obtain ⟨S,hS,hord⟩:=O
 let m (x:X P.N):=u ‖x‖^(P.q-2)
 have pos (x:X P.N):=U.pos ‖x‖ (nN x)
 have mp (x):0< m x:=rP (pos x) _
 have mm {x y:X P.N} (xy:‖x‖<‖y‖):m y< m x:=
  Real.rpow_lt_rpow (pos y).le (U.anti (nN x) (nN y) xy) (sp Q)
 let s:=insert 0 (m '' {x | x∈S∧f.val x<0})
 let c:=sSup s
 have hi:BddAbove s:=by
  refine ⟨m 0,?_⟩
  rintro _ (rfl | ⟨x,_,rfl⟩)
  ·exact (mp _).le
  ·exact rle (pos x).le
    (U.profile_anti (nN _) (nN _) (by simp)) (snn0 Q.le)
 have M:∀ᵐ x∂dv,m x≠c:=by
  by_cases E:∃y,m y=c
  ·obtain ⟨y,Y⟩:=E
   have ha:∀ᵐ x∂dv,x∉Metric.sphere (0:X P.N) ‖y‖:=
    ae_iff.mpr (by simpa only[not_not,ofPred_mem_eq]using Measure.addHaar_sphere dv (0:X P.N) ‖y‖)
   filter_upwards[ha]with x hx h
   rw[←Y]at h
   simp only[Metric.mem_sphere,dZ]at hx
   exact hx (le_antisymm
    (lngt fun h'=>(mm h').ne h) (lngt fun h'=>(mm h').ne h.symm))
  ·exact Eventually.of_forall fun x hx=>E ⟨x,hx⟩
 let A (x:X P.N):=u ‖x‖^(2-P.p)*√(wt P.p P.q u ‖x‖)
 have ap (x):0<A x:=mP (rP (pos x) _)
  (Real.sqrt_pos.mpr (hw.pos _ (nN _)))
 have e:(fun x=> m x*(A x*f.val x))=
   fun x=>u ‖x‖^(P.q-P.p)*√(wt P.p P.q u ‖x‖)*f.val x:=by
  funext x
  simp only[m,A,←mA,←rA (pos x)]
  rw[show P.q-2+(2-P.p)=P.q-P.p by ring]
 have Z:=Conjectures.Tfc.SharedTwoMomentCrossing dv (fun x=>A x*f.val x) m c
  h.1 (by rw[e];exact k.1) (by
   filter_upwards[hS,M]with x hx E
   refine ⟨fun h'=> mD (ap x).le ?_,
    fun h'=> mN (ap x).le ?_,fun ha=>(E ha).elim⟩
   ·by_contra! hfx
    apply h'.not_ge
    refine csSup_le ⟨0,Or.inl rfl⟩ ?_
    rintro _ (rfl | ⟨y,⟨Y,hfy⟩,rfl⟩)
    ·exact (mp _).le
    ·exact rle (pos y).le (U.profile_anti (nN x) (nN y)
      (lngt fun hxy=>hord y Y x hx hxy hfy hfx)) (snn0 Q.le)
   ·by_contra! hfx
    exact h'.not_ge (le_csSup hi (Or.inr ⟨x,⟨hx,hfx⟩,rfl⟩))) h.2 (by rw[e];exact k.2)
 refine Subtype.ext (Lp.ext ?_)
 change f.val=ᵐ[dv] (0:Lp R 2 (dv:Measure (X P.N)))
 refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
 filter_upwards[Z]with x hx
 exact (mul_eq_zero.mp hx).resolve_left (ap x).ne'
lemma finish {P:Parameters} {u v:R→R} (hp:P.p<2) (Q:P.q≤2*P.p)
  (A:P.alpha< min 2 (P.N:R)) (U:Slide015.Full P u v)
  (G:IsGroundState P (fun x=>u ‖x‖)):
  ∃T:Op P.N,Acts P.alpha (wt P.p P.q u) T∧∀f:H P.N,T f=f→f=0:=by
 have h:=G.isAdmissible
 have hw:=weight h hp Q A U
 obtain ⟨T,ht⟩:=compact hw
 obtain ⟨hn,M⟩:=morse hp Q U G hw ht
 refine ⟨T,ht,?_⟩
 intro g E
 by_contra hne
 obtain ⟨f,F,hf',O⟩:=sign hw ht hn (shift h.1 h.alpha_pos A) ⟨g,E,hne⟩
 exact hf' (two U hw h.q_gt_two O (M f F).1 (M f F).2)
lemma obtainOp {P:Parameters} {u:Profile P.N}
  (hp:P.p<2) (Q:P.q≤2*P.p) (A:P.alpha< min 2 (P.N:R))
  (G:IsGroundState P u)
  (D:∃g:R→R,AntitoneOn g (Ici 0)∧∀ᵐ x∂dv,u x=g ‖x-0‖):
  ∃v:R→R,(∀ᵐ x∂dv,u x=v ‖x‖)∧
   ∃T:Op P.N,Acts P.alpha (wt P.p P.q v) T∧∀f:H P.N,T f=f→f=0:=by
 obtain ⟨g,hga,hge⟩:=D
 let w:RadialBoundary.WeakRadialWitness u:=
  ⟨fun r=> max (g r) 0,fun _ hr _ S h=>
    max_le_max (hga (Ioi_subset_Ici_self hr) (Ioi_subset_Ici_self S) h) le_rfl,
   fun _ _=>le_max_right _ _,by
    filter_upwards[hge,G.isSolution.2.1]with x X Y
    simp only[sZ]at X
    rw[←X,maxEL Y]⟩
 obtain ⟨v,z,V,E⟩:=Slide015.positive_rep G hp w
 exact ⟨v,E,finish hp Q A V ((isGroundState_congr_ae E).mp G)⟩
lemma formula {P:Parameters} {T:Op P.N} {v:R→R}
  {u φ:Profile P.N} (f:H P.N) (ht:Acts P.alpha (wt P.p P.q v) T)
  (E:∀ᵐ x∂dv,u x=v ‖x‖) (F:∀ᵐ x∂dv,f.val x=φ x):
  let w:=fun x=>P.p*(u x)^(2*P.p-2)/(2-P.p+(P.q-P.p)*(u x)^(P.q-2))
  ∀ᵐ x∂dv,(T f).val x=√(w x)*
   ∫y,rK P.N P.alpha (x-y)*√(w y)*φ y:=by
 intro w
 have h:∀ᵐ x∂dv,w x=wt P.p P.q v ‖x‖:=by
  filter_upwards[E]with x X
  dsimp only[w,wt]
  rw[X]
 filter_upwards[ht.act f,h]with x X hw
 rw[X,hw]
 apply congrArg (fun t=>√(wt P.p P.q v ‖x‖)*t)
 apply ic
 filter_upwards[h,F]with y Y hy'
 rw[Y,hy']
end N11
theorem Conjectures.Tfc.Tf011SmoothTests : (by
    classical
    exact
    ∀ (N : ℕ) (α p q : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) →
    1 + α/(N : ℝ) < p → p < 2 → 2*(N : ℝ)*p/((N : ℝ)+α) < q → q ≤ 2*p →
    let X := EuclideanSpace ℝ (Fin N);
    let K : X → ℝ := fun z => if z = 0 then 0 else
      Real.Gamma (((N : ℝ) - α) / 2) /
        (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
    let potential : (X → ℝ) → X → ℝ := fun u x =>
      ∫ y : X, K (x-y) * |u y|^p;
    let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
    let C : (X → ℝ) → ℝ := fun u =>
      (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
    let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
    let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
    let admissible : (X → ℝ) → Prop := fun u =>
      MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
        ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
    let ground : (X → ℝ) → Prop := fun u =>
      admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
      (∀ w, admissible w → E u ≤ E w);
    let rad := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x-a‖;
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x-a‖;
    let Y := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure X);
    ∀ u : X → ℝ, ground u → dec 0 u →
    let W := fun x => p*(u x)^(2*p-2)/(2-p+(q-p)*(u x)^(q-2));
    ∃ H : Submodule ℝ Y, IsClosed (H : Set Y) ∧
      (∀ f : Y, f ∈ H ↔ rad 0 (fun x => f x)) ∧
      ∃ T : H →L[ℝ] H, T.toLinearMap.IsSymmetric ∧ IsCompactOperator T ∧
        (∀ (φ : X → ℝ) (f : H), (∀ k : ℕ, ContDiff ℝ k φ) → HasCompactSupport φ →
          (∀ᵐ x ∂MeasureTheory.volume, (f.val : Y) x = φ x) →
          ∀ᵐ x ∂MeasureTheory.volume, ((T f).val : Y) x =
            Real.sqrt (W x) * ∫ y : X, K (x-y)*Real.sqrt (W y)*φ y) ∧
        (∀ f : H, T f = f → f = 0)) := by
 classical
 intro N a p q hN ha hb hp hp' hq hq' X K potential D C E P admissible ground rad dec Y u hu hd W
 have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0<N)
 let b:Parameters:=⟨N,a,p,q⟩
 have h:b.IsAdmissible:=by
  refine ⟨hN,ha,hb.trans_le (min_le_right _ _),?_,hq⟩
  change ((N:ℝ)+a)/N<p
  rw[add_div,div_self hn.ne']
  exact hp
 have hg:IsGroundState b u:=(TF046C.original_iff (N:=N) (a:=a) (p:=p) (q:=q) h u).mp hu
 obtain ⟨v,he,T,ht,hfix⟩:=N11.obtainOp (P:=b) hp' hq' hb hg hd
 refine ⟨N11.H N,Spectral079.radial_closed _,?_,T,ht.sym,ht.cp,?_,hfix⟩
 ·intro f
  simp only[rad,sub_zero]
  rfl
 ·exact fun φ f _ _ hf=>N11.formula (P:=b) (φ:=φ) f ht he hf

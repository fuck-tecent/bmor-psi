import Conjectures.BenGreen.UltraflatLittlewood.Spreading

/- Adapted for Goldbach and split into modules from @MBMMurad, Open Math Agents
   PR 142589 (Apache License 2.0). See LICENSE. -/
open Real renaming sqrt ->xG,pi ->RJ,smoothTransition ->SI,norm_eq_abs ->SK,log ->Xf,sqrt_nonneg ->XE,exp ->WE,sq_sqrt ->YO,sqrt_mul ->aam,pi_pos ->ZQ,sqrt_eq_rpow ->aaR,sqrt_sq ->aby,sqrt_le_sqrt ->abz,pi_gt_three ->abY,exp_pos ->abV,norm_exp_I_mul_ofReal_sub_one_le ->ac0,sqrt_div ->acr
open Fintype renaming card ->y9,sum_prod_type ->Zo,card_pos ->YH,card_prod ->aaw,card_fin ->aaZ,prod_sum ->abG,card_coe ->abH,card_subtype ->abQ,card_congr ->ab4,sum_bool ->abZ,sum_sum_type ->acW
open Complex renaming I ->Ro,norm_real ->VN,exp ->VT,ofReal_zero ->XM,conj_ofReal ->YU,norm_conj ->aag,exp_add ->ZW,norm_exp ->aa2,norm_ofNat ->aaG,exp_conj ->abI,norm_I ->ab7,ofReal_re ->aci,ofReal_im ->acj,mul_re ->acX,conj_I ->acY,ofReal_one ->acC,ofReal_add ->acD
open UnitAddTorus renaming mFourier ->Rq,mFourier_zero ->aaV,mFourier_neg ->ab9,mFourier_add ->acd
open Finset renaming sum_le_sum ->S6,sum_congr ->UG,mem_univ ->Kq,card_le_card ->K6,mul_sum ->Nk,Icc ->Xd,sum_const ->Xg,card_univ ->Xm,sum_add_distrib ->XL,sum_sub_distrib ->Ww,card_biUnion_le ->Zk,sum_coe_sort ->Zm,univ ->Zt,sum_mul ->Zu,mem_filter ->ZD,card_empty ->ZE,sdiff_subset ->YS,card_image_of_injective ->Y9,single_le_sum ->Yz,sum_nonneg ->aaf,sum_comm ->aai,mem_union_right ->aak,prod_mul_distrib ->ZO,sum_const_zero ->aaM,mem_union_left ->aaN,sum_insert ->aaS,filter_subset ->aaW,card_union_le ->aaX,sum_le_sum_of_subset_of_nonneg ->aa0,range ->aa1,inter_subset_inter ->aa3,card_le_card_sdiff_add_card ->aaF,sum_neg_distrib ->abC,prod_congr ->abD,univ_nonempty ->abd,sum_div ->ab5,mem_Icc ->ab6,sum_filter ->ach,mem_insert_of_mem ->abW,prod_div_distrib ->ab1,exists_min_image ->abR,prod_const_one ->acM,prod_le_prod₀ ->ac2,induction_on ->ac3,card_sdiff_add_card_eq_card ->acA,prod_const ->adl,card_union_add_card_inter ->adn
open intervalIntegral renaming integral_add_adjacent_intervals ->S9,integral_congr ->Km,integral_const_mul ->Xc,norm_integral_le_of_norm_le_const ->Xb,integral_mono_on ->Zl,integral_eq_sub_of_hasDerivAt_of_le ->Zp,integral_add ->Yy,integral_const ->aaA,intervalIntegral_conj ->aaU,integral_sub ->abO,norm_integral_le_of_norm_le ->qH,integral_congr_Ioo_of_le ->acJ,norm_integral_min_max ->acR,integral_comp_mul_sub ->acS,integral_comp_neg ->acw
open AddCircle renaming haarAddCircle ->U6,equivIoc ->aaH,liftIoc ->acn,coe_sub ->aco,toCircle ->acF,liftIco_zero_coe_apply ->adq
open Nat renaming cast_nonneg ->VO,zero_lt_one ->XG,succ_le_of_lt ->aac,floor ->aad,cast_mul ->ZU,cast_zero ->ZJ,mod_add_div ->aaC,cast_add ->abA,mul_le_mul_right ->abP,sub_add_cancel ->ab2,succ_pos ->acH,mod_lt ->acy,mul_comm ->adf,lt_succ_of_le ->adg,cast_sum ->adh
open Function renaming Injective ->Xi,Involutive ->V6,Surjective ->YQ,comp_def ->aae,Bijective ->acz
open Bool renaming false_eq_true ->XD
open Fin renaming last ->Yq,snoc ->ZH,lastCases ->aap,snoc_last ->abM,ext ->abl,cases ->abm,sum_univ_three ->acB,snoc_castSucc ->ado
open AddMonoidAlgebra renaming single ->Zi,coeff_add ->ab8,support_coeff_mul_subset ->acL,single_mul_single ->acE
open Convex renaming norm_image_sub_le_of_norm_hasDerivWithin_le ->Zv
open Sum renaming elim ->ZG,elim_inr ->abj,elim_inl ->abk
open Classical renaming choose_spec ->Y4,choose ->abS
open Real.smoothTransition renaming contDiff ->Y7,zero_of_nonpos ->aaj,one_of_one_le ->aan,nonneg ->abe,le_one ->abf
open Int renaming cast_natCast ->Y8,floor ->ZK,ceil ->aaL,natCast_nonneg ->aaE,cast_neg ->abB,cast_add ->adk
open Subtype renaming ext ->aal
open Module renaming Dual ->aao
open ZMod renaming toAddCircle ->aaq,card ->abF,intCast_zmod_eq_zero_iff_dvd ->acq
open Pi renaming neg_apply ->aav
open False renaming elim ->aaz
open Set renaming Icc ->ZT
open ContinuousMap renaming coe_mk ->aaY
open Prod renaming ext ->aaK,snd ->acU
open Circle renaming norm_coe ->aaD
open Finsupp renaming support_single_subset ->abb,mem_support_iff ->ab0
open NeZero renaming pos ->p8
open Equiv renaming apply_symm_apply ->acI,ofBijective ->adp
open LinearMap renaming smul_apply ->acV,ext ->acs
noncomputable section
open scoped BigOperators
open Set
noncomputable section
open Set
noncomputable section
open Set
open MeasureTheory Set
open scoped Interval Topology
open MeasureTheory Set Filter
open scoped Interval Topology
open MeasureTheory Set Filter
open scoped Interval Topology
open MeasureTheory Set
open scoped Interval Topology
open MeasureTheory Set Filter
open scoped Interval Topology
open MeasureTheory Set Filter
open scoped Interval Topology
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators ComplexConjugate
noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval ComplexConjugate
noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval ComplexConjugate
noncomputable section
open Set
open scoped ComplexConjugate
open MeasureTheory Set
open scoped Interval Topology
open Set
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
open MeasureTheory Set
open scoped Interval Topology BigOperators
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
open MeasureTheory Set
open scoped Interval Topology BigOperators ComplexConjugate
noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval ComplexConjugate
open scoped BigOperators
noncomputable section
open scoped BigOperators
open scoped BigOperators
open Filter
open scoped Topology
noncomputable section
open Filter
open scoped Topology
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open Filter
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
universe u v
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
noncomputable section
open Filter
open scoped BigOperators
noncomputable section
open Filter
noncomputable section
open scoped BigOperators
noncomputable section
noncomputable section
open scoped BigOperators
noncomputable section
open Filter Set
open scoped BigOperators
open MeasureTheory Set
open scoped Topology Interval
open MeasureTheory Set
open scoped Interval Topology
open MeasureTheory Set
open scoped Interval Topology ComplexConjugate
noncomputable section
open Filter Set
open scoped BigOperators Topology
noncomputable section
noncomputable section
open scoped BigOperators ComplexConjugate
noncomputable section
open Set
open scoped BigOperators
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.aF
lemma Bq {r:Real} (hr:0<=r) (z U V:Complex):
  ‖(r:Complex)*(z*U)-(r:Complex)*(z*V)‖=‖z‖*(r*‖U-V‖):=by
 rw [<-mul_sub,<-mul_sub,norm_mul,norm_mul,VN,SK,abs_of_nonneg hr];ring
theorem wM {S:Real ≃o Real} {χ d0 Q G G1:Real->Real}
  {a b η σ ae C D ac:Real} {coeff:Complex}
  (bE:0< η) (ba:2*η<=b-a) (aI:0< σ) (ak:ae ≠ 0)
  (hC:0<=C) (hD:0<=D)
  (hS:∀x,HasDerivAt (λ y=>S y) ((χ x)^2) x)
  (hQ:∀x,HasDerivAt Q (S x) x)
  (bo:∀x,HasDerivAt χ (d0 x) x)
  (b0:∀x,σ<=χ x/\χ x<=1) (hχ1bound:∀x, |d0 x| <=C)
  (hG:∀x,HasDerivAt G (G1 x) x) (gi:Continuous G1)
  (hGbound:∀x, |G x| <=1) (hG1bound:∀x, |G1 x| <=D)
  (aN:∀t∈Icc a b,t<=a+η\/b-η<=t->G (aW.inverse S ae ac t)=0)
  (hrange:∀x,G x ≠ 0->∃t∈Icc a b,aW.inverse S ae ac t=x)
  (hcoeff:‖coeff‖/xG |ae| <=2) {ε:Real} (de:0< ε):
  ∀ᶠ N:Nat in atTop,∀x:Real,
   ‖(xG (N:Real):Complex)*
    (∫ t in a..b,dG coeff ae*(G (aW.inverse S ae ac t):Complex)*
     character ((N:Real)*(aW.phase S Q ae ac t-x*t))) -
    coeff*((G x*χ x:Real):Complex)*character ((N:Real)*(-x*ac+ae*Q x))‖<=ε:=by
 let X:=aW.inverse S ae ac
 let O:=aW.phase S Q ae ac
 let q:=aW.second S χ ae ac
 let q1:=aW.third S χ d0 ae ac
 let f:Real->Complex:=λ t=>(G (X t):Complex)
 let f1:Real->Complex:=λ t=>((G1 (X t)*q t:Real):Complex)
 let J:Real:=2*RJ
 let L:Real:=D/(|ae| *σ^2)
 let K:Real:=2*C/(ae^2*σ^5)
 have gH:0< J:=by dsimp [J]; positivity
 have c4:0< |ae| :=abs_pos.mpr ak
 have bn (x:Real):χ x ≠ 0:=(aI.trans_le (b0 x).1).ne'
 have hX (t:Real):HasDerivAt X (q t) t:=aW.jz hS bn ak ac t
 have ik (t:Real):HasDerivAt O (X t) t:=aW.lD hS hQ bn ak ac t
 have hq (t:Real):HasDerivAt q (q1 t) t:=aW.C9 hS bo bn ak ac t
 have ex:Continuous q:=continuous_iff_continuousAt.mpr (λ t=>(hq t).continuousAt)
 have ai:Continuous X:=aW.iJ S ae ac
 have hf (t:Real):HasDerivAt f (f1 t) t:=((hG _).comp t (hX t)).ofReal_comp
 have cX:Continuous f1:=Complex.continuous_ofReal.comp ((gi.comp ai).mul ex)
 have bH (t:Real):‖f t‖<=1:=by
  simpa only [f,VN,SK] using hGbound (X t)
 have bj (t:Real):‖f1 t‖<=L:=by
  dsimp only [f1];rw [VN,SK,abs_mul]
  calc
   _<=D*(1/(|ae| *σ^2)):=mul_le_mul (hG1bound _)
    (aW.lG (S:=S) aI ak b0 ac t).2 (abs_nonneg _) hD
   _=_:=by dsimp [L]; ring
 have cS (t:Real): |J*q1 t| <=J*K:=by
  rw [abs_mul,abs_of_pos gH]
  exact mul_le_mul_of_nonneg_left
   (aW.SN (S:=S) aI ak hC (λ x=>(b0 x).1) hχ1bound ac t) gH.le
 have aH:(∀t∈Icc a b,J*(1/|ae|)<=J*q t)\/
   (∀t∈Icc a b,J*q t<= -(J*(1/|ae|))):=by
  rcases aW.R9 (S:=S) aI ak b0 ac with aQ | aS
  ·
   exact Or.inl (λ t _=>mul_le_mul_of_nonneg_left (aQ t) gH.le)
  ·
   exact Or.inr (λ t _=>by simpa only [mul_neg] using mul_le_mul_of_nonneg_left (aS t) gH.le)
 have hs:=Stationary.wL
  (φ:=λ t=>J*O t) (p:=λ t=>J*X t)
  (q:=λ t=>J*q t) (q1:=λ t=>J*q1 t) (f:=f) (f1:=f1)
  (M:=1) (L:=L) (K:=J*K) (μ:=J*(1/|ae|))
  bE ba (by positivity) (by norm_num) (by dsimp [L]; positivity) (by dsimp [K]; positivity)
  (λ t _=>((ik t).const_mul J).hasDerivWithinAt)
  (λ t _=>((hX t).const_mul J).hasDerivWithinAt)
  (λ t _=>((hq t).const_mul J).hasDerivWithinAt)
  (λ t _=>(hf t).hasDerivWithinAt) cX.continuousOn
  (λ t _=>bH t) (λ t _=>bj t) (λ t _=>cS t) aH
  (λ t ht hz=>by dsimp [f,X]; rw [aN t ht hz,XM])
  (show 0< ε/2 by positivity)
 have ea (N:Nat) (x t:Real):
   aP.phase ((N:Real)*(J*O t-(J*x)*t))=character ((N:Real)*(O t-x*t)):=by
  rw [character];congr 1;dsimp [J];ring
 have fr:‖dG coeff ae‖<=2:=by rw [B6]; exact hcoeff
 filter_upwards [hs,eventually_ge_atTop (1:Nat)] with N hN hN₁
 intro x
 have hn:0< (N:Real):=by exact_mod_cast (lt_of_lt_of_le XG hN₁)
 let I:Complex:=∫ t in a..b,f t*character ((N:Real)*(O t-x*t))
 have hi:(∫ t in a..b,dG coeff ae*(G (X t):Complex)*character ((N:Real)*(O t-x*t)))=
   dG coeff ae*I:=by
  dsimp [I,f];simp only [mul_assoc,Xc]
 change ‖(xG (N:Real):Complex)*
  (∫ t in a..b,dG coeff ae*(G (X t):Complex)*character ((N:Real)*(O t-x*t))) -
  coeff*((G x*χ x:Real):Complex)*character ((N:Real)*(-x*ac+ae*Q x))‖<=ε
 rw [hi]
 by_cases ed:∃c∈Icc a b,X c=x
 ·
  obtain ⟨c,hc,bN⟩:=ed
  have dr:=hN.1 (J*x) c hc (by rw [bN])
  simp_rw [ea] at dr
  have bq:(N:Real)*(J*q c)=2*RJ*(N:Real)*q c:=by dsimp [J]; ring
  rw [bq] at dr
  let W:Complex:=f c*(character ((N:Real)*(O c-x*c))*
   Quadratic.cE (2*RJ*(N:Real)*q c))
  change xG (N:Real)*‖I-W‖<=ε/2 at dr
  have al:c=aW.transfer S ae ac x:=by
   have h:=aW.vH S ak ac c
   change aW.transfer S ae ac (X c)=c at h;rw [bN] at h;exact h.symm
  have c3:f c=(G x:Complex):=by dsimp [f]; rw [bN]
  have eH:(xG (N:Real):Complex)*(dG coeff ae*W)=
    coeff*((G x*χ x:Real):Complex)*character ((N:Real)*(-x*ac+ae*Q x)):=by
   dsimp only [W];rw [c3,al]
   simpa only [O,q,mul_assoc] using Ld S Q χ hn ak coeff (G x) ac x
    (aI.trans_le (b0 x).1)
  rw [<-eH,Bq (XE _)]
  calc
   _<=2*(ε/2):=mul_le_mul fr dr (by positivity) (by norm_num)
   _=ε:=by ring
 ·
  have eV:¬∃c∈Icc a b,J*X c=J*x:=by
   rintro ⟨c,hc,he⟩;exact ed ⟨c,hc,mul_left_cancel₀ gH.ne' he⟩
  have dr:=hN.2 (J*x) eV
  simp_rw [ea] at dr;change xG (N:Real)*‖I‖<=ε/2 at dr
  have am:G x=0:=by
   by_contra h
   exact ed (hrange x h)
  rw [am,zero_mul,XM,mul_zero,zero_mul,sub_zero]
  have ab:‖(xG (N:Real):Complex)*(dG coeff ae*I)‖=
    ‖dG coeff ae‖*(xG (N:Real)*‖I‖):=by
   simpa only [mul_zero,sub_zero] using Bq (XE (N:Real)) (dG coeff ae) I 0
  rw [ab]
  calc
   _<=2*(ε/2):=mul_le_mul fr dr (by positivity) (by norm_num)
   _=ε:=by ring
end aR.aF
open MeasureTheory Set
open scoped Interval Topology
namespace aR.dM
noncomputable def value (σ w t:Real):Real:=σ+(1-σ)*cQ.value w t
noncomputable def first (σ w t:Real):Real:=(1-σ)*cQ.first w t
lemma hasDerivAt_value (σ w t:Real):HasDerivAt (value σ w) (first σ w t) t:=by
 simpa only [value,first] using! ((cQ.hasDerivAt_value w t).const_mul (1-σ)).const_add σ
lemma continuous_value (σ w:Real):Continuous (value σ w):=
 continuous_const.add (continuous_const.mul (cQ.continuous_value w))
lemma continuous_first (σ w:Real):Continuous (first σ w):=
 continuous_const.mul (cQ.continuous_first w)
lemma value_bounds {σ w:Real} (_hσ:0<=σ) (al:σ<=1)
  (hw:0< w) (ad:w<=1/8) (t:Real):σ<=value σ w t/\value σ w t<=1:=by
 obtain ⟨J,o⟩:=cQ.value_bounds hw ad t
 have hp:=mul_nonneg (sub_nonneg.mpr al) J
 have O:=mul_le_mul_of_nonneg_left o (sub_nonneg.mpr al)
 dsimp [value]
 constructor<;>nlinarith
lemma Nl {σ w t:Real} (hw:0< w) (ad:w<=1/8)
  (ht:t<= -1/2+w):value σ w t=σ:=by
 simp only [value,cQ.g9 hw ad ht,mul_zero,add_zero]
lemma La {σ w t:Real} (hw:0< w) (ad:w<=1/8)
  (ht:1/2-w<=t):value σ w t=σ:=by
 simp only [value,cQ.gO hw ad ht,mul_zero,add_zero]
lemma first_bound {σ w C:Real} (aI:0<=σ) (al:σ<=1) (hC:0<=C)
  (hw:0< w) (cc:∀x, |deriv SI x| <=C) (t:Real):
  |first σ w t| <=2*C/w:=by
 rw [first,abs_mul,abs_of_nonneg (sub_nonneg.mpr al)]
 calc
  _<=(1-σ)*(2*C/w):=mul_le_mul_of_nonneg_left (cQ.first_bound hw cc t)
   (sub_nonneg.mpr al)
  _<=1*(2*C/w):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  _=_:=one_mul _
lemma energy_lower_bound {σ w:Real} (aI:0<=σ) (_hσ₁:σ<=1)
  (hw:0< w) (ad:w<=1/8):
  1-4*w<=∫ t in (-1/2:Real)..(1/2),(value σ w t)^2:=by
 have o (t:Real):cQ.value w t<=value σ w t:=by
  have h:=mul_nonneg aI (sub_nonneg.mpr (cQ.value_bounds hw ad t).2)
  dsimp [value];nlinarith
 have h:=Zl (μ:=volume) (by norm_num:(-1/2:Real)<=1/2)
  ((cQ.continuous_value w).pow 2 |>.intervalIntegrable (-1/2) (1/2))
  ((continuous_value σ w).pow 2 |>.intervalIntegrable (-1/2) (1/2))
  (λ t _=>pow_le_pow_left₀ (cQ.value_bounds hw ad t).1 (o t) 2)
 exact (cQ.energy_lower_bound hw ad).trans h
noncomputable def scaled (σ w af aa t:Real):Real:=value σ w ((t-aa)/af)
noncomputable def j3 (σ w af aa t:Real):Real:=first σ w ((t-aa)/af)/af
lemma Da (σ w af aa t:Real):
  HasDerivAt (scaled σ w af aa) (j3 σ w af aa t) t:=by
 have h:=(hasDerivAt_value σ w ((t-aa)/af)).comp t
  (((hasDerivAt_id t).sub_const aa).div_const af)
 exact h.congr_deriv (by dsimp [j3]; ring)
lemma sK (σ w af aa:Real):Continuous (scaled σ w af aa):=
 (continuous_value σ w).comp ((continuous_id.sub continuous_const).div_const af)
lemma IU (σ w af aa:Real):Continuous (j3 σ w af aa):=
 ((continuous_first σ w).comp ((continuous_id.sub continuous_const).div_const af)).div_const af
lemma k5 {σ w:Real} (aI:0<=σ) (al:σ<=1)
  (hw:0< w) (ad:w<=1/8) (af aa t:Real):
  σ<=scaled σ w af aa t/\scaled σ w af aa t<=1:=
 value_bounds aI al hw ad _
lemma Lg {σ w af aa t:Real} (ai:0< af)
  (hw:0< w) (ad:w<=1/8) (ht:t<=aa-af/2+w*af):
  scaled σ w af aa t=σ:=by
 apply Nl hw ad;apply (div_le_iff₀ ai).mpr;nlinarith
lemma JM {σ w af aa t:Real} (ai:0< af)
  (hw:0< w) (ad:w<=1/8) (ht:aa+af/2-w*af<=t):
  scaled σ w af aa t=σ:=by
 apply La hw ad;apply (le_div_iff₀ ai).mpr;nlinarith
lemma V9 {σ w af aa:Real} (ai:0< af):
  (∫ t in (aa-af/2)..(aa+af/2),(scaled σ w af aa t)^2)=
   af*(∫ t in (-1/2:Real)..(1/2),(value σ w t)^2):=by
 have h:=acS (f:=λ t=>(value σ w t)^2)
  (a:=aa-af/2) (b:=aa+af/2) (one_div_ne_zero ai.ne') (aa/af)
 have J:(1/af)*(aa-af/2)-aa/af= -1/2:=by field_simp; ring
 have o:(1/af)*(aa+af/2)-aa/af=1/2:=by field_simp; ring
 rw [J,o] at h
 have he (t:Real):(t-aa)/af=(1/af)*t-aa/af:=by ring
 simpa only [scaled,he,one_div,inv_inv,smul_eq_mul] using h
lemma Ck {σ w af aa:Real} (aI:0<=σ) (al:σ<=1)
  (hw:0< w) (ad:w<=1/8) (ai:0< af):
  af*(1-4*w)<=∫ t in (aa-af/2)..(aa+af/2),(scaled σ w af aa t)^2:=by
 rw [V9 ai];exact mul_le_mul_of_nonneg_left (energy_lower_bound aI al hw ad) ai.le
end aR.dM
open MeasureTheory Set
open scoped Interval Topology
namespace aR.dM
noncomputable def inner (w af aa x:Real):Real:=
 cQ.value (w/4) ((x-aa)/af)
noncomputable def q7 (w af aa x:Real):Real:=
 cQ.first (w/4) ((x-aa)/af)/af
lemma Fz (w af aa x:Real):
  HasDerivAt (inner w af aa) (q7 w af aa x) x:=by
 have h:=(cQ.hasDerivAt_value (w/4) ((x-aa)/af)).comp x
  (((hasDerivAt_id x).sub_const aa).div_const af)
 exact h.congr_deriv (by dsimp [q7]; ring)
lemma continuous_inner (w af aa:Real):Continuous (inner w af aa):=
 (cQ.continuous_value _).comp ((continuous_id.sub continuous_const).div_const af)
lemma tZ (w af aa:Real):Continuous (q7 w af aa):=
 ((cQ.continuous_first _).comp ((continuous_id.sub continuous_const).div_const af)).div_const af
lemma z7 {w:Real} (hw:0< w) (ad:w<=1/8) (af aa x:Real):
  0<=inner w af aa x/\inner w af aa x<=1:=
 cQ.value_bounds (by positivity) (by linarith) _
lemma Qd {w af aa x:Real} (hw:0< w) (ad:w<=1/8) (ai:0< af)
  (hx:x<=aa-af/2+w*af/4\/aa+af/2-w*af/4<=x):
  inner w af aa x=0:=by
 rcases hx with hl | hr
 ·
  apply cQ.g9 (by positivity) (by linarith)
  apply (div_le_iff₀ ai).mpr;nlinarith
 ·
  apply cQ.gO (by positivity) (by linarith)
  apply (le_div_iff₀ ai).mpr;nlinarith
lemma Yj {w af aa x:Real} (hw:0< w) (ai:0< af)
  (hx:x∈Icc (aa-af/2+w*af/2) (aa+af/2-w*af/2)):
  inner w af aa x=1:=by
 apply cQ.Sm (by positivity)
 constructor
 ·
  apply (le_div_iff₀ ai).mpr;nlinarith [hx.1]
 ·
  apply (div_le_iff₀ ai).mpr;nlinarith [hx.2]
lemma Eb {w af aa x:Real} (hw:0< w) (ad:w<=1/8) (ai:0< af)
  (hx:inner w af aa x ≠ 0):x∈Icc (aa-af/2) (aa+af/2):=by
 have hp:0< w*af/4:=by positivity
 constructor
 ·
  by_contra h
  exact hx (Qd hw ad ai (Or.inl (by linarith)))
 ·
  by_contra h
  exact hx (Qd hw ad ai (Or.inr (by linarith)))
lemma RQ {w af C:Real} (hw:0< w) (ai:0< af)
  (hC:∀x, |deriv SI x| <=C) (aa x:Real):
  |q7 w af aa x| <=8*C/(w*af):=by
 rw [q7,abs_div,abs_of_pos ai]
 have h:=div_le_div_of_nonneg_right (cQ.first_bound (show 0< w/4 by positivity) hC
  ((x-aa)/af)) ai.le
 exact h.trans_eq (by field_simp; ring)
lemma C7 {σ w af C:Real} (aI:0<=σ) (al:σ<=1)
  (hw:0< w) (ai:0< af) (bl:0<=C)
  (hC:∀x, |deriv SI x| <=C) (aa x:Real):
  |j3 σ w af aa x| <=2*C/(w*af):=by
 rw [j3,abs_div,abs_of_pos ai]
 have h:=div_le_div_of_nonneg_right (first_bound aI al bl hw hC ((x-aa)/af)) ai.le
 exact h.trans_eq (by rw [div_div])
lemma QY {w x:Real} (hw:0< w) (ad:w<=1/8):
  (x<=0->0<=cQ.first w x)/\(0<=x->cQ.first w x<=0):=by
 have o (y:Real):0<=deriv SI y:=Real.smoothTransition.monotone.deriv_nonneg
 constructor
 ·
  intro t
  rw [cQ.first,cQ.n6
   (show (x-1/2+2*w)/w< 0 from div_neg_of_neg_of_pos (by linarith) hw),sub_zero]
  exact div_nonneg (o _) hw.le
 ·
  intro t
  rw [cQ.first,cQ.nL
   (show 1< (x+1/2-w)/w by apply (lt_div_iff₀ hw).mpr; linarith),zero_sub]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (o _)) hw.le
lemma Jv {w af aa x:Real} (hw:0< w) (ad:w<=1/8) (ai:0< af):
  (x<=aa->0<=q7 w af aa x)/\
   (aa<=x->q7 w af aa x<=0):=by
 obtain ⟨t,o⟩:=QY (show 0< w/4 by positivity)
  (show w/4<=1/8 by linarith) (x:=(x-aa)/af)
 constructor
 ·
  intro J
  exact div_nonneg (t (div_nonpos_of_nonpos_of_nonneg (by linarith) ai.le)) ai.le
 ·
  intro J
  exact div_nonpos_of_nonpos_of_nonneg (o (div_nonneg (by linarith) ai.le)) ai.le
end aR.dM
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.aF
open aW
noncomputable def d9 (S:Real ≃o Real) (ae ac u v:Real):Real:=
 min (transfer S ae ac u) (transfer S ae ac v)
noncomputable def dO (S:Real ≃o Real) (ae ac u v:Real):Real:=
 max (transfer S ae ac u) (transfer S ae ac v)
lemma zo (S:Real ≃o Real) (ae ac:Real):Continuous (transfer S ae ac):=
 continuous_const.sub (continuous_const.mul S.continuous)
lemma B5 (S:Real ≃o Real) (ae ac:Real) {u v:Real} (huv:u<=v):
  transfer S ae ac '' Icc u v=Icc (d9 S ae ac u v) (dO S ae ac u v):=by
 change transfer S ae ac '' Icc u v=uIcc (transfer S ae ac u) (transfer S ae ac v);rw [<-uIcc_of_le huv];rcases le_total 0 ae with hl | hl
 ·
  apply (zo S ae ac).continuousOn.image_uIcc_of_antitoneOn;intro x _ y _ t;exact sub_le_sub_left (mul_le_mul_of_nonneg_left (S.monotone t) hl) ac
 ·
  apply (zo S ae ac).continuousOn.image_uIcc_of_monotoneOn;intro x _ y _ t;exact sub_le_sub_left (mul_le_mul_of_nonpos_left (S.monotone t) hl) ac
lemma oI (S:Real ≃o Real) {ae:Real} (ak:ae ≠ 0) (ac:Real)
  {u v t:Real} (huv:u<=v):
  inverse S ae ac t∈Icc u v↔t∈Icc (d9 S ae ac u v) (dO S ae ac u v):=by
 constructor
 ·
  intro J
  have h:=mem_image_of_mem (transfer S ae ac) J
  rwa [vH S ak,B5 S ae ac huv] at h
 ·
  intro J;rw [<-B5 S ae ac huv] at J;obtain ⟨x,O,rfl⟩:=J;simpa only [j4 S ak] using O
lemma Qc (S:Real ≃o Real) (ae ac:Real) {u v:Real} (huv:u<=v):
  dO S ae ac u v-d9 S ae ac u v= |ae| *(S v-S u):=by
 rw [dO,d9,max_sub_min_eq_abs];exact Tk S ae ac huv
lemma QC {S:Real ≃o Real} {χ:Real->Real} {σ ae:Real}
  (aI:0< σ) (ak:ae ≠ 0)
  (hS:∀x,HasDerivAt (λ y=>S y) ((χ x)^2) x)
  (bo:∀x,σ<=χ x/\χ x<=1) (ac t s:Real):
  |inverse S ae ac t-inverse S ae ac s| <=
   (1/(|ae| *σ^2))*|t-s| :=by
 apply convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
  (λ x _=>(jz hS
   (λ x=>(aI.trans_le (bo x).1).ne') ak ac x).hasDerivWithinAt)
  (λ x _=>?_) (mem_univ s) (mem_univ t)
 simpa only [SK] using (lG (S:=S) aI ak bo ac x).2
lemma Kp (S:Real ≃o Real) {ae:Real} (ak:ae ≠ 0) (ac u v:Real):
  (inverse S ae ac (d9 S ae ac u v)=u\/
   inverse S ae ac (d9 S ae ac u v)=v)/\
  (inverse S ae ac (dO S ae ac u v)=u\/
   inverse S ae ac (dO S ae ac u v)=v):=by
 rcases le_total (transfer S ae ac u) (transfer S ae ac v) with h | h
 ·
  simp only [d9,dO,min_eq_left h,max_eq_right h,j4 S ak,eq_self,true_or,or_true,and_self]
 ·
  simp only [d9,dO,min_eq_right h,max_eq_left h,j4 S ak,eq_self,true_or,or_true,and_self]
lemma Ip {S:Real ≃o Real} {χ G:Real->Real} {σ ae u v gap:Real}
  (aI:0< σ) (ak:ae ≠ 0) (_hgap:0<=gap)
  (hS:∀x,HasDerivAt (λ y=>S y) ((χ x)^2) x)
  (bo:∀x,σ<=χ x/\χ x<=1)
  (hG:∀x,x<=u+gap\/v-gap<=x->G x=0) (ac t:Real)
  (ht:t∈Icc (d9 S ae ac u v) (dO S ae ac u v))
  (cr:t<=d9 S ae ac u v+|ae| *σ^2*gap\/
   dO S ae ac u v-|ae| *σ^2*gap<=t):G (inverse S ae ac t)=0:=by
 have J (s:Real) (hs: |t-s| <= |ae| *σ^2*gap)
   (he:inverse S ae ac s=u\/inverse S ae ac s=v):
   G (inverse S ae ac t)=0:=by
  have h:=(QC aI ak hS bo ac t s).trans
   (mul_le_mul_of_nonneg_left hs (by positivity))
  have bq:(1/(|ae| *σ^2))*(|ae| *σ^2*gap)=gap:=by
   field_simp [abs_ne_zero.mpr ak,aI.ne']
  rw [bq] at h
  rcases he with he | he<;>rw [he] at h
  ·
   exact hG _ (Or.inl (by linarith [(abs_le.mp h).2]))
  ·
   exact hG _ (Or.inr (by linarith [(abs_le.mp h).1]))
 obtain ⟨hl,O⟩:=Kp S ak ac u v;rcases cr with cr | cr
 ·
  exact J _ (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith) hl
 ·
  exact J _ (by rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith) O
lemma oH (S:Real ≃o Real) (ae ac R x:Real):
  transfer S (-ae) (R-ac) x=R-transfer S ae ac x:=by
 unfold transfer
 ring
lemma Jt (S:Real ≃o Real) (ae ac R t:Real):
  inverse S (-ae) (R-ac) (R-t)=inverse S ae ac t:=by
 unfold inverse
 congr 1;ring
lemma Wg (S:Real ≃o Real) (Q:Real->Real) (ae ac R t:Real):
  phase S Q (-ae) (R-ac) (R-t)= -phase S Q ae ac t:=by
 unfold phase
 rw [Jt];ring
end aR.aF
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.aF
open aW
theorem r5 {S:Real ≃o Real} {Q χ G G1:Real->Real}
  {ae σ N u v:Real} (ak:ae ≠ 0) (aI:0< σ) (hN:0< N) (huv:u<=v)
  (hS:∀x,HasDerivAt (λ y=>S y) ((χ x)^2) x)
  (hQ:∀x,HasDerivAt Q (S x) x) (bo:∀x,χ x ≠ 0)
  (hG:∀x,HasDerivAt G (G1 x) x) (gi:Continuous G1)
  (fE:∀x,0<=G x/\G x<=1) (hsigma:∀x∈Icc u v,χ x=σ)
  (bc:(∀x∈Icc u v,0<=G1 x)\/(∀x∈Icc u v,G1 x<=0))
  (ac k:Real) (coeff:Complex):
  xG N*‖∫ t in (transfer S ae ac u)..(transfer S ae ac v),
   dG coeff ae*((1-G (inverse S ae ac t):Real):Complex)*
    character (N*phase S Q ae ac t-k*t)‖<=12*‖coeff‖*σ:=by
 let a:=d9 S ae ac u v
 let b:=dO S ae ac u v
 let X:=inverse S ae ac
 let Λ:= -(ae*σ^2)⁻¹
 have O {t:Real} (J:t∈Icc a b):X t∈Icc u v:=
  (oI S ak ac huv).mpr J
 have hX {t:Real} (J:t∈Icc a b):HasDerivAt X Λ t:=by
  have h:=jz hS bo ak ac t
  have he:χ (inverse S ae ac t)=σ:=hsigma _ (O J)
  simpa only [second,he] using h
 have hg {t:Real} (J:t∈Icc a b):
   HasDerivAt (λ t=>1-G (X t)) (-(G1 (X t))*Λ) t:=by
  have h:=(hasDerivAt_const t (1:Real)).sub ((hG _).comp t (hX J))
  exact h.congr_deriv (by ring)
 have e0:(∀t∈Icc a b,0<= -(G1 (X t))*Λ)\/
   (∀t∈Icc a b, -(G1 (X t))*Λ<=0):=by
  rcases bc with hp | hn<;>rcases le_total 0 Λ with bd | bd
  ·
   exact Or.inr (λ t J=>mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hp _ (O J))) bd)
  ·
   exact Or.inl (λ t J=>mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hp _ (O J))) bd)
  ·
   exact Or.inl (λ t J=>mul_nonneg (neg_nonneg.mpr (hn _ (O J))) bd)
  ·
   exact Or.inr (λ t J=>mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (hn _ (O J))) bd)
 have h:=N4 (show a<=b from min_le_max) hN ak aI
  (λ t _=>(lD hS hQ bo ak ac t).hasDerivWithinAt)
  (λ t J=>(hX J).hasDerivWithinAt) (λ t J=>(hg J).hasDerivWithinAt)
  (((gi.comp (iJ S ae ac)).neg.mul continuous_const).continuousOn)
  (λ t _=>abs_le.mpr ⟨by linarith [(fE (X t)).2],by linarith [(fE (X t)).1]⟩)
  e0 coeff (k:=k)
 simpa only [a,b,d9,dO,acR] using h
theorem DU {S:Real ≃o Real} {Q χ G G1:Real->Real}
  {ae σ N u e f v:Real} (ak:ae ≠ 0) (aI:0< σ) (hN:0< N)
  (eg:u<=e) (fR:e<=f) (hfv:f<=v)
  (hS:∀x,HasDerivAt (λ y=>S y) ((χ x)^2) x)
  (hQ:∀x,HasDerivAt Q (S x) x) (bo:∀x,χ x ≠ 0)
  (hG:∀x,HasDerivAt G (G1 x) x) (gi:Continuous G1)
  (fE:∀x,0<=G x/\G x<=1) (hGone:∀x∈Icc e f,G x=1)
  (hσl:∀x∈Icc u e,χ x=σ) (hσr:∀x∈Icc f v,χ x=σ)
  (hGl:∀x∈Icc u e,0<=G1 x) (hGr:∀x∈Icc f v,G1 x<=0)
  (ac k:Real) (coeff:Complex):
  xG N*‖∫ t in (d9 S ae ac u v)..(dO S ae ac u v),
   dG coeff ae*((1-G (inverse S ae ac t):Real):Complex)*
    character (N*phase S Q ae ac t-k*t)‖<=24*‖coeff‖*σ:=by
 let T:=transfer S ae ac
 let X:=inverse S ae ac
 let F:Real->Complex:=λ t=>dG coeff ae*((1-G (X t):Real):Complex)*
  character (N*phase S Q ae ac t-k*t)
 have ia:Continuous G:=continuous_iff_continuousAt.mpr (λ x=>(hG x).continuousAt)
 have fH:Continuous (phase S Q ae ac):=
  continuous_iff_continuousAt.mpr (λ t=>(lD hS hQ bo ak ac t).continuousAt)
 have eZ:Continuous F:=by
  dsimp [F,character]
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
   (continuous_const.sub (ia.comp (iJ S ae ac))))).mul
   (aP.continuous_phase.comp (continuous_const.mul
    ((continuous_const.mul fH).sub (continuous_const.mul continuous_id))))
 have hi (x y:Real):IntervalIntegrable F volume (T x) (T y):=eZ.intervalIntegrable _ _
 have b7:(∫ t in (T e)..(T f),F t)=0:=by
  calc
   _=∫ _ in (T e)..(T f),(0:Complex):=Km (by
    intro t ht
    have hx:=(oI S ak ac fR).mpr ht
    dsimp [F,X]
    rw [hGone _ hx,sub_self,XM,mul_zero,zero_mul])
   _=0:=by simp
 have O:=S9 (hi u e) (hi e f)
 have J:=S9 (hi u f) (hi f v)
 rw [b7,add_zero] at O;rw [<-O] at J
 have hl:=r5 ak aI hN eg hS hQ bo hG gi fE hσl
  (Or.inl hGl) ac k coeff
 have hr:=r5 ak aI hN hfv hS hQ bo hG gi fE hσr
  (Or.inr hGr) ac k coeff
 change xG N*‖∫ t in (min (T u) (T v))..(max (T u) (T v)),F t‖<=_;rw [acR,<-J]
 calc
  _<=xG N*(‖∫ t in (T u)..(T e),F t‖+‖∫ t in (T f)..(T v),F t‖):=
   mul_le_mul_of_nonneg_left (norm_add_le _ _) (XE _)
  _=xG N*‖∫ t in (T u)..(T e),F t‖+xG N*‖∫ t in (T f)..(T v),F t‖:=by ring
  _<=12*‖coeff‖*σ+12*‖coeff‖*σ:=add_le_add hl hr
  _=_:=by ring
end aR.aF
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.aF
open aW
structure Cell (σ w af aa:Real) where
 S:Real ≃o Real
 Q:Real->Real
 derivS:∀x,HasDerivAt (λ y=>S y) ((dM.scaled σ w af aa x)^2) x
 derivQ:∀x,HasDerivAt Q (S x) x
 difference:∀u v,S v-S u=∫ x in u..v,(dM.scaled σ w af aa x)^2
 bound:∀x, |S x| <= |x-aa|
noncomputable def cell {σ w:Real} (aI:0< σ) (al:σ<=1)
  (hw:0< w) (ad:w<=1/8) (af aa:Real):Cell σ w af aa:=by
 let o:=dM.scaled σ w af aa
 have t:Continuous o:=dM.sK _ _ _ _
 have J:∀x,σ<=o x/\o x<=1:=dM.k5 aI.le al hw ad af aa
 let S:=z5 o aa σ aI t (λ x=>(J x).1)
 refine ⟨S,Jp o aa,?_,?_,?_,?_⟩
 ·
  exact EO aI t (λ x=>(J x).1) aa
 ·
  intro x;simpa only [S,lW] using Bc t aa x
 ·
  intro u v;simp only [S,lW];exact Wb t aa u v
 ·
  intro x;simp only [S,lW]
  exact RD (λ x=>abs_le.mpr ⟨by linarith [(J x).1],(J x).2⟩) aa x
lemma Xp {σ w af aa:Real} (D:Cell σ w af aa) (ai:0< af)
  (ae ac:Real):
  dO D.S ae ac (aa-af/2) (aa+af/2)-
   d9 D.S ae ac (aa-af/2) (aa+af/2)=
   |ae| *(∫ x in (aa-af/2)..(aa+af/2),(dM.scaled σ w af aa x)^2):=by
 rw [Qc D.S ae ac (by linarith),D.difference]
lemma Q7 {σ w af aa:Real} (D:Cell σ w af aa)
  (aI:0< σ) (al:σ<=1) (hw:0< w) (ad:w<=1/8) (ai:0< af)
  (ae ac:Real):
  |ae| *(af*(1-4*w))<=dO D.S ae ac (aa-af/2) (aa+af/2)-
   d9 D.S ae ac (aa-af/2) (aa+af/2):=by
 rw [Xp D ai];exact mul_le_mul_of_nonneg_left (dM.Ck aI.le al hw ad ai) (abs_nonneg _)
lemma Sh {σ w af aa ae:Real} (D:Cell σ w af aa)
  (ai:0< af) (ak:ae ≠ 0) (ac:Real) {t:Real}
  (ht:t∈Icc (d9 D.S ae ac (aa-af/2) (aa+af/2))
   (dO D.S ae ac (aa-af/2) (aa+af/2))):
  |t-ac| <= |ae| *(af/2):=by
 have o:=(oI D.S ak ac (show aa-af/2<=aa+af/2 by linarith)).mpr ht
 have J: |D.S (inverse D.S ae ac t)| <=af/2:=
  (D.bound _).trans (abs_le.mpr ⟨by linarith [o.1],by linarith [o.2]⟩)
 calc
  |t-ac| = |ae| * |D.S (inverse D.S ae ac t)| :=by
   nth_rw 1 [<-vH D.S ak ac t]
   simp only [transfer];rw [sub_sub_cancel_left,abs_neg,abs_mul]
  _<=_:=mul_le_mul_of_nonneg_left J (abs_nonneg _)
lemma Oe {σ w af aa ae:Real} (D:Cell σ w af aa)
  (aI:0< σ) (al:σ<=1) (hw:0< w) (ad:w<=1/8)
  (ai:0< af) (ak:ae ≠ 0) (ac:Real):
  ∃η:Real,0< η/\
   2*η<=dO D.S ae ac (aa-af/2) (aa+af/2)-
    d9 D.S ae ac (aa-af/2) (aa+af/2)/\
   ∀t∈Icc (d9 D.S ae ac (aa-af/2) (aa+af/2))
    (dO D.S ae ac (aa-af/2) (aa+af/2)),
    t<=d9 D.S ae ac (aa-af/2) (aa+af/2)+η\/
     dO D.S ae ac (aa-af/2) (aa+af/2)-η<=t->
    dM.inner w af aa (inverse D.S ae ac t)=0:=by
 let η:= |ae| *σ^2*(w*af/4)
 have o:=dM.k5 aI.le al hw ad af aa
 have J:σ^2*af<=D.S (aa+af/2)-D.S (aa-af/2):=by
  have h:=Stationary.iQ
   (λ t _=>(D.derivS t).hasDerivWithinAt)
   ((dM.sK σ w af aa).pow 2).continuousOn
   (λ t _=>pow_le_pow_left₀ aI.le (o t).1 2)
   (show aa-af/2∈Icc (aa-af/2) (aa+af/2) by constructor<;>linarith)
   (show aa+af/2∈Icc (aa-af/2) (aa+af/2) by constructor<;>linarith)
   (show aa-af/2<=aa+af/2 by linarith)
  have he:(aa+af/2)-(aa-af/2)=af:=by ring
  simpa only [he] using h
 refine ⟨η,by dsimp [η]; positivity,?_,?_⟩
 ·
  rw [Qc D.S ae ac (by linarith)]
  calc
   2*η=(|ae| *σ^2*af)*(w/2):=by dsimp [η]; ring
   _<=(|ae| *σ^2*af)*1:=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
   _<= |ae| *(D.S (aa+af/2)-D.S (aa-af/2)):=by
    simpa only [mul_one,mul_assoc] using mul_le_mul_of_nonneg_left J (abs_nonneg ae)
 ·
  intro t O cr
  exact Ip aI ak (show 0<=w*af/4 by positivity) D.derivS o
   (λ x hx=>dM.Qd hw ad ai hx) ac t O cr
theorem DQ {σ w af aa ae:Real} (D:Cell σ w af aa)
  (aI:0< σ) (al:σ<=1) (hw:0< w) (ad:w<=1/8)
  (ai:0< af) (ak:ae ≠ 0) (ac:Real) (coeff:Complex)
  (hc:‖coeff‖/xG |ae| <=2) {ε:Real} (de:0< ε):
  ∀ᶠ N:Nat in atTop,∀x:Real,
   ‖(xG (N:Real):Complex)*
    (∫ t in (d9 D.S ae ac (aa-af/2) (aa+af/2))..
     (dO D.S ae ac (aa-af/2) (aa+af/2)),
     dG coeff ae*(dM.inner w af aa (inverse D.S ae ac t):Complex)*
      character ((N:Real)*(phase D.S D.Q ae ac t-x*t))) -
    coeff*((dM.inner w af aa x*dM.scaled σ w af aa x:Real):Complex)*
     character ((N:Real)*(-x*ac+ae*D.Q x))‖<=ε:=by
 obtain ⟨C,O,o,_⟩:=cQ.g8;obtain ⟨η,bE,ba,J⟩:=Oe D aI al hw ad ai ak ac
 apply wM bE ba aI ak
  (by positivity:0<=2*C/(w*af)) (by positivity:0<=8*C/(w*af))
  D.derivS D.derivQ (dM.Da σ w af aa)
  (dM.k5 aI.le al hw ad af aa)
  (dM.C7 aI.le al hw ai O.le o aa)
  (dM.Fz w af aa) (dM.tZ w af aa)
  (λ x=>abs_le.mpr ⟨by linarith [(dM.z7 hw ad af aa x).1],
   (dM.z7 hw ad af aa x).2⟩)
  (dM.RQ hw ai o aa) J ?_ hc de
 intro x hx;refine ⟨transfer D.S ae ac x,?_,j4 D.S ak ac x⟩
 rw [<-B5 D.S ae ac (show aa-af/2<=aa+af/2 by linarith)]
 exact mem_image_of_mem _ (dM.Eb hw ad ai hx)
end aR.aF
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.aF
open aW
theorem Oi {σ w af aa ae:Real} (D:Cell σ w af aa)
  (aI:0< σ) (al:σ<=1) (hw:0< w) (ad:w<=1/8)
  (ai:0< af) (ak:ae ≠ 0) {N:Real} (hN:0< N)
  (ac k:Real) (coeff:Complex):
  xG N*‖∫ t in (d9 D.S ae ac (aa-af/2) (aa+af/2))..
   (dO D.S ae ac (aa-af/2) (aa+af/2)),
   dG coeff ae*((1-dM.inner w af aa (inverse D.S ae ac t):Real):Complex)*
    character (N*phase D.S D.Q ae ac t-k*t)‖<=24*‖coeff‖*σ:=by
 have O:w*af<=af:=mul_le_of_le_one_left ai.le (by linarith)
 have J:=dM.k5 aI.le al hw ad af aa
 apply DU (e:=aa-af/2+w*af/2) (f:=aa+af/2-w*af/2)
  ak aI hN (by linarith [mul_pos hw ai]) (by linarith) (by linarith [mul_pos hw ai])
  D.derivS D.derivQ (λ x=>(aI.trans_le (J x).1).ne')
  (dM.Fz w af aa) (dM.tZ w af aa)
  (dM.z7 hw ad af aa) (λ x o=>dM.Yj hw ai o)
 ·
  intro x o
  exact dM.Lg ai hw ad (by nlinarith [o.2,mul_pos hw ai])
 ·
  intro x o
  exact dM.JM ai hw ad (by nlinarith [o.1,mul_pos hw ai])
 ·
  intro x o
  exact (dM.Jv hw ad ai).1 (by linarith [o.2])
 ·
  intro x o
  exact (dM.Jv hw ad ai).2 (by linarith [o.1])
theorem L7 {σ w af aa ae:Real} (D:Cell σ w af aa)
  (aI:0< σ) (al:σ<=1) (hw:0< w) (ad:w<=1/8)
  (ai:0< af) (ak:ae ≠ 0) (ac:Real) (coeff:Complex)
  (hc:‖coeff‖/xG |ae| <=2) {ε:Real} (de:0< ε):
  ∀ᶠ N:Nat in atTop,∀x:Real,
   ‖(xG (N:Real):Complex)*
    (∫ t in (d9 D.S ae ac (aa-af/2) (aa+af/2))..
     (dO D.S ae ac (aa-af/2) (aa+af/2)),
     dG coeff ae*character ((N:Real)*(phase D.S D.Q ae ac t-x*t))) -
    coeff*((dM.inner w af aa x*dM.scaled σ w af aa x:Real):Complex)*
     character ((N:Real)*(-x*ac+ae*D.Q x))‖<=ε+24*‖coeff‖*σ:=by
 have hs:=DQ D aI al hw ad ai ak ac coeff hc de
 have hb:=dM.k5 aI.le al hw ad af aa
 let X:=inverse D.S ae ac
 let o:=phase D.S D.Q ae ac
 let a:=d9 D.S ae ac (aa-af/2) (aa+af/2)
 let b:=dO D.S ae ac (aa-af/2) (aa+af/2)
 have fH:Continuous o:=continuous_iff_continuousAt.mpr (λ t=>
  (lD D.derivS D.derivQ (λ x=>(aI.trans_le (hb x).1).ne') ak ac t).continuousAt)
 have ia:Continuous (λ t=>dM.inner w af aa (X t)):=
  (dM.continuous_inner w af aa).comp (iJ D.S ae ac)
 filter_upwards [hs,eventually_ge_atTop (1:Nat)] with N c2 hN
 intro x
 have ca:0< (N:Real):=by exact_mod_cast (lt_of_lt_of_le XG hN)
 let E:Real->Complex:=λ t=>character ((N:Real)*(o t-x*t))
 let U:Real->Complex:=λ t=>dG coeff ae*(dM.inner w af aa (X t):Complex)*E t
 let V:Real->Complex:=λ t=>dG coeff ae*((1-dM.inner w af aa (X t):Real):Complex)*E t
 let Z:Complex:=coeff*((dM.inner w af aa x*dM.scaled σ w af aa x:Real):Complex)*
  character ((N:Real)*(-x*ac+ae*D.Q x))
 have fY:Continuous E:=aP.continuous_phase.comp (continuous_const.mul
  (continuous_const.mul (fH.sub (continuous_const.mul continuous_id))))
 have ag:Continuous U:=(continuous_const.mul (Complex.continuous_ofReal.comp ia)).mul fY
 have ab:Continuous V:=(continuous_const.mul
  (Complex.continuous_ofReal.comp (continuous_const.sub ia))).mul fY
 have he:(∫ t in a..b,dG coeff ae*E t)=(∫ t in a..b,U t)+(∫ t in a..b,V t):=by
  rw [<-Yy (ag.intervalIntegrable _ _) (ab.intervalIntegrable _ _)];apply Km;intro t _;dsimp [U,V];push_cast;ring
 have O:=Oi D aI al hw ad ai ak ca ac ((N:Real)*x) coeff
 have aL (t:Real):(N:Real)*o t-((N:Real)*x)*t=(N:Real)*(o t-x*t):=by ring
 change xG (N:Real)*‖∫ t in a..b,dG coeff ae*
  ((1-dM.inner w af aa (X t):Real):Complex)*character ((N:Real)*o t-((N:Real)*x)*t)‖<=_ at O
 simp_rw [aL] at O;change xG (N:Real)*‖∫ t in a..b,V t‖<=24*‖coeff‖*σ at O
 have hn:‖(xG (N:Real):Complex)*(∫ t in a..b,V t)‖<=24*‖coeff‖*σ:=by
  simpa only [norm_mul,VN,SK,abs_of_nonneg (XE _)] using O
 have hi:‖(xG (N:Real):Complex)*(∫ t in a..b,U t)-Z‖<=ε:=c2 x
 change ‖(xG (N:Real):Complex)*(∫ t in a..b,dG coeff ae*E t)-Z‖<=_;rw [he,mul_add]
 have J:(xG (N:Real):Complex)*(∫ t in a..b,U t)+
   (xG (N:Real):Complex)*(∫ t in a..b,V t)-Z=
   ((xG (N:Real):Complex)*(∫ t in a..b,U t)-Z)+
    (xG (N:Real):Complex)*(∫ t in a..b,V t):=by ring
 rw [J];exact (norm_add_le _ _).trans (add_le_add hi hn)
end aR.aF
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.aF
open aW
noncomputable def jf {σ w af aa:Real} (D:Cell σ w af aa)
  (ae ac:Real) (coeff:Complex) (N k:Real):Complex:=
 ∫ t in (d9 D.S ae ac (aa-af/2) (aa+af/2))..
  (dO D.S ae ac (aa-af/2) (aa+af/2)),
  dG coeff ae*character (N*phase D.S D.Q ae ac t-k*t)
variable {ι κ E:Type*} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module Real E]
theorem KV {σ w af B:Real} (aa:κ->Real)
  (D:∀h,Cell σ w af (aa h)) (bu:ι->E→ₗ[Real] Real)
  (coeff:ι->Complex) (aK:κ->E) (v:E) (ac:κ->ι->Real) (z:κ->ι->Int)
  (aI:0<=σ) (al:σ<=1) (hw:0< w) (ad:w<=1/8) (ai:0< af)
  (hB:0<=B) (hF:∀y,‖∑ a,coeff a*character (bu a y)‖<=B)
  (bi:∀h a,ac h a= -bu a (aK h)+z h a)
  (bg:∀h j,h ≠ j->Disjoint (Icc (aa h-af/2) (aa h+af/2))
   (Icc (aa j-af/2) (aa j+af/2))) (k:Int) (N x:Real):
  ‖∑ h,∑ a,coeff a*((dM.inner w af (aa h) x*dM.scaled σ w af (aa h) x:Real):Complex)*
   character (-(k:Real)*ac h a+N*(bu a v)*(D h).Q x)‖<=B:=by
 classical
 let F (h:κ):Complex:=∑ a,coeff a*
  ((dM.inner w af (aa h) x*dM.scaled σ w af (aa h) x:Real):Complex)*
   character (-(k:Real)*ac h a+N*(bu a v)*(D h).Q x)
 have O (h:κ) (t:dM.inner w af (aa h) x=0):F h=0:=by simp [F,t]
 by_cases o:∀h,dM.inner w af (aa h) x=0
 ·
  change ‖∑ h,F h‖<=B
  simp only [λ h=>O h (o h),aaM,norm_zero]
  exact hB
 ·
  push Not at o
  obtain ⟨h,t⟩:=o
  have hx:=dM.Eb hw ad ai t
  have dE (j:κ) (hj:j ≠ h):F j=0:=by
   apply O
   by_contra hn
   exact Set.disjoint_left.mp (bg j h hj) (dM.Eb hw ad ai hn) hx
  change ‖∑ j,F j‖<=B
  rw [Finset.sum_eq_single h (λ j _ hj=>dE j hj) (by simp)]
  have hG:=dM.z7 hw ad af (aa h) x
  have J:=dM.k5 aI al hw ad af (aa h) x
  exact Vw bu coeff (aK h) v (ac h) (z h) (bi h) hB
   (mul_nonneg hG.1 (aI.trans J.1))
   ((mul_le_mul hG.2 J.2 (aI.trans J.1) (by norm_num)).trans_eq (one_mul 1)) hF k N _
theorem IQ {σ w af B:Real} (aa:κ->Real)
  (D:∀h,Cell σ w af (aa h)) (bu:ι->E→ₗ[Real] Real)
  (coeff:ι->Complex) (aK:κ->E) (v:E) (ac:κ->ι->Real) (z:κ->ι->Int)
  (aI:0< σ) (al:σ<=1) (hw:0< w) (ad:w<=1/8) (ai:0< af)
  (ak:∀a,bu a v ≠ 0) (hc:∀a,‖coeff a‖/xG |bu a v| <=2)
  (hB:0<=B) (hF:∀y,‖∑ a,coeff a*character (bu a y)‖<=B)
  (bi:∀h a,ac h a= -bu a (aK h)+z h a)
  (bg:∀h j,h ≠ j->Disjoint (Icc (aa h-af/2) (aa h+af/2))
   (Icc (aa j-af/2) (aa j+af/2))) {ε:Real} (de:0< ε):
  ∀ᶠ N:Nat in atTop,∀k:Int,
   ‖(xG (N:Real):Complex)*(∑ h,∑ a,jf (D h) (bu a v) (ac h a) (coeff a) N k)‖<=
    B+ε+24*σ*(y9 κ:Real)*(∑ a,‖coeff a‖):=by
 classical
 let K:Real:=(y9 κ:Real)*(y9 ι:Real)
 let e:Real:=ε/(K+1)
 have hK:0<=K:=by dsimp [K]; positivity
 have he:0< e:=by dsimp [e]; positivity
 have dn:∀ᶠ N:Nat in atTop,∀h a,∀x:Real,
   ‖(xG (N:Real):Complex)*
    (∫ t in (d9 (D h).S (bu a v) (ac h a) (aa h-af/2) (aa h+af/2))..
     (dO (D h).S (bu a v) (ac h a) (aa h-af/2) (aa h+af/2)),
     dG (coeff a) (bu a v)*character ((N:Real)*(phase (D h).S (D h).Q (bu a v) (ac h a) t-x*t))) -
    coeff a*((dM.inner w af (aa h) x*dM.scaled σ w af (aa h) x:Real):Complex)*
     character ((N:Real)*(-x*ac h a+(bu a v)*(D h).Q x))‖<=e+24*‖coeff a‖*σ:=
  eventually_all.mpr λ h=>eventually_all.mpr λ a=>
   L7 (D h) aI al hw ad ai (ak a) (ac h a) (coeff a) (hc a) he
 filter_upwards [dn,eventually_ge_atTop (1:Nat)] with N hN hN₁
 intro k
 have ca:(N:Real)≠ 0:=by exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le XG hN₁))
 let x:Real:=(k:Real)/(N:Real)
 let L (h:κ) (a:ι):Complex:=coeff a*
  ((dM.inner w af (aa h) x*dM.scaled σ w af (aa h) x:Real):Complex)*
   character (-(k:Real)*ac h a+(N:Real)*(bu a v)*(D h).Q x)
 have aL (ψ t:Real):(N:Real)*(ψ-x*t)=(N:Real)*ψ-(k:Real)*t:=by
  dsimp [x];field_simp [ca]
 have eH (h:κ) (a:ι):(N:Real)*(-x*ac h a+(bu a v)*(D h).Q x)=
   -(k:Real)*ac h a+(N:Real)*(bu a v)*(D h).Q x:=by
  dsimp [x];field_simp [ca]
 have ds (h:κ) (a:ι):
   ‖(xG (N:Real):Complex)*jf (D h) (bu a v) (ac h a) (coeff a) N k-L h a‖<=
    e+24*‖coeff a‖*σ:=by
  have J:=hN h a x
  simp_rw [aL] at J;rw [eH] at J;exact J
 have a2:‖(xG (N:Real):Complex)*(∑ h,∑ a,jf (D h) (bu a v) (ac h a) (coeff a) N k)-
   ∑ h,∑ a,L h a‖<=K*e+24*σ*(y9 κ:Real)*(∑ a,‖coeff a‖):=by
  have bq:(xG (N:Real):Complex)*(∑ h,∑ a,jf (D h) (bu a v) (ac h a) (coeff a) N k)-
    ∑ h,∑ a,L h a=∑ h,∑ a,
     ((xG (N:Real):Complex)*jf (D h) (bu a v) (ac h a) (coeff a) N k-L h a):=by
   simp only [Nk,Ww]
  rw [bq]
  calc
   _<=∑ h,∑ a,‖(xG (N:Real):Complex)*jf (D h) (bu a v) (ac h a) (coeff a) N k-L h a‖:=
    (norm_sum_le _ _).trans (S6 (λ h _=>norm_sum_le _ _))
   _<=∑ h:κ,∑ a:ι,(e+24*‖coeff a‖*σ):=
    S6 (λ h _=>S6 (λ a _=>ds h a))
   _=_:=by
    simp only [XL,Xg,Xm,nsmul_eq_mul]
    simp_rw [show∀a,24*‖coeff a‖*σ=(24*σ)*‖coeff a‖ by intro a; ring]
    rw [<-Nk];dsimp [K];ring
 have o:‖∑ h,∑ a,L h a‖<=B:=
  KV aa D bu coeff aK v ac z aI.le al hw ad ai hB hF bi bg k N x
 have O:K*e<=ε:=by
  dsimp [e];rw [<-mul_div_assoc]
  apply (div_le_iff₀ (show 0< K+1 by linarith)).mpr
  nlinarith
 have gp:(xG (N:Real):Complex)*(∑ h,∑ a,jf (D h) (bu a v) (ac h a) (coeff a) N k)=
   ((xG (N:Real):Complex)*(∑ h,∑ a,jf (D h) (bu a v) (ac h a) (coeff a) N k)-
    ∑ h,∑ a,L h a)+(∑ h,∑ a,L h a):=by ring
 rw [gp]
 exact (norm_add_le _ _).trans ((add_le_add a2 o).trans (by linarith))
end aR.aF
open Set
namespace aR.aF
noncomputable def cP {H:Nat} (h:Fin H):Real:=((h.val:Real)+1/2)/(H:Real)
noncomputable def bZ (H:Nat) (δ:Real):Real:=(1-δ/2)/(H:Real)
lemma mJ {H:Nat} {δ:Real} (hH:0< H) (aw:0< δ) (a7:δ<=1):
  0< bZ H δ/\bZ H δ< 1/(H:Real)/\
   0< δ/16/\δ/16<=1/8/\(1-δ)/(H:Real)<=bZ H δ*(1-4*(δ/16)):=by
 have o:0< (H:Real):=by exact_mod_cast hH
 refine ⟨div_pos (by linarith) o,?_,by positivity,by linarith,?_⟩
 ·
  exact (div_lt_div_iff_of_pos_right o).mpr (by linarith)
 ·
  dsimp [bZ];rw [div_mul_eq_mul_div];apply (div_le_div_iff_of_pos_right o).mpr;nlinarith [sq_nonneg δ]
lemma WC {H:Nat} (_hH:0< H) (δ:Real) (h:Fin H):
  cP h-bZ H δ/2=((h.val:Real)+δ/4)/(H:Real):=by
 dsimp [cP,bZ];ring
lemma VE {H:Nat} (_hH:0< H) (δ:Real) (h:Fin H):
  cP h+bZ H δ/2=((h.val:Real)+1-δ/4)/(H:Real):=by
 dsimp [cP,bZ];ring
lemma RU {H:Nat} {δ:Real} (hH:0< H) (_hδ:0< δ)
  (h:Fin H):
  δ/(4*(H:Real))<=cP h-bZ H δ/2/\
   cP h+bZ H δ/2<=1-δ/(4*(H:Real)):=by
 have o:0< (H:Real):=by exact_mod_cast hH
 have t:(h.val:Real)+1<=(H:Real):=by exact_mod_cast (aac h.isLt)
 rw [WC hH,VE hH];constructor
 ·
  rw [show δ/(4*(H:Real))=(δ/4)/(H:Real) by ring]
  exact div_le_div_of_nonneg_right (by linarith [VO (α:=Real) h.val]) o.le
 ·
  apply (div_le_iff₀ o).mpr
  have he:(1-δ/(4*(H:Real)))*(H:Real)=(H:Real)-δ/4:=by field_simp
  rw [he];linarith
lemma N8 {H:Nat} {δ:Real} (hH:0< H) (aw:0< δ):
  ∀h j:Fin H,h ≠ j->
   Disjoint (Icc (cP h-bZ H δ/2) (cP h+bZ H δ/2))
    (Icc (cP j-bZ H δ/2) (cP j+bZ H δ/2)):=by
 have O:0< (H:Real):=by exact_mod_cast hH
 have o (h j:Fin H) (hj:h< j):
   cP h+bZ H δ/2< cP j-bZ H δ/2:=by
  have hn:(h.val:Real)+1<=(j.val:Real):=by
   exact_mod_cast (aac (show h.val< j.val from hj))
  rw [WC hH,VE hH]
  exact (div_lt_div_iff_of_pos_right O).mpr (by linarith)
 intro h j hj;apply Set.disjoint_left.mpr;intro x J t;rcases lt_or_gt_of_ne hj with hl | hr
 ·
  linarith [o h j hl,J.2,t.1]
 ·
  linarith [o j h hr,J.1,t.2]
theorem QG {ι:Type*} [Fintype ι] {H:Nat} {δ σ:Real}
  (hH:0< H) (aw:0< δ) (a7:δ<=1) (aI:0< σ) (al:σ<=1)
  (D:∀h:Fin H,Cell σ (δ/16) (bZ H δ) (cP h))
  (ae:ι->Real) (ac:Fin H->ι->Real):
  (1-δ)*(∑ a, |ae a|)<=∑ h:Fin H,∑ a,
   (dO (D h).S (ae a) (ac h a) (cP h-bZ H δ/2) (cP h+bZ H δ/2)-
    d9 (D h).S (ae a) (ac h a) (cP h-bZ H δ/2) (cP h+bZ H δ/2)):=by
 obtain ⟨J,_,hw,t,he⟩:=mJ hH aw a7
 have o:0< (H:Real):=by exact_mod_cast hH
 calc
  _=∑ _h:Fin H,∑ a, |ae a| *((1-δ)/(H:Real)):=by
   simp only [Xg,Xm,aaZ,nsmul_eq_mul];rw [<-Zu];field_simp [o.ne']
  _<=_:=S6 (λ h _=>S6 (λ a _=>
   (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
    (Q7 (D h) aI al hw t J (ae a) (ac h a))))
lemma Ky {H:Nat} {δ σ ae:Real} (hH:0< H)
  (aw:0< δ) (a7:δ<=1) (ak:ae ≠ 0) (h:Fin H)
  (D:Cell σ (δ/16) (bZ H δ) (cP h)) (ac:Real) {t:Real}
  (ht:t∈Icc (d9 D.S ae ac (cP h-bZ H δ/2) (cP h+bZ H δ/2))
   (dO D.S ae ac (cP h-bZ H δ/2) (cP h+bZ H δ/2))):
  |t-ac| < |ae|/(2*(H:Real)):=by
 obtain ⟨J,o,_⟩:=mJ hH aw a7
 calc
  _<= |ae| *(bZ H δ/2):=Sh D J ak ac ht
  _< |ae| *((1/(H:Real))/2):=mul_lt_mul_of_pos_left
   (div_lt_div_of_pos_right o (by norm_num)) (abs_pos.mpr ak)
  _=_:=by ring
lemma Ph {δ A:Real} (aw:0< δ) (a7:δ<=1) (hA:0<=A):
  ∃σ:Real,0< σ/\σ<=1/\24*σ*A<=δ:=by
 refine ⟨δ/(48*(A+1)),by positivity,?_,?_⟩
 ·
  apply (div_le_one (by positivity:0< 48*(A+1))).mpr
  linarith
 ·
  have he:24*(δ/(48*(A+1)))*A=δ*A/(2*(A+1)):=by
   field_simp [show A+1 ≠ 0 by linarith]
   ring
  rw [he]
  apply (div_le_iff₀ (by positivity:0< 2*(A+1))).mpr
  nlinarith [mul_nonneg aw.le hA]
end aR.aF
open Set
open scoped ComplexConjugate
namespace aR.aF
open aW
lemma Vv {ae:Real} (ak:ae ≠ 0):correction (-ae)=conj (correction ae):=by
 rcases lt_or_gt_of_ne ak with hl | hl
 ·
  rw [correction,ite_eq_left (neg_pos.mpr hl),correction,ite_eq_right hl.not_gt]
  have h:=m5 (-(1/8:Real))
  simpa only [neg_neg] using h
 ·
  rw [correction,ite_eq_right (neg_neg_of_pos hl).not_gt,correction,ite_eq_left hl];exact m5 _
lemma Wf {ae:Real} (ak:ae ≠ 0) (coeff:Complex):
  dG (conj coeff) (-ae)=conj (dG coeff ae):=by
 rw [dG,dG,abs_neg,Vv ak,map_mul,map_div₀,YU]
lemma Qw (S:Real ≃o Real) (Q:Real->Real) {ae:Real} (ak:ae ≠ 0)
  (coeff:Complex) (ac R N t:Real):
  dG (conj coeff) (-ae)*character (N*phase S Q (-ae) (R-ac) (R-t))=
   conj (dG coeff ae*character (N*phase S Q ae ac t)):=by
 rw [Wf ak,Wg,map_mul,<-m5];congr 2;ring
theorem Uw {σ w af aa ae:Real} (D:Cell σ w af aa)
  (aI:0< σ) (al:σ<=1) (hw:0< w) (ad:w<=1/8)
  (ai:0< af) (ak:ae ≠ 0) (ac:Real):
  ∃M:Real,0<=M/\
   Continuous (third D.S (dM.scaled σ w af aa) (dM.j3 σ w af aa) ae ac)/\
   ∀t∈Icc (d9 D.S ae ac (aa-af/2) (aa+af/2))
    (dO D.S ae ac (aa-af/2) (aa+af/2)),
    HasDerivAt (phase D.S D.Q ae ac) (inverse D.S ae ac t) t/\
    HasDerivAt (inverse D.S ae ac) (second D.S (dM.scaled σ w af aa) ae ac t) t/\
    HasDerivAt (second D.S (dM.scaled σ w af aa) ae ac)
     (third D.S (dM.scaled σ w af aa) (dM.j3 σ w af aa) ae ac t) t/\
    aa-af/2<=inverse D.S ae ac t/\inverse D.S ae ac t<=aa+af/2/\
    |second D.S (dM.scaled σ w af aa) ae ac t| <=M/\
    |third D.S (dM.scaled σ w af aa) (dM.j3 σ w af aa) ae ac t| <=M:=by
 obtain ⟨C,hC,bm,_⟩:=cQ.g8
 let L:Real:=2*C/(w*af)
 let A:Real:=1/(|ae| *σ^2)
 let B:Real:=2*L/(ae^2*σ^5)
 have hL:0<=L:=by dsimp [L]; positivity
 have O:0<=A:=by dsimp [A]; positivity
 have hB:0<=B:=by dsimp [B]; positivity
 have J:=dM.k5 aI.le al hw ad af aa
 have o:∀x,dM.scaled σ w af aa x ≠ 0:=λ x=>(aI.trans_le (J x).1).ne'
 have cc:∀x, |dM.j3 σ w af aa x| <=L:=
  dM.C7 aI.le al hw ai hC.le bm aa
 refine ⟨A+B,add_nonneg O hB,Sb (dM.sK σ w af aa)
  (dM.IU σ w af aa) o ak ac,?_⟩
 intro t ht
 have hx:=(oI D.S ak ac (show aa-af/2<=aa+af/2 by linarith)).mpr ht
 exact ⟨lD D.derivS D.derivQ o ak ac t,
  jz D.derivS o ak ac t,
  C9 D.derivS (dM.Da σ w af aa) o ak ac t,
  hx.1,hx.2,
  ((lG (S:=D.S) aI ak J ac t).2).trans (le_add_of_nonneg_right hB),
  (SN (S:=D.S) aI ak hL (λ x=>(J x).1) cc ac t).trans
   (le_add_of_nonneg_left O)⟩
end aR.aF
noncomputable section
open Filter
open scoped BigOperators
namespace aR.Boxes
open aF
lemma O9 {D:Type*} [Fintype D] (a:D->Int) (x:D->Real):
  Rq a (λ k=>(x k:UnitAddCircle))=
   character (∑ k,(a k:Real)*x k):=by
 rw [Oz,character,aP.phase_eq,mul_comm Ro]
variable {n:Nat} {δ:Real} (P:ProjectionData n δ) (A:d7 P)
def wc (a:bT P.vectors A.j):
  ((Fin n ⊕ P.representatives)->Real)→ₗ[Real] Real:=
 FiniteField.dotForm (λ k=>(bD P.vectors A.j a k:Real))
lemma Ot (a:bT P.vectors A.j) (x:(Fin n ⊕ P.representatives)->Real):
  wc P A a x=∑ k,(bD P.vectors A.j a k:Real)*x k:=rfl
lemma Mj (a:bT P.vectors A.j):
  wc P A a (P.oM A.j)=dL P A a:=rfl
lemma Oo (x:(Fin n ⊕ P.representatives)->Real):
  ‖∑ a,cD P.vectors A.j A.c a*character (wc P A a x)‖<=1+δ:=by
 have h:=A.norm_bound (λ k=>(x k:UnitAddCircle))
 simpa only [pN,O9,Ot] using h
theorem Oa {H:Nat} (hH:0< H) (aw:0< δ) (a7:δ<=1/100)
  {σ:Real} (aI:0< σ) (al:σ<=1)
  (D:∀h:Fin H,Cell σ (δ/16) (bZ H δ) (cP h))
  (aK:Fin H->(Fin n ⊕ P.representatives)->Real)
  (ac:Fin H->bT P.vectors A.j->Real) (z:Fin H->bT P.vectors A.j->Int)
  (bi:∀h a,ac h a= -(∑ k,(bD P.vectors A.j a k:Real)*aK h k)+z h a)
  (an:24*σ*(H:Real)*(∑ a,‖cD P.vectors A.j A.c a‖)<=δ):
  ∀ᶠ N:Nat in atTop,∀k:Int,
   ‖(xG (N:Real):Complex)*(∑ h:Fin H,∑ a,
    jf (D h) (dL P A a) (ac h a) (cD P.vectors A.j A.c a) N k)‖<=1+3*δ:=by
 obtain ⟨t,_,hw,o,_⟩:=mJ hH aw (show δ<=1 by linarith)
 have he:=IQ cP D (wc P A)
  (cD P.vectors A.j A.c) aK (P.oM A.j) ac z
  aI al hw o t (λ a=>f7 P A aw.le a)
  (λ a=>(A.nW aw.le a7 a).2.2)
  (by linarith:0<=1+δ) (Oo P A) bi
  (N8 hH aw) aw
 filter_upwards [he] with N hN k
 have h:=hN k
 simp only [Mj,aaZ] at h
 exact h.trans (by linarith only [an])
end aR.Boxes
noncomputable section
open Set
open scoped BigOperators
namespace aR.Partition
lemma N7 {a b:Real} (aj:a< b)
  (h:Disjoint (Icc a b) (Icc (1-b) (1-a))):b< 1/2\/1/2< a:=by
 rcases oZ aj (by linarith) h with h | h
 ·
  exact Or.inl (by linarith)
 ·
  exact Or.inr (by linarith)
def vT {ι:Type*} (r:ι->ι) (b:ι->Real)
  (x:{i//b i< 1/2}× Bool):ι:=if x.2 then x.1.1 else r x.1.1
theorem w5 {ι:Type*} (r:ι->ι) (a b:ι->Real)
  (hr:V6 r) (ai:∀i,a i< b i)
  (hb:∀i,b (r i)=1-a i)
  (bG:∀i,Disjoint (Icc (a i) (b i)) (Icc (1-b i) (1-a i))):
  acz (vT r b):=by
 constructor
 ·
  rintro ⟨⟨i,hi⟩,s⟩ ⟨⟨j,hj⟩,t⟩ h
  cases s<;>cases t<;>simp only [vT,XD,ite_false,ite_true] at h
  ·
   have O:=hr.injective h
   subst j;rfl
  ·
   have o:b j=1-a i:=by rw [<-h,hb]
   exfalso;linarith [ai i]
  ·
   have o:b i=1-a j:=by rw [h,hb]
   exfalso;linarith [ai j]
  ·
   subst j;rfl
 ·
  intro i;rcases N7 (ai i) (bG i) with h | h
  ·
   exact ⟨(⟨i,h⟩,true),rfl⟩
  ·
   have J:b (r i)< 1/2:=by rw [hb]; linarith
   exact ⟨(⟨r i,J⟩,false),hr i⟩
theorem Lc {ι:Type*} [Fintype ι] (r:ι->ι) (a b w:ι->Real)
  (hr:V6 r) (ai:∀i,a i< b i)
  (hb:∀i,b (r i)=1-a i)
  (bG:∀i,Disjoint (Icc (a i) (b i)) (Icc (1-b i) (1-a i)))
  (hw:∀i,w (r i)=w i):
  (∑ i,w i)=2*∑ i:{i//b i< 1/2},w i.1:=by
 classical
 let e:=adp (vT r b) (w5 r a b hr ai hb bG)
 calc
  (∑ i,w i)=∑ x:{i//b i< 1/2}× Bool,w (vT r b x):=
   (e.sum_comp w).symm
  _=_:=by
   simp [Zo,vT,hw,XL,two_mul]
end aR.Partition
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ComplexConjugate Interval
namespace aR.Boxes
open aF aW
structure fG {n:Nat} {δ:Real} (P:ProjectionData n δ) (A:d7 P) where
 delta_pos:0< δ
 delta_small:δ<=1/100
 H:Nat
 H_pos:0< H
 cU:Real
 sigma_pos:0< cU
 sigma_le:cU<=1
 sigma_small:24*cU*(H:Real)*(∑ a,‖cD P.vectors A.j A.c a‖)<=δ
 aK:Fin H->(Fin n ⊕ P.representatives)->Real
 aa:Fin H->bT P.vectors A.j->Real
 lift:Fin H->bT P.vectors A.j->Int
 center_inside:∀h a,0< aa h a-P.bR A.j a/(2*(H:Real))/\
  aa h a+P.bR A.j a/(2*(H:Real))< 1
 disjoint:Pairwise (λ u v:Fin H × bT P.vectors A.j=>Disjoint
  (Icc (aa u.1 u.2-P.bR A.j u.2/(2*(H:Real)))
   (aa u.1 u.2+P.bR A.j u.2/(2*(H:Real))))
  (Icc (aa v.1 v.2-P.bR A.j v.2/(2*(H:Real)))
   (aa v.1 v.2+P.bR A.j v.2/(2*(H:Real)))))
 center_neg:∀h a,aa h (gX P.vectors A.j a)=1-aa h a
 center_lift:∀h a,aa h a=
  -(∑ k,(bD P.vectors A.j a k:Real)*aK h k)+lift h a
theorem R5 {n:Nat} {δ:Real} (aw:0< δ) (a7:δ<=1/100)
  (P:ProjectionData n δ) (A:d7 P)
  (a2:(∑ a:bT P.vectors A.j,P.bR A.j a)< 1)
  (cj:∃a b:bT P.vectors A.j,
   ¬∃r:Real,∀k,(bD P.vectors A.j a k:Real)=
    r*(bD P.vectors A.j b k:Real)):Nonempty (fG P A):=by
 obtain ⟨H,J,O,aa,z,t,bG,aS,bi⟩:=Pt P A aw.le a2 cj
 obtain ⟨σ,aI,al,o⟩:=Ph aw (show δ<=1 by linarith)
  (show 0<=(H:Real)*(∑ a,‖cD P.vectors A.j A.c a‖) by positivity)
 exact ⟨⟨aw,a7,H,J,σ,aI,al,by simpa only [mul_assoc] using o,
  O,aa,z,t,bG,aS,bi⟩⟩
namespace fG
variable {n:Nat} {δ:Real} {P:ProjectionData n δ} {A:d7 P} (S:fG P A)
def cells (h:Fin S.H):Cell S.cU (δ/16) (bZ S.H δ) (cP h):=
 cell S.sigma_pos S.sigma_le (by linarith [S.delta_pos]) (by linarith [S.delta_small])
  (bZ S.H δ) (cP h)
abbrev Index:=Fin S.H × bT P.vectors A.j
def reflected (u:S.Index):S.Index:=(u.1,gX P.vectors A.j u.2)
lemma wW:V6 S.reflected:=by
 intro u;exact aaK rfl (jP P.vectors A.j u.2)
lemma Rg (u:S.Index):S.reflected u ≠ u:=by
 intro h
 have t:=congrArg acU h
 have o:=jC P A u.2
 rw [show gX P.vectors A.j u.2=u.2 from t] at o
 exact f7 P A S.delta_pos.le u.2 (by linarith only [o])
def left (u:S.Index):Real:=d9 (S.cells u.1).S (dL P A u.2) (S.aa u.1 u.2)
 (cP u.1-bZ S.H δ/2) (cP u.1+bZ S.H δ/2)
def right (u:S.Index):Real:=dO (S.cells u.1).S (dL P A u.2) (S.aa u.1 u.2)
 (cP u.1-bZ S.H δ/2) (cP u.1+bZ S.H δ/2)
def oN (u:S.Index):Real->Real:=
 phase (S.cells u.1).S (S.cells u.1).Q (dL P A u.2) (S.aa u.1 u.2)
def cZ (u:S.Index):Real->Real:=
 inverse (S.cells u.1).S (dL P A u.2) (S.aa u.1 u.2)
def z6 (u:S.Index):Real->Real:=
 second (S.cells u.1).S (dM.scaled S.cU (δ/16) (bZ S.H δ) (cP u.1))
  (dL P A u.2) (S.aa u.1 u.2)
def v8 (u:S.Index):Real->Real:=
 third (S.cells u.1).S (dM.scaled S.cU (δ/16) (bZ S.H δ) (cP u.1))
  (dM.j3 S.cU (δ/16) (bZ S.H δ) (cP u.1))
  (dL P A u.2) (S.aa u.1 u.2)
def amplitude (u:S.Index):Complex:=dG (cD P.vectors A.j A.c u.2) (dL P A u.2)
def wave (N:Nat) (u:S.Index) (t:Real):Complex:=S.amplitude u*character ((N:Real)*S.oN u t)
lemma mO (u:S.Index):S.left u< S.right u:=by
 have J:=(mJ S.H_pos S.delta_pos (show δ<=1 by linarith [S.delta_small])).1
 have t:=(S.cells u.1).S.strictMono (show
  cP u.1-bZ S.H δ/2< cP u.1+bZ S.H δ/2 by linarith)
 have o:=mul_pos (abs_pos.mpr (f7 P A S.delta_pos.le u.2)) (sub_pos.mpr t)
 rw [<-Qc _ _ _ (show cP u.1-bZ S.H δ/2<=
  cP u.1+bZ S.H δ/2 by linarith)] at o
 exact sub_pos.mp o
lemma contained (u:S.Index):Icc (S.left u) (S.right u)⊆
  Icc (S.aa u.1 u.2-P.bR A.j u.2/(2*(S.H:Real)))
   (S.aa u.1 u.2+P.bR A.j u.2/(2*(S.H:Real))):=by
 intro t J
 have h:=Ky S.H_pos S.delta_pos (show δ<=1 by linarith [S.delta_small])
  (f7 P A S.delta_pos.le u.2) u.1 (S.cells u.1) (S.aa u.1 u.2) J
 have o:=abs_lt.mp h
 change -(P.bR A.j u.2/(2*(S.H:Real)))< t-S.aa u.1 u.2/\
  t-S.aa u.1 u.2< P.bR A.j u.2/(2*(S.H:Real)) at o
 constructor<;>linarith
lemma inside (u:S.Index):0< S.left u/\S.right u< 1:=by
 have J:=S.contained u ⟨le_rfl,(S.mO u).le⟩
 have t:=S.contained u ⟨(S.mO u).le,le_rfl⟩
 have o:=S.center_inside u.1 u.2
 exact ⟨o.1.trans_le J.1,t.2.trans_lt o.2⟩
lemma qW:Pairwise (λ u v:S.Index=>
  Disjoint (Icc (S.left u) (S.right u)) (Icc (S.left v) (S.right v))):=by
 intro u v huv;exact (S.disjoint huv).mono (S.contained u) (S.contained v)
lemma s6 (u:S.Index):S.left (S.reflected u)=1-S.right u:=by
 change d9 _ (dL P A (gX P.vectors A.j u.2)) (S.aa u.1 (gX P.vectors A.j u.2)) _ _=_;rw [jC,S.center_neg,d9,oH,oH,min_sub_sub_left];rfl
lemma kL (u:S.Index):S.right (S.reflected u)=1-S.left u:=by
 change dO _ (dL P A (gX P.vectors A.j u.2)) (S.aa u.1 (gX P.vectors A.j u.2)) _ _=_;rw [jC,S.center_neg,dO,oH,oH,max_sub_sub_left];rfl
lemma U7 (N:Nat) (u:S.Index) (t:Real):
  S.wave N (S.reflected u) (1-t)=conj (S.wave N u t):=by
 change dG (cD P.vectors A.j A.c (gX P.vectors A.j u.2))
  (dL P A (gX P.vectors A.j u.2))*character ((N:Real)*
   phase _ _ (dL P A (gX P.vectors A.j u.2)) (S.aa u.1 (gX P.vectors A.j u.2)) (1-t))=_
 rw [uL P.vectors A.j A.c A.coherent,jC,S.center_neg];exact Qw _ _ (f7 P A S.delta_pos.le u.2) _ _ _ _ _
lemma amplitude_bounds (u:S.Index):1<=‖S.amplitude u‖/\‖S.amplitude u‖<=1+4*δ:=by
 rw [amplitude,B6]
 exact ⟨(A.nW S.delta_pos.le S.delta_small u.2).1,
  (A.nW S.delta_pos.le S.delta_small u.2).2.1⟩
lemma wave_bounds (N:Nat) (u:S.Index) (t:Real):
  1<=‖S.wave N u t‖/\‖S.wave N u t‖<=1+4*δ:=by
 simpa only [wave,norm_mul,norm_character,mul_one] using S.amplitude_bounds u
theorem WI (bp:1-6*δ<=∑ a:bT P.vectors A.j,P.bR A.j a):
  1-7*δ<=∑ u:S.Index,(S.right u-S.left u):=by
 have o:=QG S.H_pos S.delta_pos (show δ<=1 by linarith [S.delta_small])
  S.sigma_pos S.sigma_le S.cells (dL P A) S.aa
 have he:(∑ h:Fin S.H,∑ a,(dO (S.cells h).S (dL P A a) (S.aa h a)
   (cP h-bZ S.H δ/2) (cP h+bZ S.H δ/2)-
  d9 (S.cells h).S (dL P A a) (S.aa h a)
   (cP h-bZ S.H δ/2) (cP h+bZ S.H δ/2)))=
   ∑ u:S.Index,(S.right u-S.left u):=by rw [Zo]; rfl
 rw [he] at o
 have hw:=mul_le_mul_of_nonneg_left bp (show 0<=1-δ by linarith [S.delta_small])
 have t:1-7*δ<=(1-δ)*(1-6*δ):=by nlinarith [sq_nonneg δ]
 exact t.trans (hw.trans o)
theorem Xn (bp:1-6*δ<=∑ a:bT P.vectors A.j,P.bR A.j a):
  (1-7*δ)/2<=∑ u:{u:S.Index//S.right u< 1/2},(S.right u.val-S.left u.val):=by
 have t (u:S.Index):Disjoint (Icc (S.left u) (S.right u)) (Icc (1-S.right u) (1-S.left u)):=by
  have h:=S.qW (Ne.symm (S.Rg u))
  simpa only [S.s6,S.kL] using h
 have o:=Partition.Lc S.reflected S.left S.right
  (λ u=>S.right u-S.left u) S.wW S.mO S.kL t
  (λ u=>by rw [S.s6,S.kL]; ring)
 have h:=S.WI bp
 rw [o] at h;linarith only [h]
theorem Pw:∀ᶠ N:Nat in atTop,∀k:Int,
  ‖(xG (N:Real):Complex)*(∑ h:Fin S.H,∑ a,
   jf (S.cells h) (dL P A a) (S.aa h a)
    (cD P.vectors A.j A.c a) N k)‖<=1+3*δ:=
 Oa P A S.H_pos S.delta_pos S.delta_small S.sigma_pos S.sigma_le
  S.cells S.aK S.aa S.lift S.center_lift S.sigma_small
def lowerBound:Real:=δ/(4*(S.H:Real))
lemma Vf:0< S.lowerBound:=by
 dsimp [lowerBound]
 exact div_pos S.delta_pos (mul_pos (by norm_num) (by exact_mod_cast S.H_pos))
lemma mL:S.lowerBound<=1/8:=by
 have o:(1:Real)<=S.H:=by exact_mod_cast S.H_pos
 dsimp [lowerBound]
 apply (div_le_iff₀ (by positivity:0< 4*(S.H:Real))).mpr
 linarith [S.delta_small]
lemma continuous_derivative (u:S.Index):Continuous (S.cZ u):=
 iJ _ _ _
lemma continuous_phase (u:S.Index):Continuous (S.oN u):=by
 have o:Continuous (S.cells u.1).Q:=continuous_iff_continuousAt.mpr
  (λ t=>((S.cells u.1).derivQ t).continuousAt)
 exact ((continuous_id.sub continuous_const).mul (S.continuous_derivative u)).add
  (continuous_const.mul (o.comp (S.continuous_derivative u)))
lemma continuous_wave (N:Nat) (u:S.Index):Continuous (S.wave N u):=by
 unfold wave character
 simp_rw [aP.phase_eq]
 exact continuous_const.mul (Complex.continuous_exp.comp
  (continuous_const.mul (Complex.continuous_ofReal.comp
   (continuous_const.mul (continuous_const.mul (S.continuous_phase u))))))
theorem regularity:∃M:Real,0<=M/\∀u:S.Index,
  Continuous (S.v8 u)/\∀t∈Icc (S.left u) (S.right u),
   HasDerivAt (S.oN u) (S.cZ u t) t/\
   HasDerivAt (S.cZ u) (S.z6 u t) t/\
   HasDerivAt (S.z6 u) (S.v8 u t) t/\
   S.lowerBound<=S.cZ u t/\S.cZ u t<=1-S.lowerBound/\
   |S.z6 u t| <=M/\ |S.v8 u t| <=M/\‖S.amplitude u‖<=M:=by
 classical
 obtain ⟨ai,_,hw,ad,_⟩:=mJ S.H_pos S.delta_pos (show δ<=1 by linarith [S.delta_small])
 have hs (u:S.Index):=Uw (S.cells u.1) S.sigma_pos S.sigma_le hw ad ai
  (f7 P A S.delta_pos.le u.2) (S.aa u.1 u.2)
 choose C hC fw aU using hs
 let M:=2+∑ u,C u
 have a2:0<=∑ u,C u:=aaf (λ u _=>hC u)
 refine ⟨M,by dsimp [M]; positivity,?_⟩
 intro u;refine ⟨fw u,?_⟩;intro t ht;obtain ⟨b3,hP,o,cC,dU,az,au⟩:=aU u t ht
 have J:=RU S.H_pos S.delta_pos u.1
 have O:C u<=∑ v,C v:=Yz (λ v _=>hC v) (Kq u)
 refine ⟨b3,hP,o,J.1.trans cC,dU.trans J.2,?_,?_,?_⟩
 ·
  exact az.trans (by dsimp [M]; linarith only [O])
 ·
  exact au.trans (by dsimp [M]; linarith only [O])
 ·
  have h:=(S.amplitude_bounds u).2
  dsimp [M];linarith [S.delta_small]
lemma integral_eq (N:Nat) (k:Int) (u:S.Index):
  (∫ t in (S.left u)..(S.right u),S.wave N u t*character (-(k:Real)*t))=
   jf (S.cells u.1) (dL P A u.2) (S.aa u.1 u.2)
    (cD P.vectors A.j A.c u.2) N k:=by
 apply Km;intro t _;change (S.amplitude u*character ((N:Real)*S.oN u t))*character (-(k:Real)*t)=_;rw [mul_assoc,<-character_add];congr 2;dsimp [oN];ring
theorem N9:∀ᶠ N:Nat in atTop,∀k:Int,
  ‖(xG (N:Real):Complex)*(∑ u:S.Index,
   ∫ t in (S.left u)..(S.right u),S.wave N u t*character (-(k:Real)*t))‖<=1+3*δ:=by
 filter_upwards [S.Pw] with N hN k
 simpa only [S.integral_eq,Zo] using hN k
end fG
end aR.Boxes
noncomputable section
open Set
open scoped BigOperators
namespace aR.Gaps
def vY {n:Nat} (w:Fin n->Real) (i:Fin n):Real:=
 ∑ j∈Finset.univ.filter (λ j=>j< i),w j
lemma Wd {n:Nat} {w:Fin n->Real} (hw:∀i,0<=w i) (i:Fin n):
  0<=vY w i:=aaf (λ j _=>hw j)
lemma Nw {n:Nat} {w:Fin n->Real} (hw:∀i,0<=w i) (i:Fin n):
  vY w i+w i<=∑ j,w j:=by
 classical
 let A:=Finset.univ.filter (λ j:Fin n=>j< i)
 have hi:i∉A:=by simp [A]
 have h:=aa0 (f:=w)
  (Finset.subset_univ (insert i A)) (λ j _ _=>hw j)
 rw [aaS hi] at h;simpa only [A,vY,add_comm] using h
lemma Lq {n:Nat} {w:Fin n->Real} (hw:∀i,0<=w i)
  {i j:Fin n} (aM:i< j):vY w i+w i<=vY w j:=by
 classical
 let A:=Finset.univ.filter (λ k:Fin n=>k< i)
 let B:=Finset.univ.filter (λ k:Fin n=>k< j)
 have hi:i∉A:=by simp [A]
 have t:insert i A ⊆ B:=by
  intro k o;rcases Finset.mem_insert.mp o with rfl | o
  ·
   exact Finset.mem_filter.mpr ⟨Kq _,aM⟩
  ·
   exact Finset.mem_filter.mpr ⟨Kq _,(Finset.mem_filter.mp o).2.trans aM⟩
 have h:=aa0 (f:=w) t (λ k _ _=>hw k)
 rw [aaS hi] at h;simpa only [A,B,vY,add_comm] using h
theorem zU {n:Nat} (hn:0< n) (bu xleft xright:Fin n->Real)
  (gh:∀i,0< bu i):
  ∃P R:Fin n->Real,∃ρ:Real,0< ρ/\
   (∀i,1/4< P i/\R i< 3/4/\
    R i-P i=bu i/(4*(∑ j,bu j))/\P i ≠ xleft i/\R i ≠ xright i)/\
   Pairwise (λ i j=>Disjoint (Icc (P i-ρ) (R i+ρ)) (Icc (P j-ρ) (R j+ρ))):=by
 classical
 have eT:(0:Real)< n:=by exact_mod_cast hn
 have ak:(1:Real)<=n:=by exact_mod_cast hn
 have hL:0< ∑ j,bu j:=Finset.sum_pos (λ i _=>gh i)
  ⟨⟨0,hn⟩,Kq _⟩
 let w:Fin n->Real:=λ i=>bu i/(4*(∑ j,bu j))
 have hw (i:Fin n):0< w i:=div_pos (gh i) (by positivity)
 have a2:∑ i,w i=1/4:=by
  dsimp [w];rw [<-ab5];field_simp
 let s:Real:=1/(8*(n:Real))
 have hs:0< s:=by dsimp [s]; positivity
 have fU:s<=1/8:=by
  dsimp [s]
  apply (div_le_iff₀ (by positivity:0< 8*(n:Real))).mpr
  linarith
 have ad:(n:Real)*s=1/8:=by dsimp [s]; field_simp
 let p:Fin n->Real:=λ i=>1/4+vY w i+((i.val:Real)+1)*s
 let F:Finset Real:=(Finset.univ.image (λ i=>xleft i-p i))∪
  (Finset.univ.image (λ i=>xright i-(p i+w i)))
 obtain ⟨t,ht,O⟩:=((Ioo_infinite (half_pos hs)).sdiff F.finite_toSet).nonempty
 let P:=λ i=>p i+t
 let R:=λ i=>p i+t+w i
 let ρ:=s/4
 have J:0< ρ:=by dsimp [ρ]; positivity
 refine ⟨P,R,ρ,J,?_,?_⟩
 ·
  intro i
  have eG:=Wd (λ j=>(hw j).le) i
  have o:=Nw (λ j=>(hw j).le) i
  rw [a2] at o
  have hi:(i.val:Real)+1<=n:=by exact_mod_cast aac i.isLt
  have be:((i.val:Real)+1)*s<=1/8:=by
   simpa only [ad] using mul_le_mul_of_nonneg_right hi hs.le
  have aa:0<=((i.val:Real)+1)*s:=by positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  ·
   dsimp [P,p];linarith [ht.1]
  ·
   dsimp [R,p];linarith [ht.2]
  ·
   dsimp [P,R,w];ring
  ·
   intro he;apply O;apply Finset.mem_coe.mpr;apply aaN;apply Finset.mem_image.mpr;refine ⟨i,Kq _,?_⟩;dsimp [P] at he;linarith only [he]
  ·
   intro he;apply O;apply Finset.mem_coe.mpr;apply aak;apply Finset.mem_image.mpr;refine ⟨i,Kq _,?_⟩;dsimp [R] at he;linarith only [he]
 ·
  have bg {i j:Fin n} (aM:i< j):R i+ρ< P j-ρ:=by
   have eG:=Lq (λ k=>(hw k).le) aM
   have hi:(i.val:Real)+1<=j.val:=by exact_mod_cast aac aM
   have hm:=mul_le_mul_of_nonneg_right hi hs.le
   dsimp [P,R,p,ρ];nlinarith only [eG,hm,hs]
  intro i j aM;apply Set.disjoint_left.mpr;intro x hx hy;rcases lt_or_gt_of_ne aM with h | h
  ·
   linarith [bg h,hx.2,hy.1]
  ·
   linarith [bg h,hy.2,hx.1]
end aR.Gaps
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.Gaps
theorem QV {n:Nat} (hn:0< n) (a b x0 x1:Fin n->Real)
  (aj:∀i,a i< b i) {ε:Real} (de:0< ε):
  ∃(P R:Fin n->Real) (D:∀i,Gap (a i) (b i) (x0 i) (x1 i) (P i) (R i)),
   (∀i,1/4< P i/\P i< R i/\R i< 3/4)/\
   ∀ᶠ N:Nat in atTop,∀z0 z1:Fin n->Complex,
    (∀i,‖z0 i‖∈Icc 1 2)->(∀i,‖z1 i‖∈Icc 1 2)->∀k:Real,
    ‖(xG (N:Real):Complex)*∑ i,∫ t in (a i)..(b i),(D i).wave N (z0 i) (z1 i) t*
     aF.character (-k*t)‖<=200*xG (∑ i:Fin n,(b i-a i))+2*ε:=by
 classical
 let L:=∑ i:Fin n,(b i-a i)
 have O:0< L:=Finset.sum_pos (λ i _=>sub_pos.mpr (aj i))
  ⟨⟨0,hn⟩,Kq _⟩
 have eT:(0:Real)< n:=by exact_mod_cast hn
 let J:=ε/(200*(n:Real))
 have a8:0< J:=by dsimp [J]; positivity
 obtain ⟨P,R,ρ,cq,o,bg⟩:=zU hn (λ i=>b i-a i) x0 x1
  (λ i=>sub_pos.mpr (aj i))
 choose D di dg aH using λ i=>X4 (aj i) O (o i).2.2.1
  (o i).2.2.2.1 (o i).2.2.2.2 a8
 refine ⟨P,R,D,?_,?_⟩
 ·
  intro i
  have hw:0< R i-P i:=by
   rw [(o i).2.2.1]
   exact div_pos (sub_pos.mpr (aj i)) (mul_pos (by norm_num) O)
  exact ⟨(o i).1,sub_pos.mp hw,(o i).2.1⟩
 ·
  have ht:Tendsto (λ N:Nat=>xG (N:Real)) atTop atTop:=
   Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (100*(n:Real)/(ρ*ε)),eventually_ge_atTop (1:Nat)] with N dI hN
  intro z0 z1 gK g0 k
  have gs:(0:Real)< N:=by exact_mod_cast (lt_of_lt_of_le XG hN)
  have hs:0< xG (N:Real):=Real.sqrt_pos.mpr gs
  have fc:100*(n:Real)/(ρ*xG (N:Real))<=ε:=by
   apply (div_le_iff₀ (mul_pos cq hs)).mpr
   have h:=(div_le_iff₀ (mul_pos cq de)).mp dI
   nlinarith only [h]
  have hb:200*(n:Real)*J=ε:=by dsimp [J]; field_simp
  have h:=RW a b x0 x1 P R D z0 z1 O cq gs
   (λ i=>(o i).2.2.2.1) (λ i=>(o i).2.2.2.2)
   gK g0 di dg aH bg (k:=k)
  simp only [aaZ,hb] at h
  exact h.trans (by dsimp [L] at O ⊢; linarith only [fc])
end aR.Gaps
noncomputable section
open Set Filter
open scoped BigOperators
namespace aR.Boxes
open aF
namespace fG
variable {n:Nat} {δ:Real} {P:ProjectionData n δ} {A:d7 P} (S:fG P A)
abbrev oP:={u:S.Index//S.right u< 1/2}
structure Layout where
 order:Fin (y9 S.oP)≃ S.oP
 separated:∀i j,i< j->S.right (order i).val< S.left (order j).val
theorem Wj:Nonempty S.Layout:=by
 classical
 obtain ⟨e,_,he⟩:=Partition.EZ
  (λ u:S.oP=>S.left u.val) (λ u:S.oP=>S.right u.val)
  (λ u=>S.mO u.val) (λ _ _ h=>S.qW (Subtype.val_injective.ne h))
 exact ⟨⟨e,he⟩⟩
namespace Layout
variable {S} (T:S.Layout)
abbrev count (_T:S.Layout):=y9 S.oP
def index (i:Fin T.count):S.Index:=(T.order i).val
def left (i:Fin T.count):Real:=S.left (T.index i)
def right (i:Fin T.count):Real:=S.right (T.index i)
lemma positive (i:Fin T.count):T.left i< T.right i:=S.mO _
lemma inside (i:Fin T.count):0< T.left i/\T.right i< 1/2:=
 ⟨(S.inside _).1,(T.order i).property⟩
def gapLeft:Fin (T.count+1)->Real:=Partition.gapLeft 0 T.right
def gapRight:Fin (T.count+1)->Real:=Partition.gapRight (1/2) T.left
lemma gaps_positive (j:Fin (T.count+1)):T.gapLeft j< T.gapRight j:=
 Partition.gaps_positive (by norm_num:(0:Real)< 1/2) T.left T.right
  (λ i=>(T.inside i).1) (λ i=>(T.inside i).2) T.separated j
lemma cover {t:Real} (ht:t∈Icc 0 (1/2)):
  (∃i,t∈Icc (T.left i) (T.right i))\/∃j,t∈Icc (T.gapLeft j) (T.gapRight j):=
 Partition.SY (by norm_num:(0:Real)< 1/2) T.left T.right
  (λ i=>(T.inside i).1) T.positive (λ i=>(T.inside i).2) T.separated ht
lemma Yk (bp:1-6*δ<=∑ a:bT P.vectors A.j,P.bR A.j a):
  ∑ j,(T.gapRight j-T.gapLeft j)<=7*δ/2:=by
 have he:(∑ i:Fin T.count,(T.right i-T.left i))=
   ∑ u:S.oP,(S.right u.val-S.left u.val):=
  T.order.sum_comp (λ u=>S.right u.val-S.left u.val)
 have h:=S.Xn bp
 rw [<-he] at h
 have o:=Partition.Rr (0:Real) (1/2) T.left T.right
 change (∑ j,(T.gapRight j-T.gapLeft j))=_ at o;linarith only [o,h]
def Gh:Fin (T.count+1)->Real:=
 abm (1/8) (λ i=>S.cZ (T.index i) (T.right i))
def q5:Fin (T.count+1)->Real:=
 aap (1/8) (λ i=>S.cZ (T.index i) (T.left i))
def fF (N:Nat):Fin (T.count+1)->Complex:=
 abm 1 (λ i=>S.wave N (T.index i) (T.right i))
def dW (N:Nat):Fin (T.count+1)->Complex:=
 aap 1 (λ i=>S.wave N (T.index i) (T.left i))
lemma Vi (i:Fin T.count):T.Gh i.succ=
  S.cZ (T.index i) (T.right i):=rfl
lemma yZ (i:Fin T.count):T.q5 i.castSucc=
  S.cZ (T.index i) (T.left i):=by simp only [q5,Fin.lastCases_castSucc]
lemma Vh (N:Nat) (i:Fin T.count):T.fF N i.succ=
  S.wave N (T.index i) (T.right i):=rfl
lemma yW (N:Nat) (i:Fin T.count):T.dW N i.castSucc=
  S.wave N (T.index i) (T.left i):=by simp only [dW,Fin.lastCases_castSucc]
lemma Ra (j:Fin (T.count+1)):
  T.Gh j∈Icc S.lowerBound (1-S.lowerBound)/\
  T.q5 j∈Icc S.lowerBound (1-S.lowerBound):=by
 obtain ⟨M,hM,o⟩:=S.regularity
 have O (i:Fin T.count):S.cZ (T.index i) (T.left i)∈Icc S.lowerBound (1-S.lowerBound):=by
  have h:=(o (T.index i)).2 (T.left i) ⟨le_rfl,(T.positive i).le⟩
  exact ⟨h.2.2.2.1,h.2.2.2.2.1⟩
 have J (i:Fin T.count):S.cZ (T.index i) (T.right i)∈Icc S.lowerBound (1-S.lowerBound):=by
  have h:=(o (T.index i)).2 (T.right i) ⟨(T.positive i).le,le_rfl⟩
  exact ⟨h.2.2.2.1,h.2.2.2.2.1⟩
 have t:(1/8:Real)∈Icc S.lowerBound (1-S.lowerBound):=
  ⟨S.mL,by linarith [S.mL]⟩
 constructor
 ·
  exact abm t J j
 ·
  refine aap ?_ (λ i=>?_) j
  ·
   simpa only [q5,Fin.lastCases_last] using t
  ·
   simpa only [T.yZ] using O i
lemma D7 (N:Nat) (j:Fin (T.count+1)):
  ‖T.fF N j‖∈Icc 1 (1+4*δ)/\‖T.dW N j‖∈Icc 1 (1+4*δ):=by
 have o:‖(1:Complex)‖∈Icc 1 (1+4*δ):=by
  simp only [norm_one,mem_Icc]
  constructor<;>linarith [S.delta_pos]
 constructor
 ·
  exact abm o (λ i=>S.wave_bounds N (T.index i) (T.right i)) j
 ·
  refine aap ?_ (λ i=>?_) j
  ·
   simpa only [dW,Fin.lastCases_last] using o
  ·
   simpa only [T.yW,mem_Icc] using S.wave_bounds N (T.index i) (T.left i)
lemma Jh (N:Nat) (j:Fin (T.count+1)):
  ‖T.fF N j‖∈Icc 1 2/\‖T.dW N j‖∈Icc 1 2:=by
 obtain ⟨t,o⟩:=T.D7 N j
 exact ⟨⟨t.1,t.2.trans (by linarith [S.delta_small])⟩,
  ⟨o.1,o.2.trans (by linarith [S.delta_small])⟩⟩
end Layout
end fG
end aR.Boxes
noncomputable section
open Set
namespace aR.Partition
lemma MU {n:Nat} (H:Real) (a:Fin n->Real) (j:Fin (n+1))
  (hj:j.val< n):gapRight H a j=a ⟨j.val,hj⟩:=by
 have he:(⟨j.val,hj⟩:Fin n).castSucc=j:=abl rfl
 exact (congrArg (gapRight H a) he).symm.trans (eW H a ⟨j.val,hj⟩)
lemma MW {n:Nat} (L:Real) (b:Fin n->Real) (j:Fin (n+1))
  (hj:0< j.val):gapLeft L b j=b ⟨j.val-1,by omega⟩:=by
 have he:(⟨j.val-1,by omega⟩:Fin n).succ=j:=abl (by
  change j.val-1+1=j.val
  omega)
 exact (congrArg (gapLeft L b) he).symm.trans (Je L b ⟨j.val-1,by omega⟩)
lemma B8 {n:Nat} (L H:Real) (a b:Fin n->Real)
  (ai:∀i,a i< b i) (hb:Monotone b) {i j:Fin (n+1)} (aM:i< j):
  gapRight H a i< gapLeft L b j:=by
 have hi:i.val< n:=by have:=j.isLt; change i.val< j.val at aM; omega
 have hj:0< j.val:=by change i.val< j.val at aM; omega
 rw [MU H a i hi,MW L b j hj];apply (ai _).trans_le (hb ?_);change i.val<=j.val-1;change i.val< j.val at aM;omega
lemma nI {n:Nat} (L H:Real) (a b:Fin n->Real)
  (ha:StrictMono a) (hb:StrictMono b) (i:Fin n) (j:Fin (n+1)) {x:Real}
  (hx:x∈Icc (a i) (b i))
  (hy:x∈Icc (gapLeft L b j) (gapRight H a j)):
  (j=i.castSucc/\x=a i)\/(j=i.succ/\x=b i):=by
 by_cases el:j.val<=i.val
 ·
  have t:j.val< n:=el.trans_lt i.isLt
  rw [MU H a j t] at hy
  have o:a ⟨j.val,t⟩<=a i:=ha.monotone el
  have O:x=a i:=le_antisymm (hy.2.trans o) hx.1
  have he:(⟨j.val,t⟩:Fin n)=i:=ha.injective (le_antisymm o (hx.1.trans hy.2))
  have iI:j.val=i.val:=congrArg (λ q:Fin n=>q.val) he
  exact Or.inl ⟨abl iI,O⟩
 ·
  have hj:0< j.val:=by omega
  rw [MW L b j hj] at hy
  let k:Fin n:=⟨j.val-1,by omega⟩
  have J:i<=k:=by change i.val<=j.val-1; omega
  have o:b i<=b k:=hb.monotone J
  have O:x=b i:=le_antisymm hx.2 (o.trans hy.1)
  have he:k=i:=hb.injective (le_antisymm (hy.1.trans hx.2) o)
  right;refine ⟨abl ?_,O⟩
  have fg:=congrArg Fin.val he
  dsimp [k] at fg;change j.val=i.val+1;omega
theorem Ox {n:Nat} {Y:Type*} [TopologicalSpace Y] {L H:Real}
  (d2:L< H) (a b:Fin n->Real)
  (ha:∀i,L< a i) (ai:∀i,a i< b i) (hb:∀i,b i< H)
  (hs:∀i j,i< j->b i< a j)
  (f:Fin n->Real->Y) (g:Fin (n+1)->Real->Y)
  (hf:∀i,ContinuousOn (f i) (Icc (a i) (b i)))
  (hg:∀j,ContinuousOn (g j) (Icc (gapLeft L b j) (gapRight H a j)))
  (a1:∀i,g i.castSucc (a i)=f i (a i))
  (aG:∀i,g i.succ (b i)=f i (b i)):
  ∃F:Real->Y,ContinuousOn F (Icc L H)/\
   (∀i,EqOn F (f i) (Icc (a i) (b i)))/\
   (∀j,EqOn F (g j) (Icc (gapLeft L b j) (gapRight H a j)))/\
   F L=g 0 L/\F H=g (Yq n) H:=by
 have ig:StrictMono a:=λ i j o=>(ai i).trans (hs i j o)
 have fQ:StrictMono b:=λ i j o=>(hs i j o).trans (ai j)
 let A:Fin n ⊕ Fin (n+1)->Real:=ZG a (gapLeft L b)
 let B:Fin n ⊕ Fin (n+1)->Real:=ZG b (gapRight H a)
 let V:(Fin n ⊕ Fin (n+1))->Real->Y:=ZG f g
 have hc:∀i,ContinuousOn (V i) (Icc (A i) (B i)):=by
  intro i
  cases i with
  | inl i=>exact hf i
  | inr j=>exact hg j
 have O:∀x∈Icc L H,∃i,x∈Icc (A i) (B i):=by
  intro x t;rcases SY d2 a b ha ai hb hs t with h | h
  ·
   obtain ⟨i,hi⟩:=h;exact ⟨Sum.inl i,hi⟩
  ·
   obtain ⟨j,hj⟩:=h;exact ⟨Sum.inr j,hj⟩
 have he:∀i j x,x∈Icc (A i) (B i)->x∈Icc (A j) (B j)->V i x=V j x:=by
  intro i j x t J
  cases i with
  | inl i=>
   cases j with
   | inl j=>
    by_cases o:i=j
    ·
     subst j;rfl
    ·
     rcases lt_or_gt_of_ne o with o | el
     ·
      have h:=hs i j o
      exact aaz ((not_le_of_gt h) (J.1.trans t.2))
     ·
      have h:=hs j i el
      exact aaz ((not_le_of_gt h) (t.1.trans J.2))
   | inr j=>
    rcases nI L H a b ig fQ i j t J with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    ·
     exact (a1 i).symm
    ·
     exact (aG i).symm
  | inr i=>
   cases j with
   | inl j=>
    rcases nI L H a b ig fQ j i J t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    ·
     exact a1 j
    ·
     exact aG j
   | inr j=>
    by_cases o:i=j
    ·
     subst j;rfl
    ·
     rcases lt_or_gt_of_ne o with o | el
     ·
      have h:=B8 L H a b ai fQ.monotone o
      exact aaz ((not_le_of_gt h) (J.1.trans t.2))
     ·
      have h:=B8 L H a b ai fQ.monotone el
      exact aaz ((not_le_of_gt h) (t.1.trans J.2))
 obtain ⟨F,hF,gb⟩:=lV d2.le A B V hc O he
 refine ⟨F,hF,(λ i=>gb (Sum.inl i)),(λ j=>gb (Sum.inr j)),?_,?_⟩
 ·
  apply gb (Sum.inr 0)
  have h:=gaps_positive d2 a b ha hb hs 0
  change L∈Icc L (gapRight H a 0)
  exact ⟨le_rfl,by simpa only [z8] using h.le⟩
 ·
  apply gb (Sum.inr (Yq n))
  have h:=gaps_positive d2 a b ha hb hs (Yq n)
  change H∈Icc (gapLeft L b (Yq n)) (gapRight H a (Yq n));rw [i9]
  exact ⟨by simpa only [i9] using h.le,le_rfl⟩
end aR.Partition
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Interval
namespace aR.Boxes.fG.Layout
variable {n:Nat} {δ:Real} {P:ProjectionData n δ} {A:d7 P}
  {S:fG P A} (T:S.Layout)
structure l5 where
 lo:Fin (T.count+1)->Real
 hi:Fin (T.count+1)->Real
 gap:∀j,Gaps.Gap (T.gapLeft j) (T.gapRight j) (T.Gh j) (T.q5 j) (lo j) (hi j)
 range:∀j,1/4< lo j/\lo j< hi j/\hi j< 3/4
 fourier:∀ᶠ N:Nat in atTop,∀k:Real,
  ‖(xG (N:Real):Complex)*∑ j,∫ t in (T.gapLeft j)..(T.gapRight j),
   (gap j).wave N (T.fF N j) (T.dW N j) t*aF.character (-k*t)‖<=
   200*xG (∑ j:Fin (T.count+1),(T.gapRight j-T.gapLeft j))+2*δ
theorem Vt:Nonempty T.l5:=by
 obtain ⟨t,hi,D,o,hf⟩:=Gaps.QV (acH T.count)
  T.gapLeft T.gapRight T.Gh T.q5 T.gaps_positive S.delta_pos
 refine ⟨⟨t,hi,D,o,?_⟩⟩
 filter_upwards [hf] with N hN k
 exact hN (T.fF N) (T.dW N) (λ j=>(T.Jh N j).1)
  (λ j=>(T.Jh N j).2) k
namespace l5
variable {T} (G:T.l5)
abbrev Index (_G:T.l5):=Fin T.count ⊕ (Fin (T.count+1)× Fin 3)
def left:G.Index->Real:=ZG T.left (λ u=>(G.gap u.1).left u.2)
def right:G.Index->Real:=ZG T.right (λ u=>(G.gap u.1).right u.2)
def phase:G.Index->Real->Real:=ZG (λ i=>S.oN (T.index i)) (λ u=>(G.gap u.1).phase u.2)
def derivative:G.Index->Real->Real:=ZG (λ i=>S.cZ (T.index i)) (λ u=>(G.gap u.1).dV)
def first:G.Index->Real->Real:=ZG (λ i=>S.z6 (T.index i)) (λ u _=>(G.gap u.1).curvature u.2)
def second:G.Index->Real->Real:=ZG (λ i=>S.v8 (T.index i)) (λ _ _=>0)
def amp (N:Nat):G.Index->Real->Complex:=ZG (λ i _=>S.amplitude (T.index i))
 (λ u=>(G.gap u.1).amp N (T.fF N u.1) (T.dW N u.1))
def ampFirst (N:Nat):G.Index->Real->Complex:=ZG (λ _ _=>0)
 (λ u=>(G.gap u.1).ampFirst N (T.fF N u.1) (T.dW N u.1))
def ampSecond (N:Nat):G.Index->Real->Complex:=ZG (λ _ _=>0)
 (λ u=>(G.gap u.1).ampSecond N (T.fF N u.1) (T.dW N u.1))
lemma positive (i:G.Index):G.left i< G.right i:=by
 cases i with
 | inl i=>exact T.positive i
 | inr u=>exact (G.gap u.1).positive u.2
lemma Yb (j:Fin (T.count+1)):0<=T.gapLeft j/\T.gapRight j<=1/2:=by
 constructor
 ·
  exact abm le_rfl (λ i=>((T.inside i).1.trans (T.positive i)).le) j
 ·
  refine aap ?_ (λ i=>?_) j
  ·
   simpa only [gapRight,Partition.i9] using (le_rfl:(1/2:Real)<=1/2)
  ·
   simpa only [gapRight,Partition.eW] using ((T.positive i).trans (T.inside i).2).le
lemma inside (i:G.Index):0<=G.left i/\G.right i<=1/2:=by
 cases i with
 | inl i=>exact ⟨(T.inside i).1.le,(T.inside i).2.le⟩
 | inr u=>
  have o:=(G.gap u.1).subset u.2 ⟨le_rfl,((G.gap u.1).positive u.2).le⟩
  have t:=(G.gap u.1).subset u.2 ⟨((G.gap u.1).positive u.2).le,le_rfl⟩
  exact ⟨(Yb (T:=T) u.1).1.trans o.1,t.2.trans (Yb (T:=T) u.1).2⟩
lemma cover {t:Real} (ht:t∈Icc 0 (1/2)):∃i,t∈Icc (G.left i) (G.right i):=by
 rcases T.cover ht with ⟨i,hi⟩ | ⟨j,hj⟩
 ·
  exact ⟨Sum.inl i,hi⟩
 ·
  obtain ⟨i,hi⟩:=(G.gap j).cover hj;exact ⟨Sum.inr (j,i),hi⟩
private lemma Ly {a b c d:Real} (aj:a< b) (gZ:c< d)
  (h:∀t,t∈Ioo a b->t∈Ioo c d->False):b<=c\/d<=a:=by
 have o:min b d<=max a c:=Set.Ioo_disjoint_Ioo.mp (Set.disjoint_left.mpr h)
 rcases le_total a c with hac | hca
 ·
  rw [max_eq_right hac,min_le_iff] at o
  exact o.elim Or.inl (λ J=>aaz ((not_le_of_gt gZ) J))
 ·
  rw [max_eq_left hca,min_le_iff] at o
  exact o.elim (λ O=>aaz ((not_le_of_gt aj) O)) Or.inr
lemma separated:Pairwise λ i j:G.Index=>G.right i<=G.left j\/G.right j<=G.left i:=by
 have ig:StrictMono T.left:=λ i j o=>(T.positive i).trans (T.separated i j o)
 have fQ:StrictMono T.right:=λ i j o=>(T.separated i j o).trans (T.positive j)
 have jp (i:Fin T.count) (u:Fin (T.count+1)× Fin 3):
   G.right (Sum.inl i)<=G.left (Sum.inr u)\/G.right (Sum.inr u)<=G.left (Sum.inl i):=by
  apply Ly (G.positive _) (G.positive _);intro t ht hu
  have hg:=(G.gap u.1).subset u.2 (Ioo_subset_Icc_self hu)
  rcases Partition.nI 0 (1/2) T.left T.right ig fQ i u.1
   (Ioo_subset_Icc_self ht) hg with ⟨_,he⟩ | ⟨_,he⟩
  ·
   exact (ne_of_gt ht.1) he
  ·
   exact (ne_of_lt ht.2) he
 intro i j o
 cases i with
 | inl i=>
  cases j with
  | inl j=>
   have hn:i ≠ j:=λ h=>o (congrArg Sum.inl h)
   rcases lt_or_gt_of_ne hn with h | h
   ·
    exact Or.inl (T.separated i j h).le
   ·
    exact Or.inr (T.separated j i h).le
  | inr u=>exact jp i u
 | inr u=>
  cases j with
  | inl i=>exact (jp i u).symm
  | inr v=>
   by_cases hj:u.1=v.1
   ·
    rcases u with ⟨j,i⟩;rcases v with ⟨j',J⟩;dsimp at hj;subst j'
    have O:i ≠ J:=λ h=>o (by simp only [h])
    change (G.gap j).right i<=(G.gap j).left J\/(G.gap j).right J<=(G.gap j).left i
    fin_cases i<;>fin_cases J
    all_goals first
     | exact aaz (O rfl)
     | exact Or.inl le_rfl
     | exact Or.inr le_rfl
     | exact Or.inl (G.gap j).huv.le
     | exact Or.inr (G.gap j).huv.le
   ·
    have ja {u v:Fin (T.count+1)× Fin 3} (h:u.1< v.1):
      (G.gap u.1).right u.2<=(G.gap v.1).left v.2:=by
     have h1:=((G.gap u.1).subset u.2 ⟨((G.gap u.1).positive u.2).le,le_rfl⟩).2
     have h2:=((G.gap v.1).subset v.2 ⟨le_rfl,((G.gap v.1).positive v.2).le⟩).1
     exact h1.trans ((Partition.B8 0 (1/2) T.left T.right T.positive fQ.monotone h).le.trans h2)
    rcases lt_or_gt_of_ne hj with h | h
    ·
     exact Or.inl (ja h)
    ·
     exact Or.inr (ja h)
set_option maxHeartbeats 800000 in
lemma WQ (N:Nat) (k:Int):
  (∑ i:G.Index,∫ t in (G.left i)..(G.right i),
   G.amp N i t*aF.character ((N:Real)*G.phase i t-(k:Real)*t))=
  (∑ i:Fin T.count,∫ t in (T.left i)..(T.right i),
   S.wave N (T.index i) t*aF.character (-(k:Real)*t))+
  ∑ j:Fin (T.count+1),∫ t in (T.gapLeft j)..(T.gapRight j),
   (G.gap j).wave N (T.fF N j) (T.dW N j) t*aF.character (-(k:Real)*t):=by
 rw [acW,Zo]
 refine congrArg₂ (fun a b : ℂ => a+b) ?_ ?_
 ·
  apply UG rfl;intro i _;exact (S.integral_eq N k (T.index i)).symm
 ·
  apply UG rfl;intro j _;exact ((G.gap j).MQ N k (T.fF N j) (T.dW N j)).symm
end l5
end aR.Boxes.fG.Layout
noncomputable section
open Set
namespace aR.Boxes.fG.Layout.l5
variable {n:Nat} {δ:Real} {P:ProjectionData n δ} {A:d7 P}
  {S:fG P A} {T:S.Layout} (G:T.l5)
theorem mK:∃p:Real->Real,
  ContinuousOn p (Icc 0 (1/2))/\
   (∀i,EqOn p (S.cZ (T.index i)) (Icc (T.left i) (T.right i)))/\
   (∀j,EqOn p (G.gap j).dV (Icc (T.gapLeft j) (T.gapRight j)))/\
   p 0=1/8/\p (1/2)=1/8:=by
 have hl (i:Fin T.count):(G.gap i.castSucc).dV (T.left i)=
   S.cZ (T.index i) (T.left i):=by
  simpa only [gapRight,Partition.eW,T.yZ] using
   (G.gap i.castSucc).kP.2
 have o (i:Fin T.count):(G.gap i.succ).dV (T.right i)=
   S.cZ (T.index i) (T.right i):=by
  simpa only [gapLeft,Partition.Je,T.Vi] using
   (G.gap i.succ).kP.1
 obtain ⟨p,hp,hm,t,J,O⟩:=Partition.Ox (by norm_num:(0:Real)< 1/2)
  T.left T.right (λ i=>(T.inside i).1) T.positive (λ i=>(T.inside i).2) T.separated
  (λ i=>S.cZ (T.index i)) (λ j=>(G.gap j).dV)
  (λ i=>(S.continuous_derivative (T.index i)).continuousOn)
  (λ j=>(G.gap j).continuous_derivative.continuousOn) hl o
 refine ⟨p,hp,hm,t,J.trans ?_,O.trans ?_⟩
 ·
  simpa only [gapLeft,Partition.z8,Gh,Fin.cases_zero] using (G.gap 0).kP.1
 ·
  simpa only [gapRight,Partition.i9,q5,Fin.lastCases_last] using
   (G.gap (Yq T.count)).kP.2
def oB:Real->Real:=abS G.mK
lemma QE (i:G.Index):EqOn G.oB (G.derivative i) (Icc (G.left i) (G.right i)):=by
 cases i with
 | inl i=>exact (Y4 G.mK).2.1 i
 | inr u=>exact ((Y4 G.mK).2.2.1 u.1).mono ((G.gap u.1).subset u.2)
theorem Gd (N:Nat):∃W:Real->Complex,
  ContinuousOn W (Icc 0 (1/2))/\
   (∀i,EqOn W (S.wave N (T.index i)) (Icc (T.left i) (T.right i)))/\
   (∀j,EqOn W ((G.gap j).wave N (T.fF N j) (T.dW N j))
    (Icc (T.gapLeft j) (T.gapRight j)))/\W 0=1/\W (1/2)=1:=by
 have hl (i:Fin T.count):(G.gap i.castSucc).wave N (T.fF N i.castSucc)
   (T.dW N i.castSucc) (T.left i)=S.wave N (T.index i) (T.left i):=by
  simpa only [gapRight,Partition.eW,T.yW] using
   ((G.gap i.castSucc).sP N (T.fF N i.castSucc) (T.dW N i.castSucc)).2
 have t (i:Fin T.count):(G.gap i.succ).wave N (T.fF N i.succ)
   (T.dW N i.succ) (T.right i)=S.wave N (T.index i) (T.right i):=by
  simpa only [gapLeft,Partition.Je,T.Vh] using
   ((G.gap i.succ).sP N (T.fF N i.succ) (T.dW N i.succ)).1
 obtain ⟨W,o,hm,J,O,h1⟩:=Partition.Ox (by norm_num:(0:Real)< 1/2)
  T.left T.right (λ i=>(T.inside i).1) T.positive (λ i=>(T.inside i).2) T.separated
  (λ i=>S.wave N (T.index i)) (λ j=>(G.gap j).wave N (T.fF N j) (T.dW N j))
  (λ i=>(S.continuous_wave N (T.index i)).continuousOn)
  (λ j=>((G.gap j).continuous_wave N (T.fF N j) (T.dW N j)).continuousOn) hl t
 refine ⟨W,o,hm,J,O.trans ?_,h1.trans ?_⟩
 ·
  simpa only [gapLeft,Partition.z8,fF,Fin.cases_zero] using
   ((G.gap 0).sP N (T.fF N 0) (T.dW N 0)).1
 ·
  simpa only [gapRight,Partition.i9,dW,Fin.lastCases_last] using
   ((G.gap (Yq T.count)).sP N (T.fF N (Yq T.count)) (T.dW N (Yq T.count))).2
def Cj (N:Nat):Real->Complex:=abS (G.Gd N)
lemma BH (N:Nat):G.Cj N 0=1/\G.Cj N (1/2)=1:=
 (Y4 (G.Gd N)).2.2.2
lemma SZ (N:Nat) (i:G.Index):EqOn (G.Cj N)
  (jY.wave N (G.phase i) (G.amp N i)) (Icc (G.left i) (G.right i)):=by
 cases i with
 | inl i=>exact (Y4 (G.Gd N)).2.1 i
 | inr u=>
  intro t o
  exact ((Y4 (G.Gd N)).2.2.1 u.1 ((G.gap u.1).subset u.2 o)).trans
   ((G.gap u.1).wave_eq N (T.fF N u.1) (T.dW N u.1) u.2 o)
end aR.Boxes.fG.Layout.l5
open Set
open scoped BigOperators
namespace aR.Boxes.fG.Layout.l5
variable {n:Nat} {δ:Real} {P:ProjectionData n δ} {A:d7 P}
  {S:fG P A} {T:S.Layout} (G:T.l5)
lemma X5 (N:Nat) (i:G.Index) {t:Real} (ht:t∈Icc (G.left i) (G.right i)):
  1<=‖G.amp N i t‖/\‖G.amp N i t‖<=1+4*δ:=by
 cases i with
 | inl i=>exact S.amplitude_bounds (T.index i)
 | inr u=>
  have h:=(G.gap u.1).wave_bounds (N:=(N:Real)) (T.D7 N u.1).1
   (T.D7 N u.1).2 ((G.gap u.1).subset u.2 ht)
  simpa only [amp,abj,Gaps.Gap.wave,norm_mul,aF.norm_character,mul_one,mem_Icc] using h
theorem packets:∃M:Real,0<=M/\∀(N:Nat) (i:G.Index),
  jY.oD (G.left i) (G.right i) S.lowerBound M
   (G.phase i) (G.derivative i) (G.first i) (G.second i)/\
  jY.jU (G.left i) (G.right i) M
   (G.amp N i) (G.ampFirst N i) (G.ampSecond N i):=by
 classical
 obtain ⟨dx,eK,hm⟩:=S.regularity
 choose C hC hc using λ j=>(G.gap j).regularity
 let M:=dx+∑ j,C j
 have a2:0<=∑ j,C j:=aaf (λ j _=>hC j)
 have O:dx<=M:=le_add_of_nonneg_right a2
 have J (j:Fin (T.count+1)):C j<=M:=
  (Yz (λ k _=>hC k) (Kq j)).trans (le_add_of_nonneg_left eK)
 have hM:0<=M:=add_nonneg eK a2
 refine ⟨M,hM,?_⟩;intro N i
 cases i with
 | inl i=>
  have hp:=(hm (T.index i)).2
  refine ⟨⟨(hm (T.index i)).1.continuousOn,
   (λ t o=>(hp t o).1.hasDerivWithinAt),
   (λ t o=>(hp t o).2.1.hasDerivWithinAt),
   (λ t o=>(hp t o).2.2.1.hasDerivWithinAt),
   (λ t o=>⟨(hp t o).2.2.2.1,(hp t o).2.2.2.2.1⟩),?_⟩,
   ⟨continuousOn_const,(λ t _=>(hasDerivAt_const t _).hasDerivWithinAt),
   (λ t _=>(hasDerivAt_const t _).hasDerivWithinAt),?_⟩⟩
  ·
   intro t o;obtain ⟨_,_,_,_,_,h1,h2,_⟩:=hp t o;exact ⟨h1.trans O,h2.trans O⟩
  ·
   intro t o
   have h:=(hp t o).2.2.2.2.2.2.2
   exact ⟨h.trans O,by simpa only [ampFirst,abk,norm_zero] using hM,
    by simpa only [ampSecond,abk,norm_zero] using hM⟩
 | inr u=>
  have hr:=hc u.1 (N:Real) (T.fF N u.1) (T.dW N u.1)
   (T.Jh N u.1).1 (T.Jh N u.1).2
  have hp:=hr.2 u.2
  have cC:G.lo u.1∈Icc S.lowerBound (1-S.lowerBound):=by
   have hh:=G.range u.1
   exact ⟨by linarith [S.mL],by linarith [S.mL]⟩
  have dU:G.hi u.1∈Icc S.lowerBound (1-S.lowerBound):=by
   have hh:=G.range u.1
   exact ⟨by linarith [S.mL],by linarith [S.mL]⟩
  refine ⟨⟨continuousOn_const,(λ t o=>(hp t o).1),(λ t o=>(hp t o).2.1),
   (λ t o=>(hp t o).2.2.1.hasDerivWithinAt),?_,?_⟩,
   ⟨hr.1.continuousOn,(λ t o=>(hp t o).2.2.2.1.hasDerivWithinAt),
   (λ t o=>(hp t o).2.2.2.2.1.hasDerivWithinAt),?_⟩⟩
  ·
   intro t o
   exact (G.gap u.1).R8 (T.Ra u.1).1 (T.Ra u.1).2 cC dU
    ((G.gap u.1).subset u.2 o)
  ·
   intro t o;obtain ⟨_,_,_,_,_,aH,_,_,_⟩:=hp t o
   exact ⟨aH.trans (J u.1),by simpa only [second,abj,abs_zero] using hM⟩
  ·
   intro t o;obtain ⟨_,_,_,_,_,_,hf,cX,ie⟩:=hp t o;exact ⟨hf.trans (J u.1),cX.trans (J u.1),ie.trans (J u.1)⟩
lemma Ue (N:Nat) {t:Real} (ht:t∈Icc 0 (1/2)):
  1<=‖G.Cj N t‖/\‖G.Cj N t‖<=1+4*δ:=by
 obtain ⟨i,hi⟩:=G.cover ht;rw [G.SZ N i hi,jY.norm_wave];exact G.X5 N i hi
end aR.Boxes.fG.Layout.l5
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Interval ComplexConjugate
namespace aR.Boxes.fG
variable {n:Nat} {δ:Real} {P:ProjectionData n δ} {A:d7 P} (S:fG P A)
def jg (N:Nat) (k:Int) (u:S.Index):Complex:=
 ∫ t in (S.left u)..(S.right u),S.wave N u t*aF.character (-(k:Real)*t)
lemma Iz (N:Nat) (k:Int) (u:S.Index):
  S.jg N k (S.reflected u)=conj (S.jg N k u):=by
 have hw (t:Real):S.wave N (S.reflected u) t=conj (S.wave N u (1-t)):=by
  simpa only [show (1-(1-t):Real)=t by ring] using S.U7 N u (1-t)
 simp only [jg,S.s6,S.kL,hw];exact Gaps.qU _ _ _ _
lemma Qm (N:Nat) (k:Int):
  (∑ u:S.Index,S.jg N k u)=
   (∑ u:S.oP,S.jg N k u.val)+
   conj (∑ u:S.oP,S.jg N k u.val):=by
 have t (u:S.Index):Disjoint (Icc (S.left u) (S.right u))
   (Icc (1-S.right u) (1-S.left u)):=by
  simpa only [S.s6,S.kL] using
   S.qW (Ne.symm (S.Rg u))
 have o:=Partition.w5 S.reflected S.left S.right
  S.wW S.mO S.kL t
 have he:=o.sum_comp (S.jg N k)
 rw [Zo] at he
 simp only [abZ,Partition.vT,XD,ite_false,ite_true,
  S.Iz] at he
 rw [XL,<-map_sum] at he;rw [<-he]
namespace Layout
variable {S} (T:S.Layout)
def mainSum (N:Nat) (k:Int):Complex:=∑ i:Fin T.count,S.jg N k (T.index i)
lemma TV (N:Nat) (k:Int):
  T.mainSum N k=∑ u:S.oP,S.jg N k u.val:=
 T.order.sum_comp (λ u=>S.jg N k u.val)
lemma WM (N:Nat) (k:Int):
  T.mainSum N k+conj (T.mainSum N k)=∑ u:S.Index,S.jg N k u:=by
 rw [T.TV,S.Qm]
theorem Pv:∀ᶠ N:Nat in atTop,∀k:Int,
  ‖(xG (N:Real):Complex)*(T.mainSum N k+conj (T.mainSum N k))‖<=1+3*δ:=by
 filter_upwards [S.N9] with N hN k
 rw [T.WM];exact hN k
end Layout
end aR.Boxes.fG
namespace aR.jY
lemma Qr {z g:Complex} {r B E:Real}
  (hz:‖(r:Complex)*(z+conj z)‖<=B) (hg:‖(r:Complex)*g‖<=E):
  ‖(r:Complex)*((z+g)+conj (z+g))‖<=B+2*E:=by
 have o:‖(r:Complex)*conj g‖=‖(r:Complex)*g‖:=by
  simp only [norm_mul,aag]
 rw [map_add,show (r:Complex)*((z+g)+(conj z+conj g))=
  (r:Complex)*(z+conj z)+(r:Complex)*g+(r:Complex)*conj g by ring]
 calc
  _<=(‖(r:Complex)*(z+conj z)‖+‖(r:Complex)*g‖)+‖(r:Complex)*conj g‖:=
   (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  _<=(B+E)+E:=add_le_add (add_le_add hz hg) (o ▸ hg)
  _=_:=by ring
lemma XT {δ L:Real} (aw:0< δ) (a7:δ<=1) (hL:L<=7*δ/2):
  1+3*δ+2*(200*xG L+2*δ)<=1+1000*xG δ:=by
 have o:L<=4*δ:=hL.trans (by linarith)
 have t:xG L<=2*xG δ:=by
  have h:=abz o
  rw [aam (by norm_num:(0:Real)<=4),show xG (4:Real)=2 by norm_num] at h
  exact h
 have J:δ<=xG δ:=by
  nlinarith [YO aw.le,XE δ,mul_nonneg aw.le (sub_nonneg.mpr a7)]
 nlinarith [XE δ]
end aR.jY
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Interval ComplexConjugate
namespace aR.Boxes.fG.Layout.l5
variable {n:Nat} {δ:Real} {P:ProjectionData n δ} {A:d7 P}
 {S:fG P A} {T:S.Layout} (G:T.l5)
def U5 (N:Nat) (k:Int):Complex:=∑ i:G.Index,∫ t in (G.left i)..(G.right i),
 G.amp N i t*aF.character ((N:Real)*G.phase i t-(k:Real)*t)
theorem QW
  (bp:1-6*δ<=∑ a:bT P.vectors A.j,P.bR A.j a):
  ∀ᶠ N:Nat in atTop,∀k:Int,
   xG (N:Real)*‖G.U5 N k+conj (G.U5 N k)‖<=1+1000*xG δ:=by
 filter_upwards [T.Pv,G.fourier] with N c2 bJ
 intro k
 let Z:Complex:=∑ j:Fin (T.count+1),∫ t in (T.gapLeft j)..(T.gapRight j),
  (G.gap j).wave N (T.fF N j) (T.dW N j) t*aF.character (-(k:Real)*t)
 have he:G.U5 N k=T.mainSum N k+Z:=G.WQ N k
 have h:=jY.Qr (c2 k) (bJ (k:Real))
 have o:1+3*δ+2*(200*xG (∑ j:Fin (T.count+1),(T.gapRight j-T.gapLeft j))+2*δ)<=
   1+1000*xG δ:=
  jY.XT S.delta_pos (by linarith [S.delta_small]) (T.Yk bp)
 rw [he]
 have hf:=h.trans o
 simpa only [norm_mul,VN,SK,abs_of_nonneg (XE (N:Real))] using hf
end aR.Boxes.fG.Layout.l5
noncomputable section
open Set Filter
open scoped BigOperators ComplexConjugate
theorem OMA.waves : OMA.R_Green84_green_84_variants_littlewood_R2.H2:=by
 classical
 refine ⟨1000,1/100,by norm_num,by norm_num,?_⟩
 intro δ J;obtain ⟨n,_,P,A,_,bp,_,cj⟩:=aR.Boxes.KI J.1 J.2.le;obtain ⟨S⟩:=aR.Boxes.R5 J.1 J.2.le P A bp.2 cj;obtain ⟨T⟩:=S.Wj;obtain ⟨G⟩:=T.Vt;obtain ⟨M,hM,o⟩:=G.packets;refine ⟨y9 (G.Index × Bool),S.lowerBound,M,S.Vf,hM,?_⟩
 filter_upwards [G.QW bp.1] with N b2
 apply aR.jY.Pe G.left G.right G.positive G.inside G.separated
  (λ t O=>G.cover O) N S.lowerBound M (1+1000*δ) (1+1000*xG δ)
  G.phase G.derivative G.first G.second (G.amp N) (G.ampFirst N) (G.ampSecond N)
  (λ i=>(o N i).1) (λ i=>(o N i).2)
  G.oB (G.Cj N) G.QE (G.SZ N)
  (G.BH N).1 (G.BH N).2
 ·
  intro t O
  have h:=G.Ue N O
  exact ⟨h.1,h.2.trans (by linarith [J.1])⟩
 ·
  intro k _;simpa only [aR.Boxes.fG.Layout.l5.U5,Y8] using b2 (k:Int)

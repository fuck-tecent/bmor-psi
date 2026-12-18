import Conjectures.BenGreen.UltraflatLittlewood.Slots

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
open Filter MeasureTheory
open scoped Topology BigOperators
namespace aR.bC
def d6 (s:Real):Finset Int:=
 Xd (-(aad (s/2):Int)) (aad (s/2):Int)
lemma C8 {s:Real} (hs:0<=s) (k:Int):
  k∈d6 s↔ |(k:Real)| <=s/2:=by
 rw [d6,ab6,<-abs_le,
  <-Int.natCast_natAbs,Nat.cast_le,Nat.le_floor_iff (by positivity:0<=s/2)]
 simp only [Nat.cast_natAbs,Int.cast_abs]
lemma JT {s:Real} (hs:0<=s) (k:Int):
  k∉d6 s↔s/2< |(k:Real)| :=by
 rw [C8 hs,not_le]
lemma P8 (s:Real):
  (d6 s).card=2*aad (s/2)+1:=by
 rw [d6,Int.card_Icc];omega
lemma D6 (β:Real) (j:Nat):
  (d6 (aE.scale β j)).card=aE.count β j:=
 P8 _
lemma jV {w T β:Real}
  (hw:0< w) (ad:w<=1/8) (hT:0<=T) (k:Int):
  cQ.dS w T β k=
   if k∈d6 (T* |β|) then 0
   else ‖fourierCoeff (cQ.gd hw ad (2*RJ*β*T)) k‖:=by
 have J:0<=T* |β| :=mul_nonneg hT (abs_nonneg β)
 rw [cQ.LW,cQ.qo]
 change (if T* |β| /2< |(k:Real)| then
   ‖cQ.coefficient w (2*RJ*β*T) (2*RJ*k)‖ else 0)=_
 by_cases o:k∈d6 (T* |β|)
 ·
  have t:¬T* |β| /2< |(k:Real)| :=
   not_lt.mpr ((C8 J k).mp o)
  simp only [o,t,ite_true,ite_false]
 ·
  have t:=(JT J k).mp o
  simp only [o,t,ite_true,ite_false]
lemma ED {w T β:Real}
  (hw:0< w) (ad:w<=1/8) (hT:0<=T):
  Fourier.nJ (d6 (T* |β|))
   (cQ.gd hw ad (2*RJ*β*T))=
   ∑' k:Int,cQ.dS w T β k:=by
 unfold Fourier.nJ
 refine (tsum_subtype {k:Int | k∉d6 (T* |β|)}
  (λ k:Int=>‖fourierCoeff (cQ.gd hw ad (2*RJ*β*T)) k‖)).trans ?_
 apply tsum_congr;intro k;rw [jV hw ad hT]
 by_cases o:k∈d6 (T* |β|)<;>
  simp only [Set.indicator_apply,Set.mem_ofPred_eq,o,not_true_eq_false,
   not_false_eq_true,ite_true,ite_false]
lemma nZ {w T β:Real}
  (hw:0< w) (ad:w<=1/8) (hT:0<=T)
  (a2:Summable (cQ.dS w T β)):
  Summable (λ k:Int=>
   ‖fourierCoeff (cQ.gd hw ad (2*RJ*β*T)) k‖):=by
 apply (d6 (T* |β|)).summable_compl_iff.mp
 have o:=a2.subtype (λ k=>k∉d6 (T* |β|))
 apply o.congr;intro k
 simp only [Function.comp_apply,jV hw ad hT,
  k.property,ite_false]
theorem wQ {C w T β:Real}
  (bl:0<=C) (bm:∀x, |deriv SI x| <=C)
  (bX:∀x, |deriv (deriv SI) x| <=C)
  (hw:0< w) (ad:w<=1/8) (hT:0< T) (aX:β ≠ 0):
  Summable (λ k:Int=>
   ‖fourierCoeff (cQ.gd hw ad (2*RJ*β*T)) k‖)/\
   Fourier.nJ (d6 (T* |β|))
     (cQ.gd hw ad (2*RJ*β*T))<=
    2*(45*C+61)/(w^4*(T* |β|)):=by
 have h:=cQ.AG bl bm bX hw ad hT aX
 refine ⟨nZ hw ad hT.le h.1,?_⟩;rw [ED hw ad hT.le];exact h.2
set_option maxRecDepth 50000 in
lemma Dv {β:Real} (aX:β ≠ 0) {j:Nat} (hj:1<=j)
  (C:Real):
  2*(45*C+61)/
    ((1/(8*(j:Real)))^4*((j:Real)^1000* |β|))=
   (8192*(45*C+61)/ |β|)/(j:Real)^996:=by
 have t:(j:Real)≠ 0:=by exact_mod_cast (Nat.ne_of_gt (by omega:0< j))
 have o: |β| ≠ 0:=abs_ne_zero.mpr aX
 field_simp;ring
set_option maxRecDepth 50000 in
def jo (β:Real) (j:Nat) (hj:1<=j):C(UnitAddCircle,Complex):=
 cQ.gd (cQ.fO hj).1
  (cQ.fO hj).2 (2*RJ*β*(j:Real)^1000)
set_option maxRecDepth 50000 in
lemma PW (β:Real) (j:Nat) (hj:1<=j) (k:Int):
  fourierCoeff (jo β j hj) k=
   cQ.coefficient (1/(8*(j:Real)))
    (2*RJ*β*(j:Real)^1000) (2*RJ*k):=
 cQ.qo _ _ _ _
lemma OH (β:Real) (j:Nat) (hj:1<=j) (t:UnitAddCircle):
  ‖jo β j hj t‖<=1:=cQ.NR _ _ _ _
lemma P7 (β:Real) (j:Nat) (hj:1<=j):
  1 - 1/(j:Real)<=
   ∫ t:UnitAddCircle,‖jo β j hj t‖^2 ∂U6:=by
 rw [jo,cQ.BX];exact cQ.LI hj
set_option maxRecDepth 50000 in
theorem qM {β:Real} (aX:β ≠ 0):
  ∀ᶠ j:Nat in atTop,∀hj:1<=j,
   Summable (λ k:Int=>‖fourierCoeff (jo β j hj) k‖)/\
    Fourier.nJ (d6 (aE.scale β j))
     (jo β j hj)<=1/(j:Real):=by
 obtain ⟨C,o,O,bX⟩:=cQ.g8
 filter_upwards [jh.zj
  (8192*(45*C+61)/ |β|)] with j aT
 intro hj
 have J:0< (j:Real):=by exact_mod_cast (lt_of_lt_of_le XG hj)
 have h:=wQ o.le O bX
  (cQ.fO hj).1 (cQ.fO hj).2
  (pow_pos J 1000) aX
 rw [Dv aX hj C] at h
 have t:(j:Real)^1000* |β| =aE.scale β j:=by
  unfold aE.scale
  ring
 rw [t] at h;exact ⟨h.1,h.2.trans aT⟩
theorem wN {β:Real} (aX:β ≠ 0):
  ∀ᶠ j:Nat in atTop,∃hj:1<=j,
   (∀t:UnitAddCircle,‖jo β j hj t‖<=1)/\
   (1 - 1/(j:Real)<=
    ∫ t:UnitAddCircle,‖jo β j hj t‖^2 ∂U6)/\
   (∀k:Int,xG (aE.count β j)*
    ‖fourierCoeff (jo β j hj) k‖<=1+1/(j:Real))/\
   Summable (λ k:Int=>‖fourierCoeff (jo β j hj) k‖)/\
   Fourier.nJ (d6 (aE.scale β j))
    (jo β j hj)<=1/(j:Real):=by
 obtain ⟨C,o,J,_⟩:=cQ.g8
 filter_upwards [eventually_ge_atTop (1:Nat),
  cQ.oG o.le J aX,
  aE.Bd aX 4,
  qM aX] with j hj df dP aT
 refine ⟨hj,OH β j hj,P7 β j hj,?_,(aT hj).1,
  (aT hj).2⟩
 intro k;rw [PW];exact aE.N6 aX hj dP (df (2*RJ*k))
end aR.bC
end
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace aR.Fourier
def cw (h:Nat) (i:Fin (2*h+1)):Int:=(i:Int) - h
lemma ju (h:Nat) (i:Fin (2*h+1)):
  cw h i∈Xd (-(h:Int)) h:=by
 have hi:=i.isLt
 simp only [cw,ab6];omega
lemma EK (h:Nat) (i:Fin (2*h+1)):
  |(cw h i:Real)| <=(2*h+1:Nat):=by
 have hi:=Finset.mem_Icc.mp (ju h i)
 have t: -(h:Real)<=(cw h i:Real):=by exact_mod_cast hi.1
 have o:(cw h i:Real)<=(h:Real):=by exact_mod_cast hi.2
 apply (abs_le.mpr ⟨t,o⟩).trans;norm_num;linarith [VO (α:=Real) h]
lemma nF {M:Type*} [AddCommMonoid M] (h:Nat) (f:Int->M):
  (∑ i:Fin (2*h+1),f (cw h i))=
   ∑ k∈Xd (-(h:Int)) h,f k:=by
 apply Finset.sum_bij (λ i _=>cw h i)
 ·
  intro i _;exact ju h i
 ·
  intro i _ j _ t;apply abl;dsimp [cw] at t;omega
 ·
  intro k o
  have o:=Finset.mem_Icc.mp o
  refine ⟨⟨(k+h).toNat,?_⟩,Kq _,?_⟩
  ·
   omega
  ·
   dsimp [cw];omega
 ·
  intro i _;rfl
lemma w9 (k:Int) (x:Real):
  eo.character k x=fourier k (x:UnitAddCircle):=by
 rw [eo.Uv];rw [fourier_coe_apply];congr 1;push_cast;ring
def dK (h:Nat) (a:Fin (2*h+1)->Complex):C(UnitAddCircle,Complex):=
 ∑ i,a i • fourier (cw h i)
@[simp] lemma g3 (h:Nat) (a:Fin (2*h+1)->Complex)
  (x:UnitAddCircle):
  dK h a x=∑ i,a i*fourier (cw h i) x:=by
 simp [dK,smul_eq_mul]
def qA (n:Nat) (q:Real):Real:=
 8*xG (2*q*Xf (4*((n:Real)^3+1)))+
  4*Xf (4*((n:Real)^3+1))/xG n+
   4*RJ/((n:Real)*xG n)
lemma O7 {z w:Complex} {q t:Real} (hq:0<=q) (ht:0<=t)
  (hw:‖w‖<=1) (hzw:‖z - w‖<=t):
  ‖z/(1+(q:Complex)) - w‖<=t+q:=by
 have o:0< 1+q:=by linarith
 have J:1+(q:Complex)≠ 0:=by exact_mod_cast o.ne'
 have O:‖1+(q:Complex)‖=1+q:=by
  rw [<-acC,<-acD,VN,
   SK,abs_of_pos o]
 have he:z/(1+(q:Complex)) - w=
   ((z - w) - (q:Complex)*w)/(1+(q:Complex)):=by
  field_simp;ring
 rw [he,norm_div,O];apply (div_le_iff₀ o).mpr
 calc
  ‖z - w - (q:Complex)*w‖<=‖z - w‖+‖(q:Complex)*w‖:=norm_sub_le _ _
  _=‖z - w‖+q*‖w‖:=by
   rw [norm_mul,VN,SK,abs_of_nonneg hq]
  _<=t+q:=by nlinarith only [hzw,hw,mul_nonneg hq (sub_nonneg.mpr hw)]
  _<=(t+q)*(1+q):=by nlinarith only [mul_nonneg (add_nonneg ht hq) hq]
theorem nD (h:Nat) (F:C(UnitAddCircle,Complex))
  (hF:∀x,‖F x‖<=1) (bO:Summable (λ k:Int=>‖fourierCoeff F k‖))
  {q:Real} (hq:0<=q)
  (df:∀k∈Xd (-(h:Int)) h,
   xG (2*h+1:Nat)*‖fourierCoeff F k‖<=1+q)
  (aT:nJ (Xd (-(h:Int)) h) F<=q)
  (a0:1 - q<=∫ x:UnitAddCircle,‖F x‖^2 ∂U6):
  ∃a:Fin (2*h+1)->Complex,
   (∀i,‖a i‖=1/xG (2*h+1:Nat))/\
   ‖dK h a - F‖<=
    q+nJ (Xd (-(h:Int)) h) F+qA (2*h+1) q:=by
 let c:Fin (2*h+1)->Complex:=λ i=>fourierCoeff F (cw h i)
 have he:1 - 2*q<=∑ i,‖c i‖^2:=by
  dsimp [c]
  rw [nF h (λ k:Int=>‖fourierCoeff F k‖^2)]
  exact (wD h F hF bO aT a0).2
 obtain ⟨a,J,hb⟩:=Jg.jL
  (n:=2*h+1) (k:=cw h) (by omega) hq
  (λ i=>df _ (ju h i)) (EK h) he
 refine ⟨a,J,(ContinuousMap.norm_le_of_nonempty _).mpr ?_⟩;intro y
 let u:=aaH (1:Real) 0 y
 have t:(u:Real)∈ZT (0:Real) 1:=by
  exact ⟨u.property.1.le,by simpa using u.property.2⟩
 have O:((u:Real):UnitAddCircle)=y:=AddCircle.coe_equivIoc
 have o:=hb (u:Real) t
 have bM:
   (∑ i,eo.character (cw h i) (u:Real)*
    (a i - c i/(1+q:Complex)))=
   dK h a y - partialSum (Xd (-(h:Int)) h) F y/
    (1+q:Complex):=by
  rw [g3,RG,
   <-nF h (λ k=>fourierCoeff F k*fourier k y)]
  simp_rw [mul_sub,Ww,w9,O];rw [ab5]
  congr 1<;>apply UG rfl<;>intro i _<;>dsimp [c]<;>ring
 rw [bM] at o;change ‖dK h a y - F y‖<=_
 calc
  _<=‖dK h a y -
    partialSum (Xd (-(h:Int)) h) F y/(1+q:Complex)‖+
    ‖partialSum (Xd (-(h:Int)) h) F y/(1+q:Complex) - F y‖:=
   norm_sub_le_norm_sub_add_norm_sub _ _ _
  _<=qA (2*h+1) q+
    (nJ (Xd (-(h:Int)) h) F+q):= add_le_add o (O7 hq (Wh _ F) (hF y)
    (AY _ F bO y))
  _=_:=by ring
theorem lK (h:Nat) (F:C(UnitAddCircle,Complex))
  (hF:∀x,‖F x‖<=1) (bO:Summable (λ k:Int=>‖fourierCoeff F k‖))
  {q:Real} (hq:0<=q)
  (df:∀k∈Xd (-(h:Int)) h,
   xG (2*h+1:Nat)*‖fourierCoeff F k‖<=1+q)
  (aT:nJ (Xd (-(h:Int)) h) F<=q)
  (a0:1 - q<=∫ x:UnitAddCircle,‖F x‖^2 ∂U6):
  ∃a:Fin (2*h+1)->Complex,
   (∀i,‖a i‖=1/xG (2*h+1:Nat))/\
   ‖dK h a - F‖<=2*q+qA (2*h+1) q:=by
 obtain ⟨a,t,o⟩:=nD h F hF bO hq
  df aT a0
 refine ⟨a,t,o.trans ?_⟩;linarith only [aT]
end aR.Fourier
end
noncomputable section
open Filter
open scoped Topology
namespace aR.Spreading
def radius (β:Real) (j:Nat):Nat:=aad (aE.scale β j/2)
def polynomial (β:Real) (j:Nat) (a:Fin (aE.count β j)->Complex):
  C(UnitAddCircle,Complex):=Fourier.dK (radius β j) a
def Qa (β:Real) (j:Nat):Real:=2/(j:Real)+aE.error β j
lemma Ee {β:Real} (aX:β ≠ 0):
  Tendsto (Qa β) atTop (𝓝 0):=by
 unfold Qa
 simpa only [zero_add] using
  (tendsto_const_div_atTop_nhds_zero_nat (2:Real)).add (aE.BU aX)
theorem Py {β:Real} (aX:β ≠ 0):
  ∀ᶠ j:Nat in atTop,∀hj:1<=j,
   ∃a:Fin (aE.count β j)->Complex,
    (∀i,‖a i‖=1/xG (aE.count β j))/\
    ‖polynomial β j a-bC.jo β j hj‖<=Qa β j:=by
 filter_upwards [bC.wN aX] with j hjdata
 intro hj;obtain ⟨_,O,a0,df,bO,aT⟩:=hjdata
 have t:∀k∈Xd (-(radius β j:Int)) (radius β j),
   xG (2*(radius β j)+1:Nat)*
    ‖fourierCoeff (bC.jo β j hj) k‖<=1+1/(j:Real):=by
  intro k _;exact df k
 have o:Fourier.nJ (Xd (-(radius β j:Int)) (radius β j))
   (bC.jo β j hj)<=1/(j:Real):=aT
 obtain ⟨a,ha,J⟩:=Fourier.lK
  (radius β j) (bC.jo β j hj) O bO
   (by positivity:(0:Real)<=1/(j:Real)) t o a0
 refine ⟨a,ha,?_⟩
 change ‖Fourier.dK (radius β j) a-bC.jo β j hj‖<=
  2/(j:Real)+aE.error β j
 have he:Fourier.qA (2*(radius β j)+1) (1/(j:Real))=
   aE.error β j:=by
  unfold Fourier.qA aE.error aE.logarithm
  rfl
 rw [he] at J
 convert J using 1; ring
theorem DN {β:Real} (aX:β ≠ 0) {ε:Real} (de:0< ε):
  ∀ᶠ j:Nat in atTop,∀hj:1<=j,
   ∃a:Fin (aE.count β j)->Complex,
    (∀i,‖a i‖=1/xG (aE.count β j))/\
    ‖polynomial β j a-bC.jo β j hj‖< ε:=by
 filter_upwards [Py aX,
  (Ee aX).eventually (gt_mem_nhds de)] with j hj an
 intro o;obtain ⟨a,J,t⟩:=hj o;exact ⟨a,J,t.trans_lt an⟩
theorem zV {ι:Type*} [Fintype ι]
  (β:ι->Real) (aX:∀i,β i ≠ 0) {ε:Real} (de:0< ε) (J:Nat):
  ∃j:Nat,J<=j/\∃hj:1<=j,
   ∃a:∀i,Fin (aE.count (β i) j)->Complex,
    (∀i k,‖a i k‖=1/xG (aE.count (β i) j))/\
    ∀i,‖polynomial (β i) j (a i)-bC.jo (β i) j hj‖< ε:=by
 classical
 have O:∀ᶠ j:Nat in atTop,∀i,∀hj:1<=j,
   ∃a:Fin (aE.count (β i) j)->Complex,
    (∀k,‖a k‖=1/xG (aE.count (β i) j))/\
    ‖polynomial (β i) j a-bC.jo (β i) j hj‖< ε:=
  eventually_all.mpr λ i=>DN (aX i) de
 have he:∀ᶠ j:Nat in atTop,J<=j/\1<=j/\
   ∀i,∀hj:1<=j,
    ∃a:Fin (aE.count (β i) j)->Complex,
     (∀k,‖a k‖=1/xG (aE.count (β i) j))/\
     ‖polynomial (β i) j a-bC.jo (β i) j hj‖< ε:=by
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop (1:Nat),O]
   with j t hj o
  exact ⟨t,hj,o⟩
 obtain ⟨j,t,hj,o⟩:=he.exists
 choose a ha hb using λ i=>o i hj
 exact ⟨j,t,hj,a,ha,hb⟩
end aR.Spreading
end
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace aR.Boxes
def m4 (h:Nat) (k:Int) (hk:k∈Xd (-(h:Int)) h):
  Fin (2*h+1):=
 ⟨(k+h).toNat,by have hkm:=Finset.mem_Icc.mp hk; omega⟩
lemma EI (h:Nat) (i:Fin (2*h+1)):
  m4 h (Fourier.cw h i) (Fourier.ju h i)=i:=by
 apply abl
 have hi:=i.isLt
 dsimp [m4,Fourier.cw];omega
def eO (h:Nat) (a:Fin (2*h+1)->Complex) (k:Int):Complex:=
 if hk:k∈Xd (-(h:Int)) h then a (m4 h k hk) else 0
lemma qd (h:Nat) (a:Fin (2*h+1)->Complex) (k:Int)
  (hk:k∈Xd (-(h:Int)) h):
  eO h a k=a (m4 h k hk):=by
 simp [eO,hk]
lemma xT (h:Nat) (a:Fin (2*h+1)->Complex) (k:Int)
  (hk:k∉Xd (-(h:Int)) h):eO h a k=0:=by
 simp [eO,hk]
lemma vk (h:Nat) (a:Fin (2*h+1)->Complex)
  (i:Fin (2*h+1)):
  eO h a (Fourier.cw h i)=a i:=by
 rw [qd _ _ _ (Fourier.ju h i),
  EI]
def vZ (β:Real) (j:Nat):Finset Int:=
 bC.d6 (aE.scale β j)
lemma vQ (β:Real) (j:Nat):
  vZ β j=Xd (-(Spreading.radius β j:Int)) (Spreading.radius β j):=rfl
@[simp] lemma Xy (β:Real) (j:Nat):vZ (-β) j=vZ β j:=by
 simp [vZ,aE.scale]
@[simp] lemma YP (β:Real) (j:Nat):
  aE.count (-β) j=aE.count β j:=by
 simp [aE.count,aE.scale]
@[simp] lemma Jb (β:Real) (j:Nat) (k:Int): -k∈vZ β j↔k∈vZ β j:=by
 rw [vQ];simp only [ab6];omega
lemma WJ {M:Type*} [AddCommMonoid M] (β:Real) (j:Nat) (f:Int->M):
  (∑ k∈vZ β j,f (-k))=∑ k∈vZ β j,f k:=by
 apply Finset.sum_bij (λ k _=> -k)
 ·
  intro k o;exact (Jb β j k).mpr o
 ·
  intro k _ l _ t;exact neg_injective t
 ·
  intro k o;exact ⟨-k,(Jb β j k).mpr o,neg_neg k⟩
 ·
  intro k _;rfl
def factor (β:Real) (j:Nat) (c:Int->Complex):C(UnitAddCircle,Complex):=
 ∑ k∈vZ β j,c k • fourier k
@[simp] lemma z9 (β:Real) (j:Nat) (c:Int->Complex) (x:UnitAddCircle):
  factor β j c x=∑ k∈vZ β j,c k*fourier k x:=by
 simp [factor,smul_eq_mul]
lemma zQ (β:Real) (j:Nat)
  (a:Fin (aE.count β j)->Complex):
  factor β j (eO (Spreading.radius β j) a)=Spreading.polynomial β j a:=by
 change Fin (2*Spreading.radius β j+1)->Complex at a;ext x;rw [z9,vQ,<-Fourier.nF];simp only [vk];exact (Fourier.g3 _ a x).symm
lemma Uj {c:Real->Int->Complex}
  (hc:∀β k,c (-β) (-k)=conj (c β k)) (β:Real) (j:Nat) (x:UnitAddCircle):
  factor (-β) j (c (-β)) x=conj (factor β j (c β) x):=by
 rw [z9,z9,Xy,map_sum]
 rw [<-WJ β j (λ k=>c (-β) k*fourier k x)]
 apply UG rfl;intro k _;rw [hc,fourier_neg,map_mul]
def f4 (P:Finset Real) (c:P->Int->Complex) (β:Real) (k:Int):Complex:=
 if aX: |β| ∈P then
  if 0< β then c ⟨|β|,aX⟩ k else conj (c ⟨|β|,aX⟩ (-k))
 else 0
lemma DZ (P:Finset Real) (hP:∀r∈P,0< r)
  (c:P->Int->Complex) (β:Real) (k:Int):
  f4 P c (-β) (-k)=conj (f4 P c β k):=by
 by_cases hm: |β| ∈P
 ·
  have o:β ≠ 0:=abs_pos.mp (hP _ hm)
  rcases lt_or_gt_of_ne o with aS | aQ
  ·
   simp [f4,abs_neg,hm,aS.not_gt,neg_pos.mpr aS]
  ·
   simp [f4,abs_neg,hm,aQ,not_lt.mpr (neg_nonpos.mpr aQ.le)]
 ·
  simp [f4,abs_neg,hm]
lemma DY (P:Finset Real) (c:P->Int->Complex) {β:Real}
  (aX:0< β) (hm:β∈P) (k:Int):
  f4 P c β k=c ⟨β,hm⟩ k:=by
 simp [f4,abs_of_pos aX,aX,hm]
set_option maxRecDepth 50000 in
lemma Yl (β:Real) (j:Nat) (hj:1<=j) (x:UnitAddCircle):
  bC.jo (-β) j hj x=conj (bC.jo β j hj x):=by
 unfold bC.jo
 rw [show 2*RJ* -β*(j:Real)^1000=
  -(2*RJ*β*(j:Real)^1000) by ring]
 exact cQ.Ur _ _ _ _
lemma Cu {c:Real->Int->Complex}
  (hc:∀β k,c (-β) (-k)=conj (c β k)) (β:Real) (j:Nat) (hj:1<=j):
  ‖factor (-β) j (c (-β)) - bC.jo (-β) j hj‖=
   ‖factor β j (c β) - bC.jo β j hj‖:=by
 have he:factor (-β) j (c (-β)) - bC.jo (-β) j hj=
   star (factor β j (c β) - bC.jo β j hj):=by
  ext x
  change factor (-β) j (c (-β)) x - bC.jo (-β) j hj x=
   conj (factor β j (c β) x - bC.jo β j hj x)
  rw [Uj hc,Yl,map_sub]
 rw [he];exact norm_star (factor β j (c β) - bC.jo β j hj)
theorem E3 (B:Finset Real) (hB:∀β∈B,β ≠ 0)
  {ε:Real} (de:0< ε) (J:Nat):
  ∃j:Nat,J<=j/\∃hj:1<=j,∃c:Real->Int->Complex,
   (∀β k,c (-β) (-k)=conj (c β k))/\
   ∀β∈B,
    (∀k,k∉vZ β j->c β k=0)/\
    (∀k∈vZ β j,‖c β k‖=1/xG (aE.count β j))/\
    ‖factor β j (c β) - bC.jo β j hj‖< ε:=by
 classical
 let P:Finset Real:=B.image abs
 have hP:∀r∈P,0< r:=by
  intro r hr;obtain ⟨β,t,rfl⟩:=Finset.mem_image.mp hr;exact abs_pos.mpr (hB β t)
 obtain ⟨j,hJ,hj,a,ha,ds⟩:=Spreading.zV
  (λ r:P=>r.val) (λ r=>(hP r.val r.property).ne') de J
 let O:P->Int->Complex:=λ r=>eO (Spreading.radius r.val j) (a r)
 let c:Real->Int->Complex:=f4 P O
 have hc:∀β k,c (-β) (-k)=conj (c β k):=
  DZ P hP O
 have eL (β:Real) (k:Int):c β k=conj (c (-β) (-k)):=by
  simpa using hc (-β) (-k)
 have aQ (β:Real) (hm:β∈P) (t:0< β):
   (∀k,k∉vZ β j->c β k=0)/\
   (∀k∈vZ β j,‖c β k‖=1/xG (aE.count β j))/\
   ‖factor β j (c β) - bC.jo β j hj‖< ε:=by
  have he:c β=O ⟨β,hm⟩:=funext (DY P O t hm)
  rw [he];refine ⟨?_,?_,?_⟩
  ·
   intro k o;exact xT _ _ k o
  ·
   intro k o
   let ar:Fin (2*Spreading.radius β j+1)->Complex:=a ⟨β,hm⟩
   change ‖eO (Spreading.radius β j) ar k‖=_;rw [qd _ ar k o];exact ha ⟨β,hm⟩ _
  ·
   rw [show O ⟨β,hm⟩=eO (Spreading.radius β j) (a ⟨β,hm⟩) from rfl,
    zQ]
   exact ds ⟨β,hm⟩
 refine ⟨j,hJ,hj,c,hc,?_⟩;intro β t
 have hm: |β| ∈P:=Finset.mem_image.mpr ⟨β,t,rfl⟩
 rcases lt_or_gt_of_ne (hB β t) with aS | hpositive
 ·
  have e7: -β∈P:=by rwa [abs_of_neg aS] at hm
  obtain ⟨hz,hn,he⟩:=aQ (-β) e7 (neg_pos.mpr aS);refine ⟨?_,?_,?_⟩
  ·
   intro k o;rw [eL]
   have fI: -k∉vZ (-β) j:=by simpa using o
   rw [hz (-k) fI,map_zero]
  ·
   intro k o;rw [eL,aag]
   simpa using hn (-k) (by simpa using o)
  ·
   rwa [Cu hc β j hj] at he
 ·
  exact aQ β (by simpa [abs_of_pos hpositive] using hm) hpositive
end aR.Boxes
end
namespace aR.Seed
noncomputable section
open Filter MeasureTheory
open scoped Topology
def update (r c:Real):Real:=r+(1 - r^2)*c/2
lemma iO {r:Real} (hr: |r| <=1):r^2<=1:=by
 obtain ⟨t,o⟩:=abs_le.mp hr
 nlinarith [mul_nonneg (sub_nonneg.mpr o) (show 0<=r+1 by linarith)]
lemma U8 {r c:Real} (hr:r∈ZT (-1:Real) 1)
  (hc:c∈ZT (-1:Real) 1):update r c∈ZT (-1:Real) 1:=by
 have o:0<=1 - r^2:=sub_nonneg.mpr (iO (abs_le.mpr hr))
 have t:=mul_nonneg o (show 0<=c+1 by linarith [hc.1])
 have J:=mul_nonneg o (show 0<=1 - c by linarith [hc.2])
 constructor<;>dsimp [update]
 ·
  nlinarith only [t,sq_nonneg (r+1)]
 ·
  nlinarith only [J,sq_nonneg (r - 1)]
lemma sO {r c:Real} (hr: |r| <=1) (hc: |c| <=1):
  |update r c| <=1:=
 abs_le.mpr (U8 (abs_le.mp hr) (abs_le.mp hc))
lemma Yf (r c:Real):
  update r c^2=r^2+r*(1 - r^2)*c+(1 - r^2)^2*c^2/4:=by
 dsimp [update];ring
section Integrals
variable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
lemma Ju (r c:Ω->Real) (hr:Integrable r μ)
  (hp:Integrable (λ x=>(1 - r x^2)*c x) μ):
  (∫ x,update (r x) (c x)∂μ)=
   (∫ x,r x ∂μ)+(∫ x,(1 - r x^2)*c x ∂μ)/2:=by
 simp only [update];rw [integral_add hr (hp.div_const 2),integral_div]
lemma Bz (r c:Ω->Real)
  (hr:Integrable (λ x=>r x^2) μ)
  (dd:Integrable (λ x=>r x*(1 - r x^2)*c x) μ)
  (hquad:Integrable (λ x=>(1 - r x^2)^2*c x^2) μ):
  (∫ x,update (r x) (c x)^2 ∂μ)=
   (∫ x,r x^2 ∂μ)+(∫ x,r x*(1 - r x^2)*c x ∂μ)+
    (∫ x,(1 - r x^2)^2*c x^2 ∂μ)/4:=by
 simp_rw [Yf]
 rw [integral_add (f:=λ x=>r x^2+r x*(1 - r x^2)*c x)
  (hr.add dd) (hquad.div_const 4),integral_add hr dd,
  integral_div]
variable [IsProbabilityMeasure μ]
lemma Az (f:Ω->Real) (hf:Integrable f μ)
  (ie:Integrable (λ x=>f x^2) μ):
  (∫ x,f x ∂μ)^2<=∫ x,f x^2 ∂μ:=by
 let a:Real:=∫ x,f x ∂μ
 have o:0<=∫ x,(f x - a)^2 ∂μ:=integral_nonneg (λ _=>sq_nonneg _)
 have t:(λ x=>(f x - a)^2)=
   (λ x=>f x^2 - (2*a)*f x+a^2):=by
  funext x;ring
 rw [t,integral_add (f:=λ x=>f x^2 - (2*a)*f x)
  (ie.sub (hf.const_mul (2*a))) (integrable_const (a^2)),
  integral_sub ie (hf.const_mul (2*a)),integral_const_mul,integral_const] at o
 simp only [probReal_univ,one_smul] at o;change 0<=(∫ x,f x^2 ∂μ) - 2*a*a+a^2 at o;change a^2<=_;nlinarith only [o]
lemma Ow (r:Ω->Real) (hr:Integrable (λ x=>r x^2) μ)
  (hb:∀x, |r x| <=1):
  0<=(∫ x,r x^2 ∂μ)/\(∫ x,r x^2 ∂μ)<=1:=by
 refine ⟨integral_nonneg (λ _=>sq_nonneg _),?_⟩
 have h:=integral_mono hr (integrable_const (1:Real))
  (λ x=>iO (hb x))
 simpa using h
lemma oY (r:Ω->Real)
  (hr:Integrable (λ x=>r x^2) μ)
  (hd:Integrable (λ x=>(1 - r x^2)^2) μ):
  (1 - ∫ x,r x^2 ∂μ)^2<=∫ x,(1 - r x^2)^2 ∂μ:=by
 have h:=Az μ (λ x=>1 - r x^2)
  ((integrable_const 1).sub hr) hd
 rw [integral_sub (integrable_const 1) hr] at h;simpa using h
end Integrals
section Sequences
private lemma Uq {x y:Real} (_hx:0<=x) (ev:x<=y) (hy:y<=1):
  x - x^2/8<=y - y^2/8:=by
 have h:=mul_nonneg (sub_nonneg.mpr ev)
  (show 0<=8 - x - y by linarith only [_hx,ev,hy])
 nlinarith only [h]
private lemma TD {a:Real} (ha:0< a):
  8/a - (8/a)^2/8<=8/(a+1):=by
 have o:8/a - (8/a)^2/8=8*(a - 1)/a^2:=by
  field_simp
 rw [o,div_le_div_iff₀ (sq_pos_of_pos ha) (by linarith:0< a+1)]
 nlinarith
variable (M:Nat->Real)
 (aN:M 0=0)
 (ag:∀n,0<=M n/\M n<=1)
 (d8:∀n,M n+(1 - M n)^2/8<=M (n+1))
include aN ag d8
lemma Qg (n:Nat):1 - M n<=8/((n:Real)+8):=by
 induction n with
 | zero=>simp [aN]
 | succ n ih=>
  have o:0< (n:Real)+8:=by positivity
  have t:8/((n:Real)+8)<=1:=(div_le_one o).mpr (by
   linarith only [(VO n:(0:Real)<=(n:Real))])
  calc
   1 - M (n+1)<=(1 - M n) - (1 - M n)^2/8:=by
    linarith only [d8 n]
   _<=8/((n:Real)+8) - (8/((n:Real)+8))^2/8:=
    Uq (sub_nonneg.mpr (ag n).2) ih t
   _<=8/((n:Real)+8+1):=TD o
   _=8/(((n+1:Nat):Real)+8):=by push_cast; ring
lemma u7 {δ:Real} (aw:0< δ) {n:Nat}
  (hn:8/δ<=(n:Real)+8):1 - δ<=M n:=by
 have o:8<=((n:Real)+8)*δ:=(div_le_iff₀ aw).mp hn
 have t:8/((n:Real)+8)<=δ:=
  (div_le_iff₀ (by positivity:0< (n:Real)+8)).mpr (by nlinarith only [o])
 linarith only [Qg M aN ag d8 n,t]
lemma l6 {δ:Real} (aw:0< δ) {n:Nat}
  (hn:⌈8/δ⌉₊<=n):1 - δ<=M n:=by
 apply u7 M aN ag d8 aw
 have t:8/δ<=(⌈8/δ⌉₊:Real):=Nat.le_ceil _
 have o:(⌈8/δ⌉₊:Real)<=n:=by exact_mod_cast hn
 linarith only [t,o]
end Sequences
end
end aR.Seed
namespace aR.Seed
noncomputable section
open MeasureTheory
section Product
variable {Ω Ξ:Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
 (μ:Measure Ω) (ν:Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
def gJ (r:Ω->Real) (c:Ξ->Real):Ω × Ξ->Real:=
 λ z=>update (r z.1) (c z.2)
private lemma dN {X:Type*} [MeasurableSpace X]
  (ρ:Measure X) [IsFiniteMeasure ρ] {f:X->Real}
  (hf:Measurable f) (hb:∀x, |f x| <=1):Integrable f ρ:=by
 exact Integrable.of_bound hf.aestronglyMeasurable 1
  (ae_of_all _ λ x=>by simpa only [SK] using hb x)
private lemma nY {r:Real} (hr: |r| <=1): |1 - r^2| <=1:=by
 rw [abs_of_nonneg (sub_nonneg.mpr (iO hr))];linarith only [sq_nonneg r]
private lemma m8 {r:Real} (hr: |r| <=1): |r^2| <=1:=by
 rw [abs_of_nonneg (sq_nonneg r)];exact iO hr
lemma Iw {r:Ω->Real} {c:Ξ->Real}
  (hr:Measurable r) (hc:Measurable c)
  (eB:∀x, |r x| <=1) (ff:∀y, |c y| <=1)
  (hz:(∫ y,c y ∂ν)=0):
  (∫ z,gJ r c z ∂μ.prod ν)=∫ x,r x ∂μ:=by
 have J:=dN μ hr eB
 have t:=dN ν hc ff
 have o:Integrable (λ x=>1 - r x^2) μ:=
  dN μ (measurable_const.sub (hr.pow_const 2))
   (λ x=>nY (eB x))
 change (∫ z,update (r z.1) (c z.2)∂μ.prod ν)=_
 rw [Ju (μ.prod ν) (λ z=>r z.1) (λ z=>c z.2)
  (J.comp_fst ν) (o.mul_prod t),
  integral_prod_mul (λ x=>1 - r x^2) c,hz,integral_fun_fst r]
 simp
lemma CJ {r:Ω->Real} {c:Ξ->Real}
  (hr:Measurable r) (hc:Measurable c)
  (eB:∀x, |r x| <=1) (ff:∀y, |c y| <=1)
  (hz:(∫ y,c y ∂ν)=0) (hv:(∫ y,c y^2 ∂ν)=1/2):
  (∫ z,gJ r c z^2 ∂μ.prod ν)=
   (∫ x,r x^2 ∂μ)+(∫ x,(1 - r x^2)^2 ∂μ)/8:=by
 have O:=dN μ (hr.pow_const 2) (λ x=>m8 (eB x))
 have J:=dN ν hc ff
 have o:=dN ν (hc.pow_const 2) (λ y=>m8 (ff y))
 have dd:Integrable (λ x=>r x*(1 - r x^2)) μ:=by
  apply dN μ (hr.mul (measurable_const.sub (hr.pow_const 2)));intro x;change |r x*(1 - r x^2)| <=1;rw [abs_mul]
  exact (mul_le_mul (eB x) (nY (eB x)) (abs_nonneg _) zero_le_one).trans_eq
   (one_mul 1)
 have t:Integrable (λ x=>(1 - r x^2)^2) μ:=
  dN μ ((measurable_const.sub (hr.pow_const 2)).pow_const 2)
   (λ x=>m8 (nY (eB x)))
 change (∫ z,update (r z.1) (c z.2)^2 ∂μ.prod ν)=_
 rw [Bz (μ.prod ν) (λ z=>r z.1) (λ z=>c z.2)
  (O.comp_fst ν) (dd.mul_prod J) (t.mul_prod o),
  integral_fun_fst (λ x=>r x^2),
  integral_prod_mul (λ x=>r x*(1 - r x^2)) c,
  integral_prod_mul (λ x=>(1 - r x^2)^2) (λ y=>c y^2),hz,hv]
 simp only [probReal_univ,one_smul,mul_zero,add_zero];ring
lemma Nu {r:Ω->Real} {c:Ξ->Real}
  (hr:Measurable r) (hc:Measurable c)
  (eB:∀x, |r x| <=1) (ff:∀y, |c y| <=1)
  (hz:(∫ y,c y ∂ν)=0) (hv:(∫ y,c y^2 ∂ν)=1/2):
  (∫ x,r x^2 ∂μ)+(1 - ∫ x,r x^2 ∂μ)^2/8<=
   ∫ z,gJ r c z^2 ∂μ.prod ν:=by
 rw [CJ μ ν hr hc eB ff hz hv]
 have t:=dN μ (hr.pow_const 2) (λ x=>m8 (eB x))
 have o:=dN μ ((measurable_const.sub (hr.pow_const 2)).pow_const 2)
  (λ x=>m8 (nY (eB x)))
 linarith only [oY μ r t o]
end Product
end
end aR.Seed
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ComplexConjugate Topology
namespace aR.Seed
abbrev k7 (n:Nat):=UnitAddTorus (Fin n)
abbrev fq (n:Nat):Measure (k7 n):=
 Measure.pi (λ _:Fin n=>U6)
def lJ (x:UnitAddCircle):Real:=(fourier 1 x).re
lemma oq:Continuous lJ:=Complex.continuous_re.comp (fourier 1).continuous
lemma ow (x:UnitAddCircle): |lJ x| <=1:=by
 exact (Complex.abs_re_le_norm _).trans (aaD (acF ((1:Int)• x))).le
lemma kd {k:Int} (hk:k ≠ 0):
  (∫ x:UnitAddCircle,fourier k x ∂U6)=0:=by
 have h:=congrFun (fourierCoeff_fourier (T:=(1:Real)) k) 0
 simpa [fourierCoeff,fourier_zero,hk,Pi.single_eq_of_ne (Ne.symm hk)] using h
lemma BG:(∫ x,lJ x ∂U6)=0:=by
 have hi:Integrable (λ x:UnitAddCircle=>fourier 1 x) U6:=
  Integrable.of_bound (fourier 1).continuous.aestronglyMeasurable 1
   (ae_of_all _ λ x=>(aaD (acF ((1:Int)• x))).le)
 change (∫ x,RCLike.re (fourier 1 x)∂U6)=0
 rw [integral_re hi,kd (by norm_num)]
 rfl
lemma W5 (x:UnitAddCircle):
  lJ x^2=((fourier 2 x).re+1)/2:=by
 have t:fourier 2 x=fourier 1 x*fourier 1 x:=by
  simpa using (fourier_add (T:=(1:Real)) (m:=1) (n:=1) (x:=x))
 have J:‖fourier 1 x‖=(1:Real):=aaD _
 have o:=Complex.sq_norm_sub_sq_re (fourier 1 x)
 rw [J] at o;rw [lJ,t,acX];nlinarith only [o]
lemma Ku:
  (∫ x,lJ x^2 ∂U6)=1/2:=by
 have hi:Integrable (λ x:UnitAddCircle=>fourier 2 x) U6:=
  Integrable.of_bound (fourier 2).continuous.aestronglyMeasurable 1
   (ae_of_all _ λ x=>(aaD (acF ((2:Int)• x))).le)
 simp_rw [W5]
 change (∫ x:UnitAddCircle,(RCLike.re (fourier 2 x)+1)/2
  ∂U6)=1/2
 rw [integral_div,integral_add (f:=λ x=>RCLike.re (fourier 2 x))
  hi.re (integrable_const 1),integral_re hi,
  kd (by norm_num)]
 simp
def gR:(n:Nat)->k7 n->Real
 | 0=>λ _=>0
 | n+1=>λ x=>update (gR n (Fin.init x)) (lJ (x (Yq n)))
@[simp] lemma torusSeed_zero (x:k7 0):gR 0 x=0:=rfl
@[simp] lemma U9 (n:Nat) (x:k7 (n+1)):
  gR (n+1) x=update (gR n (Fin.init x)) (lJ (x (Yq n))):=rfl
lemma kQ (n:Nat):Continuous (gR n):=by
 induction n with
 | zero=>exact continuous_const
 | succ n ih=>
  have o:Continuous (λ x:k7 (n+1)=>Fin.init x):=by
   apply continuous_pi;intro i;exact continuous_apply i.castSucc
  have h:=ih.comp o
  exact h.add (((continuous_const.sub (h.pow 2)).mul
   (oq.comp (continuous_apply (Yq n)))).div_const 2)
lemma iW (n:Nat) (x:k7 n): |gR n x| <=1:=by
 induction n with
 | zero=>simp
 | succ n ih=>exact sO (ih _) (ow _)
lemma OD {E:Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  (n:Nat) (f:k7 (n+1)->E):
  (∫ x,f x ∂fq (n+1))=
   ∫ z:k7 n × UnitAddCircle,f (ZH z.1 z.2)
    ∂(fq n).prod U6:=by
 have h:=(measurePreserving_piFinSuccAbove
  (λ _:Fin (n+1)=>(U6:Measure UnitAddCircle)) (Yq n)).symm
 rw [<-h.integral_comp']
 simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_last,
  Fin.snocEquiv]
 change (∫ z:UnitAddCircle × k7 n,f (ZH z.2 z.1)
  ∂AddCircle.haarAddCircle.prod (fq n))=_
 exact integral_prod_swap (λ z:k7 n × UnitAddCircle=>f (ZH z.1 z.2))
lemma MA (n:Nat) (x:k7 n) (y:UnitAddCircle):
  gR (n+1) (ZH x y)=gJ (gR n) lJ (x,y):=by
 simp [gJ]
lemma Pd (n:Nat):(∫ x,gR n x ∂fq n)=0:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw [OD];simp_rw [MA]
  rw [Iw (fq n) U6
   (kQ n).measurable oq.measurable
   (iW n) ow BG]
  exact ih
def f9 (n:Nat):Real:=∫ x,gR n x^2 ∂fq n
@[simp] lemma vI:f9 0=0:=by simp [f9]
lemma ko (n:Nat):0<=f9 n/\f9 n<=1:=by
 exact Ow (fq n) (gR n)
  (Integrable.of_bound ((kQ n).pow 2).aestronglyMeasurable 1
   (ae_of_all _ λ x=>by
    rw [SK,abs_of_nonneg (sq_nonneg _)]
    exact iO (iW n x)))
  (iW n)
lemma vN (n:Nat):
  f9 n+(1 - f9 n)^2/8<=f9 (n+1):=by
 unfold f9
 rw [OD];simp_rw [MA]
 exact Nu (fq n) U6
  (kQ n).measurable oq.measurable
  (iW n) ow BG Ku
lemma Ql {δ:Real} (aw:0< δ) {n:Nat} (hn:⌈8/δ⌉₊<=n):
  1 - δ<=f9 n:=
 l6 f9 vI ko vN aw hn
section FourierPolynomials
abbrev cO (n:Nat):=Fin n->Int
abbrev jK (n:Nat):=AddMonoidAlgebra Complex (cO n)
def Rk {n:Nat} (x:k7 n):Multiplicative (cO n)→*Complex where
 toFun k:=Rq k.toAdd x
 map_one':=by simpa using congrArg (λ f:C(k7 n,Complex)=>f x) aaV
 map_mul' _ _:=acd
def evalHom {n:Nat} (x:k7 n):jK n→+*Complex:=
 AddMonoidAlgebra.liftNCRingHom (RingHom.id Complex) (Rk x) (λ _ _=>Commute.all _ _)
lemma B9 {n:Nat} (x:k7 n) (k:cO n) (c:Complex):
  evalHom x (Zi k c)=c*Rq k x:=by
 simp [evalHom,Rk]
lemma kA {n:Nat} (x:k7 n) (p:jK n):
  evalHom x p=p.coeff.sum (λ k c=>c*Rq k x):=by
 conv_lhs=>rw [<-AddMonoidAlgebra.sum_coeff_single p]
 rw [map_finsuppSum];simp_rw [B9]
def liftPoly {n:Nat} (p:jK n):jK (n+1):=
 AddMonoidAlgebra.mapDomain (λ k=>ZH k 0) p
lemma Oy {n:Nat} (k:cO n) (a:Int) (x:k7 (n+1)):
  Rq (ZH k a) x=
   Rq k (Fin.init x)*fourier a (x (Yq n)):=by
 simp only [Rq,aaY];rw [Fin.prod_univ_castSucc];simp only [ado,abM];rfl
lemma R6 {n:Nat} (p:jK n) (x:k7 (n+1)):
  evalHom x (liftPoly p)=evalHom (Fin.init x) p:=by
 rw [kA,kA]
 change (p.coeff.mapDomain (λ k:cO n=>
  ZH (α:=λ _:Fin (n+1)=>Int) k 0)).sum _=_
 rw [Finsupp.sum_mapDomain_index (λ _=>zero_mul _) (λ _ _ _=>add_mul _ _ _)]
 simp_rw [Oy,fourier_zero,mul_one]
def iw (n:Nat):jK (n+1):=
 Zi (ZH (0:cO n) 1) 1+
  Zi (ZH (0:cO n) (-1)) 1
lemma E4 (n:Nat) (x:k7 (n+1)):
  evalHom x (iw n)=2*(lJ (x (Yq n)):Complex):=by
 simp only [iw,map_add,B9,one_mul,Oy,
  aaV,ContinuousMap.one_apply,fourier_neg]
 apply Complex.ext<;>simp [lJ]
 ring
def bF:(n:Nat)->jK n
 | 0=>0
 | n+1=>liftPoly (bF n)+
   Zi 0 (1/4)*(1 - liftPoly (bF n)^2)*iw n
lemma oL (n:Nat) (x:k7 n):
  evalHom x (bF n)=(gR n x:Complex):=by
 induction n with
 | zero=>simp [bF]
 | succ n ih=>
  simp only [bF,map_add,map_mul,map_sub,map_pow,map_one,
   R6,B9,aaV,
   ContinuousMap.one_apply,mul_one,E4,ih,U9,update]
  push_cast;ring
lemma zF (n:Nat) (x:k7 n):
  (gR n x:Complex)=
   (bF n).coeff.sum (λ k c=>c*Rq k x):=by
 rw [<-kA,oL]
end FourierPolynomials
section Support
open scoped Pointwise
def jX {n:Nat} (k:cO n):Prop:=
 ∃i:Fin n,(k i=1\/k i= -1)/\∀j,i< j->k j=0
lemma jX.ne_zero {n:Nat} {k:cO n} (hk:jX k):k ≠ 0:=by
 obtain ⟨i,hi,_⟩:=hk;intro h;subst k;simp at hi
lemma jX.snoc_zero {n:Nat} {k:cO n} (hk:jX k):
  jX (ZH k (0:Int)):=by
 obtain ⟨i,hi,o⟩:=hk
 refine ⟨i.castSucc,by simpa only [ado] using hi,?_⟩
 intro j
 refine aap ?_ (λ j=>?_) j
 ·
  intro _;exact abM _ _
 ·
  intro t;rw [ado];exact o j t
lemma RP {n:Nat} {k:cO (n+1)}
  (hk:k (Yq n)=1\/k (Yq n)= -1):jX k:=by
 refine ⟨Yq n,hk,?_⟩;intro j hj;exact aaz ((not_lt_of_ge (Fin.le_last j)) hj)
private def qE {n:Nat} (p:jK (n+1)):Prop:=
 ∀k∈p.coeff.support,k (Yq n)=0
private lemma OC {n:Nat} (p:jK n):qE (liftPoly p):=by
 classical
 intro k o
 have h:k∈p.coeff.support.image (λ k:cO n=>ZH k (0:Int)):=
  Finsupp.mapDomain_support o
 obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp h;exact abM _ _
private lemma Jr {n:Nat} (c:Complex):
  qE (Zi (0:cO (n+1)) c):=by
 classical
 intro k o
 have h:k=0:=Finset.mem_singleton.mp (abb o)
 simp [h]
private lemma WO {n:Nat} {p q:jK (n+1)}
  (hp:qE p) (hq:qE q):qE (p - q):=by
 classical
 intro k o;rcases Finset.mem_union.mp (Finsupp.support_sub o) with h | h
 ·
  exact hp k h
 ·
  exact hq k h
private lemma Rj {n:Nat} {p q:jK (n+1)}
  (hp:qE p) (hq:qE q):qE (p*q):=by
 classical
 intro k o
 obtain ⟨a,t,b,J,rfl⟩:=Finset.mem_add.mp
  (acL p q o)
 simp only [Pi.add_apply,hp a t,hq b J,add_zero]
private lemma Lz {n:Nat} {k:cO (n+1)}
  (hk:k∈(iw n).coeff.support):
  k (Yq n)=1\/k (Yq n)= -1:=by
 classical
 rcases Finset.mem_union.mp (Finsupp.support_add hk) with h | h
 ·
  have he:=Finset.mem_singleton.mp (abb h)
  exact Or.inl (he ▸ abM _ _)
 ·
  have he:=Finset.mem_singleton.mp (abb h)
  exact Or.inr (he ▸ abM _ _)
private lemma Rh {n:Nat} {p:jK (n+1)} (hp:qE p)
  {k:cO (n+1)} (hk:k∈(p*iw n).coeff.support):
  k (Yq n)=1\/k (Yq n)= -1:=by
 classical
 obtain ⟨a,o,b,t,rfl⟩:=Finset.mem_add.mp
  (acL p (iw n) hk)
 simpa only [Pi.add_apply,hp a o,zero_add] using Lz t
private lemma wS (n:Nat):
  qE (Zi 0 (1/4:Complex)*(1 - liftPoly (bF n)^2)):=by
 apply Rj (Jr _);apply WO
 ·
  exact Jr 1
 ·
  rw [pow_two];exact Rj (OC _) (OC _)
lemma dY (n:Nat) {k:cO n}
  (hk:k∈(bF n).coeff.support):jX k:=by
 classical
 induction n with
 | zero=>simp [bF] at hk
 | succ n ih=>
  rcases Finset.mem_union.mp (Finsupp.support_add hk) with h | h
  ·
   have hm:k∈(bF n).coeff.support.image
     (λ k:cO n=>ZH k (0:Int)):=Finsupp.mapDomain_support h
   obtain ⟨a,o,rfl⟩:=Finset.mem_image.mp hm;exact (ih o).snoc_zero
  ·
   exact RP (Rh (wS n) h)
lemma jX.y3 {n:Nat} {k l:cO n}
  (hk:jX k) (hl:jX l) {c:Real}
  (d4:∀i,(k i:Real)=c*(l i:Real)):c=1\/c= -1:=by
 obtain ⟨i,hi,J⟩:=hk;obtain ⟨j,hj,hY⟩:=hl
 have t:c ≠ 0:=by
  intro h
  have he:=d4 i
  rw [h,zero_mul] at he
  rcases hi with hi | hi<;>simp [hi] at he
 have o:i=j:=by
  apply le_antisymm
  ·
   by_contra h
   have O:j< i:=lt_of_not_ge h
   have he:=d4 i
   rw [hY i O,Int.cast_zero,mul_zero] at he
   rcases hi with hi | hi<;>simp [hi] at he
  ·
   by_contra h
   have o:i< j:=lt_of_not_ge h
   have he:=d4 j
   rw [J j o,Int.cast_zero] at he
   rcases hj with hj | hj<;>simp [hj] at he<;>exact t (by linarith only [he])
 subst j
 have he:=d4 i
 rcases hi with hi | hi<;>rcases hj with hj | hj<;>
  simp only [hi,hj,Int.cast_one,abB,mul_one,mul_neg] at he<;>
  first | exact Or.inl (by linarith only [he]) | exact Or.inr (by linarith only [he])
lemma jX.yF {n:Nat} {k l:cO n}
  (hk:jX k) (hl:jX l) {c:Real}
  (d4:∀i,(k i:Real)=c*(l i:Real)):k=l\/k= -l:=by
 rcases hk.y3 hl d4 with hc | hc
 ·
  left;funext i
  have h:=d4 i
  rw [hc,one_mul] at h;exact_mod_cast h
 ·
  right;funext i
  have h:=d4 i
  rw [hc,neg_one_mul] at h;exact_mod_cast h
end Support
section Coefficients
lemma Ou {n:Nat} (k:cO n) (x:k7 n):
  ‖Rq k x‖=1:=by
 simp only [Rq,aaY,norm_prod,fourier_apply,
  aaD,acM]
lemma y8 {n:Nat} (k:cO n):
  Integrable (λ x:k7 n=>Rq k x) (fq n):=
 Integrable.of_bound (Rq k).continuous.aestronglyMeasurable 1
  (ae_of_all _ λ x=>(Ou k x).le)
lemma QD {n:Nat} (k:cO n):
  (∫ x,Rq k x ∂fq n)=if k=0 then 1 else 0:=by
 classical
 by_cases o:k=0
 ·
  simp [o,aaV]
 ·
  simp only [o,ite_false];change (∫ x:k7 n,∏ i,fourier (k i) (x i)∂fq n)=0;rw [integral_fintype_prod_eq_prod];obtain ⟨i,hi⟩:=Function.ne_iff.mp o;exact Finset.prod_eq_zero (Kq i) (kd hi)
lemma CQ {n:Nat} (p:jK n) (k:cO n):
  Integrable (λ x=>Rq k x*evalHom x p) (fq n):=by
 classical
 simp_rw [kA,Finsupp.sum,Nk];apply integrable_finsetSum;intro l _
 have o:(λ x:k7 n=>Rq k x*
   (p.coeff l*Rq l x))=
   (λ x=>p.coeff l*Rq (k+l) x):=by
  funext x;rw [acd];ring
 rw [o];exact (y8 (k+l)).const_mul _
lemma jr {n:Nat} (p:jK n) (k:cO n):
  (∫ x,Rq (-k) x*evalHom x p ∂fq n)=p.coeff k:=by
 classical
 simp_rw [kA,Finsupp.sum,Nk]
 have t (l:cO n) (x:k7 n):Rq (-k) x*
   (p.coeff l*Rq l x)=
   p.coeff l*Rq (-k+l) x:=by
  rw [acd];ring
 simp_rw [t]
 rw [integral_finsetSum _ (λ l _=>(y8 (-k+l)).const_mul _)]
 simp_rw [integral_const_mul,QD];rw [Finset.sum_eq_single k]
 ·
  simp
 ·
  intro l _ J
  have O: -k+l ≠ 0:=by
   intro h
   have:l=k:=(by simpa only [neg_add_eq_zero] using h:k=l).symm
   exact J this
  simp [O]
 ·
  intro o;simp [Finsupp.notMem_support_iff.mp o]
lemma RH {n:Nat} (p:jK n):
  (∑ k∈p.coeff.support,‖p.coeff k‖^2)=
   ∫ x,‖evalHom x p‖^2 ∂fq n:=by
 classical
 have t (x:k7 n):conj (evalHom x p)*evalHom x p=
   ∑ k∈p.coeff.support,conj (p.coeff k)*
    (Rq (-k) x*evalHom x p):=by
  have o:conj (evalHom x p)=
    ∑ k∈p.coeff.support,conj (p.coeff k)*Rq (-k) x:=by
   rw [kA];simp only [Finsupp.sum,map_sum,map_mul,ab9]
  rw [o,Zu];apply UG rfl;intro k _;ring
 have h:(∫ x,conj (evalHom x p)*evalHom x p ∂fq n)=
   ∑ k∈p.coeff.support,conj (p.coeff k)*p.coeff k:=by
  simp_rw [t]
  rw [integral_finsetSum _ (λ k _=>(CQ p (-k)).const_mul _)]
  simp_rw [integral_const_mul,jr]
 simp only [<-Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
  integral_complex_ofReal,<-Complex.ofReal_sum] at h
 exact_mod_cast h.symm
lemma r9 (n:Nat):
  (∑ k∈(bF n).coeff.support,‖(bF n).coeff k‖^2)=f9 n:=by
 rw [RH];simp only [oL,VN,SK,sq_abs,f9]
lemma qQ (n:Nat) (k:cO n):
  (bF n).coeff (-k)=conj ((bF n).coeff k):=by
 rw [<-jr,<-jr];rw [<-integral_conj];apply integral_congr_ae
 filter_upwards [] with x
 simp only [neg_neg,oL,map_mul,YU,
  ab9,starRingEnd_self_apply]
lemma wT {n:Nat} {k:cO n}
  (hk:k∈(bF n).coeff.support): -k∈(bF n).coeff.support:=by
 rw [ab0,qQ];intro h;apply Finsupp.mem_support_iff.mp hk
 have he:=congrArg (conj:Complex->Complex) h
 simpa using he
end Coefficients
section Witnesses
lemma oT (n:Nat) (k:cO n):
  (bF (n+1)).coeff (ZH k (0:Int))=(bF n).coeff k:=by
 classical
 have o:(Zi 0 (1/4:Complex)*
   (1 - liftPoly (bF n)^2)*iw n).coeff (ZH k (0:Int))=0:=by
  by_contra h
  have he:=Rh (wS n) (Finsupp.mem_support_iff.mpr h)
  norm_num [abM] at he
 rw [bF,ab8,Finsupp.add_apply,o,add_zero]
 exact Finsupp.mapDomain_apply_of_injective
  (Fin.snoc_left_injective (α:=λ _:Fin (n+1)=>Int) (0:Int)) _ _
def rF:(n:Nat)->cO (n+1)
 | 0=>ZH (0:cO 0) 1
 | n+1=>ZH (rF n) 0
def oE:(n:Nat)->cO (n+2)
 | 0=>ZH (0:cO 1) 1
 | n+1=>ZH (oE n) 0
lemma Vm (n:Nat):rF n 0=1:=by
 induction n with
 | zero=>simp [rF,ZH]
 | succ n ih=>simpa only [rF,Fin.snoc_apply_zero] using ih
lemma Tw (n:Nat):oE n 0=0:=by
 induction n with
 | zero=>simp [oE]
 | succ n ih=>simpa only [oE,Fin.snoc_apply_zero] using ih
lemma Rb:bF 1=
  Zi (ZH (0:cO 0) 1) (1/4)+
   Zi (ZH (0:cO 0) (-1)) (1/4):=by
 simp [bF,liftPoly,iw,mul_add,acE]
lemma Kz (n:Nat):
  (bF (n+1)).coeff (rF n)=1/4:=by
 classical
 induction n with
 | zero=>
  rw [Rb]
  norm_num [rF,ab8,AddMonoidAlgebra.coeff_single,
   Finsupp.single_apply,funext_iff,Fin.forall_fin_succ,ZH]
 | succ n ih=>
  rw [rF,oT];exact ih
lemma Gp (n:Nat):
  (bF (n+2)).coeff (oE n)=7/32:=by
 classical
 induction n with
 | zero=>
  rw [bF,Rb]
  norm_num [liftPoly,iw,oE,AddMonoidAlgebra.mapDomain_add,
   AddMonoidAlgebra.mapDomain_single,pow_two,mul_add,add_mul,mul_sub,sub_mul,
   AddMonoidAlgebra.one_def,acE,
   ab8,AddMonoidAlgebra.coeff_sub,AddMonoidAlgebra.coeff_single,
   Finsupp.single_apply,funext_iff,Fin.forall_fin_succ,ZH]
 | succ n ih=>
  rw [oE,oT];exact ih
lemma Dp (n:Nat):
  ∃k l:cO (n+2),k∈(bF (n+2)).coeff.support/\
   l∈(bF (n+2)).coeff.support/\
   ¬∃c:Real,∀i,(k i:Real)=c*(l i:Real):=by
 classical
 refine ⟨rF (n+1),oE n,?_,?_,?_⟩
 ·
  rw [ab0,Kz];norm_num
 ·
  rw [ab0,Gp];norm_num
 ·
  rintro ⟨c,o⟩
  have h:=o 0
  rw [Vm,Tw] at h;norm_num at h
end Witnesses
theorem RZ (δ:Real) (aw:0< δ):
  ∃n:Nat,2<=n/\
   Continuous (gR n)/\(∀x, |gR n x| <=1)/\
   (∫ x,gR n x ∂fq n)=0/\
   1 - δ<=(∑ k∈(bF n).coeff.support,‖(bF n).coeff k‖^2)/\
   (∑ k∈(bF n).coeff.support,‖(bF n).coeff k‖^2)<=1/\
   (∀k∈(bF n).coeff.support,jX k)/\
   ∃k l:cO n,k∈(bF n).coeff.support/\
    l∈(bF n).coeff.support/\
    ¬∃c:Real,∀i,(k i:Real)=c*(l i:Real):=by
 refine ⟨⌈8/δ⌉₊+2,by omega,kQ _,iW _,
  Pd _,?_,?_,(λ k o=>dY _ o),
  Dp _⟩
 ·
  rw [r9]
  exact Ql aw (by omega)
 ·
  rw [r9];exact (ko _).2
end aR.Seed
end
noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace aR.Balance
variable {ι E:Type*} [AddCommGroup E] [Module Real E]
lemma exists_apply_ne_zero {f:aao Real E} (hf:f ≠ 0):
  ∃x,f x ≠ 0:=by
 by_contra! h
 exact hf (acs h)
lemma linearForm_surjective {f:aao Real E} (hf:f ≠ 0):
  YQ f:=by
 obtain ⟨v,o⟩:=exists_apply_ne_zero hf;intro a;refine ⟨(a/f v)• v,?_⟩;simp only [map_smul,smul_eq_mul];exact div_mul_cancel₀ a o
lemma DJ {f g:aao Real E} (hf:f ≠ 0)
  (bQ:∀c:Real,g ≠ c • f):∃x,f x=0/\g x ≠ 0:=by
 by_contra! h
 obtain ⟨v,J⟩:=exists_apply_ne_zero hf;apply bQ (g v/f v);apply acs;intro x
 have t:f (x - (f x/f v)• v)=0:=by
  simp only [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ J,sub_self]
 have o:=h _ t
 simp only [map_sub,map_smul,smul_eq_mul] at o;change g x=(g v/f v)*f x
 calc
  g x=(f x/f v)*g v:=sub_eq_zero.mp o
  _=_:=by ring
section FiniteFamily
variable [Fintype ι]
theorem qu (aB:ι->aao Real E) (a6:∀i,aB i ≠ 0):
  ∃γ:E,∀i,aB i γ ≠ 0:=
 Module.Dual.exists_forall_ne_zero_of_forall_exists aB (λ i=>exists_apply_ne_zero (a6 i))
theorem x9 (aB:ι->aao Real E)
  (a6:∀i,aB i ≠ 0)
  (bP:Pairwise (λ i j=>∀c:Real,aB j ≠ c • aB i)) (i:ι):
  ∃w:E,aB i w=0/\∀j,j ≠ i->aB j w ≠ 0:=by
 let J:={j:ι//j ≠ i}
 have o (j:J):∃x∈LinearMap.ker (aB i),aB j.1 x ≠ 0:=by
  obtain ⟨x,hx,t⟩:=DJ (a6 i) (bP (Ne.symm j.2));exact ⟨x,hx,t⟩
 obtain ⟨w,hw,O⟩:=Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
  (LinearMap.ker (aB i)) (λ j:J=>aB j.1) o
 exact ⟨w,hw,λ j hj=>O ⟨j,hj⟩⟩
variable [DecidableEq ι]
def jv (aB:ι->aao Real E) (W:ι->E) (i:ι):Real:=
 ∏ j∈Finset.univ.erase i, |aB i (W j)|
structure gG (aB:ι->aao Real E) (ao:ι->Real) where
 base:ι->E
 slope:ι->E
 diagonal:∀i,aB i (base i)=0
 off_diagonal:∀i j,i ≠ j->aB i (base j)≠ 0
 slope_diagonal:∀i,aB i (slope i)=ao i/jv aB base i
theorem IE (aB:ι->aao Real E) (a6:∀i,aB i ≠ 0)
  (bP:Pairwise (λ i j=>∀c:Real,aB j ≠ c • aB i)) (ao:ι->Real):
  Nonempty (gG aB ao):=by
 choose W hdiag dy using x9 aB a6 bP
 choose V hV using λ i=>linearForm_surjective (a6 i)
  (ao i/jv aB W i)
 exact ⟨⟨W,V,hdiag,λ i j o=>dy j i o,hV⟩⟩
namespace gG
variable {aB:ι->aao Real E} {ao:ι->Real}
lemma rW (F:gG aB ao) (i:ι):
  0< jv aB F.base i:=by
 apply Finset.prod_pos;intro j hj;exact abs_pos.mpr (F.off_diagonal i j (Ne.symm (Finset.ne_of_mem_erase hj)))
def Rm (F:gG aB ao) (τ:Real) (j:ι):E:=
 F.base j+τ • F.slope j
def product (F:gG aB ao) (τ:Real) (i:ι):Real:=
 ∏ j, |aB i (F.Rm τ j)|
lemma Vd (F:gG aB ao) (ht:∀i,0< ao i)
  (i:ι) {τ:Real} (cy:0< τ):
  F.product τ i/τ=(ao i/jv aB F.base i)*
   ∏ j∈Finset.univ.erase i, |aB i (F.base j)+τ*aB i (F.slope j)| :=by
 have hP:=F.rW i
 have o:0< ao i/jv aB F.base i:=div_pos (ht i) hP
 simp only [product,Rm,map_add,map_smul,smul_eq_mul]
 rw [<-Finset.mul_prod_erase _ _ (Kq i),F.diagonal,F.slope_diagonal,
  zero_add,abs_mul,abs_of_pos cy,abs_of_pos o]
 field_simp [cy.ne',hP.ne']
theorem AO (F:gG aB ao) (ht:∀i,0< ao i)
  (i:ι):Tendsto (λ τ:Real=>F.product τ i/τ) (𝓝[>] 0) (𝓝 (ao i)):=by
 let G:Real->Real:=λ τ=>(ao i/jv aB F.base i)*
  ∏ j∈Finset.univ.erase i, |aB i (F.base j)+τ*aB i (F.slope j)|
 have t:Continuous G:=by dsimp [G]; fun_prop
 have o:G 0=ao i:=by
  simp only [G,zero_mul,add_zero];exact div_mul_cancel₀ _ (F.rW i).ne'
 have h:Tendsto G (𝓝[>] (0:Real)) (𝓝 (G 0)):=
  t.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
 rw [o] at h;apply h.congr'
 filter_upwards [self_mem_nhdsWithin] with τ cy
 exact (F.Vd ht i cy).symm
theorem Bh (F:gG aB ao) (ht:∀i,0< ao i)
  {δ:Real} (aw:0< δ) (bs:δ< 1):
  ∀ᶠ τ:Real in 𝓝[>] 0,0< τ/\
   (∀i j,aB i (F.Rm τ j)≠ 0)/\
   ∀i,(1 - δ)*τ*ao i<=F.product τ i/\
    F.product τ i<=(1+δ)*τ*ao i:=by
 have o (i:ι):∀ᶠ τ:Real in 𝓝[>] 0,
   (1 - δ)*ao i< F.product τ i/τ/\
   F.product τ i/τ< (1+δ)*ao i:=by
  exact (F.AO ht i).eventually
   (Ioo_mem_nhds (by nlinarith only [mul_pos aw (ht i)])
    (by nlinarith only [mul_pos aw (ht i)]))
 have O:∀ᶠ τ:Real in 𝓝[>] 0,∀i,(1 - δ)*ao i< F.product τ i/τ/\
   F.product τ i/τ< (1+δ)*ao i:=Filter.eventually_all.2 o
 filter_upwards [O,self_mem_nhdsWithin] with τ hrows cy
 have t (i:ι):(1 - δ)*τ*ao i<=F.product τ i/\
   F.product τ i<=(1+δ)*τ*ao i:=by
  constructor
  ·
   have h:=(le_div_iff₀ cy).mp (hrows i).1.le
   nlinarith only [h]
  ·
   have h:=(div_le_iff₀ cy).mp (hrows i).2.le
   nlinarith only [h]
 refine ⟨cy,?_,t⟩;intro i j J
 have aQ:0< F.product τ i:=
  (mul_pos (mul_pos (sub_pos.mpr bs) cy) (ht i)).trans_le (t i).1
 have aN:F.product τ i=0:=
  Finset.prod_eq_zero (Kq j) (by rw [J,abs_zero])
 exact aQ.ne' aN
theorem tw (F:gG aB ao)
  (ht:∀i,0< ao i) {δ:Real} (aw:0< δ) (bs:δ< 1):
  ∃τ:Real,0< τ/\(∀i j,aB i (F.Rm τ j)≠ 0)/\
   ∀i,(1 - δ)*τ*ao i<=F.product τ i/\
    F.product τ i<=(1+δ)*τ*ao i:=
 (F.Bh ht aw bs).exists
end gG
theorem DK (aB:ι->aao Real E) (a6:∀i,aB i ≠ 0)
  (bP:Pairwise (λ i j=>∀c:Real,aB j ≠ c • aB i))
  (ao:ι->Real) (ht:∀i,0< ao i) {δ:Real} (aw:0< δ) (bs:δ< 1):
  ∃(τ:Real) (W:ι->E),0< τ/\(∀i j,aB i (W j)≠ 0)/\
   ∀i,(1 - δ)*τ*ao i<=(∏ j, |aB i (W j)|)/\
    (∏ j, |aB i (W j)|)<=(1+δ)*τ*ao i:=by
 obtain ⟨F⟩:=IE aB a6 bP ao;obtain ⟨τ,t,o,J⟩:=F.tw ht aw bs;exact ⟨τ,F.Rm τ,t,o,J⟩
theorem rP (aB:ι->aao Real E)
  (a6:∀i,aB i ≠ 0)
  (bP:Pairwise (λ i j=>∀c:Real,aB j ≠ c • aB i))
  (weight:ι->Real) (hw:∀i,0< weight i) {δ:Real} (aw:0< δ) (bs:δ< 1):
  ∃(γ:E) (τ:Real) (W:ι->E),(∀i,aB i γ ≠ 0)/\0< τ/\
   (∀i j,aB i (W j)≠ 0)/\
   ∀i,(1 - δ)*τ*(weight i/ |aB i γ|)<=(∏ j, |aB i (W j)|)/\
    (∏ j, |aB i (W j)|)<=(1+δ)*τ*(weight i/ |aB i γ|):=by
 obtain ⟨γ,o⟩:=qu aB a6
 obtain ⟨τ,W,J,t,O⟩:=DK aB a6 bP
  (λ i=>weight i/ |aB i γ|) (λ i=>div_pos (hw i) (abs_pos.mpr (o i))) aw bs
 exact ⟨γ,τ,W,o,J,t,O⟩
end FiniteFamily
section DotProducts
variable {d:Type*} [Fintype d]
def dotForm (s:d->Real):aao Real (d->Real) where
 toFun x:=dotProduct s x
 map_add' x y:=dotProduct_add s x y
 map_smul' c x:=dotProduct_smul c s x
@[simp] lemma dotForm_apply (s x:d->Real):dotForm s x=dotProduct s x:=rfl
lemma dotForm_injective:Xi (dotForm (d:=d)):=by
 intro s t h
 exact dotProduct_eq s t (λ x=>LinearMap.congr_fun h x)
@[simp] lemma WZ:dotForm (0:d->Real)=0:=by
 ext x;exact zero_dotProduct x
@[simp] lemma W0 (c:Real) (s:d->Real):dotForm (c • s)=c • dotForm s:=by
 ext x;exact smul_dotProduct c s x
lemma dotForm_ne_zero {s:d->Real} (hs:s ≠ 0):dotForm s ≠ 0:=by
 intro h;apply hs;apply dotForm_injective;simpa only [WZ] using h
theorem zS [Fintype ι] [DecidableEq ι]
  (s:ι->d->Real) (hs:∀i,s i ≠ 0)
  (bP:Pairwise (λ i j=>∀c:Real,s j ≠ c • s i))
  (weight:ι->Real) (hw:∀i,0< weight i) {δ:Real} (aw:0< δ) (bs:δ< 1):
  ∃(γ:d->Real) (τ:Real) (W:ι->d->Real),
   (∀i,dotProduct (s i) γ ≠ 0)/\0< τ/\
   (∀i j,dotProduct (s i) (W j)≠ 0)/\
   ∀i,(1 - δ)*τ*(weight i/ |dotProduct (s i) γ|)<=
     (∏ j, |dotProduct (s i) (W j)|)/\
    (∏ j, |dotProduct (s i) (W j)|)<=
     (1+δ)*τ*(weight i/ |dotProduct (s i) γ|):=by
 have o:Pairwise (λ i j=>∀c:Real,dotForm (s j)≠ c • dotForm (s i)):=by
  intro i j t c h;apply bP t c;apply dotForm_injective;rw [W0];exact h
 exact rP (λ i=>dotForm (s i))
  (λ i=>dotForm_ne_zero (hs i)) o weight hw aw bs
end DotProducts
end aR.Balance
end
noncomputable section
open scoped BigOperators ComplexConjugate
namespace aR.Boxes
def eJ {n:Nat} (s:Seed.cO n):Fin n->Real:=λ i=>s i
lemma El {n:Nat}:Xi (@eJ n):=by
 intro s t h;funext i
 have hi:=congrFun h i
 dsimp [eJ] at hi;exact_mod_cast hi
@[simp] lemma XH (n:Nat):eJ (0:Seed.cO n)=0:=by
 ext i;simp [eJ]
@[simp] lemma Qn {n:Nat} (s:Seed.cO n):
  eJ (-s)= -eJ s:=by
 ext i;simp [eJ]
lemma JQ {n:Nat} {s:Seed.cO n} (hs:s ≠ 0):
  eJ s ≠ 0:=by
 intro h;apply hs;apply El;simpa using h
def projection {n:Nat} (s:Seed.cO n) (v:Fin n->Real):Real:=
 dotProduct (eJ s) v
@[simp] lemma kq {n:Nat} (s:Seed.cO n) (v:Fin n->Real):
  projection (-s) v= -projection s v:=by
 simp only [projection,Qn,neg_dotProduct]
structure ProjectionData (n:Nat) (δ:Real) where
 representatives:Finset (Seed.cO n)
 gamma:Fin n->Real
 tau:Real
 vectors:representatives->Fin n->Real
 tau_pos:0< tau
 gamma_ne:∀s∈(Seed.bF n).coeff.support,projection s gamma ≠ 0
 vectors_ne:∀s∈(Seed.bF n).coeff.support,∀i,projection s (vectors i)≠ 0
 product_bounds:∀s∈(Seed.bF n).coeff.support,
  (1 - δ)*tau*(‖(Seed.bF n).coeff s‖^2/ |projection s gamma|)<=
    ∏ i, |projection s (vectors i)| /\
   (∏ i, |projection s (vectors i)|)<=
    (1+δ)*tau*(‖(Seed.bF n).coeff s‖^2/ |projection s gamma|)
theorem KB (n:Nat) {δ:Real} (aw:0< δ) (bs:δ< 1):
  Nonempty (ProjectionData n δ):=by
 classical
 let S:=(Seed.bF n).coeff.support
 have hI (s:S):eJ s.val ≠ 0:=
  JQ (Seed.dY n s.property).ne_zero
 obtain ⟨o,J⟩:=Balance.qu
  (λ s:S=>Balance.dotForm (eJ s.val))
  (λ s=>Balance.dotForm_ne_zero (hI s))
 change∀s:S,projection s.val o ≠ 0 at J
 let R:Finset (Seed.cO n):=S.filter (λ s=>0< projection s o)
 have hR (r:R):r.val∈S/\0< projection r.val o:=Finset.mem_filter.mp r.property
 have bP:Pairwise (λ r t:R=>∀c:Real,
   eJ t.val ≠ c • eJ r.val):=by
  intro r t ai c he
  have ab (i:Fin n):(t.val i:Real)=c*(r.val i:Real):=congrFun he i
  rcases Seed.jX.yF
   (Seed.dY n (hR t).1)
   (Seed.dY n (hR r).1) ab with fn | fn
  ·
   exact ai (aal fn.symm)
  ·
   have ht:=(hR t).2
   rw [fn,kq] at ht;linarith only [ht,(hR r).2]
 have ae (r:R):eJ r.val ≠ 0:=hI ⟨r.val,(hR r).1⟩
 have hb (r:R):0< ‖(Seed.bF n).coeff r.val‖^2:=
  sq_pos_of_pos (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp (hR r).1))
 obtain ⟨γ,τ,W,ac,cy,hW,be⟩:=Balance.zS
  (λ r:R=>eJ r.val) ae bP
  (λ r=>‖(Seed.bF n).coeff r.val‖^2) hb aw bs
 change∀r:R,projection r.val γ ≠ 0 at ac;change∀r i:R,projection r.val (W i)≠ 0 at hW
 change∀r:R,
  (1 - δ)*τ*(‖(Seed.bF n).coeff r.val‖^2/ |projection r.val γ|)<=
   (∏ i, |projection r.val (W i)|)/\
  (∏ i, |projection r.val (W i)|)<=
   (1+δ)*τ*(‖(Seed.bF n).coeff r.val‖^2/ |projection r.val γ|) at be
 have cg (s:Seed.cO n) (hs:s∈S):
   ∃r:R,s=r.val\/s= -r.val:=by
  by_cases hp:0< projection s o
  ·
   exact ⟨⟨s,Finset.mem_filter.mpr ⟨hs,hp⟩⟩,Or.inl rfl⟩
  ·
   have hn:projection s o< 0:=lt_of_le_of_ne (not_lt.mp hp) (J ⟨s,hs⟩)
   refine ⟨⟨-s,Finset.mem_filter.mpr ⟨Seed.wT hs,?_⟩⟩,Or.inr ?_⟩
   ·
    simpa only [kq] using neg_pos.mpr hn
   ·
    simp
 refine ⟨⟨R,γ,τ,W,cy,?_,?_,?_⟩⟩
 ·
  intro s hs;obtain ⟨r,O | O⟩:=cg s hs
  ·
   rw [O];exact ac r
  ·
   rw [O,kq];exact neg_ne_zero.mpr (ac r)
 ·
  intro s hs i;obtain ⟨r,O | O⟩:=cg s hs
  ·
   rw [O];exact hW r i
  ·
   rw [O,kq];exact neg_ne_zero.mpr (hW r i)
 ·
  intro s hs;obtain ⟨r,O | O⟩:=cg s hs
  ·
   rw [O];exact be r
  ·
   rw [O]
   simpa only [kq,abs_neg,Seed.qQ,aag]
    using be r
end aR.Boxes
end
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace aR.Boxes
variable {n:Nat} {I:Type*} [Fintype I]
abbrev dQ (n:Nat):=↥(Seed.bF n).coeff.support
abbrev SH (W:I->Fin n->Real) (j:Nat) (s:dQ n):=
 (i:I)->↥(vZ (projection s.val (W i)) j)
abbrev bT (W:I->Fin n->Real) (j:Nat):=
 (s:dQ n)× SH W j s
instance YB (W:I->Fin n->Real) (j:Nat) (s:dQ n):
  Fintype (SH W j s):=by
 classical
 unfold SH
 infer_instance
instance Yn (W:I->Fin n->Real) (j:Nat):Fintype (bT W j):=by
 classical
 unfold bT
 infer_instance
def bD (W:I->Fin n->Real) (j:Nat) (a:bT W j):(Fin n ⊕ I)->Int:=
 ZG a.1.val (λ i=>(a.2 i).val)
def cD (W:I->Fin n->Real) (j:Nat) (c:Real->Int->Complex)
  (a:bT W j):Complex:=
 (Seed.bF n).coeff a.1.val*∏ i,c (projection a.1.val (W i)) (a.2 i).val
def gN (W:I->Fin n->Real) (j:Nat) (c:Real->Int->Complex):
  C(UnitAddTorus (Fin n ⊕ I),Complex):=
 ∑ a:bT W j,cD W j c a • Rq (bD W j a)
@[simp] lemma pN (W:I->Fin n->Real) (j:Nat) (c:Real->Int->Complex)
  (x:UnitAddTorus (Fin n ⊕ I)):
  gN W j c x=∑ a:bT W j,
   cD W j c a*Rq (bD W j a) x:=by
 simp [gN,smul_eq_mul]
omit [Fintype I] in
lemma r7 (W:I->Fin n->Real) (j:Nat):
  Xi (bD W j):=by
 rintro ⟨s,u⟩ ⟨t,v⟩ h
 have o:s=t:=aal (funext (λ i=>congrFun h (Sum.inl i)))
 cases o;congr 1;funext i;exact aal (congrFun h (Sum.inr i))
omit [Fintype I] in
lemma CZ {W:I->Fin n->Real} {j:Nat}
  (a b:bT W j) {r:Real}
  (aj:∀i,(bD W j a i:Real)=r*(bD W j b i:Real)):
  bD W j a=bD W j b\/
   bD W j a= -bD W j b:=by
 have o:=Seed.jX.y3
  (Seed.dY n a.1.property)
  (Seed.dY n b.1.property) (λ i=>aj (Sum.inl i))
 rcases o with hr | hr
 ·
  left;funext i
  have h:=aj i
  rw [hr,one_mul] at h;exact_mod_cast h
 ·
  right;funext i
  have h:=aj i
  rw [hr,neg_one_mul] at h;exact_mod_cast h
lemma DB (W:I->Fin n->Real) (j:Nat) (a:bT W j)
  (x:UnitAddTorus (Fin n ⊕ I)):
  Rq (bD W j a) x=
   Rq a.1.val (λ i=>x (Sum.inl i))*
    ∏ i,fourier (a.2 i).val (x (Sum.inr i)):=by
 simp only [Rq,aaY,Fintype.prod_sum_type,
  bD,abk,abj]
lemma zY (W:I->Fin n->Real) (j:Nat) (c:Real->Int->Complex)
  (x:UnitAddTorus (Fin n ⊕ I)):
  gN W j c x=∑ s:dQ n,
   (Seed.bF n).coeff s.val*Rq s.val (λ i=>x (Sum.inl i))*
    ∏ i,factor (projection s.val (W i)) j (c (projection s.val (W i))) (x (Sum.inr i)):=by
 classical
 rw [pN,Fintype.sum_sigma];apply UG rfl;intro s _;simp only [cD,DB,z9]
 simp_rw [<-Zm (vZ _ _) (λ k=>c _ k*fourier k _)]
 rw [abG,Nk];apply UG rfl;intro u _;rw [ZO];ring
def s8 (W:I->Fin n->Real) (j:Nat) (s:dQ n):Real:=
 ∏ i,(aE.count (projection s.val (W i)) j:Real)
lemma Rd (W:I->Fin n->Real) (j:Nat) (s:dQ n):0< s8 W j s:=by
 apply Finset.prod_pos;intro i _;exact_mod_cast (lt_of_lt_of_le XG (aE.count_pos _ _))
lemma Xq (W:I->Fin n->Real) (j:Nat) (s:dQ n):
  (y9 (SH W j s):Real)=s8 W j s:=by
 classical
 have t:y9 (SH W j s)=
   ∏ i,y9 ↥(vZ (projection s.val (W i)) j):=
  Fintype.card_pi
 rw [t,Nat.cast_prod];apply abD rfl;intro i _
 have o:y9 ↥(vZ (projection s.val (W i)) j)=
   (vZ (projection s.val (W i)) j).card:=abH _
 have he:=o.trans (bC.D6 (projection s.val (W i)) j)
 exact_mod_cast he
lemma y4 (W:I->Fin n->Real) (j:Nat) (c:Real->Int->Complex)
  (hc:∀s:dQ n,∀i k,k∈vZ (projection s.val (W i)) j->
   ‖c (projection s.val (W i)) k‖=1/xG (aE.count (projection s.val (W i)) j))
  (a:bT W j):
  ‖cD W j c a‖=‖(Seed.bF n).coeff a.1.val‖/xG (s8 W j a.1):=by
 rw [cD,norm_mul,norm_prod];simp_rw [hc a.1 _ _ (a.2 _).property];rw [ab1];simp only [acM,one_div]
 rw [s8,Real.sqrt_prod _ (λ i _=>VO _)]
 ring
lemma Ja (W:I->Fin n->Real) (j:Nat) (c:Real->Int->Complex)
  (hc:∀s:dQ n,∀i k,k∈vZ (projection s.val (W i)) j->
   ‖c (projection s.val (W i)) k‖=1/xG (aE.count (projection s.val (W i)) j))
  (a:bT W j):cD W j c a ≠ 0:=by
 apply norm_pos_iff.mp;rw [y4 W j c hc]
 exact div_pos (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp a.1.property))
  (Real.sqrt_pos.mpr (Rd W j a.1))
def gX (W:I->Fin n->Real) (j:Nat) (a:bT W j):bT W j:=
 ⟨⟨-a.1.val,Seed.wT a.1.property⟩,
  λ i=>⟨-(a.2 i).val,by simpa only [kq,Xy,Jb]
   using (a.2 i).property⟩⟩
omit [Fintype I] in
lemma gW (W:I->Fin n->Real) (j:Nat) (a:bT W j):
  bD W j (gX W j a)= -bD W j a:=by
 funext i
 cases i<;>rfl
omit [Fintype I] in
lemma jP (W:I->Fin n->Real) (j:Nat):V6 (gX W j):=by
 intro a;apply r7 W j;rw [gW,gW,neg_neg]
lemma uL (W:I->Fin n->Real) (j:Nat) (c:Real->Int->Complex)
  (hc:∀β k,c (-β) (-k)=conj (c β k)) (a:bT W j):
  cD W j c (gX W j a)=conj (cD W j c a):=by
 simp only [cD,gX,Seed.qQ,kq,
  hc,map_mul,map_prod]
lemma P9 (W:I->Fin n->Real) (j:Nat) (c:Real->Int->Complex)
  (hc:∀β k,c (-β) (-k)=conj (c β k)) (x:UnitAddTorus (Fin n ⊕ I)):
  conj (gN W j c x)=gN W j c x:=by
 rw [pN,map_sum]
 have he (a:bT W j):
   conj (cD W j c a*Rq (bD W j a) x)=
    cD W j c (gX W j a)*
     Rq (bD W j (gX W j a)) x:=by
  rw [uL W j c hc,gW,ab9,map_mul]
 simp_rw [he]
 exact (jP W j).bijective.sum_comp
  (λ a=>cD W j c a*Rq (bD W j a) x)
lemma V0 (β:Real) (j:Nat):(0:Int)∈vZ β j:=by
 rw [vQ,ab6]
 constructor<;>omega
def X9 (W:I->Fin n->Real) (j:Nat) (s:dQ n):bT W j:=
 ⟨s,λ _i=>⟨0,V0 _ _⟩⟩
omit [Fintype I] in
lemma Om (W:I->Fin n->Real) (j:Nat)
  (hseed:∃s t:dQ n,
   ¬∃r:Real,∀i,(s.val i:Real)=r*(t.val i:Real)):
  ∃a b:bT W j,
   ¬∃r:Real,∀i,(bD W j a i:Real)=r*(bD W j b i:Real):=by
 obtain ⟨s,t,J⟩:=hseed;refine ⟨X9 W j s,X9 W j t,?_⟩;rintro ⟨r,o⟩
 exact J ⟨r,λ i=>o (Sum.inl i)⟩
end aR.Boxes
end
noncomputable section
open scoped BigOperators ComplexConjugate
namespace aR.Boxes
lemma Oz {D:Type*} [Fintype D] (s:D->Int) (t:D->Real):
  Rq s (λ i=>(t i:UnitAddCircle))=
   VT (Ro*((2*RJ*(∑ i,(s i:Real)*t i):Real):Complex)):=by
 simp only [Rq,aaY,fourier_coe_apply,
  acC,div_one]
 rw [<-Complex.exp_sum];congr 1;push_cast;simp only [Nk];apply UG rfl;intro i _;ring
lemma N5 {D:Type*} [Fintype D] (s:D->Int)
  (x y:UnitAddTorus D):
  Rq s (x+y)=Rq s x*Rq s y:=by
 simp only [Rq,aaY,Pi.add_apply,fourier_apply,
  smul_add,AddCircle.toCircle_add,Circle.coe_mul,ZO]
lemma Qo {n:Nat} {I:Type*} [Fintype I]
  (W:I->Fin n->Real) (s:Seed.cO n) (t:I->Real) (w T:Real):
  (∏ i,cQ.e8 w (2*RJ*projection s (W i)*T) (t i))=
   (∏ i,(cQ.value w (t i):Complex))*Rq s
    (λ k=>((T/2*(∑ i,W i k*t i^2):Real):UnitAddCircle)):=by
 have o:(∑ i,projection s (W i)*t i^2)=
   ∑ k,(s k:Real)*(∑ i,W i k*t i^2):=by
  simp only [projection,dotProduct,eJ,Zu,Nk];rw [aai];apply UG rfl;intro k _;apply UG rfl;intro i _;ring
 have J:(∑ i,2*RJ*projection s (W i)*T*t i^2/2)=
   2*RJ*(∑ k,(s k:Real)*(T/2*(∑ i,W i k*t i^2))):=by
  calc
   _=(RJ*T)*(∑ i,projection s (W i)*t i^2):=by
    rw [Nk];apply UG rfl;intro i _;ring
   _=_:=by
    rw [o];simp only [Nk];apply UG rfl;intro k _;ring
 simp only [cQ.e8,ZO];rw [Oz,<-Complex.exp_sum];congr 2
 simpa only [Complex.ofReal_sum,Nk] using
  congrArg (λ r:Real=>Ro*(r:Complex)) J
variable {n:Nat} {I:Type*} [Fintype I]
def oC (W:I->Fin n->Real) (j:Nat) (hj:1<=j)
  (x:UnitAddTorus (Fin n ⊕ I)):Complex:=
 ∑ s:dQ n,(Seed.bF n).coeff s.val*
  Rq s.val (λ k=>x (Sum.inl k))*
   ∏ i,bC.jo (projection s.val (W i)) j hj (x (Sum.inr i))
set_option maxRecDepth 50000 in
lemma Ep (W:I->Fin n->Real) (j:Nat) (hj:1<=j)
  (x:UnitAddTorus (Fin n ⊕ I)):‖oC W j hj x‖<=1:=by
 let t:I->Real:=λ i=>aaH 1 (-1/2) (x (Sum.inr i))
 let v:UnitAddTorus (Fin n):=λ k=>
  (((j:Real)^1000/2*(∑ i,W i k*t i^2):Real):UnitAddCircle)
 let y:UnitAddTorus (Fin n):=λ k=>x (Sum.inl k)
 let amp:Complex:=∏ i,(cQ.value (1/(8*(j:Real))) (t i):Complex)
 have o (s:dQ n) (i:I):
   bC.jo (projection s.val (W i)) j hj (x (Sum.inr i))=
    cQ.e8 (1/(8*(j:Real)))
     (2*RJ*projection s.val (W i)*(j:Real)^1000) (t i):=rfl
 have O:(∑ s:dQ n,(Seed.bF n).coeff s.val*
   Rq s.val (y+v))=(Seed.gR n (y+v):Complex):=by
  rw [Seed.zF]
  exact Zm (Seed.bF n).coeff.support
   (λ k=>(Seed.bF n).coeff k*Rq k (y+v))
 have he:oC W j hj x=amp*(Seed.gR n (y+v):Complex):=by
  rw [<-O]
  unfold oC
  simp_rw [o,Qo];rw [Nk];apply UG rfl;intro s _;rw [N5]
  change _=amp*((Seed.bF n).coeff s.val*
   (Rq s.val y*Rq s.val v))
  dsimp [amp,y,v];ring
 have J:‖amp‖<=1:=by
  rw [show amp=∏ i,(cQ.value (1/(8*(j:Real))) (t i):Complex) from rfl,norm_prod]
  calc
   _<=∏ _i:I,(1:Real):=by
    apply ac2 (λ i _=>norm_nonneg _)
    intro i _
    have h:=cQ.value_bounds (cQ.fO hj).1
     (cQ.fO hj).2 (t i)
    simpa only [VN,SK,abs_of_nonneg h.1] using h.2
   _=1:=by simp
 rw [he,norm_mul,VN,SK]
 exact (mul_le_mul J (Seed.iW n (y+v))
  (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
lemma O8 {K:Type*} [Fintype K] (f g:K->Complex) {α:Real}
  (eM:0<=α) (dT:α<=1) (hg:∀i,‖g i‖<=1)
  (i5:∀i,‖f i - g i‖<=α):
  ‖(∏ i,f i) - ∏ i,g i‖<=(y9 K:Real)*2^y9 K*α:=by
 classical
 have hf (i:K):‖f i‖<=2:=by
  have h:‖f i‖<=‖f i - g i‖+‖g i‖:=by
   simpa using norm_add_le (f i - g i) (g i)
  linarith only [h,hg i,i5 i,dT]
 have t (S:Finset K):‖∏ i∈S,f i‖<=(2:Real)^S.card:=by
  rw [norm_prod]
  calc
   _<=∏ _i∈S,(2:Real):=ac2 (λ i _=>norm_nonneg _) (λ i _=>hf i)
   _=_:=by simp
 have o (S:Finset K):
   ‖(∏ i∈S,f i) - ∏ i∈S,g i‖<=(S.card:Real)*2^S.card*α:=by
  induction S using ac3 with
  | empty=>simp
  | @insert a S ha ih=>
   rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.card_insert_of_notMem ha]
   have he:f a*(∏ i∈S,f i) - g a*(∏ i∈S,g i)=
     (f a - g a)*(∏ i∈S,f i)+g a*((∏ i∈S,f i) - ∏ i∈S,g i):=by ring
   rw [he]
   calc
    _<=‖(f a - g a)*(∏ i∈S,f i)‖+
      ‖g a*((∏ i∈S,f i) - ∏ i∈S,g i)‖:=norm_add_le _ _
    _=‖f a - g a‖*‖∏ i∈S,f i‖+
      ‖g a‖*‖(∏ i∈S,f i) - ∏ i∈S,g i‖:=by rw [norm_mul,norm_mul]
    _<=α*2^S.card+1*((S.card:Real)*2^S.card*α):= add_le_add (mul_le_mul (i5 a) (t S) (norm_nonneg _) eM)
      (mul_le_mul (hg a) ih (norm_nonneg _) zero_le_one)
    _<=_:=by
     rw [pow_succ];push_cast
     have hp:0<=((S.card:Real)+1)*2^S.card*α:=by positivity
     nlinarith only [hp]
 simpa using o Zt
def jI (n:Nat) (I:Type*) [Fintype I]:Real:=
 (∑ s:dQ n,‖(Seed.bF n).coeff s.val‖)*
  ((y9 I:Real)*2^y9 I)
lemma Pz (n:Nat) (I:Type*) [Fintype I]:0<=jI n I:=by
 unfold jI
 positivity
lemma Pq (n:Nat) (I:Type*) [Fintype I] {δ:Real} (aw:0< δ):
  ∃α:Real,0< α/\α<=1/\jI n I*α<=δ:=by
 have t:=Pz n I
 have o:0< jI n I+1:=by linarith
 refine ⟨min 1 (δ/(jI n I+1)),lt_min zero_lt_one (div_pos aw o),min_le_left _ _,?_⟩
 calc
  _<=jI n I*(δ/(jI n I+1)):=
   mul_le_mul_of_nonneg_left (min_le_right _ _) t
  _<=δ:=by
   rw [<-mul_div_assoc,div_le_iff₀ o];nlinarith only [aw]
lemma Oq (W:I->Fin n->Real) (j:Nat) (hj:1<=j)
  (c:Real->Int->Complex) {α:Real} (eM:0<=α) (dT:α<=1)
  (hc:∀s:dQ n,∀i,
   ‖factor (projection s.val (W i)) j (c (projection s.val (W i))) -
    bC.jo (projection s.val (W i)) j hj‖<=α)
  (x:UnitAddTorus (Fin n ⊕ I)):
  ‖gN W j c x - oC W j hj x‖<=jI n I*α:=by
 rw [zY,oC,<-Ww]
 calc
  _<=∑ s:dQ n,
    ‖(Seed.bF n).coeff s.val*Rq s.val (λ k=>x (Sum.inl k))*
     (∏ i,factor (projection s.val (W i)) j (c (projection s.val (W i))) (x (Sum.inr i))) -
     (Seed.bF n).coeff s.val*Rq s.val (λ k=>x (Sum.inl k))*
     (∏ i,bC.jo (projection s.val (W i)) j hj (x (Sum.inr i)))‖:=
   norm_sum_le _ _
  _<=∑ s:dQ n,‖(Seed.bF n).coeff s.val‖*
    ((y9 I:Real)*2^y9 I*α):=by
   apply S6;intro s _;rw [<-mul_sub,norm_mul,norm_mul,Seed.Ou,mul_one];apply mul_le_mul_of_nonneg_left _ (norm_nonneg _);apply O8 _ _ eM dT
   ·
    intro i;exact bC.OH _ _ hj _
   ·
    intro i
    exact ((factor (projection s.val (W i)) j (c (projection s.val (W i))) -
     bC.jo (projection s.val (W i)) j hj).norm_coe_le_norm
      (x (Sum.inr i))).trans (hc s i)
  _=jI n I*α:=by rw [<-Zu]; simp only [jI]; ring
lemma Ka (W:I->Fin n->Real) (j:Nat) (hj:1<=j)
  (c:Real->Int->Complex) {α δ:Real} (eM:0<=α) (dT:α<=1)
  (a8:jI n I*α<=δ)
  (hc:∀s:dQ n,∀i,
   ‖factor (projection s.val (W i)) j (c (projection s.val (W i))) -
    bC.jo (projection s.val (W i)) j hj‖<=α)
  (x:UnitAddTorus (Fin n ⊕ I)):‖gN W j c x‖<=1+δ:=by
 have h:=norm_add_le (gN W j c x - oC W j hj x) (oC W j hj x)
 simp only [sub_add_cancel] at h
 have he:=Oq W j hj c eM dT hc x
 have o:=Ep W j hj x
 linarith only [h,he,o,a8]
end aR.Boxes
end
noncomputable section
open Filter Set
open scoped BigOperators Topology
namespace aR.Xz
set_option maxRecDepth 50000 in
lemma E9 (β:Real):
  Tendsto (λ j:Nat=>(aE.count β j:Real)/(j:Real)^1000)
   atTop (𝓝 |β|):=by
 have J:=jh.eD (1:Real)
  (k:=1000) (by norm_num)
 have O:Tendsto (λ j:Nat=> |β| - 1/(j:Real)^1000) atTop (𝓝 |β|):=by
  simpa using tendsto_const_nhds.sub J
 have dU:Tendsto (λ j:Nat=> |β| +1/(j:Real)^1000) atTop (𝓝 |β|):=by
  simpa using tendsto_const_nhds.add J
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' O dU
 ·
  filter_upwards [eventually_ge_atTop (1:Nat)] with j hj
  have t:(0:Real)< j:=by exact_mod_cast (lt_of_lt_of_le XG hj)
  have hp:0< (j:Real)^1000:=pow_pos t _
  have o:=(aE.Nh β j).le
  unfold aE.scale at o
  apply (le_div_iff₀ hp).mpr
  calc
   (|β| - 1/(j:Real)^1000)*(j:Real)^1000= |β| *(j:Real)^1000-1:=by
    field_simp
   _<=_:=o
 ·
  filter_upwards [eventually_ge_atTop (1:Nat)] with j hj
  have t:(0:Real)< j:=by exact_mod_cast (lt_of_lt_of_le XG hj)
  have hp:0< (j:Real)^1000:=pow_pos t _
  have o:=aE.Nd β j
  unfold aE.scale at o
  apply (div_le_iff₀ hp).mpr
  calc
   _<= |β| *(j:Real)^1000+1:=o
   _=(|β|+1/(j:Real)^1000)*(j:Real)^1000:=by field_simp
set_option maxRecDepth 50000 in
lemma tj {ι:Type*} [Fintype ι] (β:ι->Real):
  Tendsto (λ j:Nat=>(∏ i,(aE.count (β i) j:Real))/
   ((j:Real)^1000)^y9 ι) atTop (𝓝 (∏ i, |β i|)):=by
 have h:=tendsto_finsetProd (Zt:Finset ι)
  (λ i _=>E9 (β i))
 simpa only [ab1,adl,Xm] using h
set_option maxRecDepth 50000 in
lemma tB {ι:Type*} [Fintype ι]
    (β:ι->Real) (aX:∀i,β i ≠ 0) {δ:Real} (aw:0< δ):
    ∀ᶠ j:Nat in atTop,
      (1-δ)*((j:Real)^1000)^y9 ι*(∏ i, |β i|)<=
        (∏ i,(aE.count (β i) j:Real))/\
      (∏ i,(aE.count (β i) j:Real))<=
        (1+δ)*((j:Real)^1000)^y9 ι*(∏ i, |β i|):=by
  have hP:0< ∏ i, |β i| :=Finset.prod_pos (λ i _=>abs_pos.mpr (aX i))
  have t:=(tj β).eventually
    (Ioo_mem_nhds (by nlinarith only [mul_pos aw hP]:
        (1-δ)*(∏ i, |β i|)< ∏ i, |β i|)
      (by nlinarith only [mul_pos aw hP]:
        (∏ i, |β i|)< (1+δ)*(∏ i, |β i|)))
  filter_upwards [t,eventually_ge_atTop (1:Nat)] with j h hj
  have J:(0:Real)< j:=by exact_mod_cast (lt_of_lt_of_le XG hj)
  have hp:0< ((j:Real)^1000)^y9 ι:=pow_pos (pow_pos J _) _
  constructor
  · have o:=(le_div_iff₀ hp).mp h.1.le
    simpa only [mul_assoc,mul_comm,mul_left_comm] using o
  · have o:=(div_le_iff₀ hp).mp h.2.le
    simpa only [mul_assoc,mul_comm,mul_left_comm] using o
set_option maxRecDepth 50000 in
lemma n5 {ι κ:Type*} [Fintype ι] [Fintype κ]
  (β:κ->ι->Real) (aX:∀s i,β s i ≠ 0) {δ:Real} (aw:0< δ):
  ∀ᶠ j:Nat in atTop,∀s,
   (1-δ)*((j:Real)^1000)^y9 ι*(∏ i, |β s i|)<=
    (∏ i,(aE.count (β s i) j:Real))/\
   (∏ i,(aE.count (β s i) j:Real))<=
    (1+δ)*((j:Real)^1000)^y9 ι*(∏ i, |β s i|):=
 eventually_all.mpr λ s=>tB (β s) (aX s) aw
end aR.Xz
noncomputable section
namespace aR.s7
lemma Kk {δ:Real} (aw:0<=δ):
  (1-6*δ)*(1+δ)^3<=(1-δ)^3:=by
 have h:=mul_nonneg (by positivity:0<=2*δ^2)
  (by positivity:0<=3*δ^2+8*δ+9)
 nlinarith only [h]
lemma GO {δ:Real} (aw:0<=δ) (bs:δ<=1/100):
  (1+δ)^3<=(1+4*δ)^2*(1-δ)^2:=by
 have t:δ^2<=(1/100:Real)^2:=by nlinarith
 have o:0<=16*δ^3-25*δ^2-2*δ+3:=by
  nlinarith [pow_nonneg aw 3]
 have h:=mul_nonneg aw o
 nlinarith only [h]
lemma Qk {δ E W:Real} (aw:0< δ) (_bs:δ< 1)
  (hElo:1-δ<=E) (gB:E<=1)
  (hWlo:(1-δ)^2*E<=(1+δ)^3*W)
  (hWhi:(1+δ)*W<=E):1-6*δ<=W/\W< 1:=by
 have hp:0< (1+δ)^3:=by positivity
 have t:(1-δ)^3<=(1+δ)^3*W:=by
  have h:=mul_le_mul_of_nonneg_left hElo (sq_nonneg (1-δ))
  nlinarith only [h,hWlo]
 have o:=Kk aw.le
 constructor
 ·
  apply (mul_le_mul_iff_right₀ hp).mp;nlinarith only [t,o]
 ·
  have h:(1+δ)*W< (1+δ)*1:=by linarith
  exact (mul_lt_mul_iff_right₀ (by positivity:0< 1+δ)).mp h
lemma D4 {δ c n w:Real}
  (aw:0<=δ) (bs:δ<=1/100) (hc:0<=c) (hn:0< n) (hw:0< w)
  (cC:(1-δ)^2*c^2<=(1+δ)^3*(n*w))
  (dU:(1+δ)*(n*w)<=c^2):
  1<=c/(xG n*xG w)/\
   c/(xG n*xG w)<=1+4*δ/\
   c/(xG n*xG w)<=2:=by
 have hs:0< xG n*xG w:=
  mul_pos (Real.sqrt_pos.mpr hn) (Real.sqrt_pos.mpr hw)
 have fS:(xG n*xG w)^2=n*w:=by
  rw [mul_pow,YO hn.le,YO hw.le]
 have O:xG n*xG w<=c:=by
  have J:=mul_nonneg aw (mul_nonneg hn.le hw.le)
  nlinarith only [dU,fS,J,hs,hc]
 have hp:0< (1-δ)^2:=by
  have:0< 1-δ:=by linarith
  exact sq_pos_of_pos this
 have o:=mul_le_mul_of_nonneg_right (GO aw bs)
  (mul_nonneg hn.le hw.le)
 have iD:c^2<=(1+4*δ)^2*(n*w):=by
  apply (mul_le_mul_iff_right₀ hp).mp;nlinarith only [cC,o]
 have cK:c<=(1+4*δ)*(xG n*xG w):=by
  have aQ:0<=(1+4*δ)*(xG n*xG w):=by positivity
  have t:((1+4*δ)*(xG n*xG w))^2=
    (1+4*δ)^2*(n*w):=by rw [mul_pow,fS]
  nlinarith only [iD,aQ,t,hc]
 have dh:=(div_le_iff₀ hs).mpr cK
 exact ⟨(one_le_div hs).mpr O,dh,dh.trans (by linarith)⟩
lemma Dt {δ τ T b ρ Δ n:Real}
  (aw:0<=δ) (bs:δ< 1) (cy:0< τ) (hT:0< T)
  (cq:0< ρ)
  (hΔlo:(1-δ)*τ*(b^2/ρ)<=Δ)
  (hΔhi:Δ<=(1+δ)*τ*(b^2/ρ))
  (hnlo:(1-δ)*T*Δ<=n) (hnhi:n<=(1+δ)*T*Δ):
  (1-δ)^2*b^2<=(1+δ)^3*(n*(ρ/(τ*T*(1+δ)^3)))/\
  (1+δ)*(n*(ρ/(τ*T*(1+δ)^3)))<=b^2:=by
 have f2:0< 1+δ:=by positivity
 have J:0<=1-δ:=by linarith
 have be:0< τ*T:=mul_pos cy hT
 have bA:n*(ρ/(τ*T*(1+δ)^3))=(n*ρ/(τ*T))/(1+δ)^3:=by
  field_simp [cy.ne',hT.ne',f2.ne']
 rw [bA]
 have t:(1-δ)^2*τ*T*b^2<=n*ρ:=by
  have O:=mul_le_mul_of_nonneg_right hΔlo cq.le
  simp only [mul_assoc,div_mul_cancel₀ _ cq.ne'] at O
  have h2:=mul_le_mul_of_nonneg_left O (mul_nonneg J hT.le)
  have h3:=mul_le_mul_of_nonneg_right hnlo cq.le
  nlinarith only [h2,h3]
 have o:n*ρ<=(1+δ)^2*τ*T*b^2:=by
  have O:=mul_le_mul_of_nonneg_right hΔhi cq.le
  simp only [mul_assoc,div_mul_cancel₀ _ cq.ne'] at O
  have h2:=mul_le_mul_of_nonneg_left O (mul_nonneg f2.le hT.le)
  have h3:=mul_le_mul_of_nonneg_right hnhi cq.le
  nlinarith only [h2,h3]
 have ab:(1-δ)^2*b^2<=n*ρ/(τ*T):=by
  apply (le_div_iff₀ be).mpr;nlinarith only [t]
 have aa:n*ρ/(τ*T)<=(1+δ)^2*b^2:=by
  apply (div_le_iff₀ be).mpr;nlinarith only [o]
 constructor
 ·
  convert ab using 1;field_simp
 ·
  have he:(1+δ)*((n*ρ/(τ*T))/(1+δ)^3)=(n*ρ/(τ*T))/(1+δ)^2:=by
   field_simp
  rw [he]
  exact (div_le_iff₀ (sq_pos_of_pos f2)).mpr (by nlinarith only [aa])
end aR.s7
noncomputable section
open Filter
open scoped BigOperators ComplexConjugate Topology
namespace aR.Boxes
set_option maxRecDepth 50000 in
structure d7 {n:Nat} {δ:Real} (P:ProjectionData n δ) where
 j:Nat
 hj:1<=j
 c:Real->Int->Complex
 coherent:∀β k,c (-β) (-k)=conj (c β k)
 modulus:∀s:dQ n,∀i k,k∈vZ (projection s.val (P.vectors i)) j->
  ‖c (projection s.val (P.vectors i)) k‖=
   1/xG (aE.count (projection s.val (P.vectors i)) j)
 norm_bound:∀x,‖gN P.vectors j c x‖<=1+δ
 count_bounds:∀s:dQ n,
  (1 - δ)*((j:Real)^1000)^y9 P.representatives*
   (∏ i, |projection s.val (P.vectors i)|)<=s8 P.vectors j s/\
  s8 P.vectors j s<=(1+δ)*((j:Real)^1000)^y9 P.representatives*
   (∏ i, |projection s.val (P.vectors i)|)
theorem LZ {n:Nat} {δ:Real} (aw:0< δ) (P:ProjectionData n δ):
  Nonempty (d7 P):=by
 classical
 obtain ⟨α,eM,dT,a8⟩:=Pq n P.representatives aw
 have bt:=Xz.n5
  (λ (s:dQ n) (i:P.representatives)=>projection s.val (P.vectors i))
  (λ s i=>P.vectors_ne s.val s.property i) aw
 obtain ⟨J,hJ⟩:=eventually_atTop.mp bt
 let B:Finset Real:=Finset.univ.image
  (λ p:dQ n × P.representatives=>projection p.1.val (P.vectors p.2))
 have hB:∀β∈B,β ≠ 0:=by
  intro β aX;obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp aX;exact P.vectors_ne p.1.val p.1.property p.2
 have cB (s:dQ n) (i:P.representatives):projection s.val (P.vectors i)∈B:=
  Finset.mem_image.mpr ⟨(s,i),Kq _,rfl⟩
 obtain ⟨j,t,hj,c,o,O⟩:=E3 B hB eM J;refine ⟨⟨j,hj,c,o,?_,?_,?_⟩⟩
 ·
  intro s i k hk;exact (O _ (cB s i)).2.1 k hk
 ·
  exact Ka P.vectors j hj c eM.le dT a8
   (λ s i=>(O _ (cB s i)).2.2.le)
 ·
  exact hJ j t
namespace ProjectionData
variable {n:Nat} {δ:Real} (P:ProjectionData n δ)
set_option maxRecDepth 50000 in
def SM (j:Nat):Real:=((j:Real)^1000)^y9 P.representatives
def jO (j:Nat):Real:=P.tau*P.SM j*(1+δ)^3
def vX (j:Nat) (s:dQ n):Real:=
 |projection s.val P.gamma| /P.jO j
def oM (j:Nat):(Fin n ⊕ P.representatives)->Real:=
 ZG (λ k=>P.gamma k/P.jO j) (λ _=>0)
def bR (j:Nat) (a:bT P.vectors j):Real:=
 |∑ i,(bD P.vectors j a i:Real)*P.oM j i|
set_option maxRecDepth 50000 in
lemma Jm {j:Nat} (hj:1<=j):0< P.SM j:=by
 exact pow_pos (pow_pos (show (0:Real)<j by exact_mod_cast (lt_of_lt_of_le XG hj)) 1000) _
lemma tK (aw:0<=δ) {j:Nat} (hj:1<=j):
  0< P.jO j:=
 mul_pos (mul_pos P.tau_pos (P.Jm hj)) (pow_pos (by linarith) _)
lemma D8 (aw:0<=δ) {j:Nat} (hj:1<=j) (s:dQ n):
  0< P.vX j s:=
 div_pos (abs_pos.mpr (P.gamma_ne s.val s.property)) (P.tK aw hj)
lemma R7 (j:Nat) (a:bT P.vectors j):
  (∑ i,(bD P.vectors j a i:Real)*P.oM j i)=
   projection a.1.val P.gamma/P.jO j:=by
 rw [acW]
 simp only [bD,oM,abk,abj,
  mul_zero,aaM,add_zero]
 change (∑ i,(a.1.val i:Real)*(P.gamma i/P.jO j))=
  (∑ i,(a.1.val i:Real)*P.gamma i)/P.jO j
 rw [ab5];apply UG rfl;intro i _;ring
lemma Aa (aw:0<=δ) {j:Nat} (hj:1<=j) (a:bT P.vectors j):
  P.bR j a=P.vX j a.1:=by
 rw [bR,P.R7,abs_div,abs_of_pos (P.tK aw hj)];rfl
lemma V7 (j:Nat):
  (∑ a:bT P.vectors j,P.vX j a.1)=
   ∑ s:dQ n,s8 P.vectors j s*P.vX j s:=by
 rw [Fintype.sum_sigma];apply UG rfl;intro s _;change (∑ _y:SH P.vectors j s,P.vX j s)=_;rw [Xg,Xm,nsmul_eq_mul,Xq]
end ProjectionData
namespace d7
variable {n:Nat} {δ:Real} {P:ProjectionData n δ} (A:d7 P)
lemma nU (aw:0<=δ) (bs:δ< 1) (s:dQ n):
  (1 - δ)^2*‖(Seed.bF n).coeff s.val‖^2<=
   (1+δ)^3*(s8 P.vectors A.j s*P.vX A.j s)/\
  (1+δ)*(s8 P.vectors A.j s*P.vX A.j s)<=
   ‖(Seed.bF n).coeff s.val‖^2:=by
 exact s7.Dt aw bs P.tau_pos (P.Jm A.hj)
  (abs_pos.mpr (P.gamma_ne s.val s.property))
  (P.product_bounds s.val s.property).1 (P.product_bounds s.val s.property).2
  (A.count_bounds s).1 (A.count_bounds s).2
lemma Nm (aw:0< δ) (bs:δ< 1)
  (a0:1 - δ<=∑ s:dQ n,‖(Seed.bF n).coeff s.val‖^2):
  1 - 6*δ<=(∑ a:bT P.vectors A.j,P.bR A.j a)/\
   (∑ a:bT P.vectors A.j,P.bR A.j a)< 1:=by
 have o:(∑ s:dQ n,‖(Seed.bF n).coeff s.val‖^2)<=1:=by
  rw [Zm (Seed.bF n).coeff.support (λ s=>‖(Seed.bF n).coeff s‖^2),
   Seed.r9]
  exact (Seed.ko n).2
 simp_rw [P.Aa aw.le A.hj];rw [P.V7];apply s7.Qk aw bs a0 o
 ·
  have h:=S6 (λ s (_:s∈(Zt:Finset (dQ n)))=>
    (A.nU aw.le bs s).1)
  simpa only [Nk] using h
 ·
  have h:=S6 (λ s (_:s∈(Zt:Finset (dQ n)))=>
    (A.nU aw.le bs s).2)
  simpa only [Nk] using h
lemma nW (aw:0<=δ) (bs:δ<=1/100)
  (a:bT P.vectors A.j):
  1<=‖cD P.vectors A.j A.c a‖/xG (P.bR A.j a)/\
  ‖cD P.vectors A.j A.c a‖/xG (P.bR A.j a)<=1+4*δ/\
  ‖cD P.vectors A.j A.c a‖/xG (P.bR A.j a)<=2:=by
 rw [y4 P.vectors A.j A.c A.modulus,P.Aa aw A.hj,div_div]
 exact s7.D4 aw bs (norm_nonneg _)
  (Rd P.vectors A.j a.1) (P.D8 aw A.hj a.1)
  (A.nU aw (by linarith) a.1).1
  (A.nU aw (by linarith) a.1).2
end d7
theorem KI {δ:Real} (aw:0< δ) (bs:δ<=1/100):
  ∃n:Nat,2<=n/\∃P:ProjectionData n δ,∃A:d7 P,
   (∀x,conj (gN P.vectors A.j A.c x)=gN P.vectors A.j A.c x/\
    ‖gN P.vectors A.j A.c x‖<=1+δ)/\
   (1 - 6*δ<=(∑ a:bT P.vectors A.j,P.bR A.j a)/\
    (∑ a:bT P.vectors A.j,P.bR A.j a)< 1)/\
   (∀a:bT P.vectors A.j,cD P.vectors A.j A.c a ≠ 0/\
    0< P.bR A.j a/\
    1<=‖cD P.vectors A.j A.c a‖/xG (P.bR A.j a)/\
    ‖cD P.vectors A.j A.c a‖/xG (P.bR A.j a)<=1+4*δ/\
    ‖cD P.vectors A.j A.c a‖/xG (P.bR A.j a)<=2)/\
   ∃a b:bT P.vectors A.j,
    ¬∃r:Real,∀i,(bD P.vectors A.j a i:Real)=
     r*(bD P.vectors A.j b i:Real):=by
 classical
 obtain ⟨n,o,_,_,_,a0,_,_,s,t,O,ht,J⟩:=Seed.RZ δ aw
 obtain ⟨P⟩:=KB n aw (by linarith)
 obtain ⟨A⟩:=LZ aw P;refine ⟨n,o,P,A,?_,?_,?_,?_⟩
 ·
  intro x;exact ⟨P9 P.vectors A.j A.c A.coherent x,A.norm_bound x⟩
 ·
  apply A.Nm aw (by linarith)
  rwa [Zm (Seed.bF n).coeff.support
   (λ s=>‖(Seed.bF n).coeff s‖^2)]
 ·
  intro a;refine ⟨Ja P.vectors A.j A.c A.modulus a,?_,A.nW aw.le bs a⟩;rw [P.Aa aw.le A.hj];exact P.D8 aw.le A.hj a.1
 ·
  exact Om P.vectors A.j ⟨⟨s,O⟩,⟨t,ht⟩,J⟩
end aR.Boxes
end
noncomputable section
open scoped BigOperators ComplexConjugate
namespace aR.Signs
variable {A:Type*} (l:A->Real) (n:A->A)
def oQ (u:{a:A//0< l a}× Bool):A:=if u.2 then u.1.val else n u.1.val
lemma C5 (hn:V6 n) (hl:∀a,l (n a)= -l a):
  Xi (oQ l n):=by
 rintro ⟨a,b⟩ ⟨c,d⟩ h
 cases b<;>cases d<;>simp only [oQ,XD,ite_false,ite_true] at h
 ·
  exact aaK (aal (hn.injective h)) rfl
 ·
  have he:=hl a.val
  rw [h] at he;linarith [a.property,c.property]
 ·
  have he:=hl c.val
  rw [<-h] at he;linarith [a.property,c.property]
 ·
  exact aaK (aal h) rfl
lemma qP (hn:V6 n) (hl:∀a,l (n a)= -l a)
  (h0:∀a,l a ≠ 0):YQ (oQ l n):=by
 intro a
 by_cases h:0< l a
 ·
  exact ⟨(⟨a,h⟩,true),rfl⟩
 ·
  have o:0< l (n a):=by rw [hl]; have:=h0 a; rcases lt_or_gt_of_ne this with h' | h'<;>linarith
  exact ⟨(⟨n a,o⟩,false),hn a⟩
def rE (hn:V6 n) (hl:∀a,l (n a)= -l a)
  (h0:∀a,l a ≠ 0):({a:A//0< l a}× Bool)≃ A:=
 adp (oQ l n) ⟨C5 l n hn hl,qP l n hn hl h0⟩
theorem OO [Fintype A] (hn:V6 n)
  (hl:∀a,l (n a)= -l a) (h0:∀a,l a ≠ 0)
  (w:A->Real) (hw:∀a,w (n a)=w a):
  (∑ a,w a)=2*∑ a:{a:A//0< l a},w a.val:=by
 classical
 have h:=(show acz (oQ l n) from
  ⟨C5 l n hn hl,qP l n hn hl h0⟩).sum_comp w
 rw [Zo] at h
 simp only [oQ,abZ,
  XD,ite_false,ite_true,hw] at h
 rw [<-h,XL];ring
end aR.Signs
namespace aR.Boxes
variable {n:Nat} {δ:Real} (P:ProjectionData n δ) (A:d7 P)
def dL (a:bT P.vectors A.j):Real:=
 ∑ k,(bD P.vectors A.j a k:Real)*P.oM A.j k
lemma jC (a:bT P.vectors A.j):
  dL P A (gX P.vectors A.j a)= -dL P A a:=by
 simp only [dL,gW,aav,abB,neg_mul,abC]
lemma f7 (aw:0<=δ) (a:bT P.vectors A.j):dL P A a ≠ 0:=by
 apply abs_pos.mp;change 0< P.bR A.j a;rw [P.Aa aw A.hj];exact P.D8 aw A.hj a.1
lemma OI (a:bT P.vectors A.j):
  P.bR A.j (gX P.vectors A.j a)=P.bR A.j a:=by
 change |dL P A (gX P.vectors A.j a)| = |dL P A a|;rw [jC,abs_neg]
lemma u6:Pairwise (λ a b:{a:bT P.vectors A.j//0< dL P A a}=>
  ∀c:Real,(λ k=>(bD P.vectors A.j b.val k:Real))≠
   c • (λ k=>(bD P.vectors A.j a.val k:Real))):=by
 intro a b o c t
 have h:=CZ b.val a.val (λ k=>congrFun t k)
 rcases h with h | h
 ·
  exact o (aal (r7 P.vectors A.j h).symm)
 ·
  have he:dL P A b.val= -dL P A a.val:=by
   simp only [dL,h,aav,abB,neg_mul,abC]
  linarith [a.property,b.property]
lemma En (aw:0<=δ):
  2*(∑ a:{a:bT P.vectors A.j//0< dL P A a},P.bR A.j a.val)=
   ∑ a:bT P.vectors A.j,P.bR A.j a:=by
 classical
 exact (Signs.OO (dL P A) (gX P.vectors A.j)
  (jP P.vectors A.j) (jC P A) (f7 P A aw)
  (P.bR A.j) (OI P A)).symm
lemma O6 (aw:0<=δ)
  (cj:∃a b:bT P.vectors A.j,
   ¬∃r:Real,∀k,(bD P.vectors A.j a k:Real)=
    r*(bD P.vectors A.j b k:Real)):
  ∃a b:{a:bT P.vectors A.j//0< dL P A a},a ≠ b:=by
 obtain ⟨a,b,J⟩:=cj
 have o:=Signs.qP (dL P A) (gX P.vectors A.j)
  (jP P.vectors A.j) (jC P A) (f7 P A aw)
 obtain ⟨⟨x,s⟩,hx⟩:=o a;obtain ⟨⟨y,t⟩,hy⟩:=o b;refine ⟨x,y,?_⟩;intro O;subst y;apply J
 cases s<;>cases t
 ·
  refine ⟨1,λ k=>?_⟩
  rw [<-hx,<-hy];simp only [Signs.oQ,XD,ite_false,one_mul]
 ·
  refine ⟨-1,λ k=>?_⟩
  rw [<-hx,<-hy]
  simp only [Signs.oQ,XD,ite_false,ite_true,
   gW,aav,abB,neg_one_mul]
 ·
  refine ⟨-1,λ k=>?_⟩
  rw [<-hx,<-hy]
  simp only [Signs.oQ,XD,ite_false,ite_true,
   gW,aav,abB,neg_one_mul,neg_neg]
 ·
  refine ⟨1,λ k=>?_⟩
  rw [<-hx,<-hy];simp only [Signs.oQ,ite_true,one_mul]
end aR.Boxes
noncomputable section
open Set
open scoped BigOperators
namespace aR.Signs
variable {A:Type*} (l:A->Real) (n:A->A)
lemma Tv (hn:V6 n) (hl:∀a,l (n a)= -l a)
  (h0:∀a,l a ≠ 0) (u:{a:A//0< l a}× Bool):
  rE l n hn hl h0 u=oQ l n u:=rfl
lemma Xj (hn:V6 n) (u:{a:A//0< l a}× Bool):
  oQ l n (u.1,!u.2)=n (oQ l n u):=by
 rcases u with ⟨a,b⟩;cases b
 ·
  exact (hn a.val).symm
 ·
  rfl
lemma OQ (hn:V6 n) (hl:∀a,l (n a)= -l a)
  (h0:∀a,l a ≠ 0) (a:A):
  (rE l n hn hl h0).symm (n a)=
   (((rE l n hn hl h0).symm a).1,!((rE l n hn hl h0).symm a).2):=by
 apply (rE l n hn hl h0).injective;rw [acI,Tv,Xj l n hn];change n a=n (rE l n hn hl h0 ((rE l n hn hl h0).symm a));rw [acI]
end aR.Signs
namespace aR.Boxes
variable {n:Nat} {δ:Real} (P:ProjectionData n δ) (A:d7 P)
theorem Pt (aw:0<=δ)
  (a2:(∑ a:bT P.vectors A.j,P.bR A.j a)< 1)
  (cj:∃a b:bT P.vectors A.j,
   ¬∃r:Real,∀k,(bD P.vectors A.j a k:Real)=
    r*(bD P.vectors A.j b k:Real)):
  ∃H:Nat,0< H/\∃(aK:Fin H->(Fin n ⊕ P.representatives)->Real)
   (ac:Fin H->bT P.vectors A.j->Real)
   (z:Fin H->bT P.vectors A.j->Int),
   (∀h a,0< ac h a-P.bR A.j a/(2*(H:Real))/\
    ac h a+P.bR A.j a/(2*(H:Real))< 1)/\
   Pairwise (λ u v:Fin H × bT P.vectors A.j=>Disjoint
    (Icc (ac u.1 u.2-P.bR A.j u.2/(2*(H:Real)))
     (ac u.1 u.2+P.bR A.j u.2/(2*(H:Real))))
    (Icc (ac v.1 v.2-P.bR A.j v.2/(2*(H:Real)))
     (ac v.1 v.2+P.bR A.j v.2/(2*(H:Real)))))/\
   (∀h a,ac h (gX P.vectors A.j a)=1-ac h a)/\
   (∀h a,ac h a= -(∑ k,(bD P.vectors A.j a k:Real)*aK h k)+z h a):=by
 classical
 let I:={a:bT P.vectors A.j//0< dL P A a}
 obtain ⟨a,b,aj⟩:=O6 P A aw cj
 let _ : Nontrivial I:=⟨a,b,aj⟩
 let _ : LinearOrder I:=LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
 have a6 (a:I):(λ k=>(bD P.vectors A.j a.val k:Real))≠ 0:=by
  intro hz
  have he:dL P A a.val=0:=by
   simp only [dL,congrFun hz,Pi.zero_apply,zero_mul,aaM]
  exact (ne_of_gt a.property) he
 have hs:2*(∑ a:I,P.bR A.j a.val)< 1:=by
  rw [En P A aw];exact a2
 have hw (a:I):0< P.bR A.j a.val:=by
  change 0< |dL P A a.val|;exact abs_pos.mpr a.property.ne'
 obtain ⟨H,hH,aK,c,t,bG,aS,aa⟩:=Slots.IL
  (λ a:I=>bD P.vectors A.j a.val) a6 (u6 P A)
  (λ a:I=>P.bR A.j a.val) hw hs
 let e:(I × Bool)≃ bT P.vectors A.j:=Signs.rE (dL P A)
  (gX P.vectors A.j) (jP P.vectors A.j) (jC P A) (f7 P A aw)
 let u:(Fin H × bT P.vectors A.j)≃ ((Fin H × I)× Bool):=
  (Equiv.prodCongr (Equiv.refl (Fin H)) e.symm).trans (Equiv.prodAssoc (Fin H) I Bool).symm
 let ac:=λ h a=>c (u (h,a))
 have ad (v:I × Bool):P.bR A.j (e v)=P.bR A.j v.1.val:=by
  rcases v with ⟨a,b⟩;change P.bR A.j (if b then a.val else gX P.vectors A.j a.val)=_;cases b
  ·
   exact OI P A a.val
  ·
   rfl
 have eR (a:bT P.vectors A.j):
   P.bR A.j ((e.symm a).1.val)=P.bR A.j a:=by
  rw [<-ad (e.symm a),acI]
 have o (h:Fin H) (a:I) (b:Bool):c ((h,a),!b)=1-c ((h,a),b):=by
  cases b
  ·
   have he:=aS h a
   change c ((h,a),true)=1-c ((h,a),false);linarith only [he]
  ·
   exact aS h a
 have J (h) (a):ac h (gX P.vectors A.j a)=1-ac h a:=by
  have he:=Signs.OQ (dL P A) (gX P.vectors A.j)
   (jP P.vectors A.j) (jC P A) (f7 P A aw) a
  change e.symm (gX P.vectors A.j a)=((e.symm a).1,!(e.symm a).2) at he
  change c ((h,(e.symm (gX P.vectors A.j a)).1),(e.symm (gX P.vectors A.j a)).2)=
   1-c ((h,(e.symm a).1),(e.symm a).2)
  rw [he];exact o h (e.symm a).1 (e.symm a).2
 have O (h) (a:bT P.vectors A.j):
   ∃z:Int,ac h a= -(∑ k,(bD P.vectors A.j a k:Real)*aK h k)+z:=by
  obtain ⟨⟨b,s⟩,rfl⟩:=e.surjective a
  have he:ac h (e (b,s))=c ((h,b),s):=by
   change c ((h,(e.symm (e (b,s))).1),(e.symm (e (b,s))).2)=_;rw [Equiv.symm_apply_apply]
  rw [he];obtain ⟨z,hz⟩:=aa h b;cases s
  ·
   refine ⟨1-z,?_⟩;rw [aS];rw [show e (b,false)=gX P.vectors A.j b.val from rfl]
   simp only [
    gW,aav,abB,neg_mul,abC,neg_neg]
   push_cast;linarith only [hz]
  ·
   exact ⟨z,hz⟩
 choose z hz using O
 refine ⟨H,hH,aK,ac,z,?_,?_,J,hz⟩
 ·
  intro h a
  have hi:=t (u (h,a))
  change 0< ac h a-P.bR A.j (e.symm a).1.val/(2*(H:Real))/\
   ac h a+P.bR A.j (e.symm a).1.val/(2*(H:Real))< 1 at hi
  simpa only [eR] using hi
 ·
  intro v w af
  have hd:=bG (u.injective.ne af)
  change Disjoint
   (Icc (ac v.1 v.2-P.bR A.j (e.symm v.2).1.val/(2*(H:Real)))
    (ac v.1 v.2+P.bR A.j (e.symm v.2).1.val/(2*(H:Real))))
   (Icc (ac w.1 w.2-P.bR A.j (e.symm w.2).1.val/(2*(H:Real)))
    (ac w.1 w.2+P.bR A.j (e.symm w.2).1.val/(2*(H:Real)))) at hd
  simpa only [eR] using hd
end aR.Boxes

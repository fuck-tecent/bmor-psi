import Conjectures.BenGreen.UltraflatLittlewood.Stationary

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
namespace aR.jY
structure oD (a b d M:Real) (φ p cd cb:Real->Real):Prop where
 continuousSecond:ContinuousOn cb (Icc a b)
 phaseDeriv:∀t∈Icc a b,HasDerivWithinAt φ (p t) (Icc a b) t
 firstDeriv:∀t∈Icc a b,HasDerivWithinAt p (cd t) (Icc a b) t
 secondDeriv:∀t∈Icc a b,HasDerivWithinAt cd (cb t) (Icc a b) t
 range:∀t∈Icc a b,d<=p t/\p t<=1-d
 bounds:∀t∈Icc a b, |cd t| <=M/\ |cb t| <=M
structure jU (a b M:Real) (f ci co:Real->Complex):Prop where
 continuousSecond:ContinuousOn co (Icc a b)
 firstDeriv:∀t∈Icc a b,HasDerivWithinAt f (ci t) (Icc a b) t
 secondDeriv:∀t∈Icc a b,HasDerivWithinAt ci (co t) (Icc a b) t
 bounds:∀t∈Icc a b,‖f t‖<=M/\‖ci t‖<=M/\‖co t‖<=M
def wave (N:Nat) (φ:Real->Real) (f:Real->Complex) (t:Real):Complex:=
 f t*aF.character ((N:Real)*φ t)
lemma uj (x:Real):
  aF.character x=VT ((2*(RJ:Complex)*Ro)*(x:Complex)):=by
 rw [aF.character,aP.phase_eq];congr 1;push_cast;ring
lemma Mc:Continuous aF.character:=by
 unfold aF.character
 exact aP.continuous_phase.comp (continuous_const.mul continuous_id)
lemma Q5 {a b d M:Real} {φ p cd cb:Real->Real} {f ci co:Real->Complex}
  (hp:oD a b d M φ p cd cb) (hf:jU a b M f ci co) (N:Nat):
  ContinuousOn (wave N φ f) (Icc a b):=by
 have b3:ContinuousOn φ (Icc a b):=λ t o=>(hp.phaseDeriv t o).continuousWithinAt
 have J:ContinuousOn f (Icc a b):=λ t o=>(hf.firstDeriv t o).continuousWithinAt
 exact J.mul (Mc.comp_continuousOn (continuousOn_const.mul b3))
lemma norm_wave (N:Nat) (φ:Real->Real) (f:Real->Complex) (t:Real):
  ‖wave N φ f t‖=‖f t‖:=by
 rw [wave,norm_mul,aF.norm_character,mul_one]
lemma RY (N k:Nat) (φ:Real->Real) (f:Real->Complex) (t:Real):
  fourier (-(k:Int)) (t:UnitAddCircle)*wave N φ f t=
   f t*aF.character ((N:Real)*φ t-(k:Real)*t):=by
 have he:fourier (-(k:Int)) (t:UnitAddCircle)=
   aF.character (-(k:Real)*t):=by
  rw [fourier_coe_apply,uj];congr 1;push_cast;ring
 rw [he,wave]
 calc
  _=f t*(aF.character ((N:Real)*φ t)*aF.character (-(k:Real)*t)):=by ring
  _=_:=by
   rw [<-aF.character_add];congr 2;ring
lemma Kt {ι:Type*} [Fintype ι] {m:Nat} {L H:Real}
  (a b:ι->Real) (s:Fin (m+1)->Real) (e:Fin m ≃ ι)
  (fJ:s 0=L) (fU:s (Yq m)=H)
  (fu:∀i,s i.castSucc=a (e i)/\s i.succ=b (e i))
  (g:Real->Complex) (hg:Continuous g):
  (∫ t in L..H,g t)=∑ i,∫ t in a i..b i,g t:=by
 have o:Partition.extend s 0=L:=(Partition.oK s).1.trans fJ
 have J:Partition.extend s m=H:=(Partition.oK s).2.trans fU
 have O (i:Fin m):Partition.extend s i=a (e i):=
  (Partition.extend_eq s i.castSucc).trans (fu i).1
 have hb (i:Fin m):Partition.extend s (i.val+1)=b (e i):=
  (Partition.extend_eq s i.succ).trans (fu i).2
 have h:=intervalIntegral.sum_integral_adjacent_intervals
  (a:=Partition.extend s) (n:=m) (μ:=volume) (λ _ _=>hg.intervalIntegrable _ _)
 rw [o,J,<-Fin.sum_univ_eq_sum_range] at h
 calc
  (∫ t in L..H,g t)=∑ i:Fin m,∫ t in Partition.extend s i..Partition.extend s (i.val+1),g t:=h.symm
  _=∑ i:Fin m,∫ t in a (e i)..b (e i),g t:=by
   apply UG rfl;intro i _;rw [O,hb]
  _=_:=e.sum_comp (λ i=>∫ t in a i..b i,g t)
end aR.jY
noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval ComplexConjugate
namespace aR.jY
theorem LV {ι:Type*} [Fintype ι]
  (a b:ι->Real) (ai:∀i,a i< b i)
  (br:∀i,0<=a i/\b i<=1)
  (bg:Pairwise (λ i j=>b i<=a j\/b j<=a i))
  (aC:∀t∈Icc (0:Real) 1,∃i,t∈Icc (a i) (b i))
  (N:Nat) (d M U K:Real) (φ p cd cb:ι->Real->Real) (f ci co:ι->Real->Complex)
  (aL:∀i,oD (a i) (b i) d M (φ i) (p i) (cd i) (cb i))
  (cA:∀i,jU (a i) (b i) M (f i) (ci i) (co i))
  (hpmatch:∀i j t,t∈Icc (a i) (b i)->t∈Icc (a j) (b j)->p i t=p j t)
  (hpend:∀i j,0∈Icc (a i) (b i)->1∈Icc (a j) (b j)->p i 0=p j 1)
  (hwmatch:∀i j t,t∈Icc (a i) (b i)->t∈Icc (a j) (b j)->
   wave N (φ i) (f i) t=wave N (φ j) (f j) t)
  (hwend:∀i j,0∈Icc (a i) (b i)->1∈Icc (a j) (b j)->
   wave N (φ i) (f i) 0=wave N (φ j) (f j) 1)
  (hwreflect:∀i j t,t∈Icc (a i) (b i)->1-t∈Icc (a j) (b j)->
   wave N (φ j) (f j) (1-t)=conj (wave N (φ i) (f i) t))
  (bA:∀i t,t∈Icc (a i) (b i)->1<=‖f i t‖/\‖f i t‖<=U)
  (b2:∀k:Nat,k< N->
   xG N*‖∑ i,∫ t in a i..b i,
    f i t*aF.character ((N:Real)*φ i t-(k:Real)*t)‖<=K):
  ∃(B:C(UnitAddCircle,Complex)) (s:Nat->Real) (P:Real->Real)
   (Φ c0 c1:Nat->Real->Real) (F gU gF:Nat->Real->Complex),
   Monotone s/\s 0=0/\s (y9 ι)=1/\P 0=P 1/\
   (∀t,B (-t)=conj (B t)/\1<=‖B t‖/\‖B t‖<=U)/\
   (∀k:Nat,k< N->xG N*‖fourierCoeff B (k:Int)‖<=K)/\
   ∀i< y9 ι,let J:=Icc (s i) (s (i+1))
    ContinuousOn (c1 i) J/\ContinuousOn (gF i) J/\
    ∀t∈J,HasDerivWithinAt (Φ i) (P t) J t/\
     HasDerivWithinAt P (c0 i t) J t/\
     HasDerivWithinAt (c0 i) (c1 i t) J t/\
     HasDerivWithinAt (F i) (gU i t) J t/\
     HasDerivWithinAt (gU i) (gF i t) J t/\
     d<=P t/\P t<=1-d/\ |c0 i t| <=M/\ |c1 i t| <=M/\
     ‖F i t‖<=M/\‖gU i t‖<=M/\‖gF i t‖<=M/\
     B (t:UnitAddCircle)=
      F i t*VT ((2*(RJ:Complex)*Ro)*((N:Real)*Φ i t:Real)):=by
 classical
 obtain ⟨m,hm,s,e,hs,fJ,fU,fu⟩:=
  Partition.E0 (by norm_num:(0:Real)<=1) a b ai br bg aC
 have a5:m=y9 ι:=by simpa using ab4 e
 subst m;obtain ⟨i₀,hi₀⟩:=aC 0 ⟨le_rfl,zero_le_one⟩;obtain ⟨i₁,hi₁⟩:=aC 1 ⟨zero_le_one,le_rfl⟩
 have gm:∀i,ContinuousOn (p i) (Icc (a i) (b i)):=
  λ i t ht=>((aL i).firstDeriv t ht).continuousWithinAt
 obtain ⟨P,_,fZ⟩:=Partition.lV (by norm_num:(0:Real)<=1)
  a b p gm aC hpmatch
 have hPend:P 0=P 1:=by
  rw [fZ i₀ hi₀,fZ i₁ hi₁];exact hpend i₀ i₁ hi₀ hi₁
 have hwc:∀i,ContinuousOn (wave N (φ i) (f i)) (Icc (a i) (b i)):=
  λ i=>Q5 (aL i) (cA i) N
 obtain ⟨W,hW,hWe⟩:=Partition.lV (by norm_num:(0:Real)<=1)
  a b (λ i=>wave N (φ i) (f i)) hwc aC hwmatch
 have fz:W 0=W 1:=by
  rw [hWe i₀ hi₀,hWe i₁ hi₁];exact hwend i₀ i₁ hi₀ hi₁
 let B:=Partition.vP W hW fz
 have dq (i:ι) (t:Real) (ht:t∈Icc (a i) (b i)):
   B (t:UnitAddCircle)=wave N (φ i) (f i) t:=by
  rw [Partition.w7 W hW fz
   ⟨(br i).1.trans ht.1,ht.2.trans (br i).2⟩]
  exact hWe i ht
 have hBbounds (x:UnitAddCircle):B (-x)=conj (B x)/\1<=‖B x‖/\‖B x‖<=U:=by
  let t:Real:=AddCircle.equivIco (1:Real) 0 x
  have ht:t∈Icc (0:Real) 1:=by
   have h:=(AddCircle.equivIco (1:Real) 0 x).property
   exact ⟨h.1,by simpa using h.2.le⟩
  have is:(t:UnitAddCircle)=x:=by simp [t]
  have hu:1-t∈Icc (0:Real) 1:=⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hux:((1-t:Real):UnitAddCircle)= -x:=by
   rw [aco,is];simp
  obtain ⟨i,hi⟩:=aC t ht;obtain ⟨j,hj⟩:=aC (1-t) hu;constructor
  ·
   rw [<-hux,<-is,dq j _ hj,dq i _ hi];exact hwreflect i j t hi hj
  ·
   rw [<-is,dq i _ hi,norm_wave];exact bA i t hi
 have hBfourier (k:Nat):fourierCoeff B (k:Int)=
   ∑ i,∫ t in a i..b i,f i t*aF.character ((N:Real)*φ i t-(k:Real)*t):=by
  let g (t:Real):=fourier (-(k:Int)) (t:UnitAddCircle)*B (t:UnitAddCircle)
  have hg:Continuous g:=by
   unfold g
   fun_prop
  rw [fourierCoeff_eq_intervalIntegral B (k:Int) 0];simp only [zero_add,one_div_one,one_smul,smul_eq_mul];change (∫ t in (0:Real)..1,g t)=_;rw [Kt a b s e fJ fU fu g hg];apply UG rfl;intro i _;apply acJ (ai i).le;intro t ht;dsimp only [g];rw [dq i t (Ioo_subset_Icc_self ht)];exact RY N k (φ i) (f i) t
 let idx (i:Nat):ι:=if h:i< y9 ι then e ⟨i,h⟩ else i₀
 have a1 (i:Fin (y9 ι)):Partition.extend s i=a (e i):=
  (Partition.extend_eq s i.castSucc).trans (fu i).1
 have aG (i:Fin (y9 ι)):Partition.extend s (i.val+1)=b (e i):=
  (Partition.extend_eq s i.succ).trans (fu i).2
 refine ⟨B,Partition.extend s,P,(λ i=>φ (idx i)),(λ i=>cd (idx i)),
  (λ i=>cb (idx i)),(λ i=>f (idx i)),(λ i=>ci (idx i)),
  (λ i=>co (idx i)),Partition.TU hs.monotone,
  (Partition.oK s).1.trans fJ,(Partition.oK s).2.trans fU,
  hPend,hBbounds,?_,?_⟩
 ·
  intro k hk;rw [hBfourier];exact b2 k hk
 ·
  intro i hi
  let j:ι:=e ⟨i,hi⟩
  have gp:idx i=j:=dite_eq_left hi
  have hl:Partition.extend s i=a j:=a1 ⟨i,hi⟩
  have hr:Partition.extend s (i+1)=b j:=aG ⟨i,hi⟩
  dsimp only;rw [gp,hl,hr];refine ⟨(aL j).continuousSecond,(cA j).continuousSecond,?_⟩;intro t ht
  have hp:P t=p j t:=fZ j ht
  have i8:=(aL j).range t ht
  have ho:=(aL j).bounds t ht
  have eU:=(cA j).bounds t ht
  refine ⟨((aL j).phaseDeriv t ht).congr_deriv hp.symm,
   ((aL j).firstDeriv t ht).congr_of_mem (fZ j) ht,
   (aL j).secondDeriv t ht,(cA j).firstDeriv t ht,
   (cA j).secondDeriv t ht,?_,?_,ho.1,ho.2,eU.1,eU.2.1,eU.2.2,?_⟩
  ·
   simpa only [hp] using i8.1
  ·
   simpa only [hp] using i8.2
  ·
   simpa only [wave,uj] using dq j t ht
end aR.jY
noncomputable section
open Set
open scoped ComplexConjugate
namespace aR.jY
lemma qG (a b:Real):MapsTo (λ t:Real=>1-t) (Icc (1-b) (1-a)) (Icc a b):=by
 intro t o
 exact ⟨by linarith [o.2],by linarith [o.1]⟩
lemma Gw {a b d M:Real} {φ p cd cb:Real->Real}
  (h:oD a b d M φ p cd cb):
  oD (1-b) (1-a) d M (λ t=> -φ (1-t)) (λ t=>p (1-t))
   (λ t=> -cd (1-t)) (λ t=>cb (1-t)):=by
 have hm:=qG a b
 have J (t:Real):HasDerivWithinAt (λ t:Real=>1-t) (-1) (Icc (1-b) (1-a)) t:=by
  simpa only [Pi.sub_apply,id_eq,sub_zero,zero_sub] using!
   ((hasDerivAt_const t (1:Real)).sub (hasDerivAt_id t)).hasDerivWithinAt
 refine ⟨h.continuousSecond.comp (continuous_const.sub continuous_id).continuousOn hm,?_,?_,?_,?_,?_⟩
 ·
  intro t o
  simpa only [aav,aae,mul_neg,mul_one,neg_neg] using!
   ((h.phaseDeriv (1-t) (hm o)).comp t (J t) hm).neg
 ·
  intro t o
  simpa only [aav,aae,mul_neg,mul_one] using!
   (h.firstDeriv (1-t) (hm o)).comp t (J t) hm
 ·
  intro t o
  simpa only [aav,aae,mul_neg,mul_one,neg_neg] using!
   ((h.secondDeriv (1-t) (hm o)).comp t (J t) hm).neg
 ·
  intro t o;exact h.range (1-t) (hm o)
 ·
  intro t o;simpa only [abs_neg] using h.bounds (1-t) (hm o)
lemma AH {a b M:Real} {f ci co:Real->Complex}
  (h:jU a b M f ci co):
  jU (1-b) (1-a) M (λ t=>conj (f (1-t)))
   (λ t=> -conj (ci (1-t))) (λ t=>conj (co (1-t))):=by
 have hm:=qG a b
 have J (t:Real):HasDerivWithinAt (λ t:Real=>1-t) (-1) (Icc (1-b) (1-a)) t:=by
  simpa only [Pi.sub_apply,id_eq,zero_sub] using!
   ((hasDerivAt_const t (1:Real)).sub (hasDerivAt_id t)).hasDerivWithinAt
 refine ⟨Complex.continuous_conj.comp_continuousOn
  (h.continuousSecond.comp (continuous_const.sub continuous_id).continuousOn hm),?_,?_,?_⟩
 ·
  intro t o
  simpa only [aav,aae,neg_smul,one_smul,star_neg] using!
   ((h.firstDeriv (1-t) (hm o)).scomp t (J t) hm).star
 ·
  intro t o
  simpa only [aav,aae,neg_smul,one_smul,star_neg,neg_neg] using!
   (((h.secondDeriv (1-t) (hm o)).scomp t (J t) hm).star).neg
 ·
  intro t o;simpa only [norm_neg,aag] using h.bounds (1-t) (hm o)
lemma ME (N:Nat) (φ:Real->Real) (f:Real->Complex) (t:Real):
  wave N (λ t=> -φ (1-t)) (λ t=>conj (f (1-t))) t=conj (wave N φ f (1-t)):=by
 rw [wave,wave,map_mul,<-aF.m5];congr 2;ring
end aR.jY
open MeasureTheory Set
open scoped Interval Topology
namespace aR.Gaps
noncomputable def slope (a b u v:Real):Real:=(v-u)/(b-a)
noncomputable def segment (a b u v t:Real):Real:=u+slope a b u v*(t-a)
lemma jw (a b u v t:Real):
  HasDerivAt (segment a b u v) (slope a b u v) t:=by
 simpa only [mul_one] using! (((hasDerivAt_id t).sub_const a).const_mul (slope a b u v)).const_add u
lemma z4 (a b u v:Real):segment a b u v a=u:=by simp [segment]
lemma qz {a b:Real} (aj:a< b) (u v:Real):segment a b u v b=v:=by
 rw [segment,slope,div_mul_cancel₀ _ (sub_pos.mpr aj).ne'];ring
lemma oA {a b u v l r t:Real} (aj:a< b)
  (hu:u∈Icc l r) (hv:v∈Icc l r) (ht:t∈Icc a b):
  segment a b u v t∈Icc l r:=by
 have o:0<=(t-a)/(b-a):=div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr aj).le
 have J:(t-a)/(b-a)<=1:=(div_le_one (sub_pos.mpr aj)).mpr (by linarith [ht.2])
 have he:segment a b u v t=(1-(t-a)/(b-a))*u+((t-a)/(b-a))*v:=by
  unfold segment slope
  ring
 rw [he];constructor
 ·
  nlinarith [mul_nonneg (sub_nonneg.mpr J) (sub_nonneg.mpr hu.1),
   mul_nonneg o (sub_nonneg.mpr hv.1)]
 ·
  nlinarith [mul_nonneg (sub_nonneg.mpr J) (sub_nonneg.mpr hu.2),
   mul_nonneg o (sub_nonneg.mpr hv.2)]
noncomputable def amplitude (a b:Real) (z0 z1:Complex) (t:Real):Complex:=
 (segment a b ‖z0‖ ‖z1‖ t:Complex)*aP.phase (segment a b z0.arg z1.arg t)
noncomputable def jG (a b:Real) (z0 z1:Complex) (t:Real):Complex:=
 ((slope a b ‖z0‖ ‖z1‖:Complex)+Ro*(slope a b z0.arg z1.arg:Complex)*
  (segment a b ‖z0‖ ‖z1‖ t:Complex))*aP.phase (segment a b z0.arg z1.arg t)
noncomputable def jT (a b:Real) (z0 z1:Complex) (t:Real):Complex:=
 ((2:Complex)*Ro*(slope a b z0.arg z1.arg:Complex)*(slope a b ‖z0‖ ‖z1‖:Complex)-
  (slope a b z0.arg z1.arg:Complex)^2*(segment a b ‖z0‖ ‖z1‖ t:Complex))*
   aP.phase (segment a b z0.arg z1.arg t)
lemma qg (a b u v t:Real):
  HasDerivAt (λ x=>aP.phase (segment a b u v x))
   (Ro*(slope a b u v:Complex)*aP.phase (segment a b u v t)) t:=by
 simp_rw [aP.phase_eq]
 exact (((jw a b u v t).ofReal_comp.const_mul Ro).cexp).congr_deriv (by ring)
lemma kO (a b:Real) (z0 z1:Complex) (t:Real):
  HasDerivAt (amplitude a b z0 z1) (jG a b z0 z1 t) t:=by
 exact ((jw a b ‖z0‖ ‖z1‖ t).ofReal_comp.mul
  (qg a b z0.arg z1.arg t)).congr_deriv (by dsimp [jG]; ring)
lemma oX (a b:Real) (z0 z1:Complex) (t:Real):
  HasDerivAt (jG a b z0 z1) (jT a b z0 z1 t) t:=by
 have h:=((hasDerivAt_const t (slope a b ‖z0‖ ‖z1‖:Complex)).add
  ((jw a b ‖z0‖ ‖z1‖ t).ofReal_comp.const_mul
   (Ro*(slope a b z0.arg z1.arg:Complex)))).mul
    (qg a b z0.arg z1.arg t)
 apply h.congr_deriv;dsimp [jT];ring_nf;simp only [Complex.I_sq,neg_mul,one_mul];ring
lemma Bl (a b:Real) (z0 z1:Complex):Continuous (jT a b z0 z1):=by
 unfold jT segment
 simp_rw [aP.phase_eq];fun_prop
lemma Vz (a b:Real) (z0 z1:Complex):amplitude a b z0 z1 a=z0:=by
 rw [amplitude,z4,z4,aP.phase_eq,mul_comm Ro];exact Complex.norm_mul_exp_arg_mul_I z0
lemma UK {a b:Real} (aj:a< b) (z0 z1:Complex):amplitude a b z0 z1 b=z1:=by
 rw [amplitude,qz aj,qz aj,aP.phase_eq,mul_comm Ro];exact Complex.norm_mul_exp_arg_mul_I z1
lemma Ve {a b t:Real} (aj:a< b) (z0 z1:Complex) (ht:t∈Icc a b):
  ‖amplitude a b z0 z1 t‖=segment a b ‖z0‖ ‖z1‖ t:=by
 have o:=oA aj (show ‖z0‖∈Icc 0 (max ‖z0‖ ‖z1‖) from
  ⟨norm_nonneg _,le_max_left _ _⟩) (show ‖z1‖∈Icc 0 (max ‖z0‖ ‖z1‖) from
  ⟨norm_nonneg _,le_max_right _ _⟩) ht
 rw [amplitude,norm_mul,aP.q6,mul_one,VN,SK,
  abs_of_nonneg o.1]
lemma amplitude_bounds {a b t m M:Real} (aj:a< b) {z0 z1:Complex}
  (h0:‖z0‖∈Icc m M) (h1:‖z1‖∈Icc m M) (ht:t∈Icc a b):
  ‖amplitude a b z0 z1 t‖∈Icc m M:=by
 rw [Ve aj z0 z1 ht];exact oA aj h0 h1 ht
lemma Sl {a b:Real} (aj:a< b) {z0 z1:Complex}
  (h0:‖z0‖∈Icc 1 2) (h1:‖z1‖∈Icc 1 2):
  |slope a b ‖z0‖ ‖z1‖| <=1/(b-a)/\ |slope a b z0.arg z1.arg| <=2*RJ/(b-a):=by
 simp only [slope,abs_div,abs_of_pos (sub_pos.mpr aj)];constructor
 ·
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [h0.2,h1.1],
   by linarith [h0.1,h1.2]⟩) (sub_pos.mpr aj).le
 ·
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr aj).le
  exact (abs_sub _ _).trans (by linarith [Complex.abs_arg_le_pi z0,Complex.abs_arg_le_pi z1])
theorem nT {a b t:Real} (aj:a< b) {z0 z1:Complex}
  (h0:‖z0‖∈Icc 1 2) (h1:‖z1‖∈Icc 1 2) (ht:t∈Icc a b):
  ‖jG a b z0 z1 t‖<=(1+4*RJ)/(b-a)/\
   ‖jT a b z0 z1 t‖<=(4*RJ+8*RJ^2)/(b-a)^2:=by
 obtain ⟨hm,O⟩:=Sl aj h0 h1
 have hM:=oA aj h0 h1 ht
 have J:0< b-a:=sub_pos.mpr aj
 have fj:=abs_nonneg (slope a b ‖z0‖ ‖z1‖)
 have o:=abs_nonneg (slope a b z0.arg z1.arg)
 constructor
 ·
  rw [jG,norm_mul,aP.q6,mul_one]
  calc
   _<=‖(slope a b ‖z0‖ ‖z1‖:Complex)‖+
     ‖Ro*(slope a b z0.arg z1.arg:Complex)*(segment a b ‖z0‖ ‖z1‖ t:Complex)‖:=norm_add_le _ _
   _= |slope a b ‖z0‖ ‖z1‖|+|slope a b z0.arg z1.arg| *segment a b ‖z0‖ ‖z1‖ t:=by
    simp only [norm_mul,ab7,one_mul,VN,SK,
     abs_of_nonneg (by linarith [hM.1]:0<=segment a b ‖z0‖ ‖z1‖ t)]
   _<=1/(b-a)+(2*RJ/(b-a))*2:=by gcongr<;>linarith [hM.1,hM.2]
   _=_:=by ring
 ·
  rw [jT,norm_mul,aP.q6,mul_one]
  calc
   _<=‖(2:Complex)*Ro*(slope a b z0.arg z1.arg:Complex)*(slope a b ‖z0‖ ‖z1‖:Complex)‖+
     ‖(slope a b z0.arg z1.arg:Complex)^2*(segment a b ‖z0‖ ‖z1‖ t:Complex)‖:=norm_sub_le _ _
   _=2*|slope a b z0.arg z1.arg| * |slope a b ‖z0‖ ‖z1‖|+
     |slope a b z0.arg z1.arg|^2*segment a b ‖z0‖ ‖z1‖ t:=by
    simp only [norm_mul,norm_pow,aaG,ab7,mul_one,
     VN,SK,
     abs_of_nonneg (by linarith [hM.1]:0<=segment a b ‖z0‖ ‖z1‖ t)]
   _<=2*(2*RJ/(b-a))*(1/(b-a))+(2*RJ/(b-a))^2*2:=by gcongr<;>linarith [hM.1,hM.2]
   _=_:=by field_simp [J.ne']; ring
lemma Md (a b:Real) (z0 z1:Complex):Continuous (amplitude a b z0 z1):=
 continuous_iff_continuousAt.mpr (λ t=>(kO a b z0 z1 t).continuousAt)
lemma kJ (a b:Real) (z0 z1:Complex):Continuous (jG a b z0 z1):=
 continuous_iff_continuousAt.mpr (λ t=>(oX a b z0 z1 t).continuousAt)
theorem zC {a b u v:Real} (aj:a< b) {z0 z1:Complex}
  (h0:‖z0‖∈Icc 1 2) (h1:‖z1‖∈Icc 1 2)
  (hau:a<=u) (huv:u<=v) (hvb:v<=b):
  (∫ t in u..v,‖jG a b z0 z1 t‖)<=1+4*RJ:=by
 have hp:0< b-a:=sub_pos.mpr aj
 calc
  _<=∫ _ in u..v,((1+4*RJ)/(b-a)):=by
   apply Zl huv
    ((kJ a b z0 z1).norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
   intro t o;exact (nT aj h0 h1 ⟨hau.trans o.1,o.2.trans hvb⟩).1
  _=(v-u)*((1+4*RJ)/(b-a)):=by rw [aaA]; rfl
  _<=(b-a)*((1+4*RJ)/(b-a)):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  _=_:=by field_simp
lemma Mt (a b N p0 p1:Real) (z0 z1:Complex):
  amplitude a b (z0*aF.character (-N*p0)) (z1*aF.character (-N*p1)) a*
   aF.character (N*p0)=z0:=by
 rw [Vz,mul_assoc,<-aF.character_add]
 have he: -N*p0+N*p0=0:=by ring
 rw [he,aF.M6,mul_one]
lemma K8 {a b:Real} (aj:a< b) (N p0 p1:Real) (z0 z1:Complex):
  amplitude a b (z0*aF.character (-N*p0)) (z1*aF.character (-N*p1)) b*
   aF.character (N*p1)=z1:=by
 rw [UK aj,mul_assoc,<-aF.character_add]
 have he: -N*p1+N*p1=0:=by ring
 rw [he,aF.M6,mul_one]
end aR.Gaps
open Set
namespace aR.Gaps
noncomputable def quadratic (a b u v C t:Real):Real:=
 C+u*(t-a)+(slope a b u v)/2*(t-a)^2
lemma MJ (a b u v C:Real):quadratic a b u v C a=C:=by
 simp [quadratic]
lemma oc (a b u v C t:Real):
  HasDerivAt (quadratic a b u v C) (segment a b u v t) t:=by
 have h:=((hasDerivAt_const t C).add (((hasDerivAt_id t).sub_const a).const_mul u)).add
  ((((hasDerivAt_id t).sub_const a).pow 2).const_mul ((slope a b u v)/2))
 exact h.congr_deriv (by dsimp [segment]; ring)
lemma V8 {a b u v:Real} (aj:a< b) (huv:u ≠ v):slope a b u v ≠ 0:=
 div_ne_zero (sub_ne_zero.mpr huv.symm) (sub_pos.mpr aj).ne'
lemma BT {bu jump av:Real} (gh:0< bu) (hjump:jump ≠ 0)
  (a8:0< av):
  ∃r:Real,0< r/\r< bu/4/\1/xG (|jump|/r)<=av:=by
 let r:=min (bu/8) (|jump| *av^2)
 have t:0< r:=lt_min (by positivity) (by positivity)
 have o:r< bu/4:=(min_le_left _ _).trans_lt (by linarith)
 have hj:0< |jump| :=abs_pos.mpr hjump
 have O:r/|jump| <=av^2:=(div_le_iff₀ hj).mpr (by
  have h:=min_le_right (bu/8) (|jump| *av^2)
  dsimp [r]
  nlinarith)
 have J:=abz O
 rw [aby a8.le] at J;refine ⟨r,t,o,?_⟩
 have he:1/xG (|jump|/r)=xG (r/|jump|):=by
  rw [acr hj.le,acr t.le];field_simp
 rw [he];exact J
theorem QS {a b x0 x1 P R L av:Real} (aj:a< b) (hL:0< L)
  (bt:R-P=(b-a)/(4*L)) (hP:P ≠ x0) (hR:R ≠ x1) (a8:0< av):
  ∃u v:Real,a< u/\u< v/\v< b/\u-a< (b-a)/4/\b-v< (b-a)/4/\
   1/xG |slope a u x0 P| <=av/\
   1/xG |slope v b R x1| <=av/\1/(4*L)<=slope u v P R:=by
 obtain ⟨o,O,ac,aa⟩:=BT (sub_pos.mpr aj) (sub_ne_zero.mpr hP) a8;obtain ⟨J,iv,ab,t⟩:=BT (sub_pos.mpr aj) (sub_ne_zero.mpr hR.symm) a8
 refine ⟨a+o,b-J,by linarith,by linarith,by linarith,by linarith,by linarith,?_,?_,?_⟩
 ·
  simpa only [slope,add_sub_cancel_left,abs_div,abs_of_pos O] using aa
 ·
  simpa only [slope,sub_sub_cancel,abs_div,abs_of_pos iv] using t
 ·
  have hp:0< R-P:=by rw [bt]; positivity
  have b7:0< (b-J)-(a+o):=by linarith
  have h:=div_le_div_of_nonneg_left hp.le b7 (show (b-J)-(a+o)<=b-a by linarith)
  have he:(R-P)/(b-a)=1/(4*L):=by
   rw [bt];field_simp [(sub_pos.mpr aj).ne']
  rw [he] at h;exact h
end aR.Gaps
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.aF
lemma TJ {a b Λ:Real} {φ p:Real->Real} (aj:a<=b)
  (b3:∀t∈Icc a b,HasDerivWithinAt φ (p t) (Icc a b) t)
  (hp:∀t∈Icc a b,HasDerivWithinAt p Λ (Icc a b) t)
  {t:Real} (ht:t∈Icc a b):
  φ t=φ a+p a*(t-a)+Λ*(t-a)^2/2:=by
 have h:=Stationary.yP (q:=λ _=>Λ) (q1:=λ _=>0)
  (show (0:Real)<=0 by rfl) b3 hp (λ z _=>hasDerivWithinAt_const z (Icc a b) Λ)
  (λ _ _=>by simp) ⟨le_rfl,aj⟩ ht
 have he:φ t-φ a-p a*(t-a)-Λ*(t-a)^2/2=0:=
  abs_eq_zero.mp (le_antisymm (by simpa only [zero_mul] using h) (abs_nonneg _))
 linarith
theorem tP {a b N Λ k:Real} {φ p:Real->Real} {f f1:Real->Complex}
  (aj:a<=b) (hN:0< N) (bd:Λ ≠ 0)
  (b3:∀t∈Icc a b,HasDerivWithinAt φ (p t) (Icc a b) t)
  (hp:∀t∈Icc a b,HasDerivWithinAt p Λ (Icc a b) t)
  (hf:∀t∈Icc a b,HasDerivWithinAt f (f1 t) (Icc a b) t)
  (cX:ContinuousOn f1 (Icc a b)):
  xG N*‖∫ t in a..b,f t*character (N*φ t-k*t)‖<=
   (4/xG (RJ*|Λ|))*(‖f b‖+∫ t in a..b,‖f1 t‖):=by
 let A:=RJ*N*Λ
 let B:=2*RJ*(N*(p a-Λ*a)-k)
 let C:=2*RJ*N*(φ a-p a*a+Λ*a^2/2)
 have J:A ≠ 0:=mul_ne_zero (mul_ne_zero Real.pi_ne_zero hN.ne') bd
 have he (t:Real) (o:t∈Icc a b):character (N*φ t-k*t)=Quadratic.wave A B C t:=by
  rw [character,aP.phase_eq,Quadratic.wave_eq,TJ aj b3 hp o];dsimp [A,B,C];congr 1;push_cast;ring
 have hi:(∫ t in a..b,f t*character (N*φ t-k*t))=∫ t in a..b,f t*Quadratic.wave A B C t:=by
  apply Km;intro t o;rw [uIcc_of_le aj] at o;dsimp only;rw [he t o]
 have h:=Quadratic.oW J aj B C hf cX
 rw [<-hi] at h
 have O: |A| =N*(RJ*|Λ|):=by
  dsimp [A];rw [abs_mul,abs_mul,abs_of_pos ZQ,abs_of_pos hN];ring
 have hs:xG N*(4/xG |A|)=4/xG (RJ*|Λ|):=by
  rw [O,aam hN.le]
  have hn:xG N ≠ 0:=(Real.sqrt_pos.mpr hN).ne'
  field_simp
 calc
  _<=xG N*((4/xG |A|)*(‖f b‖+∫ t in a..b,‖f1 t‖)):=
   mul_le_mul_of_nonneg_left h (XE _)
  _=_:=by rw [<-mul_assoc,hs]
theorem Et {a b N Λ k:Real} {φ p g g1:Real->Real}
  (aj:a<=b) (hN:0< N) (bd:Λ ≠ 0)
  (b3:∀t∈Icc a b,HasDerivWithinAt φ (p t) (Icc a b) t)
  (hp:∀t∈Icc a b,HasDerivWithinAt p Λ (Icc a b) t)
  (hg:∀t∈Icc a b,HasDerivWithinAt g (g1 t) (Icc a b) t)
  (h6:ContinuousOn g1 (Icc a b))
  (ag:∀t∈Icc a b, |g t| <=1)
  (bc:(∀t∈Icc a b,0<=g1 t)\/(∀t∈Icc a b,g1 t<=0)) (z:Complex):
  xG N*‖∫ t in a..b,z*(g t:Complex)*character (N*φ t-k*t)‖<=12*‖z‖/xG |Λ| :=by
 have h:=tP aj hN bd b3 hp
  (λ t J=>(hg t J).ofReal_comp) (Complex.continuous_ofReal.comp_continuousOn h6)
  (k:=k)
 have hv:=aP.n9 aj hg h6 ag bc
 have hb:=ag b ⟨aj,le_rfl⟩
 have O:xG N*‖∫ t in a..b,(g t:Complex)*character (N*φ t-k*t)‖<=12/xG |Λ| :=by
  simp only [VN,SK] at h
  have o:xG |Λ| <=xG (RJ*|Λ|):=
   abz (by nlinarith [abY,abs_nonneg Λ])
  calc
   _<=(4/xG (RJ*|Λ|))*3:=h.trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
   _=12/xG (RJ*|Λ|):=by ring
   _<=_:=div_le_div_of_nonneg_left (by norm_num)
    (Real.sqrt_pos.mpr (abs_pos.mpr bd)) o
 have he:(∫ t in a..b,z*(g t:Complex)*character (N*φ t-k*t))=
   z*(∫ t in a..b,(g t:Complex)*character (N*φ t-k*t)):=by
  simp only [mul_assoc,Xc]
 rw [he,norm_mul]
 calc
  _=‖z‖*(xG N*‖∫ t in a..b,(g t:Complex)*character (N*φ t-k*t)‖):=by ring
  _<=‖z‖*(12/xG |Λ|):=mul_le_mul_of_nonneg_left O (norm_nonneg _)
  _=_:=by ring
theorem N4 {a b N ae σ k:Real} {φ p g g1:Real->Real}
  (aj:a<=b) (hN:0< N) (ak:ae ≠ 0) (aI:0< σ)
  (b3:∀t∈Icc a b,HasDerivWithinAt φ (p t) (Icc a b) t)
  (hp:∀t∈Icc a b,HasDerivWithinAt p (-(ae*σ^2)⁻¹) (Icc a b) t)
  (hg:∀t∈Icc a b,HasDerivWithinAt g (g1 t) (Icc a b) t)
  (h6:ContinuousOn g1 (Icc a b))
  (ag:∀t∈Icc a b, |g t| <=1)
  (bc:(∀t∈Icc a b,0<=g1 t)\/(∀t∈Icc a b,g1 t<=0)) (coeff:Complex):
  xG N*‖∫ t in a..b,dG coeff ae*(g t:Complex)*character (N*φ t-k*t)‖<=
   12*‖coeff‖*σ:=by
 have o: -(ae*σ^2)⁻¹ ≠ 0:=neg_ne_zero.mpr
  (inv_ne_zero (mul_ne_zero ak (pow_ne_zero 2 aI.ne')))
 have h:=Et aj hN o b3 hp hg h6 ag bc (dG coeff ae)
  (k:=k)
 have he:xG |-(ae*σ^2)⁻¹| =1/(xG |ae| *σ):=by
  rw [abs_neg,abs_inv,abs_mul,abs_pow,abs_of_pos aI,
   Real.sqrt_inv,aam (abs_nonneg ae),aby aI.le]
  simp only [one_div]
 rw [B6,he] at h;refine h.trans_eq ?_
 have J:xG |ae| ≠ 0:=(Real.sqrt_pos.mpr (abs_pos.mpr ak)).ne'
 field_simp
end aR.aF
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.Gaps
theorem tO {a b u v N P R C k:Real} (aj:a< b)
  (hau:a<=u) (huv:u< v) (hvb:v<=b) (hN:0< N) (dj:P ≠ R)
  {z0 z1:Complex} (h0:‖z0‖∈Icc 1 2) (h1:‖z1‖∈Icc 1 2):
  xG N*‖∫ t in u..v,amplitude a b z0 z1 t*
   aF.character (N*quadratic u v P R C t-k*t)‖<=100/xG |slope u v P R| :=by
 have o:=V8 huv dj
 have h:=aF.tP huv.le hN o
  (λ t _=>(oc u v P R C t).hasDerivWithinAt)
  (λ t _=>(jw u v P R t).hasDerivWithinAt)
  (λ t _=>(kO a b z0 z1 t).hasDerivWithinAt)
  (kJ a b z0 z1).continuousOn (k:=k)
 have O:=(amplitude_bounds aj h0 h1 (show v∈Icc a b from ⟨hau.trans huv.le,hvb⟩)).2
 have hv:=zC aj h0 h1 hau huv.le hvb
 have J:xG |slope u v P R| <=xG (RJ*|slope u v P R|):=
  abz (by nlinarith [abY,abs_nonneg (slope u v P R)])
 calc
  _<=(4/xG (RJ*|slope u v P R|))*25:=h.trans
   (mul_le_mul_of_nonneg_left (by linarith [Real.pi_lt_four]) (by positivity))
  _=100/xG (RJ*|slope u v P R|):=by ring
  _<=_:=div_le_div_of_nonneg_left (by norm_num)
   (Real.sqrt_pos.mpr (abs_pos.mpr o)) J
theorem Cv {a b u v N P R C k ρ:Real} (aj:a< b)
  (hau:a<=u) (huv:u< v) (hvb:v<=b) (hN:0< N) (cq:0< ρ)
  {z0 z1:Complex} (h0:‖z0‖∈Icc 1 2) (h1:‖z1‖∈Icc 1 2)
  (bJ:∀t∈Icc u v,ρ<= |segment u v P R t-k/N|):
  xG N*‖∫ t in u..v,amplitude a b z0 z1 t*
   aF.character (N*quadratic u v P R C t-k*t)‖<=100/(ρ*xG N):=by
 have bc:(∀t∈Icc u v,0<=slope u v P R)\/(∀t∈Icc u v,slope u v P R<=0):=by
  rcases le_total 0 (slope u v P R) with h | h
  ·
   exact Or.inl (λ _ _=>h)
  ·
   exact Or.inr (λ _ _=>h)
 have h:=Stationary.k9 huv.le (show 0< 2*RJ*N by positivity) cq
  (show (0:Real)<=2 by norm_num)
  (λ t _=>(oc u v P R C t).hasDerivWithinAt)
  (λ t _=>(jw u v P R t).hasDerivWithinAt) continuousOn_const
  (λ t _=>(kO a b z0 z1 t).hasDerivWithinAt)
  (kJ a b z0 z1).continuousOn
  (λ t J=>(amplitude_bounds aj h0 h1 ⟨hau.trans J.1,J.2.trans hvb⟩).2)
  (zC aj h0 h1 hau huv.le hvb) bJ bc
 have he (t:Real):aP.phase ((2*RJ*N)*(quadratic u v P R C t-(k/N)*t))=
   aF.character (N*quadratic u v P R C t-k*t):=by
  rw [aF.character];congr 1;field_simp [hN.ne']
 simp_rw [he] at h
 have O:(4*2+(1+4*RJ))/((2*RJ*N)*ρ)<=100/(N*ρ):=by
  calc
   _<=100/((2*RJ*N)*ρ):=div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)
   _<=_:=div_le_div_of_nonneg_left (by norm_num) (mul_pos hN cq)
    (by nlinarith [mul_pos hN cq,abY])
 have o:0< xG N:=Real.sqrt_pos.mpr hN
 refine (mul_le_mul_of_nonneg_left (h.trans O) o.le).trans_eq ?_;field_simp [cq.ne',hN.ne',o.ne'];nlinarith [YO hN.le]
lemma Nz {u v P R x ρ:Real} (huv:u< v) (dj:P<=R)
  (hx:x∉Icc (P-ρ) (R+ρ)):
  ∀t∈Icc u v,ρ<= |segment u v P R t-x| :=by
 intro t J
 have hp:=oA huv (show P∈Icc P R from ⟨le_rfl,dj⟩)
  (show R∈Icc P R from ⟨dj,le_rfl⟩) J
 by_cases o:x< P-ρ
 ·
  linarith [le_abs_self (segment u v P R t-x),hp.1]
 ·
  have O:R+ρ< x:=lt_of_not_ge (λ h=>hx ⟨le_of_not_gt o,h⟩)
  linarith [neg_le_abs (segment u v P R t-x),hp.2]
lemma JO {L Λ:Real} (hL:0< L) (bd:1/(4*L)<=Λ):
  1/xG |Λ| <=2*xG L:=by
 have o:0< Λ:=lt_of_lt_of_le (by positivity) bd
 rw [abs_of_pos o]
 have J:xG (1/(4*L))=(2*xG L)⁻¹:=by
  rw [one_div,Real.sqrt_inv,aam (by norm_num:(0:Real)<=4)]
  have t:xG (4:Real)=2:=by
   rw [show (4:Real)=(2:Real)^2 by norm_num,aby (by norm_num:(0:Real)<=2)]
  rw [t]
 calc
  _<=1/xG (1/(4*L)):=one_div_le_one_div_of_le (by positivity) (abz bd)
  _=_:=by rw [J,one_div,inv_inv]
end aR.Gaps
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.Gaps
variable {ι:Type*} [Fintype ι]
lemma PN {S:ι->Set Real} (hS:Pairwise λ i j=>Disjoint (S i) (S j))
  {x C D:Real} (hC:0<=C) (hD:0<=D) {f:ι->Complex}
  (ag:∀i,‖f i‖<=C) (et:∀i,x∉S i->‖f i‖<=D):
  ‖∑ i,f i‖<=C+(y9 ι:Real)*D:=by
 classical
 refine (norm_sum_le _ _).trans ?_
 by_cases t:∃i,x∈S i
 ·
  obtain ⟨i,hi⟩:=t
  have o (j:ι):‖f j‖<=(if j=i then C else 0)+D:=by
   by_cases hj:j=i
   ·
    simp only [hj];exact (ag i).trans (le_add_of_nonneg_right hD)
   ·
    simp only [ite_eq_right hj,zero_add]
    exact et j (λ O=>Set.disjoint_left.mp (hS hj) O hi)
  simpa only [XL,Finset.sum_ite_eq',Kq,
   ite_true,Xg,Xm,nsmul_eq_mul] using S6 (λ j (_:j∈Zt)=>o j)
 ·
  have o (j:ι):‖f j‖<=D:=et j (λ hj=>t ⟨j,hj⟩)
  have J:=S6 (λ j (_:j∈Zt)=>o j)
  simp only [Xg,Xm,nsmul_eq_mul] at J;exact J.trans (le_add_of_nonneg_left hC)
theorem NW (a b u v P R C:ι->Real) (z0 z1:ι->Complex)
  {L ρ N k:Real} (hL:0< L) (cq:0< ρ) (hN:0< N)
  (aj:∀i,a i< b i) (hau:∀i,a i<=u i) (huv:∀i,u i< v i)
  (hvb:∀i,v i<=b i) (h0:∀i,‖z0 i‖∈Icc 1 2) (h1:∀i,‖z1 i‖∈Icc 1 2)
  (aH:∀i,1/(4*L)<=slope (u i) (v i) (P i) (R i))
  (bg:Pairwise λ i j=>Disjoint (Icc (P i-ρ) (R i+ρ)) (Icc (P j-ρ) (R j+ρ))):
  ‖(xG N:Complex)*∑ i,∫ t in (u i)..(v i),amplitude (a i) (b i) (z0 i) (z1 i) t*
   aF.character (N*quadratic (u i) (v i) (P i) (R i) (C i) t-k*t)‖<=
   200*xG L+100*(y9 ι:Real)/(ρ*xG N):=by
 have o:0<=xG N:=XE N
 have J (i:ι):P i< R i:=by
  have hp:0< slope (u i) (v i) (P i) (R i):=lt_of_lt_of_le (by positivity) (aH i)
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr (huv i))).mp hp)
 rw [Nk]
 have h:=PN bg (x:=k/N) (by positivity:0<=200*xG L)
  (by positivity:0<=100/(ρ*xG N)) (f:=λ i=>(xG N:Complex)*
   ∫ t in (u i)..(v i),amplitude (a i) (b i) (z0 i) (z1 i) t*
    aF.character (N*quadratic (u i) (v i) (P i) (R i) (C i) t-k*t))
  (λ i=>?_) (λ i hi=>?_)
 ·
  exact h.trans_eq (by ring)
 ·
  rw [norm_mul,VN,SK,abs_of_nonneg o]
  exact (tO (aj i) (hau i) (huv i) (hvb i) hN (J i).ne
   (h0 i) (h1 i)).trans (by
    have h:=mul_le_mul_of_nonneg_left (JO hL (aH i)) (by norm_num:(0:Real)<=100)
    have O:100/xG |slope (u i) (v i) (P i) (R i)| <=100*(2*xG L):=by
     simpa only [mul_one_div] using h
    exact O.trans_eq (by ring))
 ·
  rw [norm_mul,VN,SK,abs_of_nonneg o]
  exact Cv (aj i) (hau i) (huv i) (hvb i) hN cq (h0 i) (h1 i)
   (Nz (huv i) (J i).le hi)
theorem Bp (a b u v P R C:ι->Real) (z0 z1:ι->Complex)
  {av N k:Real} (hN:0< N)
  (aj:∀i,a i< b i) (hau:∀i,a i<=u i) (huv:∀i,u i< v i)
  (hvb:∀i,v i<=b i) (dj:∀i,P i ≠ R i)
  (h0:∀i,‖z0 i‖∈Icc 1 2) (h1:∀i,‖z1 i‖∈Icc 1 2)
  (an:∀i,1/xG |slope (u i) (v i) (P i) (R i)| <=av):
  ‖(xG N:Complex)*∑ i,∫ t in (u i)..(v i),amplitude (a i) (b i) (z0 i) (z1 i) t*
   aF.character (N*quadratic (u i) (v i) (P i) (R i) (C i) t-k*t)‖<=
   100*(y9 ι:Real)*av:=by
 rw [Nk];refine (norm_sum_le _ _).trans ?_
 have o (i:ι):‖(xG N:Complex)*∫ t in (u i)..(v i),amplitude (a i) (b i) (z0 i) (z1 i) t*
   aF.character (N*quadratic (u i) (v i) (P i) (R i) (C i) t-k*t)‖<=100*av:=by
  rw [norm_mul,VN,SK,abs_of_nonneg (XE N)]
  exact (tO (aj i) (hau i) (huv i) (hvb i) hN (dj i) (h0 i) (h1 i)).trans
   (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (an i) (by norm_num:(0:Real)<=100))
 have h:=S6 (λ i (_:i∈Zt)=>o i)
 simpa only [Xg,Xm,nsmul_eq_mul,mul_left_comm,mul_assoc] using h
end aR.Gaps
open MeasureTheory Set
open scoped Interval Topology BigOperators
namespace aR.Gaps
noncomputable def S5 {Y:Type*} (u v:Real) (f:Fin 3->Real->Y) (t:Real):Y:=
 if t<=u then f 0 t else if t<=v then f 1 t else f 2 t
lemma Xx {Y:Type*} {a u v b:Real} (huv:u< v) (f:Fin 3->Real->Y)
  (iH:f 0 u=f 1 u) (il:f 1 v=f 2 v) (i:Fin 3) {t:Real}
  (ht:t∈Icc (![a,u,v] i) (![u,v,b] i)):S5 u v f t=f i t:=by
 fin_cases i
 ·
  exact ite_eq_left ht.2
 ·
  change S5 u v f t=f 1 t
  have o:u<=t/\t<=v:=ht
  unfold S5
  by_cases h:t<=u
  ·
   rw [ite_eq_left h]
   have he:t=u:=le_antisymm h o.1
   subst t;exact iH
  ·
   rw [ite_eq_right h,ite_eq_left o.2]
 ·
  change S5 u v f t=f 2 t
  have o:v<=t/\t<=b:=ht
  unfold S5
  rw [ite_eq_right (by linarith)]
  by_cases h:t<=v
  ·
   rw [ite_eq_left h]
   have he:t=v:=le_antisymm h o.1
   subst t;exact il
  ·
   rw [ite_eq_right h]
lemma Gb {Y:Type*} [TopologicalSpace Y] {u v:Real} (huv:u< v)
  {f:Fin 3->Real->Y} (hf:∀i,Continuous (f i))
  (iH:f 0 u=f 1 u) (il:f 1 v=f 2 v):Continuous (S5 u v f):=by
 apply (hf 0).if_le ((hf 1).if_le (hf 2) continuous_id continuous_const ?_) continuous_id continuous_const ?_
 ·
  intro t o;change t=v at o;subst t;exact il
 ·
  intro t o;change t=u at o;subst t;change f 0 u=if u<=v then f 1 u else f 2 u;rw [ite_eq_left huv.le];exact iH
structure Gap (a b x0 x1 P R:Real) where
 u:Real
 v:Real
 hau:a< u
 huv:u< v
 hvb:v< b
namespace Gap
variable {a b x0 x1 P R:Real} (D:Gap a b x0 x1 P R)
noncomputable def left:Fin 3->Real:=![a,D.u,D.v]
noncomputable def right:Fin 3->Real:=![D.u,D.v,b]
noncomputable def SD (_D:Gap a b x0 x1 P R):Fin 3->Real:=![x0,P,R]
noncomputable def Qe (_D:Gap a b x0 x1 P R):Fin 3->Real:=![P,R,x1]
noncomputable def phase:Fin 3->Real->Real:=
 let f0:=quadratic a D.u x0 P 0
 let f1:=quadratic D.u D.v P R (f0 D.u)
 ![f0,f1,quadratic D.v b R x1 (f1 D.v)]
noncomputable def derivative (i:Fin 3):Real->Real:=
 segment (D.left i) (D.right i) (D.SD i) (D.Qe i)
noncomputable def curvature (i:Fin 3):Real:=
 slope (D.left i) (D.right i) (D.SD i) (D.Qe i)
noncomputable def Ed:Real->Real:=S5 D.u D.v D.phase
noncomputable def dV:Real->Real:=S5 D.u D.v D.derivative
lemma positive (i:Fin 3):D.left i< D.right i:=by
 fin_cases i<;>first | exact D.hau | exact D.huv | exact D.hvb
lemma subset (i:Fin 3):Icc (D.left i) (D.right i)⊆ Icc a b:=by
 intro t o
 fin_cases i
 ·
  exact ⟨o.1,o.2.trans (D.huv.trans D.hvb).le⟩
 ·
  exact ⟨D.hau.le.trans o.1,o.2.trans D.hvb.le⟩
 ·
  exact ⟨(D.hau.trans D.huv).le.trans o.1,o.2⟩
lemma cover {t:Real} (ht:t∈Icc a b):∃i,t∈Icc (D.left i) (D.right i):=by
 by_cases o:t<=D.u
 ·
  exact ⟨0,ht.1,o⟩
 ·
  by_cases J:t<=D.v
  ·
   exact ⟨1,(lt_of_not_ge o).le,J⟩
  ·
   exact ⟨2,(lt_of_not_ge J).le,ht.2⟩
lemma Jj:D.phase 0 D.u=D.phase 1 D.u/\D.phase 1 D.v=D.phase 2 D.v:=by
 simp [phase,MJ]
lemma qJ:D.derivative 0 D.u=D.derivative 1 D.u/\
  D.derivative 1 D.v=D.derivative 2 D.v:=by
 simp [derivative,left,right,SD,Qe,qz D.hau,
  qz D.huv,z4]
lemma SO (i:Fin 3) (t:Real):HasDerivAt (D.phase i) (D.derivative i t) t:=by
 fin_cases i<;>exact oc _ _ _ _ _ _
lemma F9 (i:Fin 3) (t:Real):HasDerivAt (D.derivative i) (D.curvature i) t:=
 jw _ _ _ _ _
lemma phase_eq (i:Fin 3):EqOn D.Ed (D.phase i) (Icc (D.left i) (D.right i)):=
 λ _ ht=>Xx D.huv D.phase D.Jj.1 D.Jj.2 i ht
lemma qB (i:Fin 3):EqOn D.dV (D.derivative i) (Icc (D.left i) (D.right i)):=
 λ _ ht=>Xx D.huv D.derivative D.qJ.1 D.qJ.2 i ht
lemma continuous_phase:Continuous D.Ed:=
 Gb D.huv (λ i=>continuous_iff_continuousAt.mpr (λ t=>(D.SO i t).continuousAt))
  D.Jj.1 D.Jj.2
lemma continuous_derivative:Continuous D.dV:=
 Gb D.huv (λ i=>continuous_iff_continuousAt.mpr (λ t=>(D.F9 i t).continuousAt))
  D.qJ.1 D.qJ.2
lemma kP:D.dV a=x0/\D.dV b=x1:=by
 constructor
 ·
  rw [D.qB 0 (show a∈Icc (D.left 0) (D.right 0) from ⟨le_rfl,D.hau.le⟩)];exact z4 _ _ _ _
 ·
  rw [D.qB 2 (show b∈Icc (D.left 2) (D.right 2) from ⟨D.hvb.le,le_rfl⟩)];exact qz D.hvb _ _
noncomputable def jD (N:Real) (z0:Complex):=z0*aF.character (-N*D.phase 0 a)
noncomputable def jc (N:Real) (z1:Complex):=z1*aF.character (-N*D.phase 2 b)
noncomputable def amp (N:Real) (z0 z1:Complex):=amplitude a b (D.jD N z0) (D.jc N z1)
noncomputable def ampFirst (N:Real) (z0 z1:Complex):=jG a b (D.jD N z0) (D.jc N z1)
noncomputable def ampSecond (N:Real) (z0 z1:Complex):=jT a b (D.jD N z0) (D.jc N z1)
noncomputable def wave (N:Real) (z0 z1:Complex) (t:Real):=D.amp N z0 z1 t*aF.character (N*D.Ed t)
lemma m7 (N:Real) (z0 z1:Complex):‖D.jD N z0‖=‖z0‖/\‖D.jc N z1‖=‖z1‖:=by
 simp only [jD,jc,norm_mul,aF.norm_character,mul_one,and_self]
lemma continuous_wave (N:Real) (z0 z1:Complex):Continuous (D.wave N z0 z1):=by
 unfold wave aF.character
 simp_rw [aP.phase_eq]
 exact (Md _ _ _ _).mul
  (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
   (continuous_const.mul (continuous_const.mul D.continuous_phase)))))
lemma wave_eq (N:Real) (z0 z1:Complex) (i:Fin 3):EqOn (D.wave N z0 z1)
  (λ t=>D.amp N z0 z1 t*aF.character (N*D.phase i t)) (Icc (D.left i) (D.right i)):=by
 intro t o;rw [wave,D.phase_eq i o]
lemma sP (N:Real) (z0 z1:Complex):D.wave N z0 z1 a=z0/\D.wave N z0 z1 b=z1:=by
 constructor
 ·
  rw [D.wave_eq N z0 z1 0 (show a∈Icc (D.left 0) (D.right 0) from ⟨le_rfl,D.hau.le⟩)];exact Mt a b N _ _ z0 z1
 ·
  rw [D.wave_eq N z0 z1 2 (show b∈Icc (D.left 2) (D.right 2) from ⟨D.hvb.le,le_rfl⟩)];exact K8 (D.hau.trans (D.huv.trans D.hvb)) N _ _ z0 z1
lemma wave_bounds {N m M t:Real} {z0 z1:Complex} (h0:‖z0‖∈Icc m M) (h1:‖z1‖∈Icc m M)
  (ht:t∈Icc a b):‖D.wave N z0 z1 t‖∈Icc m M:=by
 rw [wave,norm_mul,aF.norm_character,mul_one]
 exact amplitude_bounds (D.hau.trans (D.huv.trans D.hvb))
  (by rwa [(D.m7 N z0 z1).1]) (by rwa [(D.m7 N z0 z1).2]) ht
lemma R8 {d t:Real} (h0:x0∈Icc d (1-d)) (h1:x1∈Icc d (1-d))
  (hP:P∈Icc d (1-d)) (hR:R∈Icc d (1-d)) (ht:t∈Icc a b):
  D.dV t∈Icc d (1-d):=by
 obtain ⟨i,hi⟩:=D.cover ht;rw [D.qB i hi];apply oA (D.positive i) _ _ hi
 ·
  fin_cases i<;>first | exact h0 | exact hP | exact hR
 ·
  fin_cases i<;>first | exact hP | exact hR | exact h1
theorem regularity:∃M:Real,0<=M/\∀(N:Real) (z0 z1:Complex),
  ‖z0‖∈Icc 1 2->‖z1‖∈Icc 1 2->
  Continuous (D.ampSecond N z0 z1)/\∀i t,t∈Icc (D.left i) (D.right i)->
   HasDerivWithinAt (D.phase i) (D.dV t) (Icc (D.left i) (D.right i)) t/\
   HasDerivWithinAt D.dV (D.curvature i) (Icc (D.left i) (D.right i)) t/\
   HasDerivAt (λ _:Real=>D.curvature i) 0 t/\
   HasDerivAt (D.amp N z0 z1) (D.ampFirst N z0 z1 t) t/\
   HasDerivAt (D.ampFirst N z0 z1) (D.ampSecond N z0 z1 t) t/\
   |D.curvature i| <=M/\‖D.amp N z0 z1 t‖<=M/\
   ‖D.ampFirst N z0 z1 t‖<=M/\‖D.ampSecond N z0 z1 t‖<=M:=by
 have J:a< b:=D.hau.trans (D.huv.trans D.hvb)
 let C:=∑ i, |D.curvature i|
 let A:=(1+4*RJ)/(b-a)
 let B:=(4*RJ+8*RJ^2)/(b-a)^2
 have hC:0<=C:=aaf (λ _ _=>abs_nonneg _)
 have hA:0<=A:=by dsimp [A]; positivity
 have hB:0<=B:=by dsimp [B]; positivity
 refine ⟨2+C+A+B,by positivity,?_⟩
 intro N z0 z1 h0 h1
 have O:‖D.jD N z0‖∈Icc 1 2:=by rwa [(D.m7 N z0 z1).1]
 have jb:‖D.jc N z1‖∈Icc 1 2:=by rwa [(D.m7 N z0 z1).2]
 refine ⟨Bl _ _ _ _,?_⟩;intro i t o
 have hc: |D.curvature i| <=C:=Yz (λ j _=>abs_nonneg (D.curvature j)) (Kq i)
 have hm:=(amplitude_bounds J O jb (D.subset i o)).2
 have hd:=nT J O jb (D.subset i o)
 refine ⟨?_,(D.F9 i t).hasDerivWithinAt.congr_of_mem (D.qB i) o,
  hasDerivAt_const t _,kO _ _ _ _ _,oX _ _ _ _ _,
  by linarith,by dsimp [amp]; linarith,by dsimp [ampFirst]; linarith [hd.1],
  by dsimp [ampSecond]; linarith [hd.2]⟩
 rw [D.qB i o];exact (D.SO i t).hasDerivWithinAt
lemma MQ (N k:Real) (z0 z1:Complex):
  (∫ t in a..b,D.wave N z0 z1 t*aF.character (-k*t))=
   ∑ i,∫ t in (D.left i)..(D.right i),D.amp N z0 z1 t*
    aF.character (N*D.phase i t-k*t):=by
 let F:=λ t=>D.wave N z0 z1 t*aF.character (-k*t)
 have o:Continuous F:=by
  apply (D.continuous_wave N z0 z1).mul;simp_rw [aF.character,aP.phase_eq];fun_prop
 have he (i:Fin 3):(∫ t in (D.left i)..(D.right i),F t)=
   ∫ t in (D.left i)..(D.right i),D.amp N z0 z1 t*aF.character (N*D.phase i t-k*t):=by
  apply Km;rw [uIcc_of_le (D.positive i).le];intro t J;dsimp [F];rw [D.wave_eq N z0 z1 i J,mul_assoc,<-aF.character_add];congr 2;ring
 simp_rw [<-he];rw [acB];change (∫ t in a..b,F t)=(∫ t in a..D.u,F t)+(∫ t in D.u..D.v,F t)+(∫ t in D.v..b,F t)
 rw [S9 (o.intervalIntegrable a D.u)
  (o.intervalIntegrable D.u D.v),S9
   (o.intervalIntegrable a D.v) (o.intervalIntegrable D.v b)]
end Gap
theorem X4 {a b x0 x1 P R L av:Real} (aj:a< b) (hL:0< L)
  (bt:R-P=(b-a)/(4*L)) (hP:P ≠ x0) (hR:R ≠ x1) (a8:0< av):
  ∃D:Gap a b x0 x1 P R,1/xG |D.curvature 0| <=av/\
   1/xG |D.curvature 2| <=av/\1/(4*L)<=D.curvature 1:=by
 obtain ⟨u,v,hau,huv,hvb,_,_,o,J,t⟩:=QS aj hL bt hP hR a8;exact ⟨⟨u,v,hau,huv,hvb⟩,o,J,t⟩
end aR.Gaps
open MeasureTheory Set Filter
open scoped Interval Topology BigOperators
namespace aR.Gaps
variable {ι:Type*} [Fintype ι]
theorem RW (a b x0 x1 P R:ι->Real) (D:∀i,Gap (a i) (b i) (x0 i) (x1 i) (P i) (R i))
  (z0 z1:ι->Complex) {L ρ av N k:Real} (hL:0< L) (cq:0< ρ) (hN:0< N)
  (hP:∀i,P i ≠ x0 i) (hR:∀i,R i ≠ x1 i)
  (h0:∀i,‖z0 i‖∈Icc 1 2) (h1:∀i,‖z1 i‖∈Icc 1 2)
  (di:∀i,1/xG |(D i).curvature 0| <=av)
  (dg:∀i,1/xG |(D i).curvature 2| <=av)
  (aH:∀i,1/(4*L)<=(D i).curvature 1)
  (bg:Pairwise λ i j=>Disjoint (Icc (P i-ρ) (R i+ρ)) (Icc (P j-ρ) (R j+ρ))):
  ‖(xG N:Complex)*∑ i,∫ t in (a i)..(b i),(D i).wave N (z0 i) (z1 i) t*
   aF.character (-k*t)‖<=
   200*xG L+200*(y9 ι:Real)*av+100*(y9 ι:Real)/(ρ*xG N):=by
 let I (i:ι) (j:Fin 3):Complex:=∫ t in ((D i).left j)..((D i).right j),
  (D i).amp N (z0 i) (z1 i) t*aF.character (N*(D i).phase j t-k*t)
 have J (i:ι):a i< b i:=(D i).hau.trans ((D i).huv.trans (D i).hvb)
 have O (i:ι):‖(D i).jD N (z0 i)‖∈Icc 1 2:=by
  rw [((D i).m7 N (z0 i) (z1 i)).1];exact h0 i
 have o (i:ι):‖(D i).jc N (z1 i)‖∈Icc 1 2:=by
  rw [((D i).m7 N (z0 i) (z1 i)).2];exact h1 i
 have a1:‖(xG N:Complex)*∑ i,I i 0‖<=100*(y9 ι:Real)*av:=
  Bp a b a (λ i=>(D i).u) x0 P (λ _=>0)
   (λ i=>(D i).jD N (z0 i)) (λ i=>(D i).jc N (z1 i))
   hN J (λ _=>le_rfl) (λ i=>(D i).hau) (λ i=>((D i).huv.trans (D i).hvb).le)
   (λ i=>(hP i).symm) O o di
 have b7:‖(xG N:Complex)*∑ i,I i 1‖<=
   200*xG L+100*(y9 ι:Real)/(ρ*xG N):=
  NW a b (λ i=>(D i).u) (λ i=>(D i).v) P R
   (λ i=>(D i).phase 0 (D i).u) (λ i=>(D i).jD N (z0 i))
   (λ i=>(D i).jc N (z1 i)) hL cq hN J (λ i=>(D i).hau.le)
   (λ i=>(D i).huv) (λ i=>(D i).hvb.le) O o aH bg
 have aG:‖(xG N:Complex)*∑ i,I i 2‖<=100*(y9 ι:Real)*av:=
  Bp a b (λ i=>(D i).v) b R x1 (λ i=>(D i).phase 1 (D i).v)
   (λ i=>(D i).jD N (z0 i)) (λ i=>(D i).jc N (z1 i))
   hN J (λ i=>((D i).hau.trans (D i).huv).le) (λ i=>(D i).hvb) (λ _=>le_rfl)
   hR O o dg
 have he:(∑ i,∫ t in (a i)..(b i),(D i).wave N (z0 i) (z1 i) t*aF.character (-k*t))=
   (∑ i,I i 0)+(∑ i,I i 1)+(∑ i,I i 2):=by
  simp_rw [(λ i=>(D i).MQ N k (z0 i) (z1 i)),acB]
  exact (Finset.sum_add_distrib.trans (congrArg (λ z=>z+∑ i,I i 2) XL))
 rw [he,mul_add,mul_add]
 calc
  _<=(‖(xG N:Complex)*∑ i,I i 0‖+‖(xG N:Complex)*∑ i,I i 1‖)+
    ‖(xG N:Complex)*∑ i,I i 2‖:=
   (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  _<=(100*(y9 ι:Real)*av+(200*xG L+
    100*(y9 ι:Real)/(ρ*xG N)))+100*(y9 ι:Real)*av:= add_le_add (add_le_add a1 b7) aG
  _=_:=by ring
end aR.Gaps
open MeasureTheory Set
open scoped Interval Topology BigOperators ComplexConjugate
namespace aR.Gaps
lemma qU (F:Real->Complex) (a b:Real) (k:Int):
  (∫ t in (1-b)..(1-a),conj (F (1-t))*aF.character (-(k:Real)*t))=
   conj (∫ t in a..b,F t*aF.character (-(k:Real)*t)):=by
 have he (t:Real):aF.character (-(k:Real)*t)=
   conj (aF.character (-(k:Real)*(1-t))):=by
  rw [<-aF.m5,
   show -(-(k:Real)*(1-t))= -(k:Real)*t+(k:Real) by ring,aF.Dh]
 have hp (t:Real):conj (F (1-t))*aF.character (-(k:Real)*t)=
   conj (F (1-t)*aF.character (-(k:Real)*(1-t))):=by
  rw [map_mul,<-he]
 simp_rw [hp]
 rw [intervalIntegral.integral_comp_sub_left (λ t=>conj (F t*aF.character (-(k:Real)*t))) 1,
  show (1-(1-a))=a by ring,show (1-(1-b))=b by ring,
  aaU]
end aR.Gaps
noncomputable section
open Set MeasureTheory
open scoped BigOperators Interval ComplexConjugate
namespace aR.jY
lemma Mw (N k:Nat) (φ:Real->Real) (f:Real->Complex) (t:Real):
  wave N φ f t*aF.character (-(k:Real)*t)=
   f t*aF.character ((N:Real)*φ t-(k:Real)*t):=by
 rw [wave,mul_assoc,<-aF.character_add];congr 2;ring
set_option maxHeartbeats 700000 in
lemma Dr (N k:Nat) (φ:Real->Real) (f:Real->Complex) (a b:Real):
  (∫ t in (1-b)..(1-a),conj (f (1-t))*
   aF.character ((N:Real)*(-φ (1-t))-(k:Real)*t))=
   conj (∫ t in a..b,f t*aF.character ((N:Real)*φ t-(k:Real)*t)):=by
 calc
  _=∫ t in (1-b)..(1-a),conj (wave N φ f (1-t))*aF.character (-(k:Real)*t):=by
   apply Km;intro t _;dsimp only
   rw [<-Mw N k (λ t=> -φ (1-t)) (λ t=>conj (f (1-t))),ME]
  _=conj (∫ t in a..b,wave N φ f t*aF.character (-(k:Real)*t)):=by
   simpa only [Y8] using Gaps.qU (wave N φ f) a b (k:Int)
  _=_:=by
   apply congrArg (starRingEnd ℂ);apply Km;intro t _;exact Mw N k φ f t
theorem Pe {ι:Type*} [Fintype ι]
  (a b:ι->Real) (ai:∀i,a i< b i)
  (br:∀i,0<=a i/\b i<=1/2)
  (bg:Pairwise (λ i j=>b i<=a j\/b j<=a i))
  (aC:∀t∈Icc (0:Real) (1/2),∃i,t∈Icc (a i) (b i))
  (N:Nat) (d M U K:Real) (φ p cd cb:ι->Real->Real) (f ci co:ι->Real->Complex)
  (aL:∀i,oD (a i) (b i) d M (φ i) (p i) (cd i) (cb i))
  (cA:∀i,jU (a i) (b i) M (f i) (ci i) (co i))
  (P:Real->Real) (F:Real->Complex)
  (fZ:∀i,EqOn P (p i) (Icc (a i) (b i)))
  (gb:∀i,EqOn F (wave N (φ i) (f i)) (Icc (a i) (b i)))
  (hF0:F 0=1) (hFmid:F (1/2)=1)
  (hFbound:∀t∈Icc (0:Real) (1/2),1<=‖F t‖/\‖F t‖<=U)
  (b2:∀k:Nat,k< N->
   let S:=∑ i,∫ t in a i..b i,f i t*aF.character ((N:Real)*φ i t-(k:Real)*t)
   xG N*‖S+conj S‖<=K):
  ∃(B:C(UnitAddCircle,Complex)) (s:Nat->Real) (Q:Real->Real)
   (Φ c0 c1:Nat->Real->Real) (G gM go:Nat->Real->Complex),
   Monotone s/\s 0=0/\s (y9 (ι × Bool))=1/\Q 0=Q 1/\
   (∀t,B (-t)=conj (B t)/\1<=‖B t‖/\‖B t‖<=U)/\
   (∀k:Nat,k< N->xG N*‖fourierCoeff B (k:Int)‖<=K)/\
   ∀i< y9 (ι × Bool),let J:=Icc (s i) (s (i+1))
    ContinuousOn (c1 i) J/\ContinuousOn (go i) J/\
    ∀t∈J,HasDerivWithinAt (Φ i) (Q t) J t/\
     HasDerivWithinAt Q (c0 i t) J t/\
     HasDerivWithinAt (c0 i) (c1 i t) J t/\
     HasDerivWithinAt (G i) (gM i t) J t/\
     HasDerivWithinAt (gM i) (go i t) J t/\
     d<=Q t/\Q t<=1-d/\ |c0 i t| <=M/\ |c1 i t| <=M/\
     ‖G i t‖<=M/\‖gM i t‖<=M/\‖go i t‖<=M/\
     B (t:UnitAddCircle)=
      G i t*VT ((2*(RJ:Complex)*Ro)*((N:Real)*Φ i t:Real)):=by
 classical
 let A (u:ι × Bool):Real:=if u.2 then a u.1 else 1-b u.1
 let C (u:ι × Bool):Real:=if u.2 then b u.1 else 1-a u.1
 let ψ (u:ι × Bool):Real->Real:=if u.2 then φ u.1 else λ t=> -φ u.1 (1-t)
 let q (u:ι × Bool):Real->Real:=if u.2 then p u.1 else λ t=>p u.1 (1-t)
 let c0 (u:ι × Bool):Real->Real:=if u.2 then cd u.1 else λ t=> -cd u.1 (1-t)
 let c1 (u:ι × Bool):Real->Real:=if u.2 then cb u.1 else λ t=>cb u.1 (1-t)
 let g (u:ι × Bool):Real->Complex:=if u.2 then f u.1 else λ t=>conj (f u.1 (1-t))
 let g2 (u:ι × Bool):Real->Complex:=if u.2 then ci u.1 else λ t=> -conj (ci u.1 (1-t))
 let gr (u:ι × Bool):Real->Complex:=if u.2 then co u.1 else λ t=>conj (co u.1 (1-t))
 let PR:=Partition.reflection id P
 let WR:=Partition.reflection (conj:Complex->Complex) F
 have b7:conj (F (1/2))=F (1/2):=by rw [hFmid]; simp
 have hlen' (u:ι × Bool):A u< C u:=by
  rcases u with ⟨i,s⟩
  cases s<;>dsimp [A,C]<;>linarith [ai i]
 have em (u:ι × Bool):0<=A u/\C u<=1:=by
  rcases u with ⟨i,s⟩
  cases s<;>dsimp [A,C]<;>constructor<;>linarith [(br i).1,(br i).2]
 have hsep':Pairwise (λ u v:ι × Bool=>C u<=A v\/C v<=A u):=by
  rintro ⟨i,s⟩ ⟨j,t⟩ a6
  cases s<;>cases t<;>dsimp [A,C]
  ·
   have aM:i ≠ j:=λ h=>a6 (aaK h rfl)
   rcases bg aM with h | h
   ·
    exact Or.inr (by linarith)
   ·
    exact Or.inl (by linarith)
  ·
   exact Or.inr (by linarith [(br i).2,(br j).2])
  ·
   exact Or.inl (by linarith [(br i).2,(br j).2])
  ·
   exact bg (λ h=>a6 (aaK h rfl))
 have dm:∀t∈Icc (0:Real) 1,∃u,t∈Icc (A u) (C u):=by
  intro t ht
  by_cases h:t<=1/2
  ·
   obtain ⟨i,hi⟩:=aC t ⟨ht.1,h⟩;exact ⟨(i,true),hi⟩
  ·
   obtain ⟨i,hi⟩:=aC (1-t) ⟨by linarith [ht.2],by linarith⟩
   refine ⟨(i,false),?_⟩
   constructor<;>dsimp [A,C]<;>linarith [hi.1,hi.2]
 have bw (u:ι × Bool):oD (A u) (C u) d M (ψ u) (q u) (c0 u) (c1 u):=by
  rcases u with ⟨i,s⟩;cases s
  ·
   exact Gw (aL i)
  ·
   exact aL i
 have cm (u:ι × Bool):jU (A u) (C u) M (g u) (g2 u) (gr u):=by
  rcases u with ⟨i,s⟩;cases s
  ·
   exact AH (cA i)
  ·
   exact cA i
 have eY (u:ι × Bool) (t:Real) (ht:t∈Icc (A u) (C u)):q u t=PR t:=by
  rcases u with ⟨i,s⟩;cases s
  ·
   change p i (1-t)=Partition.reflection id P t
   rw [Partition.lC id P rfl (by
    have h:1-b i<=t:=ht.1
    linarith [(br i).2])]
   exact (fZ i (qG (a i) (b i) ht)).symm
  ·
   change p i t=Partition.reflection id P t;rw [Partition.jS id P (ht.2.trans (br i).2)];exact (fZ i ht).symm
 have dR (u:ι × Bool) (t:Real) (ht:t∈Icc (A u) (C u)):
   wave N (ψ u) (g u) t=WR t:=by
  rcases u with ⟨i,s⟩;cases s
  ·
   change wave N (λ t=> -φ i (1-t)) (λ t=>conj (f i (1-t))) t=
    Partition.reflection (conj:Complex->Complex) F t
   rw [ME,Partition.lC _ F b7 (by
    have h:1-b i<=t:=ht.1
    linarith [(br i).2])]
   exact congrArg conj (gb i (qG (a i) (b i) ht)).symm
  ·
   change wave N (φ i) (f i) t=Partition.reflection (conj:Complex->Complex) F t;rw [Partition.jS _ F (ht.2.trans (br i).2)];exact (gb i ht).symm
 have hpMatch:∀u v t,t∈Icc (A u) (C u)->t∈Icc (A v) (C v)->q u t=q v t:=
  λ u v t hu hv=>(eY u t hu).trans (eY v t hv).symm
 have hpEnd:∀u v,0∈Icc (A u) (C u)->1∈Icc (A v) (C v)->q u 0=q v 1:=by
  intro u v hu hv;rw [eY u _ hu,eY v _ hv];norm_num [PR,Partition.reflection]
 have hwMatch:∀u v t,t∈Icc (A u) (C u)->t∈Icc (A v) (C v)->
   wave N (ψ u) (g u) t=wave N (ψ v) (g v) t:=
  λ u v t hu hv=>(dR u t hu).trans (dR v t hv).symm
 have hwEnd:∀u v,0∈Icc (A u) (C u)->1∈Icc (A v) (C v)->
   wave N (ψ u) (g u) 0=wave N (ψ v) (g v) 1:=by
  intro u v hu hv;rw [dR u _ hu,dR v _ hv];norm_num [WR,Partition.reflection,hF0]
 have hwReflect:∀u v t,t∈Icc (A u) (C u)->1-t∈Icc (A v) (C v)->
   wave N (ψ v) (g v) (1-t)=conj (wave N (ψ u) (g u) t):=by
  intro u v t hu hv;rw [dR v _ hv,dR u _ hu]
  exact Partition.Bn (conj:Complex->Complex) F (λ z=>star_star z) b7 t
 have hNorm:∀u t,t∈Icc (A u) (C u)->1<=‖g u t‖/\‖g u t‖<=U:=by
  intro u t ht;rw [<-norm_wave N (ψ u) (g u) t,dR u t ht]
  apply Partition.Fp (conj:Complex->Complex) F (λ z=>1<=‖z‖/\‖z‖<=U)
   (λ z hz=>by simpa only [aag] using hz) hFbound
  exact ⟨(em u).1.trans ht.1,ht.2.trans (em u).2⟩
 have hInt (k:Nat):
   (∑ u:ι × Bool,∫ t in A u..C u,g u t*aF.character ((N:Real)*ψ u t-(k:Real)*t))=
    (∑ i,∫ t in a i..b i,f i t*aF.character ((N:Real)*φ i t-(k:Real)*t))+
    conj (∑ i,∫ t in a i..b i,f i t*aF.character ((N:Real)*φ i t-(k:Real)*t)):=by
  simp only [Zo,abZ,A,C,g,ψ,
   XD,ite_false,ite_true]
  simp_rw [Dr];rw [XL,<-map_sum,add_comm]
 apply LV A C hlen' em hsep' dm N d M U K ψ q c0 c1 g g2 gr
  bw cm hpMatch hpEnd hwMatch hwEnd hwReflect hNorm
 intro k hk;rw [hInt];exact b2 k hk
end aR.jY
open scoped BigOperators
namespace aR.Rounding
def bit (b:Bool):Real:=if b then 1 else 0
def weight (p:Real) (b:Bool):Real:=if b then p else 1 - p
def mass {ι:Type*} [Fintype ι] (p:ι->Real) (b:ι->Bool):Real:=
 ∏ i,weight (p i) (b i)
def deviation {ι:Type*} [Fintype ι] (a p:ι->Real) (b:ι->Bool):Real:=
 ∑ i,a i*(bit (b i) - p i)
theorem weight_apply (p:Real) (b:Bool):weight p b=if b then p else 1 - p:=by
 simp only [weight]
theorem XS {ι:Type*} [Fintype ι] (p:ι->Real) (b:ι->Bool):
  mass p b=∏ i,weight (p i) (b i):=by
 simp only [mass]
theorem weight_nonneg {p:Real} (hp:0<=p) (bw:p<=1) (b:Bool):
  0<=weight p b:=by
 cases b<;>simp [weight]<;>linarith
theorem XP (p:Real):∑ b:Bool,weight p b=1:=by
 simp [weight]
theorem SX {ι:Type*} [Fintype ι] {p:ι->Real}
  (hp:∀i,0<=p i) (bw:∀i,p i<=1) (b:ι->Bool):
  0<=mass p b:=
 Finset.prod_nonneg λ i _=>weight_nonneg (hp i) (bw i) (b i)
theorem Xr {ι:Type*} [Fintype ι] [DecidableEq ι] (p:ι->Real):
  ∑ b:ι->Bool,mass p b=1:=by
 classical
 simpa only [mass,XP,acM] using
  (abG (λ i b=>weight (p i) b)).symm
theorem tQ {x:Real} (hx: |x| <=1):
  WE x<=1+x+x^2:=by
 have h:=(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
 linarith
theorem Sj {p x:Real} (hp:0<=p) (bw:p<=1) (hx: |x| <=1):
  (1 - p)*WE (-p*x)+p*WE ((1 - p)*x)<=
   WE (p*x^2):=by
 have hq:0<=1 - p:=sub_nonneg.mpr bw
 have t: |-p*x| <=1:=by
  rw [abs_mul,abs_neg,abs_of_nonneg hp]
  exact (mul_le_mul bw hx (abs_nonneg x) zero_le_one).trans_eq (by ring)
 have o: |(1 - p)*x| <=1:=by
  rw [abs_mul,abs_of_nonneg hq]
  exact (mul_le_mul (by linarith:1 - p<=1) hx (abs_nonneg x) zero_le_one).trans_eq
   (by ring)
 calc
  (1 - p)*WE (-p*x)+p*WE ((1 - p)*x)<=
    (1 - p)*(1+(-p*x)+(-p*x)^2)+
     p*(1+(1 - p)*x+((1 - p)*x)^2):= add_le_add (mul_le_mul_of_nonneg_left (tQ t) hq)
    (mul_le_mul_of_nonneg_left (tQ o) hp)
  _=1+p*(1 - p)*x^2:=by ring
  _<=1+p*x^2:=by nlinarith [sq_nonneg (p*x)]
  _<=WE (p*x^2):=by simpa only [add_comm] using Real.add_one_le_exp (p*x^2)
theorem Fj {p a t:Real}
  (hp:0<=p) (bw:p<=1) (ha: |a| <=1) (ht: |t| <=1):
  (∑ b:Bool,weight p b*WE (t*(a*(bit b - p))))<=
   WE (p*t^2):=by
 have J: |t*a| <=1:=by
  rw [abs_mul]
  exact (mul_le_mul ht ha (abs_nonneg a) zero_le_one).trans_eq (by ring)
 have h:=Sj hp bw J
 have O:(∑ b:Bool,weight p b*WE (t*(a*(bit b - p))))=
   (1 - p)*WE (-p*(t*a))+p*WE ((1 - p)*(t*a)):=by
  rw [abZ]
  change p*WE (t*(a*(1 - p)))+
   (1 - p)*WE (t*(a*(0 - p)))=_
  rw [add_comm]
  congr 3<;>ring
 rw [O];refine h.trans (Real.exp_le_exp.mpr ?_)
 have o:a^2<=1:=(sq_le_one_iff_abs_le_one a).mpr ha
 have:=mul_le_mul_of_nonneg_left o (mul_nonneg hp (sq_nonneg t))
 nlinarith
theorem Qv {ι:Type*} [Fintype ι] [DecidableEq ι] (a p:ι->Real) (t:Real):
  (∑ b:ι->Bool,mass p b*WE (t*deviation a p b))=
   ∏ i,∑ c:Bool,weight (p i) c*WE (t*(a i*(bit c - p i))):=by
 classical
 rw [abG];apply UG rfl;intro b _;simp only [mass,deviation,Nk,Real.exp_sum,ZO]
theorem mgf_le {ι:Type*} [Fintype ι] [DecidableEq ι] {a p:ι->Real}
  (hp:∀i,0<=p i) (bw:∀i,p i<=1) (ha:∀i, |a i| <=1)
  {t:Real} (ht: |t| <=1):
  (∑ b:ι->Bool,mass p b*WE (t*deviation a p b))<=
   WE ((∑ i,p i)*t^2):=by
 rw [Qv]
 calc
  (∏ i,∑ c:Bool,weight (p i) c*WE (t*(a i*(bit c - p i))))<=
    ∏ i,WE (p i*t^2):=by
   apply ac2
   ·
    intro i _
    exact aaf λ c _=>
     mul_nonneg (weight_nonneg (hp i) (bw i) c) (abV _).le
   ·
    intro i _;exact Fj (hp i) (bw i) (ha i) ht
  _=WE ((∑ i,p i)*t^2):=by rw [<-Real.exp_sum,Zu]
theorem IG {Ω:Type*} [Fintype Ω] [Nonempty Ω]
  {w:Ω->Real} (hw:∀ω,0<=w ω) (hw':∑ ω,w ω=1) (F:Ω->Real):
  ∃ω,F ω<=∑ ω',w ω'*F ω':=by
 classical
 obtain ⟨ω,_,o⟩:=abR Zt F abd;refine ⟨ω,?_⟩
 calc
  F ω=∑ ω',w ω'*F ω:=by rw [<-Zu,hw',one_mul]
  _<=∑ ω',w ω'*F ω':=S6 λ ω' _=>
   mul_le_mul_of_nonneg_left (o ω' (Kq _)) (hw ω')
theorem vE {ι κ:Type*} [Fintype ι] [Fintype κ]
  [Nonempty κ] {p:ι->Real} {a:κ->ι->Real}
  (hp:∀i,0<=p i) (bw:∀i,p i<=1) (ha:∀r i, |a r i| <=1)
  {t u:Real} (ht:0< t) (cH:t<=1)
  (hu:(∑ i,p i)*t^2+Xf (2*y9 κ)<=t*u):
  ∃b:ι->Bool,∀r, |deviation (a r) p b| <=u:=by
 classical
 let F:(ι->Bool)->Real:=λ b=>
  ∑ r,(WE (t*deviation (a r) p b)+WE ((-t)*deviation (a r) p b))
 have o: |t| <=1:=(abs_of_pos ht).trans_le cH
 have J: |-t| <=1:=by rwa [abs_neg]
 have hF:(∑ b:ι->Bool,mass p b*F b)<=
   (2*y9 κ)*WE ((∑ i,p i)*t^2):=by
  calc
   (∑ b:ι->Bool,mass p b*F b)=
     ∑ r:κ,((∑ b:ι->Bool,mass p b*WE (t*deviation (a r) p b))+
      ∑ b:ι->Bool,mass p b*WE ((-t)*deviation (a r) p b)):=by
    simp only [F,Nk,mul_add,XL]
    congr 1<;>rw [aai]
   _<=∑ _r:κ,(WE ((∑ i,p i)*t^2)+
     WE ((∑ i,p i)*t^2)):=by
    apply S6;intro r _;apply add_le_add (mgf_le hp bw (ha r) o);simpa only [neg_sq] using mgf_le hp bw (ha r) J
   _=(2*y9 κ)*WE ((∑ i,p i)*t^2):=by
    simp only [Xg,Xm,nsmul_eq_mul];ring
 obtain ⟨b,hb⟩:=IG (SX hp bw) (Xr p) F
 refine ⟨b,λ r=>?_⟩
 have hr:WE (t*deviation (a r) p b)+
   WE ((-t)*deviation (a r) p b)<=F b:=by
  dsimp only [F]
  exact Yz
   (λ r' _=>add_nonneg (abV (t*deviation (a r') p b)).le
    (abV ((-t)*deviation (a r') p b)).le)
   (Kq r)
 have hc:(0:Real)< 2*y9 κ:=by
  exact mul_pos (by norm_num) (Nat.cast_pos.mpr YH)
 have bq:(2*y9 κ)*WE ((∑ i,p i)*t^2)=
   WE ((∑ i,p i)*t^2+Xf (2*y9 κ)):=by
  rw [Real.exp_add,Real.exp_log hc];ring
 have O:=hb.trans hF
 rw [bq] at O
 have aQ:t*deviation (a r) p b<=t*u:=by
  have h:=(le_add_of_nonneg_right (abV ((-t)*deviation (a r) p b)).le).trans
   (hr.trans O)
  exact (Real.exp_le_exp.mp h).trans hu
 have aS: -(t*deviation (a r) p b)<=t*u:=by
  have h:=(le_add_of_nonneg_left (abV (t*deviation (a r) p b)).le).trans
   (hr.trans O)
  have hh:=(Real.exp_le_exp.mp h).trans hu
  nlinarith
 exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
theorem pQ {ι κ:Type*} [Fintype ι] [Fintype κ]
  [Nonempty κ] {p:ι->Real} {a:κ->ι->Real}
  (hp:∀i,0<=p i) (bw:∀i,p i<=1) (ha:∀r i, |a r i| <=1):
  ∃b:ι->Bool,∀r, |deviation (a r) p b| <=
   2*xG ((∑ i,p i)*Xf (2*y9 κ))+
    Xf (2*y9 κ):=by
 let μ:Real:=∑ i,p i
 let L:Real:=Xf (2*y9 κ)
 have ch:0<=μ:=aaf λ i _=>hp i
 have hc:(1:Real)<=y9 κ:=by
  exact_mod_cast YH (α:=κ)
 have hL:0< L:=Real.log_pos (by linarith)
 let A:=xG μ
 let B:=xG L
 have hA:0<=A:=XE _
 have hB:0< B:=Real.sqrt_pos.mpr hL
 have ae:A^2=μ:=YO ch
 have ag:B^2=L:=YO hL.le
 have J:0< A+B:=add_pos_of_nonneg_of_pos hA hB
 let t:=B/(A+B)
 have ht:0< t:=div_pos hB J
 have cH:t<=1:=by
  dsimp [t]
  exact (div_le_one J).mpr (by linarith)
 have o:μ*t<=A*B:=by
  dsimp [t];rw [<-mul_div_assoc,div_le_iff₀ J];nlinarith [mul_nonneg hA (sq_nonneg B)]
 have af:L=t*(A*B+L):=by
  dsimp [t];field_simp;nlinarith
 have hu:μ*t^2+L<=t*(2*A*B+L):=by
  have h:=mul_le_mul_of_nonneg_right o ht.le
  nlinarith
 have eb:xG (μ*L)=A*B:=aam ch L
 have O:(∑ i,p i)*t^2+Xf (2*y9 κ)<=
   t*(2*xG ((∑ i,p i)*Xf (2*y9 κ))+
    Xf (2*y9 κ)):=by
  change μ*t^2+L<=t*(2*xG (μ*L)+L);rw [eb];convert hu using 1;ring
 exact vE hp bw ha ht cH O
theorem vG {ι κ:Type*} [Fintype ι] [Fintype κ]
  [Nonempty κ] {p:ι->Real} {c:κ->ι->Complex}
  (hp:∀i,0<=p i) (bw:∀i,p i<=1) (hc:∀r i,‖c r i‖<=1):
  ∃b:ι->Bool,∀r,
   ‖∑ i,c r i*((bit (b i) - p i:Real):Complex)‖<=
    4*xG ((∑ i,p i)*Xf (4*y9 κ))+
     2*Xf (4*y9 κ):=by
 let a:(κ × Bool)->ι->Real:=λ r i=>if r.2 then (c r.1 i).im else (c r.1 i).re
 have ha:∀r i, |a r i| <=1:=by
  rintro ⟨r,q⟩ i;cases q
  ·
   exact (Complex.abs_re_le_norm _).trans (hc r i)
  ·
   exact (Complex.abs_im_le_norm _).trans (hc r i)
 obtain ⟨b,J⟩:=pQ hp bw ha
 have a5:(2*y9 (κ × Bool):Real)=4*y9 κ:=by
  simp only [aaw,Fintype.card_bool,ZU,Nat.cast_ofNat];ring
 simp only [a5] at J
 refine ⟨b,λ r=>?_⟩
 have t:=J (r,false)
 have O:=J (r,true)
 change |∑ i,(c r i).re*(bit (b i) - p i)| <=_ at t;change |∑ i,(c r i).im*(bit (b i) - p i)| <=_ at O
 have ck:(∑ i,c r i*((bit (b i) - p i:Real):Complex)).re=
   ∑ i,(c r i).re*(bit (b i) - p i):=by
  simp only [Complex.re_sum,acX,aci,acj,
   mul_zero,sub_zero]
 have o:(∑ i,c r i*((bit (b i) - p i:Real):Complex)).im=
   ∑ i,(c r i).im*(bit (b i) - p i):=by
  simp only [Complex.im_sum,Complex.mul_im,aci,acj,
   mul_zero,zero_add]
 have h:=Complex.norm_le_abs_re_add_abs_im
  (∑ i,c r i*((bit (b i) - p i:Real):Complex))
 rw [ck,o] at h;linarith
theorem kM {ι κ:Type*} [Fintype ι] [Fintype κ]
  [Nonempty κ] {p:ι->Real} {d:ι->Complex} {c:κ->ι->Complex}
  (hp:∀i,0<=p i) (bw:∀i,p i<=1)
  (hd:∀i,‖d i‖<=1) (hc:∀r i,‖c r i‖<=1):
  ∃b:ι->Bool,∀r,
   ‖∑ i,c r i*((if b i then -d i else d i) - d i*((1 - 2*p i:Real):Complex))‖<=
    8*xG ((∑ i,p i)*Xf (4*y9 κ))+
     4*Xf (4*y9 κ):=by
 have o:∀r i,‖c r i*d i‖<=1:=by
  intro r i;rw [norm_mul]
  exact (mul_le_mul (hc r i) (hd i) (norm_nonneg _) zero_le_one).trans_eq (by ring)
 obtain ⟨b,O⟩:=vG hp bw o
 refine ⟨b,λ r=>?_⟩
 have t:(∑ i,c r i*
   ((if b i then -d i else d i) - d i*((1 - 2*p i:Real):Complex)))=
   (-2:Complex)*∑ i,(c r i*d i)*((bit (b i) - p i:Real):Complex):=by
  rw [Nk];apply UG rfl;intro i _
  cases b i<;>simp only [bit,XD,↓reduceIte,
   Complex.ofReal_sub,Complex.ofReal_mul,acC,Complex.ofReal_ofNat,
   XM]<;>ring
 rw [t,norm_mul]
 have J:‖(-2:Complex)‖=(2:Real):=by norm_num
 rw [J]
 have h:=O r
 linarith
end aR.Rounding
noncomputable section
open scoped BigOperators
namespace aR.eo
def character (k:Int) (x:Real):Complex:=
 VT (Ro*((2*RJ*(k:Real)*x:Real):Complex))
lemma Uv (k:Int) (x:Real):character k x=
  VT (Ro*((2*RJ*(k:Real)*x:Real):Complex)):=by
 unfold character
 rfl
def c9 {ι:Type*} [Fintype ι] (k:ι->Int) (a:ι->Complex) (x:Real):Complex:=
 ∑ i,character (k i) x*a i
def gC {ι:Type*} (p:ι->Real) (d:ι->Complex) (b:ι->Bool) (i:ι):Complex:=
 (if b i then -d i else d i) - d i*((1 - 2*p i:Real):Complex)
lemma Gm {ι:Type*} [Fintype ι]
  (k:ι->Int) (a:ι->Complex) (x:Real):
  c9 k a x=∑ i,character (k i) x*a i:=by
 unfold c9
 rfl
lemma OT {ι:Type*} (p:ι->Real) (d:ι->Complex) (b:ι->Bool) (i:ι):
  gC p d b i=
   (if b i then -d i else d i)-d i*((1-2*p i:Real):Complex):=by
 unfold gC
 rfl
theorem norm_character (k:Int) (x:Real):‖character k x‖=1:=
 Complex.norm_exp_I_mul_ofReal _
theorem character_add (k:Int) (x y:Real):
  character k (x+y)=character k x*character k y:=by
 unfold character
 rw [<-ZW];congr 1;push_cast;ring
theorem J6 (k:Int) (x y:Real):
  ‖character k x - character k y‖<=2*RJ* |(k:Real)| * |x - y| :=by
 have o:character k x - character k y=
   character k y*(character k (x - y) - 1):=by
  rw [mul_sub,mul_one,<-character_add];congr 2;ring
 rw [o,norm_mul,norm_character,one_mul]
 have h:=ac0 (x:=2*RJ*(k:Real)*(x - y))
 change ‖character k (x - y) - 1‖<=_ at h
 simpa only [SK,abs_mul,abs_of_nonneg (show (0:Real)<=2 by norm_num),
  abs_of_pos ZQ,mul_assoc] using h
theorem Dx {ι:Type*} {p:ι->Real} {d:ι->Complex}
  (hp:∀i,0<=p i) (bw:∀i,p i<=1) (hd:∀i,‖d i‖<=1)
  (b:ι->Bool) (i:ι):‖gC p d b i‖<=2:=by
 have o:‖((1 - 2*p i:Real):Complex)‖<=1:=by
  rw [VN,SK]
  exact abs_le.mpr ⟨by linarith [bw i],by linarith [hp i]⟩
 have t:‖d i*((1 - 2*p i:Real):Complex)‖<=1:=by
  rw [norm_mul]
  exact (mul_le_mul (hd i) o (norm_nonneg _) zero_le_one).trans_eq (by ring)
 have J:‖(if b i then -d i else d i)‖<=1:=by
  cases b i<;>simpa using hd i
 exact (norm_sub_le _ _).trans (by linarith)
theorem Ao {n:Nat} {k:Fin n->Int} {a:Fin n->Complex}
  (hk:∀i, |(k i:Real)| <=n) (ha:∀i,‖a i‖<=2) (x y:Real):
  ‖c9 k a x - c9 k a y‖<=
   4*RJ*(n:Real)^2* |x - y| :=by
 have o:0<=2*RJ* |x - y| :=
  mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (abs_nonneg _)
 calc
  ‖c9 k a x - c9 k a y‖=
    ‖∑ i,(character (k i) x - character (k i) y)*a i‖:=by
   congr 1;simp only [c9,Ww,sub_mul]
  _<=∑ i:Fin n,‖(character (k i) x - character (k i) y)*a i‖:=
   norm_sum_le _ _
  _<=∑ _i:Fin n,(2*RJ*n* |x - y|)*2:=by
   apply S6;intro i _;rw [norm_mul]
   have t:‖character (k i) x - character (k i) y‖<=
     2*RJ*n* |x - y| :=by
    refine (J6 (k i) x y).trans ?_
    have h:=mul_le_mul_of_nonneg_left (hk i) o
    convert h using 1<;>ring
   exact mul_le_mul t (ha i) (norm_nonneg _) (by positivity)
  _=4*RJ*(n:Real)^2* |x - y| :=by
   simp only [Xg,Xm,aaZ,nsmul_eq_mul];ring
theorem QO {q:Nat} (hq:0< q) {x:Real} (hx:x∈ZT 0 1):
  ∃j:Fin (q+1), |x - (j:Real)/q| <=1/q:=by
 have o:(0:Real)< q:=Nat.cast_pos.mpr hq
 have J:0<=x*q:=mul_nonneg hx.1 o.le
 have t:aad (x*q)<=q:=
  Nat.floor_le_of_le (by nlinarith [hx.2])
 refine ⟨⟨aad (x*q),adg t⟩,?_⟩
 have h:=Nat.abs_sub_floor_le J
 change |x - (aad (x*q):Real)/q| <=1/q
 have O:x - (aad (x*q):Real)/q=
   (x*q - aad (x*q))/q:=by field_simp
 rw [O,abs_div,abs_of_pos o];exact div_le_div_of_nonneg_right h o.le
theorem EY {n:Nat} (hn:1<=n)
  {p:Fin n->Real} {d:Fin n->Complex} {k:Fin n->Int}
  (hp:∀i,0<=p i) (bw:∀i,p i<=1)
  (hd:∀i,‖d i‖<=1) (hk:∀i, |(k i:Real)| <=n):
  ∃b:Fin n->Bool,∀x∈ZT (0:Real) 1,
   ‖c9 k (gC p d b) x‖<=
    8*xG ((∑ i,p i)*Xf (4*((n:Real)^3+1)))+
     4*Xf (4*((n:Real)^3+1))+4*RJ/n:=by
 let c:Fin (n^3+1)->Fin n->Complex:=
  λ j i=>character (k i) ((j:Real)/(n:Real)^3)
 have hc:∀j i,‖c j i‖<=1:=λ j i=>(norm_character _ _).le
 obtain ⟨b,O⟩:=Rounding.kM hp bw hd hc
 have a5:(y9 (Fin (n^3+1)):Real)=(n:Real)^3+1:=by
  simp
 simp only [a5] at O
 refine ⟨b,λ x hx=>?_⟩
 have J:0< n:=lt_of_lt_of_le XG hn
 have eT:(0:Real)< n:=Nat.cast_pos.mpr J
 obtain ⟨j,hj⟩:=QO (pow_pos J 3) hx;simp only [Nat.cast_pow] at hj
 let y:Real:=(j:Real)/(n:Real)^3
 have o: |x - y| <=1/(n:Real)^3:=hj
 have d3:‖c9 k (gC p d b) y‖<=
   8*xG ((∑ i,p i)*Xf (4*((n:Real)^3+1)))+
    4*Xf (4*((n:Real)^3+1)):=O j
 have t:‖c9 k (gC p d b) x -
   c9 k (gC p d b) y‖<=4*RJ/n:=by
  calc
   _<=4*RJ*(n:Real)^2* |x - y| :=
    Ao hk (Dx hp bw hd b) x y
   _<=4*RJ*(n:Real)^2*(1/(n:Real)^3):=
    mul_le_mul_of_nonneg_left o (by positivity)
   _=4*RJ/n:=by field_simp
 calc
  ‖c9 k (gC p d b) x‖=
    ‖(c9 k (gC p d b) x -
     c9 k (gC p d b) y)+
     c9 k (gC p d b) y‖:=by rw [sub_add_cancel]
  _<=‖c9 k (gC p d b) x -
     c9 k (gC p d b) y‖+
     ‖c9 k (gC p d b) y‖:=norm_add_le _ _
  _<=_:=by linarith
end aR.eo
open scoped BigOperators
namespace aR.Jg
noncomputable def vW (z:Complex):Complex:=if z=0 then 1 else z/(‖z‖:Complex)
lemma ML (z:Complex):‖vW z‖=1:=by
 by_cases o:z=0
 ·
  simp [vW,o]
 ·
  rw [vW,ite_eq_right o,norm_div,VN,SK,
   abs_of_nonneg (norm_nonneg z),div_self (norm_ne_zero_iff.mpr o)]
lemma OL (z:Complex):vW z*(‖z‖:Complex)=z:=by
 by_cases o:z=0
 ·
  simp [vW,o]
 ·
  have t:(‖z‖:Complex)≠ 0:=by exact_mod_cast norm_ne_zero_iff.mpr o
  rw [vW,ite_eq_right o,div_mul_cancel₀ _ t]
noncomputable def defect {n:Nat} (z:Fin n->Complex):Real:=
 ∑ i,(1-‖z i‖)/2
lemma DX {n:Nat} {z:Fin n->Complex} (hz:∀i,‖z i‖<=1):
  defect z<=((n:Real)-∑ i,‖z i‖^2)/2:=by
 calc
  defect z<=∑ i,(1-‖z i‖^2)/2:=by
   apply S6;intro i _
   have o:=norm_nonneg (z i)
   have hi:=hz i
   nlinarith
  _=_:=by
   rw [<-ab5,Ww];simp
lemma Ob {n:Nat} {z:Fin n->Complex} {q:Real}
  (hz:∀i,‖z i‖<=1)
  (he:(n:Real)-4*q*n<=∑ i,‖z i‖^2):defect z<=2*q*n:=by
 have h:=DX hz
 linarith
lemma Bk {n:Nat} {z:Fin n->Complex} {q:Real}
  (hq:0<=q) (hz:∀i,‖z i‖<=1)
  (he:(n:Real)*(1-2*q)/(1+q)^2<=∑ i,‖z i‖^2):
  defect z<=2*q*n:=by
 apply Ob hz;apply le_trans _ he
 have J:0< (1+q)^2:=sq_pos_of_pos (by linarith)
 apply (le_div_iff₀ J).mpr
 have o:0<=(n:Real):=VO n
 have t:(1-4*q)*(1+q)^2<=1-2*q:=by
  nlinarith [mul_nonneg hq (sq_nonneg q)]
 have O:=mul_le_mul_of_nonneg_left t o
 nlinarith
theorem LX {n:Nat} (hn:1<=n) {z:Fin n->Complex}
  {k:Fin n->Int} (hz:∀i,‖z i‖<=1) (hk:∀i, |(k i:Real)| <=n):
  ∃e:Fin n->Complex,(∀i,‖e i‖=1)/\∀x∈ZT (0:Real) 1,
   ‖∑ i,eo.character (k i) x*(e i-z i)‖<=
    8*xG (defect z*Xf (4*((n:Real)^3+1)))+
     4*Xf (4*((n:Real)^3+1))+4*RJ/n:=by
 let p:Fin n->Real:=λ i=>(1-‖z i‖)/2
 let d:Fin n->Complex:=λ i=>vW (z i)
 have hp:∀i,0<=p i:=λ i=>div_nonneg (sub_nonneg.mpr (hz i)) (by norm_num)
 have t:∀i,p i<=1:=by
  intro i;dsimp [p];nlinarith [norm_nonneg (z i)]
 have O:∀i,‖d i‖<=1:=λ i=>(ML _).le
 have he (i:Fin n):d i*((1-2*p i:Real):Complex)=z i:=by
  have o:1-2*p i=‖z i‖:=by dsimp [p]; ring
  rw [o];exact OL (z i)
 obtain ⟨b,J⟩:=eo.EY hn hp t O hk
 refine ⟨λ i=>if b i then -d i else d i,?_,?_⟩
 ·
  intro i;change ‖if b i then -d i else d i‖=1
  split_ifs<;>simpa only [norm_neg] using ML (z i)
 ·
  intro x hx
  have h:=J x hx
  rw [eo.Gm] at h;simp_rw [eo.OT,he] at h;exact h
theorem KG {n:Nat} (hn:1<=n) {q:Real}
  (hq:0<=q) {z:Fin n->Complex} {k:Fin n->Int}
  (hz:∀i,‖z i‖<=1) (hk:∀i, |(k i:Real)| <=n)
  (hdef:defect z<=2*q*n):
  ∃a:Fin n->Complex,(∀i,‖a i‖=1/xG n)/\
   ∀x∈ZT (0:Real) 1,
    ‖∑ i,eo.character (k i) x*
     (a i-z i/(xG n:Complex))‖<=
     8*xG (2*q*Xf (4*((n:Real)^3+1)))+
      4*Xf (4*((n:Real)^3+1))/xG n+
       4*RJ/((n:Real)*xG n):=by
 have t:0< (n:Real):=by exact_mod_cast (lt_of_lt_of_le XG hn)
 have o:0< xG (n:Real):=Real.sqrt_pos.mpr t
 have O:(xG (n:Real))^2=n:=YO t.le
 have J:0<=Xf (4*((n:Real)^3+1)):=Real.log_nonneg (by nlinarith [pow_nonneg t.le 3])
 obtain ⟨e,he,ag⟩:=LX hn hz hk
 refine ⟨λ i=>e i/(xG n:Complex),?_,?_⟩
 ·
  intro i;rw [norm_div,he,VN,SK,abs_of_pos o]
 ·
  intro x hx
  have a2:(∑ i,eo.character (k i) x*
    (e i/(xG n:Complex)-z i/(xG n:Complex)))=
    (∑ i,eo.character (k i) x*(e i-z i))/(xG n:Complex):=by
   rw [ab5];apply UG rfl;intro i _;ring
  rw [a2,norm_div,VN,SK,abs_of_pos o]
  have eb:xG (defect z*Xf (4*((n:Real)^3+1)))<=
    xG n*xG (2*q*Xf (4*((n:Real)^3+1))):=by
   apply Real.sqrt_le_iff.mpr;refine ⟨mul_nonneg o.le (XE _),?_⟩
   have bq:=YO (mul_nonneg (mul_nonneg (by norm_num:(0:Real)<=2) hq) J)
   have hm:=mul_le_mul_of_nonneg_right hdef J
   rw [mul_pow,O,bq];nlinarith
  calc
   _<=(8*xG (defect z*Xf (4*((n:Real)^3+1)))+
      4*Xf (4*((n:Real)^3+1))+4*RJ/n)/xG n:=
    div_le_div_of_nonneg_right (ag x hx) o.le
   _<=(8*(xG n*xG (2*q*Xf (4*((n:Real)^3+1))))+
      4*Xf (4*((n:Real)^3+1))+4*RJ/n)/xG n:=by
    apply div_le_div_of_nonneg_right _ o.le;linarith
   _=_:=by field_simp
theorem jL {n:Nat} (hn:1<=n) {q:Real}
  (hq:0<=q) {c:Fin n->Complex} {k:Fin n->Int}
  (hc:∀i,xG n*‖c i‖<=1+q)
  (hk:∀i, |(k i:Real)| <=n)
  (a0:1-2*q<=∑ i,‖c i‖^2):
  ∃a:Fin n->Complex,(∀i,‖a i‖=1/xG n)/\
   ∀x∈ZT (0:Real) 1,
    ‖∑ i,eo.character (k i) x*(a i-c i/(1+q:Complex))‖<=
     8*xG (2*q*Xf (4*((n:Real)^3+1)))+
      4*Xf (4*((n:Real)^3+1))/xG n+
       4*RJ/((n:Real)*xG n):=by
 have o:0< (n:Real):=by exact_mod_cast (lt_of_lt_of_le XG hn)
 have hs:0< xG (n:Real):=Real.sqrt_pos.mpr o
 have bS:(xG (n:Real))^2=n:=YO o.le
 have t:0< 1+q:=by linarith
 let z:Fin n->Complex:=λ i=>((xG n/(1+q):Real):Complex)*c i
 have O (i:Fin n):‖z i‖=(xG n/(1+q))*‖c i‖:=by
  dsimp [z];rw [norm_mul,VN,SK,abs_of_pos (div_pos hs t)]
 have J:∀i,‖z i‖<=1:=by
  intro i;rw [O,div_mul_eq_mul_div,div_le_one t];exact hc i
 have he:(∑ i,‖z i‖^2)=((n:Real)/(1+q)^2)*(∑ i,‖c i‖^2):=by
  simp_rw [O,mul_pow,div_pow,bS];rw [Nk]
 have fg:(n:Real)*(1-2*q)/(1+q)^2<=∑ i,‖z i‖^2:=by
  rw [he]
  have h:=mul_le_mul_of_nonneg_left a0
   (div_nonneg o.le (sq_nonneg (1+q)))
  convert h using 1; ring
 have hd:defect z<=2*q*n:=Bk hq J fg
 obtain ⟨a,ha,hb⟩:=KG hn hq J hk hd
 have bq (i:Fin n):z i/(xG n:Complex)=c i/(1+q:Complex):=by
  have af:(xG n:Complex)≠ 0:=by exact_mod_cast hs.ne'
  have ab:(1+(q:Complex))≠ 0:=by exact_mod_cast t.ne'
  dsimp [z];push_cast;field_simp
 refine ⟨a,ha,?_⟩;intro x hx;simpa only [bq] using hb x hx
end aR.Jg
open Filter
open scoped Topology
namespace aR.jh
lemma eD (C:Real) {k:Nat} (hk:k ≠ 0):
  Tendsto (λ j:Nat=>C/(j:Real)^k) atTop (𝓝 0):=
 ((tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop).const_div_atTop C
lemma j9 (C D:Real) {k:Nat} (hk:0< k):
  Tendsto (λ j:Nat=>(C+D*Xf (j:Real))/(j:Real)^k) atTop (𝓝 0):=by
 have o:Tendsto (λ j:Nat=>Xf (j:Real)/(j:Real)^k) atTop (𝓝 0):=by
  have h:=(isLittleO_log_rpow_atTop (r:=(k:Real))
   (by exact_mod_cast hk)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  simpa only [aae,Real.rpow_natCast] using h
 have h:=(eD C hk.ne').add (o.const_mul D)
 simpa only [add_div,mul_div_assoc,mul_zero,zero_add] using h
set_option maxRecDepth 50000 in
lemma zj (C:Real):∀ᶠ j:Nat in atTop,
  C/(j:Real)^996<=1/(j:Real):=by
 have o:=eD C (k:=995) (by norm_num)
 have J:=o.eventually (gt_mem_nhds (by norm_num:(0:Real)< 1))
 filter_upwards [J,eventually_ge_atTop (1:Nat)] with j hj hj₁
 have t:0< (j:Real):=by exact_mod_cast (lt_of_lt_of_le XG hj₁)
 calc
  _=(C/(j:Real)^995)/(j:Real):=by rw [div_div,<-pow_succ]
  _<=_:=div_le_div_of_nonneg_right hj.le t.le
end aR.jh
noncomputable section
open Filter
open scoped Topology
namespace aR.aE
def scale (β:Real) (j:Nat):Real:= |β| *(j:Real)^1000
def count (β:Real) (j:Nat):Nat:=2*aad (scale β j/2)+1
def logarithm (β:Real) (j:Nat):Real:=
 Xf (4*((count β j:Real)^3+1))
def error (β:Real) (j:Nat):Real:=
 8*xG (2*(1/(j:Real))*logarithm β j)+
  4*logarithm β j/xG (count β j)+
   4*RJ/((count β j:Real)*xG (count β j))
lemma WL (β:Real) (j:Nat):0<=scale β j:=
 mul_nonneg (abs_nonneg _) (pow_nonneg (VO _) _)
set_option maxRecDepth 50000 in
lemma Sz {β:Real} (aX:β ≠ 0) {j:Nat} (hj:1<=j):0< scale β j:=by
 exact mul_pos (abs_pos.mpr aX) (pow_pos (by exact_mod_cast (lt_of_lt_of_le XG hj)) 1000)
lemma count_pos (β:Real) (j:Nat):1<=count β j:=by
 unfold count
 omega
lemma Nd (β:Real) (j:Nat):(count β j:Real)<=scale β j+1:=by
 have h:=Nat.floor_le (div_nonneg (WL β j) (by norm_num:(0:Real)<=2))
 simp only [count,abA,ZU,Nat.cast_ofNat,Nat.cast_one];linarith
set_option maxRecDepth 50000 in
lemma Nh (β:Real) (j:Nat):scale β j - 1< (count β j:Real):=by
 have h:=Nat.lt_floor_add_one (scale β j/2)
 simp only [count,abA,ZU,Nat.cast_ofNat,Nat.cast_one];linarith
lemma yT {β:Real} (aX:β ≠ 0):
  Tendsto (scale β) atTop atTop:=by
 exact ((tendsto_pow_atTop (by norm_num:(1000:Nat)≠ 0)).comp
  tendsto_natCast_atTop_atTop).const_mul_atTop (abs_pos.mpr aX)
set_option maxRecDepth 50000 in
lemma k3 {β:Real} (aX:β ≠ 0):
  Tendsto (λ j=>(count β j:Real)) atTop atTop:=by
 apply tendsto_atTop.2;intro b
 filter_upwards [(yT aX).eventually_ge_atTop (b+1)] with j hj
 have h:=Nh β j
 linarith
lemma Bd {β:Real} (aX:β ≠ 0) (K:Real):
  ∀ᶠ j:Nat in atTop,K*(j:Real)<=scale β j:=by
 have o:Tendsto (λ j:Nat=> |β| *(j:Real)^999) atTop atTop:=
  ((tendsto_pow_atTop (by norm_num:(999:Nat)≠ 0)).comp
   tendsto_natCast_atTop_atTop).const_mul_atTop (abs_pos.mpr aX)
 filter_upwards [o.eventually_ge_atTop K] with j hj
 have h:=mul_le_mul_of_nonneg_right hj (VO j:(0:Real)<=j)
 have he:(j:Real)^1000=(j:Real)^999*j:=by rw [pow_succ]
 simpa only [scale,he,mul_assoc] using h
set_option maxRecDepth 50000 in
lemma Nq {β:Real} (aX:β ≠ 0) {j:Nat} (hj:1<=j):
  xG ((count β j:Real)/scale β j)<=1+1/scale β j:=by
 have o:=Sz aX hj
 apply Real.sqrt_le_iff.mpr
 refine ⟨by positivity,?_⟩
 have J:=Nd β j
 have t:(count β j:Real)/scale β j<=1+1/scale β j:=by
  apply (div_le_iff₀ o).mpr;field_simp;linarith
 nlinarith [one_div_nonneg.mpr o.le,sq_nonneg (1/scale β j)]
set_option maxRecDepth 50000 in
lemma Nr {β:Real} (aX:β ≠ 0) {j:Nat} (hj:1<=j):
  xG (count β j)<=(1+1/scale β j)*xG (scale β j):=by
 have o:=Sz aX hj
 have h:=Nq aX hj
 rw [acr (VO _),div_le_iff₀ (Real.sqrt_pos.mpr o)] at h;exact h
lemma XQ (β:Real) (j:Nat):
  xG (scale β j)=xG |β| *(j:Real)^500:=by
 have he:(j:Real)^1000=((j:Real)^500)^2:=by ring
 rw [scale,aam (abs_nonneg β),he,
  aby (pow_nonneg (VO j) 500)]
set_option maxRecDepth 50000 in
theorem N6 {β:Real} (aX:β ≠ 0) {j:Nat} (hj:1<=j)
    (hs:4*(j:Real)<=scale β j) {c:Complex}
    (hc:(xG |β| *(j:Real)^500)*‖c‖<=1+1/(4*(j:Real))):
    xG (count β j)*‖c‖<=1+1/(j:Real):=by
  have ek:(1:Real)<=j:=by exact_mod_cast hj
  have O:(0:Real)< j:=by linarith
  have fJ:=Sz aX hj
  have o:1/scale β j<=1/(4*(j:Real)):=
    one_div_le_one_div_of_le (by positivity) hs
  have t:0<=1/(4*(j:Real)):=by positivity
  have J:1/(4*(j:Real))<=1:=by
    apply (div_le_one (by positivity:(0:Real)< 4*j)).mpr
    linarith
  have he:1/(j:Real)=4*(1/(4*(j:Real))):=by field_simp
  calc
    _<=((1+1/scale β j)*xG (scale β j))*‖c‖:=
      mul_le_mul_of_nonneg_right (Nr aX hj) (norm_nonneg _)
    _=(1+1/scale β j)*((xG |β| *(j:Real)^500)*‖c‖):=by
      rw [XQ]
      ring
    _<=(1+1/scale β j)*(1+1/(4*(j:Real))):=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _<=(1+1/(4*(j:Real)))^2:=by
      have h:=mul_le_mul_of_nonneg_right (add_le_add (show (1:Real)<=1 from le_rfl) o) (by positivity:
        0<=1+1/(4*(j:Real)))
      simpa only [pow_two] using h
    _<=1+1/(j:Real):=by
      rw [he]
      nlinarith
lemma Fy (β:Real) (j:Nat):0<=logarithm β j:=by
 apply Real.log_nonneg
 have o:0<=(count β j:Real):=VO _
 nlinarith [pow_nonneg o 3]
set_option maxRecDepth 50000 in
lemma TW {β:Real} {j:Nat} (hj:1<=j):
  logarithm β j<=Xf (8*(|β| +1)^3)+3000*Xf (j:Real):=by
 have ek:(1:Real)<=j:=by exact_mod_cast hj
 have fT:(0:Real)< j:=by linarith
 have dB:(1:Real)<=(j:Real)^1000:=one_le_pow₀ ek
 have hc:(count β j:Real)<=(|β| +1)*(j:Real)^1000:=by
  have h:=Nd β j
  dsimp [scale] at h;nlinarith
 have J:(1:Real)<=count β j:=by exact_mod_cast count_pos β j
 have t:=pow_le_pow_left₀ (by linarith:(0:Real)<=count β j) hc 3
 have o:(1:Real)<=(count β j:Real)^3:=one_le_pow₀ J
 have O:4*((count β j:Real)^3+1)<=
   (8*(|β| +1)^3)*(j:Real)^3000:=by
  have he:((|β| +1)*(j:Real)^1000)^3=
    (|β| +1)^3*(j:Real)^3000:=by ring
  rw [he] at t;nlinarith
 have h:=Real.log_le_log (by positivity:(0:Real)< 4*((count β j:Real)^3+1)) O
 dsimp [logarithm]
 have he:Xf ((8*(|β| +1)^3)*(j:Real)^3000)=
   Xf (8*(|β| +1)^3)+3000*Xf (j:Real):=by
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  norm_num
 exact h.trans_eq he
lemma rT (β:Real):
  Tendsto (λ j:Nat=>logarithm β j/(j:Real)) atTop (𝓝 0):=by
 have o:=jh.j9
  (Xf (8*(|β| +1)^3)) 3000 (k:=1) (by norm_num)
 simp only [pow_one] at o
 refine squeeze_zero' (.of_forall λ j=>
  div_nonneg (Fy β j) (VO j)) ?_ o
 filter_upwards [eventually_ge_atTop (1:Nat)] with j hj
 exact div_le_div_of_nonneg_right (TW hj) (VO j)
lemma Vg {x:Real} (hx:1<=x):
  Xf (4*(x^3+1))<=Xf 8+3*Xf x:=by
 have o:0< x:=by linarith
 have t:1<=x^3:=one_le_pow₀ hx
 have h:=Real.log_le_log (by positivity:(0:Real)< 4*(x^3+1))
  (by linarith:4*(x^3+1)<=8*x^3)
 have he:Xf (8*x^3)=Xf 8+3*Xf x:=by
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  norm_num
 exact h.trans_eq he
lemma oF {β:Real} (aX:β ≠ 0):
  Tendsto (λ j:Nat=>logarithm β j/xG (count β j)) atTop (𝓝 0):=by
 have t:=k3 aX
 have O:=Real.tendsto_sqrt_atTop.comp t
 have o:Tendsto (λ j:Nat=>Xf 8/xG (count β j)) atTop (𝓝 0):=
  O.const_div_atTop (Xf 8)
 have J:Tendsto (λ j:Nat=>Xf (count β j:Real)/xG (count β j))
   atTop (𝓝 0):=by
  have h:=(isLittleO_log_rpow_atTop (r:=(1/2:Real)) (by norm_num)).tendsto_div_nhds_zero.comp t
  simpa only [aae,aaR] using h
 have cK:Tendsto (λ j:Nat=>
   (Xf 8+3*Xf (count β j:Real))/xG (count β j)) atTop (𝓝 0):=by
  simpa only [add_div,mul_div_assoc,mul_zero,zero_add] using o.add (J.const_mul 3)
 refine squeeze_zero (λ j=>div_nonneg (Fy β j) (XE _))
  (λ j=>?_) cK
 exact div_le_div_of_nonneg_right (Vg (by exact_mod_cast count_pos β j))
  (XE _)
theorem BU {β:Real} (aX:β ≠ 0):
  Tendsto (error β) atTop (𝓝 0):=by
 have J:Tendsto
   (λ j:Nat=>8*xG (2*(1/(j:Real))*logarithm β j)) atTop (𝓝 0):=by
  have h:=(((rT β).const_mul 2).sqrt).const_mul 8
  simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using h
 have t:Tendsto (λ j:Nat=>4*logarithm β j/xG (count β j))
   atTop (𝓝 0):=by
  simpa only [mul_div_assoc,mul_zero] using
   (oF aX).const_mul 4
 have o:=k3 aX
 have O:=Real.tendsto_sqrt_atTop.comp o
 have cS:Tendsto (λ j:Nat=>
   4*RJ/((count β j:Real)*xG (count β j))) atTop (𝓝 0):=
  (o.atTop_mul_atTop₀ O).const_div_atTop (4*RJ)
 unfold error
 simpa only [zero_add] using (J.add t).add cS
end aR.aE
noncomputable section
open scoped BigOperators
namespace aR.Slots
lemma Pk {ι:Type*} [Fintype ι] [Nonempty ι]
  (w:ι->Real) (hw:∀i,0< w i) (hs:2*(∑ i,w i)< 1):
  ∃L:ι->Nat,(∀i,0< L i/\Odd (L i))/\
   ∀i,w i< (L i:Real)/(2*(∑ j,(L j:Real))):=by
 classical
 let r:Real:=y9 ι
 have hr:0< r:=by dsimp [r]; exact_mod_cast YH (α:=ι)
 let η:Real:=(1-2*(∑ i,w i))/r
 have bE:0< η:=div_pos (by linarith) hr
 let α:ι->Real:=λ i=>2*w i+η
 have eM:∀i,0< α i:=λ i=>add_pos (mul_pos (by norm_num) (hw i)) bE
 have a2:∑ i,α i=1:=by
  simp only [α,XL,<-Nk,
   Xg,Xm,nsmul_eq_mul]
  change 2*(∑ i,w i)+r*η=1;dsimp [η];field_simp;ring
 obtain ⟨t,ht⟩:=exists_nat_gt ((r+1)/(2*η))
 have cH:r+1< 2*(t:Real)*η:=by
  have h:=(div_lt_iff₀ (by positivity:0< 2*η)).mp ht
  nlinarith only [h]
 have jl:(0:Real)< t:=by
  have hh:0< (r+1)/(2*η):=by positivity
  exact hh.trans ht
 let L:ι->Nat:=λ i=>2*aad ((t:Real)*α i)+1
 have hL (i:ι):0< L i:=by dsimp [L]; omega
 have o (i:ι):2*(t:Real)*α i-1< (L i:Real):=by
  have h:=Nat.lt_floor_add_one ((t:Real)*α i)
  dsimp [L];push_cast;linarith
 have O (i:ι):(L i:Real)<=2*(t:Real)*α i+1:=by
  have h:=Nat.floor_le (mul_nonneg jl.le (eM i).le)
  dsimp [L];push_cast;linarith
 have J:∑ i,(L i:Real)<=2*(t:Real)+r:=by
  have h:=S6 (λ i (_:i∈(Zt:Finset ι))=>O i)
  simpa only [XL,<-Nk,a2,mul_one,
   Xg,Xm,nsmul_eq_mul,r] using h
 have aa:0< ∑ i,(L i:Real):=by
  apply Finset.sum_pos
  ·
   intro i _;exact_mod_cast hL i
  ·
   exact abd
 refine ⟨L,λ i=>⟨hL i,⟨aad ((t:Real)*α i),rfl⟩⟩,?_⟩
 intro i
 apply (lt_div_iff₀ (by positivity:0< 2*(∑ j,(L j:Real)))).mpr
 have ac:2*w i< 1:=by
  have h:=Yz (f:=w) (λ j _=>(hw j).le) (Kq i)
  linarith
 have be:=mul_le_mul_of_nonneg_left J (mul_nonneg (by norm_num:(0:Real)<=2) (hw i).le)
 have ab:=mul_lt_mul_of_pos_right ac hr
 have cC:=o i
 dsimp [α] at cC;nlinarith only [be,ab,cH,cC]
end aR.Slots
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {ι:Type*} [Fintype ι] [LinearOrder ι]
def offset (L:ι->Nat) (i:ι):Nat:=∑ j∈Finset.univ.filter (λ j=>j< i),L j
def period (L:ι->Nat):Nat:=∑ i,L i
lemma k8 (L:ι->Nat) (i:ι):offset L i+L i<=period L:=by
 classical
 let A:=Finset.univ.filter (λ j:ι=>j< i)
 have hi:i∉A:=by simp [A]
 have h:=Finset.sum_le_sum_of_subset (f:=L) (Finset.subset_univ (insert i A))
 rw [aaS hi] at h;simpa only [A,offset,period,add_comm] using h
lemma Ls (L:ι->Nat) {i j:ι} (aM:i< j):
  offset L i+L i<=offset L j:=by
 classical
 let A:=Finset.univ.filter (λ k:ι=>k< i)
 let B:=Finset.univ.filter (λ k:ι=>k< j)
 have hi:i∉A:=by simp [A]
 have t:insert i A ⊆ B:=by
  intro k o;rcases Finset.mem_insert.mp o with rfl | o
  ·
   exact Finset.mem_filter.mpr ⟨Kq _,aM⟩
  ·
   exact Finset.mem_filter.mpr ⟨Kq _,(Finset.mem_filter.mp o).2.trans aM⟩
 have h:=Finset.sum_le_sum_of_subset (f:=L) t
 rw [aaS hi] at h;simpa only [A,B,offset,add_comm] using h
lemma period_pos (L:ι->Nat) (i:ι) (hi:0< L i):0< period L:=
 hi.trans_le ((Nat.le_add_left _ _).trans (k8 L i))
def start (L:ι->Nat) (s z:Int) (i:ι):Int:=
 s+z*(period L:Int)+(offset L i:Int)
lemma Dd (L:ι->Nat) {s z z':Int} {i j:ι}
  (hz:z< z'):start L s z i+L i<=start L s z' j:=by
 have t:(offset L i:Int)+L i<=period L:=by exact_mod_cast k8 L i
 have J:z+1<=z':=by omega
 have hp:=mul_le_mul_of_nonneg_right J (aaE (period L))
 have o:(0:Int)<=offset L j:=aaE _
 dsimp [start];nlinarith only [t,hp,o]
lemma qv (L:ι->Nat) (s z:Int) {i j:ι} (aM:i< j):
  start L s z i+L i<=start L s z j:=by
 have o:(offset L i:Int)+L i<=offset L j:=by exact_mod_cast Ls L aM
 dsimp [start];linarith
lemma Rz (L:ι->Nat) (s:Int) {z z':Int} {i j:ι}
  (a6:(z,i)≠ (z',j)):
  start L s z i+L i<=start L s z' j\/
   start L s z' j+L j<=start L s z i:=by
 rcases lt_trichotomy z z' with hz | hz | hz
 ·
  exact Or.inl (Dd L hz)
 ·
  subst z'
  have o:i ≠ j:=λ h=>a6 (by simp only [h])
  rcases lt_or_gt_of_ne o with o | o
  ·
   exact Or.inl (qv L s z o)
  ·
   exact Or.inr (qv L s z o)
 ·
  exact Or.inr (Dd L hz)
def aa (L:ι->Nat) (s z:Int) (i:ι):Int:=start L s z i+(L i-1)/2
lemma lY (L:ι->Nat) (s z:Int) (i:ι) (hL:Odd (L i)):
  2*aa L s z i=2*start L s z i+L i-1:=by
 obtain ⟨k,o⟩:=hL;dsimp [aa];rw [o];push_cast;omega
lemma pL (L:ι->Nat) (s:Int) (hL:∀i,Odd (L i))
  {z z':Int} {i j:ι} (a6:(z,i)≠ (z',j)):
  (L i:Int)+L j<=2*|aa L s z i-aa L s z' j| :=by
 have hi:=lY L s z i (hL i)
 have hj:=lY L s z' j (hL j)
 rcases Rz L s a6 with h | h
 ·
  have o:=le_abs_self (aa L s z' j-aa L s z i)
  rw [abs_sub_comm] at o;linarith
 ·
  have o:=le_abs_self (aa L s z i-aa L s z' j)
  linarith
end aR.Slots
noncomputable section
open scoped BigOperators
namespace aR.Slots
lemma xW (u v:Real):
  v-u-1<=((Xd (aaL u) (ZK v)).card:Real)/\
   ((Xd (aaL u) (ZK v)).card:Real)<=max (v-u+1) 0:=by
 have t:ZK v+1-aaL u<=((Xd (aaL u) (ZK v)).card:Int):=by
  rw [Int.card_Icc];omega
 have o:(ZK v:Real)+1-(aaL u:Real)<=
   ((Xd (aaL u) (ZK v)).card:Real):=by exact_mod_cast t
 constructor
 ·
  linarith [Int.lt_floor_add_one v,Int.ceil_lt_add_one u]
 ·
  by_cases h:aaL u<=ZK v+1
  ·
   have he:((Xd (aaL u) (ZK v)).card:Real)=
     (ZK v:Real)+1-(aaL u:Real):=by exact_mod_cast Int.card_Icc_of_le (aaL u) (ZK v) h
   rw [he];apply le_trans _ (le_max_left _ _);linarith [Int.floor_le v,Int.le_ceil u]
  ·
   have he:Xd (aaL u) (ZK v)=∅:=
    Finset.Icc_eq_empty_of_lt (by omega)
   rw [he,ZE,ZJ];exact le_max_right _ _
variable {ι:Type*} [Fintype ι] [LinearOrder ι]
def c7 (L:ι->Nat) (s:Int) (i:ι) (A B:Int):Finset Int:=
 Xd (aaL (((A:Real)-s-offset L i)/period L))
  (ZK (((B:Real)+1-L i-s-offset L i)/period L))
lemma jW (L:ι->Nat) (s:Int) (i:ι) (hL:0< L i) (A B z:Int):
  z∈c7 L s i A B↔A<=start L s z i/\start L s z i+L i<=B+1:=by
 have hP:(0:Real)< period L:=by exact_mod_cast period_pos L i hL
 have he:(start L s z i:Real)=(s:Real)+(z:Real)*(period L:Real)+offset L i:=by
  simp only [start,adk,Int.cast_mul,Y8]
 simp only [c7,ab6,Int.ceil_le,Int.le_floor];constructor
 ·
  rintro ⟨o,t⟩
  have O:=(div_le_iff₀ hP).mp o
  have J:=(le_div_iff₀ hP).mp t
  constructor
  ·
   exact_mod_cast (show (A:Real)<=(start L s z i:Real) by rw [he]; linarith)
  ·
   exact_mod_cast (show (start L s z i:Real)+(L i:Real)<=(B:Real)+1 by rw [he]; linarith)
 ·
  rintro ⟨o,t⟩
  have O:(A:Real)<=(start L s z i:Real):=by exact_mod_cast o
  have J:(start L s z i:Real)+(L i:Real)<=(B:Real)+1:=by exact_mod_cast t
  rw [he] at O J;constructor
  ·
   apply (div_le_iff₀ hP).mpr;linarith
  ·
   apply (le_div_iff₀ hP).mpr;linarith
lemma JN (L:ι->Nat) (s:Int) (i:ι) (hL:0< L i)
  (A B:Int) (ba:A<=B+1):
  ((B:Real)-A+1)/period L-2<=((c7 L s i A B).card:Real)/\
   ((c7 L s i A B).card:Real)<=((B:Real)-A+1)/period L+1:=by
 have hP:(0:Real)< period L:=by exact_mod_cast period_pos L i hL
 have t:0<=(B:Real)-A+1:=by exact_mod_cast (show (0:Int)<=B-A+1 by omega)
 have J:(0:Real)<=L i:=VO _
 have O:(L i:Real)<=period L:=by
  exact_mod_cast (Nat.le_add_left _ _).trans (k8 L i)
 have fm:(L i:Real)/period L<=1:=(div_le_one hP).mpr O
 have o:0<=(L i:Real)/period L:=div_nonneg J hP.le
 have he:(((B:Real)+1-L i-s-offset L i)/period L)-
   (((A:Real)-s-offset L i)/period L)=
   ((B:Real)-A+1)/period L-(L i:Real)/period L:=by ring
 have h:=xW
  (((A:Real)-s-offset L i)/period L) (((B:Real)+1-L i-s-offset L i)/period L)
 change _<=((c7 L s i A B).card:Real)/\
  ((c7 L s i A B).card:Real)<=_ at h
 rw [he] at h;constructor
 ·
  linarith [h.1]
 ·
  apply h.2.trans;apply max_le
  ·
   linarith
  ·
   exact add_nonneg (div_nonneg t hP.le) zero_le_one
end aR.Slots
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {ι:Type*} [Fintype ι] [LinearOrder ι]
omit [Fintype ι] [LinearOrder ι] in
lemma Db (L:ι->Nat) (i:ι) (hi:0< L i):
  (0:Int)<=((L i:Int)-1)/2:=by
 apply Int.ediv_nonneg
 ·
  have:(1:Int)<=L i:=by exact_mod_cast hi
  linarith
 ·
  norm_num
lemma LJ (L:ι->Nat) (i:ι) (hi:0< L i):
  ((L i:Int)-1)/2<=period L:=by
 have t:(L i:Int)<=period L:=by
  exact_mod_cast (Nat.le_add_left _ _).trans (k8 L i)
 have o:=Db L i hi
 omega
lemma BZ (L:ι->Nat) [NeZero (period L)]
  (i:ι) (s:ZMod (period L)) (c:Int):
  ((c-(offset L i:Int)-((L i:Int)-1)/2:Int):ZMod (period L))=s↔
   ∃z:Int,c=aa L (s.val:Int) z i:=by
 constructor
 ·
  intro h
  have o:(((c-(offset L i:Int)-((L i:Int)-1)/2)-(s.val:Int):Int):
    ZMod (period L))=0:=by
   rw [Int.cast_sub,h,Y8,ZMod.natCast_zmod_val,sub_self]
  obtain ⟨z,o⟩:=(acq _ _).mp o;refine ⟨z,?_⟩;dsimp [aa,start];nlinarith only [o]
 ·
  rintro ⟨z,rfl⟩;dsimp [aa,start]
  have he:(s.val:Int)+z*(period L:Int)+(offset L i:Int)+((L i:Int)-1)/2-
    (offset L i:Int)-((L i:Int)-1)/2=(s.val:Int)+z*(period L:Int):=by ring
  rw [he,adk,Int.cast_mul,Y8,Y8,
   ZMod.natCast_zmod_val,ZMod.natCast_self,mul_zero,add_zero]
lemma B3 (L:ι->Nat) (s:Int) (i:ι) (hL:0< L i/\Odd (L i))
  {A B z:Int} (hz:z∈c7 L s i A B):
  A<=aa L s z i/\aa L s z i<=B:=by
 have h:=(jW L s i hL.1 A B z).mp hz
 have t:=lY L s z i hL.2
 have o:(1:Int)<=L i:=by exact_mod_cast hL.1
 constructor<;>linarith
lemma n7 (L:ι->Nat) (s:Int) (i:ι) (hL:0< L i/\Odd (L i))
  (A B z:Int):z∈c7 L s i A B↔
   A<=aa L s z i-((L i:Int)-1)/2/\
   aa L s z i+((L i:Int)-1)/2<=B:=by
 rw [jW L s i hL.1]
 have o:=lY L s z i hL.2
 have he:aa L s z i=start L s z i+((L i:Int)-1)/2:=rfl
 constructor<;>intro h<;>constructor<;>linarith [h.1,h.2]
lemma Iq (L:ι->Nat) (i:ι) (hi:0< L i)
  {A B c:Int} (a1:A+(period L:Int)<=c) (aG:c+(period L:Int)<=B):
  A<=c-((L i:Int)-1)/2/\c+((L i:Int)-1)/2<=B:=by
 have h:=LJ L i hi
 constructor<;>linarith
end aR.Slots

import Conjectures.BenGreen.UltraflatLittlewood.Gaps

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
namespace aR.FiniteField
variable {K E F:Type*} [Field K] [AddCommGroup E] [Module K E]
 [AddCommGroup F] [Module K F]
lemma linearForm_surjective {f:E→ₗ[K] K} (hf:f ≠ 0):YQ f:=by
 have o:∃x,f x ≠ 0:=by
  by_contra! h
  exact hf (acs h)
 obtain ⟨x,t⟩:=o;intro a;refine ⟨(a/f x)• x,?_⟩;simp only [map_smul,smul_eq_mul,div_mul_cancel₀ _ t]
lemma Qy {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f):∃x,f x=0/\g x ≠ 0:=by
 by_contra! h
 obtain ⟨v,J⟩:=linearForm_surjective hf 1;apply bQ (g v);apply acs;intro x
 have t:f (x-f x • v)=0:=by simp [J]
 have o:=h _ t
 simp only [map_sub,map_smul,smul_eq_mul] at o;change g x=g v*f x
 calc
  g x=f x*g v:=sub_eq_zero.mp o
  _=_:=mul_comm _ _
lemma Jq {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f):YQ (f.prod g):=by
 obtain ⟨v,t⟩:=linearForm_surjective hf 1;obtain ⟨w,hw,o⟩:=Qy hf bQ;rintro ⟨a,b⟩;refine ⟨a • v+((b-a*g v)/g w)• w,?_⟩;apply aaK
 ·
  change f (a • v+((b-a*g v)/g w)• w)=a;simp [t,hw]
 ·
  change g (a • v+((b-a*g v)/g w)• w)=b
  simp only [map_add,map_smul,smul_eq_mul,
   div_mul_cancel₀ _ o]
  ring
noncomputable def fiberEquiv (f:E→ₗ[K] F) (hf:YQ f) (a b:F):
    {x:E//f x=a}≃ {x:E//f x=b}:=by
  let d:=abS (hf (b-a))
  have o:f d=b-a:=Y4 (hf (b-a))
  exact
    { toFun:=λ x=>⟨x.1+d,by rw [map_add,x.2,o]; abel⟩
      invFun:=λ x=>⟨x.1-d,by rw [map_sub,x.2,o]; abel⟩
      left_inv:=λ x=>aal (by simp)
      right_inv:=λ x=>aal (by simp)}
section Cardinality
variable [Fintype E] [Fintype F] [DecidableEq F]
omit [Fintype F] in
lemma Wn (f:E→ₗ[K] F) (hf:YQ f) (a b:F):
  y9 {x:E//f x=a}=y9 {x:E//f x=b}:=
 ab4 (fiberEquiv f hf a b)
lemma Dj (f:E→ₗ[K] F) (hf:YQ f) (a:F):
  y9 E=y9 F*y9 {x:E//f x=a}:=by
 calc
  _=y9 (Σ b:F,{x:E//f x=b}):=
   (ab4 (Equiv.sigmaFiberEquiv f)).symm
  _=∑ b:F,y9 {x:E//f x=b}:=Fintype.card_sigma
  _=∑ _b:F,y9 {x:E//f x=a}:=
   UG rfl (λ b _=>Wn f hf b a)
  _=_:=by simp
end Cardinality
section ScalarCardinality
variable [Fintype K] [Fintype E] [DecidableEq K]
lemma p7 {f:E→ₗ[K] K} (hf:f ≠ 0) (a:K):
  y9 E=y9 K*y9 {x:E//f x=a}:=
 Dj f (linearForm_surjective hf) a
lemma lQ {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f) (a b:K):
  y9 E=(y9 K)^2*
   y9 {x:E//f x=a/\g x=b}:=by
 have h:=Dj (f.prod g) (Jq hf bQ) (a,b)
 simpa only [aaw,LinearMap.prod_apply,Function.prod_apply,Prod.mk.injEq,pow_two] using h
lemma Ny {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f) (a b:K):
  y9 {x:E//f x=a}=y9 K*
   y9 {x:E//f x=a/\g x=b}:=by
 have t:=p7 hf a
 have o:=lQ hf bQ a b
 have hq:0< y9 K:=YH
 apply Nat.eq_of_mul_eq_mul_left hq;nlinarith only [t,o]
omit [Fintype K] in
lemma MZ {f:E→ₗ[K] K} (hf:f ≠ 0) (a:K):
  0< y9 {x:E//f x=a}:=by
 obtain ⟨x,o⟩:=linearForm_surjective hf a
 let _ : Nonempty {x:E//f x=a}:=⟨⟨x,o⟩⟩
 exact YH
end ScalarCardinality
section Coordinates
variable {ι:Type*} [Fintype ι]
def dotForm (a:ι->K):(ι->K)→ₗ[K] K where
 toFun x:=dotProduct a x
 map_add' x y:=dotProduct_add a x y
 map_smul' c x:=dotProduct_smul c a x
@[simp] lemma dotForm_apply (a x:ι->K):dotForm a x=dotProduct a x:=rfl
lemma dotForm_injective:Xi (dotForm (K:=K) (ι:=ι)):=by
 classical
 intro a b o;funext i
 have h:=DFunLike.congr_fun o (Pi.single i 1)
 simpa using h
lemma dotForm_ne_zero {a:ι->K} (ha:a ≠ 0):dotForm a ≠ 0:=by
 intro h;apply ha;apply dotForm_injective
 calc
  dotForm a=0:=h
  _=dotForm 0:=by ext x; simp
omit [Fintype ι] in
lemma zK {a b:ι->K} (ha:a ≠ 0)
  (h:∀i j,a i*b j-a j*b i=0):∃c:K,b=c • a:=by
 have t:∃i,a i ≠ 0:=by
  by_contra! hz
  exact ha (funext hz)
 obtain ⟨i,hi⟩:=t;refine ⟨b i/a i,?_⟩;funext j;change b j=(b i/a i)*a j
 have o:=sub_eq_zero.mp (h i j)
 apply (mul_left_cancel₀ hi)
 calc
  a i*b j=a j*b i:=o
  _=a i*((b i/a i)*a j):=by field_simp
omit [Fintype ι] in
lemma L6 {a b:ι->K} (ha:a ≠ 0)
  (fN:∀c:K,b ≠ c • a):∃i j,a i*b j-a j*b i ≠ 0:=by
 by_contra! h
 obtain ⟨c,o⟩:=zK ha h;exact fN c o
lemma E5 {a b:ι->K} (fN:∀c:K,b ≠ c • a):
  ∀c:K,dotForm b ≠ c • dotForm a:=by
 intro c o;apply fN c;apply dotForm_injective
 calc
  dotForm b=c • dotForm a:=o
  _=dotForm (c • a):=by ext x; simp [smul_dotProduct]
end Coordinates
end aR.FiniteField
noncomputable section
open Filter
open scoped BigOperators
namespace aR.FiniteField
lemma xZ {z:Int} (hz:z ≠ 0) {q:Nat}
  (hq:z.natAbs< q):(z:ZMod q)≠ 0:=by
 intro h
 have o:=(acq z q).mp h
 have t:=Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp o)
 exact (not_lt_of_ge t) hq
lemma nQ {ι:Type*} [Fintype ι] (z:ι->Int):
  ∀ᶠ q:Nat in atTop,∀i,z i ≠ 0->(z i:ZMod q)≠ 0:=by
 classical
 let bound:=(Zt:Finset ι).sup (λ i=>(z i).natAbs)+1
 filter_upwards [eventually_ge_atTop bound] with q hq
 intro i hi;apply xZ hi
 have h:=Finset.le_sup (f:=λ i=>(z i).natAbs) (Kq i)
 dsimp [bound] at hq;omega
variable {ι κ:Type*} [Fintype ι] [Fintype κ]
omit [Fintype ι] in
lemma Kw {a b:ι->Int}
  (ha:(λ i=>(a i:Real))≠ 0)
  (fN:∀c:Real,(λ i=>(b i:Real))≠ c • (λ i=>(a i:Real))):
  ∃i j,a i*b j-a j*b i ≠ 0:=by
 obtain ⟨i,j,t⟩:=L6 ha fN;refine ⟨i,j,?_⟩;intro o;apply t;exact_mod_cast o
lemma DM (a:κ->ι->Int)
  (ha:∀s,(λ i=>(a s i:Real))≠ 0):
  ∀ᶠ q:Nat in atTop,∀s,(λ i=>(a s i:ZMod q))≠ 0:=by
 have h:=nQ (λ z:κ × ι=>a z.1 z.2)
 filter_upwards [h] with q hq
 intro s t;apply ha s;funext i
 have aN:(a s i:ZMod q)=0:=congrFun t i
 have o:a s i=0:=by
  by_contra J
  exact hq (s,i) J aN
 simp [o]
lemma rV (a:κ->ι->Int)
  (ha:∀s,(λ i=>(a s i:Real))≠ 0)
  (bP:Pairwise (λ s t=>∀c:Real,
   (λ i=>(a t i:Real))≠ c • (λ i=>(a s i:Real)))):
  ∀ᶠ q:Nat in atTop,Pairwise (λ s t=>∀c:ZMod q,
   (λ i=>(a t i:ZMod q))≠ c • (λ i=>(a s i:ZMod q))):=by
 let z:(κ × κ)× (ι × ι)->Int:=λ x=>
  a x.1.1 x.2.1*a x.1.2 x.2.2-a x.1.1 x.2.2*a x.1.2 x.2.1
 filter_upwards [nQ z] with q hq
 intro s t O c o;obtain ⟨i,j,aM⟩:=Kw (ha s) (bP O)
 have J:=hq ((s,t),(i,j)) aM
 apply J
 have hi:=congrFun o i
 have hj:=congrFun o j
 change (a t i:ZMod q)=c*(a s i:ZMod q) at hi;change (a t j:ZMod q)=c*(a s j:ZMod q) at hj;dsimp [z];push_cast;rw [hi,hj];ring
lemma pU (a:κ->ι->Int)
  (ha:∀s,(λ i=>(a s i:Real))≠ 0)
  (bP:Pairwise (λ s t=>∀c:Real,
   (λ i=>(a t i:Real))≠ c • (λ i=>(a s i:Real)))) (Q:Nat):
  ∃q:Nat,Q<=q/\q.Prime/\
   (∀s,(λ i=>(a s i:ZMod q))≠ 0)/\
   Pairwise (λ s t=>∀c:ZMod q,
    (λ i=>(a t i:ZMod q))≠ c • (λ i=>(a s i:ZMod q))):=by
 have he:=(DM a ha).and (rV a ha bP)
 obtain ⟨J,O⟩:=eventually_atTop.1 he;obtain ⟨q,hq,o⟩:=Nat.exists_infinite_primes (max J Q)
 exact ⟨q,(le_max_right J Q).trans hq,o,
  O q ((le_max_left J Q).trans hq)⟩
end aR.FiniteField
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {K E:Type*} [Field K] [AddCommGroup E] [Module K E]
 [Fintype K] [Fintype E] [DecidableEq K] [DecidableEq E]
def fiber (f:E→ₗ[K] K) (a:K):Finset E:=Finset.univ.filter λ x=>f x=a
omit [Fintype K] [DecidableEq E] in
@[simp] lemma mem_fiber (f:E→ₗ[K] K) (a:K) (x:E):
  x∈fiber f a↔f x=a:=by simp [fiber]
omit [Fintype K] [DecidableEq E] in
lemma Ci (f:E→ₗ[K] K) (a:K):
  (fiber f a).card=y9 {x:E//f x=a}:=by
 simp only [fiber,abQ]
omit [DecidableEq E] in
lemma Uz {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f) (a b:K):
  ((fiber f a).filter λ x=>g x=b).card*y9 K=(fiber f a).card:=by
 have h:=Ny hf bQ a b
 rw [abQ,abQ] at h;simpa only [fiber,Finset.filter_filter,adf] using h.symm
omit [DecidableEq E] in
lemma Oj {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f) (a:K) (B:Finset K):
  ((fiber f a).filter λ x=>g x∈B).card*y9 K=
   B.card*(fiber f a).card:=by
 rw [<-Finset.sum_card_fiberwise_eq_card_filter,Zu]
 calc
  (∑ b∈B,((fiber f a).filter λ x=>g x=b).card*y9 K)=
    ∑ _b∈B,(fiber f a).card:=
   UG rfl (λ b _=>Uz hf bQ a b)
  _=_:=by simp
omit [DecidableEq E] in
lemma kH {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f) (a:K) (B:Finset K):
  (((fiber f a).filter λ x=>g x∈B).card:Real)/(fiber f a).card=
   (B.card:Real)/y9 K:=by
 have o:(0:Real)< (fiber f a).card:=by
  exact_mod_cast (Ci f a).symm ▸ MZ hf a
 have hq:(0:Real)< y9 K:=by exact_mod_cast YH (α:=K)
 apply (div_eq_div_iff o.ne' hq.ne').mpr;exact_mod_cast Oj hf bQ a B
omit [Fintype K] [DecidableEq E] in
lemma AS {f g:E→ₗ[K] K} {c:K} (hg:g=c • f)
  (a:K) (B:Finset K) (hB:c*a∉B):
  (fiber f a).filter (λ x=>g x∈B)=∅:=by
 apply Finset.eq_empty_iff_forall_notMem.mpr;intro x t;obtain ⟨t,o⟩:=Finset.mem_filter.mp t;apply hB;simpa only [hg,acV,smul_eq_mul,(mem_fiber f a x).mp t] using o
omit [DecidableEq E] in
lemma j6 {f g:E→ₗ[K] K}
  (hf:f ≠ 0) (a:K) (B:Finset K)
  (hc:∀c:K,g=c • f->c*a∉B):
  (((fiber f a).filter λ x=>g x∈B).card:Real)/(fiber f a).card<=
   (B.card:Real)/y9 K:=by
 by_cases h:∃c:K,g=c • f
 ·
  obtain ⟨c,o⟩:=h;rw [AS o a B (hc c o)];simp only [ZE,ZJ,zero_div];positivity
 ·
  have t:∀c:K,g ≠ c • f:=by simpa only [not_exists] using h
  exact (kH hf t a B).le
omit [Fintype K] [Fintype E] [DecidableEq K] [DecidableEq E] in
lemma TQ {f g:E→ₗ[K] K} (hf:f ≠ 0) {c d:K}
  (hc:g=c • f) (hd:g=d • f):c=d:=by
 obtain ⟨v,o⟩:=linearForm_surjective hf 1
 have h:=DFunLike.congr_fun (hc.symm.trans hd) v
 simpa only [acV,smul_eq_mul,o,mul_one] using h
omit [Fintype K] [Fintype E] [DecidableEq K] [DecidableEq E] in
lemma RI {f g:E→ₗ[K] K} (hg:g ≠ 0) {c:K}
  (hc:g=c • f):c ≠ 0:=by
 intro o;apply hg;simpa only [o,zero_smul] using hc
end aR.FiniteField
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {q:Nat} [NeZero q]
def folded (a:ZMod q):Nat:=a.valMinAbs.natAbs
omit [NeZero q] in
@[simp] lemma YN:folded (0:ZMod q)=0:=by simp [folded]
omit [NeZero q] in
@[simp] lemma VF (a:ZMod q):folded (-a)=folded a:=by
 exact ZMod.natAbs_valMinAbs_neg a
lemma Vk (a:ZMod q):folded a<=q/2:=ZMod.natAbs_valMinAbs_le a
omit [NeZero q] in
lemma MY (a:ZMod q):folded a=0↔a=0:=by
 simp only [folded,Int.natAbs_eq_zero,ZMod.valMinAbs_eq_zero]
lemma Dl (a:ZMod q):(folded a:ZMod q)=a\/(folded a:ZMod q)= -a:=by
 unfold folded
 rw [ZMod.natCast_natAbs_valMinAbs]
 split_ifs<;>simp
lemma QJ (z:Int):folded (z:ZMod q)<=z.natAbs:=by
 exact ZMod.natAbs_min_of_le_div_two q (z:ZMod q).valMinAbs z
  (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
def b9 (q R:Nat) [NeZero q]:Finset (ZMod q):=
 Finset.univ.filter λ a=>folded a<=R
@[simp] lemma sI (R:Nat) (a:ZMod q):
  a∈b9 q R↔folded a<=R:=by simp [b9]
lemma qX (R:Nat):(b9 q R).card<=2*R+1:=by
 have aq:(b9 q R).image ZMod.valMinAbs ⊆
   Xd (-(R:Int)) R:=by
  intro z t;obtain ⟨a,O,rfl⟩:=Finset.mem_image.mp t
  have h:=(sI R a).mp O
  change a.valMinAbs.natAbs<=R at h
  have J: |a.valMinAbs| <=(R:Int):=by
   simpa only [Int.abs_eq_natAbs] using (show (a.valMinAbs.natAbs:Int)<=R by exact_mod_cast h)
  exact Finset.mem_Icc.mpr (abs_le.mp J)
 have o:=K6 aq
 rw [Y9 _ ZMod.injective_valMinAbs] at o
 have a5:(Xd (-(R:Int)) (R:Int)).card=2*R+1:=by
  rw [Int.card_Icc];omega
 exact o.trans_eq a5
lemma DH (a b:ZMod q):
  folded (a-b)<=((folded a:Int)-folded b).natAbs\/
   folded (a+b)<=((folded a:Int)-folded b).natAbs:=by
 have h:=QJ (q:=q) ((folded a:Int)-folded b)
 push_cast at h
 rcases Dl a with ha | ha<;>rcases Dl b with hb | hb
 ·
  exact Or.inl (by simpa only [ha,hb] using h)
 ·
  exact Or.inr (by simpa only [ha,hb,sub_neg_eq_add] using h)
 ·
  apply Or.inr
  have he:(-a)-b= -(a+b):=by ring
  simpa only [ha,hb,he,VF] using h
 ·
  apply Or.inl
  have he:(-a)-(-b)= -(a-b):=by ring
  simpa only [ha,hb,he,VF] using h
def chunk (R:Nat) (a:ZMod q):Nat:=(folded a-1)/R
lemma Er {a b R:Nat} (hR:0< R) (ha:1<=a) (hb:1<=b)
  (aj:(a-1)/R=(b-1)/R):((a:Int)-b).natAbs<=R:=by
 have aa:=acy (a-1) hR
 have O:=acy (b-1) hR
 have o:=aaC (a-1) R
 have J:=aaC (b-1) R
 rw [aj] at o
 have gv:a<=b+R/\b<=a+R:=by omega
 have t: |(a:Int)-b| <=(R:Int):=by
  apply abs_le.mpr
  constructor<;>omega
 exact_mod_cast (show (((a:Int)-b).natAbs:Int)<=R by simpa only [Int.abs_eq_natAbs] using t)
lemma j7 {R:Nat} (hR:0< R)
  {a b:ZMod q} (ha:a ≠ 0) (hb:b ≠ 0) (aj:chunk R a=chunk R b):
  a-b∈b9 q R\/a+b∈b9 q R:=by
 have t:1<=folded a:=Nat.one_le_iff_ne_zero.mpr (λ h=>ha ((MY a).mp h))
 have J:1<=folded b:=Nat.one_le_iff_ne_zero.mpr (λ h=>hb ((MY b).mp h))
 have o:=Er hR t J aj
 rcases DH a b with h | h
 ·
  exact Or.inl ((sI R (a-b)).mpr (h.trans o))
 ·
  exact Or.inr ((sI R (a+b)).mpr (h.trans o))
end aR.FiniteField
noncomputable section
open scoped BigOperators
namespace aR.aD
variable {Ω:Type*} [Fintype Ω]
def mean (F:Ω->Real):Real:=(∑ ω,F ω)/(y9 Ω:Real)
lemma VJ (F G:Ω->Real):mean (λ ω=>F ω+G ω)=mean F+mean G:=by
 simp only [mean,XL,add_div]
lemma Xv (F G:Ω->Real):mean (λ ω=>F ω-G ω)=mean F-mean G:=by
 simp only [mean,Ww,sub_div]
lemma g6 (c:Real) (F:Ω->Real):mean (λ ω=>c*F ω)=c*mean F:=by
 simp only [mean,<-Nk,mul_div_assoc]
lemma Xt {ι:Type*} [Fintype ι] (F:ι->Ω->Real):
  mean (λ ω=>∑ i,F i ω)=∑ i,mean (F i):=by
 simp only [mean,div_eq_mul_inv,Zu];rw [aai]
lemma kB [Nonempty Ω] (c:Real):mean (λ _:Ω=>c)=c:=by
 have o:(y9 Ω:Real)≠ 0:=by exact_mod_cast Fintype.card_ne_zero (α:=Ω)
 simp only [mean,Xg,Xm,nsmul_eq_mul];exact mul_div_cancel_left₀ c o
lemma j5 {F G:Ω->Real} (h:∀ω,F ω<=G ω):mean F<=mean G:=
 div_le_div_of_nonneg_right (S6 λ ω _=>h ω) (VO _)
lemma Nb {F:Ω->Real} (h:∀ω,0<=F ω):0<=mean F:=
 div_nonneg (aaf λ ω _=>h ω) (VO _)
lemma Vr [Nonempty Ω] (F:Ω->Real):∃ω,F ω<=mean F:=by
 classical
 obtain ⟨ω,_,t⟩:=abR Zt F abd;refine ⟨ω,?_⟩
 have h:=j5 (λ o=>t o (Kq _))
 rwa [kB] at h
lemma Mv (F:Ω->Real): |mean F| <=mean (λ ω=> |F ω|):=by
 rw [mean,abs_div,abs_of_nonneg (VO (y9 Ω):(0:Real)<=y9 Ω)];exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (VO _)
lemma Yh {ι S:Type*} [Fintype ι] [DecidableEq ι] [Fintype S] (F:ι->S->Real):
  mean (λ ω:ι->S=>∏ i,F i (ω i))=∏ i,mean (F i):=by
 simp only [mean,ab1,adl,Xm,
  Fintype.card_fun,Nat.cast_pow]
 rw [abG]
lemma y5 {ι κ S:Type*} [Fintype ι] [Fintype κ]
  [Fintype S] [Nonempty S] [DecidableEq κ] (j:ι->κ) (hj:Xi j) (F:ι->S->Real):
  mean (λ ω:κ->S=>∏ i,F i (ω (j i)))=∏ i,mean (F i):=by
 classical
 let G:κ->S->Real:=λ k x=>∏ i,if j i=k then F i x else 1
 have J (ω:κ->S):(∏ k,G k (ω k))=∏ i,F i (ω (j i)):=by
  dsimp [G];rw [Finset.prod_comm];apply abD rfl;intro i _;simp
 have t (k:κ):mean (G k)=∏ i,if j i=k then mean (F i) else 1:=by
  by_cases h:∃i,j i=k
  ·
   obtain ⟨i,rfl⟩:=h
   have he (x:S):G (j i) x=F i x:=by
    dsimp [G];simp [hj.eq_iff]
   rw [show G (j i)=F i from funext he];simp [hj.eq_iff]
  ·
   have o:∀i,j i ≠ k:=by simpa only [not_exists] using h
   have he:G k=λ _=>1:=by funext x; simp [G,o]
   simp [he,o,kB]
 calc
  _=mean (λ ω:κ->S=>∏ k,G k (ω k)):=by
   congr 1;funext ω;exact (J ω).symm
  _=∏ k,mean (G k):=Yh G
  _=∏ k,∏ i,if j i=k then mean (F i) else 1:=
   abD rfl (λ k _=>t k)
  _=_:=by rw [Finset.prod_comm]; simp
end aR.aD
noncomputable section
open scoped BigOperators
namespace aR.aD
variable {X Y Ω:Type*} [Fintype X] [Fintype Y] [Fintype Ω]
lemma Nj (F:X × Y->Real):mean F=mean (λ x=>mean (λ y=>F (x,y))):=by
 simp only [mean,Zo,aaw,ZU,
  div_eq_mul_inv,mul_inv_rev,Zu]
 apply UG rfl;intro x _;apply UG rfl;intro y _;ring
lemma WA (F:X->Y->Real):
  mean (λ x=>mean (F x))=mean (λ y=>mean (λ x=>F x y)):=by
 simp only [mean,div_eq_mul_inv,Zu];rw [aai];apply UG rfl;intro y _;apply UG rfl;intro x _;ring
lemma RK (F:X->Real) (G:Y->Real):
  mean (λ z:X × Y=>F z.1*G z.2)=mean F*mean G:=by
 rw [Nj];simp only [g6]
 calc
  mean (λ x=>F x*mean G)=mean (λ x=>mean G*F x):=by congr 1; funext x; ring
  _=mean G*mean F:=g6 _ _
  _=_:=mul_comm _ _
lemma B7 [DecidableEq X] (B:Finset X):
  mean (λ x=>if x∈B then (1:Real) else 0)=(B.card:Real)/y9 X:=by
 classical
 simp [mean]
lemma Bw [Nonempty X] (F:X->Real) (B:Finset X) {c M:Real}
  (hF:∀x,0<=F x/\F x<=M) (hc:0<=c) (hcM:c<=M)
  (cv:∀x,x∉B->F x=c):
  |mean F-c| <=((B.card:Real)/y9 X)*M:=by
 classical
 have he:mean F-c=mean (λ x=>F x-c):=by rw [Xv,kB]
 rw [he]
 calc
  _<=mean (λ x=> |F x-c|):=Mv _
  _<=mean (λ x=>M*(if x∈B then 1 else 0)):=by
   apply j5;intro x
   by_cases o:x∈B
   ·
    simp only [o,ite_true,mul_one]
    exact abs_le.mpr ⟨by linarith [(hF x).1],by linarith [(hF x).2]⟩
   ·
    simp [o,cv x o]
  _=_:=by rw [g6,B7]; ring
lemma oR (V:Ω->Real) (C:X->Ω->Real):
  mean (λ ω=>V ω*mean (λ x=>C x ω))=
   mean (λ x=>mean (λ ω=>V ω*C x ω)):=by
 have he (ω:Ω):V ω*mean (λ x=>C x ω)=mean (λ x=>V ω*C x ω):=
  (g6 _ _).symm
 simp only [he];exact WA _
lemma zE (V:Ω->Real) (C:X->Ω->Real):
  mean (λ ω=>V ω*(mean (λ x=>C x ω))^2)=
   mean (λ z:X × X=>mean (λ ω=>V ω*(C z.1 ω*C z.2 ω))):=by
 have he (ω:Ω):(mean (λ x=>C x ω))^2=
   mean (λ z:X × X=>C z.1 ω*C z.2 ω):=by
  simpa only [pow_two] using (RK (λ x=>C x ω) (λ x=>C x ω)).symm
 simp only [he];exact oR V _
lemma Ak (V Z:Ω->Real) (c:Real):
  mean (λ ω=>V ω*(Z ω-c)^2)=
   mean (λ ω=>V ω*(Z ω)^2)-2*c*mean (λ ω=>V ω*Z ω)+c^2*mean V:=by
 have he:(λ ω=>V ω*(Z ω-c)^2)=
   (λ ω=>(V ω*(Z ω)^2-2*c*(V ω*Z ω))+c^2*V ω):=by funext ω; ring
 rw [he,VJ,Xv,g6,g6]
lemma rG [Nonempty X]
  (V:Ω->Real) (C:X->Ω->Real) (dv:Finset X) (dA:Finset (X × X))
  (hV:∀ω,0<=V ω) (hC:∀x ω,0<=C x ω/\C x ω<=1)
  {c:Real} (hc:0<=c) (gn:c<=1)
  (bj:∀x,x∉dv->mean (λ ω=>V ω*C x ω)=c*mean V)
  (cl:∀z:X × X,z∉dA->
   mean (λ ω=>V ω*(C z.1 ω*C z.2 ω))=c^2*mean V):
  mean (λ ω=>V ω*(mean (λ x=>C x ω)-c)^2)<=
   ((dA.card:Real)/(y9 X:Real)^2+
    2*c*((dv.card:Real)/y9 X))*mean V:=by
 have o:=Nb hV
 have J:=Bw (λ x=>mean (λ ω=>V ω*C x ω)) dv
  (λ x=>⟨Nb (λ ω=>mul_nonneg (hV ω) (hC x ω).1),
   j5 (λ ω=>mul_le_of_le_one_right (hV ω) (hC x ω).2)⟩)
  (mul_nonneg hc o) (mul_le_of_le_one_left o gn) bj
 have iD:c^2<=1:=by nlinarith
 have t:=Bw (λ z:X × X=>mean (λ ω=>V ω*(C z.1 ω*C z.2 ω))) dA
  (λ z=>⟨Nb (λ ω=>mul_nonneg (hV ω) (mul_nonneg (hC z.1 ω).1 (hC z.2 ω).1)),
   j5 (λ ω=>mul_le_of_le_one_right (hV ω)
    ((mul_le_mul (hC z.1 ω).2 (hC z.2 ω).2 (hC z.2 ω).1 zero_le_one).trans_eq (one_mul 1)))⟩)
  (mul_nonneg (sq_nonneg c) o) (mul_le_of_le_one_left o iD) cl
 rw [<-oR] at J;rw [<-zE] at t;simp only [aaw,ZU] at t;rw [<-pow_two (y9 X:Real)] at t;rw [Ak]
 have hl:=(abs_le.mp J).1
 have O:=(abs_le.mp t).2
 have cL:=mul_le_mul_of_nonneg_left hl (by positivity:0<=2*c)
 nlinarith only [O,cL]
end aR.aD
noncomputable section
open scoped BigOperators
namespace aR.aD
variable {ι κ S:Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
 [Fintype S] [Nonempty S]
lemma pO (am:κ) (j:ι->κ)
  (hj:Xi j) (b8:∀i,j i ≠ am)
  (V:S->Real) (F:ι->S->Real):
  mean (λ ω:κ->S=>V (ω am)*(∏ i,F i (ω (j i))))=
   mean V*(∏ i,mean (F i)):=by
 classical
 let k:Option ι->κ:=Option.elim' am j
 let G:Option ι->S->Real:=Option.elim' V F
 have t:Xi k:=by
  intro a b o
  cases a with
  | none=>
   cases b with
   | none=>rfl
   | some b=>exact aaz (b8 b o.symm)
  | some a=>
   cases b with
   | none=>exact aaz (b8 a o)
   | some b=>exact congrArg some (hj o)
 have h:=y5 k t G
 simpa only [Fintype.prod_option,k,G,Option.elim'_none,Option.elim'_some] using h
lemma pD (am:κ) (j:ι->κ)
  (hj:Xi j) (b8:∀i,j i ≠ am)
  (V:S->Real) (F:ι->S->Real) (p:Real) (hF:∀i,mean (F i)=p):
  mean (λ ω:κ->S=>V (ω am)*(∏ i,F i (ω (j i))))=
   mean V*p^y9 ι:=by
 rw [pO am j hj b8 V F];simp only [hF,adl,Xm]
omit [Nonempty S] in
lemma wY [DecidableEq S] (s:S):
  mean (λ x:S=>if x=s then (1:Real) else 0)=1/y9 S:=by
 simpa using B7 ({s}:Finset S)
lemma Ew [DecidableEq S] (am:κ) (j:ι->κ)
  (hj:Xi j) (b8:∀i,j i ≠ am)
  (V:S->Real) (state:ι->S):
  mean (λ ω:κ->S=>V (ω am)*
   (∏ i,if ω (j i)=state i then (1:Real) else 0))=
   mean V*(1/(y9 S:Real))^y9 ι:=by
 exact pD am j hj b8 V
  (λ i x=>if x=state i then 1 else 0) _ (λ i=>wY (state i))
end aR.aD
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {ι:Type*} [Fintype ι] [LinearOrder ι]
 (L:ι->Nat) [NeZero (period L)] {q:Nat} [NeZero q]
abbrev aY:=ZMod (period L)× Bool
def lO (i:ι) (a:ZMod q):aY L:=
 (((FiniteField.folded a:Int)-(offset L i:Int)-((L i:Int)-1)/2:Int),
  decide (0< a.valMinAbs))
def iG (R:Nat) (i:ι) (a:ZMod q):Prop:=
 ((FiniteField.chunk R a*R+1:Nat):Int)<=
   (FiniteField.folded a:Int)-((L i:Int)-1)/2/\
  (FiniteField.folded a:Int)+((L i:Int)-1)/2<=
   (((FiniteField.chunk R a+1)*R:Nat):Int)
def e5 (R:Nat) (i:ι) (a:ZMod q) (u:aY L):Real:=by
 classical
 exact if iG L R i a then if u=lO L i a then 1 else 0 else 0
def aZ (R K:Nat) (i:ι) (a:ZMod q) (ω:Fin K->aY L):Real:=
 if h:FiniteField.chunk R a< K then e5 L R i a (ω ⟨FiniteField.chunk R a,h⟩) else 0
omit [NeZero (period L)] [NeZero q] in
lemma jd (R K:Nat) (i:ι) (a:ZMod q) (ω:Fin K->aY L):
  0<=aZ L R K i a ω/\aZ L R K i a ω<=1:=by
 classical
 unfold aZ e5
 split_ifs<;>norm_num
omit [NeZero (period L)] [NeZero q] in
lemma g5 (R K:Nat) (i:ι) (a:ZMod q)
  (hk:FiniteField.chunk R a< K) (ω:Fin K->aY L):
  aZ L R K i a ω=e5 L R i a (ω ⟨FiniteField.chunk R a,hk⟩):=by
 simp only [aZ,hk,dite_eq_left]
omit [NeZero (period L)] [NeZero q] in
lemma qy (R K:Nat) (i:ι) (a:ZMod q)
  (hk:FiniteField.chunk R a< K) (hm:iG L R i a)
  (ω:Fin K->aY L):
  aZ L R K i a ω=
   if ω ⟨FiniteField.chunk R a,hk⟩=lO L i a then 1 else 0:=by
 classical
 simp only [g5 L R K i a hk,e5,hm,ite_true]
omit [NeZero (period L)] [NeZero q] in
lemma T8 (R:Nat) (i:ι) (hi:0< L i) (a:ZMod q)
  (a1:(FiniteField.chunk R a*R+1)+period L<=FiniteField.folded a)
  (aG:FiniteField.folded a+period L<=(FiniteField.chunk R a+1)*R):
  iG L R i a:=by
 apply Iq L i hi
 ·
  exact_mod_cast a1
 ·
  exact_mod_cast aG
omit [LinearOrder ι] in
lemma M7:y9 (aY L)=2*period L:=by
 simp only [aY,aaw,abF,Fintype.card_bool,adf]
omit [NeZero q] in
lemma n8 (R:Nat) (i:ι) (a:ZMod q)
  (hm:iG L R i a):
  aD.mean (e5 L R i a)=1/(2*(period L:Real)):=by
 classical
 have he:e5 L R i a=λ u=>if u=lO L i a then 1 else 0:=by
  funext u;simp only [e5,hm,ite_true]
 rw [he,aD.wY,M7];push_cast;rfl
omit [NeZero q] in
lemma p9 {J:Type*} [Fintype J]
  (R K:Nat) (am:Fin K) (i:J->ι) (a:J->ZMod q)
  (hk:∀j,FiniteField.chunk R (a j)< K)
  (hm:∀j,iG L R (i j) (a j))
  (hinj:Xi (λ j=>FiniteField.chunk R (a j)))
  (b8:∀j,FiniteField.chunk R (a j)≠ am.val)
  (V:aY L->Real):
  aD.mean (λ ω:Fin K->aY L=>V (ω am)*
   (∏ j,aZ L R K (i j) (a j) ω))=
   aD.mean V*(1/(2*(period L:Real)))^y9 J:=by
 classical
 let k:J->Fin K:=λ j=>⟨FiniteField.chunk R (a j),hk j⟩
 have t:Xi k:=λ x y h=>hinj (congrArg Fin.val h)
 have o:∀j,k j ≠ am:=λ j h=>b8 j (congrArg Fin.val h)
 have h:=aD.Ew am k t o V (λ j=>lO L (i j) (a j))
 have he (ω:Fin K->aY L):
   (∏ j,aZ L R K (i j) (a j) ω)=
   ∏ j,if ω (k j)=lO L (i j) (a j) then (1:Real) else 0:=by
  apply abD rfl;intro j _;exact qy L R K (i j) (a j) (hk j) (hm j) ω
 simp only [he];simpa only [M7,ZU,Nat.cast_two] using h
omit [NeZero q] in
lemma lX (R K:Nat) (i:ι) (hi:0< L i/\Odd (L i))
  (a:ZMod q) (ω:Fin K->aY L)
  (h:aZ L R K i a ω=1):
  ∃hk:FiniteField.chunk R a< K,∃z:Int,
   (FiniteField.folded a:Int)=aa L ((ω ⟨FiniteField.chunk R a,hk⟩).1.val:Int) z i/\
   z∈c7 L ((ω ⟨FiniteField.chunk R a,hk⟩).1.val:Int) i
    (FiniteField.chunk R a*R+1) ((FiniteField.chunk R a+1)*R):=by
 classical
 by_cases hk:FiniteField.chunk R a< K
 ·
  rw [g5 L R K i a hk] at h
  have hm:iG L R i a:=by
   by_contra hm
   simp [e5,hm] at h
  have o:ω ⟨FiniteField.chunk R a,hk⟩=lO L i a:=by
   by_contra o
   simp [e5,hm,o] at h
  have J:(((FiniteField.folded a:Int)-(offset L i:Int)-((L i:Int)-1)/2:Int):
    ZMod (period L))=(ω ⟨FiniteField.chunk R a,hk⟩).1:=
   (congrArg Prod.fst o).symm
  obtain ⟨z,t⟩:=(BZ L i _ _).mp J;refine ⟨hk,z,t,?_⟩;rw [n7 L _ i hi,<-t];exact hm
 ·
  simp [aZ,hk] at h
end aR.Slots
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {q:Nat} [NeZero q]
def i7 (b:Bool) (c:Int):ZMod q:=if b then (c:ZMod q) else (-c:ZMod q)
lemma q8 (b:Bool) {c:Int} (hc:0< c) (hq:2*c< q):
  (i7 (q:=q) b c).valMinAbs=if b then c else -c:=by
 cases b<;>simp only [i7,XD,ite_false,ite_true]
 ·
  apply (ZMod.valMinAbs_spec _ _).mpr
  exact ⟨by simp,by omega,by omega⟩
 ·
  apply (ZMod.valMinAbs_spec _ _).mpr
  exact ⟨rfl,by omega,by omega⟩
lemma LQ (b:Bool) {c:Int} (hc:0< c) (hq:2*c< q):
  (FiniteField.folded (i7 (q:=q) b c):Int)=c:=by
 rw [FiniteField.folded,q8 b hc hq]
 cases b<;>simp [abs_of_pos hc]
lemma OP (b:Bool) {c:Int} (hc:0< c) (hq:2*c< q):
  decide (0< (i7 (q:=q) b c).valMinAbs)=b:=by
 rw [q8 b hc hq]
 cases b<;>simp [hc,hc.le]
omit [NeZero q] in
lemma kN (a:ZMod q):
  i7 (decide (0< a.valMinAbs)) (FiniteField.folded a:Int)=a:=by
 by_cases h:0< a.valMinAbs
 ·
  simp [i7,FiniteField.folded,h,abs_of_pos h]
 ·
  simp [i7,FiniteField.folded,h,
   abs_of_nonpos (le_of_not_gt h)]
omit [NeZero q] in
lemma I7 {R k:Nat} (hR:0< R) (a:ZMod q)
  (cC:k*R+1<=FiniteField.folded a)
  (dU:FiniteField.folded a<=(k+1)*R):FiniteField.chunk R a=k:=by
 unfold FiniteField.chunk
 apply (Nat.div_eq_iff hR).mpr;rw [Nat.add_mul,Nat.one_mul] at dU
 constructor<;>omega
variable {ι:Type*} [Fintype ι] [LinearOrder ι]
 (L:ι->Nat) [NeZero (period L)]
def mC (_R K:Nat) (i:ι) (ω:Fin K->aY L) (k:Fin K) (z:Int):ZMod q:=
 i7 (ω k).2 (aa L ((ω k).1.val:Int) z i)
omit [NeZero q] [NeZero (period L)] in
lemma tM {R K:Nat} {i:ι} (hi:0< L i/\Odd (L i))
  (hq:2*K*R< q) (ω:Fin K->aY L) (k:Fin K) {z:Int}
  (hz:z∈c7 L ((ω k).1.val:Int) i (k.val*R+1) ((k.val+1)*R)):
  0< aa L ((ω k).1.val:Int) z i/\
   2*aa L ((ω k).1.val:Int) z i< q:=by
 have o:=B3 L _ i hi hz
 have J:=abP R (aac k.isLt)
 have t:((k.val+1:Nat):Int)*R<=(K:Int)*R:=by exact_mod_cast J
 push_cast at t
 have cp:(2:Int)*K*R< q:=by exact_mod_cast hq
 constructor
 ·
  have O:(0:Int)<=(k.val:Int)*R:=mul_nonneg (aaE _) (aaE _)
  linarith only [o.1,O]
 ·
  nlinarith only [o.2,t,cp]
omit [NeZero (period L)] in
lemma jN {R K:Nat} {i:ι} (hi:0< L i/\Odd (L i))
  (hq:2*K*R< q) (ω:Fin K->aY L) (k:Fin K) {z:Int}
  (hz:z∈c7 L ((ω k).1.val:Int) i (k.val*R+1) ((k.val+1)*R)):
  (FiniteField.folded (mC (q:=q) L R K i ω k z):Int)=
   aa L ((ω k).1.val:Int) z i:=by
 have o:=tM L hi hq ω k hz
 exact LQ _ o.1 o.2
omit [NeZero (period L)] in
lemma lP {R K:Nat} (hR:0< R) {i:ι} (hi:0< L i/\Odd (L i))
  (hq:2*K*R< q) (ω:Fin K->aY L) (k:Fin K) {z:Int}
  (hz:z∈c7 L ((ω k).1.val:Int) i (k.val*R+1) ((k.val+1)*R)):
  FiniteField.chunk R (mC (q:=q) L R K i ω k z)=k.val:=by
 have hf:=jN L hi hq ω k hz
 have o:=B3 L _ i hi hz
 rw [<-hf] at o;apply I7 hR
 ·
  exact_mod_cast o.1
 ·
  exact_mod_cast o.2
theorem Eh {R K:Nat} (hR:0< R) {i:ι}
  (hi:0< L i/\Odd (L i)) (hq:2*K*R< q)
  (ω:Fin K->aY L) (k:Fin K) {z:Int}
  (hz:z∈c7 L ((ω k).1.val:Int) i (k.val*R+1) ((k.val+1)*R)):
  aZ L R K i (mC (q:=q) L R K i ω k z) ω=1:=by
 classical
 let a:ZMod q:=mC L R K i ω k z
 have hf:(FiniteField.folded a:Int)=aa L ((ω k).1.val:Int) z i:=
  jN L hi hq ω k hz
 have o:FiniteField.chunk R a=k.val:=lP L hR hi hq ω k hz
 have J:FiniteField.chunk R a< K:=o.trans_lt k.isLt
 have t:(⟨FiniteField.chunk R a,J⟩:Fin K)=k:=abl o
 have hm:iG L R i a:=by
  unfold iG
  rw [o,hf];exact (n7 L _ i hi _ _ z).mp hz
 have ht:lO L i a=ω k:=by
  apply aaK
  ·
   change (((FiniteField.folded a:Int) - (offset L i:Int) - ((L i:Int) - 1)/2:Int):
    ZMod (period L))=(ω k).1
   rw [hf];exact (BZ L i (ω k).1 _).mpr ⟨z,rfl⟩
  ·
   have O:=tM L hi hq ω k hz
   exact OP _ O.1 O.2
 change aZ L R K i a ω=1;rw [qy L R K i a J hm,t,ht];simp
def cV (R K:Nat) (i:ι) (ω:Fin K->aY L):Finset (ZMod q):=
 Finset.univ.filter (λ a=>aZ L R K i a ω=1)
omit [NeZero (period L)] in
@[simp] lemma gT (R K:Nat) (i:ι) (ω:Fin K->aY L) (a:ZMod q):
  a∈cV L R K i ω↔aZ L R K i a ω=1:=by
 simp [cV]
abbrev wB (R K:Nat) (i:ι) (ω:Fin K->aY L):=
 (k:Fin K)× ↥(c7 L ((ω k).1.val:Int) i (k.val*R+1) ((k.val+1)*R))
lemma Fe (s:Int) (i:ι):Xi (λ z=>aa L s z i):=by
 intro z o h
 apply mul_right_cancel₀ (show (period L:Int)≠ 0 by exact_mod_cast NeZero.ne (period L))
 dsimp [aa,start] at h;linarith only [h]
omit [NeZero q] [NeZero (period L)] in
lemma D9 {R K:Nat} {i:ι} {a:ZMod q} (ω:Fin K->aY L)
  (hk:FiniteField.chunk R a< K) (h:aZ L R K i a ω=1):
  ω ⟨FiniteField.chunk R a,hk⟩=lO L i a:=by
 classical
 rw [g5 L R K i a hk] at h
 by_contra o
 simp [e5,o] at h
def sw (R K:Nat) (i:ι) (ω:Fin K->aY L)
  (p:wB L R K i ω):ZMod q:=mC L R K i ω p.1 p.2.val
lemma zG {R K:Nat} (hR:0< R) {i:ι}
  (hi:0< L i/\Odd (L i)) (hq:2*K*R< q) (ω:Fin K->aY L):
  Xi (sw (q:=q) L R K i ω):=by
 rintro ⟨k,z⟩ ⟨l,t⟩ he
 have hk:=lP L hR hi hq ω k z.property
 have hl:=lP L hR hi hq ω l t.property
 have O:k=l:=abl (hk.symm.trans ((congrArg (FiniteField.chunk R) he).trans hl))
 cases O
 have hf:=jN L hi hq ω k z.property
 have cm:=jN L hi hq ω k t.property
 have o:aa L ((ω k).1.val:Int) z.val i=aa L ((ω k).1.val:Int) t.val i:=
  hf.symm.trans ((congrArg (λ a:ZMod q=>(FiniteField.folded a:Int)) he).trans cm)
 have J:z=t:=aal (Fe L _ i o)
 cases J;rfl
lemma AQ {R K:Nat} {i:ι}
  (hi:0< L i/\Odd (L i)) (ω:Fin K->aY L) {a:ZMod q}
  (ha:a∈cV L R K i ω):
  ∃p:wB L R K i ω,sw L R K i ω p=a:=by
 have hp:=(gT L R K i ω a).mp ha
 obtain ⟨o,z,hf,J⟩:=lX L R K i hi a ω hp
 have O:=D9 L ω o hp
 refine ⟨⟨⟨FiniteField.chunk R a,o⟩,⟨z,J⟩⟩,?_⟩
 change i7 (ω ⟨FiniteField.chunk R a,o⟩).2
  (aa L ((ω ⟨FiniteField.chunk R a,o⟩).1.val:Int) z i)=a
 rw [<-hf]
 have t:=congrArg acU O
 change (ω ⟨FiniteField.chunk R a,o⟩).2=decide (0< a.valMinAbs) at t;rw [t,kN]
theorem Mh {R K:Nat} (hR:0< R) {i:ι}
  (hi:0< L i/\Odd (L i)) (hq:2*K*R< q) (ω:Fin K->aY L):
  (cV (q:=q) L R K i ω).card=
   ∑ k:Fin K,(c7 L ((ω k).1.val:Int) i
    (k.val*R+1) ((k.val+1)*R)).card:=by
 classical
 let f:wB L R K i ω->↥(cV (q:=q) L R K i ω):=
  λ p=>⟨sw L R K i ω p,
   (gT L R K i ω _).mpr (Eh L hR hi hq ω p.1 p.2.property)⟩
 have hf:acz f:=by
  constructor
  ·
   intro p o he;exact zG L hR hi hq ω (congrArg Subtype.val he)
  ·
   intro a;obtain ⟨p,hp⟩:=AQ L hi ω a.property;exact ⟨p,aal hp⟩
 calc
  _=y9 ↥(cV (q:=q) L R K i ω):=(abH _).symm
  _=y9 (wB L R K i ω):=(ab4 (adp f hf)).symm
  _=∑ k:Fin K,y9 ↥(c7 L ((ω k).1.val:Int) i
    (k.val*R+1) ((k.val+1)*R)):=Fintype.card_sigma
  _=_:=UG rfl (λ _ _=>abH _)
theorem zL {R K:Nat} (hR:0< R) {i:ι}
  (hi:0< L i/\Odd (L i)) (hq:2*K*R< q) (ω:Fin K->aY L):
  (K:Real)*((R:Real)/period L - 2)<=(cV (q:=q) L R K i ω).card/\
   ((cV (q:=q) L R K i ω).card:Real)<=
    (K:Real)*((R:Real)/period L+1):=by
 have he (k:Fin K):=JN L ((ω k).1.val:Int) i hi.1
  (k.val*R+1) ((k.val+1)*R) (by have h:=aaE R; nlinarith)
 simp only [Int.cast_mul,adk,Y8,Int.cast_one] at he
 have o (k:Fin K):
   (R:Real)/period L - 2<=((c7 L ((ω k).1.val:Int) i
    (k.val*R+1) ((k.val+1)*R)).card:Real)/\
   ((c7 L ((ω k).1.val:Int) i (k.val*R+1) ((k.val+1)*R)).card:Real)<=
    (R:Real)/period L+1:=by
  have h:=he k
  have hw:((k.val:Real)+1)*R - ((k.val:Real)*R+1)+1=R:=by ring
  rw [hw] at h;exact h
 rw [Mh L hR hi hq ω,adh];constructor
 ·
  have h:=S6 (λ k (_:k∈(Zt:Finset (Fin K)))=>(o k).1)
  simpa only [Xg,Xm,aaZ,nsmul_eq_mul] using h
 ·
  have h:=S6 (λ k (_:k∈(Zt:Finset (Fin K)))=>(o k).2)
  simpa only [Xg,Xm,aaZ,nsmul_eq_mul] using h
end aR.Slots
end
noncomputable section
open scoped BigOperators
namespace aR.Matching
variable {E:Type*} [Fintype E] [DecidableEq E]
def average (p:Real) (F:(E->Bool)->Real):Real:=
 ∑ b:E->Bool,Rounding.mass (λ _:E=>p) b*F b
def avoid (A:Finset E) (b:E->Bool):Real:=
 if∀e∈A,b e=false then 1 else 0
theorem average_const (p c:Real):average (E:=E) p (λ _=>c)=c:=by
 rw [average,<-Zu,Rounding.Xr,one_mul]
theorem Ni (p:Real) (F G:(E->Bool)->Real):
  average p (λ b=>F b+G b)=average p F+average p G:=by
 simp only [average,mul_add,XL]
theorem rD (p:Real) (F G:(E->Bool)->Real):
  average p (λ b=>F b - G b)=average p F - average p G:=by
 simp only [average,mul_sub,Ww]
theorem jR (p c:Real) (F:(E->Bool)->Real):
  average p (λ b=>c*F b)=c*average p F:=by
 simp only [average,Nk];apply UG rfl;intro b _;ring
theorem xB {K:Type*} [Fintype K] (p:Real) (F:K->(E->Bool)->Real):
  average p (λ b=>∑ i,F i b)=∑ i,average p (F i):=by
 simp only [average,Nk];rw [aai]
theorem kV {p:Real} (hp:0<=p) (bw:p<=1)
  {F G:(E->Bool)->Real} (hFG:∀b,F b<=G b):average p F<=average p G:=
 S6 λ b _=>mul_le_mul_of_nonneg_left (hFG b)
  (Rounding.SX (λ _=>hp) (λ _=>bw) b)
theorem W8 (p:Real) (f:E->Bool->Real):
  average p (λ b=>∏ e,f e (b e))=
   ∏ e,∑ c:Bool,Rounding.weight p c*f e c:=by
 rw [average,abG];apply UG rfl;intro b _;simp only [Rounding.XS,ZO]
theorem Wq (A:Finset E) (b:E->Bool):
  avoid A b=∏ e,if e∈A then (if b e=false then (1:Real) else 0) else 1:=by
 rw [Fintype.prod_ite_mem,Finset.prod_boole]
 by_cases h:∀e∈A,b e=false<;>simp [avoid,h]
theorem UC (e:E) (b:E->Bool):
  avoid {e} b=if b e=false then 1 else 0:=by
 cases h:b e<;>simp [avoid,h]
theorem Ym (A B:Finset E) (b:E->Bool):
  avoid A b*avoid B b=avoid (A∪B) b:=by
 have h:(∀e∈A∪B,b e=false)↔
   (∀e∈A,b e=false)/\(∀e∈B,b e=false):=by
  simp only [Finset.mem_union,or_imp,forall_and]
 unfold avoid
 simp only [h]
 split_ifs<;>simp_all
theorem m6 (p:Real) (A:Finset E):
  average p (avoid A)=(1 - p)^A.card:=by
 have h:avoid A=λ b=>
   ∏ e,if e∈A then (if b e=false then (1:Real) else 0) else 1:=
  funext (Wq A)
 rw [h,W8 p (λ e c=>if e∈A then (if c=false then (1:Real) else 0) else 1)]
 calc
  (∏ e,∑ c:Bool,Rounding.weight p c*
   (if e∈A then (if c=false then (1:Real) else 0) else 1))=
    ∏ e,if e∈A then 1 - p else 1:=by
   apply abD rfl;intro e _
   by_cases he:e∈A<;>simp [he,Rounding.weight_apply]
  _=(1 - p)^A.card:=by rw [Fintype.prod_ite_mem]; simp
theorem Dk (p:Real) (A B:Finset E):
  average p (λ b=>avoid A b*avoid B b)=(1 - p)^(A∪B).card:=by
 simp only [Ym,m6]
omit [Fintype E] in
theorem nS (p:Real) (A B:Finset E):
  (1 - p)^(A∪B).card - (1 - p)^A.card*(1 - p)^B.card=
   (1 - p)^(A∪B).card*(1 - (1 - p)^(A∩B).card):=by
 have h:(1 - p)^A.card*(1 - p)^B.card=
   (1 - p)^(A∪B).card*(1 - p)^(A∩B).card:=by
  rw [<-pow_add,<-pow_add,adn]
 rw [h];ring
omit [Fintype E] in
theorem Fn {p:Real} (hp:0<=p) (bw:p<=1)
    (A B:Finset E):
    (1 - p)^(A∪B).card - (1 - p)^A.card*(1 - p)^B.card<=
      p*(A∩B).card:=by
  rw [nS]
  have hq:0<=1 - p:=by linarith
  have o:1 - p<=1:=by linarith
  have J:=one_add_mul_le_pow (by linarith: -2<= -p) (A∩B).card
  have t:1 - (1 - p)^(A∩B).card<=p*(A∩B).card:=by
    simpa only [sub_eq_add_neg,mul_neg,neg_add_rev] using (by linarith:
      1 - (1+ -p)^(A∩B).card<=p*(A∩B).card)
  calc
    _<=1 - (1 - p)^(A∩B).card:=by
      exact mul_le_of_le_one_left (sub_nonneg.mpr (pow_le_one₀ hq o))
        (pow_le_one₀ hq o)
    _<=_:=t
theorem Mr (p:Real) (F G:(E->Bool)->Real):
  average p (λ b=>(F b - average p F)*(G b - average p G))=
   average p (λ b=>F b*G b) - average p F*average p G:=by
 have h:(λ b=>(F b - average p F)*(G b - average p G))=
   (λ b=>((F b*G b - average p G*F b) - average p F*G b)+
    average p F*average p G):=by funext b; ring
 rw [h,Ni,rD,rD,jR,
  jR,average_const]
 ring
theorem variance_sum {K:Type*} [Fintype K] (p:Real) (F:K->(E->Bool)->Real):
  average p (λ b=>((∑ i,F i b) - ∑ i,average p (F i))^2)=
   ∑ i,∑ j,(average p (λ b=>F i b*F j b) - average p (F i)*average p (F j)):=by
 have h:(λ b=>((∑ i,F i b) - ∑ i,average p (F i))^2)=
   (λ b=>∑ i,∑ j,(F i b - average p (F i))*(F j b - average p (F j))):=by
  funext b;rw [<-Ww,pow_two,Zu];simp only [Nk]
 rw [h,xB];apply UG rfl;intro i _;rw [xB];simp only [Mr]
theorem K5 {K:Type*} [Fintype K]
  {p:Real} (hp:0<=p) (bw:p<=1) (A:K->Finset E):
  average p (λ b=>((∑ i,avoid (A i) b) - ∑ i,(1 - p)^(A i).card)^2)<=
   p*∑ i,∑ j,((A i∩A j).card:Real):=by
 have h:=variance_sum p (λ i=>avoid (A i))
 simp only [m6,Dk] at h;rw [h,Nk];apply S6;intro i _;rw [Nk]
 exact S6 λ j _=>Fn hp bw (A i) (A j)
def multiplicity {K:Type*} [Fintype K] (A:K->Finset E) (e:E):Nat:=
 (Finset.univ.filter λ i=>e∈A i).card
theorem uq (A:Finset E):
  (A.card:Real)=∑ e:E,if e∈A then 1 else 0:=by
 simp
omit [Fintype E] in
theorem gY {K:Type*} [Fintype K] (A:K->Finset E) (e:E):
  (multiplicity A e:Real)=∑ i:K,if e∈A i then 1 else 0:=by
 simp [multiplicity]
theorem Ru {K:Type*} [Fintype K] (A:K->Finset E):
  (∑ e:E,(multiplicity A e:Real))=∑ i:K,((A i).card:Real):=by
 simp only [gY,uq];rw [aai]
theorem zW (A B:Finset E):
  ((A∩B).card:Real)=
   ∑ e:E,(if e∈A then (1:Real) else 0)*(if e∈B then 1 else 0):=by
 rw [uq];apply UG rfl;intro e _
 by_cases o:e∈A<;>by_cases t:e∈B<;>simp [o,t]
theorem nC {K:Type*} [Fintype K]
  (A:K->Finset E):
  (∑ i:K,∑ j:K,((A i∩A j).card:Real))=
   ∑ e:E,(multiplicity A e:Real)^2:=by
 simp only [zW,gY]
 calc
  (∑ i:K,∑ j:K,∑ e:E,
   (if e∈A i then (1:Real) else 0)*(if e∈A j then 1 else 0))=
    ∑ i:K,∑ e:E,∑ j:K,
     (if e∈A i then (1:Real) else 0)*(if e∈A j then 1 else 0):=by
   apply UG rfl;intro i _;rw [aai]
  _=∑ e:E,∑ i:K,∑ j:K,
    (if e∈A i then (1:Real) else 0)*(if e∈A j then 1 else 0):=by
   rw [aai]
  _=_:=by
   apply UG rfl;intro e _;rw [pow_two,Zu];simp only [Nk]
theorem o7 {K:Type*} [Fintype K]
  (A:K->Finset E) {M:Real} (hM:∀e,(multiplicity A e:Real)<=M):
  (∑ i:K,∑ j:K,((A i∩A j).card:Real))<=
   M*∑ i:K,((A i).card:Real):=by
 rw [nC]
 calc
  (∑ e:E,(multiplicity A e:Real)^2)<=
    ∑ e:E,M*(multiplicity A e:Real):=by
   apply S6;intro e _
   have h:=mul_le_mul_of_nonneg_right (hM e) (VO (multiplicity A e))
   simpa only [pow_two] using h
  _=_:=by rw [<-Nk,Ru]
theorem jM {K:Type*} [Fintype K]
  {p:Real} (hp:0<=p) (bw:p<=1) (A:K->Finset E)
  {M:Real} (hM:∀e,(multiplicity A e:Real)<=M):
  average p (λ b=>((∑ i,avoid (A i) b) - ∑ i,(1 - p)^(A i).card)^2)<=
   p*M*∑ i:K,((A i).card:Real):=by
 refine (K5 hp bw A).trans ?_
 have h:=mul_le_mul_of_nonneg_left (o7 A hM) hp
 simpa only [mul_assoc] using h
theorem jA {K:Type*} [Fintype K]
  {p:Real} (hp:0<=p) (bw:p<=1) (A:K->Finset E)
  {M D:Real} (hM0:0<=M) (hM:∀e,(multiplicity A e:Real)<=M)
  (hD:∀i,((A i).card:Real)<=D):
  average p (λ b=>((∑ i,avoid (A i) b) - ∑ i,(1 - p)^(A i).card)^2)<=
   p*M*y9 K*D:=by
 refine (jM hp bw A hM).trans ?_
 have o:(∑ i:K,((A i).card:Real))<=y9 K*D:=by
  simpa only [Xg,Xm,nsmul_eq_mul] using
   (S6 λ i (_:i∈(Zt:Finset K))=>hD i)
 have h:=mul_le_mul_of_nonneg_left o (mul_nonneg hp hM0)
 simpa only [mul_assoc] using h
theorem Ri {p:Real} (hp:0<=p) (bw:p<=1)
  (F:(E->Bool)->Real) (hF:∀b,0<=F b) (t:Real):
  t*average p (λ b=>if t<=F b then 1 else 0)<=average p F:=by
 rw [<-jR];apply kV hp bw;intro b
 by_cases h:t<=F b<;>simp [h,hF b]
theorem yQ {p:Real} (hp:0<=p) (bw:p<=1)
  (F:(E->Bool)->Real) (c:Real) {t:Real} (ht:0<=t):
  t^2*average p (λ b=>if t<= |F b - c| then 1 else 0)<=
   average p (λ b=>(F b - c)^2):=by
 rw [<-jR];apply kV hp bw;intro b
 by_cases h:t<= |F b - c|
 ·
  simp only [h,↓reduceIte,mul_one]
  have o:=mul_self_le_mul_self ht h
  simpa only [<-pow_two,sq_abs] using o
 ·
  simp only [h,↓reduceIte,mul_zero];exact sq_nonneg _
theorem tA {K:Type*} [Fintype K]
  {p:Real} (hp:0<=p) (bw:p<=1)
  (Bad:K->(E->Bool)->Prop) [∀i,DecidablePred (Bad i)]
  (hBad:(∑ i,average p (λ b=>if Bad i b then 1 else 0))< 1):
  ∃b:E->Bool,∀i,¬Bad i b:=by
 classical
 by_contra h
 push Not at h
 have o:∀b:E->Bool,(1:Real)<=∑ i:K,if Bad i b then 1 else 0:=by
  intro b;obtain ⟨i,hi⟩:=h b
  have J:(if Bad i b then (1:Real) else 0)<=∑ j:K,if Bad j b then 1 else 0:=
   Yz (f:=λ j=>if Bad j b then (1:Real) else 0)
    (λ j _=>by split_ifs<;>norm_num) (Kq i)
  simpa only [hi,↓reduceIte] using J
 have t:=kV hp bw o
 rw [average_const,xB] at t;linarith
end aR.Matching
noncomputable section
open scoped BigOperators
namespace aR.Packing
variable {V E:Type*} [DecidableEq V] [DecidableEq E]
def IsMatching (ab:E->Finset V) (S:Finset E):Prop:=
 (S:Set E).PairwiseDisjoint ab
def conflicts (ab:E->Finset V) (S:Finset E) (e:E):Finset E:=
 S.filter λ f=>f ≠ e/\¬Disjoint (ab e) (ab f)
def isolated (ab:E->Finset V) (S:Finset E):Finset E:=
 S.filter λ e=>∀f∈S,e ≠ f->Disjoint (ab e) (ab f)
def dD (ab:E->Finset V) (S:Finset E):Nat:=
 ∑ e∈S,(conflicts ab S e).card
theorem yJ (ab:E->Finset V) (S:Finset E):isolated ab S ⊆ S:=
 aaW _ _
theorem y6 (ab:E->Finset V) (S:Finset E):
  IsMatching ab (isolated ab S):=by
 intro e he f hf o;exact (Finset.mem_filter.mp he).2 f (yJ ab S hf) o
theorem qN (ab:E->Finset V) (S:Finset E)
  {e:E} (he:e∈S) (a6:e∉isolated ab S):(conflicts ab S e).Nonempty:=by
 have h:¬∀f∈S,e ≠ f->Disjoint (ab e) (ab f):=by
  intro h;exact a6 (Finset.mem_filter.mpr ⟨he,h⟩)
 push Not at h
 obtain ⟨f,hf,a6,o⟩:=h;exact ⟨f,Finset.mem_filter.mpr ⟨hf,a6.symm,o⟩⟩
theorem kG (ab:E->Finset V) (S:Finset E):
  (S\isolated ab S).card<=dD ab S:=by
 calc
  (S\isolated ab S).card=∑ _e∈S\isolated ab S,1:=by simp
  _<=∑ e∈S\isolated ab S,(conflicts ab S e).card:=by
   apply S6;intro e he;obtain ⟨t,o⟩:=Finset.mem_sdiff.mp he;exact Finset.card_pos.mpr (qN ab S t o)
  _<=∑ e∈S,(conflicts ab S e).card:=
   aa0 YS (λ _ _ _=>Nat.zero_le _)
  _=_:=rfl
omit [DecidableEq E] in
theorem NY {ab:E->Finset V} {S:Finset E}
  (hS:IsMatching ab S) {r:Nat} (hr:∀e∈S,(ab e).card=r):
  (S.biUnion ab).card=S.card*r:=by
 rw [Finset.card_biUnion hS]
 calc
  (∑ e∈S,(ab e).card)=∑ _e∈S,r:=UG rfl hr
  _=_:=by simp
theorem V5 (ab:E->Finset V) (S:Finset E):
  S.biUnion ab\(isolated ab S).biUnion ab ⊆ (S\isolated ab S).biUnion ab:=by
 intro v O;obtain ⟨J,t⟩:=Finset.mem_sdiff.mp O;obtain ⟨e,he,o⟩:=Finset.mem_biUnion.mp J
 have it:e∉isolated ab S:=by
  intro h;exact t (Finset.mem_biUnion.mpr ⟨e,h,o⟩)
 exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_sdiff.mpr ⟨he,it⟩,o⟩
theorem Mz {ab:E->Finset V} (S:Finset E) {r:Nat}
  (hr:∀e∈S,(ab e).card<=r):
  (S.biUnion ab\(isolated ab S).biUnion ab).card<=r*dD ab S:=by
 calc
  _<=((S\isolated ab S).biUnion ab).card:=K6 (V5 ab S)
  _<=∑ e∈S\isolated ab S,(ab e).card:=Zk
  _<=∑ _e∈S\isolated ab S,r:=
   S6 λ e he=>hr e (Finset.mem_sdiff.mp he).1
  _=r*(S\isolated ab S).card:=by simp [adf]
  _<=_:=Nat.mul_le_mul_left r (kG ab S)
section RandomSelection
variable [Fintype E]
def present (e:E) (b:E->Bool):Real:=if b e=true then 1 else 0
theorem kZ (e:E) (b:E->Bool):
  present e b=1 - Matching.avoid {e} b:=by
 rw [Matching.UC]
 cases h:b e<;>simp [present,h]
theorem zB (p:Real) {e f:E} (fR:e ≠ f):
  Matching.average p (λ b=>present e b*present f b)=p^2:=by
 have h:(λ b=>present e b*present f b)=λ b=>
   ((1 - Matching.avoid {e} b) - Matching.avoid {f} b)+
    Matching.avoid {e} b*Matching.avoid {f} b:=by
  funext b;rw [kZ,kZ];ring
 rw [h,Matching.Ni,Matching.rD,Matching.rD,
  Matching.average_const,Matching.m6,Matching.m6,
  Matching.Dk]
 simp [fR];ring
omit [Fintype E] in
theorem kR (ab:E->Finset V) (S:Finset E):
  (dD ab S:Real)=
   ∑ e∈S,∑ f∈S,if f ≠ e/\¬Disjoint (ab e) (ab f) then 1 else 0:=by
 simp [dD,conflicts]
end RandomSelection
end aR.Packing
noncomputable section
open scoped BigOperators
namespace aR.FiniteField
variable {K E ι:Type*} [Field K] [AddCommGroup E] [Module K E]
 [Fintype K] [Fintype E] [Fintype ι] [DecidableEq K] [DecidableEq E] [DecidableEq ι]
def cW (aB:ι->E→ₗ[K] K) (y:E):Finset (ι × K):=
 Finset.univ.image λ i=>(i,aB i y)
omit [Fintype K] [Fintype E] [DecidableEq E] in
@[simp] lemma f5 (aB:ι->E→ₗ[K] K) (y:E) (i:ι) (a:K):
  (i,a)∈cW aB y↔aB i y=a:=by
 simp [cW]
omit [Fintype K] [Fintype E] [DecidableEq E] in
lemma Ol (aB:ι->E→ₗ[K] K) (y:E):
  (cW aB y).card=y9 ι:=by
 rw [cW,Y9]
 ·
  exact Xm
 ·
  intro i j h;exact congrArg Prod.fst h
def i6 (aB:ι->E→ₗ[K] K) (C:ι->Finset K):Finset E:=
 Finset.univ.filter λ y=>∀i,aB i y∈C i
def je (C:ι->Finset K):Finset (ι × K):=
 Finset.univ.biUnion λ i=>(C i).image λ a=>(i,a)
omit [Field K] [Fintype K] in
@[simp] lemma Bv (C:ι->Finset K) (i:ι) (a:K):
  (i,a)∈je C↔a∈C i:=by simp [je]
omit [Fintype K] [DecidableEq E] in
lemma KQ {aB:ι->E→ₗ[K] K} {C:ι->Finset K}
  {y:E} (hy:y∈i6 aB C):cW aB y ⊆ je C:=by
 intro v o;rcases v with ⟨i,a⟩
 have h:=(Finset.mem_filter.mp hy).2 i
 rw [(f5 aB y i a).mp o] at h;exact (Bv C i a).mpr h
omit [Field K] [Fintype K] in
lemma zA (C:ι->Finset K):
  (je C).card=∑ i,(C i).card:=by
 rw [je,Finset.card_biUnion]
 ·
  apply UG rfl;intro i _
  exact Y9 _ (λ a b h=>(Prod.mk.inj h).2)
 ·
  intro i _ j _ t;apply Finset.disjoint_left.mpr;intro v o hw;obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp o;obtain ⟨b,_,h⟩:=Finset.mem_image.mp hw;exact t (congrArg Prod.fst h).symm
omit [Field K] in
lemma I8 (C:ι->Finset K):
  (je C).card<=y9 ι*y9 K:=by
 rw [zA]
 calc
  (∑ i,(C i).card)<=∑ _i:ι,y9 K:=
   S6 (λ i _=>Finset.card_le_univ _)
  _=_:=by simp
omit [Fintype K] [DecidableEq E] in
lemma L9 (aB:ι->E→ₗ[K] K) (C:ι->Finset K) (i:ι)
  {a:K} (ha:a∈C i):
  (i6 aB C).filter (λ y=>(i,a)∈cW aB y)=
   (fiber (aB i) a).filter (λ y=>∀j,j ≠ i->aB j y∈C j):=by
 ext y
 simp only [ZD,i6,Kq,true_and,
  f5,mem_fiber]
 constructor
 ·
  rintro ⟨h,o⟩
  exact ⟨o,λ j _=>h j⟩
 ·
  rintro ⟨o,h⟩
  refine ⟨λ j=>?_,o⟩
  by_cases hj:j=i
  ·
   subst j;simpa only [o] using ha
  ·
   exact h j hj
omit [DecidableEq E] in
lemma wO (aB:ι->E→ₗ[K] K)
  (a6:∀i,aB i ≠ 0)
  (bP:Pairwise (λ i j=>∀c:K,aB j ≠ c • aB i))
  (S:Finset E) (u v:ι × K) (huv:u ≠ v):
  ((S.filter (λ y=>u∈cW aB y/\v∈cW aB y)).card:Real)<=
   (y9 E:Real)/(y9 K:Real)^2:=by
 rcases u with ⟨i,a⟩;rcases v with ⟨j,b⟩
 by_cases aM:i=j
 ·
  subst j
  have he:S.filter (λ y=>(i,a)∈cW aB y/\(i,b)∈cW aB y)=∅:=by
   apply Finset.eq_empty_iff_forall_notMem.mpr;intro y O;obtain ⟨_,t,J⟩:=Finset.mem_filter.mp O
   have h:=((f5 aB y i a).mp t).symm.trans ((f5 aB y i b).mp J)
   exact huv (congrArg (Prod.mk i) h)
  rw [he,ZE,ZJ];positivity
 ·
  have hc:(S.filter (λ y=>(i,a)∈cW aB y/\
    (j,b)∈cW aB y)).card<=
    y9 {y:E//aB i y=a/\aB j y=b}:=by
   rw [abQ];apply K6;intro y O;obtain ⟨_,t,J⟩:=Finset.mem_filter.mp O
   exact Finset.mem_filter.mpr ⟨Kq _,
    (f5 aB y i a).mp t,(f5 aB y j b).mp J⟩
  have he:=lQ (a6 i) (bP aM) a b
  have hq:(0:Real)< y9 K:=by exact_mod_cast YH (α:=K)
  apply (le_div_iff₀ (sq_pos_of_pos hq)).mpr
  have o:(y9 E:Real)=(y9 K:Real)^2*
    (y9 {y:E//aB i y=a/\aB j y=b}:Real):=by exact_mod_cast he
  have aa:((S.filter (λ y=>(i,a)∈cW aB y/\
    (j,b)∈cW aB y)).card:Real)<=
    (y9 {y:E//aB i y=a/\aB j y=b}:Real):=by exact_mod_cast hc
  nlinarith only [o,mul_le_mul_of_nonneg_right aa (sq_nonneg (y9 K:Real))]
omit [DecidableEq E] in
lemma K3 {f g:E→ₗ[K] K} (hf:f ≠ 0)
  (bQ:∀c:K,g ≠ c • f):(y9 K)^2<=y9 E:=by
 obtain ⟨x,J⟩:=Jq hf bQ (0,0)
 have t:f x=0/\g x=0:=by
  simpa only [LinearMap.prod_apply,Function.prod_apply,Prod.mk.injEq] using J
 let _:Nonempty {y:E//f y=0/\g y=0}:=⟨⟨x,t⟩⟩
 have o:=YH (α:={y:E//f y=0/\g y=0})
 rw [lQ hf bQ 0 0];exact Nat.le_mul_of_pos_right _ o
end aR.FiniteField
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {q:Nat} [Fact q.Prime] {E:Type*} [AddCommGroup E]
 [Module (ZMod q) E] [Fintype E] [DecidableEq E]
 {ι:Type*} [Fintype ι] [LinearOrder ι] (L:ι->Nat) [NeZero (period L)]
def f6 (R K:Nat) (f:ι->E→ₗ[ZMod q] ZMod q)
  (i:ι) (a:ZMod q) (ω:Fin K->aY L):Real:=
 aD.mean (λ x:{y:E//f i y=a}=>
  ∏ j:{j:ι//j ≠ i},aZ L R K j.val (f j.val x.val) ω)
def c8 (R K:Nat) (f:ι->E→ₗ[ZMod q] ZMod q)
  (t:Real) (ω:Fin K->aY L):Finset (ι × ZMod q):=by
 classical
 exact (FiniteField.je (λ i=>cV L R K i ω)).filter
  (λ v=>t<= |f6 L R K f v.1 v.2 ω -
   (1/(2*(period L:Real)))^(y9 ι - 1)|)
omit [DecidableEq E] [NeZero (period L)] in
@[simp] lemma jt (R K:Nat) (f:ι->E→ₗ[ZMod q] ZMod q)
  (t:Real) (ω:Fin K->aY L) (i:ι) (a:ZMod q):
  (i,a)∈c8 L R K f t ω↔aZ L R K i a ω=1/\
   t<= |f6 L R K f i a ω -
    (1/(2*(period L:Real)))^(y9 ι - 1)| :=by
 simp [c8,FiniteField.je,cV]
end aR.Slots
end
noncomputable section
open scoped BigOperators
namespace aR.bY
variable {V E:Type*} [DecidableEq V] [DecidableEq E]
def incident (ab:E->Finset V) (S:Finset E) (v:V):Finset E:=
 S.filter λ e=>v∈ab e
def aO (ab:E->Finset V) (S:Finset E) (v:V) (e:E):
  Finset E:=(ab e).biUnion (incident ab S)\incident ab S v
def d5 (S:Finset E) (b:E->Bool):Finset E:=
 S.filter λ e=>b e=true
def survivors (ab:E->Finset V) (W:Finset V) (S:Finset E) (b:E->Bool):
  Finset V:=W\(d5 S b).biUnion ab
def aV (ab:E->Finset V) (S:Finset E) (W:Finset V):Finset E:=
 S.filter λ e=>ab e ⊆ W
def jZ [Fintype E] (ab:E->Finset V) (S:Finset E) (v:V) (b:E->Bool):Real:=
 ∑ e∈incident ab S v,Matching.avoid (aO ab S v e) b
def iF (ab:E->Finset V) (S:Finset E) (v:V) (p:Real):Real:=
 ∑ e∈incident ab S v,(1 - p)^(aO ab S v e).card
omit [DecidableEq E] in
lemma gQ (ab:E->Finset V) (S:Finset E) (v:V) (e:E):
  e∈incident ab S v↔e∈S/\v∈ab e:=ZD
omit [DecidableEq E] in
lemma mD (ab:E->Finset V) (S:Finset E) (v:V):
  incident ab S v ⊆ S:=aaW _ _
omit [DecidableEq E] in
lemma Ec (ab:E->Finset V) {S S':Finset E} (h:S' ⊆ S) (v:V):
  incident ab S' v ⊆ incident ab S v:=Finset.filter_subset_filter _ h
lemma zH (ab:E->Finset V) (S:Finset E) (v:V) (e:E):
  aO ab S v e ⊆ S:=by
 intro g o;obtain ⟨u,_,t⟩:=Finset.mem_biUnion.mp (Finset.mem_sdiff.mp o).1;exact mD ab S u t
lemma rH (ab:E->Finset V) (S:Finset E)
  (v:V) (e:E) {g:E} (hg:g∈aO ab S v e):
  g∉incident ab S v:=(Finset.mem_sdiff.mp hg).2
lemma xP {ab:E->Finset V} {S:Finset E}
  {v:V} {e:E} {r:Nat} {D:Real} (hr:(ab e).card<=r)
  (hD:∀u∈ab e,((incident ab S u).card:Real)<=D) (bb:0<=D):
  ((aO ab S v e).card:Real)<=r*D:=by
 have o:(aO ab S v e).card<=
   ∑ u∈ab e,(incident ab S u).card:=
  (K6 YS).trans Zk
 calc
  _<=∑ u∈ab e,((incident ab S u).card:Real):=by exact_mod_cast o
  _<=∑ _u∈ab e,D:=S6 hD
  _=(ab e).card*D:=by simp
  _<=_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hr) bb
lemma Gv (ab:E->Finset V) (S:Finset E) (v:V) (g:E):
  (incident ab S v).filter (λ e=>g∈aO ab S v e)⊆
   (ab g).biUnion (λ u=>incident ab S v∩incident ab S u):=by
 intro e he;obtain ⟨O,J⟩:=Finset.mem_filter.mp he;obtain ⟨u,eg,t⟩:=Finset.mem_biUnion.mp (Finset.mem_sdiff.mp J).1
 have o:=(gQ ab S u g).mp t
 exact Finset.mem_biUnion.mpr ⟨u,o.2,
  Finset.mem_inter.mpr ⟨O,(gQ ab S u e).mpr
   ⟨mD ab S v O,eg⟩⟩⟩
lemma Ek {ab:E->Finset V} {S:Finset E}
  {v:V} {g:E} {r:Nat} {Λ:Real} (bd:0<=Λ)
  (hr:∀e∈S,(ab e).card<=r)
  (ap:∀u,v ≠ u->((incident ab S v∩incident ab S u).card:Real)<=Λ):
  (((incident ab S v).filter
   (λ e=>g∈aO ab S v e)).card:Real)<=r*Λ:=by
 by_cases J:g∈incident ab S v
 ·
  have he:(incident ab S v).filter
    (λ e=>g∈aO ab S v e)=∅:=by
   apply Finset.eq_empty_iff_forall_notMem.mpr;intro e he;exact rH ab S v e (Finset.mem_filter.mp he).2 J
  rw [he,ZE,ZJ];positivity
 by_cases o:g∈S
 ·
  have t:v∉ab g:=by
   intro t;exact J ((gQ ab S v g).mpr ⟨o,t⟩)
  have hc:(((incident ab S v).filter
    (λ e=>g∈aO ab S v e)).card:Real)<=
    ∑ u∈ab g,((incident ab S v∩incident ab S u).card:Real):=by
   exact_mod_cast (K6 (Gv ab S v g)).trans
    Zk
  calc
   _<=∑ u∈ab g,((incident ab S v∩incident ab S u).card:Real):=hc
   _<=∑ _u∈ab g,Λ:=by
    apply S6;intro u O
    exact ap u (λ h=>t (h.symm ▸ O))
   _=(ab g).card*Λ:=by simp
   _<=_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hr g o) bd
 ·
  have he:(incident ab S v).filter
    (λ e=>g∈aO ab S v e)=∅:=by
   apply Finset.eq_empty_iff_forall_notMem.mpr;intro e he;exact o (zH ab S v e (Finset.mem_filter.mp he).2)
  rw [he,ZE,ZJ];positivity
omit [DecidableEq E] in
lemma v7 (ab:E->Finset V) (W:Finset V) (S:Finset E)
  (b:E->Bool) (v:V):
  v∈survivors ab W S b↔v∈W/\∀e∈incident ab S v,b e=false:=by
 constructor
 ·
  intro O;obtain ⟨J,eP⟩:=Finset.mem_sdiff.mp O;refine ⟨J,?_⟩;intro e he;obtain ⟨fx,t⟩:=(gQ ab S v e).mp he;cases h:b e
  ·
   rfl
  ·
   exact aaz (eP (Finset.mem_biUnion.mpr
    ⟨e,Finset.mem_filter.mpr ⟨fx,h⟩,t⟩))
 ·
  rintro ⟨J,O⟩;apply Finset.mem_sdiff.mpr;refine ⟨J,?_⟩;intro h;obtain ⟨e,he,t⟩:=Finset.mem_biUnion.mp h;obtain ⟨fx,o⟩:=Finset.mem_filter.mp he
  have fR:=O e ((gQ ab S v e).mpr ⟨fx,t⟩)
  simp only [o,Bool.true_eq_false] at fR
lemma QX {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {b:E->Bool} {v:V} {e:E} (hv:v∈survivors ab W S b)
  (heW:ab e ⊆ W):
  ab e ⊆ survivors ab W S b↔
   ∀g∈aO ab S v e,b g=false:=by
 constructor
 ·
  intro he g O;obtain ⟨u,t,o⟩:=Finset.mem_biUnion.mp (Finset.mem_sdiff.mp O).1;exact ((v7 ab W S b u).mp (he t)).2 g o
 ·
  intro he u t;apply (v7 ab W S b u).mpr;refine ⟨heW t,?_⟩;intro g o
  by_cases J:g∈incident ab S v
  ·
   exact ((v7 ab W S b v).mp hv).2 g J
  ·
   exact he g (Finset.mem_sdiff.mpr
    ⟨Finset.mem_biUnion.mpr ⟨u,t,o⟩,J⟩)
lemma OV [Fintype E] {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {b:E->Bool} {v:V} (ah:∀e∈S,ab e ⊆ W)
  (hv:v∈survivors ab W S b):
  ((incident ab (aV ab S (survivors ab W S b)) v).card:Real)=
   jZ ab S v b:=by
 have o:incident ab (aV ab S (survivors ab W S b)) v=
   (incident ab S v).filter (λ e=>ab e ⊆ survivors ab W S b):=by
  ext e;simp only [incident,aV,ZD];tauto
 rw [o]
 calc
  _=∑ e∈incident ab S v,
    if ab e ⊆ survivors ab W S b then (1:Real) else 0:=by simp
  _=jZ ab S v b:=by
   apply UG rfl;intro e he
   simp only [QX hv (ah e (mD ab S v he)),
    Matching.avoid]
section Averages
variable [Fintype E]
omit [Fintype E] in
lemma Dq {ab:E->Finset V} {S:Finset E}
  {v:V} {r:Nat} {Λ:Real} (bd:0<=Λ)
  (hr:∀e∈S,(ab e).card<=r)
  (ap:∀u,v ≠ u->((incident ab S v∩incident ab S u).card:Real)<=Λ)
  (g:E):
  (Matching.multiplicity
   (λ e:incident ab S v=>aO ab S v e) g:Real)<=r*Λ:=by
 rw [Matching.gY]
 have o:(∑ e:incident ab S v,
   if g∈aO ab S v e then (1:Real) else 0)=
   ∑ e∈incident ab S v,
    if g∈aO ab S v e then (1:Real) else 0:=
  Zm (incident ab S v)
   (λ e:E=>if g∈aO ab S v e then (1:Real) else 0)
 rw [o]
 have he:(∑ e∈incident ab S v,
   if g∈aO ab S v e then (1:Real) else 0)=
   (((incident ab S v).filter
    (λ e=>g∈aO ab S v e)).card:Real):=by simp
 rw [he];exact Ek bd hr ap
theorem Lj {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {v:V} {r:Nat} {D Λ p:Real}
  (ah:∀e∈S,ab e ⊆ W) (hv:v∈W)
  (hr:∀e∈S,(ab e).card<=r) (bb:0<=D) (bd:0<=Λ)
  (hD:∀u∈W,((incident ab S u).card:Real)<=D)
  (ap:∀u,v ≠ u->((incident ab S v∩incident ab S u).card:Real)<=Λ)
  (hp:0<=p) (ax:p<=1):
  Matching.average p (λ b=>(jZ ab S v b - iF ab S v p)^2)<=
   p*(r:Real)^2*Λ*D^2:=by
 have h:=Matching.jA hp ax
  (λ e:incident ab S v=>aO ab S v e)
  (by positivity:0<=(r:Real)*Λ)
  (Dq bd hr ap)
  (λ e=>xP (v:=v)
   (hr e (mD ab S v e.property))
   (λ u J=>hD u (ah e (mD ab S v e.property) J)) bb)
 have o (b:E->Bool):(∑ e:incident ab S v,
   Matching.avoid (aO ab S v e) b)=jZ ab S v b:=
  Zm (incident ab S v)
   (λ e:E=>Matching.avoid (aO ab S v e) b)
 have t:(∑ e:incident ab S v,
   (1 - p)^(aO ab S v e).card)=iF ab S v p:=
  Zm (incident ab S v)
   (λ e:E=>(1 - p)^(aO ab S v e).card)
 simp only [o,t,abH] at h;refine h.trans ?_
 have O:=mul_le_mul_of_nonneg_left (hD v hv)
  (by positivity:0<=p*((r:Real)*Λ)*((r:Real)*D))
 convert O using 1<;>ring
end Averages
end aR.bY
end
noncomputable section
open scoped BigOperators
namespace aR.bY
variable {V E:Type*} [DecidableEq V] [DecidableEq E]
omit [DecidableEq E] in
lemma kC (ab:E->Finset V) (S:Finset E) (W:Finset V):
  aV ab S W ⊆ S:=aaW _ _
omit [DecidableEq E] in
lemma kD (ab:E->Finset V) (S:Finset E) (W:Finset V)
  {e:E} (he:e∈aV ab S W):ab e ⊆ W:=
 (Finset.mem_filter.mp he).2
omit [DecidableEq E] in
lemma e6 (ab:E->Finset V) (S:Finset E) (W:Finset V) (v:V):
  incident ab (aV ab S W) v ⊆ incident ab S v:=
 Ec ab (kC ab S W) v
lemma LD {ab:E->Finset V} {S:Finset E} {W W':Finset V}
  (ah:∀e∈S,ab e ⊆ W) (v:V):
  incident ab S v\incident ab (aV ab S W') v ⊆
   (W\W').biUnion (λ u=>incident ab S v∩incident ab S u):=by
 intro e he;obtain ⟨iI,o⟩:=Finset.mem_sdiff.mp he;obtain ⟨O,J⟩:=(gQ ab S v e).mp iI
 have hn:¬ab e ⊆ W':=by
  intro h
  exact o ((gQ ab (aV ab S W') v e).mpr
   ⟨Finset.mem_filter.mpr ⟨O,h⟩,J⟩)
 obtain ⟨u,eg,t⟩:=Finset.not_subset.mp hn
 exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_sdiff.mpr ⟨ah e O eg,t⟩,
  Finset.mem_inter.mpr ⟨iI,(gQ ab S u e).mpr ⟨O,eg⟩⟩⟩
theorem w6 {ab:E->Finset V} {S:Finset E} {W W':Finset V}
  {v:V} {Λ:Real} (ah:∀e∈S,ab e ⊆ W) (hv:v∈W')
  (ap:∀u,v ≠ u->((incident ab S v∩incident ab S u).card:Real)<=Λ):
  ((incident ab S v).card:Real) - (W\W').card*Λ<=
   (incident ab (aV ab S W') v).card:=by
 have o:((incident ab S v\incident ab (aV ab S W') v).card:Real)<=
   (W\W').card*Λ:=by
  calc
   _<=∑ u∈W\W',((incident ab S v∩incident ab S u).card:Real):=by
    exact_mod_cast (K6 (LD ah v)).trans
     Zk
   _<=∑ _u∈W\W',Λ:=by
    apply S6;intro u t
    exact ap u (λ h=>(Finset.mem_sdiff.mp t).2 (h ▸ hv))
   _=_:=by simp
 have J:((incident ab S v\incident ab (aV ab S W') v).card:Real)+
   (incident ab (aV ab S W') v).card=(incident ab S v).card:=by
  exact_mod_cast acA (e6 ab S W' v)
 linarith
lemma Aw {I A:Type*} [DecidableEq I] [DecidableEq A]
  (s:Finset I) (f:I->Finset A) {Λ:Real} (bd:0<=Λ)
  (eI:∀i∈s,∀j∈s,i ≠ j->((f i∩f j).card:Real)<=Λ):
  (∑ i∈s,((f i).card:Real))<=(s.biUnion f).card+(s.card:Real)^2*Λ:=by
 induction s using ac3 with
 | empty=>simp
 | @insert i s hi ih=>
  have dt:∀a∈s,∀b∈s,a ≠ b->((f a∩f b).card:Real)<=Λ:=
   λ a O b hb J=>eI a (abW O)
    b (abW hb) J
  have hold:=ih dt
  have o:((f i∩s.biUnion f).card:Real)<=s.card*Λ:=by
   rw [Finset.inter_biUnion]
   calc
    _<=∑ j∈s,((f i∩f j).card:Real):=by
     exact_mod_cast (Zk (s:=s) (t:=λ j=>f i∩f j))
    _<=∑ _j∈s,Λ:=by
     apply S6;intro j hj
     exact eI i (Finset.mem_insert_self _ _) j (abW hj)
      (λ h=>hi (h ▸ hj))
    _=_:=by simp
  have a5:((f i∪s.biUnion f).card:Real)+(f i∩s.biUnion f).card=
    (f i).card+(s.biUnion f).card:=by
   exact_mod_cast adn (f i) (s.biUnion f)
  rw [aaS hi,Finset.biUnion_insert,Finset.card_insert_of_notMem hi,
   abA,Nat.cast_one]
  nlinarith [mul_nonneg (VO (α:=Real) s.card) bd]
lemma o8 (ab:E->Finset V) (S:Finset E)
  (v:V) (e:E):
  aO ab S v e=
   ((ab e).erase v).biUnion (λ u=>incident ab S u\incident ab S v):=by
 ext g;constructor
 ·
  intro t;obtain ⟨o,J⟩:=Finset.mem_sdiff.mp t;obtain ⟨u,eg,o⟩:=Finset.mem_biUnion.mp o
  have huv:u ≠ v:=by
   intro h;exact J (h ▸ o)
  exact Finset.mem_biUnion.mpr
   ⟨u,Finset.mem_erase.mpr ⟨huv,eg⟩,Finset.mem_sdiff.mpr ⟨o,J⟩⟩
 ·
  intro t;obtain ⟨u,O,o⟩:=Finset.mem_biUnion.mp t
  exact Finset.mem_sdiff.mpr
   ⟨Finset.mem_biUnion.mpr ⟨u,(Finset.mem_erase.mp O).2,(Finset.mem_sdiff.mp o).1⟩,
    (Finset.mem_sdiff.mp o).2⟩
theorem rS {ab:E->Finset V} {S:Finset E}
  {v:V} {e:E} {D δ Λ:Real} (bd:0<=Λ)
  (as:∀u∈(ab e).erase v,
   (1 - δ)*D<=((incident ab S u).card:Real)/\
    ((incident ab S u).card:Real)<=(1+δ)*D)
  (ap:∀u∈ab e,∀z∈ab e,u ≠ z->
   ((incident ab S u∩incident ab S z).card:Real)<=Λ)
  (hv:v∈ab e):
  (((ab e).erase v).card:Real)*((1 - δ)*D) -
    ((((ab e).erase v).card:Real)^2+((ab e).erase v).card)*Λ<=
   (aO ab S v e).card/\
  ((aO ab S v e).card:Real)<=
   ((ab e).erase v).card*((1+δ)*D):=by
 let I:=(ab e).erase v
 let B:=λ u=>incident ab S u\incident ab S v
 have bq:aO ab S v e=I.biUnion B:=
  o8 ab S v e
 have dt:∀u∈I,∀z∈I,u ≠ z->((B u∩B z).card:Real)<=Λ:=by
  intro u O z hz ac
  have aq:B u∩B z ⊆ incident ab S u∩incident ab S z:=
   aa3 YS YS
  have hc:((B u∩B z).card:Real)<=(incident ab S u∩incident ab S z).card:=by
   exact_mod_cast K6 aq
  exact hc.trans (ap u (Finset.mem_erase.mp O).2 z (Finset.mem_erase.mp hz).2 ac)
 have J:=Aw I B bd dt
 have o:(I.card:Real)*((1 - δ)*D)<=
   (∑ u∈I,((B u).card:Real))+I.card*Λ:=by
  calc
   _=∑ _u∈I,(1 - δ)*D:=by simp
   _<=∑ u∈I,(((B u).card:Real)+Λ):=by
    apply S6;intro u O
    have hc:((B u).card:Real)+(incident ab S u∩incident ab S v).card=
      (incident ab S u).card:=by
     exact_mod_cast Finset.card_sdiff_add_card_inter (incident ab S u) (incident ab S v)
    have hi:=ap u (Finset.mem_erase.mp O).2 v hv (Finset.mem_erase.mp O).1
    linarith [(as u O).1]
   _=_:=by simp [XL]
 have cK:((I.biUnion B).card:Real)<=I.card*((1+δ)*D):=by
  calc
   _<=∑ u∈I,((B u).card:Real):=by exact_mod_cast (Zk (s:=I) (t:=B))
   _<=∑ _u∈I,(1+δ)*D:=by
    apply S6;intro u O
    have hc:((B u).card:Real)<=(incident ab S u).card:=by
     exact_mod_cast K6 (YS:B u ⊆ incident ab S u)
    exact hc.trans (as u O).2
   _=_:=by simp
 rw [bq]
 exact ⟨by dsimp [I] at J o ⊢; nlinarith,cK⟩
end aR.bY
end
noncomputable section
open scoped BigOperators
namespace aR.bY
variable {V E:Type*} [DecidableEq V] [DecidableEq E]
omit [DecidableEq E] in
lemma Gk {ab:E->Finset V} {W:Finset V} {S:Finset E}
  (ah:∀e∈S,ab e ⊆ W) (f:V->Real):
  (∑ e∈S,∑ v∈ab e,f v)=
   ∑ v∈W,((incident ab S v).card:Real)*f v:=by
 have he (e:E) (fx:e∈S):
   (∑ v∈ab e,f v)=∑ v∈W,if v∈ab e then f v else 0:=by
  rw [<-ach]
  have hf:W.filter (λ v=>v∈ab e)=ab e:=by
   ext v;simp only [ZD]
   exact ⟨λ h=>h.2,λ h=>⟨ah e fx h,h⟩⟩
  rw [hf]
 calc
  _=∑ e∈S,∑ v∈W,if v∈ab e then f v else 0:=UG rfl he
  _=∑ v∈W,∑ e∈S,if v∈ab e then f v else 0:=aai
  _=_:=by
   apply UG rfl;intro v _;rw [<-ach];simp [incident]
lemma tD (ab:E->Finset V) (S:Finset E) (e:E):
  (Packing.conflicts ab S e).card<=∑ v∈ab e,(incident ab S v).card:=by
 have hs:Packing.conflicts ab S e ⊆ (ab e).biUnion (incident ab S):=by
  intro g O;obtain ⟨J,_,bG⟩:=Finset.mem_filter.mp O;obtain ⟨v,t,o⟩:=Finset.not_disjoint_iff.mp bG;exact Finset.mem_biUnion.mpr ⟨v,t,(gQ ab S v g).mpr ⟨J,o⟩⟩
 exact (K6 hs).trans Zk
theorem tJ {ab:E->Finset V} {W:Finset V} {S:Finset E}
  (ah:∀e∈S,ab e ⊆ W):
  (Packing.dD ab S:Real)<=
   ∑ v∈W,((incident ab S v).card:Real)^2:=by
 have o:(Packing.dD ab S:Real)=
   ∑ e∈S,((Packing.conflicts ab S e).card:Real):=by
  simp only [Packing.dD,adh]
 rw [o]
 calc
  _<=∑ e∈S,∑ v∈ab e,((incident ab S v).card:Real):=by
   apply S6;intro e _;exact_mod_cast tD ab S e
  _=_:=by rw [Gk ah]; simp only [pow_two]
theorem Sd {ab:E->Finset V} {W:Finset V} {S:Finset E} {D:Real}
  (ah:∀e∈S,ab e ⊆ W)
  (hD:∀v∈W,((incident ab S v).card:Real)<=D):
  (Packing.dD ab S:Real)<=W.card*D^2:=by
 refine (tJ ah).trans ?_
 calc
  _<=∑ _v∈W,D^2:=by
   apply S6;intro v o;exact pow_le_pow_left₀ (VO _) (hD v o) 2
  _=_:=by simp
section Random
variable [Fintype E]
lemma qZ {K:Type*} [DecidableEq K] (p:Real) (s:Finset K)
  (F:K->(E->Bool)->Real):
  Matching.average p (λ b=>∑ i∈s,F i b)=∑ i∈s,Matching.average p (F i):=by
 induction s using ac3 with
 | empty=>simp [Matching.average_const]
 | @insert i s hi ih=>
  simp only [aaS hi,Matching.Ni,ih]
lemma tL (ab:E->Finset V) (W:Finset V) (S:Finset E)
  (b:E->Bool):
  ((survivors ab W S b).card:Real)=
   ∑ v∈W,Matching.avoid (incident ab S v) b:=by
 have o:survivors ab W S b=W.filter
   (λ v=>∀e∈incident ab S v,b e=false):=by
  ext v;simp only [v7,ZD]
 rw [o];simp [Matching.avoid]
def iE (ab:E->Finset V) (W:Finset V) (S:Finset E) (p:Real):Real:=
 ∑ v∈W,(1 - p)^(incident ab S v).card
omit [Fintype E] in
lemma CX {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {r:Nat} (hr:∀e∈S,(ab e).card<=r) (g:E):
  (Matching.multiplicity (λ v:W=>incident ab S v) g:Real)<=r:=by
 rw [Matching.gY]
 have J:(∑ v:W,if g∈incident ab S v then (1:Real) else 0)=
   ∑ v∈W,if g∈incident ab S v then (1:Real) else 0:=
  Zm W (λ v:V=>if g∈incident ab S v then (1:Real) else 0)
 rw [J]
 by_cases o:g∈S
 ·
  simp only [gQ,o,true_and]
  have t:(∑ v∈W,if v∈ab g then (1:Real) else 0)=
    ((W.filter λ v=>v∈ab g).card:Real):=by
   rw [<-ach];simp only [Xg,nsmul_eq_mul,mul_one]
  rw [t]
  have aq:W.filter (λ v=>v∈ab g)⊆ ab g:=by
   intro v O;exact (Finset.mem_filter.mp O).2
  exact_mod_cast (K6 aq).trans (hr g o)
 ·
  simp only [gQ,o,false_and,ite_false,aaM];positivity
theorem JK {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {r:Nat} {D p:Real} (hr:∀e∈S,(ab e).card<=r)
  (hD:∀v∈W,((incident ab S v).card:Real)<=D)
  (hp:0<=p) (ax:p<=1):
  Matching.average p (λ b=>
   (((survivors ab W S b).card:Real) - iE ab W S p)^2)<=
    p*r*W.card*D:=by
 have h:=Matching.jA hp ax
  (λ v:W=>incident ab S v) (VO r)
  (CX hr) (λ v=>hD v v.property)
 have o (b:E->Bool):(∑ v:W,Matching.avoid (incident ab S v) b)=
   ((survivors ab W S b).card:Real):=
  (Zm W (λ v:V=>Matching.avoid (incident ab S v) b)).trans
   (tL ab W S b).symm
 have hm:(∑ v:W,(1 - p)^(incident ab S v).card)=iE ab W S p:=
  Zm W (λ v:V=>(1 - p)^(incident ab S v).card)
 simpa only [o,hm,abH] using h
omit [Fintype E] in
lemma pW (ab:E->Finset V) (S:Finset E) (b:E->Bool):
  (Packing.dD ab (d5 S b):Real)=
   ∑ e∈S,∑ f∈S,
    if f ≠ e/\¬Disjoint (ab e) (ab f) then
     Packing.present e b*Packing.present f b else 0:=by
 rw [Packing.kR];simp only [d5,ach];apply UG rfl;intro e _
 by_cases he:b e=true
 ·
  simp only [he,ite_true];apply UG rfl;intro f _
  by_cases hf:b f=true<;>
   by_cases o:f ≠ e/\¬Disjoint (ab e) (ab f)<;>
    simp [Packing.present,he,hf,o]
 ·
  simp [Packing.present,he]
theorem pG (ab:E->Finset V) (S:Finset E) (p:Real):
  Matching.average p (λ b=>(Packing.dD ab (d5 S b):Real))=
   p^2*(Packing.dD ab S:Real):=by
 conv_lhs=>
  arg 2
  ext b;rw [pW]
 rw [Packing.kR];simp only [qZ,Nk];apply UG rfl;intro e _;apply UG rfl;intro f _
 by_cases h:f ≠ e/\¬Disjoint (ab e) (ab f)
 ·
  simpa [h.1,h.2] using Packing.zB p h.1.symm
 ·
  simp only [h,ite_false,Matching.average_const,mul_zero]
theorem average_wasted_card_le {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {r:Nat} {D p:Real} (ah:∀e∈S,ab e ⊆ W)
  (hr:∀e∈S,(ab e).card<=r)
  (hD:∀v∈W,((incident ab S v).card:Real)<=D)
  (hp:0<=p) (ax:p<=1):
  Matching.average p (λ b=>
   (((d5 S b).biUnion ab\
    (Packing.isolated ab (d5 S b)).biUnion ab).card:Real))<=
   r*p^2*W.card*D^2:=by
 calc
  _<=Matching.average p (λ b=>
    (r:Real)*(Packing.dD ab (d5 S b):Real)):=by
   apply Matching.kV hp ax;intro b
   exact_mod_cast Packing.Mz (d5 S b)
    (λ e he=>hr e (Finset.mem_filter.mp he).1)
  _=(r:Real)*p^2*(Packing.dD ab S:Real):=by
   rw [Matching.jR,pG];ring
  _<=_:=by
   have h:=mul_le_mul_of_nonneg_left (Sd ah hD)
    (by positivity:0<=(r:Real)*p^2)
   simpa only [mul_assoc] using h
end Random
end aR.bY
end
noncomputable section
open scoped BigOperators
namespace aR.bY
lemma yI {p:Real} (hp:0<=p) (ax:p<=1) (n:Nat):
  0<=1 - (1 - p)^n/\1 - (1 - p)^n<=p*n:=by
 refine ⟨sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)),?_⟩
 have h:=one_add_mul_le_pow (by linarith:(-2:Real)<= -p) n
 have he:(1+ -p:Real)=1 - p:=by ring
 rw [he] at h;linarith
lemma JR {p:Real} (hp:0<=p) (ax:p<=1) (a b:Nat):
  |(1 - p)^a - (1 - p)^b| <=p* |(a:Real) - b| :=by
 have t (a b:Nat) (aj:a<=b):
   |(1 - p)^a - (1 - p)^b| <=p* |(a:Real) - b| :=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le aj
  have o:=yI hp ax d
  have he:(1 - p)^a - (1 - p)^(a+d)=
    (1 - p)^a*(1 - (1 - p)^d):=by rw [pow_add]; ring
  rw [he,abs_mul,abs_of_nonneg (pow_nonneg (by linarith:0<=1 - p) a),
   abs_of_nonneg o.1]
  calc
   _<=1 - (1 - p)^d:=mul_le_of_le_one_left o.1
    (pow_le_one₀ (by linarith) (by linarith))
   _<=p*d:=o.2
   _=_:=by
    rw [abA,show (a:Real) - ((a:Real)+d)= -(d:Real) by ring,
     abs_neg,abs_of_nonneg (VO d)]
 rcases le_total a b with aj | fN
 ·
  exact t a b aj
 ·
  simpa only [abs_sub_comm] using t b a fN
lemma zO {p:Real} (hp:0<=p) (ax:p<=1) (n:Nat):
  (1 - p)^n<=1 - n*p+((n:Real)*p)^2/2:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  have h:=mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ax)
  rw [pow_succ];push_cast;nlinarith [mul_nonneg (sq_nonneg ((n:Real)*p)) hp,sq_nonneg p]
variable {V E:Type*} [DecidableEq V] [DecidableEq E]
theorem uZ {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {v:V} {e:E} {r:Nat} {D δ Λ:Real}
  (ah:∀f∈S,ab f ⊆ W) (bx:1<=r)
  (hr:∀f∈S,(ab f).card=r) (bb:0<=D) (aw:0<=δ) (bd:0<=Λ)
  (as:∀u∈W,(1 - δ)*D<=((incident ab S u).card:Real)/\
   ((incident ab S u).card:Real)<=(1+δ)*D)
  (ap:∀u∈W,∀z∈W,u ≠ z->
   ((incident ab S u∩incident ab S z).card:Real)<=Λ)
  (he:e∈incident ab S v):
  |((aO ab S v e).card:Real) -
   aad (((r - 1:Nat):Real)*D)| <=r*δ*D+2*(r:Real)^2*Λ+1:=by
 obtain ⟨t,o⟩:=(gQ ab S v e).mp he
 let m:Real:=((ab e).erase v).card
 have hm:m=((r - 1:Nat):Real):=by
  simp only [m,Finset.card_erase_of_mem o,hr e t]
 have fj:0<=m:=VO _
 have iK:m<=(r:Real):=by rw [hm]; exact_mod_cast Nat.sub_le r 1
 have ge:(1:Real)<=r:=by exact_mod_cast bx
 have hb:=rS bd
  (λ u J=>as u (ah e t (Finset.mem_erase.mp J).2))
  (λ u J z hz O=>ap u (ah e t J) z (ah e t hz) O) o
 have bt: |((aO ab S v e).card:Real) - m*D| <=
   m*δ*D+(m^2+m)*Λ:=by
  apply abs_le.mpr
  have hz:0<=(m^2+m)*Λ:=mul_nonneg (by positivity) bd
  change m*((1 - δ)*D) - (m^2+m)*Λ<=
    (aO ab S v e).card/\
   ((aO ab S v e).card:Real)<=m*((1+δ)*D) at hb
  constructor<;>nlinarith [hb.1,hb.2]
 have b4:m*δ*D+(m^2+m)*Λ<=
   (r:Real)*δ*D+2*(r:Real)^2*Λ:=by
  apply add_le_add
  ·
   exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right iK aw) bb
  ·
   apply mul_le_mul_of_nonneg_right _ bd
   have ae:=pow_le_pow_left₀ fj iK 2
   nlinarith [mul_nonneg (VO (α:=Real) r) (sub_nonneg.mpr ge)]
 have dF:=Nat.abs_sub_floor_le (mul_nonneg (VO (r - 1)) bb)
 calc
  _<= |((aO ab S v e).card:Real) - m*D| +
    |m*D - aad (((r - 1:Nat):Real)*D)| :=abs_sub_le _ _ _
  _<=(r:Real)*δ*D+2*(r:Real)^2*Λ+1:= add_le_add (bt.trans b4) (by simpa only [hm] using dF)
def Jk (r:Nat) (D p:Real):Real:=
 D*(1 - p)^aad (((r - 1:Nat):Real)*D)
lemma Qu {r:Nat} {D p:Real} (hD:0<=D)
  (hp:0<=p) (ax:p<=1) (an:p*r*D<=1/2):
  D/2<=Jk r D p/\Jk r D p<=D:=by
 let a:=aad (((r - 1:Nat):Real)*D)
 have t:(a:Real)<=(r:Real)*D:=
  (Nat.floor_le (by positivity)).trans
   (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le r 1) hD)
 have J:=mul_le_mul_of_nonneg_left t hp
 have hq:=yI hp ax a
 have o:(1/2:Real)<=(1 - p)^a:=by nlinarith
 constructor
 ·
  have h:=mul_le_mul_of_nonneg_left o hD
  change D/2<=D*(1 - p)^a;linarith
 ·
  exact mul_le_of_le_one_right hD (pow_le_one₀ (by linarith) (by linarith))
section Random
variable [Fintype E]
omit [Fintype E] in
lemma Lk {ab:E->Finset V} {S:Finset E} {v:V}
  {D δ κ p:Real} {a:Nat} (hp:0<=p) (ax:p<=1) (hκ:0<=κ)
  (dw: |((incident ab S v).card:Real) - D| <=δ*D)
  (as:((incident ab S v).card:Real)<=2*D)
  (bJ:∀e∈incident ab S v,
   |((aO ab S v e).card:Real) - a| <=κ):
  |iF ab S v p - D*(1 - p)^a| <=δ*D+2*D*p*κ:=by
 have t:0<=(1 - p)^a:=pow_nonneg (by linarith) _
 have o:(1 - p)^a<=1:=pow_le_one₀ (by linarith) (by linarith)
 have he:iF ab S v p - D*(1 - p)^a=
   (∑ e∈incident ab S v,
    ((1 - p)^(aO ab S v e).card - (1 - p)^a))+
    (((incident ab S v).card:Real) - D)*(1 - p)^a:=by
  simp only [iF,Ww,Xg,nsmul_eq_mul];ring
 have J:(∑ e∈incident ab S v,
   |(1 - p)^(aO ab S v e).card - (1 - p)^a|)<=
    ((incident ab S v).card:Real)*(p*κ):=by
  calc
   _<=∑ _e∈incident ab S v,p*κ:=by
    apply S6;intro e he
    exact (JR hp ax _ _).trans
     (mul_le_mul_of_nonneg_left (bJ e he) hp)
   _=_:=by simp
 rw [he]
 calc
  _<= |∑ e∈incident ab S v,
    ((1 - p)^(aO ab S v e).card - (1 - p)^a)| +
    |(((incident ab S v).card:Real) - D)*(1 - p)^a| :=abs_add_le _ _
  _<=((incident ab S v).card:Real)*(p*κ)+δ*D:=by
   apply add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans J);rw [abs_mul,abs_of_nonneg t];exact (mul_le_of_le_one_right (abs_nonneg _) o).trans dw
  _<=_:=by
   have h:=mul_le_mul_of_nonneg_right as (mul_nonneg hp hκ)
   nlinarith
omit [Fintype E] in
theorem O1 {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {v:V} {r:Nat} {D δ Λ p:Real}
  (ah:∀e∈S,ab e ⊆ W) (hv:v∈W) (bx:1<=r)
  (hr:∀e∈S,(ab e).card=r) (bb:0<=D)
  (aw:0<=δ) (a7:δ<=1) (bd:0<=Λ)
  (as:∀u∈W,(1 - δ)*D<=((incident ab S u).card:Real)/\
   ((incident ab S u).card:Real)<=(1+δ)*D)
  (ap:∀u∈W,∀z∈W,u ≠ z->
   ((incident ab S u∩incident ab S z).card:Real)<=Λ)
  (hp:0<=p) (ax:p<=1):
  |iF ab S v p - Jk r D p| <=
   δ*D+2*D*p*((r:Real)*δ*D+2*(r:Real)^2*Λ+1):=by
 apply Lk hp ax (by positivity)
 ·
  exact abs_le.mpr ⟨by nlinarith [(as v hv).1],by nlinarith [(as v hv).2]⟩
 ·
  nlinarith [(as v hv).2]
 ·
  exact λ e he=>uZ ah bx hr bb aw bd as ap he
end Random
omit [DecidableEq E] in
theorem Np {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {D p η:Real} (hp:0<=p) (ax:p<=1)
  (bE:0<=η) (b1:η<=1/16) (er:p*D=η)
  (as:∀v∈W,D/2<=((incident ab S v).card:Real)/\
   ((incident ab S v).card:Real)<=2*D):
  (1 - 2*η)*W.card<=iE ab W S p/\
   iE ab W S p<=(1 - η/4)*W.card:=by
 have aU (v:V) (J:v∈W):
   1 - 2*η<=(1 - p)^(incident ab S v).card/\
    (1 - p)^(incident ab S v).card<=1 - η/4:=by
  let d:Real:=(incident ab S v).card
  have t:0<=d:=VO _
  have fe:η/2<=p*d:=by
   have h:=mul_le_mul_of_nonneg_left (as v J).1 hp
   dsimp [d];nlinarith
  have o:p*d<=2*η:=by
   have h:=mul_le_mul_of_nonneg_left (as v J).2 hp
   dsimp [d];nlinarith
  have hg:=yI hp ax (incident ab S v).card
  have hu:=zO hp ax (incident ab S v).card
  have fS:=pow_le_pow_left₀ (mul_nonneg hp t) o 2
  have O:=mul_nonneg bE (sub_nonneg.mpr b1)
  constructor<;>dsimp [d] at*<;>nlinarith
 constructor
 ·
  calc
   _=∑ _v∈W,(1 - 2*η):=by simp only [Xg,nsmul_eq_mul]; ring
   _<=_:=S6 (λ v J=>(aU v J).1)
 ·
  calc
   _<=∑ _v∈W,(1 - η/4):=S6 (λ v J=>(aU v J).2)
   _=_:=by simp only [Xg,nsmul_eq_mul]; ring
end aR.bY
end
noncomputable section
open scoped BigOperators
namespace aR.bY
variable {V E:Type*} [DecidableEq V] [DecidableEq E]
omit [DecidableEq E] in
lemma l8 {ab:E->Finset V} {W:Finset V} {S:Finset E}
  (ah:∀e∈S,ab e ⊆ W) {v:V} (hv:v∉W):incident ab S v=∅:=by
 apply Finset.eq_empty_iff_forall_notMem.mpr;intro e he;obtain ⟨t,o⟩:=(gQ ab S v e).mp he;exact hv (ah e t o)
lemma BW {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {Λ:Real} (ah:∀e∈S,ab e ⊆ W) (bd:0<=Λ)
  (ap:∀u∈W,∀v∈W,u ≠ v->
   ((incident ab S u∩incident ab S v).card:Real)<=Λ):
  ∀u v,u ≠ v->((incident ab S u∩incident ab S v).card:Real)<=Λ:=by
 intro u v huv
 by_cases o:u∈W
 ·
  by_cases t:v∈W
  ·
   exact ap u o v t huv
  ·
   rw [l8 ah t,Finset.inter_empty,ZE,
    ZJ]
   exact bd
 ·
  rw [l8 ah o,Finset.empty_inter,ZE,
   ZJ]
  exact bd
def oz (ab:E->Finset V) (S:Finset E) (b:E->Bool):Finset V:=
 (d5 S b).biUnion ab\(Packing.isolated ab (d5 S b)).biUnion ab
variable [Fintype E]
def badVertices (ab:E->Finset V) (W:Finset V) (S:Finset E)
  (p t:Real) (b:E->Bool):Finset V:=
 W.filter (λ v=>t<= |jZ ab S v b - iF ab S v p|)
lemma Fk (ab:E->Finset V) (W:Finset V) (S:Finset E)
  (p t:Real) (b:E->Bool):
  ((badVertices ab W S p t b).card:Real)=
   ∑ v∈W,if t<= |jZ ab S v b - iF ab S v p| then 1 else 0:=by
 simp [badVertices]
theorem C4 {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {r:Nat} {D Λ p t:Real}
  (ah:∀e∈S,ab e ⊆ W) (hr:∀e∈S,(ab e).card<=r)
  (bb:0<=D) (bd:0<=Λ)
  (hD:∀v∈W,((incident ab S v).card:Real)<=D)
  (ap:∀u∈W,∀v∈W,u ≠ v->
   ((incident ab S u∩incident ab S v).card:Real)<=Λ)
  (hp:0<=p) (ax:p<=1) (ht:0<=t):
  t^2*Matching.average p (λ b=>((badVertices ab W S p t b).card:Real))<=
   p*(r:Real)^2*Λ*D^2*W.card:=by
 simp only [Fk,qZ,Nk]
 calc
  _<=∑ _v∈W,p*(r:Real)^2*Λ*D^2:=by
   apply S6;intro v o
   exact (Matching.yQ hp ax (jZ ab S v)
    (iF ab S v p) ht).trans
    (Lj ah o hr bb bd hD
     (BW ah bd ap v) hp ax)
  _=_:=by simp only [Xg,nsmul_eq_mul]; ring
theorem KD {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {r:Nat} {D Λ p η τ ρ:Real}
  (ah:∀e∈S,ab e ⊆ W) (bx:1<=r)
  (hr:∀e∈S,(ab e).card<=r) (bb:0< D) (bd:0<=Λ)
  (hD:∀v∈W,((incident ab S v).card:Real)<=2*D)
  (ap:∀u∈W,∀v∈W,u ≠ v->
   ((incident ab S u∩incident ab S v).card:Real)<=Λ)
  (hp:0<=p) (ax:p<=1) (bE:0< η) (er:p*D=η)
  (cy:0< τ) (cq:0< ρ)
  (bt:1024*(r:Real)<=η*W.card)
  (an:32*η*(r:Real)^2*Λ<=ρ*τ^2*D):
  ∃b:E->Bool,
   |((survivors ab W S b).card:Real) - iE ab W S p| < η*W.card/8/\
   ((badVertices ab W S p (τ*D) b).card:Real)< ρ*W.card/\
   ((oz ab S b).card:Real)< 32*r*η^2*W.card:=by
 classical
 have ge:(0:Real)< r:=by exact_mod_cast (lt_of_lt_of_le XG bx)
 have hN:(0:Real)< W.card:=
  pos_of_mul_pos_right ((by positivity:(0:Real)< 1024*r).trans_le bt) bE.le
 let O (b:E->Bool):Prop:=η*W.card/8<=
  |((survivors ab W S b).card:Real) - iE ab W S p|
 let dv (b:E->Bool):Prop:=ρ*W.card<=
  ((badVertices ab W S p (τ*D) b).card:Real)
 let dA (b:E->Bool):Prop:=32*r*η^2*W.card<=
  ((oz ab S b).card:Real)
 have eS:Matching.average p (λ b=>if O b then 1 else 0)<=1/8:=by
  have t:(0:Real)< η*W.card/8:=by positivity
  apply (mul_le_mul_iff_right₀ (pow_pos t 2)).mp
  have hc:=Matching.yQ hp ax
   (λ b=>((survivors ab W S b).card:Real)) (iE ab W S p) t.le
  have J:Matching.average p (λ b=>
    (((survivors ab W S b).card:Real) - iE ab W S p)^2)<=
    2*η*r*W.card:=by
   refine (JK hr hD hp ax).trans_eq ?_;rw [<-er];ring
  have hs:=mul_le_mul_of_nonneg_right bt (by positivity:0<=η*W.card)
  exact (hc.trans J).trans (by nlinarith)
 have az:Matching.average p (λ b=>if dv b then 1 else 0)<=1/8:=by
  have t:0< τ*D:=mul_pos cy bb
  have fK:(0:Real)< ρ*W.card:=mul_pos cq hN
  apply (mul_le_mul_iff_right₀ (mul_pos (pow_pos t 2) fK)).mp
  have hm:=Matching.Ri hp ax
   (λ b=>((badVertices ab W S p (τ*D) b).card:Real))
   (λ b=>VO _) (ρ*W.card)
  have J:(τ*D)^2*Matching.average p
    (λ b=>((badVertices ab W S p (τ*D) b).card:Real))<=
    4*η*(r:Real)^2*Λ*D*W.card:=by
   refine (C4 ah hr (by positivity) bd hD ap hp ax t.le).trans_eq ?_
   rw [<-er];ring
  have e7:=mul_le_mul_of_nonneg_left hm (sq_nonneg (τ*D))
  have hs:=mul_le_mul_of_nonneg_right an (by positivity:0<=D*W.card)
  change (τ*D)^2*(ρ*W.card)*
   Matching.average p (λ b=>if ρ*W.card<=
    ((badVertices ab W S p (τ*D) b).card:Real) then 1 else 0)<=_
  nlinarith [e7.trans J]
 have au:Matching.average p (λ b=>if dA b then 1 else 0)<=1/8:=by
  have t:(0:Real)< 32*r*η^2*W.card:=by positivity
  apply (mul_le_mul_iff_right₀ t).mp
  have hm:=Matching.Ri hp ax
   (λ b=>((oz ab S b).card:Real)) (λ b=>VO _)
   (32*r*η^2*W.card)
  have J:Matching.average p (λ b=>((oz ab S b).card:Real))<=
    4*r*η^2*W.card:=by
   refine (average_wasted_card_le ah hr hD hp ax).trans_eq ?_;rw [<-er];ring
  exact (hm.trans J).trans (by ring_nf; rfl)
 let o (i:Fin 3) (b:E->Bool):Prop:=
  if i=0 then O b else if i=1 then dv b else dA b
 have cn:(∑ i:Fin 3,Matching.average p (λ b=>if o i b then 1 else 0))< 1:=by
  rw [acB]
  change Matching.average p (λ b=>if O b then 1 else 0)+
   Matching.average p (λ b=>if dv b then 1 else 0)+
   Matching.average p (λ b=>if dA b then 1 else 0)< 1
  linarith
 obtain ⟨b,hb⟩:=Matching.tA hp ax o cn;refine ⟨b,?_,?_,?_⟩
 ·
  exact lt_of_not_ge (by simpa only [o,O,ite_eq_left rfl] using hb 0)
 ·
  exact lt_of_not_ge (by simpa [o,dv] using hb 1)
 ·
  exact lt_of_not_ge (by simpa [o,dA] using hb 2)
end aR.bY
end
noncomputable section
open scoped BigOperators
namespace aR.bY
variable {V E:Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
omit [DecidableEq E] [Fintype E] in
lemma Ej {ab:E->Finset V} (S:Finset E)
  {W W':Finset V} (hW:W' ⊆ W):
  aV ab (aV ab S W) W'=aV ab S W':=by
 ext e;simp only [aV,ZD]
 exact ⟨λ h=>⟨h.1.1,h.2⟩,λ h=>⟨⟨h.1,h.2.trans hW⟩,h.2⟩⟩
set_option maxHeartbeats 600000 in
theorem LY {ab:E->Finset V} {W:Finset V} {S:Finset E}
  {r:Nat} {D δ Λ p η τ ρ:Real}
  (ah:∀e∈S,ab e ⊆ W) (bx:1<=r)
  (hr:∀e∈S,(ab e).card=r) (hD:0< D)
  (aw:0<=δ) (a7:δ<=1/2) (bd:0<=Λ)
  (as:∀v∈W, |((incident ab S v).card:Real) - D| <=δ*D)
  (ap:∀u∈W,∀v∈W,u ≠ v->
   ((incident ab S u∩incident ab S v).card:Real)<=Λ)
  (hp:0<=p) (ax:p<=1) (bE:0< η) (b1:η<=1/16)
  (ei:4*η*(r:Real)<=1) (er:p*D=η)
  (cy:0< τ) (cq:0< ρ) (cT:ρ<=1/8)
  (bt:1024*(r:Real)<=η*W.card)
  (an:32*η*(r:Real)^2*Λ<=ρ*τ^2*D)
  (ce:2*τ*D+8*η*(r:Real)^2*Λ+4*η+
   2*ρ*W.card*Λ<=δ*D):
  ∃(W':Finset V) (M:Finset E) (D':Real),
   W' ⊆ W/\M ⊆ S/\Packing.IsMatching ab M/\
   Disjoint W' (M.biUnion ab)/\D/2<=D'/\D'<=D/\
   (W.card:Real)/2<=W'.card/\
   (W'.card:Real)<=(1 - η/8)*W.card/\
   (W.card:Real)<=W'.card+(M.biUnion ab).card+
    (32*r*η^2+ρ)*W.card/\
   ∀v∈W', |((incident ab (aV ab S W') v).card:Real) - D'| <=
    (4*δ)*D':=by
 have eN:∀v∈W,(1 - δ)*D<=((incident ab S v).card:Real)/\
   ((incident ab S v).card:Real)<=(1+δ)*D:=by
  intro v hv
  have h:=abs_le.mp (as v hv)
  constructor<;>nlinarith [h.1,h.2]
 have b4:∀v∈W,D/2<=((incident ab S v).card:Real)/\
   ((incident ab S v).card:Real)<=2*D:=by
  intro v hv
  have hd:=mul_le_mul_of_nonneg_right a7 hD.le
  constructor<;>nlinarith [(eN v hv).1,(eN v hv).2]
 obtain ⟨b,am,cn,af⟩:=KD ah bx
  (λ e he=>(hr e he).le) hD bd (λ v hv=>(b4 v hv).2)
  ap hp ax bE er cy cq bt an
 let o:=survivors ab W S b
 let B:=badVertices ab W S p (τ*D) b
 let W':=o\B
 let M:=Packing.isolated ab (d5 S b)
 let D':=Jk r D p
 let μ:=δ*D+2*η*((r:Real)*δ*D+2*(r:Real)^2*Λ+1)
 have fs:o ⊆ W:=YS
 have gt:W' ⊆ o:=YS
 have iT:M ⊆ d5 S b:=Packing.yJ _ _
 have fX:M ⊆ S:=iT.trans (aaW _ _)
 have bG:Disjoint W' (M.biUnion ab):=by
  apply Finset.disjoint_left.mpr;intro v hv aA
  have eP:=(Finset.mem_sdiff.mp (gt hv)).2
  obtain ⟨e,he,aF⟩:=Finset.mem_biUnion.mp aA;exact eP (Finset.mem_biUnion.mpr ⟨e,iT he,aF⟩)
 have iC:D/2<=D'/\D'<=D:=by
  apply Qu hD.le hp ax
  rw [show p*(r:Real)*D=η*r by rw [<-er]; ring]
  nlinarith only [ei]
 have bB:=Np hp ax bE.le b1 er b4
 have dC:=abs_lt.mp am
 have cu:(o.card:Real)<=W'.card+B.card:=by
  exact_mod_cast (aaF (s:=o) (t:=B))
 have ad:(W'.card:Real)<=o.card:=by exact_mod_cast K6 gt
 have eE:(W.card:Real)/2<=W'.card/\
   (W'.card:Real)<=(1 - η/8)*W.card:=by
  have aq:=mul_le_mul_of_nonneg_right b1 (VO (α:=Real) W.card)
  have fK:=mul_le_mul_of_nonneg_right cT (VO (α:=Real) W.card)
  change (B.card:Real)< ρ*W.card at cn
  change -(η*W.card/8)< (o.card:Real) - iE ab W S p/\
   (o.card:Real) - iE ab W S p< η*W.card/8 at dC
  constructor<;>nlinarith only
   [bB.1,bB.2,dC.1,dC.2,cu,ad,aq,fK,cn]
 have cJ:(W.card:Real)<=W'.card+(M.biUnion ab).card+
   (32*r*η^2+ρ)*W.card:=by
  have az:(W.card:Real)<=o.card+((d5 S b).biUnion ab).card:=by
   exact_mod_cast (aaF
    (s:=W) (t:=(d5 S b).biUnion ab))
  have au:(((d5 S b).biUnion ab).card:Real)<=
    (oz ab S b).card+(M.biUnion ab).card:=by
   exact_mod_cast (aaF
    (s:=(d5 S b).biUnion ab) (t:=M.biUnion ab))
  change (B.card:Real)< ρ*W.card at cn;nlinarith only [az,au,cu,cn,af]
 refine ⟨W',M,D',gt.trans fs,fX,Packing.y6 _ _,bG,
  iC.1,iC.2,eE.1,eE.2,cJ,?_⟩
 intro v hv
 have d1:=gt hv
 have iR:=fs d1
 have al: |jZ ab S v b - iF ab S v p| < τ*D:=by
  apply lt_of_not_ge;intro h;exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨iR,h⟩)
 have hm: |iF ab S v p - D'| <=μ:=by
  refine (O1 ah iR bx hr hD.le aw (by linarith) bd
   eN ap hp ax).trans_eq ?_
  dsimp [μ];rw [<-er];ring
 have ac: |((incident ab (aV ab S o) v).card:Real) - D'| <=
   τ*D+μ:=by
  rw [OV ah d1];exact (abs_sub_le _ (iF ab S v p) _).trans (add_le_add al.le hm)
 have O:∀u,v ≠ u->
   ((incident ab (aV ab S o) v∩
    incident ab (aV ab S o) u).card:Real)<=Λ:=by
  intro u aD
  have hc:((incident ab (aV ab S o) v∩
    incident ab (aV ab S o) u).card:Real)<=
    (incident ab S v∩incident ab S u).card:=by
   exact_mod_cast K6 (aa3
    (e6 ab S o v) (e6 ab S o u))
  exact hc.trans (BW ah bd ap v u aD)
 have eq:=w6
  (λ e he=>kD ab S o he) hv O
 have da:aV ab (aV ab S o) W'=
   aV ab S W':=Ej S gt
 rw [da] at eq
 have ae:((incident ab (aV ab S W') v).card:Real)<=
   (incident ab (aV ab S o) v).card:=by
  rw [<-da]
  exact_mod_cast K6
   (e6 ab (aV ab S o) W' v)
 have av:o\W' ⊆ B:=by
  intro u hu;obtain ⟨fi,aj⟩:=Finset.mem_sdiff.mp hu
  by_contra aC
  exact aj (Finset.mem_sdiff.mpr ⟨fi,aC⟩)
 have J:((o\W').card:Real)*Λ<=ρ*W.card*Λ:=by
  apply mul_le_mul_of_nonneg_right _ bd
  have hc:((o\W').card:Real)<=B.card:=by exact_mod_cast K6 av
  exact hc.trans cn.le
 have hb:=abs_le.mp ac
 have ag: |((incident ab (aV ab S W') v).card:Real) - D'| <=
   τ*D+μ+ρ*W.card*Λ:=by
  apply abs_le.mpr
  have aQ:0<=ρ*W.card*Λ:=by positivity
  constructor<;>linarith only [hb.1,hb.2,eq,J,ae,aQ]
 have ak:=mul_le_mul_of_nonneg_right ei (mul_nonneg aw hD.le)
 have ha:τ*D+μ+ρ*W.card*Λ<=2*δ*D:=by
  dsimp [μ];nlinarith only [ce,ak]
 have ai:=mul_le_mul_of_nonneg_left iC.1 (by positivity:0<=4*δ)
 exact ag.trans (ha.trans (by nlinarith only [ai]))
end aR.bY
end
noncomputable section
open scoped BigOperators
namespace aR.bY
variable {V E:Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
theorem TY (t:Nat) {ab:E->Finset V} {W:Finset V} {S:Finset E}
    {r:Nat} {D δ Λ η τ ρ:Real}
    (ah:∀e∈S,ab e ⊆ W) (bx:1<=r)
    (hr:∀e∈S,(ab e).card=r) (hD:0< D) (aw:0<=δ) (bd:0<=Λ)
    (as:∀v∈W, |((incident ab S v).card:Real) - D| <=δ*D)
    (ap:∀u v,u ≠ v->((incident ab S u∩incident ab S v).card:Real)<=Λ)
    (bE:0< η) (b1:η<=1/16) (ei:4*η*(r:Real)<=1)
    (cy:0< τ) (cq:0< ρ) (cT:ρ<=1/8)
    (bV:(4:Real)^t*δ<=1/2)
    (a9:η*(2:Real)^t<=D)
    (bW:1024*(r:Real)*(2:Real)^t<=η*W.card)
    (bv:32*η*(r:Real)^2*Λ*(2:Real)^t<=ρ*τ^2*D)
    (bK:(2*τ*D+8*η*(r:Real)^2*Λ+4*η+
      2*ρ*W.card*Λ)*(2:Real)^t<=δ*D):
    ∃M:Finset E,M ⊆ S/\Packing.IsMatching ab M/\
      (1 - (1 - η/8)^t - 8*(32*r*η^2+ρ)/η)*W.card<=
        ((M.biUnion ab).card:Real):=by
  induction t generalizing W S D δ with
  | zero=>
    refine ⟨∅,Finset.empty_subset _,?_,?_⟩
    · simp [Packing.IsMatching]
    · simp only [pow_zero,sub_self,zero_sub,Finset.biUnion_empty,ZE,
        ZJ]
      have hc:0<=8*(32*(r:Real)*η^2+ρ)/η:=by positivity
      nlinarith [mul_nonneg hc (VO (α:=Real) W.card)]
  | succ t ih=>
    have cj:(1:Real)<=2^(t+1):=one_le_pow₀ (by norm_num)
    have am:(0:Real)<=2^t:=by positivity
    have aC:(1:Real)<=4^(t+1):=one_le_pow₀ (by norm_num)
    have a7:δ<=1/2:=by
      have h:=mul_le_mul_of_nonneg_right aC aw
      nlinarith only [h,bV]
    have aJ:η<=D:=by
      have h:=mul_le_mul_of_nonneg_left cj bE.le
      nlinarith only [h,a9]
    have ay:0<=η/D:=div_nonneg bE.le hD.le
    have ax:η/D<=1:=(div_le_one hD).mpr aJ
    have er:η/D*D=η:=div_mul_cancel₀ η hD.ne'
    have bt:1024*(r:Real)<=η*W.card:=by
      have h:=mul_le_mul_of_nonneg_left cj (by positivity:0<=1024*(r:Real))
      nlinarith only [h,bW]
    have an:32*η*(r:Real)^2*Λ<=ρ*τ^2*D:=by
      have h:=mul_le_mul_of_nonneg_left cj
        (by positivity:0<=32*η*(r:Real)^2*Λ)
      nlinarith only [h,bv]
    have ce:2*τ*D+8*η*(r:Real)^2*Λ+4*η+
        2*ρ*W.card*Λ<=δ*D:=by
      have h:=mul_le_mul_of_nonneg_left cj
        (by positivity:0<=2*τ*D+8*η*(r:Real)^2*Λ+4*η+
          2*ρ*W.card*Λ)
      nlinarith only [h,bK]
    obtain ⟨o,cz,aa,az,fh,aG,ar,J,aq,
      al,ad,cJ,aM⟩:=LY ah bx hr hD aw a7 bd
        as (λ u _ v _ huv=>ap u v huv) ay ax bE b1 ei er
        cy cq cT bt an ce
    have aB:0< aa:=(half_pos hD).trans_le J
    have aT:0<=4*δ:=by positivity
    have av:∀e∈aV ab S o,ab e ⊆ o:=
      λ e he=>kD ab S o he
    have aX:∀e∈aV ab S o,(ab e).card=r:=
      λ e he=>hr e (kC ab S o he)
    have aD:∀u v,u ≠ v->
        ((incident ab (aV ab S o) u∩
          incident ab (aV ab S o) v).card:Real)<=Λ:=by
      intro u v huv
      have hc:((incident ab (aV ab S o) u∩
          incident ab (aV ab S o) v).card:Real)<=
          (incident ab S u∩incident ab S v).card:=by
        exact_mod_cast K6 (aa3
          (e6 ab S o u) (e6 ab S o v))
      exact hc.trans (ap u v huv)
    have af:(4:Real)^t*(4*δ)<=1/2:=by
      simpa only [pow_succ,mul_assoc] using bV
    have ac:η*(2:Real)^t<=aa:=by
      rw [pow_succ (2:Real) t] at a9
      nlinarith only [a9,J]
    have ak:1024*(r:Real)*(2:Real)^t<=η*o.card:=by
      have h:=mul_le_mul_of_nonneg_left al bE.le
      rw [pow_succ (2:Real) t] at bW
      nlinarith only [h,bW]
    have ae:32*η*(r:Real)^2*Λ*(2:Real)^t<=ρ*τ^2*aa:=by
      have h:=mul_le_mul_of_nonneg_left J (by positivity:0<=ρ*τ^2)
      rw [pow_succ (2:Real) t] at bv
      nlinarith only [h,bv]
    have au:(o.card:Real)<=W.card:=by exact_mod_cast K6 az
    have aj:(2*τ*aa+8*η*(r:Real)^2*Λ+4*η+
        2*ρ*o.card*Λ)*(2:Real)^t<=(4*δ)*aa:=by
      have ao:2*τ*aa+8*η*(r:Real)^2*Λ+4*η+
          2*ρ*o.card*Λ<=2*τ*D+8*η*(r:Real)^2*Λ+4*η+
            2*ρ*W.card*Λ:=by
        have hd:=mul_le_mul_of_nonneg_left aq (by positivity:0<=2*τ)
        have hn:=mul_le_mul_of_nonneg_left au (by positivity:0<=2*ρ*Λ)
        nlinarith only [hd,hn]
      have ai:=mul_le_mul_of_nonneg_right ao am
      have aI:=mul_le_mul_of_nonneg_left J aw
      have aQ:=mul_nonneg aw aB.le
      rw [pow_succ (2:Real) t] at bK
      nlinarith only [ai,aI,aQ,bK]
    have hrec:∃M:Finset E,M ⊆ aV ab S o/\Packing.IsMatching ab M/\
        (1 - (1 - η/8)^t - 8*(32*r*η^2+ρ)/η)*o.card<=
          ((M.biUnion ab).card:Real):=by
      apply ih (W:=o) (S:=aV ab S o) (D:=aa) (δ:=4*δ)
      all_goals assumption
    obtain ⟨ct,en,aA,O⟩:=hrec
    have ag:ct.biUnion ab ⊆ o:=by
      intro v hv
      obtain ⟨e,he,aE⟩:=Finset.mem_biUnion.mp hv
      exact kD ab S o (en he) aE
    have bG:Disjoint (cz.biUnion ab) (ct.biUnion ab):=
      ar.symm.mono_right ag
    have hm:Packing.IsMatching ab (cz∪ct):=by
      change ((cz∪ct:Finset E):Set E).PairwiseDisjoint ab
      rw [Finset.coe_union]
      apply Set.PairwiseDisjoint.union aG aA
      intro e he f hf _
      apply Finset.disjoint_left.mpr
      intro v aE aO
      exact Finset.disjoint_left.mp bG
        (Finset.mem_biUnion.mpr ⟨e,he,aE⟩) (Finset.mem_biUnion.mpr ⟨f,hf,aO⟩)
    refine ⟨cz∪ct,Finset.union_subset fh (en.trans (kC ab S o)),hm,?_⟩
    rw [Finset.union_biUnion,Finset.card_union_of_disjoint bG,abA]
    let q:=1 - η/8
    let c:=8*(32*(r:Real)*η^2+ρ)/η
    let w:=32*(r:Real)*η^2+ρ
    have hq:0<=q:=by dsimp [q]; linarith
    have hc:0<=c:=by dsimp [c]; positivity
    have gp:c*(1 - q)=w:=by dsimp [c,q,w]; field_simp; ring
    have aK:=congrArg (λ x:Real=>x*W.card) gp
    change (o.card:Real)<=q*W.card at ad
    change (W.card:Real)<=o.card+(cz.biUnion ab).card+w*W.card at cJ
    change (1 - q^t - c)*o.card<=((ct.biUnion ab).card:Real) at O
    change (1 - q^(t+1) - c)*W.card<=
      ((cz.biUnion ab).card:Real)+(ct.biUnion ab).card
    have hw:=mul_le_mul_of_nonneg_left ad (add_nonneg (pow_nonneg hq t) hc)
    rw [pow_succ q t]
    nlinarith only [cJ,O,hw,aK]
end aR.bY
end
noncomputable section
universe u v
namespace aR.bY
theorem wI (r:Nat) (bx:1<=r) {ε K:Real}
  (de:0< ε) (hK:0< K):
  ∃δ θ b6:Real,0< δ/\0< θ/\0< b6/\
   ∀(V:Type u) (E:Type v) [DecidableEq V] [DecidableEq E] [Fintype E]
    (ab:E->Finset V) (W:Finset V) (S:Finset E) (D Λ:Real),
    (∀e∈S,ab e ⊆ W)->(∀e∈S,(ab e).card=r)->
    0< D->0<=Λ->
    (∀x∈W, |((incident ab S x).card:Real) - D| <=δ*D)->
    (∀x y,x ≠ y->((incident ab S x∩incident ab S y).card:Real)<=Λ)->
    b6<=W.card->Λ<=θ*D->1<=θ*D->(W.card:Real)*Λ<=K*D->
    ∃M:Finset E,M ⊆ S/\Packing.IsMatching ab M/\
     (1 - ε)*W.card<=((M.biUnion ab).card:Real):=by
 have ge:(0:Real)< r:=by exact_mod_cast (lt_of_lt_of_le XG bx)
 have aa:(1:Real)<=r:=by exact_mod_cast bx
 let η:=min (1/(16*(r:Real))) (ε/(2048*(r:Real)))
 have bE:0< η:=by dsimp [η]; positivity
 have ax:η<=1/(16*(r:Real)):=min_le_left _ _
 have aE:η<=ε/(2048*(r:Real)):=min_le_right _ _
 have ar:=(le_div_iff₀ (by positivity:0< 16*(r:Real))).mp ax
 have b1:η<=1/16:=by
  have h:=mul_le_mul_of_nonneg_left aa bE.le
  nlinarith only [h,ar]
 have ei:4*η*(r:Real)<=1:=by nlinarith [mul_nonneg bE.le ge.le]
 obtain ⟨T,hT⟩:=exists_pow_lt_of_lt_one (by positivity:0< ε/2)
  (by linarith:1 - η/8< 1)
 let B:Real:=2^T
 let δ:Real:=1/(4*4^T)
 let τ:Real:=δ/(8*B)
 let t:Real:=min (1/8) (min (ε*η/64) (δ/(8*B*K)))
 have hB:0< B:=by dsimp [B]; positivity
 have aw:0< δ:=by dsimp [δ]; positivity
 have cy:0< τ:=by dsimp [τ]; positivity
 have cq:0< t:=by dsimp [t]; positivity
 have cT:t<=1/8:=min_le_left _ _
 have ai:t<=ε*η/64:=(min_le_right _ _).trans (min_le_left _ _)
 have aD:t<=δ/(8*B*K):=(min_le_right _ _).trans (min_le_right _ _)
 let θ:Real:=min (1/(η*B))
  (min (t*τ^2/(32*η*(r:Real)^2*B))
   (δ/(2*B*(8*η*(r:Real)^2+4*η))))
 let b6:Real:=1024*r*B/η
 have h7:0< θ:=by dsimp [θ]; positivity
 have ca:0< b6:=by dsimp [b6]; positivity
 have aA:θ<=1/(η*B):=min_le_left _ _
 have aH:θ<=t*τ^2/(32*η*(r:Real)^2*B):=
  (min_le_right _ _).trans (min_le_left _ _)
 have ay:θ<=δ/(2*B*(8*η*(r:Real)^2+4*η)):=
  (min_le_right _ _).trans (min_le_right _ _)
 have cM:(4:Real)^T*δ<=1/2:=by
  have he:(4:Real)^T*δ=1/4:=by dsimp [δ]; field_simp
  rw [he];norm_num
 have aj:2*τ*B=δ/4:=by dsimp [τ]; field_simp; ring
 have al:2*t*K*B<=δ/4:=by
  have h:=(le_div_iff₀ (by positivity:0< 8*B*K)).mp aD
  nlinarith only [h]
 have ak:η*B*θ<=1:=by
  have h:=(le_div_iff₀ (mul_pos bE hB)).mp aA
  nlinarith only [h]
 have aq:32*η*(r:Real)^2*B*θ<=t*τ^2:=by
  have h:=(le_div_iff₀ (by positivity:0< 32*η*(r:Real)^2*B)).mp aH
  nlinarith only [h]
 have av:(8*η*(r:Real)^2+4*η)*B*θ<=δ/2:=by
  have h:=(le_div_iff₀
   (by positivity:0< 2*B*(8*η*(r:Real)^2+4*η))).mp ay
  nlinarith only [h]
 have ao:8*(32*(r:Real)*η^2+t)/η<=ε/2:=by
  apply (div_le_iff₀ bE).mpr
  have am:=(le_div_iff₀ (by positivity:0< 2048*(r:Real))).mp aE
  have ae:=mul_le_mul_of_nonneg_right am bE.le
  have ag:=(le_div_iff₀ (by norm_num:(0:Real)< 64)).mp ai
  nlinarith only [ae,ag,mul_nonneg de.le bE.le]
 refine ⟨δ,θ,b6,aw,h7,ca,?_⟩;intro V E _ _ _ ab W S D Λ ah hr hD bd as ap hN db ef aI
 have o:η*(2:Real)^T<=D:=by
  have az:=mul_le_mul_of_nonneg_left ef (mul_nonneg bE.le hB.le)
  have au:=mul_le_mul_of_nonneg_right ak hD.le
  change η*B<=D;nlinarith only [az,au]
 have bt:1024*(r:Real)*(2:Real)^T<=η*W.card:=by
  have he:η*b6=1024*(r:Real)*B:=by dsimp [b6]; field_simp
  have h:=mul_le_mul_of_nonneg_left hN bE.le
  rw [he] at h;exact h
 have an:32*η*(r:Real)^2*Λ*(2:Real)^T<=t*τ^2*D:=by
  have az:=mul_le_mul_of_nonneg_left db
   (by positivity:0<=32*η*(r:Real)^2*B)
  have au:=mul_le_mul_of_nonneg_right aq hD.le
  change 32*η*(r:Real)^2*Λ*B<=t*τ^2*D;nlinarith only [az,au]
 have ce:(2*τ*D+8*η*(r:Real)^2*Λ+4*η+
   2*t*W.card*Λ)*(2:Real)^T<=δ*D:=by
  have az:=mul_le_mul_of_nonneg_left db (by positivity:0<=8*η*(r:Real)^2)
  have au:=mul_le_mul_of_nonneg_left ef (by positivity:0<=4*η)
  have ad:=mul_le_mul_of_nonneg_right (add_le_add az au) hB.le
  have J:=mul_le_mul_of_nonneg_right av hD.le
  have ac:=mul_le_mul_of_nonneg_left aI (by positivity:0<=2*t*B)
  have af:=mul_le_mul_of_nonneg_right al hD.le
  have O:=congrArg (λ x:Real=>x*D) aj
  change (2*τ*D+8*η*(r:Real)^2*Λ+4*η+
   2*t*W.card*Λ)*B<=δ*D
  nlinarith only [ad,J,ac,af,O]
 obtain ⟨M,fX,hm,aC⟩:=TY T ah bx hr hD aw.le bd
  as ap bE b1 ei cy cq cT cM o bt an ce
 refine ⟨M,fX,hm,?_⟩
 have eA:1 - ε<=1 - (1 - η/8)^T -
   8*(32*(r:Real)*η^2+t)/η:=by linarith only [hT,ao]
 exact (mul_le_mul_of_nonneg_right eA (VO W.card)).trans aC
end aR.bY
end
end
noncomputable section
namespace aR.bY
variable {V E:Type*} [DecidableEq V] [DecidableEq E]
lemma Gt {ab:E->Finset V} {S S':Finset E}
  (hS:S' ⊆ S) {Λ:Real}
  (hc:∀u v,u ≠ v->((incident ab S u∩incident ab S v).card:Real)<=Λ):
  ∀u v,u ≠ v->((incident ab S' u∩incident ab S' v).card:Real)<=Λ:=by
 intro u v huv
 have h:(incident ab S' u∩incident ab S' v).card<=
   (incident ab S u∩incident ab S v).card:=
  K6 (aa3 (Ec ab hS u) (Ec ab hS v))
 exact (show ((incident ab S' u∩incident ab S' v).card:Real)<=
  (incident ab S u∩incident ab S v).card by exact_mod_cast h).trans (hc u v huv)
lemma O4 {ab:E->Finset V} {S:Finset E} {W W':Finset V}
  {D e Λ:Real} (bd:0<=Λ) (ah:∀a∈S,ab a ⊆ W)
  (eN:∀v∈W', |((incident ab S v).card:Real)-D| <=e)
  (hc:∀u v,u ≠ v->((incident ab S u∩incident ab S v).card:Real)<=Λ):
  ∀v∈W', |((incident ab (aV ab S W') v).card:Real)-D| <=
   e+(W\W').card*Λ:=by
 intro v o
 have t:=abs_le.mp (eN v o)
 have J:=w6 ah o (hc v)
 have O:((incident ab (aV ab S W') v).card:Real)<=
   (incident ab S v).card:=by
  exact_mod_cast K6 (e6 ab S W' v)
 have he:0<=((W\W').card:Real)*Λ:=mul_nonneg (VO _) bd
 exact abs_le.mpr ⟨by linarith [t.1],by linarith [t.2]⟩
theorem Ih [Fintype E] {r:Nat} {ε δ θ b6 K:Real}
  (dJ:∀(ab:E->Finset V) (W:Finset V) (S:Finset E) (D Λ:Real),
   (∀e∈S,ab e ⊆ W)->(∀e∈S,(ab e).card=r)->
   0< D->0<=Λ->
   (∀x∈W, |((incident ab S x).card:Real)-D| <=δ*D)->
   (∀x y,x ≠ y->((incident ab S x∩incident ab S y).card:Real)<=Λ)->
   b6<=W.card->Λ<=θ*D->1<=θ*D->(W.card:Real)*Λ<=K*D->
   ∃M:Finset E,M ⊆ S/\Packing.IsMatching ab M/\
    (1-ε)*W.card<=((M.biUnion ab).card:Real))
  {ab:E->Finset V} {W:Finset V} {S:Finset E} {B:Finset V}
  {D Λ e:Real} (ah:∀a∈S,ab a ⊆ W)
  (hr:∀a∈S,(ab a).card=r) (hD:0< D) (bd:0<=Λ)
  (as:∀v∈W\B, |((incident ab S v).card:Real)-D| <=e)
  (ap:∀u v,u ≠ v->((incident ab S u∩incident ab S v).card:Real)<=Λ)
  (an:e+B.card*Λ<=δ*D) (hN:b6<=(W\B).card)
  (db:Λ<=θ*D) (ef:1<=θ*D) (hK:(W.card:Real)*Λ<=K*D):
  ∃M:Finset E,M ⊆ S/\Packing.IsMatching ab M/\
   (1-ε)*(W\B).card<=(M.card:Real)*r:=by
 let S':=aV ab S (W\B)
 have J:S' ⊆ S:=kC ab S (W\B)
 have ac:((W\(W\B)).card:Real)*Λ<=(B.card:Real)*Λ:=by
  apply mul_le_mul_of_nonneg_right _ bd
  exact_mod_cast K6 (show W\(W\B)⊆ B by
   intro v t
   by_contra hn
   exact (Finset.mem_sdiff.mp t).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp t).1,hn⟩))
 have cM (v) (t:v∈W\B): |((incident ab S' v).card:Real)-D| <=δ*D:=
  (O4 bd ah as ap v t).trans (by linarith)
 have O:((W\B).card:Real)*Λ<=K*D:=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast K6 YS) bd).trans hK
 obtain ⟨M,hM,hm,aC⟩:=dJ ab (W\B) S' D Λ
  (λ a o=>kD ab S (W\B) o)
  (λ a o=>hr a (J o)) hD bd cM
  (Gt J ap) hN db ef O
 refine ⟨M,hM.trans J,hm,?_⟩
 rwa [Packing.NY hm (λ a o=>hr a (J (hM o))),ZU] at aC
end aR.bY
noncomputable section
open scoped BigOperators
namespace aR.Slots
variable {q:Nat} [Fact q.Prime] {E:Type*} [AddCommGroup E]
 [Module (ZMod q) E] [Fintype E] [DecidableEq E]
 {ι:Type*} [Fintype ι] [LinearOrder ι] (L:ι->Nat) [NeZero (period L)]
omit [NeZero (period L)] in
lemma Od (R K:Nat) (i:ι) (a:ZMod q) (ω:Fin K->aY L):
  aZ L R K i a ω=if a∈cV L R K i ω then 1 else 0:=by
 classical
 have h:aZ L R K i a ω=0\/aZ L R K i a ω=1:=by
  unfold aZ e5
  split_ifs<;>simp
 simp only [gT]
 rcases h with h | h<;>simp [h]
omit [NeZero (period L)] in
omit [DecidableEq E] in
theorem yD (R K:Nat) (f:ι->E→ₗ[ZMod q] ZMod q)
  (i:ι) (hf:f i ≠ 0) (a:ZMod q) (ω:Fin K->aY L)
  (ha:a∈cV L R K i ω):
  ((bY.incident (FiniteField.cW f)
   (FiniteField.i6 f (λ j=>cV L R K j ω)) (i,a)).card:Real)=
    ((y9 E:Real)/q)*f6 L R K f i a ω:=by
 classical
 let C:ι->Finset (ZMod q):=λ j=>cV L R K j ω
 let F:=FiniteField.fiber (f i) a
 have t (x:E):(∏ j:{j:ι//j ≠ i},aZ L R K j.val (f j.val x) ω)=
   if∀j,j ≠ i->f j x∈C j then (1:Real) else 0:=by
  simp only [Od,Fintype.prod_boole,Subtype.forall,C]
 have O:(∑ x:{y:E//f i y=a},
   ∏ j:{j:ι//j ≠ i},aZ L R K j.val (f j.val x.val) ω)=
   ((F.filter λ x=>∀j,j ≠ i->f j x∈C j).card:Real):=by
  simp_rw [t]
  rw [<-Finset.sum_subtype F (λ x=>FiniteField.mem_fiber (f i) a x)
   (λ x=>if∀j,j ≠ i->f j x∈C j then (1:Real) else 0)]
  simp
 have hF:(0:Real)< F.card:=by
  exact_mod_cast (FiniteField.Ci (f i) a).symm ▸ FiniteField.MZ hf a
 have hq:(0:Real)< q:=by exact_mod_cast p8 q
 have J:(y9 E:Real)=(q:Real)*F.card:=by
  have h:=FiniteField.p7 hf a
  rw [abF,<-FiniteField.Ci] at h;exact_mod_cast h
 have o:=FiniteField.L9 f C i ha
 change (bY.incident (FiniteField.cW f)
  (FiniteField.i6 f C) (i,a))=F.filter (λ x=>∀j,j ≠ i->f j x∈C j) at o
 rw [o,f6,aD.mean,O,<-FiniteField.Ci,J];change _=((q:Real)*F.card/q)*(_/(F.card:Real));field_simp
end aR.Slots

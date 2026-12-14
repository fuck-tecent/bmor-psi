import Mathlib
import Conjectures.Erdos.P104.Part010

/-
Part of the port of ThVerg/open-math-agents pull request 269990 (commit c19bd9660dc4312f930cf59a0560577b1fa053fa,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P104.
-/


noncomputable section

section
open Filter Topology MeasureTheory Finset
open scoped Classical
namespace RC.FR.Sweep
open Rtd Arrays
variable{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{P:B.Phys D}
  {d:ℕ}{v:B.Decor d}
def attributes(P:B.Phys D) (v:B.Decor d):
  Subalgebra ℝ (Lv B D->ℝ) where
 carrier:={g | ∃f:F3->Ft d->ℝ,(∀r,Cts (f r)) ∧
  ∀l:Lv B D,g l=f (B.role l.val) (P.feature v l.val)}
 algebraMap_mem' c:=⟨fun _ _=>c,fun _=>continuous_const,fun _=>rfl⟩
 mul_mem':= (by
  rintro g h ⟨f,hf,hg⟩ ⟨u,hu,hh⟩
  exact⟨fun r t=>f r t*u r t,fun r=>(hf r).mul (hu r),fun l =>
   congrArg₂ (·*·) (hg l) (hh l)⟩)
 ; add_mem':=by
  rintro g h ⟨f,hf,hg⟩ ⟨u,hu,hh⟩
  exact⟨fun r t=>f r t+u r t,fun r=>(hf r).add (hu r),fun l =>
   congrArg₂ (·+·) (hg l) (hh l)⟩
lemma slMem(P:B.Phys D)(v:B.Decor d):slp B D∈attributes P v:=⟨fun _ t=>t.2.1,fun _=>continuous_snd.fst,fun _=>rfl⟩
lemma coordMem(P:B.Phys D)(v:B.Decor d)(j:Fin d):(fun l=>vec D v l j)∈attributes P v:=⟨fun _ t=>t.1 j,fun _=>(continuous_apply j).comp continuous_fst,fun _=>rfl⟩
def observable(P:B.Phys D)(r:F3)(g:Lv B D->ℝ):Idx->ℝ:=B.cls fun p=>if h:B.live D (B.rAt p r) then
  P.spd (B.rAt p r)*g ⟨B.rAt p r,h⟩ else 0
def rate(P:B.Phys D)(r:F3)(g:Lv B D->ℝ):ℝ:=jac P.A*spatialMean (observable P r g)
def totalIntensity(P:B.Phys D)(g:Lv B D->ℝ):ℝ:=∑ r:F3,rate P r g
section
variable(hg:P.Geom){g:Lv B D->ℝ}{f:F3->Ft d->ℝ}(h:∀l:Lv B D,g l=f (B.role l.val) (P.feature v l.val))(r:F3)
include hg g f h r
lemma observableEq:
  observable P r g=P.liveFld v r (sclFt (f r)):=by
 unfold observable Phys.liveFld
 congr 1
 funext p
 split
 next hl =>
  rw[h,scale_feature hg]
  simp[B.roleAt]
 rfl
lemma rtEq:
  rate P r g=intensity P v r (f r):=by
 rw[rate,observableEq hg h,intensity]
end
lemma rtLim(hg:P.Geom)(hv:P.Gen v)
  {g:Lv B D->ℝ}(h:g∈attributes P v)(r:F3):
  LimF (fun n:ℕ=>jac P.A*rectangle (observable P r g) true true n n)
   atTop (𝓝 (rate P r g)):=by
 let⟨f,hf,he⟩:=h
 let⟨c,hc,_⟩:=hv.flags r _ (contSclFt (hf r))
 rw[rate,observableEq hg he,meanVal hc.1]
 apply Filter.Tendsto.const_mul
 apply Metric.tendsto_nhds.mpr
 intro ε hε
 let⟨m,hm⟩:=hc.1 true true ε hε
 filter_upwards[evGe m] with n hn
 rw[Real.dist_eq]
 exact hm n hn n hn
lemma observableAdd(P:B.Phys D)(r:F3)(g u:Lv B D->ℝ):
  observable P r (g+u)=observable P r g+observable P r u:=by
 funext p
 simp[observable,cls,Pi.add_apply,mul_add]
 split
 ·split <;> simp
 simp
lemma observableSmul(P:B.Phys D)(r:F3)(g:Lv B D->ℝ)(c:ℝ):
  observable P r (c•g)=c•observable P r g:=by
 funext p
 simp only[observable,cls,Pi.smul_apply,smEqMul]
 split
 ·split <;> simp[mul_left_comm]
 simp
section
variable(hg:P.Geom)(hv:P.Gen v)
include hg hv
lemma rtSmul(r:F3)
  {g:Lv B D->ℝ}(h:g∈attributes P v)(c:ℝ):
  rate P r (c•g)=c*rate P r g:=by
 refine tendsto_nhds_unique (rtLim hg hv ((attributes P v).smul_mem h c) r) ?_
 simpa[observableSmul,rectangle,Pi.smul_apply,smEqMul,←mul_expect,
  mul_left_comm (jac P.A) c] using(rtLim hg hv h r).const_mul c
lemma rtNn(r:F3)
  {g:Lv B D->ℝ}(h:g∈attributes P v)(hn:∀l,0<=g l):
  0<=rate P r g:=by
 apply ge_of_tendsto' (rtLim hg hv h r)
 intro n
 apply mulNN (jacPos _).le
 apply expect_nonneg
 intro b _
 apply expect_nonneg
 intro i _
 unfold observable cls
 split
 ·dsimp only
  split
  ·exact mulNN (hg.spdPos _).le (hn _)
  exact le_rfl
 exact le_rfl
lemma faithful:
  First.Faithful (attributes P v) (totalIntensity P):=by
 constructor
 ·intro f hf g hg'
  rw[totalIntensity,totalIntensity,totalIntensity,←sum_add_distrib]
  exact sumExt rfl fun r _=>(by
   refine tendsto_nhds_unique (rtLim hg hv ((attributes P v).add_mem hf hg') r) ?_
   simpa only[observableAdd,rectangle,Pi.add_apply,expect_add_distrib,mul_add] using
    (rtLim hg hv hf r).add (rtLim hg hv hg' r))
 ·intro c f hf
  rw[totalIntensity,totalIntensity,mul_sum]
  exact sumExt rfl fun r _=>rtSmul hg hv r hf c
 intro g h hn
 obtain⟨l,hl⟩:=Function.ne_iff.mp hn
 have hh:∀j,0<=(g*g) j:=fun j=>mul_self_nonneg (g j)
 apply sum_pos' (fun r _=>rtNn hg hv r ((attributes P v).mul_mem h h) hh)
 obtain⟨f,hf,he⟩:=h
 have he' (j:Lv B D):(g*g) j =
   (fun r t=>(f r t)^2) (B.role j.val) (P.feature v j.val):=by
  simp only[Pi.mul_apply,he,sq]
 refine⟨B.role l.val,mem_univ _,?_⟩
 rw[rtEq (f:=fun r t=>(f r t)^2) hg he']
 apply intensityPos hg hv ((hf _).pow 2) (fun _=>sqNN _) rfl l.property
 rw[Pi.pow_apply,←he]
 exact sq_pos_of_ne_zero hl
lemma attributeBd
  {g:Lv B D->ℝ} (h:g∈attributes P v):
  ∃C:ℝ,0<C∧∀l,|g l|<=C:=by
 obtain⟨f,hf,he⟩:=h
 choose C hC hc using fun r=>attrBd hg hv (hf r)
 refine⟨∑ r,C r,sum_pos (fun r _=>hC r) univ_nonempty,fun l=>?_⟩
 rw[he]
 exact(hc _ _ l.property).trans (single_le_sum (fun r _=>(hC r).le) (mem_univ _))
end
def byRole(r:F3)(g:Lv B D->ℝ)(l:Lv B D):ℝ:=if B.role l.val=r then g l else 0
lemma byRoleMem(r:F3){g:Lv B D->ℝ}(h:g∈attributes P v):
  byRole r g∈attributes P v:=by
 obtain⟨f,hf,he⟩:=h
 refine⟨fun s t=>if s=r then f s t else 0,fun s=>?_,fun l=>?_⟩
 ·by_cases hs:s=r
  ·simpa[if_pos hs] using hf s
  simp[if_neg hs]
  exact continuous_const
 rw[byRole,he]
lemma intensityByRole(P:B.Phys D)(r:F3)(g:Lv B D->ℝ):
  totalIntensity P (byRole r g)=rate P r g:=by
 unfold totalIntensity
 rw[sum_eq_single r]
 ·have he:observable P r (byRole r g)=observable P r g:=by
   unfold observable
   simp only[byRole,B.roleAt,if_true]
  rw[rate,rate,he]
 ·intro s _ hs
  have he:observable P s (byRole r g)=0:=by
   funext p
   simp[observable,byRole,cls,B.roleAt,hs]
  have hm:spatialMean 0=0:=by
   apply meanVal
   intro u v ε hε
   exact⟨0,fun i _ j _=>by simpa[rectangle] using hε⟩
  rw[rate,he,hm,mul_zero]
 ·exact fun h=>(h (mem_univ _)).elim
end RC.FR.Sweep
end

section
open Finset MeasureTheory
open scoped Classical
namespace RC.FR.Section
open Moment Transverse
section
variable{ρ m h:ℝ}{p q:RP}
lemma footIdentity(m h:ℝ):
  (foot m h)^2+(m*foot m h+h)^2=rad2 m h:=by
 unfold foot rad2
 field_simp
 ring
lemma lineOff(ρ m h x:ℝ) (hx:x ∉ Metric.closedBall (0:ℝ) (|ρ|+1)):
  weight ρ (x,m*x+h)=0:=by
 rw[Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,not_le] at hx
 unfold weight
 apply max_eq_left
 dsimp only
 by_contra! hz
 have hh:=(diskBds (ρ:=ρ) (z:=(x,m*x+h)) hz).1
 dsimp only at hh
 linarith
def linePair(ρ m h:ℝ)(p q:RP):=∫ x:ℝ,weight ρ (x,m*x+h)*p.eval x*q.eval x
lemma pairCont(ρ m h:ℝ)(p q:RP):Cts (fun x:ℝ=>weight ρ (x,m*x+h)*p.eval x*q.eval x):=(((contWt ρ).comp (show Cts (fun x:ℝ=>(x,m*x+h)) from by fun_prop)).mul
  p.continuous).mul q.continuous
lemma pairIntegrable(ρ m h:ℝ) (p q:RP):
  Integrable (fun x:ℝ=>weight ρ (x,m*x+h)*p.eval x*q.eval x) volume:=by
 apply(pairCont ρ m h p q).integrable_of_hasCompactSupport
 apply HasCompactSupport.of_support_subset_isCompact
  (isCompact_closedBall 0 (|ρ|+1))
 intro x hx
 by_contra he
 exact hx (by dsimp only;rw[lineOff ρ m h x he,zero_mul,zero_mul])
lemma linePairNn(ρ m h:ℝ) (p:RP):0<=linePair ρ m h p p:=by
 apply integral_nonneg
 intro x
 dsimp only[Pi.zero_apply]
 rw[mul_assoc,←sq]
 exact mulNN (weight_nonneg _ _) (sqNN _)
lemma linePairPos(hh:rad2 m h<ρ^2) (hp:p≠0):0<linePair ρ m h p p:=by
 obtain⟨x,hx,hr⟩:∃x,(x,m*x+h)∈disk ρ∧p.eval x≠0:=by
  let S:={x:ℝ | (x,m*x+h)∈disk ρ}
  have ho:IsOpen S:=(openDisk ρ).preimage (show Cts (fun x:ℝ=>(x,m*x+h))
   from by fun_prop)
  have he:foot m h∈S:=by
   change 0<ρ^2-(foot m h)^2-(m*foot m h+h)^2
   linarith only[footIdentity m h,hh]
  by_contra! h'
  apply hp
  apply Polynomial.eq_zero_of_infinite_isRoot
  exact(infinite_of_mem_nhds _ (ho.mem_nhds he)).mono fun x hx=>h' x hx
 apply integral_pos_of_integrable_nonneg_nonzero (pairCont _ _ _ _ _)
  (pairIntegrable _ _ _ _ _) _ (x:=x)
 ·rw[mul_assoc,←sq]
  exact(mul_pos (weight_pos hx) (sq_pos_of_ne_zero hr)).ne'
 ·intro y
  dsimp only[Pi.zero_apply]
  rw[mul_assoc,←sq]
  exact mulNN (weight_nonneg _ _) (sqNN _)
lemma sqVia(ρ m h:ℝ)(p:RP):viaQ (weight ρ) m h (p^2)=linePair ρ m h p p:=by simp[viaQ,linePair,Polynomial.eval_mul,sq,mul_assoc]
lemma projectedVia(ρ m h:ℝ)(P:Poly)(q:RP):viaQ (wtd ρ P) m h q=linePair ρ m h (line m h P) q:=by simp[viaQ,linePair,wtd,lineEval]
lemma linePairComm(ρ m h:ℝ)(p q:RP):
  linePair ρ m h p q=linePair ρ m h q p:=by
 apply integral_congr_ae
 exact Filter.Eventually.of_forall fun _=>mul_right_comm _ _ _
lemma linePairAdd(ρ m h:ℝ) (p q u:RP):
  linePair ρ m h (p+q) u=linePair ρ m h p u+linePair ρ m h q u:=by
 simp[linePair,Polynomial.eval_add,mul_add,add_mul]
 exact integral_add (pairIntegrable _ _ _ _ _) (pairIntegrable _ _ _ _ _)
lemma linePairSmul(ρ m h z:ℝ)(p q:RP):
  linePair ρ m h (z•p) q=z*linePair ρ m h p q:=by
 simp only[linePair,Polynomial.eval_smul,smEqMul,mul_left_comm (weight ρ _) z,mul_assoc]
 exact integral_const_mul _ _
variable{Lbl:Type*}[FinT Lbl]
abbrev Rows(Lbl:Type*):=Lbl->RP
def pairing(ρ:ℝ) (m h:Lbl->ℝ):Rows Lbl →ₗ[ℝ] Module.Dual ℝ (Rows Lbl) where
 toFun p:=
  {toFun:=fun q=>∑ i,linePair ρ (m i) (h i) (q i) (p i)
   map_add':=by
    intro q u
    simp only[Pi.add_apply,linePairAdd,sum_add_distrib]
   map_smul':=by
    intro z q
    simp only[Pi.smul_apply,linePairSmul,←mul_sum,RingHom.id_apply,smEqMul]}
 map_add':=by
  intro p q
  apply LinearMap.ext
  intro u
  change(∑ i,linePair ρ (m i) (h i) (u i) (p i+q i)) =
   (∑ i,linePair ρ (m i) (h i) (u i) (p i))+∑ i,linePair ρ (m i) (h i) (u i) (q i)
  rw[←sum_add_distrib]
  refine sumExt rfl fun i _=>?_
  rw[linePairComm,linePairAdd,linePairComm _ _ _ (p i),linePairComm _ _ _ (q i)]
 map_smul':=by
  intro z p
  apply LinearMap.ext
  intro u
  change(∑ i,linePair ρ (m i) (h i) (u i) (z•p i)) =
   z*∑ i,linePair ρ (m i) (h i) (u i) (p i)
  rw[mul_sum]
  refine sumExt rfl fun i _=>?_
  rw[linePairComm,linePairSmul,linePairComm]
lemma pairingPos{m h:Lbl->ℝ} (hh:∀i,rad2 (m i) (h i)<ρ^2)
  {q:Rows Lbl} (hq:q≠0):0<pairing ρ m h q q:=by
 obtain⟨i,hi⟩:=Function.ne_iff.mp hq
 exact sum_pos' (fun j _=>linePairNn ρ (m j) (h j) (q j))
  ⟨i,mem_univ i,linePairPos (hh i) hi⟩
def restrictedPair(ρ:ℝ)(m h:Lbl->ℝ)(V:Submodule ℝ (Rows Lbl)):V →ₗ[ℝ] Module.Dual ℝ V where
 toFun p:=(pairing ρ m h p.val).domRestrict V
 map_add':=by intro p q;ext;simp
 map_smul':=by intro z p;ext;simp
lemma restrictedPairApply(ρ:ℝ)(m h:Lbl->ℝ)(V:Submodule ℝ (Rows Lbl))(p u:V):
  restrictedPair ρ m h V p u=pairing ρ m h p.val u.val:=rfl
set_option maxHeartbeats 1000000 in
lemma projection{m h:Lbl->ℝ} (hh:∀i,rad2 (m i) (h i)<ρ^2)
  (V:Submodule ℝ (Rows Lbl)) [FiniteDimensional ℝ V] (q:Rows Lbl):
  ∃p∈V,∀u∈V,pairing ρ m h (q-p) u=0:=by
 have hs:Function.Surjective (restrictedPair ρ m h V):=by
  have hfin:Module.finrank ℝ V=Module.finrank ℝ (Module.Dual ℝ V):=
   (Subspace.dual_finrank_eq (K:=ℝ) (V:=V)).symm
  apply(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
  rw[←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro p hp
  apply Subtype.ext
  change p.val=0
  by_contra hn
  have hz:pairing ρ m h p.val p.val=0:=by
   have h0:=DFunLike.congr_fun hp p
   rw[restrictedPairApply,LinearMap.zero_apply] at h0
   exact h0
  exact(pairingPos hh hn).ne' hz
 obtain⟨p,hp⟩:=hs ((pairing ρ m h q).domRestrict V)
 refine⟨p.val,p.property,fun u hu=>?_⟩
 have h1:=DFunLike.congr_fun hp ⟨u,hu⟩
 rw[restrictedPairApply,LinearMap.domRestrict_apply] at h1
 rw[map_sub,LinearMap.sub_apply,sub_eq_zero]
 exact h1.symm
end
section
variable{Sit Lbl σ:Type*}[FinT σ]{m h:Lbl->ℝ}
  {v:Lbl->σ->ℝ}{a:Sit->F3->Lbl}{X:Sit->R2}{d:ℕ}
lemma projZero(b:σ->ℝ):proj b 0=0:=by simp[proj]
lemma projAdd(b:σ->ℝ)(G H:σ->Poly):proj b (G+H)=proj b G+proj b H:=by simp[proj,Pi.add_apply,mul_add,sum_add_distrib]
lemma projSmul(b:σ->ℝ)(z:ℝ)(G:σ->Poly):
  proj b (z•G)=MvPolynomial.C z*proj b G:=by
 simp[proj,Pi.smul_apply,←MvPolynomial.C_mul',mul_sum]
 exact sumExt rfl fun _ _=>mul_left_comm _ _ _
lemma iterZero(l:ℝ)(n:ℕ):(dSl l)^[n] 0=0:=by induction n with
 | zero=>rfl
 | succ n ih=>rw[Function.iterate_succ_apply',ih];simp[dSl]
lemma iterAdd(l:ℝ) (n:ℕ) (p q:Poly):
  (dSl l)^[n] (p+q)=(dSl l)^[n] p+(dSl l)^[n] q:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp[Function.iterate_succ_apply',ih,dSlAdd]
lemma iterSmul(l:ℝ) (n:ℕ) (z:ℝ) (p:Poly):
  (dSl l)^[n] (MvPolynomial.C z*p)=MvPolynomial.C z*(dSl l)^[n] p:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp[Function.iterate_succ_apply',ih,dSl_CMul]
def images(m h:Lbl->ℝ) (v:Lbl->σ->ℝ) (d:ℕ):
  Submodule ℝ (Rows Lbl) where
 carrier:={q | ∃G:σ->Poly,(∀j,(G j).totalDegree<=d+1) ∧
  (∀i,(dSl (m i))^[d+1] (proj (v i) G)=0) ∧
  ∀i,line (m i) (h i) (proj (v i) G)=q i}
 zero_mem':= (by
  refine⟨0,?_,?_,?_⟩
  ·intro j
   simp
  ·intro i
   rw[projZero,iterZero]
  ·intro i
   rw[projZero,map_zero]
   rfl)
 ; add_mem':=by
  rintro p q ⟨G,hG,hd,he⟩ ⟨H,hH,hu,hf⟩
  refine⟨G+H,?_,?_,?_⟩
  ·exact fun j=>(MvPolynomial.totalDegree_add _ _).trans (max_le (hG j) (hH j))
  ·intro i
   rw[projAdd,iterAdd,hd i,hu i,add_zero]
  ·intro i
   rw[projAdd,map_add,he,hf]
   rfl
 smul_mem':=by
  rintro z p ⟨G,hG,hd,he⟩
  refine⟨z•G,?_,?_,?_⟩
  ·exact fun j=>(MvPolynomial.totalDegree_smul_le _ _).trans (hG j)
  ·intro i
   rw[projSmul,iterSmul,hd i,mul_zero]
  ·intro i
   rw[projSmul,map_mul,he]
   simp only[line,MvPolynomial.eval₂Hom_C,Polynomial.C_mul',Pi.smul_apply]
lemma imagesDeg{p:Rows Lbl}(hp:p∈images m h v d)(i:Lbl):
  (p i).natDegree<=d:=by
 obtain⟨G,_,hd,he⟩:=hp
 rw[←he]
 exact lineDeg (hd i) _
lemma imagesFin[FinT Lbl](m h:Lbl->ℝ)(v:Lbl->σ->ℝ)(d:ℕ):
  FiniteDimensional ℝ (images m h v d):=by
 let T:(images m h v d) →ₗ[ℝ](Lbl->Fin (d+1)->ℝ):=
  {toFun:=fun p i j=>(p.val i).coeff j
   map_add':=by intro p q;funext i j;simp
   map_smul':=by intro z p;funext i j;simp}
 apply FiniteDimensional.of_injective T
 intro p q he
 apply Subtype.ext
 funext i
 apply Polynomial.ext
 intro j
 by_cases hj:j<d+1
 ·exact congrFun (congrFun he i) ⟨j,hj⟩
 ·have hl:d<j:=by omega
  rw[Polynomial.coeff_eq_zero_of_natDegree_lt ((imagesDeg p.property i).trans_lt hl),
   Polynomial.coeff_eq_zero_of_natDegree_lt ((imagesDeg q.property i).trans_lt hl)]
def Valid(a:Sit->F3->Lbl)(X:Sit->R2)(m:Lbl->ℝ)
  (q:Rows Lbl):Prop:=Compatible a m fun e r=>(q (a e r)).eval (X e).1
lemma imagesRepresent{p:Rows Lbl} (hp:p∈images m h v d) (hd:d<=2):
  Slope.Represents m h v d 3 (fun i x=>(p i).eval x):=by
 obtain⟨G,hG,hu,he⟩:=hp
 have hh:(fun i x=>(p i).eval x) =
   (fun i x=>value (proj (v i) G) (x,m i*x+h i)):=by
  funext i x
  rw[←he,lineEval]
 rw[hh]
 exact (⟨fun r i=>component (proj (v i) G) r,fun _ _ _=>compDeg _ _,
   fun r _ k=>projCoeffMem _ _ r k,fun _ _ hr i=>evalVanish (hu i) hr,
   fun _ _ hr i=>derivVanish (hu i) hr,fun i _ =>
    valExpand ((radialDeg _).trans (degProj (fun j=>(hG j).trans (by omega)) (v i))) _ _⟩)
lemma Valid.sub{p q:Rows Lbl} (hp:Valid a X m p) (hq:Valid a X m q):
  Valid a X m (p-q):=by
 intro e
 have hh:(fun r=>((p-q) (a e r)).eval (X e).1) =
   (fun r=>(p (a e r)).eval (X e).1)-(fun r=>(q (a e r)).eval (X e).1):=by
  funext r
  simp
 dsimp only
 rw[hh,map_sub,hp e,hq e,sub_zero]
lemma Valid.smul{p:Rows Lbl} (hp:Valid a X m p) (z:ℝ):
  Valid a X m (z•p):=by
 intro e
 have hh:(fun r=>((z•p) (a e r)).eval (X e).1) =
   z•(fun r=>(p (a e r)).eval (X e).1):=by
  funext r
  simp
 dsimp only
 rw[hh,map_smul,hp e,smul_zero]
end
section
variable{Sit Lbl σ:Type*}[FinT σ]{m h:Lbl->ℝ}
  {v:Lbl->σ->ℝ}{a:Sit->F3->Lbl}{X:Sit->R2}{d:ℕ}
def lin(f g:ℝ):RP:=Polynomial.C f+Polynomial.C g*Polynomial.X
def quad(f g k:ℝ):RP:=lin f g+Polynomial.C k*Polynomial.X^2
lemma linDeg(f g:ℝ):(lin f g).natDegree<=1:=by
 apply(Polynomial.natDegree_add_le _ _).trans
 refine max_le (by simp) ?_
 exact(Polynomial.natDegree_mul_le).trans (by simp)
lemma linEval(f g x:ℝ):(lin f g).eval x=f+g*x:=by simp[lin]
lemma quadEval(f g k x:ℝ):(quad f g k).eval x=f+g*x+k*x^2:=by simp[quad,linEval]
lemma unrepresented
  (hn:¬Slope.AffineRepresented a X m h v 3∨¬Slope.QuadRepresented a X m h v 3):
  ∃d∈({1,2}:Fset ℕ),∃q:Rows Lbl,Valid a X m q ∧
   (∀i,(q i).natDegree<=d)∧q ∉ images m h v d:=by
 rcases hn with ha | hq
 ·unfold Slope.AffineRepresented at ha
  push Not at ha
  obtain⟨f,g,hs,hu⟩:=ha
  refine⟨1,by simp,fun i=>lin (f i) (g i),?_,fun _=>linDeg _ _,?_⟩
  ·simpa only[Valid,linEval,AffineSection] using hs
  ·intro he
   apply hu
   simpa only[linEval] using imagesRepresent he (by decide)
 ·unfold Slope.QuadRepresented at hq
  push Not at hq
  obtain⟨f,g,k,hs,hu⟩:=hq
  refine⟨2,by simp,fun i=>quad (f i) (g i) (k i),?_,fun _=>(by
   apply(Polynomial.natDegree_add_le _ _).trans
   refine max_le ((linDeg _ _).trans (by decide)) ?_
   exact(Polynomial.natDegree_mul_le).trans (by simp)),?_⟩
  ·simpa only[Valid,quadEval,QuadSection] using hs
  ·intro he
   apply hu
   simpa only[quadEval] using imagesRepresent he (by decide)
variable[FinT Lbl]{ρ:ℝ}
def Perpendicular(ρ:ℝ)(m h:Lbl->ℝ)(v:Lbl->σ->ℝ)
  (d:ℕ)(q:Rows Lbl):Prop:=∀p∈images m h v d,pairing ρ m h q p=0
lemma Perpendicular.smul{q:Rows Lbl}(hp:Perpendicular ρ m h v d q)(z:ℝ):
  Perpendicular ρ m h v d (z•q):=by
 intro p h'
 rw[map_smul,LinearMap.smul_apply,hp p h',smul_zero]
lemma Perpendicular.along{q:Rows Lbl} (hp:Perpendicular ρ m h v d q)
  (G:σ->Poly) (hG:∀j,(G j).totalDegree<=d+1)
  (hd:∀i,(dSl (m i))^[d+1] (proj (v i) G)=0):
  ∑ i,viaQ (wtd ρ (proj (v i) G)) (m i) (h i) (q i)=0:=by
 simp_rw [projectedVia]
 exact hp (fun i=>line (m i) (h i) (proj (v i) G)) ⟨G,hG,hd,fun _=>rfl⟩
lemma perpendicularSolution(hi:Inc a X m h) (hh:∀i,rad2 (m i) (h i)<ρ^2)
  (hv:∀j,(fun i=>v i j)∈redrawings a m)
  (hn:¬Slope.AffineRepresented a X m h v 3∨¬Slope.QuadRepresented a X m h v 3):
  ∃d∈({1,2}:Fset ℕ),∃q:Rows Lbl,Valid a X m q ∧
   (∀i,(q i).natDegree<=d)∧Perpendicular ρ m h v d q∧q≠0:=by
 obtain⟨d,hd,q,hs,hq,hu⟩:=unrepresented hn
 let _:=imagesFin m h v d
 obtain⟨p,hp,he⟩:=projection hh (images m h v d) q
 refine⟨d,hd,q-p,hs.sub ((by
  obtain⟨G,_,_,he⟩:=hp
  intro e
  have hw:(∑ j,value (G j) (X e)•(fun i=>v i j))∈redrawings a m:=
   Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (hv j)
  have hh:(fun r=>(p (a e r)).eval (X e).1) =
    (∑ j,value (G j) (X e)•(fun i=>v i j))∘a e:=by
   funext r
   rw[←he,lineEval,←hi e r,Prod.mk.eta,valProj,Function.comp_apply,Finset.sum_apply]
   exact sumExt rfl fun j _=>mul_comm _ _
  dsimp only
  rw[hh]
  exact(redrawIff.mp hw) e)),?_,he,sub_ne_zero.mpr ?_⟩
 ·intro i
  exact Polynomial.natDegree_sub_le _ _ |>.trans (max_le (hq i) (imagesDeg hp i))
 ·exact fun hz=>hu (hz.symm ▸ hp)
def Saturated(q:Rows Lbl):Prop:=∃i,∃j:F3,|(q i).coeff j.val|=1
lemma normalize{q:Rows Lbl} (hd:∀i,(q i).natDegree<=2) (hq:q≠0):
  ∃z:ℝ,(∀i,Bdd 1 ((z•q) i))∧Saturated (z•q):=by
 have⟨i,hi⟩:=Function.ne_iff.mp hq
 let f:Lbl × F3->ℝ:=fun w=>|(q w.1).coeff w.2.val|
 let j:F3:=⟨(q i).natDegree,Nat.lt_succ_iff.mpr (hd i)⟩
 have hp:0<f (i,j):=abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hi)
 have⟨w,_,hw⟩:=(univ:Fset (Lbl × F3)).exists_max_image f
  ⟨(i,j),mem_univ _⟩
 have hs:0<f w:=hp.trans_le (hw _ (mem_univ _))
 refine⟨(f w)⁻¹,?_,w.1,w.2,?_⟩
 ·intro l
  refine⟨(Polynomial.natDegree_smul_le _ _).trans (hd l),fun k hk=>?_⟩
  rw[Pi.smul_apply,Polynomial.coeff_smul,smEqMul,abs_mul,
   absOfPos (inv_pos.mpr hs),inv_mul_le_iff₀ hs,mul_one]
  exact hw (l,⟨k,Nat.lt_succ_iff.mpr hk⟩) (mem_univ _)
 ·rw[Pi.smul_apply,Polynomial.coeff_smul,smEqMul,abs_mul,
   absOfPos (inv_pos.mpr hs)]
  exact inv_mul_cancel₀ hs.ne'
end
section
lemma posMin{E:Type*}[TopologicalSpace E]{S:Set E}
  (hs:IsCompact S)(f:E->ℝ)(hf:Cts f)
  (hp:∀x∈S,0<f x):∃ε:ℝ,0<ε∧∀x∈S,ε<=f x:=by
 by_cases hn:S.Nonempty
 ·obtain⟨x,hx,hu⟩:=hs.exists_isMinOn hn hf.continuousOn
  exact⟨f x,hp x hx,fun _ hy=>hu hy⟩
 ·exact⟨1,one_pos,fun y hy=>(hn ⟨y,hy⟩).elim⟩
def expand(c:Coeffs 1):RP:=∑ j:F3,Polynomial.C (c.val j)*Polynomial.X^j.val
lemma expand_eval(c:Coeffs 1)(x:ℝ):(expand c).eval x=polyval c x:=by simp[expand,polyval,Polynomial.eval_finsetSum]
lemma expandDeg(c:Coeffs 1):(expand c).natDegree<=2:=by
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro j _
 apply Polynomial.natDegree_mul_le.trans
 simpa
  using Nat.le_of_lt_succ j.isLt
lemma expandCoeff(c:Coeffs 1)(j:F3):(expand c).coeff j.val=c.val j:=by
 unfold expand
 rw[Polynomial.finsetSum_coeff]
 simp[Fin.val_inj]
abbrev Samples:=Coeffs 1×(F3->ℝ)
def amplitude(s:Samples):=max |polyval s.1 (s.2 0)| (max |polyval s.1 (s.2 1)| |polyval s.1 (s.2 2)|)
lemma amplitudeCont:Cts amplitude:=by
 have hh (j:F3):Cts (fun w:Samples=>|polyval w.1 (w.2 j)|):=
  ((contPolyval 1).comp
   (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))).abs
 exact(hh 0).max ((hh 1).max (hh 2))
lemma amplitudePos(s:Samples)(hc:‖s.1.val‖=1)
  (h₁:s.2 0<s.2 1)(h₂:s.2 1<s.2 2):0<amplitude s:=by
 by_contra! hh
 simp only[amplitude,max_le_iff,abs_nonpos_iff] at hh
 have hinj:Inj s.2:=by
  intro i j he
  fin_cases i <;> fin_cases j <;> norm_num at he ⊢ <;> linarith!
 have he:expand s.1=0:=by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj
  ·intro i
   rw[expand_eval]
   fin_cases i
   ·exact hh.1
   ·exact hh.2.1
   ·exact hh.2.2
  ·rw[Fintype.card_fin]
   exact Nat.lt_succ_iff.mpr (expandDeg _)
 have hz:s.1.val=0:=by
  funext j
  rw[←expandCoeff,he,Polynomial.coeff_zero]
  rfl
 rw[hz,norm_zero] at hc
 exact zero_ne_one hc
lemma threeSamples{t:ℝ}(ht:0<t):
  ∃b:ℝ,0<b∧∀p:RP,Bdd 1 p->∀j:F3,|p.coeff j.val|=1 ->
   ∀x y z:ℝ,|x|<=2->|y|<=2->|z|<=2 ->t<=y-x ->t<=z-y ->
    b<=|p.eval x|∨b<=|p.eval y|∨b<=|p.eval z|:=by
 let S:=(Set.univ:Set (Coeffs 1)) ×ˢ Metric.closedBall (0:F3->ℝ) 2
 let K:=S∩{s:Samples | ‖s.1.val‖=1∧t<=s.2 1-s.2 0∧t<=s.2 2-s.2 1}
 have hk:IsCompact K:=by
  apply(isCompact_univ.prod (isCompact_closedBall _ _)).inter_right
  have hh (i j:F3):IsClosed {s:Samples | t<=s.2 i-s.2 j}:=
   isClosed_le continuous_const (by fun_prop)
  exact(isClosed_eq (by fun_prop) continuous_const).inter ((hh 1 0).inter (hh 2 1))
 obtain⟨b,hb,hu⟩:=posMin hk amplitude amplitudeCont (fun s hs =>
  amplitudePos s hs.2.1 (sub_pos.mp (ht.trans_le hs.2.2.1))
   (sub_pos.mp (ht.trans_le hs.2.2.2)))
 refine⟨b,hb,fun p hp j hj x y z hx hy hz h₁ h₂=>?_⟩
 have he:![x,y,z]∈Metric.closedBall (0:F3->ℝ) 2:=by
  rw[Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
  intro r
  rw[Real.norm_eq_abs]
  fin_cases r
  ·exact hx
  ·exact hy
  ·exact hz
 have hw:=hu (hp.pack,![x,y,z]) ⟨⟨Set.mem_univ _,he⟩,(by
  apply le_antisymm
  ·simpa only[Metric.mem_closedBall,dist_zero_right] using hp.pack.property
  ·have hh:=norm_le_pi_norm hp.pack.val j
   rw[Real.norm_eq_abs] at hh
   exact hj.symm.le.trans hh),h₁,h₂⟩
 change b<=max |polyval hp.pack x| (max |polyval hp.pack y| |polyval hp.pack z|) at hw
 rwa[le_max_iff,le_max_iff,hp.eval,hp.eval,hp.eval] at hw
end
section
abbrev Param:=Coeffs 1×ℝ×ℝ×ℝ
def integrand(ρ:ℝ)(s:Param)(x:ℝ):=weight ρ (x,s.2.1*x+s.2.2.1)*(polyval s.1 x)^2
def energyAt(ρ:ℝ) (s:Param):=
 ∫ x in Metric.closedBall (0:ℝ) (|ρ|+1),integrand ρ s x
lemma energyAtCont(ρ:ℝ):Cts (energyAt ρ):=
 continuous_parametric_integral_of_continuous ((by
  have hw:Cts (fun w:Param×ℝ =>
    weight ρ (w.2,w.1.2.1*w.2+w.1.2.2.1)):=(contWt ρ).comp
   (show Cts (fun w:Param×ℝ=>(w.2,w.1.2.1*w.2+w.1.2.2.1)) from by fun_prop)
  have he:Cts (fun w:Param×ℝ=>polyval w.1.1 w.2):=
   (contPolyval 1).comp (show Cts (fun w:Param×ℝ=>(w.1.1,w.2))
    from by fun_prop)
  exact hw.mul (he.pow 2))) (isCompact_closedBall _ _)
lemma energyAtEq(ρ:ℝ) (s:Param):
  energyAt ρ s=linePair ρ s.2.1 s.2.2.1 (expand s.1) (expand s.1):=by
 have hh:energyAt ρ s=∫ x:ℝ,integrand ρ s x:=by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  dsimp only[integrand]
  rw[lineOff _ _ _ _ hx,zero_mul]
 rw[hh]
 simp[linePair,integrand,expand_eval,sq,mul_assoc]
lemma packedEnergy(ρ m h x:ℝ){p:RP}(hp:Bdd 1 p):
  energyAt ρ (hp.pack,m,h,x)=viaQ (weight ρ) m h (p^2):=by simp[energyAtEq,sqVia,linePair,expand_eval,hp.eval]
lemma clearancePos(L:ℝ){t:ℝ}(ht:0<t):0<clearance L t:=by
 unfold clearance
 positivity
lemma offset_bound{m h L ρ:ℝ}(hm:|m|<=L)(hh:rad2 m h<ρ^2):
  |h|<=1+ρ^2*(1+L^2):=by
 have h₀:=sq_le_sq' (abs_le.mp hm).1 (abs_le.mp hm).2
 have hx:=(div_lt_iff₀ (by positivity:0<1+m^2)).mp hh
 have hy:ρ^2*(1+m^2)<=ρ^2*(1+L^2):=by gcongr
 rw[abs_le]
 constructor <;> nlinarith
lemma interiorEnergy(ρ L:ℝ) {t b:ℝ} (ht:0 < t) (hb:0 < b):
  ∃η:ℝ,0 < η ∧ ∀m h:ℝ,|m| <= L ->rad2 m h <= ρ^2 - clearance L t ->
   ∀p:RP,Bdd 1 p -> ∀x:ℝ,|x|<=2 ->b <= |p.eval x| ->
   η <= viaQ (weight ρ) m h (p^2):=by
 let S:Set Param:=Set.univ ×ˢ Metric.closedBall (0:ℝ) L ×ˢ
  Metric.closedBall (0:ℝ) (1+ρ^2*(1+L^2)) ×ˢ Metric.closedBall (0:ℝ) 2
 let K:=S ∩ {s:Param | rad2 s.2.1 s.2.2.1 <= ρ^2 - clearance L t ∧
  b <= |polyval s.1 s.2.2.2|}
 have hs:IsCompact S:=isCompact_univ.prod ((isCompact_closedBall _ _).prod
  ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
 have hk:IsCompact K:=by
  have hr:Cts (fun s:Param => rad2 s.2.1 s.2.2.1):=by
   have h1:Cts (fun s:Param => s.2.2.1^2):=by fun_prop
   have h2:Cts (fun s:Param => 1+s.2.1^2):=by fun_prop
   exact h1.div h2 (fun s => (by positivity : (1:ℝ)+s.2.1^2 ≠ 0))
  exact hs.inter_right ((isClosed_le hr continuous_const).inter (isClosed_le continuous_const (((contPolyval 1).comp (show Cts (fun s:Param=>(s.1,s.2.2.2))
    from by fun_prop)).abs)))
 have he:∀s ∈ K,0 < energyAt ρ s:=by
  intro s h
  rw[energyAtEq]
  apply linePairPos (h.2.1.trans_lt (sub_lt_self _ (clearancePos L ht)))
  intro hz
  have hu:=h.2.2
  rw[←expand_eval,hz,Polynomial.eval_zero,abs_zero] at hu
  exact hb.not_ge hu
 let⟨η,hη,hu⟩:=posMin hk (energyAt ρ) (energyAtCont ρ) he
 refine⟨η,hη,fun m h hm hh p hp x hx hv => ?_⟩
 rw[←packedEnergy ρ m h x hp]
 apply hu
 refine⟨⟨Set.mem_univ _,?_,?_,?_⟩,hh,?_⟩
 ·simpa only[Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hm
 ·simpa only[Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using (offset_bound hm (hh.trans_lt (sub_lt_self _ (clearancePos L ht))))
 ·simpa only[Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hx
 ·exact(hp.eval x).symm ▸ hv
end
section
variable{Sit Lbl:Type*}{a:Sit->F3->Lbl}{X:Sit->R2}
  {m h:Lbl->ℝ}{q:Rows Lbl}{L sep ρ t c b:ℝ}{R:ℕ}
def transfer(L sep b:ℝ):=sep*b/(4*L)
section
variable(hL:0<L)(hs:0<sep)(hb:0<b)
include hL hs hb
lemma transferPos:0<transfer L sep b:=by unfold transfer;positivity
lemma transferTwo
  {u v w x y z:ℝ}(hu:sep<=|u|)(hv:|v|<=2*L)(hw:|w|<=2*L)
  (hx:b<=|x|)(he:u*x+v*y+w*z=0):
  transfer L sep b<=|y|∨transfer L sep b<=|z|:=by
 by_contra! hh
 have hh' (l f:ℝ)(hl:|l|<=2*L)(hf:|f|<transfer L sep b):
   |l*f|<sep*b/2:=by
  rw[abs_mul]
  apply lt_of_le_of_lt (mulLeR hl (absNN _))
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left hf (show 0<2*L by positivity))
  unfold transfer
  field_simp
  norm_num
 have hx':sep*b<=|u*x|:=by rw[abs_mul];exact mul_le_mul hu hx hb.le (absNN _)
 rw[show u*x=-(v*y+w*z) by linarith[he],abs_neg] at hx'
 linarith[hx'.trans (abs_add_le _ _),hh' v y hv hh.1,hh' w z hw hh.2]
lemma transferMark
  {u w:F3->ℝ} (hu:∀j,|u j|<=L)
  (hg:∀i j,i≠j->sep<=|u i-u j|) (he:detTest u w=0)
  (r:F3) (hr:b<=|w r|):
  ∃j,r≠j∧transfer L sep b<=|w j|:=by
 have hd (i j:F3):|u i-u j|<=2*L:=
  (abs_sub _ _).trans (by linarith[hu i,hu j])
 rw[detTestEq] at he
 fin_cases r
 ·rcases transferTwo hL hs hb (hg 1 2 (by decide)) (hd 2 0) (hd 0 1) hr he with h | h
  ·exact⟨1,by decide,h⟩
  ·exact⟨2,by decide,h⟩
 ·rcases transferTwo hL hs hb (hg 2 0 (by decide)) (hd 0 1) (hd 1 2)
   (x:=w 1) (y:=w 2) (z:=w 0) hr (by linarith[he]) with h | h
  ·exact⟨2,by decide,h⟩
  ·exact⟨0,by decide,h⟩
 ·rcases transferTwo hL hs hb (hg 0 1 (by decide)) (hd 1 2) (hd 2 0)
   (x:=w 2) (y:=w 0) (z:=w 1) hr (by linarith[he]) with h | h
  ·exact⟨0,by decide,h⟩
  ·exact⟨1,by decide,h⟩
end
def Act(q:Rows Lbl)(b:ℝ)(i:Lbl):Prop:=∃x:ℝ,|x|<=2∧b<=|(q i).eval x|
def largeSites[FinT Sit](a:Sit->F3->Lbl)(X:Sit->R2)
  (q:Rows Lbl)(b:ℝ)(i:Lbl):=Finset.univ.filter fun e=>carries a i e∧b<=|(q i).eval (X e).1|
def actOthers[FinT Lbl](q:Rows Lbl)(b:ℝ)(i:Lbl):=Finset.univ.filter fun j=>i≠j∧Act q b j
def Detects(t b:ℝ):Prop:=∀p:RP,Bdd 1 p->∀j:F3,|p.coeff j.val|=1 ->
  ∀x y z:ℝ,|x|<=2->|y|<=2->|z|<=2->t<=y-x->t<=z-y ->
   b<=|p.eval x|∨b<=|p.eval y|∨b<=|p.eval z|
variable[FinT Sit][FinT Lbl]
namespace Good
variable(H:Good a X m h L sep ρ t c R)
include H
lemma xLe(e:Sit):|(X e).1|<=2:=by
 apply le_of_sq_le_sq _ (by norm_num)
 rw[sq_abs]
 linarith[H.bdd e,sqNN (X e).2]
lemma manySites(ht:0<t) (hd:Detects t b) (hq:∀i,Bdd 1 (q i))
  (hu:Saturated q):
  ∃i,c*R<=((largeSites a X q b i).card:ℝ):=by
 let⟨i,j,hj⟩:=hu
 let f:=foot (m i) (h i)
 refine⟨i,?_⟩
 by_contra! hh
 have low x (hx:|x-f|<=3*t):
   ∃e,|(X e).1-x|<=t∧|(q i).eval (X e).1|<b:=by
  by_contra! hl
  apply(H.rich i x hx).not_gt
  apply lt_of_le_of_lt _ hh
  exact_mod_cast cardLe (show(Finset.univ.filter fun e =>
   carries a i e∧|(X e).1-x|<=t)⊆largeSites a X q b i from by
   intro e he
   let⟨h₁,h₂,h₃⟩:=memFilt.mp he
   exact memFilt.mpr ⟨h₁,h₂,hl e h₃⟩)
 let⟨x,hx,hu⟩:=low (f-3*t) (by rw[abs_le];constructor <;> linarith)
 let⟨y,hy,hv⟩:=low f (by rw[sub_self,abs_zero];positivity)
 let⟨z,hz,hw⟩:=low (f+3*t) (by rw[abs_le];constructor <;> linarith)
 rw[abs_le] at hx hy hz
 exact(hd _ (hq i) j hj _ _ _ (H.xLe x) (H.xLe y) (H.xLe z) (by linarith) (by linarith)).elim
  hu.not_ge (fun h=>h.elim hv.not_ge hw.not_ge)
section
variable(hL:0<L)(hs:0<sep)(hb:0<b)
include hL hs hb
lemma sndAct
  (hq:Valid a X m q) {i:Lbl} {e:Sit} (he:e∈largeSites a X q b i):
  ∃j∈actOthers q (transfer L sep b) i,carries a i e∧carries a j e:=by
 obtain⟨_,⟨r,rfl⟩,hr⟩:=memFilt.mp he
 obtain⟨s,hrs,hv⟩:=transferMark hL hs hb
  (u:=m∘a e) (w:=fun r=>(q (a e r)).eval (X e).1)
  (fun j=>H.slopes (a e j)) (H.sepd e) (hq e) r hr
 exact⟨a e s,memFilt.mpr ⟨mem_univ _,(by
  intro he
  have hh:=H.sepd e r s hrs
  rw[he,sub_self,abs_zero] at hh
  exact hs.not_ge hh),(X e).1,H.xLe e,hv⟩,
  ⟨r,rfl⟩,s,rfl⟩
lemma manyInterior (ht:0<t)
  (hd:Detects t b) (hq:Valid a X m q) (hv:∀i,Bdd 1 (q i)) (hu:Saturated q):
  ∃S:Fset Lbl,2*c*R/5<=(S.card:ℝ) ∧
   ∀i∈S,rad2 (m i) (h i)<=ρ^2-clearance L t∧Act q (transfer L sep b) i:=by
 obtain⟨i,hi⟩:=H.manySites ht hd hv hu
 let A:=actOthers q (transfer L sep b) i
 let E:=Finset.univ.filter fun j=>ρ^2-clearance L t<=rad2 (m j) (h j)
 have he:(E.card:ℝ)<=c*R/10:=H.few
 have ha:((largeSites a X q b i).card:ℝ)<=(A.card:ℝ)*2:=by
  exact_mod_cast (by
   let A:=actOthers q (transfer L sep b) i
   let T (j:Lbl):=Finset.univ.filter fun e=>carries a i e∧carries a j e
   have he:largeSites a X q b i⊆A.biUnion T:=by
    intro e h
    obtain⟨j,hj,hu⟩:=H.sndAct hL hs hb hq h
    exact mem_biUnion.mpr ⟨j,hj,memFilt.mpr ⟨mem_univ _,hu⟩⟩
   apply(cardLe he).trans
   apply card_biUnion_le.trans
   calc
    _<=∑ _j∈A,(2:ℕ):=sumLe fun j hj=>H.pairs i j (memFilt.mp hj).2.1
    _=_:=by rw[sum_const,smEqMul])
 refine⟨A \ E,?_,?_⟩
 ·have hh:A.card<=(A \ E).card+E.card:=by
   exact(cardLe (show A⊆(A \ E)∪E by
    intro j hj
    by_cases h:j∈E
    ·exact memUnR _ h
    ·exact memUnL _ (mem_sdiff.mpr ⟨hj,h⟩))).trans (card_union_le _ _)
  have hh':(A.card:ℝ)<=((A \ E).card:ℝ)+E.card:=by exact_mod_cast hh
  linarith only[hh',he,hi,ha]
 ·intro j hj
  obtain⟨hj,hn⟩:=mem_sdiff.mp hj
  exact⟨(lt_of_not_ge (fun h=>hn (memFilt.mpr ⟨mem_univ _,h⟩))).le,
   (memFilt.mp hj).2.2⟩
end
end Good
end
section
variable{L sep ρ t c:ℝ}
lemma extraction(hL:0<L) (hs:0<sep) (_hρ:0<ρ) (_hρ₁:1<=ρ^2)
  (_hρ₂:ρ^2<=2) (ht:0<t) (_ht':t<=1/2) (hc:0<c):
  ∃ε:ℝ,0<ε ∧
  ∀ {Sit Lbl σ:Type*} [FinT Sit] [FinT Lbl] [FinT σ]
   {a:Sit->F3->Lbl} {X:Sit->R2} {m h:Lbl->ℝ}
   {v:Lbl->σ->ℝ} {R:ℕ},
   Good a X m h L sep ρ t c R ->
   (∀j,(fun i=>v i j)∈redrawings a m) ->
   (¬Slope.AffineRepresented a X m h v 3∨¬Slope.QuadRepresented a X m h v 3) ->
   ∃d∈({1,2}:Fset ℕ),∃q,Witness a X m h v ρ ε R d q:=by
 obtain⟨b,hb,hd⟩:=threeSamples ht
 obtain⟨η,hη,he⟩:=interiorEnergy ρ L ht (transferPos hL hs hb)
 refine⟨2*c*η/5,by positivity,?_⟩
 intro Sit Lbl σ _ _ _ a X m h v R H hv hn
 obtain⟨d,hD,q,hq,hdeg,hp,hB,hU⟩:∃d∈({1,2}:Fset ℕ),∃q:Rows Lbl,Valid a X m q ∧ (∀i,(q i).natDegree<=d)∧Perpendicular ρ m h v d q ∧ (∀i,Bdd 1 (q i))∧Saturated q:=by
  obtain⟨d,hd,q,hs,hq,hu,hn⟩:=perpendicularSolution H.inc H.ins hv hn
  have hd':d<=2:=by simp at hd;omega
  obtain⟨z,hb,hz⟩:=normalize (fun i=>(hq i).trans hd') hn
  exact⟨d,hd,z•q,hs.smul z,fun i=>(Polynomial.natDegree_smul_le _ _).trans (hq i),
   hu.smul z,hb,hz⟩
 refine⟨d,hD,q,hdeg,hB,hq,hp.along,?_⟩
 obtain⟨S,hS,hlarge⟩:=H.manyInterior hL hs hb ht hd hq hB hU
 calc
  2*c*η/5*R=2*c*R/5*η:=by ring
  _<=(S.card:ℝ)*η:=mulLeR hS hη.le
  _=∑ _i∈S,η:=by rw[sum_const,nsmul_eq_mul]
  _<=∑ i∈S,viaQ (weight ρ) (m i) (h i) ((q i)^2):=by
   refine sumLe fun i hi=>?_
   obtain⟨hr,x,hx,hu⟩:=hlarge i hi
   exact he _ _ (H.slopes i) hr _ (hB i) x hx hu
  _<=_:=by
   refine sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _=>?_
   rw[sqVia]
   exact linePairNn _ _ _ _
end
section
variable{Sit Lbl σ:Type*}[FinT σ]{m h:Lbl->ℝ}
  {v:Lbl->σ->ℝ}{a:Sit->F3->Lbl}{X:Sit->R2}
  {I:Fset Lbl}{d R:ℕ}{ρ ε:ℝ}
def extend(I:Fset Lbl)(q:I->RP)(i:Lbl):=if hi:i∈I then q ⟨i,hi⟩ else 0
lemma extendMem(q:I->RP)(i:I):extend I q i.val=q i:=by simp[extend]
lemma extendSum(q:I->RP)(f:Lbl->RP->ℝ):
  ∑ i∈I,f i (extend I q i)=∑ i:I,f i.val (q i):=by
 rw[←sum_attach I (fun i=>f i (extend I q i))]
 simp only[extendMem,attach_eq_univ]
structure Lifted(I:Fset Lbl) (a:Sit->F3->Lbl) (X:Sit->R2)
  (m h:Lbl->ℝ) (v:Lbl->σ->ℝ) (ρ ε:ℝ) (R d:ℕ)
  (q:Lbl->RP):Prop where
 degree:∀i,(q i).natDegree<=d
 bdd:∀i,Bdd 1 (q i)
 outside:∀i ∉ I,q i=0
 compatible:Compatible a m fun e r=>(q (a e r)).eval (X e).1
 orthogonal:∀G:σ->Poly,(∀j,(G j).totalDegree<=d+1) ->
  (∀i∈I,(dSl (m i))^[d+1] (proj (v i) G)=0) ->
  ∑ i∈I,viaQ (wtd ρ (proj (v i) G)) (m i) (h i) (q i)=0
 energy:ε*R<=∑ i∈I,viaQ (weight ρ) (m i) (h i) ((q i)^2)
lemma Witness.lift{roles:Sit->F3->I} {q:I->RP}
  (H:Witness roles X (fun i=>m i.val) (fun i=>h i.val) (fun i=>v i.val) ρ ε R d q):
  Lifted I (fun e r=>(roles e r).val) X m h v ρ ε R d (extend I q):=by
 constructor
 ·intro i
  by_cases hi:i∈I
  ·exact(extendMem q ⟨i,hi⟩).symm ▸ H.degree ⟨i,hi⟩
  ·simp[extend,hi]
 ·intro i
  by_cases hi:i∈I
  ·rw[extend,dif_pos hi]
   exact H.bdd ⟨i,hi⟩
  ·simp[extend,hi,Bdd]
 ·intro i hi
  rw[extend,dif_neg hi]
 ·intro e
  dsimp only
  simp_rw [extendMem]
  exact H.compatible e
 ·intro G hG hd
  rw[extendSum q (fun i p=>viaQ (wtd ρ (proj (v i) G)) (m i) (h i) p)]
  exact H.orthogonal G hG (fun i=>hd _ i.property)
 ·rw[extendSum q (fun i p=>viaQ (weight ρ) (m i) (h i) (p^2))]
  exact H.energy
end
end RC.FR.Section
end

section
open Filter Topology MeasureTheory Finset
open scoped Classical
namespace RC.FR.Sweep
section
open Arrays Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
namespace Cut
variable(A:Cut P G){ε:ℝ}{k:ℕ}
def liveRoles(w:Vw)(p:A.mks w)(r:F3):Lv B D:=liveRole P ⟨p.val,A.selectedLive w p⟩ r
def Fails(w:Vw) (v:B.Decor d):Prop:=
 ¬Slope.AffineRepresented (A.role w) (A.X w) (A.m w) (A.h w) (A.feat w v) 3 ∨
 ¬Slope.QuadRepresented (A.role w) (A.X w) (A.m w) (A.h w) (A.feat w v) 3
def Solves(w:Vw) (v:B.Decor d) (ε:ℝ) (R k:ℕ)
  (Q:Lv B D->RP):=
 Section.Lifted (A.window w) (A.liveRoles w) (A.X w) (slp B D) (w.height P)
  (vec D v) A.ρ ε R k Q
lemma finRedraw(w:Vw) (hv:B.Redraws D v) (j:Fin d):
  (fun l=>A.feat w v l j)∈redrawings (A.role w) (A.m w):=by
 rw[redrawIff]
 intro p
 exact hv p.val (A.selectedLive w p) j
lemma liftSolution{q:A.keep w->RP}
  (H:Section.Witness (A.role w) (A.X w) (A.m w) (A.h w) (A.feat w v)
   A.ρ ε w.R k q):
  ∃Q:Lv B D->RP,A.Solves w v ε w.R k Q:=by
 have hh:=Section.Witness.lift (m:=B.slp) (h:=w.off P) (v:=v) H
 refine⟨fun i=>Section.extend (A.keep w) q i.val,
  fun i=>hh.degree i.val,fun i=>hh.bdd i.val,?_,hh.compatible,?_,?_⟩
 ·intro i hi
  exact hh.outside i.val (mt A.memWin.mpr hi)
 ·intro H hH hd
  refine(sum_subtype_of_mem (s:=A.keep w) (fun i =>
   Transverse.viaQ (Moment.wtd A.ρ (Moment.proj (v i) H)) (B.slp i)
    (w.off P i) (Section.extend (A.keep w) q i)) (fun _ h=>A.live h)).trans ?_
  exact hh.orthogonal H hH (fun i hi=>hd ⟨i,A.live hi⟩ (A.memWin.mpr hi))
 ·exact hh.energy.trans_eq (sum_subtype_of_mem (s:=A.keep w) (fun i =>
   Transverse.viaQ (Moment.weight A.ρ) (B.slp i) (w.off P i)
    (Section.extend (A.keep w) q i^2)) (fun _ h=>A.live h)).symm
lemma sequence{Y:ℕ->Vw} (hY:∀i,(Y i).R=i) (hv:B.Redraws D v)
  (hs:∀ᶠ i in U,A.Suitable (Y i)) (hn:∀ᶠ i in U,A.Fails (Y i) v):
  ∃ε:ℝ,0<ε∧∃k∈({1,2}:Fset ℕ),∃Q:ℕ->Lv B D->RP,
   ∀ᶠ i in U,A.Solves (Y i) v ε i k (Q i):=by
 let⟨ε,hε,h⟩:=Section.extraction (zero_lt_one.trans_le (S.patch 0).one_le)
  (S.patch 0).pos A.positive A.lo A.upper A.length A.short A.density
 let T (k i:ℕ):=∃Q,A.Solves (Y i) v ε i k Q
 let⟨k,hk,hu⟩:=(Ultrafilter.eventually_exists_mem_iff
  (f:=Ultrafilter.of (atTop:Filter ℕ)) (P:=T)
  (Finset.finite_toSet ({1,2}:Fset ℕ))).mp (by
   filter_upwards[hs,hn] with i hi hn'
   let⟨k,hk,q,hq⟩:=h hi (A.finRedraw _ hv) hn'
   let⟨Q,hQ⟩:=A.liftSolution hq
   rw[hY] at hQ
   exact⟨k,hk,Q,hQ⟩)
 let Q i:=if h:T k i then h.choose else 0
 refine⟨ε,hε,k,hk,Q,?_⟩
 filter_upwards[hu] with i hi
 rw[show Q i=hi.choose from dif_pos hi]
 exact hi.choose_spec
end Cut
end
open Rtd Arrays
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{K:ℕ}{r t:F3}{g g':Lv B D->ℝ}
lemma popCard(w:Vw)(G:Sched D.tests)(B:Rtd S)(K:ℕ):(w.pop G B K).card<=(w.active G B K).card:=card_le_card_of_injOn Subtype.val (fun _ hl=>memPop.mp hl)
  Subtype.val_injective.injOn
lemma Cut.winSub(A:Cut P G)(w:Vw):A.window w⊆w.pop G B A.K:=fun _ hl=>memPop.mpr (A.memKeep.mp (A.memWin.mp hl)).1
lemma Surv.popBds(s:Surv P G F Y) (Z:B.Rte) (K:ℕ)
  (hv:P.Gen v) (hg:g∈attributes P v) (hg':g'∈attributes P v):
  ∃C:ℝ,1<=C∧L<=C∧(∀l,|g l|<=C∧|g' l|<=C) ∧
   ∀ᶠ i in F,(((Y i).pop G B K).card:ℝ)<=C*(Y i).R ∧
    ∀l∈(Y i).pop G B K,|(Y i).height P l|<=C:=by
 let⟨C₀,_,h₀⟩:=s.count Z K
 let⟨C₁,_,h₁⟩:=attributeBd s.geo hv hg
 let⟨C₂,_,h₂⟩:=attributeBd s.geo hv hg'
 let C:=max (max L C₀) (max (max C₁ C₂) ((1+L)*reach P.A K))
 have hl:L<=C:=(leMaxL _ _).trans (leMaxL _ _)
 have hd:max C₁ C₂<=C:=(leMaxL _ _).trans (leMaxR _ _)
 refine⟨C,(S.patch 0).one_le.trans hl,hl,fun l =>
  ⟨(h₁ l).trans ((leMaxL _ _).trans hd),(h₂ l).trans ((leMaxR _ _).trans hd)⟩,?_⟩
 filter_upwards[h₀,s.offBd K] with i hi hu
 exact⟨(Nat.cast_le.mpr (popCard _ _ _ _)).trans (hi.trans
  (mulLeR ((leMaxR _ _).trans (leMaxL _ _)) (Nat.cast_nonneg _))),
  fun l hl=>(hu _ (memPop.mp hl)).trans ((leMaxR _ _).trans (leMaxR _ _))⟩
namespace Cut
variable(A:Cut P G)
variable{Y:ℕ->Vw}{ε:ℝ}{k:ℕ}{Q:ℕ->Lv B D->RP}
def mom(Y:ℕ->Vw) (Q:ℕ->Lv B D->RP)
  (g:Lv B D->ℝ) (p:Moment.Poly):=
 First.L (fun n=>A.window (Y n)) (slp B D) (fun n=>(Y n).height P) Q A.ρ g p
def Vanishes(Y:ℕ->Vw)(v:B.Decor d)(Q:ℕ->Lv B D->RP):Prop:=∀g∈attributes P v,∀p:Moment.Poly,LimF (A.mom Y Q g p) U (𝓝 0)
section
variable(s:Surv P G U Y)(Z:B.Rte)(hY:∀i,(Y i).R=i)(hv:P.Gen v)
include s Z hY hv
lemma fstVanish (hs:B.Spans D v)
  (hf:∀D'≥3,Slope.Frm (liveRole P) (slp B D) (vec D v) D')
  (hq:∀ᶠ n in U,A.Solves (Y n) v ε n k (Q n))
  (hzero:∀g∈attributes P v,(∀j,totalIntensity P (g*(fun l=>vec D v l j))=0) →
   ∀p,LimF (A.mom Y Q g p) U (𝓝 0)):
  A.Vanishes Y v Q:=by
 have hs':Moment.Spans (vec D v):=
  fun x hx=>hs x (fun l hl=>hx ⟨l,hl⟩)
 refine First.fstVanish (d:=k) A.positive hf hs' (faithful s.geo hv)
  (slMem _ _) (coordMem _ _) ?_ ?_ ?_ hzero
 ·exact hq.mono fun _ hn i _=>hn.degree i
 ·exact hq.mono fun _ hn H hH h=>hn.orthogonal H hH (fun i _=>h i)
 ·exact fun _ hg=>(fun p=>by
  obtain⟨C,hC,hL,hg',hb⟩:=s.popBds Z A.K hv hg hg
  apply First.exLim (zero_le_one.trans hC)
  filter_upwards[hb,hq] with n hn hn'
  rw[hY] at hn
  exact⟨(Nat.cast_le.mpr (cardLe (A.winSub _))).trans hn.1,
   fun l _=>⟨(B.slBd _).trans hL,(hg' l).1,(hn'.bdd _).mono hC⟩⟩)
end
end Cut
end RC.FR.Sweep
end

section
open Finset MeasureTheory Filter Topology
open scoped Classical
namespace RC.FR.Transverse
open Moment
open Sweep (Off along integralDifference sumErr toZero closeLim)
variable{C M a ρ ε:ℝ}
section
variable{δ:ℝ}{k:ℝ->ℝ}{f:Pt->ℝ}
structure Ker(δ:ℝ)(k:ℝ->ℝ):Prop where
 continuous:Cts k
 nonneg:∀t,0<=k t
 small:∀t,k t≠0->|t|<δ
 mass:(∫ t,k t)=1
lemma exKer(hδ:0<δ):∃k,Ker δ k:=by
 let b:ContDiffBump (0:ℝ):=⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
 refine⟨b.normed volume,b.continuous_normed,b.nonneg_normed,?_,b.integral_normed⟩
 intro t ht
 change t∈Function.support (b.normed volume) at ht
 rw[b.support_normed_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at ht
 exact ht
lemma Ker.affine(hk:Ker δ k) {A:ℝ} (hA:A≠0) (B c:ℝ)
  {g:ℝ->ℝ} (hg:Cts g) (hs:Off g M)
  (he:∀t,|A*t+B|<δ->|g t-c|<=ε):
  |(∫ t,g t*k (A*t+B))-(c/|A|)|<=ε/|A|:=by
 let u:=fun t=>k (A*t+B)
 have hu:(∫ t,u t)=|A|⁻¹:=by
  have h:=Measure.integral_comp_mul_left (fun x=>k (x+B)) A
  rw[integral_add_right_eq_self,hk.mass,smEqMul,mul_one,abs_inv] at h
  exact h
 have hi:=Integrable.of_integral_ne_zero (hu.trans_ne (by positivity))
 have hj:Integrable (fun t=>g t*u t):=
  (hg.mul (hk.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport hs.compact.mul_right
 have hm:|(∫ t,g t*u t)-(∫ t,c*u t)|<=∫ t,ε*u t:=by
  rw[←integral_sub hj (hi.const_mul _),←Real.norm_eq_abs]
  apply(norm_integral_le_integral_norm _).trans
  apply integral_mono (hj.sub (hi.const_mul _)).norm (hi.const_mul _)
  intro t
  change ‖g t*u t-c*u t‖<=ε*u t
  rw[Real.norm_eq_abs,←sub_mul,abs_mul,absOfNN (show 0<=u t from hk.nonneg _)]
  by_cases h:u t=0
  ·simp[h]
  exact mulLeR (he _ (hk.small _ h)) (hk.nonneg _)
 rw[integral_const_mul,integral_const_mul,hu,←div_eq_mul_inv,←div_eq_mul_inv] at hm
 exact hm
def strip(k:ℝ->ℝ)(m h:ℝ)(z:Pt):ℝ:=k (z.2-(m*z.1+h))
lemma nearHit{m h m' h' t η:ℝ} (ha:0<a) (hm:|m|<=C)
  (ht:a<=|m-m'|) (hδ:δ<=a*(η/(C+1)))
  (hs:|(m-m')*t+(h-h')|<δ):
  dist (t,m*t+h) (hit m h m' h')<η:=by
 let x:=(h'-h)/(m-m')
 have hc:0<=C:=(absNN _).trans hm
 have he:(m-m')*(t-x)=(m-m')*t+(h-h'):=by
  unfold x
  rw[mul_sub,mul_div_cancel₀ _ (abs_pos.mp (ha.trans_le ht))]
  ring
 rw[←he,abs_mul] at hs
 have h₂:=(lt_div_iff₀ (by positivity:0<C+1)).mp ((mul_lt_mul_iff_right₀ ha).mp
   ((mulLeR ht (absNN _)).trans_lt (hs.trans_le hδ)))
 rw[Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
 change |t-x|<η∧|m*t+h-(m*x+h)|<η
 rw[add_sub_add_right_eq_sub,←mul_sub,abs_mul]
 constructor
 ·exact(le_mul_of_one_le_right (absNN _) (by linarith:1<=C+1)).trans_lt h₂
 rw[mul_comm |m|]
 exact(mulLeL (hm.trans (leAddNNR zero_le_one))
  (absNN _)).trans_lt h₂
lemma Ker.cross(hk:Ker δ k) {m h m' h' η:ℝ} (ha:0<a) (hε:0<=ε)
  (hm:|m|<=C) (ht:a<=|m-m'|) (hδ:δ<=a*(η/(C+1)))
  (hf:Cts f) (hs:Off f M)
  (he:∀z w,dist z w<η->|f z-f w|<=ε):
  |along (fun z=>f z*strip k m' h' z) m h -
   (f (hit m h m' h')/|m-m'|)|<=ε/a:=by
 let g t:=f (t,m*t+h)
 have heq t:strip k m' h' (t,m*t+h)=k ((m-m')*t+(h-h')):=by
  unfold strip
  congr 1
  ring
 simp[along,heq]
 exact (hk.affine (abs_pos.mp (ha.trans_le ht)) (h-h') (f (hit m h m' h')) (hf.comp (by fun_prop)) (fun t h=>offGr hs _ _ (by rwa[←Real.norm_eq_abs]))
  (fun t h=>he _ _ (nearHit ha hm ht hδ h))).trans (div_le_div_of_nonneg_left hε ha ht)
lemma Ker.bulk(hk:Ker δ k) (m h:ℝ)
  (hf:Cts f) (hs:Off f M)
  (he:∀z w,dist z w<δ->|f z-f w|<=ε):
  |(∫ z,f z*strip k m h z)-along f m h| <=
   ε*volume.real (Metric.closedBall (0:ℝ) M):=by
 let G (z:Pt):=f z*strip k m h z
 have hi:Integrable G (volume.prod volume):=
  (hf.mul ((hk.continuous.comp (by fun_prop)))).integrable_of_hasCompactSupport hs.compact.mul_right
 have ho:Off (fun x=>f (x,m*x+h)) M:=
  fun x hx=>offGr hs _ _ (by rwa[←Real.norm_eq_abs])
 have hj:Integrable (fun x=>f (x,m*x+h)):=
  (hf.comp (by fun_prop)).integrable_of_hasCompactSupport ho.compact
 have hu:Off (fun x=>∫ y,G (x,y)) M:=by
  intro x hx
  have hu (y:ℝ):f (x,y)=0:=offGr hs _ _ (by rwa[←Real.norm_eq_abs])
  simp[G,hu]
 rw[show(∫ z,f z*strip k m h z)=∫ x,∫ y,G (x,y) from integral_prod G hi]
 apply integralErr hi.integral_prod_left hj hu ho
 intro x
 have hg:Cts (fun t=>f (x,t)):=hf.comp (continuous_const.prodMk continuous_id)
 have ht:Off (fun t=>f (x,t)) M:=
  fun t ht=>hs.slice x t (by rwa[←Real.norm_eq_abs])
 have hη:∀t,|1*t+-(m*x+h)|<δ->|f (x,t)-f (x,m*x+h)|<=ε:=by
  intro t ht
  rw[one_mul,←sub_eq_add_neg] at ht
  apply he
  rw[Prod.dist_eq,dist_self,Real.dist_eq]
  exact max_lt ((absNN _).trans_lt ht) ht
 have hb:=hk.affine one_ne_zero (-(m*x+h)) (f (x,m*x+h)) hg ht hη
 simpa only[G,strip,one_mul,←sub_eq_add_neg,abs_one,div_one] using hb
end
section
variable{ι Lbl:Type*}{F:Filter ι}{I:ι->Fset Lbl}{R:ι->ℕ}
  {m g:Lbl->ℝ}{h:ι->Lbl->ℝ}{Q:ι->Lbl->RP}
  {Ω:Set Pt}{A:ℝ}{φ:Pt->ℝ}
def multiply(φ:Pt->ℝ)(q:RP)(z:Pt):ℝ:=φ z*q.eval z.1
lemma contMul(hc:Cts φ)(q:RP):Cts (multiply φ q):=hc.mul (q.continuous.comp continuous_fst)
lemma offMul(hs:Off φ M)(q:RP):Off (multiply φ q) M:=by
 intro z hz
 rw[multiply,hs _ hz,zero_mul]
@[simp] lemma mulOne(φ:Pt->ℝ):multiply φ 1=φ:=by
 funext z
 simp[multiply]
lemma uniformMul(C:ℝ) (hc:Cts φ) (hs:Off φ M) (he:0<ε):
  ∃η:ℝ,0<η∧∀q q':RP,Bdd C q->Bdd C q' ->
   ∀z w,dist z w<η ->
    |multiply (multiply φ q) q' z-multiply (multiply φ q) q' w|<=ε:=by
 let f (p:Coeffs C × Coeffs C) (z:Pt):=
  φ z*polyval p.1 z.1*polyval p.2 z.1
 have ho (p:Coeffs C × Coeffs C):Off (f p) M:=by
  intro z hz
  simp[f,hs z hz]
 obtain⟨η,hη,hη'⟩:=Metric.uniformContinuous_iff.mp (uniformFam (((hc.comp continuous_snd).mul ((contPolyval C).comp
   (continuous_fst.fst.prodMk continuous_snd.fst))).mul
   ((contPolyval C).comp (continuous_fst.snd.prodMk continuous_snd.fst))) ho) ε he
 refine⟨η,hη,fun q q' hq hq' z w hzw=>?_⟩
 simpa[Real.dist_eq,Function.uncurry_apply_pair,f,hq.eval,hq'.eval,multiply] using (hη' (a:=((hq.pack,hq'.pack),z)) (b:=((hq.pack,hq'.pack),w))
  (by rw[Prod.dist_eq,dist_self];exact max_lt hη hzw)).le
abbrev Param(C:ℝ):=↥(Metric.closedBall (0:ℝ) C)
def parameter{x:ℝ}(h:|x|<=C):Param C:=⟨x,by rwa[Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]⟩
lemma Weak.strips{T:ι->(Pt->ℝ)->ℝ}(hw:Weak F Ω A T)
  (ht:Controlled F M T)(hM:Fits Ω M)(C:ℝ)
  (hc:Cts φ)(hs:∀z∉Ω,φ z=0)
  {k:ℝ->ℝ}(hk:Cts k)(hε:0<ε):
  ∀ᶠ i in F,∀m' h':ℝ,|m'|<=C->|h'|<=C->∀q',Bdd C q' ->
   |T i (fun z=>multiply φ q' z*strip k m' h' z) -
    A*(∫ z,multiply φ q' z*strip k m' h' z)|<=ε:=by
 let f (p:Coeffs C×Param C×Param C)(z:Pt):=
  φ z*polyval p.1 z.1*strip k p.2.1.val p.2.2.val z
 have ho (p:Coeffs C×Param C×Param C)(z:Pt)(hz:z∉Ω):f p z=0:=by
  simp[f,hs z hz]
 filter_upwards[hw.uniform ht hM f (by
  refine((hc.comp continuous_snd).mul ((contPolyval C).comp
   (continuous_fst.fst.prodMk continuous_snd.fst))).mul (hk.comp ?_)
  exact continuous_snd.snd.sub
   (((continuous_subtype_val.comp continuous_fst.snd.fst).mul continuous_snd.fst).add
    (continuous_subtype_val.comp continuous_fst.snd.snd))) ho hε] with i hi
 intro m' h' hm hh q' hq
 simpa[f,hq.eval,parameter,multiply] using hi (hq.pack,parameter hm,parameter hh)
def entry(φ:Pt->ℝ)(m h m' h':ℝ)(q q':RP):ℝ:=multiply (multiply φ q) q' (hit m h m' h')/|m-m'|
lemma Ker.average_error{i:ι} {δ η m' h':ℝ} {k:ℝ->ℝ}
  (hk:Ker δ k) (ha:0<a) (hc:0<=C) (hε:0<=ε)
  (hi:Control C (I i) (R i) g m (Q i))
  (hφ:Cts φ) (ho:Off φ M)
  (ht:∀l∈I i,a<=|m l-m'|) {q':RP} (hq':Bdd C q')
  (hδ:δ<=a*(η/(C+1)))
  (he:∀q q':RP,Bdd C q->Bdd C q' ->
   ∀z w,dist z w<η ->
    |multiply (multiply φ q) q' z-multiply (multiply φ q) q' w|<=ε):
  |average I R g m h Q i (fun z=>multiply φ q' z*strip k m' h' z) -
   (∑ l∈I i,g l*entry φ (m l) (h i l) m' h' (Q i l) q')/(R i:ℝ)| <=
    C^2*(ε/a):=by
 let⟨hr,hn,hu⟩:=hi
 unfold average
 apply avgErr hr hc hn (div_nonneg hε ha.le) (fun l hl=>(hu _ hl).2.1)
 intro l hl
 let⟨hm,_,hq⟩:=hu _ hl
 have hp:viaQ (fun z=>multiply φ q' z*strip k m' h' z) (m l) (h i l) (Q i l) =
   along (fun z=>multiply (multiply φ (Q i l)) q' z*strip k m' h' z) (m l) (h i l):=by
  unfold viaQ along
  congr 1
  funext x
  dsimp [multiply]
  ring
 rw[hp]
 exact (hk.cross (h:=h i l) (h':=h') ha hε hm (ht _ hl) hδ
  (contMul (contMul hφ (Q i l)) q')
  (offMul (offMul ho (Q i l)) q') (he _ _ hq hq'))
lemma pairUniformCore(hc:1 <= C) (ha:0 < a) (hm:0 <= M) (hM:Fits Ω M)
  (hi:∀ᶠ i in F,Control C (I i) (R i) g m (Q i))
  (hw:Weak F Ω A (average I R g m h Q))
  (hφ:Cts φ) (hs:∀z ∉ Ω,φ z = 0):
  ∀ε:ℝ,0 < ε -> ∀ᶠ i in F,∀m' h',|m'| <= C -> |h'| <= C ->
   (∀l ∈ I i,a <= |m l-m'|) -> ∀q',Bdd C q' ->
   |(∑ l ∈ I i,g l * entry φ (m l) (h i l) m' h' (Q i l) q') / (R i:ℝ) -
    A * along (multiply φ q') m' h'| <= ε:=by
 intro ε hε
 have hc':0 <= C:=zero_le_one.trans hc
 let V:=volume.real (Metric.closedBall (0:ℝ) M)
 have hv:0 <= V:=by unfold V;positivity
 let e:=ε / (C^2/a + 1 + |A| * V)
 have he:0 < e:=by unfold e;positivity
 have ho:=hM.off hs
 have⟨η,hη,hη'⟩:=uniformMul C hφ ho he
 let δ:=min η (a * (η / (C+1)))
 have⟨k,hk⟩:=exKer (show 0 < δ by unfold δ;positivity)
 have hu:=hw.strips (avgControlled hm hc' hi h) hM C hφ hs hk.continuous he
 filter_upwards[hi,hu] with i hi' hu'
 intro m' h' hm' hh' ht q' hq'
 have hu₁:=hk.average_error (h:=h) (h':=h') ha hc' he.le hi' hφ ho ht hq'
  (min_le_right _ _) hη'
 rw[absSubC] at hu₁
 have hh (z w:Pt) (hz:dist z w < δ):
   |multiply φ q' z - multiply φ q' w| <= e:=by
  simpa only[mulOne] using hη' _ _ (Bdd.one hc) hq' z w
   (hz.trans_le (min_le_left _ _))
 have hu₃:=hk.bulk m' h' (contMul hφ q') (offMul ho q') hh
 have hu₄:=mulLeL hu₃ (absNN A)
 rw[←abs_mul,mul_sub] at hu₄
 apply(abs_sub_le _ _ _).trans
 apply(add_le_add hu₁ ((abs_sub_le _ _ _).trans (add_le_add (hu' m' h' hm' hh' q' hq') hu₄))).trans
 have he':(C^2/a + 1 + |A| * V) * e = ε:=mul_div_cancel₀ _ (by positivity)
 change C^2 * (e/a) + (e + |A| * (e * V)) <= ε
 exact le_of_eq (Eq.trans (by ring) he')
lemma pairWtdUniform(hc:1<=C) (ha:0<a)
  (hi:∀ᶠ i in F,0<R i∧((I i).card:ℝ)<=C*R i ∧
   ∀l∈I i,|m l|<=C∧|g l|<=C∧Bdd C (Q i l))
  (hw:∀p:Poly,LimF (fun i =>
   (∑ l∈I i,g l*viaQ (wtd ρ p) (m l) (h i l) (Q i l))/(R i:ℝ)) F (𝓝 0))
  (hφ:Cts φ) (hs:∀z ∉ disk ρ,φ z=0):
  ∀ε:ℝ,0<ε->∀ᶠ i in F,∀m' h',|m'|<=C->|h'|<=C ->
   (∀l∈I i,a<=|m l-m'|)->∀q',Bdd C q' ->
   |(∑ l∈I i,g l*φ (hit (m l) (h i l) m' h') *
    (Q i l).eval (hit (m l) (h i l) m' h').1*q'.eval (hit (m l) (h i l) m' h').1 /
    |m l-m'|)/(R i:ℝ)|<=ε:=by
 have hm:0<=|ρ|+1:=by positivity
 have hi':=hi
 intro ε hε
 filter_upwards[pairUniformCore hc ha hm (fitsDisk ρ) hi' (weakOfWtd (avgControlled hm (zero_le_one.trans hc) hi' h) hw) hφ hs ε hε] with i hi''
 intro m' h' hm' hh' ht q' hq'
 simpa[entry,multiply,mul_assoc,mul_div_assoc,zero_mul,sub_zero] using
  hi'' m' h' hm' hh' ht q' hq'
end
section
variable{ι Lbl:Type*}{F:Filter ι}{I:ι->Fset Lbl}{R:ι->ℕ}
  {m g:Lbl->ℝ}{h:ι->Lbl->ℝ}{Q:ι->Lbl->RP}
  {Ω:Set Pt}{A:ℝ}{φ:Pt->ℝ}
variable{Other:Type*}{J:ι->Fset Other}{g' m':Other->ℝ}
  {h':ι->Other->ℝ}{Q':ι->Other->RP}{B:ℝ}
lemma prodLim(hc:0<=C)
  (hj:∀ᶠ i in F,0<R i∧((J i).card:ℝ)<=C*R i∧∀j∈J i,|g' j|<=C)
  (W:ι->Lbl->Other->ℝ)(Y:ι->Other->ℝ)
  (hw:∀ε:ℝ,0<ε->∀ᶠ i in F,∀j∈J i,
   |(∑ l∈I i,W i l j)/(R i:ℝ)-Y i j|<=ε)
  (hy:LimF (fun i=>(∑ j∈J i,g' j*Y i j)/(R i:ℝ)) F (𝓝 B)):
  LimF (fun i=>(∑ j∈J i,∑ l∈I i,g' j*W i l j)/(R i:ℝ)^2) F (𝓝 B):=by
 refine closeLim hy (C^2) fun ε hε=>?_
 filter_upwards[hj,hw ε hε] with i hj' hw'
 simpa[sq,←div_div,←mul_sum,←mul_div_assoc,←sum_div] using (avgErr hj'.1 hc hj'.2.1 hε.le hj'.2.2 hw')
lemma pairProdWtd(hc:1<=C) (ha:0<a)
  (hi:∀ᶠ i in F,0<R i∧((I i).card:ℝ)<=C*R i ∧
   ∀l∈I i,|m l|<=C∧|g l|<=C∧Bdd C (Q i l))
  (hj:∀ᶠ i in F,((J i).card:ℝ)<=C*R i ∧
   ∀j∈J i,|m' j|<=C∧|g' j|<=C∧|h' i j|<=C∧Bdd C (Q' i j))
  (ht:∀ᶠ i in F,∀l∈I i,∀j∈J i,a<=|m l-m' j|)
  (hw:∀p:Poly,LimF (fun i =>
   (∑ l∈I i,g l*viaQ (wtd ρ p) (m l) (h i l) (Q i l))/(R i:ℝ)) F (𝓝 0))
  (hφ:Cts φ) (hs:∀z ∉ disk ρ,φ z=0):
  LimF (fun i=>(∑ j∈J i,∑ l∈I i,
    g l*g' j*φ (hit (m l) (h i l) (m' j) (h' i j)) *
    (Q i l).eval (hit (m l) (h i l) (m' j) (h' i j)).1 *
    (Q' i j).eval (hit (m l) (h i l) (m' j) (h' i j)).1/|m l-m' j|) /
     (R i:ℝ)^2) F (𝓝 0):=by
 let W (i:ι) (l:Lbl) (j:Other):=
  g l*φ (hit (m l) (h i l) (m' j) (h' i j)) *
  (Q i l).eval (hit (m l) (h i l) (m' j) (h' i j)).1 *
  (Q' i j).eval (hit (m l) (h i l) (m' j) (h' i j)).1/|m l-m' j|
 let Y (_:ι) (_:Other):=(0:ℝ)
 have hj':∀ᶠ i in F,0<R i∧((J i).card:ℝ)<=C*R i∧∀j∈J i,|g' j|<=C:=by
  filter_upwards[hi,hj] with i hi' hj'
  exact⟨hi'.1,hj'.1,fun j h=>(hj'.2 j h).2.1⟩
 have hu:∀ε:ℝ,0<ε->∀ᶠ i in F,∀j∈J i,
   |(∑ l∈I i,W i l j)/(R i:ℝ)-Y i j|<=ε:=by
  intro ε hε
  filter_upwards[pairWtdUniform hc ha hi hw hφ hs ε hε,hj,ht] with i hu hj' ht'
  intro j h
  obtain⟨hm',_,hh',hq'⟩:=hj'.2 j h
  simp[Y,sub_zero]
  exact hu _ _ hm' hh' (fun l hl=>ht' l hl _ h) _ hq'
 convert (prodLim (zero_le_one.trans hc) hj' W Y hu (by
  simp[Y,mul_zero,sum_const_zero,zero_div]
  exact constLim)) using 1
 funext i
 congr 1
 refine sumExt rfl fun j _=>sumExt rfl fun l _=>?_
 unfold W
 ring
end
end RC.FR.Transverse
end

end

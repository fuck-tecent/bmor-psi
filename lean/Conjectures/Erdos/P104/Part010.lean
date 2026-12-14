import Mathlib
import Conjectures.Erdos.P104.Part009

/-
Part of the port of ThVerg/open-math-agents pull request 269990 (commit c19bd9660dc4312f930cf59a0560577b1fa053fa,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P104.
-/


noncomputable section

section
open Finset MvPolynomial
open scoped Classical
namespace RC.FR.Moment
variable{σ:Type*}
section
abbrev Pt:=R2
abbrev Poly:=MvPolynomial (Fin 2) ℝ
def value(p:Poly)(z:Pt):ℝ:=eval ![z.1,z.2] p
def shell(ρ:ℝ):Poly:=C (ρ^2)-X 0^2-X 1^2
def disk(ρ:ℝ):={z:Pt | 0<ρ^2-z.1^2-z.2^2}
def weight(ρ:ℝ)(z:Pt):ℝ:=max 0 (ρ^2-z.1^2-z.2^2)
def wtd(ρ:ℝ)(p:Poly)(z:Pt):ℝ:=weight ρ z*value p z
def dSl(m:ℝ)(p:Poly):Poly:=pderiv 0 p+C m*pderiv 1 p
def test(ρ:ℝ) (d:ℕ) (m:ℝ) (p:Poly):Pt->ℝ:=
 (disk ρ).indicator (value ((dSl m)^[d+1] (shell ρ^(d+2)*p)))
def proj[FinT σ](a:σ->ℝ)(G:σ->Poly):Poly:=∑ j,C (a j)*G j
def Pos[FinT σ](M:σ->σ->ℝ):Prop:=∀x:σ->ℝ,x≠0->0<∑ j,(∑ k,M j k*x k)*x j
def Annihilates[FinT σ](ρ:ℝ)(d:ℕ){Lbl:Type*}(m:Lbl->ℝ)
  (v:Lbl->σ->ℝ)(F:σ->(Pt->ℝ)->ℝ):Prop:=∀i p,∑ j,v i j*F j (test ρ d (m i) p)=0
def Orthogonal[FinT σ] (ρ:ℝ) (d:ℕ) {Lbl:Type*} (m:Lbl->ℝ)
  (v:Lbl->σ->ℝ) (M:σ->σ->ℝ) (F:σ->(Pt->ℝ)->ℝ):Prop:=
 ∀G:σ->Poly,(∀j,(G j).totalDegree<=d+1) ->
  (∀i,(dSl (m i))^[d+1] (proj (v i) G)=0) ->
  ∑ j,F j (wtd ρ (proj (M j) G))=0
lemma valExt{p q:Poly}(h:∀z,value p z=value q z):p=q:=by
 apply MvPolynomial.funext
 intro u
 have he:![u 0,u 1]=u:=by funext i;fin_cases i <;> rfl
 have hh:=h (u 0,u 1)
 unfold value at hh
 exact he ▸ hh
lemma valShell(ρ:ℝ)(z:Pt):value (shell ρ) z=ρ^2-z.1^2-z.2^2:=by simp[value,shell]
lemma valAdd(p q:Poly)(z:Pt):value (p+q) z=value p z+value q z:=map_add _ _ _
lemma valMul(p q:Poly)(z:Pt):value (p*q) z=value p z*value q z:=map_mul _ _ _
lemma valZero(z:Pt):value 0 z=0:=map_zero _
lemma valPow(p:Poly)(k:ℕ)(z:Pt):value (p^k) z=(value p z)^k:=map_pow _ _ _
lemma val_C(c:ℝ)(z:Pt):value (C c) z=c:=eval_C _
lemma valSmul(c:ℝ)(p:Poly)(z:Pt):value (c•p) z=c*value p z:=by rw[←C_mul',valMul,val_C]
lemma valProj[FinT σ](a:σ->ℝ)(G:σ->Poly)(z:Pt):value (proj a G) z=∑ j,a j*value (G j) z:=by simp[proj,value,map_sum,map_mul,eval_C]
lemma wtdAdd(ρ:ℝ)(p q:Poly):
  wtd ρ (p+q)=wtd ρ p+wtd ρ q:=by
 funext z
 rw[Pi.add_apply,wtd,valAdd,mul_add]
 rfl
lemma wtdSmul(ρ c:ℝ)(p:Poly):
  wtd ρ (c•p)=c•wtd ρ p:=by
 funext z
 rw[Pi.smul_apply,smEqMul,wtd,valSmul,wtd,mul_left_comm]
lemma wtdOff{ρ:ℝ}(p:Poly){z:Pt}(hz:z∉disk ρ):
  wtd ρ p z=0:=by
 unfold wtd weight
 rw[max_eq_left (le_of_not_gt hz),zero_mul]
end
section
lemma degProj[FinT σ]{G:σ->Poly}{D:ℕ}
  (hG:∀j,(G j).totalDegree<=D)(a:σ->ℝ):(proj a G).totalDegree<=D:=by
 apply(totalDegree_finsetSum _ _).trans
 exact Finset.sup_le fun j _=>(totalDegree_mul _ _).trans
  (by rw[totalDegree_C,zero_add];exact hG j)
lemma degPderiv(i:Fin 2)(p:Poly):
  (pderiv i p).totalDegree<=p.totalDegree-1:=by
 unfold totalDegree
 apply Finset.sup_le
 intro s hs
 have he:(s+Finsupp.single i 1).degree<=p.totalDegree:=le_totalDegree (by
  rw[mem_support_iff,coeff_pderiv] at hs
  exact mem_support_iff.mpr (left_ne_zero_of_mul hs))
 rw[map_add,Finsupp.degree_single] at he
 change s.degree<=p.totalDegree-1
 omega
lemma degDSl(m:ℝ)(p:Poly):
  (dSl m p).totalDegree<=p.totalDegree-1:=by
 refine(totalDegree_add _ _).trans (max_le (degPderiv _ _) ?_)
 rw[C_mul']
 exact(totalDegree_smul_le _ _).trans (degPderiv _ _)
lemma degIterate(m:ℝ)(p:Poly)(k:ℕ):((dSl m)^[k] p).totalDegree<=p.totalDegree-k:=by induction k with
 | zero=>simp
 | succ k ih =>
  rw[Function.iterate_succ_apply']
  exact(degDSl _ _).trans (by omega)
lemma dSlAdd(m:ℝ)(p q:Poly):
  dSl m (p+q)=dSl m p+dSl m q:=by
 simp[dSl,map_add]
 ring
lemma dSl_CMul(m c:ℝ)(p:Poly):
  dSl m (C c*p)=C c*dSl m p:=by
 simp only[dSl,pderiv_C_mul]
 ring
lemma dSlMul(m:ℝ)(p q:Poly):
  dSl m (p*q)=dSl m p*q+p*dSl m q:=by
 simp only[dSl,pderiv_mul]
 ring
lemma dSl_C(m c:ℝ):dSl m (C c)=0:=by simp only[dSl,pderiv_C,mul_zero,add_zero]
lemma dSlVert(m:ℝ)(p:Poly):
  dSl m (pderiv 1 p)=pderiv 1 (dSl m p):=by
 have h:pderiv 0 (pderiv 1 p)=pderiv 1 (pderiv 0 p):=by
  ext s
  simp only[coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_of_ne
   (by decide:(0:Fin 2)≠1),Finsupp.single_eq_of_ne (by decide:(1:Fin 2)≠0),
   (add_zero)]
  rw[add_right_comm]
  ring
 simp only[dSl,map_add,pderiv_C_mul,h]
lemma iterateVert(m:ℝ) (p:Poly) (k:ℕ):
  (dSl m)^[k] (pderiv 1 p)=pderiv 1 ((dSl m)^[k] p):=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw[Function.iterate_succ_apply',ih,dSlVert,Function.iterate_succ_apply']
def line(m h:ℝ):Poly →+* RP:=eval₂Hom Polynomial.C ![Polynomial.X,Polynomial.C m*Polynomial.X+Polynomial.C h]
lemma lineEval(m h:ℝ)(p:Poly)(x:ℝ):
  (line m h p).eval x=value p (x,m*x+h):=by
 suffices hh:(Polynomial.evalRingHom x).comp (line m h)=eval ![x,m*x+h] from
  DFunLike.congr_fun hh p
 apply ringHom_ext
 ·intro r
  simp only[RingHom.comp_apply,line,eval₂Hom_C,Polynomial.coe_evalRingHom,
   Polynomial.eval_C,eval_C]
 ·intro i
  fin_cases i <;> simp[line]
set_option maxHeartbeats 1000000 in
lemma lineDeriv(m h:ℝ)(p:Poly):(line m h p).derivative=line m h (dSl m p):=by induction p using MvPolynomial.induction_on with
 | C a=>rw[dSl_C,map_zero,line,eval₂Hom_C,Polynomial.derivative_C]
 | add p q hp hq=>rw[map_add,Polynomial.derivative_add,hp,hq,dSlAdd,map_add]
 | mul_X p i hp =>
  rw[map_mul,Polynomial.derivative_mul,hp,dSlMul,map_add,map_mul,map_mul]
  congr 2
  fin_cases i <;> simp[line,dSl]
lemma lineIterate(m h:ℝ) (p:Poly) (k:ℕ):
  Polynomial.derivative^[k] (line m h p)=line m h ((dSl m)^[k] p):=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw[Function.iterate_succ_apply',ih,lineDeriv,Function.iterate_succ_apply']
lemma uniDeg{p:RP}{d:ℕ}
  (h:Polynomial.derivative^[d+1] p=0):p.natDegree<=d:=by induction d generalizing p with
 | zero=>exact(Polynomial.derivative_eq_zero.mp h).le
 | succ d ih =>
  rw[Function.iterate_succ_apply] at h
  have hh:=ih h
  rw[Polynomial.natDegree_derivative] at hh
  omega
lemma lineDeg{m:ℝ}{p:Poly}{d:ℕ}
  (h:(dSl m)^[d+1] p=0)(t:ℝ):(line m t p).natDegree<=d:=uniDeg (by rw[lineIterate,h,map_zero])
end
section
def ax(i:Fin 2):RP:=![1,Polynomial.X] i
def radial:Poly →+* Polynomial (RP):=
 eval₂Hom (Polynomial.C.comp Polynomial.C) (fun i=>Polynomial.C (ax i)*Polynomial.X)
def component(p:Poly)(r:ℕ):=(radial p).coeff r
lemma radialDeg(p:Poly):(radial p).natDegree<=p.totalDegree:=by
 let R (p:Poly):=(radial p).natDegree<=p.totalDegree
 have hc c:R (C c):=by
  simp only[R,radial,eval₂Hom_C,RingHom.comp_apply,Polynomial.natDegree_C,totalDegree_C,le_refl]
 have hx (q:Poly)(i:Fin 2)(h:R q):R (q*X i):=by
  unfold R
  by_cases hz:q=0
  ·simp[hz]
  rw[totalDegree_mul_of_isDomain hz (X_ne_zero _),totalDegree_X,map_mul]
  refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add h ?_)
  rw[radial,eval₂Hom_X']
  exact(Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X.le
 conv_lhs=>rw[p.as_sum,map_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro s hs
 exact(show(radial (monomial s (p.coeff s))).natDegree<=_ from (induction_on_monomial (motive:=R) hc hx s (p.coeff s))).trans
  ((totalDegree_monomial_le _ _).trans (le_totalDegree hs))
lemma component_C(c:ℝ)(r:ℕ):component (C c) r=if r=0 then Polynomial.C c else 0:=by rw[component,radial,eval₂Hom_C,RingHom.comp_apply,Polynomial.coeff_C]
lemma compAdd(p q:Poly)(r:ℕ):
  component (p+q) r=component p r+component q r:=by simp[component,map_add,Polynomial.coeff_add]
lemma compMulZero(p:Poly)(i:Fin 2):component (p*X i) 0=0:=by rw[component,map_mul,radial,eval₂Hom_X',←mul_assoc,Polynomial.coeff_mul_X_zero]
lemma compMul(p:Poly) (i:Fin 2) (r:ℕ):
  component (p*X i) (r+1)=component p r*ax i:=by
 rw[component,map_mul,radial,eval₂Hom_X',←mul_assoc,Polynomial.coeff_mul_X,
  Polynomial.coeff_mul_C]
 rfl
lemma compDeg(p:Poly) (r:ℕ):(component p r).natDegree<=r:=by
 induction p using MvPolynomial.induction_on generalizing r with
 | C a=>rw[component_C];split <;> simp
 | add p q hp hq =>
  rw[compAdd]
  exact Polynomial.natDegree_add_le_of_degree_le (hp r) (hq r)
 | mul_X p i hp =>
  cases r with
  | zero=>rw[compMulZero,Polynomial.natDegree_zero]
  | succ r =>
   rw[compMul]
   exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hp r)
    (by fin_cases i <;> simp[ax]))
lemma lineCoeff(p:Poly)(r:ℕ)(m:ℝ):
  (line m 0 p).coeff r=(component p r).eval m:=by
 have he:line m 0=(Polynomial.mapRingHom (Polynomial.evalRingHom m)).comp radial:=by
  apply ringHom_ext
  ·intro a
   simp[line,radial,RingHom.comp_apply,eval₂Hom_C,Polynomial.coe_mapRingHom,
    Polynomial.map_C,Polynomial.coe_evalRingHom,Polynomial.eval_C]
  ·intro i
   fin_cases i <;> simp[line,radial,ax]
 rw[he,RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.coeff_map]
 rfl
lemma compVert(p:Poly)(r:ℕ):(component p (r+1)).derivative=component (pderiv 1 p) r:=by induction p using MvPolynomial.induction_on generalizing r with
 | C a =>
  rw[component_C,pderiv_C,if_neg (Nat.succ_ne_zero _),map_zero]
  simp[component]
 | add p q hp hq =>
  rw[compAdd,Polynomial.derivative_add,hp,hq,map_add,compAdd]
 | mul_X p i hp =>
  have hz:=Polynomial.derivative_eq_zero.mpr (Nat.eq_zero_of_le_zero (compDeg p 0))
  rw[compMul,pderiv_mul]
  rcases (show i=0∨i=1 by omega) with rfl | rfl
  ·rw[pderiv_X_of_ne (by decide:(0:Fin 2)≠1),mul_zero,add_zero]
   cases r with
   | zero=>rw[compMulZero,show ax 0=1 from rfl,mul_one,hz]
   | succ r=>rw[compMul,show ax 0=1 from rfl,mul_one,mul_one,hp]
  ·rw[pderiv_X_self,mul_one,compAdd,show ax 1=Polynomial.X from rfl,
    Polynomial.derivative_mul,Polynomial.derivative_X,mul_one]
   cases r with
   | zero=>rw[compMulZero,hz,zero_mul]
   | succ r=>rw[compMul,hp,show ax 1=Polynomial.X from rfl]
lemma compCoeffProj[FinT σ](a:σ->ℝ)(G:σ->Poly)(r k:ℕ):
  (component (proj a G) r).coeff k=∑ j,a j*(component (G j) r).coeff k:=by
 simp[component,proj,map_sum,map_mul,Polynomial.finsetSum_coeff]
 refine sumExt rfl fun j _=>?_
 rw[radial,eval₂Hom_C,RingHom.comp_apply,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
lemma lineDegRadial(p:Poly)(m:ℝ):
  (line m 0 p).natDegree<=(radial p).natDegree:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero]
 intro k hk
 rw[lineCoeff,component,Polynomial.coeff_eq_zero_of_natDegree_lt hk,Polynomial.eval_zero]
lemma pieceOnRay(p:Poly)(r:ℕ)(x m:ℝ):
  Slope.piece r (component p r) x (m*x)=(component p r).eval m*x^r:=by
 rw[Slope.piece,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (compDeg p r)),sum_mul]
 refine sumExt rfl fun j hj=>?_
 rw[mul_pow]
 calc
  _=(component p r).coeff j*m^j*(x^(r-j)*x^j):=by ring
  _=_:=by rw[←pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))]
lemma valExpand{p:Poly} {D:ℕ} (h:(radial p).natDegree<=D) (x y:ℝ):
  value p (x,y)=∑ r∈range (D+1),Slope.piece r (component p r) x y:=by
 have he u (hu:u≠0):
   value p (u,y)=∑ r∈range (D+1),Slope.piece r (component p r) u y:=by
  let m:=y/u
  have hym:m*u=y:=div_mul_cancel₀ _ hu
  have hh:=Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((lineDegRadial p m).trans h)) u
  rw[lineEval,add_zero,hym] at hh
  refine hh.trans (sumExt rfl fun r _=>?_)
  rw[lineCoeff,←pieceOnRay,hym]
 exact closure_minimal (s:=({0}:Set ℝ)ᶜ) (fun u hu=>he u hu)
  (isClosed_eq (by
   apply p.continuous_eval.comp (show Cts (fun t=>(![t,y]:Fin 2->ℝ)) from ?_)
   exact continuous_pi fun i=>by fin_cases i <;> simp <;> fun_prop) (by
   unfold Slope.piece
   fun_prop)) (dense_compl_singleton 0 x)
lemma degOfComps{p:Poly}{D:ℕ}
  (h:∀r>D,component p r=0):p.totalDegree<=D:=by
 let term (r j:ℕ):Poly:=
  C ((component p r).coeff j)*X 0^(r-j)*X 1^j
 have he:p=∑ r∈range (D+1),∑ j∈range (r+1),term r j:=by
  apply valExt
  rintro⟨x,y⟩
  rw[valExpand (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr h)]
  simp[value,term,Slope.piece]
 rw[he]
 refine(totalDegree_finsetSum _ _).trans (Finset.sup_le fun r hr=>?_)
 refine(totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj=>?_)
 unfold term
 refine(totalDegree_mul _ _).trans ?_
 rw[C_mul',totalDegree_X_pow]
 exact(Nat.add_le_add_right ((totalDegree_smul_le _ _).trans (totalDegree_X_pow _ _).le) j).trans
  (by rw[Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))];exact (Nat.le_of_lt_succ (mem_range.mp hr)))
end
end RC.FR.Moment
end

section
open Finset
open scoped Classical
namespace RC.FR.Slope
variable{Sit Lbl σ:Type*}
section
variable{rAt:Sit->F3->Lbl}{m:Lbl->ℝ}
  {v:Lbl->σ->ℝ}{D:ℕ}
lemma linLe(x:Lbl->σ->ℝ)(V:Submodule ℝ (Lbl->ℝ))(h:1∈V)
  (hx:∀j,(fun i=>x i j)∈V):evalOn x 1<=V:=by
 let W:ℕ->Submodule ℝ (Lbl->ℝ):=fun n=>if n=0 then 1 else V
 change evalOn x 1<=W 1
 apply evalOnLe
 ·exact Submodule.one_le.mp (le_refl (1:Submodule ℝ (Lbl->ℝ)))
 ·intro a b hab
  unfold W
  split_ifs with ha hb
  ·exact le_rfl
  ·exact Submodule.one_le.mpr h
  ·omega
  ·exact le_rfl
 ·intro n hn j f hf
  have hz:n=0:=by omega
  subst n
  change f∈(1:Submodule ℝ (Lbl->ℝ)) at hf
  have hm:=Submodule.mul_mem_mul hf (hx j)
  rw[one_mul] at hm
  exact hm
lemma Frm.redrawLin(H:Frm rAt m v D):evalOn v 1<=redrawings rAt m:=linLe _ _ (redrawOne _ _) H.redraw
abbrev Expanded(Sit Lbl:Type*):=Lbl ⊕ Sit×ℝ
def extVal{M:Type*}[AddCommGroup M][Module ℝ M]
  (a:Sit->F3->Lbl)(f:Lbl->M):Expanded Sit Lbl->M:=Sum.elim f (fun w=>f (a w.1 0)+w.2•(f (a w.1 1)-f (a w.1 0)))
def extPt(a:Sit->F3->Lbl)(x:Lbl->σ->ℝ):Expanded Sit Lbl->σ->ℝ:=extVal a x
lemma extPtInr(e:Sit) (t:ℝ):
  extPt rAt v (.inr (e,t)) =
   joinPt (v (rAt e 0)) (v (rAt e 1)) t:=rfl
lemma extInr(f:Lbl->ℝ)(e:Sit)(t:ℝ):extVal rAt f (.inr (e,t)) =
   f (rAt e 0)+t*(f (rAt e 1)-f (rAt e 0)):=rfl
def extLin(a:Sit->F3->Lbl):
  (Lbl->ℝ) →ₗ[ℝ](Expanded Sit Lbl->ℝ) where
 toFun:=extVal a
 map_add' f g:=by
  funext w
  rcases w with i | ⟨e,t⟩
  ·rfl
  ·simp only[Pi.add_apply,extInr]
   ring
 map_smul' c f:=by
  funext w
  rcases w with i | ⟨e,t⟩
  ·rfl
  ·simp only[Pi.smul_apply,extInr,smEqMul,RingHom.id_apply]
   ring
lemma ext_mem{f:Lbl->ℝ}(hf:f∈evalOn v 1):
  extVal rAt f∈evalOn (extPt rAt v) 1:=by
 have he:evalOn (extPt rAt v) 1<=(extLin rAt).range:=by
  apply linLe
  ·refine⟨1,?_⟩
   change extVal rAt (1:Lbl->ℝ)=1
   funext w
   rcases w with i | ⟨e,t⟩
   ·rfl
   ·simp only[extInr,Pi.one_apply,sub_self,mul_zero,add_zero]
  ·exact fun j=>⟨fun i=>v i j,funext fun w=>by cases w <;> rfl⟩
 obtain⟨p,hp,rfl⟩:=memEvalOn.mp hf
 let F:=fun w=>MvPolynomial.eval (extPt rAt v w) p
 have hF:F∈evalOn (extPt rAt v) 1:=memEvalOn.mpr ⟨p,hp,rfl⟩
 obtain⟨g,hg⟩:=LinearMap.mem_range.mp (he hF)
 have he':g=fun i=>MvPolynomial.eval (v i) p:=
  funext fun i=>congrFun hg (.inl i)
 rw[←he']
 change extVal rAt g=F at hg
 rw[hg]
 exact hF
lemma Frm.extZero(H:Frm rAt m v D){n:ℕ}(hn:n<=D+1)
  {F:Expanded Sit Lbl->ℝ}(hf:F∈evalOn (extPt rAt v) n)
  (hz:∀i,F (.inl i)=0)(e:Sit)(t:ℝ):F (.inr (e,t))=0:=by
 obtain⟨p,hp,rfl⟩:=memEvalOn.mp hf
 exact H.closed p (hp.trans hn) hz e t
def ratio(a:Sit->F3->Lbl)(m:Lbl->ℝ)(e:Sit)(t:ℝ):ℝ:=(t-m (a e 0))/(m (a e 1)-m (a e 0))
section
variable(H:Frm rAt m v D)
include H
lemma Frm.distinct (e:Sit):
  m (rAt e 1)-m (rAt e 0)≠0:=
 sub_ne_zero.mpr fun h=>(by decide:(1:F3)≠0) (H.transverse e h)
lemma Frm.atSl(e:Sit)(t:ℝ):
  extVal rAt m (.inr (e,ratio rAt m e t))=t:=by
 rw[extInr,ratio,div_mul_cancel₀ _ (H.distinct e)]
 ring
lemma Frm.redrawAt{f:Lbl->ℝ}
  (hf:f∈evalOn v 1)(e:Sit)(r:F3):
  extVal rAt f (.inr (e,ratio rAt m e (m (rAt e r))))=f (rAt e r):=by
 rw[extInr,ratio]
 fin_cases r
 ·simp
 ·simp[div_self (H.distinct e)]
 ·exact(detTestJoin (redrawIff.mp (H.redrawLin hf) e)
   (fun h=>H.distinct e (sub_eq_zero.mpr h.symm))).symm
lemma Frm.extPtAt(e:Sit)(r:F3):extPt rAt v (.inr (e,ratio rAt m e (m (rAt e r))))=v (rAt e r):=funext fun j=>H.redrawAt (evalOnCoord _ j) e r
end
open Polynomial
variable{P:Lbl->RP}{r:ℕ}
lemma extCoeff(a:Sit->F3->Lbl)(P:Lbl->RP)(j:ℕ)
  (w:Expanded Sit Lbl):
  (extVal a P w).coeff j=extVal a (fun i=>(P i).coeff j) w:=by aesop
lemma extDeriv(a:Sit->F3->Lbl)(P:Lbl->RP)
  (w:Expanded Sit Lbl):
  derivative (extVal a P w)=extVal a (fun i=>derivative (P i)) w:=by
 rcases w with i | ⟨e,t⟩
 ·rfl
 ·simp[extVal,Sum.elim_inr,map_add,map_smul,map_sub]
lemma eval_mem(hm:m∈evalOn v 1)
  (hc:∀j,(fun i=>(P i).coeff j)∈evalOn v 1)
  (hd:∀i,(P i).natDegree<=r):
  (fun i=>(P i).eval (m i))∈evalOn v (r+1):=by
 have he:(fun i=>(P i).eval (m i)) =
   ∑ j∈range (r+1),(fun i=>(P i).coeff j)*m^j:=by
  funext i
  rw[eval_eq_sum_range' (Nat.lt_succ_of_le (hd i)),Finset.sum_apply]
  exact sumExt rfl fun j _=>by rw[Pi.mul_apply,Pi.pow_apply]
 rw[he]
 refine Submodule.sum_mem _ fun j hj=>?_
 have h:1+j*1<=r+1:=by rw[mul_one,add_comm];exact mem_range.mp hj
 exact evalOnMono v h (evalOnMulMem (hc j) (evalOnPowMem hm j))
section
variable(H:Frm rAt m v D)(hr:r<=D)(hc:∀j,(fun i=>(P i).coeff j)∈evalOn v 1)(hd:∀i,(P i).natDegree<=r)
include H hr hc hd
lemma Frm.extendEval(hz:∀i,(P i).eval (m i)=0)
  (e:Sit)(t:ℝ):
  (extVal rAt P (.inr (e,ratio rAt m e t))).eval t=0:=by
 have he (j:ℕ):(fun w=>(extVal rAt P w).coeff j) ∈
   evalOn (extPt rAt v) 1:=by
  simp_rw [extCoeff]
  exact ext_mem (hc j)
 have hh:=eval_mem (ext_mem H.slp) he ((fun w=>by
  rcases w with i | ⟨e,t⟩
  ·exact hd _
  ·apply natDegree_add_le_of_degree_le (hd _)
   exact(natDegree_smul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (hd _) (hd _)))))
 have h:=H.extZero (Nat.succ_le_succ hr) hh hz e (ratio rAt m e t)
 rwa[H.atSl e t] at h
end
end
section
open Polynomial
variable{rAt:Sit->F3->Lbl}{m h:Lbl->ℝ}
  {v:Lbl->σ->ℝ}{D r:ℕ}{P:Lbl->RP}
section
variable(H:Frm rAt m v D)(hr:r<=D)(hc:∀j,(fun i=>(P i).coeff j)∈evalOn v 1)(hd:∀i,(P i).natDegree<=r)(hz:∀i,(P i).eval (m i)=0)
include H hr hc hd hz
lemma Frm.facOnSpan(e:Sit):
  ∃q:RP,q.natDegree<=r-1 ∧
   (∀j,P (rAt e j)=(X-C (m (rAt e j)))*q) ∧
   ∀t,extVal rAt P (.inr (e,ratio rAt m e t))=(X-C t)*q:=by
 obtain⟨A,B,hspan,hlabel⟩:∃A B:RP, (∀t,extVal rAt P (.inr (e,ratio rAt m e t))=A+C t*B) ∧ ∀j,P (rAt e j)=A+C (m (rAt e j))*B:=by
  let B:=C (m (rAt e 1)-m (rAt e 0))⁻¹*(P (rAt e 1)-P (rAt e 0))
  let A:=P (rAt e 0)-C (m (rAt e 0))*B
  have he (t:ℝ):extVal rAt P (.inr (e,ratio rAt m e t))=A+C t*B:=by
   simp only[extVal,Sum.elim_inr,ratio,Polynomial.smul_eq_C_mul,div_eq_mul_inv,
    map_mul,map_sub,A,B]
   ring
  refine⟨A,B,he,?_⟩
  intro j
  rw[←he]
  exact Polynomial.ext fun k=>by rw[extCoeff,H.redrawAt (hc k)]
 have hA:A+X*B=0:=by
  apply Polynomial.funext
  intro t
  have hh:=H.extendEval hr hc hd hz e t
  rw[hspan,eval_add,eval_mul,eval_C] at hh
  rwa[eval_add,eval_mul,eval_X,eval_zero]
 have he (t:ℝ):A+C t*B=(X-C t)*(-B):=by
  rw[eq_neg_of_add_eq_zero_left hA]
  ring
 refine⟨-B,?_,fun j=>(hlabel j).trans (he _),fun t=>(hspan t).trans (he t)⟩
 by_cases hn:-B=0
 ·simp[hn]
 have hh:=hd (rAt e 0)
 rw[hlabel,he,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at hh
 omega
lemma Frm.vanishHigh
  (hz':∀i,(P i).derivative.eval (m i)=0):P=0:=by
 funext i
 obtain⟨e,j,rfl⟩:=H.used i
 obtain⟨q,_,hlabel,hspan⟩:=H.facOnSpan hr hc hd hz e
 have hq:q=0:=by
  apply Polynomial.funext
  intro t
  have h:(extVal rAt P (.inr (e,ratio rAt m e t))).derivative.eval t=0:=by
   have hc' (j:ℕ):(fun i=>(P i).derivative.coeff j)∈evalOn v 1:=by
    have hh:=Submodule.smul_mem (evalOn v 1) ((j:ℝ)+1) (hc (j+1))
    simpa only[coeff_derivative,Pi.smul_def,smEqMul,mul_comm] using hh
   have hd' i:=(natDegree_derivative_le (P i)).trans ((Nat.sub_le _ _).trans (hd i))
   rw[extDeriv]
   exact H.extendEval hr hc' hd' hz' e t
  rw[hspan] at h
  simpa only[derivative_mul,map_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_zero] using h
 rw[hlabel,hq,mul_zero]
 rfl
end
def Reduced(a:Sit→F3→Lbl) (m h:Lbl→ℝ) (v:Lbl→σ→ℝ)
  (d:ℕ) (target:Lbl→ℝ→ℝ):Prop:=
 ∃P:ℕ→Lbl→RP,
  (∀r≤d+1,∀j,(fun i=>(P r i).coeff j)∈evalOn v 1) ∧
  (∀e,∃q:RP,q.natDegree≤d ∧
   ∀j,P (d+1) (a e j)=(X-C (m (a e j)))*q) ∧
  ∀i x,target i x=∑ r∈range (d+2),piece r (P r i) x (m i*x+h i)
lemma Frm.reduce(H:Frm rAt m v D) {d:ℕ} (hD:d+1<=D)
  {target:Lbl->ℝ->ℝ} (hp:Represents m h v d D target):
  Reduced rAt m h v d target:=by
 let⟨P,hd,hc,hz,hz',he⟩:=hp
 refine⟨P,fun r hr=>hc r (hr.trans hD),?_,?_⟩
 ·intro e
  let⟨q,hq,hl,_⟩:=H.facOnSpan hD (hc _ hD) (hd _ hD)
   (hz _ hD (Nat.lt_succ_self _)) e
  exact⟨q,hq,hl⟩
 ·intro i x
  rw[he]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hD))
  intro r hr hr'
  have h:=Nat.le_of_lt_succ (mem_range.mp hr)
  have h':d+1<r:=by rw[mem_range] at hr';omega
  rw[H.vanishHigh h (hc _ h) (hd _ h) (hz _ h (by omega)) (hz' _ h h')]
  simp[piece]
end
end RC.FR.Slope
end

section
open Finset MvPolynomial
open scoped Classical
namespace RC.FR.Moment
variable{σ:Type*}
section
variable{Lbl Sit:Type*}[FinT σ]{m h:Lbl->ℝ}
  {v:Lbl->σ->ℝ}{d D:ℕ}
def Spans(v:Lbl->σ->ℝ):Prop:=∀a:σ->ℝ,(∀i,∑ j,v i j*a j=0)->a=0
lemma projCoeffMem(v:Lbl->σ->ℝ)(G:σ->Poly)(r k:ℕ):
  (fun i=>(component (proj (v i) G) r).coeff k)∈evalOn v 1:=by
 have he:(fun i=>(component (proj (v i) G) r).coeff k) =
   ∑ j,(component (G j) r).coeff k•(fun i=>v i j):=by
  funext i
  rw[compCoeffProj,Finset.sum_apply]
  exact sumExt rfl fun j _=>by rw[Pi.smul_apply,smEqMul,mul_comm]
 rw[he]
 exact Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (evalOnCoord _ _)
lemma evalVanish{p:Poly}{m:ℝ}(hd:(dSl m)^[d+1] p=0)
  {r:ℕ}(hr:d<r):(component p r).eval m=0:=by
 rw[←lineCoeff]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt ((lineDeg hd 0).trans_lt hr)
lemma derivVanish{p:Poly} {m:ℝ} (hd:(dSl m)^[d+1] p=0)
  {r:ℕ} (hr:d+1<r):(component p r).derivative.eval m=0:=by
 cases r with
 | zero=>omega
 | succ r =>
  rw[compVert]
  exact evalVanish (d:=d) (by rw[iterateVert,hd,map_zero]) (by omega)
lemma degReduction{rAt:Sit->F3->Lbl}
  (H:Slope.Frm rAt m v D) (hs:Spans v)
  (G:σ->Poly) (hG:∀j,(G j).totalDegree<=D)
  (hd:∀i,(dSl (m i))^[d+1] (proj (v i) G)=0):
  ∀j,(G j).totalDegree<=d+1:=by
 intro j
 apply degOfComps
 intro r hr
 by_cases h:r<=D
 ·have he:=H.vanishHigh h (projCoeffMem v G r)
   (fun i=>compDeg _ _) (fun i=>evalVanish (hd i) (by omega))
   (fun i=>derivVanish (hd i) hr)
  apply Polynomial.ext
  intro k
  rw[Polynomial.coeff_zero]
  exact congrFun (by
   apply hs
   intro i
   rw[←compCoeffProj]
   exact(congrArg (fun p:RP=>p.coeff k) (congrFun he i)).trans
    (Polynomial.coeff_zero k)) j
 ·exact Polynomial.coeff_eq_zero_of_natDegree_lt
   (((radialDeg _).trans (hG j)).trans_lt (lt_of_not_ge h))
end
section
def part(ρ:ℝ)(i:Fin 2)(n:ℕ)(p:Poly):Poly:=C ((n+2:ℕ):ℝ)*(pderiv i (shell ρ)*p)+shell ρ*pderiv i p
def step(ρ m:ℝ)(n:ℕ)(p:Poly):Poly:=part ρ 0 n p+C m*part ρ 1 n p
def shift(ρ m:ℝ):ℕ->Poly->Poly
 | 0,p=>p
 | n+1,p=>shift ρ m n (step ρ m n p)
lemma partSpec(ρ:ℝ) (i:Fin 2) (n:ℕ) (p:Poly):
  pderiv i (shell ρ^(n+2)*p)=shell ρ^(n+1)*part ρ i n p:=by
 rw[pderiv_mul,pderiv_pow,part,map_natCast,show n+2-1=n+1 by omega,
  pow_succ (shell ρ) (n+1)]
 ring
lemma stepSpec(ρ m:ℝ)(n:ℕ)(p:Poly):
  dSl m (shell ρ^(n+2)*p)=shell ρ^(n+1)*step ρ m n p:=by
 rw[dSl,partSpec,partSpec,step]
 ring
lemma shiftSpec(ρ m:ℝ) (n:ℕ) (p:Poly):
  (dSl m)^[n] (shell ρ^(n+1)*p)=shell ρ*shift ρ m n p:=by
 induction n generalizing p with
 | zero=>simp[shift]
 | succ n ih=>rw[Function.iterate_succ_apply,stepSpec,ih,shift]
lemma cutShell(ρ:ℝ)(p:Poly):
  (disk ρ).indicator (value (shell ρ*p))=wtd ρ p:=by
 funext z
 by_cases hz:z∈disk ρ
 ·rw[Set.indicator_of_mem hz,valMul,valShell,wtd,weight,max_eq_right
   (le_of_lt (show 0<ρ^2-z.1^2-z.2^2 from hz))]
 ·rw[Set.indicator_of_notMem hz,wtdOff _ hz]
lemma testEq(ρ:ℝ)(d:ℕ)(m:ℝ)(p:Poly):test ρ d m p=wtd ρ (shift ρ m (d+1) p):=by rw[test,shiftSpec,cutShell]
lemma degShell(ρ:ℝ):(shell ρ).totalDegree<=2:=by
 apply(totalDegree_sub _ _).trans
 apply max_le
 ·exact(totalDegree_sub _ _).trans (by rw[totalDegree_C,totalDegree_X_pow];decide)
 ·exact(totalDegree_X_pow _ _).le
lemma degPart(ρ:ℝ)(i:Fin 2)(n:ℕ)(p:Poly):
  (part ρ i n p).totalDegree<=p.totalDegree+1:=by
 apply(totalDegree_add _ _).trans
 apply max_le
 ·rw[C_mul']
  refine(totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans ?_)
  have hd:=degPderiv i (shell ρ)
  have hs:=degShell ρ
  omega
 ·by_cases hz:p.totalDegree=0
  ·have he:pderiv i p=0:=by
    rw[totalDegree_eq_zero_iff_eq_C.mp hz,pderiv_C]
   rw[he,mul_zero,totalDegree_zero]
   exact Nat.zero_le _
  ·apply(totalDegree_mul _ _).trans
   have hd:=degPderiv i p
   have hs:=degShell ρ
   omega
lemma degree_shift(ρ m:ℝ)(n:ℕ)(p:Poly):(shift ρ m n p).totalDegree<=p.totalDegree+n:=by induction n generalizing p with
 | zero=>simp[shift]
 | succ n ih =>
  rw[shift]
  exact(ih _).trans (by have:=(show (step ρ m n p).totalDegree<=p.totalDegree+1 from by
   refine(totalDegree_add _ _).trans (max_le (degPart _ _ _ _) ?_)
   rw[C_mul']
   exact(totalDegree_smul_le _ _).trans (degPart _ _ _ _));omega)
lemma shiftLin(ρ m:ℝ)(n:ℕ)(p q:Poly)(c:ℝ):
  shift ρ m n (p+C c*q)=shift ρ m n p+C c*shift ρ m n q:=by
 induction n generalizing p q with
 | zero=>rfl
 | succ n ih =>
  have he:step ρ m n (p+C c*q)=step ρ m n p+C c*step ρ m n q:=by
   simp only[step,part,map_add,pderiv_C_mul]
   ring
  rw[shift,he,ih,shift,shift]
lemma shiftPoly(ρ:ℝ)(n:ℕ)(p:Poly):∃T:Polynomial Poly,∀m:ℝ,shift ρ m n p=T.eval (C m):=by induction n generalizing p with
 | zero=>exact⟨Polynomial.C p,fun m=>by rw[shift,Polynomial.eval_C]⟩
 | succ n ih =>
  let⟨A,hA⟩:=ih (part ρ 0 n p)
  let⟨B,hB⟩:=ih (part ρ 1 n p)
  refine⟨A+Polynomial.X*B,fun m=>?_⟩
  rw[shift,step,shiftLin,hA,hB,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X]
lemma testAsSum(ρ:ℝ)(d:ℕ)(p:Poly):
  ∃(N:ℕ)(q:ℕ->Poly),∀m z,
   test ρ d m p z=∑ j∈range N,m^j*wtd ρ (q j) z:=by
 obtain⟨T,hT⟩:=shiftPoly ρ (d+1) p
 refine⟨T.natDegree+1,T.coeff,fun m z=>?_⟩
 rw[testEq,hT,Polynomial.eval_eq_sum_range,wtd,value,map_sum,mul_sum]
 refine sumExt rfl fun j _=>?_
 rw[map_mul,map_pow,eval_C,wtd,value]
 ring
end
section
open MeasureTheory Filter Topology
lemma contVal(p:Poly):Cts (value p):=by
 apply p.continuous_eval.comp (show Cts (fun z:Pt=>(![z.1,z.2]:Fin 2->ℝ)) from ?_)
 exact continuous_pi fun i=>by fin_cases i <;> simp <;> fun_prop
lemma contWt(ρ:ℝ):Cts (weight ρ):=by
 unfold weight
 fun_prop
lemma contWtd(ρ:ℝ)(p:Poly):Cts (wtd ρ p):=(contWt ρ).mul (contVal p)
lemma openDisk(ρ:ℝ):IsOpen (disk ρ):=isOpen_lt continuous_const (show Cts (fun z:Pt=>ρ^2-z.1^2-z.2^2) by fun_prop)
lemma diskBds{ρ:ℝ}{z:Pt}(hz:z∈disk ρ):
  |z.1|<=|ρ|∧|z.2|<=|ρ|:=by
 change 0<ρ^2-z.1^2-z.2^2 at hz
 rw[←sq_le_sq,←sq_le_sq]
 constructor <;> nlinarith[sqNN z.1,sqNN z.2]
lemma compactOfOff{ρ:ℝ} {f:Pt->ℝ} (hf:∀z ∉ disk ρ,f z=0):
  HasCompactSupport f:=by
 refine HasCompactSupport.of_support_subset_isCompact
  (isCompact_Icc (a:=(-|ρ|,-|ρ|)) (b:=(|ρ|,|ρ|))) ?_
 intro z hz
 obtain⟨hu,hv⟩:=diskBds (by
  by_contra h
  exact hz (hf z h))
 obtain⟨ha,hb⟩:=abs_le.mp hu
 obtain⟨hc,hd⟩:=abs_le.mp hv
 exact⟨⟨ha,hc⟩,hb,hd⟩
lemma weight_nonneg(ρ:ℝ)(z:Pt):0<=weight ρ z:=leMaxL _ _
lemma weight_pos{ρ:ℝ}{z:Pt}(hz:z∈disk ρ):0<weight ρ z:=lt_of_lt_of_le hz (leMaxR _ _)
lemma nonzeroInDisk{ρ:ℝ} (hρ:0<ρ) {p:Poly} (hp:p≠0):
  ∃z∈disk ρ,value p z≠0:=by
 by_contra! hz
 have hl m:line m 0 p=0:=by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply infinite_of_mem_nhds (0:ℝ)
  have hc:Cts (fun t:ℝ=>(t,m*t+0)):=by fun_prop
  have hm:(fun t:ℝ=>(t,m*t+0)) 0∈disk ρ:=by
   simpa[disk] using sq_pos_of_pos hρ
  refine mem_of_superset ((hc.isOpen_preimage _ (openDisk ρ)).mem_nhds hm) ?_
  intro x hx
  exact(lineEval _ _ _ _).trans (hz _ hx)
 apply hp
 apply valExt
 rintro⟨x,y⟩
 have hc:Cts (fun t=>value p (t,y)):=
  (contVal p).comp (continuous_id.prodMk continuous_const)
 rw[valZero]
 exact closure_minimal (by
  intro t ht
  have e:=lineEval (y/t) 0 p t
  rw[hl,Polynomial.eval_zero,add_zero,div_mul_cancel₀ _ (show t≠0 from ht)] at e
  exact e.symm) (isClosed_eq hc continuous_const) (dense_compl_singleton 0 x)
end
end RC.FR.Moment
end

section
open Finset MeasureTheory Filter Topology
open scoped Classical
namespace RC.FR.Transverse
open Moment
open Sweep (Off along integralDifference sumErr toZero closeLim)
variable{C M a ρ ε:ℝ}
def hit(m h m' h':ℝ):Pt:=let x:=(h'-h)/(m-m')
 (x,m*x+h)
def viaQ(f:Pt->ℝ)(m h:ℝ)(q:RP):ℝ:=∫ x:ℝ,f (x,m*x+h)*q.eval x
@[simp] lemma viaQOne(f:Pt->ℝ)(m h:ℝ):viaQ f m h 1=along f m h:=by simp[viaQ,along]
def Bdd(C:ℝ)(q:RP):Prop:=q.natDegree≤2∧∀j≤2,|q.coeff j|≤C
lemma Bdd.one(hc:1<=C):Bdd C 1:=by
 refine⟨by simp,fun j _=>?_⟩
 rw[Polynomial.coeff_one]
 split <;> simp <;> linarith
lemma Bdd.mono{q:RP}{D:ℝ}(hq:Bdd C q)(h:C<=D):Bdd D q:=⟨hq.1,fun j hj=>(hq.2 j hj).trans h⟩
abbrev Coeffs(C:ℝ):=↥(Metric.closedBall (0:F3->ℝ) C)
def Bdd.pack{q:RP}(hq:Bdd C q):Coeffs C:=⟨fun j=>q.coeff j.val,by
  rw[Metric.mem_closedBall,dist_zero_right]
  apply(pi_norm_le_iff_of_nonneg ((absNN _).trans (hq.2 0 (by decide)))).mpr
  intro j
  rw[Real.norm_eq_abs]
  exact hq.2 _ (Nat.le_of_lt_succ j.isLt)⟩
def polyval(v:Coeffs C)(x:ℝ):ℝ:=∑ j:F3,v.1 j*x^j.val
lemma Bdd.eval{q:RP} (hq:Bdd C q) (x:ℝ):
  polyval hq.pack x=q.eval x:=by
 rw[Polynomial.eval_eq_sum_range' (n:=3) (Nat.lt_succ_iff.mpr hq.1)]
 exact Fin.sum_univ_eq_sum_range (fun j=>q.coeff j*x^j) 3
lemma contPolyval(C:ℝ):
  Cts (fun w:Coeffs C×ℝ=>polyval w.1 w.2):=by
 unfold polyval
 exact continuous_finsetSum _ fun j _ =>
  ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).mul
   (continuous_snd.pow _)
def Fits(Ω:Set Pt)(M:ℝ):Prop:=∀z∈Ω,‖z‖<M
lemma Fits.off{Ω:Set Pt}{f:Pt->ℝ}(h:Fits Ω M)(hf:∀z∉Ω,f z=0):Off f M:=fun z hz=>hf z fun h'=>(h z h').not_ge hz
lemma fitsDisk(ρ:ℝ):Fits (disk ρ) (|ρ|+1):=by
 intro z hz
 obtain⟨h₁,h₂⟩:=diskBds hz
 rw[Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
 exact(max_le h₁ h₂).trans_lt (lt_add_one _)
lemma fitsBall(M:ℝ):Fits {z | ‖z‖<M} M:=fun _ h=>h
lemma offGr{f:Pt->ℝ}(h:Off f M)(x y:ℝ)(hx:M<=|x|):
  f (x,y)=0:=by
 apply h
 rw[Prod.norm_def]
 exact le_max_of_le_left (Real.norm_eq_abs x ▸ hx)
lemma uniformFam{P:Type*}[MetricSpace P][CompactSpace P]
  {f:P->Pt->ℝ}(hf:Cts (Function.uncurry f))(hs:∀p,Off (f p) M):
  UniformContinuous (Function.uncurry f):=by
 apply HasCompactSupport.uniformContinuous_of_continuous _ hf
 apply HasCompactSupport.of_support_subset_isCompact
  (isCompact_univ (X:=P) |>.prod (isCompact_closedBall (0:Pt) M))
 intro w hw
 refine⟨Set.mem_univ _,?_⟩
 rw[Metric.mem_closedBall,dist_zero_right]
 exact le_of_not_gt fun h=>hw (hs _ _ h.le)
lemma avgErr{Lbl:Type*} {I:Fset Lbl} {R:ℕ} (hr:0<R)
  (hc:0<=C) (hI:(I.card:ℝ)<=C*R) {g f f':Lbl->ℝ} {e:ℝ} (he:0<=e)
  (hg:∀l∈I,|g l|<=C) (hf:∀l∈I,|f l-f' l|<=e):
  |(∑ l∈I,g l*f l)/(R:ℝ)-(∑ l∈I,g l*f' l)/(R:ℝ)|<=C^2*e:=by
 have hp:(0:ℝ)<R:=by positivity
 rw[←sub_div,abs_div,absOfPos hp,div_le_iff₀ hp]
 refine(sumErr _ _ _ (C*e) ?_).trans ?_
 ·intro l hl
  rw[←mul_sub,abs_mul]
  exact mul_le_mul (hg _ hl) (hf _ hl) (absNN _) hc
 exact(mulLeR hI (mulNN hc he)).trans_eq (by ring)
lemma integralErr{E:Type*}[NormedAddCommGroup E][ProperSpace E]
  [MeasureSpace E][IsFiniteMeasureOnCompacts (volume:Measure E)]
  {f g:E->ℝ}(hf:Integrable f)(hg:Integrable g)(hs:Off f M)(ht:Off g M)
  (he:∀x,|f x-g x|<=ε):
  |(∫ x,f x)-∫ x,g x|<=ε*volume.real (Metric.closedBall (0:E) M):=by
 rw[←integral_sub hf hg,←Real.norm_eq_abs]
 rw[←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Metric.closedBall (0:E) M)]
 ·apply norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
  intro x _
  rw[Real.norm_eq_abs]
  exact he x
 intro x hx
 rw[Metric.mem_closedBall,dist_zero_right,not_le] at hx
 rw[hs _ hx.le,ht _ hx.le,sub_self]
end RC.FR.Transverse
end

section
open Finset MeasureTheory
open scoped Classical
namespace RC.FR.Section
open Moment Transverse
variable{Sit Lbl σ:Type*}
def foot(m h:ℝ):=-m*h/(1+m^2)
def rad2(m h:ℝ):=h^2/(1+m^2)
def clearance(L t:ℝ):=16*(1+L^2)*t^2
def carries(a:Sit->F3->Lbl)(i:Lbl)(e:Sit):Prop:=∃r,a e r=i
structure Good[FinT Sit] [FinT Lbl] (a:Sit->F3->Lbl)
  (X:Sit->R2) (m h:Lbl->ℝ) (L sep ρ t c:ℝ) (R:ℕ):Prop where
 inc:Inc a X m h
 posR:0<R
 bdd:∀e,(X e).1^2+(X e).2^2<=3
 slopes:∀i,|m i|<=L
 sepd:∀e r s,r≠s->sep<=|m (a e r)-m (a e s)|
 pairs:∀i j,i≠j ->
  (Finset.univ.filter fun e=>carries a i e∧carries a j e).card<=2
 ins:∀i,rad2 (m i) (h i)<ρ^2
 rich:∀i x,|x-foot (m i) (h i)|<=3*t ->
  c*R<=((Finset.univ.filter fun e=>carries a i e∧|(X e).1-x|<=t).card:ℝ)
 few:((Finset.univ.filter fun i=>ρ^2-clearance L t<=rad2 (m i) (h i)).card:ℝ) <=
  c*R/10
structure Witness[FinT Lbl] [FinT σ] (a:Sit->F3->Lbl)
  (X:Sit->R2) (m h:Lbl->ℝ) (v:Lbl->σ->ℝ)
  (ρ ε:ℝ) (R d:ℕ) (q:Lbl->RP):Prop where
 degree:∀i,(q i).natDegree<=d
 bdd:∀i,Bdd 1 (q i)
 compatible:Compatible a m fun e r=>(q (a e r)).eval (X e).1
 orthogonal:∀G:σ->Poly,(∀j,(G j).totalDegree<=d+1) ->
  (∀i,(dSl (m i))^[d+1] (proj (v i) G)=0) ->
  ∑ i,viaQ (wtd ρ (proj (v i) G)) (m i) (h i) (q i)=0
 energy:ε*R<=∑ i,viaQ (weight ρ) (m i) (h i) ((q i)^2)
end RC.FR.Section
end

section
open Filter Topology MeasureTheory Finset
open scoped Classical
namespace RC.FR.Sweep
open Arrays
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
section
structure Cut(P:B.Phys D)(G:Sched D.tests) where
 K:ℕ
 big:reachDisk P.A<=K
 ρ:ℝ
 t:ℝ
 c:ℝ
 positive:0<ρ
 lo:1<=ρ^2
 upper:ρ^2<=2
 length:0<t
 short:t<=1/2
 density:0<c
 thin:margin L t<=1
def badNodes(w:Vw)(G:Sched D.tests)(B:Rtd S)(K:ℕ):=(w.nodes B K).filter (fun p=>B.bad G w.j p.val)
lemma memBad{p:B.Nd}:p∈badNodes w G B K↔p∈w.nodes B K∧B.bad G w.j p.val:=memFilt
lemma Surv.badLim(s:Surv P G F Y) (K:ℕ):
  LimF (fun i=>((badNodes (Y i) G B K).card:ℝ)/((Y i).R:ℝ)^2) F (𝓝 0):=
 squeeze_zero' (.of_forall fun _=>by positivity) (.of_forall fun _ =>
  divLeR ((by
   rw[gateSum]
   exact Nat.cast_le.mpr (card_le_card_of_injOn Subtype.val
    (fun p hp=>memFilt.mpr ⟨memNodes.mp (memBad.mp hp).1,(memBad.mp hp).2⟩)
    Subtype.val_injective.injOn))) (sqNN _)) (s.small K)
namespace Cut
variable(A:Cut P G)(w:Vw)
def dist2(l:B.Car):=radius2 (B.slp l) (w.off P l)
def band:=(w.active G B A.K).filter fun l=>|dist2 (P:=P) w l-A.ρ^2|<=margin L A.t
def damaged(l:B.Car):=(badNodes w G B A.K).filter (B.inc l)
def removed:=(w.active G B A.K).filter fun l=>A.c*w.R<(A.damaged w l).card
def keep:=(w.active G B A.K).filter fun l =>
 dist2 (P:=P) w l<A.ρ^2∧l∉A.removed w
def mks:=(w.nodes B A.K).filter fun p=>B.sel D p ∧
 len2 (w.site P p)<=A.ρ^2+margin L A.t∧∀r,B.rAt p r∈A.keep w
variable{w}
lemma memBand{l:B.Car}:l∈A.band w↔l∈w.active G B A.K∧|dist2 (P:=P) w l-A.ρ^2|<=margin L A.t:=memFilt
lemma memKeep{l:B.Car}:l∈A.keep w↔l∈w.active G B A.K ∧
   dist2 (P:=P) w l<A.ρ^2∧l∉A.removed w:=memFilt
lemma memRemoved{l:B.Car}:l∈A.removed w↔l∈w.active G B A.K∧A.c*w.R<(A.damaged w l).card:=memFilt
lemma memMks{p:B.Nd}:p∈A.mks w↔p∈w.nodes B A.K∧B.sel D p ∧
   len2 (w.site P p)<=A.ρ^2+margin L A.t∧∀r,B.rAt p r∈A.keep w:=memFilt
lemma live{l:B.Car}(hl:l∈A.keep w):B.live D l:=(memAct.mp (A.memKeep.mp hl).1).1
lemma removedCard(w:Vw):
  ((A.removed w).card:ℝ)*(A.c*w.R)<=3*((badNodes w G B A.K).card:ℝ):=by
 rw[←nsmul_eq_mul,←sum_const]
 exact(sumLe (fun l hl=>(A.memRemoved.mp hl).2.le)).trans
  ((by
   let W:=badNodes w G B A.K
   have hh (r:F3):∑ l∈roleSet B (A.removed w) r,((A.damaged w l).card:ℝ)<=(W.card:ℝ):=by
    have hu:∑ l∈roleSet B (A.removed w) r,∑ p∈W,gate (B.inc l p) <=
      ∑ _p∈W,(1:ℝ):=by
     rw[sum_comm]
     apply sumLe
     intro p _
     rw[gateSum]
     apply Nat.cast_le_one.mpr
     refine card_le_one.mpr fun l hl j hj=>?_
     obtain⟨h₁,h₂⟩:=memFilt.mp hl
     obtain⟨h₃,h₄⟩:=memFilt.mp hj
     have he:=B.incRole h₂
     have he':=B.incRole h₄
     rw[(memRoleSet.mp h₁).2] at he
     rw[(memRoleSet.mp h₃).2] at he'
     exact he.symm.trans he'
    simpa only[gateSum,sum_const,nsmul_eq_mul,mul_one,damaged,W] using hu
   rw[roleSum]
   simpa using sumLe (s:=univ) (fun r _=>hh r)))
lemma removedLim(s:Surv P G F Y):
  LimF (fun i=>((A.removed (Y i)).card:ℝ)/(Y i).R) F (𝓝 0):=by
 have hh:=((s.badLim A.K).const_mul 3).div_const A.c
 rw[mul_zero,zero_div] at hh
 apply squeeze_zero' (.of_forall fun _=>by positivity) _ hh
 filter_upwards[s.pos] with i hi
 have hc:=A.density
 have hr:0<((Y i).R:ℝ):=by exact_mod_cast hi
 field_simp
 nlinarith[A.removedCard (Y i)]
end Cut
end
section
namespace Cut
variable(A:Cut P G)
def role(w:Vw)(p:A.mks w)(r:F3):A.keep w:=⟨B.rAt p.val r,(A.memMks.mp p.property).2.2.2 r⟩
def X(w:Vw)(p:A.mks w):=w.site P p.val
def m(w:Vw)(l:A.keep w):=B.slp l.val
def h(w:Vw)(l:A.keep w):=w.off P l.val
def feat(w:Vw)(v:B.Decor d)(l:A.keep w):=v l.val
lemma inc(w:Vw):Inc (A.role w) (A.X w) (A.m w) (A.h w):=
 fun p r=>w.siteInc P (B.incAt p.val r)
lemma carries{p:A.mks w}{l:A.keep w}:
  Section.carries (A.role w) l p↔B.inc l.val p.val:=by
 constructor
 ·rintro⟨r,rfl⟩
  exact B.incAt _ _
 rintro⟨r,hr⟩
 exact⟨r,Subtype.ext hr⟩
lemma nodeDisk{p:B.Nd}(hp:p∈A.mks w):
  len2 (w.site P p)<=3:=by
 obtain⟨_,_,hx,_⟩:=A.memMks.mp hp
 exact hx.trans (by linarith[A.upper,A.thin])
lemma markFail{p:B.Nd}(hn:p∈w.nodes B A.K)
  (hp:B.sel D p)(hz:len2 (w.site P p)<=A.ρ^2+margin L A.t)
  (hb:¬B.bad G w.j p.val)(hf:p∉A.mks w):
  ∃r,B.rAt p r∉A.keep w∧B.rAt p r∈A.band w∪A.removed w:=by
 let⟨r,hr⟩:=not_forall.mp (fun h =>
  hf (A.memMks.mpr ⟨hn,hp,hz,h⟩))
 refine⟨r,hr,?_⟩
 have ha:B.rAt p r∈w.active G B A.K:=
  memAct.mpr ⟨P.good.selLive hp _,(p,r),rfl,hn,hb⟩
 by_cases hd:B.rAt p r∈A.removed w
 ·exact memUnR _ hd
 apply memUnL _ (A.memBand.mpr ⟨ha,?_⟩)
 rw[absOfNN (sub_nonneg.mpr (le_of_not_gt fun h=>hr (A.memKeep.mpr ⟨ha,h,hd⟩))),sub_le_iff_le_add,add_comm]
 exact(rad2Le (w.siteInc P (B.incAt p r))).trans hz
def registered(w:Vw)(l:A.keep w)(x:ℝ):=univ.filter fun p:A.mks w=>Section.carries (A.role w) l p∧|(A.X w p).1-x|<=A.t
lemma retain{l:A.keep w}{x:ℝ}(V:Fset B.Nd)
  (hV:∀p∈V,p∈w.nodes B A.K∧B.sel D p∧B.inc l.val p ∧
   |(w.site P p).1-x|<=A.t∧len2 (w.site P p)<=A.ρ^2+margin L A.t):
  V.card<=(A.registered w l x).card+(A.damaged w l.val).card +
   ((A.band w).card+(A.removed w).card)*2:=by
 let T:=(A.band w∪A.removed w) \ A.keep w
 let H:=fun j=>V.filter (B.inc j)
 let W:=(A.registered w l x).image Subtype.val
 have hf:V⊆W∪A.damaged w l.val∪T.biUnion H:=by
  intro p hp
  have⟨h₁,h₂,h₃,h₄,h₅⟩:=hV p hp
  by_cases h:p∈A.mks w
  ·exact memUnL _ (memUnL _ (inImg.mpr
    ⟨⟨p,h⟩,memFilt.mpr ⟨mem_univ _,A.carries.mpr h₃,h₄⟩,rfl⟩))
  by_cases hb:B.bad G w.j p.val
  ·exact memUnL _ (memUnR _ (memFilt.mpr ⟨memBad.mpr ⟨h₁,hb⟩,h₃⟩))
  have⟨r,hk,hm⟩:=A.markFail h₁ h₂ h₅ hb h
  exact memUnR _ (mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨hm,hk⟩,
   memFilt.mpr ⟨hp,B.incAt p r⟩⟩)
 apply(cardLe hf).trans
 apply(card_union_le _ _).trans
 refine Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)) ?_
 have hi (j)(hj:j∈T):(H j).card<=2:=by
  exact B.pairCap (by
   intro he
   exact(mem_sdiff.mp hj).2 (he ▸ l.property)) _ (fun p hp=>⟨(hV p (memFilt.mp hp).1).2.2.1,(memFilt.mp hp).2⟩)
 apply card_biUnion_le.trans
 apply(sumLe hi).trans
 rw[sum_const,smEqMul]
 exact Nat.mul_le_mul_right _ ((cardLe sdiff_subset).trans (card_union_le _ _))
end Cut
end
section
namespace Cut
variable(A:Cut P G)
def Suitable(w:Vw):=Section.Good (A.role w) (A.X w) (A.m w) (A.h w)
 L a A.ρ A.t A.c w.R
lemma suitable(w:Vw) (hR:0<w.R)
  (hin:∀p:B.Nd,len2 (w.site P p)<=3->p∈w.nodes B (reachDisk P.A))
  (hband:((A.band w).card:ℝ)<=A.c*w.R/10)
  (hrem:((A.removed w).card:ℝ)<=A.c*w.R)
  (hs:∀l∈w.active G B A.K,∀x:ℝ,|x|<=5 ->
    ∃V:Fset B.Nd,10*A.c*w.R<=V.card ∧
     ∀p∈V,B.sel D p∧B.inc l p∧|(w.site P p).1-x|<=A.t):
  A.Suitable w:=by
 refine⟨A.inc w,hR,fun p=>A.nodeDisk p.property,
  fun l=>B.slBd _,fun p r s h=>P.blowup.transverse p.val p.val h,?_,
  fun i=>(A.memKeep.mp i.property).2.1,?_,?_⟩
 ·intro l j h
  let V:=univ.filter (fun p:A.mks w=>Section.carries (A.role w) l p ∧
   Section.carries (A.role w) j p)
  have hh:=B.pairCap (l:=l.val) (k:=j.val) (fun he=>h (Subtype.ext he))
   (V.image Subtype.val) (by
    intro p hp
    obtain⟨b,hb,rfl⟩:=inImg.mp hp
    exact⟨A.carries.mp (memFilt.mp hb).2.1,A.carries.mp (memFilt.mp hb).2.2⟩)
  rwa[card_image_of_injective _ Subtype.val_injective] at hh
 ·intro l x hx
  have hu:|x-nearest (B.slp l.val) (w.off P l.val)|<=3*A.t:=by
   simpa only[m,h,Section.foot,nearest,neg_mul] using hx
  obtain⟨hl,hd,_⟩:=A.memKeep.mp l.property
  have hb:=nearBd (hd.le.trans A.upper)
  have h₀:|x|<=5:=(abs_le.mpr (by
   constructor <;> linarith only[A.short,abs_le.mp hu,abs_le.mp hb]))
  obtain⟨V,hcard,hV⟩:=hs _ hl x h₀
  have hv:V.card<=(A.registered w l x).card+(A.damaged w l.val).card +
    ((A.band w).card+(A.removed w).card)*2:=by
   apply A.retain
   intro p hp
   obtain⟨h₁,h₂,h₃⟩:=hV p hp
   have hh:=nearRad hd (B.slBd _) hu (w.siteInc P h₂) h₃
   have he:=hin p (hh.trans (by linarith only[A.upper,A.thin]))
   exact⟨memNodes.mpr (boxMono (Nat.mul_le_mul_right _ A.big) (memNodes.mp he)),
    h₁,h₂,h₃,hh⟩
  change A.c*w.R<=((A.registered w l x).card:ℝ)
  have hr:=Nat.cast_le (α:=ℝ) |>.mpr hv
  push_cast at hr
  linarith only[hr,hcard,(by
   obtain⟨h,_,hh⟩:=A.memKeep.mp l.property
   exact le_of_not_gt (fun h'=>hh (A.memRemoved.mpr ⟨h,h'⟩))),hband,hrem,Nat.cast_nonneg (α:=ℝ) (A.band w).card]
 ·apply le_trans _ hband
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro l hl
  obtain⟨h₁,h₂,_⟩:=A.memKeep.mp l.property
  have he:A.ρ^2-margin L A.t<=dist2 (P:=P) w l.val:=(memFilt.mp hl).2
  exact A.memBand.mpr ⟨h₁,abs_le.mpr ⟨by linarith,by linarith⟩⟩
end Cut
lemma Surv.goodWins{Y:ℕ->Vw} (s:Surv P G U Y) (Z:B.Rte)
  (hY:∀i,(Y i).R=i) (K:ℕ) (hK:reachDisk P.A<=K):
  ∃A:Cut P G,A.K=K∧∀ᶠ i in U,A.Suitable (Y i):=by
 let⟨C,hC,hc⟩:=s.count Z K
 let⟨c,hc',hs⟩:=s.selected Z K
 let⟨t,ρ,ht,ht',_,hm,hρ,hρ₁,hρ₂,ha⟩:=
  annulus (fun i=>(Y i).active G B K) (fun i=>Cut.dist2 (P:=P) (Y i))
   (by positivity:0<16*(1+L^2)) (by positivity:0<c/100) hC (by
    simpa only[hY] using hc)
 let A:Cut P G:=⟨K,hK,ρ,t,c*t/10,hρ,hρ₁,hρ₂,ht,ht',by positivity,hm⟩
 refine⟨A,rfl,?_⟩
 filter_upwards[s.pos,s.ins,ha,hs t ht (by linarith),
  (A.removedLim s).eventually (gt_mem_nhds A.density)] with i hi hi' hA hV hd
 refine A.suitable _ hi hi' ?_ ((div_le_iff₀ (by positivity:0<((Y i).R:ℝ))).mp
  (le_of_lt hd)) ?_
 ·change((A.band (Y i)).card:ℝ)<=c*t/10*(Y i).R/10
  rw[hY]
  exact hA.trans_eq (by ring)
 ·change ∀l∈(Y i).active G B K,∀x:ℝ,|x|<=5->∃V:Fset B.Nd,
   10*(c*t/10)*(Y i).R<=V.card∧_
  rw[show 10*(c*t/10)=c*t by ring]
  exact hV
end
section
namespace Cut
variable(A:Cut P G)
def lost(w:Vw):=badNodes w G B A.K ∪
 (A.removed w).biUnion fun l=>w.thru A.K l
lemma lostCard(w:Vw) (Z:B.Rte) (hr:0<w.R):
  (A.lost w).card<=(badNodes w G B A.K).card +
   (A.removed w).card*((2*stepBound L A.K A.K+1)*w.R):=by
 refine(card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
 apply card_biUnion_le.trans
 simpa only[sum_const,smEqMul] using
  sumLe (s:=A.removed w) (fun l _=>(show (w.thru A.K l).card<=(2*stepBound L A.K A.K+1)*w.R from by
   rcases (w.thru A.K l).eq_empty_or_nonempty with h|⟨p,hp⟩
   ·simp[h]
   obtain⟨hp',r,rfl⟩:=memThru.mp hp
   apply(cardLe (thruSub Z (i:=(p,r)) hr hp' A.K)).trans
   apply card_image_le.trans
   rw[segmentCard,add_mul,one_mul,mul_assoc]
   omega))
lemma lostLim(s:Surv P G F Y) (Z:B.Rte):
  LimF (fun i=>((A.lost (Y i)).card:ℝ)/((Y i).R:ℝ)^2) F (𝓝 0):=by
 let c:=(2*stepBound L A.K A.K+1:ℕ)
 have hh:=(s.badLim A.K).add ((A.removedLim s).mul_const (c:ℝ))
 rw[zero_mul,zero_add] at hh
 apply squeeze_zero' (.of_forall fun _=>by positivity) _ hh
 filter_upwards[s.pos] with i hi
 apply(divLeR (Nat.cast_le (α:=ℝ) |>.mpr
  (A.lostCard _ Z hi)) (sqNN ((Y i).R:ℝ))).trans_eq
 rw[Nat.cast_add,Nat.cast_mul,Nat.cast_mul _ (Y i).R,add_div]
 congr 1
 change _*((c:ℝ)*(Y i).R)/_=_
 field_simp
section
variable{p:B.Nd}(hn:p∈w.nodes B A.K)(hp:len2 (w.site P p)<A.ρ^2)(hh:p∉A.lost w)
include p hn hp hh
lemma kept(r:F3)(hl:B.live D (B.rAt p r)):
  B.rAt p r∈A.keep w:=by
 exact A.memKeep.mpr ⟨memAct.mpr ⟨hl,(p,r),rfl,hn,(fun h=>hh (memUnL _ (memBad.mpr ⟨hn,h⟩)))⟩,
  (rad2Le (w.siteInc P (B.incAt p r))).trans_lt hp,fun h =>
  hh (memUnR _ (mem_biUnion.mpr ⟨_,h,memThru.mpr ⟨hn,B.incAt _ _⟩⟩))⟩
lemma marked(hc:B.sel D p):p∈A.mks w:=by exact A.memMks.mpr ⟨hn,hc,hp.le.trans (leAddNNR (by unfold margin;positivity)),
  fun r=>A.kept hn hp hh r (P.good.selLive hc _)⟩
end
lemma selectedLive(w:Vw)(p:A.mks w):B.sel D p.val:=(A.memMks.mp p.property).2.1
lemma used(hs:A.Suitable w) (l:A.keep w):∃p r,A.role w p r=l:=by
 have hr:=hs.posR
 have hc:=A.density
 have hp:=lt_of_lt_of_le (by positivity:0<A.c*w.R) (hs.rich l (Section.foot _ _) (by
  rw[sub_self,abs_zero];exact mulNN (by norm_num) A.length.le))
 let⟨p,hp⟩:=card_pos.mp (Nat.cast_pos.mp hp)
 exact⟨p,(memFilt.mp hp).2.1⟩
end Cut
end
section
def bump{E:Type*}[PseudoMetricSpace E](z:E)(r:ℝ)(x:E):ℝ:=max 0 (r-dist x z)
lemma bumpZero{E:Type*}[PseudoMetricSpace E](z:E){r:ℝ}(hr:0<r):0<bump z r z:=by simpa[bump] using hr
lemma bumpPos{E:Type*}[PseudoMetricSpace E]{z x:E}{r:ℝ}:0<bump z r x↔dist x z<r:=by simp[bump]
lemma contBump{E:Type*}[PseudoMetricSpace E](z:E)(r:ℝ):Cts (bump z r):=by unfold bump;fun_prop
lemma offBump{z:Pt}{r:ℝ}(hz:‖z‖<=1)(hr:r<=1):Off (bump z r) 3:=by
 intro x hx
 unfold bump
 exact max_eq_left (by rw[dist_eq_norm];linarith[norm_sub_norm_le x z])
lemma sumSupportBd{α:Type*}{S:Fset α}(f:α->ℝ)
  {C:ℝ}(h:∀i∈S,f i<=C):
  ∑ i∈S,f i<=((S.filter fun i=>0<f i).card:ℝ)*C:=by
 rw[←sum_filter_add_sum_filter_not S (fun i=>0<f i),←nsmul_eq_mul,←sum_const]
 exact(add_le_of_nonpos_right (sum_nonpos (fun _ hi=>le_of_not_gt (memFilt.mp hi).2))).trans
  (sumLe (fun _ hi=>h _ (memFilt.mp hi).1))
lemma nodeAmount(w:Vw)(P:B.Phys D)(K:ℕ)(u:B.Nd->ℝ)
  (ψ:Pt->ℝ):
  amount w.q w.R K (fun p=>B.cls u p*ψ (P.sclRank w.q w.R p)) =
   (∑ p∈w.nodes B K,u p*ψ (w.pos P p))/(w.R:ℝ)^2:=by
 rw[nodesSum,amount]
 congr 1
 apply sumExt rfl
 intro p _
 unfold cls
 split
 ·rfl
 rw[zero_mul]
lemma richInterior(s:Surv P G F Y) (A:Cut P G) (Z:B.Rte)
  {u:B.Nd->ℝ} {M c:ℝ} (hc:0<c) (hu:Homog (B.cls u) c)
  (hM:0<M) (hb:∀p,|u p|<=M)
  {z:Pt} (hz:len2 z<1) {r:ℝ} (hr:0<r):
  ∃γ:ℝ,0<γ∧∀ᶠ i in F,∃V:Fset B.Nd,
   γ*((Y i).R:ℝ)^2<=V.card ∧
    ∀p∈V,p∈(Y i).nodes B A.K∧p ∉ A.lost (Y i) ∧
     len2 ((Y i).site P p)<A.ρ^2∧dist ((Y i).site P p) z<r∧0<u p:=by
 have he:Cts len2:=by unfold len2;fun_prop
 have hd:=he.continuousAt.eventually (gt_mem_nhds hz)
 obtain⟨η,hη,h⟩:=Metric.eventually_nhds_iff_ball.mp hd
 let t:=min 1 (min (r/2) (η/2))
 have ht:0<t:=by unfold t;positivity
 have hz':‖z‖<=1:=le_of_sq_le_sq
  ((normSqLe z).trans (hz.le.trans (by norm_num))) zero_le_one
 let φ:=bump z t
 have hf:Cts φ:=contBump _ _
 have hs:Off φ 3:=offBump hz' (min_le_left _ _)
 have hi:0<∫ x,φ x:=integral_pos_of_integrable_nonneg_nonzero hf
  (hf.integrable_of_hasCompactSupport hs.compact) (fun _=>leMaxL _ _)
  (bumpZero z ht).ne'
 let H:=jac P.A*c*∫ x,φ x
 have hH:0<H:=mul_pos (mul_pos (jacPos _) hc) hi
 let γ:=H/4/M
 have hγ:0<γ:=by unfold γ;positivity
 have hlim:=s.scales.physLim P ((fun p=>by
  unfold cls
  split
  ·exact hb _
  exact abs_zero.trans_le hM.le)) hu hf hs A.big
 refine⟨γ,hγ,?_⟩
 filter_upwards[s.pos,hlim.eventually (lt_mem_nhds (half_lt_self hH)),
  (A.lostLim s Z).eventually (gt_mem_nhds hγ),s.close A.K ht] with i hR h₁ h₂ h₃
 let w:=Y i
 let f:=fun p=>u p*φ (w.pos P p)
 let V:=(w.nodes B A.K).filter fun p=>0<f p
 have h₄:H/2<(∑ p∈w.nodes B A.K,f p)/(w.R:ℝ)^2:=by
  rw[←nodeAmount]
  exact h₁
 have hR':0<(w.R:ℝ)^2:=by change 0<((Y i).R:ℝ)^2;positivity
 have h₅:∑ p∈w.nodes B A.K,f p<=(V.card:ℝ)*M:=by
  apply sumSupportBd
  intro p _
  apply le_trans (le_abs_self _)
  rw[show f p=_ from rfl,abs_mul,absOfNN (show 0<=φ _ from leMaxL _ _)]
  apply mul_le_of_le_one_right (absNN _) _ |>.trans
  ·exact hb p
  exact max_le zero_le_one ((sub_le_self _ dist_nonneg).trans (min_le_left _ _))
 have h₆:2*γ*(w.R:ℝ)^2<=V.card:=by
  apply le_of_mul_le_mul_right _ hM
  have hh:=((lt_div_iff₀ hR').mp h₄).le.trans h₅
  refine le_trans (le_of_eq ?_) hh
  unfold γ
  field_simp
  ring
 refine⟨V \ A.lost w,?_,?_⟩
 ·have hh:((A.lost w).card:ℝ)<=γ*(w.R:ℝ)^2:=
   (div_le_iff₀ hR').mp (le_of_lt h₂)
  have hcard:(V.card:ℝ)<=(V \ A.lost w).card+((A.lost w).card:ℝ):=by
   exact_mod_cast (show V.card<=(V \ A.lost w).card+(A.lost w).card by
    have h:=card_sdiff_add_card_inter V (A.lost w)
    have h':=cardLe (inter_subset_right (s₁:=V) (s₂:=A.lost w))
    omega)
  change γ*(w.R:ℝ)^2<=_
  linarith only[hh,hcard,h₆]
 intro p hp
 obtain⟨hv,hl⟩:=mem_sdiff.mp hp
 obtain⟨hn,hf⟩:=memFilt.mp hv
 have hb₀:0<=φ (w.pos P p):=leMaxL _ _
 obtain⟨ha,hb⟩:=(mul_pos_iff.mp hf).resolve_right (fun h=>h.2.not_ge hb₀)
 have hd':=(dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt (h₃ p hn) (bumpPos.mp hb))
 have hm:=min_le_right (1:ℝ) (min (r/2) (η/2))
 have hd₁:dist (w.site P p) z<η:=
  hd'.trans_le (by have hu:t<=η/2:=hm.trans (min_le_right _ _);linarith)
 have hd₂:dist (w.site P p) z<r:=
  hd'.trans_le (by have hu:t<=r/2:=hm.trans (min_le_left _ _);linarith)
 exact⟨hn,hl,lt_of_lt_of_le (h _ hd₁) A.lo,hd₂,ha⟩
end
section
namespace Cut
variable(A:Cut P G)
lemma appr(s:Surv P G F Y) (Z:B.Rte) (hv:P.Gen v)
  {l:B.Car} (hl:B.live D l) {u:ℝ} (hu:|u|<1)
  {ε:ℝ} (he:0<ε):
  ∀ᶠ i in F,∃k∈A.keep (Y i),
   dist (P.feature v k) (P.feature v l)<ε∧|(Y i).off P k-u|<ε:=by
 let r:=B.role l
 let f:=bump (P.feature v l) ε
 have hf:Cts f:=contBump _ _
 let a:=fun p:B.Nd=>if B.live D (B.rAt p r) then f (P.feature v (B.rAt p r)) else 0
 have⟨c,hc,h⟩:=hv.flags r f hf
 have hh:=h (fun _=>leMaxL _ _) l rfl hl (bumpZero _ he)
 have⟨C,hC,hb⟩:=liveFldBd s.geo hv hf r
 have ha (p:B.Nd):|a p|<=C:=by
  change |(fun p=>a p) p|<=C
  simpa only[Phys.liveFld,clsNode] using hb p.val
 let z:Pt:=(0,u)
 have hz:len2 z<1:=by
  simp[len2,z]
  nlinarith[absNN u,sq_abs u]
 have hL:=(S.patch 0).one_le
 let η:=ε/(1+L)
 have hη:0<η:=div_pos he (by linarith)
 have⟨γ,hγ,hh'⟩:=richInterior s A Z (u:=a) hh hc hC ha hz hη
 filter_upwards[hh',s.pos] with i hi hr
 have⟨V,hcard,hV⟩:=hi
 have⟨p,hp⟩:=card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hcard))
 have⟨hn,ho,hd,hz',hp'⟩:=hV p hp
 have h₁:B.live D (B.rAt p r):=by
  by_contra h₁
  simp[a,h₁] at hp'
 rw[show a p=_ from if_pos h₁] at hp'
 refine⟨B.rAt p r,A.kept hn hd ho _ h₁,bumpPos.mp hp',?_⟩
 let y:=(Y i).site P p
 have hu':=(Y i).siteInc P (B.incAt p r)
 rw[dist_eq_norm] at hz'
 have hy:|y.2-u|<η:=(snd_le _).trans_lt hz'
 have hx:|y.1|<η:=by
  have hh:=(fst_le _).trans_lt hz'
  simpa only[Prod.fst_sub,z,sub_zero] using hh
 rw[←sub_eq_iff_eq_add'.mpr hu',sub_right_comm]
 apply(abs_sub _ _).trans_lt
 rw[abs_mul]
 have hb':=mul_le_mul (B.slBd (B.rAt p r)) hx.le (absNN _) (by linarith:0<=L)
 have he':(1+L)*η=ε:=mul_div_cancel₀ _ (by linarith)
 exact(add_lt_add_of_lt_of_le hy hb').trans_eq (by linarith)
lemma recurrent(s:Surv P G F Y)(Z:B.Rte)(hv:P.Gen v)
  {p:B.Nd}(hp:B.sel D p)
  {U₀:Set (F3->Ft d)}(hu:IsOpen U₀)(h:P.feature v∘B.rAt p∈U₀):
  ∃γ:ℝ,0<γ∧∀ᶠ i in F,∃V:Fset B.Nd,
   γ*((Y i).R:ℝ)^2<=V.card ∧
    ∀b∈V,b∈A.mks (Y i)∧P.feature v∘B.rAt b∈U₀:=by
 let⟨ε,he,hb⟩:=Metric.isOpen_iff.mp hu _ h
 let f:=bump (P.feature v∘B.rAt p) ε
 let u:=fun b:B.Nd=>if B.sel D b then f (P.feature v∘B.rAt b) else 0
 let⟨c,hc,hc'⟩:=hv.mks f (contBump _ _)
 have hbound (b:B.Nd):|u b|<=ε:=by
  unfold u
  split
  ·rw[absOfNN (show 0<=f (P.feature v∘B.rAt b) from leMaxL _ _)]
   exact max_le he.le (sub_le_self _ dist_nonneg)
  exact abs_zero.trans_le he.le
 let⟨γ,hγ,hg⟩:=richInterior s A Z (u:=u) (hc' (fun _=>leMaxL _ _) p hp (bumpZero _ he)) hc he hbound
  (by norm_num[len2]:len2 0<1) zero_lt_one
 refine⟨γ,hγ,?_⟩
 filter_upwards[hg] with i hi
 let⟨V,hcard,hV⟩:=hi
 refine⟨V,hcard,fun b hb'=>?_⟩
 let⟨h₁,h₂,h₃,_,h₄⟩:=hV b hb'
 have hch:B.sel D b:=by
  by_contra hn
  simp[u,hn] at h₄
 rw[show u b=_ from if_pos hch] at h₄
 exact⟨A.marked h₁ h₃ h₂ hch,hb (Metric.mem_ball.mpr (bumpPos.mp h₄))⟩
end Cut
end
section
abbrev Lv(B:Rtd S)(D:S.Data):={l:B.Car // B.live D l}
abbrev Chosen(B:Rtd S)(D:S.Data):={p:B.Nd // B.sel D p}
def vec(D:S.Data)(v:B.Decor d)(l:Lv B D):Fin d->ℝ:=v l.val
def slp(B:Rtd S)(D:S.Data)(l:Lv B D):=B.slp l.val
def liveRole(P:B.Phys D)(p:Chosen B D)(r:F3):Lv B D:=⟨B.rAt p.val r,P.good.selLive p.property r⟩
def Vw.height(w:Vw)(P:B.Phys D)(l:Lv B D):=w.off P l.val
def Cut.window(A:Cut P G) (w:Vw):Fset (Lv B D):=
 Finset.subtype (B.live D) (A.keep w)
lemma Cut.memWin(A:Cut P G){l:Lv B D}:l∈A.window w↔l.val∈A.keep w:=mem_subtype
def Vw.pop(w:Vw) (G:Sched D.tests) (B:Rtd S) (K:ℕ):
  Fset (Lv B D):=Finset.subtype (B.live D) (w.active G B K)
lemma memPop{l:Lv B D}:l∈w.pop G B K↔l.val∈w.active G B K:=mem_subtype
def group(I:Fset (Lv B D))(r:F3):=I.filter fun l=>B.role l.val=r
lemma memGroup{I:Fset (Lv B D)}{r:F3}{l:Lv B D}:l∈group I r↔l∈I∧B.role l.val=r:=memFilt
end
end RC.FR.Sweep
end

section
open Filter Topology Finset
open scoped Classical
namespace RC.FR.Sweep.Dimension
section
variable{d:ℕ}
abbrev Vec(d:ℕ):=Fin d->ℝ
abbrev Triple(d:ℕ):=F3->Vec d
def dot(x y:Vec d):ℝ:=∑ j,x j*y j
lemma dotAdd(x y z:Vec d):dot x (y+z)=dot x y+dot x z:=by simp[dot,Pi.add_apply,mul_add,sum_add_distrib]
lemma dotSmul(x y:Vec d)(c:ℝ):dot x (c•y)=c*dot x y:=by simp only[dot,Pi.smul_apply,smEqMul,mul_left_comm (x _) c,mul_sum]
lemma dotComm(x y:Vec d):dot x y=dot y x:=sumExt rfl fun _ _=>mul_comm _ _
lemma dotSelf(x:Vec d):0<=dot x x:=sum_nonneg fun _ _=>mul_self_nonneg _
def gramTest(x y:Vec d)(w:Triple d):=∑ r,dot (w r) x*dot (w r) y
lemma gramTestCont(x y:Vec d):Cts (gramTest x y):=by
 unfold gramTest dot
 fun_prop
lemma gramTestComm(x y:Vec d)(w:Triple d):gramTest x y w=gramTest y x w:=sumExt rfl fun _ _=>mul_comm _ _
lemma gramTestAdd(x y z:Vec d)(w:Triple d):gramTest x (y+z) w=gramTest x y w+gramTest x z w:=by simp[gramTest,dotAdd,mul_add,sum_add_distrib]
lemma gramTestSmul(x y:Vec d)(c:ℝ)(w:Triple d):gramTest x (c•y) w=c*gramTest x y w:=by simp[gramTest,dotSmul,mul_left_comm (dot _ x) c,mul_sum]
lemma gramTestNn(x:Vec d)(w:Triple d):0<=gramTest x x w:=sum_nonneg fun _ _=>mul_self_nonneg _
lemma gramTestPos{x:Vec d}{w:Triple d}{r:F3}(hr:dot (w r) x≠0):0<gramTest x x w:=sum_pos' (fun _ _=>mul_self_nonneg _) ⟨r,mem_univ _,mul_self_pos.mpr hr⟩
variable{Sit:Type*}
def mean(S:ℕ->Fset Sit)(w:Sit->Triple d)(x y:Vec d)(n:ℕ):ℝ:=(∑ p∈S n,gramTest x y (w p))/(n:ℝ)^2
variable{S:ℕ->Fset Sit}{w:Sit->Triple d}{g:Vec d->Vec d->ℝ}
def Limits(S:ℕ->Fset Sit)(w:Sit->Triple d)(g:Vec d->Vec d->ℝ):Prop:=∀x y,LimF (mean S w x y) atTop (𝓝 (g x y))
namespace Limits
variable(H:Limits S w g)
include H
lemma comm(x y:Vec d):g x y=g y x:=by
 refine tendsto_nhds_unique (H x y) ?_
 exact(H y x).congr' (.of_forall fun n=>by simp[mean,gramTestComm y x])
lemma add(x y z:Vec d):g x (y+z)=g x y+g x z:=by
 refine tendsto_nhds_unique (H x (y+z)) ?_
 exact((H x y).add (H x z)).congr' (.of_forall fun n=>by
  simp[mean,gramTestAdd,sum_add_distrib,add_div])
lemma smul(x y:Vec d)(c:ℝ):g x (c•y)=c*g x y:=by
 refine tendsto_nhds_unique (H x (c•y)) ?_
 exact((H x y).const_mul c).congr' (.of_forall fun n=>by
  simp[mean,gramTestSmul,←mul_sum,mul_div_assoc])
def form:LinearMap.BilinForm ℝ (Vec d) where
 toFun x:=
  {toFun:=g x
   map_add':=H.add x
   map_smul':=fun c y=>H.smul x y c}
 map_add':=by
  intro x y
  apply LinearMap.ext
  intro z
  change g (x+y) z=g x z+g y z
  rw[H.comm,H.add,H.comm z x,H.comm z y]
 map_smul':=by
  intro c x
  apply LinearMap.ext
  intro z
  change g (c•x) z=c*g x z
  rw[H.comm,H.smul,H.comm]
end Limits
def transform(T:Fin d->Vec d)(x:Vec d):Vec d:=fun j=>dot x (T j)
def trace(w:Triple d):ℝ:=∑ r,dot (w r) (w r)
lemma traceNn(w:Triple d):0<=trace w:=sum_nonneg fun _ _=>dotSelf _
lemma traceEq(w:Triple d):trace w=∑ j,∑ r,w r j*w r j:=by unfold trace dot;rw[sum_comm]
lemma transformBd(T:Fin d->Vec d) (C:ℝ):
  ∃M:ℝ,0<=M∧∀w:Triple d,(∀r j,|w r j|<=C)->trace (transform T∘w)<=M:=by
 let c (j:Fin d):=∑ k,C*|T j k|
 refine⟨∑ _r:F3,∑ j,c j*c j,sum_nonneg fun _ _ =>
  sum_nonneg fun _ _=>mul_self_nonneg _,fun w hw=>?_⟩
 refine sumLe fun r _=>sumLe fun j _=>?_
 have hh:|dot (w r) (T j)|<=c j:=by
  apply(abs_sum_le_sum_abs _ _).trans
  apply sumLe
  intro k _
  rw[abs_mul]
  exact mulLeR (hw _ _) (absNN _)
 rw[←sq,←sq]
 exact sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2
lemma transformRedraw(T:Fin d->Vec d) {w:Triple d} {m:F3->ℝ}
  (h:∀j,detTest m (fun r=>w r j)=0):
  ∀j,detTest m (fun r=>transform T (w r) j)=0:=by
 intro j
 have he:(fun r=>transform T (w r) j)=∑ k,T j k•(fun r=>w r k):=by
  funext r
  simp only[transform,dot,Finset.sum_apply,Pi.smul_apply,smEqMul]
  exact sumExt rfl fun k _=>mul_comm (w r k) (T j k)
 rw[he,map_sum]
 exact sum_eq_zero fun k _=>by rw[map_smul,h k,smul_zero]
def Isotropic(S:ℕ->Fset Sit)(w:Sit->Triple d):Prop:=∀i j,LimF (fun n=>(∑ p∈S n,∑ r,w p r i*w p r j)/(n:ℝ)^2) atTop
  (𝓝 (if i=j then (1:ℝ) else 0))
lemma normalize(H:Limits S w g)(hp:∀x,x≠0->0<g x x):
  ∃T:Fin d->Vec d,Isotropic S (fun p=>transform T∘w p):=by
 obtain⟨T,hT⟩:∃T:Fin d->Vec d,∀i j,g (T i) (T j)=if i=j then 1 else 0:=by
  have hs:LinearMap.IsSymm H.form:=⟨H.comm⟩
  have hd:Module.finrank ℝ (Vec d)=d:=by simp[Vec]
  obtain⟨e,he⟩:=LinearMap.BilinForm.exists_orthogonal_basis hs
  let b:=finCongr hd.symm
  let c (i:Fin d):=Real.sqrt (g (e (b i)) (e (b i)))
  refine⟨fun i=>(c i)⁻¹•e (b i),fun i j=>?_⟩
  rw[H.smul,H.comm,H.smul]
  split
  ·subst j
   have hu:=hp _ (e.ne_zero (b i))
   have ht:c i^2=g (e (b i)) (e (b i)):=Real.sq_sqrt hu.le
   have hc:0<c i:=Real.sqrt_pos.mpr hu
   rw[←ht]
   field_simp
  ·have hh:g (e (b j)) (e (b i))=0:=he (b.injective.ne (Ne.symm ‹_›))
   rw[hh,mul_zero,mul_zero]
 refine⟨T,fun i j=>?_⟩
 rw[←hT]
 exact H _ _
end
section
variable{d:ℕ}{Sit:Type*}
lemma exchange{α β γ η:Type*}(s:Fset α)(t:Fset β)
  (u:Fset γ)(v:Fset η)(f:α->β->γ->η->ℝ):
  ∑ a∈s,∑ b∈t,∑ i∈u,∑ j∈v,f a b i j =
   ∑ i∈u,∑ j∈v,∑ a∈s,∑ b∈t,f a b i j:=by
 rw[←sum_product' s t,sum_comm]
 refine sumExt rfl fun i _=>?_
 rw[sum_comm]
 exact sumExt rfl fun j _=>sum_product' s t (fun a b=>f a b i j)
lemma dotSq(x y:Vec d):
  dot x y^2=∑ i,∑ j,(x i*x j)*(y i*y j):=by
 unfold dot
 rw[sq,sum_mul]
 refine sumExt rfl fun i _=>?_
 rw[mul_sum]
 exact sumExt rfl fun j _=>by ring
def cov(w:Triple d)(i j:Fin d):ℝ:=∑ r,w r i*w r j
def correlation(w z:Triple d):=∑ r,∑ s,dot (w r) (z s)^2
def sqSum(w:Sit->Triple d) (V:Fset Sit):=
 ∑ p∈V,∑ q∈V,correlation (w p) (w q)
lemma correlationEq(w z:Triple d):
  correlation w z=∑ i,∑ j,cov w i j*cov z i j:=by
 unfold correlation
 simp_rw [dotSq]
 rw[exchange]
 refine sumExt rfl fun i _=>sumExt rfl fun j _=>?_
 simp[cov,sum_mul,mul_sum]
 exact sum_comm
lemma sqSumEq(w:Sit->Triple d)(V:Fset Sit):
  sqSum w V=∑ i,∑ j,(∑ p∈V,cov (w p) i j)^2:=by
 unfold sqSum
 simp_rw [correlationEq]
 rw[exchange]
 refine sumExt rfl fun i _=>sumExt rfl fun j _=>?_
 simp[sq,sum_mul,mul_sum]
 exact sum_comm
lemma sqSumNn(w:Sit ->Triple d)(V:Fset Sit):0<=sqSum w V:=by
 rw[sqSumEq]
 exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>sqNN _
variable{S:ℕ->Fset Sit}{w:Sit->Triple d}
lemma Isotropic.traceLim(H:Isotropic S w):
  LimF (fun n=>(∑ p∈S n,trace (w p))/(n:ℝ)^2) atTop (𝓝 (d:ℝ)):=by
 have hh:=tendsto_finsetSum univ fun i _=>H i i
 simp at hh
 refine hh.congr' (.of_forall fun n=>?_)
 simp_rw [traceEq]
 rw[sum_comm (s:=S n),sum_div]
lemma Isotropic.sqLim(H:Isotropic S w):
  LimF (fun n=>sqSum w (S n)/((n:ℝ)^2)^2) atTop (𝓝 (d:ℝ)):=by
 have hh:=tendsto_finsetSum univ fun i _ =>
  tendsto_finsetSum univ fun j _=>(H i j).pow 2
 simp only[ite_pow,one_pow,zero_pow (by decide:2≠(0:ℕ)),sum_ite_eq,mem_univ,
  if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
 exact hh.congr' (.of_forall fun n=>((show sqSum w (S n)/((n:ℝ)^2)^2=∑ i,∑ j,((∑ p∈(S n),cov (w p) i j)/((n:ℝ)^2))^2 from by
  simp only[sqSumEq,div_pow]
  simp only[sum_div])).symm)
lemma Isotropic.enlargedLim(H:Isotropic S w){K:ℕ}(hK:0<K):
  LimF (fun n=>sqSum w (S (K*n))/((n:ℝ)^2)^2) atTop (𝓝 ((K:ℝ)^4*d)):=by
 have ht:LimF (fun n:ℕ=>K*n) atTop atTop:=
  tendsto_atTop_mono (fun n=>Nat.le_mul_of_pos_left _ hK) tendsto_id
 refine ((H.sqLim.comp ht).const_mul ((K:ℝ)^4)).congr' (.of_forall fun n=>?_)
 dsimp only[Function.comp_apply]
 rw[Nat.cast_mul]
 have hk:0<(K:ℝ):=by positivity
 field_simp
lemma Isotropic.subTrace[DecidableEq Sit] (H:Isotropic S w) {V:ℕ->Fset Sit}
  (hv:∀n,V n⊆S n) (hl:LimF (fun n=>((S n \ V n).card:ℝ)/(n:ℝ)^2)
   atTop (𝓝 0)) {M:ℝ} (hm:∀p,trace (w p)<=M):
  LimF (fun n=>(∑ p∈V n,trace (w p))/(n:ℝ)^2) atTop (𝓝 (d:ℝ)):=by
 have hh:LimF (fun n=>(∑ p∈S n \ V n,trace (w p))/n^2) atTop (𝓝 0):=by
  have hu:=hl.mul_const M
  rw[zero_mul] at hu
  apply squeeze_zero (fun n=>div_nonneg
   (sum_nonneg fun _ _=>traceNn _) (sqNN _)) _ hu
  intro n
  rw[div_mul_eq_mul_div]
  apply divLeR _ (sqNN _)
  simpa using
   sumLe (s:=S n \ V n) (fun p _=>hm p)
 have he:=H.traceLim.sub hh
 rw[sub_zero] at he
 refine he.congr' (.of_forall fun n=>?_)
 rw[←sub_div,sum_sdiff_eq_sub (hv n),sub_sub_cancel]
end
section
variable{Sit Lbl:Type*}[DecidableEq Lbl]{d:ℕ}
lemma rectangles(V T:Fset Sit) (a b:Sit->Lbl) (f:Lbl->Lbl->ℝ)
  (hf:∀i j,0<=f i j) {u:ℝ} (hu:0<=u)
  (ha:∀p∈V,u<=((T.filter fun x=>a x=a p).card:ℝ))
  (hb:∀p∈V,u<=((T.filter fun x=>b x=b p).card:ℝ))
  (hp:∀i j,(V.filter fun p=>a p=i∧b p=j).card<=2):
  u^2*(∑ p∈V,f (a p) (b p))<=2*∑ x∈T,∑ y∈T,f (a x) (b y):=by
 let R (p:Sit) (w:Sit × Sit):=a p=a w.1∧b p=b w.2
 let F (w:Sit × Sit):=f (a w.1) (b w.2)
 have he (p:Sit) (h:p∈V):
   u^2*f (a p) (b p)<=∑ w∈T ×ˢ T,if R p w then F w else 0:=by
  rw[←sum_filter]
  have hr:((T ×ˢ T).filter (R p)) =
    (T.filter fun x=>a x=a p) ×ˢ (T.filter fun y=>b y=b p):=by
   rw[←filter_product]
   ext w
   simp only[memFilt,R,eq_comm]
  have hi:∑ w∈(T ×ˢ T).filter (R p),F w =
    ∑ _w∈(T ×ˢ T).filter (R p),f (a p) (b p):=by
   refine sumExt rfl fun w hw=>?_
   let⟨hl,hm⟩:=(memFilt.mp hw).2
   rw[hl,hm]
  rw[hi,sum_const,nsmul_eq_mul,hr,card_product,Nat.cast_mul,sq]
  exact mulLeR (mul_le_mul (ha _ h) (hb _ h) hu (by positivity)) (hf _ _)
 rw[mul_sum]
 apply(sumLe he).trans
 rw[sum_comm,←sum_product' T T,mul_sum]
 refine sumLe fun w _=>?_
 rw[←sum_filter,sum_const,nsmul_eq_mul]
 exact mulLeR (by
  exact_mod_cast hp (a w.1) (b w.2)) (hf _ _)
def Signals(V T:Fset Sit)(a:Sit->F3->Lbl)(u:ℝ):Prop:=∀p∈V,∀r,u<=((T.filter fun x=>a x r=a p r).card:ℝ)
def PairCap(V:Fset Sit)(a:Sit->F3->Lbl):Prop:=∀r s,r≠s->∀i j,(V.filter fun p=>a p r=i∧a p s=j).card<=2
def field(a:Sit->F3->Lbl)(v:Lbl->Vec d)(p:Sit):Triple d:=v∘a p
def cross(w:Triple d):=
 dot (w 0) (w 1)^2+dot (w 1) (w 2)^2+dot (w 2) (w 0)^2
variable{V T:Fset Sit}{a:Sit->F3->Lbl}{u:ℝ}
section
variable(v:Lbl->Vec d)(hu:0<=u)(h:Signals V T a u)(hp:PairCap V a)
include v hu h hp
lemma pairSq {r s:F3} (hr:r≠s):
  u^2*(∑ p∈V,dot (field a v p r) (field a v p s)^2)<=2*sqSum (field a v) T:=by
 have hh:=rectangles V T (fun p=>a p r) (fun p=>a p s)
  (fun i j=>dot (v i) (v j)^2) (fun _ _=>sqNN _) hu
  (fun p h₁=>h p h₁ r) (fun p h₁=>h p h₁ s) (hp r s hr)
 apply hh.trans
 apply mulLeL _ (by norm_num)
 exact sumLe fun x _=>sumLe fun y _=>(by
  apply le_trans (b:=∑ t,dot ((field a v x) r) ((field a v y) t)^2)
  ·exact single_le_sum (f:=fun t=>dot ((field a v x) r) ((field a v y) t)^2) (fun _ _=>sqNN _) (mem_univ s)
  ·exact single_le_sum (f:=fun i=>∑ t,dot ((field a v x) i) ((field a v y) t)^2)
    (fun _ _=>sum_nonneg fun _ _=>sqNN _) (mem_univ r))
lemma crossBd:
  u^2*(∑ p∈V,cross (field a v p))<=6*sqSum (field a v) T:=by
 simp[cross,sum_add_distrib,mul_add]
 linarith[(pairSq v hu h hp (by decide:(0:F3)≠1)),(pairSq v hu h hp (by decide:(1:F3)≠2)),(pairSq v hu h hp (by decide:(2:F3)≠0))]
end
end
section
variable{d:ℕ}{a L:ℝ}{w:Triple d}{m:F3->ℝ}
lemma dotRel(h:∀j,detTest m (fun r=>w r j)=0)(x:Vec d):
  (m 1-m 2)*dot (w 0) x+(m 2-m 0)*dot (w 1) x+(m 0-m 1)*dot (w 2) x=0:=by
 simp[dot,mul_sum,←sum_add_distrib]
 apply sum_eq_zero
 intro j _
 have hh:=h j
 rw[detTestEq] at hh
 linear_combination x j*hh
lemma sclRow{u v t x y z:ℝ}(hu:a <= |u|)(hv:|v|<=2*L)(ht:|t|<=2*L)
  (hx:0 <= x)(he:u*x + v*y + t*z=0):
  a*x<=2*L*(|y|+|z|):=by
 calc
  _ <= |u| * x:=mulLeR hu hx
  _ = |v*y+t*z|:=by
   rw[←absOfNN hx,←abs_mul,show u*x = -(v*y+t*z) by linarith,abs_neg]
  _ <= |v*y|+|t*z|:=abs_add_le _ _
  _ <= _:=by
   rw[abs_mul,abs_mul,mul_add]
   exact add_le_add (mulLeR hv (absNN _))
    (mulLeR ht (absNN _))
structure Control(a L:ℝ)(w:Triple d):Prop where
 bd:∃m:F3->ℝ,(∀r,|m r|<=L)∧(∀r s,r≠s->a<=|m r-m s|) ∧
  ∀j,detTest m (fun r=>w r j)=0
lemma Control.traceLe(h:Control a L w):
  a*trace w<=4*L*(|dot (w 0) (w 1)|+|dot (w 1) (w 2)|+|dot (w 2) (w 0)|):=by
 obtain⟨m,hm,hs,hd⟩:=h.bd
 have hb (i j:F3):|m i-m j|<=2*L:=
  (abs_sub _ _).trans (by linarith[hm i,hm j])
 have h₀:=sclRow (hs 1 2 (by decide)) (hb 2 0) (hb 0 1)
  (dotSelf (w 0)) (dotRel hd (w 0))
 have h₁:=sclRow (hs 2 0 (by decide)) (hb 0 1) (hb 1 2)
  (x:=dot (w 1) (w 1)) (y:=dot (w 2) (w 1)) (z:=dot (w 0) (w 1))
  (dotSelf _) (by linarith[dotRel hd (w 1)])
 have h₂:=sclRow (hs 0 1 (by decide)) (hb 1 2) (hb 2 0)
  (x:=dot (w 2) (w 2)) (y:=dot (w 0) (w 2)) (z:=dot (w 1) (w 2))
  (dotSelf _) (by linarith[dotRel hd (w 2)])
 rw[dotComm (w 1) (w 0)] at h₀
 rw[dotComm (w 2) (w 1)] at h₁
 rw[dotComm (w 0) (w 2)] at h₂
 rw[trace,Fin.sum_univ_three]
 linarith[h₀,h₁,h₂]
lemma threeSq(x y z:ℝ):
  (|x|+|y|+|z|)^2<=3*(x^2+y^2+z^2):=by
 nlinarith[sqNN (|x|-|y|),sqNN (|y|-|z|),sqNN (|z|-|x|),
  sq_abs x,sq_abs y,sq_abs z]
lemma Control.traceSq(h:Control a L w) (ha:0<a):
  a^2*trace w^2<=48*L^2*cross w:=by
 rw[←mul_pow]
 apply(pow_le_pow_left₀ (mulNN ha.le (traceNn w)) h.traceLe 2).trans
 rw[mul_pow]
 apply(mulLeL (threeSq _ _ _) (sqNN _)).trans_eq
 unfold cross
 ring
variable{Sit Lbl:Type*}{V T:Fset Sit}{rAt:Sit->F3->Lbl}
  {v:Lbl->Vec d}{u:ℝ}
variable[DecidableEq Lbl]
section
variable(ha:0<a)(hc:∀p∈V,Control a L (field rAt v p))
include ha hc
lemma finBd
  (hu:0<=u) (h:Signals V T rAt u) (hp:PairCap V rAt):
  u^2*(a^2*(∑ p∈V,trace (field rAt v p))^2) <=
   (V.card:ℝ)*(288*L^2*sqSum (field rAt v) T):=by
 apply(mulLeL ((show a^2*(∑ p∈V,trace (field rAt v p))^2 <= (V.card:ℝ)*(48*L^2*∑ p∈V,cross (field rAt v p)) from by
  apply(mulLeL sq_sum_le_card_mul_sum_sq (sqNN a)).trans
  rw[mul_left_comm]
  apply mulLeL _ (Nat.cast_nonneg _)
  rw[mul_sum,mul_sum]
  exact sumLe fun p hp=>(hc p hp).traceSq ha)) (sqNN u)).trans
 rw[mul_left_comm,mul_left_comm (u^2) (48*L^2)]
 apply mulLeL _ (Nat.cast_nonneg _)
 apply(mulLeL (crossBd v hu h hp) (by positivity:0<=48*L^2)).trans_eq
 ring
lemma sclBd
  {c n:ℝ}(hu:0<c)(hn:0<n)(hv:(V.card:ℝ)<=9*n^2)
  (h:Signals V T rAt (c*n))(hp:PairCap V rAt):
  (c^2*a^2)*((∑ p∈V,trace (field rAt v p))/n^2)^2 <=
   (2592*L^2)*(sqSum (field rAt v) T/(n^2)^2):=by
 have ht:=sqSumNn (field rAt v) T
 field_simp
 apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
 linarith[((finBd ha hc (mul_pos hu hn).le h hp).trans (mulLeR hv
  (by positivity:0<=288*L^2*sqSum (field rAt v) T)))]
end
end
end RC.FR.Sweep.Dimension
end

section
open Filter Topology MeasureTheory Finset
open scoped Classical
namespace RC.FR.Sweep
section
open Arrays
section
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
def batch(B:Rtd S)(D:S.Data)(n:ℕ):=((Vw.mk (0,0) n 0).nodes B 1).filter (B.sel D)
lemma memBatch{n:ℕ}{p:B.Nd}:
  p∈batch B D n↔p.val∈box 0 n∧B.sel D p:=by
 simp only[batch,memFilt,memNodes,one_mul]
 rfl
def expand(_S:Pchs L a δ):ℕ:=⌈5+(mesh L a)⁻¹+(mesh L a)⁻¹*(1/Pchs.thresh L δ)⌉₊
lemma extended(h:B.Good D) (Z:B.Rte) {i:B.Inc}
  {k:ℤ} {n j:ℕ} (hn:0<n) (hi:i.1.val∈box 0 n)
  (hl:B.live D (B.carrier i)) (hb:¬B.bad G j i.1.val)
  (he:dyad j<=1) (hk:k∈segment n) (hT:G.start j<=k.natAbs):
  (Z.pt i k).val∈box 0 (expand S*n):=by
 have hm:=meshPos S
 have hδ:=S.threshPos
 have hs:‖B.vel D (B.carrier i)‖<=1/Pchs.thresh L δ:=by
  have hu:=h.liveBd hl
  rw[Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (by unfold vel;dsimp;linarith[absNN (B.wy D (B.carrier i))])
   (by unfold vel;dsimp;linarith[absNN (B.wx D (B.carrier i))])
 have hr:(1:ℝ)<=n:=by exact_mod_cast hn
 let c:=(k:ℝ)•((mesh L a)⁻¹•B.vel D (B.carrier i))
 have hc:‖c‖<=n*((mesh L a)⁻¹*(1/Pchs.thresh L δ)):=by
  unfold c
  rw[norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
   absOfPos (inv_pos.mpr hm)]
  exact mul_le_mul (ins.mp hk) (mulLeL hs (by positivity))
   (by positivity) (by positivity)
 have he':‖idxReal ((Z.pt i k).val-i.1.val)-c‖<=4+(mesh L a)⁻¹*n:=by
  refine(idxErr h Z hb hT).trans (add_le_add le_rfl ?_)
  exact mulLeL (mul_le_of_le_one_right (absNN _) he
   |>.trans (ins.mp hk)) (by positivity)
 rw[←idxLe,Nat.cast_mul]
 have hid:idxReal ((Z.pt i k).val-0)=(idxReal ((Z.pt i k).val-i.1.val)
   - c+c)+idxReal (i.1.val-0):=by
  rw[sub_add_cancel,←idxRealAdd,sub_add_sub_cancel]
 rw[hid]
 apply(norm_add_le _ _).trans
 apply(add_le_add ((norm_add_le _ _).trans (add_le_add he' hc)) (idxLe.mpr hi)).trans
 apply le_trans _ (mulLeR (Nat.le_ceil _) (Nat.cast_nonneg _))
 linarith[hr]
lemma batches(G:Sched D.tests):
  ∃K:ℕ,0<K∧∃c:ℝ,0<c∧∀ {B:Rtd S},B.Rich G ->
   ∃V:ℕ->Fset B.Nd,(∀n,V n⊆batch B D n) ∧
    LimF (fun n=>((batch B D n \ V n).card:ℝ)/(n:ℝ)^2) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop,∀p∈V n,∀r,
     c*n<=(((batch B D (K*n)).filter fun b=>B.rAt b r=B.rAt p r).card:ℝ):=by
 have hc:=S.threshPos
 refine⟨expand S,(by
  have hh:=meshPos S
  have hc:=S.threshPos
  exact Nat.ceil_pos.mpr (by positivity)),Pchs.thresh L δ*1/8,by positivity,?_⟩
 intro B h
 obtain⟨Z⟩:=h.good.rte
 have ht:Thin (fun j p=>gate (B.bad G j p)):=
  ⟨.of_forall fun _ _=>gateNn _,h.sparse.mono fun _ ⟨c,hc,hc'⟩=>⟨c,hc,hc'.1⟩⟩
 obtain⟨ν,hν,hb,hm⟩:=global.thin _ ht G.start
 let V (n:ℕ):=(batch B D n).filter (fun p=>¬B.bad G (ν n) p.val)
 refine⟨V,fun _=>filter_subset _ _,?_,?_⟩
 ·apply squeeze_zero' (.of_forall fun _=>by positivity) _ (hm 1)
  refine .of_forall fun n=>divLeR ?_ (sqNN _)
  rw[gateSum,one_mul]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro p hp
  obtain⟨hp,he⟩:=mem_sdiff.mp hp
  exact memFilt.mpr ⟨(memBatch.mp hp).1,Classical.byContradiction fun hh=>he (memFilt.mpr ⟨hp,hh⟩)⟩
 have hh:=(dyadZero.comp hν).mul_const (2*(1:ℕ):ℝ)
 rw[zero_mul] at hh
 filter_upwards[evGe (8:ℕ),
  hb.eventually (gt_mem_nhds (by norm_num:(0:ℝ)<1/4)),
  (dyadZero.comp hν).eventually (gt_mem_nhds zero_lt_one),
  hh.eventually (gt_mem_nhds (by positivity:0<Pchs.thresh L δ*1/16))]
  with n hn hT he hs
 have hn':0<n:=by omega
 intro p hp r
 let w:=Vw.mk (0,0) n (ν n)
 obtain⟨hp,hb'⟩:=memFilt.mp hp
 obtain⟨hp,hp'⟩:=memBatch.mp hp
 have hl:=h.good.selLive hp' r
 have hi:Anchor w G 1 (p,r):=
  ⟨hl,memNodes.mpr (by rw[one_mul];exact hp),hb'⟩
 obtain⟨W,hcard,hW⟩:=stepsIv h.good Z hi (N:=1) (u:=0)
  hn' zero_lt_one (by norm_num) (by rw[one_mul];exact_mod_cast hn)
  ((div_le_iff₀ (by positivity:0<(n:ℝ))).mp (le_of_lt hT)) (le_of_lt hs)
 apply hcard.trans
 rw[←card_image_of_injective W (Z.siteInj (p,r))]
 apply Nat.cast_le.mpr
 apply cardLe
 intro b hb
 obtain⟨k,hk,rfl⟩:=inImg.mp hb
 obtain⟨hk,ht,_,hp'⟩:=hW k hk
 rw[one_mul] at hk
 exact memFilt.mpr ⟨memBatch.mpr ⟨extended h.good Z (i:=(p,r)) hn' hp hl hb'
  (le_of_lt he) hk ht,hp'⟩,Z.ptLab _ _⟩
end
lemma quadCard(n:ℕ)(z:Bool×Bool):((quad n z).card:ℝ)=(n:ℝ)^2:=by
 have hh:=(quadSum n z (fun _=>1)).trans (sgnSum n z.1 z.2 _).symm
 rw[crnSum] at hh
 simpa[sq] using hh
lemma boxLim{u:Idx->ℝ} {M c:ℝ} (hb:∀p,|u p|<=M)
  (h:RectMean u c):
  LimF (fun n:ℕ=>(∑ p∈box 0 n,u p)/(n:ℝ)^2) atTop (𝓝 (4*c)):=by
 have hh (z:Bool × Bool):LimF (fun n:ℕ=>(∑ p∈quad (n+1) z,u p) /
   (n:ℝ)^2) atTop (𝓝 c):=by
  have hu:LimF (fun n:ℕ=>rectangle u z.1 z.2 (n+1) (n+1)) atTop (𝓝 c):=by
   refine Metric.tendsto_nhds.mpr fun ε he=>?_
   obtain⟨m,hm⟩:=h z.1 z.2 ε he
   filter_upwards[evGe m] with n hn
   rw[Real.dist_eq]
   exact hm _ (by omega) _ (by omega)
  have hv:=hu.mul ((invNat.const_add 1).pow 2)
  rw[add_zero,one_pow,mul_one] at hv
  refine hv.congr' ?_
  filter_upwards[evGt 0] with n hn
  rw[quadSum]
  push_cast
  field_simp
 have ht:=tendsto_finsetSum univ (fun z _=>hh z)
 simp only[sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,←sum_div] at ht
 norm_num only[Nat.cast_mul,Nat.cast_ofNat,show(2:ℝ)*2=4 by norm_num] at ht
 have hz:=((invNat.const_mul 4).add ((invNat.pow 2).const_mul 3)).const_mul M
 norm_num at hz
 refine closeLim ht 1 fun ε hε=>?_
 filter_upwards[hz.eventually (gt_mem_nhds hε),evGt 0] with n he hn
 rw[←sub_div,abs_div,absOfNN (sqNN (n:ℝ)),one_mul]
 apply le_trans (divLeR ((show |(∑ p∈box 0 n,u p)-∑ z,∑ p∈quad (n+1) z,u p|<=M*(4*n+3) from by
  have h₁:=sumCover _ _ _ (fun p=>M+u p) (fun i=>by
   linarith only[(abs_le.mp (hb i)).1]) (sgnCover n)
  have h₂:=sumCover _ _ _ (fun p=>M-u p) (fun i=>sub_nonneg.mpr (abs_le.mp (hb i)).2)
   (sgnCover n)
  simp only[sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,cardBox,quadCard,
   card_univ,Fintype.card_prod,Fintype.card_bool] at h₁ h₂
  push_cast at h₁ h₂
  rw[abs_le]
  constructor <;> linarith)) (sqNN _))
 apply le_trans _ (le_of_lt he)
 exact le_of_eq (by field_simp)
open Rtd
variable{ι:Type*}{F:Filter ι}{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{Y:ι->Vw}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
lemma batchLim(h:B.MarkRegular D v) (f:(F3 ->Fin d->ℝ)->ℝ)
  (hf:Cts f):
  ∃μ:ℝ,LimF (fun n=>(∑ p ∈ batch B D n,f (v ∘B.rAt p))/(n:ℝ)^2)
   atTop (𝓝 μ)∧((∀x,0 <= f x) ->
    (∃p,B.sel D p∧0 < f (v ∘B.rAt p))->0 < μ):=by
 let⟨C,hC,hc⟩:=h.bdd
 let⟨c,hc',hp⟩:=h.mks f hf
 let⟨M,hM⟩:=(isCompact_closedBall (0:F3 ->Fin d->ℝ) C).exists_bound_of_continuousOn
  hf.continuousOn
 have hb (p:Idx):|B.markVals D v f p| <= max 0 M:=by
  unfold markVals cls
  split
  ·dsimp only
   split
   ·apply le_trans _ (leMaxR _ M)
    rw[←Real.norm_eq_abs]
    apply hM
    rw[Metric.mem_closedBall,dist_zero_right]
    exact(pi_norm_le_iff_of_nonneg hC.le).mpr fun r =>
     (pi_norm_le_iff_of_nonneg hC.le).mpr (hc _)
   exact abs_zero.trans_le (leMaxL _ _)
  exact abs_zero.trans_le (leMaxL _ _)
 refine⟨4*c,(boxLim hb hc'.1).congr' ?_,?_⟩
 ·refine .of_forall fun n => ?_
  dsimp only[batch]
  rw[sum_filter,nodesSum,one_mul]
  rfl
 rintro hn ⟨p,hp',he⟩
 exact mul_pos (by norm_num) (hp hn p hp' he)
end
open Arrays Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
namespace Dimension
lemma batchCard{V:Fset B.Nd}{n:ℕ}(hn:0<n)(hV:V⊆batch B D n):
  (V.card:ℝ)<=9*(n:ℝ)^2:=by
 have h₁:(1:ℝ)<=n:=by exact_mod_cast hn
 have h₂:(V.card:ℝ)<=(2*(n:ℝ)+1)^2:=by exact_mod_cast (by
  rw[←cardBox 0]
  exact card_le_card_of_injOn Subtype.val (fun p hp=>(memBatch.mp (hV hp)).1)
   Subtype.val_injective.injOn)
 exact h₂.trans ((pow_le_pow_left₀ (by positivity)
  (show 2*(n:ℝ)+1<=3*n by linarith) 2).trans_eq (by ring))
lemma carCap(V:Fset B.Nd):PairCap V B.rAt:=by
 intro r s hrs i j
 by_cases hn:i=j
 ·subst j
  have hh:(V.filter fun p=>B.rAt p r=i∧B.rAt p s=i)=∅:=by
   apply eq_empty_of_forall_notMem
   intro p hp
   have⟨_,h₁,h₂⟩:=memFilt.mp hp
   exact hrs (B.role_inj p (h₁.trans h₂.symm))
  rw[hh,card_empty]
  decide
 ·apply B.pairCap hn
  intro p hp
  have⟨_,h₁,h₂⟩:=memFilt.mp hp
  exact⟨⟨r,h₁⟩,s,h₂⟩
lemma transformedControl(hr:B.Redraws D v) (T:Fin d->Vec d)
  {p:B.Nd} (hp:B.sel D p):
  Control a L (field B.rAt (transform T∘v) p):=by
 refine⟨B.slp∘B.rAt p,fun r=>B.slBd _,fun r s h =>
  B.cross (i:=(p,r)) (j:=(p,s)) h,?_⟩
 exact transformRedraw T (w:=v∘B.rAt p) (hr p hp)
lemma bdReal{c:ℝ} (hK:0<K) (hc:0<c)
  (h:B.Good D) (hv:B.MarkRegular D v) (hr:B.Redraws D v) (hs:B.Spans D v)
  {V:ℕ->Fset B.Nd} (hV:∀n,V n⊆batch B D n)
  (hl:LimF (fun n=>((batch B D n \ V n).card:ℝ)/(n:ℝ)^2) atTop (𝓝 0))
  (hu:∀ᶠ n in atTop,Signals (V n) (batch B D (K*n)) B.rAt (c*n)):
  (d:ℝ)<=2592*L^2*(K:ℝ)^4/(c^2*a^2):=by
 obtain⟨T,ht⟩:=by
  choose g hg hp using fun x y:Vec d =>
   batchLim hv (gramTest x y) (gramTestCont x y)
  have hl:Limits (batch B D) (field B.rAt v) g:=hg
  apply normalize hl
  intro x hx
  apply hp x x (gramTestNn x)
  obtain⟨Z⟩:=h.rte
  by_contra! h'
  apply hx
  apply hs
  intro l hl'
  obtain⟨p,hh,he⟩:=Z.exSel h hl'
  by_contra hn
  have hh':dot ((v∘B.rAt p) (B.role l)) x≠0:=by
   rw[Function.comp_apply,he]
   exact hn
  exact(gramTestPos hh').not_ge (h' p hh)
 let w:=field B.rAt (transform T∘v)
 obtain⟨C,_,hC⟩:=hv.bdd
 obtain⟨M,_,hM⟩:=transformBd T C
 have hb (p:B.Nd):trace (w p)<=M:=
  hM (v∘B.rAt p) (fun _ _=>hC _ _)
 have ha:=(S.patch 0).pos
 have h₁:=((ht.subTrace hV hl hb).pow 2).const_mul (c^2*a^2)
 have h₂:=(ht.enlargedLim hK).const_mul (2592*L^2)
 have he:c^2*a^2*(d:ℝ)^2<=2592*L^2*((K:ℝ)^4*d):=by
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards[hu,evGt 0] with n hn hn'
  exact sclBd ha
   (fun p hp=>transformedControl hr T (memBatch.mp (hV n hp)).2)
   hc (Nat.cast_pos.mpr hn') (batchCard hn' (hV n)) hn (carCap _)
 rw[le_div_iff₀ (by positivity:0<c^2*a^2)]
 rcases Nat.eq_zero_or_pos d with hd | hd
 ·rw[hd,Nat.cast_zero,zero_mul]
  positivity
 ·apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd:0<(d:ℝ))
  linarith only[he]
end Dimension
lemma uniformDim(G:Sched D.tests):
  ∃dmax:ℕ,∀ {B:Rtd S}{d:ℕ},B.Rich G->∀v:B.Decor d,
   B.MarkRegular D v->B.Redraws D v->B.Spans D v->d<=dmax:=by
 let⟨K,hK,c,hc,h⟩:=batches G
 let⟨N,hN⟩:=exists_nat_gt (2592*L^2*K^4/(c^2*a^2))
 refine⟨N,?_⟩
 intro B d hb v hv hr hs
 let⟨V,hV,hl,hu⟩:=h hb
 exact Nat.cast_le.mp ((Dimension.bdReal hK hc hb.good hv hr hs hV hl hu).trans hN.le)
end RC.FR.Sweep
end

section
open Finset EuclideanGeometry
open Filter Topology
open scoped Classical BigOperators
namespace RC.FR
open Arrays
namespace Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}{B B':Rtd S}
  {D:S.Data}{G:Sched D.tests}{q:ℕ->Idx}
open Pchs.Data
variable{d:ℕ}{v:B.Decor d}{w:B'.Decor d}
lemma MostCtrs.congr{J:ℕ}{E:ℕ->Set Idx}{P Q:ℕ->Idx->Prop}
  (h:MostCtrs J E P)(he:∀ᶠ n in U,P n=Q n):MostCtrs J E Q:=by
 intro ε hε
 filter_upwards[h ε hε,he] with n hn hk
 rw[←hk]
 exact hn
lemma ListData.reproduces(h:ListData G B v)
  (hmax:¬∃B':Rtd S,∃w':B'.Decor (d+1),ListData G B' w'):
  B.Reproduces D v:=by
 intro K hK
 obtain⟨C,hC,hc⟩:=h.spans.coef K
 refine⟨C,hC,?_⟩
 intro J E z hz hg t ε hε
 let u:=fun n=>if ∀p r,|z n p r|<=K then z n else 0
 have hu (n)(p)(r):|u n p r|<=K:=by
  unfold u
  split
  ·rename_i hn
   exact hn p r
  ·simpa using hK.le
 have he:∀ᶠ n in U,z n=u n:=hz.mono fun _ hn=>(if_pos hn).symm
 have hh:∀t:ℕ,∀ε:ℝ,0<ε ->
   MostCtrs J E (fun n q=>B.GoodNear D (u n) q t ε):=
  fun t ε hε=>(hg t ε hε).congr (he.mono fun _ hn=>by rw[hn])
 have hfit:MostCtrs J E (fun n q=>B.FitsNear D v C (u n) q t ε):=by
  by_contra hf
  exact hmax (h.augment hK hc hu hh hε hf)
 exact hfit.congr (he.mono fun _ hn=>by rw[hn])
lemma selList(G:Sched D.tests):
  ∃d:ℕ,∃B:Rtd S,∃v:B.Decor d,ListData G B v∧B.Reproduces D v:=by
 obtain⟨m,hm⟩:=Sweep.uniformDim G
 let A:=fun n=>∃B:Rtd S,∃v:B.Decor n,ListData G B v
 have hmax {n}(h:A n):n<=m:=by
  obtain⟨_,v,hv⟩:=h
  exact hm hv.root.rich v (by
   obtain⟨P,_,_⟩:=hv.root.rich.phys hv.root.trace
   exact(P.msrd hv.msrd).regular) hv.redraws hv.spans
 obtain⟨B,hB⟩:=fstList G
 have h₂:A 2:=⟨B,_,hB⟩
 let V:=(range (m+1)).filter A
 have hh (n):n∈V↔A n:=⟨fun h=>(memFilt.mp h).2,
  fun h=>memFilt.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hmax h)),h⟩⟩
 have hv:V.Nonempty:=⟨2,(hh _).mpr h₂⟩
 let d:=V.max' hv
 obtain⟨B,v,h⟩:=(hh d).mp (Finset.max'_mem _ _)
 exact⟨d,B,v,h,h.reproduces (fun he =>
  (Nat.lt_succ_self d).not_ge (Finset.le_max' _ _ ((hh _).mpr he)))⟩
end Rtd
end RC.FR
end

section
open Filter Topology MeasureTheory Finset
open scoped Classical
namespace RC.FR.Sweep
open Arrays Rtd
variable{L a δ:ℝ}{S:Pchs L a δ}
  {B:Rtd S}{D:S.Data}{G:Sched D.tests}
  {P:B.Phys D}{d:ℕ}{v:B.Decor d}
  {w:Vw}{J K:ℕ}
section
def flagMean(w:Vw)(P:B.Phys D)(K:ℕ)(u:Lv B D->Pt->ℝ):=(∑ p∈w.nodes B K,∑ r:F3,
  if hl:B.live D (B.rAt p r) then
   P.spd (B.rAt p r)*u ⟨_,hl⟩ (w.pos P p)
  else 0)/(w.R:ℝ)^2
end
section
lemma flagMeanEq(w:Vw)(P:B.Phys D)(K:ℕ)
  (I:Fset (Lv B D))(u:Lv B D->Pt->ℝ)
  (hu:∀l∉I,∀z,u l z=0):
  flagMean w P K u=(∑ l∈I,ViewSmp w P K (u l) l.val)/w.R:=by
 let W:=I.image (fun l=>l.val)
 let f (l:B.Car)(p:B.Nd):=
  if hl:B.live D l then P.spd l*u ⟨l,hl⟩ (w.pos P p) else 0
 have he (l:B.Car)(p:B.Nd):(if l∈W then f l p else 0)=f l p:=by
  by_cases h:l∈W
  ·exact if_pos h
  rw[if_neg h]
  unfold f
  split
  next hl =>
   rw[hu ⟨l,hl⟩ (fun hi=>h (inImg.mpr ⟨_,hi,rfl⟩)),mul_zero]
  rfl
 have hh:∑ l∈W,∑ p∈w.thru K l,f l p =
   ∑ p∈w.nodes B K,∑ r:F3,f (B.rAt p r) p:=by
  rw[roleSum,sum_comm (s:=w.nodes B K)]
  exact sumExt rfl fun r _ =>
   (sumThru w K W r f).trans (sumExt rfl fun p _=>he _ p)
 change(∑ p∈w.nodes B K,∑ r:F3,f (B.rAt p r) p)/(w.R:ℝ)^2=_
 rw[←hh,sq,div_mul_eq_div_div]
 unfold W
 rw[sum_image Subtype.val_injective.injOn,sum_div]
 congr 1
 apply sumExt rfl
 intro l _
 simp[f,dif_pos l.property,←mul_sum,ViewSmp,mul_div_assoc]
lemma flagMeanWtd(w:Vw)(P:B.Phys D)(K:ℕ)
  (I:Fset (Lv B D))(g:Lv B D->ℝ)(u:Lv B D->Pt->ℝ)
  (hu:∀l∉I,∀z,u l z=0):
  flagMean w P K (fun l z=>g l*u l z) =
   (∑ l∈I,g l*ViewSmp w P K (u l) l.val)/w.R:=by
 rw[flagMeanEq w P K I _ (fun l hl z=>by rw[hu l hl z,mul_zero])]
 simp[ViewSmp,←mul_sum,mul_div_assoc,mul_left_comm (g _)]
end
section
variable{ι:Type*}{F:Filter ι}{Y:ι->Vw}{T:Type*}[FinT T]
lemma viaTests{f:T->Pt->ℝ}(hf:∀j,Cts (f j))
  (ho:∀j,Off (f j) 3)(c:T->ℝ)(m h:ℝ):
  along (fun z=>∑ j,c j*f j z) m h =
   ∑ j,c j*along (f j) m h:=by
 have hi (j:T):Integrable (fun x:ℝ=>f j (x,m*x+h)):=by
  have hu:Off (fun x:ℝ=>f j (x,m*x+h)) 3:=
   fun x hx=>Transverse.offGr (ho j) _ _ (by rwa[←Real.norm_eq_abs])
  exact((hf j).comp (by fun_prop)).integrable_of_hasCompactSupport hu.compact
 unfold along
 rw[integral_finsetSum]
 ·exact sumExt rfl fun j _=>integral_const_mul _ _
 ·exact fun j _=>(hi j).const_mul _
lemma smpTests(w:Vw)(P:B.Phys D)(K:ℕ)
  (f:T->Pt->ℝ)(c:T->ℝ)(l:B.Car):
  ViewSmp w P K (fun z=>∑ j,c j*f j z) l =
   ∑ j,c j*ViewSmp w P K (f j) l:=by
 unfold ViewSmp
 rw[sum_comm,sum_div,mul_sum]
 exact sumExt rfl fun j _=>by rw[←mul_sum];ring
lemma Surv.integrateTests(s:Surv P G F Y) (Z:B.Rte)
  (hK:reachDisk P.A<=K) {f:T->Pt->ℝ} (hf:∀j,Cts (f j))
  (ho:∀j,Off (f j) 3) {η:ℝ} (hη:0<η):
  ∀ᶠ i in F,∀l∈(Y i).active G B K,∀c:T->ℝ,(∀j,|c j|<=1) ->
   let u:=fun z=>∑ j,c j*f j z
   |along u (B.slp l) ((Y i).off P l)-ViewSmp (Y i) P K u l| <=
    (Fintype.card T:ℝ)*η:=by
 filter_upwards[eventually_all.mpr fun j=>s.integrate Z K (hf j) (ho j) hK hη] with i hi
 intro l hl c hc
 dsimp only
 rw[viaTests hf ho,smpTests,←card_univ]
 apply sumErr
 intro j _
 rw[←mul_sub,abs_mul,absSubC]
 exact(mul_le_of_le_one_left (absNN _) (hc j)).trans (hi j l hl)
open Transverse (Bdd)
def monomialTest(f:Pt->ℝ)(j:F3×F3)(z:Pt):=f z*z.1^j.1.val*z.1^j.2.val
def pairCoeff(q q':RP)(j:F3×F3):=q.coeff j.1.val*q'.coeff j.2.val
lemma pairCoeffLe{q q':RP} (hq:Bdd 1 q) (hq':Bdd 1 q')
  (j:F3 × F3):|pairCoeff q q' j|<=1:=by
 rw[pairCoeff,abs_mul]
 exact(mul_le_of_le_one_left (absNN _) (hq.2 _ (Nat.le_of_lt_succ j.1.isLt))).trans
  (hq'.2 _ (Nat.le_of_lt_succ j.2.isLt))
lemma Surv.integrateProducts(s:Surv P G F Y) (Z:B.Rte)
  (hK:reachDisk P.A<=K) {f:Pt->ℝ} (hf:Cts f)
  (ho:Off f 3) {η:ℝ} (hη:0<η):
  ∀ᶠ i in F,∀l∈(Y i).active G B K,∀q q':RP,
   Bdd 1 q->Bdd 1 q' ->
   |Transverse.viaQ f (B.slp l) ((Y i).off P l) (q*q') -
    ViewSmp (Y i) P K (fun z=>f z*(q*q').eval z.1) l|<=9*η:=by
 have hc:∀j,Cts (monomialTest f j):=by
  intro j
  unfold monomialTest
  fun_prop
 have hs:∀j,Off (monomialTest f j) 3:=by
  intro j z hz
  rw[monomialTest,ho z hz,zero_mul,zero_mul]
 filter_upwards[s.integrateTests Z hK hc hs hη] with i hi
 intro l hl q q' hq hq'
 have hu:=hi l hl _ (pairCoeffLe hq hq')
 simp only[←(show (fun z:Pt=>f z*(q*q').eval z.1) = fun z=>∑ j,pairCoeff q q' j*monomialTest f j z from by
  funext z
  rw[Polynomial.eval_mul,←hq.eval,←hq'.eval,Fintype.sum_prod_type]
  simp only[Transverse.polyval,Transverse.Bdd.pack,sum_mul,mul_sum]
  rw[sum_comm]
  exact sumExt rfl fun i _=>sumExt rfl fun j _=>by
   unfold pairCoeff monomialTest
   dsimp only
   ring)] at hu
 rw[show(Fintype.card (F3 × F3):ℝ)=9 by norm_num] at hu
 exact hu
end
end RC.FR.Sweep
end

section
open Finset MvPolynomial
open scoped Classical
namespace RC.FR.Moment
variable{σ:Type*}
section
open MeasureTheory
def pair(ρ:ℝ)(p q:Poly):ℝ:=∫ z:Pt,wtd ρ p z*value q z
lemma pair_integrable(ρ:ℝ)(p q:Poly):Integrable (fun z=>wtd ρ p z*value q z) volume:=((contWtd _ _).mul (contVal _)).integrable_of_hasCompactSupport
  (compactOfOff (ρ:=ρ) fun _ hz=>by rw[Pi.mul_apply,wtdOff _ hz,zero_mul])
lemma pair_comm(ρ:ℝ)(p q:Poly):pair ρ p q=pair ρ q p:=by
 apply integral_congr_ae
 exact Filter.Eventually.of_forall fun z=>by simp[wtd];ring
lemma pairAdd(ρ:ℝ) (p q u:Poly):
  pair ρ (p+q) u=pair ρ p u+pair ρ q u:=by
 simp[pair,wtdAdd,Pi.add_apply,add_mul]
 exact integral_add (pair_integrable _ _ _) (pair_integrable _ _ _)
lemma pairSmul(ρ c:ℝ)(p q:Poly):pair ρ (c•p) q=c*pair ρ p q:=by
 simp only[pair,wtdSmul,Pi.smul_apply,smEqMul,mul_assoc]
 exact integral_const_mul _ _
lemma pairPos{ρ:ℝ} (hρ:0<ρ) (k:ℕ) {p:Poly} (hp:p≠0):
  0<pair ρ (shell ρ^k*p) p:=by
 obtain⟨x,hx,hp⟩:=nonzeroInDisk hρ hp
 have he (z):wtd ρ (shell ρ^k*p) z*value p z =
   weight ρ z*(value (shell ρ) z)^k*(value p z)^2:=by
  rw[wtd,valMul,valPow]
  ring
 apply integral_pos_of_integrable_nonneg_nonzero
  ((contWtd _ _).mul (contVal _)) (pair_integrable _ _ _) _ (x:=x)
 ·rw[Pi.mul_apply,he]
  exact(mul_pos (mul_pos (weight_pos hx) (pow_pos (by rw[valShell];exact hx) k))
   (sq_pos_of_ne_zero hp)).ne'
 ·intro z
  change 0<=wtd ρ (shell ρ^k*p) z*value p z
  by_cases hz:z∈disk ρ
  ·rw[he]
   exact mulNN (mulNN (weight_nonneg _ _) (pow_nonneg
    ((show 0<value (shell ρ) z from by rw[valShell];exact hz).le) k)) (sqNN _)
  ·rw[wtdOff _ hz,zero_mul]
def gram(ρ:ℝ)(D:ℕ):(restrictTotalDegree (Fin 2) ℝ D) →ₗ[ℝ]
  Module.Dual ℝ (restrictTotalDegree (Fin 2) ℝ D) where
 toFun p:=
  {toFun:=fun q=>pair ρ q.val p.val
   map_add':=fun _ _=>pairAdd _ _ _ _
   map_smul':=fun _ _=>pairSmul _ _ _ _}
 map_add' p q:=by
  apply LinearMap.ext
  intro x
  change pair ρ x.val (p.val+q.val)=pair ρ x.val p.val+pair ρ x.val q.val
  rw[pair_comm,pairAdd,pair_comm _ p.val,pair_comm _ q.val]
 map_smul' c p:=by
  apply LinearMap.ext
  intro x
  change pair ρ x.val (c•p.val)=c*pair ρ x.val p.val
  rw[pair_comm,pairSmul,pair_comm]
lemma gramApply(ρ:ℝ)(D:ℕ)(p q:restrictTotalDegree (Fin 2) ℝ D):gram ρ D p q=pair ρ q.val p.val:=rfl
set_option maxHeartbeats 1000000 in
lemma gramSurjective{ρ:ℝ}(hρ:0<ρ)(D:ℕ):Function.Surjective (gram ρ D):=by
 have hfin:Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ D)=Module.finrank ℝ (Module.Dual ℝ (restrictTotalDegree (Fin 2) ℝ D)):=
  (Subspace.dual_finrank_eq (K:=ℝ) (V:=restrictTotalDegree (Fin 2) ℝ D)).symm
 apply(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
 rw[←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
 intro p hp
 apply Subtype.ext
 change p.val=0
 by_contra hn
 have h:pair ρ p.val p.val=0:=by
  have h0:=DFunLike.congr_fun hp p
  rw[LinearMap.zero_apply,gramApply] at h0
  exact h0
 have hg:=pairPos hρ 0 hn
 rw[pow_zero,one_mul,h] at hg
 exact lt_irrefl _ hg
lemma gramRepresentation{ρ:ℝ}(hρ:0<ρ)(D:ℕ)
  (F:(Pt->ℝ)->ℝ)(hl:IsLinearMap ℝ (fun p:Poly=>F (wtd ρ p))):
  ∃G:Poly,G.totalDegree<=D ∧
   ∀p:Poly,p.totalDegree<=D->F (wtd ρ p)=pair ρ p G:=by
 let⟨g,hg⟩:=gramSurjective hρ D ((hl.mk' _).domRestrict _)
 refine⟨g.val,(mem_restrictTotalDegree _ _ _).mp g.property,fun p hp=>?_⟩
 exact(DFunLike.congr_fun hg ⟨p,(mem_restrictTotalDegree _ _ _).mpr hp⟩).symm
lemma pairProj[FinT σ] (ρ:ℝ) (a:σ->ℝ) (G:σ->Poly) (p:Poly):
  pair ρ p (proj a G)=∑ j,a j*pair ρ p (G j):=by
 simp[pair,valProj,mul_sum]
 have hi (j:σ):Integrable (fun z=>wtd ρ p z*(a j*value (G j) z)) volume:=by
  simp_rw [mul_left_comm (wtd _ _ _) (a j)]
  exact(pair_integrable _ _ _).const_mul _
 rw[integral_finsetSum _ (fun j _=>hi j)]
 refine sumExt rfl fun j _=>?_
 simp_rw [mul_left_comm (wtd _ _ _) (a j)]
 exact integral_const_mul _ _
end
section
open Filter Topology MeasureTheory
lemma cut_derivative{b f g:ℝ->ℝ} (hb:Cts b)
  (hf:∀x,HasDerivAt f (g x) x)
  (hz:∀x,b x=0->f x=0∧g x=0) (x:ℝ):
  HasDerivAt ({x | 0<b x}.indicator f) ({x | 0<b x}.indicator g x) x:=by
 let S:={t | 0<b t}
 rcases lt_trichotomy 0 (b x) with h | h | h
 ·rw[Set.indicator_of_mem (show x∈S from h)]
  apply(hf x).congr_of_eventuallyEq
  exact((isOpen_lt continuous_const hb).eventually_mem h).mono fun _ ht=>Set.indicator_of_mem ht _
 ·have hn:x ∉ S:=h.not_lt
  let⟨he,hg⟩:=hz x h.symm
  have hh:=hf x
  rw[Set.indicator_of_notMem hn,hasDerivAt_iff_isLittleO]
  rw[hg,hasDerivAt_iff_isLittleO] at hh
  rw[Set.indicator_of_notMem hn]
  simp only[he,smul_zero,sub_zero] at hh ⊢
  exact(Asymptotics.isBigO_of_le _ (norm_indicator_le_norm_self f)).trans_isLittleO hh
 ·have hn:x ∉ S:=h.not_gt
  rw[Set.indicator_of_notMem hn]
  apply(hasDerivAt_const x 0).congr_of_eventuallyEq
  exact((isOpen_lt hb continuous_const).eventually_mem h).mono fun t ht =>
   Set.indicator_of_notMem (show t ∉ S from(show b t<0 from ht).not_gt) _
def sectionWt(ρ m h:ℝ) (n:ℕ) (p:Poly) (x:ℝ):ℝ:=
 wtd ρ (shell ρ^n*p) (x,m*x+h)
section
variable(ρ m h:ℝ)(n:ℕ)(p:Poly)
include ρ m h n p
lemma sectionCut:
  sectionWt ρ m h n p =
   {x | 0<ρ^2-x^2-(m*x+h)^2}.indicator
    (fun x=>value (shell ρ^(n+1)*p) (x,m*x+h)):=by
 funext x
 rw[sectionWt,←cutShell,←mul_assoc,←pow_succ']
 exact(Set.indicator_comp_right (s:=disk ρ) (g:=value (shell ρ^(n+1)*p))
  (x:=x) (fun u=>(u,m*u+h))).symm
lemma sectionIntegrable (q:RP):
  Integrable (sectionWt ρ m h n p*fun x=>q.eval x) volume:=by
 apply(((contWtd _ _).comp (show Cts (fun x:ℝ=>(x,m*x+h)) by fun_prop)).mul q.continuous).integrable_of_hasCompactSupport
 apply HasCompactSupport.mul_right
 refine HasCompactSupport.of_support_subset_isCompact
  (isCompact_Icc (a:=-|ρ|) (b:=|ρ|)) ?_
 intro x hx
 exact abs_le.mp (diskBds (by
  by_contra hn
  exact hx (wtdOff _ hn))).1
lemma lineParts (q:RP):
  (∫ x,sectionWt ρ m h n (step ρ m n p) x*q.eval x) =
   -(∫ x,sectionWt ρ m h (n+1) p x*q.derivative.eval x):=by
 have h:=integral_mul_deriv_eq_deriv_mul_of_integrable
  (u:=sectionWt ρ m h (n+1) p) (v:=fun x=>q.eval x)
  (u':=sectionWt ρ m h n (step ρ m n p)) (v':=fun x=>q.derivative.eval x)
  (fun x _=>(by
   rw[sectionCut,sectionCut]
   apply cut_derivative (by fun_prop)
   ·intro t
    have ht:=(line m h (shell ρ^(n+2)*p)).hasDerivAt t
    simp_rw [lineDeriv,stepSpec,lineEval] at ht
    exact ht
   ·intro t ht
    have he:value (shell ρ) (t,m*t+h)=0:=(valShell _ _).trans ht
    simp only[valMul,valPow,he,zero_pow (Nat.succ_ne_zero _),zero_mul,and_self])) (fun x _=>q.hasDerivAt x)
  (sectionIntegrable _ _ _ _ _ _) (sectionIntegrable _ _ _ _ _ _)
  (sectionIntegrable _ _ _ _ _ _)
 rw[h,neg_neg]
lemma lineShift (q:RP):
  (∫ x,wtd ρ (shift ρ m n p) (x,m*x+h)*q.eval x) =
  (-1)^n*∫ x,wtd ρ (shell ρ^n*p) (x,m*x+h) *
   (Polynomial.derivative^[n] q).eval x:=by
 induction n generalizing p with
 | zero=>simp[shift]
 | succ n ih =>
  rw[shift,ih,Function.iterate_succ_apply',pow_succ (-1:ℝ)]
  have he:=lineParts ρ m h n p (Polynomial.derivative^[n] q)
  unfold sectionWt at he
  rw[he]
  ring
end
lemma lineTestZero(ρ:ℝ)(d:ℕ)(m h:ℝ)(p:Poly)(q:RP)
  (hq:q.natDegree<=d):
  (∫ x:ℝ,test ρ d m p (x,m*x+h)*q.eval x)=0:=by
 rw[testEq,lineShift,Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hq)]
 simp
def shear(m:ℝ):Pt ≃ₜ Pt where
 toFun z:=(z.1,m*z.1+z.2)
 invFun z:=(z.1,z.2-m*z.1)
 left_inv z:=Prod.ext rfl (add_sub_cancel_left _ _)
 right_inv z:=Prod.ext rfl (add_sub_cancel _ _)
 continuous_toFun:=by fun_prop
 continuous_invFun:=by fun_prop
lemma integralShear(m:ℝ) {f:Pt->ℝ} (hf:Cts f) (hs:HasCompactSupport f):
  (∫ z,f z)=∫ h,∫ x,f (x,m*x+h):=by
 calc
  _=∫ x,∫ y,f (x,y):=integral_prod f (hf.integrable_of_hasCompactSupport hs)
  _=∫ x,∫ h,f (x,m*x+h):=by
   apply integral_congr_ae
   exact Eventually.of_forall fun x =>
    (integral_add_left_eq_self (fun y=>f (x,y)) (m*x)).symm
  _=_:=integral_integral_swap (f:=fun x h=>f (x,m*x+h)) ((hf.comp (shear m).continuous).integrable_of_hasCompactSupport (hs.comp_homeomorph _))
lemma pairShear(ρ m:ℝ)(p q:Poly):
  pair ρ p q=∫ h,∫ x,wtd ρ p (x,m*x+h)*(line m h q).eval x:=by
 simp_rw [lineEval]
 exact integralShear m ((contWtd _ _).mul (contVal _))
  ((compactOfOff fun _ hz=>wtdOff p hz)).mul_right
lemma pairShift(ρ m:ℝ) (n:ℕ) (p q:Poly):
  pair ρ (shift ρ m n p) q =
   (-1)^n*pair ρ (shell ρ^n*p) ((dSl m)^[n] q):=by
 rw[pairShear ρ m,pairShear ρ m,←integral_const_mul]
 apply integral_congr_ae
 refine Eventually.of_forall fun h=>?_
 dsimp only
 rw[lineShift,lineIterate]
end
section
open MeasureTheory
variable[FinT σ]{ρ:ℝ}{M:σ->σ->ℝ}
lemma energyPos(hρ:0<ρ) (hM:Pos M) {G:σ->Poly} (hG:G≠0):
  0<∑ j,pair ρ (proj (M j) G) (G j):=by
 let V (z:Pt) (j:σ):=value (G j) z
 let f (j:σ) (z:Pt):=wtd ρ (proj (M j) G) z*V z j
 have hf (j:σ):Integrable (f j) volume:=pair_integrable _ _ _
 have he (z):∑ j,f j z =
   weight ρ z*∑ j,(∑ k,M j k*V z k)*V z j:=by
  rw[mul_sum]
  simp only[f,wtd,valProj,V,mul_assoc]
 have hn:0<=fun z=>∑ j,f j z:=by
  intro z
  change 0<=∑ j,f j z
  rw[he]
  apply mulNN (weight_nonneg _ _)
  by_cases hz:V z=0
  ·simp[hz]
  ·exact(hM _ hz).le
 obtain⟨j,hj⟩:=Function.ne_iff.mp hG
 obtain⟨z,hz,hv⟩:=nonzeroInDisk hρ hj
 have hc:Cts (fun z=>∑ j,f j z):=
  continuous_finsetSum _ fun _ _=>(contWtd _ _).mul (contVal _)
 have hp:=integral_pos_of_integrable_nonneg_nonzero hc
  (integrable_finsetSum _ fun j _=>hf j) hn
  (show(∑ j,f j z)≠0 from(he z).trans_ne (mul_pos (weight_pos hz) (hM _ (Function.ne_iff.mpr ⟨j,hv⟩))).ne')
 rw[integral_finsetSum _ (fun j _=>hf j)] at hp
 exact hp
lemma derivative_zero{n D:ℕ} (hρ:0<ρ) (m:ℝ) (hn:n<=D)
  {q:Poly} (hq:q.totalDegree<=D)
  (hz:∀p:Poly,p.totalDegree+n<=D->pair ρ (shift ρ m n p) q=0):
  (dSl m)^[n] q=0:=by
 by_contra he
 have hd:((dSl m)^[n] q).totalDegree+n<=D:=by
  have:=degIterate m q n
  omega
 have h:=hz _ hd
 rw[pairShift] at h
 exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pairPos hρ n he).ne' h
variable{Lbl Sit:Type*}{rAt:Sit->F3->Lbl}
  {m:Lbl->ℝ}{v:Lbl->σ->ℝ}{d:ℕ}
lemma wtdVanish(hρ:0<ρ)
  (H:∀D≥3,Slope.Frm rAt m v D) (hs:Spans v)
  (F:σ→(Pt→ℝ)→ℝ)
  (hl:∀j,IsLinearMap ℝ (fun p:Poly=>F j (wtd ρ p)))
  (ha:Annihilates ρ d m v F)
  (hM:Pos M) (ho:Orthogonal ρ d m v M F):
  ∀j p,F j (wtd ρ p)=0:=by
 intro j p
 let D:=max 3 (max (d+1) p.totalDegree)
 choose G hG hF using fun k=>gramRepresentation hρ D (F k) (hl k)
 have hdir (i):(dSl (m i))^[d+1] (proj (v i) G)=0:=by
  apply derivative_zero hρ _ ((leMaxL _ _).trans (leMaxR _ _)) (degProj hG _)
  intro q hq
  rw[pairProj]
  refine Eq.trans (sumExt rfl fun k _=>?_) (ha i q)
  rw[testEq,hF k _ ((degree_shift ρ (m i) (d+1) q).trans hq)]
 have hg:G=0:=by
  by_contra hn
  exact(energyPos hρ hM hn).ne' (by
   refine Eq.trans (sumExt rfl fun k _=>?_) (ho G (degReduction (H D (leMaxL _ _)) hs G hG hdir) hdir)
   exact(hF k _ (degProj hG _)).symm)
 rw[hF _ _ ((leMaxR _ _).trans (leMaxR _ _)),hg,Pi.zero_apply]
 simp[pair,valZero]
end
end RC.FR.Moment
end

section
open Finset MeasureTheory Filter Topology
open scoped Classical
namespace RC.FR.First
open Moment Transverse
open Arrays (U)
variable{Lbl σ:Type*}{G:Subalgebra ℝ (Lbl->ℝ)}
  {Λ:(Lbl->ℝ)->ℝ}{v:Lbl->σ->ℝ}
section
structure Faithful(G:Subalgebra ℝ (Lbl->ℝ))(Λ:(Lbl->ℝ)->ℝ):Prop where
 add:∀f∈G,∀g∈G,Λ (f+g)=Λ f+Λ g
 smul:∀c:ℝ,∀f∈G,Λ (c•f)=c*Λ f
 pos:∀f∈G,f≠0->0<Λ (f*f)
lemma Faithful.zero(H:Faithful G Λ):Λ 0=0:=by simpa using H.smul 0 0 G.zero_mem
lemma Faithful.sub(H:Faithful G Λ){f g:Lbl->ℝ}(hf:f∈G)(hg:g∈G):
  Λ (f-g)=Λ f-Λ g:=by
 rw[sub_eq_add_neg,H.add _ hf _ (G.neg_mem hg)]
 have he:=H.smul (-1) _ hg
 rw[neg_one_smul,neg_one_mul] at he
 rw[he,sub_eq_add_neg]
lemma Faithful.sum(H:Faithful G Λ){ι:Type*}(s:Fset ι)(f:ι->Lbl->ℝ)
  (hf:∀j∈s,f j∈G):Λ (∑ j∈s,f j)=∑ j∈s,Λ (f j):=by induction s using Finset.induction_on with
 | empty=>simp[H.zero]
 | @insert j s hj ih =>
  have hu:∀k∈s,f k∈G:=fun _ h=>hf _ (mem_insert_of_mem h)
  rw[sum_insert hj,sum_insert hj,H.add _ (hf _ (mem_insert_self _ _)) _ (G.sum_mem hu),ih hu]
abbrev col(v:Lbl->σ->ℝ)(j:σ)(i:Lbl):ℝ:=v i j
variable[FinT σ]
def dot(v:Lbl->σ->ℝ)(x:σ->ℝ):Lbl->ℝ:=∑ j,x j•col v j
lemma dotApply(v:Lbl->σ->ℝ)(x:σ->ℝ)(i:Lbl):dot v x i=∑ j,v i j*x j:=by simp only[dot,Finset.sum_apply,Pi.smul_apply,smEqMul,col,mul_comm]
lemma dotMem(hv:∀j,col v j∈G)(x:σ->ℝ):dot v x∈G:=G.sum_mem fun j _=>G.smul_mem (hv j) _
def gram(Λ:(Lbl->ℝ)->ℝ)(v:Lbl->σ->ℝ)(j k:σ):ℝ:=Λ (col v j*col v k)
lemma Faithful.expand(H:Faithful G Λ)(hv:∀j,col v j∈G)
  {g:Lbl->ℝ}(hg:g∈G)(x:σ->ℝ):
  Λ (g*dot v x)=∑ j,Λ (g*col v j)*x j:=by
 simp only[dot,mul_sum,mul_smul_comm]
 rw[H.sum _ _ (fun j _=>G.smul_mem (G.mul_mem hg (hv j)) _)]
 exact sumExt rfl fun j _=>(H.smul _ _ (G.mul_mem hg (hv j))).trans (mul_comm _ _)
lemma Faithful.positive(H:Faithful G Λ)(hv:∀j,col v j∈G)
  (hs:Spans v):Pos (gram Λ v):=by
 intro x hx
 have hp:=H.pos _ (dotMem hv x) (by
  intro he
  apply hx
  apply hs
  intro i
  rw[←dotApply,he,Pi.zero_apply])
 rw[H.expand hv (dotMem hv x)] at hp
 refine hp.trans_eq (sumExt rfl fun j _=>?_)
 rw[mul_comm (dot v x),H.expand hv (hv j)]
 rfl
def action(M:σ->σ->ℝ):(σ->ℝ) →ₗ[ℝ](σ->ℝ) where
 toFun x j:=∑ k,M j k*x k
 map_add' x y:=by funext j;simp[mul_add,sum_add_distrib]
 map_smul' c x:=by
  funext j
  simp only[Pi.smul_apply,smEqMul,RingHom.id_apply,mul_sum]
  exact sumExt rfl fun _ _=>mul_left_comm _ _ _
variable{M:σ->σ->ℝ}
lemma actionBijective(hp:Pos M):Function.Bijective (action M):=by
 suffices hi:Function.Injective (action M) from
  ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
 rw[←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
 intro x hx
 by_contra hn
 have hh:0<∑ j,action M x j*x j:=hp _ hn
 simp[hx] at hh
def solve(hp:Pos M):(σ->ℝ) ≃ₗ[ℝ] (σ->ℝ):=
 (LinearEquiv.ofBijective (action M) (actionBijective hp)).symm
lemma solveSpec(hp:Pos M) (b:σ->ℝ) (j:σ):
  ∑ k,M j k*solve hp b k=b j:=by
 exact congrFun ((LinearEquiv.ofBijective (action M) (actionBijective hp)).apply_symm_apply b) j
section
variable(H:Faithful G Λ)(hv:∀j,col v j∈G)(hp:Pos (gram Λ v)){g:Lbl->ℝ}(hg:g∈G)
include H hv hp g hg
lemma Faithful.project:
  ∃a:σ->ℝ,∀j,Λ ((g-dot v a)*col v j)=0:=by
 let b:=fun j=>Λ (g*col v j)
 refine⟨solve hp b,fun j=>?_⟩
 rw[sub_mul,H.sub (G.mul_mem hg (hv j)) (G.mul_mem (dotMem hv _) (hv j)),
  mul_comm (dot v _),H.expand hv (hv j),sub_eq_zero]
 exact(solveSpec hp b j).symm
lemma Faithful.projVal
  {a:σ->ℝ} (ha:∀j,Λ ((g-dot v a)*col v j)=0) (b:σ->ℝ):
  Λ (g*dot v (solve hp b))=∑ j,a j*b j:=by
 have he:=H.expand hv (G.sub_mem hg (dotMem hv a)) (solve hp b)
 simp[ha,zero_mul,sum_const_zero] at he
 rw[sub_mul,H.sub (G.mul_mem hg (dotMem hv _)) (G.mul_mem (dotMem hv _) (dotMem hv _)),
  sub_eq_zero] at he
 rw[he,mul_comm (dot v a),H.expand hv (dotMem hv _)]
 refine sumExt rfl fun j _=>?_
 rw[mul_comm (dot v _),H.expand hv (hv j),mul_comm]
 exact congrArg (a j*·) (solveSpec hp b j)
end
end
section
variable[FinT σ]{w:ℕ->Fset Lbl}{m:Lbl->ℝ}{h:ℕ->Lbl->ℝ}
  {Q:ℕ->Lbl->RP}{ρ:ℝ}{d:ℕ}
def L(w:ℕ->Fset Lbl) (m:Lbl->ℝ) (h:ℕ->Lbl->ℝ)
  (Q:ℕ->Lbl->RP) (ρ:ℝ) (g:Lbl->ℝ) (p:Poly) (n:ℕ):ℝ:=
 (∑ i∈w n,g i*viaQ (wtd ρ p) (m i) (h n i) (Q n i))/(n:ℝ)
lemma wtdIntegrable(ρ m h:ℝ) (p:Poly) (q:RP):
  Integrable (fun x:ℝ=>wtd ρ p (x,m*x+h)*q.eval x):=by
 have ho:Sweep.Off (fun x=>wtd ρ p (x,m*x+h)) (|ρ|+1):=
  fun x hx=>offGr ((fitsDisk ρ).off (fun _ hz=>wtdOff p hz)) _ _
   (by rwa[←Real.norm_eq_abs])
 exact(((contWtd _ _).comp (by fun_prop)).mul q.continuous).integrable_of_hasCompactSupport
  ho.compact.mul_right
def lineForm(ρ m h:ℝ) (q:RP):Poly →ₗ[ℝ] ℝ where
 toFun p:=viaQ (wtd ρ p) m h q
 map_add' p u:=by
  simp only[viaQ,wtdAdd,Pi.add_apply,add_mul]
  exact integral_add (wtdIntegrable _ _ _ _ _) (wtdIntegrable _ _ _ _ _)
 map_smul' c p:=by
  simp only[viaQ,wtdSmul,Pi.smul_apply,smEqMul,RingHom.id_apply,mul_assoc]
  exact integral_const_mul _ _
lemma LAdd(w:ℕ->Fset Lbl)(m:Lbl->ℝ)(h:ℕ->Lbl->ℝ)
  (Q:ℕ->Lbl->RP)(ρ:ℝ)(g:Lbl->ℝ)(p u:Poly)(n:ℕ):
  L w m h Q ρ g (p+u) n=L w m h Q ρ g p n+L w m h Q ρ g u n:=by
 have he (a b:ℝ)(q:RP):
   viaQ (wtd ρ (p+u)) a b q =
    viaQ (wtd ρ p) a b q+viaQ (wtd ρ u) a b q:=
  map_add (lineForm ρ a b q) p u
 simp[L,he,mul_add,sum_add_distrib,add_div]
lemma LSmul(w:ℕ->Fset Lbl)(m:Lbl->ℝ)(h:ℕ->Lbl->ℝ)
  (Q:ℕ->Lbl->RP)(ρ:ℝ)(g:Lbl->ℝ)(c:ℝ)(p:Poly)(n:ℕ):
  L w m h Q ρ g (c•p) n=c*L w m h Q ρ g p n:=by
 have he (a b:ℝ)(q:RP):
   viaQ (wtd ρ (c•p)) a b q=c*viaQ (wtd ρ p) a b q:=
  map_smul (lineForm ρ a b q) c p
 simp[L,he,mul_left_comm (g _) c,←mul_sum,mul_div_assoc]
lemma projection(H:Faithful G Λ) (hv:∀j,col v j∈G)
  (hp:Pos (gram Λ v))
  (hlim:∀g∈G,∀p:Poly,∃t,LimF (L w m h Q ρ g p) U (𝓝 t))
  (hzero:∀g∈G,(∀j,Λ (g*col v j)=0) ->
   ∀p,LimF (L w m h Q ρ g p) U (𝓝 0)):
  ∃F:σ->(Pt->ℝ)->ℝ,
   (∀j,IsLinearMap ℝ (fun p:Poly=>F j (wtd ρ p))) ∧
   ∀g∈G,∀p,LimF (L w m h Q ρ g p) U
    (𝓝 (Λ (g*dot v (fun j=>F j (wtd ρ p))))):=by
 let b (ψ:Pt->ℝ) (j:σ):=
  Arrays.lim fun n=>(∑ i∈w n,v i j*viaQ ψ (m i) (h n i) (Q n i))/(n:ℝ)
 have hb (j:σ) (p:Poly):
   LimF (L w m h Q ρ (col v j) p) U (𝓝 (b (wtd ρ p) j)):=by
  obtain⟨t,ht⟩:=hlim _ (hv j) p
  have he:b (wtd ρ p) j=t:=ht.limUnder_eq
  rwa[he]
 have hl:IsLinearMap ℝ (fun p:Poly=>b (wtd ρ p)):=by
  constructor
  ·intro p u
   funext j
   refine tendsto_nhds_unique (hb j (p+u)) ?_
   simpa only[Pi.add_apply,←LAdd] using(hb j p).add (hb j u)
  intro c p
  funext j
  refine tendsto_nhds_unique (hb j (c•p)) ?_
  simpa only[Pi.smul_apply,smEqMul,←LSmul] using(hb j p).const_mul c
 refine⟨fun j ψ=>solve hp (b ψ) j,?_,?_⟩
 ·intro j
  constructor
  ·intro p u
   dsimp only
   rw[hl.map_add,map_add,Pi.add_apply]
  intro c p
  dsimp only
  rw[hl.map_smul,map_smul,Pi.smul_apply]
 intro g hg p
 obtain⟨a,ha⟩:=H.project hv hp hg
 have ht:=hzero _ (G.sub_mem hg (dotMem hv a)) ha p
 have hsum:=tendsto_finsetSum univ (fun j _=>(hb j p).const_mul (a j))
 have hu:=ht.add hsum
 rw[zero_add,←H.projVal hv hp hg ha] at hu
 refine hu.congr' (.of_forall fun n=>?_)
 exact((show L w m h Q ρ g p n = L w m h Q ρ (g-dot v a) p n+∑ j,a j*L w m h Q ρ (col v j) p n from by
  simp only[L,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_div]
  rw[sub_add_eq_add_sub,eq_sub_iff_add_eq]
  congr 1
  simp only[dot,Finset.sum_apply,Pi.smul_apply,smEqMul,sum_mul,←mul_div_assoc,←sum_div,
   mul_sum,mul_assoc]
  rw[sum_comm])).symm
end
section
variable[FinT σ]{w:ℕ->Fset Lbl}{m:Lbl->ℝ}{h:ℕ->Lbl->ℝ}
  {Q:ℕ->Lbl->RP}{ρ:ℝ}{d:ℕ}
variable{F:σ->(Pt->ℝ)->ℝ}
lemma combined{ι:Type*}(T:Poly →ₗ[ℝ] ℝ)(s:Fset ι)(c:ι->ℝ)
  (q:ι->Poly):T (∑ k∈s,c k•q k)=∑ k∈s,c k*T (q k):=by simp
lemma testCombination(ρ:ℝ)(d:ℕ)(p:Poly):
  ∃(N:ℕ)(q:ℕ->Poly),∀t,
   test ρ d t p=wtd ρ (∑ k∈range N,t^k•q k):=by
 obtain⟨N,q,hq⟩:=testAsSum ρ d p
 refine⟨N,q,fun t=>?_⟩
 funext z
 rw[hq]
 simp[wtd,value,map_sum,←MvPolynomial.C_mul',map_mul,MvPolynomial.eval_C,mul_sum]
 exact sumExt rfl fun _ _=>mul_left_comm _ _ _
def response(v:Lbl->σ->ℝ)(m:Lbl->ℝ)(F:σ->(Pt->ℝ)->ℝ)
  (ρ:ℝ)(N:ℕ)(q:ℕ->Poly):Lbl->ℝ:=∑ k∈range N,m^k*dot v (fun j=>F j (wtd ρ (q k)))
lemma responseVal(hl:∀j,IsLinearMap ℝ (fun p:Poly=>F j (wtd ρ p)))
  {p:Poly} {N:ℕ} {q:ℕ->Poly}
  (ht:∀t,test ρ d t p=wtd ρ (∑ k∈range N,t^k•q k))
  (v:Lbl->σ->ℝ) (m:Lbl->ℝ) (i:Lbl):
  response v m F ρ N q i=∑ j,v i j*F j (test ρ d (m i) p):=by
 simp[response,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,dotApply,mul_sum,ht]
 rw[sum_comm]
 refine sumExt rfl fun j _=>?_
 have he:F j (wtd ρ (∑ k∈range N,m i^k•q k)) =
   ∑ k∈range N,m i^k*F j (wtd ρ (q k)):=
  combined (IsLinearMap.mk' _ (hl j)) (range N) (fun k=>m i^k) q
 rw[he,mul_sum]
 exact sumExt rfl fun _ _=>mul_left_comm _ _ _
lemma annihilates(H:Faithful G Λ) (hm:m∈G) (hv:∀j,col v j∈G)
  (hdeg:∀ᶠ n in U,∀i∈w n,(Q n i).natDegree<=d)
  (hl:∀j,IsLinearMap ℝ (fun p:Poly=>F j (wtd ρ p)))
  (hu:∀g∈G,∀p,LimF (L w m h Q ρ g p) U
   (𝓝 (Λ (g*dot v (fun j=>F j (wtd ρ p)))))):
  Annihilates ρ d m v F:=by
 intro i p
 obtain⟨N,q,ht⟩:=testCombination ρ d p
 rw[←responseVal hl ht]
 let r:=response v m F ρ N q
 have hr:r∈G:=G.sum_mem fun k _=>G.mul_mem (G.pow_mem hm k) (dotMem hv _)
 have hz:Λ (r*r)=0:=by
  have hu':=tendsto_finsetSum (range N) fun k _ =>
   hu _ (G.mul_mem hr (G.pow_mem hm k)) (q k)
  have hlim:LimF (fun n=>∑ k∈range N,L w m h Q ρ (r*m^k) (q k) n) U
    (𝓝 0):=by
   refine constLim.congr' ?_
   filter_upwards[hdeg] with n hn
   exact((show ∑ k∈range N,L w m h Q ρ (r*m^k) (q k) n=0 from by
    simp only[L,←sum_div,Pi.mul_apply,Pi.pow_apply]
    rw[sum_comm]
    suffices hi:∀i∈w n,∑ k∈range N,r i*m i^k *
      viaQ (wtd ρ (q k)) (m i) (h n i) (Q n i)=0 by rw[sum_eq_zero hi,zero_div]
    intro i hi
    simp only[mul_assoc,←mul_sum]
    have hz:viaQ (test ρ d (m i) p) (m i) (h n i) (Q n i)=0:=
     lineTestZero _ _ _ _ _ _ (hn i hi)
    rw[ht] at hz
    have he:=combined (lineForm ρ (m i) (h n i) (Q n i)) (range N) (fun k=>m i^k) q
    exact mul_eq_zero_of_right _ (he.symm.trans hz))).symm
  have he:=tendsto_nhds_unique hu' hlim
  conv_lhs=>arg 1;rhs;unfold r response
  rw[mul_sum,H.sum _ _ (fun k _=>G.mul_mem hr (G.mul_mem (G.pow_mem hm k)
   (dotMem hv _)))]
  simpa only[mul_assoc] using he
 have hr':r=0:=by
  by_contra hn
  exact(H.pos r hr hn).ne' hz
 exact congrFun hr' i
end
section
variable[FinT σ]{w:ℕ->Fset Lbl}{m:Lbl->ℝ}{h:ℕ->Lbl->ℝ}
  {Q:ℕ->Lbl->RP}{ρ:ℝ}{d:ℕ}
variable{F:σ->(Pt->ℝ)->ℝ}
lemma projected(T:Poly →ₗ[ℝ] ℝ)(a:σ->ℝ)(P:σ->Poly):T (proj a P)=∑ j,a j*T (P j):=by simp only[proj,MvPolynomial.C_mul',map_sum,map_smul,smEqMul]
lemma finOrthogonal(n:ℕ) (P:σ->Poly)
  (ho:∑ i∈w n,viaQ (wtd ρ (proj (v i) P)) (m i) (h n i) (Q n i)=0):
  ∑ j,L w m h Q ρ (col v j) (P j) n=0:=by
 simp only[L,←sum_div]
 rw[sum_comm]
 apply div_eq_zero_iff.mpr
 left
 refine Eq.trans (sumExt rfl fun i _=>?_) ho
 exact(projected (lineForm ρ (m i) (h n i) (Q n i)) (v i) P).symm
lemma fstVanish{Sit:Type*} {rAt:Sit→F3→Lbl}
  (hρ:0<ρ) (hFrame:∀D≥3,Slope.Frm rAt m v D) (hs:Spans v)
  (H:Faithful G Λ) (hm:m∈G) (hv:∀j,(fun i=>v i j)∈G)
  (hdeg:∀ᶠ n in U,∀i∈w n,(Q n i).natDegree≤d)
  (ho:∀ᶠ n in U,∀P:σ→Poly,(∀j,(P j).totalDegree≤d+1) →
   (∀i,(dSl (m i))^[d+1] (proj (v i) P)=0) →
   ∑ i∈w n,viaQ (wtd ρ (proj (v i) P)) (m i) (h n i) (Q n i)=0)
  (hlim:∀g∈G,∀p:Poly,∃t,LimF (L w m h Q ρ g p) U (𝓝 t))
  (hzero:∀g∈G,(∀j,Λ (g*(fun i=>v i j))=0) →
   ∀p,LimF (L w m h Q ρ g p) U (𝓝 0)):
  ∀g∈G,∀p,LimF (L w m h Q ρ g p) U (𝓝 0):=by
 have hv':∀j,col v j∈G:=hv
 have hp:=H.positive hv' hs
 obtain⟨F,hl,hu⟩:=projection H hv' hp hlim hzero
 have ha:=annihilates H hm hv' hdeg hl hu
 have hb:Orthogonal ρ d m v (gram Λ v) F:=by
  intro P hP hd
  have hu':=tendsto_finsetSum univ fun j _=>hu _ (hv' j) (P j)
  have ht:LimF (fun n=>∑ j,L w m h Q ρ (col v j) (P j) n) U (𝓝 0):=by
   refine constLim.congr' ?_
   filter_upwards[ho] with n hn
   exact(finOrthogonal n P (hn P hP hd)).symm
  have he:=tendsto_nhds_unique hu' ht
  have hx (j:σ):F j (wtd ρ (proj (gram Λ v j) P)) =
    ∑ k,gram Λ v j k*F j (wtd ρ (P k)):=
   projected (IsLinearMap.mk' _ (hl j)) (gram Λ v j) P
  simp_rw [hx]
  rw[sum_comm]
  refine Eq.trans (sumExt rfl fun j _=>?_) he
  rw[H.expand hv' (hv' j)]
  refine sumExt rfl fun k _=>?_
  rw[gram,mul_comm (col v k)]
 have hz:=wtdVanish hρ hFrame hs F hl ha hp hb
 intro g hg p
 have ht:=hu g hg p
 simpa only[dot,hz,zero_smul,sum_const_zero,mul_zero,H.zero] using ht
end
end RC.FR.First
namespace RC.FR.Transverse
open Moment
open Sweep (Off along integralDifference sumErr toZero closeLim)
variable{C M a ρ ε:ℝ}
section
def valHom:Poly →ₐ[ℝ] C(Pt,ℝ) where
 toFun p:=⟨value p,contVal p⟩
 map_zero':=ContinuousMap.ext valZero
 map_add' p q:=ContinuousMap.ext (valAdd p q)
 map_one':=ContinuousMap.ext fun z=>by change value 1 z=1;simp[value]
 map_mul' p q:=ContinuousMap.ext (valMul p q)
 commutes' c:=ContinuousMap.ext fun z=>by
  change value (algebraMap ℝ Poly c) z=c
  rw[MvPolynomial.algebraMap_eq,val_C]
lemma polyApprox{f:Pt->ℝ}(hf:Cts f){K:Set Pt}(hK:IsCompact K)
  (he:0<ε):∃p:Poly,∀z∈K,|f z-value p z|<=ε:=by
 obtain⟨g,hm,hg⟩:=
  ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
   (by
    intro z w hzw
    have he (j:Fin 2):value (MvPolynomial.X j) z≠value (MvPolynomial.X j) w ->
      ∃f∈(fun g:C(Pt,ℝ)=>(g:Pt->ℝ)) '' (valHom.range:Set C(Pt,ℝ)),f z≠f w:=
     fun h=>⟨_,⟨valHom _,⟨MvPolynomial.X j,rfl⟩,rfl⟩,h⟩
    by_cases h:z.1=w.1
    ·apply he 1
     simp[value]
     exact fun h'=>hzw (Prod.ext h h')
    apply he 0
    simpa[value] using h) ⟨f,hf⟩ hK he
 obtain⟨p,rfl⟩:=valHom.mem_range.mp hm
 refine⟨p,fun z hz=>?_⟩
 rw[absSubC,←Real.norm_eq_abs]
 exact(hg _ hz).le
lemma lvlMin{K:Set Pt}(hK:IsCompact K)
  {f:Pt->ℝ}(hf:Cts f)(hs:∀z∉disk ρ,f z=0)
  (he:0<ε):∃δ:ℝ,0<δ∧∀z∈K,ε<=|f z|->δ<=weight ρ z:=by
 by_cases h:(K∩{z | ε<=|f z|}).Nonempty
 ·let⟨z,hz,hz'⟩:=(hK.inter_right (isClosed_le continuous_const hf.abs)).exists_isMinOn
   h (contWt ρ).continuousOn
  refine⟨weight ρ z,weight_pos ?_,fun w hw hw'=>hz' ⟨hw,hw'⟩⟩
  by_contra hm
  have hu:ε<=|f z|:=hz.2
  rw[hs z hm,abs_zero] at hu
  exact he.not_ge hu
 exact⟨1,one_pos,fun z hz hz'=>(h ⟨z,hz,hz'⟩).elim⟩
lemma wtdApprox{f:Pt->ℝ} (hf:Cts f) (hs:∀z ∉ disk ρ,f z=0)
  (he:0<ε):∃p:Poly,∀z,|f z-wtd ρ p z|<=ε:=by
 let K:=Metric.closedBall (0:Pt) (|ρ|+1)
 have hK:IsCompact K:=isCompact_closedBall _ _
 let⟨δ,hδ,hl⟩:=lvlMin hK hf hs (half_pos he)
 let d (z:Pt):=max δ (weight ρ z)
 have hd (z:Pt):0<d z:=hδ.trans_le (leMaxL _ _)
 let g (z:Pt):=f z/d z
 let⟨p,hp⟩:=polyApprox (hf.div (continuous_const.max (contWt _))
  (fun z=>(hd z).ne')) hK
  (by positivity:0<ε/2/(ρ^2+1))
 refine⟨p,fun z=>?_⟩
 by_cases hz:z∈disk ρ
 ·have hk:z∈K:=by
   rw[Metric.mem_closedBall,dist_zero_right]
   exact(fitsDisk ρ z hz).le
  have hw:=weight_pos hz
  exact(abs_sub_le _ (weight ρ z*g z) _).trans ((add_le_add (by
   rcases le_total (ε/2) |f z| with hv|hv
   ·have hv':d z=weight ρ z:=max_eq_right (hl z hk hv)
    rw[show g z=f z/d z from rfl,hv',mul_div_cancel₀ _ hw.ne',sub_self,abs_zero]
    exact(half_pos he).le
   have hr:0<=weight ρ z/d z:=div_nonneg hw.le (hd z).le
   rw[show f z-weight ρ z*g z=(1-weight ρ z/d z)*f z by unfold g;ring,
    abs_mul,absOfNN (sub_nonneg.mpr ((div_le_one (hd z)).mpr (leMaxR _ _)))]
   exact(mul_le_of_le_one_left (absNN _) (by linarith)).trans hv) (by
   rw[wtd,←mul_sub,abs_mul,absOfPos hw]
   exact(mul_le_mul (by
    rw[weight,max_le_iff]
    constructor <;> nlinarith[sqNN z.1,sqNN z.2]) (hp _ hk) (absNN _) (by positivity)).trans_eq
    (mul_div_cancel₀ _ (by positivity)))).trans_eq (add_halves ε))
 rw[hs z hz,wtdOff _ hz,sub_self,abs_zero]
 exact he.le
end
section
variable{ι Lbl:Type*}{F:Filter ι}{I:ι->Fset Lbl}{R:ι->ℕ}
  {m g:Lbl->ℝ}{h:ι->Lbl->ℝ}{Q:ι->Lbl->RP}
  {Ω:Set Pt}{A:ℝ}{φ:Pt->ℝ}
def average(I:ι->Fset Lbl) (R:ι->ℕ) (g m:Lbl->ℝ)
  (h:ι->Lbl->ℝ) (Q:ι->Lbl->RP) (i:ι) (f:Pt->ℝ):ℝ:=
 (∑ l∈I i,g l*viaQ f (m l) (h i l) (Q i l))/(R i:ℝ)
def Control(C:ℝ)(I:Fset Lbl)(R:ℕ)(g m:Lbl->ℝ)
  (Q:Lbl->RP):Prop:=0<R∧(I.card:ℝ)<=C*R ∧
 ∀l∈I,|m l|<=C∧|g l|<=C∧Bdd C (Q l)
def Controlled(F:Filter ι)(M:ℝ)(T:ι->(Pt->ℝ)->ℝ):Prop:=∃L:ℝ,0<=L∧∀ᶠ i in F,∀f u:Pt->ℝ,Cts f ->Cts u ->
  Off f M ->Off u M->∀e:ℝ,0<=e->(∀z,|f z-u z|<=e) ->
   |T i f-T i u|<=L*e
def Weak(F:Filter ι)(Ω:Set Pt)(A:ℝ)(T:ι->(Pt->ℝ)->ℝ):Prop:=∀f:Pt->ℝ,Cts f->(∀z∉Ω,f z=0) ->
  LimF (fun i=>T i f) F (𝓝 (A*∫ z,f z))
lemma avgControlled(hM:0<=M) (hc:0<=C)
  (hi:∀ᶠ i in F,Control C (I i) (R i) g m (Q i)) (h:ι->Lbl->ℝ):
  Controlled F M (average I R g m h Q):=by
 obtain⟨B,hB,hb⟩:∃B:ℝ,0<B∧∀q:RP,Bdd C q->∀x,|x|<=M->|q.eval x|<=B:=by
  obtain⟨B,hB⟩:=(isCompact_univ (X:=Coeffs C) |>.prod
   (isCompact_closedBall (0:ℝ) M)).exists_bound_of_continuousOn
    (contPolyval C).continuousOn
  refine⟨max 1 B,zero_lt_one.trans_le (leMaxL _ _),fun q hq x hx=>?_⟩
  rw[←hq.eval,←Real.norm_eq_abs]
  exact(hB (hq.pack,x) ⟨Set.mem_univ _,by rwa[Metric.mem_closedBall,dist_zero_right,
   Real.norm_eq_abs]⟩).trans (leMaxR _ _)
 refine⟨C^2*B*(2*M),by positivity,?_⟩
 filter_upwards[hi] with i hi'
 obtain⟨hr,hn,hu⟩:=hi'
 intro f u hf hu' hs ht e he hem
 unfold average
 apply le_trans (avgErr hr hc hn (show 0<=e*B*(2*M) by positivity)
  (fun l hl=>(hu l hl).2.1) ?_) (le_of_eq (by ring))
 intro l hl
 have hc':Cts (fun x=>(x,m l*x+h i l)):=by fun_prop
 have hq:=(Q i l).continuous
 apply integralDifference hM ((hf.comp hc').mul hq) ((hu'.comp hc').mul hq)
 ·intro x hx
  dsimp
  rw[offGr hs _ _ hx,zero_mul]
 ·intro x hx
  dsimp
  rw[offGr ht _ _ hx,zero_mul]
 intro x
 dsimp
 rw[←sub_mul,abs_mul]
 rcases le_total |x| M with hx|hx
 ·exact mul_le_mul (hem _) (hb _ (hu _ hl).2.2 _ hx) (absNN _) he
 rw[offGr hs _ _ hx,offGr ht _ _ hx,sub_self,abs_zero,zero_mul]
 positivity
lemma weakOfWtd{T:ι->(Pt->ℝ)->ℝ} (ht:Controlled F (|ρ|+1) T)
  (hw:∀p:Poly,LimF (fun i=>T i (wtd ρ p)) F (𝓝 0)):
  Weak F (disk ρ) 0 T:=by
 let⟨L,_,hl⟩:=ht
 intro f hf hs
 rw[zero_mul]
 refine toZero (L+1) fun e he=>?_
 let⟨p,hp⟩:=wtdApprox hf hs he
 filter_upwards[hl,Metric.tendsto_nhds.mp (hw p) e he] with i hi hi'
 rw[Real.dist_eq,sub_zero] at hi'
 have hb:=abs_sub_le (T i f) (T i (wtd ρ p)) 0
 rw[sub_zero,sub_zero] at hb
 exact hb.trans ((add_le_add (hi f _ hf (contWtd _ _) ((fitsDisk ρ).off hs)
  ((fitsDisk ρ).off (fun _ hz=>wtdOff p hz)) e he.le hp) hi'.le).trans_eq (by ring))
lemma Weak.uniform{T:ι ->(Pt ->ℝ) ->ℝ} (hw:Weak F Ω A T)
  (ht:Controlled F M T) (hM:Fits Ω M)
  {P:Type*} [MetricSpace P] [CompactSpace P] (f:P ->Pt ->ℝ)
  (hf:Cts (Function.uncurry f)) (hs:∀p z,z ∉ Ω ->f p z = 0)
  (hε:0 < ε):
  ∀ᶠ i in F,∀p,|T i (f p) - A * (∫ z,f p z)| <= ε:=by
 have⟨L,hL,hl⟩:=ht
 let V:=volume.real (Metric.closedBall (0:Pt) M)
 have hv:0 <= V:=by unfold V;positivity
 let e:=ε / (L+1+|A| * V)
 have he:0 < e:=by unfold e;positivity
 have hc (p:P):Cts (f p):=hf.comp (continuous_const.prodMk continuous_id)
 have ho (p:P):Off (f p) M:=hM.off (hs p)
 have hi (p:P):Integrable (f p):=(hc p).integrable_of_hasCompactSupport (ho p).compact
 have⟨η,hη,hη'⟩:=Metric.uniformContinuous_iff.mp (uniformFam hf ho) e he
 have⟨S,_,hS,hp⟩:=isCompact_univ (X:=P) |>.finite_cover_balls hη
 have hw':∀ᶠ i in F,∀p ∈ S,|T i (f p) - A * (∫ z,f p z)| <= e:=by
  refine(eventually_all_finite hS).mpr fun p _ => ?_
  filter_upwards[Metric.tendsto_nhds.mp (hw (f p) (hc p) (hs p)) e he] with i hi'
  rw[Real.dist_eq] at hi'
  exact hi'.le
 filter_upwards[hl,hw'] with i hu hu'
 intro p
 have⟨q,hq⟩:=Set.mem_iUnion.mp (hp (Set.mem_univ p))
 have⟨hq',hd⟩:=Set.mem_iUnion.mp hq
 have hb (z:Pt):|f p z - f q z| <= e:=by
  rw[←Real.dist_eq]
  exact(hη' (a:=(p,z)) (b:=(q,z)) (by
   rw[Prod.dist_eq,dist_self]
   exact max_lt hd hη)).le
 have he₁:=hu _ _ (hc p) (hc q) (ho p) (ho q) _ he.le hb
 have he₂:=hu' q hq'
 have he₃:|A * (∫ z,f q z) - A * (∫ z,f p z)| <= |A| * (e * V):=by
  rw[absSubC,←mul_sub,abs_mul]
  exact mulLeL (integralErr (hi p) (hi q) (ho p) (ho q) hb)
   (absNN _)
 apply(abs_sub_le _ (T i (f q)) _).trans
 apply(add_le_add he₁ ((abs_sub_le _ _ _).trans (add_le_add he₂ he₃))).trans
 have he':(L+1+|A| * V) * e = ε:=mul_div_cancel₀ _ (by positivity)
 linarith only[he']
end
end RC.FR.Transverse
namespace RC.FR.First
open Moment Transverse
open Arrays (U)
variable{Lbl σ:Type*}{G:Subalgebra ℝ (Lbl->ℝ)}
  {Λ:(Lbl->ℝ)->ℝ}{v:Lbl->σ->ℝ}
variable{w:ℕ->Fset Lbl}{m:Lbl->ℝ}{h:ℕ->Lbl->ℝ}
  {Q:ℕ->Lbl->RP}{ρ:ℝ}{d:ℕ}
lemma exLim{C:ℝ} (hc:0<=C) (h:ℕ->Lbl->ℝ) (ρ:ℝ)
  {g:Lbl->ℝ} (hi:∀ᶠ n in U,((w n).card:ℝ)<=C*n ∧
   ∀l∈w n,|m l|<=C∧|g l|<=C∧Bdd C (Q n l)) (p:Poly):
  ∃t,LimF (L w m h Q ρ g p) U (𝓝 t):=by
 obtain⟨B,hB,hb⟩:=(avgControlled (R:=id) (by positivity:0<=|ρ|+1) hc (by
  filter_upwards[hi,(evGt 0).filter_mono Arrays.ULe] with n hn hn'
  exact⟨hn',hn⟩) h)
 have ho:Sweep.Off (wtd ρ p) (|ρ|+1):=(fitsDisk _).off (fun _ hz=>wtdOff p hz)
 have he:=contWtd ρ p
 obtain⟨M,hM,hm⟩:=ho.bd he
 refine⟨_,Arrays.limBdd (M:=B*M) ?_⟩
 filter_upwards[hb] with n hn
 have hz:Sweep.Off (fun _:Pt=>(0:ℝ)) (|ρ|+1):=fun _ _=>rfl
 have hy:∀a b q,viaQ (fun _=>0) a b q=0:=by simp[viaQ]
 simpa only[L,Transverse.average,id_eq,hy,mul_zero,sum_const_zero,zero_div,sub_zero] using (hn _ _ he continuous_const ho hz M hM.le (fun z=>by simpa using hm z))
end RC.FR.First
end

end

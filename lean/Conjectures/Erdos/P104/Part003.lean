import Mathlib
import Conjectures.Erdos.P104.Part002

/-
Part of the port of ThVerg/open-math-agents pull request 269990 (commit c19bd9660dc4312f930cf59a0560577b1fa053fa,
Apache License, Version 2.0), modified: comments removed and split into parts. See Conjectures.Erdos.P104.
-/


noncomputable section

section
open Polynomial IntermediateField
section
open scoped Classical Polynomial.Bivariate
namespace RC.Curve
variable{K L:Type*}[Field K][Field L][Algebra K L]
lemma derivPower(f:L[X])(k:ℕ)(t:L):eval t f*eval t (derivative (f^k)) =
   (k:L)*eval t f^k*eval t (derivative f):=by cases k with
 | zero=>simp
 | succ k =>
  rw[derivative_pow,eval_mul,eval_mul,eval_C,eval_pow,Nat.add_sub_cancel,pow_succ]
  ring
lemma wtDeriv{t v w:L} (ht:t*(w-v)=1) {n i:ℕ} (hi:i<=n):
  t^2*w*eval t (derivative (weight v n i)) =
   t^n*w^i*((n:L)*(t*w)-(i:L)):=by
 let f:=C v*X+1
 have he:eval t f=t*w:=by
  rw[show f=_ from rfl,eval_add,eval_mul,eval_C,eval_X,eval_one]
  linear_combination -ht
 have hf:eval t (derivative f)=v:=by simp[f]
 have h₁:=derivPower f i t
 rw[he,hf] at h₁
 have h₂:=derivPower (X:L[X]) (n-i) t
 rw[eval_X,derivative_X,eval_one,mul_one,Nat.cast_sub hi] at h₂
 have h₃:(t*w)^i*t^(n-i)=t^n*w^i:=by
  rw[mul_pow,mul_right_comm,←pow_add,Nat.add_sub_of_le hi]
 change t^2*w*eval t (derivative (f^i*X^(n-i)))=_
 rw[derivative_mul,eval_add,eval_mul,eval_mul,eval_pow,eval_pow,eval_X,he,←h₃]
 linear_combination (t*t^(n-i))*h₁+((t*w)*(t*w)^i)*h₂ -
  ((i:L)*(t*w)^i*t^(n-i))*ht
lemma taylorDeriv(f:K[X]) (u t:L):
  eval t (derivative (taylor u (f.map (algebraMap K L)))) =
   aeval (t+u) (derivative f):=by
 rw[taylor_apply,derivative_comp,derivative_add,derivative_X,derivative_C,
  (add_zero),one_mul,eval_comp,eval_add,eval_X,eval_C,derivative_map,eval_map_algebraMap]
def gradX(p:K[X][Y])(x w:L):L:=∑ i∈Finset.range (p.natDegree+1),aeval x (derivative (p.coeff i))*w^i
lemma gradW(p:K[X][Y])(x w:L):
  w*aevalAeval x w (derivative p) =
   ∑ i∈Finset.range (p.natDegree+1),(i:L)*(aeval x (p.coeff i)*w^i):=by
 conv_lhs=>rw[p.as_sum_range_C_mul_X_pow]
 rw[map_sum,map_sum,Finset.mul_sum]
 refine sumExt rfl fun i _=>?_
 rw[derivative_C_mul_X_pow,map_mul,aevalAeval_C,map_mul,map_natCast,map_pow,aevalAeval_Y]
 cases i with
 | zero=>simp
 | succ i =>
  rw[Nat.add_sub_cancel,pow_succ]
  ring
lemma cutDeriv(p:K[X][Y]) (u:L) {t v w:L} (ht:t*(w-v)=1):
  t^2*w*eval t (derivative (cut p u v))=t^p.natDegree *
   (t^2*w*gradX p (t+u) w +
    (p.natDegree:L)*(t*w)*aevalAeval (t+u) w p -
    w*aevalAeval (t+u) w (derivative p)):=by
 rw[cut,map_sum,eval_finsetSum,gradX,evalExpansion p,gradW]
 simp only[Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
 refine sumExt rfl fun i hi=>?_
 have hi':=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
 rw[derivative_mul,eval_add,eval_mul,eval_mul,wtEval ht hi',taylorDeriv,
  taylor_eval,eval_map_algebraMap]
 linear_combination aeval (t+u) (p.coeff i)*wtDeriv ht hi'
lemma aevalMemPair (x w : L) (p : K[X]) :
    aeval x p ∈ K⟮x,w⟯ := by
  let E := K⟮x,w⟯
  let a : E := ⟨x,mem_adjoin_pair_left K x w⟩
  have he : aeval x p = (aeval a p : E).val := aeval_algHom_apply E.val a p
  rw [he]
  exact (aeval a p).property
lemma aevalAevalMemPair (x w : L) (p : K[X][Y]) :
    aevalAeval x w p ∈ K⟮x,w⟯ := by
  rw [evalExpansion]
  exact sum_mem fun _ _ => mul_mem (aevalMemPair _ _ _) (pow_mem (mem_adjoin_pair_right K x w) _)
lemma gradXMemPair (x w : L) (p : K[X][Y]) :
    gradX p x w ∈ K⟮x,w⟯ :=
  sum_mem fun _ _ => mul_mem (aevalMemPair _ _ _) (pow_mem (mem_adjoin_pair_right K x w) _)
lemma Equation.gradWNeZero[CharZero K] {p:K[X][Y]} {x w:L} (h:Equation x w p):
  aevalAeval x w (derivative p)≠0:=by
 have hd:p.natDegree≠0:=by
  rw[h.degree]
  exact(minpoly.natDegree_pos h.aw.isIntegral).ne'
 intro hz
 exact(natDegree_derivative_lt hd).not_ge
  (natDegree_le_of_dvd (h.divides _ hz) (derivative_ne_zero.mpr hd))
lemma Equation.simple [CharZero K] {p : K[X][Y]} {x w u v : L} (h : Equation x w p)
    (hu : Transcendental K⟮x,w⟯ u) (hw : w ≠ 0) (hit : (x-u)*(w-v) = 1) :
    eval (x-u) (derivative (cut p u v)) ≠ 0 := by
  intro hz
  have ht := cutDeriv p u hit
  rw [hz,mul_zero,sub_add_cancel,h.vanishes,mul_zero,add_zero] at ht
  have hn : x-u ≠ 0 := left_ne_zero_of_mul_eq_one hit
  have he := sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero _ hn))
  rw [mul_comm _ w,mul_assoc] at he
  have hh := mul_left_cancel₀ hw he
  have hx : gradX p x w ≠ 0 := by
    intro h0
    exact h.gradWNeZero (hh.symm.trans (mul_eq_zero_of_right _ h0))
  have hm : (x-u)^2 ∈ K⟮x,w⟯ := by
    rw [(eq_div_iff hx).mpr hh]
    exact div_mem (aevalAevalMemPair x w (derivative p)) (gradXMemPair x w p)
  have hb : IsAlgebraic K⟮x,w⟯ x :=
    isAlgebraic_algebraMap (A := L) (⟨_,mem_adjoin_pair_left K x w⟩ : K⟮x,w⟯)
  exact hu (by simpa only [sub_sub_cancel] using hb.sub (IsAlgebraic.of_pow (n := 2) (by decide)
      (isAlgebraic_algebraMap (A := L) (⟨_,hm⟩ : K⟮x,w⟯))))
end RC.Curve
end
open scoped Classical Polynomial.Bivariate IntermediateField.algebraAdjoinAdjoin
namespace RC.Curve
section Independence
variable{K L:Type*}[Field K][Field L][Algebra K L]{x w a b u v:L}
lemma sclFresh (h : Transcendental K⟮x⟯ u) : Transcendental K u :=
  h.restrictScalars (algebraMap K K⟮x⟯).injective
lemma pairFresh (h : Transcendental K⟮x,w⟯ u) : Transcendental K⟮x⟯ u := by
  rw [← adjoin_simple_adjoin_simple] at h
  change Transcendental K⟮x⟯⟮w⟯ u at h
  exact h.restrictScalars (algebraMap K⟮x⟯ K⟮x⟯⟮w⟯).injective
lemma pairExtend (h : Transcendental K⟮x⟯ u) (hw : IsAlgebraic K⟮x⟯ w) :
    Transcendental K⟮x,w⟯ u := by
  rw [← adjoin_simple_adjoin_simple]
  change Transcendental K⟮x⟯⟮w⟯ u
  have : Algebra.IsAlgebraic K⟮x⟯ K⟮x⟯⟮w⟯ := isAlgebraic_adjoin_simple hw.isIntegral
  exact h.extendScalars _
lemma independentSwap (hx : Transcendental K x) (hu : Transcendental K⟮x⟯ u) :
    Transcendental K⟮u⟯ x := by
  intro ha
  have hu' := IsAlgebraic.adjoin_singleton (sclFresh hu) hx (ha.restrictScalars (Algebra.adjoin K ({u} : Set L)))
  exact hu (hu'.extendScalars (FaithfulSMul.algebraMap_injective _ _))
lemma Equation.ctrIndependent {p : K[X][Y]} (h : Equation x w p)
    (hu : Transcendental K⟮x,w⟯ u) (hit : (x-u)*(w-v) = 1) :
    Transcendental K⟮u⟯ v := by
  intro hv
  exact pairExtend (independentSwap h.tx (pairFresh hu)) hv (algebraicCt h.ne (sclFresh (pairFresh hu)) h.vanishes hit)
lemma sndOfHit(hit:(x-u)*(w-v)=1):v=w-(x-u)⁻¹:=by grind
lemma oneFresh (hv : Transcendental K⟮u⟯ v) (hit : (a-u)*(b-v) = 1) :
    Transcendental K a ∨ Transcendental K b := by
  by_contra! h
  let⟨ha,hb⟩ : IsAlgebraic K a ∧ IsAlgebraic K b :=
    ⟨not_not.mp h.1,not_not.mp h.2⟩
  have he := (algebraMap K K⟮u⟯).injective
  apply hv
  rw [sndOfHit hit]
  exact (hb.extendScalars he).sub (((ha.extendScalars he).sub (isAlgebraic_algebraMap (A := L) (AdjoinSimple.gen K u))).inv)
lemma ctFresh (hu : Transcendental K u) (hv : Transcendental K⟮u⟯ v)
    (hb : IsAlgebraic K⟮a⟯ b) (hit : (a-u)*(b-v) = 1) :
    Transcendental K⟮a,b⟯ u := by
  have ht : Transcendental K⟮u⟯ a := by
    intro hal
    have hl := pairExtend hv hal
    rw [show K⟮u,a⟯ = K⟮a,u⟯ by rw [Set.pair_comm]] at hl
    have hj : IsAlgebraic K⟮a,u⟯ b := by
      rw [← adjoin_simple_adjoin_simple]
      change IsAlgebraic K⟮a⟯⟮u⟯ b
      exact hb.extendScalars (algebraMap K⟮a⟯ K⟮a⟯⟮u⟯).injective
    have h₂ : IsAlgebraic K⟮a,u⟯ u :=
      isAlgebraic_algebraMap (A := L) (⟨u,mem_adjoin_pair_right K a u⟩ : K⟮a,u⟯)
    exact hl (by rw [sndOfHit hit]; exact hj.sub ((isAlgebraic_algebraMap (A := L) (⟨a,mem_adjoin_pair_left K a u⟩ : K⟮a,u⟯)).sub h₂).inv)
  exact pairExtend (independentSwap hu ht) hb
end Independence
variable{L:Type*}[Field L]{K:Subfield L}{τ f:L ≃+* L}
 {x w a b u v:L}
lemma symmFixes(hf:∀z∈K,f z=z):∀z∈K,f.symm z=z:=fun z hz=>f.injective ((f.apply_symm_apply z).trans (hf z hz).symm)
lemma transConj(hτ:Function.Involutive τ)(hK:∀z∈K,τ z∈K)
  (hx:Transcendental K x):Transcendental K (τ x):=by
 intro ha
 let e:=conjugateBas hτ hK
 have hh:=IsAlgebraic.ringHom_of_comp_eq e τ ha e.injective rfl
 exact hx (by rwa[hτ] at hh)
lemma algFix (hf : ∀ z ∈ K, f z = z) (hw : IsAlgebraic K⟮x⟯ w) :
    IsAlgebraic K⟮f x⟯ (f w) := by
  let F : L →ₐ[K] L := { f.toRingHom with commutes' := fun a => hf _ a.property }
  let g : K⟮x⟯ →+* K⟮f x⟯ :=
    (f.toRingHom.comp K⟮x⟯.val.toRingHom).codRestrict K⟮f x⟯ (by
      rintro ⟨z,hz⟩
      change f z ∈ K⟮f x⟯
      obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff K z).mp hz
      apply (mem_adjoin_simple_iff K _).mpr
      refine ⟨p,q,?_⟩
      rw [map_div₀]
      exact congrArg₂ (fun y z : L => y / z)
        (aeval_algHom_apply F x p).symm (aeval_algHom_apply F x q).symm)
  exact IsAlgebraic.ringHom_of_comp_eq g f hw g.injective rfl
variable[IsAlgClosed L][Uncountable L][Countable K]
lemma Equation.moveCt {p : K[X][Y]} (h : Equation x w p)
    (hu : Transcendental K⟮x,w⟯ u) (hit : (x-u)*(w-v) = 1) (hit' : (a-u)*(b-v) = 1)
    (hf : ∀ z ∈ K, f z = z) (hfx : f x = a) (hfw : f w = b) :
    ∃ g : L ≃+* L, (∀ z ∈ K, g z = z) ∧ g u = u ∧ g v = v ∧ g x = a ∧ g w = b := by
  subst a b
  have hw := algFix hf h.aw
  have hs : Transcendental K⟮f x⟯ (f u) := by
    intro ha
    have hh := algFix (symmFixes hf) ha
    rw [f.symm_apply_apply,f.symm_apply_apply] at hh
    exact pairFresh hu hh
  have hu' := ctFresh (sclFresh (pairFresh hu)) (h.ctrIndependent hu hit) hw hit'
  let E := K⟮f x,f w⟯
  obtain ⟨j,hj,hju⟩ := moveOfTrans E.toSubfield (pairExtend hs hw) hu'
  have hjx := hj _ (mem_adjoin_pair_left K (f x) (f w))
  have hjw := hj _ (mem_adjoin_pair_right K (f x) (f w))
  refine ⟨f.trans j,?_,hju,?_,hjx,hjw⟩
  · intro z hz
    rw [RingEquiv.trans_apply,hf z hz]
    exact hj z (E.algebraMap_mem ⟨z,hz⟩)
  · change j (f v) = v
    conv_lhs => rw [sndOfHit hit]
    rw [map_sub,map_inv₀,map_sub,map_sub,map_inv₀,map_sub,hjx,hjw,hju]
    exact (sndOfHit hit').symm
lemma moveCt (K : Subfield L) [Countable K] {x w a b u v : L}
    (hx : Transcendental K x) (hw : IsAlgebraic K⟮x⟯ w)
    (hu : Transcendental K⟮x,w⟯ u) (hit : (x-u)*(w-v) = 1) (hit' : (a-u)*(b-v) = 1)
    (f : L ≃+* L) (hf : ∀ z ∈ K, f z = z) (hfx : f x = a) (hfw : f w = b) :
    ∃ g : L ≃+* L, (∀ z ∈ K, g z = z) ∧ g u = u ∧ g v = v ∧ g x = a ∧ g w = b := by
  obtain ⟨p,hp⟩ := equationEx hx hw
  exact hp.moveCt hu hit hit' hf hfx hfw
variable{p:K[X][Y]}
lemma Equation.moveZero (h : Equation x w p)
    (ha : Transcendental K a) (hab : aevalAeval a b p = 0) :
    ∃ f : L ≃+* L, (∀ z ∈ K, f z = z) ∧ f x = a ∧ f w = b := by
  let⟨j,hj,hjx⟩ := moveOfTrans K h.tx ha
  have he : aevalAeval x (j.symm b) p = 0 := by
    apply j.injective
    rw [← aevalFix j hj,hjx,j.apply_symm_apply,hab,map_zero]
  let E := K⟮x⟯
  let⟨k,hk,hkw⟩ := moveOfMinpoly E.toSubfield (h.roots _ he)
  refine ⟨k.trans j,?_,?_,?_⟩
  · intro z hz
    rw [RingEquiv.trans_apply,hk z (E.algebraMap_mem ⟨z,hz⟩),hj z hz]
  · rw [RingEquiv.trans_apply,hk x (mem_adjoin_simple_self K x),hjx]
  · rw [RingEquiv.trans_apply,hkw,j.apply_symm_apply]
section
variable(h : Equation x (τ x) p)(hτ : Function.Involutive τ)(hK : ∀ z ∈ K, τ z ∈ K)(hu : Transcendental K⟮x,τ x⟯ u)(hit : (x-u)*(τ x-v) = 1)
include h hτ hK hu hit
lemma Equation.moveOnCircle
    (hab : aevalAeval a b p = 0) (hit' : (a-u)*(b-v) = 1) :
    ∃ g : L ≃+* L, (∀ z ∈ K, g z = z) ∧ g u = u ∧ g v = v ∧ g x = a ∧ g (τ x) = b := by
  obtain ⟨f,hf,hfx,hfw⟩ := (show ∃f:L ≃+* L,(∀z∈K,f z=z)∧f x=a∧f (τ x)=b from by
   rcases (oneFresh (h.ctrIndependent hu hit) hit') with ha | hb
   ·exact h.moveZero ha hab
   obtain⟨f,hf,hfx,hfw⟩:=h.moveZero (transConj hτ hK hb) (h.conjugateCt hτ hK hab)
   refine⟨(τ.trans f).trans τ,?_,?_,?_⟩
   ·intro z hz
    rw[RingEquiv.trans_apply,RingEquiv.trans_apply,hf _ (hK z hz),hτ]
   ·rw[RingEquiv.trans_apply,RingEquiv.trans_apply,hfw,hτ]
   ·rw[RingEquiv.trans_apply,RingEquiv.trans_apply,hτ,hfx,hτ])
  exact h.moveCt hu hit hit' hf hfx hfw
lemma Equation.moveRoot
    {t : L} (ht : eval t (cut p u v) = 0) :
    ∃ g : L ≃+* L, (∀ z ∈ K, g z = z) ∧ g u = u ∧ g v = v ∧ g x = t+u := by
  have ht0 : t ≠ 0 := by
    intro he
    rw [he] at ht
    exact cutNonzero h.ne (sclFresh (pairFresh hu)) v ht
  let b := t⁻¹ + v
  have hit' : t * (b-v) = 1 := by rw [show b = t⁻¹ + v from rfl,add_sub_cancel_right,
    mul_inv_cancel₀ ht0]
  rw [cutEval p u hit'] at ht
  let⟨g,hg,hgu,hgv,hgx,_⟩ := h.moveOnCircle hτ hK hu hit ((mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ ht0))
    (by rw [add_sub_cancel_right]; exact hit')
  exact ⟨g,hg,hgu,hgv,hgx⟩
end
omit [IsAlgClosed L] [Uncountable L] [Countable K] in
lemma mapFixCut(p:K[X][Y]) (hf:∀z∈K,f z=z) (hu:f u=u) (hv:f v=v):
  (cut p u v).map f.toRingHom=cut p u v:=by
 have he:(cut p u v).map f.toRingHom=cut p (f u) (f v):=mapCut ({f.toRingHom with commutes':=fun a=>hf _ a.property}) p u v
 rwa[hu,hv] at he
omit [IsAlgClosed L][Uncountable L][Countable K] in
lemma rootImg{q:L[X]}{t:L}(h:q.map f.toRingHom=q):
  eval (f t) q=f (eval t q):=by
 have he:=eval_map_apply (p:=q) f.toRingHom t
 rwa[h] at he
lemma Equation.nodupCut [CharZero L] (h : Equation x (τ x) p)
    (hτ : Function.Involutive τ) (hK : ∀ z ∈ K, τ z ∈ K)
    (hu : Transcendental K⟮x,τ x⟯ u) (hit : (x-u)*(τ x-v) = 1) :
    (cut p u v).roots.Nodup := by
  apply Multiset.nodup_iff_count_le_one.mpr
  intro t
  rw [count_roots]
  by_cases ht : (cut p u v).IsRoot t
  · let⟨g,hg,hgu,hgv,hgx⟩ := h.moveRoot hτ hK hu hit ht
    have he := rootImg (t := x-u) (by
      rw [← derivative_map,mapFixCut p hg hgu hgv])
    rw [map_sub,hgx,hgu,add_sub_cancel_right] at he
    have hx : x ≠ 0 := by
      intro hz
      exact h.tx (by rw [hz]; simpa using isAlgebraic_algebraMap (A := L) (0 : K))
    have hw : τ x ≠ 0 := (map_ne_zero_iff τ τ.injective).mpr hx
    have hn : ¬ (derivative (cut p u v)).IsRoot t := by
      rw [IsRoot.def,he]
      exact (map_ne_zero_iff g g.injective).mpr (h.simple hu hw hit)
    have hm := rootMultiplicity_sub_one_le_derivative_rootMultiplicity (cut p u v) t
    rw [rootMultiplicity_eq_zero hn] at hm
    omega
  · rw [rootMultiplicity_eq_zero ht]
    exact Nat.zero_le _
lemma ctOrbit [CharZero L] (K : Subfield L) [Countable K]
    (τ : L ≃+* L) (hτ : Function.Involutive τ) (hK : ∀ z ∈ K, τ z ∈ K)
    {x u v : L} (hx : Transcendental K x) (hw : IsAlgebraic K⟮x⟯ (τ x))
    (hu : Transcendental K⟮x,τ x⟯ u) (hit : (x-u)*(τ x-v) = 1) :
    IsAlgebraic K⟮u,v⟯ x ∧ ∃ s : Fset L,
      s.card = 2 * (minpoly K⟮x⟯ (τ x)).natDegree ∧
      ∀ a, a ∈ s ↔ ∃ g : L ≃+* L, (∀ z ∈ K, g z = z) ∧ g u = u ∧ g v = v ∧ g x = a := by
  let⟨p,h⟩ := equationEx hx hw
  have hu' := sclFresh (pairFresh hu)
  have hv := sclFresh (h.ctrIndependent hu hit)
  have hn : cut p u v ≠ 0 := by
    intro hz
    exact cutNonzero h.ne hu' v (by rw [hz,eval_zero])
  refine ⟨algebraicCt h.ne hu' h.vanishes hit,(cut p u v).roots.toFinset.map ((Equiv.addRight u).toEmbedding),?_,?_⟩
  · rw [Finset.card_map,Multiset.toFinset_card_of_nodup (h.nodupCut hτ hK hu hit),
      ← (IsAlgClosed.splits (cut p u v)).natDegree_eq_card_roots,
      cutDeg h.ne u hv,h.swapDeg hτ hK,h.degree,two_mul]
  · intro a
    rw [Finset.mem_map]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact h.moveRoot hτ hK hu hit ((mem_roots hn).mp (Multiset.mem_toFinset.mp ht))
    · rintro ⟨g,hg,hgu,hgv,rfl⟩
      refine ⟨g (x-u),Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ?_),?_⟩
      · rw [IsRoot.def,rootImg (mapFixCut p hg hgu hgv),cutEval p u hit,
          sub_add_cancel,h.vanishes,mul_zero,map_zero]
      · change g (x-u) + u = g x
        rw [map_sub,hgu,sub_add_cancel]
end RC.Curve
end

section
open Finset
open scoped Classical
namespace RC
variable{L:Type*}[Field L][CharZero L]
section
variable{S:Fset L}{τ:L ≃+* L}{u:L}
 {A B C P Q:Ct S τ u}{f g:L ≃+* L}{s:Fset L}
structure RootList(A:Ct S τ u)(s:Fset L):Prop where
 size:s.card=2*A.degree
 mem:∀a,a∈s↔∃g:L ≃+* L,FixCtr S τ u g∧g A.x=a
lemma RootList.root(hs:RootList A s):A.x∈s:=(hs.mem _).mpr ⟨RingEquiv.refl _,⟨fun _ _=>rfl,rfl,rfl⟩,rfl⟩
lemma RootList.image(hs:RootList A s)(hf:FixCtr S τ u f)
  {x:L}(hx:x∈s):f x∈s:=by
 obtain⟨g,hg,rfl⟩:=(hs.mem x).mp hx
 exact(hs.mem _).mpr ⟨g.trans f,hg.trans hf,rfl⟩
variable[IsAlgClosed L][Uncountable L]
lemma Trio.roots(h:Trio A B C)(ht:Function.Involutive τ)
  (ha:A.isCurve)(hb:B.isCurve):∃s,RootList A s:=by
 obtain⟨_,s,hs,hm⟩:=Curve.ctOrbit (fieldOf S) τ ht
  (fun _ hx=>(by
   let E:=fieldOf S
   let R:=Algebra.adjoin ℚ (S:Set L)
   let g:R →+* E:=(τ.toRingHom.comp R.val.toRingHom).codRestrict E (by
    rintro⟨y,hh⟩
    change τ y∈E
    induction hh using Algebra.adjoin_induction with
    | mem a ha=>exact inFldOf (h.stable a ha)
    | algebraMap r=>rw[eq_ratCast,map_ratCast];exact SubfieldClass.ratCast_mem E r
    | add _ _ _ _ ha hb=>rw[map_add];exact E.add_mem ha hb
    | mul _ _ _ _ ha hb=>rw[map_mul];exact E.mul_mem ha hb)
   apply memFldOf.mpr
   rw[←ClosedIff]
   exact IsAlgebraic.ringHom_of_comp_eq g τ (memFldOf.mp hx)
    (fun a b e=>Subtype.ext (τ.injective (congrArg (fun z:E=>(z:L)) e))) rfl)) A.trans (Ct.fiberHasDeg ha)
  (h.overCt hb) A.hit
 refine⟨s,hs,fun x=>?_⟩
 rw[hm]
 exact⟨fun ⟨g,hg,hu,hv,he⟩=>⟨g,⟨hg,hu,hv⟩,he⟩,
  fun ⟨g,hg,he⟩=>⟨g,hg.fix,hg.first,hg.second,he⟩⟩
lemma Trio.inList(h:Trio A B C) (ha:A.isCurve) (hb:B.isCurve)
  (hs:RootList A s) (he:A.fiber=P.fiber):P.x∈s:=by
 have hw:τ P.x∈A.fiber P.x:=by rw[he];exact P.selfFiber
 let⟨f,hf,hx,hw⟩:=hw
 let⟨g,hg,hu,hv,he,_⟩:=Curve.moveCt (fieldOf S) A.trans
  (Ct.fiberHasDeg ha) (h.overCt hb) A.hit P.hit f hf hx hw
 exact(hs.mem _).mpr ⟨g,⟨hg,hu,hv⟩,he⟩
lemma Trio.moveLast(h:Trio A B C) (ht:Function.Involutive τ) (ha:A.isCurve):
  ∃f,FixCtr S τ u f∧f C.x≠C.x ∧
   (f C.x+C.x≠u+u∨Anc (ct S τ u) C.x):=by
 by_cases hc:Anc (ct S τ u) C.x
 ·have hc':=h.curveIfAlgebraic ha hc
  let⟨s,hs⟩:=h.flip.swap.roots ht hc' ha
  have hc₁:=Ct.posDeg hc'
  have hc₂:=hs.size
  let⟨a,ha,b,hb,hab⟩:=one_lt_card.mp (show 1<s.card by omega)
  have he:∃y∈s,y≠C.x:=by
   by_cases h:a=C.x
   ·exact⟨b,hb,hab.symm.trans_eq h⟩
   ·exact⟨a,ha,h⟩
  let⟨y,hy,hy'⟩:=he
  let⟨g,hg,hx⟩:=(hs.mem _).mp hy
  exact⟨g,hg,hx.trans_ne hy',Or.inr hc⟩
 let⟨y,hy⟩:=freshElement (insert C.x (ct S τ u))
 let⟨f,hf,hx⟩:=moveOfTrans (fieldOf (ct S τ u)) (x:=C.x) (y:=y)
  (fun he=>hc ((ClosedIff _ _).mp he)) (fun he=>(fun he=>hy (he.mono (subset_insert _ _))) ((ClosedIff _ _).mp he))
 have hg:Fixes (ct S τ u) f:=hf
 refine⟨f,⟨hg.sub (ctBas _ _ _),hg.on _ (mem_insert_self _ _),
  hg.on _ (mem_insert_of_mem (mem_insert_self _ _))⟩,?_,Or.inl ?_⟩
 ·rw[hx]
  intro he
  exact hy (he.symm ▸ ancOfMem (mem_insert_self _ _))
 ·rw[hx]
  intro he
  have hu:Anc (insert C.x (ct S τ u)) u:=
   ancOfMem (mem_insert_of_mem (mem_insert_self _ _))
  apply hy
  rw[eq_sub_of_add_eq he]
  exact IsAlgebraic.sub (IsAlgebraic.add hu hu) (ancOfMem (mem_insert_self _ _))
def Other(C A:Ct S τ u):=∃w∈C.fiber A.x,τ A.x≠w
lemma otherOfDifferent(he:A.fiber≠C.fiber):Other C A:=by
 obtain⟨w,hw⟩:=C.fiberNe A.fresh
 exact⟨w,hw,fun h=>he (Ct.fiberSame A.selfFiber (h.symm ▸ hw))⟩
omit [IsAlgClosed L][Uncountable L] in
lemma otherOfMany(he:A.fiber=C.fiber)
  (hn:2<=(A.fiber A.x).ncard):Other C A:=by
 unfold Other
 rw[←he]
 by_contra! h
 simp[(Set.eq_singleton_iff_unique_mem.mpr ⟨A.selfFiber,fun _ hy=>(h _ hy).symm⟩)] at hn
lemma Trio.spdOfMatch(h:Trio A B C) {R:Ct S τ u}
  (h':Trio P R C) (hf:FixCtr S τ u f) (hp:f A.x=P.x) (hc:Other C P):
  f A.spd=P.spd:=
 h.sameSpd h' hf.fix (g:=RingEquiv.refl _) (fun _ _=>rfl)
  hp (hf.sndImg hp) hc
end
section
variable{S:Fset L}{τ:L ≃+* L}{u:L}
 {A B C P Q R:Ct S τ u}{f:L ≃+* L}{s:Fset L}
variable[IsAlgClosed L][Uncountable L]
section
variable(h:Trio A B C)(ht:Function.Involutive τ)(he:A.fiber=B.fiber)
include h ht he
lemma Trio.twoImpossible(hd:A.fiber≠C.fiber):False:=by
 obtain⟨ha,_,h₁⟩:=h.smallCurve he
 have hb:=(h.swap.smallCurve he.symm).1
 obtain⟨s,hs⟩:=h.roots ht ha hb
 obtain rfl:=(show s={A.x,B.x} from by
  refine(eq_of_subset_of_card_le ?_ ?_).symm
  ·exact insert_subset hs.root (singleton_subset_iff.mpr (h.inList ha hb hs he))
  ·rw[hs.size,(h₁ hd),card_insert_of_notMem (by simpa using h.ab.ne:A.x∉({B.x}:Fset L)),
    card_singleton])
 obtain⟨f,hf,hx,hm⟩:=h.moveLast ht ha
 have hf₁:=hs.image hf hs.root
 have hf₂:=hs.image hf (mem_insert_of_mem (mem_singleton_self B.x))
 have ho:Other C A:=otherOfDifferent hd
 have ho':Other C B:=otherOfDifferent (he.symm.trans_ne hd)
 have hn:=f.injective.ne h.ab.ne
 suffices hh:f C.x+C.x=u+u∧¬Anc (ct S τ u) C.x from
  hm.elim (fun h=>h hh.1) hh.2
 simp only[mem_insert,mem_singleton] at hf₁ hf₂
 rcases hf₁ with ha' | ha'
 ·have hb':=hf₂.resolve_left (ne_of_ne_of_eq hn.symm ha')
  exact h.collision h ha hb hf ha' hb' hx (h.spdOfMatch h hf ha' ho)
   (h.swap.spdOfMatch h.swap hf hb' ho')
 ·have hb':=hf₂.resolve_right (ne_of_ne_of_eq hn.symm ha')
  exact h.collision h.swap ha hb hf hb' ha' hx (h.swap.spdOfMatch h hf hb' ho)
   (h.spdOfMatch h.swap hf ha' ho')
lemma Trio.twoChoices(he':A.fiber=C.fiber):
  A.isCurve∧A.degree=2∧Other A A:=by
 obtain⟨ha,ha',_⟩:=h.smallCurve he
 have hb:=(h.swap.smallCurve he.symm).1
 obtain⟨s,hs⟩:=h.roots ht ha hb
 have hh:=((show ({A.x,B.x,C.x}:Fset L)⊆s∧2<=A.degree from by
  have hh:({A.x,B.x,C.x}:Fset L)⊆s:=
   insert_subset hs.root (insert_subset (h.inList ha hb hs he)
    (singleton_subset_iff.mpr (h.inList ha hb hs he')))
  have he:=cardLe hh
  have hn:A.x∉({B.x,C.x}:Fset L):=by simp[h.ab.ne,h.ac.ne]
  have hn':B.x∉({C.x}:Fset L):=by simp[h.bc.ne]
  rw[card_insert_of_notMem hn,card_insert_of_notMem hn',card_singleton,hs.size] at he
  exact⟨hh,by omega⟩)).2
 exact⟨ha,le_antisymm ha' hh,otherOfMany rfl (by rw[Ct.degree_eq ha];exact hh)⟩
end
omit [IsAlgClosed L][Uncountable L] in
lemma otherEq{P Q:Ct S τ u}(h:Other P P)(he:P.fiber=Q.fiber):
  Other Q P:=by
 unfold Other
 rw[←he]
 exact h
lemma Trio.spdThree(h:Trio A B C)(ht:Function.Involutive τ)
  (he:A.fiber=B.fiber)(he':A.fiber=C.fiber)
  (hf:FixCtr S τ u f)(hp:f A.x=P.x)
  (hm:P=A∨P=B∨P=C):f A.spd=P.spd:=by
 rcases hm with rfl | rfl | rfl
 ·exact h.spdOfMatch h hf hp (otherEq (h.twoChoices ht he he').2.2 he')
 ·have hh:=he.symm.trans he'
  exact h.spdOfMatch h.swap hf hp (otherEq (h.swap.twoChoices ht he.symm hh).2.2 hh)
 ·have hh:=he'.symm.trans he
  exact h.flip.spdOfMatch h.flip.swap hf hp
   (otherEq (h.flip.swap.twoChoices ht he'.symm hh).2.2 hh)
omit [IsAlgClosed L][Uncountable L] in
lemma Trio.orderPair(h:Trio A B C){x y:L}(hne:x≠y)
  (hx:x∈({A.x,B.x,C.x}:Fset L))(hy:y∈({A.x,B.x,C.x}:Fset L)):
  ∃P Q R:Ct S τ u,Trio P Q R∧x=P.x∧y=Q.x ∧
   (P=A∨P=B∨P=C)∧(Q=A∨Q=B∨Q=C) ∧
    (R=A∨R=B∨R=C):=by
 simp at hx hy
 rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
 ·exact(hne rfl).elim
 ·exact⟨A,B,C,h,rfl,rfl,by simp⟩
 ·exact⟨A,C,B,h.flip,rfl,rfl,by simp⟩
 ·exact⟨B,A,C,h.swap,rfl,rfl,by simp⟩
 ·exact(hne rfl).elim
 ·exact⟨B,C,A,h.swap.flip,rfl,rfl,by simp⟩
 ·exact⟨C,A,B,h.flip.swap,rfl,rfl,by simp⟩
 ·exact⟨C,B,A,h.swap.flip.swap,rfl,rfl,by simp⟩
 ·exact(hne rfl).elim
set_option maxHeartbeats 600000 in
lemma Trio.threeImpossible(h:Trio A B C)(ht:Function.Involutive τ)
  (he:A.fiber=B.fiber)(he':A.fiber=C.fiber):False:=by
 have ha:=(h.smallCurve he).1
 have hb:=(h.swap.smallCurve he.symm).1
 have hca:=h.flip.swap
 obtain⟨hc,hd,_⟩:=hca.twoChoices ht he'.symm (he'.symm.trans he)
 obtain⟨s,hs⟩:=hca.roots ht hc ha
 have h₁:=hca.inList hc ha hs he'.symm
 have h₂:=hca.inList hc ha hs (he'.symm.trans he)
 let t:Fset L:={A.x,B.x,C.x}
 have hh:t⊆s:=insert_subset h₁ (insert_subset h₂ (singleton_subset_iff.mpr hs.root))
 have hn:A.x∉({B.x,C.x}:Fset L):=by simp[h.ab.ne,h.ac.ne]
 have hn':B.x∉({C.x}:Fset L):=by simp[h.bc.ne]
 have hh':t.card=3:=by
  rw[show t={A.x,B.x,C.x} from rfl,card_insert_of_notMem hn,card_insert_of_notMem hn',
   card_singleton]
 have hs':s.card=4:=by rw[hs.size,hd]
 obtain⟨v,hv,hv'⟩:=exists_mem_notMem_of_card_lt_card
  (show t.card<s.card by omega)
 obtain⟨f,hf,rfl⟩:=(hs.mem _).mp hv
 have heq:s.erase (f C.x)=t:=by
  refine(eq_of_subset_of_card_le (subset_erase.mpr ⟨hh,hv'⟩) ?_).symm
  rw[card_erase_of_mem hv,hs',hh']
 have ha':f A.x∈t:=by
  rw[←heq]
  exact mem_erase.mpr ⟨f.injective.ne h.ac.ne,hs.image hf h₁⟩
 have hb':f B.x∈t:=by
  rw[←heq]
  exact mem_erase.mpr ⟨f.injective.ne h.bc.ne,hs.image hf h₂⟩
 obtain⟨P,Q,R,h',hp,hq,hp',hq',hr'⟩:=h.orderPair (f.injective.ne h.ab.ne) ha' hb'
 have hg (U:Ct S τ u)(hu:U=A∨U=B∨U=C):U.isCurve∧U.x∈t:=by
  rcases hu with rfl | rfl | rfl
  ·exact⟨ha,by simp[t]⟩
  ·exact⟨hb,by simp[t]⟩
  ·exact⟨hc,by simp[t]⟩
 have hpv:=h.spdThree ht he he' hf hp hp'
 have hqv:=h.swap.spdThree ht he.symm (he.symm.trans he') hf hq
  (by tauto)
 have hr:f C.x≠R.x:=fun e=>hv' (e.symm ▸ (hg R hr').2)
 exact(h'.collision h (hg P hp').1 (hg Q hq').1 hf hp hq hr hpv hqv).2
  (Ct.atCtr hc h.fresh)
lemma Trio.impossible(h:Trio A B C)(ht:Function.Involutive τ):False:=by
 obtain⟨P,Q,R,h',he⟩:=h.repeated
 by_cases hd:P.fiber=R.fiber
 ·exact h'.threeImpossible ht he hd
 ·exact h'.twoImpossible ht he hd
lemma noPhysTable:∃k:ℕ,IsEmpty (PhysTable k):=by
 apply Lift.finObstruction
 intro L hL h0 halg τ ht T
 have:Uncountable L:=by
  apply Function.Injective.uncountable (f:=fun x:ℝ=>T.a {x})
  exact fun x y h=>singleton_injective (T.ia h)
 let⟨F⟩:=T.diagramEx ht
 let⟨S,u,A,B,C,h⟩:=F.contacts
 exact h.impossible ht
end
end RC
end

section
open Finset EuclideanGeometry
open scoped Classical
section
namespace RC
namespace Corner
lemma patterns{σ:Type*} [NormedAddCommGroup σ] [NormedSpace ℝ σ] [ProperSpace σ] {b:ℕ} (h:SecPartition σ b)
  (k:ℕ) (ε:ℝ) (hε:0<ε):
  ∃N:ℕ,∀n:ℕ,N<=n ->
  ∀(F:Fam) (v:E2->σ) (p:σ->σ->σ->Prop),
   F.sepd->F.pts.card<=n->Set.InjOn v ↑F.pts->Net.Bound p b ->
   (∀z∈F.ctrs,p (v (F.a z)) (v (F.b z)) (v (F.c z))) ->
   ε*(n:ℝ)^2<=F.ctrs.card ->
   Nonempty (Pattern k F.a F.b F.c F.ctrs):=by
 induction k generalizing ε with
 | zero =>
  refine⟨1,?_⟩
  intro n hn F v p sep hn' hv hp hz hd
  have dn:=hn
  have hc:=lt_of_lt_of_le (by positivity) hd
  let⟨z,hz⟩:=card_pos.mp (by exact_mod_cast hc:0<F.ctrs.card)
  exact⟨start hz F.a F.b F.c⟩
 | succ k ih =>
  let⟨η,hη,N₁,h₁⟩:=step h ε hε
  let⟨N₂,h₂⟩:=ih η hη
  refine⟨max N₁ N₂,?_⟩
  intro n hn F v p sep hn' hv hp hz hd
  let⟨U,⟨L⟩,hU⟩:=h₁ n (le_of_max_le_left hn) F v p sep hn' hv hp hz hd
  let G:Fam:=⟨F.pts,U,F.a,F.b,F.c,fun z hm=>F.valid z (L.sub hm)⟩
  let⟨T⟩:=h₂ n (le_of_max_le_right hn) G v p (fun z hm w hw=>sep z (L.sub hm) w (L.sub hw)) hn' hv hp
   (fun z hm=>hz z (L.sub hm)) hU
  exact⟨L.extend T⟩
end Corner
end RC
end
end

section
open MvPolynomial Finset EuclideanGeometry
open scoped Classical
namespace RC
lemma secSparse(σ:Type*) [NormedAddCommGroup σ] [NormedSpace ℝ σ] [ProperSpace σ] (b:ℕ):
  ∀ε:ℝ,0<ε->∃N:ℕ,∀n:ℕ,N<=n ->
  ∀(F:Fam) (v:E2->σ) (p:σ->σ->σ->Prop),
   F.sepd->F.pts.card<=n->Set.InjOn v ↑F.pts->Net.Bound p b ->
   (∀z∈F.ctrs,p (v (F.a z)) (v (F.b z)) (v (F.c z))) ->
   (F.ctrs.card:ℝ)<ε*(n:ℝ)^2:=by
  intro ε hε
  obtain⟨k,hk⟩:=noPhysTable
  obtain⟨N,hN⟩:=Corner.patterns (secPartition σ b) k ε hε
  refine⟨N,?_⟩
  intro n hn F v p sep hn' hv hp hz
  by_contra! hd
  obtain⟨T⟩:=hN n hn F v p sep hn' hv hp hz hd
  exact hk.false (T.toTable sep)
end RC
end

section
open Finset EuclideanGeometry
section
open scoped Classical BigOperators
namespace RC.FR
namespace Average
variable{α:Type*}
def shift(π:Equiv.Perm α)(m:ℕ)(f:α->ℝ)(x:α):ℝ:=𝔼 k∈range m,f ((π^k) x)
lemma shiftDef(π:Equiv.Perm α)(m:ℕ)(f:α->ℝ)(x:α):shift π m f x=(∑ k∈range m,f ((π^k) x))/m:=by rw[shift,expect_eq_sum_div_card,card_range]
@[simp] lemma shift_zero(π:Equiv.Perm α)(f:α->ℝ)(x:α):shift π 0 f x=0:=by simp[shiftDef]
section
variable(π:Equiv.Perm α)(m:ℕ)
include π m
lemma shiftAbsLe(f:α->ℝ)(x:α):|shift π m f x|<=shift π m (fun y=>|f y|) x:=abs_expect_le _ _
lemma shift_add(f g:α->ℝ)(x:α):shift π m (fun y=>f y+g y) x=shift π m f x+shift π m g x:=expect_add_distrib _ _ _
lemma shiftSub(f g:α->ℝ)(x:α):shift π m (fun y=>f y-g y) x=shift π m f x-shift π m g x:=expect_sub_distrib _ _ _
lemma shiftLe{f g:α->ℝ}(h:∀x,f x<=g x)(x:α):shift π m f x<=shift π m g x:=expect_le_expect fun _ _=>h _
lemma shiftNn{f:α->ℝ}(h:∀x,0<=f x)(x:α):0<=shift π m f x:=expect_nonneg fun _ _=>h _
lemma shiftUp {f:α->ℝ} {M:ℝ} (hM:0<=M)
  (h:∀x,f x<=M) (x:α):shift π m f x<=M:=by
 rcases Nat.eq_zero_or_pos m with rfl | hm
 ·simpa using hM
 ·exact expect_le (nonempty_range_iff.mpr hm.ne') (fun k _=>h _)
lemma shiftBd{f:α->ℝ}{M:ℝ}(hM:0<=M)
  (h:∀x,|f x|<=M)(x:α):|shift π m f x|<=M:=(shiftAbsLe _ _ _ _).trans (shiftUp π m hM h x)
end
lemma permMean[FinT α](π:Equiv.Perm α)(f:α->ℝ):𝔼 x,f (π x)=𝔼 x,f x:=Fintype.expect_equiv π _ _ (fun _=>rfl)
lemma shiftMean[FinT α](π:Equiv.Perm α){m:ℕ}(hm:0 < m)(f:α->ℝ):
  𝔼 x,shift π m f x = 𝔼 x,f x:=by
 unfold shift
 rw[expect_comm]
 simp[permMean]
 exact expect_const (nonempty_range_iff.mpr hm.ne') _
lemma shift_L1[FinT α](π:Equiv.Perm α){m:ℕ}(hm:0 < m)(f:α->ℝ):
  𝔼 x,|shift π m f x| <= 𝔼 x,|f x|:=
 (expect_le_expect (fun _ _ => shiftAbsLe _ _ _ _)).trans_eq (shiftMean _ hm _)
lemma sqExpect{S:Fset α}(hs:S.Nonempty)(f:α->ℝ):
  (𝔼 x∈S,f x)^2<=𝔼 x∈S,(f x)^2:=by
 let a:=𝔼 x∈S,f x
 have ht:𝔼 x∈S,(2*a*f x-a^2)<=𝔼 x∈S,(f x)^2:=by
  exact expect_le_expect fun x _=>by nlinarith[sqNN (f x-a)]
 rw[expect_sub_distrib,←mul_expect,expect_const hs] at ht
 unfold a at ht
 linarith[ht]
lemma shift_L2[FinT α](π:Equiv.Perm α){m:ℕ}(hm:0 < m)(f:α->ℝ):
  𝔼 x,(shift π m f x)^2 <= 𝔼 x,(f x)^2:=by
 rw[←shiftMean π hm (fun x=>(f x)^2)]
 exact expect_le_expect fun x _ => sqExpect (nonempty_range_iff.mpr hm.ne') _
def peak(π:Equiv.Perm α)(K:ℕ)(f:α->ℝ)(x:α):ℝ:=(range (K+1)).sup' (nonempty_range_iff.mpr (by omega))
  (fun m=>∑ j∈range m,f ((π^j) x))
lemma lePeak(π:Equiv.Perm α) {m K:ℕ} (hm:m<=K) (f:α->ℝ) (x:α):
  ∑ j∈range m,f ((π^j) x)<=peak π K f x:=
 le_sup' (s:=range (K+1)) (fun l=>∑ j∈range l,f ((π^j) x)) (mem_range.mpr (by omega))
lemma peakNn(π:Equiv.Perm α)(K:ℕ)(f:α->ℝ)(x:α):0<=peak π K f x:=by simpa using lePeak π (Nat.zero_le K) f x
lemma peakStep{π:Equiv.Perm α} {K:ℕ} {f:α->ℝ} {x:α}
  (h:0<peak π K f x):peak π K f x<=f x+peak π K f (π x):=by
 unfold peak at h ⊢
 obtain⟨m,hm,he⟩:=exists_mem_eq_sup' (s:=range (K+1))
  (nonempty_range_iff.mpr (by omega)) (fun m=>∑ j∈range m,f ((π^j) x))
 rw[he] at h ⊢
 rcases m with _ | m
 ·simp at h
 ·rw[sum_range_succ']
  simp only[pow_succ,Equiv.Perm.mul_apply,pow_zero,Equiv.Perm.one_apply,add_comm _ (f x)]
  have hk:=mem_range.mp hm
  exact add_le_add_right (lePeak π (by omega:m<=K) f (π x)) _
def maximal(π:Equiv.Perm α) (K:ℕ) (f:α->ℝ) (x:α):ℝ:=
 (range (K+1)).sup' (nonempty_range_iff.mpr (by omega)) (fun m=>shift π m f x)
lemma leMaximal(π:Equiv.Perm α) {m K:ℕ} (hm:m <= K) (f:α->ℝ) (x:α):
  shift π m f x <= maximal π K f x:=
 le_sup' (s:=range (K+1)) (fun l => shift π l f x) (mem_range.mpr (by omega))
lemma maximalNn(π:Equiv.Perm α)(K:ℕ)(f:α->ℝ)(x:α):0<=maximal π K f x:=by simpa using leMaximal π (Nat.zero_le K) f x
lemma maximalWeak[FinT α] (π:Equiv.Perm α) (K:ℕ) {f:α->ℝ}
  (hf:∀x,0 <= f x) {t:ℝ} (ht:0 < t):
  (𝔼 x,if t < maximal π K f x then t else 0) <= 𝔼 x,f x:=by
 let F:=peak π K (fun y => f y - t)
 have h (x:α):(if t < maximal π K f x then t else 0) <= f x + F (π x) - F x:=by
  by_cases h:0 < F x
  ·have hstep:F x <= f x - t + F (π x):=peakStep h
   split <;> linarith
  ·rw[if_neg (mt ((fun h=>by
   obtain⟨m,hm,he⟩:=exists_mem_eq_sup' (s:=range (K+1))
    (nonempty_range_iff.mpr (by omega)) (fun m => shift π m f x)
   change t<(range (K+1)).sup' _ _ at h
   rw[he] at h
   have hpos:0 < m:=Nat.pos_of_ne_zero (by rintro rfl;simp only[shift_zero] at h;linarith)
   apply lt_of_lt_of_le _ (lePeak π (Nat.le_of_lt_succ (mem_range.mp hm)) _ x)
   rw[sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
   rw[shiftDef,lt_div_iff₀ (by positivity:0<(m:ℝ))] at h
   linarith)) h)]
   exact sub_nonneg.mpr ((le_of_not_gt h).trans (add_nonneg (hf x) (peakNn _ _ _ _)))
 have ht':=expect_le_expect (s:=(univ:Fset α)) fun x _ => h x
 rwa[expect_sub_distrib,expect_add_distrib,permMean,add_sub_cancel_right] at ht'
lemma maximal_L1[FinT α][Nonempty α](π:Equiv.Perm α)(K:ℕ){f:α->ℝ}
  {M t:ℝ}(hM:0 <= M)(hf:∀x,0 <= f x)(hb:∀x,f x <= M)(ht:0 < t):
  𝔼 x,maximal π K f x <= t + M / t * 𝔼 x,f x:=by
 have h (x:α):maximal π K f x <= t + M / t*(if t < maximal π K f x then t else 0):=by
  split
  ·rw[div_mul_cancel₀ _ ht.ne']
   exact((sup'_le _ _ (fun m _=>shiftUp π m hM hb x))).trans (leAddNNL ht.le)
  ·rw[mul_zero,add_zero]
   exact le_of_not_gt ‹¬_›
 have ht':=expect_le_expect (s:=(univ:Fset α)) fun x _ => h x
 rw[expect_add_distrib,Fintype.expect_const,←mul_expect] at ht'
 exact ht'.trans (by gcongr t + M / t * ?_;exact maximalWeak π K hf ht)
lemma shift_comm{π σ:Equiv.Perm α} (hc:Commute π σ) (m k:ℕ)
  (f:α->ℝ):shift π m (shift σ k f)=shift σ k (shift π m f):=by
 funext x
 unfold shift
 rw[expect_comm]
 exact expect_congr rfl fun j _=>expect_congr rfl fun i _ =>
  congrArg f (congrArg (fun τ:Equiv.Perm α=>τ x) ((hc.pow_pow i j).eq.symm))
lemma shiftStep(π:Equiv.Perm α) (m:ℕ) {f:α->ℝ} {M:ℝ}
  (hb:∀x,|f x|<=M) (x:α):|shift π m f (π x)-shift π m f x|<=2*M/m:=by
 have he:(∑ j∈range m,f ((π^j) (π x)))-(∑ j∈range m,f ((π^j) x)) =
   f ((π^m) x)-f x:=by
  have e:=(sum_range_succ' (fun j=>f ((π^j) x)) m).symm.trans
   (sum_range_succ (fun j=>f ((π^j) x)) m)
  simp[pow_succ,Equiv.Perm.mul_apply,pow_zero,Equiv.Perm.one_apply] at e
  linarith
 rw[shiftDef,shiftDef,←sub_div,he,abs_div,Nat.abs_cast]
 apply divLeR _ (by positivity)
 exact(abs_sub _ _).trans (by linarith[hb ((π^m) x),hb x])
lemma shiftPow(π:Equiv.Perm α)(m j:ℕ){f:α->ℝ}{M:ℝ}
  (hb:∀x,|f x|<=M)(x:α):|shift π m f ((π^j) x)-shift π m f x|<=2*M*j/m:=by induction j with
 | zero=>simp
 | succ j ih =>
  rw[pow_succ',Equiv.Perm.mul_apply]
  apply(abs_sub_le _ (shift π m f ((π^j) x)) _).trans
  apply(add_le_add (shiftStep π m hb _) ih).trans
  push_cast
  exact le_of_eq (by ring)
lemma shiftTwice(π:Equiv.Perm α) (m:ℕ) {k:ℕ} (hk:0<k)
  {f:α->ℝ} {M:ℝ} (hM:0<=M) (hb:∀x,|f x|<=M) (x:α):
  |shift π m (shift π k f) x-shift π m f x|<=2*M*k/m:=by
 rw[shift_comm (Commute.refl π)]
 conv_lhs =>
  rhs
  rw[←expect_const (nonempty_range_iff.mpr hk.ne') (shift π m f x)]
 unfold shift
 rw[←expect_sub_distrib]
 apply le_trans (abs_expect_le _ _)
 apply expect_le (nonempty_range_iff.mpr hk.ne')
 intro j hj
 apply(shiftPow π m j hb x).trans
 gcongr
 exact le_of_lt (mem_range.mp hj)
lemma sqLeSqAdd{x y d M:ℝ} (hb:|y|<=M) (he:|x-y|<=d):
  y^2<=x^2+2*M*d:=by
 have h:y*(y-x)<=M*d:=by
  apply(le_abs_self _).trans
  rw[abs_mul,absSubC y]
  exact mul_le_mul hb he (absNN _) ((absNN _).trans hb)
 nlinarith[h,sqNN (x-y)]
lemma shiftEnergy[FinT α] [Nonempty α] (π:Equiv.Perm α)
  {m k n:ℕ} (hm:0 < m) (hk:0 < k) (hn:0 < n)
  {f:α->ℝ} {M:ℝ} (hM:0 <= M) (hb:∀x,|f x| <= M):
  (𝔼 x,(shift π m f x - shift π k f x)^2)+4*(𝔼 x,(shift π n f x)^2) <=
   2*(𝔼 x,(shift π m f x)^2)+2*(𝔼 x,(shift π k f x)^2) +
   (8*M^2*(m+k))/n:=by
 let a:=shift π m f
 let b:=shift π k f
 let c:=shift π n f
 let u:=fun x => a x + b x
 have e (x:α):4*(c x)^2<=(shift π n u x)^2+(8*M^2*(m+k))/n:=by
  have hc:|2 * c x|<=2*M:=by
   rw[abs_mul,absOfNN (by norm_num:(0:ℝ)<=2)]
   exact mulLeL (shiftBd π n hM hb _) (by norm_num)
  have h:|shift π n u x-2 * c x|<=2*M*m/n+2*M*k/n:=by
   unfold u
   rw[shift_add,show shift π n a x + shift π n b x-2*c x =
     (shift π n a x - c x)+(shift π n b x - c x) by ring]
   exact(abs_add_le _ _).trans
    (add_le_add (shiftTwice π n hm hM hb x) (shiftTwice π n hk hM hb x))
  have he:=sqLeSqAdd hc h
  simp[div_eq_mul_inv] at he ⊢
  linarith[he]
 have h:=expect_le_expect (s:=(univ:Fset α)) fun x _ => e x
 rw[←mul_expect,expect_add_distrib,Fintype.expect_const] at h
 have huh:=shift_L2 π hn u
 have hp:(𝔼 x,(a x-b x)^2)+(𝔼 x,(u x)^2)=2*(𝔼 x,(a x)^2)+2*(𝔼 x,(b x)^2):=by
  rw[←expect_add_distrib,mul_expect,mul_expect,←expect_add_distrib]
  apply expect_congr rfl
  intro x _
  unfold u
  ring
 change(𝔼 x,(a x-b x)^2)+4*(𝔼 x,(c x)^2) <= _
 dsimp only[a,b,c,u] at h huh hp ⊢
 linarith[h,huh,hp]
lemma shiftInverseReindex(π:Equiv.Perm α) (m:ℕ) (f:α->ℝ) (x:α):
  shift π⁻¹ m f x=shift π m f ((π⁻¹^(m-1)) x):=by
 rw[shiftDef,shiftDef,←sum_range_reflect (fun j=>f ((π⁻¹^j) x)) m]
 apply congrArg (·/(m:ℝ))
 apply sumExt rfl
 intro i hi
 have h:m-1=i+(m-1-i):=by have:=mem_range.mp hi;omega
 calc f ((π⁻¹^(m-1-i)) x)
  _=f ((π^i) ((π⁻¹^(i+(m-1-i))) x)):=by
   rw[pow_add,Equiv.Perm.mul_apply,inv_pow π i,←Equiv.Perm.mul_apply,mul_inv_cancel]
   rfl
  _=_:=by rw[←h]
lemma shiftDual[FinT α](π:Equiv.Perm α)(m:ℕ)(f g:α->ℝ):
  (𝔼 x,shift π m f x*g x)=𝔼 x,f x*shift π⁻¹ m g x:=by
 simp only[shift,expect_mul,mul_expect]
 rw[expect_comm,expect_comm (f:=fun x j=>f x*g ((π⁻¹^j) x))]
 apply expect_congr rfl
 intro j _
 apply Fintype.expect_equiv (π^j)
 intro x
 rw[inv_pow,←Equiv.Perm.mul_apply,inv_mul_cancel]
 rfl
lemma jumpPow[FinT α] (π:Equiv.Perm α) (j:ℕ) (g:α->ℝ):
  (𝔼 x,|g ((π^j) x)-g x|)<=j*𝔼 x,|g (π x)-g x|:=by
 induction j with
 | zero=>simp
 | succ j ih =>
  simp only[pow_succ',Equiv.Perm.mul_apply]
  have h:=expect_le_expect (s:=(univ:Fset α))
   fun x _=>abs_sub_le (g (π ((π^j) x))) (g ((π^j) x)) (g x)
  rw[expect_add_distrib,permMean (π^j) (fun x=>|g (π x)-g x|)] at h
  rw[Nat.cast_succ]
  linarith only[h,ih]
lemma jumpInv[FinT α](π:Equiv.Perm α)(g:α->ℝ):
  (𝔼 x,|g (π⁻¹ x)-g x|)=𝔼 x,|g (π x)-g x|:=by
 apply Fintype.expect_equiv π⁻¹
 intro x
 rw[←Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply,absSubC]
lemma shiftJump[FinT α](π:Equiv.Perm α){m:ℕ}(hm:0 < m)(g:α->ℝ):
  (𝔼 x,|shift π m g x - g x|) <= m * 𝔼 x,|g (π x) - g x|:=by
 have h (x:α):|shift π m g x - g x| <= 𝔼 j ∈ range m,|g ((π ^ j) x) - g x|:=by
  calc |shift π m g x - g x|
   _ = |𝔼 j ∈ range m,(g ((π ^ j) x) - g x)|:=by
    rw[expect_sub_distrib,expect_const (nonempty_range_iff.mpr hm.ne'),shift]
   _ <= _:=abs_expect_le _ _
 apply(expect_le_expect fun x _ => h x).trans
 rw[expect_comm]
 apply expect_le (nonempty_range_iff.mpr hm.ne')
 intro j hj
 apply(jumpPow π j g).trans
 exact mulLeR (by exact_mod_cast le_of_lt (mem_range.mp hj))
  (expect_nonneg fun _ _ => absNN _)
lemma expectProdSub[FinT α] {f:α->ℝ} (g h:α->ℝ) {M:ℝ}
  (hb:∀x,|f x|<=M):
  |(𝔼 x,f x*g x)-𝔼 x,f x*h x|<=M*𝔼 x,|g x-h x|:=by
 rw[←expect_sub_distrib,mul_expect]
 apply(abs_expect_le _ _).trans
 apply expect_le_expect
 intro x _
 rw[←mul_sub,abs_mul]
 exact mulLeR (hb x) (absNN _)
lemma shiftTester[FinT α](π:Equiv.Perm α){m:ℕ}(hm:0 < m)
  {f:α->ℝ}(g:α->ℝ){M:ℝ}(hM:0 <= M)(hb:∀x,|f x| <= M):
  |(𝔼 x,shift π m f x * g x) - 𝔼 x,f x * g x| <= M*(m * 𝔼 x,|g (π x) - g x|):=by
 rw[shiftDual,←jumpInv π g]
 exact(expectProdSub _ _ hb).trans (mulLeL (shiftJump π⁻¹ hm g) hM)
end Average
end RC.FR
end
section
open Filter Topology
open scoped Classical BigOperators
namespace RC.FR
namespace Arrays
section
abbrev U:Filter ℕ:=↑(Ultrafilter.of (atTop:Filter ℕ))
lemma ULe:U<=atTop:=Ultrafilter.of_le _
def lim{X:Type*}[TopologicalSpace X][Nonempty X](f:ℕ->X):X:=U.limUnder f
lemma limCompact{X:Type*}[TopologicalSpace X][T2Space X][Nonempty X]
  {f:ℕ->X}{s:Set X}(hs:IsCompact s)(h:∀ᶠ n in U,f n∈s):
  LimF f U (𝓝 (lim f)):=by
 obtain⟨x,_,hx⟩:=hs.ultrafilter_le_nhds' ((Ultrafilter.of atTop).map f) h
 rw[Ultrafilter.coe_map] at hx
 have ht:LimF f U (𝓝 x):=hx
 rwa[lim,ht.limUnder_eq]
lemma limBdd{f:ℕ->ℝ} {M:ℝ} (h:∀ᶠ n in U,|f n|<=M):
  LimF f U (𝓝 (lim f)):=
 limCompact (isCompact_Icc (a:=-M) (b:=M)) (h.mono fun _ hn=>abs_le.mp hn)
lemma limNn{f:ℕ->ℝ} {M:ℝ} (h:∀n,0<=f n) (hb:∀n,f n<=M):
  LimF f U (𝓝 (lim f)):=
 limCompact (isCompact_Icc (a:=0) (b:=M)) (.of_forall fun n=>⟨h n,hb n⟩)
lemma slow(p:ℕ→ℕ→Prop)(h:∀j,∀ᶠ n in U,p j n):
  ∃ν:ℕ→ℕ,LimF ν U atTop∧∀ᶠ n in U,∀j≤ν n,p j n:=by
 let q:=fun n k=>∀j≤k,p j n
 have hq k:∀ᶠ n in U,q n k:=by
  exact(eventually_all_finite (Set.finite_Iic k)).mpr fun j _=>h j
 refine⟨(fun n=>Nat.findGreatest (q n) n),tendsto_atTop.mpr ?_,?_⟩
 ·intro k
  filter_upwards[hq k,(evGe k).filter_mono ULe] with n hn hkn
  exact Nat.le_findGreatest hkn hn
 ·filter_upwards[hq 0] with n hn
  exact Nat.findGreatest_spec (Nat.zero_le n) hn
variable{Ω:ℕ->Type*}[∀n,FinT (Ω n)]
abbrev Vals(Ω:ℕ->Type*):=∀n,Ω n->ℝ
abbrev Perms(Ω:ℕ->Type*):=∀n,Equiv.Perm (Ω n)
def Bdd(f:Vals Ω)(M:ℝ):Prop:=∀n x,|f n x|<=M
def mean(f:Vals Ω)(n:ℕ):ℝ:=𝔼 x,f n x
def mass(f:Vals Ω)(n:ℕ):ℝ:=𝔼 x,|f n x|
def diff(f g:Vals Ω)(n:ℕ):ℝ:=𝔼 x,|f n x-g n x|
def Near(f g:Vals Ω):Prop:=LimF (diff f g) U (𝓝 0)
def Approaches(F:ℕ->Vals Ω)(g:Vals Ω):Prop:=∀ε:ℝ,0<ε->∀ᶠ j in atTop,∀ᶠ n in U,diff (F j) g n<=ε
def Coherent(F:ℕ→Vals Ω):Prop:=
 ∀ε:ℝ,0<ε→∃K:ℕ,∀j≥K,∀k≥K,∀ᶠ n in U,diff (F j) (F k) n≤ε
lemma massNn(f:Vals Ω)(n:ℕ):0<=mass f n:=expect_nonneg fun _ _=>absNN _
lemma diffNn(f g:Vals Ω)(n:ℕ):0<=diff f g n:=expect_nonneg fun _ _=>absNN _
lemma diffComm(f g:Vals Ω)(n:ℕ):diff f g n=diff g f n:=by exact expect_congr rfl fun _ _=>absSubC _ _
lemma diffTriangle(f g h:Vals Ω)(n:ℕ):
  diff f h n<=diff f g n+diff g h n:=by
 unfold diff
 rw[←expect_add_distrib]
 exact expect_le_expect fun _ _=>abs_sub_le _ _ _
section
variable[∀n,Nonempty (Ω n)]
lemma Bdd.limMean{f:Vals Ω}{M:ℝ}(hf:Bdd f M):LimF (mean f) U (𝓝 (lim (mean f))):=limBdd (.of_forall fun n=>(abs_expect_le _ _).trans ((expect_le univ_nonempty fun x _=>hf n x)))
end
lemma Near.refl(f:Vals Ω):Near f f:=by
 have e:diff f f=fun _=>0:=by funext n;simp[diff]
 rw[Near,e]
 exact constLim
lemma Near.symm{f g:Vals Ω}(h:Near f g):Near g f:=by rwa[Near,show diff g f=diff f g by funext n;exact diffComm _ _ _]
lemma Near.trans{f g h:Vals Ω} (hfg:Near f g) (hgh:Near g h):Near f h:=by
 have hh:=Filter.Tendsto.add hfg hgh
 rw[add_zero] at hh
 exact squeeze_zero (diffNn f h) (diffTriangle f g h) hh
lemma Near.eventually{f g:Vals Ω}(h:Near f g){ε:ℝ}(hε:0<ε):∀ᶠ n in U,diff f g n<=ε:=(limOrder.mp h).2 ε hε |>.mono fun _ hn=>hn.le
lemma Near.ofEvt{f g:Vals Ω}
  (h:∀ε:ℝ,0<ε->∀ᶠ n in U,diff f g n<=ε):Near f g:=by
   apply limOrder.mpr
   refine⟨fun a ha=>.of_forall fun n=>ha.trans_le ((diffNn _ _) n),?_⟩
   intro ε hε
   exact(h (ε/2) (by linarith)).mono fun _ hn=>hn.trans_lt (by linarith)
lemma Approaches.unique{F:ℕ->Vals Ω}{g h:Vals Ω}
  (hg:Approaches F g)(hh:Approaches F h):Near g h:=by
 apply Near.ofEvt
 intro ε hε
 have he:0<ε/2:=by linarith
 obtain⟨j,hj,hj'⟩:=((hg _ he).and (hh _ he)).exists
 filter_upwards[hj,hj'] with n hn hn'
 rw[diffComm] at hn
 linarith[diffTriangle g (F j) h n,hn,hn']
lemma Coherent.exists{F:ℕ→Vals Ω} (h:Coherent F):
  ∃ν:ℕ→ℕ,LimF ν U atTop∧Approaches F (fun n=>F (ν n) n):=by
 choose K hK using fun i:ℕ=>h (1/(i+1)) (by positivity)
 let p:=fun l n=>∀i≤l,∀j≤l,∀k≤l,K i≤j→K i≤k →
  diff (F j) (F k) n≤1/(i+1)
 have hp l:∀ᶠ n in U,p l n:=by
  refine(eventually_all_finite (Set.finite_Iic l)).mpr fun i _ =>
   (eventually_all_finite (Set.finite_Iic l)).mpr fun j _ =>
   (eventually_all_finite (Set.finite_Iic l)).mpr fun k _=>?_
  by_cases hj:K i≤j
  ·by_cases hk:K i≤k
   ·exact(hK i j hj k hk).mono fun _ hn _ _=>hn
   ·exact .of_forall fun _ _ hn=>(hk hn).elim
  ·exact .of_forall fun _ hn=>(hj hn).elim
 let⟨ν,hν,hv⟩:=slow p hp
 refine⟨ν,hν,?_⟩
 intro ε hε
 let⟨i,hi⟩:=exists_nat_one_div_lt hε
 filter_upwards[evGe (K i)] with j hj
 filter_upwards[hv,hν.eventually (evGe i),hν.eventually (evGe j)]
  with n hn hin hjn
 exact(hn (ν n) le_rfl i hin j hjn (ν n) le_rfl hj (hj.trans hjn)).trans hi.le
end
open Average
variable{Ω:ℕ->Type*}[∀n,FinT (Ω n)]
section
def act(π:Perms Ω)(f:Vals Ω):Vals Ω:=fun n x=>f n (π n x)
def inv(π:Perms Ω):Perms Ω:=fun n=>(π n)⁻¹
def power(π:Perms Ω)(k:ℕ):Perms Ω:=fun n=>π n^k
def shifts(π:Perms Ω)(f:Vals Ω)(m:ℕ):Vals Ω:=fun n=>shift (π n) m (f n)
def Inv(π:Perms Ω)(f:Vals Ω):Prop:=Near (act π f) f
def Projects(π:Perms Ω)(f g:Vals Ω):Prop:=Approaches (shifts π f) g
def energy(π:Perms Ω)(f:Vals Ω)(m n:ℕ):ℝ:=𝔼 x,(shifts π f m n x)^2
def asym(π:Perms Ω)(f:Vals Ω)(m:ℕ):ℝ:=lim (energy π f m)
omit [∀n,FinT (Ω n)] in
lemma Bdd.average{f:Vals Ω}{M:ℝ}(hf:Bdd f M)(hM:0<=M)
  (π:Perms Ω)(m:ℕ):Bdd (shifts π f m) M:=fun n=>shiftBd (π n) m hM (hf n)
lemma energyNn(π:Perms Ω)(f:Vals Ω)(m n:ℕ):0<=energy π f m n:=expect_nonneg fun _ _=>sqNN _
section
variable[∀n,Nonempty (Ω n)]{π:Perms Ω}{f:Vals Ω}{M:ℝ}
omit [∀n,FinT (Ω n)] in
lemma Bdd.nonneg(hf:Bdd f M):0<=M:=(absNN _).trans (hf 0 (Classical.arbitrary (Ω 0)))
section
variable(hf:Bdd f M)
include hf
lemma Bdd.limEnergy (π:Perms Ω) (m:ℕ):
  LimF (energy π f m) U (𝓝 (asym π f m)):=by
 apply limNn (M:=M^2) (energyNn _ _ _)
 intro n
 exact expect_le univ_nonempty fun x _=>sq_le_sq' (abs_le.mp (hf.average hf.nonneg π m n x)).1
  (abs_le.mp (hf.average hf.nonneg π m n x)).2
lemma Bdd.asymLe(π:Perms Ω){m k:ℕ}
  (hm:0 < m)(hk:0 < k):
  asym π f k <= asym π f m+4*M^2*m/k:=by
 apply le_of_tendsto_of_tendsto' (hf.limEnergy π k)
  ((hf.limEnergy π m).add_const _)
 intro n
 have h:=shiftEnergy (π n) hm hm hk hf.nonneg (hf n)
 simp only[sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
  Fintype.expect_const,zero_add] at h
 simp[energy,Arrays.shifts,div_eq_mul_inv] at h ⊢
 linarith[h]
lemma Bdd.energyConverges (π:Perms Ω):
  ∃β:ℝ,(∀m:ℕ,0 < m ->β <= asym π f m) ∧
   LimF (asym π f) atTop (𝓝 β):=by
 let S:=(asym π f) '' Set.Ioi 0
 have hS:S.Nonempty:=⟨_,1,by simp,rfl⟩
 have hb:BddBelow S:=by
  refine⟨0,?_⟩
  rintro _ ⟨m,_,rfl⟩
  exact ge_of_tendsto (hf.limEnergy π m) (.of_forall (energyNn π f m))
 have hl (m:ℕ) (hm:0 < m):sInf S <= asym π f m:=csInf_le hb ⟨m,hm,rfl⟩
 refine⟨sInf S,hl,limOrder.mpr ⟨?_,?_⟩⟩
 ·intro a ha
  filter_upwards[evGt 0] with m hm
  exact ha.trans_le (hl m hm)
 ·intro a ha
  obtain⟨_,⟨m,hm,rfl⟩,hma⟩:=exists_lt_of_csInf_lt hS ha
  have ht:LimF (fun k:ℕ=>4*M^2*m/k) atTop (𝓝 0):=
   natLim.const_div_atTop _
  filter_upwards[(limOrder.mp ht).2 _ (sub_pos.mpr hma),evGt 0]
   with k hk hk'
  apply(hf.asymLe π hm hk').trans_lt
  linarith
lemma Bdd.coherent (π:Perms Ω):Coherent (shifts π f):=by
 have⟨β,hl,he⟩:=hf.energyConverges π
 intro ε hε
 have he':β<β+ε^2/8:=lt_add_of_pos_right _ (by positivity)
 have⟨K,hK⟩:=eventually_atTop.mp
  (((limOrder.mp he).2 _ he').and (evGt 0))
 refine⟨K,?_⟩
 intro j hj k hk
 have⟨hj',hj0⟩:=hK j hj
 have⟨hk',hk0⟩:=hK k hk
 have ht:LimF (fun r:ℕ=>8*M^2*(j+k)/r) atTop (𝓝 0):=
  natLim.const_div_atTop _
 have⟨r,hr,hr0⟩:=(((limOrder.mp ht).2 (ε^2/4) (by positivity)).and
  (evGt 0)).exists
 filter_upwards[(limOrder.mp (hf.limEnergy π j)).2 _ hj',
  (limOrder.mp (hf.limEnergy π k)).2 _ hk',
  (limOrder.mp (hf.limEnergy π r)).1 _ (by
   exact(sub_lt_self _ (by positivity:0<ε^2/16)).trans_le (hl _ hr0))] with n h1 h2 h3
 have h4:=shiftEnergy (π n) hj0 hk0 hr0 hf.nonneg (hf n)
 have h5:=sqExpect univ_nonempty
  (fun x=>|shift (π n) j (f n) x-shift (π n) k (f n) x|)
 simp only[sq_abs] at h5
 apply le_of_sq_le_sq _ hε.le
 simp only[energy,diff,Arrays.shifts] at h1 h2 h3 ⊢
 linarith only[h1,h2,h3,h4,h5,hr]
lemma Bdd.project(π:Perms Ω):∃ν:ℕ->ℕ,LimF ν U atTop∧Projects π f (fun n=>shifts π f (ν n) n):=(hf.coherent π).exists
lemma Bdd.projects(π:Perms Ω):
  ∃g:Vals Ω,Bdd g M∧Projects π f g:=by
 obtain⟨ν,_,hp⟩:=hf.project π
 exact⟨_,fun n=>hf.average hf.nonneg π (ν n) n,hp⟩
end
end
variable{f g h:Vals Ω}{π σ:Perms Ω}
lemma diffAct(π:Perms Ω) (f g:Vals Ω) (n:ℕ):
  diff (act π f) (act π g) n=diff f g n:=
 permMean (π n) (fun x=>|f n x-g n x|)
lemma Near.map(h:Near f g) (π:Perms Ω):Near (act π f) (act π g):=by
 rwa[Near,show diff (act π f) (act π g)=diff f g by funext n;exact diffAct _ _ _ _]
lemma Near.sclZero{r:ℝ}(h:Near f g):LimF (fun n=>r*diff f g n) U (𝓝 0):=by simpa using Filter.Tendsto.const_mul r h
lemma Inv.inverse(h:Inv π f):Inv (inv π) f:=by
 have he:diff (act (inv π) f) f=diff (act π f) f:=by
  funext n
  exact jumpInv (π n) (f n)
 rwa[Inv,Near,he]
lemma Inv.iterate(h:Inv π f) (j:ℕ):Inv (power π j) f:=
 squeeze_zero (diffNn _ _) (fun n=>jumpPow (π n) j (f n)) (Near.sclZero h)
lemma Inv.average(h:Inv π f) {m:ℕ} (hm:0 < m):
  Near (shifts π f m) f:=
 squeeze_zero (diffNn _ _) (fun n => shiftJump (π n) hm (f n)) (Near.sclZero h)
lemma Approaches.invariant{F:ℕ->Vals Ω} (h:Approaches F g)
  (hi:∀j,Inv π (F j)):Inv π g:=by
 apply Near.ofEvt
 intro ε hε
 have he:0<ε/3:=by linarith
 obtain⟨j,hj⟩:=(h _ he).exists
 filter_upwards[hj,Near.eventually (hi j) he] with n hn hn'
 have ha:=diffTriangle (act π g) (act π (F j)) g n
 rw[diffAct,diffComm g] at ha
 linarith[ha,hn,hn',diffTriangle (act π (F j)) (F j) g n]
lemma diffShifts(π:Perms Ω) (f g:Vals Ω) {m:ℕ} (hm:0 < m) (n:ℕ):
  diff (shifts π f m) (shifts π g m) n <= diff f g n:=by
 simpa[diff,shifts,shiftSub] using shift_L1 (π n) hm (fun x => f n x - g n x)
lemma Projects.left(hp:Projects π f g) (h':Near f h):Projects π h g:=by
 intro ε hε
 have he:0<ε/2:=by linarith
 filter_upwards[hp _ he,evGt 0] with j hj hj0
 filter_upwards[hj,h'.symm.eventually he] with n hn hn'
 linarith[hn,hn',diffShifts π h f hj0 n,
  diffTriangle (shifts π h j) (shifts π f j) g n]
lemma Projects.inverse(hp:Projects π f g) (hi:Inv π g):Projects (inv π) f g:=by
 intro ε hε
 have he:0<ε/2:=by linarith
 filter_upwards[hp _ he] with j hj
 let ρ:=power (inv π) (j-1)
 have heq:shifts (inv π) f j=act ρ (shifts π f j):=by
  funext n x
  exact shiftInverseReindex (π n) j (f n) x
 filter_upwards[hj,Near.eventually (hi.inverse.iterate (j-1)) he] with n hn hn'
 rw[heq]
 apply(diffTriangle _ (act ρ g) _ _).trans
 rw[diffAct]
 exact(add_le_add hn hn').trans (by linarith)
lemma small_mul{ε:ℝ}(hε:0<ε)(M:ℝ):∃t:ℝ,0<t∧M*t<ε:=by
 refine⟨ε/(|M|+1),by positivity,?_⟩
 rw[←mul_div_assoc,div_lt_iff₀ (by positivity)]
 have he:=mulLeR (le_abs_self M) hε.le
 linarith
section
variable[∀n,Nonempty (Ω n)]{M:ℝ}
lemma Projects.invariant(hp:Projects π f g) (hf:Bdd f M):Inv π g:=by
 obtain⟨ν,hν,hv⟩:=hf.project π
 let a:=fun n=>shifts π f (ν n) n
 have ha:Inv π a:=by
  have ht:LimF (fun n=>2*M/(ν n)) U (𝓝 (0:ℝ)):=
   (natLim.comp hν).const_div_atTop _
  apply squeeze_zero (diffNn _ _) _ ht
  intro n
  exact expect_le univ_nonempty fun x _=>shiftStep (π n) (ν n) (hf n) x
 exact ((((Approaches.unique hv hp).symm.map π).trans ha).trans (Approaches.unique hv hp))
lemma Projects.tester{z:Vals Ω} {K:ℝ} (hp:Projects π f g)
  (hf:Bdd f M) (hz:Bdd z K) (hi:Inv π z):
  LimF (fun n=>(𝔼 x,z n x*g n x)-𝔼 x,z n x*f n x) U (𝓝 0):=by
 apply Metric.tendsto_nhds.mpr
 intro ε hε
 let⟨t,ht,hK⟩:=small_mul (half_pos hε) K
 let⟨m,hm,hm'⟩:=((hp t ht).and (evGt 0)).exists
 filter_upwards[hm,(limOrder.mp (by
  simpa[mul_zero] using
   (Near.sclZero (r:=m) hi).const_mul M)).2 _ (half_pos hε)] with n hn hn'
 rw[Real.dist_eq,sub_zero,absSubC]
 apply lt_of_le_of_lt (abs_sub_le _ (𝔼 x,z n x*shifts π f m n x) _)
 have he':=shiftTester (π n) hm' (z n) hf.nonneg (hf n)
 rw[absSubC] at he'
 simp[mul_comm _ (z n _)] at he'
 change |(𝔼 x,z n x*f n x)-𝔼 x,z n x*shifts π f m n x| <=
  M*(m*diff (act π z) z n) at he'
 linarith[((expectProdSub (shifts π f m n) (g n) (hz n)).trans
  (mulLeL hn hz.nonneg)),he',hK,hn']
end
lemma Projects.contraction{u v:Vals Ω} (hp:Projects π f g)
  (hp':Projects π u v) {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in U,diff g v n<=diff f u n+ε:=by
 obtain⟨m,hm,hm',hm0⟩:=((hp _ (half_pos hε)).and
  ((hp' _ (half_pos hε)).and (evGt 0))).exists
 filter_upwards[hm,hm'] with n hn hn'
 rw[diffComm] at hn
 linarith[hn,hn',diffShifts π f u hm0 n,diffTriangle g (shifts π f m) v n,
  diffTriangle (shifts π f m) (shifts π u m) v n]
lemma Projects.transverse(hp:Projects π f g) (hi:Inv σ f)
  (hc:∀n,Commute (π n) (σ n)):Inv σ g:=by
 apply Approaches.invariant hp
 intro j
 rcases Nat.eq_zero_or_pos j with rfl | hj
 ·have h:act σ (shifts π f 0)=shifts π f 0:=by
   funext n x
   simp[act,shifts,shift_zero]
  rw[Inv,h]
  exact Near.refl _
 have h:act σ (shifts π f j)=shifts π (act σ f) j:=by
  funext n x
  unfold act shifts shift
  apply expect_congr rfl
  intro k _
  exact congrArg (f n) (congrArg (fun τ:Equiv.Perm (Ω n)=>τ x) ((hc n).pow_left k).eq)
 rw[Inv,h]
 exact squeeze_zero (diffNn _ _) (diffShifts π _ _ hj) hi
lemma Projects.square{z:Vals Ω}(hp:Projects π f g)(hq:Projects σ g z):
  Approaches (fun j=>shifts σ (shifts π f j) j) z:=by
 intro ε hε
 filter_upwards[hp _ (half_pos hε),hq _ (half_pos hε),evGt 0] with j hj hj' hj0
 filter_upwards[hj,hj'] with n hn hn'
 apply(diffTriangle _ (shifts σ g j) _ n).trans
 exact(add_le_add ((diffShifts _ _ _ hj0 _).trans hn) hn').trans (by linarith)
end
section
def Controlled(F:ℕ->Vals Ω)(g:Vals Ω):Prop:=∀ε:ℝ,0<ε->∃m:ℕ,∀k:ℕ,∀ᶠ n in U,
  ∃E:Ω n->ℝ,(∀x,0<=E x)∧(𝔼 x,E x)<=ε ∧
   ∀j:ℕ,m<=j->j<=k->∀x,|F j n x-g n x|<=E x
variable{π σ:Perms Ω}{f g h:Vals Ω}{M:ℝ}
lemma envelope{F:ℕ->Vals Ω} (h:∀j:ℕ,0<j->Near (F j) g)
  {ε:ℝ} (hε:0<ε) (k:ℕ):
  ∀ᶠ n in U,∃E:Ω n->ℝ,(∀x,0<=E x)∧(𝔼 x,E x)<=ε ∧
   ∀j:ℕ,0<j->j<=k->∀x,|F j n x-g n x|<=E x:=by
 induction k generalizing ε with
 | zero =>
  filter_upwards with n
  refine⟨fun _=>0,fun _=>le_rfl,?_,?_⟩
  ·simpa using hε.le
  ·intro j hj hj'
   omega
 | succ k ih =>
  filter_upwards[ih (half_pos hε),(h (k+1) (by omega)).eventually (half_pos hε)]
   with n hn hn'
  obtain⟨E,hE,hmean,hbound⟩:=hn
  refine⟨fun x=>E x+|F (k+1) n x-g n x|,fun x=>add_nonneg (hE x) (absNN _),?_,?_⟩
  ·rw[expect_add_distrib]
   exact(add_le_add hmean hn').trans (by linarith)
  ·intro j hj hj' x
   by_cases h:j=k+1
   ·rw[h]
    exact leAddNNL (hE x)
   ·exact(hbound j hj (by omega) x).trans (leAddNNR (absNN _))
section
variable[∀n,Nonempty (Ω n)]
lemma Projects.controlled(hp:Projects π f g) (hf:Bdd f M) (hg:Bdd g M):
  Controlled (shifts π f) g:=by
 intro ε hε
 have he:0 < ε/4:=by linarith
 have hM:=hf.nonneg
 obtain⟨t,ht,ht'⟩:=small_mul he (2*M/(ε/4))
 obtain⟨s,hs,hs0⟩:=((hp t ht).and (evGt 0)).exists
 obtain⟨m,hm⟩:=eventually_atTop.mp
  (((limOrder.mp (natLim.const_div_atTop _)).2 _ he).and (evGt 0))
 refine⟨m,?_⟩
 intro k
 filter_upwards[hs,envelope (F:=shifts π g) (fun _ hj =>
   (hp.invariant hf).average hj) he k] with n hn hn'
 obtain⟨E,hE,hmean,hbound⟩:=hn'
 let d:=fun x => |shifts π f s n x - g n x|
 have hd (x):0 <= d x:=absNN _
 have hb (x):d x<=2*M:=by
  exact(abs_sub _ _).trans ((add_le_add (hf.average hM π s n x) (hg n x)).trans (by linarith))
 refine⟨fun x => ε/4 + maximal (π n) k d x + E x,?_,?_,?_⟩
 ·intro x
  exact add_nonneg (add_nonneg he.le (maximalNn _ _ _ _)) (hE x)
 ·rw[expect_add_distrib,expect_add_distrib,Fintype.expect_const]
  linarith only[((maximal_L1 (π n) k (by positivity) hd hb he).trans
   (add_le_add le_rfl (mulLeL hn (by positivity)))),hmean,ht']
 ·intro j hj hj' x
  obtain⟨hjs,hj0⟩:=hm j hj
  exact(abs_sub_le _ (shifts π g j n x) _).trans
   (add_le_add ((abs_sub_le _ _ _).trans (add_le_add (by
    rw[absSubC]
    exact(shiftTwice _ j hs0 hM (hf n) _).trans hjs.le) (by
    change |shift (π n) j _ _ - shift (π n) j _ _| <= _
    rw[←shiftSub]
    exact(shiftAbsLe _ _ _ _).trans (leMaximal (π n) hj' d x)))) (hbound _ hj0 hj' x))
end
def gate(p:Prop):ℝ:=if p then 1 else 0
def freq{α:Type*}[FinT α](p:α->Prop):ℝ:=𝔼 x,gate (p x)
lemma gateNn(p:Prop):0<=gate p:=by unfold gate;split <;> norm_num
lemma gateLe(p:Prop):gate p<=1:=by unfold gate;split <;> norm_num
lemma gateOf{p:Prop}(hp:p):gate p=1:=if_pos hp
lemma gateOfNot{p:Prop}(hp:¬p):gate p=0:=if_neg hp
lemma gateMono{p q:Prop}(h:p->q):gate p<=gate q:=by
 by_cases hp:p
 ·rw[gateOf hp,gateOf (h hp)]
 ·rw[gateOfNot hp]
  exact gateNn _
section
variable{α ι:Type*}[FinT α]{p q:α->Prop}
lemma freqNn(p:α->Prop):0<=freq p:=expect_nonneg fun _ _=>gateNn _
lemma freqLe[Nonempty α](p:α->Prop):freq p<=1:=expect_le univ_nonempty fun _ _=>gateLe _
lemma freqMono(h:∀x,p x->q x):freq p<=freq q:=expect_le_expect fun x _=>gateMono (h x)
lemma freqOr(p q:α->Prop):
  freq (fun x=>p x∨q x)<=freq p+freq q:=by
 unfold freq
 rw[←expect_add_distrib]
 apply expect_le_expect
 intro x _
 by_cases h:p x∨q x
 ·rw[gateOf h]
  rcases h with hp | hq
  ·rw[gateOf hp]
   exact leAddNNR (gateNn _)
  ·rw[gateOf hq]
   exact leAddNNL (gateNn _)
 ·rw[gateOfNot h]
  exact add_nonneg (gateNn _) (gateNn _)
lemma freqUnion(S:Fset ι)(p:ι->α->Prop):freq (fun x=>∃j∈S,p j x)<=∑ j∈S,freq (p j):=by induction S using Finset.induction_on with
 | empty=>simp[freq,gate,Finset.expect]
 | insert j S hj ih =>
  rw[sum_insert hj]
  apply le_trans _ (add_le_add le_rfl ih)
  apply le_trans _ (freqOr _ _)
  apply freqMono
  rintro x ⟨i,hi,hp⟩
  rcases mem_insert.mp hi with rfl | hi
  ·exact .inl hp
  ·exact .inr ⟨_,hi,hp⟩
lemma freqMarkov{f:α->ℝ}{t:ℝ}(ht:0<t)
  (hf:∀x,0<=f x)(h:∀x,p x->t<=f x):
  freq p<=(𝔼 x,f x)/t:=by
 rw[le_div_iff₀ ht,freq,expect_mul]
 apply expect_le_expect
 intro x _
 by_cases hp:p x
 ·rw[gateOf hp,one_mul]
  exact h x hp
 ·rw[gateOfNot hp,zero_mul]
  exact hf x
lemma freqMaximal(π:Equiv.Perm α)(K:ℕ){f:α->ℝ}{t:ℝ}(ht:0 < t)
  (hf:∀x,0 <= f x):
  freq (fun x => t < maximal π K f x)<=(𝔼 x,f x) / t:=by
 rw[le_div_iff₀ ht,freq,expect_mul]
 simpa[gate,ite_mul,one_mul,zero_mul] using maximalWeak π K hf ht
lemma freqIterates(π:Equiv.Perm α) (K:ℕ) (p:α->Prop):
  freq (fun x=>∃j∈range K,p ((π^j) x))<=K*freq p:=by
 apply(freqUnion (range K) (fun j x=>p ((π^j) x))).trans
 have he j:freq (fun x=>p ((π^j) x))=freq p:=
  permMean (π^j) (fun x=>gate (p x))
 simp only[he,sum_const,card_range,nsmul_eq_mul,le_refl]
end
def Profile(F:ℕ ->Vals Ω)(g:Vals Ω):Prop:=
 ∀ε:ℝ,0 < ε -> ∀δ:ℝ,0 < δ -> ∃m:ℕ,∀k:ℕ,∀ᶠ n in U,
  freq (fun x => ∃j:ℕ,m <= j ∧ j <= k ∧ ε < |F j n x - g n x|) <= δ
lemma Controlled.profile{F:ℕ->Vals Ω} (h:Controlled F g):Profile F g:=by
 intro ε hε δ hδ
 let⟨m,hm⟩:=h (δ*ε) (by positivity)
 refine⟨m,?_⟩
 intro k
 filter_upwards[hm k] with n hn
 let⟨E,hE,hmean,hbound⟩:=hn
 apply le_trans _ ((div_le_iff₀ hε).mpr hmean)
 apply freqMarkov hε hE
 rintro x ⟨j,hj,hj',hx⟩
 exact hx.le.trans (hbound j hj hj' x)
end
end Arrays
end RC.FR
end
section
open scoped Classical
namespace RC.FR
section
section
def port(F:Fam)(r:F3)(z:E2):E2:=![F.a z,F.b z,F.c z] r
structure GPatch(F:Fam) (L a:ℝ) where
 one_le:1<=L
 pos:0<a
 small:a<=1
 labels:Fset E2
 subset:labels⊆F.pts
 loc:E2->R2
 inj:Set.InjOn loc ↑F.ctrs
 horiz:∀z∈F.ctrs,|(loc z).1|<=1
 graph:E2->ℝ->ℝ
 slp:E2->ℝ->ℝ
 height_bound:∀i∈labels,∀x:ℝ,|x|<=1->|graph i x|<=L
 slBd:∀i∈labels,∀x:ℝ,|x|<=1->|slp i x|<=L
 slope_lip:∀i∈labels,∀x y:ℝ,|x|<=1->|y|<=1 ->
  |slp i y-slp i x|<=L*|y-x|
 taylor:∀i∈labels,∀x y:ℝ,|x|<=1->|y|<=1 ->
  |graph i y-graph i x-slp i x*(y-x)|<=L*(y-x)^2
 thru:∀z∈F.ctrs,∀r:F3,
  port F r z∈labels∧graph (port F r z) (loc z).1=(loc z).2
 transverse:∀z∈F.ctrs,∀w∈F.ctrs,∀r s:F3,r≠s ->
  a<=|slp (port F r z) (loc z).1-slp (port F s w) (loc w).1|
 pair:∀i∈labels,∀j∈labels,i≠j ->
  ∀T:Fset ℝ,(∀x∈T,|x|<=1∧graph i x=graph j x)->T.card<=2
end
section
def step(x:ℝ):ℝ:=if x<0 then 0 else if x=0 then 1/2 else 1
@[simp] lemma step_zero:step 0=1/2:=by simp[step]
lemma stepBds(x:ℝ):0<=step x∧step x<=1:=by
 unfold step
 split_ifs <;> norm_num
lemma stepMono:Monotone step:=by
 intro x y h
 rcases lt_trichotomy x 0 with hx | hx | hx
 ·rw[step,if_pos hx]
  exact(stepBds y).1
 ·subst x
  rcases h.eq_or_lt with he | hy
  ·rw[he]
  ·rw[step_zero,step,if_neg hy.not_gt,if_neg hy.ne']
   norm_num
 ·have hy:=hx.trans_le h
  rw[step,if_neg hx.not_gt,if_neg hx.ne',step,if_neg hy.not_gt,if_neg hy.ne']
lemma stepProd(x y:ℝ):0<=(step y-step x)*(y-x):=by
 rcases le_total x y with h | h
 ·exact mulNN (sub_nonneg.mpr (stepMono h)) (sub_nonneg.mpr h)
 ·exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (stepMono h)) (sub_nonpos.mpr h)
lemma stepAtZero(y:ℝ):(step y-step 0)*(y-0)=|y|/2:=by
 rcases lt_trichotomy y 0 with h | h | h
 ·rw[abs_of_neg h,step_zero,step,if_pos h]
  ring
 ·subst y
  simp
 ·rw[absOfPos h,step_zero,step,if_neg h.not_gt,if_neg h.ne']
  ring
def chord(u v p q:R2):ℝ:=(v.1-u.1)*(q.1-p.1)+(v.2-u.2)*(q.2-p.2)
def gap(p q:R2):ℝ:=|q.1-p.1|+|q.2-p.2|
lemma gapNn(p q:R2):0<=gap p q:=by
 unfold gap
 positivity
lemma gapPos{p q:R2} (h:p≠q):0<gap p q:=by
 unfold gap
 by_cases h₁:q.1=p.1
 ·have h₂:q.2≠p.2:=fun h₂=>h (Prod.ext h₁.symm h₂.symm)
  exact add_pos_of_nonneg_of_pos (absNN _) (abs_pos.mpr (sub_ne_zero.mpr h₂))
 ·exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr h₁)) (absNN _)
lemma chordLeGap(u v p q:R2):chord u v p q<=gap u v*gap p q:=by
 unfold chord gap
 have one:=le_abs_self ((v.1-u.1)*(q.1-p.1))
 have two:=le_abs_self ((v.2-u.2)*(q.2-p.2))
 rw[abs_mul] at one two
 linarith[one,two,mulNN (absNN (v.1-u.1)) (absNN (q.2-p.2)),
  mulNN (absNN (v.2-u.2)) (absNN (q.1-p.1))]
def drift(L:ℝ):ℝ:=5*(L+1)^2
def sep(L a:ℝ):ℝ:=a/(4*(L+2))
namespace GPatch
variable{F:Fam}{L a:ℝ}(P:GPatch F L a)
def n:ℝ:=P.labels.card
lemma nNn:0<=P.n:=Nat.cast_nonneg _
include P in
lemma LPos:0<L:=lt_of_lt_of_le zero_lt_one P.one_le
include P in
lemma sepPos:0<sep L a:=by
 have:=P.pos
 have:=P.LPos
 unfold sep
 positivity
def res(i:E2)(p:R2):=p.2-P.graph i p.1
def alpha(i:E2)(p:R2):=step (P.res i p)
def rank(p:R2):R2:=(drift L*P.n*p.1-∑ i∈P.labels,P.alpha i p*P.slp i p.1,
  P.n*p.2+∑ i∈P.labels,P.alpha i p)
def gain(i:E2)(p q:R2):ℝ:=(P.alpha i q-P.alpha i p)*(P.res i q-P.res i p)
lemma gainNn(i:E2)(p q:R2):0<=P.gain i p q:=stepProd _ _
lemma gainHit{i:E2}{p:R2}(hp:P.graph i p.1=p.2)(q:R2):
  P.gain i p q=|P.res i q|/2:=by
 have he:P.res i p=0:=sub_eq_zero.mpr hp.symm
 unfold gain alpha
 rw[he,stepAtZero]
def term(i:E2)(p q:R2):ℝ:=(P.alpha i q-P.alpha i p)*(q.2-p.2) -
 (P.alpha i q*P.slp i q.1-P.alpha i p*P.slp i p.1)*(q.1-p.1)
lemma chordRank(p q:R2):
  chord (P.rank p) (P.rank q) p q =
   drift L*P.n*(q.1-p.1)^2+P.n*(q.2-p.2)^2 +
   ∑ i∈P.labels,P.term i p q:=by
 simp[chord,rank,term,sum_sub_distrib,←sum_mul]
 ring
section
variable(p q:R2)(hp:|p.1|<=1)(hq:|q.1|<=1)
include p q hp hq
lemma chordLo:
  (drift L-2*L)*P.n*(q.1-p.1)^2+P.n*(q.2-p.2)^2 +
   ∑ i∈P.labels,P.gain i p q<=chord (P.rank p) (P.rank q) p q:=by
 rw[P.chordRank]
 have hs:=sumLe (s:=P.labels) (fun i hi=>(show P.gain i p q-2*L*(q.1-p.1)^2<=P.term i p q from by
  have ha:|P.alpha i q-P.alpha i p|<=1:=by
   unfold alpha
   obtain⟨hb,hc⟩:=stepBds (P.res i q)
   obtain⟨hd,he⟩:=stepBds (P.res i p)
   exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hb:|P.alpha i q|<=1:=by
   unfold alpha
   rcases stepBds (P.res i q) with⟨hb,hc⟩
   rwa[absOfNN hb]
  have h₁:|(P.alpha i q-P.alpha i p) *
    (P.graph i q.1-P.graph i p.1-P.slp i p.1*(q.1-p.1))| <=
    L*(q.1-p.1)^2:=by
   rw[abs_mul]
   exact(mul_le_of_le_one_left (absNN _) ha).trans (P.taylor i hi _ _ hp hq)
  have h₂:|P.alpha i q*((P.slp i q.1-P.slp i p.1)*(q.1-p.1))| <=
    L*(q.1-p.1)^2:=by
   rw[abs_mul]
   apply(mul_le_of_le_one_left (absNN _) hb).trans
   rw[abs_mul,←sq_abs (q.1-p.1),sq,←mul_assoc]
   exact mulLeR (P.slope_lip i hi _ _ hp hq) (absNN _)
  unfold term gain res
  linarith only[(abs_le.mp h₁).1,(abs_le.mp h₂).2]))
 rw[sum_sub_distrib,sum_const,nsmul_eq_mul] at hs
 unfold n
 linarith only[hs]
lemma strong:
  P.n*((q.1-p.1)^2+(q.2-p.2)^2)<=chord (P.rank p) (P.rank q) p q:=by
 apply le_trans _ (P.chordLo p q hp hq)
 have hl:=P.one_le
 have h:0<=drift L-2*L-1:=by unfold drift;nlinarith[sqNN L]
 linarith[mulNN (mulNN h P.nNn) (sqNN (q.1-p.1)),(sum_nonneg (s:=P.labels) fun i _=>P.gainNn i p q)]
lemma inverseLip:
  P.n*gap p q<=2*gap (P.rank p) (P.rank q):=by
 by_cases he:p=q
 ·subst q
  simp[gap]
 apply le_of_mul_le_mul_right _ (gapPos he)
 have hd:gap p q*gap p q<=2*((q.1-p.1)^2+(q.2-p.2)^2):=by
  unfold gap
  nlinarith only[sq_abs (q.1-p.1),sq_abs (q.2-p.2),
   sqNN (|q.1-p.1|-|q.2-p.2|)]
 linarith only[((P.strong p q hp hq).trans (chordLeGap _ _ _ _)),mulLeL hd P.nNn]
end
lemma nOne{z:E2}(hz:z∈F.ctrs):1<=P.n:=by
 unfold n
 exact_mod_cast (card_pos.mpr (show P.labels.Nonempty from⟨_,(P.thru z hz 0).1⟩))
lemma absChordSl(i:E2)(hi:i∈P.labels)
  (p q:R2)(hp:|p.1|<=1)(hq:|q.1|<=1)
  (h:P.graph i p.1=p.2):
  |q.2-p.2-P.slp i p.1*(q.1-p.1)| <=
   2*P.gain i p q+L*(q.1-p.1)^2:=by
 rw[P.gainHit h,mul_div_cancel₀ _ (by norm_num:(2:ℝ)≠0)]
 have he:q.2-p.2-P.slp i p.1*(q.1-p.1) =
   P.res i q+(P.graph i q.1-P.graph i p.1-P.slp i p.1*(q.1-p.1)):=by
  unfold res
  rw[h]
  ring
 rw[he]
 exact(abs_add_le _ _).trans (add_le_add_right (P.taylor i hi _ _ hp hq) _)
lemma gainPort{z:E2} (hz:z∈F.ctrs) (r:F3)
  (q:R2) (hq:|q.1|<=1):
  |q.2-(P.loc z).2-P.slp (port F r z) (P.loc z).1*(q.1-(P.loc z).1)| <=
   2*(∑ i∈P.labels,P.gain i (P.loc z) q)+L*(q.1-(P.loc z).1)^2:=by
 obtain⟨hi,h⟩:=P.thru z hz r
 apply(P.absChordSl _ hi _ _ (P.horiz z hz) hq h).trans
 gcongr
 exact single_le_sum (f:=fun i=>P.gain i (P.loc z) q)
  (fun i _=>P.gainNn i _ _) hi
include P in
lemma slSeparates{s t x y b:ℝ}(hst:a <= |s-t|)(hs:|s| <= L)
  (hb:|y - s*x| <= b)(hc:|y - t*x| <= b):
  sep L a*(|x| + |y|) <= b/2:=by
 have hl:=P.LPos
 have ha:=P.pos
 have hd:a * |x|<=2 * b:=by
  calc
   _ <= |s - t| * |x|:=mulLeR hst (absNN _)
   _ = |(y - t*x)-(y - s*x)|:=by rw[←abs_mul];congr 1;ring
   _ <= |y - t*x| + |y - s*x|:=abs_sub _ _
   _ <= _:=by linarith
 have hy:|y| <= b + L * |x|:=by
  calc
   _ = |(y - s*x) + s*x|:=by rw[sub_add_cancel]
   _ <= |y - s*x| + |s*x|:=abs_add_le _ _
   _ <= _:=by rw[abs_mul];exact add_le_add hb (mulLeR hs (absNN _))
 have hby:=mulLeL hy ha.le
 have hdx:=mulLeL hd hl.le
 have hba:=mul_le_of_le_one_left ((absNN _).trans hb) P.small
 unfold sep
 rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
 linarith[hby,hdx,hba,hd,(absNN _).trans hb]
section
variable{z:E2}(hz:z∈F.ctrs)(q:R2)(hq:|q.1|<=1)
include z hz q hq
lemma chordGain:
  sep L a*gap (P.loc z) q <=
   (∑ i∈P.labels,P.gain i (P.loc z) q)+L*(q.1-(P.loc z).1)^2:=by
 unfold gap
 linarith[(P.slSeparates
  (P.transverse z hz z hz 0 1 (by decide))
  (P.slBd _ (P.thru z hz 0).1 _ (P.horiz z hz))
  (P.gainPort hz 0 q hq) (P.gainPort hz 1 q hq)),mulNN P.LPos.le (sqNN (q.1-(P.loc z).1))]
lemma mkStrong:
  sep L a*gap (P.loc z) q+(drift L-3*L)*P.n*(q.1-(P.loc z).1)^2 <=
   chord (P.rank (P.loc z)) (P.rank q) (P.loc z) q:=by
 apply le_trans _ (P.chordLo (P.loc z) q (P.horiz z hz) hq)
 linarith[P.chordGain hz q hq,
  mulNN (mulNN P.LPos.le (sub_nonneg.mpr (P.nOne hz)))
   (sqNN (q.1-(P.loc z).1)),
  mulNN P.nNn (sqNN (q.2-(P.loc z).2))]
end
lemma sepd{z w:E2} (hz:z∈F.ctrs) (hw:w∈F.ctrs)
  (hne:z≠w):sep L a<=gap (P.rank (P.loc z)) (P.rank (P.loc w)):=by
 have h:0<=drift L-3*L:=by unfold drift;nlinarith[P.one_le,sqNN L]
 apply le_of_mul_le_mul_right _ (gapPos (show P.loc z≠P.loc w from fun he=>hne (P.inj hz hw he)))
 exact(leAddNNR
  (mulNN (mulNN h P.nNn) (sqNN ((P.loc w).1-(P.loc z).1)))).trans
   ((P.mkStrong hz _ (P.horiz w hw)).trans (chordLeGap _ _ _ _))
lemma locHt{z:E2}(hz:z∈F.ctrs):|(P.loc z).2|<=L:=by
 obtain⟨hi,h⟩:=P.thru z hz 0
 rw[←h]
 exact P.height_bound _ hi _ (P.horiz z hz)
lemma alphaBd(i:E2)(p:R2):|P.alpha i p|<=1:=by
 obtain⟨h,h'⟩:=stepBds (P.res i p)
 rwa[alpha,absOfNN h]
lemma rankYBd{p:R2}(hp:|p.2|<=L):
  |(P.rank p).2|<=(L+1)*P.n:=by
 change |P.n*p.2+∑ i∈P.labels,P.alpha i p|<=_
 calc
  _<=|P.n*p.2|+|∑ i∈P.labels,P.alpha i p|:=abs_add_le _ _
  _<=P.n*L+∑ _i∈P.labels,1:=by
   rw[abs_mul,absOfNN P.nNn]
   exact add_le_add (mulLeL hp P.nNn)
    ((abs_sum_le_sum_abs _ _).trans (sumLe fun i _=>P.alphaBd i p))
  _=_:=by simp[n,sum_const,nsmul_eq_mul];ring
lemma rankXBd{p:R2} (hp:|p.1|<=1):
  |(P.rank p).1|<=(drift L+L)*P.n:=by
 have hd:0<=drift L:=by unfold drift;positivity
 change |drift L*P.n*p.1-∑ i∈P.labels,P.alpha i p*P.slp i p.1|<=_
 calc
  _<=|drift L*P.n*p.1|+|∑ i∈P.labels,P.alpha i p*P.slp i p.1|:=abs_sub _ _
  _<=drift L*P.n+∑ _i∈P.labels,L:=by
   rw[abs_mul,absOfNN (mulNN hd P.nNn)]
   refine add_le_add (mul_le_of_le_one_right (mulNN hd P.nNn) hp)
    ((abs_sum_le_sum_abs _ _).trans (sumLe ?_))
   intro i hi
   rw[abs_mul]
   exact(mul_le_of_le_one_left (absNN _) (P.alphaBd i p)).trans
    (P.slBd i hi _ hp)
  _=_:=by simp[n,sum_const,nsmul_eq_mul];ring
def along(i:E2)(p:R2):ℝ:=(P.rank p).1+P.slp i p.1*(P.rank p).2
section
variable(i:E2)(hi:i∈P.labels)
include i hi
lemma viaErr
  (p q:R2) (hp:|p.1|<=1) (hq:|q.1|<=1)
  (h:P.graph i p.1=p.2) (h':P.graph i q.1=q.2):
  |chord (P.rank p) (P.rank q) p q-(P.along i q-P.along i p)*(q.1-p.1)| <=
   3*L*(L+1)*P.n*(q.1-p.1)^2:=by
 have hl:=P.LPos
 have ht:=P.taylor i hi _ _ hp hq
 rw[h,h'] at ht
 have h₁:=P.rankYBd (p:=p) (h ▸ P.height_bound i hi _ hp)
 have h₂:=P.rankYBd (p:=q) (h' ▸ P.height_bound i hi _ hq)
 have h₃:|(P.rank q).2-(P.rank p).2|<=2*((L+1)*P.n):=
  (abs_sub _ _).trans (by linarith)
 have he:chord (P.rank p) (P.rank q) p q -
   (P.along i q-P.along i p)*(q.1-p.1) =
   ((P.rank q).2-(P.rank p).2)*(q.2-p.2-P.slp i p.1*(q.1-p.1)) -
   (P.rank q).2*((P.slp i q.1-P.slp i p.1)*(q.1-p.1)):=by
  unfold chord along
  ring
 have he':|(P.slp i q.1-P.slp i p.1)*(q.1-p.1)|<=L*(q.1-p.1)^2:=by
  rw[abs_mul,←sq_abs (q.1-p.1),sq,←mul_assoc]
  exact mulLeR (P.slope_lip i hi _ _ hp hq) (absNN _)
 rw[he]
 apply(abs_sub _ _).trans
 rw[abs_mul,abs_mul (P.rank q).2]
 apply(add_le_add (mul_le_mul h₃ ht (absNN _) (by have:=P.nNn;positivity))
   (mul_le_mul h₂ he' (absNN _) (by have:=P.nNn;positivity))).trans
 exact le_of_eq (by ring)
lemma viaStep {z w:E2}
  (hz:z∈F.ctrs) (hw:w∈F.ctrs)
  (h:P.graph i (P.loc z).1=(P.loc z).2)
  (h':P.graph i (P.loc w).1=(P.loc w).2)
  (hx:(P.loc z).1<(P.loc w).1):
  sep L a<=P.along i (P.loc w)-P.along i (P.loc z):=by
 have hd:0<=drift L-3*L-3*L*(L+1):=by
  unfold drift
  nlinarith[P.one_le,sqNN L]
 have hgap:(P.loc w).1-(P.loc z).1<=gap (P.loc z) (P.loc w):=
  (le_abs_self _).trans (leAddNNR (absNN _))
 apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
 linarith[P.mkStrong hz _ (P.horiz w hw),
  (abs_le.mp (P.viaErr i hi _ _ (P.horiz z hz) (P.horiz w hw) h h')).2,
  mulLeL hgap P.sepPos.le,
  mulNN (mulNN hd P.nNn) (sqNN ((P.loc w).1-(P.loc z).1))]
lemma viaLip
  (p q:R2) (hp:|p.1|<=1) (hq:|q.1|<=1) (hy:|q.2|<=L):
  |P.along i q-P.along i p|<=(L+2*L*(L+1))*gap (P.rank p) (P.rank q):=by
 have hl:=P.LPos
 have he:P.along i q-P.along i p =
   ((P.rank q).1-(P.rank p).1+P.slp i p.1*((P.rank q).2-(P.rank p).2)) +
   (P.slp i q.1-P.slp i p.1)*(P.rank q).2:=by
  unfold along
  ring
 rw[he]
 apply(abs_add_le _ _).trans
 apply(add_le_add_left (abs_add_le _ _) _).trans
 rw[abs_mul,abs_mul]
 have h₃:=mulLeL ((mulLeL (leAddNNR (absNN (q.2-p.2))) P.nNn).trans
   (P.inverseLip p q hp hq)) (show 0<=L*(L+1) by positivity)
 unfold gap at h₃ ⊢
 linarith[(mulLeR (P.slBd i hi _ hp)
  (absNN ((P.rank q).2-(P.rank p).2))),(mul_le_mul (P.slope_lip i hi _ _ hp hq) (P.rankYBd hy)
  (absNN _) (by positivity)),h₃,(mulLeR P.one_le (absNN ((P.rank q).1-(P.rank p).1)))]
end
end GPatch
end
section
lemma stepChange{a b:ℝ}(h:step a≠step b):
  (a<=0∧0<=b)∨(b<=0∧0<=a):=by
 rcases lt_trichotomy a 0 with ha | ha | ha
 ·rcases le_or_gt 0 b with hb | hb
  ·exact Or.inl ⟨ha.le,hb⟩
  ·exact(h (by rw[step,if_pos ha,step,if_pos hb])).elim
 ·subst a
  rcases le_total b 0 with hb | hb
  ·exact Or.inr ⟨hb,le_rfl⟩
  ·exact Or.inl ⟨le_rfl,hb⟩
 ·rcases le_or_gt b 0 with hb | hb
  ·exact Or.inr ⟨hb,ha.le⟩
  ·exact(h (by rw[step,if_neg ha.not_gt,if_neg ha.ne',
    step,if_neg hb.not_gt,if_neg hb.ne'])).elim
lemma stepJump{x y r:ℝ}(hxy:x<y)(hx:x<=r)(hy:r<=y):
  1<=2*(step (y-r)-step (x-r)):=by
 rcases hx.eq_or_lt with he | h
 ·subst r
  rw[sub_self,step_zero,step,if_neg (sub_pos.mpr hxy).not_gt,if_neg (sub_pos.mpr hxy).ne']
  norm_num
 ·have hb:=stepMono (sub_nonneg.mpr hy)
  rw[step_zero] at hb
  rw[show step (x-r)=0 by rw[step,if_pos (sub_neg.mpr h)]]
  linarith
namespace GPatch
variable{F:Fam}{L a:ℝ}(P:GPatch F L a)
def site(i:E2)(x:ℝ):R2:=(x,P.graph i x)
def track(i:E2)(x:ℝ):=P.rank (P.site i x)
lemma sitePort{z:E2} (hz:z∈F.ctrs) (r:F3):
  P.site (port F r z) (P.loc z).1=P.loc z:=by
 exact Prod.ext rfl (P.thru z hz r).2
lemma grLip(i:E2) (hi:i∈P.labels) {x y:ℝ} (hx:|x|<=1) (hy:|y|<=1):
  |P.graph i y-P.graph i x|<=3*L*|y-x|:=by
 have he:(y-x)^2<=2*|y-x|:=by
  rw[←sq_abs,sq]
  exact mulLeR ((abs_sub y x).trans (by linarith)) (absNN _)
 have hs:|P.slp i x*(y-x)|<=L*|y-x|:=by
  rw[abs_mul]
  exact mulLeR (P.slBd i hi x hx) (absNN _)
 have hh:=abs_sub_le (P.graph i y-P.graph i x) (P.slp i x*(y-x)) 0
 rw[sub_zero,sub_zero] at hh
 linarith only[(P.taylor i hi _ _ hx hy),hh,hs,mulLeL he P.LPos.le]
lemma grCont(i:E2) (hi:i∈P.labels):
  ContinuousOn (P.graph i) (Set.Icc (-1) 1):=by
 have hl:=P.LPos
 suffices LipschitzOnWith ⟨3*L,by positivity⟩ (P.graph i) (Set.Icc (-1) 1) from
  this.continuousOn
 apply LipschitzOnWith.of_dist_le_mul
 intro x hx y hy
 rw[Real.dist_eq,Real.dist_eq]
 exact P.grLip i hi (abs_le.mpr hy) (abs_le.mpr hx)
def crossingSet(i j:E2):Set ℝ:={x:ℝ | |x|<=1∧P.graph i x=P.graph j x}
lemma crossingSetFin{i j:E2}(hi:i∈P.labels)(hj:j∈P.labels)
  (hne:i≠j):(P.crossingSet i j).Finite:=by
 by_contra hf
 obtain⟨T,ht,he⟩:=(Set.not_finite.mp hf).exists_subset_card_eq 3
 have hb:=P.pair i hi j hj hne T (fun _ hx=>ht hx)
 omega
def crossings(i j:E2):Fset ℝ:=if h:i∈P.labels∧j∈P.labels∧i≠j then
  (P.crossingSetFin h.1 h.2.1 h.2.2).toFinset else ∅
def toll(i j:E2)(x:ℝ):ℝ:=∑ r∈P.crossings i j,2*step (x-r)
lemma tollBds(i j:E2) (x:ℝ):
  0<=P.toll i j x∧P.toll i j x<=4:=by
 constructor
 ·exact sum_nonneg fun r _=>mulNN (by norm_num) (stepBds _).1
 ·calc
   _<=∑ _r∈P.crossings i j,(2:ℝ):=sumLe fun r _ =>
    mul_le_of_le_one_right (by norm_num) (stepBds _).2
   _=((P.crossings i j).card:ℝ)*2:=by simp
   _<=_:=by
    have h:((P.crossings i j).card:ℝ)<=2:=by exact_mod_cast (by
     unfold crossings
     split
     next h =>
      apply P.pair i h.1 j h.2.1 h.2.2
      exact fun _ hx=>(P.crossingSetFin h.1 h.2.1 h.2.2).mem_toFinset.mp hx
     next=>simp)
    linarith
section
variable{i j:E2}(hi:i∈P.labels)(hj:j∈P.labels){x y:ℝ}(hx:|x|<=1)(hy:|y|<=1)(hxy:x<=y)
include i j hi hj x y hx hy hxy
lemma alphaVariation:
  |P.alpha j (P.site i y)-P.alpha j (P.site i x)|<=P.toll i j y-P.toll i j x:=by
 have hstep (r:ℝ):0<=2*step (y-r)-2*step (x-r):=by
  have:=stepMono (show x-r<=y-r by linarith)
  linarith
 rw[toll,toll,←sum_sub_distrib]
 by_cases he:P.alpha j (P.site i x)=P.alpha j (P.site i y)
 ·rw[he,sub_self,abs_zero]
  exact sum_nonneg (fun r _=>hstep r)
 obtain⟨r,hr,h₁,h₂⟩:∃r∈P.crossings i j,x<=r∧r<=y:=by
  have hne:i≠j:=by
   rintro rfl
   simp[alpha,res,site] at he
  have hs:=Set.Icc_subset_Icc (abs_le.mp hx).1 (abs_le.mp hy).2
  have ht:=((P.grCont i hi).sub (P.grCont j hj)).mono hs
  have h₀:0∈(P.graph i-P.graph j) '' Set.Icc x y:=by
   rcases stepChange he with h | h
   ·exact intermediate_value_Icc hxy ht h
   ·exact intermediate_value_Icc' hxy ht h
  obtain⟨r,hr,h₁⟩:=h₀
  refine⟨r,?_,hr⟩
  rw[crossings,dif_pos ⟨hi,hj,hne⟩,Set.Finite.mem_toFinset]
  exact⟨abs_le.mpr (hs hr),sub_eq_zero.mp h₁⟩
 apply le_trans _ (single_le_sum (f:=fun t=>2*step (y-t)-2*step (x-t))
  (fun t _=>hstep t) hr)
 have hlt:x<y:=hxy.lt_of_ne (by rintro rfl;exact he rfl)
 have h:=stepJump hlt h₁ h₂
 rw[mul_sub] at h
 apply le_trans _ h
 unfold alpha
 obtain⟨h₃,h₄⟩:=stepBds (P.res j (P.site i x))
 obtain⟨h₅,h₆⟩:=stepBds (P.res j (P.site i y))
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma alphaSlVariation:
  |P.alpha j (P.site i y)*P.slp j y-P.alpha j (P.site i x)*P.slp j x| <=
   L*(P.toll i j y-P.toll i j x)+L*(y-x):=by
 have he:P.alpha j (P.site i y)*P.slp j y-P.alpha j (P.site i x)*P.slp j x =
   P.slp j y*(P.alpha j (P.site i y)-P.alpha j (P.site i x)) +
   P.alpha j (P.site i x)*(P.slp j y-P.slp j x):=by ring
 rw[he]
 apply(abs_add_le _ _).trans
 rw[abs_mul,abs_mul]
 apply add_le_add
 ·exact mul_le_mul (P.slBd _ hj _ hy) (P.alphaVariation hi hj hx hy hxy)
   (absNN _) P.LPos.le
 ·have hs:=P.slope_lip j hj _ _ hx hy
  rw[absOfNN (sub_nonneg.mpr hxy)] at hs
  exact(mul_le_of_le_one_left (absNN _) (P.alphaBd _ _)).trans hs
end
def charges(i:E2)(x:ℝ):ℝ:=∑ j∈P.labels,P.toll i j x
lemma chargesBds(i:E2) (x:ℝ):
  0<=P.charges i x∧P.charges i x<=4*P.n:=by
 refine⟨sum_nonneg (fun j _=>(P.tollBds i j x).1),?_⟩
 apply(sumLe (s:=P.labels) (fun j _=>(P.tollBds i j x).2)).trans
 simp[n,mul_comm]
section
variable{i:E2}(hi:i∈P.labels){x y:ℝ}(hx:|x|<=1)(hy:|y|<=1)(hxy:x<=y)
include i hi x y hx hy hxy
lemma trackXVariation:
  |(P.track i y).1-(P.track i x).1| <=
   drift L*P.n*(y-x)+(L*(P.charges i y-P.charges i x)+P.n*(L*(y-x))):=by
 have hd:0<=drift L:=by unfold drift;positivity
 change |(drift L*P.n*y-∑ j∈P.labels,P.alpha j (P.site i y)*P.slp j y) -
   (drift L*P.n*x-∑ j∈P.labels,P.alpha j (P.site i x)*P.slp j x)|<=_
 rw[sub_sub_sub_comm,←mul_sub,←sum_sub_distrib]
 apply(abs_sub _ _).trans
 rw[absOfNN (mulNN (mulNN hd P.nNn) (sub_nonneg.mpr hxy))]
 apply add_le_add_right
 apply(abs_sum_le_sum_abs _ _).trans
 apply(sumLe (s:=P.labels) (fun _ hj=>P.alphaSlVariation hi hj hx hy hxy)).trans
 rw[sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
 exact le_rfl
end
def budget(i:E2)(x:ℝ):ℝ:=(drift L+4*L)*P.n*x+(L+1)*P.charges i x
lemma trackVariation{i:E2} (hi:i∈P.labels)
  {x y:ℝ} (hx:|x|<=1) (hy:|y|<=1) (hxy:x<=y):
  gap (P.track i x) (P.track i y)<=P.budget i y-P.budget i x:=by
 unfold gap budget
 linarith only[P.trackXVariation hi hx hy hxy,(show |(P.track i y).2-(P.track i x).2| <= P.n*(3*L*(y-x))+(P.charges i y-P.charges i x) from by
  have hg:=P.grLip i hi hx hy
  rw[absOfNN (sub_nonneg.mpr hxy)] at hg
  change |(P.n*P.graph i y+∑ j∈P.labels,P.alpha j (P.site i y)) -
    (P.n*P.graph i x+∑ j∈P.labels,P.alpha j (P.site i x))|<=_
  rw[add_sub_add_comm,←mul_sub,←sum_sub_distrib,charges,charges,←sum_sub_distrib]
  apply(abs_add_le _ _).trans
  rw[abs_mul,absOfNN P.nNn]
  exact add_le_add (mulLeL hg P.nNn)
   ((abs_sum_le_sum_abs _ _).trans (sumLe fun _ hj=>P.alphaVariation hi hj hx hy hxy)))]
lemma budgetBd(i:E2) (x:ℝ) (hx:|x|<=1):
  |P.budget i x|<=(drift L+8*L+4)*P.n:=by
 have hl:=P.LPos
 have h₀:0<=drift L:=by unfold drift;positivity
 have hn:=P.nNn
 unfold budget
 apply(abs_add_le _ _).trans
 rw[abs_mul,absOfNN (show 0<=(drift L+4*L)*P.n by positivity),
  absOfNN (mulNN (show 0<=L+1 by positivity) (P.chargesBds i x).1)]
 linarith[(mul_le_of_le_one_right (show 0<=(drift L+4*L)*P.n by positivity) hx),mulLeL (P.chargesBds i x).2
  (show 0<=L+1 by positivity)]
end GPatch
end
section
abbrev Idx:=ℤ×ℤ
def box(p:Idx) (k:ℕ):Fset Idx:=
 Icc (p.1-k) (p.1+k) ×ˢ Icc (p.2-k) (p.2+k)
lemma memBox{p q:Idx}{k:ℕ}:q∈box p k ↔
   (p.1-↑k<=q.1∧q.1<=p.1+↑k)∧(p.2-↑k<=q.2∧q.2<=p.2+↑k):=by simp[box,mem_product,mem_Icc]
lemma memBoxComm{p q:Idx}{k:ℕ}:p∈box q k↔q∈box p k:=by
 rw[memBox,memBox]
 omega
lemma memBoxAdd{p q r:Idx}{j k:ℕ}(h:p∈box q j)(h':q∈box r k):
  p∈box r (j+k):=by
 rw[memBox] at h h' ⊢
 omega
lemma boxMono{p:Idx}{j k:ℕ}(h:j<=k):box p j⊆box p k:=by
 intro q hq
 rw[memBox] at hq ⊢
 omega
lemma cardBox(p:Idx)(k:ℕ):(box p k).card=(2*k+1)^2:=by
 rw[box,card_product,Int.card_Icc,Int.card_Icc,sq]
 congr 1 <;> omega
lemma gapComm(p q:R2):gap p q=gap q p:=by rw[gap,gap,absSubC q.1,absSubC q.2]
lemma gapTriangle(p q r:R2):gap p r<=gap p q+gap q r:=by
 unfold gap
 linarith[abs_sub_le r.1 q.1 p.1,abs_sub_le r.2 q.2 p.2]
lemma gapFst(p q:R2):|q.1-p.1|<=gap p q:=leAddNNR (absNN _)
lemma gapSnd(p q:R2):|q.2-p.2|<=gap p q:=leAddNNL (absNN _)
def lat(h:ℝ)(p:Idx):R2:=(h*p.1,h*p.2)
def cell(h:ℝ)(p:R2):Idx:=(⌊p.1/h⌋,⌊p.2/h⌋)
lemma floorClose{x y:ℝ}(he:⌊x⌋=⌊y⌋):|y-x|<1:=by
 have ha:=Int.floor_le x
 have hb:=Int.lt_floor_add_one x
 rw[he] at ha hb
 exact abs_lt.mpr ⟨by linarith[hb,Int.floor_le y],
  by linarith[ha,Int.lt_floor_add_one y]⟩
lemma floorCell{h:ℝ}(hh:0<h){x y:ℝ}(he:⌊x/h⌋=⌊y/h⌋):
  |y-x|<h:=by
 have ht:=floorClose he
 rw[←sub_div,abs_div,absOfPos hh,div_lt_iff₀ hh,one_mul] at ht
 exact ht
lemma cellGap{h:ℝ}(hh:0<h){p q:R2}(he:cell h p=cell h q):
  gap p q<2*h:=by
 obtain⟨h₁,h₂⟩:=Prod.mk.inj he
 unfold gap
 linarith[floorCell hh h₁,floorCell hh h₂]
lemma cellErr{h:ℝ}(hh:0<h)(p:R2):
  gap (lat h (cell h p)) p<2*h:=by
 apply cellGap hh
 simp[lat,cell,mul_div_cancel_left₀ _ hh.ne',Int.floor_intCast]
lemma memBoxOfGap{h:ℝ} (hh:0 < h) {p q:Idx} {r:ℝ}
  (hn:gap (lat h p) (lat h q) <= r):
  q ∈ box p ⌈r/h⌉₊:=by
 have aux (i j:ℤ) (he:|h * j - h * i| <= r):
   i-(⌈r/h⌉₊:ℤ) <= j ∧ j <= i+(⌈r/h⌉₊:ℤ):=by
  rw[←mul_sub,abs_mul,absOfPos hh] at he
  let⟨h₁,h₂⟩:=abs_le.mp (((le_div_iff₀' hh).mpr he).trans (Nat.le_ceil _))
  exact⟨by exact_mod_cast (show(i:ℝ) - ↑⌈r/h⌉₊ <= ↑j by linarith),
   by exact_mod_cast (show(j:ℝ) <= ↑i + ↑⌈r/h⌉₊ by linarith)⟩
 exact memBox.mpr ⟨aux _ _ ((gapFst _ _).trans hn),aux _ _ ((gapSnd _ _).trans hn)⟩
lemma cardOfDiameter{h:ℝ} (hh:0<h) {S:Fset Idx} {r:ℝ}
  (hn:∀p∈S,∀q∈S,gap (lat h p) (lat h q)<=r):
  S.card<=(2*⌈r/h⌉₊+1)^2:=by
 rcases S.eq_empty_or_nonempty with he | ⟨p,hp⟩
 ·simp[he]
 ·rw[←cardBox p]
  exact cardLe (fun q hq=>memBoxOfGap hh (hn p hp q hq))
namespace GPatch
variable{F:Fam}{L a:ℝ}(P:GPatch F L a)
def siteIdx(z:E2):Idx:=cell (sep L a/2) (P.rank (P.loc z))
lemma siteIdxInj:Set.InjOn P.siteIdx ↑F.ctrs:=by
 intro x hx y hy he
 by_contra hne
 have hlt:=cellGap (half_pos P.sepPos) he
 rw[mul_div_cancel₀ _ (by norm_num:(2:ℝ)≠0)] at hlt
 exact(P.sepd hx hy hne).not_gt hlt
def outer(L a:ℝ):ℕ:=⌈(drift L+2*L+1)/(sep L a/2)⌉₊+2
lemma siteIdxMem{z:E2} (hz:z∈F.ctrs):
  P.siteIdx z∈box (0,0) (outer L a*P.labels.card):=by
 let h:=sep L a/2
 have hh:0<h:=half_pos P.sepPos
 let u:=P.rank (P.loc z)
 have he:=cellErr hh u
 rw[gapComm] at he
 have h₀:lat h (0,0)=(0,0):=by simp[lat]
 have hb:gap (lat h (0,0)) (lat h (P.siteIdx z)) <=
   (drift L+2*L+1)*P.n+2*h:=by
  rw[h₀]
  exact(gapTriangle _ u _).trans (add_le_add ((by
   simp only[gap,sub_zero]
   linarith only[P.rankXBd (p:=P.loc z) (P.horiz z hz),
    P.rankYBd (p:=P.loc z) (P.locHt hz)])) he.le)
 apply boxMono _ (memBoxOfGap hh hb)
 apply Nat.ceil_le.mpr
 rw[div_le_iff₀ hh]
 have h₁:=(div_le_iff₀ hh).mp (Nat.le_ceil ((drift L+2*L+1)/h))
 have h₂:=mulLeR h₁ P.nNn
 have h₃:=mulLeR (P.nOne hz) hh.le
 unfold outer
 push_cast
 change _<=(↑⌈(drift L+2*L+1)/h⌉₊+2)*P.n*h
 linarith only[h₂,h₃]
end GPatch
end
end
namespace GPatch
variable{F:Fam}{L a:ℝ}(P:GPatch F L a)
def near(h r:ℝ) (i:E2) (q:Idx):Prop:=
 ∃x:ℝ,|x|<=1∧gap (lat h q) (P.track i x)<=r
def nearBin(h r:ℝ) (i:E2) (b:ℤ) (q:Idx):Prop:=
 ∃x:ℝ,|x|<=1∧gap (lat h q) (P.track i x)<=r∧⌊P.budget i x⌋=b
lemma sameBin{i:E2} (hi:i∈P.labels) {x y:ℝ} (hx:|x|<=1) (hy:|y|<=1)
  (he:⌊P.budget i x⌋=⌊P.budget i y⌋):gap (P.track i x) (P.track i y)<=1:=by
 rcases le_total x y with hxy | hyx
 ·exact(P.trackVariation hi hx hy hxy).trans ((le_abs_self _).trans (floorClose he).le)
 ·rw[gapComm]
  exact(P.trackVariation hi hy hx hyx).trans ((le_abs_self _).trans (floorClose he.symm).le)
def cap(L:ℝ):ℕ:=⌈drift L+8*L+4⌉₊
def bins:Fset ℤ:=
 Icc (-((cap L*P.labels.card:ℕ):ℤ)) (cap L*P.labels.card:ℕ)
lemma budgetMem(i:E2){x:ℝ}(hx:|x|<=1):⌊P.budget i x⌋∈P.bins:=by
 have hb:|P.budget i x|<=((cap L*P.labels.card:ℕ):ℝ):=by
  rw[Nat.cast_mul]
  exact(P.budgetBd i _ hx).trans (mulLeR (Nat.le_ceil (drift L+8*L+4)) P.nNn)
 obtain⟨hl,hu⟩:=abs_le.mp hb
 rw[bins,mem_Icc,Int.le_floor]
 refine⟨by push_cast at *;exact hl,?_⟩
 exact_mod_cast ((Int.floor_le _).trans hu)
lemma cardBins(i:E2)(hi:i∈P.labels):
  P.bins.card<=(2*cap L+1)*P.labels.card:=by
 have hpos:=card_pos.mpr (show P.labels.Nonempty from⟨i,hi⟩)
 rw[bins,Int.card_Icc,add_mul,one_mul,mul_assoc]
 omega
def cntBd(L h r:ℝ):ℕ:=(2*cap L+1)*(2*⌈(2*r+1)/h⌉₊+1)^2
lemma nearCnt{h:ℝ} (hh:0<h) (r:ℝ) (i:E2) (hi:i∈P.labels)
  (T:Fset Idx):
  (T.filter (P.near h r i)).card<=cntBd L h r*P.labels.card:=by
 have hs:T.filter (P.near h r i)⊆P.bins.biUnion fun b=>T.filter (P.nearBin h r i b):=by
  intro q hq
  obtain⟨hq,x,hx,hg⟩:=memFilt.mp hq
  exact mem_biUnion.mpr ⟨_,P.budgetMem i hx,memFilt.mpr ⟨hq,x,hx,hg,rfl⟩⟩
 apply(cardLe hs).trans
 apply card_biUnion_le.trans
 calc
  _<=∑ _b∈P.bins,(2*⌈(2*r+1)/h⌉₊+1)^2:=by
   apply sumLe
   intro b _
   apply cardOfDiameter hh
   intro p hp q hq
   exact (by
    obtain⟨x,hx,h₁,he⟩:=(memFilt.mp hp).2
    obtain⟨y,hy,h₂,he'⟩:=(memFilt.mp hq).2
    rw[gapComm] at h₂
    have hb:=P.sameBin hi hx hy (he.trans he'.symm)
    linarith only[h₁,h₂,hb,gapTriangle (lat h p) (P.track i x) (P.track i y),
     gapTriangle (lat h p) (P.track i y) (lat h q)])
  _<=_:=by
   rw[sum_const,smEqMul,cntBd]
   have ht:=Nat.mul_le_mul_right ((2*⌈(2*r+1)/h⌉₊+1)^2) (P.cardBins i hi)
   exact ht.trans (le_of_eq (by ring))
def visible(h r:ℝ)(q:Idx):ℕ:=(P.labels.filter fun i=>P.near h r i q).card
lemma sumVisible{h:ℝ}(hh:0<h)(r:ℝ)(T:Fset Idx):
  ∑ q∈T,P.visible h r q<=cntBd L h r*P.labels.card^2:=by
 simp only[visible,card_filter]
 rw[sum_comm]
 calc
  _<=∑ _i∈P.labels,cntBd L h r*P.labels.card:=by
   apply sumLe
   intro i hi
   simpa only[card_filter] using P.nearCnt hh r i hi T
  _=_:=by rw[sum_const,smEqMul];ring
end GPatch
abbrev Flag(F:Fam):=↥F.ctrs×F3
def lab{F:Fam}(f:Flag F):E2:=port F f.2 f.1
lemma cardFlgs(F:Fam):Fintype.card (Flag F)=F.ctrs.card*3:=by simp[Flag]
namespace GPatch
variable{F:Fam}{L a:ℝ}(P:GPatch F L a)
def absX(f:Flag F):ℝ:=(P.loc f.1).1
def flagRank(f:Flag F):R2:=P.rank (P.loc f.1)
lemma flag_label(f:Flag F):lab f∈P.labels:=(P.thru _ f.1.2 f.2).1
lemma flagHit(f:Flag F):P.graph (lab f) (P.absX f)=(P.loc f.1).2:=
 (P.thru _ f.1.2 f.2).2
lemma flagBd(f:Flag F):|P.absX f|<=1:=P.horiz _ f.1.2
lemma flagTrack(f:Flag F):P.track (lab f) (P.absX f)=P.flagRank f:=by
 change P.rank (P.site (port F f.2 f.1) (P.loc f.1).1)=_
 rw[P.sitePort f.1.2]
 rfl
lemma flgsEq{f g:Flag F} (he:lab f=lab g) (hx:P.absX f=P.absX g):
  f=g:=by
 have ht:=P.flagHit f
 rw[he,hx] at ht
 apply Prod.ext (Subtype.ext (P.inj f.1.2 g.1.2 (Prod.ext hx (ht.symm.trans (P.flagHit g)))))
 by_contra hn
 have h:=P.transverse _ f.1.2 _ g.1.2 f.2 g.2 hn
 change a<=|P.slp (lab f) (P.absX f)-P.slp (lab g) (P.absX g)| at h
 rw[he,hx,sub_self,abs_zero] at h
 exact P.pos.not_ge h
def xs(i:E2):Fset ℝ:=(univ.filter fun f:Flag F=>lab f=i).image P.absX
lemma memXs{i:E2}{x:ℝ}:x∈P.xs i↔∃f:Flag F,lab f=i∧P.absX f=x:=by simp[xs]
lemma absXMem(f:Flag F):P.absX f∈P.xs (lab f):=P.memXs.mpr ⟨f,rfl,rfl⟩
abbrev Slot:=Σ i:↥P.labels,Fin (P.xs i).card
def slotX(s:P.Slot):ℝ:=((P.xs s.1).orderEmbOfFin rfl) s.2
def slotOf(f:Flag F):P.Slot:=⟨⟨lab f,P.flag_label f⟩,
  ((P.xs (lab f)).orderIsoOfFin rfl).symm ⟨P.absX f,P.absXMem f⟩⟩
lemma slotLab(f:Flag F):(P.slotOf f).1.val=lab f:=rfl
lemma slotAbsX(f:Flag F):P.slotX (P.slotOf f)=P.absX f:=by exact congrArg Subtype.val (((P.xs (lab f)).orderIsoOfFin rfl).apply_symm_apply
  ⟨P.absX f,P.absXMem f⟩)
lemma slotExt{s t:P.Slot}(hi:s.1.val=t.1.val)(hx:P.slotX s=P.slotX t):
  s=t:=by
 let⟨i,s⟩:=s
 let⟨j,t⟩:=t
 have he:i=j:=Subtype.ext hi
 subst j
 have:=((P.xs i).orderEmbOfFin rfl).injective hx
 exact congrArg (Sigma.mk i) this
lemma slotBijective:Function.Bijective P.slotOf:=by
 constructor
 ·intro f g h
  apply P.flgsEq
  ·exact congrArg (fun s:P.Slot=>s.1.val) h
  ·rw[←P.slotAbsX f,←P.slotAbsX g,h]
 ·intro s
  let⟨f,hi,hx⟩:=P.memXs.mp ((P.xs s.1).orderEmbOfFin_mem rfl s.2)
  exact⟨f,P.slotExt hi ((P.slotAbsX f).trans hx)⟩
def rowOrder:Flag F ≃ P.Slot:=Equiv.ofBijective P.slotOf P.slotBijective
def shiftSls:Equiv.Perm P.Slot:=Equiv.sigmaCongrRight
 (fun i:↥P.labels=>finRotate (P.xs i).card)
def succFlag:Equiv.Perm (Flag F):=P.rowOrder.trans (P.shiftSls.trans P.rowOrder.symm)
lemma succSlot(f:Flag F):P.slotOf (P.succFlag f)=P.shiftSls (P.slotOf f):=P.rowOrder.apply_symm_apply (P.shiftSls (P.rowOrder f))
lemma succLab(f:Flag F):lab (P.succFlag f)=lab f:=by
 rw[←P.slotLab,P.succSlot]
 rfl
def ord(f:Flag F):ℕ:=(P.slotOf f).2.val
lemma ordLtIff{f g:Flag F}(he:lab f=lab g):
  P.ord f<P.ord g↔P.absX f<P.absX g:=by
 rw[←P.slotAbsX f,←P.slotAbsX g]
 have h:(P.slotOf f).1=(P.slotOf g).1:=Subtype.ext he
 unfold ord
 generalize P.slotOf f=a₁ at h ⊢
 generalize P.slotOf g=a₂ at h ⊢
 let⟨i,k⟩:=a₁
 let⟨j,l⟩:=a₂
 change i=j at h
 subst j
 exact((P.xs i).orderEmbOfFin rfl).lt_iff_lt.symm
lemma ordInj{f g:Flag F} (he:lab f=lab g)
  (hx:P.ord f=P.ord g):f=g:=by
 apply P.flgsEq he
 exact le_antisymm (not_lt.mp (((P.ordLtIff he.symm).not).mp (by omega))) (not_lt.mp (((P.ordLtIff he).not).mp (by omega)))
def closing:Fset (Flag F):=univ.filter fun f=>P.ord f+1=(P.xs (lab f)).card
lemma memClosing{f:Flag F}:f∈P.closing↔P.ord f+1=(P.xs (lab f)).card:=by simp[closing]
lemma closingBd:P.closing.card<=P.labels.card:=by
 apply card_le_card_of_injOn lab (fun f _=>P.flag_label f)
 intro f hf g hg he
 have h₁:=P.memClosing.mp hf
 have h₂:=P.memClosing.mp hg
 rw[he] at h₁
 exact P.ordInj he (by omega)
lemma nextIdx{n:ℕ}(i:Fin n)(h:i.val+1≠n):
  (finRotate n i).val=i.val+1:=by
 cases n with
 | zero=>exact Fin.elim0 i
 | succ n =>
  rw[finRotate_apply,Fin.val_add_one,if_neg (by
   intro hi
   apply h
   rw[hi]
   rfl)]
lemma nextOrd{f:Flag F}(h:f∉P.closing):
  P.ord (P.succFlag f)=P.ord f+1:=by
 rw[P.memClosing] at h
 unfold ord
 rw[P.succSlot]
 exact nextIdx (P.slotOf f).2 h
lemma nextLt{f:Flag F}(h:f∉P.closing):
  P.absX f<P.absX (P.succFlag f):=by
 rw[←P.ordLtIff (P.succLab f).symm,P.nextOrd h]
 omega
def credit(f:Flag F):ℝ:=P.budget (lab f) (P.absX f)
lemma creditBd(f:Flag F):|P.credit f|<=(drift L+8*L+4)*P.n:=P.budgetBd _ _ (P.flagBd f)
lemma flagGap{f g:Flag F} (he:lab f=lab g) (hx:P.absX f<=P.absX g):
  gap (P.flagRank f) (P.flagRank g)<=P.credit g-P.credit f:=by
 rw[←P.flagTrack f,←P.flagTrack g,credit,credit,he]
 exact P.trackVariation (P.flag_label g) (P.flagBd _) (P.flagBd _) hx
lemma flagDist{f g:Flag F} (he:lab f=lab g):
  gap (P.flagRank f) (P.flagRank g)<=2*(drift L+8*L+4)*P.n:=by
 rcases le_total (P.absX f) (P.absX g) with h | h
 ·have hb:=(P.flagGap he h).trans (le_abs_self _)
  linarith[hb,abs_sub (P.credit g) (P.credit f),P.creditBd g,P.creditBd f]
 ·rw[gapComm]
  linarith[((P.flagGap he.symm h).trans (le_abs_self _)),abs_sub (P.credit f) (P.credit g),P.creditBd f,P.creditBd g]
def linkCost(f:Flag F):ℝ:=gap (P.flagRank f) (P.flagRank (P.succFlag f))
lemma linkCharge(f:Flag F):P.linkCost f <=
  P.credit (P.succFlag f)-P.credit f +
   if f∈P.closing then 4*(drift L+8*L+4)*P.n else 0:=by
 unfold linkCost
 split
 next =>
  linarith[P.flagDist (P.succLab f).symm,(abs_le.mp (P.creditBd f)).2,
   (abs_le.mp (P.creditBd (P.succFlag f))).1]
 next h =>
  rw[add_zero]
  exact P.flagGap (P.succLab f).symm (P.nextLt h).le
lemma sumLinkCost:
  ∑ f:Flag F,P.linkCost f<=4*(drift L+8*L+4)*P.n^2:=by
 apply(sumLe (s:=univ) (fun f _=>P.linkCharge f)).trans
 rw[sum_add_distrib,sum_sub_distrib,Equiv.sum_comp P.succFlag P.credit,sub_self,zero_add,
  ←sum_filter]
 simp
 have hl:=P.LPos
 have hd:0<=drift L:=by unfold drift;positivity
 have hn:=P.nNn
 have hc:(P.closing.card:ℝ)<=P.n:=Nat.cast_le.mpr P.closingBd
 apply(mulLeR hc (by positivity)).trans
 exact le_of_eq (by ring)
def projected(f:Flag F):ℝ:=P.along (lab f) (P.loc f.1)
lemma projectedStep{f:Flag F}(h:f∉P.closing):
  sep L a<=P.projected (P.succFlag f)-P.projected f:=by
 have he:=P.flagHit (P.succFlag f)
 rw[P.succLab] at he
 rw[projected,projected,P.succLab]
 exact P.viaStep _ (P.flag_label f) f.1.2 (P.succFlag f).1.2 (P.flagHit f) he (P.nextLt h)
lemma walk(f:Flag F)(k:ℕ)(hk:P.ord f+k<(P.xs (lab f)).card):
  let g:=(P.succFlag^k) f
  lab g=lab f∧P.ord g=P.ord f+k ∧
   k*sep L a<=P.projected g-P.projected f:=by
 induction k with
 | zero=>simp
 | succ k ih =>
  let g:=(P.succFlag^k) f
  obtain⟨hl,ho,hp⟩:=ih (by omega)
  have h:g∉P.closing:=by
   rw[P.memClosing,hl,ho]
   omega
  rw[pow_succ',Equiv.Perm.mul_apply]
  refine⟨(P.succLab _).trans hl,?_,?_⟩
  ·rw[P.nextOrd h,ho]
   omega
  ·rw[Nat.cast_succ]
   have hs:=P.projectedStep h
   unfold g at hs
   linarith[hs,hp]
section
variable{f g:Flag F}(he:lab f=lab g)
include f g he
lemma walkTo (ho:P.ord f<=P.ord g):
  (P.succFlag^(P.ord g-P.ord f)) f=g ∧
  ((P.ord g-P.ord f:ℕ):ℝ)*sep L a<=P.projected g-P.projected f:=by
 have hk:P.ord g<(P.xs (lab g)).card:=(P.slotOf g).2.isLt
 rw[←he] at hk
 obtain⟨hl,hi,hstep⟩:=P.walk f (P.ord g-P.ord f) (by omega)
 have he':=P.ordInj (hl.trans he) (show
   P.ord ((P.succFlag^(P.ord g-P.ord f)) f)=P.ord g by omega)
 rw[he'] at hstep
 exact⟨he',hstep⟩
lemma ordBd:
  ((P.ord g-P.ord f:ℕ):ℝ)*sep L a <=
  (L+2*L*(L+1))*gap (P.flagRank f) (P.flagRank g):=by
 rcases le_total (P.ord f) (P.ord g) with ho | ho
 ·apply(P.walkTo he ho).2.trans
  apply(le_abs_self _).trans
  rw[projected,projected,he]
  exact P.viaLip _ (P.flag_label g) _ _ (P.horiz _ f.1.2)
   (P.horiz _ g.1.2) (P.locHt g.1.2)
 ·rw[Nat.sub_eq_zero_of_le ho,Nat.cast_zero,zero_mul]
  have:=P.LPos
  exact mulNN (by positivity) (gapNn _ _)
lemma directedStep
  (hx:P.absX f<P.absX g):
  sep L a<=(P.flagRank g).1-(P.flagRank f).1 +
   P.slp (lab f) (P.absX f)*((P.flagRank g).2-(P.flagRank f).2):=by
 have hl:=P.LPos
 have hm:=P.mkStrong f.1.2 _ (P.horiz _ g.1.2)
 have h₀:|(P.flagRank g).2-(P.flagRank f).2|<=2*((L+1)*P.n):=
  (abs_sub _ _).trans (by
   have h₁:=P.rankYBd (p:=P.loc f.1) (P.locHt f.1.2)
   have h₂:=P.rankYBd (p:=P.loc g.1) (P.locHt g.1.2)
   unfold flagRank
   linarith only[h₁,h₂])
 have ht:=by
  have hh:=P.flagHit g
  rw[←he] at hh
  have hb:=P.taylor _ (P.flag_label f) _ _ (P.flagBd f) (P.flagBd g)
  rwa[P.flagHit f,hh] at hb
 have hp:=mul_le_mul h₀ ht (absNN _) (by have:=P.nNn;positivity)
 rw[←abs_mul] at hp
 have hd:0<=drift L-3*L-2*(L+1)*L:=by
  unfold drift
  nlinarith[sqNN L]
 have hg:=mulLeL ((le_abs_self _).trans
  (gapFst (P.loc f.1) (P.loc g.1))) P.sepPos.le
 have he':=mulNN (mulNN hd P.nNn) (sqNN (P.absX g-P.absX f))
 apply le_of_mul_le_mul_right _ (sub_pos.mpr hx)
 unfold chord at hm
 unfold flagRank absX at hp he' ⊢
 linarith only[hm,(abs_le.mp hp).2,hg,he']
end
end GPatch
end RC.FR
end
open Filter Topology
open scoped Classical BigOperators
namespace RC.FR
namespace Arrays
open Average
variable{Ω:ℕ->Type*}[∀n,FinT (Ω n)]{π:Perms Ω}
  {f g:Vals Ω}{M:ℝ}
def cut(f:Vals Ω)(j:ℕ):Vals Ω:=fun n x=>if |f n x|<=j then f n x else 0
omit [∀n,FinT (Ω n)] in
lemma cutBdd(f:Vals Ω)(j:ℕ):Bdd (cut f j) j:=by
 intro n x
 unfold cut
 split
 ·assumption
 ·simp
lemma massCutLe(f:Vals Ω)(j n:ℕ):mass (cut f j) n<=mass f n:=by
 apply expect_le_expect
 intro x _
 unfold cut
 split
 ·exact le_rfl
 ·rw[abs_zero]
  exact absNN _
lemma diffCut(f:Vals Ω) {j k:ℕ} (hj:j<=k) (n:ℕ):
  diff (cut f j) (cut f k) n=mass (cut f k) n-mass (cut f j) n:=by
 unfold mass
 rw[←expect_sub_distrib]
 apply expect_congr rfl
 intro x _
 have h:(j:ℝ)<=k:=by exact_mod_cast hj
 by_cases hx:|f n x|<=j
 ·simp[cut,if_pos hx,if_pos (hx.trans h),sub_self,abs_zero]
 ·simp[cut,if_neg hx,zero_sub,abs_neg,abs_zero,sub_zero]
lemma cutCoherent(hf:∀n,mass f n<=M):Coherent (cut f):=by
 let c:=fun j=>lim (mass (cut f j))
 have hc (j):LimF (mass (cut f j)) U (𝓝 (c j)):=
  limNn (massNn _) fun n=>(massCutLe f j n).trans (hf n)
 have hc' (j):c j<=M:=le_of_tendsto (hc j)
  (.of_forall fun n=>(massCutLe f j n).trans (hf n))
 have hcM:BddAbove (Set.range c):=⟨M,by rintro _ ⟨j,rfl⟩;exact hc' _⟩
 intro ε hε
 obtain⟨_,⟨K,rfl⟩,hK⟩:=exists_lt_of_lt_csSup (Set.range_nonempty c)
  (sub_lt_self _ (half_pos hε):sSup (Set.range c)-ε/2<_)
 have hnear (j:ℕ) (hj:K<=j):∀ᶠ n in U,diff (cut f K) (cut f j) n<=ε/2:=by
  have hcj:=le_csSup hcM (Set.mem_range_self j (f:=c))
  have hj':c j-c K<ε/2:=by linarith
  filter_upwards[(limOrder.mp ((hc j).sub (hc K))).2 _ hj'] with n hn
  rw[diffCut f hj]
  exact hn.le
 refine⟨K,?_⟩
 intro j hj k hk
 filter_upwards[hnear j hj,hnear k hk] with n hn hn'
 rw[diffComm] at hn
 linarith[hn,hn',diffTriangle (cut f j) (cut f K) (cut f k) n]
lemma Coherent.projected{F G:ℕ->Vals Ω} (h:Coherent F)
  (hp:∀j,Projects π (F j) (G j)):Coherent G:=by
 intro ε hε
 obtain⟨K,hK⟩:=h _ (half_pos hε)
 refine⟨K,?_⟩
 intro j hj k hk
 filter_upwards[hK j hj k hk,(hp j).contraction (hp k) (half_pos hε)] with n hn hn'
 linarith
lemma massShifts(π:Perms Ω)(f:Vals Ω)(m n:ℕ):
  mass (shifts π f m) n<=mass f n:=by
 rcases Nat.eq_zero_or_pos m with rfl | hm
 ·simp only[mass,shifts,shift_zero,abs_zero]
  exact expect_le_expect fun _ _=>absNN _
 ·exact shift_L1 (π n) hm (f n)
lemma freqFour{α:Type*}[FinT α]{p a b c d:α->Prop}
  (h:∀x,p x->a x∨b x∨c x∨d x):
  freq p<=freq a+(freq b+(freq c+freq d)):=by
 apply(freqMono h).trans
 apply(freqOr a _).trans
 apply add_le_add le_rfl
 apply(freqOr b _).trans
 exact add_le_add le_rfl (freqOr _ _)
lemma freqDiffLe(f g:Vals Ω) (n:ℕ) {ε:ℝ} (hε:0 < ε):
  freq (fun x => ε < |f n x - g n x|) <= diff f g n / ε:=
 freqMarkov hε (fun _ => absNN _) (fun _ hx => hx.le)
lemma freqPerm{α:Type*}[FinT α](π:Equiv.Perm α)(p:α->Prop):freq (fun x=>p (π x))=freq p:=permMean π (fun x=>gate (p x))
lemma Profile.pullback{F:ℕ ->Vals Ω} (h:Profile F g) (hi:Inv π g):
  Profile (fun j => act π (F j)) g:=by
 intro ε hε δ hδ
 obtain⟨m,hm⟩:=h _ (half_pos hε) _ (half_pos hδ)
 refine⟨m,?_⟩
 intro k
 filter_upwards[hm k,Near.eventually hi (show 0 < δ/2*(ε/2) by positivity)] with n hn hn'
 let a:=fun x => ∃j,m <= j ∧ j <= k ∧ ε/2 < |F j n x - g n x|
 let b:=fun x => ε/2 < |act π g n x - g n x|
 have h₁:freq (fun x => a (π n x)) <= δ/2:=by rw[freqPerm];exact hn
 apply le_trans _ (show freq (fun x => a (π n x) ∨ b x) <= δ from
  (freqOr _ _).trans ((add_le_add h₁ ((freqDiffLe _ _ _ (half_pos hε)).trans
   ((div_le_iff₀ (half_pos hε)).mpr hn'))).trans (by linarith)))
 apply freqMono
 rintro x ⟨j,hj,hj',hx⟩
 by_cases hb:b x
 ·exact .inr hb
 ·refine .inl ⟨j,hj,hj',?_⟩
  have hh:=abs_sub_le (act π (F j) n x) (act π g n x) (g n x)
  unfold b at hb
  unfold act at hx hh hb
  linarith[hx,hh,hb]
lemma Profile.cutLim{G:ℕ ->Vals Ω} (hf:∀n,mass f n <= M)
  (hp:∀j,Profile (shifts π (cut f j)) (G j)) (hg:Approaches G g):
  Profile (shifts π f) g:=by
 intro ε hε δ hδ
 let e:=ε/4
 let d:=δ/4
 have he:0 < e:=by unfold e;positivity
 have hd:0 < d:=by unfold d;positivity
 have hde:0 < d*e:=by positivity
 obtain⟨K,hK⟩:=cutCoherent hf _ hde
 obtain⟨H,hH,hHK⟩:=((hg _ hde).and (evGe K)).exists
 obtain⟨m,hm⟩:=hp H e he d hd
 refine⟨m,?_⟩
 intro k
 have htend:LimF (fun J:ℕ => M/J) atTop (𝓝 0):=
  natLim.const_div_atTop _
 have htend':=htend.const_mul (k:ℝ)
 rw[mul_zero] at htend'
 obtain⟨J,hJ,hJK,hJ0⟩:=(((limOrder.mp htend').2 _ hd).and
  ((evGe K).and (evGt 0))).exists
 have hJ':(0:ℝ) < J:=by exact_mod_cast hJ0
 filter_upwards[hm k,hH,hK H hHK J hJK] with n hn hn' hn''
 let a:=fun x => ∃j,m <= j ∧ j <= k ∧ e < |shifts π (cut f H) j n x - G H n x|
 let b:=fun x => e < |G H n x - g n x|
 let D:=fun x => |cut f H n x - cut f J n x|
 let c:=fun x => e < maximal (π n) k D x
 let w:=fun x=>(J:ℝ) < |f n x|
 let z:=fun x => ∃j ∈ range k,w (((π n) ^ j) x)
 have ha:freq a <= d:=hn
 have hb:freq b <= d:=(freqDiffLe _ _ _ he).trans ((div_le_iff₀ he).mpr hn')
 have hc:freq c <= d:=
  (freqMaximal (π n) k he (fun x => absNN _)).trans ((div_le_iff₀ he).mpr hn'')
 have hw:freq w <= M/J:=(freqMarkov hJ' (fun x => absNN (f n x))
  (fun _ hx => hx.le)).trans (divLeR (hf n) hJ'.le)
 have hz:freq z <= d:=(freqIterates (π n) k w).trans
  ((mulLeL hw (Nat.cast_nonneg _)).trans hJ.le)
 apply le_trans _ (show freq a+(freq b+(freq c + freq z)) <= δ from
  (add_le_add ha (add_le_add hb (add_le_add hc hz))).trans (by unfold d;linarith))
 apply freqFour
 rintro x ⟨j,hj,hj',hx⟩
 by_cases h:z x
 ·exact .inr (.inr (.inr h))
 have heq:shifts π f j n x = shifts π (cut f J) j n x:=by
  apply expect_congr rfl
  intro i hi
  have hw':¬w (((π n) ^ i) x):=
   fun h' => h ⟨i,mem_range.mpr ((mem_range.mp hi).trans_le hj'),h'⟩
  exact(if_pos (le_of_not_gt hw')).symm
 by_cases h':c x
 ·exact .inr (.inr (.inl h'))
 by_cases h'':b x
 ·exact .inr (.inl h'')
 refine .inl ⟨j,hj,hj',?_⟩
 have h₁:|shifts π (cut f H) j n x - shifts π (cut f J) j n x| <= e:=by
  unfold shifts
  rw[←shiftSub]
  exact(shiftAbsLe _ _ _ _).trans ((leMaximal (π n) hj' D x).trans (le_of_not_gt h'))
 have h₂:|G H n x - g n x| <= e:=le_of_not_gt h''
 rw[heq] at hx
 rw[absSubC] at h₁
 have hu:=abs_sub_le (shifts π (cut f J) j n x) (shifts π (cut f H) j n x) (g n x)
 have hv:=abs_sub_le (shifts π (cut f H) j n x) (G H n x) (g n x)
 unfold e at h₁ h₂ ⊢
 linarith only[hx,h₁,h₂,hu,hv,hε]
structure Spd(π:Perms Ω) (f w:Vals Ω):Prop where
 constant:Inv π w
 forward:Profile (shifts π f) w
 backward:Profile (fun j=>act (inv π) (shifts (inv π) f j)) w
lemma spdEx[∀n,Nonempty (Ω n)] (π:Perms Ω) (hf:∀n,mass f n<=M):
  ∃w:Vals Ω,Spd π f w∧∀n,mass w n<=M:=by
 choose ν _ hν using fun j=>(cutBdd f j).project π
 let G:=fun j n=>shifts π (cut f j) (ν j n) n
 have hp (j):Projects π (cut f j) (G j):=hν j
 have hb (j):Bdd (G j) j:=
  fun n=>(cutBdd f j).average (by positivity) π (ν j n) n
 have hi (j):Inv π (G j):=(hp j).invariant (cutBdd f j)
 obtain⟨μ,_,hμ⟩:=((cutCoherent hf).projected hp).exists
 have hw:=hμ.invariant hi
 refine⟨_,⟨hw,Profile.cutLim hf ?_ hμ,Profile.pullback (Profile.cutLim hf ?_ hμ)
  hw.inverse⟩,?_⟩
 ·intro j
  exact((hp j).controlled (cutBdd f j) (hb j)).profile
 ·intro j
  exact(((hp j).inverse (hi j)).controlled (cutBdd f j) (hb j)).profile
 ·intro n
  exact(massShifts π (cut f (μ n)) (ν (μ n) n) n).trans
   ((massCutLe f (μ n) n).trans (hf n))
def increment(π:Perms Ω)(u:Vals Ω):Vals Ω:=fun n x=>u n (π n x)-u n x
def forwardSl(π:Perms Ω)(u:Vals Ω)(j:ℕ):Vals Ω:=fun n x=>(u n (((π n)^j) x)-u n x)/j
def backwardSl(π:Perms Ω)(u:Vals Ω)(j:ℕ):Vals Ω:=fun n x=>(u n x-u n ((((π n)⁻¹)^j) x))/j
omit [∀n,FinT (Ω n)] in
lemma forwardTelescope(π:Perms Ω)(u:Vals Ω):
  shifts π (increment π u)=forwardSl π u:=by
 funext j n x
 rw[shifts,shiftDef,forwardSl]
 apply congrArg (·/(j:ℝ))
 simpa[pow_succ',Equiv.Perm.mul_apply,pow_zero,Equiv.Perm.one_apply,increment] using (Finset.sum_range_sub (fun i=>u n (((π n)^i) x)) j)
omit [∀n,FinT (Ω n)] in
lemma backwardTelescope(π:Perms Ω) (u:Vals Ω):
  (fun j=>act (inv π) (shifts (inv π) (increment π u) j))=backwardSl π u:=by
 funext j n x
 rw[act,shifts,shiftDef,backwardSl]
 apply congrArg (·/(j:ℝ))
 have h:=Finset.sum_range_sub' (fun i=>u n ((((π n)⁻¹)^i) x)) j
 simp only[pow_zero,Equiv.Perm.one_apply] at h
 refine Eq.trans (sumExt rfl ?_) h
 intro i _
 unfold increment inv
 rw[pow_succ',Equiv.Perm.mul_apply,←Equiv.Perm.mul_apply ((π n)⁻¹^i) ((π n)⁻¹),
  ←pow_succ,pow_succ',Equiv.Perm.mul_apply,←Equiv.Perm.mul_apply (π n) (π n)⁻¹,
  mul_inv_cancel,Equiv.Perm.one_apply]
lemma Spd.plus{u w:Vals Ω}(h:Spd π (increment π u) w):Profile (forwardSl π u) w:=by rw[←forwardTelescope];exact h.forward
lemma Spd.minus{u w:Vals Ω}(h:Spd π (increment π u) w):Profile (backwardSl π u) w:=by rw[←backwardTelescope];exact h.backward
end Arrays
open Arrays
section
variable{F:Fam}{L a δ:ℝ}
lemma GPatch.ctrBd(P:GPatch F L a):
  F.ctrs.card<=(2*(GPatch.outer L a*P.labels.card)+1)^2:=by
 rw[←cardBox (0,0)]
 exact card_le_card_of_injOn P.siteIdx (fun _ hx=>P.siteIdxMem hx) P.siteIdxInj
structure Pchs(L a δ:ℝ) where
 fam:ℕ->Fam
 patch:∀n,GPatch (fam n) L a
 dns:∀n,δ*(patch n).n^2<=(fam n).ctrs.card
 nonempty:∀n,(fam n).ctrs.Nonempty
 positive:0<δ
 grow:LimF (fun n=>(patch n).labels.card) atTop atTop
namespace Pchs
variable(S:Pchs L a δ)
abbrev Flgs(n:ℕ):=Flag (S.fam n)
abbrev Sites(n:ℕ):=↥(S.fam n).ctrs
instance sitesNe(n:ℕ):Nonempty (S.Sites n):=(S.nonempty n).to_subtype
instance flgsNe(n:ℕ):Nonempty (S.Flgs n):=⟨(Classical.arbitrary (S.Sites n),0)⟩
def shift:Perms S.Flgs:=fun n=>(S.patch n).succFlag
def first:Vals S.Flgs:=fun n f=>((S.patch n).flagRank f).1
def second:Vals S.Flgs:=fun n f=>((S.patch n).flagRank f).2
def slp:Vals S.Flgs:=fun n f=>(S.patch n).slp (lab f) ((S.patch n).absX f)
def length:Vals S.Flgs:=fun n f=>(S.patch n).linkCost f
def budget(L δ:ℝ):=4*(drift L+8*L+4)/δ
lemma size_one(n:ℕ):1<=(S.patch n).n:=by
 obtain⟨x,hx⟩:=S.nonempty n
 exact(S.patch n).nOne hx
lemma sizePos(n:ℕ):0<(S.patch n).n:=zero_lt_one.trans_le (S.size_one n)
lemma sizes:LimF (fun n=>(S.patch n).n) U atTop:=(natLim.comp S.grow).mono_left ULe
lemma flgsDns(n:ℕ):δ*(S.patch n).n^2<=Fintype.card (S.Flgs n):=by
 apply(S.dns n).trans
 change((S.fam n).ctrs.card:ℝ)<=(Fintype.card (Flag (S.fam n)):ℝ)
 rw[cardFlgs]
 exact_mod_cast Nat.le_mul_of_pos_right _ (by decide:0<3)
lemma flgsPos(n:ℕ):(0:ℝ)<Fintype.card (S.Flgs n):=by exact_mod_cast Fintype.card_pos
lemma cost_bound(n:ℕ):mean S.length n<=budget L δ:=by
 have hL:=(S.patch n).LPos
 have hδ:=S.positive
 have hd:0<=drift L:=by unfold drift;positivity
 rw[mean,expect_eq_sum_div_card,card_univ,budget,
  div_le_div_iff₀ (S.flgsPos n) hδ]
 apply(mulLeR (S.patch n).sumLinkCost hδ.le).trans
 exact le_trans (le_of_eq (by ring)) (mulLeL (S.flgsDns n)
  (show 0<=4*(drift L+8*L+4) by positivity))
lemma fstBd(n:ℕ):
  mass (increment S.shift S.first) n<=budget L δ:=by
 apply le_trans _ (S.cost_bound n)
 exact expect_le_expect fun f _=>gapFst ((S.patch n).flagRank f)
  ((S.patch n).flagRank ((S.patch n).succFlag f))
lemma sndBd(n:ℕ):
  mass (increment S.shift S.second) n<=budget L δ:=by
 apply le_trans _ (S.cost_bound n)
 exact expect_le_expect fun f _=>gapSnd ((S.patch n).flagRank f)
  ((S.patch n).flagRank ((S.patch n).succFlag f))
lemma slBd:Bdd S.slp L:=fun n f=>(S.patch n).slBd _ ((S.patch n).flag_label f) _ ((S.patch n).flagBd f)
end Pchs
end
section
variable{L a δ:ℝ}{Sit Lbl:Type*}
def magnify(o:R2)(s:ℝ)(x:R2):R2:=((x.1-o.1)/s,(x.2-o.2)/s)
structure Blowup(S:Pchs L a δ) (rAt:Sit->F3->Lbl)
  (X:Sit->R2) (m:Lbl->ℝ) where
 scale:ℕ->ℝ
 positive:∀n,0<scale n
 shrink:LimF scale U (𝓝 0)
 origin:ℕ->R2
 horiz:∀n,|(origin n).1|<=1
 vert:∀n,|(origin n).2|<=L
 z:Sit->ℕ->E2
 i:Lbl->ℕ->E2
 site:∀s,∀ᶠ n in U,z s n∈(S.fam n).ctrs
 lab:∀l,∀ᶠ n in U,i l n∈(S.patch n).labels
 sepSite:∀s t,s≠t->∀ᶠ n in U,z s n≠z t n
 sepLabel:∀l k,l≠k->∀ᶠ n in U,i l n≠i k n
 thru:∀s r,∀ᶠ n in U,port (S.fam n) r (z s n)=i (rAt s r) n
 loc:∀s,LimF (fun n=>magnify (origin n) (scale n) ((S.patch n).loc (z s n))) U (𝓝 (X s))
 slp:∀s r,LimF (fun n=>(S.patch n).slp (i (rAt s r) n)
  ((S.patch n).loc (z s n)).1) U (𝓝 (m (rAt s r)))
namespace Blowup
variable{S:Pchs L a δ}{rAt:Sit->F3->Lbl}
  {X:Sit->R2}{m:Lbl->ℝ}
section
variable(B:Blowup S rAt X m)
include B
lemma locX(s:Sit):LimF (fun n=>(((S.patch n).loc (B.z s n)).1-(B.origin n).1)/B.scale n)
   U (𝓝 (X s).1):=(B.loc s).fst_nhds
lemma locY(s:Sit):LimF (fun n=>(((S.patch n).loc (B.z s n)).2-(B.origin n).2)/B.scale n)
   U (𝓝 (X s).2):=(B.loc s).snd_nhds
lemma transverse(s t:Sit){r q:F3}(hr:r≠q):
  a<=|m (rAt s r)-m (rAt t q)|:=by
 apply ge_of_tendsto ((B.slp s r).sub (B.slp t q)).abs
 filter_upwards[B.site s,B.site t,B.thru s r,B.thru t q] with n hs ht hs' ht'
 rw[←hs',←ht']
 exact(S.patch n).transverse _ hs _ ht _ _ hr
lemma incidence {s t:Sit} {r q:F3}
  (h:rAt s r=rAt t q):
  (X t).2-(X s).2=m (rAt s r)*((X t).1-(X s).1):=by
 let U₁:=fun s n=>((S.patch n).loc (B.z s n)).1
 let U₂:=fun s n=>((S.patch n).loc (B.z s n)).2
 let a:=fun n=>(S.patch n).slp (B.i (rAt s r) n) (U₁ s n)
 let dx:=fun n=>(U₁ t n-U₁ s n)/B.scale n
 let dy:=fun n=>(U₂ t n-U₂ s n)/B.scale n
 have hx:LimF dx U (𝓝 ((X t).1-(X s).1)):=by
  simpa only[←sub_div,subSubR] using(B.locX t).sub (B.locX s)
 have hy:LimF dy U (𝓝 ((X t).2-(X s).2)):=by
  simpa only[←sub_div,subSubR] using(B.locY t).sub (B.locY s)
 have ha:LimF a U (𝓝 (m (rAt s r))):=B.slp _ _
 have hb:=(B.shrink.const_mul L).mul (hx.pow 2)
 rw[mul_zero,zero_mul] at hb
 apply sub_eq_zero.mp
 apply abs_eq_zero.mp
 apply le_antisymm _ (absNN _)
 apply le_of_tendsto_of_tendsto (hy.sub (ha.mul hx)).abs hb
 filter_upwards[B.site s,B.site t,B.thru s r,B.thru t q,B.lab (rAt s r)]
  with n hs ht hs' ht' hl
 have ht'':(S.patch n).graph (B.i (rAt s r) n) (U₁ t n)=U₂ t n:=by
  rw[h,←ht']
  exact((S.patch n).thru _ ht q).2
 have hs'':(S.patch n).graph (B.i (rAt s r) n) (U₁ s n)=U₂ s n:=by
  rw[←hs']
  exact((S.patch n).thru _ hs r).2
 have he:=(S.patch n).taylor _ hl (U₁ s n) (U₁ t n)
  ((S.patch n).horiz _ hs) ((S.patch n).horiz _ ht)
 rw[ht'',hs''] at he
 have hn:=B.positive n
 unfold dy dx a
 rw[←mul_div_assoc,←sub_div,abs_div,absOfPos hn]
 exact(divLeR he hn.le).trans (le_of_eq (by field_simp))
end
def restrict(B:Blowup S rAt X m) {Site' Label':Type*}
  (u:Site' ↪ Sit) (v:Label' ↪ Lbl) (atRole':Site'->F3->Label')
  (huv:∀s r,rAt (u s) r=v (atRole' s r)):
  Blowup S atRole' (X∘u) (m∘v) where
 scale:=B.scale
 positive:=B.positive
 shrink:=B.shrink
 origin:=B.origin
 horiz:=B.horiz
 vert:=B.vert
 z:=B.z∘u
 i:=B.i∘v
 site s:=B.site (u s)
 lab l:=B.lab (v l)
 sepSite _ _ h:=B.sepSite _ _ (u.injective.ne h)
 sepLabel _ _ h:=B.sepLabel _ _ (v.injective.ne h)
 thru s r:=by simpa only[Function.comp_apply,huv] using B.thru (u s) r
 loc s:=B.loc (u s)
 slp s r:=by simpa only[Function.comp_apply,huv] using B.slp (u s) r
end Blowup
end
end RC.FR
end

section
open Filter Topology
open scoped Classical
namespace RC.FR
variable{Sit Lbl:Type*}
def detTest(u:F3->ℝ):(F3->ℝ) →ₗ[ℝ] ℝ where
 toFun w:=(u 1-u 2)*w 0+(u 2-u 0)*w 1+(u 0-u 1)*w 2
 map_add' _ _:=by simp only[Pi.add_apply];ring
 map_smul' _ _:=by simp only[Pi.smul_apply,smEqMul,RingHom.id_apply];ring
lemma detTestEq(u w:F3->ℝ):detTest u w=(u 1-u 2)*w 0+(u 2-u 0)*w 1+(u 0-u 1)*w 2:=rfl
lemma detTestAffine(u:F3->ℝ)(a b:ℝ):detTest u (fun r=>a+b*u r)=0:=by rw[detTestEq];ring
lemma detTestJoin{u w:F3->ℝ}(h:detTest u w=0)(hu:u 0≠u 1):
  w 2=w 0+((u 2-u 0)/(u 1-u 0))*(w 1-w 0):=by
 rw[detTestEq] at h
 have hn:=sub_ne_zero.mpr hu.symm
 field_simp
 linarith
variable(rAt:Sit->F3->Lbl)(X:Sit->R2)(m h:Lbl->ℝ)
def Compatible(rAt:Sit->F3->Lbl) (m:Lbl->ℝ) (w:Sit->F3->ℝ):Prop:=
 ∀e,detTest (m∘rAt e) (w e)=0
def redrawings(rAt:Sit->F3->Lbl) (m:Lbl->ℝ):Submodule ℝ (Lbl->ℝ) where
 carrier:={f | ∀e,detTest (m∘rAt e) (f∘rAt e)=0}
 zero_mem':=fun _=>map_zero _
 ; add_mem':=fun {_ _} hf hg e=>(map_add _ _ _).trans
  ((congrArg₂ (·+·) (hf e) (hg e)).trans (zero_add _))
 smul_mem':=fun r _ hf e=>(map_smul _ r _).trans
  ((congrArg (r•·) (hf e)).trans (smul_zero _))
lemma redrawIff{a:Sit->F3->Lbl} {u f:Lbl->ℝ}:
  f∈redrawings a u↔∀e,detTest (u∘a e) (f∘a e)=0:=Iff.rfl
lemma redrawOne:(1:Lbl->ℝ)∈redrawings rAt m:=by
 rw[redrawIff]
 intro e
 simp only[detTestEq,Function.comp_apply,Pi.one_apply]
 ring
lemma redrawSl:m∈redrawings rAt m:=by
 rw[redrawIff]
 intro e
 rw[detTestEq]
 ring
def Inc(rAt:Sit->F3->Lbl)(X:Sit->R2)(m h:Lbl->ℝ):Prop:=∀e r,(X e).2=m (rAt e r)*(X e).1+h (rAt e r)
lemma redrawOff(hi:Inc rAt X m h):h∈redrawings rAt m:=by
 rw[redrawIff]
 intro e
 have he:h∘rAt e=fun r=>(X e).2+(-(X e).1)*(m∘rAt e) r:=by
  funext r
  simp
  linarith[hi e r]
 rw[he,detTestAffine]
def AffineSection(rAt:Sit->F3->Lbl)(X:Sit->R2)
  (m f g:Lbl->ℝ):Prop:=Compatible rAt m fun e r=>f (rAt e r)+g (rAt e r)*(X e).1
def QuadSection(rAt:Sit->F3->Lbl)(X:Sit->R2)
  (m f g φ:Lbl->ℝ):Prop:=Compatible rAt m fun e r=>f (rAt e r)+g (rAt e r)*(X e).1 +
  φ (rAt e r)*(X e).1^2
def GeneratedOne(rAt:Sit->F3->Lbl)(X:Sit->R2)(m h:Lbl->ℝ):Prop:=∀f g,AffineSection rAt X m f g ->
  ∃u∈redrawings rAt m,∃v∈redrawings rAt m,∃w∈redrawings rAt m,
   f=u+h*w∧g=v+m*w
inductive ResCase (rAt:Sit->F3->Lbl)(m h φ:Lbl->ℝ):Prop
 | ordinary (a b c d:ℝ)(hd:0<d)(hac:b^2<4*a*c)
   (he:∀i,d*(φ i)^2=(a+b*m i+c*(m i)^2)^3)
 | mixed (d:ℝ)(hd:d≠0)(he:∀i,φ i=0∨φ i=d*(1-m i)^3)
   (mark:∀e,(∃r,φ (rAt e r)≠0) ∧
    ∃s,φ (rAt e s)=0∧m (rAt e s)≠1)
 | upper (α β:ℝ)(hn:α≠0∨β≠0∨φ≠0)
   (he:∀i,m i≠1->(1-m i)*φ i =
    α*(m i)^4+β*(1-m i)^2*(h i)^2)
end RC.FR
end

section
open Filter Topology Finset EuclideanGeometry
open scoped Classical
namespace RC.FR
open Arrays
variable{Sit Lbl σ:Type*}{L a δ:ℝ}{S:Pchs L a δ}
  {rAt:Sit->F3->Lbl}{X:Sit->R2}{m:Lbl->ℝ}
lemma evtInj{A B:Type*} (T:Fset A) (f:A->ℕ->B)
  (h:∀i j,i≠j->∀ᶠ n in U,f i n≠f j n):
  ∀ᶠ n in U,Set.InjOn (fun i=>f i n) (↑T:Set A):=by
 have hh:∀ᶠ n in U,∀i∈T,∀j∈T,f i n=f j n->i=j:=by
  refine(eventually_all_finite T.finite_toSet).mpr fun i _ =>
   (eventually_all_finite T.finite_toSet).mpr fun j _=>?_
  by_cases he:i=j
  ·exact .of_forall fun _ _=>he
  exact(h i j he).mono fun _ hn hh=>(hn hh).elim
 exact hh.mono fun _ hn i hi j hj=>hn i hi j hj
section
variable(B:Blowup S rAt X m)
include B
lemma Blowup.realize (W:Fset Sit) (I:Fset Lbl):
  ∃(g:Sit->E2) (f:Lbl->E2),Set.InjOn g ↑W∧Set.InjOn f ↑I ∧
   ∀e∈W,∀r,dist (f (rAt e r)) (g e)=1:=by
 have hh (e) (r):∀ᶠ n in U,dist (B.i (rAt e r) n) (B.z e n)=1:=by
  filter_upwards[B.site e,B.thru e r] with n hn hr
  rw[←hr]
  let⟨_,_,_,_,_,_,h1,h2,h3⟩:=(S.fam n).valid _ hn
  fin_cases r
  ·exact h1
  ·exact h2
  ·exact h3
 let⟨n,hg,hf,hd⟩:=((evtInj W B.z B.sepSite).and ((evtInj I B.i B.sepLabel).and ((eventually_all_finite W.finite_toSet).mpr fun e _=>eventually_all.mpr (hh e)))).exists
 exact⟨_,_,hg,hf,hd⟩
lemma Blowup.slNe(s t:Sit){r q:F3}(hr:r≠q):
  m (rAt s r)≠m (rAt t q):=by
 have hh:=(S.patch 0).pos.trans_le (B.transverse s t hr)
 intro he
 rw[he,sub_self,abs_zero] at hh
 exact lt_irrefl _ hh
lemma Blowup.roleInj(e:Sit):Inj (m∘rAt e):=fun _ _ he=>Classical.byContradiction fun hn=>B.slNe e e hn he
lemma Blowup.marked [NormedAddCommGroup σ] (W:Fset Sit) (I:Fset Lbl)
  (hI:∀e∈W,∀r,rAt e r∈I) (v:Lbl->σ) (hv:Set.InjOn v ↑I)
  (p:σ->σ->σ->Prop)
  (hp:∀e∈W,p (v (rAt e 0)) (v (rAt e 1)) (v (rAt e 2))):
  ∃(F:Fam) (w:E2->σ),F.sepd∧F.pts.card=I.card ∧
   F.ctrs.card=W.card∧Set.InjOn w ↑F.pts ∧
   ∀z∈F.ctrs,p (w (F.a z)) (w (F.b z)) (w (F.c z)):=by
 obtain⟨g,f,hg,hf,hd⟩:=B.realize W I
 let c (r:F3) (z:E2):=if h:z∈W.image g then
  f (rAt (inImg.mp h).choose r) else 0
 let w (u:E2):=if h:u∈I.image f then v (inImg.mp h).choose else 0
 have hc (e) (he:e∈W) (r):c r (g e)=f (rAt e r):=by
  have hh:=inImgOf g he
  unfold c
  rw[dif_pos hh,hg (inImg.mp hh).choose_spec.1 he (inImg.mp hh).choose_spec.2]
 have hw (i) (hi:i∈I):w (f i)=v i:=by
  have hh:=inImgOf f hi
  unfold w
  rw[dif_pos hh,hf (inImg.mp hh).choose_spec.1 hi (inImg.mp hh).choose_spec.2]
 have hne (e) (he:e∈W) (d) (hd':d∈W) (r q) (hr:r≠q):
   c r (g e)≠c q (g d):=by
  rw[hc _ he,hc _ hd']
  intro heq
  exact B.slNe _ _ hr (congrArg m (hf (hI _ he _) (hI _ hd' _) heq))
 refine⟨({
  pts:=I.image f
  ctrs:=W.image g
  a:=c 0
  b:=c 1
  c:=c 2
  valid:=by
   intro z hz
   obtain⟨e,he,rfl⟩:=inImg.mp hz
   have hh r:c r (g e)∈I.image f:=(hc e he r).symm ▸ inImgOf _ (hI _ he _)
   refine⟨hh _,hh _,hh _,hne _ he _ he _ _ (by decide),hne _ he _ he _ _ (by decide),
    hne _ he _ he _ _ (by decide),?_⟩
   rw[hc _ he,hc _ he,hc _ he]
   exact⟨hd e he _,hd e he _,hd e he _⟩}),w,?_,card_image_of_injOn hf,card_image_of_injOn hg,?_,?_⟩
 ·intro z hz z' hz'
  obtain⟨e,he,rfl⟩:=inImg.mp hz
  obtain⟨d,hd',rfl⟩:=inImg.mp hz'
  exact⟨hne _ he _ hd' 0 1 (by decide),hne _ he _ hd' 0 2 (by decide),
   hne _ he _ hd' 1 2 (by decide)⟩
 ·intro x hx y hy he
  obtain⟨i,hi,rfl⟩:=inImg.mp hx
  obtain⟨j,hj,rfl⟩:=inImg.mp hy
  rw[hw _ hi,hw _ hj] at he
  exact congrArg f (hv hi hj he)
 ·intro z hz
  obtain⟨e,he,rfl⟩:=inImg.mp hz
  change p (w (c 0 (g e))) (w (c 1 (g e))) (w (c 2 (g e)))
  rw[hc _ he,hc _ he,hc _ he,hw _ (hI _ he _),hw _ (hI _ he _),hw _ (hI _ he _)]
  exact hp e he
end
end RC.FR
end

section
open Finset EuclideanGeometry
open scoped Classical
namespace RC.FR
variable{Sit Lbl σ:Type*}{L a δ:ℝ}{S:Pchs L a δ}
  {rAt:Sit->F3->Lbl}{X:Sit->R2}{m:Lbl->ℝ}
def Multiplicity(I:Fset Lbl)(m h:Lbl->ℝ)(M:ℕ):=∀c d,(I.filter fun i=>m i=c∧h i=d).card<=M
lemma fiberColors(I:Fset Lbl) (m h:Lbl->ℝ) {M:ℕ}
  (hm:Multiplicity I m h M):
  ∃k:Lbl->Fin (M+1),∀i∈I,∀j∈I,
   m i=m j->h i=h j->k i=k j->i=j:=by
 let T (c d:ℝ):=I.filter fun i=>m i=c∧h i=d
 have hh (c d):Nonempty (↥(T c d) ↪ Fin (M+1)):=
  Function.Embedding.nonempty_of_card_le (by
   rw[Fintype.card_fin,Fintype.card_coe]
   exact(hm c d).trans (Nat.le_succ M))
 let g (c d):=(hh c d).some
 let k (i):=if hi:i∈I then g (m i) (h i) ⟨i,memFilt.mpr ⟨hi,rfl,rfl⟩⟩ else 0
 have he (c d) (i:T c d):k i.val=g c d i:=by
  let⟨i,hi'⟩:=i
  let⟨hi,hc,hd⟩:=memFilt.mp hi'
  unfold k
  dsimp only
  rw[dif_pos hi]
  subst c d
  rfl
 refine⟨k,fun i hi j hj hc hd hk=>?_⟩
 exact congrArg Subtype.val ((g _ _).injective ((he _ _ (⟨i,memFilt.mpr ⟨hi,hc,hd⟩⟩)).symm.trans (hk.trans (he _ _ (⟨j,memFilt.mpr ⟨hj,rfl,rfl⟩⟩)))))
lemma colorClass(B:Blowup S rAt X m)
  (W:Fset Sit) (I:Fset Lbl) (h:Lbl->ℝ) {M:ℕ}
  (hI:∀e∈W,∀r,rAt e r∈I) (hm:Multiplicity I m h M)
  (v:Lbl->σ) (hv:∀i∈I,∀j∈I,v i=v j->m i=m j∧h i=h j):
  ∃U⊆W,∃J⊆I,(∀e∈U,∀r,rAt e r∈J)∧Set.InjOn v ↑J ∧
   W.card<=(M+1)^3*U.card:=by
 obtain⟨k,hk⟩:=fiberColors I m h hm
 let tag (e:Sit) (r:F3):=k (rAt e r)
 let fiber (c:F3->Fin (M+1)):=W.filter fun e=>tag e=c
 obtain⟨c,_,hc⟩:=univ.exists_max_image (fun c=>(fiber c).card) univ_nonempty
 let J:=(fiber c).biUnion fun e=>univ.image (rAt e)
 have he (i) (hi:i∈J):∃e∈fiber c,∃r,rAt e r=i:=by
  obtain⟨e,he,hr⟩:=mem_biUnion.mp hi
  obtain⟨r,_,hr⟩:=inImg.mp hr
  exact⟨e,he,r,hr⟩
 have hj:J⊆I:=by
  intro i hi
  obtain⟨e,he,r,rfl⟩:=he i hi
  exact hI e (memFilt.mp he).1 r
 refine⟨fiber c,filter_subset _ _,J,hj,fun e he r =>
  mem_biUnion.mpr ⟨e,he,inImgOf _ (mem_univ r)⟩,?_,(by
   rw[(card_eq_sum_card_fiberwise (f:=tag) fun _ _=>mem_univ _)]
   simpa only[smEqMul,card_univ,Fintype.card_fun,Fintype.card_fin] using
    sum_le_card_nsmul univ (fun d=>(fiber d).card) (fiber c).card hc)⟩
 intro i hi j hj' h0
 obtain⟨ha,hb⟩:=hv _ (hj hi) _ (hj hj') h0
 refine hk i (hj hi) j (hj hj') ha hb ?_
 obtain⟨e,he',r,rfl⟩:=he i hi
 obtain⟨s,hs,q,rfl⟩:=he j hj'
 have hr:r=q:=Classical.byContradiction fun hn=>B.slNe e s hn ha
 subst q
 exact(congrFun (memFilt.mp he').2 r).trans (congrFun (memFilt.mp hs).2 r).symm
lemma sparseSecBlowup(σ:Type*) [NormedAddCommGroup σ] [NormedSpace ℝ σ] [ProperSpace σ] (b M C:ℕ) (ε:ℝ) (hε:0<ε):
  ∃R₀:ℕ,∀R:ℕ,R₀<=R ->
  ∀ {Sit Lbl:Type*} {L a δ:ℝ} {S:Pchs L a δ}
   {rAt:Sit->F3->Lbl} {X:Sit->R2} {m:Lbl->ℝ},
  Blowup S rAt X m ->
  ∀(W:Fset Sit) (I:Fset Lbl) (h:Lbl->ℝ) (v:Lbl->σ)
   (p:σ->σ->σ->Prop),
  I.card<=C*R->(∀e∈W,∀r,rAt e r∈I)->Multiplicity I m h M ->
  (∀i∈I,∀j∈I,v i=v j->m i=m j∧h i=h j) ->
  Net.Bound p b ->
  (∀e∈W,p (v (rAt e 0)) (v (rAt e 1)) (v (rAt e 2))) ->
  (W.card:ℝ)<ε*(R:ℝ)^2:=by
 let K:=((M:ℝ)+1)^3
 let D:=((C:ℝ)+1)^2
 have hK:0<K:=by unfold K;positivity
 have hD:0<D:=by unfold D;positivity
 let⟨N,hN⟩:=secSparse σ b (ε/K/D) (by positivity)
 refine⟨N,?_⟩
 intro R hR Sit Lbl L a δ S rAt X m B W I h v p hsize hI hm hv hp hs
 let⟨U,hu,J,hj,h0,h1,h2⟩:=colorClass B W I h hI hm v hv
 let⟨F,w,hf,hf',hw,hw',hz⟩:=B.marked U J h0 v h1 p (fun e he=>hs e (hu he))
 have ha:=hN ((C+1)*R) (by rw[add_mul,one_mul];omega) F w p hf
  (by rw[hf'];exact(cardLe hj).trans (hsize.trans (Nat.mul_le_mul_right _ (by omega)))) hw' hp hz
 rw[hw,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_pow,←mul_assoc,div_mul_cancel₀ _ hD.ne'] at ha
 have hc:(W.card:ℝ)<=K*(U.card:ℝ):=by unfold K;exact_mod_cast h2
 exact hc.trans_lt ((mul_lt_mul_of_pos_left ha hK).trans_eq (by field_simp))
end RC.FR
end

section
open Filter Topology Finset
open scoped Classical
namespace RC.FR
variable{L a δ:ℝ}
def Wins(S:Pchs L a δ):Prop:=∃(M C:ℕ)(ε:ℝ),0<ε∧∀R₀:ℕ,∃R≥R₀,
  ∃(Sit Lbl:Type)(_:FinT Sit)(_:FinT Lbl)
   (rAt:Sit→F3→Lbl)(X:Sit→R2)(m h:Lbl→ℝ),
   Nonempty (Blowup S rAt X m)∧Inc rAt X m h∧GeneratedOne rAt X m h ∧
   (∀f g φ,QuadSection rAt X m f g φ → ResCase rAt m h φ → False) ∧
   (∀i,∃e r,rAt e r=i) ∧
   ∃(W:Fset Sit)(I:Fset Lbl),I.card≤C*R ∧
    (∀e∈W,∀r,rAt e r∈I)∧Multiplicity I m h M ∧
    ε*(R:ℝ)^2≤W.card
def Curvature(S:Pchs L a δ):Prop:=∀ {Sit Lbl:Type}[FinT Sit][FinT Lbl][Nonempty Sit]
  {rAt:Sit->F3->Lbl}{X:Sit->R2}{m h:Lbl->ℝ},
  Blowup S rAt X m->Inc rAt X m h->GeneratedOne rAt X m h ->
  (∀i,∃e r,rAt e r=i) ->
  ∃f g φ,QuadSection rAt X m f g φ∧ResCase rAt m h φ
end RC.FR
end

end

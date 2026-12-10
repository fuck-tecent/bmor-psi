import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.MixedAffineTranslations
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SupportedRepresentation

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

set_option maxHeartbeats 1400000 in
theorem mixed_frequency_column {q d : ℕ} [NeZero d] [NeZero (q*d)] [Fintype (RingLine (ZMod d))] [DecidableEq (RingLine (ZMod d))]
    (hq : Squarefree q) (hc : q.Coprime d) {m : ZMod (q*d)} (hm : IsUnit m) (z : RingLine (ZMod (q*d))) :
    (∑ x : ZMod (q*d),ZMod.stdAddChar (m*x)*mixedMatrix hq 1 (mixedChart hq (affineRingPoint x)) (mixedChart hq z)) =
      ∑ x : ZMod (q*d),ZMod.stdAddChar (m*x)*(if affineRingPoint x=z then (1:ℂ) else 0) := by
  let χ := ZMod.stdAddChar.mulShift m
  let y (x : ZMod (q*d)) := mixedChart hq (affineRingPoint x)
  let v := mixedChart hq z
  let b (x : ZMod (q*d)) : ℂ := if (y x).2=v.2 then 1 else 0
  let f (i : q.primeFactors) (x : ZMod (q*d)) : ℂ := if (y x).1 i=v.1 i then 1 else 0
  let a (i : q.primeFactors) := (Fintype.card (OnePoint (ZMod (i:ℕ))):ℂ)⁻¹
  have hχ : Function.Injective χ := fun _ _ he => hm.mul_left_cancel (ZMod.injective_stdAddChar he)
  have hiso (i : q.primeFactors) : ∃ t : ZMod (q*d),χ t≠1 ∧ (∀ x,b (x+t)=b x) ∧
      ∀ j,j≠i → ∀ x, f j (x+t)=f j x := by
    obtain ⟨t,ht,h₂,h₁⟩ := isolating_translation hq (Nat.pos_of_ne_zero (NeZero.ne d)) i
    refine ⟨t,fun he => ht (hχ (he.trans χ.map_zero_eq_one.symm)),?_,?_⟩
    · intro x; dsimp only [b,y]; rw [h₂]
    · intro j hj x; dsimp only [f,y]; rw [h₁ j hj]
  have hep (x : ZMod (q*d)) : (∏ i,f i x)=(if (y x).1=v.1 then (1:ℂ) else 0) := by
    by_cases he : (y x).1=v.1
    · simp [f,he]
    · have hn : ∃ i,(y x).1 i≠v.1 i := by simpa only [funext_iff,not_forall] using he
      obtain ⟨i,hi⟩ := hn
      rw [ite_eq_right he]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,hi])
  have hfull (x : ZMod (q*d)) : b x*(∏ i,f i x)=(if affineRingPoint x=z then (1:ℂ) else 0) := by
    rw [hep]
    have he : affineRingPoint x=z ↔ (y x).1=v.1 ∧ (y x).2=v.2 :=
      (mixed_chart_injective hq hc).eq_iff.symm.trans Prod.ext_iff
    by_cases h₁ : (y x).1=v.1 <;> by_cases h₂ : (y x).2=v.2 <;> simp [b,he,h₁,h₂]
  calc
    _ = ∑ x,(χ x*b x)*(∏ i,(f i x-a i)) := by
      apply Finset.sum_congr rfl; intro x _
      rw [mixed_matrix_entry]
      simp only [map_one,inv_one,one_smul]
      change χ x*((∏ i,(f i x-a i))*b x)=(χ x*b x)*(∏ i,(f i x-a i))
      ring
    _ = _ := centered_delta_cancellation χ b f a hiso
    _ = _ := by
      apply Finset.sum_congr rfl; intro x _
      rw [mul_assoc,hfull]
      rfl

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

variable {q d : ℕ} [NeZero d] [NeZero (q*d)] [Fintype (RingLine (ZMod d))] [DecidableEq (RingLine (ZMod d))]
    [Fintype (RingLine (ZMod (q*d)))] [DecidableEq (RingLine (ZMod (q*d)))]

set_option maxHeartbeats 2500000 in
noncomputable def mixedRestriction (hq : Squarefree q) :
    Representation.IntertwiningMap (mixedRep (d:=d) hq) (ringHilbert (q*d)) where
  toLinearMap := {
    toFun f := WithLp.toLp 2 (fun x => f.val (mixedChart hq x))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  isIntertwining' g := by
    apply LinearMap.ext; intro v
    apply WithLp.ofLp_injective 2; funext z
    change (mixedMatrix hq g *ᵥ ⇑v.val) (mixedChart hq z) = v.val (mixedChart hq (g⁻¹ • z))
    have he := supported_identity (mixedEnd (d:=d) hq) (mixed_end_mul (d:=d) hq) v
    calc
      _ = (mixedMatrix hq (1:SL(2,ZMod (q*d))) *ᵥ ⇑v.val) (mixedChart hq (g⁻¹ • z)) := by
        change (∑ x,mixedMatrix hq g (mixedChart hq z) x*v.val x) = ∑ x,mixedMatrix hq (1:SL(2,ZMod (q*d))) (mixedChart hq (g⁻¹ • z)) x*v.val x
        apply Finset.sum_congr rfl
        intro x _
        rw [mixed_matrix_chart_row hq g z x]
      _ = _ := congrArg (fun u : EuclideanSpace ℂ (MixedLine q d) => u (mixedChart hq (g⁻¹ • z))) he

noncomputable def mixedFunctional (hq : Squarefree q) (m : ZMod (q*d)) : Module.Dual ℂ (supportedSpace (mixedEnd (d:=d) hq)) :=
  (affineFrequencyFunctional m).comp (mixedRestriction hq).toLinearMap

theorem mixed_functional_translation (hq : Squarefree q) (m t : ZMod (q*d)) (w : supportedSpace (mixedEnd (d:=d) hq)) :
    mixedFunctional hq m (mixedRep hq (ringTranslation t) w)=ZMod.stdAddChar (m*t)*mixedFunctional hq m w := by
  change affineFrequencyFunctional m (mixedRestriction hq (mixedRep hq (ringTranslation t) w))=_
  rw [(mixedRestriction hq).isIntertwining]
  exact affine_frequency_translation m t _

theorem mixed_functional_transfer (hq : Squarefree q) (hc : q.Coprime d) {m : ZMod (q*d)} (hm : IsUnit m)
    (v : EuclideanSpace ℂ (RingLine (ZMod (q*d)))) :
    mixedFunctional hq m (mixedIntertwiner hq v)=affineFrequencyFunctional m v := by
  let X := RingLine (ZMod (q*d))
  let F (x : ZMod (q*d)) := ZMod.stdAddChar (m*x)
  let χ (x : ZMod (q*d)) (z : X) := mixedMatrix hq (1:SL(2,ZMod (q*d))) (mixedChart hq (affineRingPoint x)) (mixedChart hq z)
  let δ (x : ZMod (q*d)) (z : X) : ℂ := if affineRingPoint x=z then 1 else 0
  have hcol (z : X) : (∑ x,F x*χ x z)=∑ x,F x*δ x z := by
    apply (mixed_frequency_column hq hc hm z).trans
    apply Finset.sum_congr rfl; intro x _
    by_cases h : affineRingPoint x=z <;> simp [F,δ,h]
  change (∑ x,F x*(∑ z,χ x z*v z))=∑ x,F x*v (affineRingPoint x)
  calc
    _ = ∑ z : X,(∑ x,F x*χ x z)*v z := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      exact Finset.sum_comm
    _ = ∑ z : X,(∑ x,F x*δ x z)*v z := by simp only [hcol]
    _ = ∑ x,F x*(∑ z : X,δ x z*v z) := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      exact Finset.sum_comm
    _ = _ := by simp [δ]

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups Kronecker
open Matrix OnePoint

namespace BlomerPascadiResearch

theorem reduced_character_inverse {F : Type*} [Field F] [DecidableEq F] [Fintype F] (g : GL (Fin 2) F) :
    projectiveReducedTrace g⁻¹=projectiveReducedTrace g := by
  have he (z : OnePoint F) : g⁻¹ • z=z ↔ g • z=z := by rw [inv_smul_eq_iff,eq_comm]
  simp only [projectiveReducedTrace,he]

theorem reduced_character_conjugate {F : Type*} [Field F] [DecidableEq F] [Fintype F] (h g : GL (Fin 2) F) :
    projectiveReducedTrace (h*g*h⁻¹)=projectiveReducedTrace g := by
  let f (x : OnePoint F) : ℤ := if (h*g*h⁻¹) • x=x then 1 else 0
  have he (x : OnePoint F) : (h*g*h⁻¹) • (h • x)=h • x ↔ g • x=x := by
    simp only [mul_smul,inv_smul_smul,smul_left_cancel_iff]
  change (∑ x,f x)-1=_
  rw [← Equiv.sum_comp (MulAction.toPerm h) f]
  simp only [projectiveReducedTrace,f,MulAction.toPerm_apply,he]

theorem axis_step {q d : ℕ} (hq : Squarefree q) (p : q.primeFactors) (t : ℤ) :
    axisGroup (d:=d) hq p (ringStep (t:ZMod (q*d))) = primeTranslation (t:ZMod (p:ℕ))*primeInversion (ZMod (p:ℕ)) := by
  apply Units.ext
  rw [translate_then_invert]
  ext i j
  change squarefreeAxis hq p (smallReduction q d (stepMatrix (t:ZMod (q*d)) i j))=stepMatrix (t:ZMod (p:ℕ)) i j
  fin_cases i <;> fin_cases j <;> simp [stepMatrix,-ZMod.castHom_apply]

theorem mixed_four_character {q d : ℕ} [NeZero d] [Fintype (RingLine (ZMod d))] [DecidableEq (RingLine (ZMod d))]
    (hq : Squarefree q) (v : Quadruple) (hv : (modulusHom (dvd_mul_left d q)).rangeRestrict (fourGramWord (q*d) v)=1) :
    (mixedMatrix hq (fourGramWord (q*d) v)).trace =
      (Fintype.card (RingLine (ZMod d)):ℂ)*productWordTrace q v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  have h₁ : modulusHom (dvd_mul_left d q) (fourGramWord (q*d) v)=1 := congrArg Subtype.val hv
  rw [mixedMatrix,Matrix.trace_kronecker,h₁,map_one,Matrix.trace_one,mul_comm,productR_trace]
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  congr 1
  rw [reduced_character_inverse,four_gram_conjugate,map_mul,map_mul,map_inv,reduced_character_conjugate]
  simp only [positiveFourWord,map_mul,axis_step,fourProjectiveSteps]

end BlomerPascadiResearch

end

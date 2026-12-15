import Conjectures.Goldbach.Anon16Fermat5p19.ArchShift

namespace Fermat519.Mixed
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors Classical Real Topology
variable {K : Type*} [Field K] [NumberField K]

lemma lift_exists (u : unitLattice K) : ∃ v : (𝓞 K)ˣ,
    logEmbedding K (Additive.ofMul v) = u.val := by
  obtain ⟨v,_,hv⟩ := u.property
  exact ⟨v.toMul,hv⟩

def unitLift (u : unitLattice K) := (lift_exists u).choose

def liftProduct (K : Type*) [Field K] [NumberField K] (p : unitLattice K × torsion K) :=
  unitLift p.1 * p.2.val

lemma liftProduct_log (p : unitLattice K × torsion K) :
    logEmbedding K (Additive.ofMul (liftProduct K p)) = p.1.val := by
  change logEmbedding K (Additive.ofMul (unitLift p.1) + Additive.ofMul p.2.val) = _
  rw [map_add, logEmbedding_eq_zero_iff.mpr p.2.property,add_zero]
  exact (lift_exists p.1).choose_spec

lemma liftProduct_bij (K : Type*) [Field K] [NumberField K] :
    Function.Bijective (liftProduct K) := by
  constructor
  · rintro ⟨u,t⟩ ⟨u',t'⟩ he
    have hu : u = u' := by
      apply Subtype.ext
      change (u,t).1.val = (u',t').1.val
      rw [←liftProduct_log,←liftProduct_log,he]
    subst u'
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
  · intro v
    let u : unitLattice K := ⟨_,Additive.ofMul v,Submodule.mem_top,rfl⟩
    have h : (unitLift u)⁻¹*v ∈ torsion K := by
      apply logEmbedding_eq_zero_iff.mp
      change logEmbedding K (-Additive.ofMul (unitLift u) + Additive.ofMul v) = 0
      rw [map_add,map_neg,neg_add_eq_zero]
      exact (lift_exists u).choose_spec
    exact ⟨⟨u,⟨_,h⟩⟩,mul_inv_cancel_left _ _⟩

def unitEquiv (K : Type*) [Field K] [NumberField K] :
    unitLattice K × torsion K ≃ (𝓞 K)ˣ :=
  Equiv.ofBijective _ (liftProduct_bij K)

lemma archTerm_unit {r : ℝ} (x : logSpace K) (z : K) (p : unitLattice K × torsion K) :
    archTerm (scal r x) (z * (unitEquiv K p : K)) =
    archTerm (scal r (p.1.val + x)) z := by
  let u := unitEquiv K p
  have h : logShift (u:K) = p.1.val := (logShift_unit u).trans (liftProduct_log p)
  have ht (v : InfinitePlace K) : scal r x v * v u = scal r (p.1.val + x) v := by
    have he := scal_shift (NumberField.Units.coe_ne_zero u) r x v
    simpa only [h,normA,NumberField.Units.norm,Rat.cast_one,Real.log_one,sub_zero] using he
  change archTerm (scal r x) (z * (u:K)) = _
  rw [mul_comm z]
  unfold archTerm
  simp_rw [map_mul,←mul_assoc,ht]

end
end Fermat519.Mixed

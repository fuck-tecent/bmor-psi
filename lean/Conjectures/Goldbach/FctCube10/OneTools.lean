import Conjectures.Goldbach.FctCube10.Jacobian
section
-- C10MinusOneG
open NumberField
namespace FctCube10.PureCubic.Five.MinusOne
noncomputable section
variable {L : Type} [Field L] [NumberField L]
set_option maxHeartbeats 1100000 in
set_option synthInstance.maxSize 2048 in
theorem one_sub_unit {t : 𝓞 L} (ht : t^3=2) : IsUnit (1-t) :=
  isUnit_iff_exists_inv.mpr ⟨-1-t-t^2,by linear_combination ht⟩
set_option maxHeartbeats 1150000 in
set_option synthInstance.maxSize 2048 in
theorem projected_fifth {s u v : ℤ} {x y : K} (h : Proj s u v x y) :
    x^5*(u-v*a)^3 = eps s^3*((u:K)^3-2*v^3) := by
  obtain ⟨_,hxy,hp⟩ := h
  have h1 : eps s*y^2=3*(4*x^5-eps s^3) := by
    rw [hxy]
    field_simp [eps_ne s]
  have h2 : x^5*(u-v*a)^2 = eps s^3*((u:K)^2+u*v*a+(v:K)^2*a^2) := by
    linear_combination
      -(u-v*a)^2/12*h1+eps s*(y*(u-v*a)+3*eps s*(u+v*a))/12*hp
  linear_combination (u-v*a)*h2-eps s^3*(v:K)^3*a_relation
end
end FctCube10.PureCubic.Five.MinusOne
end

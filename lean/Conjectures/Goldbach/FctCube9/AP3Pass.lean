import Conjectures.Goldbach.FctCube9.AP3Norm
import Mathlib.NumberTheory.NumberField.Basic
namespace FctCube9
open NumberField Algebra
section
variable {F : Type*} [Field F] [NumberField F]
theorem eisenstein_surj_integral (w : 𝓞 F) (hw : w^2+w+1=0)
    (hcl : IsIntegralClosure (Algebra.adjoin ℤ ({(w : F)} : Set F)) ℤ F) :
    Function.Surjective (fun p : ℤ × ℤ => (p.1 : 𝓞 F)+(p.2 : 𝓞 F)*w) := by
  intro x
  have hin : IsIntegral ℤ (x : F) := x.2
  obtain ⟨u,hu⟩ := hcl.isIntegral_iff.mp hin
  have hx : (x : F) ∈ Algebra.adjoin ℤ ({(w : F)} : Set F) := by rw [← hu]; exact u.2
  have hw' : (w:F)^2+(w:F)+1=0 := by
    simpa only [map_add,map_pow,map_one,map_zero] using congrArg (algebraMap (𝓞 F) F) hw
  obtain ⟨a,b,hab⟩ := eisenstein_coord_surj (w:F) hw' (x:F) hx
  refine ⟨(a,b), RingOfIntegers.ext ?_⟩
  change algebraMap (𝓞 F) F ((a:𝓞 F)+(b:𝓞 F)*w)=(x:F)
  rw [map_add,map_mul,map_intCast,map_intCast]
  exact hab

theorem eisenstein_units (u : (𝓞 F)ˣ)
    (hm : ∀ v : (𝓞 F)ˣ, v ∈ [1, -1, u, -u, u^2, -u^2]) :
    ∀ v : (𝓞 F)ˣ, (v : 𝓞 F) = 1 ∨ (v : 𝓞 F) = -1 ∨ (v : 𝓞 F) = u ∨
      (v : 𝓞 F) = -(u : 𝓞 F) ∨ (v : 𝓞 F) = (u : 𝓞 F)^2 ∨ (v : 𝓞 F) = -(u : 𝓞 F)^2 := by
  intro v
  have h := hm v
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
end


end FctCube9

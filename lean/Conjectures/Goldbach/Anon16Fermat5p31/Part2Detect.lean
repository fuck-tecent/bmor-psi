import Conjectures.Goldbach.Anon16Fermat5p31.Part2Bound

noncomputable section
namespace Fermat531.HalfPlane
open NumberField Fermat529.HalfPlane
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]

theorem least_bound (hb : |discr K| ≤ 31^31 * 10^30)
    {P : (Ideal (𝓞 K))⁰} (h : Certificate.Obstruction P) :
    Ideal.absNorm (P : Ideal (𝓞 K)) ≤ 500000 := by
  apply generation_of_euler _ (log_discr_bound hb) h
  apply compare_euler
  intro ψ hu hp hi
  obtain ⟨H,hd,hs,⟨C,_,hC⟩,he⟩ := completed_exists ψ hu hp hi
  exact ⟨H,hd,hs,⟨C,0,fun z _ => hC z⟩,he⟩

end Fermat531.HalfPlane
end

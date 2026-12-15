import Conjectures.Goldbach.Anon16Fermat5p19.LatticeGauss
import Conjectures.Goldbach.Anon16Fermat5p19.TorusLat

open Fermat519.Poisson
open scoped Classical
namespace Fermat519.Gauss
noncomputable section
variable {d : Type*} [Fintype d]
variable {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]

abbrev standard (d : Type*) [Fintype d] :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ d))

theorem ic_mem (n : d → ℤ) : ic n ∈ standard d := by
  rw [standard, Module.Basis.mem_span_iff_repr_mem]
  intro i
  exact ⟨n i, by simp [ic]⟩

def intEquiv (d : Type*) [Fintype d] : (d → ℤ) ≃ standard d :=
  Equiv.ofBijective (fun n => ⟨ic n, ic_mem n⟩) (by
    constructor
    · intro x y h
      exact inj (d:=d) (congrArg Subtype.val h)
    · intro v
      have h (i : d) : ∃ z : ℤ, (z:ℝ) = (v : d → ℝ) i := by
        simpa using ((Pi.basisFun ℝ d).mem_span_iff_repr_mem ℤ v.val).mp v.property i
      choose n hn using h
      exact ⟨n, Subtype.ext (funext hn)⟩)

theorem torus_summable {a : ℝ} (ha : 0 < a) {f : (d → ℝ) → F}
    (h : ∀ x, ‖f x‖ ≤ Real.exp (-a * ‖x‖^2)) (x : d → ℝ) :
    Summable (fun n : d → ℤ => f (ic n + x)) :=
  (intEquiv d).summable_iff.mpr (gauss_translate (standard d) ha h x)

theorem torus_periodic {a : ℝ} (ha : 0 < a) {f : (d → ℝ) → F}
    (hf : Continuous f) (h : ∀ x, ‖f x‖ ≤ Real.exp (-a * ‖x‖^2)) :
    Continuous (fun x => ∑' n : d → ℤ, f (ic n+x)) := by
  have he (x : d → ℝ) : (∑' n : d → ℤ, f (ic n + x)) =
      ∑' z : standard d, f ((z : d → ℝ) + x) :=
    (intEquiv d).tsum_eq (fun z => f ((z : d → ℝ) + x))
  simp_rw [he]; exact gauss_periodic (standard d) ha hf h

end
end Fermat519.Gauss

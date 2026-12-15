import Conjectures.Goldbach.Anon16Fermat5p29.Part2Completed
import Conjectures.Goldbach.Anon16Fermat5p29.Part2Log
import Conjectures.Goldbach.Anon16Fermat5p29.Part2Nonzero

/- The same comparison applies to both degree twenty-nine fields. The
   constant one tenth makes the real parts strictly positive, and is
   absorbed by a single archimedean factor. -/
noncomputable section
namespace Fermat529.HalfPlane
open NumberField Complex Filter Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Real Topology Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

def CompletionData (ψ : CFT.Hecke K) : Prop :=
  ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, ‖H (1-z)‖ = ‖H z‖) ∧
    (∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖ ^ (3/2 : ℝ)))) ∧
    ∀ z : ℂ, (ψ = 1 → z ≠ 0 ∧ z ≠ 1) →
      H z = (if ψ = 1 then z * (z-1) else 1) *
        (((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ^ (z/2)) * Thesis.Z ψ.standard ψ z

variable (hc : ∀ ψ : CFT.Hecke K, (∀ v, ψ.Unramified v) → (∀ w, ψ.parityBit w = 0) →
    ψ⁻¹ = ψ → CompletionData ψ)
include hc

lemma compare_one (χ : ClassGroup (𝓞 K) →* ℂˣ) (hq : ∀ x, χ (x^2) = 1) :
    ∃ F : ℂ → ℂ, Right F ∧ ∀ x : ℝ, 11/10 ≤ x →
      F x = ↑(commonArch K x + (if χ = 1 then 1/(x-1) else 0)
        - ∑' i : Powers K, sign χ i * term i x) := by
  obtain ⟨ψ,hu,hp,ht,hi,hv⟩ := hecke_exists χ hq
  obtain ⟨H,hd,hs,hb,he⟩ := hc ψ hu hp hi
  refine ⟨adjust ψ H,right_adjust ψ hd hs hb (completed_ne ψ hd he),fun x hx => ?_⟩
  rw [adjust_value ψ hp he (by linarith : 1 < x),hv x hx,ht]
  split <;> push_cast <;> ring

theorem compare_euler (χ : ClassGroup (𝓞 K) →* ℂˣ) (hn : χ ≠ 1)
    (hq : ∀ x, χ (x^2) = 1) : EulerData χ := by
  obtain ⟨F,hf,he⟩ := compare_one hc 1 (by simp)
  obtain ⟨G,hg,he'⟩ := compare_one hc χ hq
  refine ⟨F,G,commonArch K,hf,hg,commonArch_le,fun x hx => ?_⟩
  refine ⟨_,_,?_,?_,(summable_term hx).hasSum,(summable_twisted χ hx).hasSum⟩
  · simpa [sign] using he x hx
  · simpa only [ite_eq_right hn,add_zero] using he' x hx

theorem least_of_completion (hb : |discr K| ≤ 29^29 * 10^28)
    {P : (Ideal (𝓞 K))⁰} (h : Certificate.Obstruction P) :
    Ideal.absNorm (P : Ideal (𝓞 K)) ≤ 500000 :=
  generation_of_euler (compare_euler hc) (log_discr_bound hb) h

omit hc in
theorem least_bound (hb : |discr K| ≤ 29^29 * 10^28)
    {P : (Ideal (𝓞 K))⁰} (h : Certificate.Obstruction P) :
    Ideal.absNorm (P : Ideal (𝓞 K)) ≤ 500000 := by
  refine least_of_completion ?_ hb h
  intro ψ hu hp hi
  obtain ⟨H,hd,hs,⟨C,_,hC⟩,he⟩ := completed_exists ψ hu hp hi
  exact ⟨H,hd,hs,⟨C,0,fun z _ => hC z⟩,he⟩

end Fermat529.HalfPlane
end

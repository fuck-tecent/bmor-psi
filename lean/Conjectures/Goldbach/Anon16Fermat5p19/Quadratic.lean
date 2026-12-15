import Conjectures.Goldbach.Anon16Fermat5p19.HeckeFE
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Fermat519.Hecke
noncomputable section
open Real Complex Filter Asymptotics Set MeasureTheory

variable {G : Type*} [CommGroup G] [Fintype G]

theorem quadratic_of_even (he : Even (Nat.card G)) :
    ∃ χ : G →* ℂ, (∀ g, (χ g)^2 = 1) ∧ ∑ i, χ i = 0 := by
  classical
  let e : (G →* ℂˣ) ≃* G :=
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (even_iff_two_dvd.mp he)
  have hne : g ≠ 1 := by intro h; rw [h,orderOf_one] at hg; contradiction
  let ξ := e.symm g
  have hnξ : ξ ≠ 1 := fun h => hne (e.symm.injective (h.trans (map_one e.symm).symm))
  have hs : ξ^2 = 1 := by
    rw [show ξ = e.symm g from rfl, ← map_pow, ← hg, pow_orderOf_eq_one, map_one]
  let χ := (Units.coeHom ℂ).comp ξ
  have hχ (i : G) : (χ i)^2 = 1 := by
    change ((ξ i : ℂˣ) : ℂ)^2 = 1
    rw [←Units.val_pow_eq_pow_val, ←MonoidHom.pow_apply,hs]
    rfl
  obtain ⟨i,hi⟩ : ∃ i, χ i ≠ 1 := by
    by_contra! h
    apply hnξ
    ext i
    exact h i
  refine ⟨χ,hχ,eq_zero_of_mul_eq_self_left hi ?_⟩
  simp only [Finset.mul_sum, ←map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft i) χ

theorem theta_quadratic (t : ThetaData G) (d : G)
    (ht : ∀ i, t.τ i = d * i⁻¹) (he : Even (Nat.card G)) :
    ∃ (χ : G →* ℂ) (F : ℂ → ℂ), (∀ g, (χ g)^2 = 1) ∧ ∑ i, χ i = 0 ∧
      Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → F s = ∑ i, χ i * mellin (fun y => t.θ i y - 1) s) ∧
      (∀ s : ℂ, F (1 - s) = χ d * F s) ∧
      (∀ s : ℂ, ‖F (1 - s)‖ = ‖F s‖) ∧
      (∀ A B : ℝ, ∃ C : ℝ, ∀ s : ℂ, A ≤ s.re → s.re ≤ B → ‖F s‖ ≤ C) := by
  obtain ⟨χ,hs,hc⟩ := quadratic_of_even he
  have hn : ‖χ d‖ = 1 := by
    rcases sq_eq_one_iff.mp (hs d) with e|e <;> simp [e]
  have hd (i : G) : χ i = χ d * χ (t.τ i) := by
    rw [ht i, map_mul, ←mul_assoc, ←pow_two, hs, one_mul]
    have h : i * i⁻¹ = 1 := mul_inv_cancel i
    have hm : χ i * χ i⁻¹ = 1 := by rw [←map_mul, h,map_one]
    apply mul_left_cancel₀ (show χ i ≠ 0 from left_ne_zero_of_mul_eq_one hm)
    rw [←pow_two, hs, hm]
  obtain ⟨F,hF⟩ := t.complete χ hc hn hd
  exact ⟨χ,F,hs,hc,hF⟩

end
end Fermat519.Hecke

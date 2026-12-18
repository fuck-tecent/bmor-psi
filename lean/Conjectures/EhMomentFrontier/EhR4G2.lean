import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic.Group
import Mathlib.Data.FunLike.Fintype

open scoped BigOperators
open Finset

namespace EightHourEhG2

lemma normSq_sum {I : Type*} [Fintype I] (a : I → ℂ) :
    Complex.normSq (∑ i, a i) = ∑ i, ∑ j, (a i * star (a j)).re := by
  have h (z : ℂ) : Complex.normSq z = (z * star z).re := by
    simp [Complex.mul_re, Complex.normSq_apply, Complex.star_def]
  rw [h]
  simp only [Complex.star_def, map_sum, Finset.sum_mul_sum, Complex.re_sum]

lemma fiber_square {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
    (one : G) (m : I → G) (f : I → ℂ) :
    (∑ ξ ∈ (Finset.univ : Finset G).erase one,
      Complex.normSq (∑ a, if m a = ξ then f a else 0)) =
    ∑ a, ∑ b, if m a = m b ∧ m a ≠ one then (f a * star (f b)).re else 0 := by
  classical
  have h (ξ : G) :
      Complex.normSq (∑ a, if m a = ξ then f a else 0) =
      ∑ a, ∑ b, if m a = ξ ∧ m b = ξ then (f a * star (f b)).re else 0 := by
    rw [normSq_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases ha : m a = ξ <;> by_cases hb : m b = ξ <;> simp [ha, hb]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : m a = m b
  · simp [hab]
  · have hn (ξ : G) : ¬ (m a = ξ ∧ m b = ξ) := by
      rintro ⟨ha, hb⟩
      exact hab (ha.trans hb.symm)
    simp [hab, hn]

lemma convolution {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (v : G → ℂ) (hv : ∀ χ, v χ⁻¹ = star (v χ)) (ξ : G) :
    (∑ χ, v (ξ * χ) * star (v χ)) =
      ∑ a, ∑ b, if a * b = ξ then v a * v b else 0 := by
  classical
  calc
    _ = ∑ b, v (ξ * b⁻¹) * v b := by
      apply Fintype.sum_equiv (Equiv.inv G)
      intro χ
      simp [hv]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      have heq (a : G) : a * b = ξ ↔ a = ξ * b⁻¹ := by
        constructor
        · intro h
          calc
            a = a * b * b⁻¹ := by group
            _ = ξ * b⁻¹ := by rw [h]
        · intro h
          rw [h]
          group
      simp [heq]

lemma gram_identity {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (v : G → ℂ) (hv : ∀ χ, v χ⁻¹ = star (v χ)) :
    (∑ ξ ∈ (Finset.univ : Finset G).erase 1,
      Complex.normSq (∑ χ, v (ξ * χ) * star (v χ))) =
      ∑ α, ∑ β, ∑ γ, ∑ δ,
        if α * β = γ * δ ∧ α * β ≠ 1 then
          (v α * v β * star (v γ * v δ)).re else 0 := by
  classical
  have h := fiber_square (I := G × G) (1 : G)
    (fun p => p.1 * p.2) (fun p => v p.1 * v p.2)
  simp only [Fintype.sum_prod_type] at h
  simpa only [convolution v hv] using h

end EightHourEhG2


theorem Conjectures.EhMomentFrontier.EhR4G2 : (by
  classical
  exact ∀ (q : ℕ) [NeZero q] (v : DirichletCharacter ℂ q → ℂ),
    (∀ χ, v χ⁻¹ = star (v χ)) →
    let H := fun (q : ℕ) (v : DirichletCharacter ℂ q → ℂ) =>
      ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        Complex.normSq (∑ χ : DirichletCharacter ℂ q, v (ξ * χ) * star (v χ))
    H q v =
      ∑ α : DirichletCharacter ℂ q, ∑ β : DirichletCharacter ℂ q,
        ∑ γ : DirichletCharacter ℂ q, ∑ δ : DirichletCharacter ℂ q,
          if α * β = γ * δ ∧ α * β ≠ 1 then
            (v α * v β * star (v γ * v δ)).re else 0) := by
  classical
  intro q _ v hv
  convert EightHourEhG2.gram_identity v hv using 1
  dsimp only
  apply Finset.sum_congr
  · ext ξ
    simp only [Finset.mem_erase, Finset.mem_univ]
  · intro ξ _
    rfl

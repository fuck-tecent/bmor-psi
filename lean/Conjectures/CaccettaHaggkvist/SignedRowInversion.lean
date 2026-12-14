import Mathlib

noncomputable section
namespace T339
open Finset
variable {V : Type} [Fintype V]

def rows (k : ℕ) (N : V → Finset V) : (V → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun z i := (k : ℚ) * (∑ j ∈ N i, z j) - ∑ j, z j
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, sum_add_distrib]
    ring
  map_smul' a u := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_sum]
    ring

lemma reflect (T : (V → ℚ) →ₗ[ℚ] (V → ℚ))
    (h : ∀ z, (∀ i, 0 ≤ T z i) → ∀ i, 0 ≤ z i)
    (u v : V → ℚ) (le : ∀ i, T u i ≤ T v i) : ∀ i, u i ≤ v i := by
  have hh : ∀ i, 0 ≤ T (v-u) i := by
    rw [map_sub]
    exact fun i => sub_nonneg.mpr (le i)
  exact fun i => sub_nonneg.mp (h (v-u) hh i)

lemma bound : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Cone : Rel → Prop := fun A => ∀ z, (∀ i, 0 ≤ Act A z i) → ∀ i, 0 ≤ z i
    (∀ A, Cone A → (∀ w : Vec, ∃! z : Vec, ∀ i, Act A z i = w i) ∧ (∀ u v, (∀ i, Act A u i ≤ Act A v i) → ∀ i, u i ≤ v i))
) := by
  classical
  intro k V inst non Rel Out Vec Mass Tot Hit Act Cone A hc
  let T := rows k (Out A)
  have order := reflect T hc
  have inj : Function.Injective T := by
    intro u v e
    funext i
    exact le_antisymm (order u v (fun j => (congrFun e j).le) i)
      (order v u (fun j => (congrFun e j).ge) i)
  refine ⟨?_,order⟩
  intro w
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective inj w
  refine ⟨z,fun i => congrFun hz i,?_⟩
  intro y hy
  exact inj ((show T y = w from funext hy).trans hz.symm)

end T339
end

theorem Conjectures.CaccettaHaggkvist.SignedRowInversion : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Cone : Rel → Prop := fun A => ∀ z, (∀ i, 0 ≤ Act A z i) → ∀ i, 0 ≤ z i
    (∀ A, Cone A → (∀ w : Vec, ∃! z : Vec, ∀ i, Act A z i = w i) ∧ (∀ u v, (∀ i, Act A u i ≤ Act A v i) → ∀ i, u i ≤ v i))
) := by
  classical
  exact T339.bound

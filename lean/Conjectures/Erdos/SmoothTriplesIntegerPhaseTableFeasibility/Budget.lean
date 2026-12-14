import Conjectures.Erdos.SmoothTriplesIntegerPhaseTableFeasibility.Data

namespace Phase

theorem U_nonneg : ∀ a ∈ ({1,2,3,4,6}:Finset ℕ), ∀ d ∈ ({2,3}:Finset ℕ), 0 ≤ U a d := by
  intro a ha d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hd
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hd with rfl|rfl <;> decide +kernel

theorem budget :
    let J : Finset ℕ := {1,2,3,4,6}
    let W : ℤ := 10000000000
    let J₀ : ℤ := ∑ a ∈ J, ((12 / a : ℕ) : ℤ) * (∑ r ∈ Finset.range 12, C a r)
    let J₁ : ℤ := ∑ a ∈ J, ((12 / a : ℕ) : ℤ) * (∑ r ∈ Finset.range 12, A a r 0)
    let J₂ : ℤ := ∑ a ∈ J, ((12 / a : ℕ) : ℤ) *
      (∑ r ∈ Finset.range 12, ∑ i ∈ Finset.Icc 1 10, A a r i)
    let m : ℤ := 1000000000
    let l : ℤ := 306852819
    let u : ℤ := 306852820
    let R : ℤ := m^2 * J₀ + max (l * m * J₁) (u * m * J₁) +
      max (l^2 * J₂) (u^2 * J₂)
    10000000 * R < 690171 * 144 * W * m^2 := by
  decide +kernel

end Phase

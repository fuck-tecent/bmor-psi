import Mathlib.Data.Nat.Factors
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Basic

/- Statement from the spectral Chen project by Zhe Wei (nabla),
Higgsinos/goldbach at 8e970333. Independent proof for ZwsReflect. -/

theorem Conjectures.Goldbach.ZwsReflect : (by
  classical
  exact
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    ∀ N : ℕ, ∀ m ∈ I N, N-m ∈ I N ∧ N-(N-m) = m) := by
  intro I N m hm
  simp only [I, Finset.mem_filter, Finset.mem_range] at hm ⊢
  refine ⟨⟨by omega,by omega,by omega,?_⟩,by omega⟩
  let d := Nat.gcd (N-m) N
  have hd : d ∣ N := Nat.gcd_dvd_right _ _
  have ht : d ∣ N-m := Nat.gcd_dvd_left _ _
  have hx := Nat.dvd_sub hd ht
  rw [Nat.sub_sub_self hm.1.le] at hx
  have h1 := Nat.dvd_gcd hx hd
  rw [hm.2.2.2.gcd_eq_one] at h1
  exact Nat.eq_one_of_dvd_one h1

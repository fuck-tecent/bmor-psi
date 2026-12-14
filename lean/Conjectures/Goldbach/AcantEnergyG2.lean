import Mathlib
open scoped Pointwise

theorem Conjectures.Goldbach.AcantEnergyG2 : (by
  classical
  exact ∀ A : Finset ℤ, ((Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card = ∑ n ∈ ((A ×ˢ A).image (fun x : ℤ × ℤ => x.1+x.2)), (((A ×ˢ A).filter (fun x : ℤ × ℤ => x.1+x.2=n)).card)^2) := by
  classical
  intro A
  let e : (Fin 4 → ℤ) ≃ ((ℤ × ℤ) × (ℤ × ℤ)) := {
    toFun := fun f => ((f 0,f 1),(f 2,f 3))
    invFun := fun z => ![z.1.1,z.1.2,z.2.1,z.2.2]
    left_inv := by intro f;funext i;fin_cases i <;> rfl
    right_inv := by intro z;rfl }
  have he := Finset.addEnergy_eq_sum_sq' A A
  rw [Finset.addEnergy_eq_card_filter] at he
  convert he using 1
  · apply Finset.card_equiv e
    intro f
    simp [e, Fintype.mem_piFinset, Fin.forall_fin_succ, and_assoc] <;> rfl
  · have hs : ((A ×ˢ A).image fun x : ℤ × ℤ => x.1+x.2) = A+A := by
      ext x
      simp [Finset.mem_add, Finset.mem_image, Prod.exists, and_assoc]
    rw [hs]

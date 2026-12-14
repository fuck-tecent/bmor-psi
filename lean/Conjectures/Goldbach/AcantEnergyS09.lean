import Mathlib

theorem Conjectures.Goldbach.AcantEnergyS09 : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (A : Finset (ZMod n)), 0 ∈ A → (∀ x ∈ A, ∀ y ∈ A, x+y ∈ A) → (∀ x ∈ A, -x ∈ A) → ((Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun f : Fin 4 → ZMod n => f 0+f 1=f 2+f 3)).card = A.card^3) := by
  classical
  intro n inst A _ ha hn
  let T := A ×ˢ (A ×ˢ A)
  let g (z : ZMod n × (ZMod n × ZMod n)) : Fin 4 → ZMod n :=
    ![z.1,z.2.1,z.2.2,z.1+z.2.1-z.2.2]
  have hcard : T.card=A.card^3 := by simp [T]; ring
  rw [←hcard]
  apply Finset.card_bij' (fun f _ => (f 0,f 1,f 2)) (fun z _ => g z)
  · intro f hf
    have h := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1
    exact Finset.mem_product.mpr ⟨h 0,Finset.mem_product.mpr ⟨h 1,h 2⟩⟩
  · intro z hz
    obtain ⟨h1,h23⟩ := Finset.mem_product.mp hz
    obtain ⟨h2,h3⟩ := Finset.mem_product.mp h23
    apply Finset.mem_filter.mpr
    constructor
    · apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases i
      · exact h1
      · exact h2
      · exact h3
      · change z.1+z.2.1-z.2.2 ∈ A
        rw [sub_eq_add_neg]
        exact ha _ (ha _ h1 _ h2) _ (hn _ h3)
    · change _ = z.2.2+(z.1+z.2.1-z.2.2)
      dsimp [g];abel
  · intro f hf
    have he := (Finset.mem_filter.mp hf).2
    funext i
    fin_cases i <;> first | rfl | change f 0 + f 1 - f 2 = f 3; rw [he];abel
  · intro z _; rfl

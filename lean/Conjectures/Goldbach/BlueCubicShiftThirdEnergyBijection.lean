import Mathlib

theorem Conjectures.Goldbach.BlueCubicShiftThirdEnergyBijection : (by
  classical
  exact
    ∀ (N : ℤ) (A : Finset ℕ),
      let S := A.image (fun a => N - 2*(a : ℤ)^3)
      let energy := fun (F : Finset ℤ) =>
        ((Finset.univ : Finset ((Fin 3 → ↥F) × (Fin 3 → ↥F))).filter (fun z =>
          (∑ i, (z.1 i : ℤ)) = ∑ i, (z.2 i : ℤ))).card
      let cubes := ((Finset.univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter (fun z =>
        (∑ i, ((z.1 i : ℕ) : ℤ)^3) = ∑ i, ((z.2 i : ℕ) : ℤ)^3)).card
      energy S = cubes) := by
  classical
  intro N A
  let shift : ℕ → ℤ := fun a => N - 2*(a : ℤ)^3
  let S := A.image shift
  have hS : (A.image (fun a => N - 2*(a : ℤ)^3)) = S := by
    ext x
    simp [S, shift, Finset.bind_def, Finset.pure_def, Finset.mem_sup]
  let forward : ↥A → ↥S := fun a =>
    ⟨shift a, Finset.mem_image.mpr ⟨a, a.property, rfl⟩⟩
  have hinj : Function.Injective forward := by
    intro a b hab
    apply Subtype.ext
    have hv := congrArg Subtype.val hab
    have hp : (a.val : ℤ)^3 = (b.val : ℤ)^3 := by
      dsimp only [forward, shift] at hv
      omega
    have hc := (show Odd (3 : ℕ) by decide).pow_injective hp
    exact_mod_cast hc
  have hsurj : Function.Surjective forward := by
    rintro ⟨x, hx⟩
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
    exact ⟨⟨a, ha⟩, Subtype.ext hax⟩
  let e : ↥A ≃ ↥S := Equiv.ofBijective forward ⟨hinj, hsurj⟩
  let t : (Fin 3 → ↥A) ≃ (Fin 3 → ↥S) := Equiv.piCongrRight (fun _ => e)
  let pair := Equiv.prodCongr t t
  have hsum (a : Fin 3 → ↥A) :
      (∑ i, ((t a) i : ℤ)) = 3*N - 2*(∑ i, ((a i : ℕ) : ℤ)^3) := by
    change (∑ i : Fin 3, (N - 2*((a i : ℕ) : ℤ)^3)) = _
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  dsimp only
  rw [hS]
  change ((Finset.univ : Finset ((Fin 3 → ↥S) × (Fin 3 → ↥S))).filter
    (fun z => (∑ i, (z.1 i : ℤ)) = ∑ i, (z.2 i : ℤ))).card = _
  symm
  apply Finset.card_equiv pair
  intro z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (∑ i, ((z.1 i : ℕ) : ℤ)^3) = (∑ i, ((z.2 i : ℕ) : ℤ)^3) ↔
    (∑ i, ((t z.1) i : ℤ)) = (∑ i, ((t z.2) i : ℤ))
  rw [hsum, hsum]
  omega

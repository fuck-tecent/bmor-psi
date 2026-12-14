import Mathlib

theorem Conjectures.Goldbach.Ogp10Bessel : (by
  classical
  exact
    ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ), ψ ≠ 1 → (2 : F) ≠ 0 → ∀ a : F,
    (∑ z : F, (quadraticChar F (z^2-1) : ℂ)*ψ (a*z)) =
    (∑ t : Fˣ, ψ ((a/2)*(t : F)+(a/2)*↑(t⁻¹))) - (if a = 0 then (Fintype.card F : ℂ) else 0)) := by
  classical
  intro F _ _ ψ hψ h2 a
  have hc : ringChar F ≠ 2 := by
    intro h
    apply h2
    have := ringChar.Nat.cast_ringChar (R := F)
    rw [h] at this
    exact_mod_cast this
  have h1 : ∀ z : F, (quadraticChar F (z^2-1) : ℂ) =
      ((Finset.univ.filter (fun x : F => x^2 = z^2-1)).card : ℂ) - 1 := by
    intro z
    have := quadraticChar_card_sqrts hc (z^2-1)
    rw [Set.toFinset_ofPred] at this
    have h' : ((quadraticChar F (z^2-1) : ℤ) : ℂ) = (((Finset.univ.filter (fun x : F => x^2 = z^2-1)).card : ℤ) : ℂ) - 1 := by
      rw [this]; push_cast; ring
    simpa using h'
  have hs : (∑ z : F, ψ (a*z)) = if a = 0 then (Fintype.card F : ℂ) else 0 := by
    split_ifs with ha
    · subst ha; simp
    · rw [Fintype.sum_bijective (fun z => a*z) (mulLeft_bijective₀ a ha) (fun z => ψ (a*z)) (fun z => ψ z) (fun z => rfl)]
      exact AddChar.sum_eq_zero_of_ne_one hψ
  have h3 : (∑ z : F, ((Finset.univ.filter (fun x : F => x^2 = z^2-1)).card : ℂ) * ψ (a*z)) =
      ∑ t : Fˣ, ψ ((a/2)*(t : F)+(a/2)*↑(t⁻¹)) := by
    have e1 : (∑ z : F, ((Finset.univ.filter (fun x : F => x^2 = z^2-1)).card : ℂ) * ψ (a*z)) =
        ∑ p ∈ (Finset.univ.filter (fun p : F × F => p.2^2 = p.1^2-1)), ψ (a*p.1) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      split_ifs <;> simp
    rw [e1]
    symm
    refine Finset.sum_nbij' (fun t : Fˣ => (((t:F) + (t:F)⁻¹)/2, ((t:F) - (t:F)⁻¹)/2))
      (fun p => if h : p.1 + p.2 = 0 then 1 else Units.mk0 (p.1+p.2) h) ?_ ?_ ?_ ?_ ?_
    · intro t _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ht : (t:F) ≠ 0 := t.ne_zero
      field_simp
      ring
    · intro p _
      simp
    · intro t _
      have ht : (t:F) ≠ 0 := t.ne_zero
      have e : ((t:F) + (t:F)⁻¹)/2 + ((t:F) - (t:F)⁻¹)/2 = t := by field_simp; ring
      simp only [e, ht, dite_false]
      ext; simp
    · intro p hp
      replace hp : p.2^2 = p.1^2-1 := by simpa using hp
      have hu : (p.1 - p.2) * (p.1 + p.2) = 1 := by linear_combination -hp
      have hne : p.1 + p.2 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hu; exact zero_ne_one hu
      have hinv : (p.1 + p.2)⁻¹ = p.1 - p.2 := (eq_inv_of_mul_eq_one_left hu).symm
      simp only [hne, dite_false, Units.val_mk0, hinv]
      ext <;> simp <;> field_simp <;> ring
    · intro t _
      simp only [Units.val_inv_eq_inv_val]
      congr 1
      ring
  calc (∑ z : F, (quadraticChar F (z^2-1) : ℂ)*ψ (a*z))
      = (∑ z : F, ((Finset.univ.filter (fun x : F => x^2 = z^2-1)).card : ℂ) * ψ (a*z)) - ∑ z : F, ψ (a*z) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [h1]; ring
    _ = _ := by rw [h3, hs]

import Mathlib

theorem Conjectures.Goldbach.AgfWaringEisensteinNonramifiedCubeModEighteen : (by
  classical
  exact
    (∀ p : QuadraticAlgebra ℤ (-1) (-1),
      ¬ ((⟨1, -1⟩ : QuadraticAlgebra ℤ (-1) (-1)) ∣ p) →
      (18 : ℤ) ∣ (p ^ 3).im) ∧
    (∀ (s : ℕ) (f : Fin s → QuadraticAlgebra ℤ (-1) (-1)),
      (∀ i : Fin s, ¬ ((⟨1, -1⟩ : QuadraticAlgebra ℤ (-1) (-1)) ∣ f i)) →
      (18 : ℤ) ∣ (∑ i : Fin s, (f i) ^ 3).im)) := by
  have single : ∀ p : QuadraticAlgebra ℤ (-1) (-1),
      ¬ ((⟨1, -1⟩ : QuadraticAlgebra ℤ (-1) (-1)) ∣ p) → (18 : ℤ) ∣ (p ^ 3).im := by
    intro p hp
    obtain ⟨x, y⟩ := p
    have h3 : ¬ (3 : ℤ) ∣ x + y := by
      rintro ⟨d, hd⟩
      apply hp
      refine ⟨⟨x - d, d⟩, ?_⟩
      rw [QuadraticAlgebra.mk_mul_mk]
      simp only [QuadraticAlgebra.mk.injEq]
      constructor <;> linarith
    have e : ((⟨x, y⟩ : QuadraticAlgebra ℤ (-1) (-1)) ^ 3).im = 3 * (x * y * (x - y)) := by
      simp only [pow_succ, pow_zero, one_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul]
      ring
    rw [e]
    have d2 : (2 : ℤ) ∣ x * y * (x - y) := by
      have : Even (x * y * (x - y)) := by
        rw [Int.even_mul, Int.even_mul, Int.even_sub]
        tauto
      exact even_iff_two_dvd.mp this
    have d3 : (3 : ℤ) ∣ x * y * (x - y) := by
      have h3' : ¬ ((x : ZMod 3) + (y : ZMod 3) = 0) := by
        intro hc
        apply h3
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y) 3).mp (by push_cast; exact hc)
        exact_mod_cast this
      have : ((x * y * (x - y) : ℤ) : ZMod 3) = 0 := by
        push_cast
        generalize (x : ZMod 3) = X at h3' ⊢
        generalize (y : ZMod 3) = Y at h3' ⊢
        revert X Y
        decide
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp this
      exact_mod_cast this
    generalize x * y * (x - y) = N at d2 d3
    omega
  refine ⟨single, ?_⟩
  intro s f hf
  let φ : QuadraticAlgebra ℤ (-1) (-1) →+ ℤ :=
    { toFun := fun z => z.im, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs : (∑ i : Fin s, (f i) ^ 3).im = ∑ i : Fin s, ((f i) ^ 3).im := map_sum φ _ _
  rw [hs]
  exact Finset.dvd_sum (fun i _ => single (f i) (hf i))

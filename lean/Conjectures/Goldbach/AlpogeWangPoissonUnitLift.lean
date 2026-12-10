import Mathlib

theorem Conjectures.Goldbach.AlpogeWangPoissonUnitLift : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    ∀ (g h : ℕ), 0 < g → 0 < h → ∀ (f a : ℤ),
      (∑ j ∈ Finset.range g,
        e ((f : ℝ)*((a : ℝ)+(j : ℝ)*(h : ℝ))/((g : ℝ)*(h : ℝ)))) =
        if (g : ℤ) ∣ f then
          (g : ℂ)*e (((f/(g : ℤ) : ℤ) : ℝ)*(a : ℝ)/(h : ℝ))
        else 0) := by
  classical
  intro e g h hg hh f a
  let : NeZero g := ⟨hg.ne'⟩
  have hg' : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  let base := e ((f : ℝ)*a/(g*h))
  have factor (j : ℕ) :
      e ((f : ℝ)*((a : ℝ)+(j : ℝ)*h)/((g : ℝ)*h)) =
        base * ZMod.stdAddChar ((j : ZMod g)*(f : ZMod g)) := by
    have he : (f : ℝ)*((a : ℝ)+(j : ℝ)*h)/((g : ℝ)*h) =
        (f : ℝ)*a/(g*h) + (j : ℝ)*f/g := by field_simp <;> ring
    rw [he]
    have hc := ZMod.stdAddChar_coe (N := g) ((j : ℤ)*f)
    push_cast at hc
    rw [hc]
    dsimp [base, e]
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  have hs : (∑ j ∈ Finset.range g, ZMod.stdAddChar ((j : ZMod g)*(f : ZMod g))) =
      ∑ x : ZMod g, ZMod.stdAddChar (x*(f : ZMod g)) := by
    apply Finset.sum_bij' (fun (j : ℕ) _ => (j : ZMod g)) (fun (x : ZMod g) _ => x.val)
    · simp
    · intro x _; exact Finset.mem_range.mpr x.val_lt
    · intro j hj; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
    · intro x _; exact ZMod.natCast_zmod_val x
    · intros; rfl
  simp_rw [factor]
  rw [← Finset.mul_sum, hs, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar g)]
  by_cases hd : (g : ℤ) ∣ f
  · rw [ite_eq_left hd, ite_eq_left ((ZMod.intCast_zmod_eq_zero_iff_dvd f g).mpr hd), ZMod.card, mul_comm]
    congr 1
    dsimp [base]
    congr 1
    have hf : f / (g : ℤ) * (g : ℤ) = f := Int.ediv_mul_cancel hd
    have hr : ((f / (g : ℤ) : ℤ) : ℝ) * (g : ℝ) = (f : ℝ) := by exact_mod_cast hf
    field_simp
    linear_combination -(a : ℝ) * hr
  · rw [ite_eq_right hd, ite_eq_right (fun hz => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd f g).mp hz))]
    simp

import Mathlib

theorem Conjectures.FiveFlow.PlaneCollisionMass : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Zeros : (E → K) → Finset E := fun f => Finset.univ.filter (fun e => f e = 0)
    let Cycle : E → (E → ℤ) → Prop := fun d u => u d = 1 ∧ (∀ e, |u e| ≤ 1 ∧ (t e = h e → u e = 0)) ∧ ∀ x, ZI t h u x = 0
    let Line : (E → K) → (E → ℤ) → K → (E → K) := fun f u a e => f e + a * (u e : K)
    let Rect : E → E → (E → ℤ) → (E → ℤ) → Prop := fun d b u v => d ≠ b ∧ Cycle d u ∧ Cycle b v ∧ u b = 0 ∧ v d = 0
    let Plane : (E → K) → (E → ℤ) → (E → ℤ) → K × K → (E → K) := fun f u v z => Line (Line f u z.1) v z.2
    let Covered : (E → K) → (E → ℤ) → (E → ℤ) → Finset (K × K) := fun f u v => Finset.univ.filter (fun z => (Zeros (Plane f u v z)).Nonempty)
    let BasePlane : E → E → (E → ℤ) → (E → ℤ) → (E → K) → Prop := fun d b u v f => Circ t h f ∧ f d = 0 ∧ f b = 0 ∧ ∀ e, u e = 0 → v e = 0 → f e ≠ 0
    let Area : (E → ℤ) → (E → ℤ) → ℕ := fun u v => (Finset.univ.filter (fun e => u e ≠ 0 ∨ v e ≠ 0)).card
    let ExcessPlane : (E → K) → (E → ℤ) → (E → ℤ) → ℕ := fun f u v => ∑ z : K × K, ((Zeros (Plane f u v z)).card - 1)
    (∀ d b u v f, Rect d b u v → BasePlane d b u v f → 5 * Area u v = ExcessPlane f u v + (Covered f u v).card)) := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro V E _ _ _ _ t h
  dsimp only
  intro d b u v f hRect hBase
  have hcast : ∀ (w : E → ℤ), (∀ e, |w e| ≤ 1) → ∀ e, (w e : ZMod 5) = 0 ↔ w e = 0 := by
    intro w hw e
    have hcases : w e = -1 ∨ w e = 0 ∨ w e = 1 := by
      have h1 : -1 ≤ w e ∧ w e ≤ 1 := abs_le.mp (hw e)
      omega
    rcases hcases with he | he | he <;> simp [he]
  have hu_cast := hcast u (fun e => (hRect.2.1.2.1 e).1)
  have hv_cast := hcast v (fun e => (hRect.2.2.1.2.1 e).1)
  let Z : ZMod 5 × ZMod 5 → Finset E :=
    fun z => Finset.univ.filter (fun e => f e + z.1 * (u e : ZMod 5) + z.2 * (v e : ZMod 5) = 0)
  have hrow : ∀ e : E,
      (Finset.univ.filter (fun z : ZMod 5 × ZMod 5 =>
        f e + z.1 * (u e : ZMod 5) + z.2 * (v e : ZMod 5) = 0)).card =
      if u e ≠ 0 ∨ v e ≠ 0 then 5 else 0 := by
    intro e
    by_cases hu : u e ≠ 0
    · have hu0 : (u e : ZMod 5) ≠ 0 := mt (hu_cast e).mp hu
      have himg : Finset.univ.filter (fun z : ZMod 5 × ZMod 5 =>
          f e + z.1 * (u e : ZMod 5) + z.2 * (v e : ZMod 5) = 0) =
          Finset.univ.image (fun y : ZMod 5 => (-(f e + y * (v e : ZMod 5)) * (u e : ZMod 5)⁻¹, y)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
        constructor
        · intro hzero
          refine ⟨y, ?_, rfl⟩
          apply mul_right_cancel₀ hu0
          rw [mul_assoc, inv_mul_cancel₀ hu0, mul_one]
          linear_combination -hzero
        · rintro ⟨y', hx, rfl⟩
          rw [← hx, mul_assoc, inv_mul_cancel₀ hu0, mul_one]
          ring
      rw [himg, Finset.card_image_of_injective _ (fun y₁ y₂ h => (Prod.mk.inj h).2)]
      simp [hu]
    · have hu : u e = 0 := not_ne_iff.mp hu
      by_cases hv : v e ≠ 0
      · have hv0 : (v e : ZMod 5) ≠ 0 := mt (hv_cast e).mp hv
        have himg : Finset.univ.filter (fun z : ZMod 5 × ZMod 5 =>
            f e + z.1 * (u e : ZMod 5) + z.2 * (v e : ZMod 5) = 0) =
            Finset.univ.image (fun x : ZMod 5 => (x, -(f e + x * (u e : ZMod 5)) * (v e : ZMod 5)⁻¹)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
          constructor
          · intro hzero
            refine ⟨x, rfl, ?_⟩
            apply mul_right_cancel₀ hv0
            rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one]
            linear_combination -hzero
          · rintro ⟨x', rfl, hy⟩
            rw [← hy, mul_assoc, inv_mul_cancel₀ hv0, mul_one]
            ring
        rw [himg, Finset.card_image_of_injective _ (fun x₁ x₂ h => (Prod.mk.inj h).1)]
        simp [hv]
      · have hv : v e = 0 := not_ne_iff.mp hv
        have hfe : f e ≠ 0 := hBase.2.2.2 e hu hv
        have hempty : Finset.univ.filter (fun z : ZMod 5 × ZMod 5 =>
            f e + z.1 * (u e : ZMod 5) + z.2 * (v e : ZMod 5) = 0) = ∅ := by
          ext z
          simp [hu, hv, hfe]
        rw [hempty]
        simp [hu, hv]
  have hdouble : 5 * (Finset.univ.filter (fun e => u e ≠ 0 ∨ v e ≠ 0)).card =
      ∑ z : ZMod 5 × ZMod 5, (Z z).card := by
    calc
      5 * (Finset.univ.filter (fun e => u e ≠ 0 ∨ v e ≠ 0)).card
          = ∑ e : E, if u e ≠ 0 ∨ v e ≠ 0 then 5 else 0 := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
      _ = ∑ e : E, (Finset.univ.filter (fun z : ZMod 5 × ZMod 5 =>
            f e + z.1 * (u e : ZMod 5) + z.2 * (v e : ZMod 5) = 0)).card :=
            Finset.sum_congr rfl fun e _ => (hrow e).symm
      _ = ∑ e : E, ∑ z : ZMod 5 × ZMod 5,
            if f e + z.1 * (u e : ZMod 5) + z.2 * (v e : ZMod 5) = 0 then 1 else 0 :=
            Finset.sum_congr rfl fun e _ => by simp [Finset.sum_boole]
      _ = ∑ z : ZMod 5 × ZMod 5, ∑ e : E,
            if f e + z.1 * (u e : ZMod 5) + z.2 * (v e : ZMod 5) = 0 then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ z : ZMod 5 × ZMod 5, (Z z).card :=
            Finset.sum_congr rfl fun z _ => by simp [Z, Finset.sum_boole]
  rw [hdouble]
  have hcov : (Finset.univ.filter (fun z : ZMod 5 × ZMod 5 => (Z z).Nonempty)).card =
      ∑ z : ZMod 5 × ZMod 5, if (Z z).Nonempty then 1 else 0 := by
    simp [Finset.sum_boole]
  rw [hcov, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  change (Z z).card = (Z z).card - 1 + if (Z z).Nonempty then 1 else 0
  by_cases hne : (Z z).Nonempty
  · have hpos : 1 ≤ (Z z).card := Finset.card_pos.mpr hne
    simp [hne, hpos]
  · have hzero : (Z z).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    simp [hne, hzero]

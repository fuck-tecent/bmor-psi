import Mathlib

theorem Conjectures.CaccettaHaggkvist.RepeatMassFloor : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Chordless : Rel → Finset V → Prop := fun A S => S.card = k + 1 ∧ (∀ v ∈ S, (S ∩ Out A v).card = 1) ∧ (∀ v ∈ S, (S ∩ Out (Rev A) v).card = 1)
    let Mouth : Rel → Finset V → V → ℕ := fun A S w => (S ∩ Out (Rev A) w).card
    let Extra : Rel → Finset V → V → ℕ := fun A S w => Mouth A S w - 1
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Exterior : Finset V → Finset V := fun S => Finset.univ \ S
    let RepeatMass : Rel → Vec → Finset V → ℚ := fun A x S => ∑ w ∈ Exterior S, x w * (Extra A S w : ℚ)
    (2 ≤ k → ∀ A x S, Flat A x → Chordless A S → Level x + 1 ≤ RepeatMass A x S)) := by
  classical
  intro k V _ _ Rel Out Rev Vec Mass Tot Hit Act Flat Chordless Mouth Extra Level Exterior
    RepeatMass hk A x S hx hS
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hlevel : (k : ℚ) * Level x = Tot x + 1 := by
    dsimp only [Level]
    field_simp
  have row (v : V) : Hit A x v = Level x := by
    apply mul_left_cancel₀ hk0
    rw [hlevel]
    have he := hx.2 v
    change (k : ℚ) * Hit A x v - Tot x = 1 at he
    linarith
  have incidence : ∑ w, x w * (Mouth A S w : ℚ) = ((k : ℚ) + 1) * Level x := by
    trans ∑ v ∈ S, Hit A x v
    · simp only [Hit, Mass, Out, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have e : S ∩ Out (Rev A) w = S.filter (fun v => A v w) := by
        ext v
        simp [Out, Rev]
      dsimp only [Mouth]
      rw [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · simp only [row, Finset.sum_const, nsmul_eq_mul, hS.1, Nat.cast_add, Nat.cast_one]
  have inside : ∑ w ∈ S, x w * (Mouth A S w : ℚ) = ∑ w ∈ S, x w := by
    refine Finset.sum_congr rfl fun w hw => ?_
    have he : Mouth A S w = 1 := hS.2.2 w hw
    rw [he, Nat.cast_one, mul_one]
  have outside : ∑ w ∈ Exterior S, x w * (Mouth A S w : ℚ) ≤
      (∑ w ∈ Exterior S, x w) + RepeatMass A x S := by
    dsimp only [RepeatMass]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have e : (Mouth A S w : ℚ) ≤ 1 + (Extra A S w : ℚ) := by
      exact_mod_cast (show Mouth A S w ≤ 1 + Extra A S w by dsimp only [Extra]; omega)
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left e (hx.1 w).le
  have total : (∑ w ∈ Exterior S, x w) + ∑ w ∈ S, x w = Tot x :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have combined : (∑ w ∈ Exterior S, x w * (Mouth A S w : ℚ)) +
      ∑ w ∈ S, x w * (Mouth A S w : ℚ) = ((k : ℚ) + 1) * Level x :=
    (Finset.sum_sdiff (f := fun w => x w * (Mouth A S w : ℚ)) (Finset.subset_univ S)).trans incidence
  rw [inside, add_mul, one_mul, hlevel] at combined
  linarith

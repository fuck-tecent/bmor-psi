import Mathlib

theorem Conjectures.CaccettaHaggkvist.MarginalImbalance : (by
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
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Pair : Rel → Vec → Vec → Prop := fun A x y => Flat A x ∧ Flat (Rev A) y ∧ Tot x = Tot y
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Swing : Rel → Vec → Vec → Prop := fun A x y => x = y ∨ ∃ i j, Hit A y i < Level x ∧ Level x < Hit A y j
    (2 ≤ k → ∀ A x y, Atomic A → Pair A x y → Swing A x y)) := by
  classical
  intro k V _ _ Rel Out Rev Vec Mass Tot Hit Act Atomic Flat Pair Level Swing hk A x y ha hp
  obtain ⟨⟨xp, xf⟩, ⟨yp, yf⟩, he⟩ := hp
  have hk' : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hH (i : V) : Hit (Rev A) y i = Level x := by
    change Hit (Rev A) y i = (Tot x + 1) / (k : ℚ)
    apply (eq_div_iff hk'.ne').mpr
    have hi : (k : ℚ) * Hit (Rev A) y i - Tot y = 1 := yf i
    linarith
  have hav : (∑ i, y i * Hit A y i) = ∑ i, y i * Level x := by
    calc
      _ = ∑ i, ∑ j, if A i j then y i * y j else 0 := by
        simp only [Hit, Mass, Out, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      _ = ∑ j, ∑ i, if A i j then y i * y j else 0 := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [← hH j, mul_comm]
        simp only [Hit, Mass, Out, Rev, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  by_cases h : ∀ i, Hit A y i = Level x
  · left
    obtain ⟨a, _, hmin⟩ := Finset.exists_min_image Finset.univ
      (fun i => x i / y i) Finset.univ_nonempty
    let r := x a / y a
    have hmin' (i : V) : r * y i ≤ x i :=
      (le_div_iff₀ (yp i)).mp (hmin i (Finset.mem_univ i))
    have hr : 1 ≤ r := by
      by_contra! hlt
      let z : Vec := fun i => x i - r * y i
      have zn (i : V) : 0 ≤ z i := sub_nonneg.mpr (hmin' i)
      have hz : Tot z = Tot x - r * Tot y := by
        simp only [Tot, z, Finset.sum_sub_distrib, Finset.mul_sum]
      have ht : 0 < Tot y := Finset.sum_pos (fun i _ => yp i) Finset.univ_nonempty
      have zt : 0 < Tot z := by
        rw [hz, he]
        nlinarith
      have za (i : V) (_ : 0 < z i) : 0 < Act A z i := by
        have hit : Hit A z i = Hit A x i - r * Hit A y i := by
          simp only [Hit, Mass, z, Finset.sum_sub_distrib, Finset.mul_sum]
        have hy : (k : ℚ) * Hit A y i - Tot y = 1 := by
          rw [h i, ← hH i]
          exact yf i
        have hx : (k : ℚ) * Hit A x i - Tot x = 1 := xf i
        change 0 < (k : ℚ) * Hit A z i - Tot z
        rw [hit, hz]
        linarith [congrArg (fun n : ℚ => r * n) hy]
      have z0 : z a = 0 := sub_eq_zero.mpr (div_mul_cancel₀ (x a) (yp a).ne').symm
      exact (ha z zn zt za a).ne z0.symm
    have yx (i : V) (_ : i ∈ Finset.univ) : y i ≤ x i :=
      (le_mul_of_one_le_left (yp i).le hr).trans (hmin' i)
    funext i
    exact ((Finset.sum_eq_sum_iff_of_le yx).mp he.symm i (Finset.mem_univ i)).symm
  · right
    have below : ∃ i, Hit A y i < Level x := by
      by_contra! hle
      apply h
      intro i
      have b := (Finset.sum_eq_sum_iff_of_le
        (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (hle j) (yp j).le)).mp
        hav.symm i (Finset.mem_univ i)
      exact (mul_left_cancel₀ (yp i).ne' b).symm
    have above : ∃ j, Level x < Hit A y j := by
      by_contra! hle
      apply h
      intro i
      have b := (Finset.sum_eq_sum_iff_of_le
        (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (hle j) (yp j).le)).mp
        hav i (Finset.mem_univ i)
      exact mul_left_cancel₀ (yp i).ne' b
    obtain ⟨i, hi⟩ := below
    obtain ⟨j, hj⟩ := above
    exact ⟨i, j, hi, hj⟩

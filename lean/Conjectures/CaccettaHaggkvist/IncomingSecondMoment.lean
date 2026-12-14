import Mathlib

theorem Conjectures.CaccettaHaggkvist.IncomingSecondMoment : (by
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
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Sq : Vec → ℚ := fun x => ∑ v, x v ^ 2
    let Rate : ℚ := 1 - 1 / (k : ℚ)
    let Cap : Vec → ℚ := fun x => (Tot x + 1) * Rate ^ (k-1) - 1
    let GlobalBound : Vec → Prop := fun x => Sq x + Level x * Tot x ≤ Cap x * Tot x
    let Radial : Rel → Vec → Prop := fun A x => ∀ u, x u + Hit (Rev A) x u ≤ Cap x
    (2 ≤ k → ∀ A x, Flat A x → Radial A x → GlobalBound x)) := by
  classical
  intro k V _ _ Rel Out Rev Vec Mass Tot Hit Act Flat Level Sq Rate Cap GlobalBound Radial
    hk A x flat radial
  have level : ∀ v, Hit A x v = Level x := by
    intro v
    have h : (k:ℚ) * Hit A x v - Tot x = 1 := flat.2 v
    have hp : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
    apply (eq_div_iff hp.ne').2
    linarith
  have swap : (∑ u, Hit (Rev A) x u * x u) = ∑ v, Hit A x v * x v := by
    change (∑ u, (∑ v ∈ Finset.univ.filter (fun v => A v u), x v) * x u) =
      ∑ v, (∑ u ∈ Finset.univ.filter (A v), x u) * x v
    simp only [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by
      by_cases h : A v u <;> simp [h, mul_comm]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun v _ => mul_le_mul_of_nonneg_right (radial v) (flat.1 v).le)
  simp only [add_mul, Finset.sum_add_distrib] at h
  rw [swap] at h
  simp only [level, ← Finset.mul_sum, ← sq] at h
  exact h

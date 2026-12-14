import Mathlib

theorem Conjectures.CaccettaHaggkvist.AtomSizeFloor : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Cuts : Rel → Vec → Prop := fun A x => ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ v ∉ S, 1 + Mass x S ≤ (k : ℚ) * Mass x (S ∩ Out A v)
    (2 ≤ k → ∀ A x, Avoid A → Flat A x → Cuts A x → ∀ i, 1 ≤ ((k : ℚ)-1) * x i)) := by
  classical
  intro k V _ _ Rel Out Walk Avoid Vec Mass Tot Hit Act Flat Cuts hk2 A x hAvoid ⟨hxpos, hAct⟩ hCuts i
  have htot_pos : 0 < Tot x :=
    Finset.sum_pos (fun v _ => hxpos v) ⟨i, Finset.mem_univ i⟩
  have hhit_ne : Out A i ≠ ∅ := by
    intro hemp
    have hact := hAct i
    dsimp only [Act, Hit, Mass] at hact
    rw [hemp, Finset.sum_empty, mul_zero, zero_sub] at hact
    linarith
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hhit_ne
  have hAij : A i j := (Finset.mem_filter.mp hj).2
  have hji : j ≠ i := by
    intro hij
    subst hij
    exact hAvoid j 1 (by omega) (by omega) ⟨fun _ => j, rfl, rfl, fun _ _ => hAij⟩
  have hne_univ : ({i} : Finset V) ≠ Finset.univ := by
    intro heq
    have hmem : j ∈ ({i} : Finset V) := heq.symm ▸ Finset.mem_univ j
    exact hji (Finset.mem_singleton.mp hmem)
  obtain ⟨v, _, hv⟩ := hCuts {i} (Finset.singleton_nonempty i) hne_univ
  dsimp only [Mass] at hv
  rw [Finset.sum_singleton] at hv
  by_cases hiv : i ∈ Out A v
  · have hinter : ({i} : Finset V) ∩ Out A v = {i} := Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hiv)
    rw [hinter, Finset.sum_singleton] at hv
    linarith
  · have hinter : ({i} : Finset V) ∩ Out A v = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr hiv)
    rw [hinter, Finset.sum_empty, mul_zero] at hv
    have hxi := hxpos i
    linarith

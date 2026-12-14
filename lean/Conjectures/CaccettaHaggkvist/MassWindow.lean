import Mathlib

theorem Conjectures.CaccettaHaggkvist.MassWindow : (by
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
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Sq : Vec → ℚ := fun x => ∑ v, x v ^ 2
    let Rate : ℚ := 1 - 1 / (k : ℚ)
    let Cap : Vec → ℚ := fun x => (Tot x + 1) * Rate ^ (k-1) - 1
    let GlobalBound : Vec → Prop := fun x => Sq x + Level x * Tot x ≤ Cap x * Tot x
    let Cuts : Rel → Vec → Prop := fun A x => ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ v ∉ S, 1 + Mass x S ≤ (k : ℚ) * Mass x (S ∩ Out A v)
    (2 ≤ k → ∀ A x, Avoid A → Flat A x → Cuts A x → GlobalBound x → (Fintype.card V : ℚ) ≤ ((k : ℚ)-1) * Tot x ∧ 1 ≤ ((k : ℚ)-1) * (Cap x - Level x) ∧ 3 ≤ k)) := by
  classical
  intro k V _ _ Rel Out Walk Avoid Vec Mass Tot Hit Act Flat Level Sq Rate Cap GlobalBound Cuts
    hk2 A x hAvoid ⟨hxpos, hAct⟩ hCuts hGB
  have htot_pos : 0 < Tot x :=
    Finset.sum_pos (fun v _ => hxpos v) Finset.univ_nonempty
  have hatom : ∀ i : V, 1 ≤ ((k : ℚ) - 1) * x i := by
    intro i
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
    · have hinter : ({i} : Finset V) ∩ Out A v = {i} :=
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hiv)
      rw [hinter, Finset.sum_singleton] at hv
      linarith
    · have hinter : ({i} : Finset V) ∩ Out A v = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr hiv)
      rw [hinter, Finset.sum_empty, mul_zero] at hv
      have hxi := hxpos i
      linarith
  have hcard_le : (Fintype.card V : ℚ) ≤ ((k : ℚ) - 1) * Tot x := by
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hatom i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hsum
    exact hsum
  have hgap : 1 ≤ ((k : ℚ) - 1) * (Cap x - Level x) := by
    have hsq_term : ∀ i : V, x i ≤ ((k : ℚ) - 1) * x i ^ 2 := fun i => by
      have hm := mul_le_mul_of_nonneg_right (hatom i) (hxpos i).le
      linarith [sq (x i)]
    have hsum_sq : Tot x ≤ ((k : ℚ) - 1) * Sq x := by
      have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hsq_term i)
      dsimp only [Tot, Sq]
      rw [← Finset.mul_sum] at hs
      exact hs
    have hsq_ub : Sq x ≤ (Cap x - Level x) * Tot x := by
      dsimp only [GlobalBound] at hGB
      linarith
    have hkm1_nn : 0 ≤ (k : ℚ) - 1 := by
      have : (2 : ℚ) ≤ k := by exact_mod_cast hk2
      linarith
    have hprod : Tot x ≤ ((k : ℚ) - 1) * ((Cap x - Level x) * Tot x) :=
      hsum_sq.trans (mul_le_mul_of_nonneg_left hsq_ub hkm1_nn)
    nlinarith
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk_eq : k = 2 := by omega
    have hgap' := hgap
    subst hk_eq
    dsimp only [Cap, Level, Rate] at hgap'
    norm_num at hgap'
    linarith
  exact ⟨hcard_le, hgap, hk3⟩

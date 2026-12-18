import Mathlib

theorem Conjectures.Goldbach.Gs01CanonicalRunCover : (by
  classical
  exact
    ∀ A : Finset ℕ,
      let U := fun T : Finset (ℕ × ℕ) => T.biUnion (fun z => Finset.Ico z.1 z.2)
      let R := fun A : Finset ℕ => A.filter (fun x => x = 0 ∨ x-1 ∉ A)
      ∃ T : Finset (ℕ × ℕ), U T = A ∧ T.card = (R A).card ∧ ∀ x ∈ T, ∀ y ∈ T, x.1 < y.1 → x.2 < y.1) := by
  classical
  intro A U R
  have ex (a : ℕ) : ∃ b : ℕ, a ≤ b ∧ b ∉ A := by
    refine ⟨a + A.sup id + 1, by omega, fun h => ?_⟩
    have hle := Finset.le_sup (f := id) h
    simp only [id_eq] at hle
    omega
  let e := fun a => Nat.find (ex a)
  have spec (a) : a ≤ e a ∧ e a ∉ A := Nat.find_spec (ex a)
  have cover (n : ℕ) (hn : n ∈ A) : ∃ a ∈ R A, a ≤ n ∧ n < e a := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hs : n = 0 ∨ n-1 ∉ A
      · have ne : e n ≠ n := fun h => (spec n).2 (h.symm ▸ hn)
        exact ⟨n, Finset.mem_filter.mpr ⟨hn, hs⟩, le_rfl, lt_of_le_of_ne (spec n).1 ne.symm⟩
      push Not at hs
      obtain ⟨a, ha, lo, hi⟩ := ih (n-1) (by omega) hs.2
      have ne : e a ≠ n := fun h => (spec a).2 (h.symm ▸ hn)
      exact ⟨a, ha, by omega, by omega⟩
  refine ⟨(R A).image (fun a => (a, e a)), ?_, ?_, ?_⟩
  · ext n
    constructor
    · intro hn
      obtain ⟨p, hp, hn⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hn
      exact Classical.byContradiction fun h => Nat.find_min (ex a) hi ⟨lo, h⟩
    · intro hn
      obtain ⟨a, ha, lo, hi⟩ := cover n hn
      exact Finset.mem_biUnion.mpr ⟨(a, e a), Finset.mem_image.mpr ⟨a, ha, rfl⟩,
        Finset.mem_Ico.mpr ⟨lo, hi⟩⟩
  · exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  · intro x hx y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    change a < b → e a < b
    intro hab
    have hmiss := (Finset.mem_filter.mp hb).2.resolve_left (by omega)
    exact lt_of_le_of_lt (Nat.find_min' (ex a) (m := b-1) ⟨by omega, hmiss⟩) (by omega)

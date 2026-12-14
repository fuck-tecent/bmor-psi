import Mathlib

theorem Conjectures.Goldbach.ExploreSingularSeriesOddPrimeFactorMonotonicity : (letI := Classical.propDecidable;
∀ (N : ℕ), 2 ≤ N → 2 ∣ N →
  let oddP : Finset ℕ := N.primeFactors.filter (fun p : ℕ => 3 ≤ p);
  (1 ≤ ∏ p ∈ oddP, (((p : ℝ) - 1) / ((p : ℝ) - 2))) ∧
  ((∏ p ∈ oddP, (((p : ℝ) - 1) / ((p : ℝ) - 2))) = 1 ↔ oddP = ∅)) := by
  classical
  intro N _ _
  dsimp only
  set oddP : Finset ℕ := N.primeFactors.filter (fun p : ℕ => 3 ≤ p)
  have hgt : ∀ p ∈ oddP, (1 : ℝ) < ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    intro p hp
    have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    rw [one_lt_div (by linarith : (0 : ℝ) < (p : ℝ) - 2)]
    linarith
  have hge : ∀ p ∈ oddP, (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    fun p hp => (hgt p hp).le
  have hprod_ge : ∀ s : Finset ℕ,
      (∀ p ∈ s, (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2)) →
      (1 : ℝ) ≤ ∏ p ∈ s, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := fun s hs =>
    Finset.prod_induction _ (fun x : ℝ => (1 : ℝ) ≤ x) (fun _ _ ha hb => by nlinarith) le_rfl hs
  have h1 : (1 : ℝ) ≤ ∏ p ∈ oddP, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
    hprod_ge oddP hge
  have h2 : (∏ p ∈ oddP, (((p : ℝ) - 1) / ((p : ℝ) - 2))) = 1 ↔ oddP = ∅ := by
    constructor
    · intro heq
      by_contra hne
      obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hmul := (Finset.mul_prod_erase oddP (fun p => (((p : ℝ) - 1) / ((p : ℝ) - 2))) hq).symm
      have hrest : (1 : ℝ) ≤ ∏ p ∈ oddP.erase q, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
        hprod_ge (oddP.erase q) (fun p hp => hge p (Finset.mem_of_mem_erase hp))
      have hqgt : (1 : ℝ) < ((q : ℝ) - 1) / ((q : ℝ) - 2) := hgt q hq
      have hlt : (1 : ℝ) < ∏ p ∈ oddP, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
        rw [hmul]
        calc (1 : ℝ) = 1 * 1 := by ring
          _ < (((q : ℝ) - 1) / ((q : ℝ) - 2)) * 1 := by linarith
          _ ≤ (((q : ℝ) - 1) / ((q : ℝ) - 2)) *
                ∏ p ∈ oddP.erase q, (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
            mul_le_mul_of_nonneg_left hrest (by linarith)
      linarith
    · intro hemp
      rw [hemp, Finset.prod_empty]
  convert And.intro h1 h2

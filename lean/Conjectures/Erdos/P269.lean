import Conjectures.Erdos.P269.Part53

theorem Conjectures.Erdos.P269 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ≤ P.card →
  let a := Nat.nth (fun m : ℕ => 0 < m ∧ ∀ p ∈ m.primeFactors, p ∈ P)
  Irrational (∑' n : ℕ, (1 : ℝ) / (Finset.range (n+1)).lcm a)
)) := by
  intro P hp hc
  have he : Erdos269.HasPrimeFactorsIn (P : Set ℕ) =
      (fun m : ℕ => 0 < m ∧ ∀ p ∈ m.primeFactors, p ∈ P) := by
    funext m
    apply propext
    constructor
    · rintro ⟨hm, h⟩
      refine ⟨hm, fun p hmem => ?_⟩
      obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hmem
      exact h p hpr hd
    · rintro ⟨hm, h⟩
      exact ⟨hm, fun p hpr hd => h p (Nat.mem_primeFactors.mpr ⟨hpr, hd, hm.ne'⟩)⟩
  letI : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W) :=
    @Erdos269Proof.witnessIntegerLattice_discrete
  letI : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A)) :=
    fun A => Erdos269Proof.integerColumnSpace_full A
  have hi := Erdos269Proof.erdos269_exact.mp trivial P hp hc
  rw [Erdos269Proof.series_empty_prefix hp hc] at hi
  unfold Erdos269.partialLcm Erdos269.a at hi
  rw [he] at hi
  apply Irrational.of_natCast_add 1
  simpa only [Nat.cast_one] using hi

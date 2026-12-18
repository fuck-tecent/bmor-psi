import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.Goldbach.Gs04ErasePrimeSupport : (by
  classical
  exact
    let D := fun m : ℕ => (Finset.Icc 1 m).filter (fun d => d ∣ m ∧ Squarefree d)
    let P := fun m : ℕ => (Finset.Icc 1 m).filter (fun r => Nat.Prime r ∧ r ∣ m)
    ∀ m r : ℕ, 0 < m → r ∈ P m →
      (D m).filter (fun d => ¬ r ∣ d) = D (∏ s ∈ (P m).erase r,s)) := by
  classical
  intro D P m r hm hr
  have hrp : r.Prime := (Finset.mem_filter.mp hr).2.1
  have hP : P m = m.primeFactors := by
    apply Finset.ext
    intro p
    rw [Nat.mem_primeFactors_of_ne_zero hm.ne']
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h =>
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1.pos, Nat.le_of_dvd hm h.2⟩, h⟩⟩
  have hD (n d : ℕ) (hn : n ≠ 0) :
      d ∈ D n ↔ Squarefree d ∧ d.primeFactors ⊆ n.primeFactors := by
    constructor
    · intro h
      obtain ⟨hd, hs⟩ := (Finset.mem_filter.mp h).2
      exact ⟨hs, Nat.primeFactors_mono hd hn⟩
    · rintro ⟨hs, hsub⟩
      have hd := (Nat.prod_primeFactors_dvd_iff hn).mpr hsub
      rw [Nat.prod_primeFactors_of_squarefree hs] at hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero hs.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩, hd, hs⟩
  rw [hP]
  have hp : ∀ p ∈ m.primeFactors.erase r, Nat.Prime p :=
    fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp h).2
  have hn : (∏ p ∈ m.primeFactors.erase r, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p h => (hp p h).ne_zero
  apply Finset.ext
  intro d
  rw [Finset.mem_filter, hD m d hm.ne', hD _ d hn, Nat.primeFactors_prod hp,
    Finset.subset_erase, and_assoc]
  apply and_congr_right
  intro hs
  rw [Nat.mem_primeFactors_of_ne_zero hs.ne_zero, and_iff_right hrp]

import Mathlib

-- Source of the counting problem: Zhe Wei (nabla), Higgsinos/goldbach
-- 8e970333, chen-spectral/lean/SpectralChen/PaperCount.lean.
-- Independent proof by reflection of the central predicate.
namespace Conjectures.Goldbach.ZwsPartition_aux

theorem layers (m : ℕ) (hm : m ≠ 0) :
    (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r) ↔
    2 ≤ m ∧ (m.primeFactorsList.length = 1 ∨ m.primeFactorsList.length = 2) := by
  constructor
  · rintro (h | ⟨q,r,hq,hr,rfl⟩)
    · exact ⟨h.two_le, Or.inl (by rw [Nat.primeFactorsList_prime h]; rfl)⟩
    · refine ⟨hq.two_le.trans (Nat.le_mul_of_pos_right q hr.pos), Or.inr ?_⟩
      rw [(Nat.perm_primeFactorsList_mul hq.ne_zero hr.ne_zero).length_eq,
          Nat.primeFactorsList_prime hq, Nat.primeFactorsList_prime hr]
      rfl
  · rintro ⟨_, h⟩
    have prod := Nat.prod_primeFactorsList hm
    have primes : ∀ p ∈ m.primeFactorsList, Nat.Prime p :=
      fun _ hp => Nat.prime_of_mem_primeFactorsList hp
    match e : m.primeFactorsList with
    | [] => simp [e] at h
    | [q] =>
      simp [e] at prod primes
      exact Or.inl (prod ▸ primes)
    | [q,r] =>
      simp [e] at prod primes
      exact Or.inr ⟨q, r, primes.1, primes.2, prod.symm⟩
    | q::r::s::l => simp [e] at h

end Conjectures.Goldbach.ZwsPartition_aux

theorem Conjectures.Goldbach.ZwsPartition : (by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let R := fun N : ℕ => ((I N).filter (fun p => p.Prime ∧ P (N-p))).card
    let count := fun (N : ℕ) (A : ℕ → Prop) =>
      ((Finset.range N).filter (fun p : ℕ => p.Prime ∧ 2 ≤ N-p ∧ A (N-p))).card
    let first := fun m : ℕ => m.primeFactorsList.length = 1
    let second := fun m : ℕ => m.primeFactorsList.length = 2
    let outside := fun (N m : ℕ) => (first m ∨ second m) ∧ ¬ (N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    ∀ N : ℕ, count N first + count N second = count N (outside N) + R N) := by
  classical
  dsimp only
  intro N
  simp only [Finset.filter_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have lt := Finset.mem_range.mp hp
  have reflect :
      (N ≤ 4*(N-p) ∧ 4*(N-p) ≤ 3*N ∧ (N-p).Coprime N) ↔
      (N ≤ 4*p ∧ 4*p ≤ 3*N ∧ p.Coprime N) := by
    rw [Nat.coprime_self_sub_left lt.le]
    omega
  simp only [reflect, Conjectures.Goldbach.ZwsPartition_aux.layers (N-p) (by omega)]
  split_ifs <;> grind

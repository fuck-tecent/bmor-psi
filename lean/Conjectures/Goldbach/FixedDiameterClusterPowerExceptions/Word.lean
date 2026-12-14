import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Poly

/-!
A sieve monomial has one optional slot at each of finitely many primes.
Using total functions makes the operations of setting and forgetting a
letter independent of the set of allowed primes.
-/

namespace FixedCluster
open Finset
noncomputable section

abbrev SlotWord (K : ℕ) := ℕ → Option (Fin K)

def words (K : ℕ) (s : Finset ℕ) : Finset (SlotWord K) := by
  classical
  exact univ.image (fun f : (↥s → Option (Fin K)) =>
    fun p : ℕ => if hp : p ∈ s then f ⟨p, hp⟩ else none)

theorem mem_words {K : ℕ} {s : Finset ℕ} {u : SlotWord K} :
    u ∈ words K s ↔ ∀ p, p ∉ s → u p = none := by
  classical
  rw [words, mem_image]
  constructor
  · rintro ⟨f, -, rfl⟩ p hp
    simp [hp]
  · intro hu
    refine ⟨fun p => u p.val, mem_univ _, ?_⟩
    funext p
    by_cases hp : p ∈ s
    · simp [hp]
    · simp [hp, hu p hp]

def wordProd {K : ℕ} (s : Finset ℕ) (u : SlotWord K) : ℕ :=
  ∏ p ∈ s, if u p = none then 1 else p

def wordMon {K : ℕ} (s : Finset ℕ) (h : Fin K → ℤ) (u : SlotWord K) (t : ℤ) : ℝ :=
  ∏ p ∈ s, (u p).elim 1 (fun i => rp p (t - h i))

def subword {K : ℕ} (u v : SlotWord K) : Prop :=
  ∀ p, u p = none ∨ u p = v p

end
end FixedCluster

import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring

open Finset
namespace Estermann

def smallPairs (n : ℕ) := n.divisorsAntidiagonal.filter fun p => p.1 ≤ p.2
def diagonal (n : ℕ) := n.divisorsAntidiagonal.filter fun p => p.1 = p.2

theorem hyperbola (n : ℕ) :
    n.divisors.card + (diagonal n).card = 2 * (smallPairs n).card := by
  let D := n.divisorsAntidiagonal
  have hcard : D.card = n.divisors.card := by
    dsimp [D]
    rw [← Nat.map_div_right_divisors, card_map]
  have hsym : (D.filter fun p => p.2 ≤ p.1).card = (smallPairs n).card := by
    have hmap : (smallPairs n).map (Equiv.prodComm ℕ ℕ).toEmbedding =
        D.filter fun p => p.2 ≤ p.1 := by
      ext ⟨a,b⟩
      simp [smallPairs, D, Nat.mem_divisorsAntidiagonal, mul_comm, and_assoc]
    rw [← hmap, card_map]
  have hsplit : D = (smallPairs n) ∪ (D.filter fun p => p.2 ≤ p.1) := by
    ext p
    simp only [smallPairs, D, mem_union, mem_filter]
    exact ⟨fun h => (le_total p.1 p.2).imp (fun hle => ⟨h,hle⟩) (fun hle => ⟨h,hle⟩),
           fun h => h.elim And.left And.left⟩
  have hdiag : smallPairs n ∩ (D.filter fun p => p.2 ≤ p.1) = diagonal n := by
    ext p
    simp only [smallPairs, D, diagonal, mem_inter, mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, le_antisymm h.1.2 h.2.2⟩
    · rintro ⟨hp, he⟩
      exact ⟨⟨hp,he.le⟩,⟨hp,he.ge⟩⟩
  have h := card_union_add_card_inter (smallPairs n) (D.filter fun p => p.2 ≤ p.1)
  rw [← hsplit, hdiag, hsym, hcard] at h
  omega

theorem shifted_factor_identity (n f : ℕ) :
    (n.divisors.card : ℤ) * (n+f).divisors.card =
    (2 * ((smallPairs n).card : ℤ) - (diagonal n).card) *
    (2 * ((smallPairs (n+f)).card : ℤ) - (diagonal (n+f)).card) := by
  have h (m : ℕ) : (m.divisors.card : ℤ) + (diagonal m).card = 2 * (smallPairs m).card := by
    exact_mod_cast hyperbola m
  rw [show (n.divisors.card : ℤ) = _ - _ from eq_sub_of_add_eq (h n),
    show ((n+f).divisors.card : ℤ) = _ - _ from eq_sub_of_add_eq (h (n+f))]

end Estermann

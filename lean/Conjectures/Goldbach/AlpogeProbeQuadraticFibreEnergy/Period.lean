import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Defs

/-! Complete periods of simultaneous residue tests, via the Chinese remainder theorem. -/

open Finset
namespace ProbeSieve

private lemma modEq_period (D : Finset ℕ) {x y : ℕ}
    (hp : ∀ p ∈ D, Nat.Prime p)
    (h : ∀ p ∈ D, x % p = y % p) : Nat.ModEq (∏ p ∈ D, p) x y := by
  induction D using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert p D hne ih =>
    have hc : p.Coprime (∏ q ∈ D, q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq =>
        (Nat.coprime_primes (hp p (mem_insert_self _ _))
          (hp q (mem_insert_of_mem hq))).mpr ?_
      exact fun he => hne (he.symm ▸ hq)
    rw [prod_insert hne, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨h p (mem_insert_self _ _), ih (fun q hq => hp q (mem_insert_of_mem hq))
      (fun q hq => h q (mem_insert_of_mem hq))⟩

theorem period (D : Finset ℕ) (R : ℕ → Finset ℕ) (k : ℕ)
    (hp : ∀ p ∈ D, Nat.Prime p) (hv : Valid D R k) :
    ((Finset.range (∏ p ∈ D, p)).filter fun x => ∀ p ∈ D, x % p ∈ R p).card = k ^ D.card := by
  have hs : ∀ p ∈ D, p ≠ 0 := fun p h => (hp p h).ne_zero
  have hc : Set.Pairwise (↑D : Set ℕ) (Function.onFun Nat.Coprime (fun p => p)) :=
    fun _ hi _ hj h => (Nat.coprime_primes (hp _ hi) (hp _ hj)).mpr h
  have H : (D.pi R).card = k ^ D.card := by
    rw [card_pi, ← Finset.prod_const]
    exact prod_congr rfl fun p h => (hv p h).2
  refine Eq.trans ?_ H
  refine card_bij (fun x _ p _ => x % p) ?_ ?_ ?_
  · intro x hx
    exact mem_pi.mpr (mem_filter.mp hx).2
  · intro x hx y hy he
    have h := modEq_period D (x := x) (y := y) hp fun p h => congrFun (congrFun he p) h
    exact h.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
      (mem_range.mp (mem_filter.mp hy).1)
  · intro b hb
    let a (p : ℕ) := if h : p ∈ D then b p h else 0
    let z := Nat.chineseRemainderOfFinset a (fun p => p) D hs hc
    have he (p : ℕ) (h : p ∈ D) : z.val % p = b p h := by
      have hz : z.val % p = a p % p := z.property p h
      have hlt := mem_range.mp ((hv p h).1 (mem_pi.mp hb p h))
      rw [hz, show a p = b p h by simp [a, h], Nat.mod_eq_of_lt hlt]
    refine ⟨z.val, mem_filter.mpr ⟨mem_range.mpr
      (Nat.chineseRemainderOfFinset_lt_prod a (fun p => p) hs hc), ?_⟩, funext fun p => funext (he p)⟩
    intro p h
    rw [he p h]
    exact mem_pi.mp hb p h

end ProbeSieve

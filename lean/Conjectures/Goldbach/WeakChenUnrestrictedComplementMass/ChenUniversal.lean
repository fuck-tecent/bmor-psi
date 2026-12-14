import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Prefixes

/-!
The normalizing product over natural numbers agrees with the
product indexed by primes in the Chen mass statement.
-/

namespace ChenMass

theorem universal_eq : WangSieve.universal =
    ∏' l : Nat.Primes, if 2 < l.1 then 1-1/((l.1 : ℝ)-1)^2 else 1 := by
  have hs : Function.mulSupport (fun p : ℕ => 1 - WangSieve.defect p) ⊆
      {p : ℕ | p.Prime} := by
    intro p hp
    change 1 - WangSieve.defect p ≠ 1 at hp
    change p.Prime
    by_contra hn
    exact hp (by simp [WangSieve.defect, hn])
  calc
    WangSieve.universal = ∏' l : Nat.Primes, (1 - WangSieve.defect l.1) :=
      (tprod_subtype_eq_of_mulSupport_subset hs).symm
    _ = _ := by
      apply tprod_congr
      intro l
      by_cases h : 2 < l.1 <;> simp [WangSieve.defect, l.2, h]

end ChenMass

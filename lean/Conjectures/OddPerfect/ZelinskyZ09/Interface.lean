import Conjectures.OddPerfect.ZelinskyZ09.Tree
namespace Zed09
def Goal (P T m r d : ℕ) : Prop :=
  ∀ l : List ℕ, l.Pairwise (· < ·) → (∀ z ∈ l, Nat.Prime z ∧ Odd z ∧ m < z) →
    l.length = r → P*l.prod = T*mProd l + d → Listed (P*l.prod)

def Roots : Prop :=
  ∀ p k d : ℕ, p.Prime → Odd p → 3 ≤ k → k ≤ 10 → p < 2*k → Odd d →
  ((k ≤ 7 ∧ d < k-1+p) ∨ (8 ≤ k ∧ 5 ≤ p ∧ 2*d < k-1+p)) →
  Goal p (2*(p-1)) p (k-1) d
end Zed09

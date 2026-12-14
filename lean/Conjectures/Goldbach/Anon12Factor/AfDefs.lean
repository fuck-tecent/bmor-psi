import Conjectures.Goldbach.Ogp12SieveShift.SsBasis
import Conjectures.Goldbach.Ogp12SieveShift.SsRough

namespace Conjectures.Goldbach.Anon12Factor_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

def afS (X : ℕ) := ssA 1 X

def afPr (n : ℕ) := n.primeFactors

def afPow (n : ℕ) := Real.log n - ∑ q ∈ n.primeFactors, Real.log q

def afFiber (a : ℕ) (I : Finset ℕ) (q : ℕ) := I.filter (fun p => q ∣ p+a)

lemma afS_mem {X p : ℕ} : p ∈ afS X ↔
    p ≤ X ∧ p.Prime ∧ ∃ u v : ℕ, Nat.Prime u ∧ p = u^2 + v^2 := by
  rw [afS,ssA_mem]
  change _ ∧ _ ∧ _ ∧ 1 < p ↔ _
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,fun h => ⟨h.1,h.2.1,h.2.2,h.2.1.one_lt⟩⟩

end
end Conjectures.Goldbach.Anon12Factor_aux

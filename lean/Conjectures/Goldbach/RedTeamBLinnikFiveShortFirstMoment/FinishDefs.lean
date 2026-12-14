import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.BinaryReduction

/-! Weighted pair and unrestricted five-power counts. The prime weight is
GBLin.pw from BlueLinnikSubpowerTripleVariance.BinaryReduction. -/

noncomputable section
open Finset
namespace Five

def rep (m : ℕ) : ℝ := ∑ p ∈ range (m+1), GBLin.pw p * GBLin.pw (m-p)

def total (n l : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 l, ∑ b ∈ Icc 1 l, ∑ c ∈ Icc 1 l, ∑ i ∈ Icc 1 l, ∑ j ∈ Icc 1 l,
    rep (n - (2^a + 2^b + 2^c + 2^i + 2^j))

def Target : Prop := by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p:ℝ) else 0
    let R := fun m : ℕ => ∑ p ∈ Finset.range (m+1), w p * w (m-p)
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
      let L := Nat.log 2 n / 20
      let D := ((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2^j)
      c*(n:ℝ)*(L:ℝ)^5 ≤ ∑ d ∈ D.filter (fun d => d < n), R (n-d)

end Five

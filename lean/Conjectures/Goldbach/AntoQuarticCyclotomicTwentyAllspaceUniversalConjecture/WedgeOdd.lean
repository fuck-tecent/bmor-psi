import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.WedgeGeometry
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.WedgeParity

/- Apply the odd centered estimate to the two wedge kernels. -/
section
open scoped Matrix.Norms.L2Operator ComplexOrder Classical BigOperators
open Matrix Finset
namespace Twenty
noncomputable section
namespace WedgeGrid
open WedgeWalk

variable {m k N : ℕ} [NeZero k] {η C : ℝ} (G : WedgeGrid m k N η C)
variable {Ω : Type*} {s : ℕ} [NeZero s] {δ M ε B a b : ℝ}

theorem odd_bound (ha : 0 ≤ a) (hab : a ≤ b)
    (S : Finset Ω) (β : Ω → ℝ) (X Y : Ω → G.V → ℝ)
    (hb : ∀ x ∈ S, 0 ≤ β x)
    (hM : 0 ≤ M) (he : 0 ≤ ε) (hB : 0 ≤ B) (hY : ∀ x ∈ S, ∀ v, |Y x v| ≤ B)
    (hm : ∀ f : Slot (2*s) → G.V, regular true f → models true S β X Y f ≤ M)
    (he' : ∀ f : Slot (2*s) → G.V, ¬regular true f → models true S β X Y f ≤ ε)
    (hm₁ : ∀ f : Slot (2*s+1) → G.V, regular true f → models true S β X Y f ≤ M)
    (he₁ : ∀ f : Slot (2*s+1) → G.V, ¬regular true f → models true S β X Y f ≤ ε)
    (hd : 0 ≤ δ) (hd' : G.radiusCost a * B ≤ δ^2) :
    (∑ x ∈ S.filter (fun x => δ ≤ ‖patchOp (G.mat a) (G.mat b) (X x)‖), β x) *
      (δ^2 - G.radiusCost a * B)^(2*s+1) ≤
      M * ((costFactor (2*s+1) + 2*B*costFactor (2*s)) *
        (G.V.card * G.radiusCost b * G.radiusCost a * (G.radiusCost a * G.radiusCost b)^s)) +
      (1+2*B) * ε * (G.V.card * G.radiusCost b) := by
  let : Nonempty G.V := G.row_nonempty
  let : Nonempty G.Column := G.column_nonempty
  have h := odd_tail (I := G.kernel a ha) (J := G.kernel b (ha.trans hab))
    (G.radius_anti hab) (G.gram_eq a ha) (G.gram_eq b (ha.trans hab)) (G.mat_contract b)
    S β X Y hb hM he hB hY hm he' hm₁ he₁ hd hd'
  rw [Fintype.card_coe] at h
  exact h

end WedgeGrid
end
end Twenty
end

import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrick

/- BrickAuxBrickShortDefs -/
section

/-!
The prime indicator and its restriction to a brick side. Adapted from logtrusoul's
Conjectures.Goldbach.RoughSemiprimeJointTenth.ProductCount (Goldbach-Proofs,
Apache-2.0).
-/

open Wang2.Pack (Weight)
noncomputable section
namespace EXBrick.Brick

variable {r : ℕ}

def chiPrime (n : ℕ) : ℂ := if n.Prime then 1 else 0

def A (b : Brick r) (L : ℕ) (i : Fin r) : Weight :=
  ⟨fun n => if n ∈ b.side L i then 1 else 0, by simp [side, segment]⟩

lemma A_apply (b : Brick r) (L : ℕ) (i : Fin r) (n : ℕ) :
    b.A L i n = if n ∈ b.side L i then 1 else 0 := rfl

lemma A_ne (b : Brick r) (L : ℕ) (i : Fin r) (n : ℕ) :
    b.A L i n ≠ 0 ↔ n ∈ b.side L i := by simp [A_apply]

end EXBrick.Brick
end

end

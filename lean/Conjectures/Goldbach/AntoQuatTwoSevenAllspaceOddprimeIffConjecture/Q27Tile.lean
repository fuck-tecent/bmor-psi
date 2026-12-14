import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Coeff
import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Poly
import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Phase

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Tile.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).

namespace Q27
open Q27MaxCore Finset Filter
open scoped Classical
noncomputable section

def D2 (P : Params) (q i j : ℕ) : ℂ :=
  if IsUnit ((P.c' + (P.D:ℤ) * ((i:ℤ) - P.A*(j:ℤ)) : ℤ) : ZMod (P.D*P.A*q))
  then (P.D:ℂ) * P.A / (P.D*P.A*q).totient else 0

def D1 (P : Params) (q i : ℕ) : ℂ :=
  if IsUnit ((P.c + (P.D:ℤ)*(i:ℤ) : ℤ) : ZMod (P.D*q))
  then (P.D:ℂ) / (P.D*q).totient else 0

def tile (P : Params) (q a i j : ℕ) : ℂ :=
  e ((a:ℝ)/q * ((P.g j:ℝ) - (i:ℝ))) * D2 P q i j * D1 P q i

theorem M_tiles (P : Params) (q a : ℕ) :
    M P q a = ∑ i ∈ Finset.range q, ∑ j ∈ Finset.range q, tile P q a i j := rfl

def TileBound (P : Params) (C : ℝ) (T : ℕ) : Prop :=
  ∀ q ∈ Icc 1 (Qcut T), ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
  ∀ β : ℝ, |β| ≤ Δ T → ∀ i ∈ range q, ∀ j ∈ range q,
    ‖PC P q a i j T β - tile P q a i j * P.poly.Jint T β * (H T:ℂ)‖ ≤
    C * H T * (T:ℝ)^2 / (L T)^200

end
end Q27

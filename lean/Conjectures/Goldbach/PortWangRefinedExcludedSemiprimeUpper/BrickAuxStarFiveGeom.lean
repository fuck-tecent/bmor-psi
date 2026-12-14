import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarCost

/- BrickAuxStarFiveGeom -/
section

/-! Bounds at endpoints of a rectangular box, adapted from
Goldbach-Proofs WeakChenLi2026S2SieveLower.QuadTest. -/
namespace EXBrick.Star.Five

def Room (a b c d t : ℝ) (e f g h z : ℕ) : Prop :=
  e*a+f*b+g*c+h*d+z*t ≤ 0.1969 ∧
  (e = 0 → 2*a ≤ 0.4049 ∧
    2*a+f*b+g*c+h*d+z*t ≤ 0.5949) ∧
  (f = 0 → (1-(e:ℝ))*a+2*b ≤ 0.4049 ∧
    1*a+2*b+g*c+h*d+z*t ≤ 0.5949) ∧
  (g = 0 → (1-(e:ℝ))*a+(1-(f:ℝ))*b+2*c ≤ 0.4049 ∧
    1*a+1*b+2*c+h*d+z*t ≤ 0.5949) ∧
  (h = 0 → (1-(e:ℝ))*a+(1-(f:ℝ))*b+(1-(g:ℝ))*c+2*d ≤ 0.4049 ∧
    1*a+1*b+1*c+2*d+z*t ≤ 0.5949) ∧
  (z < 2 → (1-(e:ℝ))*a+(1-(f:ℝ))*b+(1-(g:ℝ))*c+(1-(h:ℝ))*d+(3-(z:ℝ))*t ≤ 0.4049)

def edge (lo : ℕ → ℕ) (i r : ℕ) : ℕ := if r = 0 then lo i else lo (i+1)

def lin (lo : ℕ → ℕ) (i j k l y r s u v p B : ℕ) : Bool :=
  let cost := r*lo (i+1)+s*lo (j+1)+u*lo (k+1)+v*lo (l+1)
  decide (cost + p*lo (l+1) ≤ B) ||
    decide ((2400+y)*cost + p*800*(594900-edge lo i r-edge lo j s-edge lo k u-edge lo l v)
      ≤ (2400+y)*B)

def safe (lo : ℕ → ℕ) (i j k l y e f g h z : ℕ) : Bool :=
  let ok := lin lo i j k l y
  decide (z ≤ 2) && ok e f g h z 196900 &&
  (decide (e ≠ 0) ||
    (ok 2 0 0 0 0 404900 && ok 2 f g h z 594900)) &&
  (decide (f ≠ 0) ||
    (ok (1-e) 2 0 0 0 404900 && ok 1 2 g h z 594900)) &&
  (decide (g ≠ 0) ||
    (ok (1-e) (1-f) 2 0 0 404900 && ok 1 1 2 h z 594900)) &&
  (decide (h ≠ 0) ||
    (ok (1-e) (1-f) (1-g) 2 0 404900 && ok 1 1 1 2 z 594900)) &&
  (decide (2 ≤ z) || ok (1-e) (1-f) (1-g) (1-h) (3-z) 404900)

def valid (lo : ℕ → ℕ) (i j k l m : ℕ) : Bool :=
  let y := m % 2048
  let d := m / 2048
  decide (y ≤ 1200) &&
    (decide (U lo i j k l ≤ 113820) ||
     decide (2*(L lo i j k l+56910) ≥ 9*lo (l+1)) ||
     capOK (U lo i j k l) y ||
     safe lo i j k l y (d % 2) (d/2 % 2) (d/4 % 2) (d/8 % 2) (d/16))

end EXBrick.Star.Five

end

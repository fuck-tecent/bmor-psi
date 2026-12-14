import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarCost

/- BrickAuxStarTriGeom -/
section

/-! A ternary word records the group assigned to each of four labels.
The interval of allowed frequencies is measured after subtracting 20
millionths. -/
namespace EXBrick.Star.Tri

def pick (m g a b t z : ℕ) : ℕ :=
  (if m % 3 = g then a else 0) + (if m/3 % 3 = g then b else 0) +
  (if m/9 % 3 = g then t else 0) + (if m/27 % 3 = g then z else 0)

def top (s q w d q₀ w₀ : ℕ) : ℕ :=
  if q ≤ s then
    let e := min (404900-w) (594900-w-d)
    if d ≤ 196900 then e else
      let r := 493820 + q₀ - 2*d
      if 5*d + 594900 ≤ 1481460 + q₀ + w₀ ∨ 101080 + d ≤ s + w₀ then
        min e (max r (988820 - w - 3*d))
      else min e r
  else 0

def lowT (lo : ℕ → ℕ) (i j : ℕ) : ℕ := 2*(L lo i j + 56910)/9
def upT (lo : ℕ → ℕ) (i j y : ℕ) : ℕ :=
  min (lo (j+1)) ((800*U lo i j+2399+y)/(2400+y))

def move (lo : ℕ → ℕ) (i j y m s : ℕ) : ℕ :=
  let l := lowT lo i j
  let h := upT lo i j y
  top s (pick m 0 (lo (i+1)) (lo (j+1)) h h)
    (pick m 1 (lo (i+1)) (lo (j+1)) h h)
    (pick m 2 (lo (i+1)) (lo (j+1)) h h)
    (pick m 0 (lo i) (lo j) l 0) (pick m 1 (lo i) (lo j) l 0)

def reach (lo : ℕ → ℕ) (i j y : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, s => decide (398000 ≤ s)
  | n+1, code, s => decide (398000 ≤ s) ||
      reach lo i j y n (code / 128) (move lo i j y (code % 128) s)

def valid (lo : ℕ → ℕ) (i j m : ℕ) : Bool :=
  let y := m % 2048
  decide (y ≤ 1200) &&
    (decide (2 * (L lo i j + 56910) ≥ 9 * lo (j+1)) ||
     capOK (U lo i j) y || reach lo i j y 16 (m/2048) 23980)

end EXBrick.Star.Tri

end

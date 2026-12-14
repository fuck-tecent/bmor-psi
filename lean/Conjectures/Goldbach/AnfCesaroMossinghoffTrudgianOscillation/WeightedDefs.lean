import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ZetaApproxDefs
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.FixedBasic

/-!
Integer evaluation of the accelerated eta sum of Borwein. The four
accumulators retain both signs of each coordinate, so no rounding is needed.
The input index starts at one, while the coefficient index starts at zero.
-/

namespace CesOsc.Weighted

open Fixed ZetaApprox

structure Quad where
  rp : ℕ
  rn : ℕ
  ip : ℕ
  ineg : ℕ

noncomputable def value (k : ℕ) (q : Quad) : ℂ :=
  ⟨v k q.rn q.rp, v k q.ineg q.ip⟩

def nextPrefix (n j : ℕ) (p : Pair) : Pair :=
  let c := p.1 * (2 * (n - j) * (n + j)) / ((j + 1) * (2 * j + 1))
  (c, p.2 + c)

def accumulate (j o w : ℕ) (x : Pair) (q : Quad) : Quad :=
  let re := w * x.1
  let im := w * x.2
  let bias := w * o
  if j % 2 = 0 then
    ⟨q.rp + re, q.rn + bias, q.ip + im, q.ineg + bias⟩
  else
    ⟨q.rp + bias, q.rn + re, q.ip + bias, q.ineg + im⟩

/-- Propagate the coefficient and its running sum alongside the four sums. -/
def loop (n d o : ℕ) (F : ℕ → Pair) : ℕ → Pair × Quad
  | 0 => ((1, 1), ⟨0, 0, 0, 0⟩)
  | j + 1 =>
    let p := loop n d o F j
    (nextPrefix n j p.1, accumulate j o (d - p.1.2) (F (j + 1)) p.2)

def total (n k : ℕ) (F : ℕ → Pair) : Quad :=
  (loop n (denom n) (S k) F n).2

end CesOsc.Weighted

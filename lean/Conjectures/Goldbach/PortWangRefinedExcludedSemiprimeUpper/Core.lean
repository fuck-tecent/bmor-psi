import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxTileBill
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxHigh

/- Core -/
section

/-! A balanced semiprime and its one-dimensional logarithmic slice. -/
open Finset Filter EXBrick
open scoped Classical
noncomputable section
namespace EX

def β : ℝ := 93241/125000
def α : ℝ := β/(1+β)
def g : Fin 2 → ℕ := fun _ => 4
def excluded (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range N) ×ˢ ((range N) ×ˢ (range N))).filter
    (fun (p, r, q) => p.Prime ∧ r.Prime ∧ q.Prime ∧ p + r * q = N ∧
      (q : ℝ) ^ β < (r : ℝ) ∧ r ≤ q)
def kept (L n : ℕ) := (Tile.retained g L n).filter fun q =>
  (q 1 : ℝ)^β < (q 0 : ℝ) ∧ q 0 ≤ q 1
def selected (k L n : ℕ) := (Tile.indices 2 k).filter fun t =>
  ∃ q ∈ kept L n, q ∈ (Tile.tile g L t).points L
def strip (L : ℕ) (a b : ℝ) (n : ℕ) := (EXBrick.window g L a b n).filter fun q =>
  (L:ℝ)^(α-2*Grid.step n) ≤ q 0 ∧ (q 0:ℝ) ≤ (L:ℝ)^(1/2+2*Grid.step n)
def outer (L n : ℕ) := strip L 0 0.00002 n ∪ strip L 0.9989 1.0001 n
def charge (L n : ℕ) :=
  brPrice L * (6.778 * ((strip L 0 1.0001 n).card:ℝ) + 2.222 * ((outer L n).card:ℝ))
def active (n : ℕ) := (Grid.active (d:=1) g n).filter fun i =>
  α-2*Grid.step n ≤ Grid.right n i 0 ∧ Grid.left n i 0 ≤ 1/2+2*Grid.step n
def total (n : ℕ) := ∑ i ∈ active n, Grid.fee n i

structure Balanced (b : Brick 2) (H : ℕ) : Prop where
  lower : ∀ i, (H:ℝ)^(0.42:ℝ) ≤ b.lo i
  upper : ∀ i, (b.hi i:ℝ) ≤ (H:ℝ)^(0.58:ℝ)

structure Inner (b : Brick 2) (H L : ℕ) : Prop where
  bot : H ≤ 120000*val b.lo
  top : 1000*val b.hi ≤ 999*L

def PerBrick (k L : ℕ) : Prop :=
  ∀ b : Brick 2, b.Valid (2^k) → Balanced b (2^k) →
    ((b.candidates L).card:ℝ) ≤ (6.778 + (if Inner b (2^k) L then 0 else 2.222)) *
      brPrice L * ((b.points L).card:ℝ) + Wang2.Pack.save (2^k) 30

def HighBill (J a : ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L →
    ∀ b : Brick 2, b.Valid (2^k) → Balanced b (2^k) → Inner b (2^k) L →
    ∀ w : Wang2.Pack.Weight, BB.Pack.Ready k L J w →
    |b.bill (2^k) L w| ≤ Wang2.Pack.save (2^k) a

end EX
end

end

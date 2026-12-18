import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Core

/- 
SPDX-License-Identifier: Apache-2.0
Adapted from gfhdhytghd and contributors, Goldbach-Proofs
PortWangRefinedExcludedSemiprimeUpper/Vaughan.lean at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b.
The factor exponent is 717/1000. The dyadic sides now run from
0.415 through 0.585 to include the enlarged strip.
-/

/- Vaughan -/
section

/-! The two-sided Vaughan decomposition. Each interval has a medium
factor or an increasing long factor with a small cofactor. -/
open Finset Filter BB.Blocks
open Wang2.Pack (Weight clean save)
open ArithmeticFunction (vonMangoldt)
open scoped Classical
noncomputable section
namespace Wedge717

structure Rect (H L a b c d : ℕ) : Prop where
  ab : a ≤ b
  cd : c ≤ d
  bl : (H:ℝ)^(0.415:ℝ) ≤ a
  br : (H:ℝ)^(0.415:ℝ) ≤ c
  tl : (b:ℝ) ≤ (H:ℝ)^(0.585:ℝ)
  tr : (d:ℝ) ≤ (H:ℝ)^(0.585:ℝ)
  bot : H ≤ 120000*(a*c)
  top : 1000*(b*d) ≤ 999*L

theorem Rect.flip {H L a b c d : ℕ} (h : Rect H L a b c d) : Rect H L c d a b :=
  ⟨h.cd,h.ab,h.br,h.bl,h.tr,h.tl,by rw [mul_comm c a]; exact h.bot,
   by rw [mul_comm d b]; exact h.top⟩

def exceptional (H : ℕ) := (Ioc 0 H).filter fun n =>
  ∃ m : ℕ, m ∣ n ∧ low H < m ∧ IsPrimePow m ∧ ¬ m.Prime

def tiny (H L : ℕ) := smooth L 0 (low H)
def midTheta (H L : ℕ) := smooth L (low H) (high H) BB.Count.thetaWeight
def tailTheta (H L : ℕ) := smooth L (low H) H BB.Count.thetaWeight

def m1 (H L : ℕ) := centralLeaf H L .loga * tiny H L (basic .mob)
def m2 (H L : ℕ) :=
  centralLeaf H L .plain * (tiny H L vonMangoldt * tiny H L (basic .mob))
def m3 (H L : ℕ) :=
  centralLeaf H L .mob * (clean L (basic .plain) * tailTheta H L)
def m4 (H L : ℕ) :=
  midTheta H L * (clean L (basic .plain) * big H L (basic .mob))
def w1 (H L : ℕ) := big H L (basic .loga) * tiny H L (basic .mob)
def w2 (H L : ℕ) :=
  big H L (basic .plain) * (tiny H L vonMangoldt * tiny H L (basic .mob))

def model (H L a b : ℕ) :=
  (cut a b (m1 H L) + cut a b (w1 H L)) -
  (cut a b (m2 H L) + cut a b (w2 H L)) +
  (cut a b (m3 H L) + cut a b (m4 H L))

def Piece (H L : ℕ) (F : Weight) : Prop :=
  F = m1 H L ∨ F = m2 H L ∨ F = m3 H L ∨ F = m4 H L ∨
  F = w1 H L ∨ F = w2 H L

def Single (H a b : ℕ) (W : Weight) : Prop :=
  Tame H 3 2 W ∧ ∀ n, W n ≠ 0 → n ∈ Ioc a b

def ThetaBound (J p : ℕ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → ∀ w : Weight, BB.Pack.Ready k L J w →
    ∀ a b c d : ℕ, Rect (2^k) L a b c d →
      |action (2^k) L w (smooth L a b BB.Count.thetaWeight *
        smooth L c d BB.Count.thetaWeight)| ≤ save (2^k) p

end Wedge717
end

end

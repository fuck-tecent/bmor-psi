import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauTriples

/-!
A common form of discrepancy on three half-open integer intervals.
The residue is signed and fixed while the modulus varies.
-/
noncomputable section
open Finset
namespace Dwork.Tau.Mean

def res (a : ℤ) (q : ℕ) : ℕ := (a % (q : ℤ)).toNat

def mods (a : ℤ) (Q : ℕ) : Finset ℕ :=
  (Icc 1 Q).filter (fun q => a.natAbs.Coprime q)

def dev (a : ℤ) (q : ℕ) (f : ℕ → ℝ) : ℝ :=
  f (res a q) - (1 / (q.totient : ℝ)) *
    (∑ b ∈ (range q).filter (fun b => q.Coprime b), f b)

def err (a : ℤ) (q u U v V w W : ℕ) : ℝ :=
  |dev a q (fun b => N q b (Ioc u U) (Ioc v V) (Ioc w W))|

def MeanBox (a : ℤ) (θ σ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X Q u U v V w W : ℕ, 3 ≤ X → 1 ≤ Q →
    (Q : ℝ) ≤ (X : ℝ) ^ θ → U * V * W ≤ X →
    (∑ q ∈ mods a Q, err a q u U v V w W) ≤ C * (X : ℝ) ^ (1 - σ)

def MeanAP (a : ℤ) (θ σ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 3 ≤ X → 1 ≤ Q →
    (Q : ℝ) ≤ (X : ℝ) ^ θ →
    (∑ q ∈ mods a Q, |dev a q (APCount X q)|) ≤ C * (X : ℝ) ^ (1 - σ)

end Dwork.Tau.Mean

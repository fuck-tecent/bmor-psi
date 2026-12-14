import Conjectures.Goldbach.Anon03Single.AsInner

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ASingle.TI

def realSum (ε : ℝ) (H k X h : ℕ) (F : ℕ → ℂ) : ℝ :=
  ∑ n ∈ (Ioo 0 X).filter (fun n => n.Coprime h ∧ Typical ε H k (n-h)),
    (liouville n : ℝ) * (F (n-h)).re

def trimmed (ε : ℝ) (H k X h z S W : ℕ) (F : ℕ → ℂ) : ℝ :=
  ∑ n ∈ (Ioo 0 X).filter (fun n =>
      n.Coprime h ∧ Typical ε H k (n-h) ∧
      ChowlaCore.smoothPart z n ≤ S ∧ W < ChowlaCore.roughPart z n),
    (liouville (ChowlaCore.smoothPart z n) : ℝ) *
      (moebius (ChowlaCore.roughPart z n) : ℝ) * (F (n-h)).re

def skipSet (J : Finset ℕ) : Finset ℕ := (range (J.sup id)) \ J

end ASingle.TI
end

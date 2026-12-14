import Conjectures.Goldbach.Anon03Single.AsInner

open Finset Filter ArithmeticFunction ChowlaPoolTypeI
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ASingle.TI

structure Funds (X h z S W R Q : ℕ) : Prop where
  x : 1 ≤ X
  hpos : 1 ≤ h
  r : 1 ≤ R
  rz : R ≤ z
  zq : z ≤ Q
  s : 1 ≤ S
  w : 1 ≤ W
  sx : S ≤ X
  wx : W ≤ X
  qx : Q ≤ X
  qq : S*S*W*W ≤ Q
  small : ((S*W : ℕ):ℝ) ≤ (X:ℝ)/R
  grow : (Q:ℝ)^8 ≤ (X:ℝ)/R
  tail : ((tailSet z S X).card:ℝ) ≤ (X:ℝ)/R
  canc : |roughD z W h| ≤ 1/(R:ℝ)^2

def epsD (A : ℝ) : ℝ := 2*A + 600
def cutoff (A : ℝ) (H : ℕ) : ℕ := ⌊(Real.log H)^(epsD A)⌋₊
def topQ (ε : ℝ) (H X : ℕ) : ℕ := Cut ε H * Cut ε H * Wall X * Wall X

end ASingle.TI

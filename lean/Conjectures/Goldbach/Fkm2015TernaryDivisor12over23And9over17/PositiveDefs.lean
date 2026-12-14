import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkSpace

/-!
A positive-coordinate presentation of the two Möbius correlation families.
The coordinates indexed 0 through 5 are x,y,z,u,v,w. At rank six we retain
the dummy variable v=1 and omit its additive character. At rank eight the
third equation is zw=λuv, while at rank six it is yzw=λu.
-/

noncomputable section
namespace Dwork.FKM
open DworkSpace

abbrev Idx := Fin 6 → ℕ
abbrev W (p : ℕ) [Fact p.Prime] := DworkSpace p 6 (1/6)
abbrev EndW (p : ℕ) [Fact p.Prime] := W p →L[ℂ_[p]] W p

def r (large : Bool) : ℕ := if large then 5 else 3
def s (large : Bool) : ℕ := if large then 3 else 1

variable {p : ℕ} [Fact p.Prime] {ρ : ℝ}

def mk (v : Idx) : W p := monomial v 1

def X (i : Fin 6) : EndW p := eulerOp i + dworkGamma p • mulLeftCLM (var i)

def dx : EndW p := X 0 - X 3 - X 5
def dy (large : Bool) : EndW p := X 1 - (if large then X 4 else 0) - X 5
def dz : EndW p := X 2 - X 5

def dxe (e : Bool) : EndW p := dx - if e then 1 else 0
def dye (large e : Bool) : EndW p := dy large - if large && e then 1 else 0

def H (large : Bool) : EndW p :=
  (r large : ℂ_[p]) • X 0 + (s large : ℂ_[p]) • X 1

def L1 : DworkSpace p 6 ρ := var 0 * var 3
def L2 (large : Bool) : DworkSpace p 6 ρ := if large then var 1 * var 4 else var 4
def L3 (large : Bool) : DworkSpace p 6 ρ :=
  if large then var 2 * var 5 else var 1 * var 2 * var 5
def M1 (a : ℂ_[p]) : DworkSpace p 6 ρ := algebraMap ℂ_[p] _ a
def M2 (b : ℂ_[p]) : DworkSpace p 6 ρ := algebraMap ℂ_[p] _ b
def M3 (large : Bool) (l : ℂ_[p]) : DworkSpace p 6 ρ :=
  if large then l • (var 3 * var 4) else l • var 3

def R1 (a : ℂ_[p]) : EndW p := mulLeftCLM (L1 - M1 a)
def R2 (large : Bool) (b : ℂ_[p]) : EndW p := mulLeftCLM (L2 large - M2 b)
def R3 (large : Bool) (l : ℂ_[p]) : EndW p := mulLeftCLM (L3 large - M3 large l)

end Dwork.FKM

import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpDefs

noncomputable section
namespace Dwork.FKM
open Dwork.Tau Finset
variable {p c : ℕ} [Fact p.Prime] [Fact c.Prime]

def mTwist (M : ℝ) (n : ZMod p) (l : ℕ) (a : ZMod p) (b : ZMod c) : ℂ :=
  ∑ m ∈ band M, (chi M m:ℂ) * K3 (n * (m:ZMod p)) *
    phase (-(glue a b * (l:ZMod (p*c)) * (m:ZMod (p*c))))

def ampMix (n : ZMod p) (l c : ℕ) [Fact c.Prime] (P R M α β : ℝ) : ℂ :=
  ∑ a ∈ (univ : Finset (ZMod p)).erase 0, ∑ b ∈ (univ : Finset (ZMod c)).erase 0,
    boxTwist (P*l) R (α/l) β (glue a b) * mTwist (4*M) n l a b

def ampDiag (n : ZMod p) (l : ℕ) (P R M α β : ℝ) : ℂ :=
  ∑ x ∈ band (P*l), ∑ y ∈ band R, ∑ m ∈ band (4*M),
    if x*y=(l:ℤ)*m then wave (P*l) (α/l) x * wave R β y *
      ((chi (4*M) m:ℂ) * K3 (n * (m:ZMod p))) else 0

def ampPair (n : ZMod p) (P R α β : ℝ) : ℂ :=
  ∑ x ∈ bandNZ P, ∑ y ∈ bandNZ R, wave P α x * wave R β y *
    K3 (n * (x:ZMod p) * (y:ZMod p))

def ampTriple (a : ZMod p) (P R T α β γ : ℝ) : ℂ :=
  ∑ k ∈ bandNZ T, wave T γ k * ampPair (a * (k:ZMod p)) P R α β

end Dwork.FKM

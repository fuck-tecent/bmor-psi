import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SignalDefs
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpBilinear
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TaperedDefs

noncomputable section
namespace Dwork.FKM
open Dwork.Tau Finset

abbrev AmpPrime := {n : ℕ // n.Prime}
abbrev AmpIndex := Σ _ : AmpPrime, ℕ × ℤ × ℤ

def jset (c D : ℕ) : Finset ℤ := (Icc (-D:ℤ) D).filter fun j => (j:ZMod c) ≠ 0

def ampSet (Cs : Finset AmpPrime) (Ls : Finset ℕ) (T : ℝ) (D : ℕ) : Finset AmpIndex :=
  Cs.sigma fun c => Ls ×ˢ (bandNZ T ×ˢ jset c.val D)

structure AmpRange (p : ℕ) (Cs : Finset AmpPrime) (Ls : Finset ℕ) (C L M T : ℝ) (D : ℕ) : Prop where
  hC : 1 ≤ C
  hL : 1 ≤ L
  hM : 1 ≤ M
  hT : 1 ≤ T
  hLT : 8 * L * T < p
  hpC : (p:ℝ) < C
  hc : ∀ c ∈ Cs, C ≤ (c.val:ℝ) ∧ (c.val:ℝ) ≤ 2*C
  hl : ∀ l ∈ Ls, l.Prime ∧ L ≤ (l:ℝ) ∧ (l:ℝ) ≤ 2*L
  hD : ∀ c ∈ Cs, p*c.val ≤ D ∧ D ≤ 2*p*c.val
  hCp : (Cs.card:ℝ) ≤ 3*C
  hLp : (Ls.card:ℝ) ≤ 3*L
  hDp : 1 ≤ D

def ampW (p : ℕ) (M : ℝ) (i : AmpIndex) : ℝ :=
  ‖twHat ((p:ℝ)*i.1.val) (4*M) 0 (-i.2.2.2)‖

def ampU {p : ℕ} (a : ZMod p) (s : ℤ) (i : AmpIndex) : ZMod p :=
  s * (i.1.val:ZMod p)^2 * a * (i.2.2.1:ZMod p)

def ampJ (p : ℕ) (s : ℤ) (i : AmpIndex) : ZMod p :=
  s * (i.1.val:ZMod p) * (i.2.2.2:ZMod p)

def ampX (p : ℕ) (s : ℤ) (i : AmpIndex) : ZMod i.1.val :=
  letI : Fact i.1.val.Prime := ⟨i.1.property⟩
  (s:ZMod i.1.val) * ((i.2.1:ZMod i.1.val) / ((p:ZMod i.1.val) * (i.2.2.2:ZMod i.1.val)))

end Dwork.FKM

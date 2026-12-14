import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpSignalDefs

/-! The amplified sum after Fourier expansion in the two product frequencies. -/
noncomputable section
namespace Dwork.FKM
open Finset

def ampKernel {p : ℕ} [Fact p.Prime] (a : ZMod p) (C M T γ : ℝ)
    (i : AmpIndex) (w : ℤ) : ℂ :=
  (((C / (i.1.val:ℝ))^2:ℝ):ℂ) * wave T γ i.2.2.1 *
    twHat ((p:ℝ)*i.1.val) (4*M) 0 (-i.2.2.2) * ampSignal a i w

def ampSum {p : ℕ} [Fact p.Prime] (a : ZMod p) (Cs : Finset AmpPrime) (Ls : Finset ℕ)
    (C P R M T α β γ : ℝ) (D : ℕ) : ℂ :=
  ∑ i ∈ ampSet Cs Ls T D, ∑ u ∈ Icc (-D:ℤ) D, ∑ v ∈ Icc (-D:ℤ) D,
    twHat ((p:ℝ)*i.1.val) (P*i.2.1) (α/i.2.1) u * twHat ((p:ℝ)*i.1.val) R β v *
      ampKernel a C M T γ i (u*v)

end Dwork.FKM

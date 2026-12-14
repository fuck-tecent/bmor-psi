import Mathlib

namespace Fkm2014

noncomputable def qr (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℝ :=
  ((quadraticChar (ZMod p) x : ℤ) : ℝ)

noncomputable def weight (p : ℕ) [Fact p.Prime] (a : ℤ) (n : ℕ) : ℂ :=
  ((qr p (n : ZMod p) * qr p ((n : ZMod p) + (a : ZMod p)) : ℝ) : ℂ)

end Fkm2014

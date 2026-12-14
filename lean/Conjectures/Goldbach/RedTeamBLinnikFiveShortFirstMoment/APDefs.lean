import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.ShiftedForms

/-! Fixed progression version of the shifted correlation in BlueLinnikSubpowerTripleVariance. -/
noncomputable section
open MeasureTheory Finset Dwork.Tau.Mean GBLin.ShiftSum
open scoped FourierTransform SchwartzMap
namespace Five.AP

def actual (M s : ℕ) (w : 𝓢(ℝ, ℂ)) (X : ℕ) (h : ℤ) (q v : ℕ) : ℂ :=
  ∑' n : ℤ, if (q : ℤ) ∣ n ∧ (v : ℤ) ∣ n + h ∧ (n : ZMod M) = s then
    w ((n : ℝ) / X) else 0

def err (M s : ℕ) (w : 𝓢(ℝ, ℂ)) (X : ℕ) (h : ℤ) (q v : ℕ) : ℂ :=
  if q.Coprime M ∧ v.Coprime M then
    actual M s w X h q v - (X : ℂ) * (density h q v : ℂ) / M * (∫ x : ℝ, w x)
  else 0

def twist (M : ℕ) (s : ℤ) (g c d b k : ℕ) : ℂ :=
  wave s M (g*c*d) k b

def both (M s g : ℕ) (w : 𝓢(ℝ, ℂ)) (u z : ℝ) (a : ℤ) (c d b k : ℕ) : ℂ :=
  amp w u (k * z) * wave a (M*c) d k b * twist M s g c d b k +
  amp w u (-(k * z)) * wave (-a) (M*c) d k b * twist M (-(s : ℤ)) g c d b k

def tone (M : ℕ) (s a : ℤ) (X g H : ℕ) (F : ℝ → ℂ) (c d b : ℕ) : ℂ :=
  if (g*c).Coprime M ∧ (g*(d*b)).Coprime M then
    (scale X g (M*c) d b:ℂ) * (∑ k ∈ Icc 1 H,
      F (k * scale X g (M*c) d b) * wave a (M*c) d k b * twist M s g c d b k)
  else 0

end Five.AP

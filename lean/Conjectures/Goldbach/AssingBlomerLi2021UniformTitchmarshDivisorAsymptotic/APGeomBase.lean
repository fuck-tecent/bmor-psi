import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomFrickeTriple
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSelfExact

/-! Congruence-restricted orbit correlations, using the charts and integral
Fricke parametrisation of Goldbach-Proofs contributors, #2711,
GeomFrickeTriple and GeomSelfExact (Apache-2.0). -/
noncomputable section
open Dwork.Tau.Mean.Geom MeasureTheory
open scoped ComplexConjugate Classical

namespace TDAP.Geo

def corr (F G : Point → ℂ) (g : SL) : ℂ :=
  ∫ w, F w * conj (G (act g w)) ∂μ

def left (P H : ℕ) (F : Point → ℂ) : ℂ :=
  ∑' g : Γ (P*H), if (H:ℤ) ∣ g.val 1 1 - 1 then corr F F (realSL g.val) else 0

def W {R : ℕ} (hR : 2 ≤ R) (t : Triple R) : SL :=
  τ R * realSL (frickeTriple hR t).val

def selected {R : ℕ} (s H : ℕ) (A : ZMod H → Prop) (t : Triple R) : Prop :=
  (s:ℤ) ∣ t.val.2.1 ∧ A (t.val.2.1 : ZMod H)

end TDAP.Geo

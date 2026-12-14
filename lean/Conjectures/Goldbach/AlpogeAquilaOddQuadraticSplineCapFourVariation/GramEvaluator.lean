import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.FastGramCorrect
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.AtomCorr

namespace AquilaSpline
namespace KernelCert

def latticeP : ℤ := 4194304

def gramDen (q : ℕ) : ℤ := (if q=5 then 120 else 1)*1703936^2*(4*latticeP)^q

noncomputable def gramNumAt (q : ℕ) (t : ℤ) : ℤ := fastBare q t

noncomputable def gramSpecAt (q : ℕ) (l t : ℤ) : ℤ := fastSpec q l t

theorem gramNumAt_correct {q : ℕ} (hq : q=1 ∨ q=5) (t : ℤ) :
    gramNumAt q t = -Fit.gramNumerator q latticeP t := fastBare_correct hq t

theorem gramSpecAt_correct {q : ℕ} (hq : q=1 ∨ q=5) {l : ℤ} (hl : 0 < l) (h16 : 16 ∣ l) (t : ℤ) :
    gramSpecAt q l t = ∑ k ∈ offsets, diagonal k * (-Fit.gramNumerator q latticeP (t+k*(l/16))) :=
  fastSpec_correct (fun _ h ↦ corrTable_eq h) hq hl h16 t

end KernelCert
end AquilaSpline

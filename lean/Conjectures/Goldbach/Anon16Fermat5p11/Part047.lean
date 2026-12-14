import Conjectures.Goldbach.Anon16Fermat5p11.Part037
import Mathlib.RingTheory.Polynomial.GaussLemma

namespace F511Half
open Polynomial
noncomputable def fZ : ℤ[X] := X^5 + 3025*X^4 + 175*121^2*X^3 +
    500*121^3*X^2 + 625*121^4*X + 3125*11^9

theorem fZ_monic : fZ.Monic := by unfold fZ; monicity!
theorem fZ_deg : fZ.natDegree = 5 := by unfold fZ; compute_degree!
theorem fZ_rat : fZ.map (Int.castRingHom ℚ) = f := by
  simp [fZ,f]
theorem f_monic : f.Monic := fZ_rat ▸ fZ_monic.map _
theorem f_deg : f.natDegree = 5 := by unfold f; compute_degree!

theorem fZ_mod_two : fZ.map (Int.castRingHom (ZMod 2)) = X^5+X^4+X^3+X+1 := by
  have h3025 : (3025 : (ZMod 2)[X]) = 1 := by
    simpa only [map_ofNat,map_one] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (3025 : ZMod 2) = 1 by decide)
  have h121 : (121 : (ZMod 2)[X]) = 1 := by
    simpa only [map_ofNat,map_one] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (121 : ZMod 2) = 1 by decide)
  have h175 : (175 : (ZMod 2)[X]) = 1 := by
    simpa only [map_ofNat,map_one] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (175 : ZMod 2) = 1 by decide)
  have h500 : (500 : (ZMod 2)[X]) = 0 := by
    simpa only [map_ofNat,map_zero] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (500 : ZMod 2) = 0 by decide)
  have h625 : (625 : (ZMod 2)[X]) = 1 := by
    simpa only [map_ofNat,map_one] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (625 : ZMod 2) = 1 by decide)
  have h3125 : (3125 : (ZMod 2)[X]) = 1 := by
    simpa only [map_ofNat,map_one] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (3125 : ZMod 2) = 1 by decide)
  have h11 : (11 : (ZMod 2)[X]) = 1 := by
    simpa only [map_ofNat,map_one] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (11 : ZMod 2) = 1 by decide)
  simp [fZ,h3025,h121,h175,h500,h625,h3125,h11]
end F511Half

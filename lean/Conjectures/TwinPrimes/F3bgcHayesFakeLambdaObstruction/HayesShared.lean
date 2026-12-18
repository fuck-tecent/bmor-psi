import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction.HayesSetsBridge
import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction.HayesFrozenBridge

open Polynomial
open scoped BigOperators Classical

namespace FHayes

abbrev K := ZMod 3
abbrev Poly := Polynomial K

noncomputable abbrev poly3 := HayesSets.poly3
noncomputable abbrev monic3 := HayesSets.monic3
noncomputable abbrev monicSet3 := HayesSets.monicSet3
noncomputable abbrev vecSet3 := HayesSets.vecSet3
noncomputable abbrev vonM3 := HayesFrozen.vonM3

noncomputable def lamFake (n : ℕ) (F : Poly) : ℝ :=
  if F.coeff (n - 1) = 0 then 3 * vonM3 F else 0

noncomputable def phiM (m : Poly) : ℝ :=
  (((vecSet3 m.natDegree).filter (IsCoprime · m)).card : ℝ)

theorem vonM3_eq (F : Poly) (hm : F.Monic) :
    vonM3 F = (FqMonicThree.TracePolynomial.polyMangoldt K F : ℝ) :=
  HayesFrozen.vonM3_eq_polyMangoldt hm

theorem monicSet3_eq (n : ℕ) :
    monicSet3 n = FqMonicThree.TracePolynomial.monicDegreePolys K n :=
  HayesSets.monicSet3_eq n

theorem mem_vecSet3 (d : ℕ) (F : Poly) :
    F ∈ vecSet3 d ↔ F.degree < (d : WithBot ℕ) :=
  HayesSets.mem_vecSet3_iff d F

theorem fake_obstruction (n : ℕ) (hn : 4 ≤ n) (F : Poly) :
    lamFake n F * lamFake n (F + X ^ (n - 1)) = 0 ∧
      lamFake n F * lamFake n (2 * X ^ n + X ^ (n - 1) - F) = 0 :=
  ⟨HayesFrozen.shifted_zero n F, HayesFrozen.reflected_zero n hn F⟩


end FHayes

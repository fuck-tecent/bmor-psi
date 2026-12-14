import Conjectures.Goldbach.FctCube10.CleanSquareVal
import Conjectures.Goldbach.FctCube10.CleanLocalTranslate

noncomputable section
namespace IsDedekindDomain
namespace HeightOneSpectrum
variable (R S : Type*) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
  [Algebra R S] [Algebra.IsIntegral R S]

def primesAbove (T : Set (HeightOneSpectrum R)) : Set (HeightOneSpectrum S) :=
  under R ⁻¹' T

theorem mem_primesAbove_iff (T : Set (HeightOneSpectrum R)) (w : HeightOneSpectrum S) :
    w ∈ primesAbove R S T ↔ w.under R ∈ T := Iff.rfl

theorem mem_primesAbove_singleton_iff (v : HeightOneSpectrum R) (w : HeightOneSpectrum S) :
    w ∈ primesAbove R S {v} ↔ w.under R = v := Iff.rfl

instance instLiesOverUnder (w : HeightOneSpectrum S) :
    w.asIdeal.LiesOver (w.under R).asIdeal := ⟨rfl⟩

end HeightOneSpectrum
open HeightOneSpectrum

variable (R S E : Type*) [CommRing R] [CommRing S] [IsDomain R] [IsDedekindDomain S]
  [Algebra R S] [Algebra.IsIntegral R S] [Field E] [Algebra S E] [IsFractionRing S E]

def selmerGroupAbove (T : Set (HeightOneSpectrum R)) (n : ℕ) : Subgroup (Units.ModPow E n) :=
  selmerGroup (R:=S) (K:=E) (S:=primesAbove R S T) (n:=n)

theorem mem_selmerGroupAbove_of_squareValue (T : Set (HeightOneSpectrum R)) (u : Eˣ)
    (h : ∀ w : HeightOneSpectrum S, w.under R ∉ T → Cube10Local.squareValue (w.valuation E) (u : E)) :
    (u : Units.ModPow E 2) ∈ selmerGroupAbove R S E T 2 :=
  fun w hw => valuationOfNeZeroMod_square w u (h w hw)

end IsDedekindDomain

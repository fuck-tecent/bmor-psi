import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part005

/-!
# Progression errors for the class 53 modulo 120

Following the definitions in Dyadic2kLitHighModulusGhClosure.Part005, we
restrict the moduli to those coprime to 30. The extra congruence has
density one in 32 among the reduced classes modulo 120.
-/

noncomputable section
namespace FixedArtin
open Goldbach.Dyadic2k.HighModulus

def artinLow (k : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 (lowCutoff k)).filter (fun d : ℕ => Nat.Coprime 30 d)

def artinError (H d : ℕ) : ℝ :=
  ((Finset.Ico 1 H).filter (fun n => n % 120 = 53 ∧ n % d = 1 % d)).sum
    (fun n => ArithmeticFunction.vonMangoldt n) - (H : ℝ) / (32 * (d.totient : ℝ))

end FixedArtin

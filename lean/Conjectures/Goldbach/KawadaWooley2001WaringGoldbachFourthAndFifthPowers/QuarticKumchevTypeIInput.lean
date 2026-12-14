import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.CircleMethod
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevUnitVaughan
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevEnvelope

namespace KawadaWooley.QuarticKumchev
open Finset Filter Vaughan ArithmeticFunction AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical
noncomputable section

/-- Common envelope for the two short rows of Vaughan's identity. -/
def unitTypeIInput (δ : ℝ) (j : ℕ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ᶠ P : ℝ in atTop, ∀ (x : ℝ) (a q B : ℕ) [NeZero q],
    a.Coprime q → ⌊P⌋₊≤B → (B:ℝ)≤2*P → height P x a q≤2*P^(1/3:ℝ) →
    let R := ⌊P^(1/6:ℝ)⌋₊
    let E := C*(q:ℝ)^δ*(1+Real.log (2*P))^j*(P^(11/12:ℝ)+P/Real.sqrt (height P x a q))
    ‖unitBlock q ⌊P⌋₊ B (smallMu R) (fun n => Real.log n) (fun n => e (x*(n:ℝ)^4))‖≤E ∧
    ‖unitBlock q ⌊P⌋₊ B (lambdaZero R R) (fun _ => 1) (fun n => e (x*(n:ℝ)^4))‖≤E

end
end KawadaWooley.QuarticKumchev

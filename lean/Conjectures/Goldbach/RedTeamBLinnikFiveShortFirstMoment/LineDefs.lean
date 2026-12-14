import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.AuxDefs
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RCycleCellsPrelim
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RCubicEnergy
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RAliasRemainder
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RFiberTests

/-!
We work on odd classes modulo twice an odd wheel. The output coordinate
is centered at the sum of one prime and a single power of two. Only the
exponents giving a unit class before translation enter its average.
-/
noncomputable section
open Finset Filter GBLin GBLin.Fiber
open scoped BigOperators Classical
namespace Five.Line

def slice (Q l : ℕ) (x : ZMod Q) : Finset ℕ :=
  (range l).filter fun i => IsUnit (x - 2^i)

def site (Q : ℕ) (x : ZMod Q) (i : ℕ) : ℕ := Fiber.rep (x - 2^i)

def offset (Q T : ℕ) (x : ZMod Q) (i : ℕ) : ZMod T :=
  (((Fiber.rep x : ℤ) - 2^(i+1) - (site Q x i : ℤ)) / ((2:ℤ)*Q) : ℤ)

def buffer (M T : ℕ) [NeZero T] (I : Finset ℕ) (r : ℕ → ℕ)
    (v : ℕ → ZMod T) (t : ZMod T) : ℝ :=
  𝔼 i ∈ I, primeSite M T (r i) (t + v i)

def signal (Q T l : ℕ) [NeZero T] (x : ZMod Q) : ZMod T → ℝ :=
  buffer (2*Q) T (slice Q l x) (site Q x) (offset Q T x)

def amp {T : ℕ} [NeZero T] (f : ZMod T → ℝ) (j : ZMod T) : ℝ :=
  ‖coef (fun t => (f t : ℂ)) j‖

def Strong (M T d m : ℕ) [NeZero T] (f : ZMod T → ℝ) : Prop :=
  0.999 ≤ 𝔼 t, f t ∧
  (∑ j ∈ univ.erase (0 : ZMod T), amp f j ^ 2) ≤ 2.502 ∧
  (∑ j ∈ (univ.erase (0 : ZMod T)).filter
    (fun j => 0.5221 < CP.density phase (shifts T M d m) j), amp f j ^ 2) ≤ 0.00001

structure Family (M T l : ℕ) [NeZero T] (I : Finset ℕ) (r : ℕ → ℕ)
    (v : ℕ → ZMod T) : Prop where
  subset : I ⊆ range l
  nonempty : I.Nonempty
  rpos : ∀ i ∈ I, 0 < r i
  rlt : ∀ i ∈ I, r i < M
  unit : ∀ i ∈ I, (r i).Coprime M
  delta : ∀ i ∈ I, ∀ j ∈ I,
    (r j : ZMod (M*T)) + M * (v j).val =
    (r i : ZMod (M*T)) + M * (v i).val + 2^(i+1) - 2^(j+1)

def StrongWheel (Q d : ℕ) (Z : ℝ) : Prop :=
  ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (m : ℕ) [NeZero m],
    aligned d m (2*Q) T → Real.log ((2*Q*T:ℕ):ℝ) ≤ 32*((d*m:ℕ):ℝ) →
    ∀ x : ZMod Q, Z ≤ Aux.active Q d x → Strong (2*Q) T d m (signal Q T (d*m) x)

end Five.Line

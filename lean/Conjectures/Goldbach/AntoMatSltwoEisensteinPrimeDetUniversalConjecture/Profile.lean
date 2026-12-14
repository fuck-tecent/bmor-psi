import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Avoid

/-! A polynomial family of differences meeting the necessary congruences. -/
open NumberField CMGold
noncomputable section
namespace SLEis

structure Profile where
  m : ℕ
  A : O
  B : O
  L : O

namespace Profile
variable (f : Profile)

def val (t : O) : O := f.A-f.B + f.m*f.L*t + 2*(f.m:O)^2*t^2

def scaleFactor := 4*f.m^2

lemma separate (x y : O) :
    f.val (x+y) = f.val x + (f.val y - (f.A-f.B)) + f.scaleFactor • (x*y) := by
  unfold val scaleFactor
  rw [nsmul_eq_mul]
  push_cast
  ring

lemma fixed_residue (t : O) : (f.m:O) ∣ f.val t - (f.A-f.B) := by
  exact ⟨f.L*t+2*f.m*t^2,by unfold val;ring⟩

def ready (W : ℕ) : Prop :=
  0 < f.m ∧ W.factorial ∣ f.m ∧
    IsUnit (qModMk (f.m:O) f.A) ∧ IsUnit (qModMk (f.m:O) f.B)

def Soluble : Prop :=
  ∃ p q t : O, Prime p ∧ Prime q ∧ (f.m:O) ∣ p-f.A ∧ p-q = f.val t

end Profile

def primeDifferences : Prop :=
  ∃ W : ℕ, ∀ f : Profile, f.ready W → f.Soluble

end SLEis
end

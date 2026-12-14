import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMBasic

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

def cube (K : Type) [Field K] [NumberField K] (X : ℕ) : Finset (𝓞 K) :=
  (Fintype.piFinset fun _ : Idx K => Finset.Icc (-(X : ℤ)) (X : ℤ)).image
    (RingOfIntegers.basis K).equivFun.symm

def center (K : Type) [Field K] [NumberField K] (c : ℤ) (X : ℕ) : 𝓞 K :=
  c * (X : 𝓞 K)

def box (K : Type) [Field K] [NumberField K] (c : ℤ) (X : ℕ) : Finset (𝓞 K) :=
  (cube K X).image (fun x => center K c X + x)

def bump (c : ℤ) (X : ℕ) (x : 𝓞 K) : ℝ :=
  max 0 (1 - ht (x - center K c X) / (X : ℝ))

def expSum (f : 𝓞 K → ℝ) (c : ℤ) (X : ℕ) (t : Fr K) : ℂ :=
  ∑ x ∈ box K c X, ((f x * bump c X x : ℝ) : ℂ) * wave t x

def vSum (c : ℤ) (X : ℕ) (t : Fr K) : ℂ := expSum wt c X t

def uSum (c : ℤ) (X : ℕ) (t : Fr K) : ℂ := expSum (fun _ => 1) c X t

def pwt (x : 𝓞 K) : ℝ := if Prime x then Real.log (nrm x) else 0

def pSum (c : ℤ) (X : ℕ) (t : Fr K) : ℂ := expSum pwt c X t

def scale (A X : ℕ) : ℕ := ⌊Real.log (X : ℝ) ^ A⌋₊

def major (Q X : ℕ) (t : Fr K) : Prop :=
  ∃ r : Fr K, 0 < addOrderOf r ∧ addOrderOf r ≤ Q ∧ width (t - r) ≤ (Q : ℝ) / X

def near (Q X : ℕ) (t : Fr K) : Prop :=
  width t ≤ (Q : ℝ) / X

def skipBound (K : Type) [Field K] [NumberField K] (B X : ℕ) : ℝ :=
  (X : ℝ) ^ deg K / Real.log (X : ℝ) ^ B

def MinorEstimate (K : Type) [Field K] [NumberField K] (c : ℤ) : Prop :=
  ∀ B : ℕ, ∃ A : ℕ, ∀ᶠ X : ℕ in Filter.atTop, ∀ t : Fr K,
    ¬ major (scale A X) X t → ‖vSum c X t‖ ≤ skipBound K B X

end CMGold
end

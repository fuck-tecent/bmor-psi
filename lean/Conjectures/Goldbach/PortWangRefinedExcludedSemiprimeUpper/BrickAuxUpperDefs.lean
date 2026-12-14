import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveLayers

/- BrickAuxUpperDefs -/
section

/-! Adapted from Goldbach-Proofs, WeakChenLi2026S2SieveLower.CutDefs
(Apache-2.0), with an upper sieve and an ordinary lower sieve on the suffix.
Prefix pruning for logtrusoul’s Dyadic2kLitRiNarrowStripSieve weights as in
Goldbach-Proofs, PortWangSieveS1BaseCountLowerPremise/SieveLayers.lean (commit 535756d182695a46dcc52db63def774131db933d), Apache-2.0.
The test is applied only after a positive odd number of decreasing primes. -/

open Finset Dyadic2k.RI
open scoped Classical
noncomputable section
namespace EXBrick.Cut

def Pass (allow : Finset ℕ → Prop) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Odd (s.filter (p ≤ ·)).card → allow (s.filter (p ≤ ·))

def setWeight (allow : Finset ℕ → Prop) (D : ℕ) (s : Finset ℕ) : ℝ :=
  if Pass allow s then upperRosserSetWeight D s else 0

def weight (allow : Finset ℕ → Prop) (P : Finset ℕ) (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if Pass allow n.primeFactors then rosserArithmeticWeight P D true n else 0,
    by simp⟩

theorem weight_apply (allow : Finset ℕ → Prop) (P : Finset ℕ) (D n : ℕ) :
    weight allow P D n =
      if Pass allow n.primeFactors then rosserArithmeticWeight P D true n else 0 := rfl

theorem weight_ne {allow : Finset ℕ → Prop} {P : Finset ℕ} {D n : ℕ}
    (h : weight allow P D n ≠ 0) :
    Pass allow n.primeFactors ∧ rosserArithmeticWeight P D true n ≠ 0 := by
  rw [weight_apply] at h
  split at h
  · exact ⟨by assumption, h⟩
  · exact (h rfl).elim

theorem weight_abs_le_one (allow : Finset ℕ → Prop) (P : Finset ℕ) (D n : ℕ) :
    |weight allow P D n| ≤ 1 := by
  rw [weight_apply]
  split
  · exact rosserArithmeticWeight_abs_le_one _ _ _ _
  · simp

theorem weight_support (allow : Finset ℕ → Prop) (P : Finset ℕ) (D : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) {n : ℕ} (hn : weight allow P D n ≠ 0) :
    n ∈ (∏ p ∈ P, p).divisors ∧ Odd n ∧ n < D ∧ n.primeFactors ⊆ P :=
  rosserArithmeticWeight_support P D true hP (weight_ne hn).2

structure First (allow : Finset ℕ → Prop) (D : ℕ) (F : Finset ℕ) : Prop where
  nonempty : F.Nonempty
  odd : Odd F.card
  small : (∏ p ∈ F, p) < D
  legal : UpperRosserAdmissibleSet D F
  bad : ¬ allow F
  before : ∀ p ∈ F, Odd (F.filter (p ≤ ·)).card → F.filter (p ≤ ·) ≠ F →
    allow (F.filter (p ≤ ·))

def remain (P F : Finset ℕ) := P.filter (fun p => ∀ q ∈ F, p < q)

def restLevel (D : ℕ) (F : Finset ℕ) := (D - 1) / (∏ p ∈ F, p) + 1

theorem remain_eq (P : Finset ℕ) {F : Finset ℕ} (h : F.Nonempty) :
    remain P F = P.filter (· < F.min' h) := by
  ext p
  rw [remain, mem_filter, mem_filter]
  exact and_congr_right fun _ => ⟨fun hp => hp _ (min'_mem _ h),
    fun hp q hq => lt_of_lt_of_le hp (min'_le _ q hq)⟩

def lost (P : Finset ℕ) (D : ℕ) (F : Finset ℕ) : ℝ :=
  (∏ p ∈ F, 1 / ((p : ℝ) - 1)) * oddTotientMass (restLevel D F)
    (rosserArithmeticWeight (remain P F) (restLevel D F) false)

end EXBrick.Cut
end

end

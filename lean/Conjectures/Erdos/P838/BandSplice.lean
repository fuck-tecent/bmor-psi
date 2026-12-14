import Conjectures.Erdos.P838.GeoBridge

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838

def StartTest (cap : Bool) (S : Finset Pt) (v : Pt) (t : ℝ) : Prop :=
  v ∈ S ∧ Chain cap S ∧ ∀ a ∈ S, a ≠ v → x v < x a ∧ t ≤ time cap v a

def startChains (cap : Bool) (P : Finset Pt) (v : Pt) (t : ℝ) : Finset (Finset Pt) :=
  P.powerset.filter (fun S => StartTest cap S v t)

def rootStarts (cap : Bool) (P : Finset Pt) (p : Pt) : Finset (Finset Pt) :=
  (chains cap P).filter fun S => p ∈ S ∧ ∀ a ∈ S, x p ≤ x a

def rootEnds (cap : Bool) (P : Finset Pt) (p : Pt) : Finset (Finset Pt) :=
  (chains cap P).filter fun S => p ∈ S ∧ ∀ a ∈ S, x a ≤ x p

theorem rootStarts_nonempty (cap : Bool) {P : Finset Pt} {p : Pt} (hp : p ∈ P) :
    (rootStarts cap P p).Nonempty := by
  refine ⟨{p}, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
    (singleton_subset_iff.mpr hp), singleton_nonempty _, ?_⟩, by simp⟩⟩
  simp [Chain]

theorem rootEnds_nonempty (cap : Bool) {P : Finset Pt} {p : Pt} (hp : p ∈ P) :
    (rootEnds cap P p).Nonempty := by
  refine ⟨{p}, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
    (singleton_subset_iff.mpr hp), singleton_nonempty _, ?_⟩, by simp⟩⟩
  simp [Chain]

end Erdos838

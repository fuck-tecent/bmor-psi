import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Pairs

open Finset Filter Topology MeasureTheory Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction
open scoped Classical
noncomputable section
namespace SmoothCOne

variable {N m q : ℕ} {w : ℝ → ℝ} {H T : ℝ}


open DirichletCharacter

def family (N : ℕ) [NeZero N] (q : ℕ) :=
  univ.filter (fun χ : DirichletCharacter ℂ N => χ.conductor = q)

def atoms (q : ℕ) [NeZero q] :=
  univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)

lemma family_all [NeZero N] (F : DirichletCharacter ℂ N → ℝ) :
    (∑ q ∈ N.divisors, ∑ χ ∈ family N q, F χ) = ∑ χ, F χ :=
  Finset.sum_fiberwise_of_maps_to (g:=fun χ => χ.conductor)
    (fun χ _ => Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩) F

lemma family_eq [NeZero N] [NeZero q] (hd : q ∣ N) (F : DirichletCharacter ℂ N → ℝ) :
    (∑ ψ ∈ family N q, F ψ) = ∑ χ ∈ atoms q, F (changeLevel hd χ) := by
  symm
  apply Finset.sum_bij (fun χ _ => changeLevel hd χ)
  · intro χ hχ
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [conductor_changeLevel]
    exact (mem_filter.mp hχ).2
  · exact fun _ _ _ _ h => changeLevel_injective hd h
  · intro ψ hψ
    have he := (mem_filter.mp hψ).2
    change ψ.conductor = q at he
    subst q
    exact ⟨ψ.primitiveCharacter,mem_filter.mpr ⟨mem_univ _,ψ.primitiveCharacter_isPrimitive⟩,
      ψ.changeLevel_primitiveCharacter⟩
  · exact fun _ _ => rfl

lemma atoms_card (q : ℕ) [NeZero q] : (atoms q).card ≤ q.totient := by
  refine LE.le.trans (Finset.card_filter_le ..) ?_
  rw [card_univ,← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]

lemma family_one (N : ℕ) [NeZero N] : family N 1 = {1} := by
  ext χ
  simp only [family,mem_filter,mem_univ,true_and,mem_singleton,eq_one_iff_conductor_eq_one]

def actualRow (N m : ℕ) [NeZero N] (w : ℝ → ℝ) (H : ℝ) (q : ℕ) :=
  ∑ χ ∈ family N q, energy χ (actual N m w H χ)

def zrow (N m : ℕ) (w : ℝ → ℝ) (T : ℝ) (q : ℕ) [NeZero q] :=
  ∑ χ ∈ atoms q, energy χ (short N m w T χ)

def partRow (N m : ℕ) (w : ℝ → ℝ) (T R : ℝ) (q : ℕ) :=
  if hq : q ≠ 0 then
    letI : NeZero q := ⟨hq⟩
    if 1 < q ∧ (N:ℝ)/(q:ℝ) ≤ R then
      ∑ χ : DirichletCharacter ℂ q, if χ.IsPrimitive then
        (χ (-1 : ZMod q)).re * ‖short N m w T χ‖^2 else 0
    else 0
  else 0

def rows (N m : ℕ) (w : ℝ → ℝ) (T R : ℝ) :=
  (∑ q ∈ N.divisors, partRow N m w T R q) / (N:ℝ)

lemma partRow_eq (N m : ℕ) (w : ℝ → ℝ) (T R : ℝ) (q : ℕ) [NeZero q] :
    partRow N m w T R q =
      if 1 < q ∧ (N:ℝ)/(q:ℝ) ≤ R then zrow N m w T q else 0 := by
  rw [partRow,dite_eq_left (NeZero.ne _)]
  simp only [zrow,atoms,Finset.sum_filter,energy,parity]

lemma Stage.row_sum [NeZero N] (s : Stage w N m H T) :
    (N.totient:ℝ)/(N:ℝ)^2*S N m w =
      (∑ q ∈ N.divisors, actualRow N m w H q) / (N:ℝ) := by
  rw [s.pairs]
  unfold actualRow
  rw [family_all]

end SmoothCOne

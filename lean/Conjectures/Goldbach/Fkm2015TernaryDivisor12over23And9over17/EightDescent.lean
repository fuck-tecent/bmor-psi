import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.EightBlocks
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.EightPivot

/-!
# Descent of the first two terms

For an integral vector in the subspace we can lift the action of the first
matrix and retain its correction modulo the maximal ideal. Two applications
give a lift of the square. Applying both shifted factors of the quadratic
relation and dividing by the deformation parameter extracts the second
endomorphism of the residue space.
-/

noncomputable section

namespace Dwork.FKM.Reduction
open Matrix

variable {O R K F : Type*} [CommRing O] [CommRing R] [Field K] [Field F]

private lemma comp_add (f : O →+* R) (x y : Fin 8 → O) :
    f ∘ (x+y) = f ∘ x + f ∘ y := by
  ext i
  simp

private lemma comp_sub (f : O →+* R) (x y : Fin 8 → O) :
    f ∘ (x-y) = f ∘ x - f ∘ y := by
  ext i
  simp

private lemma comp_smul (f : O →+* R) (a : O) (x : Fin 8 → O) :
    f ∘ (a • x) = f a • (f ∘ x) := by
  ext i
  simp

private lemma comp_first (f : O →+* R) (t l : O) (x : Fin 8 → O) :
    f ∘ (first t l *ᵥ x) = first (f t) (f l) *ᵥ (f ∘ x) := by
  rw [← map_first f t l]
  ext i
  rw [Function.comp_apply, RingHom.map_mulVec]

private lemma comp_next (f : O →+* R) (t l : O) (x : Fin 8 → O) :
    f ∘ (next t l *ᵥ x) = next (f t) (f l) *ᵥ (f ∘ x) := by
  rw [← map_next f t l]
  ext i
  rw [Function.comp_apply, RingHom.map_mulVec]

private lemma comp_gap (f : O →+* R) (t l : O) : f (gap t l) = gap (f t) (f l) := by
  simp [gap, map_ofNat]

def LiftStep (ι : O →+* K) (ρ : O →+* F) (W : Submodule K (Fin 8 → K))
    (t l d : O) : Prop :=
  ∀ y : Fin 8 → O, ι ∘ y ∈ W → ∃ z : Fin 8 → O,
    ι ∘ (first t l *ᵥ y + d • z) ∈ W ∧
    ρ ∘ z = next (ρ t) (ρ l) *ᵥ (ρ ∘ y)

variable {ι : O →+* K} {ρ : O →+* F} {W : Submodule K (Fin 8 → K)} {t l d : O}

lemma liftStep_of_expansion (L : (Fin 8 → K) → (Fin 8 → K))
    (hs : ∀ y ∈ W, L y ∈ W)
    (hexp : ∀ y : Fin 8 → O, ∃ z : Fin 8 → O, ρ ∘ z = 0 ∧
      L (ι ∘ y) = ι ∘ ((first t l + d • next t l) *ᵥ y + d • z)) :
    LiftStep ι ρ W t l d := by
  intro y hy
  obtain ⟨z, hz, hl⟩ := hexp y
  refine ⟨next t l *ᵥ y + z, ?_, ?_⟩
  · rw [add_mulVec, smul_mulVec, add_assoc, ← smul_add] at hl
    rw [← hl]
    exact hs _ hy
  · rw [comp_add, comp_next, hz, add_zero]

private lemma span_stable (T : Module.End F (Fin 8 → F))
    (hs : ∀ y : Fin 8 → O, ι ∘ y ∈ W → T (ρ ∘ y) ∈ shadow ι ρ W) :
    Preserves (shadow ι ρ W) T := by
  intro x hx
  refine Submodule.span_induction (p := fun v _ => T v ∈ shadow ι ρ W) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y,hy,rfl⟩
    exact hs _ hy
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro v w _ _ hv hw
    rw [map_add]
    exact Submodule.add_mem _ hv hw
  · intro c v _ hv
    rw [map_smul]
    exact Submodule.smul_mem _ _ hv

lemma LiftStep.first_stable (h : LiftStep ι ρ W t l d) (hd : ρ d = 0) :
    Preserves (shadow ι ρ W) (first (ρ t) (ρ l)).mulVecLin := by
  apply span_stable
  intro y hy
  obtain ⟨z,hz,_⟩ := h y hy
  have hh := shadow_mem ι ρ hz
  rwa [comp_add, comp_first, comp_smul, hd, zero_smul, add_zero] at hh

lemma LiftStep.square (h : LiftStep ι ρ W t l d) (hd : ρ d = 0)
    (y : Fin 8 → O) (hy : ι ∘ y ∈ W) :
    ∃ z : Fin 8 → O,
      ι ∘ (first t l *ᵥ (first t l *ᵥ y) + d • z) ∈ W ∧
      ρ ∘ z = linTerm (ρ t) (ρ l) *ᵥ (ρ ∘ y) := by
  obtain ⟨z₁,hz₁,hz₁'⟩ := h y hy
  obtain ⟨z₂,hz₂,hz₂'⟩ := h _ hz₁
  refine ⟨first t l *ᵥ z₁ + z₂, ?_, ?_⟩
  · rwa [mulVec_add, mulVec_smul, add_assoc, ← smul_add] at hz₂
  · rw [comp_add, comp_first, hz₁', hz₂', comp_add, comp_first, comp_smul, hd,
      zero_smul, add_zero, linTerm, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]

lemma LiftStep.shifted_square (h : LiftStep ι ρ W t l d) (hd : ρ d = 0)
    (y : Fin 8 → O) (hy : ι ∘ y ∈ W) (c : O) :
    ∃ z : Fin 8 → O,
      ι ∘ (first t l *ᵥ (first t l *ᵥ y) - c • y + d • z) ∈ W ∧
      ρ ∘ z = linTerm (ρ t) (ρ l) *ᵥ (ρ ∘ y) := by
  obtain ⟨z,hz,hz'⟩ := h.square hd y hy
  refine ⟨z, ?_, hz'⟩
  rw [sub_add_eq_add_sub, comp_sub, comp_smul]
  exact W.sub_mem hz (W.smul_mem _ hy)

lemma LiftStep.lift_turn (h : LiftStep ι ρ W t l d) (hd : ρ d = 0) (hi : ι d ≠ 0)
    (y : Fin 8 → O) (hy : ι ∘ y ∈ W) :
    ∃ z : Fin 8 → O, ι ∘ z ∈ W ∧
      ρ ∘ z = (gap (ρ t) (ρ l) * 55) • turn (ρ t) (ρ l) (ρ ∘ y) := by
  obtain ⟨z,hz,hz'⟩ := h.shifted_square hd y hy (smallRoot t l)
  rw [split_right] at hz
  obtain ⟨u,hu,hu'⟩ := h.shifted_square hd _ hz (largeRoot t)
  rw [split_left] at hu
  refine ⟨u - gap t l • back z, ?_, ?_⟩
  · apply cancel_smul_mem hi
    rw [← comp_smul, smul_sub, smul_comm d (gap t l), sub_eq_neg_add]
    rw [map_add, map_smul, back_front, smul_zero, zero_add, map_smul, neg_smul] at hu
    exact hu
  · rw [comp_sub, comp_smul, comp_gap, map_back, hz', hu',
      comp_add, comp_smul, comp_gap, map_front, comp_smul, hd, zero_smul, add_zero,
      mulVec_smul, ← smul_sub, linTerm_turn, smul_smul]

lemma LiftStep.turn_stable (h : LiftStep ι ρ W t l d) (hd : ρ d = 0) (hi : ι d ≠ 0)
    (hg : gap (ρ t) (ρ l) ≠ 0) (h55 : (55:F) ≠ 0) :
    Preserves (shadow ι ρ W) (turn (ρ t) (ρ l)) := by
  apply span_stable
  intro y hy
  obtain ⟨z,hz,hz'⟩ := h.lift_turn hd hi y hy
  apply cancel_smul_mem (mul_ne_zero hg h55)
  rw [← hz']
  exact shadow_mem ι ρ hz

end Dwork.FKM.Reduction

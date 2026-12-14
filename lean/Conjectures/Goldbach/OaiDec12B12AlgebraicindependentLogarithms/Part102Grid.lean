import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part100Weyl
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part101Disk

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Lift.Grid
section

/-!
# Tensoring the central grid

Globalizes a per-cell rank approximation to a grid action,
charging for the polynomial completion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Matrix MatrixApprox Fintype
open scoped Kronecker

set_option synthInstance.maxSize 1024 in
lemma Book.rank_waste (b : Book)
    {A B : Matrix b.Leaf b.Leaf ℂ}
    (h : ∀ i j, b.Good i → A i j = B i j) :
    RankErr b.waste A B := by
  refine RankErr.of_rows (fun i => ¬ b.Good i) (by simpa only [not_not] using h) ?_
  rw [Book.waste, div_mul_cancel₀ _ (by positivity)]

set_option synthInstance.maxSize 1024 in
lemma Book.rank_Z (b : Book) (w : b.τ → ℂ) :
    RankErr b.waste (b.Z w)
      (1 ⊗ₖ piKronecker (fun i => Grid.shift b.m (w i))) := by
  refine b.rank_waste (fun i j hi => ?_)
  simp [b.Z_good _ hi, piKronecker_apply, Grid.shift_apply]

namespace Layout
variable (L : Layout)

set_option synthInstance.maxSize 1024 in
abbrev Line := Fin L.m × L.Pad

set_option synthInstance.maxSize 1024 in
/-- Register shape in which each cell stores a grid label. -/
abbrev Model (D : Type) := L.book.Lower × (L.Cell → D)

set_option synthInstance.maxSize 1024 in
def joinReg : L.Model L.Line ≃ L.Reg where
  toFun := fun (a,x) => ((a,fun c => (x c).1),fun c => (x c).2)
  invFun := fun ((a,n),p) => (a,fun c => (n c,p c))
  left_inv _ := rfl
  right_inv _ := rfl

variable {D : Type}

set_option synthInstance.maxSize 1024 in
/-- Product motion on the model, preserving the lower register. -/
def onCells (a : L.Cell → Matrix D D ℂ) : Matrix (L.Model D) (L.Model D) ℂ :=
  1 ⊗ₖ piKronecker a

set_option synthInstance.maxSize 1024 in
lemma onCells_apply (a : L.Cell → Matrix D D ℂ) (i j) :
    L.onCells a i j = if i.1 = j.1 then ∏ c, a c (i.2 c) (j.2 c) else 0 := by
  simp [onCells, Matrix.one_apply, piKronecker_apply]

set_option synthInstance.maxSize 1024 in
lemma onCells_diagonal [DecidableEq D] (w : L.Cell → D → ℂ) :
    L.onCells (fun c => diagonal (w c)) = diagonal (fun i => ∏ c, w c (i.2 c)) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp [onCells_apply, diagonal_apply, Finset.prod_ite_zero, ← funext_iff, ite_and]

variable [Fintype D] (g : Coord L.Line D ℂ)

set_option synthInstance.maxSize 1024 in
def modelGrid : Coord (L.Model L.Line) (L.Model D) ℂ :=
  (Coord.refl ℂ _).kronecker (Coord.piKronecker fun _ => g)

set_option synthInstance.maxSize 1024 in
/-- Basis in the actual register. -/
def grid : Coord L.Reg (L.Model D) ℂ :=
  (L.modelGrid g).reindex L.joinReg (.refl _)

set_option synthInstance.maxSize 1024 in
lemma grid_small {e : ℝ} (h : g.Small e) :
    (L.grid g).Small (card L.Cell * e) := by
  have hp := Coord.piKronecker_small (fun _ : L.Cell => h)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hp
  rw [grid, modelGrid, ← zero_add (_ * _)]
  exact (Coord.refl_small.kronecker hp).reindex _ _

set_option synthInstance.maxSize 1024 in
lemma grid_symm :
    (L.grid g).symm =
      ((Coord.refl ℂ _).kronecker
        (Coord.piKronecker fun _ : L.Cell => g.symm)).reindex (.refl _) L.joinReg := rfl

set_option synthInstance.maxSize 1024 in
lemma grid_decode (a : L.Cell → Matrix L.Line L.Line ℂ) :
    (L.grid g).symm.change (L.grid g).symm (reindex L.joinReg L.joinReg (L.onCells a)) =
      L.onCells fun c => g.symm.change g.symm (a c) := by
  rw [grid_symm, Coord.reindex_change, reindex_refl_refl, onCells, Coord.kronecker_change,
    Coord.refl_change, Coord.piKronecker_change, onCells]

namespace WeylSystem
variable {L} (S : L.WeylSystem)

set_option synthInstance.maxSize 1024 in
/-- One cell action of Z-step. -/
def step (v : L.T → ℤ) : Matrix L.Line L.Line ℂ :=
  Grid.shift L.m (S.ℓ ⬝ᵥ fun i => v i) ⊗ₖ S.p (S.twist.val *ᵥ fun i => v i)

variable (z : L.ZDir ℤ)

set_option synthInstance.maxSize 1024 in
lemma step_cell (c : L.Cell) :
    S.step (L.cell z c) =
      Grid.shift L.m ((S.liftZ z).vec c) ⊗ₖ
        S.p (L.cell (S.turn.val * (Matrix.map z (Int.castRingHom L.Zn))) c) := by
  rw [step, turn, cell_repeatRows]
  have h : (S.liftZ z).vec c = S.ℓ ⬝ᵥ fun i => (L.cell z c i : ℤ) :=
    L.sense_mul _ _ _ _
  rw [h]
  rfl

set_option synthInstance.maxSize 1024 in
lemma ZB_rank :
    RankErr L.book.waste (S.ZB z)
      (reindex L.joinReg L.joinReg (L.onCells fun c => S.step (L.cell z c))) := by
  rw [ZB, zBlock]
  have hr := (L.book.rank_Z (S.liftZ z).vec).kronecker_right
    (L.padAll S.p (S.turn.val * (Matrix.map z (Int.castRingHom L.Zn))))
  refine (congrArg (RankErr _ _) ?_).mp hr
  ext ⟨⟨a,n⟩,p⟩ ⟨⟨b,m⟩,q⟩
  simp [padAll, piKronecker_apply, onCells, joinReg, step_cell,
    Finset.prod_mul_distrib, mul_assoc]

set_option synthInstance.maxSize 1024 in
lemma decode_ZB (e : ℝ) {w : L.Cell → Matrix D D ℂ}
    (h : ∀ c, RankErr e (g.symm.change g.symm (S.step (L.cell z c))) (w c)) :
    RankErr (L.book.waste + card L.Cell * e)
      ((L.grid g).symm.change (L.grid g).symm (S.ZB z)) (L.onCells w) := by
  refine ((S.ZB_rank z).change _ _).trans ?_
  rw [grid_decode]
  have hp := RankErr.piKronecker h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hp
  exact hp.kronecker_left _

end WeylSystem

set_option synthInstance.maxSize 1024 in
/-- Reference gauge on the whole state. -/
def refBasis (H : Type) [DecidableEq H] [Fintype H] :
    Coord (L.State H) (L.Model D × L.Shell H) ℂ :=
  Coord.blockDiagonal fun _ => L.grid g

variable (H : Type) [DecidableEq H] [Fintype H]

set_option synthInstance.maxSize 1024 in
lemma refBasis_small {e : ℝ} (h : g.Small e) :
    (L.refBasis g H).Small (card L.Cell * e) :=
  Coord.blockDiagonal_small fun _ => L.grid_small g h

namespace WeylSystem
variable {L}

set_option synthInstance.maxSize 1024 in
lemma decode_Z (S : L.WeylSystem) (z : L.ZDir ℤ) (e : ℝ)
    {w : L.Cell → Matrix D D ℂ}
    (h : ∀ c, RankErr e (g.symm.change g.symm (S.step (L.cell z c))) (w c)) :
    RankErr (L.book.waste + card L.Cell * e)
      ((L.refBasis g H).symm.change (L.refBasis g H).symm (S.Z H z))
      (blockDiagonal fun _ => L.onCells w) := by
  rw [refBasis, blockDiagonal_symm, Z, Coord.blockDiagonal_change]
  exact RankErr.blockDiagonal fun _ => S.decode_ZB g z e h

end WeylSystem
end Layout
end OAI.NumberTheory.Transcendence.Exponential.Lift

end
end
end

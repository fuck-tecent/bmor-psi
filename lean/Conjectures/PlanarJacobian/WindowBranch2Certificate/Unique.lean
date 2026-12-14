import Conjectures.PlanarJacobian.WindowBranch2Certificate.ModelAlignment
import Conjectures.PlanarJacobian.WindowBranch2Certificate.EndRows
import Conjectures.PlanarJacobian.WindowBranch2Certificate.ScalarUniqueness

open W2Check W2BranchRows W2LayerPoly in
theorem w2UniqueCandidate {K : Type*} [Field K] [CharZero K]
    (p q : ℕ → ℕ → K) (source : W2BranchRows.rows p q) (p1 : p 2 1 = 1)
    (p8 : p 2 8 = 1) (p08 : p 0 8 = 1) (d12 : q 3 12 ≠ 0) :
    let u := p 2 7
    let r := q 2 11
    let s := q 2 12
    let h := q 1 11
    (∀ e ∈ ps, 0 < e.2 → p e.1 e.2 = candP u r s h e.1 e.2) ∧
      (∀ e ∈ qs, 0 < e.2 → q e.1 e.2 = candQ u r s h e.1 e.2) := by
  let u := p 2 7
  let r := q 2 11
  let s := q 2 12
  let h := q 1 11
  obtain ⟨hu,hA⟩ := w2AlignModelTop p q r s h source p1 p8 d12
  have hchecked : CheckedLower (candP u r s h) (candQ u r s h) :=
    ⟨W2Projection.candidateRows4 u r s h hu, W2Projection.candidateRows3 u r s h hu,
     W2Projection.candidateRows2 u r s h hu, W2Projection.candidateRows1 u r s h hu⟩
  exact uniqueCoordinates p q _ _ source hchecked p1 p8 d12
    (fun i lo hi => hA i (Finset.mem_Icc.mpr ⟨lo,hi⟩))
    (p08.trans (w2ValueP0d8 u r s h).symm) (w2ValueQ2d11 u r s h).symm
    (w2ValueQ2d12 u r s h).symm (w2ValueQ1d11 u r s h).symm


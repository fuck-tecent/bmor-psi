import Mathlib
/- Adapted from OpenAI NavierStokesAndEuler, NavierStokes/SmoothPowerMomentMatrix.lean
at f9e8bc5b38b6e212696e8a30e3e91517af887bbd. Apache-2.0.
Changes: isolated the determinant helper and restated inversion for entrywise families.
License: https://www.apache.org/licenses/LICENSE-2.0
-/
open scoped ContDiff Matrix.Norms.Elementwise
private
theorem miDet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {U : Set E}
    (M : E → Matrix (Fin n) (Fin n) ℝ)
    (hM : ContDiffOn ℝ ∞ M U) : ContDiffOn ℝ ∞ (fun p => (M p).det) U := by
  classical
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  apply contDiffOn_const.mul
  apply contDiffOn_prod
  intro i _
  exact (contDiffOn_pi.mp (contDiffOn_pi.mp hM (σ i)) i)

theorem Conjectures.Millennium.SmoothMatrixInversionOnSet : (by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E], ∀ (n : ℕ) (U : Set E) (M : E → Matrix (Fin n) (Fin n) ℝ),
    ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fun p i j => M p i j) U → (∀ p ∈ U, (M p).det ≠ 0) →
    ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) (fun p i j => ((M p)⁻¹) i j) U) := by
  intro E _ _ n U M hM hdet
  classical
  have hd := (miDet M hM).inv hdet
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply hd.mul
  apply miDet
  apply contDiffOn_pi.mpr
  intro k
  apply contDiffOn_pi.mpr
  intro t
  by_cases hkj : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simpa only [Matrix.updateRow_ne hkj] using
      (contDiffOn_pi.mp (contDiffOn_pi.mp hM k) t)

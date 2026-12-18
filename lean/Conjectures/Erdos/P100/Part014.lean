import Conjectures.Erdos.P100.Part013

section
namespace OAI
section
open scoped BigOperators Matrix Pointwise
namespace Erdos3.BohrProgression
open Erdos3.BohrLattice.BoxCertificate
open Erdos3.BohrLattice.MinkowskiSecondBox
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def indexedCyclicCharacter {N : ℕ}
    (Gamma : Finset (ZMod N)) : Fin (Gamma.card + 1) → ZMod N :=
  Fin.cases 1 fun i => (Gamma.equivFin.symm i : Gamma)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma indexedCyclicCharacter_zero {N : ℕ}
    (Gamma : Finset (ZMod N)) : indexedCyclicCharacter Gamma 0 = 1 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bohrLatticeMatrixInt {N : ℕ} (Gamma : Finset (ZMod N)) :
    Matrix (Fin (Gamma.card + 1)) (Fin (Gamma.card + 1)) ℤ :=
  fun i j => if j = 0 then ((indexedCyclicCharacter Gamma i).val : ℤ)
    else if i = j then (N : ℤ) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bohrLatticeMatrix {N : ℕ} (Gamma : Finset (ZMod N)) :
    Matrix (Fin (Gamma.card + 1)) (Fin (Gamma.card + 1)) ℝ :=
  (bohrLatticeMatrixInt Gamma).map (Int.castRingHom ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bohrLatticeMatrixInt_zero_succ {N : ℕ}
    (Gamma : Finset (ZMod N)) (j : Fin Gamma.card) :
    bohrLatticeMatrixInt Gamma 0 j.succ = 0 := by
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, bohrLatticeMatrixInt, (Fin.succ_ne_zero j).symm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bohrLatticeMatrix_zero_zero {N : ℕ}
    (Gamma : Finset (ZMod N)) (hN : 1 < N) :
    bohrLatticeMatrix Gamma 0 0 = 1 := by
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, indexedCyclicCharacter_zero, mul_comm, bohrLatticeMatrix, bohrLatticeMatrixInt, ZMod.val_one'' (by omega : N ≠ 1)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bohrLatticeMatrix_zero_succ {N : ℕ}
    (Gamma : Finset (ZMod N)) (j : Fin Gamma.card) :
    bohrLatticeMatrix Gamma 0 j.succ = 0 := by
  simp [OAI.Erdos3.BohrProgression.bohrLatticeMatrixInt_zero_succ, OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, indexedCyclicCharacter_zero, mul_comm, bohrLatticeMatrix]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bohrLatticeMatrix_succ_succ {N : ℕ}
    (Gamma : Finset (ZMod N)) (i j : Fin Gamma.card) :
    bohrLatticeMatrix Gamma i.succ j.succ =
      if i = j then (N : ℝ) else 0 := by
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, indexedCyclicCharacter_zero, mul_comm, bohrLatticeMatrix, bohrLatticeMatrixInt, Fin.succ_inj]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma det_bohrLatticeMatrix {N : ℕ} (Gamma : Finset (ZMod N)) (hN : 1 < N) :
    (bohrLatticeMatrix Gamma).det = (N : ℝ) ^ Gamma.card := by
  have hminor :
      (bohrLatticeMatrix Gamma).submatrix Fin.succ (Fin.succAbove 0) =
        Matrix.diagonal (fun _ : Fin Gamma.card => (N : ℝ)) := by
    ext i j
    rw [Matrix.diagonal_apply]
    simp [OAI.Erdos3.BohrProgression.bohrLatticeMatrix_succ_succ, OAI.Erdos3.BohrProgression.bohrLatticeMatrix_zero_succ, OAI.Erdos3.BohrProgression.bohrLatticeMatrix_zero_zero, OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, Matrix.submatrix]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [bohrLatticeMatrix_zero_zero Gamma hN, bohrLatticeMatrix_zero_succ]
  rw [hminor]
  rw [Matrix.det_diagonal]
  simp [OAI.Erdos3.BohrProgression.bohrLatticeMatrix_succ_succ, OAI.Erdos3.BohrProgression.bohrLatticeMatrix_zero_succ, OAI.Erdos3.BohrProgression.bohrLatticeMatrix_zero_zero, OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma det_bohrLatticeMatrix_ne_zero {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) :
    (bohrLatticeMatrix Gamma).det ≠ 0 := by
  rw [det_bohrLatticeMatrix Gamma hN]
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def bohrLatticeBasis {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) :
    Module.Basis (Fin (Gamma.card + 1)) ℝ
      (Fin (Gamma.card + 1) → ℝ) :=
  matrixBasis (bohrLatticeMatrix Gamma)
    (det_bohrLatticeMatrix_ne_zero Gamma hN)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bohrLatticeBasis_apply {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N)
    (j i : Fin (Gamma.card + 1)) :
    bohrLatticeBasis Gamma hN j i = bohrLatticeMatrix Gamma i j := by
  exact congrFun (matrixBasis_apply (bohrLatticeMatrix Gamma)
    (det_bohrLatticeMatrix_ne_zero Gamma hN) j) i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bohrLatticePoint {N : ℕ} (Gamma : Finset (ZMod N))
    (z : Fin (Gamma.card + 1) → ℤ) : Fin (Gamma.card + 1) → ℤ :=
  Matrix.mulVec (bohrLatticeMatrixInt Gamma) z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma intCastVec_bohrLatticePoint {N : ℕ} (Gamma : Finset (ZMod N))
    (z : Fin (Gamma.card + 1) → ℤ) :
    intCastVec (bohrLatticePoint Gamma z) =
      Matrix.mulVec (bohrLatticeMatrix Gamma) (intCastVec z) := by
  funext i
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, indexedCyclicCharacter_zero, mul_comm, bohrLatticePoint, bohrLatticeMatrix, Matrix.mulVec, dotProduct,
    intCastVec]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bohrLatticePoint_zero {N : ℕ} (Gamma : Finset (ZMod N)) (hN : 1 < N)
    (z : Fin (Gamma.card + 1) → ℤ) :
    bohrLatticePoint Gamma z 0 = z 0 := by
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, indexedCyclicCharacter_zero, mul_comm, bohrLatticePoint, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    bohrLatticeMatrixInt, ZMod.val_one'' (by omega : N ≠ 1),
    (fun x : Fin Gamma.card => (Fin.succ_ne_zero x).symm)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bohrLatticePoint_cast_coordinate {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (z : Fin (Gamma.card + 1) → ℤ)
    (hN : 1 < N)
    (i : Fin (Gamma.card + 1)) :
    (bohrLatticePoint Gamma z i : ZMod N) =
      (bohrLatticePoint Gamma z 0 : ZMod N) *
        indexedCyclicCharacter Gamma i := by
  rw [bohrLatticePoint_zero Gamma hN]
  simp only [bohrLatticePoint, Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_succ]
  simp only [bohrLatticeMatrixInt]
  by_cases hi : i = 0
  · subst i
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, mul_comm]
  · simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure CyclicCenteredGAP (N : ℕ) where
  rank : ℕ
  step : Fin rank → ZMod N
  radius : Fin rank → ℕ
namespace CyclicCenteredGAP
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Param {N : ℕ} (Q : CyclicCenteredGAP N) :=
  (i : Fin Q.rank) → Fin (2 * Q.radius i + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coeff {N : ℕ} (Q : CyclicCenteredGAP N) (x : Q.Param)
    (i : Fin Q.rank) : ℤ := (x i : ℤ) - Q.radius i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def eval {N : ℕ} (Q : CyclicCenteredGAP N) (x : Q.Param) : ZMod N :=
  ∑ i, (Q.coeff x i : ZMod N) * Q.step i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def carrier {N : ℕ} (Q : CyclicCenteredGAP N) : Finset (ZMod N) :=
  (Finset.univ : Finset Q.Param).image Q.eval
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Proper {N : ℕ} (Q : CyclicCenteredGAP N) : Prop :=
  Function.Injective Q.eval
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma card_carrier_of_proper {N : ℕ} (Q : CyclicCenteredGAP N)
    (hQ : Q.Proper) :
    Q.carrier.card = ∏ i, (2 * Q.radius i + 1) := by
  rw [carrier, Finset.card_image_of_injective _ hQ, Finset.card_univ]
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, Param]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coeff_abs_le {N : ℕ} (Q : CyclicCenteredGAP N)
    (x : Q.Param) (i : Fin Q.rank) :
    |Q.coeff x i| ≤ (Q.radius i : ℤ) := by
  change |(x i : ℤ) - Q.radius i| ≤ (Q.radius i : ℤ)
  rw [abs_le]
  have hi := (x i).isLt
  change (x i : ℕ) < 2 * Q.radius i + 1 at hi
  constructor <;> omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma coeff_sub_abs_le_two_mul {N : ℕ} (Q : CyclicCenteredGAP N)
    (x y : Q.Param) (i : Fin Q.rank) :
    |Q.coeff x i - Q.coeff y i| ≤ (2 * Q.radius i : ℕ) := by
  calc
    |Q.coeff x i - Q.coeff y i| ≤
        |Q.coeff x i| + |Q.coeff y i| := abs_sub _ _
    _ ≤ (Q.radius i : ℤ) + Q.radius i :=
      (add_le_add) (Q.coeff_abs_le x i) (Q.coeff_abs_le y i)
    _ = (2 * Q.radius i : ℕ) := by push_cast; ring
end CyclicCenteredGAP
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def bohrSuccessiveCertificate {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R) :
    SuccessiveProductCertificate
      (Submodule.span ℤ (Set.range (bohrLatticeBasis Gamma hN))).toAddSubgroup
      (fun _ => R)
      (minkowskiSecondConstant (Gamma.card + 1) *
        |(Matrix.of (bohrLatticeBasis Gamma hN)).det| *
          (∏ _i : Fin (Gamma.card + 1), R)⁻¹) :=
  Classical.choice
    (realBox_has_minkowskiSecondCertificate
      (bohrLatticeBasis Gamma hN) (fun _ => R) (fun _ => hR))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def bohrCertificateCoeff {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i : Fin (Gamma.card + 1)) : Fin (Gamma.card + 1) → ℤ :=
  Classical.choose
    ((Submodule.mem_span_range_iff_exists_fun ℤ).mp
      ((bohrSuccessiveCertificate Gamma hN R hR).point_mem i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bohrCertificateCoeff_spec {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i : Fin (Gamma.card + 1)) :
    ∑ j, bohrCertificateCoeff Gamma hN R hR i j •
        bohrLatticeBasis Gamma hN j =
      (bohrSuccessiveCertificate Gamma hN R hR).point i :=
  Classical.choose_spec
    ((Submodule.mem_span_range_iff_exists_fun ℤ).mp
      ((bohrSuccessiveCertificate Gamma hN R hR).point_mem i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def bohrCertificatePoint {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i : Fin (Gamma.card + 1)) : Fin (Gamma.card + 1) → ℤ :=
  bohrLatticePoint Gamma (bohrCertificateCoeff Gamma hN R hR i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma intCastVec_bohrCertificatePoint {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i : Fin (Gamma.card + 1)) :
    intCastVec (bohrCertificatePoint Gamma hN R hR i) =
      (bohrSuccessiveCertificate Gamma hN R hR).point i := by
  rw [bohrCertificatePoint, intCastVec_bohrLatticePoint]
  rw [← bohrCertificateCoeff_spec Gamma hN R hR i]
  funext k
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [bohrLatticeBasis_apply]
  simp [OAI.Erdos3.BohrProgression.bohrLatticeBasis_apply, OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, intCastVec, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bohrCertificatePoint_independent {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R) :
    LinearIndependent ℝ (fun i =>
      intCastVec (bohrCertificatePoint Gamma hN R hR i)) := by
  simpa only [intCastVec_bohrCertificatePoint] using
    (bohrSuccessiveCertificate Gamma hN R hR).independent
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bohrCertificate_scale_pos {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i : Fin (Gamma.card + 1)) :
    0 < (bohrSuccessiveCertificate Gamma hN R hR).scale i := by
  let C := bohrSuccessiveCertificate Gamma hN R hR
  have hs := C.scale_nonneg i
  refine hs.lt_of_ne ?_
  intro hz
  have hpzero : C.point i = 0 := by
    have hm := C.mem_scaledBox i
    rw [← hz, zero_smul] at hm
    ext j
    have hlo := hm.1 j
    have hhi := hm.2 j
    simp only [Pi.zero_apply, neg_zero] at hlo hhi
    exact le_antisymm hhi hlo
  exact C.independent.ne_zero i hpzero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def bohrProgressionRadius {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i : Fin (Gamma.card + 1)) : ℕ :=
  ⌊((4 * (Gamma.card + 1) : ℝ) *
      (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def bohrCyclicProgression {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R) :
    CyclicCenteredGAP N where
  rank := Gamma.card + 1
  step i := (bohrCertificatePoint Gamma hN R hR i 0 : ZMod N)
  radius := bohrProgressionRadius Gamma hN R hR
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bohrProgressionRadius_mul_scale_le {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i : Fin (Gamma.card + 1)) :
    (bohrProgressionRadius Gamma hN R hR i : ℝ) *
        (bohrSuccessiveCertificate Gamma hN R hR).scale i ≤
      1 / (4 * (Gamma.card + 1) : ℝ) := by
  let s := (bohrSuccessiveCertificate Gamma hN R hR).scale i
  have hs : 0 < s := bohrCertificate_scale_pos Gamma hN R hR i
  have hm : (0 : ℝ) < 4 * (Gamma.card + 1) := by positivity
  have hfloor :
      (bohrProgressionRadius Gamma hN R hR i : ℝ) ≤
        ((4 * (Gamma.card + 1) : ℝ) * s)⁻¹ := by
    apply Nat.floor_le
    positivity
  calc
    (bohrProgressionRadius Gamma hN R hR i : ℝ) * s ≤
        ((4 * (Gamma.card + 1) : ℝ) * s)⁻¹ * s :=
      mul_le_mul_of_nonneg_right hfloor hs.le
    _ = 1 / (4 * (Gamma.card + 1) : ℝ) := by
      field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abs_intCast_bohrCertificatePoint_le {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i j : Fin (Gamma.card + 1)) :
    |(bohrCertificatePoint Gamma hN R hR i j : ℝ)| ≤
      (bohrSuccessiveCertificate Gamma hN R hR).scale i * R := by
  let C := bohrSuccessiveCertificate Gamma hN R hR
  have hm := C.mem_scaledBox i
  have hlo := hm.1 j
  have hhi := hm.2 j
  rw [← intCastVec_bohrCertificatePoint Gamma hN R hR i] at hlo hhi
  change -(C.scale i * R) ≤
      (bohrCertificatePoint Gamma hN R hR i j : ℝ) at hlo
  change (bohrCertificatePoint Gamma hN R hR i j : ℝ) ≤
      C.scale i * R at hhi
  exact (abs_le.mpr ⟨hlo, hhi⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bohrCertificateCombination {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (u : Fin (Gamma.card + 1) → ℤ) : Fin (Gamma.card + 1) → ℤ :=
  fun j => ∑ i, u i * bohrCertificatePoint Gamma hN R hR i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma bohrCertificateCombination_cast_coordinate {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (u : Fin (Gamma.card + 1) → ℤ) (j : Fin (Gamma.card + 1)) :
    (bohrCertificateCombination Gamma hN R hR u j : ZMod N) =
      (bohrCertificateCombination Gamma hN R hR u 0 : ZMod N) *
        indexedCyclicCharacter Gamma j := by
  simp only [bohrCertificateCombination, Int.cast_sum, Int.cast_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hp := bohrLatticePoint_cast_coordinate Gamma
    (bohrCertificateCoeff Gamma hN R hR i) hN j
  change (bohrCertificatePoint Gamma hN R hR i j : ZMod N) =
    (bohrCertificatePoint Gamma hN R hR i 0 : ZMod N) *
      indexedCyclicCharacter Gamma j at hp
  rw [hp]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abs_intCast_bohrCertificateCombination_le {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (a : ℕ) (u : Fin (Gamma.card + 1) → ℤ)
    (hu : ∀ i, |u i| ≤ (a * bohrProgressionRadius Gamma hN R hR i : ℕ))
    (j : Fin (Gamma.card + 1)) :
    |(bohrCertificateCombination Gamma hN R hR u j : ℝ)| ≤
      (a : ℝ) * R / 4 := by
  let m := Gamma.card + 1
  have hm : (0 : ℝ) < m := by positivity
  have hR0 : 0 ≤ R := hR.le
  have hterm (i : Fin m) :
      |(u i : ℝ) *
          (bohrCertificatePoint Gamma hN R hR i j : ℝ)| ≤
        (a : ℝ) * R / (4 * m : ℝ) := by
    rw [abs_mul]
    have huR : |(u i : ℝ)| ≤
        (a : ℝ) * bohrProgressionRadius Gamma hN R hR i := by
      rw [← Int.cast_abs]
      exact_mod_cast hu i
    calc
      |(u i : ℝ)| *
          |(bohrCertificatePoint Gamma hN R hR i j : ℝ)| ≤
        ((a : ℝ) * bohrProgressionRadius Gamma hN R hR i) *
          ((bohrSuccessiveCertificate Gamma hN R hR).scale i * R) := by
            gcongr
            exact abs_intCast_bohrCertificatePoint_le Gamma hN R hR i j
      _ = (a : ℝ) *
          ((bohrProgressionRadius Gamma hN R hR i : ℝ) *
            (bohrSuccessiveCertificate Gamma hN R hR).scale i) * R := by ring
      _ ≤ (a : ℝ) * (1 / (4 * m : ℝ)) * R := by
        gcongr
        simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, m, Nat.cast_add, Nat.cast_one] using
          bohrProgressionRadius_mul_scale_le Gamma hN R hR i
      _ = (a : ℝ) * R / (4 * m : ℝ) := by ring
  have hcast : (bohrCertificateCombination Gamma hN R hR u j : ℝ) =
      ∑ i, (u i : ℝ) *
        (bohrCertificatePoint Gamma hN R hR i j : ℝ) := by
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, bohrCertificateCombination]
  rw [hcast]
  calc
    |∑ i, (u i : ℝ) *
        (bohrCertificatePoint Gamma hN R hR i j : ℝ)| ≤
      ∑ i, |(u i : ℝ) *
        (bohrCertificatePoint Gamma hN R hR i j : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, ((a : ℝ) * R / (4 * m : ℝ)) := by
      exact Finset.sum_le_sum fun i hi => hterm i
    _ = (a : ℝ) * R / 4 := by
      simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, m]
      field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eval_bohrCyclicProgression {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (x : (bohrCyclicProgression Gamma hN R hR).Param) :
    (bohrCyclicProgression Gamma hN R hR).eval x =
      (bohrCertificateCombination Gamma hN R hR
        ((bohrCyclicProgression Gamma hN R hR).coeff x) 0 : ZMod N) := by
  simp only [CyclicCenteredGAP.eval, bohrCyclicProgression,
    bohrCertificateCombination, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma int_eq_zero_of_cast_zmod_eq_zero_of_abs_lt {N : ℕ} [NeZero N]
    {t : ℤ} (ht0 : (t : ZMod N) = 0) (htN : |(t : ℝ)| < N) : t = 0 := by
  have hdvd : (N : ℤ) ∣ t :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd t N).mp ht0
  have habs : (t.natAbs : ℝ) = |(t : ℝ)| := by
    calc
      (t.natAbs : ℝ) = (((t.natAbs : ℕ) : ℤ) : ℝ) := by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
      _ = ((|t| : ℤ) : ℝ) := by rw [Int.natCast_natAbs]
      _ = |(t : ℝ)| := Int.cast_abs
  have hnat : t.natAbs < N := by
    exact_mod_cast (habs.trans_lt htN)
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd
  simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] using hnat
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bohrCyclicProgression_proper {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (hsmall : R < 2 * N) :
    (bohrCyclicProgression Gamma hN R hR).Proper := by
  let Q := bohrCyclicProgression Gamma hN R hR
  intro x y hxy
  let u : Fin (Gamma.card + 1) → ℤ := fun i => Q.coeff x i - Q.coeff y i
  let v := bohrCertificateCombination Gamma hN R hR u
  have hu (i : Fin (Gamma.card + 1)) :
      |u i| ≤ (2 * bohrProgressionRadius Gamma hN R hR i : ℕ) := by
    exact CyclicCenteredGAP.coeff_sub_abs_le_two_mul Q x y i
  have hv0cast : (v 0 : ZMod N) = 0 := by
    have hx := eval_bohrCyclicProgression Gamma hN R hR x
    have hy := eval_bohrCyclicProgression Gamma hN R hR y
    have hvsub : (v 0 : ZMod N) =
        (bohrCyclicProgression Gamma hN R hR).eval x -
          (bohrCyclicProgression Gamma hN R hR).eval y := by
      rw [hx, hy]
      simp only [v, u, bohrCertificateCombination, Int.cast_sum, Int.cast_mul,
        Int.cast_sub]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hvsub, hxy, sub_self]
  have hvcast (j : Fin (Gamma.card + 1)) : (v j : ZMod N) = 0 := by
    rw [bohrCertificateCombination_cast_coordinate Gamma hN R hR u j,
      hv0cast, zero_mul]
  have hvabs (j : Fin (Gamma.card + 1)) : |(v j : ℝ)| ≤ R / 2 := by
    convert abs_intCast_bohrCertificateCombination_le Gamma hN R hR 2 u hu j
      using 1; norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]; ring
  have hvzero : v = 0 := by
    funext j
    apply int_eq_zero_of_cast_zmod_eq_zero_of_abs_lt (hvcast j)
    exact (hvabs j).trans_lt (by linarith)
  have hsum : ∑ i, (u i : ℝ) •
      intCastVec (bohrCertificatePoint Gamma hN R hR i) = 0 := by
    funext j
    have hj := congrFun hvzero j
    have hjR : (v j : ℝ) = 0 := by exact_mod_cast hj
    simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, v, bohrCertificateCombination, intCastVec] using hjR
  have huR : ∀ i, (u i : ℝ) = 0 :=
    (Fintype.linearIndependent_iff.mp
      (bohrCertificatePoint_independent Gamma hN R hR)) _ hsum
  have hu0 : u = 0 := by
    funext i
    change u i = 0
    exact_mod_cast huR i
  funext i
  apply Fin.ext
  have hi0 : u i = 0 := by
    change u i = (0 : Fin (Gamma.card + 1) → ℤ) i
    exact congrFun hu0 i
  have hi : (x i : ℤ) = (y i : ℤ) := by
    dsimp only [u, Q] at hi0
    simp only [CyclicCenteredGAP.coeff] at hi0
    omega
  exact_mod_cast hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma matrixOf_bohrLatticeBasis {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) :
    Matrix.of (bohrLatticeBasis Gamma hN) =
      (bohrLatticeMatrix Gamma)ᵀ := by
  ext i j
  rw [Matrix.of_apply, Matrix.transpose_apply]
  exact bohrLatticeBasis_apply Gamma hN i j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abs_det_matrixOf_bohrLatticeBasis {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) :
    |(Matrix.of (bohrLatticeBasis Gamma hN)).det| =
      (N : ℝ) ^ Gamma.card := by
  rw [matrixOf_bohrLatticeBasis Gamma hN,
    Matrix.det_transpose, det_bohrLatticeMatrix Gamma hN, abs_of_nonneg]
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma inv_scale_le_two_mul_bohrProgressionRadius_add_one
    {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (i : Fin (Gamma.card + 1)) :
    (((4 * (Gamma.card + 1) : ℝ) *
        (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹) ≤
      2 * (bohrProgressionRadius Gamma hN R hR i : ℝ) + 1 := by
  have hlt := Nat.lt_floor_add_one
    (((4 * (Gamma.card + 1) : ℝ) *
      (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹)
  change (((4 * (Gamma.card + 1) : ℝ) *
      (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹) <
    (bohrProgressionRadius Gamma hN R hR i : ℝ) + 1 at hlt
  have hradius : 0 ≤ (bohrProgressionRadius Gamma hN R hR i : ℝ) := by
    positivity
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bohrCyclicProgression_card_lower_bound {N : ℕ} [NeZero N]
    (Gamma : Finset (ZMod N)) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (hsmall : R < 2 * N) :
    ((((4 * (Gamma.card + 1) : ℝ) ^ (Gamma.card + 1)) *
        (minkowskiSecondConstant (Gamma.card + 1) *
          (N : ℝ) ^ Gamma.card *
            (R ^ (Gamma.card + 1))⁻¹))⁻¹) ≤
      ((bohrCyclicProgression Gamma hN R hR).carrier.card : ℝ) := by
  let c : ℝ := 4 * (Gamma.card + 1)
  let B : ℝ := minkowskiSecondConstant (Gamma.card + 1) *
    |(Matrix.of (bohrLatticeBasis Gamma hN)).det| *
      (∏ _i : Fin (Gamma.card + 1), R)⁻¹
  have hc : 0 < c := by positivity
  have hscale (i : Fin (Gamma.card + 1)) :
      0 < (bohrSuccessiveCertificate Gamma hN R hR).scale i := by
    exact bohrCertificate_scale_pos Gamma hN R hR i
  have hprodscale : 0 <
      ∏ i, (bohrSuccessiveCertificate Gamma hN R hR).scale i := by
    exact Finset.prod_pos fun i _ => hscale i
  have hB : 0 < B := by
    simp only [B, abs_det_matrixOf_bohrLatticeBasis Gamma hN,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    unfold minkowskiSecondConstant
    positivity
  have hcertificate :
      (∏ i, (bohrSuccessiveCertificate Gamma hN R hR).scale i) ≤ B := by
    exact (bohrSuccessiveCertificate Gamma hN R hR).product_le
  have hreciprocal : (c ^ (Gamma.card + 1) * B)⁻¹ ≤
      (c ^ (Gamma.card + 1) *
        ∏ i, (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹ := by
    apply (inv_le_inv₀ (mul_pos (pow_pos hc _) hB)
      (mul_pos (pow_pos hc _) hprodscale)).2
    exact mul_le_mul_of_nonneg_left hcertificate (pow_nonneg hc.le _)
  have hproduct :
      (c ^ (Gamma.card + 1) *
        ∏ i, (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹ ≤
      ∏ i : Fin (Gamma.card + 1),
        (2 * (bohrProgressionRadius Gamma hN R hR i : ℝ) + 1) := by
    calc
      (c ^ (Gamma.card + 1) *
          ∏ i, (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹ =
          (∏ i : Fin (Gamma.card + 1),
            c * (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹ := by
            congr 1
            rw [Finset.prod_mul_distrib]
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∏ i : Fin (Gamma.card + 1),
          (c * (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹ := by
            rw [Finset.prod_inv_distrib]
      _ ≤ ∏ i : Fin (Gamma.card + 1),
          (2 * (bohrProgressionRadius Gamma hN R hR i : ℝ) + 1) := by
            apply Finset.prod_le_prod₀
            · intro i hi
              exact inv_nonneg.mpr (mul_nonneg hc.le
                ((bohrSuccessiveCertificate Gamma hN R hR).scale_nonneg i))
            · intro i hi
              simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, c] using
                inv_scale_le_two_mul_bohrProgressionRadius_add_one
                  Gamma hN R hR i
  have hcard := CyclicCenteredGAP.card_carrier_of_proper
    (bohrCyclicProgression Gamma hN R hR)
    (bohrCyclicProgression_proper Gamma hN R hR hsmall)
  have hBform : B = minkowskiSecondConstant (Gamma.card + 1) *
      (N : ℝ) ^ Gamma.card * (R ^ (Gamma.card + 1))⁻¹ := by
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, B, abs_det_matrixOf_bohrLatticeBasis Gamma hN,
      Finset.prod_const]
  calc
    ((((4 * (Gamma.card + 1) : ℝ) ^ (Gamma.card + 1)) *
        (minkowskiSecondConstant (Gamma.card + 1) *
          (N : ℝ) ^ Gamma.card *
            (R ^ (Gamma.card + 1))⁻¹))⁻¹) =
        (c ^ (Gamma.card + 1) * B)⁻¹ := by
      rw [hBform]
    _ ≤ (c ^ (Gamma.card + 1) *
        ∏ i, (bohrSuccessiveCertificate Gamma hN R hR).scale i)⁻¹ :=
      hreciprocal
    _ ≤ ∏ i : Fin (Gamma.card + 1),
        (2 * (bohrProgressionRadius Gamma hN R hR i : ℝ) + 1) := hproduct
    _ = ((bohrCyclicProgression Gamma hN R hR).carrier.card : ℝ) := by
      rw [hcard]
      norm_cast
end
end Erdos3.BohrProgression
end
section
namespace Erdos3.BohrProgression
open scoped BigOperators
open BohrLattice.MinkowskiSecondBox
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bohrCyclicProgression_carrier_subset {N : ℕ} [NeZero N]
    (B : CyclicBohr.Set N) (hN : 1 < N) (R : ℝ) (hR : 0 < R)
    (hsmall : 2 * R ≤ B.radius * N) :
    (bohrCyclicProgression B.frequencies hN R hR).carrier ⊆ B.carrier := by
  intro z hz
  obtain ⟨x, _hx, rfl⟩ := Finset.mem_image.mp hz
  rw [CyclicBohr.Set.mem_carrier]
  intro k hk
  let Γ := B.frequencies
  let i : Fin Γ.card := Γ.equivFin ⟨k, hk⟩
  let u : Fin (Γ.card + 1) → ℤ :=
    (bohrCyclicProgression Γ hN R hR).coeff x
  let v := bohrCertificateCombination Γ hN R hR u
  have hu (j : Fin (Γ.card + 1)) :
      |u j| ≤ (bohrProgressionRadius Γ hN R hR j : ℕ) :=
    CyclicCenteredGAP.coeff_abs_le (bohrCyclicProgression Γ hN R hR) x j
  have heval : (bohrCyclicProgression Γ hN R hR).eval x = (v 0 : ZMod N) :=
    eval_bohrCyclicProgression Γ hN R hR x
  have hchar : indexedCyclicCharacter Γ i.succ = k := by
    change ((Γ.equivFin.symm i : Γ) : ZMod N) = k
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.mem_carrier, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, i]
  have hvchar : k * (bohrCyclicProgression Γ hN R hR).eval x =
      (v i.succ : ZMod N) := by
    rw [bohrCertificateCombination_cast_coordinate Γ hN R hR u i.succ,
      hchar, heval, mul_comm]
  have hvabs : |(v i.succ : ℝ)| ≤ R / 4 := by
    simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.mem_carrier, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] using abs_intCast_bohrCertificateCombination_le Γ hN R hR 1 u
      (by simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.mem_carrier, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] using hu) i.succ
  refine (CyclicBohr.norm_one_sub_character_le_of_mul_eq_intCast
    k _ (v i.succ) hvchar).trans ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  apply (div_le_iff₀ hNpos).2
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_proper_progression_subset {N : ℕ} [NeZero N]
    (B : CyclicBohr.Set N) (hB : 0 < B.radius) (hB1 : B.radius ≤ 1)
    (hN : 1 < N) :
    ∃ Q : CyclicCenteredGAP N,
      Q.rank = B.rank + 1 ∧ Q.Proper ∧ Q.carrier ⊆ B.carrier ∧
      (N : ℝ) * (B.radius / (8 * (B.rank + 1))) ^ (B.rank + 1) /
        minkowskiSecondConstant (B.rank + 1) ≤ (Q.carrier.card : ℝ) := by
  let R := B.radius * N / 2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hR : 0 < R := by dsimp [R]; positivity
  have hsmall : R < 2 * N := by dsimp [R]; nlinarith
  refine ⟨bohrCyclicProgression B.frequencies hN R hR, rfl,
    bohrCyclicProgression_proper B.frequencies hN R hR hsmall,
    bohrCyclicProgression_carrier_subset B hN R hR (by dsimp [R]; linarith), ?_⟩
  have hcard := bohrCyclicProgression_card_lower_bound B.frequencies hN R hR hsmall
  have hn : (0 : ℝ) < B.rank + 1 := by positivity
  have hc : 0 < minkowskiSecondConstant (B.rank + 1) := by
    unfold minkowskiSecondConstant
    positivity
  have heq :
      (N : ℝ) * (B.radius / (8 * (B.rank + 1))) ^ (B.rank + 1) /
          minkowskiSecondConstant (B.rank + 1) =
        (((4 * (B.rank + 1) : ℝ) ^ (B.rank + 1)) *
          (minkowskiSecondConstant (B.rank + 1) * (N : ℝ) ^ B.rank *
            (R ^ (B.rank + 1))⁻¹))⁻¹ := by
    dsimp [R]
    simp only [div_pow, mul_pow, pow_succ, mul_inv_rev, inv_inv]
    field_simp
    rw [show (8 : ℝ) ^ B.rank = (2 : ℝ) ^ B.rank * 4 ^ B.rank by
      rw [← mul_pow]; norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]]
    ring
  rw [heq]
  exact hcard
end Erdos3.BohrProgression
end
section
namespace Erdos3.BohrProgression
open BohrLattice.MinkowskiSecondBox
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma minkowskiSecondConstant_le_exp (m : ℕ) :
    minkowskiSecondConstant m ≤ Real.exp (2 * (m : ℝ) ^ 2) := by
  have hidx : m * (m - 1) / 2 ≤ m * m :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left m (Nat.sub_le m 1))
  have hcast : ((m * (m - 1) / 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [pow_two]
    exact_mod_cast hidx
  calc
    minkowskiSecondConstant m = (2 : ℝ) ^ (m * (m - 1) / 2) := rfl
    _ ≤ Real.exp 2 ^ (m * (m - 1) / 2) := by
      apply pow_le_pow_left₀ (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
      linarith [Real.add_one_le_exp (2 : ℝ)]
    _ = Real.exp (((m * (m - 1) / 2 : ℕ) : ℝ) * 2) :=
      (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (2 * (m : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma progression_size_factor_lower_bound (m : ℕ) (hm : 0 < m)
    {w δ : ℝ} (hδ : Real.exp (-w) ≤ δ) :
    Real.exp (-((m : ℝ) * w + 10 * (m : ℝ) ^ 2)) ≤
      (δ / (8 * m)) ^ m / minkowskiSecondConstant m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hden : (0 : ℝ) < 8 * m := by positivity
  have hrecip : Real.exp (-(8 * m : ℝ)) ≤ (8 * m : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    apply (inv_le_inv₀ (Real.exp_pos _) hden).2
    linarith [Real.add_one_le_exp (8 * m : ℝ)]
  have hbase : Real.exp (-(w + 8 * m)) ≤ δ / (8 * m) := by
    calc
      Real.exp (-(w + 8 * m)) = Real.exp (-w) * Real.exp (-(8 * m : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ δ * (8 * m : ℝ)⁻¹ :=
        mul_le_mul hδ hrecip (Real.exp_pos _).le ((Real.exp_pos _).le.trans hδ)
      _ = δ / (8 * m) := by rw [div_eq_mul_inv]
  have hpower : Real.exp (-((m : ℝ) * w + 8 * (m : ℝ) ^ 2)) ≤
      (δ / (8 * m)) ^ m := by
    calc
      _ = Real.exp (-(w + 8 * m)) ^ m := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hbase _
  have hc : 0 < minkowskiSecondConstant m := by
    unfold minkowskiSecondConstant
    positivity
  have hinv : Real.exp (-(2 * (m : ℝ) ^ 2)) ≤ (minkowskiSecondConstant m)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) hc).2 (minkowskiSecondConstant_le_exp m)
  calc
    _ = Real.exp (-((m : ℝ) * w + 8 * (m : ℝ) ^ 2)) *
        Real.exp (-(2 * (m : ℝ) ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ (δ / (8 * m)) ^ m * (minkowskiSecondConstant m)⁻¹ :=
      mul_le_mul hpower hinv (Real.exp_pos _).le ((Real.exp_pos _).le.trans hpower)
    _ = _ := by simp only [div_eq_mul_inv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_large_proper_progression {N : ℕ} [NeZero N]
    (B : CyclicBohr.Set N) (hB : 0 < B.radius) (hB1 : B.radius ≤ 1)
    (hN : 1 < N) {w : ℝ} (hwidth : Real.exp (-w) ≤ B.radius) :
    ∃ Q : CyclicCenteredGAP N,
      Q.rank = B.rank + 1 ∧ Q.Proper ∧ Q.carrier ⊆ B.carrier ∧
      Real.exp (-(((B.rank : ℝ) + 1) * w + 10 * ((B.rank : ℝ) + 1) ^ 2)) * N ≤
        (Q.carrier.card : ℝ) := by
  obtain ⟨Q, hr, hQ, hsub, hcard⟩ := exists_proper_progression_subset B hB hB1 hN
  refine ⟨Q, hr, hQ, hsub, ?_⟩
  have hfactor := progression_size_factor_lower_bound (B.rank + 1) (by omega) hwidth
  push_cast at hfactor
  calc
    _ ≤ ((B.radius / (8 * ((B.rank : ℝ) + 1))) ^ (B.rank + 1) /
        minkowskiSecondConstant (B.rank + 1)) * N :=
      mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg N)
    _ = _ := by ring
    _ ≤ _ := hcard
end Erdos3.BohrProgression
end
section
namespace Erdos3.BohrProgression
namespace CyclicCenteredGAP
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def zero (N : ℕ) : CyclicCenteredGAP N where
  rank := 0
  step := Fin.elim0
  radius := Fin.elim0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma zero_proper (N : ℕ) : (zero N).Proper := by
  intro x y _
  funext i
  exact Fin.elim0 i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma zero_carrier (N : ℕ) : (zero N).carrier = {0} := by
  have heval : (zero N).eval = fun _ => 0 := by
    funext x
    unfold eval
    exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
  rw [carrier, heval]
  exact Finset.image_const ⟨(fun i => Fin.elim0 i), Finset.mem_univ _⟩ 0
end CyclicCenteredGAP
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_large_proper_progression_all {N : ℕ} [NeZero N]
    (B : CyclicBohr.Set N) (hB : 0 < B.radius) (hB1 : B.radius ≤ 1)
    {w : ℝ} (hw : 0 ≤ w) (hwidth : Real.exp (-w) ≤ B.radius) :
    ∃ Q : CyclicCenteredGAP N,
      Q.rank ≤ B.rank + 1 ∧ Q.Proper ∧ Q.carrier ⊆ B.carrier ∧
      Real.exp (-(((B.rank : ℝ) + 1) * w + 10 * ((B.rank : ℝ) + 1) ^ 2)) * N ≤
        (Q.carrier.card : ℝ) := by
  by_cases hN : 1 < N
  · obtain ⟨Q, hr, hQ, hsub, hcard⟩ := exists_large_proper_progression B hB hB1 hN hwidth
    exact ⟨Q, hr.le, hQ, hsub, hcard⟩
  · have hNeq : N = 1 := by have := NeZero.pos N; omega
    subst N
    refine ⟨CyclicCenteredGAP.zero 1, by simp [OAI.Erdos3.BohrProgression.CyclicCenteredGAP.zero_carrier, OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.zero_mem, CyclicCenteredGAP.zero],
      CyclicCenteredGAP.zero_proper 1, ?_, ?_⟩
    · intro x hx
      rw [CyclicCenteredGAP.zero_carrier, Finset.mem_singleton] at hx
      subst x
      exact B.zero_mem
    · simp only [CyclicCenteredGAP.zero_carrier, Finset.card_singleton, Nat.cast_one,
        mul_one]
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ ((B.rank : ℝ) + 1) * w + 10 * ((B.rank : ℝ) + 1) ^ 2 := by positivity
      linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_proper_progression_of_quartic_bounds {N : ℕ} [NeZero N]
    (B : CyclicBohr.Set N) {C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hB : 0 < B.radius) (hB1 : B.radius ≤ 1)
    (hrank : (B.rank : ℝ) ≤ 1 + C * (p + 1) ^ 4)
    (hwidth : Real.exp (-(C * (p + 1))) ≤ B.radius) :
    ∃ Q : CyclicCenteredGAP N,
      (Q.rank : ℝ) ≤ 2 + C * (p + 1) ^ 4 ∧ Q.Proper ∧ Q.carrier ⊆ B.carrier ∧
      Real.exp (-(11 * (C + 2) ^ 2 * (p + 1) ^ 8)) * N ≤ (Q.carrier.card : ℝ) := by
  obtain ⟨Q, hr, hQ, hsub, hcard⟩ := exists_large_proper_progression_all B hB hB1
    (by positivity : 0 ≤ C * (p + 1)) hwidth
  have hrR : (Q.rank : ℝ) ≤ B.rank + 1 := by exact_mod_cast hr
  refine ⟨Q, by linarith, hQ, hsub, ?_⟩
  let u := p + 1
  let m := (B.rank : ℝ) + 1
  have hu : 1 ≤ u := by dsimp [u]; linarith
  have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ hu
  have huu4 : u ≤ u ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hu (by decide : 1 ≤ (4 : ℕ))
  have hm0 : 0 ≤ m := by dsimp [m]; positivity
  have hm : m ≤ (C + 2) * u ^ 4 := by dsimp [m]; nlinarith
  have hw : C * u ≤ (C + 2) * u ^ 4 := by nlinarith
  have hprod : m * (C * u) ≤ ((C + 2) * u ^ 4) ^ 2 := by
    simpa only [pow_two] using mul_le_mul hm hw (by positivity : 0 ≤ C * u)
      (by positivity : 0 ≤ (C + 2) * u ^ 4)
  have hsquare : m ^ 2 ≤ ((C + 2) * u ^ 4) ^ 2 :=
    pow_le_pow_left₀ hm0 hm 2
  have hcost : m * (C * u) + 10 * m ^ 2 ≤ 11 * (C + 2) ^ 2 * u ^ 8 := by
    calc
      _ ≤ 11 * ((C + 2) * u ^ 4) ^ 2 := by linarith
      _ = _ := by ring
  apply le_trans (b := Real.exp (-(m * (C * u) + 10 * m ^ 2)) * N) ?_ hcard
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Real.exp_le_exp.mpr
  linarith
end Erdos3.BohrProgression
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.BohrWidthBudget
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selector_scale_lower_bound {d D : ℝ} (hd : 0 < d) (hD : 0 ≤ D) :
    1 / (1000 * d * (D + 1)) ≤
      (100 * (2 * d) * ((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ))⁻¹ := by
  have hceil := (Nat.ceil_lt_add_one hD).le
  have hsmall : (((2 * (⌈D⌉₊ + 1) + 1 : ℕ) : ℝ)) ≤ 5 * (D + 1) := by
    push_cast
    linarith
  rw [← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 100 * (2 * d) by positivity)
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polynomial_denominator_le_exp {W p d : ℝ}
    (hW : 0 < W) (hp : 0 ≤ p) (hd : 1 ≤ d) :
    Real.exp p * W * d ^ 3 * (p + 1) ^ 4 ≤
      Real.exp ((W + 8) * (1 + p + Real.log (2 + d))) := by
  have hWexp : W ≤ Real.exp W := by linarith [Real.add_one_le_exp W]
  have hd0 : 0 ≤ d := by linarith
  have hdlog : d ^ 3 ≤ Real.exp (3 * Real.log (2 + d)) := by
    calc
      d ^ 3 ≤ (2 + d) ^ 3 := pow_le_pow_left₀ hd0 (by linarith) 3
      _ = Real.exp (3 * Real.log (2 + d)) := by
        simpa only [Nat.cast_ofNat, Real.exp_log (by positivity : 0 < 2 + d)] using
          (Real.exp_nat_mul (Real.log (2 + d)) 3).symm
  have hppow : (p + 1) ^ 4 ≤ Real.exp (4 * p) := by
    calc
      (p + 1) ^ 4 ≤ Real.exp p ^ 4 :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp p) 4
      _ = Real.exp (4 * p) := by
        simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul p 4).symm
  have hlog : 0 ≤ Real.log (2 + d) := Real.log_nonneg (by linarith)
  calc
    Real.exp p * W * d ^ 3 * (p + 1) ^ 4 ≤
        Real.exp p * Real.exp W * Real.exp (3 * Real.log (2 + d)) * Real.exp (4 * p) := by
      gcongr
    _ = Real.exp (p + W + 3 * Real.log (2 + d) + 4 * p) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp ((W + 8) * (1 + p + Real.log (2 + d))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hW.le hp, mul_nonneg hW.le hlog]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exp_neg_budget_le_reciprocal {W p d : ℝ}
    (hW : 0 < W) (hp : 0 ≤ p) (hd : 1 ≤ d) :
    Real.exp (-((W + 8) * (1 + p + Real.log (2 + d)))) ≤
      1 / (Real.exp p * W * d ^ 3 * (p + 1) ^ 4) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (polynomial_denominator_le_exp hW hp hd)
end Erdos3.BohrWidthBudget
end
section
namespace Erdos3.BohrWidthBudget
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_width_lower_bound {u d D w v a : ℝ}
    (hu : 0 < u) (hd : 1 ≤ d) (hD : 0 ≤ D) (hw : 0 < w) (hw1 : w ≤ 1)
    (hv : w / (400 * d) ≤ v) (ha : 1 / (1000 * d * (D + 1)) ≤ a) :
    u * w / (10240000000 * d ^ 3 * (D + 1)) ≤
      min ((u / (6400 * d)) * (a * v / 2)) (u / (8 * (D + 1))) / 2 := by
  have hd0 : 0 < d := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hprod : (1 / (1000 * d * (D + 1))) * (w / (400 * d)) ≤ a * v :=
    mul_le_mul ha hv (by positivity) ha0.le
  apply (le_div_iff₀ (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] : (0 : ℝ) < 2)).mpr
  apply le_min
  · calc
      u * w / (10240000000 * d ^ 3 * (D + 1)) * 2 =
          (u / (6400 * d)) * ((1 / (1000 * d * (D + 1))) * (w / (400 * d)) / 2) := by
        field_simp
        ring
      _ ≤ (u / (6400 * d)) * (a * v / 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])) (by positivity)
  · have hd3 : 1 ≤ d ^ 3 := one_le_pow₀ hd
    have hfrac : w / (5120000000 * d ^ 3) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc
      u * w / (10240000000 * d ^ 3 * (D + 1)) * 2 =
          (u / (D + 1)) * (w / (5120000000 * d ^ 3)) := by
        field_simp
        ring
      _ ≤ (u / (D + 1)) * (1 / 8) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = u / (8 * (D + 1)) := by field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_width_ge_exponential {epsilon C p d w : ℝ}
    (hepsilon : 0 < epsilon) (hC : 0 ≤ C) (hp : 0 ≤ p) (hd : 1 ≤ d) (hw : 0 ≤ w) :
    let W := 10240000000 * (C + 1) / epsilon
    w * Real.exp (-((W + 8) * (1 + p + Real.log (2 + d)))) ≤
      epsilon * Real.exp (-p) * w / (10240000000 * d ^ 3 * (C * (p + 1) ^ 4 + 1)) := by
  intro W
  have hW : 0 < W := by dsimp [W]; positivity
  have hd0 : 0 < d := by linarith
  have hbound := mul_le_mul_of_nonneg_left (exp_neg_budget_le_reciprocal hW hp hd) hw
  have hp4 : 1 ≤ (p + 1) ^ 4 := one_le_pow₀ (show 1 ≤ p + 1 by linarith)
  have hden : 10240000000 * d ^ 3 * (C * (p + 1) ^ 4 + 1) ≤
      10240000000 * d ^ 3 * ((C + 1) * (p + 1) ^ 4) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  calc
    w * Real.exp (-((W + 8) * (1 + p + Real.log (2 + d)))) ≤
        w * (1 / (Real.exp p * W * d ^ 3 * (p + 1) ^ 4)) := hbound
    _ = epsilon * Real.exp (-p) * w /
        (10240000000 * d ^ 3 * ((C + 1) * (p + 1) ^ 4)) := by
      rw [Real.exp_neg]
      dsimp [W]
      field_simp
    _ ≤ epsilon * Real.exp (-p) * w /
        (10240000000 * d ^ 3 * (C * (p + 1) ^ 4 + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
end Erdos3.BohrWidthBudget
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
end Erdos3
end
section
namespace Erdos3.VectorPolynomial
end Erdos3.VectorPolynomial
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {Ω : Type*} [Fintype Ω]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G ι : Type*} [AddCommGroup G] [Fintype G]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G ι : Type*} [AddCommGroup G]
variable [Fintype G]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
variable {H Ω : Type*} [Fintype H] [Fintype Ω]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G ι : Type*} [AddCommGroup G] [Fintype G] [Nonempty ι]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G ι : Type*} [AddCommGroup G] [Fintype G]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3.FiniteProbabilityWeights
open scoped BigOperators
end Erdos3.FiniteProbabilityWeights
end
section
namespace Erdos3.FiniteProbabilityWeights
open scoped BigOperators
end Erdos3.FiniteProbabilityWeights
end
section
namespace Erdos3.FiniteProbabilityWeights
open scoped BigOperators
end Erdos3.FiniteProbabilityWeights
end
section
namespace Erdos3.FiniteProbabilityWeights
end Erdos3.FiniteProbabilityWeights
end
section
namespace Erdos3
open MeasureTheory
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3.FiniteProbabilityWeights
open scoped BigOperators
end Erdos3.FiniteProbabilityWeights
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {H Ω : Type*} [Fintype H] [Fintype Ω]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
end OAI
end
section
namespace OAI
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H]
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H]
variable [Fintype H]
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H]
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H]
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H]
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [AddCommGroup G]
variable [Fintype G]
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
end Erdos3
end
section
namespace Erdos3
variable {G : Type*} [AddCommGroup G]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [Fintype G]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
end Erdos3
end
end OAI
end
section
namespace OAI
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H]
end Erdos3
end
end OAI
end
section
namespace OAI
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H]
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
end Erdos3
end
end OAI
end
section
namespace OAI
section
namespace Erdos3
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteIndicator (I : Finset H) (x : H) : ℂ := if x ∈ I then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def averagingKernel (B : Finset H) (x : H) : ℂ :=
  (Fintype.card H : ℂ) / B.card * finiteIndicator B x
omit [AddCommGroup H] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_indicator_norm_sq (I : Finset H) :
    (𝔼 x, ‖finiteIndicator I x‖ ^ 2) = (I.card : ℝ) / Fintype.card H := by
  have he (x : H) : ‖finiteIndicator I x‖ ^ 2 = if x ∈ I then (1 : ℝ) else 0 := by
    by_cases hx : x ∈ I <;> simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, finiteIndicator, hx]
  simp only [he, Fintype.expect_eq_sum_div_card]
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mean_averagingKernel_norm_sq {B : Finset H} (hB : B.Nonempty) :
    (𝔼 x, ‖averagingKernel B x‖ ^ 2) = (Fintype.card H : ℝ) / B.card := by
  have hn : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  simp only [averagingKernel, norm_mul, norm_div, Complex.norm_natCast, mul_pow]
  rw [← Finset.mul_expect, mean_indicator_norm_sq]
  field_simp
end Erdos3
end
section
open scoped BigOperators symmDiff
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {H K : Type*} [AddCommGroup H] [Fintype H]
    [AddCommGroup K] [Fintype K] [DecidableEq K]
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
end Erdos3
end
section
open scoped BigOperators symmDiff
namespace Erdos3
variable {N : ℕ}
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
variable {N : ℕ} [NeZero N]
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
variable {N : ℕ} [NeZero N]
end Erdos3
end
section
namespace Erdos3
variable {N : ℕ} [NeZero N]
end Erdos3
end
section
namespace Erdos3
variable {N : ℕ} [NeZero N]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (N : I → ℕ) [∀ i, NeZero (N i)]
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (N : I → ℕ) [∀ i, NeZero (N i)]
end Erdos3
end
section
open scoped BigOperators
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
end Erdos3
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Finset Real
open scoped BigOperators ComplexConjugate
namespace Erdos3.RelativeChangSanders
variable {G : Type*} [Fintype G] [AddCommGroup G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def AddDissociatedMod (S Delta : Finset (AddChar G ℂ)) : Prop :=
  ∀ t u : Finset (AddChar G ℂ), t ⊆ Delta → u ⊆ Delta →
    Disjoint t u → (t ∪ u).Nonempty →
      (∑ psi ∈ t, psi) - ∑ psi ∈ u, psi ∉ S
omit [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem addDissociatedMod_empty (S : Finset (AddChar G ℂ)) :
    AddDissociatedMod S ∅ := by
  intro t u ht hu htu hne
  simp only [Finset.subset_empty] at ht hu
  subst t
  subst u
  simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] at hne
omit [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem AddDissociatedMod.mono {S : Finset (AddChar G ℂ)}
    {Delta Gamma : Finset (AddChar G ℂ)}
    (h : AddDissociatedMod S Delta) (hsub : Gamma ⊆ Delta) :
    AddDissociatedMod S Gamma := by
  intro t u ht hu
  exact h t u (ht.trans hsub) (hu.trans hsub)
omit [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_maximal_addDissociatedMod [Finite G]
    (S T : Finset (AddChar G ℂ))
    (hzero : 0 ∈ S)
    (hS : ∀ s, s ∈ S → -s ∈ S) :
    ∃ Delta : Finset (AddChar G ℂ),
      Delta ⊆ T ∧ AddDissociatedMod S Delta ∧
        ∀ psi ∈ T, ∃ z ∈ Delta.addSpan, ∃ s ∈ S, psi = z + s := by
  let := Fintype.ofFinite G
  classical
  let candidates := T.powerset.filter (AddDissociatedMod S)
  have hcandidates : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, candidates, addDissociatedMod_empty]
  obtain ⟨Delta, hDelta_mem, hDelta_max⟩ := candidates.exists_maximal hcandidates
  have hDelta := Finset.mem_filter.mp hDelta_mem
  refine ⟨Delta, Finset.mem_powerset.mp hDelta.1, hDelta.2, ?_⟩
  intro psi hpsiT
  by_cases hpsiDelta : psi ∈ Delta
  · exact ⟨psi, Finset.subset_addSpan hpsiDelta, 0, hzero, by simp⟩
  · have hinsert_subset : insert psi Delta ⊆ T :=
      Finset.insert_subset hpsiT (Finset.mem_powerset.mp hDelta.1)
    have hnot : ¬ AddDissociatedMod S (insert psi Delta) := by
      intro hins
      have hinsert_mem : insert psi Delta ∈ candidates := by
        simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, candidates, hinsert_subset, hins]
      have hsub := hDelta_max hinsert_mem (Finset.subset_insert psi Delta)
      exact hpsiDelta (hsub (Finset.mem_insert_self psi Delta))
    rw [AddDissociatedMod] at hnot
    push Not at hnot
    obtain ⟨t, u, ht, hu, htu, hne, hsumS⟩ := hnot
    have hpsi_tu : psi ∈ t ∪ u := by
      by_contra hpsi
      have htDelta : t ⊆ Delta := by
        intro a ha
        have ha' := ht ha
        rw [Finset.mem_insert] at ha'
        exact ha'.resolve_left (fun h ↦ hpsi (h ▸ Finset.mem_union_left u ha))
      have huDelta : u ⊆ Delta := by
        intro a ha
        have ha' := hu ha
        rw [Finset.mem_insert] at ha'
        exact ha'.resolve_left (fun h ↦ hpsi (h ▸ Finset.mem_union_right t ha))
      exact hDelta.2 t u htDelta huDelta htu hne hsumS
    rw [Finset.mem_union] at hpsi_tu
    rcases hpsi_tu with hpsi_t | hpsi_u
    · have hpsi_not_u : psi ∉ u := fun h ↦ Finset.disjoint_left.mp htu hpsi_t h
      have htErase : t.erase psi ⊆ Delta := by
        intro a ha
        have ha' := ht (Finset.mem_of_mem_erase ha)
        rw [Finset.mem_insert] at ha'
        exact ha'.resolve_left (Finset.ne_of_mem_erase ha)
      have huDelta : u ⊆ Delta := by
        intro a ha
        have ha' := hu ha
        rw [Finset.mem_insert] at ha'
        exact ha'.resolve_left (fun h ↦ hpsi_not_u (h ▸ ha))
      let z := (∑ a ∈ u, a) - ∑ a ∈ t.erase psi, a
      have hz : z ∈ Delta.addSpan := by
        exact Finset.sum_sub_sum_mem_addSpan huDelta htErase
      refine ⟨z, hz, (∑ a ∈ t, a) - ∑ a ∈ u, a, hsumS, ?_⟩
      dsimp [z]
      rw [← Finset.sum_erase_add _ _ hpsi_t]
      abel
    · have hpsi_not_t : psi ∉ t := fun h ↦ Finset.disjoint_left.mp htu h hpsi_u
      have huErase : u.erase psi ⊆ Delta := by
        intro a ha
        have ha' := hu (Finset.mem_of_mem_erase ha)
        rw [Finset.mem_insert] at ha'
        exact ha'.resolve_left (Finset.ne_of_mem_erase ha)
      have htDelta : t ⊆ Delta := by
        intro a ha
        have ha' := ht ha
        rw [Finset.mem_insert] at ha'
        exact ha'.resolve_left (fun h ↦ hpsi_not_t (h ▸ ha))
      let z := (∑ a ∈ t, a) - ∑ a ∈ u.erase psi, a
      have hz : z ∈ Delta.addSpan := by
        exact Finset.sum_sub_sum_mem_addSpan htDelta huErase
      let s := -((∑ a ∈ t, a) - ∑ a ∈ u, a)
      have hs : s ∈ S := hS _ hsumS
      refine ⟨z, hz, s, hs, ?_⟩
      dsimp [z, s]
      rw [← Finset.sum_erase_add _ _ hpsi_u]
      abel
omit [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_maximal_addDissociatedMod_card_le [Finite G]
    (S T : Finset (AddChar G ℂ)) (hzero : 0 ∈ S)
    (hS : ∀ s, s ∈ S → -s ∈ S) (D : ℝ) (k : ℕ)
    (hDk : D < k)
    (hdim : ∀ Gamma : Finset (AddChar G ℂ), Gamma ⊆ T →
      AddDissociatedMod S Gamma → Gamma.card ≤ k →
        (Gamma.card : ℝ) ≤ D) :
    ∃ Delta : Finset (AddChar G ℂ),
      Delta ⊆ T ∧ AddDissociatedMod S Delta ∧
        (Delta.card : ℝ) ≤ D ∧
        ∀ psi ∈ T, ∃ z ∈ Delta.addSpan, ∃ s ∈ S, psi = z + s := by
  let := Fintype.ofFinite G
  obtain ⟨Delta, hDeltaT, hDelta, hcover⟩ :=
    exists_maximal_addDissociatedMod S T hzero hS
  have hcard : Delta.card ≤ k := by
    by_contra hnot
    have hkDelta : k ≤ Delta.card := Nat.le_of_lt (Nat.lt_of_not_ge hnot)
    obtain ⟨Gamma, hGammaDelta, hGammaCard⟩ :=
      Finset.exists_subset_card_eq hkDelta
    have hGammaReal : (Gamma.card : ℝ) ≤ D :=
      hdim Gamma (hGammaDelta.trans hDeltaT) (hDelta.mono hGammaDelta)
        (by omega)
    have hkD : (k : ℝ) ≤ D := by simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, hGammaCard] using hGammaReal
    exact (not_le_of_gt hDk) hkD
  exact ⟨Delta, hDeltaT, hDelta, hdim Delta hDeltaT hDelta hcard, hcover⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def signedFrequency (t u : Finset (AddChar G ℂ)) : AddChar G ℂ :=
  (∑ psi ∈ u, psi) - ∑ psi ∈ t \ u, psi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def signedCoefficient (v : AddChar G ℂ → ℂ)
    (t u : Finset (AddChar G ℂ)) : ℂ :=
  ((∏ psi ∈ u, v psi) * ∏ psi ∈ t \ u, conj (v psi)) /
    (2 : ℂ) ^ t.card
omit [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rieszProduct_eq_signedExpansion [Finite G]
    (Delta : Finset (AddChar G ℂ)) (v : AddChar G ℂ → ℂ) (x : G) :
    ∏ psi ∈ Delta, ((1 + (v psi * psi x).re : ℝ) : ℂ) =
      ∑ t ∈ Delta.powerset, ∑ u ∈ t.powerset,
        signedCoefficient v t u * signedFrequency t u x := by
  let := Fintype.ofFinite G
  calc
    ∏ psi ∈ Delta, ((1 + (v psi * psi x).re : ℝ) : ℂ) =
        ∏ psi ∈ Delta,
          (((v psi * psi x) + conj (v psi * psi x)) / 2 + 1) := by
      apply Finset.prod_congr rfl
      intro psi hpsi
      rw [add_comm, ← Complex.re_eq_add_conj]
      push_cast
      rfl
    _ = ∑ t ∈ Delta.powerset,
        ∏ psi ∈ t, ((v psi * psi x) + conj (v psi * psi x)) / 2 := by
      rw [Finset.prod_add]
      simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
    _ = ∑ t ∈ Delta.powerset, ∑ u ∈ t.powerset,
        signedCoefficient v t u * signedFrequency t u x := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.prod_div_distrib]
      rw [Finset.prod_add]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro u hu
      rw [signedCoefficient, signedFrequency]
      simp only [AddChar.sum_apply, AddChar.sub_apply,
        AddChar.map_neg_eq_conj]
      simp only [Finset.prod_const]
      simp_rw [map_mul, Finset.prod_mul_distrib]
      rw [map_prod]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma weightedRiesz_eq_signedExpansion
    (w : G → ℝ) (Delta : Finset (AddChar G ℂ))
    (v : AddChar G ℂ → ℂ) :
    ((∑ x : G, w x *
        ∏ psi ∈ Delta, (1 + (v psi * psi x).re)) : ℂ) =
      ∑ t ∈ Delta.powerset, ∑ u ∈ t.powerset,
        signedCoefficient v t u *
          Erdos3.massCoeff w (signedFrequency t u) := by
  simp_rw [Complex.ofReal_prod]
  simp_rw [rieszProduct_eq_signedExpansion]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Erdos3.massCoeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring
omit [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma signedFrequency_not_mem
    {S Delta t u : Finset (AddChar G ℂ)}
    (hDelta : AddDissociatedMod S Delta)
    (ht : t ⊆ Delta) (ht0 : t.Nonempty) (hu : u ⊆ t) :
    signedFrequency t u ∉ S := by
  apply hDelta u (t \ u)
  · exact hu.trans ht
  · exact Finset.sdiff_subset.trans ht
  · rw [Finset.disjoint_left]
    intro psi hpsiu hpsitu
    exact (Finset.mem_sdiff.mp hpsitu).2 hpsiu
  · simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, Finset.union_sdiff_of_subset hu] using ht0
omit [Fintype G] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma norm_signedCoefficient_le
    {v : AddChar G ℂ → ℂ} {t u : Finset (AddChar G ℂ)}
    (hu : u ⊆ t) (hv : ∀ psi ∈ t, ‖v psi‖ ≤ 1) :
    ‖signedCoefficient v t u‖ ≤ ((2 : ℝ) ^ t.card)⁻¹ := by
  have hvu : ‖∏ psi ∈ u, v psi‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun psi hpsi ↦ norm_nonneg _)
      (fun psi hpsi ↦ hv psi (hu hpsi))
  have hvtu : ‖∏ psi ∈ t \ u, conj (v psi)‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun psi hpsi ↦ norm_nonneg _)
      (fun psi hpsi ↦ by
        rw [RCLike.norm_conj]
        exact hv psi (Finset.sdiff_subset hpsi))
  have hnum :
      ‖(∏ psi ∈ u, v psi) * ∏ psi ∈ t \ u, conj (v psi)‖ ≤ 1 := by
    rw [norm_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul hvu hvtu (norm_nonneg _) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
      _ = 1 := by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  rw [signedCoefficient, norm_div]
  calc
    _ ≤ 1 / ‖(2 : ℂ) ^ t.card‖ :=
      div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ = ((2 : ℝ) ^ t.card)⁻¹ := by
      rw [norm_pow]
      norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem AddDissociatedMod.weighted_riesz_randomisation_le
    {S Delta : Finset (AddChar G ℂ)} {w : G → ℝ} {q : ℝ}
    (hDelta : AddDissociatedMod S Delta)
    (_hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x : G, w x = 1)
    (hq0 : 0 ≤ q)
    (hq : ∀ psi, psi ∉ S → ‖Erdos3.massCoeff w psi‖ ≤ q)
    (v : AddChar G ℂ → ℂ) (hv : ∀ psi ∈ Delta, ‖v psi‖ ≤ 1) :
    ∑ x : G, w x * ∏ psi ∈ Delta, (1 + (v psi * psi x).re) ≤
      1 + q * (2 : ℝ) ^ Delta.card := by
  classical
  let F : Finset (AddChar G ℂ) → ℂ := fun t ↦
    ∑ u ∈ t.powerset, signedCoefficient v t u *
      Erdos3.massCoeff w (signedFrequency t u)
  let E : ℂ := ∑ t ∈ Delta.powerset.erase ∅, F t
  have hempty : (∅ : Finset (AddChar G ℂ)) ∈ Delta.powerset := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
  have hw1c : ∑ x : G, (w x : ℂ) = 1 := by exact_mod_cast hw1
  have hFempty : F ∅ = 1 := by
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, F, signedCoefficient, signedFrequency, Erdos3.massCoeff, hw1c]
  have hexp :
      ((∑ x : G, w x *
          ∏ psi ∈ Delta, (1 + (v psi * psi x).re)) : ℂ) = 1 + E := by
    rw [weightedRiesz_eq_signedExpansion]
    rw [← Finset.sum_erase_add _ _ hempty]
    simp only [hFempty, E, F]
    ring
  have hinner (t : Finset (AddChar G ℂ))
      (ht : t ∈ Delta.powerset.erase ∅) : ‖F t‖ ≤ q := by
    have htDelta : t ⊆ Delta := Finset.mem_powerset.mp (Finset.mem_of_mem_erase ht)
    have ht0 : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase ht)
    calc
      ‖F t‖ ≤ ∑ u ∈ t.powerset,
          ‖signedCoefficient v t u *
            Erdos3.massCoeff w (signedFrequency t u)‖ := by
        exact norm_sum_le _ _
      _ ≤ ∑ _u ∈ t.powerset, ((2 : ℝ) ^ t.card)⁻¹ * q := by
        apply Finset.sum_le_sum
        intro u hu
        rw [norm_mul]
        apply mul_le_mul
        · exact norm_signedCoefficient_le (Finset.mem_powerset.mp hu)
            (fun psi hpsi ↦ hv psi (htDelta hpsi))
        · exact hq _ (signedFrequency_not_mem hDelta htDelta ht0
            (Finset.mem_powerset.mp hu))
        · exact norm_nonneg _
        · exact inv_nonneg.mpr (pow_nonneg (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) _)
      _ = q := by
        rw [Finset.sum_const, Finset.card_powerset]
        simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, nsmul_eq_mul]
  have hEnorm : ‖E‖ ≤ q * (2 : ℝ) ^ Delta.card := by
    calc
      ‖E‖ ≤ ∑ t ∈ Delta.powerset.erase ∅, ‖F t‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ Delta.powerset.erase ∅, q := by
        exact Finset.sum_le_sum fun t ht ↦ hinner t ht
      _ ≤ ∑ _t ∈ Delta.powerset, q := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ ↦ hq0)
      _ = q * (2 : ℝ) ^ Delta.card := by
        simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, Finset.card_powerset]
        ring
  let R : ℝ :=
    ∑ x : G, w x * ∏ psi ∈ Delta, (1 + (v psi * psi x).re)
  have hexpR : (R : ℂ) = 1 + E := by
    calc
      (R : ℂ) = ∑ x : G, (w x : ℂ) *
          (↑(∏ psi ∈ Delta, (1 + (v psi * psi x).re)) : ℂ) := by
        dsimp [R]
        push_cast
        rfl
      _ = 1 + E := hexp
  have hre : R = 1 + E.re := by
    have := congrArg Complex.re hexpR
    simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies] using this
  change R ≤ 1 + q * (2 : ℝ) ^ Delta.card
  calc
    R = 1 + E.re := hre
    _ ≤ 1 + ‖E‖ := add_le_add (le_refl 1) (Complex.re_le_norm E)
    _ ≤ 1 + q * (2 : ℝ) ^ Delta.card := add_le_add (le_refl 1) hEnorm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem AddDissociatedMod.isWeightedDissociated
    {S Delta : Finset (AddChar G ℂ)} {w : G → ℝ} {q : ℝ} {k : ℕ}
    (hDelta : AddDissociatedMod S Delta)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x : G, w x = 1)
    (hq0 : 0 ≤ q)
    (hq : ∀ psi, psi ∉ S → ‖Erdos3.massCoeff w psi‖ ≤ q)
    (hcard : Delta.card ≤ k) (hqk : q * (2 : ℝ) ^ k ≤ 1) :
    IsWeightedDissociated w 1 Delta := by
  intro v hv
  have hpowNat : 2 ^ Delta.card ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) hcard
  have hpow : (2 : ℝ) ^ Delta.card ≤ (2 : ℝ) ^ k := by
    exact_mod_cast hpowNat
  have htail : q * (2 : ℝ) ^ Delta.card ≤ 1 :=
    (mul_le_mul_of_nonneg_left hpow hq0).trans hqk
  calc
    ∑ x : G, w x * ∏ psi ∈ Delta, (1 + (v psi * psi x).re) ≤
        1 + q * (2 : ℝ) ^ Delta.card :=
      hDelta.weighted_riesz_randomisation_le hw0 hw1 hq0 hq v hv
    _ ≤ 2 := by linarith
    _ ≤ exp 1 := Real.exp_one_gt_two.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem AddDissociatedMod.isWeightedDissociated_of_le_quarter_pow
    {S Delta : Finset (AddChar G ℂ)} {w : G → ℝ} {q : ℝ} {k : ℕ}
    (hDelta : AddDissociatedMod S Delta)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x : G, w x = 1)
    (hq0 : 0 ≤ q)
    (hq : ∀ psi, psi ∉ S → ‖Erdos3.massCoeff w psi‖ ≤ q)
    (hcard : Delta.card ≤ k) (hq_quarter : q ≤ (1 / 4 : ℝ) ^ k) :
    IsWeightedDissociated w 1 Delta := by
  apply hDelta.isWeightedDissociated hw0 hw1 hq0 hq hcard
  calc
    q * (2 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ k * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hq_quarter (pow_nonneg (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) _)
    _ = (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; congr 1; norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
    _ ≤ 1 := pow_le_one₀ (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]) (by norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem zero_mem_chang_largeSpectrum_half (A : Finset G) :
    (0 : AddChar G ℂ) ∈ Erdos3.Chang.largeSpectrum A (1 / 2 : ℝ) := by
  rw [Erdos3.Chang.mem_largeSpectrum]
  simp [OAI.Erdos3.Chang.mem_largeSpectrum, OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, Erdos3.Chang.spectrumSum]
  have hcard : (0 : ℝ) ≤ A.card := by exact_mod_cast Nat.zero_le A.card
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem neg_mem_chang_largeSpectrum {A : Finset G} {eta : ℝ}
    {psi : AddChar G ℂ}
    (hpsi : psi ∈ Erdos3.Chang.largeSpectrum A eta) :
    -psi ∈ Erdos3.Chang.largeSpectrum A eta := by
  rw [Erdos3.Chang.mem_largeSpectrum] at hpsi ⊢
  have hsum : Erdos3.Chang.spectrumSum A (-psi) =
      conj (Erdos3.Chang.spectrumSum A psi) := by
    unfold Erdos3.Chang.spectrumSum
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [AddChar.neg_apply, AddChar.map_neg_eq_conj]
  rw [hsum, RCLike.norm_conj]
  exact hpsi
end Erdos3.RelativeChangSanders
end
end
section
open Finset Real
open scoped BigOperators NNReal
namespace Erdos3.RelativeChangSanders
noncomputable section
variable {N : ℕ} [NeZero N]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def localChangDimension (B : CyclicBohr.Set N) (X : Finset (ZMod N)) (eta : ℝ) : ℝ :=
  2 * (1 + log (2 * (B.carrier.card : ℝ) / X.card)) / eta ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def localChangCap (B : CyclicBohr.Set N) (X : Finset (ZMod N)) (eta : ℝ) : ℕ :=
  ⌈localChangDimension B X eta⌉₊ + 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def localChangBaseScale (B : CyclicBohr.Set N) (X : Finset (ZMod N))
    (eta : ℝ) : NNReal :=
  (100 * ((2 * max B.rank 1 : ℕ) : NNReal) *
    (((2 * localChangCap B X eta + 1 : ℕ) : NNReal)))⁻¹
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_relativeLargeSpectrum_cover
    (B : CyclicBohr.Set N) (hBpos : 0 < B.radius) (hBreg : B.IsRankRegular)
    (X : Finset (ZMod N)) (hX : X.Nonempty) (hXB : X ⊆ B.carrier)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ rho : NNReal, ∃ C : CyclicBohr.Set N,
      ∃ Delta : Finset (AddChar (ZMod N) ℂ),
        1 / 2 ≤ rho ∧ rho ≤ 1 ∧
        C = B.ndilate (rho * localChangBaseScale B X eta) ∧
        C.IsRankRegular ∧
        (Delta.card : ℝ) ≤ localChangDimension B X eta ∧
        Delta ⊆ Chang.largeSpectrum X eta ∧
        ∀ psi ∈ Chang.largeSpectrum X eta,
          ∃ z ∈ Delta.addSpan,
            ∃ s ∈ Chang.largeSpectrum C.carrier (1 / 2), psi = z + s := by
  classical
  let D : ℝ := localChangDimension B X eta
  let k : ℕ := localChangCap B X eta
  let d : ℕ := 2 * max B.rank 1
  let a : NNReal := localChangBaseScale B X eta
  have haPos : 0 < a := by
    dsimp [a, localChangBaseScale]
    positivity
  have haposR : (0 : ℝ) < a := by exact_mod_cast haPos
  have hbasePos : 0 < (B.ndilate a).radius := by
    rw [CyclicBohr.Set.radius_ndilate]
    exact mul_pos haposR hBpos
  obtain ⟨rho, hrhoHalf, hrhoOne, hregular⟩ :=
    CyclicBohr.Set.exists_rankRegular_ndilate (B.ndilate a) hbasePos
  let tau : NNReal := rho * a
  let C : CyclicBohr.Set N := B.ndilate tau
  have hCreg : C.IsRankRegular := by
    simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, C, tau] using hregular
  have hd : 0 < d := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, d]
  have hk : 0 < k := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, k, localChangCap]
  have ha : a =
      (100 * (d : NNReal) * (((2 * k + 1 : ℕ) : NNReal)))⁻¹ := by
    simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, a, localChangBaseScale, d, k]
  have hsmall : (((2 * k : ℕ) : NNReal) * tau) ≤
      1 / (100 * (d : NNReal)) := by
    have hkden : (0 : NNReal) < (((2 * k + 1 : ℕ) : NNReal)) := by positivity
    have hdb : (0 : NNReal) < 100 * (d : NNReal) := by positivity
    calc
      (((2 * k : ℕ) : NNReal) * tau) =
          ((2 * k : ℕ) : NNReal) * (rho * a) := rfl
      _ ≤ ((2 * k : ℕ) : NNReal) * (1 * a) := by gcongr
      _ = (((2 * k : ℕ) : NNReal) /
          (((2 * k + 1 : ℕ) : NNReal))) /
            (100 * (d : NNReal)) := by rw [ha]; field_simp
      _ ≤ 1 / (100 * (d : NNReal)) := by
        gcongr
        exact (div_le_one hkden).2 (by
          exact_mod_cast Nat.le_add_right (2 * k) 1)
  let T : Finset (AddChar (ZMod N) ℂ) := Chang.largeSpectrum X eta
  let S : Finset (AddChar (ZMod N) ℂ) :=
    Chang.largeSpectrum C.carrier (1 / 2)
  let w : (ZMod N) → ℝ := Erdos3.bohrSmoothingMeasure B tau (2 * k)
  let outer : Finset (ZMod N) :=
    (B.ndilate (1 + (((2 * k : ℕ) : NNReal) * tau))).carrier
  let c : ℝ := (outer.card : ℝ)⁻¹
  let R : ℝ := 2 * (B.carrier.card : ℝ) / X.card
  have hw0 : ∀ x, 0 ≤ w x := by
    intro x
    exact Erdos3.bohrSmoothingMeasure_nonneg B tau (2 * k) x
  have hw1 : ∑ x : (ZMod N), w x = 1 := by
    exact Erdos3.sum_bohrSmoothingMeasure B tau (2 * k)
  have hwconst : ∀ x ∈ B.carrier, w x = c := by
    intro x hx
    simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, w, c, outer] using
      (Erdos3.bohrSmoothingMeasure_apply_of_mem B tau (2 * k) hx)
  have hOuterCard : outer.card ≤ 2 * B.carrier.card := by
    simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, outer, d] using
      (Erdos3.card_dilate_one_add_le_two_mul hBreg (2 * k) hsmall)
  have hOuterPos : 0 < outer.card := by
    exact outer.card_pos.mpr (by
      simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, outer] using
        (B.ndilate (1 + (((2 * k : ℕ) : NNReal) * tau))).carrier_nonempty)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hR : (c * X.card)⁻¹ ≤ R := by
    have hOr : (0 : ℝ) < outer.card := by exact_mod_cast hOuterPos
    have hXr : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
    have hOr' : (outer.card : ℝ) ≤ 2 * B.carrier.card := by
      exact_mod_cast hOuterCard
    calc
      (c * (X.card : ℝ))⁻¹ = (outer.card : ℝ) / X.card := by
        dsimp [c]
        field_simp
      _ ≤ (2 * B.carrier.card : ℝ) / X.card :=
        (div_le_div_iff_of_pos_right hXr).2 hOr'
      _ = R := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, R]
  have hzero : (0 : AddChar (ZMod N) ℂ) ∈ S := by
    exact zero_mem_chang_largeSpectrum_half C.carrier
  have hneg : ∀ s ∈ S, -s ∈ S := by
    intro s hs
    exact neg_mem_chang_largeSpectrum hs
  have hDk : D < (k : ℝ) := by
    calc
      D ≤ (⌈D⌉₊ : ℝ) := Nat.le_ceil D
      _ < ((⌈D⌉₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_self ⌈D⌉₊
      _ = (k : ℝ) := by simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, k, localChangCap, D]
  have hdim : ∀ Gamma, Gamma ⊆ T → AddDissociatedMod S Gamma →
      Gamma.card ≤ k → (Gamma.card : ℝ) ≤ D := by
    intro Gamma hGammaT hGammaMod hGammaCard
    have hq : ∀ psi, psi ∉ S →
        ‖Erdos3.massCoeff w psi‖ ≤ (1 / 2 : ℝ) ^ (2 * k) := by
      intro psi hpsi
      calc
        ‖Erdos3.massCoeff w psi‖ ≤
            ‖Erdos3.massCoeff
              (realUniformMass (B.ndilate tau).carrier) psi‖ ^ (2 * k) := by
          exact Erdos3.norm_massCoeff_bohrSmoothingMeasure_le
            B tau (2 * k) psi
        _ ≤ (1 / 2 : ℝ) ^ (2 * k) := by
          gcongr
          exact (Erdos3.norm_massCoeff_realUniformMass_lt_half_of_not_mem_largeSpectrum
            (B.ndilate tau).carrier (B.ndilate tau).carrier_nonempty psi
              (by simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, S, C] using hpsi)).le
    have hweighted : IsWeightedDissociated w 1 Gamma := by
      apply hGammaMod.isWeightedDissociated_of_le_quarter_pow
        hw0 hw1 (by positivity) hq hGammaCard
      rw [pow_mul]
      norm_num [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies]
    have hcard := card_weightedDissociated_realFinsetIndicator_le
      B.carrier X hXB hX w c R eta hw0 hwconst hc hR heta Gamma
        hweighted (by simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, T] using hGammaT)
    simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, D, localChangDimension, R] using hcard
  obtain ⟨Delta, hDeltaT, _, hDeltaCard, hcover⟩ :=
    exists_maximal_addDissociatedMod_card_le S T hzero hneg D k hDk hdim
  refine ⟨rho, C, Delta, hrhoHalf, hrhoOne, ?_, hCreg, ?_, ?_, ?_⟩
  · simp [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, C, tau, a]
  · simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, D] using hDeltaCard
  · simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, T] using hDeltaT
  · simpa [OAI.Erdos3.CyclicBohr.Set.dilate_one, OAI.Erdos3.CyclicBohr.Set.frequencies_dilate, OAI.Erdos3.CyclicBohr.Set.frequencies_meet, OAI.Erdos3.CyclicBohr.Set.frequencies_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.ndilate_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_dilate, OAI.Erdos3.CyclicBohr.Set.radius_meet, OAI.Erdos3.CyclicBohr.Set.radius_ndilate, OAI.Erdos3.CyclicBohr.Set.radius_ofFrequencies, OAI.Erdos3.CyclicBohr.Set.radius_whole, OAI.Erdos3.CyclicBohr.Set.rank_dilate, OAI.Erdos3.CyclicBohr.Set.rank_ndilate, OAI.Erdos3.CyclicBohr.Set.rank_ofFrequencies, T, S] using hcover
end
end Erdos3.RelativeChangSanders
end
end OAI
end


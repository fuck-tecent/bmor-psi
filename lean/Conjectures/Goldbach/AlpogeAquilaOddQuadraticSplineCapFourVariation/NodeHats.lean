import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NodeDigits
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GridMajors
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SplineOuter

namespace AquilaSpline
namespace NodeCert

def hatWeights : Array ℕ := #[
  0, 1524384639497, 575932335160, 373638456217, 277818772804, 221393082772,
  184110127667, 157611846970, 137799159655, 122420599904, 110135160549, 100093744468,
  91732316075, 84661427372, 78603465373, 73355169526, 68764286509, 64714506023,
  61115440209, 57895779860, 54998510940, 52377502110, 49995025556, 47819926224,
  45826249817, 43992200779, 42299341219, 40731968176, 39276624546, 37921711363,
  36657177730, 35474270847, 17361675910
]

def hatWeight (j : ℕ) := hatWeights[j]?.getD 0

def hatTick (V : ℕ → ℕ) := ceilDiv (∑ j ∈ Finset.range 33, hatWeight j*V j) normUnit

theorem hatWeights_checked : ∀ j : Fin 33,
    Mesh.hatSumQ 31 (fun i ↦ if i=j.val then 1 else 0) ≤ (hatWeight j.val:ℚ)/rowUnit := by decide +kernel

noncomputable section

theorem hatWeight_le {j : ℕ} (hj : j < 33) :
    Mesh.hatSum 31 (fun i ↦ if i=j then (1:ℝ) else 0) ≤ (hatWeight j:ℝ)/rowUnit := by
  have h := hatWeights_checked ⟨j,hj⟩
  change Mesh.hatSumQ 31 (fun i ↦ if i=j then 1 else 0) ≤ (hatWeight j:ℚ)/rowUnit at h
  have hc := Rat.cast_le (K := ℝ) |>.mpr h
  rw [Mesh.hatSumQ_cast] at hc
  push_cast at hc
  convert hc using 1
  congr 1
  funext i
  by_cases h : i=j <;> simp [h]

theorem hatSum_finset {ι : Type*} (I : Finset ι) (F : ι → ℕ → ℝ) :
    Mesh.hatSum 31 (fun i ↦ ∑ j ∈ I, F j i) = ∑ j ∈ I, Mesh.hatSum 31 (F j) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Mesh.hatSum]
  | @insert j I hj ih => simp only [Finset.sum_insert hj,Mesh.hatSum_add,ih]

theorem hatSum_basis (V : ℕ → ℝ) : Mesh.hatSum 31 V = ∑ j ∈ Finset.range 33,
    Mesh.hatSum 31 (fun i ↦ if i=j then (1:ℝ) else 0)*V j := by
  let F := fun j i : ℕ ↦ V j*(if i=j then 1 else 0)
  have he (i : ℕ) (hi : i ≤ 31+1) : (∑ j ∈ Finset.range 33, F j i) = V i := by
    have h := Finset.mem_range.mpr (show i<33 by omega)
    rw [Finset.sum_eq_single_of_mem i h]
    · simp [F]
    · intro j _ hj
      simp [F,Ne.symm hj]
  have H := Mesh.hatSum_mono 31 (A := V) (B := fun i ↦ ∑ j ∈ Finset.range 33,F j i) (fun i hi ↦ (he i hi).ge)
  have G := Mesh.hatSum_mono 31 (A := fun i ↦ ∑ j ∈ Finset.range 33,F j i) (B := V) (fun i hi ↦ (he i hi).le)
  rw [le_antisymm H G,hatSum_finset]
  apply Finset.sum_congr rfl
  intro j _
  rw [show F j=(fun i ↦ V j*(if i=j then (1:ℝ) else 0)) from rfl,Mesh.hatSum_mul,mul_comm]

theorem hatTick_bound {f : ℕ → ℝ} (V : ℕ → ℕ) (h : ∀ j < 33, f j ≤ tickValue (V j)) :
    Mesh.hatSum 31 f ≤ rowValue (hatTick V) := by
  apply (Mesh.hatSum_mono 31 (fun j hj ↦ h j (by omega))).trans
  rw [hatSum_basis]
  calc
    _ ≤ ∑ j ∈ Finset.range 33, (hatWeight j:ℝ)/rowUnit*tickValue (V j) :=
      Finset.sum_le_sum (fun j hj ↦ mul_le_mul_of_nonneg_right (hatWeight_le (Finset.mem_range.mp hj)) (tickValue_nonneg _))
    _ = ((∑ j ∈ Finset.range 33, hatWeight j*V j : ℕ):ℝ)/normUnit/rowUnit := by
      push_cast
      rw [Finset.sum_div,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      unfold tickValue
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilValue _ normUnit_pos) (by exact_mod_cast rowUnit_pos.le)

end
end NodeCert
end AquilaSpline

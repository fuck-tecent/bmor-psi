import Conjectures.Goldbach.Ogp12SmallPrimes.Averages
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIIEnergy

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset Filter Matrix
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open scoped Classical
noncomputable section

def Form.matrix (F : Form) : Matrix (Fin 2) (Fin 2) ℤ := !![F.first, F.cross; F.cross, F.last]

def Form.system (F : Form) : FormQuad := (F.matrix, F.matrix, 1, F.matrix)

variable {b T : ℕ} {X θ : ℝ} {F : Form} {w : Point}

lemma Form.Reduced.isReduced (hf : F.Reduced b) : IsReduced 1 b F.matrix := by
  refine ⟨?_, ?_, hf.2.1, hf.2.2.2, ?_⟩
  · ext row col; fin_cases row <;> fin_cases col <;> rfl
  · simpa [matrix, det, Matrix.det_fin_two, sq] using hf.1
  · simpa [matrix, abs_mul] using hf.2.2.1

lemma Form.Reduced.compatible (hf : F.Reduced b) :
    IsFormQuadruple 1 b F.system.1 F.system.2.1 F.system.2.2.1 F.system.2.2.2 := by
  exact ⟨hf.isReduced.sym, hf.isReduced.sym, hf.isReduced.det,
    Matrix.det_one, by simp [system], by simp [system]⟩

lemma Form.quad_eq (hf : F.Reduced b) (z : Point) : quadForm F.matrix (vec2 z) = F.quad z := by
  rw [quadForm_expand _ hf.isReduced.sym]
  simp [vec2, matrix, quad, pair]
  ring

lemma Form.rad_eq (hf : F.Reduced b) (z : Point) : radForm F.matrix z = F.size z := by
  rw [radForm, quad_eq hf, size]

lemma Form.turn_eq (F : Form) (z : Point) : turnQ F.matrix z = F.orthogonal z := by
  ext <;> simp [turnQ, vecToPair, JMat, matrix, vec2, mulVec, dotProduct,
    Matrix.mul_apply, Fin.sum_univ_two, orthogonal]

lemma Form.Reduced.isPrimitive (hf : F.Reduced b) (hu : usable b X θ (F.size w)) :
    IsPrimitiveForm F.matrix := by
  let g := Nat.gcd F.first.natAbs (Nat.gcd (2 * F.cross.natAbs) F.last.natAbs)
  have hg₁ : g ∣ F.first.natAbs := Nat.gcd_dvd_left _ _
  have hg₂ : g ∣ 2 * F.cross.natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hg₃ : g ∣ F.last.natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hmid : (g : ℤ) ∣ 2 * F.cross := Int.natCast_dvd.mpr (by rw [Int.natAbs_mul]; exact hg₂)
  have h₁ : (g : ℤ) ∣ F.first := Int.natCast_dvd.mpr hg₁
  have h₃ : (g : ℤ) ∣ F.last := Int.natCast_dvd.mpr hg₃
  have hsize : g ∣ F.size w := by
    have hh := dvd_quad_of_dvd_coeffs hf.isReduced.sym h₁ hmid h₃ (vec2 w)
    rw [Form.quad_eq hf, ← hf.cast_size] at hh
    exact_mod_cast hh
  have hodd : Odd g := hu.1.of_dvd_nat hsize
  have htwo : g.Coprime 2 := Nat.coprime_comm.mp (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by have := Nat.odd_iff.mp hodd; omega))
  have hcross : (g : ℤ) ∣ F.cross := Int.natCast_dvd.mpr (htwo.dvd_of_dvd_mul_left hg₂)
  have hdet : (g : ℤ) ∣ (b : ℤ) := hf.1 ▸ dvd_sub (dvd_mul_of_dvd_left h₁ F.last)
    (dvd_pow hcross (by decide : 2 ≠ 0))
  have hgb : g ∣ b := by exact_mod_cast hdet
  exact Nat.dvd_one.mp (hu.2.1 ▸ Nat.dvd_gcd hsize hgb)

lemma direction_mem (hx : 1 ≤ X) (hf : F.Reduced b) (ht : shell F T w)
    (hu : usable b X θ (F.size w)) : w ∈ directionsQ 1 b F.system X θ := by
  obtain ⟨_, _, z, hz⟩ := ht
  have hw : Int.gcd w.1 w.2 = 1 := by
    have hg : (Int.gcd w.1 w.2 : ℤ) ∣ 1 := hz ▸ dvd_sub
      (dvd_mul_of_dvd_left (Int.gcd_dvd_left w.1 w.2) z.2)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right w.1 w.2) z.1)
    exact Nat.dvd_one.mp (by exact_mod_cast hg)
  rw [directionsQ, mem_filter, Form.system, mem_discQ hf.isReduced]
  simp only [Form.rad_eq hf, one_mul]
  refine ⟨Nat.le_floor (hu.2.2.2.le.trans ?_), hu.1, hu.2.1, hw, hu.2.2⟩
  exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (3 / 8 : ℝ) ≤ 1)).trans_eq
    (Real.rpow_one X)

lemma fits_of_kernel {q : ℕ} {p : ℤ → ℂ} (hf : F.Reduced b)
    (hp : KernelQ b F.system X q w p) : Fits b X (F.size w) q p := by
  simpa only [Fits, KernelQ, Form.system, Form.rad_eq hf] using hp

lemma energy_eq {q : ℕ} {p : ℤ → ℂ} (hb : 1 ≤ b) (hx : 1 ≤ X) (hf : F.Reduced b)
    (hq : 1 ≤ q) (c : ℕ) (hw : w ∈ directionsQ 1 b F.system X θ)
    (hp : KernelQ b F.system X q w p) :
    energy b F X w q c p = energyQ 1 b F.system X q c w p := by
  have hrad := (directionQ_size hf.isReduced hw).1
  rw [← energyQ_eq (a := 1) one_pos hb (Nat.coprime_one_left _) hf.isReduced hf.isReduced
    hf.compatible hx hq c hrad hp]
  refine tsum_congr fun z => congrArg (fun v : ℂ => ‖v‖ ^ 2) ?_
  unfold averaged lineOp averageQ
  refine tsum_congr fun k => congrArg (p k * ·) ?_
  simp only [maskQ, amplitudeQ, shiftQ, Form.system, Form.turn_eq, one_mul, Form.rad_eq hf,
    masked, annulus, shift, turn, Form.dual,
    Form.orthogonal, mul_comm (F.size w)]
  rfl

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

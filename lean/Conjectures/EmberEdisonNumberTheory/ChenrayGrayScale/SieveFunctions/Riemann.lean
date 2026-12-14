import Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.SieveFunctions.Defs

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/tree/ac3ddfb89ad29579bfb398e213a45e9999dfe493/k2/ChenRay
Adapted for Goldbach Proofs.
-/

namespace Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.SieveFunctions

open MeasureTheory intervalIntegral Set

variable {φ : ℝ → ℝ} {a b : ℝ}

lemma uIcc_subset_Ici_one (ha : 1 ≤ a) (hab : a ≤ b) : uIcc a b ⊆ Ici 1 := by
  rw [uIcc_of_le hab]
  intro x hx
  exact le_trans ha hx.1

lemma anti_intervalIntegrable (h : AntitoneOn φ (Ici 1)) (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable φ volume a b :=
  (h.mono (uIcc_subset_Ici_one ha hab)).intervalIntegrable

lemma mono_intervalIntegrable (h : MonotoneOn φ (Ici 1)) (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable φ volume a b :=
  (h.mono (uIcc_subset_Ici_one ha hab)).intervalIntegrable

lemma antitone_integral_le (h : AntitoneOn φ (Ici 1)) (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ u in a..b, φ u) ≤ (b - a) * φ a := by
  have : (∫ u in a..b, φ u) ≤ ∫ _u in a..b, φ a :=
    integral_mono_on hab (anti_intervalIntegrable h ha hab) intervalIntegrable_const
      (fun x hx => h (mem_Ici.2 ha) (mem_Ici.2 (le_trans ha hx.1)) hx.1)
  simpa [intervalIntegral.integral_const, smul_eq_mul] using this

lemma antitone_le_integral (h : AntitoneOn φ (Ici 1)) (ha : 1 ≤ a) (hab : a ≤ b) :
    (b - a) * φ b ≤ ∫ u in a..b, φ u := by
  have : (∫ _u in a..b, φ b) ≤ ∫ u in a..b, φ u :=
    integral_mono_on hab intervalIntegrable_const (anti_intervalIntegrable h ha hab)
      (fun x hx => h (mem_Ici.2 (le_trans ha hx.1)) (mem_Ici.2 (le_trans ha hab)) hx.2)
  simpa [intervalIntegral.integral_const, smul_eq_mul] using this

lemma monotone_integral_le (h : MonotoneOn φ (Ici 1)) (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ u in a..b, φ u) ≤ (b - a) * φ b := by
  have : (∫ u in a..b, φ u) ≤ ∫ _u in a..b, φ b :=
    integral_mono_on hab (mono_intervalIntegrable h ha hab) intervalIntegrable_const
      (fun x hx => h (mem_Ici.2 (le_trans ha hx.1)) (mem_Ici.2 (le_trans ha hab)) hx.2)
  simpa [intervalIntegral.integral_const, smul_eq_mul] using this

lemma monotone_le_integral (h : MonotoneOn φ (Ici 1)) (ha : 1 ≤ a) (hab : a ≤ b) :
    (b - a) * φ a ≤ ∫ u in a..b, φ u := by
  have : (∫ _u in a..b, φ a) ≤ ∫ u in a..b, φ u :=
    integral_mono_on hab intervalIntegrable_const (mono_intervalIntegrable h ha hab)
      (fun x hx => h (mem_Ici.2 ha) (mem_Ici.2 (le_trans ha hx.1)) hx.1)
  simpa [intervalIntegral.integral_const, smul_eq_mul] using this

end Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.SieveFunctions

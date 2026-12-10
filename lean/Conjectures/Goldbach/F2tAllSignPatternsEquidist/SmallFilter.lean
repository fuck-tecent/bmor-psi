import Conjectures.Goldbach.F2tAllSignPatternsEquidist.SignExpansion
import Conjectures.Goldbach.F2tAllSignPatternsEquidist.ProgressionSieve

namespace F2tSignPatterns

open scoped Classical
open Finset Polynomial

/-- Forbids exactly the residue classes giving a square factor at a complementary shift. -/
noncomputable def badResidues {k : ℕ} (h : Fin k → Poly) (S : Finset (Fin k)) (P : Poly) :
    Finset Poly :=
  Sᶜ.image (fun i => (-h i) %ₘ (P^2))

theorem card_badResidues_le {k : ℕ} (h : Fin k → Poly) (S : Finset (Fin k)) (P : Poly) :
    (badResidues h S P).card ≤ k :=
  (Finset.card_image_le).trans (by simpa using Finset.card_le_univ Sᶜ)

private theorem rem_eq_shift_iff (F H P : Poly) (hP : P.Monic) :
    F %ₘ (P^2) = (-H) %ₘ (P^2) ↔ P^2 ∣ F + H := by
  rw [← sub_eq_zero, ← Polynomial.sub_modByMonic,
    Polynomial.modByMonic_eq_zero_iff_dvd (hP.pow 2), sub_neg_eq_add]

theorem not_mem_badResidues_iff {k : ℕ} (h : Fin k → Poly) (S : Finset (Fin k)) (F P : Poly)
    (hP : P.Monic) :
    F %ₘ (P ^ 2) ∉ badResidues h S P ↔ ∀ i ∈ Sᶜ, ¬P ^ 2 ∣ F + h i := by
  classical
  constructor
  · intro hn i hi hd
    exact hn (Finset.mem_image.mpr ⟨i, hi, ((rem_eq_shift_iff F (h i) P hP).mpr hd).symm⟩)
  · intro hgood hb
    obtain ⟨i, hi, hi'⟩ := Finset.mem_image.mp hb
    exact hgood i hi ((rem_eq_shift_iff F (h i) P hP).mp hi'.symm)

theorem truncatedMean_eq_sift {k : ℕ} (h : Fin k → Poly) (S : Finset (Fin k))
    (small : Finset Poly) (d : ℕ) (hsmall : ∀ P ∈ small, P.Monic) :
    truncatedMean h S small d =
      F2tSift.sift (Finset.univ : Finset (Fin d → ZMod 2)) (monic d)
        (fun c => ∏ i ∈ S, (UniqueFactorizationMonoid.moebius (monic d c + h i) : ℝ))
        (badResidues h S) small (fun _ => True) / (2 : ℝ)^d := by
  classical
  unfold truncatedMean F2tSift.sift
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  simp only [true_and]
  apply if_congr _ rfl rfl
  constructor
  · intro hn P hP
    exact (not_mem_badResidues_iff h S (monic d c) P (hsmall P hP)).mpr
      (fun i hi => hn i hi P hP)
  · intro hn i hi P hP
    exact ((not_mem_badResidues_iff h S (monic d c) P (hsmall P hP)).mp (hn P hP)) i hi

theorem sift_empty_eq_signedAP {k : ℕ} (h : Fin k → Poly) (S : Finset (Fin k)) (d : ℕ)
    (Q a : Poly) :
    F2tSift.sift (Finset.univ : Finset (Fin d → ZMod 2)) (monic d)
      (fun c => ∏ i ∈ S, (UniqueFactorizationMonoid.moebius (monic d c + h i) : ℝ))
      (badResidues h S) ∅ (fun c => Q ∣ monic d c - a) = signedAP h S d Q a := by
  classical
  simp [F2tSift.sift, signedAP, Finset.sum_filter]

end F2tSignPatterns

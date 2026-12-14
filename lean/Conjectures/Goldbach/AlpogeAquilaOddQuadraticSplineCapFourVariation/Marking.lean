import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Weighted

noncomputable section

open Set Finset MeasureTheory
open scoped ENNReal

namespace AquilaSpline

def equivariant {n : ℕ} (G : Fin n → (Fin n → ℝ) → ℝ≥0∞) : Prop :=
  ∀ (e : Equiv.Perm (Fin n)) i u, G i (u ∘ e) = G (e i) u

theorem divided_equivariant {n : ℕ} {G : Fin n → (Fin n → ℝ) → ℝ≥0∞} (h : equivariant G) :
    equivariant (fun i ↦ divided (G i)) := by
  intro e i u
  dsimp only [divided, Function.comp_apply]
  rw [Equiv.prod_comp e u, h e i u]

theorem pivot_slice {k : ℕ} (R : ℝ) {G : Fin (k+2) → (Fin (k+2) → ℝ) → ℝ≥0∞}
    (hm : ∀ i, Measurable (G i)) (hs : equivariant G) (i : Fin (k+2)) :
    slice R (G i) = slice R (G (Fin.last (k+1))) := by
  refine Fin.lastCases rfl (fun j ↦ ?_) i
  let e := Equiv.swap j.castSucc (Fin.last (k+1))
  have he : e (Fin.last (k+1)) = j.castSucc := by simp [e]
  have h := slice_exchange R j (hm (Fin.last (k+1)))
  change slice R (fun x ↦ G (Fin.last (k+1)) (x ∘ e)) = _ at h
  simpa only [hs e, he] using h

theorem rank_mark_sum {k : ℕ} (R : ℝ) {G : Fin (k+2) → (Fin (k+2) → ℝ) → ℝ≥0∞}
    (hm : ∀ i, Measurable (G i)) (hs : equivariant G) :
    rankMass R (fun x ↦ ∑ i, G i x) = (↑(k+2) : ℝ≥0∞) * rankMass R (G 0) := by
  have he (i : Fin (k+2)) : rankMass R (G i) = rankMass R (G 0) := by
    apply (pivot_slice R (fun j ↦ divided_measurable (hm j)) (divided_equivariant hs) i).trans
    exact (pivot_slice R (fun j ↦ divided_measurable (hm j)) (divided_equivariant hs) 0).symm
  change (∫⁻ u in simplex (k+1) R, divided _ (coord R u)) = _
  calc
    _ = ∫⁻ u in simplex (k+1) R, ∑ i, divided (G i) (coord R u) := by
      simp only [divided, Finset.mul_sum]
    _ = ∑ i, rankMass R (G i) := lintegral_finsetSum _ (fun i _ ↦
      (divided_measurable (hm i)).comp (coord_measurable R))
    _ = _ := by simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem rank_head_integral {k : ℕ} (R : ℝ) {F : (Fin (k+2) → ℝ) → ℝ≥0∞} (hm : Measurable F) :
    (↑(k+2) : ℝ≥0∞) * rankMass R F = ∫⁻ a in Ioo 0 R,
      ENNReal.ofReal a⁻¹ * rankMass (R-a) (fun v ↦ F (Fin.cons a v)) := by
  change _ * slice R (divided F) = _
  rw [slice_fubini R (divided_measurable hm), ← lintegral_const_mul' _ _ (by finiteness)]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro a ha
  dsimp only
  rw [rankMass, slice, slice, ← lintegral_const_mul' _ _ (by finiteness),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun (simplex_measurable _ _)
  intro u hu
  dsimp only
  have hx := divided_cons F ha.1 (coord_pos hu)
  have hone : ENNReal.ofReal a⁻¹ * ENNReal.ofReal a = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.1.le), inv_mul_cancel₀ ha.1.ne', ENNReal.ofReal_one]
  rw [← hx]
  calc
    _ = (ENNReal.ofReal a⁻¹ * ENNReal.ofReal a) *
        ((↑(k+2) : ℝ≥0∞) * divided F (Fin.cons a (coord (R-a) u))) := by rw [hone,one_mul]
    _ = _ := by ac_rfl

theorem rankMass_mono {k : ℕ} (R : ℝ) {F G : (Fin (k+1) → ℝ) → ℝ≥0∞}
    (h : ∀ x, F x ≤ G x) : rankMass R F ≤ rankMass R G := by
  apply lintegral_mono
  intro u
  exact mul_le_mul_right (h (coord R u)) _

theorem rankMass_add {k : ℕ} (R : ℝ) {F G : (Fin (k+1) → ℝ) → ℝ≥0∞}
    (hm : Measurable F) :
    rankMass R (fun x ↦ F x + G x) = rankMass R F + rankMass R G := by
  simp only [rankMass, slice, divided, mul_add]
  exact lintegral_add_left ((divided_measurable hm).comp (coord_measurable R)) _

theorem rankMass_zero (k : ℕ) (R : ℝ) :
    rankMass (k := k) R (fun _ ↦ (0 : ℝ≥0∞)) = 0 := by
  simp [rankMass, slice, divided]

end AquilaSpline

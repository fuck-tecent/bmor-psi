import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomPoint

/-!
# Two cusp pairings
The group consists of determinant-one integral matrices whose lower left
entry is a multiple of the level.
-/

noncomputable section
namespace Dwork.Tau.Mean.Geom
open MeasureTheory
open scoped ComplexConjugate

abbrev SLZ := Matrix.SpecialLinearGroup (Fin 2) ℤ

def Γ (r : ℕ) : Subgroup SLZ where
  carrier := {g | (r : ℤ) ∣ g 1 0}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change (r : ℤ) ∣ ((g : Matrix (Fin 2) (Fin 2) ℤ) * (h : Matrix (Fin 2) (Fin 2) ℤ)) 1 0
    rw [(Matrix.two_mul_expl _ _).2.2.1]
    exact dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_right hh _)
  inv_mem' {g} hg := by
    change (r : ℤ) ∣ g⁻¹ 1 0
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact dvd_neg.mpr hg

theorem mem_Γ {r : ℕ} {g : SLZ} : g ∈ Γ r ↔ (r : ℤ) ∣ g 1 0 := Iff.rfl

def realSL : SLZ →* SL := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

theorem realSL_apply (g : SLZ) (i j : Fin 2) : realSL g i j = (g i j : ℝ) := rfl

private def frickeAt (r : ℕ) (hr : 0 < r) : SL :=
    (⟨!![0, -1 / Real.sqrt r; Real.sqrt r, 0], by
      have hs : 0 < Real.sqrt (r : ℝ) := by positivity
      rw [Matrix.det_fin_two_of]
      field_simp
      ring⟩ : SL)

def τ (r : ℕ) : SL := if hr : 0 < r then frickeAt r hr else 1

theorem coe_τ {r : ℕ} (hr : 0 < r) :
    (τ r : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1 / Real.sqrt r; Real.sqrt r, 0] := by
  have he : τ r = frickeAt r hr := dite_eq_left hr
  rw [he]
  rfl

def orbit (r : ℕ) (G : Point → ℂ) (w : Point) := ∑' γ : Γ r, G (act (realSL γ) w)
def dot (r : ℕ) (F G : Point → ℂ) := ∫ w, F w * conj (orbit r G w) ∂μ

structure ChartTest (F : Point → ℂ) : Prop where
  measurable : StronglyMeasurable F
  bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ w : Point, F w ≠ 0 →
    ‖F w‖ ≤ C ∧ 1 / C ≤ |w.1| ∧ |w.1| ≤ C ∧ |w.2.1| ≤ C ∧ |w.2.2| ≤ C

end Dwork.Tau.Mean.Geom

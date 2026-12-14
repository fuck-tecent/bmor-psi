import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomEntry
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomMod
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomCollapse
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomFrickeTriple

/-!
# Fricke entries and their translations

Parametrize by the upper congruence representative d. Then the bottom
one is inverse to d*r modulo c. The coefficient is C/|c| on both signs
of c. Scaled coordinates are normalized before summing either translation.
-/
noncomputable section
open MeasureTheory Finset ComplexConjugate

namespace Dwork.Tau.Mean.Geom

private def flipTriple {r : ℕ} (t : Triple r) : Triple r :=
  ⟨(t.val.2.2,t.val.2.1,t.val.1),t.property.1, by
    have h := t.property.2
    rwa [mul_right_comm] at h⟩

private def flipTripleEquiv (r : ℕ) : Triple r ≃ Triple r :=
  ⟨flipTriple, flipTriple, fun _ => rfl, fun _ => rfl⟩

private theorem flipTriple_apply (r : ℕ) (t : Triple r) :
    (flipTripleEquiv r t).val = (t.val.2.2,t.val.2.1,t.val.1) := rfl

def crossEquiv {r : ℕ} (hr : 2 ≤ r) : TripleIndex r ≃ ↥(Γ r) :=
  (tripleEquiv r).trans ((flipTripleEquiv r).trans (frickeTriple hr))

private theorem cross_coeffs {r : ℕ} (hr : 2 ≤ r)
    (c : CuspC r) (d : ↥(units c.val.natAbs)) (i j : ℤ) :
    let g := τ r * realSL (crossEquiv hr ⟨c,d,i,j⟩).val
    g 0 0 = Real.sqrt (r:ℝ) * ((d.val:ℝ) + (c.val:ℝ) * j) ∧
    g 1 0 = Real.sqrt (r:ℝ) * (c.val:ℝ) ∧
    g 1 1 = Real.sqrt (r:ℝ) * (((d.val*r).gcdA c.val.natAbs:ℝ) + (c.val:ℝ) * i) := by
  simp only [crossEquiv, Equiv.trans_apply, frickeTriple_a, frickeTriple_c, frickeTriple_d]
  simp only [flipTriple_apply, tripleEquiv_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast, and_self]

private theorem cross_entry_algebra {r : ℕ} (hr : 2 ≤ r) {C : ℝ} (hC : 0 < C)
    (c : CuspC r) (d : ↥(units c.val.natAbs)) (i j : ℤ) :
    let g := τ r * realSL (crossEquiv hr ⟨c,d,i,j⟩).val
    let A := Real.sqrt (r:ℝ)
    let B := Real.sqrt (C^2)
    g 1 0 ≠ 0 ∧ A * B / |g 1 0| = C / |(c.val:ℝ)| ∧ g 1 0 / (A*B) = (c.val:ℝ)/C ∧
      (fun u u' : ℝ => -g 1 1 / g 1 0 + B * u' / (A * g 1 0 * u)) =
        (fun u u' => crossX r C c.val d.val u u' - i) ∧
      (fun u u' : ℝ => g 0 0 / g 1 0 - A * u / (B * g 1 0 * u')) =
        (fun u u' => crossY C c.val d.val u u' + j) := by
  have hr' : 0 < r := by omega
  have hs : 0 < Real.sqrt (r:ℝ) := by positivity
  have hc : (c.val:ℝ) ≠ 0 := by exact_mod_cast c.property.1
  obtain ⟨ha,hb,hd⟩ := cross_coeffs hr c d i j
  dsimp only
  rw [ha,hb,hd,Real.sqrt_sq hC.le]
  refine ⟨mul_ne_zero hs.ne' hc,?_,mul_div_mul_left _ _ hs.ne',?_,?_⟩
  · rw [abs_mul, abs_of_pos hs, mul_div_mul_left _ _ hs.ne']
  · funext u u'
    rw [neg_div, mul_div_mul_left _ _ hs.ne',add_div,mul_div_cancel_left₀ _ hc]
    rw [←mul_assoc (Real.sqrt (r:ℝ)) (Real.sqrt (r:ℝ)), Real.mul_self_sqrt (by positivity),
      mul_comm (r:ℝ) (c.val:ℝ)]
    unfold crossX
    ring
  · funext u u'
    rw [mul_div_mul_left _ _ hs.ne',add_div,mul_div_cancel_left₀ _ hc]
    rw [show C * (Real.sqrt (r:ℝ) * (c.val:ℝ)) * u' =
      Real.sqrt (r:ℝ) * ((c.val:ℝ)*C*u') by ring, mul_div_mul_left _ _ hs.ne']
    unfold crossY
    ring

theorem cross_hasSum {r : ℕ} (hr : 2 ≤ r) {C : ℝ} (hC : 0 < C)
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    (hper₁ : Function.Periodic φ₁ 1) (hper₂ : Function.Periodic φ₂ 1)
    (c : CuspC r) (d : ↥(units c.val.natAbs)) :
    HasSum (fun z : ℤ × ℤ => ∫ w, seed r φ₁ β₁ w *
      conj (seed (C ^ 2) φ₂ β₂ (act (τ r * realSL (crossEquiv hr ⟨c,d,z⟩).val) w)) ∂μ)
      (((C / |(c.val:ℝ)| : ℝ) : ℂ) * mixed β₁ β₂ φ₁ φ₂ ((c.val:ℝ)/C)
        (crossX r C c.val d.val) (crossY C c.val d.val)) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hs := mixed_hasSum_rev hb₁ hb₂ hf₁ hf₂ hI hper₁ hper₂ ((c.val:ℝ)/C)
    (crossX r C c.val d.val) (crossY C c.val d.val)
    (by unfold Function.uncurry crossX; fun_prop)
    (by unfold Function.uncurry crossY; fun_prop)
  refine (hs.mul_left _).congr_fun ?_
  rintro ⟨i,j⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := cross_entry_algebra hr hC c d i j
  rw [entry_formula hr' (pow_pos hC _) hb₁ hb₂ hf₁ hf₂ hI _ h₀, h₁,h₂,h₃,h₄]

end Dwork.Tau.Mean.Geom

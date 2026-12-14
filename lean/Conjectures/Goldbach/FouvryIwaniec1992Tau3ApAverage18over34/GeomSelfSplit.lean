import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomTriple
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomChart

/-! Separate the identity and reindex the other contributing translates. -/
noncomputable section
open MeasureTheory ComplexConjugate
namespace Dwork.Tau.Mean.Geom

def plainMatrix (t : Triple 1) : SLZ :=
  ⟨!![t.val.1, ((t.val.1 * t.val.2.2 - 1) / t.val.2.1); t.val.2.1,t.val.2.2], by
    have hd := t.property.2
    simp only [Nat.cast_one, one_mul] at hd
    rw [Matrix.det_fin_two_of, mul_comm _ t.val.2.1, Int.mul_ediv_cancel' hd]
    ring⟩

def admissible (r : ℕ) : Set (Triple 1) := {t | (r:ℤ) ∣ t.val.2.1}

private def zeroRow (r : ℕ) : Set (Γ r) := {g | g.val 1 0 = 0}

private def matEquiv (r : ℕ) : ↥(admissible r) ≃ ↥(zeroRow r)ᶜ where
  toFun t := ⟨⟨plainMatrix t.val,mem_Γ.mpr t.property⟩,t.val.property.1⟩
  invFun g :=
    ⟨⟨(g.val.val 0 0,g.val.val 1 0,g.val.val 1 1),g.property, by
      have hd := g.val.val.det_coe
      rw [Matrix.det_fin_two] at hd
      refine ⟨g.val.val 0 1, ?_⟩
      dsimp only
      rw [Nat.cast_one]
      linear_combination hd⟩,mem_Γ.mp g.val.property⟩
  left_inv _ := rfl
  right_inv g := by
    have hd := g.val.val.det_coe
    rw [Matrix.det_fin_two] at hd
    have hc : g.val.val 1 0 ≠ 0 := g.property
    have he : g.val.val 0 0 * g.val.val 1 1 - 1 = g.val.val 1 0 * g.val.val 0 1 := by
      linear_combination hd
    refine Subtype.ext (Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_)))
    fin_cases i <;> fin_cases j
    · rfl
    · change (g.val.val 0 0 * g.val.val 1 1 - 1) / g.val.val 1 0 = g.val.val 0 1
      rw [he, Int.mul_ediv_cancel_left _ hc]
    · rfl
    · rfl

theorem split_plain (r : ℕ) (F : SLZ → ℂ)
    (hs : Summable (fun g : Γ r => F g.val))
    (hz : ∀ g : SLZ, g 1 0 = 0 → g ≠ 1 → F g = 0) :
    Summable (((admissible r).indicator (F ∘ plainMatrix)) ∘ tripleEquiv 1) ∧
    (∑' g : Γ r, F g.val) = F 1 +
      ∑' t : TripleIndex 1, (admissible r).indicator (F ∘ plainMatrix) (tripleEquiv 1 t) := by
  let E := matEquiv r
  have ht : Summable ((F ∘ plainMatrix) ∘ (Subtype.val : ↥(admissible r) → Triple 1)) :=
    E.summable_iff.mpr (hs.subtype (· ∈ (zeroRow r)ᶜ))
  refine ⟨(tripleEquiv 1).summable_iff.mpr (summable_subtype_iff_indicator.mp ht),?_⟩
  rw [← hs.tsum_subtype_add_tsum_subtype_compl (zeroRow r),
    (tripleEquiv 1).tsum_eq, ← tsum_subtype (admissible r) (F ∘ plainMatrix)]
  refine congrArg₂ (· + ·) ?_ ?_
  · let idrow : ↥(zeroRow r) := ⟨1,by simp [zeroRow]⟩
    refine (tsum_eq_single idrow ?_).trans rfl
    intro g hn
    exact hz _ g.property (fun he => hn (Subtype.ext (Subtype.ext he)))
  · exact (E.tsum_eq (fun g => F g.val.val)).symm

theorem plain_overlap {T₁ T₂ : ℝ} (h₁ : 0 < T₁) (h₂ : 0 < T₂)
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    {φ₁ φ₂ : ℝ → ℂ} {g : SLZ} (hc : g 1 0 = 0)
    {w : Point} (hw : seed T₁ φ₁ β₁ w ≠ 0)
    (hw' : seed T₂ φ₂ β₂ (act (realSL g) w) ≠ 0) :
    g = 1 := by
  have hd := g.det_coe
  rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hd
  have hu := seed_support h₁ hb₁ hw
  have hu' := seed_support h₂ hb₂ hw'
  simp only [act,realSL_apply,hc,Int.cast_zero,zero_mul,zero_add] at hu'
  have hp : 0 < w.1 := lt_of_lt_of_le (by positivity) hu.1
  have hp' : 0 < (g 1 1 : ℝ) * w.1 := lt_of_lt_of_le (by positivity) hu'.1
  have hg : g 1 1 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact hd :
        g 1 1 * g 0 0 = 1) with h | h
    · exact h
    · rw [h,Int.cast_neg,Int.cast_one] at hp'
      linarith
  rw [hg,mul_one] at hd
  have hx := hu.2.2.2
  have hx' := hu'.2.2.2
  simp only [hg,hd,Int.cast_one,one_mul,div_one] at hx'
  have hl : (-1:ℝ) < (g 0 1 : ℝ) := by linarith
  have hr : (g 0 1 : ℝ) < 1 := by linarith
  have hl' : (-1:ℤ) < g 0 1 := by exact_mod_cast hl
  have hr' : g 0 1 < 1 := by exact_mod_cast hr
  have hzero : g 0 1 = 0 := by omega
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hc,hd,hg,hzero]

theorem plain_no_overlap {T₁ T₂ : ℝ} (h₁ : 0 < T₁) (h₂ : 0 < T₂)
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    (φ₁ φ₂ : ℝ → ℂ) (g : SLZ) (hc : g 1 0 = 0) (hg : g ≠ 1) :
    (∫ w, seed T₁ φ₁ β₁ w * conj (seed T₂ φ₂ β₂ (act (realSL g) w)) ∂μ) = 0 := by
  have hz (w : Point) :
      seed T₁ φ₁ β₁ w * conj (seed T₂ φ₂ β₂ (act (realSL g) w)) = 0 := by
    by_cases h : seed T₁ φ₁ β₁ w = 0
    · exact mul_eq_zero_of_left h _
    have h' : seed T₂ φ₂ β₂ (act (realSL g) w) = 0 :=
      by_contra fun hn => hg (plain_overlap h₁ h₂ hb₁ hb₂ hc h hn)
    rw [h', map_zero, mul_zero]
  simp only [hz, integral_zero]

end Dwork.Tau.Mean.Geom

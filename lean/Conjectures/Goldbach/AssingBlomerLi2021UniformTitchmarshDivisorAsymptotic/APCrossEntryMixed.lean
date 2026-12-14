import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APCrossEntryDefs

/-! A filtered two-height version of the unfolding argument of Goldbach-Proofs
contributors (task 2711, GeomCrossEntry, GeomFrickeMixed and GeomSelfExact,
Apache-2.0). Here the bottom-right entry represents the unit. The congruence
test depends only on the signed modulus, so it precedes both translations. -/
noncomputable section
open Dwork.Tau.Mean.Geom MeasureTheory Finset
open scoped Classical ComplexConjugate

namespace TDAP.Geo

def liftX (C T : ℝ) (c : ℤ) (d : ℕ) (u u' : ℝ) : ℝ :=
  -(d : ℝ) / c + u' / (T * ((c : ℝ) / C) * u)

def liftY (R : ℕ) (C Y : ℝ) (c : ℤ) (d : ℕ) (u u' : ℝ) : ℝ :=
  ((d * R).gcdA c.natAbs : ℝ) / c - u / (Y * ((c : ℝ) / C) * u')

private theorem scale_entry {T Y r C : ℝ} (hT : 0 < T) (hY : 0 < Y)
    (hC : 0 < C) (he : Real.sqrt T * Real.sqrt Y = r * C) (c u v : ℝ) :
    Real.sqrt Y * v / (Real.sqrt T * (r * c) * u) = v / (T * (c / C) * u) := by
  have eq : Real.sqrt T * (r * c) * u = Real.sqrt Y * (T * (c / C) * u) := by
    rw [← div_eq_iff hC.ne'] at he
    rw [← he]
    linear_combination (Real.sqrt Y * c / C * u) * Real.sq_sqrt hT.le
  rw [eq, mul_div_mul_left _ _ (Real.sqrt_pos.mpr hY).ne']

private theorem entry_algebra {R : ℕ} (hR : 2 ≤ R) {T Y C : ℝ}
    (hT : 0 < T) (hY : 0 < Y) (hC : 0 < C)
    (he : Real.sqrt T * Real.sqrt Y = Real.sqrt R * C)
    (c : CuspC R) (d : ↥(units c.val.natAbs)) (i j : ℤ) :
    let g := W hR (tripleEquiv R ⟨c,d,i,j⟩)
    g 1 0 ≠ 0 ∧ Real.sqrt T * Real.sqrt Y / |g 1 0| = C / |(c.val:ℝ)| ∧
    g 1 0 / (Real.sqrt T * Real.sqrt Y) = (c.val:ℝ)/C ∧
      (fun u u' : ℝ => -g 1 1 / g 1 0 + Real.sqrt Y * u' / (Real.sqrt T * g 1 0 * u)) =
        (fun u u' => liftX C T c.val d.val u u' - j) ∧
      (fun u u' : ℝ => g 0 0 / g 1 0 - Real.sqrt T * u / (Real.sqrt Y * g 1 0 * u')) =
        (fun u u' => liftY R C Y c.val d.val u u' + i) := by
  have hr : 0 < R := by omega
  have hs : 0 < Real.sqrt (R : ℝ) := by positivity
  have hc : (c.val : ℝ) ≠ 0 := by exact_mod_cast c.property.1
  simp only [W, frickeTriple_a, frickeTriple_c, frickeTriple_d,
    tripleEquiv_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  refine ⟨mul_ne_zero hs.ne' hc, ?_, ?_, ?_, ?_⟩
  · rw [he, abs_mul, abs_of_pos hs, mul_div_mul_left _ _ hs.ne']
  · rw [he, mul_div_mul_left _ _ hs.ne']
  · funext u u'
    rw [neg_div, mul_div_mul_left _ _ hs.ne', add_div, mul_div_cancel_left₀ _ hc,
      scale_entry hT hY hC he]
    unfold liftX
    ring
  · funext u u'
    rw [mul_div_mul_left _ _ hs.ne', add_div, mul_div_cancel_left₀ _ hc,
      scale_entry hY hT hC ((mul_comm _ _).trans he)]
    unfold liftY
    ring

private theorem entry_hasSum {R : ℕ} (hR : 2 ≤ R)
    {T Y C : ℝ} (hT : 0 < T) (hY : 0 < Y) (hC : 0 < C)
    (he : Real.sqrt T * Real.sqrt Y = Real.sqrt R * C)
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    (hper₁ : Function.Periodic φ₁ 1) (hper₂ : Function.Periodic φ₂ 1)
    (c : CuspC R) (d : ↥(units c.val.natAbs)) :
    HasSum (fun z : ℤ × ℤ => corr (seed T φ₁ β₁) (seed Y φ₂ β₂)
      (W hR (tripleEquiv R ⟨c,d,z⟩)))
      (((C / |(c.val:ℝ)| : ℝ) : ℂ) * mixed β₁ β₂ φ₁ φ₂ ((c.val:ℝ)/C)
        (liftX C T c.val d.val) (liftY R C Y c.val d.val)) := by
  have hs := mixed_hasSum hb₁ hb₂ hf₁ hf₂ hI hper₁ hper₂ ((c.val:ℝ)/C)
    (liftX C T c.val d.val) (liftY R C Y c.val d.val)
    (by unfold Function.uncurry liftX; fun_prop)
    (by unfold Function.uncurry liftY; fun_prop)
  refine (hs.mul_left _).congr_fun ?_
  rintro ⟨i,j⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := entry_algebra hR hT hY hC he c d i j
  rw [corr, entry_formula hT hY hb₁ hb₂ hf₁ hf₂ hI _ h₀, h₁,h₂,h₃,h₄]

theorem cross_tsum {R : ℕ} (hR : 2 ≤ R) (s H : ℕ) (A : ZMod H → Prop)
    {T Y C : ℝ} (hT : 0 < T) (hY : 0 < Y) (hC : 0 < C)
    (he : Real.sqrt T * Real.sqrt Y = Real.sqrt R * C)
    {β₁ β₂ : Beta} (hb₁ : GoodBeta β₁) (hb₂ : GoodBeta β₂)
    {φ₁ φ₂ : ℝ → ℂ} (hf₁ : Measurable φ₁) (hf₂ : Measurable φ₂)
    (hI : ∃ K : ℝ, ∀ x, ‖φ₁ x‖ ≤ K ∧ ‖φ₂ x‖ ≤ K)
    (hper₁ : Function.Periodic φ₁ 1) (hper₂ : Function.Periodic φ₂ 1)
    (hs : Summable (fun t : Triple R => if selected s H A t then
      corr (seed T φ₁ β₁) (seed Y φ₂ β₂) (W hR t) else 0)) :
    (∑' t : Triple R, if selected s H A t then
      corr (seed T φ₁ β₁) (seed Y φ₂ β₂) (W hR t) else 0) =
      ∑ c ∈ crossSet R s H A C, ((C / |(c:ℝ)|:ℝ):ℂ) *
        ∑ d ∈ units c.natAbs, mixed β₁ β₂ φ₁ φ₂ ((c:ℝ)/C)
          (liftX C T c d) (liftY R C Y c d) := by
  let V := fun (c : ℤ) (d : ℕ) => if (s:ℤ) ∣ c ∧ A (c : ZMod H) then
    ((C / |(c:ℝ)|:ℝ):ℂ) * mixed β₁ β₂ φ₁ φ₂ ((c:ℝ)/C) (liftX C T c d) (liftY R C Y c d)
    else 0
  refine ((tripleEquiv R).tsum_eq _).symm.trans ?_
  refine (triple_collapse (hs.comp_injective (tripleEquiv R).injective) (crossSet R s H A C)
    (fun c hc => (mem_filter.mp (mem_filter.mp hc).1).2) V ?_ ?_).trans ?_
  · intro c d
    by_cases hd : (s:ℤ) ∣ c.val ∧ A (c.val : ZMod H)
    · have hx (z : ℤ × ℤ) : selected s H A (tripleEquiv R ⟨c,d,z⟩) := hd
      simp only [Function.comp_apply, ite_eq_left (hx _), V, ite_eq_left hd]
      exact entry_hasSum hR hT hY hC he hb₁ hb₂ hf₁ hf₂ hI hper₁ hper₂ c d
    · have hx (z : ℤ × ℤ) : ¬selected s H A (tripleEquiv R ⟨c,d,z⟩) := hd
      simp only [Function.comp_apply, ite_eq_right (hx _), V, ite_eq_right hd]
      exact hasSum_zero
  · intro c hc d _
    unfold V
    split
    · rename_i hd
      have hl : 200000 < |(c.val:ℝ)/C| := by
        rw [abs_div, abs_of_pos hC, lt_div_iff₀ hC]
        by_contra! h
        have h' : c.val.natAbs ≤ ⌊200000*C⌋₊ := Nat.le_floor (by
          rw [← Int.cast_natCast (R:=ℝ), Int.natCast_natAbs, Int.cast_abs]
          exact h)
        exact hc (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega), c.property⟩,hd⟩)
      rw [mixed_eq_zero hb₁ hb₂ _ _ hl,mul_zero]
    · rfl
  · refine Finset.sum_congr rfl (fun c hc => ?_)
    have hd := (mem_filter.mp hc).2
    simp only [V, ite_eq_left hd, Finset.mul_sum]

end TDAP.Geo

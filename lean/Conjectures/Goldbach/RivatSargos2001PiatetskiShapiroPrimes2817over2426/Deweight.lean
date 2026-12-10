import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RivatSargos2001

/-- The global predicate can express primality and membership in a PS sequence. -/
noncomputable def deweightSet (P : ℕ → Prop) (x : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 ⌊x⌋₊).filter P

noncomputable def subsetTheta (P : ℕ → Prop) (x : ℝ) : ℝ :=
  ∑ p ∈ deweightSet P x, Real.log p

private theorem mem_deweightSet {P : ℕ → Prop} {x : ℝ} {p : ℕ} :
    p ∈ deweightSet P x ↔ 2 ≤ p ∧ p ≤ ⌊x⌋₊ ∧ P p := by
  classical
  simp [deweightSet, and_assoc]

private theorem theta_bounds (P : ℕ → Prop) {x : ℝ} (hx : 0 ≤ x) :
    ((deweightSet P x).card : ℝ) * Real.log 2 ≤ subsetTheta P x ∧
      subsetTheta P x ≤ ((deweightSet P x).card : ℝ) * Real.log x := by
  classical
  constructor
  · calc
      _ = ∑ _p ∈ deweightSet P x, Real.log 2 := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp =>
        Real.log_le_log (by norm_num) (by exact_mod_cast (mem_deweightSet.mp hp).1)
  · calc
      _ ≤ ∑ _p ∈ deweightSet P x, Real.log x := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨h2, hp', _⟩ := mem_deweightSet.mp hp
        have hpos : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        exact Real.log_le_log hpos ((Nat.le_floor_iff hx).mp hp')
      _ = _ := by simp

/-- The upper part of the count is weighted by at least log y per element. -/
private theorem upper_slice (P : ℕ → Prop) {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) :
    (((deweightSet P x).card : ℝ) - ((deweightSet P y).card : ℝ)) * Real.log y ≤
      subsetTheta P x := by
  classical
  have hsub : deweightSet P y ⊆ deweightSet P x := by
    intro p hp
    obtain ⟨hlo, hhi, hP⟩ := mem_deweightSet.mp hp
    exact mem_deweightSet.mpr ⟨hlo, hhi.trans (Nat.floor_mono hyx), hP⟩
  have hc : (((deweightSet P x \ deweightSet P y).card : ℕ) : ℝ) +
      ((deweightSet P y).card : ℝ) = ((deweightSet P x).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  rw [show ((deweightSet P x).card : ℝ) - ((deweightSet P y).card : ℝ) =
    (((deweightSet P x \ deweightSet P y).card : ℕ) : ℝ) by linarith only [hc]]
  calc
    _ = ∑ _p ∈ deweightSet P x \ deweightSet P y, Real.log y := by simp
    _ ≤ ∑ p ∈ deweightSet P x \ deweightSet P y, Real.log p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hlo, _, hP⟩ := mem_deweightSet.mp hin
      apply Real.log_le_log (by linarith)
      by_contra! hpy
      exact hout (mem_deweightSet.mpr ⟨hlo, Nat.le_floor hpy.le, hP⟩)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      intro p hp _
      have hlo := (mem_deweightSet.mp hp).1
      exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))

/-- log x ≤ η·x^d above an explicit finite threshold. -/
private theorem eventually_log_bound {η d : ℝ} (hη : 0 < η) (hd : 0 < d) :
    ∃ T : ℝ, ∀ x ≥ T, 0 < x → Real.log x ≤ η * x ^ d := by
  let s := d / 2
  have hs : 0 < s := by dsimp [s]; positivity
  let C := (η * s)⁻¹
  have hC : 0 < C := inv_pos.mpr (mul_pos hη hs)
  refine ⟨C ^ s⁻¹, ?_⟩
  intro x hx hxpos
  have hg := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) hx hs.le
  rw [Real.rpow_inv_rpow hC.le hs.ne'] at hg
  have he : 1 ≤ η * s * x ^ s := by
    have h := mul_le_mul_of_nonneg_left hg (mul_pos hη hs).le
    exact (mul_inv_cancel₀ (mul_pos hη hs).ne').ge.trans h
  have hpow := Real.rpow_pos_of_pos hxpos s
  have h := mul_le_mul_of_nonneg_right he hpow.le
  have hd' : d = s + s := by dsimp [s]; ring
  calc
    Real.log x ≤ x ^ s / s := Real.log_le_rpow_div hxpos.le hs
    _ ≤ η * x ^ d := by
      rw [div_le_iff₀ hs, hd', Real.rpow_add hxpos]
      nlinarith only [h]

/-- Removing log weights preserves the leading constant for any subset of
    the integers at least two with a positive-power theta asymptotic. -/
theorem deweight_power_main_term (P : ℕ → Prop) (γ : ℝ) (hγ : 0 < γ)
    (hθ : ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x ≥ X₀,
      |subsetTheta P x - x ^ γ| ≤ ε * x ^ γ) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x ≥ X₀,
      |((deweightSet P x).card : ℝ) - x ^ γ / Real.log x| ≤ ε * (x ^ γ / Real.log x) := by
  intro ε hε
  let e : ℝ := min (ε / 8) (1 / 4)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he₁ : e ≤ 1 / 4 := min_le_right _ _
  have heε : e ≤ ε / 8 := min_le_left _ _
  let a : ℝ := (1 + e)⁻¹
  have he1 : 0 < 1 + e := by linarith
  have ha : 0 < a := inv_pos.mpr he1
  have hcancel : (1 + e) * a = 1 := by simp [a, he1.ne']
  have halt : a < 1 := by
    change (1 + e)⁻¹ < 1
    exact (inv_lt_one₀ he1).mpr (by linarith)
  let d := (1 - a) * γ
  have hd : 0 < d := mul_pos (sub_pos.mpr halt) hγ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨U, hU, hθU⟩ := hθ e he
  have hU₀ : 0 < U := by linarith
  obtain ⟨T, hT⟩ := eventually_log_bound (η := e * Real.log 2 / 2) (by positivity) hd
  refine ⟨max U (max T (U ^ a⁻¹)), hU.trans (le_max_left _ _), ?_⟩
  intro x hx
  have hUx := (le_max_left _ _).trans hx
  have hx' := (le_max_right _ _).trans hx
  have hxT := (le_max_left _ _).trans hx'
  have hxA := (le_max_right _ _).trans hx'
  have hx₁ : 1 < x := by linarith
  have hx₀ : 0 < x := by linarith
  have hxlog := Real.log_pos hx₁
  let y := x ^ a
  have hUy : U ≤ y := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hU₀.le _) hxA ha.le
    simpa [y, Real.rpow_inv_rpow hU₀.le ha.ne'] using h
  have hy₁ : 1 < y := by linarith
  have hyx : y ≤ x := by
    simpa [y] using Real.rpow_le_rpow_of_exponent_le hx₁.le halt.le
  have hylog : Real.log y = a * Real.log x := Real.log_rpow hx₀ a
  have hpower : y ^ γ * x ^ d = x ^ γ := by
    rw [← Real.rpow_mul hx₀.le, ← Real.rpow_add hx₀]
    simp only [d]
    congr 1
    ring
  have hΘx := abs_le.mp (hθU x hUx)
  have hΘy := abs_le.mp (hθU y hUy)
  have hX := Real.rpow_pos_of_pos hx₀ γ
  have hY := Real.rpow_pos_of_pos (by linarith : 0 < y) γ
  have hcount := theta_bounds P (by linarith : 0 ≤ y)
  have hcountY : ((deweightSet P y).card : ℝ) * Real.log 2 ≤ 2 * y ^ γ := by
    have hcoef : (1 + e) * y ^ γ ≤ 2 * y ^ γ :=
      mul_le_mul_of_nonneg_right (by linarith) hY.le
    linarith only [hcount.1, hΘy.2, hcoef]
  have hsmall : ((deweightSet P y).card : ℝ) * Real.log x ≤ e * x ^ γ := by
    have hfirst := mul_le_mul_of_nonneg_right hcountY hxlog.le
    have hnext := mul_le_mul_of_nonneg_left (hT x hxT hx₀) (show 0 ≤ 2 * y ^ γ by positivity)
    apply (le_of_mul_le_mul_right _ hl2)
    nlinarith only [hfirst, hnext, congrArg (fun z : ℝ => e * Real.log 2 * z) hpower]
  have hslice := upper_slice P hy₁ hyx
  rw [hylog] at hslice
  have hscaled := mul_le_mul_of_nonneg_left hslice he1.le
  have halg (w : ℝ) : (1 + e) * (w * (a * Real.log x)) = w * Real.log x := by
    calc
      _ = ((1 + e) * a) * (w * Real.log x) := by ring
      _ = _ := by rw [hcancel, one_mul]
  rw [halg] at hscaled
  have hUpθ : subsetTheta P x ≤ (1 + e) * x ^ γ := by linarith only [hΘx.2]
  have hBig := mul_le_mul_of_nonneg_left hUpθ he1.le
  have hcoeff : (1 + e) * (1 + e) + e ≤ 1 + ε := by
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr he₁)]
  have hFinal := mul_le_mul_of_nonneg_right hcoeff hX.le
  have hUpper : ((deweightSet P x).card : ℝ) * Real.log x - x ^ γ ≤ ε * x ^ γ := by
    linarith only [hscaled, hsmall, hBig, hFinal]
  have hLower : -(ε * x ^ γ) ≤ ((deweightSet P x).card : ℝ) * Real.log x - x ^ γ := by
    have hem := mul_le_mul_of_nonneg_right (show e ≤ ε by linarith) hX.le
    linarith only [hΘx.1, (theta_bounds P hx₀.le).2, hem]
  have hAbs := abs_le.mpr ⟨hLower, hUpper⟩
  calc
    _ = |(((deweightSet P x).card : ℝ) * Real.log x - x ^ γ) / Real.log x| := by
      congr 1
      field_simp
    _ = |((deweightSet P x).card : ℝ) * Real.log x - x ^ γ| / Real.log x := by
      rw [abs_div, abs_of_pos hxlog]
    _ ≤ (ε * x ^ γ) / Real.log x := div_le_div_of_nonneg_right hAbs hxlog.le
    _ = _ := by ring

end RivatSargos2001

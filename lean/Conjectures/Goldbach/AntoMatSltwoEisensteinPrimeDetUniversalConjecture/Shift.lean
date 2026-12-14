import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Pair
import Conjectures.Goldbach.AntoMatSltwoEisensteinPrimeDetUniversalConjecture.Mass

/-!
# A translation estimate for the squared mass on any selected arc
-/
open NumberField CMGold Finset Filter
open scoped Classical Topology
noncomputable section
namespace SLEis
variable {D X Y Q W m n P : ℕ} {r b h t : Fr K}

variable {c : ℤ} {z : O}

lemma sq_re (u w : ℂ) : (u * star u * star w).re = ‖u‖^2 * w.re := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.conj_re]

lemma overlap (c : ℤ) (hx : 0 < X) (hp : 10*X ≤ P) (hz : ht z ≤ X) :
    (∑ t ∈ tors K P, ‖uSum c X t‖^2 * (wave t z).re) =
      (P:ℝ)^2 * ∑ x ∈ box K c X, bump c X x * bump c X (x-z) := by
  let a : O → ℂ := fun x => bump c X x
  have ha : ∀ y ∉ box K c X, a y = 0 := fun y hy => by
    exact (congrArg Complex.ofReal (bump_eq_zero_of_notMem_box hx hy)).trans Complex.ofReal_zero
  have he := congrArg Complex.re (pair_grid hx hp hz a a ha)
  have hu (t : Fr K) : series a c X t = uSum c X t := by simp [a,series,uSum,expSum]
  simp only [Complex.re_sum,hu,sq_re] at he
  refine he.trans ?_
  rw [← Complex.ofReal_re ((P:ℝ)^2 * ∑ x ∈ box K c X, bump c X x * bump c X (x-z))]
  simp only [a,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_sum]

lemma overlap_defect (c : ℤ) (hx : 0 < X) (hp : 10*X ≤ P) {ε : ℝ}
    (hε : 0 < ε) (he : ε ≤ 1) (hz : ht z ≤ ε*X) :
    ∑ t ∈ tors K P, ‖uSum c X t‖^2 * (1-(wave t z).re) ≤ 9*ε * volume P X := by
  have hz' := hz.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) he)
  simp only [mul_sub,mul_one,sum_sub_distrib]
  rw [overlap c hx hp hz']
  unfold uSum
  rw [expSum_parseval (by omega : 2 * X < P),deg_eq,rankTwo,← mul_sub,← sum_sub_distrib]
  refine le_trans (b:=(P:ℝ)^2 * ∑ _x ∈ box K c X, ε) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro x _
    rw [one_mul,sq,← mul_sub]
    have h₁ := (le_abs_self _).trans (bump_lipschitz c X x (x-z))
    rw [sub_sub_cancel] at h₁
    have h₂ := h₁.trans ((div_le_iff₀ (by positivity : (0:ℝ) < X)).mpr hz)
    exact (mul_le_mul_of_nonneg_left h₂ (bump_nonneg _ _ _)).trans
      (mul_le_of_le_one_left hε.le (bump_le_one _ _ _))
  · rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (box_size c hx) hε.le) (by positivity)).trans (le_of_eq (by unfold volume;ring))

theorem band_overlap (c : ℤ) (hx : 0 < X) (hp : 10*X ≤ P) {δ ε : ℝ}
    (hε : 0 < ε) (he : ε ≤ 1) (hz : ht z ≤ ε*X)
    (hb : δ * volume P X ≤ ∑ t ∈ band P Q X, ‖uSum c X t‖^2) :
    (δ-9*ε) * volume P X ≤
      ∑ t ∈ band P Q X, ‖uSum c X t‖^2 * (wave t z).re := by
  have h₁ := overlap_defect c hx hp hε he hz
  have h₂ : ∑ t ∈ band P Q X, ‖uSum c X t‖^2 * (1-(wave t z).re) ≤ 9*ε * volume P X := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans h₁
    intro t _ _
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((Complex.re_le_norm _).trans
      (norm_wave t z).le))
  simp only [mul_sub,mul_one,sum_sub_distrib] at h₂
  linarith only [hb,h₂]

end SLEis
end

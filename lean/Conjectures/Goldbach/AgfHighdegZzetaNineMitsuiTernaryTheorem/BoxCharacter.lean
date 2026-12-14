import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.MajorStatement
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Coordinates
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Torus
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Arithmetic

/- Finite character expansion on a major arc. The exceptional terms
are exactly the prime powers over primes dividing the denominator. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K]

def boxKernel (c : ℤ) (X : ℕ) (h : Fr K) (x : 𝓞 K) : ℂ :=
  (bump c X x : ℂ) * wave h x

def boxCharError (c : ℤ) (X : ℕ) (h : Fr K) (κ : ℝ) {d : 𝓞 K} (χ : QChar d) : ℂ :=
  (∑ x ∈ box K c X, (wt x : ℂ) * qCharEval χ x * boxKernel c X h x) -
    if χ = 1 then (κ : ℂ) * uSum c X h else 0

lemma norm_boxKernel_le (c : ℤ) (X : ℕ) (h : Fr K) (x : 𝓞 K) :
    ‖boxKernel c X h x‖ ≤ 1 := by
  rw [boxKernel, norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (bump_nonneg c X x)]
  exact bump_le_one c X x

lemma uSum_eq_boxKernel (c : ℤ) (X : ℕ) (h : Fr K) :
    uSum c X h = ∑ x ∈ box K c X, boxKernel c X h x := by
  simp only [uSum, expSum, boxKernel, one_mul]

private def boxCoef {d : 𝓞 K} (f : QMod d → ℂ) (χ : QChar d) : ℂ :=
  unitMean (fun y => f y * starRingEnd ℂ (χ y))

private lemma norm_boxCoef_le {d : 𝓞 K} (hd : d ≠ 0)
    {f : QMod d → ℂ} (hf : ∀ y, ‖f y‖ = 1) (χ : QChar d) :
    ‖boxCoef f χ‖ ≤ 1 := by
  let _ := fintypeQMod hd
  rw [boxCoef, unitMean_eq, norm_div, Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, hf, Complex.norm_conj,
    norm_qChar_apply hd, Units.isUnit, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  exact le_rfl

private lemma boxCoef_one {d : 𝓞 K} (hd : d ≠ 0) (f : QMod d → ℂ) :
    boxCoef f 1 = unitMean f := by
  let _ := fintypeQMod hd
  rw [boxCoef, unitMean_eq, unitMean_eq]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [MulChar.one_apply u.isUnit, map_one, mul_one]

private lemma sum_boxCoef {d : 𝓞 K} (hd : d ≠ 0) [Fintype (QChar d)]
    (f : QMod d → ℂ) (y : QMod d) :
    ∑ χ : QChar d, boxCoef f χ * χ y = if IsUnit y then f y else 0 := by
  let _ := fintypeQMod hd
  have ht : (qTotient d : ℂ) ≠ 0 := by exact_mod_cast (qTotient_pos hd).ne'
  simp only [boxCoef, unitMean_eq, card_qMod_units_eq_qTotient hd, div_mul_eq_mul_div,
    Finset.sum_mul, mul_assoc]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_qChar_unit_orthog hd]
  by_cases hy : IsUnit y
  · rw [ite_eq_left hy]
    obtain ⟨u, rfl⟩ := hy
    simp only [Units.val_inj, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_div_cancel_right₀ _ ht]
  · rw [ite_eq_right hy]
    have hne : ∀ u : (QMod d)ˣ, y ≠ (u : QMod d) := fun u he => hy ⟨u, he.symm⟩
    simp [hne]

private lemma boxChar_decomp (c : ℤ) (X : ℕ) (r h : Fr K) (κ : ℝ) {q : ℕ}
    (hq : addOrderOf r = q) (hd : (q : 𝓞 K) ≠ 0) [Fintype (QChar (q : 𝓞 K))] :
    ∑ χ : QChar (q : 𝓞 K), boxCoef (liftWave r q) χ * boxCharError c X h κ χ =
      (∑ x ∈ (box K c X).filter (fun x => IsCoprime x (q : 𝓞 K)),
        (wt x : ℂ) * wave r x * boxKernel c X h x) -
        (κ : ℂ) * ram r * uSum c X h := by
  have hr : q • r = 0 := hq ▸ addOrderOf_nsmul_eq_zero r
  simp only [boxCharError, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  · rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have he : ∀ χ : QChar (q : 𝓞 K),
        boxCoef (liftWave r q) χ * ((wt x : ℂ) * qCharEval χ x * boxKernel c X h x) =
        (wt x : ℂ) * (boxCoef (liftWave r q) χ * χ (qModMk _ x)) * boxKernel c X h x :=
      fun χ => by rw [qCharEval]; ring
    simp_rw [he, ← Finset.sum_mul, ← Finset.mul_sum, sum_boxCoef hd, liftWave_mk hr,
      isUnit_qModMk_iff]
    split <;> simp
  · rw [boxCoef_one hd]
    have hram : unitMean (liftWave r q) = ram r := by rw [ram, hq]
    rw [hram]
    ring

private lemma box_bad_ident (c : ℤ) (X : ℕ) (κ : ℝ) (d : 𝓞 K) :
    ((∑ x ∈ (box K c X).filter (fun x => ¬ IsCoprime x d), wt x * bump c X x : ℝ) : ℂ) =
      boxCharError c X 0 κ (1 : QChar (1 : 𝓞 K)) - boxCharError c X 0 κ (1 : QChar d) := by
  simp only [boxCharError, ↓reduceIte, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
    boxKernel, wave_zero_left, mul_one, Complex.ofReal_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [qCharEval_one_apply, qCharEval_one_apply]
  by_cases hx : IsCoprime x d <;> simp [hx, isCoprime_one_right]

private lemma box_bad_bound (c : ℤ) (X : ℕ) (κ : ℝ) (d : 𝓞 K)
    {E : ℝ} (hone : ‖boxCharError c X 0 κ (1 : QChar (1 : 𝓞 K))‖ ≤ E)
    (hd : ‖boxCharError c X 0 κ (1 : QChar d)‖ ≤ E) :
    (∑ x ∈ (box K c X).filter (fun x => ¬ IsCoprime x d), wt x * bump c X x) ≤ 2 * E := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, box_bad_ident c X κ d, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hone hd)

/-- The finite Fourier expansion costs at most the size of the residue ring. -/
lemma box_major_reduction (c : ℤ) (X : ℕ) (r h : Fr K) (κ : ℝ) {q : ℕ}
    (hq : addOrderOf r = q) (hq0 : 0 < q) {E : ℝ} (hE : 0 ≤ E)
    (hχ : ∀ χ : QChar (q : 𝓞 K), ‖boxCharError c X h κ χ‖ ≤ E)
    (hone : ‖boxCharError c X 0 κ (1 : QChar (1 : 𝓞 K))‖ ≤ E)
    (hzero : ‖boxCharError c X 0 κ (1 : QChar (q : 𝓞 K))‖ ≤ E) :
    ‖vSum c X (r + h) - (κ : ℂ) * ram r * uSum c X h‖ ≤
      ((q : ℝ) ^ deg K + 2) * E := by
  have hd : (q : 𝓞 K) ≠ 0 := by exact_mod_cast hq0.ne'
  let _ := fintypeQChar hd
  let f : 𝓞 K → ℂ := fun x => (wt x : ℂ) * wave r x * boxKernel c X h x
  have he : vSum c X (r + h) = ∑ x ∈ box K c X, f x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [f, boxKernel]
    rw [wave_add_left, Complex.ofReal_mul]
    ring
  rw [he, ← Finset.sum_filter_add_sum_filter_not (box K c X)
    (fun x => IsCoprime x (q : 𝓞 K)) f, add_sub_right_comm, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · change ‖(∑ x ∈ (box K c X).filter (fun x => IsCoprime x (q : 𝓞 K)),
        (wt x : ℂ) * wave r x * boxKernel c X h x) - _‖ ≤ _
    rw [← boxChar_decomp c X r h κ hq hd]
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ χ : QChar (q : 𝓞 K),
        ‖boxCoef (liftWave r q) χ * boxCharError c X h κ χ‖ ≤ E := by
      intro χ
      rw [norm_mul]
      exact (mul_le_mul (norm_boxCoef_le hd (norm_liftWave r q) χ) (hχ χ)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul E)
    refine (Finset.sum_le_sum (s := Finset.univ) fun χ _ => hb χ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_qChar_eq_qTotient hd]
    have ht := qTotient_le_nrm hd
    rw [nrm_natCast] at ht
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hE
  · refine le_trans ?_ (box_bad_bound c X κ (q : 𝓞 K) hone hzero)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have hw : 0 ≤ wt x := vm_nonneg _
    rw [show f x = (wt x : ℂ) * wave r x * boxKernel c X h x from rfl,
      norm_mul, norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hw, boxKernel, norm_mul, norm_wave, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (bump_nonneg c X x)]

end CMGoldNine
end

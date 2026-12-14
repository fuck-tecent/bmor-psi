import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.Field
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Coordinates
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Geometry
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LogGeometry
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Generators
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Torus
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Arithmetic
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.MinorScale
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.QCharBasic
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.FiniteChars
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CharIdeal
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.CharShifts
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Torsion
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.MajorBounds
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SingularUnit

/-! Shifted totally-positive boxes `boxA a X = a * X + cube K7 X` for a fixed center
`a : 𝓞 K7` with `∀ v, geoConst K7 + 1 ≤ realVal a v` (or `+ 2` for major arcs).
Includes box geometry, strict total positivity, finite Fourier major-arc reduction,
and prime-power removal `prime_power_estimateA`. -/

open NumberField Filter CMGold CMGold.Ramanujan
open scoped Classical

noncomputable section

namespace Shanks7

/-- Shifted center `a * X` in `𝓞 K7`. -/
def centerA (a : 𝓞 K7) (X : ℕ) : 𝓞 K7 :=
  a * (X : 𝓞 K7)

/-- Shifted coordinate box `a * X + cube K7 X`. -/
def boxA (a : 𝓞 K7) (X : ℕ) : Finset (𝓞 K7) :=
  (cube K7 X).image (fun x => centerA a X + x)

/-- Tent bump supported on `boxA a X`. -/
def bumpA (a : 𝓞 K7) (X : ℕ) (x : 𝓞 K7) : ℝ :=
  max 0 (1 - ht (x - centerA a X) / X)

/-- Exponential sum weighted by `f` and `bumpA a X` on `boxA a X`. -/
def expSumA (f : 𝓞 K7 → ℝ) (a : 𝓞 K7) (X : ℕ) (t : Fr K7) : ℂ :=
  ∑ x ∈ boxA a X, ((f x * bumpA a X x : ℝ) : ℂ) * wave t x

def vSumA (a : 𝓞 K7) (X : ℕ) (t : Fr K7) : ℂ := expSumA wt a X t
def uSumA (a : 𝓞 K7) (X : ℕ) (t : Fr K7) : ℂ := expSumA (fun _ => 1) a X t
def pSumA (a : 𝓞 K7) (X : ℕ) (t : Fr K7) : ℂ := expSumA pwt a X t

/-- Major-arc approximation predicate for `vSumA a`. -/
def MajorEstimateA (a : 𝓞 K7) (κ : ℝ) : Prop :=
  ∀ A B : ℕ, ∀ᶠ X : ℕ in atTop, ∀ (r h : Fr K7),
    0 < addOrderOf r → addOrderOf r ≤ scale A X → near (scale A X) X h →
    ‖vSumA a X (r + h) - (κ : ℂ) * ram r * uSumA a X h‖ ≤ skipBound K7 B X

/-- Minor-arc cancellation predicate for `vSumA a`. -/
def MinorEstimateA (a : 𝓞 K7) : Prop :=
  ∀ B : ℕ, ∃ A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ t : Fr K7,
    ¬ major (scale A X) X t → ‖vSumA a X t‖ ≤ skipBound K7 B X

/-- Prime-power discrepancy predicate for `pSumA a - vSumA a`. -/
def PrimePowerBoundA (a : 𝓞 K7) : Prop :=
  ∀ B : ℕ, ∀ᶠ X : ℕ in atTop, ∀ t : Fr K7,
    ‖pSumA a X t - vSumA a X t‖ ≤ skipBound K7 B X

lemma mem_boxA {a : 𝓞 K7} {X : ℕ} {x : 𝓞 K7} :
    x ∈ boxA a X ↔ ht (x - centerA a X) ≤ X := by
  rw [boxA, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [add_sub_cancel_left]
    exact mem_cube.mp hy
  · intro h
    exact ⟨x - centerA a X, mem_cube.mpr h, add_sub_cancel _ _⟩

lemma card_boxA (a : 𝓞 K7) (X : ℕ) :
    (boxA a X).card = (2 * X + 1) ^ deg K7 := by
  rw [boxA, Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h), card_cube]

lemma card_boxA_le_volume (a : 𝓞 K7) {X : ℕ} (hX : 0 < X) :
    ((boxA a X).card : ℝ) ≤ 3 ^ deg K7 * (X : ℝ) ^ deg K7 := by
  rw [card_boxA, ← mul_pow]
  exact_mod_cast Nat.pow_le_pow_left (by omega : 2 * X + 1 ≤ 3 * X) (deg K7)

lemma bumpA_nonneg (a : 𝓞 K7) (X : ℕ) (x : 𝓞 K7) : 0 ≤ bumpA a X x :=
  le_max_left _ _

lemma bumpA_le_one (a : 𝓞 K7) (X : ℕ) (x : 𝓞 K7) : bumpA a X x ≤ 1 := by
  refine max_le zero_le_one ?_
  have : 0 ≤ ht (x - centerA a X) / X := div_nonneg (ht_nonneg _) (Nat.cast_nonneg _)
  linarith

lemma bumpA_eq_zero_of_notMem_boxA {a : 𝓞 K7} {X : ℕ} {x : 𝓞 K7} (hX : 0 < X)
    (hx : x ∉ boxA a X) : bumpA a X x = 0 := by
  have hgt : (X : ℝ) < ht (x - centerA a X) := lt_of_not_ge (mt mem_boxA.mpr hx)
  have h1 : (1 : ℝ) ≤ ht (x - centerA a X) / X :=
    (one_le_div (Nat.cast_pos.mpr hX)).mpr hgt.le
  exact max_eq_left (by linarith)

lemma bumpA_lipschitz (a : 𝓞 K7) (X : ℕ) (x y : 𝓞 K7) :
    |bumpA a X x - bumpA a X y| ≤ ht (x - y) / X := by
  unfold bumpA
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm, ← sub_div, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg X)
  have h1 : ht (x - centerA a X) - ht (y - centerA a X) ≤ ht (x - y) := by
    have h := ht_add_le (x - y) (y - centerA a X)
    rw [sub_add_sub_cancel] at h
    linarith
  have h2 : ht (y - centerA a X) - ht (x - centerA a X) ≤ ht (x - y) := by
    have h := ht_add_le (y - x) (x - centerA a X)
    rw [sub_add_sub_cancel, show y - x = -(x - y) by abel, ht_neg] at h
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma ht_centerA (a : 𝓞 K7) (X : ℕ) : ht (centerA a X) = (X : ℝ) * ht a := by
  have h : centerA a X = (X : ℤ) • a := by
    rw [centerA, zsmul_eq_mul, Int.cast_natCast, mul_comm]
  rw [h, ht_zsmul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg X)]

lemma ht_le_of_mem_boxA {a : 𝓞 K7} {X : ℕ} {x : 𝓞 K7} (hx : x ∈ boxA a X) :
    ht x ≤ (1 + ht a) * X := by
  have h := ht_add_le (x - centerA a X) (centerA a X)
  rw [sub_add_cancel, ht_centerA] at h
  linarith [mem_boxA.mp hx]

lemma emb_centerA (a : 𝓞 K7) (X : ℕ) (v : InfinitePlace K7) :
    emb (centerA a X) v = emb a v * (X : ℂ) := by
  rw [centerA, emb_mul, Pi.mul_apply]
  congr 1
  simp [emb]

lemma realVal_centerA (a : 𝓞 K7) (X : ℕ) (v : InfinitePlace K7) :
    realVal (centerA a X) v = realVal a v * (X : ℝ) := by
  rw [realVal, emb_centerA, emb_eq_realVal, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re]

lemma realVal_boxA_bounds {a : 𝓞 K7} {X : ℕ} {x : 𝓞 K7} (hx : x ∈ boxA a X)
    (v : InfinitePlace K7) :
    (realVal a v - geoConst K7) * X ≤ realVal x v ∧
      realVal x v ≤ (realVal a v + geoConst K7) * X := by
  have h := (norm_emb_apply_le (x - centerA a X) v).trans
    (mul_le_mul_of_nonneg_left (mem_boxA.mp hx) (geoConst_pos K7).le)
  rw [emb_sub, Pi.sub_apply, emb_eq_realVal, emb_eq_realVal, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, realVal_centerA, abs_le] at h
  constructor <;> linarith

lemma realVal_pos_of_mem_boxA {a : 𝓞 K7} {X : ℕ} {x : 𝓞 K7}
    (ha : ∀ v, geoConst K7 + 1 ≤ realVal a v) (hX : 0 < X) (hx : x ∈ boxA a X)
    (v : InfinitePlace K7) : (X : ℝ) ≤ realVal x v := by
  have hX' : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  exact (le_mul_of_one_le_left hX' (by linarith [ha v])).trans (realVal_boxA_bounds hx v).1

lemma totallyPos_of_mem_boxA {a : 𝓞 K7} {X : ℕ} {x : 𝓞 K7}
    (ha : ∀ v, geoConst K7 + 1 ≤ realVal a v) (hX : 0 < X) (hx : x ∈ boxA a X)
    (v : InfinitePlace K7) : 0 < realVal x v :=
  lt_of_lt_of_le (Nat.cast_pos.mpr hX) (realVal_pos_of_mem_boxA ha hX hx v)

lemma norm_emb_boxA_bounds {a : 𝓞 K7} {X : ℕ} {x : 𝓞 K7}
    (ha : ∀ v, geoConst K7 + 1 ≤ realVal a v) (hx : x ∈ boxA a X) (v : InfinitePlace K7) :
    (realVal a v - geoConst K7) * X ≤ ‖emb x v‖ ∧
      ‖emb x v‖ ≤ (‖emb a‖ + geoConst K7) * X := by
  obtain ⟨hlo, hhi⟩ := realVal_boxA_bounds hx v
  have hpos : 0 ≤ realVal x v :=
    (mul_nonneg (by linarith [ha v]) (Nat.cast_nonneg X)).trans hlo
  have hnorm : ‖emb x v‖ = realVal x v := by
    rw [emb_eq_realVal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  have ha_le : realVal a v ≤ ‖emb a‖ := by
    have h1 : ‖emb a v‖ ≤ ‖emb a‖ := norm_le_pi_norm (emb a) v
    rw [emb_eq_realVal, Complex.norm_real, Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  rw [hnorm]
  refine ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg X))⟩

lemma nrm_boxA_bounds {a : 𝓞 K7} {X : ℕ} {x : 𝓞 K7}
    (ha : ∀ v, geoConst K7 + 1 ≤ realVal a v) (hx : x ∈ boxA a X) :
    (X : ℝ) ^ deg K7 ≤ (nrm x : ℝ) ∧
      (nrm x : ℝ) ≤ ((‖emb a‖ + geoConst K7) * X) ^ deg K7 := by
  refine ⟨nrm_lower_of_le_emb (Nat.cast_nonneg X) fun v => ?_,
    nrm_upper_of_emb_le (mul_nonneg (add_nonneg (norm_nonneg _) (geoConst_pos K7).le)
      (Nat.cast_nonneg X)) (fun v => (norm_emb_boxA_bounds ha hx v).2)⟩
  exact (le_mul_of_one_le_left (Nat.cast_nonneg X) (by linarith [ha v])).trans
    (norm_emb_boxA_bounds ha hx v).1

lemma ne_zero_of_mem_boxA {a : 𝓞 K7} {X : ℕ} {x : 𝓞 K7}
    (ha : ∀ v, geoConst K7 + 1 ≤ realVal a v) (hX : 0 < X) (hx : x ∈ boxA a X) : x ≠ 0 := by
  have h : (0 : ℝ) < nrm x := lt_of_lt_of_le (by positivity) (nrm_boxA_bounds ha hx).1
  exact nrm_eq_zero.not.mp (Nat.cast_pos.mp h).ne'

lemma log_nrm_boxA_sub {a : 𝓞 K7} {X : ℕ} {x y : 𝓞 K7}
    (ha : ∀ v, geoConst K7 + 1 ≤ realVal a v) (hX : 0 < X)
    (hx : x ∈ boxA a X) (hy : y ∈ boxA a X) :
    |Real.log (nrm x) - Real.log (nrm y)| ≤ (deg K7 : ℝ) * geoConst K7 * ht (x - y) / X := by
  have hlow {z : 𝓞 K7} (hz : z ∈ boxA a X) (v : InfinitePlace K7) : (X : ℝ) ≤ ‖emb z v‖ :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [ha v])).trans
      (norm_emb_boxA_bounds ha hz v).1
  apply (log_nrm_sub_of_norm_emb (Nat.cast_pos.mpr hX) (hlow hx) (hlow hy)).trans
  rw [mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_emb_le _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

lemma card_boxA_fiber_le {a : 𝓞 K7} (ha : ∀ v, geoConst K7 + 1 ≤ realVal a v) :
    ∃ M : ℕ, ∀ X : ℕ, 0 < X → ∀ I : Ideal (𝓞 K7),
      ((boxA a X).filter fun x => spanI x = I).card ≤ M := by
  let H : ℝ := 1 + ht a
  have hH : 1 ≤ H := le_add_of_nonneg_right (ht_nonneg a)
  obtain ⟨M, hM⟩ := gen_fiber_bound K7 hH
  refine ⟨M, fun X hX I => ?_⟩
  refine hM (X : ℝ) (by exact_mod_cast hX) I _ fun x hx => ?_
  obtain ⟨hxB, hI⟩ := Finset.mem_filter.mp hx
  refine ⟨hI, ht_le_of_mem_boxA hxB, ?_⟩
  exact (nrm_boxA_bounds ha hxB).1.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hH)

/-! ### Finite Fourier reduction on major arcs for `boxA a X` -/

def boxKernelA (a : 𝓞 K7) (X : ℕ) (h : Fr K7) (x : 𝓞 K7) : ℂ :=
  (bumpA a X x : ℂ) * wave h x

def boxCharErrorA (a : 𝓞 K7) (X : ℕ) (h : Fr K7) (κ : ℝ) {d : 𝓞 K7} (χ : QChar d) : ℂ :=
  (∑ x ∈ boxA a X, (wt x : ℂ) * qCharEval χ x * boxKernelA a X h x) -
    if χ = 1 then (κ : ℂ) * uSumA a X h else 0

lemma norm_boxKernelA_le (a : 𝓞 K7) (X : ℕ) (h : Fr K7) (x : 𝓞 K7) :
    ‖boxKernelA a X h x‖ ≤ 1 := by
  rw [boxKernelA, norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (bumpA_nonneg a X x)]
  exact bumpA_le_one a X x

lemma uSumA_eq_boxKernelA (a : 𝓞 K7) (X : ℕ) (h : Fr K7) :
    uSumA a X h = ∑ x ∈ boxA a X, boxKernelA a X h x := by
  simp only [uSumA, expSumA, boxKernelA, one_mul]

private def boxCoefA {d : 𝓞 K7} (f : QMod d → ℂ) (χ : QChar d) : ℂ :=
  unitMean (fun y => f y * starRingEnd ℂ (χ y))

private lemma norm_boxCoefA_le {d : 𝓞 K7} (hd : d ≠ 0)
    {f : QMod d → ℂ} (hf : ∀ y, ‖f y‖ = 1) (χ : QChar d) :
    ‖boxCoefA f χ‖ ≤ 1 := by
  let _ := fintypeQMod hd
  rw [boxCoefA, unitMean_eq, norm_div, Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, hf, Complex.norm_conj,
    norm_qChar_apply hd, Units.isUnit, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  exact le_rfl

private lemma boxCoefA_one {d : 𝓞 K7} (hd : d ≠ 0) (f : QMod d → ℂ) :
    boxCoefA f 1 = unitMean f := by
  let _ := fintypeQMod hd
  rw [boxCoefA, unitMean_eq, unitMean_eq]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [MulChar.one_apply u.isUnit, map_one, mul_one]

private lemma sum_boxCoefA {d : 𝓞 K7} (hd : d ≠ 0) [Fintype (QChar d)]
    (f : QMod d → ℂ) (y : QMod d) :
    ∑ χ : QChar d, boxCoefA f χ * χ y = if IsUnit y then f y else 0 := by
  let _ := fintypeQMod hd
  have ht : (qTotient d : ℂ) ≠ 0 := by exact_mod_cast (qTotient_pos hd).ne'
  simp only [boxCoefA, unitMean_eq, card_qMod_units_eq_qTotient hd, div_mul_eq_mul_div,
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

private lemma boxCharA_decomp (a : 𝓞 K7) (X : ℕ) (r h : Fr K7) (κ : ℝ) {q : ℕ}
    (hq : addOrderOf r = q) (hd : (q : 𝓞 K7) ≠ 0) [Fintype (QChar (q : 𝓞 K7))] :
    ∑ χ : QChar (q : 𝓞 K7), boxCoefA (liftWave r q) χ * boxCharErrorA a X h κ χ =
      (∑ x ∈ (boxA a X).filter (fun x => IsCoprime x (q : 𝓞 K7)),
        (wt x : ℂ) * wave r x * boxKernelA a X h x) -
        (κ : ℂ) * ram r * uSumA a X h := by
  have hr : q • r = 0 := hq ▸ addOrderOf_nsmul_eq_zero r
  simp only [boxCharErrorA, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  · rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have he : ∀ χ : QChar (q : 𝓞 K7),
        boxCoefA (liftWave r q) χ * ((wt x : ℂ) * qCharEval χ x * boxKernelA a X h x) =
        (wt x : ℂ) * (boxCoefA (liftWave r q) χ * χ (qModMk _ x)) * boxKernelA a X h x :=
      fun χ => by rw [qCharEval]; ring
    simp_rw [he, ← Finset.sum_mul, ← Finset.mul_sum, sum_boxCoefA hd, liftWave_mk hr,
      isUnit_qModMk_iff]
    split <;> simp
  · rw [boxCoefA_one hd]
    have hram : unitMean (liftWave r q) = ram r := by rw [ram, hq]
    rw [hram]
    ring

private lemma boxA_bad_ident (a : 𝓞 K7) (X : ℕ) (κ : ℝ) (d : 𝓞 K7) :
    ((∑ x ∈ (boxA a X).filter (fun x => ¬ IsCoprime x d), wt x * bumpA a X x : ℝ) : ℂ) =
      boxCharErrorA a X 0 κ (1 : QChar (1 : 𝓞 K7)) - boxCharErrorA a X 0 κ (1 : QChar d) := by
  simp only [boxCharErrorA, ↓reduceIte, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
    boxKernelA, wave_zero_left, mul_one, Complex.ofReal_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [qCharEval_one_apply, qCharEval_one_apply]
  by_cases hx : IsCoprime x d <;> simp [hx, isCoprime_one_right]

private lemma boxA_bad_bound (a : 𝓞 K7) (X : ℕ) (κ : ℝ) (d : 𝓞 K7)
    {E : ℝ} (hone : ‖boxCharErrorA a X 0 κ (1 : QChar (1 : 𝓞 K7))‖ ≤ E)
    (hd : ‖boxCharErrorA a X 0 κ (1 : QChar d)‖ ≤ E) :
    (∑ x ∈ (boxA a X).filter (fun x => ¬ IsCoprime x d), wt x * bumpA a X x) ≤ 2 * E := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, boxA_bad_ident a X κ d, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hone hd)

/-- Finite Fourier major-arc reduction for `boxA a X`. -/
lemma box_major_reductionA (a : 𝓞 K7) (X : ℕ) (r h : Fr K7) (κ : ℝ) {q : ℕ}
    (hq : addOrderOf r = q) (hq0 : 0 < q) {E : ℝ} (hE : 0 ≤ E)
    (hχ : ∀ χ : QChar (q : 𝓞 K7), ‖boxCharErrorA a X h κ χ‖ ≤ E)
    (hone : ‖boxCharErrorA a X 0 κ (1 : QChar (1 : 𝓞 K7))‖ ≤ E)
    (hzero : ‖boxCharErrorA a X 0 κ (1 : QChar (q : 𝓞 K7))‖ ≤ E) :
    ‖vSumA a X (r + h) - (κ : ℂ) * ram r * uSumA a X h‖ ≤
      ((q : ℝ) ^ deg K7 + 2) * E := by
  have hd : (q : 𝓞 K7) ≠ 0 := by exact_mod_cast hq0.ne'
  let _ := fintypeQChar hd
  let f : 𝓞 K7 → ℂ := fun x => (wt x : ℂ) * wave r x * boxKernelA a X h x
  have he : vSumA a X (r + h) = ∑ x ∈ boxA a X, f x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [f, boxKernelA]
    rw [wave_add_left, Complex.ofReal_mul]
    ring
  rw [he, ← Finset.sum_filter_add_sum_filter_not (boxA a X)
    (fun x => IsCoprime x (q : 𝓞 K7)) f, add_sub_right_comm, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · change ‖(∑ x ∈ (boxA a X).filter (fun x => IsCoprime x (q : 𝓞 K7)),
        (wt x : ℂ) * wave r x * boxKernelA a X h x) - _‖ ≤ _
    rw [← boxCharA_decomp a X r h κ hq hd]
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ χ : QChar (q : 𝓞 K7),
        ‖boxCoefA (liftWave r q) χ * boxCharErrorA a X h κ χ‖ ≤ E := by
      intro χ
      rw [norm_mul]
      exact (mul_le_mul (norm_boxCoefA_le hd (norm_liftWave r q) χ) (hχ χ)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul E)
    refine (Finset.sum_le_sum (s := Finset.univ) fun χ _ => hb χ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_qChar_eq_qTotient hd]
    have ht := qTotient_le_nrm hd
    rw [nrm_natCast] at ht
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hE
  · refine le_trans ?_ (boxA_bad_bound a X κ (q : 𝓞 K7) hone hzero)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have hw : 0 ≤ wt x := vm_nonneg _
    rw [show f x = (wt x : ℂ) * wave r x * boxKernelA a X h x from rfl,
      norm_mul, norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hw, boxKernelA, norm_mul, norm_wave, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (bumpA_nonneg a X x)]

/-! ### Prime-power removal on `boxA a X` -/

private lemma prime_spanI_iff7 {x : 𝓞 K7} : Prime (spanI x) ↔ Prime x := by
  by_cases hx : x = 0
  · rw [spanI_eq_zero.mpr hx, hx]
    exact ⟨fun h => (h.ne_zero rfl).elim, fun h => (h.ne_zero rfl).elim⟩
  · exact (Ideal.prime_iff_isPrime (show spanI x ≠ 0 from mt spanI_eq_zero.mp hx)).trans
      (Ideal.span_singleton_prime hx)

private lemma pwt_eq_wt_of_prime7 {x : 𝓞 K7} (hx : Prime x) : pwt x = wt x := by
  rw [pwt, ite_eq_left hx, wt, vm_prime (prime_spanI_iff7.mpr hx), absNorm_spanI]

private lemma abs_pwt_sub_wt7 (x : 𝓞 K7) : |pwt x - wt x| ≤ Real.log (nrm x : ℝ) := by
  by_cases hx : Prime x
  · rw [pwt_eq_wt_of_prime7 hx, sub_self, abs_zero]
    exact Real.log_natCast_nonneg _
  · rw [pwt, ite_eq_right hx, zero_sub, abs_neg, wt, abs_of_nonneg (vm_nonneg _)]
    exact (vm_le_log_absNorm _).trans_eq (by rw [absNorm_spanI])

private lemma proper_power_of_pwt_ne_wt7 {x : 𝓞 K7} (hx : pwt x ≠ wt x) {Y : ℕ}
    (hn : nrm x ≤ Y) :
    ∃ (P : Ideal (𝓞 K7)) (k : ℕ), Prime P ∧ 2 ≤ k ∧
      P ∈ idealBall K7 Y.sqrt ∧ k ≤ Nat.log 2 Y ∧ P ^ k = spanI x := by
  have hp : ¬ Prime x := fun h => hx (pwt_eq_wt_of_prime7 h)
  have hpow : IsPrimePow (spanI x) := by
    by_contra h
    apply hx
    rw [pwt, ite_eq_right hp, wt, vm, dite_eq_right h]
  obtain ⟨P, k, hP, hk, he⟩ := hpow
  have hk2 : 2 ≤ k := by
    have hne : k ≠ 1 := by
      rintro rfl
      rw [pow_one] at he
      exact hp (prime_spanI_iff7.mp (he ▸ hP))
    omega
  have hp2 := two_le_absNorm_of_prime hP
  have hpn : Ideal.absNorm P ^ k ≤ Y := by
    rw [← map_pow, he, absNorm_spanI]
    exact hn
  refine ⟨P, k, hP, hk2, mem_idealBall.mpr ⟨hP.ne_zero, ?_⟩, ?_, he⟩
  · rw [Nat.le_sqrt, ← sq]
    exact (Nat.pow_le_pow_right (absNorm_pos hP.ne_zero) hk2).trans hpn
  · exact Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp2 k).trans hpn)

private lemma card_power_support_natA {a : 𝓞 K7} {X Y M : ℕ}
    (hf : ∀ I : Ideal (𝓞 K7), ((boxA a X).filter fun x => spanI x = I).card ≤ M)
    (hn : ∀ x ∈ boxA a X, nrm x ≤ Y) :
    ((boxA a X).filter fun x => pwt x ≠ wt x).card ≤
      ((idealBall K7 Y.sqrt).card * (Nat.log 2 Y + 1)) * M := by
  let s := (boxA a X).filter fun x => pwt x ≠ wt x
  let T := ((idealBall K7 Y.sqrt) ×ˢ Finset.range (Nat.log 2 Y + 1)).image
    (fun p => p.1 ^ p.2)
  have hmap : Set.MapsTo spanI (s : Set (𝓞 K7)) (T : Set (Ideal (𝓞 K7))) := by
    intro x hx
    obtain ⟨hx', hd⟩ := Finset.mem_filter.mp hx
    obtain ⟨P, k, _, _, hP, hk, he⟩ := proper_power_of_pwt_ne_wt7 hd (hn x hx')
    exact Finset.mem_image.mpr ⟨(P, k), Finset.mem_product.mpr
      ⟨hP, Finset.mem_range.mpr (Nat.lt_succ_of_le hk)⟩, he⟩
  have hT : T.card ≤ (idealBall K7 Y.sqrt).card * (Nat.log 2 Y + 1) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
  calc
    s.card = ∑ I ∈ T, (s.filter fun x => spanI x = I).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _ ∈ T, M := by
      refine Finset.sum_le_sum (fun I _ => le_trans (Finset.card_le_card ?_) (hf I))
      intro x hx
      obtain ⟨hx', he⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx').1, he⟩
    _ = T.card * M := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right M hT

private lemma card_power_supportA {a : 𝓞 K7} (ha : ∀ v, geoConst K7 + 1 ≤ realVal a v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Y : ℕ), 0 < X → (∀ x ∈ boxA a X, nrm x ≤ Y) →
      (((boxA a X).filter fun x => pwt x ≠ wt x).card : ℝ) ≤
        C * Real.sqrt (Y : ℝ) * ((Nat.log 2 Y : ℝ) + 1) := by
  obtain ⟨M, hM⟩ := card_boxA_fiber_le ha
  obtain ⟨D, hD, hball⟩ := card_idealBall_le K7
  refine ⟨D * M, by positivity, fun X Y hX hn => ?_⟩
  have hs : (Y.sqrt : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast Nat.sqrt_le Y
  have hb := (hball Y.sqrt).trans (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hD))
  calc
    _ ≤ (((idealBall K7 Y.sqrt).card : ℝ) * ((Nat.log 2 Y : ℝ) + 1)) * (M : ℝ) := by
      exact_mod_cast card_power_support_natA (hM X hX) hn
    _ ≤ (D * Real.sqrt (Y : ℝ) * ((Nat.log 2 Y : ℝ) + 1)) * (M : ℝ) := by gcongr
    _ = _ := by ring

private lemma norm_sum_power_supportA (a : 𝓞 K7) (X : ℕ) (t : Fr K7) {L : ℝ}
    (h : ∀ x ∈ boxA a X, Real.log (nrm x : ℝ) ≤ L) :
    ‖pSumA a X t - vSumA a X t‖ ≤
      (((boxA a X).filter fun x => pwt x ≠ wt x).card : ℝ) * L := by
  let f (x : 𝓞 K7) := ((pwt x * bumpA a X x : ℝ) : ℂ) * wave t x -
    ((wt x * bumpA a X x : ℝ) : ℂ) * wave t x
  let s := (boxA a X).filter fun x => pwt x ≠ wt x
  have he : pSumA a X t - vSumA a X t = ∑ x ∈ s, f x := by
    rw [pSumA, vSumA, expSumA, expSumA, ← Finset.sum_sub_distrib]
    apply Eq.symm
    apply Finset.sum_filter_of_ne
    intro x _ hx hxe
    exact hx (by simp [f, hxe])
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro x hx
  have hxx := (Finset.mem_filter.mp hx).1
  dsimp only [f]
  rw [← sub_mul, ← Complex.ofReal_sub, ← sub_mul, norm_mul, norm_wave, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (bumpA_nonneg _ _ _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (bumpA_le_one _ _ _)).trans
    ((abs_pwt_sub_wt7 x).trans (h x hxx))

private lemma root_log_absorption7 (B : ℕ) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * Real.sqrt ((X : ℝ) ^ deg K7) * Real.log (X : ℝ) ^ 5 ≤
      skipBound K7 B X := by
  have hd : 0 < (deg K7 : ℝ) := by exact_mod_cast deg_pos K7
  have h := ((isLittleO_log_rpow_rpow_atTop ((5 + B : ℕ) : ℝ)
    (show 0 < (deg K7 : ℝ) * (1 / 2) by positivity)).const_mul_left C).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, Minor.log_ge 1] with X hx hlog
  change ‖C * Real.log (X : ℝ) ^ ((5 + B : ℕ) : ℝ)‖ ≤
    1 * ‖(X : ℝ) ^ ((deg K7 : ℝ) * (1 / 2))‖ at hx
  rw [Real.rpow_natCast, Real.rpow_natCast_mul (by positivity), ← Real.sqrt_eq_rpow, one_mul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs] at hx
  have hL := zero_lt_one.trans_le hlog
  apply (le_div_iff₀ (pow_pos hL B)).mpr
  calc
    _ = Real.sqrt ((X : ℝ) ^ deg K7) * (C * Real.log (X : ℝ) ^ (5 + B)) := by
      rw [pow_add]; ring
    _ ≤ Real.sqrt ((X : ℝ) ^ deg K7) * Real.sqrt ((X : ℝ) ^ deg K7) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (by positivity)

/-- Uniform replacement of `vSumA a` by `pSumA a` on any totally-positive box `boxA a X`. -/
theorem prime_power_estimateA {a : 𝓞 K7} (ha : ∀ v, geoConst K7 + 1 ≤ realVal a v) :
    PrimePowerBoundA a := by
  intro B
  let H := (‖emb a‖ + geoConst K7) ^ deg K7
  have hH : 1 ≤ H :=
    one_le_pow₀ ((one_le_geoConst K7).trans (le_add_of_nonneg_left (norm_nonneg _)))
  obtain ⟨C, hC, hs⟩ := card_power_supportA ha
  filter_upwards [eventually_gt_atTop 0, Minor.log_bound (deg K7) hH,
    Minor.dyadic_count (deg K7) hH, root_log_absorption7 B (C * Real.sqrt H)]
    with X hX hlog hdyad hroot
  let Y := ⌊H * (X : ℝ) ^ deg K7⌋₊
  have hY : (Y : ℝ) ≤ H * (X : ℝ) ^ deg K7 := Nat.floor_le (by positivity)
  have hn (x : 𝓞 K7) (hx : x ∈ boxA a X) : nrm x ≤ Y := by
    apply Nat.le_floor
    unfold H
    rw [← mul_pow]
    exact (nrm_boxA_bounds ha hx).2
  have hL (x : 𝓞 K7) (hx : x ∈ boxA a X) :
      Real.log (nrm x : ℝ) ≤ Real.log (X : ℝ) ^ 2 :=
    (le_add_of_nonneg_left zero_le_one).trans (hlog _ ((Nat.cast_le.mpr (hn x hx)).trans hY))
  have hY' : Real.sqrt (Y : ℝ) ≤ Real.sqrt H * Real.sqrt ((X : ℝ) ^ deg K7) := by
    rw [← Real.sqrt_mul (zero_le_one.trans hH)]
    exact Real.sqrt_le_sqrt hY
  intro t
  refine (norm_sum_power_supportA a X t hL).trans ?_
  calc
    _ ≤ C * Real.sqrt (Y : ℝ) * ((Nat.log 2 Y : ℝ) + 1) * Real.log (X : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (hs X Y hX hn) (sq_nonneg _)
    _ ≤ C * (Real.sqrt H * Real.sqrt ((X : ℝ) ^ deg K7)) *
        Real.log (X : ℝ) ^ 3 * Real.log (X : ℝ) ^ 2 := by
      have hYlog := hdyad Y hY
      gcongr
    _ = C * Real.sqrt H * Real.sqrt ((X : ℝ) ^ deg K7) * Real.log (X : ℝ) ^ 5 := by ring
    _ ≤ _ := hroot

end Shanks7
end

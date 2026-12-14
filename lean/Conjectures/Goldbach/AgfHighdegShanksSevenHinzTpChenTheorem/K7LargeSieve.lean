import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart4
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.Field
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Primary
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7EmbBox
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Characters
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7AddSieve

/-
Adapted from Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2LargeSieve
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! 3D Multiplicative Large Sieve on `𝓞 K7 = ℤ[θ]` in Shanks's simplest cubic field `K7`:
combines the primitive Gauss-sum conversion from `K7Characters` with 3D Diophantine frequency
separation across the three real places and the 3D Gallagher-Sobolev additive large sieve
from `K7AddSieve`. -/

open NumberField Finset CMGold
open scoped BigOperators Classical

noncomputable section

namespace Shanks7

/-! ### Part 1: Primitive character sums and unit residue representatives -/

/-- Sum of squared character sums over all primitive characters mod `d` (`0` if `d = 0`). -/
def kPrimCharSum (d : 𝓞 K7) (s : Finset (𝓞 K7)) (b : 𝓞 K7 → ℂ) : ℝ :=
  if hd : d = 0 then 0
  else
    letI : Fintype (QChar d) := fintypeQChar hd
    ∑ χ ∈ (Finset.univ : Finset (QChar d)).filter qIsPrimitive,
      ‖∑ n ∈ s, b n * qCharEval χ n‖ ^ 2

/-- Canonical `Fintype` on `Units (QMod d)` for nonzero `d`. -/
abbrev fintypeQModUnits {d : 𝓞 K7} (hd : d ≠ 0) : Fintype (Units (QMod d)) := by
  haveI : Finite (QMod d) := finite_qMod hd
  exact Fintype.ofFinite _

/-- Canonical lift of each unit residue class in `QMod d` to a representative in `𝓞 K7`. -/
def kUnitReps (d : 𝓞 K7) : Finset (𝓞 K7) :=
  if hd : d = 0 then ∅
  else
    (@Finset.univ (Units (QMod d)) (fintypeQModUnits hd)).image
      (fun u : Units (QMod d) => Classical.choose (qModMk_surjective d u.val))

lemma isCoprime_of_mem_kUnitReps {d r : 𝓞 K7} (hr : r ∈ kUnitReps d) :
    IsCoprime r d := by
  unfold kUnitReps at hr
  split_ifs at hr with hd
  · exact absurd hr (notMem_empty _)
  · rcases mem_image.1 hr with ⟨u, _, rfl⟩
    rw [← isUnit_qModMk_iff, Classical.choose_spec (qModMk_surjective d u.val)]
    exact u.isUnit

lemma kUnitReps_inj {d r1 r2 : 𝓞 K7} (h1 : r1 ∈ kUnitReps d) (h2 : r2 ∈ kUnitReps d)
    (hmod : qModMk d r1 = qModMk d r2) : r1 = r2 := by
  unfold kUnitReps at h1 h2
  split_ifs at h1 h2 with hd
  · exact absurd h1 (notMem_empty _)
  · rcases mem_image.1 h1 with ⟨u1, _, rfl⟩
    rcases mem_image.1 h2 with ⟨u2, _, rfl⟩
    rw [Classical.choose_spec (qModMk_surjective d u1.val),
      Classical.choose_spec (qModMk_surjective d u2.val)] at hmod
    have hu : u1 = u2 := Units.ext hmod
    subst hu
    rfl

lemma kPrimCharSum_le_kUnitReps {d : 𝓞 K7} (hd : d ≠ 0)
    (s : Finset (𝓞 K7)) (b : 𝓞 K7 → ℂ) :
    ((nrm d : ℝ) / (kPhi d : ℝ)) * kPrimCharSum d s b ≤
      ∑ r ∈ kUnitReps d, ‖∑ n ∈ s, b n * kAddChar d (qModMk d r * qModMk d n)‖ ^ 2 := by
  rw [← qTotient_eq_kPhi hd]
  unfold kPrimCharSum kUnitReps
  rw [dite_eq_right hd, dite_eq_right hd]
  have hconv :=
    @sum_primitive_norm_sq_le_additive d hd (fintypeQMod hd) (fintypeQChar hd) s b
  refine hconv.trans (le_of_eq ?_)
  have himg :
      ∑ r ∈ (@Finset.univ (Units (QMod d)) (fintypeQModUnits hd)).image
          (fun u : Units (QMod d) => Classical.choose (qModMk_surjective d u.val)),
        ‖∑ n ∈ s, b n * kAddChar d (qModMk d r * qModMk d n)‖ ^ 2 =
      ∑ u ∈ @Finset.univ (Units (QMod d)) (fintypeQModUnits hd),
        ‖∑ n ∈ s, b n * kAddChar d (u.val * qModMk d n)‖ ^ 2 := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Classical.choose_spec (qModMk_surjective d u.val)]
    · intro u1 _ u2 _ heq
      dsimp only at heq
      have h1 := Classical.choose_spec (qModMk_surjective d u1.val)
      have h2 := Classical.choose_spec (qModMk_surjective d u2.val)
      exact Units.ext (by rw [← h1, ← h2, heq])
  rw [himg]
  let _ : Fintype (QMod d) := fintypeQMod hd
  symm
  refine Finset.sum_nbij (fun u : Units (QMod d) => u.val) ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_filter.2 ⟨@Finset.mem_univ _ (fintypeQMod hd) u.val, u.isUnit⟩
  · intro u1 _ u2 _ h; exact Units.ext h
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter] at ha
    exact ⟨ha.2.unit, Finset.mem_coe.2 (@Finset.mem_univ _ (fintypeQModUnits hd) _),
      ha.2.unit_spec⟩
  · intro _ _; rfl

/-! ### Part 2: Power-basis coordinate bounds from archimedean embedding bounds -/

private lemma abs_mul3_le {u v w A B C : ℝ}
    (hu : |u| ≤ A) (hv : |v| ≤ B) (hw : |w| ≤ C) :
    |u * v * w| ≤ A * B * C := by
  have hA : 0 ≤ A := (abs_nonneg _).trans hu
  have hB : 0 ≤ B := (abs_nonneg _).trans hv
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul hu hv (abs_nonneg _) hA) hw (abs_nonneg _) (mul_nonneg hA hB)

private lemma abs_lin3_le {k0 k1 k2 y0 y1 y2 B0 B1 B2 R : ℝ}
    (hk0 : |k0| ≤ B0) (hk1 : |k1| ≤ B1) (hk2 : |k2| ≤ B2)
    (hy0 : |y0| ≤ R) (hy1 : |y1| ≤ R) (hy2 : |y2| ≤ R) :
    |k0 * y0 + k1 * y1 + k2 * y2| ≤ (B0 + B1 + B2) * R := by
  have h0 : |k0 * y0| ≤ B0 * R := by
    rw [abs_mul]; exact mul_le_mul hk0 hy0 (abs_nonneg _) ((abs_nonneg _).trans hk0)
  have h1 : |k1 * y1| ≤ B1 * R := by
    rw [abs_mul]; exact mul_le_mul hk1 hy1 (abs_nonneg _) ((abs_nonneg _).trans hk1)
  have h2 : |k2 * y2| ≤ B2 * R := by
    rw [abs_mul]; exact mul_le_mul hk2 hy2 (abs_nonneg _) ((abs_nonneg _).trans hk2)
  have ha := abs_add_le (k0 * y0 + k1 * y1) (k2 * y2)
  have hb := abs_add_le (k0 * y0) (k1 * y1)
  linarith

/-- Explicit Cramer-Vandermonde bound: if `|realVal x v| ≤ R` at all three real places,
then every integer coordinate `vecOfO7 x j` in `{1, θ, θ^2}` has `|vecOfO7 x j| ≤ 4 * R`. -/
lemma abs_vecOfO7_le_of_abs_realVal_le {x : 𝓞 K7} {R : ℝ}
    (hx : ∀ v : InfinitePlace K7, |realVal x v| ≤ R) (j : Fin 3) :
    |(vecOfO7 x j : ℝ)| ≤ 4 * R := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hx (placeOfFin 0))
  let a : ℝ := (vecOfO7 x 0 : ℝ)
  let b : ℝ := (vecOfO7 x 1 : ℝ)
  let c : ℝ := (vecOfO7 x 2 : ℝ)
  let y0 : ℝ := realVal x (placeOfFin 0)
  let y1 : ℝ := realVal x (placeOfFin 1)
  let y2 : ℝ := realVal x (placeOfFin 2)
  have hy0_le : |y0| ≤ R := hx (placeOfFin 0)
  have hy1_le : |y1| ≤ R := hx (placeOfFin 1)
  have hy2_le : |y2| ≤ R := hx (placeOfFin 2)
  have hy0 : y0 = a + b * r1 + c * r1 ^ 2 := by
    have h := (vandEquiv7_vecOfO7 x 0).symm
    rwa [vandEquiv7_apply, embR_θ7_0] at h
  have hy1 : y1 = a + b * r2 + c * r2 ^ 2 := by
    have h := (vandEquiv7_vecOfO7 x 1).symm
    rwa [vandEquiv7_apply, embR_θ7_1] at h
  have hy2 : y2 = a + b * r3 + c * r3 ^ 2 := by
    have h := (vandEquiv7_vecOfO7 x 2).symm
    rwa [vandEquiv7_apply, embR_θ7_2] at h
  have hdet : (r2 - r1) * (r3 - r1) * (r3 - r2) = -7 :=
    vandMat7_det_eq.symm.trans vandMat7_det
  have hr1 := r1_bounds
  have hr2 := r2_bounds
  have hr3 := r3_bounds
  have hr1_abs : |r1| ≤ 2 := abs_le.2 ⟨by linarith [hr1.1], hr1.2.le⟩
  have hr2_abs : |r2| ≤ 1 := abs_le.2 ⟨hr2.1.le, by linarith [hr2.2]⟩
  have hr3_abs : |r3| ≤ 2 := abs_le.2 ⟨hr3.1.le, by linarith [hr3.2]⟩
  have hd32 : |r3 - r2| ≤ 2 := abs_le.2 ⟨by linarith [hr3.1, hr2.2], by linarith [hr3.2, hr2.1]⟩
  have hd13 : |r1 - r3| ≤ 4 := abs_le.2 ⟨by linarith [hr1.1, hr3.2], by linarith [hr1.2, hr3.1]⟩
  have hd21 : |r2 - r1| ≤ 3 := abs_le.2 ⟨by linarith [hr2.1, hr1.2], by linarith [hr2.2, hr1.1]⟩
  fin_cases j
  · change |a| ≤ 4 * R
    have hid : -7 * a = (r2 * r3 * (r3 - r2)) * y0 + (r3 * r1 * (r1 - r3)) * y1 +
        (r1 * r2 * (r2 - r1)) * y2 := by
      rw [hy0, hy1, hy2]; linear_combination -a * hdet
    have hk0 : |r2 * r3 * (r3 - r2)| ≤ 4 :=
      (abs_mul3_le hr2_abs hr3_abs hd32).trans_eq (by norm_num)
    have hk1 : |r3 * r1 * (r1 - r3)| ≤ 16 :=
      (abs_mul3_le hr3_abs hr1_abs hd13).trans_eq (by norm_num)
    have hk2 : |r1 * r2 * (r2 - r1)| ≤ 6 :=
      (abs_mul3_le hr1_abs hr2_abs hd21).trans_eq (by norm_num)
    have hbnd : |-7 * a| ≤ (4 + 16 + 6) * R := by
      rw [hid]; exact abs_lin3_le hk0 hk1 hk2 hy0_le hy1_le hy2_le
    have h7 : 7 * |a| = |-7 * a| := by rw [abs_mul]; norm_num
    linarith
  · change |b| ≤ 4 * R
    have hid : -7 * b = -(r3 ^ 2 - r2 ^ 2) * y0 + -(r1 ^ 2 - r3 ^ 2) * y1 +
        -(r2 ^ 2 - r1 ^ 2) * y2 := by
      rw [hy0, hy1, hy2]; linear_combination -b * hdet
    have hs1 : 0 ≤ r1 ^ 2 ∧ r1 ^ 2 ≤ 4 := ⟨sq_nonneg _, by nlinarith [hr1.1, hr1.2]⟩
    have hs2 : 0 ≤ r2 ^ 2 ∧ r2 ^ 2 ≤ 4 := ⟨sq_nonneg _, by nlinarith [hr2.1, hr2.2]⟩
    have hs3 : 0 ≤ r3 ^ 2 ∧ r3 ^ 2 ≤ 4 := ⟨sq_nonneg _, by nlinarith [hr3.1, hr3.2]⟩
    have hk0 : |-(r3 ^ 2 - r2 ^ 2)| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have hk1 : |-(r1 ^ 2 - r3 ^ 2)| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have hk2 : |-(r2 ^ 2 - r1 ^ 2)| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have hbnd : |-7 * b| ≤ (4 + 4 + 4) * R := by
      rw [hid]; exact abs_lin3_le hk0 hk1 hk2 hy0_le hy1_le hy2_le
    have h7 : 7 * |b| = |-7 * b| := by rw [abs_mul]; norm_num
    linarith
  · change |c| ≤ 4 * R
    have hid : -7 * c = (r3 - r2) * y0 + (r1 - r3) * y1 + (r2 - r1) * y2 := by
      rw [hy0, hy1, hy2]; linear_combination -c * hdet
    have hbnd : |-7 * c| ≤ (2 + 4 + 3) * R := by
      rw [hid]; exact abs_lin3_le hd32 hd13 hd21 hy0_le hy1_le hy2_le
    have h7 : 7 * |c| = |-7 * c| := by rw [abs_mul]; norm_num
    linarith

/-! ### Part 3: Trace-dual frequency map and 3D Diophantine torus separation -/

private def kDualVec (y : 𝓞 K7) (j : Fin 3) : ℤ :=
  if j = 0 then kLam y else if j = 1 then kLam (y * θ7O) else kLam (y * θ7O ^ 2)

private def kFreqPts (p : 𝓞 K7 × 𝓞 K7) (j : Fin 3) : ℝ :=
  (kDualVec (p.2 * kDt p.1) j : ℝ) / (nrm p.1 : ℝ)

private def kDualToEmb (w : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (-2 * w 0 + w 1 + w 2) + (w 0 + w 1) * embR i θ7 + w 0 * (embR i θ7) ^ 2

private def kIntDualElem (m : Fin 3 → ℤ) : 𝓞 K7 :=
  mkO7 (-2 * m 0 + m 1 + m 2) (m 0 + m 1) (m 0)

private lemma kDualToEmb_sub_sub (u v z : Fin 3 → ℝ) (i : Fin 3) :
    kDualToEmb (fun j => u j - v j - z j) i =
      kDualToEmb u i - kDualToEmb v i - kDualToEmb z i := by
  unfold kDualToEmb
  ring

private lemma kDualToEmb_kDualVec (y : 𝓞 K7) (i : Fin 3) :
    kDualToEmb (fun j => (kDualVec y j : ℝ)) i = realVal y (placeOfFin i) := by
  conv_rhs => rw [← mkO7_kVec y, realVal_placeOfFin, embR_mkO7]
  have h0 : kDualVec y 0 = kVec y 2 := rfl
  have h1 : kDualVec y 1 = kVec y 1 - kVec y 2 := kLam_mul_θ7O y
  have h2 : kDualVec y 2 = kVec y 0 - kVec y 1 + 3 * kVec y 2 := kLam_mul_θ7O_sq y
  unfold kDualToEmb
  dsimp only
  rw [h0, h1, h2]
  push_cast
  ring

private lemma kDualToEmb_kFreqPts {d : 𝓞 K7} (hd : d ≠ 0) (r : 𝓞 K7) (i : Fin 3) :
    kDualToEmb (kFreqPts (d, r)) i =
      realVal r (placeOfFin i) / realVal d (placeOfFin i) := by
  have hhom : kDualToEmb (kFreqPts (d, r)) i =
      kDualToEmb (fun j => (kDualVec (r * kDt d) j : ℝ)) i / (nrm d : ℝ) := by
    unfold kDualToEmb kFreqPts
    ring
  rw [hhom, kDualToEmb_kDualVec, realVal_mul]
  have hdt : realVal d (placeOfFin i) * realVal (kDt d) (placeOfFin i) = (nrm d : ℝ) := by
    have h := congrArg (fun z => realVal z (placeOfFin i)) (mul_kDt d)
    rwa [realVal_mul, realVal_natCast] at h
  have hN_ne : (nrm d : ℝ) ≠ 0 := by
    exact_mod_cast ((nrm_pos_iff d).2 hd).ne'
  have hkDt_ne : realVal (kDt d) (placeOfFin i) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdt
    exact hN_ne hdt.symm
  rw [← hdt]
  exact mul_div_mul_right _ _ hkDt_ne

private lemma kDualToEmb_intVec (m : Fin 3 → ℤ) (i : Fin 3) :
    kDualToEmb (fun j => (m j : ℝ)) i = realVal (kIntDualElem m) (placeOfFin i) := by
  rw [kIntDualElem, realVal_placeOfFin, embR_mkO7]
  unfold kDualToEmb
  push_cast
  ring

private lemma abs_kDualToEmb_lt {w : Fin 3 → ℝ} {η : ℝ} (hη : 0 < η)
    (hw : ∀ j : Fin 3, |w j| < η) (i : Fin 3) :
    |kDualToEmb w i| < 12 * η := by
  have hr : |embR i θ7| ≤ 2 := by
    fin_cases i
    · change |embR 0 θ7| ≤ 2
      rw [embR_θ7_0, abs_le]; exact ⟨by linarith [r1_bounds.1], r1_bounds.2.le⟩
    · change |embR 1 θ7| ≤ 2
      rw [embR_θ7_1, abs_le]; exact ⟨by linarith [r2_bounds.1], by linarith [r2_bounds.2]⟩
    · change |embR 2 θ7| ≤ 2
      rw [embR_θ7_2, abs_le]; exact ⟨r3_bounds.1.le, by linarith [r3_bounds.2]⟩
  obtain ⟨hr_lo, hr_hi⟩ := abs_le.1 hr
  have hsq : (embR i θ7) ^ 2 ≤ 4 := by nlinarith
  have hc0 : |(embR i θ7) ^ 2 + embR i θ7 - 2| ≤ 8 :=
    abs_le.2 ⟨by nlinarith [sq_nonneg (embR i θ7)], by linarith⟩
  have hc1 : |embR i θ7 + 1| ≤ 3 := abs_le.2 ⟨by linarith, by linarith⟩
  have heq : kDualToEmb w i =
      w 0 * ((embR i θ7) ^ 2 + embR i θ7 - 2) + w 1 * (embR i θ7 + 1) + w 2 := by
    unfold kDualToEmb; ring
  rw [heq]
  have ht0 : |w 0 * ((embR i θ7) ^ 2 + embR i θ7 - 2)| ≤ η * 8 := by
    rw [abs_mul]; exact mul_le_mul (hw 0).le hc0 (abs_nonneg _) hη.le
  have ht1 : |w 1 * (embR i θ7 + 1)| ≤ η * 3 := by
    rw [abs_mul]; exact mul_le_mul (hw 1).le hc1 (abs_nonneg _) hη.le
  have ht2 : |w 2| < η := hw 2
  have ha := abs_add_le (w 0 * ((embR i θ7) ^ 2 + embR i θ7 - 2) + w 1 * (embR i θ7 + 1)) (w 2)
  have hb := abs_add_le (w 0 * ((embR i θ7) ^ 2 + embR i θ7 - 2)) (w 1 * (embR i θ7 + 1))
  linarith

private lemma prod3_abs_realVal (x : 𝓞 K7) :
    |realVal x (placeOfFin 0)| * |realVal x (placeOfFin 1)| * |realVal x (placeOfFin 2)| =
      (nrm x : ℝ) := by
  have h1 : (∏ i : Fin 3, |realVal x (placeOfFin i)|) =
      ∏ v : InfinitePlace K7, |realVal x v| :=
    Fintype.prod_bijective placeOfFin placeOfFin_bijective _ _ fun _ => rfl
  rw [← prod_abs_realVal x, ← h1, Fin.prod_univ_three]

private lemma mul3_lt_pow3 {x0 x1 x2 B : ℝ}
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (_h2 : 0 ≤ x2)
    (hx0 : x0 < B) (hx1 : x1 < B) (hx2 : x2 < B) :
    x0 * x1 * x2 < B ^ 3 := by
  have hB : 0 < B := lt_of_le_of_lt h0 hx0
  have h01 : x0 * x1 < B ^ 2 := by nlinarith
  have h01_nn : 0 ≤ x0 * x1 := mul_nonneg h0 h1
  have hB2 : 0 < B ^ 2 := sq_pos_of_pos hB
  nlinarith

/-! ### Part 4: 3D Multiplicative Large Sieve on boxes and primary norm balls -/

/-- Explicit multiplicative large sieve constant for archimedean embedding boxes in `𝓞 K7`. -/
def kLSBoxConst : ℝ := 1728 * addLSConst

lemma kLSBoxConst_pos : 0 < kLSBoxConst := by
  unfold kLSBoxConst
  exact mul_pos (by norm_num) addLSConst_pos

/-- 3D Multiplicative Large Sieve on archimedean boxes `|realVal n v| ≤ R` in `𝓞 K7`. -/
theorem shanks_large_sieve_box (L : ℕ) (hL : 1 ≤ L) (R : ℝ) (hR : 1 ≤ R)
    (s : Finset (𝓞 K7)) (hs : ∀ n ∈ s, ∀ v : InfinitePlace K7, |realVal n v| ≤ R)
    (b : 𝓞 K7 → ℂ) :
    ∑ d ∈ kPrimaryBall L, ((nrm d : ℝ) / (kPhi d : ℝ)) * kPrimCharSum d s b ≤
      kLSBoxConst * ((L : ℝ) ^ 2 + R ^ 3) * ∑ n ∈ s, ‖b n‖ ^ 2 := by
  let Pairs : Finset (𝓞 K7 × 𝓞 K7) :=
    (kPrimaryBall L).biUnion (fun d => (kUnitReps d).image (fun r => (d, r)))
  let sVec : Finset (Fin 3 → ℤ) := s.image vecOfO7
  let cVec : (Fin 3 → ℤ) → ℂ := fun m => b (mkO7 (m 0) (m 1) (m 2))
  have htrig_eq : ∀ d r : 𝓞 K7,
      tp3 sVec cVec (kFreqPts (d, r) 0) (kFreqPts (d, r) 1) (kFreqPts (d, r) 2) =
        ∑ n ∈ s, b n * kAddChar d (qModMk d r * qModMk d n) := by
    intro d r
    unfold tp3
    rw [Finset.sum_image (fun x _ y _ h => vecOfO7_injective h)]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [cVec]
    rw [mkO7_vecOfO7, ← map_mul, kAddChar_mk, kE]
    have hmul : r * n * kDt d =
        (vecOfO7 n 0 : 𝓞 K7) * (r * kDt d) +
        (vecOfO7 n 1 : 𝓞 K7) * (r * kDt d * θ7O) +
        (vecOfO7 n 2 : 𝓞 K7) * (r * kDt d * θ7O ^ 2) := by
      conv_lhs => rw [← mkO7_vecOfO7 n]
      unfold mkO7
      ring
    have hlam : (kLam (r * n * kDt d) : ℝ) / (nrm d : ℝ) =
        (vecOfO7 n 0 : ℝ) * kFreqPts (d, r) 0 +
        (vecOfO7 n 1 : ℝ) * kFreqPts (d, r) 1 +
        (vecOfO7 n 2 : ℝ) * kFreqPts (d, r) 2 := by
      have hf0 : kFreqPts (d, r) 0 = (kLam (r * kDt d) : ℝ) / (nrm d : ℝ) := rfl
      have hf1 : kFreqPts (d, r) 1 = (kLam (r * kDt d * θ7O) : ℝ) / (nrm d : ℝ) := rfl
      have hf2 : kFreqPts (d, r) 2 = (kLam (r * kDt d * θ7O ^ 2) : ℝ) / (nrm d : ℝ) := rfl
      rw [hmul, kLam_add, kLam_add, kLam_intCast_mul, kLam_intCast_mul, kLam_intCast_mul,
        hf0, hf1, hf2]
      push_cast
      ring
    rw [hlam]
  have hstep1 :
      ∑ d ∈ kPrimaryBall L, ((nrm d : ℝ) / (kPhi d : ℝ)) * kPrimCharSum d s b ≤
        ∑ p ∈ Pairs, ‖tp3 sVec cVec (kFreqPts p 0) (kFreqPts p 1) (kFreqPts p 2)‖ ^ 2 := by
    have hdisj : Set.PairwiseDisjoint (kPrimaryBall L : Set (𝓞 K7))
        (fun d => (kUnitReps d).image (fun r => (d, r))) := by
      intro d1 _ d2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rcases mem_image.1 hp1 with ⟨_, _, rfl⟩
      rcases mem_image.1 hp2 with ⟨_, _, h2⟩
      exact hne (congrArg Prod.fst h2).symm
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 hd).1
    rw [Finset.sum_image (fun r1 _ r2 _ h => congrArg Prod.snd h)]
    have hrew :
        ∑ r ∈ kUnitReps d,
          ‖tp3 sVec cVec (kFreqPts (d, r) 0) (kFreqPts (d, r) 1) (kFreqPts (d, r) 2)‖ ^ 2 =
        ∑ r ∈ kUnitReps d,
          ‖∑ n ∈ s, b n * kAddChar d (qModMk d r * qModMk d n)‖ ^ 2 :=
      Finset.sum_congr rfl fun r _ => by rw [htrig_eq]
    rw [hrew]
    exact kPrimCharSum_le_kUnitReps hd0 s b
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hrpow_pos : 0 < (L : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hLpos _
  have hrpow_ge1 : 1 ≤ (L : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hL1 (by norm_num)
  have hrpow_cube : ((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = (L : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast ((L : ℝ) ^ ((2 : ℝ) / 3)) 3,
      ← Real.rpow_mul hLpos.le,
      show ((2 : ℝ) / 3) * (3 : ℕ) = ((2 : ℕ) : ℝ) by push_cast; norm_num,
      Real.rpow_natCast]
  let η : ℝ := 1 / (12 * (L : ℝ) ^ ((2 : ℝ) / 3))
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 := by
    dsimp only [η]
    rw [div_le_one (by positivity)]
    linarith
  have h12η_cube : (12 * η) ^ 3 = 1 / (L : ℝ) ^ 2 := by
    dsimp only [η]
    have hne : (L : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := hrpow_pos.ne'
    calc (12 * (1 / (12 * (L : ℝ) ^ ((2 : ℝ) / 3)))) ^ 3
        = (1 / (L : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 := by congr 1; field_simp [hne]
      _ = 1 / ((L : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 := one_div_pow _ 3
      _ = 1 / (L : ℝ) ^ 2 := by rw [hrpow_cube]
  have hsep : ∀ p1 ∈ Pairs, ∀ p2 ∈ Pairs, p1 ≠ p2 → ∀ m : Fin 3 → ℤ,
      ∃ j : Fin 3, η ≤ |kFreqPts p1 j - kFreqPts p2 j - (m j : ℝ)| := by
    intro p1 hp1 p2 hp2 hne m
    rcases mem_biUnion.1 hp1 with ⟨d1, hd1, hp1'⟩
    rcases mem_image.1 hp1' with ⟨r1', hr1, rfl⟩
    rcases mem_biUnion.1 hp2 with ⟨d2, hd2, hp2'⟩
    rcases mem_image.1 hp2' with ⟨r2', hr2, rfl⟩
    have hd1_prim := (mem_kPrimaryBall.1 hd1).1
    have hd1_le := (mem_kPrimaryBall.1 hd1).2
    have hd2_prim := (mem_kPrimaryBall.1 hd2).1
    have hd2_le := (mem_kPrimaryBall.1 hd2).2
    have hd1_ne : d1 ≠ 0 := isPrimary_ne_zero hd1_prim
    have hd2_ne : d2 ≠ 0 := isPrimary_ne_zero hd2_prim
    have hr1_cop : IsCoprime r1' d1 := isCoprime_of_mem_kUnitReps hr1
    have hr2_cop : IsCoprime r2' d2 := isCoprime_of_mem_kUnitReps hr2
    let qm : 𝓞 K7 := kIntDualElem m
    let num : 𝓞 K7 := r1' * d2 - r2' * d1 - qm * d1 * d2
    have hnum_ne : num ≠ 0 := by
      intro h0
      have hsub : r1' * d2 - r2' * d1 = qm * d1 * d2 := by linear_combination h0
      have hd1_dvd_d2 : d1 ∣ d2 := by
        have h1 : d1 ∣ r1' * d2 := ⟨r2' + qm * d2, by linear_combination hsub⟩
        exact hr1_cop.symm.dvd_of_dvd_mul_left h1
      have hd2_dvd_d1 : d2 ∣ d1 := by
        have h1 : d2 ∣ r2' * d1 := ⟨r1' - qm * d1, by linear_combination -hsub⟩
        exact hr2_cop.symm.dvd_of_dvd_mul_left h1
      have hd_eq : d1 = d2 :=
        primary_unique hd1_prim hd2_prim (associated_of_dvd_dvd hd1_dvd_d2 hd2_dvd_d1)
      subst hd_eq
      have hmod_eq : qModMk d1 r1' = qModMk d1 r2' := by
        rw [qModMk_eq_iff]
        have hmul : d1 * (r1' - r2' - qm * d1) = 0 := by linear_combination h0
        have hsub0 : r1' - r2' - qm * d1 = 0 := (mul_eq_zero.1 hmul).resolve_left hd1_ne
        exact ⟨qm, by linear_combination hsub0⟩
      have hr_eq : r1' = r2' := kUnitReps_inj hr1 hr2 hmod_eq
      subst hr_eq
      exact hne rfl
    have hnum_nrm : (1 : ℝ) ≤ (nrm num : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt ((nrm_pos_iff num).2 hnum_ne))
    let w : Fin 3 → ℝ := fun j => kFreqPts (d1, r1') j - kFreqPts (d2, r2') j - (m j : ℝ)
    have hw_emb : ∀ i : Fin 3,
        kDualToEmb w i =
          realVal num (placeOfFin i) /
            (realVal d1 (placeOfFin i) * realVal d2 (placeOfFin i)) := by
      intro i
      have hd1_rv : realVal d1 (placeOfFin i) ≠ 0 := realVal_ne_zero hd1_ne (placeOfFin i)
      have hd2_rv : realVal d2 (placeOfFin i) ≠ 0 := realVal_ne_zero hd2_ne (placeOfFin i)
      dsimp only [w]
      rw [kDualToEmb_sub_sub, kDualToEmb_kFreqPts hd1_ne, kDualToEmb_kFreqPts hd2_ne,
        kDualToEmb_intVec]
      dsimp only [num, qm]
      rw [realVal_sub, realVal_sub, realVal_mul, realVal_mul, realVal_mul, realVal_mul]
      field_simp [hd1_rv, hd2_rv]
    have hprod_ge : 1 / (L : ℝ) ^ 2 ≤
        |kDualToEmb w 0| * |kDualToEmb w 1| * |kDualToEmb w 2| := by
      rw [hw_emb 0, hw_emb 1, hw_emb 2, abs_div, abs_div, abs_div,
        abs_mul, abs_mul, abs_mul]
      have hrew :
          (|realVal num (placeOfFin 0)| /
            (|realVal d1 (placeOfFin 0)| * |realVal d2 (placeOfFin 0)|)) *
          (|realVal num (placeOfFin 1)| /
            (|realVal d1 (placeOfFin 1)| * |realVal d2 (placeOfFin 1)|)) *
          (|realVal num (placeOfFin 2)| /
            (|realVal d1 (placeOfFin 2)| * |realVal d2 (placeOfFin 2)|)) =
          (|realVal num (placeOfFin 0)| * |realVal num (placeOfFin 1)| *
            |realVal num (placeOfFin 2)|) /
          ((|realVal d1 (placeOfFin 0)| * |realVal d1 (placeOfFin 1)| *
              |realVal d1 (placeOfFin 2)|) *
            (|realVal d2 (placeOfFin 0)| * |realVal d2 (placeOfFin 1)| *
              |realVal d2 (placeOfFin 2)|)) := by
        ring
      rw [hrew, prod3_abs_realVal num, prod3_abs_realVal d1, prod3_abs_realVal d2]
      have hd1_pos : (0 : ℝ) < (nrm d1 : ℝ) := by exact_mod_cast (nrm_pos_iff d1).2 hd1_ne
      have hd2_pos : (0 : ℝ) < (nrm d2 : ℝ) := by exact_mod_cast (nrm_pos_iff d2).2 hd2_ne
      have hd1_r : (nrm d1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hd1_le
      have hd2_r : (nrm d2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hd2_le
      have hden_pos : (0 : ℝ) < (nrm d1 : ℝ) * (nrm d2 : ℝ) := mul_pos hd1_pos hd2_pos
      have hden_le : (nrm d1 : ℝ) * (nrm d2 : ℝ) ≤ (L : ℝ) ^ 2 := by
        calc (nrm d1 : ℝ) * (nrm d2 : ℝ) ≤ (L : ℝ) * (L : ℝ) :=
              mul_le_mul hd1_r hd2_r hd2_pos.le hLpos.le
          _ = (L : ℝ) ^ 2 := by ring
      calc 1 / (L : ℝ) ^ 2 ≤ 1 / ((nrm d1 : ℝ) * (nrm d2 : ℝ)) :=
            one_div_le_one_div_of_le hden_pos hden_le
        _ ≤ (nrm num : ℝ) / ((nrm d1 : ℝ) * (nrm d2 : ℝ)) :=
            div_le_div_of_nonneg_right hnum_nrm hden_pos.le
    by_contra hlt
    push Not at hlt
    have hw_lt : ∀ j : Fin 3, |w j| < η := hlt
    have hprod_lt : |kDualToEmb w 0| * |kDualToEmb w 1| * |kDualToEmb w 2| < (12 * η) ^ 3 :=
      mul3_lt_pow3 (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
        (abs_kDualToEmb_lt hη0 hw_lt 0)
        (abs_kDualToEmb_lt hη0 hw_lt 1)
        (abs_kDualToEmb_lt hη0 hw_lt 2)
    rw [h12η_cube] at hprod_lt
    linarith
  have hR' : 1 ≤ 4 * R := by linarith
  have hsVec : ∀ m ∈ sVec, ∀ j : Fin 3, |(m j : ℝ)| ≤ 4 * R := by
    intro m hm j
    rcases mem_image.1 hm with ⟨n, hn, rfl⟩
    exact abs_vecOfO7_le_of_abs_realVal_le (hs n hn) j
  have hadd :=
    additive_large_sieve_3d Pairs kFreqPts hη0 hη1 hsep (4 * R) hR' sVec hsVec cVec
  have hcVec_sum : ∑ m ∈ sVec, ‖cVec m‖ ^ 2 = ∑ n ∈ s, ‖b n‖ ^ 2 := by
    rw [Finset.sum_image (fun x _ y _ h => vecOfO7_injective h)]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [cVec]
    rw [mkO7_vecOfO7]
  rw [hcVec_sum] at hadd
  have hinv_η_cube : 1 / η ^ 3 = 1728 * (L : ℝ) ^ 2 := by
    dsimp only [η]
    rw [one_div_pow, one_div_one_div, mul_pow, hrpow_cube]
    norm_num
  have hcoeff : addLSConst * (1 / η ^ 3 + (4 * R) ^ 3) ≤
      kLSBoxConst * ((L : ℝ) ^ 2 + R ^ 3) := by
    rw [hinv_η_cube]
    unfold kLSBoxConst
    have hR3 : 0 ≤ R ^ 3 := by positivity
    have hALS : 0 ≤ addLSConst := addLSConst_pos.le
    have h1 : 1728 * (L : ℝ) ^ 2 + (4 * R) ^ 3 ≤ 1728 * ((L : ℝ) ^ 2 + R ^ 3) := by
      have : (4 * R) ^ 3 = 64 * R ^ 3 := by ring
      linarith
    calc addLSConst * (1728 * (L : ℝ) ^ 2 + (4 * R) ^ 3)
        ≤ addLSConst * (1728 * ((L : ℝ) ^ 2 + R ^ 3)) :=
          mul_le_mul_of_nonneg_left h1 hALS
      _ = 1728 * addLSConst * ((L : ℝ) ^ 2 + R ^ 3) := by ring
  have hsum_nn : 0 ≤ ∑ n ∈ s, ‖b n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hstep1.trans (hadd.trans (mul_le_mul_of_nonneg_right hcoeff hsum_nn))

/-- Explicit multiplicative large sieve constant for primary norm balls in `𝓞 K7`. -/
def kLSConst : ℝ := kLSBoxConst * cmax7 ^ 3

lemma kLSConst_pos : 0 < kLSConst := by
  unfold kLSConst
  exact mul_pos kLSBoxConst_pos (pow_pos cmax7_pos 3)

/-- 3D Multiplicative Large Sieve on primary elements of norm at most `M` in `𝓞 K7`. -/
theorem shanks_large_sieve (L M : ℕ) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (s : Finset (𝓞 K7)) (hs : ∀ n ∈ s, IsPrimary n ∧ nrm n ≤ M) (b : 𝓞 K7 → ℂ) :
    ∑ d ∈ kPrimaryBall L, ((nrm d : ℝ) / (kPhi d : ℝ)) * kPrimCharSum d s b ≤
      kLSConst * ((L : ℝ) ^ 2 + (M : ℝ)) * ∑ n ∈ s, ‖b n‖ ^ 2 := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := by positivity
  let R : ℝ := cmax7 * (M : ℝ) ^ (1 / (3 : ℝ))
  have hM_rpow1 : 1 ≤ (M : ℝ) ^ (1 / (3 : ℝ)) := Real.one_le_rpow hM1 (by norm_num)
  have hR1 : 1 ≤ R := by
    dsimp only [R]
    nlinarith [one_le_cmax7, hM_rpow1]
  have hs_box : ∀ n ∈ s, ∀ v : InfinitePlace K7, |realVal n v| ≤ R := by
    intro n hn v
    obtain ⟨hprim, hnrm⟩ := hs n hn
    rw [abs_of_pos (realVal_pos_of_isPrimary hprim v)]
    have hb := (realVal_bounds_of_isPrimary hprim v).2
    have hn_le : (nrm n : ℝ) ^ (1 / (3 : ℝ)) ≤ (M : ℝ) ^ (1 / (3 : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnrm) (by norm_num)
    exact hb.trans (mul_le_mul_of_nonneg_left hn_le cmax7_pos.le)
  have hbox := shanks_large_sieve_box L hL R hR1 s hs_box b
  have hR_cube : R ^ 3 = cmax7 ^ 3 * (M : ℝ) := by
    dsimp only [R]
    rw [mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / (3 : ℝ))) 3,
      ← Real.rpow_mul hM0,
      show (1 / (3 : ℝ)) * (3 : ℕ) = (1 : ℝ) by push_cast; norm_num,
      Real.rpow_one]
  have hcmax3 : 1 ≤ cmax7 ^ 3 := by
    have : (1 : ℝ) ^ 3 ≤ cmax7 ^ 3 := pow_le_pow_left₀ zero_le_one one_le_cmax7 3
    simpa using this
  have hcoeff : kLSBoxConst * ((L : ℝ) ^ 2 + R ^ 3) ≤
      kLSConst * ((L : ℝ) ^ 2 + (M : ℝ)) := by
    rw [hR_cube]
    unfold kLSConst
    have hL2 : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
    have hB0 : 0 ≤ kLSBoxConst := kLSBoxConst_pos.le
    have h1 : (L : ℝ) ^ 2 + cmax7 ^ 3 * (M : ℝ) ≤ cmax7 ^ 3 * ((L : ℝ) ^ 2 + (M : ℝ)) := by
      nlinarith
    calc kLSBoxConst * ((L : ℝ) ^ 2 + cmax7 ^ 3 * (M : ℝ))
        ≤ kLSBoxConst * (cmax7 ^ 3 * ((L : ℝ) ^ 2 + (M : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hB0
      _ = kLSBoxConst * cmax7 ^ 3 * ((L : ℝ) ^ 2 + (M : ℝ)) := by ring
  have hsum_nn : 0 ≤ ∑ n ∈ s, ‖b n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hbox.trans (mul_le_mul_of_nonneg_right hcoeff hsum_nn)

end Shanks7

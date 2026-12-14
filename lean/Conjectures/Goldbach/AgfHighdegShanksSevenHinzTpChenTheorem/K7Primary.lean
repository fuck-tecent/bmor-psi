import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart4
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart6
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.Field
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.Primes
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.RealArch

/-
Adapted from Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.TargetReduction
and Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2ArithmeticCore
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! Canonical totally-positive archimedeanly balanced primary representatives,
unique primary factorization, divisor/totient/Mobius functions, and divisor moment bounds
in the PID ring of integers `𝓞 K7` of Shanks's simplest cubic field `K7 = ℚ(2 cos(2π/7))`. -/

open NumberField Finset Filter Topology CMGold
open scoped BigOperators Classical

noncomputable section

namespace Shanks7

/-! ### Part 1: Real embeddings `realVal` and totally-positive balanced unit normalization -/

lemma realVal_eq_embR' (x : 𝓞 K7) (v : InfinitePlace K7) :
    realVal x v = embR' x v := rfl

@[simp] lemma realVal_zero (v : InfinitePlace K7) : realVal (0 : 𝓞 K7) v = 0 := by
  rw [realVal_eq_embR', embR'_zero]; rfl

@[simp] lemma realVal_one (v : InfinitePlace K7) : realVal (1 : 𝓞 K7) v = 1 := by
  rw [realVal_eq_embR', embR'_one]; rfl

lemma realVal_add (x y : 𝓞 K7) (v : InfinitePlace K7) :
    realVal (x + y) v = realVal x v + realVal y v := by
  rw [realVal_eq_embR', realVal_eq_embR', realVal_eq_embR', embR'_add, Pi.add_apply]

lemma realVal_sub (x y : 𝓞 K7) (v : InfinitePlace K7) :
    realVal (x - y) v = realVal x v - realVal y v := by
  rw [realVal_eq_embR', realVal_eq_embR', realVal_eq_embR', embR'_sub, Pi.sub_apply]

lemma realVal_neg (x : 𝓞 K7) (v : InfinitePlace K7) :
    realVal (-x) v = -realVal x v := by
  have h := realVal_sub 0 x v
  simpa using h

lemma realVal_mul (x y : 𝓞 K7) (v : InfinitePlace K7) :
    realVal (x * y) v = realVal x v * realVal y v := by
  rw [realVal_eq_embR', realVal_eq_embR', realVal_eq_embR', embR'_mul, Pi.mul_apply]

lemma realVal_pow (x : 𝓞 K7) (k : ℕ) (v : InfinitePlace K7) :
    realVal (x ^ k) v = realVal x v ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, realVal_mul, ih]

lemma realVal_natCast (n : ℕ) (v : InfinitePlace K7) :
    realVal (n : 𝓞 K7) v = (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; rw [realVal_add, ih, realVal_one]

lemma realVal_intCast (m : ℤ) (v : InfinitePlace K7) :
    realVal (m : 𝓞 K7) v = (m : ℝ) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simp only [Int.cast_natCast, realVal_natCast]
  · rw [Int.cast_neg, Int.cast_natCast, Int.cast_neg, Int.cast_natCast]
    have h0 : realVal (-(n : 𝓞 K7)) v + realVal (n : 𝓞 K7) v = 0 := by
      rw [← realVal_add, neg_add_cancel, realVal_zero]
    linarith [h0, realVal_natCast n v]

lemma realVal_ne_zero {x : 𝓞 K7} (hx : x ≠ 0) (v : InfinitePlace K7) :
    realVal x v ≠ 0 := by
  rw [realVal_eq_embR']
  exact embR'_ne_zero hx v

lemma norm_emb_eq_abs_realVal (x : 𝓞 K7) (v : InfinitePlace K7) :
    ‖CMGold.emb x v‖ = |realVal x v| := by
  rw [emb_eq_realVal, Complex.norm_real, Real.norm_eq_abs]

lemma prod_abs_realVal (x : 𝓞 K7) :
    ∏ v : InfinitePlace K7, |realVal x v| = (CMGold.nrm x : ℝ) := by
  simp_rw [← norm_emb_eq_abs_realVal]
  exact prod_norm_emb_real x

lemma prod_realVal_of_pos {x : 𝓞 K7} (hx : ∀ v, 0 < realVal x v) :
    ∏ v : InfinitePlace K7, realVal x v = (CMGold.nrm x : ℝ) := by
  rw [← prod_abs_realVal x]
  exact Finset.prod_congr rfl fun v _ => (abs_of_pos (hx v)).symm

lemma realVal_inv_pos {u : (𝓞 K7)ˣ} (hu : ∀ v, 0 < realVal (u : 𝓞 K7) v)
    (v : InfinitePlace K7) : 0 < realVal ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) v := by
  have h1 : realVal (u : 𝓞 K7) v * realVal ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) v = 1 := by
    rw [← realVal_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, realVal_one]
  exact pos_of_mul_pos_right
    (by linarith : 0 < realVal (u : 𝓞 K7) v * realVal ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) v) (hu v).le

private lemma realVal_zpow_pos {u : (𝓞 K7)ˣ} (hu : ∀ v, 0 < realVal (u : 𝓞 K7) v)
    (m : ℤ) (v : InfinitePlace K7) : 0 < realVal ((u ^ m : (𝓞 K7)ˣ) : 𝓞 K7) v := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Units.val_mul, realVal_mul]
    exact mul_pos ih (hu v)
  | pred k ih =>
    rw [zpow_sub, zpow_one, Units.val_mul, realVal_mul]
    exact mul_pos ih (realVal_inv_pos hu v)

private lemma realVal_prod_units_pos {ι : Type*} (s : Finset ι) (f : ι → (𝓞 K7)ˣ)
    (hf : ∀ i ∈ s, ∀ v, 0 < realVal (f i : 𝓞 K7) v) (v : InfinitePlace K7) :
    0 < realVal ((∏ i ∈ s, f i : (𝓞 K7)ˣ) : 𝓞 K7) v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Units.val_mul, realVal_mul]
    exact mul_pos (hf a (Finset.mem_insert_self a s) v)
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma posLogCoord_unit_mul (u w : (𝓞 K7)ˣ) :
    posLogCoord (CMGold.emb ((u * w : (𝓞 K7)ˣ) : 𝓞 K7)) =
      posLogCoord (CMGold.emb (u : 𝓞 K7)) + posLogCoord (CMGold.emb (w : 𝓞 K7)) := by
  rw [Units.val_mul, emb_mul]
  exact posLogCoord_mul (arch_emb_unit_ne_zero u) (arch_emb_unit_ne_zero w)

private lemma posLogCoord_unit_one :
    posLogCoord (CMGold.emb ((1 : (𝓞 K7)ˣ) : 𝓞 K7)) = 0 := by
  have h := posLogCoord_unit_mul (1 : (𝓞 K7)ˣ) 1
  rw [mul_one] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

private lemma posLogCoord_unit_inv (u : (𝓞 K7)ˣ) :
    posLogCoord (CMGold.emb ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7)) =
      -posLogCoord (CMGold.emb (u : 𝓞 K7)) := by
  have h := posLogCoord_unit_mul u u⁻¹
  rw [mul_inv_cancel, posLogCoord_unit_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma posLogCoord_unit_zpow (u : (𝓞 K7)ˣ) (m : ℤ) :
    posLogCoord (CMGold.emb ((u ^ m : (𝓞 K7)ˣ) : 𝓞 K7)) =
      (m : ℝ) • posLogCoord (CMGold.emb (u : 𝓞 K7)) := by
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, posLogCoord_unit_one, Int.cast_zero, zero_smul]
  | succ k ih =>
    rw [zpow_add, zpow_one, posLogCoord_unit_mul, ih, Int.cast_add, Int.cast_one, add_smul,
      one_smul]
  | pred k ih =>
    rw [zpow_sub, zpow_one, posLogCoord_unit_mul, posLogCoord_unit_inv, ih,
      Int.cast_sub, Int.cast_one, sub_smul, one_smul, sub_eq_add_neg]

private lemma posLogCoord_unit_prod {ι : Type*} (s : Finset ι) (f : ι → (𝓞 K7)ˣ) :
    posLogCoord (CMGold.emb ((∏ i ∈ s, f i : (𝓞 K7)ˣ) : 𝓞 K7)) =
      ∑ i ∈ s, posLogCoord (CMGold.emb (f i : 𝓞 K7)) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, posLogCoord_unit_one, Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, posLogCoord_unit_mul, ih, Finset.sum_insert ha]

def normLogBound7 : ℝ :=
  ∑ j : Fin (NumberField.Units.rank K7), ∑ v : InfinitePlace K7,
    |Real.log ‖CMGold.emb (posUnit j : 𝓞 K7) v‖|

lemma normLogBound7_nonneg : 0 ≤ normLogBound7 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

def cmin7 : ℝ := Real.exp (-normLogBound7)

def cmax7 : ℝ := Real.exp normLogBound7

lemma cmin7_pos : 0 < cmin7 := Real.exp_pos _

lemma cmax7_pos : 0 < cmax7 := Real.exp_pos _

lemma cmin7_le_one : cmin7 ≤ 1 := by
  unfold cmin7
  rw [Real.exp_le_one_iff]
  linarith [normLogBound7_nonneg]

lemma one_le_cmax7 : 1 ≤ cmax7 := by
  unfold cmax7
  exact Real.one_le_exp normLogBound7_nonneg

lemma cmin7_le_cmax7 : cmin7 ≤ cmax7 :=
  cmin7_le_one.trans one_le_cmax7

/-- Every totally positive `z : 𝓞 K7` can be multiplied by a totally positive unit `u`
so that all three real embeddings of `u * z` lie in `[cmin7 * R, cmax7 * R]` (`R = N(z)^(1/3)`). -/
lemma normalize_totallyPos (z : 𝓞 K7) (hz : ∀ v, 0 < realVal z v) :
    ∃ u : (𝓞 K7)ˣ, (∀ v, 0 < realVal (u : 𝓞 K7) v) ∧
      CMGold.nrm ((u : 𝓞 K7) * z) = CMGold.nrm z ∧
      ∀ v : InfinitePlace K7,
        cmin7 * (CMGold.nrm z : ℝ) ^ (1 / (3 : ℝ)) ≤ realVal ((u : 𝓞 K7) * z) v ∧
        realVal ((u : 𝓞 K7) * z) v ≤ cmax7 * (CMGold.nrm z : ℝ) ^ (1 / (3 : ℝ)) := by
  let t : Fin (NumberField.Units.rank K7) → ℝ := posLogCoord (CMGold.emb z)
  let n : Fin (NumberField.Units.rank K7) → ℤ := fun j => -⌊t j⌋
  let u : (𝓞 K7)ˣ := ∏ j : Fin (NumberField.Units.rank K7), posUnit j ^ (n j)
  have hu_tp : ∀ v, 0 < realVal (u : 𝓞 K7) v := fun v =>
    realVal_prod_units_pos Finset.univ (fun j => posUnit j ^ (n j))
      (fun j _ => realVal_zpow_pos (fun w => embR'_posUnit_pos j w) (n j)) v
  have hnrm : CMGold.nrm ((u : 𝓞 K7) * z) = CMGold.nrm z := by
    have hu1 : CMGold.nrm (u : 𝓞 K7) = 1 := by
      have hmul : CMGold.nrm (u : 𝓞 K7) * CMGold.nrm ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) = 1 := by
        rw [← CMGold.nrm_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        simp [CMGold.nrm]
      exact Nat.eq_one_of_mul_eq_one_right hmul
    rw [CMGold.nrm_mul, hu1, one_mul]
  have hz_ne : z ≠ 0 := by
    intro h0; subst h0
    obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
    have := hz v0
    simp at this
  have huz_ne : (u : 𝓞 K7) * z ≠ 0 := mul_ne_zero u.ne_zero hz_ne
  have hpos_uz : ∀ v, 0 < realVal ((u : 𝓞 K7) * z) v := fun v => by
    rw [realVal_mul]; exact mul_pos (hu_tp v) (hz v)
  have hcoord : ∀ j : Fin (NumberField.Units.rank K7),
      0 ≤ posLogCoord (CMGold.emb ((u : 𝓞 K7) * z)) j ∧
        posLogCoord (CMGold.emb ((u : 𝓞 K7) * z)) j ≤ 1 := by
    intro j
    rw [emb_mul, posLogCoord_mul (arch_emb_unit_ne_zero u) (arch_emb_ne_zero hz_ne)]
    have hu_c : posLogCoord (CMGold.emb (u : 𝓞 K7)) j = (n j : ℝ) := by
      dsimp only [u]
      rw [posLogCoord_unit_prod, Finset.sum_apply]
      calc
        _ = ∑ i : Fin (NumberField.Units.rank K7), (n i : ℝ) * (if i = j then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [posLogCoord_unit_zpow, Pi.smul_apply, smul_eq_mul, posLogCoord_posUnit]
        _ = (n j : ℝ) := by simp
    rw [Pi.add_apply, hu_c]
    dsimp only [n, t]
    push_cast
    exact ⟨by linarith [Int.floor_le (posLogCoord (CMGold.emb z) j)],
      by linarith [Int.lt_floor_add_one (posLogCoord (CMGold.emb z) j)]⟩
  have hlin_abs : ∀ v,
      |posLogLin (posLogCoord (CMGold.emb ((u : 𝓞 K7) * z))) v| ≤ normLogBound7 := by
    intro v
    unfold posLogLin normLogBound7
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (hcoord j).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hcoord j).2).trans ?_
    exact Finset.single_le_sum (f := fun w => |Real.log ‖CMGold.emb (posUnit j : 𝓞 K7) w‖|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
  have hexp_mean :
      Real.exp (meanLog (CMGold.emb ((u : 𝓞 K7) * z))) =
        (CMGold.nrm z : ℝ) ^ (1 / (3 : ℝ)) := by
    have hrad : archRadius (CMGold.emb ((u : 𝓞 K7) * z)) =
        Real.exp (meanLog (CMGold.emb ((u : 𝓞 K7) * z))) := by
      rw [archRadius, ite_eq_left (arch_emb_ne_zero huz_ne)]
    rw [← hrad, archRadius_emb_real, hnrm, deg_K7]; norm_num
  refine ⟨u, hu_tp, hnrm, fun v => ?_⟩
  have hnorm_v : ‖CMGold.emb ((u : 𝓞 K7) * z) v‖ = realVal ((u : 𝓞 K7) * z) v := by
    rw [norm_emb_eq_abs_realVal, abs_of_pos (hpos_uz v)]
  have hlog_eq : Real.log (realVal ((u : 𝓞 K7) * z) v) =
      posLogLin (posLogCoord (CMGold.emb ((u : 𝓞 K7) * z))) v +
        meanLog (CMGold.emb ((u : 𝓞 K7) * z)) := by
    have h := posLogLin_posLogCoord (CMGold.emb ((u : 𝓞 K7) * z)) v
    rw [hnorm_v] at h
    linarith
  have hrv : realVal ((u : 𝓞 K7) * z) v =
      Real.exp (posLogLin (posLogCoord (CMGold.emb ((u : 𝓞 K7) * z))) v) *
        (CMGold.nrm z : ℝ) ^ (1 / (3 : ℝ)) := by
    rw [← Real.exp_log (hpos_uz v), hlog_eq, Real.exp_add, hexp_mean]
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hlin_abs v)
  rw [hrv]
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlo) (by positivity),
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hhi) (by positivity)⟩

/-- Every nonzero `z : 𝓞 K7` has a unit multiple `u * z` that is strictly totally positive
and archimedeanly balanced (`cmin7 * N(z)^(1/3) ≤ realVal (u * z) v ≤ cmax7 * N(z)^(1/3)`). -/
lemma exists_balanced_tp_associate {z : 𝓞 K7} (hz : z ≠ 0) :
    ∃ u : (𝓞 K7)ˣ, (∀ v, 0 < realVal ((u : 𝓞 K7) * z) v) ∧
      ∀ v : InfinitePlace K7,
        cmin7 * (CMGold.nrm z : ℝ) ^ (1 / (3 : ℝ)) ≤ realVal ((u : 𝓞 K7) * z) v ∧
        realVal ((u : 𝓞 K7) * z) v ≤ cmax7 * (CMGold.nrm z : ℝ) ^ (1 / (3 : ℝ)) := by
  let e : InfinitePlace K7 → Bool := fun v => decide (realVal z v < 0)
  obtain ⟨u1, hu1⟩ := exists_unit_with_signs e
  have htp1 : ∀ v, 0 < realVal ((u1 : 𝓞 K7) * z) v := by
    intro v
    rw [realVal_mul]
    have hzne : realVal z v ≠ 0 := realVal_ne_zero hz v
    have hune : realVal (u1 : 𝓞 K7) v ≠ 0 := realVal_ne_zero u1.ne_zero v
    rcases lt_or_gt_of_ne hzne with hneg | hpos
    · have huneg : realVal (u1 : 𝓞 K7) v < 0 := (hu1 v).mpr (decide_eq_true hneg)
      exact mul_pos_of_neg_of_neg huneg hneg
    · have hunot : ¬ realVal (u1 : 𝓞 K7) v < 0 := by
        intro hlt
        exact not_lt.mpr hpos.le (of_decide_eq_true ((hu1 v).mp hlt))
      have hupos : 0 < realVal (u1 : 𝓞 K7) v :=
        lt_of_le_of_ne (not_lt.mp hunot) hune.symm
      exact mul_pos hupos hpos
  obtain ⟨u2, hu2_tp, hnrm2, hbd2⟩ := normalize_totallyPos ((u1 : 𝓞 K7) * z) htp1
  have hnrm1 : CMGold.nrm ((u1 : 𝓞 K7) * z) = CMGold.nrm z := by
    have hu1_nrm : CMGold.nrm (u1 : 𝓞 K7) = 1 := by
      rw [← CMGold.absNorm_spanI, CMGold.spanI, Ideal.span_singleton_eq_top.mpr u1.isUnit,
        Ideal.absNorm_top]
    rw [CMGold.nrm_mul, hu1_nrm, one_mul]
  refine ⟨u2 * u1, ?_, ?_⟩
  · intro v
    rw [Units.val_mul, mul_assoc, realVal_mul]
    exact mul_pos (hu2_tp v) (htp1 v)
  · intro v
    rw [Units.val_mul, mul_assoc]
    simpa [hnrm1] using hbd2 v

/-! ### Part 2: Basic norm helpers on `𝓞 K7` -/

lemma nrm_zero : CMGold.nrm (0 : 𝓞 K7) = 0 :=
  CMGold.nrm_eq_zero.mpr rfl

lemma nrm_one : CMGold.nrm (1 : 𝓞 K7) = 1 := by
  rw [← CMGold.absNorm_spanI, CMGold.spanI, Ideal.span_singleton_one, Ideal.absNorm_top]

lemma nrm_pow (x : 𝓞 K7) (k : ℕ) : CMGold.nrm (x ^ k) = CMGold.nrm x ^ k := by
  induction k with
  | zero => simp [nrm_one]
  | succ k ih => rw [pow_succ, pow_succ, CMGold.nrm_mul, ih]

lemma nrm_prod {ι : Type*} (s : Finset ι) (f : ι → 𝓞 K7) :
    CMGold.nrm (∏ i ∈ s, f i) = ∏ i ∈ s, CMGold.nrm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [nrm_one]
  | @insert a t hat ih => rw [prod_insert hat, prod_insert hat, CMGold.nrm_mul, ih]

lemma nrm_pos_iff (z : 𝓞 K7) : 0 < CMGold.nrm z ↔ z ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, CMGold.nrm_eq_zero]

lemma isUnit_iff_nrm_eq_one (z : 𝓞 K7) : IsUnit z ↔ CMGold.nrm z = 1 := by
  rw [← CMGold.absNorm_spanI, Ideal.absNorm_eq_one_iff, CMGold.spanI, Ideal.span_singleton_eq_top]

lemma nrm_unit {u : 𝓞 K7} (hu : IsUnit u) : CMGold.nrm u = 1 :=
  (isUnit_iff_nrm_eq_one u).1 hu

lemma nrm_dvd_of_dvd {x y : 𝓞 K7} (h : x ∣ y) : CMGold.nrm x ∣ CMGold.nrm y := by
  rcases h with ⟨k, rfl⟩
  exact ⟨CMGold.nrm k, CMGold.nrm_mul x k⟩

/-- Every prime element of `𝓞 K7` has norm at least `7` (hence `≥ 3` and `≥ 2`). -/
lemma nrm_prime_ge_seven {p : 𝓞 K7} (hp : Prime p) : 7 ≤ CMGold.nrm p := by
  rw [← CMGold.absNorm_spanI]
  exact absNorm_prime_ge_seven (CMGold.prime_spanI_iff.mpr hp)

lemma nrm_prime_ge_three {p : 𝓞 K7} (hp : Prime p) : 3 ≤ CMGold.nrm p :=
  le_trans (by decide) (nrm_prime_ge_seven hp)

lemma nrm_prime_ge_two {p : 𝓞 K7} (hp : Prime p) : 2 ≤ CMGold.nrm p :=
  le_trans (by decide) (nrm_prime_ge_seven hp)

/-! ### Part 3: Canonical ideal representatives `idealRep` and `primary` on `𝓞 K7` -/

private lemma gen_ne_zero_of_ideal_ne_zero {I : Ideal (𝓞 K7)} (hI : I ≠ 0) :
    Submodule.IsPrincipal.generator I ≠ 0 := by
  intro h0
  exact hI ((Ideal.span_singleton_generator I).symm.trans (CMGold.spanI_eq_zero.mpr h0))

/-- Canonical totally-positive balanced generator of any ideal `I : Ideal (𝓞 K7)`,
sending `0 ↦ 0` and `1 ↦ 1`. -/
def idealRep (I : Ideal (𝓞 K7)) : 𝓞 K7 :=
  if h0 : I = 0 then 0
  else if I = 1 then 1
  else
    let g0 := Submodule.IsPrincipal.generator I
    let u := Classical.choose (exists_balanced_tp_associate (gen_ne_zero_of_ideal_ne_zero h0))
    (u : 𝓞 K7) * g0

@[simp] lemma idealRep_zero : idealRep 0 = 0 := by
  unfold idealRep
  simp only [↓reduceDIte]

@[simp] lemma idealRep_one : idealRep 1 = 1 := by
  unfold idealRep
  simp only [one_ne_zero, ↓reduceDIte, ↓reduceIte]

lemma idealRep_top : idealRep ⊤ = 1 := by
  rw [← Ideal.one_eq_top, idealRep_one]

lemma spanI_idealRep (I : Ideal (𝓞 K7)) : CMGold.spanI (idealRep I) = I := by
  unfold idealRep
  by_cases h0 : I = 0
  · subst h0; simp only [↓reduceDIte]; exact CMGold.spanI_eq_zero.mpr rfl
  · simp only [h0, ↓reduceDIte]
    by_cases h1 : I = 1
    · subst h1; simp only [↓reduceIte]; rw [CMGold.spanI, Ideal.span_singleton_one, Ideal.one_eq_top]
    · simp only [h1, ↓reduceIte]
      set g0 := Submodule.IsPrincipal.generator I
      set u := Classical.choose (exists_balanced_tp_associate (gen_ne_zero_of_ideal_ne_zero h0))
      have hass : Associated ((u : 𝓞 K7) * g0) g0 := ⟨u⁻¹, by
        rw [mul_comm (u : 𝓞 K7) g0, mul_assoc, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, mul_one]⟩
      calc CMGold.spanI ((u : 𝓞 K7) * g0)
          = CMGold.spanI g0 := Ideal.span_singleton_eq_span_singleton.mpr hass
        _ = I := Ideal.span_singleton_generator I

lemma idealRep_injective : Function.Injective idealRep :=
  Function.LeftInverse.injective spanI_idealRep

lemma idealRep_ne_zero {I : Ideal (𝓞 K7)} (hI : I ≠ 0) : idealRep I ≠ 0 := by
  intro h0
  exact hI ((spanI_idealRep I).symm.trans (CMGold.spanI_eq_zero.mpr h0))

lemma nrm_idealRep (I : Ideal (𝓞 K7)) : CMGold.nrm (idealRep I) = Ideal.absNorm I := by
  rw [← CMGold.absNorm_spanI, spanI_idealRep]

lemma realVal_idealRep_pos {I : Ideal (𝓞 K7)} (hI : I ≠ 0) (v : InfinitePlace K7) :
    0 < realVal (idealRep I) v := by
  unfold idealRep
  simp only [hI, ↓reduceDIte]
  by_cases h1 : I = 1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    exact (Classical.choose_spec
      (exists_balanced_tp_associate (gen_ne_zero_of_ideal_ne_zero hI))).1 v

lemma realVal_idealRep_bounds {I : Ideal (𝓞 K7)} (hI : I ≠ 0) (v : InfinitePlace K7) :
    cmin7 * (CMGold.nrm (idealRep I) : ℝ) ^ (1 / (3 : ℝ)) ≤ realVal (idealRep I) v ∧
      realVal (idealRep I) v ≤ cmax7 * (CMGold.nrm (idealRep I) : ℝ) ^ (1 / (3 : ℝ)) := by
  rw [nrm_idealRep]
  unfold idealRep
  simp only [hI, ↓reduceDIte]
  by_cases h1 : I = 1
  · subst h1
    simp only [↓reduceIte, realVal_one, map_one, Nat.cast_one, Real.one_rpow, mul_one]
    exact ⟨cmin7_le_one, one_le_cmax7⟩
  · simp only [h1, ↓reduceIte]
    have hg0 : CMGold.nrm (Submodule.IsPrincipal.generator I) = Ideal.absNorm I := by
      rw [← CMGold.absNorm_spanI, CMGold.spanI, Ideal.span_singleton_generator]
    have hspec := (Classical.choose_spec
      (exists_balanced_tp_associate (gen_ne_zero_of_ideal_ne_zero hI))).2 v
    rw [← hg0]
    exact hspec

lemma ht_idealRep_le (I : Ideal (𝓞 K7)) :
    CMGold.ht (idealRep I) ≤
      CMGold.geoConst K7 * cmax7 * (CMGold.nrm (idealRep I) : ℝ) ^ (1 / (3 : ℝ)) := by
  have hcmax : (0 : ℝ) < cmax7 := zero_lt_one.trans_le one_le_cmax7
  have hgeo := CMGold.geoConst_pos K7
  by_cases h0 : I = 0
  · subst h0; rw [idealRep_zero, CMGold.ht_zero]; positivity
  · have hemb : ‖CMGold.emb (idealRep I)‖ ≤
        cmax7 * (CMGold.nrm (idealRep I) : ℝ) ^ (1 / (3 : ℝ)) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro v
      rw [norm_emb_eq_abs_realVal, abs_of_pos (realVal_idealRep_pos h0 v)]
      exact (realVal_idealRep_bounds h0 v).2
    exact (CMGold.ht_le_norm_emb (idealRep I)).trans
      ((mul_le_mul_of_nonneg_left hemb hgeo.le).trans_eq (by ring))

/-- The unique canonical primary associate of `z : 𝓞 K7` (`0` for `0`). -/
def primary (z : 𝓞 K7) : 𝓞 K7 :=
  idealRep (CMGold.spanI z)

/-- An element `z : 𝓞 K7` is primary if it is nonzero and equal to its canonical representative. -/
def IsPrimary (z : 𝓞 K7) : Prop :=
  z ≠ 0 ∧ primary z = z

/-- A primary prime of `𝓞 K7`: `IsPrimary p ∧ Prime p`. -/
def IsPrimaryPrime (p : 𝓞 K7) : Prop :=
  IsPrimary p ∧ Prime p

@[simp] lemma primary_zero : primary 0 = 0 := by
  rw [primary, CMGold.spanI_eq_zero.mpr rfl, idealRep_zero]

@[simp] lemma primary_one : primary 1 = 1 := by
  rw [primary, CMGold.spanI, Ideal.span_singleton_one, ← Ideal.one_eq_top, idealRep_one]

lemma spanI_primary (z : 𝓞 K7) : CMGold.spanI (primary z) = CMGold.spanI z :=
  spanI_idealRep (CMGold.spanI z)

lemma primary_associated (z : 𝓞 K7) : Associated (primary z) z :=
  Ideal.span_singleton_eq_span_singleton.mp (spanI_primary z)

lemma primary_idem (z : 𝓞 K7) : primary (primary z) = primary z := by
  unfold primary
  rw [spanI_idealRep]

lemma primary_ne_zero_iff {z : 𝓞 K7} : primary z ≠ 0 ↔ z ≠ 0 :=
  not_iff_not.mpr (by rw [← CMGold.spanI_eq_zero, spanI_primary, CMGold.spanI_eq_zero])

lemma nrm_primary (z : 𝓞 K7) : CMGold.nrm (primary z) = CMGold.nrm z := by
  rw [← CMGold.absNorm_spanI, spanI_primary, CMGold.absNorm_spanI]

lemma isPrimary_ne_zero {z : 𝓞 K7} (hz : IsPrimary z) : z ≠ 0 := hz.1

lemma isPrimary_one : IsPrimary 1 := ⟨one_ne_zero, primary_one⟩

lemma isPrimary_primary {z : 𝓞 K7} (hz : z ≠ 0) : IsPrimary (primary z) :=
  ⟨primary_ne_zero_iff.2 hz, primary_idem z⟩

lemma isPrimary_idealRep {I : Ideal (𝓞 K7)} (hI : I ≠ 0) : IsPrimary (idealRep I) := by
  refine ⟨idealRep_ne_zero hI, ?_⟩
  unfold primary
  rw [spanI_idealRep]

lemma primary_eq_self {z : 𝓞 K7} (hz : IsPrimary z) : primary z = z := hz.2

lemma associated_iff_primary_eq {x y : 𝓞 K7} : Associated x y ↔ primary x = primary y := by
  constructor
  · intro h
    unfold primary CMGold.spanI
    rw [Ideal.span_singleton_eq_span_singleton.mpr h]
  · intro h
    exact (primary_associated x).symm.trans (h ▸ primary_associated y)

lemma primary_unique {x y : 𝓞 K7} (hx : IsPrimary x) (hy : IsPrimary y)
    (hass : Associated x y) : x = y :=
  hx.2.symm.trans ((associated_iff_primary_eq.mp hass).trans hy.2)

/-- Unit mapping `z` to `primary z` (`(primaryUnit z : 𝓞 K7) * z = primary z` for all `z`). -/
def primaryUnit (z : 𝓞 K7) : (𝓞 K7)ˣ :=
  if z = 0 then 1 else Classical.choose (primary_associated z).symm

lemma primaryUnit_mul (z : 𝓞 K7) : (primaryUnit z : 𝓞 K7) * z = primary z := by
  unfold primaryUnit
  by_cases hz : z = 0
  · subst hz; simp
  · simp only [hz, ↓reduceIte]
    have h := Classical.choose_spec (primary_associated z).symm
    rwa [mul_comm]

lemma primaryUnit_isUnit (z : 𝓞 K7) : IsUnit ((primaryUnit z : 𝓞 K7)) :=
  (primaryUnit z).isUnit

lemma primary_mul_unit {z u : 𝓞 K7} (hu : IsUnit u) : primary (u * z) = primary z := by
  rw [← associated_iff_primary_eq]
  rcases hu with ⟨v, rfl⟩
  exact ⟨v⁻¹, by rw [mul_comm (v : 𝓞 K7) z, mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, mul_one]⟩

lemma primary_mul_comm (x y : 𝓞 K7) : primary (x * y) = primary (y * x) := by
  rw [mul_comm]

lemma primary_mul_primary_left (x y : 𝓞 K7) : primary (primary x * y) = primary (x * y) := by
  rw [← associated_iff_primary_eq]
  exact (primary_associated x).mul_right y

lemma primary_mul_primary_right (x y : 𝓞 K7) : primary (x * primary y) = primary (x * y) := by
  rw [mul_comm x (primary y), primary_mul_primary_left, mul_comm]

lemma primary_eq_one_iff_isUnit {z : 𝓞 K7} : primary z = 1 ↔ IsUnit z := by
  rw [← primary_one, ← associated_iff_primary_eq, associated_one_iff_isUnit]

lemma prime_primary_iff {z : 𝓞 K7} : Prime (primary z) ↔ Prime z :=
  (primary_associated z).prime_iff

lemma isPrimaryPrime_primary {z : 𝓞 K7} (hz : Prime z) : IsPrimaryPrime (primary z) :=
  ⟨isPrimary_primary hz.ne_zero, prime_primary_iff.2 hz⟩

lemma unit_mul_primary_inj {u1 u2 x1 x2 : 𝓞 K7}
    (hu1 : IsUnit u1) (hu2 : IsUnit u2) (hx1 : IsPrimary x1) (hx2 : IsPrimary x2)
    (heq : u1 * x1 = u2 * x2) : u1 = u2 ∧ x1 = x2 := by
  have hx : x1 = x2 := by
    calc x1 = primary x1 := (primary_eq_self hx1).symm
      _ = primary (u1 * x1) := (primary_mul_unit hu1).symm
      _ = primary (u2 * x2) := by rw [heq]
      _ = primary x2 := primary_mul_unit hu2
      _ = x2 := primary_eq_self hx2
  subst hx
  exact ⟨mul_right_cancel₀ (isPrimary_ne_zero hx1) heq, rfl⟩

lemma realVal_pos_of_isPrimary {z : 𝓞 K7} (hz : IsPrimary z) (v : InfinitePlace K7) :
    0 < realVal z v := by
  rw [← hz.2]
  exact realVal_idealRep_pos (mt CMGold.spanI_eq_zero.mp hz.1) v

lemma realVal_bounds_of_isPrimary {z : 𝓞 K7} (hz : IsPrimary z) (v : InfinitePlace K7) :
    cmin7 * (CMGold.nrm z : ℝ) ^ (1 / (3 : ℝ)) ≤ realVal z v ∧
      realVal z v ≤ cmax7 * (CMGold.nrm z : ℝ) ^ (1 / (3 : ℝ)) := by
  have hb : cmin7 * (CMGold.nrm (primary z) : ℝ) ^ (1 / (3 : ℝ)) ≤ realVal (primary z) v ∧
      realVal (primary z) v ≤ cmax7 * (CMGold.nrm (primary z) : ℝ) ^ (1 / (3 : ℝ)) :=
    realVal_idealRep_bounds (mt CMGold.spanI_eq_zero.mp hz.1) v
  rwa [hz.2] at hb

lemma ht_le_of_isPrimary {z : 𝓞 K7} (hz : IsPrimary z) :
    CMGold.ht z ≤ CMGold.geoConst K7 * cmax7 * (CMGold.nrm z : ℝ) ^ (1 / (3 : ℝ)) := by
  have hb : CMGold.ht (primary z) ≤
      CMGold.geoConst K7 * cmax7 * (CMGold.nrm (primary z) : ℝ) ^ (1 / (3 : ℝ)) :=
    ht_idealRep_le (CMGold.spanI z)
  rwa [hz.2] at hb

/-! ### Part 4: Finite primary balls, prime balls, and harmonic bounds -/

/-- All primary elements of `𝓞 K7` of norm at most `X`. -/
def kPrimaryBall (X : ℕ) : Finset (𝓞 K7) :=
  (CMGold.idealBall K7 X).image idealRep

/-- All primary primes of `𝓞 K7` of norm at most `X`. -/
def kPrimaryPrimes (X : ℕ) : Finset (𝓞 K7) :=
  (kPrimaryBall X).filter Prime

/-- All primary primes of `𝓞 K7` with norm in `[w, z)`. -/
def kPrimeAnnulus (w z : ℕ) : Finset (𝓞 K7) :=
  (kPrimaryPrimes (z - 1)).filter (fun p => w ≤ CMGold.nrm p)

lemma mem_kPrimaryBall {X : ℕ} {z : 𝓞 K7} :
    z ∈ kPrimaryBall X ↔ IsPrimary z ∧ CMGold.nrm z ≤ X := by
  unfold kPrimaryBall
  rw [Finset.mem_image]
  constructor
  · rintro ⟨I, hI, rfl⟩
    obtain ⟨hI0, hle⟩ := CMGold.mem_idealBall.mp hI
    exact ⟨isPrimary_idealRep hI0, (nrm_idealRep I).trans_le hle⟩
  · rintro ⟨hz, hle⟩
    refine ⟨CMGold.spanI z, CMGold.mem_idealBall.mpr
      ⟨mt CMGold.spanI_eq_zero.mp hz.1, (CMGold.absNorm_spanI z).trans_le hle⟩, hz.2⟩

lemma mem_kPrimaryPrimes {X : ℕ} {z : 𝓞 K7} :
    z ∈ kPrimaryPrimes X ↔ IsPrimaryPrime z ∧ CMGold.nrm z ≤ X := by
  simp only [kPrimaryPrimes, Finset.mem_filter, mem_kPrimaryBall, IsPrimaryPrime]
  tauto

lemma mem_kPrimeAnnulus {w z : ℕ} {p : 𝓞 K7} :
    p ∈ kPrimeAnnulus w z ↔ IsPrimaryPrime p ∧ w ≤ CMGold.nrm p ∧ CMGold.nrm p < z := by
  simp only [kPrimeAnnulus, Finset.mem_filter, mem_kPrimaryPrimes]
  constructor
  · rintro ⟨⟨hp, hle⟩, hw⟩
    have h7 := nrm_prime_ge_seven hp.2
    exact ⟨hp, hw, by omega⟩
  · rintro ⟨hp, hw, hlt⟩
    exact ⟨⟨hp, by omega⟩, hw⟩

lemma card_kPrimaryBall (X : ℕ) :
    (kPrimaryBall X).card = (CMGold.idealBall K7 X).card :=
  Finset.card_image_of_injective _ idealRep_injective

lemma sum_kPrimaryBall_eq_sum_idealBall {M : Type*} [AddCommMonoid M]
    (X : ℕ) (f : 𝓞 K7 → M) :
    ∑ d ∈ kPrimaryBall X, f d = ∑ I ∈ CMGold.idealBall K7 X, f (idealRep I) :=
  Finset.sum_image idealRep_injective.injOn

def kBallConst : ℝ :=
  Classical.choose (CMGold.card_idealBall_le K7)

lemma one_le_kBallConst : 1 ≤ kBallConst :=
  (Classical.choose_spec (CMGold.card_idealBall_le K7)).1

lemma kBallConst_pos : 0 < kBallConst :=
  zero_lt_one.trans_le one_le_kBallConst

lemma card_kPrimaryBall_le (X : ℕ) :
    ((kPrimaryBall X).card : ℝ) ≤ kBallConst * (X : ℝ) := by
  rw [card_kPrimaryBall]
  exact (Classical.choose_spec (CMGold.card_idealBall_le K7)).2 X

lemma sum_inv_nrm_le (X : ℕ) :
    ∑ d ∈ kPrimaryBall X, 1 / (CMGold.nrm d : ℝ) ≤
      2 * kBallConst * (Real.log (X : ℝ) + 1) := by
  rw [sum_kPrimaryBall_eq_sum_idealBall]
  have h1 : ∑ I ∈ CMGold.idealBall K7 X, 1 / (CMGold.nrm (idealRep I) : ℝ) =
      ∑ I ∈ CMGold.idealBall K7 X, (Ideal.absNorm I : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [nrm_idealRep, one_div]
  rw [h1, add_comm]
  exact CMGold.sum_idealBall_inv_le kBallConst_pos.le
    (Classical.choose_spec (CMGold.card_idealBall_le K7)).2 X

/-! ### Part 5: Exact division `kDiv`, `kDivisors`, `kPrimeFactors`, `kVal`, UFD factorization -/

/-- Exact quotient `z / d` when `d ∣ z`, and `0` otherwise. -/
def kDiv (z d : 𝓞 K7) : 𝓞 K7 :=
  if h : d ∣ z then Classical.choose h else 0

lemma mul_kDiv {z d : 𝓞 K7} (h : d ∣ z) : d * kDiv z d = z := by
  rw [kDiv, dite_eq_left h]
  exact (Classical.choose_spec h).symm

lemma kDiv_mul_left {a b : 𝓞 K7} (ha : a ≠ 0) : kDiv (a * b) a = b :=
  mul_left_cancel₀ ha (mul_kDiv (dvd_mul_right a b))

lemma kDiv_mul_right {a b : 𝓞 K7} (hb : b ≠ 0) : kDiv (a * b) b = a := by
  rw [mul_comm a b, kDiv_mul_left hb]

lemma kDiv_ne_zero {z d : 𝓞 K7} (hz : z ≠ 0) (h : d ∣ z) : kDiv z d ≠ 0 :=
  fun h0 => hz (by rw [← mul_kDiv h, h0, mul_zero])

lemma kDiv_dvd {z d : 𝓞 K7} (h : d ∣ z) : kDiv z d ∣ z :=
  ⟨d, by rw [mul_comm, mul_kDiv h]⟩

/-- All primary divisors of `z : 𝓞 K7` (empty if `z = 0`). -/
def kDivisors (z : 𝓞 K7) : Finset (𝓞 K7) :=
  if z = 0 then ∅ else (kPrimaryBall (CMGold.nrm z)).filter (fun d => d ∣ z)

lemma mem_kDivisors {z d : 𝓞 K7} :
    d ∈ kDivisors z ↔ z ≠ 0 ∧ IsPrimary d ∧ d ∣ z := by
  unfold kDivisors
  by_cases hz : z = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte, Finset.mem_filter, mem_kPrimaryBall]
    constructor
    · rintro ⟨⟨hp, _⟩, hd⟩; exact ⟨hz, hp, hd⟩
    · rintro ⟨_, hp, hd⟩; exact ⟨⟨hp, CMGold.nrm_le_of_dvd hz hd⟩, hd⟩

lemma kDivisors_one : kDivisors 1 = {1} := by
  ext d
  rw [mem_kDivisors, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hpd, hd1⟩
    have hu : IsUnit d := isUnit_of_dvd_one hd1
    rw [← primary_eq_self hpd, primary_eq_one_iff_isUnit]
    exact hu
  · rintro rfl
    exact ⟨one_ne_zero, isPrimary_one, dvd_refl 1⟩

lemma kDivisors_unit_mul {u z : 𝓞 K7} (hu : IsUnit u) :
    kDivisors (u * z) = kDivisors z := by
  ext d
  simp only [mem_kDivisors]
  constructor
  · rintro ⟨huz, hp, hd⟩
    refine ⟨fun hz => huz (by simp [hz]), hp, ?_⟩
    rcases hu with ⟨v, rfl⟩
    exact Units.dvd_mul_left.1 hd
  · rintro ⟨hz, hp, hd⟩
    exact ⟨mul_ne_zero hu.ne_zero hz, hp, dvd_mul_of_dvd_right hd u⟩

lemma kDivisors_primary (z : 𝓞 K7) : kDivisors (primary z) = kDivisors z := by
  rw [← primaryUnit_mul z, kDivisors_unit_mul (primaryUnit_isUnit z)]

/-- Primary prime factors of `z : 𝓞 K7`. -/
def kPrimeFactors (z : 𝓞 K7) : Finset (𝓞 K7) :=
  (kDivisors z).filter Prime

lemma mem_kPrimeFactors {z p : 𝓞 K7} :
    p ∈ kPrimeFactors z ↔ z ≠ 0 ∧ IsPrimaryPrime p ∧ p ∣ z := by
  simp only [kPrimeFactors, Finset.mem_filter, mem_kDivisors, IsPrimaryPrime]
  tauto

lemma kPrimeFactors_one : kPrimeFactors 1 = ∅ := by
  ext p
  rw [mem_kPrimeFactors]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro _ hpp hd
  exact hpp.2.not_isUnit (isUnit_of_dvd_one hd)

lemma kPrimeFactors_unit_mul {u z : 𝓞 K7} (hu : IsUnit u) :
    kPrimeFactors (u * z) = kPrimeFactors z := by
  simp [kPrimeFactors, kDivisors_unit_mul hu]

lemma kPrimeFactors_primary (z : 𝓞 K7) : kPrimeFactors (primary z) = kPrimeFactors z := by
  rw [← primaryUnit_mul z, kPrimeFactors_unit_mul (primaryUnit_isUnit z)]

lemma kPrimeFactors_mul {x y : 𝓞 K7} (hx : x ≠ 0) (hy : y ≠ 0) :
    kPrimeFactors (x * y) = kPrimeFactors x ∪ kPrimeFactors y := by
  ext p
  simp only [Finset.mem_union, mem_kPrimeFactors]
  constructor
  · rintro ⟨_, hpp, hd⟩
    rcases hpp.2.dvd_or_dvd hd with h1 | h2
    · exact Or.inl ⟨hx, hpp, h1⟩
    · exact Or.inr ⟨hy, hpp, h2⟩
  · rintro (⟨_, hpp, hd⟩ | ⟨_, hpp, hd⟩)
    · exact ⟨mul_ne_zero hx hy, hpp, dvd_mul_of_dvd_left hd y⟩
    · exact ⟨mul_ne_zero hx hy, hpp, dvd_mul_of_dvd_right hd x⟩

lemma kPrimeFactors_prime {p : 𝓞 K7} (hp : IsPrimaryPrime p) :
    kPrimeFactors p = {p} := by
  ext q
  rw [mem_kPrimeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hqp, hd⟩
    obtain ⟨k, hk⟩ := hd
    have hk_unit : IsUnit k := by
      rcases hp.2.irreducible.isUnit_or_isUnit hk with h1 | h2
      · exact absurd h1 hqp.2.not_isUnit
      · exact h2
    rcases hk_unit with ⟨u, rfl⟩
    exact primary_unique hqp.1 hp.1 ⟨u, hk.symm⟩
  · rintro rfl
    exact ⟨hp.2.ne_zero, hp, dvd_refl _⟩

/-- Valuation of `z` at a prime `p : 𝓞 K7` (`0` if `z = 0` or `¬ Prime p`). -/
def kVal (z p : 𝓞 K7) : ℕ :=
  if z ≠ 0 ∧ Prime p then
    ((Finset.range (CMGold.nrm z + 1)).filter (fun k => p ^ k ∣ z)).max' ⟨0, by simp⟩
  else 0

lemma pow_kVal_dvd {z p : 𝓞 K7} (hz : z ≠ 0) (hp : Prime p) :
    p ^ kVal z p ∣ z := by
  have hcond : z ≠ 0 ∧ Prime p := ⟨hz, hp⟩
  let S : Finset ℕ := (Finset.range (CMGold.nrm z + 1)).filter (fun k => p ^ k ∣ z)
  have hS : S.Nonempty := ⟨0, by simp [S]⟩
  have hg : kVal z p = S.max' hS := by
    simp [kVal, hcond, S]
  rw [hg]
  exact (Finset.mem_filter.1 (Finset.max'_mem S hS)).2

lemma pow_dvd_iff_le_kVal {z p : 𝓞 K7} (hz : z ≠ 0) (hp : Prime p) (k : ℕ) :
    p ^ k ∣ z ↔ k ≤ kVal z p := by
  constructor
  · intro hd
    have hgn : CMGold.nrm p ^ k ≤ CMGold.nrm z := by
      rw [← nrm_pow]; exact CMGold.nrm_le_of_dvd hz hd
    have hk_lt : k < CMGold.nrm z + 1 := by
      have h2 : 2 ≤ CMGold.nrm p := nrm_prime_ge_two hp
      have hpow : k < 2 ^ k := Nat.lt_two_pow_self
      have h2p : 2 ^ k ≤ CMGold.nrm p ^ k := Nat.pow_le_pow_left h2 k
      omega
    have hcond : z ≠ 0 ∧ Prime p := ⟨hz, hp⟩
    have hg : kVal z p =
        ((Finset.range (CMGold.nrm z + 1)).filter (fun k => p ^ k ∣ z)).max' ⟨0, by simp⟩ := by
      simp [kVal, hcond]
    rw [hg]
    exact Finset.le_max' _ k (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk_lt, hd⟩)
  · intro hle
    exact dvd_trans (pow_dvd_pow p hle) (pow_kVal_dvd hz hp)

lemma not_pow_succ_kVal_dvd {z p : 𝓞 K7} (hz : z ≠ 0) (hp : Prime p) :
    ¬ p ^ (kVal z p + 1) ∣ z := by
  rw [pow_dvd_iff_le_kVal hz hp]; omega

lemma kVal_pos_iff {z p : 𝓞 K7} (hz : z ≠ 0) (hp : Prime p) :
    0 < kVal z p ↔ p ∣ z := by
  have h := pow_dvd_iff_le_kVal hz hp 1
  simp only [pow_one] at h
  rw [h]; omega

lemma kVal_mul {x y p : 𝓞 K7} (hx : x ≠ 0) (hy : y ≠ 0) (hp : Prime p) :
    kVal (x * y) p = kVal x p + kVal y p := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    set kx := kVal x p
    set ky := kVal y p
    have hd : p ^ (kx + ky + 1) ∣ x * y :=
      (pow_dvd_iff_le_kVal (mul_ne_zero hx hy) hp _).2 hgt
    obtain ⟨x', hx'⟩ := pow_kVal_dvd hx hp
    obtain ⟨y', hy'⟩ := pow_kVal_dvd hy hp
    have hpx' : ¬ p ∣ x' := by
      rintro ⟨r, rfl⟩
      exact not_pow_succ_kVal_dvd hx hp ⟨r, by rw [pow_succ]; linear_combination hx'⟩
    have hpy' : ¬ p ∣ y' := by
      rintro ⟨r, rfl⟩
      exact not_pow_succ_kVal_dvd hy hp ⟨r, by rw [pow_succ]; linear_combination hy'⟩
    have hxy : x * y = p ^ (kx + ky) * (x' * y') := by
      rw [hx', hy', pow_add]; ring
    rw [hxy, pow_succ] at hd
    have hd' : p ∣ x' * y' := by
      rcases hd with ⟨r, hr⟩
      exact ⟨r, mul_left_cancel₀ (pow_ne_zero (kx + ky) hp.ne_zero)
        (by linear_combination hr)⟩
    rcases hp.dvd_or_dvd hd' with h1 | h2
    · exact hpx' h1
    · exact hpy' h2
  · rw [← pow_dvd_iff_le_kVal (mul_ne_zero hx hy) hp, pow_add]
    exact mul_dvd_mul (pow_kVal_dvd hx hp) (pow_kVal_dvd hy hp)

lemma kVal_unit_mul {u z p : 𝓞 K7} (hu : IsUnit u) (hz : z ≠ 0) (hp : Prime p) :
    kVal (u * z) p = kVal z p := by
  rw [kVal_mul hu.ne_zero hz hp]
  have hu0 : kVal u p = 0 := by
    by_contra h
    have hd : p ∣ u := (kVal_pos_iff hu.ne_zero hp).1 (Nat.pos_of_ne_zero h)
    exact hp.not_isUnit (isUnit_of_dvd_unit hd hu)
  omega

lemma kVal_primary {z p : 𝓞 K7} (hz : z ≠ 0) (hp : Prime p) :
    kVal (primary z) p = kVal z p := by
  rw [← primaryUnit_mul z, kVal_unit_mul (primaryUnit_isUnit z) hz hp]

lemma kVal_pow {z p : 𝓞 K7} (hz : z ≠ 0) (hp : Prime p) (k : ℕ) :
    kVal (z ^ k) p = k * kVal z p := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    by_contra hne
    have hd : p ∣ 1 := (kVal_pos_iff one_ne_zero hp).1 (Nat.pos_of_ne_zero hne)
    exact hp.not_isUnit (isUnit_of_dvd_one hd)
  | succ k ih =>
    rw [pow_succ, kVal_mul (pow_ne_zero k hz) hz hp, ih, Nat.succ_mul]

lemma kPrimeFactors_pow {z : 𝓞 K7} (hz : z ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    kPrimeFactors (z ^ k) = kPrimeFactors z := by
  ext p
  simp only [mem_kPrimeFactors]
  constructor
  · rintro ⟨_, hpp, hd⟩
    exact ⟨hz, hpp, hpp.2.dvd_of_dvd_pow hd⟩
  · rintro ⟨_, hpp, hd⟩
    exact ⟨pow_ne_zero k hz, hpp, dvd_trans hd (dvd_pow_self z (by omega))⟩

lemma kVal_eq_zero_of_not_mem {z p : 𝓞 K7} (hz : z ≠ 0) (hp : IsPrimaryPrime p)
    (hnot : p ∉ kPrimeFactors z) : kVal z p = 0 := by
  by_contra hne
  have hd : p ∣ z := (kVal_pos_iff hz hp.2).1 (Nat.pos_of_ne_zero hne)
  exact hnot (mem_kPrimeFactors.2 ⟨hz, hp, hd⟩)

lemma exists_prime_and_dvd_of_not_isUnit {z : 𝓞 K7} (hz : z ≠ 0) (hu : ¬ IsUnit z) :
    ∃ p : 𝓞 K7, Prime p ∧ p ∣ z := by
  induction hn : CMGold.nrm z using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases hirr : Irreducible z
    · exact ⟨z, UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr, dvd_refl z⟩
    · rw [irreducible_iff] at hirr
      push Not at hirr
      obtain ⟨a, b, hab, hna, hnb⟩ := hirr hu
      have ha0 : a ≠ 0 := fun h0 => hz (by rw [hab, h0, zero_mul])
      have hb0 : b ≠ 0 := fun h0 => hz (by rw [hab, h0, mul_zero])
      have hgb : 2 ≤ CMGold.nrm b := by
        have h0 : CMGold.nrm b ≠ 0 := CMGold.nrm_eq_zero.not.2 hb0
        have h1 : CMGold.nrm b ≠ 1 := (isUnit_iff_nrm_eq_one b).not.1 hnb
        omega
      have hga : 0 < CMGold.nrm a := (nrm_pos_iff a).2 ha0
      have hlt : CMGold.nrm a < n := by
        rw [← hn, hab, CMGold.nrm_mul]; nlinarith
      obtain ⟨p, hp, hpa⟩ := ih (CMGold.nrm a) hlt ha0 hna rfl
      exact ⟨p, hp, dvd_trans hpa (hab ▸ dvd_mul_right a b)⟩

lemma associated_prod_kPrimeFactors (z : 𝓞 K7) (hz : z ≠ 0) :
    Associated z (∏ p ∈ kPrimeFactors z, p ^ kVal z p) := by
  induction hn : CMGold.nrm z using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    by_cases hu : IsUnit z
    · have hemp : kPrimeFactors z = ∅ := by
        ext p; rw [mem_kPrimeFactors]; simp only [Finset.notMem_empty, iff_false, not_and]
        intro _ hpp hd; exact hpp.2.not_isUnit (isUnit_of_dvd_unit hd hu)
      rw [hemp, Finset.prod_empty]
      exact associated_one_iff_isUnit.2 hu
    · have hex_prime : ∃ p : 𝓞 K7, IsPrimaryPrime p ∧ p ∣ z := by
        obtain ⟨q, hq, hqz⟩ := exists_prime_and_dvd_of_not_isUnit hz hu
        exact ⟨primary q, isPrimaryPrime_primary hq, (primary_associated q).dvd_iff_dvd_left.2 hqz⟩
      obtain ⟨p, hpp, hpz⟩ := hex_prime
      set kz := kVal z p
      obtain ⟨w, hw⟩ := pow_kVal_dvd hz hpp.2
      have hw_ne : w ≠ 0 := fun h0 => hz (by rw [hw, h0, mul_zero])
      have hp_not_dvd_w : ¬ p ∣ w := by
        rintro ⟨r, rfl⟩
        exact not_pow_succ_kVal_dvd hz hpp.2 ⟨r, by rw [pow_succ]; linear_combination hw⟩
      have hv_pos : 0 < kz := (kVal_pos_iff hz hpp.2).2 hpz
      have hgn_lt : CMGold.nrm w < n := by
        rw [← hn, hw, CMGold.nrm_mul, nrm_pow]
        have h2 : 2 ≤ CMGold.nrm p := nrm_prime_ge_two hpp.2
        have hp2 : 2 ≤ CMGold.nrm p ^ kz := calc
          2 ≤ CMGold.nrm p := h2
          _ = CMGold.nrm p ^ 1 := (pow_one _).symm
          _ ≤ CMGold.nrm p ^ kz := Nat.pow_le_pow_right (by omega) hv_pos
        have hwp : 0 < CMGold.nrm w := (nrm_pos_iff w).2 hw_ne
        nlinarith
      have ihw := ih (CMGold.nrm w) hgn_lt w hw_ne rfl
      have hpf_eq : kPrimeFactors z = insert p (kPrimeFactors w) := by
        ext q
        rw [Finset.mem_insert, mem_kPrimeFactors, mem_kPrimeFactors]
        constructor
        · rintro ⟨_, hqp, hqz⟩
          rw [hw] at hqz
          rcases hqp.2.dvd_or_dvd hqz with h1 | h2
          · left
            obtain ⟨r, hr⟩ := hqp.2.dvd_of_dvd_pow h1
            have hru : IsUnit r :=
              (hpp.2.irreducible.isUnit_or_isUnit hr).resolve_left hqp.2.not_isUnit
            rcases hru with ⟨u, rfl⟩
            exact primary_unique hqp.1 hpp.1 ⟨u, hr.symm⟩
          · right; exact ⟨hw_ne, hqp, h2⟩
        · rintro (rfl | ⟨_, hqp, hqw⟩)
          · exact ⟨hz, hpp, hpz⟩
          · exact ⟨hz, hqp, hw ▸ dvd_mul_of_dvd_right hqw _⟩
      have hp_not_mem : p ∉ kPrimeFactors w := by
        rw [mem_kPrimeFactors]; rintro ⟨_, _, hpw⟩; exact hp_not_dvd_w hpw
      rw [hpf_eq, Finset.prod_insert hp_not_mem]
      have hprod_eq : ∏ q ∈ kPrimeFactors w, q ^ kVal z q =
          ∏ q ∈ kPrimeFactors w, q ^ kVal w q := by
        refine Finset.prod_congr rfl fun q hq => ?_
        have hqp : q ≠ p := fun h => hp_not_mem (h ▸ hq)
        have hqpp := (mem_kPrimeFactors.1 hq).2.1
        have hq_not_dvd_p : ¬ q ∣ p := by
          rintro ⟨r, hr⟩
          have hru : IsUnit r :=
            (hpp.2.irreducible.isUnit_or_isUnit hr).resolve_left hqpp.2.not_isUnit
          rcases hru with ⟨u, rfl⟩
          exact hqp (primary_unique hqpp.1 hpp.1 ⟨u, hr.symm⟩)
        have hv_pow0 : kVal (p ^ kz) q = 0 := by
          by_contra hne0
          have hd : q ∣ p ^ kz :=
            (kVal_pos_iff (pow_ne_zero _ hpp.2.ne_zero) hqpp.2).1 (Nat.pos_of_ne_zero hne0)
          exact hq_not_dvd_p (hqpp.2.dvd_of_dvd_pow hd)
        rw [hw, kVal_mul (pow_ne_zero _ hpp.2.ne_zero) hw_ne hqpp.2, hv_pow0, zero_add]
      rw [hprod_eq]
      have hfinal : Associated (p ^ kz * w) (p ^ kz * ∏ q ∈ kPrimeFactors w, q ^ kVal w q) :=
        (Associated.refl (p ^ kz)).mul_mul ihw
      rwa [← hw] at hfinal

lemma nrm_eq_prod_kPrimeFactors {z : 𝓞 K7} (hz : z ≠ 0) :
    CMGold.nrm z = ∏ p ∈ kPrimeFactors z, CMGold.nrm p ^ kVal z p := by
  rcases associated_prod_kPrimeFactors z hz with ⟨u, hu⟩
  have h1 := congrArg CMGold.nrm hu
  rw [CMGold.nrm_mul, nrm_unit u.isUnit, mul_one, nrm_prod] at h1
  rw [h1]
  exact Finset.prod_congr rfl fun p _ => nrm_pow p _

/-! ### Part 6: `kSquarefree`, `kMu`, `kCoprime`, `kPhi`, `kTau`, `kLambda`, and `qTotient = kPhi` -/

def kSquarefree (z : 𝓞 K7) : Prop :=
  z ≠ 0 ∧ ∀ p ∈ kPrimeFactors z, kVal z p ≤ 1

lemma kSquarefree_iff_forall_prime {z : 𝓞 K7} :
    kSquarefree z ↔ z ≠ 0 ∧ ∀ p : 𝓞 K7, Prime p → ¬ p ^ 2 ∣ z := by
  constructor
  · rintro ⟨hz, hle⟩
    refine ⟨hz, fun p hp hd => ?_⟩
    have hpp := isPrimaryPrime_primary hp
    have hd' : (primary p) ^ 2 ∣ z := by
      rcases primary_associated p with ⟨u, hu⟩
      have hass : Associated (primary p ^ 2) (p ^ 2) :=
        ⟨u ^ 2, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]⟩
      exact hass.dvd_iff_dvd_left.2 hd
    have hmem : primary p ∈ kPrimeFactors z :=
      mem_kPrimeFactors.2 ⟨hz, hpp, dvd_trans (dvd_pow_self _ (by decide)) hd'⟩
    have h2 : 2 ≤ kVal z (primary p) := (pow_dvd_iff_le_kVal hz hpp.2 2).1 hd'
    have h1 := hle (primary p) hmem
    omega
  · rintro ⟨hz, hnd⟩
    refine ⟨hz, fun p hp => ?_⟩
    have hprime : Prime p := (mem_kPrimeFactors.1 hp).2.1.2
    by_contra hgt
    push Not at hgt
    exact hnd p hprime ((pow_dvd_iff_le_kVal hz hprime 2).2 hgt)

def kMu (z : 𝓞 K7) : ℤ :=
  if IsPrimary z ∧ kSquarefree z then (-1 : ℤ) ^ (kPrimeFactors z).card else 0

lemma kMu_one : kMu 1 = 1 := by
  simp [kMu, isPrimary_one, kSquarefree, kPrimeFactors_one]

lemma primaryPrime_not_dvd_of_ne {p q : 𝓞 K7} (hp : IsPrimaryPrime p)
    (hq : IsPrimaryPrime q) (hne : p ≠ q) : ¬ p ∣ q := by
  rintro ⟨r, hr⟩
  have hru : IsUnit r := (hq.2.irreducible.isUnit_or_isUnit hr).resolve_left hp.2.not_isUnit
  rcases hru with ⟨u, rfl⟩
  exact hne (primary_unique hp.1 hq.1 ⟨u, hr.symm⟩)

lemma prime_dvd_finset_prod {q : 𝓞 K7} (hq : Prime q) {s : Finset (𝓞 K7)}
    (hd : q ∣ ∏ p ∈ s, p) : ∃ p ∈ s, q ∣ p := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hd
    exact absurd (isUnit_of_dvd_one hd) hq.not_isUnit
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat] at hd
    rcases hq.dvd_or_dvd hd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨p, hp, hqp⟩ := ih h2
      exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩

lemma kPrimeFactors_prod_of_primaryPrimes {s : Finset (𝓞 K7)}
    (hs : ∀ p ∈ s, IsPrimaryPrime p) :
    kPrimeFactors (∏ p ∈ s, p) = s := by
  have hne : ∏ p ∈ s, p ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => (hs p hp).2.ne_zero
  ext q
  rw [mem_kPrimeFactors]
  constructor
  · rintro ⟨_, hqp, hqd⟩
    obtain ⟨p, hp, hqp'⟩ := prime_dvd_finset_prod hqp.2 hqd
    by_contra hq_not
    exact primaryPrime_not_dvd_of_ne hqp (hs p hp) (fun heq => hq_not (heq ▸ hp)) hqp'
  · intro hq
    exact ⟨hne, hs q hq, Finset.dvd_prod_of_mem _ hq⟩

lemma kVal_self_of_prime {p : 𝓞 K7} (hp : Prime p) : kVal p p = 1 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hd : p ^ 2 ∣ p := (pow_dvd_iff_le_kVal hp.ne_zero hp 2).2 hgt
    have hgn : CMGold.nrm p ^ 2 ≤ CMGold.nrm p := by
      rw [← nrm_pow]; exact CMGold.nrm_le_of_dvd hp.ne_zero hd
    have h2 : 2 ≤ CMGold.nrm p := nrm_prime_ge_two hp
    nlinarith
  · exact (pow_dvd_iff_le_kVal hp.ne_zero hp 1).1 (by simp)

lemma kVal_prod_of_primaryPrimes {s : Finset (𝓞 K7)}
    (hs : ∀ p ∈ s, IsPrimaryPrime p) {q : 𝓞 K7} (hq : IsPrimaryPrime q) :
    kVal (∏ p ∈ s, p) q = if q ∈ s then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
    by_contra hne
    have hd : q ∣ 1 := (kVal_pos_iff one_ne_zero hq.2).1 (Nat.pos_of_ne_zero hne)
    exact hq.2.not_isUnit (isUnit_of_dvd_one hd)
  | @insert a t hat ih =>
    have ha := hs a (Finset.mem_insert_self a t)
    have ht_ne : ∏ p ∈ t, p ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => (hs p (Finset.mem_insert_of_mem hp)).2.ne_zero
    rw [Finset.prod_insert hat, kVal_mul ha.2.ne_zero ht_ne hq.2,
      ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))]
    by_cases hqa : q = a
    · subst hqa
      simp only [Finset.mem_insert_self, ↓reduceIte, hat, add_zero]
      exact kVal_self_of_prime ha.2
    · have hval_a : kVal a q = 0 := by
        by_contra hne
        have hd : q ∣ a := (kVal_pos_iff ha.2.ne_zero hq.2).1 (Nat.pos_of_ne_zero hne)
        exact primaryPrime_not_dvd_of_ne hq ha hqa hd
      rw [hval_a, zero_add]; simp [hqa]

lemma kSquarefree_prod_of_primaryPrimes {s : Finset (𝓞 K7)}
    (hs : ∀ p ∈ s, IsPrimaryPrime p) :
    kSquarefree (∏ p ∈ s, p) := by
  have hne : ∏ p ∈ s, p ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => (hs p hp).2.ne_zero
  refine ⟨hne, fun q hq => ?_⟩
  have hqs : q ∈ s := by rwa [kPrimeFactors_prod_of_primaryPrimes hs] at hq
  rw [kVal_prod_of_primaryPrimes hs (hs q hqs)]
  simp [hqs]

private lemma sum_powerset_neg_one_pow_card_eq_zero {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) : ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card = 0 := by
  obtain ⟨a, ha⟩ := hs
  have hsplit : s = insert a (s.erase a) := (Finset.insert_erase ha).symm
  rw [hsplit, Finset.powerset_insert]
  have hdisj : Disjoint (s.erase a).powerset (Finset.image (insert a) (s.erase a).powerset) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_powerset] at ht1
    rw [Finset.mem_image] at ht2
    obtain ⟨u, _, rfl⟩ := ht2
    exact (Finset.notMem_erase a s) (ht1 (Finset.mem_insert_self a u))
  rw [Finset.sum_union hdisj]
  have himg : ∑ t ∈ Finset.image (insert a) (s.erase a).powerset, (-1 : ℤ) ^ t.card =
      - ∑ t ∈ (s.erase a).powerset, (-1 : ℤ) ^ t.card := by
    rw [Finset.sum_image]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hna : a ∉ t := fun h => (Finset.notMem_erase a s) (Finset.mem_powerset.1 ht h)
      rw [Finset.card_insert_of_notMem hna, pow_succ]
      ring
    · intro t1 ht1 t2 ht2 heq
      have hna1 : a ∉ t1 := fun h => (Finset.notMem_erase a s) (Finset.mem_powerset.1 ht1 h)
      have hna2 : a ∉ t2 := fun h => (Finset.notMem_erase a s) (Finset.mem_powerset.1 ht2 h)
      have h1 := congrArg (fun u => u.erase a) heq
      simpa [Finset.erase_insert hna1, Finset.erase_insert hna2] using h1
  rw [himg, add_neg_cancel]

lemma sum_kDivisors_kMu {z : 𝓞 K7} (hz : z ≠ 0) :
    ∑ d ∈ kDivisors z, kMu d = if IsUnit z then 1 else 0 := by
  have hsub : ∑ d ∈ kDivisors z, kMu d =
      ∑ s ∈ (kPrimeFactors z).powerset, (-1 : ℤ) ^ s.card := by
    have hfilt : ∑ d ∈ kDivisors z, kMu d =
        ∑ d ∈ (kDivisors z).filter kSquarefree, (-1 : ℤ) ^ (kPrimeFactors d).card := by
      rw [← Finset.sum_filter_add_sum_filter_not (kDivisors z) kSquarefree]
      have hzero : ∑ d ∈ (kDivisors z).filter (fun d => ¬ kSquarefree d), kMu d = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        simp [kMu, (Finset.mem_filter.1 hd).2]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun d hd => ?_
      have h1 := (mem_kDivisors.1 (Finset.mem_filter.1 hd).1).2.1
      have h2 := (Finset.mem_filter.1 hd).2
      simp [kMu, h1, h2]
    rw [hfilt]
    symm
    refine Finset.sum_nbij (fun s => primary (∏ p ∈ s, p)) ?_ ?_ ?_ ?_
    · intro s hs
      have hsub_pf : s ⊆ kPrimeFactors z := Finset.mem_powerset.1 hs
      have hsp : ∀ p ∈ s, IsPrimaryPrime p := fun p hp => (mem_kPrimeFactors.1 (hsub_pf hp)).2.1
      have hprod_ne : ∏ p ∈ s, p ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun p hp => (hsp p hp).2.ne_zero
      have hdvd_z : primary (∏ p ∈ s, p) ∣ z := by
        rw [(primary_associated _).dvd_iff_dvd_left]
        rw [(associated_prod_kPrimeFactors z hz).dvd_iff_dvd_right]
        have h1 : ∏ p ∈ s, p ∣ ∏ p ∈ s, p ^ kVal z p := by
          refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
          have hp_mem := mem_kPrimeFactors.1 (hsub_pf hp)
          have hv : 1 ≤ kVal z p := (kVal_pos_iff hz hp_mem.2.1.2).2 hp_mem.2.2
          exact dvd_pow_self p (by omega)
        exact dvd_trans h1 (Finset.prod_dvd_prod_of_subset s (kPrimeFactors z) _ hsub_pf)
      refine Finset.mem_filter.2 ⟨mem_kDivisors.2 ⟨hz, isPrimary_primary hprod_ne, hdvd_z⟩, ?_⟩
      obtain ⟨hneq, hval⟩ := kSquarefree_prod_of_primaryPrimes hsp
      refine ⟨primary_ne_zero_iff.2 hneq, fun q hq => ?_⟩
      rw [kPrimeFactors_primary] at hq
      rw [kVal_primary hneq (mem_kPrimeFactors.1 hq).2.1.2]
      exact hval q hq
    · intro s1 hs1 s2 hs2 heq
      rw [Finset.mem_coe] at hs1 hs2
      dsimp only at heq
      have hsp1 : ∀ p ∈ s1, IsPrimaryPrime p := fun p hp =>
        (mem_kPrimeFactors.1 (Finset.mem_powerset.1 hs1 hp)).2.1
      have hsp2 : ∀ p ∈ s2, IsPrimaryPrime p := fun p hp =>
        (mem_kPrimeFactors.1 (Finset.mem_powerset.1 hs2 hp)).2.1
      have h1 : kPrimeFactors (primary (∏ p ∈ s1, p)) = s1 := by
        rw [kPrimeFactors_primary, kPrimeFactors_prod_of_primaryPrimes hsp1]
      have h2 : kPrimeFactors (primary (∏ p ∈ s2, p)) = s2 := by
        rw [kPrimeFactors_primary, kPrimeFactors_prod_of_primaryPrimes hsp2]
      rw [← h1, ← h2, heq]
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter, mem_kDivisors] at hd
      rcases hd with ⟨⟨_, hpd, hdz⟩, hsf⟩
      have hsub_pf : kPrimeFactors d ⊆ kPrimeFactors z := by
        intro p hp
        rw [mem_kPrimeFactors] at hp ⊢
        exact ⟨hz, hp.2.1, dvd_trans hp.2.2 hdz⟩
      refine ⟨kPrimeFactors d, Finset.mem_coe.2 (Finset.mem_powerset.2 hsub_pf), ?_⟩
      have hassoc := associated_prod_kPrimeFactors d hsf.1
      have hprod_eq : ∏ p ∈ kPrimeFactors d, p ^ kVal d p = ∏ p ∈ kPrimeFactors d, p := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have h1 : kVal d p ≤ 1 := hsf.2 p hp
        have h2 : 1 ≤ kVal d p :=
          (kVal_pos_iff hsf.1 (mem_kPrimeFactors.1 hp).2.1.2).2 (mem_kPrimeFactors.1 hp).2.2
        have heq1 : kVal d p = 1 := by omega
        rw [heq1, pow_one]
      rw [hprod_eq] at hassoc
      exact (associated_iff_primary_eq.1 hassoc).symm.trans (primary_eq_self hpd)
    · intro s hs
      have hsp : ∀ p ∈ s, IsPrimaryPrime p := fun p hp =>
        (mem_kPrimeFactors.1 (Finset.mem_powerset.1 hs hp)).2.1
      rw [kPrimeFactors_primary, kPrimeFactors_prod_of_primaryPrimes hsp]
  rw [hsub]
  by_cases hu : IsUnit z
  · simp only [hu, ↓reduceIte]
    have hemp : kPrimeFactors z = ∅ := by
      ext p; rw [mem_kPrimeFactors]; simp only [Finset.notMem_empty, iff_false, not_and]
      intro _ hpp hd; exact hpp.2.not_isUnit (isUnit_of_dvd_unit hd hu)
    rw [hemp]; simp
  · simp only [hu, ↓reduceIte]
    have hne : (kPrimeFactors z).Nonempty := by
      obtain ⟨q, hq, hqz⟩ := exists_prime_and_dvd_of_not_isUnit hz hu
      exact ⟨primary q, mem_kPrimeFactors.2 ⟨hz, isPrimaryPrime_primary hq,
        (primary_associated q).dvd_iff_dvd_left.2 hqz⟩⟩
    exact sum_powerset_neg_one_pow_card_eq_zero hne

/-- Coprimality of nonzero elements of `𝓞 K7` via disjoint primary prime factors. -/
def kCoprime (x y : 𝓞 K7) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ Disjoint (kPrimeFactors x) (kPrimeFactors y)

lemma kCoprime_symm {x y : 𝓞 K7} (h : kCoprime x y) : kCoprime y x :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

lemma kCoprime_iff_isCoprime {x y : 𝓞 K7} (hx : x ≠ 0) (hy : y ≠ 0) :
    kCoprime x y ↔ IsCoprime x y := by
  constructor
  · rintro ⟨_, _, hdisj⟩
    set g := IsBezout.gcd x y
    have hgx : g ∣ x := IsBezout.gcd_dvd_left x y
    have hgy : g ∣ y := IsBezout.gcd_dvd_right x y
    have hg0 : g ≠ 0 := fun h0 => hx (zero_dvd_iff.1 (h0 ▸ hgx))
    have hgu : IsUnit g := by
      by_contra hnu
      obtain ⟨q, hq, hqg⟩ := exists_prime_and_dvd_of_not_isUnit hg0 hnu
      have hp := isPrimaryPrime_primary hq
      have hpg : primary q ∣ g := (primary_associated q).dvd_iff_dvd_left.2 hqg
      have hpx : primary q ∈ kPrimeFactors x := mem_kPrimeFactors.2 ⟨hx, hp, dvd_trans hpg hgx⟩
      have hpy : primary q ∈ kPrimeFactors y := mem_kPrimeFactors.2 ⟨hy, hp, dvd_trans hpg hgy⟩
      exact Finset.disjoint_left.1 hdisj hpx hpy
    rcases hgu with ⟨u, hu⟩
    obtain ⟨a, b, hab⟩ : ∃ a b, a * x + b * y = g := IsBezout.gcd_eq_sum x y
    refine ⟨((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * a, ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * b, ?_⟩
    calc ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * a * x + ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * b * y
        = ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * (a * x + b * y) := by ring
      _ = ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * (u : 𝓞 K7) := by rw [hab, ← hu]
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  · intro hcop
    refine ⟨hx, hy, Finset.disjoint_left.2 fun p hpx hpy => ?_⟩
    have hpp := (mem_kPrimeFactors.1 hpx).2.1
    have hd1 := (mem_kPrimeFactors.1 hpx).2.2
    have hd2 := (mem_kPrimeFactors.1 hpy).2.2
    rcases hcop with ⟨a, b, hab⟩
    have hd1' : p ∣ a * x + b * y :=
      dvd_add (dvd_mul_of_dvd_right hd1 a) (dvd_mul_of_dvd_right hd2 b)
    rw [hab] at hd1'
    exact hpp.2.not_isUnit (isUnit_of_dvd_one hd1')

lemma kMu_mul_of_kCoprime {x y : 𝓞 K7} (h : kCoprime x y) :
    kMu (primary (x * y)) = kMu (primary x) * kMu (primary y) := by
  obtain ⟨hx, hy, hdisj⟩ := h
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have hpx : IsPrimary (primary x) := isPrimary_primary hx
  have hpy : IsPrimary (primary y) := isPrimary_primary hy
  have hpxy : IsPrimary (primary (x * y)) := isPrimary_primary hxy
  have hsf_iff : kSquarefree (primary (x * y)) ↔
      kSquarefree (primary x) ∧ kSquarefree (primary y) := by
    simp only [kSquarefree, primary_ne_zero_iff, hx, hy, hxy, ne_eq, not_false_eq_true, true_and]
    rw [kPrimeFactors_primary, kPrimeFactors_primary, kPrimeFactors_primary,
      kPrimeFactors_mul hx hy]
    constructor
    · intro hval
      refine ⟨fun p hp => ?_, fun p hp => ?_⟩
      · have hpp := (mem_kPrimeFactors.1 hp).2.1
        have h1 := hval p (Finset.mem_union_left _ hp)
        rw [kVal_primary hxy hpp.2, kVal_mul hx hy hpp.2] at h1
        rw [kVal_primary hx hpp.2]; omega
      · have hpp := (mem_kPrimeFactors.1 hp).2.1
        have h1 := hval p (Finset.mem_union_right _ hp)
        rw [kVal_primary hxy hpp.2, kVal_mul hx hy hpp.2] at h1
        rw [kVal_primary hy hpp.2]; omega
    · rintro ⟨hvx, hvy⟩ p hp
      rcases Finset.mem_union.1 hp with hpxm | hpym
      · have hpp := (mem_kPrimeFactors.1 hpxm).2.1
        have hny : p ∉ kPrimeFactors y := Finset.disjoint_left.1 hdisj hpxm
        rw [kVal_primary hxy hpp.2, kVal_mul hx hy hpp.2,
          kVal_eq_zero_of_not_mem hy hpp hny, add_zero]
        simpa [kVal_primary hx hpp.2] using hvx p hpxm
      · have hpp := (mem_kPrimeFactors.1 hpym).2.1
        have hnx : p ∉ kPrimeFactors x := Finset.disjoint_right.1 hdisj hpym
        rw [kVal_primary hxy hpp.2, kVal_mul hx hy hpp.2,
          kVal_eq_zero_of_not_mem hx hpp hnx, zero_add]
        simpa [kVal_primary hy hpp.2] using hvy p hpym
  unfold kMu
  by_cases hsx : kSquarefree (primary x)
  · by_cases hsy : kSquarefree (primary y)
    · have hsxy : kSquarefree (primary (x * y)) := hsf_iff.2 ⟨hsx, hsy⟩
      simp only [hpx, hpy, hpxy, hsx, hsy, hsxy, and_self, ↓reduceIte]
      rw [kPrimeFactors_primary, kPrimeFactors_primary, kPrimeFactors_primary,
        kPrimeFactors_mul hx hy, Finset.card_union_of_disjoint hdisj, pow_add]
    · have hsxy : ¬ kSquarefree (primary (x * y)) := fun h => hsy (hsf_iff.1 h).2
      simp only [hpx, hpy, hpxy, hsx, hsy, hsxy, and_false, and_true, ↓reduceIte, mul_zero]
  · have hsxy : ¬ kSquarefree (primary (x * y)) := fun h => hsx (hsf_iff.1 h).1
    simp only [hpx, hpy, hpxy, hsx, hsxy, and_false, ↓reduceIte, zero_mul]

/-- Mobius coprimality indicator on `𝓞 K7`. -/
lemma kMu_coprime_indicator {m r : 𝓞 K7} (hm : m ≠ 0) (hr : r ≠ 0) :
    (if IsCoprime m r then (1 : ℂ) else 0) =
      ∑ g ∈ kDivisors r, if g ∣ m then (kMu g : ℂ) else 0 := by
  let gcd_mr := IsBezout.gcd m r
  have hgcd0 : gcd_mr ≠ 0 :=
    fun h0 => hm (zero_dvd_iff.1 (h0 ▸ IsBezout.gcd_dvd_left m r))
  have hS_eq : (kDivisors r).filter (fun g => g ∣ m) = kDivisors gcd_mr := by
    ext g
    simp only [Finset.mem_filter, mem_kDivisors]
    constructor
    · rintro ⟨⟨_, hgp, hgr⟩, hgm⟩
      exact ⟨hgcd0, hgp, IsBezout.dvd_gcd hgm hgr⟩
    · rintro ⟨_, hgp, hgd⟩
      exact ⟨⟨hr, hgp, hgd.trans (IsBezout.gcd_dvd_right m r)⟩,
        hgd.trans (IsBezout.gcd_dvd_left m r)⟩
  have hunit_iff : IsUnit gcd_mr ↔ IsCoprime m r := by
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨a, b, hab⟩ : ∃ a b, a * m + b * r = gcd_mr := IsBezout.gcd_eq_sum m r
      refine ⟨((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * a, ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * b, ?_⟩
      calc ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * a * m + ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * b * r
          = ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * (a * m + b * r) := by ring
        _ = ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * (u : 𝓞 K7) := by rw [hab, ← hu]
        _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    · rintro ⟨a, b, hab⟩
      refine isUnit_of_dvd_one ?_
      rw [← hab]
      exact dvd_add ((IsBezout.gcd_dvd_left m r).mul_left a)
        ((IsBezout.gcd_dvd_right m r).mul_left b)
  rw [← Finset.sum_filter, hS_eq]
  have hsum := congrArg (Int.cast : ℤ → ℂ) (sum_kDivisors_kMu hgcd0)
  rw [Int.cast_sum] at hsum
  rw [hsum]
  by_cases hcop : IsCoprime m r
  · rw [ite_eq_left hcop, ite_eq_left (hunit_iff.2 hcop), Int.cast_one]
  · rw [ite_eq_right hcop, ite_eq_right (fun hu => hcop (hunit_iff.1 hu)), Int.cast_zero]

/-- Euler totient function on `𝓞 K7` via primary prime factorization. -/
def kPhi (d : 𝓞 K7) : ℕ :=
  if d = 0 then 0
  else ∏ p ∈ kPrimeFactors d, (CMGold.nrm p - 1) * CMGold.nrm p ^ (kVal d p - 1)

lemma kPhi_zero : kPhi 0 = 0 := by simp [kPhi]

lemma kPhi_one : kPhi 1 = 1 := by simp [kPhi, kPrimeFactors_one]

lemma kPhi_unit_mul {u d : 𝓞 K7} (hu : IsUnit u) : kPhi (u * d) = kPhi d := by
  by_cases hd : d = 0
  · subst hd; simp [kPhi]
  · have hud : u * d ≠ 0 := mul_ne_zero hu.ne_zero hd
    simp only [kPhi, hud, hd, ↓reduceIte, kPrimeFactors_unit_mul hu]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [kVal_unit_mul hu hd (mem_kPrimeFactors.1 hp).2.1.2]

lemma kPhi_primary (d : 𝓞 K7) : kPhi (primary d) = kPhi d := by
  rw [← primaryUnit_mul d, kPhi_unit_mul (primaryUnit_isUnit d)]

lemma kPhi_pos {d : 𝓞 K7} (hd : d ≠ 0) : 0 < kPhi d := by
  simp only [kPhi, hd, ↓reduceIte]
  refine Finset.prod_pos fun p hp => ?_
  have h2 : 2 ≤ CMGold.nrm p := nrm_prime_ge_two (mem_kPrimeFactors.1 hp).2.1.2
  exact Nat.mul_pos (by omega) (pow_pos (by omega) _)

lemma kPhi_le_nrm (d : 𝓞 K7) : kPhi d ≤ CMGold.nrm d := by
  by_cases hd : d = 0
  · subst hd; simp [kPhi, nrm_zero]
  · simp only [kPhi, hd, ↓reduceIte]
    rw [nrm_eq_prod_kPrimeFactors hd]
    refine Finset.prod_le_prod fun p hp => ?_
    have hv : 1 ≤ kVal d p :=
      (kVal_pos_iff hd (mem_kPrimeFactors.1 hp).2.1.2).2 (mem_kPrimeFactors.1 hp).2.2
    calc (CMGold.nrm p - 1) * CMGold.nrm p ^ (kVal d p - 1)
        ≤ CMGold.nrm p * CMGold.nrm p ^ (kVal d p - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = CMGold.nrm p ^ (kVal d p - 1 + 1) := by rw [pow_succ, mul_comm]
      _ = CMGold.nrm p ^ kVal d p := by rw [Nat.sub_add_cancel hv]

lemma kPhi_prime {p : 𝓞 K7} (hp : Prime p) : kPhi p = CMGold.nrm p - 1 := by
  rw [← kPhi_primary, ← nrm_primary]
  have hpp := isPrimaryPrime_primary hp
  simp only [kPhi, hpp.2.ne_zero, ↓reduceIte, kPrimeFactors_prime hpp, Finset.prod_singleton,
    kVal_self_of_prime hpp.2, Nat.sub_self, pow_zero, mul_one]

lemma kPhi_prime_pow {p : 𝓞 K7} (hp : Prime p) {k : ℕ} (hk : 1 ≤ k) :
    kPhi (p ^ k) = (CMGold.nrm p - 1) * CMGold.nrm p ^ (k - 1) := by
  have hpp := isPrimaryPrime_primary hp
  have hpow : kPhi (p ^ k) = kPhi (primary p ^ k) := by
    rcases (primary_associated p).symm with ⟨v, hv⟩
    have hvk : p ^ k * (v : 𝓞 K7) ^ k = primary p ^ k := by rw [← mul_pow, hv]
    rw [← hvk, mul_comm, ← Units.val_pow_eq_pow_val, kPhi_unit_mul (v ^ k).isUnit]
  rw [hpow, ← nrm_primary]
  have hne : primary p ^ k ≠ 0 := pow_ne_zero k hpp.2.ne_zero
  simp only [kPhi, hne, ↓reduceIte, kPrimeFactors_pow hpp.2.ne_zero hk,
    kPrimeFactors_prime hpp, Finset.prod_singleton, kVal_pow hpp.2.ne_zero hpp.2 k,
    kVal_self_of_prime hpp.2, mul_one]

lemma kPhi_mul_of_kCoprime {x y : 𝓞 K7} (h : kCoprime x y) :
    kPhi (x * y) = kPhi x * kPhi y := by
  obtain ⟨hx, hy, hdisj⟩ := h
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  simp only [kPhi, hx, hy, hxy, ↓reduceIte, kPrimeFactors_mul hx hy, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := (mem_kPrimeFactors.1 hp).2.1
    have hny : p ∉ kPrimeFactors y := Finset.disjoint_left.1 hdisj hp
    rw [kVal_mul hx hy hpp.2, kVal_eq_zero_of_not_mem hy hpp hny, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := (mem_kPrimeFactors.1 hp).2.1
    have hnx : p ∉ kPrimeFactors x := Finset.disjoint_right.1 hdisj hp
    rw [kVal_mul hx hy hpp.2, kVal_eq_zero_of_not_mem hx hpp hnx, zero_add]

lemma kPhi_eq_nrm_mul_prod {d : 𝓞 K7} (hd : d ≠ 0) :
    (kPhi d : ℝ) = (CMGold.nrm d : ℝ) * ∏ p ∈ kPrimeFactors d, (1 - 1 / (CMGold.nrm p : ℝ)) := by
  simp only [kPhi, hd, ↓reduceIte]
  rw [nrm_eq_prod_kPrimeFactors hd]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := (mem_kPrimeFactors.1 hp).2.1
  have h2 : 2 ≤ CMGold.nrm p := nrm_prime_ge_two hpp.2
  have hv : 1 ≤ kVal d p := (kVal_pos_iff hd hpp.2).2 (mem_kPrimeFactors.1 hp).2.2
  have hnp0 : (CMGold.nrm p : ℝ) ≠ 0 := by positivity
  have hpow : (CMGold.nrm p : ℝ) ^ kVal d p =
      (CMGold.nrm p : ℝ) * (CMGold.nrm p : ℝ) ^ (kVal d p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hv, pow_succ, mul_comm]
  rw [hpow, Nat.cast_sub (by omega : 1 ≤ CMGold.nrm p), Nat.cast_one]
  field_simp

lemma kPhi_mul_ge {x y : 𝓞 K7} (hx : x ≠ 0) (hy : y ≠ 0) :
    kPhi x * kPhi y ≤ kPhi (x * y) := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  suffices h : ((kPhi x * kPhi y : ℕ) : ℝ) ≤ (kPhi (x * y) : ℝ) by exact_mod_cast h
  rw [Nat.cast_mul, kPhi_eq_nrm_mul_prod hx, kPhi_eq_nrm_mul_prod hy,
    kPhi_eq_nrm_mul_prod hxy, CMGold.nrm_mul, Nat.cast_mul, kPrimeFactors_mul hx hy]
  have hprod_le :
      (∏ p ∈ kPrimeFactors x, (1 - 1 / (CMGold.nrm p : ℝ))) *
      (∏ p ∈ kPrimeFactors y, (1 - 1 / (CMGold.nrm p : ℝ))) ≤
      ∏ p ∈ kPrimeFactors x ∪ kPrimeFactors y, (1 - 1 / (CMGold.nrm p : ℝ)) := by
    have hsplit := Finset.prod_union_inter (s₁ := kPrimeFactors x) (s₂ := kPrimeFactors y)
      (f := fun p => 1 - 1 / (CMGold.nrm p : ℝ))
    rw [← hsplit]
    have hpos_union :
        0 ≤ ∏ p ∈ kPrimeFactors x ∪ kPrimeFactors y, (1 - 1 / (CMGold.nrm p : ℝ)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hne : CMGold.nrm p ≠ 0 := by
        rcases Finset.mem_union.1 hp with h1 | h2
        · exact ((nrm_pos_iff p).2 (mem_kPrimeFactors.1 h1).2.1.2.ne_zero).ne'
        · exact ((nrm_pos_iff p).2 (mem_kPrimeFactors.1 h2).2.1.2.ne_zero).ne'
      have hge1 : (1 : ℝ) ≤ CMGold.nrm p := by exact_mod_cast Nat.pos_of_ne_zero hne
      have : 1 / (CMGold.nrm p : ℝ) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
      linarith
    have hle1_inter :
        ∏ p ∈ kPrimeFactors x ∩ kPrimeFactors y, (1 - 1 / (CMGold.nrm p : ℝ)) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun p hp => ?_) (fun p hp => ?_)
      all_goals
        have h2 := nrm_prime_ge_two (mem_kPrimeFactors.1 (Finset.mem_inter.1 hp).1).2.1.2
        have hge1 : (1 : ℝ) ≤ CMGold.nrm p := by exact_mod_cast (by omega : 1 ≤ CMGold.nrm p)
        have hle : 1 / (CMGold.nrm p : ℝ) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
        have hpos : (0 : ℝ) ≤ 1 / (CMGold.nrm p : ℝ) := by positivity
        linarith
    nlinarith
  calc ((CMGold.nrm x : ℝ) * ∏ p ∈ kPrimeFactors x, (1 - 1 / (CMGold.nrm p : ℝ))) *
        ((CMGold.nrm y : ℝ) * ∏ p ∈ kPrimeFactors y, (1 - 1 / (CMGold.nrm p : ℝ)))
      = (CMGold.nrm x : ℝ) * (CMGold.nrm y : ℝ) *
        ((∏ p ∈ kPrimeFactors x, (1 - 1 / (CMGold.nrm p : ℝ))) *
         (∏ p ∈ kPrimeFactors y, (1 - 1 / (CMGold.nrm p : ℝ)))) := by ring
    _ ≤ (CMGold.nrm x : ℝ) * (CMGold.nrm y : ℝ) *
        ∏ p ∈ kPrimeFactors x ∪ kPrimeFactors y, (1 - 1 / (CMGold.nrm p : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)

lemma kPhi_le_of_dvd {a b : 𝓞 K7} (hb : b ≠ 0) (hab : a ∣ b) : kPhi a ≤ kPhi b := by
  rcases hab with ⟨q, rfl⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hb
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hb
  calc kPhi a = kPhi a * 1 := (mul_one _).symm
    _ ≤ kPhi a * kPhi q := Nat.mul_le_mul_left _ (kPhi_pos hq0)
    _ ≤ kPhi (a * q) := kPhi_mul_ge ha0 hq0

lemma sum_kDivisors_kMu_div_nrm {d : 𝓞 K7} (hd : d ≠ 0) :
    ∑ e ∈ kDivisors d, (kMu e : ℝ) / (CMGold.nrm e : ℝ) = (kPhi d : ℝ) / (CMGold.nrm d : ℝ) := by
  have hgn0 : (CMGold.nrm d : ℝ) ≠ 0 := by
    exact_mod_cast ((nrm_pos_iff d).2 hd).ne'
  rw [kPhi_eq_nrm_mul_prod hd, mul_div_cancel_left₀ _ hgn0]
  have hprod : ∏ p ∈ kPrimeFactors d, (1 - 1 / (CMGold.nrm p : ℝ)) =
      ∑ s ∈ (kPrimeFactors d).powerset,
        ((-1 : ℝ) ^ s.card / ∏ p ∈ s, (CMGold.nrm p : ℝ)) := by
    have hsub : ∀ p ∈ kPrimeFactors d,
        (1 : ℝ) - 1 / (CMGold.nrm p : ℝ) = 1 + (-(1 / (CMGold.nrm p : ℝ))) := fun _ _ => by ring
    rw [Finset.prod_congr rfl hsub, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_neg, Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div]
  rw [hprod]
  have hfilt : ∑ e ∈ kDivisors d, (kMu e : ℝ) / (CMGold.nrm e : ℝ) =
      ∑ e ∈ (kDivisors d).filter kSquarefree,
        ((-1 : ℝ) ^ (kPrimeFactors e).card) / (CMGold.nrm e : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (kDivisors d) kSquarefree]
    have hzero : ∑ e ∈ (kDivisors d).filter (fun e => ¬ kSquarefree e),
        (kMu e : ℝ) / (CMGold.nrm e : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      simp [kMu, (Finset.mem_filter.1 he).2]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun e he => ?_
    have h1 := (mem_kDivisors.1 (Finset.mem_filter.1 he).1).2.1
    have h2 := (Finset.mem_filter.1 he).2
    simp [kMu, h1, h2]
  rw [hfilt]
  symm
  refine Finset.sum_nbij (fun s => primary (∏ p ∈ s, p)) ?_ ?_ ?_ ?_
  · intro s hs
    have hsub_pf : s ⊆ kPrimeFactors d := Finset.mem_powerset.1 hs
    have hsp : ∀ p ∈ s, IsPrimaryPrime p := fun p hp => (mem_kPrimeFactors.1 (hsub_pf hp)).2.1
    have hprod_ne : ∏ p ∈ s, p ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => (hsp p hp).2.ne_zero
    have hdvd_d : primary (∏ p ∈ s, p) ∣ d := by
      rw [(primary_associated _).dvd_iff_dvd_left]
      rw [(associated_prod_kPrimeFactors d hd).dvd_iff_dvd_right]
      have h1 : ∏ p ∈ s, p ∣ ∏ p ∈ s, p ^ kVal d p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
        have hp_mem := mem_kPrimeFactors.1 (hsub_pf hp)
        have hv : 1 ≤ kVal d p := (kVal_pos_iff hd hp_mem.2.1.2).2 hp_mem.2.2
        exact dvd_pow_self p (by omega)
      exact dvd_trans h1 (Finset.prod_dvd_prod_of_subset s (kPrimeFactors d) _ hsub_pf)
    refine Finset.mem_filter.2 ⟨mem_kDivisors.2 ⟨hd, isPrimary_primary hprod_ne, hdvd_d⟩, ?_⟩
    obtain ⟨hneq, hval⟩ := kSquarefree_prod_of_primaryPrimes hsp
    refine ⟨primary_ne_zero_iff.2 hneq, fun q hq => ?_⟩
    rw [kPrimeFactors_primary] at hq
    rw [kVal_primary hneq (mem_kPrimeFactors.1 hq).2.1.2]
    exact hval q hq
  · intro s1 hs1 s2 hs2 heq
    rw [Finset.mem_coe] at hs1 hs2
    dsimp only at heq
    have hsp1 : ∀ p ∈ s1, IsPrimaryPrime p := fun p hp =>
      (mem_kPrimeFactors.1 (Finset.mem_powerset.1 hs1 hp)).2.1
    have hsp2 : ∀ p ∈ s2, IsPrimaryPrime p := fun p hp =>
      (mem_kPrimeFactors.1 (Finset.mem_powerset.1 hs2 hp)).2.1
    have h1 : kPrimeFactors (primary (∏ p ∈ s1, p)) = s1 := by
      rw [kPrimeFactors_primary, kPrimeFactors_prod_of_primaryPrimes hsp1]
    have h2 : kPrimeFactors (primary (∏ p ∈ s2, p)) = s2 := by
      rw [kPrimeFactors_primary, kPrimeFactors_prod_of_primaryPrimes hsp2]
    rw [← h1, ← h2, heq]
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter, mem_kDivisors] at he
    rcases he with ⟨⟨_, hpe, hed⟩, hsf⟩
    have hsub_pf : kPrimeFactors e ⊆ kPrimeFactors d := by
      intro p hp
      rw [mem_kPrimeFactors] at hp ⊢
      exact ⟨hd, hp.2.1, dvd_trans hp.2.2 hed⟩
    refine ⟨kPrimeFactors e, Finset.mem_coe.2 (Finset.mem_powerset.2 hsub_pf), ?_⟩
    have hassoc := associated_prod_kPrimeFactors e hsf.1
    have hprod_eq : ∏ p ∈ kPrimeFactors e, p ^ kVal e p = ∏ p ∈ kPrimeFactors e, p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have h1 : kVal e p ≤ 1 := hsf.2 p hp
      have h2 : 1 ≤ kVal e p :=
        (kVal_pos_iff hsf.1 (mem_kPrimeFactors.1 hp).2.1.2).2 (mem_kPrimeFactors.1 hp).2.2
      have heq1 : kVal e p = 1 := by omega
      rw [heq1, pow_one]
    rw [hprod_eq] at hassoc
    exact (associated_iff_primary_eq.1 hassoc).symm.trans (primary_eq_self hpe)
  · intro s hs
    have hsp : ∀ p ∈ s, IsPrimaryPrime p := fun p hp =>
      (mem_kPrimeFactors.1 (Finset.mem_powerset.1 hs hp)).2.1
    rw [kPrimeFactors_primary, kPrimeFactors_prod_of_primaryPrimes hsp, nrm_primary, nrm_prod]
    push_cast; rfl

private lemma card_qMod_dvd_filter {d e : 𝓞 K7} (hd : d ≠ 0) (hed : e ∣ d)
    [Fintype (CMGold.QMod d)] :
    (Finset.univ.filter (fun x : CMGold.QMod d => ∃ y : CMGold.QMod d, x = CMGold.qModMk d e * y)).card =
      CMGold.nrm d / CMGold.nrm e := by
  obtain ⟨q, hq⟩ := hed
  have he0 : e ≠ 0 := fun h0 => hd (by rw [hq, h0, zero_mul])
  have hq0 : q ≠ 0 := fun h0 => hd (by rw [hq, h0, mul_zero])
  let _ : Fintype (CMGold.QMod q) := CMGold.fintypeQMod hq0
  have hdiv : CMGold.nrm d / CMGold.nrm e = CMGold.nrm q := by
    rw [hq, CMGold.nrm_mul, Nat.mul_div_cancel_left _ ((nrm_pos_iff e).2 he0)]
  rw [hdiv, ← CMGold.card_qMod hq0]
  let f : CMGold.QMod q → CMGold.QMod d :=
    fun y => CMGold.qModMk d (e * Classical.choose (CMGold.qModMk_surjective q y))
  have hf : ∀ a : 𝓞 K7, f (CMGold.qModMk q a) = CMGold.qModMk d (e * a) := by
    intro a
    dsimp only [f]
    have ha : CMGold.qModMk q (Classical.choose (CMGold.qModMk_surjective q (CMGold.qModMk q a))) =
        CMGold.qModMk q a :=
      Classical.choose_spec (CMGold.qModMk_surjective q (CMGold.qModMk q a))
    rw [CMGold.qModMk_eq_iff] at ha
    rcases ha with ⟨k, hk⟩
    rw [CMGold.qModMk_eq_iff, hq]
    exact ⟨k, by linear_combination e * hk⟩
  symm
  refine Finset.card_bij (fun y _ => f y) ?_ ?_ ?_
  · intro y _
    obtain ⟨a, rfl⟩ := CMGold.qModMk_surjective q y
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, CMGold.qModMk d a, ?_⟩
    rw [hf a, map_mul]
  · intro y1 _ y2 _ heq
    obtain ⟨a1, rfl⟩ := CMGold.qModMk_surjective q y1
    obtain ⟨a2, rfl⟩ := CMGold.qModMk_surjective q y2
    rw [hf a1, hf a2, CMGold.qModMk_eq_iff, hq] at heq
    rcases heq with ⟨k, hk⟩
    rw [CMGold.qModMk_eq_iff]
    exact ⟨k, mul_left_cancel₀ he0 (by linear_combination hk)⟩
  · intro x hx
    rcases Finset.mem_filter.1 hx with ⟨_, y, rfl⟩
    obtain ⟨a, rfl⟩ := CMGold.qModMk_surjective d y
    refine ⟨CMGold.qModMk q a, Finset.mem_univ _, ?_⟩
    rw [hf a, map_mul]

/-- `CMGold.qTotient d = kPhi d` for every nonzero `d : 𝓞 K7`, linking character orthogonality
directly to the Euler product `kPhi d`. -/
lemma qTotient_eq_kPhi {d : 𝓞 K7} (hd : d ≠ 0) : CMGold.qTotient d = kPhi d := by
  let _ : Fintype (CMGold.QMod d) := CMGold.fintypeQMod hd
  let _ : Fintype (CMGold.QMod d)ˣ := Fintype.ofFinite _
  rw [← CMGold.card_qMod_units_eq_qTotient hd]
  suffices hreal : (Fintype.card (CMGold.QMod d)ˣ : ℝ) = (kPhi d : ℝ) by exact_mod_cast hreal
  have hcard_units : (Fintype.card (CMGold.QMod d)ˣ : ℝ) =
      ∑ x : CMGold.QMod d, if IsUnit x then (1 : ℝ) else 0 := by
    have hnat : Fintype.card (CMGold.QMod d)ˣ =
        (Finset.univ.filter (fun x : CMGold.QMod d => IsUnit x)).card := by
      refine Finset.card_bij (fun (u : (CMGold.QMod d)ˣ) _ => (u : CMGold.QMod d)) ?_ ?_ ?_
      · intro u _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u.isUnit⟩
      · intro u1 _ u2 _ h; exact Units.ext h
      · intro x hx
        rcases Finset.mem_filter.1 hx with ⟨_, hu⟩
        exact ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩
    rw [hnat, Finset.sum_boole]
  have hind : ∀ x : CMGold.QMod d, (if IsUnit x then (1 : ℝ) else 0) =
      ∑ e ∈ kDivisors d,
        if (∃ y : CMGold.QMod d, x = CMGold.qModMk d e * y) then (kMu e : ℝ) else 0 := by
    intro x
    obtain ⟨a, rfl⟩ := CMGold.qModMk_surjective d x
    have hdiv_iff : ∀ e ∈ kDivisors d,
        (∃ y : CMGold.QMod d, CMGold.qModMk d a = CMGold.qModMk d e * y) ↔ e ∣ a := by
      intro e he
      have hed : e ∣ d := (mem_kDivisors.1 he).2.2
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨b, rfl⟩ := CMGold.qModMk_surjective d y
        rw [← map_mul, CMGold.qModMk_eq_iff] at hy
        rcases dvd_trans hed hy with ⟨k, hk⟩
        exact ⟨b + k, by linear_combination hk⟩
      · rintro ⟨b, rfl⟩
        exact ⟨CMGold.qModMk d b, by rw [map_mul]⟩
    have ha_iff : IsCoprime a d ↔ IsUnit (CMGold.qModMk d a) := CMGold.isUnit_qModMk_iff.symm
    let g := IsBezout.gcd a d
    have hg0 : g ≠ 0 := fun h0 => hd (zero_dvd_iff.1 (h0 ▸ IsBezout.gcd_dvd_right a d))
    have hg_div : kDivisors g = (kDivisors d).filter (fun e => e ∣ a) := by
      ext e
      simp only [Finset.mem_filter, mem_kDivisors]
      constructor
      · rintro ⟨_, hpe, heg⟩
        exact ⟨⟨hd, hpe, dvd_trans heg (IsBezout.gcd_dvd_right a d)⟩,
          dvd_trans heg (IsBezout.gcd_dvd_left a d)⟩
      · rintro ⟨⟨_, hpe, hed⟩, hea⟩
        exact ⟨hg0, hpe, IsBezout.dvd_gcd hea hed⟩
    have hsum_eq : ∑ e ∈ kDivisors d,
        (if (∃ y : CMGold.QMod d, CMGold.qModMk d a = CMGold.qModMk d e * y) then (kMu e : ℝ) else 0) =
        ((∑ e ∈ kDivisors g, kMu e : ℤ) : ℝ) := by
      rw [hg_div, Int.cast_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun e he => by simp [hdiv_iff e he]
    rw [hsum_eq, sum_kDivisors_kMu hg0]
    have hunit_iff : IsUnit (CMGold.qModMk d a) ↔ IsUnit g := by
      rw [← ha_iff]
      constructor
      · rintro ⟨u, v, huv⟩
        refine isUnit_of_dvd_one ?_
        rw [← huv]
        exact dvd_add ((IsBezout.gcd_dvd_left a d).mul_left u)
          ((IsBezout.gcd_dvd_right a d).mul_left v)
      · rintro ⟨u, hu⟩
        obtain ⟨r, s, hrs⟩ : ∃ r s, r * a + s * d = g := IsBezout.gcd_eq_sum a d
        refine ⟨((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * r, ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * s, ?_⟩
        calc ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * r * a + ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * s * d
            = ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * (r * a + s * d) := by ring
          _ = ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7) * (u : 𝓞 K7) := by rw [hrs, ← hu]
          _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    by_cases hu : IsUnit (CMGold.qModMk d a)
    · simp [hu, hunit_iff.1 hu]
    · simp [hu, mt hunit_iff.2 hu]
  rw [hcard_units, Finset.sum_congr rfl (fun x _ => hind x), Finset.sum_comm]
  calc ∑ e ∈ kDivisors d, ∑ x : CMGold.QMod d,
        (if (∃ y : CMGold.QMod d, x = CMGold.qModMk d e * y) then (kMu e : ℝ) else 0)
      = ∑ e ∈ kDivisors d, (kMu e : ℝ) * ((CMGold.nrm d / CMGold.nrm e : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun e he => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
          card_qMod_dvd_filter hd (mem_kDivisors.1 he).2.2]
    _ = (CMGold.nrm d : ℝ) * ∑ e ∈ kDivisors d, (kMu e : ℝ) / (CMGold.nrm e : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        have hed : CMGold.nrm e ∣ CMGold.nrm d := nrm_dvd_of_dvd (mem_kDivisors.1 he).2.2
        have he0 : (CMGold.nrm e : ℝ) ≠ 0 := by
          exact_mod_cast ((nrm_pos_iff e).2 (isPrimary_ne_zero (mem_kDivisors.1 he).2.1)).ne'
        rw [Nat.cast_div hed he0]
        ring
    _ = (kPhi d : ℝ) := by
        rw [sum_kDivisors_kMu_div_nrm hd]
        have hd0 : (CMGold.nrm d : ℝ) ≠ 0 := by exact_mod_cast ((nrm_pos_iff d).2 hd).ne'
        field_simp

/-- Divisor count function on `𝓞 K7` (counting primary divisors). -/
def kTau (z : 𝓞 K7) : ℕ := (kDivisors z).card

lemma kTau_one : kTau 1 = 1 := by simp [kTau, kDivisors_one]

lemma kTau_unit_mul {u z : 𝓞 K7} (hu : IsUnit u) : kTau (u * z) = kTau z := by
  simp [kTau, kDivisors_unit_mul hu]

lemma kTau_primary (z : 𝓞 K7) : kTau (primary z) = kTau z := by
  rw [← primaryUnit_mul z, kTau_unit_mul (primaryUnit_isUnit z)]

lemma kVal_prod_prime_pows {s : Finset (𝓞 K7)} (hs : ∀ p ∈ s, IsPrimaryPrime p)
    (e : 𝓞 K7 → ℕ) {q : 𝓞 K7} (hq : IsPrimaryPrime q) :
    kVal (∏ p ∈ s, p ^ e p) q = if q ∈ s then e q else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
    by_contra hne
    have hd : q ∣ 1 := (kVal_pos_iff one_ne_zero hq.2).1 (Nat.pos_of_ne_zero hne)
    exact hq.2.not_isUnit (isUnit_of_dvd_one hd)
  | @insert a t hat ih =>
    have ha := hs a (Finset.mem_insert_self a t)
    have ha_ne : a ^ e a ≠ 0 := pow_ne_zero _ ha.2.ne_zero
    have ht_ne : ∏ p ∈ t, p ^ e p ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp =>
        pow_ne_zero _ (hs p (Finset.mem_insert_of_mem hp)).2.ne_zero
    rw [Finset.prod_insert hat, kVal_mul ha_ne ht_ne hq.2,
      ih (fun p hp => hs p (Finset.mem_insert_of_mem hp)), kVal_pow ha.2.ne_zero hq.2]
    by_cases hqa : q = a
    · subst hqa
      simp only [Finset.mem_insert_self, ↓reduceIte, hat, add_zero, kVal_self_of_prime ha.2,
        mul_one]
    · have hval_a : kVal a q = 0 := by
        by_contra hne
        have hd : q ∣ a := (kVal_pos_iff ha.2.ne_zero hq.2).1 (Nat.pos_of_ne_zero hne)
        exact primaryPrime_not_dvd_of_ne hq ha hqa hd
      rw [hval_a, mul_zero, zero_add]; simp [hqa]

lemma kTau_eq_prod_kPrimeFactors {z : 𝓞 K7} (hz : z ≠ 0) :
    kTau z = ∏ p ∈ kPrimeFactors z, (kVal z p + 1) := by
  unfold kTau
  let S := Fintype.piFinset (fun p : kPrimeFactors z => Finset.range (kVal z p.1 + 1))
  have hcardS : S.card = ∏ p ∈ kPrimeFactors z, (kVal z p + 1) := by
    rw [Fintype.card_piFinset]
    simp only [Finset.card_range]
    exact Finset.prod_coe_sort (kPrimeFactors z) (fun p => kVal z p + 1)
  rw [← hcardS]
  symm
  refine Finset.card_bij (fun f _ => primary (∏ p ∈ (kPrimeFactors z).attach, p.1 ^ f p)) ?_ ?_ ?_
  · intro f hf
    have hsp : ∀ p ∈ kPrimeFactors z, IsPrimaryPrime p :=
      fun p hp => (mem_kPrimeFactors.1 hp).2.1
    have hprod_ne : ∏ p ∈ (kPrimeFactors z).attach, p.1 ^ f p ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ (hsp p.1 p.2).2.ne_zero
    have hdvd : primary (∏ p ∈ (kPrimeFactors z).attach, p.1 ^ f p) ∣ z := by
      rw [(primary_associated _).dvd_iff_dvd_left]
      rw [(associated_prod_kPrimeFactors z hz).dvd_iff_dvd_right]
      rw [← Finset.prod_attach (kPrimeFactors z) (fun p => p ^ kVal z p)]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
      have hle : f p < kVal z p.1 + 1 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hf p)
      exact pow_dvd_pow p.1 (by omega)
    exact mem_kDivisors.2 ⟨hz, isPrimary_primary hprod_ne, hdvd⟩
  · intro f1 _ f2 _ heq
    have hsp : ∀ p ∈ kPrimeFactors z, IsPrimaryPrime p :=
      fun p hp => (mem_kPrimeFactors.1 hp).2.1
    let g1 : 𝓞 K7 → ℕ := fun p => if h : p ∈ kPrimeFactors z then f1 ⟨p, h⟩ else 0
    let g2 : 𝓞 K7 → ℕ := fun p => if h : p ∈ kPrimeFactors z then f2 ⟨p, h⟩ else 0
    have hrew1 : ∏ p ∈ (kPrimeFactors z).attach, p.1 ^ f1 p =
        ∏ p ∈ kPrimeFactors z, p ^ g1 p := by
      rw [← Finset.prod_attach (kPrimeFactors z) (fun p => p ^ g1 p)]
      exact Finset.prod_congr rfl fun p _ => by simp [g1, p.2]
    have hrew2 : ∏ p ∈ (kPrimeFactors z).attach, p.1 ^ f2 p =
        ∏ p ∈ kPrimeFactors z, p ^ g2 p := by
      rw [← Finset.prod_attach (kPrimeFactors z) (fun p => p ^ g2 p)]
      exact Finset.prod_congr rfl fun p _ => by simp [g2, p.2]
    rw [hrew1, hrew2] at heq
    have hne1 : ∏ p ∈ kPrimeFactors z, p ^ g1 p ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hsp p hp).2.ne_zero
    have hne2 : ∏ p ∈ kPrimeFactors z, p ^ g2 p ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hsp p hp).2.ne_zero
    ext ⟨q, hq⟩
    have hv := congrArg (fun w => kVal w q) heq
    rw [kVal_primary hne1 (hsp q hq).2, kVal_primary hne2 (hsp q hq).2,
      kVal_prod_prime_pows hsp g1 (hsp q hq), kVal_prod_prime_pows hsp g2 (hsp q hq)] at hv
    simpa [g1, g2, hq] using hv
  · intro d hd
    rcases mem_kDivisors.1 hd with ⟨_, hpd, hdz⟩
    have hd0 : d ≠ 0 := isPrimary_ne_zero hpd
    let f : kPrimeFactors z → ℕ := fun p => kVal d p.1
    have hfS : f ∈ S := by
      rw [Fintype.mem_piFinset]
      intro ⟨p, hp⟩
      rw [Finset.mem_range]
      have hpp := (mem_kPrimeFactors.1 hp).2.1
      have hle : kVal d p ≤ kVal z p :=
        (pow_dvd_iff_le_kVal hz hpp.2 (kVal d p)).1 (dvd_trans (pow_kVal_dvd hd0 hpp.2) hdz)
      dsimp only [f]; omega
    refine ⟨f, hfS, ?_⟩
    have hsub : kPrimeFactors d ⊆ kPrimeFactors z := by
      intro p hp
      rw [mem_kPrimeFactors] at hp ⊢
      exact ⟨hz, hp.2.1, dvd_trans hp.2.2 hdz⟩
    have hprod_eq : ∏ p ∈ (kPrimeFactors z).attach, p.1 ^ f p =
        ∏ p ∈ kPrimeFactors d, p ^ kVal d p := by
      rw [Finset.prod_attach (kPrimeFactors z) (fun p => p ^ kVal d p)]
      symm
      refine Finset.prod_subset hsub fun p hpz hpnot => ?_
      rw [kVal_eq_zero_of_not_mem hd0 (mem_kPrimeFactors.1 hpz).2.1 hpnot, pow_zero]
    rw [hprod_eq]
    exact (associated_iff_primary_eq.1 (associated_prod_kPrimeFactors d hd0)).symm.trans
      (primary_eq_self hpd)

lemma kTau_mul_le {x y : 𝓞 K7} (hx : x ≠ 0) (hy : y ≠ 0) :
    kTau (x * y) ≤ kTau x * kTau y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  rw [kTau_eq_prod_kPrimeFactors hxy, kTau_eq_prod_kPrimeFactors hx, kTau_eq_prod_kPrimeFactors hy,
    kPrimeFactors_mul hx hy]
  have hrx : ∏ p ∈ kPrimeFactors x, (kVal x p + 1) =
      ∏ p ∈ kPrimeFactors x ∪ kPrimeFactors y, (kVal x p + 1) := by
    refine Finset.prod_subset Finset.subset_union_left fun p hp hnx => ?_
    have hpp : IsPrimaryPrime p := by
      rcases Finset.mem_union.1 hp with h1 | h2
      · exact absurd h1 hnx
      · exact (mem_kPrimeFactors.1 h2).2.1
    rw [kVal_eq_zero_of_not_mem hx hpp hnx, zero_add]
  have hry : ∏ p ∈ kPrimeFactors y, (kVal y p + 1) =
      ∏ p ∈ kPrimeFactors x ∪ kPrimeFactors y, (kVal y p + 1) := by
    refine Finset.prod_subset Finset.subset_union_right fun p hp hny => ?_
    have hpp : IsPrimaryPrime p := by
      rcases Finset.mem_union.1 hp with h1 | h2
      · exact (mem_kPrimeFactors.1 h1).2.1
      · exact absurd h2 hny
    rw [kVal_eq_zero_of_not_mem hy hpp hny, zero_add]
  rw [hrx, hry, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun p hp => ?_
  have hpp : IsPrimaryPrime p := by
    rcases Finset.mem_union.1 hp with h1 | h2
    · exact (mem_kPrimeFactors.1 h1).2.1
    · exact (mem_kPrimeFactors.1 h2).2.1
  rw [kVal_mul hx hy hpp.2]
  nlinarith

lemma nrm_div_kPhi_le_kTau {d : 𝓞 K7} (hd : d ≠ 0) :
    (CMGold.nrm d : ℝ) / (kPhi d : ℝ) ≤ (kTau d : ℝ) := by
  have hphi_pos : (0 : ℝ) < (kPhi d : ℝ) := by exact_mod_cast kPhi_pos hd
  rw [div_le_iff₀ hphi_pos, kPhi_eq_nrm_mul_prod hd, kTau_eq_prod_kPrimeFactors hd, Nat.cast_prod]
  have hprod_ge : (1 : ℝ) ≤
      (∏ p ∈ kPrimeFactors d, (1 - 1 / (CMGold.nrm p : ℝ))) *
      (∏ p ∈ kPrimeFactors d, ((kVal d p + 1 : ℕ) : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    have hfactor : ∀ p ∈ kPrimeFactors d,
        (1 : ℝ) ≤ (1 - 1 / (CMGold.nrm p : ℝ)) * ((kVal d p + 1 : ℕ) : ℝ) := by
      intro p hp
      have hpp := (mem_kPrimeFactors.1 hp).2.1
      have h2 : 2 ≤ CMGold.nrm p := nrm_prime_ge_two hpp.2
      have hv : 1 ≤ kVal d p := (kVal_pos_iff hd hpp.2).2 (mem_kPrimeFactors.1 hp).2.2
      have hnp_ge2 : (2 : ℝ) ≤ (CMGold.nrm p : ℝ) := by exact_mod_cast h2
      have hval_ge2 : (2 : ℝ) ≤ ((kVal d p + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ kVal d p + 1)
      have hinv_le : 1 / (CMGold.nrm p : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hnp_ge2
      have h1 : (1 / 2 : ℝ) ≤ 1 - 1 / (CMGold.nrm p : ℝ) := by linarith
      nlinarith
    generalize hs : kPrimeFactors d = s at hfactor ⊢
    clear hs hd
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat]
      have ha := hfactor a (Finset.mem_insert_self a t)
      have ht := ih (fun p hp => hfactor p (Finset.mem_insert_of_mem hp))
      nlinarith
  have hgn0 : (0 : ℝ) ≤ (CMGold.nrm d : ℝ) := Nat.cast_nonneg _
  calc (CMGold.nrm d : ℝ) = (CMGold.nrm d : ℝ) * 1 := (mul_one _).symm
    _ ≤ (CMGold.nrm d : ℝ) * ((∏ p ∈ kPrimeFactors d, (1 - 1 / (CMGold.nrm p : ℝ))) *
          (∏ p ∈ kPrimeFactors d, ((kVal d p + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod_ge hgn0
    _ = (∏ p ∈ kPrimeFactors d, ((kVal d p + 1 : ℕ) : ℝ)) *
          ((CMGold.nrm d : ℝ) * ∏ p ∈ kPrimeFactors d, (1 - 1 / (CMGold.nrm p : ℝ))) := by ring

/-! ### Part 7: Higher divisor moments, `1 / kPhi` bounds, and `kPrimaryLcm` -/

private lemma sum_le_sum_of_injOn_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : β → ℝ} (i : α → β)
    (hmaps : ∀ a ∈ s, i a ∈ t)
    (hinj : ∀ a1 ∈ s, ∀ a2 ∈ s, i a1 = i a2 → a1 = a2)
    (hf : ∀ b ∈ t, 0 ≤ f b) :
    ∑ a ∈ s, f (i a) ≤ ∑ b ∈ t, f b := by
  calc ∑ a ∈ s, f (i a)
      = ∑ b ∈ s.image i, f b := (Finset.sum_image hinj).symm
    _ ≤ ∑ b ∈ t, f b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hmaps) fun b hb _ => hf b hb

/-- `k`-th moment of `kTau(a) / N(a)` over `kPrimaryBall X`. -/
lemma sum_kTau_pow_div_nrm_le (k : ℕ) {X : ℕ} (_hX : 1 ≤ X) :
    ∑ a ∈ kPrimaryBall X, ((kTau a : ℝ) ^ k) / (CMGold.nrm a : ℝ) ≤
      (2 * kBallConst * (Real.log (X : ℝ) + 1)) ^ (2 ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero, pow_one]
    exact sum_inv_nrm_le X
  | succ k ih =>
    have hstep : ∑ a ∈ kPrimaryBall X, ((kTau a : ℝ) ^ (k + 1)) / (CMGold.nrm a : ℝ) ≤
        ∑ a ∈ kPrimaryBall X, ∑ d ∈ kDivisors a,
          (((kTau d : ℝ) ^ k) / (CMGold.nrm d : ℝ)) *
            (((kTau (primary (kDiv a d)) : ℝ) ^ k) / (CMGold.nrm (primary (kDiv a d)) : ℝ)) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have ha0 : a ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 ha).1
      have htau_pow : ((kTau a : ℝ) ^ (k + 1)) ≤
          ∑ d ∈ kDivisors a, ((kTau d : ℝ) ^ k) * ((kTau (primary (kDiv a d)) : ℝ) ^ k) := by
        have h1 : (kTau a : ℝ) ^ (k + 1) = ∑ _d ∈ kDivisors a, (kTau a : ℝ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul, pow_succ', kTau]
        rw [h1]
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_dvd : d ∣ a := (mem_kDivisors.1 hd).2.2
        have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_kDivisors.1 hd).2.1
        have hq0 : primary (kDiv a d) ≠ 0 :=
          primary_ne_zero_iff.2 (kDiv_ne_zero ha0 hd_dvd)
        have hass : Associated (d * primary (kDiv a d)) a := by
          have h2' := (primary_associated (kDiv a d)).mul_left d
          rwa [mul_kDiv hd_dvd] at h2'
        have htau_le : kTau a ≤ kTau d * kTau (primary (kDiv a d)) := by
          rcases hass with ⟨u, hu⟩
          conv_lhs => rw [← hu, mul_comm (d * primary (kDiv a d)) (u : 𝓞 K7),
            kTau_unit_mul u.isUnit]
          exact kTau_mul_le hd0 hq0
        have htau_r : (kTau a : ℝ) ≤ (kTau d : ℝ) * (kTau (primary (kDiv a d)) : ℝ) := by
          exact_mod_cast htau_le
        calc (kTau a : ℝ) ^ k
            ≤ ((kTau d : ℝ) * (kTau (primary (kDiv a d)) : ℝ)) ^ k :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) htau_r k
          _ = (kTau d : ℝ) ^ k * (kTau (primary (kDiv a d)) : ℝ) ^ k := mul_pow _ _ _
      calc ((kTau a : ℝ) ^ (k + 1)) / (CMGold.nrm a : ℝ)
          ≤ (∑ d ∈ kDivisors a,
              ((kTau d : ℝ) ^ k) * ((kTau (primary (kDiv a d)) : ℝ) ^ k)) / (CMGold.nrm a : ℝ) :=
            div_le_div_of_nonneg_right htau_pow (Nat.cast_nonneg _)
        _ = ∑ d ∈ kDivisors a,
              (((kTau d : ℝ) ^ k) * ((kTau (primary (kDiv a d)) : ℝ) ^ k)) / (CMGold.nrm a : ℝ) :=
            Finset.sum_div _ _ _
        _ = ∑ d ∈ kDivisors a,
              (((kTau d : ℝ) ^ k) / (CMGold.nrm d : ℝ)) *
                (((kTau (primary (kDiv a d)) : ℝ) ^ k) /
                  (CMGold.nrm (primary (kDiv a d)) : ℝ)) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd_dvd : d ∣ a := (mem_kDivisors.1 hd).2.2
            have hgn : (CMGold.nrm a : ℝ) =
                (CMGold.nrm d : ℝ) * (CMGold.nrm (primary (kDiv a d)) : ℝ) := by
              rw [nrm_primary, ← Nat.cast_mul, ← CMGold.nrm_mul, mul_kDiv hd_dvd]
            rw [hgn, mul_div_mul_comm]
    have hbij : ∑ a ∈ kPrimaryBall X, ∑ d ∈ kDivisors a,
          (((kTau d : ℝ) ^ k) / (CMGold.nrm d : ℝ)) *
            (((kTau (primary (kDiv a d)) : ℝ) ^ k) / (CMGold.nrm (primary (kDiv a d)) : ℝ)) ≤
        (∑ d ∈ kPrimaryBall X, ((kTau d : ℝ) ^ k) / (CMGold.nrm d : ℝ)) *
          (∑ e ∈ kPrimaryBall X, ((kTau e : ℝ) ^ k) / (CMGold.nrm e : ℝ)) := by
      let f : 𝓞 K7 → ℝ := fun z => ((kTau z : ℝ) ^ k) / (CMGold.nrm z : ℝ)
      have hf_nn : ∀ z, 0 ≤ f z := fun z => by dsimp only [f]; positivity
      rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_sigma']
      change ∑ x ∈ (kPrimaryBall X).sigma kDivisors, f x.2 * f (primary (kDiv x.1 x.2)) ≤
        ∑ p ∈ (kPrimaryBall X) ×ˢ (kPrimaryBall X), f p.1 * f p.2
      refine sum_le_sum_of_injOn_nonneg (f := fun p : 𝓞 K7 × 𝓞 K7 => f p.1 * f p.2)
        (fun x : (_ : 𝓞 K7) × 𝓞 K7 => (x.2, primary (kDiv x.1 x.2))) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_sigma.1 hx with ⟨ha, hd⟩
        rcases mem_kPrimaryBall.1 ha with ⟨hap, haX⟩
        rcases mem_kDivisors.1 hd with ⟨_, hdp, hd_dvd⟩
        have ha0 : x.1 ≠ 0 := isPrimary_ne_zero hap
        have hd0 : x.2 ≠ 0 := isPrimary_ne_zero hdp
        have hq0 : kDiv x.1 x.2 ≠ 0 := kDiv_ne_zero ha0 hd_dvd
        have hgn : CMGold.nrm x.1 = CMGold.nrm x.2 * CMGold.nrm (kDiv x.1 x.2) := by
          rw [← CMGold.nrm_mul, mul_kDiv hd_dvd]
        have hd_le : CMGold.nrm x.2 ≤ X :=
          (Nat.le_mul_of_pos_right _ ((nrm_pos_iff _).2 hq0)).trans (hgn ▸ haX)
        have hq_le : CMGold.nrm (primary (kDiv x.1 x.2)) ≤ X := by
          rw [nrm_primary]
          exact (Nat.le_mul_of_pos_left _ ((nrm_pos_iff _).2 hd0)).trans (hgn ▸ haX)
        exact Finset.mem_product.2 ⟨mem_kPrimaryBall.2 ⟨hdp, hd_le⟩,
          mem_kPrimaryBall.2 ⟨isPrimary_primary hq0, hq_le⟩⟩
      · intro x1 hx1 x2 hx2 heq
        rcases Finset.mem_sigma.1 hx1 with ⟨ha1, hd1⟩
        rcases Finset.mem_sigma.1 hx2 with ⟨ha2, hd2⟩
        have h2 : x1.2 = x2.2 := congrArg Prod.fst heq
        have hq : primary (kDiv x1.1 x1.2) = primary (kDiv x2.1 x2.2) := congrArg Prod.snd heq
        have h1 : x1.1 = x2.1 := by
          have hass1 : Associated (x1.2 * primary (kDiv x1.1 x1.2)) x1.1 := by
            have h := (primary_associated (kDiv x1.1 x1.2)).mul_left x1.2
            rwa [mul_kDiv (mem_kDivisors.1 hd1).2.2] at h
          have hass2 : Associated (x1.2 * primary (kDiv x1.1 x1.2)) x2.1 := by
            rw [hq, h2]
            have h := (primary_associated (kDiv x2.1 x2.2)).mul_left x2.2
            rwa [mul_kDiv (mem_kDivisors.1 hd2).2.2] at h
          exact primary_unique (mem_kPrimaryBall.1 ha1).1 (mem_kPrimaryBall.1 ha2).1
            (hass1.symm.trans hass2)
        cases x1; cases x2; simp only at h1 h2; subst h1; subst h2; rfl
      · intro p _; exact mul_nonneg (hf_nn p.1) (hf_nn p.2)
    have hnn : 0 ≤ ∑ d ∈ kPrimaryBall X, ((kTau d : ℝ) ^ k) / (CMGold.nrm d : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    calc ∑ a ∈ kPrimaryBall X, ((kTau a : ℝ) ^ (k + 1)) / (CMGold.nrm a : ℝ)
        ≤ (∑ d ∈ kPrimaryBall X, ((kTau d : ℝ) ^ k) / (CMGold.nrm d : ℝ)) *
            (∑ e ∈ kPrimaryBall X, ((kTau e : ℝ) ^ k) / (CMGold.nrm e : ℝ)) := hstep.trans hbij
      _ ≤ (2 * kBallConst * (Real.log (X : ℝ) + 1)) ^ (2 ^ k) *
            (2 * kBallConst * (Real.log (X : ℝ) + 1)) ^ (2 ^ k) :=
          mul_le_mul ih ih hnn (by
            have hlog := Real.log_natCast_nonneg X
            have hkb := kBallConst_pos.le
            positivity)
      _ = (2 * kBallConst * (Real.log (X : ℝ) + 1)) ^ (2 ^ (k + 1)) := by
          rw [← pow_add, pow_succ, mul_two]

/-- `k`-th moment of `kTau(a)` over `kPrimaryBall X`. -/
lemma sum_kTau_pow_le (k : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    ∑ a ∈ kPrimaryBall X, (kTau a : ℝ) ^ k ≤
      (X : ℝ) * (2 * kBallConst * (Real.log (X : ℝ) + 1)) ^ (2 ^ k) := by
  calc ∑ a ∈ kPrimaryBall X, (kTau a : ℝ) ^ k
      ≤ ∑ a ∈ kPrimaryBall X, (X : ℝ) * (((kTau a : ℝ) ^ k) / (CMGold.nrm a : ℝ)) := by
        refine Finset.sum_le_sum fun a ha => ?_
        rcases mem_kPrimaryBall.1 ha with ⟨hpa, haX⟩
        have hgn_pos : (0 : ℝ) < (CMGold.nrm a : ℝ) := by
          exact_mod_cast (nrm_pos_iff a).2 (isPrimary_ne_zero hpa)
        have haX_r : (CMGold.nrm a : ℝ) ≤ (X : ℝ) := by exact_mod_cast haX
        rw [mul_div_assoc', le_div_iff₀ hgn_pos]
        calc (kTau a : ℝ) ^ k * (CMGold.nrm a : ℝ)
            ≤ (kTau a : ℝ) ^ k * (X : ℝ) := mul_le_mul_of_nonneg_left haX_r (by positivity)
          _ = (X : ℝ) * (kTau a : ℝ) ^ k := mul_comm _ _
    _ = (X : ℝ) * ∑ a ∈ kPrimaryBall X, ((kTau a : ℝ) ^ k) / (CMGold.nrm a : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (X : ℝ) * (2 * kBallConst * (Real.log (X : ℝ) + 1)) ^ (2 ^ k) :=
        mul_le_mul_of_nonneg_left (sum_kTau_pow_div_nrm_le k hX) (Nat.cast_nonneg X)

/-- Sum of `1 / kPhi d` over `kPrimaryBall X`. -/
lemma sum_inv_kPhi_le {X : ℕ} (hX : 1 ≤ X) :
    ∑ d ∈ kPrimaryBall X, (1 : ℝ) / (kPhi d : ℝ) ≤
      (2 * kBallConst * (Real.log (X : ℝ) + 1)) ^ 2 := by
  have h1 : ∑ d ∈ kPrimaryBall X, (1 : ℝ) / (kPhi d : ℝ) ≤
      ∑ d ∈ kPrimaryBall X, ((kTau d : ℝ) ^ 1) / (CMGold.nrm d : ℝ) := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 hd).1
    have hn0 : (0 : ℝ) < (CMGold.nrm d : ℝ) := by exact_mod_cast (nrm_pos_iff d).2 hd0
    have hle := nrm_div_kPhi_le_kTau hd0
    rw [pow_one]
    have hdiv := div_le_div_of_nonneg_right hle hn0.le
    have hlhs : ((CMGold.nrm d : ℝ) / (kPhi d : ℝ)) / (CMGold.nrm d : ℝ) = 1 / (kPhi d : ℝ) := by
      field_simp [hn0.ne']
    rwa [hlhs] at hdiv
  simpa using h1.trans (sum_kTau_pow_div_nrm_le 1 hX)

/-- Primary least common multiple of two nonzero elements of `𝓞 K7`. -/
def kPrimaryLcm (g h : 𝓞 K7) : 𝓞 K7 :=
  primary (∏ p ∈ kPrimeFactors g ∪ kPrimeFactors h, p ^ max (kVal g p) (kVal h p))

lemma kPrimaryLcm_isPrimary {g h : 𝓞 K7} (_hg : g ≠ 0) (_hh : h ≠ 0) :
    IsPrimary (kPrimaryLcm g h) := by
  unfold kPrimaryLcm
  refine isPrimary_primary (Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ ?_)
  rcases Finset.mem_union.1 hp with hpg | hph
  · exact (mem_kPrimeFactors.1 hpg).2.1.2.ne_zero
  · exact (mem_kPrimeFactors.1 hph).2.1.2.ne_zero

lemma kPrimaryLcm_ne_zero {g h : 𝓞 K7} (hg : g ≠ 0) (hh : h ≠ 0) :
    kPrimaryLcm g h ≠ 0 :=
  isPrimary_ne_zero (kPrimaryLcm_isPrimary hg hh)

lemma dvd_kPrimaryLcm_left {g h : 𝓞 K7} (hg : g ≠ 0) : g ∣ kPrimaryLcm g h := by
  unfold kPrimaryLcm
  have hass := associated_prod_kPrimeFactors g hg
  have hsub : kPrimeFactors g ⊆ kPrimeFactors g ∪ kPrimeFactors h := Finset.subset_union_left
  have hdvd1 : (∏ p ∈ kPrimeFactors g, p ^ kVal g p) ∣
      ∏ p ∈ kPrimeFactors g ∪ kPrimeFactors h, p ^ max (kVal g p) (kVal h p) := by
    have hsplit2 : ∏ p ∈ kPrimeFactors g ∪ kPrimeFactors h, p ^ max (kVal g p) (kVal h p) =
        (∏ p ∈ kPrimeFactors g, p ^ max (kVal g p) (kVal h p)) *
          ∏ p ∈ (kPrimeFactors g ∪ kPrimeFactors h) \ kPrimeFactors g,
            p ^ max (kVal g p) (kVal h p) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
    rw [hsplit2]
    refine dvd_mul_of_dvd_left ?_ _
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p (le_max_left _ _)
  exact (hass.dvd.trans hdvd1).trans (primary_associated _).symm.dvd

lemma dvd_kPrimaryLcm_right {g h : 𝓞 K7} (hh : h ≠ 0) : h ∣ kPrimaryLcm g h := by
  unfold kPrimaryLcm
  have hass := associated_prod_kPrimeFactors h hh
  have hsub : kPrimeFactors h ⊆ kPrimeFactors g ∪ kPrimeFactors h := Finset.subset_union_right
  have hdvd1 : (∏ p ∈ kPrimeFactors h, p ^ kVal h p) ∣
      ∏ p ∈ kPrimeFactors g ∪ kPrimeFactors h, p ^ max (kVal g p) (kVal h p) := by
    have hsplit2 : ∏ p ∈ kPrimeFactors g ∪ kPrimeFactors h, p ^ max (kVal g p) (kVal h p) =
        (∏ p ∈ kPrimeFactors h, p ^ max (kVal g p) (kVal h p)) *
          ∏ p ∈ (kPrimeFactors g ∪ kPrimeFactors h) \ kPrimeFactors h,
            p ^ max (kVal g p) (kVal h p) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
    rw [hsplit2]
    refine dvd_mul_of_dvd_left ?_ _
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow p (le_max_right _ _)
  exact (hass.dvd.trans hdvd1).trans (primary_associated _).symm.dvd

lemma kPrimaryLcm_dvd {g h r : 𝓞 K7} (hg : g ≠ 0) (hh : h ≠ 0) (hr : r ≠ 0)
    (hgr : g ∣ r) (hhr : h ∣ r) : kPrimaryLcm g h ∣ r := by
  unfold kPrimaryLcm
  have hsub : kPrimeFactors g ∪ kPrimeFactors h ⊆ kPrimeFactors r := by
    intro p hp
    rcases Finset.mem_union.1 hp with hpg | hph
    · rcases mem_kPrimeFactors.1 hpg with ⟨_, hpp, hpg'⟩
      exact mem_kPrimeFactors.2 ⟨hr, hpp, hpg'.trans hgr⟩
    · rcases mem_kPrimeFactors.1 hph with ⟨_, hpp, hph'⟩
      exact mem_kPrimeFactors.2 ⟨hr, hpp, hph'.trans hhr⟩
  have hsplit : ∏ p ∈ kPrimeFactors r, p ^ kVal r p =
      (∏ p ∈ kPrimeFactors g ∪ kPrimeFactors h, p ^ kVal r p) *
        ∏ p ∈ kPrimeFactors r \ (kPrimeFactors g ∪ kPrimeFactors h), p ^ kVal r p := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
  have hdvd : (∏ p ∈ kPrimeFactors g ∪ kPrimeFactors h, p ^ max (kVal g p) (kVal h p)) ∣
      ∏ p ∈ kPrimeFactors r, p ^ kVal r p := by
    rw [hsplit]
    refine dvd_mul_of_dvd_left ?_ _
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p ?_
    have hpr : Prime p := (mem_kPrimeFactors.1 (hsub hp)).2.1.2
    exact max_le ((pow_dvd_iff_le_kVal hr hpr _).1 ((pow_kVal_dvd hg hpr).trans hgr))
      ((pow_dvd_iff_le_kVal hr hpr _).1 ((pow_kVal_dvd hh hpr).trans hhr))
  exact ((primary_associated _).dvd.trans hdvd).trans
    (associated_prod_kPrimeFactors r hr).symm.dvd

/-- Sum of `1 / kPhi (primary (c * r))` over primary `r` divisible by both `g` and `h`. -/
lemma sum_inv_kPhi_common_multiples {Q : ℕ} (hQ : 1 ≤ Q) {c g h : 𝓞 K7}
    (hc : IsPrimary c) (hg : IsPrimary g) (hh : IsPrimary h) :
    ∑ r ∈ (kPrimaryBall Q).filter (fun r => CMGold.nrm c * CMGold.nrm r ≤ Q ∧ g ∣ r ∧ h ∣ r),
        (1 : ℝ) / (kPhi (primary (c * r)) : ℝ) ≤
      (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 2 /
        ((kPhi c : ℝ) * (kPhi (kPrimaryLcm g h) : ℝ)) := by
  have hc0 : c ≠ 0 := isPrimary_ne_zero hc
  have hg0 : g ≠ 0 := isPrimary_ne_zero hg
  have hh0 : h ≠ 0 := isPrimary_ne_zero hh
  let l := kPrimaryLcm g h
  have hl0 : l ≠ 0 := kPrimaryLcm_ne_zero hg0 hh0
  let S := (kPrimaryBall Q).filter (fun r => CMGold.nrm c * CMGold.nrm r ≤ Q ∧ g ∣ r ∧ h ∣ r)
  have hstep1 : ∑ r ∈ S, (1 : ℝ) / (kPhi (primary (c * r)) : ℝ) ≤
      ((1 : ℝ) / ((kPhi c : ℝ) * (kPhi l : ℝ))) *
        ∑ r ∈ S, (1 : ℝ) / (kPhi (primary (kDiv r l)) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    rcases Finset.mem_filter.1 hr with ⟨hrB, _, hgr, hhr⟩
    have hr0 : r ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 hrB).1
    have hlr : l ∣ r := kPrimaryLcm_dvd hg0 hh0 hr0 hgr hhr
    have hq0 : primary (kDiv r l) ≠ 0 := primary_ne_zero_iff.2 (kDiv_ne_zero hr0 hlr)
    have hphi_ge : kPhi c * kPhi l * kPhi (primary (kDiv r l)) ≤ kPhi (primary (c * r)) := by
      have hass : Associated (l * primary (kDiv r l)) r := by
        have h1 := (primary_associated (kDiv r l)).mul_left l
        rwa [mul_kDiv hlr] at h1
      rcases hass with ⟨u, hu⟩
      conv_rhs => rw [kPhi_primary, ← hu,
        show c * (l * primary (kDiv r l) * (u : 𝓞 K7)) =
          (u : 𝓞 K7) * (c * (l * primary (kDiv r l))) by ring,
        kPhi_unit_mul u.isUnit]
      calc kPhi c * kPhi l * kPhi (primary (kDiv r l))
          = kPhi c * (kPhi l * kPhi (primary (kDiv r l))) := by ring
        _ ≤ kPhi c * kPhi (l * primary (kDiv r l)) :=
            Nat.mul_le_mul_left _ (kPhi_mul_ge hl0 hq0)
        _ ≤ kPhi (c * (l * primary (kDiv r l))) := kPhi_mul_ge hc0 (mul_ne_zero hl0 hq0)
    have hpos : (0 : ℝ) < (kPhi c : ℝ) * (kPhi l : ℝ) * (kPhi (primary (kDiv r l)) : ℝ) := by
      have := kPhi_pos hc0; have := kPhi_pos hl0; have := kPhi_pos hq0; positivity
    have hge_r : (kPhi c : ℝ) * (kPhi l : ℝ) * (kPhi (primary (kDiv r l)) : ℝ) ≤
        (kPhi (primary (c * r)) : ℝ) := by exact_mod_cast hphi_ge
    calc (1 : ℝ) / (kPhi (primary (c * r)) : ℝ)
        ≤ (1 : ℝ) / ((kPhi c : ℝ) * (kPhi l : ℝ) * (kPhi (primary (kDiv r l)) : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one hpos hge_r
      _ = ((1 : ℝ) / ((kPhi c : ℝ) * (kPhi l : ℝ))) *
            ((1 : ℝ) / (kPhi (primary (kDiv r l)) : ℝ)) := by ring
  have hstep2 : ∑ r ∈ S, (1 : ℝ) / (kPhi (primary (kDiv r l)) : ℝ) ≤
      ∑ q ∈ kPrimaryBall Q, (1 : ℝ) / (kPhi q : ℝ) := by
    refine sum_le_sum_of_injOn_nonneg (fun r => primary (kDiv r l)) ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.1 hr with ⟨hrB, _, hgr, hhr⟩
      rcases mem_kPrimaryBall.1 hrB with ⟨hrp, hrQ⟩
      have hr0 : r ≠ 0 := isPrimary_ne_zero hrp
      have hlr : l ∣ r := kPrimaryLcm_dvd hg0 hh0 hr0 hgr hhr
      have hdiv0 : kDiv r l ≠ 0 := kDiv_ne_zero hr0 hlr
      have hgn : CMGold.nrm r = CMGold.nrm l * CMGold.nrm (kDiv r l) := by
        rw [← CMGold.nrm_mul, mul_kDiv hlr]
      have hle : CMGold.nrm (primary (kDiv r l)) ≤ Q := by
        rw [nrm_primary]
        exact (Nat.le_mul_of_pos_left _ ((nrm_pos_iff l).2 hl0)).trans (hgn ▸ hrQ)
      exact mem_kPrimaryBall.2 ⟨isPrimary_primary hdiv0, hle⟩
    · intro r1 hr1 r2 hr2 heq
      rcases Finset.mem_filter.1 hr1 with ⟨hrB1, _, hgr1, hhr1⟩
      rcases Finset.mem_filter.1 hr2 with ⟨hrB2, _, hgr2, hhr2⟩
      have hrp1 := (mem_kPrimaryBall.1 hrB1).1
      have hrp2 := (mem_kPrimaryBall.1 hrB2).1
      have hlr1 := kPrimaryLcm_dvd hg0 hh0 (isPrimary_ne_zero hrp1) hgr1 hhr1
      have hlr2 := kPrimaryLcm_dvd hg0 hh0 (isPrimary_ne_zero hrp2) hgr2 hhr2
      have hass1 : Associated (l * primary (kDiv r1 l)) r1 := by
        have h1 := (primary_associated (kDiv r1 l)).mul_left l
        rwa [mul_kDiv hlr1] at h1
      have hass2 : Associated (l * primary (kDiv r1 l)) r2 := by
        rw [heq]
        have h1 := (primary_associated (kDiv r2 l)).mul_left l
        rwa [mul_kDiv hlr2] at h1
      exact primary_unique hrp1 hrp2 (hass1.symm.trans hass2)
    · intro q _; positivity
  have hcl_pos : (0 : ℝ) < (kPhi c : ℝ) * (kPhi l : ℝ) := by
    have := kPhi_pos hc0; have := kPhi_pos hl0; positivity
  calc ∑ r ∈ S, (1 : ℝ) / (kPhi (primary (c * r)) : ℝ)
      ≤ ((1 : ℝ) / ((kPhi c : ℝ) * (kPhi l : ℝ))) *
          ∑ q ∈ kPrimaryBall Q, (1 : ℝ) / (kPhi q : ℝ) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    _ ≤ ((1 : ℝ) / ((kPhi c : ℝ) * (kPhi l : ℝ))) *
          (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_kPhi_le hQ) (by positivity)
    _ = (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 2 /
          ((kPhi c : ℝ) * (kPhi l : ℝ)) := by ring

end Shanks7
end

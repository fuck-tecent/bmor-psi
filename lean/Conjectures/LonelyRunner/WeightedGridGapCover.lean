import Mathlib

namespace Conjectures.LonelyRunner.WeightedGridGapCoverAux

open MeasureTheory Set Filter Finset intervalIntegral
open scoped Classical

noncomputable section

/-! ### Part A: General helper lemmas on integer counting, `fract`, and `P_gen` -/

def φ (t : ℝ) : ℝ := Int.fract t * (1 - Int.fract t)

lemma φ_add_int (t : ℝ) (n : ℤ) : φ (t + n) = φ t := by
  simp [φ, Int.fract_add_intCast]

lemma φ_add_nat (t : ℝ) (n : ℕ) : φ (t + n) = φ t := by
  simpa using φ_add_int t (n : ℤ)

lemma ncard_int_Ioo_le (a L : ℝ) (n : ℕ) (hL : L ≤ n) :
    ({k : ℤ | a < (k : ℝ) ∧ (k : ℝ) < a + L}).ncard ≤ n := by
  have hsub : {k : ℤ | a < (k : ℝ) ∧ (k : ℝ) < a + L} ⊆
      ((Finset.Ico (⌊a⌋ + 1) (⌊a⌋ + 1 + (n : ℤ)) : Finset ℤ) : Set ℤ) := by
    intro k hk; simp only [Finset.mem_coe, Finset.mem_Ico]
    have h1 : ⌊a⌋ < k := Int.floor_lt.mpr hk.1
    have h2 : (k : ℝ) < ((⌊a⌋ + 1 + (n : ℤ) : ℤ) : ℝ) := by push_cast; linarith [hk.2, hL, Int.lt_floor_add_one a]
    have : k < ⌊a⌋ + 1 + (n : ℤ) := by exact_mod_cast h2
    omega
  calc ({k : ℤ | a < (k : ℝ) ∧ (k : ℝ) < a + L}).ncard
      ≤ ((Finset.Ico (⌊a⌋ + 1) (⌊a⌋ + 1 + (n : ℤ)) : Finset ℤ) : Set ℤ).ncard := ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = n := by rw [ncard_coe_finset, Int.card_Ico]; omega

lemma ncard_int_Ioo_eq_floor_sub (a b : ℝ) (hab : a ≤ b) (hb : ∀ k : ℤ, (k : ℝ) ≠ b) :
    (({k : ℤ | a < (k : ℝ) ∧ (k : ℝ) < b}).ncard : ℝ) = (⌊b⌋ : ℝ) - (⌊a⌋ : ℝ) := by
  have heq : {k : ℤ | a < (k : ℝ) ∧ (k : ℝ) < b} = ((Finset.Ioc ⌊a⌋ ⌊b⌋ : Finset ℤ) : Set ℤ) := by
    ext k; simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ioc]
    exact ⟨fun ⟨h1, h2⟩ => ⟨Int.floor_lt.mpr h1, Int.le_floor.mpr h2.le⟩,
      fun ⟨h1, h2⟩ => ⟨Int.floor_lt.mp h1, lt_of_le_of_ne (Int.le_floor.mp h2) (hb k)⟩⟩
  rw [heq, ncard_coe_finset, Int.card_Ioc]
  have htoNat : ((⌊b⌋ - ⌊a⌋).toNat : ℤ) = ⌊b⌋ - ⌊a⌋ := Int.toNat_of_nonneg (sub_nonneg.mpr (Int.floor_le_floor hab))
  rw [show (((⌊b⌋ - ⌊a⌋).toNat : ℕ) : ℝ) = (((⌊b⌋ - ⌊a⌋).toNat : ℤ) : ℝ) by norm_cast, htoNat, Int.cast_sub]

lemma intervalIntegrable_fract_comp_linear (c A a b : ℝ) :
    IntervalIntegrable (fun z : ℝ => Int.fract (c + A * z)) volume a b :=
  IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
    ((measurable_fract (R := ℝ)).comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable
    (ae_of_all _ fun z => by dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le)

lemma intervalIntegrable_fract (a b : ℝ) : IntervalIntegrable (Int.fract : ℝ → ℝ) volume a b := by
  simpa using intervalIntegrable_fract_comp_linear 0 1 a b

lemma integral_fract_int_step (n : ℤ) : ∫ t in (n : ℝ)..((n : ℝ) + 1), Int.fract t = 1 / 2 := by
  have hcongr : ∫ t in (n : ℝ)..((n : ℝ) + 1), Int.fract t = ∫ t in (n : ℝ)..((n : ℝ) + 1), (t - (n : ℝ)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬ t ≠ (n : ℝ) + 1} = 0)] with t ht hm
    rw [uIoc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)] at hm
    rw [Int.fract, Int.floor_eq_iff.mpr ⟨hm.1.le, lt_of_le_of_ne hm.2 ht⟩]
  rw [hcongr, integral_sub (f := fun t : ℝ => t) (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring

lemma integral_fract_zero_nat (k : ℕ) : ∫ t in (0 : ℝ)..(k : ℝ), Int.fract t = (k : ℝ) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := integral_add_adjacent_intervals (intervalIntegrable_fract 0 (k : ℝ)) (intervalIntegrable_fract (k : ℝ) ((k : ℝ) + 1))
    push_cast; rw [← h, ih]
    have hstep := integral_fract_int_step (k : ℤ); push_cast at hstep; rw [hstep]; ring

lemma integral_fract_zero_int (n : ℤ) : ∫ t in (0 : ℝ)..(n : ℝ), Int.fract t = (n : ℝ) / 2 := by
  cases n with
  | ofNat k => simpa using integral_fract_zero_nat k
  | negSucc k =>
    have hcomp := integral_comp_add_right (f := (Int.fract : ℝ → ℝ)) (a := (0 : ℝ)) (b := ((k + 1 : ℕ) : ℝ)) (d := (-(k + 1 : ℕ) : ℝ))
    simp only [zero_add, add_neg_cancel] at hcomp
    have hpos : ∫ t in (-(k + 1 : ℕ) : ℝ)..(0 : ℝ), Int.fract t = ((k + 1 : ℕ) : ℝ) / 2 := by
      rw [← hcomp, show ∫ t in (0 : ℝ)..((k + 1 : ℕ) : ℝ), Int.fract (t + (-(k + 1 : ℕ) : ℝ)) =
        ∫ t in (0 : ℝ)..((k + 1 : ℕ) : ℝ), Int.fract t from integral_congr fun t _ => by
          simpa using Int.fract_add_intCast t (-(k + 1 : ℕ) : ℤ), integral_fract_zero_nat]
    rw [integral_symm, show ((Int.negSucc k : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) by simp [Int.negSucc_eq], hpos]; ring

lemma integral_fract_zero (c : ℝ) : ∫ t in (0 : ℝ)..c, Int.fract t = c / 2 - φ c / 2 := by
  set n : ℤ := ⌊c⌋
  rw [← integral_add_adjacent_intervals (intervalIntegrable_fract 0 (n : ℝ)) (intervalIntegrable_fract (n : ℝ) c),
    integral_fract_zero_int n]
  have hcongr : ∫ t in (n : ℝ)..c, Int.fract t = ∫ t in (n : ℝ)..c, (t - (n : ℝ)) :=
    integral_congr fun t ht => by
      rw [uIcc_of_le (Int.floor_le c)] at ht
      rw [Int.fract, Int.floor_eq_iff.mpr ⟨ht.1, lt_of_le_of_lt ht.2 (Int.lt_floor_add_one c)⟩]
  rw [hcongr, integral_sub (f := fun t : ℝ => t) (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  simp only [φ, show Int.fract c = c - (n : ℝ) from rfl]; ring

lemma integral_fract (a b : ℝ) : ∫ t in a..b, Int.fract t = (b - a) / 2 + (φ a - φ b) / 2 := by
  rw [← integral_add_adjacent_intervals (intervalIntegrable_fract a 0) (intervalIntegrable_fract 0 b),
    integral_symm 0 a, integral_fract_zero a, integral_fract_zero b]; ring

lemma integral_fract_comp_linear (c A : ℝ) (hA : A ≠ 0) :
    ∫ z in (0 : ℝ)..1, Int.fract (c + A * z) = 1 / 2 + (φ c - φ (c + A)) / (2 * A) := by
  rw [show (fun z : ℝ => Int.fract (c + A * z)) = fun z => Int.fract (A * z + c) by ext z; ring_nf]
  have hcomp := integral_comp_mul_add (f := (Int.fract : ℝ → ℝ)) (a := (0 : ℝ)) (b := 1) hA c
  rw [show A * 0 + c = c by ring, show A * 1 + c = c + A by ring] at hcomp
  rw [hcomp, integral_fract c (c + A), smul_eq_mul]; field_simp [hA]; ring

def P_gen (θ A : ℝ) (d : ℕ) (z : ℝ) : ℝ :=
  ({k : ℤ | θ + A * z < (k : ℝ) ∧ (k : ℝ) < θ + A * z + (d : ℝ) * (1 - z)}.ncard : ℝ) / (d : ℝ)

lemma P_gen_symm (θ A : ℝ) (d : ℕ) (z : ℝ) : P_gen (-θ) ((d : ℝ) - A) d z = P_gen θ A d z := by
  unfold P_gen; congr 2
  refine BijOn.ncard_eq (f := fun k : ℤ => (d : ℤ) - k) ⟨?_, ?_, ?_⟩
  · intro k ⟨h1, h2⟩; simp only [mem_ofPred_eq, Int.cast_sub, Int.cast_natCast]; constructor <;> linarith
  · intro k₁ _ k₂ _ h; dsimp only at h; omega
  · intro k ⟨h1, h2⟩; exact ⟨(d : ℤ) - k, by simp only [mem_ofPred_eq, Int.cast_sub, Int.cast_natCast]; constructor <;> linarith, by dsimp only; omega⟩

lemma P_gen_ae_eq (θ A : ℝ) (d : ℕ) (hd : 0 < d) (hB : (d : ℝ) - A ≠ 0) :
    ∀ᵐ z ∂volume, z ∈ uIoc (0 : ℝ) 1 →
      P_gen θ A d z = (1 - z) + (Int.fract (θ + A * z) - Int.fract ((θ + (d : ℝ)) + (A - (d : ℝ)) * z)) / (d : ℝ) := by
  have hcount : Set.Countable {z : ℝ | ∃ k : ℤ, (k : ℝ) = (θ + (d : ℝ)) + (A - (d : ℝ)) * z} :=
    (countable_range fun k : ℤ => ((k : ℝ) - (θ + (d : ℝ))) / (A - (d : ℝ))).mono (by
      rintro z ⟨k, hk⟩; exact ⟨k, by have hne : A - (d : ℝ) ≠ 0 := fun h => hB (by linarith); field_simp [hne]; linarith⟩)
  have hae : ∀ᵐ z ∂volume, z ∉ {z : ℝ | ∃ k : ℤ, (k : ℝ) = (θ + (d : ℝ)) + (A - (d : ℝ)) * z} :=
    ae_iff.mpr (by simpa using hcount.measure_zero volume)
  filter_upwards [hae] with z hz hmem
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold P_gen
  rw [ncard_int_Ioo_eq_floor_sub _ _ (by nlinarith [hmem.2]) fun k hk => hz ⟨k, by linarith⟩,
    show θ + A * z + (d : ℝ) * (1 - z) = (θ + (d : ℝ)) + (A - (d : ℝ)) * z by ring]
  have h1 := Int.floor_add_fract ((θ + (d : ℝ)) + (A - (d : ℝ)) * z)
  have h2 := Int.floor_add_fract (θ + A * z)
  field_simp [hd_pos.ne']; linarith

lemma intervalIntegrable_P_gen (θ A : ℝ) (d : ℕ) (hd : 0 < d) (hB : (d : ℝ) - A ≠ 0) :
    IntervalIntegrable (P_gen θ A d) volume 0 1 := by
  have hlin : IntervalIntegrable
      (fun z : ℝ => (1 - z) + (Int.fract (θ + A * z) - Int.fract ((θ + (d : ℝ)) + (A - (d : ℝ)) * z)) / (d : ℝ))
      volume 0 1 :=
    (intervalIntegrable_const.sub (continuous_id.intervalIntegrable _ _)).add
      (((intervalIntegrable_fract_comp_linear θ A 0 1).sub
        (intervalIntegrable_fract_comp_linear (θ + (d : ℝ)) (A - (d : ℝ)) 0 1)).div_const (d : ℝ))
  refine hlin.congr_ae ?_
  show ∀ᵐ z ∂volume.restrict (uIoc (0 : ℝ) 1), _
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [P_gen_ae_eq θ A d hd hB] with z hz hmem; exact (hz hmem).symm

lemma intervalIntegrable_mul_P_gen (θ A : ℝ) (d : ℕ) (hd : 0 < d) (hB : (d : ℝ) - A ≠ 0) :
    IntervalIntegrable (fun z => z * P_gen θ A d z) volume 0 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
    (continuous_id.aestronglyMeasurable.mul (intervalIntegrable_P_gen θ A d hd hB).aestronglyMeasurable) ?_
  show ∀ᵐ z ∂volume.restrict (uIoc (0 : ℝ) 1), ‖z * P_gen θ A d z‖ ≤ 1
  rw [ae_restrict_iff' measurableSet_uIoc]; filter_upwards with z hz
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
  have hP0 : 0 ≤ P_gen θ A d z := div_nonneg (Nat.cast_nonneg _) hd_pos.le
  have hP1 : P_gen θ A d z ≤ 1 := by
    unfold P_gen; rw [div_le_one hd_pos]
    exact_mod_cast ncard_int_Ioo_le (θ + A * z) ((d : ℝ) * (1 - z)) d (by nlinarith [hz.1])
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz.1.le hP0)]; nlinarith [hz.1, hz.2]

lemma integral_P_gen_exact (θ A : ℝ) (d : ℕ) (hd : 0 < d) (hA : A ≠ 0) (hB : (d : ℝ) - A ≠ 0) :
    ∫ z in (0 : ℝ)..1, P_gen θ A d z = 1 / 2 + (φ θ - φ (θ + A)) / (2 * A * ((d : ℝ) - A)) := by
  rw [intervalIntegral.integral_congr_ae (P_gen_ae_eq θ A d hd hB)]
  have hid : IntervalIntegrable (fun z : ℝ => z) volume 0 1 := continuous_id.intervalIntegrable _ _
  have h2 := intervalIntegrable_fract_comp_linear θ A 0 1
  have h3 := intervalIntegrable_fract_comp_linear (θ + (d : ℝ)) (A - (d : ℝ)) 0 1
  rw [integral_add (intervalIntegrable_const.sub hid) ((h2.sub h3).div_const _),
    intervalIntegral.integral_div, integral_sub h2 h3, integral_sub intervalIntegrable_const hid,
    intervalIntegral.integral_const, integral_id]
  have hB' : A - (d : ℝ) ≠ 0 := fun h => hB (by linarith)
  rw [integral_fract_comp_linear θ A hA, integral_fract_comp_linear (θ + (d : ℝ)) (A - (d : ℝ)) hB',
    φ_add_nat θ d, show (θ + (d : ℝ)) + (A - (d : ℝ)) = θ + A by ring]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [smul_eq_mul]; field_simp [hA, hB, hB', hd_ne]; ring

private lemma sum_range_sub_real (d : ℕ) :
    ∑ m ∈ Finset.range d, ((d : ℝ) - (m : ℝ)) = (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,
      show ∑ m ∈ Finset.range k, (((k + 1 : ℕ) : ℝ) - (m : ℝ)) =
        (∑ m ∈ Finset.range k, ((k : ℝ) - (m : ℝ))) + ∑ _ ∈ Finset.range k, (1 : ℝ) by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ => by push_cast; ring, ih]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; ring

private lemma sum_range_odd_real (d : ℕ) :
    ∑ m ∈ Finset.range d, (2 * (m : ℝ) + 1) = (d : ℝ) ^ 2 := by
  induction d with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_sub_mul_odd_real (d : ℕ) :
    ∑ m ∈ Finset.range d, ((d : ℝ) - (m : ℝ)) * (2 * (m : ℝ) + 1) =
      (d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,
      show ∑ m ∈ Finset.range k, (((k + 1 : ℕ) : ℝ) - (m : ℝ)) * (2 * (m : ℝ) + 1) =
        (∑ m ∈ Finset.range k, ((k : ℝ) - (m : ℝ)) * (2 * (m : ℝ) + 1)) + ∑ m ∈ Finset.range k, (2 * (m : ℝ) + 1) by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ => by push_cast; ring,
      ih, sum_range_odd_real]; push_cast; ring

private lemma sub_uIcc_zero_one (d m : ℕ) (hm : m < d) :
    uIcc ((m : ℝ) / (d : ℝ)) (((m : ℝ) + 1) / (d : ℝ)) ⊆ uIcc (0 : ℝ) 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le (div_le_div_of_nonneg_right (by linarith) hd_pos.le)]
  intro z hz
  exact ⟨le_trans (div_nonneg (Nat.cast_nonneg m) hd_pos.le) hz.1,
    le_trans hz.2 ((div_le_one hd_pos).mpr (by have : (m + 1 : ℕ) ≤ d := hm; exact_mod_cast this))⟩

private lemma integral_zero_one_split (f : ℝ → ℝ) (d : ℕ) (hd : 0 < d)
    (hf : IntervalIntegrable f volume 0 1) :
    ∫ z in (0 : ℝ)..1, f z =
      ∑ m ∈ Finset.range d, ∫ z in ((m : ℝ) / (d : ℝ))..(((m : ℝ) + 1) / (d : ℝ)), f z := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have heq := sum_integral_adjacent_intervals (a := fun m : ℕ => (m : ℝ) / (d : ℝ)) (f := f) (μ := volume)
    fun k hk => by simpa [Nat.cast_add, Nat.cast_one] using hf.mono_set (sub_uIcc_zero_one d k hk)
  simp only [Nat.cast_zero, zero_div, div_self hd_pos.ne'] at heq
  rw [← heq]; exact Finset.sum_congr rfl fun m _ => by push_cast; rfl

private lemma P_gen_le_sub_div (θ A : ℝ) (d m : ℕ) (hm : m < d) {z : ℝ}
    (hz : (m : ℝ) / (d : ℝ) ≤ z) : P_gen θ A d z ≤ ((d : ℝ) - (m : ℝ)) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold P_gen; apply div_le_div_of_nonneg_right _ hd_pos.le
  have hL : (d : ℝ) * (1 - z) ≤ ((d - m : ℕ) : ℝ) := by rw [Nat.cast_sub hm.le]; linarith [(div_le_iff₀ hd_pos).mp hz]
  rw [← Nat.cast_sub hm.le]; exact_mod_cast ncard_int_Ioo_le (θ + A * z) ((d : ℝ) * (1 - z)) (d - m) hL

lemma integral_P_gen_le (θ A : ℝ) (d : ℕ) (hd : 0 < d) (hB : (d : ℝ) - A ≠ 0) :
    ∫ z in (0 : ℝ)..1, P_gen θ A d z ≤ ((d : ℝ) + 1) / (2 * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hP := intervalIntegrable_P_gen θ A d hd hB
  rw [integral_zero_one_split _ d hd hP]
  calc ∑ m ∈ Finset.range d, ∫ z in ((m : ℝ) / (d : ℝ))..(((m : ℝ) + 1) / (d : ℝ)), P_gen θ A d z
      ≤ ∑ m ∈ Finset.range d, ((d : ℝ) - (m : ℝ)) / ((d : ℝ) ^ 2) := Finset.sum_le_sum fun m hm => by
        rw [Finset.mem_range] at hm
        have hle : (m : ℝ) / (d : ℝ) ≤ ((m : ℝ) + 1) / (d : ℝ) := div_le_div_of_nonneg_right (by linarith) hd_pos.le
        calc ∫ z in ((m : ℝ) / (d : ℝ))..(((m : ℝ) + 1) / (d : ℝ)), P_gen θ A d z
            ≤ ∫ _ in ((m : ℝ) / (d : ℝ))..(((m : ℝ) + 1) / (d : ℝ)), ((d : ℝ) - (m : ℝ)) / (d : ℝ) :=
              integral_mono_on hle (hP.mono_set (sub_uIcc_zero_one d m hm)) intervalIntegrable_const
                fun z hz => P_gen_le_sub_div θ A d m hm hz.1
          _ = ((d : ℝ) - (m : ℝ)) / ((d : ℝ) ^ 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hd_pos.ne']; ring
    _ = ((d : ℝ) + 1) / (2 * (d : ℝ)) := by rw [← Finset.sum_div, sum_range_sub_real]; field_simp [hd_pos.ne']

lemma integral_mul_P_gen_le (θ A : ℝ) (d : ℕ) (hd : 0 < d) (hB : (d : ℝ) - A ≠ 0) :
    ∫ z in (0 : ℝ)..1, z * P_gen θ A d z ≤ ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / (12 * (d : ℝ) ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hP := intervalIntegrable_mul_P_gen θ A d hd hB
  rw [integral_zero_one_split _ d hd hP]
  calc ∑ m ∈ Finset.range d, ∫ z in ((m : ℝ) / (d : ℝ))..(((m : ℝ) + 1) / (d : ℝ)), z * P_gen θ A d z
      ≤ ∑ m ∈ Finset.range d, ((d : ℝ) - (m : ℝ)) * (2 * (m : ℝ) + 1) / (2 * (d : ℝ) ^ 3) := Finset.sum_le_sum fun m hm => by
        rw [Finset.mem_range] at hm
        have hle : (m : ℝ) / (d : ℝ) ≤ ((m : ℝ) + 1) / (d : ℝ) := div_le_div_of_nonneg_right (by linarith) hd_pos.le
        calc ∫ z in ((m : ℝ) / (d : ℝ))..(((m : ℝ) + 1) / (d : ℝ)), z * P_gen θ A d z
            ≤ ∫ z in ((m : ℝ) / (d : ℝ))..(((m : ℝ) + 1) / (d : ℝ)), z * (((d : ℝ) - (m : ℝ)) / (d : ℝ)) :=
              integral_mono_on hle (hP.mono_set (sub_uIcc_zero_one d m hm)) ((continuous_id.intervalIntegrable _ _).mul_const _)
                fun z hz => mul_le_mul_of_nonneg_left (P_gen_le_sub_div θ A d m hm hz.1)
                  (le_trans (div_nonneg (Nat.cast_nonneg m) hd_pos.le) hz.1)
          _ = ((d : ℝ) - (m : ℝ)) * (2 * (m : ℝ) + 1) / (2 * (d : ℝ) ^ 3) := by
              rw [intervalIntegral.integral_mul_const, integral_id]; field_simp [hd_pos.ne']; ring
    _ = ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / (12 * (d : ℝ) ^ 2) := by
        rw [← Finset.sum_div, sum_range_sub_mul_odd_real]; field_simp [hd_pos.ne']; ring

lemma ncard_good_res_eq (θ A : ℝ) (d : ℕ) (hd : 0 < d) (z : ℝ)
    (hz0 : 0 < z) (_hz1 : z < 1)
    (h1 : ∀ k : ℤ, (k : ℝ) ≠ θ + A * z)
    (h2 : ∀ k : ℤ, (k : ℝ) ≠ θ + A * z - (d : ℝ) * z) :
    (({h : Fin d | ¬ ∃ k : ℤ,
      ((h.val : ℝ) - θ - A * z) / (d : ℝ) < (k : ℝ) ∧
      (k : ℝ) < ((h.val : ℝ) - θ - A * z + (d : ℝ) * z) / (d : ℝ)}).ncard : ℝ) =
    (d : ℝ) * P_gen θ A d z := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdZ_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  unfold P_gen; rw [mul_div_cancel₀ _ hd_pos.ne']; norm_cast
  let f : ℤ → Fin d := fun k => ⟨(k % (d : ℤ)).toNat, by have := Int.emod_lt_of_pos k hdZ_pos; have := Int.emod_nonneg k hdZ_pos.ne'; omega⟩
  refine BijOn.ncard_eq (f := f) ⟨?_, ?_, ?_⟩ |>.symm
  · intro k ⟨hk1, hk2⟩; simp only [mem_ofPred_eq]; rintro ⟨k', hk'1, hk'2⟩
    have hfreal : ((f k).val : ℝ) = ((k % (d : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg k hdZ_pos.ne')
    rw [hfreal, div_lt_iff₀ hd_pos] at hk'1; rw [hfreal, lt_div_iff₀ hd_pos] at hk'2
    set m : ℤ := k % (d : ℤ) - (d : ℤ) * k'
    have hdiff1 : 0 < k - m := by
      exact_mod_cast (show (0 : ℝ) < ((k - m : ℤ) : ℝ) by simp only [m]; push_cast; linarith)
    have hdiff2 : k - m < (d : ℤ) := by
      exact_mod_cast (show ((k - m : ℤ) : ℝ) < (d : ℝ) by simp only [m]; push_cast; linarith)
    have ⟨q, hq⟩ : (d : ℤ) ∣ (k - m) := ⟨k / (d : ℤ) + k', by linarith [Int.mul_ediv_add_emod k (d : ℤ)]⟩
    have : 1 ≤ q := by nlinarith
    nlinarith
  · intro k₁ ⟨hk₁1, hk₁2⟩ k₂ ⟨hk₂1, hk₂2⟩ hfeq
    have hmod : k₁ % (d : ℤ) = k₂ % (d : ℤ) := by
      have hval := congrArg Fin.val hfeq; dsimp [f] at hval
      have := Int.emod_nonneg k₁ hdZ_pos.ne'; have := Int.emod_nonneg k₂ hdZ_pos.ne'; omega
    have ⟨q, hq⟩ : (d : ℤ) ∣ (k₁ - k₂) := ⟨k₁ / (d : ℤ) - k₂ / (d : ℤ), by
      linarith [Int.mul_ediv_add_emod k₁ (d : ℤ), Int.mul_ediv_add_emod k₂ (d : ℤ)]⟩
    have h1' : -(d : ℤ) < k₁ - k₂ := by exact_mod_cast (show -(d : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) by push_cast; nlinarith)
    have h2' : k₁ - k₂ < (d : ℤ) := by exact_mod_cast (show ((k₁ - k₂ : ℤ) : ℝ) < (d : ℝ) by push_cast; nlinarith)
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq; omega
  · intro h hh; simp only [mem_ofPred_eq] at hh
    set q : ℤ := ⌊(θ + A * z + (d : ℝ) * (1 - z) - (h.val : ℝ)) / (d : ℝ)⌋
    set k : ℤ := (d : ℤ) * q + (h.val : ℤ)
    refine ⟨k, ?_, ?_⟩
    · simp only [mem_ofPred_eq]
      have hk_le : (k : ℝ) ≤ θ + A * z + (d : ℝ) * (1 - z) := by
        have := (le_div_iff₀ hd_pos).mp (Int.floor_le ((θ + A * z + (d : ℝ) * (1 - z) - (h.val : ℝ)) / (d : ℝ)))
        simp only [k]; push_cast; linarith
      have hk_lt : (k : ℝ) < θ + A * z + (d : ℝ) * (1 - z) :=
        lt_of_le_of_ne hk_le fun heq => h2 (k - (d : ℤ)) (by push_cast; linarith)
      have hk_low : θ + A * z - (d : ℝ) * z < (k : ℝ) := by
        have := (div_lt_iff₀ hd_pos).mp (Int.lt_floor_add_one ((θ + A * z + (d : ℝ) * (1 - z) - (h.val : ℝ)) / (d : ℝ)))
        simp only [k]; push_cast; linarith
      refine ⟨(lt_or_gt_of_ne (h1 k)).resolve_left fun hlt => hh ⟨-q, ?_, ?_⟩, hk_lt⟩
      · rw [div_lt_iff₀ hd_pos]; simp only [k] at hlt; push_cast at hlt ⊢; linarith
      · rw [lt_div_iff₀ hd_pos]; simp only [k] at hk_low; push_cast at hk_low ⊢; linarith
    · ext; dsimp [f, k]
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr h.isLt), Int.toNat_natCast]

/-! ### Part B: General lattice cardinality & residue equidistribution -/

private lemma int_mul_sub_mem_Ico_iff (a : ℤ) (m g : ℕ) (hm : 0 < m) (Q : ℤ) :
    (0 ≤ (m : ℤ) * Q - a ∧ (m : ℤ) * Q - a < ((g * m : ℕ) : ℤ)) ↔
      (a + (m : ℤ) - 1) / (m : ℤ) ≤ Q ∧ Q < (a + (m : ℤ) - 1) / (m : ℤ) + (g : ℤ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  set q₀ : ℤ := (a + (m : ℤ) - 1) / (m : ℤ); set rem : ℤ := (a + (m : ℤ) - 1) % (m : ℤ)
  have hdiv : (m : ℤ) * q₀ + rem = a + (m : ℤ) - 1 := Int.mul_ediv_add_emod _ _
  have hrem0 : 0 ≤ rem := Int.emod_nonneg _ hmZ.ne'
  have hrem1 : rem < (m : ℤ) := Int.emod_lt_of_pos _ hmZ
  rw [show (m : ℤ) * Q - a = (m : ℤ) * (Q - q₀) + ((m : ℤ) - 1 - rem) by linarith,
    show ((g * m : ℕ) : ℤ) = (g : ℤ) * (m : ℤ) by push_cast; ring]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨by by_contra h; push Not at h; nlinarith, by by_contra h; push Not at h; nlinarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩

lemma lattice_card_and_equidist
    (p ci cj G d : ℕ) (N v₀ w₀ : ℤ) (α : ℝ)
    (hp : Nat.Prime p) (hp400 : 400 < p)
    (hci1 : 1 ≤ ci) (hci3 : ci ≤ 3) (_hcj1 : 1 ≤ cj) (_hcj3 : cj ≤ 3)
    (hN : N ≠ 0) (_hG : 0 < G) (hd : 0 < d) (hGd : G * d = N.natAbs)
    (hcop_vw : IsCoprime v₀ w₀)
    (hlin : (cj : ℤ) * v₀ - (ci : ℤ) * w₀ = (p : ℤ) * (d : ℤ)) :
    let τ : ℤ × ℤ → ℝ := fun rs =>
      (α - (ci : ℝ) * (rs.2 : ℝ) + (cj : ℝ) * (rs.1 : ℝ)) / (N : ℝ)
    let S : Set (ℤ × ℤ) := {rs | 0 ≤ rs.1 ∧ rs.1 < (ci : ℤ) ∧ 0 ≤ τ rs ∧ τ rs < 1}
    S.ncard = N.natAbs ∧
    ∀ h : Fin d, ({rs ∈ S | (v₀ * rs.2 - w₀ * rs.1) % (d : ℤ) = (h.val : ℤ)}).ncard = G := by
  intro τ S
  set g := Nat.gcd ci cj
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left cj (by omega)
  have hg_le : g ≤ 3 := le_trans (Nat.gcd_le_left cj (by omega)) hci3
  have hcop_pg : Nat.Coprime p g := hp.coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd hg_pos h; omega
  have hg_dvd_d : g ∣ d := by
    have hz : (g : ℤ) ∣ ((p * d : ℕ) : ℤ) := by
      rw [Int.natCast_mul, ← hlin]
      exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _)
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)
    exact hcop_pg.symm.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hz)
  set ci' := ci / g; set cj' := cj / g; set d' := d / g
  have hci_eq : g * ci' = ci := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hcj_eq : g * cj' = cj := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hd_eq : g * d' = d := Nat.mul_div_cancel' hg_dvd_d
  have hci'_pos : 0 < ci' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hci_eq; omega
  have hd'_pos : 0 < d' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hd_eq; omega
  have hcop_c : Nat.Coprime ci' cj' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hlin' : (cj' : ℤ) * v₀ - (ci' : ℤ) * w₀ = (p : ℤ) * (d' : ℤ) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg_pos.ne' : (g : ℤ) ≠ 0)
    have hciZ : (g : ℤ) * (ci' : ℤ) = (ci : ℤ) := by exact_mod_cast hci_eq
    have hcjZ : (g : ℤ) * (cj' : ℤ) = (cj : ℤ) := by exact_mod_cast hcj_eq
    have hdZ : (g : ℤ) * (d' : ℤ) = (d : ℤ) := by exact_mod_cast hd_eq
    linear_combination hlin + v₀ * hcjZ - w₀ * hciZ - (p : ℤ) * hdZ
  set u₁ : ℤ := Nat.gcdA ci' cj'; set u₂ : ℤ := Nat.gcdB ci' cj'
  have hu : u₁ * (ci' : ℤ) + u₂ * (cj' : ℤ) = 1 := by
    have h := Nat.gcd_eq_gcd_ab ci' cj'; rw [hcop_c.gcd_eq_one] at h; push_cast at h; linarith
  set lam : ℤ := u₁ * v₀ + u₂ * w₀
  have hcop_lam_d' : IsCoprime lam (d' : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Nat.coprime_iff_gcd_eq_one]
    set q := Nat.gcd lam.natAbs d'
    have hq1 : (q : ℤ) ∣ lam := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hq2 : (q : ℤ) ∣ (d' : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hqv : (q : ℤ) ∣ v₀ := by
      rw [show v₀ = (ci' : ℤ) * lam + u₂ * ((p : ℤ) * (d' : ℤ)) by rw [← hlin']; dsimp [lam]; linear_combination -v₀ * hu]
      exact dvd_add (dvd_mul_of_dvd_right hq1 _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hq2 _) _)
    have hqw : (q : ℤ) ∣ w₀ := by
      rw [show w₀ = (cj' : ℤ) * lam - u₁ * ((p : ℤ) * (d' : ℤ)) by rw [← hlin']; dsimp [lam]; linear_combination -w₀ * hu]
      exact dvd_sub (dvd_mul_of_dvd_right hq1 _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hq2 _) _)
    change q = 1; rcases Int.isUnit_iff.mp (hcop_vw.isUnit_of_dvd' hqv hqw) with h | h <;> omega
  set L := G * d'
  have hgL : g * L = N.natAbs := by dsimp [L]; calc g * (G * d') = G * (g * d') := by ring
    _ = N.natAbs := by rw [hd_eq, hGd]
  have hg_posR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
  have hT_range : ∃ T₀ : ℤ, ∀ r s : ℤ,
      (0 ≤ τ (r, s) ∧ τ (r, s) < 1) ↔
        T₀ ≤ (ci' : ℤ) * s - (cj' : ℤ) * r ∧ (ci' : ℤ) * s - (cj' : ℤ) * r < T₀ + (L : ℤ) := by
    have hlin_T : ∀ r s : ℤ, (ci : ℝ) * (s : ℝ) - (cj : ℝ) * (r : ℝ) = (g : ℝ) * (((ci' : ℤ) * s - (cj' : ℤ) * r : ℤ) : ℝ) := by
      intro r s
      rw [show (ci : ℝ) = (g : ℝ) * (ci' : ℝ) by exact_mod_cast hci_eq.symm,
        show (cj : ℝ) = (g : ℝ) * (cj' : ℝ) by exact_mod_cast hcj_eq.symm]; push_cast; ring
    rcases lt_or_gt_of_ne hN with hN_neg | hN_pos
    · refine ⟨⌈α / (g : ℝ)⌉, fun r s => ?_⟩
      set T : ℤ := (ci' : ℤ) * s - (cj' : ℤ) * r
      have hN_eq : (N : ℝ) = -((g : ℝ) * (L : ℝ)) := by
        have h3 : ((g * L : ℕ) : ℝ) = -(N : ℝ) := by exact_mod_cast (by rw [hgL]; exact Int.ofNat_natAbs_of_nonpos hN_neg.le : ((g * L : ℕ) : ℤ) = -N)
        push_cast at h3; linarith
      have hN_negR : (N : ℝ) < 0 := Int.cast_lt_zero.mpr hN_neg
      rw [show τ (r, s) = (α - (g : ℝ) * (T : ℝ)) / (N : ℝ) by dsimp [τ]; congr 1; linarith [hlin_T r s],
        div_nonneg_iff, div_lt_one_of_neg hN_negR]
      have h1 : ((0 ≤ α - (g : ℝ) * (T : ℝ) ∧ (0 : ℝ) ≤ (N : ℝ)) ∨ (α - (g : ℝ) * (T : ℝ) ≤ 0 ∧ (N : ℝ) ≤ 0)) ↔
          α - (g : ℝ) * (T : ℝ) ≤ 0 := ⟨by rintro (⟨_, h⟩ | ⟨h, _⟩); linarith; exact h, fun h => Or.inr ⟨h, hN_negR.le⟩⟩
      rw [h1, hN_eq]
      have hcadd : ⌈α / (g : ℝ) + (L : ℝ)⌉ = ⌈α / (g : ℝ)⌉ + (L : ℤ) := by simp
      constructor
      · rintro ⟨ha, hb⟩
        have hT2 : (T : ℝ) < α / (g : ℝ) + (L : ℝ) := by
          have := (lt_div_iff₀ hg_posR).mpr (by linarith : (T : ℝ) * (g : ℝ) < α + (g : ℝ) * (L : ℝ))
          rw [show (α + (g : ℝ) * (L : ℝ)) / (g : ℝ) = α / (g : ℝ) + (L : ℝ) by field_simp [hg_posR.ne']] at this; exact this
        have := Int.lt_ceil.mpr hT2
        exact ⟨Int.ceil_le.mpr ((div_le_iff₀ hg_posR).mpr (by linarith)), by omega⟩
      · rintro ⟨ha, hb⟩
        have hmul1 := (div_le_iff₀ hg_posR).mp (Int.ceil_le.mp ha)
        have hmul2 := mul_lt_mul_of_pos_right (Int.lt_ceil.mp (by omega : T < ⌈α / (g : ℝ) + (L : ℝ)⌉)) hg_posR
        rw [show (α / (g : ℝ) + (L : ℝ)) * (g : ℝ) = α + (L : ℝ) * (g : ℝ) by field_simp [hg_posR.ne']] at hmul2
        exact ⟨by linarith, by linarith⟩
    · refine ⟨⌊α / (g : ℝ)⌋ - (L : ℤ) + 1, fun r s => ?_⟩
      set T : ℤ := (ci' : ℤ) * s - (cj' : ℤ) * r
      have hN_eq : (N : ℝ) = (g : ℝ) * (L : ℝ) := by
        have h3 : ((g * L : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (by rw [hgL]; exact Int.natAbs_of_nonneg hN_pos.le : ((g * L : ℕ) : ℤ) = N)
        push_cast at h3; linarith
      have hN_posR : (0 : ℝ) < (N : ℝ) := Int.cast_pos.mpr hN_pos
      rw [show τ (r, s) = (α - (g : ℝ) * (T : ℝ)) / (N : ℝ) by dsimp [τ]; congr 1; linarith [hlin_T r s],
        div_nonneg_iff, div_lt_one hN_posR]
      have h1 : ((0 ≤ α - (g : ℝ) * (T : ℝ) ∧ (0 : ℝ) ≤ (N : ℝ)) ∨ (α - (g : ℝ) * (T : ℝ) ≤ 0 ∧ (N : ℝ) ≤ 0)) ↔
          0 ≤ α - (g : ℝ) * (T : ℝ) := ⟨by rintro (⟨h, _⟩ | ⟨_, h⟩); exact h; linarith, fun h => Or.inl ⟨h, hN_posR.le⟩⟩
      rw [h1, hN_eq]
      have hfls : ⌊α / (g : ℝ) - (L : ℝ)⌋ = ⌊α / (g : ℝ)⌋ - (L : ℤ) := by simp
      constructor
      · rintro ⟨ha, hb⟩
        have hT2 : α / (g : ℝ) - (L : ℝ) < (T : ℝ) := by
          have := (div_lt_iff₀ hg_posR).mpr (by linarith : α - (g : ℝ) * (L : ℝ) < (T : ℝ) * (g : ℝ))
          rw [show (α - (g : ℝ) * (L : ℝ)) / (g : ℝ) = α / (g : ℝ) - (L : ℝ) by field_simp [hg_posR.ne']] at this; exact this
        have hle : (T : ℝ) ≤ α / (g : ℝ) := (le_div_iff₀ hg_posR).mpr (by linarith)
        have := Int.floor_lt.mpr hT2; have := Int.le_floor.mpr hle; omega
      · rintro ⟨ha, hb⟩
        have hmul1 := (le_div_iff₀ hg_posR).mp (Int.le_floor.mp (by omega : T ≤ ⌊α / (g : ℝ)⌋))
        have hmul2 := mul_lt_mul_of_pos_right (Int.floor_lt.mp (by omega : ⌊α / (g : ℝ) - (L : ℝ)⌋ < T)) hg_posR
        rw [show (α / (g : ℝ) - (L : ℝ)) * (g : ℝ) = α - (L : ℝ) * (g : ℝ) by field_simp [hg_posR.ne']] at hmul2
        exact ⟨by linarith, by linarith⟩
  rcases hT_range with ⟨T₀, hT₀⟩
  let Q₀ : ℤ → ℤ := fun T => (u₂ * T + (ci' : ℤ) - 1) / (ci' : ℤ)
  let Φ : Fin L × Fin g → ℤ × ℤ := fun tk =>
    let T := T₀ + (tk.1.val : ℤ); let Q := Q₀ T + (tk.2.val : ℤ)
    ((ci' : ℤ) * Q - u₂ * T, (cj' : ℤ) * Q + u₁ * T)
  have hΦ_bij : BijOn Φ univ S := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨t, k⟩ _; simp only [S, mem_ofPred_eq]
      set T := T₀ + (t.val : ℤ); set Q := Q₀ T + (k.val : ℤ)
      have hT_id : (ci' : ℤ) * ((cj' : ℤ) * Q + u₁ * T) - (cj' : ℤ) * ((ci' : ℤ) * Q - u₂ * T) = T := by
        linear_combination T * hu
      have hτ_mem : 0 ≤ τ (Φ (t, k)) ∧ τ (Φ (t, k)) < 1 := by
        change 0 ≤ τ ((ci' : ℤ) * Q - u₂ * T, (cj' : ℤ) * Q + u₁ * T) ∧ τ _ < 1
        rw [hT₀, hT_id]; exact ⟨by omega, by omega⟩
      have hr_mem : 0 ≤ (ci' : ℤ) * Q - u₂ * T ∧ (ci' : ℤ) * Q - u₂ * T < (ci : ℤ) := by
        rw [← hci_eq, int_mul_sub_mem_Ico_iff (u₂ * T) ci' g hci'_pos Q]; exact ⟨by dsimp [Q, Q₀]; omega, by dsimp [Q, Q₀]; omega⟩
      exact ⟨hr_mem.1, hr_mem.2, hτ_mem.1, hτ_mem.2⟩
    · rintro ⟨t₁, k₁⟩ _ ⟨t₂, k₂⟩ _ heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq; dsimp only [Φ] at h1 h2
      set T₁ := T₀ + (t₁.val : ℤ); set T₂ := T₀ + (t₂.val : ℤ)
      set Q₁ := Q₀ T₁ + (k₁.val : ℤ); set Q₂ := Q₀ T₂ + (k₂.val : ℤ)
      have hTeq : T₁ = T₂ := by linear_combination -T₁ * hu + T₂ * hu + (ci' : ℤ) * h2 - (cj' : ℤ) * h1
      have ht : t₁ = t₂ := Fin.ext (by omega)
      subst ht
      have hQeq : Q₁ = Q₂ := by linear_combination -Q₁ * hu + Q₂ * hu + u₁ * h1 + u₂ * h2
      dsimp only [Q₁, Q₂, T₁, T₂] at hQeq
      have hk : k₁ = k₂ := Fin.ext (by omega)
      subst hk; rfl
    · rintro ⟨r, s⟩ ⟨hr0, hr1, hτ0, hτ1⟩
      set T := (ci' : ℤ) * s - (cj' : ℤ) * r; set Q := u₁ * r + u₂ * s
      have hTm := (hT₀ r s).mp ⟨hτ0, hτ1⟩
      have hr_eq : (ci' : ℤ) * Q - u₂ * T = r := by dsimp [Q, T]; linear_combination r * hu
      have hs_eq : (cj' : ℤ) * Q + u₁ * T = s := by dsimp [Q, T]; linear_combination s * hu
      have hQm : Q₀ T ≤ Q ∧ Q < Q₀ T + (g : ℤ) := by
        rw [← int_mul_sub_mem_Ico_iff (u₂ * T) ci' g hci'_pos Q, hr_eq, hci_eq]; exact ⟨hr0, hr1⟩
      let t : Fin L := ⟨(T - T₀).toNat, by omega⟩
      let k : Fin g := ⟨(Q - Q₀ T).toNat, by omega⟩
      refine ⟨(t, k), mem_univ _, ?_⟩
      dsimp only [Φ]
      rw [show T₀ + (t.val : ℤ) = T by dsimp [t]; omega, show Q₀ T + (k.val : ℤ) = Q by dsimp [k]; omega, hr_eq, hs_eq]
  constructor
  · rw [← hΦ_bij.ncard_eq, ncard_univ, Nat.card_prod, Nat.card_fin, Nat.card_fin]; linarith [hgL]
  · intro h
    have hH : ∀ tk : Fin L × Fin g, v₀ * (Φ tk).2 - w₀ * (Φ tk).1 =
        (p : ℤ) * (d' : ℤ) * (Q₀ (T₀ + (tk.1.val : ℤ)) + (tk.2.val : ℤ)) + lam * (T₀ + (tk.1.val : ℤ)) :=
      fun ⟨t, k⟩ => by dsimp only [Φ, lam]; linear_combination (Q₀ (T₀ + (t.val : ℤ)) + (k.val : ℤ)) * hlin'
    have hbij_sub : BijOn Φ {tk : Fin L × Fin g | (v₀ * (Φ tk).2 - w₀ * (Φ tk).1) % (d : ℤ) = (h.val : ℤ)}
        {rs ∈ S | (v₀ * rs.2 - w₀ * rs.1) % (d : ℤ) = (h.val : ℤ)} :=
      ⟨fun tk htk => ⟨hΦ_bij.mapsTo (mem_univ tk), htk⟩,
       fun a _ b _ heq => hΦ_bij.injOn (mem_univ a) (mem_univ b) heq,
       fun rs ⟨hS, hR⟩ => by rcases hΦ_bij.surjOn hS with ⟨tk, _, rfl⟩; exact ⟨tk, hR, rfl⟩⟩
    rw [← hbij_sub.ncard_eq]
    have : NeZero d' := ⟨hd'_pos.ne'⟩; have : NeZero g := ⟨hg_pos.ne'⟩
    have hunit_lam : IsUnit (lam : ZMod d') := by
      rcases hcop_lam_d' with ⟨a, b, hab⟩
      have hc : ((a * lam + b * (d' : ℤ) : ℤ) : ZMod d') = 1 := by rw [hab]; simp
      push_cast at hc; simp only [ZMod.natCast_self, mul_zero, add_zero] at hc
      exact isUnit_iff_exists_inv.mpr ⟨(a : ZMod d'), by rw [mul_comm]; exact hc⟩
    have hunit_p : IsUnit (p : ZMod g) := (ZMod.isUnit_iff_coprime p g).mpr hcop_pg
    set lam_inv : ZMod d' := (hunit_lam.unit⁻¹ : ZMod d')
    set p_inv : ZMod g := (hunit_p.unit⁻¹ : ZMod g)
    have hlam_mul : lam_inv * (lam : ZMod d') = 1 := by simp [lam_inv]
    have hlam_mul' : (lam : ZMod d') * lam_inv = 1 := by simp [lam_inv]
    have hp_mul : p_inv * (p : ZMod g) = 1 := by simp [p_inv]
    have hp_mul' : (p : ZMod g) * p_inv = 1 := by simp [p_inv]
    let r'_val : ZMod d' := lam_inv * (h.val : ZMod d') - (T₀ : ZMod d')
    let r'_fin : Fin d' := ⟨r'_val.val, ZMod.val_lt r'_val⟩
    let ψ : Fin G → Fin L × Fin g := fun q =>
      let t : Fin L := ⟨q.val * d' + r'_fin.val, by have := q.isLt; have := r'_fin.isLt; dsimp [L]; nlinarith⟩
      let T := T₀ + (t.val : ℤ); let B := (lam * T - (h.val : ℤ)) / (d' : ℤ)
      (t, ⟨(-p_inv * (((p : ℤ) * Q₀ T + B : ℤ) : ZMod g)).val, ZMod.val_lt _⟩)
    have hmod_iff : ∀ x : ℤ, x % (d : ℤ) = (h.val : ℤ) ↔ (d : ℤ) ∣ (x - (h.val : ℤ)) := fun x =>
      ⟨fun hx => ⟨x / (d : ℤ), by linarith [Int.mul_ediv_add_emod x (d : ℤ)]⟩,
       fun ⟨q, hq⟩ => by rw [show x = (d : ℤ) * q + (h.val : ℤ) by linarith, Int.mul_add_emod_self_left,
         Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr h.isLt)]⟩
    have hdZ : (d : ℤ) = (g : ℤ) * (d' : ℤ) := by exact_mod_cast hd_eq.symm
    have hψ_bij : BijOn ψ univ {tk : Fin L × Fin g | (v₀ * (Φ tk).2 - w₀ * (Φ tk).1) % (d : ℤ) = (h.val : ℤ)} := by
      refine ⟨?_, ?_, ?_⟩
      · intro q _; simp only [mem_ofPred_eq, hH, hmod_iff]; dsimp only [ψ]
        set t : Fin L := ⟨q.val * d' + r'_fin.val, by have := q.isLt; have := r'_fin.isLt; dsimp [L]; nlinarith⟩
        set T := T₀ + (t.val : ℤ); set B := (lam * T - (h.val : ℤ)) / (d' : ℤ)
        set kz : ZMod g := -p_inv * (((p : ℤ) * Q₀ T + B : ℤ) : ZMod g)
        have hd'_dvd : (d' : ℤ) ∣ (lam * T - (h.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [T, t, r'_fin]
          rw [ZMod.natCast_zmod_val r'_val]; simp only [ZMod.natCast_self, mul_zero, zero_add]
          dsimp [r'_val]; linear_combination (h.val : ZMod d') * hlam_mul'
        have hg_dvd : (g : ℤ) ∣ ((p : ℤ) * (Q₀ T + (kz.val : ℤ)) + B) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          rw [ZMod.natCast_zmod_val kz]; dsimp [kz]; push_cast
          linear_combination -((p : ZMod g) * (Q₀ T : ZMod g) + (B : ZMod g)) * hp_mul'
        rcases hg_dvd with ⟨m, hm⟩
        refine ⟨m, ?_⟩; rw [hdZ]; linear_combination (d' : ℤ) * hm - Int.mul_ediv_cancel' hd'_dvd
      · intro q₁ _ q₂ _ heq
        have ht := congrArg (fun p => p.1.val) heq; dsimp only [ψ] at ht
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd'_pos (by omega))
      · rintro ⟨t, k⟩ htk; simp only [mem_ofPred_eq, hH, hmod_iff] at htk
        set T := T₀ + (t.val : ℤ)
        have hd'_dvd : (d' : ℤ) ∣ (lam * T - (h.val : ℤ)) := by
          have hd_dvd : (d' : ℤ) ∣ ((p : ℤ) * (d' : ℤ) * (Q₀ T + (k.val : ℤ)) + lam * T - (h.val : ℤ)) :=
            dvd_trans (by rw [hdZ]; exact dvd_mul_left _ _) htk
          rw [show lam * T - (h.val : ℤ) = ((p : ℤ) * (d' : ℤ) * (Q₀ T + (k.val : ℤ)) + lam * T - (h.val : ℤ)) -
            (d' : ℤ) * ((p : ℤ) * (Q₀ T + (k.val : ℤ))) by ring]
          exact dvd_sub hd_dvd (dvd_mul_right _ _)
        have hmod_r' : (t.val : ZMod d') = r'_val := by
          have hz : ((lam * T - (h.val : ℤ) : ℤ) : ZMod d') = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd'_dvd
          push_cast [T] at hz; dsimp [r'_val]
          linear_combination lam_inv * hz - ((T₀ : ZMod d') + (t.val : ZMod d')) * hlam_mul
        have ht_mod : t.val % d' = r'_fin.val := by
          rw [← ZMod.val_natCast (n := d') t.val, hmod_r']
        let q : Fin G := ⟨t.val / d', Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact t.isLt)⟩
        refine ⟨q, mem_univ _, ?_⟩
        have ht_eq : (ψ q).1 = t := Fin.ext (by dsimp only [ψ, q]; rw [← ht_mod]; linarith [Nat.div_add_mod t.val d'])
        set B := (lam * T - (h.val : ℤ)) / (d' : ℤ)
        have hg_dvd : (g : ℤ) ∣ ((p : ℤ) * (Q₀ T + (k.val : ℤ)) + B) := by
          rcases htk with ⟨m, hm⟩; refine ⟨m, ?_⟩
          apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd'_pos.ne' : (d' : ℤ) ≠ 0)
          rw [hdZ] at hm; linear_combination hm + Int.mul_ediv_cancel' hd'_dvd
        have hk_zmod : (k.val : ZMod g) = -p_inv * (((p : ℤ) * Q₀ T + B : ℤ) : ZMod g) := by
          have hz : (((p : ℤ) * (Q₀ T + (k.val : ℤ)) + B : ℤ) : ZMod g) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hg_dvd
          push_cast at hz ⊢; linear_combination p_inv * hz - (k.val : ZMod g) * hp_mul
        refine Prod.ext ht_eq (Fin.ext ?_)
        dsimp only [ψ]
        have hval : q.val * d' + r'_fin.val = t.val := congrArg Fin.val ht_eq
        have hTs : T₀ + ((q.val * d' + r'_fin.val : ℕ) : ℤ) = T := by dsimp [T]; congr 1; exact_mod_cast hval
        simp only [hTs]
        change (-p_inv * (((p : ℤ) * Q₀ T + B : ℤ) : ZMod g)).val = k.val
        rw [← hk_zmod, ZMod.val_natCast_of_lt k.isLt]
    rw [← hψ_bij.ncard_eq, ncard_univ, Nat.card_fin]

/-! ### Part C1: Problem-specific definitions, arithmetic, zero-slope, and covering bound -/

section ProblemSetup

variable (p : ℕ) (u : ℤ) (a : Fin 11 → ℤ) (c : Fin 11 → ℕ)

def V (i : Fin 11) : ℤ := (p : ℤ) * a i + (c i : ℤ) * u
def N (i j : Fin 11) : ℤ := (c j : ℤ) * a i - (c i : ℤ) * a j
def G (i j : Fin 11) : ℕ := Nat.gcd (V p u a c i).natAbs (V p u a c j).natAbs
def d (i j : Fin 11) : ℕ := (N a c i j).natAbs / G p u a c i j
def v₀ (i j : Fin 11) : ℤ := Int.sign (N a c i j) * (V p u a c i / (G p u a c i j : ℤ))
def w₀ (i j : Fin 11) : ℤ := Int.sign (N a c i j) * (V p u a c j / (G p u a c i j : ℤ))
def A (i j : Fin 11) : ℝ := (c j : ℝ) * (v₀ p u a c i j : ℝ) / (p : ℝ)
def θ (i j : Fin 11) : ℝ := ((v₀ p u a c i j : ℝ) + (w₀ p u a c i j : ℝ)) / 20
def R (i : Fin 11) (r : ℤ) (τ : ℝ) : ℝ :=
  ((p : ℝ) * ((r : ℝ) + 1 / 20) - (V p u a c i : ℝ) * τ) / (c i : ℝ)
def L (j : Fin 11) (s : ℤ) (τ : ℝ) : ℝ :=
  ((p : ℝ) * ((s : ℝ) - 1 / 20) - (V p u a c j : ℝ) * τ) / (c j : ℝ)
def gap (i j : Fin 11) (r s : ℤ) (τ : ℝ) : ℝ := L p u a c j s τ - R p u a c i r τ
def wgt (x : ℝ) (i j : Fin 11) (r s : ℤ) (τ : ℝ) : ℝ :=
  if gap p u a c i j r s τ ≤ 0 ∨
      ¬ ∃ k : ℤ, R p u a c i r τ < (k : ℝ) ∧ (k : ℝ) < L p u a c j s τ
  then max 0 (x + gap p u a c i j r s τ / (p : ℝ)) else 0
def W (x : ℝ) (i j : Fin 11) (τ : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (c i), ∑' s : ℤ, wgt p u a c x i j (r : ℤ) s τ
def P (i j : Fin 11) (z : ℝ) : ℝ := P_gen (θ p u a c i j) (A p u a c i j) (d p u a c i j) z
def J (i j : Fin 11) : ℝ :=
  if N a c i j = 0 then 0 else ∫ z in (0 : ℝ)..1, P p u a c i j z
def M (i j : Fin 11) : ℝ :=
  if N a c i j = 0 then 0 else ∫ z in (0 : ℝ)..1, z * P p u a c i j z
def ρ (t : ℝ) : ℝ := min (Int.fract t) (1 - Int.fract t)
def full : Set ℝ :=
  {τ ∈ Set.Ioo (0 : ℝ) 1 | ∀ l : Fin p, ∃ i,
    ρ ((V p u a c i : ℝ) * (τ + (l.val : ℝ)) / (p : ℝ)) ≤ 1 / 20}
def K : ℝ := ∑ i, (c i : ℝ)
def pairSum (f : Fin 11 → Fin 11 → ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then (c i : ℝ) * (c j : ℝ) * f i j else 0

lemma c_pos (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i : Fin 11) : 0 < c i := by have := (hc i).1; omega
lemma c_posR (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i : Fin 11) : (0 : ℝ) < (c i : ℝ) := Nat.cast_pos.mpr (c_pos c hc i)
lemma p_pos (hp400 : 400 < p) : 0 < p := by omega
lemma p_posR (hp400 : 400 < p) : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (p_pos p hp400)

lemma V_lin_N (i j : Fin 11) :
    (c j : ℤ) * V p u a c i - (c i : ℤ) * V p u a c j = (p : ℤ) * N a c i j := by
  simp only [V, N]; ring

lemma V_not_dvd_p (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i : Fin 11) : ¬ (p : ℤ) ∣ V p u a c i := by
  intro hdvd
  have h1 : (p : ℤ) ∣ (c i : ℤ) * u := by
    rw [show (c i : ℤ) * u = V p u a c i - (p : ℤ) * a i by simp [V]]
    exact dvd_sub hdvd (dvd_mul_right _ _)
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h1 with hpc | hpu
  · have := Nat.le_of_dvd (c_pos c hc i) (Int.natCast_dvd_natCast.mp hpc); have := (hc i).2; omega
  · exact hu hpu

lemma V_ne_zero (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i : Fin 11) : V p u a c i ≠ 0 :=
  fun h0 => V_not_dvd_p p u a c hp hp400 hu hc i (by rw [h0]; exact dvd_zero _)

lemma G_pos (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i j : Fin 11) : 0 < G p u a c i j :=
  Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (V_ne_zero p u a c hp hp400 hu hc i))

lemma coprime_p_G (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i j : Fin 11) : Nat.Coprime p (G p u a c i j) :=
  hp.coprime_iff_not_dvd.mpr fun hdvd =>
    V_not_dvd_p p u a c hp hp400 hu hc i (Int.natCast_dvd.mpr (dvd_trans hdvd (Nat.gcd_dvd_left _ _)))

lemma G_dvd_N_natAbs (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i j : Fin 11) : G p u a c i j ∣ (N a c i j).natAbs := by
  have hGN : (G p u a c i j : ℤ) ∣ (p : ℤ) * N a c i j := by
    rw [← V_lin_N p u a c i j]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _)
  exact (coprime_p_G p u a c hp hp400 hu hc i j).symm.dvd_of_dvd_mul_left
    (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hGN)

lemma G_mul_d (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i j : Fin 11) : G p u a c i j * d p u a c i j = (N a c i j).natAbs :=
  Nat.mul_div_cancel' (G_dvd_N_natAbs p u a c hp hp400 hu hc i j)

lemma d_pos (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) {i j : Fin 11} (hN : N a c i j ≠ 0) : 0 < d p u a c i j := by
  have hGd := G_mul_d p u a c hp hp400 hu hc i j
  have := Int.natAbs_pos.mpr hN
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hGd; omega

lemma G_mul_v0 (i j : Fin 11) :
    (G p u a c i j : ℤ) * v₀ p u a c i j = Int.sign (N a c i j) * V p u a c i := by
  dsimp only [v₀]; rw [mul_left_comm, Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _) : (G p u a c i j : ℤ) ∣ V p u a c i)]

lemma G_mul_w0 (i j : Fin 11) :
    (G p u a c i j : ℤ) * w₀ p u a c i j = Int.sign (N a c i j) * V p u a c j := by
  dsimp only [w₀]; rw [mul_left_comm, Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _) : (G p u a c i j : ℤ) ∣ V p u a c j)]

lemma v0_w0_lin (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i j : Fin 11) :
    (c j : ℤ) * v₀ p u a c i j - (c i : ℤ) * w₀ p u a c i j = (p : ℤ) * (d p u a c i j : ℤ) := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (G_pos p u a c hp hp400 hu hc i j).ne')
  have hGd : (G p u a c i j : ℤ) * (d p u a c i j : ℤ) = ((N a c i j).natAbs : ℤ) := by
    exact_mod_cast G_mul_d p u a c hp hp400 hu hc i j
  have hsign : Int.sign (N a c i j) * N a c i j = ((N a c i j).natAbs : ℤ) := by
    rcases lt_trichotomy (N a c i j) 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h, Int.ofNat_natAbs_of_nonpos h.le]; ring
    · simp [h]
    · rw [Int.sign_eq_one_of_pos h, Int.natAbs_of_nonneg h.le]; ring
  calc (G p u a c i j : ℤ) * ((c j : ℤ) * v₀ p u a c i j - (c i : ℤ) * w₀ p u a c i j)
      = (c j : ℤ) * ((G p u a c i j : ℤ) * v₀ p u a c i j) - (c i : ℤ) * ((G p u a c i j : ℤ) * w₀ p u a c i j) := by ring
    _ = Int.sign (N a c i j) * ((c j : ℤ) * V p u a c i - (c i : ℤ) * V p u a c j) := by
        rw [G_mul_v0, G_mul_w0]; ring
    _ = (p : ℤ) * (Int.sign (N a c i j) * N a c i j) := by rw [V_lin_N]; ring
    _ = (G p u a c i j : ℤ) * ((p : ℤ) * (d p u a c i j : ℤ)) := by rw [hsign, ← hGd]; ring

lemma gcd_c_dvd_d (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i j : Fin 11) : Nat.gcd (c i) (c j) ∣ d p u a c i j := by
  set g := Nat.gcd (c i) (c j)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (c_pos c hc i)
  have hg_le : g ≤ 3 := le_trans (Nat.gcd_le_left _ (c_pos c hc i)) (hc i).2
  have hcop : Nat.Coprime p g := hp.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd hg_pos h; omega
  have hdvdZ : (g : ℤ) ∣ ((p * d p u a c i j : ℕ) : ℤ) := by
    rw [Int.natCast_mul, ← v0_w0_lin p u a c hp hp400 hu hc i j]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) _)
  exact hcop.symm.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hdvdZ)

lemma v0_w0_coprime (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) {i j : Fin 11} (hN : N a c i j ≠ 0) :
    IsCoprime (v₀ p u a c i j) (w₀ p u a c i j) := by
  rw [Int.isCoprime_iff_nat_coprime]
  have hGpos := G_pos p u a c hp hp400 hu hc i j
  have hsign1 : (Int.sign (N a c i j)).natAbs = 1 := by
    rcases lt_or_gt_of_ne hN with h | h <;> [rw [Int.sign_eq_neg_one_of_neg h]; rw [Int.sign_eq_one_of_pos h]] <;> rfl
  have hv : (v₀ p u a c i j).natAbs = (V p u a c i).natAbs / G p u a c i j := by
    have h := congrArg Int.natAbs (G_mul_v0 p u a c i j)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, hsign1, one_mul] at h
    rw [← h, Nat.mul_div_cancel_left _ hGpos]
  have hw : (w₀ p u a c i j).natAbs = (V p u a c j).natAbs / G p u a c i j := by
    have h := congrArg Int.natAbs (G_mul_w0 p u a c i j)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, hsign1, one_mul] at h
    rw [← h, Nat.mul_div_cancel_left _ hGpos]
  rw [hv, hw]; exact Nat.coprime_div_gcd_div_gcd hGpos

lemma v0_ne_zero (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) {i j : Fin 11} (hN : N a c i j ≠ 0) : v₀ p u a c i j ≠ 0 := fun h0 => by
  have h := G_mul_v0 p u a c i j; rw [h0, mul_zero] at h
  have hs : Int.sign (N a c i j) ≠ 0 := by rcases lt_or_gt_of_ne hN with h' | h' <;> [rw [Int.sign_eq_neg_one_of_neg h']; rw [Int.sign_eq_one_of_pos h']] <;> decide
  exact V_ne_zero p u a c hp hp400 hu hc i ((mul_eq_zero.mp h.symm).resolve_left hs)

lemma w0_ne_zero (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) {i j : Fin 11} (hN : N a c i j ≠ 0) : w₀ p u a c i j ≠ 0 := fun h0 => by
  have h := G_mul_w0 p u a c i j; rw [h0, mul_zero] at h
  have hs : Int.sign (N a c i j) ≠ 0 := by rcases lt_or_gt_of_ne hN with h' | h' <;> [rw [Int.sign_eq_neg_one_of_neg h']; rw [Int.sign_eq_one_of_pos h']] <;> decide
  exact V_ne_zero p u a c hp hp400 hu hc j ((mul_eq_zero.mp h.symm).resolve_left hs)

lemma A_ne_zero (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) {i j : Fin 11} (hN : N a c i j ≠ 0) : A p u a c i j ≠ 0 :=
  div_ne_zero (mul_ne_zero (c_posR c hc j).ne' (Int.cast_ne_zero.mpr (v0_ne_zero p u a c hp hp400 hu hc hN))) (p_posR p hp400).ne'

lemma d_sub_A_eq (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i j : Fin 11) :
    (d p u a c i j : ℝ) - A p u a c i j = -((c i : ℝ) * (w₀ p u a c i j : ℝ)) / (p : ℝ) := by
  have hlin := congrArg (Int.cast (R := ℝ)) (v0_w0_lin p u a c hp hp400 hu hc i j); push_cast at hlin
  dsimp only [A]; field_simp [(p_posR p hp400).ne']; linarith

lemma d_sub_A_ne_zero (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) {i j : Fin 11} (hN : N a c i j ≠ 0) :
    (d p u a c i j : ℝ) - A p u a c i j ≠ 0 := by
  rw [d_sub_A_eq p u a c hp hp400 hu hc i j]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (c_posR c hc i).ne' (Int.cast_ne_zero.mpr (w0_ne_zero p u a c hp hp400 hu hc hN)))) (p_posR p hp400).ne'

lemma swap_identities (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i j : Fin 11) :
    N a c j i = - N a c i j ∧ G p u a c j i = G p u a c i j ∧ d p u a c j i = d p u a c i j ∧
    v₀ p u a c j i = - w₀ p u a c i j ∧ w₀ p u a c j i = - v₀ p u a c i j ∧
    θ p u a c j i = - θ p u a c i j ∧ A p u a c j i = (d p u a c i j : ℝ) - A p u a c i j := by
  have hN : N a c j i = - N a c i j := by unfold N; ring
  have hG : G p u a c j i = G p u a c i j := Nat.gcd_comm _ _
  have hd : d p u a c j i = d p u a c i j := by unfold d; rw [hN, hG, Int.natAbs_neg]
  have hv : v₀ p u a c j i = - w₀ p u a c i j := by unfold v₀ w₀; rw [hN, hG, Int.sign_neg]; ring
  have hw : w₀ p u a c j i = - v₀ p u a c i j := by unfold v₀ w₀; rw [hN, hG, Int.sign_neg]; ring
  exact ⟨hN, hG, hd, hv, hw, by unfold θ; rw [hv, hw]; push_cast; ring,
    by rw [d_sub_A_eq p u a c hp hp400 hu hc i j]; unfold A; rw [hv]; push_cast; ring⟩

lemma J_symm (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i j : Fin 11) : J p u a c i j = J p u a c j i := by
  rcases swap_identities p u a c hp hp400 hu hc i j with ⟨hN, _, hd, _, _, hθ, hA⟩
  unfold J; by_cases h0 : N a c i j = 0
  · simp [h0, hN]
  · have h0' : N a c j i ≠ 0 := by rw [hN]; exact neg_ne_zero.mpr h0
    simp only [h0, h0', ↓reduceIte]
    exact integral_congr fun z _ => by unfold P; rw [hθ, hA, hd]; exact (P_gen_symm _ _ _ z).symm

/-! #### Algebraic formulas for `gap` and `R` (Sub-conjunct 3.3) -/

lemma gap_formula (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i j : Fin 11) (r s : ℤ) (τ : ℝ) :
    gap p u a c i j r s τ = (p : ℝ) / ((c i : ℝ) * (c j : ℝ)) *
      ((c i : ℝ) * (s : ℝ) - (c j : ℝ) * (r : ℝ) - ((c i : ℝ) + (c j : ℝ)) / 20 + (N a c i j : ℝ) * τ) := by
  unfold gap L R V N; push_cast; field_simp [(c_posR c hc i).ne', (c_posR c hc j).ne']; ring

lemma R_formula (hp400 : 400 < p) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3)
    {i j : Fin 11} (hN : N a c i j ≠ 0) (r s : ℤ) (τ : ℝ) :
    R p u a c i r τ = (((V p u a c i * s - V p u a c j * r : ℤ) : ℝ) -
      ((V p u a c i : ℝ) + (V p u a c j : ℝ)) / 20) / (N a c i j : ℝ) -
      ((c j : ℝ) * (V p u a c i : ℝ)) / ((p : ℝ) * (N a c i j : ℝ)) * gap p u a c i j r s τ := by
  rw [gap_formula p u a c hc i j r s τ]
  have hlin : (c j : ℝ) * (V p u a c i : ℝ) - (c i : ℝ) * (V p u a c j : ℝ) = (p : ℝ) * (N a c i j : ℝ) := by
    simpa using congrArg (Int.cast (R := ℝ)) (V_lin_N p u a c i j)
  unfold R; push_cast
  field_simp [(c_posR c hc i).ne', (c_posR c hc j).ne', (p_posR p hp400).ne', Int.cast_ne_zero.mpr hN]
  linear_combination -((20 * (r : ℝ) + 1)) * hlin

lemma R_formula_in_d (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) {i j : Fin 11} (hN : N a c i j ≠ 0) (r s : ℤ) (τ : ℝ) :
    R p u a c i r τ = (((v₀ p u a c i j * s - w₀ p u a c i j * r : ℤ) : ℝ) -
      θ p u a c i j - A p u a c i j * gap p u a c i j r s τ) / (d p u a c i j : ℝ) := by
  rw [R_formula p u a c hp400 hc hN r s τ]
  have hGne : (G p u a c i j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G_pos p u a c hp hp400 hu hc i j).ne'
  have hdne : (d p u a c i j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (d_pos p u a c hp hp400 hu hc hN).ne'
  set ε : ℤ := Int.sign (N a c i j)
  have hε_sq : (ε : ℝ) * (ε : ℝ) = 1 := by
    rcases lt_or_gt_of_ne hN with h | h <;> simp [ε, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h]
  have hVi : (V p u a c i : ℝ) = (ε : ℝ) * (G p u a c i j : ℝ) * (v₀ p u a c i j : ℝ) := by
    have h1 := congrArg (Int.cast (R := ℝ)) (G_mul_v0 p u a c i j); push_cast at h1
    change (G p u a c i j : ℝ) * (v₀ p u a c i j : ℝ) = (ε : ℝ) * (V p u a c i : ℝ) at h1
    linear_combination -(V p u a c i : ℝ) * hε_sq - (ε : ℝ) * h1
  have hVj : (V p u a c j : ℝ) = (ε : ℝ) * (G p u a c i j : ℝ) * (w₀ p u a c i j : ℝ) := by
    have h2 := congrArg (Int.cast (R := ℝ)) (G_mul_w0 p u a c i j); push_cast at h2
    change (G p u a c i j : ℝ) * (w₀ p u a c i j : ℝ) = (ε : ℝ) * (V p u a c j : ℝ) at h2
    linear_combination -(V p u a c j : ℝ) * hε_sq - (ε : ℝ) * h2
  have hN_eq : (N a c i j : ℝ) = (ε : ℝ) * (G p u a c i j : ℝ) * (d p u a c i j : ℝ) := by
    have hGd := congrArg (Nat.cast (R := ℝ)) (G_mul_d p u a c hp hp400 hu hc i j); push_cast at hGd
    have hsign : (ε : ℝ) * ((N a c i j).natAbs : ℝ) = (N a c i j : ℝ) := by
      simpa using congrArg (Int.cast (R := ℝ)) (Int.sign_mul_natAbs (N a c i j))
    rw [← hsign, ← hGd]; ring
  have hε_ne : (ε : ℝ) ≠ 0 := fun h0 => by rw [h0, zero_mul] at hε_sq; norm_num at hε_sq
  unfold θ A; push_cast; rw [hVi, hVj, hN_eq]; field_simp [hε_ne, hGne, hdne, (p_posR p hp400).ne']

/-! #### Nonnegativity, support, and Part 2 (Zero-slope) -/

lemma wgt_nonneg (x : ℝ) (i j : Fin 11) (r s : ℤ) (τ : ℝ) : 0 ≤ wgt p u a c x i j r s τ := by
  unfold wgt; split_ifs; exacts [le_max_left _ _, le_refl 0]

lemma wgt_eq_zero_of_gap_le (hp400 : 400 < p) (x : ℝ) (i j : Fin 11) (r s : ℤ) (τ : ℝ)
    (h : gap p u a c i j r s τ ≤ -(p : ℝ) * x) : wgt p u a c x i j r s τ = 0 := by
  unfold wgt; split_ifs
  · exact max_eq_left (by linarith [(div_le_iff₀ (p_posR p hp400)).mpr (by linarith : gap p u a c i j r s τ ≤ (-x) * (p : ℝ))])
  · rfl

lemma wgt_eq_zero_of_gap_gt_one (x : ℝ) (i j : Fin 11) (r s : ℤ) (τ : ℝ)
    (h : 1 < gap p u a c i j r s τ) : wgt p u a c x i j r s τ = 0 := by
  unfold wgt
  have hcond : ¬ (gap p u a c i j r s τ ≤ 0 ∨ ¬ ∃ k : ℤ, R p u a c i r τ < (k : ℝ) ∧ (k : ℝ) < L p u a c j s τ) := by
    push Not; refine ⟨by linarith, ⌊R p u a c i r τ⌋ + 1, by push_cast; exact Int.lt_floor_add_one _, ?_⟩
    push_cast; dsimp only [gap] at h; linarith [Int.floor_le (R p u a c i r τ)]
  simp only [hcond, ↓reduceIte]

lemma gap_bounded_s_finset (hp400 : 400 < p) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3)
    (x : ℝ) (i j : Fin 11) (τ₁ τ₂ : ℝ) :
    ∃ F : Finset ℤ, ∀ r ∈ Finset.range (c i), ∀ τ ∈ Set.Icc τ₁ τ₂, ∀ s ∉ F,
      gap p u a c i j (r : ℤ) s τ < -(p : ℝ) * x ∨ 1 < gap p u a c i j (r : ℤ) s τ := by
  have hp_pos := p_posR p hp400; have hcj_pos := c_posR c hc j; have hci_pos := c_posR c hc i
  set C : ℝ := |-(p : ℝ) * x| + 2 + |(p : ℝ) / (20 * (c j : ℝ))| +
    (p : ℝ) * ((c i : ℝ) + 1) / (c i : ℝ) +
    (|(V p u a c j : ℝ) / (c j : ℝ)| + |(V p u a c i : ℝ) / (c i : ℝ)|) * (|τ₁| + |τ₂|)
  set B : ℤ := ⌈C * (c j : ℝ) / (p : ℝ)⌉ + 2
  refine ⟨Finset.Icc (-B) B, fun r hr τ hτ s hs => ?_⟩
  simp only [Finset.mem_Icc, not_and_or, not_le] at hs; rw [Finset.mem_range] at hr
  have hr_le : (r : ℝ) + 1 / 20 ≤ (c i : ℝ) + 1 := by
    have : (r : ℝ) ≤ (c i : ℝ) := Nat.cast_le.mpr hr.le; linarith
  have hτ_abs : |τ| ≤ |τ₁| + |τ₂| := abs_le.mpr
    ⟨by linarith [hτ.1, neg_abs_le τ₁, abs_nonneg τ₂], by linarith [hτ.2, le_abs_self τ₂, abs_nonneg τ₁]⟩
  have hgap_split : gap p u a c i j (r : ℤ) s τ =
      ((p : ℝ) / (c j : ℝ)) * (s : ℝ) + (-(p : ℝ) / (20 * (c j : ℝ)) -
      (p : ℝ) * ((r : ℝ) + 1 / 20) / (c i : ℝ) +
      ((V p u a c i : ℝ) / (c i : ℝ) - (V p u a c j : ℝ) / (c j : ℝ)) * τ) := by
    unfold gap L R; push_cast; field_simp [hci_pos.ne', hcj_pos.ne']; ring
  have hrest_abs : |-(p : ℝ) / (20 * (c j : ℝ)) - (p : ℝ) * ((r : ℝ) + 1 / 20) / (c i : ℝ) +
      ((V p u a c i : ℝ) / (c i : ℝ) - (V p u a c j : ℝ) / (c j : ℝ)) * τ| ≤ C - |-(p : ℝ) * x| - 2 := by
    have h1 := abs_add_le (-(p : ℝ) / (20 * (c j : ℝ)) - (p : ℝ) * ((r : ℝ) + 1 / 20) / (c i : ℝ))
      (((V p u a c i : ℝ) / (c i : ℝ) - (V p u a c j : ℝ) / (c j : ℝ)) * τ)
    have h2 := abs_sub (-(p : ℝ) / (20 * (c j : ℝ))) ((p : ℝ) * ((r : ℝ) + 1 / 20) / (c i : ℝ))
    have h3 : |(p : ℝ) * ((r : ℝ) + 1 / 20) / (c i : ℝ)| ≤ (p : ℝ) * ((c i : ℝ) + 1) / (c i : ℝ) := by
      rw [abs_of_nonneg (by positivity)]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le hp_pos.le) hci_pos.le
    have h4 : |((V p u a c i : ℝ) / (c i : ℝ) - (V p u a c j : ℝ) / (c j : ℝ)) * τ| ≤
        (|(V p u a c j : ℝ) / (c j : ℝ)| + |(V p u a c i : ℝ) / (c i : ℝ)|) * (|τ₁| + |τ₂|) := by
      rw [abs_mul]; have := abs_sub ((V p u a c i : ℝ) / (c i : ℝ)) ((V p u a c j : ℝ) / (c j : ℝ))
      nlinarith [abs_nonneg τ, abs_nonneg ((V p u a c i : ℝ) / (c i : ℝ)), abs_nonneg ((V p u a c j : ℝ) / (c j : ℝ))]
    have h5 : |-(p : ℝ) / (20 * (c j : ℝ))| = |(p : ℝ) / (20 * (c j : ℝ))| := by rw [neg_div, abs_neg]
    dsimp [C]; linarith
  have hB_gt : C * (c j : ℝ) / (p : ℝ) < (B : ℝ) := by
    have := Int.le_ceil (C * (c j : ℝ) / (p : ℝ)); simp only [B, Int.cast_add, Int.cast_ofNat]; linarith
  have hB_mul : C < ((p : ℝ) / (c j : ℝ)) * (B : ℝ) := by
    have := (lt_div_iff₀ hcj_pos).mpr ((div_lt_iff₀ hp_pos).mp hB_gt)
    linarith [show (B : ℝ) * (p : ℝ) / (c j : ℝ) = ((p : ℝ) / (c j : ℝ)) * (B : ℝ) by ring]
  have hpos := div_pos hp_pos hcj_pos
  rcases hs with hlt | hgt
  · left; have : (s : ℝ) ≤ -(B : ℝ) := by exact_mod_cast (by omega : s ≤ -B)
    rw [hgap_split]; linarith [(abs_le.mp hrest_abs).2, neg_abs_le (-(p : ℝ) * x), show ((p : ℝ) / (c j : ℝ)) * (s : ℝ) ≤ -C by nlinarith]
  · right; have : (B : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : B ≤ s)
    rw [hgap_split]; linarith [(abs_le.mp hrest_abs).1, abs_nonneg (-(p : ℝ) * x), show C < ((p : ℝ) / (c j : ℝ)) * (s : ℝ) by nlinarith]

lemma wgt_summable (hp400 : 400 < p) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3)
    (x : ℝ) (i j : Fin 11) (r : ℕ) (hr : r < c i) (τ : ℝ) :
    Summable (fun s : ℤ => wgt p u a c x i j (r : ℤ) s τ) := by
  rcases gap_bounded_s_finset p u a c hp400 hc x i j τ τ with ⟨F, hF⟩
  refine summable_of_ne_finset_zero (s := F) fun s hs => ?_
  rcases hF r (Finset.mem_range.mpr hr) τ ⟨le_refl τ, le_refl τ⟩ s hs with hlt | hgt
  · exact wgt_eq_zero_of_gap_le p u a c hp400 x i j (r : ℤ) s τ hlt.le
  · exact wgt_eq_zero_of_gap_gt_one p u a c x i j (r : ℤ) s τ hgt

lemma W_eq_zero_of_N_eq_zero (hp400 : 400 < p) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3)
    {x : ℝ} (hx1 : x < 1 / 30) {i j : Fin 11} (hN : N a c i j = 0) (τ : ℝ) : W p u a c x i j τ = 0 := by
  have hw0 : ∀ r s : ℤ, wgt p u a c x i j r s τ = 0 := fun r s => by
    have hgap := gap_formula p u a c hc i j r s τ
    rw [hN, Int.cast_zero, zero_mul, add_zero] at hgap
    set m : ℤ := (c i : ℤ) * s - (c j : ℤ) * r
    have hci1 : (1 : ℝ) ≤ (c i : ℝ) := by exact_mod_cast (hc i).1
    have hci3 : (c i : ℝ) ≤ 3 := by exact_mod_cast (hc i).2
    have hcj1 : (1 : ℝ) ≤ (c j : ℝ) := by exact_mod_cast (hc j).1
    have hcj3 : (c j : ℝ) ≤ 3 := by exact_mod_cast (hc j).2
    have hp400R : (400 : ℝ) < (p : ℝ) := by exact_mod_cast hp400
    have hgap_m : gap p u a c i j r s τ = (p : ℝ) / ((c i : ℝ) * (c j : ℝ)) * ((m : ℝ) - ((c i : ℝ) + (c j : ℝ)) / 20) := by
      rw [hgap]; dsimp [m]; push_cast; ring
    by_cases hm : m ≤ 0
    · apply wgt_eq_zero_of_gap_le p u a c hp400; rw [hgap_m]
      have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      have hprod : 0 < (c i : ℝ) * (c j : ℝ) := by nlinarith
      rw [show (p : ℝ) / ((c i : ℝ) * (c j : ℝ)) * ((m : ℝ) - ((c i : ℝ) + (c j : ℝ)) / 20) =
        (p : ℝ) * (((m : ℝ) - ((c i : ℝ) + (c j : ℝ)) / 20) / ((c i : ℝ) * (c j : ℝ))) by ring]
      have : ((m : ℝ) - ((c i : ℝ) + (c j : ℝ)) / 20) / ((c i : ℝ) * (c j : ℝ)) ≤ -(1 / 30 : ℝ) := by
        rw [div_le_iff₀ hprod]; nlinarith
      nlinarith
    · apply wgt_eq_zero_of_gap_gt_one; rw [hgap_m]
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hprod : 0 < (c i : ℝ) * (c j : ℝ) := by nlinarith
      have : (p : ℝ) / 9 ≤ (p : ℝ) / ((c i : ℝ) * (c j : ℝ)) := div_le_div_of_nonneg_left (by linarith) hprod (by nlinarith)
      nlinarith
  dsimp only [W]; simp [hw0]

/-! #### Part 1: Covering weight lower bound -/

private lemma ρ_add_int (t : ℝ) (n : ℤ) : ρ (t + (n : ℝ)) = ρ t := by simp [ρ, Int.fract_add_intCast]

private lemma ρ_le_iff (t : ℝ) : ρ t ≤ 1 / 20 ↔ ∃ m : ℤ, |t - (m : ℝ)| ≤ 1 / 20 := by
  unfold ρ; constructor
  · intro h; rcases min_le_iff.mp h with h1 | h2
    · exact ⟨⌊t⌋, by rw [show t - (⌊t⌋ : ℝ) = Int.fract t from rfl, abs_of_nonneg (Int.fract_nonneg t)]; exact h1⟩
    · refine ⟨⌊t⌋ + 1, ?_⟩
      rw [abs_of_neg (by push_cast; linarith [Int.lt_floor_add_one t])]; push_cast
      linarith [show Int.fract t = t - (⌊t⌋ : ℝ) from rfl]
  · rintro ⟨m, hm⟩; rw [abs_le] at hm
    by_cases hmt : (m : ℝ) ≤ t
    · exact min_le_of_left_le (by rw [Int.fract, Int.floor_eq_iff.mpr ⟨hmt, by linarith⟩]; linarith)
    · push Not at hmt
      have hfl : ⌊t⌋ = m - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      exact min_le_of_right_le (by rw [Int.fract, hfl]; push_cast; linarith)

private lemma full_covers_int (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) {τ : ℝ} (hτ : τ ∈ full p u a c) :
    ∀ k : ℤ, ∃ i : Fin 11, ∃ r : ℤ, L p u a c i r τ ≤ (k : ℝ) ∧ (k : ℝ) ≤ R p u a c i r τ := by
  intro k; have : Fact (Nat.Prime p) := ⟨hp⟩
  have hu_ne : (u : ZMod p) ≠ 0 := fun h0 => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp h0)
  set l_z : ZMod p := (u : ZMod p)⁻¹ * (k : ZMod p)
  let l : Fin p := ⟨l_z.val, ZMod.val_lt l_z⟩
  have ⟨q, hq⟩ : (p : ℤ) ∣ (u * (l.val : ℤ) - k) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [l]
    rw [ZMod.natCast_zmod_val l_z]; dsimp [l_z]; rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul, sub_self]
  rcases hτ.2 l with ⟨i, hi⟩
  have hp_pos := p_posR p hp400; have hci_pos := c_posR c hc i
  have hshift : (V p u a c i : ℝ) * (τ + (l.val : ℝ)) / (p : ℝ) =
      ((V p u a c i : ℝ) * τ + (c i : ℝ) * (k : ℝ)) / (p : ℝ) + ((a i * (l.val : ℤ) + (c i : ℤ) * q : ℤ) : ℝ) := by
    have hqR : (u : ℝ) * (l.val : ℝ) = (k : ℝ) + (p : ℝ) * (q : ℝ) := by exact_mod_cast (by linarith : u * (l.val : ℤ) = k + (p : ℤ) * q)
    dsimp only [V]; push_cast; field_simp [hp_pos.ne']; linear_combination (c i : ℝ) * hqR
  rw [hshift, ρ_add_int] at hi; rcases (ρ_le_iff _).mp hi with ⟨r, hr⟩; rw [abs_le] at hr
  have hcancel : (((V p u a c i : ℝ) * τ + (c i : ℝ) * (k : ℝ)) / (p : ℝ) - (r : ℝ)) * (p : ℝ) =
      (V p u a c i : ℝ) * τ + (c i : ℝ) * (k : ℝ) - (r : ℝ) * (p : ℝ) := by field_simp [hp_pos.ne']
  exact ⟨i, r,
    by dsimp only [L]; rw [div_le_iff₀ hci_pos]; linarith [mul_le_mul_of_nonneg_right hr.1 hp_pos.le],
    by dsimp only [R]; rw [le_div_iff₀ hci_pos]; linarith [mul_le_mul_of_nonneg_right hr.2 hp_pos.le]⟩

private lemma L_add_mul_c (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i : Fin 11) (r q : ℤ) (τ : ℝ) :
    L p u a c i (r + q * (c i : ℤ)) τ = L p u a c i r τ + (q : ℝ) * (p : ℝ) := by
  dsimp only [L]; push_cast; field_simp [(c_posR c hc i).ne']; ring

private lemma R_add_mul_c (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i : Fin 11) (r q : ℤ) (τ : ℝ) :
    R p u a c i (r + q * (c i : ℤ)) τ = R p u a c i r τ + (q : ℝ) * (p : ℝ) := by
  dsimp only [R]; push_cast; field_simp [(c_posR c hc i).ne']; ring

private lemma R_sub_L (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) (i : Fin 11) (r : ℤ) (τ : ℝ) :
    R p u a c i r τ - L p u a c i r τ = (p : ℝ) / (10 * (c i : ℝ)) := by
  dsimp only [R, L]; field_simp [(c_posR c hc i).ne']; ring

lemma full_weight_lower_bound (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) {x : ℝ} (hx1 : x < 1 / 30)
    {τ : ℝ} (hτ : τ ∈ full p u a c) :
    K c * x - 1 / 10 ≤ ∑ i, ∑ j, W p u a c x i j τ := by
  have hp_pos := p_posR p hp400
  let Arc := Σ i : Fin 11, Fin (c i)
  let covers : Finset Arc → Prop := fun S =>
    ∀ k : ℤ, ∃ e ∈ S, ∃ q : ℤ,
      L p u a c e.1 (e.2.val : ℤ) τ + (q : ℝ) * (p : ℝ) ≤ (k : ℝ) ∧
      (k : ℝ) ≤ R p u a c e.1 (e.2.val : ℤ) τ + (q : ℝ) * (p : ℝ)
  have h_univ : covers univ := by
    intro k; rcases full_covers_int p u a c hp hp400 hu hc hτ k with ⟨i, r, hr1, hr2⟩
    have hciZ : (0 : ℤ) < (c i : ℤ) := Int.natCast_pos.mpr (c_pos c hc i)
    let r₀ : Fin (c i) := ⟨(r % (c i : ℤ)).toNat, by have := Int.emod_nonneg r hciZ.ne'; have := Int.emod_lt_of_pos r hciZ; omega⟩
    set q := r / (c i : ℤ)
    have hr_eq : r = (r₀.val : ℤ) + q * (c i : ℤ) := by
      have hval : (r₀.val : ℤ) = r % (c i : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg r hciZ.ne')
      rw [hval]; linarith [Int.mul_ediv_add_emod r (c i : ℤ)]
    refine ⟨⟨i, r₀⟩, mem_univ _, q, ?_, ?_⟩
    · rw [← L_add_mul_c p u a c hc i _ q τ, ← hr_eq]; exact hr1
    · rw [← R_add_mul_c p u a c hc i _ q τ, ← hr_eq]; exact hr2
  have hEx : ∃ n : ℕ, ∃ S : Finset Arc, S.card = n ∧ covers S := ⟨univ.card, univ, rfl, h_univ⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = Nat.find hEx := ⟨Nat.find hEx, rfl⟩
  have hSpec := Nat.find_spec hEx; rw [← hm_def] at hSpec
  rcases hSpec with ⟨S, hScard, hScov⟩
  have hm_pos : 0 < m := by rcases hScov 0 with ⟨e, heS, _⟩; rw [← hScard]; exact card_pos.mpr ⟨e, heS⟩
  have hS_min : ∀ e ∈ S, ¬ covers (S.erase e) := fun e heS hcov' =>
    Nat.find_min hEx (by rw [← hm_def, card_erase_of_mem heS, hScard]; omega) ⟨S.erase e, rfl, hcov'⟩
  let q₀ : Arc → ℤ := fun e => -⌊L p u a c e.1 (e.2.val : ℤ) τ / (p : ℝ)⌋
  let L' : Arc → ℝ := fun e => L p u a c e.1 (e.2.val : ℤ) τ + (q₀ e : ℝ) * (p : ℝ)
  let R' : Arc → ℝ := fun e => R p u a c e.1 (e.2.val : ℤ) τ + (q₀ e : ℝ) * (p : ℝ)
  have hL'_range : ∀ e : Arc, 0 ≤ L' e ∧ L' e < (p : ℝ) := fun e => by
    have hfr : L' e = (p : ℝ) * Int.fract (L p u a c e.1 (e.2.val : ℤ) τ / (p : ℝ)) := by
      dsimp only [L', q₀, Int.fract]; push_cast; field_simp [hp_pos.ne']; ring
    rw [hfr]; exact ⟨mul_nonneg hp_pos.le (Int.fract_nonneg _), by nlinarith [Int.fract_lt_one (L p u a c e.1 (e.2.val : ℤ) τ / (p : ℝ))]⟩
  have hRL' : ∀ e : Arc, R' e - L' e = (p : ℝ) / (10 * (c e.1 : ℝ)) := fun e => by
    dsimp only [R', L']; linarith [R_sub_L p u a c hc e.1 (e.2.val : ℤ) τ]
  have hno_contain : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → ∀ q : ℤ,
      ¬ (L' e₁ + (q : ℝ) * (p : ℝ) ≤ L' e₂ ∧ R' e₂ ≤ R' e₁ + (q : ℝ) * (p : ℝ)) := by
    intro e₁ he₁ e₂ he₂ hne q ⟨h1, h2⟩; apply hS_min e₂ he₂; intro k
    rcases hScov k with ⟨e, heS, qk, hk1, hk2⟩
    by_cases he : e = e₂
    · rw [he] at hk1 hk2
      refine ⟨e₁, mem_erase.mpr ⟨hne, he₁⟩, qk - q₀ e₂ + q + q₀ e₁, ?_, ?_⟩
      · have : L p u a c e₁.1 (e₁.2.val : ℤ) τ + ((qk - q₀ e₂ + q + q₀ e₁ : ℤ) : ℝ) * (p : ℝ) =
            (L' e₁ + (q : ℝ) * (p : ℝ)) + ((qk - q₀ e₂ : ℤ) : ℝ) * (p : ℝ) := by dsimp [L']; push_cast; ring
        have : L p u a c e₂.1 (e₂.2.val : ℤ) τ + (qk : ℝ) * (p : ℝ) = L' e₂ + ((qk - q₀ e₂ : ℤ) : ℝ) * (p : ℝ) := by
          dsimp [L']; push_cast; ring
        linarith
      · have : R p u a c e₁.1 (e₁.2.val : ℤ) τ + ((qk - q₀ e₂ + q + q₀ e₁ : ℤ) : ℝ) * (p : ℝ) =
            (R' e₁ + (q : ℝ) * (p : ℝ)) + ((qk - q₀ e₂ : ℤ) : ℝ) * (p : ℝ) := by dsimp [R']; push_cast; ring
        have : R p u a c e₂.1 (e₂.2.val : ℤ) τ + (qk : ℝ) * (p : ℝ) = R' e₂ + ((qk - q₀ e₂ : ℤ) : ℝ) * (p : ℝ) := by
          dsimp [R']; push_cast; ring
        linarith
    · exact ⟨e, mem_erase.mpr ⟨he, heS⟩, qk, hk1, hk2⟩
  have hL'_inj : InjOn L' (S : Set Arc) := fun e₁ he₁ e₂ he₂ heq => by
    by_contra hne
    rcases le_total (R' e₁) (R' e₂) with hle | hle
    · exact hno_contain e₂ he₂ e₁ he₁ (Ne.symm hne) 0 ⟨by simp [heq], by simp [hle]⟩
    · exact hno_contain e₁ he₁ e₂ he₂ hne 0 ⟨by simp [heq], by simp [hle]⟩
  have himg_card : (S.image L').card = m := by rw [card_image_of_injOn hL'_inj, hScard]
  let emb : Fin m ↪o ℝ := (S.image L').orderEmbOfFin himg_card
  have hseq_ex : ∀ t : Fin m, ∃ e ∈ S, L' e = emb t := fun t => mem_image.mp (orderEmbOfFin_mem (S.image L') himg_card t)
  let seq : Fin m → Arc := fun t => Classical.choose (hseq_ex t)
  have hseq_mem : ∀ t : Fin m, seq t ∈ S := fun t => (Classical.choose_spec (hseq_ex t)).1
  have hseq_L' : ∀ t : Fin m, L' (seq t) = emb t := fun t => (Classical.choose_spec (hseq_ex t)).2
  have hseq_mono_L' : StrictMono (fun t : Fin m => L' (seq t)) := fun t₁ t₂ hlt => by
    dsimp only; rw [hseq_L', hseq_L']; exact emb.strictMono hlt
  have hseq_inj : Function.Injective seq := fun t₁ t₂ h => hseq_mono_L'.injective (by rw [h])
  have hseq_surj : ∀ e ∈ S, ∃ t : Fin m, seq t = e := fun e heS => by
    have hr : L' e ∈ Set.range emb := by rw [range_orderEmbOfFin (S.image L') himg_card]; exact mem_image_of_mem L' heS
    rcases hr with ⟨t, ht⟩; exact ⟨t, hL'_inj (hseq_mem t) heS (by rw [hseq_L', ht])⟩
  have hR'_step : ∀ t : Fin m, (ht : t.val + 1 < m) → R' (seq t) < R' (seq ⟨t.val + 1, ht⟩) := fun t ht => by
    by_contra hle; push Not at hle
    have hL_lt : L' (seq t) < L' (seq ⟨t.val + 1, ht⟩) := hseq_mono_L' (by simp [Fin.lt_def])
    exact hno_contain (seq t) (hseq_mem t) (seq ⟨t.val + 1, ht⟩) (hseq_mem _)
      (fun h => (ne_of_lt hL_lt) (by rw [h])) 0 ⟨by simp [hL_lt.le], by simp [hle]⟩
  have hR'_wrap : R' (seq ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩) < R' (seq ⟨0, hm_pos⟩) + (p : ℝ) := by
    by_cases hm1 : m = 1
    · rw [show (⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ : Fin m) = ⟨0, hm_pos⟩ by ext; omega]; linarith
    · by_contra hle; push Not at hle
      exact hno_contain (seq ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩) (hseq_mem _) (seq ⟨0, hm_pos⟩) (hseq_mem _)
        (fun h => by have : m - 1 = 0 := congrArg Fin.val (hseq_inj h); omega) (-1)
        ⟨by push_cast; linarith [(hL'_range (seq ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩)).2, (hL'_range (seq ⟨0, hm_pos⟩)).1], by push_cast; linarith⟩
  have hmZ_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm_pos
  let idx : ℤ → Fin m := fun n => ⟨(n % (m : ℤ)).toNat, by
    have := Int.emod_nonneg n hmZ_pos.ne'; have := Int.emod_lt_of_pos n hmZ_pos; omega⟩
  let Ltilde : ℤ → ℝ := fun n => L' (seq (idx n)) + ((n / (m : ℤ) : ℤ) : ℝ) * (p : ℝ)
  let Rtilde : ℤ → ℝ := fun n => R' (seq (idx n)) + ((n / (m : ℤ) : ℤ) : ℝ) * (p : ℝ)
  have hstep_mod_div : ∀ n : ℤ,
      ((n % (m : ℤ) + 1 < (m : ℤ)) ∧ (n + 1) % (m : ℤ) = n % (m : ℤ) + 1 ∧ (n + 1) / (m : ℤ) = n / (m : ℤ)) ∨
      (n % (m : ℤ) = (m : ℤ) - 1 ∧ (n + 1) % (m : ℤ) = 0 ∧ (n + 1) / (m : ℤ) = n / (m : ℤ) + 1) := by
    intro n; set r := n % (m : ℤ); set q := n / (m : ℤ)
    have hr0 := Int.emod_nonneg n hmZ_pos.ne'; have hr1 := Int.emod_lt_of_pos n hmZ_pos
    have hn_eq : n = (m : ℤ) * q + r := (Int.mul_ediv_add_emod n (m : ℤ)).symm
    by_cases hlast : r + 1 < (m : ℤ)
    · refine Or.inl ⟨hlast, ?_, ?_⟩
      · rw [show n + 1 = (m : ℤ) * q + (r + 1) by linarith, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) hlast]
      · rw [show n + 1 = (m : ℤ) * q + (r + 1) by linarith, Int.mul_add_ediv_left _ _ hmZ_pos.ne',
          Int.ediv_eq_zero_of_lt (by omega) hlast, add_zero]
    · have hr_last : r = (m : ℤ) - 1 := by omega
      refine Or.inr ⟨hr_last, ?_, ?_⟩
      · rw [show n + 1 = (m : ℤ) * (q + 1) + 0 by linarith, Int.mul_add_emod_self_left, Int.zero_emod]
      · rw [show n + 1 = (m : ℤ) * (q + 1) + 0 by linarith, Int.mul_add_ediv_left _ _ hmZ_pos.ne', Int.zero_ediv, add_zero]
  have hLtilde_mono : StrictMono Ltilde := strictMono_int_of_lt_succ fun n => by
    rcases hstep_mod_div n with ⟨hlast, hmod, hdiv⟩ | ⟨_, _, hdiv⟩
    · dsimp only [Ltilde]; rw [hdiv]
      have hlt : idx n < idx (n + 1) := by
        rw [Fin.lt_def]; show (n % (m : ℤ)).toNat < ((n + 1) % (m : ℤ)).toNat
        rw [hmod]; have := Int.emod_nonneg n hmZ_pos.ne'; omega
      linarith [hseq_mono_L' hlt]
    · dsimp only [Ltilde]; rw [hdiv]; push_cast; linarith [(hL'_range (seq (idx n))).2, (hL'_range (seq (idx (n + 1)))).1]
  have hRtilde_mono : StrictMono Rtilde := strictMono_int_of_lt_succ fun n => by
    rcases hstep_mod_div n with ⟨hlast, hmod, hdiv⟩ | ⟨hr_last, hmod, hdiv⟩
    · dsimp only [Rtilde]; rw [hdiv]
      have := Int.emod_nonneg n hmZ_pos.ne'
      rw [show idx (n + 1) = ⟨(idx n).val + 1, by dsimp [idx]; omega⟩ by
        ext; show ((n + 1) % (m : ℤ)).toNat = (n % (m : ℤ)).toNat + 1; rw [hmod]; omega]
      linarith [hR'_step (idx n) (by dsimp [idx]; omega)]
    · dsimp only [Rtilde]; rw [hdiv]
      rw [show idx n = ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩ by ext; show (n % (m : ℤ)).toNat = m - 1; omega,
        show idx (n + 1) = ⟨0, hm_pos⟩ by ext; show ((n + 1) % (m : ℤ)).toNat = 0; rw [hmod]; rfl]
      push_cast; linarith [hR'_wrap]
  have hno_int_gap : ∀ t : ℤ, ¬ ∃ k : ℤ, Rtilde t < (k : ℝ) ∧ (k : ℝ) < Ltilde (t + 1) := by
    intro t ⟨k, hk1, hk2⟩; rcases hScov k with ⟨e, heS, q, hq1, hq2⟩
    rcases hseq_surj e heS with ⟨u_idx, hu_eq⟩
    set n : ℤ := (m : ℤ) * (q - q₀ e) + (u_idx.val : ℤ)
    have hidx_n : idx n = u_idx := Fin.ext (by
      dsimp [idx, n]; rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr u_idx.isLt)]
      exact Int.toNat_natCast u_idx.val)
    have hdiv_n : n / (m : ℤ) = q - q₀ e := by
      dsimp [n]; rw [Int.mul_add_ediv_left _ _ hmZ_pos.ne', Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr u_idx.isLt), add_zero]
    have hLn : Ltilde n ≤ (k : ℝ) := by dsimp [Ltilde]; rw [hidx_n, hdiv_n, hu_eq]; dsimp [L']; push_cast; linarith
    have hRn : (k : ℝ) ≤ Rtilde n := by dsimp [Rtilde]; rw [hidx_n, hdiv_n, hu_eq]; dsimp [R']; push_cast; linarith
    rcases le_or_gt n t with hle | hgt
    · linarith [hRtilde_mono.monotone hle]
    · linarith [hLtilde_mono.monotone (by omega : t + 1 ≤ n)]
  have hsum_eq : ∑ i, ∑ j, W p u a c x i j τ =
      ∑ e : Arc, ∑ j : Fin 11, ∑' s : ℤ, wgt p u a c x e.1 j (e.2.val : ℤ) s τ := by
    dsimp only [W]
    calc ∑ i : Fin 11, ∑ j : Fin 11, ∑ r ∈ range (c i), ∑' s : ℤ, wgt p u a c x i j (r : ℤ) s τ
        = ∑ i : Fin 11, ∑ r ∈ range (c i), ∑ j : Fin 11, ∑' s : ℤ, wgt p u a c x i j (r : ℤ) s τ :=
            sum_congr rfl fun _ _ => sum_comm
      _ = ∑ i : Fin 11, ∑ r : Fin (c i), ∑ j : Fin 11, ∑' s : ℤ, wgt p u a c x i j (r.val : ℤ) s τ :=
            sum_congr rfl fun _ _ => (Fin.sum_univ_eq_sum_range _ _).symm
      _ = _ := (Fintype.sum_sigma (fun e : Σ i : Fin 11, Fin (c i) =>
            ∑ j : Fin 11, ∑' s : ℤ, wgt p u a c x e.1 j (e.2.val : ℤ) s τ)).symm
  rw [hsum_eq]
  have hpick : ∀ t : Fin m, x + (Ltilde ((t.val : ℤ) + 1) - Rtilde (t.val : ℤ)) / (p : ℝ) ≤
      ∑ j : Fin 11, ∑' s : ℤ, wgt p u a c x (seq t).1 j ((seq t).2.val : ℤ) s τ := by
    intro t
    have hidx_t : idx (t.val : ℤ) = t := Fin.ext (by
      dsimp [idx]; rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr t.isLt)]; exact Int.toNat_natCast t.val)
    have hdiv_t : (t.val : ℤ) / (m : ℤ) = 0 := Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr t.isLt)
    set t' := idx ((t.val : ℤ) + 1); set wrap := ((t.val : ℤ) + 1) / (m : ℤ)
    set j_t := (seq t').1; set s_t := ((seq t').2.val : ℤ) + (q₀ (seq t') + wrap - q₀ (seq t)) * (c j_t : ℤ)
    have hR_eq : R p u a c (seq t).1 ((seq t).2.val : ℤ) τ = Rtilde (t.val : ℤ) - (q₀ (seq t) : ℝ) * (p : ℝ) := by
      dsimp [Rtilde, R']; rw [hidx_t, hdiv_t]; simp
    have hL_eq : L p u a c j_t s_t τ = Ltilde ((t.val : ℤ) + 1) - (q₀ (seq t) : ℝ) * (p : ℝ) := by
      dsimp [s_t, j_t]; rw [L_add_mul_c p u a c hc]; dsimp [Ltilde, L', t', wrap]; push_cast; ring
    have hgap_eq : gap p u a c (seq t).1 j_t ((seq t).2.val : ℤ) s_t τ = Ltilde ((t.val : ℤ) + 1) - Rtilde (t.val : ℤ) := by
      dsimp [gap]; rw [hL_eq, hR_eq]; ring
    have hno_k : ¬ ∃ k : ℤ, R p u a c (seq t).1 ((seq t).2.val : ℤ) τ < (k : ℝ) ∧ (k : ℝ) < L p u a c j_t s_t τ :=
      fun ⟨k, hk1, hk2⟩ => hno_int_gap (t.val : ℤ) ⟨k + q₀ (seq t) * (p : ℤ), by push_cast; linarith, by push_cast; linarith⟩
    have hwgt_ge : x + (Ltilde ((t.val : ℤ) + 1) - Rtilde (t.val : ℤ)) / (p : ℝ) ≤
        wgt p u a c x (seq t).1 j_t ((seq t).2.val : ℤ) s_t τ := by
      unfold wgt; rw [ite_eq_left_iff.mpr (fun h => absurd (Or.inr hno_k) h), hgap_eq]; exact le_max_right _ _
    have htsum_ge := (wgt_summable p u a c hp400 hc x (seq t).1 j_t (seq t).2.val (seq t).2.isLt τ).le_tsum s_t
      (fun s _ => wgt_nonneg p u a c x _ _ _ s τ)
    have hfin_ge := single_le_sum (f := fun j => ∑' s : ℤ, wgt p u a c x (seq t).1 j ((seq t).2.val : ℤ) s τ)
      (fun j _ => tsum_nonneg fun s => wgt_nonneg p u a c x (seq t).1 j ((seq t).2.val : ℤ) s τ) (mem_univ j_t)
    linarith
  have htelesc : ∑ t : Fin m, (Ltilde ((t.val : ℤ) + 1) - Ltilde (t.val : ℤ)) = (p : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => Ltilde ((n : ℤ) + 1) - Ltilde (n : ℤ)) m]
    have hcongr : ∑ n ∈ Finset.range m, (Ltilde ((n : ℤ) + 1) - Ltilde (n : ℤ)) =
        ∑ n ∈ Finset.range m, (Ltilde (((n + 1 : ℕ) : ℤ)) - Ltilde (n : ℤ)) :=
      Finset.sum_congr rfl fun n _ => by push_cast; rfl
    rw [hcongr, sum_range_sub (fun n : ℕ => Ltilde (n : ℤ)) m]
    have hLm : Ltilde (m : ℤ) = L' (seq ⟨0, hm_pos⟩) + (p : ℝ) := by
      dsimp [Ltilde, idx]; rw [Int.ediv_self hmZ_pos.ne']; simp
    have hL0 : Ltilde 0 = L' (seq ⟨0, hm_pos⟩) := by dsimp [Ltilde, idx]; simp
    simp only [Nat.cast_zero, hLm, hL0]; ring
  have hsum_lower : ∑ t : Fin m, (x + (Ltilde ((t.val : ℤ) + 1) - Rtilde (t.val : ℤ)) / (p : ℝ)) =
      1 + ∑ e ∈ S, (x - 1 / (10 * (c e.1 : ℝ))) := by
    have hsplit : ∀ t : Fin m, x + (Ltilde ((t.val : ℤ) + 1) - Rtilde (t.val : ℤ)) / (p : ℝ) =
        (Ltilde ((t.val : ℤ) + 1) - Ltilde (t.val : ℤ)) / (p : ℝ) + (x - 1 / (10 * (c (seq t).1 : ℝ))) := fun t => by
      have hidx_t : idx (t.val : ℤ) = t := Fin.ext (by
        dsimp [idx]; rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr t.isLt)]; exact Int.toNat_natCast t.val)
      have hlen : Rtilde (t.val : ℤ) - Ltilde (t.val : ℤ) = (p : ℝ) / (10 * (c (seq t).1 : ℝ)) := by
        dsimp [Rtilde, Ltilde]; rw [hidx_t]; linarith [hRL' (seq t)]
      have hci : (c (seq t).1 : ℝ) ≠ 0 := (c_posR c hc (seq t).1).ne'
      have hdiv : (Rtilde (t.val : ℤ) - Ltilde (t.val : ℤ)) / (p : ℝ) = 1 / (10 * (c (seq t).1 : ℝ)) := by
        rw [hlen]; field_simp [hp_pos.ne', hci]
      linarith [show (Ltilde ((t.val : ℤ) + 1) - Rtilde (t.val : ℤ)) / (p : ℝ) =
        (Ltilde ((t.val : ℤ) + 1) - Ltilde (t.val : ℤ)) / (p : ℝ) - (Rtilde (t.val : ℤ) - Ltilde (t.val : ℤ)) / (p : ℝ) by ring]
    simp_rw [hsplit]; rw [sum_add_distrib, ← sum_div, htelesc, div_self hp_pos.ne']
    congr 1; exact sum_bij (fun t _ => seq t) (fun t _ => hseq_mem t) (fun _ _ _ _ h => hseq_inj h)
      (fun e he => by rcases hseq_surj e he with ⟨t, ht⟩; exact ⟨t, mem_univ t, ht⟩) (fun _ _ => rfl)
  have hS_ge_univ : ∑ e : Arc, (x - 1 / (10 * (c e.1 : ℝ))) ≤ ∑ e ∈ S, (x - 1 / (10 * (c e.1 : ℝ))) := by
    have hle0 : ∑ e ∈ univ \ S, (x - 1 / (10 * (c e.1 : ℝ))) ≤ 0 := sum_nonpos fun e _ => by
      have hci3 : (c e.1 : ℝ) ≤ 3 := by exact_mod_cast (hc e.1).2
      have hci_pos := c_posR c hc e.1
      have : (1 : ℝ) / 30 ≤ 1 / (10 * (c e.1 : ℝ)) := (one_div_le_one_div (by norm_num) (by linarith)).mpr (by linarith)
      linarith
    linarith [sum_sdiff (subset_univ S) (f := fun e : Arc => x - 1 / (10 * (c e.1 : ℝ)))]
  have huniv_eval : 1 + ∑ e : Arc, (x - 1 / (10 * (c e.1 : ℝ))) = K c * x - 1 / 10 := by
    rw [Fintype.sum_sigma]
    have hinner : ∀ i : Fin 11, ∑ _ : Fin (c i), (x - 1 / (10 * (c i : ℝ))) = (c i : ℝ) * x - 1 / 10 := fun i => by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [(c_posR c hc i).ne']
    simp_rw [hinner]; rw [sum_sub_distrib, ← sum_mul]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, K]; norm_num; ring
  calc K c * x - 1 / 10
      = 1 + ∑ e : Arc, (x - 1 / (10 * (c e.1 : ℝ))) := huniv_eval.symm
    _ ≤ 1 + ∑ e ∈ S, (x - 1 / (10 * (c e.1 : ℝ))) := by linarith
    _ = ∑ t : Fin m, (x + (Ltilde ((t.val : ℤ) + 1) - Rtilde (t.val : ℤ)) / (p : ℝ)) := hsum_lower.symm
    _ ≤ ∑ t : Fin m, ∑ j : Fin 11, ∑' s : ℤ, wgt p u a c x (seq t).1 j ((seq t).2.val : ℤ) s τ :=
          sum_le_sum fun t _ => hpick t
    _ = ∑ e ∈ S, ∑ j : Fin 11, ∑' s : ℤ, wgt p u a c x e.1 j (e.2.val : ℤ) s τ :=
          sum_bij (fun t _ => seq t) (fun t _ => hseq_mem t) (fun _ _ _ _ h => hseq_inj h)
            (fun e he => by rcases hseq_surj e he with ⟨t, ht⟩; exact ⟨t, mem_univ t, ht⟩) (fun _ _ => rfl)
    _ ≤ ∑ e : Arc, ∑ j : Fin 11, ∑' s : ℤ, wgt p u a c x e.1 j (e.2.val : ℤ) s τ :=
          sum_le_univ_sum_of_nonneg fun e => sum_nonneg fun j _ => tsum_nonneg fun s => wgt_nonneg p u a c x e.1 j _ s τ

/-! ### Part C2: Integrability of `W`, exact integral of `W`, and measure bound on `full` -/

private lemma intervalIntegrable_sum_fn {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [h1]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_fn {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert hi
    rw [h1, Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum_fn s f a b fun j hj => hf j (Finset.mem_insert_of_mem hj))]
    rw [ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

lemma wgt_le_bound (hp400 : 400 < p) {x : ℝ} (hx0 : 0 < x)
    (i j : Fin 11) (r s : ℤ) (τ : ℝ) :
    wgt p u a c x i j r s τ ≤ x + 1 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := p_posR p hp400
  have hbound_pos : 0 ≤ x + 1 / (p : ℝ) := by positivity
  by_cases hgt : 1 < gap p u a c i j r s τ
  · rw [wgt_eq_zero_of_gap_gt_one p u a c x i j r s τ hgt]
    exact hbound_pos
  · push Not at hgt
    unfold wgt
    split_ifs
    · refine max_le hbound_pos ?_
      have hdiv : gap p u a c i j r s τ / (p : ℝ) ≤ 1 / (p : ℝ) :=
        div_le_div_of_nonneg_right hgt hp_pos.le
      linarith
    · exact hbound_pos

lemma measurable_wgt (x : ℝ) (i j : Fin 11) (r s : ℤ) :
    Measurable (fun τ : ℝ => wgt p u a c x i j r s τ) := by
  have hR : Measurable (fun τ : ℝ => R p u a c i r τ) := by
    unfold R
    exact (measurable_const.sub (measurable_const.mul measurable_id)).div_const _
  have hL : Measurable (fun τ : ℝ => L p u a c j s τ) := by
    unfold L
    exact (measurable_const.sub (measurable_const.mul measurable_id)).div_const _
  have hgap : Measurable (fun τ : ℝ => gap p u a c i j r s τ) := hL.sub hR
  have hset1 : MeasurableSet {τ : ℝ | gap p u a c i j r s τ ≤ 0} :=
    measurableSet_le hgap measurable_const
  have hset2 : MeasurableSet {τ : ℝ | ∃ k : ℤ, R p u a c i r τ < (k : ℝ) ∧ (k : ℝ) < L p u a c j s τ} := by
    have heq : {τ : ℝ | ∃ k : ℤ, R p u a c i r τ < (k : ℝ) ∧ (k : ℝ) < L p u a c j s τ} =
        ⋃ k : ℤ, ({τ : ℝ | R p u a c i r τ < (k : ℝ)} ∩ {τ : ℝ | (k : ℝ) < L p u a c j s τ}) := by
      ext τ; simp
    rw [heq]
    exact MeasurableSet.iUnion fun k =>
      (measurableSet_lt hR measurable_const).inter (measurableSet_lt measurable_const hL)
  have hcond : MeasurableSet {τ : ℝ | gap p u a c i j r s τ ≤ 0 ∨
      ¬ ∃ k : ℤ, R p u a c i r τ < (k : ℝ) ∧ (k : ℝ) < L p u a c j s τ} :=
    hset1.union hset2.compl
  have hval : Measurable (fun τ : ℝ => max (0 : ℝ) (x + gap p u a c i j r s τ / (p : ℝ))) :=
    measurable_const.max (measurable_const.add (hgap.div_const _))
  exact Measurable.ite hcond hval measurable_const

lemma W_intervalIntegrable (hp400 : 400 < p) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3)
    {x : ℝ} (hx0 : 0 < x) (i j : Fin 11) :
    IntervalIntegrable (W p u a c x i j) volume 0 1 := by
  rcases gap_bounded_s_finset p u a c hp400 hc x i j 0 1 with ⟨F, hF⟩
  have hfin_int : IntervalIntegrable
      (fun τ : ℝ => ∑ r ∈ range (c i), ∑ s ∈ F, wgt p u a c x i j (r : ℤ) s τ) volume 0 1 := by
    refine intervalIntegrable_sum_fn _ _ 0 1 fun r _ =>
      intervalIntegrable_sum_fn _ _ 0 1 fun s _ =>
        IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := x + 1 / (p : ℝ)))
          (measurable_wgt p u a c x i j (r : ℤ) s).aestronglyMeasurable
          (ae_of_all _ fun τ => by
            dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (wgt_nonneg p u a c x i j (r : ℤ) s τ)]
            exact wgt_le_bound p u a c hp400 hx0 i j (r : ℤ) s τ)
  refine hfin_int.congr_ae ?_
  show ∀ᵐ τ ∂volume.restrict (uIoc (0 : ℝ) 1), _
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards with τ hτ
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ
  unfold W
  refine sum_congr rfl fun r hr => (tsum_eq_sum fun s hs => ?_).symm
  rcases hF r hr τ ⟨hτ.1.le, hτ.2⟩ s hs with hlt | hgt
  · exact wgt_eq_zero_of_gap_le p u a c hp400 x i j (r : ℤ) s τ hlt.le
  · exact wgt_eq_zero_of_gap_gt_one p u a c x i j (r : ℤ) s τ hgt

lemma W_integral_eq (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) {x : ℝ} (hx0 : 0 < x)
    {i j : Fin 11} (hN : N a c i j ≠ 0) :
    ∫ τ in (0 : ℝ)..1, W p u a c x i j τ =
      ((c i : ℝ) * (c j : ℝ)) / (p : ℝ) *
        ((p : ℝ) * x ^ 2 / 2 + x * J p u a c i j + M p u a c i j / (p : ℝ)) := by
  set d0 := d p u a c i j; set G0 := G p u a c i j; set N0 := N a c i j
  set A0 := A p u a c i j; set θ0 := θ p u a c i j
  have hp_pos := p_posR p hp400; have hci_pos := c_posR c hc i; have hcj_pos := c_posR c hc j
  have hNne : (N0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN
  have hd_pos : 0 < d0 := d_pos p u a c hp hp400 hu hc hN
  have hd_posR : (0 : ℝ) < (d0 : ℝ) := Nat.cast_pos.mpr hd_pos
  have hdZ_pos : (0 : ℤ) < (d0 : ℤ) := Int.natCast_pos.mpr hd_pos
  have hG_pos : 0 < G0 := G_pos p u a c hp hp400 hu hc i j
  have hGd : G0 * d0 = N0.natAbs := G_mul_d p u a c hp hp400 hu hc i j
  have hA_ne : A0 ≠ 0 := A_ne_zero p u a c hp hp400 hu hc hN
  have hB_ne : (d0 : ℝ) - A0 ≠ 0 := d_sub_A_ne_zero p u a c hp hp400 hu hc hN
  rcases gap_bounded_s_finset p u a c hp400 hc x i j 0 1 with ⟨F, hF⟩
  have hW_fin : ∀ τ ∈ Icc (0 : ℝ) 1,
      W p u a c x i j τ = ∑ r ∈ range (c i), ∑ s ∈ F, wgt p u a c x i j (r : ℤ) s τ := by
    intro τ hτ; unfold W
    refine sum_congr rfl fun r hr => tsum_eq_sum fun s hs => ?_
    rcases hF r hr τ hτ s hs with hlt | hgt
    · exact wgt_eq_zero_of_gap_le p u a c hp400 x i j (r : ℤ) s τ hlt.le
    · exact wgt_eq_zero_of_gap_gt_one p u a c x i j (r : ℤ) s τ hgt
  have hW_int_eq : ∫ τ in (0 : ℝ)..1, W p u a c x i j τ =
      ∑ r ∈ range (c i), ∑ s ∈ F, ∫ τ in (0 : ℝ)..1, wgt p u a c x i j (r : ℤ) s τ := by
    rw [integral_congr fun τ hτ => hW_fin τ (by rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hτ)]
    have hw_int : ∀ r : ℕ, ∀ s : ℤ, IntervalIntegrable (fun τ => wgt p u a c x i j (r : ℤ) s τ) volume 0 1 :=
      fun r s => IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := x + 1 / (p : ℝ)))
        (measurable_wgt p u a c x i j (r : ℤ) s).aestronglyMeasurable
        (ae_of_all _ fun τ => by
          dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (wgt_nonneg p u a c x i j (r : ℤ) s τ)]
          exact wgt_le_bound p u a c hp400 hx0 i j (r : ℤ) s τ)
    rw [integral_sum_fn _ _ 0 1 (fun r _ => intervalIntegrable_sum_fn _ _ 0 1 fun s _ => hw_int r s)]
    exact sum_congr rfl fun r _ => integral_sum_fn _ _ 0 1 fun s _ => hw_int r s
  set a_lin : ℝ := (p : ℝ) * (N0 : ℝ) / ((c i : ℝ) * (c j : ℝ))
  have ha_inv : |a_lin|⁻¹ = ((c i : ℝ) * (c j : ℝ)) / ((p : ℝ) * (N0.natAbs : ℝ)) := by
    dsimp only [a_lin]
    rw [abs_div, abs_mul, abs_of_pos hp_pos, abs_mul, abs_of_pos hci_pos, abs_of_pos hcj_pos, inv_div]
    have habsN : |(N0 : ℝ)| = (N0.natAbs : ℝ) := by
      rcases le_total 0 N0 with hle | hle
      · rw [abs_of_nonneg (by exact_mod_cast hle : (0 : ℝ) ≤ (N0 : ℝ))]
        simpa using (congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg hle)).symm
      · rw [abs_of_nonpos (by exact_mod_cast hle : (N0 : ℝ) ≤ 0)]
        simpa using (congrArg (Int.cast (R := ℝ)) (Int.ofNat_natAbs_of_nonpos hle)).symm
    rw [habsN]
  let τ_inv : ℤ → ℤ → ℝ → ℝ := fun r s z =>
    (((c i : ℝ) * (c j : ℝ) * z) / (p : ℝ) - (c i : ℝ) * (s : ℝ) + (c j : ℝ) * (r : ℝ) +
      ((c i : ℝ) + (c j : ℝ)) / 20) / (N0 : ℝ)
  let H_int : ℤ → ℤ → ℤ := fun r s => v₀ p u a c i j * s - w₀ p u a c i j * r
  let Rz : ℤ → ℤ → ℝ → ℝ := fun r s z => ((H_int r s : ℝ) - θ0 - A0 * z) / (d0 : ℝ)
  let g_rs : ℤ → ℤ → ℝ → ℝ := fun r s z =>
    if z ≤ 0 ∨ ¬ ∃ k : ℤ, Rz r s z < (k : ℝ) ∧ (k : ℝ) < Rz r s z + z
    then max 0 (x + z / (p : ℝ)) else 0
  let F_rs : ℤ → ℤ → ℝ → ℝ := fun r s z => if 0 ≤ τ_inv r s z ∧ τ_inv r s z < 1 then g_rs r s z else 0
  have hpx_le : -(p : ℝ) * x ≤ 1 := by nlinarith
  have hF_rs_supp : ∀ r s : ℤ, ∀ z ∉ Set.Ioc (-(p : ℝ) * x) 1, F_rs r s z = 0 := by
    intro r s z hz; simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hz
    dsimp only [F_rs, g_rs]; split_ifs with h1 h2
    · rcases hz with hlo | hhi
      · exact max_eq_left (by have := (div_le_iff₀ hp_pos).mpr (by linarith : z ≤ (-x) * (p : ℝ)); linarith)
      · exfalso; rcases h2 with hle | hno
        · linarith
        · exact hno ⟨⌊Rz r s z⌋ + 1, by push_cast; exact Int.lt_floor_add_one _,
            by push_cast; linarith [Int.floor_le (Rz r s z)]⟩
    · rfl
    · rfl
  have hF_rs_meas : ∀ r s : ℤ, Measurable (F_rs r s) := by
    intro r s
    have hτm : Measurable (τ_inv r s) :=
      (((measurable_const.mul measurable_id).div_const _ |>.sub measurable_const |>.add
        measurable_const |>.add measurable_const).div_const _)
    have hRm : Measurable (Rz r s) := (measurable_const.sub (measurable_const.mul measurable_id)).div_const _
    have hLm : Measurable (fun z => Rz r s z + z) := hRm.add measurable_id
    have hs2 : MeasurableSet {z : ℝ | ∃ k : ℤ, Rz r s z < (k : ℝ) ∧ (k : ℝ) < Rz r s z + z} := by
      have heq : {z : ℝ | ∃ k : ℤ, Rz r s z < (k : ℝ) ∧ (k : ℝ) < Rz r s z + z} =
          ⋃ k : ℤ, ({z : ℝ | Rz r s z < (k : ℝ)} ∩ {z : ℝ | (k : ℝ) < Rz r s z + z}) := by ext z; simp
      rw [heq]; exact MeasurableSet.iUnion fun k =>
        (measurableSet_lt hRm measurable_const).inter (measurableSet_lt measurable_const hLm)
    exact Measurable.ite
      ((measurableSet_le measurable_const hτm).inter (measurableSet_lt hτm measurable_const))
      (Measurable.ite ((measurableSet_le measurable_id measurable_const).union hs2.compl)
        (measurable_const.max (measurable_const.add (measurable_id.div_const _))) measurable_const)
      measurable_const
  have hF_rs_int : ∀ r s : ℤ, IntervalIntegrable (F_rs r s) volume (-(p : ℝ) * x) 1 := by
    intro r s
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := x + 1 / (p : ℝ)))
      (hF_rs_meas r s).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    dsimp only
    have hbp : 0 ≤ x + 1 / (p : ℝ) := by positivity
    by_cases hgt : 1 < z
    · rw [hF_rs_supp r s z (by simp [Set.mem_Ioc]; intro _; linarith), norm_zero]; exact hbp
    · push Not at hgt
      have hnn : 0 ≤ F_rs r s z := by dsimp only [F_rs, g_rs]; split_ifs <;> first | exact le_max_left _ _ | exact le_refl 0
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      dsimp only [F_rs, g_rs]; split_ifs
      · exact max_le hbp (by linarith [div_le_div_of_nonneg_right hgt hp_pos.le])
      · exact hbp
      · exact hbp
  have hcov_single : ∀ r s : ℤ,
      ∫ τ in (0 : ℝ)..1, wgt p u a c x i j r s τ = |a_lin|⁻¹ * ∫ z in (-(p : ℝ) * x)..1, F_rs r s z := by
    intro r s
    set b_lin : ℝ := (p : ℝ) / ((c i : ℝ) * (c j : ℝ)) *
      ((c i : ℝ) * (s : ℝ) - (c j : ℝ) * (r : ℝ) - ((c i : ℝ) + (c j : ℝ)) / 20)
    have hgap_lin : ∀ τ : ℝ, gap p u a c i j r s τ = a_lin * τ + b_lin := fun τ => by
      rw [gap_formula p u a c hc]; dsimp only [a_lin, b_lin, N0]; ring
    have hτ_inv_lin : ∀ τ : ℝ, τ_inv r s (a_lin * τ + b_lin) = τ := fun τ => by
      dsimp only [τ_inv, a_lin, b_lin]; field_simp [hci_pos.ne', hcj_pos.ne', hp_pos.ne', hNne]; ring
    have hind_eq : ∀ τ : ℝ, (Ico (0 : ℝ) 1).indicator (wgt p u a c x i j r s) τ = F_rs r s (a_lin * τ + b_lin) := by
      intro τ
      have hR : R p u a c i r τ = Rz r s (a_lin * τ + b_lin) := by
        rw [← hgap_lin τ]; exact R_formula_in_d p u a c hp hp400 hu hc hN r s τ
      have hL : L p u a c j s τ = Rz r s (a_lin * τ + b_lin) + (a_lin * τ + b_lin) := by
        have hg : gap p u a c i j r s τ = L p u a c j s τ - R p u a c i r τ := rfl
        linarith [hgap_lin τ, hR]
      dsimp only [F_rs, g_rs]; rw [hτ_inv_lin τ, indicator_apply]; unfold wgt
      rw [hgap_lin τ, hR, hL]; simp [Set.mem_Ico]
    calc ∫ τ in (0 : ℝ)..1, wgt p u a c x i j r s τ
        = ∫ τ in Ioc (0 : ℝ) 1, wgt p u a c x i j r s τ := integral_of_le (by norm_num)
      _ = ∫ τ in Ico (0 : ℝ) 1, wgt p u a c x i j r s τ := setIntegral_congr_set Ico_ae_eq_Ioc.symm
      _ = ∫ τ : ℝ, (Ico (0 : ℝ) 1).indicator (wgt p u a c x i j r s) τ := (MeasureTheory.integral_indicator measurableSet_Ico).symm
      _ = ∫ τ : ℝ, F_rs r s (a_lin * τ + b_lin) := by simp_rw [hind_eq]
      _ = |a_lin|⁻¹ * ∫ z : ℝ, F_rs r s z := by
            have h1 : ∫ τ : ℝ, F_rs r s (a_lin * τ + b_lin) = |a_lin⁻¹| • ∫ y : ℝ, F_rs r s (y + b_lin) :=
              Measure.integral_comp_mul_left (fun y : ℝ => F_rs r s (y + b_lin)) a_lin
            have h2 : ∫ y : ℝ, F_rs r s (y + b_lin) = ∫ z : ℝ, F_rs r s z :=
              integral_add_right_eq_self (F_rs r s) b_lin
            rw [h1, h2, smul_eq_mul, abs_inv]
      _ = |a_lin|⁻¹ * ∫ z in Ioc (-(p : ℝ) * x) 1, F_rs r s z := by
            congr 1; rw [← MeasureTheory.integral_indicator measurableSet_Ioc]; congr 1; ext z
            by_cases hz : z ∈ Ioc (-(p : ℝ) * x) 1
            · rw [indicator_of_mem hz]
            · rw [indicator_of_notMem hz, hF_rs_supp r s z hz]
      _ = |a_lin|⁻¹ * ∫ z in (-(p : ℝ) * x)..1, F_rs r s z := by rw [integral_of_le hpx_le]
  have htotal_z : ∫ τ in (0 : ℝ)..1, W p u a c x i j τ =
      |a_lin|⁻¹ * ∫ z in (-(p : ℝ) * x)..1, ∑ r ∈ range (c i), ∑ s ∈ F, F_rs (r : ℤ) s z := by
    rw [hW_int_eq]; simp_rw [hcov_single, ← mul_sum]; congr 1; symm
    rw [integral_sum_fn (range (c i)) (fun r z => ∑ s ∈ F, F_rs (r : ℤ) s z) (-(p : ℝ) * x) 1
      (fun r _ => intervalIntegrable_sum_fn F (fun s z => F_rs (r : ℤ) s z) (-(p : ℝ) * x) 1 fun s _ => hF_rs_int (r : ℤ) s)]
    exact sum_congr rfl fun r _ => integral_sum_fn F (fun s z => F_rs (r : ℤ) s z) (-(p : ℝ) * x) 1 fun s _ => hF_rs_int (r : ℤ) s
  let S_set : ℝ → Set (ℤ × ℤ) := fun z =>
    {rs : ℤ × ℤ | 0 ≤ rs.1 ∧ rs.1 < (c i : ℤ) ∧ 0 ≤ τ_inv rs.1 rs.2 z ∧ τ_inv rs.1 rs.2 z < 1}
  have hS_lat : ∀ z : ℝ, (S_set z).ncard = N0.natAbs ∧
      ∀ h : Fin d0, ({rs ∈ S_set z | H_int rs.1 rs.2 % (d0 : ℤ) = (h.val : ℤ)}).ncard = G0 := by
    intro z
    have hlat := lattice_card_and_equidist p (c i) (c j) G0 d0 N0 (v₀ p u a c i j) (w₀ p u a c i j)
      (((c i : ℝ) * (c j : ℝ) * z) / (p : ℝ) + ((c i : ℝ) + (c j : ℝ)) / 20)
      hp hp400 (hc i).1 (hc i).2 (hc j).1 (hc j).2 hN hG_pos hd_pos hGd
      (v0_w0_coprime p u a c hp hp400 hu hc hN) (v0_w0_lin p u a c hp hp400 hu hc i j)
    have hτ_eq : ∀ rs : ℤ × ℤ, (((c i : ℝ) * (c j : ℝ) * z) / (p : ℝ) + ((c i : ℝ) + (c j : ℝ)) / 20 -
        (c i : ℝ) * (rs.2 : ℝ) + (c j : ℝ) * (rs.1 : ℝ)) / (N0 : ℝ) = τ_inv rs.1 rs.2 z :=
      fun rs => by dsimp only [τ_inv]; ring
    simpa [S_set, H_int, hτ_eq] using hlat
  let box : Finset (ℤ × ℤ) := ((range (c i)).image (fun r : ℕ => (r : ℤ))) ×ˢ F
  have hS_filt : ∀ z ∈ Icc (-(p : ℝ) * x) 1,
      ((box.filter (fun rs => 0 ≤ τ_inv rs.1 rs.2 z ∧ τ_inv rs.1 rs.2 z < 1) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) =
        S_set z := by
    intro z hz; ext rs
    simp only [mem_coe, mem_filter, S_set, mem_ofPred_eq]
    constructor
    · rintro ⟨hbox, hτ⟩
      simp only [box, mem_product, Finset.mem_image, Finset.mem_range] at hbox
      rcases hbox.1 with ⟨r, hr, hreq⟩
      exact ⟨by rw [← hreq]; exact Int.natCast_nonneg r, by rw [← hreq]; exact_mod_cast hr, hτ.1, hτ.2⟩
    · rintro ⟨hr0, hr1, hτ0, hτ1⟩
      refine ⟨?_, hτ0, hτ1⟩
      rw [mem_product, Finset.mem_image]
      have hr_nat : rs.1.toNat < c i := by omega
      have hr_eq : (rs.1.toNat : ℤ) = rs.1 := by omega
      refine ⟨⟨rs.1.toNat, Finset.mem_range.mpr hr_nat, hr_eq⟩, ?_⟩
      by_contra hs_not
      have hgap_z : gap p u a c i j (rs.1.toNat : ℤ) rs.2 (τ_inv rs.1 rs.2 z) = z := by
        rw [gap_formula p u a c hc, hr_eq]; dsimp only [τ_inv, N0]
        have hNne' : (N a c i j : ℝ) ≠ 0 := hNne
        field_simp [hci_pos.ne', hcj_pos.ne', hp_pos.ne', hNne']; ring
      rcases hF rs.1.toNat (Finset.mem_range.mpr hr_nat) (τ_inv rs.1 rs.2 z) ⟨hτ0, hτ1.le⟩ rs.2 hs_not with hlt | hgt
      · rw [hgap_z] at hlt; linarith [hz.1]
      · rw [hgap_z] at hgt; linarith [hz.2]
  have hsum_box_eq : ∀ z : ℝ, ∑ r ∈ range (c i), ∑ s ∈ F, F_rs (r : ℤ) s z = ∑ rs ∈ box, F_rs rs.1 rs.2 z :=
    fun z => by
      rw [show box = ((range (c i)).image (fun r : ℕ => (r : ℤ))) ×ˢ F from rfl, sum_product,
        sum_image (g := fun r : ℕ => (r : ℤ)) (fun _ _ _ _ h => Nat.cast_inj.mp h)]
  have hsplit := integral_add_adjacent_intervals
    (intervalIntegrable_sum_fn (Finset.range (c i)) (fun r z => ∑ s ∈ F, F_rs (r : ℤ) s z) (-(p : ℝ) * x) 0 fun r _ =>
      intervalIntegrable_sum_fn F (fun s z => F_rs (r : ℤ) s z) (-(p : ℝ) * x) 0 fun s _ =>
        (hF_rs_int (r : ℤ) s).mono_set (by
          rw [uIcc_of_le (by nlinarith : -(p : ℝ) * x ≤ 0), uIcc_of_le hpx_le]
          intro z hz; exact ⟨hz.1, by linarith [hz.2]⟩))
    (intervalIntegrable_sum_fn (Finset.range (c i)) (fun r z => ∑ s ∈ F, F_rs (r : ℤ) s z) 0 1 fun r _ =>
      intervalIntegrable_sum_fn F (fun s z => F_rs (r : ℤ) s z) 0 1 fun s _ =>
        (hF_rs_int (r : ℤ) s).mono_set (by
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le hpx_le]
          intro z hz; exact ⟨by nlinarith [hz.1], hz.2⟩))
  have hint_neg : ∫ z in (-(p : ℝ) * x)..0, ∑ r ∈ range (c i), ∑ s ∈ F, F_rs (r : ℤ) s z =
      (N0.natAbs : ℝ) * ((p : ℝ) * x ^ 2 / 2) := by
    have hcongr : ∫ z in (-(p : ℝ) * x)..0, ∑ r ∈ range (c i), ∑ s ∈ F, F_rs (r : ℤ) s z =
        ∫ z in (-(p : ℝ) * x)..0, (N0.natAbs : ℝ) * (x + z / (p : ℝ)) := by
      apply integral_congr; intro z hz
      rw [uIcc_of_le (by nlinarith : -(p : ℝ) * x ≤ 0)] at hz; dsimp only; rw [hsum_box_eq z]
      have hnn : 0 ≤ x + z / (p : ℝ) := by
        have := (le_div_iff₀ hp_pos).mpr (by linarith [hz.1] : (-x) * (p : ℝ) ≤ z); linarith
      have hterm : ∀ rs ∈ box, F_rs rs.1 rs.2 z =
          if 0 ≤ τ_inv rs.1 rs.2 z ∧ τ_inv rs.1 rs.2 z < 1 then x + z / (p : ℝ) else 0 := fun rs _ => by
        dsimp only [F_rs, g_rs]; split_ifs with h1 h2
        · exact max_eq_right hnn
        · exact absurd (Or.inl hz.2) h2
        · rfl
      rw [sum_congr rfl hterm, ← sum_filter, sum_const, nsmul_eq_mul]
      have hcard : (box.filter (fun rs => 0 ≤ τ_inv rs.1 rs.2 z ∧ τ_inv rs.1 rs.2 z < 1)).card = N0.natAbs := by
        rw [← ncard_coe_finset, hS_filt z ⟨hz.1, by linarith [hz.2]⟩]; exact (hS_lat z).1
      rw [hcard]
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hid : IntervalIntegrable (fun z : ℝ => z) volume (-(p : ℝ) * x) 0 := continuous_id.intervalIntegrable _ _
    rw [integral_add (intervalIntegrable_const (μ := volume) (a := -(p : ℝ) * x) (b := 0) (c := x)) (hid.div_const _),
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id, smul_eq_mul]
    field_simp [hp_pos.ne']; ring
  have hint_pos : ∫ z in (0 : ℝ)..1, ∑ r ∈ range (c i), ∑ s ∈ F, F_rs (r : ℤ) s z =
      (N0.natAbs : ℝ) * (x * J p u a c i j + M p u a c i j / (p : ℝ)) := by
    have hae1 : ∀ᵐ z : ℝ ∂volume, z ∉ {z : ℝ | ∃ k : ℤ, (k : ℝ) = θ0 + A0 * z} :=
      ae_iff.mpr (by simpa using ((countable_range fun k : ℤ => ((k : ℝ) - θ0) / A0).mono
        (by rintro z ⟨k, hk⟩; exact ⟨k, by field_simp [hA_ne]; linarith⟩)).measure_zero volume)
    have hae2 : ∀ᵐ z : ℝ ∂volume, z ∉ {z : ℝ | ∃ k : ℤ, (k : ℝ) = θ0 + A0 * z - (d0 : ℝ) * z} :=
      ae_iff.mpr (by simpa using ((countable_range fun k : ℤ => ((k : ℝ) - θ0) / (A0 - (d0 : ℝ))).mono
        (by rintro z ⟨k, hk⟩; exact ⟨k, by
          have hne : A0 - (d0 : ℝ) ≠ 0 := by intro h; apply hB_ne; linarith
          field_simp [hne]; linarith⟩)).measure_zero volume)
    have hae3 : ∀ᵐ z : ℝ ∂volume, z ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    have hcongr_ae : ∫ z in (0 : ℝ)..1, ∑ r ∈ range (c i), ∑ s ∈ F, F_rs (r : ℤ) s z =
        ∫ z in (0 : ℝ)..1, (N0.natAbs : ℝ) * (x * P p u a c i j z + z * P p u a c i j z / (p : ℝ)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hae1, hae2, hae3] with z hz1 hz2 hz_ne1 hz_mem
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz_mem
      have hz0 : 0 < z := hz_mem.1; have hz_lt1 : z < 1 := lt_of_le_of_ne hz_mem.2 hz_ne1
      rw [hsum_box_eq z]
      let Sfin := box.filter (fun rs => 0 ≤ τ_inv rs.1 rs.2 z ∧ τ_inv rs.1 rs.2 z < 1)
      have hSfin_eq : (Sfin : Set (ℤ × ℤ)) = S_set z := hS_filt z ⟨by nlinarith, hz_mem.2⟩
      let good : Fin d0 → Prop := fun h =>
        ¬ ∃ k : ℤ, ((h.val : ℝ) - θ0 - A0 * z) / (d0 : ℝ) < (k : ℝ) ∧
          (k : ℝ) < ((h.val : ℝ) - θ0 - A0 * z + (d0 : ℝ) * z) / (d0 : ℝ)
      let res : ℤ × ℤ → Fin d0 := fun rs =>
        ⟨(H_int rs.1 rs.2 % (d0 : ℤ)).toNat, by
          have := Int.emod_nonneg (H_int rs.1 rs.2) hdZ_pos.ne'
          have := Int.emod_lt_of_pos (H_int rs.1 rs.2) hdZ_pos; omega⟩
      have hcond_res : ∀ rs : ℤ × ℤ,
          (¬ ∃ k : ℤ, Rz rs.1 rs.2 z < (k : ℝ) ∧ (k : ℝ) < Rz rs.1 rs.2 z + z) ↔ good (res rs) := by
        intro rs; set q : ℤ := H_int rs.1 rs.2 / (d0 : ℤ)
        have hdiv : (H_int rs.1 rs.2 : ℝ) = (d0 : ℝ) * (q : ℝ) + ((res rs).val : ℝ) := by
          have hval : ((res rs).val : ℤ) = H_int rs.1 rs.2 % (d0 : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg _ hdZ_pos.ne')
          exact_mod_cast (by rw [hval]; exact (Int.mul_ediv_add_emod _ _).symm : H_int rs.1 rs.2 = (d0 : ℤ) * q + ((res rs).val : ℤ))
        have hs1 : Rz rs.1 rs.2 z = (((res rs).val : ℝ) - θ0 - A0 * z) / (d0 : ℝ) + (q : ℝ) := by
          dsimp only [Rz]; rw [hdiv]; field_simp [hd_posR.ne']; ring
        have hs2 : Rz rs.1 rs.2 z + z = (((res rs).val : ℝ) - θ0 - A0 * z + (d0 : ℝ) * z) / (d0 : ℝ) + (q : ℝ) := by
          rw [hs1]; field_simp [hd_posR.ne']; ring
        rw [hs2, hs1]; apply not_congr; constructor
        · rintro ⟨k, h1, h2⟩; exact ⟨k - q, by push_cast; linarith, by push_cast; linarith⟩
        · rintro ⟨k, h1, h2⟩; exact ⟨k + q, by push_cast; linarith, by push_cast; linarith⟩
      have hF_eval : ∑ rs ∈ box, F_rs rs.1 rs.2 z = ∑ rs ∈ Sfin, (if good (res rs) then x + z / (p : ℝ) else 0) := by
        rw [show ∑ rs ∈ box, F_rs rs.1 rs.2 z = ∑ rs ∈ Sfin, g_rs rs.1 rs.2 z from (sum_filter _ _).symm]
        refine sum_congr rfl fun rs _ => ?_
        dsimp only [g_rs]; simp only [not_le.mpr hz0, false_or, hcond_res rs]
        split_ifs
        · exact max_eq_right (by positivity)
        · rfl
      rw [hF_eval, ← sum_fiberwise_of_maps_to (g := res) (t := univ) (fun _ _ => mem_univ _)]
      have hfiber_card : ∀ h : Fin d0, (Sfin.filter (fun rs => res rs = h)).card = G0 := by
        intro h; rw [← ncard_coe_finset]
        have heq_set : ((Sfin.filter (fun rs => res rs = h) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) =
            {rs ∈ S_set z | H_int rs.1 rs.2 % (d0 : ℤ) = (h.val : ℤ)} := by
          ext rs; simp only [mem_coe, mem_filter, mem_ofPred_eq]; rw [← mem_coe, hSfin_eq]; constructor
          · rintro ⟨hrs, hres⟩
            have hval := congrArg Fin.val hres; dsimp [res] at hval
            have := Int.emod_nonneg (H_int rs.1 rs.2) hdZ_pos.ne'; exact ⟨hrs, by omega⟩
          · rintro ⟨hrs, hmod⟩; refine ⟨hrs, by ext; dsimp [res]; rw [hmod]; exact Int.toNat_natCast h.val⟩
        rw [heq_set]; exact (hS_lat z).2 h
      have hsum_h : ∑ h : Fin d0, ∑ rs ∈ Sfin.filter (fun rs => res rs = h), (if good (res rs) then x + z / (p : ℝ) else 0) =
          (G0 : ℝ) * (({h : Fin d0 | good h}).ncard : ℝ) * (x + z / (p : ℝ)) := by
        have h1 : ∀ h : Fin d0,
            ∑ rs ∈ Sfin.filter (fun rs => res rs = h), (if good (res rs) then x + z / (p : ℝ) else 0) =
              if good h then (G0 : ℝ) * (x + z / (p : ℝ)) else 0 := fun h => by
          rw [sum_congr rfl fun rs hrs => by rw [(mem_filter.mp hrs).2], sum_const, hfiber_card h, nsmul_eq_mul]
          split_ifs <;> ring
        simp_rw [h1]; rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hcard : (univ.filter good).card = ({h : Fin d0 | good h}).ncard := by
          rw [← ncard_coe_finset]; congr 1; ext h; simp
        rw [hcard]; ring
      rw [hsum_h, ncard_good_res_eq θ0 A0 d0 hd_pos z hz0 hz_lt1 (fun k hk => hz1 ⟨k, hk⟩) (fun k hk => hz2 ⟨k, hk⟩)]
      have hGdR : (G0 : ℝ) * (d0 : ℝ) = (N0.natAbs : ℝ) := by exact_mod_cast hGd
      change (G0 : ℝ) * ((d0 : ℝ) * P p u a c i j z) * (x + z / (p : ℝ)) = _
      linear_combination (P p u a c i j z * (x + z / (p : ℝ))) * hGdR
    have hPi : IntervalIntegrable (P p u a c i j) volume 0 1 := intervalIntegrable_P_gen θ0 A0 d0 hd_pos hB_ne
    have hMi : IntervalIntegrable (fun z => z * P p u a c i j z) volume 0 1 := intervalIntegrable_mul_P_gen θ0 A0 d0 hd_pos hB_ne
    have hN' : N a c i j ≠ 0 := hN
    rw [hcongr_ae, intervalIntegral.integral_const_mul, integral_add (hPi.const_mul x) (hMi.div_const (p : ℝ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
    unfold J M; simp only [hN', ↓reduceIte]
  rw [htotal_z, ← hsplit, hint_neg, hint_pos, ha_inv]
  have hNabs_ne : (N0.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hN)
  field_simp [hp_pos.ne', hNabs_ne]; ring

/-! #### Part 4: Measure upper bound on `full` -/

lemma measurableSet_full : MeasurableSet (full p u a c) := by
  unfold full
  have heq : {τ ∈ Set.Ioo (0 : ℝ) 1 | ∀ l : Fin p, ∃ i,
      ρ ((V p u a c i : ℝ) * (τ + (l.val : ℝ)) / (p : ℝ)) ≤ 1 / 20} =
      Set.Ioo (0 : ℝ) 1 ∩ ⋂ l : Fin p, ⋃ i : Fin 11,
        {τ : ℝ | ρ ((V p u a c i : ℝ) * (τ + (l.val : ℝ)) / (p : ℝ)) ≤ 1 / 20} := by
    ext τ; simp
  rw [heq]
  refine measurableSet_Ioo.inter (MeasurableSet.iInter fun l => MeasurableSet.iUnion fun i => ?_)
  have hρm : Measurable (ρ : ℝ → ℝ) :=
    (measurable_fract (R := ℝ)).min (measurable_const.sub (measurable_fract (R := ℝ)))
  have hlin : Measurable (fun τ : ℝ => (V p u a c i : ℝ) * (τ + (l.val : ℝ)) / (p : ℝ)) :=
    (measurable_const.mul (measurable_id.add measurable_const)).div_const _
  exact measurableSet_le (hρm.comp hlin) measurable_const

lemma volume_real_full_le (hp : Nat.Prime p) (hp400 : 400 < p) (hu : ¬ (p : ℤ) ∣ u)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ 3) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 30)
    (Jₛ Mₛ : ℝ) (hJ : pairSum c (J p u a c) ≤ Jₛ)
    (hM : pairSum c (fun i j => (M p u a c i j + M p u a c j i) / 2) ≤ Mₛ)
    (hKx : 1 / 10 < K c * x) :
    volume.real (full p u a c) ≤
      (pairSum c (fun _ _ => 1) * x ^ 2 + 2 * Jₛ * x / (p : ℝ) +
        2 * Mₛ / (p : ℝ) ^ 2) / (K c * x - 1 / 10) := by
  have hp_pos := p_posR p hp400; have hKx_pos : 0 < K c * x - 1 / 10 := by linarith
  let F : ℝ → ℝ := fun τ => ∑ i : Fin 11, ∑ j : Fin 11, W p u a c x i j τ
  have hW_int : ∀ i j, IntervalIntegrable (W p u a c x i j) volume 0 1 := fun i j => W_intervalIntegrable p u a c hp400 hc hx0 i j
  have hF_int : IntervalIntegrable F volume 0 1 := intervalIntegrable_sum_fn _ _ 0 1 fun i _ => intervalIntegrable_sum_fn _ _ 0 1 fun j _ => hW_int i j
  have hfull_sub : full p u a c ⊆ Ioc (0 : ℝ) 1 := fun τ hτ => ⟨hτ.1.1, hτ.1.2.le⟩
  have hmarkov : (K c * x - 1 / 10) * volume.real (full p u a c) ≤ ∫ τ in (0 : ℝ)..1, F τ := by
    calc (K c * x - 1 / 10) * volume.real (full p u a c)
        = ∫ _ in full p u a c, (K c * x - 1 / 10) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ τ in full p u a c, F τ :=
            setIntegral_mono_on (integrableOn_const (ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono hfull_sub)))
              (hF_int.1.mono_set hfull_sub) (measurableSet_full p u a c)
              fun τ hτ => full_weight_lower_bound p u a c hp hp400 hu hc hx1 hτ
      _ ≤ ∫ τ in Ioc (0 : ℝ) 1, F τ :=
            setIntegral_mono_set hF_int.1 (ae_of_all _ fun τ => sum_nonneg fun i _ => sum_nonneg fun j _ =>
              sum_nonneg fun r _ => tsum_nonneg fun s => wgt_nonneg p u a c x i j (r : ℤ) s τ)
              (Eventually.of_forall hfull_sub)
      _ = ∫ τ in (0 : ℝ)..1, F τ := (integral_of_le (by norm_num)).symm
  have hint_F : ∫ τ in (0 : ℝ)..1, F τ = ∑ i, ∑ j, ∫ τ in (0 : ℝ)..1, W p u a c x i j τ := by
    dsimp only [F]
    rw [integral_sum_fn _ _ 0 1 (fun i _ => intervalIntegrable_sum_fn _ _ 0 1 fun j _ => hW_int i j)]
    exact sum_congr rfl fun i _ => integral_sum_fn _ _ 0 1 fun j _ => hW_int i j
  set f : Fin 11 → Fin 11 → ℝ := fun i j => ∫ τ in (0 : ℝ)..1, W p u a c x i j τ
  have hpair_eq : ∑ i, ∑ j, f i j = ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
    have hsplit : ∀ i j : Fin 11, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := fun i j => by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [hlt, not_lt.mpr hlt.le]
      · have hW0 : ∀ τ, W p u a c x i i τ = 0 := W_eq_zero_of_N_eq_zero p u a c hp400 hc hx1 (by unfold N; ring)
        simp [f, hW0]
      · simp [hgt, not_lt.mpr hgt.le]
    calc ∑ i, ∑ j, f i j
        = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
            sum_congr rfl fun i _ => sum_congr rfl fun j _ => hsplit i j
      _ = (∑ i, ∑ j, if i < j then f i j else 0) + (∑ i, ∑ j, if i < j then f j i else 0) := by
            simp_rw [sum_add_distrib]; congr 1; exact sum_comm
      _ = _ := by simp_rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> ring
  have hsingle_le : ∀ i j, f i j ≤ (c i : ℝ) * (c j : ℝ) * (x ^ 2 / 2 + x * J p u a c i j / (p : ℝ) + M p u a c i j / (p : ℝ) ^ 2) := by
    intro i j; dsimp only [f]
    by_cases hN : N a c i j = 0
    · have hW0 := W_eq_zero_of_N_eq_zero p u a c hp400 hc hx1 hN
      have hJ0 : J p u a c i j = 0 := by unfold J; simp [hN]
      have hM0 : M p u a c i j = 0 := by unfold M; simp [hN]
      simp only [hW0, intervalIntegral.integral_zero, hJ0, hM0, mul_zero, zero_div, add_zero]; positivity
    · rw [W_integral_eq p u a c hp hp400 hu hc hx0 hN]
      exact (show _ = _ by field_simp [hp_pos.ne']).le
  have hps_mul : ∀ (g : Fin 11 → Fin 11 → ℝ) (k : ℝ),
      ∑ i, ∑ j, (if i < j then (c i : ℝ) * (c j : ℝ) * g i j * k else 0) = pairSum c g * k := fun g k => by
    unfold pairSum; rw [sum_mul]
    exact sum_congr rfl fun i _ => by rw [sum_mul]; exact sum_congr rfl fun j _ => by split_ifs <;> ring
  have hsum_bound : ∫ τ in (0 : ℝ)..1, F τ ≤
      pairSum c (fun _ _ => 1) * x ^ 2 + 2 * Jₛ * x / (p : ℝ) + 2 * Mₛ / (p : ℝ) ^ 2 := by
    rw [hint_F]
    calc ∑ i, ∑ j, f i j = ∑ i, ∑ j, if i < j then f i j + f j i else 0 := hpair_eq
      _ ≤ ∑ i, ∑ j, ((if i < j then (c i : ℝ) * (c j : ℝ) * 1 * x ^ 2 else 0) +
            (if i < j then (c i : ℝ) * (c j : ℝ) * J p u a c i j * (2 * x / (p : ℝ)) else 0) +
            (if i < j then (c i : ℝ) * (c j : ℝ) * ((M p u a c i j + M p u a c j i) / 2) * (2 / (p : ℝ) ^ 2) else 0)) := by
            refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
            split_ifs
            · have h1 := hsingle_le i j; have h2 := hsingle_le j i
              rw [← J_symm p u a c hp hp400 hu hc i j] at h2
              have hrhs : (c i : ℝ) * (c j : ℝ) * (x ^ 2 / 2 + x * J p u a c i j / (p : ℝ) + M p u a c i j / (p : ℝ) ^ 2) +
                  (c j : ℝ) * (c i : ℝ) * (x ^ 2 / 2 + x * J p u a c i j / (p : ℝ) + M p u a c j i / (p : ℝ) ^ 2) =
                  (c i : ℝ) * (c j : ℝ) * 1 * x ^ 2 + (c i : ℝ) * (c j : ℝ) * J p u a c i j * (2 * x / (p : ℝ)) +
                  (c i : ℝ) * (c j : ℝ) * ((M p u a c i j + M p u a c j i) / 2) * (2 / (p : ℝ) ^ 2) := by ring
              linarith
            · norm_num
      _ = pairSum c (fun _ _ => 1) * x ^ 2 + pairSum c (J p u a c) * (2 * x / (p : ℝ)) +
            pairSum c (fun i j => (M p u a c i j + M p u a c j i) / 2) * (2 / (p : ℝ) ^ 2) := by
            simp_rw [sum_add_distrib, hps_mul]
      _ ≤ _ := by
            have h1 := mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ 2 * x / (p : ℝ))
            have h2 := mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ 2 / (p : ℝ) ^ 2)
            linarith [show Jₛ * (2 * x / (p : ℝ)) = 2 * Jₛ * x / (p : ℝ) by ring,
              show Mₛ * (2 / (p : ℝ) ^ 2) = 2 * Mₛ / (p : ℝ) ^ 2 by ring]
  rw [le_div_iff₀ hKx_pos]; linarith

end ProblemSetup

end
end Conjectures.LonelyRunner.WeightedGridGapCoverAux

theorem Conjectures.LonelyRunner.WeightedGridGapCover : (by
  classical
  exact ∀ (p : ℕ) (u : ℤ) (a : Fin 11 → ℤ) (c : Fin 11 → ℕ),
    Nat.Prime p → 400 < p → ¬ (p : ℤ) ∣ u → (∀ i, 1 ≤ c i ∧ c i ≤ 3) →
    let V : Fin 11 → ℤ := fun i => (p : ℤ) * a i + (c i : ℤ) * u
    Function.Injective (fun i => (V i).natAbs) →
    let N : Fin 11 → Fin 11 → ℤ := fun i j => (c j : ℤ) * a i - (c i : ℤ) * a j
    let G : Fin 11 → Fin 11 → ℕ := fun i j => Nat.gcd (V i).natAbs (V j).natAbs
    let d : Fin 11 → Fin 11 → ℕ := fun i j => (N i j).natAbs / G i j
    let v₀ : Fin 11 → Fin 11 → ℤ := fun i j => Int.sign (N i j) * (V i / (G i j : ℤ))
    let w₀ : Fin 11 → Fin 11 → ℤ := fun i j => Int.sign (N i j) * (V j / (G i j : ℤ))
    let A : Fin 11 → Fin 11 → ℝ := fun i j => (c j : ℝ) * (v₀ i j : ℝ) / (p : ℝ)
    let θ : Fin 11 → Fin 11 → ℝ := fun i j => ((v₀ i j : ℝ) + (w₀ i j : ℝ)) / 20
    let R : Fin 11 → ℤ → ℝ → ℝ := fun i r τ =>
      ((p : ℝ) * ((r : ℝ) + 1 / 20) - (V i : ℝ) * τ) / (c i : ℝ)
    let L : Fin 11 → ℤ → ℝ → ℝ := fun j s τ =>
      ((p : ℝ) * ((s : ℝ) - 1 / 20) - (V j : ℝ) * τ) / (c j : ℝ)
    let gap : Fin 11 → Fin 11 → ℤ → ℤ → ℝ → ℝ :=
      fun i j r s τ => L j s τ - R i r τ
    let wgt : ℝ → Fin 11 → Fin 11 → ℤ → ℤ → ℝ → ℝ := fun x i j r s τ =>
      if gap i j r s τ ≤ 0 ∨ ¬ ∃ k : ℤ, R i r τ < (k : ℝ) ∧ (k : ℝ) < L j s τ
      then max 0 (x + gap i j r s τ / (p : ℝ)) else 0
    let W : ℝ → Fin 11 → Fin 11 → ℝ → ℝ := fun x i j τ =>
      ∑ r ∈ Finset.range (c i), ∑' s : ℤ, wgt x i j (r : ℤ) s τ
    let P : Fin 11 → Fin 11 → ℝ → ℝ := fun i j z =>
      ({k : ℤ | θ i j + A i j * z < (k : ℝ) ∧
        (k : ℝ) < θ i j + A i j * z + (d i j : ℝ) * (1 - z)}.ncard : ℝ) / (d i j : ℝ)
    let J : Fin 11 → Fin 11 → ℝ := fun i j =>
      if N i j = 0 then 0 else ∫ z in (0 : ℝ)..1, P i j z
    let M : Fin 11 → Fin 11 → ℝ := fun i j =>
      if N i j = 0 then 0 else ∫ z in (0 : ℝ)..1, z * P i j z
    let φ : ℝ → ℝ := fun t => Int.fract t * (1 - Int.fract t)
    let ρ : ℝ → ℝ := fun t => min (Int.fract t) (1 - Int.fract t)
    let full : Set ℝ := {τ ∈ Set.Ioo (0 : ℝ) 1 | ∀ l : Fin p, ∃ i,
      ρ ((V i : ℝ) * (τ + (l.val : ℝ)) / (p : ℝ)) ≤ 1 / 20}
    let K : ℝ := ∑ i, (c i : ℝ)
    let pairSum : (Fin 11 → Fin 11 → ℝ) → ℝ := fun f =>
      ∑ i, ∑ j, if i < j then (c i : ℝ) * (c j : ℝ) * f i j else 0
    ∀ x : ℝ, 0 < x → x < 1 / 30 →
      (∀ τ ∈ full, K * x - 1 / 10 ≤ ∑ i, ∑ j, W x i j τ) ∧
      (∀ i j, N i j = 0 → ∀ τ : ℝ, W x i j τ = 0) ∧
      (∀ i j, N i j ≠ 0 →
        0 < d i j ∧ Nat.gcd (c i) (c j) ∣ d i j ∧
        (∀ (r s : ℤ) (τ : ℝ),
          gap i j r s τ = (p : ℝ) / ((c i : ℝ) * (c j : ℝ)) *
            ((c i : ℝ) * (s : ℝ) - (c j : ℝ) * (r : ℝ) -
              ((c i : ℝ) + (c j : ℝ)) / 20 + (N i j : ℝ) * τ) ∧
          R i r τ = (((V i * s - V j * r : ℤ) : ℝ) -
            ((V i : ℝ) + (V j : ℝ)) / 20) / (N i j : ℝ) -
            ((c j : ℝ) * (V i : ℝ)) / ((p : ℝ) * (N i j : ℝ)) * gap i j r s τ) ∧
        (∀ z : ℝ,
          let τ : ℤ × ℤ → ℝ := fun rs =>
            (((c i : ℝ) * (c j : ℝ) * z) / (p : ℝ) -
              (c i : ℝ) * (rs.2 : ℝ) + (c j : ℝ) * (rs.1 : ℝ) +
              ((c i : ℝ) + (c j : ℝ)) / 20) / (N i j : ℝ)
          let S : Set (ℤ × ℤ) := {rs | 0 ≤ rs.1 ∧ rs.1 < (c i : ℤ) ∧ 0 ≤ τ rs ∧ τ rs < 1}
          S.ncard = (N i j).natAbs ∧
          ∀ h : Fin (d i j),
            ({rs ∈ S | (v₀ i j * rs.2 - w₀ i j * rs.1) % (d i j : ℤ) = (h.val : ℤ)}).ncard =
              G i j) ∧
        J i j ≤ ((d i j : ℝ) + 1) / (2 * (d i j : ℝ)) ∧
        M i j ≤ ((d i j : ℝ) + 1) * (2 * (d i j : ℝ) + 1) / (12 * (d i j : ℝ) ^ 2) ∧
        J i j = 1 / 2 + (φ (θ i j) - φ (θ i j + A i j)) /
          (2 * A i j * ((d i j : ℝ) - A i j)) ∧
        J i j = J j i ∧
        IntervalIntegrable (W x i j) MeasureTheory.volume 0 1 ∧
        (∫ τ in (0 : ℝ)..1, W x i j τ) =
          ((c i : ℝ) * (c j : ℝ)) / (p : ℝ) *
            ((p : ℝ) * x ^ 2 / 2 + x * J i j + M i j / (p : ℝ))) ∧
      (∀ Jₛ Mₛ : ℝ, pairSum J ≤ Jₛ →
        pairSum (fun i j => (M i j + M j i) / 2) ≤ Mₛ →
        1 / 10 < K * x →
        MeasureTheory.volume.real full ≤
          (pairSum (fun _ _ => 1) * x ^ 2 + 2 * Jₛ * x / (p : ℝ) +
            2 * Mₛ / (p : ℝ) ^ 2) / (K * x - 1 / 10))) := by
  classical
  open Conjectures.LonelyRunner.WeightedGridGapCoverAux in
  intro p u a c hp hp400 hu hc _V _hV _N _G _d _v₀ _w₀ _A _θ _R _L _gap _wgt _W _P _J _M _φ _ρ _full _K _pairSum
    x hx0 hx1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ hτ
    exact full_weight_lower_bound p u a c hp hp400 hu hc hx1 hτ
  · intro i j hN τ
    exact W_eq_zero_of_N_eq_zero p u a c hp400 hc hx1 hN τ
  · intro i j hN
    have hd_pos := d_pos p u a c hp hp400 hu hc hN
    have hA_ne := A_ne_zero p u a c hp hp400 hu hc hN
    have hB_ne := d_sub_A_ne_zero p u a c hp hp400 hu hc hN
    refine ⟨hd_pos, gcd_c_dvd_d p u a c hp hp400 hu hc i j, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r s τ
      exact ⟨gap_formula p u a c hc i j r s τ, R_formula p u a c hp400 hc hN r s τ⟩
    · intro z
      change let τ : ℤ × ℤ → ℝ := fun rs =>
          (((c i : ℝ) * (c j : ℝ) * z) / (p : ℝ) -
            (c i : ℝ) * (rs.2 : ℝ) + (c j : ℝ) * (rs.1 : ℝ) +
            ((c i : ℝ) + (c j : ℝ)) / 20) / (N a c i j : ℝ)
        let S : Set (ℤ × ℤ) := {rs | 0 ≤ rs.1 ∧ rs.1 < (c i : ℤ) ∧ 0 ≤ τ rs ∧ τ rs < 1}
        S.ncard = (N a c i j).natAbs ∧
        ∀ h : Fin (d p u a c i j),
          ({rs ∈ S | (v₀ p u a c i j * rs.2 - w₀ p u a c i j * rs.1) % (d p u a c i j : ℤ) = (h.val : ℤ)}).ncard =
            G p u a c i j
      have hlat := lattice_card_and_equidist p (c i) (c j) (G p u a c i j) (d p u a c i j)
        (N a c i j) (v₀ p u a c i j) (w₀ p u a c i j)
        (((c i : ℝ) * (c j : ℝ) * z) / (p : ℝ) + ((c i : ℝ) + (c j : ℝ)) / 20)
        hp hp400 (hc i).1 (hc i).2 (hc j).1 (hc j).2 hN
        (G_pos p u a c hp hp400 hu hc i j) hd_pos (G_mul_d p u a c hp hp400 hu hc i j)
        (v0_w0_coprime p u a c hp hp400 hu hc hN) (v0_w0_lin p u a c hp hp400 hu hc i j)
      have hτ_eq : ∀ rs : ℤ × ℤ,
          (((c i : ℝ) * (c j : ℝ) * z) / (p : ℝ) + ((c i : ℝ) + (c j : ℝ)) / 20 -
            (c i : ℝ) * (rs.2 : ℝ) + (c j : ℝ) * (rs.1 : ℝ)) / (N a c i j : ℝ) =
          (((c i : ℝ) * (c j : ℝ) * z) / (p : ℝ) -
            (c i : ℝ) * (rs.2 : ℝ) + (c j : ℝ) * (rs.1 : ℝ) +
            ((c i : ℝ) + (c j : ℝ)) / 20) / (N a c i j : ℝ) := by
        intro rs; ring
      simpa [hτ_eq] using hlat
    · change J p u a c i j ≤ _
      unfold J; simp only [show N a c i j ≠ 0 from hN, ↓reduceIte]
      exact integral_P_gen_le _ _ _ hd_pos hB_ne
    · change M p u a c i j ≤ _
      unfold M; simp only [show N a c i j ≠ 0 from hN, ↓reduceIte]
      exact integral_mul_P_gen_le _ _ _ hd_pos hB_ne
    · change J p u a c i j = _
      unfold J; simp only [show N a c i j ≠ 0 from hN, ↓reduceIte]
      exact integral_P_gen_exact _ _ _ hd_pos hA_ne hB_ne
    · exact J_symm p u a c hp hp400 hu hc i j
    · exact W_intervalIntegrable p u a c hp400 hc hx0 i j
    · exact W_integral_eq p u a c hp hp400 hu hc hx0 hN
  · intro Jₛ Mₛ hJ hM hKx
    exact volume_real_full_le p u a c hp hp400 hu hc hx0 hx1 Jₛ Mₛ hJ hM hKx

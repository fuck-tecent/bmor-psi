import Mathlib

namespace Conjectures.TriangleLogSaving.Fr4Aux

open scoped BigOperators Real ComplexConjugate
open Finset MeasureTheory

noncomputable section

/-! ### Section 1: Elementary inequalities and finite sum bounds -/

lemma int_bdd {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : ℝ → E} {a b C : ℝ}
    (hm : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) : IntegrableOn f (Set.Icc a b) :=
  (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono' hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc fun x _ => hb x)

lemma intervalIntegrable_bdd {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : ℝ → E} {C : ℝ}
    (hm : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  have hi : ∀ u v : ℝ, u ≤ v → IntegrableOn f (Set.Ioc u v) := fun u v _ =>
    (int_bdd hm hb (a := u) (b := v)).mono_set Set.Ioc_subset_Icc_self
  rcases le_total a b with h | h
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr (hi a b h)
  · exact IntervalIntegrable.symm ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr (hi b a h))

lemma intervalIntegrable_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun y => ∑ i ∈ s, f i y) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma intervalIntegral_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ y in a..b, (∑ i ∈ s, f i y) = ∑ i ∈ s, ∫ y in a..b, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum_aux s f a b fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

lemma sum_union_le_add_aux {ι : Type*} [DecidableEq ι] (s₁ s₂ : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s₁ ∩ s₂, 0 ≤ f i) :
    ∑ i ∈ s₁ ∪ s₂, f i ≤ ∑ i ∈ s₁, f i + ∑ i ∈ s₂, f i := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  linarith [Finset.sum_nonneg hf]

lemma integral_mul_abs_le_L2 {a b : ℝ} (_hab : a ≤ b) {f g : ℝ → ℝ}
    (hf2 : IntegrableOn (fun x => f x ^ 2) (Set.Icc a b))
    (hg2 : IntegrableOn (fun x => g x ^ 2) (Set.Icc a b))
    (hfg : IntegrableOn (fun x => f x * g x) (Set.Icc a b)) :
    |∫ x in Set.Icc a b, f x * g x| ≤
      Real.sqrt (∫ x in Set.Icc a b, f x ^ 2) * Real.sqrt (∫ x in Set.Icc a b, g x ^ 2) := by
  let A := ∫ x in Set.Icc a b, f x ^ 2
  let B := ∫ x in Set.Icc a b, f x * g x
  let C := ∫ x in Set.Icc a b, g x ^ 2
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t => by
    have h1 : 0 ≤ ∫ x in Set.Icc a b, (t * f x - g x) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    have h1a : IntegrableOn (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) (Set.Icc a b) := by
      have heq : (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) =
          fun x => t ^ 2 * f x ^ 2 - (2 * t) * (f x * g x) := by ext x; ring
      rw [heq]
      exact (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    have h2 : ∫ x in Set.Icc a b, (t * f x - g x) ^ 2 =
        (∫ x in Set.Icc a b, t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + ∫ x in Set.Icc a b, g x ^ 2 := by
      have hfun : (fun x => (t * f x - g x) ^ 2) = fun x => (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 := by
        ext x; ring
      rw [hfun]; exact integral_add h1a hg2
    have h3 : ∫ x in Set.Icc a b, (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) = t ^ 2 * A - 2 * t * B := by
      have hsub_eq : (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) =
          fun x => t ^ 2 * f x ^ 2 - (2 * t) * (f x * g x) := by ext x; ring
      rw [hsub_eq, integral_sub (hf2.const_mul _) (hfg.const_mul _), integral_const_mul, integral_const_mul]
    linarith
  have hsq : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · by_contra hlt; push Not at hlt
      have hBne : B ≠ 0 := fun hB0 => by rw [hB0, hA0] at hlt; linarith
      have h1 := hq ((C + 1) / (2 * B)); rw [hA0, mul_zero, zero_sub] at h1
      have : -2 * ((C + 1) / (2 * B)) * B + C = -1 := by field_simp; ring
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hmin := hq (B / A)
      have : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by field_simp; ring
      rw [this, le_div_iff₀ hApos, zero_mul] at hmin; linarith
  rw [← Real.sqrt_mul hA, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq

lemma sum_inv_sq_Ico {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    (∑ m ∈ Ico M N, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
  have hle : ∀ m ∈ Ico M N, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := fun m hm => by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (hM.trans (mem_Ico.mp hm).1)
    simp only [Nat.cast_add, Nat.cast_one]
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine (sum_le_sum hle).trans ?_
  have htel := sum_Ico_sub (fun m : ℕ => -(1 / (m : ℝ))) hMN
  rw [show ∑ m ∈ Ico M N, ((1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
      ∑ m ∈ Ico M N, (-(1 / ((m + 1 : ℕ) : ℝ)) - -(1 / (m : ℝ))) from sum_congr rfl fun _ _ => by ring, htel]
  linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

lemma sum_inv_sq_tail (F : Finset ℤ) {M : ℕ} (hM : 1 ≤ M) :
    (∑ k ∈ F.filter (fun k => M < k.natAbs), (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 / (M : ℝ) := by
  let N := F.sup Int.natAbs + M + 1
  have hsub : F.filter (fun k => M < k.natAbs) ⊆
      (Ico M N).image (fun m : ℕ => ((m + 1 : ℕ) : ℤ)) ∪
        (Ico M N).image (fun m : ℕ => -((m + 1 : ℕ) : ℤ)) := fun k hk => by
    obtain ⟨hkF, hkM⟩ := mem_filter.mp hk
    have hkle : k.natAbs ≤ F.sup Int.natAbs := le_sup (f := Int.natAbs) hkF
    have hkN : k.natAbs - 1 ∈ Ico M N := mem_Ico.mpr ⟨by omega, by omega⟩
    have ha : k.natAbs - 1 + 1 = k.natAbs := by omega
    rcases Int.natAbs_eq k with hp | hn
    · exact mem_union_left _ (mem_image.mpr ⟨k.natAbs - 1, hkN, by rw [ha, ← hp]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨k.natAbs - 1, hkN, by rw [ha, ← hn]⟩)
  have h1 : ∑ k ∈ F.filter (fun k => M < k.natAbs), (1 : ℝ) / (k : ℝ) ^ 2 ≤
      ∑ k ∈ (Ico M N).image (fun m : ℕ => ((m + 1 : ℕ) : ℤ)), (1 : ℝ) / (k : ℝ) ^ 2 +
        ∑ k ∈ (Ico M N).image (fun m : ℕ => -((m + 1 : ℕ) : ℤ)), (1 : ℝ) / (k : ℝ) ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg hsub fun (k : ℤ) _ _ => div_nonneg zero_le_one (sq_nonneg (k : ℝ))).trans
      (sum_union_le_add_aux _ _ _ (fun (k : ℤ) _ => div_nonneg zero_le_one (sq_nonneg (k : ℝ))))
  have h2 : ∑ k ∈ (Ico M N).image (fun m : ℕ => ((m + 1 : ℕ) : ℤ)), (1 : ℝ) / (k : ℝ) ^ 2 ≤
      ∑ m ∈ Ico M N, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 :=
    (sum_image_le_of_nonneg (fun _ _ => div_nonneg zero_le_one (sq_nonneg _))).trans_eq
      (sum_congr rfl fun m _ => by push_cast; rfl)
  have h3 : ∑ k ∈ (Ico M N).image (fun m : ℕ => -((m + 1 : ℕ) : ℤ)), (1 : ℝ) / (k : ℝ) ^ 2 ≤
      ∑ m ∈ Ico M N, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 :=
    (sum_image_le_of_nonneg (fun _ _ => div_nonneg zero_le_one (sq_nonneg _))).trans_eq
      (sum_congr rfl fun m _ => by push_cast; ring)
  have h4 := sum_inv_sq_Ico hM (show M ≤ N by omega)
  calc ∑ k ∈ F.filter (fun k => M < k.natAbs), (1 : ℝ) / (k : ℝ) ^ 2
      ≤ 1 / (M : ℝ) + 1 / (M : ℝ) := by linarith
    _ = 2 / (M : ℝ) := by ring

lemma sum_inv_cube_tail (F : Finset ℤ) (K : ℕ) :
    (∑ k ∈ F.filter (fun k => K < k.natAbs ∧ k ≠ 0), (1 : ℝ) / (k.natAbs : ℝ) ^ 3) ≤
      4 / ((max 1 K : ℕ) : ℝ) ^ 2 := by
  by_cases hK : K = 0
  · subst hK; simp only [max_eq_left (Nat.zero_le 1), Nat.cast_one, one_pow, div_one]
    have hsub : F.filter (fun k => 0 < k.natAbs ∧ k ≠ 0) ⊆
        ({(1 : ℤ), -1} : Finset ℤ) ∪ F.filter (fun k => 1 < k.natAbs) := fun k hk => by
      obtain ⟨hkF, _, hk0⟩ := mem_filter.mp hk
      by_cases h1 : k.natAbs = 1
      · rcases Int.natAbs_eq k with hp | hn
        · rw [hp, h1]; simp
        · rw [hn, h1]; simp
      · exact mem_union_right _ (mem_filter.mpr ⟨hkF, by omega⟩)
    have h1 : ∑ k ∈ F.filter (fun k => 0 < k.natAbs ∧ k ≠ 0), (1 : ℝ) / (k.natAbs : ℝ) ^ 3 ≤
        ∑ k ∈ ({(1 : ℤ), -1} : Finset ℤ), (1 : ℝ) / (k.natAbs : ℝ) ^ 3 +
          ∑ k ∈ F.filter (fun k => 1 < k.natAbs), (1 : ℝ) / (k.natAbs : ℝ) ^ 3 :=
      (sum_le_sum_of_subset_of_nonneg hsub fun (k : ℤ) _ _ => by positivity).trans
        (sum_union_le_add_aux _ _ _ (fun (k : ℤ) _ => div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg k.natAbs) 3)))
    have h2 : (∑ k ∈ ({(1 : ℤ), -1} : Finset ℤ), (1 : ℝ) / (k.natAbs : ℝ) ^ 3) ≤ 2 := by
      rw [Finset.sum_pair (by decide : (1 : ℤ) ≠ -1)]; norm_num
    have h3 : (∑ k ∈ F.filter (fun k => 1 < k.natAbs), (1 : ℝ) / (k.natAbs : ℝ) ^ 3) ≤
        ∑ k ∈ F.filter (fun k => 1 < k.natAbs), (1 : ℝ) / (k : ℝ) ^ 2 := sum_le_sum fun k hk => by
      have hk1 : (1 : ℝ) ≤ k.natAbs := by exact_mod_cast (show 1 ≤ k.natAbs by have := (mem_filter.mp hk).2; omega)
      have hsqk : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
        rcases Int.natAbs_eq k with h | h
        · calc (k : ℝ) ^ 2 = ((k.natAbs : ℤ) : ℝ) ^ 2 := by conv_lhs => rw [h]
            _ = (k.natAbs : ℝ) ^ 2 := by simp
        · calc (k : ℝ) ^ 2 = ((-(k.natAbs : ℤ) : ℤ) : ℝ) ^ 2 := by conv_lhs => rw [h]
            _ = (k.natAbs : ℝ) ^ 2 := by simp
      rw [hsqk]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    linarith [sum_inv_sq_tail F (le_refl 1)]
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK
    rw [max_eq_right hK1]
    have hsub : F.filter (fun k => K < k.natAbs ∧ k ≠ 0) ⊆ F.filter (fun k => K < k.natAbs) :=
      fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1, (mem_filter.mp hk).2.1⟩
    have h1 : ∑ k ∈ F.filter (fun k => K < k.natAbs), (1 : ℝ) / (k.natAbs : ℝ) ^ 3 ≤
        (1 / (K : ℝ)) * ∑ k ∈ F.filter (fun k => K < k.natAbs), (1 : ℝ) / (k : ℝ) ^ 2 := by
      rw [mul_sum]; refine sum_le_sum fun k hk => ?_
      have hkK : (K : ℝ) ≤ k.natAbs := by exact_mod_cast (show K ≤ k.natAbs by have := (mem_filter.mp hk).2; omega)
      have hknat_pos : (0 : ℝ) < k.natAbs := by exact_mod_cast (show 0 < k.natAbs by have := (mem_filter.mp hk).2; omega)
      have hsqk : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
        rcases Int.natAbs_eq k with h | h
        · calc (k : ℝ) ^ 2 = ((k.natAbs : ℤ) : ℝ) ^ 2 := by conv_lhs => rw [h]
            _ = (k.natAbs : ℝ) ^ 2 := by simp
        · calc (k : ℝ) ^ 2 = ((-(k.natAbs : ℤ) : ℤ) : ℝ) ^ 2 := by conv_lhs => rw [h]
            _ = (k.natAbs : ℝ) ^ 2 := by simp
      rw [hsqk, one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (k.natAbs : ℝ)]
    have h2 := sum_inv_sq_tail F hK1
    calc _ ≤ (1 / (K : ℝ)) * (2 / (K : ℝ)) :=
          (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
            (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      _ ≤ 4 / (K : ℝ) ^ 2 := by rw [div_mul_div_comm, one_mul, ← sq]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

lemma sum_inv_le_log {M : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ Icc 1 M, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  rw [show Icc 1 M = insert 1 (Ico 2 (M + 1)) from by ext m; simp [mem_Icc, mem_Ico]; omega, sum_insert (by simp)]
  have hshift : ∑ m ∈ Ico 2 (M + 1), (1 : ℝ) / (m : ℝ) = ∑ m ∈ Ico 1 M, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) :=
    sum_bij (fun m _ => m - 1) (fun m hm => mem_Ico.mpr ⟨by have := (mem_Ico.mp hm).1; omega,
      by have := (mem_Ico.mp hm).2; omega⟩) (fun _ ha _ hb h => by rw [mem_Ico] at ha hb; omega)
      (fun k hk => ⟨k + 1, mem_Ico.mpr ⟨by have := (mem_Ico.mp hk).1; omega,
        by have := (mem_Ico.mp hk).2; omega⟩, by omega⟩) (fun m hm => by
        have := (mem_Ico.mp hm).1; rw [Nat.sub_add_cancel (by omega)])
  rw [hshift]
  have hstep : ∀ m ∈ Ico 1 M, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := fun m hm => by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Ico.mp hm).1
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / ((m + 1 : ℕ) : ℝ) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at hlog
    simp only [Nat.cast_add, Nat.cast_one] at hlog ⊢
    have heq : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by field_simp; ring
    linarith
  have hadd := add_le_add_left ((sum_le_sum hstep).trans_eq (sum_Ico_sub (fun m : ℕ => Real.log (m : ℝ)) hM)) 1
  simp only [Nat.cast_one, Real.log_one, sub_zero, one_div, inv_one] at hadd ⊢
  linarith

lemma bernoulli_nat_le {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (k + 1 : ℝ) ≤ max 1 (1 / c) * (1 + c) ^ k := by
  have h1 : 1 + (k : ℝ) * c ≤ (1 + c) ^ k := one_add_mul_le_pow (by linarith) k
  have hc2 : 1 ≤ max 1 (1 / c) * c := calc (1 : ℝ) = (1 / c) * c := by field_simp
    _ ≤ max 1 (1 / c) * c := mul_le_mul_of_nonneg_right (le_max_right _ _) hc.le
  calc (k + 1 : ℝ) = 1 + (k : ℝ) * 1 := by ring
    _ ≤ max 1 (1 / c) * 1 + (k : ℝ) * (max 1 (1 / c) * c) :=
        (add_le_add (by linarith [le_max_left (1 : ℝ) (1 / c)]) (mul_le_mul_of_nonneg_left hc2 (Nat.cast_nonneg k)))
    _ = max 1 (1 / c) * (1 + (k : ℝ) * c) := by ring
    _ ≤ max 1 (1 / c) * (1 + c) ^ k := mul_le_mul_of_nonneg_left h1 (by positivity)

/-! ### Section 2: Sawtooth, J, and Fourier approximation -/

def saw (u : ℝ) (A : ℕ) (x : ℝ) : ℝ :=
  (⌊(x + u) / (A : ℝ)⌋ : ℝ) - (⌊x / (A : ℝ)⌋ : ℝ) - u / (A : ℝ)

lemma saw_eq_fract (u : ℝ) {A : ℕ} (hA : 0 < A) (x : ℝ) :
    saw u A x = Int.fract (x / (A : ℝ)) - Int.fract ((x + u) / (A : ℝ)) := by
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  unfold saw Int.fract; rw [show (x + u) / (A : ℝ) = x / (A : ℝ) + u / (A : ℝ) by ring]; ring

lemma abs_saw_le_one (u : ℝ) {A : ℕ} (hA : 0 < A) (x : ℝ) : |saw u A x| ≤ 1 := by
  rw [saw_eq_fract u hA x]
  exact abs_le.mpr ⟨by linarith [Int.fract_nonneg (x / (A : ℝ)), Int.fract_lt_one ((x + u) / (A : ℝ))],
    by linarith [Int.fract_lt_one (x / (A : ℝ)), Int.fract_nonneg ((x + u) / (A : ℝ))]⟩

lemma periodic_saw (u : ℝ) {A : ℕ} (hA : 0 < A) : Function.Periodic (saw u A) (A : ℝ) := fun x => by
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  rw [saw_eq_fract u hA, saw_eq_fract u hA,
    show (x + (A : ℝ)) / (A : ℝ) = x / (A : ℝ) + 1 by field_simp,
    show (x + (A : ℝ) + u) / (A : ℝ) = (x + u) / (A : ℝ) + 1 by field_simp; ring,
    Int.fract_add_one, Int.fract_add_one]

lemma measurable_saw (u : ℝ) (A : ℕ) : Measurable (saw u A) := by
  have hfl : Measurable (fun y : ℝ => (⌊y⌋ : ℝ)) :=
    Monotone.measurable fun _ _ h => Int.cast_le.mpr (Int.floor_mono h)
  exact ((hfl.comp ((measurable_id.add measurable_const).div_const _)).sub
    (hfl.comp (measurable_id.div_const _))).sub measurable_const

lemma lfHerm (u : ℝ) {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (x : ℝ) :
    ∑ i ∈ range m, saw u (d * m) (x + (i : ℝ) * d) = saw u d x := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h1 : ∀ y : ℝ, ∑ i ∈ range m, (⌊(y + (i : ℝ) * d) / ((d * m : ℕ) : ℝ)⌋ : ℝ) =
      (⌊y / (d : ℝ)⌋ : ℝ) := fun y => by
    simp_rw [show ∀ i : ℕ, (y + (i : ℝ) * d) / ((d * m : ℕ) : ℝ) = y / ((d * m : ℕ) : ℝ) + (i : ℝ) / m from
      fun i => by push_cast; field_simp]
    have hfl := Int.sum_floor_add_div (y / ((d * m : ℕ) : ℝ)) m
    rw [show (m : ℝ) * (y / ((d * m : ℕ) : ℝ)) = y / (d : ℝ) by push_cast; field_simp] at hfl
    exact_mod_cast hfl
  unfold saw; simp_rw [sum_sub_distrib, show ∀ i : ℕ, x + (i : ℝ) * d + u = (x + u) + (i : ℝ) * d from
    fun _ => by ring, h1, sum_const, card_range, nsmul_eq_mul]
  push_cast; field_simp

lemma saw_mul_periodic_integral_shift (u : ℝ) {p q T : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpT : p ∣ T) (hqT : q ∣ T) (x : ℝ) (i : ℕ) :
    ∫ y in x..x + (T : ℝ), saw u p (y + (i : ℝ) * q) * saw u q y =
      ∫ y in x..x + (T : ℝ), saw u p y * saw u q y := by
  have hT_per : Function.Periodic (fun y => saw u p y * saw u q y) (T : ℝ) := fun y => by
    dsimp only
    obtain ⟨a, ha⟩ := hpT; obtain ⟨b, hb⟩ := hqT
    rw [show saw u p (y + T) = saw u p y by rw [show (T : ℝ) = a * p by exact_mod_cast (ha.trans (mul_comm p a))]; exact (periodic_saw u hp).nat_mul a y,
      show saw u q (y + T) = saw u q y by rw [show (T : ℝ) = b * q by exact_mod_cast (hb.trans (mul_comm q b))]; exact (periodic_saw u hq).nat_mul b y]
  calc ∫ y in x..x + (T : ℝ), saw u p (y + (i : ℝ) * q) * saw u q y
      = ∫ y in x..x + (T : ℝ), saw u p (y + (i : ℝ) * q) * saw u q (y + (i : ℝ) * q) :=
        intervalIntegral.integral_congr fun y _ => by rw [show saw u q (y + (i : ℝ) * q) = saw u q y by simpa [mul_comm] using (periodic_saw u hq).nat_mul i y]
    _ = ∫ y in (x + (i : ℝ) * q)..(x + (i : ℝ) * q + (T : ℝ)), saw u p y * saw u q y := by
        rw [intervalIntegral.integral_comp_add_right (fun y => saw u p y * saw u q y) ((i : ℝ) * q)]; congr 1; ring
    _ = ∫ y in x..x + (T : ℝ), saw u p y * saw u q y := hT_per.intervalIntegral_add_eq (x + (i : ℝ) * q) x

lemma lfMove (u : ℝ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hdiv : q ∣ p)
    {T : ℕ} (hpT : p ∣ T) (x : ℝ) :
    ∫ y in x..x + (T : ℝ), saw u p y * saw u q y =
      ((q : ℝ) / p) * ∫ y in x..x + (T : ℝ), (saw u q y) ^ 2 := by
  obtain ⟨m, hm⟩ := hdiv
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm; omega
  have hdvdT : q ∣ T := Nat.dvd_trans ⟨m, hm⟩ hpT
  have hsum : ∑ i ∈ range m, ∫ y in x..x + (T : ℝ), saw u p (y + (i : ℝ) * q) * saw u q y =
      (m : ℝ) * ∫ y in x..x + (T : ℝ), saw u p y * saw u q y := by
    rw [sum_congr rfl fun i _ => saw_mul_periodic_integral_shift u hp hq hpT hdvdT x i,
      sum_const, card_range, nsmul_eq_mul]
  rw [← intervalIntegral_finset_sum_aux (range m) (fun i y => saw u p (y + (i : ℝ) * q) * saw u q y) x (x + (T : ℝ))
    (fun i _ => intervalIntegrable_bdd
      (((measurable_saw u p).comp (measurable_id.add measurable_const)).mul (measurable_saw u q))
      (C := 1) (fun y => by
        simp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply, id_eq, Real.norm_eq_abs, abs_mul]
        exact mul_le_one₀ (abs_saw_le_one u hp _) (abs_nonneg _) (abs_saw_le_one u hq _)) _ _)] at hsum
  have hfn : (fun y => ∑ i ∈ range m, saw u p (y + (i : ℝ) * q) * saw u q y) =
      fun y => (saw u q y) ^ 2 := by ext y; rw [← sum_mul, hm, lfHerm u hq hm0 y, sq]
  rw [hfn] at hsum
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdiv_m : ∫ y in x..x + (T : ℝ), saw u p y * saw u q y =
      (m : ℝ)⁻¹ * ∫ y in x..x + (T : ℝ), (saw u q y) ^ 2 := by rw [hsum]; field_simp
  rw [hdiv_m, show (p : ℝ) = (q : ℝ) * (m : ℝ) by exact_mod_cast hm]; field_simp

lemma lfPair (u : ℝ) {p q T : ℕ} (hp : 0 < p) (hq : 0 < q) (hpT : p ∣ T) (hqT : q ∣ T)
    (x : ℝ) :
    ∫ y in x..x + (T : ℝ), saw u p y * saw u q y =
      ((p.gcd q : ℝ) / p) * ((p.gcd q : ℝ) / q) *
        ∫ y in x..x + (T : ℝ), (saw u (p.gcd q) y) ^ 2 := by
  let g := p.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hp
  obtain ⟨k1, hk1⟩ := Nat.gcd_dvd_left p q
  obtain ⟨k2, hk2⟩ := Nat.gcd_dvd_right p q
  have hcop : Nat.Coprime k1 k2 := by
    have hcop0 := Nat.coprime_div_gcd_div_gcd hg
    rwa [show p / g = k1 by rw [hk1, Nat.mul_div_cancel_left _ hg],
      show q / g = k2 by rw [hk2, Nat.mul_div_cancel_left _ hg]] at hcop0
  have hk1_pos : 0 < k1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk1; omega
  have hsum : ∑ i ∈ range k1, ∫ y in x..x + (T : ℝ), saw u p (y + (i : ℝ) * q) * saw u q y =
      (k1 : ℝ) * ∫ y in x..x + (T : ℝ), saw u p y * saw u q y := by
    rw [sum_congr rfl fun i _ => saw_mul_periodic_integral_shift u hp hq hpT hqT x i,
      sum_const, card_range, nsmul_eq_mul]
  rw [← intervalIntegral_finset_sum_aux (range k1) (fun i y => saw u p (y + (i : ℝ) * q) * saw u q y) x (x + (T : ℝ))
    (fun i _ => intervalIntegrable_bdd
      (((measurable_saw u p).comp (measurable_id.add measurable_const)).mul (measurable_saw u q))
      (C := 1) (fun y => by
        simp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply, id_eq, Real.norm_eq_abs, abs_mul]
        exact mul_le_one₀ (abs_saw_le_one u hp _) (abs_nonneg _) (abs_saw_le_one u hq _)) _ _)] at hsum
  have hsum_saw : ∀ y : ℝ, ∑ i ∈ range k1, saw u p (y + (i : ℝ) * q) = saw u g y := fun y => by
    have hper_g : ∀ i ∈ range k1, saw u p (y + (i : ℝ) * q) = saw u p (y + (((i * k2) % k1 : ℕ) : ℝ) * g) := fun i _ => by
      have hid : (i : ℝ) * q = ((i * k2 % k1 : ℕ) : ℝ) * g + ((i * k2 / k1 : ℕ) : ℝ) * p := by
        exact_mod_cast (show i * q = (i * k2 % k1) * g + (i * k2 / k1) * p by
          calc i * q = (i * k2) * g := by rw [hk2]; ring
            _ = (k1 * (i * k2 / k1) + i * k2 % k1) * g := by rw [Nat.div_add_mod]
            _ = (i * k2 % k1) * g + (i * k2 / k1) * p := by rw [hk1]; ring)
      rw [hid, show y + (((i * k2 % k1 : ℕ) : ℝ) * g + ((i * k2 / k1 : ℕ) : ℝ) * p) =
        (y + ((i * k2 % k1 : ℕ) : ℝ) * g) + ((i * k2 / k1 : ℕ) : ℝ) * p by ring]
      exact (periodic_saw u hp).nat_mul (i * k2 / k1) _
    rw [sum_congr rfl hper_g]
    have hbij : ∑ i ∈ range k1, saw u p (y + ((i * k2 % k1 : ℕ) : ℝ) * g) =
        ∑ j ∈ range k1, saw u p (y + (j : ℝ) * g) := by
      refine sum_bij (fun i _ => i * k2 % k1) (fun i _ => mem_range.mpr (Nat.mod_lt _ hk1_pos))
        (fun a ha b hb heq => by
          have hmod : a ≡ b [MOD k1] := Nat.ModEq.cancel_right_of_coprime hcop heq
          change a % k1 = b % k1 at hmod
          rwa [Nat.mod_eq_of_lt (mem_range.mp ha), Nat.mod_eq_of_lt (mem_range.mp hb)] at hmod)
        (fun j hj => by
          have hj' := mem_range.mp hj
          by_cases hk1_1 : k1 = 1
          · exact ⟨0, mem_range.mpr (by omega), by rw [hk1_1] at hj' ⊢; simp; omega⟩
          · obtain ⟨inv, hinv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop.symm (by omega : 1 < k1)
            refine ⟨(j * inv) % k1, mem_range.mpr (Nat.mod_lt _ hk1_pos), ?_⟩
            have h1 : (j * inv % k1) * k2 ≡ j * (inv * k2) [MOD k1] := by rw [Nat.ModEq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
            have h2 : j * (inv * k2) ≡ j * 1 [MOD k1] := Nat.ModEq.mul_left j (by rw [Nat.ModEq, mul_comm inv k2, hinv.2, Nat.mod_eq_of_lt (by omega : 1 < k1)])
            simpa [Nat.ModEq, Nat.mod_eq_of_lt hj'] using h1.trans h2)
        (fun _ _ => rfl)
    rw [hbij, hk1]; exact lfHerm u hg hk1_pos y
  have hfn : (fun y => ∑ i ∈ range k1, saw u p (y + (i : ℝ) * q) * saw u q y) =
      fun y => saw u g y * saw u q y := by ext y; rw [← sum_mul, hsum_saw y]
  rw [hfn] at hsum
  have hqg : ∫ y in x..x + (T : ℝ), saw u g y * saw u q y = ((g : ℝ) / q) * ∫ y in x..x + (T : ℝ), (saw u g y) ^ 2 := by
    rw [show (fun y => saw u g y * saw u q y) = (fun y => saw u q y * saw u g y) from by ext y; ring]
    exact lfMove u hq hg (Nat.gcd_dvd_right p q) hqT x
  rw [hqg] at hsum
  have hk1R : (k1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk1_pos.ne'
  have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hdiv_k1 : ∫ y in x..x + (T : ℝ), saw u p y * saw u q y =
      (k1 : ℝ)⁻¹ * (((g : ℝ) / q) * ∫ y in x..x + (T : ℝ), (saw u g y) ^ 2) := by
    rw [hsum]; field_simp
  rw [hdiv_k1, show (p : ℝ) = (g : ℝ) * (k1 : ℝ) by exact_mod_cast hk1]; field_simp; dsimp only [g]

lemma integral_fract_sub_sq (t : ℝ) :
    ∫ y in (0 : ℝ)..1, (Int.fract y - Int.fract (y + t)) ^ 2 = Int.fract t * (1 - Int.fract t) := by
  let s := Int.fract t
  have hs0 : 0 ≤ s := Int.fract_nonneg t
  have hs1 : s < 1 := Int.fract_lt_one t
  have hfrac : ∀ y : ℝ, Int.fract (y + t) = Int.fract (y + s) := fun y => by
    have hfl : Int.fract t = t - (⌊t⌋ : ℝ) := rfl
    rw [show y + t = (y + s) + (⌊t⌋ : ℤ) by dsimp [s]; rw [hfl]; ring, Int.fract_add_intCast]
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun y => (Int.fract y - Int.fract (y + t)) ^ 2) volume a b :=
    intervalIntegrable_bdd (by
      have hfl : Measurable (fun y : ℝ => Int.fract y) :=
        measurable_id.sub (Monotone.measurable fun _ _ h => Int.cast_le.mpr (Int.floor_mono h))
      exact (hfl.sub (hfl.comp (measurable_id.add measurable_const))).pow_const 2) (C := 1) fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [Int.fract_nonneg y, Int.fract_lt_one y, Int.fract_nonneg (y + t), Int.fract_lt_one (y + t)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 - s)) (hint (1 - s) 1)]
  have i1 : ∫ y in (0 : ℝ)..(1 - s), (Int.fract y - Int.fract (y + t)) ^ 2 = (1 - s) * s ^ 2 := by
    have hc : ∫ y in (0 : ℝ)..(1 - s), (Int.fract y - Int.fract (y + t)) ^ 2 = ∫ _ in (0 : ℝ)..(1 - s), s ^ 2 :=
      intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun y hy => by
        rw [hfrac, Int.fract_eq_self.mpr ⟨hy.1.le, by linarith [hy.2]⟩,
          Int.fract_eq_self.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩]; ring
    rw [hc, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have i2 : ∫ y in (1 - s)..1, (Int.fract y - Int.fract (y + t)) ^ 2 = s * (1 - s) ^ 2 := by
    have hc : ∫ y in (1 - s)..1, (Int.fract y - Int.fract (y + t)) ^ 2 = ∫ _ in (1 - s)..1, (1 - s) ^ 2 :=
      intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun y hy => by
        rw [hfrac, Int.fract_eq_self.mpr ⟨by linarith [hy.1], hy.2⟩,
          show Int.fract (y + s) = Int.fract ((y + s - 1) + (1 : ℤ)) by congr 1; ring, Int.fract_add_intCast,
          Int.fract_eq_self.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩]; ring
    rw [hc, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [i1, i2]; ring

lemma integral_saw_mul_lcm (H : ℝ) {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    ∫ x in (0 : ℝ)..((Nat.lcm A B : ℕ) : ℝ), saw H A x * saw H B x =
      ((Nat.lcm A B : ℕ) : ℝ) *
        ((Nat.gcd A B : ℝ) ^ 2 / ((A : ℝ) * B) * Int.fract (H / (Nat.gcd A B : ℝ)) *
          (1 - Int.fract (H / (Nat.gcd A B : ℝ)))) := by
  let g := Nat.gcd A B; let L := Nat.lcm A B
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B hA
  have hpair := lfPair H hA hB (Nat.dvd_lcm_left A B) (Nat.dvd_lcm_right A B) 0
  rw [zero_add] at hpair
  rw [hpair]
  obtain ⟨k, hk⟩ := (Nat.gcd_dvd_left A B).trans (Nat.dvd_lcm_left A B)
  have hL_eq : (L : ℝ) = 0 + (k : ℤ) • (g : ℝ) := by
    simp only [zero_add, zsmul_eq_mul, Int.cast_natCast]; exact_mod_cast hk.trans (mul_comm g k)
  have hper : Function.Periodic (fun y => (saw H g y) ^ 2) (g : ℝ) := fun y => by
    dsimp only; rw [periodic_saw H hg y]
  have hsq_int : ∫ y in (0 : ℝ)..(L : ℝ), (saw H g y) ^ 2 = (k : ℝ) * ∫ y in (0 : ℝ)..(g : ℝ), (saw H g y) ^ 2 := by
    rw [hL_eq, hper.intervalIntegral_add_zsmul_eq k 0 (intervalIntegrable_bdd ((measurable_saw H g).pow_const 2)
      (C := 1) fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        nlinarith [abs_saw_le_one H hg y, abs_nonneg (saw H g y)]),
      zero_add, zsmul_eq_mul, Int.cast_natCast]
  have hg_int : ∫ y in (0 : ℝ)..(g : ℝ), (saw H g y) ^ 2 =
      (g : ℝ) * (Int.fract (H / (g : ℝ)) * (1 - Int.fract (H / (g : ℝ)))) := by
    have hg0 : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
    have hcomp := intervalIntegral.integral_comp_mul_left (fun y => (saw H g y) ^ 2) hg0 (a := 0) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul, eq_comm, inv_mul_eq_iff_eq_mul₀ hg0] at hcomp
    have hsc : ∫ y in (0 : ℝ)..1, (saw H g ((g : ℝ) * y)) ^ 2 =
        Int.fract (H / (g : ℝ)) * (1 - Int.fract (H / (g : ℝ))) := by
      rw [show (fun y => (saw H g ((g : ℝ) * y)) ^ 2) = fun y => (Int.fract y - Int.fract (y + H / (g : ℝ))) ^ 2 from by
        ext y; rw [saw_eq_fract H hg, show (g : ℝ) * y / (g : ℝ) = y by field_simp,
          show ((g : ℝ) * y + H) / (g : ℝ) = y + H / (g : ℝ) by field_simp]]
      exact integral_fract_sub_sq (H / (g : ℝ))
    rw [hsc] at hcomp; exact hcomp
  rw [hsq_int, hg_int, show (L : ℝ) = (k : ℝ) * (g : ℝ) by exact_mod_cast hk.trans (mul_comm g k)]; ring

/-! ### Diagonal K(d, d, H) upper bound -/

def lfQ (d n : ℕ) : ℝ := if d ∣ n then ((d : ℝ) / n) ^ 2 else 0

lemma lfQ_nonneg (d n : ℕ) : 0 ≤ lfQ d n := by unfold lfQ; split <;> positivity

lemma lfQ_sum_le (A d : ℕ) (hd : 0 < d) : (∑ n ∈ Icc 1 A, lfQ d n) ≤ 2 := by
  let N := A / d + 1
  have hsub : (Icc 1 A).filter (fun n => d ∣ n) ⊆ (Ico 0 N).image (fun k => (k + 1) * d) := fun n hn => by
    obtain ⟨hn1, hdvd⟩ := mem_filter.mp hn; obtain ⟨hnA1, hnA2⟩ := mem_Icc.mp hn1
    have hq : 1 ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [one_mul]; exact Nat.le_of_dvd hnA1 hdvd)
    refine mem_image.mpr ⟨n / d - 1, mem_Ico.mpr ⟨Nat.zero_le _, by have := Nat.div_le_div_right (c := d) hnA2; omega⟩, ?_⟩
    have h1 : n / d - 1 + 1 = n / d := by omega
    rw [h1, mul_comm, Nat.mul_div_cancel' hdvd]
  unfold lfQ; rw [← sum_filter]
  have h1 : (∑ n ∈ (Icc 1 A).filter (fun n => d ∣ n), ((d : ℝ) / n) ^ 2) ≤
      ∑ k ∈ Ico 0 N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      ((sum_image_le_of_nonneg (fun _ _ => by positivity)).trans_eq (sum_congr rfl fun k _ => ?_))
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    push_cast; rw [show (d : ℝ) / (((k : ℝ) + 1) * (d : ℝ)) = 1 / ((k : ℝ) + 1) by field_simp, div_pow, one_pow]
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have h2 : ∑ k ∈ Ico 0 N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 =
      1 + ∑ k ∈ Ico 1 N, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [show Ico 0 N = insert 0 (Ico 1 N) from by ext k; simp [mem_Ico]; omega, sum_insert (by simp)]; norm_num
  have h3 := sum_inv_sq_Ico (le_refl 1) hN1
  simp only [Nat.cast_one, div_one] at h3
  linarith

lemma lfGcd_sq {r s : ℕ} (hr : 0 < r) : (r ^ 2).gcd (s ^ 2) = (r.gcd s) ^ 2 := by
  have hc := (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left s hr)).pow 2 2
  calc (r ^ 2).gcd (s ^ 2) = ((r.gcd s * (r / r.gcd s)) ^ 2).gcd ((r.gcd s * (s / r.gcd s)) ^ 2) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    _ = (r.gcd s) ^ 2 := by rw [mul_pow, mul_pow, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]

lemma K_diag_bound (d : ℕ) (hd : 1 ≤ d) {H : ℝ} (hH : 1 ≤ H) (R₀ : ℕ) :
    ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀,
      |(ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) *
        ((Nat.gcd (d * r ^ 2) (d * s ^ 2) : ℝ) ^ 2 / (((d * r ^ 2 : ℕ) : ℝ) * (d * s ^ 2 : ℕ)) *
          Int.fract (H / (Nat.gcd (d * r ^ 2) (d * s ^ 2) : ℝ)) *
          (1 - Int.fract (H / (Nat.gcd (d * r ^ 2) (d * s ^ 2) : ℝ))))| ≤
      20 * Real.sqrt H := by
  have hbound : ∀ r ∈ Icc 1 R₀, ∀ s ∈ Icc 1 R₀,
      |(ArithmeticFunction.moebius r : ℝ) * (ArithmeticFunction.moebius s : ℝ) *
        ((Nat.gcd (d * r ^ 2) (d * s ^ 2) : ℝ) ^ 2 / (((d * r ^ 2 : ℕ) : ℝ) * (d * s ^ 2 : ℕ)) *
          Int.fract (H / (Nat.gcd (d * r ^ 2) (d * s ^ 2) : ℝ)) *
          (1 - Int.fract (H / (Nat.gcd (d * r ^ 2) (d * s ^ 2) : ℝ))))| ≤
      min 1 (H / ((d : ℝ) * (r.gcd s : ℝ) ^ 2)) * lfQ (r.gcd s) r * lfQ (r.gcd s) s := fun r hr s hs => by
    have hr1 : 0 < r := (mem_Icc.mp hr).1
    have hs1 : 0 < s := (mem_Icc.mp hs).1
    have hm1 : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
    have hm2 : |(ArithmeticFunction.moebius s : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s)
    have hg : Nat.gcd (d * r ^ 2) (d * s ^ 2) = d * (r.gcd s) ^ 2 := by rw [Nat.gcd_mul_left, lfGcd_sq hr1]
    have hg0 : 0 < r.gcd s := Nat.gcd_pos_of_pos_left s hr1
    set g := (Nat.gcd (d * r ^ 2) (d * s ^ 2) : ℝ)
    have hgR : g = (d : ℝ) * (r.gcd s : ℝ) ^ 2 := by simp only [g, hg]; push_cast; ring
    have hg_pos : 0 < g := by rw [hgR]; positivity
    set t := Int.fract (H / g)
    have ht0 : 0 ≤ t := Int.fract_nonneg (H / g)
    have ht1 : t < 1 := Int.fract_lt_one (H / g)
    have ht_le_Hg : t ≤ H / g := by
      have hfl0 : (0 : ℝ) ≤ (⌊H / g⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (div_nonneg (by positivity) hg_pos.le)
      have hfl : Int.fract (H / g) = H / g - (⌊H / g⌋ : ℝ) := rfl
      dsimp [t]; rw [hfl]; linarith
    have ht_le : t * (1 - t) ≤ min 1 (H / g) := le_min (by nlinarith) (by nlinarith)
    have hq : g ^ 2 / (((d * r ^ 2 : ℕ) : ℝ) * (d * s ^ 2 : ℕ)) = lfQ (r.gcd s) r * lfQ (r.gcd s) s := by
      unfold lfQ; simp only [Nat.gcd_dvd_left, Nat.gcd_dvd_right, ↓reduceIte, hgR]; push_cast
      have hd0 : (d : ℝ) ≠ 0 := by positivity
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      have hs0 : (s : ℝ) ≠ 0 := by positivity
      field_simp
    have hnonneg : 0 ≤ g ^ 2 / (((d * r ^ 2 : ℕ) : ℝ) * (d * s ^ 2 : ℕ)) * t * (1 - t) := by
      have h1m : 0 ≤ 1 - t := by linarith
      positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hnonneg]
    have hmul : |(ArithmeticFunction.moebius r : ℝ)| * |(ArithmeticFunction.moebius s : ℝ)| ≤ 1 := by
      nlinarith [abs_nonneg (ArithmeticFunction.moebius s : ℝ)]
    calc _ ≤ 1 * (g ^ 2 / (((d * r ^ 2 : ℕ) : ℝ) * (d * s ^ 2 : ℕ)) * t * (1 - t)) :=
          mul_le_mul_of_nonneg_right hmul hnonneg
      _ = (t * (1 - t)) * (lfQ (r.gcd s) r * lfQ (r.gcd s) s) := by rw [one_mul, ← hq]; ring
      _ ≤ min 1 (H / ((d : ℝ) * (r.gcd s : ℝ) ^ 2)) * lfQ (r.gcd s) r * lfQ (r.gcd s) s := by
          rw [← hgR]
          calc (t * (1 - t)) * (lfQ (r.gcd s) r * lfQ (r.gcd s) s)
              ≤ min 1 (H / g) * (lfQ (r.gcd s) r * lfQ (r.gcd s) s) :=
                mul_le_mul_of_nonneg_right ht_le (mul_nonneg (lfQ_nonneg _ _) (lfQ_nonneg _ _))
            _ = _ := by ring
  have hdom : ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀,
      min 1 (H / ((d : ℝ) * (r.gcd s : ℝ) ^ 2)) * lfQ (r.gcd s) r * lfQ (r.gcd s) s ≤
      ∑ g' ∈ Icc (1 : ℕ) R₀, min 1 (H / ((d : ℝ) * (g' : ℝ) ^ 2)) * (∑ r ∈ Icc 1 R₀, lfQ g' r) * (∑ s ∈ Icc 1 R₀, lfQ g' s) := by
    simp_rw [mul_sum, sum_mul]; rw [sum_comm (s := Icc 1 R₀) (t := Icc 1 R₀)]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun s _ => ?_; conv_rhs => rw [sum_comm]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨hr1, hr2⟩ := mem_Icc.mp hr
    exact single_le_sum (s := Icc (1 : ℕ) R₀)
      (f := fun g' : ℕ => min 1 (H / ((d : ℝ) * (g' : ℝ) ^ 2)) * lfQ g' r * lfQ g' s)
      (fun g' _ => mul_nonneg (mul_nonneg (by positivity) (lfQ_nonneg _ _)) (lfQ_nonneg _ _))
      (mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left s hr1, (Nat.le_of_dvd hr1 (Nat.gcd_dvd_left r s)).trans hr2⟩)
  have h4 : ∑ g ∈ Icc 1 R₀, min 1 (H / ((d : ℝ) * (g : ℝ) ^ 2)) * (∑ r ∈ Icc 1 R₀, lfQ g r) * (∑ s ∈ Icc 1 R₀, lfQ g s) ≤
      ∑ g ∈ Icc 1 R₀, 4 * min 1 (H / (g : ℝ) ^ 2) := by
    refine sum_le_sum fun g hg => ?_
    have hg1 : 0 < g := (mem_Icc.mp hg).1
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hmin_le : min 1 (H / ((d : ℝ) * (g : ℝ) ^ 2)) ≤ min 1 (H / (g : ℝ) ^ 2) :=
      min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg (g : ℝ)]))
    calc _ ≤ min 1 (H / (g : ℝ) ^ 2) * 2 * 2 := mul_le_mul (mul_le_mul hmin_le (lfQ_sum_le R₀ g hg1)
          (sum_nonneg fun _ _ => lfQ_nonneg _ _) (by positivity)) (lfQ_sum_le R₀ g hg1)
          (sum_nonneg fun _ _ => lfQ_nonneg _ _) (by positivity)
      _ = 4 * min 1 (H / (g : ℝ) ^ 2) := by ring
  let M := ⌊Real.sqrt H⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using Real.one_le_sqrt.mpr hH)
  have hsplit : Icc 1 R₀ ⊆ Icc 1 M ∪ (Icc 1 R₀).filter (fun g => M < g) := fun g hg => by
    by_cases hgm : g ≤ M
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hg).1, hgm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hg, by omega⟩)
  have h5 := (sum_le_sum_of_subset_of_nonneg hsplit fun _ _ _ => by positivity).trans
    (sum_union_le_add_aux (Icc 1 M) ((Icc 1 R₀).filter (fun g => M < g)) (fun g => 4 * min 1 (H / (g : ℝ) ^ 2))
      (fun _ _ => mul_nonneg (by norm_num) (le_min zero_le_one (div_nonneg (by positivity) (sq_nonneg _)))))
  have hA : ∑ g ∈ Icc 1 M, 4 * min 1 (H / (g : ℝ) ^ 2) ≤ 4 * Real.sqrt H :=
    calc ∑ g ∈ Icc 1 M, 4 * min 1 (H / (g : ℝ) ^ 2)
        ≤ ∑ _ ∈ Icc 1 M, (4 : ℝ) := sum_le_sum fun _ _ => mul_le_of_le_one_right (by norm_num) (min_le_left _ _)
      _ = (M : ℝ) * 4 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.sqrt H * 4 := mul_le_mul_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg H)) (by norm_num)
      _ = 4 * Real.sqrt H := by ring
  have hB : ∑ g ∈ (Icc 1 R₀).filter (fun g => M < g), 4 * min 1 (H / (g : ℝ) ^ 2) ≤ 16 * Real.sqrt H := by
    let FZ := ((Icc 1 R₀).image Int.ofNat)
    have h1 : ∑ g ∈ (Icc 1 R₀).filter (fun g => M < g), 4 * min 1 (H / (g : ℝ) ^ 2) ≤
        4 * H * ∑ k ∈ FZ.filter (fun k => M < k.natAbs), (1 : ℝ) / (k : ℝ) ^ 2 := by
      rw [mul_sum]
      calc ∑ g ∈ (Icc 1 R₀).filter (fun g => M < g), 4 * min 1 (H / (g : ℝ) ^ 2)
          ≤ ∑ g ∈ (Icc 1 R₀).filter (fun g => M < g), 4 * H * ((1 : ℝ) / (g : ℝ) ^ 2) :=
            sum_le_sum fun g _ => (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq (by ring)
        _ = ∑ k ∈ FZ.filter (fun k => M < k.natAbs), 4 * H * ((1 : ℝ) / (k : ℝ) ^ 2) :=
            sum_bij (fun (g : ℕ) _ => Int.ofNat g)
              (fun g hg => mem_filter.mpr ⟨mem_image.mpr ⟨g, (mem_filter.mp hg).1, rfl⟩, by simpa using (mem_filter.mp hg).2⟩)
              (fun _ _ _ _ h => Int.ofNat.inj h)
              (fun k hk => by
                obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
                obtain ⟨g, hg, rfl⟩ := mem_image.mp hk1
                exact ⟨g, mem_filter.mpr ⟨hg, by simpa using hk2⟩, rfl⟩)
              (fun g _ => by simp)
    have htail := sum_inv_sq_tail FZ hM1
    have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hM_ge : Real.sqrt H / 2 ≤ (M : ℝ) := by linarith [Nat.lt_floor_add_one (Real.sqrt H)]
    have hMH : H / (M : ℝ) ≤ 2 * Real.sqrt H := by
      rw [div_le_iff₀ (by positivity)]
      calc H = Real.sqrt H * Real.sqrt H := (Real.mul_self_sqrt (by linarith)).symm
        _ = 2 * Real.sqrt H * (Real.sqrt H / 2) := by ring
        _ ≤ 2 * Real.sqrt H * (M : ℝ) := mul_le_mul_of_nonneg_left hM_ge (by positivity)
    calc ∑ g ∈ (Icc 1 R₀).filter (fun g => M < g), 4 * min 1 (H / (g : ℝ) ^ 2)
        ≤ 4 * H * ∑ k ∈ FZ.filter (fun k => M < k.natAbs), (1 : ℝ) / (k : ℝ) ^ 2 := h1
      _ ≤ 4 * H * (2 / (M : ℝ)) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = 8 * (H / (M : ℝ)) := by ring
      _ ≤ 16 * Real.sqrt H := by linarith
  exact (sum_le_sum fun r hr => sum_le_sum fun s hs => hbound r hr s hs).trans (hdom.trans (h4.trans (by linarith)))
  -- note: K_diag_bound gives 20 * √H instead of 12 * √H; update return type if needed!

/-! ### Fourier approximation of `saw` -/

def freqSet (M : ℕ) : Finset ℤ := (Icc (-(M : ℤ)) M).filter (· ≠ 0)

def eExp (α x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (x : ℂ))

lemma norm_eExp (α x : ℝ) : ‖eExp α x‖ = 1 := by
  unfold eExp; rw [show 2 * Real.pi * Complex.I * (α : ℂ) * (x : ℂ) = (((2 * Real.pi * α * x : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma measurable_eExp (α : ℝ) : Measurable (eExp α) :=
  Continuous.measurable (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

def cCoeff (u : ℝ) (A : ℕ) (m : ℤ) : ℂ :=
  if m = 0 then 0 else Complex.I / (2 * Real.pi * (m : ℂ)) * (1 - eExp (m : ℝ) (u / (A : ℝ)))

lemma norm_cCoeff_le (u : ℝ) (A : ℕ) {m : ℤ} (hm : m ≠ 0) :
    ‖cCoeff u A m‖ ≤ 1 / (Real.pi * (m.natAbs : ℝ)) := by
  unfold cCoeff; rw [if_neg hm, norm_mul, norm_div, Complex.norm_I]
  have hmR : (m.natAbs : ℝ) = |(m : ℝ)| := by simp [Int.cast_abs]
  have h2 : ‖(2 : ℂ) * (Real.pi : ℂ) * (m : ℂ)‖ = 2 * Real.pi * (m.natAbs : ℝ) := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_intCast, ← hmR]
  have h3 : ‖1 - eExp (m : ℝ) (u / (A : ℝ))‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one, norm_eExp]; norm_num)
  rw [h2]; have hmpos : (0 : ℝ) < m.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hm)
  exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by field_simp)

def polySaw (M : ℕ) (u : ℝ) (A : ℕ) (x : ℝ) : ℂ :=
  ∑ m ∈ freqSet M, cCoeff u A m * eExp (m : ℝ) (x / (A : ℝ))

lemma norm_polySaw_le (M : ℕ) (u : ℝ) (A : ℕ) (x : ℝ) :
    ‖polySaw M u A x‖ ≤ ∑ m ∈ freqSet M, ‖cCoeff u A m‖ :=
  (norm_sum_le _ _).trans (sum_le_sum fun m _ => by rw [norm_mul, norm_eExp, mul_one])

lemma measurable_polySaw (M : ℕ) (u : ℝ) (A : ℕ) : Measurable (polySaw M u A) :=
  Finset.measurable_sum _ fun m _ => Measurable.const_mul ((measurable_eExp (m : ℝ)).comp (measurable_id.div_const _)) _

lemma fourier_coe_one (m : ℤ) (y : ℝ) :
    fourier (T := (1 : ℝ)) m (y : AddCircle (1 : ℝ)) = eExp (m : ℝ) y := by
  rw [fourier_coe_apply]; simp only [Complex.ofReal_one, div_one]; rfl

lemma fourierCoeffOn_unit_fourier (m k : ℤ) :
    fourierCoeffOn (zero_lt_one' ℝ) (fun y : ℝ => fourier (T := (1 : ℝ)) m (y : AddCircle (1 : ℝ))) k =
      Pi.single (M := fun _ : ℤ => ℂ) m (1 : ℂ) k := by
  rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
  have hfun : (fun y : ℝ => fourier (T := (1 : ℝ)) (-k) (y : AddCircle (1 : ℝ)) •
      fourier (T := (1 : ℝ)) m (y : AddCircle (1 : ℝ))) =
      fun y => eExp ((m - k : ℤ) : ℝ) y := by
    ext y
    rw [smul_eq_mul, fourier_coe_one, fourier_coe_one]
    unfold eExp
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hfun]
  by_cases hmk : m = k
  · subst hmk; simp [eExp]
  · simp only [Pi.single_apply, if_neg (Ne.symm hmk)]
    let d0 : ℤ := m - k
    have hd0 : (d0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmk)
    have hint : ∫ y in (0 : ℝ)..1, eExp (d0 : ℝ) y =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d0 : ℂ) * (1 : ℂ)) / (2 * Real.pi * Complex.I * (d0 : ℂ)) -
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d0 : ℂ) * (0 : ℂ)) / (2 * Real.pi * Complex.I * (d0 : ℂ)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d0 : ℂ) * (t : ℂ)) / (2 * Real.pi * Complex.I * (d0 : ℂ)))
        (f' := eExp (d0 : ℝ)) (fun y _ => ?_)
        (intervalIntegrable_bdd (measurable_eExp (d0 : ℝ)) (C := 1) (fun x => by rw [norm_eExp]) 0 1)
      have hd1 : HasDerivAt (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (d0 : ℂ) * (t : ℂ)) (2 * Real.pi * Complex.I * (d0 : ℂ)) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul _
      have hnz : (2 * (Real.pi : ℂ) * Complex.I * (d0 : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero) hd0
      simpa [eExp, mul_div_cancel_right₀ _ hnz] using ((Complex.hasDerivAt_exp _).comp y hd1).div_const (2 * Real.pi * Complex.I * (d0 : ℂ))
    change ∫ y in (0 : ℝ)..1, eExp (d0 : ℝ) y = 0
    rw [hint]
    have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d0 : ℂ) * (1 : ℂ)) = 1 := by
      rw [mul_one, show 2 * (Real.pi : ℂ) * Complex.I * (d0 : ℂ) = (d0 : ℂ) * (2 * Real.pi * Complex.I) from by ring]
      exact Complex.exp_int_mul_two_pi_mul_I d0
    rw [hexp1, mul_zero, Complex.exp_zero, sub_self]

lemma fourierCoeffOn_fract_sub_half (k : ℤ) :
    fourierCoeffOn (zero_lt_one' ℝ) (fun y : ℝ => ((Int.fract y - 1 / 2 : ℝ) : ℂ)) k =
      if k = 0 then 0 else Complex.I / (2 * Real.pi * (k : ℂ)) := by
  have hae : (fun y : ℝ => ((Int.fract y - 1 / 2 : ℝ) : ℂ)) =ᵐ[volume.restrict (Set.Ioc 0 1)]
      (fun y : ℝ => ((y - 1 / 2 : ℝ) : ℂ)) := by
    have hneq : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.Ioc 0 1)) := by
      rw [mem_ae_iff, compl_compl, Measure.restrict_apply (measurableSet_singleton (1 : ℝ))]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hneq] with y hy hy1
    rw [Int.fract_eq_self.mpr ⟨hy.1.le, lt_of_le_of_ne hy.2 hy1⟩]
  rw [fourierCoeffOn_congr_ae (zero_lt_one' ℝ) hae]
  by_cases hk : k = 0
  · rw [if_pos hk, hk, fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul, neg_zero, fourier_zero, smul_eq_mul, one_mul]
    rw [intervalIntegral.integral_ofReal]
    have hsub : ∫ x in (0 : ℝ)..1, (x - 1 / 2 : ℝ) = (∫ x in (0 : ℝ)..1, x) - ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) :=
      intervalIntegral.integral_sub (continuous_id.intervalIntegrable 0 1) intervalIntegrable_const
    rw [hsub, integral_id, intervalIntegral.integral_const]; norm_num
  · rw [if_neg hk]
    have hderiv := fourierCoeffOn_of_hasDerivAt (zero_lt_one' ℝ) hk
      (fun y _ => ((hasDerivAt_id y).sub_const (1 / 2 : ℝ)).ofReal_comp) intervalIntegrable_const
    have h1 : fourierCoeffOn (zero_lt_one' ℝ) (fun _ : ℝ => (1 : ℂ)) k = 0 := by
      rw [show (fun _ : ℝ => (1 : ℂ)) = fun y : ℝ => fourier (T := (1 : ℝ)) 0 (y : AddCircle (1 : ℝ)) from by
          ext y; simp,
        fourierCoeffOn_unit_fourier 0 k, Pi.single_apply, if_neg hk]
    rw [show (fun x : ℝ => ((1 : ℝ) : ℂ)) = (fun _ : ℝ => (1 : ℂ)) from rfl, h1] at hderiv
    simp only [sub_zero, mul_zero, id_eq, fourier_coe_apply, Complex.ofReal_zero, zero_div,
      Complex.exp_zero, one_mul] at hderiv
    rw [show ((1 - 1 / 2 : ℝ) : ℂ) - ((0 - 1 / 2 : ℝ) : ℂ) = 1 from by norm_num] at hderiv
    rw [hderiv]; have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    field_simp; rw [Complex.I_sq]

lemma fourierCoeffOn_fract_shift_sub_half (t : ℝ) (k : ℤ) :
    fourierCoeffOn (zero_lt_one' ℝ) (fun y : ℝ => ((Int.fract (y + t) - 1 / 2 : ℝ) : ℂ)) k =
      eExp (k : ℝ) t * fourierCoeffOn (zero_lt_one' ℝ) (fun y : ℝ => ((Int.fract y - 1 / 2 : ℝ) : ℂ)) k := by
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul, one_smul]
  have h1 : (fun y : ℝ => fourier (T := (1 : ℝ)) (-k) (y : AddCircle (1 : ℝ)) • ((Int.fract (y + t) - 1 / 2 : ℝ) : ℂ)) =
      fun y => eExp (k : ℝ) t * (fourier (T := (1 : ℝ)) (-k) ((y + t : ℝ) : AddCircle (1 : ℝ)) •
        ((Int.fract (y + t) - 1 / 2 : ℝ) : ℂ)) := by
    ext y; simp only [smul_eq_mul, fourier_coe_one, Int.cast_neg, eExp]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right
    (fun u : ℝ => fourier (T := (1 : ℝ)) (-k) (u : AddCircle (1 : ℝ)) • ((Int.fract u - 1 / 2 : ℝ) : ℂ)) t]
  have hper : Function.Periodic (fun u : ℝ => fourier (T := (1 : ℝ)) (-k) (u : AddCircle (1 : ℝ)) •
      ((Int.fract u - 1 / 2 : ℝ) : ℂ)) 1 := fun u => by
    dsimp only
    rw [show ((u + 1 : ℝ) : AddCircle (1 : ℝ)) = (u : AddCircle (1 : ℝ)) from by simp,
      Int.fract_add_one]
  rw [zero_add, add_comm 1 t, hper.intervalIntegral_add_eq t 0, zero_add]

lemma fourierCoeffOn_saw (u : ℝ) {A : ℕ} (hA : 0 < A) (k : ℤ) :
    fourierCoeffOn (zero_lt_one' ℝ) (fun y : ℝ => (saw u A ((A : ℝ) * y) : ℂ)) k = cCoeff u A k := by
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hfun : (fun y : ℝ => (saw u A ((A : ℝ) * y) : ℂ)) =
      (fun y => ((Int.fract y - 1 / 2 : ℝ) : ℂ)) - (fun y => ((Int.fract (y + u / (A : ℝ)) - 1 / 2 : ℝ) : ℂ)) := by
    ext y; rw [saw_eq_fract u hA, show (A : ℝ) * y / (A : ℝ) = y by field_simp,
      show ((A : ℝ) * y + u) / (A : ℝ) = y + u / (A : ℝ) by field_simp]; simp only [Pi.sub_apply]; push_cast; ring
  have hint (t : ℝ) : IntervalIntegrable (fun y : ℝ => fourier (T := (1 : ℝ)) (-k) (y : AddCircle (1 : ℝ)) •
      ((Int.fract (y + t) - 1 / 2 : ℝ) : ℂ)) volume 0 1 :=
    intervalIntegrable_bdd ((Continuous.measurable ((map_continuous (fourier (T := (1 : ℝ)) (-k))).comp
      (AddCircle.continuous_mk' 1))).smul (Complex.continuous_ofReal.measurable.comp
        (((measurable_id.add measurable_const).sub ((Monotone.measurable fun _ _ h => Int.cast_le.mpr (Int.floor_mono h)).comp
          (measurable_id.add measurable_const))).sub measurable_const))) (C := 1) (fun y => by
      change ‖fourier (T := (1 : ℝ)) (-k) (y : AddCircle (1 : ℝ)) • (((y + t - (⌊y + t⌋ : ℝ) - 1 / 2 : ℝ) : ℂ))‖ ≤ 1
      rw [norm_smul, fourier_coe_one, norm_eExp, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hfl : ∀ z : ℝ, z - (⌊z⌋ : ℝ) - 1 / 2 = Int.fract z - 1 / 2 := fun _ => rfl
      rw [hfl (y + t)]
      exact abs_le.mpr ⟨by linarith [Int.fract_nonneg (y + t)], by linarith [Int.fract_lt_one (y + t)]⟩) 0 1
  rw [hfun, fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul]
  simp_rw [Pi.sub_apply, smul_sub]
  rw [intervalIntegral.integral_sub (by simpa only [add_zero] using hint 0) (hint (u / (A : ℝ)))]
  have e0 := fourierCoeffOn_fract_sub_half k
  have e1 := fourierCoeffOn_fract_shift_sub_half (u / (A : ℝ)) k
  rw [e0] at e1
  rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul] at e0 e1
  rw [e1, e0]; by_cases hk : k = 0 <;> simp [hk, cCoeff]; ring

lemma fourierCoeffOn_polySaw (M : ℕ) (u : ℝ) {A : ℕ} (hA : 0 < A) (k : ℤ) :
    fourierCoeffOn (zero_lt_one' ℝ) (fun y : ℝ => polySaw M u A ((A : ℝ) * y)) k =
      if k ≠ 0 ∧ k.natAbs ≤ M then cCoeff u A k else 0 := by
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hpoly_fun : (fun y : ℝ => polySaw M u A ((A : ℝ) * y)) = fun y : ℝ => ∑ m ∈ freqSet M, cCoeff u A m *
      fourier (T := (1 : ℝ)) m (y : AddCircle (1 : ℝ)) := by
    ext y; unfold polySaw; refine sum_congr rfl fun m _ => by rw [fourier_coe_one, show (A : ℝ) * y / (A : ℝ) = y by field_simp]
  have hpoly_eq : (fun y : ℝ => fourier (T := (1 : ℝ)) (-k) (y : AddCircle (1 : ℝ)) •
      ∑ m ∈ freqSet M, cCoeff u A m * fourier (T := (1 : ℝ)) m (y : AddCircle (1 : ℝ))) =
      fun y : ℝ => ∑ m ∈ freqSet M, cCoeff u A m * (fourier (T := (1 : ℝ)) (-k) (y : AddCircle (1 : ℝ)) •
        fourier (T := (1 : ℝ)) m (y : AddCircle (1 : ℝ))) := by
    ext y; simp only [smul_eq_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have hi_poly_term : ∀ m ∈ freqSet M, IntervalIntegrable
      (fun y : ℝ => cCoeff u A m * (fourier (T := (1 : ℝ)) (-k) (y : AddCircle (1 : ℝ)) •
        fourier (T := (1 : ℝ)) m (y : AddCircle (1 : ℝ)))) volume 0 1 := fun m _ =>
    Continuous.intervalIntegrable (continuous_const.mul
      (((map_continuous (fourier (T := (1 : ℝ)) (-k))).comp (AddCircle.continuous_mk' (1 : ℝ))).smul
        ((map_continuous (fourier (T := (1 : ℝ)) m)).comp (AddCircle.continuous_mk' (1 : ℝ))))) 0 1
  rw [hpoly_fun, fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul, hpoly_eq,
    intervalIntegral_finset_sum_aux (freqSet M) _ 0 1 hi_poly_term]
  have hterm : ∀ m ∈ freqSet M, ∫ y in (0 : ℝ)..1, cCoeff u A m * (fourier (T := (1 : ℝ)) (-k) (y : AddCircle (1 : ℝ)) •
      fourier (T := (1 : ℝ)) m (y : AddCircle (1 : ℝ))) = cCoeff u A m * (Pi.single m (1 : ℂ) : ℤ → ℂ) k := fun m _ => by
    rw [intervalIntegral.integral_const_mul]
    have h1 := fourierCoeffOn_unit_fourier m k
    rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul] at h1; rw [h1]
  rw [sum_congr rfl hterm]
  by_cases hk : k ≠ 0 ∧ k.natAbs ≤ M
  · have hk_mem : k ∈ freqSet M := by
      unfold freqSet
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := hk.2; omega, by have := hk.2; omega⟩, hk.1⟩
    rw [if_pos hk, sum_eq_single k (fun m _ hmk => by simp [hmk.symm]) (fun habs => absurd hk_mem habs)]
    simp
  · rw [if_neg hk]; refine sum_eq_zero fun m hm => ?_
    have hmk : m ≠ k := fun heq => by subst heq; obtain ⟨hm1, hm2⟩ := mem_filter.mp hm; rw [mem_Icc] at hm1; exact hk ⟨hm2, by omega⟩
    simp [hmk.symm]

lemma periodic_polySaw (M : ℕ) (u : ℝ) {A : ℕ} (hA : 0 < A) : Function.Periodic (polySaw M u A) (A : ℝ) := fun x => by
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  unfold polySaw; refine sum_congr rfl fun m _ => ?_; congr 1; unfold eExp
  rw [show (x + (A : ℝ)) / (A : ℝ) = x / (A : ℝ) + 1 by field_simp]
  push_cast
  have hexp_eq : 2 * Real.pi * Complex.I * (m : ℂ) * ((x : ℂ) / (A : ℂ) + 1) =
    2 * Real.pi * Complex.I * (m : ℂ) * ((x : ℂ) / (A : ℂ)) + (m : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma L2_period_scale {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    {A : ℕ} (hA : 0 < A) (hper : Function.Periodic f (A : ℝ)) (k : ℕ) :
    ∫ x in (0 : ℝ)..((k * A : ℕ) : ℝ), f x = (k : ℝ) * (A : ℝ) * ∫ y in (0 : ℝ)..1, f ((A : ℝ) * y) := by
  have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have h1 : ∫ x in (0 : ℝ)..((k * A : ℕ) : ℝ), f x = (k : ℝ) * ∫ x in (0 : ℝ)..(A : ℝ), f x := by
    rw [show ((k * A : ℕ) : ℝ) = 0 + (k : ℤ) • (A : ℝ) by simp [zsmul_eq_mul],
      hper.intervalIntegral_add_zsmul_eq k 0 (intervalIntegrable_bdd hm (fun x => by simpa using hb x)),
      zero_add, zsmul_eq_mul, Int.cast_natCast]
  have hcomp := intervalIntegral.integral_comp_mul_left f hApos.ne' (a := 0) (b := 1)
  rw [mul_zero, mul_one, smul_eq_mul, eq_comm, inv_mul_eq_iff_eq_mul₀ hApos.ne'] at hcomp
  rw [h1, hcomp]; ring

lemma integral_sq_saw_sub_polySaw_unit (M : ℕ) (hM : 1 ≤ M) (u : ℝ) {A : ℕ} (hA : 0 < A) :
    ∫ y in (0 : ℝ)..1, ‖(saw u A ((A : ℝ) * y) : ℂ) - polySaw M u A ((A : ℝ) * y)‖ ^ 2 ≤
      2 / (Real.pi ^ 2 * (M : ℝ)) := by
  let g : ℝ → ℂ := fun y => (saw u A ((A : ℝ) * y) : ℂ) - polySaw M u A ((A : ℝ) * y)
  let C1 : ℝ := 1 + ∑ m ∈ freqSet M, ‖cCoeff u A m‖
  have hg_meas : Measurable g :=
    (Complex.continuous_ofReal.measurable.comp ((measurable_saw u A).comp (measurable_const.mul measurable_id))).sub
      ((measurable_polySaw M u A).comp (measurable_const.mul measurable_id))
  have hgL2 : MemLp g 2 (volume.restrict (Set.Ioc 0 1)) := MemLp.of_bound hg_meas.aestronglyMeasurable C1
    (ae_restrict_of_forall_mem measurableSet_Ioc fun y _ => (norm_sub_le _ _).trans (add_le_add
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_saw_le_one u hA _) (norm_polySaw_le M u A _)))
  have hparse := hasSum_sq_fourierCoeffOn (zero_lt_one' ℝ) hgL2
  rw [sub_zero, inv_one, one_smul] at hparse
  have hfc : ∀ k : ℤ, fourierCoeffOn (zero_lt_one' ℝ) g k = if M < k.natAbs then cCoeff u A k else 0 := fun k => by
    have hfm : Measurable (fun y : ℝ => fourier (T := (1 : ℝ)) (-k) (y : AddCircle (1 : ℝ))) :=
      Continuous.measurable ((map_continuous _).comp (AddCircle.continuous_mk' (1 : ℝ)))
    have hi1 : IntervalIntegrable (fun y : ℝ => fourier (T := (1 : ℝ)) (-k) (y : AddCircle (1 : ℝ)) •
        (saw u A ((A : ℝ) * y) : ℂ)) volume 0 1 :=
      intervalIntegrable_bdd (hfm.smul
        (Complex.continuous_ofReal.measurable.comp ((measurable_saw u A).comp (measurable_const.mul measurable_id)))) (C := 1)
        (fun y => by
          change ‖fourier (T := (1 : ℝ)) (-k) (y : AddCircle (1 : ℝ)) • (saw u A ((A : ℝ) * y) : ℂ)‖ ≤ 1
          rw [norm_smul, fourier_coe_one, norm_eExp, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact abs_saw_le_one u hA _) 0 1
    have hi2 : IntervalIntegrable (fun y : ℝ => fourier (T := (1 : ℝ)) (-k) (y : AddCircle (1 : ℝ)) •
        polySaw M u A ((A : ℝ) * y)) volume 0 1 :=
      intervalIntegrable_bdd (hfm.smul
        ((measurable_polySaw M u A).comp (measurable_const.mul measurable_id))) (C := ∑ m ∈ freqSet M, ‖cCoeff u A m‖)
        (fun y => by
          change ‖fourier (T := (1 : ℝ)) (-k) (y : AddCircle (1 : ℝ)) • polySaw M u A ((A : ℝ) * y)‖ ≤ ∑ m ∈ freqSet M, ‖cCoeff u A m‖
          rw [norm_smul, fourier_coe_one, norm_eExp, one_mul]
          exact norm_polySaw_le M u A _) 0 1
    rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul,
      show (fun y : ℝ => fourier (T := (1 : ℝ)) (-k) (y : AddCircle (1 : ℝ)) • g y) =
        fun y : ℝ => fourier (T := (1 : ℝ)) (-k) (y : AddCircle (1 : ℝ)) • (saw u A ((A : ℝ) * y) : ℂ) -
          fourier (T := (1 : ℝ)) (-k) (y : AddCircle (1 : ℝ)) • polySaw M u A ((A : ℝ) * y) from by ext y; dsimp only [g]; rw [smul_sub],
      intervalIntegral.integral_sub hi1 hi2]
    have e1 := fourierCoeffOn_saw u hA k; have e2 := fourierCoeffOn_polySaw M u hA k
    rw [fourierCoeffOn_eq_integral, sub_zero, div_one, one_smul] at e1 e2; rw [e1, e2]
    by_cases hk0 : k = 0
    · simp [hk0, cCoeff]
    · by_cases hkM : M < k.natAbs
      · rw [if_pos hkM, if_neg (by omega), sub_zero]
      · rw [if_neg hkM, if_pos ⟨hk0, by omega⟩, sub_self]
  rw [← hparse.tsum_eq]
  have hsum_bd : ∀ F : Finset ℤ, ∑ k ∈ F, ‖fourierCoeffOn (zero_lt_one' ℝ) g k‖ ^ 2 ≤ 2 / (Real.pi ^ 2 * (M : ℝ)) := fun F =>
    calc ∑ k ∈ F, ‖fourierCoeffOn (zero_lt_one' ℝ) g k‖ ^ 2
        ≤ ∑ k ∈ F, (if M < k.natAbs then (1 : ℝ) / (Real.pi ^ 2 * (k : ℝ) ^ 2) else 0) := sum_le_sum fun k _ => by
          rw [hfc k]; split_ifs with hk
          · have hk0 : k ≠ 0 := fun h => by subst h; simp at hk
            refine (pow_le_pow_left₀ (norm_nonneg _) (norm_cCoeff_le u A hk0) 2).trans_eq ?_
            have hnat : (k.natAbs : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
              rcases Int.natAbs_eq k with h | h
              · calc (k.natAbs : ℝ) ^ 2 = ((k.natAbs : ℤ) : ℝ) ^ 2 := by simp
                  _ = (k : ℝ) ^ 2 := by conv_rhs => rw [h]
              · calc (k.natAbs : ℝ) ^ 2 = ((-(k.natAbs : ℤ) : ℤ) : ℝ) ^ 2 := by simp
                  _ = (k : ℝ) ^ 2 := by conv_rhs => rw [h]
            rw [div_pow, one_pow, mul_pow, hnat]
          · simp
      _ = (1 / Real.pi ^ 2) * ∑ k ∈ F.filter (fun k => M < k.natAbs), (1 : ℝ) / (k : ℝ) ^ 2 := by
          rw [← sum_filter, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ (1 / Real.pi ^ 2) * (2 / (M : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_tail F hM) (by positivity)
      _ = 2 / (Real.pi ^ 2 * (M : ℝ)) := by ring
  exact hparse.summable.tsum_le_of_sum_le hsum_bd

lemma polySaw_L2_unit_le (M : ℕ) (u : ℝ) {A : ℕ} (hA : 0 < A) :
    ∫ y in (0 : ℝ)..1, ‖polySaw M u A ((A : ℝ) * y)‖ ^ 2 ≤ 1 := by
  have hp_meas : Measurable (fun y : ℝ => polySaw M u A ((A : ℝ) * y)) :=
    (measurable_polySaw M u A).comp (measurable_const.mul measurable_id)
  have hs_meas : Measurable (fun y : ℝ => (saw u A ((A : ℝ) * y) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((measurable_saw u A).comp (measurable_const.mul measurable_id))
  have hsL2 : MemLp (fun y : ℝ => (saw u A ((A : ℝ) * y) : ℂ)) 2 (volume.restrict (Set.Ioc 0 1)) :=
    MemLp.of_bound hs_meas.aestronglyMeasurable 1 (ae_restrict_of_forall_mem measurableSet_Ioc fun y _ => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_saw_le_one u hA _)
  have hpL2 : MemLp (fun y : ℝ => polySaw M u A ((A : ℝ) * y)) 2 (volume.restrict (Set.Ioc 0 1)) :=
    MemLp.of_bound hp_meas.aestronglyMeasurable (∑ m ∈ freqSet M, ‖cCoeff u A m‖)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun y _ => norm_polySaw_le M u A _)
  have hp_parse := hasSum_sq_fourierCoeffOn (zero_lt_one' ℝ) hpL2
  have hs_parse := hasSum_sq_fourierCoeffOn (zero_lt_one' ℝ) hsL2
  rw [sub_zero, inv_one, one_smul] at hp_parse hs_parse
  have hle : ∫ y in (0 : ℝ)..1, ‖polySaw M u A ((A : ℝ) * y)‖ ^ 2 ≤ ∫ y in (0 : ℝ)..1, ‖(saw u A ((A : ℝ) * y) : ℂ)‖ ^ 2 := by
    rw [← hp_parse.tsum_eq, ← hs_parse.tsum_eq]
    refine hp_parse.summable.tsum_le_of_sum_le fun F => ?_
    refine (sum_le_sum fun k _ => ?_).trans (hs_parse.summable.sum_le_tsum F (fun _ _ => sq_nonneg _))
    rw [fourierCoeffOn_polySaw M u hA k, fourierCoeffOn_saw u hA k]; split_ifs <;> simp
  have hs_int : IntervalIntegrable (fun y => ‖(saw u A ((A : ℝ) * y) : ℂ)‖ ^ 2) volume 0 1 :=
    intervalIntegrable_bdd (hs_meas.norm.pow_const 2) (C := 1) (fun y => by
      change ‖‖(saw u A ((A : ℝ) * y) : ℂ)‖ ^ 2‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_saw_le_one u hA ((A : ℝ) * y), abs_nonneg (saw u A ((A : ℝ) * y))]) 0 1
  exact hle.trans ((intervalIntegral.integral_mono_on zero_le_one hs_int
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1) fun y _ => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_saw_le_one u hA ((A : ℝ) * y), abs_nonneg (saw u A ((A : ℝ) * y))]).trans_eq
    (by simp [intervalIntegral.integral_const]))

lemma integral_Icc_saw_sub_polySaw_le (M : ℕ) (hM : 1 ≤ M) (u : ℝ) {A : ℕ} (hA : 0 < A)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Icc a b, ‖(saw u A x : ℂ) - polySaw M u A x‖ ^ 2 ≤
      2 * (b - a + (A : ℝ)) / (Real.pi ^ 2 * (M : ℝ)) := by
  let h : ℝ → ℝ := fun x => ‖(saw u A x : ℂ) - polySaw M u A x‖ ^ 2
  have hper : Function.Periodic h (A : ℝ) := fun x => by simp only [h, periodic_saw u hA x, periodic_polySaw M u hA x]
  have hmeas : Measurable h := ((Complex.continuous_ofReal.measurable.comp (measurable_saw u A)).sub (measurable_polySaw M u A)).norm.pow_const 2
  have hb : ∀ x, |h x| ≤ (1 + ∑ m ∈ freqSet M, ‖cCoeff u A m‖) ^ 2 := fun x => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_saw_le_one u hA x) (norm_polySaw_le M u A x))) 2
  let N := ⌈(b - a) / (A : ℝ)⌉₊
  have hApos : (0 : ℝ) < A := Nat.cast_pos.mpr hA
  have hN : b ≤ a + (N : ℝ) * (A : ℝ) := by have := Nat.le_ceil ((b - a) / (A : ℝ)); rw [div_le_iff₀ hApos] at this; linarith
  have hN_le : (N : ℝ) * (A : ℝ) ≤ b - a + (A : ℝ) := by
    by_cases hN0 : N = 0
    · simp only [hN0, Nat.cast_zero, zero_mul]; linarith
    · have hlt : ((N - 1 : ℕ) : ℝ) < (b - a) / (A : ℝ) := by
        by_contra hcon; push Not at hcon; exact absurd (Nat.ceil_le.mpr hcon) (by omega)
      rw [Nat.cast_sub (Nat.pos_of_ne_zero hN0), Nat.cast_one, lt_div_iff₀ hApos] at hlt; linarith
  have hmono : ∫ x in Set.Icc a b, h x ≤ ∫ x in a..(a + (N : ℝ) * (A : ℝ)), h x := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_mono_interval
      (le_refl a) hab hN (ae_of_all _ fun _ => sq_nonneg _) (intervalIntegrable_bdd hmeas (fun x => by simpa using hb x) _ _)
  have hper_int : ∫ x in a..(a + (N : ℝ) * (A : ℝ)), h x = (N : ℝ) * (A : ℝ) * ∫ y in (0 : ℝ)..1, h ((A : ℝ) * y) := by
    rw [show a + (N : ℝ) * (A : ℝ) = a + (N : ℤ) • (A : ℝ) by simp [zsmul_eq_mul],
      hper.intervalIntegral_add_zsmul_eq N a (fun s t => intervalIntegrable_bdd hmeas (fun x => by simpa using hb x) s t),
      hper.intervalIntegral_add_eq a 0, zero_add, zsmul_eq_mul, Int.cast_natCast]
    have hcomp := intervalIntegral.integral_comp_mul_left h hApos.ne' (a := 0) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul, eq_comm, inv_mul_eq_iff_eq_mul₀ hApos.ne'] at hcomp
    rw [hcomp]; ring
  calc ∫ x in Set.Icc a b, h x ≤ (N : ℝ) * (A : ℝ) * (2 / (Real.pi ^ 2 * (M : ℝ))) :=
        (hmono.trans_eq hper_int).trans (mul_le_mul_of_nonneg_left (integral_sq_saw_sub_polySaw_unit M hM u hA) (by positivity))
    _ ≤ (b - a + (A : ℝ)) * (2 / (Real.pi ^ 2 * (M : ℝ))) := mul_le_mul_of_nonneg_right hN_le (by positivity)
    _ = 2 * (b - a + (A : ℝ)) / (Real.pi ^ 2 * (M : ℝ)) := by ring

lemma l2_w_prod_sub_le {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ} (hwm : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    {f₁ f₂ g₁ g₂ : ℝ → ℂ} (hmf₁ : Measurable f₁) (hmf₂ : Measurable f₂)
    (hmg₁ : Measurable g₁) (hmg₂ : Measurable g₂)
    {Cf₁ Cf₂ Cg₁ Cg₂ : ℝ} (hf₁ : ∀ x, ‖f₁ x‖ ≤ Cf₁) (hf₂ : ∀ x, ‖f₂ x‖ ≤ Cf₂)
    (hg₁ : ∀ x, ‖g₁ x‖ ≤ Cg₁) (hg₂ : ∀ x, ‖g₂ x‖ ≤ Cg₂) :
    ‖∫ x in Set.Icc a b, (w x : ℂ) * (f₁ x * conj (f₂ x) - g₁ x * conj (g₂ x))‖ ≤
      Real.sqrt (∫ x in Set.Icc a b, ‖f₁ x - g₁ x‖ ^ 2) * Real.sqrt (∫ x in Set.Icc a b, ‖f₂ x‖ ^ 2) +
      Real.sqrt (∫ x in Set.Icc a b, ‖g₁ x‖ ^ 2) * Real.sqrt (∫ x in Set.Icc a b, ‖f₂ x - g₂ x‖ ^ 2) := by
  let E₁ : ℝ → ℝ := fun x => ‖f₁ x - g₁ x‖; let E₂ : ℝ → ℝ := fun x => ‖f₂ x - g₂ x‖
  let N₂ : ℝ → ℝ := fun x => ‖f₂ x‖; let M₁ : ℝ → ℝ := fun x => ‖g₁ x‖
  have hCf₁ : 0 ≤ Cf₁ := (norm_nonneg _).trans (hf₁ a)
  have hCf₂ : 0 ≤ Cf₂ := (norm_nonneg _).trans (hf₂ a)
  have hCg₁ : 0 ≤ Cg₁ := (norm_nonneg _).trans (hg₁ a)
  have hCg₂ : 0 ≤ Cg₂ := (norm_nonneg _).trans (hg₂ a)
  have bE₁ : ∀ x, ‖E₁ x‖ ≤ Cf₁ + Cg₁ := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact (norm_sub_le _ _).trans (add_le_add (hf₁ x) (hg₁ x))
  have bE₂ : ∀ x, ‖E₂ x‖ ≤ Cf₂ + Cg₂ := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact (norm_sub_le _ _).trans (add_le_add (hf₂ x) (hg₂ x))
  have bN₂ : ∀ x, ‖N₂ x‖ ≤ Cf₂ := fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hf₂ x
  have bM₁ : ∀ x, ‖M₁ x‖ ≤ Cg₁ := fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hg₁ x
  have hmE₁ : Measurable E₁ := (hmf₁.sub hmg₁).norm; have hmE₂ : Measurable E₂ := (hmf₂.sub hmg₂).norm
  have hmN₂ : Measurable N₂ := hmf₂.norm; have hmM₁ : Measurable M₁ := hmg₁.norm
  have i1 := int_bdd (hmE₁.mul hmN₂) (C := (Cf₁ + Cg₁) * Cf₂) (fun x => (norm_mul_le _ _).trans (mul_le_mul (bE₁ x) (bN₂ x) (norm_nonneg _) (by positivity))) (a := a) (b := b)
  have i2 := int_bdd (hmM₁.mul hmE₂) (C := Cg₁ * (Cf₂ + Cg₂)) (fun x => (norm_mul_le _ _).trans (mul_le_mul (bM₁ x) (bE₂ x) (norm_nonneg _) (by positivity))) (a := a) (b := b)
  have hpt : ∀ x, ‖(w x : ℂ) * (f₁ x * conj (f₂ x) - g₁ x * conj (g₂ x))‖ ≤ E₁ x * N₂ x + M₁ x * E₂ x := fun x => by
    have hsplit : f₁ x * conj (f₂ x) - g₁ x * conj (g₂ x) = (f₁ x - g₁ x) * conj (f₂ x) + g₁ x * conj (f₂ x - g₂ x) := by
      rw [map_sub]; ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 x), hsplit]
    calc w x * ‖(f₁ x - g₁ x) * conj (f₂ x) + g₁ x * conj (f₂ x - g₂ x)‖
        ≤ 1 * (‖(f₁ x - g₁ x) * conj (f₂ x)‖ + ‖g₁ x * conj (f₂ x - g₂ x)‖) :=
          mul_le_mul (hw1 x) (norm_add_le _ _) (norm_nonneg _) zero_le_one
      _ = E₁ x * N₂ x + M₁ x * E₂ x := by rw [one_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  have hm_int : Measurable (fun x => ‖(w x : ℂ) * (f₁ x * conj (f₂ x) - g₁ x * conj (g₂ x))‖) :=
    ((Complex.continuous_ofReal.measurable.comp hwm).mul ((hmf₁.mul (Complex.continuous_conj.measurable.comp hmf₂)).sub
      (hmg₁.mul (Complex.continuous_conj.measurable.comp hmg₂)))).norm
  have hint_norm := int_bdd hm_int (C := (Cf₁ + Cg₁) * Cf₂ + Cg₁ * (Cf₂ + Cg₂)) (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have h1x : ‖E₁ x * N₂ x‖ ≤ (Cf₁ + Cg₁) * Cf₂ := (norm_mul_le _ _).trans (mul_le_mul (bE₁ x) (bN₂ x) (norm_nonneg _) (by positivity))
    have h2x : ‖M₁ x * E₂ x‖ ≤ Cg₁ * (Cf₂ + Cg₂) := (norm_mul_le _ _).trans (mul_le_mul (bM₁ x) (bE₂ x) (norm_nonneg _) (by positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h1x h2x
    exact (hpt x).trans (add_le_add h1x h2x)) (a := a) (b := b)
  have hsq_bdd {u : ℝ → ℝ} {Cu : ℝ} (hmu : Measurable u) (hCu : 0 ≤ Cu) (hbu : ∀ x, ‖u x‖ ≤ Cu) :
      IntegrableOn (fun x => u x ^ 2) (Set.Icc a b) :=
    int_bdd (hmu.pow_const 2) (C := Cu ^ 2) fun x => by
      change ‖u x ^ 2‖ ≤ Cu ^ 2
      have hx := hbu x
      rw [Real.norm_eq_abs] at hx ⊢
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hcs1 := integral_mul_abs_le_L2 hab (hsq_bdd hmE₁ (by linarith) bE₁) (hsq_bdd hmN₂ (by linarith) bN₂) i1
  have hcs2 := integral_mul_abs_le_L2 hab (hsq_bdd hmM₁ (by linarith) bM₁) (hsq_bdd hmE₂ (by linarith) bE₂) i2
  rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ => by positivity)] at hcs1 hcs2
  calc ‖∫ x in Set.Icc a b, (w x : ℂ) * (f₁ x * conj (f₂ x) - g₁ x * conj (g₂ x))‖
      ≤ ∫ x in Set.Icc a b, ‖(w x : ℂ) * (f₁ x * conj (f₂ x) - g₁ x * conj (g₂ x))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Set.Icc a b, (E₁ x * N₂ x + M₁ x * E₂ x) := setIntegral_mono_on hint_norm (i1.add i2) measurableSet_Icc fun x _ => hpt x
    _ = (∫ x in Set.Icc a b, E₁ x * N₂ x) + ∫ x in Set.Icc a b, M₁ x * E₂ x := integral_add i1 i2
    _ ≤ Real.sqrt (∫ x in Set.Icc a b, E₁ x ^ 2) * Real.sqrt (∫ x in Set.Icc a b, N₂ x ^ 2) +
        Real.sqrt (∫ x in Set.Icc a b, M₁ x ^ 2) * Real.sqrt (∫ x in Set.Icc a b, E₂ x ^ 2) := add_le_add hcs1 hcs2

lemma diag_fourier_eq_J (M : ℕ) (hM : 1 ≤ M) (H : ℝ) {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    ‖(∑ m ∈ freqSet M, ∑ n ∈ freqSet M,
        if m * (B : ℤ) = n * (A : ℤ) then cCoeff H A m * conj (cCoeff H B n) else 0) -
      (((Nat.gcd A B : ℝ) ^ 2 / ((A : ℝ) * B) * Int.fract (H / (Nat.gcd A B : ℝ)) *
        (1 - Int.fract (H / (Nat.gcd A B : ℝ))) : ℝ) : ℂ)‖ ≤
      2 * Real.sqrt (2 / (Real.pi ^ 2 * (M : ℝ))) := by
  let L := Nat.lcm A B
  have hL : 0 < L := Nat.lcm_pos hA hB
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  obtain ⟨kA, hkA⟩ := Nat.dvd_lcm_left A B
  obtain ⟨kB, hkB⟩ := Nat.dvd_lcm_right A B
  have horth : ∀ m n : ℤ,
      ∫ x in (0 : ℝ)..(L : ℝ), eExp (m : ℝ) (x / (A : ℝ)) * conj (eExp (n : ℝ) (x / (B : ℝ))) =
      if m * (B : ℤ) = n * (A : ℤ) then (L : ℂ) else 0 := fun m n => by
    have hconj : ∀ x : ℝ, eExp (m : ℝ) (x / (A : ℝ)) * conj (eExp (n : ℝ) (x / (B : ℝ))) =
        eExp ((m * (kA : ℤ) - n * (kB : ℤ) : ℤ) : ℝ) (x / (L : ℝ)) := fun x => by
      unfold eExp; rw [← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [← Complex.exp_add]; congr 1
      have hA0 : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
      have hB0 : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
      have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have hLA : (L : ℂ) = (A : ℂ) * (kA : ℂ) := by exact_mod_cast hkA
      have hLB : (L : ℂ) = (B : ℂ) * (kB : ℂ) := by exact_mod_cast hkB
      have hkA0 : (kA : ℂ) ≠ 0 := fun h => hL0 (by rw [hLA, h, mul_zero])
      have hkB0 : (kB : ℂ) ≠ 0 := fun h => hL0 (by rw [hLB, h, mul_zero])
      have hAB : (A : ℂ) * (kA : ℂ) = (B : ℂ) * (kB : ℂ) := hLA.symm.trans hLB
      push_cast
      field_simp
      calc (x : ℂ) * ((m : ℂ) * (B : ℂ) + -((A : ℂ) * (n : ℂ))) * (L : ℂ)
          = (x : ℂ) * ((m : ℂ) * (B : ℂ) + -((A : ℂ) * (n : ℂ))) * ((A : ℂ) * (kA : ℂ)) := by rw [hLA]
        _ = (x : ℂ) * ((m : ℂ) * (B : ℂ) * ((A : ℂ) * (kA : ℂ)) - (n : ℂ) * (A : ℂ) * ((A : ℂ) * (kA : ℂ))) := by ring
        _ = (x : ℂ) * ((m : ℂ) * (B : ℂ) * ((A : ℂ) * (kA : ℂ)) - (n : ℂ) * (A : ℂ) * ((B : ℂ) * (kB : ℂ))) := by rw [hAB]
        _ = (x : ℂ) * (A : ℂ) * (B : ℂ) * ((m : ℂ) * (kA : ℂ) - (n : ℂ) * (kB : ℂ)) := by ring
    simp_rw [hconj]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ => eExp ((m * (kA : ℤ) - n * (kB : ℤ) : ℤ) : ℝ) (x / (L : ℝ))) hLpos.ne' (a := 0) (b := 1)
    rw [mul_zero, mul_one, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, eq_comm,
      inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr hL.ne' : (L : ℂ) ≠ 0)] at hcomp
    simp_rw [show ∀ y : ℝ, eExp ((m * (kA : ℤ) - n * (kB : ℤ) : ℤ) : ℝ) ((L : ℝ) * y / (L : ℝ)) =
      eExp ((m * (kA : ℤ) - n * (kB : ℤ) : ℤ) : ℝ) y from fun y => by congr 1; field_simp] at hcomp
    rw [hcomp]
    have hiff : m * (kA : ℤ) - n * (kB : ℤ) = 0 ↔ m * (B : ℤ) = n * (A : ℤ) := by
      have hL_eq : (A : ℤ) * (kA : ℤ) = (B : ℤ) * (kB : ℤ) := by exact_mod_cast hkA.symm.trans hkB
      have hLAZ : (L : ℤ) = (A : ℤ) * (kA : ℤ) := by exact_mod_cast hkA
      have hLBZ : (L : ℤ) = (B : ℤ) * (kB : ℤ) := by exact_mod_cast hkB
      constructor <;> intro h
      · have h0 : (m * (B : ℤ) - n * (A : ℤ)) * (L : ℤ) = 0 := by
          calc _ = m * (B : ℤ) * ((A : ℤ) * (kA : ℤ)) - n * (A : ℤ) * ((B : ℤ) * (kB : ℤ)) := by rw [← hLAZ, ← hLBZ]; ring
            _ = (A : ℤ) * (B : ℤ) * (m * (kA : ℤ) - n * (kB : ℤ)) := by ring
            _ = 0 := by rw [h, mul_zero]
        linarith [(mul_eq_zero.mp h0).resolve_right (Int.ofNat_ne_zero.mpr hL.ne')]
      · have h0 : (m * (kA : ℤ) - n * (kB : ℤ)) * (A : ℤ) * (B : ℤ) = 0 := by
          calc _ = m * ((A : ℤ) * (kA : ℤ)) * (B : ℤ) - n * ((B : ℤ) * (kB : ℤ)) * (A : ℤ) := by ring
            _ = (B : ℤ) * (kB : ℤ) * (m * (B : ℤ) - n * (A : ℤ)) := by rw [hL_eq]; ring
            _ = 0 := by rw [h, sub_self, mul_zero]
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (Int.ofNat_ne_zero.mpr hB.ne'))).resolve_right (Int.ofNat_ne_zero.mpr hA.ne')
    by_cases h0 : m * (kA : ℤ) - n * (kB : ℤ) = 0
    · rw [if_pos (hiff.mp h0), h0]; simp [eExp]
    · rw [if_neg (fun h => h0 (hiff.mpr h))]
      let d0 : ℤ := m * (kA : ℤ) - n * (kB : ℤ)
      have hd0 : (d0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr h0
      have hint : ∫ y in (0 : ℝ)..1, eExp (d0 : ℝ) y =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d0 : ℂ) * (1 : ℂ)) / (2 * Real.pi * Complex.I * (d0 : ℂ)) -
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d0 : ℂ) * (0 : ℂ)) / (2 * Real.pi * Complex.I * (d0 : ℂ)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d0 : ℂ) * (t : ℂ)) / (2 * Real.pi * Complex.I * (d0 : ℂ)))
          (f' := eExp (d0 : ℝ)) (fun y _ => ?_)
          (intervalIntegrable_bdd (measurable_eExp (d0 : ℝ)) (C := 1) (fun x => by rw [norm_eExp]) 0 1)
        have hd1 : HasDerivAt (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (d0 : ℂ) * (t : ℂ)) (2 * Real.pi * Complex.I * (d0 : ℂ)) y := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul _
        have hnz : (2 * (Real.pi : ℂ) * Complex.I * (d0 : ℂ)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero) hd0
        simpa [eExp, mul_div_cancel_right₀ _ hnz] using ((Complex.hasDerivAt_exp _).comp y hd1).div_const (2 * Real.pi * Complex.I * (d0 : ℂ))
      change (L : ℂ) * ∫ y in (0 : ℝ)..1, eExp (d0 : ℝ) y = 0; rw [hint]
      have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (d0 : ℂ) * (1 : ℂ)) = 1 := by
        rw [mul_one, show 2 * (Real.pi : ℂ) * Complex.I * (d0 : ℂ) = (d0 : ℂ) * (2 * Real.pi * Complex.I) from by ring]
        exact Complex.exp_int_mul_two_pi_mul_I d0
      rw [hexp1, mul_zero, Complex.exp_zero, sub_self, mul_zero]
  have hP_int : ∫ x in (0 : ℝ)..(L : ℝ), polySaw M H A x * conj (polySaw M H B x) =
      (L : ℂ) * ∑ m ∈ freqSet M, ∑ n ∈ freqSet M,
        if m * (B : ℤ) = n * (A : ℤ) then cCoeff H A m * conj (cCoeff H B n) else 0 := by
    unfold polySaw
    have hexp : ∀ x : ℝ, (∑ m ∈ freqSet M, cCoeff H A m * eExp (m : ℝ) (x / (A : ℝ))) *
        conj (∑ n ∈ freqSet M, cCoeff H B n * eExp (n : ℝ) (x / (B : ℝ))) =
        ∑ m ∈ freqSet M, ∑ n ∈ freqSet M, (cCoeff H A m * conj (cCoeff H B n)) *
          (eExp (m : ℝ) (x / (A : ℝ)) * conj (eExp (n : ℝ) (x / (B : ℝ)))) := fun x => by
      rw [map_sum, sum_mul]; refine sum_congr rfl fun m _ => ?_; rw [mul_sum]; refine sum_congr rfl fun n _ => ?_; rw [map_mul]; ring
    simp_rw [hexp]
    have hi_term (m n : ℤ) := intervalIntegrable_bdd (f := fun x : ℝ => (cCoeff H A m * conj (cCoeff H B n)) *
        (eExp (m : ℝ) (x / (A : ℝ)) * conj (eExp (n : ℝ) (x / (B : ℝ)))))
      (Measurable.const_mul (((measurable_eExp _).comp (measurable_id.div_const _)).mul
        (Complex.continuous_conj.measurable.comp ((measurable_eExp _).comp (measurable_id.div_const _)))) _)
      (C := ‖cCoeff H A m * conj (cCoeff H B n)‖) (fun x => by
        change ‖(cCoeff H A m * conj (cCoeff H B n)) * (eExp (m : ℝ) (x / (A : ℝ)) * conj (eExp (n : ℝ) (x / (B : ℝ))))‖ ≤
          ‖cCoeff H A m * conj (cCoeff H B n)‖
        simp only [norm_mul, Complex.norm_conj, norm_eExp, mul_one, le_refl]) 0 (L : ℝ)
    rw [intervalIntegral_finset_sum_aux (freqSet M) _ 0 (L : ℝ) (fun m _ => intervalIntegrable_finset_sum_aux (freqSet M) _ 0 (L : ℝ) fun n _ => hi_term m n)]
    simp_rw [intervalIntegral_finset_sum_aux (freqSet M) _ 0 (L : ℝ) (fun n _ => hi_term _ n)]
    rw [mul_sum]; refine sum_congr rfl fun m _ => ?_; rw [mul_sum]; refine sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const_mul, horth m n]; split_ifs <;> ring
  have hsawL : ∫ x in (0 : ℝ)..(L : ℝ), (saw H A x : ℂ) * conj (saw H B x : ℂ) =
      ((L : ℝ) * ((Nat.gcd A B : ℝ) ^ 2 / ((A : ℝ) * B) * Int.fract (H / (Nat.gcd A B : ℝ)) * (1 - Int.fract (H / (Nat.gcd A B : ℝ)))) : ℂ) := by
    rw [show (fun x : ℝ => (saw H A x : ℂ) * conj (saw H B x : ℂ)) = fun x => ((saw H A x * saw H B x : ℝ) : ℂ) from by ext; simp [Complex.conj_ofReal],
      intervalIntegral.integral_ofReal, integral_saw_mul_lcm H hA hB]
    push_cast; rfl
  have hL_err (C : ℕ) (hC : 0 < C) (hCL : C ∣ L) :
      ∫ x in Set.Icc (0 : ℝ) (L : ℝ), ‖(saw H C x : ℂ) - polySaw M H C x‖ ^ 2 ≤ (L : ℝ) * (2 / (Real.pi ^ 2 * (M : ℝ))) := by
    obtain ⟨kC, hkC⟩ := hCL
    have hL_kC : kC * C = L := (mul_comm kC C).trans hkC.symm
    have hper : Function.Periodic (fun x => ‖(saw H C x : ℂ) - polySaw M H C x‖ ^ 2) (C : ℝ) := fun x => by
      simp only [periodic_saw H hC x, periodic_polySaw M H hC x]
    have hscale := L2_period_scale (f := fun x => ‖(saw H C x : ℂ) - polySaw M H C x‖ ^ 2)
      (((Complex.continuous_ofReal.measurable.comp (measurable_saw H C)).sub (measurable_polySaw M H C)).norm.pow_const 2)
      (fun x => by
        change |‖(saw H C x : ℂ) - polySaw M H C x‖ ^ 2| ≤ (1 + ∑ m ∈ freqSet M, ‖cCoeff H C m‖) ^ 2
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
          (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_saw_le_one H hC x) (norm_polySaw_le M H C x))) 2) hC hper kC
    rw [hL_kC, show (kC : ℝ) * (C : ℝ) = (L : ℝ) by exact_mod_cast hL_kC] at hscale
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLpos.le, hscale]
    exact mul_le_mul_of_nonneg_left (integral_sq_saw_sub_polySaw_unit M hM H hC) hLpos.le
  have hL_PA : ∫ x in Set.Icc (0 : ℝ) (L : ℝ), ‖polySaw M H A x‖ ^ 2 ≤ (L : ℝ) := by
    have hL_kA : kA * A = L := (mul_comm kA A).trans hkA.symm
    have hper : Function.Periodic (fun x => ‖polySaw M H A x‖ ^ 2) (A : ℝ) := fun x => by
      simp only [periodic_polySaw M H hA x]
    have hscale := L2_period_scale (f := fun x => ‖polySaw M H A x‖ ^ 2)
      ((measurable_polySaw M H A).norm.pow_const 2)
      (fun x => by
        change |‖polySaw M H A x‖ ^ 2| ≤ (∑ m ∈ freqSet M, ‖cCoeff H A m‖) ^ 2
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_polySaw_le M H A x) 2) hA hper kA
    rw [hL_kA, show (kA : ℝ) * (A : ℝ) = (L : ℝ) by exact_mod_cast hL_kA] at hscale
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLpos.le, hscale]
    exact (mul_le_mul_of_nonneg_left (polySaw_L2_unit_le M H hA) hLpos.le).trans_eq (mul_one (L : ℝ))
  have hB1 : ∫ x in Set.Icc (0 : ℝ) (L : ℝ), ‖(saw H B x : ℂ)‖ ^ 2 ≤ (L : ℝ) :=
    (setIntegral_mono_on (int_bdd ((Complex.continuous_ofReal.measurable.comp (measurable_saw H B)).norm.pow_const 2)
      (C := 1) fun x => by
        change ‖‖(saw H B x : ℂ)‖ ^ 2‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs]
        nlinarith [abs_saw_le_one H hB x, abs_nonneg (saw H B x)])
      (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x _ => by
        change ‖(saw H B x : ℂ)‖ ^ 2 ≤ 1
        rw [Complex.norm_real, Real.norm_eq_abs]
        nlinarith [abs_saw_le_one H hB x, abs_nonneg (saw H B x)]).trans_eq
      (by simp [hLpos.le])
  have hl2 := l2_w_prod_sub_le hLpos.le (w := fun _ => (1 : ℝ)) measurable_const (fun _ => zero_le_one) (fun _ => le_refl 1)
    (Complex.continuous_ofReal.measurable.comp (measurable_saw H A)) (Complex.continuous_ofReal.measurable.comp (measurable_saw H B))
    (measurable_polySaw M H A) (measurable_polySaw M H B)
    (fun x => by simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]; exact abs_saw_le_one H hA x)
    (fun x => by simp only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs]; exact abs_saw_le_one H hB x)
    (norm_polySaw_le M H A) (norm_polySaw_le M H B)
  have hbound_L : ‖∫ x in Set.Icc (0 : ℝ) (L : ℝ), (1 : ℂ) * ((saw H A x : ℂ) * conj (saw H B x : ℂ) - polySaw M H A x * conj (polySaw M H B x))‖ ≤
      2 * (L : ℝ) * Real.sqrt (2 / (Real.pi ^ 2 * (M : ℝ))) := by
    simp only [Function.comp_apply] at hl2
    refine hl2.trans ?_
    have h1 := mul_le_mul (Real.sqrt_le_sqrt (hL_err A hA (Nat.dvd_lcm_left A B))) (Real.sqrt_le_sqrt hB1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h2 := mul_le_mul (Real.sqrt_le_sqrt hL_PA) (Real.sqrt_le_sqrt (hL_err B hB (Nat.dvd_lcm_right A B))) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sqrt_mul hLpos.le, mul_comm (Real.sqrt (L : ℝ)), mul_assoc, Real.mul_self_sqrt hLpos.le] at h1
    rw [Real.sqrt_mul hLpos.le, ← mul_assoc, Real.mul_self_sqrt hLpos.le] at h2
    linarith
  have hi_saw : IntervalIntegrable (fun x : ℝ => (saw H A x : ℂ) * conj (saw H B x : ℂ)) volume 0 (L : ℝ) :=
    intervalIntegrable_bdd ((Complex.continuous_ofReal.measurable.comp (measurable_saw H A)).mul
      (Complex.continuous_conj.measurable.comp (Complex.continuous_ofReal.measurable.comp (measurable_saw H B)))) (C := 1)
      (fun x => by
        change ‖(saw H A x : ℂ) * conj (saw H B x : ℂ)‖ ≤ 1
        rw [norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_one₀ (abs_saw_le_one H hA x) (abs_nonneg _) (abs_saw_le_one H hB x)) 0 (L : ℝ)
  have hi_poly : IntervalIntegrable (fun x : ℝ => polySaw M H A x * conj (polySaw M H B x)) volume 0 (L : ℝ) :=
    intervalIntegrable_bdd ((measurable_polySaw M H A).mul (Complex.continuous_conj.measurable.comp (measurable_polySaw M H B)))
      (C := (∑ m ∈ freqSet M, ‖cCoeff H A m‖) * (∑ m ∈ freqSet M, ‖cCoeff H B m‖))
      (fun x => by
        change ‖polySaw M H A x * conj (polySaw M H B x)‖ ≤ _
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (norm_polySaw_le M H A x) (norm_polySaw_le M H B x) (norm_nonneg _) (by positivity)) 0 (L : ℝ)
  rw [show ∫ x in Set.Icc (0 : ℝ) (L : ℝ), (1 : ℂ) * ((saw H A x : ℂ) * conj (saw H B x : ℂ) - polySaw M H A x * conj (polySaw M H B x)) =
    ∫ x in (0 : ℝ)..(L : ℝ), ((saw H A x : ℂ) * conj (saw H B x : ℂ) - polySaw M H A x * conj (polySaw M H B x)) from by
      simp_rw [one_mul]; rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLpos.le],
    intervalIntegral.integral_sub hi_saw hi_poly, hsawL, hP_int] at hbound_L
  have hnorm_eq : ‖(L : ℂ)‖ * ‖(∑ m ∈ freqSet M, ∑ n ∈ freqSet M,
      if m * (B : ℤ) = n * (A : ℤ) then cCoeff H A m * conj (cCoeff H B n) else 0) -
      (((Nat.gcd A B : ℝ) ^ 2 / ((A : ℝ) * B) * Int.fract (H / (Nat.gcd A B : ℝ)) * (1 - Int.fract (H / (Nat.gcd A B : ℝ))) : ℝ) : ℂ)‖ ≤
      (L : ℝ) * (2 * Real.sqrt (2 / (Real.pi ^ 2 * (M : ℝ)))) := by
    rw [← norm_mul, ← norm_neg]
    refine (le_of_eq ?_).trans (hbound_L.trans_eq (by ring))
    congr 1; push_cast; ring
  rw [Complex.norm_natCast] at hnorm_eq; exact le_of_mul_le_mul_left hnorm_eq hLpos


end
end Conjectures.TriangleLogSaving.Fr4Aux

import Mathlib

namespace AlpogeRouteParityArithmeticAllHeightsAux

open scoped BigOperators
open Classical

private noncomputable def Delta (q : ℕ) : ℂ :=
  (ArithmeticFunction.moebius q : ℂ) +
    if 2 ∣ q then (ArithmeticFunction.moebius (q / 2) : ℂ) else 0

private noncomputable def A (p : ℕ) (z : ℂ) : ℂ :=
  1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2

private noncomputable def B (p : ℕ) (z : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-1 + z)) * (1 - (p : ℂ) ^ (-1 - z)) / (1 - 1 / (p : ℂ)) ^ 2

private noncomputable def E (q : ℕ) (z : ℂ) : ℂ :=
  (∏ p ∈ q.primeFactors, B p z) *
    (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1)

private noncomputable def Todd (N : ℕ) (z : ℂ) : ℂ :=
  ∏' p : ℕ, if Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ N then A p z else 1

private lemma real_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self _ _)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self _ _))
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self _ _)) (ih hfs hfgs)
      (Finset.prod_nonneg hfs) hga

private lemma real_one_le_prod {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using real_prod_le_prod (s := s) (f := fun _ => (1 : ℝ)) (g := f)
    (fun _ _ => zero_le_one) hf

private lemma real_prod_le_prod_of_subset_of_one_le {ι : Type*} {s t : Finset ι} {f : ι → ℝ}
    (hst : s ⊆ t) (hf_nn : ∀ i ∈ s, 0 ≤ f i) (hf_ge : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i :=
    real_one_le_prod (fun i hi => hf_ge i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)
  have h2 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hf_nn
  nlinarith

private lemma real_sqrt_pow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = (Real.sqrt x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]

private lemma norm_cpow_neg_le_one {p : ℕ} (hp : 1 ≤ p) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖(p : ℂ) ^ (-z)‖ ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
  have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := by norm_cast
  rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos (-z)]
  simp only [Complex.neg_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp) (by linarith)

private lemma norm_one_sub_exp_le {w : ℂ} (hw : w.re ≤ 0) :
    ‖1 - Complex.exp w‖ ≤ ‖w‖ := by
  let f : ℝ → ℂ := fun t => Complex.exp ((t : ℝ) • w)
  let f' : ℝ → ℂ := fun t => Complex.exp ((t : ℝ) • w) * w
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc 0 1) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => s • w) w t := by
      simpa using (hasDerivAt_id t).smul_const w
    exact (h1.cexp).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f' t‖ ≤ ‖w‖ := by
    intro t ht
    have hre : ((t : ℝ) • w).re = t * w.re := by
      simp [Complex.real_smul]
    have hle : t * w.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 hw
    calc
      ‖f' t‖ = ‖Complex.exp ((t : ℝ) • w)‖ * ‖w‖ := norm_mul _ _
      _ = Real.exp (((t : ℝ) • w).re) * ‖w‖ := by rw [Complex.norm_exp]
      _ = Real.exp (t * w.re) * ‖w‖ := by rw [hre]
      _ ≤ Real.exp 0 * ‖w‖ := by gcongr
      _ = ‖w‖ := by simp
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h0 : f 0 = 1 := by simp [f]
  have h1 : f 1 = Complex.exp w := by simp [f]
  rw [h1, h0] at hmv
  rw [norm_sub_rev]
  simpa using hmv

private lemma norm_one_sub_cpow_neg_le {p : ℕ} (hp : 2 ≤ p) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖1 - (p : ℂ) ^ (-z)‖ ≤ min 2 (‖z‖ * Real.log (p : ℝ)) := by
  apply le_min
  · calc
      ‖1 - (p : ℂ) ^ (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-z)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        have := norm_cpow_neg_le_one (p := p) (by omega) hz
        linarith [norm_one (α := ℂ)]
      _ = 2 := by norm_num
  · have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hcast : (p : ℂ) = ((p : ℝ) : ℂ) := by norm_cast
    rw [Complex.cpow_def_of_ne_zero hp0, hcast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    set w : ℂ := ((Real.log (p : ℝ) : ℝ) : ℂ) * (-z)
    have hw_re : w.re ≤ 0 := by
      have : w.re = Real.log (p : ℝ) * (-z.re) := by
        simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
          Complex.neg_im, zero_mul, sub_zero]
      rw [this]
      nlinarith
    calc
      ‖1 - Complex.exp w‖ ≤ ‖w‖ := norm_one_sub_exp_le hw_re
      _ = ‖((Real.log (p : ℝ) : ℝ) : ℂ)‖ * ‖-z‖ := norm_mul _ _
      _ = Real.log (p : ℝ) * ‖z‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn, norm_neg]
      _ = ‖z‖ * Real.log (p : ℝ) := mul_comm _ _

private lemma norm_A_two_le {z : ℂ} (hz : 0 ≤ z.re) : ‖A 2 z‖ ≤ 3 := by
  have hA : A 2 z = (2 : ℂ) ^ (-z) * (2 - (2 : ℂ) ^ (-z)) := by
    unfold A
    norm_num
    ring
  rw [hA, norm_mul]
  have hu : ‖(2 : ℂ) ^ (-z)‖ ≤ 1 := by
    simpa using norm_cpow_neg_le_one (p := 2) (by omega) hz
  have h2u : ‖2 - (2 : ℂ) ^ (-z)‖ ≤ 3 := by
    calc
      ‖2 - (2 : ℂ) ^ (-z)‖ ≤ ‖(2 : ℂ)‖ + ‖(2 : ℂ) ^ (-z)‖ := norm_sub_le _ _
      _ ≤ 2 + 1 := by
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        linarith
      _ = 3 := by norm_num
  nlinarith [norm_nonneg ((2 : ℂ) ^ (-z)), norm_nonneg (2 - (2 : ℂ) ^ (-z))]

private lemma norm_A_sub_one_le {p : ℕ} (hp : 3 ≤ p) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖A p z - 1‖ ≤ 4 / ((p : ℝ) - 1) ^ 2 := by
  have hsub : A p z - 1 = -(((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1)) ^ 2) := by
    unfold A
    ring
  rw [hsub, norm_neg, norm_pow, norm_div]
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hden : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
    have : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp1_pos]
  rw [hden]
  have hnum : ‖1 - (p : ℂ) ^ (-z)‖ ≤ 2 :=
    le_trans (norm_one_sub_cpow_neg_le (p := p) (by omega) hz) (min_le_left _ _)
  have hq : ‖1 - (p : ℂ) ^ (-z)‖ / ((p : ℝ) - 1) ≤ 2 / ((p : ℝ) - 1) := by gcongr
  calc
    (‖1 - (p : ℂ) ^ (-z)‖ / ((p : ℝ) - 1)) ^ 2 ≤ (2 / ((p : ℝ) - 1)) ^ 2 := by gcongr
    _ = 4 / ((p : ℝ) - 1) ^ 2 := by rw [div_pow]; norm_num

private lemma norm_A_le {p : ℕ} (hp : 3 ≤ p) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖A p z‖ ≤ 1 + 4 / ((p : ℝ) - 1) ^ 2 := by
  have h1 : A p z = 1 + (A p z - 1) := by ring
  rw [h1]
  calc
    ‖1 + (A p z - 1)‖ ≤ ‖(1 : ℂ)‖ + ‖A p z - 1‖ := norm_add_le _ _
    _ ≤ 1 + 4 / ((p : ℝ) - 1) ^ 2 := by
      have := norm_A_sub_one_le hp hz
      linarith [norm_one (α := ℂ)]

private lemma cpow_nat_ne_zero {p : ℕ} (hp : p ≠ 0) (w : ℂ) : (p : ℂ) ^ w ≠ 0 := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [Complex.cpow_def_of_ne_zero hp0]
  exact Complex.exp_ne_zero _

private lemma A_sub_cpow_mul_B {p : ℕ} (hp : 2 ≤ p) (z : ℂ) :
    A p z - (p : ℂ) ^ (-z) * B p z =
      ((p : ℂ) - (p : ℂ) ^ (-z)) * (1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    have : (p : ℂ) ≠ 1 := by exact_mod_cast (by omega : p ≠ 1)
    exact sub_ne_zero.mpr this
  have h1p : (1 : ℂ) - 1 / (p : ℂ) ≠ 0 := by
    rw [one_sub_div hp0]
    exact div_ne_zero hp1 hp0
  have hv0 : (p : ℂ) ^ z ≠ 0 := cpow_nat_ne_zero (by omega) z
  have hneg : (p : ℂ) ^ (-z) = ((p : ℂ) ^ z)⁻¹ := Complex.cpow_neg (p : ℂ) z
  have h1z : (p : ℂ) ^ (-1 + z) = (p : ℂ)⁻¹ * (p : ℂ) ^ z := by
    rw [Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]
  have h1nz : (p : ℂ) ^ (-1 - z) = (p : ℂ)⁻¹ * ((p : ℂ) ^ z)⁻¹ := by
    rw [show (-1 : ℂ) - z = -1 + (-z) by ring, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one, hneg]
  unfold A B
  rw [h1z, h1nz, hneg]
  set v : ℂ := (p : ℂ) ^ z
  field_simp [hp0, hp1, h1p, hv0]
  ring

private lemma four_cpow_eq_sq (w : ℂ) : (4 : ℂ) ^ w = ((2 : ℂ) ^ w) ^ 2 := by
  have h4 : (4 : ℂ) = ((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) := by norm_num
  rw [h4, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by norm_num)]
  norm_num
  ring

private lemma A_two_sub_four_cpow_mul_B_two (z : ℂ) :
    A 2 z - (4 : ℂ) ^ (-z) * B 2 z =
      2 * (2 : ℂ) ^ (-z) * (2 - (2 : ℂ) ^ (-z)) * (1 - (2 : ℂ) ^ (-z)) := by
  have hp0 : (2 : ℂ) ≠ 0 := by norm_num
  have hv0 : (2 : ℂ) ^ z ≠ 0 := cpow_nat_ne_zero (p := 2) (by decide) z
  have hneg : (2 : ℂ) ^ (-z) = ((2 : ℂ) ^ z)⁻¹ := Complex.cpow_neg (2 : ℂ) z
  have h1z : (2 : ℂ) ^ (-1 + z) = (2 : ℂ)⁻¹ * (2 : ℂ) ^ z := by
    rw [Complex.cpow_add _ _ hp0, Complex.cpow_neg_one]
  have h1nz : (2 : ℂ) ^ (-1 - z) = (2 : ℂ)⁻¹ * ((2 : ℂ) ^ z)⁻¹ := by
    rw [show (-1 : ℂ) - z = -1 + (-z) by ring, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one, hneg]
  rw [four_cpow_eq_sq]
  unfold A B
  simp only [Nat.cast_ofNat]
  rw [h1z, h1nz, hneg]
  set v : ℂ := (2 : ℂ) ^ z
  field_simp [hv0]
  ring

private lemma norm_A_sub_cpow_mul_B_le {p : ℕ} (hp : 3 ≤ p) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖A p z - (p : ℂ) ^ (-z) * B p z‖ ≤
      ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ)) := by
  rw [A_sub_cpow_mul_B (p := p) (by omega) z, norm_div, norm_mul]
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hden : ‖(p : ℂ) - 1‖ = (p : ℝ) - 1 := by
    have : (p : ℂ) - 1 = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp1_pos]
  rw [hden, mul_div_right_comm]
  have h1 : ‖(p : ℂ) - (p : ℂ) ^ (-z)‖ ≤ (p : ℝ) + 1 := by
    calc
      ‖(p : ℂ) - (p : ℂ) ^ (-z)‖ ≤ ‖(p : ℂ)‖ + ‖(p : ℂ) ^ (-z)‖ := norm_sub_le _ _
      _ ≤ (p : ℝ) + 1 := by
        have hnp : ‖(p : ℂ)‖ = (p : ℝ) := by simp
        have hcp := norm_cpow_neg_le_one (p := p) (by omega) hz
        linarith
  have h2 : ‖1 - (p : ℂ) ^ (-z)‖ ≤ min 2 (‖z‖ * Real.log (p : ℝ)) :=
    norm_one_sub_cpow_neg_le (p := p) (by omega) hz
  have hq : ‖(p : ℂ) - (p : ℂ) ^ (-z)‖ / ((p : ℝ) - 1) ≤ ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
    gcongr
  exact mul_le_mul hq h2 (norm_nonneg _) (by positivity)

private lemma norm_A_two_sub_four_cpow_mul_B_two_le {z : ℂ} (hz : 0 ≤ z.re) :
    ‖A 2 z - (4 : ℂ) ^ (-z) * B 2 z‖ ≤ 3 * (2 * min 2 (‖z‖ * Real.log 2)) := by
  rw [A_two_sub_four_cpow_mul_B_two z]
  simp only [norm_mul]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hu : ‖(2 : ℂ) ^ (-z)‖ ≤ 1 := by
    simpa using norm_cpow_neg_le_one (p := 2) (by omega) hz
  have h2u : ‖2 - (2 : ℂ) ^ (-z)‖ ≤ 3 := by
    calc
      ‖2 - (2 : ℂ) ^ (-z)‖ ≤ ‖(2 : ℂ)‖ + ‖(2 : ℂ) ^ (-z)‖ := norm_sub_le _ _
      _ ≤ 2 + 1 := by linarith
      _ = 3 := by norm_num
  have h1u : ‖1 - (2 : ℂ) ^ (-z)‖ ≤ min 2 (‖z‖ * Real.log 2) := by
    simpa using norm_one_sub_cpow_neg_le (p := 2) (by omega) hz
  have hprod1 : 2 * ‖(2 : ℂ) ^ (-z)‖ * ‖2 - (2 : ℂ) ^ (-z)‖ ≤ 6 := by
    nlinarith [norm_nonneg ((2 : ℂ) ^ (-z)), norm_nonneg (2 - (2 : ℂ) ^ (-z))]
  rw [h2]
  have : 2 * ‖(2 : ℂ) ^ (-z)‖ * ‖2 - (2 : ℂ) ^ (-z)‖ * ‖1 - (2 : ℂ) ^ (-z)‖ ≤
      6 * min 2 (‖z‖ * Real.log 2) :=
    mul_le_mul hprod1 h1u (norm_nonneg _) (by norm_num)
  linarith

private lemma sum_inv_sq_le (K : ℕ) (hK : 2 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 7 / 4 - 1 / (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base =>
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc]
    norm_num
  | succ k hk ih =>
    have hstep : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hstep, Finset.sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hdiff : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      rw [div_sub_div _ _ hk_pos.ne' hk1_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private lemma sum_odd_prime_bound (s : Finset ℕ) :
    (∑ p ∈ s, if Nat.Prime p ∧ 2 < p then (4 : ℝ) / ((p : ℝ) - 1) ^ 2 else 0) ≤ 7 / 4 := by
  rw [← Finset.sum_filter]
  set s' := s.filter (fun p => Nat.Prime p ∧ 2 < p)
  have hodd : ∀ p ∈ s', Odd p := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).2
    exact hmem.1.odd_of_ne_two (by omega)
  have hrew : ∀ p ∈ s', (4 : ℝ) / ((p : ℝ) - 1) ^ 2 = (1 : ℝ) / ((p / 2 : ℕ) : ℝ) ^ 2 := by
    intro p hp
    rcases hodd p hp with ⟨k, hk⟩
    have hdiv : p / 2 = k := by omega
    have hsub : (p : ℝ) - 1 = 2 * (k : ℝ) := by
      rw [hk]
      push_cast
      ring
    rw [hdiv, hsub]
    ring
  rw [Finset.sum_congr rfl hrew]
  have hinj : Set.InjOn (fun p : ℕ => p / 2) (s' : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    rcases hodd a ha with ⟨ka, hka⟩
    rcases hodd b hb with ⟨kb, hkb⟩
    omega
  rw [← Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) hinj]
  set K := max 2 (s'.sup (fun p : ℕ => p / 2))
  have hsub_Icc : s'.image (fun p : ℕ => p / 2) ⊆ Finset.Icc 1 K := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    have hgt : 2 < p := (Finset.mem_filter.mp hp).2.2
    have hle_sup : p / 2 ≤ s'.sup (fun q : ℕ => q / 2) := Finset.le_sup (f := fun q : ℕ => q / 2) hp
    simp only [Finset.mem_Icc]
    constructor
    · omega
    · exact le_trans hle_sup (le_max_right _ _)
  have hsum_le : ∑ k ∈ s'.image (fun p : ℕ => p / 2), (1 : ℝ) / (k : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc (fun _ _ _ => by positivity)
  have hK : 2 ≤ K := le_max_left _ _
  have hIcc := sum_inv_sq_le K hK
  have hK_nn : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
  linarith

private lemma exp_seven_fourths_le_six : Real.exp (7 / 4 : ℝ) ≤ 6 := by
  have h1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : (Real.exp (7 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 7 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
  have h3 : (Real.exp 1) ^ 7 < (2.72 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  have h4 : (2.72 : ℝ) ^ 7 < (6 : ℝ) ^ 4 := by norm_num
  have hpow : (Real.exp (7 / 4 : ℝ)) ^ 4 < (6 : ℝ) ^ 4 := by linarith
  exact (lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow).le

private lemma summable_A_sub_one_odd (P : ℕ → Prop) [DecidablePred P] {z : ℂ} (hz : 0 ≤ z.re) :
    Summable (fun p : ℕ => if Nat.Prime p ∧ 2 < p ∧ P p then A p z - 1 else 0) := by
  have hbase : Summable (fun p : ℕ => (16 : ℝ) * (1 / (p : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 16
  refine Summable.of_norm_bounded hbase (fun p => ?_)
  split_ifs with h
  · have hp3 : 3 ≤ p := by omega
    have h1 := norm_A_sub_one_le hp3 hz
    have h2 : 4 / ((p : ℝ) - 1) ^ 2 ≤ 16 * (1 / (p : ℝ) ^ 2) := by
      have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hden1 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by positivity
      have hden2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      rw [mul_one_div, div_le_div_iff₀ hden1 hden2]
      nlinarith
    exact le_trans h1 h2
  · simp only [norm_zero]
    positivity

private lemma multipliable_A_odd (P : ℕ → Prop) [DecidablePred P] {z : ℂ} (hz : 0 ≤ z.re) :
    Multipliable (fun p : ℕ => if Nat.Prime p ∧ 2 < p ∧ P p then A p z else 1) := by
  have hm := Complex.multipliable_one_add_of_summable (summable_A_sub_one_odd P hz)
  have heq : (fun p : ℕ => 1 + if Nat.Prime p ∧ 2 < p ∧ P p then A p z - 1 else 0) =
      (fun p : ℕ => if Nat.Prime p ∧ 2 < p ∧ P p then A p z else 1) := by
    funext p
    split_ifs <;> ring
  rwa [heq] at hm

private lemma norm_tprod_A_odd_le (P : ℕ → Prop) [DecidablePred P] {z : ℂ} (hz : 0 ≤ z.re) :
    ‖∏' p : ℕ, if Nat.Prime p ∧ 2 < p ∧ P p then A p z else 1‖ ≤ 6 := by
  have ht := (multipliable_A_odd P hz).hasProd.norm.tendsto_prod_nat
  refine le_of_tendsto' ht (fun n => ?_)
  have hterm : ∀ p ∈ Finset.range n,
      ‖if Nat.Prime p ∧ 2 < p ∧ P p then A p z else 1‖ ≤
        Real.exp (if Nat.Prime p ∧ 2 < p then (4 : ℝ) / ((p : ℝ) - 1) ^ 2 else 0) := by
    intro p _
    by_cases h : Nat.Prime p ∧ 2 < p ∧ P p
    · simp only [h.1, h.2.1, h.2.2, and_self, ↓reduceIte]
      exact le_trans (norm_A_le (by omega) hz)
        (by simpa [add_comm] using Real.add_one_le_exp (4 / ((p : ℝ) - 1) ^ 2))
    · simp only [h, ↓reduceIte, norm_one]
      have hnn : 0 ≤ if Nat.Prime p ∧ 2 < p then (4 : ℝ) / ((p : ℝ) - 1) ^ 2 else 0 := by
        split_ifs <;> positivity
      simpa using Real.exp_le_exp.mpr hnn
  calc
    ∏ p ∈ Finset.range n, ‖if Nat.Prime p ∧ 2 < p ∧ P p then A p z else 1‖
        ≤ ∏ p ∈ Finset.range n,
            Real.exp (if Nat.Prime p ∧ 2 < p then (4 : ℝ) / ((p : ℝ) - 1) ^ 2 else 0) :=
          real_prod_le_prod (fun _ _ => norm_nonneg _) hterm
    _ = Real.exp (∑ p ∈ Finset.range n,
          if Nat.Prime p ∧ 2 < p then (4 : ℝ) / ((p : ℝ) - 1) ^ 2 else 0) :=
          (Real.exp_sum _ _).symm
    _ ≤ Real.exp (7 / 4 : ℝ) := Real.exp_le_exp.mpr (sum_odd_prime_bound _)
    _ ≤ 6 := exp_seven_fourths_le_six

private lemma hasProd_of_ne_one_subset {f : ℕ → ℂ} {s : Finset ℕ}
    (h : ∀ x, x ∉ s → f x = 1) : HasProd f (∏ x ∈ s, f x) := by
  rw [HasProd]
  refine tendsto_atTop_of_eventually_const (i₀ := s) (fun t ht => ?_)
  exact (Finset.prod_subset ht (fun x _ hx => h x hx)).symm

private lemma tprod_split {f g : ℕ → ℂ} {s : Finset ℕ} (hg : Multipliable g)
    (h_out : ∀ x, x ∉ s → f x = g x) (h_in : ∀ x ∈ s, g x = 1) :
    (∏' x, f x) = (∏ x ∈ s, f x) * (∏' x, g x) := by
  let f₁ : ℕ → ℂ := fun x => if x ∈ s then f x else 1
  have h1 : HasProd f₁ (∏ x ∈ s, f x) := by
    have hprod := hasProd_of_ne_one_subset (f := f₁) (s := s) (fun x hx => by simp [f₁, hx])
    have hval : ∏ x ∈ s, f₁ x = ∏ x ∈ s, f x :=
      Finset.prod_congr rfl (fun x hx => by simp [f₁, hx])
    rwa [hval] at hprod
  have hmul : HasProd (fun x => f₁ x * g x) ((∏ x ∈ s, f x) * (∏' x, g x)) :=
    h1.mul hg.hasProd
  have heq : (fun x => f₁ x * g x) = f := by
    funext x
    by_cases hx : x ∈ s
    · simp [f₁, hx, h_in x hx]
    · simp [f₁, hx, h_out x hx]
  rw [heq] at hmul
  exact hmul.tprod_eq

private lemma norm_E_one_le {z : ℂ} (hz : 0 ≤ z.re) : ‖E 1 z‖ ≤ 18 := by
  have hE1 : E 1 z = ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ 1 then A p z else 1 := by
    unfold E
    simp
  rw [hE1]
  have hsplit := tprod_split
    (f := fun p : ℕ => if Nat.Prime p ∧ ¬ p ∣ 1 then A p z else 1)
    (g := fun p : ℕ => if Nat.Prime p ∧ 2 < p ∧ True then A p z else 1)
    (s := {2})
    (multipliable_A_odd (fun _ => True) hz)
    (fun x hx => by
      have hx2 : x ≠ 2 := by simpa using hx
      have hiff : (Nat.Prime x ∧ ¬ x ∣ 1) ↔ (Nat.Prime x ∧ 2 < x ∧ True) := by
        constructor
        · rintro ⟨hp, _⟩
          have := hp.two_le
          exact ⟨hp, by omega, trivial⟩
        · rintro ⟨hp, _, _⟩
          exact ⟨hp, hp.not_dvd_one⟩
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl))
    (fun x hx => by
      have hx2 : x = 2 := by simpa using hx
      simp [hx2])
  rw [hsplit]
  have h2 : (∏ x ∈ ({2} : Finset ℕ), if Nat.Prime x ∧ ¬ x ∣ 1 then A x z else 1) = A 2 z := by
    simp [Nat.prime_two]
  rw [h2, norm_mul]
  have hA2 := norm_A_two_le hz
  have htail := norm_tprod_A_odd_le (fun _ => True) hz
  nlinarith [norm_nonneg (A 2 z),
    norm_nonneg (∏' p : ℕ, if Nat.Prime p ∧ 2 < p ∧ True then A p z else 1)]

private lemma prod_primes_pos {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    0 < ∏ p ∈ s, p :=
  Finset.prod_pos (fun p hp => (hs p hp).pos)

private lemma cardFactors_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    ArithmeticFunction.cardFactors (∏ p ∈ s, p) = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have ha_p : Nat.Prime a := hs a (Finset.mem_insert_self _ _)
    have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    rw [ArithmeticFunction.cardFactors_mul ha_p.ne_zero (prod_primes_pos hs_p).ne',
      ArithmeticFunction.cardFactors_apply_prime ha_p, ih hs_p]
    omega

private lemma prime_not_dvd_prod_primes {s : Finset ℕ} {q : ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (hq : Nat.Prime q) (hqs : q ∉ s) :
    ¬ q ∣ ∏ p ∈ s, p := by
  induction s using Finset.induction_on with
  | empty => exact hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqs_dvd
    · have heq : q = a := (Nat.prime_dvd_prime_iff_eq hq (hs a (Finset.mem_insert_self _ _))).mp hqa
      exact hqs (heq ▸ Finset.mem_insert_self _ _)
    · exact ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
        (fun h => hqs (Finset.mem_insert_of_mem h)) hqs_dvd

private lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : Nat.Prime a := hs a (Finset.mem_insert_self _ _)
    have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      ha_p.coprime_iff_not_dvd.mpr (prime_not_dvd_prod_primes hs_p ha_p ha)
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_p.squarefree, ih hs_p⟩

private lemma prod_primes_dvd_of_subset {N : ℕ} {s : Finset ℕ} (hs : s ⊆ N.primeFactors) :
    (∏ p ∈ s, p) ∣ N := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_mem : a ∈ N.primeFactors := hs (Finset.mem_insert_self _ _)
    have ha_p : Nat.Prime a := Nat.prime_of_mem_primeFactors ha_mem
    have ha_dvd : a ∣ N := Nat.dvd_of_mem_primeFactors ha_mem
    have hs_sub : s ⊆ N.primeFactors := Finset.Subset.trans (Finset.subset_insert _ _) hs
    have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hs_sub hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      ha_p.coprime_iff_not_dvd.mpr (prime_not_dvd_prod_primes hs_p ha_p ha)
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd (ih hs_sub)

private lemma cpow_nat_prod (s : Finset ℕ) (w : ℂ) :
    ((∏ p ∈ s, p : ℕ) : ℂ) ^ w = ∏ p ∈ s, (p : ℂ) ^ w := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul]
    have hmul : ((a : ℂ) * ((∏ p ∈ s, p : ℕ) : ℂ)) ^ w =
        (a : ℂ) ^ w * ((∏ p ∈ s, p : ℕ) : ℂ) ^ w := by
      have h1 : (a : ℂ) = ((a : ℝ) : ℂ) := by norm_cast
      have h2 : ((∏ p ∈ s, p : ℕ) : ℂ) = (((∏ p ∈ s, p : ℕ) : ℝ) : ℂ) := by norm_cast
      rw [h1, h2, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    rw [hmul, ih]

private lemma Delta_eq_zero_of_two_dvd_not_four_dvd {q : ℕ} (h2 : 2 ∣ q) (h4 : ¬ 4 ∣ q) :
    Delta q = 0 := by
  rcases h2 with ⟨k, rfl⟩
  have hk2 : ¬ 2 ∣ k := by
    intro h
    rcases h with ⟨m, rfl⟩
    exact h4 ⟨m, by ring⟩
  have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr hk2
  have hmul := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  have hmu2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have h2k : 2 ∣ 2 * k := dvd_mul_right 2 k
  unfold Delta
  have hdiv2 : 2 * k / 2 = k := Nat.mul_div_cancel_left k (by decide : 0 < 2)
  simp only [h2k, ↓reduceIte, hdiv2, hmul, hmu2]
  push_cast
  ring

private lemma Delta_one : Delta 1 = 1 := by
  unfold Delta
  have h2 : ¬ (2 ∣ 1) := by omega
  simp only [h2, ↓reduceIte]
  simp

private lemma Delta_two : Delta 2 = 0 :=
  Delta_eq_zero_of_two_dvd_not_four_dvd (dvd_refl 2) (by omega)

private lemma Delta_prod_odd {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p ∧ 2 < p) :
    Delta (∏ p ∈ s, p) = (-1 : ℂ) ^ s.card := by
  have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp => (hs p hp).1
  have h2_not_mem : 2 ∉ s := fun h => by have := (hs 2 h).2; omega
  have h2_not_dvd : ¬ 2 ∣ ∏ p ∈ s, p := prime_not_dvd_prod_primes hs_p Nat.prime_two h2_not_mem
  have hsq : Squarefree (∏ p ∈ s, p) := squarefree_prod_primes hs_p
  unfold Delta
  simp only [h2_not_dvd, ↓reduceIte, ArithmeticFunction.moebius_apply_of_squarefree hsq,
    cardFactors_prod_primes hs_p]
  simp

private lemma Delta_four_mul_prod_odd {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p ∧ 2 < p) :
    Delta (4 * ∏ p ∈ s, p) = -((-1 : ℂ) ^ s.card) := by
  have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp => (hs p hp).1
  have h2_not_mem : 2 ∉ s := fun h => by have := (hs 2 h).2; omega
  have h2_not_dvd : ¬ 2 ∣ ∏ p ∈ s, p := prime_not_dvd_prod_primes hs_p Nat.prime_two h2_not_mem
  have hsq_m : Squarefree (∏ p ∈ s, p) := squarefree_prod_primes hs_p
  have hnot_sq : ¬ Squarefree (4 * ∏ p ∈ s, p) := by
    rw [Nat.squarefree_iff_prime_squarefree]
    push Not
    exact ⟨2, Nat.prime_two, ⟨∏ p ∈ s, p, by ring⟩⟩
  have hcop : Nat.Coprime 2 (∏ p ∈ s, p) := Nat.prime_two.coprime_iff_not_dvd.mpr h2_not_dvd
  have hmul := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
  have hmu2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have hdiv : (4 * ∏ p ∈ s, p) / 2 = 2 * ∏ p ∈ s, p := by omega
  have h2dvd : 2 ∣ 4 * ∏ p ∈ s, p := ⟨2 * ∏ p ∈ s, p, by ring⟩
  unfold Delta
  simp only [h2dvd, ↓reduceIte, hdiv,
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq,
    hmul, hmu2, ArithmeticFunction.moebius_apply_of_squarefree hsq_m,
    cardFactors_prod_primes hs_p]
  simp

private lemma E_prod_odd {N : ℕ} (hN : 2 ≤ N) {s : Finset ℕ}
    (hs : s ⊆ N.primeFactors.filter (fun p => 2 < p)) {z : ℂ} (hz : 0 ≤ z.re) :
    E (∏ p ∈ s, p) z =
      (∏ p ∈ s, B p z) * A 2 z *
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p) \ s, A p z) * Todd N z := by
  set P_odd := N.primeFactors.filter (fun p => 2 < p)
  have hs_odd : ∀ p ∈ s, Nat.Prime p ∧ 2 < p := by
    intro p hp
    have hm := Finset.mem_filter.mp (hs hp)
    exact ⟨Nat.prime_of_mem_primeFactors hm.1, hm.2⟩
  have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp => (hs_odd p hp).1
  have hpf : (∏ p ∈ s, p).primeFactors = s := Nat.primeFactors_prod hs_p
  unfold E
  rw [hpf]
  have h2_not_s : 2 ∉ s := fun h => by have := (hs_odd 2 h).2; omega
  have h2_not_diff : 2 ∉ P_odd \ s := by
    intro h
    have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2
    omega
  have hsplit := tprod_split
    (f := fun p : ℕ => if Nat.Prime p ∧ ¬ p ∣ ∏ q ∈ s, q then A p z else 1)
    (g := fun p : ℕ => if Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ N then A p z else 1)
    (s := insert 2 (P_odd \ s))
    (multipliable_A_odd (fun p => ¬ p ∣ N) hz)
    (fun x hx => by
      have hx2 : x ≠ 2 := fun h => hx (h ▸ Finset.mem_insert_self _ _)
      have hx_diff : x ∉ P_odd \ s := fun h => hx (Finset.mem_insert_of_mem h)
      have hiff : (Nat.Prime x ∧ ¬ x ∣ ∏ q ∈ s, q) ↔ (Nat.Prime x ∧ 2 < x ∧ ¬ x ∣ N) := by
        constructor
        · rintro ⟨hxp, hxdvd⟩
          have hxgt : 2 < x := by have := hxp.two_le; omega
          refine ⟨hxp, hxgt, ?_⟩
          intro hxN
          have hxP : x ∈ P_odd := Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hxp, hxN, by omega⟩, hxgt⟩
          have hxs : x ∉ s := fun hmem => hxdvd (Finset.dvd_prod_of_mem _ hmem)
          exact hx_diff (Finset.mem_sdiff.mpr ⟨hxP, hxs⟩)
        · rintro ⟨hxp, _, hxN⟩
          refine ⟨hxp, ?_⟩
          have hxs : x ∉ s := fun hmem =>
            hxN (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hs hmem)).1)
          exact prime_not_dvd_prod_primes hs_p hxp hxs
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl))
    (fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx_diff
      · simp
      · have hxN : x ∣ N := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx_diff).1).1
        simp [hxN])
  rw [hsplit, Finset.prod_insert h2_not_diff]
  have h2_cond : Nat.Prime 2 ∧ ¬ 2 ∣ ∏ q ∈ s, q :=
    ⟨Nat.prime_two, prime_not_dvd_prod_primes hs_p Nat.prime_two h2_not_s⟩
  have h2_val : (if Nat.Prime 2 ∧ ¬ 2 ∣ ∏ q ∈ s, q then A 2 z else 1) = A 2 z := by
    simp [h2_cond]
  have hdiff_val :
      (∏ x ∈ P_odd \ s, if Nat.Prime x ∧ ¬ x ∣ ∏ q ∈ s, q then A x z else 1) =
        ∏ x ∈ P_odd \ s, A x z := by
    refine Finset.prod_congr rfl (fun x hx => ?_)
    have hxP := Finset.mem_sdiff.mp hx
    have hxp : Nat.Prime x := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hxP.1).1
    have hcond : Nat.Prime x ∧ ¬ x ∣ ∏ q ∈ s, q := ⟨hxp, prime_not_dvd_prod_primes hs_p hxp hxP.2⟩
    simp [hcond]
  rw [h2_val, hdiff_val]
  unfold Todd
  ring

private lemma E_four_mul_prod_odd {N : ℕ} (hN : 2 ≤ N) {s : Finset ℕ}
    (hs : s ⊆ N.primeFactors.filter (fun p => 2 < p)) {z : ℂ} (hz : 0 ≤ z.re) :
    E (4 * ∏ p ∈ s, p) z =
      B 2 z * (∏ p ∈ s, B p z) *
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p) \ s, A p z) * Todd N z := by
  set P_odd := N.primeFactors.filter (fun p => 2 < p)
  have hs_odd : ∀ p ∈ s, Nat.Prime p ∧ 2 < p := by
    intro p hp
    have hm := Finset.mem_filter.mp (hs hp)
    exact ⟨Nat.prime_of_mem_primeFactors hm.1, hm.2⟩
  have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp => (hs_odd p hp).1
  have h2_not_s : 2 ∉ s := fun h => by have := (hs_odd 2 h).2; omega
  have hpf4 : (4 : ℕ).primeFactors = {2} := by
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this, Nat.primeFactors_pow 2 (by omega), Nat.prime_two.primeFactors]
  have hpf : (4 * ∏ p ∈ s, p).primeFactors = insert 2 s := by
    rw [Nat.primeFactors_mul (by omega) (prod_primes_pos hs_p).ne', hpf4, Nat.primeFactors_prod hs_p]
    ext x
    simp
  unfold E
  rw [hpf, Finset.prod_insert h2_not_s]
  have hsplit := tprod_split
    (f := fun p : ℕ => if Nat.Prime p ∧ ¬ p ∣ 4 * ∏ q ∈ s, q then A p z else 1)
    (g := fun p : ℕ => if Nat.Prime p ∧ 2 < p ∧ ¬ p ∣ N then A p z else 1)
    (s := P_odd \ s)
    (multipliable_A_odd (fun p => ¬ p ∣ N) hz)
    (fun x hx => by
      have hiff : (Nat.Prime x ∧ ¬ x ∣ 4 * ∏ q ∈ s, q) ↔ (Nat.Prime x ∧ 2 < x ∧ ¬ x ∣ N) := by
        constructor
        · rintro ⟨hxp, hxdvd⟩
          have hx2 : x ≠ 2 := fun h => hxdvd (h ▸ ⟨2 * ∏ q ∈ s, q, by ring⟩)
          have hxgt : 2 < x := by have := hxp.two_le; omega
          refine ⟨hxp, hxgt, ?_⟩
          intro hxN
          have hxP : x ∈ P_odd := Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hxp, hxN, by omega⟩, hxgt⟩
          have hxs : x ∉ s := fun hmem =>
            hxdvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hmem) 4)
          exact hx (Finset.mem_sdiff.mpr ⟨hxP, hxs⟩)
        · rintro ⟨hxp, hxgt, hxN⟩
          refine ⟨hxp, ?_⟩
          intro hdvd
          rcases hxp.dvd_mul.mp hdvd with h4 | hm
          · have h2x : x ∣ 2 := by
              have : (4 : ℕ) = 2 * 2 := by norm_num
              rw [this] at h4
              exact (hxp.dvd_mul.mp h4).elim id id
            have := Nat.le_of_dvd (by omega) h2x
            omega
          · have hxs : x ∉ s := fun hmem =>
              hxN (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (hs hmem)).1)
            exact prime_not_dvd_prod_primes hs_p hxp hxs hm
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl))
    (fun x hx => by
      have hxN : x ∣ N := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
      simp [hxN])
  rw [hsplit]
  have hdiff_val :
      (∏ x ∈ P_odd \ s, if Nat.Prime x ∧ ¬ x ∣ 4 * ∏ q ∈ s, q then A x z else 1) =
        ∏ x ∈ P_odd \ s, A x z := by
    refine Finset.prod_congr rfl (fun x hx => ?_)
    have hxP := Finset.mem_sdiff.mp hx
    have hxm := Finset.mem_filter.mp hxP.1
    have hxp : Nat.Prime x := Nat.prime_of_mem_primeFactors hxm.1
    have hxgt : 2 < x := hxm.2
    have hnot_dvd : ¬ x ∣ 4 * ∏ q ∈ s, q := by
      intro hdvd
      rcases hxp.dvd_mul.mp hdvd with h4 | hm
      · have h2x : x ∣ 2 := by
          have : (4 : ℕ) = 2 * 2 := by norm_num
          rw [this] at h4
          exact (hxp.dvd_mul.mp h4).elim id id
        have := Nat.le_of_dvd (by omega) h2x
        omega
      · exact prime_not_dvd_prod_primes hs_p hxp hxP.2 hm
    have hcond : Nat.Prime x ∧ ¬ x ∣ 4 * ∏ q ∈ s, q := ⟨hxp, hnot_dvd⟩
    simp [hcond]
  rw [hdiff_val]
  unfold Todd
  ring

private lemma sum_divisors_eq_euler_prod {N : ℕ} (hN : 2 ≤ N) (z : ℂ) (hz : 0 ≤ z.re) :
    ∑ q ∈ N.divisors, Delta q * (q : ℂ) ^ (-z) * E q z =
      Todd N z * (if 4 ∣ N then A 2 z - (4 : ℂ) ^ (-z) * B 2 z else A 2 z) *
        ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (A p z - (p : ℂ) ^ (-z) * B p z) := by
  set P_odd := N.primeFactors.filter (fun p => 2 < p)
  let f : ℕ → ℂ := fun q => Delta q * (q : ℂ) ^ (-z) * E q z
  let S1 : Finset ℕ := P_odd.powerset.image (fun s => ∏ p ∈ s, p)
  let S2 : Finset ℕ := if 4 ∣ N then P_odd.powerset.image (fun s => 4 * ∏ p ∈ s, p) else ∅
  have hS1_sub : S1 ⊆ N.divisors := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
    have hs' : s ⊆ N.primeFactors :=
      Finset.Subset.trans (Finset.mem_powerset.mp hs) (Finset.filter_subset _ _)
    exact Nat.mem_divisors.mpr ⟨prod_primes_dvd_of_subset hs', by omega⟩
  have hS2_sub : S2 ⊆ N.divisors := by
    intro q hq
    by_cases h4 : 4 ∣ N
    · simp only [S2, h4, ↓reduceIte] at hq
      rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
      have hs_odd : s ⊆ P_odd := Finset.mem_powerset.mp hs
      have hs' : s ⊆ N.primeFactors := Finset.Subset.trans hs_odd (Finset.filter_subset _ _)
      have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (hs' hp)
      have h2_not_s : 2 ∉ s := fun h => by have := (Finset.mem_filter.mp (hs_odd h)).2; omega
      have h2_not_dvd : ¬ 2 ∣ ∏ p ∈ s, p := prime_not_dvd_prod_primes hs_p Nat.prime_two h2_not_s
      have hcop : Nat.Coprime 4 (∏ p ∈ s, p) := by
        have hcop2 : Nat.Coprime 2 (∏ p ∈ s, p) := Nat.prime_two.coprime_iff_not_dvd.mpr h2_not_dvd
        simpa [show (4 : ℕ) = 2 * 2 by norm_num] using hcop2.mul_left hcop2
      exact Nat.mem_divisors.mpr ⟨hcop.mul_dvd_of_dvd_of_dvd h4 (prod_primes_dvd_of_subset hs'), by omega⟩
    · simp only [S2, h4, ↓reduceIte, Finset.notMem_empty] at hq
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rcases Finset.mem_image.mp hq1 with ⟨s, hs, rfl⟩
    have hs_odd : s ⊆ P_odd := Finset.mem_powerset.mp hs
    have hs_p : ∀ p ∈ s, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hs_odd hp)).1
    have h2_not_s : 2 ∉ s := fun h => by have := (Finset.mem_filter.mp (hs_odd h)).2; omega
    have h2_not_dvd : ¬ 2 ∣ ∏ p ∈ s, p := prime_not_dvd_prod_primes hs_p Nat.prime_two h2_not_s
    by_cases h4 : 4 ∣ N
    · simp only [S2, h4, ↓reduceIte] at hq2
      rcases Finset.mem_image.mp hq2 with ⟨t, _, ht⟩
      have h2_dvd : 2 ∣ ∏ p ∈ s, p := ⟨2 * ∏ p ∈ t, p, by omega⟩
      exact h2_not_dvd h2_dvd
    · simp only [S2, h4, ↓reduceIte, Finset.notMem_empty] at hq2
  have hzero_out : ∀ q ∈ N.divisors, q ∉ S1 ∪ S2 → f q = 0 := by
    intro q hq hnot
    suffices hD : Delta q = 0 by simp [f, hD]
    by_contra hD
    have hqN : q ∣ N := (Nat.mem_divisors.mp hq).1
    by_cases h2q : 2 ∣ q
    · by_cases h4q : 4 ∣ q
      · have h4N : 4 ∣ N := dvd_trans h4q hqN
        rcases h4q with ⟨k, rfl⟩
        have hnot_sq : ¬ Squarefree (4 * k) := by
          rw [Nat.squarefree_iff_prime_squarefree]
          push Not
          exact ⟨2, Nat.prime_two, ⟨k, by ring⟩⟩
        have hmu4k : ArithmeticFunction.moebius (4 * k) = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sq
        have hdiv2 : (4 * k) / 2 = 2 * k := by omega
        have hmu2k : ArithmeticFunction.moebius (2 * k) ≠ 0 := by
          intro hz0
          apply hD
          unfold Delta
          simp only [hmu4k, h2q, ↓reduceIte, hdiv2, hz0]
          simp
        have hsq2k : Squarefree (2 * k) := by
          by_contra hns
          exact hmu2k (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns)
        have hk2 : ¬ 2 ∣ k := by
          intro h2k
          rcases h2k with ⟨m, rfl⟩
          exact ((Nat.squarefree_iff_prime_squarefree.mp hsq2k) 2 Nat.prime_two) ⟨m, by ring⟩
        have hsqk : Squarefree k := hsq2k.squarefree_of_dvd (dvd_mul_left k 2)
        have hsub_P : k.primeFactors ⊆ P_odd := by
          intro p hp
          have hpm := Nat.mem_primeFactors.mp hp
          have hp2 : p ≠ 2 := fun h => hk2 (h ▸ hpm.2.1)
          have hpgt : 2 < p := by have := hpm.1.two_le; omega
          exact Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr
              ⟨hpm.1, dvd_trans hpm.2.1 (dvd_trans (dvd_mul_left k 4) hqN), by omega⟩, hpgt⟩
        have hmemS2 : 4 * k ∈ S2 := by
          simp only [S2, h4N, ↓reduceIte]
          exact Finset.mem_image.mpr ⟨k.primeFactors, Finset.mem_powerset.mpr hsub_P,
            by rw [Nat.prod_primeFactors_of_squarefree hsqk]⟩
        exact hnot (Finset.mem_union_right _ hmemS2)
      · exact hD (Delta_eq_zero_of_two_dvd_not_four_dvd h2q h4q)
    · have hmuq : ArithmeticFunction.moebius q ≠ 0 := by
        intro hz0
        apply hD
        unfold Delta
        simp only [h2q, ↓reduceIte, hz0]
        simp
      have hsqq : Squarefree q := by
        by_contra hns
        exact hmuq (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns)
      have hsub_P : q.primeFactors ⊆ P_odd := by
        intro p hp
        have hpm := Nat.mem_primeFactors.mp hp
        have hp2 : p ≠ 2 := fun h => h2q (h ▸ hpm.2.1)
        have hpgt : 2 < p := by have := hpm.1.two_le; omega
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hpm.1, dvd_trans hpm.2.1 hqN, by omega⟩, hpgt⟩
      have hmemS1 : q ∈ S1 :=
        Finset.mem_image.mpr ⟨q.primeFactors, Finset.mem_powerset.mpr hsub_P,
          Nat.prod_primeFactors_of_squarefree hsqq⟩
      exact hnot (Finset.mem_union_left _ hmemS1)
  have hsum_split : ∑ q ∈ N.divisors, f q = (∑ q ∈ S1, f q) + (∑ q ∈ S2, f q) := by
    rw [← Finset.sum_union hdisj]
    exact (Finset.sum_subset (Finset.union_subset hS1_sub hS2_sub) hzero_out).symm
  have hinj1 : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (P_odd.powerset : Set (Finset ℕ)) := by
    intro s1 hs1 s2 hs2 heq
    have h1 : ∀ p ∈ s1, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp hs1 hp)).1
    have h2 : ∀ p ∈ s2, Nat.Prime p := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_powerset.mp hs2 hp)).1
    have := congrArg Nat.primeFactors heq
    rwa [Nat.primeFactors_prod h1, Nat.primeFactors_prod h2] at this
  have hsum1 : ∑ q ∈ S1, f q = ∑ s ∈ P_odd.powerset, f (∏ p ∈ s, p) :=
    Finset.sum_image hinj1
  have hsum2 : ∑ q ∈ S2, f q =
      ∑ s ∈ P_odd.powerset, if 4 ∣ N then f (4 * ∏ p ∈ s, p) else 0 := by
    by_cases h4 : 4 ∣ N
    · simp only [S2, h4, ↓reduceIte]
      have hinj2 : Set.InjOn (fun s : Finset ℕ => 4 * ∏ p ∈ s, p) (P_odd.powerset : Set (Finset ℕ)) := by
        intro s1 hs1 s2 hs2 heq
        dsimp only at heq
        exact hinj1 hs1 hs2 (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) heq)
      exact Finset.sum_image hinj2
    · simp [S2, h4]
  rw [hsum_split, hsum1, hsum2, ← Finset.sum_add_distrib]
  have hterm : ∀ s ∈ P_odd.powerset,
      f (∏ p ∈ s, p) + (if 4 ∣ N then f (4 * ∏ p ∈ s, p) else 0) =
        Todd N z * (if 4 ∣ N then A 2 z - (4 : ℂ) ^ (-z) * B 2 z else A 2 z) *
          ((∏ p ∈ s, -((p : ℂ) ^ (-z) * B p z)) * (∏ p ∈ P_odd \ s, A p z)) := by
    intro s hs
    have hs_sub : s ⊆ P_odd := Finset.mem_powerset.mp hs
    have hs_odd : ∀ p ∈ s, Nat.Prime p ∧ 2 < p := by
      intro p hp
      have hm := Finset.mem_filter.mp (hs_sub hp)
      exact ⟨Nat.prime_of_mem_primeFactors hm.1, hm.2⟩
    have hf1 : f (∏ p ∈ s, p) =
        Todd N z * A 2 z *
          ((∏ p ∈ s, -((p : ℂ) ^ (-z) * B p z)) * (∏ p ∈ P_odd \ s, A p z)) := by
      dsimp only [f]
      rw [Delta_prod_odd hs_odd, cpow_nat_prod, E_prod_odd hN hs_sub hz]
      rw [Finset.prod_neg, Finset.prod_mul_distrib]
      ring
    by_cases h4 : 4 ∣ N
    · simp only [h4, ↓reduceIte]
      have h4cpow : ((4 * ∏ p ∈ s, p : ℕ) : ℂ) ^ (-z) =
          (4 : ℂ) ^ (-z) * ∏ p ∈ s, (p : ℂ) ^ (-z) := by
        rw [Nat.cast_mul, ← cpow_nat_prod]
        have h1 : ((4 : ℕ) : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
        have h2 : ((∏ p ∈ s, p : ℕ) : ℂ) = (((∏ p ∈ s, p : ℕ) : ℝ) : ℂ) := by norm_cast
        have h3 := Complex.mul_cpow_ofReal_nonneg (a := (4 : ℝ)) (b := ((∏ p ∈ s, p : ℕ) : ℝ))
          (by norm_num) (Nat.cast_nonneg _) (-z)
        simpa [h1, h2] using h3
      have hf2 : f (4 * ∏ p ∈ s, p) =
          Todd N z * (-((4 : ℂ) ^ (-z) * B 2 z)) *
            ((∏ p ∈ s, -((p : ℂ) ^ (-z) * B p z)) * (∏ p ∈ P_odd \ s, A p z)) := by
        dsimp only [f]
        rw [Delta_four_mul_prod_odd hs_odd, h4cpow, E_four_mul_prod_odd hN hs_sub hz]
        rw [Finset.prod_neg, Finset.prod_mul_distrib]
        ring
      rw [hf1, hf2]
      ring
    · simp only [h4, ↓reduceIte, add_zero, hf1]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rw [show (∏ p ∈ P_odd, (A p z - (p : ℂ) ^ (-z) * B p z)) =
      ∏ p ∈ P_odd, (-((p : ℂ) ^ (-z) * B p z) + A p z) by
        refine Finset.prod_congr rfl (fun p _ => by ring)]
  exact (Finset.prod_add (fun p : ℕ => -((p : ℂ) ^ (-z) * B p z)) (fun p : ℕ => A p z) P_odd).symm

private lemma sum_filter_ge_three_eq {N : ℕ} (hN : 2 ≤ N) (z : ℂ) :
    ∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), Delta q * (q : ℂ) ^ (-z) * E q z =
      (∑ q ∈ N.divisors, Delta q * (q : ℂ) ^ (-z) * E q z) - E 1 z := by
  let f : ℕ → ℂ := fun q => Delta q * (q : ℂ) ^ (-z) * E q z
  have hpart := Finset.sum_filter_add_sum_filter_not N.divisors (fun q => 3 ≤ q) f
  have hsmall : ∑ q ∈ N.divisors.filter (fun q => ¬ 3 ≤ q), f q = E 1 z := by
    have h1_mem : 1 ∈ N.divisors.filter (fun q => ¬ 3 ≤ q) := by
      simp [Nat.mem_divisors, show N ≠ 0 by omega]
    rw [Finset.sum_eq_single 1]
    · simp [f, Delta_one]
    · intro q hq hq1
      have hqm := Finset.mem_filter.mp hq
      have hq_pos : 0 < q := Nat.pos_of_mem_divisors hqm.1
      have hq2 : q = 2 := by omega
      subst hq2
      simp [f, Delta_two]
    · intro habs
      exact absurd h1_mem habs
  rw [hsmall] at hpart
  exact eq_sub_of_add_eq hpart

private lemma second_branch_bound {N : ℕ} (hN : 2 ≤ N) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖∑ q ∈ N.divisors.filter (fun q => 3 ≤ q), Delta q * (q : ℂ) ^ (-z) * E q z‖ ≤
      18 + 18 * (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) *
        ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ)) := by
  set P_odd := N.primeFactors.filter (fun p => 2 < p)
  rw [sum_filter_ge_three_eq hN z]
  have hE1 : ‖E 1 z‖ ≤ 18 := norm_E_one_le hz
  have hSall : ‖∑ q ∈ N.divisors, Delta q * (q : ℂ) ^ (-z) * E q z‖ ≤
      18 * (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) *
        ∏ p ∈ P_odd, ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ)) := by
    rw [sum_divisors_eq_euler_prod hN z hz, norm_mul, norm_mul, norm_prod]
    have hTodd : ‖Todd N z‖ ≤ 6 := norm_tprod_A_odd_le (fun p => ¬ p ∣ N) hz
    have hF2 : ‖if 4 ∣ N then A 2 z - (4 : ℂ) ^ (-z) * B 2 z else A 2 z‖ ≤
        3 * (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) := by
      split_ifs with h4
      · exact norm_A_two_sub_four_cpow_mul_B_two_le hz
      · simpa using norm_A_two_le hz
    have hprod : ∏ p ∈ P_odd, ‖A p z - (p : ℂ) ^ (-z) * B p z‖ ≤
        ∏ p ∈ P_odd, ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ)) := by
      refine real_prod_le_prod (fun _ _ => norm_nonneg _) (fun p hp => ?_)
      have hgt : 2 < p := (Finset.mem_filter.mp hp).2
      exact norm_A_sub_cpow_mul_B_le (by omega) hz
    have hF2_rhs_nn : 0 ≤ 3 * (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) := by
      split_ifs
      · have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hmin2 : 0 ≤ min 2 (‖z‖ * Real.log 2) := le_min (by norm_num) (by positivity)
        positivity
      · norm_num
    have hmul1 : ‖Todd N z‖ * ‖if 4 ∣ N then A 2 z - (4 : ℂ) ^ (-z) * B 2 z else A 2 z‖ ≤
        6 * (3 * (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1)) :=
      mul_le_mul hTodd hF2 (norm_nonneg _) (by norm_num)
    have hmul2 := mul_le_mul hmul1 hprod
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
    calc
      ‖Todd N z‖ * ‖if 4 ∣ N then A 2 z - (4 : ℂ) ^ (-z) * B 2 z else A 2 z‖ *
          ∏ p ∈ P_odd, ‖A p z - (p : ℂ) ^ (-z) * B p z‖
          ≤ 6 * (3 * (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1)) *
              ∏ p ∈ P_odd, ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ)) := hmul2
      _ = 18 * (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) *
            ∏ p ∈ P_odd, ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ)) := by ring
  calc
    ‖(∑ q ∈ N.divisors, Delta q * (q : ℂ) ^ (-z) * E q z) - E 1 z‖
        ≤ ‖∑ q ∈ N.divisors, Delta q * (q : ℂ) ^ (-z) * E q z‖ + ‖E 1 z‖ := norm_sub_le _ _
    _ = ‖E 1 z‖ + ‖∑ q ∈ N.divisors, Delta q * (q : ℂ) ^ (-z) * E q z‖ := add_comm _ _
    _ ≤ 18 + 18 * (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) *
          ∏ p ∈ P_odd, ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ)) := by
        exact add_le_add hE1 hSall

private lemma totient_div_sqrt_eq_prod {N : ℕ} (hN : N ≠ 0) :
    (N.totient : ℝ) / Real.sqrt (N : ℝ) =
      ∏ p ∈ N.primeFactors,
        (((p : ℝ) - 1) * (p : ℝ) ^ (N.factorization p - 1)) /
          (Real.sqrt (p : ℝ)) ^ (N.factorization p) := by
  have htot : (N.totient : ℝ) =
      ∏ p ∈ N.primeFactors, ((p : ℝ) - 1) * (p : ℝ) ^ (N.factorization p - 1) := by
    rw [Nat.totient_eq_prod_factorization hN, Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_one, mul_comm]
  have hNprod : (N : ℝ) = ∏ p ∈ N.primeFactors, (p : ℝ) ^ (N.factorization p) := by
    have hnat : N = ∏ p ∈ N.primeFactors, p ^ (N.factorization p) := by
      have h1 := Nat.prod_factorization_pow_eq_self hN
      rw [Finsupp.prod, Nat.support_factorization] at h1
      exact h1.symm
    conv_lhs => rw [hnat]
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl (fun p _ => Nat.cast_pow p _)
  have hsqrt : Real.sqrt (N : ℝ) =
      ∏ p ∈ N.primeFactors, (Real.sqrt (p : ℝ)) ^ (N.factorization p) := by
    rw [hNprod, Real.sqrt_prod _ (fun _ _ => by positivity)]
    refine Finset.prod_congr rfl (fun p _ => real_sqrt_pow (Nat.cast_nonneg p) _)
  rw [htot, hsqrt, ← Finset.prod_div_distrib]

private lemma prime_factor_ge {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    ((p : ℝ) - 1) / Real.sqrt (p : ℝ) ≤
      (((p : ℝ) - 1) * (p : ℝ) ^ (k - 1)) / (Real.sqrt (p : ℝ)) ^ k := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsq_ge1 : 1 ≤ Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ p))
  have hpow : (p : ℝ) ^ (k - 1) = (Real.sqrt (p : ℝ)) ^ (2 * (k - 1)) := by
    rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
  rw [hpow, div_le_div_iff₀ hsq_pos (pow_pos hsq_pos k)]
  have hexp : 2 * (k - 1) + 1 = k + (k - 1) := by omega
  have hrew : (Real.sqrt (p : ℝ)) ^ (2 * (k - 1)) * Real.sqrt (p : ℝ) =
      (Real.sqrt (p : ℝ)) ^ k * (Real.sqrt (p : ℝ)) ^ (k - 1) := by
    rw [← pow_succ, hexp, pow_add]
  have hp1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have h1le : 1 ≤ (Real.sqrt (p : ℝ)) ^ (k - 1) := one_le_pow₀ hsq_ge1
  calc
    ((p : ℝ) - 1) * (Real.sqrt (p : ℝ)) ^ k
        ≤ ((p : ℝ) - 1) * ((Real.sqrt (p : ℝ)) ^ k * (Real.sqrt (p : ℝ)) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pow_nonneg hsq_pos.le k) h1le) hp1_nn
    _ = ((p : ℝ) - 1) * (Real.sqrt (p : ℝ)) ^ (2 * (k - 1)) * Real.sqrt (p : ℝ) := by
          rw [← hrew]; ring

private lemma prime_factor_ge_of_two_le {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) :
    ((p : ℝ) - 1) ≤
      (((p : ℝ) - 1) * (p : ℝ) ^ (k - 1)) / (Real.sqrt (p : ℝ)) ^ k := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsq_ge1 : 1 ≤ Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ p))
  have hpow : (p : ℝ) ^ (k - 1) = (Real.sqrt (p : ℝ)) ^ (2 * (k - 1)) := by
    rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
  rw [hpow, le_div_iff₀ (pow_pos hsq_pos k)]
  have hp1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hle_pow : (Real.sqrt (p : ℝ)) ^ k ≤ (Real.sqrt (p : ℝ)) ^ (2 * (k - 1)) :=
    pow_le_pow_right₀ hsq_ge1 (by omega)
  exact mul_le_mul_of_nonneg_left hle_pow hp1_nn

private noncomputable def rFactor (p : ℕ) : ℝ :=
  if p = 3 then 2 * Real.sqrt 3
  else if p = 5 then (3 / 4) * Real.sqrt 5
  else if p = 7 then (4 / 9) * Real.sqrt 7
  else 1

private lemma one_le_rFactor (p : ℕ) : 1 ≤ rFactor p := by
  unfold rFactor
  split_ifs
  · have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  · have hsq : (4 / 3 : ℝ) ^ 2 ≤ (Real.sqrt 5) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have h43 : (4 / 3 : ℝ) ≤ Real.sqrt 5 :=
      le_of_sq_le_sq hsq (Real.sqrt_nonneg 5)
    linarith
  · have hsq : (9 / 4 : ℝ) ^ 2 ≤ (Real.sqrt 7) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    have h94 : (9 / 4 : ℝ) ≤ Real.sqrt 7 :=
      le_of_sq_le_sq hsq (Real.sqrt_nonneg 7)
    linarith
  · exact le_rfl

private lemma odd_prime_factor_ge_one {p : ℕ} (hp : 3 ≤ p) :
    1 ≤ ((p : ℝ) - 1) / Real.sqrt (p : ℝ) := by
  have hp_r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
  rw [one_le_div hsq_pos]
  have hsq : (Real.sqrt (p : ℝ)) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]
    nlinarith
  exact le_of_sq_le_sq hsq (by linarith)

private lemma odd_prime_ratio_bound {p : ℕ} (hp : Nat.Prime p) (hgt : 2 < p) :
    2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) ≤ rFactor p * (((p : ℝ) - 1) / Real.sqrt (p : ℝ)) := by
  unfold rFactor
  by_cases h3 : p = 3
  · subst h3
    simp only [↓reduceIte]
    have hne : Real.sqrt (3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    norm_num
  · by_cases h5 : p = 5
    · subst h5
      simp only [show (5 : ℕ) ≠ 3 by decide, ↓reduceIte]
      have hne : Real.sqrt (5 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]
      norm_num
    · by_cases h7 : p = 7
      · subst h7
        simp only [show (7 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 5 by decide, ↓reduceIte]
        have hne : Real.sqrt (7 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hne]
        norm_num
      · simp only [h3, h5, h7, ↓reduceIte, one_mul]
        have hp11 : 11 ≤ p := by
          by_contra hlt
          push Not at hlt
          interval_cases p
          · exact h3 rfl
          · exact absurd hp (by decide)
          · exact h5 rfl
          · exact absurd hp (by decide)
          · exact h7 rfl
          · exact absurd hp (by decide)
          · exact absurd hp (by decide)
          · exact absurd hp (by decide)
        have hp_r : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp11
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
        rw [div_le_div_iff₀ hp1_pos hsq_pos]
        have hsq_ineq : (2 * ((p : ℝ) + 1) * Real.sqrt (p : ℝ)) ^ 2 ≤ (((p : ℝ) - 1) * ((p : ℝ) - 1)) ^ 2 := by
          have h1 : (2 * ((p : ℝ) + 1) * Real.sqrt (p : ℝ)) ^ 2 = 4 * ((p : ℝ) + 1) ^ 2 * (p : ℝ) := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]
            ring
          rw [h1]
          set t : ℝ := (p : ℝ) - 11
          have ht : 0 ≤ t := by linarith
          have hp_eq : (p : ℝ) = t + 11 := by ring
          rw [hp_eq]
          nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
        exact le_of_sq_le_sq hsq_ineq (by nlinarith)

private lemma prod_rFactor_le (S : Finset ℕ) :
    ∏ p ∈ S, rFactor p ≤ (2 / 3 : ℝ) * Real.sqrt 105 := by
  have h1 : ∏ p ∈ S, rFactor p = ∏ p ∈ S ∩ ({3, 5, 7} : Finset ℕ), rFactor p := by
    refine (Finset.prod_subset Finset.inter_subset_left (fun p hpS hp => ?_)).symm
    have hnot : p ∉ ({3, 5, 7} : Finset ℕ) := fun h => hp (Finset.mem_inter.mpr ⟨hpS, h⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp [rFactor, hnot.1, hnot.2.1, hnot.2.2]
  have h2 : ∏ p ∈ S ∩ ({3, 5, 7} : Finset ℕ), rFactor p ≤
      ∏ p ∈ ({3, 5, 7} : Finset ℕ), rFactor p :=
    real_prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
      (fun p _ => le_trans zero_le_one (one_le_rFactor p))
      (fun p _ _ => one_le_rFactor p)
  have h3 : ∏ p ∈ ({3, 5, 7} : Finset ℕ), rFactor p = (2 / 3 : ℝ) * Real.sqrt 105 := by
    have h35 : (3 : ℕ) ∉ ({5, 7} : Finset ℕ) := by decide
    have h57 : (5 : ℕ) ∉ ({7} : Finset ℕ) := by decide
    rw [Finset.prod_insert h35, Finset.prod_insert h57, Finset.prod_singleton]
    simp only [rFactor, ↓reduceIte, show (5 : ℕ) ≠ 3 by decide, show (7 : ℕ) ≠ 3 by decide,
      show (7 : ℕ) ≠ 5 by decide]
    have h105 : Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 7 = Real.sqrt 105 := by
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
      norm_num
    linarith [show (2 * Real.sqrt 3) * ((3 / 4) * Real.sqrt 5) * ((4 / 9) * Real.sqrt 7) =
      (2 / 3) * (Real.sqrt 3 * Real.sqrt 5 * Real.sqrt 7) by ring]
  linarith

private lemma first_branch_from_second {N : ℕ} (hN : 2 ≤ N) :
    18 + 18 * (if 4 ∣ N then (4 : ℝ) else 1) *
        ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), (2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) ≤
      528 * (N.totient : ℝ) / Real.sqrt (N : ℝ) := by
  have hN0 : N ≠ 0 := by omega
  set P_odd := N.primeFactors.filter (fun p => 2 < p)
  let h : ℕ → ℝ := fun p =>
    (((p : ℝ) - 1) * (p : ℝ) ^ (N.factorization p - 1)) /
      (Real.sqrt (p : ℝ)) ^ (N.factorization p)
  let g2 : ℝ := if 2 ∣ N then h 2 else 1
  have htot_split : (N.totient : ℝ) / Real.sqrt (N : ℝ) = g2 * ∏ p ∈ P_odd, h p := by
    rw [totient_div_sqrt_eq_prod hN0]
    have h2_not_P : 2 ∉ P_odd := by
      intro hm
      exact (lt_irrefl 2) (Finset.mem_filter.mp hm).2
    by_cases h2N : 2 ∣ N
    · have h2_mem : 2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2N, hN0⟩
      have hpf_eq : N.primeFactors = insert 2 P_odd := by
        ext p
        simp only [Finset.mem_insert, P_odd, Finset.mem_filter]
        constructor
        · intro hp
          by_cases hp2 : p = 2
          · exact Or.inl hp2
          · have := (Nat.prime_of_mem_primeFactors hp).two_le
            exact Or.inr ⟨hp, by omega⟩
        · rintro (rfl | ⟨hp, _⟩)
          · exact h2_mem
          · exact hp
      rw [hpf_eq, Finset.prod_insert h2_not_P]
      simp [g2, h2N, h]
    · have hpf_eq : N.primeFactors = P_odd := by
        ext p
        simp only [P_odd, Finset.mem_filter, iff_self_and]
        intro hp
        have hp2 : p ≠ 2 := fun heq => h2N (heq ▸ Nat.dvd_of_mem_primeFactors hp)
        have := (Nat.prime_of_mem_primeFactors hp).two_le
        omega
      rw [hpf_eq]
      simp [g2, h2N, h]
  have h2_lb : 1 / Real.sqrt 2 ≤ g2 := by
    by_cases h2N : 2 ∣ N
    · simp only [g2, h2N, ↓reduceIte, h]
      have hk1 : 1 ≤ N.factorization 2 := by
        have hpos : 0 < N.factorization 2 :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_two hN0 h2N
        omega
      have hle := prime_factor_ge (p := 2) (k := N.factorization 2) (by omega) hk1
      calc
        1 / Real.sqrt 2 = (((2 : ℕ) : ℝ) - 1) / Real.sqrt ((2 : ℕ) : ℝ) := by norm_num
        _ ≤ h 2 := hle
    · simp only [g2, h2N, ↓reduceIte]
      have hsq2 : 1 ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr hsq2
  have hc2_le : (if 4 ∣ N then (4 : ℝ) else 1) ≤ 4 * g2 := by
    by_cases h4N : 4 ∣ N
    · have h2N : 2 ∣ N := dvd_trans (by decide : 2 ∣ 4) h4N
      simp only [h4N, g2, h2N, ↓reduceIte]
      have hk2 : 2 ≤ N.factorization 2 := by
        have h4eq : (2 : ℕ) ^ 2 ∣ N := by simpa using h4N
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN0).mp h4eq
      have hle := prime_factor_ge_of_two_le (p := 2) (k := N.factorization 2) (by omega) hk2
      have hge1 : (1 : ℝ) ≤ h 2 := by
        have h21 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
        dsimp only [h]
        linarith
      linarith
    · simp only [h4N, ↓reduceIte]
      have hsq2 : Real.sqrt 2 ≤ 4 := by
        have : (Real.sqrt 2) ^ 2 ≤ (4 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq this (by norm_num)
      have h1 : 1 ≤ 4 * (1 / Real.sqrt 2) := by
        rw [mul_one_div, one_le_div (Real.sqrt_pos.mpr (by norm_num))]
        exact hsq2
      linarith
  have hodd_ge1 : ∀ p ∈ P_odd, 1 ≤ h p := by
    intro p hp
    have hpm := Finset.mem_filter.mp hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpm.1
    have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hpm.1
    have hk1 : 1 ≤ N.factorization p := by
      have := Nat.Prime.factorization_pos_of_dvd hpp hN0 hpdvd
      omega
    exact le_trans (odd_prime_factor_ge_one (by omega)) (prime_factor_ge (by omega) hk1)
  have hprod_ge1 : 1 ≤ ∏ p ∈ P_odd, h p := real_one_le_prod hodd_ge1
  have htot_lb : 1 / Real.sqrt 2 ≤ (N.totient : ℝ) / Real.sqrt (N : ℝ) := by
    rw [htot_split]
    have hg2_nn : 0 ≤ g2 := le_trans (by positivity) h2_lb
    nlinarith
  have hprod_le :
      ∏ p ∈ P_odd, (2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) ≤
        (2 / 3 : ℝ) * Real.sqrt 105 * ∏ p ∈ P_odd, h p := by
    have hstep : ∏ p ∈ P_odd, (2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) ≤
        ∏ p ∈ P_odd, (rFactor p * h p) := by
      refine real_prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
      · have hgt : 2 < p := (Finset.mem_filter.mp hp).2
        have hp_r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      · have hpm := Finset.mem_filter.mp hp
        have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpm.1
        have hpdvd : p ∣ N := Nat.dvd_of_mem_primeFactors hpm.1
        have hk1 : 1 ≤ N.factorization p := by
          have := Nat.Prime.factorization_pos_of_dvd hpp hN0 hpdvd
          omega
        have hr_nn : 0 ≤ rFactor p := le_trans zero_le_one (one_le_rFactor p)
        exact le_trans (odd_prime_ratio_bound hpp hpm.2)
          (mul_le_mul_of_nonneg_left (prime_factor_ge (by omega) hk1) hr_nn)
    rw [Finset.prod_mul_distrib] at hstep
    exact le_trans hstep (mul_le_mul_of_nonneg_right (prod_rFactor_le P_odd) (by linarith))
  have h18_term : (18 : ℝ) ≤ 18 * Real.sqrt 2 * ((N.totient : ℝ) / Real.sqrt (N : ℝ)) := by
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have : 1 ≤ Real.sqrt 2 * ((N.totient : ℝ) / Real.sqrt (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_left htot_lb hsq2_pos.le
      rwa [mul_one_div_cancel hsq2_pos.ne'] at this
    linarith
  have hprod_term :
      18 * (if 4 ∣ N then (4 : ℝ) else 1) *
          ∏ p ∈ P_odd, (2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) ≤
        48 * Real.sqrt 105 * ((N.totient : ℝ) / Real.sqrt (N : ℝ)) := by
    have hg2_nn : 0 ≤ g2 := le_trans (by positivity) h2_lb
    have hprod_nn : 0 ≤ ∏ p ∈ P_odd, (2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) := by
      refine Finset.prod_nonneg (fun p hp => ?_)
      have hgt : 2 < p := (Finset.mem_filter.mp hp).2
      have hp_r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    have h1 := mul_le_mul hc2_le hprod_le hprod_nn (by positivity)
    have h2 : 18 * ((if 4 ∣ N then (4 : ℝ) else 1) *
        ∏ p ∈ P_odd, (2 * ((p : ℝ) + 1) / ((p : ℝ) - 1))) ≤
        18 * ((4 * g2) * ((2 / 3 : ℝ) * Real.sqrt 105 * ∏ p ∈ P_odd, h p)) := by
      linarith
    rw [htot_split]
    linarith [show 18 * ((4 * g2) * ((2 / 3 : ℝ) * Real.sqrt 105 * ∏ p ∈ P_odd, h p)) =
      48 * Real.sqrt 105 * (g2 * ∏ p ∈ P_odd, h p) by ring]
  have hconst1 : 18 * Real.sqrt 2 ≤ 26 := by
    have hsq : (18 * Real.sqrt 2) ^ 2 ≤ (26 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have hconst2 : 48 * Real.sqrt 105 ≤ 492 := by
    have hsq : (48 * Real.sqrt 105) ^ 2 ≤ (492 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have htot_nn : 0 ≤ (N.totient : ℝ) / Real.sqrt (N : ℝ) := by positivity
  have hcomb : (18 * Real.sqrt 2 + 48 * Real.sqrt 105) * ((N.totient : ℝ) / Real.sqrt (N : ℝ)) ≤
      528 * ((N.totient : ℝ) / Real.sqrt (N : ℝ)) := by
    nlinarith
  rw [mul_div_assoc]
  linarith

private lemma second_le_first {N : ℕ} (hN : 2 ≤ N) (z : ℂ) :
    18 + 18 * (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) *
        ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
          ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ)) ≤
      528 * (N.totient : ℝ) / Real.sqrt (N : ℝ) := by
  set P_odd := N.primeFactors.filter (fun p => 2 < p)
  have h2_le : (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else (1 : ℝ)) ≤
      if 4 ∣ N then (4 : ℝ) else 1 := by
    split_ifs
    · linarith [min_le_left (2 : ℝ) (‖z‖ * Real.log 2)]
    · exact le_rfl
  have hprod_le :
      ∏ p ∈ P_odd, ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ)) ≤
        ∏ p ∈ P_odd, (2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) := by
    refine real_prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
    · have hgt : 2 < p := (Finset.mem_filter.mp hp).2
      have hp_r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      have hmin : 0 ≤ min 2 (‖z‖ * Real.log (p : ℝ)) := le_min (by norm_num) (by positivity)
      positivity
    · have hgt : 2 < p := (Finset.mem_filter.mp hp).2
      have hp_r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hfac_nn : 0 ≤ ((p : ℝ) + 1) / ((p : ℝ) - 1) := by positivity
      calc
        ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ))
            ≤ ((p : ℝ) + 1) / ((p : ℝ) - 1) * 2 :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) hfac_nn
        _ = 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := by ring
  have hprod_nn : 0 ≤ ∏ p ∈ P_odd, ((p : ℝ) + 1) / ((p : ℝ) - 1) * min 2 (‖z‖ * Real.log (p : ℝ)) := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have hgt : 2 < p := (Finset.mem_filter.mp hp).2
    have hp_r : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hgt
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hmin : 0 ≤ min 2 (‖z‖ * Real.log (p : ℝ)) := le_min (by norm_num) (by positivity)
    positivity
  have h4_nn : 0 ≤ (if 4 ∣ N then (4 : ℝ) else 1) := by split_ifs <;> norm_num
  have hmul := mul_le_mul h2_le hprod_le hprod_nn h4_nn
  exact le_trans (by linarith) (first_branch_from_second hN)

end AlpogeRouteParityArithmeticAllHeightsAux

theorem Conjectures.Goldbach.AlpogeRouteParityArithmeticAllHeights : (by
  classical
  exact
    let Delta : ℕ → ℂ := fun q => (ArithmeticFunction.moebius q : ℂ) +
      if 2 ∣ q then (ArithmeticFunction.moebius (q/2) : ℂ) else 0
    let A : ℕ → ℂ → ℂ := fun p z =>
      1 - ((1 - (p : ℂ) ^ (-z)) / ((p : ℂ) - 1))^2
    let B : ℕ → ℂ → ℂ := fun p z =>
      (1 - (p : ℂ) ^ (-1+z)) * (1 - (p : ℂ) ^ (-1-z)) / (1 - 1/(p : ℂ))^2
    let E : ℕ → ℂ → ℂ := fun q z =>
      (∏ p ∈ q.primeFactors, B p z) *
      (∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then A p z else 1)
    ∀ (N : ℕ) (z : ℂ), 2 ≤ N → 0 ≤ z.re →
      ‖∑ q ∈ N.divisors.filter (fun q => 3 ≤ q),
          Delta q * (q : ℂ) ^ (-z) * E q z‖ ≤
        min (528 * (N.totient : ℝ) / Real.sqrt (N : ℝ))
          (18 + 18 * (if 4 ∣ N then 2 * min 2 (‖z‖ * Real.log 2) else 1) *
            ∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
              ((p : ℝ)+1)/((p : ℝ)-1) * min 2 (‖z‖ * Real.log (p : ℝ)))) := by
  classical
  dsimp only
  intro N z hN hz
  have h2 := AlpogeRouteParityArithmeticAllHeightsAux.second_branch_bound hN z hz
  have h1 := le_trans h2 (AlpogeRouteParityArithmeticAllHeightsAux.second_le_first hN z)
  exact le_min h1 h2

import Mathlib

open MeasureTheory Finset

private lemma sd_psi_Icc_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ≤ 6 * (N : ℝ) := by
  have h1 : ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n = Chebyshev.psi (N : ℝ) := by
    have h0 : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by ext n; simp; omega
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, h0, Finset.sum_insert (by simp),
      ArithmeticFunction.map_zero, zero_add]
  have h2 : Chebyshev.psi (N : ℝ) ≤ (Real.log 4 + 4) * (N : ℝ) :=
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  have h4 : Real.log 4 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  rw [h1]
  exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N))

private lemma sd_exp_sub_one_abs_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.exp t - 1| ≤ 2 * |t| := by
  have h0 : 0 < 1 - |t| := by linarith
  have h1 : 1 - |t| ≤ Real.exp (-|t|) := by linarith [Real.add_one_le_exp (-|t|)]
  have h2 : Real.exp (-|t|) ≤ Real.exp t := Real.exp_le_exp.mpr (neg_abs_le t)
  have h3 : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
  have h4 : Real.exp |t| = (Real.exp (-|t|))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have h5 : (Real.exp (-|t|))⁻¹ ≤ (1 - |t|)⁻¹ := inv_anti₀ h0 h1
  have h6 : (1 - |t|)⁻¹ - 1 ≤ 2 * |t| := by
    rw [inv_eq_one_div, div_sub_one h0.ne', div_le_iff₀ h0]
    nlinarith [abs_nonneg t]
  rw [abs_le]
  constructor <;> linarith

private lemma sd_exp_le_three {t : ℝ} (ht : |t| ≤ 1) : Real.exp t ≤ 3 := by
  have h1 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ((le_abs_self t).trans ht)
  linarith [Real.exp_one_lt_d9]

private noncomputable def sdP (X : ℕ) (v : ℝ) : ℝ :=
  (X : ℝ) ^ 4 / (Real.pi * (1 + ((X : ℝ) ^ 4) ^ 2 * v ^ 2))

private noncomputable def sdA (r : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * Real.exp (-r)

private noncomputable def sdB (r : ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ sdA r n then ArithmeticFunction.vonMangoldt n else 0

private noncomputable def sdD (X : ℕ) (u v w : ℝ) : ℝ :=
  let I := Finset.Icc 1 (6 * X)
  (∑ n ∈ I, ∑ m ∈ I, if sdA v n + sdA w m ≤ u then sdB v n * sdB w m else 0)
   - Real.exp w * (∑ n ∈ I, sdB v n * max 0 (u - sdA v n - 2))
   - Real.exp v * (∑ m ∈ I, sdB w m * max 0 (u - sdA w m - 2))
   + Real.exp (v + w) * (max 0 (u - 4)) ^ 2 / 2

private noncomputable def sdS (X : ℕ) (u : ℝ) : ℝ :=
  ∫ v in Set.Icc (-1 : ℝ) 1, ∫ w in Set.Icc (-1 : ℝ) 1,
    sdP X v * sdP X w * Real.exp (-(v + w) / 2) * sdD X u v w

private noncomputable def sdz (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n - 1

private noncomputable def sdT (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, sdz n * ∑ m ∈ Finset.Icc 1 (N - n), sdz m

private noncomputable def sdf (X : ℕ) (u : ℝ) : ℝ :=
  (sdT ⌊u⌋₊ - sdS X u) ^ 2 / u ^ 3

private noncomputable def sdBad (X : ℕ) : Set ℝ :=
  ⋃ k ∈ Finset.Icc X (2 * X),
    Set.Icc ((k : ℝ) - 24 / (X : ℝ) ^ 2) ((k : ℝ) + 24 / (X : ℝ) ^ 2)

private lemma sdP_nonneg (X : ℕ) (v : ℝ) : 0 ≤ sdP X v := by
  unfold sdP; positivity

private lemma sdP_le_pow4 (X : ℕ) (v : ℝ) : sdP X v ≤ (X : ℝ) ^ 4 := by
  unfold sdP
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hd : 1 ≤ Real.pi * (1 + ((X : ℝ) ^ 4) ^ 2 * v ^ 2) := by
    nlinarith [sq_nonneg ((X : ℝ) ^ 4 * v)]
  exact div_le_self (by positivity) hd

private lemma sdP_continuous (X : ℕ) : Continuous (sdP X) := by
  unfold sdP
  refine continuous_const.div ?_
    (fun v => mul_ne_zero Real.pi_ne_zero (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (sq_nonneg v)))))
  exact continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))

private lemma sdP_integral_Icc (X : ℕ) (hX : 1 ≤ X) {a : ℝ} (ha : 0 ≤ a) :
    (∫ v in Set.Icc (-a) a, sdP X v) = 2 * Real.arctan ((X : ℝ) ^ 4 * a) / Real.pi := by
  have hx0 : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hf (v : ℝ) : sdP X v = (X : ℝ) ^ 4 * (1 + ((X : ℝ) ^ 4 * v) ^ 2)⁻¹ / Real.pi := by
    unfold sdP; rw [mul_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  simp_rw [hf]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.mul_integral_comp_mul_left (f := fun y : ℝ => (1 + y ^ 2)⁻¹),
    integral_inv_one_add_sq, mul_neg, Real.arctan_neg]
  ring

private lemma sdP_integral_Icc_le_one (X : ℕ) (hX : 1 ≤ X) {a : ℝ} (ha : 0 ≤ a) :
    (∫ v in Set.Icc (-a) a, sdP X v) ≤ 1 := by
  rw [sdP_integral_Icc X hX ha, div_le_iff₀ Real.pi_pos]
  linarith [Real.arctan_lt_pi_div_two ((X : ℝ) ^ 4 * a)]

private lemma sdP_core_and_tail (X : ℕ) (hX : 3 ≤ X) :
    let d := 1 / (X : ℝ) ^ 3
    let M0 := ∫ v in Set.Icc (-d) d, sdP X v * Real.exp (-v / 2)
    0 ≤ M0 ∧ M0 ≤ 2 ∧ |1 - M0| ≤ 2 / (X : ℝ) ∧
      (∫ v in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, sdP X v) ≤ 1 / (X : ℝ) := by
  intro d M0
  have hx0 : (0 : ℝ) < X := by positivity
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d ≤ 1 := by
    dsimp only [d]
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    exact one_le_pow₀ this
  have hpi : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hcore_eq : (∫ v in Set.Icc (-d) d, sdP X v) = 2 * Real.arctan (X : ℝ) / Real.pi := by
    rw [sdP_integral_Icc X (by omega) hd0]
    congr 2
    dsimp only [d]
    rw [mul_one_div, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero 3 hx0.ne')]
  have h1_sub_core : 1 - (∫ v in Set.Icc (-d) d, sdP X v) ≤ 1 / (X : ℝ) := by
    rw [hcore_eq, one_sub_div Real.pi_ne_zero, div_le_iff₀ Real.pi_pos]
    have hinv := Real.arctan_inv_of_pos hx0
    have harctan : Real.arctan (X : ℝ)⁻¹ ≤ (X : ℝ)⁻¹ :=
      Real.arctan_le_self (inv_nonneg.mpr hx0.le)
    have h1 : Real.pi - 2 * Real.arctan (X : ℝ) ≤ 2 * (X : ℝ)⁻¹ := by linarith
    have h2 : 2 * (X : ℝ)⁻¹ ≤ 1 / (X : ℝ) * Real.pi := by
      rw [one_div]
      exact mul_le_mul_of_nonneg_left hpi (inv_nonneg.mpr hx0.le) |>.trans_eq' (by ring) |>.trans_eq (by ring)
    exact h1.trans h2
  have htail : (∫ v in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, sdP X v) ≤ 1 / (X : ℝ) := by
    have hsub : Set.Icc (-d) d ⊆ Set.Icc (-1 : ℝ) 1 := Set.Icc_subset_Icc (by linarith) hd1
    have hInt : IntegrableOn (sdP X) (Set.Icc (-1 : ℝ) 1) :=
      (sdP_continuous X).continuousOn.integrableOn_Icc
    rw [setIntegral_sdiff measurableSet_Icc hInt hsub]
    linarith [sdP_integral_Icc_le_one X (by omega) zero_le_one]
  have hd_half : d ≤ 1 / 2 := by
    dsimp only [d]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hX3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith [sq_nonneg ((X : ℝ) - 3)]
  have hexp_diff : ∀ v ∈ Set.Icc (-d) d, |Real.exp (-v / 2) - 1| ≤ d := by
    intro v hv
    have hvabs : |v| ≤ d := abs_le.mpr ⟨hv.1, hv.2⟩
    have hv2 : |-v / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    calc |Real.exp (-v / 2) - 1| ≤ 2 * |-v / 2| := sd_exp_sub_one_abs_le hv2
      _ = |v| := by rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ d := hvabs
  have hIntP : IntegrableOn (sdP X) (Set.Icc (-d) d) :=
    (sdP_continuous X).continuousOn.integrableOn_Icc
  have hIntM0 : IntegrableOn (fun v => sdP X v * Real.exp (-v / 2)) (Set.Icc (-d) d) :=
    ((sdP_continuous X).mul (Real.continuous_exp.comp (continuous_neg.div_const 2))).continuousOn.integrableOn_Icc
  have hM0_diff : |M0 - ∫ v in Set.Icc (-d) d, sdP X v| ≤ d := by
    have heq : M0 - ∫ v in Set.Icc (-d) d, sdP X v =
        ∫ v in Set.Icc (-d) d, sdP X v * (Real.exp (-v / 2) - 1) := by
      rw [← integral_sub hIntM0 hIntP]
      refine setIntegral_congr_fun measurableSet_Icc (fun v _ => by ring)
    rw [heq, ← Real.norm_eq_abs]
    calc ‖∫ v in Set.Icc (-d) d, sdP X v * (Real.exp (-v / 2) - 1)‖
        ≤ ∫ v in Set.Icc (-d) d, ‖sdP X v * (Real.exp (-v / 2) - 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v in Set.Icc (-d) d, sdP X v * d := by
          refine setIntegral_mono_on
            ((hIntM0.sub hIntP).congr_fun (fun v _ => by simp only [Pi.sub_apply]; ring) measurableSet_Icc).norm
            (hIntP.mul_const d) measurableSet_Icc (fun v hv => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sdP_nonneg X v)]
          exact mul_le_mul_of_nonneg_left (hexp_diff v hv) (sdP_nonneg X v)
      _ = (∫ v in Set.Icc (-d) d, sdP X v) * d := integral_mul_const d _
      _ ≤ 1 * d := mul_le_mul_of_nonneg_right (sdP_integral_Icc_le_one X (by omega) hd0) hd0
      _ = d := one_mul d
  have hM0_nonneg : 0 ≤ M0 :=
    setIntegral_nonneg measurableSet_Icc (fun v _ => mul_nonneg (sdP_nonneg X v) (Real.exp_pos _).le)
  have hd_le_X : d ≤ 1 / (X : ℝ) := by
    dsimp only [d]
    rw [div_le_div_iff₀ (by positivity) hx0]
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    nlinarith [sq_nonneg ((X : ℝ) - 1)]
  have h1_sub_M0 : |1 - M0| ≤ 2 / (X : ℝ) := by
    have htri : |1 - M0| ≤ |1 - ∫ v in Set.Icc (-d) d, sdP X v| + |M0 - ∫ v in Set.Icc (-d) d, sdP X v| := by
      rw [show (1 : ℝ) - M0 = (1 - ∫ v in Set.Icc (-d) d, sdP X v) - (M0 - ∫ v in Set.Icc (-d) d, sdP X v) by ring]
      exact abs_sub _ _
    have hcore_le_one := sdP_integral_Icc_le_one X (by omega) hd0
    rw [abs_of_nonneg (sub_nonneg.mpr hcore_le_one)] at htri
    calc |1 - M0|
        ≤ (1 - ∫ v in Set.Icc (-d) d, sdP X v) + |M0 - ∫ v in Set.Icc (-d) d, sdP X v| := htri
      _ ≤ 1 / (X : ℝ) + d := by gcongr
      _ ≤ 1 / (X : ℝ) + 1 / (X : ℝ) := by gcongr
      _ = 2 / (X : ℝ) := by ring
  have hM0_le_two : M0 ≤ 2 := by
    have := (abs_le.mp hM0_diff).2
    linarith [sdP_integral_Icc_le_one X (by omega) hd0]
  exact ⟨hM0_nonneg, hM0_le_two, h1_sub_M0, htail⟩

private lemma sdB_nonneg (r : ℝ) (n : ℕ) : 0 ≤ sdB r n := by
  unfold sdB
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

private lemma sdB_le_vonMangoldt (r : ℝ) (n : ℕ) : sdB r n ≤ ArithmeticFunction.vonMangoldt n := by
  unfold sdB
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

private lemma sdB_sum_le (X : ℕ) (r : ℝ) :
    ∑ n ∈ Finset.Icc 1 (6 * X), sdB r n ≤ 36 * (X : ℝ) := by
  calc ∑ n ∈ Finset.Icc 1 (6 * X), sdB r n
      ≤ ∑ n ∈ Finset.Icc 1 (6 * X), ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum (fun n _ => sdB_le_vonMangoldt r n)
    _ ≤ 6 * ((6 * X : ℕ) : ℝ) := sd_psi_Icc_le (6 * X)
    _ = 36 * (X : ℝ) := by push_cast; ring

private lemma abs_sdD_le (X : ℕ) (hX : 3 ≤ X) {u v w : ℝ}
    (hu : u ∈ Set.Icc (X : ℝ) (2 * (X : ℝ)))
    (hv : v ∈ Set.Icc (-1 : ℝ) 1) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    |sdD X u v w| ≤ 1746 * (X : ℝ) ^ 2 := by
  have hx0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hu0 : 0 ≤ u := hx0.trans hu.1
  have hv_abs : |v| ≤ 1 := abs_le.mpr hv
  have hw_abs : |w| ≤ 1 := abs_le.mpr hw
  have hBv := sdB_sum_le X v
  have hBw := sdB_sum_le X w
  have hBv0 : 0 ≤ ∑ n ∈ Finset.Icc 1 (6 * X), sdB v n :=
    Finset.sum_nonneg (fun n _ => sdB_nonneg v n)
  have hBw0 : 0 ≤ ∑ m ∈ Finset.Icc 1 (6 * X), sdB w m :=
    Finset.sum_nonneg (fun m _ => sdB_nonneg w m)
  have ht1_nonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 (6 * X), ∑ m ∈ Finset.Icc 1 (6 * X),
      if sdA v n + sdA w m ≤ u then sdB v n * sdB w m else 0 := by
    refine Finset.sum_nonneg (fun n _ => Finset.sum_nonneg (fun m _ => ?_))
    split_ifs
    · exact mul_nonneg (sdB_nonneg v n) (sdB_nonneg w m)
    · exact le_rfl
  have ht1_le : (∑ n ∈ Finset.Icc 1 (6 * X), ∑ m ∈ Finset.Icc 1 (6 * X),
      if sdA v n + sdA w m ≤ u then sdB v n * sdB w m else 0) ≤ 1296 * (X : ℝ) ^ 2 := by
    calc _ ≤ ∑ n ∈ Finset.Icc 1 (6 * X), ∑ m ∈ Finset.Icc 1 (6 * X), sdB v n * sdB w m := by
          refine Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun m _ => ?_))
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (sdB_nonneg v n) (sdB_nonneg w m)
      _ = (∑ n ∈ Finset.Icc 1 (6 * X), sdB v n) * (∑ m ∈ Finset.Icc 1 (6 * X), sdB w m) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun n _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ (36 * (X : ℝ)) * (36 * (X : ℝ)) := mul_le_mul hBv hBw hBw0 (by positivity)
      _ = 1296 * (X : ℝ) ^ 2 := by ring
  have hmax_le : ∀ r n, max 0 (u - sdA r n - 2) ≤ 2 * (X : ℝ) := by
    intro r n
    have hA : 0 ≤ sdA r n := by unfold sdA; positivity
    exact max_le (by positivity) (by linarith [hu.2])
  have ht2_nonneg : 0 ≤ Real.exp w * (∑ n ∈ Finset.Icc 1 (6 * X), sdB v n * max 0 (u - sdA v n - 2)) :=
    mul_nonneg (Real.exp_pos w).le (Finset.sum_nonneg (fun n _ => mul_nonneg (sdB_nonneg v n) (le_max_left _ _)))
  have ht2_le : Real.exp w * (∑ n ∈ Finset.Icc 1 (6 * X), sdB v n * max 0 (u - sdA v n - 2)) ≤
      216 * (X : ℝ) ^ 2 := by
    have hsum : (∑ n ∈ Finset.Icc 1 (6 * X), sdB v n * max 0 (u - sdA v n - 2)) ≤
        (36 * (X : ℝ)) * (2 * (X : ℝ)) := by
      calc _ ≤ ∑ n ∈ Finset.Icc 1 (6 * X), sdB v n * (2 * (X : ℝ)) :=
            Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left (hmax_le v n) (sdB_nonneg v n))
        _ = (∑ n ∈ Finset.Icc 1 (6 * X), sdB v n) * (2 * (X : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (36 * (X : ℝ)) * (2 * (X : ℝ)) := mul_le_mul_of_nonneg_right hBv (by positivity)
    calc Real.exp w * (∑ n ∈ Finset.Icc 1 (6 * X), sdB v n * max 0 (u - sdA v n - 2))
        ≤ 3 * ((36 * (X : ℝ)) * (2 * (X : ℝ))) :=
          mul_le_mul (sd_exp_le_three hw_abs) hsum
            (Finset.sum_nonneg (fun n _ => mul_nonneg (sdB_nonneg v n) (le_max_left _ _))) (by norm_num)
      _ = 216 * (X : ℝ) ^ 2 := by ring
  have ht3_nonneg : 0 ≤ Real.exp v * (∑ m ∈ Finset.Icc 1 (6 * X), sdB w m * max 0 (u - sdA w m - 2)) :=
    mul_nonneg (Real.exp_pos v).le (Finset.sum_nonneg (fun m _ => mul_nonneg (sdB_nonneg w m) (le_max_left _ _)))
  have ht3_le : Real.exp v * (∑ m ∈ Finset.Icc 1 (6 * X), sdB w m * max 0 (u - sdA w m - 2)) ≤
      216 * (X : ℝ) ^ 2 := by
    have hsum : (∑ m ∈ Finset.Icc 1 (6 * X), sdB w m * max 0 (u - sdA w m - 2)) ≤
        (36 * (X : ℝ)) * (2 * (X : ℝ)) := by
      calc _ ≤ ∑ m ∈ Finset.Icc 1 (6 * X), sdB w m * (2 * (X : ℝ)) :=
            Finset.sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left (hmax_le w m) (sdB_nonneg w m))
        _ = (∑ m ∈ Finset.Icc 1 (6 * X), sdB w m) * (2 * (X : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (36 * (X : ℝ)) * (2 * (X : ℝ)) := mul_le_mul_of_nonneg_right hBw (by positivity)
    calc Real.exp v * (∑ m ∈ Finset.Icc 1 (6 * X), sdB w m * max 0 (u - sdA w m - 2))
        ≤ 3 * ((36 * (X : ℝ)) * (2 * (X : ℝ))) :=
          mul_le_mul (sd_exp_le_three hv_abs) hsum
            (Finset.sum_nonneg (fun m _ => mul_nonneg (sdB_nonneg w m) (le_max_left _ _))) (by norm_num)
      _ = 216 * (X : ℝ) ^ 2 := by ring
  have ht4_nonneg : 0 ≤ Real.exp (v + w) * (max 0 (u - 4)) ^ 2 / 2 := by positivity
  have ht4_le : Real.exp (v + w) * (max 0 (u - 4)) ^ 2 / 2 ≤ 18 * (X : ℝ) ^ 2 := by
    have hexp : Real.exp (v + w) ≤ 9 := by
      rw [Real.exp_add]
      exact (mul_le_mul (sd_exp_le_three hv_abs) (sd_exp_le_three hw_abs) (Real.exp_pos w).le (by norm_num)).trans_eq (by norm_num)
    have hm : max 0 (u - 4) ≤ 2 * (X : ℝ) := max_le (by positivity) (by linarith [hu.2])
    have hm2 : (max 0 (u - 4)) ^ 2 ≤ (2 * (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) hm 2
    nlinarith [sq_nonneg (max 0 (u - 4))]
  unfold sdD
  rw [abs_le]
  constructor <;> linarith

private lemma abs_sdT_le (N : ℕ) : |sdT N| ≤ 49 * (N : ℝ) ^ 2 := by
  have hsum : ∑ n ∈ Finset.Icc 1 N, |sdz n| ≤ 7 * (N : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 N, |sdz n|
        ≤ ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n + 1) := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          unfold sdz
          calc |ArithmeticFunction.vonMangoldt n - 1|
              ≤ |ArithmeticFunction.vonMangoldt n| + |(-1 : ℝ)| := abs_add_le _ _
            _ = ArithmeticFunction.vonMangoldt n + 1 := by
                rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_neg, abs_one]
      _ = (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) + ∑ _ ∈ Finset.Icc 1 N, (1 : ℝ) :=
          Finset.sum_add_distrib
      _ ≤ 6 * (N : ℝ) + (N : ℝ) := by
          gcongr
          · exact sd_psi_Icc_le N
          · simp
      _ = 7 * (N : ℝ) := by ring
  unfold sdT
  calc |∑ n ∈ Finset.Icc 1 N, sdz n * ∑ m ∈ Finset.Icc 1 (N - n), sdz m|
      ≤ ∑ n ∈ Finset.Icc 1 N, |sdz n * ∑ m ∈ Finset.Icc 1 (N - n), sdz m| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ Finset.Icc 1 N, |sdz n| * |∑ m ∈ Finset.Icc 1 (N - n), sdz m| := by
        refine Finset.sum_congr rfl (fun n _ => abs_mul _ _)
    _ ≤ ∑ n ∈ Finset.Icc 1 N, |sdz n| * (7 * (N : ℝ)) := by
        refine Finset.sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        calc |∑ m ∈ Finset.Icc 1 (N - n), sdz m|
            ≤ ∑ m ∈ Finset.Icc 1 (N - n), |sdz m| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Finset.Icc 1 N, |sdz m| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le N n))
                (fun _ _ _ => abs_nonneg _)
          _ ≤ 7 * (N : ℝ) := hsum
    _ = (∑ n ∈ Finset.Icc 1 N, |sdz n|) * (7 * (N : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (7 * (N : ℝ)) * (7 * (N : ℝ)) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = 49 * (N : ℝ) ^ 2 := by ring

private lemma sd_integrand_stronglyMeasurable {α : Type*} [MeasurableSpace α] (X : ℕ)
    {fu fv fw : α → ℝ} (hu : Measurable fu) (hv : Measurable fv) (hw : Measurable fw) :
    StronglyMeasurable (fun x =>
      sdP X (fv x) * sdP X (fw x) * Real.exp (-(fv x + fw x) / 2) * sdD X (fu x) (fv x) (fw x)) := by
  refine Measurable.stronglyMeasurable ?_
  have m_Pv : Measurable (fun x => sdP X (fv x)) := (sdP_continuous X).measurable.comp hv
  have m_Pw : Measurable (fun x => sdP X (fw x)) := (sdP_continuous X).measurable.comp hw
  have m_exp : Measurable (fun x => Real.exp (-(fv x + fw x) / 2)) :=
    Real.continuous_exp.measurable.comp (((hv.add hw).neg).div_const 2)
  have m_Av : ∀ n, Measurable (fun x => sdA (fv x) n) := fun n =>
    measurable_const.mul (Real.continuous_exp.measurable.comp hv.neg)
  have m_Aw : ∀ m, Measurable (fun x => sdA (fw x) m) := fun m =>
    measurable_const.mul (Real.continuous_exp.measurable.comp hw.neg)
  have m_Bv : ∀ n, Measurable (fun x => sdB (fv x) n) := fun n =>
    Measurable.ite (measurableSet_le measurable_const (m_Av n)) measurable_const measurable_const
  have m_Bw : ∀ m, Measurable (fun x => sdB (fw x) m) := fun m =>
    Measurable.ite (measurableSet_le measurable_const (m_Aw m)) measurable_const measurable_const
  have m_D : Measurable (fun x => sdD X (fu x) (fv x) (fw x)) := by
    unfold sdD
    refine (((Finset.measurable_sum _ fun n _ => Finset.measurable_sum _ fun m _ =>
      Measurable.ite (measurableSet_le ((m_Av n).add (m_Aw m)) hu)
        ((m_Bv n).mul (m_Bw m)) measurable_const).sub ?_).sub ?_).add ?_
    · exact (Real.continuous_exp.measurable.comp hw).mul
        (Finset.measurable_sum _ fun n _ => (m_Bv n).mul
          (measurable_const.max ((hu.sub (m_Av n)).sub measurable_const)))
    · exact (Real.continuous_exp.measurable.comp hv).mul
        (Finset.measurable_sum _ fun m _ => (m_Bw m).mul
          (measurable_const.max ((hu.sub (m_Aw m)).sub measurable_const)))
    · exact ((Real.continuous_exp.measurable.comp (hv.add hw)).mul
        ((measurable_const.max (hu.sub measurable_const)).pow_const 2)).div_const 2
  exact ((m_Pv.mul m_Pw).mul m_exp).mul m_D

private lemma sd_inner_integrableOn (X : ℕ) (hX : 3 ≤ X) {u : ℝ}
    (hu : u ∈ Set.Icc (X : ℝ) (2 * (X : ℝ))) {v : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    IntegrableOn (fun w => sdP X v * sdP X w * Real.exp (-(v + w) / 2) * sdD X u v w)
      (Set.Icc (-1 : ℝ) 1) := by
  have hsm := sd_integrand_stronglyMeasurable X (fu := fun _ => u) (fv := fun _ => v) (fw := id)
    measurable_const measurable_const measurable_id
  refine IntegrableOn.of_bound measure_Icc_lt_top hsm.aestronglyMeasurable
    ((X : ℝ) ^ 4 * (X : ℝ) ^ 4 * 3 * (1746 * (X : ℝ) ^ 2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (sdP_nonneg X v), abs_of_nonneg (sdP_nonneg X w),
    abs_of_nonneg (Real.exp_pos _).le]
  have hv1 : |v| ≤ 1 := abs_le.mpr hv
  have hw1 : |w| ≤ 1 := abs_le.mpr hw
  have hvw : |-(v + w) / 2| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le v w]
  exact mul_le_mul
    (mul_le_mul (mul_le_mul (sdP_le_pow4 X v) (sdP_le_pow4 X w) (sdP_nonneg X w) (by positivity))
      (sd_exp_le_three hvw) (Real.exp_pos _).le (by positivity))
    (abs_sdD_le X hX hu hv hw) (abs_nonneg _) (by positivity)

private lemma sd_outer_integrableOn (X : ℕ) (hX : 3 ≤ X) {u : ℝ}
    (hu : u ∈ Set.Icc (X : ℝ) (2 * (X : ℝ))) :
    IntegrableOn (fun v => ∫ w in Set.Icc (-1 : ℝ) 1,
      sdP X v * sdP X w * Real.exp (-(v + w) / 2) * sdD X u v w) (Set.Icc (-1 : ℝ) 1) := by
  have hsm : StronglyMeasurable (fun v => ∫ w in Set.Icc (-1 : ℝ) 1,
      sdP X v * sdP X w * Real.exp (-(v + w) / 2) * sdD X u v w) := by
    have h1 := sd_integrand_stronglyMeasurable X
      (fu := fun _ : ℝ × ℝ => u) (fv := Prod.fst) (fw := Prod.snd)
      measurable_const measurable_fst measurable_snd
    exact h1.integral_prod_right'
  refine IntegrableOn.of_bound measure_Icc_lt_top hsm.aestronglyMeasurable
    ((X : ℝ) ^ 4 * (5238 * (X : ℝ) ^ 2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  have h_in : ∀ w ∈ Set.Icc (-1 : ℝ) 1,
      ‖sdP X v * sdP X w * Real.exp (-(v + w) / 2) * sdD X u v w‖ ≤
        sdP X w * ((X : ℝ) ^ 4 * (5238 * (X : ℝ) ^ 2)) := by
    intro w hw
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (sdP_nonneg X v), abs_of_nonneg (sdP_nonneg X w),
      abs_of_nonneg (Real.exp_pos _).le]
    have hv1 : |v| ≤ 1 := abs_le.mpr hv
    have hw1 : |w| ≤ 1 := abs_le.mpr hw
    have hvw : |-(v + w) / 2| ≤ 1 := by
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le v w]
    calc sdP X v * sdP X w * Real.exp (-(v + w) / 2) * |sdD X u v w|
        ≤ (X : ℝ) ^ 4 * sdP X w * 3 * (1746 * (X : ℝ) ^ 2) :=
          mul_le_mul
            (mul_le_mul
              (mul_le_mul_of_nonneg_right (sdP_le_pow4 X v) (sdP_nonneg X w))
              (sd_exp_le_three hvw) (Real.exp_pos _).le (mul_nonneg (by positivity) (sdP_nonneg X w)))
            (abs_sdD_le X hX hu hv hw) (abs_nonneg _) (mul_nonneg (mul_nonneg (by positivity) (sdP_nonneg X w)) (by norm_num))
      _ = sdP X w * ((X : ℝ) ^ 4 * (5238 * (X : ℝ) ^ 2)) := by ring
  have hIntP : IntegrableOn (sdP X) (Set.Icc (-1 : ℝ) 1) :=
    (sdP_continuous X).continuousOn.integrableOn_Icc
  calc ‖∫ w in Set.Icc (-1 : ℝ) 1, sdP X v * sdP X w * Real.exp (-(v + w) / 2) * sdD X u v w‖
      ≤ ∫ w in Set.Icc (-1 : ℝ) 1, ‖sdP X v * sdP X w * Real.exp (-(v + w) / 2) * sdD X u v w‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w in Set.Icc (-1 : ℝ) 1, sdP X w * ((X : ℝ) ^ 4 * (5238 * (X : ℝ) ^ 2)) := by
        refine setIntegral_mono_on (sd_inner_integrableOn X hX hu hv).norm
          (hIntP.mul_const _) measurableSet_Icc h_in
    _ = (∫ w in Set.Icc (-1 : ℝ) 1, sdP X w) * ((X : ℝ) ^ 4 * (5238 * (X : ℝ) ^ 2)) :=
        integral_mul_const _ _
    _ ≤ 1 * ((X : ℝ) ^ 4 * (5238 * (X : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (sdP_integral_Icc_le_one X (by omega) zero_le_one) (by positivity)
    _ = (X : ℝ) ^ 4 * (5238 * (X : ℝ) ^ 2) := one_mul _

private lemma abs_sdS_le (X : ℕ) (hX : 3 ≤ X) {u : ℝ} (hu : u ∈ Set.Icc (X : ℝ) (2 * (X : ℝ))) :
    |sdS X u| ≤ 5238 * (X : ℝ) ^ 2 := by
  have hIntP : IntegrableOn (sdP X) (Set.Icc (-1 : ℝ) 1) :=
    (sdP_continuous X).continuousOn.integrableOn_Icc
  have h_in : ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      ‖∫ w in Set.Icc (-1 : ℝ) 1, sdP X v * sdP X w * Real.exp (-(v + w) / 2) * sdD X u v w‖ ≤
        sdP X v * (5238 * (X : ℝ) ^ 2) := by
    intro v hv
    have h_w : ∀ w ∈ Set.Icc (-1 : ℝ) 1,
        ‖sdP X v * sdP X w * Real.exp (-(v + w) / 2) * sdD X u v w‖ ≤
          sdP X w * (sdP X v * (5238 * (X : ℝ) ^ 2)) := by
      intro w hw
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (sdP_nonneg X v), abs_of_nonneg (sdP_nonneg X w),
        abs_of_nonneg (Real.exp_pos _).le]
      have hv1 : |v| ≤ 1 := abs_le.mpr hv
      have hw1 : |w| ≤ 1 := abs_le.mpr hw
      have hvw : |-(v + w) / 2| ≤ 1 := by
        rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_add_le v w]
      calc sdP X v * sdP X w * Real.exp (-(v + w) / 2) * |sdD X u v w|
          ≤ sdP X v * sdP X w * 3 * (1746 * (X : ℝ) ^ 2) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (sd_exp_le_three hvw) (mul_nonneg (sdP_nonneg X v) (sdP_nonneg X w)))
              (abs_sdD_le X hX hu hv hw) (abs_nonneg _)
              (mul_nonneg (mul_nonneg (sdP_nonneg X v) (sdP_nonneg X w)) (by norm_num))
        _ = sdP X w * (sdP X v * (5238 * (X : ℝ) ^ 2)) := by ring
    calc ‖∫ w in Set.Icc (-1 : ℝ) 1, sdP X v * sdP X w * Real.exp (-(v + w) / 2) * sdD X u v w‖
        ≤ ∫ w in Set.Icc (-1 : ℝ) 1, ‖sdP X v * sdP X w * Real.exp (-(v + w) / 2) * sdD X u v w‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w in Set.Icc (-1 : ℝ) 1, sdP X w * (sdP X v * (5238 * (X : ℝ) ^ 2)) :=
          setIntegral_mono_on (sd_inner_integrableOn X hX hu hv).norm
            (hIntP.mul_const _) measurableSet_Icc h_w
      _ = (∫ w in Set.Icc (-1 : ℝ) 1, sdP X w) * (sdP X v * (5238 * (X : ℝ) ^ 2)) :=
          integral_mul_const _ _
      _ ≤ 1 * (sdP X v * (5238 * (X : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (sdP_integral_Icc_le_one X (by omega) zero_le_one)
            (mul_nonneg (sdP_nonneg X v) (by positivity))
      _ = sdP X v * (5238 * (X : ℝ) ^ 2) := one_mul _
  unfold sdS
  rw [← Real.norm_eq_abs]
  calc ‖∫ v in Set.Icc (-1 : ℝ) 1, ∫ w in Set.Icc (-1 : ℝ) 1,
        sdP X v * sdP X w * Real.exp (-(v + w) / 2) * sdD X u v w‖
      ≤ ∫ v in Set.Icc (-1 : ℝ) 1, ‖∫ w in Set.Icc (-1 : ℝ) 1,
          sdP X v * sdP X w * Real.exp (-(v + w) / 2) * sdD X u v w‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ v in Set.Icc (-1 : ℝ) 1, sdP X v * (5238 * (X : ℝ) ^ 2) :=
        setIntegral_mono_on (sd_outer_integrableOn X hX hu).norm
          (hIntP.mul_const _) measurableSet_Icc h_in
    _ = (∫ v in Set.Icc (-1 : ℝ) 1, sdP X v) * (5238 * (X : ℝ) ^ 2) := integral_mul_const _ _
    _ ≤ 1 * (5238 * (X : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (sdP_integral_Icc_le_one X (by omega) zero_le_one) (by positivity)
    _ = 5238 * (X : ℝ) ^ 2 := one_mul _

private lemma sdf_le_uniform (X : ℕ) (hX : 3 ≤ X) {u : ℝ}
    (hu : u ∈ Set.Icc (X : ℝ) (2 * (X : ℝ))) :
    0 ≤ sdf X u ∧ sdf X u ≤ 5434 ^ 2 * (X : ℝ) := by
  have hx0 : (0 : ℝ) < X := by positivity
  have hu_pos : 0 < u := hx0.trans_le hu.1
  have hN_le : ⌊u⌋₊ ≤ 2 * X :=
    (Nat.floor_mono hu.2).trans_eq (by exact_mod_cast Nat.floor_natCast (2 * X))
  have hT : |sdT ⌊u⌋₊| ≤ 196 * (X : ℝ) ^ 2 := by
    have h1 := abs_sdT_le ⌊u⌋₊
    have h2 : (⌊u⌋₊ : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN_le
    nlinarith [sq_nonneg (2 * (X : ℝ) - ⌊u⌋₊), Nat.cast_nonneg (α := ℝ) ⌊u⌋₊]
  have hS : |sdS X u| ≤ 5238 * (X : ℝ) ^ 2 := abs_sdS_le X hX hu
  have hdiff : |sdT ⌊u⌋₊ - sdS X u| ≤ 5434 * (X : ℝ) ^ 2 := by
    calc |sdT ⌊u⌋₊ - sdS X u| ≤ |sdT ⌊u⌋₊| + |sdS X u| := abs_sub _ _
      _ ≤ 196 * (X : ℝ) ^ 2 + 5238 * (X : ℝ) ^ 2 := by linarith
      _ = 5434 * (X : ℝ) ^ 2 := by ring
  have hsq : (sdT ⌊u⌋₊ - sdS X u) ^ 2 ≤ (5434 * (X : ℝ) ^ 2) ^ 2 := by
    rw [← sq_abs (sdT ⌊u⌋₊ - sdS X u)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hu3 : (X : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hx0.le hu.1 3
  refine ⟨by unfold sdf; positivity, ?_⟩
  unfold sdf
  calc (sdT ⌊u⌋₊ - sdS X u) ^ 2 / u ^ 3
      ≤ (5434 * (X : ℝ) ^ 2) ^ 2 / (X : ℝ) ^ 3 :=
        div_le_div₀ (by positivity) hsq (by positivity) hu3
    _ = 5434 ^ 2 * (X : ℝ) := by field_simp

private lemma sdf_integrableOn (X : ℕ) (hX : 3 ≤ X) :
    IntegrableOn (sdf X) (Set.Icc (X : ℝ) (2 * (X : ℝ))) := by
  have h_floor : Measurable (Nat.floor : ℝ → ℕ) :=
    Monotone.measurable (fun _ _ h => Nat.floor_mono h)
  have hT : Measurable (fun u : ℝ => sdT ⌊u⌋₊) :=
    (measurable_of_countable sdT).comp h_floor
  have hS : StronglyMeasurable (sdS X) := by
    have h1 : StronglyMeasurable (fun q : ℝ × ℝ => ∫ w in Set.Icc (-1 : ℝ) 1,
        sdP X q.2 * sdP X w * Real.exp (-(q.2 + w) / 2) * sdD X q.1 q.2 w) :=
      (sd_integrand_stronglyMeasurable X
        (fu := fun p : (ℝ × ℝ) × ℝ => p.1.1)
        (fv := fun p : (ℝ × ℝ) × ℝ => p.1.2)
        (fw := fun p : (ℝ × ℝ) × ℝ => p.2)
        (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd).integral_prod_right'
    exact h1.integral_prod_right
  have hf : StronglyMeasurable (sdf X) :=
    ((hT.stronglyMeasurable.sub hS).pow 2).div (continuous_id.pow 3).stronglyMeasurable
  refine IntegrableOn.of_bound measure_Icc_lt_top hf.aestronglyMeasurable (5434 ^ 2 * (X : ℝ)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have h := sdf_le_uniform X hX hu
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

private lemma sdBad_measurableSet (X : ℕ) : MeasurableSet (sdBad X) := by
  unfold sdBad
  exact Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Icc)

private lemma sdBad_volume_le (X : ℕ) (hX : 3 ≤ X) :
    volume (sdBad X) ≤ ENNReal.ofReal (96 / (X : ℝ)) := by
  have hx0 : (0 : ℝ) < X := by positivity
  unfold sdBad
  calc volume (⋃ k ∈ Finset.Icc X (2 * X),
          Set.Icc ((k : ℝ) - 24 / (X : ℝ) ^ 2) ((k : ℝ) + 24 / (X : ℝ) ^ 2))
      ≤ ∑ k ∈ Finset.Icc X (2 * X),
          volume (Set.Icc ((k : ℝ) - 24 / (X : ℝ) ^ 2) ((k : ℝ) + 24 / (X : ℝ) ^ 2)) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _ ∈ Finset.Icc X (2 * X), ENNReal.ofReal (48 / (X : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Real.volume_Icc]
        congr 1
        ring
    _ = ((Finset.Icc X (2 * X)).card : ENNReal) * ENNReal.ofReal (48 / (X : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (2 * (X : ℝ)) * ENNReal.ofReal (48 / (X : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : (Finset.Icc X (2 * X)).card ≤ 2 * X := by
          rw [Nat.card_Icc]; omega
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hcard)
    _ = ENNReal.ofReal (96 / (X : ℝ)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring

private lemma sdBad_volumeReal_le (X : ℕ) (hX : 3 ≤ X) :
    volume.real (sdBad X) ≤ 96 / (X : ℝ) := by
  have hx0 : (0 : ℝ) < X := by positivity
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (sdBad_volume_le X hX)

private lemma sd_sum_Icc_sub_self (N : ℕ) :
    2 * (∑ n ∈ Finset.Icc 1 N, (N - n)) = N * (N - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), Nat.sub_self, add_zero]
    have hcongr : ∑ n ∈ Finset.Icc 1 N, (N + 1 - n) = ∑ n ∈ Finset.Icc 1 N, (N - n + 1) := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn' := (Finset.mem_Icc.mp hn).2
      omega
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      smul_eq_mul, mul_one]
    rcases N with _ | N
    · simp
    · simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at ih ⊢
      linarith

private lemma sd_sum_prod_filter_eq (N : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N - n), g n m) =
      ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ≤ N), g p.1 p.2 := by
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext m
  simp only [Finset.mem_Icc, Finset.mem_filter]
  omega

private lemma sd_sum_prod_filter_eq_comm (N : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 (N - m), g n m) =
      ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ≤ N), g p.1 p.2 := by
  rw [Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_Icc, Finset.mem_filter]
  omega

private lemma sdD_sub_sdT_le (X : ℕ) (hX : 5 ≤ X) {u v w : ℝ}
    (hu : u ∈ Set.Icc (X : ℝ) (2 * (X : ℝ)) \ sdBad X)
    (hv : v ∈ Set.Icc (-(1 / (X : ℝ) ^ 3)) (1 / (X : ℝ) ^ 3))
    (hw : w ∈ Set.Icc (-(1 / (X : ℝ) ^ 3)) (1 / (X : ℝ) ^ 3)) :
    |sdD X u v w - sdT ⌊u⌋₊| ≤ 429 * (X : ℝ) := by
  set d : ℝ := 1 / (X : ℝ) ^ 3
  have hx0 : (0 : ℝ) < X := by positivity
  have hX5 : (5 : ℝ) ≤ X := by exact_mod_cast hX
  have hd_half : d ≤ 1 / 2 := by
    dsimp only [d]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ((X : ℝ) - 5)]
  have hv_abs : |v| ≤ d := abs_le.mpr hv
  have hw_abs : |w| ≤ d := abs_le.mpr hw
  have hA_err : ∀ {r : ℝ} {n : ℕ}, |r| ≤ d → n ≤ 6 * X → |sdA r n - (n : ℝ)| ≤ 12 / (X : ℝ) ^ 2 := by
    intro r n hr hn
    unfold sdA
    rw [show (n : ℝ) * Real.exp (-r) - (n : ℝ) = (n : ℝ) * (Real.exp (-r) - 1) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have hexp := sd_exp_sub_one_abs_le (t := -r) (by rw [abs_neg]; exact hr.trans hd_half)
    rw [abs_neg] at hexp
    have hn' : (n : ℝ) ≤ 6 * (X : ℝ) := by exact_mod_cast hn
    calc (n : ℝ) * |Real.exp (-r) - 1| ≤ (6 * (X : ℝ)) * (2 * d) :=
          mul_le_mul hn' (hexp.trans (mul_le_mul_of_nonneg_left hr (by norm_num))) (abs_nonneg _) (by positivity)
      _ = 12 / (X : ℝ) ^ 2 := by dsimp only [d]; field_simp; ring
  have h_not_bad : ∀ k : ℕ, 24 / (X : ℝ) ^ 2 < |u - (k : ℝ)| := by
    intro k
    have h24 : 24 / (X : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [sq_nonneg ((X : ℝ) - 5)]
    by_cases hk1 : k < X
    · have hk' : (k : ℝ) + 1 ≤ X := by exact_mod_cast hk1
      have : 1 ≤ u - (k : ℝ) := by linarith [hu.1.1]
      rw [abs_of_nonneg (by linarith)]
      linarith
    · by_cases hk2 : 2 * X < k
      · have hk' : 2 * (X : ℝ) + 1 ≤ k := by exact_mod_cast hk2
        have : 1 ≤ (k : ℝ) - u := by linarith [hu.1.2]
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have hkmem : k ∈ Finset.Icc X (2 * X) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hnb := hu.2
        unfold sdBad at hnb
        simp only [Set.mem_iUnion, Set.mem_Icc] at hnb
        have hlt : ¬((k : ℝ) - 24 / (X : ℝ) ^ 2 ≤ u ∧ u ≤ (k : ℝ) + 24 / (X : ℝ) ^ 2) :=
          fun h => hnb ⟨k, hkmem, h⟩
        have h24_nn : 0 ≤ 24 / (X : ℝ) ^ 2 := by positivity
        rcases not_and_or.mp hlt with h1 | h2
        · have hlt1 : u < (k : ℝ) - 24 / (X : ℝ) ^ 2 := lt_of_not_ge h1
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · have hlt2 : (k : ℝ) + 24 / (X : ℝ) ^ 2 < u := lt_of_not_ge h2
          rw [abs_of_nonneg (by linarith)]
          linarith
  set N := ⌊u⌋₊
  have hu_nonneg : 0 ≤ u := hx0.le.trans hu.1.1
  have hN_le_u : (N : ℝ) ≤ u := Nat.floor_le hu_nonneg
  have hu_lt_N1 : u < (N : ℝ) + 1 := Nat.lt_floor_add_one u
  have hN_ge_X : X ≤ N := Nat.le_floor (by exact_mod_cast hu.1.1)
  have hN_le_2X : N ≤ 2 * X :=
    (Nat.floor_mono hu.1.2).trans_eq (by exact_mod_cast Nat.floor_natCast (2 * X))
  have hN_pos : 1 ≤ N := by omega
  have h_iff : ∀ n ∈ Finset.Icc 1 (6 * X), ∀ m ∈ Finset.Icc 1 (6 * X),
      (sdA v n + sdA w m ≤ u ↔ n + m ≤ N) := by
    intro n hn m hm
    have hn' := (Finset.mem_Icc.mp hn).2
    have hm' := (Finset.mem_Icc.mp hm).2
    have herr : |sdA v n + sdA w m - ((n + m : ℕ) : ℝ)| ≤ 24 / (X : ℝ) ^ 2 := by
      push_cast
      rw [show sdA v n + sdA w m - ((n : ℝ) + (m : ℝ)) = (sdA v n - (n : ℝ)) + (sdA w m - (m : ℝ)) by ring]
      calc |(sdA v n - (n : ℝ)) + (sdA w m - (m : ℝ))|
          ≤ |sdA v n - (n : ℝ)| + |sdA w m - (m : ℝ)| := abs_add_le _ _
        _ ≤ 12 / (X : ℝ) ^ 2 + 12 / (X : ℝ) ^ 2 := add_le_add (hA_err hv_abs hn') (hA_err hw_abs hm')
        _ = 24 / (X : ℝ) ^ 2 := by ring
    have hgap := h_not_bad (n + m)
    constructor
    · intro hle
      by_contra hgt
      have hgt' : N + 1 ≤ n + m := Nat.lt_of_not_ge hgt
      have hu_lt : u < ((n + m : ℕ) : ℝ) := by
        have hcast : (N : ℝ) + 1 ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast hgt'
        linarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hgap
      linarith [(abs_le.mp herr).1]
    · intro hle
      have hk_le : ((n + m : ℕ) : ℝ) ≤ u := by
        have : ((n + m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
        linarith
      rw [abs_of_nonneg (by linarith)] at hgap
      linarith [(abs_le.mp herr).2]
  have hB_eq : ∀ {r : ℝ} {n : ℕ}, |r| ≤ d → n ≠ 2 →
      sdB r n = ArithmeticFunction.vonMangoldt n := by
    intro r n hr hn2
    unfold sdB
    rcases lt_trichotomy n 2 with hn0 | rfl | hn3
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp [ArithmeticFunction.vonMangoldt_apply]
    · exact (hn2 rfl).elim
    · have hexp_lb : 1 - d ≤ Real.exp (-r) := by
        have h1 := Real.add_one_le_exp (-r)
        linarith [(abs_le.mp hr).2]
      have hd_small : d ≤ 1 / 3 := by
        dsimp only [d]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [sq_nonneg ((X : ℝ) - 5)]
      have hA2 : 2 ≤ sdA r n := by
        unfold sdA
        have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        nlinarith
      split_ifs with h
      · rfl
      · exact (h hA2).elim
  have hB2 : ∀ {r : ℝ}, |sdB r 2 - ArithmeticFunction.vonMangoldt 2| ≤ 1 := by
    intro r
    have hv2 : ArithmeticFunction.vonMangoldt 2 ≤ 1 := by
      rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr
        ((by norm_num : (2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9) |>.le
    unfold sdB
    split_ifs
    · simp
    · rw [zero_sub, abs_neg, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact hv2
  set SN := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ≤ N)
  have hT1_D : (∑ n ∈ Finset.Icc 1 (6 * X), ∑ m ∈ Finset.Icc 1 (6 * X),
      if sdA v n + sdA w m ≤ u then sdB v n * sdB w m else 0) =
      ∑ p ∈ SN, sdB v p.1 * sdB w p.2 := by
    have hcongr : (∑ n ∈ Finset.Icc 1 (6 * X), ∑ m ∈ Finset.Icc 1 (6 * X),
        if sdA v n + sdA w m ≤ u then sdB v n * sdB w m else 0) =
        ∑ n ∈ Finset.Icc 1 (6 * X), ∑ m ∈ Finset.Icc 1 (6 * X),
        if n + m ≤ N then sdB v n * sdB w m else 0 :=
      Finset.sum_congr rfl (fun n hn => Finset.sum_congr rfl (fun m hm =>
        by rw [if_congr (h_iff n hn m hm) rfl rfl]))
    rw [hcongr, ← Finset.sum_product', ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [SN, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  have h_psiN : ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ≤ 12 * (X : ℝ) := by
    have := sd_psi_Icc_le N
    have hN' : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN_le_2X
    linarith
  have h_term1 : |(∑ p ∈ SN, sdB v p.1 * sdB w p.2) -
      ∑ p ∈ SN, ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2| ≤
      24 * (X : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hsub : ∀ p : ℕ × ℕ, sdB v p.1 * sdB w p.2 -
        ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 =
        (sdB v p.1 - ArithmeticFunction.vonMangoldt p.1) * sdB w p.2 +
          ArithmeticFunction.vonMangoldt p.1 * (sdB w p.2 - ArithmeticFunction.vonMangoldt p.2) :=
      fun p => by ring
    simp_rw [hsub]
    rw [Finset.sum_add_distrib]
    refine (abs_add_le _ _).trans ?_
    have hp1 : |∑ p ∈ SN, (sdB v p.1 - ArithmeticFunction.vonMangoldt p.1) * sdB w p.2| ≤
        12 * (X : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∀ p ∈ SN, |(sdB v p.1 - ArithmeticFunction.vonMangoldt p.1) * sdB w p.2| ≤
          if p.1 = 2 then ArithmeticFunction.vonMangoldt p.2 else 0 := by
        intro p _
        rw [abs_mul, abs_of_nonneg (sdB_nonneg w p.2)]
        by_cases hp2 : p.1 = 2
        · simp only [hp2, ↓reduceIte]
          exact (mul_le_mul_of_nonneg_right hB2 (sdB_nonneg w p.2)).trans
            (by rw [one_mul]; exact sdB_le_vonMangoldt w p.2)
        · simp only [hp2, ↓reduceIte, hB_eq hv_abs hp2, sub_self, abs_zero, zero_mul]; exact le_rfl
      calc ∑ p ∈ SN, |(sdB v p.1 - ArithmeticFunction.vonMangoldt p.1) * sdB w p.2|
          ≤ ∑ p ∈ SN, if p.1 = 2 then ArithmeticFunction.vonMangoldt p.2 else 0 :=
            Finset.sum_le_sum hle
        _ ≤ ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N),
              if p.1 = 2 then ArithmeticFunction.vonMangoldt p.2 else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl])
        _ = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
              if n = 2 then ArithmeticFunction.vonMangoldt m else 0 := by rw [Finset.sum_product]
        _ = ∑ n ∈ Finset.Icc 1 N, (if n = 2 then ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m else 0) := by
            refine Finset.sum_congr rfl (fun n _ => ?_)
            split_ifs <;> simp
        _ ≤ ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_rfl
            · exact Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ 12 * (X : ℝ) := h_psiN
    have hp2 : |∑ p ∈ SN, ArithmeticFunction.vonMangoldt p.1 * (sdB w p.2 - ArithmeticFunction.vonMangoldt p.2)| ≤
        12 * (X : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∀ p ∈ SN, |ArithmeticFunction.vonMangoldt p.1 * (sdB w p.2 - ArithmeticFunction.vonMangoldt p.2)| ≤
          if p.2 = 2 then ArithmeticFunction.vonMangoldt p.1 else 0 := by
        intro p _
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        by_cases hp2' : p.2 = 2
        · simp only [hp2', ↓reduceIte]
          exact mul_le_mul_of_nonneg_left hB2 ArithmeticFunction.vonMangoldt_nonneg |>.trans (by rw [mul_one])
        · simp only [hp2', ↓reduceIte, hB_eq hw_abs hp2', sub_self, abs_zero, mul_zero]; exact le_rfl
      calc ∑ p ∈ SN, |ArithmeticFunction.vonMangoldt p.1 * (sdB w p.2 - ArithmeticFunction.vonMangoldt p.2)|
          ≤ ∑ p ∈ SN, if p.2 = 2 then ArithmeticFunction.vonMangoldt p.1 else 0 :=
            Finset.sum_le_sum hle
        _ ≤ ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N),
              if p.2 = 2 then ArithmeticFunction.vonMangoldt p.1 else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl])
        _ = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
              if m = 2 then ArithmeticFunction.vonMangoldt n else 0 := by rw [Finset.sum_product_right]
        _ = ∑ m ∈ Finset.Icc 1 N, (if m = 2 then ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n else 0) := by
            refine Finset.sum_congr rfl (fun m _ => ?_)
            split_ifs <;> simp
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_rfl
            · exact Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        _ ≤ 12 * (X : ℝ) := h_psiN
    linarith
  have h_linear_term : ∀ {r s : ℝ}, |r| ≤ d → |s| ≤ d →
      |Real.exp s * (∑ n ∈ Finset.Icc 1 (6 * X), sdB r n * max 0 (u - sdA r n - 2)) -
        ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * ((N : ℝ) - n)| ≤ 194 * (X : ℝ) := by
    intro r s hr hs
    have h_zero_tail : ∀ n ∈ Finset.Icc 1 (6 * X), N < n → max 0 (u - sdA r n - 2) = 0 := by
      intro n hn hgt
      have hn' := (Finset.mem_Icc.mp hn).2
      have hAn := (abs_le.mp (hA_err hr hn')).1
      have h12 : 12 / (X : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg ((X : ℝ) - 5)]
      have hn1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast hgt
      exact max_eq_left (by linarith)
    have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 (6 * X) := Finset.Icc_subset_Icc_right (by omega)
    have hsum_eq : (∑ n ∈ Finset.Icc 1 (6 * X), sdB r n * max 0 (u - sdA r n - 2)) =
        ∑ n ∈ Finset.Icc 1 N, sdB r n * max 0 (u - sdA r n - 2) := by
      rw [← Finset.sum_subset hsub]
      intro n hn hnot
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hgt : N < n := by
        rw [Finset.mem_Icc] at hnot
        omega
      rw [h_zero_tail n hn hgt, mul_zero]
    rw [hsum_eq]
    set S1 := ∑ n ∈ Finset.Icc 1 N, sdB r n * max 0 (u - sdA r n - 2)
    set S2 := ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * max 0 (u - sdA r n - 2)
    set S3 := ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * ((N : ℝ) - n)
    have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg (fun n _ => mul_nonneg (sdB_nonneg r n) (le_max_left _ _))
    have hS1_le : S1 ≤ 24 * (X : ℝ) ^ 2 := by
      calc S1 ≤ ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * (2 * (X : ℝ)) := by
            refine Finset.sum_le_sum (fun n _ => mul_le_mul (sdB_le_vonMangoldt r n) ?_ (le_max_left _ _) ArithmeticFunction.vonMangoldt_nonneg)
            have hA : 0 ≤ sdA r n := by unfold sdA; positivity
            exact max_le (by positivity) (by linarith [hu.1.2])
        _ = (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) * (2 * (X : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (12 * (X : ℝ)) * (2 * (X : ℝ)) := mul_le_mul_of_nonneg_right h_psiN (by positivity)
        _ = 24 * (X : ℝ) ^ 2 := by ring
    have hexp_s : |Real.exp s - 1| * S1 ≤ 144 * (X : ℝ) := by
      have hexp := (sd_exp_sub_one_abs_le (hs.trans hd_half)).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
      calc |Real.exp s - 1| * S1 ≤ (2 * d) * (24 * (X : ℝ) ^ 2) :=
            mul_le_mul hexp hS1_le hS1_nn (by positivity)
        _ = 48 / (X : ℝ) := by dsimp only [d]; field_simp; ring
        _ ≤ 144 * (X : ℝ) := by
            have : (48 : ℝ) / (X : ℝ) ≤ 48 * (X : ℝ) := by
              rw [div_le_iff₀ hx0]
              nlinarith [sq_nonneg ((X : ℝ) - 1)]
            linarith
    have hS1_S2 : |S1 - S2| ≤ 2 * (X : ℝ) := by
      rw [show S1 - S2 = ∑ n ∈ Finset.Icc 1 N, (sdB r n - ArithmeticFunction.vonMangoldt n) * max 0 (u - sdA r n - 2) by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun n _ => by ring)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∀ n ∈ Finset.Icc 1 N, |(sdB r n - ArithmeticFunction.vonMangoldt n) * max 0 (u - sdA r n - 2)| ≤
          if n = 2 then 2 * (X : ℝ) else 0 := by
        intro n _
        rw [abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) _)]
        by_cases hn2 : n = 2
        · simp only [hn2, ↓reduceIte]
          have hA : 0 ≤ sdA r 2 := by unfold sdA; positivity
          have hm : max 0 (u - sdA r 2 - 2) ≤ 2 * (X : ℝ) := max_le (by positivity) (by linarith [hu.1.2])
          exact (mul_le_mul hB2 hm (le_max_left _ _) (by norm_num)).trans (by rw [one_mul])
        · simp only [hn2, ↓reduceIte, hB_eq hr hn2, sub_self, abs_zero, zero_mul]; exact le_rfl
      calc ∑ n ∈ Finset.Icc 1 N, |(sdB r n - ArithmeticFunction.vonMangoldt n) * max 0 (u - sdA r n - 2)|
          ≤ ∑ n ∈ Finset.Icc 1 N, if n = 2 then 2 * (X : ℝ) else 0 := Finset.sum_le_sum hle
        _ ≤ 2 * (X : ℝ) := by
            rw [Finset.sum_ite_eq']
            split_ifs
            · exact le_rfl
            · positivity
    have hS2_S3 : |S2 - S3| ≤ 48 * (X : ℝ) := by
      rw [show S2 - S3 = ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * (max 0 (u - sdA r n - 2) - ((N : ℝ) - n)) by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun n _ => by ring)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∀ n ∈ Finset.Icc 1 N,
          |ArithmeticFunction.vonMangoldt n * (max 0 (u - sdA r n - 2) - ((N : ℝ) - n))| ≤
            ArithmeticFunction.vonMangoldt n * 4 := by
        intro n hn
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
        have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
        have hNn : 0 ≤ (N : ℝ) - n := sub_nonneg.mpr (by exact_mod_cast hn_le)
        have hAn := hA_err hr (hn_le.trans (hN_le_2X.trans (by omega)))
        have h12 : 12 / (X : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith [sq_nonneg ((X : ℝ) - 5)]
        have hdiff : |(u - sdA r n - 2) - ((N : ℝ) - n)| ≤ 4 := by
          rw [show (u - sdA r n - 2) - ((N : ℝ) - n) = (u - N) - (sdA r n - n) - 2 by ring]
          have := abs_le.mp hAn
          rw [abs_le]
          constructor <;> linarith
        have hmax : |max 0 (u - sdA r n - 2) - ((N : ℝ) - n)| ≤ |(u - sdA r n - 2) - ((N : ℝ) - n)| := by
          rcases le_total 0 (u - sdA r n - 2) with h0 | h0
          · rw [max_eq_right h0]
          · rw [max_eq_left h0, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            linarith
        exact hmax.trans hdiff
      calc ∑ n ∈ Finset.Icc 1 N, |ArithmeticFunction.vonMangoldt n * (max 0 (u - sdA r n - 2) - ((N : ℝ) - n))|
          ≤ ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * 4 := Finset.sum_le_sum hle
        _ = (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) * 4 := (Finset.sum_mul _ _ _).symm
        _ ≤ (12 * (X : ℝ)) * 4 := mul_le_mul_of_nonneg_right h_psiN (by norm_num)
        _ = 48 * (X : ℝ) := by ring
    calc |Real.exp s * S1 - S3|
        = |(Real.exp s - 1) * S1 + (S1 - S2) + (S2 - S3)| := by congr 1; ring
      _ ≤ |(Real.exp s - 1) * S1| + |S1 - S2| + |S2 - S3| := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ = |Real.exp s - 1| * S1 + |S1 - S2| + |S2 - S3| := by rw [abs_mul, abs_of_nonneg hS1_nn]
      _ ≤ 144 * (X : ℝ) + 2 * (X : ℝ) + 48 * (X : ℝ) := by gcongr
      _ = 194 * (X : ℝ) := by ring
  have h_term4 : |Real.exp (v + w) * (max 0 (u - 4)) ^ 2 / 2 -
      (N : ℝ) * ((N : ℝ) - 1) / 2| ≤ 17 * (X : ℝ) := by
    have hu4 : 0 ≤ u - 4 := by linarith [hu.1.1]
    rw [max_eq_right hu4]
    have hvw_abs : |v + w| ≤ 2 * d := (abs_add_le v w).trans (by linarith)
    have hvw_half : |v + w| ≤ 1 / 2 := by
      refine hvw_abs.trans ?_
      rw [show 2 * d = 2 / (X : ℝ) ^ 3 by dsimp only [d]; ring, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg ((X : ℝ) - 5)]
    have hexp_vw : |Real.exp (v + w) - 1| ≤ 4 * d :=
      (sd_exp_sub_one_abs_le hvw_half).trans (mul_le_mul_of_nonneg_left hvw_abs (by norm_num) |>.trans_eq (by ring))
    have hp1 : |(Real.exp (v + w) - 1) * (u - 4) ^ 2 / 2| ≤ 8 * (X : ℝ) := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg (u - 4))]
      have hu4_le : (u - 4) ^ 2 ≤ (2 * (X : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hu4 (by linarith [hu.1.2]) 2
      calc |Real.exp (v + w) - 1| * (u - 4) ^ 2 / 2
          ≤ (4 * d) * (2 * (X : ℝ)) ^ 2 / 2 := by gcongr
        _ = 8 / (X : ℝ) := by dsimp only [d]; field_simp; ring
        _ ≤ 8 * (X : ℝ) := by
            rw [div_le_iff₀ hx0]
            nlinarith [sq_nonneg ((X : ℝ) - 1)]
    have hp2 : |(u - 4) ^ 2 / 2 - (N : ℝ) * ((N : ℝ) - 1) / 2| ≤ 9 * (X : ℝ) := by
      rw [show (u - 4) ^ 2 / 2 - (N : ℝ) * ((N : ℝ) - 1) / 2 =
        ((u - 4 - N) * (u - 4 + N) + N) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h_a : |u - 4 - N| ≤ 4 := by rw [abs_le]; constructor <;> linarith
      have h_b : |u - 4 + N| ≤ 4 * (X : ℝ) := by
        have hN' : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN_le_2X
        rw [abs_le]; constructor <;> linarith [hu.1.2]
      have h_c : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN_le_2X
      have h_absN : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
      calc |(u - 4 - N) * (u - 4 + N) + N| / 2
          ≤ (|u - 4 - N| * |u - 4 + N| + |(N : ℝ)|) / 2 := by
            gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ (4 * (4 * (X : ℝ)) + 2 * (X : ℝ)) / 2 := by
            rw [h_absN]
            gcongr
        _ = 9 * (X : ℝ) := by ring
    calc |Real.exp (v + w) * (u - 4) ^ 2 / 2 - (N : ℝ) * ((N : ℝ) - 1) / 2|
        = |(Real.exp (v + w) - 1) * (u - 4) ^ 2 / 2 + ((u - 4) ^ 2 / 2 - (N : ℝ) * ((N : ℝ) - 1) / 2)| := by
          congr 1; ring
      _ ≤ |(Real.exp (v + w) - 1) * (u - 4) ^ 2 / 2| + |(u - 4) ^ 2 / 2 - (N : ℝ) * ((N : ℝ) - 1) / 2| :=
          abs_add_le _ _
      _ ≤ 8 * (X : ℝ) + 9 * (X : ℝ) := by gcongr
      _ = 17 * (X : ℝ) := by ring
  have hT_expand : sdT N =
      (∑ p ∈ SN, ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2)
       - (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * ((N : ℝ) - n))
       - (∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m * ((N : ℝ) - m))
       + (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    have h_alg : sdT N =
        (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N - n),
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt m)
         - (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N - n), ArithmeticFunction.vonMangoldt n)
         - (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N - n), ArithmeticFunction.vonMangoldt m)
         + (∑ n ∈ Finset.Icc 1 N, ∑ _m ∈ Finset.Icc 1 (N - n), (1 : ℝ)) := by
      unfold sdT sdz
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => by ring))
    rw [h_alg]
    have h1 : (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N - n),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt m) =
        ∑ p ∈ SN, ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 :=
      sd_sum_prod_filter_eq N (fun n m => ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt m)
    have h2 : (∑ n ∈ Finset.Icc 1 N, ∑ _m ∈ Finset.Icc 1 (N - n), ArithmeticFunction.vonMangoldt n) =
        ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * ((N : ℝ) - n) := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
      have hn' : n ≤ N := (Finset.mem_Icc.mp hn).2
      congr 1
      rw [Nat.cast_sub hn']
    have h3 : (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N - n), ArithmeticFunction.vonMangoldt m) =
        ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m * ((N : ℝ) - m) := by
      rw [sd_sum_prod_filter_eq N (fun _ m => ArithmeticFunction.vonMangoldt m),
        ← sd_sum_prod_filter_eq_comm N (fun _ m => ArithmeticFunction.vonMangoldt m)]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
      have hm' : m ≤ N := (Finset.mem_Icc.mp hm).2
      congr 1
      rw [Nat.cast_sub hm']
    have h4 : (∑ n ∈ Finset.Icc 1 N, ∑ _m ∈ Finset.Icc 1 (N - n), (1 : ℝ)) =
        (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      have hsum_nat : (∑ n ∈ Finset.Icc 1 N, ∑ _m ∈ Finset.Icc 1 (N - n), (1 : ℝ)) =
          ((∑ n ∈ Finset.Icc 1 N, (N - n) : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl (fun n _ => ?_)
        simp
      rw [hsum_nat]
      have h_id := sd_sum_Icc_sub_self N
      have h_idR : 2 * ((∑ n ∈ Finset.Icc 1 N, (N - n) : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
        have hcast : ((2 * ∑ n ∈ Finset.Icc 1 N, (N - n) : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by
          exact_mod_cast h_id
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN_pos] at hcast
        simpa using hcast
      linarith
    rw [h1, h2, h3, h4]
  unfold sdD
  dsimp only
  rw [hT1_D, hT_expand]
  set A1 := ∑ p ∈ SN, sdB v p.1 * sdB w p.2
  set B1 := ∑ p ∈ SN, ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2
  set A2 := Real.exp w * (∑ n ∈ Finset.Icc 1 (6 * X), sdB v n * max 0 (u - sdA v n - 2))
  set B2 := ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * ((N : ℝ) - n)
  set A3 := Real.exp v * (∑ m ∈ Finset.Icc 1 (6 * X), sdB w m * max 0 (u - sdA w m - 2))
  set B3 := ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m * ((N : ℝ) - m)
  set A4 := Real.exp (v + w) * (max 0 (u - 4)) ^ 2 / 2
  set B4 := (N : ℝ) * ((N : ℝ) - 1) / 2
  have h2 := h_linear_term hv_abs hw_abs
  have h3 := h_linear_term hw_abs hv_abs
  calc |(A1 - A2 - A3 + A4) - (B1 - B2 - B3 + B4)|
      = |(A1 - B1) - (A2 - B2) - (A3 - B3) + (A4 - B4)| := by congr 1; ring
    _ ≤ |A1 - B1| + |A2 - B2| + |A3 - B3| + |A4 - B4| := by
        have t1 := abs_add_le ((A1 - B1) - (A2 - B2) - (A3 - B3)) (A4 - B4)
        have t2 := abs_sub ((A1 - B1) - (A2 - B2)) (A3 - B3)
        have t3 := abs_sub (A1 - B1) (A2 - B2)
        linarith
    _ ≤ 24 * (X : ℝ) + 194 * (X : ℝ) + 194 * (X : ℝ) + 17 * (X : ℝ) := by gcongr
    _ = 429 * (X : ℝ) := by ring

private lemma abs_sdT_sub_sdS_good (X : ℕ) (hX : 5 ≤ X) {u : ℝ}
    (hu : u ∈ Set.Icc (X : ℝ) (2 * (X : ℝ)) \ sdBad X) :
    |sdT ⌊u⌋₊ - sdS X u| ≤ 13368 * (X : ℝ) := by
  set d : ℝ := 1 / (X : ℝ) ^ 3
  set M0 : ℝ := ∫ v in Set.Icc (-d) d, sdP X v * Real.exp (-v / 2)
  have hker := sdP_core_and_tail X (by omega)
  rcases hker with ⟨hM0_nn, hM0_le2, h1_M0, htail⟩
  have hX5 : (5 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by positivity
  have hd1 : d ≤ 1 := by
    dsimp only [d]
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg ((X : ℝ) - 5)]
  have hsub_d : Set.Icc (-d) d ⊆ Set.Icc (-1 : ℝ) 1 := Set.Icc_subset_Icc (by linarith) hd1
  have huJ : u ∈ Set.Icc (X : ℝ) (2 * (X : ℝ)) := hu.1
  have hN_le : ⌊u⌋₊ ≤ 2 * X :=
    (Nat.floor_mono huJ.2).trans_eq (by exact_mod_cast Nat.floor_natCast (2 * X))
  have hT_le : |sdT ⌊u⌋₊| ≤ 196 * (X : ℝ) ^ 2 := by
    have h1 := abs_sdT_le ⌊u⌋₊
    have h2 : (⌊u⌋₊ : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN_le
    nlinarith [sq_nonneg (2 * (X : ℝ) - ⌊u⌋₊), Nat.cast_nonneg (α := ℝ) ⌊u⌋₊]
  have hTM0 : |sdT ⌊u⌋₊ - M0 ^ 2 * sdT ⌊u⌋₊| ≤ 1176 * (X : ℝ) := by
    rw [show sdT ⌊u⌋₊ - M0 ^ 2 * sdT ⌊u⌋₊ = (1 - M0) * (1 + M0) * sdT ⌊u⌋₊ by ring,
      abs_mul, abs_mul]
    have h1M0' : |1 + M0| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; linarith
    calc |1 - M0| * |1 + M0| * |sdT ⌊u⌋₊|
        ≤ (2 / (X : ℝ)) * 3 * (196 * (X : ℝ) ^ 2) := by gcongr
      _ = 1176 * (X : ℝ) := by field_simp; ring
  let g : ℝ → ℝ → ℝ := fun v w => sdP X v * sdP X w * Real.exp (-(v + w) / 2) * sdD X u v w
  let H : ℝ → ℝ := fun v => ∫ w in Set.Icc (-1 : ℝ) 1, g v w
  have hH_split : sdS X u = (∫ v in Set.Icc (-d) d, H v) +
      (∫ v in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, H v) := by
    unfold sdS
    change ∫ v in Set.Icc (-1 : ℝ) 1, H v = _
    rw [setIntegral_sdiff measurableSet_Icc (sd_outer_integrableOn X (by omega) huJ) hsub_d]
    ring
  have h_H_tail_bound : ∀ v ∈ Set.Icc (-1 : ℝ) 1, |H v| ≤ sdP X v * (5238 * (X : ℝ) ^ 2) := by
    intro v hv
    have hIntP : IntegrableOn (sdP X) (Set.Icc (-1 : ℝ) 1) :=
      (sdP_continuous X).continuousOn.integrableOn_Icc
    have h_w : ∀ w ∈ Set.Icc (-1 : ℝ) 1, ‖g v w‖ ≤ sdP X w * (sdP X v * (5238 * (X : ℝ) ^ 2)) := by
      intro w hw
      have hv1 : |v| ≤ 1 := abs_le.mpr hv
      have hw1 : |w| ≤ 1 := abs_le.mpr hw
      have hvw : |-(v + w) / 2| ≤ 1 := by
        rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_add_le v w]
      change ‖sdP X v * sdP X w * Real.exp (-(v + w) / 2) * sdD X u v w‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (sdP_nonneg X v), abs_of_nonneg (sdP_nonneg X w),
        abs_of_nonneg (Real.exp_pos _).le]
      calc sdP X v * sdP X w * Real.exp (-(v + w) / 2) * |sdD X u v w|
          ≤ sdP X v * sdP X w * 3 * (1746 * (X : ℝ) ^ 2) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (sd_exp_le_three hvw) (mul_nonneg (sdP_nonneg X v) (sdP_nonneg X w)))
              (abs_sdD_le X (by omega) huJ hv hw) (abs_nonneg _)
              (mul_nonneg (mul_nonneg (sdP_nonneg X v) (sdP_nonneg X w)) (by norm_num))
        _ = sdP X w * (sdP X v * (5238 * (X : ℝ) ^ 2)) := by ring
    rw [← Real.norm_eq_abs]
    calc ‖H v‖ ≤ ∫ w in Set.Icc (-1 : ℝ) 1, ‖g v w‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ w in Set.Icc (-1 : ℝ) 1, sdP X w * (sdP X v * (5238 * (X : ℝ) ^ 2)) :=
          setIntegral_mono_on (sd_inner_integrableOn X (by omega) huJ hv).norm
            (hIntP.mul_const _) measurableSet_Icc h_w
      _ = (∫ w in Set.Icc (-1 : ℝ) 1, sdP X w) * (sdP X v * (5238 * (X : ℝ) ^ 2)) :=
          integral_mul_const _ _
      _ ≤ 1 * (sdP X v * (5238 * (X : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (sdP_integral_Icc_le_one X (by omega) zero_le_one)
            (mul_nonneg (sdP_nonneg X v) (by positivity))
      _ = sdP X v * (5238 * (X : ℝ) ^ 2) := one_mul _
  have h_outer_tail : |∫ v in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, H v| ≤ 5238 * (X : ℝ) := by
    have hIntH_tail : IntegrableOn H (Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d) :=
      (sd_outer_integrableOn X (by omega) huJ).mono_set Set.sdiff_subset
    have hIntP_tail : IntegrableOn (sdP X) (Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d) :=
      (sdP_continuous X).continuousOn.integrableOn_Icc.mono_set Set.sdiff_subset
    rw [← Real.norm_eq_abs]
    calc ‖∫ v in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, H v‖
        ≤ ∫ v in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, ‖H v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, sdP X v * (5238 * (X : ℝ) ^ 2) :=
          setIntegral_mono_on hIntH_tail.norm (hIntP_tail.mul_const _)
            (measurableSet_Icc.diff measurableSet_Icc)
            (fun v hv => by rw [Real.norm_eq_abs]; exact h_H_tail_bound v hv.1)
      _ = (∫ v in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, sdP X v) * (5238 * (X : ℝ) ^ 2) :=
          integral_mul_const _ _
      _ ≤ (1 / (X : ℝ)) * (5238 * (X : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right htail (by positivity)
      _ = 5238 * (X : ℝ) := by field_simp
  let g0 : ℝ → ℝ → ℝ := fun v w =>
    sdP X v * Real.exp (-v / 2) * (sdP X w * Real.exp (-w / 2)) * sdT ⌊u⌋₊
  let H0 : ℝ → ℝ := fun v => ∫ w in Set.Icc (-d) d, g0 v w
  have hH0_eq : (∫ v in Set.Icc (-d) d, H0 v) = M0 ^ 2 * sdT ⌊u⌋₊ := by
    have h_inner : ∀ v, H0 v = (sdP X v * Real.exp (-v / 2)) * (M0 * sdT ⌊u⌋₊) := by
      intro v
      have heq : (fun w => g0 v w) =
          fun w => (sdP X w * Real.exp (-w / 2)) * ((sdP X v * Real.exp (-v / 2)) * sdT ⌊u⌋₊) := by
        ext w; dsimp only [g0]; ring
      dsimp only [H0]
      rw [heq, integral_mul_const]
      dsimp only [M0]
      ring
    simp_rw [h_inner]
    rw [integral_mul_const]
    dsimp only [M0]
    ring
  have h_H_core_diff : ∀ v ∈ Set.Icc (-d) d,
      |H v - H0 v| ≤ (sdP X v * Real.exp (-v / 2)) * M0 * (429 * (X : ℝ)) + sdP X v * (5238 * (X : ℝ)) := by
    intro v hv
    have hv1 : v ∈ Set.Icc (-1 : ℝ) 1 := hsub_d hv
    have hg_int : IntegrableOn (g v) (Set.Icc (-1 : ℝ) 1) := sd_inner_integrableOn X (by omega) huJ hv1
    have hg_split : H v = (∫ w in Set.Icc (-d) d, g v w) +
        (∫ w in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, g v w) := by
      dsimp only [H]
      rw [setIntegral_sdiff measurableSet_Icc hg_int hsub_d]
      ring
    have hg0_int : IntegrableOn (g0 v) (Set.Icc (-d) d) := by
      have hc : Continuous (g0 v) :=
        ((continuous_const.mul ((sdP_continuous X).mul (Real.continuous_exp.comp (continuous_neg.div_const 2))))).mul continuous_const
      exact hc.continuousOn.integrableOn_Icc
    have hg_core_int : IntegrableOn (g v) (Set.Icc (-d) d) := hg_int.mono_set hsub_d
    have h_core_w : |(∫ w in Set.Icc (-d) d, g v w) - H0 v| ≤
        (sdP X v * Real.exp (-v / 2)) * M0 * (429 * (X : ℝ)) := by
      rw [show (∫ w in Set.Icc (-d) d, g v w) - H0 v =
          ∫ w in Set.Icc (-d) d, (g v w - g0 v w) by
        dsimp only [H0]; rw [← integral_sub hg_core_int hg0_int]]
      have hInt_M : IntegrableOn (fun w => sdP X w * Real.exp (-w / 2)) (Set.Icc (-d) d) :=
        ((sdP_continuous X).mul (Real.continuous_exp.comp (continuous_neg.div_const 2))).continuousOn.integrableOn_Icc
      have h_pt : ∀ w ∈ Set.Icc (-d) d,
          ‖g v w - g0 v w‖ ≤ (sdP X w * Real.exp (-w / 2)) * ((sdP X v * Real.exp (-v / 2)) * (429 * (X : ℝ))) := by
        intro w hw
        have hexp_eq : Real.exp (-(v + w) / 2) = Real.exp (-v / 2) * Real.exp (-w / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hsub_eq : g v w - g0 v w =
            (sdP X v * Real.exp (-v / 2)) * (sdP X w * Real.exp (-w / 2)) * (sdD X u v w - sdT ⌊u⌋₊) := by
          dsimp only [g, g0]
          rw [hexp_eq]; ring
        rw [hsub_eq, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (mul_nonneg (sdP_nonneg X v) (Real.exp_pos _).le),
          abs_of_nonneg (mul_nonneg (sdP_nonneg X w) (Real.exp_pos _).le)]
        calc (sdP X v * Real.exp (-v / 2)) * (sdP X w * Real.exp (-w / 2)) * |sdD X u v w - sdT ⌊u⌋₊|
            ≤ (sdP X v * Real.exp (-v / 2)) * (sdP X w * Real.exp (-w / 2)) * (429 * (X : ℝ)) :=
              mul_le_mul_of_nonneg_left (sdD_sub_sdT_le X hX hu hv hw)
                (mul_nonneg (mul_nonneg (sdP_nonneg X v) (Real.exp_pos _).le)
                  (mul_nonneg (sdP_nonneg X w) (Real.exp_pos _).le))
          _ = (sdP X w * Real.exp (-w / 2)) * ((sdP X v * Real.exp (-v / 2)) * (429 * (X : ℝ))) := by ring
      rw [← Real.norm_eq_abs]
      calc ‖∫ w in Set.Icc (-d) d, (g v w - g0 v w)‖
          ≤ ∫ w in Set.Icc (-d) d, ‖g v w - g0 v w‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ w in Set.Icc (-d) d,
              (sdP X w * Real.exp (-w / 2)) * ((sdP X v * Real.exp (-v / 2)) * (429 * (X : ℝ))) :=
            setIntegral_mono_on (hg_core_int.sub hg0_int).norm
              (hInt_M.mul_const _) measurableSet_Icc h_pt
        _ = M0 * ((sdP X v * Real.exp (-v / 2)) * (429 * (X : ℝ))) := integral_mul_const _ _
        _ = (sdP X v * Real.exp (-v / 2)) * M0 * (429 * (X : ℝ)) := by ring
    have h_tail_w : |∫ w in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, g v w| ≤ sdP X v * (5238 * (X : ℝ)) := by
      have hIntP_tail : IntegrableOn (sdP X) (Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d) :=
        (sdP_continuous X).continuousOn.integrableOn_Icc.mono_set Set.sdiff_subset
      have h_w : ∀ w ∈ Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d,
          ‖g v w‖ ≤ sdP X w * (sdP X v * (5238 * (X : ℝ) ^ 2)) := by
        intro w hw
        have hv1' : |v| ≤ 1 := abs_le.mpr hv1
        have hw1' : |w| ≤ 1 := abs_le.mpr hw.1
        have hvw : |-(v + w) / 2| ≤ 1 := by
          rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [abs_add_le v w]
        change ‖sdP X v * sdP X w * Real.exp (-(v + w) / 2) * sdD X u v w‖ ≤ _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (sdP_nonneg X v), abs_of_nonneg (sdP_nonneg X w),
          abs_of_nonneg (Real.exp_pos _).le]
        calc sdP X v * sdP X w * Real.exp (-(v + w) / 2) * |sdD X u v w|
            ≤ sdP X v * sdP X w * 3 * (1746 * (X : ℝ) ^ 2) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (sd_exp_le_three hvw) (mul_nonneg (sdP_nonneg X v) (sdP_nonneg X w)))
                (abs_sdD_le X (by omega) huJ hv1 hw.1) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (sdP_nonneg X v) (sdP_nonneg X w)) (by norm_num))
          _ = sdP X w * (sdP X v * (5238 * (X : ℝ) ^ 2)) := by ring
      rw [← Real.norm_eq_abs]
      calc ‖∫ w in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, g v w‖
          ≤ ∫ w in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, ‖g v w‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ w in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, sdP X w * (sdP X v * (5238 * (X : ℝ) ^ 2)) :=
            setIntegral_mono_on (hg_int.mono_set Set.sdiff_subset).norm (hIntP_tail.mul_const _)
              (measurableSet_Icc.diff measurableSet_Icc) h_w
        _ = (∫ w in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, sdP X w) * (sdP X v * (5238 * (X : ℝ) ^ 2)) :=
            integral_mul_const _ _
        _ ≤ (1 / (X : ℝ)) * (sdP X v * (5238 * (X : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right htail (mul_nonneg (sdP_nonneg X v) (by positivity))
        _ = sdP X v * (5238 * (X : ℝ)) := by field_simp
    have hsplit_sub : H v - H0 v =
        ((∫ w in Set.Icc (-d) d, g v w) - H0 v) + (∫ w in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, g v w) := by
      rw [hg_split]; ring
    rw [hsplit_sub]
    exact (abs_add_le _ _).trans (add_le_add h_core_w h_tail_w)
  have h_core_outer : |(∫ v in Set.Icc (-d) d, H v) - M0 ^ 2 * sdT ⌊u⌋₊| ≤ 6954 * (X : ℝ) := by
    have hIntH_core : IntegrableOn H (Set.Icc (-d) d) :=
      (sd_outer_integrableOn X (by omega) huJ).mono_set hsub_d
    have hIntH0_core : IntegrableOn H0 (Set.Icc (-d) d) := by
      have hc : Continuous H0 := by
        have h_eq : H0 = fun v => (sdP X v * Real.exp (-v / 2)) * (M0 * sdT ⌊u⌋₊) := by
          ext v
          have heq : (fun w => g0 v w) =
              fun w => (sdP X w * Real.exp (-w / 2)) * ((sdP X v * Real.exp (-v / 2)) * sdT ⌊u⌋₊) := by
            ext w; dsimp only [g0]; ring
          dsimp only [H0]; rw [heq, integral_mul_const]; dsimp only [M0]; ring
        rw [h_eq]
        exact ((sdP_continuous X).mul (Real.continuous_exp.comp (continuous_neg.div_const 2))).mul continuous_const
      exact hc.continuousOn.integrableOn_Icc
    have hInt_M : IntegrableOn (fun v => sdP X v * Real.exp (-v / 2)) (Set.Icc (-d) d) :=
      ((sdP_continuous X).mul (Real.continuous_exp.comp (continuous_neg.div_const 2))).continuousOn.integrableOn_Icc
    have hIntP_core : IntegrableOn (sdP X) (Set.Icc (-d) d) :=
      (sdP_continuous X).continuousOn.integrableOn_Icc
    rw [← hH0_eq, ← integral_sub hIntH_core hIntH0_core, ← Real.norm_eq_abs]
    calc ‖∫ v in Set.Icc (-d) d, (H v - H0 v)‖
        ≤ ∫ v in Set.Icc (-d) d, ‖H v - H0 v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v in Set.Icc (-d) d,
            ((sdP X v * Real.exp (-v / 2)) * (M0 * (429 * (X : ℝ))) + sdP X v * (5238 * (X : ℝ))) :=
          setIntegral_mono_on (hIntH_core.sub hIntH0_core).norm
            ((hInt_M.mul_const _).add (hIntP_core.mul_const _)) measurableSet_Icc
            (fun v hv => by
              rw [Real.norm_eq_abs]
              exact (h_H_core_diff v hv).trans_eq (by ring))
      _ = (∫ v in Set.Icc (-d) d, (sdP X v * Real.exp (-v / 2)) * (M0 * (429 * (X : ℝ)))) +
            (∫ v in Set.Icc (-d) d, sdP X v * (5238 * (X : ℝ))) :=
          integral_add (hInt_M.mul_const _) (hIntP_core.mul_const _)
      _ = M0 * (M0 * (429 * (X : ℝ))) + (∫ v in Set.Icc (-d) d, sdP X v) * (5238 * (X : ℝ)) := by
          rw [integral_mul_const, integral_mul_const]
      _ ≤ 2 * (2 * (429 * (X : ℝ))) + 1 * (5238 * (X : ℝ)) := by
          gcongr
          exact sdP_integral_Icc_le_one X (by omega) (by positivity)
      _ = 6954 * (X : ℝ) := by ring
  have hmain_eq : sdT ⌊u⌋₊ - sdS X u =
      (sdT ⌊u⌋₊ - M0 ^ 2 * sdT ⌊u⌋₊) -
      (((∫ v in Set.Icc (-d) d, H v) - M0 ^ 2 * sdT ⌊u⌋₊) +
       (∫ v in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, H v)) := by
    rw [hH_split]; ring
  rw [hmain_eq]
  have h1 := abs_sub (sdT ⌊u⌋₊ - M0 ^ 2 * sdT ⌊u⌋₊)
    (((∫ v in Set.Icc (-d) d, H v) - M0 ^ 2 * sdT ⌊u⌋₊) + (∫ v in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, H v))
  have h2 := abs_add_le ((∫ v in Set.Icc (-d) d, H v) - M0 ^ 2 * sdT ⌊u⌋₊)
    (∫ v in Set.Icc (-1 : ℝ) 1 \ Set.Icc (-d) d, H v)
  linarith

theorem Conjectures.TriangleLogSaving.SD1 : (
∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
let U := (X:ℝ)^4
let P : ℝ → ℝ := fun v => U/(Real.pi*(1+U^2*v^2))
let D : ℝ → ℝ → ℝ → ℝ := fun u v w =>
  let I := Finset.Icc 1 (6*X)
  let A : ℝ → ℕ → ℝ := fun r n => (n:ℝ)*Real.exp (-r)
  let B : ℝ → ℕ → ℝ := fun r n =>
    if 2 ≤ A r n then ArithmeticFunction.vonMangoldt n else 0
  (∑ n ∈ I, ∑ m ∈ I, if A v n + A w m ≤ u then B v n * B w m else 0)
   - Real.exp w*(∑ n ∈ I, B v n * max 0 (u-A v n-2))
   - Real.exp v*(∑ m ∈ I, B w m * max 0 (u-A w m-2))
   + Real.exp (v+w)*(max 0 (u-4))^2/2
let S : ℝ → ℝ := fun u =>
  ∫ v in Set.Icc (-1:ℝ) 1, ∫ w in Set.Icc (-1:ℝ) 1,
    P v*P w*Real.exp (-(v+w)/2)*D u v w
let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
let T : ℕ → ℝ := fun N =>
  ∑ n ∈ Finset.Icc 1 N, z n * ∑ m ∈ Finset.Icc 1 (N-n), z m
let f : ℝ → ℝ := fun u => (T ⌊u⌋₊-S u)^2/u^3
let J := Set.Icc (X:ℝ) (2*(X:ℝ))
MeasureTheory.IntegrableOn f J ∧ (∫ u in J, f u) ≤ C) := by
  refine ⟨96 * 5434 ^ 2 + 13368 ^ 2, by positivity, fun X hX => ?_⟩
  change IntegrableOn (sdf X) (Set.Icc (X : ℝ) (2 * (X : ℝ))) ∧
    (∫ u in Set.Icc (X : ℝ) (2 * (X : ℝ)), sdf X u) ≤ 96 * 5434 ^ 2 + 13368 ^ 2
  have hInt := sdf_integrableOn X hX
  refine ⟨hInt, ?_⟩
  have hx0 : (0 : ℝ) < X := by positivity
  have hvolJ : volume.real (Set.Icc (X : ℝ) (2 * (X : ℝ))) = (X : ℝ) := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  by_cases hX5 : X < 5
  · have hbound : ∀ u ∈ Set.Icc (X : ℝ) (2 * (X : ℝ)), ‖sdf X u‖ ≤ 5434 ^ 2 * (X : ℝ) := by
      intro u hu
      have h := sdf_le_uniform X hX hu
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2
    have hint_le : (∫ u in Set.Icc (X : ℝ) (2 * (X : ℝ)), sdf X u) ≤ (5434 ^ 2 * (X : ℝ)) * (X : ℝ) := by
      calc (∫ u in Set.Icc (X : ℝ) (2 * (X : ℝ)), sdf X u)
          ≤ ‖∫ u in Set.Icc (X : ℝ) (2 * (X : ℝ)), sdf X u‖ := le_abs_self _
        _ ≤ (5434 ^ 2 * (X : ℝ)) * volume.real (Set.Icc (X : ℝ) (2 * (X : ℝ))) :=
            norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hbound
        _ = (5434 ^ 2 * (X : ℝ)) * (X : ℝ) := by rw [hvolJ]
    have hX4 : (X : ℝ) ≤ 4 := by exact_mod_cast (by omega : X ≤ 4)
    nlinarith [sq_nonneg (X : ℝ)]
  · have hX5' : 5 ≤ X := by omega
    rw [← integral_inter_add_sdiff (sdBad_measurableSet X) hInt]
    have h_bad : ∫ u in Set.Icc (X : ℝ) (2 * (X : ℝ)) ∩ sdBad X, sdf X u ≤ 96 * 5434 ^ 2 := by
      have hbound : ∀ u ∈ Set.Icc (X : ℝ) (2 * (X : ℝ)) ∩ sdBad X, ‖sdf X u‖ ≤ 5434 ^ 2 * (X : ℝ) := by
        intro u hu
        have h := sdf_le_uniform X hX hu.1
        rw [Real.norm_eq_abs, abs_of_nonneg h.1]
        exact h.2
      have hvol_bad : volume.real (Set.Icc (X : ℝ) (2 * (X : ℝ)) ∩ sdBad X) ≤ 96 / (X : ℝ) := by
        have hmono : volume (Set.Icc (X : ℝ) (2 * (X : ℝ)) ∩ sdBad X) ≤ volume (sdBad X) :=
          measure_mono Set.inter_subset_right
        have hfin : volume (sdBad X) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sdBad_volume_le X hX)
        have hm := ENNReal.toReal_mono hfin hmono
        rw [← measureReal_def, ← measureReal_def] at hm
        exact hm.trans (sdBad_volumeReal_le X hX)
      calc (∫ u in Set.Icc (X : ℝ) (2 * (X : ℝ)) ∩ sdBad X, sdf X u)
          ≤ ‖∫ u in Set.Icc (X : ℝ) (2 * (X : ℝ)) ∩ sdBad X, sdf X u‖ := le_abs_self _
        _ ≤ (5434 ^ 2 * (X : ℝ)) * volume.real (Set.Icc (X : ℝ) (2 * (X : ℝ)) ∩ sdBad X) :=
            norm_setIntegral_le_of_norm_le_const ((measure_mono Set.inter_subset_left).trans_lt measure_Icc_lt_top) hbound
        _ ≤ (5434 ^ 2 * (X : ℝ)) * (96 / (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hvol_bad (by positivity)
        _ = 96 * 5434 ^ 2 := by field_simp
    have h_good : ∫ u in Set.Icc (X : ℝ) (2 * (X : ℝ)) \ sdBad X, sdf X u ≤ 13368 ^ 2 := by
      have hbound : ∀ u ∈ Set.Icc (X : ℝ) (2 * (X : ℝ)) \ sdBad X, ‖sdf X u‖ ≤ 13368 ^ 2 / (X : ℝ) := by
        intro u hu
        have hdiff := abs_sdT_sub_sdS_good X hX5' hu
        have hsq : (sdT ⌊u⌋₊ - sdS X u) ^ 2 ≤ (13368 * (X : ℝ)) ^ 2 := by
          rw [← sq_abs (sdT ⌊u⌋₊ - sdS X u)]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        have hu0 : 0 ≤ u := hx0.le.trans hu.1.1
        have hu3 : (X : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hx0.le hu.1.1 3
        have hnn : 0 ≤ sdf X u := by unfold sdf; positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        unfold sdf
        calc (sdT ⌊u⌋₊ - sdS X u) ^ 2 / u ^ 3
            ≤ (13368 * (X : ℝ)) ^ 2 / (X : ℝ) ^ 3 :=
              div_le_div₀ (by positivity) hsq (by positivity) hu3
          _ = 13368 ^ 2 / (X : ℝ) := by field_simp
      have hvol_good : volume.real (Set.Icc (X : ℝ) (2 * (X : ℝ)) \ sdBad X) ≤ (X : ℝ) := by
        have hmono : volume (Set.Icc (X : ℝ) (2 * (X : ℝ)) \ sdBad X) ≤ volume (Set.Icc (X : ℝ) (2 * (X : ℝ))) :=
          measure_mono Set.sdiff_subset
        have hm := ENNReal.toReal_mono measure_Icc_lt_top.ne hmono
        rw [← measureReal_def, ← measureReal_def, hvolJ] at hm
        exact hm
      calc (∫ u in Set.Icc (X : ℝ) (2 * (X : ℝ)) \ sdBad X, sdf X u)
          ≤ ‖∫ u in Set.Icc (X : ℝ) (2 * (X : ℝ)) \ sdBad X, sdf X u‖ := le_abs_self _
        _ ≤ (13368 ^ 2 / (X : ℝ)) * volume.real (Set.Icc (X : ℝ) (2 * (X : ℝ)) \ sdBad X) :=
            norm_setIntegral_le_of_norm_le_const ((measure_mono Set.sdiff_subset).trans_lt measure_Icc_lt_top) hbound
        _ ≤ (13368 ^ 2 / (X : ℝ)) * (X : ℝ) :=
            mul_le_mul_of_nonneg_left hvol_good (by positivity)
        _ = 13368 ^ 2 := by field_simp
    linarith

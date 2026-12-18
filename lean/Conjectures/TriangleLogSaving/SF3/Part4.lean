import Conjectures.TriangleLogSaving.SF3.Part3

open Finset MeasureTheory Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

private lemma sf3_D_meas (u : ℝ) (p : ℕ) : Measurable (sf3_D u p) := by
  unfold sf3_D
  exact (((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
      (Int.measurable_floor.comp ((measurable_id.add_const u).div_const _))).sub
    ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp
      (Int.measurable_floor.comp (measurable_id.div_const _)))).sub measurable_const

private lemma sf3_exp_tail_le (n : ℕ) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    Real.exp (-y) ≤ (n.factorial : ℝ) / x ^ n := by
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpow : x ^ n / (n.factorial : ℝ) ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx.le n
  calc
    Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg hxy)
    _ = (Real.exp x)⁻¹ := Real.exp_neg x
    _ ≤ (x ^ n / (n.factorial : ℝ))⁻¹ := inv_anti₀ (div_pos (pow_pos hx n) hfac) hpow
    _ = (n.factorial : ℝ) / x ^ n := inv_div _ _

set_option maxHeartbeats 800000 in
private lemma sf3_mid_L2_aux (N_tail : ℕ) :
    ∃ C_d : ℝ, 0 < C_d ∧
    ∀ (L0 R0 u θ : ℝ) (A U K T0 T1 : ℕ),
      L0 ≤ R0 → 0 < R0 - L0 → 1 ≤ u → 1 ≤ A → A ≤ U → 1 ≤ K →
      0 < θ → θ ≤ 1 / (16 * u) → 4 * (U : ℝ) ^ 2 * θ ≤ 1 / 2 →
      2 * u ≤ ((A : ℝ) / 2) ^ 2 → 1 ≤ T0 → T0 ≤ T1 → u ≤ (T1 : ℝ) ^ 2 →
      ∫ x in Set.Icc L0 R0, (∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2 ≤
        24 * (R0 - L0) * (C_d * u / (A : ℝ) +
          2 * ((Nat.log 2 U : ℝ) + 1) ^ 2 *
            (200000 * u * (U : ℝ) ^ 2 * θ +
             65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
             1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) +
          (N_tail.factorial : ℝ) * (U : ℝ) ^ 2 * (K : ℝ) ^ 2 /
            (Real.pi * ((R0 - L0) * θ) ^ 2) ^ N_tail) +
        2 * (U : ℝ) ^ 2 * ((R0 - L0) + (U : ℝ) ^ 2) / (K : ℝ) := by
  obtain ⟨C_d, hCd, hdiag⟩ := sf3_diag_bound 1 le_rfl 1 1 1 le_rfl le_rfl
  refine ⟨C_d, hCd, ?_⟩
  intro L0 R0 u θ A U K T0 T1 hLR hW_pos hu hA hAU hK hθ hθ_u hθ_Z hA_u hT0 hT01 hT1_u
  set W0 : ℝ := R0 - L0
  set m0 : ℝ := (L0 + R0) / 2
  let F : ℝ → ℝ := fun x =>
    ∑ r ∈ Ioc A U, sf3_mu r * (sf3_SK K (x / ((r ^ 2 : ℕ) : ℝ)) - sf3_SK K ((x + u) / ((r ^ 2 : ℕ) : ℝ)))
  let E : ℝ → ℝ := fun x =>
    ∑ r ∈ Ioc A U, sf3_mu r * (sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ)) - sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ)))
  have hdecomp (x : ℝ) : (∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x) = F x + E x := by
    dsimp [F, E]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    have hD_eq : sf3_D u (r ^ 2) x =
        (sf3_SK K (x / ((r ^ 2 : ℕ) : ℝ)) - sf3_SK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) +
        (sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ)) - sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) := by
      have h1 : sf3_D u (r ^ 2) x = Int.fract (x / ((r ^ 2 : ℕ) : ℝ)) - Int.fract ((x + u) / ((r ^ 2 : ℕ) : ℝ)) := by
        unfold sf3_D Int.fract; push_cast; ring
      rw [h1]
      unfold sf3_EK
      ring
    rw [hD_eq, mul_add]
  have hF_cont : Continuous F := by
    dsimp [F, sf3_SK]
    fun_prop
  have hF_sq_int : IntegrableOn (fun x => (F x) ^ 2) (Set.Icc L0 R0) :=
    ((continuous_pow 2).comp hF_cont).integrableOn_Icc
  have hSK_bd (t : ℝ) : |sf3_SK K t| ≤ (K : ℝ) := by
    unfold sf3_SK
    calc
      |∑ k ∈ Icc 1 K, -Real.sin (2 * Real.pi * (k : ℝ) * t) / (Real.pi * (k : ℝ))|
        ≤ ∑ k ∈ Icc 1 K, |-Real.sin (2 * Real.pi * (k : ℝ) * t) / (Real.pi * (k : ℝ))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Icc 1 K, (1 : ℝ) := by
          refine sum_le_sum fun k hk => ?_
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
          have hpi : 1 ≤ Real.pi * (k : ℝ) := by nlinarith [Real.pi_gt_three]
          rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < Real.pi * (k : ℝ))]
          exact div_le_one_of_le₀ ((Real.abs_sin_le_one _).trans hpi) (by positivity)
      _ ≤ (K : ℝ) := by
          simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          have : K + 1 - 1 = K := by omega
          rw [this]
  have hEK_bd (t : ℝ) : |sf3_EK K t| ≤ (K : ℝ) + 1 := by
    unfold sf3_EK
    have hfr : |Int.fract t - 1 / 2| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [Int.fract_nonneg t], by linarith [Int.fract_lt_one t]⟩
    calc
      |(Int.fract t - 1 / 2) - sf3_SK K t|
        ≤ |Int.fract t - 1 / 2| + |sf3_SK K t| := abs_sub _ _
      _ ≤ 1 + (K : ℝ) := add_le_add hfr (hSK_bd t)
      _ = (K : ℝ) + 1 := by ring
  have hSK_meas : Measurable (sf3_SK K) := by
    unfold sf3_SK
    exact Finset.measurable_sum _ fun k _ =>
      ((Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id)).neg.div_const _)
  have hEK_meas (shift : ℝ) (r : ℕ) :
      Measurable (fun x => sf3_EK K ((x + shift) / ((r ^ 2 : ℕ) : ℝ))) := by
    unfold sf3_EK
    have hm_arg : Measurable (fun x : ℝ => (x + shift) / ((r ^ 2 : ℕ) : ℝ)) :=
      (measurable_id.add_const shift).div_const _
    exact ((measurable_fract.comp hm_arg).sub_const _).sub (hSK_meas.comp hm_arg)
  have hE_meas : Measurable E := by
    dsimp [E]
    have hEK0 (r : ℕ) : Measurable (fun x => sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))) := by
      simpa only [add_zero] using hEK_meas 0 r
    exact Finset.measurable_sum _ fun r _ =>
      measurable_const.mul ((hEK0 r).sub (hEK_meas u r))
  have hE_bd (x : ℝ) : |E x| ≤ (U : ℝ) * (2 * ((K : ℝ) + 1)) := by
    dsimp [E]
    calc
      |∑ r ∈ Ioc A U, sf3_mu r * (sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ)) - sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ)))|
        ≤ ∑ r ∈ Ioc A U, |sf3_mu r| * |sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ)) - sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))| := by
          simpa only [abs_mul] using abs_sum_le_sum_abs
            (fun r => sf3_mu r * (sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ)) - sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))))
            (Ioc A U)
      _ ≤ ∑ _r ∈ Ioc A U, 2 * ((K : ℝ) + 1) := by
          refine sum_le_sum fun r _ => ?_
          have h1 : |sf3_mu r| ≤ 1 := sf3_mu_abs r
          have h2 : |sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ)) - sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))| ≤
              2 * ((K : ℝ) + 1) := by
            calc
              |sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ)) - sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))|
                ≤ |sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))| + |sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))| := abs_sub _ _
              _ ≤ ((K : ℝ) + 1) + ((K : ℝ) + 1) := add_le_add (hEK_bd _) (hEK_bd _)
              _ = 2 * ((K : ℝ) + 1) := by ring
          nlinarith [abs_nonneg (sf3_mu r)]
      _ ≤ (U : ℝ) * (2 * ((K : ℝ) + 1)) := by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : #(Ioc A U) ≤ U := (card_le_card (Ioc_subset_Ioc_left (Nat.zero_le A))).trans (by simp)
          exact_mod_cast hcard
  have hE_sq_int : IntegrableOn (fun x => (E x) ^ 2) (Set.Icc L0 R0) := by
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
      (C := ((U : ℝ) * (2 * ((K : ℝ) + 1))) ^ 2)).mono'
      ((hE_meas.pow_const 2).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg (E x))]
    have hb := hE_bd x
    rw [← sq_abs (E x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h_split_int :
      ∫ x in Set.Icc L0 R0, (∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2 ≤
        2 * (∫ x in Set.Icc L0 R0, (F x) ^ 2) + 2 * (∫ x in Set.Icc L0 R0, (E x) ^ 2) := by
    have hpt (x : ℝ) : (∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2 ≤ 2 * (F x) ^ 2 + 2 * (E x) ^ 2 := by
      rw [hdecomp x]
      nlinarith [sq_nonneg (F x - E x)]
    have hsum_int : IntegrableOn (fun x => (∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2) (Set.Icc L0 R0) := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := (U : ℝ) ^ 2)).mono' ?_ ?_
      · exact ((Finset.measurable_sum (Ioc A U) fun r _ =>
          measurable_const.mul (sf3_D_meas u (r ^ 2))).pow_const 2).aestronglyMeasurable
      · refine Eventually.of_forall fun x => ?_
        rw [Real.norm_of_nonneg (sq_nonneg (∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x))]
        have habs : |∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x| ≤ (U : ℝ) := by
          calc
            |∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x|
              ≤ ∑ r ∈ Ioc A U, |sf3_mu r| * |sf3_D u (r ^ 2) x| := by
                simpa only [abs_mul] using
                  abs_sum_le_sum_abs (fun r => sf3_mu r * sf3_D u (r ^ 2) x) (Ioc A U)
            _ ≤ ∑ _r ∈ Ioc A U, (1 : ℝ) := by
                refine sum_le_sum fun r _ => ?_
                calc
                  |sf3_mu r| * |sf3_D u (r ^ 2) x| ≤ 1 * 1 :=
                    mul_le_mul (sf3_mu_abs r) (sf3_D_abs u (r ^ 2) x) (abs_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
            _ ≤ (U : ℝ) := by
                rw [sum_const, nsmul_eq_mul, mul_one]
                have hcard : #(Ioc A U) ≤ U := (card_le_card (Ioc_subset_Ioc_left (Nat.zero_le A))).trans (by simp)
                exact_mod_cast hcard
        rw [← sq_abs (∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have h2FE : IntegrableOn (fun x => 2 * (F x) ^ 2 + 2 * (E x) ^ 2) (Set.Icc L0 R0) :=
      (hF_sq_int.const_mul 2).add (hE_sq_int.const_mul 2)
    calc
      ∫ x in Set.Icc L0 R0, (∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2
        ≤ ∫ x in Set.Icc L0 R0, (2 * (F x) ^ 2 + 2 * (E x) ^ 2) :=
          setIntegral_mono hsum_int h2FE hpt
      _ = 2 * (∫ x in Set.Icc L0 R0, (F x) ^ 2) + 2 * (∫ x in Set.Icc L0 R0, (E x) ^ 2) := by
          rw [integral_add (hF_sq_int.const_mul 2) (hE_sq_int.const_mul 2),
            MeasureTheory.integral_const_mul (2 : ℝ) (fun x => (F x) ^ 2),
            MeasureTheory.integral_const_mul (2 : ℝ) (fun x => (E x) ^ 2)]
  have hE_bound : 2 * ∫ x in Set.Icc L0 R0, (E x) ^ 2 ≤
      2 * (U : ℝ) ^ 2 * (W0 + (U : ℝ) ^ 2) / (K : ℝ) := by
    have hE_term_int (r : ℕ) (shift : ℝ) :
        IntegrableOn (fun x => (sf3_EK K ((x + shift) / ((r ^ 2 : ℕ) : ℝ))) ^ 2) (Set.Icc L0 R0) := by
      refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := ((K : ℝ) + 1) ^ 2)).mono' ?_ ?_
      · have hm : Measurable (fun x => (sf3_EK K ((x + shift) / ((r ^ 2 : ℕ) : ℝ))) ^ 2) :=
          (hEK_meas shift r).pow_const 2
        exact hm.aestronglyMeasurable
      · refine Eventually.of_forall fun x => ?_
        rw [Real.norm_of_nonneg (sq_nonneg (sf3_EK K ((x + shift) / ((r ^ 2 : ℕ) : ℝ))))]
        have hb := hEK_bd ((x + shift) / ((r ^ 2 : ℕ) : ℝ))
        rw [← sq_abs (sf3_EK K ((x + shift) / ((r ^ 2 : ℕ) : ℝ)))]
        exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hE_pt (x : ℝ) : (E x) ^ 2 ≤ 2 * (U : ℝ) * ∑ r ∈ Ioc A U,
        ((sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))) ^ 2 + (sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) ^ 2) := by
      have hcs : (E x) ^ 2 ≤ (#(Ioc A U) : ℝ) * ∑ r ∈ Ioc A U,
          (sf3_mu r * (sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ)) - sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ)))) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have hcard : (#(Ioc A U) : ℝ) ≤ (U : ℝ) := by
        exact_mod_cast (card_le_card (Ioc_subset_Ioc_left (Nat.zero_le A))).trans (by simp)
      refine hcs.trans ?_
      calc
        (#(Ioc A U) : ℝ) * ∑ r ∈ Ioc A U,
            (sf3_mu r * (sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ)) - sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ)))) ^ 2
          ≤ (U : ℝ) * ∑ r ∈ Ioc A U,
              (2 * ((sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))) ^ 2 + (sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) ^ 2)) := by
            refine mul_le_mul hcard (sum_le_sum fun r _ => ?_) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
            rw [mul_pow]
            have hmu_sq : (sf3_mu r) ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith [sf3_mu_abs r, abs_nonneg (sf3_mu r)]
            have hdiff_sq : (sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ)) - sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) ^ 2 ≤
                2 * ((sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))) ^ 2 + (sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) ^ 2) := by
              nlinarith [sq_nonneg (sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ)) + sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ)))]
            calc
              (sf3_mu r) ^ 2 * (sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ)) - sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) ^ 2
                ≤ 1 * (2 * ((sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))) ^ 2 + (sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) ^ 2)) :=
                  mul_le_mul hmu_sq hdiff_sq (sq_nonneg _) zero_le_one
              _ = 2 * ((sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))) ^ 2 + (sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) ^ 2) := one_mul _
        _ = 2 * (U : ℝ) * ∑ r ∈ Ioc A U,
              ((sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))) ^ 2 + (sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) ^ 2) := by
            rw [← mul_sum]; ring
    have hE_term0 (r : ℕ) :
        IntegrableOn (fun x => (sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))) ^ 2) (Set.Icc L0 R0) := by
      simpa only [add_zero] using hE_term_int r 0
    have hE_pair_int (r : ℕ) : IntegrableOn
        (fun x => (sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))) ^ 2 + (sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) ^ 2)
        (Set.Icc L0 R0) :=
      (hE_term0 r).add (hE_term_int r u)
    have hE_sum_int : IntegrableOn (fun x => ∑ r ∈ Ioc A U,
        ((sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))) ^ 2 + (sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) ^ 2)) (Set.Icc L0 R0) :=
      integrable_finsetSum (Ioc A U) fun r _ => hE_pair_int r
    have hrhs_int : IntegrableOn (fun x => 2 * (U : ℝ) * ∑ r ∈ Ioc A U,
        ((sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))) ^ 2 + (sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) ^ 2)) (Set.Icc L0 R0) :=
      hE_sum_int.const_mul (2 * (U : ℝ))
    have hE_int_le : ∫ x in Set.Icc L0 R0, (E x) ^ 2 ≤
        2 * (U : ℝ) * ∑ r ∈ Ioc A U,
          ((∫ x in Set.Icc L0 R0, (sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))) ^ 2) +
           (∫ x in Set.Icc L0 R0, (sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) ^ 2)) := by
      calc
        ∫ x in Set.Icc L0 R0, (E x) ^ 2
          ≤ ∫ x in Set.Icc L0 R0, 2 * (U : ℝ) * ∑ r ∈ Ioc A U,
              ((sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))) ^ 2 + (sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) ^ 2) :=
            setIntegral_mono hE_sq_int hrhs_int hE_pt
        _ = 2 * (U : ℝ) * ∑ r ∈ Ioc A U,
              ((∫ x in Set.Icc L0 R0, (sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))) ^ 2) +
               (∫ x in Set.Icc L0 R0, (sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) ^ 2)) := by
            rw [integral_const_mul, integral_finsetSum]
            · refine congrArg (2 * (U : ℝ) * ·) (sum_congr rfl fun r _ => ?_)
              rw [integral_add (hE_term0 r) (hE_term_int r u)]
            · intro r _
              exact (hE_term0 r).add (hE_term_int r u)
    have hper_r (r : ℕ) (hr : r ∈ Ioc A U) :
        (∫ x in Set.Icc L0 R0, (sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))) ^ 2) +
         (∫ x in Set.Icc L0 R0, (sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) ^ 2) ≤
        (W0 + (U : ℝ) ^ 2) / (Real.pi ^ 2 * (K : ℝ)) := by
      have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hr).1
      have hr2_pos : 0 < r ^ 2 := pow_pos hr0 2
      have hrU : (r : ℝ) ^ 2 ≤ (U : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_le_pow_left (mem_Ioc.mp hr).2 2
      have hI1 : ∫ x in Set.Icc L0 R0, (sf3_EK K (x / ((r ^ 2 : ℕ) : ℝ))) ^ 2 ≤
          (W0 + (U : ℝ) ^ 2) / (2 * Real.pi ^ 2 * (K : ℝ)) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLR]
        refine (sf3_EK_scaled_L2 K (r ^ 2) hK hr2_pos L0 R0 hLR).trans ?_
        have hr2_cast : ((r ^ 2 : ℕ) : ℝ) = (r : ℝ) ^ 2 := by push_cast; ring
        rw [hr2_cast]
        change (W0 + (r : ℝ) ^ 2) / (2 * Real.pi ^ 2 * (K : ℝ)) ≤
            (W0 + (U : ℝ) ^ 2) / (2 * Real.pi ^ 2 * (K : ℝ))
        exact div_le_div_of_nonneg_right (add_le_add le_rfl hrU) (by positivity)
      have hI2 : ∫ x in Set.Icc L0 R0, (sf3_EK K ((x + u) / ((r ^ 2 : ℕ) : ℝ))) ^ 2 ≤
          (W0 + (U : ℝ) ^ 2) / (2 * Real.pi ^ 2 * (K : ℝ)) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLR,
          intervalIntegral.integral_comp_add_right (fun y => (sf3_EK K (y / ((r ^ 2 : ℕ) : ℝ))) ^ 2) u]
        refine (sf3_EK_scaled_L2 K (r ^ 2) hK hr2_pos (L0 + u) (R0 + u) (by linarith)).trans ?_
        have hr2_cast : ((r ^ 2 : ℕ) : ℝ) = (r : ℝ) ^ 2 := by push_cast; ring
        rw [hr2_cast, show R0 + u - (L0 + u) = W0 by dsimp [W0]; ring]
        exact div_le_div_of_nonneg_right (add_le_add le_rfl hrU) (by positivity)
      calc
        _ ≤ (W0 + (U : ℝ) ^ 2) / (2 * Real.pi ^ 2 * (K : ℝ)) +
            (W0 + (U : ℝ) ^ 2) / (2 * Real.pi ^ 2 * (K : ℝ)) := add_le_add hI1 hI2
        _ = (W0 + (U : ℝ) ^ 2) / (Real.pi ^ 2 * (K : ℝ)) := by ring
    calc
      2 * ∫ x in Set.Icc L0 R0, (E x) ^ 2
        ≤ 4 * (U : ℝ) * ∑ _r ∈ Ioc A U, (W0 + (U : ℝ) ^ 2) / (Real.pi ^ 2 * (K : ℝ)) := by
          have := mul_le_mul_of_nonneg_left (hE_int_le.trans (mul_le_mul_of_nonneg_left (sum_le_sum hper_r) (by positivity))) (by norm_num : (0 : ℝ) ≤ 2)
          linarith
      _ ≤ 4 * (U : ℝ) ^ 2 * ((W0 + (U : ℝ) ^ 2) / (Real.pi ^ 2 * (K : ℝ))) := by
          rw [sum_const, nsmul_eq_mul]
          have hcard : (#(Ioc A U) : ℝ) ≤ (U : ℝ) := by
            exact_mod_cast (card_le_card (Ioc_subset_Ioc_left (Nat.zero_le A))).trans (by simp)
          calc
            4 * (U : ℝ) * ((#(Ioc A U) : ℝ) * ((W0 + (U : ℝ) ^ 2) / (Real.pi ^ 2 * (K : ℝ))))
              ≤ 4 * (U : ℝ) * ((U : ℝ) * ((W0 + (U : ℝ) ^ 2) / (Real.pi ^ 2 * (K : ℝ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
                  (by positivity)
            _ = 4 * (U : ℝ) ^ 2 * ((W0 + (U : ℝ) ^ 2) / (Real.pi ^ 2 * (K : ℝ))) := by ring
      _ ≤ 2 * (U : ℝ) ^ 2 * (W0 + (U : ℝ) ^ 2) / (K : ℝ) := by
          have hpi2 : (2 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
          rw [show 4 * (U : ℝ) ^ 2 * ((W0 + (U : ℝ) ^ 2) / (Real.pi ^ 2 * (K : ℝ))) =
            (2 * (U : ℝ) ^ 2 * (W0 + (U : ℝ) ^ 2) / (K : ℝ)) * (2 / Real.pi ^ 2) by ring]
          exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hpi2 (by positivity))
  let g : ℝ → ℝ := fun x => Real.exp (-Real.pi * (x - m0) ^ 2 / W0 ^ 2)
  let a : ℕ → ℕ → ℂ := fun r k => (sf3_mu r : ℂ) * sf3_cpos u (r ^ 2) k
  let Z : ℝ → ℂ := fun x =>
    ∑ r ∈ Ioc A U, ∑ k ∈ Icc 1 K, a r k * sf3_e ((k : ℝ) * x / ((r ^ 2 : ℕ) : ℝ))
  have hF_eq (x : ℝ) : F x = 2 * (Z x).re := by
    dsimp [F, Z, a]
    rw [Complex.re_sum, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hr0 : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hr).1
    have hdk := sf3_DK_eq_re u (pow_pos hr0 2) K x
    rw [hdk]
    have hsum_cast : (∑ k ∈ Icc 1 K, (sf3_mu r : ℂ) * sf3_cpos u (r ^ 2) k * sf3_e ((k : ℝ) * x / ((r ^ 2 : ℕ) : ℝ))) =
        (sf3_mu r : ℂ) * ∑ k ∈ Icc 1 K, sf3_cpos u (r ^ 2) k * sf3_e ((k : ℝ) * x / ((r ^ 2 : ℕ) : ℝ)) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => by ring
    rw [hsum_cast, Complex.re_ofReal_mul]
    ring
  have hg_lower (x : ℝ) (hx : x ∈ Set.Icc L0 R0) : (1 : ℝ) / 3 ≤ g x := by
    have hx_dist : |x - m0| ≤ W0 / 2 := by
      dsimp [m0, W0]
      rw [abs_le]
      exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
    have hexp_le : Real.pi * (x - m0) ^ 2 / W0 ^ 2 ≤ 1 := by
      have hsq : (x - m0) ^ 2 ≤ (W0 / 2) ^ 2 := by
        rw [← sq_abs (x - m0)]
        nlinarith [abs_nonneg (x - m0)]
      have h1 : Real.pi * (x - m0) ^ 2 / W0 ^ 2 ≤ Real.pi / 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hW_pos)]
        calc
          Real.pi * (x - m0) ^ 2 ≤ Real.pi * (W0 / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
          _ = Real.pi / 4 * W0 ^ 2 := by ring
      exact h1.trans (by linarith [Real.pi_lt_four])
    have hexp1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    calc
      (1 : ℝ) / 3 ≤ (Real.exp 1)⁻¹ := by
        rw [one_div]
        exact inv_anti₀ (Real.exp_pos 1) hexp1
      _ = Real.exp (-1) := (Real.exp_neg 1).symm
      _ ≤ g x := by
        dsimp [g]
        exact Real.exp_le_exp.mpr (by rw [neg_mul, neg_div]; linarith [hexp_le])
  have he_mul_conj (ξ1 ξ2 x : ℝ) :
      sf3_e (ξ1 * x) * starRingEnd ℂ (sf3_e (ξ2 * x)) =
        Complex.exp (2 * Real.pi * Complex.I * ((ξ1 - ξ2 : ℝ) : ℂ) * (x : ℂ)) := by
    unfold sf3_e
    rw [← Complex.exp_conj, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    congr 1; push_cast; ring
  let term_re (r1 r2 k1 k2 : ℕ) (x : ℝ) : ℝ :=
    (a r1 k1 * starRingEnd ℂ (a r2 k2) *
      ((g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
        (((k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ)))).re
  have hgZ_eq (x : ℝ) : g x * ‖Z x‖ ^ 2 =
      ∑ r1 ∈ Ioc A U, ∑ r2 ∈ Ioc A U, ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K, term_re r1 r2 k1 k2 x := by
    have hnorm_sq : (‖Z x‖ ^ 2 : ℝ) = (Z x * starRingEnd ℂ (Z x)).re := by
      rw [RCLike.mul_conj]; norm_cast
    rw [hnorm_sq, ← Complex.re_ofReal_mul]
    have hprod : Z x * starRingEnd ℂ (Z x) =
        ∑ r1 ∈ Ioc A U, ∑ r2 ∈ Ioc A U, ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K,
          a r1 k1 * starRingEnd ℂ (a r2 k2) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ)) := by
      dsimp [Z]
      rw [map_sum, sum_mul_sum]
      refine sum_congr rfl fun r1 _ => sum_congr rfl fun r2 _ => ?_
      rw [map_sum, sum_mul_sum]
      refine sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => ?_
      rw [map_mul]
      have harg1 : (k1 : ℝ) * x / ((r1 ^ 2 : ℕ) : ℝ) = ((k1 : ℝ) / (r1 : ℝ) ^ 2) * x := by
        push_cast; ring
      have harg2 : (k2 : ℝ) * x / ((r2 ^ 2 : ℕ) : ℝ) = ((k2 : ℝ) / (r2 : ℝ) ^ 2) * x := by
        push_cast; ring
      rw [harg1, harg2]
      have hm := he_mul_conj ((k1 : ℝ) / (r1 : ℝ) ^ 2) ((k2 : ℝ) / (r2 : ℝ) ^ 2) x
      calc
        a r1 k1 * sf3_e ((k1 : ℝ) / (r1 : ℝ) ^ 2 * x) *
            (starRingEnd ℂ (a r2 k2) * starRingEnd ℂ (sf3_e ((k2 : ℝ) / (r2 : ℝ) ^ 2 * x)))
          = a r1 k1 * starRingEnd ℂ (a r2 k2) *
              (sf3_e ((k1 : ℝ) / (r1 : ℝ) ^ 2 * x) * starRingEnd ℂ (sf3_e ((k2 : ℝ) / (r2 : ℝ) ^ 2 * x))) := by ring
        _ = _ := by rw [hm]
    rw [hprod, mul_sum, Complex.re_sum]
    refine sum_congr rfl fun r1 _ => ?_
    rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun r2 _ => ?_
    rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun k1 _ => ?_
    rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun k2 _ => ?_
    dsimp [term_re]
    congr 1; ring
  have hterm_int (r1 r2 k1 k2 : ℕ) :
      Integrable (term_re r1 r2 k1 k2) := by
    have hg0 := sf3_gaussian_integrable m0 W0 ((k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2) hW_pos
    exact (hg0.const_mul (a r1 k1 * starRingEnd ℂ (a r2 k2))).re
  have hgZ_int : Integrable (fun x => g x * ‖Z x‖ ^ 2) := by
    have : (fun x => g x * ‖Z x‖ ^ 2) = fun x =>
        ∑ r1 ∈ Ioc A U, ∑ r2 ∈ Ioc A U, ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K, term_re r1 r2 k1 k2 x :=
      funext hgZ_eq
    rw [this]
    exact integrable_finsetSum (Ioc A U) fun r1 _ =>
      integrable_finsetSum (Ioc A U) fun r2 _ =>
        integrable_finsetSum (Icc 1 K) fun k1 _ =>
          integrable_finsetSum (Icc 1 K) fun k2 _ => hterm_int r1 r2 k1 k2
  have hF_to_gZ : ∫ x in Set.Icc L0 R0, (F x) ^ 2 ≤ 12 * ∫ x : ℝ, g x * ‖Z x‖ ^ 2 := by
    have hpt : ∀ x ∈ Set.Icc L0 R0, (F x) ^ 2 ≤ 12 * (g x * ‖Z x‖ ^ 2) := by
      intro x hx
      rw [hF_eq x]
      have hre_sq : ((Z x).re) ^ 2 ≤ ‖Z x‖ ^ 2 := by
        rw [← sq_abs (Z x).re]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (Z x)) 2
      have hg_pos := hg_lower x hx
      calc
        (2 * (Z x).re) ^ 2 = 4 * ((Z x).re) ^ 2 := by ring
        _ ≤ 4 * ‖Z x‖ ^ 2 := mul_le_mul_of_nonneg_left hre_sq (by norm_num)
        _ ≤ 4 * (3 * g x * ‖Z x‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have : 1 ≤ 3 * g x := by linarith
            nlinarith [sq_nonneg ‖Z x‖]
        _ = 12 * (g x * ‖Z x‖ ^ 2) := by ring
    calc
      ∫ x in Set.Icc L0 R0, (F x) ^ 2
        ≤ ∫ x in Set.Icc L0 R0, 12 * (g x * ‖Z x‖ ^ 2) :=
          setIntegral_mono_on hF_sq_int (hgZ_int.integrableOn.const_mul 12) measurableSet_Icc hpt
      _ = 12 * ∫ x in Set.Icc L0 R0, g x * ‖Z x‖ ^ 2 := integral_const_mul _ _
      _ ≤ 12 * ∫ x in Set.univ, g x * ‖Z x‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact setIntegral_mono_set hgZ_int.integrableOn
            (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
            (Eventually.of_forall fun _ hx => Set.mem_univ _)
      _ = 12 * ∫ x : ℝ, g x * ‖Z x‖ ^ 2 := by rw [setIntegral_univ]
  have hgZ_sum_bound : ∫ x : ℝ, g x * ‖Z x‖ ^ 2 ≤
      W0 * ∑ r1 ∈ Ioc A U, ∑ r2 ∈ Ioc A U, ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K,
        ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ *
          Real.exp (-Real.pi * W0 ^ 2 * ((k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2) ^ 2) := by
    have heq_int : ∫ x : ℝ, g x * ‖Z x‖ ^ 2 =
        ∑ r1 ∈ Ioc A U, ∑ r2 ∈ Ioc A U, ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K,
          ∫ x : ℝ, term_re r1 r2 k1 k2 x := by
      simp_rw [hgZ_eq]
      rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ =>
        integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hterm_int _ _ _ _)]
      refine sum_congr rfl fun r1 _ => ?_
      rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ =>
        integrable_finsetSum _ fun _ _ => hterm_int _ _ _ _)]
      refine sum_congr rfl fun r2 _ => ?_
      rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => hterm_int _ _ _ _)]
      refine sum_congr rfl fun k1 _ => ?_
      exact integral_finsetSum _ fun k2 _ => hterm_int _ _ _ _
    rw [heq_int, mul_sum]
    refine sum_le_sum fun r1 _ => ?_; rw [mul_sum]
    refine sum_le_sum fun r2 _ => ?_; rw [mul_sum]
    refine sum_le_sum fun k1 _ => ?_; rw [mul_sum]
    refine sum_le_sum fun k2 _ => ?_
    let ξ := (k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2
    have hg0 := sf3_gaussian_integrable m0 W0 ξ hW_pos
    have hre_comm : ∫ x : ℝ, term_re r1 r2 k1 k2 x =
        (a r1 k1 * starRingEnd ℂ (a r2 k2) *
          ∫ x : ℝ, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))).re := by
      have hg1 : Integrable (fun x : ℝ => (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) :=
        hg0
      have h1 : ∫ x : ℝ, RCLike.re ((a r1 k1 * starRingEnd ℂ (a r2 k2)) *
          ((g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) =
        RCLike.re (∫ x : ℝ, (a r1 k1 * starRingEnd ℂ (a r2 k2)) *
          ((g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))) :=
        integral_re (hg1.const_mul _)
      rw [MeasureTheory.integral_const_mul] at h1
      exact h1
    rw [hre_comm]
    have ha1 : ‖a r1 k1‖ ≤ ‖sf3_cpos u (r1 ^ 2) k1‖ := by
      dsimp [a]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (sf3_mu_abs r1)
    have ha2 : ‖starRingEnd ℂ (a r2 k2)‖ ≤ ‖sf3_cpos u (r2 ^ 2) k2‖ := by
      rw [RCLike.norm_conj]
      dsimp [a]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (sf3_mu_abs r2)
    have hgf := sf3_gaussian_fourier m0 W0 ξ hW_pos
    calc
      (a r1 k1 * starRingEnd ℂ (a r2 k2) *
          ∫ x : ℝ, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))).re
        ≤ |(a r1 k1 * starRingEnd ℂ (a r2 k2) *
            ∫ x : ℝ, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))).re| := le_abs_self _
      _ ≤ ‖a r1 k1 * starRingEnd ℂ (a r2 k2) *
            ∫ x : ℝ, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖a r1 k1‖ * ‖starRingEnd ℂ (a r2 k2)‖ *
            ‖∫ x : ℝ, (g x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ * (W0 * Real.exp (-Real.pi * W0 ^ 2 * ξ ^ 2)) := by
          rw [hgf]
          exact mul_le_mul_of_nonneg_right (mul_le_mul ha1 ha2 (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = W0 * (‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ * Real.exp (-Real.pi * W0 ^ 2 * ξ ^ 2)) := by ring
  have hfreq_split :
      (∑ r1 ∈ Ioc A U, ∑ r2 ∈ Ioc A U, ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K,
        ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ *
          Real.exp (-Real.pi * W0 ^ 2 * ((k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2) ^ 2)) ≤
      C_d * u / (A : ℝ) +
      2 * ((Nat.log 2 U : ℝ) + 1) ^ 2 *
        (200000 * u * (U : ℝ) ^ 2 * θ +
         65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
         1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) +
      (N_tail.factorial : ℝ) * (U : ℝ) ^ 2 * (K : ℝ) ^ 2 /
        (Real.pi * (W0 * θ) ^ 2) ^ N_tail := by
    let tail_exp : ℝ := (N_tail.factorial : ℝ) / (Real.pi * (W0 * θ) ^ 2) ^ N_tail
    have hfac_pos : (0 : ℝ) < (N_tail.factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos N_tail)
    have hpos_t : 0 ≤ tail_exp :=
      div_nonneg hfac_pos.le (pow_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _)) N_tail)
    have hpt_split (r1 r2 k1 k2 : ℕ) (hr1 : r1 ∈ Ioc A U) (hr2 : r2 ∈ Ioc A U)
        (hk1 : k1 ∈ Icc 1 K) (hk2 : k2 ∈ Icc 1 K) :
        ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ *
          Real.exp (-Real.pi * W0 ^ 2 * ((k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2) ^ 2) ≤
        (if (k1 : ℝ) / (r1 : ℝ) ^ 2 = (k2 : ℝ) / (r2 : ℝ) ^ 2 then
          ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ else 0) +
        (if 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
            |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ then
          ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ else 0) +
        tail_exp := by
      let ξ := (k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2
      change ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ *
          Real.exp (-Real.pi * W0 ^ 2 * ξ ^ 2) ≤
        (if (k1 : ℝ) / (r1 : ℝ) ^ 2 = (k2 : ℝ) / (r2 : ℝ) ^ 2 then
          ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ else 0) +
        (if 0 < |ξ| ∧ |ξ| ≤ θ then
          ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ else 0) +
        tail_exp
      have hhexp_le_one : Real.exp (-Real.pi * W0 ^ 2 * ξ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg W0))
            (sq_nonneg ξ))
      have hmain : ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ *
          Real.exp (-Real.pi * W0 ^ 2 * ξ ^ 2) ≤
          ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ :=
        mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hhexp_le_one
      by_cases h0 : (k1 : ℝ) / (r1 : ℝ) ^ 2 = (k2 : ℝ) / (r2 : ℝ) ^ 2
      · have hnot0 : ¬ (0 < |ξ| ∧ |ξ| ≤ θ) := by
          intro h
          have hξ0 : |ξ| = 0 := by dsimp only [ξ]; rw [sub_eq_zero.mpr h0, abs_zero]
          linarith [h.1]
        rw [if_pos h0, if_neg hnot0]
        linarith [hmain, hpos_t]
      · have hξ_pos : 0 < |ξ| := abs_pos.mpr (sub_ne_zero.mpr h0)
        by_cases hnear : |ξ| ≤ θ
        · rw [if_neg h0, if_pos ⟨hξ_pos, hnear⟩]
          linarith [hmain, hpos_t]
        · have hfar : θ < |ξ| := lt_of_not_ge hnear
          have harg_ge : Real.pi * (W0 * θ) ^ 2 ≤ Real.pi * W0 ^ 2 * ξ ^ 2 := by
            have hsq : θ ^ 2 ≤ ξ ^ 2 := by
              rw [← sq_abs ξ]
              exact pow_le_pow_left₀ hθ.le hfar.le 2
            calc
              Real.pi * (W0 * θ) ^ 2 = Real.pi * W0 ^ 2 * θ ^ 2 := by ring
              _ ≤ Real.pi * W0 ^ 2 * ξ ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (mul_nonneg Real.pi_pos.le (sq_nonneg W0))
          have hexp_tail : Real.exp (-Real.pi * W0 ^ 2 * ξ ^ 2) ≤ tail_exp := by
            have hpos_p : 0 < Real.pi * (W0 * θ) ^ 2 :=
              mul_pos Real.pi_pos (sq_pos_of_pos (mul_pos hW_pos hθ))
            have h1 := sf3_exp_tail_le N_tail (Real.pi * (W0 * θ) ^ 2) (Real.pi * W0 ^ 2 * ξ ^ 2) hpos_p harg_ge
            dsimp only [tail_exp]
            rwa [show -(Real.pi * W0 ^ 2 * ξ ^ 2) = -Real.pi * W0 ^ 2 * ξ ^ 2 by ring] at h1
          have hc1 : ‖sf3_cpos u (r1 ^ 2) k1‖ ≤ 1 := by
            have hr1_pos : 0 < r1 := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hr1).1
            have hk1_pos : 1 ≤ k1 := (mem_Icc.mp hk1).1
            refine (sf3_cpos_norm_le_inv (by linarith) (pow_pos hr1_pos 2) hk1_pos).trans ?_
            have hk1_r : (1 : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast hk1_pos
            exact div_le_one_of_le₀ hk1_r (by linarith)
          have hc2 : ‖sf3_cpos u (r2 ^ 2) k2‖ ≤ 1 := by
            have hr2_pos : 0 < r2 := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hr2).1
            have hk2_pos : 1 ≤ k2 := (mem_Icc.mp hk2).1
            refine (sf3_cpos_norm_le_inv (by linarith) (pow_pos hr2_pos 2) hk2_pos).trans ?_
            have hk2_r : (1 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hk2_pos
            exact div_le_one_of_le₀ hk2_r (by linarith)
          have hc12 : ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ ≤ 1 := by
            calc
              _ ≤ 1 * 1 := mul_le_mul hc1 hc2 (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have hnot : ¬ (0 < |ξ| ∧ |ξ| ≤ θ) := fun h => hnear h.2
          rw [if_neg h0, if_neg hnot]
          calc
            ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ * Real.exp (-Real.pi * W0 ^ 2 * ξ ^ 2)
              ≤ 1 * tail_exp := mul_le_mul hc12 hexp_tail (Real.exp_pos _).le zero_le_one
            _ = 0 + 0 + tail_exp := by rw [one_mul, zero_add, zero_add]
    have hsum_le :
        (∑ r1 ∈ Ioc A U, ∑ r2 ∈ Ioc A U, ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K,
          ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ *
            Real.exp (-Real.pi * W0 ^ 2 * ((k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2) ^ 2)) ≤
        (∑ r1 ∈ Ioc A U, ∑ r2 ∈ Ioc A U, ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K,
          if (k1 : ℝ) / (r1 : ℝ) ^ 2 = (k2 : ℝ) / (r2 : ℝ) ^ 2 then
            ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ else 0) +
        (∑ r1 ∈ Ioc A U, ∑ r2 ∈ Ioc A U, ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K,
          if 0 < |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ∧
              |(k1 : ℝ) / (r1 : ℝ) ^ 2 - (k2 : ℝ) / (r2 : ℝ) ^ 2| ≤ θ then
            ‖sf3_cpos u (r1 ^ 2) k1‖ * ‖sf3_cpos u (r2 ^ 2) k2‖ else 0) +
        (∑ _r1 ∈ Ioc A U, ∑ _r2 ∈ Ioc A U, ∑ _k1 ∈ Icc 1 K, ∑ _k2 ∈ Icc 1 K, tail_exp) := by
      simp_rw [← sum_add_distrib]
      exact sum_le_sum fun r1 hr1 => sum_le_sum fun r2 hr2 =>
        sum_le_sum fun k1 hk1 => sum_le_sum fun k2 hk2 => hpt_split r1 r2 k1 k2 hr1 hr2 hk1 hk2
    have h1 := hdiag u hu A U K hA hAU
    have h2 := sf3_near_bound u θ A U K T0 T1 hu hA hAU hθ hθ_u hθ_Z hA_u hT0 hT01 hT1_u
    have h3 : (∑ _r1 ∈ Ioc A U, ∑ _r2 ∈ Ioc A U, ∑ _k1 ∈ Icc 1 K, ∑ _k2 ∈ Icc 1 K, tail_exp) ≤
        (N_tail.factorial : ℝ) * (U : ℝ) ^ 2 * (K : ℝ) ^ 2 / (Real.pi * (W0 * θ) ^ 2) ^ N_tail := by
      simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard_r : (#(Ioc A U) : ℝ) ≤ (U : ℝ) := by
        exact_mod_cast (card_le_card (Ioc_subset_Ioc_left (Nat.zero_le A))).trans (by simp)
      have hcard_k : ((K + 1 - 1 : ℕ) : ℝ) = (K : ℝ) := by
        have : K + 1 - 1 = K := by omega
        rw [this]
      rw [hcard_k]
      calc
        (#(Ioc A U) : ℝ) * ((#(Ioc A U) : ℝ) * ((K : ℝ) * ((K : ℝ) * tail_exp)))
          ≤ (U : ℝ) * ((U : ℝ) * ((K : ℝ) * ((K : ℝ) * tail_exp))) :=
            mul_le_mul hcard_r (mul_le_mul hcard_r le_rfl (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hpos_t)) (Nat.cast_nonneg _))
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hpos_t))) (Nat.cast_nonneg _)
        _ = (N_tail.factorial : ℝ) * (U : ℝ) ^ 2 * (K : ℝ) ^ 2 / (Real.pi * (W0 * θ) ^ 2) ^ N_tail := by
            dsimp only [tail_exp]
            have halg (a b u1 k1 : ℝ) : u1 * (u1 * (k1 * (k1 * (a / b)))) = a * u1 ^ 2 * k1 ^ 2 / b := by ring
            exact halg _ _ _ _
    exact hsum_le.trans (add_le_add (add_le_add h1 h2) h3)
  calc
    ∫ x in Set.Icc L0 R0, (∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2
      ≤ 2 * (∫ x in Set.Icc L0 R0, (F x) ^ 2) + 2 * (∫ x in Set.Icc L0 R0, (E x) ^ 2) := h_split_int
    _ ≤ 2 * (12 * ∫ x : ℝ, g x * ‖Z x‖ ^ 2) + 2 * (U : ℝ) ^ 2 * (W0 + (U : ℝ) ^ 2) / (K : ℝ) :=
        (add_le_add (mul_le_mul_of_nonneg_left hF_to_gZ (by norm_num : (0 : ℝ) ≤ 2)) hE_bound)
    _ ≤ 24 * (W0 * (C_d * u / (A : ℝ) +
          2 * ((Nat.log 2 U : ℝ) + 1) ^ 2 *
            (200000 * u * (U : ℝ) ^ 2 * θ +
             65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
             1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) +
          (N_tail.factorial : ℝ) * (U : ℝ) ^ 2 * (K : ℝ) ^ 2 /
            (Real.pi * (W0 * θ) ^ 2) ^ N_tail)) +
        2 * (U : ℝ) ^ 2 * (W0 + (U : ℝ) ^ 2) / (K : ℝ) := by
        have := mul_le_mul_of_nonneg_left (hgZ_sum_bound.trans (mul_le_mul_of_nonneg_left hfreq_split hW_pos.le)) (by norm_num : (0 : ℝ) ≤ 24)
        linarith
    _ = _ := by dsimp only [W0]; rw [← mul_assoc]



lemma sf3_mid_L2 :
    ∃ C_d : ℝ, 0 < C_d ∧
    ∀ (L0 R0 u θ : ℝ) (A U K T0 T1 : ℕ),
      L0 ≤ R0 → 0 < R0 - L0 → 1 ≤ u → 1 ≤ A → A ≤ U → 1 ≤ K →
      0 < θ → θ ≤ 1 / (16 * u) → 4 * (U : ℝ) ^ 2 * θ ≤ 1 / 2 →
      2 * u ≤ ((A : ℝ) / 2) ^ 2 → 1 ≤ T0 → T0 ≤ T1 → u ≤ (T1 : ℝ) ^ 2 →
      ∫ x in Set.Icc L0 R0, (∑ r ∈ Ioc A U, sf3_mu r * sf3_D u (r ^ 2) x) ^ 2 ≤
        24 * (R0 - L0) * (C_d * u / (A : ℝ) +
          2 * ((Nat.log 2 U : ℝ) + 1) ^ 2 *
            (200000 * u * (U : ℝ) ^ 2 * θ +
             65536 * u * (T1 : ℝ) ^ 2 * (U : ℝ) ^ 2 * θ / (T0 : ℝ) ^ 3 +
             1024 * u / (T1 : ℝ) + 1024 * (T0 : ℝ) * ((Nat.log 2 K : ℝ) + 2)) +
          ((300 : ℕ).factorial : ℝ) * (U : ℝ) ^ 2 * (K : ℝ) ^ 2 /
            (Real.pi * ((R0 - L0) * θ) ^ 2) ^ 300) +
        2 * (U : ℝ) ^ 2 * ((R0 - L0) + (U : ℝ) ^ 2) / (K : ℝ) :=
  sf3_mid_L2_aux 300

end

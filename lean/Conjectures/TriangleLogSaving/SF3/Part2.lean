import Conjectures.TriangleLogSaving.SF3.Part1
import Conjectures.TriangleLogSaving.SF2

open Finset MeasureTheory Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

def sf3_SK (K : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 K, -Real.sin (2 * Real.pi * (k : ℝ) * t) / (Real.pi * (k : ℝ))

def sf3_EK (K : ℕ) (t : ℝ) : ℝ := (Int.fract t - 1 / 2) - sf3_SK K t

lemma sf3_SK_periodic (K : ℕ) : Function.Periodic (sf3_SK K) 1 := by
  intro t
  unfold sf3_SK
  refine sum_congr rfl fun k _ => ?_
  have h1 : 2 * Real.pi * (k : ℝ) * (t + 1) = 2 * Real.pi * (k : ℝ) * t + (k : ℕ) * (2 * Real.pi) := by ring
  rw [h1, Real.sin_add_nat_mul_two_pi]

lemma sf3_EK_periodic (K : ℕ) : Function.Periodic (sf3_EK K) 1 := by
  intro t
  unfold sf3_EK
  rw [Int.fract_add_one, sf3_SK_periodic K t]

lemma sf3_int_poly_sq :
    ∫ t in (0 : ℝ)..1, (t - 1 / 2) ^ 2 = 1 / 12 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => (x - 1 / 2) ^ 3 / 3) ((t - 1 / 2) ^ 2) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 t := (hasDerivAt_id t).sub_const _
    have h2 := h1.pow 3
    simpa [mul_comm] using h2.div_const 3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

lemma sf3_int_poly_sin (k : ℕ) (hk : 1 ≤ k) :
    ∫ t in (0 : ℝ)..1, (t - 1 / 2) * Real.sin (2 * Real.pi * (k : ℝ) * t) =
      -1 / (2 * Real.pi * (k : ℝ)) := by
  have hk0 : (2 * Real.pi * (k : ℝ)) ≠ 0 := by positivity
  let F : ℝ → ℝ := fun x =>
    -(x - 1 / 2) * Real.cos (2 * Real.pi * (k : ℝ) * x) / (2 * Real.pi * (k : ℝ)) +
    Real.sin (2 * Real.pi * (k : ℝ) * x) / (2 * Real.pi * (k : ℝ)) ^ 2
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((t - 1 / 2) * Real.sin (2 * Real.pi * (k : ℝ) * t)) t := by
    intro t _
    have ha : HasDerivAt (fun x : ℝ => -(x - 1 / 2)) (-1) t :=
      ((hasDerivAt_id t).sub_const _).neg
    have hlin : HasDerivAt (fun x : ℝ => 2 * Real.pi * (k : ℝ) * x) (2 * Real.pi * (k : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (k : ℝ))
    have hcos : HasDerivAt (fun x : ℝ => Real.cos (2 * Real.pi * (k : ℝ) * x))
        (-Real.sin (2 * Real.pi * (k : ℝ) * t) * (2 * Real.pi * (k : ℝ))) t :=
      (Real.hasDerivAt_cos _).comp t hlin
    have hsin : HasDerivAt (fun x : ℝ => Real.sin (2 * Real.pi * (k : ℝ) * x))
        (Real.cos (2 * Real.pi * (k : ℝ) * t) * (2 * Real.pi * (k : ℝ))) t :=
      (Real.hasDerivAt_sin _).comp t hlin
    have hmul := (ha.mul hcos).div_const (2 * Real.pi * (k : ℝ))
    have hadd := hmul.add (hsin.div_const ((2 * Real.pi * (k : ℝ)) ^ 2))
    convert hadd using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by apply Continuous.intervalIntegrable; fun_prop)]
  dsimp [F]
  have hsin1 : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (k : ℝ) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
  have hcos1 : Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
    rw [show 2 * Real.pi * (k : ℝ) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.cos_nat_mul_pi, pow_mul]
    norm_num
  simp only [mul_one, mul_zero, Real.sin_zero, Real.cos_zero, zero_div, sub_zero, hsin1, hcos1]
  ring

lemma sf3_int_sin_sin (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (k : ℝ) * t) * Real.sin (2 * Real.pi * (l : ℝ) * t) =
      if k = l then 1 / 2 else 0 := by
  split_ifs with hkl
  · subst hkl
    have hk0 : (4 * Real.pi * (k : ℝ)) ≠ 0 := by positivity
    let F : ℝ → ℝ := fun x => x / 2 - Real.sin (4 * Real.pi * (k : ℝ) * x) / (8 * Real.pi * (k : ℝ))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.sin (2 * Real.pi * (k : ℝ) * t) * Real.sin (2 * Real.pi * (k : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const 2
      have hlin : HasDerivAt (fun x : ℝ => 4 * Real.pi * (k : ℝ) * x) (4 * Real.pi * (k : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (4 * Real.pi * (k : ℝ))
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (4 * Real.pi * (k : ℝ) * x))
          (Real.cos (4 * Real.pi * (k : ℝ) * t) * (4 * Real.pi * (k : ℝ))) t :=
        (Real.hasDerivAt_sin _).comp t hlin
      have hsub := h1.sub (hsin.div_const (8 * Real.pi * (k : ℝ)))
      convert hsub using 1
      have hcos : Real.cos (4 * Real.pi * (k : ℝ) * t) =
          1 - 2 * Real.sin (2 * Real.pi * (k : ℝ) * t) ^ 2 := by
        rw [show 4 * Real.pi * (k : ℝ) * t = 2 * (2 * Real.pi * (k : ℝ) * t) by ring, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (k : ℝ) * t)]
      rw [hcos]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by apply Continuous.intervalIntegrable; fun_prop)]
    dsimp [F]
    have hsin1 : Real.sin (4 * Real.pi * (k : ℝ)) = 0 := by
      rw [show 4 * Real.pi * (k : ℝ) = ((4 * k : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
    simp [mul_one, mul_zero, Real.sin_zero, hsin1]
  · let d1 : ℤ := (k : ℤ) - (l : ℤ)
    let d2 : ℤ := (k : ℤ) + (l : ℤ)
    have hd1 : (d1 : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (by exact_mod_cast hkl)
    have hd2 : (d2 : ℝ) ≠ 0 := by
      have : (0 : ℤ) < d2 := by dsimp [d2]; omega
      exact_mod_cast this.ne'
    let F : ℝ → ℝ := fun x =>
      Real.sin (2 * Real.pi * (d1 : ℝ) * x) / (4 * Real.pi * (d1 : ℝ)) -
      Real.sin (2 * Real.pi * (d2 : ℝ) * x) / (4 * Real.pi * (d2 : ℝ))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.sin (2 * Real.pi * (k : ℝ) * t) * Real.sin (2 * Real.pi * (l : ℝ) * t)) t := by
      intro t _
      have hlin1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * (d1 : ℝ) * x) (2 * Real.pi * (d1 : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (d1 : ℝ))
      have hlin2 : HasDerivAt (fun x : ℝ => 2 * Real.pi * (d2 : ℝ) * x) (2 * Real.pi * (d2 : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (d2 : ℝ))
      have h1 := ((Real.hasDerivAt_sin _).comp t hlin1).div_const (4 * Real.pi * (d1 : ℝ))
      have h2 := ((Real.hasDerivAt_sin _).comp t hlin2).div_const (4 * Real.pi * (d2 : ℝ))
      convert h1.sub h2 using 1
      · rfl
      have htrig : Real.cos (2 * Real.pi * (d1 : ℝ) * t) - Real.cos (2 * Real.pi * (d2 : ℝ) * t) =
          2 * Real.sin (2 * Real.pi * (k : ℝ) * t) * Real.sin (2 * Real.pi * (l : ℝ) * t) := by
        have h1' : 2 * Real.pi * (d1 : ℝ) * t = 2 * Real.pi * (k : ℝ) * t - 2 * Real.pi * (l : ℝ) * t := by
          dsimp [d1]; push_cast; ring
        have h2' : 2 * Real.pi * (d2 : ℝ) * t = 2 * Real.pi * (k : ℝ) * t + 2 * Real.pi * (l : ℝ) * t := by
          dsimp [d2]; push_cast; ring
        rw [h1', h2', Real.cos_sub, Real.cos_add]
        ring
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hcos1 : Real.cos (2 * Real.pi * (d1 : ℝ) * t) * (2 * Real.pi * (d1 : ℝ)) /
          (4 * Real.pi * (d1 : ℝ)) = Real.cos (2 * Real.pi * (d1 : ℝ) * t) / 2 := by field_simp; ring
      have hcos2 : Real.cos (2 * Real.pi * (d2 : ℝ) * t) * (2 * Real.pi * (d2 : ℝ)) /
          (4 * Real.pi * (d2 : ℝ)) = Real.cos (2 * Real.pi * (d2 : ℝ) * t) / 2 := by field_simp; ring
      rw [hcos1, hcos2]
      linarith [htrig]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by apply Continuous.intervalIntegrable; fun_prop)]
    dsimp [F]
    have hsin1 : Real.sin (2 * Real.pi * (d1 : ℝ)) = 0 := by
      rw [show 2 * Real.pi * (d1 : ℝ) = ((2 * d1 : ℤ) : ℝ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]
    have hsin2 : Real.sin (2 * Real.pi * (d2 : ℝ)) = 0 := by
      rw [show 2 * Real.pi * (d2 : ℝ) = ((2 * d2 : ℤ) : ℝ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]
    simp [mul_one, mul_zero, Real.sin_zero, hsin1, hsin2]

lemma sf3_EK_L2 (K : ℕ) (hK : 1 ≤ K) :
    ∫ t in (0 : ℝ)..1, (sf3_EK K t) ^ 2 ≤ 1 / (2 * Real.pi ^ 2 * (K : ℝ)) := by
  have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      (sf3_EK K t) ^ 2 = (t - 1 / 2 - sf3_SK K t) ^ 2 := by
    have hne1 : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), t ≠ (1 : ℝ) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
      have hmem : ∀ᵐ t : ℝ, t ∉ ({(1 : ℝ)} : Set ℝ) := ae_iff.mpr (by simpa using hnull)
      filter_upwards [hmem] with t ht _
      simpa using ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with t ht ht1
    have hco : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1.le, lt_of_le_of_ne ht.2 ht1⟩
    unfold sf3_EK
    rw [Int.fract_eq_self.mpr hco]
  have hcongr : ∫ t in (0 : ℝ)..1, (sf3_EK K t) ^ 2 = ∫ t in (0 : ℝ)..1, (t - 1 / 2 - sf3_SK K t) ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae hae
  rw [hcongr]
  have hcontS : Continuous (sf3_SK K) := by
    unfold sf3_SK
    exact continuous_finsetSum _ fun k _ =>
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg.div_const _
  have hexp : ∀ t : ℝ, (t - 1 / 2 - sf3_SK K t) ^ 2 =
      (t - 1 / 2) ^ 2 - 2 * (t - 1 / 2) * sf3_SK K t + (sf3_SK K t) ^ 2 := fun t => by ring
  simp_rw [hexp]
  have hi1 : IntervalIntegrable (fun t : ℝ => (t - 1 / 2) ^ 2) volume 0 1 :=
    ((continuous_id.sub continuous_const).pow 2).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t : ℝ => 2 * (t - 1 / 2) * sf3_SK K t) volume 0 1 :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).mul hcontS).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun t : ℝ => (sf3_SK K t) ^ 2) volume 0 1 :=
    (hcontS.pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    sf3_int_poly_sq]
  have hcross : ∫ t in (0 : ℝ)..1, 2 * (t - 1 / 2) * sf3_SK K t =
      ∑ k ∈ Icc 1 K, 1 / (Real.pi ^ 2 * (k : ℝ) ^ 2) := by
    have hsum : ∀ t : ℝ, 2 * (t - 1 / 2) * sf3_SK K t =
        ∑ k ∈ Icc 1 K, (-2 / (Real.pi * (k : ℝ))) * ((t - 1 / 2) * Real.sin (2 * Real.pi * (k : ℝ) * t)) := by
      intro t; unfold sf3_SK; rw [mul_sum]
      refine sum_congr rfl fun k _ => by ring
    simp_rw [hsum]
    have hint_k (k : ℕ) : IntervalIntegrable
        (fun t : ℝ => (-2 / (Real.pi * (k : ℝ))) * ((t - 1 / 2) * Real.sin (2 * Real.pi * (k : ℝ) * t)))
        volume 0 1 :=
      (continuous_const.mul ((continuous_id.sub continuous_const).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum (fun k _ => hint_k k)]
    refine sum_congr rfl fun k hk => ?_
    rw [intervalIntegral.integral_const_mul, sf3_int_poly_sin k (mem_Icc.mp hk).1]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hk0 : (k : ℝ) ≠ 0 := by have hk1 := (mem_Icc.mp hk).1; positivity
    field_simp
  have hsqS : ∫ t in (0 : ℝ)..1, (sf3_SK K t) ^ 2 =
      ∑ k ∈ Icc 1 K, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) := by
    have hsum : ∀ t : ℝ, (sf3_SK K t) ^ 2 =
        ∑ k ∈ Icc 1 K, ∑ l ∈ Icc 1 K,
          (1 / (Real.pi ^ 2 * (k : ℝ) * (l : ℝ))) *
            (Real.sin (2 * Real.pi * (k : ℝ) * t) * Real.sin (2 * Real.pi * (l : ℝ) * t)) := by
      intro t; unfold sf3_SK; rw [sq, sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ => by ring
    simp_rw [hsum]
    have hint_kl (k l : ℕ) : IntervalIntegrable (fun t => (1 / (Real.pi ^ 2 * (k : ℝ) * (l : ℝ))) *
        (Real.sin (2 * Real.pi * (k : ℝ) * t) * Real.sin (2 * Real.pi * (l : ℝ) * t))) volume 0 1 :=
      (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
    have hint_k_sum (k : ℕ) : IntervalIntegrable (fun t : ℝ => ∑ l ∈ Icc 1 K,
        (1 / (Real.pi ^ 2 * (k : ℝ) * (l : ℝ))) *
          (Real.sin (2 * Real.pi * (k : ℝ) * t) * Real.sin (2 * Real.pi * (l : ℝ) * t))) volume 0 1 := by
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Icc 1 K) (fun l _ => hint_kl k l)
    rw [intervalIntegral.integral_finsetSum (fun k _ => hint_k_sum k)]
    refine sum_congr rfl fun k hk => ?_
    rw [intervalIntegral.integral_finsetSum (fun l _ => hint_kl k l)]
    have hinner (l : ℕ) (hl : l ∈ Icc 1 K) :
        ∫ t in (0 : ℝ)..1, (1 / (Real.pi ^ 2 * (k : ℝ) * (l : ℝ))) *
          (Real.sin (2 * Real.pi * (k : ℝ) * t) * Real.sin (2 * Real.pi * (l : ℝ) * t)) =
        if k = l then 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) else 0 := by
      rw [intervalIntegral.integral_const_mul, sf3_int_sin_sin k l (mem_Icc.mp hk).1 (mem_Icc.mp hl).1]
      split_ifs with hkl
      · subst hkl; ring
      · simp
    rw [Finset.sum_congr rfl fun l hl => hinner l hl]
    rw [sum_ite_eq (Icc 1 K) k (fun _ => 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)), if_pos hk]
  rw [hcross, hsqS]
  have hcomb : 1 / 12 - ∑ k ∈ Icc 1 K, 1 / (Real.pi ^ 2 * (k : ℝ) ^ 2) +
      ∑ k ∈ Icc 1 K, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) =
      1 / 12 - ∑ k ∈ Icc 1 K, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) := by
    have h2 : ∑ k ∈ Icc 1 K, 1 / (Real.pi ^ 2 * (k : ℝ) ^ 2) =
        2 * ∑ k ∈ Icc 1 K, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) := by
      rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
    linarith
  rw [hcomb]
  have hzeta : HasSum (fun n : ℕ => 1 / (2 * Real.pi ^ 2 * (n : ℝ) ^ 2)) (1 / 12) := by
    have h1 := hasSum_zeta_two.mul_left (1 / (2 * Real.pi ^ 2))
    convert h1 using 1
    · ext n; ring
    · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp; ring
  have htail (L : ℕ) (hKL : K ≤ L) :
      (∑ n ∈ range (L + 1), 1 / (2 * Real.pi ^ 2 * (n : ℝ) ^ 2)) -
        (∑ k ∈ Icc 1 K, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) ≤
      1 / (2 * Real.pi ^ 2 * (K : ℝ)) := by
    have hr : ∑ n ∈ range (L + 1), 1 / (2 * Real.pi ^ 2 * (n : ℝ) ^ 2) =
        ∑ k ∈ Icc 1 L, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) := by
      rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ L + 1), sum_range_one]
      have he : Ico 1 (L + 1) = Icc 1 L := by ext n; simp [Nat.lt_succ_iff]
      simp [he]
    rw [hr]
    have hsub : Icc 1 K ⊆ Icc 1 L := Icc_subset_Icc_right hKL
    have hs : Icc 1 L \ Icc 1 K = Ioc K L := by ext n; simp; omega
    rw [← sum_sdiff hsub, add_sub_cancel_right, hs]
    calc
      ∑ k ∈ Ioc K L, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)
        = (1 / (2 * Real.pi ^ 2)) * ∑ k ∈ Ioc K L, (1 : ℝ) / (k : ℝ) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
      _ ≤ (1 / (2 * Real.pi ^ 2)) * (1 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (sf3_inv_sq_sum_le K L hK hKL) (by positivity)
      _ = 1 / (2 * Real.pi ^ 2 * (K : ℝ)) := by ring
  have hlim : Tendsto (fun L : ℕ =>
      (∑ n ∈ range (L + 1), 1 / (2 * Real.pi ^ 2 * (n : ℝ) ^ 2)) -
        (∑ k ∈ Icc 1 K, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2))) atTop
      (𝓝 (1 / 12 - ∑ k ∈ Icc 1 K, 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2))) :=
    (hzeta.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const _
  exact le_of_tendsto hlim (by filter_upwards [eventually_ge_atTop K] with L hKL; exact htail L hKL)

lemma sf3_EK_abs (K : ℕ) (t : ℝ) : |sf3_EK K t| ≤ 1 + (K : ℝ) := by
  have h1 : |Int.fract t - 1 / 2| ≤ 1 := abs_le.mpr
    ⟨by linarith [Int.fract_nonneg t], by linarith [Int.fract_lt_one t]⟩
  have h2 : |sf3_SK K t| ≤ (K : ℝ) := by
    unfold sf3_SK
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ k ∈ Icc 1 K, |-Real.sin (2 * Real.pi * (k : ℝ) * t) / (Real.pi * (k : ℝ))|
        ≤ ∑ k ∈ Icc 1 K, (1 : ℝ) := by
          refine sum_le_sum fun k hk => ?_
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
          rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < Real.pi * (k : ℝ))]
          exact (div_le_one (by positivity)).mpr ((Real.abs_sin_le_one _).trans (by nlinarith [Real.pi_gt_three]))
      _ = (K : ℝ) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  unfold sf3_EK
  exact (abs_sub _ _).trans (add_le_add h1 h2)

lemma sf3_EK_scaled_L2 (K p : ℕ) (hK : 1 ≤ K) (hp : 0 < p)
    (a b : ℝ) (hab : a ≤ b) :
    ∫ x in a..b, (sf3_EK K (x / (p : ℝ))) ^ 2 ≤ ((b - a) + (p : ℝ)) / (2 * Real.pi ^ 2 * (K : ℝ)) := by
  let m : ℕ := ⌈(b - a) / (p : ℝ)⌉₊
  have hp_pos : (0 : ℝ) < p := by positivity
  have hm_ge : (b - a) / (p : ℝ) ≤ m := Nat.le_ceil _
  have hb_le : b ≤ a + (m : ℝ) * (p : ℝ) := by
    have := (div_le_iff₀ hp_pos).mp hm_ge; linarith
  have hm_le : (m : ℝ) * (p : ℝ) ≤ (b - a) + (p : ℝ) := by
    by_cases h0 : (b - a) = 0
    · simp [m, h0]
    have hpos : 0 < (b - a) / (p : ℝ) := div_pos (lt_of_le_of_ne (sub_nonneg.mpr hab) (Ne.symm h0)) hp_pos
    have hlt := Nat.ceil_lt_add_one hpos.le
    have := mul_le_mul_of_nonneg_right hlt.le hp_pos.le
    rw [add_mul, one_mul, div_mul_cancel₀ _ hp_pos.ne'] at this
    exact this
  have hper : Function.Periodic (fun x : ℝ => (sf3_EK K (x / (p : ℝ))) ^ 2) (p : ℝ) := by
    intro x; dsimp; rw [add_div, div_self hp_pos.ne', sf3_EK_periodic K]
  have hint_full : ∀ c d : ℝ, IntervalIntegrable (fun x : ℝ => (sf3_EK K (x / (p : ℝ))) ^ 2) volume c d := by
    intro c d
    refine (intervalIntegrable_const (c := (1 + (K : ℝ)) ^ 2)).mono_fun' ?_ ?_
    · unfold sf3_EK sf3_SK; fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_sq]
      have h3 := sf3_EK_abs K (x / (p : ℝ))
      have := sq_le_sq' (by linarith [abs_nonneg (sf3_EK K (x / (p : ℝ)))]) h3
      simpa [abs_sq] using this
  have hmono : ∫ x in a..b, (sf3_EK K (x / (p : ℝ))) ^ 2 ≤
      ∫ x in a..(a + (m : ℝ) * (p : ℝ)), (sf3_EK K (x / (p : ℝ))) ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl hab hb_le
      (Eventually.of_forall fun _ => sq_nonneg _) (hint_full _ _)
  have hsplit : ∫ x in a..(a + (m : ℝ) * (p : ℝ)), (sf3_EK K (x / (p : ℝ))) ^ 2 =
      ∑ i ∈ range m, ∫ x in (a + (i : ℝ) * (p : ℝ))..(a + ((i + 1 : ℕ) : ℝ) * (p : ℝ)),
        (sf3_EK K (x / (p : ℝ))) ^ 2 := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := fun x => (sf3_EK K (x / (p : ℝ))) ^ 2)
      (a := fun i => a + (i : ℝ) * (p : ℝ)) (n := m) (fun k _ => hint_full _ _)
    simpa [Nat.cast_zero, zero_mul, add_zero] using h1.symm
  have hstep (i : ℕ) :
      ∫ x in (a + (i : ℝ) * (p : ℝ))..(a + ((i + 1 : ℕ) : ℝ) * (p : ℝ)),
        (sf3_EK K (x / (p : ℝ))) ^ 2 =
      (p : ℝ) * ∫ t in (0 : ℝ)..1, (sf3_EK K t) ^ 2 := by
    have heq : a + ((i + 1 : ℕ) : ℝ) * (p : ℝ) = (a + (i : ℝ) * (p : ℝ)) + (p : ℝ) := by
      push_cast; ring
    rw [heq, hper.intervalIntegral_add_eq (a + (i : ℝ) * (p : ℝ)) 0, zero_add]
    have hcomp := intervalIntegral.integral_comp_div (fun t => (sf3_EK K t) ^ 2) hp_pos.ne'
      (a := (0 : ℝ)) (b := (p : ℝ))
    simpa [zero_div, div_self hp_pos.ne', smul_eq_mul] using hcomp
  rw [hsplit] at hmono
  simp_rw [hstep, sum_const, card_range, nsmul_eq_mul] at hmono
  refine hmono.trans ?_
  calc
    (m : ℝ) * ((p : ℝ) * ∫ t in (0 : ℝ)..1, (sf3_EK K t) ^ 2)
      = ((m : ℝ) * (p : ℝ)) * ∫ t in (0 : ℝ)..1, (sf3_EK K t) ^ 2 := by ring
    _ ≤ ((m : ℝ) * (p : ℝ)) * (1 / (2 * Real.pi ^ 2 * (K : ℝ))) :=
        mul_le_mul_of_nonneg_left (sf3_EK_L2 K hK) (by positivity)
    _ ≤ ((b - a) + (p : ℝ)) * (1 / (2 * Real.pi ^ 2 * (K : ℝ))) :=
        mul_le_mul_of_nonneg_right hm_le (by positivity)
    _ = ((b - a) + (p : ℝ)) / (2 * Real.pi ^ 2 * (K : ℝ)) := by ring

lemma sf3_gaussian_integrable (m₀ W₀ ξ : ℝ) (hW : 0 < W₀) :
    Integrable (fun x : ℝ =>
      (Real.exp (-Real.pi * (x - m₀) ^ 2 / W₀ ^ 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) := by
  have hb : (0 : ℝ) < ((Real.pi / W₀ ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  have h := integrable_cexp_quadratic hb
    ((2 * Real.pi * m₀ / W₀ ^ 2 : ℝ) + 2 * Real.pi * Complex.I * (ξ : ℂ))
    ((-Real.pi * m₀ ^ 2 / W₀ ^ 2 : ℝ))
  refine h.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  symm
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

lemma sf3_gaussian_fourier (m₀ W₀ ξ : ℝ) (hW : 0 < W₀) :
    ‖∫ x : ℝ, (Real.exp (-Real.pi * (x - m₀) ^ 2 / W₀ ^ 2) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))‖ =
    W₀ * Real.exp (-Real.pi * W₀ ^ 2 * ξ ^ 2) := by
  have hshift : (∫ x : ℝ, (Real.exp (-Real.pi * (x - m₀) ^ 2 / W₀ ^ 2) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (m₀ : ℂ)) *
      ∫ y : ℝ, Complex.exp (Complex.I * (2 * Real.pi * (ξ : ℂ)) * (y : ℂ)) *
        Complex.exp (-((Real.pi / W₀ ^ 2 : ℝ) : ℂ) * (y : ℂ) ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    rw [← integral_add_right_eq_self _ m₀]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    simp only [add_sub_cancel_right]
    rw [Complex.ofReal_exp]
    rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hshift, norm_mul]
  have hnorm1 : ‖Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (m₀ : ℂ))‖ = 1 := by
    rw [show 2 * Real.pi * Complex.I * (ξ : ℂ) * (m₀ : ℂ) = ((2 * Real.pi * ξ * m₀ : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hnorm1, one_mul]
  have hb : (0 : ℝ) < ((Real.pi / W₀ ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  rw [fourierIntegral_gaussian hb (2 * Real.pi * (ξ : ℂ)), norm_mul]
  have hroot : ‖((Real.pi : ℂ) / ((Real.pi / W₀ ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)‖ = W₀ := by
    have hdiv : (Real.pi : ℂ) / ((Real.pi / W₀ ^ 2 : ℝ) : ℂ) = ((W₀ ^ 2 : ℝ) : ℂ) := by
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hW0 : (W₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW.ne'
      field_simp
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (sq_nonneg W₀), Complex.norm_real, Real.norm_eq_abs,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hW.le, abs_of_pos hW]
  have hexp : ‖Complex.exp (-(2 * Real.pi * (ξ : ℂ)) ^ 2 / (4 * ((Real.pi / W₀ ^ 2 : ℝ) : ℂ)))‖ =
      Real.exp (-Real.pi * W₀ ^ 2 * ξ ^ 2) := by
    have heq : -(2 * Real.pi * (ξ : ℂ)) ^ 2 / (4 * ((Real.pi / W₀ ^ 2 : ℝ) : ℂ)) =
        ((-Real.pi * W₀ ^ 2 * ξ ^ 2 : ℝ) : ℂ) := by
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hW0 : (W₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW.ne'
      field_simp; ring
    rw [heq, Complex.norm_exp, Complex.ofReal_re]
  rw [hroot, hexp]

def sf3_e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma sf3_norm_one_sub_e (t : ℝ) :
    ‖1 - sf3_e t‖ = 2 * |Real.sin (Real.pi * t)| := by
  unfold sf3_e
  rw [show 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : (1 - ((Real.cos (2 * Real.pi * t) : ℂ) + (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I)).re =
      1 - Real.cos (2 * Real.pi * t) := by
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : (1 - ((Real.cos (2 * Real.pi * t) : ℂ) + (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I)).im =
      -Real.sin (2 * Real.pi * t) := by
    simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hsq : ‖1 - ((Real.cos (2 * Real.pi * t) : ℂ) + (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I)‖ ^ 2 =
      (2 * |Real.sin (Real.pi * t)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hc : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    have hs : Real.sin (2 * Real.pi * t) = 2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sin_two_mul]
    rw [hc, hs, mul_pow, sq_abs]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
    nlinarith
  have hnn1 : 0 ≤ ‖1 - ((Real.cos (2 * Real.pi * t) : ℂ) + (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I)‖ :=
    norm_nonneg _
  have hnn2 : 0 ≤ 2 * |Real.sin (Real.pi * t)| := by positivity
  nlinarith

def sf3_cpos (u : ℝ) (p k : ℕ) : ℂ :=
  (1 - sf3_e ((k : ℝ) * u / (p : ℝ))) / (-2 * Real.pi * Complex.I * (k : ℂ))

lemma sf3_cpos_norm {u : ℝ} (hu : 0 ≤ u) {p k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) :
    ‖sf3_cpos u p k‖ = |Real.sin (Real.pi * (k : ℝ) * u / (p : ℝ))| / (Real.pi * (k : ℝ)) := by
  unfold sf3_cpos
  rw [norm_div, sf3_norm_one_sub_e]
  have hden : ‖-2 * Real.pi * Complex.I * (k : ℂ)‖ = 2 * Real.pi * (k : ℝ) := by
    rw [show -2 * Real.pi * Complex.I * (k : ℂ) = ((-2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      show -2 * Real.pi * (k : ℝ) = -(2 * Real.pi * (k : ℝ)) by ring, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * Real.pi * (k : ℝ))]
  rw [hden, show Real.pi * ((k : ℝ) * u / (p : ℝ)) = Real.pi * (k : ℝ) * u / (p : ℝ) by ring]
  ring

lemma sf3_cpos_norm_le_u {u : ℝ} (hu : 0 ≤ u) {p k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) :
    ‖sf3_cpos u p k‖ ≤ u / (p : ℝ) := by
  rw [sf3_cpos_norm hu hp hk]
  have hsin : |Real.sin (Real.pi * (k : ℝ) * u / (p : ℝ))| ≤ Real.pi * (k : ℝ) * u / (p : ℝ) := by
    refine Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by positivity))
  have hpi : 0 < Real.pi * (k : ℝ) := by positivity
  rw [div_le_div_iff₀ hpi (by positivity)]
  calc
    |Real.sin (Real.pi * (k : ℝ) * u / (p : ℝ))| * (p : ℝ)
      ≤ (Real.pi * (k : ℝ) * u / (p : ℝ)) * (p : ℝ) := mul_le_mul_of_nonneg_right hsin (by positivity)
    _ = u * (Real.pi * (k : ℝ)) := by field_simp

lemma sf3_cpos_norm_le_inv {u : ℝ} (hu : 0 ≤ u) {p k : ℕ} (hp : 0 < p) (hk : 1 ≤ k) :
    ‖sf3_cpos u p k‖ ≤ 1 / (k : ℝ) := by
  rw [sf3_cpos_norm hu hp hk]
  have h1 : |Real.sin (Real.pi * (k : ℝ) * u / (p : ℝ))| ≤ 1 := Real.abs_sin_le_one _
  have h2 : 1 / (Real.pi * (k : ℝ)) ≤ 1 / (k : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_gt_three, show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
  exact (div_le_div_of_nonneg_right h1 (by positivity)).trans h2

lemma sf3_DK_eq_re (u : ℝ) {p : ℕ} (hp : 0 < p) (K : ℕ) (x : ℝ) :
    sf3_SK K (x / (p : ℝ)) - sf3_SK K ((x + u) / (p : ℝ)) =
      2 * (∑ k ∈ Icc 1 K, sf3_cpos u p k * sf3_e ((k : ℝ) * x / (p : ℝ))).re := by
  have hterm (k : ℕ) (hk : k ∈ Icc 1 K) :
      -Real.sin (2 * Real.pi * (k : ℝ) * (x / (p : ℝ))) / (Real.pi * (k : ℝ)) -
      (-Real.sin (2 * Real.pi * (k : ℝ) * ((x + u) / (p : ℝ))) / (Real.pi * (k : ℝ))) =
      2 * (sf3_cpos u p k * sf3_e ((k : ℝ) * x / (p : ℝ))).re := by
    have hk0 : (k : ℝ) ≠ 0 := by have := (mem_Icc.mp hk).1; positivity
    have hre_e (t : ℝ) : (sf3_e t / (-2 * Real.pi * Complex.I * (k : ℂ))).re =
        -Real.sin (2 * Real.pi * t) / (2 * Real.pi * (k : ℝ)) := by
      unfold sf3_e
      rw [show 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hden_eq : -2 * Real.pi * Complex.I * (k : ℂ) =
          ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * (-Complex.I) := by push_cast; ring
      have hdiv : ((Real.cos (2 * Real.pi * t) : ℂ) + (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I) /
          (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * (-Complex.I)) =
          (((-Real.sin (2 * Real.pi * t) : ℝ) : ℂ) + (Real.cos (2 * Real.pi * t) : ℂ) * Complex.I) /
          ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) := by
        rw [← mul_div_mul_right _ _ Complex.I_ne_zero]
        congr 1
        · calc
            ((Real.cos (2 * Real.pi * t) : ℂ) + (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I) * Complex.I
              = (Real.cos (2 * Real.pi * t) : ℂ) * Complex.I +
                  (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I ^ 2 := by ring
            _ = _ := by rw [Complex.I_sq]; push_cast; ring
        · calc
            ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * (-Complex.I) * Complex.I
              = ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * (-(Complex.I ^ 2)) := by ring
            _ = ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) := by rw [Complex.I_sq]; ring
      rw [hden_eq, hdiv, Complex.div_ofReal_re]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, neg_div]
      ring
    have hmul : sf3_cpos u p k * sf3_e ((k : ℝ) * x / (p : ℝ)) =
        sf3_e ((k : ℝ) * (x / (p : ℝ))) / (-2 * Real.pi * Complex.I * (k : ℂ)) -
        sf3_e ((k : ℝ) * ((x + u) / (p : ℝ))) / (-2 * Real.pi * Complex.I * (k : ℂ)) := by
      unfold sf3_cpos sf3_e
      rw [sub_div, sub_mul, div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, ← Complex.exp_add]
      have harg1 : (k : ℝ) * x / (p : ℝ) = (k : ℝ) * (x / (p : ℝ)) := by ring
      have harg2 : 2 * Real.pi * Complex.I * (((k : ℝ) * u / (p : ℝ) : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * (((k : ℝ) * x / (p : ℝ) : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (((k : ℝ) * ((x + u) / (p : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg2, harg1]
    rw [hmul, Complex.sub_re, hre_e, hre_e]
    have h1 : 2 * Real.pi * ((k : ℝ) * (x / (p : ℝ))) = 2 * Real.pi * (k : ℝ) * (x / (p : ℝ)) := by ring
    have h2 : 2 * Real.pi * ((k : ℝ) * ((x + u) / (p : ℝ))) = 2 * Real.pi * (k : ℝ) * ((x + u) / (p : ℝ)) := by ring
    rw [h1, h2]; ring
  unfold sf3_SK
  rw [← sum_sub_distrib, Complex.re_sum, mul_sum]
  exact sum_congr rfl hterm

lemma sf3_diag_bound (u : ℝ) (hu : 1 ≤ u) (A U K : ℕ) (hA : 1 ≤ A) (hAU : A ≤ U) :
    ∃ C_d : ℝ, 0 < C_d ∧
    (∀ u' : ℝ, 1 ≤ u' → ∀ A' U' K' : ℕ, 1 ≤ A' → A' ≤ U' →
      ∑ r1 ∈ Ioc A' U', ∑ r2 ∈ Ioc A' U', ∑ k1 ∈ Icc 1 K', ∑ k2 ∈ Icc 1 K',
        (if (k1 : ℝ) / (r1 : ℝ) ^ 2 = (k2 : ℝ) / (r2 : ℝ) ^ 2 then
          ‖sf3_cpos u' (r1 ^ 2) k1‖ * ‖sf3_cpos u' (r2 ^ 2) k2‖ else 0) ≤
      C_d * u' / (A' : ℝ)) := by
  obtain ⟨C, hC, hSF2⟩ := Conjectures.TriangleLogSaving.SF2
  refine ⟨4 * C, by positivity, ?_⟩
  intro u' hu' A' U' K' hA' hAU'
  have hM := (hSF2 1 1 u' 0 0 le_rfl le_rfl hu' le_rfl).2.1
  have hu0 : 0 ≤ u' := by linarith
  have hterm (r1 r2 : ℕ) (hr1 : r1 ∈ Ioc A' U') (hr2 : r2 ∈ Ioc A' U') :
      (∑ k1 ∈ Icc 1 K', ∑ k2 ∈ Icc 1 K',
        if (k1 : ℝ) / (r1 : ℝ) ^ 2 = (k2 : ℝ) / (r2 : ℝ) ^ 2 then
          ‖sf3_cpos u' (r1 ^ 2) k1‖ * ‖sf3_cpos u' (r2 ^ 2) k2‖ else 0) ≤
      (C / 2) * u' * (1 / ((r1.lcm r2 : ℝ) ^ 2)) := by
    have hr1_pos : 0 < r1 := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hr1).1
    have hr2_pos : 0 < r2 := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hr2).1
    let g := r1.gcd r2
    let a := r1 / g
    let b := r2 / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r2 hr1_pos
    have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hr1_pos (Nat.gcd_dvd_left _ _)) hg_pos
    have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hr2_pos (Nat.gcd_dvd_right _ _)) hg_pos
    have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg_pos
    have hra : g * a = r1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hrb : g * b = r2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hpair (k1 k2 : ℕ) (hk1 : k1 ∈ Icc 1 K') (hk2 : k2 ∈ Icc 1 K') :
        (k1 : ℝ) / (r1 : ℝ) ^ 2 = (k2 : ℝ) / (r2 : ℝ) ^ 2 ↔
        ∃ t ∈ Icc 1 K', k1 = t * a ^ 2 ∧ k2 = t * b ^ 2 := by
      constructor
      · intro heq
        have hmul_r : (k1 : ℝ) * (r2 : ℝ) ^ 2 = (k2 : ℝ) * (r1 : ℝ) ^ 2 := by
          rwa [div_eq_div_iff (by positivity) (by positivity)] at heq
        have hmul_n : k1 * r2 ^ 2 = k2 * r1 ^ 2 := by exact_mod_cast hmul_r
        have hmul_ab : k1 * b ^ 2 = k2 * a ^ 2 := by
          have hg2 : 0 < g ^ 2 := pow_pos hg_pos 2
          apply Nat.eq_of_mul_eq_mul_left hg2
          calc
            g ^ 2 * (k1 * b ^ 2) = k1 * (g * b) ^ 2 := by ring
            _ = k1 * r2 ^ 2 := by rw [hrb]
            _ = k2 * r1 ^ 2 := hmul_n
            _ = k2 * (g * a) ^ 2 := by rw [hra]
            _ = g ^ 2 * (k2 * a ^ 2) := by ring
        have ha2_dvd : a ^ 2 ∣ k1 := (hcop.pow 2 2).dvd_of_dvd_mul_right ⟨k2, hmul_ab.trans (mul_comm _ _)⟩
        let t := k1 / a ^ 2
        have ht_a : t * a ^ 2 = k1 := Nat.div_mul_cancel ha2_dvd
        have ht_b : t * b ^ 2 = k2 := by
          apply Nat.eq_of_mul_eq_mul_right (pow_pos ha_pos 2)
          calc
            t * b ^ 2 * a ^ 2 = (t * a ^ 2) * b ^ 2 := by ring
            _ = k1 * b ^ 2 := by rw [ht_a]
            _ = k2 * a ^ 2 := hmul_ab
        have ht1 : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hk1).1 ha2_dvd) (pow_pos ha_pos 2)
        have htK : t ≤ K' := (Nat.div_le_self k1 (a ^ 2)).trans (mem_Icc.mp hk1).2
        exact ⟨t, mem_Icc.mpr ⟨ht1, htK⟩, ht_a.symm, ht_b.symm⟩
      · rintro ⟨t, _, rfl, rfl⟩
        have hg' : (g : ℝ) ≠ 0 := by positivity
        have ha' : (a : ℝ) ≠ 0 := by positivity
        have hb' : (b : ℝ) ≠ 0 := by positivity
        have hra' : (r1 : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast hra.symm
        have hrb' : (r2 : ℝ) = (g : ℝ) * (b : ℝ) := by exact_mod_cast hrb.symm
        rw [hra', hrb']
        push_cast
        field_simp
    have hsum_t : (∑ k1 ∈ Icc 1 K', ∑ k2 ∈ Icc 1 K',
        if (k1 : ℝ) / (r1 : ℝ) ^ 2 = (k2 : ℝ) / (r2 : ℝ) ^ 2 then
          ‖sf3_cpos u' (r1 ^ 2) k1‖ * ‖sf3_cpos u' (r2 ^ 2) k2‖ else 0) ≤
        ∑ t ∈ Icc 1 K', ‖sf3_cpos u' (r1 ^ 2) (t * a ^ 2)‖ * ‖sf3_cpos u' (r2 ^ 2) (t * b ^ 2)‖ := by
      have h1 (k1 : ℕ) (hk1 : k1 ∈ Icc 1 K') :
          (∑ k2 ∈ Icc 1 K', if (k1 : ℝ) / (r1 : ℝ) ^ 2 = (k2 : ℝ) / (r2 : ℝ) ^ 2 then
            ‖sf3_cpos u' (r1 ^ 2) k1‖ * ‖sf3_cpos u' (r2 ^ 2) k2‖ else 0) ≤
          ∑ t ∈ Icc 1 K', if k1 = t * a ^ 2 then
            ‖sf3_cpos u' (r1 ^ 2) (t * a ^ 2)‖ * ‖sf3_cpos u' (r2 ^ 2) (t * b ^ 2)‖ else 0 := by
        by_cases hex : ∃ t ∈ Icc 1 K', k1 = t * a ^ 2
        · obtain ⟨t0, ht0, rfl⟩ := hex
          have hle1 : (∑ k2 ∈ Icc 1 K', if ((t0 * a ^ 2 : ℕ) : ℝ) / (r1 : ℝ) ^ 2 = (k2 : ℝ) / (r2 : ℝ) ^ 2 then
              ‖sf3_cpos u' (r1 ^ 2) (t0 * a ^ 2)‖ * ‖sf3_cpos u' (r2 ^ 2) k2‖ else 0) ≤
              ‖sf3_cpos u' (r1 ^ 2) (t0 * a ^ 2)‖ * ‖sf3_cpos u' (r2 ^ 2) (t0 * b ^ 2)‖ := by
            have huniq : ∀ k2 ∈ Icc 1 K',
                ((t0 * a ^ 2 : ℕ) : ℝ) / (r1 : ℝ) ^ 2 = (k2 : ℝ) / (r2 : ℝ) ^ 2 → k2 = t0 * b ^ 2 := by
              intro k2 hk2 heq
              obtain ⟨t', _, hta, htb⟩ := (hpair (t0 * a ^ 2) k2 hk1 hk2).mp heq
              have ht_eq : t' = t0 := Nat.eq_of_mul_eq_mul_right (pow_pos ha_pos 2) hta.symm
              rw [ht_eq] at htb; exact htb
            calc
              (∑ k2 ∈ Icc 1 K', if ((t0 * a ^ 2 : ℕ) : ℝ) / (r1 : ℝ) ^ 2 = (k2 : ℝ) / (r2 : ℝ) ^ 2 then
                  ‖sf3_cpos u' (r1 ^ 2) (t0 * a ^ 2)‖ * ‖sf3_cpos u' (r2 ^ 2) k2‖ else 0)
                ≤ ∑ k2 ∈ Icc 1 K', if k2 = t0 * b ^ 2 then
                    ‖sf3_cpos u' (r1 ^ 2) (t0 * a ^ 2)‖ * ‖sf3_cpos u' (r2 ^ 2) (t0 * b ^ 2)‖ else 0 := by
                  refine sum_le_sum fun k2 hk2 => ?_
                  by_cases heq : ((t0 * a ^ 2 : ℕ) : ℝ) / (r1 : ℝ) ^ 2 = (k2 : ℝ) / (r2 : ℝ) ^ 2
                  · have hk2eq := huniq k2 hk2 heq
                    rw [if_pos heq, if_pos hk2eq, hk2eq]
                  · rw [if_neg heq]
                    split_ifs <;> positivity
              _ ≤ ‖sf3_cpos u' (r1 ^ 2) (t0 * a ^ 2)‖ * ‖sf3_cpos u' (r2 ^ 2) (t0 * b ^ 2)‖ := by
                  rw [sum_ite_eq' (Icc 1 K') (t0 * b ^ 2)]
                  split_ifs <;> first | exact le_rfl | positivity
          refine hle1.trans (single_le_sum (fun t _ => by split_ifs <;> positivity) ht0 |>.trans_eq' ?_)
          simp
        · have h0 : ∀ k2 ∈ Icc 1 K', ¬ ((k1 : ℝ) / (r1 : ℝ) ^ 2 = (k2 : ℝ) / (r2 : ℝ) ^ 2) := by
            intro k2 hk2 heq
            obtain ⟨t, ht, hta, _⟩ := (hpair k1 k2 hk1 hk2).mp heq
            exact hex ⟨t, ht, hta⟩
          rw [sum_eq_zero (fun k2 hk2 => if_neg (h0 k2 hk2))]
          exact sum_nonneg fun t _ => by split_ifs <;> positivity
      calc
        _ ≤ ∑ k1 ∈ Icc 1 K', ∑ t ∈ Icc 1 K', if k1 = t * a ^ 2 then
              ‖sf3_cpos u' (r1 ^ 2) (t * a ^ 2)‖ * ‖sf3_cpos u' (r2 ^ 2) (t * b ^ 2)‖ else 0 :=
            sum_le_sum fun k1 hk1 => h1 k1 hk1
        _ = ∑ t ∈ Icc 1 K', ∑ k1 ∈ Icc 1 K', if k1 = t * a ^ 2 then
              ‖sf3_cpos u' (r1 ^ 2) (t * a ^ 2)‖ * ‖sf3_cpos u' (r2 ^ 2) (t * b ^ 2)‖ else 0 := sum_comm
        _ ≤ ∑ t ∈ Icc 1 K', ‖sf3_cpos u' (r1 ^ 2) (t * a ^ 2)‖ * ‖sf3_cpos u' (r2 ^ 2) (t * b ^ 2)‖ := by
            refine sum_le_sum fun t _ => ?_
            rw [sum_ite_eq' (Icc 1 K') (t * a ^ 2)]
            split_ifs <;> first | exact le_rfl | positivity
    refine hsum_t.trans ?_
    have hterm_t (t : ℕ) (ht : t ∈ Icc 1 K') :
        ‖sf3_cpos u' (r1 ^ 2) (t * a ^ 2)‖ * ‖sf3_cpos u' (r2 ^ 2) (t * b ^ 2)‖ =
        (1 / 2) * (((g : ℝ) ^ 2 / ((r1 : ℝ) * (r2 : ℝ) * Real.pi)) ^ 2 *
          (2 * Real.sin (Real.pi * (t : ℝ) * u' / (g : ℝ) ^ 2) ^ 2 / (t : ℝ) ^ 2)) := by
      have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
      rw [sf3_cpos_norm hu0 (pow_pos hr1_pos 2) (Nat.mul_pos ht1 (pow_pos ha_pos 2)),
        sf3_cpos_norm hu0 (pow_pos hr2_pos 2) (Nat.mul_pos ht1 (pow_pos hb_pos 2))]
      have hra' : (r1 : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast hra.symm
      have hrb' : (r2 : ℝ) = (g : ℝ) * (b : ℝ) := by exact_mod_cast hrb.symm
      have harg1 : Real.pi * ((t * a ^ 2 : ℕ) : ℝ) * u' / ((r1 ^ 2 : ℕ) : ℝ) =
          Real.pi * (t : ℝ) * u' / (g : ℝ) ^ 2 := by
        push_cast; rw [hra']; field_simp
      have harg2 : Real.pi * ((t * b ^ 2 : ℕ) : ℝ) * u' / ((r2 ^ 2 : ℕ) : ℝ) =
          Real.pi * (t : ℝ) * u' / (g : ℝ) ^ 2 := by
        push_cast; rw [hrb']; field_simp
      rw [harg1, harg2]
      push_cast
      rw [hra', hrb']
      rw [show ∀ a1 b1 c1 d1 : ℝ, (a1 / b1) * (c1 / d1) = (a1 * c1) / (b1 * d1) by intros; ring]
      rw [← sq, sq_abs]
      have hg0 : (g : ℝ) ≠ 0 := by positivity
      have ha0 : (a : ℝ) ≠ 0 := by positivity
      have hb0 : (b : ℝ) ≠ 0 := by positivity
      have ht0 : (t : ℝ) ≠ 0 := by positivity
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [sum_congr rfl fun t ht => hterm_t t ht]
    rw [← mul_sum, ← mul_sum]
    have hsumm : Summable (fun t : ℕ => 2 * Real.sin (Real.pi * (t : ℝ) * u' / (g : ℝ) ^ 2) ^ 2 / (t : ℝ) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun t => by positivity) (fun t => ?_)
        (hasSum_zeta_two.summable.mul_left 2)
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _)
    have htsum_le : (∑ t ∈ Icc 1 K', 2 * Real.sin (Real.pi * (t : ℝ) * u' / (g : ℝ) ^ 2) ^ 2 / (t : ℝ) ^ 2) ≤
        ∑' t : ℕ, 2 * Real.sin (Real.pi * (t : ℝ) * u' / (g : ℝ) ^ 2) ^ 2 / (t : ℝ) ^ 2 :=
      hsumm.sum_le_tsum _ (fun t _ => by positivity)
    have hSF2_bd := hM r1 r2 hr1_pos hr2_pos
    have hlcm : (r1.lcm r2 : ℝ) * (g : ℝ) = (r1 : ℝ) * (r2 : ℝ) := by exact_mod_cast Nat.lcm_mul_gcd r1 r2
    have hcomb : (1 / 2 : ℝ) * (((g : ℝ) ^ 2 / ((r1 : ℝ) * (r2 : ℝ) * Real.pi)) ^ 2 *
        ∑' t : ℕ, 2 * Real.sin (Real.pi * (t : ℝ) * u' / (g : ℝ) ^ 2) ^ 2 / (t : ℝ) ^ 2) ≤
        (C / 2) * u' * (1 / (r1.lcm r2 : ℝ) ^ 2) := by
      have heq1 : ((g : ℝ) / ((r1 : ℝ) * (r2 : ℝ))) ^ 2 = 1 / (r1.lcm r2 : ℝ) ^ 2 := by
        rw [← hlcm]; field_simp
      rw [← heq1]
      dsimp only at hSF2_bd
      nlinarith
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htsum_le (sq_nonneg _)) (by norm_num)).trans hcomb
  calc
    ∑ r1 ∈ Ioc A' U', ∑ r2 ∈ Ioc A' U', ∑ k1 ∈ Icc 1 K', ∑ k2 ∈ Icc 1 K',
        (if (k1 : ℝ) / (r1 : ℝ) ^ 2 = (k2 : ℝ) / (r2 : ℝ) ^ 2 then
          ‖sf3_cpos u' (r1 ^ 2) k1‖ * ‖sf3_cpos u' (r2 ^ 2) k2‖ else 0)
      ≤ ∑ r1 ∈ Ioc A' U', ∑ r2 ∈ Ioc A' U', (C / 2) * u' * (1 / (r1.lcm r2 : ℝ) ^ 2) :=
        sum_le_sum fun r1 hr1 => sum_le_sum fun r2 hr2 => hterm r1 r2 hr1 hr2
    _ = (C / 2) * u' * ∑ r1 ∈ Ioc A' U', ∑ r2 ∈ Ioc A' U', (1 : ℝ) / (r1.lcm r2 : ℝ) ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun r1 _ => by rw [mul_sum]
    _ ≤ (C / 2) * u' * (8 / (A' : ℝ)) :=
        mul_le_mul_of_nonneg_left (sf3_sum_lcm_inv_sq A' U' hA' hAU') (by positivity)
    _ = 4 * C * u' / (A' : ℝ) := by ring


end

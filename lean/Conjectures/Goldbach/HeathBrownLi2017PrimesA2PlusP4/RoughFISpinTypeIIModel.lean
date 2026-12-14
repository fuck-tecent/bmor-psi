import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIIModelEuler

open scoped BigOperators Classical
open Complex Real Filter Topology

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

noncomputable section

section FejerAngleMajorant

def fejerKernel2Pi (K : ℕ) (t : ℝ) : ℝ :=
  (1 / (K : ℝ)) * ‖∑ j ∈ Finset.range K, Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))‖ ^ 2

lemma fejerKernel2Pi_nonneg (K : ℕ) (t : ℝ) : 0 ≤ fejerKernel2Pi K t := by
  unfold fejerKernel2Pi; positivity

lemma fejerKernel2Pi_eq_trigSum {K : ℕ} (hK : 1 ≤ K) (t : ℝ) :
    ((fejerKernel2Pi K t : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc (-(K - 1 : ℤ)) ((K - 1 : ℤ)),
        (((1 : ℝ) - (k.natAbs : ℝ) / (K : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hnorm_sq : ((‖∑ j ∈ Finset.range K, Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      (∑ j ∈ Finset.range K, Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))) *
      (∑ l ∈ Finset.range K, Complex.exp (-(Complex.I * (l : ℂ) * (t : ℂ)))) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm, map_sum]
    congr 1; refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Complex.exp_conj]; congr 1
    simp [Complex.conj_I, Complex.conj_ofReal]
  unfold fejerKernel2Pi
  rw [Complex.ofReal_mul, hnorm_sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hgroup : ∑ p ∈ Finset.range K ×ˢ Finset.range K,
        Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ)) * Complex.exp (-(Complex.I * (p.2 : ℂ) * (t : ℂ))) =
      ∑ k ∈ Finset.Icc (-(K - 1 : ℤ)) ((K - 1 : ℤ)),
        (((K - k.natAbs : ℕ) : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by
    have hmap : ∀ p ∈ Finset.range K ×ˢ Finset.range K,
        (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Icc (-(K - 1 : ℤ)) ((K - 1 : ℤ)) := fun p hp => by
      rcases Finset.mem_product.1 hp with ⟨h1, h2⟩
      have := Finset.mem_range.1 h1; have := Finset.mem_range.1 h2
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k.natAbs ≤ K - 1 := by rcases Finset.mem_Icc.1 hk with ⟨h1, h2⟩; omega
    have hconst : ∀ p ∈ (Finset.range K ×ˢ Finset.range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k),
        Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ)) * Complex.exp (-(Complex.I * (p.2 : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := fun p hp => by
      have heq := (Finset.mem_filter.1 hp).2
      rw [← Complex.exp_add]; congr 1
      have hC : ((p.1 : ℂ) - (p.2 : ℂ)) = (k : ℂ) := by exact_mod_cast heq
      linear_combination Complex.I * (t : ℂ) * hC
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : ((Finset.range K ×ˢ Finset.range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)).card =
        K - k.natAbs := by
      by_cases hk0 : 0 ≤ k
      · have hfilt : (Finset.range K ×ˢ Finset.range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k) =
            (Finset.range (K - k.natAbs)).image (fun l => (l + k.natAbs, l)) := by
          ext ⟨j, l⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hj, hl⟩, heq⟩; exact ⟨l, by omega, by omega, rfl⟩
          · rintro ⟨l', hl', rfl, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [hfilt, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_range]
      · have hfilt : (Finset.range K ×ˢ Finset.range K).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k) =
            (Finset.range (K - k.natAbs)).image (fun j => (j, j + k.natAbs)) := by
          ext ⟨j, l⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hj, hl⟩, heq⟩; exact ⟨j, by omega, rfl, by omega⟩
          · rintro ⟨j', hj', rfl, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [hfilt, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]
    rw [hcard]; norm_cast
  rw [hgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k.natAbs ≤ K := by rcases Finset.mem_Icc.1 hk with ⟨h1, h2⟩; omega
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 1; congr 1
  rw [Nat.cast_sub hk_le]; field_simp [hKpos.ne']

lemma fejerKernel2Pi_le_of_dist {K : ℕ} (hK : 1 ≤ K) {t δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ Real.pi)
    (hdist : ∀ n : ℤ, δ ≤ |t - 2 * Real.pi * (n : ℝ)|) :
    fejerKernel2Pi K t ≤ Real.pi ^ 2 / ((K : ℝ) * δ ^ 2) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  set n : ℤ := round (t / (2 * Real.pi))
  set u : ℝ := t - 2 * Real.pi * (n : ℝ)
  have hu_le : |u| ≤ Real.pi := by
    have h1 := abs_sub_round (t / (2 * Real.pi))
    have h2 : u = 2 * Real.pi * (t / (2 * Real.pi) - (n : ℝ)) := by
      dsimp [u]; field_simp [Real.pi_ne_zero]
    rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  have hu_ge : δ ≤ |u| := hdist n
  have hsin_ge : δ / Real.pi ≤ |Real.sin (t / 2)| := by
    have hsin_eq : |Real.sin (t / 2)| = Real.sin (|u| / 2) := by
      have ht_eq : t / 2 = u / 2 + (n : ℝ) * Real.pi := by dsimp [u]; ring
      rw [ht_eq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      rcases le_or_gt 0 u with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_nonneg h0]))]
      · rw [abs_of_neg h0, show (-u) / 2 = -(u / 2) by ring, Real.sin_neg, abs_of_nonpos
          (by have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -u / 2 by linarith) (by linarith [abs_of_neg h0]); rw [show -u / 2 = -(u / 2) by ring, Real.sin_neg] at this; linarith)]
    rw [hsin_eq]
    have hmul := Real.mul_le_sin (show 0 ≤ |u| / 2 by positivity) (by linarith)
    have h1 : δ / Real.pi = (2 / Real.pi) * (δ / 2) := by ring
    nlinarith [show (0 : ℝ) < 2 / Real.pi by positivity]
  have hsin_pos : 0 < |Real.sin (t / 2)| := lt_of_lt_of_le (by positivity) hsin_ge
  have hexp_diff : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ = 2 * |Real.sin (t / 2)| := by
    have h1 : Complex.exp (Complex.I * (t : ℂ)) - 1 =
        Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * (2 * Complex.I * ((Real.sin (t / 2) : ℝ) : ℂ)) := by
      have hsinC : ((Real.sin (t / 2) : ℝ) : ℂ) = Complex.sin ((t / 2 : ℝ) : ℂ) := Complex.ofReal_sin (t / 2)
      rw [hsinC, Complex.sin]
      have hmul1 : Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (Complex.I * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hmul2 : Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) * Complex.exp (-((t / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      rw [← hmul1, ← hmul2]
      linear_combination Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) *
        (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) - Complex.exp (-((t / 2 : ℝ) : ℂ) * Complex.I)) * hI2
    rw [h1, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hne1 : Complex.exp (Complex.I * (t : ℂ)) ≠ 1 := by
    intro h0; rw [h0, sub_self, norm_zero] at hexp_diff; linarith
  have hsum_bd : ‖∑ j ∈ Finset.range K, Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))‖ ≤ Real.pi / δ := by
    have hrew : ∑ j ∈ Finset.range K, Complex.exp (Complex.I * (j : ℂ) * (t : ℂ)) =
        ∑ j ∈ Finset.range K, (Complex.exp (Complex.I * (t : ℂ))) ^ j :=
      Finset.sum_congr rfl fun j _ => by rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hrew, geom_sum_eq hne1, norm_div, hexp_diff]
    have hnum : ‖Complex.exp (Complex.I * (t : ℂ)) ^ K - 1‖ ≤ 2 := by
      calc _ ≤ ‖Complex.exp (Complex.I * (t : ℂ)) ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, Complex.norm_exp_I_mul_ofReal, one_pow, norm_one]; norm_num
    calc _ ≤ 2 / (2 * |Real.sin (t / 2)|) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / |Real.sin (t / 2)| := by field_simp [hsin_pos.ne']
      _ ≤ 1 / (δ / Real.pi) := one_div_le_one_div_of_le (by positivity) hsin_ge
      _ = Real.pi / δ := by field_simp [hδ.ne', Real.pi_ne_zero]
  unfold fejerKernel2Pi
  calc (1 / (K : ℝ)) * ‖∑ j ∈ Finset.range K, Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))‖ ^ 2
      ≤ (1 / (K : ℝ)) * (Real.pi / δ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsum_bd 2) (by positivity)
    _ = Real.pi ^ 2 / ((K : ℝ) * δ ^ 2) := by ring

def fejerIntervalCoeff (K : ℕ) (u v : ℝ) (k : ℤ) : ℂ :=
  if k = 0 then (((v - u) / (2 * Real.pi) : ℝ) : ℂ)
  else (((1 : ℝ) - (k.natAbs : ℝ) / (K : ℝ) : ℝ) : ℂ) *
    ((Complex.exp (-(Complex.I * (k : ℂ) * (u : ℂ))) - Complex.exp (-(Complex.I * (k : ℂ) * (v : ℂ)))) /
      ((2 * Real.pi : ℝ) * Complex.I * (k : ℂ)))

def fejerIntervalPoly (K : ℕ) (u v θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(K - 1 : ℤ)) ((K - 1 : ℤ)),
    fejerIntervalCoeff K u v k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))

lemma norm_fejerIntervalCoeff_le {K : ℕ} (hK : 1 ≤ K) (u v : ℝ) {k : ℤ}
    (hk : k ∈ Finset.Icc (-(K - 1 : ℤ)) ((K - 1 : ℤ))) (hk0 : k ≠ 0) :
    ‖fejerIntervalCoeff K u v k‖ ≤ 1 := by
  unfold fejerIntervalCoeff
  rw [ite_eq_right hk0, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hk_le : k.natAbs ≤ K := by rcases Finset.mem_Icc.1 hk with ⟨h1, h2⟩; omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have h1 : |1 - (k.natAbs : ℝ) / (K : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by rw [sub_nonneg, div_le_one hKpos]; exact_mod_cast hk_le)]
    linarith [show (0 : ℝ) ≤ (k.natAbs : ℝ) / (K : ℝ) by positivity]
  have hnum : ‖Complex.exp (-(Complex.I * (k : ℂ) * (u : ℂ))) - Complex.exp (-(Complex.I * (k : ℂ) * (v : ℂ)))‖ ≤ 2 := by
    calc _ ≤ ‖Complex.exp (-(Complex.I * (k : ℂ) * (u : ℂ)))‖ + ‖Complex.exp (-(Complex.I * (k : ℂ) * (v : ℂ)))‖ := norm_sub_le _ _
      _ = 2 := by
        have hN : ∀ x : ℝ, ‖Complex.exp (-(Complex.I * (k : ℂ) * (x : ℂ)))‖ = 1 := fun x => by
          rw [show -(Complex.I * (k : ℂ) * (x : ℂ)) = Complex.I * (((-(k : ℝ) * x : ℝ) : ℂ)) by push_cast; ring,
            Complex.norm_exp_I_mul_ofReal]
        rw [hN u, hN v]; norm_num
  have hden : ‖((2 * Real.pi : ℝ) : ℂ) * Complex.I * (k : ℂ)‖ = 2 * Real.pi * (k.natAbs : ℝ) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      Complex.norm_I, mul_one, Complex.norm_intCast, ← Int.cast_abs (R := ℝ), Int.abs_eq_natAbs, Int.cast_natCast]
  have hden_ge : 2 ≤ 2 * Real.pi * (k.natAbs : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast (Int.natAbs_pos.2 hk0)
    nlinarith [Real.pi_gt_three]
  rw [hden]
  calc |1 - (k.natAbs : ℝ) / (K : ℝ)| * (_ / (2 * Real.pi * (k.natAbs : ℝ)))
      ≤ 1 * (2 / 2) := mul_le_mul h1 (div_le_div₀ (by norm_num) hnum (by norm_num) hden_ge) (by positivity) (by norm_num)
    _ = 1 := by norm_num

lemma fejerIntervalPoly_eq_integral {K : ℕ} (hK : 1 ≤ K) (u v θ : ℝ) :
    fejerIntervalPoly K u v θ =
      ((((1 / (2 * Real.pi)) * ∫ t in u..v, fejerKernel2Pi K (θ - t)) : ℝ) : ℂ) := by
  have hint_ker : ∀ k : ℤ, IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * ((θ - t : ℝ) : ℂ)))
      MeasureTheory.volume u v := fun k =>
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).intervalIntegrable u v
  have hfejer_int : (((∫ t in u..v, fejerKernel2Pi K (θ - t)) : ℝ) : ℂ) =
      ∫ t in u..v, ((fejerKernel2Pi K (θ - t) : ℝ) : ℂ) :=
    (intervalIntegral.integral_ofReal).symm
  rw [Complex.ofReal_mul, hfejer_int]
  simp_rw [fejerKernel2Pi_eq_trigSum hK]
  have hsum_int : ∀ (S : Finset ℤ) (F : ℤ → ℝ → ℂ), (∀ k ∈ S, IntervalIntegrable (F k) MeasureTheory.volume u v) →
      (∫ t in u..v, ∑ k ∈ S, F k t) = ∑ k ∈ S, ∫ t in u..v, F k t := fun S F => by
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert k S hk ih =>
      intro hF
      simp_rw [Finset.sum_insert hk]
      have hintS : IntervalIntegrable (fun t => ∑ j ∈ S, F j t) MeasureTheory.volume u v := by
        have hFS : ∀ j ∈ S, IntervalIntegrable (F j) MeasureTheory.volume u v :=
          fun j hj => hF j (Finset.mem_insert_of_mem hj)
        clear hk ih hF
        revert hFS
        induction S using Finset.induction_on with
        | empty => intro _; simp [intervalIntegrable_const]
        | @insert j S' hj ih' =>
          intro hFS
          simp_rw [Finset.sum_insert hj]
          exact (hFS j (Finset.mem_insert_self j S')).add
            (ih' fun l hl => hFS l (Finset.mem_insert_of_mem hl))
      rw [intervalIntegral.integral_add (hF k (Finset.mem_insert_self k S)) hintS,
        ih fun j hj => hF j (Finset.mem_insert_of_mem hj)]
  rw [hsum_int _ _ (fun k _ => (hint_ker k).const_mul _), Finset.mul_sum]
  unfold fejerIntervalPoly
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul]
  by_cases hk0 : k = 0
  · subst hk0
    unfold fejerIntervalCoeff
    simp only [ite_true, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · unfold fejerIntervalCoeff
    rw [ite_eq_right hk0]
    have hrew : ∀ t : ℝ, Complex.exp (Complex.I * (k : ℂ) * ((θ - t : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * Complex.exp ((-(Complex.I * (k : ℂ))) * (t : ℂ)) := fun t => by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex
      (neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hk0)))]
    have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    have hik : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hk0)
    have hneg_div : (Complex.exp (-(Complex.I * (k : ℂ)) * (v : ℂ)) - Complex.exp (-(Complex.I * (k : ℂ)) * (u : ℂ))) /
        (-(Complex.I * (k : ℂ))) =
        (Complex.exp (-(Complex.I * (k : ℂ) * (u : ℂ))) - Complex.exp (-(Complex.I * (k : ℂ) * (v : ℂ)))) /
        (Complex.I * (k : ℂ)) := by
      rw [neg_mul, neg_mul, div_neg, ← neg_div, neg_sub]
    rw [hneg_div]
    push_cast
    field_simp [h2pi, hik]

lemma fejerKernel2Pi_period_integral {K : ℕ} (hK : 1 ≤ K) (a θ : ℝ) :
    (1 / (2 * Real.pi)) * ∫ t in a..(a + 2 * Real.pi), fejerKernel2Pi K (θ - t) = 1 := by
  have h1 := fejerIntervalPoly_eq_integral hK a (a + 2 * Real.pi) θ
  have h2 : fejerIntervalPoly K a (a + 2 * Real.pi) θ = 1 := by
    unfold fejerIntervalPoly
    rw [Finset.sum_eq_single (0 : ℤ)]
    · unfold fejerIntervalCoeff
      simp only [ite_true, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, add_sub_cancel_left,
        div_self (by positivity : (0 : ℝ) < 2 * Real.pi).ne', Complex.ofReal_one]
    · intro k _ hk0
      unfold fejerIntervalCoeff; rw [ite_eq_right hk0]
      have hper : Complex.exp (-(Complex.I * (k : ℂ) * ((a + 2 * Real.pi : ℝ) : ℂ))) =
          Complex.exp (-(Complex.I * (k : ℂ) * (a : ℂ))) := by
        rw [show -(Complex.I * (k : ℂ) * ((a + 2 * Real.pi : ℝ) : ℂ)) =
          -(Complex.I * (k : ℂ) * (a : ℂ)) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hper, sub_self, zero_div, mul_zero, zero_mul]
    · intro h0; exfalso; exact h0 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  rw [h2] at h1
  exact_mod_cast h1.symm

theorem fejerIntervalPoly_sandwich {K : ℕ} (hK : 1 ≤ K) {a b δ : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2)
    (hδ : 0 < δ) (hδ_le : δ ≤ Real.pi / 4) :
    (∀ θ : ℝ, -Real.pi < θ → θ ≤ Real.pi →
      (if a ≤ θ ∧ θ ≤ b then (1 : ℝ) else 0) ≤
        (fejerIntervalPoly K (a - δ) (b + δ) θ).re + Real.pi ^ 2 / ((K : ℝ) * δ ^ 2)) ∧
    (a + δ ≤ b - δ → ∀ θ : ℝ, -Real.pi < θ → θ ≤ Real.pi →
      (fejerIntervalPoly K (a + δ) (b - δ) θ).re - Real.pi ^ 2 / ((K : ℝ) * δ ^ 2) ≤
        if a ≤ θ ∧ θ ≤ b then (1 : ℝ) else 0) := by
  have hpi := Real.pi_pos
  have hker_cont : ∀ θ : ℝ, Continuous (fun t : ℝ => fejerKernel2Pi K (θ - t)) := fun θ => by
    unfold fejerKernel2Pi; fun_prop
  have hpoly_re : ∀ u v θ : ℝ, (fejerIntervalPoly K u v θ).re =
      (1 / (2 * Real.pi)) * ∫ t in u..v, fejerKernel2Pi K (θ - t) := fun u v θ => by
    rw [fejerIntervalPoly_eq_integral hK u v θ, Complex.ofReal_re]
  constructor
  · intro θ hθ_lo hθ_hi
    rw [hpoly_re]
    by_cases hmem : a ≤ θ ∧ θ ≤ b
    · rw [ite_eq_left hmem]
      have hfull := fejerKernel2Pi_period_integral hK (a - δ) θ
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hker_cont θ).intervalIntegrable (μ := MeasureTheory.volume) (a - δ) (b + δ))
        ((hker_cont θ).intervalIntegrable (μ := MeasureTheory.volume) (b + δ) (a - δ + 2 * Real.pi))
      have hcomp : (1 / (2 * Real.pi)) * ∫ t in (b + δ)..(a - δ + 2 * Real.pi), fejerKernel2Pi K (θ - t) ≤
          Real.pi ^ 2 / ((K : ℝ) * δ ^ 2) := by
        have hbd : ∀ t ∈ Set.Icc (b + δ) (a - δ + 2 * Real.pi),
            fejerKernel2Pi K (θ - t) ≤ Real.pi ^ 2 / ((K : ℝ) * δ ^ 2) := fun t ht => by
          refine fejerKernel2Pi_le_of_dist hK hδ (by linarith) fun n => ?_
          have h1 : b + δ ≤ t := ht.1; have h2 : t ≤ a - δ + 2 * Real.pi := ht.2
          have hsub_lo : -(2 * Real.pi - δ) ≤ θ - t := by linarith
          have hsub_hi : θ - t ≤ -δ := by linarith
          by_cases hn0 : n = 0
          · subst hn0; simp; rw [abs_of_neg (by linarith)]; linarith
          · by_cases hn1 : n = -1
            · subst hn1; simp; rw [abs_of_nonneg (by linarith)]; linarith
            · have hle : n ≤ -2 ∨ 1 ≤ n := by omega
              rcases hle with hneg | hpos
              · have hnr : (n : ℝ) ≤ -2 := by exact_mod_cast hneg
                rw [abs_of_nonneg (by nlinarith)]; nlinarith
              · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
                rw [abs_of_neg (by nlinarith)]; nlinarith
        have hle_int := intervalIntegral.integral_mono_on (by linarith : b + δ ≤ a - δ + 2 * Real.pi)
          ((hker_cont θ).intervalIntegrable (μ := MeasureTheory.volume) _ _) intervalIntegrable_const hbd
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
        have hlen : (a - δ + 2 * Real.pi) - (b + δ) ≤ 2 * Real.pi := by linarith
        calc (1 / (2 * Real.pi)) * ∫ t in (b + δ)..(a - δ + 2 * Real.pi), fejerKernel2Pi K (θ - t)
            ≤ (1 / (2 * Real.pi)) * ((a - δ + 2 * Real.pi - (b + δ)) * (Real.pi ^ 2 / ((K : ℝ) * δ ^ 2))) :=
              mul_le_mul_of_nonneg_left hle_int (by positivity)
          _ ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi) * (Real.pi ^ 2 / ((K : ℝ) * δ ^ 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen (by positivity)) (by positivity)
          _ = Real.pi ^ 2 / ((K : ℝ) * δ ^ 2) := by field_simp [hpi.ne']
      linarith [show (1 / (2 * Real.pi)) * (∫ t in (a - δ)..(b + δ), fejerKernel2Pi K (θ - t)) +
        (1 / (2 * Real.pi)) * (∫ t in (b + δ)..(a - δ + 2 * Real.pi), fejerKernel2Pi K (θ - t)) = 1 by
          rw [← mul_add, hsplit]; exact hfull]
    · rw [ite_eq_right hmem]
      have hnn : 0 ≤ (1 / (2 * Real.pi)) * ∫ t in (a - δ)..(b + δ), fejerKernel2Pi K (θ - t) :=
        mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun t _ => fejerKernel2Pi_nonneg K _)
      linarith [show 0 ≤ Real.pi ^ 2 / ((K : ℝ) * δ ^ 2) by positivity]
  · intro hab' θ hθ_lo hθ_hi
    rw [hpoly_re]
    by_cases hmem : a ≤ θ ∧ θ ≤ b
    · rw [ite_eq_left hmem]
      have hfull := fejerKernel2Pi_period_integral hK (a + δ) θ
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hker_cont θ).intervalIntegrable (μ := MeasureTheory.volume) (a + δ) (b - δ))
        ((hker_cont θ).intervalIntegrable (μ := MeasureTheory.volume) (b - δ) (a + δ + 2 * Real.pi))
      have hcomp_nn : 0 ≤ (1 / (2 * Real.pi)) * ∫ t in (b - δ)..(a + δ + 2 * Real.pi), fejerKernel2Pi K (θ - t) :=
        mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun t _ => fejerKernel2Pi_nonneg K _)
      linarith [show (1 / (2 * Real.pi)) * (∫ t in (a + δ)..(b - δ), fejerKernel2Pi K (θ - t)) +
        (1 / (2 * Real.pi)) * (∫ t in (b - δ)..(a + δ + 2 * Real.pi), fejerKernel2Pi K (θ - t)) = 1 by
          rw [← mul_add, hsplit]; exact hfull, show 0 ≤ Real.pi ^ 2 / ((K : ℝ) * δ ^ 2) by positivity]
    · rw [ite_eq_right hmem]
      have hbd : ∀ t ∈ Set.Icc (a + δ) (b - δ),
          fejerKernel2Pi K (θ - t) ≤ Real.pi ^ 2 / ((K : ℝ) * δ ^ 2) := fun t ht => by
        refine fejerKernel2Pi_le_of_dist hK hδ (by linarith) fun n => ?_
        have h1 : a + δ ≤ t := ht.1; have h2 : t ≤ b - δ := ht.2
        have hcases : θ < a ∨ b < θ := by
          by_contra h; push Not at h; exact hmem h
        by_cases hn0 : n = 0
        · subst hn0; simp only [Int.cast_zero, mul_zero, sub_zero]
          rcases hcases with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        · by_cases hn1 : n = -1
          · subst hn1; simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, sub_neg_eq_add]
            rw [abs_of_nonneg (by linarith)]; linarith
          · have hle : n ≤ -2 ∨ 1 ≤ n := by omega
            rcases hle with hneg | hpos
            · have hnr : (n : ℝ) ≤ -2 := by exact_mod_cast hneg
              rw [abs_of_nonneg (by nlinarith)]; nlinarith
            · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
              rw [abs_of_neg (by nlinarith)]; nlinarith
      have hle_int := intervalIntegral.integral_mono_on hab'
        ((hker_cont θ).intervalIntegrable (μ := MeasureTheory.volume) _ _) intervalIntegrable_const hbd
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
      have hlen : (b - δ) - (a + δ) ≤ 2 * Real.pi := by linarith
      have hle1 : (1 / (2 * Real.pi)) * ∫ t in (a + δ)..(b - δ), fejerKernel2Pi K (θ - t) ≤
          Real.pi ^ 2 / ((K : ℝ) * δ ^ 2) := by
        calc _ ≤ (1 / (2 * Real.pi)) * (((b - δ) - (a + δ)) * (Real.pi ^ 2 / ((K : ℝ) * δ ^ 2))) :=
              mul_le_mul_of_nonneg_left hle_int (by positivity)
          _ ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi) * (Real.pi ^ 2 / ((K : ℝ) * δ ^ 2))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlen (by positivity)) (by positivity)
          _ = Real.pi ^ 2 / ((K : ℝ) * δ ^ 2) := by field_simp [hpi.ne']
      linarith

end FejerAngleMajorant

section ModelApproxHelpers

open GaussianChen

lemma arcsin_sub_le_three_sqrt {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    Real.arcsin v - Real.arcsin u ≤ 3 * Real.sqrt (v - u) := by
  set α := Real.arcsin u
  set β := Real.arcsin v
  have hα0 : 0 ≤ α := Real.arcsin_nonneg.2 hu
  have hαβ : α ≤ β := Real.arcsin_le_arcsin huv
  have hβ_le : β ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two v
  have hsin_diff : v - u = 2 * Real.sin ((β - α) / 2) * Real.cos ((β + α) / 2) := by
    have hs1 : Real.sin β = v := Real.sin_arcsin (by linarith) hv
    have hs2 : Real.sin α = u := Real.sin_arcsin (by linarith) (by linarith)
    rw [← hs1, ← hs2, Real.sin_sub_sin]
  have hsin1 : (β - α) / Real.pi ≤ Real.sin ((β - α) / 2) := by
    have h1 := Real.mul_le_sin (show 0 ≤ (β - α) / 2 by linarith) (by linarith)
    linarith [show (2 / Real.pi) * ((β - α) / 2) = (β - α) / Real.pi by ring]
  have hcos1 : (β - α) / Real.pi ≤ Real.cos ((β + α) / 2) := by
    rw [← Real.sin_pi_div_two_sub]
    have harg_le : Real.pi / 2 - (β + α) / 2 ≤ Real.pi / 2 := by linarith
    have harg_ge : (β - α) / 2 ≤ Real.pi / 2 - (β + α) / 2 := by linarith
    have h1 := Real.mul_le_sin (show 0 ≤ Real.pi / 2 - (β + α) / 2 by linarith) harg_le
    have h2 : (2 / Real.pi) * ((β - α) / 2) ≤ (2 / Real.pi) * (Real.pi / 2 - (β + α) / 2) :=
      mul_le_mul_of_nonneg_left harg_ge (by positivity)
    linarith [show (2 / Real.pi) * ((β - α) / 2) = (β - α) / Real.pi by ring]
  have hsq : ((β - α) / 3) ^ 2 ≤ v - u := by
    have hprod : 2 * ((β - α) / Real.pi) ^ 2 ≤ v - u := by
      rw [hsin_diff, sq]
      have hnn : 0 ≤ (β - α) / Real.pi := by positivity
      have := mul_le_mul hsin1 hcos1 hnn (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      linarith
    have hpi_le : Real.pi ≤ 4 := by linarith [Real.pi_lt_d4]
    have hcoef : (1 / 9 : ℝ) ≤ 2 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [Real.pi_pos, Real.pi_lt_d4]
    calc ((β - α) / 3) ^ 2 = (1 / 9 : ℝ) * (β - α) ^ 2 := by ring
      _ ≤ (2 / Real.pi ^ 2) * (β - α) ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ = 2 * ((β - α) / Real.pi) ^ 2 := by ring
      _ ≤ v - u := hprod
  have hrt := (Real.le_sqrt (by linarith : 0 ≤ (β - α) / 3) (by linarith)).2 hsq
  linarith

lemma arccos_sub_le_three_sqrt {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    Real.arccos u - Real.arccos v ≤ 3 * Real.sqrt (v - u) := by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [arcsin_sub_le_three_sqrt hu huv hv]

lemma card_divisors_le_totient_of_odd_sqf {g : ℕ} (hg : 1 ≤ g) (hodd : Odd g) (hsqf : Squarefree g) :
    g.divisors.card ≤ Nat.totient g := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    by_cases hg1 : g = 1
    · subst hg1; simp
    · obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
      rcases hpg with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by subst hk0; simp at hg
      have hp_odd : Odd p := Odd.of_dvd_nat hodd (dvd_mul_right p k)
      have hk_odd : Odd k := Odd.of_dvd_nat hodd (dvd_mul_left k p)
      have hp3 : 3 ≤ p := by rcases hp_odd with ⟨m, hm⟩; have := hp.two_le; omega
      have hnot : ¬ p ∣ k := fun hd => hp.not_isUnit (hsqf p (mul_dvd_mul_left p hd))
      have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.2 hnot
      have hk_sqf : Squarefree k := hsqf.squarefree_of_dvd (dvd_mul_left k p)
      have hk_lt : k < p * k := lt_mul_of_one_lt_left (by omega) hp.one_lt
      rw [hcop.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product,
        Nat.totient_mul hcop, hp.divisors, Finset.card_pair hp.ne_one.symm, Nat.totient_prime hp]
      exact Nat.mul_le_mul (by omega) (ih k hk_lt hk1 hk_odd hk_sqf)

lemma abs_psiMod_le_sum_divisors {g : ℕ} (hg : 1 ≤ g) (hsqf : Squarefree g) (w z : GaussianInt) :
    |psiMod g w z| ≤ ∑ d ∈ g.divisors, if (d : ℤ) ∣ (w * z).im then (d : ℝ) else 0 := by
  have hprod : |psiMod g w z| ≤ ∏ p ∈ g.primeFactors, (1 + if (p : ℤ) ∣ (w * z).im then (p : ℝ) else 0) := by
    unfold psiMod
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs
    · rw [abs_of_nonpos (by linarith)]; linarith
    · norm_num
  refine hprod.trans_eq ?_
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
  · intro T hT
    have hsub := Finset.mem_powerset.1 hT
    refine Nat.mem_divisors.2 ⟨?_, by omega⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsqf]
    exact Finset.prod_dvd_prod_of_subset _ _ id hsub
  · intro T1 hT1 T2 hT2 heq
    have hpf : ∀ T ∈ g.primeFactors.powerset, (∏ p ∈ T, p).primeFactors = T := fun T hT => by
      have hsub := Finset.mem_powerset.1 hT
      clear hT; revert hsub
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert p T hp ih =>
        intro hsub
        have hpr := Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_self p T))
        have hsub' : T ⊆ g.primeFactors := fun q hq => hsub (Finset.mem_insert_of_mem hq)
        have hTpos : (∏ q ∈ T, q) ≠ 0 := (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (hsub' hq)).pos).ne'
        rw [Finset.prod_insert hp, Nat.primeFactors_mul hpr.ne_zero hTpos, hpr.primeFactors, ih hsub', Finset.singleton_union]
    rw [← hpf T1 hT1, ← hpf T2 hT2, heq]
  · intro d hd
    have hdg := Nat.dvd_of_mem_divisors hd
    have hd_sqf : Squarefree d := hsqf.squarefree_of_dvd hdg
    refine ⟨d.primeFactors, Finset.mem_powerset.2 (Nat.primeFactors_mono hdg (by omega)),
      Nat.prod_primeFactors_of_squarefree hd_sqf⟩
  · intro T hT
    have hsub := Finset.mem_powerset.1 hT
    clear hT; revert hsub
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert p T hp ih =>
      intro hsub
      have hpr := Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_self p T))
      have hsub' : T ⊆ g.primeFactors := fun q hq => hsub (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ T, q) :=
        Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hpr (Nat.prime_of_mem_primeFactors (hsub' hq))).2 (fun h => hp (h ▸ hq))
      rw [Finset.prod_insert hp, Finset.prod_insert hp, ih hsub']
      have hdvd_iff : ((p * ∏ q ∈ T, q : ℕ) : ℤ) ∣ (w * z).im ↔
          (p : ℤ) ∣ (w * z).im ∧ ((∏ q ∈ T, q : ℕ) : ℤ) ∣ (w * z).im := by
        rw [Nat.cast_mul]
        exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
          fun ⟨h1, h2⟩ => (Int.isCoprime_iff_nat_coprime.2 (by simpa using hcop)).mul_dvd h1 h2⟩
      by_cases h1 : (p : ℤ) ∣ (w * z).im <;> by_cases h2 : ((∏ q ∈ T, q : ℕ) : ℤ) ∣ (w * z).im
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hdvd_iff.2 ⟨h1, h2⟩), Nat.cast_mul]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 (hdvd_iff.1 h).2), mul_zero]
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun h => h1 (hdvd_iff.1 h).1), zero_mul]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h1 (hdvd_iff.1 h).1), mul_zero]

lemma sum_abs_psiMod_Icc_le {g Y : ℕ} (hg : 1 ≤ g) (hsqf : Squarefree g) :
    ∑ y ∈ Finset.Icc 1 Y, |psiMod g 1 ⟨0, (y : ℤ)⟩| ≤ (g.divisors.card : ℝ) * (Y : ℝ) := by
  calc ∑ y ∈ Finset.Icc 1 Y, |psiMod g 1 ⟨0, (y : ℤ)⟩|
      ≤ ∑ y ∈ Finset.Icc 1 Y, ∑ d ∈ g.divisors, if (d : ℤ) ∣ (y : ℤ) then (d : ℝ) else 0 := by
        refine Finset.sum_le_sum fun y _ => ?_
        have := abs_psiMod_le_sum_divisors hg hsqf 1 ⟨0, (y : ℤ)⟩
        simpa using this
    _ = ∑ d ∈ g.divisors, ∑ y ∈ Finset.Icc 1 Y, if (d : ℤ) ∣ (y : ℤ) then (d : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _d ∈ g.divisors, (Y : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.Icc 1 Y).filter (fun y : ℕ => (d : ℤ) ∣ (y : ℤ))).card ≤ Y / d := by
          have hsub : (Finset.Icc 1 Y).filter (fun y : ℕ => (d : ℤ) ∣ (y : ℤ)) ⊆
              (Finset.Icc 1 (Y / d)).image (fun k : ℕ => d * k) := fun y hy => by
            rcases Finset.mem_filter.1 hy with ⟨hyI, hdvd⟩
            rcases Finset.mem_Icc.1 hyI with ⟨hy1, hyY⟩
            rcases Int.ofNat_dvd.1 hdvd with ⟨k, rfl⟩
            refine Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
            · exact Nat.pos_of_ne_zero fun hk0 => by subst hk0; simp at hy1
            · exact (Nat.le_div_iff_mul_le hd_pos).2 (by rw [mul_comm]; exact hyY)
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        have hmul : (Y / d : ℕ) * d ≤ Y := Nat.div_mul_le_self Y d
        calc (((Finset.Icc 1 Y).filter (fun y : ℕ => (d : ℤ) ∣ (y : ℤ))).card : ℝ) * (d : ℝ)
            ≤ ((Y / d : ℕ) : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
          _ ≤ (Y : ℝ) := by exact_mod_cast hmul
    _ = (g.divisors.card : ℝ) * (Y : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]

def boxK0Cut (X : ℕ) : ℕ :=
  max 1 (Nat.floor ((boxK X : ℝ) / (Real.log (X : ℝ)) ^ 36))

def coarseBoxDensity (X z₀ J : ℕ) (w : GaussianInt) (z : ℝ × ℝ) : ℝ :=
  if (2 * (boxK0Cut X : ℝ)) ≤ reProdR w z ∧ reProdR w z ≤ (2 * (boxK X : ℝ)) then
    ∑ j ∈ Finset.range J,
      if ((subLeft X J j : ℝ) ^ 2 < imProdR w z ∧ imProdR w z ≤ (subRight X J j : ℝ) ^ 2) then
        allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))
      else 0
  else 0

def dispModelCoarse (X z₀ J M G₀ : ℕ) (α : ℕ → ℝ) (z : GaussianInt) : ℝ :=
  if (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im then
    8 * ∑ w ∈ primaryPrimitiveSet M,
      if ((w * z).im : ZMod 8) = 1 then
        α w.norm.natAbs * coarseBoxDensity X z₀ J w ((z.re : ℝ), (z.im : ℝ)) *
          ∑ g ∈ oddSqfUpTo G₀, psiMod g w z / (Nat.totient g : ℝ)
      else 0
  else 0

def binAngleLo (X J j : ℕ) (r_sin r_cos : ℝ) : ℝ :=
  max (Real.arcsin (min 1 (((subLeft X J j : ℝ) ^ 2) / r_sin)))
    (Real.arccos (min 1 ((2 * (boxK X : ℝ)) / r_cos)))

def binAngleHi (X J j : ℕ) (r_sin r_cos : ℝ) : ℝ :=
  min (Real.arcsin (min 1 (((subRight X J j : ℝ) ^ 2) / r_sin)))
    (Real.arccos (min 1 ((2 * (boxK0Cut X : ℝ)) / r_cos)))

lemma coarseBoxBin_angle_sandwich {X J j : ℕ} {w z : GaussianInt} {r_lo r_hi : ℝ}
    (hr_lo : 0 < r_lo) (hr1 : r_lo ≤ ‖gToC (w * z)‖) (hr2 : ‖gToC (w * z)‖ ≤ r_hi)
    (hL0 : 1 ≤ subLeft X J j) (hK0 : 1 ≤ boxK0Cut X) :
    let θ := Complex.arg (gToC (w * z))
    let inBin : Prop :=
      (2 * (boxK0Cut X : ℝ)) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
      reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (2 * (boxK X : ℝ)) ∧
      (subLeft X J j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
      imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X J j : ℝ) ^ 2
    (inBin → binAngleLo X J j r_hi r_lo ≤ θ ∧ θ ≤ binAngleHi X J j r_lo r_hi) ∧
    ((binAngleLo X J j r_lo r_hi < θ ∧ θ ≤ binAngleHi X J j r_hi r_lo ∧
      (subLeft X J j : ℝ) ^ 2 < r_lo ∧ 2 * (boxK0Cut X : ℝ) < r_lo) → inBin) := by
  intro θ inBin
  have hr_pos : 0 < ‖gToC (w * z)‖ := lt_of_lt_of_le hr_lo hr1
  have hr_hi_pos : 0 < r_hi := lt_of_lt_of_le hr_pos hr2
  have hre_eq : reProdR w ((z.re : ℝ), (z.im : ℝ)) = ‖gToC (w * z)‖ * Real.cos θ := by
    have h1 : (gToC (w * z)).re = ‖gToC (w * z)‖ * Real.cos θ := by
      have := Complex.norm_mul_cos_arg (gToC (w * z)); linarith
    have h2 : (gToC (w * z)).re = reProdR w ((z.re : ℝ), (z.im : ℝ)) := by
      unfold gToC reProdR; simp; ring
    linarith
  have him_eq : imProdR w ((z.re : ℝ), (z.im : ℝ)) = ‖gToC (w * z)‖ * Real.sin θ := by
    have h1 : (gToC (w * z)).im = ‖gToC (w * z)‖ * Real.sin θ := by
      have := Complex.norm_mul_sin_arg (gToC (w * z)); linarith
    have h2 : (gToC (w * z)).im = imProdR w ((z.re : ℝ), (z.im : ℝ)) := by
      unfold gToC imProdR; simp
    linarith
  constructor
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    have hre_pos : 0 < (gToC (w * z)).re := by
      have : (gToC (w * z)).re = reProdR w ((z.re : ℝ), (z.im : ℝ)) := by unfold gToC reProdR; simp; ring
      have : (1 : ℝ) ≤ (boxK0Cut X : ℝ) := by exact_mod_cast hK0
      linarith
    have him_pos : 0 < (gToC (w * z)).im := by
      have : (gToC (w * z)).im = imProdR w ((z.re : ℝ), (z.im : ℝ)) := by unfold gToC imProdR; simp
      have : (1 : ℝ) ≤ (subLeft X J j : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (subLeft X J j : ℝ) := by exact_mod_cast hL0
        nlinarith
      linarith
    have hθ_lo : 0 < θ := by
      by_contra h; push Not at h
      have hsin_le : Real.sin θ ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le h (Complex.neg_pi_lt_arg (gToC (w * z))).le
      have h2 : (gToC (w * z)).im = ‖gToC (w * z)‖ * Real.sin θ := by
        have := Complex.norm_mul_sin_arg (gToC (w * z)); linarith
      nlinarith
    have hθ_hi : θ < Real.pi / 2 := (Complex.arg_lt_pi_div_two_iff.2 (Or.inl hre_pos))
    have hsin_eq : Real.sin θ = imProdR w ((z.re : ℝ), (z.im : ℝ)) / ‖gToC (w * z)‖ := by
      rw [him_eq, mul_div_cancel_left₀ _ hr_pos.ne']
    have hcos_eq : Real.cos θ = reProdR w ((z.re : ℝ), (z.im : ℝ)) / ‖gToC (w * z)‖ := by
      rw [hre_eq, mul_div_cancel_left₀ _ hr_pos.ne']
    have hsin_le1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have harcsin_θ : Real.arcsin (Real.sin θ) = θ := Real.arcsin_sin (by linarith) (by linarith)
    have harccos_θ : Real.arccos (Real.cos θ) = θ := Real.arccos_cos (by linarith) (by linarith)
    constructor
    · refine max_le ?_ ?_
      · rw [← harcsin_θ]; refine Real.arcsin_le_arcsin ((min_le_right _ _).trans ?_)
        rw [hsin_eq]
        exact (div_le_div_of_nonneg_left (by positivity) hr_pos hr2).trans
          (div_le_div_of_nonneg_right hy1.le hr_pos.le)
      · rw [← harccos_θ]; refine Real.arccos_le_arccos (le_min hcos_le1 ?_)
        rw [hcos_eq]
        exact (div_le_div_of_nonneg_right hx2 hr_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hr_lo hr1)
    · refine le_min ?_ ?_
      · rw [← harcsin_θ]; refine Real.arcsin_le_arcsin (le_min hsin_le1 ?_)
        rw [hsin_eq]
        exact (div_le_div_of_nonneg_right hy2 hr_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hr_lo hr1)
      · rw [← harccos_θ]; refine Real.arccos_le_arccos ((min_le_right _ _).trans ?_)
        rw [hcos_eq]
        exact (div_le_div_of_nonneg_left (by positivity) hr_pos hr2).trans
          (div_le_div_of_nonneg_right hx1 hr_pos.le)
  · rintro ⟨hlo, hhi, hL_lt, hK_lt⟩
    have hθ_pos : 0 < θ := lt_of_le_of_lt (le_trans (Real.arcsin_nonneg.2 (by positivity)) (le_max_left _ _)) hlo
    have hθ_lt_pi2 : θ < Real.pi / 2 := by
      have h1 : θ ≤ Real.arccos (min 1 ((2 * (boxK0Cut X : ℝ)) / r_lo)) := hhi.trans (min_le_right _ _)
      have hpos : 0 < min 1 ((2 * (boxK0Cut X : ℝ)) / r_lo) := lt_min (by norm_num) (by
        have hK1 : (1 : ℝ) ≤ (boxK0Cut X : ℝ) := by exact_mod_cast hK0
        positivity)
      have hlt : Real.arccos (min 1 ((2 * (boxK0Cut X : ℝ)) / r_lo)) < Real.pi / 2 := by
        rw [Real.arccos_eq_pi_div_two_sub_arcsin]
        have : 0 < Real.arcsin (min 1 ((2 * (boxK0Cut X : ℝ)) / r_lo)) := Real.arcsin_pos.2 hpos
        linarith
      linarith
    have h1 := lt_of_le_of_lt (le_max_left _ _) hlo
    have h2 := lt_of_le_of_lt (le_max_right _ _) hlo
    have h3 := hhi.trans (min_le_left _ _)
    have h4 := hhi.trans (min_le_right _ _)
    have hsin_mono : Real.sin (Real.arcsin (min 1 (((subLeft X J j : ℝ) ^ 2) / r_lo))) < Real.sin θ :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.arcsin_nonneg.2 (show 0 ≤ min 1 (((subLeft X J j : ℝ) ^ 2) / r_lo) by positivity)]) hθ_lt_pi2.le h1
    rw [Real.sin_arcsin (by linarith [min_le_left (1 : ℝ) (((subLeft X J j : ℝ) ^ 2) / r_lo), show 0 ≤ min (1 : ℝ) (((subLeft X J j : ℝ) ^ 2) / r_lo) by positivity]) (min_le_left _ _),
      min_eq_right ((div_lt_one hr_lo).2 hL_lt).le] at hsin_mono
    have hsin_hi : Real.sin θ ≤ min 1 (((subRight X J j : ℝ) ^ 2) / r_hi) := by
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (Real.arcsin_le_pi_div_two _) h3
      rwa [Real.sin_arcsin (by linarith [show 0 ≤ min (1 : ℝ) (((subRight X J j : ℝ) ^ 2) / r_hi) by positivity]) (min_le_left _ _)] at this
    have hcos_hi : Real.cos θ ≤ min 1 ((2 * (boxK X : ℝ)) / r_hi) := by
      have hnn : 0 ≤ min (1 : ℝ) ((2 * (boxK X : ℝ)) / r_hi) := by positivity
      have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (by linarith) h2.le
      rwa [Real.cos_arccos (by linarith) (min_le_left _ _)] at this
    have hcos_lo : min 1 ((2 * (boxK0Cut X : ℝ)) / r_lo) ≤ Real.cos θ := by
      have hnn : 0 ≤ min (1 : ℝ) ((2 * (boxK0Cut X : ℝ)) / r_lo) := by positivity
      have := Real.cos_le_cos_of_nonneg_of_le_pi hθ_pos.le (Real.arccos_le_pi _) h4
      rwa [Real.cos_arccos (by linarith) (min_le_left _ _)] at this
    rw [min_eq_right ((div_lt_one hr_lo).2 hK_lt).le] at hcos_lo
    dsimp only [inBin]
    rw [hre_eq, him_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (2 * (boxK0Cut X : ℝ)) = r_lo * ((2 * (boxK0Cut X : ℝ)) / r_lo) := by field_simp [hr_lo.ne']
        _ ≤ ‖gToC (w * z)‖ * Real.cos θ := mul_le_mul hr1 hcos_lo (by positivity) hr_pos.le
    · calc ‖gToC (w * z)‖ * Real.cos θ ≤ r_hi * ((2 * (boxK X : ℝ)) / r_hi) :=
            mul_le_mul hr2 (hcos_hi.trans (min_le_right _ _)) (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩) hr_hi_pos.le
        _ = 2 * (boxK X : ℝ) := by field_simp [hr_hi_pos.ne']
    · calc (subLeft X J j : ℝ) ^ 2 = r_lo * (((subLeft X J j : ℝ) ^ 2) / r_lo) := by field_simp [hr_lo.ne']
        _ < ‖gToC (w * z)‖ * Real.sin θ :=
            lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr1 (by positivity))
              (mul_lt_mul_of_pos_left hsin_mono hr_pos)
    · calc ‖gToC (w * z)‖ * Real.sin θ ≤ r_hi * (((subRight X J j : ℝ) ^ 2) / r_hi) :=
            mul_le_mul hr2 (hsin_hi.trans (min_le_right _ _)) (Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le (by linarith)) hr_hi_pos.le
        _ = (subRight X J j : ℝ) ^ 2 := by field_simp [hr_hi_pos.ne']

end ModelApproxHelpers

section CoarseApproxAndProfile

open GaussianChen

lemma abs_psiMod_le_self {g : ℕ} (_hg : 1 ≤ g) (hsqf : Squarefree g) (w z : GaussianInt) :
    |psiMod g w z| ≤ (g : ℝ) := by
  unfold psiMod
  rw [Finset.abs_prod]
  have hprod_g : (g : ℝ) = ∏ p ∈ g.primeFactors, (p : ℝ) := by
    have := Nat.prod_primeFactors_of_squarefree hsqf
    conv_lhs => rw [← this]; simp
  rw [hprod_g]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  split_ifs
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_one]; linarith

def coarseAngleProfile (X z₀ J : ℕ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J,
    (allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ))) *
      max 0 (binAngleHi X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)) -
        binAngleLo X J j (Real.sqrt (n : ℝ)) (Real.sqrt (n : ℝ)))

lemma fejerIntervalPoly_arg_eq_gAngleCharM (K : ℕ) (u v : ℝ) {w z : GaussianInt}
    (hw : w ≠ 0) (hz : z ≠ 0) :
    fejerIntervalPoly K u v (Complex.arg (gToC (w * z))) =
      ∑ k ∈ Finset.Icc (-(K - 1 : ℤ)) ((K - 1 : ℤ)),
        (fejerIntervalCoeff K u v k * gAngleCharM k z) * gAngleCharM k w := by
  unfold fejerIntervalPoly
  refine Finset.sum_congr rfl fun k _ => ?_
  have hwz : w * z ≠ 0 := mul_ne_zero hw hz
  have hne : gToC (w * z) ≠ 0 := by
    intro h0; apply hwz
    have hsq := norm_gToC_sq (w * z)
    rw [h0, norm_zero, zero_pow (by norm_num)] at hsq
    have hgn0 : (w * z).norm.natAbs = 0 := by exact_mod_cast hsq.symm
    have hn0 : (w * z).norm = 0 := Int.natAbs_eq_zero.1 hgn0
    rw [gnorm_eq] at hn0
    exact Zsqrtd.ext (show (w * z).re = 0 by nlinarith) (show (w * z).im = 0 by nlinarith)
  have hnorm_ne : (‖gToC (w * z)‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.2 hne).ne'
  have hexp_eq : Complex.exp (Complex.I * (k : ℂ) * ((Complex.arg (gToC (w * z)) : ℝ) : ℂ)) =
      gAngleCharM k z * gAngleCharM k w := by
    rw [mul_comm (gAngleCharM k z), ← gAngleCharM_mul k w z]
    unfold gAngleCharM angleUnit
    rw [ite_eq_right hwz, ite_eq_right hne]
    have hpolar : gToC (w * z) / (‖gToC (w * z)‖ : ℂ) =
        Complex.exp ((Complex.arg (gToC (w * z)) : ℂ) * Complex.I) := by
      rw [div_eq_iff hnorm_ne]
      exact (Complex.norm_mul_exp_arg_mul_I (gToC (w * z))).symm.trans (mul_comm _ _)
    rw [hpolar, ← Complex.exp_int_mul]
    congr 1; ring
  rw [hexp_eq]; ring

set_option maxHeartbeats 400000 in
lemma subRoughs_density_approx :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      ∀ (H : ℕ), 1 ≤ H → (H : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 50) →
      ∀ j ∈ Finset.range H,
        |((subRoughs X z₀ H j).card : ℝ) / ((subRight X H j : ℝ) - (subLeft X H j : ℝ)) -
          allPrimesProd z₀| ≤ 1 / (Real.log (X : ℝ)) ^ 50 := by
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.1 (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (a := (60 : ℝ)) (s := (1 : ℝ) / 100) (by norm_num))
  obtain ⟨Y1, hY1⟩ := Filter.eventually_atTop.1 (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (a := (2 : ℝ)) (s := (1 : ℝ) / 4) (by norm_num))
  let X₀ := max (max 100000 (Nat.ceil (Real.exp (max (10 ^ 16 : ℝ) Y1)))) (Nat.ceil X2)
  refine ⟨X₀, le_trans (le_max_left _ _) (le_max_left _ _), fun X hX => ?_⟩
  dsimp only
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  have hX100 : 100000 ≤ X := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog_ge_max : max (10 ^ 16 : ℝ) Y1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (max (10 ^ 16 : ℝ) Y1) ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) (le_max_left _ _)).trans hX)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hlog_ge : (10 ^ 16 : ℝ) ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlog_ge_max
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hz₀_ge2 : 2 ≤ z₀ := by
    have : (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 := by
      have : (2 : ℝ) ≤ Real.log (X : ℝ) := by linarith
      exact this.trans (le_self_pow₀ (by linarith) (by norm_num))
    exact Nat.le_floor this
  have hz₀_le : (z₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 := Nat.floor_le (by positivity)
  have hlog_z0_le : Real.log (z₀ : ℝ) ≤ 30 * Real.log (Real.log (X : ℝ)) := by
    calc Real.log (z₀ : ℝ) ≤ Real.log ((Real.log (X : ℝ)) ^ 30) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < z₀)) hz₀_le
      _ = 30 * Real.log (Real.log (X : ℝ)) := by rw [Real.log_pow]; norm_num
  have hll_pos : 0 < Real.log (Real.log (X : ℝ)) := Real.log_pos (by linarith)
  set k : ℕ := Nat.floor (100 * Real.log (Real.log (X : ℝ)) + 200)
  have hk_ge : 100 * Real.log (Real.log (X : ℝ)) + 199 ≤ (k : ℝ) := by
    have := Nat.lt_floor_add_one (100 * Real.log (Real.log (X : ℝ)) + 200); linarith
  have hk_le : (k : ℝ) ≤ 100 * Real.log (Real.log (X : ℝ)) + 200 := Nat.floor_le (by positivity)
  have hk_cond : 6 * (Real.log (z₀ : ℝ) + 1) ≤ (2 * k : ℝ) := by linarith
  have hhalf_pow : ((1 : ℝ) / 2) ^ (2 * k) ≤ (1 / 2 : ℝ) / (Real.log (X : ℝ)) ^ 50 := by
    rw [one_div, inv_pow, div_eq_mul_inv]
    have hlog2 : (69 : ℝ) / 100 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hle_exp : 50 * Real.log (Real.log (X : ℝ)) + Real.log 2 ≤ (2 * k : ℝ) * Real.log 2 := by
      have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      nlinarith
    have hexp := Real.exp_le_exp.2 hle_exp
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      show Real.exp (50 * Real.log (Real.log (X : ℝ))) = (Real.log (X : ℝ)) ^ 50 by
        rw [mul_comm, ← Real.rpow_def_of_pos hlog_pos]; norm_cast,
      show Real.exp ((2 * k : ℝ) * Real.log 2) = (2 : ℝ) ^ (2 * k) by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_cast] at hexp
    have hpos1 : (0 : ℝ) < (Real.log (X : ℝ)) ^ 50 * 2 := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
    calc ((2 : ℝ) ^ (2 * k))⁻¹ ≤ ((Real.log (X : ℝ)) ^ 50 * 2)⁻¹ := (inv_le_inv₀ hpos2 hpos1).2 hexp
      _ = 2⁻¹ * ((Real.log (X : ℝ)) ^ 50)⁻¹ := by ring
  have hbrun_err : ((2 * k + 2 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k + 1) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) := by
    have hll_sq : (Real.log (Real.log (X : ℝ))) ^ (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
      hY1 (Real.log (X : ℝ)) ((le_max_right _ _).trans hlog_ge_max)
    have hll_sq' : (Real.log (Real.log (X : ℝ))) ^ 2 ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_two]; exact hll_sq
    have hll_le : Real.log (Real.log (X : ℝ)) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
      have h1 : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
        have : Real.exp 1 ≤ Real.log (X : ℝ) := by linarith [Real.exp_one_lt_d9]
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
      have h2 : Real.log (Real.log (X : ℝ)) ≤ (Real.log (Real.log (X : ℝ))) ^ 2 := by nlinarith
      exact h2.trans hll_sq'
    have hlog14_le : 100000 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) ≤ (1 / 100 : ℝ) * Real.log (X : ℝ) := by
      have hsplit : Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) * (Real.log (X : ℝ)) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hlog_pos]; norm_num
      have h34 : (10 ^ 7 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((3 : ℝ) / 4) := by
        have h1 : ((10 ^ 16 : ℝ)) ^ ((3 : ℝ) / 4) ≤ (Real.log (X : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hlog_ge (by norm_num)
        have h2 : ((10 ^ 16 : ℝ)) ^ ((3 : ℝ) / 4) = (10 ^ 12 : ℝ) := by
          rw [show (10 ^ 16 : ℝ) = (10 ^ 4 : ℝ) ^ (4 : ℝ) by norm_num,
            ← Real.rpow_mul (by positivity)]; norm_num
        linarith
      have hpos14 : 0 < (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hlog_pos _
      calc 100000 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)
          = (1 / 100 : ℝ) * ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) * (10 ^ 7 : ℝ)) := by ring
        _ ≤ (1 / 100 : ℝ) * ((Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) * (Real.log (X : ℝ)) ^ ((3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h34 hpos14.le) (by norm_num)
        _ = (1 / 100 : ℝ) * Real.log (X : ℝ) := by rw [← hsplit]
    have hlog_lhs : Real.log (((2 * k + 2 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k + 1)) ≤ (1 / 100 : ℝ) * Real.log (X : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hlog_2k2 : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ))]
      have h2k_r : ((2 * k + 2 : ℕ) : ℝ) ≤ 200 * Real.log (Real.log (X : ℝ)) + 402 := by push_cast; linarith
      have h2k1_r : ((2 * k + 1 : ℕ) : ℝ) ≤ 200 * Real.log (Real.log (X : ℝ)) + 401 := by push_cast; linarith
      have h14_ge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
      have hprod : ((2 * k + 1 : ℕ) : ℝ) * Real.log (z₀ : ℝ) ≤
          (200 * Real.log (Real.log (X : ℝ)) + 401) * (30 * Real.log (Real.log (X : ℝ))) :=
        mul_le_mul h2k1_r hlog_z0_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀))) (by positivity)
      have hprod2 : (200 * Real.log (Real.log (X : ℝ)) + 401) * (30 * Real.log (Real.log (X : ℝ))) ≤
          20000 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
        have hrew : (200 * Real.log (Real.log (X : ℝ)) + 401) * (30 * Real.log (Real.log (X : ℝ))) =
            6000 * (Real.log (Real.log (X : ℝ))) ^ 2 + 12030 * Real.log (Real.log (X : ℝ)) := by ring
        rw [hrew]
        exact (add_le_add (mul_le_mul_of_nonneg_left hll_sq' (by norm_num))
          (mul_le_mul_of_nonneg_left hll_le (by norm_num))).trans (by
            have hnn : 0 ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by positivity
            linarith)
      have h2k_bd : ((2 * k + 2 : ℕ) : ℝ) ≤ 602 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by linarith
      calc Real.log ((2 * k + 2 : ℕ) : ℝ) + ((2 * k + 1 : ℕ) : ℝ) * Real.log (z₀ : ℝ)
          ≤ 602 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) + 20000 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) :=
            (add_le_add (hlog_2k2.trans h2k_bd) (hprod.trans hprod2))
        _ ≤ 100000 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by
            have hnn : 0 ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 4) := by positivity
            linarith
        _ ≤ (1 / 100 : ℝ) * Real.log (X : ℝ) := hlog14_le
    have hexp := Real.exp_le_exp.2 hlog_lhs
    rw [Real.exp_log (by positivity), mul_comm ((1 / 100 : ℝ)), ← Real.rpow_def_of_pos hX_pos] at hexp
    exact hexp
  have hX2' : (Real.log (X : ℝ)) ^ (60 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) :=
    hX2 (X : ℝ) ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hX))
  intro H hH hH_le j hj
  have hAB : subLeft X H j ≤ subRight X H j := subLeft_le_subRight X H j
  have hP1P2 : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) := by
    have hfl : (X : ℝ) ^ ((1 : ℝ) / 4) - 1 < (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := Nat.sub_one_lt_floor _
    have hfl_ge : 16 ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) := by
      have : (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 : (16 ^ 4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 65536 ≤ X)
        calc (16 : ℝ) = ((16 ^ 4 : ℝ)) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      exact Nat.le_floor this
    have hP1 : boxP1 X = Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 := rfl
    have hP2 : boxP2 X = Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 := rfl
    have hdiff_nat : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 ≤ boxP2 X - (boxP1 X - 1) := by omega
    have hdiv4 : (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) / 4 - 1 ≤ ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) := by
      have := Nat.div_add_mod (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) 4
      have hlt : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have hcast : (4 : ℝ) * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) +
          ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 4 : ℕ) : ℝ) = (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by
        exact_mod_cast this
      have hmod_le : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 4 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hlt.le
      linarith
    have hX14_ge : (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have : (16 : ℝ) ≤ (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by exact_mod_cast hfl_ge
      exact this.trans (Nat.floor_le (by positivity))
    have hcast_diff : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) ≤ ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) := by
      exact_mod_cast hdiff_nat
    linarith
  have hlen_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / (16 * (H : ℝ)) ≤ (subRight X H j : ℝ) - (subLeft X H j : ℝ) := by
    have hsub_nat : (boxP2 X - (boxP1 X - 1)) / H ≤ subRight X H j - subLeft X H j := by
      unfold subLeft subRight
      have h1 : (j + 1) * (boxP2 X - (boxP1 X - 1)) = j * (boxP2 X - (boxP1 X - 1)) + (boxP2 X - (boxP1 X - 1)) := by ring
      have h2 : j * (boxP2 X - (boxP1 X - 1)) / H + (boxP2 X - (boxP1 X - 1)) / H ≤
          (j * (boxP2 X - (boxP1 X - 1)) + (boxP2 X - (boxP1 X - 1))) / H :=
        Nat.div_add_div_le_add_div
      rw [h1]; omega
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hdivH : ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) / (H : ℝ) - 1 ≤ (((boxP2 X - (boxP1 X - 1)) / H : ℕ) : ℝ) := by
      have h1 := Nat.div_add_mod (boxP2 X - (boxP1 X - 1)) H
      have h2 := Nat.mod_lt (boxP2 X - (boxP1 X - 1)) (by omega : 0 < H)
      have hc : (H : ℝ) * (((boxP2 X - (boxP1 X - 1)) / H : ℕ) : ℝ) + (((boxP2 X - (boxP1 X - 1)) % H : ℕ) : ℝ) =
          ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) := by exact_mod_cast h1
      have hmod : (((boxP2 X - (boxP1 X - 1)) % H : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast h2.le
      rw [sub_le_iff_le_add, div_le_iff₀ hHpos]; nlinarith
    have hX14_big : 16 * (H : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : (X : ℝ) ^ ((1 : ℝ) / 50) * 16 ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
        have h16 : (16 : ℝ) ≤ (X : ℝ) ^ ((23 : ℝ) / 100) := by
          have : (Real.log (X : ℝ)) ^ (1 : ℝ) ≤ (X : ℝ) ^ ((23 : ℝ) / 100) := by
            have h60 := hX2'
            have : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ (60 : ℝ) := by
              conv_lhs => rw [← Real.rpow_one (Real.log (X : ℝ))]
              exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            have : (X : ℝ) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ ((23 : ℝ) / 100) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
            rw [Real.rpow_one]; linarith
          rw [Real.rpow_one] at this; linarith
        calc (X : ℝ) ^ ((1 : ℝ) / 50) * 16 ≤ (X : ℝ) ^ ((1 : ℝ) / 50) * (X : ℝ) ^ ((23 : ℝ) / 100) :=
              mul_le_mul_of_nonneg_left h16 (by positivity)
          _ = (X : ℝ) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; norm_num
      linarith
    have hlen_sub : ((subRight X H j - subLeft X H j : ℕ) : ℝ) = (subRight X H j : ℝ) - (subLeft X H j : ℝ) := by
      rw [Nat.cast_sub hAB]
    rw [← hlen_sub]
    have hcast_s : (((boxP2 X - (boxP1 X - 1)) / H : ℕ) : ℝ) ≤ ((subRight X H j - subLeft X H j : ℕ) : ℝ) := by
      exact_mod_cast hsub_nat
    have hdiv_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / (8 * (H : ℝ)) ≤ ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) / (H : ℝ) := by
      rw [div_eq_mul_inv, show (8 * (H : ℝ))⁻¹ = (8 : ℝ)⁻¹ * (H : ℝ)⁻¹ by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [div_eq_mul_inv] at hP1P2; exact hP1P2) (by positivity)
    have h1_le : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / (16 * (H : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h8_16 : (X : ℝ) ^ ((1 : ℝ) / 4) / (8 * (H : ℝ)) = 2 * ((X : ℝ) ^ ((1 : ℝ) / 4) / (16 * (H : ℝ))) := by ring
    linarith
  have hlen_pos : 0 < (subRight X H j : ℝ) - (subLeft X H j : ℝ) :=
    lt_of_lt_of_le (by positivity) hlen_ge
  have hlen_X15 : (X : ℝ) ^ ((1 : ℝ) / 5) ≤ (subRight X H j : ℝ) - (subLeft X H j : ℝ) := by
    refine le_trans ?_ hlen_ge
    rw [le_div_iff₀ (by positivity)]
    have h16 : (16 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 100) := by
      have : (16 : ℝ) ≤ (Real.log (X : ℝ)) ^ (60 : ℝ) := by
        have h16l : (16 : ℝ) ≤ Real.log (X : ℝ) := by linarith
        have h60l : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ (60 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one (Real.log (X : ℝ))]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith
      have : (X : ℝ) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ ((3 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      linarith
    calc (X : ℝ) ^ ((1 : ℝ) / 5) * (16 * (H : ℝ))
        ≤ (X : ℝ) ^ ((1 : ℝ) / 5) * ((X : ℝ) ^ ((3 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 50)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h16 hH_le (Nat.cast_nonneg _) (by positivity)) (by positivity)
      _ = (X : ℝ) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
  have hbrun := roughInterval_card_brun_bounds hAB hz₀_ge2 hk_cond
  have hlen_cast : ((subRight X H j - subLeft X H j : ℕ) : ℝ) = (subRight X H j : ℝ) - (subLeft X H j : ℝ) :=
    Nat.cast_sub hAB
  rw [hlen_cast] at hbrun
  have hsub_eq : subRoughs X z₀ H j = roughInterval (subLeft X H j) (subRight X H j) z₀ := rfl
  rw [hsub_eq]
  have htail_div : ((2 * k + 2 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k + 1) / ((subRight X H j : ℝ) - (subLeft X H j : ℝ)) ≤
      (1 / 2 : ℝ) / (Real.log (X : ℝ)) ^ 50 := by
    calc _ ≤ (X : ℝ) ^ ((1 : ℝ) / 100) / (X : ℝ) ^ ((1 : ℝ) / 5) :=
          div_le_div₀ (by positivity) hbrun_err (by positivity) hlen_X15
      _ = 1 / (X : ℝ) ^ ((19 : ℝ) / 100) := by
          rw [← Real.rpow_sub hX_pos, show (1 : ℝ) / 100 - (1 : ℝ) / 5 = -((19 : ℝ) / 100) by norm_num,
            Real.rpow_neg hX_pos.le, one_div]
      _ ≤ (1 / 2 : ℝ) / (Real.log (X : ℝ)) ^ 50 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h2log : 2 * (Real.log (X : ℝ)) ^ 50 ≤ (Real.log (X : ℝ)) ^ (60 : ℝ) := by
            have h10 : (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ 10 := by
              have : (2 : ℝ) ≤ Real.log (X : ℝ) := by linarith
              exact this.trans (le_self_pow₀ (by linarith) (by norm_num))
            have hpow : (Real.log (X : ℝ)) ^ (60 : ℝ) = (Real.log (X : ℝ)) ^ 50 * (Real.log (X : ℝ)) ^ 10 := by
              rw [show (60 : ℝ) = ((50 + 10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_add]
            rw [hpow]; nlinarith [show (0 : ℝ) < (Real.log (X : ℝ)) ^ 50 by positivity]
          have hX_mono : (X : ℝ) ^ ((1 : ℝ) / 100) ≤ (X : ℝ) ^ ((19 : ℝ) / 100) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
          linarith
  have h2k_le_2k1 : ((2 * k + 1 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k) ≤ ((2 * k + 2 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k + 1) := by
    have hz1 : (1 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ z₀)
    have h1 : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
    have h2 : (z₀ : ℝ) ^ (2 * k) ≤ (z₀ : ℝ) ^ (2 * k + 1) := pow_le_pow_right₀ hz1 (by omega)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have h12 : (1 / 2 : ℝ) / (Real.log (X : ℝ)) ^ 50 + (1 / 2 : ℝ) / (Real.log (X : ℝ)) ^ 50 =
      1 / (Real.log (X : ℝ)) ^ 50 := by ring
  rw [abs_le]
  constructor
  · have hlo := (div_le_div_iff_of_pos_right hlen_pos).2 hbrun.1
    have hrew : (((subRight X H j : ℝ) - (subLeft X H j : ℝ)) * (allPrimesProd z₀ - ((1 : ℝ) / 2) ^ (2 * k)) -
        ((2 * k + 2 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k + 1)) / ((subRight X H j : ℝ) - (subLeft X H j : ℝ)) =
        allPrimesProd z₀ - ((1 : ℝ) / 2) ^ (2 * k) -
          ((2 * k + 2 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k + 1) / ((subRight X H j : ℝ) - (subLeft X H j : ℝ)) := by
      field_simp [hlen_pos.ne']
    rw [hrew] at hlo; linarith
  · have hhi := (div_le_div_iff_of_pos_right hlen_pos).2 hbrun.2
    have hrew : (((subRight X H j : ℝ) - (subLeft X H j : ℝ)) * (allPrimesProd z₀ + ((1 : ℝ) / 2) ^ (2 * k)) +
        ((2 * k + 1 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k)) / ((subRight X H j : ℝ) - (subLeft X H j : ℝ)) =
        allPrimesProd z₀ + ((1 : ℝ) / 2) ^ (2 * k) +
          ((2 * k + 1 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k) / ((subRight X H j : ℝ) - (subLeft X H j : ℝ)) := by
      field_simp [hlen_pos.ne']
    rw [hrew] at hhi
    have hdiv_le : ((2 * k + 1 : ℕ) : ℝ) * (z₀ : ℝ) ^ (2 * k) / ((subRight X H j : ℝ) - (subLeft X H j : ℝ)) ≤
        (1 / 2 : ℝ) / (Real.log (X : ℝ)) ^ 50 :=
      (div_le_div_of_nonneg_right h2k_le_2k1 hlen_pos.le).trans htail_div
    linarith

lemma abs_boxDensityF_sub_coarse_le {X z₀ H J : ℕ} {w : GaussianInt} {z : ℝ × ℝ}
    (hX : 100000 ≤ X) (hH : 1 ≤ H) (hJ : 1 ≤ J) (hP1 : 16 ≤ boxP1 X)
    (hH_le : (H : ℝ) ≤ (boxP1 X : ℝ)) (hJ_le : (J : ℝ) ≤ (boxP1 X : ℝ))
    (hbrun : ∀ j ∈ Finset.range H,
      |((subRoughs X z₀ H j).card : ℝ) / ((subRight X H j : ℝ) - (subLeft X H j : ℝ)) -
        allPrimesProd z₀| ≤ 1 / (Real.log (X : ℝ)) ^ 50)
    (hre : 2 * (boxK0Cut X : ℝ) ≤ reProdR w z ∧ reProdR w z ≤ 2 * (boxK X : ℝ)) :
    |boxDensityF X z₀ H w z - coarseBoxDensity X z₀ J w z| ≤
      if ((boxP1 X - 1 : ℕ) : ℝ) ^ 2 < imProdR w z ∧ imProdR w z ≤ (boxP2 X : ℝ) ^ 2 then
        (2 / (boxP1 X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ))
      else 0 := by
  have hK0_ge1 : 1 ≤ boxK0Cut X := le_max_left _ _
  have hre2 : (2 : ℝ) ≤ reProdR w z ∧ reProdR w z ≤ 2 * (boxK X : ℝ) := by
    have hK0R : (1 : ℝ) ≤ (boxK0Cut X : ℝ) := by exact_mod_cast hK0_ge1
    exact ⟨by linarith [hre.1], hre.2⟩
  unfold boxDensityF coarseBoxDensity
  rw [ite_eq_left hre2, ite_eq_left hre]
  have hP1pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
  have hP1P2_le : (boxP2 X - (boxP1 X - 1) : ℕ) ≤ 2 * boxP1 X := by
    have hP1' := hP1; unfold boxP1 at hP1'; unfold boxP1 boxP2; omega
  have hsub_bin : ∀ (M : ℕ), 1 ≤ M → ∀ y : ℝ,
      (((boxP1 X - 1 : ℕ) : ℝ) ^ 2 < y ∧ y ≤ (boxP2 X : ℝ) ^ 2) ↔
      ∃ j ∈ Finset.range M, (subLeft X M j : ℝ) ^ 2 < y ∧ y ≤ (subRight X M j : ℝ) ^ 2 := fun M hM y => by
    constructor
    · rintro ⟨hy1, hy2⟩
      have hex : ∃ j ∈ Finset.range M, y ≤ (subRight X M j : ℝ) ^ 2 :=
        ⟨M - 1, Finset.mem_range.2 (by omega), by
          rw [subRight_last hX hM]; exact hy2⟩
      classical
      set j₀ := Nat.find (show ∃ j, j < M ∧ y ≤ (subRight X M j : ℝ) ^ 2 by
        rcases hex with ⟨j, hj, hle⟩; exact ⟨j, Finset.mem_range.1 hj, hle⟩)
      have hj₀_spec := Nat.find_spec (show ∃ j, j < M ∧ y ≤ (subRight X M j : ℝ) ^ 2 by
        rcases hex with ⟨j, hj, hle⟩; exact ⟨j, Finset.mem_range.1 hj, hle⟩)
      refine ⟨j₀, Finset.mem_range.2 hj₀_spec.1, ?_, hj₀_spec.2⟩
      by_cases h0 : j₀ = 0
      · rwa [h0, subLeft_zero]
      · have hprev := Nat.find_min (show ∃ j, j < M ∧ y ≤ (subRight X M j : ℝ) ^ 2 by
          rcases hex with ⟨j, hj, hle⟩; exact ⟨j, Finset.mem_range.1 hj, hle⟩) (show j₀ - 1 < j₀ by omega)
        push Not at hprev
        have hlt := hprev (by omega)
        rwa [subRight_eq_subLeft_succ, Nat.sub_add_cancel (by omega : 1 ≤ j₀)] at hlt
    · rintro ⟨j, hj, h1, h2⟩
      have hj' := Finset.mem_range.1 hj
      have hL : (boxP1 X - 1 : ℕ) ≤ subLeft X M j := by rw [← subLeft_zero X M]; exact subLeft_mono (Nat.zero_le j)
      have hR : subRight X M j ≤ boxP2 X := subRight_le_boxP2 hX hM hj'
      have hL2 : ((boxP1 X - 1 : ℕ) : ℝ) ^ 2 ≤ (subLeft X M j : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hL) 2
      have hR2 : (subRight X M j : ℝ) ^ 2 ≤ (boxP2 X : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hR) 2
      exact ⟨lt_of_le_of_lt hL2 h1, h2.trans hR2⟩
  have huniq_bin : ∀ (M : ℕ) (y : ℝ) {j₁ j₂ : ℕ},
      ((subLeft X M j₁ : ℝ) ^ 2 < y ∧ y ≤ (subRight X M j₁ : ℝ) ^ 2) →
      ((subLeft X M j₂ : ℝ) ^ 2 < y ∧ y ≤ (subRight X M j₂ : ℝ) ^ 2) → j₁ = j₂ := fun M y j₁ j₂ h1 h2 => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : subRight X M j₁ ≤ subLeft X M j₂ := by
        rw [subRight_eq_subLeft_succ]; exact subLeft_mono (by omega)
      have hsq : (subRight X M j₁ : ℝ) ^ 2 ≤ (subLeft X M j₂ : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle) 2
      linarith
    · have hle : subRight X M j₂ ≤ subLeft X M j₁ := by
        rw [subRight_eq_subLeft_succ]; exact subLeft_mono (by omega)
      have hsq : (subRight X M j₂ : ℝ) ^ 2 ≤ (subLeft X M j₁ : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle) 2
      linarith
  set y := imProdR w z
  by_cases hy : ((boxP1 X - 1 : ℕ) : ℝ) ^ 2 < y ∧ y ≤ (boxP2 X : ℝ) ^ 2
  · rw [ite_eq_left hy]
    obtain ⟨j₁, hj₁, hy1⟩ := (hsub_bin H hH y).1 hy
    obtain ⟨j₂, hj₂, hy2⟩ := (hsub_bin J hJ y).1 hy
    have hsum1 : (∑ j ∈ Finset.range H, if (subLeft X H j : ℝ) ^ 2 < y ∧ y ≤ (subRight X H j : ℝ) ^ 2 then
          ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j else 0) =
        ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ := by
      rw [Finset.sum_eq_single j₁]
      · exact ite_eq_left hy1
      · intro j _ hne; exact ite_eq_right (fun h => hne (huniq_bin H y h hy1))
      · intro hn; exact absurd hj₁ hn
    have hsum2 : (∑ j ∈ Finset.range J, if (subLeft X J j : ℝ) ^ 2 < y ∧ y ≤ (subRight X J j : ℝ) ^ 2 then
          allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ)) else 0) =
        allPrimesProd z₀ / ((subLeft X J j₂ : ℝ) + (subRight X J j₂ : ℝ)) := by
      rw [Finset.sum_eq_single j₂]
      · exact ite_eq_left hy2
      · intro j _ hne; exact ite_eq_right (fun h => hne (huniq_bin J y h hy2))
      · intro hn; exact absurd hj₂ hn
    rw [hsum1, hsum2]
    have hinv_close : ∀ (M j : ℕ), 1 ≤ M → (M : ℝ) ≤ (boxP1 X : ℝ) →
        ((subLeft X M j : ℝ) ^ 2 < y ∧ y ≤ (subRight X M j : ℝ) ^ 2) →
        |1 / ((subLeft X M j : ℝ) + (subRight X M j : ℝ)) - 1 / (2 * Real.sqrt y)| ≤
          4 / ((boxP1 X : ℝ) * (M : ℝ)) := fun M j hM hM_le hyM => by
      have hL_ge : (boxP1 X : ℝ) - 1 ≤ (subLeft X M j : ℝ) := by
        have := boxP1_le_subLeft_add_one (H := M) (j := j) hX
        have : (boxP1 X : ℝ) ≤ (subLeft X M j : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hL_ge_half : (boxP1 X : ℝ) / 2 ≤ (subLeft X M j : ℝ) := by
        have : (16 : ℝ) ≤ (boxP1 X : ℝ) := by exact_mod_cast hP1
        linarith
      have hR_ge : (subLeft X M j : ℝ) ≤ (subRight X M j : ℝ) := by exact_mod_cast subLeft_le_subRight X M j
      have hrt_lo : (subLeft X M j : ℝ) ≤ Real.sqrt y := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]; exact Real.sqrt_le_sqrt hyM.1.le
      have hrt_hi : Real.sqrt y ≤ (subRight X M j : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]; exact Real.sqrt_le_sqrt hyM.2
      have hdiff_LR : (subRight X M j : ℝ) - (subLeft X M j : ℝ) ≤ 3 * (boxP1 X : ℝ) / (M : ℝ) := by
        have hnat := subRight_sub_subLeft_le (X := X) (j := j) hM
        have hdiv : ((boxP2 X - (boxP1 X - 1)) / M : ℕ) ≤ (2 * boxP1 X) / M := Nat.div_le_div_right hP1P2_le
        have hcast : ((subRight X M j - subLeft X M j : ℕ) : ℝ) ≤ ((2 * boxP1 X / M : ℕ) : ℝ) + 1 := by
          exact_mod_cast (hnat.trans (Nat.add_le_add_right hdiv 1))
        have hdiv_r : ((2 * boxP1 X / M : ℕ) : ℝ) ≤ 2 * (boxP1 X : ℝ) / (M : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < M))]
          exact_mod_cast Nat.div_mul_le_self (2 * boxP1 X) M
        have h1_le : (1 : ℝ) ≤ (boxP1 X : ℝ) / (M : ℝ) := (one_le_div (by exact_mod_cast (by omega : 0 < M))).2 hM_le
        have h3 : 2 * (boxP1 X : ℝ) / (M : ℝ) + (boxP1 X : ℝ) / (M : ℝ) = 3 * (boxP1 X : ℝ) / (M : ℝ) := by ring
        rw [Nat.cast_sub (subLeft_le_subRight X M j)] at hcast; linarith
      have hden1 : (boxP1 X : ℝ) ≤ (subLeft X M j : ℝ) + (subRight X M j : ℝ) := by linarith
      have hden2 : (boxP1 X : ℝ) ≤ 2 * Real.sqrt y := by linarith
      have hnum : |(2 * Real.sqrt y) - ((subLeft X M j : ℝ) + (subRight X M j : ℝ))| ≤
          (subRight X M j : ℝ) - (subLeft X M j : ℝ) := by
        rw [abs_le]; constructor <;> linarith
      rw [div_sub_div _ _ (ne_of_gt (show (0 : ℝ) < (subLeft X M j : ℝ) + (subRight X M j : ℝ) by linarith))
        (ne_of_gt (show (0 : ℝ) < 2 * Real.sqrt y by linarith)), one_mul, mul_one, abs_div,
        abs_of_pos (mul_pos (lt_of_lt_of_le hP1pos hden1) (lt_of_lt_of_le hP1pos hden2))]
      calc _ ≤ (3 * (boxP1 X : ℝ) / (M : ℝ)) / ((boxP1 X : ℝ) * (boxP1 X : ℝ)) :=
            div_le_div₀ (by positivity) (hnum.trans hdiff_LR) (by positivity) (mul_le_mul hden1 hden2 (by positivity) (by positivity))
        _ = 3 / ((boxP1 X : ℝ) * (M : ℝ)) := by field_simp [hP1pos.ne', (by exact_mod_cast (by omega : 0 < M) : (0 : ℝ) < (M : ℝ)).ne']
        _ ≤ 4 / ((boxP1 X : ℝ) * (M : ℝ)) := by gcongr; norm_num
    have hL1_ge : (boxP1 X : ℝ) / 2 ≤ (subLeft X H j₁ : ℝ) := by
      have := boxP1_le_subLeft_add_one (H := H) (j := j₁) hX
      have h1 : (boxP1 X : ℝ) ≤ (subLeft X H j₁ : ℝ) + 1 := by exact_mod_cast this
      have h16 : (16 : ℝ) ≤ (boxP1 X : ℝ) := by exact_mod_cast hP1
      linarith
    have hR1_gt : (subLeft X H j₁ : ℝ) < (subRight X H j₁ : ℝ) := by
      have hsq : (subLeft X H j₁ : ℝ) ^ 2 < (subRight X H j₁ : ℝ) ^ 2 := lt_of_lt_of_le hy1.1 hy1.2
      nlinarith [show (0 : ℝ) ≤ (subLeft X H j₁ : ℝ) by positivity, show (0 : ℝ) ≤ (subRight X H j₁ : ℝ) by positivity]
    have hsq_fac : subSqLen X H j₁ = ((subRight X H j₁ : ℝ) - (subLeft X H j₁ : ℝ)) *
        ((subLeft X H j₁ : ℝ) + (subRight X H j₁ : ℝ)) := by unfold subSqLen; ring
    have hsplit1 : ((subRoughs X z₀ H j₁).card : ℝ) / subSqLen X H j₁ =
        (((subRoughs X z₀ H j₁).card : ℝ) / ((subRight X H j₁ : ℝ) - (subLeft X H j₁ : ℝ))) *
          (1 / ((subLeft X H j₁ : ℝ) + (subRight X H j₁ : ℝ))) := by
      rw [hsq_fac, div_mul_div_comm, mul_one]
    have hap_le1 : allPrimesProd z₀ ≤ 1 := by
      unfold allPrimesProd
      calc ∏ p ∈ allPrimesLt z₀, (1 - 1 / (p : ℝ))
          ≤ ∏ _p ∈ allPrimesLt z₀, (1 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
            · unfold allPrimesLt at hp
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
              have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
              linarith
            · have : 0 ≤ 1 / (p : ℝ) := by positivity
              linarith
        _ = 1 := by simp
    have hap_nn : 0 ≤ allPrimesProd z₀ := (allPrimesProd_pos z₀).le
    rw [hsplit1]
    have htri : |(((subRoughs X z₀ H j₁).card : ℝ) / ((subRight X H j₁ : ℝ) - (subLeft X H j₁ : ℝ))) *
          (1 / ((subLeft X H j₁ : ℝ) + (subRight X H j₁ : ℝ))) -
          allPrimesProd z₀ / ((subLeft X J j₂ : ℝ) + (subRight X J j₂ : ℝ))| ≤
        |(((subRoughs X z₀ H j₁).card : ℝ) / ((subRight X H j₁ : ℝ) - (subLeft X H j₁ : ℝ)) - allPrimesProd z₀)| *
          (1 / ((subLeft X H j₁ : ℝ) + (subRight X H j₁ : ℝ))) +
        allPrimesProd z₀ * |1 / ((subLeft X H j₁ : ℝ) + (subRight X H j₁ : ℝ)) - 1 / (2 * Real.sqrt y)| +
        allPrimesProd z₀ * |1 / ((subLeft X J j₂ : ℝ) + (subRight X J j₂ : ℝ)) - 1 / (2 * Real.sqrt y)| := by
      have hrew : (((subRoughs X z₀ H j₁).card : ℝ) / ((subRight X H j₁ : ℝ) - (subLeft X H j₁ : ℝ))) *
            (1 / ((subLeft X H j₁ : ℝ) + (subRight X H j₁ : ℝ))) -
            allPrimesProd z₀ / ((subLeft X J j₂ : ℝ) + (subRight X J j₂ : ℝ)) =
          ((((subRoughs X z₀ H j₁).card : ℝ) / ((subRight X H j₁ : ℝ) - (subLeft X H j₁ : ℝ)) - allPrimesProd z₀) *
            (1 / ((subLeft X H j₁ : ℝ) + (subRight X H j₁ : ℝ)))) +
          (allPrimesProd z₀ * (1 / ((subLeft X H j₁ : ℝ) + (subRight X H j₁ : ℝ)) - 1 / (2 * Real.sqrt y)) +
            allPrimesProd z₀ * (1 / (2 * Real.sqrt y) - 1 / ((subLeft X J j₂ : ℝ) + (subRight X J j₂ : ℝ)))) := by ring
      rw [hrew]
      have h1 := abs_add_le (((((subRoughs X z₀ H j₁).card : ℝ) / ((subRight X H j₁ : ℝ) - (subLeft X H j₁ : ℝ)) - allPrimesProd z₀) *
            (1 / ((subLeft X H j₁ : ℝ) + (subRight X H j₁ : ℝ)))))
          (allPrimesProd z₀ * (1 / ((subLeft X H j₁ : ℝ) + (subRight X H j₁ : ℝ)) - 1 / (2 * Real.sqrt y)) +
            allPrimesProd z₀ * (1 / (2 * Real.sqrt y) - 1 / ((subLeft X J j₂ : ℝ) + (subRight X J j₂ : ℝ))))
      have h2 := abs_add_le (allPrimesProd z₀ * (1 / ((subLeft X H j₁ : ℝ) + (subRight X H j₁ : ℝ)) - 1 / (2 * Real.sqrt y)))
          (allPrimesProd z₀ * (1 / (2 * Real.sqrt y) - 1 / ((subLeft X J j₂ : ℝ) + (subRight X J j₂ : ℝ))))
      rw [abs_mul, abs_of_pos (one_div_pos.2 (show (0 : ℝ) < (subLeft X H j₁ : ℝ) + (subRight X H j₁ : ℝ) by linarith))] at h1
      rw [abs_mul, abs_mul, abs_of_nonneg hap_nn, abs_sub_comm (1 / (2 * Real.sqrt y))] at h2
      linarith
    have hinv_le : 1 / ((subLeft X H j₁ : ℝ) + (subRight X H j₁ : ℝ)) ≤ 1 / (boxP1 X : ℝ) :=
      one_div_le_one_div_of_le hP1pos (by linarith)
    have hterm1 : |((subRoughs X z₀ H j₁).card : ℝ) / ((subRight X H j₁ : ℝ) - (subLeft X H j₁ : ℝ)) - allPrimesProd z₀| *
        (1 / ((subLeft X H j₁ : ℝ) + (subRight X H j₁ : ℝ))) ≤ (1 / (Real.log (X : ℝ)) ^ 50) * (1 / (boxP1 X : ℝ)) :=
      mul_le_mul (hbrun j₁ hj₁) hinv_le (by positivity) (by positivity)
    have hterm2 := mul_le_mul hap_le1 (hinv_close H j₁ hH hH_le hy1) (abs_nonneg _) (by norm_num)
    have hterm3 := mul_le_mul hap_le1 (hinv_close J j₂ hJ hJ_le hy2) (abs_nonneg _) (by norm_num)
    have hbound : (1 / (Real.log (X : ℝ)) ^ 50) * (1 / (boxP1 X : ℝ)) + 1 * (4 / ((boxP1 X : ℝ) * (H : ℝ))) +
        1 * (4 / ((boxP1 X : ℝ) * (J : ℝ))) ≤
        (2 / (boxP1 X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ)) := by
      have hrew : (1 / (Real.log (X : ℝ)) ^ 50) * (1 / (boxP1 X : ℝ)) + 1 * (4 / ((boxP1 X : ℝ) * (H : ℝ))) +
          1 * (4 / ((boxP1 X : ℝ) * (J : ℝ))) =
          (1 / (boxP1 X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ)) := by ring
      rw [hrew]
      have hnn : 0 ≤ 1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ) := by positivity
      have : 1 / (boxP1 X : ℝ) ≤ 2 / (boxP1 X : ℝ) := by gcongr; norm_num
      exact mul_le_mul_of_nonneg_right this hnn
    linarith
  · rw [ite_eq_right hy]
    have h01 : ∑ j ∈ Finset.range H, (if (subLeft X H j : ℝ) ^ 2 < y ∧ y ≤ (subRight X H j : ℝ) ^ 2 then
        ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => ite_eq_right (fun h => hy ((hsub_bin H hH y).2 ⟨j, hj, h⟩))
    have h02 : ∑ j ∈ Finset.range J, (if (subLeft X J j : ℝ) ^ 2 < y ∧ y ≤ (subRight X J j : ℝ) ^ 2 then
        allPrimesProd z₀ / ((subLeft X J j : ℝ) + (subRight X J j : ℝ)) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => ite_eq_right (fun h => hy ((hsub_bin J hJ y).2 ⟨j, hj, h⟩))
    rw [h01, h02, sub_self, abs_zero]

private noncomputable def cModelBig : ℝ := (2 : ℝ) ^ (315 : ℝ)
private noncomputable def cTwo300 : ℝ := (2 : ℝ) ^ (300 : ℝ)

private lemma cTwo300_nonneg : (0 : ℝ) ≤ cTwo300 := by unfold cTwo300; positivity

private lemma natCast_two_pow_300_eq : ((2 ^ 300 : ℕ) : ℝ) = cTwo300 := by
  unfold cTwo300; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; norm_num

private lemma cModelBig_ge_1000 : (1000 : ℝ) ≤ cModelBig := by
  unfold cModelBig
  exact (show (1000 : ℝ) ≤ (2 : ℝ) ^ (10 : ℝ) by norm_num).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))

private lemma two_rpow_201_lt_cModelBig : (2 : ℝ) ^ (201 : ℝ) < cModelBig := by
  unfold cModelBig; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

private lemma const_300_le_cModelBig : 16 * (288 * cTwo300) ≤ cModelBig := by
  unfold cModelBig cTwo300
  calc 16 * (288 * (2 : ℝ) ^ (300 : ℝ))
      = (4608 : ℝ) * (2 : ℝ) ^ (300 : ℝ) := by ring
    _ ≤ (2 : ℝ) ^ (15 : ℝ) * (2 : ℝ) ^ (300 : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (2 : ℝ) ^ (315 : ℝ) := by rw [← Real.rpow_add (by norm_num)]; congr 1; norm_num

private lemma dispModelEAlpha_uBox_le {X H G₀ J : ℕ}
    (hX100 : 100000 ≤ X) (hlog_big : cModelBig ≤ Real.log (X : ℝ))
    (hlog_ge : (1000 : ℝ) ≤ Real.log (X : ℝ))
    (hXl1' : (Real.log (X : ℝ)) ^ (120 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8))
    (hH_ge : (Real.log (X : ℝ)) ^ 50 ≤ (H : ℝ)) (hJ_ge : (Real.log (X : ℝ)) ^ 50 ≤ (J : ℝ))
    (hG0_le : (G₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 28) (hP1_16 : 16 ≤ boxP1 X) :
    8 * ∑ u ∈ (Finset.Icc 2 (2 * boxK X) ×ˢ Finset.Icc 1 (boxP2 X ^ 2)), cTwo300 *
      (if u.1 < 2 * boxK0Cut X then 2 / (boxP1 X : ℝ)
       else (2 / (boxP1 X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ))) *
      (∑ g ∈ oddSqfUpTo G₀, |psiMod g 1 ⟨0, (u.2 : ℤ)⟩| / (Nat.totient g : ℝ)) ≤
    ((1 : ℝ) / 16) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hP1pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
  let U_box : Finset (ℕ × ℕ) := Finset.Icc 2 (2 * boxK X) ×ˢ Finset.Icc 1 (boxP2 X ^ 2)
  have hsum_y : ∑ y ∈ Finset.Icc 1 (boxP2 X ^ 2), ∑ g ∈ oddSqfUpTo G₀, |psiMod g 1 ⟨0, (y : ℤ)⟩| / (Nat.totient g : ℝ) ≤
      (G₀ : ℝ) * ((boxP2 X ^ 2 : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ g ∈ oddSqfUpTo G₀, ∑ y ∈ Finset.Icc 1 (boxP2 X ^ 2), |psiMod g 1 ⟨0, (y : ℤ)⟩| / (Nat.totient g : ℝ)
        = ∑ g ∈ oddSqfUpTo G₀, (∑ y ∈ Finset.Icc 1 (boxP2 X ^ 2), |psiMod g 1 ⟨0, (y : ℤ)⟩|) / (Nat.totient g : ℝ) :=
          Finset.sum_congr rfl fun g _ => (Finset.sum_div _ _ _).symm
      _ ≤ ∑ g ∈ oddSqfUpTo G₀, ((g.divisors.card : ℝ) / (Nat.totient g : ℝ)) * ((boxP2 X ^ 2 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun g hg => ?_
          rcases Finset.mem_filter.1 hg with ⟨hgI, _, hsqf⟩
          have hg1 := (Finset.mem_Icc.1 hgI).1
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (sum_abs_psiMod_Icc_le hg1 hsqf) (Nat.cast_nonneg _)
      _ ≤ ∑ _g ∈ oddSqfUpTo G₀, ((boxP2 X ^ 2 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun g hg => ?_
          rcases Finset.mem_filter.1 hg with ⟨hgI, hodd, hsqf⟩
          have hg1 := (Finset.mem_Icc.1 hgI).1
          have hle1 : (g.divisors.card : ℝ) / (Nat.totient g : ℝ) ≤ 1 :=
            (div_le_one (by exact_mod_cast Nat.totient_pos.2 (by omega))).2 (by exact_mod_cast card_divisors_le_totient_of_odd_sqf hg1 hodd hsqf)
          exact mul_le_of_le_one_left (Nat.cast_nonneg _) hle1
      _ = ((oddSqfUpTo G₀).card : ℝ) * ((boxP2 X ^ 2 : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (G₀ : ℝ) * ((boxP2 X ^ 2 : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hcard : (oddSqfUpTo G₀).card ≤ G₀ := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
          exact_mod_cast hcard
  have hsum_x : ∑ x ∈ Finset.Icc 2 (2 * boxK X),
      (if x < 2 * boxK0Cut X then 2 / (boxP1 X : ℝ)
       else (2 / (boxP1 X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ))) ≤
      (4 * (boxK0Cut X : ℝ) + 4 * (boxK X : ℝ) * (9 / (Real.log (X : ℝ)) ^ 50)) / (boxP1 X : ℝ) := by
    have hsplit_x : ∑ x ∈ Finset.Icc 2 (2 * boxK X),
          (if x < 2 * boxK0Cut X then 2 / (boxP1 X : ℝ)
           else (2 / (boxP1 X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ))) ≤
        (∑ _x ∈ (Finset.Icc 2 (2 * boxK X)).filter (fun x => x < 2 * boxK0Cut X), 2 / (boxP1 X : ℝ)) +
        (∑ _x ∈ Finset.Icc 2 (2 * boxK X), (2 / (boxP1 X : ℝ)) * (9 / (Real.log (X : ℝ)) ^ 50)) := by
      have h9 : 1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ) ≤ 9 / (Real.log (X : ℝ)) ^ 50 := by
        have h1 : 4 / (H : ℝ) ≤ 4 / (Real.log (X : ℝ)) ^ 50 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hH_ge
        have h2 : 4 / (J : ℝ) ≤ 4 / (Real.log (X : ℝ)) ^ 50 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hJ_ge
        have h9eq : 1 / (Real.log (X : ℝ)) ^ 50 + 4 / (Real.log (X : ℝ)) ^ 50 + 4 / (Real.log (X : ℝ)) ^ 50 =
            9 / (Real.log (X : ℝ)) ^ 50 := by ring
        linarith only [h1, h2, h9eq]
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs
      · linarith [show (0 : ℝ) ≤ (2 / (boxP1 X : ℝ)) * (9 / (Real.log (X : ℝ)) ^ 50) by positivity]
      · rw [zero_add]; exact mul_le_mul_of_nonneg_left h9 (by positivity)
    refine hsplit_x.trans ?_
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hc1 : (((Finset.Icc 2 (2 * boxK X)).filter (fun x => x < 2 * boxK0Cut X)).card : ℝ) ≤ 2 * (boxK0Cut X : ℝ) := by
      have hsub : (Finset.Icc 2 (2 * boxK X)).filter (fun x => x < 2 * boxK0Cut X) ⊆ Finset.range (2 * boxK0Cut X) :=
        fun x hx => Finset.mem_range.2 (Finset.mem_filter.1 hx).2
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    have hc2 : ((Finset.Icc 2 (2 * boxK X)).card : ℝ) ≤ 2 * (boxK X : ℝ) := by
      have hle : (Finset.Icc 2 (2 * boxK X)).card ≤ 2 * boxK X := by rw [Nat.card_Icc]; omega
      exact_mod_cast hle
    have h1 := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ 2 / (boxP1 X : ℝ))
    have h2 := mul_le_mul_of_nonneg_right hc2 (by positivity : (0 : ℝ) ≤ (2 / (boxP1 X : ℝ)) * (9 / (Real.log (X : ℝ)) ^ 50))
    have hrew : 2 * (boxK0Cut X : ℝ) * (2 / (boxP1 X : ℝ)) +
        2 * (boxK X : ℝ) * ((2 / (boxP1 X : ℝ)) * (9 / (Real.log (X : ℝ)) ^ 50)) =
        (4 * (boxK0Cut X : ℝ) + 4 * (boxK X : ℝ) * (9 / (Real.log (X : ℝ)) ^ 50)) / (boxP1 X : ℝ) := by ring
    linarith
  have hU_factor : ∑ u ∈ U_box, cTwo300 *
        (if u.1 < 2 * boxK0Cut X then 2 / (boxP1 X : ℝ)
         else (2 / (boxP1 X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ))) *
        (∑ g ∈ oddSqfUpTo G₀, |psiMod g 1 ⟨0, (u.2 : ℤ)⟩| / (Nat.totient g : ℝ)) =
      cTwo300 *
        (∑ x ∈ Finset.Icc 2 (2 * boxK X),
          (if x < 2 * boxK0Cut X then 2 / (boxP1 X : ℝ)
           else (2 / (boxP1 X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ)))) *
        (∑ y ∈ Finset.Icc 1 (boxP2 X ^ 2), ∑ g ∈ oddSqfUpTo G₀, |psiMod g 1 ⟨0, (y : ℤ)⟩| / (Nat.totient g : ℝ)) := by
    rw [Finset.sum_product, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hK0Cut_le : (boxK0Cut X : ℝ) ≤ 2 * (boxK X : ℝ) / (Real.log (X : ℝ)) ^ 36 := by
    unfold boxK0Cut
    have hK_ge : (Real.log (X : ℝ)) ^ 36 ≤ (boxK X : ℝ) := by
      have hK_lo : (X : ℝ) ^ ((1 : ℝ) / 2) / 8 ≤ (boxK X : ℝ) := by
        unfold boxK
        have hsq := Nat.lt_succ_sqrt X
        have hdiv := Nat.div_add_mod (Nat.sqrt X) 4
        have hlt := Nat.mod_lt (Nat.sqrt X) (by norm_num : 0 < 4)
        have hrt : (X : ℝ) ^ ((1 : ℝ) / 2) - 1 < (Nat.sqrt X : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          have h1 : (X : ℝ) < ((Nat.sqrt X : ℝ) + 1) ^ 2 := by rw [sq]; exact_mod_cast hsq
          have h2 : Real.sqrt (X : ℝ) < (Nat.sqrt X : ℝ) + 1 := by
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Nat.sqrt X : ℝ) + 1)]
            exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) h1
          linarith
        have hX12 : (100 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
          have : (100 : ℝ) ≤ (Real.log (X : ℝ)) ^ (120 : ℝ) := by
            rw [show (120 : ℝ) = ((120 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact (by linarith : (100 : ℝ) ≤ Real.log (X : ℝ)).trans (le_self_pow₀ (by linarith) (by norm_num))
          have : (X : ℝ) ^ ((1 : ℝ) / 8) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
          linarith
        have hcast : (4 : ℝ) * ((Nat.sqrt X / 4 : ℕ) : ℝ) + ((Nat.sqrt X % 4 : ℕ) : ℝ) = (Nat.sqrt X : ℝ) := by exact_mod_cast hdiv
        have hmod : ((Nat.sqrt X % 4 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hlt.le
        linarith
      have h36 : 8 * (Real.log (X : ℝ)) ^ 36 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : 8 * (Real.log (X : ℝ)) ^ 36 ≤ (Real.log (X : ℝ)) ^ (120 : ℝ) := by
          have h8 : (8 : ℝ) ≤ (Real.log (X : ℝ)) ^ 84 := by
            exact (by linarith : (8 : ℝ) ≤ Real.log (X : ℝ)).trans (le_self_pow₀ (by linarith) (by norm_num))
          rw [show (120 : ℝ) = ((36 + 84 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_add, mul_comm (8 : ℝ)]
          exact mul_le_mul_of_nonneg_left h8 (by positivity)
        have h2 : (X : ℝ) ^ ((1 : ℝ) / 8) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
        linarith
      linarith
    have hfl : (Nat.floor ((boxK X : ℝ) / (Real.log (X : ℝ)) ^ 36) : ℝ) ≤ (boxK X : ℝ) / (Real.log (X : ℝ)) ^ 36 :=
      Nat.floor_le (by positivity)
    have h1_le : (1 : ℝ) ≤ (boxK X : ℝ) / (Real.log (X : ℝ)) ^ 36 := (one_le_div (by positivity)).2 hK_ge
    have h2K : (boxK X : ℝ) / (Real.log (X : ℝ)) ^ 36 ≤ 2 * (boxK X : ℝ) / (Real.log (X : ℝ)) ^ 36 := by
      rw [mul_div_assoc]; exact le_mul_of_one_le_left (by positivity) (by norm_num)
    push_cast
    exact max_le (h1_le.trans h2K) (hfl.trans h2K)
  have hP2_le2P1 : (boxP2 X : ℝ) ≤ 3 * (boxP1 X : ℝ) := by
    have : boxP2 X ≤ 2 * boxP1 X + 1 := by unfold boxP1 boxP2; omega
    have h16 : (16 : ℝ) ≤ (boxP1 X : ℝ) := by exact_mod_cast hP1_16
    have hcast : (boxP2 X : ℝ) ≤ 2 * (boxP1 X : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hKP2_le : (boxK X : ℝ) * (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
    calc (boxK X : ℝ) * (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul (boxK_le_rpow_half hX100) (boxP2_le_rpow_quarter hX100) (Nat.cast_nonneg _) (by positivity)
      _ = (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; norm_num
  have hlog36 : 4 * (boxK0Cut X : ℝ) + 4 * (boxK X : ℝ) * (9 / (Real.log (X : ℝ)) ^ 50) ≤
      12 * (boxK X : ℝ) / (Real.log (X : ℝ)) ^ 36 := by
    have h14 : (9 : ℝ) / (Real.log (X : ℝ)) ^ 50 ≤ 1 / (Real.log (X : ℝ)) ^ 36 := by
      have hpow : (Real.log (X : ℝ)) ^ 50 = (Real.log (X : ℝ)) ^ 36 * (Real.log (X : ℝ)) ^ 14 := by rw [← pow_add]
      rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (9 : ℝ) ≤ (Real.log (X : ℝ)) ^ 14 := (by linarith : (9 : ℝ) ≤ Real.log (X : ℝ)).trans (le_self_pow₀ (by linarith) (by norm_num))
      nlinarith [show (0 : ℝ) < (Real.log (X : ℝ)) ^ 36 by positivity]
    have h2 : 4 * (boxK X : ℝ) * (9 / (Real.log (X : ℝ)) ^ 50) ≤ 4 * (boxK X : ℝ) / (Real.log (X : ℝ)) ^ 36 := by
      calc _ ≤ 4 * (boxK X : ℝ) * (1 / (Real.log (X : ℝ)) ^ 36) := mul_le_mul_of_nonneg_left h14 (by positivity)
        _ = 4 * (boxK X : ℝ) / (Real.log (X : ℝ)) ^ 36 := by ring
    have h12 : 4 * (2 * (boxK X : ℝ) / (Real.log (X : ℝ)) ^ 36) + 4 * (boxK X : ℝ) / (Real.log (X : ℝ)) ^ 36 =
        12 * (boxK X : ℝ) / (Real.log (X : ℝ)) ^ 36 := by ring
    linarith only [hK0Cut_le, h2, h12]
  rw [hU_factor]
  calc 8 * (cTwo300 * (∑ x ∈ Finset.Icc 2 (2 * boxK X), _) * (∑ y ∈ Finset.Icc 1 (boxP2 X ^ 2), _))
      ≤ 8 * (cTwo300 * ((12 * (boxK X : ℝ) / (Real.log (X : ℝ)) ^ 36) / (boxP1 X : ℝ)) *
          ((Real.log (X : ℝ)) ^ 28 * ((boxP2 X ^ 2 : ℕ) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (hsum_x.trans (div_le_div_of_nonneg_right hlog36 hP1pos.le)) cTwo300_nonneg)
          (hsum_y.trans (mul_le_mul_of_nonneg_right hG0_le (Nat.cast_nonneg _)))
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (mul_nonneg cTwo300_nonneg (by positivity))) (by norm_num)
    _ = (96 * cTwo300) * (((boxK X : ℝ) * (boxP2 X : ℝ)) * ((boxP2 X : ℝ) / (boxP1 X : ℝ))) /
          (Real.log (X : ℝ)) ^ 8 := by
        rw [Nat.cast_pow, show (Real.log (X : ℝ)) ^ 36 = (Real.log (X : ℝ)) ^ 28 * (Real.log (X : ℝ)) ^ 8 by rw [← pow_add]]
        field_simp [hP1pos.ne', hlog_pos.ne']; ring
    _ ≤ (288 * cTwo300) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 8 := by
        have hrat : (boxP2 X : ℝ) / (boxP1 X : ℝ) ≤ 3 := (div_le_iff₀ hP1pos).2 hP2_le2P1
        have hprod : ((boxK X : ℝ) * (boxP2 X : ℝ)) * ((boxP2 X : ℝ) / (boxP1 X : ℝ)) ≤ 3 * (X : ℝ) ^ ((3 : ℝ) / 4) := by
          calc _ ≤ (X : ℝ) ^ ((3 : ℝ) / 4) * 3 := mul_le_mul hKP2_le hrat (by positivity) (by positivity)
            _ = 3 * (X : ℝ) ^ ((3 : ℝ) / 4) := by ring
        have hnum : (96 * cTwo300) * (((boxK X : ℝ) * (boxP2 X : ℝ)) * ((boxP2 X : ℝ) / (boxP1 X : ℝ))) ≤
            (288 * cTwo300) * (X : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [show (288 * cTwo300) * (X : ℝ) ^ ((3 : ℝ) / 4) = (96 * cTwo300) * (3 * (X : ℝ) ^ ((3 : ℝ) / 4)) by ring]
          exact mul_le_mul_of_nonneg_left hprod (mul_nonneg (by norm_num) cTwo300_nonneg)
        exact div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ ((1 : ℝ) / 16) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) := by
        rw [show (Real.log (X : ℝ)) ^ 8 = (Real.log (X : ℝ)) ^ 6 * (Real.log (X : ℝ)) ^ 2 by rw [← pow_add],
          show ((1 : ℝ) / 16) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) =
            ((1 : ℝ) / 16) * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hc : 16 * (288 * cTwo300) ≤ (Real.log (X : ℝ)) ^ 2 := by
          have h2 : cModelBig ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlog_big, hlog_ge]
          exact const_300_le_cModelBig.trans h2
        have hpos : (0 : ℝ) < (X : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (X : ℝ)) ^ 6 := by positivity
        nlinarith only [hc, hpos]


lemma boxDensityF_le_two_div_boxP1 {X z₀ H : ℕ} (hX100 : 100000 ≤ X) (hP1_16 : 16 ≤ boxP1 X)
    (w : GaussianInt) (z : ℝ × ℝ) :
    boxDensityF X z₀ H w z ≤ 2 / (boxP1 X : ℝ) := by
  have hP1pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
  unfold boxDensityF
  split_ifs with hre
  · set y := imProdR w z
    by_cases hy : ∃ j ∈ Finset.range H, (subLeft X H j : ℝ) ^ 2 < y ∧ y ≤ (subRight X H j : ℝ) ^ 2
    · rcases hy with ⟨j₀, hj₀, hy0⟩
      have hsum_eq : (∑ j ∈ Finset.range H, if (subLeft X H j : ℝ) ^ 2 < y ∧ y ≤ (subRight X H j : ℝ) ^ 2 then
            ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j else 0) =
          ((subRoughs X z₀ H j₀).card : ℝ) / subSqLen X H j₀ := by
        rw [Finset.sum_eq_single j₀]
        · exact ite_eq_left hy0
        · intro j _ hne; refine ite_eq_right (fun h => hne ?_)
          by_contra hne'
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · have hnat : subRight X H j ≤ subLeft X H j₀ := by
              rw [subRight_eq_subLeft_succ]; exact subLeft_mono (by omega)
            have : (subRight X H j : ℝ) ^ 2 ≤ (subLeft X H j₀ : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnat) 2
            linarith
          · have hnat : subRight X H j₀ ≤ subLeft X H j := by
              rw [subRight_eq_subLeft_succ]; exact subLeft_mono (by omega)
            have : (subRight X H j₀ : ℝ) ^ 2 ≤ (subLeft X H j : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnat) 2
            linarith
        · intro hn; exact absurd hj₀ hn
      rw [hsum_eq]
      have hcard_le : ((subRoughs X z₀ H j₀).card : ℝ) ≤ (subRight X H j₀ : ℝ) - (subLeft X H j₀ : ℝ) := by
        have hsub : subRoughs X z₀ H j₀ ⊆ Finset.Ioc (subLeft X H j₀) (subRight X H j₀) := fun b hb => by
          rw [subRoughs, mem_roughInterval_iff] at hb; exact Finset.mem_Ioc.2 ⟨hb.1, hb.2.1⟩
        have hle := (Finset.card_le_card hsub).trans (by rw [Nat.card_Ioc])
        rw [← Nat.cast_sub (subLeft_le_subRight X H j₀)]; exact_mod_cast hle
      have hL_ge : (boxP1 X : ℝ) / 2 ≤ (subLeft X H j₀ : ℝ) := by
        have := boxP1_le_subLeft_add_one (H := H) (j := j₀) hX100
        have h1 : (boxP1 X : ℝ) ≤ (subLeft X H j₀ : ℝ) + 1 := by exact_mod_cast this
        have h16 : (16 : ℝ) ≤ (boxP1 X : ℝ) := by exact_mod_cast hP1_16
        linarith
      have hR_gt : (subLeft X H j₀ : ℝ) < (subRight X H j₀ : ℝ) := by
        have hsqlt : (subLeft X H j₀ : ℝ) ^ 2 < (subRight X H j₀ : ℝ) ^ 2 := lt_of_lt_of_le hy0.1 hy0.2
        nlinarith [Nat.cast_nonneg (α := ℝ) (subLeft X H j₀), Nat.cast_nonneg (α := ℝ) (subRight X H j₀)]
      have hsq : subSqLen X H j₀ = ((subRight X H j₀ : ℝ) - (subLeft X H j₀ : ℝ)) *
          ((subLeft X H j₀ : ℝ) + (subRight X H j₀ : ℝ)) := by unfold subSqLen; ring
      rw [hsq]
      have hpos_diff : 0 < (subRight X H j₀ : ℝ) - (subLeft X H j₀ : ℝ) := by linarith
      have hpos_sum : 0 < (subLeft X H j₀ : ℝ) + (subRight X H j₀ : ℝ) := by linarith
      calc ((subRoughs X z₀ H j₀).card : ℝ) / (((subRight X H j₀ : ℝ) - (subLeft X H j₀ : ℝ)) *
              ((subLeft X H j₀ : ℝ) + (subRight X H j₀ : ℝ)))
          ≤ ((subRight X H j₀ : ℝ) - (subLeft X H j₀ : ℝ)) / (((subRight X H j₀ : ℝ) - (subLeft X H j₀ : ℝ)) *
              ((subLeft X H j₀ : ℝ) + (subRight X H j₀ : ℝ))) :=
            div_le_div_of_nonneg_right hcard_le (mul_pos hpos_diff hpos_sum).le
        _ = 1 / ((subLeft X H j₀ : ℝ) + (subRight X H j₀ : ℝ)) := by
            rw [div_mul_eq_div_div, div_self hpos_diff.ne']
        _ ≤ 1 / (boxP1 X : ℝ) := one_div_le_one_div_of_le hP1pos (by linarith)
        _ ≤ 2 / (boxP1 X : ℝ) := by gcongr; norm_num
    · push Not at hy
      rw [Finset.sum_eq_zero fun j hj => ite_eq_right (fun h => by linarith [hy j hj h.1])]; positivity
  · positivity

set_option maxHeartbeats 600000 in
private lemma dispModelEAlpha_step1_le {X z₀ H G₀ J M : ℕ} {α β : ℕ → ℝ}
    (hX100 : 100000 ≤ X) (hH1 : 1 ≤ H) (hJ1 : 1 ≤ J) (hP1_16 : 16 ≤ boxP1 X)
    (hH_leP1 : (H : ℝ) ≤ (boxP1 X : ℝ)) (hJ_leP1 : (J : ℝ) ≤ (boxP1 X : ℝ))
    (hbrun : ∀ j ∈ Finset.range H, |((subRoughs X z₀ H j).card : ℝ) / ((subRight X H j : ℝ) - (subLeft X H j : ℝ)) - allPrimesProd z₀| ≤ 1 / (Real.log (X : ℝ)) ^ 50)
    (hM1 : 1 ≤ M) (hα_le1 : ∀ m, |α m| ≤ 1) (hβ : ∀ r, |β r| ≤ 1)
    (hmult : ∀ n ∈ Finset.Icc 2 X, ((primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧ w.norm.natAbs ∣ n)).card ≤ 2 ^ 300) :
    ∑ z ∈ zBox X M, |β z.norm.natAbs * (dispModelEAlpha X z₀ H M G₀ α z - dispModelCoarse X z₀ J M G₀ α z)| ≤
      8 * ∑ u ∈ (Finset.Icc 2 (2 * boxK X) ×ˢ Finset.Icc 1 (boxP2 X ^ 2)), cTwo300 *
        (if u.1 < 2 * boxK0Cut X then 2 / (boxP1 X : ℝ)
         else (2 / (boxP1 X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ))) *
        (∑ g ∈ oddSqfUpTo G₀, |psiMod g 1 ⟨0, (u.2 : ℤ)⟩| / (Nat.totient g : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hboxF_le : ∀ w z, boxDensityF X z₀ H w z ≤ 2 / (boxP1 X : ℝ) := boxDensityF_le_two_div_boxP1 hX100 hP1_16
  let U_box : Finset (ℕ × ℕ) := Finset.Icc 2 (2 * boxK X) ×ˢ Finset.Icc 1 (boxP2 X ^ 2)
  have hpt_z : ∀ z ∈ zBox X M,
      |β z.norm.natAbs * (dispModelEAlpha X z₀ H M G₀ α z - dispModelCoarse X z₀ J M G₀ α z)| ≤
      8 * ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧
          2 ≤ (w * z).re ∧ (w * z).re ≤ (2 * boxK X : ℤ) ∧
          1 ≤ (w * z).im ∧ (w * z).im ≤ ((boxP2 X ^ 2 : ℕ) : ℤ)),
        (if (w * z).re < (2 * boxK0Cut X : ℤ) then 2 / (boxP1 X : ℝ)
         else (2 / (boxP1 X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ))) *
        (∑ g ∈ oddSqfUpTo G₀, |psiMod g 1 ⟨0, (w * z).im⟩| / (Nat.totient g : ℝ)) := fun z _ => by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hβ _)).trans ?_
    unfold dispModelEAlpha dispModelCoarse
    split_ifs with hz2
    · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases h8 : (((w * z).im : ZMod 8) = 1)
      · rw [ite_eq_left h8, ite_eq_left h8]
        by_cases hcond : α w.norm.natAbs ≠ 0 ∧ 2 ≤ (w * z).re ∧ (w * z).re ≤ (2 * boxK X : ℤ) ∧
            1 ≤ (w * z).im ∧ (w * z).im ≤ ((boxP2 X ^ 2 : ℕ) : ℤ)
        · rw [ite_eq_left hcond, ← sub_mul, ← mul_sub, abs_mul, abs_mul]
          have hpsi_bd : |∑ g ∈ oddSqfUpTo G₀, psiMod g w z / (Nat.totient g : ℝ)| ≤
              ∑ g ∈ oddSqfUpTo G₀, |psiMod g 1 ⟨0, (w * z).im⟩| / (Nat.totient g : ℝ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g hg => ?_)
            have hgt : 0 < (Nat.totient g : ℝ) := by
              exact_mod_cast Nat.totient_pos.2 (by have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hg).1).1; omega)
            rw [abs_div, abs_of_pos hgt]
            have hpeq : psiMod g w z = psiMod g 1 ⟨0, (w * z).im⟩ := by
              unfold psiMod; refine Finset.prod_congr rfl fun p _ => ?_; simp
            rw [hpeq]
          have hdens_bd : |boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) -
                coarseBoxDensity X z₀ J w ((z.re : ℝ), (z.im : ℝ))| ≤
              if (w * z).re < (2 * boxK0Cut X : ℤ) then 2 / (boxP1 X : ℝ)
              else (2 / (boxP1 X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ)) := by
            have hre_eq : reProdR w ((z.re : ℝ), (z.im : ℝ)) = ((w * z).re : ℝ) := by
              unfold reProdR; rw [gmul_re]; push_cast; ring
            by_cases hlt : (w * z).re < (2 * boxK0Cut X : ℤ)
            · rw [ite_eq_left hlt]
              have hc0 : coarseBoxDensity X z₀ J w ((z.re : ℝ), (z.im : ℝ)) = 0 := by
                unfold coarseBoxDensity; refine ite_eq_right (fun h => ?_)
                have h1 : ((w * z).re : ℝ) < 2 * (boxK0Cut X : ℝ) := by exact_mod_cast hlt
                linarith [h.1]
              have hbf_nn : 0 ≤ boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) := by
                unfold boxDensityF; split_ifs
                · exact Finset.sum_nonneg fun j _ => by
                    split_ifs
                    · refine div_nonneg (Nat.cast_nonneg _) ?_
                      unfold subSqLen
                      have hle : (subLeft X H j : ℝ) ≤ (subRight X H j : ℝ) := by exact_mod_cast subLeft_le_subRight X H j
                      nlinarith [Nat.cast_nonneg (α := ℝ) (subLeft X H j)]
                    · exact le_rfl
                · norm_num
              rw [hc0, sub_zero, abs_of_nonneg hbf_nn]
              exact hboxF_le w _
            · rw [ite_eq_right hlt]
              have hre_ge : 2 * (boxK0Cut X : ℝ) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) := by
                rw [hre_eq]; exact_mod_cast (by omega : (2 * boxK0Cut X : ℤ) ≤ (w * z).re)
              have hre_le : reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ) := by
                rw [hre_eq]; exact_mod_cast hcond.2.2.1
              have hb := abs_boxDensityF_sub_coarse_le hX100 hH1 hJ1 hP1_16 hH_leP1 hJ_leP1 hbrun ⟨hre_ge, hre_le⟩
              refine hb.trans ?_; split_ifs; exact le_rfl; positivity
          exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (hα_le1 _) |>.trans hdens_bd) hpsi_bd (abs_nonneg _) (by split_ifs <;> positivity)
        · rw [ite_eq_right hcond]
          have h0 : α w.norm.natAbs * boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) *
              (∑ g ∈ oddSqfUpTo G₀, psiMod g w z / (Nat.totient g : ℝ)) -
              α w.norm.natAbs * coarseBoxDensity X z₀ J w ((z.re : ℝ), (z.im : ℝ)) *
              (∑ g ∈ oddSqfUpTo G₀, psiMod g w z / (Nat.totient g : ℝ)) = 0 := by
            by_cases hα0 : α w.norm.natAbs = 0
            · simp [hα0]
            · have hre_eq : reProdR w ((z.re : ℝ), (z.im : ℝ)) = ((w * z).re : ℝ) := by unfold reProdR; rw [gmul_re]; push_cast; ring
              have him_eq : imProdR w ((z.re : ℝ), (z.im : ℝ)) = ((w * z).im : ℝ) := by unfold imProdR; rw [gmul_im]; push_cast; ring
              have hbf0 : boxDensityF X z₀ H w ((z.re : ℝ), (z.im : ℝ)) = 0 := by
                unfold boxDensityF
                by_cases hre : (2 : ℝ) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ)
                · rw [ite_eq_left hre]
                  refine Finset.sum_eq_zero fun j hj => ite_eq_right fun hy => ?_
                  apply hcond; refine ⟨hα0, ?_, ?_, ?_, ?_⟩
                  · exact_mod_cast (hre_eq ▸ hre.1)
                  · exact_mod_cast (hre_eq ▸ hre.2)
                  · have hL : (1 : ℝ) ≤ (subLeft X H j : ℝ) ^ 2 := by
                      have : 1 ≤ subLeft X H j := by have := boxP1_le_subLeft_add_one (H := H) (j := j) hX100; omega
                      have : (1 : ℝ) ≤ (subLeft X H j : ℝ) := by exact_mod_cast this
                      nlinarith
                    have : (1 : ℝ) < ((w * z).im : ℝ) := lt_of_le_of_lt hL (him_eq ▸ hy.1)
                    have : (1 : ℤ) < (w * z).im := by exact_mod_cast this
                    omega
                  · have hR : (subRight X H j : ℝ) ^ 2 ≤ ((boxP2 X ^ 2 : ℕ) : ℝ) := by
                      rw [Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast subRight_le_boxP2 hX100 hH1 (Finset.mem_range.1 hj)) 2
                    exact_mod_cast ((him_eq ▸ hy.2).trans hR)
                · exact ite_eq_right hre
              have hcf0 : coarseBoxDensity X z₀ J w ((z.re : ℝ), (z.im : ℝ)) = 0 := by
                unfold coarseBoxDensity
                by_cases hre : 2 * (boxK0Cut X : ℝ) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧ reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ 2 * (boxK X : ℝ)
                · rw [ite_eq_left hre]
                  refine Finset.sum_eq_zero fun j hj => ite_eq_right fun hy => ?_
                  apply hcond; refine ⟨hα0, ?_, ?_, ?_, ?_⟩
                  · have h1 : (2 : ℝ) ≤ 2 * (boxK0Cut X : ℝ) := by
                      have hK1 : (1 : ℝ) ≤ (boxK0Cut X : ℝ) := by exact_mod_cast (le_max_left 1 _ : 1 ≤ boxK0Cut X)
                      linarith only [hK1]
                    exact_mod_cast (h1.trans (hre_eq ▸ hre.1))
                  · exact_mod_cast (hre_eq ▸ hre.2)
                  · have hL : (1 : ℝ) ≤ (subLeft X J j : ℝ) ^ 2 := by
                      have : 1 ≤ subLeft X J j := by have := boxP1_le_subLeft_add_one (H := J) (j := j) hX100; omega
                      have : (1 : ℝ) ≤ (subLeft X J j : ℝ) := by exact_mod_cast this
                      nlinarith
                    have : (1 : ℝ) < ((w * z).im : ℝ) := lt_of_le_of_lt hL (him_eq ▸ hy.1)
                    have : (1 : ℤ) < (w * z).im := by exact_mod_cast this
                    omega
                  · have hR : (subRight X J j : ℝ) ^ 2 ≤ ((boxP2 X ^ 2 : ℕ) : ℝ) := by
                      rw [Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast subRight_le_boxP2 hX100 hJ1 (Finset.mem_range.1 hj)) 2
                    exact_mod_cast ((him_eq ▸ hy.2).trans hR)
                · exact ite_eq_right hre
              rw [hbf0, hcf0]; ring
          rw [h0, abs_zero]
      · rw [ite_eq_right h8, ite_eq_right h8, sub_self, abs_zero]; split_ifs <;> positivity
    · rw [sub_self, abs_zero]; positivity
  calc ∑ z ∈ zBox X M, |β z.norm.natAbs * (dispModelEAlpha X z₀ H M G₀ α z - dispModelCoarse X z₀ J M G₀ α z)|
      ≤ 8 * ∑ z ∈ zBox X M, ∑ w ∈ (primaryPrimitiveSet M).filter (fun w => α w.norm.natAbs ≠ 0 ∧
          2 ≤ (w * z).re ∧ (w * z).re ≤ (2 * boxK X : ℤ) ∧
          1 ≤ (w * z).im ∧ (w * z).im ≤ ((boxP2 X ^ 2 : ℕ) : ℤ)),
        (if (w * z).re < (2 * boxK0Cut X : ℤ) then 2 / (boxP1 X : ℝ)
         else (2 / (boxP1 X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ))) *
        (∑ g ∈ oddSqfUpTo G₀, |psiMod g 1 ⟨0, (w * z).im⟩| / (Nat.totient g : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt_z
    _ = 8 * ∑ p ∈ (zBox X M ×ˢ primaryPrimitiveSet M).filter (fun p => α p.2.norm.natAbs ≠ 0 ∧
          2 ≤ (p.2 * p.1).re ∧ (p.2 * p.1).re ≤ (2 * boxK X : ℤ) ∧
          1 ≤ (p.2 * p.1).im ∧ (p.2 * p.1).im ≤ ((boxP2 X ^ 2 : ℕ) : ℤ)),
        (if (p.2 * p.1).re < (2 * boxK0Cut X : ℤ) then 2 / (boxP1 X : ℝ)
         else (2 / (boxP1 X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ))) *
        (∑ g ∈ oddSqfUpTo G₀, |psiMod g 1 ⟨0, (p.2 * p.1).im⟩| / (Nat.totient g : ℝ)) := by
          congr 1; rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun z _ => by rw [Finset.sum_filter]
    _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          set P := (zBox X M ×ˢ primaryPrimitiveSet M).filter (fun p => α p.2.norm.natAbs ≠ 0 ∧
            2 ≤ (p.2 * p.1).re ∧ (p.2 * p.1).re ≤ (2 * boxK X : ℤ) ∧
            1 ≤ (p.2 * p.1).im ∧ (p.2 * p.1).im ≤ ((boxP2 X ^ 2 : ℕ) : ℤ))
          have hmaps : ∀ p ∈ P, ((p.2 * p.1).re.toNat, (p.2 * p.1).im.toNat) ∈ U_box := fun p hp => by
            rcases Finset.mem_filter.1 hp with ⟨_, _, h1, h2, h3, h4⟩
            exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_le_sum fun u hu => ?_
          have hu_re : 2 ≤ u.1 ∧ u.1 ≤ 2 * boxK X := Finset.mem_Icc.1 (Finset.mem_product.1 hu).1
          have hu_im : 1 ≤ u.2 ∧ u.2 ≤ boxP2 X ^ 2 := Finset.mem_Icc.1 (Finset.mem_product.1 hu).2
          have hconst : ∀ p ∈ P.filter (fun p => ((p.2 * p.1).re.toNat, (p.2 * p.1).im.toNat) = u),
              (if (p.2 * p.1).re < (2 * boxK0Cut X : ℤ) then 2 / (boxP1 X : ℝ)
               else (2 / (boxP1 X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ))) *
              (∑ g ∈ oddSqfUpTo G₀, |psiMod g 1 ⟨0, (p.2 * p.1).im⟩| / (Nat.totient g : ℝ)) =
              (if u.1 < 2 * boxK0Cut X then 2 / (boxP1 X : ℝ)
               else (2 / (boxP1 X : ℝ)) * (1 / (Real.log (X : ℝ)) ^ 50 + 4 / (H : ℝ) + 4 / (J : ℝ))) *
              (∑ g ∈ oddSqfUpTo G₀, |psiMod g 1 ⟨0, (u.2 : ℤ)⟩| / (Nat.totient g : ℝ)) := fun p hp => by
            rcases Finset.mem_filter.1 hp with ⟨hpP, hpeq⟩
            rcases Finset.mem_filter.1 hpP with ⟨_, _, h1, _, h3, _⟩
            have hre_eq : (p.2 * p.1).re = (u.1 : ℤ) := by
              have h := congrArg Prod.fst hpeq; rw [← h, Int.toNat_of_nonneg (by omega)]
            have him_eq : (p.2 * p.1).im = (u.2 : ℤ) := by
              have h := congrArg Prod.snd hpeq; rw [← h, Int.toNat_of_nonneg (by omega)]
            rw [hre_eq, him_eq]
            have hiff : (u.1 : ℤ) < (2 * boxK0Cut X : ℤ) ↔ u.1 < 2 * boxK0Cut X := by omega
            by_cases h : u.1 < 2 * boxK0Cut X <;> simp [h, hiff]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> positivity)
          have hu_norm : u.1 ^ 2 + u.2 ^ 2 ∈ Finset.Icc 2 X := by
            refine Finset.mem_Icc.2 ⟨by nlinarith, ?_⟩
            have hK2 : (2 * boxK X) ^ 2 ≤ X / 4 := by
              have h1 : 4 * boxK X ≤ Nat.sqrt X := by unfold boxK; omega
              have h2 : (4 * boxK X) ^ 2 ≤ X := by rw [sq]; exact (Nat.mul_le_mul h1 h1).trans (Nat.sqrt_le X)
              have h4 : 4 * (2 * boxK X) ^ 2 = (4 * boxK X) ^ 2 := by ring
              omega
            have hP24 : (boxP2 X ^ 2) ^ 2 ≤ X / 16 := by
              have h1 : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / 2 := by
                unfold boxP2
                have : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) ≤ (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) / 2 := by
                  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; exact_mod_cast Nat.div_mul_le_self _ 2
                linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))]
              have h2 : ((boxP2 X : ℝ) ^ 4) ≤ (X : ℝ) / 16 := by
                calc (boxP2 X : ℝ) ^ 4 ≤ ((X : ℝ) ^ ((1 : ℝ) / 4) / 2) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
                  _ = ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) / 16 := by ring
                  _ = (X : ℝ) / 16 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
              have h3 : (((boxP2 X ^ 2) ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / 16 := by push_cast; ring_nf; linarith
              have h4 : 16 * ((boxP2 X ^ 2) ^ 2) ≤ X := by exact_mod_cast (by linarith : (16 : ℝ) * (((boxP2 X ^ 2) ^ 2 : ℕ) : ℝ) ≤ (X : ℝ))
              omega
            have h1 : u.1 ^ 2 ≤ (2 * boxK X) ^ 2 := Nat.pow_le_pow_left hu_re.2 2
            have h2 : u.2 ^ 2 ≤ (boxP2 X ^ 2) ^ 2 := Nat.pow_le_pow_left hu_im.2 2
            omega
          have hcard_fib : (P.filter (fun p => ((p.2 * p.1).re.toNat, (p.2 * p.1).im.toNat) = u)).card ≤ 2 ^ 300 := by
            refine (Finset.card_le_card_of_injOn Prod.snd ?_ ?_).trans (hmult (u.1 ^ 2 + u.2 ^ 2) hu_norm)
            · intro p hp
              rcases Finset.mem_filter.1 hp with ⟨hpP, hpeq⟩
              rcases Finset.mem_filter.1 hpP with ⟨hprod, hαw, h1, _, h3, _⟩
              have hre_eq : (p.2 * p.1).re = (u.1 : ℤ) := by
                have h := congrArg Prod.fst hpeq; rw [← h, Int.toNat_of_nonneg (by omega)]
              have him_eq : (p.2 * p.1).im = (u.2 : ℤ) := by
                have h := congrArg Prod.snd hpeq; rw [← h, Int.toNat_of_nonneg (by omega)]
              have hnorm_eq : (p.2 * p.1).norm.natAbs = u.1 ^ 2 + u.2 ^ 2 := by
                rw [gnorm_eq, hre_eq, him_eq]; exact_mod_cast Int.natAbs_natCast (u.1 ^ 2 + u.2 ^ 2)
              refine Finset.mem_filter.2 ⟨(Finset.mem_product.1 hprod).2, hαw, ?_⟩
              rw [← hnorm_eq, Zsqrtd.norm_mul, Int.natAbs_mul]; exact dvd_mul_right _ _
            · intro p1 hp1 p2 hp2 hEq
              rcases Finset.mem_filter.1 hp1 with ⟨hp1P, hp1eq⟩
              rcases Finset.mem_filter.1 hp2 with ⟨hp2P, hp2eq⟩
              rcases Finset.mem_filter.1 hp1P with ⟨hpr1, _, h1a, _, h3a, _⟩
              rcases Finset.mem_filter.1 hp2P with ⟨hpr2, _, h1b, _, h3b, _⟩
              have hre1 : (p1.2 * p1.1).re = (u.1 : ℤ) := by
                have ha := congrArg Prod.fst hp1eq; rw [← ha, Int.toNat_of_nonneg (by omega)]
              have hre2 : (p2.2 * p2.1).re = (u.1 : ℤ) := by
                have hb := congrArg Prod.fst hp2eq; rw [← hb, Int.toNat_of_nonneg (by omega)]
              have him1 : (p1.2 * p1.1).im = (u.2 : ℤ) := by
                have ha := congrArg Prod.snd hp1eq; rw [← ha, Int.toNat_of_nonneg (by omega)]
              have him2 : (p2.2 * p2.1).im = (u.2 : ℤ) := by
                have hb := congrArg Prod.snd hp2eq; rw [← hb, Int.toNat_of_nonneg (by omega)]
              have hprod_eq : p1.2 * p1.1 = p2.2 * p2.1 := Zsqrtd.ext (hre1.trans hre2.symm) (him1.trans him2.symm)
              have hw_ne : p1.2 ≠ 0 := by
                intro h0; have := (mem_primaryPrimitiveSet_iff.1 (Finset.mem_product.1 hpr1).2).1
                rw [h0] at this; simp at this
                omega
              have hz_eq : p1.1 = p2.1 := mul_left_cancel₀ hw_ne (hEq ▸ hprod_eq)
              exact Prod.ext hz_eq hEq
          exact ((Nat.cast_le (α := ℝ)).2 hcard_fib).trans_eq natCast_two_pow_300_eq

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2000 in
lemma dispModelEAlpha_sub_coarse_le :
    ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
      ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
        let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
        let H := Nat.floor ((X : ℝ) ^ (δ / 100))
        let G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 28)
        let J := Nat.floor ((Real.log (X : ℝ)) ^ 118)
        ∀ (M : ℕ) (α β : ℕ → ℝ),
          Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4 + δ)) ≤ M →
          M ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) →
          TypeIIAlphaSpec X M α → (∀ r, |β r| ≤ 1) →
          ∑ z ∈ zBox X M, |β z.norm.natAbs * (dispModelEAlpha X z₀ H M G₀ α z - dispModelCoarse X z₀ J M G₀ α z)| ≤
            ((1 : ℝ) / 16) * ((X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 6) := by
  intro δ hδ hδ_le
  obtain ⟨X_br, hXbr100, hXbr⟩ := subRoughs_density_approx
  obtain ⟨X_l1, hXl1⟩ := Filter.eventually_atTop.1 (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (a := (120 : ℝ)) (s := (1 : ℝ) / 8) (by norm_num))
  obtain ⟨X_l2, hXl2⟩ := Filter.eventually_atTop.1 (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (a := (60 : ℝ)) (s := δ / 200) (by positivity))
  let X₀ := max (max X_br (Nat.ceil (Real.exp cModelBig))) (max (Nat.ceil X_l1) (Nat.ceil X_l2))
  refine ⟨X₀, hXbr100.trans ((le_max_left _ _).trans (le_max_left _ _)), fun X hX => ?_⟩
  dsimp only
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((X : ℝ) ^ (δ / 100))
  set G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 28)
  set J := Nat.floor ((Real.log (X : ℝ)) ^ 118)
  have hXbr_le : X_br ≤ X := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hX
  have hX100 : 100000 ≤ X := hXbr100.trans hXbr_le
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog_big : cModelBig ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp cModelBig ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) (le_max_left _ _)).trans hX)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hlog_ge : (1000 : ℝ) ≤ Real.log (X : ℝ) := cModelBig_ge_1000.trans hlog_big
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hXl1' : (Real.log (X : ℝ)) ^ (120 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 8) :=
    hXl1 (X : ℝ) ((Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_left _ _) (le_max_right _ _)).trans hX))
  have hXl2' : (Real.log (X : ℝ)) ^ (60 : ℝ) ≤ (X : ℝ) ^ (δ / 200) :=
    hXl2 (X : ℝ) ((Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _)).trans hX))
  have hH_ge : (Real.log (X : ℝ)) ^ 50 ≤ (H : ℝ) := by
    have hX_d : (Real.log (X : ℝ)) ^ (60 : ℝ) ≤ (X : ℝ) ^ (δ / 100) :=
      hXl2'.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith))
    have h50 : (Real.log (X : ℝ)) ^ 50 + 1 ≤ (Real.log (X : ℝ)) ^ (60 : ℝ) := by
      have h10 : (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ 10 := by
        have : (2 : ℝ) ≤ Real.log (X : ℝ) := by linarith
        exact this.trans (le_self_pow₀ (by linarith) (by norm_num))
      have hpow : (Real.log (X : ℝ)) ^ (60 : ℝ) = (Real.log (X : ℝ)) ^ 50 * (Real.log (X : ℝ)) ^ 10 := by
        rw [show (60 : ℝ) = ((50 + 10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_add]
      have hge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 50 := one_le_pow₀ (by linarith)
      rw [hpow]; nlinarith
    have hfl := Nat.sub_one_lt_floor ((X : ℝ) ^ (δ / 100))
    linarith
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ (H : ℝ) := le_trans (one_le_pow₀ (by linarith)) hH_ge
    exact_mod_cast this
  have hH_le50 : (H : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 50) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith))
  have hJ_ge : (Real.log (X : ℝ)) ^ 50 ≤ (J : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((Real.log (X : ℝ)) ^ 118)
    have hge : (Real.log (X : ℝ)) ^ 50 + 1 ≤ (Real.log (X : ℝ)) ^ 118 := by
      have h1 : (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ 68 := by
        have : (2 : ℝ) ≤ Real.log (X : ℝ) := by linarith
        exact this.trans (le_self_pow₀ (by linarith) (by norm_num))
      have hpow : (Real.log (X : ℝ)) ^ 118 = (Real.log (X : ℝ)) ^ 50 * (Real.log (X : ℝ)) ^ 68 := by rw [← pow_add]
      have hge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 50 := one_le_pow₀ (by linarith only [hlog_ge])
      rw [hpow]; nlinarith only [h1, hge1]
    linarith
  have hJ1 : 1 ≤ J := by
    have : (1 : ℝ) ≤ (J : ℝ) := le_trans (one_le_pow₀ (by linarith)) hJ_ge
    exact_mod_cast this
  have hP1_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ (boxP1 X : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 4))
    have hX14 : (100 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have : (Real.log (X : ℝ)) ^ (120 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
        hXl1'.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num))
      have : (100 : ℝ) ≤ (Real.log (X : ℝ)) ^ (120 : ℝ) := by
        rw [show (120 : ℝ) = ((120 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by linarith : (100 : ℝ) ≤ Real.log (X : ℝ)).trans (le_self_pow₀ (by linarith) (by norm_num))
      linarith
    have hdiv := Nat.div_add_mod (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) 4
    have hlt := Nat.mod_lt (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) (by norm_num : 0 < 4)
    have hcast : (4 : ℝ) * (boxP1 X : ℝ) + ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 4 : ℕ) : ℝ) =
        (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by exact_mod_cast hdiv
    have hmod_le : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 4 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hlt.le
    linarith
  have hP1_16 : 16 ≤ boxP1 X := by
    have h1 : (16 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / 8 := by
      have h128 : (128 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 : (128 : ℝ) ≤ (Real.log (X : ℝ)) ^ (120 : ℝ) := by
          rw [show (120 : ℝ) = ((120 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact (by linarith : (128 : ℝ) ≤ Real.log (X : ℝ)).trans (le_self_pow₀ (by linarith) (by norm_num))
        have h2 : (X : ℝ) ^ ((1 : ℝ) / 8) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
        linarith
      linarith
    have : (16 : ℝ) ≤ (boxP1 X : ℝ) := h1.trans hP1_ge
    exact_mod_cast this
  have hP1pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
  have hH_leP1 : (H : ℝ) ≤ (boxP1 X : ℝ) := by
    refine hH_le50.trans (le_trans ?_ hP1_ge)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    have h8 : (8 : ℝ) ≤ (X : ℝ) ^ ((23 : ℝ) / 100) := by
      have h1 : (8 : ℝ) ≤ (Real.log (X : ℝ)) ^ (120 : ℝ) := by
        rw [show (120 : ℝ) = ((120 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by linarith : (8 : ℝ) ≤ Real.log (X : ℝ)).trans (le_self_pow₀ (by linarith) (by norm_num))
      have h2 : (X : ℝ) ^ ((1 : ℝ) / 8) ≤ (X : ℝ) ^ ((23 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
      linarith
    calc (X : ℝ) ^ ((1 : ℝ) / 50) * 8 ≤ (X : ℝ) ^ ((1 : ℝ) / 50) * (X : ℝ) ^ ((23 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = (X : ℝ) ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_add hX_pos]; norm_num
  have hJ_leP1 : (J : ℝ) ≤ (boxP1 X : ℝ) := by
    refine (Nat.floor_le (by positivity)).trans (le_trans ?_ hP1_ge)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    have h8J : (Real.log (X : ℝ)) ^ 118 * 8 ≤ (Real.log (X : ℝ)) ^ (120 : ℝ) := by
      have h2 : (8 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith
      rw [show (120 : ℝ) = ((118 + 2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_add]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h18_14 : (X : ℝ) ^ ((1 : ℝ) / 8) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
    linarith
  have hbrun := hXbr X hXbr_le H hH1 hH_le50
  intro M α β hM_lo hM_hi hα hβ
  have hα_le1 := typeIIAlphaSpec_abs_le_one hα
  set z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))
  have hz₁_ge3 : 3 ≤ z₁ := by
    have : (3 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) := by
      have h1 : (3 : ℝ) ≤ (Real.log (X : ℝ)) ^ (60 : ℝ) := by
        rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact (by linarith : (3 : ℝ) ≤ Real.log (X : ℝ)).trans (le_self_pow₀ (by linarith) (by norm_num))
      have h2 : (X : ℝ) ^ (δ / 200) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith)
      linarith
    exact Nat.le_floor this
  have hz₁_le_M : z₁ ≤ M := by
    refine le_trans ?_ hM_lo
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith))
  have hX_lt_z1 : X < z₁ ^ 201 := by
    have h1 : (X : ℝ) ^ ((1 : ℝ) / 200) - 1 < (z₁ : ℝ) := Nat.sub_one_lt_floor _
    have hbig : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) := by
      have ha : (1000 : ℝ) ≤ (Real.log (X : ℝ)) ^ (60 : ℝ) := by
        rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact hlog_ge.trans (le_self_pow₀ (by linarith) (by norm_num))
      have hb : (X : ℝ) ^ (δ / 200) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith)
      linarith
    have hhalf : (X : ℝ) ^ ((1 : ℝ) / 200) / 2 < (z₁ : ℝ) := by linarith
    have hpow : ((X : ℝ) ^ ((1 : ℝ) / 200) / 2) ^ (201 : ℝ) < (z₁ : ℝ) ^ (201 : ℝ) :=
      Real.rpow_lt_rpow (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _) (by norm_num)) hhalf (by norm_num)
    have hX_ltR : (X : ℝ) < ((X : ℝ) ^ ((1 : ℝ) / 200) / 2) ^ (201 : ℝ) := by
      rw [Real.div_rpow (Real.rpow_nonneg (Nat.cast_nonneg X) _) (by norm_num), ← Real.rpow_mul hX_pos.le]
      have hexp : (1 : ℝ) / 200 * (201 : ℝ) = 1 + (1 : ℝ) / 200 := by norm_num
      rw [hexp, Real.rpow_add hX_pos, Real.rpow_one, lt_div_iff₀ (by positivity)]
      have h2_201 : (2 : ℝ) ^ (201 : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 200) := by
        have h1 : (2 : ℝ) ^ (201 : ℝ) < (Real.log (X : ℝ)) ^ (60 : ℝ) := by
          have hb : cModelBig ≤ (Real.log (X : ℝ)) ^ (60 : ℝ) := by
            rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact hlog_big.trans (le_self_pow₀ (by linarith only [hlog_ge]) (by norm_num))
          exact lt_of_lt_of_le two_rpow_201_lt_cModelBig hb
        have h2 : (X : ℝ) ^ (δ / 200) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by linarith only [hδ, hδ_le])
        exact lt_of_lt_of_le h1 (hXl2'.trans h2)
      exact mul_lt_mul_of_pos_left h2_201 hX_pos
    have hltR : (X : ℝ) < ((z₁ ^ 201 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      have h201 : ((201 : ℕ) : ℝ) = (201 : ℝ) := by norm_num
      rw [h201]; exact hX_ltR.trans hpow
    exact Nat.cast_lt.1 hltR
  have hmult := typeIIAlphaSpec_card_gauss_le hα hz₁_le_M hz₁_ge3 hX_lt_z1
  have hstep1 := dispModelEAlpha_step1_le (z₀ := z₀) (G₀ := G₀) hX100 hH1 hJ1 hP1_16 hH_leP1 hJ_leP1 hbrun (le_trans (by omega : 1 ≤ z₁) hz₁_le_M) hα_le1 hβ hmult
  exact hstep1.trans (dispModelEAlpha_uBox_le hX100 hlog_big hlog_ge hXl1' hH_ge hJ_ge (Nat.floor_le (by positivity)) hP1_16)

end CoarseApproxAndProfile

end

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4


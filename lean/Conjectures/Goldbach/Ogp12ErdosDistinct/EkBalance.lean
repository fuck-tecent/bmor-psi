import Conjectures.Goldbach.Ogp12ErdosDistinct.EkMertens

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_aux
open ArithmeticFunction ZMod
open scoped Moebius
def chiFour : ArithmeticFunction ℤ :=
  ⟨fun n => χ₄ (n : ZMod 4), by decide⟩

theorem norm_chiFour_le_one (n : ℕ) : ‖(chiFour n : ℝ)‖ ≤ 1 := by
  rcases isQuadratic_χ₄ (n : ZMod 4) with h | h | h <;>
    change chiFour n = _ at h <;> simp [h]

theorem succ_le_geometric_factor (a : ℕ) {r : ℝ} (hr : 1 < r) :
    (a : ℝ) + 1 ≤ (r / (r - 1)) * r ^ a := by
  have hsum : (a : ℝ) + 1 ≤ ∑ j ∈ Finset.range (a + 1), r ^ j := by
    simpa using Finset.sum_le_sum (s := Finset.range (a + 1)) (f := fun _ => (1 : ℝ))
      (g := fun j => r ^ j) (fun j _ => one_le_pow₀ hr.le)
  calc
    _ ≤ ∑ j ∈ Finset.range (a + 1), r ^ j := hsum
    _ ≤ r ^ (a + 1) / (r - 1) := by
      apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
      rw [geom_sum_mul]
      linarith
    _ = _ := by rw [pow_succ', div_mul_eq_mul_div]

theorem succ_le_two_pow_real (a : ℕ) : (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [pow_succ, Nat.cast_succ]
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    linarith

theorem divisor_count_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let R : ℝ := (2 : ℝ) ^ ε
  let K : ℝ := R / (R - 1)
  have hR : 1 < R := Real.one_lt_rpow (by norm_num) hε
  have hK : 1 ≤ K := by
    change 1 ≤ R / (R - 1)
    exact (le_div_iff₀ (sub_pos.mpr hR)).mpr (by linarith)
  have hevent : ∀ᶠ p : ℕ in Filter.atTop, (2 : ℝ) ≤ (p : ℝ) ^ ε :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop hε).eventually_ge_atTop 2)
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp hevent
  let correction (p : ℕ) : ℝ := if p < P then K else 1
  refine ⟨K ^ P, pow_pos (zero_lt_one.trans_le hK) _, fun n hn => ?_⟩
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p : ℕ) : ℝ) + 1 ≤ correction p * ((p : ℝ) ^ ε) ^ n.factorization p := by
    let a := n.factorization p
    change (a : ℝ) + 1 ≤ correction p * ((p : ℝ) ^ ε) ^ a
    by_cases hsmall : p < P
    · simp only [correction, ite_eq_left hsmall]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hbase : R ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
      exact (succ_le_geometric_factor a hR).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (zero_le_one.trans hK))
    · simp only [correction, ite_eq_right hsmall, one_mul]
      exact (succ_le_two_pow_real a).trans
        (pow_le_pow_left₀ (by norm_num) (hP p (le_of_not_gt hsmall)) _)
  have hpr : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) = (n : ℝ) ^ ε := by
    have heq (p : ℕ) :
        ((p : ℝ) ^ ε) ^ n.factorization p = ((p : ℝ) ^ n.factorization p) ^ ε := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm,
        Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    simp_rw [heq]
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hcorrection : (∏ p ∈ n.primeFactors, correction p) ≤ K ^ P := by
    have hcard : (n.primeFactors.filter (fun p => p < P)).card ≤ P := by
      simpa using Finset.card_le_card (t := Finset.range P)
        (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
    simp only [correction, ← Finset.prod_filter, Finset.prod_const]
    exact pow_le_pow_right₀ hK hcard
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  push_cast
  calc
    _ ≤ ∏ p ∈ n.primeFactors, correction p * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) hfactor
    _ = (∏ p ∈ n.primeFactors, correction p) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hpr]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcorrection (by positivity)

theorem floor_division_error (X d : ℕ) (hd : 0 < d) :
    |((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hmod : ((X % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt X hd
  have hdiv : (d : ℝ) * ((X / d : ℕ) : ℝ) + ((X % d : ℕ) : ℝ) = X := by
    exact_mod_cast Nat.div_add_mod X d
  have hlo : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hhi : (X : ℝ) / (d : ℝ) < ((X / d : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hdR).mpr
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
  linarith

theorem sum_divided_multiples {R : Type*} [AddCommMonoid R] (f : ℕ → R) (X a : ℕ) (ha : 0 < a) :
    (∑ n ∈ (Finset.Ioc 0 X).filter (fun n => a ∣ n), f (n / a)) =
      ∑ b ∈ Finset.Ioc 0 (X / a), f b := by
  refine Finset.sum_bij (fun n _ => n / a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨hn, hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0, hnX⟩ := Finset.mem_Ioc.mp hn
    have hn_div : a * (n / a) = n := Nat.mul_div_cancel' hd
    have hpos : 0 < n / a := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, mul_zero] at hn_div
      exact hn0.ne' hn_div.symm)
    exact Finset.mem_Ioc.mpr ⟨hpos, Nat.div_le_div_right hnX⟩
  · intro m hm n hn heq
    have haM := Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
    have haN := Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
    rw [heq, haN] at haM
    exact haM.symm
  · intro b hb
    have hb' := Finset.mem_Ioc.mp hb
    have hX : a * b ≤ X := calc
      _ ≤ a * (X / a) := Nat.mul_le_mul_left a hb'.2
      _ ≤ X := by simpa only [mul_comm] using Nat.div_mul_le_self X a
    exact ⟨a * b, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos ha hb'.1, hX⟩,
          dvd_mul_right a b⟩, Nat.mul_div_cancel_left _ ha⟩

theorem summatory_divisor_convolution {R : Type*} [Semiring R]
    (f g : ℕ → R) (X : ℕ) :
    (∑ n ∈ Finset.Ioc 0 X, ∑ d ∈ n.divisors, f d * g (n / d)) =
      ∑ a ∈ Finset.Ioc 0 X, f a * ∑ b ∈ Finset.Ioc 0 (X / a), g b := by
  let block := Finset.Ioc 0 X
  have hrow (n : ℕ) (hn : n ∈ block) :
      (∑ a ∈ n.divisors, f a * g (n / a)) =
        ∑ a ∈ block, if a ∣ n then f a * g (n / a) else 0 := by
    have hn' := Finset.mem_Ioc.mp hn
    have hset : n.divisors = block.filter (fun a => a ∣ n) := by
      ext a
      constructor
      · intro ha
        obtain ⟨hdiv, hn0⟩ := Nat.mem_divisors.mp ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn0 hdiv),
            (Nat.le_of_dvd hn'.1 hdiv).trans hn'.2⟩, hdiv⟩
      · exact fun ha => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha).2, hn'.1.ne'⟩
    rw [hset, Finset.sum_filter]
  calc
    _ = ∑ n ∈ block, ∑ a ∈ block, if a ∣ n then f a * g (n / a) else 0 :=
      Finset.sum_congr rfl hrow
    _ = ∑ a ∈ block, ∑ n ∈ block, if a ∣ n then f a * g (n / a) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.sum_filter, ← Finset.mul_sum,
        sum_divided_multiples g X a (Finset.mem_Ioc.mp ha).1]

theorem sum_chiFour_initial (N : ℕ) :
    (∑ a ∈ Finset.Ioc 0 N, chiFour a) = if N % 4 = 1 ∨ N % 4 = 2 then 1 else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le N), ih]
    change (if N % 4 = 1 ∨ N % 4 = 2 then (1 : ℤ) else 0) + χ₄ ((N + 1 : ℕ) : ZMod 4) =
      if (N + 1) % 4 = 1 ∨ (N + 1) % 4 = 2 then 1 else 0
    rw [χ₄_nat_eq_if_mod_four,
      show (N + 1) % 2 = (N % 4 + 1) % 2 by omega,
      show (N + 1) % 4 = (N % 4 + 1) % 4 by omega]
    have hr := Nat.mod_lt N (by decide : 0 < 4)
    generalize N % 4 = r at hr ⊢
    interval_cases r <;> decide

theorem abs_sum_chiFour_Ioc_le (A B : ℕ) :
    |∑ a ∈ Finset.Ioc A B, chiFour a| ≤ 1 := by
  by_cases h : A ≤ B
  · have hsplit := Finset.sum_Ioc_consecutive chiFour (Nat.zero_le A) h
    have heq : (∑ a ∈ Finset.Ioc A B, chiFour a) =
        (∑ a ∈ Finset.Ioc 0 B, chiFour a) - ∑ a ∈ Finset.Ioc 0 A, chiFour a := by linarith
    rw [heq, sum_chiFour_initial, sum_chiFour_initial]
    split_ifs <;> decide
  · have hset : Finset.Ioc A B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have := Finset.mem_Ioc.mp ha
      omega
    simp [hset]

noncomputable def chiFourModelTerm (k : ℕ) : ℝ :=
  1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3)

noncomputable def chiFourModelConstant : ℝ :=
  ∑' k : ℕ, chiFourModelTerm k

theorem chiFourModelTerm_nonneg (k : ℕ) : 0 ≤ chiFourModelTerm k := by
  unfold chiFourModelTerm
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))

theorem chiFourModelTerm_summable : Summable chiFourModelTerm := by
  have hinj : Function.Injective (fun k : ℕ => k + 1) := fun _ _ h => Nat.add_right_cancel h
  have hsum := ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).comp_injective hinj).mul_left (2 : ℝ)
  refine hsum.of_nonneg_of_le chiFourModelTerm_nonneg (fun k => ?_)
  change chiFourModelTerm k ≤ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)
  have h1 : (0 : ℝ) < 4 * (k : ℝ) + 1 := by positivity
  have h3 : (0 : ℝ) < 4 * (k : ℝ) + 3 := by positivity
  have hexact : chiFourModelTerm k = 2 / ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3)) := by
    unfold chiFourModelTerm
    field_simp [h1.ne', h3.ne']
    ring
  rw [hexact, mul_one_div]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  push_cast
  rw [pow_two]
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  exact mul_le_mul (by linarith) (by linarith) (by positivity) h1.le

theorem chiFourModelConstant_pos : 0 < chiFourModelConstant := by
  rw [chiFourModelConstant, chiFourModelTerm_summable.tsum_eq_zero_add]
  have hn : 0 ≤ ∑' k : ℕ, chiFourModelTerm (k + 1) := tsum_nonneg (fun k => chiFourModelTerm_nonneg _)
  have h0 : chiFourModelTerm 0 = (2 : ℝ) / 3 := by norm_num [chiFourModelTerm]
  linarith

theorem sum_chiFour_over_nat_four_mul (K : ℕ) :
    (∑ d ∈ Finset.Ioc 0 (4 * K), (chiFour d : ℝ) / (d : ℝ)) =
      ∑ k ∈ Finset.range K, chiFourModelTerm k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih,
      show 4 * (K + 1) = 4 * K + 1 + 1 + 1 + 1 by omega,
      Finset.sum_Ioc_succ_top (Nat.zero_le (4 * K + 1 + 1 + 1)),
      Finset.sum_Ioc_succ_top (Nat.zero_le (4 * K + 1 + 1)),
      Finset.sum_Ioc_succ_top (Nat.zero_le (4 * K + 1)),
      Finset.sum_Ioc_succ_top (Nat.zero_le (4 * K))]
    have h1 : chiFour (4 * K + 1) = 1 := χ₄_nat_one_mod_four (by omega)
    have h2 : chiFour (4 * K + 1 + 1) = 0 := by
      change χ₄ ((4 * K + 1 + 1 : ℕ) : ZMod 4) = 0
      rw [χ₄_nat_eq_if_mod_four (4 * K + 1 + 1), ite_eq_left (by omega)]
    have h3 : chiFour (4 * K + 1 + 1 + 1) = -1 := χ₄_nat_three_mod_four (by omega)
    have h4 : chiFour (4 * K + 1 + 1 + 1 + 1) = 0 := by
      change χ₄ ((4 * K + 1 + 1 + 1 + 1 : ℕ) : ZMod 4) = 0
      rw [χ₄_nat_eq_if_mod_four (4 * K + 1 + 1 + 1 + 1), ite_eq_left (by omega)]
    push_cast
    simp only [h1, h2, h3, h4, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_div, add_zero,
      chiFourModelTerm]
    ring_nf

theorem chiFour_model_tail_le (K : ℕ) :
    0 ≤ (∑' k : ℕ, chiFourModelTerm (k + K)) ∧
      (∑' k : ℕ, chiFourModelTerm (k + K)) ≤ 1 / (4 * (K : ℝ) + 1) := by
  refine ⟨tsum_nonneg (fun k => chiFourModelTerm_nonneg _), ?_⟩
  let g (k : ℕ) : ℝ := 1 / (4 * ((k + K : ℕ) : ℝ) + 1)
  have hinj : Function.Injective (fun k : ℕ => k + K) := fun _ _ h => Nat.add_right_cancel h
  have hsum := chiFourModelTerm_summable.comp_injective hinj
  apply le_of_tendsto hsum.hasSum.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro m
  have hbound (k : ℕ) : chiFourModelTerm (k + K) ≤ g k - g (k + 1) := by
    unfold chiFourModelTerm
    apply sub_le_sub_left
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  calc
    _ ≤ ∑ k ∈ Finset.range m, (g k - g (k + 1)) := Finset.sum_le_sum (fun k _ => hbound k)
    _ = g 0 - g m := Finset.sum_range_sub' g m
    _ ≤ _ := by simpa only [g, zero_add] using sub_le_self (g 0) (show 0 ≤ g m by positivity)

noncomputable def chiFourHarmonicTerm (n : ℕ) : ℝ :=
  (chiFour n : ℝ) / (n : ℝ)

noncomputable def chiFourHarmonicSum (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 N, chiFourHarmonicTerm n

theorem abs_chiFourHarmonicTerm_le (n : ℕ) : |chiFourHarmonicTerm n| ≤ 1 / (n : ℝ) := by
  unfold chiFourHarmonicTerm
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using norm_chiFour_le_one n)
    (Nat.cast_nonneg _)

theorem chiFourHarmonicSum_error (N : ℕ) :
    |chiFourHarmonicSum N - chiFourModelConstant| ≤ 16 / ((N : ℝ) + 1) := by
  let K := N / 4
  let D := 4 * K
  have hD : D ≤ N := by simpa only [D, K, mul_comm] using Nat.div_mul_le_self N 4
  have hN : N < D + 4 := by
    have hn := Nat.div_add_mod N 4
    have hr := Nat.mod_lt N (by decide : 0 < 4)
    change N < 4 * (N / 4) + 4
    omega
  have hsplit : chiFourHarmonicSum N =
      (∑ k ∈ Finset.range K, chiFourModelTerm k) + ∑ d ∈ Finset.Ioc D N, chiFourHarmonicTerm d := by
    unfold chiFourHarmonicSum
    rw [← Finset.sum_Ioc_consecutive chiFourHarmonicTerm (Nat.zero_le D) hD]
    change (∑ d ∈ Finset.Ioc 0 (4 * K), (chiFour d : ℝ) / (d : ℝ)) + _ = _
    rw [sum_chiFour_over_nat_four_mul]
  have hfront : |∑ d ∈ Finset.Ioc D N, chiFourHarmonicTerm d| ≤ 3 / ((D : ℝ) + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _d ∈ Finset.Ioc D N, 1 / ((D : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro d hd
        have hle : (D : ℝ) + 1 ≤ (d : ℝ) := by
          exact_mod_cast (show D + 1 ≤ d from (Finset.mem_Ioc.mp hd).1)
        exact (abs_chiFourHarmonicTerm_le d).trans
          (one_div_le_one_div_of_le (by positivity) hle)
      _ = ((N - D : ℕ) : ℝ) * (1 / ((D : ℝ) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
      _ ≤ _ := by
        have hcard : ((N - D : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show N - D ≤ 3 by omega)
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_right hcard
          (show 0 ≤ 1 / ((D : ℝ) + 1) by positivity)
  have happrox : chiFourModelConstant =
      (∑ k ∈ Finset.range K, chiFourModelTerm k) + ∑' k : ℕ, chiFourModelTerm (k + K) :=
    (chiFourModelTerm_summable.sum_add_tsum_nat_add K).symm
  rw [hsplit, happrox, add_sub_add_left_eq_sub]
  refine (abs_sub _ _).trans ?_
  have htail := chiFour_model_tail_le K
  rw [abs_of_nonneg htail.1]
  have htail' : (∑' k : ℕ, chiFourModelTerm (k + K)) ≤ 1 / ((D : ℝ) + 1) := by
    simpa only [D, Nat.cast_mul, Nat.cast_ofNat] using htail.2
  refine (add_le_add hfront htail').trans ?_
  rw [← add_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hb : (N : ℝ) ≤ (D : ℝ) + 3 := by exact_mod_cast (show N ≤ D + 3 by omega)
  have hd0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  linarith

theorem chiFour_map_mul (a b : ℕ) : chiFour (a * b) = chiFour a * chiFour b := by
  change χ₄ ((a * b : ℕ) : ZMod 4) = χ₄ (a : ZMod 4) * χ₄ (b : ZMod 4)
  rw [Nat.cast_mul, map_mul]

noncomputable def chiFourMangoldtTerm (n : ℕ) : ℝ :=
  (chiFour n : ℝ) * ArithmeticFunction.vonMangoldt n / (n : ℝ)

noncomputable def chiFourLogTerm (n : ℕ) : ℝ :=
  (chiFour n : ℝ) * Real.log (n : ℝ) / (n : ℝ)

theorem chiFourLogTerm_eq_weighted_divisors (n : ℕ) :
    chiFourLogTerm n =
      ∑ d ∈ n.divisors, chiFourMangoldtTerm d * chiFourHarmonicTerm (n / d) := by
  unfold chiFourLogTerm
  rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdiv := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
  have hχ : (chiFour d : ℝ) * (chiFour (n / d) : ℝ) = (chiFour n : ℝ) := by
    exact_mod_cast (by rw [← chiFour_map_mul, hdiv] : chiFour d * chiFour (n / d) = chiFour n)
  unfold chiFourMangoldtTerm chiFourHarmonicTerm
  rw [div_mul_div_comm, hmul]
  calc
    _ = ((chiFour d : ℝ) * (chiFour (n / d) : ℝ)) * ArithmeticFunction.vonMangoldt d / (n : ℝ) := by rw [hχ]
    _ = _ := by ring

theorem sum_chiFourLogTerm (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, chiFourLogTerm n) =
      ∑ d ∈ Finset.Ioc 0 N, chiFourMangoldtTerm d * chiFourHarmonicSum (N / d) := by
  simp_rw [chiFourLogTerm_eq_weighted_divisors]
  exact summatory_divisor_convolution chiFourMangoldtTerm chiFourHarmonicTerm N

theorem abs_sum_chiFour_range_real_le (N : ℕ) :
    |∑ a ∈ Finset.range N, (chiFour a : ℝ)| ≤ 1 := by
  cases N with
  | zero => simp
  | succ N =>
    have hset : Finset.range (N + 1) = insert 0 (Finset.Ioc 0 N) := by
      ext a
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [hset, Finset.sum_insert (by simp)]
    simp only [ArithmeticFunction.map_zero, Int.cast_zero, zero_add]
    have h : ((|∑ a ∈ Finset.Ioc 0 N, chiFour a| : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) :=
      Int.cast_le.mpr (abs_sum_chiFour_Ioc_le 0 N)
    simpa only [Int.cast_abs, Int.cast_sum, Int.cast_one] using h

theorem abs_sum_chiFourLogTerm_le (N : ℕ) :
    |∑ a ∈ Finset.Ioc 0 N, chiFourLogTerm a| ≤ 2 := by
  let w (a : ℕ) : ℝ := Real.log (a : ℝ) / (a : ℝ)
  let f (a : ℕ) : ℝ := (chiFour a : ℝ)
  let G (a : ℕ) : ℝ := ∑ j ∈ Finset.range a, f j
  have h₁ : chiFourLogTerm 1 = 0 := by norm_num [chiFourLogTerm]
  have h₂ : chiFourLogTerm 2 = 0 := by norm_num [chiFourLogTerm, show chiFour 2 = 0 by decide]
  have hset₁ : Finset.Ioc (0 : ℕ) 1 = {1} := by decide
  have hset₂ : Finset.Ioc (0 : ℕ) 2 = {1, 2} := by decide
  by_cases hN : 3 ≤ N
  · have hw0 (a : ℕ) : 0 ≤ w a :=
      div_nonneg (Real.log_natCast_nonneg a) (Nat.cast_nonneg _)
    have hwm (a : ℕ) (ha : 3 ≤ a) : w (a + 1) ≤ w a := by
      have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha
      have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      exact Real.log_div_self_antitoneOn (he3.trans haR)
        (he3.trans (haR.trans (by push_cast; linarith))) (by push_cast; linarith)
    have hwone : w 3 ≤ 1 := by
      change Real.log (3 : ℝ) / 3 ≤ 1
      refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr ?_
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hsmall : ∑ a ∈ Finset.Ioc 0 2, chiFourLogTerm a = 0 := by
      simp [hset₂, h₁, h₂]
    have hsplit := Finset.sum_Ioc_consecutive chiFourLogTerm (by decide : 0 ≤ (2 : ℕ))
      (show 2 ≤ N by omega)
    rw [hsmall, zero_add] at hsplit
    rw [← hsplit]
    have hrange : Finset.Ioc 2 N = Finset.Ico 3 (N + 1) := by
      ext a
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    rw [hrange]
    have hcolumn : (∑ a ∈ Finset.Ico 3 (N + 1), chiFourLogTerm a) =
      ∑ a ∈ Finset.Ico 3 (N + 1), w a • f a := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [chiFourLogTerm, w, f, smul_eq_mul]
      ring
    have hparts := Finset.sum_Ico_by_parts w f (show 3 < N + 1 by omega)
    simp only [smul_eq_mul, Nat.add_sub_cancel] at hparts
    change (∑ a ∈ Finset.Ico 3 (N + 1), w a * f a) =
      w N * G (N + 1) - w 3 * G 3 - ∑ a ∈ Finset.Ico 3 N, (w (a + 1) - w a) * G (a + 1) at hparts
    rw [hcolumn]
    simp only [smul_eq_mul]
    rw [hparts]
    have hp (a : ℕ) : |G a| ≤ 1 := abs_sum_chiFour_range_real_le a
    have hbound (a b : ℕ) : |w a * G b| ≤ w a := by
      rw [abs_mul, abs_of_nonneg (hw0 a)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp b) (hw0 a)
    have hvariation : |∑ a ∈ Finset.Ico 3 N, (w (a + 1) - w a) * G (a + 1)| ≤ w 3 - w N := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ a ∈ Finset.Ico 3 N, (w a - w (a + 1)) := by
          apply Finset.sum_le_sum
          intro a ha
          have hle := hwm a (Finset.mem_Ico.mp ha).1
          rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp (a + 1)) (sub_nonneg.mpr hle)
        _ = -(∑ a ∈ Finset.Ico 3 N, (w (a + 1) - w a)) := by
          simp only [← Finset.sum_neg_distrib, neg_sub]
        _ = _ := by rw [Finset.sum_Ico_sub w hN, neg_sub]
    have hsum := (abs_sub (w N * G (N + 1) - w 3 * G 3) _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add (hbound N (N + 1)) (hbound 3 3))) hvariation)
    exact hsum.trans (by linarith)
  · rcases (show N = 0 ∨ N = 1 ∨ N = 2 by omega) with rfl | rfl | rfl
    · simp
    · simp [hset₁, h₁]
    · simp [hset₂, h₁, h₂]

theorem abs_chiFourMangoldtTerm_le (d : ℕ) :
    |chiFourMangoldtTerm d| ≤ ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
  unfold chiFourMangoldtTerm
  rw [abs_div, abs_mul, abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := d)),
    abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hχ : |(chiFour d : ℝ)| ≤ 1 := by simpa only [Real.norm_eq_abs] using norm_chiFour_le_one d
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hχ
    (ArithmeticFunction.vonMangoldt_nonneg (n := d))

theorem abs_sum_chiFourMangoldtTerm_le (N : ℕ) :
    |∑ d ∈ Finset.Ioc 0 N, chiFourMangoldtTerm d| ≤
      (2 + 16 * (Real.log 4 + 4)) / chiFourModelConstant := by
  let C := chiFourModelConstant
  have hC : 0 < C := chiFourModelConstant_pos
  by_cases hN : N = 0
  · subst N
    simp only [Finset.Ioc_self, Finset.sum_empty, abs_zero]
    exact div_nonneg (by positivity) hC.le
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  let E := ∑ d ∈ Finset.Ioc 0 N, chiFourMangoldtTerm d * (chiFourHarmonicSum (N / d) - C)
  have hsplit : (∑ n ∈ Finset.Ioc 0 N, chiFourLogTerm n) =
      (∑ d ∈ Finset.Ioc 0 N, chiFourMangoldtTerm d) * C + E := by
    rw [sum_chiFourLogTerm]
    dsimp only [E]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    have heq (d : ℕ) : chiFourMangoldtTerm d * C +
        chiFourMangoldtTerm d * (chiFourHarmonicSum (N / d) - C) =
          chiFourMangoldtTerm d * chiFourHarmonicSum (N / d) := by ring
    simp only [heq]
  have hpoint (d : ℕ) (hd : d ∈ Finset.Ioc 0 N) :
      |chiFourMangoldtTerm d * (chiFourHarmonicSum (N / d) - C)| ≤
        (16 / (N : ℝ)) * ArithmeticFunction.vonMangoldt d := by
    have hd0 := (Finset.mem_Ioc.mp hd).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have hlo : (N : ℝ) / (d : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
      have h := (abs_le.mp (floor_division_error N d hd0)).1
      linarith
    have herr : |chiFourHarmonicSum (N / d) - C| ≤ 16 / ((N : ℝ) / (d : ℝ)) :=
      (chiFourHarmonicSum_error (N / d)).trans
        (div_le_div_of_nonneg_left (by norm_num) (div_pos hN0 hdR) hlo)
    rw [abs_mul]
    calc
      _ ≤ (ArithmeticFunction.vonMangoldt d / (d : ℝ)) * (16 / ((N : ℝ) / (d : ℝ))) :=
        mul_le_mul (abs_chiFourMangoldtTerm_le d) herr (abs_nonneg _) (by positivity)
      _ = _ := by field_simp [hN0.ne', hdR.ne']
  have hE : |E| ≤ 16 * (Real.log 4 + 4) := by
    dsimp only [E]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpoint).trans ?_)
    rw [← Finset.mul_sum]
    have hψ : (∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d) = Chebyshev.psi (N : ℝ) := by
      rw [Chebyshev.psi, Nat.floor_natCast]
    rw [hψ]
    calc
      _ ≤ 16 / (N : ℝ) * ((Real.log 4 + 4) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hN0.le) (by positivity)
      _ = _ := by field_simp [hN0.ne']
  have heq : (∑ d ∈ Finset.Ioc 0 N, chiFourMangoldtTerm d) * C =
      (∑ n ∈ Finset.Ioc 0 N, chiFourLogTerm n) - E := by linarith
  change _ ≤ (2 + 16 * (Real.log 4 + 4)) / C
  apply (le_div_iff₀ hC).mpr
  rw [← abs_of_nonneg hC.le, ← abs_mul, heq]
  exact (abs_sub _ _).trans (add_le_add (abs_sum_chiFourLogTerm_le N) hE)

open WeightedTorusJets.Mertens

theorem higher_prime_power_mass_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ d ∈ Finset.Ioc 0 N, if d.Prime then 0 else ArithmeticFunction.vonMangoldt d / (d : ℝ)) ≤ E₁ := by
  have he := E₁Λ.le_E₁p_add_E₁ (x := (N : ℝ)) (by exact_mod_cast hN)
  unfold E₁Λ E₁p at he
  rw [Nat.floor_natCast] at he
  have heq :
      (∑ d ∈ Finset.Ioc 0 N, if d.Prime then 0 else ArithmeticFunction.vonMangoldt d / (d : ℝ)) =
      (∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
      ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hp : d.Prime
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp]
  rw [heq]
  linarith

theorem abs_chiFour_twisted_prime_mass_error (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Ioc 0 N, if d.Prime then 0 else chiFourMangoldtTerm d| ≤ E₁ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d hd => ?_).trans
    (higher_prime_power_mass_le N hN))
  by_cases hp : d.Prime
  · simp [hp]
  · simpa only [ite_eq_right hp] using abs_chiFourMangoldtTerm_le d

theorem chiFour_mertens_prime_log_bound (N : ℕ) (hN : 1 ≤ N) :
    |∑ p ∈ N.primesLE, (chiFour p : ℝ) * Real.log (p : ℝ) / (p : ℝ)| ≤
      (2 + 16 * (Real.log 4 + 4)) / chiFourModelConstant + E₁ := by
  have heq :
      (∑ d ∈ Finset.Ioc 0 N, chiFourMangoldtTerm d) =
        (∑ p ∈ N.primesLE, (chiFour p : ℝ) * Real.log (p : ℝ) / (p : ℝ)) +
        ∑ d ∈ Finset.Ioc 0 N, if d.Prime then 0 else chiFourMangoldtTerm d := by
    rw [Nat.primesLE_eq_filter_Ioc_zero, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hp : d.Prime
    · simp [hp, chiFourMangoldtTerm, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [hp]
  rw [eq_sub_of_add_eq heq.symm]
  exact (abs_sub _ _).trans (add_le_add (abs_sum_chiFourMangoldtTerm_le N)
    (abs_chiFour_twisted_prime_mass_error N hN))

end Conjectures.Goldbach.Ogp12ErdosDistinct_aux

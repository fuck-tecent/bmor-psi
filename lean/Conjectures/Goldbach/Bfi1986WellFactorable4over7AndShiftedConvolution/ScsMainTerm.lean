import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.ScsMainTermAp

/-!
Part 2 (`τ₃ * d` shifted convolution at `x^(8/9 + ε)`, `1 ≤ h ≤ x^(2/3)`):
Main-term hyperbola assembly (`ScsMainTerm`).

Combines `ScsMainTermAp` (`scsMainAP_asymp`, `scsApErrWeight_le`, `sum_log_asymp`,
`sum_log_sq_asymp`) and `ScsMainTermCore` (`scsBhT3`, `scsC0/C1/C2/C3`) to prove
`scs_hyperbola_main_term_approx` uniformly for `2 ≤ x`, `1 ≤ h ≤ x^(2/3)`.
-/

noncomputable section

namespace Bfi47Scs

open Finset Filter BigOperators
open scoped Topology

/-! ### 4. Full Dirichlet-hyperbola main-term theorem `scs_hyperbola_main_term_approx` -/

/-- Uniform bound on `|scsBh2 h d|, |scsBh1 h d|, |scsBh0 h d|` in terms of `t3Norm (scsBhT3 h d)`. -/
theorem abs_scsBh_le_t3Norm (h d : ℕ) :
    |scsBh2 h d| ≤ 100 * t3Norm (scsBhT3 h d) ∧
    |scsBh1 h d| ≤ 100 * t3Norm (scsBhT3 h d) ∧
    |scsBh0 h d| ≤ 100 * t3Norm (scsBhT3 h d) := by
  have hg0 : 0 ≤ scsGamma0 ∧ scsGamma0 ≤ 1 := by
    refine ⟨tsum_nonneg fun n => (scsGamma0Term_bounds n).1, ?_⟩
    have htel : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by
        rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith))]
      have hp : ∀ K : ℕ, (∑ n ∈ Finset.range K, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) = 1 - 1 / ((K : ℝ) + 1) := fun K => by
        have := Finset.sum_range_sub' (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) K
        simp only [Nat.cast_zero, zero_add, div_one] at this
        rw [← this]; refine Finset.sum_congr rfl fun n _ => by push_cast; ring_nf
      simp_rw [hp]
      have hl : Tendsto (fun K : ℕ => (1 : ℝ) / ((K : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub hl
    calc scsGamma0 ≤ ∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) :=
          summable_scsGamma0Term.tsum_le_tsum (fun n => (scsGamma0Term_bounds n).2.trans_eq
            (by field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1).ne', (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne']; ring))
            htel.summable
      _ = 1 := htel.tsum_eq
  have hg1 : |scsGamma1| ≤ 16 := by
    have h1 := harmonic_log_sum_asymp (N := 1) le_rfl
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.log_one, zero_div,
      sq, mul_zero, zero_add, div_one, zero_sub, abs_neg] at h1
    linarith only [h1]
  have ha1 : |scsTau3A1| ≤ 3 := by unfold scsTau3A1; rw [abs_le]; constructor <;> linarith only [hg0.1, hg0.2]
  have ha0 : |scsTau3A0| ≤ 60 := by
    unfold scsTau3A0
    have h1 : scsGamma0 ^ 2 ≤ 1 := by nlinarith only [hg0.1, hg0.2]
    have h2 : |3 * scsGamma1| ≤ 48 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [hg1]
    rw [abs_le] at h2 ⊢; constructor <;> nlinarith only [hg0.1, hg0.2, h1, h2.1, h2.2]
  have hn1 := abs_fst_le_t3Norm (scsBhT3 h d)
  have hn2 := abs_snd_fst_le_t3Norm (scsBhT3 h d)
  have hn3 := abs_snd_snd_le_two_t3Norm (scsBhT3 h d)
  have hnn := t3Norm_nonneg (scsBhT3 h d)
  refine ⟨?_, ?_, ?_⟩
  · unfold scsBh2 scsTau3A2; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hn1, hnn]
  · unfold scsBh1 scsTau3A2
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 * (1 / 2))]
    nlinarith only [ha1, hn1, hn2, hnn, abs_nonneg (scsBhT3 h d).1]
  · unfold scsBh0 scsTau3A2
    have htri : ∀ a b c : ℝ, |a - b + c| ≤ |a| + |b| + |c| := fun a b c =>
      (abs_add_le (a - b) c).trans (by linarith only [abs_sub a b])
    refine (htri _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith only [ha1, ha0, hn1, hn2, hn3, hnn, abs_nonneg (scsBhT3 h d).1, abs_nonneg (scsBhT3 h d).2.1]

set_option maxHeartbeats 1600000 in
/-- **Main Hyperbola Main-Term Theorem**:
For all `ε > 0`, `∃ C_mt > 0` such that for all `2 ≤ x`, `1 ≤ h`, `(h : ℝ) ≤ x^(2/3)` (with `Q = ⌊√x⌋₊`):
`|(∑ q ∈ Icc 1 Q, (2 * scsMainAP x q h - scsMainAP (q * Q) q h)) - x * (c₃ h log³ x + c₂ h log² x + c₁ h log x + c₀ h)| ≤ C_mt * x^(8/9 + ε)`. -/
theorem scs_hyperbola_main_term_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ C_mt : ℝ, 0 < C_mt ∧ ∀ (x : ℝ) (h : ℕ), 2 ≤ x → 1 ≤ h → (h : ℝ) ≤ x ^ ((2 : ℝ) / 3) →
      let Q : ℕ := ⌊Real.sqrt x⌋₊
      |(∑ q ∈ Finset.Icc 1 Q, (2 * scsMainAP x q h - scsMainAP ((q * Q : ℕ) : ℝ) q h)) -
        x * (scsC3 h * (Real.log x) ^ 3 + scsC2 h * (Real.log x) ^ 2 + scsC1 h * Real.log x + scsC0 h)| ≤
        C_mt * x ^ ((8 : ℝ) / 9 + ε) := by
  set δ : ℝ := min (ε / 10) (1 / 100)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨C_ap, hCap_pos, hCap⟩ := scsMainAP_asymp
  obtain ⟨C_ew, hCew_pos, hCew⟩ := scsApErrWeight_le (δ := δ) hδ
  obtain ⟨C_B, hCB_pos, hCB⟩ := summable_and_tsum_t3Norm_scsBhT3 (δ := δ) hδ
  -- Also need divisor bound `d(h) ≤ C_div * h^δ`!
  -- Quick elementary bound: `d(h) = ∑_{g ∣ h} 1 ≤ C_ew' * h^δ` — or directly from `scsApErrWeight_le`?
  -- Wait: for `g ∣ h`, `∑_{g ∣ h} g^(-2/3) ≤ ∏_{p ∣ h} (1 + 1/(p^(2/3) - 1)) ≤ ∏_{p ∣ h} 3 ≤ C_d * h^δ`!
  have hsum_g23 : ∃ C_g : ℝ, 0 < C_g ∧ ∀ h : ℕ, 1 ≤ h →
      (∑ g ∈ h.divisors, (1 : ℝ) / (g : ℝ) ^ ((2 : ℝ) / 3)) ≤ C_g * (h : ℝ) ^ δ := by
    -- Elementary: `∑_{g ∣ h} g^(-2/3) ≤ ∏_{p ∣ h} (1 + ∑_{v=1}^{v_p(h)} 1/p^(2v/3)) ≤ ∏_{p ∣ h} (1 + 2/p^(2/3)) ≤ ∏_{p ∣ h} 3`!
    -- Even simpler: `∑_{g ∣ h} g^(-2/3) ≤ ∏_{p ∈ h.primeFactors} 4`, and `4^{ω(h)} ≤ C_g * h^δ` (`4 ≤ p^δ` for `p ≥ 4^(1/δ)`)!
    set P_g : ℕ := max 2 ⌈(4 : ℝ) ^ (1 / δ)⌉₊
    refine ⟨(4 : ℝ) ^ P_g, by positivity, fun h hh => ?_⟩
    have hprod_le : (∑ g ∈ h.divisors, (1 : ℝ) / (g : ℝ) ^ ((2 : ℝ) / 3)) ≤ ∏ p ∈ h.primeFactors, (4 : ℝ) := by
      suffices hgen : ∀ (n h : ℕ), h.primeFactors.card = n → 1 ≤ h →
          (∑ g ∈ h.divisors, (1 : ℝ) / (g : ℝ) ^ ((2 : ℝ) / 3)) ≤ ∏ p ∈ h.primeFactors, (4 : ℝ) from
        hgen h.primeFactors.card h rfl hh
      intro n
      induction n with
      | zero =>
        intro h hcard hh1
        have h1 : h = 1 := by
          by_contra hne; obtain ⟨p, hp, hph⟩ := Nat.exists_prime_and_dvd hne
          have := Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hph, by omega⟩⟩; omega
        subst h1; simp
      | succ n ih =>
        intro h hcard hh1
        obtain ⟨p, hpm⟩ := Finset.card_pos.mp (by omega : 0 < h.primeFactors.card)
        have hp := Nat.prime_of_mem_primeFactors hpm
        set e := h.factorization p
        have he1 : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization h ▸ hpm))
        set h' := ordCompl[p] h
        have hh_eq : p ^ e * h' = h := Nat.ordProj_mul_ordCompl_eq_self h p
        have hh'1 : 1 ≤ h' := Nat.pos_of_ne_zero (Nat.ordCompl_pos p (by omega)).ne'
        have hcop : (p ^ e).Coprime h' := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))).pow_left e
        have hpf : h.primeFactors = insert p h'.primeFactors := by
          rw [← hh_eq, Nat.primeFactors_mul (pow_pos hp.pos e).ne' (by omega),
            Nat.primeFactors_pow p (by omega), hp.primeFactors]; ext q; simp
        have hp_notin : p ∉ h'.primeFactors := fun h0 => Nat.not_dvd_ordCompl hp (by omega) (Nat.dvd_of_mem_primeFactors h0)
        have hcard' : h'.primeFactors.card = n := by rw [hpf, Finset.card_insert_of_notMem hp_notin] at hcard; omega
        rw [← hh_eq, divisors_mul_eq_image_product hcop,
          Finset.sum_image (fun x hx y hy h0 => divisors_mul_injOn hcop hx hy h0), Finset.sum_product]
        have hsplit : (∑ d₁ ∈ (p ^ e).divisors, ∑ d₂ ∈ h'.divisors, (1 : ℝ) / ((d₁ * d₂ : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) =
            (∑ d₁ ∈ (p ^ e).divisors, (1 : ℝ) / (d₁ : ℝ) ^ ((2 : ℝ) / 3)) *
            (∑ d₂ ∈ h'.divisors, (1 : ℝ) / (d₂ : ℝ) ^ ((2 : ℝ) / 3)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d₂ _ => ?_
          rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
        rw [hsplit, hh_eq, hpf, Finset.prod_insert hp_notin]
        have hp_sum : (∑ d₁ ∈ (p ^ e).divisors, (1 : ℝ) / (d₁ : ℝ) ^ ((2 : ℝ) / 3)) ≤ 4 := by
          rw [Nat.divisors_prime_pow hp, Finset.sum_map]
          simp only [Function.Embedding.coeFn_mk]
          -- Geometric series with ratio `r = p^(-2/3) ≤ 2^(-2/3) < 3/4`, so `∑ r^i ≤ 1 / (1 - 3/4) = 4`!
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
          have hr_le : (1 : ℝ) / (p : ℝ) ^ ((2 : ℝ) / 3) ≤ 3 / 4 := by
            have h2p : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ (p : ℝ) ^ ((2 : ℝ) / 3) :=
              Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) (by norm_num)
            have h43 : (4 / 3 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := by
              have hcube : ((4 / 3 : ℝ) ^ (3 : ℕ)) ≤ ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
                rw [← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]; norm_num
              have hle := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
              rw [← Real.rpow_natCast (4 / 3 : ℝ) 3, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (by positivity)] at hle
              norm_num at hle; exact hle
            rw [div_le_iff₀ (by positivity)]
            nlinarith only [h2p, h43]
          calc (∑ i ∈ Finset.range (e + 1), (1 : ℝ) / ((p ^ i : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
              = ∑ i ∈ Finset.range (e + 1), ((1 : ℝ) / (p : ℝ) ^ ((2 : ℝ) / 3)) ^ i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [div_pow, one_pow, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) i,
                  ← Real.rpow_mul (by exact_mod_cast hp.pos.le), ← Real.rpow_natCast _ i,
                  ← Real.rpow_mul (by exact_mod_cast hp.pos.le)]; congr 2; ring
            _ ≤ ∑ i ∈ Finset.range (e + 1), ((3 / 4 : ℝ)) ^ i :=
                Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) hr_le i
            _ = ((3 / 4 : ℝ) ^ (e + 1) - 1) / ((3 / 4 : ℝ) - 1) := geom_sum_eq (by norm_num) _
            _ ≤ 4 := by
                have h34 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (e + 1) := by positivity
                rw [show (3 / 4 : ℝ) - 1 = -(1 / 4) by norm_num, div_neg]
                linarith only [h34]
        exact mul_le_mul hp_sum (ih h' hcard' hh'1) (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
    refine hprod_le.trans ?_
    calc (∏ _p ∈ h.primeFactors, (4 : ℝ))
        ≤ ∏ p ∈ h.primeFactors, ((if p < P_g then (4 : ℝ) else 1) * ((p ^ h.factorization p : ℕ) : ℝ) ^ δ) := by
          refine real_prod_le_prod _ (fun _ _ => by norm_num) fun p hp => ?_
          have hp_pr := Nat.prime_of_mem_primeFactors hp
          have he1 : 1 ≤ h.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization h ▸ hp))
          by_cases hlt : p < P_g
          · rw [if_pos hlt]
            exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow (by exact_mod_cast pow_pos hp_pr.pos _) hδ.le)
          · rw [if_neg hlt, one_mul]
            have hp_ge : (4 : ℝ) ^ (1 / δ) ≤ (p : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans (by omega : P_g ≤ p))
            have h4eq : (4 : ℝ) = ((4 : ℝ) ^ (1 / δ)) ^ δ := by
              rw [← Real.rpow_mul (by norm_num)]; field_simp [hδ.ne']; norm_num
            rw [h4eq]
            exact Real.rpow_le_rpow (by positivity) (hp_ge.trans (by exact_mod_cast Nat.le_self_pow (by omega : h.factorization p ≠ 0) p)) hδ.le
      _ = (∏ p ∈ h.primeFactors, if p < P_g then (4 : ℝ) else 1) *
          (∏ p ∈ h.primeFactors, ((p ^ h.factorization p : ℕ) : ℝ) ^ δ) := Finset.prod_mul_distrib
      _ ≤ (4 : ℝ) ^ P_g * (h : ℝ) ^ δ := by
          have hl : (∏ p ∈ h.primeFactors, if p < P_g then (4 : ℝ) else 1) ≤ (4 : ℝ) ^ P_g := by
            rw [← Finset.prod_filter, Finset.prod_const]
            exact pow_le_pow_right₀ (by norm_num)
              ((Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2).trans_eq (Finset.card_range P_g))
          have hr : (∏ p ∈ h.primeFactors, ((p ^ h.factorization p : ℕ) : ℝ) ^ δ) = (h : ℝ) ^ δ := by
            rw [← real_finset_prod_rpow _ _ _ (fun _ _ => Nat.cast_nonneg _), ← Nat.cast_prod]
            have hprod_h : (∏ p ∈ h.primeFactors, p ^ h.factorization p) = h :=
              Nat.prod_factorization_pow_eq_self (by omega : h ≠ 0)
            rw [hprod_h]
          rw [hr]; exact mul_le_mul_of_nonneg_right hl (by positivity)
  obtain ⟨C_g, hCg_pos, hCg⟩ := hsum_g23
  -- Bound `(1 + log x)^3 ≤ C_log * x^δ` for all `x ≥ 2`!
  have hlog3_bd : ∃ C_log : ℝ, 0 < C_log ∧ ∀ x : ℝ, 2 ≤ x → (1 + Real.log x) ^ 3 ≤ C_log * x ^ δ := by
    have h1 : ∀ x : ℝ, 2 ≤ x → 1 + Real.log x ≤ (1 + 3 / δ) * x ^ (δ / 3) := fun x hx => by
      have hxpos : 0 < x := by linarith only [hx]
      have hlg : Real.log x * (δ / 3) ≤ x ^ (δ / 3) - 1 := by
        have := Real.log_le_sub_one_of_pos (show 0 < x ^ (δ / 3) by positivity)
        rw [Real.log_rpow hxpos] at this; linarith only [this]
      have hge1 : (1 : ℝ) ≤ x ^ (δ / 3) := Real.one_le_rpow (by linarith only [hx]) (by positivity)
      have hlg2 : Real.log x ≤ (3 / δ) * x ^ (δ / 3) := by
        have := mul_le_mul_of_nonneg_left hlg (show 0 ≤ 3 / δ by positivity)
        have heq : (3 / δ) * (Real.log x * (δ / 3)) = Real.log x := by field_simp [hδ.ne']
        rw [heq] at this; linarith only [this, show 0 ≤ 3 / δ by positivity]
      nlinarith only [hlg2, hge1]
    refine ⟨(1 + 3 / δ) ^ 3, by positivity, fun x hx => ?_⟩
    calc (1 + Real.log x) ^ 3 ≤ ((1 + 3 / δ) * x ^ (δ / 3)) ^ 3 :=
          pow_le_pow_left₀ (by linarith only [Real.log_nonneg (by linarith only [hx] : (1 : ℝ) ≤ x)]) (h1 x hx) 3
      _ = (1 + 3 / δ) ^ 3 * (x ^ (δ / 3)) ^ 3 := mul_pow _ _ 3
      _ = (1 + 3 / δ) ^ 3 * x ^ δ := by
          rw [← Real.rpow_natCast (x ^ (δ / 3)) 3, ← Real.rpow_mul (by linarith only [hx] : (0 : ℝ) ≤ x)]; congr 2; push_cast; ring
  obtain ⟨C_log, hClog_pos, hClog⟩ := hlog3_bd
  -- Helper: bound `1 + log d ≤ 12 * d^(1/12)` so `(1 + log d) / d^(1/2) ≤ 12 / d^(5/12)`!
  have hlogd_12 : ∀ d : ℕ, 1 ≤ d → (1 + Real.log (d : ℝ)) / (d : ℝ) ^ ((1 : ℝ) / 2) ≤ 12 / (d : ℝ) ^ ((5 : ℝ) / 12) := fun d hd => by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdpos : (0 : ℝ) < (d : ℝ) := by linarith only [hd1]
    have h1 : 1 + Real.log (d : ℝ) ≤ 12 * (d : ℝ) ^ ((1 : ℝ) / 12) := by
      have hlg := Real.log_le_sub_one_of_pos (show 0 < (d : ℝ) ^ ((1 : ℝ) / 12) by positivity)
      rw [Real.log_rpow hdpos] at hlg
      have hge1 : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 12) := Real.one_le_rpow hd1 (by norm_num)
      linarith only [hlg, hge1]
    have hsplit : (d : ℝ) ^ ((1 : ℝ) / 2) = (d : ℝ) ^ ((1 : ℝ) / 12) * (d : ℝ) ^ ((5 : ℝ) / 12) := by
      rw [← Real.rpow_add hdpos]; congr 1; norm_num
    rw [hsplit]
    calc (1 + Real.log (d : ℝ)) / ((d : ℝ) ^ ((1 : ℝ) / 12) * (d : ℝ) ^ ((5 : ℝ) / 12))
        ≤ (12 * (d : ℝ) ^ ((1 : ℝ) / 12)) / ((d : ℝ) ^ ((1 : ℝ) / 12) * (d : ℝ) ^ ((5 : ℝ) / 12)) := by gcongr
      _ = 12 / (d : ℝ) ^ ((5 : ℝ) / 12) := by
          field_simp [(show (d : ℝ) ^ ((1 : ℝ) / 12) ≠ 0 by positivity), (show (d : ℝ) ^ ((5 : ℝ) / 12) ≠ 0 by positivity)]
  -- Big explicit constant absorbing every `x^(3/4 + 3δ) ≤ x^(8/9 + ε)` term!
  set C_tot : ℝ := 100000000 * C_log * (C_ap * C_ew * C_g + C_B + 1)
  refine ⟨C_tot, by positivity, fun x h hx2 hh hhx => ?_⟩
  intro Q
  have hxpos : 0 < x := by linarith only [hx2]
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx2]
  have hLx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hQ1 : 1 ≤ Q := Nat.le_floor (by rw [Nat.cast_one, Real.one_le_sqrt]; exact hx1)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hQ_le : (Q : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hsqrt_lt : Real.sqrt x < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hQ_ge_half : (1 / 2 : ℝ) * Real.sqrt x ≤ (Q : ℝ) := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    linarith only [hsqrt_lt, this]
  have hQ2_diff : |((Q : ℝ) ^ 2) - x| ≤ 2 * Real.sqrt x := by
    have h1 : (Q : ℝ) ^ 2 ≤ x := by
      calc (Q : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ hQpos.le hQ_le 2
        _ = x := Real.sq_sqrt hxpos.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
    have hfact : x - (Q : ℝ) ^ 2 = (Real.sqrt x - (Q : ℝ)) * (Real.sqrt x + (Q : ℝ)) := by
      nlinarith only [Real.sq_sqrt hxpos.le]
    rw [hfact]
    nlinarith only [hQ_le, hsqrt_lt, hQpos]
  have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log x / 2 := by
    rw [← Real.log_sqrt hxpos.le]; exact Real.log_le_log hQpos hQ_le
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1)
  have hlogQ_diff : |2 * Real.log (Q : ℝ) - Real.log x| ≤ 4 / Real.sqrt x := by
    rw [show Real.log x = 2 * Real.log (Real.sqrt x) by rw [Real.log_sqrt hxpos.le]; ring,
      ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hQpos hQ_le)),
      ← Real.log_div (Real.sqrt_pos.mpr hxpos).ne' hQpos.ne']
    calc 2 * Real.log (Real.sqrt x / (Q : ℝ))
        ≤ 2 * (Real.sqrt x / (Q : ℝ) - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) (by norm_num)
      _ ≤ 2 * (1 / (Q : ℝ)) := by
          have := div_le_div_of_nonneg_right hsqrt_lt.le hQpos.le
          rw [add_div, div_self hQpos.ne'] at this; linarith only [this]
      _ ≤ 2 * (2 / Real.sqrt x) := by
          have : 1 / (Q : ℝ) ≤ 2 / Real.sqrt x := by
            rw [div_le_div_iff₀ hQpos (Real.sqrt_pos.mpr hxpos)]; linarith only [hQ_ge_half]
          linarith only [this]
      _ = 4 / Real.sqrt x := by ring
  have hh_rpow : (h : ℝ) ^ δ ≤ x ^ δ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (hhx.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))) hδ.le
  have hQ_rpow : (Q : ℝ) ^ δ ≤ x ^ δ :=
    Real.rpow_le_rpow hQpos.le (hQ_le.trans (by
      rw [Real.sqrt_eq_rpow]; exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))) hδ.le
  have hlog3_x : (1 + Real.log x) ^ 3 ≤ C_log * x ^ δ := hClog x hx2
  have hlog2_x : (1 + Real.log x) ^ 2 ≤ C_log * x ^ δ := by
    have h1 : (1 + Real.log x) ^ 2 ≤ (1 + Real.log x) ^ 3 := by nlinarith only [hLx_nn]
    exact h1.trans hlog3_x
  have hlog1_x : 1 + Real.log x ≤ C_log * x ^ δ := by
    have hsq1 : (1 : ℝ) ≤ (1 + Real.log x) ^ 2 := by nlinarith only [hLx_nn]
    have h1 : 1 + Real.log x ≤ (1 + Real.log x) ^ 3 := by nlinarith only [hsq1, hLx_nn]
    exact h1.trans hlog3_x
  -- Step 1: Replace `scsMainAP x q h` and `scsMainAP (q*Q) q h` by their polynomials (`E_ap1`, `E_ap2`)!
  let P_ap (Y : ℝ) (q : ℕ) : ℝ := Y * (scsApA2 q h * (Real.log Y) ^ 2 + scsApA1 q h * Real.log Y + scsApA0 q h)
  have hE_ap1 : |(∑ q ∈ Finset.Icc 1 Q, scsMainAP x q h) - (∑ q ∈ Finset.Icc 1 Q, P_ap x q)| ≤
      4 * C_ap * C_ew * C_g * C_log * x ^ ((2 : ℝ) / 3 + 3 * δ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ q ∈ Finset.Icc 1 Q,
        |scsMainAP x q h - P_ap x q| ≤
          C_ap * C_ew * x ^ ((2 : ℝ) / 3) * (1 + Real.log x) ^ 2 * (Q : ℝ) ^ δ *
            (((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ)) := fun q hq => by
      have hq1 := (Finset.mem_Icc.mp hq).1
      have hqQ := (Finset.mem_Icc.mp hq).2
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have h1 := hCap x q h hx1 hq1 hh
      have h2 := hCew q h hq1 hh
      have hqδ : (q : ℝ) ^ (δ - 1) ≤ (Q : ℝ) ^ δ / (q : ℝ) := by
        rw [Real.rpow_sub hqpos, Real.rpow_one]
        exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hqpos.le (by exact_mod_cast hqQ) hδ.le) hqpos.le
      calc |scsMainAP x q h - P_ap x q|
          ≤ C_ap * x ^ ((2 : ℝ) / 3) * (1 + Real.log x) ^ 2 * (C_ew * ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (q : ℝ) ^ (δ - 1)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ C_ap * x ^ ((2 : ℝ) / 3) * (1 + Real.log x) ^ 2 * (C_ew * ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * ((Q : ℝ) ^ δ / (q : ℝ))) := by
            gcongr
        _ = _ := by ring
    have hsum_q : (∑ q ∈ Finset.Icc 1 Q, (((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ))) ≤
        4 * C_g * (h : ℝ) ^ δ * (1 + Real.log x) := by
      -- Fiber `q ∈ Icc 1 Q` by `g = Nat.gcd h q ∈ h.divisors` (`q = g * r`, `r ≤ Q`)!
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 Q) (t := h.divisors)
        (g := fun q => Nat.gcd h q) (f := fun q => ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ))
        (fun q _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left h q, by omega⟩)
      rw [← hfib]
      have hper_g : ∀ g ∈ h.divisors,
          (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.gcd h q = g), ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ)) ≤
            ((1 : ℝ) / (g : ℝ) ^ ((2 : ℝ) / 3)) * (∑ r ∈ Finset.Icc 1 Q, (1 : ℝ) / (r : ℝ)) := fun g hg => by
        have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
        have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
        have hrew : (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.gcd h q = g), ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ)) =
            ((1 : ℝ) / (g : ℝ) ^ ((2 : ℝ) / 3)) *
              ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.gcd h q = g), (1 : ℝ) / ((q / g : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q hq => ?_
          have hqg : Nat.gcd h q = g := (Finset.mem_filter.mp hq).2
          have hgq : g ∣ q := hqg ▸ Nat.gcd_dvd_right h q
          have hq_eq : (q : ℝ) = (g : ℝ) * ((q / g : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hgq).symm
          have hgs' : (g : ℝ) ^ ((1 : ℝ) / 3) / (g : ℝ) = 1 / (g : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [div_eq_div_iff hgpos.ne' (by positivity), one_mul, ← Real.rpow_add hgpos,
              show (1 : ℝ) / 3 + (2 : ℝ) / 3 = 1 by norm_num, Real.rpow_one]
          rw [hqg, hq_eq, ← div_div, hgs']; ring
        rw [hrew]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hinj : Set.InjOn (fun q : ℕ => q / g) ↑((Finset.Icc 1 Q).filter (fun q => Nat.gcd h q = g)) := by
          intro q₁ hq₁ q₂ hq₂ heq
          dsimp only at heq
          have hd1 : g ∣ q₁ := (Finset.mem_filter.mp hq₁).2 ▸ Nat.gcd_dvd_right h q₁
          have hd2 : g ∣ q₂ := (Finset.mem_filter.mp hq₂).2 ▸ Nat.gcd_dvd_right h q₂
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
        have hsub : ((Finset.Icc 1 Q).filter (fun q => Nat.gcd h q = g)).image (fun q => q / g) ⊆ Finset.Icc 1 Q := by
          intro r hr; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
          have hgq : g ∣ q := (Finset.mem_filter.mp hq).2 ▸ Nat.gcd_dvd_right h q
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1 hgq) hg1,
            (Nat.div_le_self q g).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2⟩
        rw [← Finset.sum_image (f := fun r : ℕ => (1 : ℝ) / (r : ℝ)) (g := fun q : ℕ => q / g) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have hharm : (∑ r ∈ Finset.Icc 1 Q, (1 : ℝ) / (r : ℝ)) ≤ 4 * (1 + Real.log x) := by
        have h1 := harmonic_sum_asymp hQ1
        have hg0 : scsGamma0 ≤ 1 := by
          have htel : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
            rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by
              rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith))]
            have hp : ∀ K : ℕ, (∑ n ∈ Finset.range K, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) = 1 - 1 / ((K : ℝ) + 1) := fun K => by
              have := Finset.sum_range_sub' (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) K
              simp only [Nat.cast_zero, zero_add, div_one] at this
              rw [← this]; refine Finset.sum_congr rfl fun n _ => by push_cast; ring_nf
            simp_rw [hp]
            have hl : Tendsto (fun K : ℕ => (1 : ℝ) / ((K : ℝ) + 1)) atTop (𝓝 0) := by
              simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa only [sub_zero] using tendsto_const_nhds.sub hl
          calc scsGamma0 ≤ ∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) :=
                summable_scsGamma0Term.tsum_le_tsum (fun n => (scsGamma0Term_bounds n).2.trans_eq
                  (by field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1).ne', (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne']; ring))
                  htel.summable
            _ = 1 := htel.tsum_eq
        have hQ1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
        have h2Q : 2 / (Q : ℝ) ≤ 2 := (div_le_iff₀ hQpos).mpr (by linarith only [hQ1R])
        linarith only [(abs_le.mp h1).2, hlogQ_le, hg0, h2Q, hLx_nn]
      calc _ ≤ (∑ g ∈ h.divisors, (1 : ℝ) / (g : ℝ) ^ ((2 : ℝ) / 3)) * (∑ r ∈ Finset.Icc 1 Q, (1 : ℝ) / (r : ℝ)) := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum hper_g
        _ ≤ (C_g * (h : ℝ) ^ δ) * (4 * (1 + Real.log x)) := mul_le_mul (hCg h hh) hharm (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 4 * C_g * (h : ℝ) ^ δ * (1 + Real.log x) := by ring
    calc (∑ q ∈ Finset.Icc 1 Q, |scsMainAP x q h - P_ap x q|)
        ≤ C_ap * C_ew * x ^ ((2 : ℝ) / 3) * (1 + Real.log x) ^ 2 * (Q : ℝ) ^ δ *
            ∑ q ∈ Finset.Icc 1 Q, (((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ C_ap * C_ew * x ^ ((2 : ℝ) / 3) * (1 + Real.log x) ^ 2 * (Q : ℝ) ^ δ * (4 * C_g * (h : ℝ) ^ δ * (1 + Real.log x)) := by
          gcongr
      _ = 4 * C_ap * C_ew * C_g * (1 + Real.log x) ^ 3 * (x ^ ((2 : ℝ) / 3) * (Q : ℝ) ^ δ * (h : ℝ) ^ δ) := by ring
      _ ≤ 4 * C_ap * C_ew * C_g * (C_log * x ^ δ) * (x ^ ((2 : ℝ) / 3) * x ^ δ * x ^ δ) := by gcongr
      _ = 4 * C_ap * C_ew * C_g * C_log * x ^ ((2 : ℝ) / 3 + 3 * δ) := by
          have hexp : x ^ δ * (x ^ ((2 : ℝ) / 3) * x ^ δ * x ^ δ) = x ^ ((2 : ℝ) / 3 + 3 * δ) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
          rw [← hexp]; ring
  have hE_ap2 : |(∑ q ∈ Finset.Icc 1 Q, scsMainAP ((q * Q : ℕ) : ℝ) q h) - (∑ q ∈ Finset.Icc 1 Q, P_ap ((q * Q : ℕ) : ℝ) q)| ≤
      4 * C_ap * C_ew * C_g * C_log * x ^ ((2 : ℝ) / 3 + 3 * δ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ q ∈ Finset.Icc 1 Q,
        |scsMainAP ((q * Q : ℕ) : ℝ) q h - P_ap ((q * Q : ℕ) : ℝ) q| ≤
          C_ap * C_ew * (Q : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log x) ^ 2 * (Q : ℝ) ^ δ *
            (((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ) ^ ((1 : ℝ) / 3)) := fun q hq => by
      have hq1 := (Finset.mem_Icc.mp hq).1
      have hqQ := (Finset.mem_Icc.mp hq).2
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hqQ_le : ((q * Q : ℕ) : ℝ) ≤ x := by
        push_cast
        calc (q : ℝ) * (Q : ℝ) ≤ (Q : ℝ) * (Q : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hqQ) hQpos.le
          _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul hQ_le hQ_le hQpos.le (Real.sqrt_nonneg x)
          _ = x := Real.mul_self_sqrt hxpos.le
      have h1 := hCap ((q * Q : ℕ) : ℝ) q h (by exact_mod_cast Nat.mul_pos hq1 hQ1) hq1 hh
      have h2 := hCew q h hq1 hh
      have hlog_le : Real.log ((q * Q : ℕ) : ℝ) ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast Nat.mul_pos hq1 hQ1) hqQ_le
      have hpow_q : (q : ℝ) ^ ((2 : ℝ) / 3) * (q : ℝ) ^ (δ - 1) ≤ (Q : ℝ) ^ δ / (q : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hqpos, show (2 : ℝ) / 3 + (δ - 1) = δ - (1 : ℝ) / 3 by ring, Real.rpow_sub hqpos]
        exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hqpos.le (by exact_mod_cast hqQ) hδ.le) (by positivity)
      calc |scsMainAP ((q * Q : ℕ) : ℝ) q h - P_ap ((q * Q : ℕ) : ℝ) q|
          ≤ C_ap * ((q * Q : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log ((q * Q : ℕ) : ℝ)) ^ 2 *
              (C_ew * ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (q : ℝ) ^ (δ - 1)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ C_ap * ((q : ℝ) ^ ((2 : ℝ) / 3) * (Q : ℝ) ^ ((2 : ℝ) / 3)) * (1 + Real.log x) ^ 2 *
              (C_ew * ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (q : ℝ) ^ (δ - 1)) := by
            rw [← Real.mul_rpow hqpos.le hQpos.le, ← Nat.cast_mul]
            have hlog_nn : 0 ≤ Real.log ((q * Q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.mul_pos hq1 hQ1)
            have h1log_nn : 0 ≤ 1 + Real.log ((q * Q : ℕ) : ℝ) := by linarith only [hlog_nn]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1log_nn (by linarith only [hlog_le]) 2) (by positivity))
              (by positivity)
        _ = C_ap * C_ew * (Q : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log x) ^ 2 * ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) *
              ((q : ℝ) ^ ((2 : ℝ) / 3) * (q : ℝ) ^ (δ - 1)) := by ring
        _ ≤ C_ap * C_ew * (Q : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log x) ^ 2 * ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) *
              ((Q : ℝ) ^ δ / (q : ℝ) ^ ((1 : ℝ) / 3)) := by gcongr
        _ = _ := by ring
    -- Elementary: `∑_{r=1}^M r^(-1/3) ≤ 2 * M^(2/3)` (by `(2/3) * r^(-1/3) ≤ r^(2/3) - (r-1)^(2/3)` or simpler `∑_{r=1}^M 1/r^(1/3) ≤ (3/2) M^(2/3)`)!
    have hsum_r13 : ∀ M : ℕ, (∑ r ∈ Finset.Icc 1 M, (1 : ℝ) / (r : ℝ) ^ ((1 : ℝ) / 3)) ≤ 2 * (M : ℝ) ^ ((2 : ℝ) / 3) := fun M => by
      have hpt_r : ∀ r ∈ Finset.Icc 1 M, (1 : ℝ) / (r : ℝ) ^ ((1 : ℝ) / 3) ≤
          (3 / 2 : ℝ) * ((r : ℝ) ^ ((2 : ℝ) / 3) - ((r - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) := fun r hr => by
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
        have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        have hsub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1, Nat.cast_one]
        rw [hsub]
        -- Concavity of `t ↦ t^(2/3)`: `r^(2/3) - (r-1)^(2/3) = ∫_{r-1}^r (2/3) t^(-1/3) dt ≥ (2/3) * r^(-1/3)`!
        -- Purely algebraic proof via `a^3 - b^3 = (a - b)(a^2 + ab + b^2)` with `a = r^(1/3), b = (r-1)^(1/3)`!
        set a : ℝ := (r : ℝ) ^ ((1 : ℝ) / 3)
        set b : ℝ := ((r : ℝ) - 1) ^ ((1 : ℝ) / 3)
        have ha_pos : 0 < a := by dsimp only [a]; positivity
        have hb_nn : 0 ≤ b := Real.rpow_nonneg (by linarith only [hr1R]) _
        have hb_le : b ≤ a := Real.rpow_le_rpow (by linarith only [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1]) (by linarith) (by norm_num)
        have ha3 : a ^ 3 = (r : ℝ) := by dsimp only [a]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hrpos.le]; norm_num
        have hb3 : b ^ 3 = (r : ℝ) - 1 := by
          dsimp only [b]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by linarith only [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1])]; norm_num
        have ha2 : a ^ 2 = (r : ℝ) ^ ((2 : ℝ) / 3) := by
          dsimp only [a]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hrpos.le]; congr 1; norm_num
        have hb2 : b ^ 2 = ((r : ℝ) - 1) ^ ((2 : ℝ) / 3) := by
          dsimp only [b]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith only [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr1])]; congr 1; norm_num
        rw [← ha2, ← hb2, div_le_iff₀ ha_pos]
        -- Need `1 ≤ (3/2) * (a^2 - b^2) * a`, given `a^3 - b^3 = 1` and `0 ≤ b ≤ a`!
        -- `3 (a^2 - b^2) a - 2 (a^3 - b^3) = a^3 - 3 a b^2 + 2 b^3 = (a - b)^2 * (a + 2 b) ≥ 0`!!
        have hident : 3 * (a ^ 2 - b ^ 2) * a - 2 * (a ^ 3 - b ^ 3) = (a - b) ^ 2 * (a + 2 * b) := by ring
        have hnn : 0 ≤ (a - b) ^ 2 * (a + 2 * b) := mul_nonneg (sq_nonneg _) (by linarith only [ha_pos, hb_nn])
        linarith only [hident, hnn, ha3, hb3]
      refine (Finset.sum_le_sum hpt_r).trans ?_
      rw [← Finset.mul_sum]
      have htel : (∑ r ∈ Finset.Icc 1 M, ((r : ℝ) ^ ((2 : ℝ) / 3) - ((r - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) = (M : ℝ) ^ ((2 : ℝ) / 3) := by
        have hbi : (∑ r ∈ Finset.Icc 1 M, ((r : ℝ) ^ ((2 : ℝ) / 3) - ((r - 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3))) =
            ∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) - (k : ℝ) ^ ((2 : ℝ) / 3)) := by
          refine Finset.sum_bij (fun r _ => r - 1) (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
            (fun r₁ hr₁ r₂ hr₂ h => by have := (Finset.mem_Icc.mp hr₁).1; have := (Finset.mem_Icc.mp hr₂).1; omega)
            (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
            (fun r hr => by
              have hr1' := (Finset.mem_Icc.mp hr).1
              have heq1 : r - 1 + 1 = r := by omega
              rw [heq1])
        rw [hbi, Finset.sum_range_sub (fun k : ℕ => (k : ℝ) ^ ((2 : ℝ) / 3)) M]
        simp [Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0)]
      rw [htel]; linarith only [show (0 : ℝ) ≤ (M : ℝ) ^ ((2 : ℝ) / 3) by positivity]
    have hsum_q : (∑ q ∈ Finset.Icc 1 Q, (((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ) ^ ((1 : ℝ) / 3))) ≤
        2 * C_g * (h : ℝ) ^ δ * (Q : ℝ) ^ ((2 : ℝ) / 3) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 Q) (t := h.divisors)
        (g := fun q => Nat.gcd h q) (f := fun q => ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ) ^ ((1 : ℝ) / 3))
        (fun q _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left h q, by omega⟩)
      rw [← hfib]
      have hper_g : ∀ g ∈ h.divisors,
          (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.gcd h q = g), ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ) ^ ((1 : ℝ) / 3)) ≤
            2 * (Q : ℝ) ^ ((2 : ℝ) / 3) * ((1 : ℝ) / (g : ℝ) ^ ((2 : ℝ) / 3)) := fun g hg => by
        have hg1 : 1 ≤ g := Nat.pos_of_mem_divisors hg
        have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
        have hrew : (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.gcd h q = g), ((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ) ^ ((1 : ℝ) / 3)) =
            ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.gcd h q = g), (1 : ℝ) / ((q / g : ℕ) : ℝ) ^ ((1 : ℝ) / 3) :=
          Finset.sum_congr rfl fun q hq => by
            have hqg := (Finset.mem_filter.mp hq).2
            have hgq : g ∣ q := hqg ▸ Nat.gcd_dvd_right h q
            have hq_eq : (q : ℝ) = (g : ℝ) * ((q / g : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hgq).symm
            rw [hqg, hq_eq, Real.mul_rpow hgpos.le (Nat.cast_nonneg _)]
            field_simp [(show (g : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 by positivity),
              (show ((q / g : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 by exact_mod_cast Real.rpow_pos_of_pos (Nat.cast_pos.mpr
                (Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1 hgq) hg1)) _ |>.ne')]
        rw [hrew]
        have hinj : Set.InjOn (fun q : ℕ => q / g) ↑((Finset.Icc 1 Q).filter (fun q => Nat.gcd h q = g)) := by
          intro q₁ hq₁ q₂ hq₂ heq
          dsimp only at heq
          have hd1 : g ∣ q₁ := (Finset.mem_filter.mp hq₁).2 ▸ Nat.gcd_dvd_right h q₁
          have hd2 : g ∣ q₂ := (Finset.mem_filter.mp hq₂).2 ▸ Nat.gcd_dvd_right h q₂
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
        have hsub : ((Finset.Icc 1 Q).filter (fun q => Nat.gcd h q = g)).image (fun q => q / g) ⊆ Finset.Icc 1 (Q / g) := by
          intro r hr; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
          have hgq : g ∣ q := (Finset.mem_filter.mp hq).2 ▸ Nat.gcd_dvd_right h q
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1 hgq) hg1,
            Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2⟩
        rw [← Finset.sum_image (f := fun r : ℕ => (1 : ℝ) / (r : ℝ) ^ ((1 : ℝ) / 3)) (g := fun q : ℕ => q / g) hinj]
        calc _ ≤ ∑ r ∈ Finset.Icc 1 (Q / g), (1 : ℝ) / (r : ℝ) ^ ((1 : ℝ) / 3) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ 2 * ((Q / g : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := hsum_r13 (Q / g)
          _ ≤ 2 * ((Q : ℝ) / (g : ℝ)) ^ ((2 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) Nat.cast_div_le (by norm_num)) (by norm_num)
          _ = 2 * (Q : ℝ) ^ ((2 : ℝ) / 3) * ((1 : ℝ) / (g : ℝ) ^ ((2 : ℝ) / 3)) := by
              rw [Real.div_rpow hQpos.le hgpos.le]; ring
      calc _ ≤ 2 * (Q : ℝ) ^ ((2 : ℝ) / 3) * ∑ g ∈ h.divisors, (1 : ℝ) / (g : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hper_g
        _ ≤ 2 * (Q : ℝ) ^ ((2 : ℝ) / 3) * (C_g * (h : ℝ) ^ δ) := mul_le_mul_of_nonneg_left (hCg h hh) (by positivity)
        _ = 2 * C_g * (h : ℝ) ^ δ * (Q : ℝ) ^ ((2 : ℝ) / 3) := by ring
    have hQ43 : (Q : ℝ) ^ ((2 : ℝ) / 3) * (Q : ℝ) ^ ((2 : ℝ) / 3) ≤ x ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hQpos]
      calc (Q : ℝ) ^ ((2 : ℝ) / 3 + (2 : ℝ) / 3) ≤ (Real.sqrt x) ^ ((4 : ℝ) / 3) := by
            rw [show (2 : ℝ) / 3 + (2 : ℝ) / 3 = (4 : ℝ) / 3 by norm_num]
            exact Real.rpow_le_rpow hQpos.le hQ_le (by norm_num)
        _ = x ^ ((2 : ℝ) / 3) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; congr 1; norm_num
    calc (∑ q ∈ Finset.Icc 1 Q, |scsMainAP ((q * Q : ℕ) : ℝ) q h - P_ap ((q * Q : ℕ) : ℝ) q|)
        ≤ C_ap * C_ew * (Q : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log x) ^ 2 * (Q : ℝ) ^ δ *
            ∑ q ∈ Finset.Icc 1 Q, (((Nat.gcd h q : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (q : ℝ) ^ ((1 : ℝ) / 3)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      _ ≤ C_ap * C_ew * (Q : ℝ) ^ ((2 : ℝ) / 3) * (1 + Real.log x) ^ 2 * (Q : ℝ) ^ δ *
            (2 * C_g * (h : ℝ) ^ δ * (Q : ℝ) ^ ((2 : ℝ) / 3)) := by gcongr
      _ = 2 * C_ap * C_ew * C_g * (1 + Real.log x) ^ 2 * ((Q : ℝ) ^ ((2 : ℝ) / 3) * (Q : ℝ) ^ ((2 : ℝ) / 3)) *
            ((Q : ℝ) ^ δ * (h : ℝ) ^ δ) := by ring
      _ ≤ 2 * C_ap * C_ew * C_g * (C_log * x ^ δ) * x ^ ((2 : ℝ) / 3) * (x ^ δ * x ^ δ) := by gcongr
      _ = 2 * C_ap * C_ew * C_g * C_log * x ^ ((2 : ℝ) / 3 + 3 * δ) := by
          have hexp : x ^ δ * x ^ ((2 : ℝ) / 3) * (x ^ δ * x ^ δ) = x ^ ((2 : ℝ) / 3 + 3 * δ) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
          rw [← hexp]; ring
      _ ≤ 4 * C_ap * C_ew * C_g * C_log * x ^ ((2 : ℝ) / 3 + 3 * δ) := by
          have hnn : 0 ≤ C_ap * C_ew * C_g * C_log * x ^ ((2 : ℝ) / 3 + 3 * δ) := by positivity
          linarith only [hnn]
  -- Step 2: Evaluate `∑_{q ≤ Q} A_k(q, h)` and `∑_{q ≤ Q} (q * A_k(q, h)) * (log(q Q))^k` via `scsBh_k`!
  -- Generic helper for any `B : ℕ → ℝ` bounded by `|B d| ≤ 100 * t3Norm (scsBhT3 h d)`!
  have hsumB512 : Summable (fun d : ℕ => t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) ∧
      (∑' d : ℕ, t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) ≤ C_B * (h : ℝ) ^ δ := hCB h hh
  have hsum1_gen : ∀ (A B : ℕ → ℝ),
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) * A q = ∑ d ∈ q.divisors, B d) →
      (∀ d : ℕ, |B d| ≤ 100 * t3Norm (scsBhT3 h d)) →
      |(∑ q ∈ Finset.Icc 1 Q, A q) -
        ((Real.log (Q : ℝ) + scsGamma0) * (∑' d : ℕ, B d / (d : ℝ)) -
          (∑' d : ℕ, B d * Real.log (d : ℝ) / (d : ℝ)))| ≤
        6000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) / Real.sqrt (Q : ℝ) := by
    intro A B hAB hB_bd
    have hsumm_1 : Summable (fun d : ℕ => B d / (d : ℝ)) := by
      refine Summable.of_norm_bounded (hsumB512.1.mul_left 100) fun d => ?_
      rcases eq_or_ne d 0 with rfl | hd0
      · simp [scsBhT3, t3Zero, t3Norm_zero, hB_bd 0]
      · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
        have hdpos : (0 : ℝ) < (d : ℝ) := by linarith only [hd1]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hdpos]
        have hp : (d : ℝ) ^ ((5 : ℝ) / 12) ≤ (d : ℝ) := (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)).trans_eq (Real.rpow_one _)
        exact (div_le_div₀ (mul_nonneg (by norm_num) (t3Norm_nonneg _)) (hB_bd d) (by positivity) hp).trans_eq (by ring)
    have hsumm_log : Summable (fun d : ℕ => B d * Real.log (d : ℝ) / (d : ℝ)) := by
      refine Summable.of_norm_bounded (hsumB512.1.mul_left 1200) fun d => ?_
      rcases eq_or_ne d 0 with rfl | hd0
      · simp [scsBhT3, t3Zero, t3Norm_zero, hB_bd 0]
      · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
        have hdR1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have hdpos : (0 : ℝ) < (d : ℝ) := by linarith only [hdR1]
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Real.log_nonneg hdR1), abs_of_pos hdpos]
        have h1 : Real.log (d : ℝ) / (d : ℝ) ≤ 12 / (d : ℝ) ^ ((5 : ℝ) / 12) := by
          have h2 := hlogd_12 d hd1
          have h3 : (d : ℝ) ^ ((1 : ℝ) / 2) ≤ (d : ℝ) := (Real.rpow_le_rpow_of_exponent_le hdR1 (by norm_num)).trans_eq (Real.rpow_one _)
          exact (div_le_div₀ (by linarith only [Real.log_nonneg hdR1]) (by linarith) (by positivity) h3).trans h2
        calc |B d| * Real.log (d : ℝ) / (d : ℝ) = |B d| * (Real.log (d : ℝ) / (d : ℝ)) := by ring
          _ ≤ (100 * t3Norm (scsBhT3 h d)) * (12 / (d : ℝ) ^ ((5 : ℝ) / 12)) :=
              mul_le_mul (hB_bd d) h1 (by positivity) (mul_nonneg (by norm_num) (t3Norm_nonneg _))
          _ = 1200 * (t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) := by ring
    -- Swap `(q, d)` with `d ∣ q ≤ Q`: `∑_{q ≤ Q} A q = ∑_{d ≤ Q} (B d / d) * ∑_{m ≤ Q / d} (1 / m)`!
    have hswap : (∑ q ∈ Finset.Icc 1 Q, A q) =
        ∑ d ∈ Finset.Icc 1 Q, (B d / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (m : ℝ) := by
      have h1 : (∑ q ∈ Finset.Icc 1 Q, A q) = ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, B d / (q : ℝ) :=
        Finset.sum_congr rfl fun q hq => by
          have hq1 := (Finset.mem_Icc.mp hq).1
          have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
          rw [← Finset.sum_div, ← hAB q hq1, mul_div_cancel_left₀ _ hqpos.ne']
      rw [h1]
      -- Swap via `Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q` filtered by `d ∣ q`!
      have h2 : (∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, B d / (q : ℝ)) =
          ∑ p ∈ (Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q).filter (fun p => p.2 ∣ p.1), B p.2 / (p.1 : ℝ) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq1 := (Finset.mem_Icc.mp hq).1; have hqQ := (Finset.mem_Icc.mp hq).2
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hq1, (Nat.le_of_dvd hq1 hd).trans hqQ⟩, hd⟩,
          fun ⟨_, hd⟩ => ⟨hd, by omega⟩⟩
      rw [h2]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q).filter (fun p => p.2 ∣ p.1))
        (t := Finset.Icc 1 Q) (g := Prod.snd) (f := fun p : ℕ × ℕ => B p.2 / (p.1 : ℝ))
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
      rw [← hfib]; refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 := (Finset.mem_Icc.mp hd).1; have hdQ := (Finset.mem_Icc.mp hd).2
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun p _ => p.1 / d) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
        (fun m hm => ?_) (fun p hp => ?_)
      · obtain ⟨hp1, hpd⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpr, hdvd⟩ := Finset.mem_filter.mp hp1
        rw [hpd] at hdvd
        have hqI := Finset.mem_Icc.mp (Finset.mem_product.mp hpr).1
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hqI.1 hdvd) hd1, Nat.div_le_div_right hqI.2⟩
      · obtain ⟨hp1, hpd1⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hp2, hpd2⟩ := Finset.mem_filter.mp hp₂
        have hd1 : d ∣ p₁.1 := hpd1 ▸ (Finset.mem_filter.mp hp1).2
        have hd2 : d ∣ p₂.1 := hpd2 ▸ (Finset.mem_filter.mp hp2).2
        exact Prod.ext (by rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq])
          (hpd1.trans hpd2.symm)
      · obtain ⟨hm1, hmQ⟩ := Finset.mem_Icc.mp hm
        have hdm : d * m ≤ Q := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hmQ
        exact ⟨(d * m, d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hm1, hdm⟩, hd⟩, dvd_mul_right d m⟩, rfl⟩, Nat.mul_div_cancel_left m hd1⟩
      · obtain ⟨hp1, hpd⟩ := Finset.mem_filter.mp hp
        have hdvd : d ∣ p.1 := hpd ▸ (Finset.mem_filter.mp hp1).2
        have hpeq : (p.1 : ℝ) = (d : ℝ) * ((p.1 / d : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
        rw [hpd, hpeq]; ring
    -- Bound inner error `∑_{m ≤ Q/d} 1/m - (log Q - log d + γ₀)` ≤ `6 * d / Q` (and also `≤ 6 * √d / √Q`)!
    have herr_in : |∑ d ∈ Finset.Icc 1 Q, (B d / (d : ℝ)) *
        ((∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (m : ℝ)) - (Real.log (Q : ℝ) - Real.log (d : ℝ) + scsGamma0))| ≤
        600 * C_B * (h : ℝ) ^ δ / Real.sqrt (Q : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ d ∈ Finset.Icc 1 Q, |(B d / (d : ℝ)) * _|)
          ≤ ∑ d ∈ Finset.Icc 1 Q, (100 * t3Norm (scsBhT3 h d) / (d : ℝ)) * (6 * (d : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt (Q : ℝ)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 := (Finset.mem_Icc.mp hd).1; have hdQ := (Finset.mem_Icc.mp hd).2
            have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
            have hQd1 : 1 ≤ Q / d := Nat.div_pos hdQ hd1
            have hQd_pos : (0 : ℝ) < ((Q / d : ℕ) : ℝ) := by exact_mod_cast hQd1
            have hQd_ge : (Q : ℝ) / (2 * (d : ℝ)) ≤ ((Q / d : ℕ) : ℝ) := by
              have hlt : Q < (Q / d + 1) * d := by
                have hdm := Nat.div_add_mod Q d
                have hml := Nat.mod_lt Q (by omega : 0 < d)
                rw [add_mul, one_mul, mul_comm (Q / d) d]; omega
              have h1 : (Q : ℝ) < (((Q / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
                have : (Q : ℝ) < (((Q / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast hlt
                push_cast at this; linarith only [this]
              have h2 : (1 : ℝ) ≤ ((Q / d : ℕ) : ℝ) := by exact_mod_cast hQd1
              rw [div_le_iff₀ (by positivity)]; nlinarith only [h1, h2, hdpos]
            have hhm := harmonic_sum_asymp hQd1
            have hlog_fl : |Real.log ((Q / d : ℕ) : ℝ) - (Real.log (Q : ℝ) - Real.log (d : ℝ))| ≤ 2 * (d : ℝ) / (Q : ℝ) := by
              rw [← Real.log_div hQpos.ne' hdpos.ne', abs_sub_comm,
                abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hQd_pos Nat.cast_div_le)),
                ← Real.log_div (div_pos hQpos hdpos).ne' hQd_pos.ne']
              have hlt : (Q : ℝ) / (d : ℝ) ≤ ((Q / d : ℕ) : ℝ) + 1 := by
                have hltN : Q < (Q / d + 1) * d := by
                  have := Nat.div_add_mod Q d; have := Nat.mod_lt Q (by omega : 0 < d); nlinarith
                have : (Q : ℝ) ≤ (((Q / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast hltN.le
                push_cast at this; rw [div_le_iff₀ hdpos]; linarith only [this]
              calc Real.log ((Q : ℝ) / (d : ℝ) / ((Q / d : ℕ) : ℝ))
                  ≤ ((Q : ℝ) / (d : ℝ)) / ((Q / d : ℕ) : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
                _ ≤ 1 / ((Q / d : ℕ) : ℝ) := by
                    have := div_le_div_of_nonneg_right hlt hQd_pos.le
                    rw [add_div, div_self hQd_pos.ne'] at this; linarith only [this]
                _ ≤ 2 * (d : ℝ) / (Q : ℝ) := by
                    have := one_div_le_one_div_of_le (by positivity) hQd_ge
                    refine this.trans_eq ?_; field_simp [hQpos.ne', hdpos.ne']
            have h6dQ : |(∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (m : ℝ)) - (Real.log (Q : ℝ) - Real.log (d : ℝ) + scsGamma0)| ≤
                6 * (d : ℝ) / (Q : ℝ) := by
              have h1 : 2 / ((Q / d : ℕ) : ℝ) ≤ 4 * (d : ℝ) / (Q : ℝ) :=
                (div_le_div_of_nonneg_left (by norm_num) (by positivity) hQd_ge).trans_eq (by field_simp [hQpos.ne', hdpos.ne']; ring)
              have hrew : (∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (m : ℝ)) - (Real.log (Q : ℝ) - Real.log (d : ℝ) + scsGamma0) =
                  ((∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (m : ℝ)) - (Real.log ((Q / d : ℕ) : ℝ) + scsGamma0)) +
                  (Real.log ((Q / d : ℕ) : ℝ) - (Real.log (Q : ℝ) - Real.log (d : ℝ))) := by ring
              rw [hrew]
              have hadd6 : 4 * (d : ℝ) / (Q : ℝ) + 2 * (d : ℝ) / (Q : ℝ) = 6 * (d : ℝ) / (Q : ℝ) := by ring
              exact (abs_add_le _ _).trans (by linarith only [hhm, h1, hlog_fl, hadd6])
            have h6sqrt : 6 * (d : ℝ) / (Q : ℝ) ≤ 6 * (d : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt (Q : ℝ) := by
              rw [← Real.sqrt_eq_rpow]
              have hdQ_sq : Real.sqrt (d : ℝ) ≤ Real.sqrt (Q : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hdQ)
              rw [div_le_div_iff₀ hQpos (Real.sqrt_pos.mpr hQpos)]
              calc 6 * (d : ℝ) * Real.sqrt (Q : ℝ) = 6 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * Real.sqrt (Q : ℝ) := by
                    rw [Real.mul_self_sqrt hdpos.le]
                _ ≤ 6 * (Real.sqrt (d : ℝ) * Real.sqrt (Q : ℝ)) * Real.sqrt (Q : ℝ) := by gcongr
                _ = 6 * Real.sqrt (d : ℝ) * (Real.sqrt (Q : ℝ) * Real.sqrt (Q : ℝ)) := by ring
                _ = 6 * Real.sqrt (d : ℝ) * (Q : ℝ) := by rw [Real.mul_self_sqrt hQpos.le]
            rw [abs_mul, abs_div, abs_of_pos hdpos]
            exact mul_le_mul (div_le_div_of_nonneg_right (hB_bd d) hdpos.le) (h6dQ.trans h6sqrt) (abs_nonneg _)
              (div_nonneg (mul_nonneg (by norm_num) (t3Norm_nonneg _)) hdpos.le)
        _ ≤ (600 / Real.sqrt (Q : ℝ)) * ∑ d ∈ Finset.Icc 1 Q, t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
            have hdpos : (0 : ℝ) < (d : ℝ) := by linarith only [hd1]
            have hrat : (d : ℝ) ^ ((1 : ℝ) / 2) / (d : ℝ) ≤ 1 / (d : ℝ) ^ ((5 : ℝ) / 12) := by
              rw [div_le_div_iff₀ hdpos (by positivity), one_mul, ← Real.rpow_add hdpos]
              exact (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)).trans_eq (Real.rpow_one _)
            calc (100 * t3Norm (scsBhT3 h d) / (d : ℝ)) * (6 * (d : ℝ) ^ ((1 : ℝ) / 2) / Real.sqrt (Q : ℝ))
                = (600 / Real.sqrt (Q : ℝ)) * (t3Norm (scsBhT3 h d) * ((d : ℝ) ^ ((1 : ℝ) / 2) / (d : ℝ))) := by ring
              _ ≤ (600 / Real.sqrt (Q : ℝ)) * (t3Norm (scsBhT3 h d) * (1 / (d : ℝ) ^ ((5 : ℝ) / 12))) := by
                  gcongr; exact t3Norm_nonneg _
              _ = _ := by ring
        _ ≤ (600 / Real.sqrt (Q : ℝ)) * (C_B * (h : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_left ((hsumB512.1.sum_le_tsum _ fun _ _ => div_nonneg (t3Norm_nonneg _) (by positivity)).trans hsumB512.2) (by positivity)
        _ = 600 * C_B * (h : ℝ) ^ δ / Real.sqrt (Q : ℝ) := by ring
    -- Tail bounds `|∑' d, B d / d - ∑_{d ≤ Q} B d / d|` and `|∑' d, B d log d / d - ∑_{d ≤ Q} B d log d / d|`!
    have htail1 : |(∑' d : ℕ, B d / (d : ℝ)) - ∑ d ∈ Finset.Icc 1 Q, B d / (d : ℝ)| ≤
        100 * C_B * (h : ℝ) ^ δ / Real.sqrt (Q : ℝ) := by
      have hcompl : (∑' d : ℕ, B d / (d : ℝ)) - ∑ d ∈ Finset.Icc 1 Q, B d / (d : ℝ) =
          ∑' d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ), B d.1 / (d.1 : ℝ) :=
        sub_eq_of_eq_add' (hsumm_1.sum_add_tsum_compl (s := Finset.Icc 1 Q)).symm
      rw [hcompl]
      have h1 : |∑' d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ), B d.1 / (d.1 : ℝ)| ≤
          ∑' d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ), |B d.1 / (d.1 : ℝ)| := by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using norm_tsum_le_tsum_norm (hsumm_1.subtype _).norm
      refine h1.trans ?_
      have hpt : ∀ d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ),
          |B d.1 / (d.1 : ℝ)| ≤ (100 / Real.sqrt (Q : ℝ)) * (t3Norm (scsBhT3 h d.1) / (d.1 : ℝ) ^ ((5 : ℝ) / 12)) := fun ⟨d, hd⟩ => by
        rcases eq_or_ne d 0 with rfl | hd0
        · simp [scsBhT3, t3Zero, t3Norm_zero, hB_bd 0]
        · have hdgt : Q < d := by by_contra hle; exact hd (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, by omega⟩))
          have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
          rw [abs_div, abs_of_pos hdpos]
          have hden : Real.sqrt (Q : ℝ) * (d : ℝ) ^ ((5 : ℝ) / 12) ≤ (d : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            have hQdR : (Q : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdgt.le
            calc (Q : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((5 : ℝ) / 12)
                ≤ (d : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((5 : ℝ) / 12) := by gcongr
              _ = (d : ℝ) ^ ((11 : ℝ) / 12) := by rw [← Real.rpow_add hdpos]; congr 1; norm_num
              _ ≤ (d : ℝ) := (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)).trans_eq (Real.rpow_one _)
          calc |B d| / (d : ℝ) ≤ (100 * t3Norm (scsBhT3 h d)) / (Real.sqrt (Q : ℝ) * (d : ℝ) ^ ((5 : ℝ) / 12)) :=
                div_le_div₀ (mul_nonneg (by norm_num) (t3Norm_nonneg _)) (hB_bd d) (by positivity) hden
            _ = (100 / Real.sqrt (Q : ℝ)) * (t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) := by ring
      calc _ ≤ ∑' d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ), (100 / Real.sqrt (Q : ℝ)) * (t3Norm (scsBhT3 h d.1) / (d.1 : ℝ) ^ ((5 : ℝ) / 12)) :=
            (hsumm_1.abs.subtype _).tsum_le_tsum hpt ((hsumB512.1.subtype _).mul_left _)
        _ = (100 / Real.sqrt (Q : ℝ)) * ∑' d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ), t3Norm (scsBhT3 h d.1) / (d.1 : ℝ) ^ ((5 : ℝ) / 12) :=
            tsum_mul_left
        _ ≤ (100 / Real.sqrt (Q : ℝ)) * (∑' d : ℕ, t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have htot := hsumB512.1.sum_add_tsum_compl (s := Finset.Icc 1 Q)
            have hnn : 0 ≤ ∑ d ∈ Finset.Icc 1 Q, t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12) :=
              Finset.sum_nonneg fun _ _ => div_nonneg (t3Norm_nonneg _) (by positivity)
            linarith only [htot, hnn]
        _ ≤ (100 / Real.sqrt (Q : ℝ)) * (C_B * (h : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hsumB512.2 (by positivity)
        _ = 100 * C_B * (h : ℝ) ^ δ / Real.sqrt (Q : ℝ) := by ring
    have htail2 : |(∑' d : ℕ, B d * Real.log (d : ℝ) / (d : ℝ)) - ∑ d ∈ Finset.Icc 1 Q, B d * Real.log (d : ℝ) / (d : ℝ)| ≤
        1200 * C_B * (h : ℝ) ^ δ / Real.sqrt (Q : ℝ) := by
      have hcompl : (∑' d : ℕ, B d * Real.log (d : ℝ) / (d : ℝ)) - ∑ d ∈ Finset.Icc 1 Q, B d * Real.log (d : ℝ) / (d : ℝ) =
          ∑' d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ), B d.1 * Real.log (d.1 : ℝ) / (d.1 : ℝ) :=
        sub_eq_of_eq_add' (hsumm_log.sum_add_tsum_compl (s := Finset.Icc 1 Q)).symm
      rw [hcompl]
      have h1 : |∑' d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ), B d.1 * Real.log (d.1 : ℝ) / (d.1 : ℝ)| ≤
          ∑' d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ), |B d.1 * Real.log (d.1 : ℝ) / (d.1 : ℝ)| := by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using norm_tsum_le_tsum_norm (hsumm_log.subtype _).norm
      refine h1.trans ?_
      have hpt : ∀ d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ),
          |B d.1 * Real.log (d.1 : ℝ) / (d.1 : ℝ)| ≤
            (1200 / Real.sqrt (Q : ℝ)) * (t3Norm (scsBhT3 h d.1) / (d.1 : ℝ) ^ ((5 : ℝ) / 12)) := fun ⟨d, hd⟩ => by
        rcases eq_or_ne d 0 with rfl | hd0
        · simp [scsBhT3, t3Zero, t3Norm_zero, hB_bd 0]
        · have hdgt : Q < d := by by_contra hle; exact hd (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, by omega⟩))
          have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
          have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
          rw [abs_div, abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hd1)), abs_of_pos hdpos]
          have hlog_le : Real.log (d : ℝ) / (d : ℝ) ≤ 12 / (Real.sqrt (Q : ℝ) * (d : ℝ) ^ ((5 : ℝ) / 12)) := by
            have h12 := hlogd_12 d hd1
            have hsq : Real.sqrt (Q : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow hQpos.le (by exact_mod_cast hdgt.le) (by norm_num)
            have hden : (d : ℝ) = (d : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hdpos]; norm_num
            calc Real.log (d : ℝ) / (d : ℝ) ≤ (1 + Real.log (d : ℝ)) / ((d : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2)) := by
                  rw [← hden]; exact div_le_div_of_nonneg_right (by linarith) hdpos.le
              _ = ((1 + Real.log (d : ℝ)) / (d : ℝ) ^ ((1 : ℝ) / 2)) / (d : ℝ) ^ ((1 : ℝ) / 2) := by ring
              _ ≤ (12 / (d : ℝ) ^ ((5 : ℝ) / 12)) / Real.sqrt (Q : ℝ) :=
                  div_le_div₀ (by positivity) h12 (Real.sqrt_pos.mpr hQpos) hsq
              _ = 12 / (Real.sqrt (Q : ℝ) * (d : ℝ) ^ ((5 : ℝ) / 12)) := by ring
          calc |B d| * Real.log (d : ℝ) / (d : ℝ) = |B d| * (Real.log (d : ℝ) / (d : ℝ)) := by ring
            _ ≤ (100 * t3Norm (scsBhT3 h d)) * (12 / (Real.sqrt (Q : ℝ) * (d : ℝ) ^ ((5 : ℝ) / 12))) :=
                mul_le_mul (hB_bd d) hlog_le (by positivity) (mul_nonneg (by norm_num) (t3Norm_nonneg _))
            _ = (1200 / Real.sqrt (Q : ℝ)) * (t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) := by ring
      calc _ ≤ ∑' d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ), (1200 / Real.sqrt (Q : ℝ)) * (t3Norm (scsBhT3 h d.1) / (d.1 : ℝ) ^ ((5 : ℝ) / 12)) :=
            (hsumm_log.abs.subtype _).tsum_le_tsum hpt ((hsumB512.1.subtype _).mul_left _)
        _ = (1200 / Real.sqrt (Q : ℝ)) * ∑' d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ), t3Norm (scsBhT3 h d.1) / (d.1 : ℝ) ^ ((5 : ℝ) / 12) :=
            tsum_mul_left
        _ ≤ (1200 / Real.sqrt (Q : ℝ)) * (C_B * (h : ℝ) ^ δ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have htot := hsumB512.1.sum_add_tsum_compl (s := Finset.Icc 1 Q)
            have hnn : 0 ≤ ∑ d ∈ Finset.Icc 1 Q, t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12) :=
              Finset.sum_nonneg fun _ _ => div_nonneg (t3Norm_nonneg _) (by positivity)
            linarith only [htot, hnn, hsumB512.2]
        _ = 1200 * C_B * (h : ℝ) ^ δ / Real.sqrt (Q : ℝ) := by ring
    -- Assemble `hswap`, `herr_in`, `htail1`, `htail2`!
    rw [hswap]
    have hsplit : (∑ d ∈ Finset.Icc 1 Q, (B d / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (m : ℝ)) -
        ((Real.log (Q : ℝ) + scsGamma0) * (∑' d : ℕ, B d / (d : ℝ)) - (∑' d : ℕ, B d * Real.log (d : ℝ) / (d : ℝ))) =
        (∑ d ∈ Finset.Icc 1 Q, (B d / (d : ℝ)) * ((∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (m : ℝ)) - (Real.log (Q : ℝ) - Real.log (d : ℝ) + scsGamma0))) -
        (Real.log (Q : ℝ) + scsGamma0) * ((∑' d : ℕ, B d / (d : ℝ)) - ∑ d ∈ Finset.Icc 1 Q, B d / (d : ℝ)) +
        ((∑' d : ℕ, B d * Real.log (d : ℝ) / (d : ℝ)) - ∑ d ∈ Finset.Icc 1 Q, B d * Real.log (d : ℝ) / (d : ℝ)) := by
      have hlin : (∑ d ∈ Finset.Icc 1 Q, (B d / (d : ℝ)) * (Real.log (Q : ℝ) - Real.log (d : ℝ) + scsGamma0)) =
          (Real.log (Q : ℝ) + scsGamma0) * (∑ d ∈ Finset.Icc 1 Q, B d / (d : ℝ)) -
          ∑ d ∈ Finset.Icc 1 Q, B d * Real.log (d : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d _ => by ring
      have hsub : (∑ d ∈ Finset.Icc 1 Q, (B d / (d : ℝ)) * ((∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (m : ℝ)) - (Real.log (Q : ℝ) - Real.log (d : ℝ) + scsGamma0))) =
          (∑ d ∈ Finset.Icc 1 Q, (B d / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (m : ℝ)) -
          (∑ d ∈ Finset.Icc 1 Q, (B d / (d : ℝ)) * (Real.log (Q : ℝ) - Real.log (d : ℝ) + scsGamma0)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d _ => by ring
      linarith only [hlin, hsub]
    rw [hsplit]
    have htri3 : ∀ u v w : ℝ, |u - v + w| ≤ |u| + |v| + |w| := fun u v w =>
      (abs_add_le (u - v) w).trans (by linarith only [abs_sub u v])
    refine (htri3 _ _ _).trans ?_
    rw [abs_mul]
    have hLQ_g0 : |Real.log (Q : ℝ) + scsGamma0| ≤ 1 + Real.log x := by
      have hg0_nn : 0 ≤ scsGamma0 := tsum_nonneg fun n => (scsGamma0Term_bounds n).1
      have hg0_le : scsGamma0 ≤ 1 := by
        have htel : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) 1 := by
          rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith))]
          have hp : ∀ K : ℕ, (∑ n ∈ Finset.range K, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) = 1 - 1 / ((K : ℝ) + 1) := fun K => by
            have := Finset.sum_range_sub' (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) K
            simp only [Nat.cast_zero, zero_add, div_one] at this
            rw [← this]; refine Finset.sum_congr rfl fun n _ => by push_cast; ring_nf
          simp_rw [hp]
          have hl : Tendsto (fun K : ℕ => (1 : ℝ) / ((K : ℝ) + 1)) atTop (𝓝 0) := by
            simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [sub_zero] using tendsto_const_nhds.sub hl
        calc scsGamma0 ≤ ∑' n : ℕ, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) :=
              summable_scsGamma0Term.tsum_le_tsum (fun n => (scsGamma0Term_bounds n).2.trans_eq
                (by field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1).ne', (by positivity : (0 : ℝ) < (n : ℝ) + 2).ne']; ring))
                htel.summable
          _ = 1 := htel.tsum_eq
      rw [abs_of_nonneg (by linarith only [hlogQ_nn, hg0_nn])]; linarith only [hlogQ_le, hg0_le, hLx_nn]
    have hmid : |Real.log (Q : ℝ) + scsGamma0| * |(∑' d : ℕ, B d / (d : ℝ)) - ∑ d ∈ Finset.Icc 1 Q, B d / (d : ℝ)| ≤
        100 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) / Real.sqrt (Q : ℝ) := by
      calc _ ≤ (1 + Real.log x) * (100 * C_B * (h : ℝ) ^ δ / Real.sqrt (Q : ℝ)) :=
            mul_le_mul hLQ_g0 htail1 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    set E_base : ℝ := C_B * (h : ℝ) ^ δ / Real.sqrt (Q : ℝ)
    have hnn_term : 0 ≤ E_base := by dsimp only [E_base]; positivity
    have h600 : 600 * C_B * (h : ℝ) ^ δ / Real.sqrt (Q : ℝ) = 600 * E_base := by dsimp only [E_base]; ring
    have h1200 : 1200 * C_B * (h : ℝ) ^ δ / Real.sqrt (Q : ℝ) = 1200 * E_base := by dsimp only [E_base]; ring
    have h100 : 100 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) / Real.sqrt (Q : ℝ) = 100 * E_base * (1 + Real.log x) := by dsimp only [E_base]; ring
    have h6000 : 6000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) / Real.sqrt (Q : ℝ) = 6000 * E_base * (1 + Real.log x) := by dsimp only [E_base]; ring
    rw [h600] at herr_in; rw [h1200] at htail2; rw [h100] at hmid; rw [h6000]
    nlinarith only [herr_in, hmid, htail2, hLx_nn, hnn_term]
  -- Generic helper for Sum 2: `∑_{q ≤ Q} (q * A q) * (log (q * Q))^k` (`k = 0, 1, 2`)!
  have hsum2_gen : ∀ (A B : ℕ → ℝ) (k : ℕ), k ≤ 2 →
      (∀ q : ℕ, 1 ≤ q → (q : ℝ) * A q = ∑ d ∈ q.divisors, B d) →
      (∀ d : ℕ, |B d| ≤ 100 * t3Norm (scsBhT3 h d)) →
      |(∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) * A q) * (Real.log ((q * Q : ℕ) : ℝ)) ^ k) -
        (Q : ℝ) * (∑' d : ℕ, B d / (d : ℝ)) *
          (if k = 0 then 1 else if k = 1 then 2 * Real.log (Q : ℝ) - 1 else 4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2)| ≤
        10000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2 * Real.sqrt (Q : ℝ) := by
    intro A B k hk hAB hB_bd
    have hsumm_1 : Summable (fun d : ℕ => B d / (d : ℝ)) := by
      refine Summable.of_norm_bounded (hsumB512.1.mul_left 100) fun d => ?_
      rcases eq_or_ne d 0 with rfl | hd0
      · simp [scsBhT3, t3Zero, t3Norm_zero, hB_bd 0]
      · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
        have hdpos : (0 : ℝ) < (d : ℝ) := by linarith only [hd1]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hdpos]
        have hp : (d : ℝ) ^ ((5 : ℝ) / 12) ≤ (d : ℝ) := (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)).trans_eq (Real.rpow_one _)
        exact (div_le_div₀ (mul_nonneg (by norm_num) (t3Norm_nonneg _)) (hB_bd d) (by positivity) hp).trans_eq (by ring)
    -- Swap `(q, d)` with `d ∣ q ≤ Q`: `∑_{q ≤ Q} (q A q) (log(q Q))^k = ∑_{d ≤ Q} B d * ∑_{m ≤ Q/d} (log(d Q) + log m)^k`!
    have hswap : (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) * A q) * (Real.log ((q * Q : ℕ) : ℝ)) ^ k) =
        ∑ d ∈ Finset.Icc 1 Q, B d * ∑ m ∈ Finset.Icc 1 (Q / d), (Real.log ((d * Q : ℕ) : ℝ) + Real.log (m : ℝ)) ^ k := by
      have h1 : (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) * A q) * (Real.log ((q * Q : ℕ) : ℝ)) ^ k) =
          ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, B d * (Real.log ((q * Q : ℕ) : ℝ)) ^ k :=
        Finset.sum_congr rfl fun q hq => by rw [hAB q (Finset.mem_Icc.mp hq).1, Finset.sum_mul]
      rw [h1]
      have h2 : (∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors, B d * (Real.log ((q * Q : ℕ) : ℝ)) ^ k) =
          ∑ p ∈ (Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q).filter (fun p => p.2 ∣ p.1), B p.2 * (Real.log ((p.1 * Q : ℕ) : ℝ)) ^ k := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq1 := (Finset.mem_Icc.mp hq).1; have hqQ := (Finset.mem_Icc.mp hq).2
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨hd, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hq1, (Nat.le_of_dvd hq1 hd).trans hqQ⟩, hd⟩,
          fun ⟨_, hd⟩ => ⟨hd, by omega⟩⟩
      rw [h2]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q).filter (fun p => p.2 ∣ p.1))
        (t := Finset.Icc 1 Q) (g := Prod.snd) (f := fun p : ℕ × ℕ => B p.2 * (Real.log ((p.1 * Q : ℕ) : ℝ)) ^ k)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
      rw [← hfib]; refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 := (Finset.mem_Icc.mp hd).1; have hdQ := (Finset.mem_Icc.mp hd).2
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun p _ => p.1 / d) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
        (fun m hm => ?_) (fun p hp => ?_)
      · obtain ⟨hp1, hpd⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpr, hdvd⟩ := Finset.mem_filter.mp hp1
        rw [hpd] at hdvd; have hqI := Finset.mem_Icc.mp (Finset.mem_product.mp hpr).1
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hqI.1 hdvd) hd1, Nat.div_le_div_right hqI.2⟩
      · obtain ⟨hp1, hpd1⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨hp2, hpd2⟩ := Finset.mem_filter.mp hp₂
        have hd1 : d ∣ p₁.1 := hpd1 ▸ (Finset.mem_filter.mp hp1).2
        have hd2 : d ∣ p₂.1 := hpd2 ▸ (Finset.mem_filter.mp hp2).2
        exact Prod.ext (by rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq])
          (hpd1.trans hpd2.symm)
      · obtain ⟨hm1, hmQ⟩ := Finset.mem_Icc.mp hm
        have hdm : d * m ≤ Q := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hmQ
        exact ⟨(d * m, d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hm1, hdm⟩, hd⟩, dvd_mul_right d m⟩, rfl⟩, Nat.mul_div_cancel_left m hd1⟩
      · obtain ⟨hp1, hpd⟩ := Finset.mem_filter.mp hp
        have hdvd : d ∣ p.1 := hpd ▸ (Finset.mem_filter.mp hp1).2
        have hq1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1).1
        have hpeq : p.1 * Q = (d * Q) * (p.1 / d) := by
          calc p.1 * Q = (d * (p.1 / d)) * Q := by rw [Nat.mul_div_cancel' hdvd]
            _ = (d * Q) * (p.1 / d) := by ring
        have hpos1 : (0 : ℝ) < ((d * Q : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd1 hQ1
        have hpos2 : (0 : ℝ) < ((p.1 / d : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos (Nat.le_of_dvd hq1 hdvd) hd1
        rw [hpd, hpeq, Nat.cast_mul, Real.log_mul hpos1.ne' hpos2.ne']
    -- Per-`d` inner error `≤ 40 * (1 + log x)^2`!
    set P_k : ℝ := if k = 0 then 1 else if k = 1 then 2 * Real.log (Q : ℝ) - 1 else 4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2
    have hper_d : ∀ d ∈ Finset.Icc 1 Q,
        |(∑ m ∈ Finset.Icc 1 (Q / d), (Real.log ((d * Q : ℕ) : ℝ) + Real.log (m : ℝ)) ^ k) - ((Q : ℝ) / (d : ℝ)) * P_k| ≤
          40 * (1 + Real.log x) ^ 2 := fun d hd => by
      have hd1 := (Finset.mem_Icc.mp hd).1; have hdQ := (Finset.mem_Icc.mp hd).2
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      set M := Q / d
      have hM1 : 1 ≤ M := Nat.div_pos hdQ hd1
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
      have hM_le : (M : ℝ) ≤ (Q : ℝ) / (d : ℝ) := Nat.cast_div_le
      have hQd_le : (Q : ℝ) / (d : ℝ) ≤ (M : ℝ) + 1 := by
        have hlt : Q < (M + 1) * d := by
          have hdiv : d * M + Q % d = Q := Nat.div_add_mod Q d
          have hmod : Q % d < d := Nat.mod_lt Q (by omega)
          nlinarith
        have h1 : (Q : ℝ) ≤ (((M + 1) * d : ℕ) : ℝ) := by exact_mod_cast hlt.le
        push_cast at h1; rw [div_le_iff₀ hdpos]; linarith only [h1]
      have hMQ_diff : |(M : ℝ) - (Q : ℝ) / (d : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hM_le, hQd_le]
      have hlogM_diff : (M : ℝ) * |Real.log (M : ℝ) - (Real.log (Q : ℝ) - Real.log (d : ℝ))| ≤ 1 := by
        rw [← Real.log_div hQpos.ne' hdpos.ne', abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hMpos hM_le)),
          ← Real.log_div (div_pos hQpos hdpos).ne' hMpos.ne']
        calc (M : ℝ) * Real.log ((Q : ℝ) / (d : ℝ) / (M : ℝ))
            ≤ (M : ℝ) * (((Q : ℝ) / (d : ℝ)) / (M : ℝ) - 1) :=
              mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hMpos.le
          _ = (Q : ℝ) / (d : ℝ) - (M : ℝ) := by field_simp [hMpos.ne']
          _ ≤ 1 := by linarith only [hQd_le]
      have hMQ_le : (M : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Nat.div_le_self Q d : M ≤ Q)
      have hLM_le : Real.log (M : ℝ) ≤ Real.log x :=
        (Real.log_le_log hMpos hMQ_le).trans (by linarith only [hlogQ_le, hLx_nn])
      have hLM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
      have hLdQ : Real.log ((d * Q : ℕ) : ℝ) = Real.log (d : ℝ) + Real.log (Q : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul hdpos.ne' hQpos.ne']
      have hLdQ_nn : 0 ≤ Real.log ((d * Q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.mul_pos hd1 hQ1)
      have hLdQ_le : Real.log ((d * Q : ℕ) : ℝ) ≤ Real.log x := by
        rw [hLdQ]; have : Real.log (d : ℝ) ≤ Real.log (Q : ℝ) := Real.log_le_log hdpos (by exact_mod_cast hdQ)
        linarith only [this, hlogQ_le]
      dsimp only [P_k]
      interval_cases k
      · simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel, ↓reduceIte]
        exact hMQ_diff.trans (by nlinarith only [hLx_nn])
      · simp only [pow_one, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        have h1 := sum_log_asymp hM1
        have hsplit : ((M : ℝ) * Real.log ((d * Q : ℕ) : ℝ) + ∑ m ∈ Finset.Icc 1 M, Real.log (m : ℝ)) -
            (Q : ℝ) / (d : ℝ) * (2 * Real.log (Q : ℝ) - 1) =
            ((∑ m ∈ Finset.Icc 1 M, Real.log (m : ℝ)) - (M : ℝ) * (Real.log (M : ℝ) - 1)) +
            (M : ℝ) * (Real.log (M : ℝ) - (Real.log (Q : ℝ) - Real.log (d : ℝ))) +
            ((M : ℝ) - (Q : ℝ) / (d : ℝ)) * (2 * Real.log (Q : ℝ) - 1) := by rw [hLdQ]; ring
        rw [hsplit]
        have htri : ∀ u v w : ℝ, |u + v + w| ≤ |u| + |v| + |w| := fun u v w =>
          (abs_add_le (u + v) w).trans (by linarith only [abs_add_le u v])
        refine (htri _ _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hMpos]
        have h2Q : |2 * Real.log (Q : ℝ) - 1| ≤ 1 + Real.log x := by
          rw [abs_le]; constructor <;> linarith only [hlogQ_nn, hlogQ_le, hLx_nn]
        have hprod : |(M : ℝ) - (Q : ℝ) / (d : ℝ)| * |2 * Real.log (Q : ℝ) - 1| ≤ 1 * (1 + Real.log x) :=
          mul_le_mul hMQ_diff h2Q (abs_nonneg _) zero_le_one
        nlinarith only [h1, hLM_le, hlogM_diff, hprod, hLx_nn]
      · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        have hsum_exp : (∑ m ∈ Finset.Icc 1 M, (Real.log ((d * Q : ℕ) : ℝ) + Real.log (m : ℝ)) ^ 2) =
            (M : ℝ) * (Real.log ((d * Q : ℕ) : ℝ)) ^ 2 +
            2 * Real.log ((d * Q : ℕ) : ℝ) * (∑ m ∈ Finset.Icc 1 M, Real.log (m : ℝ)) +
            ∑ m ∈ Finset.Icc 1 M, (Real.log (m : ℝ)) ^ 2 := by
          have hcongr : (∑ m ∈ Finset.Icc 1 M, (Real.log ((d * Q : ℕ) : ℝ) + Real.log (m : ℝ)) ^ 2) =
              ∑ m ∈ Finset.Icc 1 M, ((Real.log ((d * Q : ℕ) : ℝ)) ^ 2 +
                2 * Real.log ((d * Q : ℕ) : ℝ) * Real.log (m : ℝ) + (Real.log (m : ℝ)) ^ 2) :=
            Finset.sum_congr rfl fun _ _ => by ring
          rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Nat.card_Icc, Nat.add_sub_cancel, ← Finset.mul_sum]
        rw [hsum_exp]
        set A_l := Real.log ((d * Q : ℕ) : ℝ)
        set L_0 := Real.log (Q : ℝ) - Real.log (d : ℝ)
        have hAL : A_l + L_0 = 2 * Real.log (Q : ℝ) := by
          have hAeq : A_l = Real.log (d : ℝ) + Real.log (Q : ℝ) := hLdQ
          rw [hAeq]; dsimp only [L_0]; ring
        have h1 := sum_log_asymp hM1
        have h2 := sum_log_sq_asymp hM1
        have hsplit : ((M : ℝ) * A_l ^ 2 + 2 * A_l * (∑ m ∈ Finset.Icc 1 M, Real.log (m : ℝ)) +
              ∑ m ∈ Finset.Icc 1 M, (Real.log (m : ℝ)) ^ 2) -
            (Q : ℝ) / (d : ℝ) * (4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2) =
            2 * A_l * ((∑ m ∈ Finset.Icc 1 M, Real.log (m : ℝ)) - (M : ℝ) * (Real.log (M : ℝ) - 1)) +
            ((∑ m ∈ Finset.Icc 1 M, (Real.log (m : ℝ)) ^ 2) - (M : ℝ) * ((Real.log (M : ℝ)) ^ 2 - 2 * Real.log (M : ℝ) + 2)) +
            (M : ℝ) * (Real.log (M : ℝ) - L_0) * (2 * A_l + Real.log (M : ℝ) + L_0 - 2) +
            ((M : ℝ) - (Q : ℝ) / (d : ℝ)) * (4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2) := by
          have h4Q : 4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2 = (A_l + L_0) ^ 2 - 2 * (A_l + L_0) + 2 := by
            rw [hAL]; ring
          rw [h4Q]; ring
        rw [hsplit]
        have htri4 : ∀ a b c e : ℝ, |a + b + c + e| ≤ |a| + |b| + |c| + |e| := fun a b c e =>
          (abs_add_le (a + b + c) e).trans (by linarith only [abs_add_le (a + b) c, abs_add_le a b])
        refine (htri4 _ _ _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg hLdQ_nn, abs_of_pos hMpos]
        have hL0_nn : 0 ≤ L_0 := sub_nonneg.mpr (Real.log_le_log hdpos (by exact_mod_cast hdQ))
        have hL0_le : L_0 ≤ Real.log x := by dsimp only [L_0]; linarith only [hlogQ_le, Real.log_nonneg (by exact_mod_cast hd1 : (1 : ℝ) ≤ (d : ℝ)), hLx_nn]
        have hf3 : |2 * A_l + Real.log (M : ℝ) + L_0 - 2| ≤ 4 * (1 + Real.log x) := by
          rw [abs_le]; constructor <;> linarith only [hLdQ_nn, hLdQ_le, hLM_nn, hLM_le, hL0_nn, hL0_le, hLx_nn]
        have hf4 : |4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2| ≤ 4 * (1 + Real.log x) ^ 2 := by
          have hsq : (Real.log (Q : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith only [hlogQ_nn, hlogQ_le, hLx_nn]
          rw [abs_le]; constructor <;> nlinarith only [hsq, hlogQ_nn, hlogQ_le, hLx_nn]
        have ht1 : 2 * A_l * |∑ m ∈ Finset.Icc 1 M, Real.log (m : ℝ) - (M : ℝ) * (Real.log (M : ℝ) - 1)| ≤ 4 * (1 + Real.log x) ^ 2 := by
          have := mul_le_mul_of_nonneg_left
            (h1.trans (show 2 * (1 + Real.log (M : ℝ)) ≤ 2 * (1 + Real.log x) by linarith only [hLM_le]))
            (by positivity : 0 ≤ 2 * A_l)
          nlinarith only [this, hLdQ_nn, hLdQ_le, hLx_nn]
        have ht2 : |∑ m ∈ Finset.Icc 1 M, (Real.log (m : ℝ)) ^ 2 - (M : ℝ) * ((Real.log (M : ℝ)) ^ 2 - 2 * Real.log (M : ℝ) + 2)| ≤
            6 * (1 + Real.log x) ^ 2 := h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hLM_le]) 2) (by norm_num))
        have ht3 : (M : ℝ) * |Real.log (M : ℝ) - L_0| * |2 * A_l + Real.log (M : ℝ) + L_0 - 2| ≤ 4 * (1 + Real.log x) ^ 2 := by
          calc _ ≤ 1 * (4 * (1 + Real.log x)) := mul_le_mul hlogM_diff hf3 (abs_nonneg _) zero_le_one
            _ ≤ 4 * (1 + Real.log x) ^ 2 := by nlinarith only [hLx_nn]
        have ht4 : |(M : ℝ) - (Q : ℝ) / (d : ℝ)| * |4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2| ≤ 4 * (1 + Real.log x) ^ 2 :=
          (mul_le_mul hMQ_diff hf4 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        nlinarith only [ht1, ht2, ht3, ht4, hLx_nn]
    -- Bound `∑_{d ≤ Q} |B d| * 40 * (1 + log x)^2` and tail `(Q * P_k) * |∑_{d > Q} B d / d|`!
    have hB_sumQ : (∑ d ∈ Finset.Icc 1 Q, |B d|) ≤ 100 * C_B * (h : ℝ) ^ δ * Real.sqrt (Q : ℝ) := by
      calc (∑ d ∈ Finset.Icc 1 Q, |B d|)
          ≤ ∑ d ∈ Finset.Icc 1 Q, 100 * Real.sqrt (Q : ℝ) * (t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
            have hdQ : (d : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).2
            have hp : (d : ℝ) ^ ((5 : ℝ) / 12) ≤ Real.sqrt (Q : ℝ) := by
              rw [Real.sqrt_eq_rpow]
              exact (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)).trans (Real.rpow_le_rpow (by linarith only [hd1]) hdQ (by norm_num))
            calc |B d| ≤ 100 * t3Norm (scsBhT3 h d) := hB_bd d
              _ = 100 * (d : ℝ) ^ ((5 : ℝ) / 12) * (t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) := by
                  field_simp [(show (d : ℝ) ^ ((5 : ℝ) / 12) ≠ 0 by positivity)]
              _ ≤ 100 * Real.sqrt (Q : ℝ) * (t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) := by
                  gcongr; exact div_nonneg (t3Norm_nonneg _) (by positivity)
        _ = 100 * Real.sqrt (Q : ℝ) * ∑ d ∈ Finset.Icc 1 Q, t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12) := (Finset.mul_sum _ _ _).symm
        _ ≤ 100 * Real.sqrt (Q : ℝ) * (C_B * (h : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_left ((hsumB512.1.sum_le_tsum _ fun _ _ => div_nonneg (t3Norm_nonneg _) (by positivity)).trans hsumB512.2) (by positivity)
        _ = 100 * C_B * (h : ℝ) ^ δ * Real.sqrt (Q : ℝ) := by ring
    have htail1 : |(∑' d : ℕ, B d / (d : ℝ)) - ∑ d ∈ Finset.Icc 1 Q, B d / (d : ℝ)| ≤
        100 * C_B * (h : ℝ) ^ δ / Real.sqrt (Q : ℝ) := by
      have hcompl : (∑' d : ℕ, B d / (d : ℝ)) - ∑ d ∈ Finset.Icc 1 Q, B d / (d : ℝ) =
          ∑' d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ), B d.1 / (d.1 : ℝ) :=
        sub_eq_of_eq_add' (hsumm_1.sum_add_tsum_compl (s := Finset.Icc 1 Q)).symm
      rw [hcompl]
      have h1 : |∑' d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ), B d.1 / (d.1 : ℝ)| ≤
          ∑' d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ), |B d.1 / (d.1 : ℝ)| := by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using norm_tsum_le_tsum_norm (hsumm_1.subtype _).norm
      refine h1.trans ?_
      have hpt : ∀ d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ),
          |B d.1 / (d.1 : ℝ)| ≤ (100 / Real.sqrt (Q : ℝ)) * (t3Norm (scsBhT3 h d.1) / (d.1 : ℝ) ^ ((5 : ℝ) / 12)) := fun ⟨d, hd⟩ => by
        rcases eq_or_ne d 0 with rfl | hd0
        · simp [scsBhT3, t3Zero, t3Norm_zero, hB_bd 0]
        · have hdgt : Q < d := by by_contra hle; exact hd (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, by omega⟩))
          have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
          rw [abs_div, abs_of_pos hdpos]
          have hden : Real.sqrt (Q : ℝ) * (d : ℝ) ^ ((5 : ℝ) / 12) ≤ (d : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            have hQdR : (Q : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdgt.le
            calc (Q : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((5 : ℝ) / 12)
                ≤ (d : ℝ) ^ ((1 : ℝ) / 2) * (d : ℝ) ^ ((5 : ℝ) / 12) := by gcongr
              _ = (d : ℝ) ^ ((11 : ℝ) / 12) := by rw [← Real.rpow_add hdpos]; congr 1; norm_num
              _ ≤ (d : ℝ) := (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)).trans_eq (Real.rpow_one _)
          calc |B d| / (d : ℝ) ≤ (100 * t3Norm (scsBhT3 h d)) / (Real.sqrt (Q : ℝ) * (d : ℝ) ^ ((5 : ℝ) / 12)) :=
                div_le_div₀ (mul_nonneg (by norm_num) (t3Norm_nonneg _)) (hB_bd d) (by positivity) hden
            _ = (100 / Real.sqrt (Q : ℝ)) * (t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) := by ring
      calc _ ≤ ∑' d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ), (100 / Real.sqrt (Q : ℝ)) * (t3Norm (scsBhT3 h d.1) / (d.1 : ℝ) ^ ((5 : ℝ) / 12)) :=
            (hsumm_1.abs.subtype _).tsum_le_tsum hpt ((hsumB512.1.subtype _).mul_left _)
        _ = (100 / Real.sqrt (Q : ℝ)) * ∑' d : ↑((Finset.Icc 1 Q : Set ℕ)ᶜ), t3Norm (scsBhT3 h d.1) / (d.1 : ℝ) ^ ((5 : ℝ) / 12) := tsum_mul_left
        _ ≤ (100 / Real.sqrt (Q : ℝ)) * (C_B * (h : ℝ) ^ δ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have htot := hsumB512.1.sum_add_tsum_compl (s := Finset.Icc 1 Q)
            have hnn : 0 ≤ ∑ d ∈ Finset.Icc 1 Q, t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12) :=
              Finset.sum_nonneg fun _ _ => div_nonneg (t3Norm_nonneg _) (by positivity)
            linarith only [htot, hnn, hsumB512.2]
        _ = 100 * C_B * (h : ℝ) ^ δ / Real.sqrt (Q : ℝ) := by ring
    have hPk_bd : |P_k| ≤ 4 * (1 + Real.log x) ^ 2 := by
      dsimp only [P_k]
      interval_cases k
      · simp only [↓reduceIte, abs_one]; nlinarith only [hLx_nn]
      · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        rw [abs_le]; constructor <;> nlinarith only [hlogQ_nn, hlogQ_le, hLx_nn]
      · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        have hsq : (Real.log (Q : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith only [hlogQ_nn, hlogQ_le, hLx_nn]
        rw [abs_le]; constructor <;> nlinarith only [hsq, hlogQ_nn, hlogQ_le, hLx_nn]
    rw [hswap]
    have hsplit : (∑ d ∈ Finset.Icc 1 Q, B d * ∑ m ∈ Finset.Icc 1 (Q / d), (Real.log ((d * Q : ℕ) : ℝ) + Real.log (m : ℝ)) ^ k) -
        (Q : ℝ) * (∑' d : ℕ, B d / (d : ℝ)) * P_k =
        (∑ d ∈ Finset.Icc 1 Q, B d * ((∑ m ∈ Finset.Icc 1 (Q / d), (Real.log ((d * Q : ℕ) : ℝ) + Real.log (m : ℝ)) ^ k) - ((Q : ℝ) / (d : ℝ)) * P_k)) -
        ((Q : ℝ) * P_k) * ((∑' d : ℕ, B d / (d : ℝ)) - ∑ d ∈ Finset.Icc 1 Q, B d / (d : ℝ)) := by
      have hlin : (∑ d ∈ Finset.Icc 1 Q, B d * (((Q : ℝ) / (d : ℝ)) * P_k)) = ((Q : ℝ) * P_k) * ∑ d ∈ Finset.Icc 1 Q, B d / (d : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      have hsub : (∑ d ∈ Finset.Icc 1 Q, B d * ((∑ m ∈ Finset.Icc 1 (Q / d), (Real.log ((d * Q : ℕ) : ℝ) + Real.log (m : ℝ)) ^ k) - ((Q : ℝ) / (d : ℝ)) * P_k)) =
          (∑ d ∈ Finset.Icc 1 Q, B d * ∑ m ∈ Finset.Icc 1 (Q / d), (Real.log ((d * Q : ℕ) : ℝ) + Real.log (m : ℝ)) ^ k) -
          (∑ d ∈ Finset.Icc 1 Q, B d * (((Q : ℝ) / (d : ℝ)) * P_k)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d _ => by ring
      linarith only [hlin, hsub]
    rw [hsplit]
    refine (abs_sub _ _).trans ?_
    have ht1 : |∑ d ∈ Finset.Icc 1 Q, B d * ((∑ m ∈ Finset.Icc 1 (Q / d), (Real.log ((d * Q : ℕ) : ℝ) + Real.log (m : ℝ)) ^ k) - ((Q : ℝ) / (d : ℝ)) * P_k)| ≤
        4000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2 * Real.sqrt (Q : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ d ∈ Finset.Icc 1 Q, |B d * ((∑ m ∈ Finset.Icc 1 (Q / d), (Real.log ((d * Q : ℕ) : ℝ) + Real.log (m : ℝ)) ^ k) - ((Q : ℝ) / (d : ℝ)) * P_k)|)
          ≤ ∑ d ∈ Finset.Icc 1 Q, |B d| * (40 * (1 + Real.log x) ^ 2) :=
            Finset.sum_le_sum fun d hd => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hper_d d hd) (abs_nonneg _)
        _ = (∑ d ∈ Finset.Icc 1 Q, |B d|) * (40 * (1 + Real.log x) ^ 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ (100 * C_B * (h : ℝ) ^ δ * Real.sqrt (Q : ℝ)) * (40 * (1 + Real.log x) ^ 2) :=
            mul_le_mul_of_nonneg_right hB_sumQ (by positivity)
        _ = 4000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2 * Real.sqrt (Q : ℝ) := by ring
    have ht2 : |((Q : ℝ) * P_k) * ((∑' d : ℕ, B d / (d : ℝ)) - ∑ d ∈ Finset.Icc 1 Q, B d / (d : ℝ))| ≤
        400 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2 * Real.sqrt (Q : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos hQpos]
      calc (Q : ℝ) * |P_k| * _ ≤ (Q : ℝ) * (4 * (1 + Real.log x) ^ 2) * (100 * C_B * (h : ℝ) ^ δ / Real.sqrt (Q : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hPk_bd hQpos.le) htail1 (abs_nonneg _) (by positivity)
        _ = 400 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2 * ((Q : ℝ) / Real.sqrt (Q : ℝ)) := by ring
        _ = 400 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2 * Real.sqrt (Q : ℝ) := by
            congr 1; rw [div_eq_iff (Real.sqrt_pos.mpr hQpos).ne', Real.mul_self_sqrt hQpos.le]
    have hnn_term : 0 ≤ C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2 * Real.sqrt (Q : ℝ) := by positivity
    linarith only [ht1, ht2, hnn_term]
  -- Bounds on `|scsI2 h|, |scsI1 h|, |scsI0 h|` (`≤ 100 * C_B * h^δ`) for substituting `Q^2 → x` and `2 log Q → log x`!
  have hIk_bd : |scsI2 h| ≤ 100 * C_B * (h : ℝ) ^ δ ∧ |scsI1 h| ≤ 100 * C_B * (h : ℝ) ^ δ ∧ |scsI0 h| ≤ 100 * C_B * (h : ℝ) ^ δ := by
    have hgen : ∀ B : ℕ → ℝ, (∀ d, |B d| ≤ 100 * t3Norm (scsBhT3 h d)) → |∑' d : ℕ, B d / (d : ℝ)| ≤ 100 * C_B * (h : ℝ) ^ δ := fun B hB => by
      have hsumm : Summable (fun d : ℕ => B d / (d : ℝ)) := by
        refine Summable.of_norm_bounded (hsumB512.1.mul_left 100) fun d => ?_
        rcases eq_or_ne d 0 with rfl | hd0
        · simp [scsBhT3, t3Zero, t3Norm_zero, hB 0]
        · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
          have hdpos : (0 : ℝ) < (d : ℝ) := by linarith only [hd1]
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hdpos]
          have hp : (d : ℝ) ^ ((5 : ℝ) / 12) ≤ (d : ℝ) := (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)).trans_eq (Real.rpow_one _)
          exact (div_le_div₀ (mul_nonneg (by norm_num) (t3Norm_nonneg _)) (hB d) (by positivity) hp).trans_eq (by ring)
      calc |∑' d : ℕ, B d / (d : ℝ)| ≤ ∑' d : ℕ, |B d / (d : ℝ)| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm.norm
        _ ≤ ∑' d : ℕ, 100 * (t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12)) := by
            refine hsumm.abs.tsum_le_tsum (fun d => ?_) (hsumB512.1.mul_left 100)
            rcases eq_or_ne d 0 with rfl | hd0
            · simp [scsBhT3, t3Zero, t3Norm_zero, hB 0]
            · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
              have hdpos : (0 : ℝ) < (d : ℝ) := by linarith only [hd1]
              rw [abs_div, abs_of_pos hdpos]
              have hp : (d : ℝ) ^ ((5 : ℝ) / 12) ≤ (d : ℝ) := (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)).trans_eq (Real.rpow_one _)
              exact (div_le_div₀ (mul_nonneg (by norm_num) (t3Norm_nonneg _)) (hB d) (by positivity) hp).trans_eq (by ring)
        _ = 100 * ∑' d : ℕ, t3Norm (scsBhT3 h d) / (d : ℝ) ^ ((5 : ℝ) / 12) := tsum_mul_left
        _ ≤ 100 * (C_B * (h : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hsumB512.2 (by norm_num)
        _ = 100 * C_B * (h : ℝ) ^ δ := by ring
    exact ⟨hgen (scsBh2 h) fun d => (abs_scsBh_le_t3Norm h d).1,
      hgen (scsBh1 h) fun d => (abs_scsBh_le_t3Norm h d).2.1,
      hgen (scsBh0 h) fun d => (abs_scsBh_le_t3Norm h d).2.2⟩
  -- Apply `hsum1_gen` and `hsum2_gen` to `k = 2, 1, 0`!
  have hs1_2 := hsum1_gen (fun q => scsApA2 q h) (scsBh2 h) (fun q hq => (mul_scsApA_eq_sum_scsBh hq).1) (fun d => (abs_scsBh_le_t3Norm h d).1)
  have hs1_1 := hsum1_gen (fun q => scsApA1 q h) (scsBh1 h) (fun q hq => (mul_scsApA_eq_sum_scsBh hq).2.1) (fun d => (abs_scsBh_le_t3Norm h d).2.1)
  have hs1_0 := hsum1_gen (fun q => scsApA0 q h) (scsBh0 h) (fun q hq => (mul_scsApA_eq_sum_scsBh hq).2.2) (fun d => (abs_scsBh_le_t3Norm h d).2.2)
  have hs2_2 := hsum2_gen (fun q => scsApA2 q h) (scsBh2 h) 2 le_rfl (fun q hq => (mul_scsApA_eq_sum_scsBh hq).1) (fun d => (abs_scsBh_le_t3Norm h d).1)
  have hs2_1 := hsum2_gen (fun q => scsApA1 q h) (scsBh1 h) 1 (by decide) (fun q hq => (mul_scsApA_eq_sum_scsBh hq).2.1) (fun d => (abs_scsBh_le_t3Norm h d).2.1)
  have hs2_0 := hsum2_gen (fun q => scsApA0 q h) (scsBh0 h) 0 (by decide) (fun q hq => (mul_scsApA_eq_sum_scsBh hq).2.2) (fun d => (abs_scsBh_le_t3Norm h d).2.2)
  simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hs2_2
  simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hs2_1
  simp only [↓reduceIte] at hs2_0
  -- Exact algebraic target `M_Q` (using `Q` and `log Q`), and compare `M_Q` against `x * (c₃ log³ x + c₂ log² x + c₁ log x + c₀)`!
  set M_1 : ℝ := 2 * x *
    (((Real.log (Q : ℝ) + scsGamma0) * scsI2 h - scsJ2 h) * (Real.log x) ^ 2 +
     ((Real.log (Q : ℝ) + scsGamma0) * scsI1 h - scsJ1 h) * Real.log x +
     ((Real.log (Q : ℝ) + scsGamma0) * scsI0 h - scsJ0 h))
  set M_2 : ℝ := (Q : ℝ) ^ 2 *
    (scsI2 h * (4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2) +
     scsI1 h * (2 * Real.log (Q : ℝ) - 1) + scsI0 h)
  have hP1_eq : 2 * (∑ q ∈ Finset.Icc 1 Q, P_ap x q) =
      2 * x * ((∑ q ∈ Finset.Icc 1 Q, scsApA2 q h) * (Real.log x) ^ 2 +
               (∑ q ∈ Finset.Icc 1 Q, scsApA1 q h) * Real.log x +
               (∑ q ∈ Finset.Icc 1 Q, scsApA0 q h)) := by
    dsimp only [P_ap]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hP2_eq : (∑ q ∈ Finset.Icc 1 Q, P_ap ((q * Q : ℕ) : ℝ) q) =
      (Q : ℝ) * ((∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) * scsApA2 q h) * (Real.log ((q * Q : ℕ) : ℝ)) ^ 2) +
                 (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) * scsApA1 q h) * (Real.log ((q * Q : ℕ) : ℝ)) ^ 1) +
                 (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) * scsApA0 q h) * (Real.log ((q * Q : ℕ) : ℝ)) ^ 0)) := by
    simp only [P_ap, Finset.mul_sum, ← Finset.sum_add_distrib, Nat.cast_mul, pow_one, pow_zero, mul_one]
    refine Finset.sum_congr rfl fun q _ => by ring
  -- Bound `x / √Q ≤ 2 * x^(3/4)` and `Q * √Q ≤ x^(3/4)`!
  have hx_div_sQ : x / Real.sqrt (Q : ℝ) ≤ 2 * x ^ ((3 : ℝ) / 4) := by
    have hsQ_ge : (1 / 2 : ℝ) * x ^ ((1 : ℝ) / 4) ≤ Real.sqrt (Q : ℝ) := by
      rw [Real.le_sqrt (by positivity) hQpos.le]
      have hsq : (x ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt x := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hxpos.le, Real.sqrt_eq_rpow]; congr 1; norm_num
      nlinarith only [hQ_ge_half, hsq, Real.sqrt_nonneg x]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hQpos)]
    have hx34 : x ^ ((3 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) = x := by rw [← Real.rpow_add hxpos]; norm_num
    nlinarith only [hsQ_ge, hx34, show (0 : ℝ) ≤ x ^ ((3 : ℝ) / 4) by positivity]
  have hQ_sQ : (Q : ℝ) * Real.sqrt (Q : ℝ) ≤ x ^ ((3 : ℝ) / 4) := by
    calc (Q : ℝ) * Real.sqrt (Q : ℝ) ≤ Real.sqrt x * Real.sqrt (Real.sqrt x) :=
          mul_le_mul hQ_le (Real.sqrt_le_sqrt hQ_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hxpos.le]; congr 2; norm_num
      _ = x ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hxpos]; congr 1; norm_num
  -- Bound `|2 * ∑ P_ap x - M_1|` and `|∑ P_ap (q Q) - M_2|`!
  have hE_M1 : |2 * (∑ q ∈ Finset.Icc 1 Q, P_ap x q) - M_1| ≤ 72000 * C_B * C_log * x ^ ((3 : ℝ) / 4 + 2 * δ) := by
    rw [hP1_eq]; dsimp only [M_1]
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * x)]
    have hsub :
        ((∑ q ∈ Finset.Icc 1 Q, scsApA2 q h) * (Real.log x) ^ 2 + (∑ q ∈ Finset.Icc 1 Q, scsApA1 q h) * Real.log x + (∑ q ∈ Finset.Icc 1 Q, scsApA0 q h)) -
        (((Real.log (Q : ℝ) + scsGamma0) * scsI2 h - scsJ2 h) * (Real.log x) ^ 2 + ((Real.log (Q : ℝ) + scsGamma0) * scsI1 h - scsJ1 h) * Real.log x + ((Real.log (Q : ℝ) + scsGamma0) * scsI0 h - scsJ0 h)) =
        ((∑ q ∈ Finset.Icc 1 Q, scsApA2 q h) - ((Real.log (Q : ℝ) + scsGamma0) * scsI2 h - scsJ2 h)) * (Real.log x) ^ 2 +
        ((∑ q ∈ Finset.Icc 1 Q, scsApA1 q h) - ((Real.log (Q : ℝ) + scsGamma0) * scsI1 h - scsJ1 h)) * Real.log x +
        ((∑ q ∈ Finset.Icc 1 Q, scsApA0 q h) - ((Real.log (Q : ℝ) + scsGamma0) * scsI0 h - scsJ0 h)) := by ring
    rw [hsub]
    have htri3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
      (abs_add_le (a + b) c).trans (by linarith only [abs_add_le a b])
    set D2 : ℝ := (∑ q ∈ Finset.Icc 1 Q, scsApA2 q h) - ((Real.log (Q : ℝ) + scsGamma0) * scsI2 h - scsJ2 h)
    set D1 : ℝ := (∑ q ∈ Finset.Icc 1 Q, scsApA1 q h) - ((Real.log (Q : ℝ) + scsGamma0) * scsI1 h - scsJ1 h)
    set D0 : ℝ := (∑ q ∈ Finset.Icc 1 Q, scsApA0 q h) - ((Real.log (Q : ℝ) + scsGamma0) * scsI0 h - scsJ0 h)
    have hin : |D2 * (Real.log x) ^ 2 + D1 * Real.log x + D0| ≤
        18000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 3 / Real.sqrt (Q : ℝ) := by
      refine (htri3 _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.log x)), abs_of_nonneg hLx_nn]
      have h1 : |D2| * (Real.log x) ^ 2 ≤
          6000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 3 / Real.sqrt (Q : ℝ) := by
        calc _ ≤ (6000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) / Real.sqrt (Q : ℝ)) * (1 + Real.log x) ^ 2 :=
              mul_le_mul hs1_2 (by nlinarith only [hLx_nn]) (sq_nonneg _) (by positivity)
          _ = _ := by ring
      have h2 : |D1| * Real.log x ≤
          6000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 3 / Real.sqrt (Q : ℝ) := by
        calc _ ≤ (6000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) / Real.sqrt (Q : ℝ)) * (1 + Real.log x) ^ 2 :=
              mul_le_mul hs1_1 (by nlinarith only [hLx_nn]) hLx_nn (by positivity)
          _ = _ := by ring
      have h3 : |D0| ≤
          6000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 3 / Real.sqrt (Q : ℝ) := by
        have h13 : 1 + Real.log x ≤ (1 + Real.log x) ^ 3 := by
          have hsq : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
          nlinarith only [hLx_nn, hsq]
        exact hs1_0.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h13 (by positivity)) (Real.sqrt_nonneg _))
      calc |D2| * (Real.log x) ^ 2 + |D1| * Real.log x + |D0|
          ≤ 6000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 3 / Real.sqrt (Q : ℝ) +
            6000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 3 / Real.sqrt (Q : ℝ) +
            6000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 3 / Real.sqrt (Q : ℝ) := by linarith only [h1, h2, h3]
        _ = 18000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 3 / Real.sqrt (Q : ℝ) := by ring
    calc 2 * x * |D2 * (Real.log x) ^ 2 + D1 * Real.log x + D0| ≤
        2 * x * (18000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 3 / Real.sqrt (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ = 36000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 3 * (x / Real.sqrt (Q : ℝ)) := by ring
      _ ≤ 36000 * C_B * x ^ δ * (C_log * x ^ δ) * (2 * x ^ ((3 : ℝ) / 4)) := by gcongr
      _ = 72000 * C_B * C_log * (x ^ ((3 : ℝ) / 4) * x ^ δ * x ^ δ) := by ring
      _ = 72000 * C_B * C_log * x ^ ((3 : ℝ) / 4 + 2 * δ) := by
          congr 1; rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
  have hE_M2 : |(∑ q ∈ Finset.Icc 1 Q, P_ap ((q * Q : ℕ) : ℝ) q) - M_2| ≤ 30000 * C_B * C_log * x ^ ((3 : ℝ) / 4 + 2 * δ) := by
    rw [hP2_eq]; dsimp only [M_2]
    have hM2_rew : (Q : ℝ) ^ 2 * (scsI2 h * (4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2) + scsI1 h * (2 * Real.log (Q : ℝ) - 1) + scsI0 h) =
        (Q : ℝ) * ((Q : ℝ) * scsI2 h * (4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2) +
                   (Q : ℝ) * scsI1 h * (2 * Real.log (Q : ℝ) - 1) + (Q : ℝ) * scsI0 h * 1) := by ring
    rw [hM2_rew, ← mul_sub, abs_mul, abs_of_pos hQpos]
    have htri3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
      (abs_add_le (a + b) c).trans (by linarith only [abs_add_le a b])
    have hsub :
        ((∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) * scsApA2 q h) * (Real.log ((q * Q : ℕ) : ℝ)) ^ 2) +
         (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) * scsApA1 q h) * (Real.log ((q * Q : ℕ) : ℝ)) ^ 1) +
         (∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) * scsApA0 q h) * (Real.log ((q * Q : ℕ) : ℝ)) ^ 0)) -
        ((Q : ℝ) * scsI2 h * (4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2) +
         (Q : ℝ) * scsI1 h * (2 * Real.log (Q : ℝ) - 1) + (Q : ℝ) * scsI0 h * 1) =
        ((∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) * scsApA2 q h) * (Real.log ((q * Q : ℕ) : ℝ)) ^ 2) -
          (Q : ℝ) * scsI2 h * (4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2)) +
        ((∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) * scsApA1 q h) * (Real.log ((q * Q : ℕ) : ℝ)) ^ 1) -
          (Q : ℝ) * scsI1 h * (2 * Real.log (Q : ℝ) - 1)) +
        ((∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) * scsApA0 q h) * (Real.log ((q * Q : ℕ) : ℝ)) ^ 0) -
          (Q : ℝ) * scsI0 h * 1) := by ring
    rw [hsub]
    have hs2_2' : |(∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) * scsApA2 q h) * (Real.log ((q * Q : ℕ) : ℝ)) ^ 2) -
        (Q : ℝ) * scsI2 h * (4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2)| ≤
        10000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2 * Real.sqrt (Q : ℝ) := hs2_2
    have hs2_1' : |(∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) * scsApA1 q h) * (Real.log ((q * Q : ℕ) : ℝ)) ^ 1) -
        (Q : ℝ) * scsI1 h * (2 * Real.log (Q : ℝ) - 1)| ≤
        10000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2 * Real.sqrt (Q : ℝ) := hs2_1
    have hs2_0' : |(∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) * scsApA0 q h) * (Real.log ((q * Q : ℕ) : ℝ)) ^ 0) -
        (Q : ℝ) * scsI0 h * 1| ≤
        10000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2 * Real.sqrt (Q : ℝ) := by
      unfold scsI0; simpa only [mul_one] using hs2_0
    calc _ ≤ (Q : ℝ) * (30000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2 * Real.sqrt (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left ((htri3 _ _ _).trans (by linarith only [hs2_2', hs2_1', hs2_0'])) hQpos.le
      _ = 30000 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2 * ((Q : ℝ) * Real.sqrt (Q : ℝ)) := by ring
      _ ≤ 30000 * C_B * x ^ δ * (C_log * x ^ δ) * x ^ ((3 : ℝ) / 4) := by gcongr
      _ = 30000 * C_B * C_log * x ^ ((3 : ℝ) / 4 + 2 * δ) := by
          have hexp : x ^ δ * x ^ δ * x ^ ((3 : ℝ) / 4) = x ^ ((3 : ℝ) / 4 + 2 * δ) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
          rw [← hexp]; ring
  -- Step 3: Compare `M_1 - M_2` against `x * (scsC3 h * (log x)^3 + scsC2 h * (log x)^2 + scsC1 h * log x + scsC0 h)`!
  -- Exact identity when `2 * log Q = log x` and `Q^2 = x`: `M_1 - M_2 = x * P_3(h, log x)` BY `ring`!!
  have hE_MQ : |(M_1 - M_2) - x * (scsC3 h * (Real.log x) ^ 3 + scsC2 h * (Real.log x) ^ 2 + scsC1 h * Real.log x + scsC0 h)| ≤
      20000 * C_B * C_log * x ^ ((1 : ℝ) / 2 + 2 * δ) := by
    set δL : ℝ := 2 * Real.log (Q : ℝ) - Real.log x
    set δQ : ℝ := (Q : ℝ) ^ 2 - x
    have hδL : |δL| ≤ 4 / Real.sqrt x := hlogQ_diff
    have hδQ : |δQ| ≤ 2 * Real.sqrt x := hQ2_diff
    have hexact : (M_1 - M_2) - x * (scsC3 h * (Real.log x) ^ 3 + scsC2 h * (Real.log x) ^ 2 + scsC1 h * Real.log x + scsC0 h) =
        x * δL * (scsI2 h * ((Real.log x) ^ 2 - (2 * Real.log (Q : ℝ) + Real.log x - 2)) + scsI1 h * (Real.log x - 1) + scsI0 h) -
        δQ * (scsI2 h * (4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2) + scsI1 h * (2 * Real.log (Q : ℝ) - 1) + scsI0 h) := by
      dsimp only [M_1, M_2, scsC3, scsC2, scsC1, scsC0]
      have h1 : Real.log (Q : ℝ) = (Real.log x + δL) / 2 := by dsimp only [δL]; ring
      have h2 : (Q : ℝ) ^ 2 = x + δQ := by dsimp only [δQ]; ring
      rw [h1, h2]; ring
    rw [hexact]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hxpos]
    have htri3 : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
      (abs_add_le (a + b) c).trans (by linarith only [abs_add_le a b])
    have hf1 : |scsI2 h * ((Real.log x) ^ 2 - (2 * Real.log (Q : ℝ) + Real.log x - 2)) + scsI1 h * (Real.log x - 1) + scsI0 h| ≤
        600 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2 := by
      refine (htri3 _ _ _).trans ?_
      rw [abs_mul, abs_mul]
      have ha : |(Real.log x) ^ 2 - (2 * Real.log (Q : ℝ) + Real.log x - 2)| ≤ 4 * (1 + Real.log x) ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith only [hlogQ_nn, hlogQ_le, hLx_nn]
      have hb : |Real.log x - 1| ≤ (1 + Real.log x) ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith only [hLx_nn]
      have h1 : |scsI2 h| * _ ≤ (100 * C_B * (h : ℝ) ^ δ) * (4 * (1 + Real.log x) ^ 2) := mul_le_mul hIk_bd.1 ha (abs_nonneg _) (by positivity)
      have h2 : |scsI1 h| * _ ≤ (100 * C_B * (h : ℝ) ^ δ) * (1 + Real.log x) ^ 2 := mul_le_mul hIk_bd.2.1 hb (abs_nonneg _) (by positivity)
      have h3 : |scsI0 h| ≤ (100 * C_B * (h : ℝ) ^ δ) * (1 + Real.log x) ^ 2 :=
        hIk_bd.2.2.trans (le_mul_of_one_le_right (by positivity) (by nlinarith only [hLx_nn]))
      linarith only [h1, h2, h3]
    have hf2 : |scsI2 h * (4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2) + scsI1 h * (2 * Real.log (Q : ℝ) - 1) + scsI0 h| ≤
        600 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2 := by
      refine (htri3 _ _ _).trans ?_
      rw [abs_mul, abs_mul]
      have ha : |4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2| ≤ 4 * (1 + Real.log x) ^ 2 := by
        have hsq : (Real.log (Q : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith only [hlogQ_nn, hlogQ_le, hLx_nn]
        rw [abs_le]; constructor <;> nlinarith only [hsq, hlogQ_nn, hlogQ_le, hLx_nn]
      have hb : |2 * Real.log (Q : ℝ) - 1| ≤ (1 + Real.log x) ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith only [hlogQ_nn, hlogQ_le, hLx_nn]
      have h1 : |scsI2 h| * _ ≤ (100 * C_B * (h : ℝ) ^ δ) * (4 * (1 + Real.log x) ^ 2) := mul_le_mul hIk_bd.1 ha (abs_nonneg _) (by positivity)
      have h2 : |scsI1 h| * _ ≤ (100 * C_B * (h : ℝ) ^ δ) * (1 + Real.log x) ^ 2 := mul_le_mul hIk_bd.2.1 hb (abs_nonneg _) (by positivity)
      have h3 : |scsI0 h| ≤ (100 * C_B * (h : ℝ) ^ δ) * (1 + Real.log x) ^ 2 :=
        hIk_bd.2.2.trans (le_mul_of_one_le_right (by positivity) (by nlinarith only [hLx_nn]))
      linarith only [h1, h2, h3]
    have hx_div_sq : x * (4 / Real.sqrt x) = 4 * Real.sqrt x := by
      have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
      field_simp [hspos.ne']; rw [Real.sq_sqrt hxpos.le]
    have ht1 : x * |δL| * |scsI2 h * ((Real.log x) ^ 2 - (2 * Real.log (Q : ℝ) + Real.log x - 2)) + scsI1 h * (Real.log x - 1) + scsI0 h| ≤
        2400 * C_B * C_log * x ^ ((1 : ℝ) / 2 + 2 * δ) := by
      calc x * |δL| * |scsI2 h * ((Real.log x) ^ 2 - (2 * Real.log (Q : ℝ) + Real.log x - 2)) + scsI1 h * (Real.log x - 1) + scsI0 h|
          ≤ x * (4 / Real.sqrt x) * (600 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hδL hxpos.le) hf1 (abs_nonneg _) (by positivity)
        _ = 2400 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2 * Real.sqrt x := by rw [hx_div_sq]; ring
        _ ≤ 2400 * C_B * x ^ δ * (C_log * x ^ δ) * x ^ ((1 : ℝ) / 2) := by rw [Real.sqrt_eq_rpow]; gcongr
        _ = 2400 * C_B * C_log * x ^ ((1 : ℝ) / 2 + 2 * δ) := by
            have hexp : x ^ δ * x ^ δ * x ^ ((1 : ℝ) / 2) = x ^ ((1 : ℝ) / 2 + 2 * δ) := by
              rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
            rw [← hexp]; ring
    have ht2 : |δQ| * |scsI2 h * (4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2) + scsI1 h * (2 * Real.log (Q : ℝ) - 1) + scsI0 h| ≤
        1200 * C_B * C_log * x ^ ((1 : ℝ) / 2 + 2 * δ) := by
      calc |δQ| * |scsI2 h * (4 * (Real.log (Q : ℝ)) ^ 2 - 4 * Real.log (Q : ℝ) + 2) + scsI1 h * (2 * Real.log (Q : ℝ) - 1) + scsI0 h|
          ≤ (2 * Real.sqrt x) * (600 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2) :=
            mul_le_mul hδQ hf2 (abs_nonneg _) (by positivity)
        _ = 1200 * C_B * (h : ℝ) ^ δ * (1 + Real.log x) ^ 2 * Real.sqrt x := by ring
        _ ≤ 1200 * C_B * x ^ δ * (C_log * x ^ δ) * x ^ ((1 : ℝ) / 2) := by rw [Real.sqrt_eq_rpow]; gcongr
        _ = 1200 * C_B * C_log * x ^ ((1 : ℝ) / 2 + 2 * δ) := by
            have hexp : x ^ δ * x ^ δ * x ^ ((1 : ℝ) / 2) = x ^ ((1 : ℝ) / 2 + 2 * δ) := by
              rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
            rw [← hexp]; ring
    have hnn_t : 0 ≤ C_B * C_log * x ^ ((1 : ℝ) / 2 + 2 * δ) := by positivity
    linarith only [ht1, ht2, hnn_t]
  -- Final triangle inequality combining all 5 errors (`≤ C_tot * x^(8/9 + ε)`)!
  have hsum_split : (∑ q ∈ Finset.Icc 1 Q, (2 * scsMainAP x q h - scsMainAP ((q * Q : ℕ) : ℝ) q h)) =
      2 * (∑ q ∈ Finset.Icc 1 Q, scsMainAP x q h) - ∑ q ∈ Finset.Icc 1 Q, scsMainAP ((q * Q : ℕ) : ℝ) q h := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_split]
  set S1 := ∑ q ∈ Finset.Icc 1 Q, scsMainAP x q h
  set S2 := ∑ q ∈ Finset.Icc 1 Q, scsMainAP ((q * Q : ℕ) : ℝ) q h
  set P1 := ∑ q ∈ Finset.Icc 1 Q, P_ap x q
  set P2 := ∑ q ∈ Finset.Icc 1 Q, P_ap ((q * Q : ℕ) : ℝ) q
  set Tgt := x * (scsC3 h * (Real.log x) ^ 3 + scsC2 h * (Real.log x) ^ 2 + scsC1 h * Real.log x + scsC0 h)
  have hrew : (2 * S1 - S2) - Tgt =
      2 * (S1 - P1) - (S2 - P2) + (2 * P1 - M_1) - (P2 - M_2) + ((M_1 - M_2) - Tgt) := by ring
  rw [hrew]
  have htri5 : ∀ a b c d e : ℝ, |a - b + c - d + e| ≤ |a| + |b| + |c| + |d| + |e| := fun a b c d e => by
    linarith only [abs_add_le (a - b + c - d) e, abs_sub (a - b + c) d, abs_add_le (a - b) c, abs_sub a b]
  have hδ_le : δ ≤ ε / 10 := min_le_left _ _
  have hδ_100 : δ ≤ 1 / 100 := min_le_right _ _
  have hx_e1 : x ^ ((2 : ℝ) / 3 + 3 * δ) ≤ x ^ ((8 : ℝ) / 9 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ_le, hδ_100, hε])
  have hx_e2 : x ^ ((3 : ℝ) / 4 + 2 * δ) ≤ x ^ ((8 : ℝ) / 9 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ_le, hδ_100, hε])
  have hx_e3 : x ^ ((1 : ℝ) / 2 + 2 * δ) ≤ x ^ ((8 : ℝ) / 9 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hδ_le, hδ_100, hε])
  refine (htri5 _ _ _ _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb1 : 2 * |S1 - P1| ≤ 8 * C_ap * C_ew * C_g * C_log * x ^ ((8 : ℝ) / 9 + ε) := by
    calc 2 * |S1 - P1| ≤ 2 * (4 * C_ap * C_ew * C_g * C_log * x ^ ((2 : ℝ) / 3 + 3 * δ)) := by linarith only [hE_ap1]
      _ = 8 * C_ap * C_ew * C_g * C_log * x ^ ((2 : ℝ) / 3 + 3 * δ) := by ring
      _ ≤ 8 * C_ap * C_ew * C_g * C_log * x ^ ((8 : ℝ) / 9 + ε) := mul_le_mul_of_nonneg_left hx_e1 (by positivity)
  have hb2 : |S2 - P2| ≤ 4 * C_ap * C_ew * C_g * C_log * x ^ ((8 : ℝ) / 9 + ε) :=
    hE_ap2.trans (mul_le_mul_of_nonneg_left hx_e1 (by positivity))
  have hb3 : |2 * P1 - M_1| ≤ 72000 * C_B * C_log * x ^ ((8 : ℝ) / 9 + ε) :=
    hE_M1.trans (mul_le_mul_of_nonneg_left hx_e2 (by positivity))
  have hb4 : |P2 - M_2| ≤ 30000 * C_B * C_log * x ^ ((8 : ℝ) / 9 + ε) :=
    hE_M2.trans (mul_le_mul_of_nonneg_left hx_e2 (by positivity))
  have hb5 : |(M_1 - M_2) - Tgt| ≤ 20000 * C_B * C_log * x ^ ((8 : ℝ) / 9 + ε) :=
    hE_MQ.trans (mul_le_mul_of_nonneg_left hx_e3 (by positivity))
  have hnnX : 0 ≤ C_log * x ^ ((8 : ℝ) / 9 + ε) := by positivity
  have hcoef_le : 12 * C_ap * C_ew * C_g + 122000 * C_B ≤ 100000000 * (C_ap * C_ew * C_g + C_B + 1) := by
    have hprod_pos : 0 < C_ap * C_ew * C_g := by positivity
    linarith only [hprod_pos, hCB_pos]
  have htot : (12 * C_ap * C_ew * C_g + 122000 * C_B) * (C_log * x ^ ((8 : ℝ) / 9 + ε)) ≤ C_tot * x ^ ((8 : ℝ) / 9 + ε) := by
    calc _ ≤ (100000000 * (C_ap * C_ew * C_g + C_B + 1)) * (C_log * x ^ ((8 : ℝ) / 9 + ε)) :=
          mul_le_mul_of_nonneg_right hcoef_le hnnX
      _ = C_tot * x ^ ((8 : ℝ) / 9 + ε) := by dsimp only [C_tot]; ring
  have hsum5 :
      8 * C_ap * C_ew * C_g * C_log * x ^ ((8 : ℝ) / 9 + ε) +
      4 * C_ap * C_ew * C_g * C_log * x ^ ((8 : ℝ) / 9 + ε) +
      72000 * C_B * C_log * x ^ ((8 : ℝ) / 9 + ε) +
      30000 * C_B * C_log * x ^ ((8 : ℝ) / 9 + ε) +
      20000 * C_B * C_log * x ^ ((8 : ℝ) / 9 + ε) =
      (12 * C_ap * C_ew * C_g + 122000 * C_B) * (C_log * x ^ ((8 : ℝ) / 9 + ε)) := by ring
  linarith only [hb1, hb2, hb3, hb4, hb5, hsum5, htot]

end Bfi47Scs

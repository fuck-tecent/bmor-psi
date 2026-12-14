import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Farey
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalUpperBound

namespace LargeBaseDigits
noncomputable section
open Finset Filter Maynard2019PrimesMissingDecimalDigit
open scoped Classical

/- Adapted from helixnow, Apache-2.0, goldbach-proofs ed105857729e11b563f6f2424f40f6352bbed63d,
   DecimalDigitalFourier and DecimalTypeI. The base, digit interval, error threshold
   and normalization vary here. -/

lemma Fourier_as_sum (b m k : ℕ) (x : ℝ) :
    fourier b m k x = ∑ n ∈ digits b m k, e (n*x) := by
  unfold fourier
  simp only [phase_eq,e_mul_nat]

lemma Fourier_at_zero {b m : ℕ} (hb : 1 < b) (hm : 2 ≤ m) (hmq : m ≤ b) (k : ℕ) :
    fourier b m k 0 = (m : ℂ)^k := by
  simp [Fourier_as_sum,e_zero,digit_count (by omega : 0 < b) (by omega : 0 < m) hmq]

theorem card_digits_mod_fourier {base m k q : ℕ} (hq : 0 < q) (b : ℤ) :
    (((digits base m k).filter (fun (n : ℕ) => (q : ℤ) ∣ ((n : ℤ) - b))).card : ℂ) =
      (1 / (q : ℂ)) *
        ∑ r ∈ Finset.range q, e (-b * (r : ℝ) / (q : ℝ)) * fourier base m k ((r : ℝ) / (q : ℝ)) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : ∑ r ∈ Finset.range q, e (-b * (r : ℝ) / (q : ℝ)) * fourier base m k ((r : ℝ) / (q : ℝ)) =
      ∑ n ∈ digits base m k, ∑ r ∈ Finset.range q, e ((((n : ℤ) - b : ℤ) : ℝ) * (r : ℝ) / (q : ℝ)) := by
    simp only [Fourier_as_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun r _ => ?_))
    rw [← e_add]
    congr 1
    push_cast
    ring
  rw [h1]
  have h2 : ∑ n ∈ digits base m k,
        ∑ r ∈ Finset.range q, e ((((n : ℤ) - b : ℤ) : ℝ) * (r : ℝ) / (q : ℝ)) =
      ∑ n ∈ digits base m k, if (q : ℤ) ∣ ((n : ℤ) - b) then (q : ℂ) else 0 :=
    Finset.sum_congr rfl (fun n _ => sum_e_div_eq_ite hq ((n : ℤ) - b))
  rw [h2, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  field_simp [hqC]

noncomputable def disc (base m k d : ℕ) (b : ℤ) : ℝ :=
  |(((digits base m k).filter (fun n : ℕ => (d : ℤ) ∣ ((n : ℤ) - b))).card : ℝ) -
    (m : ℝ) ^ k / (d : ℝ)|

/-- Fourier upper bound on `disc base m k d b` for any `d ≥ 1`. -/
lemma disc_le {base m k d : ℕ} (hb : 1 < base) (hm : 2 ≤ m) (hmq : m ≤ base) (hd : 0 < d) (b : ℤ) :
    disc base m k d b ≤
      ((m : ℝ) ^ k / (d : ℝ)) * ∑ r ∈ Finset.Ioo 0 d, F base m k ((r : ℝ) / (d : ℝ)) := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hf := card_digits_mod_fourier (base := base) (m := m) (k := k) hd b
  have hsplit : Finset.range d = insert 0 (Finset.Ioo 0 d) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hsplit, Finset.sum_insert (by simp)] at hf
  have h0 : e (-b * ((0 : ℕ) : ℝ) / (d : ℝ)) * fourier base m k (((0 : ℕ) : ℝ) / (d : ℝ)) =
      ((m : ℂ) ^ k) := by
    simp only [Nat.cast_zero, mul_zero, zero_div, e_zero, one_mul, Fourier_at_zero hb hm hmq k]
  rw [h0, mul_add] at hf
  set diffR : ℝ :=
    (((digits base m k).filter (fun n : ℕ => (d : ℤ) ∣ ((n : ℤ) - b))).card : ℝ) -
      (m : ℝ) ^ k / (d : ℝ)
  have hdiff : (diffR : ℂ) =
      (1 / (d : ℂ)) *
        ∑ r ∈ Finset.Ioo 0 d, e (-b * (r : ℝ) / (d : ℝ)) * fourier base m k ((r : ℝ) / (d : ℝ)) := by
    simp only [diffR, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast]
    linear_combination hf
  unfold disc
  change |diffR| ≤ _
  have hnorm_eq : |diffR| = ‖(diffR : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hdiff, norm_mul, one_div, norm_inv, Complex.norm_natCast]
  calc (d : ℝ)⁻¹ *
        ‖∑ r ∈ Finset.Ioo 0 d,
            e (-b * (r : ℝ) / (d : ℝ)) * fourier base m k ((r : ℝ) / (d : ℝ))‖
      ≤ (d : ℝ)⁻¹ *
          ∑ r ∈ Finset.Ioo 0 d,
            ‖e (-b * (r : ℝ) / (d : ℝ)) * fourier base m k ((r : ℝ) / (d : ℝ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = (d : ℝ)⁻¹ * ∑ r ∈ Finset.Ioo 0 d, (m : ℝ) ^ k * F base m k ((r : ℝ) / (d : ℝ)) := by
        congr 1
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [norm_mul, norm_e, one_mul]
        unfold F
        have h9pos : (0 : ℝ) < (m : ℝ) ^ k := by positivity
        field_simp [h9pos.ne']
    _ = ((m : ℝ) ^ k / (d : ℝ)) * ∑ r ∈ Finset.Ioo 0 d, F base m k ((r : ℝ) / (d : ℝ)) := by
        rw [← Finset.mul_sum]; ring


theorem disc_sum {base m k D : ℕ} (hb : 1 < base) (hm : 2 ≤ m)
    (hmq : m ≤ base) (hD1 : 1 ≤ D) (b : ℕ → ℤ) :
    ∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime base), disc base m k d (b d) ≤
      (m:ℝ)^k * ((Real.log D + 1) * ∑ q ∈ (Ioc 1 D).filter (fun q => q.Coprime base),
        (1/(q:ℝ)) * fareyMass base m k q) := by
  let g : ℕ → ℝ := fun q =>
    ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
      F base m k ((a : ℝ) / (q : ℝ))
  have hg_nonneg : ∀ q, 0 ≤ g q := fun q =>
    Finset.sum_nonneg (fun a _ => F_nonneg base m k _)
  have h1 :
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d base),
        disc base m k d (b d) ≤
      (m : ℝ) ^ k *
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d base),
          (1 / (d : ℝ)) * ∑ q ∈ d.divisors.filter (fun q => 1 < q), g q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun d hd => ?_)
    have hd_pos : 0 < d := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      omega
    have hstep := disc_le (k := k) hb hm hmq hd_pos (b d)
    rw [sum_Ioo_div_eq_sum_divisors_coprime hd_pos] at hstep
    simpa [g, div_eq_mul_inv, mul_assoc] using hstep
  have hswap :
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d base),
        (1 / (d : ℝ)) * ∑ q ∈ d.divisors.filter (fun q => 1 < q), g q ≤
      (Real.log (D : ℝ) + 1) *
        ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q base), (1 / (q : ℝ)) * g q := by
    have hrew :
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d base),
          (1 / (d : ℝ)) * ∑ q ∈ d.divisors.filter (fun q => 1 < q), g q =
        ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q base),
          (∑ d ∈ ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d base)).filter (fun d => q ∣ d),
            (1 / (d : ℝ))) * g q := by
      simp_rw [Finset.mul_sum]
      trans ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d base),
          ∑ q ∈ (Finset.Ioc 1 D).filter (fun q => Nat.Coprime q base),
            if q ∣ d then (1 / (d : ℝ)) * g q else 0
      · refine Finset.sum_congr rfl (fun d hd => ?_)
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext q
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hq1⟩
          refine ⟨⟨⟨hq1, le_trans (Nat.le_of_dvd (by omega) hdvd) hd.1.2⟩, ?_⟩, hdvd⟩
          exact hd.2.coprime_dvd_left hdvd
        · rintro ⟨⟨⟨hq1, _⟩, _⟩, hdvd⟩
          exact ⟨⟨hdvd, by omega⟩, hq1⟩
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_mul]
    rw [hrew, Finset.mul_sum]
    refine Finset.sum_le_sum (fun q hq => ?_)
    have hq_pos : 0 < q := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      omega
    have hmult :
        ∑ d ∈ ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d base)).filter (fun d => q ∣ d),
          (1 / (d : ℝ)) ≤ (Real.log (D : ℝ) + 1) * (1 / (q : ℝ)) := by
      have hsub :
          ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d base)).filter (fun d => q ∣ d) ⊆
          (Finset.Icc 1 D).image (fun m => q * m) := by
        intro d hd
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd
        rcases hd.2 with ⟨m, rfl⟩
        have hm1 : 1 ≤ m := by nlinarith
        have hmD : m ≤ D := by nlinarith
        exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmD⟩, rfl⟩
      calc ∑ d ∈ ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d base)).filter (fun d => q ∣ d),
            (1 / (d : ℝ))
          ≤ ∑ d ∈ (Finset.Icc 1 D).image (fun m => q * m), (1 / (d : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = ∑ m ∈ Finset.Icc 1 D, (1 / ((q * m : ℕ) : ℝ)) := by
            rw [Finset.sum_image]
            intro m₁ _ m₂ _ heq
            exact Nat.eq_of_mul_eq_mul_left hq_pos heq
        _ = (∑ m ∈ Finset.Icc 1 D, (1 / (m : ℝ))) * (1 / (q : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun m _ => ?_)
            push_cast; ring
        _ ≤ (Real.log (D : ℝ) + 1) * (1 / (q : ℝ)) :=
            mul_le_mul_of_nonneg_right (harmonic_sum_le_log_add_one hD1) (by positivity)
    calc (∑ d ∈ ((Finset.Icc 1 D).filter (fun d => Nat.Coprime d base)).filter (fun d => q ∣ d),
            (1 / (d : ℝ))) * g q
        ≤ ((Real.log (D : ℝ) + 1) * (1 / (q : ℝ))) * g q :=
          mul_le_mul_of_nonneg_right hmult (hg_nonneg q)
      _ = (Real.log (D : ℝ) + 1) * ((1 / (q : ℝ)) * g q) := by ring
  exact h1.trans (mul_le_mul_of_nonneg_left hswap (by positivity))

lemma log_level {q D k : ℕ} (hq : 1 < q) (hd : 1 ≤ D)
    (hsize : (D:ℝ) ≤ ((q:ℝ)^k)^((2:ℝ)/3)) (hk : Real.log q + 1 ≤ k) (hk' : 1 ≤ k) :
    Real.log D + 1 ≤ (k:ℝ)^2 := by
  have hX : (1:ℝ) ≤ (q:ℝ)^k := one_le_pow₀ (by exact_mod_cast hq.le)
  have hl := Real.log_le_log (by positivity : (0:ℝ)<D) (hsize.trans
    ((Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (2:ℝ)/3 ≤ 1)).trans_eq (Real.rpow_one _)))
  rw [Real.log_pow] at hl
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk'
  nlinarith

theorem typeI {q m : ℕ} (hb : MassBound q m (36/125)) (hm : 2 ≤ m) (hmq : m ≤ q)
    (A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ D : ℕ, 1 ≤ D → (D:ℝ) ≤ ((q:ℝ)^k)^((2:ℝ)/3) →
    ∀ b : ℕ → ℤ, ∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime q), disc q m k d (b d) ≤
      (m:ℝ)^k/(k:ℝ)^A := by
  filter_upwards [farey_decay hb hm hmq (A+2), eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (Real.log q+1))]
    with k hd hk hlog D hD hsize b
  let S := (Ioc 1 D).filter (fun d => d.Coprime q)
  have hS (d) (h : d ∈ S) : 1 ≤ d ∧ (d:ℝ) ≤ ((q:ℝ)^k)^((2:ℝ)/3) ∧ d.Coprime q := by
    obtain ⟨hi,hc⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact ⟨hl.le,(Nat.cast_le.mpr hu).trans hsize,hc⟩
  have hw : ∑ d ∈ S, 1/(d:ℝ) * fareyMass q m k d ≤ 1/(k:ℝ)^(A+2) := by
    apply le_trans _ (hd S hS)
    refine sum_le_sum fun d h => mul_le_mul_of_nonneg_right ?_ (fareyMass_nonneg _ _ _ _)
    exact div_le_div_of_nonneg_right (Real.one_le_rpow (by exact_mod_cast (hS d h).1)
      (by norm_num)) (by positivity)
  have hlu := log_level hb.base hD hsize hlog hk
  apply (disc_sum hb.base hm hmq hD b).trans
  calc
    _ ≤ (m:ℝ)^k * ((k:ℝ)^2 * (1/(k:ℝ)^(A+2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hlu hw
        (sum_nonneg fun _ _ => mul_nonneg (by positivity) (fareyMass_nonneg _ _ _ _))
        (by positivity)) (by positivity)
    _ = _ := by rw [pow_add]; field_simp


-- Selberg transfer adapted from DecimalUpperBound in the same revision.
-- The radix is free, and the weighted Farey error is provided by farey_decay.
set_option maxHeartbeats 800000 in
lemma selberg_discrepancy {base m k D : ℕ} (hb : 1 < base) (hm : 2 ≤ m) (hmq : m ≤ base)
    (hD1 : 1 ≤ D) (hk : 1 ≤ k) (hlogD : Real.log D + 1 ≤ (k:ℝ)^2)
    (hc : bigThreeConst200 ≤ (k:ℝ))
    (hdec : ∑ d ∈ (Ioc 1 (D^2)).filter (fun d => Squarefree d ∧ d.Coprime base),
      fareyTerm base m k d ≤ 1/(k:ℝ)^8) :
    ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D,
      disc base m k (Nat.lcm d₁ d₂) 0 ≤ (m:ℝ)^k / (k:ℝ) := by
  let g : ℕ → ℝ := fun q =>
    ∑ a ∈ (Finset.Ioo 0 q).filter (fun a => Nat.Coprime a q),
      F base m k ((a : ℝ) / (q : ℝ))
  have hg_nn : ∀ q, 0 ≤ g q := fun q =>
    Finset.sum_nonneg fun _ _ => F_nonneg base m k _
  have hstep1 :
      ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D,
        disc base m k (Nat.lcm d₁ d₂) 0 ≤
      (m : ℝ) ^ k *
        ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D,
          (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
            ∑ q ∈ (Nat.lcm d₁ d₂).divisors.filter (fun q => 1 < q), g q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d₁ hd₁ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d₂ hd₂ => ?_
    have hd1p := (mem_selbergSet.mp hd₁).1
    have hd2p := (mem_selbergSet.mp hd₂).1
    have hlcm_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd1p hd2p
    have htd := disc_le (k := k) hb hm hmq hlcm_pos 0
    rw [sum_Ioo_div_eq_sum_divisors_coprime hlcm_pos] at htd
    simpa [g, div_eq_mul_inv, mul_assoc] using htd
  -- Swap sum over `q ∈ Ioc 1 (D^2)` coprime to `base` and squarefree.
  let Qset := (Finset.Ioc 1 (D ^ 2)).filter (fun q => Squarefree q ∧ Nat.Coprime q base)
  have hswap :
      ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D,
        (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
          ∑ q ∈ (Nat.lcm d₁ d₂).divisors.filter (fun q => 1 < q), g q =
      ∑ q ∈ Qset,
        (∑ d₁ ∈ selbergSet base D,
          ∑ d₂ ∈ (selbergSet base D).filter (fun d₂ => q ∣ Nat.lcm d₁ d₂),
            (1 : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q := by
    have hinner : ∀ d₁ ∈ selbergSet base D, ∀ d₂ ∈ selbergSet base D,
        (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
          ∑ q ∈ (Nat.lcm d₁ d₂).divisors.filter (fun q => 1 < q), g q =
        ∑ q ∈ Qset, if q ∣ Nat.lcm d₁ d₂ then (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q else 0 := by
      intro d₁ hd₁ d₂ hd₂
      rcases mem_selbergSet.mp hd₁ with ⟨h1p, h1D, hsq1, hcop1⟩
      rcases mem_selbergSet.mp hd₂ with ⟨h2p, h2D, hsq2, hcop2⟩
      have hlcm_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos h1p h2p
      have hlcm_le : Nat.lcm d₁ d₂ ≤ D ^ 2 := by
        have h1 : Nat.lcm d₁ d₂ ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos h1p h2p) (Nat.lcm_dvd_mul d₁ d₂)
        nlinarith
      have hlcm_sq : Squarefree (Nat.lcm d₁ d₂) := by
        have hmul_div : Nat.lcm d₁ d₂ ∣ d₁ * (d₂ / Nat.gcd d₁ d₂) := by
          have h1 : Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
          have h2 : Nat.gcd d₁ d₂ * (d₁ * (d₂ / Nat.gcd d₁ d₂)) = d₁ * d₂ := by
            have := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
            calc Nat.gcd d₁ d₂ * (d₁ * (d₂ / Nat.gcd d₁ d₂))
                = d₁ * (Nat.gcd d₁ d₂ * (d₂ / Nat.gcd d₁ d₂)) := by ring
              _ = d₁ * d₂ := by rw [this]
          have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ h1p
          have heq := Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans h2.symm)
          exact heq ▸ dvd_refl _
        have hcop_d1_u : Nat.Coprime d₁ (d₂ / Nat.gcd d₁ d₂) := by
          have hgu : Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) = d₁ :=
            Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)
          have hgv : Nat.gcd d₁ d₂ * (d₂ / Nat.gcd d₁ d₂) = d₂ :=
            Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
          have hcop_gv : Nat.Coprime (Nat.gcd d₁ d₂) (d₂ / Nat.gcd d₁ d₂) :=
            (Nat.squarefree_mul_iff.mp (hgv.symm ▸ hsq2)).1
          have hcop_uv : Nat.Coprime (d₁ / Nat.gcd d₁ d₂) (d₂ / Nat.gcd d₁ d₂) :=
            Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left d₂ h1p)
          have hcop_prod : Nat.Coprime (Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂)) (d₂ / Nat.gcd d₁ d₂) :=
            hcop_gv.mul_left hcop_uv
          rwa [hgu] at hcop_prod
        have hsq_u : Squarefree (d₂ / Nat.gcd d₁ d₂) :=
          hsq2.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d₁ d₂))
        exact (Nat.squarefree_mul_iff.mpr ⟨hcop_d1_u, hsq1, hsq_u⟩).squarefree_of_dvd hmul_div
      have hlcm_cop : Nat.Coprime (Nat.lcm d₁ d₂) base :=
        (hcop1.mul_left hcop2).coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂)
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext q
      simp only [Qset, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hq1⟩
        exact ⟨⟨⟨hq1, le_trans (Nat.le_of_dvd hlcm_pos hdvd) hlcm_le⟩,
          hlcm_sq.squarefree_of_dvd hdvd, hlcm_cop.coprime_dvd_left hdvd⟩, hdvd⟩
      · rintro ⟨⟨⟨hq1, _⟩, _, _⟩, hdvd⟩
        exact ⟨⟨hdvd, hlcm_pos.ne'⟩, hq1⟩
    calc ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D,
          (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) *
            ∑ q ∈ (Nat.lcm d₁ d₂).divisors.filter (fun q => 1 < q), g q
        = ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D, ∑ q ∈ Qset,
            if q ∣ Nat.lcm d₁ d₂ then (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q else 0 :=
          Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hinner d₁ hd₁ d₂ hd₂
      _ = ∑ q ∈ Qset, ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D,
            if q ∣ Nat.lcm d₁ d₂ then (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q else 0 := by
          rw [Finset.sum_comm]
          trans ∑ d₁ ∈ selbergSet base D, ∑ q ∈ Qset, ∑ d₂ ∈ selbergSet base D,
              if q ∣ Nat.lcm d₁ d₂ then (1 / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q else 0
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ q ∈ Qset,
            (∑ d₁ ∈ selbergSet base D,
              ∑ d₂ ∈ (selbergSet base D).filter (fun d₂ => q ∣ Nat.lcm d₁ d₂),
                (1 : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.sum_mul, Finset.sum_filter]

  have hQ : (∑ q ∈ Qset,
      (∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ (selbergSet base D).filter (fun d₂ => q ∣ Nat.lcm d₁ d₂),
        (1 : ℝ) / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) * g q) ≤
      (k:ℝ)^7 * (∑ d ∈ Qset, fareyTerm base m k d) := by
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hi,hqsf,_⟩ := mem_filter.mp hq
    have hq1 : 1 ≤ q := (mem_Ioc.mp hi).1.le
    have hqp : (0:ℝ)<q := by positivity
    have hlcm := sum_inv_lcm_dvd_le (q:=base) hD1 hq1 hqsf
    have h3 := three_pow_primeFactors_le_rpow200 hq1
    have h3' := h3.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    have hB := pow_le_pow_left₀ (by linarith [Real.log_natCast_nonneg D] :
      0 ≤ Real.log D + 1) hlogD 3
    have hmul := mul_le_mul (div_le_div_of_nonneg_right h3' hqp.le) hB
      (by have := Real.log_natCast_nonneg D; positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right (hlcm.trans hmul) (hg_nn q)).trans_eq (by
      change _ = (k:ℝ)^7 * ((q:ℝ)^((1:ℝ)/200) / q * g q)
      ring)
  apply hstep1.trans
  rw [hswap]
  have hsum := hQ.trans (mul_le_mul_of_nonneg_left hdec (by positivity))
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (m:ℝ)^k)).trans_eq
  field_simp

set_option maxHeartbeats 800000 in
lemma selberg_count {base m k D : ℕ} (hD1 : 1 ≤ D) (hD2_le : (D:ℝ)^2 ≤ (m:ℝ)^k/k)
    (hmain_le : (m:ℝ)^k / selbergG base D ≤ (16*base)*(m:ℝ)^k / k)
    (hdisc_le : ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D,
      disc base m k (Nat.lcm d₁ d₂) 0 ≤ (m:ℝ)^k / k) :
    (((digits base m k).filter Nat.Prime).card:ℝ) ≤ (16*base+3)*(m:ℝ)^k/k := by
  have hD_le : (D:ℝ) ≤ (m:ℝ)^k/k := by
    have hd : (1:ℝ) ≤ D := by exact_mod_cast hD1
    nlinarith
  -- Split primes into `p ≤ D` and `p > D`.
  let A : Finset ℕ := (digits base m k).erase 0
  have hA_pos : ∀ n ∈ A, 1 ≤ n := by
    intro n hn
    have hne : n ≠ 0 := (Finset.mem_erase.mp hn).1
    omega
  have hsplit_primes :
      (((digits base m k).filter Nat.Prime).card : ℝ) ≤
      (D : ℝ) + (((A.filter (fun p => p.Prime ∧ D < p)).card : ℝ)) := by
    have hsub : (digits base m k).filter Nat.Prime ⊆
        Finset.Icc 1 D ∪ A.filter (fun p => p.Prime ∧ D < p) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, A, Finset.mem_erase] at hp ⊢
      by_cases hle : p ≤ D
      · exact Or.inl ⟨hp.2.one_le, hle⟩
      · exact Or.inr ⟨⟨hp.2.ne_zero, hp.1⟩, hp.2, by omega⟩
    have hcard := Finset.card_le_card hsub
    have hunion := Finset.card_union_le (Finset.Icc 1 D) (A.filter (fun p => p.Prime ∧ D < p))
    have hIcc : (Finset.Icc 1 D).card = D := by simp
    have hnat : ((digits base m k).filter Nat.Prime).card ≤
        D + (A.filter (fun p => p.Prime ∧ D < p)).card := by omega
    exact_mod_cast hnat
  -- Apply Selberg sieve to `A`.
  have hselb := selberg_prime_upper_bound (q := base) hD1 A hA_pos
  -- Rewrite the Selberg quadratic form as Main Term + Error Term.
  have hquad_split :
      ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D,
        selbergWeight base D d₁ * selbergWeight base D d₂ *
          (((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) ≤
      (m : ℝ) ^ k / selbergG base D +
      ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D,
        (1 + disc base m k (Nat.lcm d₁ d₂) 0) := by
    have hmain := selberg_main_term_eq (q := base) hD1
    have hdiff :
        (∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D,
          selbergWeight base D d₁ * selbergWeight base D d₂ *
            (((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ))) -
        (m : ℝ) ^ k / selbergG base D =
        ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D,
          selbergWeight base D d₁ * selbergWeight base D d₂ *
            ((((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
              (m : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by
      have h9 : (m : ℝ) ^ k / selbergG base D =
          ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D,
            selbergWeight base D d₁ * selbergWeight base D d₂ *
              ((m : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by
        rw [show (m : ℝ) ^ k / selbergG base D = (m : ℝ) ^ k * (1 / selbergG base D) by ring,
          ← hmain, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ _ => by ring
      rw [h9, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d₂ _ => by ring
    have herr_le :
        ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D,
          selbergWeight base D d₁ * selbergWeight base D d₂ *
            ((((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
              (m : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) ≤
        ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D,
          (1 + disc base m k (Nat.lcm d₁ d₂) 0) := by
      refine Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => ?_
      have hw1 : |selbergWeight base D d₁| ≤ 1 := abs_selbergWeight_le_one hD1 d₁
      have hw2 : |selbergWeight base D d₂| ≤ 1 := abs_selbergWeight_le_one hD1 d₂
      have hw12 : |selbergWeight base D d₁ * selbergWeight base D d₂| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (selbergWeight base D d₁), abs_nonneg (selbergWeight base D d₂)]
      have hcard_diff :
          |(((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
            (((digits base m k).filter (fun n : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ ((n : ℤ) - 0))).card : ℝ)| ≤ 1 := by
        have hfilt_eq :
            (digits base m k).filter (fun n : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ ((n : ℤ) - 0)) =
            (digits base m k).filter (fun n => Nat.lcm d₁ d₂ ∣ n) := by
          ext n; simp [Int.natCast_dvd_natCast]
        rw [hfilt_eq]
        have hA_eq : A.filter (fun n => Nat.lcm d₁ d₂ ∣ n) =
            ((digits base m k).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).erase 0 := by
          ext n; simp only [A, Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hA_eq]
        by_cases h0 : 0 ∈ (digits base m k).filter (fun n => Nat.lcm d₁ d₂ ∣ n)
        · rw [Finset.card_erase_of_mem h0]
          have hpos : 1 ≤ ((digits base m k).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card :=
            Finset.card_pos.mpr ⟨0, h0⟩
          rw [Nat.cast_sub hpos, Nat.cast_one]
          norm_num
        · rw [Finset.erase_eq_of_notMem h0]; norm_num
      have htri :
          |(((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
            (m : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)| ≤
          1 + disc base m k (Nat.lcm d₁ d₂) 0 := by
        dsimp [disc]
        have h := abs_add_le
          ((((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
            (((digits base m k).filter (fun n : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ ((n : ℤ) - 0))).card : ℝ))
          ((((digits base m k).filter (fun n : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ ((n : ℤ) - 0))).card : ℝ) -
            (m : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ))
        have hsum_eq :
            ((((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
              (((digits base m k).filter (fun n : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ ((n : ℤ) - 0))).card : ℝ)) +
            ((((digits base m k).filter (fun n : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ ((n : ℤ) - 0))).card : ℝ) -
              (m : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) =
            (((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
              (m : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ) := by ring
        rw [← hsum_eq]
        linarith [h, hcard_diff]
      calc selbergWeight base D d₁ * selbergWeight base D d₂ *
              ((((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
                (m : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ))
          ≤ |selbergWeight base D d₁ * selbergWeight base D d₂ *
              ((((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
                (m : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ))| := le_abs_self _
        _ = |selbergWeight base D d₁ * selbergWeight base D d₂| *
              |(((A.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) -
                (m : ℝ) ^ k / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)| := abs_mul _ _
        _ ≤ 1 * (1 + disc base m k (Nat.lcm d₁ d₂) 0) :=
            mul_le_mul hw12 htri (abs_nonneg _) (by positivity)
        _ = 1 + disc base m k (Nat.lcm d₁ d₂) 0 := one_mul _
    linarith
  have hones_le :
      (∑ _d₁ ∈ selbergSet base D, ∑ _d₂ ∈ selbergSet base D, (1 : ℝ)) ≤ (m : ℝ) ^ k / (k : ℝ) := by
    have hcardS : ((selbergSet base D).card : ℝ) ≤ (D : ℝ) := by
      have h1 : (selbergSet base D).card ≤ (Finset.Icc 1 D).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (Finset.Icc 1 D).card = D := by simp
      exact_mod_cast (h2 ▸ h1)
    have heq : (∑ _d₁ ∈ selbergSet base D, ∑ _d₂ ∈ selbergSet base D, (1 : ℝ)) =
        ((selbergSet base D).card : ℝ) ^ 2 := by
      simp [sq]
    rw [heq]
    exact le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardS 2) hD2_le
  have hsum_err :
      ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D,
        (1 + disc base m k (Nat.lcm d₁ d₂) 0) ≤ 2 * (m : ℝ) ^ k / (k : ℝ) := by
    have hrew :
        ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D,
          (1 + disc base m k (Nat.lcm d₁ d₂) 0) =
        (∑ _d₁ ∈ selbergSet base D, ∑ _d₂ ∈ selbergSet base D, (1 : ℝ)) +
        ∑ d₁ ∈ selbergSet base D, ∑ d₂ ∈ selbergSet base D, disc base m k (Nat.lcm d₁ d₂) 0 := by
      simp_rw [Finset.sum_add_distrib]
    have h2 : (m : ℝ) ^ k / (k : ℝ) + (m : ℝ) ^ k / (k : ℝ) = 2 * (m : ℝ) ^ k / (k : ℝ) := by ring
    rw [hrew]
    linarith [hones_le, hdisc_le, h2]
  have he : (16*base+3)*(m:ℝ)^k/k = (16*base)*(m:ℝ)^k/k + (m:ℝ)^k/k + 2*(m:ℝ)^k/k := by ring
  rw [he]
  linarith only [hsplit_primes, hselb, hquad_split, hmain_le, hD_le, hsum_err]

lemma pow2_aux (n : ℕ) (h : 5 ≤ n) : 4*n+3 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; omega

lemma sieve_level {q m k : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (hk : 20 ≤ k)
    (hkq : 32 * Real.log q + 32 ≤ (k:ℝ)) :
    let D := 2^(k/4)
    (1:ℕ) ≤ D ∧ ((D^2:ℕ):ℝ) ≤ ((q:ℝ)^k)^((2:ℝ)/3) ∧
    (D:ℝ)^2 ≤ (m:ℝ)^k/k ∧
    (m:ℝ)^k / selbergG q D ≤ (16*q)*(m:ℝ)^k/k := by
  intro D
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by norm_num)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  have hq0 : (0:ℝ) < q := by positivity
  have hk0 : (0:ℝ) < k := by positivity
  have hD0 : (0:ℝ) < D := by positivity
  have hD_log : (k:ℝ)/16 ≤ Real.log ((D:ℝ)/q) := by
    rw [Real.log_div hD0.ne' hq0.ne']
    unfold D
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have hh : (k:ℝ) ≤ 4*((↑(k/4:ℕ)):ℝ)+3 := by exact_mod_cast (by omega : k ≤ 4*(k/4)+3)
    have hlog : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (k/4:ℕ))]
  have hqd : q ≤ D := by
    have h := (Real.log_pos_iff (by positivity : 0 ≤ (D:ℝ)/q)).mp
      (lt_of_lt_of_le (by positivity) hD_log)
    exact_mod_cast ((one_lt_div hq0).mp h).le
  have he : (D:ℝ)^2 = (2:ℝ)^(k/4*2) := by unfold D; push_cast; rw [pow_mul]
  refine ⟨hD1,?_,?_,?_⟩
  · rw [Nat.cast_pow,he,← Real.rpow_natCast_mul (by positivity)]
    have hl : (↑(k/4*2:ℕ):ℝ) ≤ (k:ℝ)*(2/3) := by
      have h : (↑(k/4:ℕ):ℝ)*4 ≤ k := by exact_mod_cast (by omega : k/4*4 ≤ k)
      push_cast
      linarith
    have h1 := Real.rpow_le_rpow_of_exponent_le hq1 hl
    rw [Real.rpow_natCast] at h1
    exact (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq : (2:ℝ) ≤ q) _).trans h1
  · rw [le_div_iff₀ hk0, he]
    have h2 : k ≤ 2^(k/4) := le_trans (by omega : k ≤ 4*(k/4)+3) (pow2_aux _ (by omega))
    have hh : (2:ℕ)^(k/4*2)*k ≤ m^k := by
      apply (Nat.mul_le_mul_left _ h2).trans
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k/4*2+k/4 ≤ k)).trans
        (Nat.pow_le_pow_left hm _)
    exact_mod_cast hh
  · have h1 := (div_le_div_of_nonneg_right hD_log hq0.le).trans (selbergG_ge_log hq hqd)
    have hG : 0 < selbergG q D := lt_of_lt_of_le (by positivity) h1
    rw [div_le_div_iff₀ hG hk0]
    rw [div_le_iff₀ hq0] at h1
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (m:ℝ)^k)]

def primeGrid (q m k : ℕ) : ℝ := ((digits q m k).filter Nat.Prime).card

def upperFactor (q : ℕ) : ℝ := 16*(q:ℝ)+3

theorem upper_grid {q m : ℕ} (hb : MassBound q m (36/125)) (hm : 2 ≤ m) (hmq : m ≤ q) :
    ∀ᶠ k : ℕ in atTop, primeGrid q m k ≤ upperFactor q * (m:ℝ)^k / k := by
  have hn : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [farey_decay hb hm hmq 8, eventually_ge_atTop (20:ℕ),
    hn.eventually (eventually_ge_atTop bigThreeConst200),
    hn.eventually (eventually_ge_atTop (32*Real.log q+32))]
    with k hfar hk hc hqk
  let D := 2^(k/4)
  obtain ⟨h1,hsize,h2,h3⟩ := sieve_level hb.base hm hk hqk
  have hd : (D:ℝ) ≤ ((q:ℝ)^k)^((2:ℝ)/3) := by
    have he : D ≤ D^2 := Nat.le_self_pow (by decide) D
    exact le_trans (Nat.cast_le.mpr he) hsize
  have hl := log_level hb.base h1 hd (by linarith [Real.log_natCast_nonneg q]) (by omega)
  refine selberg_count h1 h2 h3 (selberg_discrepancy hb.base hm hmq h1 (by omega) hl hc ?_)
  apply hfar
  intro d h
  obtain ⟨hi,_,hdq⟩ := mem_filter.mp h
  obtain ⟨hd1,hd2⟩ := mem_Ioc.mp hi
  exact ⟨hd1.le,(Nat.cast_le.mpr hd2).trans hsize,hdq⟩

def primeCount (q m : ℕ) (x : ℝ) : ℝ :=
  letI := Classical.propDecidable
  ((Icc 2 ⌊x⌋₊).filter (fun p => p.Prime ∧ digitOK q m p)).card

lemma grid_bracket {q m k : ℕ} {x : ℝ} (hx : q^k ≤ ⌊x⌋₊) (hy : ⌊x⌋₊ < q^(k+1)) :
    primeGrid q m k ≤ primeCount q m x ∧ primeCount q m x ≤ primeGrid q m (k+1) := by
  unfold primeGrid primeCount
  constructor <;> apply Nat.cast_le.mpr <;> apply card_le_card
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    simp only [mem_filter,mem_Icc]
    exact ⟨⟨h2.two_le, (mem_range.mp h3).le.trans hx⟩,h2,h4⟩
  · intro p hp
    simp only [mem_filter,mem_Icc] at hp
    obtain ⟨h1,h2,h3⟩ := hp
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (lt_of_le_of_lt h1.2 hy),h3⟩,h2⟩

def dim (q m : ℕ) := Real.log (m:ℝ)/Real.log (q:ℝ)

lemma dim_scale {q m : ℕ} (hq : 1 < q) (hm : 0 < m) (k : ℕ) :
    ((q:ℝ)^k)^(dim q m) = (m:ℝ)^k := by
  have hl := Real.log_pos (show (1:ℝ) < q by exact_mod_cast hq)
  rw [scale_power _ (by positivity),Real.rpow_def_of_pos (by positivity : (0:ℝ)<q),
    dim, mul_div_cancel₀ _ hl.ne', Real.exp_log (by positivity)]

lemma scale_of_real {q T : ℕ} (hq : 1 < q) (_ht : 1 ≤ T) {x : ℝ} (hx : (q:ℝ)^T ≤ x) :
    ∃ k : ℕ, T ≤ k ∧ q^k ≤ ⌊x⌋₊ ∧ ⌊x⌋₊ < q^(k+1) ∧
      (q:ℝ)^k ≤ x ∧ x < (q:ℝ)^(k+1) := by
  have hq' : (1:ℝ)<q := by exact_mod_cast hq
  have h1 := (one_le_pow₀ hq'.le).trans hx
  obtain ⟨k,hl,hu⟩ := exists_nat_pow_near h1 hq'
  have hk := (pow_lt_pow_iff_right₀ hq').mp (hx.trans_lt hu)
  exact ⟨k,by omega,Nat.le_floor (by rwa [Nat.cast_pow]),
    (Nat.floor_lt (by linarith)).mpr (by rwa [Nat.cast_pow]),hl,hu⟩

def upperConst (q m : ℕ) := upperFactor q * m * Real.log q

theorem upper_all {q m : ℕ} (hb : MassBound q m (36/125)) (hm : 2 ≤ m) (hmq : m ≤ q) :
    ∃ X₀ : ℝ, (q:ℝ) ≤ X₀ ∧ ∀ x ≥ X₀, primeCount q m x ≤
      upperConst q m * x^(dim q m) / Real.log x := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (upper_grid hb hm hmq)
  have hq : (1:ℝ)<q := by exact_mod_cast hb.base
  have hq0 : (0:ℝ)<q := by linarith
  have hl := Real.log_pos hq
  have hd : 0 ≤ dim q m := div_nonneg (Real.log_natCast_nonneg _) hl.le
  have hqt : (q:ℝ) ≤ (q:ℝ)^(T+1) := le_self_pow₀ hq.le (by omega)
  refine ⟨(q:ℝ)^(T+1),hqt,?_⟩
  intro x hx
  obtain ⟨k,hk,h1,h2,h3,h4⟩ := scale_of_real hb.base (by omega) hx
  have hx1 := hq.trans_le (hqt.trans hx)
  have hx0 := zero_lt_one.trans hx1
  have hlx := Real.log_pos hx1
  have hp := Real.log_le_log hx0 h4.le
  rw [Real.log_pow] at hp
  have hh := Real.rpow_le_rpow (by positivity) h3 hd
  rw [dim_scale hb.base (by omega)] at hh
  have hmain := (grid_bracket (m:=m) h1 h2).2.trans (hT (k+1) (by omega))
  apply hmain.trans
  rw [div_le_div_iff₀ (by positivity) hlx]
  have hu : 0 ≤ upperFactor q := by unfold upperFactor; positivity
  calc
    _ ≤ upperFactor q * (x^(dim q m) * m) * ((↑(k+1:ℕ):ℝ)*Real.log q) := by
      rw [pow_succ]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity)) hu)
        hp hlx.le (by positivity)
    _ = _ := by unfold upperConst; ring

def GridLower (q m : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
    c*(m:ℝ)^k/k ≤ primeGrid q m k

lemma lower_all {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (hlower : GridLower q m) :
    ∃ c X₀ : ℝ, 0 < c ∧ (q:ℝ) ≤ X₀ ∧ ∀ x ≥ X₀,
      c*x^(dim q m)/Real.log x ≤ primeCount q m x := by
  obtain ⟨c,hc,hc'⟩ := hlower
  obtain ⟨T,hT⟩ := eventually_atTop.mp hc'
  have hq' : (1:ℝ)<q := by exact_mod_cast hq
  have hl := Real.log_pos hq'
  have hd : 0 ≤ dim q m := div_nonneg (Real.log_natCast_nonneg _) hl.le
  have hqt : (q:ℝ) ≤ (q:ℝ)^(T+1) := le_self_pow₀ hq'.le (by omega)
  refine ⟨c*Real.log q/m,(q:ℝ)^(T+1),by positivity,hqt,?_⟩
  intro x hx
  obtain ⟨k,hk,h1,h2,h3,h4⟩ := scale_of_real hq (by omega) hx
  have hx1 := hq'.trans_le (hqt.trans hx)
  have hx0 := zero_lt_one.trans hx1
  have hlx := Real.log_pos hx1
  have hk0 : 0 < k := by omega
  have hp := Real.log_le_log (by positivity : 0 < (q:ℝ)^k) h3
  rw [Real.log_pow] at hp
  have hh := Real.rpow_le_rpow hx0.le h4.le hd
  rw [dim_scale hq (by omega),pow_succ] at hh
  apply le_trans _ ((hT k (by omega)).trans (grid_bracket h1 h2).1)
  rw [div_le_div_iff₀ hlx (by positivity)]
  calc
    _ ≤ c*Real.log q/m*((m:ℝ)^k*m)*k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)
    _ = c*(m:ℝ)^k*(k*Real.log q) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

lemma lower_cutoff {q m : ℕ} (hq : 1 < q) (hm : ⌈(q:ℝ)^((57:ℝ)/80)⌉₊ ≤ m) :
    2 ≤ m := by
  have hq' : (1:ℝ)<q := by exact_mod_cast hq
  have h := (Real.one_lt_rpow hq' (by norm_num : (0:ℝ)<57/80)).trans_le (Nat.ceil_le.mp hm)
  exact_mod_cast h

def GridStatement : Prop :=
  ∃ q₀ : ℕ, 16 ≤ q₀ ∧ ∀ q m : ℕ, q₀ ≤ q →
    ⌈(q : ℝ) ^ ((57 : ℝ) / 80)⌉₊ ≤ m → m ≤ q → GridLower q m

theorem grid_from_lower {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m)
    {c T : ℝ} (hc : 0 < c) (hl : ∀ x ≥ T,
      c*x^(dim q m)/Real.log x ≤ primeCount q m x) : GridLower q m := by
  have hq' : (1:ℝ)<q := by exact_mod_cast hq
  have hlq := Real.log_pos hq'
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hq').eventually (eventually_ge_atTop T))
  refine ⟨c/(m*Real.log q),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (K+2)] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk : 0 < k := by omega
  have hlt : q^k < q^(k+1) := pow_lt_pow_right₀ hq (by omega)
  have hh := hl ((q:ℝ)^k) (hK k (by omega))
  rw [dim_scale hq (by omega),Real.log_pow] at hh
  have hf : ⌊(q:ℝ)^k⌋₊ = q^k := by rw [← Nat.cast_pow, Nat.floor_natCast]
  have he := (grid_bracket (m:=m) hf.ge (hf.trans_lt hlt)).2
  apply le_trans _ (hh.trans he)
  rw [pow_succ, Nat.cast_succ]
  field_simp
  nlinarith [show 0 < c*(m:ℝ)^k by positivity]

def PrimeStatement : Prop :=
  letI := Classical.propDecidable;
∃ q₀ : ℕ, 16 ≤ q₀ ∧
  ∀ (q m : ℕ),
    q₀ ≤ q →
    ⌈(q : ℝ) ^ ((57 : ℝ) / 80)⌉₊ ≤ m →
    m ≤ q →
    ∃ (c₁ c₂ X₀ : ℝ),
      0 < c₁ ∧ c₁ ≤ c₂ ∧ (q : ℝ) ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        (let cnt : ℝ :=
           ((((Finset.Icc 2 ⌊X⌋₊).filter
               (fun p : ℕ =>
                 p.Prime ∧
                 (∀ j : ℕ, q ^ j ≤ p → (p / (q ^ j)) % q < m))).card : ℝ));
         c₁ * (X ^ (Real.log (m : ℝ) / Real.log (q : ℝ))) / Real.log X ≤ cnt ∧
         cnt ≤ c₂ * (X ^ (Real.log (m : ℝ) / Real.log (q : ℝ))) / Real.log X)

theorem upper_unconditional :
    ∃ q₀ : ℕ, 16 ≤ q₀ ∧ ∀ q m : ℕ, q₀ ≤ q →
    ⌈(q : ℝ) ^ ((57 : ℝ) / 80)⌉₊ ≤ m → m ≤ q →
    ∃ X₀ : ℝ, (q:ℝ) ≤ X₀ ∧ ∀ x ≥ X₀,
      primeCount q m x ≤ upperConst q m * x^(dim q m) / Real.log x := by
  obtain ⟨t,ht,hh⟩ := fine_exists
  refine ⟨t,ht,fun q m hq hm hmq => ?_⟩
  have hf := (hh q m hq hm hmq).1
  exact upper_all hf.coarse (lower_cutoff hf.base hm) hmq

theorem grid_iff : PrimeStatement ↔ GridStatement := by
  constructor
  · intro h
    obtain ⟨t,ht,hh⟩ := h
    refine ⟨t,ht,?_⟩
    intro q m hq hm hmq
    have hq1 : 1 < q := by omega
    obtain ⟨c,_,T,hc,_,_,hb⟩ := hh q m hq hm hmq
    exact grid_from_lower hq1 (lower_cutoff hq1 hm) hc (T:=T) (fun x hx => (hb x hx).1)
  · rintro ⟨t,ht,hh⟩
    obtain ⟨u,_,hu⟩ := upper_unconditional
    refine ⟨max t u, ht.trans (le_max_left _ _),?_⟩
    intro q m hq hm hmq
    have hq1 : 1 < q := by omega
    obtain ⟨c,L,hc,hl,hlo⟩ := lower_all hq1 (lower_cutoff hq1 hm)
      (hh q m (by omega) hm hmq)
    obtain ⟨R,_,hhi⟩ := hu q m (by omega) hm hmq
    refine ⟨c,max c (upperConst q m),max L R,hc,le_max_left _ _,hl.trans (le_max_left _ _),?_⟩
    intro x hx
    have hx1 : 1 < x := lt_of_lt_of_le (by exact_mod_cast hq1 : (1:ℝ)<q)
      (hl.trans (le_of_max_le_left hx))
    refine ⟨hlo x (le_of_max_le_left hx),?_⟩
    exact (hhi x (le_of_max_le_right hx)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right c _) (by positivity)) (Real.log_pos hx1).le)

end
end LargeBaseDigits

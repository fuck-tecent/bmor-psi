import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Base

namespace Mr2016
noncomputable section
open Real Finset

private lemma blk7_ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma blk7_ee_zero : ee 0 = 1 := by
  unfold ee
  simp

private lemma blk7_ee_neg (x : ℝ) : ee (-x) = starRingEnd ℂ (ee x) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma blk7_ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma blk7_ee_mul_nat (x : ℝ) (j : ℕ) : ee (x * (j : ℝ)) = ee x ^ j := by
  unfold ee
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma blk7_ee_eq_one_iff (x : ℝ) : ee x = 1 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  unfold ee
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hx : (x : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ hpi
      calc
        (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ)
            = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
        _ = (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
    exact_mod_cast hx
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring

private lemma blk7_ortho_sum (L : ℕ) (hL : 0 < L) (k : ℤ) :
    ∑ j ∈ Finset.range L, ee ((k : ℝ) * ((j : ℝ) / (L : ℝ))) =
      if (L : ℤ) ∣ k then (L : ℂ) else 0 := by
  have hLr : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hrew : ∀ j : ℕ, ee ((k : ℝ) * ((j : ℝ) / (L : ℝ))) = ee ((k : ℝ) / (L : ℝ)) ^ j := by
    intro j
    rw [← blk7_ee_mul_nat]
    congr 1
    ring
  simp_rw [hrew]
  by_cases hdvd : (L : ℤ) ∣ k
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨q, hq⟩
    have h1 : ee ((k : ℝ) / (L : ℝ)) = 1 := by
      have hdiv : (k : ℝ) / (L : ℝ) = (q : ℝ) := by
        rw [div_eq_iff hLr]
        exact_mod_cast hq.trans (mul_comm (L : ℤ) q)
      rw [hdiv]
      exact blk7_ee_int q
    simp [h1]
  · simp only [hdvd, ↓reduceIte]
    have hne : ee ((k : ℝ) / (L : ℝ)) ≠ 1 := by
      intro h1
      rw [blk7_ee_eq_one_iff] at h1
      rcases h1 with ⟨q, hq⟩
      have hk : (k : ℝ) = ((L : ℤ) * q : ℤ) := by
        have hq' := (div_eq_iff hLr).mp hq
        push_cast
        linarith only [hq']
      have hkZ : k = (L : ℤ) * q := by exact_mod_cast hk
      exact hdvd ⟨q, hkZ⟩
    rw [geom_sum_eq hne]
    have hpow : ee ((k : ℝ) / (L : ℝ)) ^ L = 1 := by
      rw [← blk7_ee_mul_nat, div_mul_cancel₀ _ hLr]
      exact blk7_ee_int k
    rw [hpow, sub_self, zero_div]

private lemma blk7_dvd_sub_iff_eq {a len L n₁ n₂ : ℕ} (hlen : len ≤ L)
    (h₁ : n₁ ∈ Finset.Ioc a (a + len)) (h₂ : n₂ ∈ Finset.Ioc a (a + len)) :
    (L : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)) ↔ n₂ = n₁ := by
  simp only [Finset.mem_Ioc] at h₁ h₂
  constructor
  · rintro ⟨q, hq⟩
    have hlt : (-(L : ℤ)) < (n₂ : ℤ) - (n₁ : ℤ) ∧ (n₂ : ℤ) - (n₁ : ℤ) < (L : ℤ) := by omega
    have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : (L : ℤ) * q ≤ -(L : ℤ) := by nlinarith
        omega
      · have : (L : ℤ) ≤ (L : ℤ) * q := by nlinarith
        omega
    subst hq0
    omega
  · rintro rfl
    simp

private lemma blk7_parseval_Ioc (g : ℕ → ℂ) (a len L : ℕ) (hlen : len ≤ L) (hL : 0 < L) :
    ∑ j ∈ Finset.range L,
        ‖∑ n ∈ Finset.Ioc a (a + len), g n * ee (-((n : ℝ) * ((j : ℝ) / (L : ℝ))))‖ ^ 2 =
      (L : ℝ) * ∑ n ∈ Finset.Ioc a (a + len), ‖g n‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
    intro z
    rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_sq]
  have hexp : ∀ j : ℕ,
      (∑ n ∈ Finset.Ioc a (a + len), g n * ee (-((n : ℝ) * ((j : ℝ) / (L : ℝ))))) *
        starRingEnd ℂ
          (∑ n ∈ Finset.Ioc a (a + len), g n * ee (-((n : ℝ) * ((j : ℝ) / (L : ℝ))))) =
      ∑ n₁ ∈ Finset.Ioc a (a + len), ∑ n₂ ∈ Finset.Ioc a (a + len),
        g n₁ * starRingEnd ℂ (g n₂) *
          ee ((((n₂ : ℤ) - (n₁ : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (L : ℝ))) := by
    intro j
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    rw [map_mul, ← blk7_ee_neg, neg_neg]
    have hmul :
        ee (-((n₁ : ℝ) * ((j : ℝ) / (L : ℝ)))) * ee ((n₂ : ℝ) * ((j : ℝ) / (L : ℝ))) =
          ee ((((n₂ : ℤ) - (n₁ : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (L : ℝ))) := by
      rw [← blk7_ee_add]
      congr 1
      push_cast
      ring
    calc
      g n₁ * ee (-((n₁ : ℝ) * ((j : ℝ) / (L : ℝ)))) *
          (starRingEnd ℂ (g n₂) * ee ((n₂ : ℝ) * ((j : ℝ) / (L : ℝ))))
          = g n₁ * starRingEnd ℂ (g n₂) *
              (ee (-((n₁ : ℝ) * ((j : ℝ) / (L : ℝ)))) *
                ee ((n₂ : ℝ) * ((j : ℝ) / (L : ℝ)))) := by ring
      _ = g n₁ * starRingEnd ℂ (g n₂) *
            ee ((((n₂ : ℤ) - (n₁ : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (L : ℝ))) := by rw [hmul]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  trans ∑ n₁ ∈ Finset.Ioc a (a + len),
      ∑ n₂ ∈ Finset.Ioc a (a + len),
        g n₁ * starRingEnd ℂ (g n₂) *
          ∑ j ∈ Finset.range L, ee ((((n₂ : ℤ) - (n₁ : ℤ) : ℤ) : ℝ) * ((j : ℝ) / (L : ℝ)))
  · refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [Finset.mul_sum]
  · simp_rw [blk7_ortho_sum L hL]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    have hinner :
        ∑ n₂ ∈ Finset.Ioc a (a + len),
            g n₁ * starRingEnd ℂ (g n₂) *
              (if (L : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)) then (L : ℂ) else 0) =
          g n₁ * starRingEnd ℂ (g n₁) * (L : ℂ) := by
      have hcongr :
          ∑ n₂ ∈ Finset.Ioc a (a + len),
              g n₁ * starRingEnd ℂ (g n₂) *
                (if (L : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ)) then (L : ℂ) else 0) =
            ∑ n₂ ∈ Finset.Ioc a (a + len),
              if n₂ = n₁ then g n₁ * starRingEnd ℂ (g n₂) * (L : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun n₂ hn₂ => ?_
        simp only [blk7_dvd_sub_iff_eq hlen hn₁ hn₂]
        split_ifs <;> simp
      rw [hcongr, Finset.sum_ite_eq']
      simp [hn₁]
    rw [hinner]
    ring

private lemma blk7_phase (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · refine ⟨0, by norm_num, ?_⟩
    simp [hz]
  · refine ⟨(‖z‖ : ℂ) / z, ?_, div_mul_cancel₀ _ hz⟩
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

private lemma blk7_window_count (N M n : ℕ) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ((Finset.range (N + 1)).filter (fun x => n ∈ Finset.Ioc x (x + M))).card = min n M := by
  have hset :
      (Finset.range (N + 1)).filter (fun x => n ∈ Finset.Ioc x (x + M)) =
        Finset.Ico (n - M) n := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hset, Nat.card_Ico]
  omega

/-- Local Fourier reduction (Part 2): average over the shift `h` against an arbitrary bounded
`f`, controlled by the uniform `L²` short exponential sums of `a`. -/
theorem fourier_local (f a : ℕ → ℂ) (N M : ℕ) (B : ℝ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (ha : ∀ n, ‖a n‖ ≤ 1) (hB : ∀ α : ℝ, expL2 a N M α ≤ B) :
    ∑ h ∈ Finset.range M, ‖∑ n ∈ Finset.Icc 1 N, f n * a (n + h + 1)‖ ≤
      Real.sqrt ((N : ℝ) + 1) * Real.sqrt B + (M : ℝ) ^ 2 := by
  have hB0 : 0 ≤ B := by
    have h0 := hB 0
    have hexp : 0 ≤ expL2 a N M 0 := by
      unfold expL2
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h0, hexp]
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hMc_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  -- Choose complex phases c h with ‖c h‖ ≤ 1 and c h * S h = ‖S h‖
  choose c hc_norm hc_mul using
    fun h : ℕ => blk7_phase (∑ n ∈ Finset.Icc 1 N, f n * a (n + h + 1))
  let ft : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 N then f n else 0
  have hft_norm : ∀ n, ‖ft n‖ ≤ 1 := by
    intro n
    dsimp [ft]
    split_ifs
    · exact hf n
    · norm_num
  -- Split each h-sum into localized windows plus a boundary deficit
  have hloc_split : ∀ h : ℕ,
      (∑ n ∈ Finset.Icc 1 N, f n * a (n + h + 1)) =
        (1 / (M : ℂ)) * (∑ x ∈ Finset.range (N + 1),
          ∑ n ∈ Finset.Ioc x (x + M), ft n * a (n + h + 1)) +
        ∑ n ∈ Finset.Icc 1 N,
          (1 - ((min n M : ℕ) : ℂ) / (M : ℂ)) * (f n * a (n + h + 1)) := by
    intro h
    have hswap :
        ∑ x ∈ Finset.range (N + 1), ∑ n ∈ Finset.Ioc x (x + M), ft n * a (n + h + 1) =
          ∑ n ∈ Finset.Icc 1 N, ((min n M : ℕ) : ℂ) * (f n * a (n + h + 1)) := by
      have h1 :
          ∑ x ∈ Finset.range (N + 1), ∑ n ∈ Finset.Ioc x (x + M), ft n * a (n + h + 1) =
            ∑ x ∈ Finset.range (N + 1), ∑ n ∈ Finset.Icc 1 N,
              if n ∈ Finset.Ioc x (x + M) then f n * a (n + h + 1) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsub :
            ∑ n ∈ Finset.Ioc x (x + M), ft n * a (n + h + 1) =
              ∑ n ∈ (Finset.Ioc x (x + M)).filter (fun n => n ∈ Finset.Icc 1 N),
                f n * a (n + h + 1) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          dsimp [ft]
          split_ifs <;> simp
        rw [hsub, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext n
        simp only [Finset.mem_filter]
        tauto
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.mem_Icc] at hn
      rw [blk7_window_count N M n hn.1 hn.2]
    rw [hswap, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    field_simp [hMc_ne]
    ring
  -- Bound the boundary deficit term for each h
  have hbd_err : ∀ h : ℕ,
      ‖∑ n ∈ Finset.Icc 1 N,
          (1 - ((min n M : ℕ) : ℂ) / (M : ℂ)) * (f n * a (n + h + 1))‖ ≤ (M : ℝ) := by
    intro h
    have hstep1 :
        ‖∑ n ∈ Finset.Icc 1 N,
            (1 - ((min n M : ℕ) : ℂ) / (M : ℂ)) * (f n * a (n + h + 1))‖ ≤
          ∑ n ∈ Finset.Icc 1 N,
            ‖(1 - ((min n M : ℕ) : ℂ) / (M : ℂ)) * (f n * a (n + h + 1))‖ :=
      norm_sum_le _ _
    have hstep2 :
        ∑ n ∈ Finset.Icc 1 N,
            ‖(1 - ((min n M : ℕ) : ℂ) / (M : ℂ)) * (f n * a (n + h + 1))‖ ≤
          ∑ n ∈ Finset.Icc 1 N, if n < M then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun n _ => ?_
      by_cases hlt : n < M
      · simp only [hlt, ↓reduceIte]
        rw [norm_mul, norm_mul]
        have hmin : min n M = n := Nat.min_eq_left hlt.le
        rw [hmin]
        have hcoeff : ‖(1 : ℂ) - ((n : ℕ) : ℂ) / (M : ℂ)‖ ≤ 1 := by
          have hreal : (1 : ℂ) - ((n : ℕ) : ℂ) / (M : ℂ) = ((1 - (n : ℝ) / (M : ℝ) : ℝ) : ℂ) := by
            push_cast
            rfl
          rw [hreal, Complex.norm_real, Real.norm_of_nonneg]
          · have : (0 : ℝ) ≤ (n : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg n) hMr_pos.le
            linarith only [this]
          · have hle : (n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hlt.le
            have : (n : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMr_pos).mpr hle
            linarith only [this]
        have hfa : ‖f n‖ * ‖a (n + h + 1)‖ ≤ 1 := by
          nlinarith only [hf n, ha (n + h + 1), norm_nonneg (f n), norm_nonneg (a (n + h + 1))]
        nlinarith only [hcoeff, hfa, norm_nonneg ((1 : ℂ) - ((n : ℕ) : ℂ) / (M : ℂ)),
          norm_nonneg (f n), norm_nonneg (a (n + h + 1))]
      · simp only [hlt, ↓reduceIte]
        have hge : M ≤ n := Nat.le_of_not_lt hlt
        have hmin : min n M = M := Nat.min_eq_right hge
        rw [hmin, div_self hMc_ne, sub_self, zero_mul, norm_zero]
    have hstep3 :
        ∑ n ∈ Finset.Icc 1 N, (if n < M then (1 : ℝ) else 0) ≤ (M : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Finset.Icc 1 N).filter (fun n => n < M)).card ≤ (Finset.range M).card := by
        apply Finset.card_le_card
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
        exact hn.2
      rw [Finset.card_range] at hcard
      exact_mod_cast hcard
    exact hstep1.trans (hstep2.trans hstep3)
  -- Main localized term
  let mainC : ℂ :=
    (1 / (M : ℂ)) * ∑ h ∈ Finset.range M, c h *
      ∑ x ∈ Finset.range (N + 1), ∑ n ∈ Finset.Ioc x (x + M), ft n * a (n + h + 1)
  have hLHS_le :
      ∑ h ∈ Finset.range M, ‖∑ n ∈ Finset.Icc 1 N, f n * a (n + h + 1)‖ ≤
        ‖mainC‖ + (M : ℝ) ^ 2 := by
    have hcast :
        ((∑ h ∈ Finset.range M, ‖∑ n ∈ Finset.Icc 1 N, f n * a (n + h + 1)‖ : ℝ) : ℂ) =
          mainC + ∑ h ∈ Finset.range M, c h *
            ∑ n ∈ Finset.Icc 1 N,
              (1 - ((min n M : ℕ) : ℂ) / (M : ℂ)) * (f n * a (n + h + 1)) := by
      push_cast
      have h1 :
          ∑ h ∈ Finset.range M, ((‖∑ n ∈ Finset.Icc 1 N, f n * a (n + h + 1)‖ : ℝ) : ℂ) =
            ∑ h ∈ Finset.range M, c h * ∑ n ∈ Finset.Icc 1 N, f n * a (n + h + 1) := by
        refine Finset.sum_congr rfl fun h _ => (hc_mul h).symm
      rw [h1]
      dsimp [mainC]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [hloc_split h, mul_add]
      ring
    have hnonneg :
        0 ≤ ∑ h ∈ Finset.range M, ‖∑ n ∈ Finset.Icc 1 N, f n * a (n + h + 1)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hnorm_eq :
        ∑ h ∈ Finset.range M, ‖∑ n ∈ Finset.Icc 1 N, f n * a (n + h + 1)‖ =
          ‖((∑ h ∈ Finset.range M, ‖∑ n ∈ Finset.Icc 1 N, f n * a (n + h + 1)‖ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
    rw [hnorm_eq, hcast]
    refine (norm_add_le _ _).trans ?_
    gcongr
    calc
      ‖∑ h ∈ Finset.range M, c h *
          ∑ n ∈ Finset.Icc 1 N,
            (1 - ((min n M : ℕ) : ℂ) / (M : ℂ)) * (f n * a (n + h + 1))‖
          ≤ ∑ h ∈ Finset.range M,
              ‖c h * ∑ n ∈ Finset.Icc 1 N,
                (1 - ((min n M : ℕ) : ℂ) / (M : ℂ)) * (f n * a (n + h + 1))‖ := norm_sum_le _ _
      _ ≤ ∑ _h ∈ Finset.range M, (M : ℝ) := by
          refine Finset.sum_le_sum fun h _ => ?_
          rw [norm_mul]
          have h1 := hc_norm h
          have h2 := hbd_err h
          nlinarith only [h1, h2, norm_nonneg (c h),
            norm_nonneg (∑ n ∈ Finset.Icc 1 N,
              (1 - ((min n M : ℕ) : ℂ) / (M : ℂ)) * (f n * a (n + h + 1)))]
      _ = (M : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
  -- Now bound ‖mainC‖ by discrete Fourier transform of length L = 2 * M + 1
  let L : ℕ := 2 * M + 1
  have hLpos : 0 < L := by omega
  have hLr_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
  have hLc_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hLpos.ne'
  let α : ℕ → ℝ := fun j => (j : ℝ) / (L : ℝ)
  let A : ℕ → ℕ → ℂ := fun x j =>
    ∑ m ∈ Finset.Ioc x (x + 2 * M), a m * ee ((m : ℝ) * α j)
  let F : ℕ → ℕ → ℂ := fun x j =>
    ∑ n ∈ Finset.Ioc x (x + M), ft n * ee (-((n : ℝ) * α j))
  let Csum : ℕ → ℂ := fun j =>
    ∑ h ∈ Finset.range M, c h * ee (-(((h + 1 : ℕ) : ℝ) * α j))
  -- Per-window Fourier identity
  have hwin_eq : ∀ x : ℕ,
      ∑ h ∈ Finset.range M, c h * ∑ n ∈ Finset.Ioc x (x + M), ft n * a (n + h + 1) =
        (1 / (L : ℂ)) * ∑ j ∈ Finset.range L, A x j * F x j * Csum j := by
    intro x
    have hrhs :
        ∑ j ∈ Finset.range L, A x j * F x j * Csum j =
          ∑ h ∈ Finset.range M, c h *
            ∑ n ∈ Finset.Ioc x (x + M), ft n *
              ∑ m ∈ Finset.Ioc x (x + 2 * M), a m *
                ∑ j ∈ Finset.range L,
                  ee ((((m : ℤ) - ((n + h + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α j) := by
      have hexp : ∀ j : ℕ,
          A x j * F x j * Csum j =
            ∑ h ∈ Finset.range M, ∑ n ∈ Finset.Ioc x (x + M), ∑ m ∈ Finset.Ioc x (x + 2 * M),
              c h * (ft n * (a m * ee ((((m : ℤ) - ((n + h + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α j))) := by
        intro j
        calc
          A x j * F x j * Csum j = Csum j * (F x j * A x j) := by ring
          _ = ∑ h ∈ Finset.range M, ∑ n ∈ Finset.Ioc x (x + M), ∑ m ∈ Finset.Ioc x (x + 2 * M),
                c h * (ft n * (a m * ee ((((m : ℤ) - ((n + h + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α j))) := by
              dsimp [A, F, Csum]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun n _ =>
                Finset.sum_congr rfl fun m _ => ?_
              have hee :
                  ee ((m : ℝ) * α j) * ee (-((n : ℝ) * α j)) * ee (-(((h + 1 : ℕ) : ℝ) * α j)) =
                    ee ((((m : ℤ) - ((n + h + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α j) := by
                rw [← blk7_ee_add, ← blk7_ee_add]
                congr 1
                push_cast
                ring
              calc
                c h * ee (-(((h + 1 : ℕ) : ℝ) * α j)) *
                    (ft n * ee (-((n : ℝ) * α j)) * (a m * ee ((m : ℝ) * α j)))
                    = c h * (ft n * (a m * (ee ((m : ℝ) * α j) * ee (-((n : ℝ) * α j)) *
                        ee (-(((h + 1 : ℕ) : ℝ) * α j))))) := by ring
                _ = c h * (ft n * (a m *
                      ee ((((m : ℤ) - ((n + h + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α j))) := by rw [hee]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hrhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [← mul_assoc, mul_comm (1 / (L : ℂ)) (c h), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← mul_assoc, mul_comm (1 / (L : ℂ)) (ft n), mul_assoc]
    congr 1
    dsimp only [α]
    simp_rw [blk7_ortho_sum L hLpos]
    have hnh_mem : n + h + 1 ∈ Finset.Ioc x (x + 2 * M) := by
      simp only [Finset.mem_range, Finset.mem_Ioc] at hh hn ⊢
      omega
    have hcollapse :
        ∑ m ∈ Finset.Ioc x (x + 2 * M),
            a m * (if (L : ℤ) ∣ ((m : ℤ) - ((n + h + 1 : ℕ) : ℤ)) then (L : ℂ) else 0) =
          a (n + h + 1) * (L : ℂ) := by
      have hcongr :
          ∑ m ∈ Finset.Ioc x (x + 2 * M),
              a m * (if (L : ℤ) ∣ ((m : ℤ) - ((n + h + 1 : ℕ) : ℤ)) then (L : ℂ) else 0) =
            ∑ m ∈ Finset.Ioc x (x + 2 * M),
              if m = n + h + 1 then a m * (L : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hlen : 2 * M ≤ L := by omega
        simp only [blk7_dvd_sub_iff_eq hlen hnh_mem hm]
        split_ifs <;> simp
      rw [hcongr, Finset.sum_ite_eq']
      simp only [hnh_mem, ↓reduceIte]
    rw [hcollapse]
    field_simp [hLc_ne]
  have hmain_eq :
      mainC = (1 / ((M : ℂ) * (L : ℂ))) *
        ∑ x ∈ Finset.range (N + 1), ∑ j ∈ Finset.range L, A x j * F x j * Csum j := by
    dsimp [mainC]
    have hswap :
        ∑ h ∈ Finset.range M, c h *
            ∑ x ∈ Finset.range (N + 1), ∑ n ∈ Finset.Ioc x (x + M), ft n * a (n + h + 1) =
          ∑ x ∈ Finset.range (N + 1),
            ∑ h ∈ Finset.range M, c h * ∑ n ∈ Finset.Ioc x (x + M), ft n * a (n + h + 1) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    simp_rw [hwin_eq]
    rw [← Finset.mul_sum]
    ring
  -- Bound ‖mainC‖ using one Cauchy-Schwarz over range (N + 1) ×ˢ range L
  have hF_L2 : ∀ x : ℕ, ∑ j ∈ Finset.range L, ‖F x j‖ ^ 2 ≤ (L : ℝ) * (M : ℝ) := by
    intro x
    have hpar := blk7_parseval_Ioc ft x M L (by omega) hLpos
    change ∑ j ∈ Finset.range L, ‖F x j‖ ^ 2 = (L : ℝ) * ∑ n ∈ Finset.Ioc x (x + M), ‖ft n‖ ^ 2 at hpar
    rw [hpar]
    have hsum : ∑ n ∈ Finset.Ioc x (x + M), ‖ft n‖ ^ 2 ≤ (M : ℝ) := by
      calc
        ∑ n ∈ Finset.Ioc x (x + M), ‖ft n‖ ^ 2
            ≤ ∑ _n ∈ Finset.Ioc x (x + M), (1 : ℝ) := by
              refine Finset.sum_le_sum fun n _ => ?_
              have h1 := hft_norm n
              nlinarith only [h1, norm_nonneg (ft n)]
        _ = (M : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
    exact mul_le_mul_of_nonneg_left hsum hLr_pos.le
  have hC_L2 : ∑ j ∈ Finset.range L, ‖Csum j‖ ^ 2 ≤ (L : ℝ) * (M : ℝ) := by
    let cShift : ℕ → ℂ := fun m => c (m - 1)
    have hrew : ∀ j : ℕ,
        Csum j = ∑ m ∈ Finset.Ioc 0 (0 + M), cShift m * ee (-((m : ℝ) * α j)) := by
      intro j
      dsimp [Csum, cShift]
      rw [zero_add]
      refine Finset.sum_nbij (fun h => h + 1) ?_ ?_ ?_ ?_
      · intro h hh
        simp only [Finset.mem_range, Finset.mem_Ioc] at hh ⊢
        omega
      · intro h₁ _ h₂ _ heq
        dsimp only at heq
        omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Ioc] at hm
        exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro h _
        simp only [Nat.add_sub_cancel]
    simp_rw [hrew]
    rw [blk7_parseval_Ioc cShift 0 M L (by omega) hLpos]
    have hsum : ∑ m ∈ Finset.Ioc 0 (0 + M), ‖cShift m‖ ^ 2 ≤ (M : ℝ) := by
      calc
        ∑ m ∈ Finset.Ioc 0 (0 + M), ‖cShift m‖ ^ 2
            ≤ ∑ _m ∈ Finset.Ioc 0 (0 + M), (1 : ℝ) := by
              refine Finset.sum_le_sum fun m _ => ?_
              have h1 := hc_norm (m - 1)
              nlinarith only [h1, norm_nonneg (cShift m)]
        _ = (M : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
    exact mul_le_mul_of_nonneg_left hsum hLr_pos.le
  have hmain_bound : ‖mainC‖ ≤ Real.sqrt ((N : ℝ) + 1) * Real.sqrt B := by
    have hnorm1 :
        ‖mainC‖ ≤ (1 / ((M : ℝ) * (L : ℝ))) *
          ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range L,
            ‖F p.1 p.2‖ * (‖Csum p.2‖ * ‖A p.1 p.2‖) := by
      rw [hmain_eq, norm_mul, norm_div, norm_one, norm_mul,
        Complex.norm_natCast, Complex.norm_natCast]
      gcongr
      rw [← Finset.sum_product']
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_mul, norm_mul]
      linarith only
    have hS1 :
        ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range L, ‖F p.1 p.2‖ ^ 2 ≤
          ((N : ℝ) + 1) * ((L : ℝ) * (M : ℝ)) := by
      rw [Finset.sum_product]
      calc
        ∑ x ∈ Finset.range (N + 1), ∑ j ∈ Finset.range L, ‖F x j‖ ^ 2
            ≤ ∑ _x ∈ Finset.range (N + 1), ((L : ℝ) * (M : ℝ)) :=
              Finset.sum_le_sum fun x _ => hF_L2 x
        _ = ((N : ℝ) + 1) * ((L : ℝ) * (M : ℝ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              push_cast
              ring
    have hS2 :
        ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range L, (‖Csum p.2‖ * ‖A p.1 p.2‖) ^ 2 ≤
          (L : ℝ) * (M : ℝ) * B := by
      rw [Finset.sum_product, Finset.sum_comm]
      have hrew :
          ∑ j ∈ Finset.range L, ∑ x ∈ Finset.range (N + 1), (‖Csum j‖ * ‖A x j‖) ^ 2 =
            ∑ j ∈ Finset.range L, ‖Csum j‖ ^ 2 * expL2 a N M (α j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold expL2
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp [A]
        rw [mul_pow]
      rw [hrew]
      calc
        ∑ j ∈ Finset.range L, ‖Csum j‖ ^ 2 * expL2 a N M (α j)
            ≤ ∑ j ∈ Finset.range L, ‖Csum j‖ ^ 2 * B :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hB (α j)) (sq_nonneg _)
        _ = (∑ j ∈ Finset.range L, ‖Csum j‖ ^ 2) * B := (Finset.sum_mul _ _ _).symm
        _ ≤ (L : ℝ) * (M : ℝ) * B := mul_le_mul_of_nonneg_right hC_L2 hB0
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N + 1) ×ˢ Finset.range L)
      (fun p => ‖F p.1 p.2‖) (fun p => ‖Csum p.2‖ * ‖A p.1 p.2‖)
    have hML_pos : (0 : ℝ) < (M : ℝ) * (L : ℝ) := mul_pos hMr_pos hLr_pos
    have hsq_le : ‖mainC‖ ^ 2 ≤ ((N : ℝ) + 1) * B := by
      have hnonneg_sum :
          0 ≤ ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range L,
            ‖F p.1 p.2‖ * (‖Csum p.2‖ * ‖A p.1 p.2‖) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hsq1 :
          ‖mainC‖ ^ 2 ≤
            (1 / ((M : ℝ) * (L : ℝ))) ^ 2 *
              (∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range L,
                ‖F p.1 p.2‖ * (‖Csum p.2‖ * ‖A p.1 p.2‖)) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm1 2
      have hprod_le :
          (∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range L, ‖F p.1 p.2‖ ^ 2) *
            (∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range L, (‖Csum p.2‖ * ‖A p.1 p.2‖) ^ 2) ≤
          (((N : ℝ) + 1) * ((L : ℝ) * (M : ℝ))) * ((L : ℝ) * (M : ℝ) * B) :=
        mul_le_mul hS1 hS2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg (by positivity) (mul_nonneg hLr_pos.le hMr_pos.le))
      have hcomb := hcs.trans hprod_le
      have hsq2 := mul_le_mul_of_nonneg_left hcomb (sq_nonneg (1 / ((M : ℝ) * (L : ℝ))))
      refine (hsq1.trans hsq2).trans_eq ?_
      field_simp [hMr_pos.ne', hLr_pos.ne']
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
    have hrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _)] at hrt
  exact hLHS_le.trans (by linarith only [hmain_bound])

/-- Part 2 for `H ≥ X^(51/100)`: global Fourier identity and `ExpsumUniformGrhClosure`. -/
theorem part2_regimeA (hGRH : GRH) :
    ∃ C X₀ : ℝ, 0 < C ∧ 16 ≤ X₀ ∧ ∀ X H : ℝ, X₀ ≤ X → X ^ (51 / 100 : ℝ) ≤ H → H ≤ X →
      ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) →
        ∑ h ∈ Finset.range ⌊H⌋₊, |∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * lamR (n + h + 1)| ≤
          C * dlt H * H * X := by
  obtain ⟨Ce, x0, hCe_pos, hx0_ge, hExp⟩ := Conjectures.NegMoments.ExpsumUniformGrhClosure hGRH
  let X₀ : ℝ := max (max (x0 + 1) (Real.exp (2 * Real.exp 1))) 16
  refine ⟨6750000 * Ce, X₀, by positivity, le_max_right _ _, ?_⟩
  intro X H hX hXH hHX f hf
  have hX16 : (16 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hXpos : (0 : ℝ) < X := by linarith only [hX16]
  have hX_gt1 : (1 : ℝ) ≤ X := by linarith only [hX16]
  have hX_x0 : x0 + 1 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX_exp : Real.exp (2 * Real.exp 1) ≤ X :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hXH
  have hH_gt1 : (1 : ℝ) ≤ H := (Real.one_le_rpow hX_gt1 (by norm_num)).trans hXH
  let N : ℕ := ⌊X⌋₊
  let M : ℕ := ⌊H⌋₊
  let K : ℕ := N + M + 1
  let L : ℕ := 2 * K + 1
  have hLpos : 0 < L := by omega
  have hLr_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
  have hLc_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hLpos.ne'
  -- Step 1: Global discrete Fourier identity
  let c : ℕ → ℂ := fun h =>
    if 0 ≤ ∑ n ∈ Finset.Icc 1 N, f n * lamR (n + h + 1) then 1 else -1
  have hc_norm : ∀ h, ‖c h‖ ≤ 1 := by
    intro h
    dsimp [c]
    split_ifs <;> simp
  have hc_mul : ∀ h,
      c h * ((∑ n ∈ Finset.Icc 1 N, f n * lamR (n + h + 1) : ℝ) : ℂ) =
        ((|∑ n ∈ Finset.Icc 1 N, f n * lamR (n + h + 1)| : ℝ) : ℂ) := by
    intro h
    dsimp [c]
    split_ifs with hnn
    · rw [one_mul, abs_of_nonneg hnn]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hnn)]
      push_cast
      rfl
  let α : ℕ → ℝ := fun j => (j : ℝ) / (L : ℝ)
  let Lam : ℕ → ℂ := fun j =>
    ∑ m ∈ Finset.Icc 1 K, (lamR m : ℂ) * ee ((m : ℝ) * α j)
  let Fsum : ℕ → ℂ := fun j =>
    ∑ n ∈ Finset.Icc 1 N, (f n : ℂ) * ee (-((n : ℝ) * α j))
  let Csum : ℕ → ℂ := fun j =>
    ∑ h ∈ Finset.range M, c h * ee (-(((h + 1 : ℕ) : ℝ) * α j))
  have hLHS_eq :
      ((∑ h ∈ Finset.range M, |∑ n ∈ Finset.Icc 1 N, f n * lamR (n + h + 1)| : ℝ) : ℂ) =
        (1 / (L : ℂ)) * ∑ j ∈ Finset.range L, Lam j * Fsum j * Csum j := by
    push_cast
    have h1 :
        ∑ h ∈ Finset.range M, ((|∑ n ∈ Finset.Icc 1 N, f n * lamR (n + h + 1)| : ℝ) : ℂ) =
          ∑ h ∈ Finset.range M, c h *
            ∑ n ∈ Finset.Icc 1 N, (f n : ℂ) * (lamR (n + h + 1) : ℂ) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← hc_mul h]
      push_cast
      rfl
    rw [h1]
    have hrhs :
        ∑ j ∈ Finset.range L, Lam j * Fsum j * Csum j =
          ∑ h ∈ Finset.range M, c h *
            ∑ n ∈ Finset.Icc 1 N, (f n : ℂ) *
              ∑ m ∈ Finset.Icc 1 K, (lamR m : ℂ) *
                ∑ j ∈ Finset.range L,
                  ee ((((m : ℤ) - ((n + h + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α j) := by
      have hexp : ∀ j : ℕ,
          Lam j * Fsum j * Csum j =
            ∑ h ∈ Finset.range M, ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 K,
              c h * ((f n : ℂ) * ((lamR m : ℂ) *
                ee ((((m : ℤ) - ((n + h + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α j))) := by
        intro j
        calc
          Lam j * Fsum j * Csum j = Csum j * (Fsum j * Lam j) := by ring
          _ = ∑ h ∈ Finset.range M, ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 K,
                c h * ((f n : ℂ) * ((lamR m : ℂ) *
                  ee ((((m : ℤ) - ((n + h + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α j))) := by
              dsimp [Lam, Fsum, Csum]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun n _ =>
                Finset.sum_congr rfl fun m _ => ?_
              have hee :
                  ee ((m : ℝ) * α j) * ee (-((n : ℝ) * α j)) * ee (-(((h + 1 : ℕ) : ℝ) * α j)) =
                    ee ((((m : ℤ) - ((n + h + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α j) := by
                rw [← blk7_ee_add, ← blk7_ee_add]
                congr 1
                push_cast
                ring
              calc
                c h * ee (-(((h + 1 : ℕ) : ℝ) * α j)) *
                    ((f n : ℂ) * ee (-((n : ℝ) * α j)) * ((lamR m : ℂ) * ee ((m : ℝ) * α j)))
                    = c h * ((f n : ℂ) * ((lamR m : ℂ) * (ee ((m : ℝ) * α j) * ee (-((n : ℝ) * α j)) *
                        ee (-(((h + 1 : ℕ) : ℝ) * α j))))) := by ring
                _ = c h * ((f n : ℂ) * ((lamR m : ℂ) *
                      ee ((((m : ℤ) - ((n + h + 1 : ℕ) : ℤ) : ℤ) : ℝ) * α j))) := by rw [hee]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hrhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [← mul_assoc, mul_comm (1 / (L : ℂ)) (c h), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← mul_assoc, mul_comm (1 / (L : ℂ)) (f n : ℂ), mul_assoc]
    congr 1
    dsimp only [α]
    simp_rw [blk7_ortho_sum L hLpos]
    have hIcc_eq : Finset.Icc 1 K = Finset.Ioc 0 (0 + K) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hnh_mem : n + h + 1 ∈ Finset.Ioc 0 (0 + K) := by
      simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_Ioc] at hh hn ⊢
      omega
    rw [hIcc_eq]
    have hcollapse :
        ∑ m ∈ Finset.Ioc 0 (0 + K),
            (lamR m : ℂ) * (if (L : ℤ) ∣ ((m : ℤ) - ((n + h + 1 : ℕ) : ℤ)) then (L : ℂ) else 0) =
          (lamR (n + h + 1) : ℂ) * (L : ℂ) := by
      have hcongr :
          ∑ m ∈ Finset.Ioc 0 (0 + K),
              (lamR m : ℂ) * (if (L : ℤ) ∣ ((m : ℤ) - ((n + h + 1 : ℕ) : ℤ)) then (L : ℂ) else 0) =
            ∑ m ∈ Finset.Ioc 0 (0 + K),
              if m = n + h + 1 then (lamR m : ℂ) * (L : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [blk7_dvd_sub_iff_eq (by omega : K ≤ L) hnh_mem hm]
        split_ifs <;> simp
      rw [hcongr, Finset.sum_ite_eq']
      simp only [hnh_mem, ↓reduceIte]
    rw [hcollapse]
    field_simp [hLc_ne]
  -- Step 2: Uniform exponential sum bound from ExpsumUniformGrhClosure
  have hK_ge_x0 : x0 ≤ (K : ℝ) := by
    have hNgt : X - 1 < (N : ℝ) := Nat.sub_one_lt_floor X
    have hNK : (N : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (by omega)
    linarith only [hX_x0, hNgt, hNK]
  have hK_le_3X : (K : ℝ) ≤ 3 * X := by
    have hNX : (N : ℝ) ≤ X := Nat.floor_le hXpos.le
    have hMH : (M : ℝ) ≤ H := Nat.floor_le hHpos.le
    have hKcast : (K : ℝ) = (N : ℝ) + (M : ℝ) + 1 := by
      dsimp [K]
      push_cast
      ring
    linarith only [hKcast, hNX, hMH, hHX, hX_gt1]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLam_bd : ∀ j : ℕ,
      ‖Lam j‖ ≤ Ce * (K : ℝ) ^ (3 / 4 : ℝ) * Real.log (K : ℝ) ^ (3 / 4 : ℝ) := by
    intro j
    have hE := (hExp (K : ℝ) (α j) hK_ge_x0).2
    rw [Nat.floor_natCast] at hE
    have heq : Lam j =
        ∑ m ∈ Finset.Icc 1 K, ((ArithmeticFunction.liouville m : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * α j : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rfl
    rw [heq]
    exact hE
  -- Step 3: Parseval for Fsum and Csum, plus Cauchy-Schwarz
  have hF_L2 : ∑ j ∈ Finset.range L, ‖Fsum j‖ ^ 2 ≤ (L : ℝ) * (N : ℝ) := by
    have hIcc : Finset.Icc 1 N = Finset.Ioc 0 (0 + N) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    have hrew : ∀ j, Fsum j =
        ∑ n ∈ Finset.Ioc 0 (0 + N), (f n : ℂ) * ee (-((n : ℝ) * α j)) := by
      intro j
      dsimp [Fsum]
      rw [hIcc]
    simp_rw [hrew]
    rw [blk7_parseval_Ioc (fun n => (f n : ℂ)) 0 N L (by omega) hLpos]
    have hsum : ∑ n ∈ Finset.Ioc 0 (0 + N), ‖(f n : ℂ)‖ ^ 2 ≤ (N : ℝ) := by
      calc
        ∑ n ∈ Finset.Ioc 0 (0 + N), ‖(f n : ℂ)‖ ^ 2
            ≤ ∑ _n ∈ Finset.Ioc 0 (0 + N), (1 : ℝ) := by
              refine Finset.sum_le_sum fun n _ => ?_
              rw [Complex.norm_real, Real.norm_eq_abs]
              have h1 := hf n
              nlinarith only [h1, abs_nonneg (f n)]
        _ = (N : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
    exact mul_le_mul_of_nonneg_left hsum hLr_pos.le
  have hC_L2 : ∑ j ∈ Finset.range L, ‖Csum j‖ ^ 2 ≤ (L : ℝ) * (M : ℝ) := by
    let cShift : ℕ → ℂ := fun m => c (m - 1)
    have hrew : ∀ j, Csum j =
        ∑ m ∈ Finset.Ioc 0 (0 + M), cShift m * ee (-((m : ℝ) * α j)) := by
      intro j
      dsimp [Csum, cShift]
      rw [zero_add]
      refine Finset.sum_nbij (fun h => h + 1) ?_ ?_ ?_ ?_
      · intro h hh
        simp only [Finset.mem_range, Finset.mem_Ioc] at hh ⊢
        omega
      · intro h₁ _ h₂ _ heq
        dsimp only at heq
        omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Ioc] at hm
        exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro h _
        simp only [Nat.add_sub_cancel]
    simp_rw [hrew]
    rw [blk7_parseval_Ioc cShift 0 M L (by omega) hLpos]
    have hsum : ∑ m ∈ Finset.Ioc 0 (0 + M), ‖cShift m‖ ^ 2 ≤ (M : ℝ) := by
      calc
        ∑ m ∈ Finset.Ioc 0 (0 + M), ‖cShift m‖ ^ 2
            ≤ ∑ _m ∈ Finset.Ioc 0 (0 + M), (1 : ℝ) := by
              refine Finset.sum_le_sum fun m _ => ?_
              have h1 := hc_norm (m - 1)
              nlinarith only [h1, norm_nonneg (cShift m)]
        _ = (M : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ioc, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
    exact mul_le_mul_of_nonneg_left hsum hLr_pos.le
  have hFC_cs :
      (1 / (L : ℝ)) * ∑ j ∈ Finset.range L, ‖Fsum j‖ * ‖Csum j‖ ≤
        Real.sqrt X * Real.sqrt H := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range L)
      (fun j => ‖Fsum j‖) (fun j => ‖Csum j‖)
    have hprod :
        (∑ j ∈ Finset.range L, ‖Fsum j‖ ^ 2) * (∑ j ∈ Finset.range L, ‖Csum j‖ ^ 2) ≤
          ((L : ℝ) * (N : ℝ)) * ((L : ℝ) * (M : ℝ)) :=
      mul_le_mul hF_L2 hC_L2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg hLr_pos.le (Nat.cast_nonneg N))
    have hNM : (N : ℝ) * (M : ℝ) ≤ X * H :=
      mul_le_mul (Nat.floor_le hXpos.le) (Nat.floor_le hHpos.le) (Nat.cast_nonneg M) hXpos.le
    have hsq :
        ((1 / (L : ℝ)) * ∑ j ∈ Finset.range L, ‖Fsum j‖ * ‖Csum j‖) ^ 2 ≤ X * H := by
      calc
        ((1 / (L : ℝ)) * ∑ j ∈ Finset.range L, ‖Fsum j‖ * ‖Csum j‖) ^ 2
            = (1 / (L : ℝ)) ^ 2 * (∑ j ∈ Finset.range L, ‖Fsum j‖ * ‖Csum j‖) ^ 2 := mul_pow _ _ 2
        _ ≤ (1 / (L : ℝ)) ^ 2 * (((L : ℝ) * (N : ℝ)) * ((L : ℝ) * (M : ℝ))) :=
            mul_le_mul_of_nonneg_left (hcs.trans hprod) (sq_nonneg _)
        _ = (N : ℝ) * (M : ℝ) := by field_simp [hLr_pos.ne']
        _ ≤ X * H := hNM
    have hnn : 0 ≤ (1 / (L : ℝ)) * ∑ j ∈ Finset.range L, ‖Fsum j‖ * ‖Csum j‖ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [← Real.sqrt_mul hXpos.le]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hnn] at hrt
  have hFourier_bd :
      ∑ h ∈ Finset.range M, |∑ n ∈ Finset.Icc 1 N, f n * lamR (n + h + 1)| ≤
        Ce * (K : ℝ) ^ (3 / 4 : ℝ) * Real.log (K : ℝ) ^ (3 / 4 : ℝ) *
          (Real.sqrt X * Real.sqrt H) := by
    have hnn : 0 ≤ ∑ h ∈ Finset.range M, |∑ n ∈ Finset.Icc 1 N, f n * lamR (n + h + 1)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnorm_eq :
        ∑ h ∈ Finset.range M, |∑ n ∈ Finset.Icc 1 N, f n * lamR (n + h + 1)| =
          ‖((∑ h ∈ Finset.range M, |∑ n ∈ Finset.Icc 1 N, f n * lamR (n + h + 1)| : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [hnorm_eq, hLHS_eq, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by
      have : Real.exp 2 ≤ (K : ℝ) := hx0_ge.trans hK_ge_x0
      have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      linarith only [this, h1])
    have hB_nn : 0 ≤ Ce * (K : ℝ) ^ (3 / 4 : ℝ) * Real.log (K : ℝ) ^ (3 / 4 : ℝ) :=
      mul_nonneg (mul_nonneg hCe_pos.le (Real.rpow_nonneg hK_pos.le _))
        (Real.rpow_nonneg hlogK_nn _)
    calc
      1 / (L : ℝ) * ‖∑ j ∈ Finset.range L, Lam j * Fsum j * Csum j‖
          ≤ 1 / (L : ℝ) * ∑ j ∈ Finset.range L, ‖Lam j * Fsum j * Csum j‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ 1 / (L : ℝ) * ∑ j ∈ Finset.range L,
            (Ce * (K : ℝ) ^ (3 / 4 : ℝ) * Real.log (K : ℝ) ^ (3 / 4 : ℝ)) *
              (‖Fsum j‖ * ‖Csum j‖) := by
            gcongr with j _
            rw [norm_mul, norm_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_right (hLam_bd j)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (Ce * (K : ℝ) ^ (3 / 4 : ℝ) * Real.log (K : ℝ) ^ (3 / 4 : ℝ)) *
            ((1 / (L : ℝ)) * ∑ j ∈ Finset.range L, ‖Fsum j‖ * ‖Csum j‖) := by
            rw [← Finset.mul_sum]; ring
      _ ≤ (Ce * (K : ℝ) ^ (3 / 4 : ℝ) * Real.log (K : ℝ) ^ (3 / 4 : ℝ)) *
            (Real.sqrt X * Real.sqrt H) :=
            mul_le_mul_of_nonneg_left hFC_cs hB_nn
  -- Step 4: Explicit asymptotic bounds
  have hK34 : (K : ℝ) ^ (3 / 4 : ℝ) ≤ 3 * X ^ (3 / 4 : ℝ) := by
    have h1 : (K : ℝ) ^ (3 / 4 : ℝ) ≤ (3 * X) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow hK_pos.le hK_le_3X (by norm_num)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hXpos.le] at h1
    have h3 : (3 : ℝ) ^ (3 / 4 : ℝ) ≤ 3 := by
      calc
        (3 : ℝ) ^ (3 / 4 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hXpos.le _))
  have hlog3X_ge1 : (1 : ℝ) ≤ Real.log (3 * X) := by
    rw [Real.le_log_iff_exp_le (by linarith only [hXpos])]
    linarith only [Real.exp_one_lt_d9, hX16]
  have hlog3X_bd : Real.log (3 * X) ≤ 1500 * X ^ (1 / 500 : ℝ) := by
    have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 3 * X)
      (by norm_num : (0 : ℝ) < 1 / 500)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hXpos.le] at h1
    have h3 : (3 : ℝ) ^ (1 / 500 : ℝ) ≤ 3 := by
      calc
        (3 : ℝ) ^ (1 / 500 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    have h2 : (3 : ℝ) ^ (1 / 500 : ℝ) * X ^ (1 / 500 : ℝ) / (1 / 500 : ℝ) ≤
        1500 * X ^ (1 / 500 : ℝ) := by
      have hnn := Real.rpow_nonneg hXpos.le (1 / 500 : ℝ)
      nlinarith only [h3, hnn]
    exact h1.trans h2
  have hlogK34 : Real.log (K : ℝ) ^ (3 / 4 : ℝ) ≤ 1500 * X ^ (1 / 500 : ℝ) := by
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (3 * X) :=
      Real.log_le_log hK_pos hK_le_3X
    have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by
      have : Real.exp 2 ≤ (K : ℝ) := hx0_ge.trans hK_ge_x0
      have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      linarith only [this, h1])
    have h1 : Real.log (K : ℝ) ^ (3 / 4 : ℝ) ≤ Real.log (3 * X) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow hlogK_nn hlogK_le (by norm_num)
    have h2 : Real.log (3 * X) ^ (3 / 4 : ℝ) ≤ Real.log (3 * X) := by
      calc
        Real.log (3 * X) ^ (3 / 4 : ℝ) ≤ Real.log (3 * X) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog3X_ge1 (by norm_num)
        _ = Real.log (3 * X) := Real.rpow_one _
    exact h1.trans (h2.trans hlog3X_bd)
  have hlogX_pos : (0 : ℝ) < Real.log X := Real.log_pos (by linarith only [hX16])
  have hlogX_ge : 2 * Real.exp 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact hX_exp
  have hlogH_ge : Real.exp 1 ≤ Real.log H := by
    have h1 : Real.log (X ^ (51 / 100 : ℝ)) ≤ Real.log H :=
      Real.log_le_log (Real.rpow_pos_of_pos hXpos _) hXH
    rw [Real.log_rpow hXpos] at h1
    linarith only [h1, hlogX_ge, Real.exp_pos 1]
  have hlogH_pos : (0 : ℝ) < Real.log H := lt_of_lt_of_le (Real.exp_pos 1) hlogH_ge
  have hlogH_le : Real.log H ≤ Real.log X := Real.log_le_log hHpos hHX
  have hloglogH : (1 : ℝ) ≤ Real.log (Real.log H) := by
    rw [Real.le_log_iff_exp_le hlogH_pos]
    exact hlogH_ge
  have hdlt_ge : 1 ≤ dlt H * Real.log X := by
    unfold dlt
    rw [div_mul_eq_mul_div, one_le_div hlogH_pos]
    nlinarith only [hloglogH, hlogH_le, hlogH_pos]
  have hlogX_bd : Real.log X ≤ 1500 * X ^ (1 / 500 : ℝ) :=
    (Real.log_le_log hXpos (by linarith only [hXpos])).trans hlog3X_bd
  have hdlt_nn : 0 ≤ dlt H := by
    unfold dlt
    exact div_nonneg (by linarith only [hloglogH]) hlogH_pos.le
  have h1_le_dlt : 1 ≤ dlt H * (1500 * X ^ (1 / 500 : ℝ)) :=
    hdlt_ge.trans (mul_le_mul_of_nonneg_left hlogX_bd hdlt_nn)
  have hX_H_pow :
      X ^ (3 / 4 : ℝ) * X ^ (1 / 500 : ℝ) * X ^ (1 / 500 : ℝ) *
        (Real.sqrt X * Real.sqrt H) ≤ H * X := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have hpow_comb :
        X ^ (3 / 4 : ℝ) * X ^ (1 / 500 : ℝ) * X ^ (1 / 500 : ℝ) * X ^ (1 / 2 : ℝ) =
          X * X ^ (254 / 1000 : ℝ) := by
      calc
        X ^ (3 / 4 : ℝ) * X ^ (1 / 500 : ℝ) * X ^ (1 / 500 : ℝ) * X ^ (1 / 2 : ℝ)
            = X ^ ((3 / 4 : ℝ) + 1 / 500 + 1 / 500 + 1 / 2) := by
              rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
        _ = X ^ ((1 : ℝ) + 254 / 1000) := by congr 1; norm_num
        _ = X ^ (1 : ℝ) * X ^ (254 / 1000 : ℝ) := Real.rpow_add hXpos _ _
        _ = X * X ^ (254 / 1000 : ℝ) := by rw [Real.rpow_one]
    have hX254 : X ^ (254 / 1000 : ℝ) ≤ H ^ (1 / 2 : ℝ) := by
      have h1 : X ^ (254 / 1000 : ℝ) ≤ X ^ (255 / 1000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX_gt1 (by norm_num)
      have h2 : X ^ (255 / 1000 : ℝ) = (X ^ (51 / 100 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hXpos.le]
        congr 1
        norm_num
      have h3 : (X ^ (51 / 100 : ℝ)) ^ (1 / 2 : ℝ) ≤ H ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hXpos.le _) hXH (by norm_num)
      exact h1.trans (h2 ▸ h3)
    have hHsq : H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) = H := by
      rw [← Real.rpow_add hHpos]
      norm_num
    calc
      X ^ (3 / 4 : ℝ) * X ^ (1 / 500 : ℝ) * X ^ (1 / 500 : ℝ) *
          (X ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ))
          = (X ^ (3 / 4 : ℝ) * X ^ (1 / 500 : ℝ) * X ^ (1 / 500 : ℝ) * X ^ (1 / 2 : ℝ)) *
              H ^ (1 / 2 : ℝ) := by ring
      _ = X * X ^ (254 / 1000 : ℝ) * H ^ (1 / 2 : ℝ) := by rw [hpow_comb]
      _ ≤ X * H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) := by
            have hHnn := Real.rpow_nonneg hHpos.le (1 / 2 : ℝ)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX254 hXpos.le) hHnn
      _ = H * X := by
            calc
              X * H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)
                  = (H ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) * X := by ring
              _ = H * X := by rw [hHsq]
  have hstep1 :
      Ce * (K : ℝ) ^ (3 / 4 : ℝ) * Real.log (K : ℝ) ^ (3 / 4 : ℝ) *
          (Real.sqrt X * Real.sqrt H) ≤
        4500 * Ce * (X ^ (3 / 4 : ℝ) * X ^ (1 / 500 : ℝ) * (Real.sqrt X * Real.sqrt H)) := by
    have h1 :
        (K : ℝ) ^ (3 / 4 : ℝ) * Real.log (K : ℝ) ^ (3 / 4 : ℝ) ≤
          (3 * X ^ (3 / 4 : ℝ)) * (1500 * X ^ (1 / 500 : ℝ)) := by
      have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by
        have : Real.exp 2 ≤ (K : ℝ) := hx0_ge.trans hK_ge_x0
        have h1' : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
        linarith only [this, h1'])
      exact mul_le_mul hK34 hlogK34 (Real.rpow_nonneg hlogK_nn _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 hCe_pos.le
    have h3 := mul_le_mul_of_nonneg_right h2
      (mul_nonneg (Real.sqrt_nonneg X) (Real.sqrt_nonneg H))
    refine (by linarith only [h3] :
      Ce * (K : ℝ) ^ (3 / 4 : ℝ) * Real.log (K : ℝ) ^ (3 / 4 : ℝ) *
          (Real.sqrt X * Real.sqrt H) ≤
        Ce * ((3 * X ^ (3 / 4 : ℝ)) * (1500 * X ^ (1 / 500 : ℝ))) *
          (Real.sqrt X * Real.sqrt H)).trans_eq ?_
    ring
  have hstep2 :
      4500 * Ce * (X ^ (3 / 4 : ℝ) * X ^ (1 / 500 : ℝ) * (Real.sqrt X * Real.sqrt H)) ≤
        6750000 * Ce * dlt H * H * X := by
    have hpos_rhs :
        0 ≤ 4500 * Ce * (X ^ (3 / 4 : ℝ) * X ^ (1 / 500 : ℝ) * (Real.sqrt X * Real.sqrt H)) := by
      positivity
    calc
      4500 * Ce * (X ^ (3 / 4 : ℝ) * X ^ (1 / 500 : ℝ) * (Real.sqrt X * Real.sqrt H))
          ≤ 4500 * Ce * (X ^ (3 / 4 : ℝ) * X ^ (1 / 500 : ℝ) * (Real.sqrt X * Real.sqrt H)) *
              (dlt H * (1500 * X ^ (1 / 500 : ℝ))) := le_mul_of_one_le_right hpos_rhs h1_le_dlt
      _ = 6750000 * Ce * dlt H *
            (X ^ (3 / 4 : ℝ) * X ^ (1 / 500 : ℝ) * X ^ (1 / 500 : ℝ) *
              (Real.sqrt X * Real.sqrt H)) := by ring
      _ ≤ 6750000 * Ce * dlt H * (H * X) :=
            mul_le_mul_of_nonneg_left hX_H_pow (by positivity)
      _ = 6750000 * Ce * dlt H * H * X := by ring
  exact hFourier_bd.trans (hstep1.trans hstep2)

end
end Mr2016

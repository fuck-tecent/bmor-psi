import Mathlib

lemma kc_sf (k : ℕ) :
    (∑' m : ℤ, (if (2:ℝ)^k < (m:ℝ) ∧ (m:ℝ) ≤ 2 * (2:ℝ)^k then
        ((ArithmeticFunction.vonMangoldt (Int.toNat m) : ℝ) : ℂ) else 0))
      = ((∑ n ∈ Finset.Ioc (2^k) (2^(k+1)), ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := by
  rw [tsum_eq_sum (s := (Finset.Ioc (2^k) (2^(k+1))).map Nat.castEmbedding)]
  · rw [Finset.sum_map, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    have h1 : (2:ℝ)^k < (n:ℝ) := by exact_mod_cast hn.1
    have h2 : (n:ℝ) ≤ 2 * (2:ℝ)^k := by
      have : (n:ℝ) ≤ (2:ℝ)^(k+1) := by exact_mod_cast hn.2
      rw [pow_succ] at this; linarith
    simp [h1, h2]
  · intro m hm
    split_ifs with hc
    swap
    · rfl
    exfalso
    obtain ⟨h1, h2⟩ := hc
    apply hm
    have hm0 : 0 ≤ m := by
      have : (0:ℝ) < (m:ℝ) := lt_trans (by positivity) h1
      exact_mod_cast this.le
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    rw [Finset.mem_map]
    refine ⟨n, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
    · have : (2:ℝ)^k < (n:ℝ) := by exact_mod_cast h1
      exact_mod_cast this
    · have : (n:ℝ) ≤ (2:ℝ)^(k+1) := by rw [pow_succ]; push_cast at h2; linarith
      exact_mod_cast this

theorem Conjectures.Cuts.Refute7550df2a8e62f5ed1b2915d0 : ¬ (by
  classical
  exact
    ∀ (K U V : ℝ), 0 < K → 0 < U → 0 < V →
      ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
        let L : ℝ := Real.log X
        let y : ℝ := Real.exp (L^(1/2:ℝ))
        ∀ X' : ℝ, X * L^(-K) ≤ X' → X' ≤ X →
        ∀ N0 : ℤ, X ≤ (N0:ℝ) → (N0:ℝ) ≤ 2 * X →
        ∀ (cstar : ℕ → ℂ) (Q : ℕ → Set ℝ), (∀ e : ℕ, ‖cstar e‖ ≤ 1) → (∀ e : ℕ, Set.OrdConnected (Q e)) →
          let qn : ℕ → ℕ := fun n => n.primeFactors.sup id
          let en : ℕ → ℕ := fun n => n / qn n
          let w : ℕ → ℂ := fun n => if 2 ≤ n then cstar (en n) * (if (qn n : ℝ) ∈ Q (en n) then 1 else 0) else 0
          let ell : ℝ → ℝ := fun t => if X' / 2 ≤ t ∧ t ≤ 4 * X' then 1 / Real.log t else 0
          let f : ℤ → ℂ := fun n => if X' < (n:ℝ) ∧ (n:ℝ) ≤ 2 * X' then (ArithmeticFunction.vonMangoldt (Int.toNat n) : ℂ) else 0
          let g : ℤ → ℂ := fun n => if 2 ≤ n then w (Int.toNat n) * (if y < (qn (Int.toNat n) : ℝ) then 1 else 0) * (ell ((N0:ℝ) - (n:ℝ)) : ℂ) else 0
          let Sf : ℝ → ℂ := fun ϑ => ∑' n : ℤ, f n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ))
          let Sg : ℝ → ℂ := fun ϑ => ∑' n : ℤ, g n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ))
          let Qe : ℕ → Set ℝ := fun e => Q e ∩ {t : ℝ | y < t ∧ ((e.primeFactors.sup id : ℕ) : ℝ) ≤ t}
          let Tb : ℝ → ℂ := fun β => MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Icc X' (2 * X'))) (fun t : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β:ℂ) * (t:ℂ)) / (Real.log t : ℂ))
          let Teb : ℕ → ℝ → ℂ := fun e β => MeasureTheory.integral (MeasureTheory.volume.restrict (Qe e)) (fun t : ℝ => (ell ((N0:ℝ) - (e:ℝ) * t) : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β:ℂ) * (e:ℂ) * (t:ℂ)))
          let err : ℝ := X * Real.exp (-(L^(1/5:ℝ)))
          (∀ (a : ℤ) (d : ℕ) (β : ℝ), 1 ≤ d → (d:ℝ) ≤ (Real.log X')^U → Nat.Coprime (Int.natAbs a) d → |β| ≤ (Real.log X')^V / X' →
            ‖Sf ((a:ℝ)/(d:ℝ) + β) - ((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ) * Tb β‖ ≤ C * err ∧
            ‖Sg ((a:ℝ)/(d:ℝ) + β) - ∑ e ∈ Finset.Icc 1 (Nat.floor (2 * X / y)), cstar e * ((ArithmeticFunction.moebius (d / Nat.gcd d e) : ℤ) : ℂ) / (Nat.totient (d / Nat.gcd d e) : ℂ) * Teb e β‖ ≤ C * err) ∧
          (∀ β : ℝ, β ≠ 0 → ‖Tb β‖ ≤ min X' (1 / ((Real.pi : ℝ) * |β|))) ∧
          (∀ (e : ℕ) (β : ℝ), 1 ≤ e → β ≠ 0 → ‖Teb e β‖ ≤ min (4 * X' / (e:ℝ)) (1 / ((e:ℝ) * |β|)))) := by
  intro h
  obtain ⟨C, hC, X0, h⟩ := h 1 1 1 one_pos one_pos one_pos
  have hT : Filter.Tendsto (fun X : ℝ => C * Real.exp (-(Real.log X)^(1/5:ℝ))) Filter.atTop (nhds (C * 0)) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).comp Real.tendsto_log_atTop))).const_mul C
  have hE : ∀ᶠ X : ℝ in Filter.atTop, X0 ≤ X ∧ 7 ≤ X ∧ 10 ≤ Real.log X ∧ C * Real.exp (-(Real.log X)^(1/5:ℝ)) < 1/10 := by
    filter_upwards [Filter.eventually_ge_atTop X0, Filter.eventually_ge_atTop 7, Real.tendsto_log_atTop.eventually_ge_atTop 10, hT.eventually_lt_const (by norm_num : C * 0 < 1/10)] with X a b c d
    exact ⟨a, b, c, d⟩
  have hP := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually hE
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp hP
  have key : ∀ k, k0 ≤ k → (∑ n ∈ Finset.Ioc (2^k) (2^(k+1)), ArithmeticFunction.vonMangoldt n : ℝ) ≤ (2:ℝ)^k / 5 := by
    intro k hk
    obtain ⟨hX0, h7, hL, hexp⟩ := hk0 k hk
    have hXpos : (0:ℝ) < (2:ℝ)^k := by positivity
    have hy1 : (2:ℝ)^k * Real.log ((2:ℝ)^k) ^ (-(1:ℝ)) ≤ (2:ℝ)^k :=
      mul_le_of_le_one_right hXpos.le (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
    have hy2 : ((1:ℕ):ℝ) ≤ Real.log ((2:ℝ)^k) ^ (1:ℝ) := by rw [Real.rpow_one]; push_cast; linarith
    have hy3 : |(0:ℝ)| ≤ Real.log ((2:ℝ)^k) ^ (1:ℝ) / (2:ℝ)^k := by
      rw [abs_zero]; exact div_nonneg (Real.rpow_nonneg (by linarith) _) hXpos.le
    have h1 := h ((2:ℝ)^k) hX0 ((2:ℝ)^k) hy1 le_rfl ((2:ℤ)^k) (by push_cast; exact le_rfl) (by push_cast; linarith) (fun _ => 0) (fun _ => ∅) (by simp) (fun _ => Set.ordConnected_empty)
    obtain ⟨hA, -, -⟩ := h1
    obtain ⟨h3, -⟩ := hA 0 1 0 le_rfl hy2 (by simp) hy3
    have h4 : ‖(∑' (n : ℤ), (if (2:ℝ) ^ k < (n:ℝ) ∧ (n:ℝ) ≤ 2 * (2:ℝ) ^ k then ((ArithmeticFunction.vonMangoldt n.toNat : ℝ) : ℂ) else 0)) - ∫ (t : ℝ) in Set.Icc ((2:ℝ)^k) (2 * (2:ℝ)^k), (1:ℂ) / ((Real.log t : ℝ) : ℂ)‖ ≤ C * ((2:ℝ)^k * Real.exp (-Real.log ((2:ℝ)^k) ^ (1 / 5 : ℝ))) := by
      simpa using h3
    rw [kc_sf k] at h4
    have h5 : ‖∫ (t : ℝ) in Set.Icc ((2:ℝ)^k) (2 * (2:ℝ)^k), (1:ℂ) / ((Real.log t : ℝ) : ℂ)‖ ≤ (1/10) * (2:ℝ)^k := by
      have hb := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume) (s := Set.Icc ((2:ℝ)^k) (2 * (2:ℝ)^k)) (f := fun t : ℝ => (1:ℂ) / ((Real.log t : ℝ) : ℂ)) (C := 1/10) measure_Icc_lt_top (by
        intro t ht
        have hlt : 10 ≤ Real.log t := le_trans hL (Real.log_le_log hXpos ht.1)
        rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
      rw [Real.volume_real_Icc_of_le (by linarith)] at hb
      calc _ ≤ _ := hb
        _ = _ := by ring
    have hD : (0:ℝ) ≤ ∑ n ∈ Finset.Ioc (2^k) (2^(k+1)), ArithmeticFunction.vonMangoldt n :=
      Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
    have h6 := norm_sub_norm_le ((∑ n ∈ Finset.Ioc (2^k) (2^(k+1)), ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) (∫ (t : ℝ) in Set.Icc ((2:ℝ)^k) (2 * (2:ℝ)^k), (1:ℂ) / ((Real.log t : ℝ) : ℂ))
    rw [Complex.norm_real, Real.norm_of_nonneg hD] at h6
    have h7 : C * ((2:ℝ)^k * Real.exp (-Real.log ((2:ℝ)^k) ^ (1 / 5 : ℝ))) ≤ (2:ℝ)^k * (1/10) := by
      calc _ = (2:ℝ)^k * (C * Real.exp (-Real.log ((2:ℝ)^k) ^ (1 / 5 : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hexp.le hXpos.le
    linarith
  have tele : ∀ m, k0 ≤ m → (∑ n ∈ Finset.Ioc 0 (2^m), ArithmeticFunction.vonMangoldt n : ℝ) ≤ (∑ n ∈ Finset.Ioc 0 (2^k0), ArithmeticFunction.vonMangoldt n : ℝ) + (2:ℝ)^m / 5 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => linarith [pow_pos (by norm_num : (0:ℝ) < 2) k0]
    | succ m hm ih =>
      have hc : (∑ n ∈ Finset.Ioc 0 (2^m), ArithmeticFunction.vonMangoldt n : ℝ) + (∑ n ∈ Finset.Ioc (2^m) (2^(m+1)), ArithmeticFunction.vonMangoldt n : ℝ) = (∑ n ∈ Finset.Ioc 0 (2^(m+1)), ArithmeticFunction.vonMangoldt n : ℝ) :=
        Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
      have hk := key m hm
      have e : (2:ℝ)^(m+1) = 2 * (2:ℝ)^m := by ring
      linarith
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (3 * (∑ n ∈ Finset.Ioc 0 (2^k0), ArithmeticFunction.vonMangoldt n : ℝ)) (by norm_num : (1:ℝ) < 2)
  have hm : k0 ≤ k0 + j := Nat.le_add_right _ _
  have h7 : (7:ℝ) ≤ (2:ℝ)^(k0+j) := (hk0 (k0+j) hm).2.1
  have h7' : 7 ≤ 2^(k0+j) := by exact_mod_cast h7
  have hlow := Chebyshev.psi_ge_of_seven_le h7'
  rw [Chebyshev.psi, Nat.floor_natCast] at hlow
  push_cast at hlow
  have ht := tele (k0+j) hm
  have hl2 : (0.69:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hpow : (2:ℝ)^j ≤ (2:ℝ)^(k0+j) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
  have hpos : (0:ℝ) < (2:ℝ)^(k0+j) := by positivity
  have hprod : 0.69 * (2:ℝ)^(k0+j) ≤ (2:ℝ)^(k0+j) * Real.log 2 := by nlinarith
  linarith

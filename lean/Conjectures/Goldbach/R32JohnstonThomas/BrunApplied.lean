import Conjectures.Goldbach.R32JohnstonThomas.SieveBounds

open Finset BigOperators

namespace R32JT

/-- Applied Brun lower sieve bound on `𝒜` with sifting limit `z`. -/
lemma brun_lower_sieve_bound {C K_mert : ℝ} (hC : 0 < C) (hK : 0 < K_mert)
    (hprog : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {k q0 n X a0 z : ℕ} {Dmax : ℝ}
    (hk : 2 ≤ k) (hX2 : 2 ≤ X) (hn1 : 1 ≤ n)
    (hq0_4 : 4 ≤ q0) (hq0_2000 : 2000 * k + 2 ≤ q0) (hq0_pow : k ^ 2000 ≤ q0)
    (hqz : q0 ≤ z) (hDmax1 : 1 ≤ Dmax)
    (hDmax_lo : (z : ℝ) ^ (sLo (k.divisors.card : ℝ)) ≤ Dmax)
    (hsmall_q0 : 4 * (k.divisors.card : ℝ) / (q0 : ℝ) + K_mert * (q0 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 10000)
    (hmert : ∀ a b : ℕ, 3 ≤ a → a ≤ b →
      (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (rho k n p : ℝ) / ((p : ℝ) - 1)) ≤
        (k.divisors.card : ℝ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) +
          K_mert * (a : ℝ) ^ (-(1 / 4 : ℝ)))
    (hXk : ∀ j ≤ X, j ^ k < n) (ha0 : Nat.Coprime a0 (smallMod k q0)) :
    let M0 := smallMod k q0
    let 𝒜 := (Finset.Icc 1 X).filter (fun j => j % M0 = a0 % M0 ∧ Nat.Coprime j n)
    (995 / 1000 : ℝ) * ((X : ℝ) / (Nat.totient M0 : ℝ)) * sieveV k n q0 z -
      Dmax * (Dmax ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
        (Real.log (2 * (M0 : ℝ) * Dmax * (X : ℝ))) ^ 2 +
        ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) ≤
      ∑ j ∈ 𝒜.filter (fun j => ∀ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ p ∣ (n - j ^ k)),
        ArithmeticFunction.vonMangoldt j := by
  intro M0 𝒜
  have hdk_pos : (0 : ℝ) < (k.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  obtain ⟨R, I, hdisj, htot, hblk, hpref⟩ :=
    exists_geom_blocks q0 z (gammaLo (k.divisors.card : ℝ)) (by omega) hqz
      (gammaLo_pos _) (gammaLo_lt_one hdk_pos)
  let m (r : ℕ) : ℕ := 3 + 2 * r
  have hmono : ∀ i j, i ≤ j → m i ≤ m j := fun i j hij => by dsimp only [m]; omega
  have hodd : ∀ r < R, Odd (m r) := fun r _ => ⟨r + 1, by dsimp only [m]; omega⟩
  let g (p : ℕ) : ℝ := (rho k n p : ℝ) / ((p : ℝ) - 1)
  let Y : ℝ := (X : ℝ) / (Nat.totient M0 : ℝ)
  let err (D : Finset ℕ) : ℝ :=
    (rho k n (∏ p ∈ D, p) : ℝ) * C * Real.sqrt (X : ℝ) *
      (Real.log (2 * (M0 : ℝ) * ((∏ p ∈ D, p : ℕ) : ℝ) * (X : ℝ))) ^ 2 +
      ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ)
  have happrox : ∀ D ∈ (totalSet I R).powerset.filter (brunValid I m R),
      |(∑ j ∈ 𝒜.filter (fun j => ∀ p ∈ D, p ∣ (n - j ^ k)), ArithmeticFunction.vonMangoldt j) -
        Y * (∏ p ∈ D, g p)| ≤ err D := by
    intro D hD
    have hDsub : D ⊆ (Finset.Ioc q0 z).filter Nat.Prime := by
      rw [← htot]; exact mem_powerset.mp (mem_filter.mp hD).1
    have hDpr : ∀ p ∈ D, p.Prime ∧ q0 < p := fun p hp =>
      ⟨(mem_filter.mp (hDsub hp)).2, (mem_Ioc.mp (mem_filter.mp (hDsub hp)).1).1⟩
    exact ap_sieve_approx hC hprog (by omega) hX2 hn1 hXk ha0 D hDpr
  have hsieve := (brun_sieve_bounds 𝒜 ArithmeticFunction.vonMangoldt (fun p j => p ∣ (n - j ^ k))
    (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) I m R hdisj hmono Y
    (by positivity) g err happrox).2 hodd
  rw [htot] at hsieve
  -- Lower bound main term `M >= (995 / 1000) * sieveV k n q0 z`
  have hg_bd : ∀ p ∈ totalSet I R, 0 ≤ g p ∧ g p ≤ 1 / 2000 := by
    intro p hp; rw [htot] at hp
    exact rho_div_le_of_gt' (by omega) hq0_2000 (mem_filter.mp hp).2 (mem_Ioc.mp (mem_filter.mp hp).1).1
  have hM_err := brun_main_term_error I m R g hdisj hmono (fun p hp => ⟨(hg_bd p hp).1, by linarith [(hg_bd p hp).2]⟩)
  dsimp only at hM_err
  have hpref_g := prefix_sum_g_le hq0_4 hqz hdk_pos (by norm_num : (0 : ℝ) < 4199 / 10000) hK
    (by linarith : 4 * (k.divisors.card : ℝ) / (q0 : ℝ) + K_mert * (q0 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 42 / 100 - 4199 / 10000)
    hmert hpref
  have hV_eq : ∏ p ∈ totalSet I R, (1 - g p) = sieveV k n q0 z := by rw [htot]; rfl
  have hV_nn : 0 ≤ sieveV k n q0 z := (sieveV_pos (by omega) hq0_2000).le
  have herr_sum_le : (∑ r ∈ Finset.range R,
      ((∑ p ∈ prefixSet I r, g p) ^ (m r + 1) / ((m r + 1).factorial : ℝ)) *
        (∏ p ∈ prefixSet I r, (1 - g p)⁻¹)) ≤ 5 / 1000 := by
    calc
      (∑ r ∈ Finset.range R,
          ((∑ p ∈ prefixSet I r, g p) ^ (m r + 1) / ((m r + 1).factorial : ℝ)) *
            (∏ p ∈ prefixSet I r, (1 - g p)⁻¹))
          ≤ ∑ r ∈ Finset.range R, brunTerm 3 (42 / 100) r := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hrlt : r < R := mem_range.mp hr
            have hpr_sub : prefixSet I r ⊆ totalSet I R := subset_prefixSet_of_lt hrlt
            have hS_nn : 0 ≤ ∑ p ∈ prefixSet I r, g p :=
              Finset.sum_nonneg fun p hp => (hg_bd p (hpr_sub hp)).1
            have hS_le : ∑ p ∈ prefixSet I r, g p ≤ ((r + 1 : ℕ) : ℝ) * (42 / 100) := hpref_g r hrlt
            have hpow_le : (∑ p ∈ prefixSet I r, g p) ^ (m r + 1) / ((m r + 1).factorial : ℝ) ≤
                (((r + 1 : ℕ) : ℝ) * (42 / 100)) ^ (3 + 1 + 2 * r) / ((3 + 1 + 2 * r).factorial : ℝ) := by
              rw [show m r + 1 = 3 + 1 + 2 * r by dsimp only [m]; omega]
              exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hS_nn hS_le _) (by positivity)
            have hexp_le : (∏ p ∈ prefixSet I r, (1 - g p)⁻¹) ≤
                Real.exp (((r + 1 : ℕ) : ℝ) * (42 / 100) * (1001 / 1000)) :=
              (prod_inv_one_sub_le_exp (prefixSet I r) g (fun p hp => hg_bd p (hpr_sub hp))).trans
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hS_le (by norm_num)))
            have hprod_nn : 0 ≤ ∏ p ∈ prefixSet I r, (1 - g p)⁻¹ :=
              Finset.prod_nonneg fun p hp => inv_nonneg.mpr (by linarith [(hg_bd p (hpr_sub hp)).2])
            exact mul_le_mul hpow_le hexp_le hprod_nn (by positivity)
      _ ≤ 5 / 1000 := sum_brunTerm_lower_le R
  rw [hV_eq] at hM_err
  have hM_ge : (995 / 1000 : ℝ) * sieveV k n q0 z ≤
      ∑ D ∈ ((Finset.Ioc q0 z).filter Nat.Prime).powerset.filter (brunValid I m R),
        (-1 : ℝ) ^ D.card * (∏ p ∈ D, g p) := by
    rw [← htot]
    have h1 := (abs_le.mp hM_err).1
    have h2 := mul_le_mul_of_nonneg_left herr_sum_le hV_nn
    linarith
  -- Upper bound error sum `E`
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast smallMod_pos k q0
  have hE_le : (∑ D ∈ ((Finset.Ioc q0 z).filter Nat.Prime).powerset.filter (brunValid I m R), err D) ≤
      Dmax * (Dmax ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
        (Real.log (2 * (M0 : ℝ) * Dmax * (X : ℝ))) ^ 2 +
        ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
    have hvalid_prod : ∀ D ∈ ((Finset.Ioc q0 z).filter Nat.Prime).powerset.filter (brunValid I m R),
        D ⊆ (Finset.Ioc q0 z).filter Nat.Prime ∧ (∏ p ∈ D, (p : ℝ)) ≤ Dmax := by
      intro D hD
      have hDsub : D ⊆ totalSet I R := by rw [htot]; exact mem_powerset.mp (mem_filter.mp hD).1
      have hDval : brunValid I m R D := (mem_filter.mp hD).2
      have h1 := prod_valid_le_rpow (by exact_mod_cast (show 1 ≤ z by omega))
        (gammaLo_pos _) (gammaLo_lt_one hdk_pos) hdisj hblk hDsub hDval
      exact ⟨htot ▸ hDsub, h1.trans (by simpa only [sLo, Nat.cast_ofNat] using hDmax_lo)⟩
    have hpt : ∀ D ∈ ((Finset.Ioc q0 z).filter Nat.Prime).powerset.filter (brunValid I m R),
        err D ≤ Dmax ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
          (Real.log (2 * (M0 : ℝ) * Dmax * (X : ℝ))) ^ 2 +
          ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
      intro D hD
      obtain ⟨hDP, hple⟩ := hvalid_prod D hD
      have hDpr : ∀ p ∈ D, p.Prime ∧ q0 < p := fun p hp =>
        ⟨(mem_filter.mp (hDP hp)).2, (mem_Ioc.mp (mem_filter.mp (hDP hp)).1).1⟩
      have hrho : (rho k n (∏ p ∈ D, p) : ℝ) ≤ Dmax ^ (1 / 2000 : ℝ) :=
        (rho_prod_le_rpow (by omega) hq0_pow D hDpr).trans
          (Real.rpow_le_rpow (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p) hple (by norm_num))
      have hd_pos : (0 : ℝ) < ((∏ p ∈ D, p : ℕ) : ℝ) := by
        exact_mod_cast Finset.prod_pos fun p hp => (hDpr p hp).1.pos
      have hd_ge1 : (1 : ℝ) ≤ ((∏ p ∈ D, p : ℕ) : ℝ) := by
        exact_mod_cast Finset.one_le_prod fun p hp => (hDpr p hp).1.one_le
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      have hM01 : (1 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast smallMod_pos k q0
      have hlog_nn : 0 ≤ Real.log (2 * (M0 : ℝ) * ((∏ p ∈ D, p : ℕ) : ℝ) * (X : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (M0 : ℝ) * ((∏ p ∈ D, p : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hM01 hd_ge1
        have h2 : (1 : ℝ) ≤ ((M0 : ℝ) * ((∏ p ∈ D, p : ℕ) : ℝ)) * (X : ℝ) := one_le_mul_of_one_le_of_one_le h1 hX1
        exact Real.log_nonneg (by linarith only [h2])
      have hlog_le : Real.log (2 * (M0 : ℝ) * ((∏ p ∈ D, p : ℕ) : ℝ) * (X : ℝ)) ≤
          Real.log (2 * (M0 : ℝ) * Dmax * (X : ℝ)) := by
        refine Real.log_le_log (by positivity) ?_
        have hple' : ((∏ p ∈ D, p : ℕ) : ℝ) ≤ Dmax := by simpa only [Nat.cast_prod] using hple
        have h1 := mul_le_mul_of_nonneg_left hple' (by positivity : (0 : ℝ) ≤ 2 * (M0 : ℝ))
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have hsq_le := pow_le_pow_left₀ hlog_nn hlog_le 2
      have hmul1 : (rho k n (∏ p ∈ D, p) : ℝ) * C * Real.sqrt (X : ℝ) ≤
          Dmax ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) := by
        have := mul_le_mul_of_nonneg_right hrho (by positivity : 0 ≤ C * Real.sqrt (X : ℝ))
        linarith
      have hmul2 := mul_le_mul hmul1 hsq_le (sq_nonneg _) (by positivity)
      dsimp only [err]
      linarith
    have hcard := card_subsets_prod_le (fun p hp => (mem_filter.mp hp).2) (by linarith)
      (((Finset.Ioc q0 z).filter Nat.Prime).powerset.filter (brunValid I m R)) hvalid_prod
    have hbound_nn : 0 ≤ Dmax ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
        (Real.log (2 * (M0 : ℝ) * Dmax * (X : ℝ))) ^ 2 +
        ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      positivity
    calc
      (∑ D ∈ ((Finset.Ioc q0 z).filter Nat.Prime).powerset.filter (brunValid I m R), err D)
          ≤ ∑ _D ∈ ((Finset.Ioc q0 z).filter Nat.Prime).powerset.filter (brunValid I m R),
              (Dmax ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
                (Real.log (2 * (M0 : ℝ) * Dmax * (X : ℝ))) ^ 2 +
                ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := Finset.sum_le_sum hpt
      _ = ((((Finset.Ioc q0 z).filter Nat.Prime).powerset.filter (brunValid I m R)).card : ℝ) *
            (Dmax ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
              (Real.log (2 * (M0 : ℝ) * Dmax * (X : ℝ))) ^ 2 +
              ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Dmax * (Dmax ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
            (Real.log (2 * (M0 : ℝ) * Dmax * (X : ℝ))) ^ 2 +
            ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard hbound_nn
  have hYM : (995 / 1000 : ℝ) * Y * sieveV k n q0 z ≤
      Y * ∑ D ∈ ((Finset.Ioc q0 z).filter Nat.Prime).powerset.filter (brunValid I m R),
        (-1 : ℝ) ^ D.card * (∏ p ∈ D, g p) := by
    have := mul_le_mul_of_nonneg_left hM_ge (by positivity : 0 ≤ Y)
    linarith
  linarith

/-- Applied Brun upper sieve bound on `𝒜_q` for a single prime `q > z >= w`. -/
lemma brun_upper_sieve_bound_single {C K_mert : ℝ} (hC : 0 < C) (hK : 0 < K_mert)
    (hprog : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {k q0 n X a0 w z q : ℕ} {Dmax Dtot : ℝ}
    (hk : 2 ≤ k) (hX2 : 2 ≤ X) (hn1 : 1 ≤ n)
    (hq0_4 : 4 ≤ q0) (hq0_2000 : 2000 * k + 2 ≤ q0) (hq0_pow : k ^ 2000 ≤ q0)
    (hqw : q0 ≤ w) (hwz : w ≤ z) (hzq : z < q) (hqp : q.Prime)
    (hDmax1 : 1 ≤ Dmax) (hDtot1 : 1 ≤ Dtot)
    (hDmax_hi : (w : ℝ) ^ (sHi (k.divisors.card : ℝ)) ≤ Dmax)
    (hqD : (q : ℝ) * Dmax ≤ Dtot)
    (hsmall_q0 : 4 * (k.divisors.card : ℝ) / (q0 : ℝ) + K_mert * (q0 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 10000)
    (hmert : ∀ a b : ℕ, 3 ≤ a → a ≤ b →
      (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (rho k n p : ℝ) / ((p : ℝ) - 1)) ≤
        (k.divisors.card : ℝ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) +
          K_mert * (a : ℝ) ^ (-(1 / 4 : ℝ)))
    (hXk : ∀ j ≤ X, j ^ k < n) (ha0 : Nat.Coprime a0 (smallMod k q0)) :
    let M0 := smallMod k q0
    let 𝒜 := (Finset.Icc 1 X).filter (fun j => j % M0 = a0 % M0 ∧ Nat.Coprime j n)
    (∑ j ∈ (𝒜.filter (fun j => q ∣ (n - j ^ k))).filter
        (fun j => ∀ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ p ∣ (n - j ^ k)),
        ArithmeticFunction.vonMangoldt j) ≤
      (1053 / 1000 : ℝ) * ((X : ℝ) / (Nat.totient M0 : ℝ)) *
        ((rho k n q : ℝ) / ((q : ℝ) - 1)) * sieveV k n q0 w +
      Dmax * (Dtot ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
        (Real.log (2 * (M0 : ℝ) * Dtot * (X : ℝ))) ^ 2 +
        ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
  intro M0 𝒜
  -- First replace sifting limit `z` by smaller `w <= z`
  have hmono_sift : (∑ j ∈ (𝒜.filter (fun j => q ∣ (n - j ^ k))).filter
        (fun j => ∀ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ p ∣ (n - j ^ k)),
        ArithmeticFunction.vonMangoldt j) ≤
      ∑ j ∈ (𝒜.filter (fun j => q ∣ (n - j ^ k))).filter
        (fun j => ∀ p ∈ (Finset.Ioc q0 w).filter Nat.Prime, ¬ p ∣ (n - j ^ k)),
        ArithmeticFunction.vonMangoldt j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ =>
      ArithmeticFunction.vonMangoldt_nonneg
    obtain ⟨hj1, hno⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj1, fun p hp => hno p ?_⟩
    obtain ⟨hIoc, hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hIoc).1, (mem_Ioc.mp hIoc).2.trans hwz⟩, hpr⟩
  refine hmono_sift.trans ?_
  have hdk_pos : (0 : ℝ) < (k.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  obtain ⟨R, I, hdisj, htot, hblk, hpref⟩ :=
    exists_geom_blocks q0 w (gammaHi (k.divisors.card : ℝ)) (by omega) hqw
      (gammaHi_pos _) (gammaHi_lt_one hdk_pos)
  let m (r : ℕ) : ℕ := 2 + 2 * r
  have hmono : ∀ i j, i ≤ j → m i ≤ m j := fun i j hij => by dsimp only [m]; omega
  have heven : ∀ r < R, Even (m r) := fun r _ => ⟨r + 1, by dsimp only [m]; omega⟩
  let g (p : ℕ) : ℝ := (rho k n p : ℝ) / ((p : ℝ) - 1)
  let Yq : ℝ := ((X : ℝ) / (Nat.totient M0 : ℝ)) * g q
  have hYq_nn : 0 ≤ Yq := by
    have : (0 : ℝ) ≤ g q := (rho_div_le_of_gt' (by omega) hq0_2000 hqp (by omega)).1
    dsimp only [Yq]; positivity
  let err (D : Finset ℕ) : ℝ :=
    (rho k n (∏ p ∈ insert q D, p) : ℝ) * C * Real.sqrt (X : ℝ) *
      (Real.log (2 * (M0 : ℝ) * ((∏ p ∈ insert q D, p : ℕ) : ℝ) * (X : ℝ))) ^ 2 +
      ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ)
  have happrox : ∀ D ∈ (totalSet I R).powerset.filter (brunValid I m R),
      |(∑ j ∈ (𝒜.filter (fun j => q ∣ (n - j ^ k))).filter (fun j => ∀ p ∈ D, p ∣ (n - j ^ k)),
          ArithmeticFunction.vonMangoldt j) - Yq * (∏ p ∈ D, g p)| ≤ err D := by
    intro D hD
    have hDsub : D ⊆ (Finset.Ioc q0 w).filter Nat.Prime := by
      rw [← htot]; exact mem_powerset.mp (mem_filter.mp hD).1
    have hq_not_D : q ∉ D := fun hqD => by
      have := (mem_Ioc.mp (mem_filter.mp (hDsub hqD)).1).2; omega
    have hfilt_eq : (𝒜.filter (fun j => q ∣ (n - j ^ k))).filter (fun j => ∀ p ∈ D, p ∣ (n - j ^ k)) =
        𝒜.filter (fun j => ∀ p ∈ insert q D, p ∣ (n - j ^ k)) := by
      ext j; simp only [mem_filter, mem_insert, forall_eq_or_imp]; tauto
    have hprod_eq : Yq * (∏ p ∈ D, g p) =
        ((X : ℝ) / (Nat.totient M0 : ℝ)) * (∏ p ∈ insert q D, g p) := by
      rw [Finset.prod_insert hq_not_D]; dsimp only [Yq]; ring
    rw [hfilt_eq, hprod_eq]
    have hDpr : ∀ p ∈ insert q D, p.Prime ∧ q0 < p := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hpD
      · exact ⟨hqp, by omega⟩
      · exact ⟨(mem_filter.mp (hDsub hpD)).2, (mem_Ioc.mp (mem_filter.mp (hDsub hpD)).1).1⟩
    exact ap_sieve_approx hC hprog (by omega) hX2 hn1 hXk ha0 (insert q D) hDpr
  have hsieve := (brun_sieve_bounds (𝒜.filter (fun j => q ∣ (n - j ^ k)))
    ArithmeticFunction.vonMangoldt (fun p j => p ∣ (n - j ^ k))
    (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) I m R hdisj hmono Yq
    hYq_nn g err happrox).1 heven
  rw [htot] at hsieve
  -- Upper bound main term `M <= (1053 / 1000) * sieveV k n q0 w`
  have hg_bd : ∀ p ∈ totalSet I R, 0 ≤ g p ∧ g p ≤ 1 / 2000 := by
    intro p hp; rw [htot] at hp
    exact rho_div_le_of_gt' (by omega) hq0_2000 (mem_filter.mp hp).2 (mem_Ioc.mp (mem_filter.mp hp).1).1
  have hM_err := brun_main_term_error I m R g hdisj hmono (fun p hp => ⟨(hg_bd p hp).1, by linarith [(hg_bd p hp).2]⟩)
  dsimp only at hM_err
  have hpref_g := prefix_sum_g_le hq0_4 hqw hdk_pos (by norm_num : (0 : ℝ) < 4499 / 10000) hK
    (by linarith : 4 * (k.divisors.card : ℝ) / (q0 : ℝ) + K_mert * (q0 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 45 / 100 - 4499 / 10000)
    hmert hpref
  have hV_eq : ∏ p ∈ totalSet I R, (1 - g p) = sieveV k n q0 w := by rw [htot]; rfl
  have hV_nn : 0 ≤ sieveV k n q0 w := (sieveV_pos (by omega) hq0_2000).le
  have herr_sum_le : (∑ r ∈ Finset.range R,
      ((∑ p ∈ prefixSet I r, g p) ^ (m r + 1) / ((m r + 1).factorial : ℝ)) *
        (∏ p ∈ prefixSet I r, (1 - g p)⁻¹)) ≤ 53 / 1000 := by
    calc
      (∑ r ∈ Finset.range R,
          ((∑ p ∈ prefixSet I r, g p) ^ (m r + 1) / ((m r + 1).factorial : ℝ)) *
            (∏ p ∈ prefixSet I r, (1 - g p)⁻¹))
          ≤ ∑ r ∈ Finset.range R, brunTerm 2 (45 / 100) r := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hrlt : r < R := mem_range.mp hr
            have hpr_sub : prefixSet I r ⊆ totalSet I R := subset_prefixSet_of_lt hrlt
            have hS_nn : 0 ≤ ∑ p ∈ prefixSet I r, g p :=
              Finset.sum_nonneg fun p hp => (hg_bd p (hpr_sub hp)).1
            have hS_le : ∑ p ∈ prefixSet I r, g p ≤ ((r + 1 : ℕ) : ℝ) * (45 / 100) := hpref_g r hrlt
            have hpow_le : (∑ p ∈ prefixSet I r, g p) ^ (m r + 1) / ((m r + 1).factorial : ℝ) ≤
                (((r + 1 : ℕ) : ℝ) * (45 / 100)) ^ (2 + 1 + 2 * r) / ((2 + 1 + 2 * r).factorial : ℝ) := by
              rw [show m r + 1 = 2 + 1 + 2 * r by dsimp only [m]; omega]
              exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hS_nn hS_le _) (by positivity)
            have hexp_le : (∏ p ∈ prefixSet I r, (1 - g p)⁻¹) ≤
                Real.exp (((r + 1 : ℕ) : ℝ) * (45 / 100) * (1001 / 1000)) :=
              (prod_inv_one_sub_le_exp (prefixSet I r) g (fun p hp => hg_bd p (hpr_sub hp))).trans
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hS_le (by norm_num)))
            have hprod_nn : 0 ≤ ∏ p ∈ prefixSet I r, (1 - g p)⁻¹ :=
              Finset.prod_nonneg fun p hp => inv_nonneg.mpr (by linarith [(hg_bd p (hpr_sub hp)).2])
            exact mul_le_mul hpow_le hexp_le hprod_nn (by positivity)
      _ ≤ 53 / 1000 := sum_brunTerm_upper_le R
  rw [hV_eq] at hM_err
  have hM_le : (∑ D ∈ ((Finset.Ioc q0 w).filter Nat.Prime).powerset.filter (brunValid I m R),
        (-1 : ℝ) ^ D.card * (∏ p ∈ D, g p)) ≤ (1053 / 1000 : ℝ) * sieveV k n q0 w := by
    rw [← htot]
    have h1 := (abs_le.mp hM_err).2
    have h2 := mul_le_mul_of_nonneg_left herr_sum_le hV_nn
    linarith
  -- Upper bound error sum `E`
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast smallMod_pos k q0
  have hE_le : (∑ D ∈ ((Finset.Ioc q0 w).filter Nat.Prime).powerset.filter (brunValid I m R), err D) ≤
      Dmax * (Dtot ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
        (Real.log (2 * (M0 : ℝ) * Dtot * (X : ℝ))) ^ 2 +
        ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
    have hvalid_prod : ∀ D ∈ ((Finset.Ioc q0 w).filter Nat.Prime).powerset.filter (brunValid I m R),
        D ⊆ (Finset.Ioc q0 w).filter Nat.Prime ∧ (∏ p ∈ D, (p : ℝ)) ≤ Dmax := by
      intro D hD
      have hDsub : D ⊆ totalSet I R := by rw [htot]; exact mem_powerset.mp (mem_filter.mp hD).1
      have hDval : brunValid I m R D := (mem_filter.mp hD).2
      have h1 := prod_valid_le_rpow (by exact_mod_cast (show 1 ≤ w by omega))
        (gammaHi_pos _) (gammaHi_lt_one hdk_pos) hdisj hblk hDsub hDval
      exact ⟨htot ▸ hDsub, h1.trans (by simpa only [sHi, Nat.cast_ofNat] using hDmax_hi)⟩
    have hpt : ∀ D ∈ ((Finset.Ioc q0 w).filter Nat.Prime).powerset.filter (brunValid I m R),
        err D ≤ Dtot ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
          (Real.log (2 * (M0 : ℝ) * Dtot * (X : ℝ))) ^ 2 +
          ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
      intro D hD
      obtain ⟨hDP, hple⟩ := hvalid_prod D hD
      have hq_not_D : q ∉ D := fun hqD => by
        have := (mem_Ioc.mp (mem_filter.mp (hDP hqD)).1).2; omega
      have hDpr : ∀ p ∈ insert q D, p.Prime ∧ q0 < p := by
        intro p hp
        rcases mem_insert.mp hp with rfl | hpD
        · exact ⟨hqp, by omega⟩
        · exact ⟨(mem_filter.mp (hDP hpD)).2, (mem_Ioc.mp (mem_filter.mp (hDP hpD)).1).1⟩
      have hprod_tot : (∏ p ∈ insert q D, (p : ℝ)) ≤ Dtot := by
        rw [Finset.prod_insert hq_not_D]
        exact (mul_le_mul_of_nonneg_left hple (Nat.cast_nonneg q)).trans hqD
      have hrho : (rho k n (∏ p ∈ insert q D, p) : ℝ) ≤ Dtot ^ (1 / 2000 : ℝ) :=
        (rho_prod_le_rpow (by omega) hq0_pow (insert q D) hDpr).trans
          (Real.rpow_le_rpow (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p) hprod_tot (by norm_num))
      have hd_pos : (0 : ℝ) < ((∏ p ∈ insert q D, p : ℕ) : ℝ) := by
        exact_mod_cast Finset.prod_pos fun p hp => (hDpr p hp).1.pos
      have hd_ge1 : (1 : ℝ) ≤ ((∏ p ∈ insert q D, p : ℕ) : ℝ) := by
        exact_mod_cast Finset.one_le_prod fun p hp => (hDpr p hp).1.one_le
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      have hM01 : (1 : ℝ) ≤ (M0 : ℝ) := by exact_mod_cast smallMod_pos k q0
      have hlog_nn : 0 ≤ Real.log (2 * (M0 : ℝ) * ((∏ p ∈ insert q D, p : ℕ) : ℝ) * (X : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (M0 : ℝ) * ((∏ p ∈ insert q D, p : ℕ) : ℝ) := one_le_mul_of_one_le_of_one_le hM01 hd_ge1
        have h2 : (1 : ℝ) ≤ ((M0 : ℝ) * ((∏ p ∈ insert q D, p : ℕ) : ℝ)) * (X : ℝ) := one_le_mul_of_one_le_of_one_le h1 hX1
        exact Real.log_nonneg (by linarith only [h2])
      have hlog_le : Real.log (2 * (M0 : ℝ) * ((∏ p ∈ insert q D, p : ℕ) : ℝ) * (X : ℝ)) ≤
          Real.log (2 * (M0 : ℝ) * Dtot * (X : ℝ)) := by
        refine Real.log_le_log (by positivity) ?_
        have hple' : ((∏ p ∈ insert q D, p : ℕ) : ℝ) ≤ Dtot := by simpa only [Nat.cast_prod] using hprod_tot
        have h1 := mul_le_mul_of_nonneg_left hple' (by positivity : (0 : ℝ) ≤ 2 * (M0 : ℝ))
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have hsq_le := pow_le_pow_left₀ hlog_nn hlog_le 2
      have hmul1 : (rho k n (∏ p ∈ insert q D, p) : ℝ) * C * Real.sqrt (X : ℝ) ≤
          Dtot ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) := by
        have := mul_le_mul_of_nonneg_right hrho (by positivity : 0 ≤ C * Real.sqrt (X : ℝ))
        linarith
      have hmul2 := mul_le_mul hmul1 hsq_le (sq_nonneg _) (by positivity)
      dsimp only [err]
      linarith
    have hcard := card_subsets_prod_le (fun p hp => (mem_filter.mp hp).2) (by linarith)
      (((Finset.Ioc q0 w).filter Nat.Prime).powerset.filter (brunValid I m R)) hvalid_prod
    have hbound_nn : 0 ≤ Dtot ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
        (Real.log (2 * (M0 : ℝ) * Dtot * (X : ℝ))) ^ 2 +
        ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
      have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      positivity
    calc
      (∑ D ∈ ((Finset.Ioc q0 w).filter Nat.Prime).powerset.filter (brunValid I m R), err D)
          ≤ ∑ _D ∈ ((Finset.Ioc q0 w).filter Nat.Prime).powerset.filter (brunValid I m R),
              (Dtot ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
                (Real.log (2 * (M0 : ℝ) * Dtot * (X : ℝ))) ^ 2 +
                ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := Finset.sum_le_sum hpt
      _ = ((((Finset.Ioc q0 w).filter Nat.Prime).powerset.filter (brunValid I m R)).card : ℝ) *
            (Dtot ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
              (Real.log (2 * (M0 : ℝ) * Dtot * (X : ℝ))) ^ 2 +
              ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Dmax * (Dtot ^ (1 / 2000 : ℝ) * C * Real.sqrt (X : ℝ) *
            (Real.log (2 * (M0 : ℝ) * Dtot * (X : ℝ))) ^ 2 +
            ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard hbound_nn
  have hYM : Yq * (∑ D ∈ ((Finset.Ioc q0 w).filter Nat.Prime).powerset.filter (brunValid I m R),
        (-1 : ℝ) ^ D.card * (∏ p ∈ D, g p)) ≤
      (1053 / 1000 : ℝ) * ((X : ℝ) / (Nat.totient M0 : ℝ)) * g q * sieveV k n q0 w := by
    have := mul_le_mul_of_nonneg_left hM_le hYq_nn
    dsimp only [Yq] at this
    linarith
  linarith

/-- Helper: for any `e > 0` and `B > 0`, there exists `X0` such that `B <= ⌊X^e⌋₊` for `X >= X0`. -/
lemma exists_floor_rpow_ge (e : ℝ) (he : 0 < e) (B : ℕ) :
    ∃ X0 : ℕ, 3 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X → B ≤ ⌊(X : ℝ) ^ e⌋₊ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (((B + 1 : ℕ) : ℝ) ^ (1 / e))
  refine ⟨max N 3, le_max_right _ _, fun X hX => ?_⟩
  have hXN : ((B + 1 : ℕ) : ℝ) ^ (1 / e) ≤ (X : ℝ) :=
    hN.le.trans (by exact_mod_cast (le_trans (le_max_left N 3) hX))
  have hpow := Real.rpow_le_rpow (by positivity) hXN he.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one] at hpow
  have hB : (B : ℝ) ≤ (X : ℝ) ^ e := le_trans (by exact_mod_cast Nat.le_succ B) hpow
  exact Nat.le_floor hB

/-- Helper: asymptotic comparison of `log ⌊X^a⌋₊` with `a * log X`. -/
lemma log_floor_rpow_bounds {X : ℕ} {a : ℝ} (ha : 0 < a) (hXa : (2 : ℝ) ≤ (X : ℝ) ^ a) :
    a * Real.log (X : ℝ) - Real.log 2 ≤ Real.log ((⌊(X : ℝ) ^ a⌋₊ : ℕ) : ℝ) ∧
    Real.log ((⌊(X : ℝ) ^ a⌋₊ : ℕ) : ℝ) ≤ a * Real.log (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    by_contra h0
    have hX0 : X = 0 := by
      have : (X : ℝ) ≤ 0 := le_of_not_gt h0
      have : (X : ℝ) = 0 := le_antisymm this (Nat.cast_nonneg X)
      exact_mod_cast this
    subst hX0
    rw [Nat.cast_zero, Real.zero_rpow ha.ne'] at hXa
    linarith
  have hfl_ge1 : (1 : ℝ) ≤ (⌊(X : ℝ) ^ a⌋₊ : ℝ) := by
    have : 2 ≤ ⌊(X : ℝ) ^ a⌋₊ := Nat.le_floor hXa
    exact_mod_cast (show 1 ≤ ⌊(X : ℝ) ^ a⌋₊ by omega)
  have hfl_le : (⌊(X : ℝ) ^ a⌋₊ : ℝ) ≤ (X : ℝ) ^ a := Nat.floor_le (by linarith)
  have hfl_ge_half : (X : ℝ) ^ a / 2 ≤ (⌊(X : ℝ) ^ a⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ a)
    linarith
  constructor
  · have h1 := Real.log_le_log (by linarith : (0 : ℝ) < (X : ℝ) ^ a / 2) hfl_ge_half
    rw [Real.log_div (by linarith) (by norm_num), Real.log_rpow hX_pos] at h1
    linarith
  · have h1 := Real.log_le_log (by linarith : (0 : ℝ) < (⌊(X : ℝ) ^ a⌋₊ : ℝ)) hfl_le
    rwa [Real.log_rpow hX_pos] at h1

/-- Per-interval asymptotic threshold lemma for the Richert-weighted Brun upper sieve. -/
lemma exists_interval_threshold {k q0 : ℕ} {K_mert K_rich u0 lam e ta tb vfac intg δ0 : ℝ}
    (hk : 2 ≤ k) (_hq0_4 : 4 ≤ q0) (hq0_2000 : 2000 * k + 2 ≤ q0)
    (hK_mert : 0 < K_mert) (hK_rich : 0 < K_rich)
    (hu0_pos : 0 < u0) (hlam_pos : 0 < lam)
    (he_pos : 0 < e) (he_le : e ≤ 1 / u0)
    (hta_pos : 0 < ta) (h1u0_ta : 1 / u0 ≤ ta) (htab : ta < tb) (htb_lam : tb ≤ lam)
    (hvfac_ge1 : 1 ≤ vfac) (hratio_eq : (1 / u0) / e = vfac)
    (hintg_eq : intg = (k.divisors.card : ℝ) * (Real.log (tb / ta) - (tb - ta) / lam))
    (hδ0_pos : 0 < δ0)
    (hmert_all : ∀ (n a b : ℕ), 3 ≤ a → a ≤ b →
      (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (rho k n p : ℝ) / ((p : ℝ) - 1)) ≤
        (k.divisors.card : ℝ) * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) +
          K_mert * (a : ℝ) ^ (-(1 / 4 : ℝ)))
    (hrich_all : ∀ (n a b : ℕ) (L : ℝ), 3 ≤ a → a ≤ b → Real.log (b : ℝ) ≤ L → 0 < L →
      (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        (1 - Real.log (p : ℝ) / L) * ((rho k n p : ℝ) / ((p : ℝ) - 1))) ≤
        (k.divisors.card : ℝ) *
          (Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) -
            (Real.log (b : ℝ) - Real.log (a : ℝ)) / L) +
          K_rich * (a : ℝ) ^ (-(1 / 4 : ℝ))) :
    ∃ Xi : ℕ, 3 ≤ Xi ∧ ∀ X : ℕ, Xi ≤ X →
      let z := ⌊(X : ℝ) ^ (1 / u0)⌋₊
      let wi := ⌊(X : ℝ) ^ e⌋₊
      let ai := ⌊(X : ℝ) ^ ta⌋₊
      let bi := ⌊(X : ℝ) ^ tb⌋₊
      q0 ≤ wi ∧ wi ≤ z ∧ z ≤ ai ∧ ai ≤ bi ∧
      (∀ n : ℕ, sieveV k n q0 wi / sieveV k n q0 z ≤ (2001 / 2000 : ℝ) * vfac ^ k.divisors.card) ∧
      (∀ n : ℕ,
        (∑ q ∈ (Finset.Ioc ai bi).filter Nat.Prime,
          (1 - Real.log (q : ℝ) / (lam * Real.log (X : ℝ))) * ((rho k n q : ℝ) / ((q : ℝ) - 1))) ≤
          intg + δ0) := by
  set dk : ℝ := (k.divisors.card : ℝ)
  have hdk_pos : 0 < dk := by
    dsimp only [dk]
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  set η : ℝ := 1 / (4000 * (2 * dk + 1))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_half : η ≤ 1 / 2 := by
    dsimp only [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨W1, hW1⟩ := exists_nat_gt ((2 * (K_mert + 8 * (k : ℝ) ^ 2) / η) ^ (4 : ℕ))
  obtain ⟨X1, _, hX1⟩ := exists_floor_rpow_ge e he_pos (max (max q0 4) (W1 + 1))
  set Lreq : ℝ := max (Real.log 2 / (e * η))
    (max (2 * Real.log 2 / ta)
      (2 * dk * (2 * Real.log 2 / ta + Real.log 2 / lam) / δ0))
  obtain ⟨X2, hX2⟩ := exists_nat_gt (Real.exp (max Lreq 2))
  obtain ⟨A1, hA1⟩ := exists_nat_gt ((2 * K_rich / δ0) ^ (4 : ℕ))
  obtain ⟨X3, _, hX3⟩ := exists_floor_rpow_ge ta hta_pos (max (max q0 4) (A1 + 1))
  refine ⟨max (max X1 X2) (max X3 3), le_trans (le_max_right _ _) (le_max_right _ _), fun X hX => ?_⟩
  intro z wi ai bi
  have hXX1 : X1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXX2 : X2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXX3 : X3 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX3_ge : 3 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hwi_big : max (max q0 4) (W1 + 1) ≤ wi := hX1 X hXX1
  have hai_big : max (max q0 4) (A1 + 1) ≤ ai := hX3 X hXX3
  have hqwi : q0 ≤ wi := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hwi_big
  have hwi_z : wi ≤ z := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1R he_le)
  have hz_ai : z ≤ ai := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1R h1u0_ta)
  have hai_bi : ai ≤ bi := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1R htab.le)
  have hlogX_ge : max Lreq 2 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (max Lreq 2) < (X : ℝ) := lt_of_lt_of_le hX2 (by exact_mod_cast hXX2)
    exact le_of_lt ((Real.lt_log_iff_exp_lt (by positivity)).mpr h1)
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hlogX_ge)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htb_pos : 0 < tb := lt_trans hta_pos htab
  have hX_ei_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ e := by
    have h4 : (4 : ℝ) ≤ (wi : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hwi_big
    linarith [Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) e)]
  have hX_ti_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ ta := by
    have h4 : (4 : ℝ) ≤ (ai : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hai_big
    linarith [Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) ta)]
  have hX_ti1_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ tb :=
    hX_ti_ge2.trans (Real.rpow_le_rpow_of_exponent_le hX1R htab.le)
  have hX_u0_ge2 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / u0) :=
    hX_ei_ge2.trans (Real.rpow_le_rpow_of_exponent_le hX1R he_le)
  refine ⟨hqwi, hwi_z, hz_ai, hai_bi, ?_, ?_⟩
  · -- Ratio bound on `sieveV k n q0 wi / sieveV k n q0 z`
    intro n
    have hV := sieveV_div_le (by omega) hq0_2000 hqwi hwi_z (hmert_all n wi z (by omega) hwi_z)
    have hlogz := (log_floor_rpow_bounds (by positivity : 0 < 1 / u0) hX_u0_ge2).2
    have hlogw := (log_floor_rpow_bounds he_pos hX_ei_ge2).1
    have hlogw_pos : 0 < Real.log (wi : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < wi by omega))
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hη_log : Real.log 2 / (e * Real.log (X : ℝ)) ≤ η := by
      have hL1 : Real.log 2 / (e * η) ≤ Real.log (X : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlogX_ge)
      rw [div_le_iff₀ (by positivity)] at hL1 ⊢
      have : e * Real.log (X : ℝ) * η = Real.log (X : ℝ) * (e * η) := by ring
      linarith
    have hlogw_ge : e * Real.log (X : ℝ) * (1 - η) ≤ Real.log (wi : ℝ) := by
      have h1 : Real.log 2 ≤ η * (e * Real.log (X : ℝ)) := by
        have := (div_le_iff₀ (by positivity)).mp hη_log; linarith
      linarith
    have hratio_log : Real.log (z : ℝ) / Real.log (wi : ℝ) ≤ vfac * (1 - η)⁻¹ := by
      have h1 : Real.log (z : ℝ) / Real.log (wi : ℝ) ≤
          (1 / u0 * Real.log (X : ℝ)) / (e * Real.log (X : ℝ) * (1 - η)) :=
        div_le_div₀ (by positivity) hlogz (mul_pos (by positivity) (by linarith)) hlogw_ge
      have h2 : (1 / u0 * Real.log (X : ℝ)) / (e * Real.log (X : ℝ) * (1 - η)) =
          ((1 / u0) / e) * (1 - η)⁻¹ := by
        field_simp [he_pos.ne', hlogX_pos.ne', (by linarith : 1 - η ≠ 0)]
      rw [h2, hratio_eq] at h1
      exact h1
    have hinv_exp : (1 - η)⁻¹ ≤ Real.exp (2 * η) := by
      have h1 := inv_one_sub_le_exp_quad hη_pos.le hη_half
      exact h1.trans (Real.exp_le_exp.mpr (by nlinarith only [hη_pos, hη_half]))
    have hpow_bd : (Real.log (z : ℝ) / Real.log (wi : ℝ)) ^ k.divisors.card ≤
        vfac ^ k.divisors.card * Real.exp (2 * dk * η) := by
      have h1 := pow_le_pow_left₀ (div_nonneg hlogz_pos.le hlogw_pos.le)
        (hratio_log.trans (mul_le_mul_of_nonneg_left hinv_exp (by linarith))) k.divisors.card
      rw [mul_pow, ← Real.exp_nat_mul] at h1
      simpa only [dk, mul_assoc, mul_left_comm] using h1
    have htail_bd : K_mert * (wi : ℝ) ^ (-(1 / 4 : ℝ)) + 8 * (k : ℝ) ^ 2 / (wi : ℝ) ≤ η := by
      have hbase_pos : 0 < 2 * (K_mert + 8 * (k : ℝ) ^ 2) / η := by positivity
      have hwi_gt : (2 * (K_mert + 8 * (k : ℝ) ^ 2) / η) ^ (4 : ℕ) ≤ (wi : ℝ) := by
        have : (W1 : ℝ) ≤ (wi : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ W1) (le_trans (le_max_right _ _) hwi_big)
        linarith
      have hwi_pos : (0 : ℝ) < (wi : ℝ) := by exact_mod_cast (show 0 < wi by omega)
      have hwi_root : 2 * (K_mert + 8 * (k : ℝ) ^ 2) / η ≤ (wi : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hwi_gt (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le] at h1
        simpa only [show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] using h1
      have hwi_neg : (wi : ℝ) ^ (-(1 / 4 : ℝ)) ≤ η / (2 * (K_mert + 8 * (k : ℝ) ^ 2)) := by
        rw [Real.rpow_neg hwi_pos.le, ← one_div]
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hbase_pos hwi_root
        have h2 : 1 / (2 * (K_mert + 8 * (k : ℝ) ^ 2) / η) = η / (2 * (K_mert + 8 * (k : ℝ) ^ 2)) := by
          field_simp [hη_pos.ne', (by positivity : K_mert + 8 * (k : ℝ) ^ 2 ≠ 0)]
        linarith
      have hwi_inv : 1 / (wi : ℝ) ≤ (wi : ℝ) ^ (-(1 / 4 : ℝ)) := by
        have hwi1 : (1 : ℝ) ≤ (wi : ℝ) := by exact_mod_cast (show 1 ≤ wi by omega)
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hwi1 (by norm_num)
      have h1 : K_mert * (wi : ℝ) ^ (-(1 / 4 : ℝ)) + 8 * (k : ℝ) ^ 2 / (wi : ℝ) ≤
          (K_mert + 8 * (k : ℝ) ^ 2) * (wi : ℝ) ^ (-(1 / 4 : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hwi_inv (by positivity : (0 : ℝ) ≤ 8 * (k : ℝ) ^ 2)
        have : 8 * (k : ℝ) ^ 2 / (wi : ℝ) = 8 * (k : ℝ) ^ 2 * (1 / (wi : ℝ)) := by ring
        linarith only [hm, this]
      have h2 : (K_mert + 8 * (k : ℝ) ^ 2) * (wi : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          (K_mert + 8 * (k : ℝ) ^ 2) * (η / (2 * (K_mert + 8 * (k : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left hwi_neg (by positivity)
      have h3 : (K_mert + 8 * (k : ℝ) ^ 2) * (η / (2 * (K_mert + 8 * (k : ℝ) ^ 2))) = η / 2 := by
        field_simp [(by positivity : K_mert + 8 * (k : ℝ) ^ 2 ≠ 0)]
      linarith
    have hexp_all : Real.exp (2 * dk * η) * Real.exp η ≤ 2001 / 2000 := by
      rw [← Real.exp_add]
      have harg : 2 * dk * η + η = 1 / 4000 := by
        dsimp only [η]; field_simp [(by positivity : 2 * dk + 1 ≠ 0)]
      rw [harg]
      have h2 : Real.exp (1 / 4000 : ℝ) ≤ (1 - (1 / 4000 : ℝ))⁻¹ := by
        have hlin := Real.add_one_le_exp (-(1 / 4000 : ℝ))
        rw [← one_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 4000)]
        calc
          Real.exp (1 / 4000 : ℝ) * (1 - 1 / 4000)
              ≤ Real.exp (1 / 4000 : ℝ) * Real.exp (-(1 / 4000 : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      exact h2.trans (by norm_num)
    calc
      sieveV k n q0 wi / sieveV k n q0 z
          ≤ (Real.log (z : ℝ) / Real.log (wi : ℝ)) ^ k.divisors.card *
              Real.exp (K_mert * (wi : ℝ) ^ (-(1 / 4 : ℝ)) + 8 * (k : ℝ) ^ 2 / (wi : ℝ)) := hV
      _ ≤ (vfac ^ k.divisors.card * Real.exp (2 * dk * η)) * Real.exp η :=
            mul_le_mul hpow_bd (Real.exp_le_exp.mpr htail_bd) (Real.exp_nonneg _) (by positivity)
      _ = (Real.exp (2 * dk * η) * Real.exp η) * vfac ^ k.divisors.card := by ring
      _ ≤ (2001 / 2000 : ℝ) * vfac ^ k.divisors.card :=
            mul_le_mul_of_nonneg_right hexp_all (pow_nonneg (by linarith) _)
  · -- Richert Mertens bound on `Ioc ai bi`
    intro n
    have hlogbi_le : Real.log (bi : ℝ) ≤ lam * Real.log (X : ℝ) := by
      have h1 := (log_floor_rpow_bounds htb_pos hX_ti1_ge2).2
      have h2 := mul_le_mul_of_nonneg_right htb_lam hlogX_pos.le
      linarith
    have hrich := hrich_all n ai bi (lam * Real.log (X : ℝ))
      (by omega) hai_bi hlogbi_le (mul_pos hlam_pos hlogX_pos)
    have hlogai_lo := (log_floor_rpow_bounds hta_pos hX_ti_ge2).1
    have hlogai_hi := (log_floor_rpow_bounds hta_pos hX_ti_ge2).2
    have hlogbi_lo := (log_floor_rpow_bounds htb_pos hX_ti1_ge2).1
    have hlogbi_hi := (log_floor_rpow_bounds htb_pos hX_ti1_ge2).2
    have hlogai_pos : 0 < Real.log (ai : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < ai by omega))
    have hlogbi_pos : 0 < Real.log (bi : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < bi by omega))
    have hhalf : Real.log 2 / (ta * Real.log (X : ℝ)) ≤ 1 / 2 := by
      have hL2 : 2 * Real.log 2 / ta ≤ Real.log (X : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogX_ge))
      rw [div_le_iff₀ hta_pos] at hL2
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h1m_pos : 0 < 1 - Real.log 2 / (ta * Real.log (X : ℝ)) := by linarith
    have hlogai_ge : ta * Real.log (X : ℝ) * (1 - Real.log 2 / (ta * Real.log (X : ℝ))) ≤ Real.log (ai : ℝ) := by
      have : ta * Real.log (X : ℝ) * (1 - Real.log 2 / (ta * Real.log (X : ℝ))) =
          ta * Real.log (X : ℝ) - Real.log 2 := by field_simp [hta_pos.ne', hlogX_pos.ne']
      linarith
    have hlog_ratio_le : Real.log (Real.log (bi : ℝ) / Real.log (ai : ℝ)) ≤
        Real.log (tb / ta) + 2 * Real.log 2 / (ta * Real.log (X : ℝ)) := by
      have hdiv : Real.log (bi : ℝ) / Real.log (ai : ℝ) ≤
          (tb / ta) * (1 - Real.log 2 / (ta * Real.log (X : ℝ)))⁻¹ := by
        have h1 : Real.log (bi : ℝ) / Real.log (ai : ℝ) ≤
            (tb * Real.log (X : ℝ)) / (ta * Real.log (X : ℝ) * (1 - Real.log 2 / (ta * Real.log (X : ℝ)))) :=
          div_le_div₀ (by positivity) hlogbi_hi (mul_pos (by positivity) h1m_pos) hlogai_ge
        have h2 : (tb * Real.log (X : ℝ)) / (ta * Real.log (X : ℝ) * (1 - Real.log 2 / (ta * Real.log (X : ℝ)))) =
            (tb / ta) * (1 - Real.log 2 / (ta * Real.log (X : ℝ)))⁻¹ := by
          field_simp [hta_pos.ne', hlogX_pos.ne', h1m_pos.ne']
        linarith
      have h1 := Real.log_le_log (div_pos hlogbi_pos hlogai_pos) hdiv
      rw [Real.log_mul (div_pos htb_pos hta_pos).ne' (inv_ne_zero h1m_pos.ne')] at h1
      have h2 : Real.log ((1 - Real.log 2 / (ta * Real.log (X : ℝ)))⁻¹) ≤
          2 * Real.log 2 / (ta * Real.log (X : ℝ)) := by
        have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h1m_pos)
        set u := Real.log 2 / (ta * Real.log (X : ℝ))
        have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
        have hsub : (1 - u)⁻¹ - 1 ≤ 2 * u := by
          have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1m_pos.ne']; ring
          rw [heq, div_le_iff₀ h1m_pos]; nlinarith only [hu_nn, hhalf]
        have : 2 * u = 2 * Real.log 2 / (ta * Real.log (X : ℝ)) := by dsimp only [u]; ring
        linarith
      linarith
    have hdiff_ge : (tb - ta) / lam - Real.log 2 / (lam * Real.log (X : ℝ)) ≤
        (Real.log (bi : ℝ) - Real.log (ai : ℝ)) / (lam * Real.log (X : ℝ)) := by
      have h1 : (tb - ta) * Real.log (X : ℝ) - Real.log 2 ≤ Real.log (bi : ℝ) - Real.log (ai : ℝ) := by
        linarith
      have h2 := div_le_div_of_nonneg_right h1 (mul_pos hlam_pos hlogX_pos).le
      have heq : ((tb - ta) * Real.log (X : ℝ) - Real.log 2) / (lam * Real.log (X : ℝ)) =
          (tb - ta) / lam - Real.log 2 / (lam * Real.log (X : ℝ)) := by
        field_simp [hlam_pos.ne', hlogX_pos.ne']
      linarith
    have hmain_err : dk * (2 * Real.log 2 / (ta * Real.log (X : ℝ)) + Real.log 2 / (lam * Real.log (X : ℝ))) ≤ δ0 / 2 := by
      have hL3 : 2 * dk * (2 * Real.log 2 / ta + Real.log 2 / lam) / δ0 ≤ Real.log (X : ℝ) :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogX_ge))
      rw [div_le_iff₀ hδ0_pos] at hL3
      have heq : dk * (2 * Real.log 2 / (ta * Real.log (X : ℝ)) + Real.log 2 / (lam * Real.log (X : ℝ))) =
          (dk * (2 * Real.log 2 / ta + Real.log 2 / lam)) / Real.log (X : ℝ) := by
        field_simp [hta_pos.ne', hlam_pos.ne', hlogX_pos.ne']
      rw [heq, div_le_div_iff₀ hlogX_pos (by norm_num)]
      linarith
    have htail_err : K_rich * (ai : ℝ) ^ (-(1 / 4 : ℝ)) ≤ δ0 / 2 := by
      have hbase_pos : 0 < 2 * K_rich / δ0 := by positivity
      have hai_gt : (2 * K_rich / δ0) ^ (4 : ℕ) ≤ (ai : ℝ) := by
        have : (A1 : ℝ) ≤ (ai : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ A1) (le_trans (le_max_right _ _) hai_big)
        linarith
      have hai_pos : (0 : ℝ) < (ai : ℝ) := by exact_mod_cast (show 0 < ai by omega)
      have hai_root : 2 * K_rich / δ0 ≤ (ai : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hai_gt (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le] at h1
        simpa only [show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] using h1
      have hai_neg : (ai : ℝ) ^ (-(1 / 4 : ℝ)) ≤ δ0 / (2 * K_rich) := by
        rw [Real.rpow_neg hai_pos.le, ← one_div]
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) hbase_pos hai_root
        have h2 : 1 / (2 * K_rich / δ0) = δ0 / (2 * K_rich) := by
          field_simp [hK_rich.ne', hδ0_pos.ne']
        linarith
      have h1 := mul_le_mul_of_nonneg_left hai_neg hK_rich.le
      have h2 : K_rich * (δ0 / (2 * K_rich)) = δ0 / 2 := by field_simp [hK_rich.ne']
      linarith
    have hmul_dk : dk * (Real.log (Real.log (bi : ℝ) / Real.log (ai : ℝ)) -
        (Real.log (bi : ℝ) - Real.log (ai : ℝ)) / (lam * Real.log (X : ℝ))) ≤ intg + δ0 / 2 := by
      have h1 : Real.log (Real.log (bi : ℝ) / Real.log (ai : ℝ)) -
          (Real.log (bi : ℝ) - Real.log (ai : ℝ)) / (lam * Real.log (X : ℝ)) ≤
          (Real.log (tb / ta) - (tb - ta) / lam) +
            (2 * Real.log 2 / (ta * Real.log (X : ℝ)) + Real.log 2 / (lam * Real.log (X : ℝ))) := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hdk_pos.le
      rw [hintg_eq]
      linarith
    linarith

end R32JT

import Mathlib
import Conjectures.Goldbach.KcOmegaTargetBetahat.MunionStruct
import Conjectures.Goldbach.KcOmegaFundamentalSieve

/-! Singular series convergence (`kappa_close_zeta`), fundamental-sieve edge bound
    (`edge_sieve_loc`, `edge_count_Munion_le`), bucket occupancy reciprocal-sum bounds
    (`sum_inv_totient_Munion_close`), and two-linear-sieve upper bounds (`piJ_upper_le_seven`,
    `piJ_upper_bad`). -/

namespace KcOmegaBH

open Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

/-! ### 1. Singular series convergence `kappa_close_zeta` -/

private def twinF_loc (p : ℕ) : ℝ :=
  if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

private theorem twinF_loc_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    twinF_loc p = KcSieveInterior.tw p := by
  unfold twinF_loc KcSieveInterior.tw; rw [ite_eq_left ⟨hp, hp2⟩]

private theorem twinF_loc_of_not {p : ℕ} (h : ¬ (p.Prime ∧ 2 < p)) : twinF_loc p = 1 := by
  unfold twinF_loc; rw [ite_eq_right h]

private theorem twinF_loc_pos (p : ℕ) : 0 < twinF_loc p := by
  unfold twinF_loc; split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have h1 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  · norm_num

private theorem twinF_loc_le_one (p : ℕ) : twinF_loc p ≤ 1 := by
  unfold twinF_loc; split_ifs with h
  · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact le_rfl

private theorem summable_log_twinF_loc : Summable (fun p : ℕ => Real.log (twinF_loc p)) := by
  have hdom : Summable (fun p : ℕ => (8 : ℝ) * (1 / (p : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left 8
  refine Summable.of_norm_bounded hdom fun p => ?_
  show ‖Real.log (twinF_loc p)‖ ≤ (8 : ℝ) * (1 / (p : ℝ) ^ 2)
  unfold twinF_loc; split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hsq : 0 < ((p : ℝ) - 1) ^ 2 := pow_pos (by linarith) 2
    set u : ℝ := 1 / ((p : ℝ) - 1) ^ 2
    have hu0 : 0 ≤ u := by positivity
    have hu4 : u ≤ 1 / 4 := by
      dsimp [u]; rw [div_le_div_iff₀ hsq (by norm_num)]; nlinarith
    have h1mu : 0 < 1 - u := by linarith
    have hlog_neg : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1mu.le (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_neg]
    have hinv : -Real.log (1 - u) ≤ (1 - u)⁻¹ - 1 := by
      rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu)
    have hfrac : (1 - u)⁻¹ - 1 ≤ 2 * u := by
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' h1mu]; nlinarith
    have h2u : 2 * u ≤ 8 * (1 / (p : ℝ) ^ 2) := by
      dsimp [u]; rw [mul_one_div, mul_one_div, div_le_div_iff₀ hsq (pow_pos (by linarith) 2)]; nlinarith
    linarith
  · rw [Real.log_one, norm_zero]; positivity

private theorem twinF_loc_tendsto :
    Tendsto (fun m : ℕ => ∏ p ∈ Finset.range m, twinF_loc p) atTop (nhds C2) :=
  (Real.multipliable_of_summable_log twinF_loc_pos summable_log_twinF_loc).hasProd.tendsto_prod_nat

private theorem kappa_eq_prod_twinF (ζ : ℝ) (N : ℕ) (hN : N ≠ 0) (hev : Even N) :
    KcSieveInterior.kappa ζ N =
      2 * ((∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1), twinF_loc l) *
        (∏ l ∈ N.primeFactors \ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1), twinF_loc l)) *
        ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have hPN : ∏ l ∈ KcSieveInterior.PN ζ N, KcSieveInterior.tw l =
      ∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1) \ N.primeFactors, twinF_loc l := by
    unfold KcSieveInterior.PN
    rw [Finset.sdiff_eq_filter, Finset.prod_filter, Finset.prod_filter]
    refine Finset.prod_congr rfl fun l _ => ?_
    by_cases h : l.Prime ∧ ¬ l ∣ N
    · have hne : l ≠ 2 := fun h2 => h.2 (h2 ▸ even_iff_two_dvd.mp hev)
      have h2 : 2 < l := lt_of_le_of_ne h.1.two_le (Ne.symm hne)
      have hmem : l ∉ N.primeFactors := fun hm => h.2 (Nat.dvd_of_mem_primeFactors hm)
      rw [ite_eq_left h, ite_eq_left hmem, twinF_loc_prime h.1 h2]
    · rw [ite_eq_right h]
      by_cases hmem : l ∈ N.primeFactors
      · rw [ite_eq_right (not_not.mpr hmem)]
      · rw [ite_eq_left hmem]
        have hnp : ¬ l.Prime := fun hp =>
          h ⟨hp, fun hd => hmem (Nat.mem_primeFactors.mpr ⟨hp, hd, hN⟩)⟩
        exact (twinF_loc_of_not fun hh => hnp hh.1).symm
  have hloc : ∀ l : ℕ, l.Prime →
      (l : ℝ) / ((l : ℝ) - 1) = (if l = 2 then (2 : ℝ) else 1) * twinF_loc l *
        (if 2 < l then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1) := by
    intro l hl; by_cases h2 : l = 2
    · subst h2; rw [twinF_loc_of_not (by norm_num)]; norm_num
    · have h2lt : 2 < l := lt_of_le_of_ne hl.two_le (Ne.symm h2)
      have hp3 : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (show 3 ≤ l by omega)
      have h1 : (l : ℝ) - 1 ≠ 0 := by linarith
      have h2' : (l : ℝ) - 2 ≠ 0 := by linarith
      rw [ite_eq_right h2, ite_eq_left h2lt, twinF_loc_prime hl h2lt, one_mul]
      unfold KcSieveInterior.tw; field_simp; ring
  have hpf : ∏ l ∈ N.primeFactors, ((l : ℝ) / ((l : ℝ) - 1)) =
      2 * (∏ l ∈ N.primeFactors, twinF_loc l) *
        ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have h2mem : 2 ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hev, hN⟩
    have h1 : ∏ l ∈ N.primeFactors, ((l : ℝ) / ((l : ℝ) - 1)) =
        ∏ l ∈ N.primeFactors, ((if l = 2 then (2 : ℝ) else 1) * twinF_loc l *
          (if 2 < l then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1)) :=
      Finset.prod_congr rfl fun l hl => hloc l (Nat.prime_of_mem_primeFactors hl)
    rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      ite_eq_left h2mem, ← Finset.prod_filter]
  have hswap : (∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1) \ N.primeFactors, twinF_loc l) *
      (∏ l ∈ N.primeFactors, twinF_loc l) =
      (∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1), twinF_loc l) *
      (∏ l ∈ N.primeFactors \ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1), twinF_loc l) := by
    rw [← Finset.prod_union Finset.sdiff_disjoint, ← Finset.prod_union Finset.disjoint_sdiff,
      Finset.sdiff_union_self_eq_union, Finset.union_sdiff_self_eq_union]
  unfold KcSieveInterior.kappa
  rw [hPN, hpf, ← hswap]; ring

theorem kappa_close_zeta {ζ τ : ℝ} (hζ0 : 0 < ζ) (_hζ1 : ζ < 1) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → |KcSieveInterior.kappa ζ N - Sval N| ≤ τ * Sval N := by
  have hC := C2_pos
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp twinF_loc_tendsto (τ * C2 / 2) (by positivity)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ ζ) atTop atTop :=
    (tendsto_rpow_atTop hζ0).comp hlog
  have hz : Tendsto (fun N : ℕ => KcSieveInterior.zz ζ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp hy
  let m : ℕ := Nat.ceil (1 / ζ) + 1
  have hmζ : (1 : ℝ) ≤ (m : ℝ) * ζ := by
    have h1 : 1 / ζ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 := mul_le_mul_of_nonneg_right h1 hζ0.le
    rwa [div_mul_cancel₀ _ hζ0.ne'] at h2
  have hsmall : Tendsto (fun N : ℕ => (Real.log (N : ℝ) ^ ζ) ^ m *
      Real.exp (-(Real.log (N : ℝ) ^ ζ))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hy
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (3 : ℕ)).and ((hlog.eventually (eventually_ge_atTop (1 : ℝ))).and
      ((hz.eventually (eventually_ge_atTop (max 2 (M₀ : ℝ)))).and
        (hsmall.eventually (eventually_lt_nhds (show (0 : ℝ) < τ / 16 by positivity))))))
  refine ⟨N₁, fun N hN hev => ?_⟩
  obtain ⟨hN3, hL1, hzM, hsm⟩ := hN₁ N hN
  have hN0 : N ≠ 0 := by omega
  have hz2 : 2 ≤ KcSieveInterior.zz ζ N := (le_max_left _ _).trans hzM
  have hM : M₀ ≤ Nat.floor (KcSieveInterior.zz ζ N) + 1 :=
    (Nat.le_floor ((le_max_right _ _).trans hzM)).trans (Nat.le_succ _)
  have hA : |∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1), twinF_loc l - C2| ≤ τ * C2 / 2 := by
    have h := hM₀ (Nat.floor (KcSieveInterior.zz ζ N) + 1) hM
    rw [Real.dist_eq] at h; exact h.le
  set Btail := ∏ l ∈ N.primeFactors \ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1), twinF_loc l
  have hB0 : 0 ≤ Btail := Finset.prod_nonneg fun l _ => (twinF_loc_pos l).le
  have hB1 : Btail ≤ 1 := Finset.prod_le_one₀ (fun l _ => (twinF_loc_pos l).le) (fun l _ => twinF_loc_le_one l)
  have htail_lo : 1 - (N.primeFactors.card : ℝ) * (1 / (KcSieveInterior.zz ζ N - 1) ^ 2) ≤ Btail := by
    have hsq : 0 < (KcSieveInterior.zz ζ N - 1) ^ 2 := pow_pos (by linarith) 2
    have ht1 : 1 / (KcSieveInterior.zz ζ N - 1) ^ 2 ≤ 1 := by rw [div_le_one hsq]; nlinarith
    have hfac : ∀ l ∈ N.primeFactors \ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1),
        1 + -(1 / (KcSieveInterior.zz ζ N - 1) ^ 2) ≤ twinF_loc l := by
      intro l hl
      rw [Finset.mem_sdiff, Finset.mem_range, not_lt] at hl
      have hlp := Nat.prime_of_mem_primeFactors hl.1
      have hzl : KcSieveInterior.zz ζ N < (l : ℝ) := by
        have h1 := Nat.lt_floor_add_one (KcSieveInterior.zz ζ N)
        have h2 : ((Nat.floor (KcSieveInterior.zz ζ N) + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl.2
        push_cast at h2; linarith
      have h2l : 2 < l := by exact_mod_cast (show (2 : ℝ) < (l : ℝ) by linarith)
      rw [twinF_loc_prime hlp h2l]; unfold KcSieveInterior.tw
      have h4 := one_div_le_one_div_of_le hsq (pow_le_pow_left₀ (by linarith) (by linarith : KcSieveInterior.zz ζ N - 1 ≤ (l : ℝ) - 1) 2)
      linarith
    have ht0 : 0 ≤ 1 / (KcSieveInterior.zz ζ N - 1) ^ 2 := by positivity
    calc 1 - (N.primeFactors.card : ℝ) * (1 / (KcSieveInterior.zz ζ N - 1) ^ 2)
        = 1 + (N.primeFactors.card : ℝ) * (-(1 / (KcSieveInterior.zz ζ N - 1) ^ 2)) := by ring
      _ ≤ (1 + -(1 / (KcSieveInterior.zz ζ N - 1) ^ 2)) ^ N.primeFactors.card :=
          one_add_mul_le_pow (by linarith) _
      _ ≤ (1 + -(1 / (KcSieveInterior.zz ζ N - 1) ^ 2)) ^
            (N.primeFactors \ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1)).card :=
          pow_le_pow_of_le_one (by linarith) (by linarith) (Finset.card_le_card Finset.sdiff_subset)
      _ = ∏ _l ∈ N.primeFactors \ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1),
            (1 + -(1 / (KcSieveInterior.zz ζ N - 1) ^ 2)) := by rw [Finset.prod_const]
      _ ≤ Btail := Finset.prod_le_prod₀ (fun _ _ => by linarith) hfac
  have hBdiff : 1 - Btail ≤ τ / 2 := by
    have hcard := card_primeFactors_le_two_log N (by omega)
    have hLpow : Real.log (N : ℝ) ≤ (Real.log (N : ℝ) ^ ζ) ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Real.log (N : ℝ)), mul_comm]
      exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hL1 hmζ)
    have hzpos : 0 < KcSieveInterior.zz ζ N := by linarith
    have h4 : 1 / (KcSieveInterior.zz ζ N - 1) ^ 2 ≤ 4 * Real.exp (-(Real.log (N : ℝ) ^ ζ)) := by
      have hexp : Real.exp (-(Real.log (N : ℝ) ^ ζ)) = 1 / KcSieveInterior.zz ζ N := by
        unfold KcSieveInterior.zz KcSieveParameters.cutoff; rw [Real.exp_neg, one_div]
      rw [hexp, div_le_iff₀ (pow_pos (by linarith) 2)]
      have e : 4 * (1 / KcSieveInterior.zz ζ N) * (KcSieveInterior.zz ζ N - 1) ^ 2 =
          4 * (KcSieveInterior.zz ζ N - 1) ^ 2 / KcSieveInterior.zz ζ N := by ring
      rw [e, le_div_iff₀ hzpos]; nlinarith
    have hbd : (N.primeFactors.card : ℝ) * (1 / (KcSieveInterior.zz ζ N - 1) ^ 2) ≤ τ / 2 := by
      calc _ ≤ (2 * Real.log (N : ℝ)) * (4 * Real.exp (-(Real.log (N : ℝ) ^ ζ))) :=
            mul_le_mul hcard h4 (by positivity) (by linarith)
        _ ≤ (2 * (Real.log (N : ℝ) ^ ζ) ^ m) * (4 * Real.exp (-(Real.log (N : ℝ) ^ ζ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 8 * ((Real.log (N : ℝ) ^ ζ) ^ m * Real.exp (-(Real.log (N : ℝ) ^ ζ))) := by ring
        _ ≤ 8 * (τ / 16) := by linarith
        _ = τ / 2 := by ring
    linarith
  have hAB : |(∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1), twinF_loc l) * Btail - C2| ≤ τ * C2 := by
    have key : (∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1), twinF_loc l) * Btail - C2 =
        ((∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1), twinF_loc l) - C2) * Btail + C2 * (Btail - 1) := by ring
    rw [key]
    calc _ ≤ |((∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1), twinF_loc l) - C2) * Btail| +
            |C2 * (Btail - 1)| := abs_add_le _ _
      _ = |(∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1), twinF_loc l) - C2| * Btail +
            C2 * (1 - Btail) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hB0, abs_of_pos hC, abs_of_nonpos (by linarith : Btail - 1 ≤ 0)]; ring
      _ ≤ (τ * C2 / 2) * 1 + C2 * (τ / 2) :=
          by exact add_le_add (mul_le_mul hA hB1 hB0 (by positivity)) (mul_le_mul_of_nonneg_left hBdiff hC.le)
      _ = τ * C2 := by ring
  have hρ0 : 0 ≤ rho N := zero_le_one.trans (rho_ge_one N)
  rw [kappa_eq_prod_twinF ζ N hN0 hev]
  have hSval_eq : Sval N = 2 * C2 * rho N := rfl
  rw [hSval_eq]
  change |2 * ((∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1), twinF_loc l) * Btail) * rho N -
      2 * C2 * rho N| ≤ τ * (2 * C2 * rho N)
  have hfin : 2 * ((∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1), twinF_loc l) * Btail) * rho N -
      2 * C2 * rho N =
      2 * rho N * ((∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz ζ N) + 1), twinF_loc l) * Btail - C2) := by ring
  rw [hfin, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * rho N)]
  calc 2 * rho N * |_ - C2| ≤ 2 * rho N * (τ * C2) := mul_le_mul_of_nonneg_left hAB (by linarith)
    _ = τ * (2 * C2 * rho N) := by ring

/-! ### 2. Fundamental-sieve edge bound (`edge_sieve_loc` and `edge_count_Munion_le`) -/

private theorem es_crt_card (d : ℕ) (hd : Squarefree d) (Cls : ℕ → Finset ℕ) (ρ : ℕ → ℕ)
    (hCls : ∀ p ∈ d.primeFactors, (Cls p).card = ρ p ∧ ∀ c ∈ Cls p, c < p) :
    ((Finset.range d).filter (fun r => ∀ p ∈ d.primeFactors, r % p ∈ Cls p)).card =
      ∏ p ∈ d.primeFactors, ρ p := by
  induction n_pf : d.primeFactors.card generalizing d with
  | zero =>
    have hd1 : d = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hpos := Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hd.ne_zero⟩⟩
      omega
    subst hd1; simp
  | succ m ih =>
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < d.primeFactors.card)
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    obtain ⟨d', hd_eq⟩ := Nat.dvd_of_mem_primeFactors hp_mem
    have hnotdvd : ¬ p ∣ d' := fun hpd' =>
      hp.ne_one (Nat.isUnit_iff.mp (hd p (by rw [hd_eq]; exact mul_dvd_mul_left p hpd')))
    have hcop : p.Coprime d' := hp.coprime_iff_not_dvd.mpr hnotdvd
    have hd'_sq : Squarefree d' := (hd_eq ▸ hd : Squarefree (p * d')).of_mul_right
    have hpf_eq : d.primeFactors = insert p d'.primeFactors := by
      rw [hd_eq, Nat.primeFactors_mul hp.ne_zero hd'_sq.ne_zero, hp.primeFactors]; simp
    have hp_not_d' : p ∉ d'.primeFactors := fun h => hnotdvd (Nat.dvd_of_mem_primeFactors h)
    have hcard_d' : d'.primeFactors.card = m := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_d'] at n_pf; omega
    have ih_d' := ih d' hd'_sq (fun q hq => hCls q (by rw [hpf_eq]; exact Finset.mem_insert_of_mem hq)) hcard_d'
    set S_d := (Finset.range d).filter (fun r => ∀ q ∈ d.primeFactors, r % q ∈ Cls q)
    set S_d' := (Finset.range d').filter (fun r => ∀ q ∈ d'.primeFactors, r % q ∈ Cls q)
    have hbij : S_d.card = ((Cls p) ×ˢ S_d').card := by
      refine Finset.card_bij (fun r _ => (r % p, r % d')) ?_ ?_ ?_
      · intro r hr; rcases Finset.mem_filter.mp hr with ⟨_, hcond⟩
        refine Finset.mem_product.mpr ⟨hcond p hp_mem, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.mod_lt r (Nat.pos_of_ne_zero hd'_sq.ne_zero)), fun q hq => ?_⟩⟩
        rw [Nat.mod_mod_of_dvd r (Nat.dvd_of_mem_primeFactors hq)]
        exact hcond q (by rw [hpf_eq]; exact Finset.mem_insert_of_mem hq)
      · intro r₁ hr₁ r₂ hr₂ heq
        have h1 : r₁ ≡ r₂ [MOD p] := (Prod.mk.inj heq).1
        have h2 : r₁ ≡ r₂ [MOD d'] := (Prod.mk.inj heq).2
        have h3 : r₁ % (p * d') = r₂ % (p * d') := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        have hl1 : r₁ < p * d' := by rw [← hd_eq]; exact Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have hl2 : r₂ < p * d' := by rw [← hd_eq]; exact Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        rwa [Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at h3
      · intro ab hab; rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        rcases Finset.mem_filter.mp hb with ⟨hb_lt, hb_cond⟩
        have ha_lt : ab.1 < p := (hCls p hp_mem).2 ab.1 ha
        have hcrt := Nat.chineseRemainder hcop ab.1 ab.2
        set r := hcrt.1 % (p * d')
        have hmp : r % p = ab.1 := by
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_right p d'), hcrt.2.1, Nat.mod_eq_of_lt ha_lt]
        have hmd : r % d' = ab.2 := by
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_left d' p), hcrt.2.2, Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)]
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hd_eq]; exact Nat.mod_lt _ (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hd'_sq.ne_zero))),
          fun q hq => ?_⟩, Prod.ext hmp hmd⟩
        rw [hpf_eq] at hq
        rcases Finset.mem_insert.mp hq with rfl | hqd'
        · rwa [hmp]
        · rw [← Nat.mod_mod_of_dvd r (Nat.dvd_of_mem_primeFactors hqd'), hmd]; exact hb_cond q hqd'
    rw [hbij, Finset.card_product, (hCls p hp_mem).1, ih_d', hpf_eq, Finset.prod_insert hp_not_d']

private theorem es_card_mod_err (N d r : ℕ) (hd : 0 < d) (hr : r < d) :
    |(((Finset.range N).filter (fun k => k % d = r)).card : ℝ) - (N : ℝ) / (d : ℝ)| ≤ 1 := by
  set q := N / d; set rem := N % d
  have hN : N = q * d + rem := (Nat.div_add_mod' N d).symm
  have hrem_lt : rem < d := Nat.mod_lt N hd
  have hcard : ((Finset.range N).filter (fun k => k % d = r)).card = if r < rem then q + 1 else q := by
    have hbij : ((Finset.range N).filter (fun k => k % d = r)).card =
        (Finset.range (if r < rem then q + 1 else q)).card := by
      refine Finset.card_bij (fun k _ => k / d) ?_ ?_ ?_
      · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkN, hkmod⟩
        have hklt := Finset.mem_range.mp hkN
        have hkd : k = (k / d) * d + r := by have := (Nat.div_add_mod' k d).symm; rwa [hkmod] at this
        refine Finset.mem_range.mpr ?_; split_ifs with hrr
        · by_contra hge; have := Nat.mul_le_mul_right d (show q + 1 ≤ k / d by omega); nlinarith
        · by_contra hge; have := Nat.mul_le_mul_right d (show q ≤ k / d by omega); nlinarith
      · intro k₁ hk₁ k₂ hk₂ heq
        have e1 := (Nat.div_add_mod' k₁ d).symm; have e2 := (Nat.div_add_mod' k₂ d).symm
        rw [(Finset.mem_filter.mp hk₁).2] at e1; rw [(Finset.mem_filter.mp hk₂).2] at e2; nlinarith
      · intro j hj; refine ⟨j * d + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
        · have hjlt := Finset.mem_range.mp hj; split_ifs at hjlt with hrr
          · by_cases hjq : j = q
            · subst hjq; omega
            · have := Nat.mul_le_mul_right d (show j + 1 ≤ q by omega); linarith
          · have := Nat.mul_le_mul_right d (show j + 1 ≤ q by omega); linarith
        · rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hr]
        · rw [Nat.mul_comm j d, Nat.mul_add_div hd, Nat.div_eq_of_lt hr, add_zero]
    rw [hbij, Finset.card_range]
  rw [hcard]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hN_div : (N : ℝ) / (d : ℝ) = (q : ℝ) + (rem : ℝ) / (d : ℝ) := by
    have hcast : (N : ℝ) = (q : ℝ) * (d : ℝ) + (rem : ℝ) := by exact_mod_cast hN
    rw [hcast]; field_simp [hd_pos.ne']
  have hrem_nn : 0 ≤ (rem : ℝ) / (d : ℝ) := by positivity
  have hrem_le : (rem : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hrem_lt.le)
  rw [hN_div]; split_ifs <;> [push_cast; skip] <;> rw [abs_le] <;> constructor <;> linarith

private theorem es_ico_level (N d : ℕ) (hd : Squarefree d) (Cls : ℕ → Finset ℕ) (ρ : ℕ → ℕ)
    (hCls : ∀ p ∈ d.primeFactors, (Cls p).card = ρ p ∧ ∀ c ∈ Cls p, c < p) :
    ∃ rd : ℝ, |rd| ≤ (∏ p ∈ d.primeFactors, (ρ p : ℝ)) ∧
      ((((Finset.Ico (0 : ℤ) (N : ℤ)).filter
        (fun m => ∀ p ∈ d.primeFactors, Int.toNat (m % (p : ℤ)) ∈ Cls p)).card : ℝ) =
        (N : ℝ) * (∏ p ∈ d.primeFactors, (ρ p : ℝ)) / (d : ℝ) + rd) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  set S_int := (Finset.Ico (0 : ℤ) (N : ℤ)).filter (fun m => ∀ p ∈ d.primeFactors, Int.toNat (m % (p : ℤ)) ∈ Cls p)
  set S_nat := (Finset.range N).filter (fun k => ∀ p ∈ d.primeFactors, k % p ∈ Cls p)
  have hcard_eq : S_int.card = S_nat.card := by
    refine Finset.card_bij (fun m _ => m.toNat) ?_ ?_ ?_
    · intro m hm; rcases Finset.mem_filter.mp hm with ⟨hmK, hcond⟩
      rcases Finset.mem_Ico.mp hmK with ⟨hm0, hmN⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun p hp => ?_⟩
      have hcast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
      have hmod : (m.toNat % p : ℕ) = Int.toNat (m % (p : ℤ)) := by rw [← hcast]; norm_cast
      rw [hmod]; exact hcond p hp
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₁).1).1
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₂).1).1; omega
    · intro k hk; rcases Finset.mem_filter.mp hk with ⟨hkN, hcond⟩
      refine ⟨(k : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast Finset.mem_range.mp hkN⟩,
        fun p hp => by
          have hmod : Int.toNat ((k : ℤ) % (p : ℤ)) = k % p := by
            rw [← Int.natCast_emod, Int.toNat_natCast]
          rw [hmod]; exact hcond p hp⟩, Int.toNat_natCast k⟩
  set R_d := (Finset.range d).filter (fun r => ∀ p ∈ d.primeFactors, r % p ∈ Cls p)
  have hpart : S_nat.card = ∑ r ∈ R_d, ((Finset.range N).filter (fun k => k % d = r)).card := by
    have hdisj : S_nat = R_d.biUnion (fun r => (Finset.range N).filter (fun k => k % d = r)) := by
      ext k; simp only [S_nat, R_d, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨hkN, hcond⟩
        refine ⟨k % d, ⟨Nat.mod_lt k hd_pos, fun p hp => ?_⟩, ⟨hkN, rfl⟩⟩
        rw [Nat.mod_mod_of_dvd k (Nat.dvd_of_mem_primeFactors hp)]; exact hcond p hp
      · rintro ⟨r, ⟨_, hrcond⟩, ⟨hkN, hkr⟩⟩
        refine ⟨hkN, fun p hp => ?_⟩
        rw [← Nat.mod_mod_of_dvd k (Nat.dvd_of_mem_primeFactors hp), hkr]; exact hrcond p hp
    rw [hdisj, Finset.card_biUnion]
    intro r₁ _ r₂ _ hne
    exact Finset.disjoint_left.mpr fun k hk₁ hk₂ => hne ((Finset.mem_filter.mp hk₁).2.symm.trans (Finset.mem_filter.mp hk₂).2)
  have hRcard_R : (R_d.card : ℝ) = ∏ p ∈ d.primeFactors, (ρ p : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast es_crt_card d hd Cls ρ hCls
  refine ⟨(S_int.card : ℝ) - (N : ℝ) * (∏ p ∈ d.primeFactors, (ρ p : ℝ)) / (d : ℝ), ?_, by ring⟩
  rw [hcard_eq, hpart, Nat.cast_sum]
  have hmain : (N : ℝ) * (∏ p ∈ d.primeFactors, (ρ p : ℝ)) / (d : ℝ) = ∑ _r ∈ R_d, (N : ℝ) / (d : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hRcard_R]; ring
  rw [hmain, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ R_d, _| ≤ ∑ r ∈ R_d, |(((Finset.range N).filter (fun k => k % d = r)).card : ℝ) - (N : ℝ) / (d : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R_d, (1 : ℝ) :=
        Finset.sum_le_sum fun r hr => es_card_mod_err N d r hd_pos (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    _ = ∏ p ∈ d.primeFactors, (ρ p : ℝ) := by simp [hRcard_R]

private def es_Cls (N a Q l : ℕ) : Finset ℕ :=
  (Finset.range l).filter (fun t => (Q + t) % l = 0 ∨ (a * (Q + t)) % l = N % l)

private theorem es_Cls_props (N a Q l : ℕ) (hN : Even N) (hl : l.Prime) (hcop : Nat.Coprime a N) :
    1 ≤ (es_Cls N a Q l).card ∧ (es_Cls N a Q l).card ≤ min 2 (l - 1) ∧
    (¬ l ∣ a → ¬ l ∣ N → 2 ≤ (es_Cls N a Q l).card) := by
  have : Fact l.Prime := ⟨hl⟩
  have : NeZero l := ⟨hl.ne_zero⟩
  have hex0 : ∃ t, t < l ∧ (Q + t) % l = 0 :=
    ⟨(-(Q : ZMod l)).val, ZMod.val_lt _, Nat.mod_eq_zero_of_dvd
      (by rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val]; ring)⟩
  have huniq0 : ∀ {t₁ t₂}, t₁ < l → t₂ < l → (Q + t₁) % l = 0 → (Q + t₂) % l = 0 → t₁ = t₂ :=
    fun h₁ h₂ e₁ e₂ => (Nat.ModEq.add_left_cancel' Q (e₁.trans e₂.symm)).eq_of_lt_of_lt h₁ h₂
  have huniq1 : ∀ {t₁ t₂}, t₁ < l → t₂ < l → (a * (Q + t₁)) % l = N % l → (a * (Q + t₂)) % l = N % l → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ e₁ e₂
    by_cases hla : l ∣ a
    · exfalso
      have hlN : l ∣ N := Nat.dvd_of_mod_eq_zero (e₁.symm.trans (Nat.mod_eq_zero_of_dvd (hla.mul_right _)))
      exact hl.ne_one (Nat.eq_one_of_dvd_coprimes hcop hla hlN)
    · exact (Nat.ModEq.add_left_cancel' Q (Nat.ModEq.cancel_left_of_coprime
        (hl.coprime_iff_not_dvd.mpr hla) (e₁.trans e₂.symm))).eq_of_lt_of_lt h₁ h₂
  have hle2 : (es_Cls N a Q l).card ≤ 2 := by
    have h1 : ((Finset.range l).filter (fun t => (Q + t) % l = 0)).card ≤ 1 :=
      Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => huniq0 (Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1) (Finset.mem_filter.mp ht₁).2 (Finset.mem_filter.mp ht₂).2
    have h2 : ((Finset.range l).filter (fun t => (a * (Q + t)) % l = N % l)).card ≤ 1 :=
      Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => huniq1 (Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1) (Finset.mem_filter.mp ht₁).2 (Finset.mem_filter.mp ht₂).2
    unfold es_Cls; rw [Finset.filter_or]; exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, ht, h0⟩ := hex0
    exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, Or.inl h0⟩⟩)
  · by_cases hl2 : l = 2
    · subst hl2
      have hN2 : N % 2 = 0 := Nat.even_iff.mp hN
      have ha2 : a % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
        · exact absurd hcop (Nat.not_coprime_of_dvd_of_dvd (by norm_num) (Nat.dvd_of_mod_eq_zero h0) (Nat.dvd_of_mod_eq_zero hN2))
        · exact h1
      have h1 : (es_Cls N a Q 2).card ≤ 1 := Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ => by
        have key : ∀ t, ((Q + t) % 2 = 0 ∨ (a * (Q + t)) % 2 = N % 2) → (Q + t) % 2 = 0 := fun t ht =>
          ht.elim id fun h => by rwa [hN2, Nat.mul_mod, ha2, one_mul, Nat.mod_mod] at h
        exact huniq0 (Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1)
          (key t₁ (Finset.mem_filter.mp ht₁).2) (key t₂ (Finset.mem_filter.mp ht₂).2)
      exact le_min hle2 (by omega)
    · have := hl.two_le; exact le_min hle2 (by omega)
  · intro hla hlN
    obtain ⟨t₁, ht₁, e₁⟩ := hex0
    have ha0 : (a : ZMod l) ≠ 0 := fun h => hla ((ZMod.natCast_eq_zero_iff a l).mp h)
    let t₂ := ((N : ZMod l) * (a : ZMod l)⁻¹ - (Q : ZMod l)).val
    have ht₂ : t₂ < l := ZMod.val_lt _
    have e₂ : (a * (Q + t₂)) % l = N % l := by
      rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val]
      calc (a : ZMod l) * ((Q : ZMod l) + ((N : ZMod l) * (a : ZMod l)⁻¹ - (Q : ZMod l)))
          = (N : ZMod l) * ((a : ZMod l) * (a : ZMod l)⁻¹) := by ring
        _ = (N : ZMod l) := by rw [mul_inv_cancel₀ ha0, mul_one]
    refine Nat.succ_le_of_lt (Finset.one_lt_card.mpr
      ⟨t₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht₁, Or.inl e₁⟩,
       t₂, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht₂, Or.inr e₂⟩, fun h12 => hlN ?_⟩)
    apply Nat.dvd_of_mod_eq_zero
    rw [← e₂, ← h12]
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero e₁).mul_left a)

private theorem es_euler_le (z : ℝ) (hz : 1 < z) :
    ∏ l ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime, (1 - 1 / (l : ℝ)) ≤ 1 / Real.log z := by
  have hlog : 0 < Real.log z := Real.log_pos hz
  have h1 : Real.log z ≤ ∑ m ∈ Finset.Icc 1 (Nat.floor z), ((m : ℝ))⁻¹ := by
    have h := log_le_harmonic_floor z (by linarith)
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h; exact h
  let invHom : ℕ →* ℝ := { toFun := fun n => ((n : ℝ))⁻¹, map_one' := by simp, map_mul' := fun m n => by simp [mul_comm] }
  have hharm : ∑ m ∈ Finset.Icc 1 (Nat.floor z), ((m : ℝ))⁻¹ ≤
      ∏ p ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹)⁻¹ := by
    have hnorm : ∀ p : ℕ, p.Prime → ‖invHom p‖ < 1 := fun p hp => by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      change ‖((p : ℝ))⁻¹‖ < 1; rw [Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ hp1
    have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := invHom) (fun {p} hp => hnorm p hp) (Finset.range (Nat.floor z + 1))).2
    have h' := hasSum_subtype_iff_indicator.mp h
    have h2 := sum_le_hasSum (Finset.Icc 1 (Nat.floor z))
      (fun i _ => Set.indicator_nonneg (fun m _ => by change 0 ≤ ((m : ℝ))⁻¹; positivity) i) h'
    have h3 : ∑ m ∈ Finset.Icc 1 (Nat.floor z),
        (Nat.factoredNumbers (Finset.range (Nat.floor z + 1))).indicator (⇑invHom) m =
        ∑ m ∈ Finset.Icc 1 (Nat.floor z), ((m : ℝ))⁻¹ := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_Icc.mp hm
      have hmem : m ∈ Nat.factoredNumbers (Finset.range (Nat.floor z + 1)) :=
        Nat.mem_factoredNumbers'.mpr fun p _ hpm => Finset.mem_range.mpr (by have := Nat.le_of_dvd (by omega) hpm; omega)
      rw [Set.indicator_of_mem hmem]; rfl
    rw [h3] at h2; exact h2
  have hEpos : 0 < ∏ l ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime, (1 - 1 / (l : ℝ)) :=
    Finset.prod_pos fun l hl => by
      have h2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hl).2.two_le
      have : 1 / (l : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2; linarith
  have h3 : (∏ l ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime, (1 - 1 / (l : ℝ)))⁻¹ =
      ∏ p ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime, (1 - ((p : ℝ))⁻¹)⁻¹ := by
    rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun _ _ => by rw [one_div]
  rw [← h3] at hharm
  rw [le_div_iff₀ hlog]
  calc _ ≤ (∏ l ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime, (1 - 1 / (l : ℝ))) *
          (∏ l ∈ (Finset.range (Nat.floor z + 1)).filter Nat.Prime, (1 - 1 / (l : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left (h1.trans hharm) hEpos.le
    _ = 1 := mul_inv_cancel₀ hEpos.ne'

private theorem es_V_le (N a Q Z : ℕ) (hN : Even N) (hN0 : N ≠ 0) (ha : 1 ≤ a) (hcop : Nat.Coprime a N) :
    ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - ((es_Cls N a Q l).card : ℝ) / (l : ℝ)) ≤
      (∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - 1 / (l : ℝ))) ^ 2 * (2 * rho a * rho N) := by
  let f : ℕ → ℝ := fun l =>
    (if l = 2 then (2 : ℝ) else 1) *
      ((if l ∣ a then (if 2 < l then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1) else 1) *
       (if l ∣ N then (if 2 < l then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1) else 1))
  have hrat : ∀ p : ℕ, 3 ≤ p → (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := fun p hp => by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    rw [le_div_iff₀ (by linarith)]; linarith
  have hstep : ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - ((es_Cls N a Q l).card : ℝ) / (l : ℝ)) ≤
      ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, ((1 - 1 / (l : ℝ)) ^ 2 * f l) := by
    refine Finset.prod_le_prod₀ (fun l hl => ?_) (fun l hl => ?_)
    · have hlp := (Finset.mem_filter.mp hl).2
      have h2 : ((es_Cls N a Q l).card : ℝ) ≤ 2 := by exact_mod_cast (es_Cls_props N a Q l hN hlp hcop).2.1.trans (min_le_left _ _)
      have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hlp.two_le
      have : ((es_Cls N a Q l).card : ℝ) / (l : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    · have hlp := (Finset.mem_filter.mp hl).2
      have hpr := es_Cls_props N a Q l hN hlp hcop
      have hr1 : (1 : ℝ) ≤ ((es_Cls N a Q l).card : ℝ) := by exact_mod_cast hpr.1
      by_cases hl2 : l = 2
      · subst hl2
        have h2a : ¬ 2 ∣ a := fun h => Nat.not_coprime_of_dvd_of_dvd (by norm_num) h hN.two_dvd hcop
        have hf2 : f 2 = 2 := by dsimp [f]; simp
        rw [hf2]; norm_num; linarith
      · have hl3 : 3 ≤ l := by have := hlp.two_le; omega
        have hx : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl3
        have h1one : 1 - ((es_Cls N a Q l).card : ℝ) / (l : ℝ) ≤
            (1 - 1 / (l : ℝ)) ^ 2 * (((l : ℝ) - 1) / ((l : ℝ) - 2)) := by
          have h1 : 1 - ((es_Cls N a Q l).card : ℝ) / (l : ℝ) ≤ 1 - 1 / (l : ℝ) := by
            have := div_le_div_of_nonneg_right hr1 (by linarith : (0 : ℝ) ≤ (l : ℝ)); linarith
          have h2 : (1 - 1 / (l : ℝ)) ^ 2 * (((l : ℝ) - 1) / ((l : ℝ) - 2)) - (1 - 1 / (l : ℝ)) =
              (1 - 1 / (l : ℝ)) / ((l : ℝ) * ((l : ℝ) - 2)) := by
            have h0 : (l : ℝ) ≠ 0 := by linarith
            have h2' : (l : ℝ) - 2 ≠ 0 := by linarith
            field_simp; ring
          have h3 : 0 ≤ (1 - 1 / (l : ℝ)) / ((l : ℝ) * ((l : ℝ) - 2)) :=
            div_nonneg (by have : 1 / (l : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith) (by nlinarith)
          linarith
        by_cases hla : l ∣ a
        · have hlN : ¬ l ∣ N := fun h => hlp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hla h)
          have hfl : f l = ((l : ℝ) - 1) / ((l : ℝ) - 2) := by
            dsimp [f]; rw [ite_eq_right hl2, ite_eq_left hla, ite_eq_left (by omega : 2 < l), ite_eq_right hlN, one_mul, mul_one]
          rw [hfl]; exact h1one
        · by_cases hlN : l ∣ N
          · have hfl : f l = ((l : ℝ) - 1) / ((l : ℝ) - 2) := by
              dsimp [f]; rw [ite_eq_right hl2, ite_eq_right hla, ite_eq_left hlN, ite_eq_left (by omega : 2 < l), one_mul, one_mul]
            rw [hfl]; exact h1one
          · have hfl : f l = 1 := by
              dsimp [f]; rw [ite_eq_right hl2, ite_eq_right hla, ite_eq_right hlN, one_mul, one_mul]
            rw [hfl, mul_one]
            have hr2 : (2 : ℝ) ≤ ((es_Cls N a Q l).card : ℝ) := by exact_mod_cast hpr.2.2 hla hlN
            have h1 : 2 / (l : ℝ) ≤ ((es_Cls N a Q l).card : ℝ) / (l : ℝ) := div_le_div_of_nonneg_right hr2 (by linarith)
            have hsq : (1 - 1 / (l : ℝ)) ^ 2 = 1 - 2 / (l : ℝ) + (1 / (l : ℝ)) ^ 2 := by ring
            linarith [sq_nonneg (1 / (l : ℝ))]
  rw [Finset.prod_mul_distrib, Finset.prod_pow] at hstep
  refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  dsimp only [f]; rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have h1 : ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (if l = 2 then (2 : ℝ) else 1) ≤ 2 := by
    rw [Finset.prod_ite_eq']; split_ifs <;> norm_num
  have hite : ∀ m : ℕ, 0 < m → ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime,
      (if l ∣ m then (if 2 < l then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1) else 1) ≤ rho m := by
    intro m hm; unfold rho
    have hrew : ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime,
          (if l ∣ m then (if 2 < l then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1) else 1) =
        ∏ l ∈ ((Finset.range (Z + 1)).filter Nat.Prime).filter (fun l => l ∣ m ∧ 2 < l),
          ((l : ℝ) - 1) / ((l : ℝ) - 2) := by
      symm; rw [Finset.prod_filter]
      exact Finset.prod_congr rfl fun l _ => by by_cases h1 : l ∣ m <;> by_cases h2 : 2 < l <;> simp [h1, h2]
    rw [hrew]
    refine Finset.prod_le_prod_of_subset_of_one_le₀ ?_ ?_ ?_
    · intro l hl; obtain ⟨hlP, hlm, hl2⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hlP).2, hlm, by omega⟩, hl2⟩
    · intro l hl; exact zero_le_one.trans (hrat l (by have := (Finset.mem_filter.mp hl).2.2; omega))
    · intro p hp _; exact hrat p (by have := (Finset.mem_filter.mp hp).2; omega)
  have hnn : ∀ m : ℕ, 0 ≤ ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime,
      (if l ∣ m then (if 2 < l then ((l : ℝ) - 1) / ((l : ℝ) - 2) else 1) else 1) := fun m =>
    Finset.prod_nonneg fun l _ => by
      split_ifs with _ h2
      · exact zero_le_one.trans (hrat l (by omega))
      · exact zero_le_one
      · exact zero_le_one
  calc _ ≤ 2 * (rho a * rho N) :=
        mul_le_mul h1 (mul_le_mul (hite a ha) (hite N (Nat.pos_of_ne_zero hN0)) (hnn N) (zero_le_one.trans (rho_ge_one a)))
          (mul_nonneg (hnn a) (hnn N)) (by norm_num)
    _ = 2 * rho a * rho N := by ring

theorem edge_sieve_loc : ∃ CS : ℝ, 0 < CS ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    ∀ a Q n : ℕ, 1 ≤ a → Nat.Coprime a N → 1 ≤ n →
      (((Finset.Ico Q (Q + n)).filter (fun q => q.Prime ∧ (N - a * q).Prime)).card : ℝ) ≤
        CS * rho a * Sval N * (n : ℝ) / (Real.log (N : ℝ)) ^ 2 + (N : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨C, hC, hS⟩ := Conjectures.Goldbach.KcOmegaFundamentalSieve
  have hC2 := C2_pos
  have hlarge : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      C * ((N : ℝ) ^ ((1 : ℝ) / 4) * Real.log ((N : ℝ) ^ ((1 : ℝ) / 4))) +
        2 * ((N : ℝ) ^ ((1 : ℝ) / 8) + 1) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
    refine ⟨Nat.ceil ((6 * C + 4) ^ 24), fun N hN => ?_⟩
    have hNr : (6 * C + 4) ^ 24 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    set w := (N : ℝ) ^ ((1 : ℝ) / 24)
    have hw0 : 0 ≤ w := Real.rpow_nonneg hN0 _
    have hrpow : ∀ (k : ℕ) (e : ℝ), e = (k : ℝ) / 24 → (N : ℝ) ^ e = w ^ k := fun k e he => by
      dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN0, he]; congr 1; ring
    have hw24 : w ^ 24 = (N : ℝ) := by rw [← hrpow 24 1 (by norm_num), Real.rpow_one]
    have hwC : 6 * C + 4 ≤ w := (pow_le_pow_iff_left₀ (by linarith) hw0 (by norm_num : 24 ≠ 0)).mp (by rw [hw24]; exact hNr)
    have hlogw : Real.log w ≤ w := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < w)]
    rw [hrpow 6 ((1 : ℝ) / 4) (by norm_num), hrpow 3 ((1 : ℝ) / 8) (by norm_num),
      hrpow 8 ((1 : ℝ) / 3) (by norm_num), Real.log_pow]
    have e1 : C * (w ^ 6 * (((6 : ℕ) : ℝ) * Real.log w)) ≤ 6 * C * w ^ 7 := by
      have : w ^ 6 * (((6 : ℕ) : ℝ) * Real.log w) ≤ w ^ 6 * (6 * w) :=
        mul_le_mul_of_nonneg_left (by push_cast; linarith) (pow_nonneg hw0 6)
      calc _ ≤ C * (w ^ 6 * (6 * w)) := mul_le_mul_of_nonneg_left this hC.le
        _ = 6 * C * w ^ 7 := by ring
    have e2 : w ^ 3 ≤ w ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have e3 : 1 ≤ w ^ 7 := one_le_pow₀ (by linarith)
    have e4 : (6 * C + 4) * w ^ 7 ≤ w ^ 8 := by
      calc (6 * C + 4) * w ^ 7 ≤ w * w ^ 7 := mul_le_mul_of_nonneg_right hwC (pow_nonneg hw0 7)
        _ = w ^ 8 := by ring
    linarith
  obtain ⟨N₁, hN₁⟩ := hlarge
  refine ⟨64 * (1 + C) / C2, div_pos (mul_pos (by norm_num) (by linarith)) hC2, max N₁ 256,
    fun N hN hev a Q n ha hcop hn => ?_⟩
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN256 : 256 ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set z0 : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8)
  set y : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have hz2 : 2 ≤ z0 := by
    have h256 : (256 : ℝ) ^ ((1 : ℝ) / 8) = 2 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact h256.symm.trans_le (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN256) (by norm_num))
  have hzy : z0 < y := Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast show 1 < N by omega) (by norm_num)
  have hlogz : Real.log z0 = Real.log (N : ℝ) / 8 := by dsimp [z0]; rw [Real.log_rpow hN0]; ring
  have hsieve := hS z0 y (fun l => (es_Cls N a Q l).card) (es_Cls N a Q)
    (Finset.Ico (0 : ℤ) (n : ℤ)) (n : ℝ) hz2 hzy hnpos
    (fun l hl _ => ⟨rfl, (es_Cls_props N a Q l hev hl hcop).2.1, fun c hc => Finset.mem_range.mp (Finset.mem_filter.mp hc).1⟩)
    (fun d hd _ _ => es_ico_level n d hd (es_Cls N a Q) (fun l => (es_Cls N a Q l).card)
      (fun p _ => ⟨rfl, fun c hc => Finset.mem_range.mp (Finset.mem_filter.mp hc).1⟩))
  dsimp only at hsieve
  have hE : ∏ l ∈ (Finset.range (Nat.floor z0 + 1)).filter Nat.Prime, (1 - 1 / (l : ℝ)) ≤ 8 / Real.log (N : ℝ) := by
    have := es_euler_le z0 (by linarith); rwa [hlogz, one_div_div] at this
  -- Count survivors vs primes in `[Q, Q + n)`
  set Wset := (Finset.Ico Q (Q + n)).filter (fun q => q.Prime ∧ (N - a * q).Prime)
  set Z := Nat.floor z0
  have hWcard : Wset.card ≤ ((Finset.Ico (0 : ℤ) (n : ℤ)).filter (fun m =>
      ∀ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, Int.toNat (m % (l : ℤ)) ∉ es_Cls N a Q l)).card + 2 * (Z + 1) := by
    have hsub : Wset ⊆ (Wset.filter (fun q => q ≤ Z) ∪ Wset.filter (fun q => N - a * q ≤ Z)) ∪
        Wset.filter (fun q => Z < q ∧ Z < N - a * q) := fun q hq => by
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h1 : q ≤ Z
      · exact Or.inl (Or.inl ⟨hq, h1⟩)
      · by_cases h2 : N - a * q ≤ Z
        · exact Or.inl (Or.inr ⟨hq, h2⟩)
        · exact Or.inr ⟨hq, by omega, by omega⟩
    have h1 : (Wset.filter (fun q => q ≤ Z)).card ≤ Z + 1 := by
      simpa [Finset.card_range] using Finset.card_le_card (show Wset.filter (fun q => q ≤ Z) ⊆ Finset.range (Z + 1) from
        fun q hq => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hq).2; omega))
    have h2 : (Wset.filter (fun q => N - a * q ≤ Z)).card ≤ Z + 1 := by
      have h := Finset.card_le_card_of_injOn (s := Wset.filter (fun q => N - a * q ≤ Z)) (t := Finset.range (Z + 1))
        (fun q => N - a * q)
        (fun q hq => Finset.mem_coe.mpr (Finset.mem_range.mpr (by
          dsimp only; have := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2; omega)))
        (fun q₁ hq₁ q₂ hq₂ heq => by
          have hp₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).1).2.2.pos
          have hp₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).1).2.2.pos
          dsimp only at heq; exact Nat.eq_of_mul_eq_mul_left ha (by omega))
      simpa [Finset.card_range] using h
    have h3 : (Wset.filter (fun q => Z < q ∧ Z < N - a * q)).card ≤
        ((Finset.Ico (0 : ℤ) (n : ℤ)).filter (fun m =>
          ∀ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, Int.toNat (m % (l : ℤ)) ∉ es_Cls N a Q l)).card := by
      refine Finset.card_le_card_of_injOn (fun q : ℕ => ((q - Q : ℕ) : ℤ)) ?_ ?_
      · intro q hq
        obtain ⟨hqW, hqZ, hqZ'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
        obtain ⟨hqI, hqp, hNp⟩ := Finset.mem_filter.mp hqW
        obtain ⟨hQq, hqn⟩ := Finset.mem_Ico.mp hqI
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, fun l hl => ?_⟩)
        obtain ⟨hlr, hlp⟩ := Finset.mem_filter.mp hl
        have hlZ := Finset.mem_range.mp hlr
        have hmod : Int.toNat (((q - Q : ℕ) : ℤ) % (l : ℤ)) = (q - Q) % l := by
          rw [← Int.natCast_emod, Int.toNat_natCast]
        rw [hmod]; unfold es_Cls; rw [Finset.mem_filter]; rintro ⟨_, h | h⟩
        · rw [Nat.add_mod_mod, Nat.add_sub_of_le hQq] at h
          have := (Nat.prime_dvd_prime_iff_eq hlp hqp).mp (Nat.dvd_of_mod_eq_zero h); omega
        · have e1 : (q - Q) % l ≡ q - Q [MOD l] := Nat.mod_modEq _ _
          have e2 : a * (Q + (q - Q) % l) ≡ a * (Q + (q - Q)) [MOD l] := (e1.add_left Q).mul_left a
          rw [Nat.add_sub_of_le hQq] at e2
          have e3 : a * q ≡ N [MOD l] := e2.symm.trans h
          have haq : a * q ≤ N := by have := hNp.pos; omega
          have := (Nat.prime_dvd_prime_iff_eq hlp hNp).mp ((Nat.modEq_iff_dvd' haq).mp e3); omega
      · intro q₁ hq₁ q₂ hq₂ heq
        have hQ₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).1).1).1
        have hQ₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).1).1).1
        dsimp only at heq; omega
    have e1 := Finset.card_le_card hsub
    have e2 := Finset.card_union_le (Wset.filter (fun q => q ≤ Z) ∪ Wset.filter (fun q => N - a * q ≤ Z))
      (Wset.filter (fun q => Z < q ∧ Z < N - a * q))
    have e3 := Finset.card_union_le (Wset.filter (fun q => q ≤ Z)) (Wset.filter (fun q => N - a * q ≤ Z))
    omega
  have hVnn : 0 ≤ ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - ((es_Cls N a Q l).card : ℝ) / (l : ℝ)) :=
    Finset.prod_nonneg fun l hl => by
      have hlp := (Finset.mem_filter.mp hl).2
      have h2 : ((es_Cls N a Q l).card : ℝ) ≤ 2 := by exact_mod_cast (es_Cls_props N a Q l hev hlp hcop).2.1.trans (min_le_left _ _)
      have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hlp.two_le
      have : ((es_Cls N a Q l).card : ℝ) / (l : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
  have hEnn : 0 ≤ ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - 1 / (l : ℝ)) :=
    Finset.prod_nonneg fun l hl => by
      have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hl).2.two_le
      have : 1 / (l : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith
  have hVle := (es_V_le N a Q Z hev (by omega) ha hcop).trans
    (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ hEnn hE 2).trans_eq (by rw [div_pow]; norm_num : (8 / Real.log (N : ℝ)) ^ 2 = 64 / Real.log (N : ℝ) ^ 2))
      (by have := zero_le_one.trans (rho_ge_one a); have := zero_le_one.trans (rho_ge_one N); positivity))
  have hexp : Real.exp (-(Real.log y / Real.log z0)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have : 0 ≤ Real.log y / Real.log z0 := div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith)); linarith)
  have hS_up := (abs_le.mp hsieve).2
  have hWreal : (Wset.card : ℝ) ≤
      (((Finset.Ico (0 : ℤ) (n : ℤ)).filter (fun m =>
        ∀ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, Int.toNat (m % (l : ℤ)) ∉ es_Cls N a Q l)).card : ℝ) +
      2 * (z0 + 1) := by
    have h1 : (Wset.card : ℝ) ≤
        (((Finset.Ico (0 : ℤ) (n : ℤ)).filter (fun m =>
          ∀ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, Int.toNat (m % (l : ℤ)) ∉ es_Cls N a Q l)).card : ℝ) +
        2 * ((Z : ℝ) + 1) := by exact_mod_cast hWcard
    linarith [Nat.floor_le (by linarith : 0 ≤ z0)]
  have hT := hN₁ N hNN₁
  have hmain : (1 + C) * ((n : ℝ) * (64 / Real.log (N : ℝ) ^ 2 * (2 * rho a * rho N))) =
      64 * (1 + C) / C2 * rho a * Sval N * (n : ℝ) / Real.log (N : ℝ) ^ 2 := by
    have hSval_eq : Sval N = 2 * C2 * rho N := rfl
    rw [hSval_eq]; field_simp [hC2.ne']
  have hnV : 0 ≤ (n : ℝ) * ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - ((es_Cls N a Q l).card : ℝ) / (l : ℝ)) :=
    mul_nonneg hnpos.le hVnn
  have h1 : (n : ℝ) * (∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - ((es_Cls N a Q l).card : ℝ) / (l : ℝ))) *
      Real.exp (-(Real.log y / Real.log z0)) ≤
      (n : ℝ) * (∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - ((es_Cls N a Q l).card : ℝ) / (l : ℝ))) :=
    (mul_le_mul_of_nonneg_left hexp hnV).trans_eq (mul_one _)
  have h2 : (1 + C) * ((n : ℝ) * ∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - ((es_Cls N a Q l).card : ℝ) / (l : ℝ))) ≤
      (1 + C) * ((n : ℝ) * (64 / Real.log (N : ℝ) ^ 2 * (2 * rho a * rho N))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVle hnpos.le) (by linarith)
  have h3 : C * ((n : ℝ) * (∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - ((es_Cls N a Q l).card : ℝ) / (l : ℝ))) *
      Real.exp (-(Real.log y / Real.log z0)) + y * Real.log y) ≤
      C * ((n : ℝ) * (∏ l ∈ (Finset.range (Z + 1)).filter Nat.Prime, (1 - ((es_Cls N a Q l).card : ℝ) / (l : ℝ))) + y * Real.log y) :=
    mul_le_mul_of_nonneg_left (by linarith) hC.le
  rw [← hmain]; linarith

private theorem edge_count_aux (r : ℕ) (hr : 7 ≤ r) (B η CM MM : ℝ)
    (hB : 12 ≤ B) (hη : 0 < η) (hCM : 0 < CM) :
    ∀ᶠ N : ℕ in atTop,
      100 ≤ N ∧ 3 ≤ Real.log (N : ℝ) ∧
      (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r ≤ 2 ∧
      (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ r ≤ 2 * (Real.log (Real.log (N : ℝ))) ^ r ∧
      (2 : ℝ) ≤ η * (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 100) ∧
      2 * (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤
        η * (2 * C2) * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpowB : ∀ᶠ N : ℕ in atTop, (4 * (r : ℝ) + 4) ≤ (Real.log (N : ℝ)) ^ B :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < B by linarith)).comp hlog).eventually (eventually_ge_atTop _)
  have hll_big : ∀ᶠ N : ℕ in atTop, (|MM| + CM + 2) ≤ ((2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) - 1) * Real.log (Real.log (N : ℝ)) := by
    have hpos : 0 < (2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) :=
        Real.one_lt_rpow (by norm_num) (by positivity)
      linarith
    filter_upwards [(Real.tendsto_log_atTop.comp hlog).eventually
      (eventually_ge_atTop ((|MM| + CM + 2) / ((2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) - 1)))] with N hN
    have := mul_le_mul_of_nonneg_left hN hpos.le
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  have hNbig1 : ∀ᶠ N : ℕ in atTop, 2 / η ≤ (N : ℝ) ^ ((99 : ℝ) / 100) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hNbig2 : ∀ᶠ N : ℕ in atTop,
      2 * (Real.log (N : ℝ)) ^ (2 : ℝ) ≤ (η * (2 * C2) / (Nat.factorial r : ℝ)) * (N : ℝ) ^ ((197 : ℝ) / 300) := by
    set c := η * (2 * C2) / (Nat.factorial r : ℝ)
    have hc : 0 < c := by have := C2_pos; positivity
    have hlo := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 197 / 300)).bound (show 0 < c / 2 by linarith)
    filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop).eventually hlo,
      hlog.eventually (eventually_ge_atTop (1 : ℝ)), eventually_ge_atTop (1 : ℕ)] with N hb hL1 hN1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] at hb
    linarith
  filter_upwards [eventually_ge_atTop (100 : ℕ), hlog.eventually (eventually_ge_atTop (3 : ℝ)),
    hpowB, hll_big, hNbig1, hNbig2] with N hN100 hL3 hLB hll hNb1 hNb2
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
  have hll1 : 1 ≤ Real.log (Real.log (N : ℝ)) := by
    have : Real.exp 1 ≤ Real.log (N : ℝ) := Real.exp_one_lt_three.le.trans hL3
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  refine ⟨hN100, hL3, ?_, ?_, ?_, ?_⟩
  · have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast show 0 < r by omega
    have h1 : 2 / ((Real.log (N : ℝ)) ^ B - 2) ≤ 1 / (2 * (r : ℝ)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have h2 : (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r ≤ Real.exp ((r : ℝ) * (1 / (2 * (r : ℝ)))) := by
      have hnn1 : 0 ≤ 1 + 2 / ((Real.log (N : ℝ)) ^ B - 2) := by
        have : 0 ≤ 2 / ((Real.log (N : ℝ)) ^ B - 2) := div_nonneg (by norm_num) (by linarith)
        linarith
      have hexp1 : 1 + 1 / (2 * (r : ℝ)) ≤ Real.exp (1 / (2 * (r : ℝ))) := by
        rw [add_comm]; exact Real.add_one_le_exp (1 / (2 * (r : ℝ)))
      calc _ ≤ (1 + 1 / (2 * (r : ℝ))) ^ r := pow_le_pow_left₀ hnn1 (by linarith) r
        _ ≤ (Real.exp (1 / (2 * (r : ℝ)))) ^ r := pow_le_pow_left₀ (by positivity) hexp1 r
        _ = Real.exp ((r : ℝ) * (1 / (2 * (r : ℝ)))) := (Real.exp_nat_mul _ r).symm
    have h3 : (r : ℝ) * (1 / (2 * (r : ℝ))) = 1 / 2 := by field_simp [hr0.ne']
    rw [h3] at h2
    have he12 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
      have hsq : (Real.exp ((1 : ℝ) / 2)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos ((1 : ℝ) / 2)]
    exact h2.trans he12
  · have h1 : Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2) ≤ (2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (Real.log (N : ℝ)) := by linarith
    calc (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ r
        ≤ ((2 : ℝ) ^ ((1 : ℝ) / (r : ℝ)) * Real.log (Real.log (N : ℝ))) ^ r :=
          pow_le_pow_left₀ (by linarith [abs_nonneg MM]) h1 r
      _ = ((2 : ℝ) ^ ((1 : ℝ) / (r : ℝ))) ^ r * (Real.log (Real.log (N : ℝ))) ^ r := mul_pow _ _ _
      _ = 2 * (Real.log (Real.log (N : ℝ))) ^ r := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel (by positivity : (r : ℝ) ≠ 0), Real.rpow_one]
  · rw [le_div_iff₀ (Real.rpow_pos_of_pos hN0 _)]
    have h1 := mul_le_mul_of_nonneg_left hNb1 hη.le
    rw [mul_div_cancel₀ _ hη.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN0.le ((1 : ℝ) / 100))
    rw [mul_assoc, ← Real.rpow_add hN0, show ((99 : ℝ) / 100) + (1 : ℝ) / 100 = 1 by norm_num, Real.rpow_one] at h2
    linarith
  · have hL2 : (Real.log (N : ℝ)) ^ (2 : ℝ) = (Real.log (N : ℝ)) ^ 2 := Real.rpow_natCast _ 2
    rw [hL2] at hNb2
    have hpow : (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((197 : ℝ) / 300) = (N : ℝ) := by
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num
    have hll_r : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ r := one_le_pow₀ hll1
    have hden_pos : 0 < (Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
    rw [le_div_iff₀ hden_pos]
    calc 2 * (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 3) * ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2)
        = ((N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 3)) * (Nat.factorial r : ℝ) * (2 * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 3)) * (Nat.factorial r : ℝ) *
            ((η * (2 * C2) / (Nat.factorial r : ℝ)) * (N : ℝ) ^ ((197 : ℝ) / 300)) :=
          mul_le_mul_of_nonneg_left hNb2 (by positivity)
      _ = η * (2 * C2) * ((N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((197 : ℝ) / 300)) := by
          have hf : (Nat.factorial r : ℝ) ≠ 0 := by positivity
          field_simp [hf]
      _ = η * (2 * C2) * (N : ℝ) * 1 := by rw [hpow, mul_one]
      _ ≤ η * (2 * C2) * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r :=
          mul_le_mul_of_nonneg_left hll_r (by have := C2_pos; positivity)

/-- Uniform upper bound on the edge primes (`p < u0 η N` or `p > v0 η N`) represented by `Munion`,
    with constant `C_E` independent of `η`! -/
theorem edge_count_Munion_le {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k) (hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k)
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    {B ζ δd : ℝ} (hB : 12 ≤ B) (hζlo : (1 : ℝ) / 2 ≤ ζ) (hζ1 : ζ < 1)
    (hδ0 : 0 < δd) (hδhi : δd ≤ 1 / 200) :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        (((Finset.range N).filter (fun p => p.Prime ∧ (p < KcSieveInterior.u0 η N ∨ KcSieveInterior.v0 η N < p) ∧
            ∃ a' ∈ Munion θ B ζ δd r N, a' ∣ N - p ∧ ((N - p) / a').Prime)).card : ℝ) ≤
          C_E * η * Hval (r + 1) N := by
  obtain ⟨CS, hCS, N_es, hES⟩ := edge_sieve_loc
  obtain ⟨CM, MM, hCM, hMert⟩ := mertens_second
  refine ⟨24 * CS + 1, by positivity, fun η hη hη4 => ?_⟩
  obtain ⟨N_mu, hMu⟩ := Munion_properties hr hθ_pos hθ_lt hθ_mono hB hζlo hζ1 hδ0 hδhi hη hη4
  obtain ⟨N_aux, hAux⟩ := eventually_atTop.mp (edge_count_aux r hr B η CM MM hB hη hCM)
  refine ⟨max (max N_es N_mu) N_aux, fun N hN hev => ?_⟩
  have hNes : N_es ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNmu : N_mu ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNaux : N_aux ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hMGood, ha'_le2δ, _⟩ := hMu N hNmu
  obtain ⟨hN100, hL3, hrho_fac, hMert_r, hηN_ge2, herr_le⟩ := hAux N hNaux
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast show 1 ≤ N by omega
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  set M := Munion θ B ζ δd r N
  set Eset := (Finset.range N).filter (fun p => p.Prime ∧ (p < KcSieveInterior.u0 η N ∨ KcSieveInterior.v0 η N < p) ∧
      ∃ a' ∈ M, a' ∣ N - p ∧ ((N - p) / a').Prime)
  -- Union bound over `a' ∈ M`
  have hEcov : Eset ⊆ M.biUnion (fun a' =>
      (Finset.range N).filter (fun p => p.Prime ∧ (p < KcSieveInterior.u0 η N ∨ KcSieveInterior.v0 η N < p) ∧
        a' ∣ N - p ∧ ((N - p) / a').Prime)) := fun p hp => by
    obtain ⟨hpR, hpr, hedge, a', ha'M, hdvd, hqp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨a', ha'M, Finset.mem_filter.mpr ⟨hpR, hpr, hedge, hdvd, hqp⟩⟩
  have hEcard_le : (Eset.card : ℝ) ≤ ∑ a' ∈ M,
      (((Finset.range N).filter (fun p => p.Prime ∧ (p < KcSieveInterior.u0 η N ∨ KcSieveInterior.v0 η N < p) ∧
        a' ∣ N - p ∧ ((N - p) / a').Prime)).card : ℝ) := by
    have h1 := (Finset.card_le_card hEcov).trans Finset.card_biUnion_le
    exact_mod_cast h1
  -- Per-`a'` bound via two intervals `Ico` for `edge_sieve_loc`
  have hper_a' : ∀ a' ∈ M,
      (((Finset.range N).filter (fun p => p.Prime ∧ (p < KcSieveInterior.u0 η N ∨ KcSieveInterior.v0 η N < p) ∧
        a' ∣ N - p ∧ ((N - p) / a').Prime)).card : ℝ) ≤
      6 * CS * η * (rho a' / (a' : ℝ)) * Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 + 2 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
    intro a' ha'
    have ha1 := hMGood.pos a' ha'
    have hacop := hMGood.cop a' ha'
    have ha'_le100 : (a' : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) :=
      (ha'_le2δ a' ha').trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
    have ha'_pos : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast ha1
    let Q1 := (N - KcSieveInterior.u0 η N) / a'
    let n1 := KcSieveInterior.u0 η N / a' + 2
    let Q2 := 0
    let n2 := (N - KcSieveInterior.v0 η N) / a' + 2
    have hsub1 : ((Finset.range N).filter (fun p => p.Prime ∧ p < KcSieveInterior.u0 η N ∧ a' ∣ N - p ∧ ((N - p) / a').Prime)).card ≤
        ((Finset.Ico Q1 (Q1 + n1)).filter (fun q => q.Prime ∧ (N - a' * q).Prime)).card := by
      refine Finset.card_le_card_of_injOn (fun p => (N - p) / a') ?_ ?_
      · intro p hp
        obtain ⟨hpR, hpr, hpu, hdvd, hqp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        have hpN := Finset.mem_range.mp hpR
        have hback : N - a' * ((N - p) / a') = p := by rw [Nat.mul_div_cancel' hdvd]; omega
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hqp, by dsimp only; rwa [hback]⟩)
        · exact Nat.div_le_div_right (by omega)
        · dsimp only [Q1, n1]
          have h1 := Nat.div_add_mod (N - KcSieveInterior.u0 η N) a'
          have h2 := Nat.div_add_mod (KcSieveInterior.u0 η N) a'
          have h3 := Nat.mod_lt (N - KcSieveInterior.u0 η N) ha1
          have h4 := Nat.mod_lt (KcSieveInterior.u0 η N) ha1
          have hlt : N - p < ((N - KcSieveInterior.u0 η N) / a' + (KcSieveInterior.u0 η N / a' + 2)) * a' := by
            have : N - p ≤ (N - KcSieveInterior.u0 η N) + KcSieveInterior.u0 η N := by omega
            nlinarith
          exact (Nat.div_lt_iff_lt_mul ha1).mpr hlt
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
        have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
        have hp₁N := Finset.mem_range.mp h1.1; have hp₂N := Finset.mem_range.mp h2.1
        dsimp only at heq
        have heq' : N - p₁ = N - p₂ := by rw [← Nat.mul_div_cancel' h1.2.2.2.1, ← Nat.mul_div_cancel' h2.2.2.2.1, heq]
        omega
    have hsub2 : ((Finset.range N).filter (fun p => p.Prime ∧ KcSieveInterior.v0 η N < p ∧ a' ∣ N - p ∧ ((N - p) / a').Prime)).card ≤
        ((Finset.Ico Q2 (Q2 + n2)).filter (fun q => q.Prime ∧ (N - a' * q).Prime)).card := by
      refine Finset.card_le_card_of_injOn (fun p => (N - p) / a') ?_ ?_
      · intro p hp
        obtain ⟨hpR, hpr, hpv, hdvd, hqp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        have hpN := Finset.mem_range.mp hpR
        have hback : N - a' * ((N - p) / a') = p := by rw [Nat.mul_div_cancel' hdvd]; omega
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, ?_⟩, hqp, by dsimp only; rwa [hback]⟩)
        dsimp only [Q2, n2]; rw [zero_add]
        have : (N - p) / a' ≤ (N - KcSieveInterior.v0 η N) / a' := Nat.div_le_div_right (by omega)
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
        have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
        have hp₁N := Finset.mem_range.mp h1.1; have hp₂N := Finset.mem_range.mp h2.1
        dsimp only at heq
        have heq' : N - p₁ = N - p₂ := by rw [← Nat.mul_div_cancel' h1.2.2.2.1, ← Nat.mul_div_cancel' h2.2.2.2.1, heq]
        omega
    have hsplit : ((Finset.range N).filter (fun p => p.Prime ∧ (p < KcSieveInterior.u0 η N ∨ KcSieveInterior.v0 η N < p) ∧
        a' ∣ N - p ∧ ((N - p) / a').Prime)).card ≤
        ((Finset.range N).filter (fun p => p.Prime ∧ p < KcSieveInterior.u0 η N ∧ a' ∣ N - p ∧ ((N - p) / a').Prime)).card +
        ((Finset.range N).filter (fun p => p.Prime ∧ KcSieveInterior.v0 η N < p ∧ a' ∣ N - p ∧ ((N - p) / a').Prime)).card := by
      refine (Finset.card_le_card fun p hp => ?_).trans (Finset.card_union_le _ _)
      obtain ⟨h1, h2, h3 | h3, h4, h5⟩ := Finset.mem_filter.mp hp
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h2, h3, h4, h5⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, h2, h3, h4, h5⟩)
    have hbd1 := hES N hNes hev a' Q1 n1 ha1 hacop (by dsimp only [n1]; exact le_add_of_le_right (by norm_num))
    have hbd2 := hES N hNes hev a' Q2 n2 ha1 hacop (by dsimp only [n2]; exact le_add_of_le_right (by norm_num))
    have hηa_ge2 : (2 : ℝ) ≤ η * (N : ℝ) / (a' : ℝ) :=
      hηN_ge2.trans (div_le_div_of_nonneg_left (by positivity) ha'_pos ha'_le100)
    have hn1_le : (n1 : ℝ) ≤ 3 * η * (N : ℝ) / (a' : ℝ) := by
      dsimp only [n1]; push_cast
      have hu_le : (KcSieveInterior.u0 η N : ℝ) ≤ η * (N : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hdiv : ((KcSieveInterior.u0 η N / a' : ℕ) : ℝ) ≤ (KcSieveInterior.u0 η N : ℝ) / (a' : ℝ) := Nat.cast_div_le
      have h1a : 1 / (a' : ℝ) ≤ 1 := (div_le_one ha'_pos).mpr (by exact_mod_cast ha1)
      have hdiv2 : (KcSieveInterior.u0 η N : ℝ) / (a' : ℝ) ≤ η * (N : ℝ) / (a' : ℝ) + 1 := by
        calc _ ≤ (η * (N : ℝ) + 1) / (a' : ℝ) := div_le_div_of_nonneg_right hu_le ha'_pos.le
          _ = η * (N : ℝ) / (a' : ℝ) + 1 / (a' : ℝ) := add_div _ _ _
          _ ≤ η * (N : ℝ) / (a' : ℝ) + 1 := by linarith
      linarith [show 3 * η * (N : ℝ) / (a' : ℝ) = 3 * (η * (N : ℝ) / (a' : ℝ)) by ring]
    have hn2_le : (n2 : ℝ) ≤ 3 * η * (N : ℝ) / (a' : ℝ) := by
      dsimp only [n2]; push_cast
      have hv_ge : (1 - η) * (N : ℝ) - 1 ≤ (KcSieveInterior.v0 η N : ℝ) := by
        unfold KcSieveInterior.v0; linarith [Nat.lt_floor_add_one ((1 - η) * (N : ℝ))]
      have hvleN : KcSieveInterior.v0 η N ≤ N := by
        have : (KcSieveInterior.v0 η N : ℝ) ≤ (N : ℝ) := (Nat.floor_le (mul_nonneg (by linarith) hN0.le)).trans (by nlinarith)
        exact_mod_cast this
      have hNv_le : ((N - KcSieveInterior.v0 η N : ℕ) : ℝ) ≤ η * (N : ℝ) + 1 := by
        rw [Nat.cast_sub hvleN]; linarith
      have hdiv : (((N - KcSieveInterior.v0 η N) / a' : ℕ) : ℝ) ≤ ((N - KcSieveInterior.v0 η N : ℕ) : ℝ) / (a' : ℝ) := Nat.cast_div_le
      have h1a : 1 / (a' : ℝ) ≤ 1 := (div_le_one ha'_pos).mpr (by exact_mod_cast ha1)
      have hdiv2 : ((N - KcSieveInterior.v0 η N : ℕ) : ℝ) / (a' : ℝ) ≤ η * (N : ℝ) / (a' : ℝ) + 1 := by
        calc _ ≤ (η * (N : ℝ) + 1) / (a' : ℝ) := div_le_div_of_nonneg_right hNv_le ha'_pos.le
          _ = η * (N : ℝ) / (a' : ℝ) + 1 / (a' : ℝ) := add_div _ _ _
          _ ≤ η * (N : ℝ) / (a' : ℝ) + 1 := by linarith
      linarith [show 3 * η * (N : ℝ) / (a' : ℝ) = 3 * (η * (N : ℝ) / (a' : ℝ)) by ring]
    have hcoeff_nn : 0 ≤ CS * rho a' * Sval N / (Real.log (N : ℝ)) ^ 2 := by
      have := zero_le_one.trans (rho_ge_one a'); have := Sval_pos N; positivity
    have hcast : (((Finset.range N).filter (fun p => p.Prime ∧ (p < KcSieveInterior.u0 η N ∨ KcSieveInterior.v0 η N < p) ∧
        a' ∣ N - p ∧ ((N - p) / a').Prime)).card : ℝ) ≤
        (((Finset.Ico Q1 (Q1 + n1)).filter (fun q => q.Prime ∧ (N - a' * q).Prime)).card : ℝ) +
        (((Finset.Ico Q2 (Q2 + n2)).filter (fun q => q.Prime ∧ (N - a' * q).Prime)).card : ℝ) := by
      exact_mod_cast hsplit.trans (Nat.add_le_add hsub1 hsub2)
    have hmul1 : CS * rho a' * Sval N * (n1 : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
        3 * CS * η * (rho a' / (a' : ℝ)) * Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      calc _ = (CS * rho a' * Sval N / (Real.log (N : ℝ)) ^ 2) * (n1 : ℝ) := by ring
        _ ≤ (CS * rho a' * Sval N / (Real.log (N : ℝ)) ^ 2) * (3 * η * (N : ℝ) / (a' : ℝ)) :=
            mul_le_mul_of_nonneg_left hn1_le hcoeff_nn
        _ = _ := by ring
    have hmul2 : CS * rho a' * Sval N * (n2 : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
        3 * CS * η * (rho a' / (a' : ℝ)) * Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      calc _ = (CS * rho a' * Sval N / (Real.log (N : ℝ)) ^ 2) * (n2 : ℝ) := by ring
        _ ≤ (CS * rho a' * Sval N / (Real.log (N : ℝ)) ^ 2) * (3 * η * (N : ℝ) / (a' : ℝ)) :=
            mul_le_mul_of_nonneg_left hn2_le hcoeff_nn
        _ = _ := by ring
    have hsum33 : 3 * CS * η * (rho a' / (a' : ℝ)) * Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
        3 * CS * η * (rho a' / (a' : ℝ)) * Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 =
        6 * CS * η * (rho a' / (a' : ℝ)) * Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    linarith
  -- Sum `rho a' / a'` over `a' ∈ M`
  have hrho_le2 : ∀ a' ∈ M, rho a' ≤ 2 := fun a' ha' => by
    unfold rho
    have hLB_gt2 : (2 : ℝ) < (Real.log (N : ℝ)) ^ B := by
      have : (2 : ℝ) ^ (12 : ℕ) ≤ (Real.log (N : ℝ)) ^ B := by
        calc (2 : ℝ) ^ (12 : ℕ) ≤ (Real.log (N : ℝ)) ^ (12 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) 12
          _ = (Real.log (N : ℝ)) ^ (12 : ℝ) := (Real.rpow_natCast _ 12).symm
          _ ≤ (Real.log (N : ℝ)) ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) hB
      linarith [show (2 : ℝ) ^ (12 : ℕ) = 4096 by norm_num]
    calc ∏ p ∈ a'.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        ≤ ∏ _p ∈ a'.primeFactors.filter (fun p => 2 < p), (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) := by
          refine Finset.prod_le_prod₀ (fun p hp => by
            have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
            exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
          have hlo := hMGood.pf_lo a' ha' p (Finset.mem_filter.mp hp).1
          have h1 : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
            have : (p : ℝ) - 2 ≠ 0 := by linarith
            field_simp; ring
          rw [h1]
          have h2 : 1 / ((p : ℝ) - 2) ≤ 2 / ((Real.log (N : ℝ)) ^ B - 2) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
          linarith
      _ = (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ (a'.primeFactors.filter (fun p => 2 < p)).card := by
          rw [Finset.prod_const]
      _ ≤ (1 + 2 / ((Real.log (N : ℝ)) ^ B - 2)) ^ r := by
          refine pow_le_pow_right₀ (by have : 0 ≤ 2 / ((Real.log (N : ℝ)) ^ B - 2) := div_nonneg (by norm_num) (by linarith); linarith) ?_
          exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (hMGood.card_pf a' ha')
      _ ≤ 2 := hrho_fac
  have hsum_rho : ∑ a' ∈ M, rho a' / (a' : ℝ) ≤ 4 * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) := by
    have hinv := sum_inv_sqf_card_le N r M fun a' ha' => ⟨hMGood.le_N a' ha', hMGood.sqf a' ha', hMGood.card_pf a' ha'⟩
    have hMsum : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2) := by
      have h1 := (abs_le.mp (hMert (N : ℝ) (by exact_mod_cast show 2 ≤ N by omega))).2
      rw [Nat.floor_natCast] at h1
      have hCM1 : CM / Real.log (N : ℝ) ≤ CM := (div_le_iff₀ hL0).mpr (by nlinarith)
      linarith [le_abs_self MM]
    calc ∑ a' ∈ M, rho a' / (a' : ℝ) ≤ ∑ a' ∈ M, 2 * (1 / (a' : ℝ)) :=
          Finset.sum_le_sum fun a' ha' => by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (hrho_le2 a' ha') (Nat.cast_nonneg _)
      _ = 2 * ∑ a' ∈ M, (1 : ℝ) / (a' : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ((∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ r / (Nat.factorial r : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ ≤ 2 * ((Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ r / (Nat.factorial r : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMsum r) (by positivity)) (by norm_num)
      _ ≤ 2 * (2 * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hMert_r (by positivity)) (by norm_num)
      _ = 4 * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) := by ring
  have hSge := Sval_ge_two_C2 N
  have hH_ge : η * (2 * C2) * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2) ≤
      η * Hval (r + 1) N := by
    unfold Hval; simp only [Nat.add_sub_cancel]
    have hll0 : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg (by linarith)
    calc _ = η * ((2 * C2) * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by ring
      _ ≤ η * (Sval N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (N : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSge hN0.le) (pow_nonneg hll0 r)) (by positivity)) hη.le
  calc (Eset.card : ℝ)
      ≤ ∑ a' ∈ M, (6 * CS * η * (rho a' / (a' : ℝ)) * Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
          2 * (N : ℝ) ^ ((1 : ℝ) / 3)) := hEcard_le.trans (Finset.sum_le_sum hper_a')
    _ = (6 * CS * η * Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (∑ a' ∈ M, rho a' / (a' : ℝ)) +
          (M.card : ℝ) * (2 * (N : ℝ) ^ ((1 : ℝ) / 3)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun a' _ => by ring
    _ ≤ (6 * CS * η * Sval N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
          (4 * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) +
          2 * (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hsum_rho (by have := Sval_pos N; positivity)) ?_
        calc (M.card : ℝ) * (2 * (N : ℝ) ^ ((1 : ℝ) / 3))
            ≤ (N : ℝ) ^ ((1 : ℝ) / 100) * (2 * (N : ℝ) ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_right hMGood.card_le (by positivity)
          _ = 2 * (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 3) := by ring
    _ ≤ 24 * CS * η * Hval (r + 1) N + η * Hval (r + 1) N := by
        refine add_le_add (le_of_eq ?_) (herr_le.trans hH_ge)
        unfold Hval; simp only [Nat.add_sub_cancel]; ring
    _ = (24 * CS + 1) * η * Hval (r + 1) N := by ring


end

end KcOmegaBH

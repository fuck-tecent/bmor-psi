import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeISmallD
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalf
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfMain
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfAssemble
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIBeyondHalfFinal

open scoped BigOperators Classical
open Finset Filter Topology MeasureTheory ArithmeticFunction

namespace FouvryIwaniec1997

noncomputable section

/-! ### Part 1: Uniform Dyadic `L¹` Large Sieve Bound and Truncated Fourier Sum Bound -/

/-- Helper: `(Real.log x)^k ≤ K * x^ε` for all `x ≥ 4`. -/
lemma log_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x : ℝ, 4 ≤ x → (Real.log x) ^ k ≤ K * x ^ ε := by
  have hlim : Tendsto (fun x : ℝ => (Real.log x) ^ k / x ^ ε) atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => ((1 / ε) * u) ^ k * Real.exp (-u)) atTop (nhds 0) := by
      have : (fun u : ℝ => ((1 / ε) * u) ^ k * Real.exp (-u)) =
          fun u => (1 / ε) ^ k * (u ^ k * Real.exp (-u)) := by
        ext u; rw [mul_pow]; ring
      rw [this]
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul ((1 / ε) ^ k)
    have h2 := h1.comp ((tendsto_const_mul_atTop_of_pos hε).2 Real.tendsto_log_atTop)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    simp only [Function.comp_apply]
    have hx0 : 0 < x := by linarith
    rw [show (1 / ε) * (ε * Real.log x) = Real.log x by field_simp [hε.ne'],
      show -(ε * Real.log x) = Real.log x * (-ε) by ring,
      ← Real.rpow_def_of_pos hx0, Real.rpow_neg hx0.le, ← div_eq_mul_inv]
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  let M0 : ℝ := max x0 4
  refine ⟨max 1 ((Real.log M0) ^ k), le_max_left _ _, fun x hx => ?_⟩
  by_cases hle : x ≤ M0
  · have h1 : (Real.log x) ^ k ≤ (Real.log M0) ^ k :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) hle) k
    have hx1 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow (by linarith) hε.le
    have hK : (Real.log M0) ^ k ≤ max 1 ((Real.log M0) ^ k) := le_max_right _ _
    nlinarith [le_max_left (1 : ℝ) ((Real.log M0) ^ k)]
  · push Not at hle
    have hlt : (Real.log x) ^ k / x ^ ε < 1 := hx0 x (le_trans (le_max_left _ _) hle.le)
    have hdiv := (div_lt_iff₀ (Real.rpow_pos_of_pos (show 0 < x by linarith) ε)).1 hlt
    nlinarith [le_max_left (1 : ℝ) ((Real.log M0) ^ k), Real.rpow_pos_of_pos (show 0 < x by linarith) ε]

/-- Dyadic `L¹` Large Sieve bound over `(d, r)` with `d ∈ (D0, 2 D0]` good and `r^2 + 1 ≡ 0 (mod d)`. -/
lemma dyadic_exp_sum_l1_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (X D0 L1 : ℕ) (h : ℤ), 16 ≤ X →
      (X : ℝ) ^ (1 / 4 : ℝ) ≤ (D0 : ℝ) → D0 ≤ X →
      L1 ≤ Nat.sqrt X → 1 ≤ h.natAbs → h.natAbs ≤ X →
      let I := ((Finset.Ioc D0 (2 * D0)).filter IsGoodModulus).sigma
        (fun d => (Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0))
      let θ : (Σ _d : ℕ, ℕ) → ℝ := fun p =>
        ((h : ℝ) * ((p.2 * ((p.1 + 1) / 2) : ℕ) : ℝ)) / (p.1 : ℝ)
      let c : ℕ → ℂ := fun l => if l % 2 = 1 then ((vonMangoldt l : ℝ) : ℂ) else 0
      ∑ p ∈ I, ‖∑ l ∈ Finset.Icc 1 L1, c l * e1 ((l : ℝ) * θ p)‖ ≤
        C * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ) := by
  obtain ⟨Cw, hCw, hwin⟩ := root_fraction_window_mult
  obtain ⟨Cd, hCd, hdiv⟩ := card_divisors_le_rpow (ε := 1 / 200) (by norm_num)
  let C1 : ℝ := max 1 Cw
  have hC1 : 1 ≤ C1 := le_max_left _ _
  refine ⟨Real.sqrt (80 * Cd * C1) + 1, by positivity, fun X D0 L1 h hX hD0_lo hD0X hL1 hh1 hhX => ?_⟩
  dsimp only
  set I := ((Finset.Ioc D0 (2 * D0)).filter IsGoodModulus).sigma
    (fun d => (Finset.range d).filter (fun r => (r ^ 2 + 1) % d = 0))
  set θ : (Σ _d : ℕ, ℕ) → ℝ := fun p =>
    ((h : ℝ) * ((p.2 * ((p.1 + 1) / 2) : ℕ) : ℝ)) / (p.1 : ℝ)
  set c : ℕ → ℂ := fun l => if l % 2 = 1 then ((vonMangoldt l : ℝ) : ℂ) else 0
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hD0_ge1 : 1 ≤ D0 := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
    have : (1 : ℝ) ≤ (D0 : ℝ) := h1.trans hD0_lo
    exact_mod_cast this
  have hD0pos : (0 : ℝ) < (D0 : ℝ) := by exact_mod_cast (by omega : 0 < D0)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  -- Apply root_fraction_window_mult to (-h) so θ_{-h} p = θ p!
  have hneg_abs : (-h).natAbs = h.natAbs := Int.natAbs_neg h
  have hwin_h := hwin X D0 (-h) hX hD0_ge1 hD0X (hneg_abs.symm ▸ hh1) (hneg_abs.symm ▸ hhX)
  dsimp only at hwin_h
  have hwin_θ : ∀ t : ℝ,
      ((I.filter (fun p => ∃ m : ℤ, |t - (θ p + (m : ℝ))| ≤ (1 / (2 * Real.sqrt (X : ℝ))) / 2)).card : ℝ) ≤
        Cw * ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) + 1) * (X : ℝ) ^ (1 / 100 : ℝ) := by
    intro t
    have hcard_eq : (I.filter (fun p => ∃ m : ℤ, |t - (θ p + (m : ℝ))| ≤ (1 / (2 * Real.sqrt (X : ℝ))) / 2)).card =
        (I.filter (fun p => ∃ m : ℤ, |t - (-(((-h : ℤ) : ℝ) * ((p.2 * ((p.1 + 1) / 2) : ℕ) : ℝ)) / (p.1 : ℝ) + (m : ℝ))| ≤
          (1 / (2 * Real.sqrt (X : ℝ))) / 2)).card := by
      congr 1; ext p; simp only [Finset.mem_filter]
      have hp : -(((-h : ℤ) : ℝ) * ((p.2 * ((p.1 + 1) / 2) : ℕ) : ℝ)) / (p.1 : ℝ) = θ p := by
        dsimp only [θ]; push_cast; ring
      rw [hp]
    rw [hcard_eq]; exact hwin_h t
  set δ : ℝ := 1 / (2 * Real.sqrt (X : ℝ))
  have hδpos : 0 < δ := by positivity
  have hδhalf : δ ≤ 1 / 2 := by
    have h4 : (4 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hXpos.le]; norm_num; exact_mod_cast hX
    dsimp only [δ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hratio_ge1 : (1 : ℝ) ≤ (D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) :=
    (one_le_div (by positivity)).2 hD0_lo
  let B_mult : ℝ := 2 * C1 * ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ)) * (X : ℝ) ^ (1 / 100 : ℝ)
  have hB_ge1 : 1 ≤ B_mult := by
    have hX100 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
    dsimp only [B_mult]
    have h1 : 1 ≤ C1 * ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ)) := one_le_mul_of_one_le_of_one_le hC1 hratio_ge1
    have h2 : 1 ≤ C1 * ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ)) * (X : ℝ) ^ (1 / 100 : ℝ) :=
      one_le_mul_of_one_le_of_one_le h1 hX100
    linarith
  let M : ℕ := ⌈B_mult⌉₊
  have hM_le : (M : ℝ) ≤ 2 * B_mult := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ B_mult)
    dsimp only [M]; linarith
  have hmult : ∀ t : ℝ, (I.filter (fun p => ∃ m : ℤ, |t - (θ p + (m : ℝ))| ≤ δ / 2)).card ≤ M := by
    intro t
    have h1 := hwin_θ t
    have h2 : Cw * ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) + 1) * (X : ℝ) ^ (1 / 100 : ℝ) ≤ B_mult := by
      dsimp only [B_mult]
      have hCw1 : Cw ≤ C1 := le_max_right _ _
      have hsum : (D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) + 1 ≤ 2 * ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ)) := by linarith
      calc Cw * ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ) + 1) * (X : ℝ) ^ (1 / 100 : ℝ)
          ≤ C1 * (2 * ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ))) * (X : ℝ) ^ (1 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hCw1 hsum (by positivity) (by positivity)) (by positivity)
        _ = 2 * C1 * ((D0 : ℝ) / (X : ℝ) ^ (1 / 4 : ℝ)) * (X : ℝ) ^ (1 / 100 : ℝ) := by ring
    exact_mod_cast (h1.trans h2).trans (Nat.le_ceil B_mult)
  have hls := large_sieve_window_mult I θ δ hδpos hδhalf M hmult L1 c
  -- Bound (1 / δ + 2 π L1) ≤ 10 √X
  have hL1_le : (L1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have h1 : (L1 : ℝ) ≤ (Nat.sqrt X : ℝ) := by exact_mod_cast hL1
    have h2 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by positivity) hXpos.le, sq]; exact_mod_cast Nat.sqrt_le X
    exact h1.trans h2
  have hfac1 : 1 / δ + 2 * Real.pi * (L1 : ℝ) ≤ 10 * Real.sqrt (X : ℝ) := by
    have hinv : 1 / δ = 2 * Real.sqrt (X : ℝ) := by dsimp only [δ]; field_simp
    rw [hinv]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  -- Bound ∑_{k ∈ Icc 1 L1} ‖c k‖^2 ≤ √X * (log X)^2
  have hsum_c : ∑ k ∈ Finset.Icc 1 L1, ‖c k‖ ^ 2 ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    calc ∑ k ∈ Finset.Icc 1 L1, ‖c k‖ ^ 2
        ≤ ∑ _k ∈ Finset.Icc 1 L1, (Real.log (X : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          rcases Finset.mem_Icc.1 hk with ⟨hk1, hkL⟩
          dsimp only [c]
          split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
            have hle_logk : vonMangoldt k ≤ Real.log (k : ℝ) := vonMangoldt_le_log
            have hk_leX : (k : ℝ) ≤ (X : ℝ) := by
              have : k ≤ Nat.sqrt X := hkL.trans hL1
              have : k ≤ X := this.trans (Nat.sqrt_le_self X)
              exact_mod_cast this
            have hlog_le : Real.log (k : ℝ) ≤ Real.log (X : ℝ) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) hk_leX
            exact pow_le_pow_left₀ vonMangoldt_nonneg (hle_logk.trans hlog_le) 2
          · rw [norm_zero, zero_pow (by norm_num)]; positivity
      _ = (L1 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hL1_le (by positivity)
  have hl2_bd : ∑ p ∈ I, ‖∑ l ∈ Finset.Icc 1 L1, c l * e1 ((l : ℝ) * θ p)‖ ^ 2 ≤
      40 * C1 * (D0 : ℝ) * (X : ℝ) ^ (76 / 100 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hsqrt_sq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
    have hexp : ((X : ℝ) ^ (1 / 4 : ℝ))⁻¹ * (X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) = (X : ℝ) ^ (76 / 100 : ℝ) := by
      rw [← Real.rpow_neg hXpos.le, ← Real.rpow_add hXpos, ← Real.rpow_add_one hXpos.ne']
      norm_num
    calc ∑ p ∈ I, ‖∑ l ∈ Finset.Icc 1 L1, c l * e1 ((l : ℝ) * θ p)‖ ^ 2
        ≤ (M : ℝ) * (1 / δ + 2 * Real.pi * (L1 : ℝ)) * ∑ k ∈ Finset.Icc 1 L1, ‖c k‖ ^ 2 := hls
      _ ≤ (2 * B_mult) * (10 * Real.sqrt (X : ℝ)) * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul (mul_le_mul hM_le hfac1 (by positivity) (by positivity)) hsum_c (by positivity) (by positivity)
      _ = 40 * C1 * (D0 : ℝ) * (((X : ℝ) ^ (1 / 4 : ℝ))⁻¹ * (X : ℝ) ^ (1 / 100 : ℝ) *
            (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ))) * (Real.log (X : ℝ)) ^ 2 := by
          dsimp only [B_mult]; rw [div_eq_mul_inv]; ring
      _ = 40 * C1 * (D0 : ℝ) * (X : ℝ) ^ (76 / 100 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          rw [hsqrt_sq, hexp]
  -- Bound I.card ≤ 2 * Cd * D0 * X^{1/200}
  have hI_card : (I.card : ℝ) ≤ 2 * Cd * (D0 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ) := by
    have h2pow : (2 : ℝ) ^ (1 / 200 : ℝ) ≤ 2 := by
      have h1 : (2 : ℝ) ^ (1 / 200 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa using h1
    have hcard_eq : (I.card : ℝ) = ∑ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus, (rhoSqNegOne d : ℝ) := by
      dsimp only [I]; rw [Finset.card_sigma, Nat.cast_sum]; rfl
    rw [hcard_eq]
    calc ∑ d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus, (rhoSqNegOne d : ℝ)
        ≤ ∑ _d ∈ (Finset.Ioc D0 (2 * D0)).filter IsGoodModulus, (2 * Cd * (X : ℝ) ^ (1 / 200 : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rcases Finset.mem_filter.1 hd with ⟨hdIoc, hdg⟩
          rcases Finset.mem_Ioc.1 hdIoc with ⟨hd_gt, hd_le⟩
          have h1 : (rhoSqNegOne d : ℝ) ≤ ((Nat.divisors d).card : ℝ) := by
            exact_mod_cast rhoSqNegOne_le_card_divisors hdg
          have h2 : ((Nat.divisors d).card : ℝ) ≤ Cd * (d : ℝ) ^ (1 / 200 : ℝ) := hdiv d (by omega)
          have hd2X : (d : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (hd_le.trans (by omega : 2 * D0 ≤ 2 * X))
          have h3 : (d : ℝ) ^ (1 / 200 : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 200 : ℝ) := by
            calc (d : ℝ) ^ (1 / 200 : ℝ) ≤ (2 * (X : ℝ)) ^ (1 / 200 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) hd2X (by norm_num)
              _ = (2 : ℝ) ^ (1 / 200 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ) := Real.mul_rpow (by norm_num) hXpos.le
              _ ≤ 2 * (X : ℝ) ^ (1 / 200 : ℝ) := mul_le_mul_of_nonneg_right h2pow (by positivity)
          exact h1.trans (h2.trans (by nlinarith [hCd]))
      _ ≤ ∑ _d ∈ Finset.Ioc D0 (2 * D0), (2 * Cd * (X : ℝ) ^ (1 / 200 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = 2 * Cd * (D0 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
          have : ((2 * D0 - D0 : ℕ) : ℝ) = (D0 : ℝ) := by exact_mod_cast (show 2 * D0 - D0 = D0 by omega)
          rw [this]; ring
  -- Cauchy-Schwarz over p ∈ I!
  have hcs : (∑ p ∈ I, ‖∑ l ∈ Finset.Icc 1 L1, c l * e1 ((l : ℝ) * θ p)‖) ^ 2 ≤
      (I.card : ℝ) * ∑ p ∈ I, ‖∑ l ∈ Finset.Icc 1 L1, c l * e1 ((l : ℝ) * θ p)‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsq_bd : (∑ p ∈ I, ‖∑ l ∈ Finset.Icc 1 L1, c l * e1 ((l : ℝ) * θ p)‖) ^ 2 ≤
      (Real.sqrt (80 * Cd * C1) * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) ^ 2 := by
    have hexp2 : (X : ℝ) ^ (1 / 200 : ℝ) * (X : ℝ) ^ (76 / 100 : ℝ) =
        ((X : ℝ) ^ (3825 / 10000 : ℝ)) ^ 2 := by
      rw [← Real.rpow_add hXpos, sq, ← Real.rpow_add hXpos]; norm_num
    have hsqC : (Real.sqrt (80 * Cd * C1)) ^ 2 = 80 * Cd * C1 := Real.sq_sqrt (by positivity)
    calc (∑ p ∈ I, ‖∑ l ∈ Finset.Icc 1 L1, c l * e1 ((l : ℝ) * θ p)‖) ^ 2
        ≤ (2 * Cd * (D0 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ)) *
          (40 * C1 * (D0 : ℝ) * (X : ℝ) ^ (76 / 100 : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
          hcs.trans (mul_le_mul hI_card hl2_bd (by positivity) (by positivity))
      _ = (80 * Cd * C1) * (D0 : ℝ) ^ 2 * ((X : ℝ) ^ (1 / 200 : ℝ) * (X : ℝ) ^ (76 / 100 : ℝ)) *
          (Real.log (X : ℝ)) ^ 2 := by ring
      _ = (Real.sqrt (80 * Cd * C1) * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ)) ^ 2 := by
          rw [hexp2, mul_pow, mul_pow, mul_pow, hsqC]
  have hfin := (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).1 hsq_bd
  have hmono : Real.sqrt (80 * Cd * C1) * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ) ≤
      (Real.sqrt (80 * Cd * C1) + 1) * (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ) := by
    have : 0 ≤ (D0 : ℝ) * (X : ℝ) ^ (3825 / 10000 : ℝ) * Real.log (X : ℝ) := by positivity
    nlinarith
  exact hfin.trans hmono

end

end FouvryIwaniec1997

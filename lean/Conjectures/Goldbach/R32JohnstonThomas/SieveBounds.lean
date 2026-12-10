import Conjectures.Goldbach.R32JohnstonThomas.BrunSieve
import Conjectures.Goldbach.R32JohnstonThomas.LocalAndMertens

open Finset BigOperators

namespace R32JT

/-!
Richert-weighted Brun sieve reduction for `n = p^k + m` with `Omega(m) <= 6 * k`.
Combines the geometric-block Brun sieve (`BrunSieve`) with local root counts,
Hensel lifting, small-prime CRT, and GRH Mertens bounds (`LocalAndMertens`).
-/

/-! ### Part 1: Sieve parameters and elementary analytic helpers -/

noncomputable def gammaLo (d : ℝ) : ℝ := Real.exp (-(4199 / 10000 : ℝ) / d)
noncomputable def gammaHi (d : ℝ) : ℝ := Real.exp (-(4499 / 10000 : ℝ) / d)
noncomputable def sLo (d : ℝ) : ℝ := 3 + 2 * gammaLo d / (1 - gammaLo d)
noncomputable def sHi (d : ℝ) : ℝ := 2 + 2 * gammaHi d / (1 - gammaHi d)

lemma gammaLo_pos (d : ℝ) : 0 < gammaLo d := Real.exp_pos _
lemma gammaHi_pos (d : ℝ) : 0 < gammaHi d := Real.exp_pos _

lemma gammaLo_lt_one {d : ℝ} (hd : 0 < d) : gammaLo d < 1 := by
  unfold gammaLo
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by norm_num) hd

lemma gammaHi_lt_one {d : ℝ} (hd : 0 < d) : gammaHi d < 1 := by
  unfold gammaHi
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by norm_num) hd

lemma sLo_pos {d : ℝ} (hd : 0 < d) : 0 < sLo d := by
  unfold sLo
  have h1 : 0 < gammaLo d := gammaLo_pos d
  have h2 : 0 < 1 - gammaLo d := sub_pos.mpr (gammaLo_lt_one hd)
  positivity

lemma sHi_pos {d : ℝ} (hd : 0 < d) : 0 < sHi d := by
  unfold sHi
  have h1 : 0 < gammaHi d := gammaHi_pos d
  have h2 : 0 < 1 - gammaHi d := sub_pos.mpr (gammaHi_lt_one hd)
  positivity

/-- Elementary inequality: for `0 <= x <= 1/2`, `(1 - x)⁻¹ <= exp (x + 2 * x^2)`. -/
lemma inv_one_sub_le_exp_quad {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (x + 2 * x ^ 2) := by
  have h1mx : 0 < 1 - x := by linarith
  rw [inv_le_iff_one_le_mul₀ h1mx]
  have hlin : 1 + (x + 2 * x ^ 2) ≤ Real.exp (x + 2 * x ^ 2) := by
    linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]
  have hprod : 1 ≤ (1 + (x + 2 * x ^ 2)) * (1 - x) := by
    have : (1 + (x + 2 * x ^ 2)) * (1 - x) - 1 = x ^ 2 * (1 - 2 * x) := by ring
    nlinarith [sq_nonneg x]
  exact hprod.trans (mul_le_mul_of_nonneg_right hlin h1mx.le)

/-- Elementary inequality: `Real.log t <= (1 / c) * t ^ c` for `t >= 1` and `c > 0`. -/
lemma log_le_inv_mul_rpow {t c : ℝ} (ht : 1 ≤ t) (hc : 0 < c) :
    Real.log t ≤ (1 / c) * t ^ c := by
  have ht0 : 0 < t := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 c)
  rw [Real.log_rpow ht0] at h1
  have h2 : c * Real.log t ≤ t ^ c := by linarith
  calc
    Real.log t = (1 / c) * (c * Real.log t) := by field_simp [hc.ne']
    _ ≤ (1 / c) * t ^ c := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- For any `c > 0`, `A >= 0`, `m : ℕ`, there exists `X0` such that
for all `X >= X0`, `A * (Real.log X)^m <= X^c`. -/
lemma exists_log_pow_le_rpow (c A : ℝ) (hc : 0 < c) (hA : 0 ≤ A) (m : ℕ) :
    ∃ X0 : ℕ, 3 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X → A * (Real.log (X : ℝ)) ^ m ≤ (X : ℝ) ^ c := by
  cases m with
  | zero =>
    obtain ⟨N, hN⟩ := exists_nat_gt ((max A 1) ^ (1 / c))
    refine ⟨max N 3, le_max_right _ _, fun X hX => ?_⟩
    simp only [pow_zero, mul_one]
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hXN : (max A 1) ^ (1 / c) ≤ (X : ℝ) := le_trans hN.le (by exact_mod_cast (le_trans (le_max_left N 3) hX))
    have hpow := Real.rpow_le_rpow (by positivity) hXN hc.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc.ne', Real.rpow_one] at hpow
    exact (le_max_left A 1).trans hpow
  | succ m' =>
    set m := m' + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    set c1 : ℝ := c / (2 * (m : ℝ))
    have hc1 : 0 < c1 := by positivity
    set B : ℝ := max (A * (1 / c1) ^ m) 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨N, hN⟩ := exists_nat_gt (B ^ (2 / c))
    refine ⟨max N 3, le_max_right _ _, fun X hX => ?_⟩
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hX0 : (0 : ℝ) < (X : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
    have hlog := log_le_inv_mul_rpow hX1 hc1
    have hpow_log : (Real.log (X : ℝ)) ^ m ≤ ((1 / c1) * (X : ℝ) ^ c1) ^ m :=
      pow_le_pow_left₀ hlog_nn hlog m
    have hrhs : ((1 / c1) * (X : ℝ) ^ c1) ^ m = (1 / c1) ^ m * (X : ℝ) ^ (c / 2) := by
      rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ c1) m, ← Real.rpow_mul hX0.le]
      congr 2; dsimp only [c1]; field_simp [hm_pos.ne']
    have hXN : B ^ (2 / c) ≤ (X : ℝ) := le_trans hN.le (by exact_mod_cast (le_trans (le_max_left N 3) hX))
    have hBX : B ≤ (X : ℝ) ^ (c / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hXN (by positivity : 0 ≤ c / 2)
      rw [← Real.rpow_mul hB_pos.le] at h1
      have hmul : 2 / c * (c / 2) = 1 := by field_simp [hc.ne']
      rw [hmul, Real.rpow_one] at h1
      exact h1
    calc
      A * (Real.log (X : ℝ)) ^ m
          ≤ A * ((1 / c1) ^ m * (X : ℝ) ^ (c / 2)) := by
            rw [← hrhs]; exact mul_le_mul_of_nonneg_left hpow_log hA
      _ = (A * (1 / c1) ^ m) * (X : ℝ) ^ (c / 2) := by ring
      _ ≤ B * (X : ℝ) ^ (c / 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hX0.le _)
      _ ≤ (X : ℝ) ^ (c / 2) * (X : ℝ) ^ (c / 2) :=
            mul_le_mul_of_nonneg_right hBX (Real.rpow_nonneg hX0.le _)
      _ = (X : ℝ) ^ c := by rw [← Real.rpow_add hX0]; congr 1; ring

/-- Half-power lower bound `1/2 < Real.log 2`. -/
lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2)]

/-- `Nat.log 2 X <= 2 * Real.log X` for `X >= 2`. -/
lemma natLog_two_le_two_log {X : ℕ} (hX : 2 ≤ X) :
    ((Nat.log 2 X : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by
  have hpow : (2 : ℕ) ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by exact_mod_cast hpow
  have hlog : Real.log ((2 : ℝ) ^ (Nat.log 2 X)) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have h2 := half_lt_log_two
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]

/-! ### Part 2: Geometric-block partition and sieve-product bounds -/

/-- Geometric-block partition of `(Ioc q0 w).filter Nat.Prime` for ratio `γ ∈ (0, 1)`. -/
lemma exists_geom_blocks (q0 w : ℕ) (γ : ℝ) (hq0 : 3 ≤ q0) (hqw : q0 ≤ w)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ (R : ℕ) (I : ℕ → Finset ℕ),
      (∀ i j, i ≠ j → Disjoint (I i) (I j)) ∧
      totalSet I R = (Finset.Ioc q0 w).filter Nat.Prime ∧
      (∀ r < R, ∀ p ∈ I r, (1 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ (w : ℝ) ^ (γ ^ r)) ∧
      (∀ r < R, prefixSet I r ⊆
        (Finset.Ioc (max q0 ⌊(w : ℝ) ^ (γ ^ (r + 1))⌋₊) w).filter Nat.Prime) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
  have hlogw_pos : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < w by omega))
  have hlogq0_pos : 0 < Real.log (q0 : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q0 by omega))
  -- Find R such that w^(γ^R) <= q0
  obtain ⟨R, hR⟩ : ∃ R : ℕ, (w : ℝ) ^ (γ ^ R) ≤ (q0 : ℝ) := by
    obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one (div_pos hlogq0_pos hlogw_pos) hγ1
    refine ⟨R, ?_⟩
    rw [Real.rpow_def_of_pos hw_pos]
    have hmul : Real.log (w : ℝ) * γ ^ R ≤ Real.log (q0 : ℝ) := by
      have := (lt_div_iff₀ hlogw_pos).mp hR
      linarith
    exact (Real.exp_le_exp.mpr hmul).trans (le_of_eq (Real.exp_log (by exact_mod_cast (show 0 < q0 by omega))))
  let I (r : ℕ) : Finset ℕ :=
    (Finset.Ioc q0 w).filter (fun p => p.Prime ∧ (w : ℝ) ^ (γ ^ (r + 1)) < (p : ℝ) ∧ (p : ℝ) ≤ (w : ℝ) ^ (γ ^ r))
  have hcut_anti : ∀ a b : ℕ, a ≤ b → (w : ℝ) ^ (γ ^ b) ≤ (w : ℝ) ^ (γ ^ a) := by
    intro a b hab
    exact Real.rpow_le_rpow_of_exponent_le hw1 (pow_le_pow_of_le_one hγ0.le hγ1.le hab)
  refine ⟨R, I, ?_, ?_, ?_, ?_⟩
  · -- Disjointness
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi := (mem_filter.mp hpi).2
    have hj := (mem_filter.mp hpj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (w : ℝ) ^ (γ ^ j) ≤ (w : ℝ) ^ (γ ^ (i + 1)) := hcut_anti (i + 1) j (by omega)
      linarith
    · have hle : (w : ℝ) ^ (γ ^ i) ≤ (w : ℝ) ^ (γ ^ (j + 1)) := hcut_anti (j + 1) i (by omega)
      linarith
  · -- totalSet I R = (Ioc q0 w).filter Prime
    ext p
    simp only [totalSet, mem_biUnion, mem_range, mem_filter, I]
    constructor
    · rintro ⟨r, _, hIoc, hpr, _, _⟩
      exact ⟨hIoc, hpr⟩
    · rintro ⟨hIoc, hpr⟩
      have hp_gt : (q0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_Ioc.mp hIoc).1
      have hp_le : (p : ℝ) ≤ (w : ℝ) := by exact_mod_cast (mem_Ioc.mp hIoc).2
      have hcut0 : (p : ℝ) ≤ (w : ℝ) ^ (γ ^ 0) := by simpa using hp_le
      have hcutR : (w : ℝ) ^ (γ ^ R) < (p : ℝ) := lt_of_le_of_lt hR hp_gt
      -- Pick largest r < R such that p <= w^(γ^r) (or smallest r with w^(γ^(r+1)) < p)
      let S := (Finset.range R).filter (fun r => (w : ℝ) ^ (γ ^ (r + 1)) < (p : ℝ))
      have hSne : S.Nonempty := by
        cases R with
        | zero =>
          simp only [pow_zero, Real.rpow_one] at hcutR
          linarith
        | succ R' =>
          exact ⟨R', mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self R'), hcutR⟩⟩
      let r0 := S.min' hSne
      have hr0_mem : r0 ∈ S := Finset.min'_mem S hSne
      have hr0_lt : r0 < R := mem_range.mp (mem_filter.mp hr0_mem).1
      have hr0_gt : (w : ℝ) ^ (γ ^ (r0 + 1)) < (p : ℝ) := (mem_filter.mp hr0_mem).2
      have hr0_le : (p : ℝ) ≤ (w : ℝ) ^ (γ ^ r0) := by
        cases h0 : r0 with
        | zero => exact hcut0
        | succ r' =>
          by_contra hlt'
          push Not at hlt'
          have hr'_mem : r' ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), hlt'⟩
          have hmin := Finset.min'_le S r' hr'_mem
          omega
      exact ⟨r0, hr0_lt, hIoc, hpr, hr0_gt, hr0_le⟩
  · -- Block upper bound
    intro r _ p hp
    have hIoc := (mem_filter.mp hp).1
    have hhi := (mem_filter.mp hp).2.2.2
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by have := (mem_Ioc.mp hIoc).1; omega)
    exact ⟨hp1, hhi⟩
  · -- Prefix subset
    intro r _ p hp
    simp only [prefixSet, mem_biUnion, mem_range, mem_filter, I] at hp
    rcases hp with ⟨j, hj, hIoc, hpr, hgt, _⟩
    have hle_cut : (w : ℝ) ^ (γ ^ (r + 1)) ≤ (w : ℝ) ^ (γ ^ (j + 1)) := hcut_anti (j + 1) (r + 1) (by omega)
    have hp_gt_cut : (w : ℝ) ^ (γ ^ (r + 1)) < (p : ℝ) := lt_of_le_of_lt hle_cut hgt
    have hp_gt_fl : ⌊(w : ℝ) ^ (γ ^ (r + 1))⌋₊ < p := by
      have hfl : (⌊(w : ℝ) ^ (γ ^ (r + 1))⌋₊ : ℝ) ≤ (w : ℝ) ^ (γ ^ (r + 1)) :=
        Nat.floor_le (Real.rpow_nonneg hw_pos.le _)
      exact_mod_cast lt_of_le_of_lt hfl hp_gt_cut
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨max_lt (mem_Ioc.mp hIoc).1 hp_gt_fl, (mem_Ioc.mp hIoc).2⟩, hpr⟩

/-- Prefix Mertens bound for geometric blocks: with `γ = exp (-H' / d)` and `q0` large enough,
`∑ p ∈ prefixSet I r, rho k n p / (p - 1) <= (r + 1) * H`. -/
lemma prefix_sum_g_le {k n q0 w R : ℕ} {d H' H K : ℝ} {I : ℕ → Finset ℕ}
    (hq0 : 4 ≤ q0) (hqw : q0 ≤ w) (hd : 0 < d) (hH' : 0 < H')
    (hK : 0 < K)
    (hsmall : 4 * d / (q0 : ℝ) + K * (q0 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ H - H')
    (hmert : ∀ a b : ℕ, 3 ≤ a → a ≤ b →
      (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (rho k n p : ℝ) / ((p : ℝ) - 1)) ≤
        d * Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) + K * (a : ℝ) ^ (-(1 / 4 : ℝ)))
    (hpref : ∀ r < R, prefixSet I r ⊆
      (Finset.Ioc (max q0 ⌊(w : ℝ) ^ ((Real.exp (-H' / d)) ^ (r + 1))⌋₊) w).filter Nat.Prime) :
    ∀ r < R, (∑ p ∈ prefixSet I r, (rho k n p : ℝ) / ((p : ℝ) - 1)) ≤ ((r + 1 : ℕ) : ℝ) * H := by
  intro r hr
  set γ := Real.exp (-H' / d)
  set u := (w : ℝ) ^ (γ ^ (r + 1))
  set a := max q0 ⌊u⌋₊
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hq0_pos : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast (show 0 < q0 by omega)
  have hlogw_pos : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < w by omega))
  have ha_ge_q0 : q0 ≤ a := le_max_left _ _
  have ha_ge3 : 3 ≤ a := by omega
  have hγ_pos : 0 < γ := Real.exp_pos _
  have hγ_lt1 : γ < 1 := by
    dsimp only [γ]; rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by linarith) hd
  have hu_le_w : u ≤ (w : ℝ) := by
    have hpow : γ ^ (r + 1) ≤ 1 := pow_le_one₀ hγ_pos.le hγ_lt1.le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ w by omega)) hpow
  have ha_le_w : a ≤ w := max_le hqw (Nat.floor_le_of_le hu_le_w)
  have hsub := hpref r hr
  have hstep1 : (∑ p ∈ prefixSet I r, (rho k n p : ℝ) / ((p : ℝ) - 1)) ≤
      ∑ p ∈ (Finset.Ioc a w).filter Nat.Prime, (rho k n p : ℝ) / ((p : ℝ) - 1) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hstep2 := hmert a w ha_ge3 ha_le_w
  -- Bound `log (log w / log a) <= (r + 1) * H' / d + 4 / q0`
  have hlog_ratio : Real.log (Real.log (w : ℝ) / Real.log (a : ℝ)) ≤
      ((r + 1 : ℕ) : ℝ) * (H' / d) + 4 / (q0 : ℝ) := by
    have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
    have hlogu : Real.log u = γ ^ (r + 1) * Real.log (w : ℝ) := by
      dsimp only [u]; rw [Real.log_rpow hw_pos]
    have hγ_log : Real.log ((γ ^ (r + 1))⁻¹) = ((r + 1 : ℕ) : ℝ) * (H' / d) := by
      rw [Real.log_inv, Real.log_pow, Real.log_exp]; ring
    by_cases huq : u ≤ (q0 : ℝ)
    · have hlog_le : Real.log u ≤ Real.log (a : ℝ) :=
        Real.log_le_log (Real.rpow_pos_of_pos hw_pos _) (huq.trans (by exact_mod_cast ha_ge_q0))
      have hdiv_le : Real.log (w : ℝ) / Real.log (a : ℝ) ≤ (γ ^ (r + 1))⁻¹ := by
        have h1 : Real.log (w : ℝ) / Real.log (a : ℝ) ≤ Real.log (w : ℝ) / Real.log u :=
          div_le_div_of_nonneg_left hlogw_pos.le (by rw [hlogu]; positivity) hlog_le
        have h2 : Real.log (w : ℝ) / Real.log u = (γ ^ (r + 1))⁻¹ := by
          rw [hlogu]; field_simp [hlogw_pos.ne', (pow_pos hγ_pos (r + 1)).ne']
        linarith
      have h3 := Real.log_le_log (div_pos hlogw_pos hloga_pos) hdiv_le
      rw [hγ_log] at h3
      linarith [show (0 : ℝ) ≤ 4 / (q0 : ℝ) by positivity]
    · push Not at huq
      have hu_ge4 : (4 : ℝ) ≤ u := le_trans (by exact_mod_cast hq0) huq.le
      have ha_gt : u - 1 < (a : ℝ) := by
        have h1 : u - 1 < (⌊u⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one u]
        exact lt_of_lt_of_le h1 (by exact_mod_cast le_max_right q0 ⌊u⌋₊)
      have h1mu : 1 - 1 / (q0 : ℝ) ≤ 1 - 1 / u := by
        have : 1 / u ≤ 1 / (q0 : ℝ) := div_le_div_of_nonneg_left (by norm_num) hq0_pos huq.le
        linarith
      have hq0_ge4 : (4 : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast hq0
      have h1mq0_pos : 0 < 1 - 1 / (q0 : ℝ) := by
        have : 1 / (q0 : ℝ) ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq0_ge4
        linarith
      have hprod_le : u * (1 - 1 / (q0 : ℝ)) ≤ (a : ℝ) := by
        have : u * (1 - 1 / u) = u - 1 := by field_simp [(by linarith : u ≠ 0)]
        have h1 : u * (1 - 1 / (q0 : ℝ)) ≤ u * (1 - 1 / u) :=
          mul_le_mul_of_nonneg_left h1mu (by linarith)
        linarith
      have hlog_sub : Real.log u - 2 / (q0 : ℝ) ≤ Real.log (a : ℝ) := by
        have h1 : Real.log (u * (1 - 1 / (q0 : ℝ))) ≤ Real.log (a : ℝ) :=
          Real.log_le_log (mul_pos (by linarith) h1mq0_pos) hprod_le
        rw [Real.log_mul (by linarith) h1mq0_pos.ne'] at h1
        -- `log(1 - 1/q0) >= 1 - (1 - 1/q0)⁻¹ = -1/(q0 - 1) >= -2/q0`
        have h2 := Real.one_sub_inv_le_log_of_pos h1mq0_pos
        have h3 : -(2 / (q0 : ℝ)) ≤ 1 - (1 - 1 / (q0 : ℝ))⁻¹ := by
          have heq : 1 - (1 - 1 / (q0 : ℝ))⁻¹ = -(1 / ((q0 : ℝ) - 1)) := by
            field_simp [h1mq0_pos.ne', hq0_pos.ne', (by linarith : (q0 : ℝ) - 1 ≠ 0)]; ring
          rw [heq]
          have : 1 / ((q0 : ℝ) - 1) ≤ 2 / (q0 : ℝ) := by
            rw [div_le_div_iff₀ (by linarith) hq0_pos]; linarith
          linarith
        linarith
      have hlogu_ge1 : (1 : ℝ) ≤ Real.log u := by
        have he : Real.exp 1 < u := lt_of_lt_of_le (lt_trans exp_one_lt_three (by norm_num)) hu_ge4
        exact le_of_lt ((Real.lt_log_iff_exp_lt (by linarith)).mpr he)
      have h1m2q0_pos : 0 < 1 - 2 / (q0 : ℝ) := by
        have : 2 / (q0 : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hq0_pos (by norm_num)]; linarith
        linarith
      have hloga_ge : Real.log u * (1 - 2 / (q0 : ℝ)) ≤ Real.log (a : ℝ) := by
        have hpos2 : 0 ≤ 2 / (q0 : ℝ) := by positivity
        have : Real.log u * (1 - 2 / (q0 : ℝ)) ≤ Real.log u - 2 / (q0 : ℝ) := by nlinarith
        linarith
      have hdiv_le : Real.log (w : ℝ) / Real.log (a : ℝ) ≤ (γ ^ (r + 1))⁻¹ * (1 - 2 / (q0 : ℝ))⁻¹ := by
        have h1 : Real.log (w : ℝ) / Real.log (a : ℝ) ≤ Real.log (w : ℝ) / (Real.log u * (1 - 2 / (q0 : ℝ))) :=
          div_le_div_of_nonneg_left hlogw_pos.le (mul_pos (by linarith) h1m2q0_pos) hloga_ge
        have h2 : Real.log (w : ℝ) / (Real.log u * (1 - 2 / (q0 : ℝ))) = (γ ^ (r + 1))⁻¹ * (1 - 2 / (q0 : ℝ))⁻¹ := by
          rw [hlogu]; field_simp [hlogw_pos.ne', (pow_pos hγ_pos (r + 1)).ne', h1m2q0_pos.ne']
        linarith
      have h3 := Real.log_le_log (div_pos hlogw_pos hloga_pos) hdiv_le
      rw [Real.log_mul (inv_ne_zero (pow_pos hγ_pos (r + 1)).ne') (inv_ne_zero h1m2q0_pos.ne'), hγ_log] at h3
      have h4 : Real.log ((1 - 2 / (q0 : ℝ))⁻¹) ≤ 4 / (q0 : ℝ) := by
        have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h1m2q0_pos)
        have h5 : (1 - 2 / (q0 : ℝ))⁻¹ - 1 ≤ 4 / (q0 : ℝ) := by
          have heq : (1 - 2 / (q0 : ℝ))⁻¹ - 1 = 2 / ((q0 : ℝ) - 2) := by
            field_simp [h1m2q0_pos.ne', hq0_pos.ne', (by linarith : (q0 : ℝ) - 2 ≠ 0)]; ring
          rw [heq, div_le_div_iff₀ (by linarith) hq0_pos]; linarith
        linarith
      linarith
  have ha_rpow : (a : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (q0 : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hq0_pos (by exact_mod_cast ha_ge_q0) (by norm_num)
  have hr1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 1 by omega)
  have hHH : 0 ≤ H - H' := by
    have : 0 ≤ 4 * d / (q0 : ℝ) + K * (q0 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    linarith
  have hmul_d : d * Real.log (Real.log (w : ℝ) / Real.log (a : ℝ)) ≤
      ((r + 1 : ℕ) : ℝ) * H' + 4 * d / (q0 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_ratio hd.le
    have h2 : d * (((r + 1 : ℕ) : ℝ) * (H' / d) + 4 / (q0 : ℝ)) =
        ((r + 1 : ℕ) : ℝ) * H' + 4 * d / (q0 : ℝ) := by field_simp [hd.ne']
    linarith
  have hmul_K : K * (a : ℝ) ^ (-(1 / 4 : ℝ)) ≤ K * (q0 : ℝ) ^ (-(1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left ha_rpow hK.le
  nlinarith

/-- Sieve product `V(q0, w) = ∏_{p ∈ (Ioc q0 w).filter Prime} (1 - rho k n p / (p - 1))`. -/
noncomputable def sieveV (k n q0 w : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Ioc q0 w).filter Nat.Prime, (1 - (rho k n p : ℝ) / ((p : ℝ) - 1))

lemma rho_div_le_of_gt' {k n q0 p : ℕ} (hk : 1 ≤ k) (hq0 : 2000 * k + 2 ≤ q0)
    (hp : p.Prime) (hpq : q0 < p) :
    0 ≤ (rho k n p : ℝ) / ((p : ℝ) - 1) ∧ (rho k n p : ℝ) / ((p : ℝ) - 1) ≤ 1 / 2000 := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hp1_pos.le
  · have hrho_le : rho k n p ≤ k := (rho_prime_le_gcd hp).trans (Nat.gcd_le_left (p - 1) hk)
    have hrhoR : (rho k n p : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrho_le
    have hden : (2000 : ℝ) * (k : ℝ) ≤ (p : ℝ) - 1 := by
      have h2 : ((2000 * k + 1 : ℕ) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2000 * k + 1 ≤ p - 1 by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ p)] at h2
      push_cast at h2; linarith
    rw [div_le_div_iff₀ hp1_pos (by norm_num)]
    linarith

lemma sieveV_pos {k n q0 w : ℕ} (hk : 1 ≤ k) (hq0 : 2000 * k + 2 ≤ q0) :
    0 < sieveV k n q0 w := by
  unfold sieveV
  refine Finset.prod_pos fun p hp => ?_
  have h1 := (rho_div_le_of_gt' (n := n) hk hq0 (mem_filter.mp hp).2 (mem_Ioc.mp (mem_filter.mp hp).1).1).2
  linarith

/-- Lower bound on `sieveV k n q0 z` from the upper Mertens bound. -/
lemma sieveV_ge_exp_neg {k n q0 z : ℕ} {K : ℝ} (hk : 1 ≤ k) (hq0 : 2000 * k + 2 ≤ q0)
    (_hqz : q0 ≤ z) (_hK : 0 < K)
    (hmert : (∑ p ∈ (Finset.Ioc q0 z).filter Nat.Prime, (rho k n p : ℝ) / ((p : ℝ) - 1)) ≤
      (k.divisors.card : ℝ) * Real.log (Real.log (z : ℝ) / Real.log (q0 : ℝ)) +
        K * (q0 : ℝ) ^ (-(1 / 4 : ℝ))) :
    Real.exp (-((1001 / 1000 : ℝ) *
      ((k.divisors.card : ℝ) * Real.log (Real.log (z : ℝ) / Real.log (q0 : ℝ)) +
        K * (q0 : ℝ) ^ (-(1 / 4 : ℝ))))) ≤ sieveV k n q0 z := by
  have hVpos : 0 < sieveV k n q0 z := sieveV_pos hk hq0
  have hinv := prod_inv_one_sub_le_exp ((Finset.Ioc q0 z).filter Nat.Prime)
    (fun p => (rho k n p : ℝ) / ((p : ℝ) - 1))
    (fun p hp => rho_div_le_of_gt' (n := n) hk hq0 (mem_filter.mp hp).2 (mem_Ioc.mp (mem_filter.mp hp).1).1)
  rw [Finset.prod_inv_distrib] at hinv
  change (sieveV k n q0 z)⁻¹ ≤ _ at hinv
  have h2 : (sieveV k n q0 z)⁻¹ ≤ Real.exp (((k.divisors.card : ℝ) *
      Real.log (Real.log (z : ℝ) / Real.log (q0 : ℝ)) + K * (q0 : ℝ) ^ (-(1 / 4 : ℝ))) * (1001 / 1000)) :=
    hinv.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hmert (by norm_num)))
  rw [Real.exp_neg]
  have h3 : (Real.exp ((1001 / 1000 : ℝ) * ((k.divisors.card : ℝ) *
      Real.log (Real.log (z : ℝ) / Real.log (q0 : ℝ)) + K * (q0 : ℝ) ^ (-(1 / 4 : ℝ)))))⁻¹ ≤
      ((sieveV k n q0 z)⁻¹)⁻¹ := by
    rw [inv_le_inv₀ (Real.exp_pos _) (inv_pos.mpr hVpos)]
    simpa only [mul_comm (1001 / 1000 : ℝ)] using h2
  rwa [inv_inv] at h3

/-- Exact asymptotic ratio bound `sieveV k n q0 w / sieveV k n q0 z <= (log z / log w)^d * exp(...)`. -/
lemma sieveV_div_le {k n q0 w z : ℕ} {K : ℝ} (hk : 1 ≤ k) (hq0 : 2000 * k + 2 ≤ q0)
    (hqw : q0 ≤ w) (hwz : w ≤ z)
    (hmert : (∑ p ∈ (Finset.Ioc w z).filter Nat.Prime, (rho k n p : ℝ) / ((p : ℝ) - 1)) ≤
      (k.divisors.card : ℝ) * Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) +
        K * (w : ℝ) ^ (-(1 / 4 : ℝ))) :
    sieveV k n q0 w / sieveV k n q0 z ≤
      (Real.log (z : ℝ) / Real.log (w : ℝ)) ^ k.divisors.card *
        Real.exp (K * (w : ℝ) ^ (-(1 / 4 : ℝ)) + 8 * (k : ℝ) ^ 2 / (w : ℝ)) := by
  have hVz_pos : 0 < sieveV k n q0 z := sieveV_pos hk hq0
  have hVw_pos : 0 < sieveV k n q0 w := sieveV_pos hk hq0
  have hpart : (Finset.Ioc q0 z).filter Nat.Prime =
      (Finset.Ioc q0 w).filter Nat.Prime ∪ (Finset.Ioc w z).filter Nat.Prime := by
    ext p
    simp only [mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h : p ≤ w
      · exact Or.inl ⟨⟨h1, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
  have hdj : Disjoint ((Finset.Ioc q0 w).filter Nat.Prime) ((Finset.Ioc w z).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [mem_filter, mem_Ioc] at h1 h2; omega
  have hsplit : sieveV k n q0 z =
      sieveV k n q0 w * ∏ p ∈ (Finset.Ioc w z).filter Nat.Prime, (1 - (rho k n p : ℝ) / ((p : ℝ) - 1)) := by
    unfold sieveV; rw [hpart, Finset.prod_union hdj]
  have hratio : sieveV k n q0 w / sieveV k n q0 z =
      ∏ p ∈ (Finset.Ioc w z).filter Nat.Prime, (1 - (rho k n p : ℝ) / ((p : ℝ) - 1))⁻¹ := by
    rw [Finset.prod_inv_distrib, hsplit]
    have htail_ne : (∏ p ∈ (Finset.Ioc w z).filter Nat.Prime, (1 - (rho k n p : ℝ) / ((p : ℝ) - 1))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hpq : q0 < p := by have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega
      have h1 := (rho_div_le_of_gt' (n := n) hk hq0 (mem_filter.mp hp).2 hpq).2
      linarith
    field_simp [hVw_pos.ne', htail_ne]
  rw [hratio]
  have hprod_le : (∏ p ∈ (Finset.Ioc w z).filter Nat.Prime, (1 - (rho k n p : ℝ) / ((p : ℝ) - 1))⁻¹) ≤
      Real.exp (∑ p ∈ (Finset.Ioc w z).filter Nat.Prime,
        ((rho k n p : ℝ) / ((p : ℝ) - 1) + 2 * ((rho k n p : ℝ) / ((p : ℝ) - 1)) ^ 2)) := by
    rw [Real.exp_sum]
    refine prod_le_prod_of_nonneg ((Finset.Ioc w z).filter Nat.Prime) _ _
      (fun p hp => by
        have hpq : q0 < p := by have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega
        have h1 := (rho_div_le_of_gt' (n := n) hk hq0 (mem_filter.mp hp).2 hpq).2
        exact inv_nonneg.mpr (by linarith))
      (fun p hp => by
        have hpq : q0 < p := by have := (mem_Ioc.mp (mem_filter.mp hp).1).1; omega
        have h1 := rho_div_le_of_gt' (n := n) hk hq0 (mem_filter.mp hp).2 hpq
        exact inv_one_sub_le_exp_quad h1.1 (by linarith [h1.2]))
  -- Bound the quadratic tail `2 * ∑ (rho / (p - 1))^2 <= 8 * k^2 / w`
  have hquad : (∑ p ∈ (Finset.Ioc w z).filter Nat.Prime, 2 * ((rho k n p : ℝ) / ((p : ℝ) - 1)) ^ 2) ≤
      8 * (k : ℝ) ^ 2 / (w : ℝ) := by
    have hpt : ∀ p ∈ (Finset.Ioc w z).filter Nat.Prime,
        2 * ((rho k n p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤ 8 * (k : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) := by
      intro p hp
      have hpr : p.Prime := (mem_filter.mp hp).2
      have hrho : (rho k n p : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (rho_prime_le_gcd hpr).trans (Nat.gcd_le_left (p - 1) hk)
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
      have hp_half : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
      have hdiv : (rho k n p : ℝ) / ((p : ℝ) - 1) ≤ 2 * (k : ℝ) / (p : ℝ) := by
        calc
          (rho k n p : ℝ) / ((p : ℝ) - 1) ≤ (k : ℝ) / ((p : ℝ) - 1) :=
            div_le_div_of_nonneg_right hrho hp1_pos.le
          _ ≤ (k : ℝ) / ((p : ℝ) / 2) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by linarith) hp_half
          _ = 2 * (k : ℝ) / (p : ℝ) := by ring
      have hsq : ((rho k n p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤ (2 * (k : ℝ) / (p : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hp1_pos.le) hdiv 2
      have heq : 2 * (2 * (k : ℝ) / (p : ℝ)) ^ 2 = 8 * (k : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) := by ring
      linarith
    have h1 := (Finset.sum_le_sum hpt).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
    conv_rhs at h1 => rw [← Finset.mul_sum]
    have h2 := sum_inv_sq_le (by omega : 1 ≤ w) hwz
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 8 * (k : ℝ) ^ 2)
    have h4 : 8 * (k : ℝ) ^ 2 * (1 / (w : ℝ)) = 8 * (k : ℝ) ^ 2 / (w : ℝ) := by ring
    linarith
  rw [Finset.sum_add_distrib] at hprod_le
  have hlogw_pos : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < w by omega))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hrhs_eq : (Real.log (z : ℝ) / Real.log (w : ℝ)) ^ k.divisors.card *
      Real.exp (K * (w : ℝ) ^ (-(1 / 4 : ℝ)) + 8 * (k : ℝ) ^ 2 / (w : ℝ)) =
      Real.exp ((k.divisors.card : ℝ) * Real.log (Real.log (z : ℝ) / Real.log (w : ℝ)) +
        (K * (w : ℝ) ^ (-(1 / 4 : ℝ)) + 8 * (k : ℝ) ^ 2 / (w : ℝ))) := by
    rw [Real.exp_add ((k.divisors.card : ℝ) * Real.log (Real.log (z : ℝ) / Real.log (w : ℝ))) _,
        Real.exp_nat_mul, Real.exp_log (div_pos hlogz_pos hlogw_pos)]
  rw [hrhs_eq]
  exact hprod_le.trans (Real.exp_le_exp.mpr (by linarith))

/-! ### Part 3: GRH level-of-distribution approximation for `𝒜` -/

/-- Prime factors of a product of distinct primes recover the set `D`. -/
lemma primeFactors_prod_primes (D : Finset ℕ) (hpr : ∀ p ∈ D, p.Prime) :
    (∏ p ∈ D, p).primeFactors = D := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    rw [Finset.prod_insert hpS]
    have hpp : p.Prime := hpr p (mem_insert_self p S)
    have hSpr : ∀ q ∈ S, q.Prime := fun q hq => hpr q (mem_insert_of_mem hq)
    have hSne : (∏ q ∈ S, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hSpr q hq).ne_zero
    rw [Nat.primeFactors_mul hpp.ne_zero hSne, hpp.primeFactors, ih hSpr]
    ext x; simp [Finset.mem_insert]

/-- Divisibility by every `p ∈ D` (distinct primes) is equivalent to divisibility by `∏ p ∈ D, p`. -/
lemma dvd_prod_primes_iff {D : Finset ℕ} (hpr : ∀ p ∈ D, p.Prime) (m : ℕ) :
    (∏ p ∈ D, p) ∣ m ↔ ∀ p ∈ D, p ∣ m := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hpp : p.Prime := hpr p (mem_insert_self p S)
    have hSpr : ∀ q ∈ S, q.Prime := fun q hq => hpr q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hpp (hSpr q hq)).mpr (fun h => hpS (h ▸ hq))
    have hiff : p * (∏ q ∈ S, q) ∣ m ↔ p ∣ m ∧ (∏ q ∈ S, q) ∣ m :=
      ⟨fun h => ⟨(dvd_mul_right p _).trans h, (dvd_mul_left _ p).trans h⟩,
       fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [Finset.prod_insert hpS, hiff, ih hSpr]
    simp only [mem_insert, forall_eq_or_imp]

/-- Multiplicativity of `Nat.totient` on a product of distinct primes. -/
lemma totient_prod_primes (D : Finset ℕ) (hpr : ∀ p ∈ D, p.Prime) :
    Nat.totient (∏ p ∈ D, p) = ∏ p ∈ D, (p - 1) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hpp : p.Prime := hpr p (mem_insert_self p S)
    have hSpr : ∀ q ∈ S, q.Prime := fun q hq => hpr q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hpp (hSpr q hq)).mpr (fun h => hpS (h ▸ hq))
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS, Nat.totient_mul hcop,
        Nat.totient_prime hpp, ih hSpr]

/-- Any prime `p > q0` is coprime to `smallMod k q0`. -/
lemma coprime_smallMod_of_gt {k q0 p : ℕ} (hp : p.Prime) (hpq : q0 < p) :
    Nat.Coprime (smallMod k q0) p := by
  unfold smallMod
  refine Nat.Coprime.prod_left fun q hq => ?_
  have hqp : q.Prime := (mem_filter.mp hq).2
  have hne : q ≠ p := by have := (mem_Icc.mp (mem_filter.mp hq).1).2; omega
  have hc : Nat.Coprime q p := (Nat.coprime_primes hqp hp).mpr hne
  split_ifs
  · exact hc.pow_left _
  · exact hc

/-- Bound on `∑_{j ∈ Icc 1 X, ¬ Coprime j n} Λ(j) <= (Nat.log 2 X + 1) * Real.log n`. -/
lemma sum_vonMangoldt_not_coprime_le {X n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ (Finset.Icc 1 X).filter (fun j => ¬ Nat.Coprime j n),
      ArithmeticFunction.vonMangoldt j) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
  -- Only prime powers `p^e` with `p ∈ n.primeFactors` and `1 <= e <= Nat.log 2 X` contribute!
  let bad := ((Finset.Icc 1 X).filter (fun j => ¬ Nat.Coprime j n)).filter IsPrimePow
  have hrew : (∑ j ∈ (Finset.Icc 1 X).filter (fun j => ¬ Nat.Coprime j n),
      ArithmeticFunction.vonMangoldt j) = ∑ j ∈ bad, ArithmeticFunction.vonMangoldt j := by
    dsimp only [bad]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : IsPrimePow j
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]
  rw [hrew]
  -- Map `j ∈ bad` into `n.primeFactors × Icc 1 (Nat.log 2 X)` via `(j.minFac, j.factorization j.minFac)`
  have hsub : bad ⊆ (n.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 X + 1)).image (fun pe => pe.1 ^ pe.2) := by
    intro j hj
    obtain ⟨hj1, hpp⟩ := mem_filter.mp hj
    obtain ⟨hjIcc, hncop⟩ := mem_filter.mp hj1
    obtain ⟨p, e, hpr_p, he_pos, rfl⟩ := (isPrimePow_nat_iff j).mp hpp
    have hpn : p ∣ n := by
      by_contra hnp
      have hc : Nat.Coprime p n := hpr_p.coprime_iff_not_dvd.mpr hnp
      exact hncop (hc.pow_left e)
    have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr_p, hpn, by omega⟩
    have he_le : e ≤ Nat.log 2 X + 1 := by
      have h2e : 2 ^ e ≤ X := (Nat.pow_le_pow_left hpr_p.two_le e).trans (mem_Icc.mp hjIcc).2
      have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2e
      omega
    exact Finset.mem_image.mpr ⟨(p, e), Finset.mem_product.mpr ⟨hpmem, mem_Icc.mpr ⟨he_pos, he_le⟩⟩, rfl⟩
  -- Better: bound directly by summing over `(p, e) ∈ n.primeFactors × Icc 1 (Nat.log 2 X + 1)`
  have hsum_le : (∑ j ∈ bad, ArithmeticFunction.vonMangoldt j) ≤
      ∑ pe ∈ n.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 X + 1), Real.log (pe.1 : ℝ) := by
    have h1 : (∑ j ∈ bad, ArithmeticFunction.vonMangoldt j) ≤
        ∑ j ∈ (n.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 X + 1)).image (fun pe => pe.1 ^ pe.2),
          ArithmeticFunction.vonMangoldt j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have h2 : (∑ j ∈ (n.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 X + 1)).image (fun pe => pe.1 ^ pe.2),
          ArithmeticFunction.vonMangoldt j) ≤
        ∑ pe ∈ n.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 X + 1),
          ArithmeticFunction.vonMangoldt (pe.1 ^ pe.2) :=
      Finset.sum_image_le_of_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have h3 : (∑ pe ∈ n.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 X + 1),
          ArithmeticFunction.vonMangoldt (pe.1 ^ pe.2)) =
        ∑ pe ∈ n.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 X + 1), Real.log (pe.1 : ℝ) := by
      refine Finset.sum_congr rfl fun pe hpe => ?_
      obtain ⟨hp, he⟩ := Finset.mem_product.mp hpe
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hene : pe.2 ≠ 0 := by have := (mem_Icc.mp he).1; omega
      exact ArithmeticFunction.vonMangoldt_apply_pow hene |>.trans (ArithmeticFunction.vonMangoldt_apply_prime hpr)
    linarith
  have hprod_sum : (∑ pe ∈ n.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 X + 1), Real.log (pe.1 : ℝ)) =
      ((Nat.log 2 X + 1 : ℕ) : ℝ) * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only
    rw [Finset.sum_const, Nat.card_Icc, show Nat.log 2 X + 1 + 1 - 1 = Nat.log 2 X + 1 by omega, nsmul_eq_mul]
  have hlog_pf : (∑ p ∈ n.primeFactors, Real.log (p : ℝ)) ≤ Real.log (n : ℝ) := by
    have hdvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
    have hle : (∏ p ∈ n.primeFactors, p) ≤ n := Nat.le_of_dvd (by omega) hdvd
    have hpos : (0 : ℝ) < ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hlog_prod : ∑ p ∈ n.primeFactors, Real.log (p : ℝ) = Real.log ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero]
    rw [hlog_prod]
    exact Real.log_le_log hpos (by exact_mod_cast hle)
  calc
    (∑ j ∈ bad, ArithmeticFunction.vonMangoldt j)
        ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) * ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
          rw [← hprod_sum]; exact hsum_le
    _ ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_pf (Nat.cast_nonneg _)

/-- Core GRH progression approximation for any finite set `D` of distinct primes `p > q0`. -/
lemma ap_sieve_approx {C : ℝ} (_hC : 0 < C)
    (hprog : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {k q0 n X a0 : ℕ} (hk : 1 ≤ k) (hX2 : 2 ≤ X) (hn1 : 1 ≤ n)
    (hXk : ∀ j ≤ X, j ^ k < n)
    (ha0 : Nat.Coprime a0 (smallMod k q0))
    (D : Finset ℕ) (hDpr : ∀ p ∈ D, p.Prime ∧ q0 < p) :
    let M0 := smallMod k q0
    let 𝒜 := (Finset.Icc 1 X).filter (fun j => j % M0 = a0 % M0 ∧ Nat.Coprime j n)
    let d := ∏ p ∈ D, p
    |(∑ j ∈ 𝒜.filter (fun j => ∀ p ∈ D, p ∣ (n - j ^ k)), ArithmeticFunction.vonMangoldt j) -
      ((X : ℝ) / (Nat.totient M0 : ℝ)) * (∏ p ∈ D, (rho k n p : ℝ) / ((p : ℝ) - 1))| ≤
      (rho k n d : ℝ) * C * Real.sqrt (X : ℝ) * (Real.log (2 * (M0 : ℝ) * (d : ℝ) * (X : ℝ))) ^ 2 +
        ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
  intro M0 𝒜 d
  have hM0_pos : 0 < M0 := smallMod_pos k q0
  have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hDpr p hp).1.pos
  have hprD : ∀ p ∈ D, p.Prime := fun p hp => (hDpr p hp).1
  have hcop_M0d : Nat.Coprime M0 d :=
    Nat.Coprime.prod_right fun p hp => coprime_smallMod_of_gt (hDpr p hp).1 (hDpr p hp).2
  -- Rewrite `∏ p ∈ D, rho / (p - 1) = rho k n d / totient d`
  have hprod_g : (∏ p ∈ D, (rho k n p : ℝ) / ((p : ℝ) - 1)) =
      (rho k n d : ℝ) / (Nat.totient d : ℝ) := by
    rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← rho_prod_primes D hprD,
        totient_prod_primes D hprD, Nat.cast_prod]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    exact (Nat.cast_sub (hprD p hp).one_le).symm
  rw [hprod_g]
  by_cases hcop_dn : Nat.Coprime d n
  · -- Case 1: Coprime d n
    -- Rewrite filter on `𝒜` using `j % d ∈ rootsMod k n d`
    have hfilt_eq : 𝒜.filter (fun j => ∀ p ∈ D, p ∣ (n - j ^ k)) =
        𝒜.filter (fun j => j % d ∈ rootsMod k n d) := by
      ext j
      simp only [mem_filter, 𝒜, mem_Icc, rootsMod, mem_range]
      constructor
      · rintro ⟨⟨hjIcc, hmodM, hcopn⟩, hdiv⟩
        refine ⟨⟨hjIcc, hmodM, hcopn⟩, Nat.mod_lt j hd_pos, ?_, ?_⟩
        · have hdvd : d ∣ (n - j ^ k) := (dvd_prod_primes_iff hprD _).mpr hdiv
          have hcop_jd : Nat.Coprime j d := by
            refine Nat.Coprime.prod_right fun p hp => ?_
            have hpp := hprD p hp
            refine (hpp.coprime_iff_not_dvd.mpr ?_).symm
            intro hpj
            have hpjk : p ∣ j ^ k := dvd_pow hpj (by omega)
            have hpn : p ∣ n := by
              have hsub := hdiv p hp
              have hlt := hXk j hjIcc.2
              have : n = (n - j ^ k) + j ^ k := (Nat.sub_add_cancel hlt.le).symm
              rw [this]; exact dvd_add hsub hpjk
            have hp_gcd : p ∣ Nat.gcd d n := Nat.dvd_gcd (Finset.dvd_prod_of_mem _ hp) hpn
            rw [hcop_dn.gcd_eq_one] at hp_gcd
            exact hpp.not_dvd_one hp_gcd
          exact (coprime_mod_left_iff j d).mpr hcop_jd
        · have hdvd : d ∣ (n - j ^ k) := (dvd_prod_primes_iff hprD _).mpr hdiv
          have hlt := hXk j hjIcc.2
          have hnj : j ^ k % d = n % d := by
            obtain ⟨t, ht⟩ := hdvd
            have : n = d * t + j ^ k := by omega
            rw [this, Nat.mul_add_mod]
          exact ((Nat.mod_modEq j d).pow k).trans hnj
      · rintro ⟨⟨hjIcc, hmodM, hcopn⟩, _, _, hmodk⟩
        refine ⟨⟨hjIcc, hmodM, hcopn⟩, (dvd_prod_primes_iff hprD _).mp ?_⟩
        have hlt := hXk j hjIcc.2
        have hjk : j ^ k % d = n % d := (((Nat.mod_modEq j d).symm.pow k).trans hmodk)
        have h1 : ((j ^ k : ℕ) : ℤ) ≡ (n : ℤ) [ZMOD (d : ℤ)] := by
          rw [Int.ModEq]; exact_mod_cast hjk
        have hdZ : (d : ℤ) ∣ (n : ℤ) - ((j ^ k : ℕ) : ℤ) := Int.modEq_iff_dvd.mp h1
        exact_mod_cast (show (d : ℤ) ∣ ((n - j ^ k : ℕ) : ℤ) by rw [Nat.cast_sub hlt.le]; exact hdZ)
    rw [hfilt_eq]
    -- Compare `𝒜.filter (j % d ∈ rootsMod)` with `full := (range (X+1)).filter (j % M0 = a0 % M0 ∧ j % d ∈ rootsMod)`
    let full := (Finset.range (X + 1)).filter (fun j => j % M0 = a0 % M0 ∧ j % d ∈ rootsMod k n d)
    have hdiff_full : |(∑ j ∈ 𝒜.filter (fun j => j % d ∈ rootsMod k n d), ArithmeticFunction.vonMangoldt j) -
        (∑ j ∈ full, ArithmeticFunction.vonMangoldt j)| ≤
        ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
      have hsub : 𝒜.filter (fun j => j % d ∈ rootsMod k n d) ⊆ full := by
        intro j hj
        simp only [mem_filter, 𝒜, mem_Icc, full, mem_range] at hj ⊢
        exact ⟨by omega, hj.1.2.1, hj.2⟩
      have hle1 : (∑ j ∈ 𝒜.filter (fun j => j % d ∈ rootsMod k n d), ArithmeticFunction.vonMangoldt j) ≤
          ∑ j ∈ full, ArithmeticFunction.vonMangoldt j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hsdiff : (∑ j ∈ full, ArithmeticFunction.vonMangoldt j) -
          (∑ j ∈ 𝒜.filter (fun j => j % d ∈ rootsMod k n d), ArithmeticFunction.vonMangoldt j) =
          ∑ j ∈ full \ 𝒜.filter (fun j => j % d ∈ rootsMod k n d), ArithmeticFunction.vonMangoldt j := by
        rw [← Finset.sum_sdiff hsub]; ring
      have hbad_sub : (full \ 𝒜.filter (fun j => j % d ∈ rootsMod k n d)).erase 0 ⊆
          (Finset.Icc 1 X).filter (fun j => ¬ Nat.Coprime j n) := by
        intro j hj
        obtain ⟨hj0, hjsd⟩ := mem_erase.mp hj
        obtain ⟨hjfull, hjna⟩ := mem_sdiff.mp hjsd
        obtain ⟨hjr, hmodM, hmodd⟩ := mem_filter.mp hjfull
        have hjIcc : j ∈ Finset.Icc 1 X := mem_Icc.mpr ⟨by omega, by have := mem_range.mp hjr; omega⟩
        refine mem_filter.mpr ⟨hjIcc, fun hcop => hjna ?_⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hjIcc, hmodM, hcop⟩, hmodd⟩
      have hsum_er : (∑ j ∈ full \ 𝒜.filter (fun j => j % d ∈ rootsMod k n d), ArithmeticFunction.vonMangoldt j) =
          ∑ j ∈ (full \ 𝒜.filter (fun j => j % d ∈ rootsMod k n d)).erase 0, ArithmeticFunction.vonMangoldt j := by
        by_cases h0 : 0 ∈ full \ 𝒜.filter (fun j => j % d ∈ rootsMod k n d)
        · rw [← Finset.add_sum_erase _ _ h0, ArithmeticFunction.map_zero, zero_add]
        · rw [Finset.erase_eq_of_notMem h0]
      rw [abs_sub_comm, abs_of_nonneg (by linarith), hsdiff, hsum_er]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hbad_sub fun _ _ _ =>
        ArithmeticFunction.vonMangoldt_nonneg).trans (sum_vonMangoldt_not_coprime_le hn1)
    -- Split `full` over `r ∈ rootsMod k n d` and apply CRT + `hprog` to each `r`!
    have hfull_split : (∑ j ∈ full, ArithmeticFunction.vonMangoldt j) =
        ∑ r ∈ rootsMod k n d,
          ∑ j ∈ (Finset.range (X + 1)).filter
            (fun j => j % (M0 * d) = (Nat.chineseRemainder hcop_M0d a0 r).val % (M0 * d)),
            ArithmeticFunction.vonMangoldt j := by
      have hbi : full = (rootsMod k n d).biUnion (fun r =>
          (Finset.range (X + 1)).filter
            (fun j => j % (M0 * d) = (Nat.chineseRemainder hcop_M0d a0 r).val % (M0 * d))) := by
        ext j
        simp only [full, mem_filter, mem_biUnion]
        constructor
        · rintro ⟨hjr, hmodM, hmodr⟩
          refine ⟨j % d, hmodr, hjr, ?_⟩
          let hc := Nat.chineseRemainder hcop_M0d a0 (j % d)
          have h1 : j ≡ hc.val [MOD M0] := hmodM.trans hc.property.1.symm
          have h2 : j ≡ hc.val [MOD d] := (Nat.mod_modEq j d).symm.trans hc.property.2.symm
          exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_M0d).mp ⟨h1, h2⟩
        · rintro ⟨r, hr, hjr, hmod⟩
          let hc := Nat.chineseRemainder hcop_M0d a0 r
          have h1 : j ≡ a0 [MOD M0] := (Nat.ModEq.of_dvd (dvd_mul_right M0 d) hmod).trans hc.property.1
          have h2 : j ≡ r [MOD d] := (Nat.ModEq.of_dvd (dvd_mul_left d M0) hmod).trans hc.property.2
          have hrlt : r < d := mem_range.mp (mem_filter.mp hr).1
          have hjd : j % d = r := Eq.trans h2 (Nat.mod_eq_of_lt hrlt)
          exact ⟨hjr, h1, hjd ▸ hr⟩
      have hdj : Set.PairwiseDisjoint (↑(rootsMod k n d) : Set ℕ) (fun r =>
          (Finset.range (X + 1)).filter
            (fun j => j % (M0 * d) = (Nat.chineseRemainder hcop_M0d a0 r).val % (M0 * d))) := by
        intro r1 hr1 r2 hr2 hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have hm1 := (mem_filter.mp hj1).2
        have hm2 := (mem_filter.mp hj2).2
        have h1 : j ≡ r1 [MOD d] :=
          (Nat.ModEq.of_dvd (dvd_mul_left d M0) hm1).trans (Nat.chineseRemainder hcop_M0d a0 r1).property.2
        have h2 : j ≡ r2 [MOD d] :=
          (Nat.ModEq.of_dvd (dvd_mul_left d M0) hm2).trans (Nat.chineseRemainder hcop_M0d a0 r2).property.2
        have hr1lt : r1 < d := mem_range.mp (mem_filter.mp hr1).1
        have hr2lt : r2 < d := mem_range.mp (mem_filter.mp hr2).1
        exact hne ((Eq.trans h1 (Nat.mod_eq_of_lt hr1lt)).symm.trans (Eq.trans h2 (Nat.mod_eq_of_lt hr2lt)))
      rw [hbi, Finset.sum_biUnion hdj]
    have hmain_eq : ((X : ℝ) / (Nat.totient M0 : ℝ)) * ((rho k n d : ℝ) / (Nat.totient d : ℝ)) =
        ∑ _r ∈ rootsMod k n d, (X : ℝ) / (Nat.totient (M0 * d) : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.totient_mul hcop_M0d, Nat.cast_mul]
      unfold rho; ring
    have hfull_err : |(∑ j ∈ full, ArithmeticFunction.vonMangoldt j) -
        ((X : ℝ) / (Nat.totient M0 : ℝ)) * ((rho k n d : ℝ) / (Nat.totient d : ℝ))| ≤
        (rho k n d : ℝ) * C * Real.sqrt (X : ℝ) * (Real.log (2 * (M0 : ℝ) * (d : ℝ) * (X : ℝ))) ^ 2 := by
      rw [hfull_split, hmain_eq, ← Finset.sum_sub_distrib]
      calc
        |∑ r ∈ rootsMod k n d,
            ((∑ j ∈ (Finset.range (X + 1)).filter
                (fun j => j % (M0 * d) = (Nat.chineseRemainder hcop_M0d a0 r).val % (M0 * d)),
                ArithmeticFunction.vonMangoldt j) -
              (X : ℝ) / (Nat.totient (M0 * d) : ℝ))|
            ≤ ∑ r ∈ rootsMod k n d,
                |(∑ j ∈ (Finset.range (X + 1)).filter
                    (fun j => j % (M0 * d) = (Nat.chineseRemainder hcop_M0d a0 r).val % (M0 * d)),
                    ArithmeticFunction.vonMangoldt j) -
                  (X : ℝ) / (Nat.totient (M0 * d) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ rootsMod k n d,
              C * Real.sqrt (X : ℝ) * (Real.log (2 * (M0 : ℝ) * (d : ℝ) * (X : ℝ))) ^ 2 := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hrcop : Nat.Coprime r d := (mem_filter.mp hr).2.1
              let hcrt := Nat.chineseRemainder hcop_M0d a0 r
              have hc1 : Nat.Coprime hcrt.val M0 := by
                have h := hcrt.property.1
                rw [← coprime_mod_left_iff, h, coprime_mod_left_iff]; exact ha0
              have hc2 : Nat.Coprime hcrt.val d := by
                have h := hcrt.property.2
                rw [← coprime_mod_left_iff, h, coprime_mod_left_iff]; exact hrcop
              have hgrh := hprog (M0 * d) hcrt.val X (Nat.mul_pos hM0_pos hd_pos) (hc1.mul_right hc2) hX2
              simpa only [Nat.cast_mul, mul_assoc] using hgrh
        _ = (rho k n d : ℝ) * C * Real.sqrt (X : ℝ) * (Real.log (2 * (M0 : ℝ) * (d : ℝ) * (X : ℝ))) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]; unfold rho; ring
    have htri := abs_sub_le
      (∑ j ∈ 𝒜.filter (fun j => j % d ∈ rootsMod k n d), ArithmeticFunction.vonMangoldt j)
      (∑ j ∈ full, ArithmeticFunction.vonMangoldt j)
      (((X : ℝ) / (Nat.totient M0 : ℝ)) * ((rho k n d : ℝ) / (Nat.totient d : ℝ)))
    linarith
  · -- Case 2: ¬ Coprime d n: some prime p ∈ D divides n, so BOTH sum and rho are 0!
    have hex_p : ∃ p ∈ D, p ∣ n := by
      by_contra hall
      push Not at hall
      have : Nat.Coprime d n := Nat.Coprime.prod_left fun p hp =>
        (hprD p hp).coprime_iff_not_dvd.mpr (hall p hp)
      exact hcop_dn this
    obtain ⟨p, hpD, hpn⟩ := hex_p
    have hrho0 : rho k n d = 0 := by
      rw [rho_prod_primes D hprD]
      exact Finset.prod_eq_zero hpD (rho_prime_dvd (hprD p hpD) hpn)
    have hfilt_empty : 𝒜.filter (fun j => ∀ q ∈ D, q ∣ (n - j ^ k)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨hjA, hdiv⟩ := mem_filter.mp hj
      obtain ⟨hjIcc, _, hcopn⟩ := mem_filter.mp hjA
      have hp_sub : p ∣ (n - j ^ k) := hdiv p hpD
      have hlt := hXk j (mem_Icc.mp hjIcc).2
      have hp_jk : p ∣ j ^ k := by
        have hsum : n = (n - j ^ k) + j ^ k := (Nat.sub_add_cancel hlt.le).symm
        exact (Nat.dvd_add_right hp_sub).mp (hsum ▸ hpn)
      have hpj : p ∣ j := (hprD p hpD).dvd_of_dvd_pow hp_jk
      have hp1 : p ∣ Nat.gcd j n := Nat.dvd_gcd hpj hpn
      rw [hcopn.gcd_eq_one] at hp1
      exact (hprD p hpD).not_dvd_one hp1
    rw [hfilt_empty, Finset.sum_empty, hrho0]
    simp only [Nat.cast_zero, zero_div, mul_zero, sub_self, abs_zero, zero_mul, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn1))

/-! ### Part 4: Total Brun remainder bound and non-prime / square-divisible bounds -/

/-- For `q0 >= k^2000`, every set `D` of distinct primes `p > q0` satisfies
`rho k n (∏ p ∈ D, p) <= (∏ p ∈ D, (p : ℝ)) ^ (1/2000)`. -/
lemma rho_prod_le_rpow {k n q0 : ℕ} (hk : 1 ≤ k) (hq0 : k ^ 2000 ≤ q0)
    (D : Finset ℕ) (hDpr : ∀ p ∈ D, p.Prime ∧ q0 < p) :
    (rho k n (∏ p ∈ D, p) : ℝ) ≤ (∏ p ∈ D, (p : ℝ)) ^ (1 / 2000 : ℝ) := by
  have hrpow_prod : ∀ S : Finset ℕ, (∏ p ∈ S, (p : ℝ)) ^ (1 / 2000 : ℝ) =
      ∏ p ∈ S, ((p : ℝ) ^ (1 / 2000 : ℝ)) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (Nat.cast_nonneg a) (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p), ih]
  rw [rho_prod_primes D (fun p hp => (hDpr p hp).1), Nat.cast_prod, hrpow_prod D]
  refine prod_le_prod_of_nonneg D _ _ (fun p _ => Nat.cast_nonneg _) fun p hp => ?_
  have hrho : (rho k n p : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (rho_prime_le_gcd (hDpr p hp).1).trans (Nat.gcd_le_left (p - 1) hk)
  have hkp : (k : ℝ) ^ (2000 : ℕ) ≤ (p : ℝ) := by
    have : k ^ 2000 ≤ p := le_trans hq0 (hDpr p hp).2.le
    exact_mod_cast this
  have h1 : (k : ℝ) ≤ (p : ℝ) ^ (1 / 2000 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hkp (by norm_num : (0 : ℝ) ≤ 1 / 2000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)] at hpow
    simpa only [show ((2000 : ℕ) : ℝ) * (1 / 2000 : ℝ) = 1 by norm_num, Real.rpow_one] using hpow
  exact hrho.trans h1

/-- Number of subsets `D ⊆ P` (of primes) whose product is `<= Dmax` is at most `Dmax`. -/
lemma card_subsets_prod_le {P : Finset ℕ} (hPpr : ∀ p ∈ P, p.Prime) {Dmax : ℝ} (hDmax : 0 ≤ Dmax)
    (S : Finset (Finset ℕ)) (hSsub : ∀ D ∈ S, D ⊆ P ∧ (∏ p ∈ D, (p : ℝ)) ≤ Dmax) :
    (S.card : ℝ) ≤ Dmax := by
  have hcard : S.card ≤ ⌊Dmax⌋₊ := by
    have h1 : S.card ≤ (Finset.Icc 1 ⌊Dmax⌋₊).card := by
      refine Finset.card_le_card_of_injOn (fun D => ∏ p ∈ D, p) ?_ ?_
      · intro D hD
        obtain ⟨hDP, hple⟩ := hSsub D hD
        have hpos : 1 ≤ ∏ p ∈ D, p := Finset.one_le_prod fun p hp => (hPpr p (hDP hp)).one_le
        have hle_fl : ∏ p ∈ D, p ≤ ⌊Dmax⌋₊ := Nat.le_floor (by simpa only [Nat.cast_prod] using hple)
        exact Finset.mem_coe.mpr (mem_Icc.mpr ⟨hpos, hle_fl⟩)
      · intro D1 hD1 D2 hD2 heq
        have hpr1 : ∀ p ∈ D1, p.Prime := fun p hp => hPpr p ((hSsub D1 hD1).1 hp)
        have hpr2 : ∀ p ∈ D2, p.Prime := fun p hp => hPpr p ((hSsub D2 hD2).1 hp)
        rw [← primeFactors_prod_primes D1 hpr1, ← primeFactors_prod_primes D2 hpr2]
        exact congrArg Nat.primeFactors heq
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h1
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hDmax)

/-- Higher prime powers bound: `∑_{j ∈ Icc 1 X, ¬ j.Prime} Λ(j) <= √X * (Nat.log 2 X + 1) * Real.log X`. -/
lemma sum_vonMangoldt_nonprime_le {X : ℕ} (hX : 2 ≤ X) :
    (∑ j ∈ (Finset.Icc 1 X).filter (fun j => ¬ j.Prime), ArithmeticFunction.vonMangoldt j) ≤
      Real.sqrt (X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
  let S := ((Finset.Icc 1 X).filter (fun j => ¬ j.Prime)).filter IsPrimePow
  have hrew : (∑ j ∈ (Finset.Icc 1 X).filter (fun j => ¬ j.Prime), ArithmeticFunction.vonMangoldt j) =
      ∑ j ∈ S, ArithmeticFunction.vonMangoldt j := by
    dsimp only [S]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : IsPrimePow j
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]
  rw [hrew]
  have hsub : S ⊆ (Finset.Icc 1 (Nat.sqrt X) ×ˢ Finset.Icc 2 (Nat.log 2 X + 1)).image (fun pe => pe.1 ^ pe.2) := by
    intro j hj
    obtain ⟨hj1, hpp⟩ := mem_filter.mp hj
    obtain ⟨hjIcc, hnp⟩ := mem_filter.mp hj1
    obtain ⟨p, e, hpr_p, he_pos, rfl⟩ := (isPrimePow_nat_iff j).mp hpp
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      subst he1; rw [pow_one] at hnp; exact hnp hpr_p
    have hp_sq : p * p ≤ X := by
      have : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hpr_p.pos he2
      have hle := this.trans (mem_Icc.mp hjIcc).2
      simpa only [sq] using hle
    have hp_le : p ≤ Nat.sqrt X := Nat.le_sqrt.mpr hp_sq
    have he_le : e ≤ Nat.log 2 X + 1 := by
      have h2e : 2 ^ e ≤ X := (Nat.pow_le_pow_left hpr_p.two_le e).trans (mem_Icc.mp hjIcc).2
      have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2e
      omega
    exact Finset.mem_image.mpr ⟨(p, e), Finset.mem_product.mpr ⟨mem_Icc.mpr ⟨hpr_p.pos, hp_le⟩, mem_Icc.mpr ⟨he2, he_le⟩⟩, rfl⟩
  have hcard : S.card ≤ Nat.sqrt X * (Nat.log 2 X + 1) := by
    calc
      S.card ≤ ((Finset.Icc 1 (Nat.sqrt X) ×ˢ Finset.Icc 2 (Nat.log 2 X + 1)).image (fun pe => pe.1 ^ pe.2)).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (Nat.sqrt X) ×ˢ Finset.Icc 2 (Nat.log 2 X + 1)).card := Finset.card_image_le
      _ = Nat.sqrt X * (Nat.log 2 X) := by
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc,
            show Nat.sqrt X + 1 - 1 = Nat.sqrt X by omega,
            show Nat.log 2 X + 1 + 1 - 2 = Nat.log 2 X by omega]
      _ ≤ Nat.sqrt X * (Nat.log 2 X + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hsqrtR : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le X
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  calc
    (∑ j ∈ S, ArithmeticFunction.vonMangoldt j)
        ≤ ∑ _j ∈ S, Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjIcc := (mem_filter.mp (mem_filter.mp hj).1).1
          exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast (show 0 < j by have := (mem_Icc.mp hjIcc).1; omega))
              (by exact_mod_cast (mem_Icc.mp hjIcc).2))
    _ = (S.card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.sqrt X * (Nat.log 2 X + 1) : ℕ) : ℝ) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlogX_nn
    _ = (Nat.sqrt X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by push_cast; ring
    _ ≤ Real.sqrt (X : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsqrtR (Nat.cast_nonneg _)) hlogX_nn

/-- Bound on `∑_{q ∈ (Ioc z y).filter Prime} ∑_{j ∈ 𝒜, q*q ∣ (n - j^k)} Λ(j)`. -/
lemma sum_sq_dvd_mid_primes_le {k q0 n X z y : ℕ} {𝒜 : Finset ℕ}
    (hk : 1 ≤ k) (hX : 2 ≤ X) (hq0 : k + 1 ≤ q0) (hqz : q0 ≤ z) (hzy : z ≤ y)
    (hXk : ∀ j ≤ X, j ^ k < n)
    (h𝒜 : ∀ j ∈ 𝒜, j ∈ Finset.Icc 1 X ∧ Nat.Coprime j n) :
    (∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
      ∑ j ∈ 𝒜.filter (fun j => q * q ∣ (n - j ^ k)), ArithmeticFunction.vonMangoldt j) ≤
      (k : ℝ) * Real.log (X : ℝ) * ((X : ℝ) / (z : ℝ) + (y : ℝ)) := by
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hinner : ∀ q ∈ (Finset.Ioc z y).filter Nat.Prime,
      (∑ j ∈ 𝒜.filter (fun j => q * q ∣ (n - j ^ k)), ArithmeticFunction.vonMangoldt j) ≤
        (k : ℝ) * Real.log (X : ℝ) * ((X : ℝ) / (q : ℝ) ^ 2 + 1) := by
    intro q hq
    have hqp : q.Prime := (mem_filter.mp hq).2
    have hq_gt_k : k < q := by have := (mem_Ioc.mp (mem_filter.mp hq).1).1; omega
    have hnqk : ¬ q ∣ k := fun h => absurd (Nat.le_of_dvd hk h) (by omega)
    by_cases hqn : q ∣ n
    · have hempty : 𝒜.filter (fun j => q * q ∣ (n - j ^ k)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        obtain ⟨hjA, hq2⟩ := mem_filter.mp hj
        obtain ⟨hjIcc, hcopn⟩ := h𝒜 j hjA
        have hqsub : q ∣ (n - j ^ k) := (dvd_mul_right q q).trans hq2
        have hlt := hXk j (mem_Icc.mp hjIcc).2
        have hqjk : q ∣ j ^ k := (Nat.dvd_add_right hqsub).mp ((Nat.sub_add_cancel hlt.le).symm ▸ hqn)
        have hqj : q ∣ j := hqp.dvd_of_dvd_pow hqjk
        have h1 : q ∣ Nat.gcd j n := Nat.dvd_gcd hqj hqn
        rw [hcopn.gcd_eq_one] at h1
        exact hqp.not_dvd_one h1
      rw [hempty, Finset.sum_empty]
      positivity
    · -- Map each `j` into `R_q × range (X / (q*q) + 1)` via `(j % (q*q), j / (q*q))`
      let Rq := (Finset.range (q * q)).filter (fun a => a ^ k % (q * q) = n % (q * q))
      have hRq_card : Rq.card ≤ k := card_pow_mod_sq_le hk hqp hnqk hqn
      have hcard_j : (𝒜.filter (fun j => q * q ∣ (n - j ^ k))).card ≤ k * (X / (q * q) + 1) := by
        have hinj : (𝒜.filter (fun j => q * q ∣ (n - j ^ k))).card ≤
            (Rq ×ˢ Finset.range (X / (q * q) + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun j => (j % (q * q), j / (q * q))) ?_ ?_
          · intro j hj
            obtain ⟨hjA, hq2⟩ := mem_filter.mp (Finset.mem_coe.mp hj)
            have hjIcc := (h𝒜 j hjA).1
            have hlt := hXk j (mem_Icc.mp hjIcc).2
            have hmod : j ^ k % (q * q) = n % (q * q) := by
              obtain ⟨t, ht⟩ := hq2
              have : n = q * q * t + j ^ k := by omega
              rw [this, Nat.mul_add_mod]
            have hq2pos : 0 < q * q := Nat.mul_pos hqp.pos hqp.pos
            have hmod' : (j % (q * q)) ^ k % (q * q) = n % (q * q) :=
              ((Nat.mod_modEq j (q * q)).pow k).trans hmod
            have hdiv_lt : j / (q * q) < X / (q * q) + 1 :=
              Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hjIcc).2)
            exact Finset.mem_coe.mpr (Finset.mem_product.mpr
              ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt j hq2pos), hmod'⟩, mem_range.mpr hdiv_lt⟩)
          · intro j1 _ j2 _ heq
            have h1 : j1 % (q * q) = j2 % (q * q) := congrArg Prod.fst heq
            have h2 : j1 / (q * q) = j2 / (q * q) := congrArg Prod.snd heq
            have e1 := Nat.div_add_mod j1 (q * q)
            have e2 := Nat.div_add_mod j2 (q * q)
            rw [← e1, ← e2, h1, h2]
        rw [Finset.card_product, Finset.card_range] at hinj
        exact hinj.trans (Nat.mul_le_mul_right _ hRq_card)
      have hdivR : ((X / (q * q) : ℕ) : ℝ) ≤ (X : ℝ) / (q : ℝ) ^ 2 := by
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ 2)]
        have : (X / (q * q)) * (q * q) ≤ X := Nat.div_mul_le_self X (q * q)
        have hR : (((X / (q * q)) * (q * q) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
        simpa only [Nat.cast_mul, sq] using hR
      calc
        (∑ j ∈ 𝒜.filter (fun j => q * q ∣ (n - j ^ k)), ArithmeticFunction.vonMangoldt j)
            ≤ ∑ _j ∈ 𝒜.filter (fun j => q * q ∣ (n - j ^ k)), Real.log (X : ℝ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjIcc := (h𝒜 j (mem_filter.mp hj).1).1
              exact ArithmeticFunction.vonMangoldt_le_log.trans
                (Real.log_le_log (by exact_mod_cast (show 0 < j by have := (mem_Icc.mp hjIcc).1; omega))
                  (by exact_mod_cast (mem_Icc.mp hjIcc).2))
        _ = ((𝒜.filter (fun j => q * q ∣ (n - j ^ k))).card : ℝ) * Real.log (X : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k * (X / (q * q) + 1) : ℕ) : ℝ) * Real.log (X : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_j) hlogX_nn
        _ = (k : ℝ) * Real.log (X : ℝ) * (((X / (q * q) : ℕ) : ℝ) + 1) := by push_cast; ring
        _ ≤ (k : ℝ) * Real.log (X : ℝ) * ((X : ℝ) / (q : ℝ) ^ 2 + 1) := by
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsum1 := (Finset.sum_le_sum hinner).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum1
  have hsq : ∑ q ∈ Finset.Ioc z y, (X : ℝ) / (q : ℝ) ^ 2 ≤ (X : ℝ) / (z : ℝ) := by
    have heq : ∑ q ∈ Finset.Ioc z y, (X : ℝ) / (q : ℝ) ^ 2 = (X : ℝ) * ∑ q ∈ Finset.Ioc z y, 1 / (q : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    rw [heq]
    have h1 := sum_inv_sq_le (by omega : 1 ≤ z) hzy
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg X)
    linarith [show (X : ℝ) * (1 / (z : ℝ)) = (X : ℝ) / (z : ℝ) by ring]
  have hcnt : (∑ _q ∈ Finset.Ioc z y, (1 : ℝ)) ≤ (y : ℝ) := by
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.sub_le y z
  calc
    (∑ q ∈ (Finset.Ioc z y).filter Nat.Prime,
        ∑ j ∈ 𝒜.filter (fun j => q * q ∣ (n - j ^ k)), ArithmeticFunction.vonMangoldt j)
        ≤ (k : ℝ) * Real.log (X : ℝ) * ((∑ q ∈ Finset.Ioc z y, (X : ℝ) / (q : ℝ) ^ 2) +
            ∑ _q ∈ Finset.Ioc z y, (1 : ℝ)) := hsum1
    _ ≤ (k : ℝ) * Real.log (X : ℝ) * ((X : ℝ) / (z : ℝ) + (y : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ### Part 5: Richert weight positivity implies `Omega(m) <= 6 * k` -/

/-- Exact log-factorization identity `∑_{q ∈ m.primeFactors} m.factorization q * log q = log m`. -/
lemma sum_factorization_mul_log {m : ℕ} (hm : 1 ≤ m) :
    (∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * Real.log (q : ℝ)) = Real.log (m : ℝ) := by
  have hprod : ∏ q ∈ m.primeFactors, q ^ (m.factorization q) = m := by
    have h1 := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
    simpa only [Finsupp.prod, Nat.support_factorization] using h1
  have hR : (∏ q ∈ m.primeFactors, ((q : ℝ) ^ (m.factorization q))) = (m : ℝ) := by
    simp_rw [← Nat.cast_pow]
    rw [← Nat.cast_prod]
    exact_mod_cast hprod
  rw [← hR, Real.log_prod (fun q hq => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero))]
  refine Finset.sum_congr rfl fun q _ => (Real.log_pow _ _).symm

/-- If `m = n - j^k` has no prime factors in `(q0, z]`, no `q^2 ∣ m` for `z < q <= y`,
`Omega_{<= q0}(m) <= smallLoss k`, and positive Richert weight `W(m) > 0`,
then `Omega(m) < smallLoss k + 1 / α + log m / L`. -/
lemma omega_lt_of_richert_pos {m k q0 z y : ℕ} {α L : ℝ}
    (hm : 1 ≤ m) (hqz : q0 ≤ z) (hzy : z ≤ y) (hα : 0 < α) (hL : 0 < L)
    (hyL : L < Real.log ((y + 1 : ℕ) : ℝ))
    (hsmall : (∑ q ∈ m.primeFactors.filter (fun q => q ≤ q0), m.factorization q) ≤ smallLoss k)
    (hno_mid : ∀ q ∈ (Finset.Ioc q0 z).filter Nat.Prime, ¬ q ∣ m)
    (hno_sq : ∀ q ∈ (Finset.Ioc z y).filter Nat.Prime, ¬ q * q ∣ m)
    (hW : 0 < 1 - α * ∑ q ∈ (Finset.Ioc z y).filter (fun q => q.Prime ∧ q ∣ m),
        (1 - Real.log (q : ℝ) / L)) :
    ((∑ q ∈ m.primeFactors, m.factorization q : ℕ) : ℝ) <
      (smallLoss k : ℝ) + 1 / α + Real.log (m : ℝ) / L := by
  let S_sm := m.primeFactors.filter (fun q => q ≤ q0)
  let S_mid := m.primeFactors.filter (fun q => z < q ∧ q ≤ y)
  let S_big := m.primeFactors.filter (fun q => y < q)
  have hpart : m.primeFactors = S_sm ∪ (S_mid ∪ S_big) := by
    ext q
    simp only [S_sm, S_mid, S_big, mem_union, mem_filter]
    constructor
    · intro hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqm := Nat.dvd_of_mem_primeFactors hq
      by_cases h1 : q ≤ q0
      · exact Or.inl ⟨hq, h1⟩
      · by_cases h2 : q ≤ z
        · exact absurd hqm (hno_mid q (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, h2⟩, hqp⟩))
        · by_cases h3 : q ≤ y
          · exact Or.inr (Or.inl ⟨hq, by omega, h3⟩)
          · exact Or.inr (Or.inr ⟨hq, by omega⟩)
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hdj1 : Disjoint S_sm (S_mid ∪ S_big) := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have hq1 := (mem_filter.mp h1).2
    rcases mem_union.mp h2 with hm' | hb'
    · have := (mem_filter.mp hm').2; omega
    · have := (mem_filter.mp hb').2; omega
  have hdj2 : Disjoint S_mid S_big := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hsplit_sum : ((∑ q ∈ m.primeFactors, m.factorization q : ℕ) : ℝ) =
      ((∑ q ∈ S_sm, m.factorization q : ℕ) : ℝ) +
      ((∑ q ∈ S_mid, m.factorization q : ℕ) : ℝ) +
      ((∑ q ∈ S_big, m.factorization q : ℕ) : ℝ) := by
    rw [hpart, Finset.sum_union hdj1, Finset.sum_union hdj2]; push_cast; ring
  have hS_mid_eq : S_mid = (Finset.Ioc z y).filter (fun q => q.Prime ∧ q ∣ m) := by
    ext q
    simp only [S_mid, mem_filter, Nat.mem_primeFactors, mem_Ioc]
    constructor
    · rintro ⟨⟨hqp, hqm, _⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, hqp, hqm⟩
    · rintro ⟨⟨h1, h2⟩, hqp, hqm⟩; exact ⟨⟨hqp, hqm, by omega⟩, h1, h2⟩
  -- For `q ∈ S_mid`, `m.factorization q = 1` (since `q ∣ m` and `¬ q * q ∣ m`)
  have hmid_val : ∀ q ∈ S_mid, m.factorization q = 1 := by
    intro q hq
    have hqpf := (mem_filter.mp hq).1
    have hqp := Nat.prime_of_mem_primeFactors hqpf
    have hqm := Nat.dvd_of_mem_primeFactors hqpf
    have hge1 : 1 ≤ m.factorization q :=
      (hqp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hqm)
    have hle1 : m.factorization q ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hq2 : q ^ 2 ∣ m := (hqp.pow_dvd_iff_le_factorization (by omega)).mpr hgt
      rw [sq] at hq2
      have hIoc := (mem_filter.mp hq).2
      exact hno_sq q (mem_filter.mpr ⟨mem_Ioc.mpr hIoc, hqp⟩) hq2
    omega
  have hmid_eq : ((∑ q ∈ S_mid, m.factorization q : ℕ) : ℝ) =
      (∑ q ∈ S_mid, (1 - Real.log (q : ℝ) / L)) +
      (∑ q ∈ S_mid, (m.factorization q : ℝ) * (Real.log (q : ℝ) / L)) := by
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hmid_val q hq]; push_cast; ring
  -- For `q ∈ S_big`, `L < log (y + 1) <= log q`, so `1 <= log q / L`
  have hbig_le : ((∑ q ∈ S_big, m.factorization q : ℕ) : ℝ) ≤
      ∑ q ∈ S_big, (m.factorization q : ℝ) * (Real.log (q : ℝ) / L) := by
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hqy : y + 1 ≤ q := by have := (mem_filter.mp hq).2; omega
    have hlogq : L < Real.log (q : ℝ) :=
      lt_of_lt_of_le hyL (Real.log_le_log (by positivity) (by exact_mod_cast hqy))
    have h1 : (1 : ℝ) ≤ Real.log (q : ℝ) / L := (one_le_div hL).mpr hlogq.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (m.factorization q))
  -- Combine `S_mid` and `S_big` log terms: bounded by `log m / L`
  have hlog_sum : (∑ q ∈ S_mid, (m.factorization q : ℝ) * (Real.log (q : ℝ) / L)) +
      (∑ q ∈ S_big, (m.factorization q : ℝ) * (Real.log (q : ℝ) / L)) ≤
      Real.log (m : ℝ) / L := by
    rw [← Finset.sum_union hdj2]
    have hsub : S_mid ∪ S_big ⊆ m.primeFactors :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h1 : (∑ q ∈ S_mid ∪ S_big, (m.factorization q : ℝ) * (Real.log (q : ℝ) / L)) ≤
        ∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * (Real.log (q : ℝ) / L) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => ?_
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_le)
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hlogq hL.le)
    have h2 : (∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * (Real.log (q : ℝ) / L)) =
        Real.log (m : ℝ) / L := by
      rw [← sum_factorization_mul_log hm, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    linarith
  have hW_lt : (∑ q ∈ S_mid, (1 - Real.log (q : ℝ) / L)) < 1 / α := by
    rw [hS_mid_eq, lt_div_iff₀ hα]
    linarith
  have hsmallR : ((∑ q ∈ S_sm, m.factorization q : ℕ) : ℝ) ≤ (smallLoss k : ℝ) := by
    exact_mod_cast hsmall
  linarith

/-! ### Part 6: Concrete Brun lower/upper sieves and Richert reduction -/


end R32JT

import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicShortIntervalPrimeSum
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIRectangular

/-!
# Tiled `aTileWeight` & Interval `bIdealWeight` `z_*`-Rough Fundamental Lemma

Applies `SieveBoundsCubic.fundamental_lemma_sieve` at the sub-exponential threshold
`zStar D = floor(exp((log D)^(1/4)))` with growing truncation parameter
`r_s = ceil(100 * log(log N)) + 300` to evaluate both:
1. `tile_zstar_sifted_asymptotic`: `harmanSiftSum (3 * N^3 / m) (fun d => aTileWeight a₁ a₂ b₁ b₂ Y (m * d)) (zStar D)`
   via `CubicTypeIRectangular.sum_abs_typeI_aTileWeight_power_saving`.
2. `interval_bIdealWeight_zstar_sifted_asymptotic`: `harmanSiftSum (3 * N^3 / m) (fun d => bIntervalWeight V₁ V₂ N Y (m * d)) (zStar D)`
   via `CubicIdealComparisonBridgeTypeI.typeI_sifted_ideal_count_forall_primes`.
Both achieve `≤ N^2 / (log N)^100` error, easily surviving summation over `R_tile^2 = O((log N)^48)` tiles.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-! ## Section 1: Combinatorial & Analytic Sieve Helpers -/

/-- `S ^ k / k! ≤ (e * S / k) ^ k` for all `S ≥ 0` and `k ≥ 1`. -/
lemma pow_div_factorial_le_stirling {S : ℝ} (hS : 0 ≤ S) {k : ℕ} (hk : 1 ≤ k) :
    S ^ k / ((k.factorial : ℕ) : ℝ) ≤ (Real.exp 1 * S / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hterm : (k : ℝ) ^ k / ((k.factorial : ℕ) : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hle : (k : ℝ) ^ k / ((k.factorial : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / ((i.factorial : ℕ) : ℝ) :=
      Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / ((i.factorial : ℕ) : ℝ))
        (fun i _ => by positivity) hmem
    exact le_trans hle hsum
  have hexp_k : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_k] at hterm
  have hmul := mul_le_mul_of_nonneg_right hterm (pow_nonneg (div_nonneg hS hkpos.le) k)
  have hlhs : (k : ℝ) ^ k / ((k.factorial : ℕ) : ℝ) * (S / (k : ℝ)) ^ k =
      S ^ k / ((k.factorial : ℕ) : ℝ) := by
    rw [div_pow]; field_simp [(pow_pos hkpos k).ne']
  have hrhs : (Real.exp 1) ^ k * (S / (k : ℝ)) ^ k = (Real.exp 1 * S / (k : ℝ)) ^ k := by
    rw [← mul_pow, mul_div_assoc]
  rwa [hlhs, hrhs] at hmul

/-- Elementary bound `# {T ⊆ P : T.card ≤ k} ≤ (P.card + 1) ^ k`. -/
lemma card_powerset_filter_le {α : Type*} [DecidableEq α] (P : Finset α) (k : ℕ) :
    (P.powerset.filter (fun T => T.card ≤ k)).card ≤ (P.card + 1) ^ k := by
  induction k with
  | zero =>
    have hsub : P.powerset.filter (fun T => T.card ≤ 0) ⊆ {∅} := by
      intro T hT
      have h0 : T.card = 0 := Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hT).2
      exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp h0)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | succ m ih =>
    set A := P.powerset.filter (fun T => T.card ≤ m)
    set B := (P ×ˢ A).image (fun p => insert p.1 p.2)
    have hsub : P.powerset.filter (fun T => T.card ≤ m + 1) ⊆ A ∪ B := by
      intro T hT
      have ⟨hTP, hTcard⟩ := Finset.mem_filter.mp hT
      by_cases hm : T.card ≤ m
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hTP, hm⟩)
      · have hne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨a, haT⟩ := hne
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, T.erase a), ?_, Finset.insert_erase haT⟩)
        refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mp hTP haT, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset a T) (Finset.mem_powerset.mp hTP))
        · dsimp only; have := Finset.card_erase_of_mem haT; omega
    calc (P.powerset.filter (fun T => T.card ≤ m + 1)).card
        ≤ (A ∪ B).card := Finset.card_le_card hsub
      _ ≤ A.card + B.card := Finset.card_union_le A B
      _ ≤ A.card + (P ×ˢ A).card := Nat.add_le_add_left Finset.card_image_le _
      _ = (P.card + 1) * A.card := by rw [Finset.card_product]; ring
      _ ≤ (P.card + 1) * (P.card + 1) ^ m := Nat.mul_le_mul_left _ ih
      _ = (P.card + 1) ^ (m + 1) := by rw [pow_succ']

/-- Elementary bound `∑_{m=1}^K (1 / m)^(2/3) ≤ 3 * K^(1/3)`. -/
lemma sum_inv_rpow_two_thirds_Icc_le (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, ((1 : ℝ) / (m : ℝ)) ^ ((2 : ℝ) / 3) ≤ 3 * (K : ℝ) ^ ((1 : ℝ) / 3) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    set a : ℝ := ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
    set b : ℝ := (k : ℝ) ^ ((1 : ℝ) / 3)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos (by exact_mod_cast Nat.succ_pos k) _
    have hb_nn : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg k) _
    have hb_le_a : b ≤ a := Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) (by norm_num)
    have ha3 : a ^ 3 = ((k + 1 : ℕ) : ℝ) := by
      dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hb3 : b ^ 3 = (k : ℝ) := by
      dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have hdiff : a ^ 3 - b ^ 3 = 1 := by rw [ha3, hb3]; push_cast; ring
    have hfac : (a - b) * (a ^ 2 + a * b + b ^ 2) = 1 := by linarith [show (a - b) * (a ^ 2 + a * b + b ^ 2) = a ^ 3 - b ^ 3 by ring]
    have hle3a2 : a ^ 2 + a * b + b ^ 2 ≤ 3 * a ^ 2 := by nlinarith
    have h1_le : 1 ≤ (a - b) * (3 * a ^ 2) := by
      have : (a - b) * (a ^ 2 + a * b + b ^ 2) ≤ (a - b) * (3 * a ^ 2) :=
        mul_le_mul_of_nonneg_left hle3a2 (by linarith)
      linarith
    have hinv_le : 1 / a ^ 2 ≤ 3 * (a - b) := by
      rw [div_le_iff₀ (sq_pos_of_pos ha_pos)]; linarith
    have hterm_eq : ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) = 1 / a ^ 2 := by
      rw [one_div, Real.inv_rpow (Nat.cast_nonneg _), one_div]
      congr 1
      dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    rw [hterm_eq]; linarith

/-- Sub-exponential growth comparison: for any `c > 0` and `C_base ≥ 1`,
    `(C_base * exp((log(3*N^3))^(1/4)))^(2 * (ceil(100 * log(log N)) + 600) + 1) ≤ N^c` eventually. -/
private lemma subexp_sieve_bound_eventually {c C_base : ℝ} (hc : 0 < c) (hCb : 1 ≤ C_base) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let L : ℝ := Real.log (N : ℝ)
      let r_s : ℕ := ⌈100 * Real.log L⌉₊ + 600
      let X : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
      (C_base * Real.exp ((Real.log X) ^ ((1 : ℝ) / 4))) ^ (2 * r_s + 1) ≤ (N : ℝ) ^ c := by
  have hlim : Tendsto (fun u : ℝ => (200 * Real.log u + 1205) * (Real.log C_base + (4 * u) ^ ((1 : ℝ) / 4)) / u)
      atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => Real.log u / u ^ ((1 : ℝ) / 4)) atTop (nhds 0) := by
      have hbase := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hcomp := (hbase.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))).const_mul (4 : ℝ)
      rw [mul_zero] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
      have hupos : 0 < u := by linarith
      dsimp only [Function.comp]
      rw [Real.log_rpow hupos, pow_one, one_mul, add_zero]
      field_simp [(Real.rpow_pos_of_pos hupos _).ne']
    have h2 : Tendsto (fun u : ℝ => (1 : ℝ) / u ^ ((1 : ℝ) / 4)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))
    have h3 : Tendsto (fun u : ℝ => (1 : ℝ) / u ^ ((1 : ℝ) / 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    have hdom : Tendsto (fun u : ℝ => (200 * (Real.log u / u ^ ((1 : ℝ) / 4)) + 1205 * (1 / u ^ ((1 : ℝ) / 4))) *
        (Real.log C_base * (1 / u ^ ((1 : ℝ) / 2)) + 4 * (1 / u ^ ((1 : ℝ) / 2)))) atTop (nhds 0) := by
      have ha := (h1.const_mul 200).add (h2.const_mul 1205)
      have hb := (h3.const_mul (Real.log C_base)).add (h3.const_mul 4)
      simpa using ha.mul hb
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
      have hupos : 0 < u := by linarith
      have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
      have hlC : 0 ≤ Real.log C_base := Real.log_nonneg hCb
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
      have hupos : 0 < u := by linarith
      have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
      have hlC : 0 ≤ Real.log C_base := Real.log_nonneg hCb
      have hu34 : u ^ ((1 : ℝ) / 4) * u ^ ((3 : ℝ) / 4) = u := by
        rw [← Real.rpow_add hupos]; norm_num
      have h4u : (4 * u) ^ ((1 : ℝ) / 4) ≤ 4 * u ^ ((1 : ℝ) / 4) := by
        rw [Real.mul_rpow (by norm_num) hupos.le]
        have h4 : (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ 4 := by
          calc (4 : ℝ) ^ ((1 : ℝ) / 4) ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := Real.rpow_one 4
        exact mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hupos.le _)
      have hrew_l : (200 * Real.log u + 1205) / u ^ ((1 : ℝ) / 4) =
          200 * (Real.log u / u ^ ((1 : ℝ) / 4)) + 1205 * (1 / u ^ ((1 : ℝ) / 4)) := by ring
      have hrew_r : (Real.log C_base + (4 * u) ^ ((1 : ℝ) / 4)) / u ^ ((3 : ℝ) / 4) ≤
          Real.log C_base * (1 / u ^ ((1 : ℝ) / 2)) + 4 * (1 / u ^ ((1 : ℝ) / 2)) := by
        have h1 : Real.log C_base / u ^ ((3 : ℝ) / 4) ≤ Real.log C_base * (1 / u ^ ((1 : ℝ) / 2)) := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left hlC (Real.rpow_pos_of_pos hupos _)
            (Real.rpow_le_rpow_of_exponent_le hu (by norm_num))
        have h2 : (4 * u) ^ ((1 : ℝ) / 4) / u ^ ((3 : ℝ) / 4) ≤ 4 * (1 / u ^ ((1 : ℝ) / 2)) := by
          calc (4 * u) ^ ((1 : ℝ) / 4) / u ^ ((3 : ℝ) / 4)
              ≤ (4 * u ^ ((1 : ℝ) / 4)) / u ^ ((3 : ℝ) / 4) :=
                div_le_div_of_nonneg_right h4u (Real.rpow_nonneg hupos.le _)
            _ = 4 * (1 / u ^ ((1 : ℝ) / 2)) := by
                have heq : u ^ ((3 : ℝ) / 4) = u ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 2) := by
                  rw [← Real.rpow_add hupos]; norm_num
                rw [heq]; field_simp [(Real.rpow_pos_of_pos hupos _).ne']
        have hsp : (Real.log C_base + (4 * u) ^ ((1 : ℝ) / 4)) / u ^ ((3 : ℝ) / 4) =
            Real.log C_base / u ^ ((3 : ℝ) / 4) + (4 * u) ^ ((1 : ℝ) / 4) / u ^ ((3 : ℝ) / 4) := by ring
        linarith
      have hprod_eq : (200 * Real.log u + 1205) * (Real.log C_base + (4 * u) ^ ((1 : ℝ) / 4)) / u =
          ((200 * Real.log u + 1205) / u ^ ((1 : ℝ) / 4)) *
            ((Real.log C_base + (4 * u) ^ ((1 : ℝ) / 4)) / u ^ ((3 : ℝ) / 4)) := by
        rw [div_mul_div_comm, hu34]
      rw [hprod_eq, hrew_l]
      exact mul_le_mul_of_nonneg_left hrew_r (by positivity)
  obtain ⟨u₀, hu₀⟩ := (Metric.tendsto_atTop.mp hlim) c hc
  set N₀ : ℕ := max (⌈Real.exp (max u₀ 16)⌉₊ + 1) 16
  refine ⟨N₀, le_max_right _ _, fun N hN => ?_⟩
  intro L r_s X
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL_ge : max u₀ 16 ≤ L := by
    have h1 : Real.exp (max u₀ 16) ≤ (N : ℝ) := by
      have := Nat.le_ceil (Real.exp (max u₀ 16))
      have h2 : ⌈Real.exp (max u₀ 16)⌉₊ ≤ N := le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hN)
      exact le_trans this (by exact_mod_cast h2)
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hLu₀ : u₀ ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL16 : 16 ≤ L := le_trans (le_max_right _ _) hL_ge
  have hLpos : 0 < L := by linarith
  have hlogX_le : Real.log X ≤ 4 * L := by
    have hX_le : X ≤ (N : ℝ) ^ (4 : ℕ) := by
      dsimp only [X]; push_cast
      have h3N : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
      nlinarith [pow_nonneg hNpos.le 3]
    have hXpos : 0 < X := by dsimp only [X]; positivity
    have := Real.log_le_log hXpos hX_le
    rw [Real.log_pow] at this; push_cast at this; exact this
  have h2r_le : ((2 * r_s + 1 : ℕ) : ℝ) ≤ 200 * Real.log L + 1205 := by
    have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    have hceil : (⌈100 * Real.log L⌉₊ : ℝ) < 100 * Real.log L + 1 := Nat.ceil_lt_add_one (by positivity)
    dsimp only [r_s]; push_cast; linarith
  have hbase_pos : 0 < C_base * Real.exp ((Real.log X) ^ ((1 : ℝ) / 4)) := by positivity
  rw [← Real.exp_log (pow_pos hbase_pos _), Real.rpow_def_of_pos hNpos]
  apply Real.exp_le_exp.mpr
  rw [Real.log_pow, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
  have hN3_ge1 : (1 : ℝ) ≤ X := by
    dsimp only [X]; have : 1 ≤ 3 * N ^ 3 := by have : 1 ≤ N ^ 3 := one_le_pow₀ (by omega); omega
    exact_mod_cast this
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hN3_ge1
  have hrpow_le : (Real.log X) ^ ((1 : ℝ) / 4) ≤ (4 * L) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow hlogX_nn hlogX_le (by norm_num)
  have hu_lt := hu₀ L hLu₀
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    have := Real.log_nonneg (show 1 ≤ L by linarith)
    have := Real.log_nonneg hCb
    positivity)] at hu_lt
  have hmul_le : (200 * Real.log L + 1205) * (Real.log C_base + (4 * L) ^ ((1 : ℝ) / 4)) ≤ c * L :=
    ((div_lt_iff₀ hLpos).mp hu_lt).le
  have h1 : ((2 * r_s + 1 : ℕ) : ℝ) * (Real.log C_base + (Real.log X) ^ ((1 : ℝ) / 4)) ≤
      (200 * Real.log L + 1205) * (Real.log C_base + (4 * L) ^ ((1 : ℝ) / 4)) :=
    mul_le_mul h2r_le (by linarith) (by have := Real.log_nonneg hCb; positivity) (by have := Real.log_nonneg (show 1 ≤ L by linarith); positivity)
  linarith [mul_comm L c]

/-- Truncation factor bound for `fundamental_lemma_sieve` at `zStar D` with `r_s = ceil(100 * log(log N)) + 600`:
    `S_w^(2*r_s + 1) / (2*r_s + 1)! * exp S_w ≤ 1 / (log N)^(110 : ℝ)`. -/
private lemma zstar_sieve_truncation_le :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {D : ℝ}, D ≤ ((3 * N ^ 3 : ℕ) : ℝ) →
      ∀ {S_w : ℝ}, 0 ≤ S_w → S_w ≤ 12 * Real.log (Real.log (N : ℝ)) + 200 →
      let r_s : ℕ := ⌈100 * Real.log (Real.log (N : ℝ))⌉₊ + 600
      S_w ^ (2 * r_s + 1) / (((2 * r_s + 1).factorial : ℕ) : ℝ) * Real.exp S_w ≤
        1 / (Real.log (N : ℝ)) ^ (110 : ℝ) := by
  set N₀ : ℕ := ⌈Real.exp (Real.exp 200)⌉₊ + 16
  refine ⟨N₀, by omega, fun N hN D _ S_w hSw0 hSw_le => ?_⟩
  intro r_s
  have hN16 : 16 ≤ N := by omega
  set L : ℝ := Real.log (N : ℝ)
  have hL_ge : Real.exp 200 ≤ L := by
    have h1 : Real.exp (Real.exp 200) ≤ (N : ℝ) := by
      have := Nat.le_ceil (Real.exp (Real.exp 200))
      have h2 : ⌈Real.exp (Real.exp 200)⌉₊ ≤ N := by omega
      exact le_trans this (by exact_mod_cast h2)
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hlogL_ge : 200 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 200) hL_ge; rwa [Real.log_exp] at this
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL_ge
  have hk_ge : 200 * Real.log L + 1200 ≤ ((2 * r_s + 1 : ℕ) : ℝ) := by
    have hceil : 100 * Real.log L ≤ (⌈100 * Real.log L⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [r_s]; push_cast; linarith
  have hk1 : 1 ≤ 2 * r_s + 1 := by omega
  have hratio : Real.exp 1 * S_w / ((2 * r_s + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [div_le_iff₀ (by exact_mod_cast hk1)]
    have h1 : Real.exp 1 * S_w ≤ 3 * (12 * Real.log L + 200) :=
      mul_le_mul he1 hSw_le hSw0 (by norm_num)
    linarith
  have hstirl := pow_div_factorial_le_stirling hSw0 hk1
  have hhalf_pow : (1 / 2 : ℝ) ^ (2 * r_s + 1) ≤ 1 / L ^ (130 : ℝ) := by
    have hlog2_ge : (13 : ℝ) / 20 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpow_eq : (1 / 2 : ℝ) ^ (2 * r_s + 1) = Real.exp (-(((2 * r_s + 1 : ℕ) : ℝ) * Real.log 2)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Real.exp_neg, mul_comm]
    have hrhs_eq : 1 / L ^ (130 : ℝ) = Real.exp (-(130 * Real.log L)) := by
      rw [one_div, Real.rpow_def_of_pos hLpos, ← Real.exp_neg, mul_comm]
    rw [hpow_eq, hrhs_eq]
    apply Real.exp_le_exp.mpr
    have hmul : (200 * Real.log L + 1200) * ((13 : ℝ) / 20) ≤ ((2 * r_s + 1 : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul hk_ge hlog2_ge (by norm_num) (by linarith)
    linarith
  have hexp_Sw : Real.exp S_w ≤ Real.exp 200 * L ^ (12 : ℝ) := by
    calc Real.exp S_w ≤ Real.exp (12 * Real.log L + 200) := Real.exp_le_exp.mpr hSw_le
      _ = Real.exp 200 * Real.exp (12 * Real.log L) := by rw [Real.exp_add, mul_comm]
      _ = Real.exp 200 * L ^ (12 : ℝ) := by rw [Real.rpow_def_of_pos hLpos, mul_comm (Real.log L)]
  have hexp200_le : Real.exp 200 ≤ L ^ (8 : ℝ) := by
    calc Real.exp 200 ≤ L := hL_ge
      _ = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ (8 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_trans (by linarith [Real.add_one_le_exp (200 : ℝ)]) hL_ge) (by norm_num)
  calc S_w ^ (2 * r_s + 1) / (((2 * r_s + 1).factorial : ℕ) : ℝ) * Real.exp S_w
      ≤ (Real.exp 1 * S_w / ((2 * r_s + 1 : ℕ) : ℝ)) ^ (2 * r_s + 1) * Real.exp S_w :=
        mul_le_mul_of_nonneg_right hstirl (Real.exp_pos _).le
    _ ≤ (1 / 2 : ℝ) ^ (2 * r_s + 1) * Real.exp S_w :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio _) (Real.exp_pos _).le
    _ ≤ (1 / L ^ (130 : ℝ)) * (Real.exp 200 * L ^ (12 : ℝ)) :=
        mul_le_mul hhalf_pow hexp_Sw (Real.exp_pos _).le (by positivity)
    _ ≤ (1 / L ^ (130 : ℝ)) * (L ^ (8 : ℝ) * L ^ (12 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp200_le (by positivity)) (by positivity)
    _ = 1 / L ^ (110 : ℝ) := by
        rw [← Real.rpow_add hLpos, show (8 : ℝ) + 12 = 20 by norm_num, one_div_mul_eq_div,
          show (130 : ℝ) = 110 + 20 by norm_num, Real.rpow_add hLpos]
        field_simp [(Real.rpow_pos_of_pos hLpos 20).ne', (Real.rpow_pos_of_pos hLpos 110).ne']

private lemma sum_typeIDensity_Ico_zStar_le {Y N : ℕ} {D : ℝ}
    (hY : 24 ≤ Y) (hN : 16 ≤ N) (hD_le : D ≤ ((3 * N ^ 3 : ℕ) : ℝ)) (hD16 : 16 ≤ D) :
    ∑ p ∈ (Finset.Ico (Y + 1) (zStar D)).filter Nat.Prime, typeIDensity p ≤
      12 * Real.log (Real.log (N : ℝ)) + 200 := by
  set P := (Finset.Ico (Y + 1) (zStar D)).filter Nat.Prime
  by_cases hP : P = ∅
  · rw [hP, Finset.sum_empty]
    have hL1 : 1 ≤ Real.log (N : ℝ) := by
      have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have := Real.log_le_log (Real.exp_pos 1) (le_trans (by linarith [Real.exp_one_lt_d9]) h16)
      rwa [Real.log_exp] at this
    have := Real.log_nonneg hL1; linarith
  have hne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP
  have hYz : Y + 1 ≤ zStar D := by
    obtain ⟨p, hp⟩ := hne; have := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogD_le : Real.log D ≤ 4 * Real.log (N : ℝ) := by
    have h3N3 : ((3 * N ^ 3 : ℕ) : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := by
      push_cast; have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
      nlinarith [pow_nonneg hNpos.le 3]
    have := Real.log_le_log (by linarith) (le_trans hD_le h3N3)
    rw [Real.log_pow] at this; push_cast at this; exact this
  have hlogz_le : Real.log (zStar D : ℝ) ≤ (4 * Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) := by
    have hz_pos : (0 : ℝ) < (zStar D : ℝ) := by exact_mod_cast (show 0 < zStar D by omega)
    have hz_le : (zStar D : ℝ) ≤ Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)) := Nat.floor_le (Real.exp_pos _).le
    have h1 := Real.log_le_log hz_pos hz_le
    rw [Real.log_exp] at h1
    exact le_trans h1 (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlogD_le (by norm_num))
  have h1 : ∑ p ∈ P, typeIDensity p ≤ 6 * ∑ p ∈ (Finset.Icc 2 (zStar D)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    have hsub : P ⊆ (Finset.Icc 2 (zStar D)).filter Nat.Prime := by
      intro p hp
      have ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
      have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hIco
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi.le⟩, hpr⟩
    calc ∑ p ∈ P, typeIDensity p
        ≤ ∑ p ∈ P, 6 * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum fun p hp => by
          have ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
          have hp5 : 5 ≤ p := by have := (Finset.mem_Ico.mp hIco).1; omega
          have hle := typeIDensity_le_six_div hpr hp5
          linarith [show 6 * ((1 : ℝ) / (p : ℝ)) = 6 / (p : ℝ) by ring]
      _ ≤ ∑ p ∈ (Finset.Icc 2 (zStar D)).filter Nat.Prime, 6 * ((1 : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hmert := sum_inv_prime_Icc_le (U₁ := 2) (U₂ := zStar D) le_rfl (by omega)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_rat : Real.log (Real.log (zStar D : ℝ) / Real.log 2) ≤ (1 / 4) * Real.log (Real.log (N : ℝ)) + 2 := by
    have hlogz_pos : 0 < Real.log (zStar D : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < zStar D by omega))
    have h1 : Real.log (zStar D : ℝ) / Real.log 2 ≤ 2 * (4 * Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) := by
      calc Real.log (zStar D : ℝ) / Real.log 2 ≤ (4 * Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) / (1 / 2) :=
            div_le_div₀ (by positivity) hlogz_le (by norm_num) hlog2_ge
        _ = 2 * (4 * Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) := by ring
    have h2 := Real.log_le_log (div_pos hlogz_pos (by linarith)) h1
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by positivity) _).ne',
      Real.log_rpow (by positivity), Real.log_mul (by norm_num) hLpos.ne'] at h2
    have hlog2_le : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
    have hlog4_le : Real.log 4 ≤ 1.4 := by
      have : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    linarith
  have hinv_log2 : 1 / Real.log 2 ≤ 2 := by
    calc 1 / Real.log 2 ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) hlog2_ge
      _ = 2 := by norm_num
  have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [hcast2] at hmert
  linarith

/-! ## Section 2: Tiled `aTileWeight` `z_*`-Rough Fundamental Lemma -/

set_option maxHeartbeats 800000 in
/-- **Tiled `z_*`-Rough Fundamental Lemma for `aTileWeight`**:
    uniformly over every tile `(a₁, a₂] × (b₁, b₂] ⊆ [1, N]^2`, every `D ∈ [X^(1/3+τ), X^(1/2-τ)]`,
    and every `M_set` of squarefree `m ≤ X / D` coprime to `primorial (zStar D)` with
    `∑ m ∈ M_set, typeIDensity m ≤ (log N)^2`. -/
theorem tile_zstar_sifted_asymptotic {Y : ℕ} (hY : 24 ≤ Y) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 12) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ (a₁ a₂ b₁ b₂ N : ℕ),
      a₁ ≤ a₂ → a₂ ≤ N → b₁ ≤ b₂ → b₂ ≤ N → N₀ ≤ N →
      ∀ {D : ℝ},
        ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3 + τ) ≤ D →
        D ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - τ) →
      ∀ (M_set : Finset ℕ),
        (∀ m ∈ M_set, 1 ≤ m ∧ (m : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) / D ∧ Squarefree m ∧
          Nat.Coprime m (primorial Y) ∧
          ∀ p ∈ (Finset.Ico (Y + 1) (zStar D)).filter Nat.Prime, ¬ p ∣ m) →
        (∑ m ∈ M_set, typeIDensity m) ≤ (Real.log (N : ℝ)) ^ 2 →
        let P := (Finset.Ico (Y + 1) (zStar D)).filter Nat.Prime
        let M_tile : ℝ := coprimeLatticeDensity 1 * (((a₂ - a₁ : ℕ) : ℝ) * ((b₂ - b₁ : ℕ) : ℝ)) *
          (∏ p ∈ primeSet Y, (1 - typeIDensity p))
        ∑ m ∈ M_set,
          |harmanSiftSum (3 * N ^ 3 / m) (fun d => aTileWeight a₁ a₂ b₁ b₂ Y (m * d)) (zStar D) -
            M_tile * typeIDensity m * (∏ p ∈ P, (1 - typeIDensity p))| ≤
          (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (100 : ℝ) := by
  obtain ⟨C_tile, θ, hCtile_pos, hθ_pos, htile⟩ :=
    sum_abs_typeI_aTileWeight_power_saving Y (δ := τ) hτ0 (by linarith)
  obtain ⟨N_tr, hNtr16, htrunc⟩ := zstar_sieve_truncation_le
  obtain ⟨N_sub1, hNsub1_16, hsub1⟩ := subexp_sieve_bound_eventually (c := τ / 2) (C_base := 2) (by positivity) (by norm_num)
  obtain ⟨N_sub2, hNsub2_16, hsub2⟩ := subexp_sieve_bound_eventually (c := θ / 2) (C_base := 2) (by positivity) (by norm_num)
  have hlim_rem : Tendsto (fun N : ℕ => C_tile * (Real.log (N : ℝ)) ^ (100 : ℝ) / (N : ℝ) ^ (θ / 2)) atTop (nhds 0) := by
    have h := (tendsto_log_pow_div_rpow_nat (α := θ / 2) (by positivity) 100).const_mul C_tile
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    have hLnn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  obtain ⟨N_rem, hNrem⟩ := (Metric.tendsto_atTop.mp hlim_rem) (1 / 2) (by norm_num)
  set N_prim : ℕ := ⌈((3 * primorial Y : ℕ) : ℝ) ^ (2 / τ)⌉₊ + 16
  set N_log : ℕ := ⌈Real.exp (100 * (coprimeLatticeDensity 1 + 1))⌉₊ + 16
  set N₀ : ℕ := max (max (max N_tr N_sub1) (max N_sub2 N_rem)) (max N_prim (max N_log 16))
  refine ⟨N₀, le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro a₁ a₂ b₁ b₂ N ha haN hb hbN hN D hDlo hDhi M_set hMset hMsum
  intro P M_tile
  have hN_tr : N_tr ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))
  have hN_s1 : N_sub1 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))
  have hN_s2 : N_sub2 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
  have hN_rm : N_rem ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
  have hN_pr : N_prim ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_lg : N_log ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h3N3_ge1 : (1 : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) := by
    have : 1 ≤ 3 * N ^ 3 := by have : 1 ≤ N ^ 3 := one_le_pow₀ (by omega); omega
    exact_mod_cast this
  set L : ℝ := Real.log (N : ℝ)
  have hL_ge : 100 * (coprimeLatticeDensity 1 + 1) ≤ L := by
    have h1 : Real.exp (100 * (coprimeLatticeDensity 1 + 1)) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp (100 * (coprimeLatticeDensity 1 + 1))⌉₊ ≤ N by omega))
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hLpos : 0 < L := lt_of_lt_of_le (by have := coprimeLatticeDensity_one_pos; positivity) hL_ge
  have hLge1 : 1 ≤ L := by have := coprimeLatticeDensity_one_pos; linarith
  have hD16 : 16 ≤ D := by
    have h1 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    have h2 : (N : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
      have hN3 : (N : ℝ) ^ (3 : ℕ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) := by push_cast; nlinarith [pow_nonneg hNpos.le 3]
      have h := Real.rpow_le_rpow (by positivity) hN3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
        show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h
      exact h
    have h3 : ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3 + τ) :=
      Real.rpow_le_rpow_of_exponent_le h3N3_ge1 (by linarith)
    linarith
  have hD_le_X : D ≤ ((3 * N ^ 3 : ℕ) : ℝ) := by
    refine le_trans hDhi ?_
    calc ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - τ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h3N3_ge1 (by linarith)
      _ = ((3 * N ^ 3 : ℕ) : ℝ) := Real.rpow_one _
  set r_s : ℕ := ⌈100 * Real.log L⌉₊ + 600
  have hMtile_nn : 0 ≤ M_tile := by
    dsimp only [M_tile]
    have h1 := coprimeLatticeDensity_one_pos.le
    have h2 : 0 ≤ ∏ p ∈ primeSet Y, (1 - typeIDensity p) :=
      Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le
    positivity
  have hMtile_le : M_tile ≤ coprimeLatticeDensity 1 * (N : ℝ) ^ 2 := by
    dsimp only [M_tile]
    have hprod1 : ∏ p ∈ primeSet Y, (1 - typeIDensity p) ≤ 1 := by
      have hsub : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∏ p ∈ S, (1 - typeIDensity p) ≤ 1 := by
        intro S; induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert p s hp ih =>
          intro hS; rw [Finset.prod_insert hp]
          have h1 := (one_sub_typeIDensity_pos (hS p (Finset.mem_insert_self p s))).le
          have h2 : 1 - typeIDensity p ≤ 1 := by linarith [typeIDensity_nonneg p]
          have h3 : 0 ≤ ∏ q ∈ s, (1 - typeIDensity q) :=
            Finset.prod_nonneg fun q hq => (one_sub_typeIDensity_pos (hS q (Finset.mem_insert_of_mem hq))).le
          have h4 := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
          nlinarith
      exact hsub (primeSet Y) fun p hp => (Finset.mem_filter.mp hp).2
    have harea : ((a₂ - a₁ : ℕ) : ℝ) * ((b₂ - b₁ : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      have h1 : ((a₂ - a₁ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show a₂ - a₁ ≤ N by omega)
      have h2 : ((b₂ - b₁ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show b₂ - b₁ ≤ N by omega)
      rw [sq]; exact mul_le_mul h1 h2 (Nat.cast_nonneg _) hNpos.le
    calc coprimeLatticeDensity 1 * (((a₂ - a₁ : ℕ) : ℝ) * ((b₂ - b₁ : ℕ) : ℝ)) *
            (∏ p ∈ primeSet Y, (1 - typeIDensity p))
        ≤ coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left harea coprimeLatticeDensity_one_pos.le) hprod1
            (Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le)
            (mul_nonneg coprimeLatticeDensity_one_pos.le (sq_nonneg _))
      _ = coprimeLatticeDensity 1 * (N : ℝ) ^ 2 := mul_one _
  -- Apply `fundamental_lemma_sieve` to each `m ∈ M_set`.
  set S_w : ℝ := ∑ p ∈ P, typeIDensity p
  have hSw_nn : 0 ≤ S_w := Finset.sum_nonneg fun p _ => typeIDensity_nonneg p
  have hSw_le : S_w ≤ 12 * Real.log L + 200 := sum_typeIDensity_Ico_zStar_le hY hN16 hD_le_X hD16
  have htr_fac := htrunc N hN_tr hD_le_X hSw_nn hSw_le
  set Tset := P.powerset.filter (fun T => T.card ≤ 2 * r_s + 1)
  have hm_sieve : ∀ m ∈ M_set,
      |harmanSiftSum (3 * N ^ 3 / m) (fun d => aTileWeight a₁ a₂ b₁ b₂ Y (m * d)) (zStar D) -
        M_tile * typeIDensity m * (∏ p ∈ P, (1 - typeIDensity p))| ≤
      (M_tile * typeIDensity m) * (1 / L ^ (110 : ℝ)) +
      ∑ T ∈ Tset, |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (m * ∏ p ∈ T, p) ∣ n),
          aTileWeight a₁ a₂ b₁ b₂ Y n) - M_tile * typeIDensity (m * ∏ p ∈ T, p)| := by
    intro m hm
    have ⟨hm1, _, hm_sqf, hm_copY, hm_noP⟩ := hMset m hm
    -- Rewrite `harmanSiftSum` on `aTileWeight` via `P`-sifting (since `aTileWeight` vanishes when not coprime to `primorial Y`).
    have hsift_eq : harmanSiftSum (3 * N ^ 3 / m) (fun d => aTileWeight a₁ a₂ b₁ b₂ Y (m * d)) (zStar D) =
        ∑ d ∈ (Finset.Icc 1 (3 * N ^ 3 / m)).filter (fun d => ∀ p ∈ P, ¬ p ∣ d),
          aTileWeight a₁ a₂ b₁ b₂ Y (m * d) := by
      unfold harmanSiftSum
      have hsub : harmanSiftSet (3 * N ^ 3 / m) (zStar D) ⊆
          (Finset.Icc 1 (3 * N ^ 3 / m)).filter (fun d => ∀ p ∈ P, ¬ p ∣ d) := by
        intro d hd
        have ⟨h1, hle, hno⟩ := mem_harmanSiftSet_iff.mp hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, fun p hp => ?_⟩
        have ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
        exact hno p hpr (Finset.mem_Ico.mp hIco).2
      refine Finset.sum_subset hsub fun d hd hnot => ?_
      have ⟨hdIcc, hnoP⟩ := Finset.mem_filter.mp hd
      have ⟨hd1, hdle⟩ := Finset.mem_Icc.mp hdIcc
      -- `d` must have a prime factor `p ≤ Y`, so `aTileWeight ... (m * d) = 0`!
      have hex_p : ∃ p, p.Prime ∧ p ≤ Y ∧ p ∣ d := by
        by_contra hall; push Not at hall
        apply hnot; rw [mem_harmanSiftSet_iff]
        refine ⟨hd1, hdle, fun p hp hpz hpd => ?_⟩
        by_cases hpY : p ≤ Y
        · exact hall p hp hpY hpd
        · exact hnoP p (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hpz⟩, hp⟩) hpd
      obtain ⟨p, hp, hpY, hpd⟩ := hex_p
      unfold aTileWeight
      have hemp : (siftedCubicTile a₁ a₂ b₁ b₂ Y).filter (fun q => q.1 ^ 3 + 2 * q.2 ^ 3 = m * d) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro q hq
        have ⟨hq_s, hq_eq⟩ := Finset.mem_filter.mp hq
        have hcop := (Finset.mem_filter.mp hq_s).2
        have hp_dvd_val : p ∣ q.1 ^ 3 + 2 * q.2 ^ 3 := hq_eq.symm ▸ dvd_mul_of_dvd_right hpd m
        have hp_dvd_prim : p ∣ primorial Y :=
          Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpY⟩, hp⟩)
        exact hp.not_dvd_one (Nat.dvd_gcd hp_dvd_val hp_dvd_prim |> fun h => hcop.gcd_eq_one ▸ h)
      rw [hemp, Finset.card_empty, Nat.cast_zero]
    rw [hsift_eq]
    have hfl := fundamental_lemma_sieve (Finset.Icc 1 (3 * N ^ 3 / m))
      (fun d => aTileWeight a₁ a₂ b₁ b₂ Y (m * d)) (fun d _ => aTileWeight_nonneg _ _ _ _ _ _)
      P (fun p d => p ∣ d) (M_tile * typeIDensity m) (mul_nonneg hMtile_nn (typeIDensity_nonneg m))
      typeIDensity (fun p _ => typeIDensity_nonneg p) r_s
    refine le_trans hfl ?_
    have h1 : M_tile * typeIDensity m * (S_w ^ (2 * r_s + 1) / (((2 * r_s + 1).factorial : ℕ) : ℝ)) *
        Real.exp S_w ≤ M_tile * typeIDensity m * (1 / L ^ (110 : ℝ)) := by
      rw [mul_assoc (M_tile * typeIDensity m)]
      exact mul_le_mul_of_nonneg_left htr_fac (mul_nonneg hMtile_nn (typeIDensity_nonneg m))
    have h2 : ∑ T ∈ Tset, |(∑ d ∈ (Finset.Icc 1 (3 * N ^ 3 / m)).filter (fun d => ∀ p ∈ T, p ∣ d),
          aTileWeight a₁ a₂ b₁ b₂ Y (m * d)) - M_tile * typeIDensity m * ∏ p ∈ T, typeIDensity p| =
        ∑ T ∈ Tset, |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (m * ∏ p ∈ T, p) ∣ n),
          aTileWeight a₁ a₂ b₁ b₂ Y n) - M_tile * typeIDensity (m * ∏ p ∈ T, p)| := by
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTP : T ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (hTP hp)).2
      have hT_pos : 1 ≤ ∏ p ∈ T, p := prod_primes_pos hT_pr
      have hcop_mT : Nat.Coprime m (∏ p ∈ T, p) := by
        refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
        exact ((Nat.Prime.coprime_iff_not_dvd (hT_pr p hp)).mpr (hm_noP p (hTP hp))).symm
      have hdens_eq : typeIDensity m * ∏ p ∈ T, typeIDensity p = typeIDensity (m * ∏ p ∈ T, p) := by
        rw [typeIDensity_mul_of_coprime (by omega) (by omega) hcop_mT, typeIDensity_prod_of_primes hT_pr]
      have hsum_bij : (∑ d ∈ (Finset.Icc 1 (3 * N ^ 3 / m)).filter (fun d => ∀ p ∈ T, p ∣ d),
            aTileWeight a₁ a₂ b₁ b₂ Y (m * d)) =
          ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (m * ∏ p ∈ T, p) ∣ n),
            aTileWeight a₁ a₂ b₁ b₂ Y n := by
        refine Finset.sum_bij (fun d _ => m * d) ?_ ?_ ?_ ?_
        · intro d hd
          have ⟨hdIcc, hTd⟩ := Finset.mem_filter.mp hd
          have ⟨hd1, hdle⟩ := Finset.mem_Icc.mp hdIcc
          have hT_dvd_d : (∏ p ∈ T, p) ∣ d := Finset.prod_primes_dvd d (fun p hp => (hT_pr p hp).prime) hTd
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hd1, ?_⟩,
            mul_dvd_mul_left m hT_dvd_d⟩
          exact le_trans (Nat.mul_le_mul_left m hdle) (Nat.mul_div_le _ _)
        · intro d₁ _ d₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hm1 heq
        · intro n hn
          have ⟨hnIcc, hmT_dvd⟩ := Finset.mem_filter.mp hn
          have ⟨hn1, hnle⟩ := Finset.mem_Icc.mp hnIcc
          rcases hmT_dvd with ⟨k, rfl⟩
          refine ⟨(∏ p ∈ T, p) * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, fun p hp => ?_⟩, by ring⟩
          · by_contra h0; push Not at h0
            have : (∏ p ∈ T, p) * k = 0 := by omega
            have : m * (∏ p ∈ T, p) * k = 0 := by rw [mul_assoc, this, mul_zero]
            omega
          · exact (Nat.le_div_iff_mul_le hm1).mpr (by rw [mul_comm]; linarith [show m * ((∏ p ∈ T, p) * k) = m * (∏ p ∈ T, p) * k by ring])
          · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hp) k
        · intro _ _; rfl
      rw [hsum_bij, mul_assoc, hdens_eq]
    rw [h2]; linarith
  -- Sum over `m ∈ M_set`, swap sums on `T ∈ Tset`, and invoke `htile`!
  calc ∑ m ∈ M_set, |harmanSiftSum (3 * N ^ 3 / m) (fun d => aTileWeight a₁ a₂ b₁ b₂ Y (m * d)) (zStar D) -
          M_tile * typeIDensity m * (∏ p ∈ P, (1 - typeIDensity p))|
      ≤ ∑ m ∈ M_set, ((M_tile * typeIDensity m) * (1 / L ^ (110 : ℝ)) +
          ∑ T ∈ Tset, |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (m * ∏ p ∈ T, p) ∣ n),
            aTileWeight a₁ a₂ b₁ b₂ Y n) - M_tile * typeIDensity (m * ∏ p ∈ T, p)|) :=
        Finset.sum_le_sum hm_sieve
    _ = M_tile * (1 / L ^ (110 : ℝ)) * (∑ m ∈ M_set, typeIDensity m) +
        ∑ T ∈ Tset, ∑ m ∈ M_set,
          |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (m * ∏ p ∈ T, p) ∣ n),
            aTileWeight a₁ a₂ b₁ b₂ Y n) - M_tile * typeIDensity (m * ∏ p ∈ T, p)| := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ (1 / 2) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) + (1 / 2) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) := by
        refine add_le_add ?_ ?_
        · -- Truncation sum: `≤ coprimeLatticeDensity 1 * N^2 * L^(-108) ≤ (1/2) * N^2 / L^(100 : ℝ)`.
          calc M_tile * (1 / L ^ (110 : ℝ)) * (∑ m ∈ M_set, typeIDensity m)
              ≤ (coprimeLatticeDensity 1 * (N : ℝ) ^ 2) * (1 / L ^ (110 : ℝ)) * L ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hMtile_le (by positivity)) hMsum
                  (Finset.sum_nonneg fun m _ => typeIDensity_nonneg m) (by have := coprimeLatticeDensity_one_pos; positivity)
            _ = (coprimeLatticeDensity 1 / L ^ (8 : ℝ)) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) := by
                have hL2 : L ^ (2 : ℕ) = L ^ (2 : ℝ) := (Real.rpow_natCast L 2).symm
                have h110 : L ^ (110 : ℝ) = L ^ (2 : ℝ) * L ^ (8 : ℝ) * L ^ (100 : ℝ) := by
                  rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; norm_num
                rw [hL2, h110]
                field_simp [(Real.rpow_pos_of_pos hLpos 2).ne', (Real.rpow_pos_of_pos hLpos 8).ne', (Real.rpow_pos_of_pos hLpos 100).ne']
            _ ≤ (1 / 2) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [div_le_iff₀ (Real.rpow_pos_of_pos hLpos 8)]
                have hL8 : L ≤ L ^ (8 : ℝ) := by
                  calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
                    _ ≤ L ^ (8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hLge1 (by norm_num)
                linarith [coprimeLatticeDensity_one_pos]
        · -- Type I remainder sum via `htile`!
          have hz_le_exp : (zStar D : ℝ) + 1 ≤ 2 * Real.exp ((Real.log ((3 * N ^ 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)) := by
            have h1 : (zStar D : ℝ) ≤ Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)) := Nat.floor_le (Real.exp_pos _).le
            have h2 : Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)) ≤ Real.exp ((Real.log ((3 * N ^ 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)) :=
              Real.exp_le_exp.mpr (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) hD_le_X) (by norm_num))
            have h3 : (1 : ℝ) ≤ Real.exp ((Real.log ((3 * N ^ 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)) :=
              Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg h3N3_ge1) _)
            linarith
          have hT_card_le : (Tset.card : ℝ) ≤ (N : ℝ) ^ (θ / 2) := by
            have hP_le : P.card ≤ zStar D := le_trans (Finset.card_filter_le _ _) (by simp)
            have h1 : (Tset.card : ℝ) ≤ ((zStar D : ℝ) + 1) ^ (2 * r_s + 1) := by
              have hc := card_powerset_filter_le P (2 * r_s + 1)
              have hle : (P.card + 1) ^ (2 * r_s + 1) ≤ (zStar D + 1) ^ (2 * r_s + 1) :=
                Nat.pow_le_pow_left (by omega) _
              exact_mod_cast (le_trans hc hle)
            exact le_trans h1 (le_trans (pow_le_pow_left₀ (by positivity) hz_le_exp _) (hsub2 N hN_s2))
          have hT_prod_le : ∀ T ∈ Tset, ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (N : ℝ) ^ (τ / 2) := by
            intro T hT
            have ⟨hTP, hTc⟩ := Finset.mem_filter.mp hT
            have h1 : ∏ p ∈ T, p ≤ (zStar D + 1) ^ (2 * r_s + 1) := by
              calc ∏ p ∈ T, p ≤ ∏ _p ∈ T, (zStar D + 1) := Finset.prod_le_prod fun p hp => by
                    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hTP hp)).1).2; omega
                _ = (zStar D + 1) ^ T.card := Finset.prod_const _
                _ ≤ (zStar D + 1) ^ (2 * r_s + 1) := Nat.pow_le_pow_right (by omega) hTc
            exact le_trans (by exact_mod_cast h1) (le_trans (pow_le_pow_left₀ (by positivity) hz_le_exp _) (hsub1 N hN_s1))
          have hD_big_le : ∀ T ∈ Tset,
              let D_big := ⌊((3 * N ^ 3 : ℕ) : ℝ) / D⌋₊ * (∏ p ∈ T, p)
              ((D_big * primorial Y : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 - τ) := by
            intro T hT D_big
            have hX_div_D : ((3 * N ^ 3 : ℕ) : ℝ) / D ≤ 3 * (N : ℝ) ^ (2 - 3 * τ) := by
              have hN3τ : (N : ℝ) ^ (1 + 3 * τ) ≤ D := by
                have hle : (N : ℝ) ^ (3 : ℕ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) := by
                  exact_mod_cast Nat.le_mul_of_pos_left (N ^ 3) (by omega : 0 < 3)
                have h := Real.rpow_le_rpow (by positivity) hle (show (0 : ℝ) ≤ 1 / 3 + τ by positivity)
                rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
                  show ((3 : ℕ) : ℝ) * (1 / 3 + τ) = 1 + 3 * τ by push_cast; ring] at h
                exact le_trans h hDlo
              have hcast : ((3 * N ^ 3 : ℕ) : ℝ) = 3 * (N : ℝ) ^ 3 := by push_cast; rfl
              rw [hcast]
              calc (3 * (N : ℝ) ^ 3) / D ≤ (3 * (N : ℝ) ^ 3) / (N : ℝ) ^ (1 + 3 * τ) :=
                    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hNpos _) hN3τ
                _ = 3 * (N : ℝ) ^ (2 - 3 * τ) := by
                    rw [mul_div_assoc, ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_sub hNpos]
                    congr 2; push_cast; ring
            have h3prim_le : (3 * (primorial Y : ℝ)) ≤ (N : ℝ) ^ (τ / 2) := by
              have h1 : ((3 * primorial Y : ℕ) : ℝ) ^ (2 / τ) ≤ (N : ℝ) :=
                le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈((3 * primorial Y : ℕ) : ℝ) ^ (2 / τ)⌉₊ ≤ N by omega))
              have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ τ / 2 by positivity)
              rw [← Real.rpow_mul (by positivity), show (2 / τ) * (τ / 2) = 1 by field_simp [hτ0.ne'], Real.rpow_one] at h2
              push_cast at h2; exact h2
            have hfl_le : (⌊((3 * N ^ 3 : ℕ) : ℝ) / D⌋₊ : ℝ) ≤ 3 * (N : ℝ) ^ (2 - 3 * τ) :=
              le_trans (Nat.floor_le (by positivity)) hX_div_D
            dsimp only [D_big]; rw [Nat.cast_mul, Nat.cast_mul]
            calc (⌊((3 * N ^ 3 : ℕ) : ℝ) / D⌋₊ : ℝ) * ((∏ p ∈ T, p : ℕ) : ℝ) * (primorial Y : ℝ)
                = ((⌊((3 * N ^ 3 : ℕ) : ℝ) / D⌋₊ : ℝ) * (primorial Y : ℝ)) * ((∏ p ∈ T, p : ℕ) : ℝ) := by ring
              _ ≤ ((3 * (N : ℝ) ^ (2 - 3 * τ)) * (primorial Y : ℝ)) * (N : ℝ) ^ (τ / 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hfl_le (Nat.cast_nonneg _)) (hT_prod_le T hT)
                    (Nat.cast_nonneg _) (by positivity)
              _ = (3 * (primorial Y : ℝ)) * ((N : ℝ) ^ (2 - 3 * τ) * (N : ℝ) ^ (τ / 2)) := by ring
              _ ≤ (N : ℝ) ^ (τ / 2) * ((N : ℝ) ^ (2 - 3 * τ) * (N : ℝ) ^ (τ / 2)) :=
                  mul_le_mul_of_nonneg_right h3prim_le (by positivity)
              _ = (N : ℝ) ^ (2 - 2 * τ) := by
                  rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
              _ ≤ (N : ℝ) ^ (2 - τ) :=
                  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
          have hT_bd : ∀ T ∈ Tset,
              ∑ m ∈ M_set, |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (m * ∏ p ∈ T, p) ∣ n),
                aTileWeight a₁ a₂ b₁ b₂ Y n) - M_tile * typeIDensity (m * ∏ p ∈ T, p)| ≤
              C_tile * (N : ℝ) ^ (2 - θ) := by
            intro T hT
            have hTP : T ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
            have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (hTP hp)).2
            have hT_pos : 1 ≤ ∏ p ∈ T, p := prod_primes_pos hT_pr
            have hT_sqf : Squarefree (∏ p ∈ T, p) := squarefree_prod_of_primes hT_pr
            have hT_copY : Nat.Coprime (∏ p ∈ T, p) (primorial Y) := by
              refine Nat.coprime_prod_left_iff.mpr fun p hp => ?_
              have hp_pr := hT_pr p hp
              have hp_gtY : Y < p := by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hTP hp)).1).1; omega
              rw [Nat.Prime.coprime_iff_not_dvd hp_pr]
              intro hdvd
              obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_finset_prod hp_pr hdvd
              have hq_pr := (Finset.mem_filter.mp hq_mem).2
              have hq_le : q ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).2
              have heq := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hpq
              omega
            by_cases hMe : M_set = ∅
            · rw [hMe, Finset.sum_empty]; positivity
            have hfl_ge1 : 1 ≤ ⌊((3 * N ^ 3 : ℕ) : ℝ) / D⌋₊ := by
              obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr hMe
              have ⟨hm1, hmle, _⟩ := hMset m hm
              exact Nat.le_floor (le_trans (by exact_mod_cast hm1) hmle)
            set D_big := ⌊((3 * N ^ 3 : ℕ) : ℝ) / D⌋₊ * (∏ p ∈ T, p)
            set img := M_set.image (fun m => m * ∏ p ∈ T, p)
            have hinj : ∀ m₁ ∈ M_set, ∀ m₂ ∈ M_set, m₁ * ∏ p ∈ T, p = m₂ * ∏ p ∈ T, p → m₁ = m₂ :=
              fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_right hT_pos heq
            have hsub : img ⊆ (Finset.Icc 1 D_big).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y)) := by
              intro d hd
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
              have ⟨hm1, hmle, hm_sqf, hm_copY, hm_noP⟩ := hMset m hm
              have hcop_mT : Nat.Coprime m (∏ p ∈ T, p) := Nat.coprime_prod_right_iff.mpr fun p hp =>
                ((Nat.Prime.coprime_iff_not_dvd (hT_pr p hp)).mpr (hm_noP p (hTP hp))).symm
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hT_pos,
                Nat.mul_le_mul_right _ (Nat.le_floor hmle)⟩,
                (Nat.squarefree_mul hcop_mT).mpr ⟨hm_sqf, hT_sqf⟩, hm_copY.mul_left hT_copY⟩
            calc ∑ m ∈ M_set, |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (m * ∏ p ∈ T, p) ∣ n),
                    aTileWeight a₁ a₂ b₁ b₂ Y n) - M_tile * typeIDensity (m * ∏ p ∈ T, p)|
                = ∑ d ∈ img, |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
                    aTileWeight a₁ a₂ b₁ b₂ Y n) - M_tile * typeIDensity d| :=
                  (Finset.sum_image (f := fun d => |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
                    aTileWeight a₁ a₂ b₁ b₂ Y n) - M_tile * typeIDensity d|) hinj).symm
              _ ≤ ∑ d ∈ (Finset.Icc 1 D_big).filter (fun d => Squarefree d ∧ Nat.Coprime d (primorial Y)),
                    |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n),
                      aTileWeight a₁ a₂ b₁ b₂ Y n) - M_tile * typeIDensity d| :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
              _ ≤ C_tile * (N : ℝ) ^ (2 - θ) :=
                  htile a₁ a₂ b₁ b₂ N D_big ha haN hb hbN (by omega) (Nat.mul_pos hfl_ge1 hT_pos) (hD_big_le T hT)
          have hrem_lt := hNrem N hN_rm
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hrem_lt
          have hrem_le : C_tile * L ^ (100 : ℝ) / (N : ℝ) ^ (θ / 2) ≤ 1 / 2 := hrem_lt.le
          calc ∑ T ∈ Tset, ∑ m ∈ M_set,
                |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (m * ∏ p ∈ T, p) ∣ n),
                  aTileWeight a₁ a₂ b₁ b₂ Y n) - M_tile * typeIDensity (m * ∏ p ∈ T, p)|
              ≤ ∑ _T ∈ Tset, C_tile * (N : ℝ) ^ (2 - θ) := Finset.sum_le_sum hT_bd
            _ = (Tset.card : ℝ) * (C_tile * (N : ℝ) ^ (2 - θ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (N : ℝ) ^ (θ / 2) * (C_tile * (N : ℝ) ^ (2 - θ)) :=
                mul_le_mul_of_nonneg_right hT_card_le (by positivity)
            _ = (C_tile * L ^ (100 : ℝ) / (N : ℝ) ^ (θ / 2)) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) := by
                have hpow : (N : ℝ) ^ (θ / 2) * (N : ℝ) ^ (2 - θ) = (N : ℝ) ^ 2 / (N : ℝ) ^ (θ / 2) := by
                  rw [← Real.rpow_add hNpos, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hNpos]; congr 1; push_cast; ring
                calc (N : ℝ) ^ (θ / 2) * (C_tile * (N : ℝ) ^ (2 - θ))
                    = C_tile * ((N : ℝ) ^ (θ / 2) * (N : ℝ) ^ (2 - θ)) := by ring
                  _ = C_tile * ((N : ℝ) ^ 2 / (N : ℝ) ^ (θ / 2)) := by rw [hpow]
                  _ = (C_tile * L ^ (100 : ℝ) / (N : ℝ) ^ (θ / 2)) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) := by
                      field_simp [(Real.rpow_pos_of_pos hNpos _).ne', (Real.rpow_pos_of_pos hLpos 100).ne']
            _ ≤ (1 / 2) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) := mul_le_mul_of_nonneg_right hrem_le (by positivity)
    _ = (N : ℝ) ^ 2 / L ^ (100 : ℝ) := by ring

/-! ## Section 3: Interval `bIdealWeight` `z_*`-Rough Fundamental Lemma -/

/-- Interval-restricted `bIdealWeight` on `(V₁, V₂]`. -/
def bIntervalWeight (V₁ V₂ : ℝ) (N Y n : ℕ) : ℝ :=
  if V₁ < (n : ℝ) ∧ (n : ℝ) ≤ V₂ then bIdealWeight N Y n else 0

lemma bIntervalWeight_nonneg (V₁ V₂ : ℝ) (N Y n : ℕ) : 0 ≤ bIntervalWeight V₁ V₂ N Y n := by
  unfold bIntervalWeight; split_ifs; exact bIdealWeight_nonneg N Y n; exact le_rfl

/-- Type I asymptotic for `bIntervalWeight V₁ V₂ N Y` on any sub-interval `(V₁, V₂] ⊆ (0, 3 * N^3]`. -/
theorem typeI_bIntervalWeight_asymptotic (Y : ℕ) :
    ∃ C_b : ℝ, 0 < C_b ∧
      ∀ (N d : ℕ) (V₁ V₂ : ℝ), 1 ≤ N → 0 ≤ V₁ → V₁ ≤ V₂ → V₂ ≤ 3 * (N : ℝ) ^ 3 →
        Squarefree d → Nat.Coprime d (primorial Y) →
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), bIntervalWeight V₁ V₂ N Y n) -
          coprimeLatticeDensity 1 * ((V₂ - V₁) / (3 * (N : ℝ))) *
            (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * idealTypeIDensityMul d| ≤
          C_b * (7 : ℝ) ^ d.primeFactors.card * (N : ℝ) * ((1 : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := typeI_sifted_ideal_count_forall_primes Y
  have hmainY_pos : 0 < idealMainTermConst Y := by
    have h1 := idealCompScale_mul_three_cube (N := 1) le_rfl Y
    have hsc : 0 < idealCompScale 1 Y := by
      unfold idealCompScale
      have h1_p := coprimeLatticeDensity_one_pos
      have h2_p : 0 < ∏ p ∈ primeSet Y, (1 - typeIDensity p) :=
        Finset.prod_pos fun p hp => one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2
      have h3_p : 0 < ∏ p ∈ primeSet Y, idealLocalSurvival p :=
        Finset.prod_pos fun p hp => idealLocalSurvival_pos (Finset.mem_filter.mp hp).2
      have h4_p := gamma0_pos
      positivity
    norm_num at h1; linarith
  refine ⟨2 * C₀ * idealMainTermConst Y, by positivity, fun N d V₁ V₂ hN hV1 hV12 hV2 hd_sqf hd_cop => ?_⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sqf.ne_zero
  have hd_prod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sqf
  have hT : ∀ p ∈ d.primeFactors, p.Prime ∧ Nat.Coprime p (primorial Y) := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, hd_cop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)⟩
  have hndvd : ∀ p ∈ d.primeFactors, ¬ (p ∣ (1 : CubicInt).norm.natAbs) := fun p hp h => by
    rw [CubicInt.norm_one] at h; exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsc_pos : 0 < idealCompScale N Y := by
    have h := idealCompScale_mul_three_cube hN Y
    nlinarith [show 0 < idealMainTermConst Y * (N : ℝ) ^ 2 by positivity, show (0 : ℝ) < 3 * (N : ℝ) ^ 3 by positivity]
  have hsc_eq : idealCompScale N Y = idealMainTermConst Y / (3 * (N : ℝ)) := by
    have h := idealCompScale_mul_three_cube hN Y
    field_simp [hNpos.ne'] at h ⊢; linarith
  have hsc_main : idealCompScale N Y * (gamma0 * (∏ p ∈ primeSet Y, idealLocalSurvival p)) =
      coprimeLatticeDensity 1 * (∏ p ∈ primeSet Y, (1 - typeIDensity p)) / (3 * (N : ℝ)) := by
    unfold idealCompScale
    have hg : gamma0 ≠ 0 := gamma0_pos.ne'
    have hsurv : ∏ p ∈ primeSet Y, idealLocalSurvival p ≠ 0 :=
      (Finset.prod_pos fun p hp => idealLocalSurvival_pos (Finset.mem_filter.mp hp).2).ne'
    field_simp [hg, hsurv, hNpos.ne']
  -- Express the `bIntervalWeight` sum as `idealCompScale N Y * (#(V₂) - #(V₁))`.
  have hcount_V : ∀ V : ℝ, 0 ≤ V → V ≤ 3 * (N : ℝ) ^ 3 →
      (∑ n ∈ ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter (fun n : ℕ => (n : ℝ) ≤ V),
        bIdealWeight N Y n) =
      idealCompScale N Y *
        (((siftedFundDomain V Y).filter
          (fun z => (1 : CubicInt) ∣ z ∧ ∀ p ∈ d.primeFactors, ∃ π ∈ canonPrimesOver p, π ∣ z)).card : ℝ) := by
    intro V hV0 hVle
    unfold bIdealWeight
    rw [← Finset.mul_sum]; congr 1
    have hfib : ((siftedFundDomain V Y).filter (fun z => d ∣ z.norm.natAbs)).card =
        ∑ n ∈ ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter (fun n : ℕ => (n : ℝ) ≤ V),
          ((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs = n)).card := by
      have hmaps : ∀ z ∈ (siftedFundDomain V Y).filter (fun z => d ∣ z.norm.natAbs),
          z.norm.natAbs ∈ ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter (fun n : ℕ => (n : ℝ) ≤ V) := by
        intro z hz
        have ⟨hzs, hdz⟩ := Finset.mem_filter.mp hz
        have ⟨hdom, hzle⟩ := mem_fundDomainFinset.mp (Finset.mem_filter.mp hzs).1
        have hzpos := norm_pos_of_inFundDomain hdom
        have hzabs_pos : 0 < z.norm.natAbs := Int.natAbs_pos.mpr hzpos.ne'
        have hznat : (z.norm.natAbs : ℤ) = z.norm := Int.natAbs_of_nonneg hzpos.le
        have hR : (z.norm.natAbs : ℝ) = (z.norm : ℝ) := by rw [← Int.cast_natCast (R := ℝ), hznat]
        have hleN : (z.norm.natAbs : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) := by push_cast; linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by exact_mod_cast hleN⟩, hdz⟩, by linarith⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun n hn => ?_
      have ⟨hn1, hnV⟩ := Finset.mem_filter.mp hn
      have hdn := (Finset.mem_filter.mp hn1).2
      apply congr_arg Finset.card; ext z
      simp only [Finset.mem_filter, siftedFundDomain, mem_fundDomainFinset]
      constructor
      · rintro ⟨⟨⟨⟨hdom, hzle⟩, hs⟩, _⟩, rfl⟩
        exact ⟨⟨⟨hdom, le_trans hzle hVle⟩, hs⟩, rfl⟩
      · rintro ⟨⟨⟨hdom, _⟩, hs⟩, rfl⟩
        have hznat : (z.norm.natAbs : ℤ) = z.norm := Int.natAbs_of_nonneg (norm_pos_of_inFundDomain hdom).le
        have hR : (z.norm.natAbs : ℝ) = (z.norm : ℝ) := by rw [← Int.cast_natCast (R := ℝ), hznat]
        exact ⟨⟨⟨⟨hdom, by linarith⟩, hs⟩, hdn⟩, rfl⟩
    have hfilt_eq : (siftedFundDomain V Y).filter (fun z => d ∣ z.norm.natAbs) =
        (siftedFundDomain V Y).filter
          (fun z => (1 : CubicInt) ∣ z ∧ ∀ p ∈ d.primeFactors, ∃ π ∈ canonPrimesOver p, π ∣ z) := by
      ext z; simp only [Finset.mem_filter, one_dvd, true_and]
      refine and_congr_right fun hzs => ?_
      have hz_ne : z ≠ 0 := ne_zero_of_inFundDomain (mem_fundDomainFinset.mp (Finset.mem_filter.mp hzs).1).1
      constructor
      · intro hdz p hp
        exact (prime_dvd_norm_natAbs_iff (Nat.prime_of_mem_primeFactors hp) hz_ne).mp
          (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdz)
      · intro hex
        rw [← hd_prod]
        exact Finset.prod_primes_dvd z.norm.natAbs
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
          (fun p hp => (prime_dvd_norm_natAbs_iff (Nat.prime_of_mem_primeFactors hp) hz_ne).mpr (hex p hp))
    rw [← hfilt_eq]; exact_mod_cast hfib.symm
  -- Subtract `V₁` from `V₂`.
  have hsub_sum : (∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n), bIntervalWeight V₁ V₂ N Y n) =
      (∑ n ∈ ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter (fun n : ℕ => (n : ℝ) ≤ V₂), bIdealWeight N Y n) -
      (∑ n ∈ ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter (fun n : ℕ => (n : ℝ) ≤ V₁), bIdealWeight N Y n) := by
    set S0 := (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)
    have hsub : S0.filter (fun n : ℕ => (n : ℝ) ≤ V₁) ⊆ S0.filter (fun n : ℕ => (n : ℝ) ≤ V₂) :=
      fun n hn => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, le_trans (Finset.mem_filter.mp hn).2 hV12⟩
    have hsdiff : (S0.filter (fun n : ℕ => (n : ℝ) ≤ V₂)) \ (S0.filter (fun n : ℕ => (n : ℝ) ≤ V₁)) =
        S0.filter (fun n : ℕ => V₁ < (n : ℝ) ∧ (n : ℝ) ≤ V₂) := by
      ext n; simp only [Finset.mem_sdiff, Finset.mem_filter]; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by by_contra hle; exact h3 ⟨h1, not_lt.mp hle⟩, h2⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3⟩, fun ⟨_, h4⟩ => by linarith⟩
    have h1 := Finset.sum_sdiff hsub (f := bIdealWeight N Y)
    rw [hsdiff] at h1
    unfold bIntervalWeight
    rw [← Finset.sum_filter]
    linarith
  -- Error bound at any `0 ≤ V ≤ 3 * N^3`.
  have hV_bd : ∀ V : ℝ, 0 ≤ V → V ≤ 3 * (N : ℝ) ^ 3 →
      |(∑ n ∈ ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter (fun n : ℕ => (n : ℝ) ≤ V), bIdealWeight N Y n) -
        coprimeLatticeDensity 1 * (V / (3 * (N : ℝ))) * (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * idealTypeIDensityMul d| ≤
      C₀ * idealMainTermConst Y * (7 : ℝ) ^ d.primeFactors.card * (N : ℝ) * ((1 : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3) := by
    intro V hV0 hVle
    rw [hcount_V V hV0 hVle]
    by_cases hVzero : V = 0
    · subst hVzero
      have hemp : siftedFundDomain 0 Y = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
        have ⟨hdom, hle⟩ := mem_fundDomainFinset.mp (Finset.mem_filter.mp hz).1
        have := norm_pos_of_inFundDomain hdom
        have : (0 : ℝ) < (z.norm : ℝ) := by exact_mod_cast this
        linarith
      rw [hemp, Finset.filter_empty, Finset.card_empty]; simp; positivity
    have hVpos : 0 < V := lt_of_le_of_ne hV0 (Ne.symm hVzero)
    have hmain := hC₀ d.primeFactors hT 1 one_ne_zero (by simp [CubicInt.norm_one]) hndvd V hVpos
    simp only [CubicInt.norm_one, Int.natAbs_one, Nat.cast_one, div_one, one_mul, hd_prod] at hmain
    have hrew : idealCompScale N Y *
          (((siftedFundDomain V Y).filter
            (fun z => (1 : CubicInt) ∣ z ∧ ∀ p ∈ d.primeFactors, ∃ π ∈ canonPrimesOver p, π ∣ z)).card : ℝ) -
        coprimeLatticeDensity 1 * (V / (3 * (N : ℝ))) * (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * idealTypeIDensityMul d =
        idealCompScale N Y *
          ((((siftedFundDomain V Y).filter
            (fun z => (1 : CubicInt) ∣ z ∧ ∀ p ∈ d.primeFactors, ∃ π ∈ canonPrimesOver p, π ∣ z)).card : ℝ) -
            gamma0 * V * (∏ p ∈ primeSet Y, idealLocalSurvival p) * idealTypeIDensityMul d) := by
      have hm : idealCompScale N Y * (gamma0 * V * (∏ p ∈ primeSet Y, idealLocalSurvival p) * idealTypeIDensityMul d) =
          coprimeLatticeDensity 1 * (V / (3 * (N : ℝ))) * (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * idealTypeIDensityMul d := by
        calc idealCompScale N Y * (gamma0 * V * (∏ p ∈ primeSet Y, idealLocalSurvival p) * idealTypeIDensityMul d)
            = (idealCompScale N Y * (gamma0 * (∏ p ∈ primeSet Y, idealLocalSurvival p))) * V * idealTypeIDensityMul d := by ring
          _ = (coprimeLatticeDensity 1 * (∏ p ∈ primeSet Y, (1 - typeIDensity p)) / (3 * (N : ℝ))) * V * idealTypeIDensityMul d := by rw [hsc_main]
          _ = coprimeLatticeDensity 1 * (V / (3 * (N : ℝ))) * (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * idealTypeIDensityMul d := by ring
      rw [mul_sub, hm]
    rw [hrew, abs_mul, abs_of_pos hsc_pos]
    have hV23 : (V / (d : ℝ)) ^ ((2 : ℝ) / 3) ≤ 3 * (N : ℝ) ^ 2 * ((1 : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3) := by
      have h1 : (V / (d : ℝ)) ^ ((2 : ℝ) / 3) ≤ (3 * (N : ℝ) ^ 3 / (d : ℝ)) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hVle (Nat.cast_nonneg d)) (by norm_num)
      have h2 : (3 * (N : ℝ) ^ 3 / (d : ℝ)) ^ ((2 : ℝ) / 3) =
          (3 * (N : ℝ) ^ 3) ^ ((2 : ℝ) / 3) * ((1 : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
      have h3 : (3 * (N : ℝ) ^ 3) ^ ((2 : ℝ) / 3) ≤ 3 * (N : ℝ) ^ 2 := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        have hN3 : ((N : ℝ) ^ 3) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul hNpos.le]; norm_num
        have h3p : (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ 3 :=
          le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (2 : ℝ) / 3 ≤ 1)) (by rw [Real.rpow_one])
        rw [hN3]; exact mul_le_mul_of_nonneg_right h3p (sq_nonneg _)
      exact le_trans h1 (h2 ▸ mul_le_mul_of_nonneg_right h3 (by positivity))
    calc idealCompScale N Y * |(((siftedFundDomain V Y).filter _).card : ℝ) -
            gamma0 * V * (∏ p ∈ primeSet Y, idealLocalSurvival p) * idealTypeIDensityMul d|
        ≤ idealCompScale N Y * (C₀ * (7 : ℝ) ^ d.primeFactors.card * (V / (d : ℝ)) ^ ((2 : ℝ) / 3)) := by
          unfold idealTypeIDensityMul; exact mul_le_mul_of_nonneg_left hmain hsc_pos.le
      _ ≤ (idealMainTermConst Y / (3 * (N : ℝ))) *
            (C₀ * (7 : ℝ) ^ d.primeFactors.card * (3 * (N : ℝ) ^ 2 * ((1 : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3))) := by
          rw [hsc_eq]; gcongr
      _ = C₀ * idealMainTermConst Y * (7 : ℝ) ^ d.primeFactors.card * (N : ℝ) * ((1 : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3) := by
          field_simp [hNpos.ne']
  rw [hsub_sum]
  have h1 := hV_bd V₂ (le_trans hV1 hV12) hV2
  have h2 := hV_bd V₁ hV1 (le_trans hV12 hV2)
  set S2 := ∑ n ∈ ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter (fun n : ℕ => (n : ℝ) ≤ V₂), bIdealWeight N Y n
  set S1 := ∑ n ∈ ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter (fun n : ℕ => (n : ℝ) ≤ V₁), bIdealWeight N Y n
  set M2 := coprimeLatticeDensity 1 * (V₂ / (3 * (N : ℝ))) * (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * idealTypeIDensityMul d
  set M1 := coprimeLatticeDensity 1 * (V₁ / (3 * (N : ℝ))) * (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * idealTypeIDensityMul d
  have hMdiff : coprimeLatticeDensity 1 * ((V₂ - V₁) / (3 * (N : ℝ))) *
      (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * idealTypeIDensityMul d = M2 - M1 := by
    dsimp only [M2, M1]; ring
  rw [hMdiff, show (S2 - S1) - (M2 - M1) = (S2 - M2) - (S1 - M1) by ring]
  have htri := abs_sub (S2 - M2) (S1 - M1)
  linarith [show 2 * C₀ * idealMainTermConst Y * (7 : ℝ) ^ d.primeFactors.card * (N : ℝ) * ((1 : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3) =
    C₀ * idealMainTermConst Y * (7 : ℝ) ^ d.primeFactors.card * (N : ℝ) * ((1 : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3) +
    C₀ * idealMainTermConst Y * (7 : ℝ) ^ d.primeFactors.card * (N : ℝ) * ((1 : ℝ) / (d : ℝ)) ^ ((2 : ℝ) / 3) by ring]

set_option maxHeartbeats 800000 in
/-- **Interval `z_*`-Rough Fundamental Lemma for `bIntervalWeight`**:
    uniformly over every interval `(V₁, V₂] ⊆ (0, 3 * N^3]`, every `D ∈ [X^(1/3+τ), X^(1/2-τ)]`,
    and every `M_set` of squarefree `m ≤ X / D` with `m.primeFactors.card ≤ r_max` coprime to
    `primorial (zStar D)` and `∑ m ∈ M_set, idealTypeIDensityMul m ≤ (log N)^2`. -/
theorem interval_bIdealWeight_zstar_sifted_asymptotic {Y : ℕ} (hY : 24 ≤ Y)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 12) (r_max : ℕ) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ (N : ℕ) (V₁ V₂ : ℝ),
      N₀ ≤ N → 0 ≤ V₁ → V₁ ≤ V₂ → V₂ ≤ 3 * (N : ℝ) ^ 3 →
      ∀ {D : ℝ},
        ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3 + τ) ≤ D →
        D ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - τ) →
      ∀ (M_set : Finset ℕ),
        (∀ m ∈ M_set, 1 ≤ m ∧ (m : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) / D ∧ Squarefree m ∧
          m.primeFactors.card ≤ r_max ∧ Nat.Coprime m (primorial Y) ∧
          ∀ p ∈ (Finset.Ico (Y + 1) (zStar D)).filter Nat.Prime, ¬ p ∣ m) →
        (∑ m ∈ M_set, idealTypeIDensityMul m) ≤ (Real.log (N : ℝ)) ^ 2 →
        let P := (Finset.Ico (Y + 1) (zStar D)).filter Nat.Prime
        let M_int : ℝ := coprimeLatticeDensity 1 * ((V₂ - V₁) / (3 * (N : ℝ))) *
          (∏ p ∈ primeSet Y, (1 - typeIDensity p))
        ∑ m ∈ M_set,
          |harmanSiftSum (3 * N ^ 3 / m) (fun d => bIntervalWeight V₁ V₂ N Y (m * d)) (zStar D) -
            M_int * idealTypeIDensityMul m * (∏ p ∈ P, (1 - idealTypeIDensity p))| ≤
          (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (100 : ℝ) := by
  obtain ⟨C_b, hCb_pos, hbInt⟩ := typeI_bIntervalWeight_asymptotic Y
  obtain ⟨N_tr, hNtr16, htrunc⟩ := zstar_sieve_truncation_le
  obtain ⟨N_sub, hNsub16, hsub⟩ := subexp_sieve_bound_eventually (c := 1 / 6) (C_base := 14) (by norm_num) (by norm_num)
  have hlim_rem : Tendsto (fun N : ℕ =>
      (9 * C_b * (7 : ℝ) ^ r_max) * (Real.log (N : ℝ)) ^ (100 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 6)) atTop (nhds 0) := by
    have h := (tendsto_log_pow_div_rpow_nat (α := 1 / 6) (by norm_num) 100).const_mul (9 * C_b * (7 : ℝ) ^ r_max)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with N hN
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  obtain ⟨N_rem, hNrem⟩ := (Metric.tendsto_atTop.mp hlim_rem) (1 / 2) (by norm_num)
  set N_log : ℕ := ⌈Real.exp (100 * (coprimeLatticeDensity 1 + 1))⌉₊ + 16
  set N₀ : ℕ := max (max N_tr N_sub) (max N_rem (max N_log 16))
  refine ⟨N₀, le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro N V₁ V₂ hN hV1 hV12 hV2 D hDlo hDhi M_set hMset hMsum
  intro P M_int
  have hN_tr : N_tr ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN_sb : N_sub ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN_rm : N_rem ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_lg : N_log ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h3N3_ge1 : (1 : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) := by
    have : 1 ≤ 3 * N ^ 3 := by have : 1 ≤ N ^ 3 := one_le_pow₀ (by omega); omega
    exact_mod_cast this
  set L : ℝ := Real.log (N : ℝ)
  have hL_ge : 100 * (coprimeLatticeDensity 1 + 1) ≤ L := by
    have h1 : Real.exp (100 * (coprimeLatticeDensity 1 + 1)) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp (100 * (coprimeLatticeDensity 1 + 1))⌉₊ ≤ N by omega))
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hLpos : 0 < L := lt_of_lt_of_le (by have := coprimeLatticeDensity_one_pos; positivity) hL_ge
  have hLge1 : 1 ≤ L := by have := coprimeLatticeDensity_one_pos; linarith
  have hD16 : 16 ≤ D := by
    have h1 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    have h2 : (N : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
      have hN3 : (N : ℝ) ^ (3 : ℕ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_left (N ^ 3) (by omega : 0 < 3)
      have := Real.rpow_le_rpow (by positivity) hN3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
        show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at this
      exact this
    have h3 : ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3 + τ) :=
      Real.rpow_le_rpow_of_exponent_le h3N3_ge1 (by linarith)
    linarith
  have hD_le_X : D ≤ ((3 * N ^ 3 : ℕ) : ℝ) := le_trans hDhi
    (le_trans (Real.rpow_le_rpow_of_exponent_le h3N3_ge1 (by linarith : (1 : ℝ) / 2 - τ ≤ 1))
      (by rw [Real.rpow_one]))
  set r_s : ℕ := ⌈100 * Real.log L⌉₊ + 600
  have hMint_nn : 0 ≤ M_int := by
    dsimp only [M_int]
    have h1 := coprimeLatticeDensity_one_pos.le
    have h2 : 0 ≤ ∏ p ∈ primeSet Y, (1 - typeIDensity p) :=
      Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le
    have h3 : 0 ≤ (V₂ - V₁) / (3 * (N : ℝ)) := div_nonneg (by linarith) (by positivity)
    positivity
  have hMint_le : M_int ≤ coprimeLatticeDensity 1 * (N : ℝ) ^ 2 := by
    dsimp only [M_int]
    have hprod1 : ∏ p ∈ primeSet Y, (1 - typeIDensity p) ≤ 1 := by
      have hsub : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∏ p ∈ S, (1 - typeIDensity p) ≤ 1 := by
        intro S; induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert p s hp ih =>
          intro hS; rw [Finset.prod_insert hp]
          have h1 := (one_sub_typeIDensity_pos (hS p (Finset.mem_insert_self p s))).le
          have h2 : 1 - typeIDensity p ≤ 1 := by linarith [typeIDensity_nonneg p]
          have h3 : 0 ≤ ∏ q ∈ s, (1 - typeIDensity q) :=
            Finset.prod_nonneg fun q hq => (one_sub_typeIDensity_pos (hS q (Finset.mem_insert_of_mem hq))).le
          have h4 := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
          nlinarith
      exact hsub (primeSet Y) fun p hp => (Finset.mem_filter.mp hp).2
    have hV_le : (V₂ - V₁) / (3 * (N : ℝ)) ≤ (N : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc coprimeLatticeDensity 1 * ((V₂ - V₁) / (3 * (N : ℝ))) * (∏ p ∈ primeSet Y, (1 - typeIDensity p))
        ≤ coprimeLatticeDensity 1 * (N : ℝ) ^ 2 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hV_le coprimeLatticeDensity_one_pos.le) hprod1
            (Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le)
            (mul_nonneg coprimeLatticeDensity_one_pos.le (sq_nonneg _))
      _ = coprimeLatticeDensity 1 * (N : ℝ) ^ 2 := mul_one _
  set S_w : ℝ := ∑ p ∈ P, idealTypeIDensity p
  have hSw_nn : 0 ≤ S_w := Finset.sum_nonneg fun p hp => idealTypeIDensity_nonneg (Finset.mem_filter.mp hp).2
  have hSw_le : S_w ≤ 12 * Real.log L + 200 := by
    by_cases hP : P = ∅
    · dsimp only [S_w]; rw [hP, Finset.sum_empty]
      have := Real.log_nonneg hLge1; linarith
    have hne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP
    have hYz : Y + 1 ≤ zStar D := by obtain ⟨p, hp⟩ := hne; have := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1; omega
    have hsub : P ⊆ (Finset.Icc 5 (zStar D)).filter Nat.Prime := fun p hp => by
      have ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hIco).1; omega, (Finset.mem_Ico.mp hIco).2.le⟩, hpr⟩
    have hlogD_le : Real.log D ≤ 4 * L := by
      have h3N3 : ((3 * N ^ 3 : ℕ) : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := by
        push_cast; have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
        nlinarith [pow_nonneg hNpos.le 3]
      have := Real.log_le_log (by linarith) (le_trans hD_le_X h3N3)
      rw [Real.log_pow] at this; push_cast at this; exact this
    have hlogz_le : Real.log (zStar D : ℝ) ≤ (4 * L) ^ ((1 : ℝ) / 4) := by
      have hz_pos : (0 : ℝ) < (zStar D : ℝ) := by exact_mod_cast (show 0 < zStar D by omega)
      have := Real.log_le_log hz_pos (Nat.floor_le (Real.exp_pos _).le)
      rw [Real.log_exp] at this
      exact le_trans this (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlogD_le (by norm_num))
    have hmert := sum_idealTypeIDensity_Icc_le (U₁ := 5) (U₂ := zStar D) le_rfl (by omega)
    have hlog5_ge : (1 : ℝ) ≤ Real.log 5 := by
      have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ 5 by linarith [Real.exp_one_lt_d9])
      rwa [Real.log_exp] at this
    have hlog_rat : Real.log (Real.log (zStar D : ℝ) / Real.log 5) ≤ (1 / 4) * Real.log L + 1 := by
      have hlogz_pos : 0 < Real.log (zStar D : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < zStar D by omega))
      have hdiv : Real.log (zStar D : ℝ) / Real.log 5 ≤ (4 * L) ^ ((1 : ℝ) / 4) :=
        le_trans (div_le_self hlogz_pos.le hlog5_ge) hlogz_le
      have := Real.log_le_log (div_pos hlogz_pos (by linarith)) hdiv
      rw [Real.log_rpow (by positivity), Real.log_mul (by norm_num) hLpos.ne'] at this
      have hlog4 : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
      linarith
    have hinv5 : 1 / Real.log 5 ≤ 1 := (div_le_one (by linarith)).mpr hlog5_ge
    have hsum_le : S_w ≤ ∑ p ∈ (Finset.Icc 5 (zStar D)).filter Nat.Prime, idealTypeIDensity p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => idealTypeIDensity_nonneg (Finset.mem_filter.mp hp).2
    have hcast5 : ((5 : ℕ) : ℝ) = (5 : ℝ) := by norm_num
    rw [hcast5] at hmert
    have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hLge1
    linarith
  have htr_fac := htrunc N hN_tr hD_le_X hSw_nn hSw_le
  set Tset := P.powerset.filter (fun T => T.card ≤ 2 * r_s + 1)
  have hm_sieve : ∀ m ∈ M_set,
      |harmanSiftSum (3 * N ^ 3 / m) (fun d => bIntervalWeight V₁ V₂ N Y (m * d)) (zStar D) -
        M_int * idealTypeIDensityMul m * (∏ p ∈ P, (1 - idealTypeIDensity p))| ≤
      (M_int * idealTypeIDensityMul m) * (1 / L ^ (110 : ℝ)) +
      ∑ T ∈ Tset, |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (m * ∏ p ∈ T, p) ∣ n),
          bIntervalWeight V₁ V₂ N Y n) - M_int * idealTypeIDensityMul (m * ∏ p ∈ T, p)| := by
    intro m hm
    have ⟨hm1, _, hm_sqf, _, hm_copY, hm_noP⟩ := hMset m hm
    have hid_nn : 0 ≤ idealTypeIDensityMul m :=
      Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
    have hsift_eq : harmanSiftSum (3 * N ^ 3 / m) (fun d => bIntervalWeight V₁ V₂ N Y (m * d)) (zStar D) =
        ∑ d ∈ (Finset.Icc 1 (3 * N ^ 3 / m)).filter (fun d => ∀ p ∈ P, ¬ p ∣ d),
          bIntervalWeight V₁ V₂ N Y (m * d) := by
      unfold harmanSiftSum
      have hsub : harmanSiftSet (3 * N ^ 3 / m) (zStar D) ⊆
          (Finset.Icc 1 (3 * N ^ 3 / m)).filter (fun d => ∀ p ∈ P, ¬ p ∣ d) := by
        intro d hd
        have ⟨h1, hle, hno⟩ := mem_harmanSiftSet_iff.mp hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, fun p hp => ?_⟩
        have ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
        exact hno p hpr (Finset.mem_Ico.mp hIco).2
      refine Finset.sum_subset hsub fun d hd hnot => ?_
      have ⟨hdIcc, hnoP⟩ := Finset.mem_filter.mp hd
      have ⟨hd1, hdle⟩ := Finset.mem_Icc.mp hdIcc
      have hex_p : ∃ p, p.Prime ∧ p ≤ Y ∧ p ∣ d := by
        by_contra hall; push Not at hall
        apply hnot; rw [mem_harmanSiftSet_iff]
        refine ⟨hd1, hdle, fun p hp hpz hpd => ?_⟩
        by_cases hpY : p ≤ Y
        · exact hall p hp hpY hpd
        · exact hnoP p (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hpz⟩, hp⟩) hpd
      obtain ⟨p, hp, hpY, hpd⟩ := hex_p
      unfold bIntervalWeight bIdealWeight
      split_ifs with hI
      · have hemp : (siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs = m * d) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro z hz
          have ⟨hz_s, hz_eq⟩ := Finset.mem_filter.mp hz
          have hcop := (Finset.mem_filter.mp hz_s).2
          have hp_dvd_val : p ∣ z.norm.natAbs := hz_eq.symm ▸ dvd_mul_of_dvd_right hpd m
          have hp_dvd_prim : p ∣ primorial Y :=
            Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpY⟩, hp⟩)
          exact hp.not_dvd_one (Nat.dvd_gcd hp_dvd_val hp_dvd_prim |> fun h => hcop.gcd_eq_one ▸ h)
        rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
      · rfl
    rw [hsift_eq]
    have hfl := fundamental_lemma_sieve (Finset.Icc 1 (3 * N ^ 3 / m))
      (fun d => bIntervalWeight V₁ V₂ N Y (m * d)) (fun d _ => bIntervalWeight_nonneg _ _ _ _ _)
      P (fun p d => p ∣ d) (M_int * idealTypeIDensityMul m) (mul_nonneg hMint_nn hid_nn)
      idealTypeIDensity (fun p hp => idealTypeIDensity_nonneg (Finset.mem_filter.mp hp).2) r_s
    refine le_trans hfl ?_
    have h1 : M_int * idealTypeIDensityMul m * (S_w ^ (2 * r_s + 1) / (((2 * r_s + 1).factorial : ℕ) : ℝ)) *
        Real.exp S_w ≤ M_int * idealTypeIDensityMul m * (1 / L ^ (110 : ℝ)) := by
      rw [mul_assoc (M_int * idealTypeIDensityMul m)]
      exact mul_le_mul_of_nonneg_left htr_fac (mul_nonneg hMint_nn hid_nn)
    have h2 : ∑ T ∈ Tset, |(∑ d ∈ (Finset.Icc 1 (3 * N ^ 3 / m)).filter (fun d => ∀ p ∈ T, p ∣ d),
          bIntervalWeight V₁ V₂ N Y (m * d)) - M_int * idealTypeIDensityMul m * ∏ p ∈ T, idealTypeIDensity p| =
        ∑ T ∈ Tset, |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (m * ∏ p ∈ T, p) ∣ n),
          bIntervalWeight V₁ V₂ N Y n) - M_int * idealTypeIDensityMul (m * ∏ p ∈ T, p)| := by
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTP : T ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (hTP hp)).2
      have hT_pos : 1 ≤ ∏ p ∈ T, p := prod_primes_pos hT_pr
      have hcop_mT : Nat.Coprime m (∏ p ∈ T, p) := Nat.coprime_prod_right_iff.mpr fun p hp =>
        ((Nat.Prime.coprime_iff_not_dvd (hT_pr p hp)).mpr (hm_noP p (hTP hp))).symm
      have hT_pf : (∏ p ∈ T, p).primeFactors = T := by
        ext p; simp only [Nat.mem_primeFactors, ne_eq]
        constructor
        · rintro ⟨hp, hdvd, _⟩
          obtain ⟨q, hqT, hpq⟩ := prime_dvd_finset_prod hp hdvd
          rwa [(Nat.prime_dvd_prime_iff_eq hp (hT_pr q hqT)).mp hpq]
        · intro hpT; exact ⟨hT_pr p hpT, Finset.dvd_prod_of_mem id hpT, by omega⟩
      have hdens_eq : idealTypeIDensityMul m * ∏ p ∈ T, idealTypeIDensity p =
          idealTypeIDensityMul (m * ∏ p ∈ T, p) := by
        unfold idealTypeIDensityMul
        rw [Nat.primeFactors_mul (by omega) (by omega), hT_pf]
        have hdisj : Disjoint m.primeFactors T := by
          rw [Finset.disjoint_left]; intro p hpm hpT
          exact hm_noP p (hTP hpT) (Nat.dvd_of_mem_primeFactors hpm)
        rw [Finset.prod_union hdisj]
      have hsum_bij : (∑ d ∈ (Finset.Icc 1 (3 * N ^ 3 / m)).filter (fun d => ∀ p ∈ T, p ∣ d),
            bIntervalWeight V₁ V₂ N Y (m * d)) =
          ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (m * ∏ p ∈ T, p) ∣ n),
            bIntervalWeight V₁ V₂ N Y n := by
        refine Finset.sum_bij (fun d _ => m * d) ?_ ?_ ?_ ?_
        · intro d hd
          have ⟨hdIcc, hTd⟩ := Finset.mem_filter.mp hd
          have ⟨hd1, hdle⟩ := Finset.mem_Icc.mp hdIcc
          have hT_dvd_d : (∏ p ∈ T, p) ∣ d := Finset.prod_primes_dvd d (fun p hp => (hT_pr p hp).prime) hTd
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hd1,
            le_trans (Nat.mul_le_mul_left m hdle) (Nat.mul_div_le _ _)⟩, mul_dvd_mul_left m hT_dvd_d⟩
        · intro d₁ _ d₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hm1 heq
        · intro n hn
          have ⟨hnIcc, hmT_dvd⟩ := Finset.mem_filter.mp hn
          have ⟨hn1, hnle⟩ := Finset.mem_Icc.mp hnIcc
          rcases hmT_dvd with ⟨k, rfl⟩
          refine ⟨(∏ p ∈ T, p) * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, fun p hp => ?_⟩, by ring⟩
          · by_contra h0; push Not at h0
            have : (∏ p ∈ T, p) * k = 0 := by omega
            have : m * (∏ p ∈ T, p) * k = 0 := by rw [mul_assoc, this, mul_zero]
            omega
          · exact (Nat.le_div_iff_mul_le hm1).mpr (by rw [mul_comm]; linarith [show m * ((∏ p ∈ T, p) * k) = m * (∏ p ∈ T, p) * k by ring])
          · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hp) k
        · intro _ _; rfl
      rw [hsum_bij, mul_assoc, hdens_eq]
    rw [h2]; linarith
  -- Sum over `m ∈ M_set` and bound Type I remainders via `hbInt` + `sum_inv_rpow_two_thirds_Icc_le`!
  calc ∑ m ∈ M_set, |harmanSiftSum (3 * N ^ 3 / m) (fun d => bIntervalWeight V₁ V₂ N Y (m * d)) (zStar D) -
          M_int * idealTypeIDensityMul m * (∏ p ∈ P, (1 - idealTypeIDensity p))|
      ≤ ∑ m ∈ M_set, ((M_int * idealTypeIDensityMul m) * (1 / L ^ (110 : ℝ)) +
          ∑ T ∈ Tset, |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (m * ∏ p ∈ T, p) ∣ n),
            bIntervalWeight V₁ V₂ N Y n) - M_int * idealTypeIDensityMul (m * ∏ p ∈ T, p)|) :=
        Finset.sum_le_sum hm_sieve
    _ = M_int * (1 / L ^ (110 : ℝ)) * (∑ m ∈ M_set, idealTypeIDensityMul m) +
        ∑ T ∈ Tset, ∑ m ∈ M_set,
          |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (m * ∏ p ∈ T, p) ∣ n),
            bIntervalWeight V₁ V₂ N Y n) - M_int * idealTypeIDensityMul (m * ∏ p ∈ T, p)| := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ (1 / 2) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) + (1 / 2) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) := by
        refine add_le_add ?_ ?_
        · calc M_int * (1 / L ^ (110 : ℝ)) * (∑ m ∈ M_set, idealTypeIDensityMul m)
              ≤ (coprimeLatticeDensity 1 * (N : ℝ) ^ 2) * (1 / L ^ (110 : ℝ)) * L ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hMint_le (by positivity)) hMsum
                  (Finset.sum_nonneg fun m _ => Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp))
                  (by have := coprimeLatticeDensity_one_pos; positivity)
            _ = (coprimeLatticeDensity 1 / L ^ (8 : ℝ)) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) := by
                have hL110 : L ^ (110 : ℝ) = L ^ (100 : ℝ) * L ^ (8 : ℝ) * L ^ (2 : ℝ) := by
                  rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; norm_num
                have hL2 : L ^ (2 : ℝ) = L ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                rw [hL110, hL2]
                field_simp [(Real.rpow_pos_of_pos hLpos 100).ne', (Real.rpow_pos_of_pos hLpos 8).ne', hLpos.ne']
            _ ≤ (1 / 2) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [div_le_iff₀ (Real.rpow_pos_of_pos hLpos 8)]
                have hL8 : L ≤ L ^ (8 : ℝ) := by
                  calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
                    _ ≤ L ^ (8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hLge1 (by norm_num)
                linarith [coprimeLatticeDensity_one_pos]
        · -- Remainder sum: for each `T`, `∑ m ∈ M_set ≤ 9 * C_b * 7^(r_max + 2*r_s + 1) * N^(5/3)`.
          set K_m : ℕ := ⌊((3 * N ^ 3 : ℕ) : ℝ) / D⌋₊
          have hKm_le : (K_m : ℝ) ^ ((1 : ℝ) / 3) ≤ 3 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
            have hN_le_D : (N : ℝ) ≤ D := by
              have hN3 : (N : ℝ) ^ (3 : ℕ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_mul_of_pos_left (N ^ 3) (by omega : 0 < 3)
              have h1 := Real.rpow_le_rpow (by positivity) hN3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
              rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
                show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
              exact le_trans h1 (le_trans (Real.rpow_le_rpow_of_exponent_le h3N3_ge1 (by linarith)) hDlo)
            have hK_le : (K_m : ℝ) ≤ 3 * (N : ℝ) ^ 2 := by
              calc (K_m : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) / D := Nat.floor_le (by positivity)
                _ ≤ (3 * (N : ℝ) ^ 3) / (N : ℝ) := by push_cast; exact div_le_div_of_nonneg_left (by positivity) hNpos hN_le_D
                _ = 3 * (N : ℝ) ^ 2 := by field_simp [hNpos.ne']
            calc (K_m : ℝ) ^ ((1 : ℝ) / 3) ≤ (3 * (N : ℝ) ^ 2) ^ ((1 : ℝ) / 3) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg _) hK_le (by norm_num)
              _ = (3 : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((2 : ℝ) / 3) := by
                  rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hNpos.le]
                  norm_num
              _ ≤ 3 * (N : ℝ) ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_right
                  (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (1 : ℝ) / 3 ≤ 1)) (by rw [Real.rpow_one])) (by positivity)
          have hT_bd : ∀ T ∈ Tset,
              ∑ m ∈ M_set, |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (m * ∏ p ∈ T, p) ∣ n),
                bIntervalWeight V₁ V₂ N Y n) - M_int * idealTypeIDensityMul (m * ∏ p ∈ T, p)| ≤
              (9 * C_b * (7 : ℝ) ^ r_max) * (7 : ℝ) ^ (2 * r_s + 1) * (N : ℝ) ^ ((5 : ℝ) / 3) := by
            intro T hT
            have ⟨hTP, hTc⟩ := Finset.mem_filter.mp hT
            have hTP' : T ⊆ P := Finset.mem_powerset.mp hTP
            have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (hTP' hp)).2
            have hT_pos : 1 ≤ ∏ p ∈ T, p := prod_primes_pos hT_pr
            have hT_sqf : Squarefree (∏ p ∈ T, p) := squarefree_prod_of_primes hT_pr
            have hT_copY : Nat.Coprime (∏ p ∈ T, p) (primorial Y) := Nat.coprime_prod_left_iff.mpr fun p hp => by
              have hp_pr := hT_pr p hp
              have hp_gtY : Y < p := by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hTP' hp)).1).1; omega
              rw [Nat.Prime.coprime_iff_not_dvd hp_pr]; intro hdvd
              obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_finset_prod hp_pr hdvd
              have heq := (Nat.prime_dvd_prime_iff_eq hp_pr (Finset.mem_filter.mp hq_mem).2).mp hpq
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).2; omega
            have hT_pf : (∏ p ∈ T, p).primeFactors = T := by
              ext p; simp only [Nat.mem_primeFactors, ne_eq]
              constructor
              · rintro ⟨hp, hdvd, _⟩
                obtain ⟨q, hqT, hpq⟩ := prime_dvd_finset_prod hp hdvd
                rwa [(Nat.prime_dvd_prime_iff_eq hp (hT_pr q hqT)).mp hpq]
              · intro hpT; exact ⟨hT_pr p hpT, Finset.dvd_prod_of_mem id hpT, by omega⟩
            have hpt : ∀ m ∈ M_set,
                |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (m * ∏ p ∈ T, p) ∣ n),
                  bIntervalWeight V₁ V₂ N Y n) - M_int * idealTypeIDensityMul (m * ∏ p ∈ T, p)| ≤
                (C_b * (7 : ℝ) ^ r_max * (7 : ℝ) ^ (2 * r_s + 1) * (N : ℝ)) * ((1 : ℝ) / (m : ℝ)) ^ ((2 : ℝ) / 3) := by
              intro m hm
              have ⟨hm1, _, hm_sqf, hm_card, hm_copY, hm_noP⟩ := hMset m hm
              have hcop_mT : Nat.Coprime m (∏ p ∈ T, p) := Nat.coprime_prod_right_iff.mpr fun p hp =>
                ((Nat.Prime.coprime_iff_not_dvd (hT_pr p hp)).mpr (hm_noP p (hTP' hp))).symm
              have hsqf_mT : Squarefree (m * ∏ p ∈ T, p) := (Nat.squarefree_mul hcop_mT).mpr ⟨hm_sqf, hT_sqf⟩
              have hb := hbInt N (m * ∏ p ∈ T, p) V₁ V₂ (by omega) hV1 hV12 hV2 hsqf_mT (hm_copY.mul_left hT_copY)
              have hcard_le : (m * ∏ p ∈ T, p).primeFactors.card ≤ r_max + (2 * r_s + 1) := by
                rw [Nat.primeFactors_mul (by omega) (by omega), hT_pf]
                exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add hm_card hTc)
              have h7_le : (7 : ℝ) ^ (m * ∏ p ∈ T, p).primeFactors.card ≤ (7 : ℝ) ^ r_max * (7 : ℝ) ^ (2 * r_s + 1) := by
                rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hcard_le
              have hdiv_le : ((1 : ℝ) / ((m * ∏ p ∈ T, p : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) ≤ ((1 : ℝ) / (m : ℝ)) ^ ((2 : ℝ) / 3) := by
                apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
                exact one_div_le_one_div_of_le (by exact_mod_cast hm1) (by exact_mod_cast Nat.le_mul_of_pos_right m hT_pos)
              calc _ ≤ C_b * (7 : ℝ) ^ (m * ∏ p ∈ T, p).primeFactors.card * (N : ℝ) *
                    ((1 : ℝ) / ((m * ∏ p ∈ T, p : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) := hb
                _ ≤ (C_b * ((7 : ℝ) ^ r_max * (7 : ℝ) ^ (2 * r_s + 1)) * (N : ℝ)) * ((1 : ℝ) / (m : ℝ)) ^ ((2 : ℝ) / 3) := by
                    gcongr
                _ = (C_b * (7 : ℝ) ^ r_max * (7 : ℝ) ^ (2 * r_s + 1) * (N : ℝ)) * ((1 : ℝ) / (m : ℝ)) ^ ((2 : ℝ) / 3) := by ring
            have hM_sub : M_set ⊆ Finset.Icc 1 K_m := fun m hm =>
              Finset.mem_Icc.mpr ⟨(hMset m hm).1, Nat.le_floor (hMset m hm).2.1⟩
            calc ∑ m ∈ M_set, _
                ≤ ∑ m ∈ M_set, (C_b * (7 : ℝ) ^ r_max * (7 : ℝ) ^ (2 * r_s + 1) * (N : ℝ)) *
                    ((1 : ℝ) / (m : ℝ)) ^ ((2 : ℝ) / 3) := Finset.sum_le_sum hpt
              _ = (C_b * (7 : ℝ) ^ r_max * (7 : ℝ) ^ (2 * r_s + 1) * (N : ℝ)) *
                    ∑ m ∈ M_set, ((1 : ℝ) / (m : ℝ)) ^ ((2 : ℝ) / 3) := (Finset.mul_sum _ _ _).symm
              _ ≤ (C_b * (7 : ℝ) ^ r_max * (7 : ℝ) ^ (2 * r_s + 1) * (N : ℝ)) * (3 * (K_m : ℝ) ^ ((1 : ℝ) / 3)) :=
                  mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hM_sub fun _ _ _ => by positivity)
                    (sum_inv_rpow_two_thirds_Icc_le K_m)) (by positivity)
              _ ≤ (C_b * (7 : ℝ) ^ r_max * (7 : ℝ) ^ (2 * r_s + 1) * (N : ℝ)) * (9 * (N : ℝ) ^ ((2 : ℝ) / 3)) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = (9 * C_b * (7 : ℝ) ^ r_max) * (7 : ℝ) ^ (2 * r_s + 1) * (N : ℝ) ^ ((5 : ℝ) / 3) := by
                  have hN53 : (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ ((5 : ℝ) / 3) := by
                    calc (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3)
                        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
                      _ = (N : ℝ) ^ ((1 : ℝ) + 2 / 3) := (Real.rpow_add hNpos _ _).symm
                      _ = (N : ℝ) ^ ((5 : ℝ) / 3) := by norm_num
                  calc (C_b * (7 : ℝ) ^ r_max * (7 : ℝ) ^ (2 * r_s + 1) * (N : ℝ)) * (9 * (N : ℝ) ^ ((2 : ℝ) / 3))
                      = (9 * C_b * (7 : ℝ) ^ r_max) * (7 : ℝ) ^ (2 * r_s + 1) * ((N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3)) := by ring
                    _ = (9 * C_b * (7 : ℝ) ^ r_max) * (7 : ℝ) ^ (2 * r_s + 1) * (N : ℝ) ^ ((5 : ℝ) / 3) := by rw [hN53]
          have hT7_le : (Tset.card : ℝ) * (7 : ℝ) ^ (2 * r_s + 1) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
            have hP_le : P.card ≤ zStar D := le_trans (Finset.card_filter_le _ _) (by simp)
            have h1 : (Tset.card : ℝ) ≤ ((zStar D : ℝ) + 1) ^ (2 * r_s + 1) := by
              have hc := card_powerset_filter_le P (2 * r_s + 1)
              exact_mod_cast (le_trans hc (Nat.pow_le_pow_left (by omega) _))
            have hz_le : ((zStar D : ℝ) + 1) * 7 ≤ 14 * Real.exp ((Real.log ((3 * N ^ 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)) := by
              have ha : (zStar D : ℝ) ≤ Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)) := Nat.floor_le (Real.exp_pos _).le
              have hb : Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)) ≤ Real.exp ((Real.log ((3 * N ^ 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)) :=
                Real.exp_le_exp.mpr (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) hD_le_X) (by norm_num))
              have hc : (1 : ℝ) ≤ Real.exp ((Real.log ((3 * N ^ 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)) :=
                Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg h3N3_ge1) _)
              linarith
            calc (Tset.card : ℝ) * (7 : ℝ) ^ (2 * r_s + 1)
                ≤ ((zStar D : ℝ) + 1) ^ (2 * r_s + 1) * (7 : ℝ) ^ (2 * r_s + 1) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = (((zStar D : ℝ) + 1) * 7) ^ (2 * r_s + 1) := (mul_pow _ _ _).symm
              _ ≤ (14 * Real.exp ((Real.log ((3 * N ^ 3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4))) ^ (2 * r_s + 1) :=
                  pow_le_pow_left₀ (by positivity) hz_le _
              _ ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := hsub N hN_sb
          have hrem_lt := hNrem N hN_rm
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hrem_lt
          calc ∑ T ∈ Tset, ∑ m ∈ M_set, _
              ≤ ∑ _T ∈ Tset, (9 * C_b * (7 : ℝ) ^ r_max) * (7 : ℝ) ^ (2 * r_s + 1) * (N : ℝ) ^ ((5 : ℝ) / 3) :=
                Finset.sum_le_sum hT_bd
            _ = (9 * C_b * (7 : ℝ) ^ r_max) * ((Tset.card : ℝ) * (7 : ℝ) ^ (2 * r_s + 1)) * (N : ℝ) ^ ((5 : ℝ) / 3) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ (9 * C_b * (7 : ℝ) ^ r_max) * (N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((5 : ℝ) / 3) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT7_le (by positivity)) (by positivity)
            _ = ((9 * C_b * (7 : ℝ) ^ r_max) * L ^ (100 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 6)) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) := by
                have hpow : (N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((5 : ℝ) / 3) = (N : ℝ) ^ 2 / (N : ℝ) ^ ((1 : ℝ) / 6) := by
                  rw [← Real.rpow_add hNpos, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hNpos]; congr 1; norm_num
                calc (9 * C_b * (7 : ℝ) ^ r_max) * (N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((5 : ℝ) / 3)
                    = (9 * C_b * (7 : ℝ) ^ r_max) * ((N : ℝ) ^ ((1 : ℝ) / 6) * (N : ℝ) ^ ((5 : ℝ) / 3)) := by ring
                  _ = (9 * C_b * (7 : ℝ) ^ r_max) * ((N : ℝ) ^ 2 / (N : ℝ) ^ ((1 : ℝ) / 6)) := by rw [hpow]
                  _ = ((9 * C_b * (7 : ℝ) ^ r_max) * L ^ (100 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 6)) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) := by
                      field_simp [(Real.rpow_pos_of_pos hNpos _).ne', (Real.rpow_pos_of_pos hLpos 100).ne']
            _ ≤ (1 / 2) * ((N : ℝ) ^ 2 / L ^ (100 : ℝ)) := mul_le_mul_of_nonneg_right hrem_lt.le (by positivity)
    _ = (N : ℝ) ^ 2 / L ^ (100 : ℝ) := by ring

end

end HeathBrown2001

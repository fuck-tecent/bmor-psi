import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionCleanDiagFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersion2DPoissonCoreFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS01CRTFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS01CoreFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS01S0FI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS01S1FI

/-!
# Type II Dispersion Off-Diagonal S0 and S1 Main-Term Error Bound (FI 1998)

Exports the pinned theorem `bonf_offdiag_S0_S1_main_error_bound`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-- Elementary polylogarithmic growth domination: for any `c > 0` and `B ≥ 0`,
`(Real.log x) ^ B ≤ x ^ c` for all sufficiently large `x`. -/
private lemma rpow_log_le_rpow_eventually {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → (Real.log x) ^ B ≤ x ^ c := by
  have ht := isLittleO_log_rpow_rpow_atTop B hc
  rw [Asymptotics.isLittleO_iff] at ht
  have hev := ht (show (0 : ℝ) < 1 by norm_num)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨X₁, hX₁⟩
  refine ⟨max 16 (max X₁ 2), le_max_left _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hxX1 : X₁ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hx_pos : 0 < x := by linarith
  have h := hX₁ x hxX1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      abs_of_nonneg (Real.rpow_nonneg hx_pos.le _), one_mul] at h
  exact h

/-- Elementary bound `(P0Clean x : ℝ) ^ (3 * rBonf x) ≤ x ^ c` for any `c > 0` and large `x`. -/
private lemma p0_pow_rbonf_le_rpow {c : ℝ} (hc : 0 < c) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ((P0Clean x : ℝ) ^ (3 * rBonf x)) ≤ x ^ c ∧
      (((bonfSubsets (P0Clean x) (rBonf x)).card : ℝ)) ≤ x ^ c := by
  -- Use `Real.log (Real.log x) ≤ (Real.log x) ^ (1 / 2)` for `x ≥ 16` and `log x ^ (3 / 4) ≤ c * log x / 10000`
  -- Better: directly bound `log ((P0Clean x) ^ (3 * rBonf x)) ≤ 3 * rBonf x * 100 * log (log x) ≤ c * log x`!
  have ht := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 by norm_num)
  rw [Asymptotics.isLittleO_iff] at ht
  have hev := ht (show (0 : ℝ) < c / 200000 by positivity)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨X₂, hX₂⟩
  refine ⟨max 16 (max (Real.exp X₂) (Real.exp 16)), le_max_left _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hlog_ge : 16 ≤ Real.log x := by
    have h1 : Real.exp 16 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    have := Real.log_le_log (Real.exp_pos 16) h1
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log x := by linarith
  have hll_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  have hll_ge1 : 1 ≤ Real.log (Real.log x) := by
    have : Real.exp 1 ≤ Real.log x := (Real.exp_one_lt_d9.le).trans (by linarith)
    have := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  have hlog_geX2 : X₂ ≤ Real.log x := by
    have h1 : Real.exp X₂ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have := Real.log_le_log (Real.exp_pos X₂) h1
    rwa [Real.log_exp] at this
  have hsmall := hX₂ (Real.log x) hlog_geX2
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hll_pos.le _),
      abs_of_nonneg (Real.rpow_nonneg hlog_pos.le _), Real.rpow_one] at hsmall
  have hll2 : (Real.log (Real.log x)) ^ 2 ≤ (c / 200000) * Real.log x := by
    simpa [Real.rpow_two] using hsmall
  have hP0_le : (P0Clean x : ℝ) ≤ (Real.log x) ^ 100 := by
    unfold P0Clean
    have h1 := Nat.floor_le (by positivity : 0 ≤ ((Real.log x) ^ 10) ^ 10)
    linarith [show ((Real.log x) ^ 10) ^ 10 = (Real.log x) ^ 100 by ring]
  have hP0_ge2 : 2 ≤ P0Clean x := by
    unfold P0Clean
    refine Nat.le_floor ?_
    have : (2 : ℝ) ≤ Real.log x := by linarith
    calc (2 : ℝ) ≤ 2 ^ 100 := by norm_num
      _ ≤ (Real.log x) ^ 100 := pow_le_pow_left₀ (by norm_num) this 100
      _ = ((Real.log x) ^ 10) ^ 10 := by ring
  have hP0_pos : (0 : ℝ) < (P0Clean x : ℝ) := by exact_mod_cast (by omega : 0 < P0Clean x)
  have hr_le : (rBonf x : ℝ) ≤ 202 * Real.log (Real.log x) := by
    unfold rBonf
    have h1 : (⌈100 * Real.log (Real.log x)⌉₊ : ℝ) < 100 * Real.log (Real.log x) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    push_cast; linarith
  have hpow_le : ((P0Clean x : ℝ) ^ (3 * rBonf x)) ≤ x ^ c := by
    rw [← Real.exp_log (pow_pos hP0_pos _), Real.log_pow, Real.rpow_def_of_pos hx_pos]
    apply Real.exp_le_exp.mpr
    have hlogP0 : Real.log (P0Clean x : ℝ) ≤ 100 * Real.log (Real.log x) := by
      calc Real.log (P0Clean x : ℝ) ≤ Real.log ((Real.log x) ^ 100) := Real.log_le_log hP0_pos hP0_le
        _ = 100 * Real.log (Real.log x) := by rw [Real.log_pow]; norm_num
    have h3r : ((3 * rBonf x : ℕ) : ℝ) ≤ 606 * Real.log (Real.log x) := by push_cast; linarith
    calc ((3 * rBonf x : ℕ) : ℝ) * Real.log (P0Clean x : ℝ)
        ≤ (606 * Real.log (Real.log x)) * (100 * Real.log (Real.log x)) :=
          mul_le_mul h3r hlogP0 (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P0Clean x))) (by positivity)
      _ = 60600 * (Real.log (Real.log x)) ^ 2 := by ring
      _ ≤ 60600 * ((c / 200000) * Real.log x) := mul_le_mul_of_nonneg_left hll2 (by norm_num)
      _ ≤ Real.log x * c := by
          have hpos : 0 ≤ Real.log x * c := by positivity
          linarith [show 60600 * ((c / 200000) * Real.log x) = (60600 / 200000) * (Real.log x * c) by ring]
  have hcard_le : ((bonfSubsets (P0Clean x) (rBonf x)).card : ℝ) ≤ x ^ c := by
    have hc1 := card_bonfSubsets_le (P₀ := P0Clean x) (r := rBonf x) (by omega)
    have hcR : ((bonfSubsets (P0Clean x) (rBonf x)).card : ℝ) ≤ ((rBonf x + 1 : ℕ) : ℝ) * (P0Clean x : ℝ) ^ rBonf x := by
      exact_mod_cast hc1
    have hr1 : ((rBonf x + 1 : ℕ) : ℝ) ≤ (P0Clean x : ℝ) ^ (2 * rBonf x) := by
      have hr_pos : 1 ≤ rBonf x := by
        unfold rBonf
        have : 1 ≤ ⌈100 * Real.log (Real.log x)⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
          intro h0; have := Nat.le_ceil (100 * Real.log (Real.log x)); rw [h0] at this; simp at this; linarith)
        omega
      have h2r : (rBonf x + 1 : ℝ) ≤ (2 : ℝ) ^ (2 * rBonf x) := by
        have hN : rBonf x + 1 ≤ 2 ^ (2 * rBonf x) := by
          have : rBonf x < 2 ^ rBonf x := Nat.lt_two_pow_self
          have h2 : 2 ^ rBonf x ≤ 2 ^ (2 * rBonf x) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        exact_mod_cast hN
      have hP2 : (2 : ℝ) ^ (2 * rBonf x) ≤ (P0Clean x : ℝ) ^ (2 * rBonf x) :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP0_ge2) _
      push_cast; linarith
    calc ((bonfSubsets (P0Clean x) (rBonf x)).card : ℝ)
        ≤ (P0Clean x : ℝ) ^ (2 * rBonf x) * (P0Clean x : ℝ) ^ rBonf x :=
          hcR.trans (mul_le_mul_of_nonneg_right hr1 (by positivity))
      _ = (P0Clean x : ℝ) ^ (3 * rBonf x) := by rw [← pow_add, show 2 * rBonf x + rBonf x = 3 * rBonf x by ring]
      _ ≤ x ^ c := hpow_le
  exact ⟨hpow_le, hcard_le⟩

/-- Bound `fullModS0 (P0Clean x) k S z₁ z₂ ≤ 8 * 4 ^ k * (P0Clean x) ^ (3 * rBonf x)` whenever
`S ∈ bonfSubsets (P0Clean x) (rBonf x)` and `z₁.norm.toNat, z₂.norm.toNat` each have `≤ rBonf x` prime factors. -/
private lemma fullModS0_le_of_primeFactors_card {P₀ r k : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    (hP₀ : 1 ≤ P₀) {z₁ z₂ : GaussianInt} (hz₁ : 0 < z₁.norm) (hz₂ : 0 < z₂.norm)
    (hpf1 : z₁.norm.toNat.primeFactors.card ≤ r) (hpf2 : z₂.norm.toNat.primeFactors.card ≤ r) :
    (fullModS0 P₀ k S z₁ z₂ : ℝ) ≤ (8 * (4 ^ k : ℝ)) * (P₀ : ℝ) ^ (3 * r) := by
  have hcard_rel : (relPrimesS0 P₀ S z₁ z₂).card ≤ 3 * r := by
    unfold relPrimesS0
    have hS_card : S.card ≤ r := by
      rcases Finset.mem_biUnion.mp hS with ⟨j, hj, hSp⟩
      have h1 : S.card = j := (Finset.mem_powersetCard.mp hSp).2
      have h2 : j < r + 1 := Finset.mem_range.mp hj
      omega
    have h1 : z₁.norm.natAbs = z₁.norm.toNat := by omega
    have h2 : z₂.norm.natAbs = z₂.norm.toNat := by omega
    have hpf_mul : ((z₁.norm.natAbs * z₂.norm.natAbs).primeFactors.filter (fun p => Odd p ∧ p ≤ P₀)).card ≤ 2 * r := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [h1, h2, Nat.primeFactors_mul (by omega) (by omega)]
      exact (Finset.card_union_le _ _).trans (by omega)
    exact (Finset.card_union_le _ _).trans (by omega)
  have hodd_le : oddModS0 P₀ S z₁ z₂ ≤ P₀ ^ (3 * r) := by
    unfold oddModS0
    calc ∏ p ∈ relPrimesS0 P₀ S z₁ z₂, p
        ≤ ∏ _p ∈ relPrimesS0 P₀ S z₁ z₂, P₀ :=
          Finset.prod_le_prod (fun p hp => (relPrimesS0_spec hS hp).2.2)
      _ = P₀ ^ (relPrimesS0 P₀ S z₁ z₂).card := Finset.prod_const P₀
      _ ≤ P₀ ^ (3 * r) := Nat.pow_le_pow_right hP₀ hcard_rel
  unfold fullModS0
  have hN : 8 * 4 ^ k * oddModS0 P₀ S z₁ z₂ ≤ (8 * 4 ^ k) * P₀ ^ (3 * r) :=
    Nat.mul_le_mul_left _ hodd_le
  exact_mod_cast hN

/-- Four-term asymptotic error budget for `bonf_offdiag_S0_S1_main_error_bound`. -/
private lemma bonf_offdiag_final_budget {δ x : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 40)
    (hx_pos : 0 < x) (hx_ge1 : 1 ≤ x) (hlog_ge16 : 16 ≤ Real.log x)
    (hx_d20_ge : (10 ^ 15 : ℝ) ≤ x ^ (δ / 20)) (hlog_bd2 : (Real.log x) ^ 200 ≤ x ^ (δ / 20))
    {D₀ D₁ M₁ : ℕ} (hD₀_ge1 : 1 ≤ D₀) (hD₀₁ : D₀ ≤ D₁) (hD₁2 : D₁ ≤ 2 * D₀)
    (hD₁_le : (D₁ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ)) (hD₁M₁_le : (D₁ : ℝ) * (M₁ : ℝ) ≤ x) :
    let δ_ang : ℝ := 1 / (Real.log x) ^ 44
    let η : ℝ := x ^ (-(δ / 8))
    let E_per_S :=
      4096000 * x ^ (δ / 100) * x ^ (3 * δ / 200) / (η * δ_ang ^ 2 * Real.sqrt (D₀ : ℝ)) +
      32768000 * x ^ (3 * δ / 200) / (η * δ_ang ^ 2) +
      48000000 * x ^ (δ / 100) * x ^ (3 * δ / 200) * Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) /
        (η * δ_ang ^ 2 * (D₀ : ℝ)) +
      768 * x ^ (δ / 100) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))
    81 * (D₁ : ℝ) * (4608 * (Real.log x) ^ 42) * (x ^ (δ / 200) * E_per_S) ≤ Real.sqrt x := by
  intro δ_ang η E_per_S
  have hlog_pos : 0 < Real.log x := by linarith
  have hD₀_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀_ge1
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
  have hinv_ηδ2 : (Real.log x) ^ 42 / (η * δ_ang ^ 2) ≤ x ^ (δ / 8 + δ / 20) := by
    dsimp only [η, δ_ang]
    rw [Real.rpow_neg hx_pos.le, one_div, inv_pow, ← mul_inv, div_inv_eq_mul,
      show (Real.log x) ^ 42 * (x ^ (δ / 8) * ((Real.log x) ^ 44) ^ 2) = x ^ (δ / 8) * (Real.log x) ^ 130 by ring,
      Real.rpow_add hx_pos]
    have h130 : (Real.log x) ^ 130 ≤ (Real.log x) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact mul_le_mul_of_nonneg_left (h130.trans hlog_bd2) (by positivity)
  have hsqx : Real.sqrt x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
  have hP1 : 81 * (D₁ : ℝ) * (4608 * (Real.log x) ^ 42) *
      (x ^ (δ / 200) * (4096000 * x ^ (δ / 100) * x ^ (3 * δ / 200) / (η * δ_ang ^ 2 * Real.sqrt (D₀ : ℝ)))) ≤
      Real.sqrt x / 4 := by
    have hsqD0 : (1 : ℝ) ≤ Real.sqrt (D₀ : ℝ) := by
      rw [Real.le_sqrt zero_le_one hD₀_pos.le]; exact_mod_cast hD₀_ge1
    calc _ = (81 * 4608 * 4096000 : ℝ) * ((D₁ : ℝ) / Real.sqrt (D₀ : ℝ)) *
            (x ^ (δ / 200) * x ^ (δ / 100) * x ^ (3 * δ / 200)) * ((Real.log x) ^ 42 / (η * δ_ang ^ 2)) := by ring
      _ ≤ (10 ^ 15 / 4 : ℝ) * x ^ ((1 : ℝ) / 2 - δ) * x ^ (6 * δ / 200) * x ^ (δ / 8 + δ / 20) := by
          have hc : (81 * 4608 * 4096000 : ℝ) ≤ 10 ^ 15 / 4 := by norm_num
          have hd : (D₁ : ℝ) / Real.sqrt (D₀ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) := (div_le_self hD₁_pos.le hsqD0).trans hD₁_le
          have hx3 : x ^ (δ / 200) * x ^ (δ / 100) * x ^ (3 * δ / 200) = x ^ (6 * δ / 200) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
          rw [hx3]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hc hd (by positivity) (by positivity)) (by positivity))
            hinv_ηδ2 (by positivity) (by positivity)
      _ ≤ (x ^ (δ / 20) / 4) * x ^ ((1 : ℝ) / 2 - δ) * x ^ (6 * δ / 200) * x ^ (δ / 8 + δ / 20) := by
          have h1 : (10 ^ 15 / 4 : ℝ) ≤ x ^ (δ / 20) / 4 := div_le_div_of_nonneg_right hx_d20_ge (by norm_num)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)) (by positivity)
      _ = x ^ ((1 : ℝ) / 2 - δ + δ / 20 + 6 * δ / 200 + (δ / 8 + δ / 20)) / 4 := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
          congr 1
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
          congr 1; ring
      _ ≤ x ^ ((1 : ℝ) / 2) / 4 :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)) (by norm_num)
      _ = Real.sqrt x / 4 := by rw [hsqx]
  have hP2 : 81 * (D₁ : ℝ) * (4608 * (Real.log x) ^ 42) *
      (x ^ (δ / 200) * (32768000 * x ^ (3 * δ / 200) / (η * δ_ang ^ 2))) ≤ Real.sqrt x / 4 := by
    calc _ = (81 * 4608 * 32768000 : ℝ) * (D₁ : ℝ) *
            (x ^ (δ / 200) * x ^ (3 * δ / 200)) * ((Real.log x) ^ 42 / (η * δ_ang ^ 2)) := by ring
      _ ≤ (10 ^ 15 / 4 : ℝ) * x ^ ((1 : ℝ) / 2 - δ) * x ^ (4 * δ / 200) * x ^ (δ / 8 + δ / 20) := by
          have hc : (81 * 4608 * 32768000 : ℝ) ≤ 10 ^ 15 / 4 := by norm_num
          have hx2 : x ^ (δ / 200) * x ^ (3 * δ / 200) = x ^ (4 * δ / 200) := by
            rw [← Real.rpow_add hx_pos]; congr 1; ring
          rw [hx2]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hc hD₁_le hD₁_pos.le (by positivity)) (by positivity))
            hinv_ηδ2 (by positivity) (by positivity)
      _ ≤ (x ^ (δ / 20) / 4) * x ^ ((1 : ℝ) / 2 - δ) * x ^ (4 * δ / 200) * x ^ (δ / 8 + δ / 20) := by
          have h1 : (10 ^ 15 / 4 : ℝ) ≤ x ^ (δ / 20) / 4 := div_le_div_of_nonneg_right hx_d20_ge (by norm_num)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)) (by positivity)
      _ = x ^ ((1 : ℝ) / 2 - δ + δ / 20 + 4 * δ / 200 + (δ / 8 + δ / 20)) / 4 := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
          congr 1
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
          congr 1; ring
      _ ≤ x ^ ((1 : ℝ) / 2) / 4 :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)) (by norm_num)
      _ = Real.sqrt x / 4 := by rw [hsqx]
  have hP3 : 81 * (D₁ : ℝ) * (4608 * (Real.log x) ^ 42) *
      (x ^ (δ / 200) * (48000000 * x ^ (δ / 100) * x ^ (3 * δ / 200) *
        Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) / (η * δ_ang ^ 2 * (D₀ : ℝ)))) ≤ Real.sqrt x / 4 := by
    have hD1D0 : (D₁ : ℝ) / (D₀ : ℝ) ≤ 2 := (div_le_iff₀ hD₀_pos).mpr (by exact_mod_cast hD₁2)
    have hMD_rpow : Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) ≤ x ^ ((1 : ℝ) / 4) := by
      have h1 : (M₁ : ℝ) * (D₀ : ℝ) ≤ x := by
        calc (M₁ : ℝ) * (D₀ : ℝ) = (D₀ : ℝ) * (M₁ : ℝ) := mul_comm _ _
          _ ≤ (D₁ : ℝ) * (M₁ : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hD₀₁) (Nat.cast_nonneg M₁)
          _ ≤ x := hD₁M₁_le
      have h2 : Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) ≤ Real.sqrt (Real.sqrt x) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h1)
      have h3 : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num
      linarith
    calc _ = (81 * 4608 * 48000000 : ℝ) * ((D₁ : ℝ) / (D₀ : ℝ)) * Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) *
            (x ^ (δ / 200) * x ^ (δ / 100) * x ^ (3 * δ / 200)) * ((Real.log x) ^ 42 / (η * δ_ang ^ 2)) := by ring
      _ ≤ (10 ^ 15 / 4 : ℝ) * x ^ ((1 : ℝ) / 4) * x ^ (6 * δ / 200) * x ^ (δ / 8 + δ / 20) := by
          have hc : (81 * 4608 * 48000000 : ℝ) * 2 ≤ 10 ^ 15 / 4 := by norm_num
          have h1 : (81 * 4608 * 48000000 : ℝ) * ((D₁ : ℝ) / (D₀ : ℝ)) ≤ 10 ^ 15 / 4 :=
            (mul_le_mul_of_nonneg_left hD1D0 (by norm_num)).trans hc
          have hx3 : x ^ (δ / 200) * x ^ (δ / 100) * x ^ (3 * δ / 200) = x ^ (6 * δ / 200) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
          rw [hx3]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul h1 hMD_rpow (Real.sqrt_nonneg _) (by positivity)) (by positivity))
            hinv_ηδ2 (by positivity) (by positivity)
      _ ≤ (x ^ (δ / 20) / 4) * x ^ ((1 : ℝ) / 4) * x ^ (6 * δ / 200) * x ^ (δ / 8 + δ / 20) := by
          have h1 : (10 ^ 15 / 4 : ℝ) ≤ x ^ (δ / 20) / 4 := div_le_div_of_nonneg_right hx_d20_ge (by norm_num)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)) (by positivity)
      _ = x ^ ((1 : ℝ) / 4 + δ / 20 + 6 * δ / 200 + (δ / 8 + δ / 20)) / 4 := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
          congr 1
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
          congr 1; ring
      _ ≤ x ^ ((1 : ℝ) / 2) / 4 :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)) (by norm_num)
      _ = Real.sqrt x / 4 := by rw [hsqx]
  have hP4 : 81 * (D₁ : ℝ) * (4608 * (Real.log x) ^ 42) *
      (x ^ (δ / 200) * (768 * x ^ (δ / 100) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)))) ≤ Real.sqrt x / 4 := by
    have hD1_sqrt : (D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) ≤ 2 * Real.sqrt x := by
      rw [Real.sqrt_div (Nat.cast_nonneg M₁)]
      have h1 : (D₁ : ℝ) / Real.sqrt (D₀ : ℝ) ≤ 2 * Real.sqrt (D₁ : ℝ) := by
        have hD12' : Real.sqrt (D₁ : ℝ) ≤ 2 * Real.sqrt (D₀ : ℝ) := by
          have h4 : (D₁ : ℝ) ≤ 4 * (D₀ : ℝ) := by
            have h12 : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
            linarith
          exact (Real.sqrt_le_sqrt h4).trans (by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num])
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hD₀_pos)]
        calc (D₁ : ℝ) = Real.sqrt (D₁ : ℝ) * Real.sqrt (D₁ : ℝ) := (Real.mul_self_sqrt hD₁_pos.le).symm
          _ ≤ Real.sqrt (D₁ : ℝ) * (2 * Real.sqrt (D₀ : ℝ)) := mul_le_mul_of_nonneg_left hD12' (Real.sqrt_nonneg _)
          _ = 2 * Real.sqrt (D₁ : ℝ) * Real.sqrt (D₀ : ℝ) := by ring
      calc (D₁ : ℝ) * (Real.sqrt (M₁ : ℝ) / Real.sqrt (D₀ : ℝ))
          = ((D₁ : ℝ) / Real.sqrt (D₀ : ℝ)) * Real.sqrt (M₁ : ℝ) := by ring
        _ ≤ (2 * Real.sqrt (D₁ : ℝ)) * Real.sqrt (M₁ : ℝ) := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) := by rw [Real.sqrt_mul hD₁_pos.le]; ring
        _ ≤ 2 * Real.sqrt x := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD₁M₁_le) (by norm_num)
    have hlog86 : (Real.log x) ^ 42 / δ_ang ≤ x ^ (δ / 20) := by
      dsimp only [δ_ang]
      rw [one_div, div_inv_eq_mul, show (Real.log x) ^ 42 * (Real.log x) ^ 44 = (Real.log x) ^ 86 by ring]
      exact (pow_le_pow_right₀ (by linarith) (by norm_num : 86 ≤ 200)).trans hlog_bd2
    calc _ = (81 * 4608 * 768 : ℝ) * ((D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) *
            (x ^ (δ / 200) * x ^ (δ / 100) * η * ((Real.log x) ^ 42 / δ_ang)) := by ring
      _ ≤ (10 ^ 15 / 4 : ℝ) * Real.sqrt x * (x ^ (3 * δ / 200) * x ^ (-(δ / 8)) * x ^ (δ / 20)) := by
          have hc : (81 * 4608 * 768 : ℝ) * 2 ≤ 10 ^ 15 / 4 := by norm_num
          have h1 : (81 * 4608 * 768 : ℝ) * ((D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) ≤ (10 ^ 15 / 4 : ℝ) * Real.sqrt x := by
            calc _ ≤ (81 * 4608 * 768 : ℝ) * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hD1_sqrt (by norm_num)
              _ = ((81 * 4608 * 768 : ℝ) * 2) * Real.sqrt x := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
          have h2 : x ^ (δ / 200) * x ^ (δ / 100) * η * ((Real.log x) ^ 42 / δ_ang) ≤
              x ^ (3 * δ / 200) * x ^ (-(δ / 8)) * x ^ (δ / 20) := by
            rw [show x ^ (δ / 200) * x ^ (δ / 100) = x ^ (3 * δ / 200) by rw [← Real.rpow_add hx_pos]; congr 1; ring]
            exact mul_le_mul_of_nonneg_left hlog86 (by positivity)
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ (x ^ (δ / 20) / 4) * Real.sqrt x * (x ^ (3 * δ / 200) * x ^ (-(δ / 8)) * x ^ (δ / 20)) := by
          have h1 : (10 ^ 15 / 4 : ℝ) ≤ x ^ (δ / 20) / 4 := div_le_div_of_nonneg_right hx_d20_ge (by norm_num)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) (by positivity)
      _ = (Real.sqrt x / 4) * x ^ (δ / 20 + 3 * δ / 200 + -(δ / 8) + δ / 20) := by
          rw [show (x ^ (δ / 20) / 4) * Real.sqrt x * (x ^ (3 * δ / 200) * x ^ (-(δ / 8)) * x ^ (δ / 20)) =
              (Real.sqrt x / 4) * (x ^ (δ / 20) * x ^ (3 * δ / 200) * x ^ (-(δ / 8)) * x ^ (δ / 20)) by ring,
            ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      _ ≤ (Real.sqrt x / 4) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.rpow_zero x]
          exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
      _ = Real.sqrt x / 4 := mul_one _
  dsimp only [E_per_S]
  linarith [hP1, hP2, hP3, hP4,
    show 81 * (D₁ : ℝ) * (4608 * (Real.log x) ^ 42) * (x ^ (δ / 200) *
      (4096000 * x ^ (δ / 100) * x ^ (3 * δ / 200) / (η * δ_ang ^ 2 * Real.sqrt (D₀ : ℝ)) +
       32768000 * x ^ (3 * δ / 200) / (η * δ_ang ^ 2) +
       48000000 * x ^ (δ / 100) * x ^ (3 * δ / 200) * Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) /
         (η * δ_ang ^ 2 * (D₀ : ℝ)) +
       768 * x ^ (δ / 100) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)))) =
      81 * (D₁ : ℝ) * (4608 * (Real.log x) ^ 42) *
        (x ^ (δ / 200) * (4096000 * x ^ (δ / 100) * x ^ (3 * δ / 200) / (η * δ_ang ^ 2 * Real.sqrt (D₀ : ℝ)))) +
      81 * (D₁ : ℝ) * (4608 * (Real.log x) ^ 42) *
        (x ^ (δ / 200) * (32768000 * x ^ (3 * δ / 200) / (η * δ_ang ^ 2))) +
      81 * (D₁ : ℝ) * (4608 * (Real.log x) ^ 42) *
        (x ^ (δ / 200) * (48000000 * x ^ (δ / 100) * x ^ (3 * δ / 200) *
          Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) / (η * δ_ang ^ 2 * (D₀ : ℝ)))) +
      81 * (D₁ : ℝ) * (4608 * (Real.log x) ^ 42) *
        (x ^ (δ / 200) * (768 * x ^ (δ / 100) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)))) by ring]

/-- Verify `Q ≤ R`, `Q ≤ t_rad`, `Q ≤ B_max` from the `Q ≤ x ^ (3 * δ / 200)` modulus bound. -/
private lemma bonf_offdiag_Q_small {δ x Q_real : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 40)
    (hx_pos : 0 < x) (hx_ge1 : 1 ≤ x) (hlog_ge16 : 16 ≤ Real.log x)
    (hx_d200_ge : (1000 : ℝ) ≤ x ^ (δ / 200)) (hlog_bd1 : (Real.log x) ^ 50 ≤ x ^ (δ / 200))
    {D₀ D₁ M₀ M₁ k : ℕ} (hD₀_ge1 : 1 ≤ D₀) (hM₀₁ : M₀ ≤ M₁)
    (hD₁_le : (D₁ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ))
    (hDM_lo : x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ))
    (hM₀_ge_rpow : x ^ ((1 : ℝ) / 2 + δ) / (4 * (Real.log x) ^ 8) ≤ (M₀ : ℝ))
    (h4k_le' : (4 ^ k : ℝ) ≤ x ^ (δ / 100))
    {z₁ : GaussianInt} (hz₁ : z₁ ∈ gBoxAll D₀ D₁)
    (hQ : Q_real ≤ x ^ (3 * δ / 200)) :
    Q_real ≤ Real.sqrt (2 * (M₁ : ℝ)) ∧
    Q_real ≤ Real.sqrt (2 * (M₁ : ℝ) / (z₁.norm : ℝ)) ∧
    Q_real ≤ Real.sqrt (Real.sqrt (2 * (M₁ : ℝ) * (z₁.norm : ℝ)) / (4 ^ k : ℝ)) := by
  have hz1_lo : (D₀ : ℝ) ≤ (z₁.norm : ℝ) := by exact_mod_cast (mem_gBoxAll_iff.mp hz₁).2.2.1
  have hz1_hi : (z₁.norm : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast (mem_gBoxAll_iff.mp hz₁).2.2.2
  have hz1_pos : (0 : ℝ) < (z₁.norm : ℝ) := lt_of_lt_of_le (by exact_mod_cast hD₀_ge1) hz1_lo
  have hM1_ge : (M₀ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₀₁
  have hlog8 : 4 * (Real.log x) ^ 8 ≤ x ^ (δ / 100) := by
    have h8 : (Real.log x) ^ 8 ≤ (Real.log x) ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : (4 : ℝ) ≤ x ^ (δ / 200) := by linarith
    calc 4 * (Real.log x) ^ 8 ≤ x ^ (δ / 200) * x ^ (δ / 200) :=
          mul_le_mul h4 (h8.trans hlog_bd1) (by positivity) (by positivity)
      _ = x ^ (δ / 100) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
  have hM1_rpow : x ^ ((1 : ℝ) / 2 + δ - δ / 100) ≤ (M₁ : ℝ) := by
    rw [Real.rpow_sub hx_pos]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog8).trans (hM₀_ge_rpow.trans hM1_ge)
  have h2M_over_N : x ^ (2 * δ - δ / 100) ≤ 2 * (M₁ : ℝ) / (z₁.norm : ℝ) := by
    have h1 : (M₁ : ℝ) / (z₁.norm : ℝ) ≥ x ^ ((1 : ℝ) / 2 + δ - δ / 100) / x ^ ((1 : ℝ) / 2 - δ) :=
      div_le_div₀ (by positivity) hM1_rpow hz1_pos (hz1_hi.trans hD₁_le)
    rw [← Real.rpow_sub hx_pos, show ((1 : ℝ) / 2 + δ - δ / 100) - ((1 : ℝ) / 2 - δ) = 2 * δ - δ / 100 by ring] at h1
    linarith [show 2 * (M₁ : ℝ) / (z₁.norm : ℝ) = 2 * ((M₁ : ℝ) / (z₁.norm : ℝ)) by ring,
              show (0 : ℝ) ≤ (M₁ : ℝ) / (z₁.norm : ℝ) by positivity]
  have hQ_trad : Q_real ≤ Real.sqrt (2 * (M₁ : ℝ) / (z₁.norm : ℝ)) := by
    refine hQ.trans ?_
    rw [Real.le_sqrt (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num; linarith)).trans h2M_over_N
  have hQ_R : Q_real ≤ Real.sqrt (2 * (M₁ : ℝ)) := by
    refine hQ_trad.trans (Real.sqrt_le_sqrt ?_)
    have hz1_ge1 : (1 : ℝ) ≤ (z₁.norm : ℝ) := le_trans (by exact_mod_cast hD₀_ge1) hz1_lo
    exact div_le_self (by positivity) hz1_ge1
  have hQ_Bmax : Q_real ≤ Real.sqrt (Real.sqrt (2 * (M₁ : ℝ) * (z₁.norm : ℝ)) / (4 ^ k : ℝ)) := by
    refine hQ.trans ?_
    rw [Real.le_sqrt (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    have hMN_ge : x ^ ((1 : ℝ) - δ / 100) ≤ 2 * (M₁ : ℝ) * (z₁.norm : ℝ) := by
      have h1 : x / (2 * (Real.log x) ^ 8) ≤ (M₁ : ℝ) * (z₁.norm : ℝ) :=
        hDM_lo.trans (by
          calc (D₀ : ℝ) * (M₀ : ℝ) = (M₀ : ℝ) * (D₀ : ℝ) := mul_comm _ _
            _ ≤ (M₁ : ℝ) * (z₁.norm : ℝ) := mul_le_mul hM1_ge hz1_lo (Nat.cast_nonneg D₀) (Nat.cast_nonneg M₁))
      have h2 : x ^ ((1 : ℝ) - δ / 100) ≤ x / (2 * (Real.log x) ^ 8) := by
        rw [Real.rpow_sub hx_pos, Real.rpow_one]
        exact div_le_div_of_nonneg_left hx_pos.le (by positivity)
          (by linarith [hlog8, show (0 : ℝ) ≤ (Real.log x) ^ 8 by positivity])
      linarith [show 2 * (M₁ : ℝ) * (z₁.norm : ℝ) = 2 * ((M₁ : ℝ) * (z₁.norm : ℝ)) by ring,
                show (0 : ℝ) ≤ (M₁ : ℝ) * (z₁.norm : ℝ) by positivity]
    have hsq_MN : x ^ ((1 : ℝ) / 2 - δ / 200) ≤ Real.sqrt (2 * (M₁ : ℝ) * (z₁.norm : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
      exact (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num; linarith)).trans hMN_ge
    calc x ^ (3 * δ / 200 * (2 : ℕ))
        ≤ x ^ ((1 : ℝ) / 2 - δ / 200 - δ / 100) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num; linarith)
      _ = x ^ ((1 : ℝ) / 2 - δ / 200) / x ^ (δ / 100) := Real.rpow_sub hx_pos _ _
      _ ≤ Real.sqrt (2 * (M₁ : ℝ) * (z₁.norm : ℝ)) / (4 ^ k : ℝ) :=
          div_le_div₀ (by positivity) hsq_MN (by positivity) h4k_le'
  exact ⟨hQ_R, hQ_trad, hQ_Bmax⟩

/-- Elementary bound `8 * 4 ^ k ≤ x ^ (δ / 100)` for `k ≤ twoAdicCutoffK x`. -/
private lemma bonf_offdiag_4k_le {δ x : ℝ} {k : ℕ} (hx_pos : 0 < x)
    (hlog_ge16 : 16 ≤ Real.log x) (hx_d200_ge : (1000 : ℝ) ≤ x ^ (δ / 200))
    (hlog_bd1 : (Real.log x) ^ 50 ≤ x ^ (δ / 200)) (hk : k ≤ twoAdicCutoffK x) :
    (8 * (4 ^ k : ℝ)) ≤ x ^ (δ / 100) := by
  have hlog_pos : 0 < Real.log x := by linarith
  have hk_le : (k : ℝ) ≤ 24 * Real.log (Real.log x) / Real.log 2 + 1 := by
    have h1 : (k : ℝ) ≤ (twoAdicCutoffK x : ℝ) := by exact_mod_cast hk
    unfold twoAdicCutoffK at h1
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ 24 * Real.log (Real.log x) / Real.log 2 by
      exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (Real.log_pos (by norm_num)).le)
    linarith
  have h2k_le : (2 ^ k : ℝ) ≤ 2 * (Real.log x) ^ 24 := by
    have h1 : (2 ^ k : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h1]
    have h2 : (k : ℝ) * Real.log 2 ≤ 24 * Real.log (Real.log x) + Real.log 2 := by
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have := mul_le_mul_of_nonneg_right hk_le hl2.le
      rw [add_mul, div_mul_cancel₀ _ hl2.ne'] at this; linarith
    calc Real.exp ((k : ℝ) * Real.log 2)
        ≤ Real.exp (24 * Real.log (Real.log x) + Real.log 2) := Real.exp_le_exp.mpr h2
      _ = Real.exp (24 * Real.log (Real.log x)) * Real.exp (Real.log 2) := Real.exp_add _ _
      _ = (Real.log x) ^ 24 * 2 := by
          rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast, Real.rpow_def_of_pos hlog_pos]; ring_nf
      _ = 2 * (Real.log x) ^ 24 := by ring
  have h4k_sq : (4 ^ k : ℝ) = (2 ^ k : ℝ) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have h4k_bd : (8 * (4 ^ k : ℝ)) ≤ 32 * (Real.log x) ^ 48 := by
    rw [h4k_sq]
    have hsq : (2 ^ k : ℝ) ^ 2 ≤ (2 * (Real.log x) ^ 24) ^ 2 := pow_le_pow_left₀ (by positivity) h2k_le 2
    linarith [show (2 * (Real.log x) ^ 24) ^ 2 = 4 * (Real.log x) ^ 48 by ring]
  have h48 : (Real.log x) ^ 48 ≤ (Real.log x) ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h32 : (32 : ℝ) ≤ x ^ (δ / 200) := by linarith
  calc 8 * (4 ^ k : ℝ) ≤ 32 * (Real.log x) ^ 48 := h4k_bd
    _ ≤ x ^ (δ / 200) * x ^ (δ / 200) := mul_le_mul h32 (h48.trans hlog_bd1) (by positivity) (by positivity)
    _ = x ^ (δ / 100) := by rw [← Real.rpow_add hx_pos]; congr 1; ring

/-- Cardinality bound `((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter P).card ≤ 81 * D₁ ^ 2`. -/
private lemma card_offPos_le {D₀ D₁ : ℕ} (hD₁ : 1 ≤ D₁) (P : GaussianInt × GaussianInt → Prop) [DecidablePred P] :
    (((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter P).card : ℝ) ≤ 81 * (D₁ : ℝ) ^ 2 := by
  have hsub : gBoxAll D₀ D₁ ⊆ gDisk D₁ := fun z hz =>
    mem_gDisk_of_norm_le (mem_gBoxAll_iff.mp hz).2.2.2
  have hbox : (gBoxAll D₀ D₁).card ≤ 9 * D₁ :=
    (Finset.card_le_card hsub).trans (card_gDisk_le D₁ hD₁)
  have hc : ((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter P).card ≤ (9 * D₁) * (9 * D₁) := by
    calc ((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter P).card
        ≤ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).card := Finset.card_filter_le _ _
      _ = (gBoxAll D₀ D₁).card * (gBoxAll D₀ D₁).card := Finset.card_product _ _
      _ ≤ (9 * D₁) * (9 * D₁) := Nat.mul_le_mul hbox hbox
  have hR : (((gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter P).card : ℝ) ≤ ((9 * D₁) * (9 * D₁) : ℕ) :=
    Nat.cast_le.mpr hc
  push_cast at hR
  linarith [show (9 * (D₁ : ℝ)) * (9 * (D₁ : ℝ)) = 81 * (D₁ : ℝ) ^ 2 by ring]

/-- Pinned off-diagonal `S₀` and `S₁` main-term error bound for Friedlander-Iwaniec 1998. -/
theorem bonf_offdiag_S0_S1_main_error_bound :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X_01 : ℝ, 16 ≤ X_01 ∧
        ∀ x : ℝ, X_01 ≤ x →
          ∀ (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            k ≤ twoAdicCutoffK x →
            (∀ d, |α d| ≤ 1) →
            (∀ d, α d ≠ 0 → d.primeFactors.card ≤ rBonf x) →
            |∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter
                (fun zz => (⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊ : ℤ) < |gCross zz.1 zz.2| ∧
                           0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im),
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                ((bonfPairS0 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 -
                  bonfMainS0 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2) -
                 2 * (bonfPairS1 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 -
                  bonfMainS0 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2))| ≤
            (1 / 8 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by
  intro δ hδ_pos hδ_le
  -- Collect all asymptotic thresholds in `x`!
  obtain ⟨X_p0, hXp0, hp0_bd⟩ := p0_pow_rbonf_le_rpow (c := δ / 200) (by positivity)
  obtain ⟨X_log1, hXlog1, hlog1⟩ := rpow_log_le_rpow_eventually (c := δ / 200) (by positivity) 50
  obtain ⟨X_log2, hXlog2, hlog2⟩ := rpow_log_le_rpow_eventually (c := δ / 20) (by positivity) 200
  -- Choose `X_01` large enough for all elementary inequalities (`x ^ (δ / 20) ≥ 10^15`, `log x ≥ 16`, etc.)
  set X_const : ℝ := Real.exp (2000 / δ)
  refine ⟨max 16 (max X_p0 (max X_log1 (max X_log2 (X_const)))), le_max_left _ _, ?_⟩
  intro x hx D₀ D₁ M₀ M₁ k α hD₀_lo hD₀₁ hD₁2 hD₁_hi hM₀_ge1 hM₀₁ hM₁2 hDM_hi hDM_lo hk hα_bd hα_pf
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hx_ge1 : 1 ≤ x := by linarith
  have hx_Xp0 : X_p0 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_Xlog1 : X_log1 ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx
  have hx_Xlog2 : X_log2 ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hx
  have hx_Xconst : X_const ≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hx
  have hlog_ge : 2000 / δ ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_Xconst
    rwa [Real.log_exp] at this
  have hlog_ge16 : 16 ≤ Real.log x := by
    have : (16 : ℝ) ≤ 2000 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    linarith
  have hlog_pos : 0 < Real.log x := by linarith
  -- Big power bound `x ^ (δ / 20) ≥ 10 ^ 15`: `Real.log (x ^ (δ / 20)) = (δ / 20) * log x ≥ 100`, `exp 100 ≥ 10 ^ 15`
  have hx_d20_ge : (10 ^ 15 : ℝ) ≤ x ^ (δ / 20) := by
    rw [Real.rpow_def_of_pos hx_pos]
    have hexp_ge : 100 ≤ Real.log x * (δ / 20) := by
      have : 2000 ≤ Real.log x * δ := (div_le_iff₀ hδ_pos).mp hlog_ge
      linarith
    calc (10 ^ 15 : ℝ) ≤ (2 : ℝ) ^ 100 := by norm_num
      _ ≤ (Real.exp 1) ^ 100 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 100
      _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (Real.log x * (δ / 20)) := Real.exp_le_exp.mpr hexp_ge
  have hx_d200_ge : (1000 : ℝ) ≤ x ^ (δ / 200) := by
    rw [Real.rpow_def_of_pos hx_pos]
    have hexp_ge : 10 ≤ Real.log x * (δ / 200) := by
      have : 2000 ≤ Real.log x * δ := (div_le_iff₀ hδ_pos).mp hlog_ge
      linarith
    calc (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 10
      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (Real.log x * (δ / 200)) := Real.exp_le_exp.mpr hexp_ge
  -- Parameters: `δ_ang = 1 / (log x)^44`, `η = x ^ (-(δ / 8))`
  set δ_ang : ℝ := 1 / (Real.log x) ^ 44
  set η : ℝ := x ^ (-(δ / 8))
  have hδ_ang_pos : 0 < δ_ang := by positivity
  have hδ_ang_le4 : δ_ang ≤ 1 / 4 := by
    dsimp only [δ_ang]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ (Real.log x) ^ 44 := by
      calc (4 : ℝ) ≤ 16 ^ 44 := by norm_num
        _ ≤ (Real.log x) ^ 44 := pow_le_pow_left₀ (by norm_num) hlog_ge16 44
    linarith
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hx_pos _
  have hlog_bd1 : (Real.log x) ^ 50 ≤ x ^ (δ / 200) := by
    simpa [Real.rpow_natCast] using hlog1 x hx_Xlog1
  have hlog_bd2 : (Real.log x) ^ 200 ≤ x ^ (δ / 20) := by
    simpa [Real.rpow_natCast] using hlog2 x hx_Xlog2
  have hη_le_δ4 : η ≤ δ_ang / 4 := by
    dsimp only [η, δ_ang]
    rw [Real.rpow_neg hx_pos.le, div_div, one_div, inv_le_inv₀ (by positivity) (by positivity)]
    have h44 : (Real.log x) ^ 44 ≤ (Real.log x) ^ 50 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : (4 : ℝ) * (Real.log x) ^ 44 ≤ x ^ (δ / 200) * x ^ (δ / 200) := by
      have : (4 : ℝ) ≤ x ^ (δ / 200) := by linarith
      exact mul_le_mul this (h44.trans hlog_bd1) (by positivity) (by positivity)
    rw [← Real.rpow_add hx_pos] at h4
    rw [mul_comm]
    exact h4.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (show δ / 200 + δ / 200 ≤ δ / 8 by linarith))
  -- Bounds on `4 ^ k` (`≤ 4 * (log x) ^ 48 ≤ x ^ (δ / 100)`) and `2 ^ k`
  have h4k_le : (8 * (4 ^ k : ℝ)) ≤ x ^ (δ / 100) :=
    bonf_offdiag_4k_le hx_pos hlog_ge16 hx_d200_ge hlog_bd1 hk
  have h4k_le' : (4 ^ k : ℝ) ≤ x ^ (δ / 100) := by linarith [show (0 : ℝ) ≤ (4 ^ k : ℝ) by positivity]
  have h2k_le' : (2 ^ k : ℝ) ≤ x ^ (δ / 100) := by
    have : (2 ^ k : ℝ) ≤ (4 ^ k : ℝ) := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    linarith
  -- Bounds on `D₀, D₁, M₀, M₁`:
  have hD₀_ge : x ^ ((1 : ℝ) / 4 + δ) / 2 ≤ (D₀ : ℝ) := by
    have h1 : x ^ ((1 : ℝ) / 4 + δ) - 1 < (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀_lo
    have h3 : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) :=
      le_trans (by linarith : (2 : ℝ) ≤ x ^ (δ / 200)) (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith))
    linarith
  have hD₀_ge1 : 1 ≤ D₀ := by
    have h1 : (1 : ℝ) ≤ (D₀ : ℝ) := by
      have : (2 : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) :=
        le_trans (by linarith : (2 : ℝ) ≤ x ^ (δ / 200)) (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith))
      linarith
    exact_mod_cast h1
  have hD₁_le : (D₁ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
    le_trans (by exact_mod_cast hD₁_hi) (Nat.floor_le (by positivity))
  have hD₁M₁_le : (D₁ : ℝ) * (M₁ : ℝ) ≤ x := by
    have h1 : ((D₁ * M₁ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hDM_hi
    push_cast at h1; exact h1.trans (Nat.floor_le hx_pos.le)
  have hM₀_ge_rpow : x ^ ((1 : ℝ) / 2 + δ) / (4 * (Real.log x) ^ 8) ≤ (M₀ : ℝ) := by
    have hD₀_le : (D₀ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) := (by exact_mod_cast hD₀₁ : (D₀ : ℝ) ≤ (D₁ : ℝ)).trans hD₁_le
    have h1 : x / (2 * (Real.log x) ^ 8) ≤ x ^ ((1 : ℝ) / 2 - δ) * (M₀ : ℝ) :=
      hDM_lo.trans (mul_le_mul_of_nonneg_right hD₀_le (Nat.cast_nonneg M₀))
    have h2 : x / (2 * (Real.log x) ^ 8) / x ^ ((1 : ℝ) / 2 - δ) ≤ (M₀ : ℝ) :=
      (div_le_iff₀' (Real.rpow_pos_of_pos hx_pos _)).mpr h1
    have hrew : x / (2 * (Real.log x) ^ 8) / x ^ ((1 : ℝ) / 2 - δ) =
        x ^ ((1 : ℝ) / 2 + δ) / (2 * (Real.log x) ^ 8) := by
      rw [div_right_comm, show x / x ^ ((1 : ℝ) / 2 - δ) = x ^ ((1 : ℝ) / 2 + δ) by
        rw [show x / x ^ ((1 : ℝ) / 2 - δ) = x ^ (1 : ℝ) / x ^ ((1 : ℝ) / 2 - δ) by rw [Real.rpow_one],
            ← Real.rpow_sub hx_pos]; congr 1; ring]
    rw [hrew] at h2
    have hpos : 0 ≤ x ^ ((1 : ℝ) / 2 + δ) / (4 * (Real.log x) ^ 8) := by positivity
    linarith [show x ^ ((1 : ℝ) / 2 + δ) / (2 * (Real.log x) ^ 8) =
        2 * (x ^ ((1 : ℝ) / 2 + δ) / (4 * (Real.log x) ^ 8)) by ring]
  have hM₀_ge4 : 4 ≤ M₀ := by
    have hlog8 : 4 * (Real.log x) ^ 8 ≤ x ^ (δ / 100) := by
      have h8 : (Real.log x) ^ 8 ≤ (Real.log x) ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h4 : (4 : ℝ) ≤ x ^ (δ / 200) := by linarith
      calc 4 * (Real.log x) ^ 8 ≤ x ^ (δ / 200) * x ^ (δ / 200) :=
            mul_le_mul h4 (h8.trans hlog_bd1) (by positivity) (by positivity)
        _ = x ^ (δ / 100) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
    have h4R : (4 : ℝ) ≤ (M₀ : ℝ) := by
      have h1 : x ^ ((1 : ℝ) / 2 + δ) / x ^ (δ / 100) ≤ (M₀ : ℝ) :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog8).trans hM₀_ge_rpow
      rw [← Real.rpow_sub hx_pos] at h1
      have h2 : (4 : ℝ) ≤ x ^ ((1 : ℝ) / 2 + δ - δ / 100) :=
        le_trans (by linarith : (4 : ℝ) ≤ x ^ (δ / 200)) (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith))
      linarith
    exact_mod_cast h4R
  have h1_le : 1 ≤ δ_ang * Real.sqrt (((M₀ / 2 : ℕ) : ℝ) * (D₀ : ℝ)) := by
    have hM0_half : (M₀ : ℝ) / 4 ≤ ((M₀ / 2 : ℕ) : ℝ) := by
      have : M₀ ≤ 4 * (M₀ / 2) := by omega
      have hR : (M₀ : ℝ) ≤ 4 * ((M₀ / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hprod_ge : x / (8 * (Real.log x) ^ 8) ≤ ((M₀ / 2 : ℕ) : ℝ) * (D₀ : ℝ) := by
      calc x / (8 * (Real.log x) ^ 8) = (x / (2 * (Real.log x) ^ 8)) / 4 := by ring
        _ ≤ ((D₀ : ℝ) * (M₀ : ℝ)) / 4 := div_le_div_of_nonneg_right hDM_lo (by norm_num)
        _ = ((M₀ : ℝ) / 4) * (D₀ : ℝ) := by ring
        _ ≤ ((M₀ / 2 : ℕ) : ℝ) * (D₀ : ℝ) := mul_le_mul_of_nonneg_right hM0_half (Nat.cast_nonneg D₀)
    have hlog96 : 8 * (Real.log x) ^ 96 ≤ x := by
      have h1 : (Real.log x) ^ 96 ≤ (Real.log x) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : (8 : ℝ) ≤ x ^ (δ / 200) := by linarith
      calc 8 * (Real.log x) ^ 96 ≤ x ^ (δ / 200) * x ^ (δ / 20) :=
            mul_le_mul h2 (h1.trans hlog_bd2) (by positivity) (by positivity)
        _ = x ^ (δ / 200 + δ / 20) := (Real.rpow_add hx_pos _ _).symm
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
        _ = x := Real.rpow_one x
    have hsq_ge : (Real.log x) ^ 44 ≤ Real.sqrt (((M₀ / 2 : ℕ) : ℝ) * (D₀ : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      refine le_trans ?_ hprod_ge
      rw [le_div_iff₀ (by positivity)]
      linarith [show ((Real.log x) ^ 44) ^ 2 * (8 * (Real.log x) ^ 8) = 8 * (Real.log x) ^ 96 by ring]
    dsimp only [δ_ang]
    rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
    exact hsq_ge
  -- Bound on `fullModS0` for any active `(z₁, z₂)` (`α z₁ ≠ 0 ∧ α z₂ ≠ 0`) and `S ∈ bonfSubsets`
  have hQ_bound : ∀ (S : Finset ℕ) (z₁ z₂ : GaussianInt),
      S ∈ bonfSubsets (P0Clean x) (rBonf x) →
      z₁ ∈ gBoxAll D₀ D₁ → z₂ ∈ gBoxAll D₀ D₁ →
      α z₁.norm.toNat ≠ 0 → α z₂.norm.toNat ≠ 0 →
      (fullModS0 (P0Clean x) k S z₁ z₂ : ℝ) ≤ x ^ (3 * δ / 200) := by
    intro S z₁ z₂ hS hz₁ hz₂ hα1 hα2
    have hP0_ge1 : 1 ≤ P0Clean x := by
      unfold P0Clean
      refine Nat.le_floor ?_
      have : (1 : ℝ) ≤ Real.log x := by linarith
      calc (1 : ℝ) = ((1 : ℝ) ^ 10) ^ 10 := by norm_num
        _ ≤ ((Real.log x) ^ 10) ^ 10 := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ zero_le_one this 10) 10
    have h1 := fullModS0_le_of_primeFactors_card (k := k) hS hP0_ge1
      (by have := (mem_gBoxAll_iff.mp hz₁).2.2.1; omega)
      (by have := (mem_gBoxAll_iff.mp hz₂).2.2.1; omega)
      (hα_pf _ hα1) (hα_pf _ hα2)
    calc (fullModS0 (P0Clean x) k S z₁ z₂ : ℝ)
        ≤ (8 * (4 ^ k : ℝ)) * ((P0Clean x : ℝ) ^ (3 * rBonf x)) := h1
      _ ≤ x ^ (δ / 100) * x ^ (δ / 200) := mul_le_mul h4k_le (hp0_bd x hx_Xp0).1 (by positivity) (by positivity)
      _ = x ^ (3 * δ / 200) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
  -- Verify `Q ≤ R`, `Q ≤ t_rad`, `Q ≤ B_max` for active `(z₁, z₂)`
  have hQ_small : ∀ (S : Finset ℕ) (z₁ z₂ : GaussianInt),
      S ∈ bonfSubsets (P0Clean x) (rBonf x) →
      z₁ ∈ gBoxAll D₀ D₁ → z₂ ∈ gBoxAll D₀ D₁ →
      α z₁.norm.toNat ≠ 0 → α z₂.norm.toNat ≠ 0 →
      (fullModS0 (P0Clean x) k S z₁ z₂ : ℝ) ≤ Real.sqrt (2 * (M₁ : ℝ)) ∧
      (fullModS0 (P0Clean x) k S z₁ z₂ : ℝ) ≤ Real.sqrt (2 * (M₁ : ℝ) / (z₁.norm : ℝ)) ∧
      (fullModS0 (P0Clean x) k S z₁ z₂ : ℝ) ≤
        Real.sqrt (Real.sqrt (2 * (M₁ : ℝ) * (z₁.norm : ℝ)) / (4 ^ k : ℝ)) :=
    fun S z₁ z₂ hS hz₁ hz₂ hα1 hα2 =>
      bonf_offdiag_Q_small hδ_pos hδ_le hx_pos hx_ge1 hlog_ge16 hx_d200_ge hlog_bd1
        hD₀_ge1 hM₀₁ hD₁_le hDM_lo hM₀_ge_rpow h4k_le' hz₁ (hQ_bound S z₁ z₂ hS hz₁ hz₂ hα1 hα2)
  -- Per-pair bound for every active `(z₁, z₂)` in `OffPos`:
  set OffPos := (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter
    (fun zz => (⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊ : ℤ) < |gCross zz.1 zz.2| ∧
               0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im)
  have hpair_bd : ∀ zz ∈ OffPos,
      |α zz.1.norm.toNat * α zz.2.norm.toNat *
        ((bonfPairS0 (P0Clean x) (rBonf x) k δ_ang M₀ M₁ zz.1 zz.2 -
          bonfMainS0 (P0Clean x) (rBonf x) k δ_ang M₀ M₁ zz.1 zz.2) -
         2 * (bonfPairS1 (P0Clean x) (rBonf x) k δ_ang M₀ M₁ zz.1 zz.2 -
          bonfMainS0 (P0Clean x) (rBonf x) k δ_ang M₀ M₁ zz.1 zz.2))| ≤
      (1 / 8 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) / (81 * (D₁ : ℝ) ^ 2) := by
    intro zz hzz
    by_cases hα0 : α zz.1.norm.toNat = 0 ∨ α zz.2.norm.toNat = 0
    · rcases hα0 with h | h <;> (rw [h]; simp; positivity)
    · push Not at hα0
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hzz).1 with ⟨hz₁, hz₂⟩
      rcases mem_gBoxAll_iff.mp hz₁ with ⟨hprim1, _, hz₁_lo, hz₁_hi⟩
      rcases mem_gBoxAll_iff.mp hz₂ with ⟨hprim2, _, hz₂_lo, hz₂_hi⟩
      -- Expand `bonfPairS0 - bonfMainS0` and `bonfPairS1 - bonfMainS0` over `S ∈ bonfSubsets`
      rw [bonfPairS0_eq_sum_subPairS0, bonfPairS1_eq_sum_subPairS1]
      unfold bonfMainS0
      have hα_mul : |α zz.1.norm.toNat * α zz.2.norm.toNat| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul (hα_bd _) (hα_bd _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
      have hS_err : ∀ S ∈ bonfSubsets (P0Clean x) (rBonf x),
          |subPairS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 - subMainS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2| +
          2 * |subPairS1 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 - subMainS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2| ≤
          4096000 * x ^ (δ / 100) * x ^ (3 * δ / 200) / (η * δ_ang ^ 2 * Real.sqrt (D₀ : ℝ)) +
          32768000 * x ^ (3 * δ / 200) / (η * δ_ang ^ 2) +
          48000000 * x ^ (δ / 100) * x ^ (3 * δ / 200) * Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) /
            (η * δ_ang ^ 2 * (D₀ : ℝ)) +
          768 * x ^ (δ / 100) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
        intro S hS
        obtain ⟨hQ_R, hQ_trad, hQ_Bmax⟩ := hQ_small S zz.1 zz.2 hS hz₁ hz₂ hα0.1 hα0.2
        have hQ_le := hQ_bound S zz.1 zz.2 hS hz₁ hz₂ hα0.1 hα0.2
        have hE0 := abs_subPairS0_sub_subMainS0_le hS hδ_ang_pos hδ_ang_le4 hη_pos hη_le_δ4
          hM₀_ge4 hM₀₁ hM₁2 hD₀_ge1 hD₀₁ hD₁2 hz₁_lo hz₁_hi hz₂_lo hz₂_hi h1_le hQ_R
        have hE1 := abs_subPairS1_sub_subMainS0_le hS hδ_ang_pos hδ_ang_le4 hη_pos hη_le_δ4
          hM₀_ge4 hM₀₁ hM₁2 hD₀_ge1 hD₀₁ hD₁2 hprim1 hprim2 hz₁_lo hz₁_hi hz₂_lo hz₂_hi h1_le hQ_trad hQ_Bmax
        have ha : 4096000 * (4 ^ k : ℝ) * (fullModS0 (P0Clean x) k S zz.1 zz.2 : ℝ) /
            (η * δ_ang ^ 2 * Real.sqrt (D₀ : ℝ)) ≤
            4096000 * x ^ (δ / 100) * x ^ (3 * δ / 200) / (η * δ_ang ^ 2 * Real.sqrt (D₀ : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h4k_le' (by norm_num)) hQ_le (Nat.cast_nonneg _) (by positivity)) (by positivity)
        have hb : 2 * (16384000 * (fullModS0 (P0Clean x) k S zz.1 zz.2 : ℝ) / (η * δ_ang ^ 2)) ≤
            32768000 * x ^ (3 * δ / 200) / (η * δ_ang ^ 2) := by
          have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le (by norm_num : (0 : ℝ) ≤ 32768000)) (by positivity : 0 ≤ η * δ_ang ^ 2)
          rw [show 2 * (16384000 * (fullModS0 (P0Clean x) k S zz.1 zz.2 : ℝ) / (η * δ_ang ^ 2)) =
              32768000 * (fullModS0 (P0Clean x) k S zz.1 zz.2 : ℝ) / (η * δ_ang ^ 2) by ring]
          exact this
        have hc : 2 * (24000000 * (2 ^ k : ℝ) * (fullModS0 (P0Clean x) k S zz.1 zz.2 : ℝ) *
            Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) / (η * δ_ang ^ 2 * (D₀ : ℝ))) ≤
            48000000 * x ^ (δ / 100) * x ^ (3 * δ / 200) * Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) /
            (η * δ_ang ^ 2 * (D₀ : ℝ)) := by
          have hnum : 48000000 * (2 ^ k : ℝ) * (fullModS0 (P0Clean x) k S zz.1 zz.2 : ℝ) *
              Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) ≤
              48000000 * x ^ (δ / 100) * x ^ (3 * δ / 200) * Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h2k_le' (by norm_num)) hQ_le (Nat.cast_nonneg _) (by positivity)) (Real.sqrt_nonneg _)
          have := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ η * δ_ang ^ 2 * (D₀ : ℝ))
          rw [show 2 * (24000000 * (2 ^ k : ℝ) * (fullModS0 (P0Clean x) k S zz.1 zz.2 : ℝ) *
              Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) / (η * δ_ang ^ 2 * (D₀ : ℝ))) =
              48000000 * (2 ^ k : ℝ) * (fullModS0 (P0Clean x) k S zz.1 zz.2 : ℝ) *
              Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) / (η * δ_ang ^ 2 * (D₀ : ℝ)) by ring]
          exact this
        have hd : 256 * (4 ^ k : ℝ) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) +
            2 * (256 * (4 ^ k : ℝ) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) ≤
            768 * x ^ (δ / 100) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4k_le' (by norm_num : (0 : ℝ) ≤ 768)) (by positivity : 0 ≤ η / δ_ang)) (Real.sqrt_nonneg ((M₁ : ℝ) / (D₀ : ℝ)))
          linarith
        linarith
      -- Bound each of the 4 error terms times `|bonfSubsets| * 81 * D₁^2` against `1/4` of `(1/8) * D₁ * √x / (576 * (log x)^42)`!
      set E_per_S :=
        4096000 * x ^ (δ / 100) * x ^ (3 * δ / 200) / (η * δ_ang ^ 2 * Real.sqrt (D₀ : ℝ)) +
        32768000 * x ^ (3 * δ / 200) / (η * δ_ang ^ 2) +
        48000000 * x ^ (δ / 100) * x ^ (3 * δ / 200) * Real.sqrt (Real.sqrt ((M₁ : ℝ) * (D₀ : ℝ))) /
          (η * δ_ang ^ 2 * (D₀ : ℝ)) +
        768 * x ^ (δ / 100) * (η / δ_ang) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))
      have hpair_le_card : |α zz.1.norm.toNat * α zz.2.norm.toNat *
          ((∑ S ∈ bonfSubsets (P0Clean x) (rBonf x), (-1 : ℝ) ^ S.card * subPairS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 -
            ∑ S ∈ bonfSubsets (P0Clean x) (rBonf x), (-1 : ℝ) ^ S.card * subMainS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2) -
           2 * (∑ S ∈ bonfSubsets (P0Clean x) (rBonf x), (-1 : ℝ) ^ S.card * subPairS1 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 -
            ∑ S ∈ bonfSubsets (P0Clean x) (rBonf x), (-1 : ℝ) ^ S.card * subMainS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2))| ≤
          x ^ (δ / 200) * E_per_S := by
        rw [abs_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        have htri : |(∑ S ∈ bonfSubsets (P0Clean x) (rBonf x),
              ((-1 : ℝ) ^ S.card * subPairS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 -
               (-1 : ℝ) ^ S.card * subMainS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2)) -
            2 * (∑ S ∈ bonfSubsets (P0Clean x) (rBonf x),
              ((-1 : ℝ) ^ S.card * subPairS1 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 -
               (-1 : ℝ) ^ S.card * subMainS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2))| ≤
            ∑ S ∈ bonfSubsets (P0Clean x) (rBonf x),
              (|subPairS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 - subMainS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2| +
               2 * |subPairS1 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 - subMainS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2|) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun S _ => ?_))
          have h1 : ((-1 : ℝ) ^ S.card * subPairS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 -
                (-1 : ℝ) ^ S.card * subMainS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2) -
              2 * ((-1 : ℝ) ^ S.card * subPairS1 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 -
                (-1 : ℝ) ^ S.card * subMainS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2) =
              (-1 : ℝ) ^ S.card * (subPairS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 - subMainS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2) +
              -(2 * ((-1 : ℝ) ^ S.card * (subPairS1 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 - subMainS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2))) := by ring
          rw [h1]
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hE_nn : 0 ≤ E_per_S := by
          dsimp only [E_per_S]
          exact add_nonneg (add_nonneg (add_nonneg
            (div_nonneg (by positivity) (by positivity))
            (div_nonneg (by positivity) (by positivity)))
            (div_nonneg (by positivity) (by positivity)))
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hx_pos.le _)) (div_nonneg hη_pos.le hδ_ang_pos.le)) (Real.sqrt_nonneg _))
        have hsum_bd : (∑ S ∈ bonfSubsets (P0Clean x) (rBonf x),
            (|subPairS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 - subMainS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2| +
             2 * |subPairS1 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 - subMainS0 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2|)) ≤
            x ^ (δ / 200) * E_per_S := by
          refine (Finset.sum_le_sum hS_err).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hp0_bd x hx_Xp0).2 hE_nn
        exact (mul_le_mul hα_mul (htri.trans hsum_bd) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      refine hpair_le_card.trans ?_
      -- Show `81 * D₁^2 * x^(δ/200) * E_per_S ≤ (1/8) * D₁ * √x / (576 * (log x)^42)`!
      have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
      rw [le_div_iff₀ (by positivity : 0 < 81 * (D₁ : ℝ) ^ 2)]
      -- Equiv: `81 * D₁ * (576 * 8 * (log x)^42) * x^(δ/200) * E_per_S ≤ √x`!
      have hT_goal : 81 * (D₁ : ℝ) * (4608 * (Real.log x) ^ 42) * (x ^ (δ / 200) * E_per_S) ≤ Real.sqrt x →
          x ^ (δ / 200) * E_per_S * (81 * (D₁ : ℝ) ^ 2) ≤
            (1 / 8 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by
        intro h
        rw [show (1 / 8 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) =
            (D₁ : ℝ) * Real.sqrt x / (4608 * (Real.log x) ^ 42) by ring,
          le_div_iff₀ (by positivity)]
        calc x ^ (δ / 200) * E_per_S * (81 * (D₁ : ℝ) ^ 2) * (4608 * (Real.log x) ^ 42)
            = (D₁ : ℝ) * (81 * (D₁ : ℝ) * (4608 * (Real.log x) ^ 42) * (x ^ (δ / 200) * E_per_S)) := by ring
          _ ≤ (D₁ : ℝ) * Real.sqrt x := mul_le_mul_of_nonneg_left h hD₁_pos.le
      apply hT_goal
      exact bonf_offdiag_final_budget hδ_pos hδ_le hx_pos hx_ge1 hlog_ge16 hx_d20_ge hlog_bd2
        hD₀_ge1 hD₀₁ hD₁2 hD₁_le hD₁M₁_le
  -- Finally sum `hpair_bd` over `zz ∈ OffPos`, using `OffPos.card ≤ 81 * D₁^2`!
  have hOff_card : (OffPos.card : ℝ) ≤ 81 * (D₁ : ℝ) ^ 2 :=
    card_offPos_le (by omega : 1 ≤ D₁) _
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum hpair_bd).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (OffPos.card : ℝ) * ((1 / 8 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) / (81 * (D₁ : ℝ) ^ 2))
      ≤ (81 * (D₁ : ℝ) ^ 2) * ((1 / 8 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) / (81 * (D₁ : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hOff_card (by positivity)
    _ = (1 / 8 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) :=
        mul_div_cancel₀ _ (by positivity)

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

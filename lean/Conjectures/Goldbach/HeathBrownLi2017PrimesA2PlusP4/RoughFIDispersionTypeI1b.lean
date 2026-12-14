import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPairMainTerm2

/-!
# Type I Dispersion Off-Diagonal Asymptotic (`posOffdiagBoundTerm`)

Proves `eventually_posOffdiagBoundTerm_small`: for all sufficiently large `X` and every
`X^(26/100) ≤ M ≤ X^(46/100)`, with `ε = 1/1000000`, `z₀ = floor((log X)^30)`,
`H = floor((log X)^14)`, `Q₀ = floor(X^(1/100000))`, and
`k = floor(log X / (10000 * log(log X)))`,
`posOffdiagBoundTerm ε X z₀ H M k Q₀ ≤ M * X^(1/2) / (log X)^10`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical

/-- Elementary factorial lower bound `(2 * k + 1)! ≥ (k + 1)^(k + 1)`. -/
private lemma factorial_two_mul_add_one_ge (k : ℕ) :
    (k + 1) ^ (k + 1) ≤ Nat.factorial (2 * k + 1) := by
  have hprod : ∏ i ∈ Finset.range (k + 1), (k + 1) ≤ ∏ i ∈ Finset.range (k + 1), (k + 1 + i) :=
    Finset.prod_le_prod (fun _ _ => by omega)
  rw [Finset.prod_const, Finset.card_range] at hprod
  refine hprod.trans ?_
  have hfact : ∀ m : ℕ, ∏ i ∈ Finset.range m, (k + 1 + i) ∣ Nat.factorial (k + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, show k + (m + 1) = (k + m) + 1 by omega, Nat.factorial_succ]
      rw [show k + 1 + m = (k + m) + 1 by omega, mul_comm ((k + m) + 1)]
      exact Nat.mul_dvd_mul_right ih _
  have hdvd := hfact (k + 1)
  rw [show k + (k + 1) = 2 * k + 1 by omega] at hdvd
  exact Nat.le_of_dvd (Nat.factorial_pos _) hdvd

/-- Helper avoiding large literal powers in `norm_num`: `x ≥ 1000` and `n ≥ 1` implies `1000 ≤ x ^ n`. -/
private lemma pow_ge_1000 {x : ℝ} (hx : 1000 ≤ x) {n : ℕ} (hn : 1 ≤ n) : (1000 : ℝ) ≤ x ^ n :=
  hx.trans (le_self_pow₀ (by linarith) (by omega))

/-- Helper avoiding large literal powers in `norm_num`: `x ≥ 1000` and `n ≥ 2` implies `1000000 ≤ x ^ n`. -/
private lemma pow_ge_million {x : ℝ} (hx : 1000 ≤ x) {n : ℕ} (hn : 2 ≤ n) : (1000000 : ℝ) ≤ x ^ n := by
  have h2 : (1000000 : ℝ) ≤ x ^ (2 : ℕ) := by nlinarith
  exact h2.trans (pow_le_pow_right₀ (by linarith) hn)

/-- Elementary upper bound `(log z₀ + 1)^(2k + 1) / (2k + 1)! ≤ X^(-1/25000)` and `z₀^(8k) ≤ X^(25/1000)`
for `z₀ = floor((log X)^30)` and `k = floor(log X / (10000 * log(log X)))`. -/
private lemma eventually_disp_E_and_z0_pow :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let k := Nat.floor (Real.log (X : ℝ) / (10000 * Real.log (Real.log (X : ℝ))))
      let E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
      1 ≤ k ∧ E ≤ (X : ℝ) ^ (-(1 : ℝ) / 25000) ∧
        ((z₀ : ℝ) ^ (2 * k)) ^ 4 ≤ (X : ℝ) ^ ((25 : ℝ) / 1000) := by
  have hlim_log : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ u : ℝ in Filter.atTop,
      1000 ≤ u ∧ 10 ≤ Real.log u ∧
      u ^ ((3 : ℝ) / 4) ≤ u / (10000 * Real.log u) ∧
      (30 * Real.log u + 1) ^ 2 ≤ u ^ ((1 : ℝ) / 4) := by
    have ha : ∀ᶠ u : ℝ in Filter.atTop, (1000 : ℝ) ≤ u := Filter.eventually_ge_atTop 1000
    have hb : ∀ᶠ u : ℝ in Filter.atTop, (10 : ℝ) ≤ Real.log u :=
      Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop 10)
    have hc : ∀ᶠ u : ℝ in Filter.atTop, 10000 * Real.log u ≤ u ^ ((1 : ℝ) / 4) := by
      have h := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 4)
      have h' := h.bound (by norm_num : (0 : ℝ) < 1 / 10000)
      filter_upwards [h', Filter.eventually_ge_atTop (1 : ℝ)] with u hu h1
      rw [Real.norm_of_nonneg (Real.log_nonneg h1), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hu
      linarith
    have hd : ∀ᶠ u : ℝ in Filter.atTop, (30 * Real.log u + 1) ^ 2 ≤ u ^ ((1 : ℝ) / 4) := by
      have h := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 8)
      have h' := h.bound (by norm_num : (0 : ℝ) < 1 / 60)
      filter_upwards [h', Filter.eventually_ge_atTop (1000 : ℝ)] with u hu h1000
      have h1 : (1 : ℝ) ≤ u := by linarith
      rw [Real.norm_of_nonneg (Real.log_nonneg h1), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hu
      have h2 : (2 : ℝ) ≤ u ^ ((1 : ℝ) / 8) := by
        have hpow : (2 : ℝ) ^ (8 : ℕ) ≤ u := by norm_num; linarith
        calc (2 : ℝ) = ((2 : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 8) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ u ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      have hlin : 30 * Real.log u + 1 ≤ u ^ ((1 : ℝ) / 8) := by linarith
      calc (30 * Real.log u + 1) ^ 2 ≤ (u ^ ((1 : ℝ) / 8)) ^ 2 :=
            pow_le_pow_left₀ (by linarith [Real.log_nonneg h1]) hlin 2
        _ = u ^ ((1 : ℝ) / 4) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    filter_upwards [ha, hb, hc, hd] with u hua hub huc hud
    have hlog_pos : 0 < 10000 * Real.log u := by linarith
    have hu_pos : 0 < u := by linarith
    have h34 : u ^ ((3 : ℝ) / 4) ≤ u / (10000 * Real.log u) := by
      rw [le_div_iff₀ hlog_pos]
      calc u ^ ((3 : ℝ) / 4) * (10000 * Real.log u)
          ≤ u ^ ((3 : ℝ) / 4) * u ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left huc (by positivity)
        _ = u := by rw [← Real.rpow_add hu_pos]; norm_num
    exact ⟨hua, hub, h34, hud⟩
  have hev := hlim_log.eventually h1
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨X₁, hX₁⟩
  refine ⟨max X₁ 100000, le_max_right _ _, fun X hX => ?_⟩
  dsimp only
  have hX100 : 100000 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  rcases hX₁ X (le_trans (le_max_left _ _) hX) with ⟨hu1000, hlogu10, h34, h30sq⟩
  set u := Real.log (X : ℝ)
  set z₀ := Nat.floor (u ^ 30)
  set k := Nat.floor (u / (10000 * Real.log u))
  have hge10 : (10 : ℝ) ≤ u / (10000 * Real.log u) := by
    have h10 : (10 : ℝ) ≤ (1000 : ℝ) ^ ((3 : ℝ) / 4) := by
      have : (10 : ℝ) ^ (4 : ℕ) ≤ (1000 : ℝ) ^ (3 : ℕ) := by norm_num
      calc (10 : ℝ) = ((10 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ ((1000 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) this (by norm_num)
        _ = (1000 : ℝ) ^ ((3 : ℝ) / 4) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    exact (h10.trans (Real.rpow_le_rpow (by norm_num) hu1000 (by norm_num))).trans h34
  have hk_90 : (9 : ℝ) / 10 * (u / (10000 * Real.log u)) ≤ (k : ℝ) := by
    have hfl : u / (10000 * Real.log u) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
    linarith only [hfl, hge10]
  have hk_ge1 : 1 ≤ k := Nat.le_floor (by push_cast; linarith only [hge10])
  have hz0_ge1 : 1 ≤ z₀ := Nat.le_floor (by push_cast; have := pow_ge_1000 hu1000 (n := 30) (by norm_num); linarith)
  have hz0_le : (z₀ : ℝ) ≤ u ^ 30 := Nat.floor_le (by positivity)
  have hlogz0_le : Real.log (z₀ : ℝ) + 1 ≤ 30 * Real.log u + 1 := by
    have hle := Real.log_le_log (by exact_mod_cast hz0_ge1) hz0_le
    rw [Real.log_pow] at hle; push_cast at hle; linarith only [hle]
  have hk1_ge : u ^ ((3 : ℝ) / 4) ≤ ((k + 1 : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one (u / (10000 * Real.log u))
    have hR : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    linarith
  have hE_le : (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) ≤
      (X : ℝ) ^ (-(1 : ℝ) / 25000) := by
    have hfactR : (((k + 1 : ℕ) : ℝ) ^ (k + 1)) ≤ ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) := by
      exact_mod_cast factorial_two_mul_add_one_ge k
    have hlogz_nn : 0 ≤ Real.log (z₀ : ℝ) + 1 := by
      linarith [Real.log_nonneg (by exact_mod_cast hz0_ge1 : (1 : ℝ) ≤ (z₀ : ℝ))]
    have hratio1 : (Real.log (z₀ : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hsq : (Real.log (z₀ : ℝ) + 1) ≤ (Real.log (z₀ : ℝ) + 1) ^ 2 := by
        have h1 : (1 : ℝ) ≤ Real.log (z₀ : ℝ) + 1 := by
          linarith [Real.log_nonneg (by exact_mod_cast hz0_ge1 : (1 : ℝ) ≤ (z₀ : ℝ))]
        nlinarith
      have hsq_le : (Real.log (z₀ : ℝ) + 1) ^ 2 ≤ u ^ ((1 : ℝ) / 4) :=
        (pow_le_pow_left₀ hlogz_nn hlogz0_le 2).trans h30sq
      have hu14_34 : u ^ ((1 : ℝ) / 4) ≤ u ^ ((3 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have hratio2 : (Real.log (z₀ : ℝ) + 1) ^ 2 / ((k + 1 : ℕ) : ℝ) ≤ u ^ (-(1 : ℝ) / 2) := by
      have hsq_le : (Real.log (z₀ : ℝ) + 1) ^ 2 ≤ u ^ ((1 : ℝ) / 4) :=
        (pow_le_pow_left₀ hlogz_nn hlogz0_le 2).trans h30sq
      calc (Real.log (z₀ : ℝ) + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)
          ≤ u ^ ((1 : ℝ) / 4) / u ^ ((3 : ℝ) / 4) :=
            div_le_div₀ (by positivity) hsq_le (by positivity) hk1_ge
        _ = u ^ (-(1 : ℝ) / 2) := by rw [← Real.rpow_sub (by linarith)]; congr 1; norm_num
    have hstep1 : (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) ≤
        (u ^ (-(1 : ℝ) / 2)) ^ k := by
      calc (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
          ≤ (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / (((k + 1 : ℕ) : ℝ) ^ (k + 1)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfactR
        _ = ((Real.log (z₀ : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) *
              ((Real.log (z₀ : ℝ) + 1) ^ 2 / ((k + 1 : ℕ) : ℝ)) ^ k := by
            rw [div_pow, ← pow_mul, mul_comm 2 k, pow_succ, pow_succ]; ring
        _ ≤ 1 * (u ^ (-(1 : ℝ) / 2)) ^ k :=
            mul_le_mul hratio1 (pow_le_pow_left₀ (by positivity) hratio2 k) (by positivity) (by norm_num)
        _ = (u ^ (-(1 : ℝ) / 2)) ^ k := one_mul _
    refine hstep1.trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Real.rpow_def_of_pos (by linarith),
      Real.rpow_def_of_pos hXpos]
    apply Real.exp_le_exp.mpr
    have hlog_pos : 0 < Real.log u := by linarith
    have h9 : (9 : ℝ) / 100000 * u ≤ (k : ℝ) * Real.log u := by
      have hmul := mul_le_mul_of_nonneg_right hk_90 hlog_pos.le
      have heq : (9 : ℝ) / 10 * (u / (10000 * Real.log u)) * Real.log u = (9 : ℝ) / 100000 * u := by
        field_simp [hlog_pos.ne']; ring
      linarith only [hmul, heq]
    have hu_eq : Real.log (X : ℝ) = u := rfl
    rw [hu_eq]; linarith
  have hz0_pow : ((z₀ : ℝ) ^ (2 * k)) ^ 4 ≤ (X : ℝ) ^ ((25 : ℝ) / 1000) := by
    have h1 : ((z₀ : ℝ) ^ (2 * k)) ^ 4 ≤ (u ^ 30) ^ (8 * k) := by
      rw [← pow_mul, show 2 * k * 4 = 8 * k by ring]
      exact pow_le_pow_left₀ (by positivity) hz0_le (8 * k)
    refine h1.trans ?_
    rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hXpos]
    apply Real.exp_le_exp.mpr
    have hk_le : (k : ℝ) ≤ u / (10000 * Real.log u) := Nat.floor_le (by positivity)
    have hlog_pos : 0 < Real.log u := by linarith
    have hprod : Real.log u * ((30 * (8 * k) : ℕ) : ℝ) ≤ (24 : ℝ) / 1000 * u := by
      push_cast
      have h := mul_le_mul_of_nonneg_left hk_le hlog_pos.le
      have heq : Real.log u * (u / (10000 * Real.log u)) = u / 10000 := by
        field_simp [hlog_pos.ne']
      rw [heq] at h; linarith
    have hu_eq : Real.log (X : ℝ) = u := rfl
    rw [hu_eq]; linarith
  exact ⟨hk_ge1, hE_le, hz0_pow⟩

/-- Helper for Piece 3 (the 4-term `Q^(2ε)` bracket) of `eventually_posOffdiagBoundTerm_small`. -/
private lemma posOffdiag_piece3_le {X z₀ M k Q₀ : ℕ}
    (hX100 : 100000 ≤ X) (hlog1000 : (1000 : ℝ) ≤ Real.log (X : ℝ))
    (hX_tiny : (1000000 : ℝ) * (Real.log (X : ℝ)) ^ 100 ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000))
    (hz0_le : (z₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 30)
    (hsqrtz0_ge : (Real.log (X : ℝ)) ^ 15 / 2 ≤ (Nat.sqrt z₀ : ℝ))
    (hQ0_ge_half : (X : ℝ) ^ ((1 : ℝ) / 100000) / 2 ≤ (Q₀ : ℝ))
    (hQ0_le : (Q₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100000))
    (hE_le : (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) ≤
      (X : ℝ) ^ (-(1 : ℝ) / 25000))
    (hz0_pow8 : ((z₀ : ℝ) ^ (2 * k)) ^ 4 ≤ (X : ℝ) ^ ((25 : ℝ) / 1000))
    (hM_ge1 : 1 ≤ M) (hM_hi : (M : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100))
    (hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))
    (hP2_sq_le : (boxP2 X : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2))
    (hQ_leX : ((2 * M : ℕ) : ℝ) ≤ (X : ℝ))
    (hlogQ_le : Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ 2 * Real.log (X : ℝ))
    (hlogP2_le : Real.log (boxP2 X : ℝ) + 1 ≤ 2 * Real.log (X : ℝ)) :
    let ε : ℝ := (1 : ℝ) / 1000000
    let P₂ := boxP2 X
    let Q := 2 * M
    let E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
    (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1) *
      (Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / (Nat.sqrt z₀ : ℝ) +
        Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
          (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) +
        (P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) +
        (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) ^ 2) ≤
      (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10 / 8 := by
  dsimp only
  set ε : ℝ := (1 : ℝ) / 1000000
  set P₂ := boxP2 X
  set Q := 2 * M
  set E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hQ2eps : (Q : ℝ) ^ (2 * ε) ≤ (X : ℝ) ^ ((2 : ℝ) / 1000000) := by
    rw [show 2 * ε = (2 : ℝ) / 1000000 by dsimp only [ε]; norm_num]
    exact Real.rpow_le_rpow (by positivity) hQ_leX (by norm_num)
  have hP2_3eps : (P₂ : ℝ) ^ (3 * ε) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) := by
    calc (P₂ : ℝ) ^ (3 * ε) ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (3 * ε) :=
          Real.rpow_le_rpow (by positivity) hP2_le (by dsimp only [ε]; norm_num)
      _ = (X : ℝ) ^ ((1 : ℝ) / 4 * (3 * ε)) := (Real.rpow_mul hXpos.le _ _).symm
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) := Real.rpow_le_rpow_of_exponent_le hX1R (by dsimp only [ε]; norm_num)
  have hsqrtQ0_le : Real.sqrt (Q₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200000) := by
    calc Real.sqrt (Q₀ : ℝ) ≤ Real.sqrt ((X : ℝ) ^ ((1 : ℝ) / 100000)) := Real.sqrt_le_sqrt hQ0_le
      _ = (X : ℝ) ^ ((1 : ℝ) / 200000) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
  have hsqrtQ0_ge : (X : ℝ) ^ ((1 : ℝ) / 200000) / 2 ≤ Real.sqrt (Q₀ : ℝ) := by
    calc (X : ℝ) ^ ((1 : ℝ) / 200000) / 2
        = Real.sqrt ((X : ℝ) ^ ((1 : ℝ) / 100000) / 4) := by
          rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
            Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]; congr 2; norm_num
      _ ≤ Real.sqrt ((X : ℝ) ^ ((1 : ℝ) / 100000) / 2) :=
          Real.sqrt_le_sqrt (by linarith [Real.rpow_nonneg hXpos.le ((1 : ℝ) / 100000)])
      _ ≤ Real.sqrt (Q₀ : ℝ) := Real.sqrt_le_sqrt hQ0_ge_half
  have hsz2 : (2 : ℝ) ≤ (Nat.sqrt z₀ : ℝ) := by
    have := pow_ge_1000 hlog1000 (n := 15) (by norm_num); linarith
  set B_in : ℝ := (X : ℝ) ^ ((1 : ℝ) / 2) / (64 * (X : ℝ) ^ ((2 : ℝ) / 1000000) * (Real.log (X : ℝ)) ^ 11)
  have hB_ge : (X : ℝ) ^ ((1 : ℝ) / 2 - (3 : ℝ) / 1000000) ≤ B_in := by
    have hlog11 : 64 * (Real.log (X : ℝ)) ^ 11 ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) := by
      have h11 : (Real.log (X : ℝ)) ^ 11 ≤ (Real.log (X : ℝ)) ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hnn : 0 ≤ (Real.log (X : ℝ)) ^ 100 := pow_nonneg (by linarith) 100
      linarith only [h11, hnn, hX_tiny]
    dsimp only [B_in]
    rw [le_div_iff₀ (by positivity)]
    calc (X : ℝ) ^ ((1 : ℝ) / 2 - (3 : ℝ) / 1000000) * (64 * (X : ℝ) ^ ((2 : ℝ) / 1000000) * (Real.log (X : ℝ)) ^ 11)
        = (X : ℝ) ^ ((1 : ℝ) / 2 - (3 : ℝ) / 1000000) * (X : ℝ) ^ ((2 : ℝ) / 1000000) * (64 * (Real.log (X : ℝ)) ^ 11) := by ring
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - (3 : ℝ) / 1000000) * (X : ℝ) ^ ((2 : ℝ) / 1000000) * (X : ℝ) ^ ((1 : ℝ) / 1000000) := by gcongr
      _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; norm_num
  have h3a : Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / (Nat.sqrt z₀ : ℝ) ≤ B_in := by
    have hE2 : E ^ 2 ≤ (X : ℝ) ^ (-(2 : ℝ) / 25000) := by
      have hE_nn : 0 ≤ E := by
        have h1 : (1 : ℝ) ≤ (z₀ : ℝ) := by
          have : (2 : ℝ) ≤ (Nat.sqrt z₀ : ℝ) := hsz2
          have : 2 ≤ Nat.sqrt z₀ := by exact_mod_cast this
          have : 4 ≤ z₀ := by
            have hle := Nat.sqrt_le z₀
            exact le_trans (by norm_num : 4 ≤ 2 * 2) (le_trans (Nat.mul_le_mul this this) hle)
          exact_mod_cast (by omega : 1 ≤ z₀)
        have h2 : 0 ≤ Real.log (z₀ : ℝ) + 1 := by linarith [Real.log_nonneg h1]
        dsimp only [E]; positivity
      calc E ^ 2 ≤ ((X : ℝ) ^ (-(1 : ℝ) / 25000)) ^ 2 := pow_le_pow_left₀ hE_nn hE_le 2
        _ = (X : ℝ) ^ (-(2 : ℝ) / 25000) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
    calc Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / (Nat.sqrt z₀ : ℝ)
        ≤ Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / 1 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 := div_one _
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 200000) * (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ (-(2 : ℝ) / 25000) := by gcongr
      _ = (X : ℝ) ^ ((1 : ℝ) / 200000 + (1 : ℝ) / 2 + -(2 : ℝ) / 25000) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - (3 : ℝ) / 1000000) := Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
      _ ≤ B_in := hB_ge
  have h3b : Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
        (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) ≤ B_in := by
    have hQz : (Q₀ : ℝ) + (z₀ : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 100000) := by
      have h30 : (Real.log (X : ℝ)) ^ 30 ≤ (Real.log (X : ℝ)) ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hX1 : (X : ℝ) ^ ((1 : ℝ) / 1000000) ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) :=
        Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
      linarith
    have hz0_pow4 : ((z₀ : ℝ) ^ (2 * k)) ^ 2 ≤ (X : ℝ) ^ ((25 : ℝ) / 2000) := by
      have hsq : (((z₀ : ℝ) ^ (2 * k)) ^ 2) ^ 2 ≤ ((X : ℝ) ^ ((25 : ℝ) / 2000)) ^ 2 := by
        calc (((z₀ : ℝ) ^ (2 * k)) ^ 2) ^ 2 = ((z₀ : ℝ) ^ (2 * k)) ^ 4 := by ring
          _ ≤ (X : ℝ) ^ ((25 : ℝ) / 1000) := hz0_pow8
          _ = ((X : ℝ) ^ ((25 : ℝ) / 2000)) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
      nlinarith only [hsq, sq_nonneg (((z₀ : ℝ) ^ (2 * k)) ^ 2 - (X : ℝ) ^ ((25 : ℝ) / 2000)),
        Real.rpow_nonneg hXpos.le ((25 : ℝ) / 2000), sq_nonneg ((z₀ : ℝ) ^ (2 * k))]
    have hlog_sq : Real.sqrt (Real.log (P₂ : ℝ) + 1) * (Real.log (P₂ : ℝ) + 1) ≤ (2 * Real.log (X : ℝ)) ^ 2 := by
      have hP2_1 : (1 : ℝ) ≤ (P₂ : ℝ) := by
        have := (box_params_ge hX100).1; have := (box_params_ge hX100).2.1; exact_mod_cast (by omega : 1 ≤ P₂)
      have hge1 : (1 : ℝ) ≤ Real.log (P₂ : ℝ) + 1 := by linarith [Real.log_nonneg hP2_1]
      have hsq_le : Real.sqrt (Real.log (P₂ : ℝ) + 1) ≤ Real.log (P₂ : ℝ) + 1 :=
        Real.sqrt_le_iff.mpr ⟨by linarith only [hge1], by nlinarith only [hge1]⟩
      have h2 := pow_le_pow_left₀ (by linarith only [hge1]) hlogP2_le 2
      nlinarith only [hge1, hsq_le, h2]
    have hconst_le : 4 * (2 * Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) := by
      have h2 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hnn : 0 ≤ (Real.log (X : ℝ)) ^ 100 := pow_nonneg (by linarith) 100
      have hexp : 4 * (2 * Real.log (X : ℝ)) ^ 2 = 16 * (Real.log (X : ℝ)) ^ 2 := by ring
      linarith only [h2, hnn, hexp, hX_tiny]
    have hsqQ : ((X : ℝ) ^ ((1 : ℝ) / 100000)) ^ 2 = (X : ℝ) ^ ((2 : ℝ) / 100000) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
    calc Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
          (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1)
        = Real.sqrt (Q₀ : ℝ) * (Real.sqrt (Real.log (P₂ : ℝ) + 1) * (Real.log (P₂ : ℝ) + 1)) *
            ((Q₀ : ℝ) + (z₀ : ℝ)) ^ 2 * ((z₀ : ℝ) ^ (2 * k)) ^ 2 * (P₂ : ℝ) := by ring
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 200000) * (2 * Real.log (X : ℝ)) ^ 2 *
            (2 * (X : ℝ) ^ ((1 : ℝ) / 100000)) ^ 2 * (X : ℝ) ^ ((25 : ℝ) / 2000) * (X : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
      _ = (4 * (2 * Real.log (X : ℝ)) ^ 2) *
            ((X : ℝ) ^ ((1 : ℝ) / 200000) * ((X : ℝ) ^ ((1 : ℝ) / 100000)) ^ 2 *
              (X : ℝ) ^ ((25 : ℝ) / 2000) * (X : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) *
            ((X : ℝ) ^ ((1 : ℝ) / 200000) * (X : ℝ) ^ ((2 : ℝ) / 100000) *
              (X : ℝ) ^ ((25 : ℝ) / 2000) * (X : ℝ) ^ ((1 : ℝ) / 4)) := by rw [hsqQ]; gcongr
      _ = (X : ℝ) ^ ((1 : ℝ) / 1000000 + (1 : ℝ) / 200000 + (2 : ℝ) / 100000 + (25 : ℝ) / 2000 + (1 : ℝ) / 4) := by
          simp_rw [← mul_assoc, ← Real.rpow_add hXpos]
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - (3 : ℝ) / 1000000) := Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
      _ ≤ B_in := hB_ge
  have h3c : (P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) ≤ B_in := by
    calc (P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ))
        ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) * (X : ℝ) ^ ((1 : ℝ) / 2) / (((X : ℝ) ^ ((1 : ℝ) / 200000) / 2) * 2) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) (mul_le_mul hsqrtQ0_ge hsz2 (by norm_num) (by positivity))
          gcongr
      _ = (X : ℝ) ^ ((1 : ℝ) / 1000000) * (X : ℝ) ^ ((1 : ℝ) / 2) / (X : ℝ) ^ ((1 : ℝ) / 200000) := by ring
      _ = (X : ℝ) ^ ((1 : ℝ) / 1000000 + (1 : ℝ) / 2 - (1 : ℝ) / 200000) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_sub hXpos]
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - (3 : ℝ) / 1000000) := Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
      _ ≤ B_in := hB_ge
  have h3d : (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) ^ 2 ≤ B_in := by
    have hsqQ : Real.sqrt (Q : ℝ) ≤ 2 * (X : ℝ) ^ ((23 : ℝ) / 100) := by
      have hQ_le : (Q : ℝ) ≤ 4 * (X : ℝ) ^ ((46 : ℝ) / 100) := by dsimp only [Q]; push_cast; linarith
      calc Real.sqrt (Q : ℝ) ≤ Real.sqrt (4 * (X : ℝ) ^ ((46 : ℝ) / 100)) := Real.sqrt_le_sqrt hQ_le
        _ = 2 * (X : ℝ) ^ ((23 : ℝ) / 100) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
              Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]; congr 2; norm_num
    have hc : 2 * (2 * Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) := by
      have h2 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hnn : 0 ≤ (Real.log (X : ℝ)) ^ 100 := pow_nonneg (by linarith) 100
      have hexp : 2 * (2 * Real.log (X : ℝ)) ^ 2 = 8 * (Real.log (X : ℝ)) ^ 2 := by ring
      linarith only [h2, hnn, hexp, hX_tiny]
    have hlogP2_nn : 0 ≤ Real.log (P₂ : ℝ) + 1 := by
      have hP2_1 : (1 : ℝ) ≤ (P₂ : ℝ) := by
        have := (box_params_ge hX100).1; have := (box_params_ge hX100).2.1; exact_mod_cast (by omega : 1 ≤ P₂)
      linarith [Real.log_nonneg hP2_1]
    calc (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) ^ 2
        ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) * (2 * (X : ℝ) ^ ((23 : ℝ) / 100)) *
            (X : ℝ) ^ ((1 : ℝ) / 4) * (2 * Real.log (X : ℝ)) ^ 2 := by gcongr
      _ = (2 * (2 * Real.log (X : ℝ)) ^ 2) *
            ((X : ℝ) ^ ((1 : ℝ) / 1000000) * (X : ℝ) ^ ((23 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) *
            ((X : ℝ) ^ ((1 : ℝ) / 1000000) * (X : ℝ) ^ ((23 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr
      _ = (X : ℝ) ^ ((1 : ℝ) / 1000000 + (1 : ℝ) / 1000000 + (23 : ℝ) / 100 + (1 : ℝ) / 4) := by
          simp_rw [← mul_assoc, ← Real.rpow_add hXpos]
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - (3 : ℝ) / 1000000) := Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
      _ ≤ B_in := hB_ge
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by dsimp only [Q]; exact_mod_cast (by omega : 1 ≤ 2 * M)
    linarith [Real.log_nonneg this]
  have hE_nn' : 0 ≤ E := by
    have h1 : (1 : ℝ) ≤ (z₀ : ℝ) := by
      have : 2 ≤ Nat.sqrt z₀ := by exact_mod_cast hsz2
      have : 4 ≤ z₀ := le_trans (by norm_num : 4 ≤ 2 * 2) (le_trans (Nat.mul_le_mul this this) (Nat.sqrt_le z₀))
      exact_mod_cast (by omega : 1 ≤ z₀)
    have h2 : 0 ≤ Real.log (z₀ : ℝ) + 1 := by linarith [Real.log_nonneg h1]
    dsimp only [E]; positivity
  set S4 : ℝ := Real.sqrt (Q₀ : ℝ) * (P₂ : ℝ) ^ 2 * E ^ 2 / (Nat.sqrt z₀ : ℝ) +
      Real.sqrt (Q₀ : ℝ) * Real.sqrt (Real.log (P₂ : ℝ) + 1) *
        (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 2 * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) +
      (P₂ : ℝ) ^ (3 * ε) * (P₂ : ℝ) ^ 2 / (Real.sqrt (Q₀ : ℝ) * (Nat.sqrt z₀ : ℝ)) +
      (P₂ : ℝ) ^ (3 * ε) * Real.sqrt (Q : ℝ) * (P₂ : ℝ) * (Real.log (P₂ : ℝ) + 1) ^ 2
  have hsum4 : S4 ≤ 4 * B_in := by
    dsimp only [S4]
    have h4 := add_le_add (add_le_add (add_le_add h3a h3b) h3c) h3d
    linarith only [h4]
  have hsum_nn : 0 ≤ S4 := by
    have hP2l : 0 ≤ Real.log (P₂ : ℝ) + 1 := by
      have hP2_1 : (1 : ℝ) ≤ (P₂ : ℝ) := by
        have := (box_params_ge hX100).1; have := (box_params_ge hX100).2.1; exact_mod_cast (by omega : 1 ≤ P₂)
      linarith [Real.log_nonneg hP2_1]
    dsimp only [S4]; positivity
  calc (Q : ℝ) ^ (2 * ε) * (M : ℝ) * (Real.log (Q : ℝ) + 1) * S4
      ≤ (X : ℝ) ^ ((2 : ℝ) / 1000000) * (M : ℝ) * (2 * Real.log (X : ℝ)) * (4 * B_in) := by gcongr
    _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10 / 8 := by
        dsimp only [B_in]
        have h1 : (X : ℝ) ^ ((2 : ℝ) / 1000000) ≠ 0 := by positivity
        have h2 : Real.log (X : ℝ) ≠ 0 := by linarith
        field_simp [h1, h2]; ring

/-- Helper for Piece 7 (the L2 square-root term) of `eventually_posOffdiagBoundTerm_small`. -/
private lemma posOffdiag_piece7_le {X z₀ H M k Q₀ : ℕ}
    (hX100 : 100000 ≤ X) (hlog1000 : (1000 : ℝ) ≤ Real.log (X : ℝ))
    (hX_tiny : (1000000 : ℝ) * (Real.log (X : ℝ)) ^ 100 ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000))
    (hz0_le : (z₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 30)
    (hH_le : (H : ℝ) ≤ (Real.log (X : ℝ)) ^ 14)
    (hQ0_ge_half : (X : ℝ) ^ ((1 : ℝ) / 100000) / 2 ≤ (Q₀ : ℝ))
    (hQ0_le : (Q₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100000))
    (hE_nn : 0 ≤ (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ))
    (hE_le : (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) ≤
      (X : ℝ) ^ (-(1 : ℝ) / 25000))
    (hz0_pow8 : ((z₀ : ℝ) ^ (2 * k)) ^ 4 ≤ (X : ℝ) ^ ((25 : ℝ) / 1000))
    (hM_ge1 : 1 ≤ M) (hM_hi : (M : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100))
    (hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))
    (hP2_sq_le : (boxP2 X : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2))
    (hP2_4_le : (boxP2 X : ℝ) ^ 4 ≤ (X : ℝ))
    (hQ4_leX : ((4 * M : ℕ) : ℝ) ≤ (X : ℝ))
    (hlogQ_le : Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ 2 * Real.log (X : ℝ))
    (hlogQ4_le : Real.log ((4 * M : ℕ) : ℝ) + 1 ≤ 2 * Real.log (X : ℝ))
    (hlogP2_le : Real.log (boxP2 X : ℝ) + 1 ≤ 2 * Real.log (X : ℝ))
    (hlogQ0_le : Real.log (Q₀ : ℝ) + 1 ≤ 2 * Real.log (X : ℝ))
    (hQ0_ge2 : 2 ≤ Q₀) :
    let ε : ℝ := (1 : ℝ) / 1000000
    let Q := 2 * M
    let Q4 := 4 * M
    (H : ℝ) ^ 2 * Real.sqrt ((Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) *
      offdiagL2Term ε X z₀ M k Q₀) ≤
      (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10 / 8 := by
  dsimp only
  unfold offdiagL2Term
  dsimp only
  set ε : ℝ := (1 : ℝ) / 1000000
  set P₂ := boxP2 X
  set Q := 2 * M
  set Q4 := 4 * M
  set E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_ge1
  have hlogQ0_nn : 0 ≤ Real.log (Q₀ : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Q₀) : (1 : ℝ) ≤ (Q₀ : ℝ))]
  have hlogP2_nn : 0 ≤ Real.log (P₂ : ℝ) + 1 := by
    have := (box_params_ge hX100).1; have := (box_params_ge hX100).2.1
    linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P₂) : (1 : ℝ) ≤ (P₂ : ℝ))]
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) + 1 := by
    linarith [Real.log_nonneg (by dsimp only [Q]; exact_mod_cast (by omega : 1 ≤ 2 * M) : (1 : ℝ) ≤ (Q : ℝ))]
  have hlogQ4_nn : 0 ≤ Real.log (Q4 : ℝ) + 1 := by
    linarith [Real.log_nonneg (by dsimp only [Q4]; exact_mod_cast (by omega : 1 ≤ 4 * M) : (1 : ℝ) ≤ (Q4 : ℝ))]
  have h7a : (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) ≤
      (X : ℝ) ^ ((1 : ℝ) - (7 : ℝ) / 1000000) := by
    have h1 : (Real.log (Q₀ : ℝ) + 1) ^ 4 ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) := by
      have ha : (Real.log (Q₀ : ℝ) + 1) ^ 4 ≤ 16 * (Real.log (X : ℝ)) ^ 4 := by
        have := pow_le_pow_left₀ hlogQ0_nn hlogQ0_le 4; linarith
      have hb : (Real.log (X : ℝ)) ^ 4 ≤ (Real.log (X : ℝ)) ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hnn : 0 ≤ (Real.log (X : ℝ)) ^ 100 := pow_nonneg (by linarith) 100
      linarith only [ha, hb, hnn, hX_tiny]
    have hP2_25 : (P₂ : ℝ) ^ ((25 : ℝ) / 8) ≤ (X : ℝ) ^ ((25 : ℝ) / 32) := by
      calc (P₂ : ℝ) ^ ((25 : ℝ) / 8) ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((25 : ℝ) / 8) :=
            Real.rpow_le_rpow (by positivity) hP2_le (by norm_num)
        _ = (X : ℝ) ^ ((25 : ℝ) / 32) := by rw [← Real.rpow_mul hXpos.le]; congr 1; norm_num
    have hQ06 : (Q₀ : ℝ) ^ 6 ≤ (X : ℝ) ^ ((6 : ℝ) / 100000) := by
      calc (Q₀ : ℝ) ^ 6 ≤ ((X : ℝ) ^ ((1 : ℝ) / 100000)) ^ 6 := pow_le_pow_left₀ (by positivity) hQ0_le 6
        _ = (X : ℝ) ^ ((6 : ℝ) / 100000) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
    calc (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8)
        ≤ (X : ℝ) ^ ((6 : ℝ) / 100000) * (X : ℝ) ^ ((1 : ℝ) / 1000000) * (X : ℝ) ^ ((25 : ℝ) / 32) := by gcongr
      _ = (X : ℝ) ^ ((6 : ℝ) / 100000 + (1 : ℝ) / 1000000 + (25 : ℝ) / 32) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      _ ≤ (X : ℝ) ^ ((1 : ℝ) - (7 : ℝ) / 1000000) := Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
  have h7b : (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 ≤ (X : ℝ) ^ ((1 : ℝ) - (7 : ℝ) / 1000000) := by
    have hE4 : E ^ 4 ≤ (X : ℝ) ^ (-(4 : ℝ) / 25000) := by
      calc E ^ 4 ≤ ((X : ℝ) ^ (-(1 : ℝ) / 25000)) ^ 4 := pow_le_pow_left₀ hE_nn hE_le 4
        _ = (X : ℝ) ^ (-(4 : ℝ) / 25000) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
    calc (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4
        = (Q₀ : ℝ) * (P₂ : ℝ) ^ 4 * E ^ 4 := by ring
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) * (X : ℝ) * (X : ℝ) ^ (-(4 : ℝ) / 25000) := by gcongr
      _ = (X : ℝ) ^ ((1 : ℝ) / 100000 + 1 + -(4 : ℝ) / 25000) := by
          rw [Real.rpow_add hXpos, Real.rpow_add hXpos, Real.rpow_one]
      _ ≤ (X : ℝ) ^ ((1 : ℝ) - (7 : ℝ) / 1000000) := Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
  have h7c : (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 ≤
      (X : ℝ) ^ ((1 : ℝ) - (7 : ℝ) / 1000000) := by
    have hQz : (Q₀ : ℝ) + (z₀ : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 100000) := by
      have h30 : (Real.log (X : ℝ)) ^ 30 ≤ (Real.log (X : ℝ)) ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hX1 : (X : ℝ) ^ ((1 : ℝ) / 1000000) ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) :=
        Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
      linarith
    have hc : 16 * (2 * Real.log (X : ℝ)) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) := by
      have h1 : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 100 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have h4 : ((X : ℝ) ^ ((1 : ℝ) / 100000)) ^ 4 = (X : ℝ) ^ ((4 : ℝ) / 100000) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
    calc (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4
        = (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * ((Q₀ : ℝ) + (z₀ : ℝ)) ^ 4 * ((z₀ : ℝ) ^ (2 * k)) ^ 4 := by ring
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) * (2 * Real.log (X : ℝ)) * (2 * (X : ℝ) ^ ((1 : ℝ) / 100000)) ^ 4 *
            (X : ℝ) ^ ((25 : ℝ) / 1000) := by gcongr
      _ = (16 * (2 * Real.log (X : ℝ))) *
            ((X : ℝ) ^ ((1 : ℝ) / 100000) * ((X : ℝ) ^ ((1 : ℝ) / 100000)) ^ 4 * (X : ℝ) ^ ((25 : ℝ) / 1000)) := by ring
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) *
            ((X : ℝ) ^ ((1 : ℝ) / 100000) * (X : ℝ) ^ ((4 : ℝ) / 100000) * (X : ℝ) ^ ((25 : ℝ) / 1000)) := by
          rw [h4]; gcongr
      _ = (X : ℝ) ^ ((1 : ℝ) / 1000000 + (1 : ℝ) / 100000 + (4 : ℝ) / 100000 + (25 : ℝ) / 1000) := by
          simp_rw [← mul_assoc, ← Real.rpow_add hXpos]
      _ ≤ (X : ℝ) ^ ((1 : ℝ) - (7 : ℝ) / 1000000) := Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
  have h7d : (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q4 : ℝ) * (P₂ : ℝ) ^ 2) ≤
      (X : ℝ) ^ ((1 : ℝ) - (7 : ℝ) / 1000000) := by
    have hP2_6eps : (P₂ : ℝ) ^ (6 * ε) ≤ (X : ℝ) ^ ((2 : ℝ) / 1000000) := by
      calc (P₂ : ℝ) ^ (6 * ε) ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ (6 * ε) :=
            Real.rpow_le_rpow (by positivity) hP2_le (by dsimp only [ε]; norm_num)
        _ = (X : ℝ) ^ ((1 : ℝ) / 4 * (6 * ε)) := (Real.rpow_mul hXpos.le _ _).symm
        _ ≤ (X : ℝ) ^ ((2 : ℝ) / 1000000) := Real.rpow_le_rpow_of_exponent_le hX1R (by dsimp only [ε]; norm_num)
    have h7d1 : (P₂ : ℝ) ^ 4 / (Q₀ : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 100000) := by
      calc (P₂ : ℝ) ^ 4 / (Q₀ : ℝ) ≤ (X : ℝ) / ((X : ℝ) ^ ((1 : ℝ) / 100000) / 2) :=
            div_le_div₀ (by positivity) hP2_4_le (by positivity) hQ0_ge_half
        _ = 2 * ((X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 100000)) := by ring
        _ = 2 * (X : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 100000) := by
            rw [Real.rpow_sub hXpos, Real.rpow_one]
    have h4_le : (4 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) := by
      have := pow_ge_1000 hlog1000 (n := 100) (by norm_num); linarith
    have h7d2 : (Q4 : ℝ) * (P₂ : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 100000) := by
      have hQ4_hi : (Q4 : ℝ) ≤ 4 * (X : ℝ) ^ ((46 : ℝ) / 100) := by dsimp only [Q4]; push_cast; linarith
      calc (Q4 : ℝ) * (P₂ : ℝ) ^ 2
          ≤ (4 * (X : ℝ) ^ ((46 : ℝ) / 100)) * (X : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) * (X : ℝ) ^ ((46 : ℝ) / 100) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
            gcongr
        _ = (X : ℝ) ^ ((1 : ℝ) / 1000000 + (46 : ℝ) / 100 + (1 : ℝ) / 2) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
        _ ≤ (X : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 100000) := Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
    calc (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q4 : ℝ) * (P₂ : ℝ) ^ 2)
        ≤ (X : ℝ) ^ ((2 : ℝ) / 1000000) * (3 * (X : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 100000)) := by
          have : (P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q4 : ℝ) * (P₂ : ℝ) ^ 2 ≤ 3 * (X : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 100000) := by
            linarith [h7d1, h7d2]
          gcongr
      _ = 3 * ((X : ℝ) ^ ((2 : ℝ) / 1000000) * (X : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 100000)) := by ring
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) * ((X : ℝ) ^ ((2 : ℝ) / 1000000) * (X : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 100000)) := by
          have : (3 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) := by linarith
          gcongr
      _ = (X : ℝ) ^ ((1 : ℝ) / 1000000 + (2 : ℝ) / 1000000 + ((1 : ℝ) - (1 : ℝ) / 100000)) := by
          simp_rw [← mul_assoc, ← Real.rpow_add hXpos]
      _ = (X : ℝ) ^ ((1 : ℝ) - (7 : ℝ) / 1000000) := by congr 1; norm_num
  have h7e : (Q4 : ℝ) * (Real.log (Q4 : ℝ) + 1) ^ 4 ≤ (X : ℝ) ^ ((1 : ℝ) - (7 : ℝ) / 1000000) := by
    have h4 : (Real.log (Q4 : ℝ) + 1) ^ 4 ≤ 16 * (Real.log (X : ℝ)) ^ 4 := by
      have := pow_le_pow_left₀ hlogQ4_nn hlogQ4_le 4; linarith
    have hc : 64 * (Real.log (X : ℝ)) ^ 4 ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) := by
      have h4' : (Real.log (X : ℝ)) ^ 4 ≤ (Real.log (X : ℝ)) ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hnn : 0 ≤ (Real.log (X : ℝ)) ^ 100 := pow_nonneg (by linarith) 100
      linarith only [h4', hnn, hX_tiny]
    have hQ4_hi : (Q4 : ℝ) ≤ 4 * (X : ℝ) ^ ((46 : ℝ) / 100) := by dsimp only [Q4]; push_cast; linarith
    calc (Q4 : ℝ) * (Real.log (Q4 : ℝ) + 1) ^ 4
        ≤ (4 * (X : ℝ) ^ ((46 : ℝ) / 100)) * (16 * (Real.log (X : ℝ)) ^ 4) := by gcongr
      _ = (64 * (Real.log (X : ℝ)) ^ 4) * (X : ℝ) ^ ((46 : ℝ) / 100) := by ring
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) * (X : ℝ) ^ ((46 : ℝ) / 100) := by gcongr
      _ = (X : ℝ) ^ ((1 : ℝ) / 1000000 + (46 : ℝ) / 100) := (Real.rpow_add hXpos _ _).symm
      _ ≤ (X : ℝ) ^ ((1 : ℝ) - (7 : ℝ) / 1000000) := Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
  have hQ4_4eps : (Q4 : ℝ) ^ ε * (Q4 : ℝ) ^ (3 * ε) ≤ (X : ℝ) ^ ((4 : ℝ) / 1000000) := by
    have hQ4_pos : (0 : ℝ) < (Q4 : ℝ) := by dsimp only [Q4]; positivity
    rw [← Real.rpow_add hQ4_pos, show ε + 3 * ε = (4 : ℝ) / 1000000 by dsimp only [ε]; norm_num]
    exact Real.rpow_le_rpow hQ4_pos.le hQ4_leX (by norm_num)
  set S5 : ℝ := (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) +
      (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
      (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
      (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q4 : ℝ) * (P₂ : ℝ) ^ 2) +
      (Q4 : ℝ) * (Real.log (Q4 : ℝ) + 1) ^ 4
  have hrad : (Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) *
        ((Q4 : ℝ) ^ (3 * ε) * (Real.log (Q4 : ℝ) + 1) * S5) ≤
      (M : ℝ) ^ 2 * (X : ℝ) ^ ((1 : ℝ) - (2 : ℝ) / 1000000) := by
    have hc : 20 * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) := by
      have h2 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hnn : 0 ≤ (Real.log (X : ℝ)) ^ 100 := pow_nonneg (by linarith) 100
      linarith only [h2, hnn, hX_tiny]
    have hsum5 : S5 ≤ 5 * (X : ℝ) ^ ((1 : ℝ) - (7 : ℝ) / 1000000) := by
      dsimp only [S5]; linarith only [h7a, h7b, h7c, h7d, h7e]
    have hsum5_nn : 0 ≤ S5 := by dsimp only [S5]; positivity
    calc (Q4 : ℝ) ^ ε * (M : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) *
            ((Q4 : ℝ) ^ (3 * ε) * (Real.log (Q4 : ℝ) + 1) * S5)
        = (M : ℝ) ^ 2 * ((Q4 : ℝ) ^ ε * (Q4 : ℝ) ^ (3 * ε)) *
            ((Real.log (Q : ℝ) + 1) * (Real.log (Q4 : ℝ) + 1)) * S5 := by ring
      _ ≤ (M : ℝ) ^ 2 * (X : ℝ) ^ ((4 : ℝ) / 1000000) * ((2 * Real.log (X : ℝ)) * (2 * Real.log (X : ℝ))) *
            (5 * (X : ℝ) ^ ((1 : ℝ) - (7 : ℝ) / 1000000)) := by gcongr
      _ = (M : ℝ) ^ 2 * (20 * (Real.log (X : ℝ)) ^ 2) *
            ((X : ℝ) ^ ((4 : ℝ) / 1000000) * (X : ℝ) ^ ((1 : ℝ) - (7 : ℝ) / 1000000)) := by ring
      _ ≤ (M : ℝ) ^ 2 * (X : ℝ) ^ ((1 : ℝ) / 1000000) *
            ((X : ℝ) ^ ((4 : ℝ) / 1000000) * (X : ℝ) ^ ((1 : ℝ) - (7 : ℝ) / 1000000)) := by gcongr
      _ = (M : ℝ) ^ 2 * (X : ℝ) ^ ((1 : ℝ) - (2 : ℝ) / 1000000) := by
          rw [mul_assoc, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 2; norm_num
  have hsq_rad : Real.sqrt ((M : ℝ) ^ 2 * (X : ℝ) ^ ((1 : ℝ) - (2 : ℝ) / 1000000)) =
      (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / 1000000) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]
    congr 2; norm_num
  have hH2_small : 8 * (H : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10 ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) := by
    have h38 : (Real.log (X : ℝ)) ^ 38 ≤ (Real.log (X : ℝ)) ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hnn : 0 ≤ (Real.log (X : ℝ)) ^ 100 := pow_nonneg (by linarith) 100
    calc 8 * (H : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10
        ≤ 8 * ((Real.log (X : ℝ)) ^ 14) ^ 2 * (Real.log (X : ℝ)) ^ 10 := by gcongr
      _ = 8 * (Real.log (X : ℝ)) ^ 38 := by ring
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) := by linarith only [h38, hnn, hX_tiny]
  rw [div_div, le_div_iff₀ (by positivity)]
  calc (H : ℝ) ^ 2 * Real.sqrt _ * ((Real.log (X : ℝ)) ^ 10 * 8)
      ≤ (H : ℝ) ^ 2 * Real.sqrt ((M : ℝ) ^ 2 * (X : ℝ) ^ ((1 : ℝ) - (2 : ℝ) / 1000000)) *
          ((Real.log (X : ℝ)) ^ 10 * 8) := by gcongr
    _ = (8 * (H : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 10) *
          ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / 1000000)) := by rw [hsq_rad]; ring
    _ ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) * ((M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / 1000000)) := by gcongr
    _ = (M : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 1000000) * (X : ℝ) ^ ((1 : ℝ) / 2 - (1 : ℝ) / 1000000)) := by ring
    _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hXpos]; congr 2; norm_num

/-- Elementary `boxP1` / `boxP2` asymptotic bounds for `X ≥ 100000` with `X^(1/4) ≥ 1000`. -/
private lemma boxP1_P2_bounds {X : ℕ} (hX100 : 100000 ≤ X)
    (hX14_big : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4)) :
    (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) ∧
    (boxP2 X : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) ∧
    (boxP2 X : ℝ) ^ 4 ≤ (X : ℝ) ∧
    (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ (boxP1 X : ℝ) ∧
    (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
    unfold boxP2
    have h1 : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) ≤
        (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by exact_mod_cast Nat.div_le_self _ 2
    exact h1.trans (Nat.floor_le (by positivity))
  have hP2_sq_le : (boxP2 X : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
    calc (boxP2 X : ℝ) ^ 2 ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ (by positivity) hP2_le 2
      _ = (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
  have hP2_4_le : (boxP2 X : ℝ) ^ 4 ≤ (X : ℝ) := by
    calc (boxP2 X : ℝ) ^ 4 ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) hP2_le 4
      _ = (X : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
  have hP1_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ (boxP1 X : ℝ) := by
    unfold boxP1
    have hfl := Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 4))
    have hm := Nat.div_add_mod (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) 4
    have hlt := Nat.mod_lt (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) (by norm_num : 0 < 4)
    have hmR : 4 * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) +
        ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 4 : ℕ) : ℝ) =
        (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by exact_mod_cast hm
    have hltR : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 4 : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast (by omega : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 4 ≤ 3)
    linarith only [hfl, hmR, hltR, hX14_big]
  have hP2_sub_P1 : (X : ℝ) ^ ((1 : ℝ) / 4) / 8 ≤ ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) := by
    have hp := box_params_ge hX100
    have hP2_ge : (X : ℝ) ^ ((1 : ℝ) / 4) / 2 - 2 ≤ (boxP2 X : ℝ) := by
      unfold boxP2
      have hfl := Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 4))
      have hm := Nat.div_add_mod (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) 2
      have hlt := Nat.mod_lt (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4))) (by norm_num : 0 < 2)
      have hmR : 2 * ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 2 : ℕ) : ℝ) +
          ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 2 : ℕ) : ℝ) =
          (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) := by exact_mod_cast hm
      have hltR : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 2 : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast (by omega : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) % 2 ≤ 1)
      linarith only [hfl, hmR, hltR]
    have hP1_le : (boxP1 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / 4 := by
      unfold boxP1
      have hdiv : ((Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) / 4 : ℕ) : ℝ) ≤
          (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) : ℝ) / 4 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self _ 4
      have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))
      linarith only [hdiv, hfl]
    have hsub : boxP1 X - 1 ≤ boxP2 X := by omega
    rw [Nat.cast_sub hsub, Nat.cast_sub (by omega : 1 ≤ boxP1 X), Nat.cast_one]
    linarith only [hP2_ge, hP1_le, hX14_big]
  exact ⟨hP2_le, hP2_sq_le, hP2_4_le, hP1_ge, hP2_sub_P1⟩

/-- Helper for Pieces 1, 2, 4, 5, 6 of `eventually_posOffdiagBoundTerm_small`. -/
private lemma posOffdiag_pieces_12456_le {X z₀ H M : ℕ}
    (hX100 : 100000 ≤ X) (hlog1000 : (1000 : ℝ) ≤ Real.log (X : ℝ))
    (hX_tiny : (1000000 : ℝ) * (Real.log (X : ℝ)) ^ 100 ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000))
    (hz0_ge_half : (Real.log (X : ℝ)) ^ 30 / 2 ≤ (z₀ : ℝ))
    (hsqrtz0_ge : (Real.log (X : ℝ)) ^ 15 / 2 ≤ (Nat.sqrt z₀ : ℝ))
    (hH_ge1 : 1 ≤ H)
    (hH_ge_half : (Real.log (X : ℝ)) ^ 14 / 2 ≤ (H : ℝ))
    (hH_le : (H : ℝ) ≤ (Real.log (X : ℝ)) ^ 14)
    (hM_ge1 : 1 ≤ M) (hM_hi : (M : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100))
    (hP2_le : (boxP2 X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4))
    (hP2_sq_le : (boxP2 X : ℝ) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 2))
    (hlogQ_le : Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ 2 * Real.log (X : ℝ))
    (hlogQ4_le : Real.log ((4 * M : ℕ) : ℝ) + 1 ≤ 2 * Real.log (X : ℝ)) :
    let P₂ := boxP2 X
    let W : ℕ := (P₂ - (boxP1 X - 1)) / H + 1
    let Q := 2 * M
    let Q4 := 4 * M
    let T : ℝ := (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10
    (M : ℝ) ^ 2 ≤ T / 8 ∧
    (M : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 / (Nat.sqrt z₀ : ℝ) ≤ T / 8 ∧
    (M : ℝ) * (H : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 4 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2 ≤ T / 8 ∧
    (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 2 ≤ T / 8 ∧
    (M : ℝ) * (H : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 3 * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) ≤ T / 8 := by
  dsimp only
  set P₂ := boxP2 X
  set W : ℕ := (P₂ - (boxP1 X - 1)) / H + 1
  set Q := 2 * M
  set Q4 := 4 * M
  set T : ℝ := (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hlog1000]
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog1000]
  have hlog100_nn : 0 ≤ (Real.log (X : ℝ)) ^ 100 := pow_nonneg hlog_pos.le 100
  have hW_le : (W : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ) := by
    have h1 : (W : ℝ) ≤ ((P₂ : ℝ) / (H : ℝ)) + 1 := by
      dsimp only [W]; push_cast
      have hdiv : (((P₂ - (boxP1 X - 1)) / H : ℕ) : ℝ) ≤ (P₂ : ℝ) / (H : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hH_ge1)]
        exact_mod_cast (Nat.div_mul_le_self _ H).trans (Nat.sub_le _ _)
      linarith only [hdiv]
    have hH_le_X14 : (H : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
      have h14 : (Real.log (X : ℝ)) ^ 14 ≤ (Real.log (X : ℝ)) ^ 100 := pow_le_pow_right₀ hlog1 (by norm_num)
      have hX14 : (X : ℝ) ^ ((1 : ℝ) / 1000000) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
      linarith only [hH_le, h14, hlog100_nn, hX_tiny, hX14]
    have h1_le : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ) := (one_le_div (by exact_mod_cast hH_ge1)).mpr hH_le_X14
    have hPH : (P₂ : ℝ) / (H : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ) :=
      div_le_div_of_nonneg_right hP2_le (by positivity)
    have hsum : (X : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ) + (X : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ) =
        2 * (X : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ) := by ring
    linarith only [h1, h1_le, hPH, hsum]
  have hHW : (H : ℝ) * (W : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 4) := by
    have hmul := mul_le_mul_of_nonneg_left hW_le (by positivity : (0 : ℝ) ≤ (H : ℝ))
    have hHne : (H : ℝ) ≠ 0 := by exact_mod_cast (by omega : H ≠ 0)
    field_simp [hHne] at hmul; linarith only [hmul]
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) + 1 := by
    have h := Real.log_nonneg (by dsimp only [Q]; exact_mod_cast (by omega : 1 ≤ 2 * M) : (1 : ℝ) ≤ (Q : ℝ))
    linarith only [h]
  have hlogQ4_nn : 0 ≤ Real.log (Q4 : ℝ) + 1 := by
    have h := Real.log_nonneg (by dsimp only [Q4]; exact_mod_cast (by omega : 1 ≤ 4 * M) : (1 : ℝ) ≤ (Q4 : ℝ))
    linarith only [h]
  have hP1 : (M : ℝ) ^ 2 ≤ T / 8 := by
    have hgap : 8 * (Real.log (X : ℝ)) ^ 10 ≤ (X : ℝ) ^ ((4 : ℝ) / 100) := by
      have h10 : (Real.log (X : ℝ)) ^ 10 ≤ (Real.log (X : ℝ)) ^ 100 := pow_le_pow_right₀ hlog1 (by norm_num)
      have hX4 : (X : ℝ) ^ ((1 : ℝ) / 1000000) ≤ (X : ℝ) ^ ((4 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
      linarith only [h10, hlog100_nn, hX_tiny, hX4]
    have hm : (X : ℝ) ^ ((46 : ℝ) / 100) * (X : ℝ) ^ ((4 : ℝ) / 100) = (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hXpos]; congr 1; norm_num
    dsimp only [T]; rw [div_div, le_div_iff₀ (by positivity)]
    calc (M : ℝ) ^ 2 * ((Real.log (X : ℝ)) ^ 10 * 8)
        = (M : ℝ) * ((M : ℝ) * (8 * (Real.log (X : ℝ)) ^ 10)) := by ring
      _ ≤ (M : ℝ) * ((X : ℝ) ^ ((46 : ℝ) / 100) * (X : ℝ) ^ ((4 : ℝ) / 100)) := by gcongr
      _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) := by rw [hm]
  have hP2_piece : (M : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 / (Nat.sqrt z₀ : ℝ) ≤ T / 8 := by
    have hlog2 : (Real.log (Q : ℝ) + 1) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
      have h := pow_le_pow_left₀ hlogQ_nn hlogQ_le 2
      have h2 : (2 * Real.log (X : ℝ)) ^ 2 = 4 * (Real.log (X : ℝ)) ^ 2 := by ring
      linarith only [h, h2]
    have hfrac : (4 * (Real.log (X : ℝ)) ^ 2) / ((Real.log (X : ℝ)) ^ 15 / 2) ≤
        1 / (8 * (Real.log (X : ℝ)) ^ 10) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 := pow_ge_1000 hlog1000 (n := 3) (by norm_num)
      have h12 : 4 * (Real.log (X : ℝ)) ^ 2 * (8 * (Real.log (X : ℝ)) ^ 10) * 2 = 64 * (Real.log (X : ℝ)) ^ 12 := by ring
      have h15 : (Real.log (X : ℝ)) ^ 15 = (Real.log (X : ℝ)) ^ 3 * (Real.log (X : ℝ)) ^ 12 := by ring
      nlinarith only [h3, h12, h15, pow_nonneg hlog_pos.le 12]
    dsimp only [T]
    calc (M : ℝ) * (P₂ : ℝ) ^ 2 * (Real.log (Q : ℝ) + 1) ^ 2 / (Nat.sqrt z₀ : ℝ)
        ≤ (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (4 * (Real.log (X : ℝ)) ^ 2) / ((Real.log (X : ℝ)) ^ 15 / 2) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hsqrtz0_ge; gcongr
      _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * ((4 * (Real.log (X : ℝ)) ^ 2) / ((Real.log (X : ℝ)) ^ 15 / 2)) := by ring
      _ ≤ (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (1 / (8 * (Real.log (X : ℝ)) ^ 10)) := by gcongr
      _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10 / 8 := by ring
  have hP4 : (M : ℝ) * (H : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 4 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2 ≤ T / 8 := by
    have hHW_le : (H : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 2) ≤ 5 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by
      have h1 : (H : ℝ) * ((W : ℝ) / (z₀ : ℝ)) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by
        calc (H : ℝ) * ((W : ℝ) / (z₀ : ℝ)) = ((H : ℝ) * (W : ℝ)) / (z₀ : ℝ) := by ring
          _ ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 4)) / ((Real.log (X : ℝ)) ^ 30 / 2) :=
              div_le_div₀ (by positivity) hHW (by positivity) hz0_ge_half
          _ = 4 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by ring
      have h2 : 2 * (H : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by
        rw [le_div_iff₀ (by positivity)]
        have h44 : (Real.log (X : ℝ)) ^ 44 ≤ (Real.log (X : ℝ)) ^ 100 := pow_le_pow_right₀ hlog1 (by norm_num)
        have hX14 : (X : ℝ) ^ ((1 : ℝ) / 1000000) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
        calc 2 * (H : ℝ) * (Real.log (X : ℝ)) ^ 30
            ≤ 2 * (Real.log (X : ℝ)) ^ 14 * (Real.log (X : ℝ)) ^ 30 := by gcongr
          _ = 2 * (Real.log (X : ℝ)) ^ 44 := by ring
          _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by linarith only [h44, hlog100_nn, hX_tiny, hX14]
      have hexp : (H : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 2) = (H : ℝ) * ((W : ℝ) / (z₀ : ℝ)) + 2 * (H : ℝ) := by ring
      have hsum : 4 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 +
          (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 =
          5 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by ring
      linarith only [h1, h2, hexp, hsum]
    have hsq : (H : ℝ) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2 ≤
        25 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 60 := by
      calc (H : ℝ) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2
          = ((H : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 2)) ^ 2 := by ring
        _ ≤ (5 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hHW_le 2
        _ = 25 * ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 / (Real.log (X : ℝ)) ^ 60 := by ring
        _ = 25 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 60 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
    have hlog4 : (Real.log (Q4 : ℝ) + 1) ^ 4 ≤ 16 * (Real.log (X : ℝ)) ^ 4 := by
      have h := pow_le_pow_left₀ hlogQ4_nn hlogQ4_le 4
      have h2 : (2 * Real.log (X : ℝ)) ^ 4 = 16 * (Real.log (X : ℝ)) ^ 4 := by ring
      linarith only [h, h2]
    have hsmall : 16 * (Real.log (X : ℝ)) ^ 4 * (25 / (Real.log (X : ℝ)) ^ 60) ≤
        1 / (8 * (Real.log (X : ℝ)) ^ 10) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h46 := pow_ge_million hlog1000 (n := 46) (by norm_num)
      have h14 : 16 * (Real.log (X : ℝ)) ^ 4 * 25 * (8 * (Real.log (X : ℝ)) ^ 10) = 3200 * (Real.log (X : ℝ)) ^ 14 := by ring
      have h60 : (Real.log (X : ℝ)) ^ 60 = (Real.log (X : ℝ)) ^ 46 * (Real.log (X : ℝ)) ^ 14 := by ring
      nlinarith only [h46, h14, h60, pow_nonneg hlog_pos.le 14]
    dsimp only [T]
    calc (M : ℝ) * (H : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 4 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2
        = (M : ℝ) * (Real.log (Q4 : ℝ) + 1) ^ 4 * ((H : ℝ) ^ 2 * ((W : ℝ) / (z₀ : ℝ) + 2) ^ 2) := by ring
      _ ≤ (M : ℝ) * (16 * (Real.log (X : ℝ)) ^ 4) * (25 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 60) := by gcongr
      _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (16 * (Real.log (X : ℝ)) ^ 4 * (25 / (Real.log (X : ℝ)) ^ 60)) := by ring
      _ ≤ (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (1 / (8 * (Real.log (X : ℝ)) ^ 10)) := by gcongr
      _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10 / 8 := by ring
  have hP5 : (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 2 ≤ T / 8 := by
    have hHW2 : (H : ℝ) * (W : ℝ) ^ 2 ≤ 8 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 14 := by
      have hW2 : (W : ℝ) ^ 2 ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2) / (H : ℝ) ^ 2 := by
        calc (W : ℝ) ^ 2 ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 4) / (H : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hW_le 2
          _ = 4 * ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 / (H : ℝ) ^ 2 := by ring
          _ = 4 * (X : ℝ) ^ ((1 : ℝ) / 2) / (H : ℝ) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      have hHne : (H : ℝ) ≠ 0 := by exact_mod_cast (by omega : H ≠ 0)
      calc (H : ℝ) * (W : ℝ) ^ 2 ≤ (H : ℝ) * (4 * (X : ℝ) ^ ((1 : ℝ) / 2) / (H : ℝ) ^ 2) := by gcongr
        _ = 4 * (X : ℝ) ^ ((1 : ℝ) / 2) / (H : ℝ) := by field_simp [hHne]
        _ ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2) / ((Real.log (X : ℝ)) ^ 14 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hH_ge_half
        _ = 8 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 14 := by ring
    have hlog2 : (Real.log (Q4 : ℝ) + 1) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
      have h := pow_le_pow_left₀ hlogQ4_nn hlogQ4_le 2
      have h2 : (2 * Real.log (X : ℝ)) ^ 2 = 4 * (Real.log (X : ℝ)) ^ 2 := by ring
      linarith only [h, h2]
    have hsmall : 8 * 4 * (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ 14 ≤ 1 / (8 * (Real.log (X : ℝ)) ^ 10) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 := pow_ge_million hlog1000 (n := 2) (by norm_num)
      have h12 : 8 * 4 * (Real.log (X : ℝ)) ^ 2 * (8 * (Real.log (X : ℝ)) ^ 10) = 256 * (Real.log (X : ℝ)) ^ 12 := by ring
      have h14 : (Real.log (X : ℝ)) ^ 14 = (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ 12 := by ring
      nlinarith only [h2, h12, h14, pow_nonneg hlog_pos.le 12]
    dsimp only [T]
    calc (M : ℝ) * (H : ℝ) * (W : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 2
        = (M : ℝ) * ((H : ℝ) * (W : ℝ) ^ 2) * (Real.log (Q4 : ℝ) + 1) ^ 2 := by ring
      _ ≤ (M : ℝ) * (8 * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 14) * (4 * (Real.log (X : ℝ)) ^ 2) := by gcongr
      _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (8 * 4 * (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ 14) := by ring
      _ ≤ (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (1 / (8 * (Real.log (X : ℝ)) ^ 10)) := by gcongr
      _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10 / 8 := by ring
  have hP6 : (M : ℝ) * (H : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 3 * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) ≤ T / 8 := by
    have hHW2 : (H : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) ≤ 5 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by
      have h1 : (H : ℝ) * ((W : ℝ) / (z₀ : ℝ)) ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by
        calc (H : ℝ) * ((W : ℝ) / (z₀ : ℝ)) = ((H : ℝ) * (W : ℝ)) / (z₀ : ℝ) := by ring
          _ ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 4)) / ((Real.log (X : ℝ)) ^ 30 / 2) :=
              div_le_div₀ (by positivity) hHW (by positivity) hz0_ge_half
          _ = 4 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by ring
      have h2 : (H : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by
        rw [le_div_iff₀ (by positivity)]
        have h44 : (Real.log (X : ℝ)) ^ 44 ≤ (Real.log (X : ℝ)) ^ 100 := pow_le_pow_right₀ hlog1 (by norm_num)
        have hX14 : (X : ℝ) ^ ((1 : ℝ) / 1000000) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
        calc (H : ℝ) * (Real.log (X : ℝ)) ^ 30
            ≤ (Real.log (X : ℝ)) ^ 14 * (Real.log (X : ℝ)) ^ 30 := by gcongr
          _ = (Real.log (X : ℝ)) ^ 44 := by ring
          _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by linarith only [h44, hlog100_nn, hX_tiny, hX14]
      have hexp : (H : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1) = (H : ℝ) * ((W : ℝ) / (z₀ : ℝ)) + (H : ℝ) := by ring
      have hsum : 4 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 +
          (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 =
          5 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30 := by ring
      linarith only [h1, h2, hexp, hsum]
    have hlog3 : (Real.log (Q4 : ℝ) + 1) ^ 3 ≤ 8 * (Real.log (X : ℝ)) ^ 3 := by
      have h := pow_le_pow_left₀ hlogQ4_nn hlogQ4_le 3
      have h2 : (2 * Real.log (X : ℝ)) ^ 3 = 8 * (Real.log (X : ℝ)) ^ 3 := by ring
      linarith only [h, h2]
    have hsmall : 8 * 10 * (Real.log (X : ℝ)) ^ 3 / (Real.log (X : ℝ)) ^ 30 ≤ 1 / (8 * (Real.log (X : ℝ)) ^ 10) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h17 := pow_ge_1000 hlog1000 (n := 17) (by norm_num)
      have h13 : 8 * 10 * (Real.log (X : ℝ)) ^ 3 * (8 * (Real.log (X : ℝ)) ^ 10) = 640 * (Real.log (X : ℝ)) ^ 13 := by ring
      have h30 : (Real.log (X : ℝ)) ^ 30 = (Real.log (X : ℝ)) ^ 17 * (Real.log (X : ℝ)) ^ 13 := by ring
      nlinarith only [h17, h13, h30, pow_nonneg hlog_pos.le 13]
    dsimp only [T]
    calc (M : ℝ) * (H : ℝ) ^ 2 * (Real.log (Q4 : ℝ) + 1) ^ 3 * (W : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)
        = (M : ℝ) * (Real.log (Q4 : ℝ) + 1) ^ 3 * ((H : ℝ) * (W : ℝ)) * ((H : ℝ) * ((W : ℝ) / (z₀ : ℝ) + 1)) := by ring
      _ ≤ (M : ℝ) * (8 * (Real.log (X : ℝ)) ^ 3) * (2 * (X : ℝ) ^ ((1 : ℝ) / 4)) *
            (5 * (X : ℝ) ^ ((1 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 30) := by gcongr
      _ = (M : ℝ) * ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 * (8 * 10 * (Real.log (X : ℝ)) ^ 3 / (Real.log (X : ℝ)) ^ 30) := by ring
      _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (8 * 10 * (Real.log (X : ℝ)) ^ 3 / (Real.log (X : ℝ)) ^ 30) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      _ ≤ (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) * (1 / (8 * (Real.log (X : ℝ)) ^ 10)) := by gcongr
      _ = (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10 / 8 := by ring
  exact ⟨hP1, hP2_piece, hP4, hP5, hP6⟩

/-- Uniform asymptotic bound on `posOffdiagBoundTerm` for the dispersion Type I range
`X^(26/100) ≤ M ≤ X^(46/100)` with `ε = 1/1000000`, `z₀ = floor((log X)^30)`,
`H = floor((log X)^14)`, `Q₀ = floor(X^(1/100000))`, `k = floor(log X / (10000 * log(log X)))`. -/
theorem eventually_posOffdiagBoundTerm_small :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let ε : ℝ := (1 : ℝ) / 1000000
      let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
      let H := Nat.floor ((Real.log (X : ℝ)) ^ 14)
      let Q₀ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100000))
      let k := Nat.floor (Real.log (X : ℝ) / (10000 * Real.log (Real.log (X : ℝ))))
      3 ≤ z₀ ∧ z₀ ≤ boxP1 X ∧ 1 ≤ H ∧ 4 * H ≤ boxP2 X - (boxP1 X - 1) ∧ 2 ≤ Q₀ ∧
      ∀ M : ℕ, (X : ℝ) ^ ((26 : ℝ) / 100) ≤ (M : ℝ) → (M : ℝ) ≤ (X : ℝ) ^ ((46 : ℝ) / 100) →
        1 ≤ M ∧ Q₀ ≤ 2 * M ∧
        posOffdiagBoundTerm ε X z₀ H M k Q₀ ≤
          (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10 := by
  obtain ⟨X₁, hX₁, hEz⟩ := eventually_disp_E_and_z0_pow
  obtain ⟨X₂, hX₂, hpow_tiny⟩ :=
    eventually_mul_log_add_one_pow_le_rpow 1000000 100 (by norm_num : (0 : ℝ) < (1 : ℝ) / 1000000)
  have hlim_log : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ X : ℕ in Filter.atTop, (1000 : ℝ) ≤ Real.log (X : ℝ) :=
    hlim_log.eventually (Filter.eventually_ge_atTop 1000)
  rw [Filter.eventually_atTop] at hev_log
  rcases hev_log with ⟨X₄, hX₄⟩
  refine ⟨max (max X₁ X₂) (max X₄ 100000), le_trans (le_max_right _ _) (le_max_right _ _), fun X hX => ?_⟩
  dsimp only
  have hX100 : 100000 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX4 : X₄ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog1000 : (1000 : ℝ) ≤ Real.log (X : ℝ) := hX₄ X hX4
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hlog1000]
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog1000]
  have hlog100_nn : 0 ≤ (Real.log (X : ℝ)) ^ 100 := pow_nonneg hlog_pos.le 100
  have hpow_t := hpow_tiny X hX2
  set ε : ℝ := (1 : ℝ) / 1000000
  set z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
  set H := Nat.floor ((Real.log (X : ℝ)) ^ 14)
  set Q₀ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100000))
  set k := Nat.floor (Real.log (X : ℝ) / (10000 * Real.log (Real.log (X : ℝ))))
  rcases hEz X hX1 with ⟨hk1, hE_le, hz0_pow8⟩
  have hX_tiny : (1000000 : ℝ) * (Real.log (X : ℝ)) ^ 100 ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) := by
    have h1 : (Real.log (X : ℝ)) ^ 100 ≤ (Real.log (X : ℝ) + 1) ^ 100 :=
      pow_le_pow_left₀ hlog_pos.le (by linarith only) 100
    linarith only [h1, hpow_t]
  have hX_tiny_1000 : (1000000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000) := by
    have := pow_ge_1000 hlog1000 (n := 100) (by norm_num); linarith only [this, hX_tiny]
  have hz0_ge_half : (Real.log (X : ℝ)) ^ 30 / 2 ≤ (z₀ : ℝ) := by
    have hfl : (Real.log (X : ℝ)) ^ 30 - 1 < (z₀ : ℝ) := Nat.sub_one_lt_floor _
    have := pow_ge_1000 hlog1000 (n := 30) (by norm_num); linarith only [hfl, this]
  have hz0_ge3 : 3 ≤ z₀ := Nat.le_floor (by push_cast; have := pow_ge_1000 hlog1000 (n := 30) (by norm_num); linarith only [this])
  have hz0_le : (z₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ 30 := Nat.floor_le (by positivity)
  have hH_ge_half : (Real.log (X : ℝ)) ^ 14 / 2 ≤ (H : ℝ) := by
    have hfl : (Real.log (X : ℝ)) ^ 14 - 1 < (H : ℝ) := Nat.sub_one_lt_floor _
    have := pow_ge_1000 hlog1000 (n := 14) (by norm_num); linarith only [hfl, this]
  have hH_ge1 : 1 ≤ H := Nat.le_floor (by push_cast; have := pow_ge_1000 hlog1000 (n := 14) (by norm_num); linarith only [this])
  have hH_le : (H : ℝ) ≤ (Real.log (X : ℝ)) ^ 14 := Nat.floor_le (by positivity)
  have hQ0_ge_half : (X : ℝ) ^ ((1 : ℝ) / 100000) / 2 ≤ (Q₀ : ℝ) := by
    have hfl : (X : ℝ) ^ ((1 : ℝ) / 100000) - 1 < (Q₀ : ℝ) := Nat.sub_one_lt_floor _
    have hbig : (4 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) :=
      (by linarith only [hX_tiny_1000] : (4 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000)).trans
        (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
    linarith only [hfl, hbig]
  have hQ0_ge2 : 2 ≤ Q₀ := Nat.le_floor (by
    have hbig : (4 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) :=
      (by linarith only [hX_tiny_1000] : (4 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000)).trans
        (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
    push_cast; linarith only [hbig])
  have hQ0_le : (Q₀ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) := Nat.floor_le (by positivity)
  have hX14_big : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
    (by linarith only [hX_tiny_1000] : (1000 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000)).trans
      (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
  obtain ⟨hP2_le, hP2_sq_le, hP2_4_le, hP1_ge, hP2_sub_P1⟩ := boxP1_P2_bounds hX100 hX14_big
  have hz0_le_P1 : z₀ ≤ boxP1 X := by
    have hleR : (z₀ : ℝ) ≤ (boxP1 X : ℝ) := by
      have h30 : (Real.log (X : ℝ)) ^ 30 ≤ (Real.log (X : ℝ)) ^ 100 := pow_le_pow_right₀ hlog1 (by norm_num)
      have h14 : (X : ℝ) ^ ((1 : ℝ) / 1000000) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
      linarith only [hz0_le, h30, hlog100_nn, hX_tiny, h14, hP1_ge]
    exact_mod_cast hleR
  have h4H_le : 4 * H ≤ boxP2 X - (boxP1 X - 1) := by
    have hleR : ((4 * H : ℕ) : ℝ) ≤ ((boxP2 X - (boxP1 X - 1) : ℕ) : ℝ) := by
      push_cast
      have h14 : (Real.log (X : ℝ)) ^ 14 ≤ (Real.log (X : ℝ)) ^ 100 := pow_le_pow_right₀ hlog1 (by norm_num)
      have hX14 : (X : ℝ) ^ ((1 : ℝ) / 1000000) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
      linarith only [hH_le, h14, hlog100_nn, hX_tiny, hX14, hP2_sub_P1]
    exact_mod_cast hleR
  refine ⟨hz0_ge3, hz0_le_P1, hH_ge1, h4H_le, hQ0_ge2, fun M hM_lo hM_hi => ?_⟩
  have hM_ge1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ ((26 : ℝ) / 100) := Real.one_le_rpow hX1R (by norm_num)
    exact_mod_cast (h1.trans hM_lo)
  have hQ0_le_2M : Q₀ ≤ 2 * M := by
    have h1 : (X : ℝ) ^ ((1 : ℝ) / 100000) ≤ (X : ℝ) ^ ((26 : ℝ) / 100) :=
      Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num)
    have h2 : (Q₀ : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by
      push_cast
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      linarith only [hQ0_le, h1, hM_lo, hM_nn]
    exact_mod_cast h2
  refine ⟨hM_ge1, hQ0_le_2M, ?_⟩
  unfold posOffdiagBoundTerm offdiagBoundTerm
  dsimp only
  set P₂ := boxP2 X
  set Q := 2 * M
  set Q4 := 4 * M
  have hQ4_leX : (Q4 : ℝ) ≤ (X : ℝ) := by
    have h1 : 4 * (X : ℝ) ^ ((46 : ℝ) / 100) ≤ (X : ℝ) := by
      have hm : (X : ℝ) ^ ((46 : ℝ) / 100) * (X : ℝ) ^ ((54 : ℝ) / 100) = (X : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      have h4 : (4 : ℝ) ≤ (X : ℝ) ^ ((54 : ℝ) / 100) :=
        (by linarith only [hX_tiny_1000] : (4 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000000)).trans
          (Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num))
      nlinarith only [hm, h4, Real.rpow_nonneg hXpos.le ((46 : ℝ) / 100)]
    dsimp only [Q4]; push_cast; linarith only [hM_hi, h1]
  have hQ_leX : (Q : ℝ) ≤ (X : ℝ) := by
    have : (Q : ℝ) ≤ (Q4 : ℝ) := by dsimp only [Q, Q4]; exact_mod_cast (by omega : 2 * M ≤ 4 * M)
    linarith only [this, hQ4_leX]
  have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by
    have h := Real.log_le_log (by dsimp only [Q]; positivity : (0 : ℝ) < (Q : ℝ)) hQ_leX
    linarith only [h, hlog1000]
  have hlogQ4_le : Real.log (Q4 : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by
    have h := Real.log_le_log (by dsimp only [Q4]; positivity : (0 : ℝ) < (Q4 : ℝ)) hQ4_leX
    linarith only [h, hlog1000]
  have hlogP2_le : Real.log (P₂ : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by
    have hP2_pos : (0 : ℝ) < (P₂ : ℝ) := by
      have := (box_params_ge hX100).1; have := (box_params_ge hX100).2.1; exact_mod_cast (by omega : 0 < P₂)
    have hleX : (P₂ : ℝ) ≤ (X : ℝ) :=
      hP2_le.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num : (1 : ℝ) / 4 ≤ 1))
    have h := Real.log_le_log hP2_pos hleX
    linarith only [h, hlog1000]
  have hlogQ0_le : Real.log (Q₀ : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by
    have hQ0_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (by omega : 0 < Q₀)
    have hleX : (Q₀ : ℝ) ≤ (X : ℝ) :=
      hQ0_le.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hX1R (by norm_num : (1 : ℝ) / 100000 ≤ 1))
    have h := Real.log_le_log hQ0_pos hleX
    linarith only [h, hlog1000]
  have hsqrtz0_ge : (Real.log (X : ℝ)) ^ 15 / 2 ≤ (Nat.sqrt z₀ : ℝ) := by
    have h1 : Real.sqrt (z₀ : ℝ) - 1 ≤ (Nat.sqrt z₀ : ℝ) := by
      have hlt : z₀ < (Nat.sqrt z₀ + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt z₀
      have hltR : (z₀ : ℝ) < ((Nat.sqrt z₀ : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
      have hsq := Real.sqrt_lt_sqrt (by positivity) hltR
      rw [Real.sqrt_sq (by positivity)] at hsq; linarith only [hsq]
    have h2 : (Real.log (X : ℝ)) ^ 15 / Real.sqrt 2 ≤ Real.sqrt (z₀ : ℝ) := by
      calc (Real.log (X : ℝ)) ^ 15 / Real.sqrt 2
          = Real.sqrt ((Real.log (X : ℝ)) ^ 30 / 2) := by
            rw [Real.sqrt_div (by positivity), show (Real.log (X : ℝ)) ^ 30 = ((Real.log (X : ℝ)) ^ 15) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
        _ ≤ Real.sqrt (z₀ : ℝ) := Real.sqrt_le_sqrt hz0_ge_half
    have hsq2 : Real.sqrt 2 ≤ (3 : ℝ) / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hbig : (1000 : ℝ) ≤ (Real.log (X : ℝ)) ^ 15 := pow_ge_1000 hlog1000 (by norm_num)
    have hdiv : (2 : ℝ) / 3 * (Real.log (X : ℝ)) ^ 15 ≤ (Real.log (X : ℝ)) ^ 15 / Real.sqrt 2 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith only [hsq2, hbig]
    linarith only [h1, h2, hdiv, hbig]
  have hE_nn : 0 ≤ (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ z₀)
    have h2 : 0 ≤ Real.log (z₀ : ℝ) + 1 := by have h := Real.log_nonneg h1; linarith only [h]
    positivity
  obtain ⟨hP1, hP2_piece, hP4, hP5, hP6⟩ := posOffdiag_pieces_12456_le hX100 hlog1000 hX_tiny
    hz0_ge_half hsqrtz0_ge hH_ge1 hH_ge_half hH_le hM_ge1 hM_hi hP2_le hP2_sq_le hlogQ_le hlogQ4_le
  have hP3 := posOffdiag_piece3_le hX100 hlog1000 hX_tiny hz0_le hsqrtz0_ge hQ0_ge_half hQ0_le
    hE_le hz0_pow8 hM_ge1 hM_hi hP2_le hP2_sq_le hQ_leX hlogQ_le hlogP2_le
  have hP7 := posOffdiag_piece7_le hX100 hlog1000 hX_tiny hz0_le hH_le hQ0_ge_half hQ0_le
    hE_nn hE_le hz0_pow8 hM_ge1 hM_hi hP2_le hP2_sq_le hP2_4_le hQ4_leX hlogQ_le hlogQ4_le
    hlogP2_le hlogQ0_le hQ0_ge2
  dsimp only at hP1 hP2_piece hP3 hP4 hP5 hP6 hP7
  set T : ℝ := (M : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log (X : ℝ)) ^ 10
  have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
  have h7 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hP1 hP2_piece) hP3) hP4) hP5) hP7) hP6
  have hle8 : T / 8 + T / 8 + T / 8 + T / 8 + T / 8 + T / 8 + T / 8 ≤ T := by linarith only [hT_nn]
  exact h7.trans hle8

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

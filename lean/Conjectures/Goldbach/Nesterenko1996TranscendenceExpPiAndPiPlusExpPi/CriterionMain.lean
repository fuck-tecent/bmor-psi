import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.Criterion

/-!
# Nesterenko's Transcendence Criterion (Main Theorem)

Proves `nesterenko_transcendence_criterion`: given `ωR : Fin 3 → ℝ` (with `ω := (1, ωR 0, ωR 1, ωR 2)`),
if for all sufficiently large `N` there exist homogeneous `B_N ∈ ℤ[X₀, X₁, X₂, X₃]` of degree `D_N ≥ 1`
and reals `M_N` satisfying:
- `D_N + log ‖B_N‖₁ ≤ C_T * N * (log N)^2`,
- `c₁ * N^4 ≤ M_N ≤ C₂ * N^(9/2)`,
- `exp(-7 * M_N) ≤ ‖B_N(ω)‖ ≤ exp(-5 * M_N)`,
then `AlgebraicIndependent ℚ ωR`.
-/

namespace Nesterenko1996.Criterion

open MvPolynomial Nesterenko1996.ChowForm

section Helpers

/-- Elementary asymptotic bound: for any `α > 0`, `C : ℝ`, `k : ℕ`, there exists `K` such that
`C * (log N)^k < N^α` for all `N ≥ K`. -/
lemma eventually_log_pow_lt_rpow {α : ℝ} (hα : 0 < α) (C : ℝ) (k : ℕ) :
    ∃ K : ℕ, ∀ N : ℕ, K ≤ N → C * (Real.log (N : ℝ)) ^ k < (N : ℝ) ^ α := by
  set ε : ℝ := α / (2 * ((k : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  set A : ℝ := (|C| + 1) * (1 / ε) ^ k + 1
  have hA_pos : 0 < A := by positivity
  refine ⟨Nat.ceil (A ^ (2 / α)) + 2, fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  -- `log N = (1/ε) * log(N^ε) ≤ (1/ε) * N^ε`
  have hlog_le : Real.log (N : ℝ) ≤ (1 / ε) * (N : ℝ) ^ ε := by
    have h1 : Real.log ((N : ℝ) ^ ε) ≤ (N : ℝ) ^ ε :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos ε)).trans (by linarith)
    rw [Real.log_rpow hN_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / ε by positivity)
    rw [← mul_assoc, one_div_mul_cancel hε_pos.ne', one_mul] at h2
    exact h2
  have hpow_le : (Real.log (N : ℝ)) ^ k ≤ (1 / ε) ^ k * (N : ℝ) ^ (α / 2) := by
    have h1 := pow_le_pow_left₀ hlog_nn hlog_le k
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ε) k, ← Real.rpow_mul hN_pos.le] at h1
    have hexp : ε * (k : ℝ) ≤ α / 2 := by
      dsimp only [ε]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
      calc α / (2 * ((k : ℝ) + 1)) * (k : ℝ)
          ≤ α / (2 * ((k : ℝ) + 1)) * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left hk_le (by positivity)
        _ = α / 2 := by field_simp
    have hrpow := Real.rpow_le_rpow_of_exponent_le hN1 hexp
    exact h1.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
  have hN_half : |C| + 1 ≤ (N : ℝ) ^ (α / 2) / ((1 / ε) ^ k) := by
    have hA_lt : A ^ (2 / α) < (N : ℝ) := by
      have hceil : A ^ (2 / α) ≤ (Nat.ceil (A ^ (2 / α)) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil (A ^ (2 / α)) : ℝ) < (N : ℝ) := by
        have : Nat.ceil (A ^ (2 / α)) < N := by omega
        exact_mod_cast this
      linarith
    have hA_lt2 : A < (N : ℝ) ^ (α / 2) := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hA_pos.le _) hA_lt (show 0 < α / 2 by positivity)
      rw [← Real.rpow_mul hA_pos.le, show (2 / α) * (α / 2) = 1 by field_simp, Real.rpow_one] at h1
      exact h1
    rw [le_div_iff₀ (by positivity)]
    dsimp only [A] at hA_lt2
    linarith
  have hN_half2 : (|C| + 1) * (1 / ε) ^ k < (N : ℝ) ^ (α / 2) := by
    have hA_lt : A ^ (2 / α) < (N : ℝ) := by
      have hceil : A ^ (2 / α) ≤ (Nat.ceil (A ^ (2 / α)) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil (A ^ (2 / α)) : ℝ) < (N : ℝ) := by
        have : Nat.ceil (A ^ (2 / α)) < N := by omega
        exact_mod_cast this
      linarith
    have hA_lt2 : A < (N : ℝ) ^ (α / 2) := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hA_pos.le _) hA_lt (show 0 < α / 2 by positivity)
      rw [← Real.rpow_mul hA_pos.le, show (2 / α) * (α / 2) = 1 by field_simp, Real.rpow_one] at h1
      exact h1
    dsimp only [A] at hA_lt2; linarith
  have hC_le : C * (Real.log (N : ℝ)) ^ k ≤ (|C| + 1) * (Real.log (N : ℝ)) ^ k :=
    mul_le_mul_of_nonneg_right (le_trans (le_abs_self C) (by linarith)) (pow_nonneg hlog_nn k)
  calc C * (Real.log (N : ℝ)) ^ k
      ≤ (|C| + 1) * (Real.log (N : ℝ)) ^ k := hC_le
    _ ≤ (|C| + 1) * ((1 / ε) ^ k * (N : ℝ) ^ (α / 2)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = ((|C| + 1) * (1 / ε) ^ k) * (N : ℝ) ^ (α / 2) := by ring
    _ < (N : ℝ) ^ (α / 2) * (N : ℝ) ^ (α / 2) :=
        mul_lt_mul_of_pos_right hN_half2 (Real.rpow_pos_of_pos hN_pos _)
    _ = (N : ℝ) ^ α := by rw [← Real.rpow_add hN_pos]; congr 1; ring

/-- Infimum growth exponent `θ ∈ [4, 9/2]` for `M : ℕ → ℝ` satisfying `c₁ N^4 ≤ M N ≤ C₂ N^(9/2)`. -/
lemma exists_inf_exponent {c₁ C₂ : ℝ} (hc₁ : 0 < c₁) (_hC₂ : 0 < C₂) {N₀ : ℕ}
    {M : ℕ → ℝ} (hM_lo : ∀ N ≥ N₀, c₁ * (N : ℝ) ^ (4 : ℕ) ≤ M N)
    (hM_hi : ∀ N ≥ N₀, M N ≤ C₂ * (N : ℝ) ^ ((9 : ℝ) / 2)) :
    ∃ (θ : ℝ) (K_up : ℕ), 4 ≤ θ ∧ θ ≤ 9 / 2 ∧ N₀ ≤ K_up ∧
      (∀ N ≥ K_up, M N ≤ (N : ℝ) ^ (θ + 1 / 20)) ∧
      (∀ K : ℕ, ∃ N ≥ K, (N : ℝ) ^ (θ - 1 / 20) < M N) := by
  set S : Set ℝ := { x : ℝ | ∃ K : ℕ, ∀ N : ℕ, K ≤ N → M N ≤ (N : ℝ) ^ x }
  have hS_upper : ∀ ε : ℝ, 0 < ε → (9 : ℝ) / 2 + ε ∈ S := fun ε hε => by
    obtain ⟨K, hK⟩ := eventually_log_pow_lt_rpow hε C₂ 0
    refine ⟨max K (max N₀ 1), fun N hN => ?_⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hC_lt : C₂ < (N : ℝ) ^ ε := by
      have := hK N (le_trans (le_max_left _ _) hN)
      simpa using this
    calc M N ≤ C₂ * (N : ℝ) ^ ((9 : ℝ) / 2) := hM_hi N (by omega)
      _ ≤ (N : ℝ) ^ ε * (N : ℝ) ^ ((9 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hC_lt.le (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ ((9 : ℝ) / 2 + ε) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hS_ne : S.Nonempty := ⟨5, by convert hS_upper (1 / 2) (by norm_num) using 1; norm_num⟩
  have hS_lb : ∀ x ∈ S, (4 : ℝ) ≤ x := fun x hx => by
    by_contra hlt; push Not at hlt
    obtain ⟨K, hK⟩ := hx
    obtain ⟨K2, hK2⟩ := eventually_log_pow_lt_rpow (show 0 < 4 - x by linarith) (1 / c₁) 0
    set N := max K (max K2 (max N₀ 2))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h1 : 1 / c₁ < (N : ℝ) ^ (4 - x) := by simpa using hK2 N (by omega)
    have h2 : (N : ℝ) ^ x < c₁ * (N : ℝ) ^ (4 : ℕ) := by
      have hmul := mul_lt_mul_of_pos_left h1 hc₁
      rw [mul_one_div_cancel hc₁.ne'] at hmul
      have hmul2 := mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hN_pos x)
      rw [one_mul, mul_assoc, ← Real.rpow_add hN_pos, sub_add_cancel,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hmul2
      exact hmul2
    have h3 : M N ≤ (N : ℝ) ^ x := hK N (by omega)
    have h4 : c₁ * (N : ℝ) ^ (4 : ℕ) ≤ M N := hM_lo N (by omega)
    linarith
  have hS_bdd : BddBelow S := ⟨4, hS_lb⟩
  set θ := sInf S
  have hθ_ge : 4 ≤ θ := le_csInf hS_ne hS_lb
  have hθ_le : θ ≤ 9 / 2 := by
    by_contra hgt; push Not at hgt
    set ε := (θ - 9 / 2) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hmem : (9 : ℝ) / 2 + ε ∈ S := hS_upper ε hε
    have hle : θ ≤ (9 : ℝ) / 2 + ε := csInf_le hS_bdd hmem
    dsimp only [ε] at hle; linarith
  have hup_ex : ∃ x ∈ S, x < θ + 1 / 20 :=
    (csInf_lt_iff hS_bdd hS_ne).mp (by linarith)
  obtain ⟨x, ⟨Kx, hKx⟩, hx_lt⟩ := hup_ex
  refine ⟨θ, max Kx (max N₀ 2), hθ_ge, hθ_le, by omega, fun N hN => ?_, fun K => ?_⟩
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    exact (hKx N (by omega)).trans (Real.rpow_le_rpow_of_exponent_le hN1 hx_lt.le)
  · have hnot : θ - 1 / 20 ∉ S := fun hm => by linarith [csInf_le hS_bdd hm]
    have hnot' : ¬ ∃ K' : ℕ, ∀ N : ℕ, K' ≤ N → M N ≤ (N : ℝ) ^ (θ - 1 / 20) := hnot
    push Not at hnot'
    exact hnot' K

/-- Consecutive-polynomial `θ`-interpolation hypothesis check:
when `q₀ ≤ exp(-5 * M_q)` and `δ_B ≥ exp(-8 * M_in)`, `θ := min 1 (5 * M_q / (8 * M_in))`
satisfies `0 < θ ≤ 1` and `q₀ ≤ δ_B ^ θ`. -/
lemma theta_q0_le_delta_rpow {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {DB D : ℕ} (hDB : 1 ≤ DB) (hD : 1 ≤ D)
    {B Q : MvPolynomial (Fin 4) ℤ} (hB0 : B ≠ 0) (hQ0 : Q ≠ 0)
    {T_in M_in M_q : ℝ} (hM_in : 0 < M_in) (hM_q : 0 < M_q)
    (hB_size : (DB : ℝ) + Real.log (l1Norm (B.map (Int.castRingHom ℂ))) ≤ T_in)
    (hT_small : (3 + Real.log (3 * vecNorm ω)) * T_in ≤ M_in)
    (hB_lo : Real.exp (-7 * M_in) ≤ ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) ω B‖)
    (hQ_up : ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) ω Q‖ ≤ Real.exp (-5 * M_q)) :
    let θ := min 1 ((5 * M_q) / (8 * M_in))
    let QC := Q.map (Int.castRingHom ℂ)
    let BC := B.map (Int.castRingHom ℂ)
    let δ_B := ‖MvPolynomial.eval ω BC‖ / (Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB)
    let q₀ := if l1Norm QC = 0 then 0
      else min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))
    0 < θ ∧ θ ≤ 1 ∧ q₀ ≤ δ_B ^ θ := by
  intro θ QC BC δ_B q₀
  have hω1 : 1 ≤ vecNorm ω := by have := norm_coord_le_vecNorm ω 0; rwa [hω0, norm_one] at this
  have hω_pos : 0 < vecNorm ω := lt_of_lt_of_le zero_lt_one hω1
  have hBC1 : 1 ≤ l1Norm BC := l1Norm_ge_one_of_int_ne_zero hB0
  have hQC1 : 1 ≤ l1Norm QC := l1Norm_ge_one_of_int_ne_zero hQ0
  have hθ_pos : 0 < θ := lt_min zero_lt_one (by positivity)
  have hθ_le1 : θ ≤ 1 := min_le_left _ _
  refine ⟨hθ_pos, hθ_le1, ?_⟩
  -- 1. Lower bound `exp(-8 * M_in) ≤ δ_B`
  have hδ_lo : Real.exp (-8 * M_in) ≤ δ_B := by
    have hBω_pos : 0 < ‖MvPolynomial.eval ω BC‖ := by
      have : MvPolynomial.eval ω BC = MvPolynomial.eval₂ (Int.castRingHom ℂ) ω B := by
        dsimp only [BC]; rw [MvPolynomial.eval_map]
      rw [this]; exact lt_of_lt_of_le (Real.exp_pos _) hB_lo
    have hden_pos : 0 < Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB := by positivity
    have hδ_pos : 0 < δ_B := div_pos hBω_pos hden_pos
    rw [← Real.log_le_log_iff (Real.exp_pos _) hδ_pos, Real.log_exp]
    dsimp only [δ_B]
    rw [Real.log_div hBω_pos.ne' hden_pos.ne',
      Real.log_mul (by positivity) (pow_pos hω_pos DB).ne',
      Real.log_mul (by positivity) (lt_of_lt_of_le zero_lt_one hBC1).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlog_B : -7 * M_in ≤ Real.log ‖MvPolynomial.eval ω BC‖ := by
      have : MvPolynomial.eval ω BC = MvPolynomial.eval₂ (Int.castRingHom ℂ) ω B := by
        dsimp only [BC]; rw [MvPolynomial.eval_map]
      rw [this]; exact (Real.log_exp (-7 * M_in)) ▸ Real.log_le_log (Real.exp_pos _) hB_lo
    have hlog_rt2 : Real.log (Real.sqrt 2) ≤ 1 := by
      have h2 : Real.sqrt 2 ≤ Real.exp 1 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc Real.sqrt 2 ≤ Real.sqrt ((Real.exp 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = Real.exp 1 := Real.sqrt_sq (Real.exp_pos 1).le
      exact (Real.log_le_log (by positivity) h2).trans (by rw [Real.log_exp])
    have hlog_DB : Real.log (DB : ℝ) ≤ (DB : ℝ) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hDB_le_T : (DB : ℝ) ≤ T_in := by linarith [Real.log_nonneg hBC1]
    have hT_ge1 : (1 : ℝ) ≤ T_in := le_trans (by exact_mod_cast hDB) hDB_le_T
    have hDB_W : (DB : ℝ) * Real.log (vecNorm ω) ≤ T_in * Real.log (3 * vecNorm ω) :=
      mul_le_mul hDB_le_T (Real.log_le_log hω_pos (by linarith)) (Real.log_nonneg hω1) (by linarith)
    linarith
  -- 2. Upper bound `q₀ ≤ exp(-5 * M_q) ≤ exp(-8 * M_in * θ) = (exp(-8 * M_in))^θ ≤ δ_B^θ`
  have hq0_le : q₀ ≤ Real.exp (-5 * M_q) := by
    dsimp only [q₀]
    rw [ite_eq_right (lt_of_lt_of_le zero_lt_one hQC1).ne']
    refine (min_le_right _ _).trans ?_
    have hden1 : 1 ≤ Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D := by
      have hrt : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hWpow : 1 ≤ (vecNorm ω) ^ D := one_le_pow₀ hω1
      nlinarith [mul_le_mul hrt hDR zero_le_one (by positivity),
        mul_le_mul hQC1 hWpow zero_le_one (by positivity)]
    exact (div_le_self (norm_nonneg _) hden1).trans (by simpa [QC, MvPolynomial.eval_map] using hQ_up)
  have hexp_le : Real.exp (-5 * M_q) ≤ (Real.exp (-8 * M_in)) ^ θ := by
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.mpr ?_
    have hθ_le_ratio : θ ≤ (5 * M_q) / (8 * M_in) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hθ_le_ratio (show 0 ≤ 8 * M_in by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    linarith
  exact hq0_le.trans (hexp_le.trans (Real.rpow_le_rpow (Real.exp_pos _).le hδ_lo hθ_pos.le))

/-- Minimal-index extraction: given `B N_hi ∈ 𝔮` and `B N_lo ∉ 𝔮` with `N_lo < N_hi`,
finds `N_s` with `N_lo < N_s ≤ N_hi`, `B N_s ∈ 𝔮`, and `B (N_s - 1) ∉ 𝔮`. -/
lemma exists_minimal_mem_pair (P : ℕ → Prop)
    {N_lo N_hi : ℕ} (hlo_lt : N_lo < N_hi) (hlo : ¬ P N_lo) (hhi : P N_hi) :
    ∃ N_s : ℕ, N_lo < N_s ∧ N_s ≤ N_hi ∧ P N_s ∧ ¬ P (N_s - 1) := by
  classical
  have hex : ∃ k : ℕ, N_lo ≤ k ∧ P k := ⟨N_hi, hlo_lt.le, hhi⟩
  set N_s := Nat.find hex
  have hspec : N_lo ≤ N_s ∧ P N_s := Nat.find_spec hex
  have hle : N_s ≤ N_hi := Nat.find_min' hex ⟨hlo_lt.le, hhi⟩
  have hlt : N_lo < N_s := lt_of_le_of_ne hspec.1 (fun heq => hlo (heq ▸ hspec.2))
  have hprev : ¬ P (N_s - 1) := fun hp =>
    Nat.find_min hex (show N_s - 1 < N_s by omega) ⟨by omega, hp⟩
  exact ⟨N_s, hlt, hle, hspec.2, hprev⟩

end Helpers

section MainTheorem

set_option maxHeartbeats 400000 in
/-- **Nesterenko's Transcendence Criterion (1996)** (zero-integral elementary proof):
If for all `N ≥ N₀` there exist nonzero homogeneous `B N ∈ ℤ[X₀, X₁, X₂, X₃]` of degree `D N ≥ 1`
and reals `M N` satisfying `D N + log ‖B N‖₁ ≤ C_T * N * (log N)^2`,
`c₁ * N^4 ≤ M N ≤ C₂ * N^(9/2)`, and `exp(-7 * M N) ≤ ‖B N (1, ωR 0, ωR 1, ωR 2)‖ ≤ exp(-5 * M N)`,
then `AlgebraicIndependent ℚ ωR`. -/
theorem nesterenko_transcendence_criterion (ωR : Fin 3 → ℝ)
    {C_T c₁ C₂ : ℝ} (hCT : 1 ≤ C_T) (hc₁ : 0 < c₁) (hC₂ : c₁ ≤ C₂)
    {N₀ : ℕ} (hN₀ : 3 ≤ N₀)
    {D : ℕ → ℕ} {B : ℕ → MvPolynomial (Fin 4) ℤ} {M : ℕ → ℝ}
    (hD : ∀ N ≥ N₀, 1 ≤ D N)
    (hB_hom : ∀ N ≥ N₀, (B N).IsHomogeneous (D N))
    (hB_size : ∀ N ≥ N₀,
      (D N : ℝ) + Real.log (l1Norm ((B N).map (Int.castRingHom ℂ))) ≤
        C_T * (N : ℝ) * (Real.log (N : ℝ)) ^ 2)
    (hM_lo : ∀ N ≥ N₀, c₁ * (N : ℝ) ^ (4 : ℕ) ≤ M N)
    (hM_hi : ∀ N ≥ N₀, M N ≤ C₂ * (N : ℝ) ^ ((9 : ℝ) / 2))
    (hB_lo : ∀ N ≥ N₀,
      Real.exp (-7 * M N) ≤ ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (Fin.cases 1 (fun i => (ωR i : ℂ))) (B N)‖)
    (hB_up : ∀ N ≥ N₀,
      ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) (Fin.cases 1 (fun i => (ωR i : ℂ))) (B N)‖ ≤ Real.exp (-5 * M N)) :
    AlgebraicIndependent ℚ ωR := by
  classical
  by_contra hdep
  set ω : Fin 4 → ℂ := Fin.cases 1 (fun i => (ωR i : ℂ))
  have hω0 : ω 0 = 1 := rfl
  have hω1 : 1 ≤ vecNorm ω := by have := norm_coord_le_vecNorm ω 0; rwa [hω0, norm_one] at this
  set Kω : ℝ := logConst ω
  have hKω : 400 ≤ Kω := logConst_ge_400 hω0
  set T : ℕ → ℝ := fun N => C_T * (N : ℝ) * (Real.log (N : ℝ)) ^ 2
  have hT_ge2 : ∀ N ≥ N₀, 2 ≤ T N := fun N hN => by
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
    have hlog1 : 1 ≤ Real.log (N : ℝ) := by
      have he : Real.exp 1 ≤ (N : ℝ) := le_trans (lt_trans Real.exp_one_lt_d9 (by norm_num)).le hN3
      exact (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) he
    have hsq : 1 ≤ (Real.log (N : ℝ)) ^ 2 := one_le_pow₀ hlog1
    have hCN : 3 ≤ C_T * (N : ℝ) := by nlinarith
    dsimp only [T]; nlinarith
  have hB_ev_ne : ∀ N ≥ N₀, MvPolynomial.eval₂ (Int.castRingHom ℂ) ω (B N) ≠ 0 := fun N hN h0 => by
    have := hB_lo N hN; rw [h0, norm_zero] at this; linarith [Real.exp_pos (-7 * M N)]
  have hB_ne0 : ∀ N ≥ N₀, B N ≠ 0 := fun N hN h0 =>
    hB_ev_ne N hN (by rw [h0, MvPolynomial.eval₂_zero])
  have hM_pos : ∀ N ≥ N₀, 0 < M N := fun N hN => by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    exact lt_of_lt_of_le (by positivity) (hM_lo N hN)
  -- 1. Build initial vanishing prime `𝔭` (`dim ≤ 2`, `chowSkewNorm = 0`)
  obtain ⟨𝔭, h𝔭, m, hm_le2, hdim, hvan⟩ := exists_admissible_prime_vanishing_of_not_algIndep ωR hdep
  have hskew0 : chowSkewNorm ω h𝔭 hdim = 0 := chowSkewNorm_eq_zero_of_all_eval_zero hω0 h𝔭 hdim hvan
  have hB_not_p : ∀ N ≥ N₀, B N ∉ 𝔭 := fun N hN hmem =>
    hB_ev_ne N hN (hvan (D N) (B N) (hB_hom N hN) hmem)
  set t₀ : ℝ := chowSize h𝔭 hdim
  have ht₀1 : 1 ≤ t₀ := chowSize_ge_one h𝔭 hdim
  -- 2. Extract infimum growth exponent `θ ∈ [4, 9/2]`
  obtain ⟨θ, K_up, hθ4, hθ92, hKup_N0, hM_up, hM_freq⟩ :=
    exists_inf_exponent hc₁ (lt_of_lt_of_le hc₁ hC₂) hM_lo hM_hi
  set δ : ℝ := 1 / 20
  set cθ : ℝ := min 1 (c₁ / 32)
  have hcθ_pos : 0 < cθ := lt_min zero_lt_one (by positivity)
  have hcθ_le1 : cθ ≤ 1 := min_le_left _ _
  have hcθ_le_c1 : cθ ≤ c₁ / 32 := min_le_right _ _
  -- 3. Uniform thresholds independent of `N₁`
  obtain ⟨K_Tm, hK_Tm⟩ := eventually_log_pow_lt_rpow (α := 3) (by norm_num)
    ((3 + Real.log (3 * vecNorm ω)) * C_T / c₁) 2
  obtain ⟨K_KT, hK_KT⟩ := eventually_log_pow_lt_rpow (α := 3) (by norm_num) (Kω * C_T) 2
  set K_T : ℕ := max (K_up + 1) (max K_Tm (max K_KT 4))
  have hKT_Kup : K_up + 1 ≤ K_T := le_max_left _ _
  have hKT_N0 : N₀ + 1 ≤ K_T := by omega
  have hKT_ge4 : 4 ≤ K_T := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hT_small : ∀ N ≥ K_T, (3 + Real.log (3 * vecNorm ω)) * T N ≤ M N := fun N hN => by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have h1 := hK_Tm N (by omega)
    have hmul := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h1 hN_pos) hc₁
    have hrew : c₁ * ((3 + Real.log (3 * vecNorm ω)) * C_T / c₁ * (Real.log (N : ℝ)) ^ 2 * (N : ℝ)) =
        (3 + Real.log (3 * vecNorm ω)) * T N := by dsimp only [T]; field_simp
    have hpow4 : (N : ℝ) ^ (3 : ℝ) * (N : ℝ) = (N : ℝ) ^ (4 : ℕ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [hrew, hpow4] at hmul
    exact le_trans hmul.le (hM_lo N (by omega))
  have hKT_le : ∀ N ≥ K_T, Kω * T N ≤ (N : ℝ) ^ (θ + δ) := fun N hN => by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have h1 := hK_KT N (by omega)
    have h2 : Kω * T N < (N : ℝ) ^ (4 : ℕ) := by
      have hmul := mul_lt_mul_of_pos_right h1 hN_pos
      have hpow4 : (N : ℝ) ^ (3 : ℝ) * (N : ℝ) = (N : ℝ) ^ (4 : ℕ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [hpow4] at hmul
      have hrew : Kω * C_T * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) = Kω * T N := by dsimp only [T]; ring
      rwa [hrew] at hmul
    have h3 : (N : ℝ) ^ (4 : ℕ) ≤ (N : ℝ) ^ (θ + δ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp only [δ]; push_cast; linarith)
    exact h2.le.trans h3
  -- Thresholds for `N₁`
  obtain ⟨K_E1, hK_E1⟩ := eventually_log_pow_lt_rpow (α := δ) (by dsimp only [δ]; norm_num)
    (Kω * t₀ * C_T * (Real.log (t₀ * C_T + 2) + 3)) 3
  obtain ⟨K_F, hK_F⟩ := eventually_log_pow_lt_rpow (α := δ) (by dsimp only [δ]; norm_num)
    (2 / cθ * (Kω * C_T * (Real.log (C_T + 2) + 7))) 3
  obtain ⟨K_log4, hK_log4⟩ := eventually_log_pow_lt_rpow (α := (9 : ℝ) / 5) (by norm_num)
    (5 * Kω * (Real.log 3 + 4)) 1
  obtain ⟨K_flo, hK_flo⟩ := eventually_log_pow_lt_rpow (α := (9 : ℝ) / 5) (by norm_num)
    (5 * ((K_T + 2 : ℝ) ^ (5 : ℕ))) 0
  obtain ⟨K_m0, hK_m0⟩ := eventually_log_pow_lt_rpow (α := 2) (by norm_num) (1 / (5 * c₁)) 0
  set K_big : ℕ := max K_T (max K_E1 (max K_F (max K_log4 (max K_flo (max K_m0 10)))))
  -- Pick `N₁ ≥ K_big` with `N₁ ^ (θ - δ) < M N₁`!
  obtain ⟨N₁, hN₁_ge, hM_N1_gt⟩ := hM_freq K_big
  have hN₁_ge_N0 : N₀ ≤ N₁ := by omega
  have hN₁_ge1 : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast (show 1 ≤ N₁ by omega)
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by linarith
  have hlogN1_ge1 : 1 ≤ Real.log (N₁ : ℝ) := by
    have hN1_3 : (3 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast (show 3 ≤ N₁ by omega)
    have he : Real.exp 1 ≤ (N₁ : ℝ) := le_trans (lt_trans Real.exp_one_lt_d9 (by norm_num)).le hN1_3
    exact (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) he
  -- Bound `E₁ ≤ N₁ ^ (1 + δ)`
  set E₁ : ℝ := Kω * t₀ * T N₁ * Real.log (t₀ * T N₁ + 2)
  have hE1_le : E₁ ≤ (N₁ : ℝ) ^ (1 + δ) := by
    have hlog_le_N : Real.log (N₁ : ℝ) ≤ (N₁ : ℝ) := (Real.log_le_sub_one_of_pos hN₁_pos).trans (by linarith)
    have harg : t₀ * T N₁ + 2 ≤ (t₀ * C_T + 2) * (N₁ : ℝ) ^ (3 : ℕ) := by
      have hT_le : T N₁ ≤ C_T * (N₁ : ℝ) ^ (3 : ℕ) := by
        dsimp only [T]
        have hsq : (Real.log (N₁ : ℝ)) ^ 2 ≤ (N₁ : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hlog_le_N 2
        have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ C_T * (N₁ : ℝ) by positivity)
        linarith [show C_T * (N₁ : ℝ) * (N₁ : ℝ) ^ 2 = C_T * (N₁ : ℝ) ^ (3 : ℕ) by ring]
      have h1 : t₀ * T N₁ ≤ t₀ * C_T * (N₁ : ℝ) ^ (3 : ℕ) := by
        have h := mul_le_mul_of_nonneg_left hT_le (show 0 ≤ t₀ by linarith)
        exact h.trans (le_of_eq (by ring))
      have h2 : (2 : ℝ) ≤ 2 * (N₁ : ℝ) ^ (3 : ℕ) := by have : 1 ≤ (N₁ : ℝ) ^ (3 : ℕ) := one_le_pow₀ hN₁_ge1; linarith
      linarith
    have hlog_arg : Real.log (t₀ * T N₁ + 2) ≤ (Real.log (t₀ * C_T + 2) + 3) * Real.log (N₁ : ℝ) := by
      have h1 := Real.log_le_log (by have := hT_ge2 N₁ hN₁_ge_N0; positivity) harg
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
      have hlogC : 0 ≤ Real.log (t₀ * C_T + 2) := Real.log_nonneg (by nlinarith)
      have hlogC_le : Real.log (t₀ * C_T + 2) ≤ Real.log (t₀ * C_T + 2) * Real.log (N₁ : ℝ) :=
        le_mul_of_one_le_right hlogC hlogN1_ge1
      push_cast at h1; linarith
    have hE1_1 : E₁ ≤ (Kω * t₀ * C_T * (Real.log (t₀ * C_T + 2) + 3)) * (Real.log (N₁ : ℝ)) ^ 3 * (N₁ : ℝ) := by
      dsimp only [E₁]
      have hmul := mul_le_mul_of_nonneg_left hlog_arg (show 0 ≤ Kω * t₀ * T N₁ by have := hT_ge2 N₁ hN₁_ge_N0; positivity)
      refine hmul.trans (le_of_eq ?_); dsimp only [T]; ring
    have hlt := hK_E1 N₁ (by omega)
    have hmul := mul_lt_mul_of_pos_right hlt hN₁_pos
    have hpow : (N₁ : ℝ) ^ δ * (N₁ : ℝ) = (N₁ : ℝ) ^ (1 + δ) := by
      rw [Real.rpow_add hN₁_pos, Real.rpow_one]; ring
    rw [hpow] at hmul
    exact hE1_1.trans hmul.le
  -- Universal overhead bound for `t ∈ [1, N₁^4]` and `N ∈ [K_T, N₁]`
  have hF_bound : ∀ (t : ℝ) (N : ℕ), 1 ≤ t → t ≤ (N₁ : ℝ) ^ (4 : ℕ) → K_T ≤ N → N ≤ N₁ →
      Kω * T (N - 1) * Real.log (t * T (N - 1) + 2) ≤ (cθ / 2) * (N : ℝ) * (N₁ : ℝ) ^ δ := by
    intro t N ht1 ht4 hNK hNN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNm1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - 1 by omega)
    have hlog_Nm1 : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log (N₁ : ℝ) :=
      Real.log_le_log hNm1_pos (hNm1_le.trans (by exact_mod_cast hNN1))
    have hTNm1_le : T (N - 1) ≤ C_T * (N : ℝ) * (Real.log (N₁ : ℝ)) ^ 2 := by
      dsimp only [T]
      have hlog_nn : 0 ≤ Real.log ((N - 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N - 1 by omega))
      have hsq : (Real.log ((N - 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.log (N₁ : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_Nm1 2
      have h1 : C_T * ((N - 1 : ℕ) : ℝ) ≤ C_T * (N : ℝ) := mul_le_mul_of_nonneg_left hNm1_le (by linarith)
      exact mul_le_mul h1 hsq (pow_nonneg hlog_nn 2) (by positivity)
    have harg_le : t * T (N - 1) + 2 ≤ (C_T + 2) * (N₁ : ℝ) ^ (7 : ℕ) := by
      have hlog_le_N : Real.log (N₁ : ℝ) ≤ (N₁ : ℝ) := (Real.log_le_sub_one_of_pos hN₁_pos).trans (by linarith)
      have hTN1 : T (N - 1) ≤ C_T * (N₁ : ℝ) ^ (3 : ℕ) := by
        have hN_N1 : (N : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hNN1
        have hsq : (Real.log (N₁ : ℝ)) ^ 2 ≤ (N₁ : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hlog_le_N 2
        refine hTNm1_le.trans ?_
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hN_N1 (show 0 ≤ C_T by linarith)) hsq (by positivity) (by positivity)
        linarith [show C_T * (N₁ : ℝ) * (N₁ : ℝ) ^ 2 = C_T * (N₁ : ℝ) ^ (3 : ℕ) by ring]
      have hprod : t * T (N - 1) ≤ (N₁ : ℝ) ^ (4 : ℕ) * (C_T * (N₁ : ℝ) ^ (3 : ℕ)) :=
        mul_le_mul ht4 hTN1 (by have := hT_ge2 (N - 1) (by omega); linarith) (by positivity)
      have h2le : (2 : ℝ) ≤ 2 * (N₁ : ℝ) ^ (7 : ℕ) := by have : 1 ≤ (N₁ : ℝ) ^ (7 : ℕ) := one_le_pow₀ hN₁_ge1; linarith
      linarith [show (N₁ : ℝ) ^ (4 : ℕ) * (C_T * (N₁ : ℝ) ^ (3 : ℕ)) = C_T * (N₁ : ℝ) ^ (7 : ℕ) by ring]
    have hlog_arg : Real.log (t * T (N - 1) + 2) ≤ (Real.log (C_T + 2) + 7) * Real.log (N₁ : ℝ) := by
      have h1 := Real.log_le_log (by have := hT_ge2 (N - 1) (by omega); positivity) harg_le
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
      have hlogC : 0 ≤ Real.log (C_T + 2) := Real.log_nonneg (by linarith)
      have hlogC_le : Real.log (C_T + 2) ≤ Real.log (C_T + 2) * Real.log (N₁ : ℝ) :=
        le_mul_of_one_le_right hlogC hlogN1_ge1
      push_cast at h1; linarith
    have hstep1 : Kω * T (N - 1) * Real.log (t * T (N - 1) + 2) ≤
        (Kω * C_T * (Real.log (C_T + 2) + 7)) * (Real.log (N₁ : ℝ)) ^ 3 * (N : ℝ) := by
      have hTpos : 2 ≤ T (N - 1) := hT_ge2 (N - 1) (by omega)
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hTNm1_le (show 0 ≤ Kω by linarith)) hlog_arg
        (Real.log_nonneg (by have h12 := mul_le_mul ht1 hTpos (by norm_num) (by linarith); linarith)) (by positivity)
      refine h1.trans (le_of_eq ?_); ring
    have hlt := hK_F N₁ (by omega)
    have hmul := mul_lt_mul_of_pos_left hlt (show 0 < cθ / 2 by positivity)
    have hrew : cθ / 2 * (2 / cθ * (Kω * C_T * (Real.log (C_T + 2) + 7)) * (Real.log (N₁ : ℝ)) ^ 3) =
        (Kω * C_T * (Real.log (C_T + 2) + 7)) * (Real.log (N₁ : ℝ)) ^ 3 := by field_simp
    rw [hrew] at hmul
    have hmul2 := mul_lt_mul_of_pos_right hmul hN_pos
    exact hstep1.trans (by linarith)
  -- Universal floor-index extraction for any prime `𝔮` (`m_q ≤ 1`, `B N_hi ∈ 𝔮`, `t ≤ N₁^4`, `2 * N₁^(9/5) ≤ R`)
  have hfloor_pair : ∀ {𝔮 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔮 : AdmissiblePrime 𝔮) {mq : ℕ}
      (hmq : mq ≤ 1) (hdim_q : HasDim h𝔮 mq) {N_hi : ℕ} (hNhi_KT : K_T ≤ N_hi) (hNhi_N1 : N_hi ≤ N₁)
      (hBhi_mem : B N_hi ∈ 𝔮) (ht_le : chowSize h𝔮 hdim_q ≤ (N₁ : ℝ) ^ (4 : ℕ))
      (hR_lo : 2 * (N₁ : ℝ) ^ ((9 : ℝ) / 5) ≤ chowVal ω h𝔮 hdim_q / chowSize h𝔮 hdim_q),
      ∃ N_s : ℕ, K_T < N_s ∧ N_s ≤ N_hi ∧ B N_s ∈ 𝔮 ∧ B (N_s - 1) ∉ 𝔮 := by
    intro 𝔮 h𝔮 mq hmq hdim_q N_hi hNhi_KT hNhi_N1 hBhi_mem ht_le hR_lo
    set R := chowVal ω h𝔮 hdim_q / chowSize h𝔮 hdim_q
    have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_lo
    set N_lo : ℕ := Nat.floor ((R / 10) ^ (1 / (θ + δ)))
    have hKlog : Kω * Real.log (chowSize h𝔮 hdim_q + 2) ≤ (1 / 10) * R := by
      have harg : chowSize h𝔮 hdim_q + 2 ≤ 3 * (N₁ : ℝ) ^ (4 : ℕ) := by
        have : 1 ≤ (N₁ : ℝ) ^ (4 : ℕ) := one_le_pow₀ hN₁_ge1; linarith
      have h1 := Real.log_le_log (by linarith [chowSize_ge_one h𝔮 hdim_q]) harg
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      have h2 : Kω * Real.log (chowSize h𝔮 hdim_q + 2) ≤ Kω * (Real.log 3 + 4) * Real.log (N₁ : ℝ) := by
        have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        have hlog3_le : Real.log 3 ≤ Real.log 3 * Real.log (N₁ : ℝ) := le_mul_of_one_le_right hlog3 hlogN1_ge1
        have hinner : Real.log (chowSize h𝔮 hdim_q + 2) ≤ (Real.log 3 + 4) * Real.log (N₁ : ℝ) := by
          push_cast at h1; linarith
        have hmul := mul_le_mul_of_nonneg_left hinner (show 0 ≤ Kω by linarith)
        rwa [← mul_assoc] at hmul
      have h3 := hK_log4 N₁ (by omega)
      rw [pow_one] at h3
      linarith
    have hNlo_ge_KT : K_T ≤ N_lo := by
      have hflo1 : (K_T + 2 : ℝ) ^ (5 : ℕ) ≤ R / 10 := by
        have h1 := hK_flo N₁ (by omega); simp only [pow_zero, mul_one] at h1; linarith
      have hR10_ge1 : 1 ≤ R / 10 := le_trans (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) K_T])) hflo1
      have hexp_ge : (1 : ℝ) / 5 ≤ 1 / (θ + δ) :=
        one_div_le_one_div_of_le (by dsimp only [δ]; linarith) (by dsimp only [δ]; linarith)
      have h2 : (K_T + 2 : ℝ) ≤ (R / 10) ^ (1 / (θ + δ)) := by
        calc (K_T + 2 : ℝ) = ((K_T + 2 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ (R / 10) ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (by positivity) hflo1 (by norm_num)
          _ ≤ (R / 10) ^ (1 / (θ + δ)) := Real.rpow_le_rpow_of_exponent_le hR10_ge1 hexp_ge
      have h3 : (K_T : ℝ) ≤ (N_lo : ℝ) := by
        have := Nat.sub_one_lt_floor ((R / 10) ^ (1 / (θ + δ)))
        dsimp only [N_lo]; linarith
      exact_mod_cast h3
    have hNlo_pow : (N_lo : ℝ) ^ (θ + δ) ≤ R / 10 := by
      have hfl : (N_lo : ℝ) ≤ (R / 10) ^ (1 / (θ + δ)) := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hfl (show 0 ≤ θ + δ by dsimp only [δ]; linarith)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by dsimp only [δ]; linarith), Real.rpow_one] at h1
      exact h1
    have hB_Nlo_not_mem : B N_lo ∉ 𝔮 := fun hmem => by
      have hmem_bd := (log_chowVal_div_size_le_of_mem hω0 h𝔮 (by omega) hdim_q
        (hD N_lo (by omega)) (hB_hom N_lo (by omega)) hmem (hT_ge2 N_lo (by omega))
        (hM_pos N_lo (by omega)).le (hB_size N_lo (by omega)) (hB_lo N_lo (by omega))).2
      have hM_lo_bd : M N_lo ≤ (N_lo : ℝ) ^ (θ + δ) := hM_up N_lo (by omega)
      have hKT_lo_bd : Kω * T N_lo ≤ (N_lo : ℝ) ^ (θ + δ) := hKT_le N_lo hNlo_ge_KT
      change R ≤ 7 * M N_lo + Kω * (T N_lo + Real.log (chowSize h𝔮 hdim_q + 2)) at hmem_bd
      linarith
    have hNlo_lt_Nhi : N_lo < N_hi := by
      have hhi_bd := (log_chowVal_div_size_le_of_mem hω0 h𝔮 (by omega) hdim_q
        (hD N_hi (by omega)) (hB_hom N_hi (by omega)) hBhi_mem (hT_ge2 N_hi (by omega))
        (hM_pos N_hi (by omega)).le (hB_size N_hi (by omega)) (hB_lo N_hi (by omega))).2
      have hM_hi_bd : M N_hi ≤ (N_hi : ℝ) ^ (θ + δ) := hM_up N_hi (by omega)
      have hKT_hi_bd : Kω * T N_hi ≤ (N_hi : ℝ) ^ (θ + δ) := hKT_le N_hi hNhi_KT
      change R ≤ 7 * M N_hi + Kω * (T N_hi + Real.log (chowSize h𝔮 hdim_q + 2)) at hhi_bd
      have hR_lt : R / 10 < (N_hi : ℝ) ^ (θ + δ) := by linarith
      have hNlo_ltR : (N_lo : ℝ) < (N_hi : ℝ) := by
        have hfl : (N_lo : ℝ) ≤ (R / 10) ^ (1 / (θ + δ)) := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
        have hlt := Real.rpow_lt_rpow (by positivity) hR_lt (show 0 < 1 / (θ + δ) by dsimp only [δ]; positivity)
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel (by dsimp only [δ]; linarith), Real.rpow_one] at hlt
        linarith
      exact_mod_cast hNlo_ltR
    obtain ⟨N_s, hgt, hle, hmem, hnot⟩ := exists_minimal_mem_pair (fun k => B k ∈ 𝔮)
      hNlo_lt_Nhi hB_Nlo_not_mem hBhi_mem
    exact ⟨N_s, lt_of_le_of_lt hNlo_ge_KT hgt, hle, hmem, hnot⟩
  -- Universal `θ_step` lower bound for `N_s > K_T`
  have hθ_step_lo : ∀ N_s : ℕ, K_T < N_s →
      cθ * (N_s : ℝ) ^ (4 - θ - δ) ≤ min 1 ((5 * M (N_s - 1)) / (8 * M N_s)) := by
    intro N_s hNs
    have hNs1 : (1 : ℝ) ≤ (N_s : ℝ) := by exact_mod_cast (show 1 ≤ N_s by omega)
    have hNs_pos : (0 : ℝ) < (N_s : ℝ) := by linarith
    refine le_min ?_ ?_
    · have hpow_le1 : (N_s : ℝ) ^ (4 - θ - δ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hNs1 (by dsimp only [δ]; linarith)
      nlinarith
    · have hhalf : (N_s : ℝ) / 2 ≤ ((N_s - 1 : ℕ) : ℝ) := by
        have : N_s ≤ 2 * (N_s - 1) := by omega
        have hR : (N_s : ℝ) ≤ 2 * ((N_s - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hM_prev : (c₁ / 16) * (N_s : ℝ) ^ (4 : ℕ) ≤ M (N_s - 1) := by
        have h1 := hM_lo (N_s - 1) (by omega)
        have h2 : ((N_s : ℝ) / 2) ^ (4 : ℕ) ≤ ((N_s - 1 : ℕ) : ℝ) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hhalf 4
        have h3 : ((N_s : ℝ) / 2) ^ (4 : ℕ) = (1 / 16) * (N_s : ℝ) ^ (4 : ℕ) := by ring
        nlinarith
      have hM_cur : M N_s ≤ (N_s : ℝ) ^ (θ + δ) := hM_up N_s (by omega)
      have hM_cur_pos : 0 < M N_s := hM_pos N_s (by omega)
      rw [le_div_iff₀ (by positivity)]
      have hpow_eq : (N_s : ℝ) ^ (4 - θ - δ) * (N_s : ℝ) ^ (θ + δ) = (N_s : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_add hNs_pos, show (4 - θ - δ) + (θ + δ) = ((4 : ℕ) : ℝ) by ring, Real.rpow_natCast]
      calc cθ * (N_s : ℝ) ^ (4 - θ - δ) * (8 * M N_s)
          ≤ cθ * (N_s : ℝ) ^ (4 - θ - δ) * (8 * (N_s : ℝ) ^ (θ + δ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (8 * cθ) * ((N_s : ℝ) ^ (4 - θ - δ) * (N_s : ℝ) ^ (θ + δ)) := by ring
        _ = (8 * cθ) * (N_s : ℝ) ^ (4 : ℕ) := by rw [hpow_eq]
        _ ≤ (5 * (c₁ / 16)) * (N_s : ℝ) ^ (4 : ℕ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 5 * M (N_s - 1) := by linarith
  -- Final Step-3 contradiction for ANY dim-0 prime `𝔮₀` with `B N_hi ∈ 𝔮₀`, `t ≤ N₁^4`, `2 * N₁^(9/5) ≤ R₀`!
  have hstep3_contra : ∀ (𝔮₀ : Ideal (MvPolynomial (Fin 4) ℤ)) (h𝔮₀ : AdmissiblePrime 𝔮₀)
      (hdim0 : HasDim h𝔮₀ 0) (N_hi : ℕ), K_T ≤ N_hi → N_hi ≤ N₁ → B N_hi ∈ 𝔮₀ →
      chowSize h𝔮₀ hdim0 ≤ (N₁ : ℝ) ^ (4 : ℕ) →
      2 * (N₁ : ℝ) ^ ((9 : ℝ) / 5) ≤ chowVal ω h𝔮₀ hdim0 / chowSize h𝔮₀ hdim0 → False := by
    intro 𝔮₀ h𝔮₀ hdim0 N_hi hNhi_KT hNhi_N1 hBhi_mem ht0_le hR0_lo
    obtain ⟨N_ss, hNss_gt, hNss_le, hBss_mem, hBss_not⟩ :=
      hfloor_pair h𝔮₀ (by norm_num) hdim0 hNhi_KT hNhi_N1 hBhi_mem ht0_le hR0_lo
    have hθ3 := theta_q0_le_delta_rpow hω0 (hD N_ss (by omega)) (hD (N_ss - 1) (by omega))
      (hB_ne0 N_ss (by omega)) (hB_ne0 (N_ss - 1) (by omega))
      (hM_pos N_ss (by omega)) (hM_pos (N_ss - 1) (by omega))
      (hB_size N_ss (by omega)) (hT_small N_ss (by omega))
      (hB_lo N_ss (by omega)) (hB_up (N_ss - 1) (by omega))
    set θ₃ : ℝ := min 1 ((5 * M (N_ss - 1)) / (8 * M N_ss))
    have hdim0_bd := log_bezout_dim0_theta hω0 h𝔮₀ hdim0
      (hD N_ss (by omega)) (hB_hom N_ss (by omega)) hBss_mem (hB_ev_ne N_ss (by omega))
      (hD (N_ss - 1) (by omega)) (hB_hom (N_ss - 1) (by omega)) hBss_not
      (hT_ge2 (N_ss - 1) (by omega)) hθ3.1.le hθ3.2.1 (hB_size (N_ss - 1) (by omega)) hθ3.2.2
    have ht0_pos : 0 < chowSize h𝔮₀ hdim0 := lt_of_lt_of_le zero_lt_one (chowSize_ge_one h𝔮₀ hdim0)
    have hdiv : θ₃ * (chowVal ω h𝔮₀ hdim0 / chowSize h𝔮₀ hdim0) ≤
        Kω * T (N_ss - 1) * Real.log (chowSize h𝔮₀ hdim0 * T (N_ss - 1) + 2) := by
      rw [← mul_div_assoc, div_le_iff₀ ht0_pos]
      refine hdim0_bd.trans (le_of_eq ?_); dsimp only [Kω, T]; ring
    have hF3 := hF_bound (chowSize h𝔮₀ hdim0) N_ss (chowSize_ge_one h𝔮₀ hdim0) ht0_le (by omega) (by omega)
    have hθ3_lo := hθ_step_lo N_ss hNss_gt
    have hchain : (cθ * (N_ss : ℝ) ^ (4 - θ - δ)) * (2 * (N₁ : ℝ) ^ ((9 : ℝ) / 5)) ≤
        (cθ / 2) * (N_ss : ℝ) * (N₁ : ℝ) ^ δ :=
      (mul_le_mul hθ3_lo hR0_lo (by positivity) hθ3.1.le).trans (hdiv.trans hF3)
    have hNss_pos : (0 : ℝ) < (N_ss : ℝ) := by exact_mod_cast (show 0 < N_ss by omega)
    have hNss_le_N1 : (N_ss : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast (show N_ss ≤ N₁ by omega)
    have hpow_mono : (N₁ : ℝ) ^ (3 - θ - δ) ≤ (N_ss : ℝ) ^ (3 - θ - δ) :=
      Real.rpow_le_rpow_of_nonpos hNss_pos hNss_le_N1 (by dsimp only [δ]; linarith)
    have hNss_split : (N_ss : ℝ) ^ (4 - θ - δ) = (N_ss : ℝ) * (N_ss : ℝ) ^ (3 - θ - δ) := by
      rw [← Real.rpow_one_add' hNss_pos.le (by dsimp only [δ]; linarith)]; congr 1; ring
    rw [hNss_split] at hchain
    have h1 : (cθ * (N_ss : ℝ) * (N₁ : ℝ) ^ (3 - θ - δ)) * (2 * (N₁ : ℝ) ^ ((9 : ℝ) / 5)) ≤
        (cθ / 2) * (N_ss : ℝ) * (N₁ : ℝ) ^ δ := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_mono (show 0 ≤ cθ * (N_ss : ℝ) by positivity))
        (show 0 ≤ 2 * (N₁ : ℝ) ^ ((9 : ℝ) / 5) by positivity)
      linarith
    have hcancel : 4 * (N₁ : ℝ) ^ ((24 : ℝ) / 5 - θ - δ) ≤ (N₁ : ℝ) ^ δ := by
      have hpos : 0 < (cθ / 2) * (N_ss : ℝ) := by positivity
      have hpow_add : (N₁ : ℝ) ^ (3 - θ - δ) * (N₁ : ℝ) ^ ((9 : ℝ) / 5) = (N₁ : ℝ) ^ ((24 : ℝ) / 5 - θ - δ) := by
        rw [← Real.rpow_add hN₁_pos]; congr 1; ring
      have hrew : (cθ * (N_ss : ℝ) * (N₁ : ℝ) ^ (3 - θ - δ)) * (2 * (N₁ : ℝ) ^ ((9 : ℝ) / 5)) =
          ((cθ / 2) * (N_ss : ℝ)) * (4 * (N₁ : ℝ) ^ ((24 : ℝ) / 5 - θ - δ)) := by rw [← hpow_add]; ring
      rw [hrew] at h1
      exact le_of_mul_le_mul_left h1 hpos
    have hexp_ge : (N₁ : ℝ) ^ δ ≤ (N₁ : ℝ) ^ ((24 : ℝ) / 5 - θ - δ) :=
      Real.rpow_le_rpow_of_exponent_le hN₁_ge1 (by dsimp only [δ]; linarith)
    have hN1δ_pos : 0 < (N₁ : ℝ) ^ δ := Real.rpow_pos_of_pos hN₁_pos _
    linarith
  -- 4. Split on `m ∈ {0, 1, 2}`!
  interval_cases m
  · -- Case `m = 0`: direct contradiction from `log_bezout_dim0_zero`!
    have h0 := log_bezout_dim0_zero hω0 h𝔭 hdim hskew0 (hD N₁ hN₁_ge_N0) (hB_hom N₁ hN₁_ge_N0)
      (hB_not_p N₁ hN₁_ge_N0) (hT_ge2 N₁ hN₁_ge_N0) (hB_size N₁ hN₁_ge_N0) (hB_up N₁ hN₁_ge_N0)
    change 5 * M N₁ ≤ E₁ at h0
    have h1 := hK_m0 N₁ (by omega); simp only [pow_zero, mul_one] at h1
    have h2 : (N₁ : ℝ) ^ (1 + δ) < 5 * c₁ * (N₁ : ℝ) ^ (4 : ℕ) := by
      have hmul := mul_lt_mul_of_pos_left h1 (show 0 < 5 * c₁ by positivity)
      rw [mul_one_div_cancel (by positivity)] at hmul
      have hpow2 : (N₁ : ℝ) ^ (2 : ℝ) ≤ (N₁ : ℝ) ^ (3 - δ) :=
        Real.rpow_le_rpow_of_exponent_le hN₁_ge1 (by dsimp only [δ]; linarith)
      have hlt2 : 1 < 5 * c₁ * (N₁ : ℝ) ^ (3 - δ) := lt_of_lt_of_le hmul (by nlinarith)
      have hmul2 := mul_lt_mul_of_pos_right hlt2 (Real.rpow_pos_of_pos hN₁_pos (1 + δ))
      rw [one_mul, mul_assoc, ← Real.rpow_add hN₁_pos,
        show (3 - δ) + (1 + δ) = ((4 : ℕ) : ℝ) by ring, Real.rpow_natCast] at hmul2
      exact hmul2
    have h3 := hM_lo N₁ hN₁_ge_N0
    linarith
  · -- Case `m = 1`: Step 1 (`1 → 0`) then Step 3 contradiction!
    have h5M_gt : 2 * E₁ < 5 * M N₁ := by
      have hpow : (N₁ : ℝ) ^ (1 + δ) ≤ (N₁ : ℝ) ^ (θ - δ) :=
        Real.rpow_le_rpow_of_exponent_le hN₁_ge1 (by dsimp only [δ]; linarith)
      have hM1_pos : 0 < M N₁ := hM_pos N₁ hN₁_ge_N0
      linarith
    obtain ⟨𝔮₀, h𝔮₀, hdim0, hBN1_mem, _, ht0_le, hR0_lo⟩ :=
      log_bezout_step1 hω0 h𝔭 (m' := 0) (by norm_num) hdim hskew0
        (hD N₁ hN₁_ge_N0) (hB_hom N₁ hN₁_ge_N0) (hB_not_p N₁ hN₁_ge_N0)
        (hT_ge2 N₁ hN₁_ge_N0) (hB_size N₁ hN₁_ge_N0) (hB_ev_ne N₁ hN₁_ge_N0) (hB_up N₁ hN₁_ge_N0)
        (by linarith [show 0 ≤ E₁ by dsimp only [E₁]; have := hT_ge2 N₁ hN₁_ge_N0; have := Real.log_nonneg (show 1 ≤ t₀ * T N₁ + 2 by nlinarith); positivity])
    have ht0_N4 : chowSize h𝔮₀ hdim0 ≤ (N₁ : ℝ) ^ (4 : ℕ) := by
      refine ht0_le.trans (hE1_le.trans ?_)
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hN₁_ge1 (by dsimp only [δ]; push_cast; linarith)
    have hR0_N95 : 2 * (N₁ : ℝ) ^ ((9 : ℝ) / 5) ≤ chowVal ω h𝔮₀ hdim0 / chowSize h𝔮₀ hdim0 := by
      have hE1_pos : 0 < E₁ := by
        dsimp only [E₁]; have := hT_ge2 N₁ hN₁_ge_N0
        have := Real.log_pos (show 1 < t₀ * T N₁ + 2 by nlinarith); positivity
      have h1 : 2 * (N₁ : ℝ) ^ (θ - δ - (1 + δ)) ≤ (5 * M N₁ - E₁) / E₁ := by
        rw [le_div_iff₀ hE1_pos]
        have hmul : 2 * (N₁ : ℝ) ^ (θ - δ - (1 + δ)) * E₁ ≤ 2 * (N₁ : ℝ) ^ (θ - δ) := by
          calc 2 * (N₁ : ℝ) ^ (θ - δ - (1 + δ)) * E₁
              ≤ 2 * (N₁ : ℝ) ^ (θ - δ - (1 + δ)) * (N₁ : ℝ) ^ (1 + δ) :=
                mul_le_mul_of_nonneg_left hE1_le (by positivity)
            _ = 2 * ((N₁ : ℝ) ^ (θ - δ - (1 + δ)) * (N₁ : ℝ) ^ (1 + δ)) := by ring
            _ = 2 * (N₁ : ℝ) ^ (θ - δ) := by rw [← Real.rpow_add hN₁_pos, sub_add_cancel]
        linarith
      have h2 : (N₁ : ℝ) ^ ((9 : ℝ) / 5) ≤ (N₁ : ℝ) ^ (θ - δ - (1 + δ)) :=
        Real.rpow_le_rpow_of_exponent_le hN₁_ge1 (by dsimp only [δ]; linarith)
      linarith
    exact hstep3_contra 𝔮₀ h𝔮₀ hdim0 N₁ (by omega) le_rfl hBN1_mem ht0_N4 hR0_N95
  · -- Case `m = 2`: Step 1 (`2 → 1`), Step 2 (`1 → 0`), then Step 3 contradiction!
    have hE1_pos : 0 < E₁ := by
      dsimp only [E₁]; have := hT_ge2 N₁ hN₁_ge_N0
      have := Real.log_pos (show 1 < t₀ * T N₁ + 2 by nlinarith); positivity
    have h5M_gt : 2 * E₁ < 5 * M N₁ := by
      have hpow : (N₁ : ℝ) ^ (1 + δ) ≤ (N₁ : ℝ) ^ (θ - δ) :=
        Real.rpow_le_rpow_of_exponent_le hN₁_ge1 (by dsimp only [δ]; linarith)
      have hM1_pos : 0 < M N₁ := hM_pos N₁ hN₁_ge_N0
      linarith
    obtain ⟨𝔮₁, h𝔮₁, hdim1, hBN1_mem, _, ht1_le, hR1_lo⟩ :=
      log_bezout_step1 hω0 h𝔭 (m' := 1) (by norm_num) hdim hskew0
        (hD N₁ hN₁_ge_N0) (hB_hom N₁ hN₁_ge_N0) (hB_not_p N₁ hN₁_ge_N0)
        (hT_ge2 N₁ hN₁_ge_N0) (hB_size N₁ hN₁_ge_N0) (hB_ev_ne N₁ hN₁_ge_N0) (hB_up N₁ hN₁_ge_N0)
        (by linarith)
    have ht1_N4 : chowSize h𝔮₁ hdim1 ≤ (N₁ : ℝ) ^ (4 : ℕ) := by
      refine ht1_le.trans (hE1_le.trans ?_)
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hN₁_ge1 (by dsimp only [δ]; push_cast; linarith)
    have hR1_exp : 2 * (N₁ : ℝ) ^ (θ - 1 - 2 * δ) ≤ chowVal ω h𝔮₁ hdim1 / chowSize h𝔮₁ hdim1 := by
      have h1 : 2 * (N₁ : ℝ) ^ (θ - 1 - 2 * δ) ≤ (5 * M N₁ - E₁) / E₁ := by
        rw [le_div_iff₀ hE1_pos]
        have hmul : 2 * (N₁ : ℝ) ^ (θ - 1 - 2 * δ) * E₁ ≤ 2 * (N₁ : ℝ) ^ (θ - δ) := by
          calc 2 * (N₁ : ℝ) ^ (θ - 1 - 2 * δ) * E₁
              ≤ 2 * (N₁ : ℝ) ^ (θ - 1 - 2 * δ) * (N₁ : ℝ) ^ (1 + δ) :=
                mul_le_mul_of_nonneg_left hE1_le (by positivity)
            _ = 2 * ((N₁ : ℝ) ^ (θ - 1 - 2 * δ) * (N₁ : ℝ) ^ (1 + δ)) := by ring
            _ = 2 * (N₁ : ℝ) ^ (θ - δ) := by
                rw [← Real.rpow_add hN₁_pos, show (θ - 1 - 2 * δ) + (1 + δ) = θ - δ by ring]
        linarith
      exact h1.trans hR1_lo
    have hR1_N95 : 2 * (N₁ : ℝ) ^ ((9 : ℝ) / 5) ≤ chowVal ω h𝔮₁ hdim1 / chowSize h𝔮₁ hdim1 := by
      have hpow : (N₁ : ℝ) ^ ((9 : ℝ) / 5) ≤ (N₁ : ℝ) ^ (θ - 1 - 2 * δ) :=
        Real.rpow_le_rpow_of_exponent_le hN₁_ge1 (by dsimp only [δ]; linarith)
      linarith
    obtain ⟨N_s, hNs_gt, hNs_le, hBs_mem, hBs_not⟩ :=
      hfloor_pair h𝔮₁ (by norm_num) hdim1 (by omega) le_rfl hBN1_mem ht1_N4 hR1_N95
    have hθ2 := theta_q0_le_delta_rpow hω0 (hD N_s (by omega)) (hD (N_s - 1) (by omega))
      (hB_ne0 N_s (by omega)) (hB_ne0 (N_s - 1) (by omega))
      (hM_pos N_s (by omega)) (hM_pos (N_s - 1) (by omega))
      (hB_size N_s (by omega)) (hT_small N_s (by omega))
      (hB_lo N_s (by omega)) (hB_up (N_s - 1) (by omega))
    set θ₂ : ℝ := min 1 ((5 * M (N_s - 1)) / (8 * M N_s))
    set t₁ : ℝ := chowSize h𝔮₁ hdim1
    have ht1_pos : 0 < t₁ := lt_of_lt_of_le zero_lt_one (chowSize_ge_one h𝔮₁ hdim1)
    set E₂ : ℝ := Kω * t₁ * T (N_s - 1) * Real.log (t₁ * T (N_s - 1) + 2)
    have hE2_pos : 0 < E₂ := by
      dsimp only [E₂]; have := hT_ge2 (N_s - 1) (by omega)
      have := Real.log_pos (show 1 < t₁ * T (N_s - 1) + 2 by nlinarith [chowSize_ge_one h𝔮₁ hdim1]); positivity
    have hF2 := hF_bound t₁ N_s (chowSize_ge_one h𝔮₁ hdim1) ht1_N4 (by omega) hNs_le
    have hE2_le : E₂ ≤ t₁ * ((cθ / 2) * (N_s : ℝ) * (N₁ : ℝ) ^ δ) := by
      have hmul := mul_le_mul_of_nonneg_left hF2 ht1_pos.le
      refine (le_of_eq ?_).trans hmul; dsimp only [E₂]; ring
    -- Key cancellation: `4 * N₁^(2 - 4*δ) ≤ θ₂ * V(𝔮₁) / E₂`!
    have hratio2 : 4 * (N₁ : ℝ) ^ (2 - 4 * δ) ≤ θ₂ * chowVal ω h𝔮₁ hdim1 / E₂ := by
      have hθ2_lo := hθ_step_lo N_s hNs_gt
      have hNs_pos : (0 : ℝ) < (N_s : ℝ) := by exact_mod_cast (show 0 < N_s by omega)
      have hNs_le_N1 : (N_s : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hNs_le
      have hpow_mono : (N₁ : ℝ) ^ (3 - θ - δ) ≤ (N_s : ℝ) ^ (3 - θ - δ) :=
        Real.rpow_le_rpow_of_nonpos hNs_pos hNs_le_N1 (by dsimp only [δ]; linarith)
      have hNs_split : (N_s : ℝ) ^ (4 - θ - δ) = (N_s : ℝ) * (N_s : ℝ) ^ (3 - θ - δ) := by
        rw [← Real.rpow_one_add' hNs_pos.le (by dsimp only [δ]; linarith)]; congr 1; ring
      rw [le_div_iff₀ hE2_pos]
      have h1 : 4 * (N₁ : ℝ) ^ (2 - 4 * δ) * E₂ ≤
          4 * (N₁ : ℝ) ^ (2 - 4 * δ) * (t₁ * ((cθ / 2) * (N_s : ℝ) * (N₁ : ℝ) ^ δ)) :=
        mul_le_mul_of_nonneg_left hE2_le (by positivity)
      have hpow_comb : (N₁ : ℝ) ^ (2 - 4 * δ) * (N₁ : ℝ) ^ δ =
          (N₁ : ℝ) ^ (3 - θ - δ) * (N₁ : ℝ) ^ (θ - 1 - 2 * δ) := by
        rw [← Real.rpow_add hN₁_pos, ← Real.rpow_add hN₁_pos]; congr 1; ring
      have h2 : 4 * (N₁ : ℝ) ^ (2 - 4 * δ) * (t₁ * ((cθ / 2) * (N_s : ℝ) * (N₁ : ℝ) ^ δ)) =
          t₁ * ((cθ * (N_s : ℝ) * (N₁ : ℝ) ^ (3 - θ - δ)) * (2 * (N₁ : ℝ) ^ (θ - 1 - 2 * δ))) := by
        calc 4 * (N₁ : ℝ) ^ (2 - 4 * δ) * (t₁ * ((cθ / 2) * (N_s : ℝ) * (N₁ : ℝ) ^ δ))
            = t₁ * (2 * cθ * (N_s : ℝ) * ((N₁ : ℝ) ^ (2 - 4 * δ) * (N₁ : ℝ) ^ δ)) := by ring
          _ = t₁ * (2 * cθ * (N_s : ℝ) * ((N₁ : ℝ) ^ (3 - θ - δ) * (N₁ : ℝ) ^ (θ - 1 - 2 * δ))) := by rw [hpow_comb]
          _ = _ := by ring
      have h3 : (cθ * (N_s : ℝ) * (N₁ : ℝ) ^ (3 - θ - δ)) * (2 * (N₁ : ℝ) ^ (θ - 1 - 2 * δ)) ≤
          θ₂ * (chowVal ω h𝔮₁ hdim1 / t₁) := by
        have hstep := mul_le_mul_of_nonneg_left hpow_mono (show 0 ≤ cθ * (N_s : ℝ) by positivity)
        have hθ_ge : cθ * (N_s : ℝ) * (N₁ : ℝ) ^ (3 - θ - δ) ≤ θ₂ := by
          have : cθ * (N_s : ℝ) * (N_s : ℝ) ^ (3 - θ - δ) = cθ * (N_s : ℝ) ^ (4 - θ - δ) := by rw [hNs_split]; ring
          linarith
        exact mul_le_mul hθ_ge hR1_exp (by positivity) hθ2.1.le
      have h4 := mul_le_mul_of_nonneg_left h3 ht1_pos.le
      have h4rhs : t₁ * (θ₂ * (chowVal ω h𝔮₁ hdim1 / t₁)) = θ₂ * chowVal ω h𝔮₁ hdim1 := by
        field_simp [ht1_pos.ne']
      rw [h4rhs] at h4
      exact h1.trans (h2.le.trans h4)
    have hE2_lt : E₂ < θ₂ * chowVal ω h𝔮₁ hdim1 := by
      have hge1 : 1 ≤ (N₁ : ℝ) ^ (2 - 4 * δ) := Real.one_le_rpow hN₁_ge1 (by dsimp only [δ]; norm_num)
      have h4 := (le_div_iff₀ hE2_pos).mp hratio2
      calc E₂ < 4 * (1 * E₂) := by linarith
        _ ≤ 4 * ((N₁ : ℝ) ^ (2 - 4 * δ) * E₂) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hge1 hE2_pos.le) (by norm_num)
        _ = 4 * (N₁ : ℝ) ^ (2 - 4 * δ) * E₂ := by ring
        _ ≤ θ₂ * chowVal ω h𝔮₁ hdim1 := h4
    obtain ⟨𝔮₀, h𝔮₀, hdim0, hBprev_mem, _, ht0_le, hR0_lo⟩ :=
      log_bezout_step2_theta hω0 h𝔮₁ hdim1
        (hD N_s (by omega)) (hB_hom N_s (by omega)) hBs_mem (hB_ev_ne N_s (by omega))
        (hD (N_s - 1) (by omega)) (hB_hom (N_s - 1) (by omega)) hBs_not (hB_ev_ne (N_s - 1) (by omega))
        (hT_ge2 (N_s - 1) (by omega)) hθ2.1.le hθ2.2.1 (hB_size (N_s - 1) (by omega)) hθ2.2.2 hE2_lt
    have ht0_N4 : chowSize h𝔮₀ hdim0 ≤ (N₁ : ℝ) ^ (4 : ℕ) := by
      have h1 : E₂ ≤ (N₁ : ℝ) ^ (1 + δ) * ((N₁ : ℝ) * (N₁ : ℝ) ^ δ) := by
        have ht1_e : t₁ ≤ (N₁ : ℝ) ^ (1 + δ) := ht1_le.trans hE1_le
        have hNs_e : (cθ / 2) * (N_s : ℝ) * (N₁ : ℝ) ^ δ ≤ (N₁ : ℝ) * (N₁ : ℝ) ^ δ := by
          have hNs_N1 : (N_s : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hNs_le
          have hc : cθ / 2 ≤ 1 := by linarith
          have hmul1 : (cθ / 2) * (N_s : ℝ) ≤ (N₁ : ℝ) :=
            (mul_le_of_le_one_left (Nat.cast_nonneg _) hc).trans hNs_N1
          exact mul_le_mul_of_nonneg_right hmul1 (Real.rpow_nonneg hN₁_pos.le _)
        exact hE2_le.trans (mul_le_mul ht1_e hNs_e (by positivity) (by positivity))
      have h2 : (N₁ : ℝ) ^ (1 + δ) * ((N₁ : ℝ) * (N₁ : ℝ) ^ δ) ≤ (N₁ : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_one_add' hN₁_pos.le (by dsimp only [δ]; linarith),
          ← Real.rpow_add hN₁_pos, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hN₁_ge1 (by dsimp only [δ]; push_cast; linarith)
      exact ht0_le.trans (h1.trans h2)
    have hR0_N95 : 2 * (N₁ : ℝ) ^ ((9 : ℝ) / 5) ≤ chowVal ω h𝔮₀ hdim0 / chowSize h𝔮₀ hdim0 := by
      have hge1 : 1 ≤ (N₁ : ℝ) ^ (2 - 4 * δ) := Real.one_le_rpow hN₁_ge1 (by dsimp only [δ]; norm_num)
      have h1 : 2 * (N₁ : ℝ) ^ (2 - 4 * δ) ≤ (θ₂ * chowVal ω h𝔮₁ hdim1 - E₂) / E₂ := by
        rw [sub_div, div_self hE2_pos.ne']
        refine le_trans ?_ (sub_le_sub_right hratio2 1)
        have h2 : 2 * (N₁ : ℝ) ^ (2 - 4 * δ) + 1 ≤ 4 * (N₁ : ℝ) ^ (2 - 4 * δ) := by linarith only [hge1]
        linarith only [h2]
      have h2 : (2 - 4 * δ : ℝ) = (9 : ℝ) / 5 := by dsimp only [δ]; norm_num
      rw [h2] at h1
      exact h1.trans hR0_lo
    exact hstep3_contra 𝔮₀ h𝔮₀ hdim0 (N_s - 1) (by omega) (by omega) hBprev_mem ht0_N4 hR0_N95

end MainTheorem

end Nesterenko1996.Criterion

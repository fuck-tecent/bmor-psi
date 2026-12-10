import Mathlib
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.Core
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ExceptionalModuli

open scoped BigOperators Classical
open Finset Filter MeasureTheory CaiChenCore

namespace CaiSmallCore

/-! ### 1. Core Definitions for Short-Range Chen Sieve at `X = N^(19/20)` -/

/-- Short-range prime bound `X(N) = N^(19/20)`. -/
noncomputable def XReal (N : ℕ) : ℝ :=
  (N : ℝ) ^ ((19 : ℝ) / 20)

/-- Integer floor `⌊N^(19/20)⌋₊`. -/
noncomputable def XNat (N : ℕ) : ℕ :=
  Nat.floor (XReal N)

/-- Switched sieve distribution exponent `θSw = 89 / 200 = 0.445 < 9 / 20`. -/
noncomputable def θSw : ℝ :=
  89 / 200

/-- Candidate small primes `p ∈ [2, ⌊N^(19/20)⌋₊]` with `¬ p ∣ N`. -/
noncomputable def candPrimesSmall (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (XNat N)).filter (fun p => p.Prime ∧ ¬ p ∣ N)

/-- Shifted candidates `N - p` for `p ∈ candPrimesSmall N`. -/
noncomputable def shiftedCandSmall (N : ℕ) : Finset ℕ :=
  (candPrimesSmall N).image (fun p => N - p)

/-- Rough shifted candidates with all prime factors `≥ N^t0`. -/
noncomputable def roughCandSmall (N : ℕ) : Finset ℕ :=
  (shiftedCandSmall N).filter (fun m => ∀ p ∈ m.primeFactors, (N : ℝ) ^ t0 ≤ (p : ℝ))

/-- Squarefree rough shifted candidates with at least 3 distinct prime factors. -/
noncomputable def roughSqfreeGe3CandSmall (N : ℕ) : Finset ℕ :=
  (roughCandSmall N).filter (fun m => Squarefree m ∧ 3 ≤ m.primeFactors.card)

/-- Non-squarefree rough shifted candidates. -/
noncomputable def roughNonSqfreeCandSmall (N : ℕ) : Finset ℕ :=
  (roughCandSmall N).filter (fun m => ¬ Squarefree m)

/-- Exact target count matching the frozen theorem statement. -/
noncomputable def goodCountSmall (N : ℕ) : ℕ :=
  ((Finset.Icc 2 (XNat N)).filter (fun p : ℕ =>
    p.Prime ∧ ((N - p).Prime ∨ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = N - p))).card

/-- Base short-range scale `S_{N,1} * N^(19/20) / (log N)^2`. -/
noncomputable def smallScale (N : ℕ) : ℝ :=
  singularFactor N 1 * XReal N / (Real.log (N : ℝ)) ^ 2

/-- Direct sieve scale `(20 / 19) * smallScale N` accounting for `log X = (19 / 20) * log N`. -/
noncomputable def smallDirectScale (N : ℕ) : ℝ :=
  (20 / 19 : ℝ) * smallScale N

/-- Direct sieve remainder error at endpoint `XReal N` (modulus `d = 1`). -/
noncomputable def directRemErrorSmall (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊,
    ((k.divisors.card : ℝ) ^ 3) * primeAPError (XReal N) k

lemma directRemErrorSmall_nonneg (N : ℕ) : 0 ≤ directRemErrorSmall N :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (primeAPError_nonneg _ _)

/-! ### 2. Elementary Real & Logarithmic Helpers -/

lemma XReal_pos {N : ℕ} (hN : 1 ≤ N) : 0 < XReal N := by
  unfold XReal
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  positivity

lemma XReal_le_half {N : ℕ} (hN : 1048576 ≤ N) : XReal N ≤ (N : ℝ) / 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN20 : (2 : ℝ) ^ (20 : ℕ) ≤ (N : ℝ) := by
    have : (1048576 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [show (2 : ℝ) ^ (20 : ℕ) = 1048576 by norm_num]
  have h2le : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (20 : ℕ)) ^ ((1 : ℝ) / 20) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_le_rpow (by positivity) hN20 (by norm_num)
  have hmul : XReal N * (N : ℝ) ^ ((1 : ℝ) / 20) = (N : ℝ) := by
    unfold XReal
    rw [← Real.rpow_add hNpos]
    norm_num
  have h2mul : XReal N * 2 ≤ (N : ℝ) := by
    have := mul_le_mul_of_nonneg_left h2le (XReal_pos (by omega : 1 ≤ N)).le
    linarith
  linarith

lemma XNat_le_half {N : ℕ} (hN : 1048576 ≤ N) : XNat N ≤ N / 2 := by
  have hle : (XNat N : ℝ) ≤ (N : ℝ) / 2 :=
    (Nat.floor_le (XReal_pos (by omega : 1 ≤ N)).le).trans (XReal_le_half hN)
  have h2 : 2 * XNat N ≤ N := by
    have : (2 : ℝ) * (XNat N : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  omega

lemma XNat_le_sub_two {N : ℕ} (hN : 1048576 ≤ N) : XNat N ≤ N - 2 := by
  have := XNat_le_half hN
  omega

lemma XReal_ge_two {N : ℕ} (hN : 1048576 ≤ N) : (2 : ℝ) ≤ XReal N := by
  have h1 : (2 : ℝ) ^ (20 : ℕ) ≤ (N : ℝ) := by
    have : (1048576 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [show (2 : ℝ) ^ (20 : ℕ) = 1048576 by norm_num]
  have h2 : (2 : ℝ) ^ (19 : ℕ) ≤ XReal N := by
    unfold XReal
    calc (2 : ℝ) ^ (19 : ℕ) = ((2 : ℝ) ^ (20 : ℕ)) ^ ((19 : ℝ) / 20) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (N : ℝ) ^ ((19 : ℝ) / 20) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  linarith [show (2 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) by norm_num]

lemma smallScale_pos {N : ℕ} (hN : 2 ≤ N) : 0 < smallScale N := by
  unfold smallScale
  have hsf := singularFactor_pos N 1
  have hX := XReal_pos (by omega : 1 ≤ N)
  have hlog := Real.log_pos (by exact_mod_cast (by omega : 1 < N) : (1 : ℝ) < N)
  positivity

lemma smallScale_ge_div {N : ℕ} (hN : 2 ≤ N) :
    (1 / 2 : ℝ) * XReal N / (Real.log (N : ℝ)) ^ 2 ≤ smallScale N := by
  unfold smallScale
  have hX := XReal_pos (by omega : 1 ≤ N)
  have hlog := Real.log_pos (by exact_mod_cast (by omega : 1 < N) : (1 : ℝ) < N)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (singularFactor_ge_half N 1) hX.le) (sq_nonneg _)

lemma smallDirectScale_pos {N : ℕ} (hN : 2 ≤ N) : 0 < smallDirectScale N := by
  unfold smallDirectScale
  have := smallScale_pos hN
  positivity

lemma smallDirectScale_ge_div {N : ℕ} (hN : 2 ≤ N) :
    (1 / 2 : ℝ) * XReal N / (Real.log (N : ℝ)) ^ 2 ≤ smallDirectScale N := by
  unfold smallDirectScale
  have h1 := smallScale_ge_div hN
  have h2 := smallScale_pos hN
  linarith

lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx α] at h1
  rw [le_div_iff₀ hα]
  linarith

lemma exists_nat_log_pow_le_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (k : ℕ) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (Real.log (N : ℝ)) ^ k ≤ c * (N : ℝ) ^ α := by
  set β : ℝ := α / (2 * ((k : ℝ) + 1))
  have hβ : 0 < β := by dsimp [β]; positivity
  set B : ℝ := (1 / β) ^ k / c
  have hB : 0 < B := by dsimp [B]; positivity
  set N₀ : ℕ := max 4 (Nat.ceil ((max B 1) ^ ((α / 2)⁻¹)))
  refine ⟨N₀, le_max_left _ _, fun N hN => ?_⟩
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have h1 : Real.log (N : ℝ) ≤ (1 / β) * (N : ℝ) ^ β := by
    simpa [div_eq_mul_inv, mul_comm] using log_le_rpow_div hNpos hβ
  have hkβ : β * (k : ℝ) ≤ α / 2 := by
    dsimp [β]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h2 : (Real.log (N : ℝ)) ^ k ≤ (1 / β) ^ k * (N : ℝ) ^ (α / 2) :=
    calc (Real.log (N : ℝ)) ^ k
        ≤ ((1 / β) * (N : ℝ) ^ β) ^ k := pow_le_pow_left₀ (Real.log_nonneg hN1) h1 k
      _ = (1 / β) ^ k * ((N : ℝ) ^ β) ^ k := mul_pow _ _ _
      _ = (1 / β) ^ k * (N : ℝ) ^ (β * (k : ℝ)) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ β) k, ← Real.rpow_mul hNpos.le]
      _ ≤ (1 / β) ^ k * (N : ℝ) ^ (α / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hkβ) (by positivity)
  have hbase : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hNge : (max B 1) ^ ((α / 2)⁻¹) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  have hNα2 : B ≤ (N : ℝ) ^ (α / 2) := (le_max_left B 1).trans <|
    calc max B 1 = ((max B 1) ^ ((α / 2)⁻¹)) ^ (α / 2) := by
          rw [← Real.rpow_mul hbase.le, inv_mul_cancel₀ (by positivity), Real.rpow_one]
      _ ≤ (N : ℝ) ^ (α / 2) := Real.rpow_le_rpow (Real.rpow_nonneg hbase.le _) hNge (by positivity)
  have h3 : (1 / β) ^ k ≤ c * (N : ℝ) ^ (α / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hNα2 hc.le
    have hBeq : c * B = (1 / β) ^ k := by dsimp [B]; field_simp [hc.ne']
    linarith
  calc (Real.log (N : ℝ)) ^ k
      ≤ (1 / β) ^ k * (N : ℝ) ^ (α / 2) := h2
    _ ≤ (c * (N : ℝ) ^ (α / 2)) * (N : ℝ) ^ (α / 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = c * (N : ℝ) ^ α := by rw [mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring

lemma primeFactors_card_le_log2 {N : ℕ} (hN : 2 ≤ N) :
    N.primeFactors.card ≤ Nat.log 2 N := by
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, 2 ≤ p) → 2 ^ s.card ≤ ∏ p ∈ s, p := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert p s hp ih =>
      intro h
      rw [Finset.card_insert_of_notMem hp, pow_succ', Finset.prod_insert hp]
      exact Nat.mul_le_mul (h p (Finset.mem_insert_self p s))
        (ih fun q hq => h q (Finset.mem_insert_of_mem hq))
  refine Nat.le_log_of_pow_le (by decide : 1 < 2) ?_
  exact (hprod N.primeFactors fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
    (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N))

lemma nat_log2_le_real_log_div {N : ℕ} (hN : 2 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]
  have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow

/-! ### 3. `li2` Basic Properties and `li2 (XReal N)` Asymptotic -/

lemma li2_eq_integral {x : ℝ} (hx : 2 ≤ x) :
    li2 x = ∫ u in (2 : ℝ)..x, (Real.log u)⁻¹ := by
  unfold li2
  split_ifs with h
  · have hx2 : x = 2 := le_antisymm h hx
    subst hx2
    simp
  · rfl

lemma li2_nonneg (x : ℝ) : 0 ≤ li2 x := by
  unfold li2
  split_ifs with h
  · exact le_rfl
  · push Not at h
    refine intervalIntegral.integral_nonneg h.le fun u hu => ?_
    have hlog : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
    exact inv_nonneg.mpr hlog.le

lemma continuousOn_inv_log {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (fun u : ℝ => (Real.log u)⁻¹) (Set.Icc a b) := by
  intro u hu
  have hu1 : 1 < u := lt_of_lt_of_le ha hu.1
  have hu0 : u ≠ 0 := by linarith
  have hlog : Real.log u ≠ 0 := (Real.log_pos hu1).ne'
  exact ((Real.continuousAt_log hu0).inv₀ hlog).continuousWithinAt

lemma abs_primeAPCount_sub_li2_le_primeAPError (x : ℝ) {q c : ℕ}
    (hc : c < q) (hcop : Nat.Coprime c q) :
    |(primeAPCount x q c : ℝ) - li2 x / (q.totient : ℝ)| ≤ primeAPError x q := by
  have hq : q ≠ 0 := by omega
  unfold primeAPError
  rw [dite_eq_right hq]
  exact Finset.le_sup'
    (f := fun a => |(primeAPCount x q a : ℝ) - li2 x / (q.totient : ℝ)|)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hcop⟩)

lemma li2_XReal_ratio_asymp {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1048576 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      |li2 (XReal N) / ((20 / 19 : ℝ) * XReal N / Real.log (N : ℝ)) - 1| ≤ δ := by
  set η : ℝ := min (1 / 4) (δ / 2)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη14 : η ≤ 1 / 4 := min_le_left _ _
  have hηδ : η ≤ δ / 2 := min_le_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_log_pow_le_rpow
    (c := (η / 2) * Real.log 2 * (20 / 19 : ℝ)) (α := (19 / 20 : ℝ) * (η / 2))
    (by positivity) (by positivity) 1
  set N₂ : ℕ := max 1048576 (Nat.ceil ((2 / η) ^ ((20 : ℝ) / 19)))
  refine ⟨max N₁ N₂, le_trans (le_max_left 1048576 _) (le_max_right _ _), fun N hN => ?_⟩
  have hNbig : 1048576 ≤ N := le_trans (le_max_left 1048576 _) ((le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set X : ℝ := XReal N
  have hXpos : 0 < X := XReal_pos (by omega : 1 ≤ N)
  have hXge2 : 2 ≤ X := XReal_ge_two hNbig
  have hlogX : Real.log X = (19 / 20 : ℝ) * Real.log (N : ℝ) := by
    dsimp [X, XReal]
    exact Real.log_rpow hNpos _
  have hlogX_pos : 0 < Real.log X := by rw [hlogX]; positivity
  have hscale_eq : (20 / 19 : ℝ) * X / Real.log (N : ℝ) = X / Real.log X := by
    rw [hlogX]; field_simp [hlogN.ne']
  rw [hscale_eq]
  have hli_eq : li2 X = ∫ u in (2 : ℝ)..X, (Real.log u)⁻¹ := li2_eq_integral hXge2
  have hX2η : 2 / η ≤ X := by
    have hge : (2 / η) ^ ((20 : ℝ) / 19) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hN))
    calc 2 / η = ((2 / η) ^ ((20 : ℝ) / 19)) ^ ((19 : ℝ) / 20) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (N : ℝ) ^ ((19 : ℝ) / 20) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
  have hlb : (1 - η) * (X / Real.log X) ≤ li2 X := by
    have hi2 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume 2 X :=
      (continuousOn_inv_log (by norm_num)).intervalIntegrable_of_Icc hXge2
    have hmono : ∫ _u in (2 : ℝ)..X, (Real.log X)⁻¹ ≤ ∫ u in (2 : ℝ)..X, (Real.log u)⁻¹ :=
      intervalIntegral.integral_mono_on hXge2 intervalIntegrable_const hi2
        fun u hu => inv_anti₀ (Real.log_pos (by linarith [hu.1])) (Real.log_le_log (by linarith [hu.1]) hu.2)
    rw [intervalIntegral.integral_const, smul_eq_mul, ← hli_eq] at hmono
    have h2X : (2 : ℝ) ≤ η * X := by
      have h := mul_le_mul_of_nonneg_left hX2η hη.le
      rwa [mul_div_cancel₀ _ hη.ne'] at h
    have hmul := mul_le_mul_of_nonneg_right (by linarith : (1 - η) * X ≤ X - 2)
      (inv_nonneg.mpr hlogX_pos.le)
    linarith [show (1 - η) * (X / Real.log X) = (1 - η) * X * (Real.log X)⁻¹ by
      rw [div_eq_mul_inv]; ring]
  set M : ℝ := X ^ (1 - η / 2)
  have hXge4 : 4 ≤ X := by
    have h1 : (2 : ℝ) ^ (20 : ℕ) ≤ (N : ℝ) := by
      have : (1048576 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNbig
      linarith [show (2 : ℝ) ^ (20 : ℕ) = 1048576 by norm_num]
    have h2 : (2 : ℝ) ^ (19 : ℕ) ≤ X := by
      dsimp [X, XReal]
      calc (2 : ℝ) ^ (19 : ℕ) = ((2 : ℝ) ^ (20 : ℕ)) ^ ((19 : ℝ) / 20) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (N : ℝ) ^ ((19 : ℝ) / 20) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    linarith [show (4 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) by norm_num]
  have hM_ge2 : 2 ≤ M := by
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hXge4 (by norm_num)
      _ ≤ M := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hM_leX : M ≤ X := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X) (by linarith : 1 - η / 2 ≤ 1)
  have hsplit : li2 X = (∫ u in (2 : ℝ)..M, (Real.log u)⁻¹) + ∫ u in M..X, (Real.log u)⁻¹ := by
    rw [hli_eq]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((continuousOn_inv_log (by norm_num)).intervalIntegrable_of_Icc hM_ge2)
      ((continuousOn_inv_log (by linarith)).intervalIntegrable_of_Icc hM_leX)).symm
  have hI1 : ∫ u in (2 : ℝ)..M, (Real.log u)⁻¹ ≤ (η / 2) * (X / Real.log X) := by
    have hi1 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume 2 M :=
      (continuousOn_inv_log (by norm_num)).intervalIntegrable_of_Icc hM_ge2
    have hle : ∫ u in (2 : ℝ)..M, (Real.log u)⁻¹ ≤ ∫ _u in (2 : ℝ)..M, (Real.log 2)⁻¹ :=
      intervalIntegral.integral_mono_on hM_ge2 hi1 intervalIntegrable_const
        fun u hu => inv_anti₀ hlog2 (Real.log_le_log (by norm_num) hu.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlog1 := hN₁ N ((le_max_left _ _).trans hN)
    rw [pow_one] at hlog1
    have hlogX_bd : Real.log X ≤ (η / 2) * Real.log 2 * X ^ (η / 2) := by
      have hXη : X ^ (η / 2) = (N : ℝ) ^ ((19 / 20 : ℝ) * (η / 2)) := by
        dsimp [X, XReal]
        rw [← Real.rpow_mul hNpos.le]
      rw [hlogX, hXη]
      have hmul := mul_le_mul_of_nonneg_left hlog1 (by norm_num : (0 : ℝ) ≤ 19 / 20)
      linarith [show (19 / 20 : ℝ) * ((η / 2) * Real.log 2 * (20 / 19 : ℝ) * (N : ℝ) ^ ((19 / 20 : ℝ) * (η / 2))) =
        (η / 2) * Real.log 2 * (N : ℝ) ^ ((19 / 20 : ℝ) * (η / 2)) by ring]
    have hMbd : M * (Real.log 2)⁻¹ ≤ (η / 2) * (X / Real.log X) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hlog2,
        show (η / 2) * (X / Real.log X) * Real.log 2 = ((η / 2) * Real.log 2) * X / Real.log X by ring,
        le_div_iff₀ hlogX_pos]
      calc M * Real.log X ≤ M * ((η / 2) * Real.log 2 * X ^ (η / 2)) :=
            mul_le_mul_of_nonneg_left hlogX_bd (by positivity)
        _ = (η / 2) * Real.log 2 * (X ^ (1 - η / 2) * X ^ (η / 2)) := by dsimp [M]; ring
        _ = (η / 2) * Real.log 2 * X := by rw [← Real.rpow_add hXpos]; norm_num
    have h2pos : (0 : ℝ) ≤ 2 * (Real.log 2)⁻¹ := by positivity
    linarith
  have hI2 : ∫ u in M..X, (Real.log u)⁻¹ ≤ (1 / (1 - η / 2)) * (X / Real.log X) := by
    have hlogM : Real.log M = (1 - η / 2) * Real.log X := Real.log_rpow hXpos _
    have hlogM_pos : 0 < Real.log M := by rw [hlogM]; nlinarith
    have hi2 : IntervalIntegrable (fun u : ℝ => (Real.log u)⁻¹) volume M X :=
      (continuousOn_inv_log (by linarith)).intervalIntegrable_of_Icc hM_leX
    have hle : ∫ u in M..X, (Real.log u)⁻¹ ≤ ∫ _u in M..X, (Real.log M)⁻¹ :=
      intervalIntegral.integral_mono_on hM_leX hi2 intervalIntegrable_const
        fun u hu => inv_anti₀ hlogM_pos (Real.log_le_log (by linarith) hu.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    calc ∫ u in M..X, (Real.log u)⁻¹ ≤ (X - M) * (Real.log M)⁻¹ := hle
      _ ≤ X * (Real.log M)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hlogM_pos.le)
      _ = (1 / (1 - η / 2)) * (X / Real.log X) := by rw [hlogM, mul_inv]; ring
  have hinv : 1 / (1 - η / 2) ≤ 1 + η := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hsc : 0 < X / Real.log X := div_pos hXpos hlogX_pos
  have hub : li2 X ≤ (1 + 3 * η / 2) * (X / Real.log X) := by
    have h := mul_le_mul_of_nonneg_right hinv hsc.le
    linarith
  have hlo := (le_div_iff₀ hsc).mpr hlb
  have hhi := (div_le_iff₀ hsc).mpr hub
  rw [abs_le]; constructor <;> linarith

/-! ### 4. Subset Relations and Pointwise Chen Weight Inequality -/

lemma candPrimesSmall_subset_candPrimes {N : ℕ} (hN : 1048576 ≤ N) :
    candPrimesSmall N ⊆ candPrimes N 1 0 := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hIcc, hpP, hpnd⟩
  have hbd := Finset.mem_Icc.mp hIcc
  have hXle := XNat_le_sub_two hN
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbd.1, hbd.2.trans hXle⟩, hpP, ?_, hpnd⟩
  exact Nat.mod_one p

lemma shiftedCandSmall_subset_shiftedCand {N : ℕ} (hN : 1048576 ≤ N) :
    shiftedCandSmall N ⊆ shiftedCand N 1 0 :=
  Finset.image_subset_image (candPrimesSmall_subset_candPrimes hN)

lemma roughCandSmall_subset_roughCand {N : ℕ} (hN : 1048576 ≤ N) :
    roughCandSmall N ⊆ roughCand N 1 0 :=
  Finset.filter_subset_filter _ (shiftedCandSmall_subset_shiftedCand hN)

lemma shiftedCandSmall_mem_bounds {N m : ℕ} (hN : 1048576 ≤ N) (hm : m ∈ shiftedCandSmall N) :
    N - XNat N ≤ m ∧ 2 ≤ m ∧ m ≤ N - 2 ∧ m < N := by
  rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
  rcases Finset.mem_filter.mp hp with ⟨hIcc, _, _⟩
  have hbd := Finset.mem_Icc.mp hIcc
  have hXle := XNat_le_sub_two hN
  omega

private lemma prod_primeFactors_eq_of_squarefree_sc {m : ℕ} (hm0 : m ≠ 0) (hsq : Squarefree m) :
    ∏ q ∈ m.primeFactors, q = m := by
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hpow1 : ∀ q ∈ m.primeFactors, q ^ (m.factorization q) = q := by
    intro q hq
    have hle1 : m.factorization q ≤ 1 := (Nat.squarefree_iff_factorization_le_one hm0).mp hsq q
    have hge1 : 1 ≤ m.factorization q := by
      have hmem : q ∈ m.factorization.support := (Nat.support_factorization m).symm ▸ hq
      have hne0 : m.factorization q ≠ 0 := Finsupp.mem_support_iff.mp hmem
      omega
    rw [le_antisymm hle1 hge1, pow_one]
  calc ∏ q ∈ m.primeFactors, q
      = ∏ q ∈ m.primeFactors, q ^ (m.factorization q) := Finset.prod_congr rfl fun q hq => (hpow1 q hq).symm
    _ = m := hfac

private lemma prime_or_semiprime_of_sqfree_card_le_two_sc {m : ℕ}
    (hm2 : 2 ≤ m) (hsq : Squarefree m) (hcard : m.primeFactors.card ≤ 2) :
    m.Prime ∨ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = m := by
  have hm0 : m ≠ 0 := by omega
  have hprod := prod_primeFactors_eq_of_squarefree_sc hm0 hsq
  have hc0 : m.primeFactors.card ≠ 0 := by
    intro h0
    rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
    omega
  have hcases : m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 := by omega
  rcases hcases with h1 | h2
  · rcases Finset.card_eq_one.mp h1 with ⟨q, hq⟩
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors (hq ▸ Finset.mem_singleton_self q)
    rw [hq, Finset.prod_singleton] at hprod
    exact Or.inl (hprod ▸ hqP)
  · rcases Finset.card_eq_two.mp h2 with ⟨q, r, hqr, hset⟩
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors (hset ▸ Finset.mem_insert_self q {r})
    have hrP : r.Prime := Nat.prime_of_mem_primeFactors
      (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self r))
    rw [hset, Finset.prod_pair hqr] at hprod
    exact Or.inr ⟨q, r, hqP, hrP, hprod⟩

/-- Pointwise Chen weight inequality restricted to small primes `p ≤ ⌊N^(19/20)⌋₊`. -/
theorem pointwise_chen_weight_ineq_small {N : ℕ} (hN : 1048576 ≤ N) :
    (∑ m ∈ roughCandSmall N, weightW (occVec N m))
      - (∑ m ∈ roughSqfreeGe3CandSmall N, max (weightW (occVec N m)) 0)
      - 576 * ((roughNonSqfreeCandSmall N).card : ℝ)
      ≤ 2 * (goodCountSmall N : ℝ) := by
  let R := roughCandSmall N
  let S_sq := R.filter Squarefree
  let S_nsq := roughNonSqfreeCandSmall N
  let S_good := S_sq.filter (fun m => m.primeFactors.card ≤ 2)
  let S_ge3 := roughSqfreeGe3CandSmall N
  have hsplit1 : ∑ m ∈ R, weightW (occVec N m) =
      (∑ m ∈ S_sq, weightW (occVec N m)) + ∑ m ∈ S_nsq, weightW (occVec N m) :=
    (Finset.sum_filter_add_sum_filter_not R Squarefree (fun m => weightW (occVec N m))).symm
  have hS_ge3_eq : S_ge3 = S_sq.filter (fun m => ¬ m.primeFactors.card ≤ 2) := by
    ext m
    simp only [S_ge3, roughSqfreeGe3CandSmall, S_sq, R, Finset.mem_filter]
    constructor
    · rintro ⟨hm, hsq, h3⟩; exact ⟨⟨hm, hsq⟩, by omega⟩
    · rintro ⟨⟨hm, hsq⟩, hnot⟩; exact ⟨hm, hsq, by omega⟩
  have hsplit2 : ∑ m ∈ S_sq, weightW (occVec N m) =
      (∑ m ∈ S_good, weightW (occVec N m)) + ∑ m ∈ S_ge3, weightW (occVec N m) := by
    rw [hS_ge3_eq]
    exact (Finset.sum_filter_add_sum_filter_not S_sq (fun m => m.primeFactors.card ≤ 2)
      (fun m => weightW (occVec N m))).symm
  have hge3_le : ∑ m ∈ S_ge3, weightW (occVec N m) ≤
      ∑ m ∈ S_ge3, max (weightW (occVec N m)) 0 :=
    Finset.sum_le_sum fun m _ => le_max_left _ _
  have hnsq_le : ∑ m ∈ S_nsq, weightW (occVec N m) ≤ 576 * (S_nsq.card : ℝ) := by
    calc ∑ m ∈ S_nsq, weightW (occVec N m)
        ≤ ∑ _m ∈ S_nsq, (576 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmR : m ∈ roughCand N 1 0 :=
            roughCandSmall_subset_roughCand hN (Finset.mem_filter.mp hm).1
          have hlen : (occVec N m).length ≤ 15 := by
            rw [occVec_length]
            exact primeFactors_card_le_15_of_roughCand (by omega) hmR
          exact (le_abs_self _).trans (abs_weightW_le_576 hlen)
      _ = 576 * (S_nsq.card : ℝ) := by simp [mul_comm]
  have hgood_sum_le : ∑ m ∈ S_good, weightW (occVec N m) ≤ 2 * (S_good.card : ℝ) := by
    calc ∑ m ∈ S_good, weightW (occVec N m)
        ≤ ∑ _m ∈ S_good, (2 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hcard : m.primeFactors.card ≤ 2 := (Finset.mem_filter.mp hm).2
          have hlen : (occVec N m).length ≤ 2 := by rwa [occVec_length]
          exact weightW_le_two_of_le_two_factors hlen
      _ = 2 * (S_good.card : ℝ) := by simp [mul_comm]
  have hcard_le : S_good.card ≤ goodCountSmall N := by
    unfold goodCountSmall
    refine Finset.card_le_card_of_injOn (fun m => N - m) ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hm_sq, hcard2⟩
      rcases Finset.mem_filter.mp hm_sq with ⟨hmR, hsq⟩
      have hmsh : m ∈ shiftedCandSmall N := (Finset.mem_filter.mp hmR).1
      rcases Finset.mem_image.mp hmsh with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpIcc, hpP, _⟩
      have hpbd := Finset.mem_Icc.mp hpIcc
      have hXle := XNat_le_sub_two hN
      have hNm : N - (N - p) = p := Nat.sub_sub_self (by omega)
      dsimp only
      rw [hNm]
      refine Finset.mem_filter.mpr ⟨hpIcc, hpP, ?_⟩
      exact prime_or_semiprime_of_sqfree_card_le_two_sc (by omega) hsq hcard2
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 : m₁ ≤ N :=
        (shiftedCandSmall_mem_bounds hN
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).1).1).2.2.2.le
      have h2 : m₂ ≤ N :=
        (shiftedCandSmall_mem_bounds hN
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1).1).1).2.2.2.le
      dsimp only at heq
      omega
  have hcard_leR : (S_good.card : ℝ) ≤ (goodCountSmall N : ℝ) := by exact_mod_cast hcard_le
  linarith

/-! ### 5. Exact Box Membership (`occVec N m ∈ allSwitchOccs` with Zero Out-of-Box Loss) -/

lemma binOf_spec_of_bounds {N p : ℕ}
    (hlo : (N : ℝ) ^ t0 ≤ (p : ℝ)) (hhi : (p : ℝ) < (N : ℝ)) :
    binOf N p < 9 ∧
      (N : ℝ) ^ cutR (binOf N p) ≤ (p : ℝ) ∧
      (p : ℝ) < (N : ℝ) ^ cutR (binOf N p + 1) := by
  let pred : ℕ → Bool := fun i =>
    decide ((N : ℝ) ^ cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR (i + 1))
  have hex : ∃ i ∈ List.range 9, pred i = true := by
    have h9 : (p : ℝ) < (N : ℝ) ^ cutR 9 := by rw [cutR_nine, Real.rpow_one]; exact hhi
    have hex_lt : ∃ k : ℕ, k < 9 ∧ (p : ℝ) < (N : ℝ) ^ cutR (k + 1) := ⟨8, by omega, h9⟩
    let i := Nat.find hex_lt
    have hi_spec := Nat.find_spec hex_lt
    have hi_lo : (N : ℝ) ^ cutR i ≤ (p : ℝ) := by
      by_cases hi0 : i = 0
      · rw [hi0, cutR_zero]; exact hlo
      · have hprev : ¬ (i - 1 < 9 ∧ (p : ℝ) < (N : ℝ) ^ cutR (i - 1 + 1)) :=
          Nat.find_min hex_lt (by omega)
        have hsub : i - 1 + 1 = i := by omega
        rw [hsub] at hprev
        push Not at hprev
        exact hprev (by omega)
    exact ⟨i, List.mem_range.mpr hi_spec.1, decide_eq_true ⟨hi_lo, hi_spec.2⟩⟩
  have hne : (List.range 9).find? pred ≠ none := by
    intro hnone
    rcases hex with ⟨i, hi, hpi⟩
    have := List.find?_eq_none.mp hnone i hi
    simp [hpi] at this
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hne
  have hmem : i ∈ List.range 9 := List.mem_of_find?_eq_some hi
  have hpi : pred i = true := List.find?_some hi
  have hbd : (N : ℝ) ^ cutR i ≤ (p : ℝ) ∧ (p : ℝ) < (N : ℝ) ^ cutR (i + 1) := of_decide_eq_true hpi
  have hbin : binOf N p = i := by
    unfold binOf
    change ((List.range 9).find? pred).getD 9 = i
    rw [hi]; rfl
  rw [hbin]
  exact ⟨List.mem_range.mp hmem, hbd.1, hbd.2⟩

private lemma nine_dvd_cutsNat_succ_of_lt_eight {i : ℕ} (hi : i < 8) :
    9 ∣ cutsNat.getD (i + 1) 1000 := by
  interval_cases i <;> decide

private lemma hi_ne_1000_of_len_ge3 {v : List ℕ} (hlen : 3 ≤ v.length) (hbd : ∀ x ∈ v, x < 9) :
    (v.map (fun i => cutsNat.getD (i + 1) 1000)).sum ≠ 1000 := by
  by_cases h8 : 8 ∈ v
  · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h8
    have hlen' : 2 ≤ l₁.length + l₂.length := by simp at hlen; omega
    have hge81 : ∀ l : List ℕ, (∀ x ∈ l, x < 9) →
        81 * l.length ≤ (l.map (fun i => cutsNat.getD (i + 1) 1000)).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro ha
        have ha1 : 81 ≤ cutsNat.getD (a + 1) 1000 := by
          have ha9 : a < 9 := ha a List.mem_cons_self
          interval_cases a <;> decide
        have htl := ih fun x hx => ha x (List.mem_cons_of_mem a hx)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    have h1 := hge81 l₁ fun x hx => hbd x (by simp [hx])
    have h2 := hge81 l₂ fun x hx => hbd x (by simp [hx])
    have h8val : cutsNat.getD (8 + 1) 1000 = 1000 := by decide
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, h8val]
    omega
  · have hdvd : ∀ l : List ℕ, (∀ x ∈ l, x < 8) →
        9 ∣ (l.map (fun i => cutsNat.getD (i + 1) 1000)).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro ha
        simp only [List.map_cons, List.sum_cons]
        exact dvd_add (nine_dvd_cutsNat_succ_of_lt_eight (ha a List.mem_cons_self))
          (ih fun x hx => ha x (List.mem_cons_of_mem a hx))
    have hlt8 : ∀ x ∈ v, x < 8 := fun x hx => by
      have hx9 := hbd x hx
      have hne8 : x ≠ 8 := fun h => h8 (h ▸ hx)
      omega
    intro heq
    have h9 := hdvd v hlt8
    rw [heq] at h9
    norm_num at h9

/-- For all sufficiently large `N`, EVERY `m ∈ roughSqfreeGe3CandSmall N` automatically has
`occVec N m ∈ allSwitchOccs`, because `m ≥ N - N^(19/20) > N^(999/1000)` and `hi = 1000`
is arithmetically impossible modulo 9. -/
theorem occVec_mem_allSwitchOccs_of_small :
    ∃ N₀ : ℕ, 1048576 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ m ∈ roughSqfreeGe3CandSmall N, occVec N m ∈ allSwitchOccs := by
  set N₀ : ℕ := max 1048576 (Nat.ceil ((2 : ℝ) ^ (1000 : ℝ)))
  refine ⟨N₀, le_max_left _ _, fun N hN m hm => ?_⟩
  have hNbig : 1048576 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  rcases Finset.mem_filter.mp hm with ⟨hmR, hsq, hcard3⟩
  rcases Finset.mem_filter.mp hmR with ⟨hmsh, hrough⟩
  have hbd := shiftedCandSmall_mem_bounds hNbig hmsh
  have hm0 : m ≠ 0 := by omega
  have hlen15 : m.primeFactors.card ≤ 15 :=
    primeFactors_card_le_15_of_roughCand (by omega) (roughCandSmall_subset_roughCand hNbig hmR)
  have hperm : List.Perm (occVec N m) (m.primeFactors.toList.map (binOf N)) :=
    List.mergeSort_perm _ _
  have hqspec : ∀ q ∈ m.primeFactors,
      binOf N q < 9 ∧ (N : ℝ) ^ cutR (binOf N q) ≤ (q : ℝ) ∧
        (q : ℝ) < (N : ℝ) ^ cutR (binOf N q + 1) := by
    intro q hq
    have hqle : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq)
    exact binOf_spec_of_bounds (hrough q hq) (by exact_mod_cast (lt_of_le_of_lt hqle hbd.2.2.2))
  have hall9 : ∀ x ∈ occVec N m, x < 9 := by
    intro x hx
    have hx' := hperm.mem_iff.mp hx
    rcases List.mem_map.mp hx' with ⟨q, hq, rfl⟩
    exact (hqspec q (Finset.mem_toList.mp hq)).1
  have hpw : (occVec N m).Pairwise (· ≤ ·) := by
    unfold occVec
    have hsort := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (fun a b c h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (fun a b => by by_cases h : a ≤ b <;> simp [h] <;> omega)
      (m.primeFactors.toList.map (binOf N))
    exact hsort.imp fun h => of_decide_eq_true h
  have hprod_eq : (∏ q ∈ m.primeFactors, (q : ℝ)) = (m : ℝ) := by
    rw [← Nat.cast_prod, prod_primeFactors_eq_of_squarefree_sc hm0 hsq]
  have hlo_sum : ((occVec N m).map (fun i => cutsNat.getD i 1000)).sum < 1000 := by
    have hsum_eq : ((occVec N m).map (fun i => cutsNat.getD i 1000)).sum =
        ∑ q ∈ m.primeFactors, cutsNat.getD (binOf N q) 1000 := by
      rw [(hperm.map _).sum_eq, List.map_map]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    have hcast_sum : (((occVec N m).map (fun i => cutsNat.getD i 1000)).sum : ℝ) / 1000 =
        ∑ q ∈ m.primeFactors, cutR (binOf N q) := by
      rw [hsum_eq, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold cutR cutRat; push_cast; rfl
    have hrpow_le : (N : ℝ) ^ ((((occVec N m).map (fun i => cutsNat.getD i 1000)).sum : ℝ) / 1000) < (N : ℝ) ^ (1 : ℝ) := by
      rw [hcast_sum, Real.rpow_sum_of_pos hNpos, Real.rpow_one]
      calc ∏ q ∈ m.primeFactors, (N : ℝ) ^ cutR (binOf N q)
          ≤ ∏ q ∈ m.primeFactors, (q : ℝ) :=
            Finset.prod_le_prod₀ (fun q _ => by positivity) (fun q hq => (hqspec q hq).2.1)
        _ = (m : ℝ) := hprod_eq
        _ < (N : ℝ) := by exact_mod_cast hbd.2.2.2
    have hexp_lt : ((((occVec N m).map (fun i => cutsNat.getD i 1000)).sum : ℝ) / 1000) < 1 := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (Real.rpow_le_rpow_of_exponent_le hN1.le hge) hrpow_le
    have hnatR : (((occVec N m).map (fun i => cutsNat.getD i 1000)).sum : ℝ) < 1000 := by linarith
    exact_mod_cast hnatR
  have hhi_sum : 1000 < ((occVec N m).map (fun i => cutsNat.getD (i + 1) 1000)).sum := by
    have hsum_eq : ((occVec N m).map (fun i => cutsNat.getD (i + 1) 1000)).sum =
        ∑ q ∈ m.primeFactors, cutsNat.getD (binOf N q + 1) 1000 := by
      rw [(hperm.map _).sum_eq, List.map_map]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    have hcast_sum : (((occVec N m).map (fun i => cutsNat.getD (i + 1) 1000)).sum : ℝ) / 1000 =
        ∑ q ∈ m.primeFactors, cutR (binOf N q + 1) := by
      rw [hsum_eq, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold cutR cutRat; push_cast; rfl
    have hne : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    have hm_lt_rpow : (m : ℝ) < (N : ℝ) ^ ((((occVec N m).map (fun i => cutsNat.getD (i + 1) 1000)).sum : ℝ) / 1000) := by
      rw [← hprod_eq, hcast_sum, Real.rpow_sum_of_pos hNpos]
      rw [← Real.log_lt_log_iff
        (Finset.prod_pos fun q hq => by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos)
        (Finset.prod_pos fun q _ => Real.rpow_pos_of_pos hNpos _)]
      rw [Real.log_prod (fun q hq => by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero),
        Real.log_prod (fun q _ => (Real.rpow_pos_of_pos hNpos _).ne')]
      exact Finset.sum_lt_sum_of_nonempty hne fun q hq =>
        Real.log_lt_log (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos) (hqspec q hq).2.2
    have hN2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 1000) := by
      have hge : (2 : ℝ) ^ (1000 : ℝ) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
      calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℝ)) ^ ((1 : ℝ) / 1000) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 1000) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
    have h999_le : (N : ℝ) ^ ((999 : ℝ) / 1000) ≤ (N : ℝ) / 2 := by
      have hmul : (N : ℝ) ^ ((999 : ℝ) / 1000) * (N : ℝ) ^ ((1 : ℝ) / 1000) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have := mul_le_mul_of_nonneg_left hN2 (Real.rpow_nonneg hNpos.le ((999 : ℝ) / 1000))
      linarith
    have hm_ge_half : (N : ℝ) / 2 ≤ (m : ℝ) := by
      have h1 : N - XNat N ≤ m := hbd.1
      have h2 : XNat N ≤ N / 2 := XNat_le_half hNbig
      have h3 : N ≤ 2 * m := by omega
      have h4 : (N : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h3
      linarith
    have hrpow_lt : (N : ℝ) ^ ((999 : ℝ) / 1000) <
        (N : ℝ) ^ ((((occVec N m).map (fun i => cutsNat.getD (i + 1) 1000)).sum : ℝ) / 1000) :=
      lt_of_le_of_lt (h999_le.trans hm_ge_half) hm_lt_rpow
    have hexp_gt : (999 : ℝ) / 1000 <
        (((occVec N m).map (fun i => cutsNat.getD (i + 1) 1000)).sum : ℝ) / 1000 := by
      by_contra hle
      push Not at hle
      exact not_lt_of_ge (Real.rpow_le_rpow_of_exponent_le hN1.le hle) hrpow_lt
    have hgt999 : 999 < ((occVec N m).map (fun i => cutsNat.getD (i + 1) 1000)).sum := by
      have hR : (999 : ℝ) < (((occVec N m).map (fun i => cutsNat.getD (i + 1) 1000)).sum : ℝ) := by linarith
      exact_mod_cast hR
    have hne1000 := hi_ne_1000_of_len_ge3 (by rw [occVec_length]; exact hcard3) hall9
    omega
  rw [mem_allSwitchOccs_iff]
  exact ⟨by rw [occVec_length]; exact hcard3, by rw [occVec_length]; exact hlen15,
    hall9, hpw, hlo_sum, hhi_sum⟩

/-! ### 6. Non-Squarefree Rough Candidate Upper Bound -/

private lemma sum_inv_sq_Icc_le_sc (a b : ℕ) (ha : 2 ≤ a) :
    ∑ r ∈ Finset.Icc a b, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  by_cases hab : a ≤ b
  · have hle : ∑ r ∈ Finset.Icc a b, (1 : ℝ) / (r : ℝ) ^ 2 ≤
        ∑ r ∈ Finset.Icc a b, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) := Finset.sum_le_sum fun r hr => by
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ha.trans (Finset.mem_Icc.mp hr).1
      rw [show 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) = 1 / ((r : ℝ) * ((r : ℝ) - 1)) by
        field_simp [show (r : ℝ) ≠ 0 by linarith, show (r : ℝ) - 1 ≠ 0 by linarith]; ring]
      exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    have htele : ∀ k : ℕ, a ≤ k →
        ∑ r ∈ Finset.Icc a k, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) = 1 / ((a : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega), ih]
        push_cast; ring
    rw [htele b hab] at hle
    have hbpos : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]; exact one_div_nonneg.mpr (by linarith)

lemma card_multiples_in_Icc_le (A B q : ℕ) (hq : 1 ≤ q) :
    (((Finset.Icc A B).filter (fun m => q ∣ m)).card : ℝ) ≤
      ((B - A : ℕ) : ℝ) / (q : ℝ) + 2 := by
  by_cases hAB : A ≤ B
  · set S := (Finset.Icc A B).filter (fun m => q ∣ m)
    have hcard : S.card ≤ (Finset.Icc (A / q) (B / q)).card := by
      refine Finset.card_le_card_of_injOn (fun m => m / q) ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hIcc, _⟩
        have hbd := Finset.mem_Icc.mp hIcc
        exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hbd.1, Nat.div_le_div_right hbd.2⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 := (Finset.mem_filter.mp hm₁).2
        have h2 := (Finset.mem_filter.mp hm₂).2
        dsimp only at heq
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    have hIcc_card : (Finset.Icc (A / q) (B / q)).card = B / q + 1 - A / q := Nat.card_Icc _ _
    have hdiv_sub : B / q ≤ A / q + (B - A) / q + 1 := by
      have hA : q * (A / q) + Nat.mod A q = A := Nat.div_add_mod A q
      have hBA : q * ((B - A) / q) + Nat.mod (B - A) q = B - A := Nat.div_add_mod (B - A) q
      have hmA : Nat.mod A q < q := Nat.mod_lt A hq
      have hmBA : Nat.mod (B - A) q < q := Nat.mod_lt (B - A) hq
      have hB : q * (B / q) ≤ B := Nat.mul_div_le B q
      have hlt : q * (B / q) < q * (A / q + (B - A) / q + 2) := by
        have hmul : q * (A / q + (B - A) / q + 2) = q * (A / q) + q * ((B - A) / q) + q + q := by ring
        omega
      have h4 : B / q < A / q + (B - A) / q + 2 := Nat.lt_of_mul_lt_mul_left hlt
      omega
    have hAqBq : A / q ≤ B / q := Nat.div_le_div_right hAB
    have htot : S.card ≤ (B - A) / q + 2 := by omega
    have hR : (S.card : ℝ) ≤ (((B - A) / q : ℕ) : ℝ) + 2 := by exact_mod_cast htot
    have hcast : (((B - A) / q : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) / (q : ℝ) := Nat.cast_div_le
    linarith
  · have hemp : (Finset.Icc A B).filter (fun m => q ∣ m) = ∅ := by
      rw [Finset.Icc_eq_empty hAB, Finset.filter_empty]
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Non-squarefree rough contribution in the short range is `o(smallScale N)`. -/
theorem nonSquarefree_rough_small_cai (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, 1048576 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      576 * ((roughNonSqfreeCandSmall N).card : ℝ) ≤ η * smallScale N := by
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_log_pow_le_rpow
    (c := η / (8 * 576)) (α := t0) (by positivity) (by unfold t0; norm_num) 2
  obtain ⟨N₂, _, hN₂⟩ := exists_nat_log_pow_le_rpow
    (c := η / (16 * 576)) (α := (9 : ℝ) / 20) (by positivity) (by norm_num) 2
  refine ⟨max 1048576 (max N₁ N₂), le_max_left _ _, fun N hN => ?_⟩
  have hNbig : 1048576 ≤ N := (le_max_left _ _).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hNt0_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ t0 := by
    have hN16 : (2 : ℝ) ^ (16 : ℕ) ≤ (N : ℝ) := by
      have : (1048576 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNbig
      linarith [show (2 : ℝ) ^ (16 : ℕ) = 65536 by norm_num]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (((16 : ℕ) : ℝ) * t0) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold t0; norm_num)
      _ = ((2 : ℝ) ^ (16 : ℕ)) ^ t0 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ (N : ℝ) ^ t0 := Real.rpow_le_rpow (by positivity) hN16 (by unfold t0; norm_num)
  set R0 : ℕ := Nat.ceil ((N : ℝ) ^ t0)
  have hR0_ge2 : 2 ≤ R0 := by exact_mod_cast hNt0_ge2.trans (Nat.le_ceil _)
  have hsub : roughNonSqfreeCandSmall N ⊆
      (Finset.Icc R0 (Nat.sqrt N)).biUnion
        (fun r => (Finset.Icc (N - XNat N) N).filter (fun m => r ^ 2 ∣ m)) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmR, hnsq⟩
    rcases Finset.mem_filter.mp hmR with ⟨hmsh, hrough⟩
    have hbd := shiftedCandSmall_mem_bounds hNbig hmsh
    have hex_sq : ∃ r : ℕ, r.Prime ∧ r * r ∣ m := by
      by_contra hnone
      push Not at hnone
      apply hnsq
      rw [Nat.squarefree_iff_prime_squarefree]
      intro r hr hrr
      exact hnone r hr hrr
    rcases hex_sq with ⟨r, hrP, hrr⟩
    have hr_mem : r ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hrP, dvd_trans (dvd_mul_left r r) hrr, by omega⟩
    have hr_lo : R0 ≤ r := Nat.ceil_le.mpr (hrough r hr_mem)
    have hr_sq : r * r ≤ N := (Nat.le_of_dvd (by omega) hrr).trans hbd.2.2.2.le
    have hr_hi : r ≤ Nat.sqrt N := Nat.le_sqrt.mpr hr_sq
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr_lo, hr_hi⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbd.1, hbd.2.2.2.le⟩, ?_⟩
    simpa [sq] using hrr
  have hcard_le : ((roughNonSqfreeCandSmall N).card : ℝ) ≤
      ∑ r ∈ Finset.Icc R0 (Nat.sqrt N), (XReal N / (r : ℝ) ^ 2 + 2) := by
    have h1 : (roughNonSqfreeCandSmall N).card ≤
        ∑ r ∈ Finset.Icc R0 (Nat.sqrt N),
          ((Finset.Icc (N - XNat N) N).filter (fun m => r ^ 2 ∣ m)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc ((roughNonSqfreeCandSmall N).card : ℝ)
        ≤ ∑ r ∈ Finset.Icc R0 (Nat.sqrt N),
            (((Finset.Icc (N - XNat N) N).filter (fun m => r ^ 2 ∣ m)).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ r ∈ Finset.Icc R0 (Nat.sqrt N), (XReal N / (r : ℝ) ^ 2 + 2) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr2 : 2 ≤ r := hR0_ge2.trans (Finset.mem_Icc.mp hr).1
          have hq1 : 1 ≤ r ^ 2 := by nlinarith
          have hc := card_multiples_in_Icc_le (N - XNat N) N (r ^ 2) hq1
          have hsub_eq : N - (N - XNat N) = XNat N := Nat.sub_sub_self (by have := XNat_le_sub_two hNbig; omega)
          rw [hsub_eq, Nat.cast_pow] at hc
          have hXle : (XNat N : ℝ) ≤ XReal N := Nat.floor_le (XReal_pos (by omega)).le
          have hdiv : (XNat N : ℝ) / (r : ℝ) ^ 2 ≤ XReal N / (r : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hXle (by positivity)
          linarith
  have hsum_bd : ∑ r ∈ Finset.Icc R0 (Nat.sqrt N), (XReal N / (r : ℝ) ^ 2 + 2) ≤
      2 * XReal N / (N : ℝ) ^ t0 + 2 * Real.sqrt (N : ℝ) := by
    rw [Finset.sum_add_distrib]
    have hpart1 : ∑ r ∈ Finset.Icc R0 (Nat.sqrt N), XReal N / (r : ℝ) ^ 2 ≤
        2 * XReal N / (N : ℝ) ^ t0 := by
      have hrew : ∑ r ∈ Finset.Icc R0 (Nat.sqrt N), XReal N / (r : ℝ) ^ 2 =
          XReal N * ∑ r ∈ Finset.Icc R0 (Nat.sqrt N), (1 : ℝ) / (r : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [hrew]
      have hinv := sum_inv_sq_Icc_le_sc R0 (Nat.sqrt N) hR0_ge2
      have hR0_ge : (N : ℝ) ^ t0 / 2 ≤ (R0 : ℝ) - 1 := by
        have h1 : (N : ℝ) ^ t0 ≤ (R0 : ℝ) := Nat.le_ceil _
        linarith
      have hdiv : 1 / ((R0 : ℝ) - 1) ≤ 2 / (N : ℝ) ^ t0 := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
      calc XReal N * ∑ r ∈ Finset.Icc R0 (Nat.sqrt N), (1 : ℝ) / (r : ℝ) ^ 2
          ≤ XReal N * (1 / ((R0 : ℝ) - 1)) := mul_le_mul_of_nonneg_left hinv (XReal_pos (by omega)).le
        _ ≤ XReal N * (2 / (N : ℝ) ^ t0) := mul_le_mul_of_nonneg_left hdiv (XReal_pos (by omega)).le
        _ = 2 * XReal N / (N : ℝ) ^ t0 := by ring
    have hpart2 : ∑ _r ∈ Finset.Icc R0 (Nat.sqrt N), (2 : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.Icc R0 (Nat.sqrt N)).card ≤ Nat.sqrt N := by
        rw [Nat.card_Icc]; omega
      have hsq : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by positivity) hNpos.le, ← Nat.cast_pow, sq]
        exact_mod_cast Nat.sqrt_le N
      have hcR : ((Finset.Icc R0 (Nat.sqrt N)).card : ℝ) ≤ Real.sqrt (N : ℝ) :=
        (by exact_mod_cast hc : ((Finset.Icc R0 (Nat.sqrt N)).card : ℝ) ≤ (Nat.sqrt N : ℝ)).trans hsq
      linarith
    linarith
  have ht1 : 576 * (2 * XReal N / (N : ℝ) ^ t0) ≤
      (η / 4) * (XReal N / (Real.log (N : ℝ)) ^ 2) := by
    have h1 := hN₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
    have h2 : 576 * 2 * (Real.log (N : ℝ)) ^ 2 ≤ (η / 4) * (N : ℝ) ^ t0 := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1152)
      linarith [show (1152 : ℝ) * (η / (8 * 576) * (N : ℝ) ^ t0) = (η / 4) * (N : ℝ) ^ t0 by ring]
    rw [show (η / 4) * (XReal N / (Real.log (N : ℝ)) ^ 2) = (η / 4) * XReal N / (Real.log (N : ℝ)) ^ 2 by ring,
      show 576 * (2 * XReal N / (N : ℝ) ^ t0) = (576 * 2 * XReal N) / (N : ℝ) ^ t0 by ring,
      div_le_div_iff₀ (by positivity) (sq_pos_of_pos hlog)]
    have := mul_le_mul_of_nonneg_right h2 (XReal_pos (N := N) (by omega : 1 ≤ N)).le
    linarith
  have ht2 : 576 * (2 * Real.sqrt (N : ℝ)) ≤
      (η / 4) * (XReal N / (Real.log (N : ℝ)) ^ 2) := by
    have h1 := hN₂ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
    have h2 : 1152 * (Real.log (N : ℝ)) ^ 2 ≤ (η / 4) * (N : ℝ) ^ ((9 : ℝ) / 20) := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1152)
      linarith [show (1152 : ℝ) * (η / (16 * 576) * (N : ℝ) ^ ((9 : ℝ) / 20)) = (η / 8) * (N : ℝ) ^ ((9 : ℝ) / 20) by ring,
        show (0 : ℝ) ≤ (η / 8) * (N : ℝ) ^ ((9 : ℝ) / 20) by positivity]
    rw [show (η / 4) * (XReal N / (Real.log (N : ℝ)) ^ 2) = (η / 4) * XReal N / (Real.log (N : ℝ)) ^ 2 by ring,
      le_div_iff₀ (sq_pos_of_pos hlog)]
    have hsqrt_mul : Real.sqrt (N : ℝ) * (N : ℝ) ^ ((9 : ℝ) / 20) = XReal N := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]
      unfold XReal; norm_num
    calc 576 * (2 * Real.sqrt (N : ℝ)) * (Real.log (N : ℝ)) ^ 2
        = Real.sqrt (N : ℝ) * (1152 * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ Real.sqrt (N : ℝ) * ((η / 4) * (N : ℝ) ^ ((9 : ℝ) / 20)) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = (η / 4) * (Real.sqrt (N : ℝ) * (N : ℝ) ^ ((9 : ℝ) / 20)) := by ring
      _ = (η / 4) * XReal N := by rw [hsqrt_mul]
  have hcomb : 576 * ((roughNonSqfreeCandSmall N).card : ℝ) ≤
      η * ((1 / 2 : ℝ) * XReal N / (Real.log (N : ℝ)) ^ 2) := by
    have hcard_mul := mul_le_mul_of_nonneg_left (hcard_le.trans hsum_bd) (by norm_num : (0 : ℝ) ≤ 576)
    have hring : (η / 4) * (XReal N / (Real.log (N : ℝ)) ^ 2) +
        (η / 4) * (XReal N / (Real.log (N : ℝ)) ^ 2) =
        η * ((1 / 2 : ℝ) * XReal N / (Real.log (N : ℝ)) ^ 2) := by ring
    linarith
  exact hcomb.trans (mul_le_mul_of_nonneg_left (smallScale_ge_div (by omega)) hη.le)

end CaiSmallCore

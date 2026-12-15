import Conjectures.Goldbach.Bfi1986WellFactorable4over7AndShiftedConvolution.WattProdRange

/-!
# Smooth-Product Watt Sieve: Range 1 `t`-Poisson and Range 2 `(m₂, f₂)`-Poisson Evaluation

This module provides the arithmetic, divisor, dyadic-series, Range 1 `t`-Poisson, and Range 2
`(m₂, f₂)`-Poisson building blocks used to close `WattProdBlock.lean` and `WattProdSieve.lean`:

1. Elementary divisor / `lcm` / harmonic / dyadic-`tsum` lemmas (`nat_divisors_card_le_rpow`,
   `lcm_div_gcd_spec`, `tsum_nat_eq_tsum_dyadic`, `tsum_int_dvd_eq`, `norm_kloostermanSum_zero_left_mul_unit_le`).
2. `range1_t_sum_bound`: evaluates the Range 1 `t`-sum via `poisson_kloosterman_c2`, separating
   `l = 0` (Ramanujan gcd bound) from `l ≠ 0` (arbitrary-order non-stationary phase decay
   `fourier_prod_A1_nonstat K`).
3. `range2_m2_f2_poisson_eval`: evaluates the inner `(f₂, m₂)` Kloosterman sum for fixed
   `(R, l ≠ 0, c₀, A₀, σ)` via `m₂`-Poisson (`poisson_twisted_c2`), `r₂ = 0` vs `r₂ ≠ 0`,
   `unitFiberSum`, Möbius coprimality removal, and `f₂`-Poisson (`poisson_twisted_c2`), returning
   the exact 4-case (`2.2`, `2.3`, `2.4`, `2.5`) upper bound ready for outer summation in
   `WattProdBlock.lean`.
-/

noncomputable section

open scoped BigOperators Classical ComplexConjugate FourierTransform Topology
open Filter MeasureTheory Set Real
open Goldbach.Dyadic2k.HighModulus

namespace Bfi47Spec.Watt

/-! ### 1. Arithmetic, Divisor, Harmonic, and Series Helpers -/

/-- Möbius indicator of coprimality in `ℂ`: for `0 < g`, `∑ d ∈ g.divisors, (if d ∣ n then μ(d) else 0) = 1_{n.Coprime g}`. -/
theorem sum_moebius_divisors_coprime_C (n g : ℕ) (hg : 0 < g) :
    (∑ d ∈ g.divisors, if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) =
      if n.Coprime g then 1 else 0 := by
  have h1 : (∑ d ∈ g.divisors, if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) =
      ∑ d ∈ (Nat.gcd n g).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hgcd_ne : Nat.gcd n g ≠ 0 := (Nat.gcd_pos_of_pos_right n hg).ne'
    have hg_ne : g ≠ 0 := hg.ne'
    tauto
  rw [h1]
  have hmz : (∑ d ∈ (Nat.gcd n g).divisors, (ArithmeticFunction.moebius d : ℤ)) =
      if Nat.gcd n g = 1 then 1 else 0 := by
    have h2 := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (Nat.gcd n g)
    rw [ArithmeticFunction.coe_mul_zeta_apply] at h2
    simpa [ArithmeticFunction.one_apply] using h2
  have hc : (∑ d ∈ (Nat.gcd n g).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
      ((∑ d ∈ (Nat.gcd n g).divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℂ) := by push_cast; rfl
  rw [hc, hmz]
  by_cases h : Nat.gcd n g = 1
  · simp [Nat.Coprime, h]
  · simp [Nat.Coprime, h]

/-- A point-supported function `x ↦ if x = a then b else 0` is always summable. -/
theorem summable_ite_eq_single {α β : Type*} [DecidableEq α] [AddCommMonoid β] [TopologicalSpace β]
    (a : α) (b : β) : Summable (fun x : α => if x = a then b else 0) :=
  summable_of_ne_finset_zero (s := {a}) fun x hx => ite_eq_right (by simpa using hx)

/-- Pointwise bound `‖((ArithmeticFunction.moebius k : ℤ) : ℂ)‖ ≤ 1`. -/
theorem norm_moebius_C_le_one (k : ℕ) : ‖((ArithmeticFunction.moebius k : ℤ) : ℂ)‖ ≤ 1 := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    simp [norm_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp

/-- Universal divisor bound `(n.divisors.card : ℝ) ≤ C * n ^ η` for all `n ≥ 1`, derived directly
from `r3Tau_bound` and `r3Tau_rpow`. -/
theorem nat_divisors_card_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ η := by
  let p : ℕ := ⌈1 / η⌉₊ + 1
  have hp_pos : 0 < p := Nat.succ_pos _
  have hp_gt : (1 / η : ℝ) < (p : ℝ) := by
    have h1 : (1 / η : ℝ) ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (p : ℝ) = (⌈1 / η⌉₊ : ℝ) + 1 := by unfold p; push_cast; rfl
    linarith
  have hinv_le : 1 / (p : ℝ) ≤ η := by
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    rw [div_le_iff₀ hpR]
    have h1 := (div_lt_iff₀ hη).mp hp_gt
    linarith
  refine ⟨(p : ℝ) ^ (2 ^ p : ℕ), by positivity, fun n hn => ?_⟩
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (n.divisors.card : ℝ) ≤ (r3Tau n : ℝ) := by
    exact_mod_cast r3Tau_bound hn_pos le_rfl
  have h2 : (r3Tau n : ℝ) ≤ (p : ℝ) ^ (2 ^ p : ℕ) * (n : ℝ) ^ (1 / (p : ℝ)) :=
    r3Tau_rpow n p hp_pos
  have h3 : (n : ℝ) ^ (1 / (p : ℝ)) ≤ (n : ℝ) ^ η :=
    Real.rpow_le_rpow_of_exponent_le hn1 hinv_le
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))

/-- Universal logarithmic bound `1 + log X ≤ C * X ^ η` for all `X ≥ 1`. -/
theorem one_add_log_le_rpow {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → 1 + Real.log X ≤ C * X ^ η := by
  refine ⟨1 + 1 / η, by positivity, fun X hX => ?_⟩
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlog_le : η * Real.log X ≤ X ^ η := by
    have h1 : η * Real.log X ≤ Real.exp (η * Real.log X) := (Real.add_one_le_exp _).trans' (by linarith)
    rw [mul_comm η (Real.log X), Real.exp_mul, Real.exp_log hXpos] at h1
    linarith
  have hlog : Real.log X ≤ (1 / η) * X ^ η := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hη, mul_comm]; exact hlog_le
  have h1 : (1 : ℝ) ≤ X ^ η := Real.one_le_rpow hX hη.le
  linarith

/-- Harmonic upper bound `∑_{n=1}^N 1 / n ≤ 1 + log (max 1 N)`. -/
theorem sum_inv_Icc_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (max 1 (N : ℝ)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h := sum_gcd_div_Icc_le (X := N) (A := 1) hN le_rfl
    have h1 : (∑ R ∈ Finset.Icc 1 N, (Nat.gcd R 1 : ℝ) / (R : ℝ)) =
        ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [Nat.gcd_one_right]
    rw [h1] at h
    have hd1 : ((1 : ℕ).divisors.card : ℝ) = 1 := by norm_num
    rw [hd1, one_mul] at h
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rwa [max_eq_right hN1]

/-- Basel-type elementary bound `∑_{n=1}^N 1 / n ^ 2 ≤ 2`. -/
theorem sum_inv_sq_Icc_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2) ≤ 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have htel : ∀ m : ℕ, 1 ≤ m →
          (∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ j ihj =>
          rcases eq_or_ne j 0 with rfl | hj
          · simp; norm_num
          · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
            have hsplit : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : j + 1 ∉ Finset.Icc 1 j := by simp
            rw [hsplit, Finset.sum_insert hnot]
            have hprev := ihj hj1
            have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
            have hstep : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
              push_cast
              have hdiff : (1 : ℝ) / (j : ℝ) - 1 / ((j : ℝ) + 1) = 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
                field_simp [hjR.ne', (by positivity : ((j : ℝ) + 1) ≠ 0)]; ring
              rw [hdiff]
              refine one_div_le_one_div_of_le (by positivity) ?_
              nlinarith
            linarith
      have hle := htel (k + 1) (Nat.succ_pos k)
      have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith

/-- Reindexing a Kloosterman sum `S(0, n * u⁻¹; R)` by a unit `u` leaves its norm bounded by `gcd(R, |n|)`. -/
theorem norm_kloostermanSum_zero_left_mul_unit_le (R : ℕ) [NeZero R] {n : ℤ} (hn : n ≠ 0)
    (u : (ZMod R)ˣ) :
    ‖kloostermanSum R 0 ((n : ZMod R) * ((u⁻¹ : (ZMod R)ˣ) : ZMod R))‖ ≤ (Nat.gcd R n.natAbs : ℝ) := by
  have heq : kloostermanSum R 0 ((n : ZMod R) * ((u⁻¹ : (ZMod R)ˣ) : ZMod R)) = kloostermanSum R 0 (n : ZMod R) := by
    unfold kloostermanSum
    refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun x => ?_
    change ZMod.stdAddChar (0 * (x : ZMod R) + (n : ZMod R) * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) * ((x⁻¹ : (ZMod R)ˣ) : ZMod R)) =
      ZMod.stdAddChar (0 * ((x * u : (ZMod R)ˣ) : ZMod R) + (n : ZMod R) * (((x * u)⁻¹ : (ZMod R)ˣ) : ZMod R))
    congr 1
    simp only [zero_mul, zero_add, mul_inv_rev, Units.val_mul]
    ring
  rw [heq]
  exact norm_kloostermanSum_zero_left_le R hn

/-- Divisibility cancellation of a common factor: `b ∣ c * q ↔ (b / gcd b c) ∣ q`. -/
theorem dvd_mul_iff_div_gcd_dvd {b c q : ℕ} (hb : 1 ≤ b) (_hc : 1 ≤ c) :
    b ∣ c * q ↔ (b / Nat.gcd b c) ∣ q := by
  have hg_pos : 0 < Nat.gcd b c := Nat.gcd_pos_of_pos_left c (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  have hb_eq : Nat.gcd b c * (b / Nat.gcd b c) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b c)
  have hc_eq : Nat.gcd b c * (c / Nat.gcd b c) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right b c)
  have hcop : (b / Nat.gcd b c).Coprime (c / Nat.gcd b c) := Nat.coprime_div_gcd_div_gcd hg_pos
  constructor
  · intro h
    have h1 : Nat.gcd b c * (b / Nat.gcd b c) ∣ Nat.gcd b c * ((c / Nat.gcd b c) * q) := by
      rw [hb_eq, ← mul_assoc, hc_eq]; exact h
    have h2 : (b / Nat.gcd b c) ∣ (c / Nat.gcd b c) * q := (Nat.mul_dvd_mul_iff_left hg_pos).mp h1
    exact hcop.dvd_of_dvd_mul_left h2
  · intro h
    conv_lhs => rw [← hb_eq]
    conv_rhs => rw [← hc_eq, mul_assoc]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right h _)

/-- Exact properties of `L_c := lcm (b / gcd b c) (g / gcd g c)` and `c₀ := (c * L_c) / g`. -/
theorem lcm_div_gcd_spec {b g c f₁ d : ℕ} (hb : 1 ≤ b) (hg : 1 ≤ g) (hc : 1 ≤ c)
    (hgf : g ∣ f₁) (hdg : d ∣ g) :
    let L_c := Nat.lcm (b / Nat.gcd b c) (g / Nat.gcd g c)
    let c₀ := (c * L_c) / g
    1 ≤ L_c ∧ 1 ≤ c₀ ∧ g ∣ c * L_c ∧ c * L_c = g * c₀ ∧ L_c ≤ b * g ∧ c₀ ≤ b * c ∧
      (∀ q : ℕ, (b ∣ c * q ∧ g ∣ c * q) ↔ L_c ∣ q) ∧
      (∀ q₁ : ℕ, Nat.gcd f₁ (c * (L_c * q₁)) = g ↔ (f₁ / g).Coprime c₀ ∧ (f₁ / g).Coprime q₁) ∧
      (∀ a : ℕ, 1 ≤ a →
        ((g / d : ℕ) : ℝ) / ((b : ℝ) * (c : ℝ) * (L_c : ℝ) * (a : ℝ)) ≤
          (Nat.gcd g c : ℝ) / ((b : ℝ) * (d : ℝ) * (a : ℝ) * (c : ℝ))) := by
  intro L_c c₀
  have hbc_pos : 0 < b / Nat.gcd b c :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left b c)) (Nat.gcd_pos_of_pos_left c (by omega))
  have hgc_pos : 0 < g / Nat.gcd g c :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left g c)) (Nat.gcd_pos_of_pos_left c (by omega))
  have hL_pos : 0 < L_c := Nat.lcm_pos hbc_pos hgc_pos
  have hg_dvd : g ∣ c * L_c := by
    have h1 : g = Nat.gcd g c * (g / Nat.gcd g c) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left g c)).symm
    rw [h1]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right g c) (Nat.dvd_lcm_right _ _)
  have hcL_eq : c * L_c = g * c₀ := (Nat.mul_div_cancel' hg_dvd).symm
  have hc0_pos : 0 < c₀ := by
    by_contra h0; push Not at h0
    have hc0 : c₀ = 0 := Nat.eq_zero_of_le_zero h0
    rw [hc0, mul_zero] at hcL_eq
    have hpos : 0 < c * L_c := Nat.mul_pos (by omega) hL_pos
    rw [hcL_eq] at hpos; exact Nat.lt_irrefl 0 hpos
  have hL_le : L_c ≤ b * g := by
    have h1 : L_c ≤ (b / Nat.gcd b c) * (g / Nat.gcd g c) :=
      Nat.le_of_dvd (Nat.mul_pos hbc_pos hgc_pos) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    exact h1.trans (Nat.mul_le_mul (Nat.div_le_self b _) (Nat.div_le_self g _))
  have hc0_le : c₀ ≤ b * c := by
    have h1 : g * c₀ ≤ g * (b * c) := by
      rw [← hcL_eq]
      calc c * L_c ≤ c * ((b / Nat.gcd b c) * (g / Nat.gcd g c)) :=
            Nat.mul_le_mul_left c (Nat.le_of_dvd (Nat.mul_pos hbc_pos hgc_pos)
              (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)))
        _ ≤ c * (b * g) := Nat.mul_le_mul_left c (Nat.mul_le_mul (Nat.div_le_self b _) (Nat.div_le_self g _))
        _ = g * (b * c) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hiff_q : ∀ q : ℕ, (b ∣ c * q ∧ g ∣ c * q) ↔ L_c ∣ q := fun q => by
    rw [dvd_mul_iff_div_gcd_dvd hb hc, dvd_mul_iff_div_gcd_dvd hg hc, Nat.lcm_dvd_iff]
  have hiff_gcd : ∀ q₁ : ℕ, Nat.gcd f₁ (c * (L_c * q₁)) = g ↔ (f₁ / g).Coprime c₀ ∧ (f₁ / g).Coprime q₁ := by
    intro q₁
    have hprod : c * (L_c * q₁) = g * (c₀ * q₁) := by rw [← mul_assoc, hcL_eq, mul_assoc]
    have hf1_eq : f₁ = g * (f₁ / g) := (Nat.mul_div_cancel' hgf).symm
    rw [hprod]
    conv_lhs => rw [hf1_eq]
    rw [Nat.gcd_mul_left]
    constructor
    · intro h
      have hcop1 : Nat.gcd (f₁ / g) (c₀ * q₁) = 1 := by
        have hmul : g * Nat.gcd (f₁ / g) (c₀ * q₁) = g * 1 := by simpa using h
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) hmul
      exact Nat.coprime_mul_iff_right.mp hcop1
    · intro ⟨h1, h2⟩
      have hcop : (f₁ / g).Coprime (c₀ * q₁) := Nat.coprime_mul_iff_right.mpr ⟨h1, h2⟩
      rw [hcop.gcd_eq_one, mul_one]
  have hineq : ∀ a : ℕ, 1 ≤ a →
      ((g / d : ℕ) : ℝ) / ((b : ℝ) * (c : ℝ) * (L_c : ℝ) * (a : ℝ)) ≤
        (Nat.gcd g c : ℝ) / ((b : ℝ) * (d : ℝ) * (a : ℝ) * (c : ℝ)) := by
    intro a ha
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdg (by omega)
    have hgc_le : g / Nat.gcd g c ≤ L_c := Nat.le_of_dvd hL_pos (Nat.dvd_lcm_right _ _)
    have hmul_le : g ≤ Nat.gcd g c * L_c := by
      have h1 : g = Nat.gcd g c * (g / Nat.gcd g c) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left g c)).symm
      conv_lhs => rw [h1]
      exact Nat.mul_le_mul_left _ hgc_le
    have hmul_leR : (g : ℝ) ≤ (Nat.gcd g c : ℝ) * (L_c : ℝ) := by exact_mod_cast hmul_le
    have hgd_eq : (d : ℝ) * ((g / d : ℕ) : ℝ) = (g : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdg
    have hpos1 : (0 : ℝ) < (b : ℝ) * (c : ℝ) * (L_c : ℝ) * (a : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < (b : ℝ) * (d : ℝ) * (a : ℝ) * (c : ℝ) := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hlhs : ((g / d : ℕ) : ℝ) * ((b : ℝ) * (d : ℝ) * (a : ℝ) * (c : ℝ)) =
        (g : ℝ) * ((b : ℝ) * (a : ℝ) * (c : ℝ)) := by
      calc ((g / d : ℕ) : ℝ) * ((b : ℝ) * (d : ℝ) * (a : ℝ) * (c : ℝ))
          = ((d : ℝ) * ((g / d : ℕ) : ℝ)) * ((b : ℝ) * (a : ℝ) * (c : ℝ)) := by ring
        _ = (g : ℝ) * ((b : ℝ) * (a : ℝ) * (c : ℝ)) := by rw [hgd_eq]
    have hrhs : (Nat.gcd g c : ℝ) * ((b : ℝ) * (c : ℝ) * (L_c : ℝ) * (a : ℝ)) =
        ((Nat.gcd g c : ℝ) * (L_c : ℝ)) * ((b : ℝ) * (a : ℝ) * (c : ℝ)) := by ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right hmul_leR (by positivity)
  exact ⟨hL_pos, hc0_pos, hg_dvd, hcL_eq, hL_le, hc0_le, hiff_q, hiff_gcd, hineq⟩

/-- Dyadic decomposition of a nonnegative summable series over `ℕ` with `f 0 = 0`:
`∑' n : ℕ, f n = ∑' j : ℕ, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n`. -/
theorem tsum_nat_eq_tsum_dyadic {f : ℕ → ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ n, 0 ≤ f n)
    (hf_sum : Summable f) :
    (∑' n : ℕ, f n) = ∑' j : ℕ, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n := by
  have hpart (N : ℕ) :
      (∑ j ∈ Finset.range N, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n) =
        ∑ n ∈ Finset.Ico 1 (2 ^ N), f n := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hdisj : Disjoint (Finset.Ico 1 (2 ^ k)) (Finset.Ico (2 ^ k) (2 ^ (k + 1))) :=
        Finset.Ico_disjoint_Ico_consecutive 1 (2 ^ k) (2 ^ (k + 1))
      rw [← Finset.sum_union hdisj, Finset.Ico_union_Ico_eq_Ico (Nat.one_le_two_pow)
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))]
  have hhas : HasSum (fun j : ℕ => ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n) (∑' n : ℕ, f n) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => Finset.sum_nonneg fun n _ => hf_nn n)]
    have hfun : (fun N : ℕ => ∑ j ∈ Finset.range N, ∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n) =
        (fun N : ℕ => ∑ n ∈ Finset.range (2 ^ N), f n) := by
      funext N
      rw [hpart N]
      have hsub : Finset.range (2 ^ N) = insert 0 (Finset.Ico 1 (2 ^ N)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        have : 1 ≤ 2 ^ N := Nat.one_le_two_pow
        omega
      rw [hsub, Finset.sum_insert (by simp), hf0, zero_add]
    rw [hfun]
    have htend : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, f n) atTop (nhds (∑' n : ℕ, f n)) :=
      (hasSum_iff_tendsto_nat_of_nonneg hf_nn (∑' n : ℕ, f n)).mp hf_sum.hasSum
    have hpow_tend : Tendsto (fun N : ℕ => 2 ^ N) atTop atTop :=
      tendsto_atTop_mono (fun N => Nat.lt_two_pow_self.le) tendsto_id
    exact htend.comp hpow_tend
  exact hhas.tsum_eq.symm

/-- Reindexing a `ℤ`-series restricted to multiples of `ν ≥ 1`. -/
theorem tsum_int_dvd_eq {f : ℤ → ℝ} {ν : ℕ} (hν : 1 ≤ ν) :
    (∑' k : ℤ, if (ν : ℤ) ∣ k then f k else 0) = ∑' k' : ℤ, f ((ν : ℤ) * k') := by
  have hν0 : (ν : ℤ) ≠ 0 := by exact_mod_cast (by omega : ν ≠ 0)
  have hinj : Function.Injective (fun k' : ℤ => (ν : ℤ) * k') := mul_right_injective₀ hν0
  let g : ℤ → ℝ := fun k => if (ν : ℤ) ∣ k then f k else 0
  have h1 : (∑' k' : ℤ, g ((ν : ℤ) * k')) = ∑' k : ℤ, g k :=
    hinj.tsum_eq fun k hk => by
      simp only [Function.mem_support, ne_eq, g] at hk
      by_cases hd : (ν : ℤ) ∣ k
      · rcases hd with ⟨k', rfl⟩; exact ⟨k', rfl⟩
      · rw [ite_eq_right hd] at hk; exact absurd rfl hk
  rw [← h1]
  exact tsum_congr fun k' => by unfold g; rw [ite_eq_left (dvd_mul_right _ _)]

/-- Reindexing a `ℤ`-series restricted to a residue class `(r : ZMod R) = a`. -/
theorem tsum_int_zmod_eq_shift {R : ℕ} [NeZero R] (f : ℤ → ℂ) (a : ℤ) :
    (∑' k : ℤ, f (k * (R : ℤ) - a)) =
      ∑' r : ℤ, if (r : ZMod R) = -(a : ZMod R) then f r else 0 := by
  have hR0 : (R : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne R
  have hinj : Function.Injective (fun k : ℤ => k * (R : ℤ) - a) := fun k₁ k₂ h => by
    have h1 : k₁ * (R : ℤ) = k₂ * (R : ℤ) := by linarith
    exact mul_right_cancel₀ hR0 h1
  have hcong (k : ℤ) : ((k * (R : ℤ) - a : ℤ) : ZMod R) = -(a : ZMod R) := by
    push_cast; simp
  let g : ℤ → ℂ := fun r => if (r : ZMod R) = -(a : ZMod R) then f r else 0
  have h1 : (∑' k : ℤ, g (k * (R : ℤ) - a)) = ∑' r : ℤ, g r :=
    hinj.tsum_eq fun r hr => by
      simp only [Function.mem_support, ne_eq, g] at hr
      by_cases h : (r : ZMod R) = -(a : ZMod R)
      · have h0 : ((r + a : ℤ) : ZMod R) = 0 := by push_cast; rw [h, neg_add_cancel]
        have hdvd : (R : ℤ) ∣ r + a := (ZMod.intCast_zmod_eq_zero_iff_dvd (r + a) R).mp h0
        rcases hdvd with ⟨k, hk⟩
        exact ⟨k, by linarith⟩
      · rw [ite_eq_right h] at hr; exact absurd rfl hr
  rw [← h1]
  exact tsum_congr fun k => by unfold g; rw [ite_eq_left (hcong k)]

/-- Elementary `k = 0` Fourier bound on `[a, b]`: `‖𝓕 f ξ‖ ≤ (b - a) * K`. -/
theorem norm_fourier_compact_le {f : ℝ → ℂ} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hcont : Continuous f) (hsupp : ∀ x ∉ Set.Icc a b, f x = 0) (hb : ∀ x, ‖f x‖ ≤ K) (ξ : ℝ) :
    ‖𝓕 f ξ‖ ≤ (b - a) * K := by
  have h1 := (fourier_ck_decay (k := 0) hab hK hK (contDiff_zero.mpr hcont) hsupp hb
    (by simpa [iteratedDeriv_zero] using hb) ξ).1
  exact h1

/-- Scaling change of variable for Fourier transform: `𝓕 (t ↦ g (t / T₀)) ξ = T₀ * 𝓕 g (T₀ * ξ)`. -/
theorem fourier_comp_div {g : ℝ → ℂ} {T₀ : ℝ} (hT : 0 < T₀) (ξ : ℝ) :
    𝓕 (fun t : ℝ => g (t / T₀)) ξ =
      (T₀ : ℂ) * ∫ τ : ℝ, g τ * Complex.exp (-(2 * ↑Real.pi * Complex.I * ((T₀ * ξ : ℝ) : ℂ) * (τ : ℂ))) := by
  rw [Real.fourier_eq']
  have h1 : (∫ v : ℝ, Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) • g (v / T₀)) =
      ∫ v : ℝ, g (T₀⁻¹ * v) * Complex.exp (-(2 * ↑Real.pi * Complex.I * (ξ : ℂ) * (v : ℂ))) := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm (Complex.exp _), div_eq_inv_mul]
    refine congrArg (g (T₀⁻¹ * v) * ·) (congrArg Complex.exp ?_)
    push_cast; ring
  rw [h1]
  have hsub := Measure.integral_comp_mul_left
    (fun τ : ℝ => g τ * Complex.exp (-(2 * ↑Real.pi * Complex.I * ((T₀ * ξ : ℝ) : ℂ) * (τ : ℂ)))) T₀⁻¹
  simp only [abs_of_pos hT, inv_inv, Complex.real_smul] at hsub
  rw [← hsub]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  refine congrArg (g (T₀⁻¹ * v) * ·) (congrArg Complex.exp ?_)
  have hreal : ξ * v = T₀ * ξ * (T₀⁻¹ * v) := by field_simp [hT.ne']
  have hc := congrArg (fun r : ℝ => -(2 * ↑Real.pi * Complex.I * (r : ℂ))) hreal
  simpa [Complex.ofReal_mul, mul_assoc] using hc

/-! ### 2. Range 1 `t`-Poisson Evaluation (`l = 0` Ramanujan + `l ≠ 0` Non-Stationary Decay) -/

/-- Exact `t`-Poisson evaluation for a single Range 1 tuple `(R, T₀, Φ_rec, ξ₁, A_mod)`:
separates `l = 0` (bounded by `gcd(R, |A_num|)`) from `l ≠ 0` (crushed by `fourier_prod_A1_nonstat K`). -/
theorem range1_t_sum_bound (K : ℕ) (hK2 : 2 ≤ K) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ {A₁ Ψ : ℝ → ℂ} {M K_A K_Ψ T₀ Φ_rec ξ₁ : ℝ} {R : ℕ} [NeZero R]
        {A_num : ℤ} {u_mod : (ZMod R)ˣ},
        0 < M → 0 ≤ K_A → 0 ≤ K_Ψ → 0 < T₀ →
        A_num ≠ 0 →
        Continuous A₁ → (∀ x ∉ Set.Icc (M / 2) (2 * M), A₁ x = 0) → (∀ x, ‖A₁ x‖ ≤ K_A) →
        ContDiff ℝ K Ψ → (∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, Ψ τ = 0) →
        (∀ j ≤ K, ∀ τ, ‖iteratedDeriv j Ψ τ‖ ≤ K_Ψ) →
        4 * |Φ_rec| + 8 * M * |ξ₁| ≤ T₀ / (R : ℝ) →
        1 ≤ T₀ / (R : ℝ) →
        ‖∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
            Ψ ((t : ℝ) / T₀) * 𝓕 A₁ (ξ₁ / ((t : ℝ) / T₀)) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / ((t : ℝ) / T₀) : ℝ) : ℂ)) *
              ZMod.stdAddChar (((A_num : ZMod R) * ((u_mod⁻¹ : (ZMod R)ˣ) : ZMod R)) * (t : ZMod R)⁻¹)‖ ≤
          10 * K_Ψ * K_A * M * (T₀ / (R : ℝ)) * (Nat.gcd R A_num.natAbs : ℝ) +
            4 * C_K * K_Ψ * K_A * M * T₀ * (T₀ / (R : ℝ)) ^ (-(K : ℤ)) := by
  obtain ⟨CK, hCK_pos, hCK⟩ := fourier_prod_A1_nonstat K
  refine ⟨CK, hCK_pos, fun {A₁ Ψ M K_A K_Ψ T₀ Φ_rec ξ₁ R} _ {A_num u_mod}
      hM hKA hKΨ hT0 hAnum hA₁_cont hA₁_supp hA₁_bd hΨ_sm hΨ_supp hΨ_bd hns hTR1 => ?_⟩
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast NeZero.pos R
  let g : ℝ → ℂ := fun τ =>
    if 1 / 2 < τ then
      Ψ τ * 𝓕 A₁ (ξ₁ / τ) * Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / τ : ℝ) : ℂ))
    else 0
  let f : ℝ → ℂ := fun t => g (t / T₀)
  have hg_supp : ∀ τ ∉ Set.Icc (3 / 4 : ℝ) 5, g τ = 0 := fun τ hτ => by
    unfold g; split_ifs with h
    · rw [hΨ_supp τ hτ, zero_mul, zero_mul]
    · rfl
  have hf_supp : ∀ t ∉ Set.Icc (3 / 4 * T₀) (5 * T₀), f t = 0 := fun t ht => by
    unfold f
    refine hg_supp (t / T₀) fun hm => ht ?_
    exact ⟨(le_div_iff₀ hT0).mp hm.1, (div_le_iff₀ hT0).mp hm.2⟩
  have hg_sm : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro τ
    by_cases hτ : τ ∈ Set.Icc (3 / 4 : ℝ) 5
    · have hτ_open : τ ∈ Set.Ioo (1 / 2 : ℝ) 6 := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hev : g =ᶠ[𝓝 τ] fun s =>
          Ψ s * 𝓕 A₁ (ξ₁ / s) * Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / s : ℝ) : ℂ)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hτ_open] with s hs
        unfold g; rw [ite_eq_left hs.1]
      have h1 : ContDiffAt ℝ 2 Ψ τ := (hΨ_sm.of_le (by exact_mod_cast hK2)).contDiffAt
      have h2 : ContDiffAt ℝ 2 (fun s => 𝓕 A₁ (ξ₁ / s)) τ :=
        (contDiffOn_fourier_inv_scale hM hA₁_cont hA₁_supp ξ₁).contDiffAt (isOpen_Ioo.mem_nhds hτ_open)
      have h3 : ContDiffAt ℝ 2 (fun s => Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / s : ℝ) : ℂ))) τ :=
        Complex.contDiff_exp.contDiffAt.comp τ (contDiffAt_const.mul
          (Complex.ofRealCLM.contDiff.contDiffAt.comp τ (contDiffAt_const.div contDiffAt_id (by linarith [hτ.1]))))
      exact ((h1.mul h2).mul h3).congr_of_eventuallyEq hev
    · have hev : g =ᶠ[𝓝 τ] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hτ] with s hs; exact hg_supp s hs
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hf_sm : ContDiff ℝ 2 f := hg_sm.comp (contDiff_id.div_const T₀)
  -- Rewrite the finite sum using `f t` and apply `poisson_kloosterman_c2`.
  have hsum_eq :
      (∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
          Ψ ((t : ℝ) / T₀) * 𝓕 A₁ (ξ₁ / ((t : ℝ) / T₀)) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / ((t : ℝ) / T₀) : ℝ) : ℂ)) *
            ZMod.stdAddChar (((A_num : ZMod R) * ((u_mod⁻¹ : (ZMod R)ˣ) : ZMod R)) * (t : ZMod R)⁻¹)) =
        ∑ t ∈ (Finset.Icc 1 ⌊5 * T₀⌋₊).filter (fun t => t.Coprime R),
          f (t : ℝ) * ZMod.stdAddChar (((A_num : ZMod R) * ((u_mod⁻¹ : (ZMod R)ˣ) : ZMod R)) * (t : ZMod R)⁻¹) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold f g
    by_cases hgt : 1 / 2 < (t : ℝ) / T₀
    · rw [ite_eq_left hgt]
    · rw [ite_eq_right hgt, hΨ_supp ((t : ℝ) / T₀) (fun hm => hgt (by linarith [hm.1])), zero_mul, zero_mul]
  rw [hsum_eq, poisson_kloosterman_c2 (A := 3 / 4 * T₀) (B := 5 * T₀) (by positivity) (by linarith) hf_sm hf_supp]
  -- Evaluate `𝓕 f (l / R)` as `T₀ * ∫ τ, Ψ τ * 𝓕 A₁ (ξ₁ / τ) * exp(2πi (Φ_rec / τ - (l * T₀ / R) * τ))`.
  have hfour_eq (l : ℤ) :
      𝓕 f ((l : ℝ) / (R : ℝ)) =
        (T₀ : ℂ) * ∫ τ : ℝ, Ψ τ * 𝓕 A₁ (ξ₁ / τ) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / τ - (l : ℝ) * (T₀ / (R : ℝ)) * τ : ℝ) : ℂ)) := by
    rw [fourier_comp_div hT0]
    refine congrArg ((T₀ : ℂ) * ·) (integral_congr_ae (Eventually.of_forall fun τ => ?_))
    by_cases hτ : τ ∈ Set.Icc (3 / 4 : ℝ) 5
    · have hgt : 1 / 2 < τ := by linarith [hτ.1]
      dsimp only; unfold g; rw [ite_eq_left hgt, mul_assoc, ← Complex.exp_add]
      refine congrArg (Ψ τ * 𝓕 A₁ (ξ₁ / τ) * ·) (congrArg Complex.exp ?_)
      push_cast; ring
    · dsimp only; rw [hg_supp τ hτ, hΨ_supp τ hτ, zero_mul, zero_mul, zero_mul]
  -- Bound the `l = 0` term.
  have hl0_bd :
      ‖((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((0 : ℝ) / (R : ℝ)) *
          kloostermanSum R (0 : ZMod R) ((A_num : ZMod R) * ((u_mod⁻¹ : (ZMod R)ˣ) : ZMod R))‖ ≤
        10 * K_Ψ * K_A * M * (T₀ / (R : ℝ)) * (Nat.gcd R A_num.natAbs : ℝ) := by
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    have hkl := norm_kloostermanSum_zero_left_mul_unit_le R hAnum u_mod
    have hF0 : ‖𝓕 f ((0 : ℝ) / (R : ℝ))‖ ≤ 10 * K_Ψ * K_A * M * T₀ := by
      have h0 : 𝓕 f ((0 : ℝ) / (R : ℝ)) = 𝓕 f (((0 : ℤ) : ℝ) / (R : ℝ)) := by simp
      rw [h0, hfour_eq 0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT0.le]
      have hIcc : (∫ τ : ℝ, Ψ τ * 𝓕 A₁ (ξ₁ / τ) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / τ - ((0 : ℤ) : ℝ) * (T₀ / (R : ℝ)) * τ : ℝ) : ℂ))) =
          ∫ τ in Set.Icc (3 / 4 : ℝ) 5, Ψ τ * 𝓕 A₁ (ξ₁ / τ) *
            Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / τ - ((0 : ℤ) : ℝ) * (T₀ / (R : ℝ)) * τ : ℝ) : ℂ)) := by
        rw [← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        by_cases hτ : τ ∈ Set.Icc (3 / 4 : ℝ) 5
        · rw [Set.indicator_of_mem hτ]
        · dsimp only; rw [Set.indicator_of_notMem hτ, hΨ_supp τ hτ, zero_mul, zero_mul]
      rw [hIcc]
      have hint_bd :
          ‖∫ τ in Set.Icc (3 / 4 : ℝ) 5, Ψ τ * 𝓕 A₁ (ξ₁ / τ) *
              Complex.exp (2 * ↑Real.pi * Complex.I * ((Φ_rec / τ - ((0 : ℤ) : ℝ) * (T₀ / (R : ℝ)) * τ : ℝ) : ℂ))‖ ≤
            10 * K_Ψ * K_A * M := by
        refine (norm_setIntegral_le_of_norm_le_const (C := K_Ψ * (2 * M * K_A))
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) fun τ _ => ?_).trans ?_
        · rw [norm_mul, norm_mul]
          have hexp1 : ‖Complex.exp (2 * ↑Real.pi * Complex.I *
              ((Φ_rec / τ - ((0 : ℤ) : ℝ) * (T₀ / (R : ℝ)) * τ : ℝ) : ℂ))‖ = 1 := by
            have hre : (2 * ↑Real.pi * Complex.I *
                ((Φ_rec / τ - ((0 : ℤ) : ℝ) * (T₀ / (R : ℝ)) * τ : ℝ) : ℂ)).re = 0 := by simp [Complex.mul_re]
            rw [Complex.norm_exp, hre, Real.exp_zero]
          rw [hexp1, mul_one]
          have h1 : ‖Ψ τ‖ ≤ K_Ψ := by simpa [iteratedDeriv_zero] using hΨ_bd 0 (Nat.zero_le K) τ
          have h2 : ‖𝓕 A₁ (ξ₁ / τ)‖ ≤ 2 * M * K_A := by
            refine (norm_fourier_compact_le (by linarith) hKA hA₁_cont hA₁_supp hA₁_bd (ξ₁ / τ)).trans ?_
            nlinarith
          exact mul_le_mul h1 h2 (norm_nonneg _) hKΨ
        · rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
          have : 0 ≤ K_Ψ * K_A * M := by positivity
          nlinarith
      calc T₀ * ‖∫ τ in Set.Icc (3 / 4 : ℝ) 5, _‖ ≤ T₀ * (10 * K_Ψ * K_A * M) :=
            mul_le_mul_of_nonneg_left hint_bd hT0.le
        _ = 10 * K_Ψ * K_A * M * T₀ := by ring
    calc (R : ℝ)⁻¹ * ‖𝓕 f ((0 : ℝ) / (R : ℝ))‖ *
          ‖kloostermanSum R 0 ((A_num : ZMod R) * ((u_mod⁻¹ : (ZMod R)ˣ) : ZMod R))‖
        ≤ (R : ℝ)⁻¹ * (10 * K_Ψ * K_A * M * T₀) * (Nat.gcd R A_num.natAbs : ℝ) := by gcongr
      _ = 10 * K_Ψ * K_A * M * (T₀ / (R : ℝ)) * (Nat.gcd R A_num.natAbs : ℝ) := by ring
  -- Bound each `l ≠ 0` term by `CK * K_Ψ * K_A * M * T₀ * (T₀ / R)^(-K) * |l|^(-K)`.
  have hl_ne_bd (l : ℤ) (hl : l ≠ 0) :
      ‖((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ)) *
          kloostermanSum R (l : ZMod R) ((A_num : ZMod R) * ((u_mod⁻¹ : (ZMod R)ˣ) : ZMod R))‖ ≤
        CK * K_Ψ * K_A * M * T₀ * (T₀ / (R : ℝ)) ^ (-(K : ℤ)) * |(l : ℝ)| ^ (-(K : ℤ)) := by
    have hl1 : (1 : ℝ) ≤ |(l : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |l| := Int.one_le_abs hl
      rw [← Int.cast_abs]; exact_mod_cast h1
    have hξt_abs : |(l : ℝ) * (T₀ / (R : ℝ))| = |(l : ℝ)| * (T₀ / (R : ℝ)) := by
      rw [abs_mul, abs_of_pos (div_pos hT0 hR_pos)]
    have hξt_ge1 : 1 ≤ |(l : ℝ) * (T₀ / (R : ℝ))| := by rw [hξt_abs]; nlinarith
    have hns_l : 4 * |Φ_rec| + 8 * M * |ξ₁| ≤ |(l : ℝ) * (T₀ / (R : ℝ))| := by
      rw [hξt_abs]; exact hns.trans (by nlinarith)
    rw [hfour_eq l, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      Complex.norm_real, Real.norm_of_nonneg hT0.le]
    have hkl : ‖kloostermanSum R (l : ZMod R) ((A_num : ZMod R) * ((u_mod⁻¹ : (ZMod R)ˣ) : ZMod R))‖ ≤ (R : ℝ) := by
      unfold kloostermanSum
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ x : (ZMod R)ˣ, ‖ZMod.stdAddChar ((l : ZMod R) * (x : ZMod R) +
          ((A_num : ZMod R) * ((u_mod⁻¹ : (ZMod R)ˣ) : ZMod R)) * ((x⁻¹ : (ZMod R)ˣ) : ZMod R))‖ ≤ 1 := fun x =>
        le_of_eq ((ZMod.toCircle _).norm_coe)
      refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hcard : Fintype.card (ZMod R)ˣ ≤ R := by
        rw [ZMod.card_units_eq_totient]; exact Nat.totient_le R
      exact_mod_cast hcard
    have hint := hCK hM hKA hKΨ hA₁_cont hA₁_supp hA₁_bd hΨ_sm hΨ_supp hΨ_bd hns_l hξt_ge1
    rw [hξt_abs, mul_zpow] at hint
    calc (R : ℝ)⁻¹ * (T₀ * ‖∫ τ : ℝ, _‖) * ‖kloostermanSum R (l : ZMod R) _‖
        ≤ (R : ℝ)⁻¹ * (T₀ * (CK * K_Ψ * K_A * M * (|(l : ℝ)| ^ (-(K : ℤ)) * (T₀ / (R : ℝ)) ^ (-(K : ℤ))))) * (R : ℝ) := by
          gcongr
      _ = CK * K_Ψ * K_A * M * T₀ * (T₀ / (R : ℝ)) ^ (-(K : ℤ)) * |(l : ℝ)| ^ (-(K : ℤ)) := by
          field_simp [hR_pos.ne']
  -- Summability of `|l|^(-K)` over `l ≠ 0` and bound `∑_{l ≠ 0} |l|^(-K) ≤ 4`.
  have hsum_inv_sq : Summable (fun l : ℤ => if l = 0 then (0 : ℝ) else |(l : ℝ)| ^ (-(K : ℤ))) := by
    have hdom : Summable (fun l : ℤ => if l = 0 then (0 : ℝ) else (1 + 1 * |(l : ℝ)|) ^ (-(2 : ℝ))) := by
      have h1 : Summable (fun l : ℤ => if l = 0 then (0 : ℝ) else (1 + 1 * |(l : ℝ)|) ^ (-(2 : ℝ))) := by
        have hpos : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
          Real.summable_nat_rpow_inv.mpr (by norm_num)
        refine (Summable.of_nonneg_of_le (fun l => by split_ifs <;> positivity)
          (f := fun l : ℤ => if l = 0 then (0 : ℝ) else ((l.natAbs : ℝ) ^ (2 : ℝ))⁻¹) (fun l => ?_) ?_)
        · split_ifs with hl
          · exact le_rfl
          · have hpos_l : (0 : ℝ) < (l.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hl
            rw [Real.rpow_neg (by positivity), one_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hpos_l.le (by linarith) (by norm_num))
        · rw [summable_int_iff_summable_nat_and_neg]
          constructor
          · exact hpos.congr fun n => by
              rcases eq_or_ne n 0 with rfl | hn
              · simp
              · simp [hn]
          · exact hpos.congr fun n => by
              rcases eq_or_ne n 0 with rfl | hn
              · simp
              · simp [hn]
      exact h1
    refine Summable.of_nonneg_of_le (fun l => by split_ifs <;> positivity) (fun l => ?_) (hdom.mul_left 4)
    split_ifs with hl
    · simp
    · have hl1 : (1 : ℝ) ≤ |(l : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |l| := Int.one_le_abs hl
        rw [← Int.cast_abs]; exact_mod_cast h1
      have h1 : |(l : ℝ)| ^ (-(K : ℤ)) ≤ |(l : ℝ)| ^ (-2 : ℤ) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_ofNat]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hl1 hK2)
      have h2 : |(l : ℝ)| ^ (-2 : ℤ) ≤ 4 * (1 + 1 * |(l : ℝ)|) ^ (-(2 : ℝ)) := by
        rw [zpow_neg, zpow_ofNat, Real.rpow_neg (by positivity), Real.rpow_two, one_mul,
          ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact h1.trans h2
  have hsum_le4 : (∑' l : ℤ, if l = 0 then (0 : ℝ) else |(l : ℝ)| ^ (-(K : ℤ))) ≤ 4 := by
    have hnat : (∑' l : ℤ, if l = 0 then (0 : ℝ) else |(l : ℝ)| ^ (-(K : ℤ))) =
        2 * ∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) ^ (-(K : ℤ))) := by
      have h1 : (∑' l : ℤ, if l = 0 then (0 : ℝ) else |(l : ℝ)| ^ (-(K : ℤ))) =
          (∑' n : ℕ, if (n : ℤ) = 0 then (0 : ℝ) else |((n : ℤ) : ℝ)| ^ (-(K : ℤ))) +
          (∑' n : ℕ, if (-(n + 1 : ℕ) : ℤ) = 0 then (0 : ℝ) else |((-(n + 1 : ℕ) : ℤ) : ℝ)| ^ (-(K : ℤ))) := by
        rw [tsum_of_add_one_of_neg_add_one]
        · have hpos0 := (hsum_inv_sq.comp_injective Int.ofNat_injective).tsum_eq_zero_add
          simp only [Function.comp_apply, Int.ofNat_eq_natCast, Nat.cast_zero, ite_true, zero_add] at hpos0
          simp only [Int.cast_zero, ite_true, add_zero]
          rw [hpos0]
          refine congrArg₂ (· + ·) (tsum_congr fun n => by push_cast; rfl) (tsum_congr fun n => by push_cast; rfl)
        · exact (hsum_inv_sq.comp_injective Int.ofNat_injective).comp_injective Nat.succ_injective
        · exact hsum_inv_sq.comp_injective (fun a b h => by omega)
      rw [h1]
      have ha : (∑' n : ℕ, if (n : ℤ) = 0 then (0 : ℝ) else |((n : ℤ) : ℝ)| ^ (-(K : ℤ))) =
          ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(K : ℤ)) :=
        tsum_congr fun n => by
          rcases eq_or_ne n 0 with rfl | hn
          · simp
          · simp [hn, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      have hb : (∑' n : ℕ, if (-(n + 1 : ℕ) : ℤ) = 0 then (0 : ℝ) else |((-(n + 1 : ℕ) : ℤ) : ℝ)| ^ (-(K : ℤ))) =
          ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(K : ℤ)) := by
        have hpos_sum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(K : ℤ))) :=
          (hsum_inv_sq.comp_injective Int.ofNat_injective).congr fun n => by
            rcases eq_or_ne n 0 with rfl | hn
            · simp
            · simp [hn, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        rw [hpos_sum.tsum_eq_zero_add]
        simp only [ite_true, zero_add]
        refine tsum_congr fun n => ?_
        have hne : (-(n + 1 : ℕ) : ℤ) ≠ 0 := by omega
        rw [ite_eq_right hne, ite_eq_right (Nat.succ_ne_zero n)]
        have hcast : |((-(n + 1 : ℕ) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
          rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]
        rw [hcast]
      rw [ha, hb]; ring
    rw [hnat]
    have hnat_sum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(K : ℤ))) :=
      (hsum_inv_sq.comp_injective Int.ofNat_injective).congr fun n => by
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simp [hn, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    have h2 : (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(K : ℤ))) ≤ 2 := by
      refine hnat_sum.tsum_le_of_sum_range_le fun N => ?_
      have hsub : (∑ n ∈ Finset.range N, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(K : ℤ))) ≤
          ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
        calc (∑ n ∈ Finset.range N, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(K : ℤ)))
            ≤ ∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(K : ℤ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
                (fun _ _ _ => by split_ifs <;> positivity)
          _ = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(K : ℤ)) := by
              have hr : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
                ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
              rw [hr, Finset.sum_insert (by simp), ite_eq_left rfl, zero_add]
              refine Finset.sum_congr rfl fun n hn => ite_eq_right (by have := (Finset.mem_Icc.mp hn).1; omega)
          _ ≤ ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
              rw [zpow_neg, zpow_natCast, one_div]
              exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1 hK2)
      exact hsub.trans (sum_inv_sq_Icc_le N)
    linarith
  -- Combine `l = 0` and `l ≠ 0` via `norm_tsum_le_tsum_norm`.
  let G : ℤ → ℂ := fun l =>
    ((R : ℝ)⁻¹ : ℂ) * 𝓕 f ((l : ℝ) / (R : ℝ)) *
      kloostermanSum R (l : ZMod R) ((A_num : ZMod R) * ((u_mod⁻¹ : (ZMod R)ˣ) : ZMod R))
  have hsum_single0 : Summable (fun l : ℤ =>
      if l = 0 then 10 * K_Ψ * K_A * M * (T₀ / (R : ℝ)) * (Nat.gcd R A_num.natAbs : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun l hl => ite_eq_right (by simpa using hl)
  have hG_norm_sum : Summable (fun l : ℤ => ‖G l‖) := by
    let B : ℤ → ℝ := fun l =>
      if l = 0 then 10 * K_Ψ * K_A * M * (T₀ / (R : ℝ)) * (Nat.gcd R A_num.natAbs : ℝ)
      else CK * K_Ψ * K_A * M * T₀ * (T₀ / (R : ℝ)) ^ (-(K : ℤ)) * |(l : ℝ)| ^ (-(K : ℤ))
    have hB_sum : Summable B := by
      have h1 : Summable (fun l : ℤ =>
          (if l = 0 then 10 * K_Ψ * K_A * M * (T₀ / (R : ℝ)) * (Nat.gcd R A_num.natAbs : ℝ) else 0) +
          (CK * K_Ψ * K_A * M * T₀ * (T₀ / (R : ℝ)) ^ (-(K : ℤ))) *
            (if l = 0 then (0 : ℝ) else |(l : ℝ)| ^ (-(K : ℤ)))) :=
        hsum_single0.add (hsum_inv_sq.mul_left _)
      exact h1.congr fun l => by unfold B; split_ifs <;> ring
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) hB_sum
    unfold B G
    split_ifs with hl
    · subst hl; simpa using hl0_bd
    · exact hl_ne_bd l hl
  calc ‖∑' l : ℤ, G l‖ ≤ ∑' l : ℤ, ‖G l‖ := norm_tsum_le_tsum_norm hG_norm_sum
    _ ≤ ∑' l : ℤ,
          ((if l = 0 then 10 * K_Ψ * K_A * M * (T₀ / (R : ℝ)) * (Nat.gcd R A_num.natAbs : ℝ) else 0) +
           (CK * K_Ψ * K_A * M * T₀ * (T₀ / (R : ℝ)) ^ (-(K : ℤ))) *
             (if l = 0 then (0 : ℝ) else |(l : ℝ)| ^ (-(K : ℤ)))) := by
        refine hG_norm_sum.tsum_le_tsum (fun l => ?_) (hsum_single0.add (hsum_inv_sq.mul_left _))
        by_cases hl : l = 0
        · subst hl; simp only [ite_true, mul_zero, add_zero]; simpa [G] using hl0_bd
        · simp only [ite_eq_right hl, zero_add]; exact hl_ne_bd l hl
    _ = 10 * K_Ψ * K_A * M * (T₀ / (R : ℝ)) * (Nat.gcd R A_num.natAbs : ℝ) +
          (CK * K_Ψ * K_A * M * T₀ * (T₀ / (R : ℝ)) ^ (-(K : ℤ))) *
            (∑' l : ℤ, if l = 0 then (0 : ℝ) else |(l : ℝ)| ^ (-(K : ℤ))) := by
        rw [Summable.tsum_add hsum_single0 (hsum_inv_sq.mul_left _), tsum_ite_eq, tsum_mul_left]
    _ ≤ 10 * K_Ψ * K_A * M * (T₀ / (R : ℝ)) * (Nat.gcd R A_num.natAbs : ℝ) +
          (CK * K_Ψ * K_A * M * T₀ * (T₀ / (R : ℝ)) ^ (-(K : ℤ))) * 4 := by gcongr
    _ = 10 * K_Ψ * K_A * M * (T₀ / (R : ℝ)) * (Nat.gcd R A_num.natAbs : ℝ) +
          4 * CK * K_Ψ * K_A * M * T₀ * (T₀ / (R : ℝ)) ^ (-(K : ℤ)) := by ring

/-! ### 3. Range 2 Inner `(f₂, m₂)`-Poisson Evaluation -/

/-- Exact ZMod lifting equivalence: in `ZMod (h * R')`, `(h : ZMod (h * R')) * x = (h : ZMod (h * R')) * y`
holds iff `(x : ZMod R') = (y : ZMod R')`. -/
private theorem zmod_mul_left_cast_iff {h R' : ℕ} [NeZero h] [NeZero R'] [NeZero (h * R')] (x y : ℤ) :
    (((h : ℤ) * x : ℤ) : ZMod (h * R')) = (((h : ℤ) * y : ℤ) : ZMod (h * R')) ↔
      (x : ZMod R') = (y : ZMod R') := by
  rw [ZMod.intCast_eq_intCast_iff, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  push_cast
  have hsub : (h : ℤ) * y - (h : ℤ) * x = (h : ℤ) * (y - x) := by ring
  rw [hsub]
  have hh0 : (h : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne h
  exact mul_dvd_mul_iff_left hh0

/-- Count of integer pairs `(k, r)` (`k ≠ 0`, `r ≠ 0`) with `k * r * M = D` (`D ≠ 0`, `M ≥ 1`):
bounded by `2 * D.natAbs.divisors.card`. -/
theorem count_prod_eq_divisors {D : ℤ} (hD : D ≠ 0) {M : ℕ} (hM : 1 ≤ M) :
    (∑' r : ℤ, if r = 0 then (0 : ℝ) else
      ∑' k : ℤ, if k = 0 then (0 : ℝ) else
        if k * r * (M : ℤ) = D then (1 : ℝ) else 0) ≤
      2 * (D.natAbs.divisors.card : ℝ) := by
  have hD_pos : 0 < D.natAbs := Int.natAbs_pos.mpr hD
  let S_pair : Finset (ℤ × ℤ) :=
    D.natAbs.divisors.biUnion fun d =>
      let q : ℤ := D / ((d : ℤ) * (M : ℤ))
      {((d : ℤ), q), ((-(d : ℤ)), -q)}
  have hS_card : (S_pair.card : ℝ) ≤ 2 * (D.natAbs.divisors.card : ℝ) := by
    have h1 : S_pair.card ≤ ∑ _d ∈ D.natAbs.divisors, 2 :=
      (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun d _ => by
        exact (Finset.card_insert_le _ _).trans (by simp))
    simp only [Finset.sum_const, smul_eq_mul] at h1
    exact_mod_cast (by linarith : S_pair.card ≤ 2 * D.natAbs.divisors.card)
  -- For each `r ≠ 0`, the inner `k`-sum has at most 1 nonzero term (`k = D / (r * M)`),
  -- and only `r` with `r.natAbs ∈ D.natAbs.divisors` can contribute!
  have hinner (r : ℤ) (hr : r ≠ 0) :
      (∑' k : ℤ, if k = 0 then (0 : ℝ) else if k * r * (M : ℤ) = D then (1 : ℝ) else 0) =
        if (r * (M : ℤ)) ∣ D then (1 : ℝ) else 0 := by
    have hrM : r * (M : ℤ) ≠ 0 := mul_ne_zero hr (by exact_mod_cast (by omega : M ≠ 0))
    by_cases hdvd : r * (M : ℤ) ∣ D
    · rw [ite_eq_left hdvd]
      let k₀ : ℤ := D / (r * (M : ℤ))
      have hk0_eq : k₀ * r * (M : ℤ) = D := by
        have := Int.ediv_mul_cancel hdvd
        unfold k₀; linarith
      have hk0_ne : k₀ ≠ 0 := fun h0 => by rw [h0, zero_mul, zero_mul] at hk0_eq; exact hD hk0_eq.symm
      rw [tsum_eq_single k₀]
      · rw [ite_eq_right hk0_ne, ite_eq_left hk0_eq]
      · intro k hk
        by_cases hk0' : k = 0
        · rw [ite_eq_left hk0']
        · rw [ite_eq_right hk0']
          refine ite_eq_right fun heq => hk ?_
          have h1 : k * (r * (M : ℤ)) = k₀ * (r * (M : ℤ)) := by linarith
          exact mul_right_cancel₀ hrM h1
    · rw [ite_eq_right hdvd]
      refine (tsum_congr fun k => ?_).trans tsum_zero
      split_ifs with hk0 heq
      · rfl
      · exact absurd ⟨k, by linarith⟩ hdvd
      · rfl
  have houter :
      (∑' r : ℤ, if r = 0 then (0 : ℝ) else
        ∑' k : ℤ, if k = 0 then (0 : ℝ) else if k * r * (M : ℤ) = D then (1 : ℝ) else 0) =
      ∑ r ∈ D.natAbs.divisors.biUnion (fun d => {(d : ℤ), -(d : ℤ)}),
        if r = 0 then (0 : ℝ) else if r * (M : ℤ) ∣ D then (1 : ℝ) else 0 := by
    have hcongr : (fun r : ℤ => if r = 0 then (0 : ℝ) else
          ∑' k : ℤ, if k = 0 then (0 : ℝ) else if k * r * (M : ℤ) = D then (1 : ℝ) else 0) =
        fun r : ℤ => if r = 0 then (0 : ℝ) else if r * (M : ℤ) ∣ D then (1 : ℝ) else 0 := by
      funext r
      by_cases hr : r = 0
      · simp [hr]
      · rw [ite_eq_right hr, ite_eq_right hr, hinner r hr]
    rw [hcongr]
    refine tsum_eq_sum fun r hr => ?_
    by_cases hr0 : r = 0
    · rw [ite_eq_left hr0]
    · rw [ite_eq_right hr0]
      refine ite_eq_right fun hdvd => hr ?_
      have hrd : r ∣ D := dvd_trans (dvd_mul_right r (M : ℤ)) hdvd
      have hnat : r.natAbs ∣ D.natAbs := Int.natAbs_dvd_natAbs.mpr hrd
      rw [Finset.mem_biUnion]
      refine ⟨r.natAbs, Nat.mem_divisors.mpr ⟨hnat, hD_pos.ne'⟩, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq r with hpos | hneg
      · exact Or.inl hpos
      · exact Or.inr hneg
  rw [houter]
  have hcard2 :
      (∑ r ∈ D.natAbs.divisors.biUnion (fun d => {(d : ℤ), -(d : ℤ)}),
          if r = 0 then (0 : ℝ) else if r * (M : ℤ) ∣ D then (1 : ℝ) else 0) ≤
        ((D.natAbs.divisors.biUnion (fun d => {(d : ℤ), -(d : ℤ)})).card : ℝ) := by
    calc (∑ r ∈ _, if r = 0 then (0 : ℝ) else if r * (M : ℤ) ∣ D then (1 : ℝ) else 0)
        ≤ ∑ _r ∈ D.natAbs.divisors.biUnion (fun d => {(d : ℤ), -(d : ℤ)}), (1 : ℝ) :=
          Finset.sum_le_sum fun r _ => by split_ifs <;> norm_num
      _ = ((D.natAbs.divisors.biUnion (fun d => {(d : ℤ), -(d : ℤ)})).card : ℝ) := by simp
  refine hcard2.trans ?_
  have hcb : (D.natAbs.divisors.biUnion (fun d => {(d : ℤ), -(d : ℤ)})).card ≤ 2 * D.natAbs.divisors.card := by
    have h1 := Finset.card_biUnion_le (s := D.natAbs.divisors) (t := fun d => ({(d : ℤ), -(d : ℤ)} : Finset ℤ))
    refine h1.trans ?_
    have h2 : (∑ d ∈ D.natAbs.divisors, ({(d : ℤ), -(d : ℤ)} : Finset ℤ).card) ≤
        ∑ _d ∈ D.natAbs.divisors, 2 :=
      Finset.sum_le_sum fun d _ => (Finset.card_insert_le _ _).trans (by simp)
    simp only [Finset.sum_const, smul_eq_mul] at h2
    linarith
  exact_mod_cast hcb

/-- Auxiliary `C^4` scaled bump bound: if `Φ` has `C^4` bound `K * L^(-k)` on `[L/2, 2L]`, then
`y ↦ Φ (s * y)` has `C^4` bound `K * (L/s)^(-k)` on `[L/(2s), 2L/s]` and Fourier decay
`‖𝓕 (y ↦ Φ (s * y)) ξ‖ ≤ 24 * K * (L / s) * (1 + (L / s) * |ξ|)^(-4)`. -/
theorem fourier_scaled_bump_c4 {Φ : ℝ → ℂ} {L K s : ℝ}
    (hL : 0 < L) (hK : 0 ≤ K) (hs : 0 < s)
    (hΦ_sm : ContDiff ℝ 4 Φ) (hΦ_supp : ∀ x ∉ Set.Icc (L / 2) (2 * L), Φ x = 0)
    (hΦ_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ x‖ ≤ K * L ^ (-(k : ℤ))) :
    let Φs : ℝ → ℂ := fun y => Φ (s * y)
    ContDiff ℝ 4 Φs ∧ (∀ y ∉ Set.Icc (L / s / 2) (2 * (L / s)), Φs y = 0) ∧
      (∀ ξ : ℝ, ‖𝓕 Φs ξ‖ ≤ 24 * K * (L / s) * (1 + (L / s) * |ξ|)⁻¹ ^ 4) := by
  intro Φs
  have hsm : ContDiff ℝ 4 Φs := hΦ_sm.comp (contDiff_const.mul contDiff_id)
  have hsupp : ∀ y ∉ Set.Icc (L / s / 2) (2 * (L / s)), Φs y = 0 := fun y hy => by
    unfold Φs
    refine hΦ_supp (s * y) fun hm => hy ?_
    exact ⟨by rw [div_div, div_le_iff₀ (by positivity)]; linarith [hm.1],
      by rw [mul_div_assoc', le_div_iff₀ hs]; linarith [hm.2]⟩
  have hderiv (k : ℕ) (hk : k ≤ 4) (y : ℝ) : ‖iteratedDeriv k Φs y‖ ≤ K * (L / s) ^ (-(k : ℤ)) := by
    have heq : ∀ m : ℕ, m ≤ 4 → ∀ z : ℝ, iteratedDeriv m Φs z = (s : ℂ) ^ m * iteratedDeriv m Φ (s * z) := by
      intro m
      induction m with
      | zero => intro _ z; simp [iteratedDeriv_zero, Φs]
      | succ n ih =>
        intro hn z
        rw [iteratedDeriv_succ, iteratedDeriv_succ, show iteratedDeriv n Φs = fun t => (s : ℂ) ^ n * iteratedDeriv n Φ (s * t)
          from funext (ih (by omega))]
        have hd : HasDerivAt (iteratedDeriv n Φ) (deriv (iteratedDeriv n Φ) (s * z)) (s * z) :=
          (hΦ_sm.differentiable_iteratedDeriv n (by exact_mod_cast (by omega : n < 4)) (s * z)).hasDerivAt
        have hlin : HasDerivAt (fun t : ℝ => s * t) s z := by simpa using (hasDerivAt_id z).const_mul s
        have hcomp : HasDerivAt (fun t : ℝ => iteratedDeriv n Φ (s * t))
            (s • deriv (iteratedDeriv n Φ) (s * z)) z := by simpa [Function.comp_def] using hd.scomp z hlin
        have hm := (hasDerivAt_const z ((s : ℂ) ^ n)).mul hcomp
        simp only [zero_mul, zero_add] at hm
        have hm' : HasDerivAt (fun t : ℝ => (s : ℂ) ^ n * iteratedDeriv n Φ (s * t))
            ((s : ℂ) ^ n * (s • deriv (iteratedDeriv n Φ) (s * z))) z :=
          hm.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        rw [hm'.deriv, Complex.real_smul, pow_succ]; ring
    rw [heq k hk y, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
    refine (mul_le_mul_of_nonneg_left (hΦ_bd k hk (s * y)) (pow_nonneg hs.le k)).trans_eq ?_
    rw [div_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_inv_eq_mul]; ring
  refine ⟨hsm, hsupp, fun ξ => ?_⟩
  have h1 := fourier_c4_scaled_decay (a := 1 / 2) (b := 2) (L := L / s) (K := K) (by norm_num)
    (div_pos hL hs) hK hsm (fun y hy => hsupp y (by
      intro hm; exact hy ⟨by linarith [hm.1], by linarith [hm.2]⟩))
    (fun y => by simpa [iteratedDeriv_zero] using hderiv 0 (by omega) y)
    (fun y => hderiv 4 le_rfl y) ξ
  exact h1.trans_eq (by ring)

/-- Exact evaluation of the `(f₂, u)` inner sum at a nonzero dual frequency `r₂ = h * r₂'`
via `unitFiberSum`, Möbius coprimality removal, and `f₂`-Poisson (`poisson_twisted_c2`). -/
theorem range2_inner_fiber_eval {Φ₂ : ℝ → ℂ} {F₂ KΦ : ℝ}
    {R c₀ A₀ h : ℕ} [NeZero R] {l σ r₂' : ℤ}
    (hF₂ : 0 < F₂) (hKΦ : 0 ≤ KΦ)
    (hcop_c₀ : R.Coprime c₀) (hσ : |σ| = 1)
    (hh_dvd : h ∣ R) (_hr₂' : r₂' ≠ 0) (hcop_r₂' : (R / h).Coprime r₂'.natAbs)
    (hΦ_sm : ContDiff ℝ 4 Φ₂) (hΦ_supp : ∀ x ∉ Set.Icc (F₂ / 2) (2 * F₂), Φ₂ x = 0)
    (hΦ_bd : ∀ k ≤ 4, ∀ x, ‖iteratedDeriv k Φ₂ x‖ ≤ KΦ * F₂ ^ (-(k : ℤ))) :
    let h₁ := Nat.gcd h A₀
    let h₂ := h / h₁
    let R' := R / h
    let B_f := A₀ / h₁
    (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, Φ₂ (f₂ : ℝ) *
        ∑ u : (ZMod R)ˣ,
          if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -(((h : ℤ) * r₂' : ℤ) : ZMod R)
          then ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) else 0) =
      if _hcopB : R'.Coprime B_f then
        ∑ w ∈ h.divisors,
          let h_l := h / w
          if _hw : w.Coprime R' ∧ ((h_l : ℕ) : ℤ) ∣ l then
            let l' : ℤ := l / (h_l : ℤ)
            ((ArithmeticFunction.moebius w : ℤ) : ℂ) * (h_l : ℂ) *
              ∑ ν ∈ R'.divisors.filter (fun ν => ν ≤ ⌊2 * F₂ / (h₂ : ℝ)⌋₊),
                ((ArithmeticFunction.moebius ν : ℤ) : ℂ) *
                  ∑' k_f : ℤ,
                    if (R' : ℤ) ∣ (k_f * (w : ℤ) * r₂' * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ))
                    then 𝓕 (fun y : ℝ => Φ₂ (((h₂ * ν : ℕ) : ℝ) * y)) ((k_f : ℝ) / (R' : ℝ))
                    else 0
          else 0
      else 0 := by
  intro h₁ h₂ R' B_f
  have hR_pos : 0 < R := NeZero.pos R
  have hσ_sq : σ * σ = 1 := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hσ with h | h <;> rw [h] <;> decide
  have hh_pos : 0 < h := Nat.pos_of_dvd_of_pos hh_dvd hR_pos
  have hR'_pos : 0 < R' := Nat.div_pos (Nat.le_of_dvd hR_pos hh_dvd) hh_pos
  have hhR'_eq : h * R' = R := Nat.mul_div_cancel' hh_dvd
  have : NeZero h := ⟨hh_pos.ne'⟩
  have : NeZero R' := ⟨hR'_pos.ne'⟩
  have : NeZero (h * R') := ⟨by rw [hhR'_eq]; exact hR_pos.ne'⟩
  have hh₁_pos : 0 < h₁ := Nat.gcd_pos_of_pos_left A₀ hh_pos
  have hh₂_pos : 0 < h₂ := Nat.div_pos (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h A₀)) hh₁_pos
  have hh₁₂_eq : h₁ * h₂ = h := Nat.mul_div_cancel' (Nat.gcd_dvd_left h A₀)
  have hA₀_eq : h₁ * B_f = A₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right h A₀)
  have hcop_h₂B : h₂.Coprime B_f := Nat.coprime_div_gcd_div_gcd hh₁_pos
  have hcop_R'c₀ : R'.Coprime c₀ := hcop_c₀.coprime_dvd_left (Nat.div_dvd_of_dvd hh_dvd)
  have hR'_R : (0 : ℝ) < (R' : ℝ) := by exact_mod_cast hR'_pos
  have hh₂_R : (0 : ℝ) < (h₂ : ℝ) := by exact_mod_cast hh₂_pos
  -- First characterize the `u`-congruence in `Inner (h * r₂')`!
  have hu_c₀ : (c₀ : ZMod R) = (ZMod.unitOfCoprime c₀ hcop_c₀.symm : ZMod R) :=
    (ZMod.coe_unitOfCoprime c₀ hcop_c₀.symm).symm
  have hu_c₀' : (c₀ : ZMod R') = (ZMod.unitOfCoprime c₀ hcop_R'c₀.symm : ZMod R') :=
    (ZMod.coe_unitOfCoprime c₀ hcop_R'c₀.symm).symm
  -- Construct the unit `u_r2' : (ZMod R')ˣ` with `(u_r2' : ZMod R') = (r₂' : ZMod R')`.
  let u_r2abs : (ZMod R')ˣ := ZMod.unitOfCoprime r₂'.natAbs hcop_r₂'.symm
  let u_r2' : (ZMod R')ˣ := if 0 ≤ r₂' then u_r2abs else -u_r2abs
  have hu_r2'_val : (u_r2' : ZMod R') = (r₂' : ZMod R') := by
    unfold u_r2'; split_ifs with hp
    · rw [ZMod.coe_unitOfCoprime, ← Int.cast_natCast, Int.natAbs_of_nonneg hp]
    · rw [Units.val_neg, ZMod.coe_unitOfCoprime]
      have hneg : -(r₂'.natAbs : ℤ) = r₂' := by omega
      rw [← Int.cast_natCast, ← Int.cast_neg, hneg]
  let u_σ : (ZMod R')ˣ := if σ = 1 then 1 else -1
  have hu_σ_val : (u_σ : ZMod R') = (σ : ZMod R') := by
    unfold u_σ
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hσ with h1 | h1
    · rw [ite_eq_left h1, h1]; simp
    · rw [ite_eq_right (by omega), h1]; simp
  -- Show every `f₂` in `Inner (h * r₂')` must satisfy `h₂ ∣ f₂`.
  have hstep_f2 (f₂ : ℕ) :
      (∑ u : (ZMod R)ˣ,
          if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -(((h : ℤ) * r₂' : ℤ) : ZMod R)
          then ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) else 0) =
        if hd : h₂ ∣ f₂ ∧ R'.Coprime B_f ∧ R'.Coprime (f₂ / h₂) then
          let f₂' := f₂ / h₂
          let v₀ : (ZMod R')ˣ :=
            (ZMod.unitOfCoprime B_f hd.2.1.symm) * (ZMod.unitOfCoprime f₂' hd.2.2.symm) *
              (ZMod.unitOfCoprime c₀ hcop_R'c₀.symm)⁻¹ * u_σ * (-u_r2')⁻¹
          ∑ w ∈ h.divisors,
            let h_l := h / w
            if hw : w.Coprime R' ∧ ((h_l : ℕ) : ℤ) ∣ l then
              ((ArithmeticFunction.moebius w : ℤ) : ℂ) * (h_l : ℂ) *
                ZMod.stdAddChar (((l / (h_l : ℤ) : ℤ) : ZMod R') *
                  (((ZMod.unitOfCoprime w hw.1)⁻¹ : (ZMod R')ˣ) : ZMod R') * (v₀ : ZMod R'))
            else 0
        else 0 := by
    -- Transport from `ZMod R` to `ZMod (h * R')` via `hhR'_eq`.
    have hcond_eq (u : (ZMod R)ˣ) :
        ((((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) =
          -(((h : ℤ) * r₂' : ℤ) : ZMod R)) ↔
        ((A₀ * f₂ : ℕ) : ZMod R) = -(((h : ℤ) * r₂' : ℤ) : ZMod R) * (σ : ZMod R) * (c₀ : ZMod R) * (u : ZMod R) := by
      have hσR : (σ : ZMod R) * (σ : ZMod R) = 1 := by rw [← Int.cast_mul, hσ_sq, Int.cast_one]
      have hcR : (c₀ : ZMod R)⁻¹ * (c₀ : ZMod R) = 1 := by
        rw [mul_comm]
        exact ZMod.mul_inv_of_unit _ (by rw [hu_c₀]; exact Units.isUnit _)
      have huR : ((u⁻¹ : (ZMod R)ˣ) : ZMod R) * (u : ZMod R) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      constructor
      · intro heq
        have h1 := congrArg (fun z : ZMod R => z * (σ : ZMod R) * (c₀ : ZMod R) * (u : ZMod R)) heq
        calc ((A₀ * f₂ : ℕ) : ZMod R)
            = ((A₀ * f₂ : ℕ) : ZMod R) * ((σ : ZMod R) * (σ : ZMod R)) *
                ((c₀ : ZMod R)⁻¹ * (c₀ : ZMod R)) * (((u⁻¹ : (ZMod R)ˣ) : ZMod R) * (u : ZMod R)) := by
              rw [hσR, hcR, huR, mul_one, mul_one, mul_one]
          _ = (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) *
                (σ : ZMod R) * (c₀ : ZMod R) * (u : ZMod R) := by push_cast; ring
          _ = -(((h : ℤ) * r₂' : ℤ) : ZMod R) * (σ : ZMod R) * (c₀ : ZMod R) * (u : ZMod R) := h1
      · intro heq
        have h1 : (((A₀ * f₂ : ℕ) : ℤ) : ZMod R) =
            -(((h : ℤ) * r₂' : ℤ) : ZMod R) * (σ : ZMod R) * (c₀ : ZMod R) * (u : ZMod R) := by
          simpa using heq
        calc (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R)
            = -(((h : ℤ) * r₂' : ℤ) : ZMod R) * ((σ : ZMod R) * (σ : ZMod R)) *
                ((c₀ : ZMod R)⁻¹ * (c₀ : ZMod R)) * (((u⁻¹ : (ZMod R)ˣ) : ZMod R) * (u : ZMod R)) := by
              rw [h1]; ring
          _ = -(((h : ℤ) * r₂' : ℤ) : ZMod R) := by rw [hσR, hcR, huR, mul_one, mul_one, mul_one]
    -- Show `h₂ ∣ f₂` is necessary!
    have hnec_h2 (u : (ZMod R)ˣ)
        (hu : ((A₀ * f₂ : ℕ) : ZMod R) = -(((h : ℤ) * r₂' : ℤ) : ZMod R) * (σ : ZMod R) * (c₀ : ZMod R) * (u : ZMod R)) :
        h₂ ∣ f₂ := by
      have hcast := congrArg (ZMod.castHom hh_dvd (ZMod h)) hu
      simp only [map_mul, map_neg, map_intCast, map_natCast] at hcast
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, neg_zero, zero_mul, zero_mul, zero_mul] at hcast
      have hd_h : h ∣ A₀ * f₂ := (ZMod.natCast_eq_zero_iff (A₀ * f₂) h).mp hcast
      have h1 : h₁ * h₂ ∣ h₁ * (B_f * f₂) := by rw [hh₁₂_eq, ← mul_assoc, hA₀_eq]; exact hd_h
      exact hcop_h₂B.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hh₁_pos).mp h1)
    -- Cast `u` to `ZMod R'`: when `h₂ ∣ f₂`, the equation in `ZMod R` is equivalent to `u mod R' = v₀`!
    have hlift (u : (ZMod R)ˣ) (hd2 : h₂ ∣ f₂) :
        (((A₀ * f₂ : ℕ) : ZMod R) = -(((h : ℤ) * r₂' : ℤ) : ZMod R) * (σ : ZMod R) * (c₀ : ZMod R) * (u : ZMod R)) ↔
        (((B_f * (f₂ / h₂) : ℕ) : ZMod R') =
          -(r₂' : ZMod R') * (σ : ZMod R') * (c₀ : ZMod R') *
            (ZMod.castHom (Nat.div_dvd_of_dvd hh_dvd) (ZMod R') (u : ZMod R))) := by
      have hAf_eq : A₀ * f₂ = h * (B_f * (f₂ / h₂)) := by
        calc A₀ * f₂ = (h₁ * B_f) * (h₂ * (f₂ / h₂)) := by rw [hA₀_eq, Nat.mul_div_cancel' hd2]
          _ = (h₁ * h₂) * (B_f * (f₂ / h₂)) := by ring
          _ = h * (B_f * (f₂ / h₂)) := by rw [hh₁₂_eq]
      let u_int : ℤ := ((u : ZMod R).val : ℤ)
      have hu_cast : (u_int : ZMod R) = (u : ZMod R) := by
        unfold u_int; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hu_cast' : (u_int : ZMod R') = ZMod.castHom (Nat.div_dvd_of_dvd hh_dvd) (ZMod R') (u : ZMod R) := by
        rw [← hu_cast, map_intCast]
      have hL : ((A₀ * f₂ : ℕ) : ZMod R) = (((h : ℤ) * ((B_f * (f₂ / h₂) : ℕ) : ℤ) : ℤ) : ZMod R) := by
        rw [hAf_eq, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
      have hR : -(((h : ℤ) * r₂' : ℤ) : ZMod R) * (σ : ZMod R) * (c₀ : ZMod R) * (u : ZMod R) =
          (((h : ℤ) * (-(r₂' * σ * (c₀ : ℤ) * u_int)) : ℤ) : ZMod R) := by
        rw [← hu_cast]; push_cast; ring
      rw [hL, hR, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
      have hR_int : (R : ℤ) = (h : ℤ) * (R' : ℤ) := by exact_mod_cast hhR'_eq.symm
      have hsub : (h : ℤ) * -(r₂' * σ * (c₀ : ℤ) * u_int) - (h : ℤ) * ((B_f * (f₂ / h₂) : ℕ) : ℤ) =
          (h : ℤ) * (-(r₂' * σ * (c₀ : ℤ) * u_int) - ((B_f * (f₂ / h₂) : ℕ) : ℤ)) := by ring
      rw [hR_int, hsub, mul_dvd_mul_iff_left (by exact_mod_cast hh_pos.ne' : (h : ℤ) ≠ 0),
        ← Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff, ← hu_cast']
      have hL' : (((B_f * (f₂ / h₂) : ℕ) : ℤ) : ZMod R') = ((B_f * (f₂ / h₂) : ℕ) : ZMod R') := Int.cast_natCast _
      have hR' : ((-(r₂' * σ * (c₀ : ℤ) * u_int) : ℤ) : ZMod R') =
          -(r₂' : ZMod R') * (σ : ZMod R') * (c₀ : ZMod R') * (u_int : ZMod R') := by push_cast; ring
      rw [hL', hR']
    by_cases hd : h₂ ∣ f₂ ∧ R'.Coprime B_f ∧ R'.Coprime (f₂ / h₂)
    · rw [dite_eq_left hd]
      set f₂' := f₂ / h₂
      let v₀ : (ZMod R')ˣ :=
        (ZMod.unitOfCoprime B_f hd.2.1.symm) * (ZMod.unitOfCoprime f₂' hd.2.2.symm) *
          (ZMod.unitOfCoprime c₀ hcop_R'c₀.symm)⁻¹ * u_σ * (-u_r2')⁻¹
      have hv₀_iff (u : (ZMod R)ˣ) :
          ((((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) =
            -(((h : ℤ) * r₂' : ℤ) : ZMod R)) ↔
          Units.map (ZMod.castHom (Nat.div_dvd_of_dvd hh_dvd) (ZMod R')).toMonoidHom u = v₀ := by
        rw [hcond_eq u, hlift u hd.1]
        have hval_iff :
            (Units.map (ZMod.castHom (Nat.div_dvd_of_dvd hh_dvd) (ZMod R')).toMonoidHom u = v₀) ↔
            (ZMod.castHom (Nat.div_dvd_of_dvd hh_dvd) (ZMod R') (u : ZMod R) = (v₀ : ZMod R')) :=
          Units.ext_iff
        rw [hval_iff]
        have hv₀_mul : -(r₂' : ZMod R') * (σ : ZMod R') * (c₀ : ZMod R') * (v₀ : ZMod R') =
            ((B_f * f₂' : ℕ) : ZMod R') := by
          have hv_eq : (v₀ : ZMod R') = (B_f : ZMod R') * (f₂' : ZMod R') *
              ((ZMod.unitOfCoprime c₀ hcop_R'c₀.symm)⁻¹ : (ZMod R')ˣ) * (σ : ZMod R') *
              ((-u_r2')⁻¹ : (ZMod R')ˣ) := by
            unfold v₀
            simp only [Units.val_mul, ZMod.coe_unitOfCoprime, hu_σ_val]
          have hσ' : (σ : ZMod R') * (σ : ZMod R') = 1 := by rw [← Int.cast_mul, hσ_sq, Int.cast_one]
          have hc' : (c₀ : ZMod R') * (((ZMod.unitOfCoprime c₀ hcop_R'c₀.symm)⁻¹ : (ZMod R')ˣ) : ZMod R') = 1 := by
            rw [hu_c₀', ← Units.val_mul, mul_inv_cancel, Units.val_one]
          have hr' : (-(r₂' : ZMod R')) * (((-u_r2')⁻¹ : (ZMod R')ˣ) : ZMod R') = 1 := by
            have hneg : (-(r₂' : ZMod R')) = ((-u_r2' : (ZMod R')ˣ) : ZMod R') := by
              rw [Units.val_neg, hu_r2'_val]
            rw [hneg, ← Units.val_mul, mul_inv_cancel, Units.val_one]
          rw [hv_eq]
          calc -(r₂' : ZMod R') * (σ : ZMod R') * (c₀ : ZMod R') *
                ((B_f : ZMod R') * (f₂' : ZMod R') *
                  (((ZMod.unitOfCoprime c₀ hcop_R'c₀.symm)⁻¹ : (ZMod R')ˣ) : ZMod R') * (σ : ZMod R') *
                  (((-u_r2')⁻¹ : (ZMod R')ˣ) : ZMod R'))
              = ((B_f : ZMod R') * (f₂' : ZMod R')) *
                  (-(r₂' : ZMod R') * (((-u_r2')⁻¹ : (ZMod R')ˣ) : ZMod R')) *
                  ((σ : ZMod R') * (σ : ZMod R')) *
                  ((c₀ : ZMod R') * (((ZMod.unitOfCoprime c₀ hcop_R'c₀.symm)⁻¹ : (ZMod R')ˣ) : ZMod R')) := by ring
            _ = ((B_f * f₂' : ℕ) : ZMod R') := by rw [hr', hσ', hc']; push_cast; ring
        have hunit_mul : IsUnit (-(r₂' : ZMod R') * (σ : ZMod R') * (c₀ : ZMod R')) := by
          have h1 : -(r₂' : ZMod R') * (σ : ZMod R') * (c₀ : ZMod R') =
              (((-u_r2' * u_σ * ZMod.unitOfCoprime c₀ hcop_R'c₀.symm : (ZMod R')ˣ) : ZMod R')) := by
            simp [Units.val_mul, Units.val_neg, hu_r2'_val, hu_σ_val, ZMod.coe_unitOfCoprime]
          rw [h1]; exact Units.isUnit _
        constructor
        · intro heq
          rw [← hv₀_mul] at heq
          exact (hunit_mul.mul_left_cancel heq).symm
        · intro heq; rw [heq, hv₀_mul]
      -- Rewrite the `u`-sum over `(ZMod R)ˣ` as a `unitFiberSum` over `(ZMod (h * R'))ˣ`!
      have hsum_filter :
          (∑ u : (ZMod R)ˣ,
              if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -(((h : ℤ) * r₂' : ℤ) : ZMod R)
              then ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) else 0) =
            ∑ u ∈ (Finset.univ : Finset (ZMod R)ˣ).filter
                (fun u => Units.map (ZMod.castHom (Nat.div_dvd_of_dvd hh_dvd) (ZMod R')).toMonoidHom u = v₀),
              ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hc : Units.map (ZMod.castHom (Nat.div_dvd_of_dvd hh_dvd) (ZMod R')).toMonoidHom u = v₀
        · rw [ite_eq_left ((hv₀_iff u).mpr hc), ite_eq_left hc]
        · rw [ite_eq_right (mt (hv₀_iff u).mp hc), ite_eq_right hc]
      rw [hsum_filter]
      -- Transport from `R` to `h * R'` using `subst hhR'_eq` via a helper equality!
      have hfiber :
          (∑ u ∈ (Finset.univ : Finset (ZMod R)ˣ).filter
              (fun u => Units.map (ZMod.castHom (Nat.div_dvd_of_dvd hh_dvd) (ZMod R')).toMonoidHom u = v₀),
            ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R))) =
          ∑ v ∈ (Finset.univ : Finset (ZMod (h * R'))ˣ).filter
              (fun v => Units.map (ZMod.castHom (dvd_mul_left R' h) (ZMod R')).toMonoidHom v = v₀),
            ZMod.stdAddChar ((l : ZMod (h * R')) * (v : ZMod (h * R'))) := by
        have haux : ∀ (R_eq : ℕ) [NeZero R_eq] (he : h * R' = R_eq) (hdvd : R' ∣ R_eq),
            (∑ u ∈ (Finset.univ : Finset (ZMod R_eq)ˣ).filter
                (fun u => Units.map (ZMod.castHom hdvd (ZMod R')).toMonoidHom u = v₀),
              ZMod.stdAddChar ((l : ZMod R_eq) * (u : ZMod R_eq))) =
            ∑ v ∈ (Finset.univ : Finset (ZMod (h * R'))ˣ).filter
                (fun v => Units.map (ZMod.castHom (dvd_mul_left R' h) (ZMod R')).toMonoidHom v = v₀),
              ZMod.stdAddChar ((l : ZMod (h * R')) * (v : ZMod (h * R'))) := by
          intro R_eq _ he hdvd; subst he; rfl
        exact haux R hhR'_eq (Nat.div_dvd_of_dvd hh_dvd)
      rw [hfiber, unitFiberSum v₀ l]
    · rw [dite_eq_right hd]
      refine Finset.sum_eq_zero fun u _ => ite_eq_right fun heq => hd ?_
      have heq' := (hcond_eq u).mp heq
      have hd2 : h₂ ∣ f₂ := hnec_h2 u heq'
      have hmod' := (hlift u hd2).mp heq'
      -- RHS of `hmod'` is a unit in `ZMod R'`, so `B_f * (f₂ / h₂)` is a unit ⇒ coprime to `R'`!
      have hunit_rhs : IsUnit (-(r₂' : ZMod R') * (σ : ZMod R') * (c₀ : ZMod R') *
          (ZMod.castHom (Nat.div_dvd_of_dvd hh_dvd) (ZMod R') (u : ZMod R))) := by
        have h1 : IsUnit (-(r₂' : ZMod R') * (σ : ZMod R') * (c₀ : ZMod R')) := by
          have h2 : -(r₂' : ZMod R') * (σ : ZMod R') * (c₀ : ZMod R') =
              (((-u_r2' * u_σ * ZMod.unitOfCoprime c₀ hcop_R'c₀.symm : (ZMod R')ˣ) : ZMod R')) := by
            simp [Units.val_mul, Units.val_neg, hu_r2'_val, hu_σ_val, ZMod.coe_unitOfCoprime]
          rw [h2]; exact Units.isUnit _
        have h2 : IsUnit (ZMod.castHom (Nat.div_dvd_of_dvd hh_dvd) (ZMod R') (u : ZMod R)) :=
          (Units.isUnit u).map (ZMod.castHom (Nat.div_dvd_of_dvd hh_dvd) (ZMod R'))
        exact h1.mul h2
      rw [← hmod'] at hunit_rhs
      have hcop_prod : (B_f * (f₂ / h₂)).Coprime R' := (ZMod.isUnit_iff_coprime _ _).mp hunit_rhs
      exact ⟨hd2, (Nat.coprime_mul_iff_left.mp hcop_prod).1.symm, (Nat.coprime_mul_iff_left.mp hcop_prod).2.symm⟩
  -- Now substitute `hstep_f2` into `Inner (h * r₂')` and apply Möbius + `f₂`-Poisson!
  -- already expanded
  have hstep2 :
      (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, Φ₂ (f₂ : ℝ) *
          ∑ u : (ZMod R)ˣ,
            if (((A₀ * f₂ : ℕ) : ℤ) * σ : ZMod R) * (c₀ : ZMod R)⁻¹ * ((u⁻¹ : (ZMod R)ˣ) : ZMod R) = -(((h : ℤ) * r₂' : ℤ) : ZMod R)
            then ZMod.stdAddChar ((l : ZMod R) * (u : ZMod R)) else 0) =
        if hcopB : R'.Coprime B_f then
          ∑ w ∈ h.divisors,
            let h_l := h / w
            if hw : w.Coprime R' ∧ ((h_l : ℕ) : ℤ) ∣ l then
              let l' : ℤ := l / (h_l : ℤ)
              let M_f : ZMod R' :=
                (l' : ZMod R') * (((ZMod.unitOfCoprime w hw.1)⁻¹ : (ZMod R')ˣ) : ZMod R') *
                  (B_f : ZMod R') * (((ZMod.unitOfCoprime c₀ hcop_R'c₀.symm)⁻¹ : (ZMod R')ˣ) : ZMod R') *
                  (σ : ZMod R') * (((-u_r2')⁻¹ : (ZMod R')ˣ) : ZMod R')
              ((ArithmeticFunction.moebius w : ℤ) : ℂ) * (h_l : ℂ) *
                ∑ f₂' ∈ (Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊).filter (fun f₂' => R'.Coprime f₂'),
                  Φ₂ ((h₂ : ℝ) * (f₂' : ℝ)) * ZMod.stdAddChar (M_f * (f₂' : ZMod R'))
            else 0
        else 0 := by
    simp_rw [hstep_f2]
    by_cases hcopB : R'.Coprime B_f
    · rw [dite_eq_left hcopB]
      -- Reindex `f₂ = h₂ * f₂'` with `1 ≤ f₂' ≤ ⌊2 * F₂ / h₂⌋₊` and `R'.Coprime f₂'`.
      have hreind :
          (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, Φ₂ (f₂ : ℝ) *
            if hd : h₂ ∣ f₂ ∧ R'.Coprime B_f ∧ R'.Coprime (f₂ / h₂) then
              let f₂' := f₂ / h₂
              let v₀ : (ZMod R')ˣ :=
                (ZMod.unitOfCoprime B_f hd.2.1.symm) * (ZMod.unitOfCoprime f₂' hd.2.2.symm) *
                  (ZMod.unitOfCoprime c₀ hcop_R'c₀.symm)⁻¹ * u_σ * (-u_r2')⁻¹
              ∑ w ∈ h.divisors,
                let h_l := h / w
                if hw : w.Coprime R' ∧ ((h_l : ℕ) : ℤ) ∣ l then
                  ((ArithmeticFunction.moebius w : ℤ) : ℂ) * (h_l : ℂ) *
                    ZMod.stdAddChar (((l / (h_l : ℤ) : ℤ) : ZMod R') *
                      (((ZMod.unitOfCoprime w hw.1)⁻¹ : (ZMod R')ˣ) : ZMod R') * (v₀ : ZMod R'))
                else 0
            else 0) =
          ∑ f₂' ∈ (Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊).filter (fun f₂' => R'.Coprime f₂'),
            Φ₂ ((h₂ : ℝ) * (f₂' : ℝ)) *
              ∑ w ∈ h.divisors,
                let h_l := h / w
                if hw : w.Coprime R' ∧ ((h_l : ℕ) : ℤ) ∣ l then
                  let l' : ℤ := l / (h_l : ℤ)
                  let M_f : ZMod R' :=
                    (l' : ZMod R') * (((ZMod.unitOfCoprime w hw.1)⁻¹ : (ZMod R')ˣ) : ZMod R') *
                      (B_f : ZMod R') * (((ZMod.unitOfCoprime c₀ hcop_R'c₀.symm)⁻¹ : (ZMod R')ˣ) : ZMod R') *
                      (σ : ZMod R') * (((-u_r2')⁻¹ : (ZMod R')ˣ) : ZMod R')
                  ((ArithmeticFunction.moebius w : ℤ) : ℂ) * (h_l : ℂ) *
                    ZMod.stdAddChar (M_f * (f₂' : ZMod R'))
                else 0 := by
        have hfilt :
            (∑ f₂ ∈ Finset.Icc 1 ⌊2 * F₂⌋₊, Φ₂ (f₂ : ℝ) *
              if hd : h₂ ∣ f₂ ∧ R'.Coprime B_f ∧ R'.Coprime (f₂ / h₂) then
                let f₂' := f₂ / h₂
                let v₀ : (ZMod R')ˣ :=
                  (ZMod.unitOfCoprime B_f hd.2.1.symm) * (ZMod.unitOfCoprime f₂' hd.2.2.symm) *
                    (ZMod.unitOfCoprime c₀ hcop_R'c₀.symm)⁻¹ * u_σ * (-u_r2')⁻¹
                ∑ w ∈ h.divisors,
                  let h_l := h / w
                  if hw : w.Coprime R' ∧ ((h_l : ℕ) : ℤ) ∣ l then
                    ((ArithmeticFunction.moebius w : ℤ) : ℂ) * (h_l : ℂ) *
                      ZMod.stdAddChar (((l / (h_l : ℤ) : ℤ) : ZMod R') *
                        (((ZMod.unitOfCoprime w hw.1)⁻¹ : (ZMod R')ˣ) : ZMod R') * (v₀ : ZMod R'))
                  else 0
              else 0) =
            ∑ f₂ ∈ (Finset.Icc 1 ⌊2 * F₂⌋₊).filter (fun f₂ => h₂ ∣ f₂ ∧ R'.Coprime (f₂ / h₂)),
              Φ₂ (f₂ : ℝ) *
                ∑ w ∈ h.divisors,
                  let h_l := h / w
                  if hw : w.Coprime R' ∧ ((h_l : ℕ) : ℤ) ∣ l then
                    let l' : ℤ := l / (h_l : ℤ)
                    let M_f : ZMod R' :=
                      (l' : ZMod R') * (((ZMod.unitOfCoprime w hw.1)⁻¹ : (ZMod R')ˣ) : ZMod R') *
                        (B_f : ZMod R') * (((ZMod.unitOfCoprime c₀ hcop_R'c₀.symm)⁻¹ : (ZMod R')ˣ) : ZMod R') *
                        (σ : ZMod R') * (((-u_r2')⁻¹ : (ZMod R')ˣ) : ZMod R')
                    ((ArithmeticFunction.moebius w : ℤ) : ℂ) * (h_l : ℂ) *
                      ZMod.stdAddChar (M_f * ((f₂ / h₂ : ℕ) : ZMod R'))
                  else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun f₂ _ => ?_
          by_cases hc : h₂ ∣ f₂ ∧ R'.Coprime (f₂ / h₂)
          · rw [ite_eq_left hc, dite_eq_left ⟨hc.1, hcopB, hc.2⟩]
            refine congrArg (Φ₂ (f₂ : ℝ) * ·) (Finset.sum_congr rfl fun w _ => ?_)
            by_cases hw : w.Coprime R' ∧ ((h / w : ℕ) : ℤ) ∣ l
            · rw [dite_eq_left hw, dite_eq_left hw]
              refine congrArg (_ * ·) (congrArg ZMod.stdAddChar ?_)
              simp only [Units.val_mul, ZMod.coe_unitOfCoprime, hu_σ_val]
              ring
            · rw [dite_eq_right hw, dite_eq_right hw]
          · rw [ite_eq_right hc, dite_eq_right (fun hd => hc ⟨hd.1, hd.2.2⟩), mul_zero]
        rw [hfilt]
        refine Finset.sum_nbij' (fun f₂ => f₂ / h₂) (fun f₂' => h₂ * f₂') ?_ ?_ ?_ ?_ ?_
        · intro f₂ hf₂
          simp only [Finset.mem_filter, Finset.mem_Icc] at hf₂ ⊢
          have hdiv_ge1 : 1 ≤ f₂ / h₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hf₂.2.1) hh₂_pos
          have hdiv_le : f₂ / h₂ ≤ ⌊2 * F₂ / (h₂ : ℝ)⌋₊ := by
            refine Nat.le_floor ?_
            rw [le_div_iff₀ hh₂_R]
            have h1 : ((f₂ / h₂ : ℕ) : ℝ) * (h₂ : ℝ) = (f₂ : ℝ) := by
              exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_cancel' hf₂.2.1)
            rw [h1]
            exact (Nat.le_floor_iff (by positivity)).mp hf₂.1.2
          exact ⟨⟨hdiv_ge1, hdiv_le⟩, hf₂.2.2⟩
        · intro f₂' hf₂'
          simp only [Finset.mem_filter, Finset.mem_Icc] at hf₂' ⊢
          have hmul_ge1 : 1 ≤ h₂ * f₂' := Nat.mul_pos hh₂_pos (by omega)
          have hmul_le : h₂ * f₂' ≤ ⌊2 * F₂⌋₊ := by
            refine Nat.le_floor ?_
            have h1 : (f₂' : ℝ) ≤ 2 * F₂ / (h₂ : ℝ) := (Nat.le_floor_iff (by positivity)).mp hf₂'.1.2
            have h2 := (le_div_iff₀ hh₂_R).mp h1
            push_cast; linarith
          refine ⟨⟨hmul_ge1, hmul_le⟩, dvd_mul_right h₂ f₂', ?_⟩
          rw [Nat.mul_div_right _ hh₂_pos]; exact hf₂'.2
        · intro f₂ hf₂
          simp only [Finset.mem_filter] at hf₂
          exact Nat.mul_div_cancel' hf₂.2.1
        · intro f₂' _
          exact Nat.mul_div_right f₂' hh₂_pos
        · intro f₂ hf₂
          simp only [Finset.mem_filter] at hf₂
          have hcast : (f₂ : ℝ) = (h₂ : ℝ) * ((f₂ / h₂ : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hf₂.2.1).symm
          rw [hcast]
      rw [hreind]
      -- Swap `∑ f₂'` and `∑ w ∈ h.divisors`, pulling `μ(w) * h_l` out!
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w.Coprime R' ∧ ((h / w : ℕ) : ℤ) ∣ l
      · rw [dite_eq_left hw]
        refine Finset.sum_congr rfl fun f₂' _ => ?_
        rw [dite_eq_left hw]; ring
      · rw [dite_eq_right hw]
        exact Finset.sum_eq_zero fun f₂' _ => by rw [dite_eq_right hw, mul_zero]
    · rw [dite_eq_right hcopB]
      exact Finset.sum_eq_zero fun f₂ _ => by
        rw [dite_eq_right (fun h => hcopB h.2.1), mul_zero]
  rw [hstep2]
  by_cases hcopB : R'.Coprime B_f
  · rw [dite_eq_left hcopB, dite_eq_left hcopB]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w.Coprime R' ∧ ((h / w : ℕ) : ℤ) ∣ l
    · rw [dite_eq_left hw, dite_eq_left hw]
      dsimp only
      refine congrArg (((ArithmeticFunction.moebius w : ℤ) : ℂ) * ((h / w : ℕ) : ℂ) * ·) ?_
      let h_l := h / w
      let l' : ℤ := l / (h_l : ℤ)
      let M_f : ZMod R' :=
        (l' : ZMod R') * (((ZMod.unitOfCoprime w hw.1)⁻¹ : (ZMod R')ˣ) : ZMod R') *
          (B_f : ZMod R') * (((ZMod.unitOfCoprime c₀ hcop_R'c₀.symm)⁻¹ : (ZMod R')ˣ) : ZMod R') *
          (σ : ZMod R') * (((-u_r2')⁻¹ : (ZMod R')ˣ) : ZMod R')
      -- Step A: Möbius inversion on `R'.Coprime f₂'`.
      have hmob :
          (∑ f₂' ∈ (Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊).filter (fun f₂' => R'.Coprime f₂'),
              Φ₂ ((h₂ : ℝ) * (f₂' : ℝ)) * ZMod.stdAddChar (M_f * (f₂' : ZMod R'))) =
            ∑ ν ∈ R'.divisors.filter (fun ν => ν ≤ ⌊2 * F₂ / (h₂ : ℝ)⌋₊),
              ((ArithmeticFunction.moebius ν : ℤ) : ℂ) *
                ∑ f₂'' ∈ Finset.Icc 1 ⌊2 * F₂ / ((h₂ : ℝ) * (ν : ℝ))⌋₊,
                  Φ₂ (((h₂ * ν : ℕ) : ℝ) * (f₂'' : ℝ)) *
                    ZMod.stdAddChar ((M_f * (ν : ZMod R')) * (f₂'' : ZMod R')) := by
        have h1 :
            (∑ f₂' ∈ (Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊).filter (fun f₂' => R'.Coprime f₂'),
                Φ₂ ((h₂ : ℝ) * (f₂' : ℝ)) * ZMod.stdAddChar (M_f * (f₂' : ZMod R'))) =
              ∑ f₂' ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊,
                (∑ ν ∈ R'.divisors, if ν ∣ f₂' then ((ArithmeticFunction.moebius ν : ℤ) : ℂ) else 0) *
                  (Φ₂ ((h₂ : ℝ) * (f₂' : ℝ)) * ZMod.stdAddChar (M_f * (f₂' : ZMod R'))) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun f₂' _ => ?_
          have hmc := sum_moebius_divisors_coprime_C f₂' R' hR'_pos
          rw [hmc]
          by_cases hc : R'.Coprime f₂'
          · rw [ite_eq_left hc, ite_eq_left hc.symm, one_mul]
          · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.symm), zero_mul]
        rw [h1]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        -- Drop `ν > ⌊2 * F₂ / h₂⌋₊` (no `f₂' ∈ Icc 1 ⌊2 F₂ / h₂⌋₊` is divisible by `ν`!).
        have hdrop :
            (∑ ν ∈ R'.divisors, ∑ f₂' ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊,
                (if ν ∣ f₂' then ((ArithmeticFunction.moebius ν : ℤ) : ℂ) else 0) *
                  (Φ₂ ((h₂ : ℝ) * (f₂' : ℝ)) * ZMod.stdAddChar (M_f * (f₂' : ZMod R')))) =
              ∑ ν ∈ R'.divisors.filter (fun ν => ν ≤ ⌊2 * F₂ / (h₂ : ℝ)⌋₊),
                ∑ f₂' ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊,
                  (if ν ∣ f₂' then ((ArithmeticFunction.moebius ν : ℤ) : ℂ) else 0) *
                    (Φ₂ ((h₂ : ℝ) * (f₂' : ℝ)) * ZMod.stdAddChar (M_f * (f₂' : ZMod R'))) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ν _ => ?_
          by_cases hle : ν ≤ ⌊2 * F₂ / (h₂ : ℝ)⌋₊
          · rw [ite_eq_left hle]
          · rw [ite_eq_right hle]
            refine Finset.sum_eq_zero fun f₂' hf₂' => ?_
            have hmem := Finset.mem_Icc.mp hf₂'
            have hndvd : ¬ (ν ∣ f₂') := fun hd => hle ((Nat.le_of_dvd (by omega) hd).trans hmem.2)
            rw [ite_eq_right hndvd, zero_mul]
        rw [hdrop]
        refine Finset.sum_congr rfl fun ν hν => ?_
        have hν_pos : 0 < ν := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hν).1).1 hR'_pos
        have hν_R : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν_pos
        have hpull :
            (∑ f₂' ∈ Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊,
                (if ν ∣ f₂' then ((ArithmeticFunction.moebius ν : ℤ) : ℂ) else 0) *
                  (Φ₂ ((h₂ : ℝ) * (f₂' : ℝ)) * ZMod.stdAddChar (M_f * (f₂' : ZMod R')))) =
              ((ArithmeticFunction.moebius ν : ℤ) : ℂ) *
                ∑ f₂' ∈ (Finset.Icc 1 ⌊2 * F₂ / (h₂ : ℝ)⌋₊).filter (fun f₂' => ν ∣ f₂'),
                  Φ₂ ((h₂ : ℝ) * (f₂' : ℝ)) * ZMod.stdAddChar (M_f * (f₂' : ZMod R')) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun f₂' _ => by split_ifs <;> ring
        rw [hpull]
        refine congrArg (_ * ·) ?_
        refine Finset.sum_nbij' (fun f₂' => f₂' / ν) (fun f₂'' => ν * f₂'') ?_ ?_ ?_ ?_ ?_
        · intro f₂' hf₂'
          simp only [Finset.mem_filter, Finset.mem_Icc] at hf₂' ⊢
          refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hf₂'.2) hν_pos, Nat.le_floor ?_⟩
          rw [le_div_iff₀ (by positivity)]
          have h1 : (f₂' : ℝ) ≤ 2 * F₂ / (h₂ : ℝ) := (Nat.le_floor_iff (by positivity)).mp hf₂'.1.2
          have h2 := (le_div_iff₀ hh₂_R).mp h1
          have h3 : ((f₂' / ν : ℕ) : ℝ) * (ν : ℝ) = (f₂' : ℝ) := by
            exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_cancel' hf₂'.2)
          nlinarith
        · intro f₂'' hf₂''
          simp only [Finset.mem_filter, Finset.mem_Icc] at hf₂'' ⊢
          refine ⟨⟨Nat.mul_pos hν_pos (by omega), Nat.le_floor ?_⟩, dvd_mul_right ν f₂''⟩
          rw [le_div_iff₀ hh₂_R]
          have h1 : (f₂'' : ℝ) ≤ 2 * F₂ / ((h₂ : ℝ) * (ν : ℝ)) :=
            (Nat.le_floor_iff (by positivity)).mp hf₂''.2
          have h2 := (le_div_iff₀ (by positivity)).mp h1
          push_cast; linarith
        · intro f₂' hf₂'
          exact Nat.mul_div_cancel' (Finset.mem_filter.mp hf₂').2
        · intro f₂'' _
          exact Nat.mul_div_right f₂'' hν_pos
        · intro f₂' hf₂'
          have hdvd : ν ∣ f₂' := (Finset.mem_filter.mp hf₂').2
          have hcastR : (h₂ : ℝ) * (f₂' : ℝ) = ((h₂ * ν : ℕ) : ℝ) * ((f₂' / ν : ℕ) : ℝ) := by
            have hnat : h₂ * f₂' = (h₂ * ν) * (f₂' / ν) := by rw [mul_assoc, Nat.mul_div_cancel' hdvd]
            exact_mod_cast hnat
          have hcastZ : M_f * (f₂' : ZMod R') = (M_f * (ν : ZMod R')) * ((f₂' / ν : ℕ) : ZMod R') := by
            have hnat : f₂' = ν * (f₂' / ν) := (Nat.mul_div_cancel' hdvd).symm
            conv_lhs => rw [hnat]
            push_cast; ring
          rw [hcastR, hcastZ]
      rw [hmob]
      refine Finset.sum_congr rfl fun ν hν => ?_
      refine congrArg (_ * ·) ?_
      have hν_pos : 0 < ν := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_filter.mp hν).1).1 hR'_pos
      have hν_R : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν_pos
      -- Step B: Apply `poisson_twisted_c2` to `y ↦ Φ₂ (((h₂ * ν : ℕ) : ℝ) * y)`.
      have hΦs := fourier_scaled_bump_c4 hF₂ hKΦ (by positivity : (0 : ℝ) < ((h₂ * ν : ℕ) : ℝ))
        hΦ_sm hΦ_supp hΦ_bd
      let a_f : ℤ := ((M_f * (ν : ZMod R')).val : ℤ)
      have haf_cast : (a_f : ZMod R') = M_f * (ν : ZMod R') := by
        unfold a_f; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hB_eq : 2 * (F₂ / ((h₂ * ν : ℕ) : ℝ)) = 2 * F₂ / ((h₂ : ℝ) * (ν : ℝ)) := by
        push_cast; ring
      have hsum_af :
          (∑ f₂'' ∈ Finset.Icc 1 ⌊2 * F₂ / ((h₂ : ℝ) * (ν : ℝ))⌋₊,
              Φ₂ (((h₂ * ν : ℕ) : ℝ) * (f₂'' : ℝ)) *
                ZMod.stdAddChar ((M_f * (ν : ZMod R')) * (f₂'' : ZMod R'))) =
            ∑ f₂'' ∈ Finset.Icc 1 ⌊2 * (F₂ / ((h₂ * ν : ℕ) : ℝ))⌋₊,
              Φ₂ (((h₂ * ν : ℕ) : ℝ) * (f₂'' : ℝ)) *
                ZMod.stdAddChar (((a_f * (f₂'' : ℤ) : ℤ) : ZMod R')) := by
        rw [hB_eq]
        refine Finset.sum_congr rfl fun f₂'' _ => congrArg (_ * ·) (congrArg ZMod.stdAddChar ?_)
        push_cast; rw [haf_cast]
      have hprod_pos : (0 : ℝ) < ((h₂ * ν : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hh₂_pos hν_pos
      rw [hsum_af, poisson_twisted_c2 (A := F₂ / ((h₂ * ν : ℕ) : ℝ) / 2) (B := 2 * (F₂ / ((h₂ * ν : ℕ) : ℝ)))
        (by positivity) (by linarith [div_pos hF₂ hprod_pos])
        (hΦs.1.of_le (by norm_num)) hΦs.2.1 a_f,
        tsum_int_zmod_eq_shift (R := R') (fun k => 𝓕 (fun y => Φ₂ (((h₂ * ν : ℕ) : ℝ) * y)) ((k : ℝ) / (R' : ℝ))) a_f]
      refine tsum_congr fun k_f => ?_
      -- Check `(k_f : ZMod R') = -(a_f : ZMod R') ↔ (R' : ℤ) ∣ (k_f * w * r₂' * c₀ - l' * B_f * σ * ν)`.
      have hcong_iff :
          ((k_f : ZMod R') = -(a_f : ZMod R')) ↔
          (R' : ℤ) ∣ (k_f * (w : ℤ) * r₂' * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ)) := by
        rw [haf_cast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
        let U_mult : (ZMod R')ˣ :=
          (ZMod.unitOfCoprime w hw.1) * u_r2' * (ZMod.unitOfCoprime c₀ hcop_R'c₀.symm)
        have hU_val : (U_mult : ZMod R') = (w : ZMod R') * (r₂' : ZMod R') * (c₀ : ZMod R') := by
          unfold U_mult
          simp only [Units.val_mul, ZMod.coe_unitOfCoprime, hu_r2'_val]
        have hprod_af : -(M_f * (ν : ZMod R')) * (U_mult : ZMod R') =
            (l' : ZMod R') * (B_f : ZMod R') * (σ : ZMod R') * (ν : ZMod R') := by
          have hw1 : (((ZMod.unitOfCoprime w hw.1)⁻¹ : (ZMod R')ˣ) : ZMod R') * (w : ZMod R') = 1 := by
            have h1 : (w : ZMod R') = (ZMod.unitOfCoprime w hw.1 : ZMod R') := (ZMod.coe_unitOfCoprime w hw.1).symm
            rw [h1, ← Units.val_mul, inv_mul_cancel, Units.val_one]
          have hc1 : (((ZMod.unitOfCoprime c₀ hcop_R'c₀.symm)⁻¹ : (ZMod R')ˣ) : ZMod R') * (c₀ : ZMod R') = 1 := by
            rw [hu_c₀', ← Units.val_mul, inv_mul_cancel, Units.val_one]
          have hr1 : -(((((-u_r2')⁻¹ : (ZMod R')ˣ) : ZMod R')) * (r₂' : ZMod R')) = 1 := by
            have h1 : -((r₂' : ZMod R')) = ((-u_r2' : (ZMod R')ˣ) : ZMod R') := by
              rw [Units.val_neg, hu_r2'_val]
            calc -(((((-u_r2')⁻¹ : (ZMod R')ˣ) : ZMod R')) * (r₂' : ZMod R'))
                = ((((-u_r2')⁻¹ : (ZMod R')ˣ) : ZMod R')) * (-((r₂' : ZMod R'))) := by ring
              _ = ((((-u_r2')⁻¹ : (ZMod R')ˣ) : ZMod R')) * ((-u_r2' : (ZMod R')ˣ) : ZMod R') := by rw [h1]
              _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          rw [hU_val]; unfold M_f
          calc -((l' : ZMod R') * (((ZMod.unitOfCoprime w hw.1)⁻¹ : (ZMod R')ˣ) : ZMod R') *
                  (B_f : ZMod R') * (((ZMod.unitOfCoprime c₀ hcop_R'c₀.symm)⁻¹ : (ZMod R')ˣ) : ZMod R') *
                  (σ : ZMod R') * (((-u_r2')⁻¹ : (ZMod R')ˣ) : ZMod R') * (ν : ZMod R')) *
                ((w : ZMod R') * (r₂' : ZMod R') * (c₀ : ZMod R'))
              = ((l' : ZMod R') * (B_f : ZMod R') * (σ : ZMod R') * (ν : ZMod R')) *
                  ((((ZMod.unitOfCoprime w hw.1)⁻¹ : (ZMod R')ˣ) : ZMod R') * (w : ZMod R')) *
                  ((((ZMod.unitOfCoprime c₀ hcop_R'c₀.symm)⁻¹ : (ZMod R')ˣ) : ZMod R') * (c₀ : ZMod R')) *
                  (-(((((-u_r2')⁻¹ : (ZMod R')ˣ) : ZMod R')) * (r₂' : ZMod R'))) := by ring
            _ = (l' : ZMod R') * (B_f : ZMod R') * (σ : ZMod R') * (ν : ZMod R') := by
                  rw [hw1, hc1, hr1, mul_one, mul_one, mul_one]
        have hsub_eq : (((k_f * (w : ℤ) * r₂' * (c₀ : ℤ) - l' * (B_f : ℤ) * σ * (ν : ℤ) : ℤ) : ZMod R')) =
            ((k_f : ZMod R') - (-(M_f * (ν : ZMod R')))) * (U_mult : ZMod R') := by
          push_cast
          rw [sub_mul, hprod_af, hU_val]
          ring
        rw [hsub_eq]
        constructor
        · intro h; rw [h, sub_self, zero_mul]
        · intro h
          have h1 := congrArg (fun z : ZMod R' => z * ((U_mult⁻¹ : (ZMod R')ˣ) : ZMod R')) h
          simp only [zero_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h1
          exact sub_eq_zero.mp h1
      by_cases hc : (k_f : ZMod R') = -(a_f : ZMod R')
      · rw [ite_eq_left hc, ite_eq_left (hcong_iff.mp hc)]
      · rw [ite_eq_right hc, ite_eq_right (mt hcong_iff.mpr hc)]
    · rw [dite_eq_right hw, dite_eq_right hw]
  · rw [dite_eq_right hcopB, dite_eq_right hcopB]

end Bfi47Spec.Watt
end

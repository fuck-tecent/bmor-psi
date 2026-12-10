import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Defs
import Conjectures.Goldbach.KcTargetThm16Interval.Perron
import Conjectures.Goldbach.KcTargetThm16Interval.Inputs.HypP
import Conjectures.Goldbach.KcTargetThm16Interval.Inputs.CondM
import Conjectures.Goldbach.KcTargetThm16Interval.Minor.Red.Marks

/-!
# Helpers for Sharp Bilinear Estimates (Proposition 10.3(i)–(ii))

Contains:
1. Smooth bump `bump0`, cutoff `cutoff0`, and dyadic partition of unity.
2. Scale bound `(10.1)`, signed-cofactor dyadic decomposition for `Gext`, and Cauchy-Schwarz
   with `varsigma N c` `(10.2)`.
3. Elementary second and fourth divisor moments (`sum_divisors_sq_le`, `sum_divisors_pow_four_le`).
4. Sharp `O(log L)` `L¹` bound for the `Re s = 0` Perron kernel and the Perron truncation error.
5. Direct bridges discharging `HypP` (from `GRHHyp`) and `CondM` (from `GoldbachQuasiRh.q7f (1/2)`).
-/

noncomputable section

namespace KcThm16.BilinearSharpAux

open Finset Complex MeasureTheory Filter KcThm16
open scoped BigOperators Classical

/-! ### Section 1: Bump, cutoff, and dyadic partition of unity -/

lemma rho_eq_zero {y : ℝ} (hy : y ≤ 1) : rho y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma rho_eq_one {y : ℝ} (hy : 2 ≤ y) : rho y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma rho_mono : Monotone rho := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

theorem isBump_bump0 : IsBump bump0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ (⊤ : ℕ∞) rho :=
      Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => rho (y / 2)) :=
      h1.comp (contDiff_id.div_const 2)
    exact h1.sub h2
  · intro u hu
    rcases hu with hu | hu
    · simp only [bump0, rho_eq_zero hu, rho_eq_zero (show u / 2 ≤ 1 by linarith), sub_self]
    · simp only [bump0, rho_eq_one (show 2 ≤ u by linarith),
        rho_eq_one (show 2 ≤ u / 2 by linarith), sub_self]
  · intro u
    have hle1 : rho u ≤ 1 := Real.smoothTransition.le_one _
    have hge0 : 0 ≤ rho (u / 2) := Real.smoothTransition.nonneg _
    refine ⟨?_, by simp only [bump0]; linarith⟩
    by_cases hu : u ≤ 1
    · simp only [bump0, rho_eq_zero hu, rho_eq_zero (show u / 2 ≤ 1 by linarith), sub_self,
        le_refl]
    · have : rho (u / 2) ≤ rho u := rho_mono (by linarith)
      simp only [bump0]; linarith

theorem isCutoff_cutoff0 : IsCutoff cutoff0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub (contDiff_id.pow 2))).div_const 9)
  · intro u hu
    have h2 : u ^ 2 ≤ 16 := by
      have := sq_abs u
      nlinarith [abs_nonneg u]
    exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  · intro u hu
    have h2 : 25 ≤ u ^ 2 := by
      have := sq_abs u
      nlinarith [abs_nonneg u]
    exact Real.smoothTransition.zero_of_nonpos (by
      apply div_nonpos_of_nonpos_of_nonneg <;> linarith)
  · intro u
    simp only [cutoff0, neg_sq]
  · intro u
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Dyadic partition of unity for `bump0` on scales `Y = 2^j`, `j < J`. -/
theorem sum_bump0_eq_one {J a : ℕ} (ha : 2 ≤ a) (haJ : a ≤ 2 ^ J) :
    ∑ j ∈ Finset.range J, bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) = 1 := by
  have hstep : ∀ j : ℕ, bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) =
      rho ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) - rho ((a : ℝ) / ((2 ^ (j + 1) : ℕ) : ℝ)) := by
    intro j
    simp only [bump0]
    congr 2
    push_cast
    rw [pow_succ, div_div]
  rw [Finset.sum_congr rfl (fun j _ => hstep j), Finset.sum_range_sub']
  have h0 : rho ((a : ℝ) / ((2 ^ 0 : ℕ) : ℝ)) = 1 := by
    apply rho_eq_one
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    simpa using this
  have hJ : rho ((a : ℝ) / ((2 ^ J : ℕ) : ℝ)) = 0 := by
    apply rho_eq_zero
    have hpos : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) := by positivity
    rw [div_le_one hpos]
    exact_mod_cast haJ
  rw [h0, hJ, sub_zero]

/-! ### Section 2: Scale bound (10.1), `Gext` decomposition, and Cauchy with `varsigma` -/

lemma family_mono {N k : ℕ} {lam : ℕ → ℝ} {B₁ B₂ θ₂ : ℝ} (hB : B₁ ≤ B₂) (hN : 3 ≤ N)
    (hF : Family N k lam B₂ θ₂) : Family N k lam B₁ θ₂ := by
  have hL : (1 : ℝ) < Real.log (N : ℝ) := MinRed.one_lt_log_of_three_le hN
  have hLL : 0 ≤ Real.log (Real.log (N : ℝ)) := Real.log_nonneg hL.le
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hB hLL) hF.1, hF.2.1, hF.2.2⟩

/-- Product bounds for any `a` in `A`: `exp Λ ≤ a ≤ exp (2 Λ)` with `Λ = ∑ lam_i`. -/
lemma inA_bounds {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 3 ≤ N) {a : ℕ} (ha : InA N k lam a) :
    Real.exp (∑ i : Fin k, lam ((i : ℕ) + 1)) ≤ (a : ℝ) ∧
      (a : ℝ) ≤ Real.exp (2 * ∑ i : Fin k, lam ((i : ℕ) + 1)) := by
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j) :=
    fun i j hij => MinRed.markSet_disjoint hF hB hN hij
  obtain ⟨f, hf, rfl⟩ := (MinRed.inA_iff_prod hdisj a).mp ha
  have hcast : ((∏ i : Fin k, f i : ℕ) : ℝ) = ∏ i : Fin k, (f i : ℝ) := Nat.cast_prod _ _
  rw [hcast, Real.exp_sum, Finset.mul_sum, Real.exp_sum]
  constructor
  · exact Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ =>
      (MinRed.mem_markSet.mp (hf i)).2.2.2.1.le
  · exact Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ =>
      (MinRed.mem_markSet.mp (hf i)).2.2.2.2

/-- Scale bound (10.1): at most `Λ / log 2 + 3` dyadic scales `Y = 2^j` have `AY` nonempty. -/
theorem active_scales_card_le {N k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hN : 3 ≤ N) (J : ℕ) :
    ((((Finset.range J).filter (fun j => (AY N k lam (2 ^ j)).Nonempty)).card : ℕ) : ℝ) ≤
      (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 := by
  set Λ : ℝ := ∑ i : Fin k, lam ((i : ℕ) + 1) with hΛdef
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun i _ =>
    le_trans (MinRed.lam_one_pos hF hB hN).le
      (MinRed.lam_one_le hF hB hN ((i : ℕ) + 1) (by omega) i.isLt)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set m₀ : ℕ := ⌈Λ / Real.log 2 - 2⌉₊ with hm₀def
  set m₁ : ℕ := ⌊2 * Λ / Real.log 2⌋₊ with hm₁def
  have hsub : (Finset.range J).filter (fun j => (AY N k lam (2 ^ j)).Nonempty) ⊆
      Finset.Icc m₀ m₁ := by
    intro j hj
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hj).2
    have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have haIn := (Finset.mem_filter.mp ha).2
    obtain ⟨hlo, hhi⟩ := inA_bounds hF hB hN haIn
    have h2j_le : ((2 : ℝ) ^ j) ≤ Real.exp (2 * Λ) :=
      le_trans (by exact_mod_cast haI.1) hhi
    have hexp_le : Real.exp Λ ≤ (2 : ℝ) ^ (j + 2) := by
      have h1 : (a : ℝ) ≤ 4 * (2 : ℝ) ^ j := by exact_mod_cast haI.2
      have h2 : (4 : ℝ) * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 2) := by rw [pow_add]; ring
      linarith
    have hj_hi : (j : ℝ) ≤ 2 * Λ / Real.log 2 := by
      have hl := Real.log_le_log (by positivity) h2j_le
      rw [Real.log_pow, Real.log_exp] at hl
      exact (le_div_iff₀ hlog2).mpr hl
    have hj_lo : Λ / Real.log 2 - 2 ≤ (j : ℝ) := by
      have hl := Real.log_le_log (Real.exp_pos _) hexp_le
      rw [Real.log_exp, Real.log_pow] at hl
      push_cast at hl
      have := (div_le_iff₀ hlog2).mpr (by linarith : Λ ≤ ((j : ℝ) + 2) * Real.log 2)
      linarith
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hj_lo, Nat.le_floor hj_hi⟩
  have hcard : (((Finset.range J).filter (fun j => (AY N k lam (2 ^ j)).Nonempty)).card : ℝ) ≤
      ((Finset.Icc m₀ m₁).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  rcases lt_or_ge m₁ m₀ with hlt | hle
  · rw [Finset.Icc_eq_empty (a := m₀) (b := m₁) (by omega), Finset.card_empty, Nat.cast_zero] at hcard
    exact hcard.trans (by positivity)
  · have hIc : ((Finset.Icc m₀ m₁).card : ℝ) = (m₁ : ℝ) + 1 - (m₀ : ℝ) := by
      rw [Nat.card_Icc]
      have : (m₁ + 1 - m₀ : ℕ) + m₀ = m₁ + 1 := Nat.sub_add_cancel (by omega)
      have hR : ((m₁ + 1 - m₀ : ℕ) : ℝ) + (m₀ : ℝ) = (m₁ : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hm₁_le : (m₁ : ℝ) ≤ 2 * (Λ / Real.log 2) := by
      have := Nat.floor_le (show 0 ≤ 2 * Λ / Real.log 2 by positivity)
      rw [← hm₁def, mul_div_assoc] at this
      exact this
    have hm₀_ge : Λ / Real.log 2 - 2 ≤ (m₀ : ℝ) := Nat.le_ceil _
    linarith

/-- Sum over positive cofactors `q ∈ Icc 1 N` against `u = a * q`. -/
lemma sum_q_ite_int (N : ℕ) (u : ℤ) (a : ℕ) (ha1 : 1 ≤ a) (huN : u ≤ (N : ℤ)) (f : ℕ → ℂ) :
    ∑ q ∈ Finset.Icc 1 N, (if u = (a : ℤ) * (q : ℤ) then f q else 0) =
      if 0 < u ∧ a ∣ u.toNat then f (u.toNat / a) else 0 := by
  by_cases hu : 0 < u
  · have hu_eq : ((u.toNat : ℕ) : ℤ) = u := Int.toNat_of_nonneg hu.le
    have huNat1 : 1 ≤ u.toNat := by omega
    have huNatN : u.toNat ≤ N := by omega
    by_cases hd : a ∣ u.toNat
    · obtain ⟨q₀, hq₀⟩ := hd
      have hq₀1 : 1 ≤ q₀ := by
        rcases Nat.eq_zero_or_pos q₀ with rfl | hpos
        · simp at hq₀; omega
        · exact hpos
      have hq₀N : q₀ ≤ N := le_trans (Nat.le_mul_of_pos_left q₀ (by omega)) (hq₀ ▸ huNatN)
      have hdiv : u.toNat / a = q₀ := by rw [hq₀, Nat.mul_div_cancel_left _ (by omega)]
      rw [ite_eq_left ⟨hu, ⟨q₀, hq₀⟩⟩, hdiv]
      rw [Finset.sum_eq_single q₀]
      · rw [ite_eq_left]; omega
      · intro q _ hq
        rw [ite_eq_right]
        intro heq
        apply hq
        have heqN : u.toNat = a * q := by omega
        rw [hq₀] at heqN
        exact (Nat.eq_of_mul_eq_mul_left (by omega) heqN).symm
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨hq₀1, hq₀N⟩) hnot
    · rw [ite_eq_right (fun h => hd h.2)]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [ite_eq_right]
      intro heq
      exact hd ⟨q, by omega⟩
  · rw [ite_eq_right (fun h => hu h.1)]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hpos : (0 : ℤ) < (a : ℤ) * (q : ℤ) := by positivity
    rw [ite_eq_right (by omega)]

/-- Per-`(m,n)` dyadic identity for `Gext` (works for all `m, n`, without `m * n < N`). -/
lemma inner_gext_eq (N k : ℕ) (lam : ℕ → ℝ) (J : ℕ) (u : ℤ) (huN : u ≤ (N : ℤ)) (c : ℕ → ℂ)
    (hA : ∀ a, 1 ≤ a → a ≤ N → InA N k lam a → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k lam (2 ^ j),
        (if u = (a : ℤ) * (q : ℤ) then c q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      if 0 < u then
        ∑ a ∈ (Finset.Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ u.toNat), c (u.toNat / a)
      else 0 := by
  set AN := (Finset.Icc 1 N).filter (InA N k lam) with hAN
  have h1 : ∀ j, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k lam (2 ^ j),
        (if u = (a : ℤ) * (q : ℤ) then c q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
      ∑ a ∈ AN, (if 0 < u ∧ a ∣ u.toNat then c (u.toNat / a) else 0) *
        ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) := by
    intro j
    rw [Finset.sum_comm]
    have hq : ∀ a ∈ AY N k lam (2 ^ j), ∑ q ∈ Finset.Icc 1 N,
        (if u = (a : ℤ) * (q : ℤ) then c q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) =
        (if 0 < u ∧ a ∣ u.toNat then c (u.toNat / a) else 0) *
          ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) := by
      intro a ha
      have ha1 : 1 ≤ a := by
        have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        omega
      rw [sum_q_ite_int N u a ha1 huN
        (fun q => c q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ))]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hq]
    set g := fun a : ℕ => (if 0 < u ∧ a ∣ u.toNat then c (u.toNat / a) else 0) *
      ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) with hg
    have hl : ∑ a ∈ AY N k lam (2 ^ j), g a = ∑ a ∈ AY N k lam (2 ^ j) ∩ AN, g a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun a ha hna => ?_
      have hInA : InA N k lam a := (Finset.mem_filter.mp ha).2
      have ha1 : 1 ≤ a := by
        have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        omega
      have hnot : ¬ a ≤ N := by
        intro haN
        exact hna (Finset.mem_inter.mpr ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, hInA⟩⟩)
      have hcond : ¬ (0 < u ∧ a ∣ u.toNat) := by
        rintro ⟨hu0, hd⟩
        have huNat1 : 0 < u.toNat := by omega
        have huNatN : u.toNat ≤ N := by omega
        exact hnot (le_trans (Nat.le_of_dvd huNat1 hd) huNatN)
      simp [hg, hcond]
    have hr : ∑ a ∈ AN, g a = ∑ a ∈ AY N k lam (2 ^ j) ∩ AN, g a := by
      symm
      refine Finset.sum_subset Finset.inter_subset_right fun a ha hna => ?_
      have hInA : InA N k lam a := (Finset.mem_filter.mp ha).2
      have hnot : ¬ (2 ^ j ≤ a ∧ a ≤ 4 * 2 ^ j) := by
        intro h
        exact hna (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr h, hInA⟩, ha⟩)
      have hb : bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) = 0 := by
        apply isBump_bump0.2.1
        have hY : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
        rcases not_and_or.mp hnot with h | h
        · left
          rw [div_le_one hY]
          exact_mod_cast (Nat.lt_of_not_le h).le
        · right
          rw [le_div_iff₀ hY]
          exact_mod_cast (Nat.lt_of_not_le h).le
      simp only [hg, hb, Complex.ofReal_zero, mul_zero]
    rw [hl, hr]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ a ∈ AN, ∑ j ∈ Finset.range J, (if 0 < u ∧ a ∣ u.toNat then c (u.toNat / a) else 0) *
      ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) =
      if 0 < u ∧ a ∣ u.toNat then c (u.toNat / a) else 0 := by
    intro a ha
    rw [← Finset.mul_sum]
    have hm := Finset.mem_filter.mp ha
    have hb := hA a (Finset.mem_Icc.mp hm.1).1 (Finset.mem_Icc.mp hm.1).2 hm.2
    have hs := sum_bump0_eq_one (J := J) hb.1 hb.2
    have : ∑ j ∈ Finset.range J, ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hs, Complex.ofReal_one]
    rw [this, mul_one]
  rw [Finset.sum_congr rfl h2]
  by_cases hu : 0 < u
  · simp only [hu, true_and, ite_true]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp only [AN, Finset.mem_filter, and_assoc]
  · simp [hu]

/-- Full dyadic regrouping identity for `Gext` in terms of `SYZ`. -/
theorem gext_decomp (N k : ℕ) (lam : ℕ → ℝ) (J : ℕ) (I₁ I₂ : Finset ℕ) (α β c : ℕ → ℂ)
    (hA : ∀ a, 1 ≤ a → a ≤ N → InA N k lam a → 2 ≤ a ∧ a ≤ 2 ^ J) :
    ∑ m ∈ I₁, ∑ n ∈ I₂, α m * β n * Gext N k lam c ((N : ℤ) - (m : ℤ) * (n : ℤ)) =
      (1 / (Vmass N k lam : ℂ)) *
        ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N,
          c q * SYZ N k lam bump0 I₁ I₂ α β (2 ^ j) (q : ℤ) := by
  set F := fun (j q a m n : ℕ) =>
    (if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * (q : ℤ) then
      c q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0) * (α m * β n) with hF
  have e1 : ∀ j q, c q * SYZ N k lam bump0 I₁ I₂ α β (2 ^ j) (q : ℤ) =
      ∑ a ∈ AY N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n := by
    intro j q
    simp only [SYZ, Finset.mul_sum, Finset.sum_filter, hF]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  have hRHS : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N,
        c q * SYZ N k lam bump0 I₁ I₂ α β (2 ^ j) (q : ℤ) =
      ∑ m ∈ I₁, ∑ n ∈ I₂, (α m * β n) *
        (if 0 < (N : ℤ) - (m : ℤ) * (n : ℤ) then
          ∑ a ∈ (Finset.Icc 1 N).filter (fun a => InA N k lam a ∧
            a ∣ ((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat),
            c (((N : ℤ) - (m : ℤ) * (n : ℤ)).toNat / a)
        else 0) := by
    simp only [e1]
    have e2 : ∀ j, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
        ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k lam (2 ^ j), F j q a m n := by
      intro j
      have : ∀ q, ∑ a ∈ AY N k lam (2 ^ j), ∑ m ∈ I₁, ∑ n ∈ I₂, F j q a m n =
          ∑ m ∈ I₁, ∑ n ∈ I₂, ∑ a ∈ AY N k lam (2 ^ j), F j q a m n := by
        intro q
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
      simp only [this]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
    simp only [e2]
    rw [Finset.sum_comm (s := Finset.range J)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm (s := Finset.range J)]
    refine Finset.sum_congr rfl fun n _ => ?_
    have huN : (N : ℤ) - (m : ℤ) * (n : ℤ) ≤ (N : ℤ) := by
      have : (0 : ℤ) ≤ (m : ℤ) * (n : ℤ) := by positivity
      linarith
    have hin := inner_gext_eq N k lam J ((N : ℤ) - (m : ℤ) * (n : ℤ)) huN c hA
    have e3 : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k lam (2 ^ j), F j q a m n =
        (∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N, ∑ a ∈ AY N k lam (2 ^ j),
          (if (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * (q : ℤ) then
            c q * ((bump0 ((a : ℝ) / ((2 ^ j : ℕ) : ℝ)) : ℝ) : ℂ) else 0)) *
          (α m * β n) := by
      simp only [Finset.sum_mul, hF]
    rw [e3, hin, mul_comm]
  rw [hRHS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold Gext
  split_ifs <;> ring

lemma varsigma_bddAbove (N : ℕ) (c : ℕ → ℂ) (hc : ∀ q, ‖c q‖ ≤ 1) :
    BddAbove {x : ℝ | ∃ Q : ℕ, (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (Q : ℝ) ∧ Q ≤ N ∧
      x = Real.sqrt ((1 / (Q : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2)} := by
  refine ⟨1, ?_⟩
  rintro x ⟨Q, _, _, rfl⟩
  rw [Real.sqrt_le_one]
  rcases Nat.eq_zero_or_pos Q with rfl | hQpos
  · simp
  · have hsum : ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2 ≤ (Q : ℝ) := by
      calc ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2
          ≤ ∑ _q ∈ Finset.Icc 1 Q, (1 : ℝ) := Finset.sum_le_sum fun q _ => by
            have := hc q
            nlinarith [norm_nonneg (c q)]
        _ = (Q : ℝ) := by simp
    have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
    calc (1 / (Q : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2
        ≤ (1 / (Q : ℝ)) * (Q : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hQr.ne'

lemma varsigma_nonneg {N : ℕ} (hN : 1 ≤ N) (c : ℕ → ℂ) (hc : ∀ q, ‖c q‖ ≤ 1) :
    0 ≤ varsigma N c := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmem : Real.sqrt ((1 / (N : ℝ)) * ∑ q ∈ Finset.Icc 1 N, ‖c q‖ ^ 2) ∈
      {x : ℝ | ∃ Q : ℕ, (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (Q : ℝ) ∧ Q ≤ N ∧
        x = Real.sqrt ((1 / (Q : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2)} := by
    refine ⟨N, ?_, le_rfl, rfl⟩
    calc (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  exact le_trans (Real.sqrt_nonneg _) (le_csSup (varsigma_bddAbove N c hc) hmem)

/-- Cauchy-Schwarz at a single dyadic scale `Y` with sparsity parameter `varsigma N c` (10.2). -/
theorem cauchy_scale_varsigma (N k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (I₁ I₂ : Finset ℕ)
    (α β c : ℕ → ℂ) (hc : ∀ q, ‖c q‖ ≤ 1) (Y : ℕ) (hY : 1 ≤ Y)
    (hQlb : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((N / Y : ℕ) : ℝ)) :
    ‖∑ q ∈ Finset.Icc 1 N, c q * SYZ N k lam η I₁ I₂ α β Y (q : ℤ)‖ ^ 2 ≤
      ((N : ℝ) / (Y : ℝ)) * (varsigma N c) ^ 2 * QpmY N k lam η I₁ I₂ α β Y := by
  set Q : ℕ := N / Y with hQdef
  set S := fun q : ℤ => SYZ N k lam η I₁ I₂ α β Y q with hSdef
  have hQN : Q ≤ N := Nat.div_le_self N Y
  have hvan : ∀ q : ℕ, Q < q → S (q : ℤ) = 0 := by
    intro q hq
    simp only [hSdef, SYZ]
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n hn => ?_
    exfalso
    have heq := (Finset.mem_filter.mp hn).2
    have haY : Y ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have haqN : a * q ≤ N := by
      have : (a : ℤ) * (q : ℤ) ≤ (N : ℤ) := by
        have hmn0 : (0 : ℤ) ≤ (m : ℤ) * (n : ℤ) := by positivity
        linarith
      exact_mod_cast this
    have hYq : Y * q ≤ N := le_trans (Nat.mul_le_mul_right q haY) haqN
    have hqle : q ≤ Q := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
    omega
  have hsplit : ∑ q ∈ Finset.Icc 1 N, c q * S (q : ℤ) =
      ∑ q ∈ Finset.Icc 1 Q, c q * S (q : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hQN) fun q hq hnq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hQlt : Q < q := by
      by_contra hle
      exact hnq (Finset.mem_Icc.mpr ⟨hq1, Nat.le_of_not_lt hle⟩)
    rw [hvan q hQlt, mul_zero]
  rw [hsplit]
  have hnorm : ‖∑ q ∈ Finset.Icc 1 Q, c q * S (q : ℤ)‖ ≤
      ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ * ‖S (q : ℤ)‖ :=
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun q _ => (norm_mul _ _).le)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 Q)
    (fun q => ‖c q‖) (fun q => ‖S (q : ℤ)‖)
  have hmem : Real.sqrt ((1 / (Q : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2) ∈
      {x : ℝ | ∃ Q' : ℕ, (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (Q' : ℝ) ∧ Q' ≤ N ∧
        x = Real.sqrt ((1 / (Q' : ℝ)) * ∑ q ∈ Finset.Icc 1 Q', ‖c q‖ ^ 2)} :=
    ⟨Q, hQlb, hQN, rfl⟩
  have hvs_ge : Real.sqrt ((1 / (Q : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2) ≤ varsigma N c :=
    le_csSup (varsigma_bddAbove N c hc) hmem
  have hcsum_le : ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2 ≤ ((N : ℝ) / (Y : ℝ)) * (varsigma N c) ^ 2 := by
    have hnn : 0 ≤ (1 / (Q : ℝ)) * ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2 := by positivity
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hvs_ge 2
    rw [Real.sq_sqrt hnn] at hsq
    rcases Nat.eq_zero_or_pos Q with hQ0 | hQpos
    · rw [hQ0, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      positivity
    · have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
      have h1 : ∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2 ≤ (Q : ℝ) * (varsigma N c) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq hQr.le
        rwa [← mul_assoc, mul_one_div_cancel hQr.ne', one_mul] at this
      have hQdiv : (Q : ℝ) ≤ (N : ℝ) / (Y : ℝ) := Nat.cast_div_le
      exact h1.trans (mul_le_mul_of_nonneg_right hQdiv (sq_nonneg _))
  have hSsum_le : ∑ q ∈ Finset.Icc 1 Q, ‖S (q : ℤ)‖ ^ 2 ≤ QpmY N k lam η I₁ I₂ α β Y := by
    unfold QpmY
    have hinj : Set.InjOn (fun q : ℕ => (q : ℤ)) ((Finset.Icc 1 Q : Finset ℕ) : Set ℕ) :=
      fun _ _ _ _ h => Int.ofNat.inj h
    have heq : ∑ q ∈ Finset.Icc 1 Q, ‖S (q : ℤ)‖ ^ 2 =
        ∑ q ∈ (Finset.Icc 1 Q).image (fun q : ℕ => (q : ℤ)), ‖S q‖ ^ 2 :=
      (Finset.sum_image (f := fun q : ℤ => ‖S q‖ ^ 2) hinj).symm
    rw [heq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    have hqI := Finset.mem_Icc.mp hq
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSnn : 0 ≤ ∑ q ∈ Finset.Icc 1 Q, ‖S (q : ℤ)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ‖∑ q ∈ Finset.Icc 1 Q, c q * S (q : ℤ)‖ ^ 2
      ≤ (∑ q ∈ Finset.Icc 1 Q, ‖c q‖ * ‖S (q : ℤ)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ q ∈ Finset.Icc 1 Q, ‖c q‖ ^ 2) * ∑ q ∈ Finset.Icc 1 Q, ‖S (q : ℤ)‖ ^ 2 := hcs
    _ ≤ (((N : ℝ) / (Y : ℝ)) * (varsigma N c) ^ 2) * QpmY N k lam η I₁ I₂ α β Y :=
        mul_le_mul hcsum_le hSsum_le hSnn (by positivity)

lemma SYZ_empty (N k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ)
    (Y : ℕ) (q : ℤ) (h : ¬ (AY N k lam Y).Nonempty) :
    SYZ N k lam η I₁ I₂ α β Y q = 0 := by
  rw [Finset.not_nonempty_iff_eq_empty] at h
  simp [SYZ, h]

/-- If `AY N k lam Y` is nonempty and `L` is sufficiently large, then `N / Y ≥ N^(1/2)`. -/
lemma div_Y_ge_sqrt_N {N k Y : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ} (hF : Family N k lam B₀ θ₂)
    (hB : 0 < B₀) (hθ₂ : θ₂ < 1 / 2) (hN : 16 ≤ N)
    (hL : ((8 * (k : ℝ)) ^ 2 + 4) ≤ Real.log (N : ℝ))
    (hY : 1 ≤ Y) (hne : (AY N k lam Y).Nonempty) :
    (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((N / Y : ℕ) : ℝ) := by
  set L := Real.log (N : ℝ) with hLdef
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL4 : 4 ≤ L := by linarith [sq_nonneg (8 * (k : ℝ))]
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨a, ha⟩ := hne
  have haY : Y ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
  have ha_hi := (inA_bounds hF hB (by omega) (Finset.mem_filter.mp ha).2).2
  have hΛ_le : ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ (k : ℝ) * L ^ θ₂ := by
    calc ∑ i : Fin k, lam ((i : ℕ) + 1)
        ≤ ∑ _i : Fin k, lam k := Finset.sum_le_sum fun i _ =>
          MinRed.lam_mono hF hB (by omega) ((i : ℕ) + 1) k (by omega) i.isLt le_rfl
      _ = (k : ℝ) * lam k := by simp
      _ ≤ (k : ℝ) * L ^ θ₂ := mul_le_mul_of_nonneg_left hF.2.1 (Nat.cast_nonneg k)
  have h2Λ : 2 * ∑ i : Fin k, lam ((i : ℕ) + 1) ≤ L / 4 := by
    have hrp : L ^ θ₂ ≤ Real.sqrt L := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hL1 hθ₂.le
    have h8k : 8 * (k : ℝ) ≤ Real.sqrt L := by
      rw [Real.le_sqrt (by positivity) hL0.le]
      linarith
    have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
    have h1 : 2 * ((k : ℝ) * L ^ θ₂) ≤ 2 * ((k : ℝ) * Real.sqrt L) := by gcongr
    have h2 : 8 * (k : ℝ) * Real.sqrt L ≤ Real.sqrt L * Real.sqrt L :=
      mul_le_mul_of_nonneg_right h8k (Real.sqrt_nonneg _)
    linarith
  have hY_le : (Y : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    calc (Y : ℝ) ≤ (a : ℝ) := by exact_mod_cast haY
      _ ≤ Real.exp (2 * ∑ i : Fin k, lam ((i : ℕ) + 1)) := ha_hi
      _ ≤ Real.exp (L / 4) := Real.exp_le_exp.mpr h2Λ
      _ = (N : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos hNpos, ← hLdef]; ring_nf
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hdiv_ge : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) / (Y : ℝ) := by
    rw [le_div_iff₀ hYpos]
    calc (N : ℝ) ^ ((3 : ℝ) / 4) * (Y : ℝ)
        ≤ (N : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hY_le (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN14 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (N : ℝ) := by
      have h24 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact h2
  have hN12 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have h34 : (N : ℝ) ^ ((1 : ℝ) / 2) + 1 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have hmul : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hNpos]; norm_num
    nlinarith
  have hdiv_lt : (N : ℝ) / (Y : ℝ) < ((N / Y : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hYpos]
    have h1 : N < (N / Y + 1) * Y := by
      have hdm := Nat.div_add_mod N Y
      have hmod := Nat.mod_lt N (show 0 < Y by omega)
      nlinarith
    have h2 : (N : ℝ) < (((N / Y + 1) * Y : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith
  linarith

/-! ### Section 3: Elementary second and fourth divisor moments -/

/-- `r`-fold Dirichlet convolution of `1` (`divConv 1 = zeta`, `divConv r = τ_r`). -/
def divConv : ℕ → ArithmeticFunction ℕ
  | 0 => 1
  | r + 1 => divConv r * ArithmeticFunction.zeta

lemma divConv_isMultiplicative (r : ℕ) : (divConv r).IsMultiplicative := by
  induction r with
  | zero => exact ArithmeticFunction.isMultiplicative_one
  | succ r ih => exact ih.mul ArithmeticFunction.isMultiplicative_zeta

lemma sum_choose_range (k r : ℕ) :
    ∑ i ∈ Finset.range (k + 1), Nat.choose (i + r) r = Nat.choose (k + r + 1) (r + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : Nat.choose (k + 1 + r + 1) (r + 1) =
        Nat.choose (k + r + 1) r + Nat.choose (k + r + 1) (r + 1) := by
      rw [show k + 1 + r + 1 = (k + r + 1) + 1 by omega]
      exact Nat.choose_succ_succ (k + r + 1) r
    have h2 : k + 1 + r = k + r + 1 := by omega
    rw [hstep, h2]
    ring

lemma divConv_prime_pow (r p k : ℕ) (hp : p.Prime) :
    divConv (r + 1) (p ^ k) = Nat.choose (k + r) r := by
  induction r generalizing k with
  | zero =>
    change (1 * ArithmeticFunction.zeta) (p ^ k) = Nat.choose (k + 0) 0
    rw [one_mul, ArithmeticFunction.zeta_apply, ite_eq_right (pow_ne_zero k hp.ne_zero),
      Nat.choose_zero_right]
  | succ r ih =>
    change (divConv (r + 1) * ArithmeticFunction.zeta) (p ^ k) = Nat.choose (k + (r + 1)) (r + 1)
    rw [ArithmeticFunction.mul_apply]
    have h1 : ∑ x ∈ (p ^ k).divisorsAntidiagonal,
          divConv (r + 1) x.1 * ArithmeticFunction.zeta x.2 =
        ∑ x ∈ (p ^ k).divisorsAntidiagonal, divConv (r + 1) x.1 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx2 : x.2 ≠ 0 := fun h => (Nat.mem_divisorsAntidiagonal.mp hx).2
        (by have hm := (Nat.mem_divisorsAntidiagonal.mp hx).1; rw [h, mul_zero] at hm; exact hm.symm)
      rw [ArithmeticFunction.zeta_apply, ite_eq_right hx2, mul_one]
    rw [h1, Nat.sum_divisorsAntidiagonal (f := fun d _ => divConv (r + 1) d),
      Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hterm : ∀ i ∈ Finset.range (k + 1), divConv (r + 1) (p ^ i) = Nat.choose (i + r) r :=
      fun i _ => ih i
    rw [Finset.sum_congr rfl hterm, sum_choose_range, Nat.add_assoc]

lemma choose_step (k r : ℕ) :
    (k + r + 1) * Nat.choose (k + r) r = (k + 1) * Nat.choose (k + 1 + r) r := by
  have hgen : ∀ n : ℕ, r ≤ n → (n + 1) * Nat.choose n r = (n + 1 - r) * Nat.choose (n + 1) r := by
    intro n hr
    have h1 := Nat.choose_mul_factorial_mul_factorial hr
    have h2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ n + 1 by omega)
    have hsub : n + 1 - r = (n - r) + 1 := by omega
    have hfac1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    have hfac2 : (n + 1 - r).factorial = (n + 1 - r) * (n - r).factorial := by
      rw [hsub, Nat.factorial_succ]
    have hpos : 0 < r.factorial * (n - r).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hmul : (n + 1) * Nat.choose n r * (r.factorial * (n - r).factorial) =
        (n + 1 - r) * Nat.choose (n + 1) r * (r.factorial * (n - r).factorial) := by
      calc (n + 1) * Nat.choose n r * (r.factorial * (n - r).factorial)
          = (n + 1) * (Nat.choose n r * r.factorial * (n - r).factorial) := by ring
        _ = (n + 1) * n.factorial := by rw [h1]
        _ = (n + 1).factorial := hfac1.symm
        _ = Nat.choose (n + 1) r * r.factorial * (n + 1 - r).factorial := h2.symm
        _ = Nat.choose (n + 1) r * r.factorial * ((n + 1 - r) * (n - r).factorial) := by rw [hfac2]
        _ = (n + 1 - r) * Nat.choose (n + 1) r * (r.factorial * (n - r).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  have := hgen (k + r) (by omega)
  have h1 : k + r + 1 - r = k + 1 := by omega
  have h2 : k + r + 1 = k + 1 + r := by omega
  rw [h1] at this
  rwa [← h2]

lemma pow_two_le_choose_three (k : ℕ) : (k + 1) ^ 2 ≤ Nat.choose (k + 3) 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep := choose_step k 3
    have hmul : (k + 1) * (k + 2) ^ 2 ≤ (k + 1) * Nat.choose (k + 1 + 3) 3 := by
      have h1 : (k + 1) * (k + 2) ^ 2 ≤ (k + 4) * (k + 1) ^ 2 := by nlinarith
      have h2 : (k + 4) * (k + 1) ^ 2 ≤ (k + 4) * Nat.choose (k + 3) 3 :=
        Nat.mul_le_mul_left _ ih
      have h3 : (k + 4) * Nat.choose (k + 3) 3 = (k + 1) * Nat.choose (k + 1 + 3) 3 := by
        simpa [show k + 3 + 1 = k + 4 by omega] using hstep
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

lemma pow_four_le_choose_fifteen (k : ℕ) : (k + 1) ^ 4 ≤ Nat.choose (k + 15) 15 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep := choose_step k 15
    have hmul : (k + 1) * (k + 2) ^ 4 ≤ (k + 1) * Nat.choose (k + 1 + 15) 15 := by
      have h1 : (k + 2) ^ 4 ≤ (k + 16) * (k + 1) ^ 3 := by
        have hx : (k + 16) * (k + 1) ^ 3 = (k + 1) ^ 4 + 15 * (k + 1) ^ 3 := by ring
        have hy : (k + 2) ^ 4 =
            (k + 1) ^ 4 + 4 * (k + 1) ^ 3 + 6 * (k + 1) ^ 2 + 4 * (k + 1) + 1 := by ring
        have ha : (k + 1) ^ 2 ≤ (k + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
        have hb : k + 1 ≤ (k + 1) ^ 3 := by
          simpa using Nat.pow_le_pow_right (show 1 ≤ k + 1 by omega) (show 1 ≤ 3 by decide)
        have hc : 1 ≤ (k + 1) ^ 3 := Nat.one_le_pow 3 (k + 1) (by omega)
        omega
      have h1' : (k + 1) * (k + 2) ^ 4 ≤ (k + 16) * (k + 1) ^ 4 := by
        have h := Nat.mul_le_mul_left (k + 1) h1
        have hring : (k + 1) * ((k + 16) * (k + 1) ^ 3) = (k + 16) * (k + 1) ^ 4 := by ring
        rwa [hring] at h
      have h2 : (k + 16) * (k + 1) ^ 4 ≤ (k + 16) * Nat.choose (k + 15) 15 :=
        Nat.mul_le_mul_left _ ih
      have h3 : (k + 16) * Nat.choose (k + 15) 15 = (k + 1) * Nat.choose (k + 1 + 15) 15 := by
        simpa [show k + 15 + 1 = k + 16 by omega] using hstep
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

lemma card_divisors_eq_sigma_zero (n : ℕ) : n.divisors.card = ArithmeticFunction.sigma 0 n := by
  simp [ArithmeticFunction.sigma_apply]

lemma card_divisors_pow_le_divConv (s r : ℕ)
    (hprime : ∀ k : ℕ, (k + 1) ^ s ≤ Nat.choose (k + r) r) (n : ℕ) (hn : 1 ≤ n) :
    n.divisors.card ^ s ≤ divConv (r + 1) n := by
  have hmult : (divConv (r + 1)).IsMultiplicative := divConv_isMultiplicative (r + 1)
  have hsig : (ArithmeticFunction.sigma 0).IsMultiplicative := ArithmeticFunction.isMultiplicative_sigma
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    rw [divConv_prime_pow r p k hp, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    exact hprime k
  | coprime a b ha1 hb1 hcop iha ihb =>
    rw [card_divisors_eq_sigma_zero, hsig.map_mul_of_coprime hcop, mul_pow,
      ← card_divisors_eq_sigma_zero, ← card_divisors_eq_sigma_zero,
      hmult.map_mul_of_coprime hcop]
    exact Nat.mul_le_mul (iha (by omega)) (ihb (by omega))

lemma harmonic_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst hz; simp
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hn1p : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have he := Real.log_le_sub_one_of_pos (div_pos hnp hn1p)
    rw [Real.log_div hnp.ne' hn1p.ne', div_sub_one hn1p.ne'] at he
    have hr : ((n : ℝ) - ((n : ℝ) + 1)) / ((n : ℝ) + 1) = -((n : ℝ) + 1)⁻¹ := by
      rw [show (n : ℝ) - ((n : ℝ) + 1) = -1 by ring, neg_div, one_div]
    rw [hr] at he
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
    linarith [ih (by omega)]

lemma sum_divConv_succ (r N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (divConv (r + 2) n : ℝ) =
      ∑ b ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 (N / b), (divConv (r + 1) a : ℝ) := by
  have hlhs : ∑ n ∈ Finset.Icc 1 N, (divConv (r + 2) n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, (divConv (r + 1) x.1 : ℝ) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    change ((divConv (r + 1) * ArithmeticFunction.zeta) n : ℝ) = _
    rw [ArithmeticFunction.mul_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx2 : x.2 ≠ 0 := fun h => (Nat.mem_divisorsAntidiagonal.mp hx).2
      (by have hm := (Nat.mem_divisorsAntidiagonal.mp hx).1; rw [h, mul_zero] at hm; exact hm.symm)
    rw [ArithmeticFunction.zeta_apply, ite_eq_right hx2, mul_one]
  rw [hlhs]
  let S : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N)
  have h1 : ∑ n ∈ Finset.Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, (divConv (r + 1) x.1 : ℝ) =
      ∑ p ∈ S, (divConv (r + 1) p.1 : ℝ) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun (y : Σ _ : ℕ, ℕ × ℕ) _ => y.2) ?_ ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨hnI, hx⟩
      rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hmul, hn0⟩
      have hn1 := (Finset.mem_Icc.mp hnI).1
      have hnN := (Finset.mem_Icc.mp hnI).2
      have ha1 : 1 ≤ y.2.1 := by
        rcases Nat.eq_zero_or_pos y.2.1 with h | h
        · rw [h, zero_mul] at hmul; omega
        · exact h
      have hb1 : 1 ≤ y.2.2 := by
        rcases Nat.eq_zero_or_pos y.2.2 with h | h
        · rw [h, mul_zero] at hmul; omega
        · exact h
      have haN : y.2.1 ≤ N := le_trans (Nat.le_mul_of_pos_right _ hb1) (hmul ▸ hnN)
      have hbN : y.2.2 ≤ N := le_trans (Nat.le_mul_of_pos_left _ ha1) (hmul ▸ hnN)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha1, haN⟩, Finset.mem_Icc.mpr ⟨hb1, hbN⟩⟩, hmul ▸ hnN⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hy₁).2).1
      have h2 := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hy₂).2).1
      have hf : y₁.1 = y₂.1 := by rw [← h1, ← h2, heq]
      exact Sigma.ext hf (heq_of_eq heq)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hmul⟩
      rcases Finset.mem_product.mp hprod with ⟨haI, hbI⟩
      have ha1 := (Finset.mem_Icc.mp haI).1
      have hb1 := (Finset.mem_Icc.mp hbI).1
      have hpos : 1 ≤ p.1 * p.2 := Nat.mul_pos ha1 hb1
      refine ⟨⟨p.1 * p.2, p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hmul⟩,
        Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.pos_iff_ne_zero.mp hpos⟩⟩, rfl⟩
    · intro _ _; rfl
  have h2 : ∑ b ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 (N / b), (divConv (r + 1) a : ℝ) =
      ∑ p ∈ S, (divConv (r + 1) p.1 : ℝ) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun (y : Σ _ : ℕ, ℕ) _ => (y.2, y.1)) ?_ ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_sigma.mp hy with ⟨hbI, haI⟩
      have hb1 := (Finset.mem_Icc.mp hbI).1
      have hbN := (Finset.mem_Icc.mp hbI).2
      have ha1 := (Finset.mem_Icc.mp haI).1
      have haN : y.2 ≤ N / y.1 := (Finset.mem_Icc.mp haI).2
      have hmul : y.2 * y.1 ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp haN
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨ha1, le_trans haN (Nat.div_le_self N y.1)⟩,
         Finset.mem_Icc.mpr ⟨hb1, hbN⟩⟩, hmul⟩
    · intro y₁ _ y₂ _ heq
      rcases Prod.mk.inj heq with ⟨h2, h1⟩
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hmul⟩
      rcases Finset.mem_product.mp hprod with ⟨haI, hbI⟩
      have hb1 := (Finset.mem_Icc.mp hbI).1
      have ha1 := (Finset.mem_Icc.mp haI).1
      refine ⟨⟨p.2, p.1⟩, Finset.mem_sigma.mpr ⟨hbI, Finset.mem_Icc.mpr
        ⟨ha1, (Nat.le_div_iff_mul_le (show 0 < p.2 by omega)).mpr hmul⟩⟩, rfl⟩
    · intro _ _; rfl
  rw [h1, h2]

theorem sum_divConv_le (r N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divConv (r + 1) n : ℝ) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ r := by
  induction r generalizing N with
  | zero =>
    have h1 : ∀ n ∈ Finset.Icc 1 N, (divConv 1 n : ℝ) = 1 := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      change ((1 * ArithmeticFunction.zeta) n : ℝ) = 1
      rw [one_mul, ArithmeticFunction.zeta_apply, ite_eq_right hn0, Nat.cast_one]
    rw [Finset.sum_congr rfl h1]
    simp
  | succ r ih =>
    rw [sum_divConv_succ]
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have hbase : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
    have hterm : ∀ b ∈ Finset.Icc 1 N,
        ∑ a ∈ Finset.Icc 1 (N / b), (divConv (r + 1) a : ℝ) ≤
          (N : ℝ) * (b : ℝ)⁻¹ * (1 + Real.log (N : ℝ)) ^ r := by
      intro b _
      rcases Nat.eq_zero_or_pos (N / b) with h0 | hpos
      · rw [h0, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        positivity
      · have hle := ih (N / b) hpos
        have hdiv : ((N / b : ℕ) : ℝ) ≤ (N : ℝ) * (b : ℝ)⁻¹ := by
          rw [← div_eq_mul_inv]; exact Nat.cast_div_le
        have hlog_le : 1 + Real.log ((N / b : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) := by
          have := Real.log_le_log (show (0 : ℝ) < ((N / b : ℕ) : ℝ) by exact_mod_cast hpos)
            (show ((N / b : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast Nat.div_le_self N b)
          linarith
        have hlog_nn : 0 ≤ 1 + Real.log ((N / b : ℕ) : ℝ) := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ ((N / b : ℕ) : ℝ) by exact_mod_cast hpos)
          linarith
        calc _ ≤ ((N / b : ℕ) : ℝ) * (1 + Real.log ((N / b : ℕ) : ℝ)) ^ r := hle
          _ ≤ ((N : ℝ) * (b : ℝ)⁻¹) * (1 + Real.log (N : ℝ)) ^ r :=
              mul_le_mul hdiv (pow_le_pow_left₀ hlog_nn hlog_le r) (by positivity) (by positivity)
    calc ∑ b ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 (N / b), (divConv (r + 1) a : ℝ)
        ≤ ∑ b ∈ Finset.Icc 1 N, (N : ℝ) * (b : ℝ)⁻¹ * (1 + Real.log (N : ℝ)) ^ r :=
          Finset.sum_le_sum hterm
      _ = (N : ℝ) * (∑ b ∈ Finset.Icc 1 N, (b : ℝ)⁻¹) * (1 + Real.log (N : ℝ)) ^ r := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ r := by
          gcongr
          exact harmonic_le_one_add_log N hN
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (r + 1) := by rw [pow_succ]; ring

theorem sum_divisors_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := by
  refine le_trans (Finset.sum_le_sum fun n hn => ?_) (sum_divConv_le 3 N hN)
  exact_mod_cast card_divisors_pow_le_divConv 2 3 pow_two_le_choose_three n (Finset.mem_Icc.mp hn).1

theorem sum_divisors_pow_four_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 4 ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 15 := by
  refine le_trans (Finset.sum_le_sum fun n hn => ?_) (sum_divConv_le 15 N hN)
  exact_mod_cast card_divisors_pow_le_divConv 4 15 pow_four_le_choose_fifteen n (Finset.mem_Icc.mp hn).1

/-! ### Section 4: Sharp `O(log L)` Perron kernel bound and truncation error -/

/-- Sharp `L¹` bound for the `Re s = 0` Perron kernel: splitting at `ε = 1 / (log(β/α) + 1)`
improves the `log(β/α)` term to `log(log(β/α) + 1)`. -/
theorem integral_norm_perronKernel_le_log {α β T : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hT : 1 ≤ T) :
    ∫ t in (-T)..T, ‖KcThm16Perron.perronKernel α β t‖ ≤
      1 + 2 * Real.log T + 2 * Real.log (Real.log (β / α) + 1) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hlog_nn : 0 ≤ Real.log (β / α) := Real.log_nonneg ((one_le_div hα).mpr hαβ)
  set ε : ℝ := 1 / (Real.log (β / α) + 1) with hεdef
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  have hε1 : ε ≤ 1 := by rw [hεdef, div_le_one (by linarith)]; linarith
  have hεT : ε ≤ T := hε1.trans hT
  have hKc : Continuous (fun t => ‖KcThm16Perron.perronKernel α β t‖) :=
    (KcThm16Perron.continuous_perronKernel hα hαβ).norm
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun t => ‖KcThm16Perron.perronKernel α β t‖) volume a b :=
    fun a b => hKc.intervalIntegrable a b
  have hT0 : 0 < T := by linarith
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hTdivε : T / ε = T * (Real.log (β / α) + 1) := by
    rw [hεdef]; field_simp
  have hmid : ∫ t in (-ε)..ε, ‖KcThm16Perron.perronKernel α β t‖ ≤ 1 := by
    have h := intervalIntegral.integral_mono_on (by linarith : -ε ≤ ε) (hI _ _)
      (intervalIntegrable_const (c := (Real.log β - Real.log α) / (2 * Real.pi)))
      (fun t _ => KcThm16Perron.norm_perronKernel_le_const hα hαβ t)
    rw [intervalIntegral.integral_const, smul_eq_mul, ← Real.log_div hβ.ne' hα.ne'] at h
    refine h.trans ?_
    rw [show ε - -ε = 2 * ε by ring, hεdef]
    have hden : 0 < (Real.log (β / α) + 1) * Real.pi := by positivity
    calc 2 * (1 / (Real.log (β / α) + 1)) * (Real.log (β / α) / (2 * Real.pi))
        = Real.log (β / α) / ((Real.log (β / α) + 1) * Real.pi) := by field_simp
      _ ≤ 1 := by rw [div_le_one hden]; nlinarith
  have hright : ∫ t in ε..T, ‖KcThm16Perron.perronKernel α β t‖ ≤
      Real.log T + Real.log (Real.log (β / α) + 1) := by
    have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume ε T := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ continuousOn_id ?_)
      intro x hx
      rw [Set.uIcc_of_le hεT] at hx
      linarith [hx.1]
    have h := intervalIntegral.integral_mono_on hεT (hI _ _) hinv fun t ht => by
      have htp : 0 < t := by linarith [ht.1]
      have := KcThm16Perron.norm_perronKernel_le_inv hα hαβ htp.ne'
      rwa [abs_of_pos htp, one_div] at this
    rw [integral_inv_of_pos hε0 hT0, hTdivε, Real.log_mul hT0.ne' (by linarith)] at h
    exact h
  have hleft : ∫ t in (-T)..(-ε), ‖KcThm16Perron.perronKernel α β t‖ ≤
      Real.log T + Real.log (Real.log (β / α) + 1) := by
    have hinv : IntervalIntegrable (fun t : ℝ => -t⁻¹) volume (-T) (-ε) := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.neg (ContinuousOn.inv₀ continuousOn_id ?_))
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      linarith [hx.2]
    have h := intervalIntegral.integral_mono_on (by linarith) (hI _ _) hinv fun t ht => by
      have htn : t < 0 := by linarith [ht.2]
      have := KcThm16Perron.norm_perronKernel_le_inv hα hαβ htn.ne
      rwa [abs_of_neg htn, one_div, inv_neg] at this
    have h0 : (0 : ℝ) ∉ Set.uIcc (-T) (-ε) := by
      rw [Set.uIcc_of_le (by linarith)]
      intro h0
      linarith [h0.2]
    rw [intervalIntegral.integral_neg, integral_inv h0,
      show (-ε) / (-T) = ε / T by field_simp, ← Real.log_inv, inv_div,
      hTdivε, Real.log_mul hT0.ne' (by linarith)] at h
    exact h
  have hsum : ∫ t in (-T)..T, ‖KcThm16Perron.perronKernel α β t‖ =
      (∫ t in (-T)..(-ε), ‖KcThm16Perron.perronKernel α β t‖) +
      (∫ t in (-ε)..ε, ‖KcThm16Perron.perronKernel α β t‖) +
      ∫ t in ε..T, ‖KcThm16Perron.perronKernel α β t‖ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _),
      intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
  linarith

/-- Count of integers `v ∈ [1, N-1]` with `|log(v/u)| < ε` (`0 < ε ≤ 1/2`). -/
lemma perron_near_card_le {N : ℕ} {u ε : ℝ} (hu : 0 < u) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    ((((Finset.Icc 1 (N - 1)).filter (fun v : ℕ => |Real.log ((v : ℝ) / u)| < ε)).card : ℕ) : ℝ) ≤
      3 * u * ε + 1 := by
  have hexp_lo : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have hexp_hi : Real.exp ε ≤ 1 + 2 * ε := by
    rw [show Real.exp ε = (Real.exp (-ε))⁻¹ by rw [Real.exp_neg, inv_inv]]
    have h1me : 0 < 1 - ε := by linarith
    have h1 : (Real.exp (-ε))⁻¹ ≤ (1 - ε)⁻¹ := inv_anti₀ h1me hexp_lo
    have h2 : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
      rw [inv_le_iff_one_le_mul₀' h1me]
      nlinarith
    exact h1.trans h2
  set v_lo : ℕ := ⌈u * (1 - ε)⌉₊ with hlo_def
  set v_hi : ℕ := ⌊u * (1 + 2 * ε)⌋₊ with hhi_def
  have hsub : (Finset.Icc 1 (N - 1)).filter (fun v : ℕ => |Real.log ((v : ℝ) / u)| < ε) ⊆
      Finset.Icc v_lo v_hi := by
    intro v hv
    obtain ⟨hvI, hlog⟩ := Finset.mem_filter.mp hv
    have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hvI).1
    have habs := abs_lt.mp hlog
    have h1 : Real.exp (-ε) < (v : ℝ) / u := by
      rw [← Real.exp_log (div_pos hvpos hu)]
      exact Real.exp_lt_exp.mpr habs.1
    have h2 : (v : ℝ) / u < Real.exp ε := by
      rw [← Real.exp_log (div_pos hvpos hu)]
      exact Real.exp_lt_exp.mpr habs.2
    have hv1 : u * (1 - ε) ≤ (v : ℝ) := by
      have := (lt_div_iff₀ hu).mp h1
      nlinarith
    have hv2 : (v : ℝ) ≤ u * (1 + 2 * ε) := by
      have := (div_lt_iff₀ hu).mp h2
      nlinarith
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hv1, Nat.le_floor hv2⟩
  have hcard : (((Finset.Icc 1 (N - 1)).filter
      (fun v : ℕ => |Real.log ((v : ℝ) / u)| < ε)).card : ℝ) ≤ ((Finset.Icc v_lo v_hi).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  rcases lt_or_ge v_hi v_lo with hlt | hle
  · rw [Finset.Icc_eq_empty (a := v_lo) (b := v_hi) (by omega), Finset.card_empty, Nat.cast_zero] at hcard
    exact hcard.trans (by positivity)
  · have hIc : ((Finset.Icc v_lo v_hi).card : ℝ) = (v_hi : ℝ) + 1 - (v_lo : ℝ) := by
      rw [Nat.card_Icc]
      have : (v_hi + 1 - v_lo : ℕ) + v_lo = v_hi + 1 := Nat.sub_add_cancel (by omega)
      have hR : ((v_hi + 1 - v_lo : ℕ) : ℝ) + (v_lo : ℝ) = (v_hi : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hhi_le : (v_hi : ℝ) ≤ u * (1 + 2 * ε) := Nat.floor_le (by positivity)
    have hlo_ge : u * (1 - ε) ≤ (v_lo : ℝ) := Nat.le_ceil _
    linarith

lemma cont_cpow_nat (y : ℕ) (hy : 1 ≤ y) : Continuous (fun t : ℝ => (y : ℂ) ^ (I * (t : ℂ))) := by
  apply Continuous.const_cpow (by fun_prop)
  left; exact_mod_cast (show y ≠ 0 by omega)

lemma natCast_half_ne {y u : ℕ} : ((y : ℝ)) ≠ (u : ℝ) - 1 / 2 := by
  intro h
  have h2 : (2 * y + 1 : ℝ) = 2 * u := by linarith
  have h3 : (2 * y + 1 : ℕ) = 2 * u := by exact_mod_cast h2
  omega

lemma natCast_add_half_ne {y u : ℕ} : ((y : ℝ)) ≠ (u : ℝ) + 1 / 2 := by
  intro h
  have h2 : (2 * y : ℝ) = 2 * u + 1 := by linarith
  have h3 : (2 * y : ℕ) = 2 * u + 1 := by exact_mod_cast h2
  omega

lemma norm_cpow_It {m : ℕ} (hm : 0 < m) (t : ℝ) : ‖(m : ℂ) ^ (I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hm]
  simp

lemma rough_iff {z : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    (m = 1 ∨ z < (m.minFac : ℝ)) ↔ ∀ p ∈ m.primeFactors, z < (p : ℝ) := by
  constructor
  · rintro (h | h)
    · omega
    · intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      have : m.minFac ≤ p := Nat.minFac_le_of_dvd hp'.two_le hd
      have : (m.minFac : ℝ) ≤ p := by exact_mod_cast this
      linarith
  · intro h
    right
    apply h
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩

lemma cpow_It_exp (p : ℕ) (hp : 0 < p) (t : ℝ) :
    Complex.exp ((Real.log (p : ℝ) : ℂ) * (t : ℂ) * Complex.I) = (p : ℂ) ^ (I * (t : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne')]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
  ring

set_option maxHeartbeats 800000 in
/-- Perron truncation error for a bilinear sum weighted by `Gext`, using the second and fourth
divisor moments. -/
theorem perron_error_sum_le {N k M₁ M₂ u₁ u₂ : ℕ} {lam : ℕ → ℝ} {C T K_int : ℝ}
    {α₀ β c : ℕ → ℂ}
    (hN : 16 ≤ N) (hu1 : 1 ≤ u₁) (hu12 : u₁ ≤ u₂) (hu2 : u₂ < N)
    (hT4 : 4 ≤ T) (hTN : T ≤ (N : ℝ))
    (hinvV : ‖(1 / (Vmass N k lam : ℂ))‖ ≤ (30 : ℝ) ^ k)
    (hα : ∀ m, ‖α₀ m‖ ≤ 1) (hβ : ∀ n, ‖β n‖ ≤ (Real.log (N : ℝ)) ^ C)
    (hc : ∀ q, ‖c q‖ ≤ 1)
    (hKint : ∫ t in (-T)..T, ‖KcThm16Perron.perronKernel ((u₁ : ℝ) - 1 / 2) ((u₂ : ℝ) + 1 / 2) t‖ ≤ K_int)
    (hKint0 : 0 ≤ K_int) :
    let α_p : ℝ := (u₁ : ℝ) - 1 / 2
    let β_p : ℝ := (u₂ : ℝ) + 1 / 2
    let Iy : ℕ → ℂ := fun v => ∫ t in (-T)..T,
      KcThm16Perron.perronKernel α_p β_p t * ((v : ℝ) : ℂ) ^ (I * (t : ℂ))
    ‖∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
        α₀ m * β n * Gext N k lam c ((N : ℤ) - (m : ℤ) * (n : ℤ)) *
          (Iy (m * n) - (if u₁ ≤ m * n ∧ m * n ≤ u₂ then (1 : ℂ) else 0))‖ ≤
      (30 : ℝ) ^ k * (Real.log (N : ℝ)) ^ C * (N : ℝ) *
        (512 * (K_int + 1) * (Real.log (N : ℝ)) ^ ((15 : ℝ) / 2) * T ^ (-(1 : ℝ) / 4) +
          8 * (Real.log (N : ℝ)) ^ 3 * T ^ (-(1 : ℝ) / 2)) := by
  dsimp only
  set α_p : ℝ := (u₁ : ℝ) - 1 / 2 with hαdef
  set β_p : ℝ := (u₂ : ℝ) + 1 / 2 with hβdef
  set Iy : ℕ → ℂ := fun v => ∫ t in (-T)..T,
    KcThm16Perron.perronKernel α_p β_p t * ((v : ℝ) : ℂ) ^ (I * (t : ℂ))
  set L : ℝ := Real.log (N : ℝ) with hLdef
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL1 : 1 ≤ L := by
    have h16 : Real.exp 1 ≤ (N : ℝ) := by
      have : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hNpos).mpr h16
  have hL0 : 0 < L := by linarith
  have hLC0 : 0 ≤ L ^ C := Real.rpow_nonneg hL0.le C
  have hαp : 0 < α_p := by
    have : (1 : ℝ) ≤ u₁ := by exact_mod_cast hu1
    linarith
  have hαβ : α_p ≤ β_p := by
    have : (u₁ : ℝ) ≤ u₂ := by exact_mod_cast hu12
    linarith
  have hαN : α_p ≤ (N : ℝ) := by
    have : (u₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show u₁ ≤ N by omega)
    linarith
  have hβN : β_p ≤ (N : ℝ) := by
    have : ((u₂ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show u₂ + 1 ≤ N by omega)
    push_cast at this
    linarith
  have hT0 : 0 < T := by linarith
  -- Step 1: Bound double sum by fiberwise divisor sum over v ∈ Icc 1 (N - 1)
  set Δ : ℕ → ℝ := fun v => ‖Iy v - (if u₁ ≤ v ∧ v ≤ u₂ then (1 : ℂ) else 0)‖ with hΔdef
  have hG_bd : ∀ v ∈ Finset.Icc 1 (N - 1),
      ‖Gext N k lam c ((N : ℤ) - (v : ℤ))‖ ≤ (30 : ℝ) ^ k * ((N - v).divisors.card : ℝ) := by
    intro v hv
    have hvI := Finset.mem_Icc.mp hv
    have hpos : (0 : ℤ) < (N : ℤ) - (v : ℤ) := by omega
    have htoNat : ((N : ℤ) - (v : ℤ)).toNat = N - v := by omega
    unfold Gext
    rw [ite_eq_left hpos, htoNat, norm_mul]
    have hsub : (Finset.Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ N - v) ⊆ (N - v).divisors := by
      intro a ha
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha).2.2, by omega⟩
    have hsum : ‖∑ a ∈ (Finset.Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ N - v),
        c ((N - v) / a)‖ ≤ ((N - v).divisors.card : ℝ) := by
      calc _ ≤ ∑ a ∈ (Finset.Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ N - v), (1 : ℝ) :=
            le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun a _ => hc _)
        _ = (((Finset.Icc 1 N).filter (fun a => InA N k lam a ∧ a ∣ N - v)).card : ℝ) := by simp
        _ ≤ ((N - v).divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    exact mul_le_mul hinvV hsum (norm_nonneg _) (by positivity)
  have hfib : ‖∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
        α₀ m * β n * Gext N k lam c ((N : ℤ) - (m : ℤ) * (n : ℤ)) *
          (Iy (m * n) - (if u₁ ≤ m * n ∧ m * n ≤ u₂ then (1 : ℂ) else 0))‖ ≤
      (30 : ℝ) ^ k * L ^ C * ∑ v ∈ Finset.Icc 1 (N - 1),
        (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) * Δ v := by
    let P := (Finset.Icc (M₁ + 1) (2 * M₁) ×ˢ Finset.Icc (M₂ + 1) (2 * M₂)).filter
      (fun p => p.1 * p.2 < N)
    have hprod : ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
          α₀ m * β n * Gext N k lam c ((N : ℤ) - (m : ℤ) * (n : ℤ)) *
            (Iy (m * n) - (if u₁ ≤ m * n ∧ m * n ≤ u₂ then (1 : ℂ) else 0)) =
        ∑ p ∈ P, α₀ p.1 * β p.2 * Gext N k lam c ((N : ℤ) - (p.1 : ℤ) * (p.2 : ℤ)) *
          (Iy (p.1 * p.2) - (if u₁ ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ then (1 : ℂ) else 0)) := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnp => ?_
      have hge : N ≤ p.1 * p.2 := Nat.le_of_not_lt fun h => hnp (Finset.mem_filter.mpr ⟨hp, h⟩)
      have hG0 : Gext N k lam c ((N : ℤ) - (p.1 : ℤ) * (p.2 : ℤ)) = 0 := by
        unfold Gext
        rw [ite_eq_right (by omega)]
      rw [hG0, mul_zero, zero_mul]
    rw [hprod]
    have hmaps : ∀ p ∈ P, p.1 * p.2 ∈ Finset.Icc 1 (N - 1) := by
      intro p hp
      obtain ⟨hpr, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hm, hn⟩ := Finset.mem_product.mp hpr
      have hm1 : 1 ≤ p.1 := by have := (Finset.mem_Icc.mp hm).1; omega
      have hn1 : 1 ≤ p.2 := by have := (Finset.mem_Icc.mp hn).1; omega
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hn1, by omega⟩
    calc ‖∑ p ∈ P, _‖
        ≤ ∑ p ∈ P, ‖α₀ p.1 * β p.2 * Gext N k lam c ((N : ℤ) - (p.1 : ℤ) * (p.2 : ℤ)) *
            (Iy (p.1 * p.2) - (if u₁ ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ then (1 : ℂ) else 0))‖ :=
          norm_sum_le _ _
      _ = ∑ v ∈ Finset.Icc 1 (N - 1), ∑ p ∈ P.filter (fun p => p.1 * p.2 = v),
            ‖α₀ p.1 * β p.2 * Gext N k lam c ((N : ℤ) - (p.1 : ℤ) * (p.2 : ℤ)) *
              (Iy (p.1 * p.2) - (if u₁ ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ then (1 : ℂ) else 0))‖ :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ v ∈ Finset.Icc 1 (N - 1),
            (30 : ℝ) ^ k * L ^ C * ((v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) * Δ v) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv).1
          have hcard_fib : ((P.filter (fun p => p.1 * p.2 = v)).card : ℝ) ≤ (v.divisors.card : ℝ) := by
            have hinj : Finset.card (P.filter (fun p => p.1 * p.2 = v)) ≤ v.divisors.card := by
              refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
              · intro p hp
                have hmul := (Finset.mem_filter.mp hp).2
                exact Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩
              · intro p₁ hp₁ p₂ hp₂ hf
                have hm1 := (Finset.mem_filter.mp hp₁).2
                have hm2 := (Finset.mem_filter.mp hp₂).2
                have hp1pos : 0 < p₁.1 := by
                  rcases Nat.eq_zero_or_pos p₁.1 with h0 | h0
                  · rw [h0, zero_mul] at hm1; omega
                  · exact h0
                have h2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp1pos (by rw [hm1, ← hm2, hf])
                exact Prod.ext hf h2
            exact_mod_cast hinj
          have hpt : ∀ p ∈ P.filter (fun p => p.1 * p.2 = v),
              ‖α₀ p.1 * β p.2 * Gext N k lam c ((N : ℤ) - (p.1 : ℤ) * (p.2 : ℤ)) *
                (Iy (p.1 * p.2) - (if u₁ ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u₂ then (1 : ℂ) else 0))‖ ≤
                (30 : ℝ) ^ k * L ^ C * (((N - v).divisors.card : ℝ) * Δ v) := by
            intro p hp
            have hmul : p.1 * p.2 = v := (Finset.mem_filter.mp hp).2
            have hmulZ : (p.1 : ℤ) * (p.2 : ℤ) = (v : ℤ) := by exact_mod_cast hmul
            rw [hmul, hmulZ, norm_mul, norm_mul, norm_mul]
            have h1 := hα p.1
            have h2 := hβ p.2
            have h3 := hG_bd v hv
            have h4 : ‖α₀ p.1‖ * ‖β p.2‖ ≤ L ^ C := by nlinarith [norm_nonneg (β p.2)]
            have h5 : ‖α₀ p.1‖ * ‖β p.2‖ * ‖Gext N k lam c ((N : ℤ) - (v : ℤ))‖ ≤
                (30 : ℝ) ^ k * L ^ C * ((N - v).divisors.card : ℝ) := by
              calc _ ≤ L ^ C * ((30 : ℝ) ^ k * ((N - v).divisors.card : ℝ)) :=
                    mul_le_mul h4 h3 (norm_nonneg _) hLC0
                _ = _ := by ring
            calc _ ≤ ((30 : ℝ) ^ k * L ^ C * ((N - v).divisors.card : ℝ)) * Δ v :=
                  mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
              _ = _ := by ring
          calc ∑ p ∈ P.filter (fun p => p.1 * p.2 = v), _
              ≤ ∑ _p ∈ P.filter (fun p => p.1 * p.2 = v),
                  (30 : ℝ) ^ k * L ^ C * (((N - v).divisors.card : ℝ) * Δ v) :=
                Finset.sum_le_sum hpt
            _ = ((P.filter (fun p => p.1 * p.2 = v)).card : ℝ) *
                  ((30 : ℝ) ^ k * L ^ C * (((N - v).divisors.card : ℝ) * Δ v)) := by simp
            _ ≤ (v.divisors.card : ℝ) *
                  ((30 : ℝ) ^ k * L ^ C * (((N - v).divisors.card : ℝ) * Δ v)) :=
                mul_le_mul_of_nonneg_right hcard_fib (by positivity)
            _ = _ := by ring
      _ = _ := by rw [← Finset.mul_sum]
  -- Step 2: Split v into S_near and S_far
  set ε : ℝ := T ^ (-(1 : ℝ) / 2) with hεdef
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hT0 _
  have hε_le : ε ≤ 1 / 2 := by
    have h1 : (4 : ℝ) ^ (-(1 : ℝ) / 2) = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hεdef, ← h1]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hT4 (by norm_num)
  let nearP : ℕ → Prop := fun v =>
    |Real.log ((v : ℝ) / α_p)| < ε ∨ |Real.log ((v : ℝ) / β_p)| < ε
  set S_near := (Finset.Icc 1 (N - 1)).filter nearP with hSnear
  set S_far := (Finset.Icc 1 (N - 1)).filter (fun v => ¬ nearP v) with hSfar
  have hsplit_v : ∑ v ∈ Finset.Icc 1 (N - 1),
        (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) * Δ v =
      (∑ v ∈ S_near, (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) * Δ v) +
      (∑ v ∈ S_far, (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) * Δ v) :=
    (Finset.sum_filter_add_sum_filter_not _ nearP _).symm
  -- Step 3: Bijection v ↦ N - v on Icc 1 (N - 1)
  have hbij_symm : ∀ g : ℕ → ℝ, ∑ v ∈ Finset.Icc 1 (N - 1), g (N - v) =
      ∑ v ∈ Finset.Icc 1 (N - 1), g v := by
    intro g
    refine Finset.sum_bij (fun v _ => N - v) ?_ ?_ ?_ ?_
    · intro v hv; have := Finset.mem_Icc.mp hv; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have := Finset.mem_Icc.mp hv₁; have := Finset.mem_Icc.mp hv₂; omega
    · intro v hv; have := Finset.mem_Icc.mp hv
      exact ⟨N - v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  -- Step 4: Bound on S_far
  have hΔ_far : ∀ v ∈ S_far, Δ v ≤ ε := by
    intro v hv
    obtain ⟨hvI, hnot⟩ := Finset.mem_filter.mp hv
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hvI).1
    have hvpos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
    have hnot1 : ε ≤ |Real.log ((v : ℝ) / α_p)| := not_lt.mp fun h => hnot (Or.inl h)
    have hnot2 : ε ≤ |Real.log ((v : ℝ) / β_p)| := not_lt.mp fun h => hnot (Or.inr h)
    have hP := KcThm16Perron.perron_truncated_indicator hαp hαβ hvpos
      natCast_half_ne natCast_add_half_ne hT0
    have hiff : (α_p < (v : ℝ) ∧ (v : ℝ) < β_p) ↔ (u₁ ≤ v ∧ v ≤ u₂) := by
      rw [hαdef, hβdef]
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · by_contra hc; have : (v : ℝ) + 1 ≤ u₁ := by exact_mod_cast (show v + 1 ≤ u₁ by omega)
          linarith
        · by_contra hc; have : (u₂ : ℝ) + 1 ≤ v := by exact_mod_cast (show u₂ + 1 ≤ v by omega)
          linarith
      · rintro ⟨h1, h2⟩
        have e1 : (u₁ : ℝ) ≤ v := by exact_mod_cast h1
        have e2 : (v : ℝ) ≤ u₂ := by exact_mod_cast h2
        constructor <;> linarith
    have hind : (if α_p < (v : ℝ) ∧ (v : ℝ) < β_p then (1 : ℂ) else 0) =
        (if u₁ ≤ v ∧ v ≤ u₂ then (1 : ℂ) else 0) := by simp only [hiff]
    rw [hind] at hP
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hTε : T * ε = ε⁻¹ := by
      calc T * ε = T ^ (1 : ℝ) * T ^ (-(1 : ℝ) / 2) := by rw [hεdef, Real.rpow_one]
        _ = T ^ ((1 : ℝ) + -(1 : ℝ) / 2) := (Real.rpow_add hT0 _ _).symm
        _ = T ^ (-(-(1 : ℝ) / 2)) := by norm_num
        _ = ε⁻¹ := by rw [hεdef, Real.rpow_neg hT0.le]
    have hb1 : 1 / (Real.pi * T * |Real.log ((v : ℝ) / α_p)|) ≤ ε / Real.pi := by
      calc 1 / (Real.pi * T * |Real.log ((v : ℝ) / α_p)|)
          ≤ 1 / (Real.pi * T * ε) := by
            apply one_div_le_one_div_of_le (by positivity)
            exact mul_le_mul_of_nonneg_left hnot1 (by positivity)
        _ = 1 / (Real.pi * ε⁻¹) := by rw [mul_assoc, hTε]
        _ = ε / Real.pi := by field_simp
    have hb2 : 1 / (Real.pi * T * |Real.log ((v : ℝ) / β_p)|) ≤ ε / Real.pi := by
      calc 1 / (Real.pi * T * |Real.log ((v : ℝ) / β_p)|)
          ≤ 1 / (Real.pi * T * ε) := by
            apply one_div_le_one_div_of_le (by positivity)
            exact mul_le_mul_of_nonneg_left hnot2 (by positivity)
        _ = 1 / (Real.pi * ε⁻¹) := by rw [mul_assoc, hTε]
        _ = ε / Real.pi := by field_simp
    have h2pi : 2 * (ε / Real.pi) ≤ ε := by
      rw [show 2 * (ε / Real.pi) = ε * (2 / Real.pi) by ring]
      have : 2 / Real.pi ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    exact hP.trans (by linarith)
  have htau2_bd : ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 2 ≤ 8 * (N : ℝ) * L ^ 3 := by
    calc ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 2
        ≤ ∑ v ∈ Finset.Icc 1 N, (v.divisors.card : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le N 1))
            fun _ _ _ => sq_nonneg _
      _ ≤ (N : ℝ) * (1 + L) ^ 3 := sum_divisors_sq_le N (by omega)
      _ ≤ (N : ℝ) * (2 * L) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith : 1 + L ≤ 2 * L) 3)
            hNpos.le
      _ = 8 * (N : ℝ) * L ^ 3 := by ring
  have hfar_bd : ∑ v ∈ S_far, (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) * Δ v ≤
      8 * (N : ℝ) * L ^ 3 * ε := by
    have h1 : ∑ v ∈ S_far, (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) * Δ v ≤
        (∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ)) * ε := by
      rw [Finset.sum_mul]
      calc _ ≤ ∑ v ∈ S_far, (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) * ε :=
            Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hΔ_far v hv) (by positivity)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
    have hamgm : ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) ≤
        ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 2 := by
      have h2 := Finset.sum_le_sum (s := Finset.Icc 1 (N - 1)) fun v _ =>
        show (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) ≤
          ((v.divisors.card : ℝ) ^ 2 + ((N - v).divisors.card : ℝ) ^ 2) / 2 by
          nlinarith [sq_nonneg ((v.divisors.card : ℝ) - ((N - v).divisors.card : ℝ))]
      rw [← Finset.sum_div, Finset.sum_add_distrib,
        hbij_symm (fun v => (v.divisors.card : ℝ) ^ 2)] at h2
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (hamgm.trans htau2_bd) hε0.le)
  -- Step 5: Bound on S_near
  have hΔ_any : ∀ v : ℕ, 1 ≤ v → Δ v ≤ K_int + 1 := by
    intro v hv
    have hIy : ‖Iy v‖ ≤ K_int := by
      have h1 : ‖Iy v‖ ≤ ∫ t in (-T)..T, ‖KcThm16Perron.perronKernel α_p β_p t *
          ((v : ℝ) : ℂ) ^ (I * (t : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
      have h2 : (fun t : ℝ => ‖KcThm16Perron.perronKernel α_p β_p t *
          ((v : ℝ) : ℂ) ^ (I * (t : ℂ))‖) =
          fun t : ℝ => ‖KcThm16Perron.perronKernel α_p β_p t‖ := by
        ext t
        rw [norm_mul, Complex.ofReal_natCast, norm_cpow_It (by omega) t, mul_one]
      rw [h2] at h1
      exact h1.trans hKint
    have hind : ‖(if u₁ ≤ v ∧ v ≤ u₂ then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    exact (norm_sub_le _ _).trans (by linarith)
  have hSnear_card : (S_near.card : ℝ) ≤ 8 * (N : ℝ) * ε := by
    have hunion : S_near ⊆
        (Finset.Icc 1 (N - 1)).filter (fun v : ℕ => |Real.log ((v : ℝ) / α_p)| < ε) ∪
        (Finset.Icc 1 (N - 1)).filter (fun v : ℕ => |Real.log ((v : ℝ) / β_p)| < ε) := by
      intro v hv
      obtain ⟨hvI, h1 | h2⟩ := Finset.mem_filter.mp hv
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvI, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvI, h2⟩)
    have hc1 := perron_near_card_le (N := N) hαp hε0 hε_le
    have hc2 := perron_near_card_le (N := N) (lt_of_lt_of_le hαp hαβ) hε0 hε_le
    have hcard_u : (S_near.card : ℝ) ≤
        (((Finset.Icc 1 (N - 1)).filter (fun v : ℕ => |Real.log ((v : ℝ) / α_p)| < ε)).card : ℝ) +
        (((Finset.Icc 1 (N - 1)).filter (fun v : ℕ => |Real.log ((v : ℝ) / β_p)| < ε)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
    have hNε : (1 : ℝ) ≤ (N : ℝ) * ε := by
      have h1 : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ ε :=
        Real.rpow_le_rpow_of_nonpos hT0 hTN (by norm_num)
      have h2 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
      have h3 : (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
        calc (N : ℝ) ^ ((1 : ℝ) / 2)
            = (N : ℝ) ^ ((1 : ℝ) + -(1 : ℝ) / 2) := by norm_num
          _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_add hNpos _ _
          _ = (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]
      calc (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := h2
        _ = (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 2) := h3
        _ ≤ (N : ℝ) * ε := mul_le_mul_of_nonneg_left h1 hNpos.le
    nlinarith only [hc1, hc2, hcard_u, hαN, hβN, hNε, hε0]
  have htau4_bd : ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 4 ≤
      (2 : ℝ) ^ 15 * (N : ℝ) * L ^ 15 := by
    calc ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 4
        ≤ ∑ v ∈ Finset.Icc 1 N, (v.divisors.card : ℝ) ^ 4 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le N 1))
            fun _ _ _ => by positivity
      _ ≤ (N : ℝ) * (1 + L) ^ 15 := sum_divisors_pow_four_le N (by omega)
      _ ≤ (N : ℝ) * (2 * L) ^ 15 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith : 1 + L ≤ 2 * L) 15)
            hNpos.le
      _ = (2 : ℝ) ^ 15 * (N : ℝ) * L ^ 15 := by ring
  have hnear_sum : ∑ v ∈ S_near, (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) ≤
      512 * (N : ℝ) * L ^ ((15 : ℝ) / 2) * T ^ (-(1 : ℝ) / 4) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := S_near)
      (f := fun v => (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ))
    have h4 : ∑ v ∈ S_near, ((v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ)) ^ 2 ≤
        ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 4 := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset nearP (Finset.Icc 1 (N - 1)))
        (f := fun v => ((v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ)) ^ 2)
        fun _ _ _ => sq_nonneg _
      have hamgm : ∑ v ∈ Finset.Icc 1 (N - 1),
          ((v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ)) ^ 2 ≤
          ∑ v ∈ Finset.Icc 1 (N - 1), (v.divisors.card : ℝ) ^ 4 := by
        have h2 := Finset.sum_le_sum (s := Finset.Icc 1 (N - 1)) fun v _ =>
          show ((v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ)) ^ 2 ≤
            ((v.divisors.card : ℝ) ^ 4 + ((N - v).divisors.card : ℝ) ^ 4) / 2 by
            nlinarith [sq_nonneg ((v.divisors.card : ℝ) ^ 2 - ((N - v).divisors.card : ℝ) ^ 2)]
        rw [← Finset.sum_div, Finset.sum_add_distrib,
          hbij_symm (fun v => (v.divisors.card : ℝ) ^ 4)] at h2
        linarith
      exact hsub.trans hamgm
    have hsq : (∑ v ∈ S_near, (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ)) ^ 2 ≤
        (512 * (N : ℝ) * L ^ ((15 : ℝ) / 2) * T ^ (-(1 : ℝ) / 4)) ^ 2 := by
      have hL15 : (L ^ ((15 : ℝ) / 2)) ^ 2 = L ^ 15 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
      have hT14 : (T ^ (-(1 : ℝ) / 4)) ^ 2 = ε := by
        rw [hεdef, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
      calc _ ≤ (S_near.card : ℝ) * ∑ v ∈ S_near,
              ((v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ)) ^ 2 := hcs
        _ ≤ (8 * (N : ℝ) * ε) * ((2 : ℝ) ^ 15 * (N : ℝ) * L ^ 15) :=
            mul_le_mul hSnear_card (h4.trans htau4_bd)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (512 * (N : ℝ) * L ^ ((15 : ℝ) / 2) * T ^ (-(1 : ℝ) / 4)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, hL15, hT14]; norm_num; ring
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
      (by positivity) two_ne_zero).mp hsq
  have hnear_bd : ∑ v ∈ S_near, (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) * Δ v ≤
      512 * (K_int + 1) * (N : ℝ) * L ^ ((15 : ℝ) / 2) * T ^ (-(1 : ℝ) / 4) := by
    calc _ ≤ ∑ v ∈ S_near, (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ) * (K_int + 1) :=
          Finset.sum_le_sum fun v hv =>
            mul_le_mul_of_nonneg_left (hΔ_any v (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1)
              (by positivity)
      _ = (∑ v ∈ S_near, (v.divisors.card : ℝ) * ((N - v).divisors.card : ℝ)) * (K_int + 1) := by
          rw [Finset.sum_mul]
      _ ≤ (512 * (N : ℝ) * L ^ ((15 : ℝ) / 2) * T ^ (-(1 : ℝ) / 4)) * (K_int + 1) :=
          mul_le_mul_of_nonneg_right hnear_sum (by linarith)
      _ = _ := by ring
  refine hfib.trans ?_
  rw [hsplit_v]
  calc (30 : ℝ) ^ k * L ^ C * ((∑ v ∈ S_near, _) + (∑ v ∈ S_far, _))
      ≤ (30 : ℝ) ^ k * L ^ C *
          (512 * (K_int + 1) * (N : ℝ) * L ^ ((15 : ℝ) / 2) * T ^ (-(1 : ℝ) / 4) +
            8 * (N : ℝ) * L ^ 3 * ε) :=
        mul_le_mul_of_nonneg_left (add_le_add hnear_bd hfar_bd) (by positivity)
    _ = _ := by rw [hεdef]; ring

/-! ### Section 5: Discharging `HypP` and `CondM` directly from `GRHHyp` and `q7f (1/2)` -/

/-- Discharges `HypP N A₀ A₁ lam₁` directly from `hGRH : GRHHyp` using `Inputs.HypP`. -/
theorem hypP_of_grh (hGRH : GRHHyp) (A₀ A₁ θ₂ : ℝ)
    (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hθ₂' : θ₂ < 1 / 2) :
    ∃ N_P : ℕ, ∀ N : ℕ, N_P ≤ N → 3 ≤ N →
      ∀ lam₁ : ℝ, 6 * (A₁ + 4) * Real.log (Real.log (N : ℝ)) ≤ lam₁ →
        lam₁ ≤ (Real.log (N : ℝ)) ^ θ₂ → HypP N A₀ A₁ lam₁ := by
  have hGRH' : Goldbach.GRH := hGRH
  obtain ⟨C, hC, hb⟩ := KcThm16CharSums.prime_interval_twist hGRH'
  set K : ℝ := A₀ + 4 with hKdef
  set D : ℝ := 4 * C * K ^ 2 with hDdef
  have hK : 0 < K := by rw [hKdef]; linarith
  have hD : 0 ≤ D := by rw [hDdef]; positivity
  have he : ∀ᶠ N : ℕ in atTop, max 5 (Real.sqrt D) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp he
  refine ⟨N₀, fun N hN hN3 lam₁ hlamlo hlamhi κ hκ hκhi _ χ hχ t ht P₀ hPlo hPhi u v hPu hvP => ?_⟩
  have hL5 : 5 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans (hN₀ N hN)
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hP0 : 0 ≤ P₀ := le_trans (by positivity) hPlo
  rcases lt_or_ge v u with hvu | huv
  · rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty, norm_zero]
    positivity
  have hsD : Real.sqrt D ≤ Real.log (N : ℝ) := (le_max_right _ _).trans (hN₀ N hN)
  have hconst : 4 * C * K ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by
    have hh := Real.sq_sqrt hD
    dsimp [D] at hsD hh
    nlinarith [Real.sqrt_nonneg (4 * C * K ^ 2)]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hkreal : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hlamlo' : (A₁ + 4) / (1 - max ((1 + (1 / 2 : ℝ)) / 2) (5 / 6)) *
      Real.log (Real.log (N : ℝ)) ≤ lam₁ := by
    have hsimp : (A₁ + 4) / (1 - max ((1 + (1 / 2 : ℝ)) / 2) (5 / 6)) = 6 * (A₁ + 4) := by
      have hm : max ((1 + (1 / 2 : ℝ)) / 2) (5 / 6) = 5 / 6 := max_eq_right (by norm_num)
      rw [hm]; ring
    rwa [hsimp]
  have hp := KcThm16CharFinal.parameter_bounds (β := (1 / 2 : ℝ)) (by norm_num) hA₀ hA₁ hθ₂' hL5
    hNpos rfl hlamlo' hlamhi hPlo hPhi hkreal hκhi
  have hell0 : 0 ≤ Real.log (6 * ((N * κ : ℕ) : ℝ) * P₀) := by
    simpa only [Nat.cast_mul] using hp.2.2.2.1
  have hell : Real.log (6 * ((N * κ : ℕ) : ℝ) * P₀) ≤ K * Real.log (N : ℝ) := by
    simpa only [Nat.cast_mul, K] using hp.2.2.2.2
  have hsum_eq : ∑ p ∈ (Finset.Icc u v).filter Nat.Prime,
        χ (p : ZMod (N * κ)) * ((p : ℂ) ^ (Complex.I * (t : ℂ))) =
      ∑ p ∈ (Finset.Icc u v).filter Nat.Prime,
        χ (p : ZMod (N * κ)) * Complex.exp ((Real.log (p : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [cpow_It_exp p (Finset.mem_filter.mp hp).2.pos t]
  rw [hsum_eq]
  exact (hb (N * κ) χ hχ P₀ hp.2.1 u v huv hPu hvP.le t).trans
    (KcThm16CharFinal.scalar_bound hC hK hL5 hA₁ hconst hp.1 hell0 hell (abs_nonneg t) ht)

/-- Discharges `CondM` for the twisted rough Möbius sequence directly from
`hQ7f : GoldbachQuasiRh.q7f (1 / 2 : ℝ)` using `Inputs.CondM` and `Inputs.RoughMoebius`. -/
theorem condM_of_q7f (hQ7f : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    (δ C₀ A₀ A₁ ζ : ℝ) (hδ : 0 < δ) (hC₀ : 0 < C₀) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ N_M : ℕ, ∀ N : ℕ, N_M ≤ N → 3 ≤ N →
      let L := Real.log (N : ℝ)
      let z := Real.exp (L ^ ζ)
      ∀ M₁ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (M₁ : ℝ) ≤ (N : ℝ) →
        ∀ a₁ b₁ : ℕ, M₁ + 1 ≤ a₁ → b₁ ≤ 2 * M₁ →
          ∀ t_twist : ℝ, |t_twist| ≤ (N : ℝ) ^ C₀ →
            CondM N A₀ A₁ M₁ (fun m =>
              (if m ∈ Finset.Icc a₁ b₁ ∧ Nat.Coprime m N ∧
                  ∀ p ∈ m.primeFactors, z < (p : ℝ)
               then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
                (m : ℂ) ^ (Complex.I * (t_twist : ℂ))) := by
  set eps : ℝ := min (1 / 16) (δ / (16 * (3 + C₀))) with heps_def
  have heps : 0 < eps := lt_min (by norm_num) (by positivity)
  have heps1 : eps ≤ 1 / 16 := min_le_left _ _
  have heps2 : eps * (3 + C₀) ≤ δ / 16 := by
    have h : eps ≤ δ / (16 * (3 + C₀)) := min_le_right _ _
    have h3 : 0 < 3 + C₀ := by linarith
    calc eps * (3 + C₀) ≤ δ / (16 * (3 + C₀)) * (3 + C₀) := mul_le_mul_of_nonneg_right h h3.le
      _ = δ / 16 := by field_simp
  obtain ⟨C, hC1, hdec⟩ := KcThm16RM.cm_qdp (Θ := (1 / 2 : ℝ)) (eps := eps)
    (by norm_num) (by norm_num) hQ7f heps
  obtain ⟨K, hK, hrk⟩ := KcThm16RM.cm_rankin
  have hC0 : 0 < C := by linarith
  have hev := (KcThm16Lem25.ev_exp_logpow_ge ζ 8 hζ0).and
    ((KcThm16Lem25.ev_logpow_le A₀ 1 1 one_pos one_pos).and
    ((KcThm16Lem25.ev_logpow_le A₁ C₀ 1 hC₀ one_pos).and
    ((KcThm16Lem25.ev_rpow_ge C₀ 2 hC₀).and
    ((KcThm16Lem25.ev_rpow_ge (δ / 16) 2 (by positivity)).and
    ((KcThm16Lem25.ev_logpow_le A₁ (δ / 16) (1 / (8 * C)) (by positivity) (by positivity)).and
    ((KcThm16Lem25.ev_tail (6 + A₁) (δ / 16) (1 / (16 * K)) ζ (by positivity) (by positivity) hζ1).and
     (KcThm16Lem25.ev_log_ge 1)))))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨N₀, ?_⟩
  intro N hN hN3 L z M₁ hM₁lo hM₁hi a₁ b₁ ha₁ hb₁ t_twist htw q _ ξ hqL t ht u v hu hv
  obtain ⟨hz8, hA₀N, hA₁N, h2C₀, h2δ, hmainN, htailN, hL1⟩ := hN₀ N hN
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have : NeZero N := ⟨by omega⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  have hM0 : (0 : ℝ) < (M₁ : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hM₁lo
  have hB0 : 0 ≤ (M₁ : ℝ) * L ^ (-A₁) := mul_nonneg hM0.le (Real.rpow_nonneg hL0.le _)
  set a : ℕ := max (u + 1) a₁ with hadef
  set b : ℕ := min v b₁ with hbdef
  rcases lt_or_ge b a with hba | hab
  · have hzero : ∑ m ∈ Finset.Ioc u v,
        ((if m ∈ Finset.Icc a₁ b₁ ∧ Nat.Coprime m N ∧
            ∀ p ∈ m.primeFactors, z < (p : ℝ)
         then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
          (m : ℂ) ^ (Complex.I * (t_twist : ℂ))) *
        ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t : ℂ))) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmI := Finset.mem_Ioc.mp hm
      have hnot : ¬ (m ∈ Finset.Icc a₁ b₁ ∧ Nat.Coprime m N ∧
          ∀ p ∈ m.primeFactors, z < (p : ℝ)) := by
        rintro ⟨hI, _, _⟩
        have := Finset.mem_Icc.mp hI
        omega
      rw [ite_eq_right hnot, zero_mul, zero_mul, zero_mul]
    rw [hzero, norm_zero]
    exact hB0
  set Z : ℕ := ⌊z⌋₊ with hZdef
  have hZ8 : 8 ≤ Z := Nat.le_floor (show ((8 : ℕ) : ℝ) ≤ z by norm_num; exact hz8)
  set T : ℕ := ⌊(N : ℝ) ^ (δ / 16)⌋₊ with hTdef
  have hT1 : 1 ≤ T := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (δ / 16) by norm_num; linarith)
  let c_seq : ℕ → ℂ := fun n => (ξ (n : ZMod q) * if n.Coprime N then (1 : ℂ) else 0) *
      ((ArithmeticFunction.moebius n : ℤ) : ℂ) * GoldbachQuasiRh.q25 Z n *
        (n : ℂ) ^ (((t_twist + t : ℝ) : ℂ) * Complex.I)
  have hkey : ∀ X : ℕ, ⌊(N : ℝ) ^ δ⌋₊ ≤ X → (X : ℝ) ≤ 2 * (M₁ : ℝ) →
      ‖∑ n ∈ Finset.Icc 1 X, c_seq n‖ ≤ (M₁ : ℝ) * L ^ (-A₁) / 2 := by
    intro X hXlo hXhi
    have hNδ1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1 hδ.le
    have hX1 : 1 ≤ X := le_trans (Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ δ by norm_num; exact hNδ1)) hXlo
    have hTX : T ≤ X :=
      le_trans (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))) hXlo
    have hR := hrk Z T X hZ8 hT1
    have hb := hdec q N X Z T hX1 hT1 hTX ξ (t_twist + t) _ hR
    have hq0a : GoldbachQuasiRh.q0a (1 / 2) = 3 / 4 := by unfold GoldbachQuasiRh.q0a; norm_num
    rw [hq0a] at hb
    have hQ : (q : ℝ) * (N : ℝ) * (2 + |t_twist + t|) ≤ (N : ℝ) ^ (3 + C₀) := by
      have hqN : (q : ℝ) ≤ (N : ℝ) := by
        calc (q : ℝ) ≤ L ^ A₀ := hqL
          _ ≤ 1 * (N : ℝ) ^ (1 : ℝ) := hA₀N
          _ = (N : ℝ) := by rw [one_mul, Real.rpow_one]
      have hτb : |t_twist + t| ≤ 2 * (N : ℝ) ^ C₀ := by
        have h1 : |t_twist + t| ≤ |t_twist| + |t| := abs_add_le t_twist t
        have h2 : |t| ≤ (N : ℝ) ^ C₀ := by
          calc |t| ≤ L ^ A₁ := ht
            _ ≤ 1 * (N : ℝ) ^ C₀ := hA₁N
            _ = _ := one_mul _
        linarith
      have h2τ : 2 + |t_twist + t| ≤ 3 * (N : ℝ) ^ C₀ := by linarith
      have hsplit : (N : ℝ) ^ (3 + C₀) = (N : ℝ) ^ 3 * (N : ℝ) ^ C₀ := by
        rw [Real.rpow_add hN0]; norm_num
      rw [hsplit]
      have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      have hNC : 0 ≤ (N : ℝ) ^ C₀ := Real.rpow_nonneg hN0.le _
      calc (q : ℝ) * (N : ℝ) * (2 + |t_twist + t|) ≤ (N : ℝ) * (N : ℝ) * (3 * (N : ℝ) ^ C₀) := by gcongr
        _ ≤ (N : ℝ) * (N : ℝ) * ((N : ℝ) * (N : ℝ) ^ C₀) := by gcongr
        _ = (N : ℝ) ^ 3 * (N : ℝ) ^ C₀ := by ring
    have hmain := KcThm16Lem25.main_term C eps δ C₀ A₁ (N : ℝ) L (M₁ : ℝ)
      ((q : ℝ) * (N : ℝ) * (2 + |t_twist + t|)) (T : ℝ) (X : ℝ)
      hC0 heps heps1 heps2 hδ hC₀ hN1 hL0 (by positivity) hQ (Nat.cast_nonneg _)
      (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) hXhi hM₁lo hmainN
    have hZr8 : (8 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ8
    have hZz : (Z : ℝ) ≤ Real.exp (L ^ ζ) := Nat.floor_le hz0
    have hTr1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    have hTlog : δ / 16 * L - Real.log 2 ≤ Real.log (T : ℝ) := by
      have hTge : (N : ℝ) ^ (δ / 16) / 2 ≤ (T : ℝ) := by
        have := Nat.lt_floor_add_one ((N : ℝ) ^ (δ / 16))
        linarith
      have hlog := Real.log_le_log (by positivity) hTge
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hN0] at hlog
      exact hlog
    have htail := KcThm16Lem25.tail_term K δ ζ A₁ L (M₁ : ℝ) (X : ℝ) (Z : ℝ) (T : ℝ)
      hK hδ hζ0 hζ1 hL1 hZr8 hZz hTr1 hTlog (Nat.cast_nonneg _) hXhi hM0 htailN
    calc ‖∑ n ∈ Finset.Icc 1 X, c_seq n‖ ≤ _ := hb
      _ ≤ (M₁ : ℝ) * L ^ (-A₁) / 4 + (M₁ : ℝ) * L ^ (-A₁) / 4 := add_le_add hmain htail
      _ = (M₁ : ℝ) * L ^ (-A₁) / 2 := by ring
  have hM1_pos : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ (M₁ : ℝ) := le_trans (Real.one_le_rpow hN1 hδ.le) hM₁lo
    exact_mod_cast this
  have ha_gt : M₁ < a := by omega
  have ha1 : 1 ≤ a := by omega
  have hsum_eq : ∑ m ∈ Finset.Ioc u v,
        ((if m ∈ Finset.Icc a₁ b₁ ∧ Nat.Coprime m N ∧
            ∀ p ∈ m.primeFactors, z < (p : ℝ)
         then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
          (m : ℂ) ^ (Complex.I * (t_twist : ℂ))) *
        ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t : ℂ))) =
      ∑ n ∈ Finset.Icc a b, c_seq n := by
    have hsub : Finset.Icc a b ⊆ Finset.Ioc u v := by
      intro m hm
      have := Finset.mem_Icc.mp hm
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hmI := Finset.mem_Icc.mp hm
      have hm_in : m ∈ Finset.Icc a₁ b₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hcp : (m : ℂ) ^ (Complex.I * (t_twist : ℂ)) * (m : ℂ) ^ (Complex.I * (t : ℂ)) =
          (m : ℂ) ^ (((t_twist + t : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.cpow_add _ _ hm0]
        congr 1; push_cast; ring
      have hiff : (∀ p ∈ m.primeFactors, Z < p) ↔ (∀ p ∈ m.primeFactors, z < (p : ℝ)) := by
        constructor
        · intro h p hp; exact (Nat.floor_lt hz0).mp (h p hp)
        · intro h p hp; exact (Nat.floor_lt hz0).mpr (h p hp)
      simp only [c_seq, GoldbachQuasiRh.q25]
      by_cases hcop : m.Coprime N
      · by_cases hrough : ∀ p ∈ m.primeFactors, z < (p : ℝ)
        · rw [ite_eq_left ⟨hm_in, hcop, hrough⟩, ite_eq_left hcop, ite_eq_left (hiff.mpr hrough)]
          calc ((ArithmeticFunction.moebius m : ℤ) : ℂ) * (m : ℂ) ^ (Complex.I * (t_twist : ℂ)) *
                ξ (m : ZMod q) * (m : ℂ) ^ (Complex.I * (t : ℂ))
              = (ξ (m : ZMod q) * 1) * ((ArithmeticFunction.moebius m : ℤ) : ℂ) * 1 *
                ((m : ℂ) ^ (Complex.I * (t_twist : ℂ)) * (m : ℂ) ^ (Complex.I * (t : ℂ))) := by ring
            _ = _ := by rw [hcp]
        · rw [ite_eq_right (fun h => hrough h.2.2), ite_eq_left hcop,
            ite_eq_right (fun h => hrough (hiff.mp h))]
          ring
      · rw [ite_eq_right (fun h => hcop h.2.1), ite_eq_right hcop]
        ring
    · intro m hm hnot
      have hmI := Finset.mem_Ioc.mp hm
      have hnot_in : ¬ (m ∈ Finset.Icc a₁ b₁) := by
        intro hI
        have := Finset.mem_Icc.mp hI
        exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [ite_eq_right (fun h => hnot_in h.1), zero_mul, zero_mul, zero_mul]
  rw [hsum_eq, KcThm16Lem25.Icc_split c_seq a b ha1 (by omega)]
  have hfl : ⌊(N : ℝ) ^ δ⌋₊ ≤ a - 1 := by
    have h1 : (N : ℝ) ^ δ < (a : ℝ) := lt_of_le_of_lt hM₁lo (by exact_mod_cast ha_gt)
    have h2 : ⌊(N : ℝ) ^ δ⌋₊ < a := (Nat.floor_lt (by positivity)).mpr h1
    omega
  have hb_le : (b : ℝ) ≤ 2 * (M₁ : ℝ) := by
    have : b ≤ 2 * M₁ := le_trans (min_le_left _ _) hv
    exact_mod_cast this
  have ha_le : ((a - 1 : ℕ) : ℝ) ≤ 2 * (M₁ : ℝ) := by
    have : a - 1 ≤ 2 * M₁ := by omega
    exact_mod_cast this
  have h1 := hkey b (le_trans hfl (by omega)) hb_le
  have h2 := hkey (a - 1) hfl ha_le
  calc ‖∑ n ∈ Finset.Icc 1 b, c_seq n - ∑ n ∈ Finset.Icc 1 (a - 1), c_seq n‖
      ≤ ‖∑ n ∈ Finset.Icc 1 b, c_seq n‖ + ‖∑ n ∈ Finset.Icc 1 (a - 1), c_seq n‖ := norm_sub_le _ _
    _ ≤ (M₁ : ℝ) * L ^ (-A₁) / 2 + (M₁ : ℝ) * L ^ (-A₁) / 2 := add_le_add h1 h2
    _ = (M₁ : ℝ) * L ^ (-A₁) := by ring

end KcThm16.BilinearSharpAux

import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Defs
import Conjectures.Goldbach.KcTargetThm16Interval.Major
import Conjectures.Goldbach.KcTargetThm16Interval.BilinearSharp.Part1

/-!
# Sharp Bilinear Estimates (Proposition 10.3(i) and (ii))

Exports `KcThm16.prop103_i_of_34` (Proposition 10.3(i)) and `KcThm16.prop103_ii_of_34`
(Proposition 10.3(ii)) of Karalis-Cleveland (Zenodo v4), parameterized by
`h34 : KcThm16.Prop34SharpStmt`.
-/

noncomputable section

namespace KcThm16

open Finset Complex MeasureTheory Filter BilinearSharpAux
open scoped BigOperators Classical

set_option maxHeartbeats 1200000 in
/-- **Proposition 10.3(i)** (Karalis-Cleveland Zenodo v4), assembled from `Major.prop33_sharp`
and `h34 : Prop34SharpStmt`. -/
theorem prop103_i_of_34 (h34 : Prop34SharpStmt)
    (θ₂ ζ ι ϱ δ C E γ₀ : ℝ) (k : ℕ)
    (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hθ₂ζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hι : 0 < ι) (hϱ1 : θ₂ + ι < ϱ) (hϱ2 : ϱ < 1 - θ₂)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 0 < C) (hE : 0 < E) (hFpos : 0 < E + 4 * C - 2 * ζ) (hγ₀ : 1 ≤ γ₀)
    (hk : 1 ≤ k) (hk1 : 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ))
    (hk2 : (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ)) :
    ∃ A₀ A₁ B₀ K : ℝ, 0 < A₀ ∧ 0 < A₁ ∧ 2 ≤ B₀ ∧ γ₀ + 1 ≤ 3 * A₀ ∧ 0 < K ∧
      ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ lam : ℕ → ℝ, Family N k lam B₀ θ₂ →
          ∀ M₁ M₂ a b c₂ d₂ : ℕ, Ranges103 N δ γ₀ M₁ M₂ a b c₂ d₂ →
            ∀ α β : ℕ → ℂ, CoeffsRough N C ζ a b c₂ d₂ α β →
              CondM N A₀ A₁ M₁ α → HypP N A₀ A₁ (lam 1) →
              ∀ c : ℕ → ℂ, (∀ q, ‖c q‖ ≤ 1) →
                ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
                    α m * β n * Gext N k lam c ((N : ℤ) - (m : ℤ) * (n : ℤ))‖ ≤
                  K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
                    (Real.log (N : ℝ)) ^ (-E / 2) * varsigma N c := by
  obtain ⟨A₀, hA₀, hγA₀, B₁, h34b⟩ := h34 θ₂ ζ ι ϱ hθ₂ hθ₂' hθ₂ζ hζ1 hι hϱ1 hϱ2
    C E γ₀ hC hE hFpos hγ₀ k hk hk1 hk2 bump0 cutoff0 isBump_bump0 isCutoff_cutoff0
  obtain ⟨A₁, hA₁, h33a⟩ := KcThm16.prop33_sharp θ₂ ζ hθ₂ hθ₂' hθ₂ζ hζ1
    C E A₀ γ₀ hC hE hA₀ hγ₀ bump0 cutoff0 isBump_bump0 isCutoff_cutoff0
  set B₀ : ℝ := max (max 2 (A₁ + 2)) B₁ with hB₀def
  have hB₀2 : 2 ≤ B₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB₀A : A₁ + 2 ≤ B₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hB₀B : B₁ ≤ B₀ := le_max_right _ _
  obtain ⟨C3, hC3, N3, h33c⟩ := h33a k hk B₀ hB₀2 hB₀A δ hδ hδ'
  obtain ⟨C4, hC4, N4, h34c⟩ := h34b B₀ hB₀2 hB₀B δ hδ hδ'
  set Lthresh : ℝ := max (Real.exp 20) ((8 * (k : ℝ)) ^ 2 + 4) with hLthdef
  set N_big : ℕ := max 16 ⌈Real.exp Lthresh⌉₊ with hNbigdef
  refine ⟨A₀, A₁, B₀, (30 : ℝ) ^ k * Real.sqrt (C3 + C4) + 1,
    hA₀, hA₁, hB₀2, hγA₀, by positivity, max (max N3 N4) N_big,
    le_trans (le_max_left 16 _) (le_max_right _ _), ?_⟩
  intro N hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP c hc
  have hN3 : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN4 : N4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hNexp : ⌈Real.exp Lthresh⌉₊ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have : NeZero N := ⟨by omega⟩
  set L := Real.log (N : ℝ) with hLdef
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLge : Lthresh ≤ L := by
    have h1 : Real.exp Lthresh ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hNexp)
    rw [hLdef, ← Real.log_exp Lthresh]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hLexp20 : Real.exp 20 ≤ L := le_trans (le_max_left _ _) hLge
  have hLk : (8 * (k : ℝ)) ^ 2 + 4 ≤ L := le_trans (le_max_right _ _) hLge
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 20) hLexp20
  have hfl := MinRed.family_large hfam hB₀2 hθ₂' hLexp20
  have hVi := MinRed.Vi_bounds hfam (by linarith) (by omega) hfl.1 hfl.2.1 hfl.2.2
  have hVlow : ((1 : ℝ) / 30) ^ k ≤ Vmass N k lam := hVi.2.1
  have hVpos : 0 < Vmass N k lam := lt_of_lt_of_le (by positivity) hVlow
  have hinvV : ‖(1 / (Vmass N k lam : ℂ))‖ ≤ (30 : ℝ) ^ k := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hVpos.le, div_le_iff₀ hVpos]
    have h1 : (30 : ℝ) ^ k * ((1 : ℝ) / 30) ^ k = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 30) k]
  set J : ℕ := Nat.log 2 N + 1 with hJdef
  have hA : ∀ a', 1 ≤ a' → a' ≤ N → InA N k lam a' → 2 ≤ a' ∧ a' ≤ 2 ^ J := by
    intro a' ha1 haN hInA
    refine ⟨?_, le_trans haN (hJdef ▸ (Nat.lt_pow_succ_log_self (by norm_num) N).le)⟩
    by_contra hlt
    have ha'1 : a' = 1 := by omega
    have := hInA.2.1
    rw [ha'1, Nat.primeFactors_one, Finset.card_empty] at this
    omega
  rw [gext_decomp N k lam J (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β c hA]
  set S_scales := (Finset.range J).filter (fun j => (AY N k lam (2 ^ j)).Nonempty) with hSdef
  have hsum_act : ∑ j ∈ Finset.range J, ∑ q ∈ Finset.Icc 1 N,
        c q * SYZ N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ) =
      ∑ j ∈ S_scales, ∑ q ∈ Finset.Icc 1 N,
        c q * SYZ N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
    have hne : ¬ (AY N k lam (2 ^ j)).Nonempty := fun h =>
      hnot (Finset.mem_filter.mpr ⟨hj, h⟩)
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [SYZ_empty _ _ _ _ _ _ _ _ _ _ hne, mul_zero]
  rw [hsum_act]
  set M_sc : ℝ := Real.sqrt (C3 + C4) * (N : ℝ) * L ^ (-E / 2) * varsigma N c with hMscdef
  have hvs0 : 0 ≤ varsigma N c := varsigma_nonneg (by omega) c hc
  have hMsc0 : 0 ≤ M_sc := by rw [hMscdef]; positivity
  have hper : ∀ j ∈ S_scales, ‖∑ q ∈ Finset.Icc 1 N,
      c q * SYZ N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ ≤ M_sc := by
    intro j hj
    have hne : (AY N k lam (2 ^ j)).Nonempty := (Finset.mem_filter.mp hj).2
    have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hQ3 := h33c N hN3 lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP (2 ^ j) hY1 hne
    have hQ4 := h34c N hN4 lam hfam M₁ M₂ a b c₂ d₂ hran α β hco (2 ^ j) hY1 hne
    set Q := QpmY N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
    set Qm := QmajY N k lam bump0 cutoff0 A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
    have hQle : Q ≤ (C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) := by
      have h1 : Q ≤ ‖((Q : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self Q
      have h2 : ‖((Q : ℝ) : ℂ)‖ ≤ ‖((Q : ℝ) : ℂ) - Qm‖ + ‖Qm‖ := by
        simpa using norm_add_le (((Q : ℝ) : ℂ) - Qm) Qm
      have heq : (C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) =
          C4 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) +
          C3 * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E) := by ring
      linarith
    have hQlb := div_Y_ge_sqrt_N hfam (by linarith) hθ₂' hN16 hLk hY1 hne
    have hCS := cauchy_scale_varsigma N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β c
      hc (2 ^ j) hY1 hQlb
    have hLE : L ^ (-E) = (L ^ (-E / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; push_cast; ring
    have hsq : ‖∑ q ∈ Finset.Icc 1 N,
        c q * SYZ N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ ^ 2 ≤
        M_sc ^ 2 := by
      refine hCS.trans ?_
      have hYpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hCC : 0 ≤ C3 + C4 := by linarith
      have hXle : (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) := hran.2.2.2.1
      calc ((N : ℝ) / ((2 ^ j : ℕ) : ℝ)) * (varsigma N c) ^ 2 * Q
          ≤ ((N : ℝ) / ((2 ^ j : ℕ) : ℝ)) * (varsigma N c) ^ 2 *
              ((C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * ((2 ^ j : ℕ) : ℝ) * L ^ (-E)) :=
            mul_le_mul_of_nonneg_left hQle (by positivity)
        _ = (C3 + C4) * ((M₁ : ℝ) * (M₂ : ℝ)) * (N : ℝ) * L ^ (-E) * (varsigma N c) ^ 2 := by
            field_simp
        _ ≤ (C3 + C4) * (N : ℝ) * (N : ℝ) * L ^ (-E) * (varsigma N c) ^ 2 := by
            gcongr
        _ = M_sc ^ 2 := by
            rw [hMscdef, hLE, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCC]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hMsc0 two_ne_zero).mp hsq
  have hS_le : (S_scales.card : ℝ) ≤ (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 :=
    active_scales_card_le hfam (by linarith) (by omega) J
  have hsum_bd : ‖∑ j ∈ S_scales, ∑ q ∈ Finset.Icc 1 N,
      c q * SYZ N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ ≤
      ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * M_sc := by
    calc _ ≤ ∑ j ∈ S_scales, ‖∑ q ∈ Finset.Icc 1 N,
            c q * SYZ N k lam bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) (q : ℤ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ S_scales, M_sc := Finset.sum_le_sum hper
      _ = (S_scales.card : ℝ) * M_sc := by simp
      _ ≤ ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * M_sc :=
          mul_le_mul_of_nonneg_right hS_le hMsc0
  rw [norm_mul]
  calc ‖(1 / (Vmass N k lam : ℂ))‖ * ‖∑ j ∈ S_scales, _‖
      ≤ (30 : ℝ) ^ k * (((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * M_sc) :=
        mul_le_mul hinvV hsum_bd (norm_nonneg _) (by positivity)
    _ = ((30 : ℝ) ^ k * Real.sqrt (C3 + C4)) *
          ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * varsigma N c := by rw [hMscdef]; ring
    _ ≤ ((30 : ℝ) ^ k * Real.sqrt (C3 + C4) + 1) *
          ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * varsigma N c := by
        have hΛnn : 0 ≤ (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 := by
          have : 0 ≤ ∑ i : Fin k, lam ((i : ℕ) + 1) := Finset.sum_nonneg fun i _ =>
            le_trans (MinRed.lam_one_pos hfam (by linarith) (by omega)).le
              (MinRed.lam_one_le hfam (by linarith) (by omega) ((i : ℕ) + 1) (by omega) i.isLt)
          have : 0 < Real.log 2 := Real.log_pos (by norm_num)
          positivity
        have hfac : 0 ≤ ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
            L ^ (-E / 2) * varsigma N c := by positivity
        nlinarith

set_option maxHeartbeats 1600000 in
/-- **Proposition 10.3(ii)** (Karalis-Cleveland Zenodo v4), with the sharp error factor
`L^(-E/2) * (varsigma N c + L^(-1)) * log L` matching the proof on pp. 66 & 68. -/
theorem prop103_ii_of_34 (h34 : Prop34SharpStmt) (hGRH : GRHHyp)
    (hQ7f : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    (θ₂ ζ ι ϱ δ C E γ₀ : ℝ) (k : ℕ)
    (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hθ₂ζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hι : 0 < ι) (hϱ1 : θ₂ + ι < ϱ) (hϱ2 : ϱ < 1 - θ₂)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hC : 0 < C) (hE : 0 < E) (hFpos : 0 < E + 4 * C - 2 * ζ) (hγ₀ : 1 ≤ γ₀)
    (hk : 1 ≤ k) (hk1 : 2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ))
    (hk2 : (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ)) :
    ∃ B₀' K : ℝ, 2 ≤ B₀' ∧ 0 < K ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let L := Real.log (N : ℝ)
      let z := Real.exp (L ^ ζ)
      ∀ lam : ℕ → ℝ, Family N k lam B₀' θ₂ →
        ∀ M₁ M₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
          (N : ℝ) * L ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) →
          ∀ a₁ b₁ : ℕ, M₁ + 1 ≤ a₁ → b₁ ≤ 2 * M₁ →
            ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C) →
              (∀ n, ¬ (M₂ + 1 ≤ n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N ∧
                  ∀ p ∈ n.primeFactors, z < (p : ℝ)) → β n = 0) →
              ∀ u₁ u₂ : ℕ, 1 ≤ u₁ → u₂ < N →
                ∀ c : ℕ → ℂ, (∀ q, ‖c q‖ ≤ 1) →
                  let α₀ : ℕ → ℂ := fun m =>
                    if m ∈ Finset.Icc a₁ b₁ ∧ Nat.Coprime m N ∧
                        ∀ p ∈ m.primeFactors, z < (p : ℝ)
                    then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0
                  ‖∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
                      if u₁ ≤ m * n ∧ m * n ≤ u₂ then
                        α₀ m * β n * Gext N k lam c ((N : ℤ) - (m : ℤ) * (n : ℤ))
                      else 0‖ ≤
                    K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
                      L ^ (-E / 2) * (varsigma N c + L ^ (-1 : ℝ)) * Real.log L := by
  obtain ⟨A₀, A₁, B₀, K₁, hA₀, hA₁, hB₀2, _, hK₁, N₁, hN₁16, h103i⟩ :=
    prop103_i_of_34 h34 θ₂ ζ ι ϱ δ C E γ₀ k hθ₂ hθ₂' hθ₂ζ hζ1 hι hϱ1 hϱ2
      hδ hδ' hC hE hFpos hγ₀ hk hk1 hk2
  set B₀' : ℝ := max B₀ (6 * (A₁ + 4)) with hB₀'def
  have hB₀'2 : 2 ≤ B₀' := le_trans hB₀2 (le_max_left _ _)
  obtain ⟨N_P, hP_thm⟩ := hypP_of_grh hGRH A₀ A₁ θ₂ hA₀ hA₁ hθ₂'
  obtain ⟨N_M, hM_thm⟩ := condM_of_q7f hQ7f δ 1 A₀ A₁ ζ hδ one_pos (hθ₂.trans hθ₂ζ) hζ1
  set Z : ℝ := 2 * E + 4 * C + 40 with hZdef
  have hZpos : 0 < Z := by rw [hZdef]; linarith
  have hev : ∀ᶠ N : ℕ in atTop,
      Real.exp 20 ≤ Real.log (N : ℝ) ∧
      (2 : ℝ) ≤ (N : ℝ) ^ δ ∧
      (Real.log (N : ℝ)) ^ Z ≤ (N : ℝ) := by
    filter_upwards [KcThm16Lem25.ev_log_ge (Real.exp 20),
      KcThm16Lem25.ev_rpow_ge δ 2 hδ,
      KcThm16Lem25.ev_logpow_le Z 1 1 one_pos one_pos] with N h1 h2 h3
    refine ⟨h1, h2, ?_⟩
    simpa only [one_mul, Real.rpow_one] using h3
  obtain ⟨N_ev, hNev⟩ := eventually_atTop.mp hev
  set K : ℝ := max ((2 * Z + 5) * K₁) ((30 : ℝ) ^ k * (512 * (2 * Z + 6) + 8)) + 1 with hKdef
  refine ⟨B₀', K, hB₀'2, by positivity, max (max N₁ N_P) (max N_M N_ev),
    le_trans hN₁16 (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro N hN L z lam hfam' M₁ M₂ hM₁ hM₂ hXlo hXhi a₁ b₁ ha₁ hb₁ β hβ hβs u₁ u₂ hu₁ hu₂ c hc α₀
  have hN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNP : N_P ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNM : N_M ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNe : N_ev ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN16 : 16 ≤ N := le_trans hN₁16 hN₁
  obtain ⟨hLexp20, h2Nδ, hLZN⟩ := hNev N hNe
  have hL_ge_1296 : (1296 : ℝ) ≤ L := le_trans MinRed.exp_twenty_ge hLexp20
  have hL3 : 3 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hlogL1 : 1 ≤ Real.log L := by
    have h1 : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le hL0).mpr h1
  have hlogL0 : 0 < Real.log L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hvs0 : 0 ≤ varsigma N c := varsigma_nonneg (by omega) c hc
  have hΛnn : 0 ≤ (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 := by
    have h1 : 0 ≤ ∑ i : Fin k, lam ((i : ℕ) + 1) := Finset.sum_nonneg fun i _ =>
      le_trans (MinRed.lam_one_pos hfam' (by linarith) (by omega)).le
        (MinRed.lam_one_le hfam' (by linarith) (by omega) ((i : ℕ) + 1) (by omega) i.isLt)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hΛge1 : 1 ≤ (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3 := by
    have h1 : 0 ≤ (∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 := by
      have : 0 ≤ ∑ i : Fin k, lam ((i : ℕ) + 1) := Finset.sum_nonneg fun i _ =>
        le_trans (MinRed.lam_one_pos hfam' (by linarith) (by omega)).le
          (MinRed.lam_one_le hfam' (by linarith) (by omega) ((i : ℕ) + 1) (by omega) i.isLt)
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    linarith
  have hRHS_nn : 0 ≤ K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
      L ^ (-E / 2) * (varsigma N c + L ^ (-1 : ℝ)) * Real.log L := by positivity
  -- Empty interval cases
  rcases lt_or_ge u₂ u₁ with hu_empty | hu12
  · have hzero : ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
        (if u₁ ≤ m * n ∧ m * n ≤ u₂ then
          α₀ m * β n * Gext N k lam c ((N : ℤ) - (m : ℤ) * (n : ℤ)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
      rw [ite_eq_right (by omega)]
    rw [hzero, norm_zero]
    exact hRHS_nn
  rcases lt_or_ge b₁ a₁ with hab_empty | hab12
  · have hzero : ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
        (if u₁ ≤ m * n ∧ m * n ≤ u₂ then
          α₀ m * β n * Gext N k lam c ((N : ℤ) - (m : ℤ) * (n : ℤ)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => ?_
      have hα0 : α₀ m = 0 := by
        dsimp only [α₀]
        rw [Finset.Icc_eq_empty (a := a₁) (b := b₁) (by omega)]
        simp
      simp [hα0]
    rw [hzero, norm_zero]
    exact hRHS_nn
  -- Family downgrading & HypP
  have hfam : Family N k lam B₀ θ₂ := family_mono (le_max_left _ _) (by omega) hfam'
  have hlam1_P : 6 * (A₁ + 4) * Real.log L ≤ lam 1 :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogL0.le) hfam'.1
  have hlam1_hi : lam 1 ≤ L ^ θ₂ :=
    le_trans (MinRed.lam_one_le hfam' (by linarith) (by omega) k hk le_rfl) hfam'.2.1
  have hPhyp : HypP N A₀ A₁ (lam 1) := hP_thm N hNP (by omega) (lam 1) hlam1_P hlam1_hi
  -- Vmass lower bound
  have hfl := MinRed.family_large hfam' hB₀'2 hθ₂' hLexp20
  have hVi := MinRed.Vi_bounds hfam' (by linarith) (by omega) hfl.1 hfl.2.1 hfl.2.2
  have hVpos : 0 < Vmass N k lam := lt_of_lt_of_le (by positivity) hVi.2.1
  have hinvV : ‖(1 / (Vmass N k lam : ℂ))‖ ≤ (30 : ℝ) ^ k := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hVpos.le, div_le_iff₀ hVpos]
    have h1 : (30 : ℝ) ^ k * ((1 : ℝ) / 30) ^ k = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 30) k]
  -- Size of M₁, M₂
  have hM₁2 : 2 ≤ M₁ := by exact_mod_cast le_trans h2Nδ hM₁
  have hM₂2 : 2 ≤ M₂ := by exact_mod_cast le_trans h2Nδ hM₂
  have hM₁N : (M₁ : ℝ) ≤ (N : ℝ) := by
    have : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast (show 1 ≤ M₂ by omega)
    nlinarith [Nat.cast_nonneg (α := ℝ) M₁]
  -- Perron parameters
  set α_p : ℝ := (u₁ : ℝ) - 1 / 2 with hαpdef
  set β_p : ℝ := (u₂ : ℝ) + 1 / 2 with hβpdef
  set T : ℝ := L ^ Z with hTdef
  have hαp : 0 < α_p := by
    have : (1 : ℝ) ≤ u₁ := by exact_mod_cast hu₁
    linarith
  have hαβ : α_p ≤ β_p := by
    have : (u₁ : ℝ) ≤ u₂ := by exact_mod_cast hu12
    linarith
  have hβp : 0 < β_p := lt_of_lt_of_le hαp hαβ
  have hT4 : 4 ≤ T := by
    have h1 : L ^ (1 : ℝ) ≤ T := Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hZdef]; linarith)
    rw [Real.rpow_one] at h1
    linarith
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  -- Sharp O(log L) bound for ∫_{-T}^T ‖perronKernel α_p β_p t‖
  have hKint : ∫ t in (-T)..T, ‖KcThm16Perron.perronKernel α_p β_p t‖ ≤
      (2 * Z + 5) * Real.log L := by
    have h1 := integral_norm_perronKernel_le_log hαp hαβ hT1
    have hratio : β_p / α_p ≤ 2 * (N : ℝ) := by
      have hden : (1 / 2 : ℝ) ≤ α_p := by
        have : (1 : ℝ) ≤ u₁ := by exact_mod_cast hu₁
        linarith
      have hnum : β_p ≤ (N : ℝ) := by
        have : ((u₂ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show u₂ + 1 ≤ N by omega)
        push_cast at this; linarith
      calc β_p / α_p ≤ (N : ℝ) / (1 / 2) :=
            div_le_div₀ hNpos.le hnum (by norm_num) hden
        _ = 2 * (N : ℝ) := by ring
    have hlog_ba : Real.log (β_p / α_p) ≤ 2 * L := by
      calc Real.log (β_p / α_p) ≤ Real.log (2 * (N : ℝ)) :=
            Real.log_le_log (div_pos hβp hαp) hratio
        _ = Real.log 2 + L := Real.log_mul (by norm_num) hNpos.ne'
        _ ≤ 2 * L := by linarith [Real.log_two_lt_d9]
    have hlog_log : Real.log (Real.log (β_p / α_p) + 1) ≤ 2 * Real.log L := by
      have h2 : Real.log (β_p / α_p) + 1 ≤ L ^ 2 := by nlinarith
      have hpos : 0 < Real.log (β_p / α_p) + 1 := by
        have := Real.log_nonneg ((one_le_div hαp).mpr hαβ); linarith
      calc Real.log (Real.log (β_p / α_p) + 1) ≤ Real.log (L ^ 2) := Real.log_le_log hpos h2
        _ = 2 * Real.log L := by rw [Real.log_pow]; push_cast; ring
    have hlogT : Real.log T = Z * Real.log L := Real.log_rpow hL0 Z
    linarith
  -- Decompose sum via truncated Perron
  set F : ℕ → ℕ → ℂ := fun m n =>
    α₀ m * β n * Gext N k lam c ((N : ℤ) - (m : ℤ) * (n : ℤ)) with hFdef
  set Iy : ℕ → ℂ := fun v => ∫ t in (-T)..T,
    KcThm16Perron.perronKernel α_p β_p t * ((v : ℝ) : ℂ) ^ (I * (t : ℂ)) with hIydef
  have hKc : Continuous (KcThm16Perron.perronKernel α_p β_p) :=
    KcThm16Perron.continuous_perronKernel hαp hαβ
  have hint_y : ∀ y : ℕ, 1 ≤ y → IntervalIntegrable
      (fun t : ℝ => KcThm16Perron.perronKernel α_p β_p t * ((y : ℝ) : ℂ) ^ (I * (t : ℂ)))
      volume (-T) T := by
    intro y hy
    apply Continuous.intervalIntegrable
    simp only [Complex.ofReal_natCast]
    exact hKc.mul (cont_cpow_nat y hy)
  have hswap : ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
        F m n * Iy (m * n) =
      ∫ t in (-T)..T, KcThm16Perron.perronKernel α_p β_p t *
        ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
          F m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ))) := by
    have he : ∀ t : ℝ, KcThm16Perron.perronKernel α_p β_p t *
          ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
            F m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ))) =
        ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
          F m n * (KcThm16Perron.perronKernel α_p β_p t *
            (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ))) := by
      intro t
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.ofReal_natCast, ← Complex.natCast_mul_natCast_cpow, Nat.cast_mul]; ring
    simp_rw [he]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [intervalIntegral.integral_const_mul]
      · intro n hn
        have hmn : 1 ≤ m * n := Nat.mul_pos (by have := (Finset.mem_Icc.mp hm).1; omega)
          (by have := (Finset.mem_Icc.mp hn).1; omega)
        exact (hint_y _ hmn).const_mul _
    · intro m hm
      have := IntervalIntegrable.sum (μ := volume) (a := -T) (b := T)
        (Finset.Icc (M₂ + 1) (2 * M₂))
        (f := fun n t => F m n * (KcThm16Perron.perronKernel α_p β_p t *
          (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ)))) (fun n hn => by
            have hmn : 1 ≤ m * n := Nat.mul_pos (by have := (Finset.mem_Icc.mp hm).1; omega)
              (by have := (Finset.mem_Icc.mp hn).1; omega)
            exact (hint_y _ hmn).const_mul _)
      convert this using 1; ext t; simp [Finset.sum_apply]
  have hdecomp : ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
        (if u₁ ≤ m * n ∧ m * n ≤ u₂ then F m n else 0) =
      (∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂), F m n * Iy (m * n)) -
      (∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
        F m n * (Iy (m * n) - (if u₁ ≤ m * n ∧ m * n ≤ u₂ then (1 : ℂ) else 0))) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  -- Bound the twisted inner sum for every |t| ≤ T via prop103_i_of_34
  set B_main : ℝ := K₁ * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
    L ^ (-E / 2) * varsigma N c with hBmaindef
  have hBmain0 : 0 ≤ B_main := by rw [hBmaindef]; positivity
  have htwist_bd : ∀ t : ℝ, |t| ≤ T →
      ‖∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
          F m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ)))‖ ≤ B_main := by
    intro t ht
    set α_t : ℕ → ℂ := fun m => α₀ m * (m : ℂ) ^ (I * (t : ℂ)) with hαtdef
    set β_t : ℕ → ℂ := fun n => β n * (n : ℂ) ^ (I * (t : ℂ)) with hβtdef
    have hran : Ranges103 N δ γ₀ M₁ M₂ (a₁ - 1) b₁ M₂ (2 * M₂) :=
      ⟨hM₁, hM₂, hXlo, hXhi, by omega, by omega, hb₁, le_rfl, by omega, le_rfl⟩
    have hLC1 : 1 ≤ L ^ C := Real.one_le_rpow hL1 hC.le
    have hco : CoeffsRough N C ζ (a₁ - 1) b₁ M₂ (2 * M₂) α_t β_t := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m
        dsimp only [α_t, α₀]
        by_cases hcond : m ∈ Finset.Icc a₁ b₁ ∧ Nat.Coprime m N ∧
            ∀ p ∈ m.primeFactors, z < (p : ℝ)
        · rw [ite_eq_left hcond, norm_mul]
          have hm1 : 0 < m := by have := (Finset.mem_Icc.mp hcond.1).1; omega
          rw [norm_cpow_It hm1 t, mul_one, Complex.norm_intCast]
          exact le_trans (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one) hLC1
        · rw [ite_eq_right hcond, zero_mul, norm_zero]
          exact le_trans zero_le_one hLC1
      · intro n
        dsimp only [β_t]
        by_cases hn0 : n = 0
        · subst hn0
          have hβ0 : β 0 = 0 := hβs 0 (by omega)
          rw [hβ0, zero_mul, norm_zero]; exact le_trans zero_le_one hLC1
        · rw [norm_mul, norm_cpow_It (Nat.pos_of_ne_zero hn0) t, mul_one]
          exact hβ n
      · intro m hnot
        dsimp only [α_t, α₀]
        have hnot' : ¬ (m ∈ Finset.Icc a₁ b₁ ∧ Nat.Coprime m N ∧
            ∀ p ∈ m.primeFactors, z < (p : ℝ)) := by
          rintro ⟨hI, hcop, hrough⟩
          have hmI := Finset.mem_Icc.mp hI
          have hm2 : 2 ≤ m := by omega
          exact hnot ⟨by omega, hmI.2, (rough_iff hm2).mpr hrough, hcop⟩
        rw [ite_eq_right hnot', zero_mul]
      · intro n hnot
        dsimp only [β_t]
        have hβ0 : β n = 0 := by
          apply hβs n
          rintro ⟨hn1, hn2, hcop, hrough⟩
          have hn_two : 2 ≤ n := by omega
          exact hnot ⟨by omega, hn2, (rough_iff hn_two).mpr hrough, hcop⟩
        rw [hβ0, zero_mul]
    have hMcond : CondM N A₀ A₁ M₁ α_t := by
      have htN : |t| ≤ (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; exact ht.trans hLZN
      exact hM_thm N hNM (by omega) M₁ hM₁ hM₁N a₁ b₁ ha₁ hb₁ t htN
    have h103 := h103i N hN₁ lam hfam M₁ M₂ (a₁ - 1) b₁ M₂ (2 * M₂) hran α_t β_t hco hMcond hPhyp c hc
    have hsum_eq : ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
          F m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ))) =
        ∑ m ∈ Finset.Ioc (a₁ - 1) b₁, ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
          α_t m * β_t n * Gext N k lam c ((N : ℤ) - (m : ℤ) * (n : ℤ)) := by
      have hIoc2 : Finset.Ioc M₂ (2 * M₂) = Finset.Icc (M₂ + 1) (2 * M₂) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      have hsub1 : Finset.Ioc (a₁ - 1) b₁ ⊆ Finset.Icc (M₁ + 1) (2 * M₁) := by
        intro m hm
        have := Finset.mem_Ioc.mp hm
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hIoc2]
      symm
      refine Finset.sum_subset hsub1 (fun m _ hnot => ?_) |>.trans ?_
      · refine Finset.sum_eq_zero fun n _ => ?_
        have hnot_in : m ∉ Finset.Icc a₁ b₁ := by
          intro hI; have := Finset.mem_Icc.mp hI
          exact hnot (Finset.mem_Ioc.mpr ⟨by omega, this.2⟩)
        have hα0 : α₀ m = 0 := by dsimp only [α₀]; rw [ite_eq_right (fun h => hnot_in h.1)]
        simp [α_t, hα0]
      · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        simp only [F, α_t, β_t]; ring
    rw [hsum_eq]
    exact h103
  -- Bound the main Perron integral
  have hmain_int : ‖∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
        F m n * Iy (m * n)‖ ≤ (2 * Z + 5) * Real.log L * B_main := by
    rw [hswap]
    calc ‖∫ t in (-T)..T, KcThm16Perron.perronKernel α_p β_p t * _‖
        ≤ ∫ t in (-T)..T, ‖KcThm16Perron.perronKernel α_p β_p t‖ * B_main := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
            ((hKc.norm.mul continuous_const).intervalIntegrable _ _)
          refine Filter.Eventually.of_forall fun t ht => ?_
          have hta : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (htwist_bd t hta) (norm_nonneg _)
      _ = (∫ t in (-T)..T, ‖KcThm16Perron.perronKernel α_p β_p t‖) * B_main :=
          intervalIntegral.integral_mul_const _ _
      _ ≤ ((2 * Z + 5) * Real.log L) * B_main := mul_le_mul_of_nonneg_right hKint hBmain0
  -- Bound the Perron truncation error
  have hα0_le : ∀ m, ‖α₀ m‖ ≤ 1 := by
    intro m
    dsimp only [α₀]
    split_ifs
    · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    · simp
  have hKint0 : 0 ≤ (2 * Z + 5) * Real.log L := by positivity
  have herr_raw := perron_error_sum_le (M₁ := M₁) (M₂ := M₂) hN16 hu₁ hu12 hu₂ hT4 hLZN hinvV
    hα0_le hβ hc hKint hKint0
  have herr_bd : ‖∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
        F m n * (Iy (m * n) - (if u₁ ≤ m * n ∧ m * n ≤ u₂ then (1 : ℂ) else 0))‖ ≤
      ((30 : ℝ) ^ k * (512 * (2 * Z + 6) + 8)) *
        ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
        L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by
    refine herr_raw.trans ?_
    have hK1 : (2 * Z + 5) * Real.log L + 1 ≤ (2 * Z + 6) * Real.log L := by linarith
    have hpow1 : L ^ C * (L ^ ((15 : ℝ) / 2) * T ^ (-(1 : ℝ) / 4)) ≤
        L ^ (-E / 2) * L ^ (-1 : ℝ) := by
      rw [hTdef, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0, ← Real.rpow_add hL0,
        ← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hZdef]; linarith)
    have hpow2 : L ^ C * (L ^ 3 * T ^ (-(1 : ℝ) / 2)) ≤ L ^ (-E / 2) * L ^ (-1 : ℝ) := by
      rw [hTdef, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast L 3,
        ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hZdef]; push_cast; linarith)
    have hpow2' : L ^ C * (L ^ 3 * T ^ (-(1 : ℝ) / 2)) ≤
        L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by
      calc _ ≤ L ^ (-E / 2) * L ^ (-1 : ℝ) := hpow2
        _ ≤ L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L :=
            le_mul_of_one_le_right (by positivity) hlogL1
    have hsum2 : L ^ C * (512 * ((2 * Z + 5) * Real.log L + 1) * L ^ ((15 : ℝ) / 2) *
          T ^ (-(1 : ℝ) / 4) + 8 * L ^ 3 * T ^ (-(1 : ℝ) / 2)) ≤
        (512 * (2 * Z + 6) + 8) * (L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L) := by
      have t1 : L ^ C * (512 * ((2 * Z + 5) * Real.log L + 1) * L ^ ((15 : ℝ) / 2) *
            T ^ (-(1 : ℝ) / 4)) ≤
          512 * (2 * Z + 6) * (L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L) := by
        calc _ = 512 * ((2 * Z + 5) * Real.log L + 1) * (L ^ C * (L ^ ((15 : ℝ) / 2) * T ^ (-(1 : ℝ) / 4))) := by ring
          _ ≤ 512 * ((2 * Z + 6) * Real.log L) * (L ^ (-E / 2) * L ^ (-1 : ℝ)) := by
              gcongr
          _ = _ := by ring
      have t2 : L ^ C * (8 * L ^ 3 * T ^ (-(1 : ℝ) / 2)) ≤
          8 * (L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L) := by
        calc _ = 8 * (L ^ C * (L ^ 3 * T ^ (-(1 : ℝ) / 2))) := by ring
          _ ≤ 8 * (L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L) := by gcongr
      rw [mul_add]
      linarith
    calc (30 : ℝ) ^ k * L ^ C * (N : ℝ) *
            (512 * ((2 * Z + 5) * Real.log L + 1) * L ^ ((15 : ℝ) / 2) * T ^ (-(1 : ℝ) / 4) +
              8 * L ^ 3 * T ^ (-(1 : ℝ) / 2))
        = (30 : ℝ) ^ k * (N : ℝ) *
            (L ^ C * (512 * ((2 * Z + 5) * Real.log L + 1) * L ^ ((15 : ℝ) / 2) *
              T ^ (-(1 : ℝ) / 4) + 8 * L ^ 3 * T ^ (-(1 : ℝ) / 2))) := by ring
      _ ≤ (30 : ℝ) ^ k * (N : ℝ) *
            ((512 * (2 * Z + 6) + 8) * (L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L)) := by gcongr
      _ = ((30 : ℝ) ^ k * (512 * (2 * Z + 6) + 8)) * 1 * (N : ℝ) *
            L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by ring
      _ ≤ ((30 : ℝ) ^ k * (512 * (2 * Z + 6) + 8)) *
            ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
            L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by gcongr
  -- Combine main integral and truncation error
  rw [show (∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
      if u₁ ≤ m * n ∧ m * n ≤ u₂ then α₀ m * β n * Gext N k lam c ((N : ℤ) - (m : ℤ) * (n : ℤ))
      else 0) =
      ∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
        (if u₁ ≤ m * n ∧ m * n ≤ u₂ then F m n else 0) from rfl, hdecomp]
  have hK1_le : (2 * Z + 5) * K₁ ≤ K := le_trans (le_max_left _ _) (by rw [hKdef]; linarith)
  have hK2_le : (30 : ℝ) ^ k * (512 * (2 * Z + 6) + 8) ≤ K :=
    le_trans (le_max_right _ _) (by rw [hKdef]; linarith)
  calc ‖(∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂), F m n * Iy (m * n)) -
          (∑ m ∈ Finset.Icc (M₁ + 1) (2 * M₁), ∑ n ∈ Finset.Icc (M₂ + 1) (2 * M₂),
            F m n * (Iy (m * n) - (if u₁ ≤ m * n ∧ m * n ≤ u₂ then (1 : ℂ) else 0)))‖
      ≤ (2 * Z + 5) * Real.log L * B_main +
          ((30 : ℝ) ^ k * (512 * (2 * Z + 6) + 8)) *
            ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
            L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L :=
        (norm_sub_le _ _).trans (add_le_add hmain_int herr_bd)
    _ = ((2 * Z + 5) * K₁) * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * varsigma N c * Real.log L +
        ((30 : ℝ) ^ k * (512 * (2 * Z + 6) + 8)) *
          ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by rw [hBmaindef]; ring
    _ ≤ K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * varsigma N c * Real.log L +
        K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * L ^ (-1 : ℝ) * Real.log L := by gcongr
    _ = K * ((∑ i : Fin k, lam ((i : ℕ) + 1)) / Real.log 2 + 3) * (N : ℝ) *
          L ^ (-E / 2) * (varsigma N c + L ^ (-1 : ℝ)) * Real.log L := by ring

end KcThm16

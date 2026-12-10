import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Assemble
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.SquareSigma
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Perron
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeII
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Beta18
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp.Defs
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp.Prop33
import Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp.RedAssemble

/-!
# Sharp fixed-shift Type II assembly for constant windows `[u₀, v₀]`

Combines:
1. `KcShiftTII.HA.squareSigma`, `Sharp.sharpProp33h`, and `Sharp.sharpProp34One2` into
   `sharpThm23OneSigma` (Theorem 2.3 with `h = fun _ => 1`, `ι * k > 2 * F`, `7 ≤ k`, `2 ≤ F`).
2. Constant-window Perron truncation (`sharpCor62ConstSigma`) using `KcShiftTII.F.perron_weighted`
   with constant group map `fun _ => (0 : ℕ)`, so `h = fun _ => 1` suffices identically.
3. Dyadic Type II bound `sharpTypeII_const` on `T3` for arbitrary `0 ≤ c ≤ 1` with `L²`-density `ς`,
   specialized to the 12 sharp thresholds `(kThr r, thetaR r)` of `Beta18` (`sharpTypeII_for_r`).
-/

noncomputable section

open scoped BigOperators
open Finset Complex

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.SharpBlockII

open KcShiftTII KcShiftTII.HA KcShiftTII.F KcShiftP71 KcShiftP71.T2
open Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp
open Conjectures.Goldbach.KcOmegaShift2ExpJ60.Beta18

/-! ### 1. Sharp Theorem 2.3 with `h = fun _ => 1` and `ς` -/

lemma sharpB0par_ge_two {θ₂ ζ ι ϱ δ C E ζβ : ℝ} {k : ℕ}
    (hP : SharpParamHyp θ₂ ζ ι ϱ δ C E ζβ k) :
    2 ≤ sharpB0par δ C E ζ ζβ ι k := by
  obtain ⟨_, _, _, _, _, hι, _, _, _, _, hC, hE, _, hF, hk7, hιk⟩ := hP
  have hmin : 0 < min 1 ((1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ)) :=
    lt_min one_pos (by linarith)
  have hA0 : 0 < sharpA0par C E ζ ζβ ι k := by
    unfold sharpA0par sharpTpar; linarith
  have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
  have h1 : 2 ≤ 50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * sharpA0par C E ζ ζβ ι k + 3) := by
    linarith
  unfold sharpB0par
  exact le_trans h1 (le_trans (le_max_left _ _) (le_max_left _ _))

theorem sharpThm23OneSigma
    (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ)
    (hP : SharpParamHyp θ₂ ζ ι ϱ δ C E ζβ k) (hF2 : 3 ≤ Fpar C E ζ ζβ)
    (N : ℤ) (hN : N ≠ 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
      TIIData x N k lam (sharpB0par δ C E ζ ζβ ι k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
      CondMStar x N (sharpA0par C E ζ ζβ ι k) (sharpA1par C E ζ ζβ ι k) M₁ α →
    ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
    ∀ ς : ℝ, 0 ≤ ς →
      (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
      ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
          α m * β n * Gh x N k lam (fun _ => 1) c (((m * n : ℕ) : ℤ) - N)‖ ≤
        C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) * ς := by
  have hP' := hP
  obtain ⟨hθ, hθ2, hθζ, hζ1, _, _, _, _, hδ, hδ2, hC, hE, _, _, hk7, _⟩ := hP'
  have hk : 1 ≤ k := by omega
  have hB₀ := sharpB0par_ge_two hP
  obtain ⟨x₁, hx₁, hS⟩ := KcShiftTII.HA.squareSigma θ₂ ζ δ C ζβ (sharpB0par δ C E ζ ζβ ι k) k
    hθ hθ2 hθζ hζ1 hδ hδ2 hC hB₀ hk N hN
  obtain ⟨C3, hC3, x₃, _, h3⟩ := sharpProp33h θ₂ ζ ι ϱ δ C E ζβ k hP bump0 cutoff0
    isBump_bump0 isCutoff_cutoff0 N hN
  obtain ⟨C4, hC4, x₄, _, h4⟩ := sharpProp34One2 θ₂ ζ ι ϱ δ C E ζβ k hP hF2 bump0 cutoff0
    isBump_bump0 isCutoff_cutoff0 N hN
  refine ⟨Real.sqrt 5 * Real.sqrt (C3 + C4), by positivity, max x₁ (max x₃ x₄),
    le_trans hx₁ (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : x₄ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  intro lam M₁ M₂ a b c₂ d₂ α β hD hM c hc ς hς hcς
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  set L := Real.log x with hLdef
  set K : ℝ := (C3 + C4) * L ^ (-E) with hK
  have hK0 : 0 ≤ K := by positivity
  have hh1 : ∀ a', ‖((fun _ : ℕ => (1 : ℂ)) a')‖ ≤ 1 := fun _ => by simp
  have hQ : ∀ j : ℕ, (AY x N k lam (2 ^ j)).Nonempty →
      QY x N k lam bump0 (fun _ => 1) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
        K * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j := by
    intro j hne
    have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have e3 := h3 x hx3 lam M₁ M₂ a b c₂ d₂ α β hD hM (fun _ => 1) hh1 (2 ^ j) hY1 hne
    have e4 := h4 x hx4 lam M₁ M₂ a b c₂ d₂ α β hD (2 ^ j) hY1 hne
    set Q := QY x N k lam bump0 (fun _ => 1) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
    set Qm := QmajY x N k lam bump0 cutoff0 (sharpA0par C E ζ ζβ ι k) (fun _ => 1)
      (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
    have h1 : Q ≤ ‖((Q : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self Q
    have h2 : ‖((Q : ℝ) : ℂ)‖ ≤ ‖((Q : ℝ) : ℂ) - Qm‖ + ‖Qm‖ := by
      have := norm_add_le (((Q : ℝ) : ℂ) - Qm) Qm
      simpa using this
    push_cast at e3 e4
    have : K * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j =
        C4 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j * L ^ (-E) +
        C3 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j * L ^ (-E) := by
      rw [hK]; ring
    rw [this]; linarith only [h1, h2, e3, e4]
  have hmain := hS x hx1 lam M₁ M₂ a b c₂ d₂ α β hD (fun _ => 1) hh1 c hc ς hς hcς K hK0 hQ
  refine le_trans hmain (le_of_eq ?_)
  have hsK : Real.sqrt K = Real.sqrt (C3 + C4) * L ^ (-(E / 2)) := by
    rw [hK, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (L ^ (-E)),
      ← Real.rpow_mul hLpos.le]
    congr 2; ring
  rw [hsK]; ring

/-! ### 2. Constant-window Perron truncation with `h = fun _ => 1` -/

open Classical in
set_option maxHeartbeats 4000000 in
theorem sharpCor62ConstSigma
    (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ)
    (hP : SharpParamHyp θ₂ ζ ι ϱ δ C E ζβ k) (hF2 : 3 ≤ Fpar C E ζ ζβ)
    (N : ℤ) (hN : N ≠ 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ lam : ℕ → ℝ, Family x k lam (sharpB0par δ C E ζ ζβ ι k) θ₂ →
    ∀ M₁ M₂ : ℕ, Ranges x δ M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) →
    ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
    ∀ u₀ v₀ : ℝ, 0 < u₀ → u₀ ≤ v₀ → v₀ ≤ 5 * x →
    ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
      (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
        (ζβ = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → β n = 0) →
    ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
    ∀ ς : ℝ, 0 ≤ ς →
      (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
      ‖∑ m ∈ Finset.Ioc a b,
          (if m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)
            then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
          ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
            β n * (1 / (Vmass x N k lam : ℂ)) *
              ∑ a' ∈ (Aset x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
                  a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧ u₀ ≤ ((m * n : ℕ) : ℝ) ∧
                  ((m * n : ℕ) : ℝ) ≤ v₀),
                c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖ ≤
        C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) *
          (ς + 1 / Real.log x) * Real.log (Real.log x) := by
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ := sharpThm23OneSigma θ₂ ζ ι ϱ δ C E ζβ k hP hF2 N hN
  have hB₀2 := sharpB0par_ge_two hP
  obtain ⟨hθ0, hθ1, hθζ, hζ1, hζh, hι, hϱ1, hϱ2, hδ, hδ2, hC, hE, hζβ, hF, hk7, hιk⟩ := hP
  have hk : 1 ≤ k := by omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htpos : 0 < sharpTpar C E ζ ζβ ι k := by
    unfold sharpTpar
    have h1 : 0 < (1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ) := by linarith only [hιk]
    have h2 := lt_min one_pos h1
    linarith only [hF, h2]
  have hA₀pos : 0 < sharpA0par C E ζ ζβ ι k := by unfold sharpA0par; linarith only [htpos]
  have hA₁pos : 0 < sharpA1par C E ζ ζβ ι k := by
    unfold sharpA1par; linarith only [hE, hA₀pos, hC]
  have hB₀pos : 0 < sharpB0par δ C E ζ ζβ ι k := by linarith only [hB₀2]
  generalize hB₀eq : sharpB0par δ C E ζ ζβ ι k = B₀ at hmain hB₀2 hB₀pos ⊢
  generalize hA₁eq : sharpA1par C E ζ ζβ ι k = A₁ at hmain hA₁pos
  generalize hA₀eq : sharpA0par C E ζ ζβ ι k = A₀ at hmain hA₀pos
  clear hB₀eq hA₁eq hA₀eq htpos
  obtain ⟨C₂, hC₂, x₁, hx₁, h22⟩ := Conjectures.Goldbach.KcShiftLem22RoughMoebiusCharacter δ
    A₀ (A₁ + 1) ζ hδ hA₀pos (by linarith only [hA₁pos]) (by linarith only [hθ0, hθζ]) hζ1 N hN
  obtain ⟨L₀, hL₀⟩ := ev_bounds (2 * C + E + 6) (C + E / 2 + 1) δ θ₂ ζ C₂ (4 * (k : ℝ))
    (by positivity) hδ hθ0 hθζ (hθζ.trans hζ1) (by positivity)
  refine ⟨(2 * C + E + 6 + 4) * C₀ + 1, by positivity, max (max x₀ x₁) (Real.exp L₀),
    le_trans hx₀ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx lam hfam M₁ M₂ hR a b ha hb u₀ v₀ hu₀ huv₀ hv₀ β hβ hβs c hc ς hς hςc
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp L₀ ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₀ hxx₀
  have hxpos : 0 < x := by linarith only [hx3]
  have hLL₀ : L₀ ≤ Real.log x := by
    rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨e98, eC₂, eZ, eθ, eexp⟩ := hL₀ (Real.log x) hLL₀
  obtain ⟨hlam1, hlamk, hlam7⟩ := hfam
  obtain ⟨hM₁δ, hM₂δ, hX1, hX2, -, -, -, -⟩ := hR
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith only [e98]
  have hL1 : 1 ≤ L := by linarith only [e98]
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9
    linarith only [e98, this]
  have hexpL : Real.exp L = x := Real.exp_log hxpos
  have hxδ : 1 ≤ x ^ δ := Real.one_le_rpow (by linarith only [hx3]) hδ.le
  have hM₁r : (1 : ℝ) ≤ M₁ := le_trans hxδ hM₁δ
  have hM₂r : (1 : ℝ) ≤ M₂ := le_trans hxδ hM₂δ
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast hM₁r
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast hM₂r
  have hM₁x : (M₁ : ℝ) ≤ x := by nlinarith only [hM₁r, hM₂r, hX2]
  have hB₀L : B₀ ≤ B₀ * Real.log L := le_mul_of_one_le_right hB₀pos.le hlogL
  have hadm : Adm k lam := ⟨by linarith only [hB₀pos, hB₀L, hlam1], hlam7⟩
  have hcop : ∀ a' ∈ Aset x N k lam, ∀ m : ℕ, (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) →
      Nat.Coprime m a' := by
    intro a' ha' m hm
    rcases hm with h1 | h1
    · rw [h1]; exact Nat.coprime_one_left a'
    · have hA : InA x N k lam a' := (Finset.mem_filter.mp ha').2
      apply coprime_of_rough hadm hA
      have : Real.exp (2 * lam k) ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr (by linarith only [hlamk, eθ])
      linarith only [h1, this]
  set Z : ℝ := 2 * C + E + 6 with hZ
  have hZ4 : 4 ≤ Z := by rw [hZ]; linarith only [hC, hE]
  set T : ℝ := L ^ Z with hT
  set ℓ : ℝ := L + 10 with hℓ
  set Λ₀ : ℝ := 2 + Real.log (max 1 (T * ℓ)) with hΛ₀
  have hTL : L ≤ T := by
    rw [hT]
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ Z := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hZ4])
  have hT4 : 4 ≤ T := by linarith only [e98, hTL]
  have hT0 : 0 < T := by linarith only [hT4]
  have hℓ0 : 0 < ℓ := by rw [hℓ]; linarith only [hL0]
  have hTℓ1 : 1 ≤ T * ℓ := by nlinarith only [hT4, hℓ0, hL1, hℓ]
  have hmaxTℓ : max 1 (T * ℓ) = T * ℓ := max_eq_right hTℓ1
  have hlogT : Real.log T = Z * Real.log L := Real.log_rpow hL0 Z
  have hlogℓ : Real.log ℓ ≤ 1 + Real.log L := by
    have h2L : ℓ ≤ 2 * L := by rw [hℓ]; linarith only [e98]
    have := Real.log_le_log hℓ0 h2L
    rw [Real.log_mul (by norm_num) hL0.ne'] at this
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith only [this]
    linarith only [this, hl2]
  have hΛ₀le : Λ₀ ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀, hmaxTℓ, Real.log_mul hT0.ne' hℓ0.ne', hlogT]
    nlinarith only [hlogℓ, hlogL]
  have hΛ₀L : Λ₀ ≤ L := le_trans hΛ₀le eZ
  have hΛ₀0 : 0 ≤ Λ₀ := by
    rw [hΛ₀]
    have := Real.log_nonneg (le_max_left 1 (T * ℓ))
    linarith only [this]
  have hTx3 : T ≤ x ^ 3 := by
    rw [hT, Real.rpow_def_of_pos hL0, ← hexpL, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : Z * Real.log L ≤ L := by nlinarith only [eZ, hlogL]
    push_cast; linarith only [this, hL0]
  have hsqrtT : Real.sqrt T = L ^ (Z / 2) := by
    rw [Real.sqrt_eq_rpow, hT, ← Real.rpow_mul hL0.le]; ring_nf
  -- Constant endpoints α0, β0
  have hv0_nn : 0 ≤ v₀ := le_trans hu₀.le huv₀
  have hα0 : 0 < (⌈u₀⌉₊ : ℝ) - 1 / 2 := by
    have h1 : 1 ≤ ⌈u₀⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hu₀).ne'
    have h2 : (1 : ℝ) ≤ ⌈u₀⌉₊ := by exact_mod_cast h1
    linarith only [h2]
  have hβ0_pos : 0 < (⌊v₀⌋₊ : ℝ) + 1 / 2 := by positivity
  have hαβ0 : (⌈u₀⌉₊ : ℝ) - 1 / 2 ≤ (⌊v₀⌋₊ : ℝ) + 1 / 2 := by
    have h1 : ⌈u₀⌉₊ ≤ ⌈v₀⌉₊ := Nat.ceil_mono huv₀
    have h2 := Nat.ceil_le_floor_add_one v₀
    have h3 : (⌈u₀⌉₊ : ℝ) ≤ (⌊v₀⌋₊ : ℝ) + 1 := by exact_mod_cast le_trans h1 h2
    linarith only [h3]
  have hℓαβ0 : Real.log ((⌊v₀⌋₊ : ℝ) + 1 / 2) - Real.log ((⌈u₀⌉₊ : ℝ) - 1 / 2) ≤ ℓ := by
    have hfl : (⌊v₀⌋₊ : ℝ) ≤ 5 * x := le_trans (Nat.floor_le hv0_nn) hv₀
    have h1 : Real.log ((⌊v₀⌋₊ : ℝ) + 1 / 2) ≤ Real.log (6 * x) :=
      Real.log_le_log hβ0_pos (by linarith only [hfl, hx3])
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
    have h6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num); linarith only [this]
    have hc1 : (1 : ℝ) ≤ ⌈u₀⌉₊ := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hu₀).ne'
    have h2 : Real.log (1 / 2) ≤ Real.log ((⌈u₀⌉₊ : ℝ) - 1 / 2) :=
      Real.log_le_log (by norm_num) (by linarith only [hc1])
    have h3 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith only [this]
    rw [hℓ]; linarith only [h1, h6, h2, h3, hl2, hLdef]
  -- Sum data
  set ν : ℕ → ℂ := fun m => if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
    ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0 with hν
  set Vc : ℂ := 1 / (Vmass x N k lam : ℂ) with hVc
  set F : (ℕ × ℕ) × ℕ → ℂ := fun i => ν i.1.1 * (β i.1.2 * Vc *
    (if 0 < ((i.1.1 * i.1.2 : ℕ) : ℤ) - N ∧ i.2 ∣ (((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat
      then c ((((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat / i.2) else 0)) with hFdef
  set s := (Finset.Ioc a b ×ˢ (Finset.Ioc M₂ (2 * M₂)).filter
    (fun n => Nat.Coprime n N.natAbs)) ×ˢ Aset x N k lam with hs
  set B : ℝ := C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * ς with hBdef
  have hLC : 1 ≤ L ^ C := Real.one_le_rpow hL1 hC.le
  have hS1 : 1 ≤ Sbound k lam := by
    unfold Sbound
    have h1 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := by
      apply Finset.sum_nonneg
      intro i hi; rw [Finset.mem_Icc] at hi
      exact (lam_pos hadm i hi.1 hi.2).le
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 := div_nonneg h1 h2.le
    linarith only [h3]
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    have := Real.rpow_nonneg hL0.le (-(E / 2))
    have : (0 : ℝ) ≤ (M₁ : ℝ) * M₂ := by positivity
    have : 0 ≤ Sbound k lam := by linarith only [hS1]
    exact mul_nonneg (by positivity) hς
  -- Step 1: rewrite LHS as triple sum
  have hLHS := lhs_eq a b M₂ (fun n => Nat.Coprime n N.natAbs) (Aset x N k lam) ν β c Vc N
    (fun _ => u₀) (fun _ => v₀) (fun _ => hv0_nn)
  refine le_trans (le_of_eq (congrArg norm hLHS)) ?_
  -- Step 2: Theorem 2.3 at every height (with constant group map `fun _ => 0`, so `h = fun _ => 1`)
  have hB : ∀ t : ℝ, |t| ≤ T → ∀ h : ℕ → ℂ, (∀ y, ‖h y‖ ≤ 1) →
      ‖∑ i ∈ s, h ((fun _ : (ℕ × ℕ) × ℕ => (0 : ℕ)) i) * F i *
          ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t : ℂ))‖ ≤ B := by
    intro t ht h hh
    have hpull : ∑ i ∈ s, h 0 * F i * ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t : ℂ)) =
        h 0 * ∑ i ∈ s, ((fun _ : ℕ => (1 : ℂ)) i.2) * F i *
          ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hpull, norm_mul]
    have htx : |t| ≤ x ^ 3 := le_trans ht hTx3
    have h1 : ‖∑ i ∈ s, ((fun _ : ℕ => (1 : ℂ)) i.2) * F i *
        ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t : ℂ))‖ ≤ B := by
      refine le_trans (le_of_eq (congrArg norm (hB_eq a b M₂ (fun n => Nat.Coprime n N.natAbs)
        (Aset x N k lam) ν β c (fun _ => 1) Vc N t))) ?_
      have hcoef : Coeffs x N C ζ ζβ a b M₂ (2 * M₂)
          (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0)
          (fun n => if Nat.Coprime n N.natAbs then β n * (n : ℂ) ^ (I * (t : ℂ)) else 0) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro m; dsimp only; split_ifs with hm
          · rw [norm_mul, norm_natCpow_le m (by omega) t, mul_one]
            have : ‖ν m‖ ≤ 1 := by simp only [hν]; exact norm_nu_le _ m
            linarith only [this, hLC]
          · rw [norm_zero]; linarith only [hLC]
        · intro n; dsimp only; split_ifs with hn
          · by_cases hn0 : n = 0
            · rw [hβs n (fun h' => absurd h'.1 (by omega)), zero_mul, norm_zero]; linarith only [hLC]
            · rw [norm_mul, norm_natCpow_le n (by omega) t, mul_one]; exact hβ n
          · rw [norm_zero]; linarith only [hLC]
        · intro m hm; dsimp only; split_ifs with h1
          · have : ν m = 0 := by
              simp only [hν]; rw [if_neg (fun h2 => hm ⟨h1.1, h1.2, h2⟩)]
            rw [this, zero_mul]
          · rfl
        · intro n hn; dsimp only; split_ifs with h1
          · rw [hβs n hn, zero_mul]
          · rfl
      have hcond : CondMStar x N A₀ A₁ M₁
          (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0) := by
        intro q _ ξ hq t' ht' u' v' hu' hv'
        have key := h22 x hxx₁ M₁ hM₁δ hM₁x (max u' a) (min v' b) (le_max_of_le_left hu')
          (min_le_of_left_le hv') 0 le_rfl zero_le_one t htx q ξ hq t' ht'
        rw [← hLdef] at key
        refine le_trans (le_of_eq (congrArg norm ?_)) (le_trans key ?_)
        · have hset : Finset.Ioc (max u' a) (min v' b) =
              (Finset.Ioc u' v').filter (fun m => a < m ∧ m ≤ b) := by
            ext m; simp only [Finset.mem_Ioc, Finset.mem_filter, max_lt_iff, le_min_iff]; omega
          rw [hset, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro m hm
          rw [Finset.mem_Ioc] at hm
          dsimp only
          by_cases hab : a < m ∧ m ≤ b
          · rw [if_pos hab, if_pos hab]
            have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
            rw [Real.rpow_zero, Complex.ofReal_one, mul_one]
            have hexp : (-((0 : ℝ) : ℂ) + I * ((t + t' : ℝ) : ℂ)) =
                I * (t : ℂ) + I * (t' : ℂ) := by push_cast; ring
            rw [hexp, Complex.cpow_add _ _ hm0]
            simp only [hν]; ring
          · rw [if_neg hab, if_neg hab]; ring
        · rw [show -(A₁ + 1) = -A₁ + -1 by ring, Real.rpow_add hL0, Real.rpow_neg_one]
          have hp : 0 ≤ (M₁ : ℝ) * L ^ (-A₁) := by positivity
          have hc2 : C₂ * L⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hL0]; exact eC₂
          calc C₂ * (M₁ : ℝ) * (L ^ (-A₁) * L⁻¹) = (C₂ * L⁻¹) * ((M₁ : ℝ) * L ^ (-A₁)) := by ring
            _ ≤ 1 * ((M₁ : ℝ) * L ^ (-A₁)) := mul_le_mul_of_nonneg_right hc2 hp
            _ = _ := one_mul _
      exact hmain x hxx₀ lam M₁ M₂ a b M₂ (2 * M₂) _ _
        ⟨⟨hlam1, hlamk, hlam7⟩, ⟨hM₁δ, hM₂δ, hX1, hX2, ha, hb, le_rfl, le_rfl⟩, hcoef⟩ hcond c hc ς hς hςc
    calc ‖h 0‖ * ‖∑ i ∈ s, ((fun _ : ℕ => (1 : ℂ)) i.2) * F i *
            ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t : ℂ))‖
        ≤ 1 * B := mul_le_mul (hh 0) h1 (norm_nonneg _) zero_le_one
      _ = B := one_mul B
  have hmem : ∀ i ∈ s, a < i.1.1 ∧ i.1.1 ≤ b ∧ M₂ < i.1.2 ∧ i.1.2 ≤ 2 * M₂ := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2.1.1, hi.1.2.1.2⟩
  have hvpos : ∀ i ∈ s, 0 < (fun i : (ℕ × ℕ) × ℕ => i.1.1 * i.1.2) i := by
    intro i hi; obtain ⟨h1, -, h3, -⟩ := hmem i hi
    exact Nat.mul_pos (by omega) (by omega)
  have hPW := perron_weighted s (fun i => i.1.1 * i.1.2) (fun _ => (0 : ℕ)) F
    (fun _ => (⌈u₀⌉₊ : ℝ) - 1 / 2) (fun _ => (⌊v₀⌋₊ : ℝ) + 1 / 2)
    (fun _ => hα0) (fun _ => hαβ0) ℓ hℓ0 (fun _ => hℓαβ0)
    hvpos (fun i _ => half_ne_sub _ _) (fun i _ => half_ne_add _ _) T B hT0 hB
  refine le_trans hPW ?_
  -- Step 3: truncation error (identical to PerronSigma)
  have hF : ∀ i ∈ s, ‖F i‖ ≤ if Nat.Coprime i.1.1 i.2 ∧
      (i.2 : ℤ) ∣ ((i.1.1 * i.1.2 : ℕ) : ℤ) - N then L ^ C * ‖Vc‖ else 0 := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩, hnP⟩, ha'⟩ := hi
    simp only [hFdef]
    have hW0 : 0 ≤ L ^ C * ‖Vc‖ := by positivity
    by_cases hνm : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)
    · by_cases hQ : 0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat
      · have hdv : (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := by
          have e := Int.toNat_of_nonneg hQ.1.le
          rw [← e]; exact Int.natCast_dvd_natCast.mpr hQ.2
        rw [if_pos hQ, if_pos ⟨hcop a' ha' m hνm, hdv⟩, norm_mul, norm_mul, norm_mul]
        have h1 : ‖ν m‖ ≤ 1 := by simp only [hν]; exact norm_nu_le _ m
        have h2 := hβ n
        have h3 := hc ((((m * n : ℕ) : ℤ) - N).toNat / a')
        have h4 : 0 ≤ ‖Vc‖ := norm_nonneg _
        calc ‖ν m‖ * (‖β n‖ * ‖Vc‖ * ‖c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖) ≤
            1 * (L ^ C * ‖Vc‖ * 1) := by
              apply mul_le_mul h1 _ (by positivity) zero_le_one
              apply mul_le_mul (mul_le_mul_of_nonneg_right h2 h4) h3 (norm_nonneg _)
              positivity
          _ = L ^ C * ‖Vc‖ := by ring
      · rw [if_neg hQ, mul_zero, mul_zero, norm_zero]; split_ifs <;> [exact hW0; exact le_rfl]
    · have : ν m = 0 := by simp only [hν]; rw [if_neg hνm]
      rw [this, zero_mul, norm_zero]; split_ifs <;> [exact hW0; exact le_rfl]
  have hApos : ∀ a' ∈ Aset x N k lam, 0 < a' := by
    intro a' ha'; have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1; omega
  have hErr := err_total M₁ M₂ a b hM₁1 ha hb N
    ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs)) (Aset x N k lam)
    (Finset.filter_subset _ _) hApos F (L ^ C * ‖Vc‖) (by positivity) hF T Λ₀ hT4 hΛ₀0
    (fun _ => (⌈u₀⌉₊ : ℝ) - 1 / 2) (fun _ => (⌊v₀⌋₊ : ℝ) + 1 / 2)
    (fun _ => hα0) (fun _ => hβ0_pos)
  refine le_trans (add_le_add le_rfl hErr) ?_
  -- Step 4: arithmetic
  have hsum : ∑ a' ∈ Aset x N k lam, (((M₁ : ℝ) * M₂) *
      (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' + M₁ * (1 / Real.sqrt T + 2 * Λ₀)) =
      ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) *
        ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
      ((Aset x N k lam).card : ℝ) * (M₁ * (1 / Real.sqrt T + 2 * Λ₀)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro a' _; ring
  rw [hsum]
  have hW1 := inv_V_sum_le (x := x) (N := N) hadm
  have hW2 := inv_V_card_le (x := x) (N := N) hadm
  have hsTpos : 0 < L ^ (Z / 2) := Real.rpow_pos_of_pos hL0 _
  have hsT1 : 1 ≤ L ^ (Z / 2) := Real.one_le_rpow hL1 (by positivity)
  set K1 : ℝ := 1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T) with hK1
  set K2 : ℝ := 1 / Real.sqrt T + 2 * Λ₀ with hK2
  have hK1le : K1 ≤ 49 * L / L ^ (Z / 2) := by
    rw [hK1, hsqrtT]
    have : 1 + 48 * Λ₀ ≤ 49 * L := by linarith only [hΛ₀L, hL1]
    calc 1 / L ^ (Z / 2) + 48 * Λ₀ * (1 / L ^ (Z / 2)) = (1 + 48 * Λ₀) / L ^ (Z / 2) := by ring
      _ ≤ 49 * L / L ^ (Z / 2) := by gcongr
  have hK2le : K2 ≤ 3 * L := by
    rw [hK2, hsqrtT]
    have : 1 / L ^ (Z / 2) ≤ 1 := by rw [div_le_one hsTpos]; exact hsT1
    linarith only [this, hΛ₀L, hL1]
  have hK1pos : 0 ≤ K1 := by rw [hK1]; positivity
  have hK2pos : 0 ≤ K2 := by rw [hK2]; positivity
  set X : ℝ := (M₁ : ℝ) * M₂ with hX
  have hX0 : 0 ≤ X := by positivity
  have hM₁0 : (0 : ℝ) ≤ M₁ := by positivity
  set R : ℝ := L ^ (-(E / 2)) with hRdef
  have hR0 : 0 < R := Real.rpow_pos_of_pos hL0 _
  have hLC0 : 0 ≤ L ^ C := by positivity
  have hE1 : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
      ((Aset x N k lam).card : ℝ) * (M₁ * K2)) ≤
      L ^ C * (X * K1 * 1) + L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) := by
    have e : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
        ((Aset x N k lam).card : ℝ) * (M₁ * K2)) =
        L ^ C * (X * K1 * (‖Vc‖ * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a')) +
        L ^ C * ((‖Vc‖ * ((Aset x N k lam).card : ℝ)) * (M₁ * K2)) := by ring
    rw [e]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW1 (mul_nonneg hX0 hK1pos)) hLC0)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW2 (mul_nonneg hM₁0 hK2pos)) hLC0)
  have hpow1 : L ^ C * L * L * L = R * L ^ (Z / 2) := by
    rw [hRdef, ← Real.rpow_add hL0]
    have e1 : L ^ C * L * L * L = L ^ (C + 1 + 1 + 1) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    rw [e1]; congr 1; rw [hZ]; ring
  have hq : L ^ C * L / L ^ (Z / 2) = R / (L * L) := by
    rw [div_eq_div_iff hsTpos.ne' (by positivity), ← hpow1]; ring
  have hT1 : L ^ C * (X * K1 * 1) ≤ X * R / (2 * L) := by
    calc L ^ C * (X * K1 * 1) ≤ L ^ C * (X * (49 * L / L ^ (Z / 2))) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK1le hX0) hLC0
      _ = 49 * X * (L ^ C * L / L ^ (Z / 2)) := by ring
      _ = 49 * X * (R / (L * L)) := by rw [hq]
      _ = X * R / L * (49 / L) := by field_simp
      _ ≤ X * R / L * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ hL0]; linarith only [e98]
      _ = X * R / (2 * L) := by field_simp
  have hexpk : Real.exp (4 * (k : ℝ) * lam k) ≤ Real.exp (4 * (k : ℝ) * L ^ θ₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlamk (by positivity))
  have hM₁exp : (M₁ : ℝ) * Real.exp (δ * L) ≤ X := by
    have h1 : x ^ δ = Real.exp (δ * L) := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
    rw [hX, ← h1]; exact mul_le_mul_of_nonneg_left hM₂δ hM₁0
  have hq2 : 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) ≤ Real.exp (δ * L) * R := by
    have e1 : L ^ (C + E / 2 + 1 + 1) = (L ^ C * L * L) * L ^ (E / 2) := by
      rw [show C + E / 2 + 1 + 1 = (C + 1 + 1) + E / 2 by ring, Real.rpow_add hL0,
        Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    have e2 : L ^ (E / 2) * R = 1 := by
      rw [hRdef, ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
    have h3 := mul_le_mul_of_nonneg_right eexp hR0.le
    rw [e1] at h3
    calc 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) =
        6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R := by
          rw [show 6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R =
            6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * (L ^ (E / 2) * R) by ring, e2,
            mul_one]
      _ ≤ Real.exp (δ * L) * R := h3
  have hT2 : L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤ X * R / (2 * L) := by
    calc L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤
        L ^ C * (Real.exp (4 * (k : ℝ) * L ^ θ₂) * (M₁ * (3 * L))) := by
          apply mul_le_mul_of_nonneg_left _ hLC0
          exact mul_le_mul hexpk (mul_le_mul_of_nonneg_left hK2le hM₁0) (by positivity)
            (by positivity)
      _ = (6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂)) * M₁ / (2 * L) := by
          field_simp; ring
      _ ≤ (Real.exp (δ * L) * R) * M₁ / (2 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hq2 hM₁0
      _ = ((M₁ : ℝ) * Real.exp (δ * L)) * R / (2 * L) := by ring
      _ ≤ X * R / (2 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hM₁exp hR0.le
  have hΛ1 : 1 + Real.log (max 1 (T * ℓ)) ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀] at hΛ₀le; linarith only [hΛ₀le]
  have hSL : 1 ≤ Sbound k lam * Real.log L := by nlinarith only [hS1, hlogL]
  have hXR : X * R ≤ Sbound k lam * X * R * Real.log L := by
    have h0 : 0 ≤ X * R := mul_nonneg hX0 hR0.le
    nlinarith only [h0, hSL]
  calc (1 + Real.log (max 1 (T * ℓ))) * B + L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam,
        (1 : ℝ) / a' + ((Aset x N k lam).card : ℝ) * (M₁ * K2)) ≤
      (Z + 4) * Real.log L * B + (X * R / (2 * L) + X * R / (2 * L)) := by
        exact add_le_add (mul_le_mul_of_nonneg_right hΛ1 hB0) (le_trans hE1 (add_le_add hT1 hT2))
    _ ≤ ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L := by
        have hS0 : 0 ≤ Sbound k lam := by linarith only [hS1]
        have hl0 : (0 : ℝ) ≤ Real.log L := by linarith only [hlogL]
        have hiL : (0 : ℝ) ≤ 1 / L := by positivity
        have n1 : 0 ≤ (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (by linarith only [hZ4]) hC₀.le) hS0) hX0) hR0.le) hiL) hl0
        have n2 : 0 ≤ Sbound k lam * X * R * ς * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hS0 hX0) hR0.le) hς) hl0
        have h2 : X * R / (2 * L) + X * R / (2 * L) = X * R * (1 / L) := by field_simp; ring
        have hXR' := mul_le_mul_of_nonneg_right hXR hiL
        have expand : ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L =
            (Z + 4) * Real.log L * (C₀ * Sbound k lam * X * R * ς) +
            (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L +
            Sbound k lam * X * R * ς * Real.log L +
            Sbound k lam * X * R * Real.log L * (1 / L) := by ring
        rw [hBdef, expand, h2]
        linarith only [n1, n2, hXR']

/-! ### 3. Dyadic Type II bound on `T3` for constant windows and general `0 ≤ c ≤ 1` -/

open Classical in
/-- Constant-window function `F` for arbitrary cofactor weight `c : ℕ → ℝ`. -/
def Fconst (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (c : ℕ → ℝ) (u₀ v₀ : ℝ) (n : ℕ) : ℝ :=
  if u₀ ≤ (n : ℝ) ∧ (n : ℝ) ≤ v₀ then
    (1 / Vmass71 k lam) * ∑ a ∈ Aset71 k lam,
      if 0 < (n : ℤ) - N ∧ a ∣ ((n : ℤ) - N).toNat then c (((n : ℤ) - N).toNat / a) else 0
  else 0

private lemma Fconst_zero_of_lt {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {c : ℕ → ℝ} {u₀ v₀ x : ℝ}
    (hv₀ : v₀ ≤ x) {n : ℕ} (hn : x < (n : ℝ)) :
    Fconst N k lam c u₀ v₀ n = 0 := by
  unfold Fconst
  rw [ite_eq_right]
  intro h; linarith only [h.2, hv₀, hn]

private lemma Fconst_zero_of_small {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {c : ℕ → ℝ} {u₀ v₀ x : ℝ}
    (hu₀ : 4 * x ^ (3 / 4 : ℝ) ≤ u₀) {n : ℕ} (hn : (n : ℝ) < 4 * x ^ (3 / 4 : ℝ)) :
    Fconst N k lam c u₀ v₀ n = 0 := by
  unfold Fconst
  rw [ite_eq_right]
  intro h; linarith only [h.1, hu₀, hn]

private lemma Fconst_cplx {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {c : ℕ → ℝ} {u₀ v₀ : ℝ}
    (hAset : KcShiftTII.Aset x N k lam = Aset71 k lam)
    (hV : KcShiftTII.Vmass x N k lam = Vmass71 k lam) (n : ℕ) :
    (1 / (KcShiftTII.Vmass x N k lam : ℂ)) *
      ∑ a' ∈ (KcShiftTII.Aset x N k lam).filter (fun a' => 0 < (n : ℤ) - N ∧
          a' ∣ ((n : ℤ) - N).toNat ∧ u₀ ≤ (n : ℝ) ∧ (n : ℝ) ≤ v₀),
        ((c (((n : ℤ) - N).toNat / a') : ℝ) : ℂ) =
      ((Fconst N k lam c u₀ v₀ n : ℝ) : ℂ) := by
  classical
  rw [hAset, hV]
  unfold Fconst
  by_cases hwin : u₀ ≤ (n : ℝ) ∧ (n : ℝ) ≤ v₀
  · rw [ite_eq_left hwin]
    have hfilt : (Aset71 k lam).filter (fun a' => 0 < (n : ℤ) - N ∧
        a' ∣ ((n : ℤ) - N).toNat ∧ u₀ ≤ (n : ℝ) ∧ (n : ℝ) ≤ v₀) =
        (Aset71 k lam).filter (fun a' => 0 < (n : ℤ) - N ∧ a' ∣ ((n : ℤ) - N).toNat) := by
      ext a'; simp only [Finset.mem_filter, hwin, and_true]
    rw [hfilt, Finset.sum_filter]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun a' _ => by split_ifs <;> simp
  · rw [ite_eq_right hwin]
    have hemp : (Aset71 k lam).filter (fun a' => 0 < (n : ℤ) - N ∧
        a' ∣ ((n : ℤ) - N).toNat ∧ u₀ ≤ (n : ℝ) ∧ (n : ℝ) ≤ v₀) = ∅ := by
      apply Finset.filter_false_of_mem
      intro a' _ h; exact hwin ⟨h.2.2.1, h.2.2.2⟩
    rw [hemp, Finset.sum_empty, mul_zero, Complex.ofReal_zero]

private def betaRConst (x : ℝ) (N : ℤ) (z Vc L C : ℝ) (M₂ n : ℕ) : ℂ :=
  if M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
      (n = 1 ∨ z < (n.minFac : ℝ)) ∧ n ≤ Nat.floor x
  then ((L ^ (C - 1) * cV Vc n : ℝ) : ℂ) else 0

private lemma blockConst_eq {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {c : ℕ → ℝ} {u₀ v₀ : ℝ}
    (hN : N ≠ 0) (hx0 : 0 ≤ x) (hv₀ : v₀ ≤ x)
    (hAset : KcShiftTII.Aset x N k lam = Aset71 k lam)
    (hV : KcShiftTII.Vmass x N k lam = Vmass71 k lam)
    {z Vc L C : ℝ} (hz : (N.natAbs : ℝ) < z) (M₂ a b : ℕ) :
    (∑ m ∈ Finset.Ioc a b, (if m = 1 ∨ z < (m.minFac : ℝ)
        then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
        betaRConst x N z Vc L C M₂ n * (1 / (KcShiftTII.Vmass x N k lam : ℂ)) *
          ∑ a' ∈ (KcShiftTII.Aset x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
              a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧ u₀ ≤ ((m * n : ℕ) : ℝ) ∧
              ((m * n : ℕ) : ℝ) ≤ v₀),
            ((c ((((m * n : ℕ) : ℤ) - N).toNat / a') : ℝ) : ℂ)) =
      ((L ^ (C - 1) * ∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
        nuz z d * cV Vc r * Rz z r * Fconst N k lam c u₀ v₀ (d * r) : ℝ) : ℂ) := by
  classical
  have key : ∀ m ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc M₂ (2 * M₂),
      (if Nat.Coprime n N.natAbs then betaRConst x N z Vc L C M₂ n *
        (1 / (KcShiftTII.Vmass x N k lam : ℂ)) *
          ∑ a' ∈ (KcShiftTII.Aset x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
              a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧ u₀ ≤ ((m * n : ℕ) : ℝ) ∧
              ((m * n : ℕ) : ℝ) ≤ v₀),
            ((c ((((m * n : ℕ) : ℤ) - N).toNat / a') : ℝ) : ℂ) else 0) =
      ((L ^ (C - 1) * (cV Vc n * Rz z n * Fconst N k lam c u₀ v₀ (m * n)) : ℝ) : ℂ) := by
    intro m hm n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    by_cases hr : (n = 1 ∨ z < (n.minFac : ℝ)) ∧ n ≤ Nat.floor x
    · have hcop := rough_coprime hN hz hr.1
      rw [ite_eq_left hcop]
      have hb : betaRConst x N z Vc L C M₂ n = ((L ^ (C - 1) * cV Vc n : ℝ) : ℂ) := by
        unfold betaRConst; rw [ite_eq_left ⟨hn1, hn2, hcop, hr.1, hr.2⟩]
      have hRz : Rz z n = 1 := by unfold Rz; rw [ite_eq_left hr.1]
      rw [hb, hRz, mul_assoc, Fconst_cplx hAset hV (m * n)]
      push_cast; ring
    · have hb : betaRConst x N z Vc L C M₂ n = 0 := by
        unfold betaRConst; rw [ite_eq_right]; intro h; exact hr ⟨h.2.2.2.1, h.2.2.2.2⟩
      have hR0 : cV Vc n * Rz z n * Fconst N k lam c u₀ v₀ (m * n) = 0 := by
        by_cases hro : n = 1 ∨ z < (n.minFac : ℝ)
        · have hgt : Nat.floor x < n := by by_contra h; exact hr ⟨hro, by omega⟩
          have hxn : x < (n : ℝ) := (Nat.floor_lt hx0).mp hgt
          have hmn : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
            push_cast
            have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
            have hn0r : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            nlinarith only [hm1r, hn0r]
          rw [Fconst_zero_of_lt hv₀ (lt_of_lt_of_le hxn hmn), mul_zero]
        · have : Rz z n = 0 := by unfold Rz; rw [ite_eq_right hro]
          rw [this, mul_zero, zero_mul]
      rw [hR0, mul_zero, Complex.ofReal_zero, hb]
      split_ifs <;> simp
  have hRHS : ((L ^ (C - 1) * ∑ d ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
        nuz z d * cV Vc r * Rz z r * Fconst N k lam c u₀ v₀ (d * r) : ℝ) : ℂ) =
      ∑ m ∈ Finset.Ioc a b, ((nuz z m : ℝ) : ℂ) * ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
        ((L ^ (C - 1) * (cV Vc n * Rz z n * Fconst N k lam c u₀ v₀ (m * n)) : ℝ) : ℂ) := by
    push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hRHS]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hν : (if m = 1 ∨ z < (m.minFac : ℝ)
      then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) = ((nuz z m : ℝ) : ℂ) := by
    unfold nuz Rz; split_ifs <;> simp
  rw [hν, Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl fun n hn => key m hm n hn

open Classical in
set_option maxHeartbeats 2000000 in
theorem sharpTypeII_const
    (θ₂ ζ ι ϱ C E : ℝ) (k : ℕ)
    (hP : SharpParamHyp θ₂ ζ ι ϱ (1 / 11) C E ζ k) (hF2 : 3 ≤ Fpar C E ζ ζ)
    (N : ℤ) (hN : N ≠ 0) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ lam : ℕ → ℝ, Fam71 x k lam (sharpB0par (1 / 11) C E ζ ζ ι k) θ₂ →
    ∀ u₀ v₀ : ℝ, 4 * x ^ (3 / 4 : ℝ) ≤ u₀ → u₀ ≤ v₀ → v₀ ≤ x →
    ∀ c : ℕ → ℝ, (∀ w, 0 ≤ c w ∧ c w ≤ 1) →
    ∀ ς : ℝ, 0 ≤ ς →
      (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
        ∑ q ∈ Finset.Icc 1 (Nat.floor Q), (c q) ^ 2 ≤ ς ^ 2 * Q) →
      |T3 (Nat.floor x) (Real.exp (Real.log x ^ ζ)) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
          (Fconst N k lam c u₀ v₀)| ≤
        C' * Scl71 k lam * x * Real.log x ^ (2 - C - E / 2) *
          (ς + 1 / Real.log x) * Real.log (Real.log x) := by
  have hB0_2 := sharpB0par_ge_two hP
  obtain ⟨C₀, hC₀, x₀, hx₀, hBlk⟩ := sharpCor62ConstSigma θ₂ ζ ι ϱ (1 / 11) C E ζ k hP hF2 N hN
  obtain ⟨hθ, hθ2, hθζ, hζ1, h12, hι, hϱ1, hϱ2, _, _, hC, hE, _, hF, hk7, hιk⟩ := hP
  have hk : 1 ≤ k := by omega
  have hBp : 0 < sharpB0par (1 / 11) C E ζ ζ ι k := by linarith only [hB0_2]
  generalize hB₀eq : sharpB0par (1 / 11) C E ζ ζ ι k = B₀ at hB0_2 hBp hBlk ⊢
  clear hB₀eq
  obtain ⟨x₁, hx₁, hx₁'⟩ := HA.x_large (ζ := ζ) N hθ (by linarith only [hθ2]) hθζ hk
  refine ⟨6 * C₀, by positivity, max (max x₀ x₁) (Real.exp (((N.natAbs : ℝ) + 1) ^ 2)),
    le_trans hx₁ (le_trans (le_max_right _ _) (le_max_left _ _)), fun x hx => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx₃ : Real.exp (((N.natAbs : ℝ) + 1) ^ 2) ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hxpos, hL20, _, _, hLk⟩ := hx₁' x hxx₁
  intro lam hFam u₀ v₀ hu₀ huv₀ hv₀ c hc ς hς hcς
  set L := Real.log x with hLdef
  have he20 : (221 : ℝ) ≤ Real.exp 20 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 20 by norm_num); linarith only [this]
  have hL1 : 1 < L := by linarith only [hL20, he20]
  have hLpos : 0 < L := by linarith only [hL1]
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1.le
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp L; rw [hLdef, Real.exp_log hxpos] at this; linarith only [this, hL1]
  have hLN2 : ((N.natAbs : ℝ) + 1) ^ 2 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]; exact hxx₃
  have hFl : Family x k lam B₀ θ₂ := ⟨hFam.1, hFam.2.1, hFam.2.2⟩
  have hθ0 : 0 ≤ L ^ θ₂ := by positivity
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlamk : lam k ≤ L ^ θ₂ := hFam.2.1
  have h5 : Real.exp (2 * lam k) ≤ 5 * x := by
    have : 2 * lam k ≤ L := by
      have := le_mul_of_one_le_left hθ0 hkR; linarith only [this, hlamk, hLk, hθ0]
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith only [hxpos]
  have hsuml : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * L ^ θ₂ := by
    calc ∑ i ∈ Finset.Icc 1 k, lam i ≤ ∑ _i ∈ Finset.Icc 1 k, L ^ θ₂ :=
          Finset.sum_le_sum fun i hi => le_trans (HA.lam_mono hFl hBp hL1 i k
            (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 le_rfl) hlamk
      _ = (k : ℝ) * L ^ θ₂ := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hsuml0 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := Finset.sum_nonneg fun i hi =>
    le_trans (HA.lam_one_pos hFl hBp hL1).le (HA.lam_one_le hFl hBp hL1 i (Finset.mem_Icc.mp hi).1
      (Finset.mem_Icc.mp hi).2)
  have h5' : Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ 5 * x := by
    have : 2 * ∑ i ∈ Finset.Icc 1 k, lam i ≤ L := by
      have := mul_nonneg (show (0 : ℝ) ≤ k by positivity) hθ0
      linarith only [this, hsuml, hLk]
    calc Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith only [hxpos]
  have hAset := Aset_eq (N := N) hFl hBp hL1 hk h5 h5'
  have hVeq := Vmass_eq (N := N) hFl hBp hL1 h5
  set S := Sbound k lam with hSdef
  have hS0 : 0 ≤ S := by
    rw [hSdef]; unfold Sbound
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := div_nonneg hsuml0 this.le
    linarith only [this]
  set z := Real.exp (L ^ ζ) with hzdef
  have hzN : (N.natAbs : ℝ) < z := by
    have h1 : L ^ (1 / 2 : ℝ) ≤ L ^ ζ := Real.rpow_le_rpow_of_exponent_le hL1.le h12.le
    have h2 : (N.natAbs : ℝ) + 1 ≤ L ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le hLN2
    have h3 := Real.add_one_le_exp (L ^ ζ)
    linarith only [h1, h2, h3]
  set Vc : ℝ := x ^ (1 / 10 : ℝ) with hVc
  set M0 := Nat.floor Vc with hM0
  have h11 : 1 ≤ x ^ (1 / 11 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hM0R : x ^ (1 / 11 : ℝ) ≤ (M0 : ℝ) := by
    have e : x ^ (1 / 10 : ℝ) = x ^ (1 / 11 : ℝ) * x ^ (1 / 110 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have h110 : 2 ≤ x ^ (1 / 110 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]
      have := Real.add_one_le_exp (Real.log x * (1 / 110))
      linarith only [this, hL20, he20, hLdef]
    have hfl := Nat.sub_one_lt_floor Vc
    have : 2 * x ^ (1 / 11 : ℝ) ≤ Vc := by
      rw [hVc, e]
      have := mul_le_mul_of_nonneg_left h110 (show (0 : ℝ) ≤ x ^ (1 / 11 : ℝ) by positivity)
      linarith only [this]
    linarith only [hfl, this, h11]
  have hM01 : 1 ≤ M0 := by
    have : (0 : ℝ) < (M0 : ℝ) := by linarith only [h11, hM0R]
    exact_mod_cast this
  set X := Nat.floor x with hX
  have hXI : X ≤ M0 * 2 ^ X :=
    le_trans (Nat.lt_two_pow_self).le (Nat.le_mul_of_pos_left _ (by omega))
  set F := Fconst N k lam c u₀ v₀ with hFdef
  have hFbig : ∀ n : ℕ, x < (n : ℝ) → F n = 0 := fun n h => Fconst_zero_of_lt hv₀ h
  have hFsmall : ∀ n : ℕ, (n : ℝ) < 4 * x ^ (3 / 4 : ℝ) → F n = 0 :=
    fun n h => Fconst_zero_of_small hu₀ h
  have hfil : (Finset.Icc 1 X).filter (fun d : ℕ => Vc < (d : ℝ)) = Finset.Ioc M0 X := by
    ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    rw [show Vc < (d : ℝ) ↔ M0 < d from (Nat.floor_lt (by positivity)).symm]; omega
  have hzero : ∀ d r : ℕ, 1 ≤ d → 1 ≤ r → (X < d ∨ X < r) →
      nuz z d * cV Vc r * Rz z r * F (d * r) = 0 := by
    intro d r hd hr h; rw [hFbig _ (prod_gt hxpos.le hX hd hr h), mul_zero]
  have hT3 : T3 X z Vc Vc F = ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
      ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r) := by
    unfold T3; rw [hfil]
    have hsub : Finset.Ioc M0 X ⊆ Finset.Ioc M0 (M0 * 2 ^ X) := Finset.Ioc_subset_Ioc_right hXI
    have e1 : ∑ d ∈ Finset.Ioc M0 X, ∑ r ∈ Finset.Ioc M0 X,
        nuz z d * cV Vc r * Rz z r * F (d * r) =
        ∑ d ∈ Finset.Ioc M0 (M0 * 2 ^ X), ∑ r ∈ Finset.Ioc M0 (M0 * 2 ^ X),
        nuz z d * cV Vc r * Rz z r * F (d * r) := by
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d hd => ?_
        refine Finset.sum_subset hsub fun r hr hnr => ?_
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
        have : X < r := by
          by_contra h; exact hnr (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hr).1, by omega⟩)
        exact hzero d r hd1 hr1 (Or.inr this)
      · intro d hd hnd
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have : X < d := by
          by_contra h; exact hnd (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hd).1, by omega⟩)
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr1 : 1 ≤ r := by have := (Finset.mem_Ioc.mp hr).1; omega
        exact hzero d r hd1 hr1 (Or.inl this)
    rw [e1, dyadic_sum M0 _ X]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hin : ∀ d, ∑ r ∈ Finset.Ioc M0 (M0 * 2 ^ X), nuz z d * cV Vc r * Rz z r * F (d * r) =
        ∑ j ∈ Finset.range X, ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r) :=
      fun d => dyadic_sum M0 (fun r => nuz z d * cV Vc r * Rz z r * F (d * r)) X
    simp only [hin]
    exact Finset.sum_comm
  -- Bound each dyadic pair
  set Kc : ℝ := C₀ * S * L ^ (1 - C - E / 2) * (ς + 1 / L) * Real.log L with hKc
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]
    have h1 : 0 ≤ ς + 1 / L := by positivity
    positivity
  have hcc : ∀ w, ‖((c w : ℝ) : ℂ)‖ ≤ 1 := fun w => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc w).1]; exact (hc w).2
  have hccς : ∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
      ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖((c q : ℝ) : ℂ)‖ ^ 2 ≤ ς ^ 2 * Q := by
    intro Q hQ
    have heq : ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖((c q : ℝ) : ℂ)‖ ^ 2 =
        ∑ q ∈ Finset.Icc 1 (Nat.floor Q), (c q) ^ 2 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [heq]; exact hcς Q hQ
  have hu₀pos : 0 < u₀ := by
    have : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hxpos _; linarith only [this, hu₀]
  have hv₀5 : v₀ ≤ 5 * x := by linarith only [hv₀, hxpos]
  have hpair : ∀ i j : ℕ, |∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r)| ≤
      Kc * (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
        then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
    intro i j
    set M₁ := M0 * 2 ^ i with hM₁
    set M₂ := M0 * 2 ^ j with hM₂
    have hM₁R : ((M₁ : ℕ) : ℝ) = (M0 : ℝ) * 2 ^ i := by rw [hM₁]; push_cast; ring
    have hM₂R : ((M₂ : ℕ) : ℝ) = (M0 : ℝ) * 2 ^ j := by rw [hM₂]; push_cast; ring
    rw [← hM₁R, ← hM₂R]
    have hM₁ge : (M0 : ℝ) ≤ (M₁ : ℝ) := by rw [hM₁R]; exact M_ge M0 i
    have hM₂ge : (M0 : ℝ) ≤ (M₂ : ℝ) := by rw [hM₂R]; exact M_ge M0 j
    have hbox : ∀ d ∈ Finset.Ioc M₁ (2 * M₁), ∀ r ∈ Finset.Ioc M₂ (2 * M₂),
        (M₁ : ℝ) * (M₂ : ℝ) < ((d * r : ℕ) : ℝ) ∧
          ((d * r : ℕ) : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := fun d hd r hr => box_bounds hd hr
    by_cases hbig : (M₁ : ℝ) * (M₂ : ℝ) ≤ x
    swap
    · rw [ite_eq_right hbig, mul_zero]
      refine le_of_eq ?_; rw [abs_eq_zero]
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      rw [hFbig _ (lt_trans (not_le.mp hbig) (hbox d hd r hr).1), mul_zero]
    rw [ite_eq_left hbig]
    by_cases hsmall : x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ)
    swap
    · refine le_trans (le_of_eq ?_) (by positivity)
      rw [abs_eq_zero]
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      rw [hFsmall _ (by linarith only [(hbox d hd r hr).2, not_le.mp hsmall]), mul_zero]
    have hβ : ∀ n, ‖betaRConst x N z Vc L C M₂ n‖ ≤ L ^ C := by
      intro n; unfold betaRConst; split_ifs with hn
      · rw [Complex.norm_real, Real.norm_eq_abs]
        have hn1 : 1 ≤ n := by omega
        have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.2.2.2.2) (Nat.floor_le hxpos.le)
        have hcv0 := cV_nonneg Vc n
        have hcv : cV Vc n ≤ L := le_trans (cV_le_log Vc n)
          (Real.log_le_log (by exact_mod_cast hn1) hnx)
        have hLC0 : 0 ≤ L ^ (C - 1) := by positivity
        rw [abs_of_nonneg (mul_nonneg hLC0 hcv0)]
        calc L ^ (C - 1) * cV Vc n ≤ L ^ (C - 1) * L := mul_le_mul_of_nonneg_left hcv hLC0
          _ = L ^ C := by rw [Real.rpow_sub_one hLpos.ne']; field_simp
      · simp; positivity
    have hβs : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
        (ζ = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → betaRConst x N z Vc L C M₂ n = 0 := by
      intro n hn; unfold betaRConst; rw [ite_eq_right]
      intro h; exact hn ⟨h.1, h.2.1, h.2.2.1, Or.inr h.2.2.2.1⟩
    have hb := hBlk x hxx₀ lam hFl M₁ M₂
      ⟨le_trans hM0R hM₁ge, le_trans hM0R hM₂ge, hsmall, hbig, le_rfl, le_rfl, le_rfl, le_rfl⟩
      M₁ (2 * M₁) le_rfl le_rfl u₀ v₀ hu₀pos huv₀ hv₀5
      (betaRConst x N z Vc L C M₂) hβ hβs (fun w => ((c w : ℝ) : ℂ)) hcc ς hς hccς
    rw [blockConst_eq hN hxpos.le hv₀ hAset hVeq hzN M₂ M₁ (2 * M₁), Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at hb
    have hLC : 0 < L ^ (C - 1) := Real.rpow_pos_of_pos hLpos _
    have hR : C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * (ς + 1 / L) * Real.log L =
        L ^ (C - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by
      have e : L ^ (C - 1) * L ^ (1 - C - E / 2) = L ^ (-(E / 2)) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      rw [hKc]
      calc C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * (ς + 1 / L) * Real.log L
          = C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * (L ^ (C - 1) * L ^ (1 - C - E / 2)) *
              (ς + 1 / L) * Real.log L := by rw [e]
        _ = L ^ (C - 1) * (C₀ * S * L ^ (1 - C - E / 2) * (ς + 1 / L) * Real.log L *
              ((M₁ : ℝ) * (M₂ : ℝ))) := by ring
    exact le_of_mul_le_mul_left (by rw [← hR]; exact hb) hLC
  -- Sum over all dyadic boxes
  rw [hT3]
  have hsum := double_le (M0 : ℝ) x (by exact_mod_cast hM01) hx1 X
  calc |∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
        ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
          ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
            nuz z d * cV Vc r * Rz z r * F (d * r)|
      ≤ ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X, Kc *
          (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
            then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
        exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => hpair i j)
    _ = Kc * ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
          (if ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) ≤ x
            then ((M0 : ℝ) * 2 ^ i) * ((M0 : ℝ) * 2 ^ j) else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ ≤ Kc * (2 * x * (2 * L + 1)) := mul_le_mul_of_nonneg_left hsum hKc0
    _ ≤ Kc * (6 * x * L) := by
        apply mul_le_mul_of_nonneg_left _ hKc0
        have : 2 * x * (2 * L + 1) ≤ 2 * x * (3 * L) :=
          mul_le_mul_of_nonneg_left (by linarith only [hL1]) (by positivity)
        linarith only [this]
    _ = 6 * C₀ * Scl71 k lam * x * L ^ (2 - C - E / 2) * (ς + 1 / L) * Real.log L := by
        have e : L ^ (1 - C - E / 2) * L = L ^ (2 - C - E / 2) := by
          rw [← Real.rpow_add_one hLpos.ne']; congr 1; ring
        rw [hKc, hSdef]
        have hSeq : Sbound k lam = Scl71 k lam := rfl
        rw [hSeq]
        calc C₀ * Scl71 k lam * L ^ (1 - C - E / 2) * (ς + 1 / L) * Real.log L * (6 * x * L)
            = 6 * C₀ * Scl71 k lam * x * (L ^ (1 - C - E / 2) * L) * (ς + 1 / L) * Real.log L := by ring
          _ = 6 * C₀ * Scl71 k lam * x * L ^ (2 - C - E / 2) * (ς + 1 / L) * Real.log L := by rw [e]

/-! ### 4. Parameter instantiation for the 12 sharp thresholds of `Beta18` -/

lemma thetaN_gap_ge_one (r : Fin 12) :
    (2 * kThr r + 4) * thetaN r + 1 ≤ (kThr r - 6) * 2000 := by
  fin_cases r <;> decide

lemma thetaR_sharp_gap (r : Fin 12) :
    (1 : ℝ) / 2000 ≤ ((kThr r : ℝ) - 6) - (2 * (kThr r : ℝ) + 4) * thetaR r := by
  have hN := thetaN_gap_ge_one r
  have hR : ((2 * kThr r + 4 : ℕ) : ℝ) * (thetaN r : ℝ) + 1 ≤ ((kThr r - 6 : ℕ) : ℝ) * 2000 := by
    exact_mod_cast hN
  have hk7 := kThr_ge_seven r
  have hsub : ((kThr r - 6 : ℕ) : ℝ) = (kThr r : ℝ) - 6 := Nat.cast_sub (by omega)
  rw [hsub] at hR
  push_cast at hR
  unfold thetaR thetaQ
  push_cast
  linarith only [hR]

lemma thetaR_le_three_tenths (r : Fin 12) : thetaR r ≤ 3 / 10 := by
  have hN : thetaN r ≤ 600 := by fin_cases r <;> decide
  have hR : (thetaN r : ℝ) ≤ 600 := by exact_mod_cast hN
  unfold thetaR thetaQ
  push_cast
  linarith only [hR]

lemma thetaR_pos' (r : Fin 12) : 0 < thetaR r := by
  have hN := thetaN_pos r
  have hR : (0 : ℝ) < (thetaN r : ℝ) := by exact_mod_cast hN
  unfold thetaR thetaQ; push_cast; linarith only [hR]

lemma sharpParams_r (r : Fin 12) {g : ℝ} (hg0 : 0 < g) (hg : g ≤ 1 / 2000000) :
    SharpParamHyp (thetaR r) (1 - g) (1 - 2 * thetaR r - 2 * g) (1 - thetaR r - g)
      (1 / 11) g (5 + 2 * thetaR r) (1 - g) (kThr r) ∧
    3 ≤ Fpar g (5 + 2 * thetaR r) (1 - g) (1 - g) := by
  have hθ0 := thetaR_pos' r
  have hθ3 := thetaR_le_three_tenths r
  have hk7 := kThr_ge_seven r
  have hk18 := kThr_le_eighteen r
  have hkr7 : (7 : ℝ) ≤ (kThr r : ℝ) := by exact_mod_cast hk7
  have hkr18 : (kThr r : ℝ) ≤ 18 := by exact_mod_cast hk18
  have hgap := thetaR_sharp_gap r
  have hFeq : Fpar g (5 + 2 * thetaR r) (1 - g) (1 - g) = 3 + 2 * thetaR r + 6 * g := by
    unfold Fpar; ring
  have hιk : (1 - 2 * thetaR r - 2 * g) * (kThr r : ℝ) >
      2 * Fpar g (5 + 2 * thetaR r) (1 - g) (1 - g) := by
    rw [hFeq]
    have h1 : (2 * (kThr r : ℝ) + 12) * g ≤ 48 * (1 / 2000000 : ℝ) := by
      nlinarith only [hkr18, hg0, hg]
    have h2 : (1 - 2 * thetaR r - 2 * g) * (kThr r : ℝ) - 2 * (3 + 2 * thetaR r + 6 * g) =
        (((kThr r : ℝ) - 6) - (2 * (kThr r : ℝ) + 4) * thetaR r) -
          (2 * (kThr r : ℝ) + 12) * g := by ring
    linarith only [hgap, h1, h2]
  refine ⟨⟨hθ0, by linarith only [hθ3], by linarith only [hθ3, hg], by linarith only [hg0],
    by linarith only [hg], by linarith only [hθ3, hg], by linarith only [hg0],
    by linarith only [hg0], by norm_num, by norm_num, hg0, by linarith only [hθ0],
    Or.inr rfl, by rw [hFeq]; linarith only [hθ0, hg0], hk7, hιk⟩,
    by rw [hFeq]; linarith only [hθ0, hg0]⟩

/-- Final Type II bound for each threshold `r : Fin 12` at shift `N = -2` with uniform
roughness `z = exp(L^(1 - g))` (`0 < g ≤ 1/2000000`). -/
theorem sharpTypeII_for_r (r : Fin 12) {g : ℝ} (hg0 : 0 < g) (hg : g ≤ 1 / 2000000) :
    ∃ B_r : ℝ, 2 ≤ B_r ∧ ∃ C_r : ℝ, 0 < C_r ∧ ∃ x_r : ℝ, 3 ≤ x_r ∧ ∀ x : ℝ, x_r ≤ x →
    ∀ lam : ℕ → ℝ, Fam71 x (kThr r) lam B_r (thetaR r) →
    ∀ u₀ v₀ : ℝ, 4 * x ^ (3 / 4 : ℝ) ≤ u₀ → u₀ ≤ v₀ → v₀ ≤ x →
    ∀ c : ℕ → ℝ, (∀ w, 0 ≤ c w ∧ c w ≤ 1) →
    ∀ ς : ℝ, 0 ≤ ς →
      (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
        ∑ q ∈ Finset.Icc 1 (Nat.floor Q), (c q) ^ 2 ≤ ς ^ 2 * Q) →
      |T3 (Nat.floor x) (Real.exp (Real.log x ^ (1 - g))) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
          (Fconst (-2 : ℤ) (kThr r) lam c u₀ v₀)| ≤
        C_r * x * Real.log x ^ (-(1 / 2 : ℝ) - g) * (ς + 1 / Real.log x) *
          Real.log (Real.log x) := by
  obtain ⟨hP, hF2⟩ := sharpParams_r r hg0 hg
  set B_r := sharpB0par (1 / 11) g (5 + 2 * thetaR r) (1 - g) (1 - g)
    (1 - 2 * thetaR r - 2 * g) (kThr r) with hBr
  have hBr2 : 2 ≤ B_r := sharpB0par_ge_two hP
  obtain ⟨C', hC', x₀, hx₀, hmain⟩ := sharpTypeII_const (thetaR r) (1 - g)
    (1 - 2 * thetaR r - 2 * g) (1 - thetaR r - g) g (5 + 2 * thetaR r) (kThr r)
    hP hF2 (-2 : ℤ) (by decide)
  set K_r : ℝ := (kThr r : ℝ) / Real.log 2 + 3 with hKr
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKr_pos : 0 < K_r := by rw [hKr]; positivity
  refine ⟨B_r, hBr2, C' * K_r, mul_pos hC' hKr_pos, x₀, hx₀, ?_⟩
  intro x hx lam hFam u₀ v₀ hu₀ huv₀ hv₀ c hc ς hς hcς
  have hx3 : 3 ≤ x := le_trans hx₀ hx
  have hxpos : 0 < x := by linarith only [hx3]
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by
    rw [hLdef, Real.lt_log_iff_exp_lt hxpos]; linarith [Real.exp_one_lt_d9]
  have hLpos : 0 < L := by linarith only [hL1]
  have hScl : Scl71 (kThr r) lam ≤ K_r * L ^ thetaR r := by
    have hFl : Family x (kThr r) lam B_r (thetaR r) := ⟨hFam.1, hFam.2.1, hFam.2.2⟩
    have hBp : 0 < B_r := by linarith only [hBr2]
    have hsum : ∑ i ∈ Finset.Icc 1 (kThr r), lam i ≤ (kThr r : ℝ) * L ^ thetaR r := by
      calc ∑ i ∈ Finset.Icc 1 (kThr r), lam i ≤ ∑ _i ∈ Finset.Icc 1 (kThr r), L ^ thetaR r :=
            Finset.sum_le_sum fun i hi => le_trans (HA.lam_mono hFl hBp hL1 i (kThr r)
              (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 le_rfl) hFam.2.1
        _ = (kThr r : ℝ) * L ^ thetaR r := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hLθ1 : 1 ≤ L ^ thetaR r := Real.one_le_rpow hL1.le (thetaR_pos' r).le
    unfold Scl71
    rw [hKr]
    have hdiv : (∑ i ∈ Finset.Icc 1 (kThr r), lam i) / Real.log 2 ≤
        ((kThr r : ℝ) / Real.log 2) * L ^ thetaR r := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hsum hlog2.le
    linarith only [hdiv, hLθ1]
  have h1 := hmain x hx lam hFam u₀ v₀ hu₀ huv₀ hv₀ c hc ς hς hcς
  refine h1.trans ?_
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1.le
  have hexp : L ^ thetaR r * L ^ (2 - g - (5 + 2 * thetaR r) / 2) = L ^ (-(1 / 2 : ℝ) - g) := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  calc C' * Scl71 (kThr r) lam * x * L ^ (2 - g - (5 + 2 * thetaR r) / 2) *
        (ς + 1 / L) * Real.log L
      ≤ C' * (K_r * L ^ thetaR r) * x * L ^ (2 - g - (5 + 2 * thetaR r) / 2) *
          (ς + 1 / L) * Real.log L := by
        have hpos : 0 ≤ x * L ^ (2 - g - (5 + 2 * thetaR r) / 2) * (ς + 1 / L) * Real.log L := by
          positivity
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScl hC'.le) hpos
        linarith only [hmul]
    _ = (C' * K_r) * x * (L ^ thetaR r * L ^ (2 - g - (5 + 2 * thetaR r) / 2)) *
          (ς + 1 / L) * Real.log L := by ring
    _ = (C' * K_r) * x * L ^ (-(1 / 2 : ℝ) - g) * (ς + 1 / L) * Real.log L := by rw [hexp]

end Conjectures.Goldbach.KcOmegaShift2ExpJ60.SharpBlockII

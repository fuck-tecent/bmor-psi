import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.AssembleSigma
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Perron
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeII
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.SigmaPrimes
import Conjectures.Goldbach.KcShiftLem22RoughMoebiusCharacter
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.UnifDefs

/-!
# Uniform-in-shift Theorem 2.3 assembly, Perron step, and Type II bound

Adapts `KcShiftSharp.Wrap.PerronS` to the uniform shift regime `0 < |N| ≤ (log x)^β`:
* `KcShiftUnif.thm23hSigmaU_assemble`
* `KcShiftUnif.perronSigmaU` (using `KcShiftLem22RoughMoebiusCharacter` at `N = 1` and `A₀ + 1`)
* `KcShiftUnif.typeIIPartU_core` (using `x_large_unif` and `|N| ≤ L^β ≤ L^ζ' < exp(L^ζ')`)
-/

noncomputable section

open scoped BigOperators
open Finset Complex

namespace KcShiftUnif

open KcShiftTII KcShiftTII.HA KcShiftTII.F KcShiftP71 KcShiftP71.T2 KcShiftSharp

private lemma t_monoU {F₁ F₂ c₁ c₂ : ℝ} (h : F₁ ≤ F₂) :
    F₁ + min 1 ((1 / 2) * min (c₁ - F₁) (c₂ - F₁)) ≤
      F₂ + min 1 ((1 / 2) * min (c₁ - F₂) (c₂ - F₂)) := by
  have heq : F₂ + min 1 ((1 / 2) * min (c₁ - F₂) (c₂ - F₂)) =
      min (F₂ + 1) (min (F₂ + (1 / 2) * (c₁ - F₂)) (F₂ + (1 / 2) * (c₂ - F₂))) := by
    rw [min_add_add_left, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), min_add_add_left]
  rw [heq]
  have hL := min_le_left (1 : ℝ) ((1 / 2) * min (c₁ - F₁) (c₂ - F₁))
  have hR := min_le_right (1 : ℝ) ((1 / 2) * min (c₁ - F₁) (c₂ - F₁))
  have hm1 := min_le_left (c₁ - F₁) (c₂ - F₁)
  have hm2 := min_le_right (c₁ - F₁) (c₂ - F₁)
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

private lemma B0S_le_U {θ₂ ζ ι ϱ C E ζ' : ℝ} {k : ℕ} (hζ : ζ ≤ ζ') :
    B0parS (1 / 11) C E ζ' ζ' ι ϱ k ≤ B071S θ₂ ζ ι ϱ C E k := by
  have hF : Fpar C E ζ' ζ' ≤ Fpar C E ζ ζ := by unfold Fpar; linarith
  have ht : tparS C E ζ' ζ' ι ϱ k ≤ tparS C E ζ ζ ι ϱ k := by
    unfold tparS
    exact t_monoU (c₁ := (1 / 2) * (ι * (k : ℝ))) (c₂ := ι * (k : ℝ) - ϱ) hF
  simp only [B071S, B0parS, A2parS, A0parS]
  refine max_le_max (max_le_max ?_ ?_) ?_
  · linarith
  · linarith
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    linarith

theorem thm23hSigmaU_assemble (hsq : SquareSigmaUStmt) (hmaj : Prop33hUStmt) (hmin : Prop34hUStmt) :
    Thm23hSigmaUStmt := by
  intro β θ₂ ζ ι ϱ δ C E ζβ k hPU
  have hPU' := hPU
  obtain ⟨hP, hβpos, hβlt1, _, _⟩ := hPU'
  have hP' := hP
  obtain ⟨hθ, hθ2, hθζ, hζ1, _, _, _, _, hδ, hδ2, hC, hE, _, _, hk, _, _⟩ := hP'
  have hB₀ := (paramHypS_facts hP).2.2.2.2.2.2.2.2.2.2
  obtain ⟨x₁, hx₁, hS⟩ := hsq β θ₂ ζ δ C ζβ (B0parS δ C E ζ ζβ ι ϱ k) k hβpos hβlt1 hθ hθ2 hθζ
    hζ1 hδ hδ2 hC hB₀ hk
  obtain ⟨C3, hC3, x₃, _, h3⟩ := hmaj β θ₂ ζ ι ϱ δ C E ζβ k hPU bump0 cutoff0 isBump_bump0
    isCutoff_cutoff0
  obtain ⟨C4, hC4, x₄, _, h4⟩ := hmin β θ₂ ζ ι ϱ δ C E ζβ k hPU bump0 cutoff0 isBump_bump0
    isCutoff_cutoff0
  refine ⟨Real.sqrt 5 * Real.sqrt (C3 + C4), by positivity, max x₁ (max x₃ x₄),
    le_trans hx₁ (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : x₄ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  intro N hN hNbd lam M₁ M₂ a b c₂ d₂ α βc hD hM h hh c hc ς hς hcς
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  set L := Real.log x with hLdef
  set K : ℝ := (C3 + C4) * L ^ (-E) with hK
  have hK0 : 0 ≤ K := by positivity
  have hQ : ∀ j : ℕ, (AY x N k lam (2 ^ j)).Nonempty →
      QY x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc (2 ^ j) ≤
        K * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j := by
    intro j hne
    have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have e3 := h3 x hx3 N hN hNbd lam M₁ M₂ a b c₂ d₂ α βc hD hM h hh (2 ^ j) hY1 hne
    have e4 := h4 x hx4 N hN hNbd lam M₁ M₂ a b c₂ d₂ α βc hD h hh (2 ^ j) hY1 hne
    set Q := QY x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α βc (2 ^ j)
    set Qm := QmajY x N k lam bump0 cutoff0 (A0parS C E ζ ζβ ι ϱ k) h (Finset.Ioc a b)
      (Finset.Ioc c₂ d₂) α βc (2 ^ j)
    have h1 : Q ≤ ‖((Q : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self Q
    have h2 : ‖((Q : ℝ) : ℂ)‖ ≤ ‖((Q : ℝ) : ℂ) - Qm‖ + ‖Qm‖ := by
      have := norm_add_le (((Q : ℝ) : ℂ) - Qm) Qm
      simpa using this
    push_cast at e3 e4
    have : K * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j =
        C4 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j * L ^ (-E) +
        C3 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j * L ^ (-E) := by
      rw [hK]; ring
    rw [this]; linarith
  have hmain := hS x hx1 N hN hNbd lam M₁ M₂ a b c₂ d₂ α βc hD h hh c hc ς hς hcς K hK0 hQ
  refine le_trans hmain (le_of_eq ?_)
  have hsK : Real.sqrt K = Real.sqrt (C3 + C4) * L ^ (-(E / 2)) := by
    rw [hK, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (L ^ (-E)),
      ← Real.rpow_mul hLpos.le]
    congr 2; ring
  rw [hsK]; ring

open Classical in
set_option maxHeartbeats 8000000 in
/-- Uniform-in-shift Perron step with density factor `ς(c)`. -/
theorem perronSigmaU (hT23 : Thm23hSigmaUStmt) : Cor62SigmaUStmt := by
  intro β θ₂ ζ ι ϱ δ C E ζβ k hPU
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ := hT23 β θ₂ ζ ι ϱ δ C E ζβ k hPU
  have hPU' := hPU
  obtain ⟨hP, hβpos, hβlt1, _, _⟩ := hPU'
  have hP' := hP
  obtain ⟨hθ0, hθ1, hθζ, hζ1, hζh, hι, hϱ1, hϱ2, hδ, hδ2, hC, hE, hζβ, hF, hk, _h2F, _hFϱ⟩ := hP'
  obtain ⟨_, _, hFt, _, hA₀, _, _, _, _, _, hB₀2⟩ := paramHypS_facts hP
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htparS : 0 < tparS C E ζ ζβ ι ϱ k := by linarith
  have hA₁ : 0 < A1parS C E ζ ζβ ι ϱ k := by unfold A1parS; linarith
  have hB₀ : 0 < B0parS δ C E ζ ζβ ι ϱ k := by linarith
  obtain ⟨C₂, hC₂, x₁, hx₁, h22⟩ := Conjectures.Goldbach.KcShiftLem22RoughMoebiusCharacter δ
    (A0parS C E ζ ζβ ι ϱ k + 1) (A1parS C E ζ ζβ ι ϱ k + 1) ζ hδ (by linarith) (by linarith)
    (by linarith) hζ1 (1 : ℤ) one_ne_zero
  obtain ⟨L₀, hL₀⟩ := ev_bounds (2 * C + E + 6) (C + E / 2 + 1) δ θ₂ ζ C₂ (4 * (k : ℝ))
    (by positivity) hδ hθ0 hθζ (by linarith) (by positivity)
  refine ⟨(2 * C + E + 6 + 4) * C₀ + 1, by positivity, max (max x₀ x₁) (Real.exp L₀),
    le_trans hx₀ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx N hN hNbd lam hfam M₁ M₂ hR a b ha hb u v huv βc hβ hβs c hc ς hς hςc
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp L₀ ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₀ hxx₀
  have hxpos : 0 < x := by linarith
  have hLL₀ : L₀ ≤ Real.log x := by
    rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨e98, eC₂, eZ, eθ, eexp⟩ := hL₀ (Real.log x) hLL₀
  have hfam' := hfam
  obtain ⟨hlam1, hlamk, hlam7⟩ := hfam'
  obtain ⟨hM₁δ, hM₂δ, hX1, hX2, -, -, -, -⟩ := hR
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9
    linarith
  have hexpL : Real.exp L = x := Real.exp_log hxpos
  have hxδ : 1 ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hM₁r : (1 : ℝ) ≤ M₁ := le_trans hxδ hM₁δ
  have hM₂r : (1 : ℝ) ≤ M₂ := le_trans hxδ hM₂δ
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast hM₁r
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast hM₂r
  have hM₁x : (M₁ : ℝ) ≤ x := by nlinarith
  have hB₀L : B0parS δ C E ζ ζβ ι ϱ k ≤ B0parS δ C E ζ ζβ ι ϱ k * Real.log L :=
    le_mul_of_one_le_right hB₀.le hlogL
  have hadm : Adm k lam := ⟨by linarith, hlam7⟩
  have hcop : ∀ a' ∈ Aset x N k lam, ∀ m : ℕ, (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) →
      Nat.Coprime m a' := by
    intro a' ha' m hm
    rcases hm with h1 | h1
    · rw [h1]; exact Nat.coprime_one_left a'
    · have hA : InA x N k lam a' := (Finset.mem_filter.mp ha').2
      apply coprime_of_rough hadm hA
      have : Real.exp (2 * lam k) ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr (by linarith)
      linarith
  set Z : ℝ := 2 * C + E + 6 with hZ
  have hZ4 : 4 ≤ Z := by rw [hZ]; linarith
  set T : ℝ := L ^ Z with hT
  set ℓ : ℝ := L + 10 with hℓ
  set Λ₀ : ℝ := 2 + Real.log (max 1 (T * ℓ)) with hΛ₀
  have hTL : L ≤ T := by
    rw [hT]
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ Z := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hT4 : 4 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hℓ0 : 0 < ℓ := by rw [hℓ]; linarith
  have hTℓ1 : 1 ≤ T * ℓ := by nlinarith
  have hmaxTℓ : max 1 (T * ℓ) = T * ℓ := max_eq_right hTℓ1
  have hlogT : Real.log T = Z * Real.log L := Real.log_rpow hL0 Z
  have hlogℓ : Real.log ℓ ≤ 1 + Real.log L := by
    have h2L : ℓ ≤ 2 * L := by rw [hℓ]; linarith
    have := Real.log_le_log hℓ0 h2L
    rw [Real.log_mul (by norm_num) hL0.ne'] at this
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have hΛ₀le : Λ₀ ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀, hmaxTℓ, Real.log_mul hT0.ne' hℓ0.ne', hlogT]
    nlinarith
  have hΛ₀L : Λ₀ ≤ L := le_trans hΛ₀le eZ
  have hΛ₀0 : 0 ≤ Λ₀ := by
    rw [hΛ₀]
    have := Real.log_nonneg (le_max_left 1 (T * ℓ))
    linarith
  have hTx3 : T ≤ x ^ 3 := by
    rw [hT, Real.rpow_def_of_pos hL0, ← hexpL, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : Z * Real.log L ≤ L := le_trans (by nlinarith) eZ
    push_cast; nlinarith
  have hsqrtT : Real.sqrt T = L ^ (Z / 2) := by
    rw [Real.sqrt_eq_rpow, hT, ← Real.rpow_mul hL0.le]; ring_nf
  have hv0 : ∀ y, 0 ≤ v y := fun y => le_trans (huv y).1.le (huv y).2.1
  have hα : ∀ y, 0 < (⌈u y⌉₊ : ℝ) - 1 / 2 := by
    intro y
    have h1 : 1 ≤ ⌈u y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : (1 : ℝ) ≤ ⌈u y⌉₊ := by exact_mod_cast h1
    linarith
  have hβ0 : ∀ y, 0 < (⌊v y⌋₊ : ℝ) + 1 / 2 := fun y => by positivity
  have hαβ : ∀ y, (⌈u y⌉₊ : ℝ) - 1 / 2 ≤ (⌊v y⌋₊ : ℝ) + 1 / 2 := by
    intro y
    have h1 : ⌈u y⌉₊ ≤ ⌈v y⌉₊ := Nat.ceil_mono (huv y).2.1
    have h2 := Nat.ceil_le_floor_add_one (v y)
    have h3 : (⌈u y⌉₊ : ℝ) ≤ (⌊v y⌋₊ : ℝ) + 1 := by exact_mod_cast le_trans h1 h2
    linarith
  have hℓαβ : ∀ y, Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) - Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) ≤ ℓ := by
    intro y
    have hfl : (⌊v y⌋₊ : ℝ) ≤ 5 * x := le_trans (Nat.floor_le (hv0 y)) (huv y).2.2
    have h1 : Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) ≤ Real.log (6 * x) :=
      Real.log_le_log (hβ0 y) (by linarith)
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
    have h6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num); linarith
    have hc1 : (1 : ℝ) ≤ ⌈u y⌉₊ := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : Real.log (1 / 2) ≤ Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h3 : Real.log (1 / 2) = - Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    rw [hℓ]
    linarith
  set ν : ℕ → ℂ := fun m => if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
    ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0 with hν
  set Vc : ℂ := 1 / (Vmass x N k lam : ℂ) with hVc
  set F : (ℕ × ℕ) × ℕ → ℂ := fun i => ν i.1.1 * (βc i.1.2 * Vc *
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
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact (lam_pos hadm i hi.1 hi.2).le
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 := div_nonneg h1 h2.le
    linarith
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    have := Real.rpow_nonneg hL0.le (-(E / 2))
    have : (0 : ℝ) ≤ (M₁ : ℝ) * M₂ := by positivity
    have : 0 ≤ Sbound k lam := by linarith
    exact mul_nonneg (by positivity) hς
  have hLHS := lhs_eq a b M₂ (fun n => Nat.Coprime n N.natAbs) (Aset x N k lam) ν βc c Vc N u v hv0
  refine le_trans (le_of_eq (congrArg norm hLHS)) ?_
  have hB : ∀ t : ℝ, |t| ≤ T → ∀ h : ℕ → ℂ, (∀ y, ‖h y‖ ≤ 1) →
      ‖∑ i ∈ s, h i.2 * F i * ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t : ℂ))‖ ≤ B := by
    intro t ht h hh
    have htx : |t| ≤ x ^ 3 := le_trans ht hTx3
    refine le_trans (le_of_eq (congrArg norm (hB_eq a b M₂ (fun n => Nat.Coprime n N.natAbs)
      (Aset x N k lam) ν βc c h Vc N t))) ?_
    have hcoef : Coeffs x N C ζ ζβ a b M₂ (2 * M₂)
        (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0)
        (fun n => if Nat.Coprime n N.natAbs then βc n * (n : ℂ) ^ (I * (t : ℂ)) else 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m
        dsimp only
        split_ifs with hm
        · rw [norm_mul, norm_natCpow_le m (by omega) t, mul_one]
          have : ‖ν m‖ ≤ 1 := by simp only [hν]; exact norm_nu_le _ m
          linarith
        · rw [norm_zero]; linarith
      · intro n
        dsimp only
        split_ifs with hn
        · by_cases hn0 : n = 0
          · rw [hβs n (fun h' => absurd h'.1 (by omega)), zero_mul, norm_zero]; linarith
          · rw [norm_mul, norm_natCpow_le n (by omega) t, mul_one]; exact hβ n
        · rw [norm_zero]; linarith
      · intro m hm
        dsimp only
        split_ifs with h1
        · have : ν m = 0 := by
            simp only [hν]; rw [if_neg (fun h2 => hm ⟨h1.1, h1.2, h2⟩)]
          rw [this, zero_mul]
        · rfl
      · intro n hn
        dsimp only
        split_ifs with h1
        · rw [hβs n hn, zero_mul]
        · rfl
    have hcond : CondMStar x N (A0parS C E ζ ζβ ι ϱ k) (A1parS C E ζ ζβ ι ϱ k) M₁
        (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0) := by
      intro q _ ξ hq t' ht' u' v' hu' hv'
      have hNleL : (N.natAbs : ℝ) ≤ L := by
        calc (N.natAbs : ℝ) ≤ L ^ β := hNbd
          _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hβlt1.le
          _ = L := Real.rpow_one L
      have hq' : (q : ℝ) ≤ ((1 : ℤ).natAbs : ℝ) * Real.log x ^ (A0parS C E ζ ζβ ι ϱ k + 1) := by
        rw [← hLdef] at hq ⊢
        have h1abs : ((1 : ℤ).natAbs : ℝ) = 1 := by simp
        rw [h1abs, one_mul, Real.rpow_add hL0, Real.rpow_one]
        calc (q : ℝ) ≤ (N.natAbs : ℝ) * L ^ A0parS C E ζ ζβ ι ϱ k := hq
          _ ≤ L * L ^ A0parS C E ζ ζβ ι ϱ k :=
              mul_le_mul_of_nonneg_right hNleL (Real.rpow_nonneg hL0.le _)
          _ = L ^ A0parS C E ζ ζβ ι ϱ k * L := mul_comm _ _
      have key := h22 x hxx₁ M₁ hM₁δ hM₁x (max u' a) (min v' b) (le_max_of_le_left hu')
        (min_le_of_left_le hv') 0 le_rfl zero_le_one t htx q ξ hq' t' ht'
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
          simp only [hν]
          ring
        · rw [if_neg hab, if_neg hab]; ring
      · rw [show -(A1parS C E ζ ζβ ι ϱ k + 1) = -A1parS C E ζ ζβ ι ϱ k + -1 by ring,
          Real.rpow_add hL0, Real.rpow_neg_one]
        have hp : 0 ≤ (M₁ : ℝ) * L ^ (-A1parS C E ζ ζβ ι ϱ k) := by positivity
        have hc2 : C₂ * L⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hL0]; exact eC₂
        calc C₂ * (M₁ : ℝ) * (L ^ (-A1parS C E ζ ζβ ι ϱ k) * L⁻¹) =
            (C₂ * L⁻¹) * ((M₁ : ℝ) * L ^ (-A1parS C E ζ ζβ ι ϱ k)) := by ring
          _ ≤ 1 * ((M₁ : ℝ) * L ^ (-A1parS C E ζ ζβ ι ϱ k)) :=
            mul_le_mul_of_nonneg_right hc2 hp
          _ = _ := one_mul _
    exact hmain x hxx₀ N hN hNbd lam M₁ M₂ a b M₂ (2 * M₂) _ _
      ⟨hfam, ⟨hM₁δ, hM₂δ, hX1, hX2, ha, hb, le_rfl, le_rfl⟩, hcoef⟩ hcond h hh c hc ς hς hςc
  have hmem : ∀ i ∈ s, a < i.1.1 ∧ i.1.1 ≤ b ∧ M₂ < i.1.2 ∧ i.1.2 ≤ 2 * M₂ := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2.1.1, hi.1.2.1.2⟩
  have hvpos : ∀ i ∈ s, 0 < (fun i : (ℕ × ℕ) × ℕ => i.1.1 * i.1.2) i := by
    intro i hi
    obtain ⟨h1, -, h3, -⟩ := hmem i hi
    exact Nat.mul_pos (by omega) (by omega)
  have hPW := perron_weighted s (fun i => i.1.1 * i.1.2) (fun i => i.2) F
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hαβ ℓ hℓ0 hℓαβ
    hvpos (fun i _ => half_ne_sub _ _) (fun i _ => half_ne_add _ _) T B hT0 hB
  refine le_trans hPW ?_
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
        calc ‖ν m‖ * (‖βc n‖ * ‖Vc‖ * ‖c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖) ≤
            1 * (L ^ C * ‖Vc‖ * 1) := by
              apply mul_le_mul h1 _ (by positivity) zero_le_one
              apply mul_le_mul (mul_le_mul_of_nonneg_right h2 h4) h3 (norm_nonneg _)
              positivity
          _ = L ^ C * ‖Vc‖ := by ring
      · rw [if_neg hQ, mul_zero, mul_zero, norm_zero]
        split_ifs
        · exact hW0
        · exact le_rfl
    · have : ν m = 0 := by simp only [hν]; rw [if_neg hνm]
      rw [this, zero_mul, norm_zero]
      split_ifs
      · exact hW0
      · exact le_rfl
  have hApos : ∀ a' ∈ Aset x N k lam, 0 < a' := by
    intro a' ha'
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1
    omega
  have hErr := err_total M₁ M₂ a b hM₁1 ha hb N
    ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs)) (Aset x N k lam)
    (Finset.filter_subset _ _) hApos F (L ^ C * ‖Vc‖) (by positivity) hF T Λ₀ hT4 hΛ₀0
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hβ0
  refine le_trans (add_le_add le_rfl hErr) ?_
  have hsum : ∑ a' ∈ Aset x N k lam, (((M₁ : ℝ) * M₂) *
      (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' + M₁ * (1 / Real.sqrt T + 2 * Λ₀)) =
      ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) *
        ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
      ((Aset x N k lam).card : ℝ) * (M₁ * (1 / Real.sqrt T + 2 * Λ₀)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro a' _; ring
  rw [hsum]
  have hW1 := inv_V_sum_le (x := x) (N := N) hadm
  have hW2 := inv_V_card_le (x := x) (N := N) hadm
  have hsTpos : 0 < L ^ (Z / 2) := Real.rpow_pos_of_pos hL0 _
  have hsT1 : 1 ≤ L ^ (Z / 2) := Real.one_le_rpow hL1 (by positivity)
  set K1 : ℝ := 1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T) with hK1
  set K2 : ℝ := 1 / Real.sqrt T + 2 * Λ₀ with hK2
  have hK1le : K1 ≤ 49 * L / L ^ (Z / 2) := by
    rw [hK1, hsqrtT]
    have : 1 + 48 * Λ₀ ≤ 49 * L := by linarith
    calc 1 / L ^ (Z / 2) + 48 * Λ₀ * (1 / L ^ (Z / 2)) = (1 + 48 * Λ₀) / L ^ (Z / 2) := by ring
      _ ≤ 49 * L / L ^ (Z / 2) := by gcongr
  have hK2le : K2 ≤ 3 * L := by
    rw [hK2, hsqrtT]
    have : 1 / L ^ (Z / 2) ≤ 1 := by rw [div_le_one hsTpos]; exact hsT1
    linarith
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
          rw [div_le_iff₀ hL0]; linarith
      _ = X * R / (2 * L) := by field_simp
  have hexpk : Real.exp (4 * (k : ℝ) * lam k) ≤ Real.exp (4 * (k : ℝ) * L ^ θ₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlamk (by positivity))
  have hM₁exp : (M₁ : ℝ) * Real.exp (δ * L) ≤ X := by
    have h1 : x ^ δ = Real.exp (δ * L) := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
    rw [hX, ← h1]
    exact mul_le_mul_of_nonneg_left hM₂δ hM₁0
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
    rw [hΛ₀] at hΛ₀le; linarith
  have hSL : 1 ≤ Sbound k lam * Real.log L := by nlinarith
  have hXR : X * R ≤ Sbound k lam * X * R * Real.log L := by
    have h0 : 0 ≤ X * R := mul_nonneg hX0 hR0.le
    nlinarith
  calc (1 + Real.log (max 1 (T * ℓ))) * B + L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam,
        (1 : ℝ) / a' + ((Aset x N k lam).card : ℝ) * (M₁ * K2)) ≤
      (Z + 4) * Real.log L * B + (X * R / (2 * L) + X * R / (2 * L)) :=
        (add_le_add (mul_le_mul_of_nonneg_right hΛ1 hB0) (le_trans hE1 (add_le_add hT1 hT2)))
    _ ≤ ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L := by
        have hS0 : 0 ≤ Sbound k lam := by linarith
        have hl0 : (0 : ℝ) ≤ Real.log L := by linarith
        have hiL : (0 : ℝ) ≤ 1 / L := by positivity
        have n1 : 0 ≤ (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (by linarith) hC₀.le) hS0) hX0) hR0.le) hiL) hl0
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
        linarith

set_option maxHeartbeats 4000000 in
/-- Uniform-in-shift Type II part of Proposition 7.1 from `Cor62SigmaUStmt` and `SigmaPrimesHyp`. -/
theorem typeIIPartU_core (hC62 : Cor62SigmaUStmt) (hsig : KcShiftP71.T2.SigmaPrimesHyp) :
    TypeIIPartUStmt := by
  classical
  intro β θ₂ ζ ι ϱ C E ζ' k hHU hζ' hζ'1 hF'
  obtain ⟨hH, hβpos, hβlt1, hβζ, _, _, _⟩ := hHU
  obtain ⟨hθ, hθ2, hθζ, hζ1, hι, hϱ1, hϱ2, hC, hE, hF, hk, h2F, hFϱ⟩ := hH
  have h12 : 1 / 2 < ζ' := lt_of_le_of_lt (le_max_left _ _) hζ'
  have hθζ' : θ₂ < ζ' := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hζ'
  have hζζ' : ζ < ζ' := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hζ'
  have hβζ' : β < ζ' := lt_trans hβζ hζζ'
  have hP : ParamHypS θ₂ ζ' ι ϱ (1 / 11) C E ζ' k :=
    ⟨hθ, hθ2, hθζ', hζ'1, h12, hι, hϱ1, hϱ2, by norm_num, by norm_num, hC, hE, Or.inr rfl,
      by unfold Fpar; linarith, hk, by unfold Fpar; linarith, by unfold Fpar; linarith⟩
  have hPU : ParamHypU β θ₂ ζ' ι ϱ (1 / 11) C E ζ' k :=
    ⟨hP, hβpos, hβlt1, hβζ', by unfold Fpar; linarith⟩
  have hB0 := (paramHypS_facts hP).2.2.2.2.2.2.2.2.2.2
  obtain ⟨C₀, hC₀, x₀, _, hmain⟩ := hC62 β θ₂ ζ' ι ϱ (1 / 11) C E ζ' k hPU
  have hBlk : ∀ x : ℝ, x₀ ≤ x →
      ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ β →
      ∀ lam : ℕ → ℝ,
      Family x k lam (B0parS (1 / 11) C E ζ' ζ' ι ϱ k) θ₂ →
      ∀ M₁ M₂ : ℕ, x ^ (1 / 11 : ℝ) ≤ (M₁ : ℝ) → x ^ (1 / 11 : ℝ) ≤ (M₂ : ℝ) →
      x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
      ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
      ∀ βc : ℕ → ℂ, (∀ n, ‖βc n‖ ≤ Real.log x ^ C) →
      (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
        (ζ' = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ') < (n.minFac : ℝ))) → βc n = 0) →
      ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) → ∀ ς : ℝ, 0 ≤ ς →
      (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
      ‖∑ m ∈ Finset.Ioc M₁ (2 * M₁), (if m = 1 ∨ Real.exp (Real.log x ^ ζ') < (m.minFac : ℝ)
          then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          βc n * (1 / (KcShiftTII.Vmass x N k lam : ℂ)) *
            ∑ a' ∈ (AsetI x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
                a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧ u a' ≤ ((m * n : ℕ) : ℝ) ∧
                ((m * n : ℕ) : ℝ) ≤ v a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖ ≤
        C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) *
          (ς + 1 / Real.log x) * Real.log (Real.log x) := by
    intro x hx N hN hNbd lam hFl M₁ M₂ h1 h2 h3 h4 u v huv βc hβ hβs c hc ς hς hcς
    have key := hmain x hx N hN hNbd lam hFl M₁ M₂
      ⟨h1, h2, h3, h4, le_rfl, le_rfl, le_rfl, le_rfl⟩
      M₁ (2 * M₁) le_rfl le_rfl u v huv βc hβ hβs c hc ς hς hcς
    simpa only [AsetI_eq] using key
  obtain ⟨x₁, hx₁, hx₁'⟩ := x_large_unif (β := β) (θ₂ := θ₂) (ζ := ζ') (k := k)
    hβpos hβlt1 hθ (by linarith) hθζ' hk
  obtain ⟨x₂, _, hsig'⟩ := hsig
  refine ⟨18 * C₀, by positivity,
    max (max x₀ x₁) x₂,
    le_trans hx₁ (le_trans (le_max_right _ _) (le_max_left _ _)), fun x hx => ?_⟩
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx₂ : x₂ ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hxpos, hL20, _, _, hLk, _⟩ := hx₁' x hxx₁
  intro N hN _ hNbd lam hFam W u v hWJ
  set L := Real.log x with hLdef
  have he20 : (221 : ℝ) ≤ Real.exp 20 := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 20 by norm_num); linarith
  have hL1 : 1 < L := by linarith
  have hLpos : 0 < L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1.le
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp L; rw [hLdef, Real.exp_log hxpos] at this; linarith
  have hFl : Family x k lam (B0parS (1 / 11) C E ζ' ζ' ι ϱ k) θ₂ :=
    ⟨le_trans (mul_le_mul_of_nonneg_right (B0S_le_U hζζ'.le) hlogL0) hFam.1, hFam.2.1, hFam.2.2⟩
  have hBp : 0 < B0parS (1 / 11) C E ζ' ζ' ι ϱ k := by linarith
  have hθ0 : 0 ≤ L ^ θ₂ := by positivity
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlamk : lam k ≤ L ^ θ₂ := hFam.2.1
  have h5 : Real.exp (2 * lam k) ≤ 5 * x := by
    have : 2 * lam k ≤ L := by
      have := le_mul_of_one_le_left hθ0 hkR; linarith
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hsuml : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * L ^ θ₂ := by
    calc ∑ i ∈ Finset.Icc 1 k, lam i ≤ ∑ _i ∈ Finset.Icc 1 k, L ^ θ₂ :=
          Finset.sum_le_sum fun i hi => le_trans (lam_mono hFl hBp hL1 i k
            (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 le_rfl) hlamk
      _ = (k : ℝ) * L ^ θ₂ := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hsuml0 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := Finset.sum_nonneg fun i hi =>
    le_trans (lam_one_pos hFl hBp hL1).le (lam_one_le hFl hBp hL1 i (Finset.mem_Icc.mp hi).1
      (Finset.mem_Icc.mp hi).2)
  have h5' : Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ 5 * x := by
    have : 2 * ∑ i ∈ Finset.Icc 1 k, lam i ≤ L := by
      have := mul_nonneg (show (0 : ℝ) ≤ k by positivity) hθ0; linarith
    calc Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i) ≤ Real.exp L := Real.exp_le_exp.mpr this
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hAset := Aset_eq (N := N) hFl hBp hL1 hk h5 h5'
  have hVeq := Vmass_eq (N := N) hFl hBp hL1 h5
  set S := Sbound k lam with hSdef
  have hS0 : 0 ≤ S := by
    rw [hSdef]; unfold Sbound
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have := div_nonneg hsuml0 this.le
    linarith
  set z := Real.exp (L ^ ζ') with hzdef
  have hzN : (N.natAbs : ℝ) < z := by
    have h1 : L ^ β ≤ L ^ ζ' := Real.rpow_le_rpow_of_exponent_le hL1.le hβζ'.le
    have h2 : L ^ ζ' + 1 ≤ Real.exp (L ^ ζ') := Real.add_one_le_exp (L ^ ζ')
    have hNb : (N.natAbs : ℝ) ≤ L ^ β := hNbd
    rw [hzdef]
    linarith
  set Vc : ℝ := x ^ (1 / 10 : ℝ) with hVc
  set M0 := Nat.floor Vc with hM0
  have h11 : 1 ≤ x ^ (1 / 11 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hM0R : x ^ (1 / 11 : ℝ) ≤ (M0 : ℝ) := by
    have e : x ^ (1 / 10 : ℝ) = x ^ (1 / 11 : ℝ) * x ^ (1 / 110 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have h110 : 2 ≤ x ^ (1 / 110 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos]
      have := Real.add_one_le_exp (Real.log x * (1 / 110)); linarith
    have hfl := Nat.sub_one_lt_floor Vc
    have : 2 * x ^ (1 / 11 : ℝ) ≤ Vc := by
      rw [hVc, e]
      have := mul_le_mul_of_nonneg_left h110 (show (0 : ℝ) ≤ x ^ (1 / 11 : ℝ) by positivity)
      linarith
    linarith
  have hM01 : 1 ≤ M0 := by
    have : (0 : ℝ) < (M0 : ℝ) := by linarith
    exact_mod_cast this
  set X := Nat.floor x with hX
  have hXI : X ≤ M0 * 2 ^ X :=
    le_trans (Nat.lt_two_pow_self).le (Nat.le_mul_of_pos_left _ (by omega))
  set F := F71 x N k lam W u v with hFdef
  have hFbig : ∀ n : ℕ, x < (n : ℝ) → F n = 0 := fun n h => F71_zero_of_lt hWJ h
  have hFsmall : ∀ n : ℕ, (n : ℝ) < 4 * x ^ (3 / 4 : ℝ) → F n = 0 :=
    fun n h => F71_zero_of_small hWJ h
  have hfil : (Finset.Icc 1 X).filter (fun d : ℕ => Vc < (d : ℝ)) = Finset.Ioc M0 X := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    rw [show Vc < (d : ℝ) ↔ M0 < d from (Nat.floor_lt (by positivity)).symm]
    omega
  have hzero : ∀ d r : ℕ, 1 ≤ d → 1 ≤ r → (X < d ∨ X < r) →
      nuz z d * cV Vc r * Rz z r * F (d * r) = 0 := by
    intro d r hd hr h
    rw [hFbig _ (prod_gt hxpos.le hX hd hr h), mul_zero]
  have hT3 : T3 X z Vc Vc F = ∑ i ∈ Finset.range X, ∑ j ∈ Finset.range X,
      ∑ d ∈ Finset.Ioc (M0 * 2 ^ i) (2 * (M0 * 2 ^ i)),
        ∑ r ∈ Finset.Ioc (M0 * 2 ^ j) (2 * (M0 * 2 ^ j)),
          nuz z d * cV Vc r * Rz z r * F (d * r) := by
    unfold T3
    rw [hfil]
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
          by_contra h
          exact hnr (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hr).1, by omega⟩)
        exact hzero d r hd1 hr1 (Or.inr this)
      · intro d hd hnd
        have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
        have : X < d := by
          by_contra h
          exact hnd (Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hd).1, by omega⟩)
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
  set Kc : ℝ := 3 * C₀ * S * L ^ (1 / 2 - C - E / 2) * Real.log L with hKc
  have hKc0 : 0 ≤ Kc := by positivity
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
    · rw [if_neg hbig, mul_zero]
      refine le_of_eq ?_
      rw [abs_eq_zero]
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      rw [hFbig _ (lt_trans (not_le.mp hbig) (hbox d hd r hr).1), mul_zero]
    rw [if_pos hbig]
    by_cases hsmall : x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ)
    swap
    · refine le_trans (le_of_eq ?_) (by positivity)
      rw [abs_eq_zero]
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun r hr => ?_
      rw [hFsmall _ (by linarith [(hbox d hd r hr).2, not_le.mp hsmall]), mul_zero]
    set u' : ℕ → ℝ := fun a => if a ∈ Aset71 k lam then u a else 1 with hu'
    set v' : ℕ → ℝ := fun a => if a ∈ Aset71 k lam then v a else 1 with hv'
    have hx34 : 0 < x ^ (3 / 4 : ℝ) := by positivity
    have huv : ∀ a', 0 < u' a' ∧ u' a' ≤ v' a' ∧ v' a' ≤ 5 * x := by
      intro a'
      simp only [hu', hv']
      split_ifs with ha
      · obtain ⟨h1, h2, h3⟩ := hWJ.2.2 a' ha
        exact ⟨by linarith, h2, by linarith⟩
      · exact ⟨one_pos, le_rfl, by linarith⟩
    have hβ : ∀ n, ‖betaR x N z Vc L C M₂ n‖ ≤ L ^ C := by
      intro n
      unfold betaR
      split_ifs with hn
      · rw [Complex.norm_real, Real.norm_eq_abs]
        have hn1 : 1 ≤ n := by omega
        have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.2.2.2.2) (Nat.floor_le hxpos.le)
        have hcv0 := cV_nonneg Vc n
        have hcv : cV Vc n ≤ L := le_trans (cV_le_log Vc n)
          (Real.log_le_log (by exact_mod_cast hn1) hnx)
        have hLC : 0 ≤ L ^ (C - 1) := by positivity
        rw [abs_of_nonneg (mul_nonneg hLC hcv0)]
        calc L ^ (C - 1) * cV Vc n ≤ L ^ (C - 1) * L := mul_le_mul_of_nonneg_left hcv hLC
          _ = L ^ C := by rw [Real.rpow_sub_one hLpos.ne']; field_simp
      · simp; positivity
    have hβs : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
        (ζ' = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → betaR x N z Vc L C M₂ n = 0 := by
      intro n hn
      unfold betaR
      rw [if_neg]
      intro h
      exact hn ⟨h.1, h.2.1, h.2.2.1, Or.inr h.2.2.2.1⟩
    have hc : ∀ w, ‖cP W w‖ ≤ 1 := by
      intro w; unfold cP; split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hWJ.1 w).1]; exact (hWJ.1 w).2
      · simp
    have hς : 0 ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by positivity
    have hcς := hsig' x hxx₂ W hWJ.1
    have hb := hBlk x hxx₀ N hN hNbd lam hFl M₁ M₂ (le_trans hM0R hM₁ge) (le_trans hM0R hM₂ge)
      hsmall hbig u' v' huv (betaR x N z Vc L C M₂) hβ hβs (cP W) hc _ hς hcς
    rw [AsetI_eq, block_eq hN hxpos.le hWJ hAset hVeq (fun a ha => by simp [hu', ha])
      (fun a ha => by simp [hv', ha]) hzN M₂ M₁ (2 * M₁), Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hLpos _)] at hb
    set Bk := ∑ d ∈ Finset.Ioc M₁ (2 * M₁), ∑ r ∈ Finset.Ioc M₂ (2 * M₂),
      nuz z d * cV Vc r * Rz z r * F (d * r) with hBk
    have hLinv : 1 / L ≤ L ^ (-(1 / 2 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL1.le (by norm_num)
    have hX0 : 0 ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
    have hR : C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) *
        (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) * Real.log L ≤
        L ^ (C - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by
      have e : L ^ (C - 1) * L ^ (1 / 2 - C - E / 2) = L ^ (-(E / 2)) * L ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
      have hpos : 0 ≤ C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L := by
        positivity
      calc C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) *
            (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) * Real.log L
          = (C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L) *
            (2 * L ^ (-(1 / 2 : ℝ)) + 1 / L) := by ring
        _ ≤ (C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L) *
            (3 * L ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left (by linarith) hpos
        _ = 3 * C₀ * S * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log L *
            (L ^ (-(E / 2)) * L ^ (-(1 / 2 : ℝ))) := by ring
        _ = L ^ (C - 1) * (Kc * ((M₁ : ℝ) * (M₂ : ℝ))) := by rw [← e, hKc]; ring
    have hLC : 0 < L ^ (C - 1) := Real.rpow_pos_of_pos hLpos _
    exact le_of_mul_le_mul_left (le_trans hb hR) hLC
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
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
    _ = 18 * C₀ * Scl71 k lam * x * L ^ (3 / 2 - C - E / 2) * Real.log L := by
        have e : L ^ (1 / 2 - C - E / 2) * L = L ^ (3 / 2 - C - E / 2) := by
          rw [← Real.rpow_add_one hLpos.ne']; congr 1; ring
        rw [hKc, ← e, hSdef]
        unfold Sbound Scl71
        ring

end KcShiftUnif

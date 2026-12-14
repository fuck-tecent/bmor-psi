import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-
Proof by Zhengwang Luo, Xidan Song and contributors to Buchstab Switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/External/CharacterSums/DirichletGRH.lean
Directory layout and source formatting adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.External

def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

def ExplicitPrimeInAPPremise : Prop :=
  DirichletLNonvanishingRightOfHalf →
    ∀ (x d a : ℕ), 4 * 10 ^ 18 ≤ x → 3 ≤ d → d ^ 2 ≤ x → Nat.Coprime a d →
      ∃ main err : ℝ,
        0 ≤ err ∧
        |(((Finset.Icc 1 x).filter (fun p => p.Prime ∧ p % d = a % d)).card : ℝ) - main| ≤ err

noncomputable def primeCountingAP (x : ℝ) (d a : ℕ) : ℕ :=
  ((Finset.range (Nat.floor x + 1)).filter fun p => p.Prime ∧ Nat.ModEq d p a).card

noncomputable def offsetLogIntegral (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / Real.log t

noncomputable def c_pi (X₂ li2 : ℝ) : ℝ :=
  3 / (8 * Real.pi) +
  (6 + 1 / Real.pi) / (4 * Real.log X₂) +
  6 / (Real.log X₂) ^ 2 +
  li2 / (Real.sqrt X₂ * Real.log X₂)

def GrenieMolteniAPBound (X₂ c : ℝ) : Prop :=
  ∀ x : ℝ, X₂ ≤ x → ∀ d a : ℕ, 3 ≤ d → (d : ℝ) ≤ Real.sqrt x → Nat.Coprime a d →
    |(primeCountingAP x d a : ℝ) - offsetLogIntegral x / (Nat.totient d : ℝ)| ≤
      c * Real.sqrt x * Real.log x

def JSLemma51Premise (li2 : ℝ) : Prop :=
  DirichletLNonvanishingRightOfHalf →
    ∀ X₂ : ℝ, 4 * 10 ^ 18 ≤ X₂ → GrenieMolteniAPBound X₂ (c_pi X₂ li2)

theorem c_pi_nonneg {X₂ li2 : ℝ} (hX₂ : 1 < X₂) (hli2 : 0 ≤ li2) :
    0 ≤ c_pi X₂ li2 := by
  have hlog : 0 < Real.log X₂ := Real.log_pos hX₂
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : 0 < Real.sqrt X₂ := Real.sqrt_pos.mpr (lt_trans zero_lt_one hX₂)
  unfold c_pi
  positivity

theorem c_pi_antitoneOn_Ioi_one {li2 : ℝ} (hli2 : 0 ≤ li2) :
    AntitoneOn (fun X₂ => c_pi X₂ li2) (Set.Ioi 1) := by
  intro x hx y hy hxy
  have hx1 : (1 : ℝ) < x := hx
  have hy1 : (1 : ℝ) < y := hy
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogy : 0 < Real.log y := Real.log_pos hy1
  have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log (lt_trans zero_lt_one hx1) hxy
  have hsqrtx : 0 < Real.sqrt x := Real.sqrt_pos.mpr (lt_trans zero_lt_one hx1)
  have hsqrt_le : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold c_pi
  have h2 : (6 + 1 / Real.pi) / (4 * Real.log y) ≤ (6 + 1 / Real.pi) / (4 * Real.log x) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  have h3 : 6 / (Real.log y) ^ 2 ≤ 6 / (Real.log x) ^ 2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have h4 : li2 / (Real.sqrt y * Real.log y) ≤ li2 / (Real.sqrt x * Real.log x) := by
    apply div_le_div_of_nonneg_left hli2 (mul_pos hsqrtx hlogx)
    exact mul_le_mul hsqrt_le hlog_le hlogx.le (Real.sqrt_nonneg y)
  linarith

theorem c_pi_antitoneOn {li2 : ℝ} (hli2 : 0 ≤ li2) :
    AntitoneOn (fun X₂ => c_pi X₂ li2) (Set.Ici (4 * (10 : ℝ) ^ 18)) := by
  refine (c_pi_antitoneOn_Ioi_one hli2).mono ?_
  intro x hx
  have h1 : (1 : ℝ) < 4 * (10 : ℝ) ^ 18 := by norm_num
  exact lt_of_lt_of_le h1 hx

theorem JSLemma51Premise.toExplicitPrimeInAPPremise {li2 : ℝ} (hli2 : 0 ≤ li2)
    (hJS : JSLemma51Premise li2) : ExplicitPrimeInAPPremise := by
  intro hGRH x d a hx hd hd2 hcop
  have hx_real : 4 * (10 : ℝ) ^ 18 ≤ (x : ℝ) := by exact_mod_cast hx
  have hd_real : (d : ℝ) ≤ Real.sqrt (x : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg d) (Nat.cast_nonneg x)]
    exact_mod_cast hd2
  have hbound := hJS hGRH (x : ℝ) hx_real (x : ℝ) le_rfl d a hd hd_real hcop
  have hx1 : (1 : ℝ) < (x : ℝ) := lt_of_lt_of_le (by norm_num) hx_real
  refine ⟨offsetLogIntegral (x : ℝ) / (Nat.totient d : ℝ),
    c_pi (x : ℝ) li2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ), ?_, ?_⟩
  · have hc := c_pi_nonneg hx1 hli2
    have hlog := (Real.log_pos hx1).le
    have hsqrt := Real.sqrt_nonneg (x : ℝ)
    positivity
  · have hset :
        (Finset.Icc 1 x).filter (fun p => p.Prime ∧ p % d = a % d) =
          (Finset.range (Nat.floor (x : ℝ) + 1)).filter
            (fun p => p.Prime ∧ Nat.ModEq d p a) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.floor_natCast,
        Nat.lt_succ_iff, Nat.ModEq]
      constructor
      · rintro ⟨⟨_, hpx⟩, hp, hmod⟩
        exact ⟨hpx, hp, hmod⟩
      · rintro ⟨hpx, hp, hmod⟩
        exact ⟨⟨hp.one_lt.le, hpx⟩, hp, hmod⟩
    simpa [primeCountingAP, hset] using hbound

noncomputable def chebyshevPsiChi (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x), (ArithmeticFunction.vonMangoldt n : ℂ) * χ n

def IndividualChiGRHPremise (C : ℝ) : Prop :=
  DirichletLNonvanishingRightOfHalf →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → ∀ x : ℝ, 2 ≤ x →
        ‖chebyshevPsiChi q χ x‖ ≤ C * Real.sqrt x * (Real.log ((q : ℝ) * x)) ^ 2

end BuchstabSwitchingK2.External

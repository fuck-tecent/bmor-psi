import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ByContra
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit

/- The minimum denominator in each zero-free estimate is positive.
   Choosing a quarter of it keeps the whole region to the right of the critical line. -/
namespace ZetaDesk

theorem trig (θ : ℝ) :
    3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 ∧
      0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  rw [Real.cos_two_mul]
  constructor
  · ring
  · nlinarith [sq_nonneg (1 + Real.cos θ)]

private theorem zeta_ne_zero_at_width (rh : RiemannHypothesis) {s : ℂ} (h1 : s ≠ 1)
    {b B : ℝ} (hb : 0 < b) (hB : b ≤ B) (hσ : 1 - (b / 4) / B ≤ s.re) :
    riemannZeta s ≠ 0 := by
  have hwidth : (b / 4) / B ≤ (1 : ℝ) / 4 :=
    (div_le_iff₀ (hb.trans_le hB)).2 (by linarith)
  have hright : 1 / 2 < s.re := by linarith
  intro hz
  apply (ne_of_gt hright)
  refine rh s hz ?_ h1
  rintro ⟨n, hn⟩
  have hre := congrArg Complex.re hn
  norm_num [Complex.mul_re] at hre
  linarith [show 0 ≤ (n : ℝ) by positivity]

theorem regions (rh : RiemannHypothesis) :
    (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 →
      1 - c / Real.log (|s.im| + 3) ≤ s.re → riemannZeta s ≠ 0) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 3 ≤ |s.im| →
      1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) *
        (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re → riemannZeta s ≠ 0) := by
  have hone : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).2 Real.exp_one_lt_three
  have hlog : 0 < Real.log 3 := by linarith
  constructor
  · refine ⟨Real.log 3 / 4, div_pos hlog (by norm_num), ?_⟩
    intro s hs hσ
    have hheight : (3 : ℝ) ≤ |s.im| + 3 := by linarith [abs_nonneg s.im]
    exact zeta_ne_zero_at_width rh hs hlog (Real.log_le_log (by norm_num) hheight) hσ
  · let D := fun t : ℝ => (Real.log t) ^ ((2 : ℝ) / 3) *
        (Real.log (Real.log t)) ^ ((1 : ℝ) / 3)
    have hloglog : 0 < Real.log (Real.log 3) := Real.log_pos hone
    have hD : 0 < D 3 :=
      mul_pos (Real.rpow_pos_of_pos hlog _) (Real.rpow_pos_of_pos hloglog _)
    refine ⟨D 3 / 4, div_pos hD (by norm_num), ?_⟩
    intro s ht hσ
    have h1 : s ≠ 1 := by
      rintro rfl
      norm_num at ht
    have hmono : Real.log 3 ≤ Real.log |s.im| := Real.log_le_log (by norm_num) ht
    have hmono₂ := Real.log_le_log hlog hmono
    have hden : D 3 ≤ D |s.im| :=
      mul_le_mul (Real.rpow_le_rpow hlog.le hmono (by norm_num))
        (Real.rpow_le_rpow hloglog.le hmono₂ (by norm_num))
        (Real.rpow_pos_of_pos hloglog _).le (Real.rpow_pos_of_pos (hlog.trans_le hmono) _).le
    exact zeta_ne_zero_at_width rh h1 hD hden hσ

end ZetaDesk

/- A nontrivial zero has finite analytic order. Its first nonzero
   iterated derivative occurs exactly at that order. -/
theorem ZetaDesk.zeroMultiplicity (ρ : ℂ) (hpos : 0 < ρ.im) (hz : riemannZeta ρ = 0) :
    1 ≤ analyticOrderNatAt riemannZeta ρ ∧
      (∀ k : ℕ, k < analyticOrderNatAt riemannZeta ρ → iteratedDeriv k riemannZeta ρ = 0) ∧
      iteratedDeriv (analyticOrderNatAt riemannZeta ρ) riemannZeta ρ ≠ 0 := by
  have hρ1 : ρ ≠ 1 := by
    intro h
    simp [h] at hpos
  have hρ : ρ ∈ ({1} : Set ℂ)ᶜ := by simpa using hρ1
  have htwo : analyticOrderAt riemannZeta (2 : ℂ) = 0 :=
    (analyticOn_riemannZeta 2 (by simp)).analyticOrderAt_eq_zero.mpr
      (riemannZeta_ne_zero_of_one_le_re Nat.one_le_ofNat)
  have hfinite : analyticOrderAt riemannZeta ρ ≠ ⊤ :=
    analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
      (x := (2 : ℂ)) (by simp) hρ (by simp [htwo])
  have hder := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analyticOn_riemannZeta ρ hρ)).mp
    (Nat.cast_analyticOrderNatAt hfinite).symm
  refine ⟨Nat.one_le_iff_ne_zero.mpr ?_, hder⟩
  intro hzero
  apply hder.2
  simpa [hzero] using hz

/- Above height three use the verified explicit counting formula.
   Below three filter the finite set at height three and use log two
   to absorb the bound on the compact interval into the same constant. -/
open scoped BigOperators

namespace ZetaDesk

theorem counting
    (count :
      ∀ T : ℝ, 3 ≤ T → ∃ Z : Finset ℂ,
        (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) ∧
        |((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) -
          ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8)| ≤
          0.2 * Real.log T + 5)
    (multiplicity : ∀ ρ : ℂ, 0 < ρ.im → riemannZeta ρ = 0 →
      1 ≤ analyticOrderNatAt riemannZeta ρ ∧
      (∀ k : ℕ, k < analyticOrderNatAt riemannZeta ρ → iteratedDeriv k riemannZeta ρ = 0) ∧
      iteratedDeriv (analyticOrderNatAt riemannZeta ρ) riemannZeta ρ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∃ (Z : Finset ℂ) (mult : ℂ → ℕ),
      (∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 1 ≤ mult ρ ∧
        riemannZeta ρ = 0 ∧ (∀ k : ℕ, k < mult ρ → iteratedDeriv k riemannZeta ρ = 0) ∧
        iteratedDeriv (mult ρ) riemannZeta ρ ≠ 0) ∧
      (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ T → riemannZeta ρ = 0 → ρ ∈ Z) ∧
      |(∑ ρ ∈ Z, (mult ρ : ℝ)) -
        (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))| ≤ C * Real.log T := by
  classical
  let A : ℝ := 2 * Real.pi
  let D : ℝ := 2 * Real.pi * Real.exp 1
  let mainTerm (T : ℝ) := T / A * Real.log (T / D)
  let L := Real.log (2 / D)
  let U := Real.log (3 / D)
  let R := 3 / A * (|L| + |U|)
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hR : 0 ≤ R :=
    mul_nonneg (div_nonneg (by norm_num) hA.le) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hlocal (T : ℝ) (h2 : 2 ≤ T) (h3 : T ≤ 3) : |mainTerm T| ≤ R := by
    have hlo : L ≤ Real.log (T / D) :=
      Real.log_le_log (div_pos (by norm_num) hD) (div_le_div_of_nonneg_right h2 hD.le)
    have hTpos : 0 < T := by linarith
    have hhi : Real.log (T / D) ≤ U :=
      Real.log_le_log (div_pos hTpos hD) (div_le_div_of_nonneg_right h3 hD.le)
    have hlog : |Real.log (T / D)| ≤ |L| + |U| := by
      apply abs_le.mpr
      constructor
      · linarith only [hlo, neg_le_abs L, abs_nonneg U]
      · linarith only [hhi, le_abs_self U, abs_nonneg L]
    dsimp only [mainTerm, R]
    rw [abs_mul, abs_of_nonneg (div_nonneg hTpos.le hA.le)]
    exact mul_le_mul (div_le_div_of_nonneg_right h3 hA.le) hlog (abs_nonneg _)
      (div_nonneg (by norm_num) hA.le)
  obtain ⟨S, hS, _⟩ := count 3 le_rfl
  let N := ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let B := N + R + 6
  have hB : 6 ≤ B := by dsimp only [B]; linarith only [hN, hR]
  have hB0 : 0 ≤ B := by linarith only [hB]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + B / Real.log 2, by positivity, ?_⟩
  intro T hT
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog2T : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hscale : Real.log T + B ≤ (1 + B / Real.log 2) * Real.log T := by
    rw [add_mul, one_mul]
    apply add_le_add_right
    calc
      B = B / Real.log 2 * Real.log 2 := (div_mul_cancel₀ B hlog2.ne').symm
      _ ≤ B / Real.log 2 * Real.log T :=
        mul_le_mul_of_nonneg_left hlog2T (div_nonneg hB0 hlog2.le)
  obtain ⟨Z, hZ, hbound⟩ : ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) ∧
      |(∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ)) - mainTerm T| ≤ Real.log T + B := by
    by_cases h3 : 3 ≤ T
    · obtain ⟨Z, hZ, hraw⟩ := count T h3
      refine ⟨Z, hZ, ?_⟩
      have hmain : |(∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ)) -
          (mainTerm T + 7 / 8)| ≤ 0.2 * Real.log T + 5 := by
        simpa only [Nat.cast_sum, mainTerm, A, D] using hraw
      obtain ⟨hlo, hhi⟩ := abs_le.mp hmain
      exact abs_le.mpr ⟨by linarith only [hlo, hlogT, hB], by linarith only [hhi, hlogT, hB]⟩
    · have hT3 : T ≤ 3 := le_of_lt (lt_of_not_ge h3)
      let Z := S.filter (fun ρ : ℂ => ρ.im ≤ T)
      refine ⟨Z, ?_, ?_⟩
      · intro s
        change s ∈ S.filter _ ↔ _
        rw [Finset.mem_filter, hS]
        constructor
        · rintro ⟨⟨ha, hb, hc, _, he⟩, hd⟩
          exact ⟨ha, hb, hc, hd, he⟩
        · rintro ⟨ha, hb, hc, hd, he⟩
          exact ⟨⟨ha, hb, hc, hd.trans hT3, he⟩, hd⟩
      · have hsum : (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ N :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
        have hzero : 0 ≤ ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        obtain ⟨hlo, hhi⟩ := abs_le.mp (hlocal T hT hT3)
        dsimp only [B]
        exact abs_le.mpr ⟨by linarith only [hhi, hzero, hN, hlogT],
          by linarith only [hlo, hsum, hlogT]⟩
  refine ⟨Z, analyticOrderNatAt riemannZeta, ?_, ?_, hbound.trans hscale⟩
  · intro ρ hρ
    obtain ⟨ha, hb, hi, ht, hz⟩ := (hZ ρ).mp hρ
    obtain ⟨hm, hvan, hfirst⟩ := multiplicity ρ hi hz
    exact ⟨ha, hb, hi, ht, hm, hz, hvan, hfirst⟩
  · intro ρ ha hb hi ht hz
    exact (hZ ρ).mpr ⟨ha, hb, hi, ht, hz⟩

end ZetaDesk

theorem Conjectures.Goldbach.ZetaZeroFreeRegionAndVinogradovKorobov : ((∀ θ : ℝ, 3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 ∧ 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ)) ∧ (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 → 1 - c / Real.log (|s.im| + 3) ≤ s.re → riemannZeta s ≠ 0) ∧ (∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∃ (Z : Finset ℂ) (mult : ℂ → ℕ), (∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ 1 ≤ mult ρ ∧ riemannZeta ρ = 0 ∧ (∀ k : ℕ, k < mult ρ → iteratedDeriv k riemannZeta ρ = 0) ∧ iteratedDeriv (mult ρ) riemannZeta ρ ≠ 0) ∧ (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ T → riemannZeta ρ = 0 → ρ ∈ Z) ∧ |(∑ ρ ∈ Z, (mult ρ : ℝ)) - (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1))| ≤ C * Real.log T) ∧ (∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 3 ≤ |s.im| → 1 - c / ((Real.log |s.im|) ^ ((2 : ℝ) / 3) * (Real.log (Real.log |s.im|)) ^ ((1 : ℝ) / 3)) ≤ s.re → riemannZeta s ≠ 0)) := by
  obtain ⟨hlog, hvk⟩ := ZetaDesk.regions riemannHypothesis
  exact ⟨ZetaDesk.trig, hlog, ZetaDesk.counting Conjectures.Goldbach.ZetaZeroCountExplicit ZetaDesk.zeroMultiplicity, hvk⟩

import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart001
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart003
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart005
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart006
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart007
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart012
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart013
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart019
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart020

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.HarperScales -/
section HarperUnit98
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace RMF

noncomputable def harperOffset (D : ℕ) (x : ℝ) : ℝ :=
  Int.fract (Real.log (Real.log x)) + (D : ℝ) - 1

noncomputable def harperBlockCount (D : ℕ) (x : ℝ) : ℕ :=
  ⌊Real.log (Real.log x)⌋₊ - D

lemma abs_le_one_third_of_mul_log_le {x σ η : ℝ}
    (hL0 : 0 < Real.log x) (hL : 3 * η ≤ Real.log x) (hσ : |σ| * Real.log x ≤ η) :
    |σ| ≤ 1 / 3 := by
  nlinarith [abs_nonneg σ]

lemma sub_one_le_harperOffset (D : ℕ) (x : ℝ) : (D : ℝ) - 1 ≤ harperOffset D x := by
  have := Int.fract_nonneg (Real.log (Real.log x))
  rw [harperOffset]
  linarith

lemma harperOffset_lt_natCast (D : ℕ) (x : ℝ) : harperOffset D x < (D : ℝ) := by
  have := Int.fract_lt_one (Real.log (Real.log x))
  rw [harperOffset]
  linarith

lemma le_harperOffset_of_le {ϑ₀ : ℝ} {D : ℕ} (x : ℝ) (hD : ϑ₀ ≤ (D : ℝ) - 1) :
    ϑ₀ ≤ harperOffset D x :=
  le_trans hD (sub_one_le_harperOffset D x)

lemma le_ceil_add_one_sub_one (ϑ₀ : ℝ) : ϑ₀ ≤ ((⌈ϑ₀⌉₊ + 5 : ℕ) : ℝ) - 1 := by
  have := Nat.le_ceil ϑ₀
  push_cast
  linarith

lemma le_ceil_add_sub_one (ϑ₀ : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ϑ₀ ≤ ((⌈ϑ₀⌉₊ + k : ℕ) : ℝ) - 1 := by
  have hc := Nat.le_ceil ϑ₀
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  push_cast
  linarith

lemma cast_harperBlockCount {D : ℕ} {x : ℝ} (hx : (D : ℝ) ≤ Real.log (Real.log x)) :
    (harperBlockCount D x : ℝ) = (⌊Real.log (Real.log x)⌋₊ : ℝ) - (D : ℝ) := by
  have hDf : D ≤ ⌊Real.log (Real.log x)⌋₊ := Nat.le_floor hx
  rw [harperBlockCount, Nat.cast_sub hDf]

lemma harperBlockCount_add_one_add_offset {D : ℕ} {x : ℝ}
    (hx : (D : ℝ) ≤ Real.log (Real.log x)) :
    (harperBlockCount D x : ℝ) + 1 + harperOffset D x = Real.log (Real.log x) := by
  have h0 : (0 : ℝ) ≤ Real.log (Real.log x) := le_trans (Nat.cast_nonneg D) hx
  have hfl : (⌊Real.log (Real.log x)⌋₊ : ℝ) = (⌊Real.log (Real.log x)⌋ : ℝ) :=
    natCast_floor_eq_intCast_floor h0
  have hadd := Int.floor_add_fract (Real.log (Real.log x))
  rw [cast_harperBlockCount hx, harperOffset, hfl]
  linarith

theorem blockScale_harperOffset_top {D : ℕ} {x : ℝ} (hx1 : 1 < x)
    (hxD : (D : ℝ) ≤ Real.log (Real.log x)) :
    blockScale (harperOffset D x) (harperBlockCount D x + 1) = x := by
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hx0 : (0 : ℝ) < x := by linarith
  have hcast : ((harperBlockCount D x + 1 : ℕ) : ℝ) + harperOffset D x
      = Real.log (Real.log x) := by
    push_cast
    linarith [harperBlockCount_add_one_add_offset hxD]
  rw [blockScale, hcast, Real.exp_log hlx, Real.exp_log hx0]

theorem blockScale_harperOffset_last {D : ℕ} {x : ℝ} (hx1 : 1 < x)
    (hxD : (D : ℝ) ≤ Real.log (Real.log x)) :
    blockScale (harperOffset D x) (harperBlockCount D x) = x ^ (Real.exp 1)⁻¹ := by
  rw [← blockScale_rpow_inv_exp_one, blockScale_harperOffset_top hx1 hxD]

theorem blockCutoff_harperOffset {D : ℕ} {x : ℝ} (hx1 : 1 < x)
    (hxD : (D : ℝ) ≤ Real.log (Real.log x)) :
    blockCutoff (harperOffset D x) (harperBlockCount D x) = ⌊x⌋₊ + 1 := by
  rw [blockCutoff, blockScale_harperOffset_top hx1 hxD]

theorem log_blockScale_harperOffset_top {D : ℕ} {x : ℝ} (hx1 : 1 < x)
    (hxD : (D : ℝ) ≤ Real.log (Real.log x)) :
    Real.log (blockScale (harperOffset D x) (harperBlockCount D x + 1)) = Real.log x := by
  rw [blockScale_harperOffset_top hx1 hxD]

theorem exists_harperThreshold_of_blockCount (D n₀ : ℕ) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      1 < x ∧ (D : ℝ) ≤ Real.log (Real.log x) ∧ n₀ ≤ harperBlockCount D x := by
  refine ⟨Real.exp (Real.exp ((D : ℝ) + (n₀ : ℝ))), fun x hx => ?_⟩
  have hn₀0 : (0 : ℝ) ≤ (n₀ : ℝ) := Nat.cast_nonneg n₀
  have hinner : (0 : ℝ) < Real.exp ((D : ℝ) + (n₀ : ℝ)) := Real.exp_pos _
  have hx1 : 1 < x := by
    have hone : (1 : ℝ) < Real.exp (Real.exp ((D : ℝ) + (n₀ : ℝ))) := by
      linarith [Real.add_one_le_exp (Real.exp ((D : ℝ) + (n₀ : ℝ)))]
    linarith
  
  have hlx : Real.exp ((D : ℝ) + (n₀ : ℝ)) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos (Real.exp ((D : ℝ) + (n₀ : ℝ)))) hx
    rwa [Real.log_exp] at this
  have hllx : (D : ℝ) + (n₀ : ℝ) ≤ Real.log (Real.log x) := by
    have := Real.log_le_log hinner hlx
    rwa [Real.log_exp] at this
  have hDlog : (D : ℝ) ≤ Real.log (Real.log x) := by linarith
  have hfloor : D + n₀ ≤ ⌊Real.log (Real.log x)⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    linarith
  have hcount : n₀ ≤ harperBlockCount D x := by
    rw [harperBlockCount]
    omega
  exact ⟨hx1, hDlog, hcount⟩

theorem le_const_proposition5_harper_of_steinhaus.{u} {ϑ₀ : ℝ} {n₀ : ℕ} {a₀ α A : ℝ}
    (H :
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (ϑ σ η a : ℝ) (d n : ℕ) (s : ℂ) (hf : ℕ → ℝ),
          ϑ₀ ≤ ϑ → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ Real.exp d →
          |σ| * Real.log (blockScale ϑ (n + 1)) ≤ η →
          a₀ ≤ a → 2 * d ≤ n → n₀ ≤ n - d →
          (∀ j, 1 ≤ j → j ≤ n - d → |hf j| ≤ 10 * Real.log j) →
            α * min 1 (a / Real.sqrt ((n - d : ℕ) : ℝ))
                ≤ ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω)
                      (blockCutoff ϑ n) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) (n - d)
                      (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
              ∧ ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω)
                      (blockCutoff ϑ n) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub ϑ m,
                        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) (n - d)
                      (fun j => -a - blockSlope 125 * j) (fun j => a + j + hf j))).toReal
                  ≤ A * min 1 (a / Real.sqrt ((n - d : ℕ) : ℝ))) :
    ∀ D : ℕ, ⌈ϑ₀⌉₊ + 5 ≤ D → ∀ d : ℕ, ∃ x₀ : ℝ,
    ∀ (Ω' : Type u) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
      IsSteinhausPrimeValues Y ν →
      ∀ (x σ η a : ℝ) (s : ℂ) (hf : ℕ → ℝ),
        x₀ ≤ x → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ Real.exp d →
        |σ| * Real.log x ≤ η → a₀ ≤ a →
        (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
          α * min 1 (a / Real.sqrt ((harperBlockCount D x - d : ℕ) : ℝ))
              ≤ ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω) (⌊x⌋₊ + 1) s ν)
                  (barrierEvent
                    (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                      localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
                    (harperBlockCount D x - d)
                    (fun j => -a - blockSlope 125 * j)
                    (fun j => a + j + hf j))).toReal
            ∧ ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω) (⌊x⌋₊ + 1) s ν)
                  (barrierEvent
                    (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                      localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
                    (harperBlockCount D x - d)
                    (fun j => -a - blockSlope 125 * j)
                    (fun j => a + j + hf j))).toReal
                ≤ A * min 1 (a / Real.sqrt ((harperBlockCount D x - d : ℕ) : ℝ)) := by
  intro D hD d
  obtain ⟨x₀, hx₀⟩ := exists_harperThreshold_of_blockCount D (max (2 * d) (n₀ + d))
  refine ⟨x₀, ?_⟩
  intro Ω' _ Y ν hY x σ η a s hf hx hres hσ0 hη0 hηE hσ ha hhf
  obtain ⟨hx1, hDlog, hcount⟩ := hx₀ x hx
  have h2d : 2 * d ≤ harperBlockCount D x := le_trans (le_max_left _ _) hcount
  have hn₀ : n₀ ≤ harperBlockCount D x - d := by omega
  have hϑ : ϑ₀ ≤ harperOffset D x := by
    refine le_harperOffset_of_le x ?_
    have h1 : ϑ₀ ≤ ((⌈ϑ₀⌉₊ + 5 : ℕ) : ℝ) - 1 := le_ceil_add_one_sub_one ϑ₀
    have h2 : ((⌈ϑ₀⌉₊ + 5 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    linarith
  have hσ' : |σ| * Real.log (blockScale (harperOffset D x)
      (harperBlockCount D x + 1)) ≤ η := by
    rw [log_blockScale_harperOffset_top hx1 hDlog]
    exact hσ
  have hcut : blockCutoff (harperOffset D x) (harperBlockCount D x)
      = ⌊x⌋₊ + 1 := blockCutoff_harperOffset hx1 hDlog
  have hmain := H Ω' Y ν hY (harperOffset D x) σ η a d
    (harperBlockCount D x) s hf hϑ hres hσ0 hη0 hηE hσ' ha h2d hn₀ hhf
  rwa [hcut] at hmain

theorem exists_const_proposition5_harper_of_top :
    ∃ (D₀ : ℕ) (a₀ α A : ℝ), 4 ≤ D₀ ∧ 0 < α ∧ 0 < A ∧
      ∀ D : ℕ, D₀ ≤ D → ∀ d : ℕ, ∃ x₀ : ℝ,
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (s : ℂ) (hf : ℕ → ℝ),
          x₀ ≤ x → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ Real.exp d →
          |σ| * Real.log x ≤ η → a₀ ≤ a →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            α * min 1 (a / Real.sqrt ((harperBlockCount D x - d : ℕ) : ℝ))
                ≤ ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω) (⌊x⌋₊ + 1) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
                      (harperBlockCount D x - d)
                      (fun j => -a - blockSlope 125 * j)
                      (fun j => a + j + hf j))).toReal
              ∧ ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω) (⌊x⌋₊ + 1) s ν)
                    (barrierEvent
                      (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                        localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω))
                      (harperBlockCount D x - d)
                      (fun j => -a - blockSlope 125 * j)
                      (fun j => a + j + hf j))).toReal
                  ≤ A * min 1 (a / Real.sqrt ((harperBlockCount D x - d : ℕ) : ℝ)) := by
  obtain ⟨ϑ₀, n₀, a₀, α, A, hα, hA, H⟩ := exists_const_proposition5_steinhaus_of_top
  exact ⟨⌈ϑ₀⌉₊ + 5, a₀, α, A, by omega, hα, hA,
    le_const_proposition5_harper_of_steinhaus H⟩

theorem exists_const_freeStart_barrier_harper_le_of_le (E₀ : ℝ) (hE₀ : 0 ≤ E₀) :
    ∃ (D n₀ : ℕ) (x₀ a₀ C : ℝ), 4 ≤ D ∧ 0 < C ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (r : ℕ) (s : ℂ) (hf : ℕ → ℝ),
          x₀ ≤ x → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
          |σ| * Real.log x ≤ η → a₀ ≤ a → 1 ≤ a →
          1 ≤ r → r ≤ harperBlockCount D x → (r : ℝ) ≤ a / 4 + 1 →
          n₀ ≤ harperBlockCount D x - r →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x → |hf j| ≤ 10 * Real.log j) →
            ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω) (⌊x⌋₊ + 1) s ν)
                {ω | ∀ j, r ≤ j → j ≤ harperBlockCount D x →
                  walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                    localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) j ω
                    ∈ Set.Icc (-a - blockSlopeOf E₀ 125 * (j : ℝ))
                        (a + (j : ℝ) + hf j)}).toReal
              ≤ C * min 1 (a / Real.sqrt ((harperBlockCount D x : ℝ) - r)) := by
  obtain ⟨ϑ₀, n₀, a₀, C, hC, H⟩ := exists_const_freeStart_barrier_le_of_le E₀ hE₀
  obtain ⟨x₀, hx₀⟩ := exists_harperThreshold_of_blockCount (⌈ϑ₀⌉₊ + 5) n₀
  refine ⟨⌈ϑ₀⌉₊ + 5, n₀, x₀, a₀, C, by omega, hC, ?_⟩
  intro Ω' _ Y ν hY x σ η a r s hf hx hres hσ0 hη0 hηE hσ ha ha1 hr1 hrn hra hn₀ hhf
  obtain ⟨hx1, hDlog, hcount⟩ := hx₀ x hx
  have hϑ : ϑ₀ ≤ harperOffset (⌈ϑ₀⌉₊ + 5) x :=
    le_harperOffset_of_le x (le_ceil_add_sub_one ϑ₀ 5 (by norm_num))
  have hσ' : |σ| * Real.log (blockScale (harperOffset (⌈ϑ₀⌉₊ + 5) x)
      (harperBlockCount (⌈ϑ₀⌉₊ + 5) x + 1)) ≤ η := by
    rw [log_blockScale_harperOffset_top hx1 hDlog]
    exact hσ
  have hcut : blockCutoff (harperOffset (⌈ϑ₀⌉₊ + 5) x) (harperBlockCount (⌈ϑ₀⌉₊ + 5) x)
      = ⌊x⌋₊ + 1 := blockCutoff_harperOffset hx1 hDlog
  have hmain := H Ω' Y ν hY (harperOffset (⌈ϑ₀⌉₊ + 5) x) σ η a
    (harperBlockCount (⌈ϑ₀⌉₊ + 5) x) r s hf hϑ hres hσ0 hη0 hηE hσ' ha ha1 hn₀
    hr1 hrn hra hhf
  rwa [hcut] at hmain

theorem exists_const_freeStart_barrier_harper_le_of_top :
    ∃ (D n₀ : ℕ) (a₀ C : ℝ), 4 ≤ D ∧ 0 < C ∧
      ∀ (d : ℕ) (E₀ : ℝ), 0 ≤ E₀ → E₀ ≤ Real.exp d → ∃ x₀ : ℝ,
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (Y : ℕ → Ω' → ℂ) (ν : Measure Ω'),
        IsSteinhausPrimeValues Y ν →
        ∀ (x σ η a : ℝ) (r : ℕ) (s : ℂ) (hf : ℕ → ℝ),
          x₀ ≤ x → s.re = 1 / 2 + σ → 0 ≤ σ → 0 ≤ η → η ≤ E₀ →
          |σ| * Real.log x ≤ η → a₀ ≤ a → 1 ≤ a →
          1 ≤ r → r ≤ harperBlockCount D x → (r : ℝ) ≤ a / 4 + 1 →
          2 * d ≤ harperBlockCount D x - r → n₀ ≤ harperBlockCount D x - r - d →
          (∀ j, 1 ≤ j → j ≤ harperBlockCount D x - d → |hf j| ≤ 10 * Real.log j) →
            ((tiltedMeasure (fun ω => compMultExtension fun p => Y p ω) (⌊x⌋₊ + 1) s ν)
                {ω | ∀ j, r ≤ j → j ≤ harperBlockCount D x - d →
                  walk (fun m ω => ∑ p ∈ primeBlockSub (harperOffset D x) m,
                    localLog (((p : ℕ) : ℂ) ^ (-s)) (Y (p : ℕ) ω)) j ω
                    ∈ Set.Icc (-a - blockSlope 125 * (j : ℝ))
                        (a + (j : ℝ) + hf j)}).toReal
              ≤ C * min 1 (a / Real.sqrt (((harperBlockCount D x - d : ℕ) : ℝ) - r)) := by
  obtain ⟨ϑ₀, n₀, a₀, C, hC, H⟩ := exists_const_freeStart_barrier_le_of_top
  obtain ⟨x₀, hx₀⟩ := exists_harperThreshold_of_blockCount (⌈ϑ₀⌉₊ + 5) 0
  refine ⟨⌈ϑ₀⌉₊ + 5, n₀, a₀, C, by omega, hC, ?_⟩
  intro d E₀ _hE₀ hEd
  refine ⟨x₀, ?_⟩
  intro Ω' _ Y ν hY x σ η a r s hf hx hres hσ0 hη0 hηE hσ ha ha1 hr1 hrn hra hdn hn₀ hhf
  obtain ⟨hx1, hDlog, -⟩ := hx₀ x hx
  have hϑ : ϑ₀ ≤ harperOffset (⌈ϑ₀⌉₊ + 5) x :=
    le_harperOffset_of_le x (le_ceil_add_sub_one ϑ₀ 5 (by norm_num))
  have hσ' : |σ| * Real.log (blockScale (harperOffset (⌈ϑ₀⌉₊ + 5) x)
      (harperBlockCount (⌈ϑ₀⌉₊ + 5) x + 1)) ≤ η := by
    rw [log_blockScale_harperOffset_top hx1 hDlog]
    exact hσ
  have hcut : blockCutoff (harperOffset (⌈ϑ₀⌉₊ + 5) x) (harperBlockCount (⌈ϑ₀⌉₊ + 5) x)
      = ⌊x⌋₊ + 1 := blockCutoff_harperOffset hx1 hDlog
  have hmain := H Ω' Y ν hY (harperOffset (⌈ϑ₀⌉₊ + 5) x) σ η a d
    (harperBlockCount (⌈ϑ₀⌉₊ + 5) x) r s hf hϑ hres hσ0 hη0 (le_trans hηE hEd) hσ' ha
    ha1 hr1 hrn hdn hn₀ hra hhf
  rwa [hcut] at hmain

lemma harperOffset_add (D k : ℕ) (x : ℝ) :
    harperOffset (D + k) x = harperOffset D x + (k : ℝ) := by
  simp only [harperOffset, Nat.cast_add]
  ring

noncomputable def harperDt (D₀ : ℕ) (t : ℝ) : ℕ := D₀ + ⌈Real.log (1 / |t|)⌉₊

lemma le_harperDt (D₀ : ℕ) (t : ℝ) : D₀ ≤ harperDt D₀ t := Nat.le_add_right _ _

lemma log_one_div_abs_nonneg {t : ℝ} (ht0 : 0 < |t|) (ht1 : |t| ≤ 1) :
    0 ≤ Real.log (1 / |t|) := by
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ ht0]
  linarith

lemma two_mul_exp_le_mul_exp_harperOffset_harperDt {D₀ : ℕ} {t : ℝ} (ht0 : 0 < |t|) (x : ℝ) :
    2 * Real.exp ((D₀ : ℝ) - 1) ≤ 2 * |t| * Real.exp (harperOffset (harperDt D₀ t) x) := by
  have hinv : (0 : ℝ) < 1 / |t| := by positivity
  have hθ : (D₀ : ℝ) - 1 + Real.log (1 / |t|) ≤ harperOffset (harperDt D₀ t) x := by
    rw [harperDt, harperOffset_add]
    linarith [sub_one_le_harperOffset D₀ x, Nat.le_ceil (Real.log (1 / |t|))]
  have hexp : Real.exp ((D₀ : ℝ) - 1) * (1 / |t|) ≤ Real.exp (harperOffset (harperDt D₀ t) x) := by
    calc Real.exp ((D₀ : ℝ) - 1) * (1 / |t|)
        = Real.exp ((D₀ : ℝ) - 1 + Real.log (1 / |t|)) := by
          rw [Real.exp_add, Real.exp_log hinv]
      _ ≤ _ := Real.exp_le_exp.2 hθ
  have hid : 2 * |t| * (Real.exp ((D₀ : ℝ) - 1) * (1 / |t|)) = 2 * Real.exp ((D₀ : ℝ) - 1) := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 2 * |t|)]

lemma log_le_two_mul_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have h2 : Real.log (Real.sqrt y ^ 2) = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_pow]
    norm_num
  rw [Real.sq_sqrt hy.le] at h2
  have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hs
  linarith

lemma harper_block_count_of_height {D₀ d n₀ : ℕ} {x t : ℝ} (ht0 : 0 < |t|) (ht1 : |t| ≤ 1)
    (htL : Real.log (1 / |t|) ≤ Real.log (Real.log x) / 3)
    (hΛ : 2 * ((D₀ : ℝ) + (max (2 * d) (n₀ + d) : ℕ) + 2) ≤ Real.log (Real.log x)) :
    D₀ ≤ harperDt D₀ t ∧ (harperDt D₀ t : ℝ) ≤ Real.log (Real.log x)
      ∧ 2 * d ≤ harperBlockCount (harperDt D₀ t) x
      ∧ n₀ ≤ harperBlockCount (harperDt D₀ t) x - d := by
  set L : ℝ := Real.log (Real.log x) with hLdef
  set M : ℕ := max (2 * d) (n₀ + d) with hMdef
  have hD0 : (0 : ℝ) ≤ (D₀ : ℝ) := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hK : ((⌈Real.log (1 / |t|)⌉₊ : ℕ) : ℝ) ≤ L / 3 + 1 := by
    have h := (Nat.ceil_lt_add_one (log_one_div_abs_nonneg ht0 ht1)).le
    linarith
  have hDle : ((harperDt D₀ t : ℕ) : ℝ) ≤ (D₀ : ℝ) + L / 3 + 1 := by
    rw [harperDt]
    push_cast
    linarith
  have hfl : L - 1 < (⌊L⌋₊ : ℝ) := Nat.sub_one_lt_floor L
  have hDL : ((harperDt D₀ t : ℕ) : ℝ) ≤ L := by linarith
  have hcount : harperDt D₀ t + M ≤ ⌊L⌋₊ := by
    have h : ((harperDt D₀ t + M : ℕ) : ℝ) ≤ ((⌊L⌋₊ : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h
  have h2d : 2 * d ≤ M := le_max_left _ _
  have hn₀ : n₀ + d ≤ M := le_max_right _ _
  refine ⟨le_harperDt D₀ t, hDL, ?_, ?_⟩ <;> · simp only [harperBlockCount, ← hLdef]; omega

lemma exists_le_two_mul_exp_sub_one (Tsh : ℝ) (D₁ : ℕ) :
    ∃ D₀ : ℕ, D₁ ≤ D₀ ∧ Tsh ≤ 2 * Real.exp ((D₀ : ℝ) - 1) := by
  obtain ⟨T, hT1, hTle⟩ : ∃ T : ℝ, 1 ≤ T ∧ Tsh ≤ T :=
    ⟨max Tsh 1, le_max_right _ _, le_max_left _ _⟩
  refine ⟨max D₁ (⌈Real.log T⌉₊ + 1), le_max_left _ _, ?_⟩
  have hle : Real.log T ≤ ((max D₁ (⌈Real.log T⌉₊ + 1) : ℕ) : ℝ) - 1 := by
    have h1 : Real.log T ≤ (⌈Real.log T⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.log T⌉₊ + 1 : ℕ) : ℝ) ≤ ((max D₁ (⌈Real.log T⌉₊ + 1) : ℕ) : ℝ) :=
      Nat.cast_le.2 (le_max_right _ _)
    push_cast at h2 ⊢
    linarith
  have hexp := Real.exp_le_exp.2 hle
  rw [Real.exp_log (by linarith : (0 : ℝ) < T)] at hexp
  linarith [Real.exp_pos (((max D₁ (⌈Real.log T⌉₊ + 1) : ℕ) : ℝ) - 1)]

end RMF
end HarperUnit98

/- Source: RMF.Probability.ChaosInterpolation -/
section HarperUnit99
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace RMF

lemma exp_neg_two_lt : Real.exp (-2) < 1 / 7 := by
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hgt : (7 : ℝ) < Real.exp 2 := by rw [h2]; nlinarith
  have hrx : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (-2)]

lemma two_mul_exp_neg_two_lt_one : 2 * Real.exp (-2) < 1 := by
  linarith [exp_neg_two_lt]

lemma exp_mul_rpow_nonneg (q : ℝ) (j : ℕ) :
    0 ≤ Real.exp (-2 * (j : ℝ)) * ((j : ℝ) + 1) ^ q := by
  have : (0 : ℝ) ≤ ((j : ℝ) + 1) ^ q := Real.rpow_nonneg (by positivity) q
  positivity

lemma exp_mul_rpow_le_geometric {q : ℝ} (hq1 : q ≤ 1) (j : ℕ) :
    Real.exp (-2 * j) * ((j : ℝ) + 1) ^ q ≤ (2 * Real.exp (-2)) ^ j := by
  have hexp : Real.exp (-2 * (j : ℝ)) = Real.exp (-2) ^ j := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hbase : (1 : ℝ) ≤ (j : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) j
    linarith
  have hrpow : ((j : ℝ) + 1) ^ q ≤ (j : ℝ) + 1 := by
    calc ((j : ℝ) + 1) ^ q ≤ ((j : ℝ) + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase hq1
      _ = (j : ℝ) + 1 := Real.rpow_one _
  have hnat : ((j : ℝ) + 1) ≤ 2 ^ j := by
    have h := Nat.lt_two_pow_self (n := j)
    have h' : (j : ℝ) + 1 ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast h
    simpa using h'
  calc Real.exp (-2 * (j : ℝ)) * ((j : ℝ) + 1) ^ q
      = Real.exp (-2) ^ j * ((j : ℝ) + 1) ^ q := by rw [hexp]
    _ ≤ Real.exp (-2) ^ j * ((j : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ ≤ Real.exp (-2) ^ j * 2 ^ j := by exact mul_le_mul_of_nonneg_left hnat (by positivity)
    _ = (2 * Real.exp (-2)) ^ j := by rw [mul_pow]; ring

lemma summable_exp_mul_rpow {q : ℝ} (hq1 : q ≤ 1) :
    Summable fun j : ℕ => Real.exp (-2 * (j : ℝ)) * ((j : ℝ) + 1) ^ q :=
  (summable_geometric_of_lt_one (by positivity) two_mul_exp_neg_two_lt_one).of_nonneg_of_le
    (exp_mul_rpow_nonneg q) (exp_mul_rpow_le_geometric hq1)

theorem tsum_exp_mul_rpow_le {q : ℝ} (hq1 : q ≤ 1) :
    ∑' j : ℕ, Real.exp (-2 * j) * ((j : ℝ) + 1) ^ q ≤ 2 := by
  have h2r0 : (0 : ℝ) ≤ 2 * Real.exp (-2) := by positivity
  have h2r1 : 2 * Real.exp (-2) < 1 := two_mul_exp_neg_two_lt_one
  calc ∑' j : ℕ, Real.exp (-2 * (j : ℝ)) * ((j : ℝ) + 1) ^ q
      ≤ ∑' j : ℕ, (2 * Real.exp (-2)) ^ j :=
        (summable_exp_mul_rpow hq1).tsum_le_tsum (exp_mul_rpow_le_geometric hq1)
          (summable_geometric_of_lt_one h2r0 h2r1)
    _ = (1 - 2 * Real.exp (-2))⁻¹ := tsum_geometric_of_lt_one h2r0 h2r1
    _ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith [exp_neg_two_lt]

lemma sum_exp_mul_rpow_le {q : ℝ} (hq1 : q ≤ 1) (s : Finset ℕ) :
    ∑ j ∈ s, Real.exp (-2 * (j : ℝ)) * ((j : ℝ) + 1) ^ q ≤ 2 :=
  le_trans (Summable.sum_le_tsum s (fun i _ => exp_mul_rpow_nonneg q i)
    (summable_exp_mul_rpow hq1)) (tsum_exp_mul_rpow_le hq1)

lemma exp_neg_two_mul_le_rpow_neg {L q : ℝ} (hL : 2 ≤ L) (hq1 : q ≤ 1) :
    Real.exp (-(2 * L)) ≤ L ^ (-q) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have h1 : Real.exp (-(2 * L)) ≤ L⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hL0 (by linarith [Real.add_one_le_exp (2 * L)])
  have h2 : L ^ (-(1 : ℝ)) ≤ L ^ (-q) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.rpow_neg_one] at h2
  linarith

lemma rpow_neg_le_mul_rpow_neg {u v k q : ℝ} (hu : 0 < u) (hv : 0 < v) (hk : 1 ≤ k)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h : v ≤ k * u) :
    u ^ (-q) ≤ k * v ^ (-q) := by
  have hk0 : (0 : ℝ) < k := by linarith
  have h1 : (k * u) ^ (-q) ≤ v ^ (-q) := Real.rpow_le_rpow_of_nonpos hv h (by linarith)
  rw [Real.mul_rpow hk0.le hu.le] at h1
  have hpos : (0 : ℝ) < k ^ q := Real.rpow_pos_of_pos hk0 q
  have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
  rw [← mul_assoc, ← Real.rpow_add hk0, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  have hkq : k ^ q ≤ k := by
    have hle := Real.rpow_le_rpow_of_exponent_le hk hq1
    rwa [Real.rpow_one] at hle
  exact le_trans hmul (mul_le_mul_of_nonneg_right hkq (Real.rpow_nonneg hv.le _))

lemma rpow_neg_target_le_of_sq_le {t Λ k q : ℝ} (hk : 1 ≤ k) (hΛt : Λ ≤ k ^ 2 * t)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (1 + (1 - q) * Real.sqrt t) ^ (-q) ≤ k * (1 + (1 - q) * Real.sqrt Λ) ^ (-q) := by
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hs0 : (0 : ℝ) ≤ Real.sqrt t := Real.sqrt_nonneg _
  have hs0' : (0 : ℝ) ≤ Real.sqrt Λ := Real.sqrt_nonneg _
  have hsq : Real.sqrt Λ ≤ k * Real.sqrt t := by
    have e1 : Real.sqrt (k ^ 2 * t) = k * Real.sqrt t := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hk0]
    rw [show k * Real.sqrt t = Real.sqrt (k ^ 2 * t) from e1.symm]
    exact Real.sqrt_le_sqrt hΛt
  have hu0 : (0 : ℝ) < 1 + (1 - q) * Real.sqrt t := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - q by linarith) hs0]
  have hv0 : (0 : ℝ) < 1 + (1 - q) * Real.sqrt Λ := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - q by linarith) hs0']
  exact rpow_neg_le_mul_rpow_neg hu0 hv0 hk hq0 hq1
    (by nlinarith [mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 1 - q by linarith)])

lemma rpow_neg_target_le_of_quarter_le {t Λ q : ℝ} (hΛt : Λ ≤ 4 * t)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (1 + (1 - q) * Real.sqrt t) ^ (-q) ≤ 2 * (1 + (1 - q) * Real.sqrt Λ) ^ (-q) :=
  rpow_neg_target_le_of_sq_le (k := 2) (by norm_num) (by linarith) hq0 hq1

lemma rpow_neg_le_target {L q : ℝ} (hL : 2 ≤ L) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    L ^ (-q) ≤ 3 / 2 * (1 + L) ^ (-q) := by
  refine rpow_neg_le_mul_rpow_neg (by linarith) (by linarith) (by norm_num) hq0 hq1 ?_
  linarith

lemma one_third_le_target {q t : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hsmall : (1 - q) * Real.sqrt t < 2) :
    (1 : ℝ) / 3 ≤ (1 + (1 - q) * Real.sqrt t) ^ (-q) := by
  have hs : (0 : ℝ) ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hlow : (0 : ℝ) < 1 + (1 - q) * Real.sqrt t := by nlinarith
  have hle : 1 + (1 - q) * Real.sqrt t ≤ 3 := by linarith
  have h3 : (3 : ℝ) ^ (-q) ≤ (1 + (1 - q) * Real.sqrt t) ^ (-q) :=
    Real.rpow_le_rpow_of_nonpos hlow hle (by linarith)
  have h1 : (1 : ℝ) / 3 ≤ (3 : ℝ) ^ (-q) := by
    have hmono : (3 : ℝ) ^ (-(1 : ℝ)) ≤ (3 : ℝ) ^ (-q) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at hmono
    norm_num at hmono
    linarith
  linarith

lemma two_mul_add_le_sq_div {A j : ℝ} (hj : 0 < j) : 2 * A + j ≤ (A + j) ^ 2 / j := by
  rw [le_div_iff₀ hj]
  nlinarith [sq_nonneg A]

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ} {μ : Measure Ω}

lemma log_log_blockScale (θ : ℝ) (k : ℕ) :
    Real.log (Real.log (blockScale θ k)) = (k : ℝ) + θ := by
  rw [blockScale, Real.log_exp, Real.log_exp]

lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∑ i ∈ s, x i) ^ q ≤ ∑ i ∈ s, x i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hq0.ne']
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hs0 : (0 : ℝ) ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i _ => hx i
      have h := Real.rpow_add_le_add_rpow (hx a) hs0 hq0.le hq1
      linarith

lemma integral_indicator_mul_rpow_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX0 : 0 ≤ᵐ[μ] X) (hX : Integrable X μ)
    {B : Set Ω} (hB : MeasurableSet B) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∫ ω, Set.indicator B (fun _ => (1 : ℝ)) ω * X ω ^ q ∂μ)
      ≤ μ.real B ^ (1 - q) * (∫ ω, X ω ∂μ) ^ q := by
  have h1q : (0 : ℝ) < 1 - q := by linarith
  have hpq : Real.HolderConjugate (1 / (1 - q)) (1 / q) :=
    Real.holderConjugate_one_div h1q hq0 (by ring)
  have hf0 : 0 ≤ᵐ[μ] Set.indicator B (fun _ => (1 : ℝ)) :=
    Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hg0 : 0 ≤ᵐ[μ] fun ω => X ω ^ q := by
    filter_upwards [hX0] with ω hω
    exact Real.rpow_nonneg hω q
  
  have hfmeas : AEStronglyMeasurable (Set.indicator B (fun _ => (1 : ℝ))) μ :=
    (measurable_const.indicator hB).aestronglyMeasurable
  have hfL : MemLp (Set.indicator B (fun _ => (1 : ℝ))) (ENNReal.ofReal (1 / (1 - q))) μ := by
    refine MemLp.mono_exponent (memLp_top_of_bound hfmeas 1 ?_) le_top
    refine Filter.Eventually.of_forall fun ω => ?_
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      simp
    · rw [Set.indicator_of_notMem hω]
      simp
  
  have hgL : MemLp (fun ω => X ω ^ q) (ENNReal.ofReal (1 / q)) μ := by
    have h := (memLp_one_iff_integrable.2 hX).norm_rpow_div (ENNReal.ofReal q)
    have hexp : (1 : ℝ≥0∞) / ENNReal.ofReal q = ENNReal.ofReal (1 / q) := by
      simp [one_div, ENNReal.ofReal_inv_of_pos hq0]
    rw [ENNReal.toReal_ofReal hq0.le, hexp] at h
    refine (memLp_congr_ae ?_).1 h
    filter_upwards [hX0] with ω hω
    rw [Real.norm_of_nonneg hω]
  have hHold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf0 hg0 hfL hgL
  rw [one_div_one_div, one_div_one_div] at hHold
  
  have hind : (∫ ω, Set.indicator B (fun _ => (1 : ℝ)) ω ^ (1 / (1 - q)) ∂μ) = μ.real B := by
    have hcongr : (fun ω => Set.indicator B (fun _ => (1 : ℝ)) ω ^ (1 / (1 - q)))
        = Set.indicator B 1 := by
      funext ω
      by_cases hω : ω ∈ B
      · simp [Set.indicator_of_mem hω, Real.one_rpow]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω,
          Real.zero_rpow (by positivity)]
    rw [hcongr, integral_indicator_one hB]
  have hpow : (∫ ω, (X ω ^ q) ^ (1 / q) ∂μ) = ∫ ω, X ω ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hX0] with ω hω
    rw [← Real.rpow_mul hω, mul_one_div_cancel hq0.ne', Real.rpow_one]
  rw [hind, hpow] at hHold
  exact hHold

lemma sum_exp_neg_envelope_le {r n : ℕ} (hr : 1 ≤ r) :
    ∑ i ∈ Finset.Icc r n, Real.exp (-(2 * (2 * Real.log i)))
      ≤ ∑' i : ℕ, (i : ℝ) ^ (-4 : ℝ) := by
  have hterm : ∀ i ∈ Finset.Icc r n,
      Real.exp (-(2 * (2 * Real.log i))) = (i : ℝ) ^ (-4 : ℝ) := by
    intro i hi
    have hi1 : 1 ≤ i := le_trans hr (Finset.mem_Icc.1 hi).1
    have hipos : (0 : ℝ) < i := by exact_mod_cast hi1
    rw [Real.rpow_def_of_pos hipos]
    congr 1
    ring
  rw [Finset.sum_congr rfl hterm]
  exact Summable.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg i) _)
    (Real.summable_nat_rpow.mpr (by norm_num))

lemma two_log_le_self {i : ℕ} (hi : 1 ≤ i) : 2 * Real.log i ≤ (i : ℝ) := by
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hhalf : (0 : ℝ) < (i : ℝ) / 2 := by linarith
  have hlog := Real.log_le_sub_one_of_pos hhalf
  rw [Real.log_div (by linarith) (by norm_num)] at hlog
  have hlt : Real.log 2 ≤ 7 / 10 :=
    le_of_lt (lt_of_lt_of_le Real.log_two_lt_d9 (by norm_num))
  linarith

end RMF
end HarperUnit99

/- Source: RMF.NumberTheory.StrongBlockCosine -/
section HarperUnit100
open Filter Asymptotics Real

namespace RMF

theorem exists_abs_cos_prime_sum_block_weight_le_wide :
    ∃ K c y₀ : ℝ, 0 < K ∧ 0 < c ∧ 2 ≤ y₀ ∧
      ∀ τ : ℝ, 0 < τ → ∀ σ y₁ y₂ : ℝ, y₀ ≤ y₁ →
        τ ^ 2 ≤ Real.exp (c / 2 * Real.log y₁ ^ ((1 : ℝ) / 10)) → y₁ ≤ y₂ →
        Real.log y₂ ≤ 3 * Real.log y₁ → |σ| * Real.log y₂ ≤ 1 →
      |∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊ with Nat.Prime p,
          Real.cos (τ * Real.log p) / (p : ℝ) ^ (1 + 2 * σ)|
        ≤ K * (1 + 2 * |σ| * Real.log (y₂ / y₁)) / (τ * Real.log y₁) := by
  obtain ⟨K, c, y₀, hK, hc, hy₀, hbound⟩ := exists_abs_cos_prime_sum_block_le_wide
  refine ⟨Real.exp 2 * K, c, y₀, by positivity, hc, hy₀, ?_⟩
  intro τ hτ σ y₁ y₂ hy₁ hτ2 hy hratio hσ
  have hy₁2 : (2 : ℝ) ≤ y₁ := le_trans hy₀ hy₁
  have hlog₁ : (0 : ℝ) < Real.log y₁ := Real.log_pos (by linarith)
  have hsub : ∀ u ∈ Set.Icc y₁ y₂,
      |∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊u⌋₊ with Nat.Prime p, Real.cos (τ * Real.log p) / p|
        ≤ K / (τ * Real.log y₁) := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := hu
    refine hbound τ hτ y₁ u hy₁ hu1 ?_ hτ2
    exact le_trans (Real.log_le_log (by linarith) hu2) hratio
  refine (abs_cos_prime_sum_block_weight_le hy₁2 hy hσ hsub).trans (le_of_eq ?_)
  field_simp

theorem exists_abs_sum_cos_primeBlockSub_le_wide :
    ∃ K c m₀ : ℝ, 0 < K ∧ 0 < c ∧ ∀ (τ σ θ : ℝ) (m : ℕ), 0 < τ → 0 ≤ θ →
      m₀ ≤ (m : ℝ) + θ →
      τ ^ 2 ≤ Real.exp (c / 2 * Real.exp (((m : ℝ) + θ) / 10)) →
      |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 →
      |∑ p ∈ primeBlockSub θ m,
          Real.cos (τ * Real.log ((p : ℕ) : ℝ)) / (((p : ℕ) : ℝ)) ^ (1 + 2 * σ)|
        ≤ K / (τ * Real.exp ((m : ℝ) + θ)) := by
  obtain ⟨K₀, c, y₀, hK₀, hc, hy₀2, h28⟩ := exists_abs_cos_prime_sum_block_weight_le_wide
  refine ⟨3 * K₀, c, Real.log (Real.log y₀), by positivity, hc,
    fun τ σ θ m hτ hθ hm hτ2 hσ => ?_⟩
  have hXpos : (0 : ℝ) < blockScale θ (m + 1) := blockScale_pos θ (m + 1)
  set y₁ : ℝ := blockScale θ (m + 1) ^ (Real.exp 1)⁻¹ with hy₁def
  have hlogX : Real.log (blockScale θ (m + 1)) = Real.exp (((m : ℝ) + 1) + θ) := by
    rw [log_blockScale]
    push_cast
    ring_nf
  have hlogy₁ : Real.log y₁ = Real.exp ((m : ℝ) + θ) := by
    rw [hy₁def, Real.log_rpow hXpos, hlogX,
      show ((m : ℝ) + 1) + θ = 1 + ((m : ℝ) + θ) by ring, Real.exp_add]
    field_simp
  have hy₁pos : (0 : ℝ) < y₁ := Real.rpow_pos_of_pos hXpos _
  
  have hy₀0 : (0 : ℝ) < Real.log y₀ := Real.log_pos (by linarith)
  have hy₀y₁ : y₀ ≤ y₁ := by
    have hle : Real.log y₀ ≤ Real.log y₁ := by
      rw [hlogy₁, ← Real.exp_log hy₀0]
      exact Real.exp_le_exp.2 hm
    have h := Real.exp_le_exp.2 hle
    rwa [Real.exp_log (by linarith : (0 : ℝ) < y₀), Real.exp_log hy₁pos] at h
  have hy₁y₂ : y₁ ≤ blockScale θ (m + 1) := by
    rw [← Real.exp_log hy₁pos, ← Real.exp_log hXpos, hlogy₁, hlogX]
    exact Real.exp_le_exp.2 (Real.exp_le_exp.2 (by linarith))
  
  have hτ2' : τ ^ 2 ≤ Real.exp (c / 2 * Real.log y₁ ^ ((1 : ℝ) / 10)) := by
    rw [hlogy₁, ← Real.exp_mul]
    convert hτ2 using 3
    ring_nf
  
  have hratio : Real.log (blockScale θ (m + 1)) ≤ 3 * Real.log y₁ := by
    rw [hlogX, hlogy₁, show ((m : ℝ) + 1) + θ = 1 + ((m : ℝ) + θ) by ring, Real.exp_add]
    have hpos : (0 : ℝ) < Real.exp ((m : ℝ) + θ) := Real.exp_pos _
    nlinarith [Real.exp_one_lt_d9]
  have hrw : (∑ p ∈ primeBlockSub θ m,
      Real.cos (τ * Real.log ((p : ℕ) : ℝ)) / (((p : ℕ) : ℝ)) ^ (1 + 2 * σ))
      = ∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊blockScale θ (m + 1)⌋₊ with Nat.Prime p,
          Real.cos (τ * Real.log (p : ℝ)) / ((p : ℝ)) ^ (1 + 2 * σ) := by
    rw [primeBlockSub, harperBlock,
      sum_primesIcoSub _ _ fun q => Real.cos (τ * Real.log (q : ℝ)) / ((q : ℝ)) ^ (1 + 2 * σ),
      filter_prime_Ioc_eq_primesIco]
  rw [hrw]
  refine le_trans
    (h28 τ hτ σ y₁ (blockScale θ (m + 1)) hy₀y₁ hτ2' hy₁y₂ hratio hσ) ?_
  have hquot : Real.log (blockScale θ (m + 1) / y₁) ≤ Real.log (blockScale θ (m + 1)) := by
    rw [Real.log_div hXpos.ne' hy₁pos.ne']
    have : (0 : ℝ) ≤ Real.log y₁ := by rw [hlogy₁]; positivity
    linarith
  have habs : (0 : ℝ) ≤ |σ| := abs_nonneg _
  have hnum : 1 + 2 * |σ| * Real.log (blockScale θ (m + 1) / y₁) ≤ 3 := by
    nlinarith [hσ, hquot, habs]
  have hden : (0 : ℝ) < τ * Real.log y₁ := by
    rw [hlogy₁]
    positivity
  rw [hlogy₁] at hden ⊢
  apply div_le_div_of_nonneg_right _ hden.le
  calc _ ≤ K₀ * 3 := mul_le_mul_of_nonneg_left hnum hK₀.le
       _ = _ := mul_comm _ _

theorem exists_abs_sum_cos_primeBlockSub_rpow_le_wide :
    ∃ K c m₀ : ℝ, 0 < K ∧ 0 < c ∧ ∀ (τ σ θ : ℝ) (m : ℕ), 0 < τ → 0 ≤ θ →
      m₀ ≤ (m : ℝ) + θ →
      τ ^ 2 ≤ Real.exp (c / 2 * Real.exp (((m : ℝ) + θ) / 10)) →
      |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 →
      |∑ p ∈ primeBlockSub θ m,
          Real.cos (τ * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
        ≤ K / (τ * Real.exp ((m : ℝ) + θ)) := by
  obtain ⟨K, c, m₀, hK0, hc, hK⟩ := exists_abs_sum_cos_primeBlockSub_le_wide
  refine ⟨K, c, m₀, hK0, hc, fun τ σ θ m hτ hθ hm hτ2 hσ => ?_⟩
  have hrw : ∀ p ∈ primeBlockSub θ m,
      Real.cos (τ * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)
        = Real.cos (τ * Real.log ((p : ℕ) : ℝ)) / ((p : ℕ) : ℝ) ^ (1 + 2 * σ) := by
    intro p _
    have hp0 : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
    rw [show (-1 - 2 * σ : ℝ) = -(1 + 2 * σ) by ring, Real.rpow_neg hp0.le]
    ring
  rw [Finset.sum_congr rfl hrw]
  exact hK τ σ θ m hτ hθ hm hτ2 hσ

theorem exists_sum_re_cpow_neg_sq_primeBlockSub_bounds_wide :
    ∃ Tsh c m₀ : ℝ, 0 < Tsh ∧ 0 < c ∧ ∀ (θ σ η : ℝ) (m : ℕ) (u : ℂ),
      u.re = 1 / 2 + σ → (9 : ℝ) ≤ (m : ℝ) + θ → m₀ ≤ (m : ℝ) + θ →
      0 ≤ θ → 0 ≤ η → η ≤ 1 / 10 →
      |σ| * Real.log (blockScale θ (m + 1)) ≤ η →
      0 < 2 * u.im →
      (2 * u.im) ^ 2 ≤ Real.exp (c / 2 * Real.exp (((m : ℝ) + θ) / 10)) →
      Tsh ≤ 2 * u.im * Real.exp ((m : ℝ) + θ) →
      1 / 4 ≤ ∑ p ∈ primeBlockSub θ m, ((((p : ℕ) : ℂ)) ^ (-u)).re ^ 2
        ∧ (∑ p ∈ primeBlockSub θ m, ((((p : ℕ) : ℂ)) ^ (-u)).re ^ 2) ≤ 3 / 4 := by
  obtain ⟨K, c, m₀, hK, hc, hcosbd⟩ := exists_abs_sum_cos_primeBlockSub_le_wide
  refine ⟨10 * K, c, m₀, by positivity, hc, ?_⟩
  intro θ σ η m u hu hmθ hm0 hθ hη hη''' hσ hτ hτ2 hTsh
  have hcos := hcosbd (2 * u.im) σ θ m hτ hθ hm0 hτ2 (by linarith)
  have hprod : (0 : ℝ) < 2 * u.im * Real.exp ((m : ℝ) + θ) := by positivity
  have hsmall : K / (2 * u.im * Real.exp ((m : ℝ) + θ)) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ hprod (by norm_num)]
    linarith
  exact sum_re_cpow_neg_sq_primeBlockSub_bounds θ σ η (1 / 10) m hu hmθ hη hη''' hσ le_rfl
    (hcos.trans hsmall)

end RMF
end HarperUnit100

import Conjectures.QuadraticPrimes.LpfNext.MassReduction

/-! 从已核验的 1.324001 大素因子质量估计，获得每个充分大二进块的见证，
再用指数余量吸收实数端点取整。质量反证沿用仓库 MassReduction 的分解。 -/

namespace Conjectures.QuadraticPrimes.AllLarge13231

open Conjectures.QuadraticPrimes
open Filter Finset MeasureTheory Set
open scoped BigOperators
open private smooth_mass_upper fixed_mass_of_smooth from
  Conjectures.QuadraticPrimes.LpfNext.MassReduction
open private log_factorization_split from Conjectures.QuadraticPrimes.DyadicPrimeDivisor

private theorem natural_blocks :
    ∀ᶠ x : ℕ in atTop, ∃ n p : ℕ, x < n ∧ n ≤ 2 * x ∧ p.Prime ∧
      p ∣ n ^ 2 + 1 ∧ (x : ℝ) ^ (1324001 / 1000000 : ℝ) < (p : ℝ) := by
  classical
  obtain ⟨S, hS⟩ := SmallPrimeMass (1 / 400000 : ℝ) (by norm_num)
  filter_upwards [fixed_mass_of_smooth smooth_mass_upper,
    eventually_ge_atTop S, eventually_ge_atTop (1600000 : ℕ)] with x hsharp hSx hxlarge
  have hx3 : 3 ≤ x := by omega
  have hx1 : 1 ≤ x := by omega
  have hsmall := hS x hSx
  by_contra hnone
  have hpow (n p : ℕ) (hn : n ∈ Finset.Ioc x (2 * x))
      (hp : p ∈ (n ^ 2 + 1).primeFactors) :
      (p : ℝ) ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ) := by
    apply le_of_not_gt
    intro hgt
    obtain ⟨hpp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact hnone ⟨n, p, (Finset.mem_Ioc.mp hn).1,
      (Finset.mem_Ioc.mp hn).2, hpp, hdvd, hgt⟩
  let weighted (n p : ℕ) : ℝ :=
    ((n ^ 2 + 1).factorization p : ℝ) * Real.log (p : ℝ)
  let small (n : ℕ) : ℝ :=
    ((n ^ 2 + 1).primeFactors.filter (fun p => p ≤ x)).sum (weighted n)
  let large (n : ℕ) : ℝ :=
    ((n ^ 2 + 1).primeFactors.filter (fun p => x < p)).sum (weighted n)
  change (∑ n ∈ Finset.Ioc x (2 * x), small n) ≤
    (1 + 1 / 400000 : ℝ) * (x : ℝ) * Real.log (x : ℝ) at hsmall
  have hcut_sets (n : ℕ) (hn : n ∈ Finset.Ioc x (2 * x)) :
      (n ^ 2 + 1).primeFactors.filter (fun p => x < p) =
        (n ^ 2 + 1).primeFactors.filter
          (fun p => x < p ∧ (p : ℝ) ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ)) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hpx⟩
      exact ⟨hp, hpx, hpow n p hn hp⟩
    · rintro ⟨hp, hpx, _⟩
      exact ⟨hp, hpx⟩
  have hweighted := MiddlePrimeSavingAux.weighted_cut_le_fixed_add_repeat hx1
    (fun (_ : ℕ) (p : ℕ) => (p : ℝ) ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ))
    (fun p => (p : ℝ) ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ))
    (fun _ _ _ hp => hp)
  have hlarge : (∑ n ∈ Finset.Ioc x (2 * x), large n) ≤
      LpfBaselineAux.primeMass x (fun _ => 1)
        (fun p => (p : ℝ) ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ)) +
        Real.log (((2 * x) ^ 2 + 1 : ℕ) : ℝ) := by
    calc
      (∑ n ∈ Finset.Ioc x (2 * x), large n) =
          ∑ n ∈ Finset.Ioc x (2 * x),
            ((n ^ 2 + 1).primeFactors.filter
              (fun p => x < p ∧ (p : ℝ) ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ))).sum (weighted n) := by
        apply Finset.sum_congr rfl
        intro n hn
        dsimp only [large]
        rw [hcut_sets n hn]
      _ ≤ _ := hweighted
  have htotal_split :
      (∑ n ∈ Finset.Ioc x (2 * x), Real.log ((n : ℝ) ^ 2 + 1)) =
        (∑ n ∈ Finset.Ioc x (2 * x), small n) +
          ∑ n ∈ Finset.Ioc x (2 * x), large n := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    exact log_factorization_split x n
  have hrepeat := MiddlePrimeSavingAux.repeat_log_bound hx3
  have hxreal : (1600000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxlarge
  have hlog : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hcost : 4 * Real.log (x : ℝ) ≤
      (1 / 400000 : ℝ) * (x : ℝ) * Real.log (x : ℝ) := by
    have hc : (4 : ℝ) ≤ (1 / 400000 : ℝ) * (x : ℝ) := by
      nlinarith only [hxreal]
    exact mul_le_mul_of_nonneg_right hc hlog
  have hmass : 0 ≤ (x : ℝ) * Real.log (x : ℝ) :=
    mul_nonneg (Nat.cast_nonneg x) hlog
  have hlarge_final : (∑ n ∈ Finset.Ioc x (2 * x), large n) ≤
      ((1 - 1 / 50000 : ℝ) + 1 / 400000) * (x : ℝ) * Real.log (x : ℝ) := by
    calc
      _ ≤ LpfBaselineAux.primeMass x (fun _ => 1)
          (fun p => (p : ℝ) ≤ (x : ℝ) ^ (1324001 / 1000000 : ℝ)) +
            Real.log (((2 * x) ^ 2 + 1 : ℕ) : ℝ) := hlarge
      _ ≤ (1 - 1 / 50000 : ℝ) * (x : ℝ) * Real.log (x : ℝ) +
          (1 / 400000 : ℝ) * (x : ℝ) * Real.log (x : ℝ) :=
        by exact add_le_add hsharp (hrepeat.trans hcost)
      _ = _ := by ring
  have htotal_upper :
      (∑ n ∈ Finset.Ioc x (2 * x), Real.log ((n : ℝ) ^ 2 + 1)) ≤
        2 * (x : ℝ) * Real.log (x : ℝ) := by
    rw [htotal_split]
    calc
      _ ≤ (1 + 1 / 400000 : ℝ) * (x : ℝ) * Real.log (x : ℝ) +
          ((1 - 1 / 50000 : ℝ) + 1 / 400000) * (x : ℝ) * Real.log (x : ℝ) :=
        by exact add_le_add hsmall hlarge_final
      _ ≤ _ := by
        have hcoeff : (1 + 1 / 400000 : ℝ) +
            ((1 - 1 / 50000 : ℝ) + 1 / 400000) ≤ 2 := by norm_num
        simpa only [add_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right hcoeff hmass
  exact (not_lt_of_ge htotal_upper) (TotalMassLower x (by omega : 2 ≤ x))


end Conjectures.QuadraticPrimes.AllLarge13231

open Filter

theorem Conjectures.QuadraticPrimes.LandauAllLargeDyadicBlocks13231 :
    Filter.Eventually (fun x : ℝ =>
      ∃ n : ℕ, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x ∧
      ∃ p : ℕ, p.Prime ∧ p ∣ n ^ 2 + 1 ∧
        x ^ ((13231 : ℝ) / 10000) < (p : ℝ)) Filter.atTop := by
  have hfloor : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have hgap : ∀ᶠ x : ℝ in atTop,
      (2 : ℝ) ^ (13231 / 10000 : ℝ) <
        (⌊x⌋₊ : ℝ) ^ ((1324001 / 1000000 : ℝ) - 13231 / 10000) :=
    ((tendsto_rpow_atTop (by norm_num :
      (0 : ℝ) < 1324001 / 1000000 - 13231 / 10000)).comp hfloor).eventually
        (eventually_gt_atTop _)
  filter_upwards [tendsto_nat_floor_atTop.eventually
      Conjectures.QuadraticPrimes.AllLarge13231.natural_blocks,
    hgap, eventually_ge_atTop (2 : ℝ)] with x hb hgap hx
  obtain ⟨n, p, hfn, hnf, hp, hdvd, hpow⟩ := hb
  have hx0 : 0 ≤ x := by linarith
  have hfx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hxf : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hf1 : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by norm_num; linarith)
  have hfR : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hf1
  have hf0 : (0 : ℝ) < ⌊x⌋₊ := by linarith
  have hx2f : x ≤ 2 * (⌊x⌋₊ : ℝ) := by linarith
  refine ⟨n, (Nat.lt_of_floor_lt hfn).le, ?_, p, hp, hdvd, ?_⟩
  · have hnfR : (n : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) := by exact_mod_cast hnf
    linarith
  · apply lt_trans ?_ hpow
    calc
      x ^ (13231 / 10000 : ℝ) ≤
          (2 * (⌊x⌋₊ : ℝ)) ^ (13231 / 10000 : ℝ) :=
        Real.rpow_le_rpow hx0 hx2f (by norm_num)
      _ = (2 : ℝ) ^ (13231 / 10000 : ℝ) *
          (⌊x⌋₊ : ℝ) ^ (13231 / 10000 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hf0.le]
      _ < (⌊x⌋₊ : ℝ) ^ ((1324001 / 1000000 : ℝ) - 13231 / 10000) *
          (⌊x⌋₊ : ℝ) ^ (13231 / 10000 : ℝ) :=
        mul_lt_mul_of_pos_right hgap (Real.rpow_pos_of_pos hf0 _)
      _ = (⌊x⌋₊ : ℝ) ^ (1324001 / 1000000 : ℝ) := by
        rw [← Real.rpow_add hf0]
        congr 1
        ring

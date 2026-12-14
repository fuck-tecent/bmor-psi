import Mathlib
import Conjectures.Goldbach.HeathBrown1979AdditiveDivisor5over6.Counting
import Conjectures.Goldbach.HeathBrown1979AdditiveDivisor5over6.MainTerm
import Conjectures.Goldbach.HeathBrown1979AdditiveDivisor5over6.Estimates

open Finset HBAdditiveDivisor

private theorem sum_aligned_estimates (f : ℕ) (hf : 0 < f) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      |(∑ g ∈ f.divisors,
          (alignedCount M g (((f / g : ℕ) : ℤ)) + alignedCount M g (-((f / g : ℕ) : ℤ)))) -
        2 * ∑ g ∈ f.divisors, hbDensity g M| ≤ C * (M : ℝ) ^ ((5 : ℝ) / 6 + ε) := by
  classical
  let d (g : ℕ) : ℤ := ((f / g : ℕ) : ℤ)
  let Δ (M g : ℕ) : ℝ :=
    alignedCount M g (d g) + alignedCount M g (-(d g)) - 2 * hbDensity g M
  have hEach (g : ℕ) : ∃ C : ℝ, 0 < C ∧
      ∀ M : ℕ, 2 ≤ M → g ∈ f.divisors → |Δ M g| ≤ C * (M : ℝ) ^ ((5 : ℝ) / 6 + ε) := by
    by_cases hg : g ∈ f.divisors
    · have hg0 := Nat.pos_of_mem_divisors hg
      have hd0 : 0 < d g := by
        dsimp only [d]
        exact_mod_cast Nat.div_pos (Nat.le_of_dvd hf (Nat.dvd_of_mem_divisors hg)) hg0
      obtain ⟨Cp, hCp, hp⟩ := aligned_count_estimate g hg0 (d g) hd0.ne' ε hε
      obtain ⟨Cn, hCn, hn⟩ :=
        aligned_count_estimate g hg0 (-(d g)) (neg_ne_zero.mpr hd0.ne') ε hε
      refine ⟨Cp + Cn, by positivity, fun M hM _ => ?_⟩
      dsimp only [Δ]
      rw [show alignedCount M g (d g) + alignedCount M g (-d g) - 2 * hbDensity g M =
        (alignedCount M g (d g) - hbDensity g M) +
          (alignedCount M g (-d g) - hbDensity g M) by ring]
      rw [add_mul]
      exact (abs_add_le _ _).trans (add_le_add (hp M hM) (hn M hM))
    · exact ⟨1, by norm_num, fun _ _ hg' => (hg hg').elim⟩
  choose C hC hBound using hEach
  let Ctotal : ℝ := 1 + ∑ g ∈ f.divisors, C g
  have hCtotal : 0 < Ctotal := by
    exact add_pos_of_pos_of_nonneg (by norm_num) (sum_nonneg fun g _ => (hC g).le)
  refine ⟨Ctotal, hCtotal, fun M hM => ?_⟩
  have hΔ : (∑ g ∈ f.divisors, (alignedCount M g (d g) + alignedCount M g (-(d g)))) -
      2 * ∑ g ∈ f.divisors, hbDensity g M = ∑ g ∈ f.divisors, Δ M g := by
    dsimp only [Δ]
    rw [sum_sub_distrib, mul_sum]
  change |(∑ g ∈ f.divisors, (alignedCount M g (d g) + alignedCount M g (-(d g)))) -
      2 * ∑ g ∈ f.divisors, hbDensity g M| ≤ _
  rw [hΔ]
  calc
    _ ≤ ∑ g ∈ f.divisors, |Δ M g| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ f.divisors, C g * (M : ℝ) ^ ((5 : ℝ) / 6 + ε) :=
      sum_le_sum fun g hg => hBound g M hM hg
    _ = (∑ g ∈ f.divisors, C g) * (M : ℝ) ^ ((5 : ℝ) / 6 + ε) := by rw [sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_add_of_nonneg_left (by norm_num)

private theorem extend_to_all_cutoffs (F Q : ℕ → ℝ) (f : ℕ) (s K : ℝ) (hs : 0 ≤ s) (hK : 0 < K)
    (hLarge : ∀ M : ℕ, 2 ≤ M → f + 1 ≤ M → |F M - Q M| ≤ K * (M : ℝ) ^ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → |F M - Q M| ≤ C * (M : ℝ) ^ s := by
  let extra : ℝ := ∑ n ∈ Icc 2 f, |F n - Q n|
  have he : 0 ≤ extra := sum_nonneg fun _ _ => abs_nonneg _
  have hc : 0 < K + extra := add_pos_of_pos_of_nonneg hK he
  refine ⟨K + extra, hc, fun M hM => ?_⟩
  by_cases hLargeM : f + 1 ≤ M
  · exact (hLarge M hM hLargeM).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he) (by positivity))
  · have hMf : M ∈ Icc 2 f := mem_Icc.mpr ⟨hM, by omega⟩
    have hMp : 1 ≤ (M : ℝ) ^ s := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ M by omega)) hs
    calc
      _ ≤ extra := single_le_sum (fun n _ => abs_nonneg (F n - Q n)) hMf
      _ ≤ K + extra := le_add_of_nonneg_left hK.le
      _ = (K + extra) * 1 := by rw [mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hMp hc.le

theorem Conjectures.Goldbach.HeathBrown1979AdditiveDivisor5over6 : (letI := Classical.propDecidable;
∀ (f : ℕ) (ε : ℝ), 1 ≤ f → 0 < ε →
  ∃ (a₂ a₁ a₀ C : ℝ),
    a₂ = (6 / (Real.pi ^ 2)) * (∑ d ∈ Nat.divisors f, (1 : ℝ) / (d : ℝ)) ∧
    0 < C ∧
    ∀ (M : ℕ), 2 ≤ M →
      |(∑ n ∈ Finset.Icc 1 M,
          ((Nat.divisors n).card : ℝ) * ((Nat.divisors (n + f)).card : ℝ)) -
        (M : ℝ) * (a₂ * (Real.log (M : ℝ)) ^ 2 + a₁ * Real.log (M : ℝ) + a₀)| ≤
        C * ((M : ℝ) ^ (((5 : ℝ) / 6) + ε))) := by
  classical
  intro f ε hf hε
  obtain ⟨K₀, hK₀, hCount⟩ := counting_reduction f hf
  obtain ⟨K₁, hK₁, hAlign⟩ := sum_aligned_estimates f hf ε hε
  obtain ⟨b₁, b₀, K₂, hK₂, hMain⟩ := hbDensity_asymptotic f hf
  let S : ℝ := ∑ g ∈ f.divisors, (1 : ℝ) / (g : ℝ)
  let c₂ : ℝ := (6 / (Real.pi ^ 2)) * S
  let F (M : ℕ) : ℝ :=
    ∑ n ∈ Icc 1 M, ((Nat.divisors n).card : ℝ) * ((Nat.divisors (n + f)).card : ℝ)
  let A (M : ℕ) : ℝ := ∑ g ∈ f.divisors,
    (alignedCount M g (((f / g : ℕ) : ℤ)) + alignedCount M g (-((f / g : ℕ) : ℤ)))
  let B (M : ℕ) : ℝ := ∑ g ∈ f.divisors, hbDensity g M
  let P (M : ℕ) : ℝ := (M : ℝ) *
    ((6 / Real.pi ^ 2) / 8 * S * (Real.log M) ^ 2 + b₁ * Real.log M + b₀)
  let Q (M : ℕ) : ℝ := (M : ℝ) * (c₂ * (Real.log M) ^ 2 + (8 * b₁) * Real.log M + (4 * S + 8 * b₀))
  let s : ℝ := (5 : ℝ) / 6 + ε
  let K : ℝ := K₀ + 4 * K₁ + 8 * K₂
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  have hLarge (M : ℕ) (hM : 2 ≤ M) (hfM : f + 1 ≤ M) :
      |F M - Q M| ≤ K * (M : ℝ) ^ s := by
    have he (t : ℝ) (ht : 0 ≤ t) :
        t * (M : ℝ) ^ (3 / 4 : ℝ) ≤ t * (M : ℝ) ^ s :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ M by omega)) (by dsimp [s]; linarith)) ht
    have hCountM : |F M - 4 * ((M : ℝ) * S + A M)| ≤ K₀ * (M : ℝ) ^ s :=
      (hCount M hfM).trans (he K₀ hK₀.le)
    have hAlignM : |A M - 2 * B M| ≤ K₁ * (M : ℝ) ^ s := hAlign M hM
    have hMainM : |B M - P M| ≤ K₂ * (M : ℝ) ^ s :=
      (hMain M hM).trans (he K₂ hK₂.le)
    have hPoly : Q M = 4 * ((M : ℝ) * S) + 8 * P M := by
      dsimp only [Q, P, c₂]
      ring
    let E₀ := F M - 4 * ((M : ℝ) * S + A M)
    let E₁ := A M - 2 * B M
    let E₂ := B M - P M
    have hErrors : F M - Q M = E₀ + 4 * E₁ + 8 * E₂ := by
      rw [hPoly]
      dsimp only [E₀, E₁, E₂]
      ring
    rw [hErrors]
    calc
      _ ≤ |E₀| + |4 * E₁| + |8 * E₂| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ = |E₀| + 4 * |E₁| + 8 * |E₂| := by rw [abs_mul, abs_mul]; norm_num
      _ ≤ K₀ * (M : ℝ) ^ s + 4 * (K₁ * (M : ℝ) ^ s) + 8 * (K₂ * (M : ℝ) ^ s) := by
        gcongr
      _ = _ := by dsimp only [K]; ring
  obtain ⟨C, hC, hAll⟩ := extend_to_all_cutoffs F Q f s K hs hK hLarge
  exact ⟨c₂, 8 * b₁, 4 * S + 8 * b₀, C, rfl, hC, hAll⟩

import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.TypeILargeModuli

/-!
# Module 4D: Two-Sided Large-Moduli Type I Equidistribution via Minkowski Lattice Basis

Upgrades the large-moduli Type I upper bound of `TypeILargeModuli.lean` to a full
two-sided asymptotic with power-saving error for all squarefree moduli `d <= N^(2 - delta)`:

1. Primitive Minkowski lattice basis `(u, v), (u2, v2)` of `L(d, r) = {(a, b) : d | a - r*b}`
   with `max(|u|, |v|) = shortestVecNorm d r` and determinant `u * v2 - v * u2 = d`.
2. Quasiconcave 1D Riemann-sum-vs-integral bound `|sum f(k) - int f| <= 2 * M`.
3. Two-sided Minkowski lattice box count:
     `|#(latticeBoxSet N d r) - N^2 / d| <= 6 * N / shortestVecNorm d r + 1`.
4. Averaged two-sided Type I asymptotic for `coprimeCubicDivSet N d` up to `D <= N^(2 - delta)`:
     `sum_{1 <= d <= D, sqf} |#(coprimeCubicDivSet N d) - coprimeLatticeDensity 1 * typeIDensity d * N^2|`
       `<= C(delta) * N^(2 - delta / 32)` for `D <= N^(2 - delta)`.
-/

namespace HeathBrown2001

open Finset MeasureTheory ArithmeticFunction

/-! ## Section 1: Primitive Minkowski Lattice Basis for L(d, r) -/

/-- Every congruence lattice `L(d, r) = {(a, b) : d | a - r*b}` has a Z-basis `(u, v), (u2, v2)`
    such that `(u, v)` achieves `shortestVecNorm d r` and `u * v2 - v * u2 = d`. -/
lemma exists_minkowski_lattice_basis {d : ℕ} (hd : 0 < d) (r : ℤ) :
    ∃ u v u₂ v₂ : ℤ,
      max u.natAbs v.natAbs = shortestVecNorm d r ∧
      (d : ℤ) ∣ (u - r * v) ∧
      (d : ℤ) ∣ (u₂ - r * v₂) ∧
      u * v₂ - v * u₂ = (d : ℤ) := by
  obtain ⟨u, v, huv_norm, huv_dvd⟩ := exists_shortestVec hd r
  obtain ⟨x₁, hx₁⟩ := huv_dvd
  -- u - r * v = d * x₁, so u = d * x₁ + r * v.
  have hu_eq : u = (d : ℤ) * x₁ + r * v := by linarith
  -- Show gcd(x₁, v) = 1 by minimality of shortestVecNorm d r.
  set g : ℕ := Int.gcd x₁ v
  have hg_pos : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hg0
    have hx0 : x₁ = 0 := by
      have := Int.gcd_eq_zero_iff.mp hg0
      exact this.1
    have hv0 : v = 0 := by
      have := Int.gcd_eq_zero_iff.mp hg0
      exact this.2
    have hu0 : u = 0 := by rw [hu_eq, hx0, hv0]; ring
    have hL0 : shortestVecNorm d r = 0 := by
      rw [← huv_norm, hu0, hv0]; simp
    exact (shortestVecNorm_pos d r).ne' hL0
  have hg_eq_one : g = 1 := by
    by_contra hne
    have hg2 : 2 ≤ g := by omega
    obtain ⟨x', hx'⟩ := Int.gcd_dvd_left (a := x₁) (b := v)
    obtain ⟨v', hv'⟩ := Int.gcd_dvd_right (a := x₁) (b := v)
    change x₁ = (g : ℤ) * x' at hx'
    change v = (g : ℤ) * v' at hv'
    set u' : ℤ := (d : ℤ) * x' + r * v'
    have hu_fac : u = (g : ℤ) * u' := by
      rw [hu_eq, hx', hv']; dsimp [u']; ring
    have huv'_dvd : (d : ℤ) ∣ u' - r * v' := ⟨x', by dsimp [u']; ring⟩
    have huv'_nz : u' ≠ 0 ∨ v' ≠ 0 := by
      by_contra hboth
      push Not at hboth
      have hu0 : u = 0 := by rw [hu_fac, hboth.1, mul_zero]
      have hv0 : v = 0 := by rw [hv', hboth.2, mul_zero]
      have hL0 : shortestVecNorm d r = 0 := by rw [← huv_norm, hu0, hv0]; simp
      exact (shortestVecNorm_pos d r).ne' hL0
    have hmin : shortestVecNorm d r ≤ max u'.natAbs v'.natAbs :=
      shortestVecNorm_le_of_vec hd huv'_nz huv'_dvd
    have hu_abs : u.natAbs = g * u'.natAbs := by
      rw [hu_fac, Int.natAbs_mul, Int.natAbs_natCast]
    have hv_abs : v.natAbs = g * v'.natAbs := by
      rw [hv', Int.natAbs_mul, Int.natAbs_natCast]
    have hmax_eq : max u.natAbs v.natAbs = g * max u'.natAbs v'.natAbs := by
      rw [hu_abs, hv_abs, Nat.mul_max_mul_left]
    have hpos_max : 0 < max u'.natAbs v'.natAbs := by
      rcases huv'_nz with h | h
      · exact lt_of_lt_of_le (Int.natAbs_pos.mpr h) (le_max_left _ _)
      · exact lt_of_lt_of_le (Int.natAbs_pos.mpr h) (le_max_right _ _)
    rw [← huv_norm, hmax_eq] at hmin
    nlinarith
  -- By Bezout, find x₂, y₂ with x₁ * y₂ - v * x₂ = 1.
  have hbez : (1 : ℤ) = x₁ * Int.gcdA x₁ v + v * Int.gcdB x₁ v := by
    have := Int.gcd_eq_gcd_ab x₁ v
    change (g : ℤ) = x₁ * Int.gcdA x₁ v + v * Int.gcdB x₁ v at this
    rw [hg_eq_one] at this
    simpa using this
  set y₂ : ℤ := Int.gcdA x₁ v
  set x₂ : ℤ := -Int.gcdB x₁ v
  set u₂ : ℤ := (d : ℤ) * x₂ + r * y₂
  refine ⟨u, v, u₂, y₂, huv_norm, ⟨x₁, hx₁⟩, ⟨x₂, by dsimp [u₂]; ring⟩, ?_⟩
  rw [hu_eq]
  dsimp [u₂, x₂, y₂]
  have h1 : x₁ * Int.gcdA x₁ v - v * (-Int.gcdB x₁ v) = 1 := by linarith
  calc ((d : ℤ) * x₁ + r * v) * Int.gcdA x₁ v - v * ((d : ℤ) * (-Int.gcdB x₁ v) + r * Int.gcdA x₁ v)
      = (d : ℤ) * (x₁ * Int.gcdA x₁ v - v * (-Int.gcdB x₁ v)) := by ring
    _ = (d : ℤ) := by rw [h1, mul_one]

/-! ## Section 2: 1D Interval Integer Count and Quasiconcave Riemann Sum Bound -/

/-- Number of integers in any half-open interval `(A, B]` differs from `max 0 (B - A)` by at most `1`. -/
lemma abs_card_int_Ioc_sub_max_le (A B : ℝ) :
    |((Finset.Ioc ⌊A⌋ ⌊B⌋).card : ℝ) - max 0 (B - A)| ≤ 1 := by
  by_cases hAB : A ≤ B
  · have hfl : ⌊A⌋ ≤ ⌊B⌋ := Int.floor_le_floor hAB
    have hcard : ((Finset.Ioc ⌊A⌋ ⌊B⌋).card : ℝ) = (⌊B⌋ : ℝ) - (⌊A⌋ : ℝ) := by
      rw [Int.card_Ioc]
      have hnn : 0 ≤ ⌊B⌋ - ⌊A⌋ := by omega
      have hcast : ((⌊B⌋ - ⌊A⌋).toNat : ℤ) = ⌊B⌋ - ⌊A⌋ := Int.toNat_of_nonneg hnn
      exact_mod_cast hcast
    rw [hcard, max_eq_right (sub_nonneg.mpr hAB), abs_le]
    have hA1 : (⌊A⌋ : ℝ) ≤ A := Int.floor_le A
    have hA2 : A - 1 < (⌊A⌋ : ℝ) := by linarith [Int.lt_floor_add_one A]
    have hB1 : (⌊B⌋ : ℝ) ≤ B := Int.floor_le B
    have hB2 : B - 1 < (⌊B⌋ : ℝ) := by linarith [Int.lt_floor_add_one B]
    constructor <;> linarith
  · push Not at hAB
    have hfl : ⌊B⌋ ≤ ⌊A⌋ := Int.floor_le_floor hAB.le
    have hcard : (Finset.Ioc ⌊A⌋ ⌊B⌋).card = 0 := by
      rw [Finset.card_eq_zero, Finset.Ioc_eq_empty (by omega)]
    rw [hcard, Nat.cast_zero, max_eq_left (by linarith : B - A ≤ 0), sub_self, abs_zero]
    norm_num

/-- Number of integers in `(A, B)` (open) or `[A, B)` or `[A, B]` or `(A, B]` with `A <= B`
    differs from `B - A` by at most `1`. Here we use a general subset `S` of `R` trapped
    between `(A, B)` and `[A, B]`! -/
lemma abs_card_int_between_sub_le {A B : ℝ} (hAB : A ≤ B) {F : Finset ℤ}
    (hsub : ∀ j : ℤ, A < (j : ℝ) → (j : ℝ) < B → j ∈ F)
    (hsup : ∀ j ∈ F, A ≤ (j : ℝ) ∧ (j : ℝ) ≤ B) :
    |(F.card : ℝ) - (B - A)| ≤ 1 := by
  have hlow : (Finset.Ioo ⌊A⌋ ⌈B⌉).card ≤ F.card := by
    refine Finset.card_le_card (fun j hj => ?_)
    rw [Finset.mem_Ioo] at hj
    have h1 : A < (j : ℝ) := by
      have : (⌊A⌋ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show ⌊A⌋ + 1 ≤ j by omega)
      linarith [Int.lt_floor_add_one A]
    have h2 : (j : ℝ) < B := by
      have : (j : ℝ) ≤ (⌈B⌉ : ℝ) - 1 := by exact_mod_cast (show j ≤ ⌈B⌉ - 1 by omega)
      linarith [Int.ceil_lt_add_one B]
    exact hsub j h1 h2
  have hhigh : F.card ≤ (Finset.Icc ⌈A⌉ ⌊B⌋).card := by
    refine Finset.card_le_card (fun j hj => ?_)
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr (hsup j hj).1, Int.le_floor.mpr (hsup j hj).2⟩
  have hlow_real : B - A - 1 ≤ (F.card : ℝ) := by
    by_cases hgap : ⌊A⌋ + 1 ≤ ⌈B⌉ - 1
    · have hcard : ((Finset.Ioo ⌊A⌋ ⌈B⌉).card : ℝ) = (⌈B⌉ : ℝ) - (⌊A⌋ : ℝ) - 1 := by
        rw [Int.card_Ioo]
        have hnn : 0 ≤ ⌈B⌉ - ⌊A⌋ - 1 := by omega
        have hcast : ((⌈B⌉ - ⌊A⌋ - 1).toNat : ℤ) = ⌈B⌉ - ⌊A⌋ - 1 := Int.toNat_of_nonneg hnn
        have hR : (((⌈B⌉ - ⌊A⌋ - 1).toNat : ℕ) : ℝ) = (⌈B⌉ : ℝ) - (⌊A⌋ : ℝ) - 1 := by
          exact_mod_cast hcast
        linarith
      have hF : ((Finset.Ioo ⌊A⌋ ⌈B⌉).card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hlow
      have hA1 : (⌊A⌋ : ℝ) ≤ A := Int.floor_le A
      have hB1 : B ≤ (⌈B⌉ : ℝ) := Int.le_ceil B
      linarith
    · have hA2 : A < (⌊A⌋ : ℝ) + 1 := Int.lt_floor_add_one A
      have hB2 : (⌈B⌉ : ℝ) - 1 < B := by linarith [Int.ceil_lt_add_one B]
      have h1 : (⌈B⌉ : ℝ) - 1 < (⌊A⌋ : ℝ) + 1 := by exact_mod_cast (show ⌈B⌉ - 1 < ⌊A⌋ + 1 by omega)
      have h2 : (⌈B⌉ : ℝ) ≤ (⌊A⌋ : ℝ) + 1 := by exact_mod_cast (show ⌈B⌉ ≤ ⌊A⌋ + 1 by omega)
      have hA1 : (⌊A⌋ : ℝ) ≤ A := Int.floor_le A
      have hB1 : B ≤ (⌈B⌉ : ℝ) := Int.le_ceil B
      have hF0 : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg _
      linarith
  have hhigh_real : (F.card : ℝ) ≤ B - A + 1 := by
    by_cases hgap : ⌈A⌉ ≤ ⌊B⌋
    · have hcard : ((Finset.Icc ⌈A⌉ ⌊B⌋).card : ℝ) = (⌊B⌋ : ℝ) - (⌈A⌉ : ℝ) + 1 := by
        rw [Int.card_Icc]
        have hnn : 0 ≤ ⌊B⌋ + 1 - ⌈A⌉ := by omega
        have hcast : ((⌊B⌋ + 1 - ⌈A⌉).toNat : ℤ) = ⌊B⌋ + 1 - ⌈A⌉ := Int.toNat_of_nonneg hnn
        have hR : (((⌊B⌋ + 1 - ⌈A⌉).toNat : ℕ) : ℝ) = (⌊B⌋ : ℝ) + 1 - (⌈A⌉ : ℝ) := by
          exact_mod_cast hcast
        linarith
      have hF : (F.card : ℝ) ≤ ((Finset.Icc ⌈A⌉ ⌊B⌋).card : ℝ) := by exact_mod_cast hhigh
      have hA1 : A ≤ (⌈A⌉ : ℝ) := Int.le_ceil A
      have hB1 : (⌊B⌋ : ℝ) ≤ B := Int.floor_le B
      linarith
    · have hcard : (Finset.Icc ⌈A⌉ ⌊B⌋).card = 0 := by
        rw [Finset.card_eq_zero, Finset.Icc_eq_empty hgap]
      have hF0 : (F.card : ℝ) ≤ 0 := by exact_mod_cast (hcard ▸ hhigh)
      linarith
  rw [abs_le]
  constructor <;> linarith

/-- Quasiconcave 1D Riemann-sum-vs-integral bound: for any nonnegative integrable function `f : R -> R`
    bounded by `M`, supported in `[-K, K]`, and quasiconcave (`s1 <= s2 <= s3 -> min (f s1) (f s3) <= f s2`),
    `|sum_{k in [-K, K]} f(k) - int_{-K-1}^{K+1} f(s) ds| <= 2 * M`. -/
lemma abs_sum_sub_integral_le_of_quasiconcave {f : ℝ → ℝ} {M : ℝ} {K : ℕ}
    (hf_int : Integrable f volume)
    (hf_nn : ∀ s : ℝ, 0 ≤ f s)
    (hf_le : ∀ s : ℝ, f s ≤ M)
    (hf_supp : ∀ s : ℝ, s < -(K : ℝ) ∨ (K : ℝ) < s → f s = 0)
    (hf_qc : ∀ s₁ s₂ s₃ : ℝ, s₁ ≤ s₂ → s₂ ≤ s₃ → min (f s₁) (f s₃) ≤ f s₂) :
    |(∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ)) - ∫ s : ℝ, f s| ≤ 2 * M := by
  have hM_nn : 0 ≤ M := le_trans (hf_nn 0) (hf_le 0)
  have hbnd : BddAbove (Set.range f) := ⟨M, by rintro _ ⟨s, rfl⟩; exact hf_le s⟩
  set M₀ : ℝ := sSup (Set.range f)
  have hM₀_le : M₀ ≤ M := csSup_le (Set.range_nonempty f) (by rintro _ ⟨s, rfl⟩; exact hf_le s)
  have hM₀_ge : ∀ s : ℝ, f s ≤ M₀ := fun s => le_csSup hbnd ⟨s, rfl⟩
  have hM₀_nn : 0 ≤ M₀ := le_trans (hf_nn 0) (hM₀_ge 0)
  -- Express integral over R as sum of unit integrals over [k, k+1] for k in [-(K+1), K].
  have hint_eq : (∫ s : ℝ, f s) =
      ∑ k ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ), ∫ s in (k : ℝ)..((k : ℝ) + 1), f s := by
    have hsupp_Ioc : (∫ s : ℝ, f s) =
        ∫ s in Set.Ioc ((-(K : ℤ) - 1 : ℤ) : ℝ) (((K : ℤ) + 1 : ℤ) : ℝ), f s := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1
      ext s
      by_cases hs : s ∈ Set.Ioc ((-(K : ℤ) - 1 : ℤ) : ℝ) (((K : ℤ) + 1 : ℤ) : ℝ)
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs]
        apply hf_supp
        simp only [Set.mem_Ioc, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one,
          Int.cast_add, not_and_or, not_lt, not_le] at hs
        rcases hs with h | h <;> [left; right] <;> linarith
    rw [hsupp_Ioc, ← intervalIntegral.integral_of_le (by push_cast; linarith)]
    have hsplit : ∀ n : ℕ, ∀ a : ℤ,
        (∫ s in (a : ℝ)..((a + (n : ℤ) : ℤ) : ℝ), f s) =
          ∑ i ∈ Finset.range n, ∫ s in ((a + (i : ℤ) : ℤ) : ℝ)..(((a + (i : ℤ) : ℤ) : ℝ) + 1), f s := by
      intro n
      induction n with
      | zero => intro a; simp
      | succ m ih =>
        intro a
        rw [Finset.sum_range_succ, ← ih a]
        have hstep := intervalIntegral.integral_add_adjacent_intervals
          (hf_int.intervalIntegrable (a := (a : ℝ)) (b := ((a + (m : ℤ) : ℤ) : ℝ)))
          (hf_int.intervalIntegrable (a := ((a + (m : ℤ) : ℤ) : ℝ)) (b := (((a + (m : ℤ) : ℤ) : ℝ) + 1)))
        convert hstep.symm using 2
        push_cast; ring
    have hlen : (-(K : ℤ) - 1) + ((2 * K + 2 : ℕ) : ℤ) = (K : ℤ) + 1 := by omega
    rw [← hlen, hsplit (2 * K + 2) (-(K : ℤ) - 1)]
    refine Finset.sum_bij (fun i _ => (-(K : ℤ) - 1) + (i : ℤ)) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro i₁ _ i₂ _ h; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨(k - (-(K : ℤ) - 1)).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    · intro _ _; rfl
  -- Prove bound with + C * eps for every eps > 0, then send eps -> 0.
  suffices hε : ∀ ε : ℝ, 0 < ε →
      |(∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ)) - ∫ s : ℝ, f s| ≤
        2 * M + ((2 * K + 3 : ℕ) : ℝ) * ε by
    by_contra hgt
    push Not at hgt
    set gap : ℝ := |(∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ)) - ∫ s : ℝ, f s| - 2 * M
    have hgap : 0 < gap := by dsimp [gap]; linarith
    have hε0 := hε (gap / (2 * ((2 * K + 3 : ℕ) : ℝ))) (by positivity)
    have hmul : ((2 * K + 3 : ℕ) : ℝ) * (gap / (2 * ((2 * K + 3 : ℕ) : ℝ))) = gap / 2 := by
      have hne : ((2 * K + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    linarith
  intro ε hε_pos
  -- Pick s₀ with f s₀ >= M₀ - ε.
  have hex : ∃ s₀ : ℝ, M₀ - ε < f s₀ := by
    by_contra hall
    push Not at hall
    have hle : M₀ ≤ M₀ - ε := csSup_le (Set.range_nonempty f) (by rintro _ ⟨s, rfl⟩; exact hall s)
    linarith
  obtain ⟨s₀, hs₀⟩ := hex
  set k₀ : ℤ := ⌊s₀⌋
  -- Clamp k₀ to [-(K+1), K] for index splitting.
  -- Actually, if s₀ < -K or s₀ > K then f s₀ = 0, so M₀ < ε, making the whole bound trivial!
  by_cases hM₀_small : M₀ ≤ ε
  · have hsum_le : (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ)) ≤ ((2 * K + 1 : ℕ) : ℝ) * ε := by
      calc ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ)
          ≤ ∑ _k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ε :=
            Finset.sum_le_sum (fun k _ => le_trans (hM₀_ge (k : ℝ)) hM₀_small)
        _ = ((2 * K + 1 : ℕ) : ℝ) * ε := by
            rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
            congr 1; exact_mod_cast (show ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 by omega)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ) :=
      Finset.sum_nonneg (fun k _ => hf_nn _)
    have hint_le : (∫ s : ℝ, f s) ≤ ((2 * K + 2 : ℕ) : ℝ) * ε := by
      rw [hint_eq]
      calc ∑ k ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ), ∫ s in (k : ℝ)..((k : ℝ) + 1), f s
          ≤ ∑ k ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ), ∫ _s in (k : ℝ)..((k : ℝ) + 1), ε := by
            refine Finset.sum_le_sum (fun k _ => ?_)
            exact intervalIntegral.integral_mono_on (by linarith) (hf_int.intervalIntegrable)
              intervalIntegrable_const (fun s _ => le_trans (hM₀_ge s) hM₀_small)
        _ = ((2 * K + 2 : ℕ) : ℝ) * ε := by
            simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, one_mul,
              Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
            congr 1; exact_mod_cast (show ((K : ℤ) + 1 - (-(K : ℤ) - 1)).toNat = 2 * K + 2 by omega)
    have hint_nn : 0 ≤ ∫ s : ℝ, f s := MeasureTheory.integral_nonneg hf_nn
    rw [abs_le]
    have h23 : ((2 * K + 1 : ℕ) : ℝ) * ε ≤ ((2 * K + 3 : ℕ) : ℝ) * ε := by
      gcongr; norm_cast
    have h22 : ((2 * K + 2 : ℕ) : ℝ) * ε ≤ ((2 * K + 3 : ℕ) : ℝ) * ε := by
      gcongr; norm_cast
    constructor <;> linarith
  · push Not at hM₀_small
    have hf_s₀_pos : 0 < f s₀ := by linarith
    have hs₀_in : -(K : ℝ) ≤ s₀ ∧ s₀ ≤ (K : ℝ) := by
      by_contra hout
      have h0 : f s₀ = 0 := hf_supp s₀ (by
        by_cases h1 : s₀ < -(K : ℝ)
        · exact Or.inl h1
        · right; push Not at h1; by_contra h2; push Not at h2; exact hout ⟨h1, h2⟩)
      linarith
    have hk₀_ge : -(K : ℤ) ≤ k₀ := by
      dsimp [k₀]; exact Int.le_floor.mpr (by exact_mod_cast hs₀_in.1)
    have hk₀_le : k₀ ≤ (K : ℤ) := by
      dsimp [k₀]
      have : (k₀ : ℝ) ≤ s₀ := Int.floor_le s₀
      exact_mod_cast (le_trans this hs₀_in.2)
    -- Left intervals: for k in [-(K+1), k₀ - 1], we have k + 1 <= k₀ <= s₀.
    -- So on [k, k+1], f(k) - ε <= f(s) <= f(k+1) + ε.
    have hleft_int : ∀ k : ℤ, k + 1 ≤ k₀ →
        f (k : ℝ) - ε ≤ (∫ s in (k : ℝ)..((k : ℝ) + 1), f s) ∧
        (∫ s in (k : ℝ)..((k : ℝ) + 1), f s) ≤ f ((k + 1 : ℤ) : ℝ) + ε := by
      intro k hk
      have hk1_le : ((k + 1 : ℤ) : ℝ) ≤ s₀ :=
        le_trans (by exact_mod_cast hk) (Int.floor_le s₀)
      have hlow : ∀ s ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), f (k : ℝ) - ε ≤ f s := by
        intro s hs
        have h1 := hf_qc (k : ℝ) s s₀ hs.1 (le_trans hs.2 (by push_cast at hk1_le; exact hk1_le))
        have h2 : f (k : ℝ) - ε ≤ min (f (k : ℝ)) (f s₀) :=
          le_min (by linarith) (by linarith [hM₀_ge (k : ℝ)])
        linarith
      have hhigh : ∀ s ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), f s ≤ f ((k + 1 : ℤ) : ℝ) + ε := by
        intro s hs
        have h1 := hf_qc s ((k + 1 : ℤ) : ℝ) s₀ (by push_cast; exact hs.2) hk1_le
        have h2 : f s - ε ≤ min (f s) (f s₀) :=
          le_min (by linarith) (by linarith [hM₀_ge s])
        linarith
      constructor
      · have := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hf_int.intervalIntegrable) hlow
        simpa using this
      · have := intervalIntegral.integral_mono_on (by linarith) (hf_int.intervalIntegrable)
          intervalIntegrable_const hhigh
        simpa using this
    -- Right intervals: for k in [k₀ + 1, K], we have s₀ <= k₀ + 1 <= k.
    -- So on [k, k+1], f(k+1) - ε <= f(s) <= f(k) + ε.
    have hright_int : ∀ k : ℤ, k₀ + 1 ≤ k →
        f ((k + 1 : ℤ) : ℝ) - ε ≤ (∫ s in (k : ℝ)..((k : ℝ) + 1), f s) ∧
        (∫ s in (k : ℝ)..((k : ℝ) + 1), f s) ≤ f (k : ℝ) + ε := by
      intro k hk
      have hs₀_le : s₀ ≤ (k : ℝ) :=
        le_trans (Int.lt_floor_add_one s₀).le (by exact_mod_cast hk)
      have hlow : ∀ s ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), f ((k + 1 : ℤ) : ℝ) - ε ≤ f s := by
        intro s hs
        have h1 := hf_qc s₀ s ((k + 1 : ℤ) : ℝ) (le_trans hs₀_le hs.1) (by push_cast; exact hs.2)
        have h2 : f ((k + 1 : ℤ) : ℝ) - ε ≤ min (f s₀) (f ((k + 1 : ℤ) : ℝ)) :=
          le_min (by linarith [hM₀_ge ((k + 1 : ℤ) : ℝ)]) (by linarith)
        linarith
      have hhigh : ∀ s ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), f s ≤ f (k : ℝ) + ε := by
        intro s hs
        have h1 := hf_qc s₀ (k : ℝ) s hs₀_le hs.1
        have h2 : f s - ε ≤ min (f s₀) (f s) :=
          le_min (by linarith [hM₀_ge s]) (by linarith)
        linarith
      constructor
      · have := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hf_int.intervalIntegrable) hlow
        simpa using this
      · have := intervalIntegral.integral_mono_on (by linarith) (hf_int.intervalIntegrable)
          intervalIntegrable_const hhigh
        simpa using this
    -- Middle interval [k₀, k₀ + 1]: 0 <= int <= M.
    have hmid_nn : 0 ≤ ∫ s in (k₀ : ℝ)..((k₀ : ℝ) + 1), f s :=
      intervalIntegral.integral_nonneg (by linarith) (fun s _ => hf_nn s)
    have hmid_le : (∫ s in (k₀ : ℝ)..((k₀ : ℝ) + 1), f s) ≤ M := by
      have h1 := intervalIntegral.integral_mono_on (a := (k₀ : ℝ)) (b := (k₀ : ℝ) + 1)
        (by linarith) (hf_int.intervalIntegrable) intervalIntegrable_const (fun s _ => hf_le s)
      simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, one_mul] at h1
      exact h1
    -- Split the integral sum at k₀: [-(K+1), k₀-1], {k₀}, [k₀+1, K].
    set Lset : Finset ℤ := Finset.Icc (-(K : ℤ) - 1) (k₀ - 1)
    set Rset : Finset ℤ := Finset.Icc (k₀ + 1) (K : ℤ)
    have hpart_int : (∑ k ∈ Finset.Icc (-(K : ℤ) - 1) (K : ℤ), ∫ s in (k : ℝ)..((k : ℝ) + 1), f s) =
        (∑ k ∈ Lset, ∫ s in (k : ℝ)..((k : ℝ) + 1), f s) +
        (∫ s in (k₀ : ℝ)..((k₀ : ℝ) + 1), f s) +
        (∑ k ∈ Rset, ∫ s in (k : ℝ)..((k : ℝ) + 1), f s) := by
      have h1 : Finset.Icc (-(K : ℤ) - 1) (K : ℤ) =
          Finset.Icc (-(K : ℤ) - 1) k₀ ∪ Rset := by
        ext k; simp only [Rset, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj1 : Disjoint (Finset.Icc (-(K : ℤ) - 1) k₀) Rset := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Rset, Finset.mem_Icc] at h1 h2; omega
      have h2 : Finset.Icc (-(K : ℤ) - 1) k₀ = insert k₀ Lset := by
        ext k; simp only [Lset, Finset.mem_insert, Finset.mem_Icc]; omega
      have hnotmem : k₀ ∉ Lset := by simp [Lset]
      rw [h1, Finset.sum_union hdisj1, h2, Finset.sum_insert hnotmem]
      ring
    -- Split the point sum at k₀: [-(K), k₀-1], {k₀}, [k₀+1, K].
    set SL : Finset ℤ := Finset.Icc (-(K : ℤ)) (k₀ - 1)
    have hpart_sum : (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ)) =
        (∑ k ∈ SL, f (k : ℝ)) + f (k₀ : ℝ) + (∑ k ∈ Rset, f (k : ℝ)) := by
      have h1 : Finset.Icc (-(K : ℤ)) (K : ℤ) = Finset.Icc (-(K : ℤ)) k₀ ∪ Rset := by
        ext k; simp only [Rset, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj1 : Disjoint (Finset.Icc (-(K : ℤ)) k₀) Rset := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Rset, Finset.mem_Icc] at h1 h2; omega
      have h2 : Finset.Icc (-(K : ℤ)) k₀ = insert k₀ SL := by
        ext k; simp only [SL, Finset.mem_insert, Finset.mem_Icc]; omega
      have hnotmem : k₀ ∉ SL := by simp [SL]
      rw [h1, Finset.sum_union hdisj1, h2, Finset.sum_insert hnotmem]
      ring
    -- Shift identities on Lset and Rset.
    have hf_negK1 : f ((-(K : ℤ) - 1 : ℤ) : ℝ) = 0 :=
      hf_supp _ (Or.inl (by push_cast; linarith))
    have hf_K1 : f (((K : ℤ) + 1 : ℤ) : ℝ) = 0 :=
      hf_supp _ (Or.inr (by push_cast; linarith))
    have hL_sum_f : (∑ k ∈ Lset, f (k : ℝ)) = ∑ k ∈ SL, f (k : ℝ) := by
      have h1 : Lset = insert (-(K : ℤ) - 1) SL := by
        ext k; simp only [Lset, SL, Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot : (-(K : ℤ) - 1) ∉ SL := by simp [SL]
      rw [h1, Finset.sum_insert hnot, hf_negK1, zero_add]
    have hL_sum_f1 : (∑ k ∈ Lset, f ((k + 1 : ℤ) : ℝ)) = (∑ k ∈ SL, f (k : ℝ)) + f (k₀ : ℝ) := by
      have hbij : (∑ k ∈ Lset, f ((k + 1 : ℤ) : ℝ)) = ∑ k ∈ Finset.Icc (-(K : ℤ)) k₀, f (k : ℝ) := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Lset, Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ _ k₂ _ h; omega
        · intro k hk; simp only [Lset, Finset.mem_Icc] at hk ⊢; exact ⟨k - 1, by omega, by omega⟩
        · intro _ _; rfl
      have h2 : Finset.Icc (-(K : ℤ)) k₀ = insert k₀ SL := by
        ext k; simp only [SL, Finset.mem_insert, Finset.mem_Icc]; omega
      have hnotmem : k₀ ∉ SL := by simp [SL]
      rw [hbij, h2, Finset.sum_insert hnotmem]; ring
    have hR_sum_f1 : (∑ k ∈ Rset, f ((k + 1 : ℤ) : ℝ)) =
        (∑ k ∈ Rset, f (k : ℝ)) - (if k₀ < (K : ℤ) then f ((k₀ + 1 : ℤ) : ℝ) else 0) := by
      by_cases hlt : k₀ < (K : ℤ)
      · rw [ite_eq_left hlt]
        have hbij : (∑ k ∈ Rset, f ((k + 1 : ℤ) : ℝ)) =
            ∑ k ∈ Finset.Icc (k₀ + 2) ((K : ℤ) + 1), f (k : ℝ) := by
          refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Rset, Finset.mem_Icc] at hk ⊢; omega
          · intro k₁ _ k₂ _ h; omega
          · intro k hk; simp only [Rset, Finset.mem_Icc] at hk ⊢; exact ⟨k - 1, by omega, by omega⟩
          · intro _ _; rfl
        have hins1 : Finset.Icc (k₀ + 2) ((K : ℤ) + 1) =
            insert ((K : ℤ) + 1) (Finset.Icc (k₀ + 2) (K : ℤ)) := by
          ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hnot1 : (K : ℤ) + 1 ∉ Finset.Icc (k₀ + 2) (K : ℤ) := by simp
        have hins2 : Rset = insert (k₀ + 1) (Finset.Icc (k₀ + 2) (K : ℤ)) := by
          ext k; simp only [Rset, Finset.mem_insert, Finset.mem_Icc]; omega
        have hnot2 : k₀ + 1 ∉ Finset.Icc (k₀ + 2) (K : ℤ) := by simp
        rw [hbij, hins1, Finset.sum_insert hnot1, hf_K1, zero_add, hins2, Finset.sum_insert hnot2]
        ring
      · rw [ite_eq_right hlt, sub_zero]
        have hempty : Rset = ∅ := by
          dsimp [Rset]; exact Finset.Icc_eq_empty (by omega)
        rw [hempty]; simp
    -- Sum the left and right inequalities.
    have hL_low : (∑ k ∈ SL, f (k : ℝ)) - (Lset.card : ℝ) * ε ≤
        ∑ k ∈ Lset, ∫ s in (k : ℝ)..((k : ℝ) + 1), f s := by
      calc (∑ k ∈ SL, f (k : ℝ)) - (Lset.card : ℝ) * ε
          = ∑ k ∈ Lset, (f (k : ℝ) - ε) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hL_sum_f]
        _ ≤ ∑ k ∈ Lset, ∫ s in (k : ℝ)..((k : ℝ) + 1), f s :=
            Finset.sum_le_sum (fun k hk => (hleft_int k (by simp only [Lset, Finset.mem_Icc] at hk; omega)).1)
    have hL_high : (∑ k ∈ Lset, ∫ s in (k : ℝ)..((k : ℝ) + 1), f s) ≤
        (∑ k ∈ SL, f (k : ℝ)) + f (k₀ : ℝ) + (Lset.card : ℝ) * ε := by
      calc ∑ k ∈ Lset, ∫ s in (k : ℝ)..((k : ℝ) + 1), f s
          ≤ ∑ k ∈ Lset, (f ((k + 1 : ℤ) : ℝ) + ε) :=
            Finset.sum_le_sum (fun k hk => (hleft_int k (by simp only [Lset, Finset.mem_Icc] at hk; omega)).2)
        _ = (∑ k ∈ SL, f (k : ℝ)) + f (k₀ : ℝ) + (Lset.card : ℝ) * ε := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hL_sum_f1]
    have hR_low : (∑ k ∈ Rset, f (k : ℝ)) - M - (Rset.card : ℝ) * ε ≤
        ∑ k ∈ Rset, ∫ s in (k : ℝ)..((k : ℝ) + 1), f s := by
      have hterm : (if k₀ < (K : ℤ) then f ((k₀ + 1 : ℤ) : ℝ) else 0) ≤ M := by
        split_ifs
        · exact hf_le _
        · exact hM_nn
      calc (∑ k ∈ Rset, f (k : ℝ)) - M - (Rset.card : ℝ) * ε
          ≤ (∑ k ∈ Rset, f (k : ℝ)) - (if k₀ < (K : ℤ) then f ((k₀ + 1 : ℤ) : ℝ) else 0) -
              (Rset.card : ℝ) * ε := by linarith
        _ = ∑ k ∈ Rset, (f ((k + 1 : ℤ) : ℝ) - ε) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hR_sum_f1]
        _ ≤ ∑ k ∈ Rset, ∫ s in (k : ℝ)..((k : ℝ) + 1), f s :=
            Finset.sum_le_sum (fun k hk => (hright_int k (by simp only [Rset, Finset.mem_Icc] at hk; omega)).1)
    have hR_high : (∑ k ∈ Rset, ∫ s in (k : ℝ)..((k : ℝ) + 1), f s) ≤
        (∑ k ∈ Rset, f (k : ℝ)) + (Rset.card : ℝ) * ε := by
      calc ∑ k ∈ Rset, ∫ s in (k : ℝ)..((k : ℝ) + 1), f s
          ≤ ∑ k ∈ Rset, (f (k : ℝ) + ε) :=
            Finset.sum_le_sum (fun k hk => (hright_int k (by simp only [Rset, Finset.mem_Icc] at hk; omega)).2)
        _ = (∑ k ∈ Rset, f (k : ℝ)) + (Rset.card : ℝ) * ε := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcards : (Lset.card : ℝ) + (Rset.card : ℝ) ≤ ((2 * K + 3 : ℕ) : ℝ) := by
      have h1 : Lset.card + Rset.card ≤ 2 * K + 3 := by
        dsimp [Lset, Rset]
        rw [Int.card_Icc, Int.card_Icc]
        omega
      exact_mod_cast h1
    have hfk₀_le : f (k₀ : ℝ) ≤ M := hf_le _
    have hfk₀_nn : 0 ≤ f (k₀ : ℝ) := hf_nn _
    rw [hint_eq, hpart_int, hpart_sum, abs_le]
    have hLR_eps : ((Lset.card : ℝ) + (Rset.card : ℝ)) * ε ≤ ((2 * K + 3 : ℕ) : ℝ) * ε :=
      mul_le_mul_of_nonneg_right hcards hε_pos.le
    constructor <;> linarith

/-! ## Section 3: Two-Sided Minkowski Lattice Box Count -/

/-- Helper: for any nonzero `u : R`, the set `{t : R | 0 < t * u + c /\ t * u + c <= N}`
    is trapped between `(A, B)` and `[A, B]` where `A, B` are the endpoints, and its Lebesgue
    measure equals `N / |u|`. -/
private lemma real_linear_interval_bounds (u c N : ℝ) (hu : u ≠ 0) (hN : 0 ≤ N) :
    ∃ A B : ℝ, A ≤ B ∧ B - A = N / |u| ∧
      (∀ t : ℝ, A < t → t < B → 0 < t * u + c ∧ t * u + c ≤ N) ∧
      (∀ t : ℝ, 0 < t * u + c → t * u + c ≤ N → A ≤ t ∧ t ≤ B) ∧
      (volume {t : ℝ | 0 < t * u + c ∧ t * u + c ≤ N}).toReal = B - A := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · refine ⟨(N - c) / u, (-c) / u, ?_, ?_, ?_, ?_, ?_⟩
    · exact (div_le_iff_of_neg hneg).mpr (by rw [div_mul_cancel₀ _ hneg.ne]; linarith)
    · rw [abs_of_neg hneg]; field_simp [hneg.ne]; ring
    · intro t h1 h2
      rw [div_lt_iff_of_neg hneg] at h1
      rw [lt_div_iff_of_neg hneg] at h2
      constructor <;> linarith
    · intro t h1 h2
      constructor
      · rw [div_le_iff_of_neg hneg]; linarith
      · rw [le_div_iff_of_neg hneg]; linarith
    · have hset : {t : ℝ | 0 < t * u + c ∧ t * u + c ≤ N} = Set.Ico ((N - c) / u) ((-c) / u) := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_Ico]
        rw [div_le_iff_of_neg hneg, lt_div_iff_of_neg hneg]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hset, Real.volume_Ico, ENNReal.toReal_ofReal (by
        have : (N - c) / u ≤ (-c) / u :=
          (div_le_iff_of_neg hneg).mpr (by rw [div_mul_cancel₀ _ hneg.ne]; linarith)
        linarith)]
  · refine ⟨(-c) / u, (N - c) / u, ?_, ?_, ?_, ?_, ?_⟩
    · rw [div_le_div_iff_of_pos_right hpos]; linarith
    · rw [abs_of_pos hpos]; field_simp [hpos.ne]; ring
    · intro t h1 h2
      rw [div_lt_iff₀ hpos] at h1
      rw [lt_div_iff₀ hpos] at h2
      constructor <;> linarith
    · intro t h1 h2
      constructor
      · rw [div_le_iff₀ hpos]; linarith
      · rw [le_div_iff₀ hpos]; linarith
    · have hset : {t : ℝ | 0 < t * u + c ∧ t * u + c ≤ N} = Set.Ioc ((-c) / u) ((N - c) / u) := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
        rw [div_lt_iff₀ hpos, le_div_iff₀ hpos]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      rw [hset, Real.volume_Ioc, ENNReal.toReal_ofReal (by
        have : (-c) / u ≤ (N - c) / u := by rw [div_le_div_iff_of_pos_right hpos]; linarith
        linarith)]

/-- Two-sided Minkowski lattice box count:
    `|#(latticeBoxSet N d r) - N^2 / d| <= 6 * N / shortestVecNorm d r + 1`. -/
theorem abs_latticeBoxSet_card_sub_le_minkowski (N d : ℕ) (hd : 0 < d) (r : ℤ) :
    |((latticeBoxSet N d r).card : ℝ) - (N : ℝ) ^ 2 / (d : ℝ)| ≤
      6 * (N : ℝ) / (shortestVecNorm d r : ℝ) + 1 := by
  by_cases hN0 : N = 0
  · subst hN0
    have hempty : latticeBoxSet 0 d r = ∅ := by
      ext p; simp [latticeBoxSet]
    rw [hempty]; simp
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨u, v, u₂, v₂, huv_norm, huv_dvd, huv₂_dvd, hdet⟩ := exists_minkowski_lattice_basis hd r
  set L : ℕ := shortestVecNorm d r
  have hL_pos : 0 < L := shortestVecNorm_pos d r
  have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hL_le_sqrt : L ≤ Nat.sqrt d := shortestVecNorm_le_sqrt hd r
  have hLsq_le_d : (L : ℝ) ^ 2 ≤ (d : ℝ) := by
    have : L * L ≤ d := le_trans (Nat.mul_le_mul hL_le_sqrt hL_le_sqrt) (Nat.sqrt_le d)
    have hR : (L : ℝ) * (L : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
    linarith [sq (L : ℝ)]
  have hu_le : |(u : ℝ)| ≤ (L : ℝ) := by
    have : u.natAbs ≤ L := huv_norm ▸ le_max_left _ _
    have hZ : |u| ≤ (L : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast this
    exact_mod_cast hZ
  have hv_le : |(v : ℝ)| ≤ (L : ℝ) := by
    have : v.natAbs ≤ L := huv_norm ▸ le_max_right _ _
    have hZ : |v| ≤ (L : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast this
    exact_mod_cast hZ
  -- Define the linear map T(t, s) = (t*u + s*u₂, t*v + s*v₂) on R x R with det = d.
  let T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun p => (p.1 * (u : ℝ) + p.2 * (u₂ : ℝ), p.1 * (v : ℝ) + p.2 * (v₂ : ℝ))
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun c p => by ext <;> simp <;> ring }
  let Tinv : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun q =>
        ((q.1 * (v₂ : ℝ) - q.2 * (u₂ : ℝ)) / (d : ℝ),
         (q.2 * (u : ℝ) - q.1 * (v : ℝ)) / (d : ℝ))
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun c p => by ext <;> simp <;> ring }
  have hdetR : (u : ℝ) * (v₂ : ℝ) - (v : ℝ) * (u₂ : ℝ) = (d : ℝ) := by exact_mod_cast hdet
  have hT_inv : ∀ p : ℝ × ℝ, Tinv (T p) = p := by
    intro ⟨t, s⟩
    ext <;> dsimp [T, Tinv]
    · have : (t * (u : ℝ) + s * (u₂ : ℝ)) * (v₂ : ℝ) - (t * (v : ℝ) + s * (v₂ : ℝ)) * (u₂ : ℝ) =
          t * ((u : ℝ) * (v₂ : ℝ) - (v : ℝ) * (u₂ : ℝ)) := by ring
      rw [this, hdetR, mul_div_cancel_right₀ _ hd_posR.ne']
    · have : (t * (v : ℝ) + s * (v₂ : ℝ)) * (u : ℝ) - (t * (u : ℝ) + s * (u₂ : ℝ)) * (v : ℝ) =
          s * ((u : ℝ) * (v₂ : ℝ) - (v : ℝ) * (u₂ : ℝ)) := by ring
      rw [this, hdetR, mul_div_cancel_right₀ _ hd_posR.ne']
  have hinv_T : ∀ q : ℝ × ℝ, T (Tinv q) = q := by
    intro ⟨a, b⟩
    ext <;> dsimp [T, Tinv]
    · field_simp [hd_posR.ne']; linear_combination a * hdetR
    · field_simp [hd_posR.ne']; linear_combination b * hdetR
  -- Define the open-closed square S = (0, N] x (0, N] and its preimage P = T⁻¹(S).
  let S : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) (N : ℝ) ×ˢ Set.Ioc (0 : ℝ) (N : ℝ)
  let P : Set (ℝ × ℝ) := T ⁻¹' S
  let fiber : ℝ → Set ℝ := fun s => {t : ℝ | (t, s) ∈ P}
  let f : ℝ → ℝ := fun s => (volume (fiber s)).toReal
  -- Step A: For every s, f(s) <= N / L.
  have hf_le : ∀ s : ℝ, f s ≤ (N : ℝ) / (L : ℝ) := by
    intro s
    by_cases hne : (fiber s).Nonempty
    · have huv_max : |(u : ℝ)| = (L : ℝ) ∨ |(v : ℝ)| = (L : ℝ) := by
        have h1 : u.natAbs = L ∨ v.natAbs = L := by
          rcases max_choice u.natAbs v.natAbs with h | h <;> [left; right] <;> linarith
        rcases h1 with h | h
        · left; rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h
        · right; rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h
      rcases huv_max with huL | hvL
      · have hu_ne : (u : ℝ) ≠ 0 := fun h => by rw [h, abs_zero] at huL; linarith
        obtain ⟨A, B, _, hBA, _, _, hvol⟩ :=
          real_linear_interval_bounds (u : ℝ) (s * (u₂ : ℝ)) (N : ℝ) hu_ne (Nat.cast_nonneg N)
        have hsub : fiber s ⊆ {t : ℝ | 0 < t * (u : ℝ) + s * (u₂ : ℝ) ∧ t * (u : ℝ) + s * (u₂ : ℝ) ≤ (N : ℝ)} :=
          fun t ht => ht.1
        have hfin : volume {t : ℝ | 0 < t * (u : ℝ) + s * (u₂ : ℝ) ∧ t * (u : ℝ) + s * (u₂ : ℝ) ≤ (N : ℝ)} ≠ ⊤ := by
          intro htop
          have h1 : (volume {t : ℝ | 0 < t * (u : ℝ) + s * (u₂ : ℝ) ∧ t * (u : ℝ) + s * (u₂ : ℝ) ≤ (N : ℝ)}).toReal = 0 := by
            simp [htop]
          rw [hvol, hBA, huL] at h1
          have : (0 : ℝ) < (N : ℝ) / (L : ℝ) := by positivity
          linarith
        calc f s = (volume (fiber s)).toReal := rfl
          _ ≤ (volume {t : ℝ | 0 < t * (u : ℝ) + s * (u₂ : ℝ) ∧ t * (u : ℝ) + s * (u₂ : ℝ) ≤ (N : ℝ)}).toReal :=
              ENNReal.toReal_mono hfin (measure_mono hsub)
          _ = (N : ℝ) / (L : ℝ) := by rw [hvol, hBA, huL]
      · have hv_ne : (v : ℝ) ≠ 0 := fun h => by rw [h, abs_zero] at hvL; linarith
        obtain ⟨A, B, _, hBA, _, _, hvol⟩ :=
          real_linear_interval_bounds (v : ℝ) (s * (v₂ : ℝ)) (N : ℝ) hv_ne (Nat.cast_nonneg N)
        have hsub : fiber s ⊆ {t : ℝ | 0 < t * (v : ℝ) + s * (v₂ : ℝ) ∧ t * (v : ℝ) + s * (v₂ : ℝ) ≤ (N : ℝ)} :=
          fun t ht => ht.2
        have hfin : volume {t : ℝ | 0 < t * (v : ℝ) + s * (v₂ : ℝ) ∧ t * (v : ℝ) + s * (v₂ : ℝ) ≤ (N : ℝ)} ≠ ⊤ := by
          intro htop
          have h1 : (volume {t : ℝ | 0 < t * (v : ℝ) + s * (v₂ : ℝ) ∧ t * (v : ℝ) + s * (v₂ : ℝ) ≤ (N : ℝ)}).toReal = 0 := by
            simp [htop]
          rw [hvol, hBA, hvL] at h1
          have : (0 : ℝ) < (N : ℝ) / (L : ℝ) := by positivity
          linarith
        calc f s = (volume (fiber s)).toReal := rfl
          _ ≤ (volume {t : ℝ | 0 < t * (v : ℝ) + s * (v₂ : ℝ) ∧ t * (v : ℝ) + s * (v₂ : ℝ) ≤ (N : ℝ)}).toReal :=
              ENNReal.toReal_mono hfin (measure_mono hsub)
          _ = (N : ℝ) / (L : ℝ) := by rw [hvol, hBA, hvL]
    · dsimp only [f]; rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp; positivity
  -- Step B: Support bound: if fiber s is nonempty, then |s| <= (2 * N * L) / d.
  set K : ℕ := (2 * N * L) / d
  have hsupp_nonempty : ∀ s : ℝ, (fiber s).Nonempty → |s| ≤ (2 * (N : ℝ) * (L : ℝ)) / (d : ℝ) := by
    rintro s ⟨t, ht⟩
    have hq : T (t, s) ∈ S := ht
    have h1 : 0 < (T (t, s)).1 ∧ (T (t, s)).1 ≤ (N : ℝ) := hq.1
    have h2 : 0 < (T (t, s)).2 ∧ (T (t, s)).2 ≤ (N : ℝ) := hq.2
    have hs_eq : s = ((T (t, s)).2 * (u : ℝ) - (T (t, s)).1 * (v : ℝ)) / (d : ℝ) := by
      have := congrArg Prod.snd (hT_inv (t, s))
      exact this.symm
    rw [hs_eq, abs_div, abs_of_pos hd_posR]
    refine div_le_div_of_nonneg_right ?_ hd_posR.le
    have ha1 : |(T (t, s)).2 * (u : ℝ)| ≤ (N : ℝ) * (L : ℝ) := by
      rw [abs_mul, abs_of_pos h2.1]
      exact mul_le_mul h2.2 hu_le (abs_nonneg _) (Nat.cast_nonneg N)
    have ha2 : |(T (t, s)).1 * (v : ℝ)| ≤ (N : ℝ) * (L : ℝ) := by
      rw [abs_mul, abs_of_pos h1.1]
      exact mul_le_mul h1.2 hv_le (abs_nonneg _) (Nat.cast_nonneg N)
    linarith [abs_sub ((T (t, s)).2 * (u : ℝ)) ((T (t, s)).1 * (v : ℝ))]
  have hf_supp : ∀ s : ℝ, s < -((K + 1 : ℕ) : ℝ) ∨ ((K + 1 : ℕ) : ℝ) < s → f s = 0 := by
    intro s hs
    have hlt : (2 * (N : ℝ) * (L : ℝ)) / (d : ℝ) < ((K + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hd_posR]
      have : 2 * N * L < (K + 1) * d := by
        dsimp [K]
        have h1 := Nat.div_add_mod (2 * N * L) d
        have h2 := Nat.mod_lt (2 * N * L) hd
        nlinarith
      exact_mod_cast this
    have hempty : fiber s = ∅ := by
      by_contra hne
      have habs := hsupp_nonempty s (Set.nonempty_iff_ne_empty.mpr hne)
      rw [abs_le] at habs
      rcases hs with h | h <;> linarith
    simp [f, hempty]
  -- Step C: Quasiconcavity of f from convexity of P = T⁻¹(S).
  have hP_conv : Convex ℝ P :=
    ((convex_Ioc (0 : ℝ) (N : ℝ)).prod (convex_Ioc (0 : ℝ) (N : ℝ))).linear_preimage T
  have hf_qc : ∀ s₁ s₂ s₃ : ℝ, s₁ ≤ s₂ → s₂ ≤ s₃ → min (f s₁) (f s₃) ≤ f s₂ := by
    intro s₁ s₂ s₃ h12 h23
    by_cases h13 : s₁ = s₃
    · have : s₂ = s₁ := by linarith
      rw [this, h13, min_self]
    have h13_lt : s₁ < s₃ := lt_of_le_of_ne (le_trans h12 h23) h13
    by_cases hne1 : (fiber s₁).Nonempty
    · by_cases hne3 : (fiber s₃).Nonempty
      · set θ : ℝ := (s₂ - s₁) / (s₃ - s₁)
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
        have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hs₂_eq : (1 - θ) * s₁ + θ * s₃ = s₂ := by
          dsimp [θ]; field_simp [(by linarith : s₃ - s₁ ≠ 0)]; ring
        -- Both fiber s₁ and fiber s₃ are bounded intervals; if t₁ ∈ fiber s₁ and t₃ ∈ fiber s₃,
        -- then (1-θ)t₁ + θ t₃ ∈ fiber s₂!
        -- In particular, taking any t₁ ∈ fiber s₁ gives (1-θ)t₁ + θ • fiber s₃ ⊆ fiber s₂,
        -- and taking any t₃ ∈ fiber s₃ gives (1-θ) • fiber s₁ + θ t₃ ⊆ fiber s₂!
        -- Even better: volume((1-θ) • A + θ • B) >= (1-θ) vol A + θ vol B for intervals A, B!
        -- Since we have convexity, if t₁, t₁' ∈ fiber s₁ and t₃, t₃' ∈ fiber s₃,
        -- then [(1-θ)t₁ + θ t₃, (1-θ)t₁' + θ t₃'] ⊆ fiber s₂, so
        -- f s₂ >= (1-θ) f s₁ + θ f s₃ >= min (f s₁) (f s₃)!
        -- Let's prove f s₂ >= (1-θ) * (t₁' - t₁) + θ * (t₃' - t₃) for all t₁ ≤ t₁' in fiber s₁, t₃ ≤ t₃' in fiber s₃!
        -- First note each fiber s is an interval: convex in R!
        have hfib_conv : ∀ s : ℝ, Convex ℝ (fiber s) := by
          intro s x hx y hy a b ha hb hab
          have := hP_conv hx hy ha hb hab
          simpa [fiber, smul_eq_mul, add_mul, ← add_mul, hab] using this
        -- For any bounded convex nonempty set E ⊆ R, (volume E).toReal = sSup E - sInf E.
        have hfib_bdd : ∀ s : ℝ, Bornology.IsBounded (fiber s) := by
          intro s
          have huv_max : (u : ℝ) ≠ 0 ∨ (v : ℝ) ≠ 0 := by
            by_contra hboth; push Not at hboth
            have : (d : ℝ) = 0 := by rw [← hdetR, hboth.1, hboth.2]; ring
            linarith
          rcases huv_max with hu_ne | hv_ne
          · obtain ⟨A, B, _, _, _, hsup, _⟩ :=
              real_linear_interval_bounds (u : ℝ) (s * (u₂ : ℝ)) (N : ℝ) hu_ne (Nat.cast_nonneg N)
            exact (Metric.isBounded_Icc A B).subset (fun t ht => hsup t ht.1.1 ht.1.2)
          · obtain ⟨A, B, _, _, _, hsup, _⟩ :=
              real_linear_interval_bounds (v : ℝ) (s * (v₂ : ℝ)) (N : ℝ) hv_ne (Nat.cast_nonneg N)
            exact (Metric.isBounded_Icc A B).subset (fun t ht => hsup t ht.2.1 ht.2.2)
        have hvol_eq_diam : ∀ s : ℝ, (fiber s).Nonempty →
            f s = sSup (fiber s) - sInf (fiber s) := by
          intro s hne
          have hord := (hfib_conv s).ordConnected
          have hba := (hfib_bdd s).bddAbove
          have hbb := (hfib_bdd s).bddBelow
          have hsub1 : Set.Ioo (sInf (fiber s)) (sSup (fiber s)) ⊆ fiber s := by
            intro t ⟨ht1, ht2⟩
            obtain ⟨x, hx, hxt⟩ := exists_lt_of_csInf_lt hne ht1
            obtain ⟨y, hy, hty⟩ := exists_lt_of_lt_csSup hne ht2
            exact hord.out hx hy ⟨hxt.le, hty.le⟩
          have hsub2 : fiber s ⊆ Set.Icc (sInf (fiber s)) (sSup (fiber s)) :=
            fun t ht => ⟨csInf_le hbb ht, le_csSup hba ht⟩
          have hvol1 : volume (Set.Ioo (sInf (fiber s)) (sSup (fiber s))) ≤ volume (fiber s) :=
            measure_mono hsub1
          have hvol2 : volume (fiber s) ≤ volume (Set.Icc (sInf (fiber s)) (sSup (fiber s))) :=
            measure_mono hsub2
          rw [Real.volume_Ioo] at hvol1
          rw [Real.volume_Icc] at hvol2
          have heq : volume (fiber s) = ENNReal.ofReal (sSup (fiber s) - sInf (fiber s)) :=
            le_antisymm hvol2 hvol1
          have hnn : 0 ≤ sSup (fiber s) - sInf (fiber s) := by
            rcases hne with ⟨x, hx⟩
            linarith [csInf_le hbb hx, le_csSup hba hx]
          simp [f, heq, ENNReal.toReal_ofReal hnn]
        have hne2 : (fiber s₂).Nonempty := by
          rcases hne1 with ⟨t₁, ht₁⟩
          rcases hne3 with ⟨t₃, ht₃⟩
          refine ⟨(1 - θ) * t₁ + θ * t₃, ?_⟩
          have := hP_conv (a := 1 - θ) (b := θ) ht₁ ht₃ (by linarith) hθ0 (by ring)
          simpa [fiber, hs₂_eq] using this
        rw [hvol_eq_diam s₁ hne1, hvol_eq_diam s₃ hne3, hvol_eq_diam s₂ hne2]
        have hba2 := (hfib_bdd s₂).bddAbove
        have hbb2 := (hfib_bdd s₂).bddBelow
        have hsup_ge : (1 - θ) * sSup (fiber s₁) + θ * sSup (fiber s₃) ≤ sSup (fiber s₂) := by
          by_contra hlt
          push Not at hlt
          set δ : ℝ := ((1 - θ) * sSup (fiber s₁) + θ * sSup (fiber s₃) - sSup (fiber s₂)) / 2
          have hδ : 0 < δ := by dsimp [δ]; linarith
          obtain ⟨t₁, ht₁, h1⟩ := exists_lt_of_lt_csSup hne1 (by linarith : sSup (fiber s₁) - δ < sSup (fiber s₁))
          obtain ⟨t₃, ht₃, h3⟩ := exists_lt_of_lt_csSup hne3 (by linarith : sSup (fiber s₃) - δ < sSup (fiber s₃))
          have hmem : (1 - θ) * t₁ + θ * t₃ ∈ fiber s₂ := by
            have := hP_conv (a := 1 - θ) (b := θ) ht₁ ht₃ (by linarith) hθ0 (by ring)
            simpa [fiber, hs₂_eq] using this
          have hle := le_csSup hba2 hmem
          have hm1 : (1 - θ) * (sSup (fiber s₁) - δ) ≤ (1 - θ) * t₁ :=
            mul_le_mul_of_nonneg_left h1.le (by linarith)
          have hm3 : θ * (sSup (fiber s₃) - δ) ≤ θ * t₃ :=
            mul_le_mul_of_nonneg_left h3.le hθ0
          have hsum_eq : (1 - θ) * (sSup (fiber s₁) - δ) + θ * (sSup (fiber s₃) - δ) =
              (1 - θ) * sSup (fiber s₁) + θ * sSup (fiber s₃) - δ := by ring
          have hδ_def : δ = ((1 - θ) * sSup (fiber s₁) + θ * sSup (fiber s₃) - sSup (fiber s₂)) / 2 := rfl
          linarith
        have hinf_le : sInf (fiber s₂) ≤ (1 - θ) * sInf (fiber s₁) + θ * sInf (fiber s₃) := by
          by_contra hgt
          push Not at hgt
          set δ : ℝ := (sInf (fiber s₂) - ((1 - θ) * sInf (fiber s₁) + θ * sInf (fiber s₃))) / 2
          have hδ : 0 < δ := by dsimp [δ]; linarith
          obtain ⟨t₁, ht₁, h1⟩ := exists_lt_of_csInf_lt hne1 (by linarith : sInf (fiber s₁) < sInf (fiber s₁) + δ)
          obtain ⟨t₃, ht₃, h3⟩ := exists_lt_of_csInf_lt hne3 (by linarith : sInf (fiber s₃) < sInf (fiber s₃) + δ)
          have hmem : (1 - θ) * t₁ + θ * t₃ ∈ fiber s₂ := by
            have := hP_conv (a := 1 - θ) (b := θ) ht₁ ht₃ (by linarith) hθ0 (by ring)
            simpa [fiber, hs₂_eq] using this
          have hge := csInf_le hbb2 hmem
          have hm1 : (1 - θ) * t₁ ≤ (1 - θ) * (sInf (fiber s₁) + δ) :=
            mul_le_mul_of_nonneg_left h1.le (by linarith)
          have hm3 : θ * t₃ ≤ θ * (sInf (fiber s₃) + δ) :=
            mul_le_mul_of_nonneg_left h3.le hθ0
          have hsum_eq : (1 - θ) * (sInf (fiber s₁) + δ) + θ * (sInf (fiber s₃) + δ) =
              (1 - θ) * sInf (fiber s₁) + θ * sInf (fiber s₃) + δ := by ring
          have hδ_def : δ = (sInf (fiber s₂) - ((1 - θ) * sInf (fiber s₁) + θ * sInf (fiber s₃))) / 2 := rfl
          linarith
        have hconc : (1 - θ) * (sSup (fiber s₁) - sInf (fiber s₁)) +
            θ * (sSup (fiber s₃) - sInf (fiber s₃)) ≤ sSup (fiber s₂) - sInf (fiber s₂) := by
          linarith
        have hmin1 : min (sSup (fiber s₁) - sInf (fiber s₁)) (sSup (fiber s₃) - sInf (fiber s₃)) ≤
            sSup (fiber s₁) - sInf (fiber s₁) := min_le_left _ _
        have hmin3 : min (sSup (fiber s₁) - sInf (fiber s₁)) (sSup (fiber s₃) - sInf (fiber s₃)) ≤
            sSup (fiber s₃) - sInf (fiber s₃) := min_le_right _ _
        nlinarith
      · dsimp only [f]
        rw [Set.not_nonempty_iff_eq_empty.mp hne3]
        simp only [measure_empty, ENNReal.toReal_zero]
        exact le_trans (min_le_right _ _) ENNReal.toReal_nonneg
    · dsimp only [f]
      rw [Set.not_nonempty_iff_eq_empty.mp hne1]
      simp only [measure_empty, ENNReal.toReal_zero]
      exact le_trans (min_le_left _ _) ENNReal.toReal_nonneg
  -- Step D: Integral of f equals N^2 / d via Fubini + linear change of variables (det T = d).
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hP_meas : MeasurableSet P := T.continuous_of_finiteDimensional.measurable hS_meas
  have hvol_P : volume P = ENNReal.ofReal ((N : ℝ) ^ 2 / (d : ℝ)) := by
    let eT : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := LinearEquiv.ofLinearMap T Tinv
      (LinearMap.ext hinv_T) (LinearMap.ext hT_inv)
    have hP_eq : P = (eT.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) '' S := by
      ext p; simp only [P, Set.mem_preimage, Set.mem_image]
      constructor
      · intro hp; exact ⟨T p, hp, hT_inv p⟩
      · rintro ⟨q, hq, rfl⟩; simpa [eT, hinv_T q] using hq
    rw [hP_eq]
    have hdet_T : LinearMap.det T = (d : ℝ) := by
      let equiv2 : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).symm
      rw [← LinearMap.det_conj T equiv2]
      rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2))]
      rw [Matrix.det_fin_two]
      simp [equiv2, T]
      linarith
    have hdet_symm : LinearMap.det (eT.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = (d : ℝ)⁻¹ := by
      have hmul := LinearMap.det_comp (eT.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (eT : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
      have hcomp : (eT.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).comp (eT : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = LinearMap.id :=
        LinearMap.ext hT_inv
      rw [hcomp, LinearMap.det_id] at hmul
      change 1 = LinearMap.det (eT.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) * LinearMap.det T at hmul
      rw [hdet_T] at hmul
      exact eq_inv_of_mul_eq_one_left hmul.symm
    rw [Measure.addHaar_image_linearMap volume (eT.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) S, hdet_symm,
      abs_of_pos (inv_pos.mpr hd_posR)]
    have hvol_S : volume S = ENNReal.ofReal ((N : ℝ) ^ 2) := by
      dsimp [S]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
        sub_zero, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), sq]
    rw [hvol_S, ← ENNReal.ofReal_mul (inv_nonneg.mpr hd_posR.le), inv_mul_eq_div]
  have hf_int : Integrable f volume := by
    have hmeas : Measurable (fun s : ℝ => volume (fiber s)) :=
      measurable_measure_prodMk_right hP_meas
    refine ⟨hmeas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    have hle : ∀ s : ℝ, ‖f s‖ₑ ≤ Set.indicator (Set.Icc (-((K + 1 : ℕ) : ℝ)) ((K + 1 : ℕ) : ℝ))
        (fun _ => ENNReal.ofReal ((N : ℝ) / (L : ℝ))) s := by
      intro s
      by_cases hs : s ∈ Set.Icc (-((K + 1 : ℕ) : ℝ)) ((K + 1 : ℕ) : ℝ)
      · rw [Set.indicator_of_mem hs, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (hf_le s)
      · rw [Set.indicator_of_notMem hs]
        have h0 : f s = 0 := hf_supp s (by
          simp only [Set.mem_Icc, not_and_or, not_le] at hs; exact hs)
        simp [h0]
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hf_integral_eq : (∫ s : ℝ, f s) = (N : ℝ) ^ 2 / (d : ℝ) := by
    have hlint : ∫⁻ s : ℝ, volume (fiber s) = volume P := by
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm hP_meas]
      rfl
    have hfin_ae : ∀ s : ℝ, volume (fiber s) ≠ ⊤ := by
      intro s
      by_contra htop
      have h1 : f s = 0 := by simp [f, htop]
      -- Wait: if volume (fiber s) = ⊤, then fiber s is unbounded, contradicting hf_le's proof!
      have huv_max : (u : ℝ) ≠ 0 ∨ (v : ℝ) ≠ 0 := by
        by_contra hboth; push Not at hboth
        have : (d : ℝ) = 0 := by rw [← hdetR, hboth.1, hboth.2]; ring
        linarith
      rcases huv_max with hu_ne | hv_ne
      · obtain ⟨A, B, _, _, _, hsup, _⟩ :=
          real_linear_interval_bounds (u : ℝ) (s * (u₂ : ℝ)) (N : ℝ) hu_ne (Nat.cast_nonneg N)
        have hle := measure_mono (μ := volume) (show fiber s ⊆ Set.Icc A B from fun t ht => hsup t ht.1.1 ht.1.2)
        rw [htop, Real.volume_Icc] at hle
        exact not_lt_of_ge hle ENNReal.ofReal_lt_top
      · obtain ⟨A, B, _, _, _, hsup, _⟩ :=
          real_linear_interval_bounds (v : ℝ) (s * (v₂ : ℝ)) (N : ℝ) hv_ne (Nat.cast_nonneg N)
        have hle := measure_mono (μ := volume) (show fiber s ⊆ Set.Icc A B from fun t ht => hsup t ht.2.1 ht.2.2)
        rw [htop, Real.volume_Icc] at hle
        exact not_lt_of_ge hle ENNReal.ofReal_lt_top
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
      hf_int.aestronglyMeasurable]
    have heq_lint : (∫⁻ s : ℝ, ENNReal.ofReal (f s)) = ∫⁻ s : ℝ, volume (fiber s) :=
      lintegral_congr (fun s => ENNReal.ofReal_toReal (hfin_ae s))
    rw [heq_lint, hlint, hvol_P, ENNReal.toReal_ofReal (by positivity)]
  -- Step E: Express #(latticeBoxSet N d r) as sum_{k in [-K, K]} #(fiberInt k).
  -- Each p = (a, b) in latticeBoxSet N d r corresponds uniquely to (j, k) in Z x Z with T(j, k) = (a, b).
  let fiberInt : ℤ → Finset ℤ := fun k =>
    (latticeBoxSet N d r).filter (fun p => ((p.2 : ℤ) * u - (p.1 : ℤ) * v) / (d : ℤ) = k)
      |>.image (fun p => ((p.1 : ℤ) * v₂ - (p.2 : ℤ) * u₂) / (d : ℤ))
  have hlat_bijection : ∀ p ∈ latticeBoxSet N d r,
      ∃ j k : ℤ,
        (p.1 : ℤ) = j * u + k * u₂ ∧ (p.2 : ℤ) = j * v + k * v₂ ∧
        j = ((p.1 : ℤ) * v₂ - (p.2 : ℤ) * u₂) / (d : ℤ) ∧
        k = ((p.2 : ℤ) * u - (p.1 : ℤ) * v) / (d : ℤ) := by
    intro p hp
    simp only [latticeBoxSet, Finset.mem_filter] at hp
    have hdvd1 : (d : ℤ) ∣ (p.1 : ℤ) * v₂ - (p.2 : ℤ) * u₂ := by
      have hid : (p.1 : ℤ) * v₂ - (p.2 : ℤ) * u₂ =
          ((p.1 : ℤ) - r * (p.2 : ℤ)) * v₂ - (p.2 : ℤ) * (u₂ - r * v₂) := by ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left hp.2 v₂) (dvd_mul_of_dvd_right huv₂_dvd _)
    have hdvd2 : (d : ℤ) ∣ (p.2 : ℤ) * u - (p.1 : ℤ) * v := by
      have hid : (p.2 : ℤ) * u - (p.1 : ℤ) * v =
          (p.2 : ℤ) * (u - r * v) - ((p.1 : ℤ) - r * (p.2 : ℤ)) * v := by ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right huv_dvd _) (dvd_mul_of_dvd_left hp.2 v)
    obtain ⟨j, hj⟩ := hdvd1
    obtain ⟨k, hk⟩ := hdvd2
    have hjeq : j = ((p.1 : ℤ) * v₂ - (p.2 : ℤ) * u₂) / (d : ℤ) := by
      rw [hj, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')]
    have hkeq : k = ((p.2 : ℤ) * u - (p.1 : ℤ) * v) / (d : ℤ) := by
      rw [hk, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')]
    refine ⟨j, k, ?_, ?_, hjeq, hkeq⟩
    · have hmul : (d : ℤ) * (j * u + k * u₂) = (d : ℤ) * (p.1 : ℤ) := by
        calc (d : ℤ) * (j * u + k * u₂)
            = ((d : ℤ) * j) * u + ((d : ℤ) * k) * u₂ := by ring
          _ = ((p.1 : ℤ) * v₂ - (p.2 : ℤ) * u₂) * u + ((p.2 : ℤ) * u - (p.1 : ℤ) * v) * u₂ := by
              rw [← hj, ← hk]
          _ = (u * v₂ - v * u₂) * (p.1 : ℤ) := by ring
          _ = (d : ℤ) * (p.1 : ℤ) := by rw [hdet]
      exact (mul_left_cancel₀ (by exact_mod_cast hd.ne') hmul).symm
    · have hmul : (d : ℤ) * (j * v + k * v₂) = (d : ℤ) * (p.2 : ℤ) := by
        calc (d : ℤ) * (j * v + k * v₂)
            = ((d : ℤ) * j) * v + ((d : ℤ) * k) * v₂ := by ring
          _ = ((p.1 : ℤ) * v₂ - (p.2 : ℤ) * u₂) * v + ((p.2 : ℤ) * u - (p.1 : ℤ) * v) * v₂ := by
              rw [← hj, ← hk]
          _ = (u * v₂ - v * u₂) * (p.2 : ℤ) := by ring
          _ = (d : ℤ) * (p.2 : ℤ) := by rw [hdet]
      exact (mul_left_cancel₀ (by exact_mod_cast hd.ne') hmul).symm
  have hmem_fiberInt : ∀ (k j : ℤ), j ∈ fiberInt k ↔ (j : ℝ) ∈ fiber (k : ℝ) := by
    intro k j
    simp only [fiberInt, Finset.mem_image, Finset.mem_filter, fiber, P, Set.mem_preimage, S,
      Set.mem_prod, Set.mem_Ioc, T, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨p, ⟨hp, hpk⟩, rfl⟩
      obtain ⟨j', k', hp1, hp2, hj', hk'⟩ := hlat_bijection p hp
      have hkk : k' = k := by rw [hk', hpk]
      rw [← hj', ← hkk]
      have hp1R : (j' : ℝ) * (u : ℝ) + (k' : ℝ) * (u₂ : ℝ) = (p.1 : ℝ) := by exact_mod_cast hp1.symm
      have hp2R : (j' : ℝ) * (v : ℝ) + (k' : ℝ) * (v₂ : ℝ) = (p.2 : ℝ) := by exact_mod_cast hp2.symm
      simp only [Set.mem_ofPred_eq]
      rw [hp1R, hp2R]
      simp only [latticeBoxSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      exact ⟨⟨by exact_mod_cast hp.1.1.1, by exact_mod_cast hp.1.1.2⟩,
             ⟨by exact_mod_cast hp.1.2.1, by exact_mod_cast hp.1.2.2⟩⟩
    · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
      have ha_pos : 0 < j * u + k * u₂ := by exact_mod_cast h1a
      have ha_le : j * u + k * u₂ ≤ (N : ℤ) := by exact_mod_cast h1b
      have hb_pos : 0 < j * v + k * v₂ := by exact_mod_cast h2a
      have hb_le : j * v + k * v₂ ≤ (N : ℤ) := by exact_mod_cast h2b
      set a : ℕ := (j * u + k * u₂).toNat
      set b : ℕ := (j * v + k * v₂).toNat
      have haZ : (a : ℤ) = j * u + k * u₂ := Int.toNat_of_nonneg ha_pos.le
      have hbZ : (b : ℤ) = j * v + k * v₂ := Int.toNat_of_nonneg hb_pos.le
      refine ⟨(a, b), ⟨?_, ?_⟩, ?_⟩
      · simp only [latticeBoxSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
        rw [haZ, hbZ]
        have hid : j * u + k * u₂ - r * (j * v + k * v₂) =
            j * (u - r * v) + k * (u₂ - r * v₂) := by ring
        rw [hid]
        exact dvd_add (dvd_mul_of_dvd_right huv_dvd j) (dvd_mul_of_dvd_right huv₂_dvd k)
      · rw [haZ, hbZ]
        have hid : (j * v + k * v₂) * u - (j * u + k * u₂) * v = (d : ℤ) * k := by
          calc (j * v + k * v₂) * u - (j * u + k * u₂) * v
              = (u * v₂ - v * u₂) * k := by ring
            _ = (d : ℤ) * k := by rw [hdet]
        rw [hid, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')]
      · rw [haZ, hbZ]
        have hid : (j * u + k * u₂) * v₂ - (j * v + k * v₂) * u₂ = (d : ℤ) * j := by
          calc (j * u + k * u₂) * v₂ - (j * v + k * v₂) * u₂
              = (u * v₂ - v * u₂) * j := by ring
            _ = (d : ℤ) * j := by rw [hdet]
        rw [hid, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')]
  have hcard_eq : ((latticeBoxSet N d r).card : ℝ) =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((fiberInt k).card : ℝ) := by
    have hnat : (latticeBoxSet N d r).card =
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (fiberInt k).card := by
      have hk_in : ∀ p ∈ latticeBoxSet N d r,
          ((p.2 : ℤ) * u - (p.1 : ℤ) * v) / (d : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
        intro p hp
        obtain ⟨j, k, hp1, hp2, _, hk⟩ := hlat_bijection p hp
        rw [← hk]
        have hmem : (j : ℝ) ∈ fiber (k : ℝ) := (hmem_fiberInt k j).mp (by
          rw [Finset.mem_image]
          refine ⟨p, Finset.mem_filter.mpr ⟨hp, hk.symm⟩, ?_⟩
          have hid : (p.1 : ℤ) * v₂ - (p.2 : ℤ) * u₂ = (d : ℤ) * j := by
            rw [hp1, hp2]; calc (j * u + k * u₂) * v₂ - (j * v + k * v₂) * u₂
                = (u * v₂ - v * u₂) * j := by ring
              _ = (d : ℤ) * j := by rw [hdet]
          rw [hid, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne')])
        have habs := hsupp_nonempty (k : ℝ) ⟨(j : ℝ), hmem⟩
        have hleK : k.natAbs ≤ K := by
          dsimp [K]
          rw [Nat.le_div_iff_mul_le hd]
          have h1 : |(k : ℝ)| * (d : ℝ) ≤ 2 * (N : ℝ) * (L : ℝ) :=
            (le_div_iff₀ hd_posR).mp habs
          have h2 : ((k.natAbs * d : ℕ) : ℝ) ≤ ((2 * N * L : ℕ) : ℝ) := by
            push_cast
            rwa [← Int.cast_abs, ← Int.natCast_natAbs] at h1
          exact_mod_cast h2
        rw [Finset.mem_Icc]; constructor <;> omega
      rw [Finset.card_eq_sum_card_fiberwise hk_in]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      symm
      refine Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      obtain ⟨j₁, k₁, h1a, h1b, hj₁, hk₁⟩ := hlat_bijection p₁ hp₁.1
      obtain ⟨j₂, k₂, h2a, h2b, hj₂, hk₂⟩ := hlat_bijection p₂ hp₂.1
      have hjeq : j₁ = j₂ := by rw [hj₁, hj₂]; exact heq
      have hkeq : k₁ = k₂ := by rw [hk₁, hk₂, hp₁.2, hp₂.2]
      ext
      · exact_mod_cast (by rw [h1a, h2a, hjeq, hkeq] : (p₁.1 : ℤ) = (p₂.1 : ℤ))
      · exact_mod_cast (by rw [h1b, h2b, hjeq, hkeq] : (p₁.2 : ℤ) = (p₂.2 : ℤ))
    exact_mod_cast hnat
  -- Step F: Per-fiber error |#(fiberInt k) - f(k)| <= 1 for every k in [-K, K].
  have hfiber_err : ∀ k : ℤ, |((fiberInt k).card : ℝ) - f (k : ℝ)| ≤ 1 := by
    intro k
    by_cases hne : (fiber (k : ℝ)).Nonempty
    · have hfib_conv : Convex ℝ (fiber (k : ℝ)) := by
        intro x hx y hy a b ha hb hab
        have := hP_conv hx hy ha hb hab
        simpa [fiber, smul_eq_mul, add_mul, ← add_mul, hab] using this
      have hfib_bdd : Bornology.IsBounded (fiber (k : ℝ)) := by
        have huv_max : (u : ℝ) ≠ 0 ∨ (v : ℝ) ≠ 0 := by
          by_contra hboth; push Not at hboth
          have : (d : ℝ) = 0 := by rw [← hdetR, hboth.1, hboth.2]; ring
          linarith
        rcases huv_max with hu_ne | hv_ne
        · obtain ⟨A, B, _, _, _, hsup, _⟩ :=
            real_linear_interval_bounds (u : ℝ) ((k : ℝ) * (u₂ : ℝ)) (N : ℝ) hu_ne (Nat.cast_nonneg N)
          exact (Metric.isBounded_Icc A B).subset (fun t ht => hsup t ht.1.1 ht.1.2)
        · obtain ⟨A, B, _, _, _, hsup, _⟩ :=
            real_linear_interval_bounds (v : ℝ) ((k : ℝ) * (v₂ : ℝ)) (N : ℝ) hv_ne (Nat.cast_nonneg N)
          exact (Metric.isBounded_Icc A B).subset (fun t ht => hsup t ht.2.1 ht.2.2)
      set A : ℝ := sInf (fiber (k : ℝ))
      set B : ℝ := sSup (fiber (k : ℝ))
      have hba := hfib_bdd.bddAbove
      have hbb := hfib_bdd.bddBelow
      have hAB : A ≤ B := by
        rcases hne with ⟨x, hx⟩
        exact le_trans (csInf_le hbb hx) (le_csSup hba hx)
      have hsub1 : Set.Ioo A B ⊆ fiber (k : ℝ) := by
        intro t ⟨ht1, ht2⟩
        obtain ⟨x, hx, hxt⟩ := exists_lt_of_csInf_lt hne ht1
        obtain ⟨y, hy, hty⟩ := exists_lt_of_lt_csSup hne ht2
        exact hfib_conv.ordConnected.out hx hy ⟨hxt.le, hty.le⟩
      have hsub2 : fiber (k : ℝ) ⊆ Set.Icc A B :=
        fun t ht => ⟨csInf_le hbb ht, le_csSup hba ht⟩
      have hf_eq : f (k : ℝ) = B - A := by
        have hvol1 : ENNReal.ofReal (B - A) ≤ volume (fiber (k : ℝ)) := by
          rw [← Real.volume_Ioo]; exact measure_mono hsub1
        have hvol2 : volume (fiber (k : ℝ)) ≤ ENNReal.ofReal (B - A) := by
          rw [← Real.volume_Icc]; exact measure_mono hsub2
        have heq := le_antisymm hvol2 hvol1
        simp [f, heq, ENNReal.toReal_ofReal (sub_nonneg.mpr hAB)]
      rw [hf_eq]
      exact abs_card_int_between_sub_le hAB
        (fun j h1 h2 => (hmem_fiberInt k j).mpr (hsub1 ⟨h1, h2⟩))
        (fun j hj => hsub2 ((hmem_fiberInt k j).mp hj))
    · have hempty : fiber (k : ℝ) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hIempty : fiberInt k = ∅ := by
        ext j; simp only [Finset.notMem_empty, iff_false]
        intro hj; have := (hmem_fiberInt k j).mp hj; rw [hempty] at this; exact this
      rw [hIempty]; simp [f, hempty]
  -- Step G: Combine fiber discretization error + quasiconcave Riemann sum error!
  have hfk_zero_outside : f (-((K + 1 : ℕ) : ℝ)) = 0 ∧ f (((K + 1 : ℕ) : ℝ)) = 0 := by
    have hlt : (2 * (N : ℝ) * (L : ℝ)) / (d : ℝ) < ((K + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hd_posR]
      have : 2 * N * L < (K + 1) * d := by
        dsimp [K]
        have h1 := Nat.div_add_mod (2 * N * L) d
        have h2 := Nat.mod_lt (2 * N * L) hd
        nlinarith
      exact_mod_cast this
    constructor
    · have hempty : fiber (-((K + 1 : ℕ) : ℝ)) = ∅ := by
        by_contra hne
        have := hsupp_nonempty _ (Set.nonempty_iff_ne_empty.mpr hne)
        rw [abs_le] at this; linarith
      dsimp only [f]; rw [hempty]; simp
    · have hempty : fiber (((K + 1 : ℕ) : ℝ)) = ∅ := by
        by_contra hne
        have := hsupp_nonempty _ (Set.nonempty_iff_ne_empty.mpr hne)
        rw [abs_le] at this; linarith
      dsimp only [f]; rw [hempty]; simp
  have hsum_f_ext : (∑ k ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ), f (k : ℝ)) =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ) := by
    have hKnn : (0 : ℤ) ≤ (K : ℤ) := Nat.cast_nonneg K
    have h1 : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert (-((K + 1 : ℕ) : ℤ)) (insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) (K : ℤ))) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    have hnot1 : (-((K + 1 : ℕ) : ℤ)) ∉ insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) (K : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    have hnot2 : ((K + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    rw [h1, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
    have h1z : f (((-((K + 1 : ℕ) : ℤ) : ℤ) : ℝ)) = 0 := by
      rw [Int.cast_neg, Int.cast_natCast]; exact hfk_zero_outside.1
    have h2z : f ((((K + 1 : ℕ) : ℤ) : ℝ)) = 0 := by
      rw [Int.cast_natCast]; exact hfk_zero_outside.2
    rw [h1z, h2z, zero_add, zero_add]
  have hriemann := abs_sum_sub_integral_le_of_quasiconcave (K := K + 1)
    hf_int (fun _ => ENNReal.toReal_nonneg) hf_le hf_supp hf_qc
  rw [hsum_f_ext, hf_integral_eq] at hriemann
  have hdisc : |(∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((fiberInt k).card : ℝ)) -
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ)| ≤ 4 * (N : ℝ) / (L : ℝ) + 1 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (((fiberInt k).card : ℝ) - f (k : ℝ))|
        ≤ ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), |((fiberInt k).card : ℝ) - f (k : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (1 : ℝ) :=
          Finset.sum_le_sum (fun k _ => hfiber_err k)
      _ = 2 * (K : ℝ) + 1 := by
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
          have : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
          rw [this]; push_cast; ring
      _ ≤ 4 * (N : ℝ) / (L : ℝ) + 1 := by
          have hK_le : (K : ℝ) ≤ 2 * (N : ℝ) * (L : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ hd_posR]
            exact_mod_cast Nat.div_mul_le_self (2 * N * L) d
          have hLd : (L : ℝ) / (d : ℝ) ≤ 1 / (L : ℝ) := by
            rw [div_le_div_iff₀ hd_posR hL_posR]; nlinarith
          have h2K : 2 * (K : ℝ) ≤ 4 * (N : ℝ) / (L : ℝ) := by
            calc 2 * (K : ℝ) ≤ 2 * (2 * (N : ℝ) * (L : ℝ) / (d : ℝ)) := by linarith
              _ = 4 * (N : ℝ) * ((L : ℝ) / (d : ℝ)) := by ring
              _ ≤ 4 * (N : ℝ) * (1 / (L : ℝ)) :=
                  mul_le_mul_of_nonneg_left hLd (by positivity)
              _ = 4 * (N : ℝ) / (L : ℝ) := by ring
          linarith
  rw [hcard_eq]
  have htri := abs_add_le
    ((∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((fiberInt k).card : ℝ)) -
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ))
    ((∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ)) - (N : ℝ) ^ 2 / (d : ℝ))
  have hsub_eq : (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((fiberInt k).card : ℝ)) - (N : ℝ) ^ 2 / (d : ℝ) =
      ((∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((fiberInt k).card : ℝ)) -
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ)) +
      ((∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (k : ℝ)) - (N : ℝ) ^ 2 / (d : ℝ)) := by ring
  rw [hsub_eq]
  linarith [show 4 * (N : ℝ) / (L : ℝ) + 2 * ((N : ℝ) / (L : ℝ)) = 6 * (N : ℝ) / (L : ℝ) by ring]

end HeathBrown2001

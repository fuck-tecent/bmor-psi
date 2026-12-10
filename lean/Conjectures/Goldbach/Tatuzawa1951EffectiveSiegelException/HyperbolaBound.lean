import Mathlib

/-!
Helper module for `Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelException`.

Proves the effective lower bound on `L(1, χ)` from:
- Polya-Vinogradov bound for `χ`,
- Abel summation identity `∑_{n=1}^N χ n / n^s → L(s, χ)` for `0 < s`,
- Absence of real zeros of `L(s, χ)` on `(1/2, 1)`.
-/

namespace Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelExceptionAux

open Filter Topology Complex Finset Set
open scoped Topology BigOperators

noncomputable section

/-! ### Section 1: Character conversion, primitivity, and Polya-Vinogradov -/

private lemma chi_add_mul_period {q : ℕ} {χ : ℕ → ℝ}
    (hper : ∀ n : ℕ, χ (n + q) = χ n) :
    ∀ k r : ℕ, χ (r + q * k) = χ r := by
  intro k
  induction k with
  | zero => intro r; simp
  | succ k ih =>
      intro r
      have h1 : r + q * (k + 1) = (r + q * k) + q := by ring
      rw [h1, hper, ih]

private lemma chi_mod_eq {q : ℕ} {χ : ℕ → ℝ}
    (hper : ∀ n : ℕ, χ (n + q) = χ n) (n : ℕ) :
    χ (Nat.mod n q) = χ n := by
  have hdiv : Nat.mod n q + q * (n / q) = n := Nat.mod_add_div n q
  rw [← chi_add_mul_period hper (n / q) (Nat.mod n q), hdiv]

private lemma chi_abs_le_one {q : ℕ} {χ : ℕ → ℝ}
    (hpm : ∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) (n : ℕ) :
    |χ n| ≤ 1 := by
  by_cases h : Nat.Coprime n q
  · rcases hpm n h with hval | hval <;> simp [hval]
  · simp [hzero n h]

def toDirichletChar {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) :
    DirichletCharacter ℂ q where
  toFun x := (χ x.val : ℂ)
  map_one' := by
    have : Fact (1 < q) := ⟨by omega⟩
    rw [ZMod.val_one, h1, Complex.ofReal_one]
  map_mul' x y := by
    have : NeZero q := ⟨by omega⟩
    rw [ZMod.val_mul]
    change (χ (Nat.mod (x.val * y.val) q) : ℂ) = (χ x.val : ℂ) * (χ y.val : ℂ)
    rw [chi_mod_eq hper, hmul, Complex.ofReal_mul]
  map_nonunit' x hx := by
    have : NeZero q := ⟨by omega⟩
    have hnc : ¬Nat.Coprime x.val q := by
      intro hc
      apply hx
      have hiu : IsUnit ((x.val : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime x.val q).mpr hc
      simpa [ZMod.natCast_zmod_val] using hiu
    rw [hzero x.val hnc, Complex.ofReal_zero]

lemma toDirichletChar_natCast {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) (n : ℕ) :
    toDirichletChar hq h1 hmul hper hzero (n : ZMod q) = (χ n : ℂ) := by
  have : NeZero q := ⟨by omega⟩
  change (χ ((n : ZMod q).val) : ℂ) = (χ n : ℂ)
  rw [ZMod.val_natCast]
  exact congrArg (fun r : ℝ => (r : ℂ)) (chi_mod_eq hper n)

lemma toDirichletChar_ne_one {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hneg : ∃ n : ℕ, Nat.Coprime n q ∧ χ n = -1) :
    toDirichletChar hq h1 hmul hper hzero ≠ 1 := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨n, hnc, hn⟩ := hneg
  intro heq
  have hval := congrArg (fun f : DirichletCharacter ℂ q => f (n : ZMod q)) heq
  rw [toDirichletChar_natCast hq h1 hmul hper hzero n, hn] at hval
  have hiu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hnc
  have hone : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 := MulChar.one_apply hiu
  rw [hone] at hval
  norm_num at hval

lemma toDirichletChar_isPrimitive {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hprim : ∀ d : ℕ, 1 ≤ d → d < q → d ∣ q →
      ∃ a b : ℕ, Nat.Coprime a q ∧ Nat.Coprime b q ∧ Nat.mod a d = Nat.mod b d ∧ χ a ≠ χ b) :
    letI : NeZero q := ⟨by omega⟩
    (toDirichletChar hq h1 hmul hper hzero).IsPrimitive := by
  have : NeZero q := ⟨by omega⟩
  set ψ := toDirichletChar hq h1 hmul hper hzero
  set d := ψ.conductor
  have hd_dvd : d ∣ q := ψ.conductor_dvd_level
  have hd_ne0 : d ≠ 0 := ψ.conductor_ne_zero
  have hd_le : d ≤ q := Nat.le_of_dvd (by omega) hd_dvd
  have hd_eq : d = q := by
    by_contra hne
    have hd_lt : d < q := lt_of_le_of_ne hd_le hne
    obtain ⟨a, b, ha, hb, hmod, hχne⟩ := hprim d (by omega) hd_lt hd_dvd
    have : NeZero d := ⟨hd_ne0⟩
    have hψa : ψ (a : ZMod q) = ψ.primitiveCharacter (a : ZMod d) := by
      conv_lhs => rw [← ψ.changeLevel_primitiveCharacter]
      simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ.primitiveCharacter hd_dvd
        (Nat.isCoprime_iff_coprime.mpr ha)
    have hψb : ψ (b : ZMod q) = ψ.primitiveCharacter (b : ZMod d) := by
      conv_lhs => rw [← ψ.changeLevel_primitiveCharacter]
      simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ.primitiveCharacter hd_dvd
        (Nat.isCoprime_iff_coprime.mpr hb)
    have hcast : (a : ZMod d) = (b : ZMod d) :=
      (ZMod.natCast_eq_natCast_iff a b d).mpr hmod
    have hEqC : (χ a : ℂ) = (χ b : ℂ) := by
      rw [← toDirichletChar_natCast hq h1 hmul hper hzero a,
        ← toDirichletChar_natCast hq h1 hmul hper hzero b, hψa, hψb, hcast]
    exact hχne (Complex.ofReal_injective hEqC)
  exact hd_eq

/-! ### Section 2: Sharp factor-1 Abel summation -/

private lemma abel_range_identity (a g : ℕ → ℝ) :
    ∀ m : ℕ,
      ∑ j ∈ Finset.range (m + 1), a j * g j =
        (∑ j ∈ Finset.range (m + 1), a j) * g m +
          ∑ j ∈ Finset.range m, (∑ i ∈ Finset.range (j + 1), a i) * (g j - g (j + 1)) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j =>
        (∑ i ∈ Finset.range (j + 1), a i) * (g j - g (j + 1)))]
      have hS : (∑ j ∈ Finset.range (m + 2), a j) =
          (∑ j ∈ Finset.range (m + 1), a j) + a (m + 1) := Finset.sum_range_succ a (m + 1)
      rw [hS]
      ring

private lemma telescope_range_sub (g : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, (g j - g (j + 1)) = g 0 - g m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring

private lemma abel_Icc_bound {χ : ℕ → ℝ} {P : ℝ} (hP : 0 ≤ P)
    (hPV : ∀ M N : ℕ, |∑ n ∈ Finset.Icc (M + 1) (M + N), χ n| ≤ P)
    {A B : ℕ} {f : ℕ → ℝ}
    (hf_nn : ∀ n : ℕ, A + 1 ≤ n → 0 ≤ f n)
    (hf_anti : ∀ n : ℕ, A + 1 ≤ n → f (n + 1) ≤ f n) :
    |∑ n ∈ Finset.Icc (A + 1) B, χ n * f n| ≤ P * f (A + 1) := by
  by_cases hBA : B ≤ A
  · have hemp : Finset.Icc (A + 1) B = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, abs_zero]
    exact mul_nonneg hP (hf_nn (A + 1) le_rfl)
  · push Not at hBA
    set m : ℕ := B - (A + 1)
    have hB_eq : B = A + (m + 1) := by omega
    let a : ℕ → ℝ := fun j => χ (A + 1 + j)
    let g : ℕ → ℝ := fun j => f (A + 1 + j)
    have hsum_eq : (∑ n ∈ Finset.Icc (A + 1) B, χ n * f n) =
        ∑ j ∈ Finset.range (m + 1), a j * g j := by
      refine Finset.sum_nbij' (fun n => n - (A + 1)) (fun j => A + 1 + j) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        exact Finset.mem_range.mpr (by omega)
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact Finset.mem_Icc.mpr (by omega)
      · intro n hn
        simp only [Finset.mem_Icc] at hn; omega
      · intro j _
        omega
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        have h1 : A + 1 + (n - (A + 1)) = n := by omega
        dsimp only [a, g]
        rw [h1]
    have hS_bound : ∀ k : ℕ, |∑ j ∈ Finset.range k, a j| ≤ P := by
      intro k
      have h1 : (∑ j ∈ Finset.range k, a j) = ∑ n ∈ Finset.Icc (A + 1) (A + k), χ n := by
        refine Finset.sum_nbij' (fun j => A + 1 + j) (fun n => n - (A + 1)) ?_ ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_range] at hj
          exact Finset.mem_Icc.mpr (by omega)
        · intro n hn
          simp only [Finset.mem_Icc] at hn
          exact Finset.mem_range.mpr (by omega)
        · intro j _; omega
        · intro n hn
          simp only [Finset.mem_Icc] at hn; omega
        · intro j _; rfl
      rw [h1]
      exact hPV A k
    rw [hsum_eq, abel_range_identity a g m]
    have hgm_nn : 0 ≤ g m := hf_nn (A + 1 + m) (by omega)
    have h1 : |(∑ j ∈ Finset.range (m + 1), a j) * g m| ≤ P * g m := by
      rw [abs_mul, abs_of_nonneg hgm_nn]
      exact mul_le_mul_of_nonneg_right (hS_bound (m + 1)) hgm_nn
    have h2 : |∑ j ∈ Finset.range m,
        (∑ i ∈ Finset.range (j + 1), a i) * (g j - g (j + 1))| ≤
        P * (g 0 - g m) := by
      calc
        |∑ j ∈ Finset.range m, (∑ i ∈ Finset.range (j + 1), a i) * (g j - g (j + 1))|
          ≤ ∑ j ∈ Finset.range m, |(∑ i ∈ Finset.range (j + 1), a i) * (g j - g (j + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range m, P * (g j - g (j + 1)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hdiff : 0 ≤ g j - g (j + 1) := by
              have hle : f (A + 1 + j + 1) ≤ f (A + 1 + j) := hf_anti (A + 1 + j) (by omega)
              dsimp only [g]
              have hidx : A + 1 + (j + 1) = A + 1 + j + 1 := by omega
              rw [hidx]
              linarith
            rw [abs_mul, abs_of_nonneg hdiff]
            exact mul_le_mul_of_nonneg_right (hS_bound (j + 1)) hdiff
        _ = P * ∑ j ∈ Finset.range m, (g j - g (j + 1)) := by rw [← Finset.mul_sum]
        _ = P * (g 0 - g m) := by rw [telescope_range_sub g m]
    have htri := abs_add_le ((∑ j ∈ Finset.range (m + 1), a j) * g m)
      (∑ j ∈ Finset.range m, (∑ i ∈ Finset.range (j + 1), a i) * (g j - g (j + 1)))
    have hg0 : g 0 = f (A + 1) := by simp [g]
    linarith

private lemma abel_tail_bound {χ : ℕ → ℝ} {P : ℝ} (hP : 0 ≤ P)
    (hPV : ∀ M N : ℕ, |∑ n ∈ Finset.Icc (M + 1) (M + N), χ n| ≤ P)
    {A : ℕ} {f : ℕ → ℝ} {L : ℝ}
    (hf_nn : ∀ n : ℕ, A + 1 ≤ n → 0 ≤ f n)
    (hf_anti : ∀ n : ℕ, A + 1 ≤ n → f (n + 1) ≤ f n)
    (hlim : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, χ n * f n)
      Filter.atTop (nhds L)) :
    |L - ∑ n ∈ Finset.Icc 1 A, χ n * f n| ≤ P * f (A + 1) := by
  have hsub : Filter.Tendsto
      (fun N : ℕ => |(∑ n ∈ Finset.Icc 1 N, χ n * f n) - ∑ n ∈ Finset.Icc 1 A, χ n * f n|)
      Filter.atTop (nhds |L - ∑ n ∈ Finset.Icc 1 A, χ n * f n|) :=
    (continuous_abs.tendsto _).comp (hlim.sub tendsto_const_nhds)
  refine le_of_tendsto hsub ?_
  filter_upwards [eventually_ge_atTop A] with N hNA
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 A ∪ Finset.Icc (A + 1) N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Icc (A + 1) N) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Icc] at hn1 hn2; omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  exact abel_Icc_bound hP hPV hf_nn hf_anti

/-! ### Section 3: Positivity of `L(σ, χ)` from Abel continuation and zero-free strip -/

private lemma telescope_inv_Ioc (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioc 1 N, ((((n - 1 : ℕ) : ℝ))⁻¹ - ((n : ℝ))⁻¹) = 1 - ((N : ℝ))⁻¹ := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k _hk ih =>
      have hsp : Finset.Ioc 1 (k + 1) = insert (k + 1) (Finset.Ioc 1 k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnm : k + 1 ∉ Finset.Ioc 1 k := by simp
      rw [hsp, Finset.sum_insert hnm, ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma LFunction_three_pos {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hpm : ∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (habel : letI : NeZero q := ⟨by omega⟩
      ∀ s : ℝ, 0 < s →
        Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, χ n / (n : ℝ) ^ s)
          Filter.atTop (nhds ((toDirichletChar hq h1 hmul hper hzero).LFunction (s : ℂ)).re) ∧
        ((toDirichletChar hq h1 hmul hper hzero).LFunction (s : ℂ)).im = 0) :
    letI : NeZero q := ⟨by omega⟩
    0 < ((toDirichletChar hq h1 hmul hper hzero).LFunction ((3 : ℝ) : ℂ)).re := by
  have : NeZero q := ⟨by omega⟩
  have htend := (habel 3 (by norm_num)).1
  have hge : (1 / 2 : ℝ) ≤ ((toDirichletChar hq h1 hmul hper hzero).LFunction ((3 : ℝ) : ℂ)).re := by
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hsp : Finset.Icc 1 N = insert 1 (Finset.Ioc 1 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    have h1nm : (1 : ℕ) ∉ Finset.Ioc 1 N := by simp
    rw [hsp, Finset.sum_insert h1nm]
    have hfirst : χ 1 / ((1 : ℕ) : ℝ) ^ (3 : ℝ) = 1 := by simp [h1]
    rw [hfirst]
    have htail : ∑ n ∈ Finset.Ioc 1 N, χ n / (n : ℝ) ^ (3 : ℝ) ≥
        -(1 / 2 : ℝ) := by
      have hterm : ∀ n ∈ Finset.Ioc 1 N,
          -((1 / 2 : ℝ) * ((((n - 1 : ℕ) : ℝ))⁻¹ - ((n : ℝ))⁻¹)) ≤
            χ n / (n : ℝ) ^ (3 : ℝ) := by
        intro n hn
        have hn2 : 2 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
          have : 1 ≤ n - 1 := by omega
          exact_mod_cast (by omega : 0 < n - 1)
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hpow : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) := by
          simp
        have hinv_diff : (((n - 1 : ℕ) : ℝ))⁻¹ - ((n : ℝ))⁻¹ =
            1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
          field_simp
          linarith
        have hpoly : 2 * (((n - 1 : ℕ) : ℝ) * (n : ℝ)) ≤ (n : ℝ) ^ (3 : ℕ) := by
          rw [hcast]
          have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          nlinarith [sq_nonneg ((n : ℝ) - 1)]
        have hinv_le : 1 / (n : ℝ) ^ (3 : ℝ) ≤
            (1 / 2 : ℝ) * ((((n - 1 : ℕ) : ℝ))⁻¹ - ((n : ℝ))⁻¹) := by
          rw [hpow, hinv_diff]
          have hden1 : 0 < (n : ℝ) ^ (3 : ℕ) := by positivity
          have hden2 : 0 < 2 * (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by positivity
          rw [one_div_mul_one_div, one_div_le_one_div hden1 hden2]
          exact hpoly
        have habs : |χ n| ≤ 1 := chi_abs_le_one hpm hzero n
        have hneg1 : -1 ≤ χ n := (abs_le.mp habs).1
        have hdiv_ge : -(1 / (n : ℝ) ^ (3 : ℝ)) ≤ χ n / (n : ℝ) ^ (3 : ℝ) := by
          have hden : 0 < (n : ℝ) ^ (3 : ℝ) := Real.rpow_pos_of_pos hn_pos 3
          rw [← neg_div]
          exact div_le_div_of_nonneg_right hneg1 hden.le
        linarith
      have hsum_ge := Finset.sum_le_sum hterm
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, telescope_inv_Ioc N hN] at hsum_ge
      have hinvN : (0 : ℝ) ≤ ((N : ℝ))⁻¹ := by positivity
      linarith
    linarith
  linarith

private lemma LFunction_pos_of_no_real_zeros {q : ℕ} (hq : 3 ≤ q) {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hpm : ∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hneg : ∃ n : ℕ, Nat.Coprime n q ∧ χ n = -1)
    (habel : letI : NeZero q := ⟨by omega⟩
      ∀ s : ℝ, 0 < s →
        Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, χ n / (n : ℝ) ^ s)
          Filter.atTop (nhds ((toDirichletChar hq h1 hmul hper hzero).LFunction (s : ℂ)).re) ∧
        ((toDirichletChar hq h1 hmul hper hzero).LFunction (s : ℂ)).im = 0)
    (hnozero : letI : NeZero q := ⟨by omega⟩
      ∀ x : ℝ, (1 / 2 : ℝ) < x → x < 1 →
        (toDirichletChar hq h1 hmul hper hzero).LFunction (x : ℂ) ≠ 0)
    {σ : ℝ} (hσ0 : (1 / 2 : ℝ) < σ) (hσ1 : σ < 1) :
    letI : NeZero q := ⟨by omega⟩
    0 < ((toDirichletChar hq h1 hmul hper hzero).LFunction (σ : ℂ)).re := by
  have : NeZero q := ⟨by omega⟩
  set ψ := toDirichletChar hq h1 hmul hper hzero
  have hψ : ψ ≠ 1 := toDirichletChar_ne_one hq h1 hmul hper hzero hneg
  let F : ℝ → ℝ := fun x => (ψ.LFunction (x : ℂ)).re
  have hF_cont : Continuous F :=
    Complex.continuous_re.comp
      ((DirichletCharacter.differentiable_LFunction hψ).continuous.comp Complex.continuous_ofReal)
  have hF3 : 0 < F 3 := LFunction_three_pos hq h1 hmul hper hpm hzero habel
  have hF_ne : ∀ x ∈ Set.Icc σ 3, F x ≠ 0 := by
    intro x hx hFx
    have hx_pos : 0 < x := by linarith [hx.1]
    have him : (ψ.LFunction (x : ℂ)).im = 0 := (habel x hx_pos).2
    have hzeroC : ψ.LFunction (x : ℂ) = 0 := Complex.ext hFx him
    by_cases hx1 : x < 1
    · exact hnozero x (by linarith [hx.1]) hx1 hzeroC
    · push Not at hx1
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ)
        (by simpa using hx1) hzeroC
  by_contra hle
  push Not at hle
  have h0_mem : (0 : ℝ) ∈ Set.Icc (F σ) (F 3) := ⟨hle, hF3.le⟩
  obtain ⟨x, hx, hFx⟩ := intermediate_value_Icc (by linarith : σ ≤ 3) hF_cont.continuousOn h0_mem
  exact hF_ne x hx hFx

/-! ### Section 4: Divisor sum `a n = ∑ d ∣ n, χ d` -/

private def divCharSum (χ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, χ d

private lemma chi_pow {χ : ℕ → ℝ} (h1 : χ 1 = 1) (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (p k : ℕ) : χ (p ^ k) = (χ p) ^ k := by
  induction k with
  | zero => simp [h1]
  | succ k ih => rw [pow_succ, pow_succ, hmul, ih]

private lemma divCharSum_mul_of_coprime {χ : ℕ → ℝ}
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    {m n : ℕ} (hcop : Nat.Coprime m n) :
    divCharSum χ (m * n) = divCharSum χ m * divCharSum χ n := by
  unfold divCharSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun d => (Nat.gcd d m, Nat.gcd d n))
    (fun p => p.1 * p.2) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
    have hm0 : m ≠ 0 := left_ne_zero_of_mul hd.2
    have hn0 : n ≠ 0 := right_ne_zero_of_mul hd.2
    exact ⟨⟨Nat.gcd_dvd_right d m, hm0⟩, ⟨Nat.gcd_dvd_right d n, hn0⟩⟩
  · intro p hp
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    rw [Nat.mem_divisors]
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hp.1.2 hp.2.2⟩
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have hcop_g : Nat.Coprime (Nat.gcd d m) (Nat.gcd d n) :=
      hcop.coprime_dvd_left (Nat.gcd_dvd_right d m) |>.coprime_dvd_right (Nat.gcd_dvd_right d n)
    have hmul_eq : Nat.gcd d m * Nat.gcd d n = Nat.gcd d (m * n) :=
      (Nat.Coprime.gcd_mul d hcop).symm
    rw [hmul_eq, Nat.gcd_eq_left hd.1]
  · intro p hp
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    have hc1 : Nat.Coprime p.2 m := hcop.symm.coprime_dvd_left hp.2.1
    have hc2 : Nat.Coprime p.1 n := hcop.coprime_dvd_left hp.1.1
    ext
    · dsimp only
      rw [Nat.gcd_comm, hc1.gcd_mul_right_cancel_right, Nat.gcd_comm, Nat.gcd_eq_left hp.1.1]
    · dsimp only
      rw [Nat.gcd_comm, hc2.gcd_mul_left_cancel_right, Nat.gcd_comm, Nat.gcd_eq_left hp.2.1]
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have hmul_eq : Nat.gcd d m * Nat.gcd d n = d := by
      rw [← Nat.Coprime.gcd_mul d hcop, Nat.gcd_eq_left hd.1]
    conv_lhs => rw [← hmul_eq]
    exact hmul (Nat.gcd d m) (Nat.gcd d n)

private lemma divCharSum_prime_pow {χ : ℕ → ℝ} (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divCharSum χ (p ^ k) = ∑ j ∈ Finset.range (k + 1), (χ p) ^ j := by
  unfold divCharSum
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact chi_pow h1 hmul p j

private lemma geom_sum_neg_one (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : Even k
      · have hnot : ¬Even (k + 1) := by
          rcases hk with ⟨m, rfl⟩
          rw [Nat.even_iff]; omega
        have hpow : (-1 : ℝ) ^ (k + 1) = -1 := by
          rcases hk with ⟨m, rfl⟩
          rw [pow_succ, ← two_mul, pow_mul]; norm_num
        simp [hk, hnot, hpow]
      · have hev : Even (k + 1) := by
          rw [Nat.even_iff] at hk ⊢; omega
        have hpow : (-1 : ℝ) ^ (k + 1) = 1 := by
          rcases hev with ⟨m, hm⟩
          rw [hm, ← two_mul, pow_mul]; norm_num
        simp [hk, hev, hpow]

private lemma geom_sum_vals_nonneg {x : ℝ} (hx : x = 1 ∨ x = -1 ∨ x = 0) (k : ℕ) :
    0 ≤ ∑ j ∈ Finset.range (k + 1), x ^ j := by
  rcases hx with rfl | rfl | rfl
  · simp; positivity
  · rw [geom_sum_neg_one]; split_ifs <;> norm_num
  · rw [Finset.sum_range_succ']; simp

private lemma geom_sum_vals_even_ge_one {x : ℝ} (hx : x = 1 ∨ x = -1 ∨ x = 0) (k : ℕ) :
    1 ≤ ∑ j ∈ Finset.range (2 * k + 1), x ^ j := by
  rcases hx with rfl | rfl | rfl
  · simp
  · rw [geom_sum_neg_one]
    have hev : Even (2 * k) := ⟨k, by ring⟩
    simp [hev]
  · rw [Finset.sum_range_succ']; simp

private lemma exists_prime_pow_mul_coprime (n : ℕ) (hn : 2 ≤ n) :
    ∃ p k r : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ r ∧ r < n ∧ Nat.Coprime (p ^ k) r ∧ n = p ^ k * r := by
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  set k := n.factorization p
  have hk1 : 1 ≤ k := by
    have hpos : 0 < k := hp.factorization_pos_of_dvd (by omega) hpdvd
    omega
  have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
  set r := n / p ^ k
  have hmul_eq : n = p ^ k * r := (Nat.mul_div_cancel' hpk_dvd).symm
  have hr1 : 1 ≤ r := by
    have hp_pos : 0 < p ^ k := pow_pos hp.pos k
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) hp_pos
  have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  have hr_lt : r < n := by
    have : 1 * r < p ^ k * r := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
    omega
  have hpr_not_dvd : ¬(p ∣ r) := by
    intro hpr
    have hpk1 : p ^ (k + 1) ∣ n := by
      rw [hmul_eq, pow_succ]
      exact mul_dvd_mul_left (p ^ k) hpr
    have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpk1
    omega
  have hcop : Nat.Coprime (p ^ k) r := (hp.coprime_iff_not_dvd.mpr hpr_not_dvd).pow_left k
  exact ⟨p, k, r, hp, hk1, hr1, hr_lt, hcop, hmul_eq⟩

private lemma divCharSum_nonneg {q : ℕ} {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hpm : ∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) :
    ∀ n : ℕ, 1 ≤ n → 0 ≤ divCharSum χ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1; simp [divCharSum, h1]
      · obtain ⟨p, k, r, hp, _, hr1, hr_lt, hcop, hEq⟩ := exists_prime_pow_mul_coprime n (by omega)
        rw [hEq, divCharSum_mul_of_coprime hmul hcop, divCharSum_prime_pow h1 hmul hp k]
        have hval : χ p = 1 ∨ χ p = -1 ∨ χ p = 0 := by
          by_cases hc : Nat.Coprime p q
          · rcases hpm p hc with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (hzero p hc))
        exact mul_nonneg (geom_sum_vals_nonneg hval k) (ih r hr_lt hr1)

private lemma divCharSum_sq_ge_one {q : ℕ} {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hpm : ∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) :
    ∀ m : ℕ, 1 ≤ m → 1 ≤ divCharSum χ (m ^ 2) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro hm
      by_cases hm1 : m = 1
      · subst hm1; simp [divCharSum, h1]
      · obtain ⟨p, k, r, hp, _, hr1, hr_lt, hcop, hEq⟩ := exists_prime_pow_mul_coprime m (by omega)
        have hsq : m ^ 2 = p ^ (2 * k) * r ^ 2 := by
          rw [hEq, mul_pow, ← pow_mul, mul_comm k 2]
        have hcop_sq : Nat.Coprime (p ^ (2 * k)) (r ^ 2) := by
          rw [mul_comm 2 k, pow_mul]
          exact (hcop.pow_left 2).pow_right 2
        rw [hsq, divCharSum_mul_of_coprime hmul hcop_sq, divCharSum_prime_pow h1 hmul hp (2 * k)]
        have hval : χ p = 1 ∨ χ p = -1 ∨ χ p = 0 := by
          by_cases hc : Nat.Coprime p q
          · rcases hpm p hc with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (hzero p hc))
        have h1' : 1 ≤ ∑ j ∈ Finset.range (2 * k + 1), (χ p) ^ j :=
          geom_sum_vals_even_ge_one hval k
        have h2' : 1 ≤ divCharSum χ (r ^ 2) := ih r hr_lt hr1
        nlinarith

/-! ### Section 5: Elementary MVT Euler-Maclaurin approximation -/

private lemma mvt_rpow_bounds {σ a b : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * b ^ (-σ) ≤ (b ^ (1 - σ) - a ^ (1 - σ)) / (1 - σ) ∧
    (b ^ (1 - σ) - a ^ (1 - σ)) / (1 - σ) ≤ (b - a) * a ^ (-σ) := by
  have hβ : 0 < 1 - σ := by linarith
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let f : ℝ → ℝ := fun t => t ^ (1 - σ) / (1 - σ)
    have hcont : ContinuousOn f (Set.Icc a b) := by
      refine ContinuousOn.div_const ?_ (1 - σ)
      exact continuousOn_id.rpow_const fun x hx => Or.inl (lt_of_lt_of_le ha hx.1).ne'
    have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (x ^ (-σ)) x := by
      intro x hx
      have hx_pos : 0 < x := lt_trans ha hx.1
      have h1 := (Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hx_pos.ne')).div_const (1 - σ)
      have hsimp : (1 - σ) * x ^ (1 - σ - 1) / (1 - σ) = x ^ (-σ) := by
        rw [show 1 - σ - 1 = -σ by ring, mul_div_cancel_left₀ _ hβ.ne']
      rwa [hsimp] at h1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun x => x ^ (-σ)) hlt hcont hderiv
    have hEq : (b ^ (1 - σ) - a ^ (1 - σ)) / (1 - σ) = (b - a) * c ^ (-σ) := by
      have hba : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
      have h1 : f b - f a = (b - a) * c ^ (-σ) := by
        rw [hslope]
        field_simp [hba]
      dsimp only [f] at h1
      rw [← sub_div] at h1
      exact h1
    rw [hEq]
    have hcb : b ^ (-σ) ≤ c ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (lt_trans ha hc.1) hc.2.le (by linarith)
    have hac : c ^ (-σ) ≤ a ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos ha hc.1.le (by linarith)
    have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
    exact ⟨mul_le_mul_of_nonneg_left hcb hba_nn, mul_le_mul_of_nonneg_left hac hba_nn⟩

private lemma sum_rpow_le_rpow_div {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-σ) ≤ (K : ℝ) ^ (1 - σ) / (1 - σ) := by
  have hβ : 0 < 1 - σ := by linarith
  induction K with
  | zero => simp [Real.zero_rpow hβ.ne']
  | succ K ih =>
      by_cases hK : K = 0
      · subst hK
        simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow]
        exact (one_le_div hβ).mpr (by linarith)
      · have hsp : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : K + 1 ∉ Finset.Icc 1 K := by simp
        rw [hsp, Finset.sum_insert hnm]
        have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
        have hK_le : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ K
        have hstep := (mvt_rpow_bounds hσ0 hσ1 hK_pos hK_le).1
        have hdiff : ((K + 1 : ℕ) : ℝ) - (K : ℝ) = 1 := by push_cast; ring
        rw [hdiff, one_mul, sub_div] at hstep
        linarith

private lemma elem_euler_maclaurin {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ Z : ℝ, Z < 0 ∧ |Z| ≤ 1 / (1 - σ) ∧
      ∀ (M : ℕ), 1 ≤ M → ∀ u : ℝ, (M : ℝ) ≤ u → u ≤ (M : ℝ) + 1 →
        |(∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-σ)) - (u ^ (1 - σ) / (1 - σ) + Z)| ≤
          (M : ℝ) ^ (-σ) := by
  set β : ℝ := 1 - σ
  have hβ : 0 < β := by dsimp [β]; linarith
  let δ : ℕ → ℝ := fun k =>
    (((k + 2 : ℕ) : ℝ) ^ β - ((k + 1 : ℕ) : ℝ) ^ β) / β - ((k + 2 : ℕ) : ℝ) ^ (-σ)
  have hδ_bounds : ∀ k : ℕ, 0 ≤ δ k ∧
      δ k ≤ ((k + 1 : ℕ) : ℝ) ^ (-σ) - ((k + 2 : ℕ) : ℝ) ^ (-σ) := by
    intro k
    have ha : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hab : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + 2)
    have hmvt := mvt_rpow_bounds hσ0 hσ1 ha hab
    have hdiff : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hdiff, one_mul] at hmvt
    dsimp only [δ, β]
    constructor <;> linarith [hmvt.1, hmvt.2]
  have htel : ∀ m N : ℕ,
      ∑ j ∈ Finset.range N, δ (m + j) ≤ ((m + 1 : ℕ) : ℝ) ^ (-σ) := by
    intro m N
    calc
      ∑ j ∈ Finset.range N, δ (m + j)
        ≤ ∑ j ∈ Finset.range N,
            (((m + j + 1 : ℕ) : ℝ) ^ (-σ) - ((m + j + 2 : ℕ) : ℝ) ^ (-σ)) :=
          Finset.sum_le_sum fun j _ => (hδ_bounds (m + j)).2
      _ = ((m + 1 : ℕ) : ℝ) ^ (-σ) - ((m + N + 1 : ℕ) : ℝ) ^ (-σ) := by
          have h := telescope_range_sub (fun j => ((m + j + 1 : ℕ) : ℝ) ^ (-σ)) N
          simpa [Nat.add_assoc] using h
      _ ≤ ((m + 1 : ℕ) : ℝ) ^ (-σ) := by
          have hnn : 0 ≤ ((m + N + 1 : ℕ) : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
          linarith
  have hsum : Summable δ :=
    summable_of_sum_range_le (fun k => (hδ_bounds k).1) fun N => by
      simpa using htel 0 N
  have htsum_nn : 0 ≤ ∑' k, δ k := tsum_nonneg fun k => (hδ_bounds k).1
  have htsum_le1 : ∑' k, δ k ≤ 1 := by
    refine Real.tsum_le_of_sum_range_le (fun k => (hδ_bounds k).1) fun N => ?_
    simpa using htel 0 N
  set Z : ℝ := (1 - 1 / β) - ∑' k, δ k
  have hZ_neg : Z < 0 := by
    have h1 : 1 < 1 / β := (one_lt_div hβ).mpr (by dsimp [β]; linarith)
    dsimp only [Z]; linarith
  have hZ_abs : |Z| ≤ 1 / β := by
    rw [abs_of_neg hZ_neg]
    dsimp only [Z]; linarith
  have hid : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-σ) =
        (M : ℝ) ^ β / β + (1 - 1 / β) - ∑ j ∈ Finset.range (M - 1), δ j := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow,
          Nat.sub_self, Finset.range_zero, Finset.sum_empty]
        ring
    | succ k hk ih =>
        have hsp : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hsp, Finset.sum_insert hnm, ih]
        have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [hsub, Finset.sum_range_succ]
        have hδk : δ (k - 1) =
            (((k + 1 : ℕ) : ℝ) ^ β - (k : ℝ) ^ β) / β - ((k + 1 : ℕ) : ℝ) ^ (-σ) := by
          dsimp only [δ]
          have h1 : k - 1 + 2 = k + 1 := by omega
          have h2 : k - 1 + 1 = k := by omega
          rw [h1, h2]
        rw [hδk]
        ring
  refine ⟨Z, hZ_neg, hZ_abs, ?_⟩
  intro M hM u hMu huM1
  have hrem_eq : (∑' k, δ k) - ∑ j ∈ Finset.range (M - 1), δ j = ∑' k, δ (M - 1 + k) := by
    have hsplit := hsum.sum_add_tsum_nat_add (M - 1)
    have hcomm : (∑' i, δ (i + (M - 1))) = ∑' k, δ (M - 1 + k) :=
      tsum_congr fun k => by rw [Nat.add_comm]
    linarith
  have hdiff_eq : (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-σ)) - (u ^ β / β + Z) =
      (∑' k, δ (M - 1 + k)) - (u ^ β - (M : ℝ) ^ β) / β := by
    rw [hid M hM, sub_div]
    dsimp only [Z]
    linarith [hrem_eq]
  rw [hdiff_eq]
  have hr_nn : 0 ≤ ∑' k, δ (M - 1 + k) := tsum_nonneg fun k => (hδ_bounds (M - 1 + k)).1
  have hr_le : ∑' k, δ (M - 1 + k) ≤ (M : ℝ) ^ (-σ) := by
    refine Real.tsum_le_of_sum_range_le (fun k => (hδ_bounds (M - 1 + k)).1) fun N => ?_
    have h1 := htel (M - 1) N
    have hM1 : M - 1 + 1 = M := by omega
    rwa [hM1] at h1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_bounds := mvt_rpow_bounds hσ0 hσ1 hM_pos hMu
  have hu_nn : 0 ≤ (u ^ β - (M : ℝ) ^ β) / β := by
    have h1 : 0 ≤ (u - (M : ℝ)) * u ^ (-σ) :=
      mul_nonneg (sub_nonneg.mpr hMu) (Real.rpow_nonneg (lt_of_lt_of_le hM_pos hMu).le _)
    exact h1.trans hu_bounds.1
  have hu_le : (u ^ β - (M : ℝ) ^ β) / β ≤ (M : ℝ) ^ (-σ) := by
    have h1 : u - (M : ℝ) ≤ 1 := by linarith
    have h2 : (u - (M : ℝ)) * (M : ℝ) ^ (-σ) ≤ 1 * (M : ℝ) ^ (-σ) :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hM_pos.le _)
    linarith [hu_bounds.2]
  rw [abs_le]
  constructor <;> linarith

/-! ### Section 6: Dirichlet hyperbola identity -/

private lemma hyperbola_split {χ : ℕ → ℝ} (σ : ℝ) {X Y : ℕ} (hY1 : 1 ≤ Y) (hYX : Y ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, divCharSum χ n * (n : ℝ) ^ (-σ) =
      (∑ d ∈ Finset.Icc 1 Y,
          χ d * (d : ℝ) ^ (-σ) * ∑ k ∈ Finset.Icc 1 (X / d), (k : ℝ) ^ (-σ)) +
      (∑ k ∈ Finset.Icc 1 (X / Y),
          (k : ℝ) ^ (-σ) * ∑ d ∈ Finset.Icc (Y + 1) (X / k), χ d * (d : ℝ) ^ (-σ)) := by
  let Pset : Finset (ℕ × ℕ) := (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter (fun p => p.1 * p.2 ≤ X)
  let F : ℕ × ℕ → ℝ := fun p => χ p.1 * (p.1 : ℝ) ^ (-σ) * (p.2 : ℝ) ^ (-σ)
  have hLHS : (∑ n ∈ Finset.Icc 1 X, divCharSum χ n * (n : ℝ) ^ (-σ)) = ∑ p ∈ Pset, F p := by
    have h1 : (∑ n ∈ Finset.Icc 1 X, divCharSum χ n * (n : ℝ) ^ (-σ)) =
        ∑ x ∈ (Finset.Icc 1 X).sigma Nat.divisors, χ x.2 * (x.1 : ℝ) ^ (-σ) := by
      simp_rw [divCharSum, Finset.sum_mul]
      exact Finset.sum_sigma' (Finset.Icc 1 X) Nat.divisors
        (fun n d => χ d * (n : ℝ) ^ (-σ))
    rw [h1]
    refine Finset.sum_nbij'
      (fun x => (x.2, x.1 / x.2))
      (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      have hd1 : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos hx.2.1 (by omega)
      have hd_le : x.2 ≤ x.1 := Nat.le_of_dvd (by omega) hx.2.1
      have hmul : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hx.2.1
      have hq1 : 1 ≤ x.1 / x.2 := Nat.div_pos hd_le (by omega)
      have hq_le : x.1 / x.2 ≤ x.1 := Nat.div_le_self x.1 x.2
      dsimp only
      exact ⟨⟨⟨hd1, by omega⟩, ⟨hq1, by omega⟩⟩, by omega⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      have hpos : 1 ≤ p.1 * p.2 := Nat.mul_pos hp.1.1.1 hp.1.2.1
      have hne0 : p.1 * p.2 ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
      dsimp only
      exact ⟨⟨hpos, hp.2⟩, ⟨dvd_mul_right p.1 p.2, hne0⟩⟩
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
      ext
      · exact Nat.mul_div_cancel' hx.2.1
      · rfl
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      ext
      · rfl
      · exact Nat.mul_div_cancel_left p.2 hp.1.1.1
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
      have hmul : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hx.2.1
      dsimp only [F]
      rw [mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        ← Nat.cast_mul, hmul]
  rw [hLHS, ← Finset.sum_filter_add_sum_filter_not Pset (fun p => p.1 ≤ Y)]
  congr 1
  · have h1 : (∑ d ∈ Finset.Icc 1 Y,
        χ d * (d : ℝ) ^ (-σ) * ∑ k ∈ Finset.Icc 1 (X / d), (k : ℝ) ^ (-σ)) =
        ∑ x ∈ (Finset.Icc 1 Y).sigma (fun d => Finset.Icc 1 (X / d)), F (x.1, x.2) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_sigma' (Finset.Icc 1 Y) (fun d => Finset.Icc 1 (X / d))
        (fun d k => F (d, k))
    rw [h1]
    refine Finset.sum_nbij' (fun p => ⟨p.1, p.2⟩) (fun x => (x.1, x.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
      have hk_le : p.2 ≤ X / p.1 := (Nat.le_div_iff_mul_le hp.1.1.1.1).mpr (by rw [mul_comm]; exact hp.1.2)
      exact ⟨⟨hp.1.1.1.1, hp.2⟩, ⟨hp.1.1.2.1, hk_le⟩⟩
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hx
      simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hmul : x.1 * x.2 ≤ X := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hx.1.1).mp hx.2.2
      have hx2_le : x.2 ≤ X := (Nat.le_mul_of_pos_left x.2 hx.1.1).trans hmul
      exact ⟨⟨⟨⟨hx.1.1, hx.1.2.trans hYX⟩, ⟨hx.2.1, hx2_le⟩⟩, hmul⟩, hx.1.2⟩
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
  · have h2 : (∑ k ∈ Finset.Icc 1 (X / Y),
        (k : ℝ) ^ (-σ) * ∑ d ∈ Finset.Icc (Y + 1) (X / k), χ d * (d : ℝ) ^ (-σ)) =
        ∑ x ∈ (Finset.Icc 1 (X / Y)).sigma (fun k => Finset.Icc (Y + 1) (X / k)),
          F (x.2, x.1) := by
      have hmul' : ∀ k ∈ Finset.Icc 1 (X / Y),
          (k : ℝ) ^ (-σ) * ∑ d ∈ Finset.Icc (Y + 1) (X / k), χ d * (d : ℝ) ^ (-σ) =
          ∑ d ∈ Finset.Icc (Y + 1) (X / k), F (d, k) := by
        intro k _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp only [F]; ring
      rw [Finset.sum_congr rfl hmul']
      exact Finset.sum_sigma' (Finset.Icc 1 (X / Y)) (fun k => Finset.Icc (Y + 1) (X / k))
        (fun k d => F (d, k))
    rw [h2]
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun x => (x.2, x.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
      have hd_gt : Y + 1 ≤ p.1 := by omega
      have hYk : p.2 * Y ≤ X := by
        calc
          p.2 * Y ≤ p.2 * p.1 := Nat.mul_le_mul_left p.2 (by omega)
          _ = p.1 * p.2 := mul_comm _ _
          _ ≤ X := hp.1.2
      have hk_le : p.2 ≤ X / Y := (Nat.le_div_iff_mul_le hY1).mpr hYk
      have hd_le : p.1 ≤ X / p.2 := (Nat.le_div_iff_mul_le hp.1.1.2.1).mpr hp.1.2
      exact ⟨⟨hp.1.1.2.1, hk_le⟩, ⟨hd_gt, hd_le⟩⟩
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hx
      simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hmul : x.2 * x.1 ≤ X := (Nat.le_div_iff_mul_le hx.1.1).mp hx.2.2
      have hx2_le : x.2 ≤ X := (Nat.le_mul_of_pos_right x.2 hx.1.1).trans hmul
      have hx1_le : x.1 ≤ X := (Nat.le_mul_of_pos_left x.1 (by omega : 0 < x.2)).trans hmul
      exact ⟨⟨⟨⟨by omega, hx2_le⟩, ⟨hx.1.1, hx1_le⟩⟩, hmul⟩, by omega⟩
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl

/-! ### Section 7: Explicit numerical bounds and main Tatuzawa theorem -/

private lemma eps_rpow_le_inv_e_log {ε q : ℝ} (hε : 0 < ε) (hq1 : Real.exp (1 / ε) ≤ q)
    (hq_gt1 : 1 < q) :
    ε * q ^ (-ε) ≤ 1 / (Real.exp 1 * Real.log q) := by
  have hq_pos : 0 < q := by linarith
  have hlog_pos : 0 < Real.log q := Real.log_pos hq_gt1
  have hlog_ge : 1 / ε ≤ Real.log q := by
    have h1 := Real.log_le_log (Real.exp_pos _) hq1
    rwa [Real.log_exp] at h1
  set t : ℝ := ε * Real.log q
  have ht1 : 1 ≤ t := by
    have := (div_le_iff₀ hε).mp hlog_ge
    dsimp only [t]; linarith
  have hrpow : q ^ (-ε) = Real.exp (-t) := by
    rw [Real.rpow_def_of_pos hq_pos]
    congr 1; dsimp only [t]; ring
  rw [hrpow]
  have htexp : t ≤ Real.exp (t - 1) := by
    have := Real.add_one_le_exp (t - 1)
    linarith
  have hmul_le : t * Real.exp (-t) ≤ Real.exp (-1) := by
    rw [Real.exp_sub] at htexp
    have h1 := mul_le_mul_of_nonneg_right htexp (Real.exp_pos (-t)).le
    have h2 : Real.exp t / Real.exp 1 * Real.exp (-t) = Real.exp (-1) := by
      rw [div_mul_eq_mul_div, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Real.exp_neg,
        one_div]
    linarith
  have hfinal : ε * Real.exp (-t) ≤ 1 / (Real.exp 1 * Real.log q) := by
    rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) hlog_pos)]
    have h3 : ε * Real.exp (-t) * (Real.exp 1 * Real.log q) =
        Real.exp 1 * (t * Real.exp (-t)) := by dsimp only [t]; ring
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left hmul_le (Real.exp_pos 1).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h4
    exact h4
  exact hfinal

private lemma exp_bounds_aux :
    (162000 : ℝ) ≤ Real.exp 12 ∧ Real.exp 1 ≤ (272 : ℝ) / 100 ∧
      Real.exp (3 / 4 : ℝ) ≤ (212 : ℝ) / 100 := by
  have he_lo : (2718 : ℝ) / 1000 < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 < (2719 : ℝ) / 1000 := by
    linarith [Real.exp_one_lt_d9]
  refine ⟨?_, by linarith, ?_⟩
  · have h12 : Real.exp 12 = (Real.exp 1) ^ (12 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h12]
    have hpow : ((2718 : ℝ) / 1000) ^ (12 : ℕ) ≤ (Real.exp 1) ^ (12 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) he_lo.le 12
    have hnum : (162000 : ℝ) ≤ ((2718 : ℝ) / 1000) ^ (12 : ℕ) := by norm_num
    linarith
  · have h4 : (Real.exp (3 / 4 : ℝ)) ^ (4 : ℕ) = (Real.exp 1) ^ (3 : ℕ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have hpow3 : (Real.exp 1) ^ (3 : ℕ) ≤ ((2719 : ℝ) / 1000) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he_hi.le 3
    have hnum : ((2719 : ℝ) / 1000) ^ (3 : ℕ) ≤ ((212 : ℝ) / 100) ^ (4 : ℕ) := by norm_num
    have h4le : (Real.exp (3 / 4 : ℝ)) ^ (4 : ℕ) ≤ ((212 : ℝ) / 100) ^ (4 : ℕ) := by linarith
    by_contra hgt
    push Not at hgt
    have hstrict : ((212 : ℝ) / 100) ^ (4 : ℕ) < (Real.exp (3 / 4 : ℝ)) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith

private lemma log_sq_div_le {q : ℝ} (hq : Real.exp 12 ≤ q) :
    (Real.log q) ^ 2 / q ≤ 1 / 1125 := by
  have hq_pos : 0 < q := lt_of_lt_of_le (Real.exp_pos 12) hq
  have hLq12 : 12 ≤ Real.log q := by
    have h1 := Real.log_le_log (Real.exp_pos 12) hq
    rwa [Real.log_exp] at h1
  set t : ℝ := Real.log q - 12
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hexp_t : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum
    linarith
  have hq_eq : q = Real.exp 12 * Real.exp t := by
    rw [← Real.exp_add]
    have : 12 + t = Real.log q := by dsimp [t]; ring
    rw [this, Real.exp_log hq_pos]
  have he12 : (162000 : ℝ) ≤ Real.exp 12 := exp_bounds_aux.1
  have hq_ge : 162000 * (1 + t + t ^ 2 / 2) ≤ q := by
    rw [hq_eq]
    exact mul_le_mul he12 hexp_t (by positivity) (Real.exp_pos 12).le
  have hLq_sq : (Real.log q) ^ 2 ≤ 144 * (1 + t + t ^ 2 / 2) := by
    have : Real.log q = 12 + t := by dsimp [t]; ring
    rw [this]
    nlinarith
  rw [div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 1125)]
  linarith

private lemma five_sq_lower_bound {q : ℕ} {χ : ℕ → ℝ} {σ : ℝ} {X : ℕ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hpm : ∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hσ1 : σ < 1) (hX : 25 ≤ X) :
    (5269 : ℝ) / 3600 ≤ ∑ n ∈ Finset.Icc 1 X, divCharSum χ n * (n : ℝ) ^ (-σ) := by
  let S5 : Finset ℕ := {1, 4, 9, 16, 25}
  have hsub : S5 ⊆ Finset.Icc 1 X := by
    intro n hn
    simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hn
    rw [Finset.mem_Icc]; omega
  have hnonneg : ∀ n ∈ Finset.Icc 1 X, 0 ≤ divCharSum χ n * (n : ℝ) ^ (-σ) := fun n hn =>
    mul_nonneg (divCharSum_nonneg h1 hmul hpm hzero n (Finset.mem_Icc.mp hn).1)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hdrop : ∑ n ∈ S5, divCharSum χ n * (n : ℝ) ^ (-σ) ≤
      ∑ n ∈ Finset.Icc 1 X, divCharSum χ n * (n : ℝ) ^ (-σ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => hnonneg n hn
  have hsq_term : ∀ m : ℕ, 1 ≤ m →
      1 / ((m ^ 2 : ℕ) : ℝ) ≤ divCharSum χ (m ^ 2) * ((m ^ 2 : ℕ) : ℝ) ^ (-σ) := by
    intro m hm
    have ha : 1 ≤ divCharSum χ (m ^ 2) := divCharSum_sq_ge_one h1 hmul hpm hzero m hm
    have hm2_ge1 : (1 : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) := by
      have : 1 ≤ m ^ 2 := by nlinarith
      exact_mod_cast this
    have hrpow : ((m ^ 2 : ℕ) : ℝ) ^ (-1 : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_exponent_le hm2_ge1 (by linarith)
    rw [Real.rpow_neg_one, ← one_div] at hrpow
    have hnn : 0 ≤ 1 / ((m ^ 2 : ℕ) : ℝ) := by positivity
    calc
      1 / ((m ^ 2 : ℕ) : ℝ) = 1 * (1 / ((m ^ 2 : ℕ) : ℝ)) := (one_mul _).symm
      _ ≤ divCharSum χ (m ^ 2) * ((m ^ 2 : ℕ) : ℝ) ^ (-σ) :=
          mul_le_mul ha hrpow hnn (by linarith)
  have ht1 := hsq_term 1 (by omega)
  have ht2 := hsq_term 2 (by omega)
  have ht3 := hsq_term 3 (by omega)
  have ht4 := hsq_term 4 (by omega)
  have ht5 := hsq_term 5 (by omega)
  norm_num at ht1 ht2 ht3 ht4 ht5
  have hS5_eval : ∑ n ∈ S5, divCharSum χ n * (n : ℝ) ^ (-σ) =
      divCharSum χ 1 +
      divCharSum χ 4 * (4 : ℝ) ^ (-σ) +
      divCharSum χ 9 * (9 : ℝ) ^ (-σ) +
      divCharSum χ 16 * (16 : ℝ) ^ (-σ) +
      divCharSum χ 25 * (25 : ℝ) ^ (-σ) := by
    dsimp only [S5]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    norm_num
    ring
  linarith

private lemma em_error_sum_bound {q X Y : ℕ} {χ : ℕ → ℝ} {σ β Z : ℝ}
    (hpm : ∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hq_pos : (0 : ℝ) < (q : ℝ))
    (hsqrt_q_ge400 : (400 : ℝ) ≤ Real.sqrt (q : ℝ))
    (hX_pos : (0 : ℝ) < (X : ℝ)) (hXY_ge400 : 400 ≤ X / Y)
    (hY_le_q32 : (Y : ℝ) ≤ (q : ℝ) * Real.sqrt (q : ℝ))
    (hσ_pos : 0 < σ) (hσ_lt1 : σ < 1)
    (hX_rpow_negσ : (X : ℝ) ^ (-σ) = Real.exp 1 / (q : ℝ) ^ 2)
    (hEM : ∀ (M : ℕ), 1 ≤ M → ∀ u : ℝ, (M : ℝ) ≤ u → u ≤ (M : ℝ) + 1 →
      |(∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-σ)) - (u ^ β / β + Z)| ≤ (M : ℝ) ^ (-σ)) :
    |∑ d ∈ Finset.Icc 1 Y,
        χ d * (d : ℝ) ^ (-σ) *
          ((∑ k ∈ Finset.Icc 1 (X / d), (k : ℝ) ^ (-σ)) -
            (((X : ℝ) / (d : ℝ)) ^ β / β + Z))| ≤ (1 : ℝ) / 100 := by
  let E_em : ℕ → ℝ := fun d =>
    (∑ k ∈ Finset.Icc 1 (X / d), (k : ℝ) ^ (-σ)) - (((X : ℝ) / (d : ℝ)) ^ β / β + Z)
  have hbound : |∑ d ∈ Finset.Icc 1 Y, χ d * (d : ℝ) ^ (-σ) * E_em d| ≤
      (10 / 9 : ℝ) * Real.exp 1 / Real.sqrt (q : ℝ) := by
    calc
      |∑ d ∈ Finset.Icc 1 Y, χ d * (d : ℝ) ^ (-σ) * E_em d|
        ≤ ∑ d ∈ Finset.Icc 1 Y, |χ d * (d : ℝ) ^ (-σ) * E_em d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 Y, ((10 / 9 : ℝ) * (X : ℝ) ^ (-σ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdY : d ≤ Y := (Finset.mem_Icc.mp hd).2
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
          have hM_ge400 : 400 ≤ X / d := le_trans hXY_ge400 (Nat.div_le_div_left hdY (by omega))
          have hM_ge1 : 1 ≤ X / d := by omega
          have hM_le_u : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ hd_pos]
            exact_mod_cast Nat.div_mul_le_self X d
          have hu_le_M1 : (X : ℝ) / (d : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 := by
            rw [div_le_iff₀ hd_pos]
            have hlt : X < (X / d + 1) * d := by
              have hmod : Nat.mod X d < d := Nat.mod_lt X (by omega)
              have hdiv : d * (X / d) + Nat.mod X d = X := Nat.div_add_mod X d
              nlinarith
            have hle : (X : ℝ) ≤ ((X / d + 1 : ℕ) : ℝ) * (d : ℝ) := by
              exact_mod_cast hlt.le
            simpa [Nat.cast_add, Nat.cast_one] using hle
          have hEM_d : |E_em d| ≤ ((X / d : ℕ) : ℝ) ^ (-σ) :=
            hEM (X / d) hM_ge1 ((X : ℝ) / (d : ℝ)) hM_le_u hu_le_M1
          have hratio : (9 / 10 : ℝ) * ((X : ℝ) / (d : ℝ)) ≤ ((X / d : ℕ) : ℝ) := by
            have h400 : (400 : ℝ) ≤ ((X / d : ℕ) : ℝ) := by exact_mod_cast hM_ge400
            linarith
          have hrpow_M : ((X / d : ℕ) : ℝ) ^ (-σ) ≤
              (10 / 9 : ℝ) * ((X : ℝ) / (d : ℝ)) ^ (-σ) := by
            have hu_pos : 0 < (X : ℝ) / (d : ℝ) := div_pos hX_pos hd_pos
            have h1 := Real.rpow_le_rpow_of_nonpos
              (mul_pos (by norm_num : (0 : ℝ) < 9 / 10) hu_pos) hratio (by linarith : -σ ≤ 0)
            rw [Real.mul_rpow (by norm_num) hu_pos.le] at h1
            have h2 : ((9 / 10 : ℝ)) ^ (-σ) ≤ (10 / 9 : ℝ) := by
              rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
              have hinv : ((9 / 10 : ℝ))⁻¹ = (10 / 9 : ℝ) := by norm_num
              rw [hinv]
              simpa [Real.rpow_one] using
                Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10 / 9) hσ_lt1.le
            have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hu_pos.le (-σ))
            exact h1.trans h3
          have hprod_rpow : (d : ℝ) ^ (-σ) * ((X : ℝ) / (d : ℝ)) ^ (-σ) = (X : ℝ) ^ (-σ) := by
            rw [← Real.mul_rpow hd_pos.le (div_nonneg hX_pos.le hd_pos.le),
              mul_div_cancel₀ _ hd_pos.ne']
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hd_pos.le (-σ))]
          have hχ1 : |χ d| ≤ 1 := chi_abs_le_one hpm hzero d
          calc
            |χ d| * (d : ℝ) ^ (-σ) * |E_em d|
              ≤ 1 * (d : ℝ) ^ (-σ) * ((10 / 9 : ℝ) * ((X : ℝ) / (d : ℝ)) ^ (-σ)) := by
                have h1 : |χ d| * (d : ℝ) ^ (-σ) ≤ 1 * (d : ℝ) ^ (-σ) :=
                  mul_le_mul_of_nonneg_right hχ1 (Real.rpow_nonneg hd_pos.le (-σ))
                exact mul_le_mul h1 (hEM_d.trans hrpow_M) (abs_nonneg _)
                  (mul_nonneg zero_le_one (Real.rpow_nonneg hd_pos.le (-σ)))
            _ = (10 / 9 : ℝ) * ((d : ℝ) ^ (-σ) * ((X : ℝ) / (d : ℝ)) ^ (-σ)) := by ring
            _ = (10 / 9 : ℝ) * (X : ℝ) ^ (-σ) := by rw [hprod_rpow]
      _ = (Y : ℝ) * ((10 / 9 : ℝ) * (X : ℝ) ^ (-σ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
          have : Y + 1 - 1 = Y := by omega
          rw [this]
      _ ≤ ((q : ℝ) * Real.sqrt (q : ℝ)) * ((10 / 9 : ℝ) * (Real.exp 1 / (q : ℝ) ^ 2)) := by
          rw [hX_rpow_negσ]
          exact mul_le_mul_of_nonneg_right hY_le_q32 (by positivity)
      _ = (10 / 9 : ℝ) * Real.exp 1 / Real.sqrt (q : ℝ) := by
          have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
            Real.mul_self_sqrt hq_pos.le
          have hq2 : (q : ℝ) ^ 2 = (q : ℝ) * (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) := by
            rw [hsq, sq]
          rw [hq2]
          field_simp [hq_pos.ne']
  have he_hi : Real.exp 1 ≤ (272 : ℝ) / 100 := exp_bounds_aux.2.1
  have h1 : (10 / 9 : ℝ) * Real.exp 1 / Real.sqrt (q : ℝ) ≤
      (10 / 9 : ℝ) * ((272 : ℝ) / 100) / 400 :=
    div_le_div₀ (by positivity) (by linarith) (by norm_num) hsqrt_q_ge400
  linarith

private lemma hyperbola_S2_bound {X Y : ℕ} {χ : ℕ → ℝ} {P Lq σ β : ℝ}
    (hP_nn : 0 ≤ P) (hPV : ∀ M N : ℕ, |∑ n ∈ Finset.Icc (M + 1) (M + N), χ n| ≤ P)
    (hY_pos : (0 : ℝ) < (Y : ℝ)) (hLq_pos : 0 < Lq)
    (hβ_eq : β = 1 / (2 * Lq)) (hβ_pos : 0 < β)
    (hσ_pos : 0 < σ) (hσ_lt1 : σ < 1) (h1subσ : 1 - σ = β)
    (hX_rpow_β : (X : ℝ) ^ β = Real.exp 1)
    (hY_rpow_negσ : (Y : ℝ) ^ (-σ) = (Y : ℝ) ^ β / (Y : ℝ))
    (hPLq_div_Y : P * Lq / (Y : ℝ) ≤ (13 : ℝ) / 6 * (400 / 399) * (1 / 1125)) :
    |∑ k ∈ Finset.Icc 1 (X / Y),
        (k : ℝ) ^ (-σ) * ∑ d ∈ Finset.Icc (Y + 1) (X / k), χ d * (d : ℝ) ^ (-σ)| ≤
      (12 : ℝ) / 1000 := by
  have hinner : ∀ k ∈ Finset.Icc 1 (X / Y),
      |∑ d ∈ Finset.Icc (Y + 1) (X / k), χ d * (d : ℝ) ^ (-σ)| ≤ P * (Y : ℝ) ^ (-σ) := by
    intro k _
    have hab := abel_Icc_bound hP_nn hPV (A := Y) (B := X / k)
      (f := fun n : ℕ => (n : ℝ) ^ (-σ))
      (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (fun n hn => Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast Nat.le_succ n) (by linarith))
    have hY1_pow : ((Y + 1 : ℕ) : ℝ) ^ (-σ) ≤ (Y : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hY_pos (by exact_mod_cast Nat.le_succ Y) (by linarith)
    exact hab.trans (mul_le_mul_of_nonneg_left hY1_pow hP_nn)
  have hS2_le : |∑ k ∈ Finset.Icc 1 (X / Y),
      (k : ℝ) ^ (-σ) * ∑ d ∈ Finset.Icc (Y + 1) (X / k), χ d * (d : ℝ) ^ (-σ)| ≤
      (((X / Y : ℕ) : ℝ) ^ β / β) * (P * (Y : ℝ) ^ (-σ)) := by
    calc
      |∑ k ∈ Finset.Icc 1 (X / Y),
          (k : ℝ) ^ (-σ) * ∑ d ∈ Finset.Icc (Y + 1) (X / k), χ d * (d : ℝ) ^ (-σ)|
        ≤ ∑ k ∈ Finset.Icc 1 (X / Y),
            |(k : ℝ) ^ (-σ) * ∑ d ∈ Finset.Icc (Y + 1) (X / k), χ d * (d : ℝ) ^ (-σ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 (X / Y), (k : ℝ) ^ (-σ) * (P * (Y : ℝ) ^ (-σ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
          exact mul_le_mul_of_nonneg_left (hinner k hk) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
      _ = (∑ k ∈ Finset.Icc 1 (X / Y), (k : ℝ) ^ (-σ)) * (P * (Y : ℝ) ^ (-σ)) := by
          rw [← Finset.sum_mul]
      _ ≤ (((X / Y : ℕ) : ℝ) ^ β / β) * (P * (Y : ℝ) ^ (-σ)) := by
          have hsumk := sum_rpow_le_rpow_div hσ_pos hσ_lt1 (X / Y)
          rw [h1subσ] at hsumk
          exact mul_le_mul_of_nonneg_right hsumk (mul_nonneg hP_nn (Real.rpow_nonneg hY_pos.le _))
  have hprod_le : (((X / Y : ℕ) : ℝ) ^ β) * (Y : ℝ) ^ β ≤ Real.exp 1 := by
    rw [← Real.mul_rpow (Nat.cast_nonneg _) hY_pos.le, ← Nat.cast_mul, ← hX_rpow_β]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.div_mul_le_self X Y) hβ_pos.le
  have hS2_le2 : (((X / Y : ℕ) : ℝ) ^ β / β) * (P * (Y : ℝ) ^ (-σ)) ≤
      2 * Real.exp 1 * (P * Lq / (Y : ℝ)) := by
    rw [hY_rpow_negσ]
    have hrearr : (((X / Y : ℕ) : ℝ) ^ β / β) * (P * ((Y : ℝ) ^ β / (Y : ℝ))) =
        ((((X / Y : ℕ) : ℝ) ^ β) * (Y : ℝ) ^ β) * (2 * (P * Lq / (Y : ℝ))) := by
      rw [hβ_eq]; field_simp [hLq_pos.ne', hY_pos.ne']
    rw [hrearr]
    have h := mul_le_mul_of_nonneg_right hprod_le (by positivity : 0 ≤ 2 * (P * Lq / (Y : ℝ)))
    linarith
  have he_hi : Real.exp 1 ≤ (272 : ℝ) / 100 := exp_bounds_aux.2.1
  have h2 : 2 * Real.exp 1 * (P * Lq / (Y : ℝ)) ≤
      2 * ((272 : ℝ) / 100) * ((13 : ℝ) / 6 * (400 / 399) * (1 / 1125)) :=
    mul_le_mul (by linarith) hPLq_div_Y (by positivity) (by norm_num)
  linarith

theorem tatuzawa_of_no_real_zeros {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < (1 : ℝ) / 2)
    {q : ℕ} (hq : max (Real.exp (1 / ε)) (Real.exp 12) ≤ (q : ℝ))
    {χ : ℕ → ℝ}
    (h1 : χ 1 = 1)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hpm : ∀ n : ℕ, Nat.Coprime n q → χ n = 1 ∨ χ n = -1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hneg : ∃ n : ℕ, Nat.Coprime n q ∧ χ n = -1)
    (hq3 : 3 ≤ q)
    (hPV_in : ∀ M N : ℕ, |∑ n ∈ Finset.Icc (M + 1) (M + N), χ n| ≤
      2 * Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ)))
    (habel : letI : NeZero q := ⟨by omega⟩
      ∀ s : ℝ, 0 < s →
        Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, χ n / (n : ℝ) ^ s)
          Filter.atTop (nhds ((toDirichletChar hq3 h1 hmul hper hzero).LFunction (s : ℂ)).re) ∧
        ((toDirichletChar hq3 h1 hmul hper hzero).LFunction (s : ℂ)).im = 0)
    (hnozero : letI : NeZero q := ⟨by omega⟩
      ∀ x : ℝ, (1 / 2 : ℝ) < x → x < 1 →
        (toDirichletChar hq3 h1 hmul hper hzero).LFunction (x : ℂ) ≠ 0)
    {L : ℝ}
    (hL : Filter.Tendsto
      (fun N : ℕ => Finset.sum (Finset.Icc 1 N) (fun n => χ n / (n : ℝ)))
      Filter.atTop (nhds L)) :
    ((655 : ℝ) / 1000) * ε * ((q : ℝ) ^ (-ε)) < L := by
  have : NeZero q := ⟨by omega⟩
  have hq_exp12 : Real.exp 12 ≤ (q : ℝ) := le_trans (le_max_right _ _) hq
  have hq_expeps : Real.exp (1 / ε) ≤ (q : ℝ) := le_trans (le_max_left _ _) hq
  have hq_162k : (162000 : ℝ) ≤ (q : ℝ) := le_trans exp_bounds_aux.1 hq_exp12
  have hq_nat : 162000 ≤ q := by exact_mod_cast hq_162k
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by linarith
  set Lq : ℝ := Real.log (q : ℝ)
  have hLq12 : 12 ≤ Lq := by
    have h := Real.log_le_log (Real.exp_pos 12) hq_exp12
    rwa [Real.log_exp] at h
  have hLq_pos : 0 < Lq := by linarith
  set β : ℝ := 1 / (2 * Lq)
  set σ : ℝ := 1 - β
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ 1 / 24 := by
    dsimp only [β]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hσ_gt_half : (1 / 2 : ℝ) < σ := by dsimp only [σ]; linarith
  have hσ_pos : 0 < σ := by linarith
  have hσ_lt1 : σ < 1 := by dsimp only [σ]; linarith
  have h1subσ : 1 - σ = β := by dsimp only [σ]; ring
  set X : ℕ := q ^ 2
  set Y : ℕ := q * Nat.sqrt q
  have hsqrt_ge400 : 400 ≤ Nat.sqrt q := by
    rw [Nat.le_sqrt]; omega
  have hsqrt_le_real : (Nat.sqrt q : ℝ) ≤ Real.sqrt (q : ℝ) := by
    have h1 : ((Nat.sqrt q : ℝ)) ^ 2 ≤ (q : ℝ) := by
      have := Nat.sqrt_le q
      exact_mod_cast (by simpa [sq] using this : (Nat.sqrt q) ^ 2 ≤ q)
    exact (Real.le_sqrt (Nat.cast_nonneg _) hq_pos.le).mpr h1
  have hreal_lt_succ : Real.sqrt (q : ℝ) < (Nat.sqrt q : ℝ) + 1 := by
    have h1 : (q : ℝ) < ((Nat.sqrt q + 1 : ℕ) : ℝ) ^ 2 := by
      have := Nat.lt_succ_sqrt q
      exact_mod_cast (by simpa [sq] using this : q < (Nat.sqrt q + 1) ^ 2)
    have h2 : Real.sqrt (q : ℝ) < ((Nat.sqrt q + 1 : ℕ) : ℝ) :=
      (Real.sqrt_lt' (by positivity)).mpr h1
    simpa [Nat.cast_add, Nat.cast_one] using h2
  have hsqrt_q_ge400 : (400 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    have h400 : (400 : ℝ) ≤ (Nat.sqrt q : ℝ) := by exact_mod_cast hsqrt_ge400
    linarith
  have hsqrt_q_pos : 0 < Real.sqrt (q : ℝ) := by linarith
  have hY_pos_nat : 1 ≤ Y := Nat.mul_pos (by omega) (by omega)
  have hY_le_X : Y ≤ X := by
    dsimp only [X, Y]
    rw [sq]
    exact Nat.mul_le_mul_left q (Nat.sqrt_le_self q)
  have hX_ge25 : 25 ≤ X := by
    dsimp only [X]; nlinarith
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hY_le_q32 : (Y : ℝ) ≤ (q : ℝ) * Real.sqrt (q : ℝ) := by
    dsimp only [Y]; push_cast
    exact mul_le_mul_of_nonneg_left hsqrt_le_real hq_pos.le
  have hY_ge_q32 : ((399 : ℝ) / 400) * ((q : ℝ) * Real.sqrt (q : ℝ)) ≤ (Y : ℝ) := by
    dsimp only [Y]; push_cast
    have hns : ((399 : ℝ) / 400) * Real.sqrt (q : ℝ) ≤ (Nat.sqrt q : ℝ) := by linarith
    have hmul' := mul_le_mul_of_nonneg_left hns hq_pos.le
    linarith
  have hXY_ge400 : 400 ≤ X / Y := by
    dsimp only [X, Y]
    rw [sq, Nat.mul_div_mul_left _ _ (by omega : 0 < q)]
    have hle : Nat.sqrt q * Nat.sqrt q ≤ q := Nat.sqrt_le q
    have h1 : Nat.sqrt q ≤ q / Nat.sqrt q :=
      (Nat.le_div_iff_mul_le (by omega : 0 < Nat.sqrt q)).mpr hle
    omega
  -- Key power identities for X and Y
  have hX_rpow_β : (X : ℝ) ^ β = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hX_pos]
    congr 1
    have hlogX : Real.log (X : ℝ) = 2 * Lq := by
      dsimp only [X, Lq]; push_cast; rw [Real.log_pow]; norm_num
    rw [hlogX]
    dsimp only [β]
    field_simp [hLq_pos.ne']
  have hX_rpow_negσ : (X : ℝ) ^ (-σ) = Real.exp 1 / (q : ℝ) ^ 2 := by
    have h1 : -σ = β + (-1 : ℝ) := by dsimp only [σ]; ring
    rw [h1, Real.rpow_add hX_pos, hX_rpow_β, Real.rpow_neg_one, ← div_eq_mul_inv]
    dsimp only [X]; push_cast; rfl
  have hY_rpow_β : (Y : ℝ) ^ β ≤ Real.exp (3 / 4 : ℝ) := by
    have hq32 : (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hq_pos.le (by norm_num)]
      norm_num
    have h1 : (Y : ℝ) ^ β ≤ ((q : ℝ) ^ (3 / 2 : ℝ)) ^ β :=
      Real.rpow_le_rpow hY_pos.le (by linarith [hY_le_q32, hq32]) hβ_pos.le
    rw [← Real.rpow_mul hq_pos.le, Real.rpow_def_of_pos hq_pos] at h1
    have hexp_eq : Lq * ((3 / 2 : ℝ) * β) = 3 / 4 := by
      dsimp only [β]
      field_simp [hLq_pos.ne']
      ring
    rwa [hexp_eq] at h1
  have hY_rpow_negσ : (Y : ℝ) ^ (-σ) = (Y : ℝ) ^ β / (Y : ℝ) := by
    have h1 : -σ = β + (-1 : ℝ) := by dsimp only [σ]; ring
    rw [h1, Real.rpow_add hY_pos, Real.rpow_neg_one, ← div_eq_mul_inv]
  -- Polya-Vinogradov constant P
  set P : ℝ := 2 * Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ))
  have hPV : ∀ M N : ℕ, |∑ n ∈ Finset.Icc (M + 1) (M + N), χ n| ≤ P := hPV_in
  have hP_nn : 0 ≤ P := by
    dsimp only [P]
    have h2q : (1 : ℝ) ≤ 2 * (q : ℝ) := by linarith
    exact mul_nonneg (by positivity) (Real.log_nonneg h2q)
  have hP_le : P ≤ ((13 : ℝ) / 6) * Real.sqrt (q : ℝ) * Lq := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2le
      rwa [Real.log_exp] at h
    have hlog2q : Real.log (2 * (q : ℝ)) ≤ ((13 : ℝ) / 12) * Lq := by
      rw [Real.log_mul (by norm_num) hq_pos.ne']
      dsimp only [Lq]; linarith
    dsimp only [P]
    nlinarith [mul_le_mul_of_nonneg_left hlog2q (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (q : ℝ))]
  -- Positivity and series limit of L(σ, χ)
  set ψ := toDirichletChar hq3 h1 hmul hper hzero
  set Lσ : ℝ := (ψ.LFunction (σ : ℂ)).re
  have hLσ_pos : 0 < Lσ :=
    LFunction_pos_of_no_real_zeros hq3 h1 hmul hper hpm hzero hneg habel hnozero hσ_gt_half hσ_lt1
  have hLσ_lim : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℝ) ^ (-σ))
      Filter.atTop (nhds Lσ) := by
    have h := (habel σ hσ_pos).1
    refine h.congr fun N => Finset.sum_congr rfl fun n _ => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  have hL_lim : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, χ n * ((n : ℝ))⁻¹)
      Filter.atTop (nhds L) := by
    refine hL.congr fun N => Finset.sum_congr rfl fun n _ => ?_
    rw [div_eq_mul_inv]
  -- Apply elementary Euler-Maclaurin
  obtain ⟨Z, hZ_neg, hZ_abs, hEM⟩ := elem_euler_maclaurin hσ_pos hσ_lt1
  rw [h1subσ] at hZ_abs hEM
  -- Main hyperbola decomposition and error decomposition
  let S : ℝ := ∑ n ∈ Finset.Icc 1 X, divCharSum χ n * (n : ℝ) ^ (-σ)
  let S1 : ℝ := ∑ d ∈ Finset.Icc 1 Y,
    χ d * (d : ℝ) ^ (-σ) * ∑ k ∈ Finset.Icc 1 (X / d), (k : ℝ) ^ (-σ)
  let S2 : ℝ := ∑ k ∈ Finset.Icc 1 (X / Y),
    (k : ℝ) ^ (-σ) * ∑ d ∈ Finset.Icc (Y + 1) (X / k), χ d * (d : ℝ) ^ (-σ)
  have hS_eq : S = S1 + S2 := hyperbola_split σ hY_pos_nat hY_le_X
  have hS_lb : (5269 : ℝ) / 3600 ≤ S := five_sq_lower_bound h1 hmul hpm hzero hσ_lt1 hX_ge25
  -- Decompose S1 using Euler-Maclaurin
  let E_em : ℕ → ℝ := fun d =>
    (∑ k ∈ Finset.Icc 1 (X / d), (k : ℝ) ^ (-σ)) -
      (((X : ℝ) / (d : ℝ)) ^ β / β + Z)
  have hS1_eq : S1 = ((X : ℝ) ^ β / β) * (∑ d ∈ Finset.Icc 1 Y, χ d * ((d : ℝ))⁻¹) +
      Z * (∑ d ∈ Finset.Icc 1 Y, χ d * (d : ℝ) ^ (-σ)) +
      ∑ d ∈ Finset.Icc 1 Y, χ d * (d : ℝ) ^ (-σ) * E_em d := by
    dsimp only [S1]
    have hrewrite : ∀ d ∈ Finset.Icc 1 Y,
        χ d * (d : ℝ) ^ (-σ) * ∑ k ∈ Finset.Icc 1 (X / d), (k : ℝ) ^ (-σ) =
        ((X : ℝ) ^ β / β) * (χ d * ((d : ℝ))⁻¹) +
        Z * (χ d * (d : ℝ) ^ (-σ)) +
        χ d * (d : ℝ) ^ (-σ) * E_em d := by
      intro d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
      have hterm_eq : (d : ℝ) ^ (-σ) * (((X : ℝ) / (d : ℝ)) ^ β / β) =
          ((X : ℝ) ^ β / β) * ((d : ℝ))⁻¹ := by
        rw [Real.div_rpow hX_pos.le hd_pos.le β]
        have hd_pow : (d : ℝ) ^ (-σ) / (d : ℝ) ^ β = ((d : ℝ))⁻¹ := by
          rw [← Real.rpow_sub hd_pos, show -σ - β = -1 by dsimp only [σ]; ring,
            Real.rpow_neg_one]
        calc
          (d : ℝ) ^ (-σ) * ((X : ℝ) ^ β / (d : ℝ) ^ β / β)
            = ((X : ℝ) ^ β / β) * ((d : ℝ) ^ (-σ) / (d : ℝ) ^ β) := by ring
          _ = ((X : ℝ) ^ β / β) * ((d : ℝ))⁻¹ := by rw [hd_pow]
      dsimp only [E_em]
      linear_combination χ d * hterm_eq
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  -- Bound 1: Term A (Euler-Maclaurin error)
  have hTermA_num : |∑ d ∈ Finset.Icc 1 Y, χ d * (d : ℝ) ^ (-σ) * E_em d| ≤ (1 : ℝ) / 100 :=
    em_error_sum_bound hpm hzero hq_pos hsqrt_q_ge400 hX_pos hXY_ge400
      hY_le_q32 hσ_pos hσ_lt1 hX_rpow_negσ hEM
  -- Common bound for P * Lq / Y
  have hPLq_div_Y : P * Lq / (Y : ℝ) ≤ (13 : ℝ) / 6 * (400 / 399) * (1 / 1125) := by
    have hlog_sq := log_sq_div_le hq_exp12
    have hnum : P * Lq ≤ ((13 : ℝ) / 6) * Real.sqrt (q : ℝ) * Lq ^ 2 := by
      have := mul_le_mul_of_nonneg_right hP_le hLq_pos.le
      linarith [sq Lq]
    have h1 : P * Lq / (Y : ℝ) ≤
        (((13 : ℝ) / 6) * Real.sqrt (q : ℝ) * Lq ^ 2) /
          (((399 : ℝ) / 400) * ((q : ℝ) * Real.sqrt (q : ℝ))) :=
      div_le_div₀ (by positivity) hnum (by positivity) hY_ge_q32
    have h2 : (((13 : ℝ) / 6) * Real.sqrt (q : ℝ) * Lq ^ 2) /
        (((399 : ℝ) / 400) * ((q : ℝ) * Real.sqrt (q : ℝ))) =
        (13 : ℝ) / 6 * (400 / 399) * (Lq ^ 2 / (q : ℝ)) := by
      field_simp [hq_pos.ne', hsqrt_q_pos.ne']
    rw [h2] at h1
    have h3 : (13 : ℝ) / 6 * (400 / 399) * (Lq ^ 2 / (q : ℝ)) ≤
        (13 : ℝ) / 6 * (400 / 399) * (1 / 1125) :=
      mul_le_mul_of_nonneg_left hlog_sq (by norm_num)
    exact h1.trans h3
  -- Bound 2: Term B1 (tail of L(1, χ))
  have hTermB1 : ((X : ℝ) ^ β / β) * |L - ∑ d ∈ Finset.Icc 1 Y, χ d * ((d : ℝ))⁻¹| ≤
      (12 : ℝ) / 1000 := by
    have htail := abel_tail_bound hP_nn hPV (A := Y) (f := fun n : ℕ => ((n : ℝ))⁻¹)
      (fun _ _ => by positivity)
      (fun n hn => inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ n))
      hL_lim
    have hY1_le : (((Y + 1 : ℕ) : ℝ))⁻¹ ≤ ((Y : ℝ))⁻¹ :=
      inv_anti₀ hY_pos (by exact_mod_cast Nat.le_succ Y)
    have htail' : |L - ∑ d ∈ Finset.Icc 1 Y, χ d * ((d : ℝ))⁻¹| ≤ P / (Y : ℝ) := by
      rw [div_eq_mul_inv]
      exact htail.trans (mul_le_mul_of_nonneg_left hY1_le hP_nn)
    have hpref : (X : ℝ) ^ β / β = 2 * Real.exp 1 * Lq := by
      rw [hX_rpow_β]; dsimp only [β]; field_simp [hLq_pos.ne']
    rw [hpref]
    have h1 : (2 * Real.exp 1 * Lq) * |L - ∑ d ∈ Finset.Icc 1 Y, χ d * ((d : ℝ))⁻¹| ≤
        2 * Real.exp 1 * (P * Lq / (Y : ℝ)) := by
      have := mul_le_mul_of_nonneg_left htail' (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1 * Lq)
      linarith [show 2 * Real.exp 1 * Lq * (P / (Y : ℝ)) = 2 * Real.exp 1 * (P * Lq / (Y : ℝ)) by ring]
    have he_hi : Real.exp 1 ≤ (272 : ℝ) / 100 := exp_bounds_aux.2.1
    have h2 : 2 * Real.exp 1 * (P * Lq / (Y : ℝ)) ≤
        2 * ((272 : ℝ) / 100) * ((13 : ℝ) / 6 * (400 / 399) * (1 / 1125)) :=
      mul_le_mul (by linarith) hPLq_div_Y (by positivity) (by norm_num)
    linarith
  -- Bound 3: Term B2 (second hyperbola sum S2)
  have hTermB2 : |S2| ≤ (12 : ℝ) / 1000 :=
    hyperbola_S2_bound hP_nn hPV hY_pos hLq_pos rfl hβ_pos hσ_pos hσ_lt1 h1subσ
      hX_rpow_β hY_rpow_negσ hPLq_div_Y
  -- Bound 4: Term C (tail of L(σ, χ) times |Z|)
  have hTermC : |Z| * |Lσ - ∑ d ∈ Finset.Icc 1 Y, χ d * (d : ℝ) ^ (-σ)| ≤
      (1 : ℝ) / 100 := by
    have htail := abel_tail_bound hP_nn hPV (A := Y) (f := fun n : ℕ => (n : ℝ) ^ (-σ))
      (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (fun n hn => Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast Nat.le_succ n) (by linarith))
      hLσ_lim
    have hY1_pow : ((Y + 1 : ℕ) : ℝ) ^ (-σ) ≤ (Y : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hY_pos (by exact_mod_cast Nat.le_succ Y) (by linarith)
    have htail' : |Lσ - ∑ d ∈ Finset.Icc 1 Y, χ d * (d : ℝ) ^ (-σ)| ≤
        P * (Real.exp (3 / 4 : ℝ) / (Y : ℝ)) := by
      calc
        |Lσ - ∑ d ∈ Finset.Icc 1 Y, χ d * (d : ℝ) ^ (-σ)|
          ≤ P * (Y : ℝ) ^ (-σ) := htail.trans (mul_le_mul_of_nonneg_left hY1_pow hP_nn)
        _ = P * ((Y : ℝ) ^ β / (Y : ℝ)) := by rw [hY_rpow_negσ]
        _ ≤ P * (Real.exp (3 / 4 : ℝ) / (Y : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hY_rpow_β hY_pos.le) hP_nn
    have hZ_le : |Z| ≤ 2 * Lq := by
      have : 1 / β = 2 * Lq := by dsimp only [β]; field_simp [hLq_pos.ne']
      linarith
    have h1 : |Z| * |Lσ - ∑ d ∈ Finset.Icc 1 Y, χ d * (d : ℝ) ^ (-σ)| ≤
        2 * Real.exp (3 / 4 : ℝ) * (P * Lq / (Y : ℝ)) := by
      have h := mul_le_mul hZ_le htail' (abs_nonneg _) (by positivity)
      linarith [show (2 * Lq) * (P * (Real.exp (3 / 4 : ℝ) / (Y : ℝ))) =
        2 * Real.exp (3 / 4 : ℝ) * (P * Lq / (Y : ℝ)) by ring]
    have he34 : Real.exp (3 / 4 : ℝ) ≤ (212 : ℝ) / 100 := exp_bounds_aux.2.2
    have h2 : 2 * Real.exp (3 / 4 : ℝ) * (P * Lq / (Y : ℝ)) ≤
        2 * ((212 : ℝ) / 100) * ((13 : ℝ) / 6 * (400 / 399) * (1 / 1125)) :=
      mul_le_mul (by linarith) hPLq_div_Y (by positivity) (by norm_num)
    linarith
  -- Combine all bounds to isolate (X^β / β) * L
  have hZLσ_neg : Z * Lσ < 0 := mul_neg_of_neg_of_pos hZ_neg hLσ_pos
  have hA_val : ∑ d ∈ Finset.Icc 1 Y, χ d * (d : ℝ) ^ (-σ) * E_em d ≤ (1 : ℝ) / 100 :=
    (le_abs_self _).trans hTermA_num
  have hS2_val : S2 ≤ (12 : ℝ) / 1000 := (le_abs_self _).trans hTermB2
  have hmain_eq : ((X : ℝ) ^ β / β) * L =
      S - Z * Lσ +
      ((X : ℝ) ^ β / β) * (L - ∑ d ∈ Finset.Icc 1 Y, χ d * ((d : ℝ))⁻¹) +
      Z * (Lσ - ∑ d ∈ Finset.Icc 1 Y, χ d * (d : ℝ) ^ (-σ)) -
      (∑ d ∈ Finset.Icc 1 Y, χ d * (d : ℝ) ^ (-σ) * E_em d) - S2 := by
    linarith [hS_eq, hS1_eq]
  have hB1_low : -((12 : ℝ) / 1000) ≤
      ((X : ℝ) ^ β / β) * (L - ∑ d ∈ Finset.Icc 1 Y, χ d * ((d : ℝ))⁻¹) := by
    have hle := neg_abs_le (L - ∑ d ∈ Finset.Icc 1 Y, χ d * ((d : ℝ))⁻¹)
    have h := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (X : ℝ) ^ β / β)
    linarith
  have hC_low : -((1 : ℝ) / 100) ≤
      Z * (Lσ - ∑ d ∈ Finset.Icc 1 Y, χ d * (d : ℝ) ^ (-σ)) := by
    have h1 := neg_abs_le (Z * (Lσ - ∑ d ∈ Finset.Icc 1 Y, χ d * (d : ℝ) ^ (-σ)))
    rw [abs_mul] at h1
    linarith
  have hmain_lb : (141 : ℝ) / 100 < ((X : ℝ) ^ β / β) * L := by
    linarith [hS_lb, hZLσ_neg, hB1_low, hC_low, hA_val, hS2_val, hmain_eq]
  have hpref : (X : ℝ) ^ β / β = 2 * Real.exp 1 * Lq := by
    rw [hX_rpow_β]; dsimp only [β]; field_simp [hLq_pos.ne']
  rw [hpref] at hmain_lb
  have hL_gt : ((655 : ℝ) / 1000) * (1 / (Real.exp 1 * Lq)) < L := by
    have hden_pos : 0 < Real.exp 1 * Lq := mul_pos (Real.exp_pos 1) hLq_pos
    have h1 : ((131 : ℝ) / 100) < (2 * Real.exp 1 * Lq) * L := by linarith
    have h2 : (131 : ℝ) / 100 / (2 * Real.exp 1 * Lq) < L :=
      (div_lt_iff₀ (by positivity : 0 < 2 * Real.exp 1 * Lq)).mpr (by linarith)
    have h3 : ((655 : ℝ) / 1000) * (1 / (Real.exp 1 * Lq)) =
        (131 : ℝ) / 100 / (2 * Real.exp 1 * Lq) := by ring
    linarith
  have heps_le := eps_rpow_le_inv_e_log hε0 hq_expeps hq_gt1
  have hfinal_le : ((655 : ℝ) / 1000) * (ε * (q : ℝ) ^ (-ε)) ≤
      ((655 : ℝ) / 1000) * (1 / (Real.exp 1 * Lq)) :=
    mul_le_mul_of_nonneg_left heps_le (by norm_num)
  linarith

end

end Conjectures.Goldbach.Tatuzawa1951EffectiveSiegelExceptionAux

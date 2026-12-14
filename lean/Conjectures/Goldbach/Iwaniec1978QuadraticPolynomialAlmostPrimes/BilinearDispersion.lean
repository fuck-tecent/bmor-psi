import Mathlib
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.QuadArith
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.QuadForms
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.LinearFraction

/-!
# Bilinear Dispersion Estimate for Quadratic Congruences

Using completely finite discrete `K`-fold box smoothing (`discreteBoxAvg`) and finite
orthogonality modulo `d = m * n`, Cauchy–Schwarz over `(m, B_{m'})`, the bounded `SL₂(ℤ)`
parameterization (`QuadForms`), and 1D composite/punctured Kloosterman bounds
(`LinearFraction`), we prove the power-saving bilinear dispersion estimate at level
`M = X^{0.998}`, `N = X^{0.082}` (`M N = X^{1.080}`):

`|∑_{m ≤ M, n ≤ N, (m,n)=1} α_m β_n R_g(X; m n)| ≤ C * X^{0.9997}`

whenever `α, β` are bounded by `1`, supported on squarefree integers coprime to `g.badMod`,
and every prime factor of `n` satisfies `p ≥ X^{1/4000}`.
-/

noncomputable section

open Finset Complex Real
open scoped BigOperators Classical

namespace Iwaniec1978

/-- Congruence count `A_g(X; d) = #{1 ≤ k ≤ X : d ∣ g(k)}`. -/
def quadCount (g : QuadPoly) (X d : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter (fun k : ℕ => (d : ℤ) ∣ g.eval (k : ℤ))).card

/-- Congruence remainder `R_g(X; d) = A_g(X; d) - X * ρ_g(d) / d`. -/
def quadRem (g : QuadPoly) (X d : ℕ) : ℝ :=
  (quadCount g X d : ℝ) - (X : ℝ) * (g.rho d : ℝ) / (d : ℝ)

/-- Exact root decomposition of `quadCount g X d`. -/
lemma quadCount_eq_sum_roots (g : QuadPoly) (X : ℕ) {d : ℕ} (hd : 0 < d) :
    (quadCount g X d : ℝ) =
      ∑ ν ∈ g.rootSet d,
        (((Finset.Icc 1 X).filter (fun k : ℕ => k % d = ν)).card : ℝ) := by
  unfold quadCount
  have hpart : (Finset.Icc 1 X).filter (fun k : ℕ => (d : ℤ) ∣ g.eval (k : ℤ)) =
      (g.rootSet d).biUnion (fun ν => (Finset.Icc 1 X).filter (fun k : ℕ => k % d = ν)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_biUnion, g.mem_rootSet_iff]
    constructor
    · rintro ⟨hk, hdvd⟩
      refine ⟨k % d, ⟨Nat.mod_lt k hd, ?_⟩, hk, rfl⟩
      have hZ : (((k % d : ℕ) : ℤ) : ZMod d) = ((k : ℤ) : ZMod d) := by
        push_cast; rfl
      have hev := g.eval_mod_eq hZ
      have hz : (g.eval (k : ℤ) : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hdvd
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp (hev.trans hz)
    · rintro ⟨ν, ⟨hν_lt, hν_dvd⟩, hk, hkmod⟩
      refine ⟨hk, ?_⟩
      have hZ : ((k : ℤ) : ZMod d) = ((ν : ℤ) : ZMod d) := by
        push_cast
        refine (ZMod.natCast_eq_natCast_iff k ν d).mpr ?_
        rw [Nat.ModEq, hkmod, Nat.mod_eq_of_lt hν_lt]
      have hev := g.eval_mod_eq hZ
      have hz : (g.eval (ν : ℤ) : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hν_dvd
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp (hev.trans hz)
  rw [hpart, Finset.card_biUnion]
  · push_cast; rfl
  · intro ν₁ _ ν₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro k h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Elementary trivial bound: `|quadRem g X d| ≤ g.rho d` for every `d ≥ 1`. -/
lemma abs_quadRem_le_rho (g : QuadPoly) (X : ℕ) {d : ℕ} (hd : 0 < d) :
    |quadRem g X d| ≤ (g.rho d : ℝ) := by
  unfold quadRem QuadPoly.rho
  rw [quadCount_eq_sum_roots g X hd]
  have hmain : (X : ℝ) * ((g.rootSet d).card : ℝ) / (d : ℝ) =
      ∑ _ν ∈ g.rootSet d, (X : ℝ) / (d : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hmain, ← Finset.sum_sub_distrib]
  calc |∑ ν ∈ g.rootSet d, ((((Finset.Icc 1 X).filter (fun k : ℕ => k % d = ν)).card : ℝ) - (X : ℝ) / (d : ℝ))|
      ≤ ∑ ν ∈ g.rootSet d, |((((Finset.Icc 1 X).filter (fun k : ℕ => k % d = ν)).card : ℝ) - (X : ℝ) / (d : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ν ∈ g.rootSet d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun ν hν => ?_
        have hν_lt : ν < d := (g.mem_rootSet_iff.mp hν).1
        let q := X / d
        let r := X % d
        have hX_eq : X = d * q + r := (Nat.div_add_mod X d).symm
        have hr_lt : r < d := Nat.mod_lt X hd
        have hcard_eq : ((Finset.Icc 1 X).filter (fun k : ℕ => k % d = ν)).card =
            if ν = 0 then q else q + (if ν ≤ r then 1 else 0) := by
          by_cases hν0 : ν = 0
          · subst hν0
            simp only [ite_true]
            have hbij : ((Finset.Icc 1 X).filter (fun k : ℕ => k % d = 0)).card = (Finset.Icc 1 q).card := by
              refine Finset.card_bij (fun k _ => k / d) ?_ ?_ ?_
              · intro k hk
                rw [Finset.mem_filter, Finset.mem_Icc] at hk
                rw [Finset.mem_Icc]
                have hkd : d * (k / d) = k := by
                  have := Nat.div_add_mod k d; omega
                have hk1 : 1 ≤ k := hk.1.1
                constructor
                · by_contra h0
                  have h0' : k / d = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
                  rw [h0', mul_zero] at hkd; omega
                · exact Nat.div_le_div_right hk.1.2
              · intro k₁ hk₁ k₂ hk₂ heq
                have h1 := (Finset.mem_filter.mp hk₁).2
                have h2 := (Finset.mem_filter.mp hk₂).2
                have hd1 := Nat.div_add_mod k₁ d
                have hd2 := Nat.div_add_mod k₂ d
                rw [heq] at hd1; linarith
              · intro j hj
                rw [Finset.mem_Icc] at hj
                refine ⟨d * j, ?_, Nat.mul_div_cancel_left j hd⟩
                rw [Finset.mem_filter, Finset.mem_Icc]
                refine ⟨⟨by nlinarith, by nlinarith⟩, Nat.mul_mod_right d j⟩
            rw [hbij, Nat.card_Icc]; simp
          · simp only [hν0, ite_false]
            by_cases hq0 : q = 0 ∧ ¬(ν ≤ r)
            · simp only [hq0.2, ite_false, hq0.1, add_zero]
              have hemp : (Finset.Icc 1 X).filter (fun k : ℕ => k % d = ν) = ∅ := by
                ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
                rintro ⟨⟨_, hkX⟩, hkmod⟩
                have : X = r := by rw [hX_eq, hq0.1]; omega
                have hkd : k < d := by omega
                rw [Nat.mod_eq_of_lt hkd] at hkmod
                omega
              rw [hemp, Finset.card_empty]
            · have hcard : ((Finset.Icc 1 X).filter (fun k : ℕ => k % d = ν)).card =
                  (Finset.range (q + if ν ≤ r then 1 else 0)).card := by
                refine Finset.card_bij (fun k _ => k / d) ?_ ?_ ?_
                · intro k hk
                  rw [Finset.mem_filter, Finset.mem_Icc] at hk
                  rw [Finset.mem_range]
                  have hkd := Nat.div_add_mod k d
                  split_ifs with hνr
                  · have : k / d ≤ q := Nat.div_le_div_right hk.1.2
                    omega
                  · by_contra hge
                    have hge' : q ≤ k / d := by omega
                    have hle' : k / d ≤ q := Nat.div_le_div_right hk.1.2
                    have heq : k / d = q := by omega
                    rw [heq, hk.2] at hkd
                    linarith
                · intro k₁ hk₁ k₂ hk₂ heq
                  have h1 := (Finset.mem_filter.mp hk₁).2
                  have h2 := (Finset.mem_filter.mp hk₂).2
                  have hd1 := Nat.div_add_mod k₁ d
                  have hd2 := Nat.div_add_mod k₂ d
                  rw [heq] at hd1; linarith
                · intro j hj
                  rw [Finset.mem_range] at hj
                  refine ⟨d * j + ν, ?_, ?_⟩
                  · rw [Finset.mem_filter, Finset.mem_Icc]
                    refine ⟨⟨by omega, ?_⟩, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hν_lt]⟩
                    split_ifs at hj with hνr
                    · by_cases hjq : j = q
                      · subst hjq; omega
                      · have : j + 1 ≤ q := by omega
                        have : d * (j + 1) ≤ d * q := Nat.mul_le_mul_left d this
                        nlinarith
                    · have : j + 1 ≤ q := by omega
                      have : d * (j + 1) ≤ d * q := Nat.mul_le_mul_left d this
                      nlinarith
                  · rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hν_lt, add_zero]
              rw [hcard, Finset.card_range]
        rw [hcard_eq]
        have hXR : (X : ℝ) / (d : ℝ) = (q : ℝ) + (r : ℝ) / (d : ℝ) := by
          have hdR : (d : ℝ) ≠ 0 := by positivity
          have : (X : ℝ) = (d : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hX_eq
          rw [this]; field_simp
        have hr0 : (0 : ℝ) ≤ (r : ℝ) / (d : ℝ) := by positivity
        have hr1 : (r : ℝ) / (d : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr_lt.le)
        rw [hXR, abs_le]
        split_ifs <;> push_cast <;> constructor <;> linarith
    _ = ((g.rootSet d).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- One step of symmetric discrete box averaging of width `L`:
`(discreteBoxAvg L f)(n) = (1 / (2 L + 1)) * ∑_{j ∈ [-L, L]} f(n + j)`. -/
def discreteBoxAvg (L : ℕ) (f : ℤ → ℝ) (n : ℤ) : ℝ :=
  (1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), f (n + j)

/-- `K`-fold iterated discrete box average of `f`. -/
def discreteBoxSmooth (K L : ℕ) (f : ℤ → ℝ) : ℤ → ℝ :=
  (discreteBoxAvg L)^[K] f

lemma discreteBoxAvg_nonneg (L : ℕ) {f : ℤ → ℝ} (hf : ∀ n, 0 ≤ f n) (n : ℤ) :
    0 ≤ discreteBoxAvg L f n := by
  unfold discreteBoxAvg
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hf (n + j))

lemma discreteBoxSmooth_nonneg (K L : ℕ) {f : ℤ → ℝ} (hf : ∀ n, 0 ≤ f n) (n : ℤ) :
    0 ≤ discreteBoxSmooth K L f n := by
  unfold discreteBoxSmooth
  induction K generalizing f with
  | zero => exact hf n
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (discreteBoxAvg_nonneg L hf)

lemma discreteBoxAvg_mono (L : ℕ) {f₁ f₂ : ℤ → ℝ} (h : ∀ n, f₁ n ≤ f₂ n) (n : ℤ) :
    discreteBoxAvg L f₁ n ≤ discreteBoxAvg L f₂ n := by
  unfold discreteBoxAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h (n + j)) (by positivity)

lemma discreteBoxSmooth_mono (K L : ℕ) {f₁ f₂ : ℤ → ℝ} (h : ∀ n, f₁ n ≤ f₂ n) (n : ℤ) :
    discreteBoxSmooth K L f₁ n ≤ discreteBoxSmooth K L f₂ n := by
  unfold discreteBoxSmooth
  induction K generalizing f₁ f₂ with
  | zero => exact h n
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (discreteBoxAvg_mono L h)

lemma discreteBoxAvg_eq_const_of_const_on (L : ℕ) {f : ℤ → ℝ} {c : ℝ} {n : ℤ}
    (h : ∀ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), f (n + j) = c) :
    discreteBoxAvg L f n = c := by
  unfold discreteBoxAvg
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
    rw [Int.card_Icc]; omega
  rw [hcard]
  have hne : ((2 * L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Support expansion under `K`-fold box smoothing: if `f` vanishes outside `[A, B]`, then
`discreteBoxSmooth K L f` vanishes outside `[A - K L, B + K L]`. -/
lemma discreteBoxSmooth_eq_zero_of_outside (K L : ℕ) {f : ℤ → ℝ} {A B : ℤ}
    (hsupp : ∀ n : ℤ, n < A ∨ B < n → f n = 0) :
    ∀ n : ℤ, n < A - (K : ℤ) * (L : ℤ) ∨ B + (K : ℤ) * (L : ℤ) < n →
      discreteBoxSmooth K L f n = 0 := by
  unfold discreteBoxSmooth
  induction K generalizing f A B with
  | zero =>
    intro n hn; simp only [Function.iterate_zero, id_eq]; apply hsupp; push_cast at hn; omega
  | succ k ih =>
    intro n hn
    rw [Function.iterate_succ_apply]
    have hstep : ∀ m : ℤ, m < A - (L : ℤ) ∨ B + (L : ℤ) < m → discreteBoxAvg L f m = 0 := by
      intro m hm
      exact discreteBoxAvg_eq_const_of_const_on L fun j hj => by
        rw [Finset.mem_Icc] at hj
        exact hsupp (m + j) (by omega)
    apply ih hstep
    push_cast at hn ⊢
    rcases hn with h1 | h2
    · left; nlinarith
    · right; nlinarith

/-- Constant-value preservation under `K`-fold box smoothing: if `f = c` on `[A, B]`, then
`discreteBoxSmooth K L f = c` on `[A + K L, B - K L]`. -/
lemma discreteBoxSmooth_eq_const_of_inside (K L : ℕ) {f : ℤ → ℝ} {c : ℝ} {A B : ℤ}
    (hconst : ∀ n : ℤ, A ≤ n → n ≤ B → f n = c) :
    ∀ n : ℤ, A + (K : ℤ) * (L : ℤ) ≤ n → n ≤ B - (K : ℤ) * (L : ℤ) →
      discreteBoxSmooth K L f n = c := by
  unfold discreteBoxSmooth
  induction K generalizing f A B with
  | zero =>
    intro n h1 h2; simp only [Function.iterate_zero, id_eq]
    push_cast at h1 h2; exact hconst n (by omega) (by omega)
  | succ k ih =>
    intro n h1 h2
    rw [Function.iterate_succ_apply]
    have hstep : ∀ m : ℤ, A + (L : ℤ) ≤ m → m ≤ B - (L : ℤ) → discreteBoxAvg L f m = c := by
      intro m hm1 hm2
      exact discreteBoxAvg_eq_const_of_const_on L fun j hj => by
        rw [Finset.mem_Icc] at hj
        exact hconst (m + j) (by omega) (by omega)
    apply ih hstep
    · push_cast at h1 ⊢; nlinarith
    · push_cast at h2 ⊢; nlinarith

/-- Exact finite discrete Fourier transform of `discreteBoxAvg L f`:
if `f` vanishes outside `[A, B]`, then for any `θ : ℝ` and any `[A', B']` containing `[A - L, B + L]`,
`∑_{n ∈ [A', B']} (discreteBoxAvg L f n) e(-n θ) = ((1/(2L+1)) ∑_{j=-L}^L e(j θ)) * ∑_{n ∈ [A, B]} f n e(-n θ)`. -/
lemma discreteBoxAvg_fourier (L : ℕ) (f : ℤ → ℝ) {A B A' B' : ℤ}
    (hsupp : ∀ n : ℤ, n < A ∨ B < n → f n = 0)
    (hA' : A' ≤ A - (L : ℤ)) (hB' : B + (L : ℤ) ≤ B') (θ : ℝ) :
    (∑ n ∈ Finset.Icc A' B', ((discreteBoxAvg L f n : ℝ) : ℂ) * e (-(n : ℝ) * θ)) =
      (((1 / ((2 * L + 1 : ℕ) : ℝ)) : ℂ) * ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), e ((j : ℝ) * θ)) *
        (∑ m ∈ Finset.Icc A B, (f m : ℂ) * e (-(m : ℝ) * θ)) := by
  have h1 : ∑ n ∈ Finset.Icc A' B', ((discreteBoxAvg L f n : ℝ) : ℂ) * e (-(n : ℝ) * θ) =
      ((1 / ((2 * L + 1 : ℕ) : ℝ)) : ℂ) *
        ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
          ∑ n ∈ Finset.Icc A' B', (f (n + j) : ℂ) * e (-(n : ℝ) * θ) := by
    calc ∑ n ∈ Finset.Icc A' B', ((discreteBoxAvg L f n : ℝ) : ℂ) * e (-(n : ℝ) * θ)
        = ∑ n ∈ Finset.Icc A' B', ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
            ((1 / ((2 * L + 1 : ℕ) : ℝ)) : ℂ) * ((f (n + j) : ℂ) * e (-(n : ℝ) * θ)) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          unfold discreteBoxAvg
          push_cast
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ∑ n ∈ Finset.Icc A' B',
            ((1 / ((2 * L + 1 : ℕ) : ℝ)) : ℂ) * ((f (n + j) : ℂ) * e (-(n : ℝ) * θ)) :=
          Finset.sum_comm
      _ = ((1 / ((2 * L + 1 : ℕ) : ℝ)) : ℂ) *
            ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
              ∑ n ∈ Finset.Icc A' B', (f (n + j) : ℂ) * e (-(n : ℝ) * θ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  rw [h1]
  have hinner : ∀ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      ∑ n ∈ Finset.Icc A' B', (f (n + j) : ℂ) * e (-(n : ℝ) * θ) =
        e ((j : ℝ) * θ) * ∑ m ∈ Finset.Icc A B, (f m : ℂ) * e (-(m : ℝ) * θ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mul_sum]
    have hshift : ∑ n ∈ Finset.Icc A' B', (f (n + j) : ℂ) * e (-(n : ℝ) * θ) =
        ∑ m ∈ Finset.Icc (A' + j) (B' + j), (f m : ℂ) * e (-((m - j : ℤ) : ℝ) * θ) := by
      refine Finset.sum_bij (fun n _ => n + j) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
      · intro n₁ _ n₂ _ heq; omega
      · intro m hm; rw [Finset.mem_Icc] at hm
        exact ⟨m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n _; congr 2; push_cast; ring
    rw [hshift]
    have hsub : Finset.Icc A B ⊆ Finset.Icc (A' + j) (B' + j) := by
      intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m _ => ?_
      have he : e (-((m - j : ℤ) : ℝ) * θ) = e ((j : ℝ) * θ) * e (-(m : ℝ) * θ) := by
        rw [← e_add]; congr 1; push_cast; ring
      rw [he]; ring
    · intro m _ hnot
      have hout : m < A ∨ B < m := by
        rw [Finset.mem_Icc] at hnot; omega
      rw [hsupp m hout, Complex.ofReal_zero, zero_mul]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  ring

/-- `K`-fold iterated discrete Fourier transform formula for `discreteBoxSmooth K L f`. -/
lemma discreteBoxSmooth_fourier (K L : ℕ) (f : ℤ → ℝ) {A B A' B' : ℤ}
    (hsupp : ∀ n : ℤ, n < A ∨ B < n → f n = 0)
    (hA' : A' ≤ A - (K : ℤ) * (L : ℤ)) (hB' : B + (K : ℤ) * (L : ℤ) ≤ B') (θ : ℝ) :
    (∑ n ∈ Finset.Icc A' B', ((discreteBoxSmooth K L f n : ℝ) : ℂ) * e (-(n : ℝ) * θ)) =
      ((((1 / ((2 * L + 1 : ℕ) : ℝ)) : ℂ) *
          ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), e ((j : ℝ) * θ)) ^ K) *
        (∑ m ∈ Finset.Icc A B, (f m : ℂ) * e (-(m : ℝ) * θ)) := by
  induction K generalizing A' B' with
  | zero =>
    simp only [discreteBoxSmooth, Function.iterate_zero, id_eq, pow_zero, one_mul]
    have hsub : Finset.Icc A B ⊆ Finset.Icc A' B' := by
      intro m hm; rw [Finset.mem_Icc] at hm ⊢; push_cast at hA' hB'; omega
    rw [Finset.sum_subset hsub]
    intro m _ hnot
    have hout : m < A ∨ B < m := by rw [Finset.mem_Icc] at hnot; omega
    rw [hsupp m hout, Complex.ofReal_zero, zero_mul]
  | succ k ih =>
    have hstep_eq : discreteBoxSmooth (k + 1) L f = discreteBoxAvg L (discreteBoxSmooth k L f) := by
      ext n; unfold discreteBoxSmooth; rw [Function.iterate_succ_apply']
    rw [hstep_eq]
    have hsupp_k : ∀ n : ℤ, n < A - (k : ℤ) * (L : ℤ) ∨ B + (k : ℤ) * (L : ℤ) < n →
        discreteBoxSmooth k L f n = 0 :=
      discreteBoxSmooth_eq_zero_of_outside k L hsupp
    have hA1 : A' ≤ (A - (k : ℤ) * (L : ℤ)) - (L : ℤ) := by push_cast at hA'; nlinarith
    have hB1 : (B + (k : ℤ) * (L : ℤ)) + (L : ℤ) ≤ B' := by push_cast at hB'; nlinarith
    rw [discreteBoxAvg_fourier L (discreteBoxSmooth k L f) hsupp_k hA1 hB1 θ]
    rw [ih le_rfl le_rfl]
    rw [pow_succ']
    ring

/-- Finite orthogonality identity modulo `d ≥ 1` on any integer interval `[A', B']`:
`∑_{n ∈ [A', B'], n ≡ ν [ZMOD d]} φ(n) = (1/d) ∑_{h ∈ range d} (∑_{n ∈ [A', B']} φ(n) e(-h n / d)) e(h ν / d)`. -/
lemma finite_orthogonality_mod (φ : ℤ → ℂ) (A' B' : ℤ) {d : ℕ} (hd : 0 < d) (ν : ℕ) :
    (∑ n ∈ (Finset.Icc A' B').filter (fun n : ℤ => n ≡ (ν : ℤ) [ZMOD (d : ℤ)]), φ n) =
      (1 / (d : ℂ)) * ∑ h ∈ Finset.range d,
        (∑ n ∈ Finset.Icc A' B', φ n * e (-((h : ℝ) * (n : ℝ)) / (d : ℝ))) *
          e (((h : ℝ) * (ν : ℝ)) / (d : ℝ)) := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hswap :
      ∑ h ∈ Finset.range d,
        (∑ n ∈ Finset.Icc A' B', φ n * e (-((h : ℝ) * (n : ℝ)) / (d : ℝ))) *
          e (((h : ℝ) * (ν : ℝ)) / (d : ℝ)) =
      ∑ n ∈ Finset.Icc A' B', φ n *
        ∑ h ∈ Finset.range d, e (((h : ℝ) * (((ν : ℤ) - n : ℤ) : ℝ)) / (d : ℝ)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_assoc, ← e_add]
    congr 2; push_cast; ring
  rw [hswap]
  have hinner : ∀ n : ℤ,
      ∑ h ∈ Finset.range d, e (((h : ℝ) * (((ν : ℤ) - n : ℤ) : ℝ)) / (d : ℝ)) =
        if n ≡ (ν : ℤ) [ZMOD (d : ℤ)] then (d : ℂ) else 0 := by
    intro n
    split_ifs with hcong
    · have hzero : ((ν : ℤ) - n) ≡ 0 [ZMOD (d : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (Int.modEq_iff_dvd.mp hcong)
      have hterm : ∀ h ∈ Finset.range d,
          e (((h : ℝ) * (((ν : ℤ) - n : ℤ) : ℝ)) / (d : ℝ)) = 1 := by
        intro h _
        have hm : (h : ℤ) * ((ν : ℤ) - n) ≡ 0 [ZMOD (d : ℤ)] := by simpa using hzero.mul_left (h : ℤ)
        have heq := e_div_eq_of_modEq hd hm
        simpa [e_zero] using heq
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · let z : ℂ := e ((((ν : ℤ) - n : ℤ) : ℝ) / (d : ℝ))
      have hz_pow : ∀ h : ℕ, e (((h : ℝ) * (((ν : ℤ) - n : ℤ) : ℝ)) / (d : ℝ)) = z ^ h := by
        intro h; unfold z e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      simp_rw [hz_pow]
      have hz_ne : z ≠ 1 := by
        intro h1
        unfold z e at h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨m, hm⟩
        have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
        have hmC : (((((ν : ℤ) - n : ℤ) : ℝ) / (d : ℝ) : ℝ) : ℂ) = (m : ℂ) := by
          apply mul_left_cancel₀ h2pi; linear_combination hm
        have hmR : (((ν : ℤ) - n : ℤ) : ℝ) / (d : ℝ) = (m : ℝ) := by exact_mod_cast hmC
        have hdR : (d : ℝ) ≠ 0 := by positivity
        have hdvd : (d : ℤ) ∣ (ν : ℤ) - n := ⟨m, by
          have : (((ν : ℤ) - n : ℤ) : ℝ) = (d : ℝ) * (m : ℝ) := by field_simp at hmR; linarith
          exact_mod_cast this⟩
        exact hcong (Int.modEq_iff_dvd.mpr hdvd)
      rw [geom_sum_eq hz_ne d]
      have hzd : z ^ d = 1 := by
        rw [← hz_pow d]
        have hdR : (d : ℝ) ≠ 0 := by positivity
        have : ((d : ℝ) * (((ν : ℤ) - n : ℤ) : ℝ)) / (d : ℝ) = (((ν : ℤ) - n : ℤ) : ℝ) := by field_simp
        rw [this, e_int]
      rw [hzd, sub_self, zero_div]
  simp_rw [hinner]
  have hfilt : ∑ n ∈ Finset.Icc A' B', φ n * (if n ≡ (ν : ℤ) [ZMOD (d : ℤ)] then (d : ℂ) else 0) =
      (d : ℂ) * ∑ n ∈ (Finset.Icc A' B').filter (fun n : ℤ => n ≡ (ν : ℤ) [ZMOD (d : ℤ)]), φ n := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  rw [hfilt]
  field_simp

/-- Elementary divisor bound: for every `ε > 0`, `∃ C > 0`, `∀ n ≥ 1`, `d(n) ≤ C * n^ε`. -/
theorem divisors_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let P₀ : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ + 2
  let B : ℝ := max 1 (2 / (ε * Real.log 2))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB2 : 2 / (ε * Real.log 2) ≤ B := le_max_right _ _
  have hB_pos : 0 < B := by linarith
  -- Prime-power bound: for every prime p and k ≥ 1:
  -- if p ≥ P₀ then k + 1 ≤ (p^k)^ε; otherwise k + 1 ≤ B * (p^k)^ε
  have hpp_ge : ∀ p k : ℕ, p.Prime → P₀ ≤ p → 1 ≤ k → ((k + 1 : ℕ) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ ε := by
    intro p k hp hpP hk
    have hpR : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
      have h1 : (2 : ℝ) ^ (1 / ε) ≤ (⌈(2 : ℝ) ^ (1 / ε)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(2 : ℝ) ^ (1 / ε)⌉₊ : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (by dsimp only [P₀] at hpP; omega : ⌈(2 : ℝ) ^ (1 / ε)⌉₊ ≤ p)
      exact h1.trans h2
    have h2le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      have h1 := Real.rpow_le_rpow (by positivity) hpR hε.le
      rw [← Real.rpow_mul (by norm_num)] at h1
      have hinv : (1 / ε) * ε = 1 := by field_simp
      rw [hinv, Real.rpow_one] at h1
      exact h1
    have hk_le_2k : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      have : k + 1 ≤ 2 ^ k := by
        induction k with
        | zero => norm_num
        | succ m ih =>
          rw [pow_succ]; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
      exact_mod_cast this
    calc ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := hk_le_2k
      _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) h2le k
      _ = ((p ^ k : ℕ) : ℝ) ^ ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_pow,
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  have hpp_lt : ∀ p k : ℕ, p.Prime → 1 ≤ k → ((k + 1 : ℕ) : ℝ) ≤ B * ((p ^ k : ℕ) : ℝ) ^ ε := by
    intro p k hp hk
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have h2k : (2 : ℝ) ^ ((k : ℝ) * ε) ≤ ((p ^ k : ℕ) : ℝ) ^ ε := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
    have hexp : (k : ℝ) * ε * Real.log 2 ≤ (2 : ℝ) ^ ((k : ℝ) * ε) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have h1 := Real.add_one_le_exp (Real.log 2 * ((k : ℝ) * ε))
      linarith
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast; linarith
    have hstep : 2 * (k : ℝ) ≤ B * ((k : ℝ) * ε * Real.log 2) := by
      have hmul := mul_le_mul_of_nonneg_right hB2 (by positivity : 0 ≤ (k : ℝ) * ε * Real.log 2)
      have hcancel : 2 / (ε * Real.log 2) * ((k : ℝ) * ε * Real.log 2) = 2 * (k : ℝ) := by field_simp
      linarith
    calc ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := hk1
      _ ≤ B * ((k : ℝ) * ε * Real.log 2) := hstep
      _ ≤ B * ((2 : ℝ) ^ ((k : ℝ) * ε)) := mul_le_mul_of_nonneg_left hexp hB_pos.le
      _ ≤ B * ((p ^ k : ℕ) : ℝ) ^ ε := mul_le_mul_of_nonneg_left h2k hB_pos.le
  -- Strong induction with exact small-prime count exponent
  have hmain : ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ B ^ (n.primeFactors.filter (· < P₀)).card * (n : ℝ) ^ ε := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1; simp
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
      let k := n.factorization p
      have hk1 : 1 ≤ k := by
        have hmem : p ∈ n.factorization.support := by
          rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
        have hne : k ≠ 0 := Finsupp.mem_support_iff.mp hmem
        omega
      let m := n / p ^ k
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hn_eq : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hm0' : m = 0 := Nat.lt_one_iff.mp (not_le.mp hm0)
        rw [hm0', mul_zero] at hn_eq; omega
      have hcop : Nat.Coprime (p ^ k) m := by
        refine (Nat.coprime_pow_left_iff (by omega) p m).mpr (hp.coprime_iff_not_dvd.mpr fun hpm => ?_)
        have hpk1 : p ^ (k + 1) ∣ n := by
          rcases hpm with ⟨t, ht⟩
          exact ⟨t, by rw [hn_eq, ht, pow_succ]; ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hpk1
        dsimp only [k] at hle; omega
      have hm_lt : m < n := by
        have hpk2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        nlinarith
      have hih := ih m hm_lt hm_pos
      have hdiv_eq : n.divisors.card = (k + 1) * m.divisors.card := by
        rw [hn_eq, hcop.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product,
          Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [hn_eq, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) (by omega),
          Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.singleton_union]
      have hp_not_m : p ∉ m.primeFactors := by
        intro hmem
        have hpm := Nat.dvd_of_mem_primeFactors hmem
        have h1 := (Nat.coprime_pow_left_iff (by omega) p m).mp hcop
        exact hp.not_dvd_one (h1.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpm)
      have hrpow_mul : ((n : ℕ) : ℝ) ^ ε = ((p ^ k : ℕ) : ℝ) ^ ε * (m : ℝ) ^ ε := by
        rw [hn_eq, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      rw [hdiv_eq, Nat.cast_mul, hrpow_mul]
      by_cases hpP : p < P₀
      · have hfilt : (n.primeFactors.filter (· < P₀)).card = (m.primeFactors.filter (· < P₀)).card + 1 := by
          rw [hpf_eq, Finset.filter_insert, if_pos hpP, Finset.card_insert_of_notMem]
          intro hmem; exact hp_not_m (Finset.mem_filter.mp hmem).1
        rw [hfilt, pow_succ']
        have h1 := hpp_lt p k hp hk1
        calc ((k + 1 : ℕ) : ℝ) * (m.divisors.card : ℝ)
            ≤ (B * ((p ^ k : ℕ) : ℝ) ^ ε) * (B ^ (m.primeFactors.filter (· < P₀)).card * (m : ℝ) ^ ε) :=
              mul_le_mul h1 hih (Nat.cast_nonneg _) (mul_nonneg hB_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          _ = B * B ^ (m.primeFactors.filter (· < P₀)).card * (((p ^ k : ℕ) : ℝ) ^ ε * (m : ℝ) ^ ε) := by ring
      · have hfilt : (n.primeFactors.filter (· < P₀)).card = (m.primeFactors.filter (· < P₀)).card := by
          rw [hpf_eq, Finset.filter_insert, if_neg hpP]
        rw [hfilt]
        have h1 := hpp_ge p k hp (not_lt.mp hpP) hk1
        calc ((k + 1 : ℕ) : ℝ) * (m.divisors.card : ℝ)
            ≤ ((p ^ k : ℕ) : ℝ) ^ ε * (B ^ (m.primeFactors.filter (· < P₀)).card * (m : ℝ) ^ ε) :=
              mul_le_mul h1 hih (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ = B ^ (m.primeFactors.filter (· < P₀)).card * (((p ^ k : ℕ) : ℝ) ^ ε * (m : ℝ) ^ ε) := by ring
  refine ⟨B ^ P₀, by positivity, fun n hn => (hmain n hn).trans ?_⟩
  have hcard : (n.primeFactors.filter (· < P₀)).card ≤ P₀ := by
    have hsub : n.primeFactors.filter (· < P₀) ⊆ Finset.range P₀ := by
      intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hsub).trans (by simp)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 hcard) (by positivity)

/-- Bound on `ω(n)` when every prime factor of `n` is `≥ P_min > 1`. -/
lemma primeFactors_card_le_of_min_prime {n : ℕ} (hn : 1 ≤ n) {P_min : ℝ} (hP : 1 < P_min)
    (hmin : ∀ p ∈ n.primeFactors, P_min ≤ (p : ℝ)) :
    (n.primeFactors.card : ℝ) * Real.log P_min ≤ Real.log (n : ℝ) := by
  have hprod_le : P_min ^ n.primeFactors.card ≤ (n : ℝ) := by
    have h1 : P_min ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, P_min := by simp
    have h2 : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
    have h3 : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ (n : ℝ) := by
      have hnat : (∏ p ∈ n.primeFactors, p) ≤ n := Nat.le_of_dvd (by omega) h2
      have hcast : ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_prod] using hcast
    have hprod_ge : P_min ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, (p : ℝ) := by
      have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, P_min ≤ (p : ℝ)) → P_min ^ s.card ≤ ∏ p ∈ s, (p : ℝ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hmin'
          rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
          have ha_le : P_min ≤ (a : ℝ) := hmin' a (Finset.mem_insert_self a s)
          have hs_le : P_min ^ s.card ≤ ∏ p ∈ s, (p : ℝ) :=
            ih fun p hp => hmin' p (Finset.mem_insert_of_mem hp)
          exact mul_le_mul ha_le hs_le (pow_nonneg (by linarith) _) (by linarith)
      exact hgen n.primeFactors hmin
    exact hprod_ge.trans h3
  have hlog := Real.log_le_log (pow_pos (by linarith) _) hprod_le
  rwa [Real.log_pow] at hlog

/-- Bound on the number of `M`-smooth integers in `[1, S]` when `1 ≤ M` and `S < p ^ (E + 1)` for every `p ∣ M`. -/
lemma smooth_count_le_pow {S M E : ℕ} (hM : 1 ≤ M) (hS : ∀ p ∈ M.primeFactors, S < p ^ (E + 1)) :
    ((Finset.Icc 1 S).filter (fun a => ∀ p, p.Prime → p ∣ a → p ∣ M)).card ≤
      (E + 1) ^ M.primeFactors.card := by
  let T := (Finset.Icc 1 S).filter (fun a => ∀ p, p.Prime → p ∣ a → p ∣ M)
  let f : T → (M.primeFactors → Fin (E + 1)) := fun a p =>
    ⟨a.1.factorization p.1, by
      have ha1 : 1 ≤ a.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp a.2).1).1
      have haS : a.1 ≤ S := (Finset.mem_Icc.mp (Finset.mem_filter.mp a.2).1).2
      have hpow_le : p.1 ^ a.1.factorization p.1 ≤ S :=
        (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a.1 p.1)).trans haS
      have hlt : p.1 ^ a.1.factorization p.1 < p.1 ^ (E + 1) := lt_of_le_of_lt hpow_le (hS p.1 p.2)
      exact (Nat.pow_lt_pow_iff_right (Nat.prime_of_mem_primeFactors p.2).one_lt).mp hlt⟩
  have hinj : Function.Injective f := by
    intro a b hab
    ext
    have ha1 : 1 ≤ a.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp a.2).1).1
    have hb1 : 1 ≤ b.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp b.2).1).1
    have hfac_eq : a.1.factorization = b.1.factorization := by
      ext p
      by_cases hpM : p ∈ M.primeFactors
      · have := congrArg (fun g => (g ⟨p, hpM⟩).val) hab
        exact this
      · have hzero : ∀ c : T, c.1.factorization p = 0 := fun c => by
          by_contra hne
          have hmem : p ∈ c.1.primeFactors := by
            rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne
          have hp_pr := Nat.prime_of_mem_primeFactors hmem
          have hp_dvd_M := (Finset.mem_filter.mp c.2).2 p hp_pr (Nat.dvd_of_mem_primeFactors hmem)
          exact hpM (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd_M, by omega⟩)
        rw [hzero a, hzero b]
    exact Nat.eq_of_factorization_eq (by omega) (by omega) (fun p => congrArg (fun g => g p) hfac_eq)
  calc T.card = Fintype.card T := (Fintype.card_coe T).symm
    _ ≤ Fintype.card (M.primeFactors → Fin (E + 1)) := Fintype.card_le_of_injective f hinj
    _ = (E + 1) ^ M.primeFactors.card := by simp [Fintype.card_fun]

/-- `g.eval x ≠ 0` for all integers `x : ℤ` since `g.disc` is not a square. -/
lemma quad_eval_ne_zero (g : QuadPoly) (x : ℤ) : g.eval x ≠ 0 := by
  intro h0
  have hid : 4 * (g.a : ℤ) * g.eval x = (2 * (g.a : ℤ) * x + g.b) ^ 2 - g.disc := by
    unfold QuadPoly.eval QuadPoly.disc; ring
  rw [h0, mul_zero] at hid
  exact g.hdisc (2 * (g.a : ℤ) * x + g.b) (by unfold QuadPoly.disc at hid; linarith)

/-- `discreteBoxSmooth K L f` preserves pointwise bounds `[0, 1]`. -/
lemma discreteBoxSmooth_bounds (K L : ℕ) {f : ℤ → ℝ} (hf : ∀ n : ℤ, 0 ≤ f n ∧ f n ≤ 1) :
    ∀ n : ℤ, 0 ≤ discreteBoxSmooth K L f n ∧ discreteBoxSmooth K L f n ≤ 1 := by
  unfold discreteBoxSmooth
  induction K generalizing f with
  | zero => intro n; simpa using hf n
  | succ k ih =>
    intro n
    rw [Function.iterate_succ_apply]
    apply ih
    intro m
    unfold discreteBoxAvg
    have hcard : ((Finset.Icc (-(L : ℤ)) (L : ℤ)).card : ℝ) = ((2 * L + 1 : ℕ) : ℝ) := by
      have : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by rw [Int.card_Icc]; omega
      exact_mod_cast this
    have hpos : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ) := by positivity
    constructor
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (hf (m + j)).1)
    · have hsum : ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), f (m + j) ≤ ((2 * L + 1 : ℕ) : ℝ) := by
        calc ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), f (m + j)
            ≤ ∑ _j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 : ℝ) := Finset.sum_le_sum fun j _ => (hf (m + j)).2
          _ = ((Finset.Icc (-(L : ℤ)) (L : ℤ)).card : ℝ) := by simp
          _ = ((2 * L + 1 : ℕ) : ℝ) := hcard
      calc (1 / ((2 * L + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), f (m + j)
          ≤ (1 / ((2 * L + 1 : ℕ) : ℝ)) * ((2 * L + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := by field_simp

/-- The smoothed indicator of `[1, X]` via `K`-fold box averaging of half-width `L`. -/
def boxWeight (K L X : ℕ) : ℤ → ℝ :=
  discreteBoxSmooth K L (fun n => if 1 ≤ n ∧ n ≤ (X : ℤ) then 1 else 0)

/-- Its finite discrete Fourier transform at frequency `θ : ℝ`. -/
def boxWeightHat (K L X : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ)),
    (boxWeight K L X n : ℂ) * e (-(n : ℝ) * θ)

lemma boxWeightHat_zero (K L X : ℕ) : boxWeightHat K L X 0 = (X : ℂ) := by
  unfold boxWeightHat boxWeight
  have hsupp : ∀ n : ℤ, n < 1 ∨ (X : ℤ) < n →
      (if 1 ≤ n ∧ n ≤ (X : ℤ) then (1 : ℝ) else 0) = 0 := by
    intro n hn; split_ifs with h <;> [omega; rfl]
  have hF := discreteBoxSmooth_fourier K L (fun n => if 1 ≤ n ∧ n ≤ (X : ℤ) then (1 : ℝ) else 0)
    hsupp le_rfl le_rfl 0
  have hL : (∑ n ∈ Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ)),
      ((discreteBoxSmooth K L (fun n => if 1 ≤ n ∧ n ≤ (X : ℤ) then (1 : ℝ) else 0) n : ℝ) : ℂ) *
        e (-(n : ℝ) * 0)) =
      (∑ n ∈ Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ)),
        ((discreteBoxSmooth K L (fun n => if 1 ≤ n ∧ n ≤ (X : ℤ) then (1 : ℝ) else 0) n : ℝ) : ℂ) * 1) := by
    refine Finset.sum_congr rfl fun n _ => by simp [e_zero]
  rw [hF]
  have hcard1 : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by rw [Int.card_Icc]; omega
  have hcard2 : (Finset.Icc (1 : ℤ) (X : ℤ)).card = X := by rw [Int.card_Icc]; omega
  have hbox : ((1 / ((2 * L + 1 : ℕ) : ℝ)) : ℂ) *
      ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), e ((j : ℝ) * 0) = 1 := by
    have hpos : (2 * (L : ℂ) + 1) ≠ 0 := by
      have : ((2 * L + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * L))
      push_cast at this; exact this
    simp [e_zero, hcard1]; exact inv_mul_cancel₀ hpos
  have hind : ∑ m ∈ Finset.Icc (1 : ℤ) (X : ℤ),
      ((if 1 ≤ m ∧ m ≤ (X : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) * e (-(m : ℝ) * 0) = (X : ℂ) := by
    have hcongr : ∀ m ∈ Finset.Icc (1 : ℤ) (X : ℤ),
        ((if 1 ≤ m ∧ m ≤ (X : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) * e (-(m : ℝ) * 0) = 1 := by
      intro m hm; rw [Finset.mem_Icc] at hm; simp [hm.1, hm.2, e_zero]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard2, nsmul_eq_mul, mul_one]
  rw [hbox, one_pow, one_mul, hind]

lemma norm_boxWeightHat_le (K L X : ℕ) (θ : ℝ) : ‖boxWeightHat K L X θ‖ ≤ (X : ℝ) := by
  unfold boxWeightHat boxWeight
  have hsupp : ∀ n : ℤ, n < 1 ∨ (X : ℤ) < n →
      (if 1 ≤ n ∧ n ≤ (X : ℤ) then (1 : ℝ) else 0) = 0 := by
    intro n hn; split_ifs with h <;> [omega; rfl]
  rw [discreteBoxSmooth_fourier K L _ hsupp le_rfl le_rfl θ, norm_mul, norm_pow]
  have hcard1 : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by rw [Int.card_Icc]; omega
  have hcard2 : (Finset.Icc (1 : ℤ) (X : ℤ)).card = X := by rw [Int.card_Icc]; omega
  have h1 : ‖((1 / ((2 * L + 1 : ℕ) : ℝ)) : ℂ) *
      ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), e ((j : ℝ) * θ)‖ ≤ 1 := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_natCast]
    have hsum : ‖∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), e ((j : ℝ) * θ)‖ ≤ ((2 * L + 1 : ℕ) : ℝ) := by
      calc ‖∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), e ((j : ℝ) * θ)‖
          ≤ ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖e ((j : ℝ) * θ)‖ := norm_sum_le _ _
        _ = ((Finset.Icc (-(L : ℤ)) (L : ℤ)).card : ℝ) := by simp [norm_e]
        _ = ((2 * L + 1 : ℕ) : ℝ) := by exact_mod_cast hcard1
    have hpos : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ) := by positivity
    calc (1 / ((2 * L + 1 : ℕ) : ℝ)) * ‖∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), e ((j : ℝ) * θ)‖
        ≤ (1 / ((2 * L + 1 : ℕ) : ℝ)) * ((2 * L + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by field_simp
  have h2 : ‖∑ m ∈ Finset.Icc (1 : ℤ) (X : ℤ),
      ((if 1 ≤ m ∧ m ≤ (X : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) * e (-(m : ℝ) * θ)‖ ≤ (X : ℝ) := by
    calc ‖∑ m ∈ Finset.Icc (1 : ℤ) (X : ℤ),
          ((if 1 ≤ m ∧ m ≤ (X : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) * e (-(m : ℝ) * θ)‖
        ≤ ∑ m ∈ Finset.Icc (1 : ℤ) (X : ℤ),
            ‖((if 1 ≤ m ∧ m ≤ (X : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) * e (-(m : ℝ) * θ)‖ := norm_sum_le _ _
      _ = ((Finset.Icc (1 : ℤ) (X : ℤ)).card : ℝ) := by
          have hcongr : ∀ m ∈ Finset.Icc (1 : ℤ) (X : ℤ),
              ‖((if 1 ≤ m ∧ m ≤ (X : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) * e (-(m : ℝ) * θ)‖ = 1 := by
            intro m hm; rw [Finset.mem_Icc] at hm; simp [hm.1, hm.2, norm_e]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (X : ℝ) := by exact_mod_cast hcard2
  calc ‖((1 / ((2 * L + 1 : ℕ) : ℝ)) : ℂ) * ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), e ((j : ℝ) * θ)‖ ^ K *
        ‖∑ m ∈ Finset.Icc (1 : ℤ) (X : ℤ),
          ((if 1 ≤ m ∧ m ≤ (X : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) * e (-(m : ℝ) * θ)‖
      ≤ 1 * (X : ℝ) := mul_le_mul (pow_le_one₀ (norm_nonneg _) h1) h2 (norm_nonneg _) zero_le_one
    _ = (X : ℝ) := one_mul _

/-- Rapid Fourier decay of `boxWeightHat K L X (h / d)` for `1 ≤ h < d`. -/
lemma norm_boxWeightHat_div_le (K L X : ℕ) {d h : ℕ} (hh1 : 1 ≤ h) (hhd : h < d) :
    ‖boxWeightHat K L X ((h : ℝ) / (d : ℝ))‖ ≤
      ((d : ℝ) / (2 * ((2 * L + 1 : ℕ) : ℝ) * ((min h (d - h) : ℕ) : ℝ))) ^ K * (X : ℝ) := by
  unfold boxWeightHat boxWeight
  have hsupp : ∀ n : ℤ, n < 1 ∨ (X : ℤ) < n →
      (if 1 ≤ n ∧ n ≤ (X : ℤ) then (1 : ℝ) else 0) = 0 := by
    intro n hn; split_ifs with h <;> [omega; rfl]
  rw [discreteBoxSmooth_fourier K L _ hsupp le_rfl le_rfl ((h : ℝ) / (d : ℝ)), norm_mul, norm_pow]
  have hgeom : ‖∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), e ((j : ℝ) * ((h : ℝ) / (d : ℝ)))‖ ≤
      (d : ℝ) / (2 * ((min h (d - h) : ℕ) : ℝ)) := by
    have heq : ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), e ((j : ℝ) * ((h : ℝ) / (d : ℝ))) =
        ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), e (((h : ℝ) * (j : ℝ)) / (d : ℝ)) :=
      Finset.sum_congr rfl fun j _ => by congr 1; ring
    rw [heq]; exact norm_geom_sum_e_le hh1 hhd _ _
  have hfac : ‖((1 / ((2 * L + 1 : ℕ) : ℝ)) : ℂ) *
      ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), e ((j : ℝ) * ((h : ℝ) / (d : ℝ)))‖ ≤
      (d : ℝ) / (2 * ((2 * L + 1 : ℕ) : ℝ) * ((min h (d - h) : ℕ) : ℝ)) := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_natCast]
    have hmul := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ 1 / ((2 * L + 1 : ℕ) : ℝ))
    refine hmul.trans_eq ?_; ring
  have hcard2 : (Finset.Icc (1 : ℤ) (X : ℤ)).card = X := by rw [Int.card_Icc]; omega
  have h2 : ‖∑ m ∈ Finset.Icc (1 : ℤ) (X : ℤ),
      ((if 1 ≤ m ∧ m ≤ (X : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) * e (-(m : ℝ) * ((h : ℝ) / (d : ℝ)))‖ ≤ (X : ℝ) := by
    calc ‖∑ m ∈ Finset.Icc (1 : ℤ) (X : ℤ),
          ((if 1 ≤ m ∧ m ≤ (X : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) * e (-(m : ℝ) * ((h : ℝ) / (d : ℝ)))‖
        ≤ ∑ m ∈ Finset.Icc (1 : ℤ) (X : ℤ),
            ‖((if 1 ≤ m ∧ m ≤ (X : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) * e (-(m : ℝ) * ((h : ℝ) / (d : ℝ)))‖ :=
          norm_sum_le _ _
      _ = ((Finset.Icc (1 : ℤ) (X : ℤ)).card : ℝ) := by
          have hcongr : ∀ m ∈ Finset.Icc (1 : ℤ) (X : ℤ),
              ‖((if 1 ≤ m ∧ m ≤ (X : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) *
                e (-(m : ℝ) * ((h : ℝ) / (d : ℝ)))‖ = 1 := by
            intro m hm; rw [Finset.mem_Icc] at hm; simp [hm.1, hm.2, norm_e]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (X : ℝ) := by exact_mod_cast hcard2
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfac K) h2 (norm_nonneg _) (by positivity)

/-- Lipschitz bound on `boxWeightHat K L X`: for any `θ₁, θ₂ : ℝ`,
`‖boxWeightHat K L X θ₁ - boxWeightHat K L X θ₂‖ ≤ 2 π (X + K L) (X + 2 K L + 1) |θ₁ - θ₂|`. -/
lemma norm_boxWeightHat_sub_le (K L X : ℕ) (θ₁ θ₂ : ℝ) :
    ‖boxWeightHat K L X θ₁ - boxWeightHat K L X θ₂‖ ≤
      2 * Real.pi * ((X + K * L : ℕ) : ℝ) * ((X + 2 * K * L + 1 : ℕ) : ℝ) * |θ₁ - θ₂| := by
  unfold boxWeightHat
  rw [← Finset.sum_sub_distrib]
  have hbw := discreteBoxSmooth_bounds K L (f := fun n => if 1 ≤ n ∧ n ≤ (X : ℤ) then (1 : ℝ) else 0)
    (fun n => by split_ifs <;> norm_num)
  have hterm : ∀ n ∈ Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ)),
      ‖(boxWeight K L X n : ℂ) * e (-(n : ℝ) * θ₁) - (boxWeight K L X n : ℂ) * e (-(n : ℝ) * θ₂)‖ ≤
        2 * Real.pi * ((X + K * L : ℕ) : ℝ) * |θ₁ - θ₂| := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hwn : |boxWeight K L X n| ≤ 1 := by
      unfold boxWeight
      have := hbw n; rw [abs_of_nonneg this.1]; exact this.2
    have hnabs : |(n : ℝ)| ≤ ((X + K * L : ℕ) : ℝ) := by
      rw [abs_le]; push_cast
      have h1 : -(((X : ℝ) + (K : ℝ) * (L : ℝ))) ≤ (1 : ℝ) - (K : ℝ) * (L : ℝ) := by linarith
      have h2 : (1 : ℝ) - (K : ℝ) * (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      have h3 : (n : ℝ) ≤ (X : ℝ) + (K : ℝ) * (L : ℝ) := by exact_mod_cast hn.2
      exact ⟨by linarith, h3⟩
    have hed := norm_e_sub_e_le (-(n : ℝ) * θ₁) (-(n : ℝ) * θ₂)
    have hdiff : |-(n : ℝ) * θ₁ - -(n : ℝ) * θ₂| = |(n : ℝ)| * |θ₁ - θ₂| := by
      have : -(n : ℝ) * θ₁ - -(n : ℝ) * θ₂ = -(n : ℝ) * (θ₁ - θ₂) := by ring
      rw [this, abs_mul, abs_neg]
    rw [hdiff] at hed
    calc |boxWeight K L X n| * ‖e (-(n : ℝ) * θ₁) - e (-(n : ℝ) * θ₂)‖
        ≤ 1 * (2 * Real.pi * (|(n : ℝ)| * |θ₁ - θ₂|)) := mul_le_mul hwn hed (norm_nonneg _) zero_le_one
      _ ≤ 2 * Real.pi * ((X + K * L : ℕ) : ℝ) * |θ₁ - θ₂| := by
          have : 2 * Real.pi * (|(n : ℝ)| * |θ₁ - θ₂|) = 2 * Real.pi * |(n : ℝ)| * |θ₁ - θ₂| := by ring
          rw [one_mul, this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnabs (by positivity)) (abs_nonneg _)
  have hcard : ((Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ))).card : ℝ) ≤
      ((X + 2 * K * L + 1 : ℕ) : ℝ) := by
    have : (Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ))).card ≤ X + 2 * K * L + 1 := by
      rw [Int.card_Icc]
      have hKL_nn : (0 : ℤ) ≤ (K : ℤ) * (L : ℤ) := by positivity
      have hsub : ((X : ℤ) + (K : ℤ) * (L : ℤ) + 1 - (1 - (K : ℤ) * (L : ℤ))) =
          ((X + 2 * K * L : ℕ) : ℤ) := by push_cast; ring
      rw [hsub, Int.toNat_natCast]; omega
    exact_mod_cast this
  calc ‖∑ n ∈ Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ)),
        ((boxWeight K L X n : ℂ) * e (-(n : ℝ) * θ₁) - (boxWeight K L X n : ℂ) * e (-(n : ℝ) * θ₂))‖
      ≤ ∑ n ∈ Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ)),
          ‖(boxWeight K L X n : ℂ) * e (-(n : ℝ) * θ₁) - (boxWeight K L X n : ℂ) * e (-(n : ℝ) * θ₂)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ)),
          (2 * Real.pi * ((X + K * L : ℕ) : ℝ) * |θ₁ - θ₂|) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ))).card : ℝ) *
          (2 * Real.pi * ((X + K * L : ℕ) : ℝ) * |θ₁ - θ₂|) := by simp
    _ ≤ ((X + 2 * K * L + 1 : ℕ) : ℝ) * (2 * Real.pi * ((X + K * L : ℕ) : ℝ) * |θ₁ - θ₂|) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * Real.pi * ((X + K * L : ℕ) : ℝ) * ((X + 2 * K * L + 1 : ℕ) : ℝ) * |θ₁ - θ₂| := by ring

/-- Exact equivalence: for `d ≥ 1` and `x : ℤ`, `d ∣ (g.eval x).natAbs` iff there is a (unique)
root `ν ∈ g.rootSet d` with `x ≡ ν [ZMOD d]`. -/
lemma sum_rootSet_indicator_eq (g : QuadPoly) {d : ℕ} (hd : 0 < d) (x : ℤ) (w : ℂ) :
    (∑ ν ∈ g.rootSet d, if x ≡ (ν : ℤ) [ZMOD (d : ℤ)] then w else 0) =
      if (d : ℤ) ∣ g.eval x then w else 0 := by
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  let ν₀ : ℕ := (x % (d : ℤ)).toNat
  have hν₀_lt : ν₀ < d := by
    have h1 : 0 ≤ x % (d : ℤ) := Int.emod_nonneg x hdZ.ne'
    have h2 : x % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos x hdZ
    omega
  have hν₀_eq : (ν₀ : ℤ) = x % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg x hdZ.ne')
  have hmod_iff : ∀ ν ∈ Finset.range d, x ≡ (ν : ℤ) [ZMOD (d : ℤ)] ↔ ν = ν₀ := by
    intro ν hν
    have hν_lt : ν < d := Finset.mem_range.mp hν
    constructor
    · intro hmod
      have h1 : x % (d : ℤ) = (ν : ℤ) % (d : ℤ) := hmod
      rw [← hν₀_eq, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hν_lt)] at h1
      exact (by omega : ν = ν₀)
    · rintro rfl
      rw [hν₀_eq]; exact (Int.mod_modEq x (d : ℤ)).symm
  have hmem_iff : ν₀ ∈ g.rootSet d ↔ (d : ℤ) ∣ g.eval x := by
    unfold QuadPoly.rootSet
    rw [Finset.mem_filter, Finset.mem_range]
    have hcong : g.eval (ν₀ : ℤ) ≡ g.eval x [ZMOD (d : ℤ)] := by
      have hxν : (ν₀ : ℤ) ≡ x [ZMOD (d : ℤ)] := by rw [hν₀_eq]; exact Int.mod_modEq x (d : ℤ)
      unfold QuadPoly.eval
      exact (((hxν.pow 2).mul_left (g.a : ℤ)).add (hxν.mul_left g.b)).add_right g.c
    constructor
    · rintro ⟨_, hdiv⟩
      exact Int.modEq_zero_iff_dvd.mp (hcong.symm.trans (Int.modEq_zero_iff_dvd.mpr hdiv))
    · intro hdiv
      exact ⟨hν₀_lt, Int.modEq_zero_iff_dvd.mp (hcong.trans (Int.modEq_zero_iff_dvd.mpr hdiv))⟩
  have hcongr : ∑ ν ∈ g.rootSet d, (if x ≡ (ν : ℤ) [ZMOD (d : ℤ)] then w else 0) =
      ∑ ν ∈ g.rootSet d, (if ν = ν₀ then w else 0) := by
    refine Finset.sum_congr rfl fun ν hν => ?_
    have hν_rng : ν ∈ Finset.range d := (Finset.mem_filter.mp hν).1
    by_cases h : x ≡ (ν : ℤ) [ZMOD (d : ℤ)]
    · rw [if_pos h, if_pos ((hmod_iff ν hν_rng).mp h)]
    · rw [if_neg h, if_neg (mt (hmod_iff ν hν_rng).mpr h)]
  rw [hcongr, Finset.sum_ite_eq' (g.rootSet d) ν₀]
  by_cases hdiv : (d : ℤ) ∣ g.eval x
  · rw [if_pos (hmem_iff.mpr hdiv), if_pos hdiv]
  · rw [if_neg (mt hmem_iff.mp hdiv), if_neg hdiv]

/-- Smoothed congruence count `∑_{ν ∈ g.rootSet d} ∑_{n ≡ ν [ZMOD d]} boxWeight K L X n`. -/
def smoothQuadCount (g : QuadPoly) (K L X d : ℕ) : ℝ :=
  ∑ ν ∈ g.rootSet d,
    ∑ n ∈ (Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ))).filter
      (fun n : ℤ => n ≡ (ν : ℤ) [ZMOD (d : ℤ)]), boxWeight K L X n

/-- Exact Fourier expansion of the smoothed remainder `smoothQuadCount - X * ρ(d) / d`. -/
lemma smoothQuadRem_eq_fourier (g : QuadPoly) (K L X : ℕ) {d : ℕ} (hd : 0 < d) :
    ((smoothQuadCount g K L X d - (X : ℝ) * (g.rho d : ℝ) / (d : ℝ) : ℝ) : ℂ) =
      (1 / (d : ℂ)) * ∑ h ∈ Finset.Ico 1 d,
        boxWeightHat K L X ((h : ℝ) / (d : ℝ)) *
          ∑ ν ∈ g.rootSet d, e (((h : ℝ) * (ν : ℝ)) / (d : ℝ)) := by
  have hterm : ∀ ν ∈ g.rootSet d,
      ((∑ n ∈ (Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ))).filter
          (fun n : ℤ => n ≡ (ν : ℤ) [ZMOD (d : ℤ)]), boxWeight K L X n : ℝ) : ℂ) =
      (X : ℂ) / (d : ℂ) + (1 / (d : ℂ)) * ∑ h ∈ Finset.Ico 1 d,
        boxWeightHat K L X ((h : ℝ) / (d : ℝ)) * e (((h : ℝ) * (ν : ℝ)) / (d : ℝ)) := by
    intro ν _
    push_cast
    rw [finite_orthogonality_mod (fun n => (boxWeight K L X n : ℂ)) _ _ hd ν]
    have hsplit : Finset.range d = insert 0 (Finset.Ico 1 d) := by
      ext h; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), mul_add]
    have h0 : (1 / (d : ℂ)) * ((∑ n ∈ Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ)),
          (boxWeight K L X n : ℂ) * e (-(((0 : ℕ) : ℝ) * (n : ℝ)) / (d : ℝ))) *
        e (((0 : ℕ) : ℝ) * (ν : ℝ) / (d : ℝ))) = (X : ℂ) / (d : ℂ) := by
      have hhat0 : ∑ n ∈ Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ)),
            (boxWeight K L X n : ℂ) * e (-(((0 : ℕ) : ℝ) * (n : ℝ)) / (d : ℝ)) = boxWeightHat K L X 0 := by
        unfold boxWeightHat; refine Finset.sum_congr rfl fun n _ => by simp
      rw [hhat0, boxWeightHat_zero]; simp [e_zero]; ring
    rw [h0]
    have hrest :
        (1 / (d : ℂ)) * ∑ h ∈ Finset.Ico 1 d,
          (∑ n ∈ Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ)),
            (boxWeight K L X n : ℂ) * e (-((h : ℝ) * (n : ℝ)) / (d : ℝ))) *
          e (((h : ℝ) * (ν : ℝ)) / (d : ℝ)) =
        (1 / (d : ℂ)) * ∑ h ∈ Finset.Ico 1 d,
          boxWeightHat K L X ((h : ℝ) / (d : ℝ)) * e (((h : ℝ) * (ν : ℝ)) / (d : ℝ)) := by
      refine congrArg ((1 / (d : ℂ)) * ·) ?_
      refine Finset.sum_congr rfl fun h _ => ?_
      refine congrArg (· * e (((h : ℝ) * (ν : ℝ)) / (d : ℝ))) ?_
      unfold boxWeightHat
      refine Finset.sum_congr rfl fun n _ => by congr 2; ring
    rw [hrest]
  unfold smoothQuadCount
  have hL_cast :
      ((∑ ν ∈ g.rootSet d,
          ∑ n ∈ (Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ))).filter
            (fun n : ℤ => n ≡ (ν : ℤ) [ZMOD (d : ℤ)]), boxWeight K L X n : ℝ) : ℂ) =
      ∑ ν ∈ g.rootSet d,
        ((∑ n ∈ (Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ))).filter
          (fun n : ℤ => n ≡ (ν : ℤ) [ZMOD (d : ℤ)]), boxWeight K L X n : ℝ) : ℂ) := by
    push_cast; rfl
  rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_natCast, Complex.ofReal_natCast, hL_cast, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hmain : ∑ _ν ∈ g.rootSet d, ((X : ℂ) / (d : ℂ)) = (X : ℂ) * (g.rho d : ℂ) / (d : ℂ) := by
    rw [Finset.sum_const, nsmul_eq_mul]; unfold QuadPoly.rho; ring
  rw [hmain]
  have hswap : ∑ ν ∈ g.rootSet d, (1 / (d : ℂ)) * ∑ h ∈ Finset.Ico 1 d,
        boxWeightHat K L X ((h : ℝ) / (d : ℝ)) * e (((h : ℝ) * (ν : ℝ)) / (d : ℝ)) =
      (1 / (d : ℂ)) * ∑ h ∈ Finset.Ico 1 d,
        boxWeightHat K L X ((h : ℝ) / (d : ℝ)) * ∑ ν ∈ g.rootSet d, e (((h : ℝ) * (ν : ℝ)) / (d : ℝ)) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]; ring

/-- Global boundary smoothing error across ALL `(m, n) ∈ [1, M] × [1, N]`:
exchanging `∑_{x ∈ boundary}` outside `∑_{m, n}` bounds the entire difference between
`quadCount` and `smoothQuadCount` by `∑_{x ∈ boundary} d(|g(x)|)^2`. -/
theorem bilinear_smooth_boundary_bound (g : QuadPoly) (K L X M N : ℕ)
    (α β : ℕ → ℝ) (hα : ∀ m, |α m| ≤ 1) (hβ : ∀ n, |β n| ≤ 1)
    (hKL : K * L ≤ X) :
    let Bset := (Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ))).filter
      (fun x : ℤ => x < 1 + (K : ℤ) * (L : ℤ) ∨ (X : ℤ) - (K : ℤ) * (L : ℤ) < x)
    |∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        if Nat.Coprime m n then
          α m * β n * (quadCount g X (m * n) - smoothQuadCount g K L X (m * n))
        else 0| ≤
      ∑ x ∈ Bset, (((g.eval x).natAbs.divisors.card : ℝ) ^ 2) := by
  intro Bset
  let Iall := Finset.Icc (1 - (K : ℤ) * (L : ℤ)) ((X : ℤ) + (K : ℤ) * (L : ℤ))
  let δ : ℤ → ℝ := fun x => (if 1 ≤ x ∧ x ≤ (X : ℤ) then (1 : ℝ) else 0) - boxWeight K L X x
  have hδ_zero : ∀ x ∈ Iall, x ∉ Bset → δ x = 0 := by
    intro x hx hnot
    simp only [Bset, Iall, Finset.mem_filter, Finset.mem_Icc] at hx hnot
    have hin : 1 + (K : ℤ) * (L : ℤ) ≤ x ∧ x ≤ (X : ℤ) - (K : ℤ) * (L : ℤ) := by
      have : ¬(x < 1 + (K : ℤ) * (L : ℤ) ∨ (X : ℤ) - (K : ℤ) * (L : ℤ) < x) := fun h => hnot ⟨hx, h⟩
      omega
    have hbw1 : boxWeight K L X x = 1 :=
      discreteBoxSmooth_eq_const_of_inside K L (c := (1 : ℝ)) (A := 1) (B := (X : ℤ))
        (fun n h1 h2 => by simp [h1, h2]) x hin.1 hin.2
    dsimp only [δ]; rw [if_pos ⟨by omega, by omega⟩, hbw1, sub_self]
  have hδ_abs : ∀ x : ℤ, |δ x| ≤ 1 := by
    intro x
    have hbw := discreteBoxSmooth_bounds K L (f := fun n => if 1 ≤ n ∧ n ≤ (X : ℤ) then (1 : ℝ) else 0)
      (fun n => by split_ifs <;> norm_num) x
    dsimp only [δ, boxWeight]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hbw.1, hbw.2]
  have hdiff_eq : ∀ d : ℕ, 0 < d →
      quadCount g X d - smoothQuadCount g K L X d =
        ∑ x ∈ Bset, if (d : ℤ) ∣ g.eval x then δ x else 0 := by
    intro d hd
    have hqc : quadCount g X d = ∑ x ∈ Iall, if (d : ℤ) ∣ g.eval x then
        (if 1 ≤ x ∧ x ≤ (X : ℤ) then (1 : ℝ) else 0) else 0 := by
      unfold quadCount
      have hcast_eq : ((((Finset.Icc 1 X).filter (fun k : ℕ => (d : ℤ) ∣ g.eval (k : ℤ))).card : ℕ) : ℝ) =
          ∑ k ∈ Finset.Icc 1 X, if (d : ℤ) ∣ g.eval (k : ℤ) then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
      rw [hcast_eq]
      symm
      have hsub : (Finset.Icc (1 : ℤ) (X : ℤ)) ⊆ Iall := by
        intro x hx; simp only [Iall, Finset.mem_Icc] at hx ⊢; omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_bij (fun x _ => x.toNat) ?_ ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ heq; rw [Finset.mem_Icc] at hx₁ hx₂; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro x hx; rw [Finset.mem_Icc] at hx
          have hxn : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
          rw [hxn, if_pos hx]
      · intro x _ hnot
        rw [Finset.mem_Icc] at hnot
        rw [if_neg hnot]; split_ifs <;> rfl
    have hsc : smoothQuadCount g K L X d =
        ∑ x ∈ Iall, if (d : ℤ) ∣ g.eval x then boxWeight K L X x else 0 := by
      unfold smoothQuadCount
      have h1 : ∀ ν ∈ g.rootSet d,
          ∑ n ∈ Iall.filter (fun n : ℤ => n ≡ (ν : ℤ) [ZMOD (d : ℤ)]), boxWeight K L X n =
          ∑ x ∈ Iall, if x ≡ (ν : ℤ) [ZMOD (d : ℤ)] then boxWeight K L X x else 0 := fun ν _ =>
        Finset.sum_filter _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hC := sum_rootSet_indicator_eq g hd x (boxWeight K L X x : ℂ)
      have hC' : ((∑ ν ∈ g.rootSet d, if x ≡ (ν : ℤ) [ZMOD (d : ℤ)] then boxWeight K L X x else 0 : ℝ) : ℂ) =
          ((if (d : ℤ) ∣ g.eval x then boxWeight K L X x else 0 : ℝ) : ℂ) := by
        simpa [apply_ite] using hC
      exact_mod_cast hC'
    rw [hqc, hsc, ← Finset.sum_sub_distrib]
    have hcongr : ∀ x ∈ Iall,
        (if (d : ℤ) ∣ g.eval x then (if 1 ≤ x ∧ x ≤ (X : ℤ) then (1 : ℝ) else 0) else 0) -
        (if (d : ℤ) ∣ g.eval x then boxWeight K L X x else 0) =
        if (d : ℤ) ∣ g.eval x then δ x else 0 := by
      intro x _
      by_cases h : (d : ℤ) ∣ g.eval x
      · simp [h, δ]
      · simp [h]
    rw [Finset.sum_congr rfl hcongr]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
    rw [hδ_zero x hx hnot]; split_ifs <;> rfl
  have hswap :
      (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        if Nat.Coprime m n then α m * β n * (quadCount g X (m * n) - smoothQuadCount g K L X (m * n)) else 0) =
      ∑ x ∈ Bset, δ x * ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        if Nat.Coprime m n ∧ ((m * n : ℕ) : ℤ) ∣ g.eval x then α m * β n else 0 := by
    have hrew : ∀ m ∈ Finset.Icc 1 M,
        (∑ n ∈ Finset.Icc 1 N,
          if Nat.Coprime m n then α m * β n * (quadCount g X (m * n) - smoothQuadCount g K L X (m * n)) else 0) =
        ∑ x ∈ Bset, ∑ n ∈ Finset.Icc 1 N,
          if Nat.Coprime m n ∧ ((m * n : ℕ) : ℤ) ∣ g.eval x then δ x * (α m * β n) else 0 := by
      intro m hm
      have hm_pos : 0 < m := by rw [Finset.mem_Icc] at hm; omega
      calc ∑ n ∈ Finset.Icc 1 N,
              (if Nat.Coprime m n then α m * β n * (quadCount g X (m * n) - smoothQuadCount g K L X (m * n)) else 0)
          = ∑ n ∈ Finset.Icc 1 N, ∑ x ∈ Bset,
              if Nat.Coprime m n ∧ ((m * n : ℕ) : ℤ) ∣ g.eval x then δ x * (α m * β n) else 0 := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn_pos : 0 < n := by rw [Finset.mem_Icc] at hn; omega
            rw [hdiff_eq (m * n) (Nat.mul_pos hm_pos hn_pos)]
            by_cases hcop : Nat.Coprime m n
            · rw [if_pos hcop, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hdiv : ((m * n : ℕ) : ℤ) ∣ g.eval x
              · rw [if_pos hdiv, if_pos ⟨hcop, hdiv⟩]; ring
              · rw [if_neg hdiv, if_neg (fun h => hdiv h.2)]; ring
            · rw [if_neg hcop]
              symm; exact Finset.sum_eq_zero fun x _ => by simp [hcop]
        _ = ∑ x ∈ Bset, ∑ n ∈ Finset.Icc 1 N,
              if Nat.Coprime m n ∧ ((m * n : ℕ) : ℤ) ∣ g.eval x then δ x * (α m * β n) else 0 := Finset.sum_comm
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> ring
  rw [hswap]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  have hinner : |∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        if Nat.Coprime m n ∧ ((m * n : ℕ) : ℤ) ∣ g.eval x then α m * β n else 0| ≤
      ((g.eval x).natAbs.divisors.card : ℝ) ^ 2 := by
    have hgx_ne : (g.eval x).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (quad_eval_ne_zero g x)
    have hterm : ∀ m ∈ Finset.Icc 1 M,
        |∑ n ∈ Finset.Icc 1 N, if Nat.Coprime m n ∧ ((m * n : ℕ) : ℤ) ∣ g.eval x then α m * β n else 0| ≤
          if m ∈ (g.eval x).natAbs.divisors then ((g.eval x).natAbs.divisors.card : ℝ) else 0 := by
      intro m hm
      by_cases hm_dvd : m ∈ (g.eval x).natAbs.divisors
      · rw [if_pos hm_dvd]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ n ∈ Finset.Icc 1 N, |if Nat.Coprime m n ∧ ((m * n : ℕ) : ℤ) ∣ g.eval x then α m * β n else 0|
            ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ∈ (g.eval x).natAbs.divisors), (1 : ℝ) := by
              rw [Finset.sum_filter]
              refine Finset.sum_le_sum fun n _ => ?_
              by_cases hc : Nat.Coprime m n ∧ ((m * n : ℕ) : ℤ) ∣ g.eval x
              · have hn_mem : n ∈ (g.eval x).natAbs.divisors := by
                  have h1 : m * n ∣ (g.eval x).natAbs := Int.natCast_dvd.mp hc.2
                  exact Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left n m) h1, hgx_ne⟩
                rw [if_pos hc, if_pos hn_mem, abs_mul]
                exact mul_le_one₀ (hα m) (abs_nonneg _) (hβ n)
              · rw [if_neg hc, abs_zero]; split_ifs <;> norm_num
          _ = (((Finset.Icc 1 N).filter (fun n => n ∈ (g.eval x).natAbs.divisors)).card : ℝ) := by simp
          _ ≤ ((g.eval x).natAbs.divisors.card : ℝ) := by
              exact_mod_cast Finset.card_le_card (fun n hn => (Finset.mem_filter.mp hn).2)
      · rw [if_neg hm_dvd]
        have hzero : ∑ n ∈ Finset.Icc 1 N,
            (if Nat.Coprime m n ∧ ((m * n : ℕ) : ℤ) ∣ g.eval x then α m * β n else 0) = 0 := by
          refine Finset.sum_eq_zero fun n _ => ?_
          rw [if_neg]
          rintro ⟨_, hdvd⟩
          have h1 : m * n ∣ (g.eval x).natAbs := Int.natCast_dvd.mp hdvd
          exact hm_dvd (Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right m n) h1, hgx_ne⟩)
        rw [hzero, abs_zero]
    calc |∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
            if Nat.Coprime m n ∧ ((m * n : ℕ) : ℤ) ∣ g.eval x then α m * β n else 0|
        ≤ ∑ m ∈ Finset.Icc 1 M, |∑ n ∈ Finset.Icc 1 N,
            if Nat.Coprime m n ∧ ((m * n : ℕ) : ℤ) ∣ g.eval x then α m * β n else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 M, if m ∈ (g.eval x).natAbs.divisors then ((g.eval x).natAbs.divisors.card : ℝ) else 0 :=
          Finset.sum_le_sum hterm
      _ = ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m ∈ (g.eval x).natAbs.divisors),
            ((g.eval x).natAbs.divisors.card : ℝ) := (Finset.sum_filter _ _).symm
      _ ≤ ((g.eval x).natAbs.divisors.card : ℝ) * ((g.eval x).natAbs.divisors.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card (fun m hm => (Finset.mem_filter.mp hm).2)
      _ = ((g.eval x).natAbs.divisors.card : ℝ) ^ 2 := by ring
  calc |δ x| * |∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
          if Nat.Coprime m n ∧ ((m * n : ℕ) : ℤ) ∣ g.eval x then α m * β n else 0|
      ≤ 1 * ((g.eval x).natAbs.divisors.card : ℝ) ^ 2 :=
        mul_le_mul (hδ_abs x) hinner (abs_nonneg _) zero_le_one
    _ = ((g.eval x).natAbs.divisors.card : ℝ) ^ 2 := one_mul _

end Iwaniec1978

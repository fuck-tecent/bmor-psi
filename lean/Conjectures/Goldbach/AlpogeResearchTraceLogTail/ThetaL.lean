import Mathlib

/-!
# Theta series, functional equation, and analytic continuation for L(s, χ) of Q(√(-23))

We define the two binary quadratic forms of discriminant -23:
- `Q₀(x, y) = x² + xy + 6y²`
- `Q₁(x, y) = 2x² + xy + 3y²`
and their difference `aCoeff n = (rQ₀ n - rQ₁ n) / 2`.
Using Mathlib's 1D Gaussian Poisson summation (`Complex.tsum_exp_neg_quadratic`), we prove
a unified N-fold shifted theta transformation (`sum_shift_theta_dual`), which simultaneously
yields `thetaQ₀ (1 / t) = t * thetaQ₀ t` (at N = 2) and `thetaQ₁ (1 / t) = t * thetaQ₁ t` (at N = 4).
Hence `fTheta t = (thetaQ₀ t - thetaQ₁ t) / 2` satisfies `fTheta (1 / t) = t * fTheta t` and
exponential decay for `t ≥ 1`.

We then define the completed L-function
  `Lambda s = ∫ t in Set.Ioi 1, fTheta t * (t ^ (s - 1) + t ^ (-s))`
and prove:
1. `Lambda` is entire, satisfies `Lambda (1 - s) = Lambda s`, `Lambda (conj s) = conj (Lambda s)`,
   and has order-1 growth `‖Lambda s‖ ≤ C * exp (2 * ‖s‖ * log (‖s‖ + 2))`.
2. For `1 < s.re`, `Lambda s = (√23 / (2π))^s * Γ(s) * LSeries aCoeff s`.
3. `LFun s := Lambda s * (2π / √23)^s * (s / Γ(s + 1))` is analytic on `Re(s) > -1`, agrees with
   `LSeries aCoeff s` on `Re(s) > 1`, and has the same zeros as `Lambda` on `Re(s) > -1, s ≠ 0`.
-/

noncomputable section

namespace TraceLogTail

open Complex Real Filter MeasureTheory Set Finset
open scoped Topology ComplexConjugate

/-! ## Section 1: Binary quadratic forms Q₀ and Q₁ and their representation counts -/

/-- Principal binary quadratic form of discriminant -23: `x² + xy + 6y²`. -/
def Q₀ (x y : ℤ) : ℤ := x ^ 2 + x * y + 6 * y ^ 2

/-- Non-principal binary quadratic form of discriminant -23: `2x² + xy + 3y²`. -/
def Q₁ (x y : ℤ) : ℤ := 2 * x ^ 2 + x * y + 3 * y ^ 2

lemma Q₀_four_mul (x y : ℤ) : 4 * Q₀ x y = (2 * x + y) ^ 2 + 23 * y ^ 2 := by
  unfold Q₀; ring

lemma Q₁_eight_mul (x y : ℤ) : 8 * Q₁ x y = (4 * x + y) ^ 2 + 23 * y ^ 2 := by
  unfold Q₁; ring

lemma Q₀_nonneg (x y : ℤ) : 0 ≤ Q₀ x y := by
  have h := Q₀_four_mul x y
  nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]

lemma Q₁_nonneg (x y : ℤ) : 0 ≤ Q₁ x y := by
  have h := Q₁_eight_mul x y
  nlinarith [sq_nonneg (4 * x + y), sq_nonneg y]

lemma Q₀_eq_zero_iff (x y : ℤ) : Q₀ x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have h4 := Q₀_four_mul x y
    rw [h, mul_zero] at h4
    have hy : y = 0 := by nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]
    subst hy
    have hx : x = 0 := by nlinarith
    exact ⟨hx, rfl⟩
  · rintro ⟨rfl, rfl⟩; simp [Q₀]

lemma Q₁_eq_zero_iff (x y : ℤ) : Q₁ x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have h8 := Q₁_eight_mul x y
    rw [h, mul_zero] at h8
    have hy : y = 0 := by nlinarith [sq_nonneg (4 * x + y), sq_nonneg y]
    subst hy
    have hx : x = 0 := by nlinarith
    exact ⟨hx, rfl⟩
  · rintro ⟨rfl, rfl⟩; simp [Q₁]

lemma Q₀_ge_normSq (x y : ℤ) : x ^ 2 + y ^ 2 ≤ 8 * Q₀ x y := by
  unfold Q₀
  nlinarith [sq_nonneg (2 * x + 2 * y), sq_nonneg x, sq_nonneg y]

lemma Q₁_ge_normSq (x y : ℤ) : x ^ 2 + y ^ 2 ≤ 2 * Q₁ x y := by
  unfold Q₁
  nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]

private lemma abs_le_three_mul_of_sq_le {z : ℤ} {n : ℕ} (h : z ^ 2 ≤ 8 * (n : ℤ)) :
    |z| ≤ 3 * (n : ℤ) := by
  by_contra hlt
  push Not at hlt
  have hn : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  have h1 : 3 * (n : ℤ) + 1 ≤ |z| := by omega
  have h2 : (3 * (n : ℤ) + 1) ^ 2 ≤ z ^ 2 := by
    rw [← sq_abs z]; nlinarith
  nlinarith [sq_nonneg (n : ℤ)]

lemma Q₀_bounds {x y : ℤ} {n : ℕ} (h : Q₀ x y = n) :
    x ∈ Finset.Icc (-(3 * (n : ℤ))) (3 * (n : ℤ)) ∧
    y ∈ Finset.Icc (-(3 * (n : ℤ))) (3 * (n : ℤ)) := by
  have h8 : x ^ 2 + y ^ 2 ≤ 8 * (n : ℤ) := by
    have := Q₀_ge_normSq x y; omega
  exact ⟨Finset.mem_Icc.mpr (abs_le.mp (abs_le_three_mul_of_sq_le (by nlinarith [sq_nonneg y]))),
    Finset.mem_Icc.mpr (abs_le.mp (abs_le_three_mul_of_sq_le (by nlinarith [sq_nonneg x])))⟩

lemma Q₁_bounds {x y : ℤ} {n : ℕ} (h : Q₁ x y = n) :
    x ∈ Finset.Icc (-(3 * (n : ℤ))) (3 * (n : ℤ)) ∧
    y ∈ Finset.Icc (-(3 * (n : ℤ))) (3 * (n : ℤ)) := by
  have h8 : x ^ 2 + y ^ 2 ≤ 8 * (n : ℤ) := by
    have := Q₁_ge_normSq x y; omega
  exact ⟨Finset.mem_Icc.mpr (abs_le.mp (abs_le_three_mul_of_sq_le (by nlinarith [sq_nonneg y]))),
    Finset.mem_Icc.mpr (abs_le.mp (abs_le_three_mul_of_sq_le (by nlinarith [sq_nonneg x])))⟩

/-- Finite set of integer representations of `n` by `Q₀`. -/
def repSetQ₀ (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(3 * (n : ℤ))) (3 * (n : ℤ))) ×ˢ
    (Finset.Icc (-(3 * (n : ℤ))) (3 * (n : ℤ)))).filter (fun p => Q₀ p.1 p.2 = n)

/-- Finite set of integer representations of `n` by `Q₁`. -/
def repSetQ₁ (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(3 * (n : ℤ))) (3 * (n : ℤ))) ×ˢ
    (Finset.Icc (-(3 * (n : ℤ))) (3 * (n : ℤ)))).filter (fun p => Q₁ p.1 p.2 = n)

lemma mem_repSetQ₀ {p : ℤ × ℤ} {n : ℕ} : p ∈ repSetQ₀ n ↔ Q₀ p.1 p.2 = n := by
  simp only [repSetQ₀, Finset.mem_filter, Finset.mem_product, and_iff_right_iff_imp]
  exact Q₀_bounds

lemma mem_repSetQ₁ {p : ℤ × ℤ} {n : ℕ} : p ∈ repSetQ₁ n ↔ Q₁ p.1 p.2 = n := by
  simp only [repSetQ₁, Finset.mem_filter, Finset.mem_product, and_iff_right_iff_imp]
  exact Q₁_bounds

/-- Number of integer representations of `n` by `Q₀`. -/
def rQ₀ (n : ℕ) : ℕ := (repSetQ₀ n).card

/-- Number of integer representations of `n` by `Q₁`. -/
def rQ₁ (n : ℕ) : ℕ := (repSetQ₁ n).card

lemma rQ₀_zero : rQ₀ 0 = 1 := by
  have h : repSetQ₀ 0 = {(0, 0)} := by
    ext ⟨x, y⟩
    simp [mem_repSetQ₀, Q₀_eq_zero_iff]
  simp [rQ₀, h]

lemma rQ₁_zero : rQ₁ 0 = 1 := by
  have h : repSetQ₁ 0 = {(0, 0)} := by
    ext ⟨x, y⟩
    simp [mem_repSetQ₁, Q₁_eq_zero_iff]
  simp [rQ₁, h]

/-- Fourier / Dirichlet coefficient `a_n = (rQ₀ n - rQ₁ n) / 2` for `n ≥ 1`, `0` at `n = 0`. -/
def aCoeff (n : ℕ) : ℝ :=
  if n = 0 then 0 else ((rQ₀ n : ℝ) - (rQ₁ n : ℝ)) / 2

lemma aCoeff_zero : aCoeff 0 = 0 := by simp [aCoeff]

lemma aCoeff_eq_sub_div_two (n : ℕ) :
    aCoeff n = ((rQ₀ n : ℝ) - (rQ₁ n : ℝ)) / 2 := by
  by_cases hn : n = 0
  · subst hn; simp [aCoeff, rQ₀_zero, rQ₁_zero]
  · simp [aCoeff, hn]

lemma abs_aCoeff_le (n : ℕ) : |aCoeff n| ≤ (rQ₀ n : ℝ) + (rQ₁ n : ℝ) := by
  rw [aCoeff_eq_sub_div_two, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h0 : (0 : ℝ) ≤ (rQ₀ n : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ (rQ₁ n : ℝ) := Nat.cast_nonneg _
  have hsub : |(rQ₀ n : ℝ) - (rQ₁ n : ℝ)| ≤ (rQ₀ n : ℝ) + (rQ₁ n : ℝ) := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-! ## Section 2: Summability over ℤ² and L-series convergence for Re(s) > 1 -/

private def latticeShell (k : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ (Finset.Icc (-(k : ℤ)) (k : ℤ))).filter
    (fun p => max p.1.natAbs p.2.natAbs = k)

private lemma mem_latticeShell {p : ℤ × ℤ} {k : ℕ} :
    p ∈ latticeShell k ↔ max p.1.natAbs p.2.natAbs = k := by
  simp only [latticeShell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h
  have h1 : p.1.natAbs ≤ k := h ▸ le_max_left _ _
  have h2 : p.2.natAbs ≤ k := h ▸ le_max_right _ _
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma card_latticeShell_le {k : ℕ} (hk : k ≠ 0) : (latticeShell k).card ≤ 12 * k := by
  have hsub : latticeShell k ⊆
      (({-(k : ℤ), (k : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ)) ∪
      (Finset.Icc (-(k : ℤ)) (k : ℤ) ×ˢ ({-(k : ℤ), (k : ℤ)} : Finset ℤ)) := by
    intro ⟨x, y⟩ hp
    obtain ⟨hxy, hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_product]
    rcases le_total x.natAbs y.natAbs with hle | hle
    · rw [max_eq_right hle] at hm
      right; refine ⟨hx, ?_⟩
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq y with h | h <;> omega
    · rw [max_eq_left hle] at hm
      left; refine ⟨?_, hy⟩
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq x with h | h <;> omega
  have hIcc : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
    rw [Int.card_Icc]; omega
  have hpair : ({-(k : ℤ), (k : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
  calc (latticeShell k).card
      ≤ (({-(k : ℤ), (k : ℤ)} : Finset ℤ) ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ)).card +
        (Finset.Icc (-(k : ℤ)) (k : ℤ) ×ˢ ({-(k : ℤ), (k : ℤ)} : Finset ℤ)).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    _ ≤ 2 * (2 * k + 1) + (2 * k + 1) * 2 := by
          simp only [Finset.card_product, hIcc]
          exact add_le_add (Nat.mul_le_mul_right _ hpair) (Nat.mul_le_mul_left _ hpair)
    _ ≤ 12 * k := by omega

/-- Summability of `rQ₀ n * n^(-σ)` for `σ > 1`. -/
lemma summable_rQ₀_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (rQ₀ n : ℝ) * (n : ℝ) ^ (-σ)) := by
  have hshell : Summable (fun k : ℕ => (12 : ℝ) * (8 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ - 1))) := by
    have h1 : 1 < 2 * σ - 1 := by linarith
    have hp : Summable (fun k : ℕ => ((k : ℝ) ^ (2 * σ - 1))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr h1
    refine (hp.mul_left (12 * (8 : ℝ) ^ σ)).congr fun k => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg k)]
  refine summable_of_sum_le
    (c := ∑' k : ℕ, (12 : ℝ) * (8 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ - 1)))
    (fun n => by split <;> positivity) fun s => ?_
  let K := 3 * (s.sup id)
  have h1 : ∑ n ∈ s, (if n = 0 then (0 : ℝ) else (rQ₀ n : ℝ) * (n : ℝ) ^ (-σ)) ≤
      ∑ k ∈ Finset.Icc 1 K, (12 : ℝ) * (8 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ - 1)) := by
    have hlhs : ∑ n ∈ s, (if n = 0 then (0 : ℝ) else (rQ₀ n : ℝ) * (n : ℝ) ^ (-σ)) =
        ∑ n ∈ s.filter (· ≠ 0), ∑ p ∈ repSetQ₀ n, ((Q₀ p.1 p.2 : ℤ) : ℝ) ^ (-σ) := by
      rw [← Finset.sum_filter_add_sum_filter_not s (· ≠ 0)]
      have hzero : ∑ n ∈ s.filter (fun x => ¬ x ≠ 0),
          (if n = 0 then (0 : ℝ) else (rQ₀ n : ℝ) * (n : ℝ) ^ (-σ)) = 0 :=
        Finset.sum_eq_zero fun n hn => by simp [(Finset.mem_filter.mp hn).2]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
      simp only [hn0, ite_false]
      have : ∑ p ∈ repSetQ₀ n, ((Q₀ p.1 p.2 : ℤ) : ℝ) ^ (-σ) =
          ∑ _p ∈ repSetQ₀ n, (n : ℝ) ^ (-σ) :=
        Finset.sum_congr rfl fun p hp => by rw [mem_repSetQ₀.mp hp]; simp
      rw [this, Finset.sum_const, nsmul_eq_mul, rQ₀]
    rw [hlhs, ← Finset.sum_biUnion]
    · have hsub : (s.filter (· ≠ 0)).biUnion repSetQ₀ ⊆ (Finset.Icc 1 K).biUnion latticeShell := by
        intro p hp
        obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp hp
        have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
        have hQ : Q₀ p.1 p.2 = n := mem_repSetQ₀.mp hpn
        have hne : p ≠ (0, 0) := by
          intro h0; subst h0; simp [Q₀] at hQ; exact hn0 (by omega)
        let k := max p.1.natAbs p.2.natAbs
        have hkpos : 1 ≤ k := by
          by_contra h0; push Not at h0
          have : k = 0 := by omega
          have h1 : p.1.natAbs = 0 := by omega
          have h2 : p.2.natAbs = 0 := by omega
          exact hne (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
        have hbd := Q₀_bounds hQ
        have hnK : n ≤ s.sup id := Finset.le_sup (f := id) (Finset.mem_filter.mp hn).1
        have hkK : k ≤ K := by
          have hx := Finset.mem_Icc.mp hbd.1
          have hy := Finset.mem_Icc.mp hbd.2
          have : p.1.natAbs ≤ 3 * n := by omega
          have : p.2.natAbs ≤ 3 * n := by omega
          omega
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hkpos, hkK⟩, mem_latticeShell.mpr rfl⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
        Real.rpow_nonneg (by exact_mod_cast Q₀_nonneg p.1 p.2) _).trans ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk0 : k ≠ 0 := by omega
        have hkpos : (0 : ℝ) < k := by positivity
        have hterm : ∀ p ∈ latticeShell k,
            ((Q₀ p.1 p.2 : ℤ) : ℝ) ^ (-σ) ≤ (8 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ)) := by
          intro p hp
          have hmk : max p.1.natAbs p.2.natAbs = k := mem_latticeShell.mp hp
          have hsq : (k : ℤ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
            rcases le_total p.1.natAbs p.2.natAbs with hle | hle
            · rw [max_eq_right hle] at hmk
              have : (k : ℤ) ^ 2 = p.2 ^ 2 := by rw [← hmk, Int.natAbs_sq]
              nlinarith [sq_nonneg p.1]
            · rw [max_eq_left hle] at hmk
              have : (k : ℤ) ^ 2 = p.1 ^ 2 := by rw [← hmk, Int.natAbs_sq]
              nlinarith [sq_nonneg p.2]
          have hQ8 : (k : ℝ) ^ 2 ≤ 8 * ((Q₀ p.1 p.2 : ℤ) : ℝ) := by
            have := Q₀_ge_normSq p.1 p.2
            exact_mod_cast hsq.trans this
          have hle : ((k : ℝ) ^ 2 / 8) ≤ ((Q₀ p.1 p.2 : ℤ) : ℝ) := by linarith
          calc ((Q₀ p.1 p.2 : ℤ) : ℝ) ^ (-σ)
              ≤ ((k : ℝ) ^ 2 / 8) ^ (-σ) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
            _ = (8 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ)) := by
                rw [Real.div_rpow (by positivity) (by positivity),
                  Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), div_inv_eq_mul,
                  ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hkpos.le, mul_comm]
                congr 2; push_cast; ring
        calc ∑ p ∈ latticeShell k, ((Q₀ p.1 p.2 : ℤ) : ℝ) ^ (-σ)
            ≤ ∑ _p ∈ latticeShell k, ((8 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ))) :=
              Finset.sum_le_sum hterm
          _ = ((latticeShell k).card : ℝ) * ((8 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (12 * (k : ℝ)) * ((8 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ))) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast card_latticeShell_le hk0
          _ = 12 * (8 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ - 1)) := by
              have hkpow : (k : ℝ) * (k : ℝ) ^ (-(2 * σ)) = (k : ℝ) ^ (-(2 * σ - 1)) := by
                calc (k : ℝ) * (k : ℝ) ^ (-(2 * σ))
                    = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(2 * σ)) := by rw [Real.rpow_one]
                  _ = (k : ℝ) ^ (1 + -(2 * σ)) := (Real.rpow_add hkpos _ _).symm
                  _ = (k : ℝ) ^ (-(2 * σ - 1)) := by ring_nf
              calc (12 * (k : ℝ)) * ((8 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ)))
                  = 12 * (8 : ℝ) ^ σ * ((k : ℝ) * (k : ℝ) ^ (-(2 * σ))) := by ring
                _ = 12 * (8 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ - 1)) := by rw [hkpow]
      · intro k₁ _ k₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 =>
          hne ((mem_latticeShell.mp h1).symm.trans (mem_latticeShell.mp h2))
    · intro n₁ _ n₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 =>
        hne (by have e1 := mem_repSetQ₀.mp h1; have e2 := mem_repSetQ₀.mp h2; omega)
  exact h1.trans (hshell.sum_le_tsum _ fun _ _ => by positivity)

/-- Summability of `rQ₁ n * n^(-σ)` for `σ > 1`. -/
lemma summable_rQ₁_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (rQ₁ n : ℝ) * (n : ℝ) ^ (-σ)) := by
  have hshell : Summable (fun k : ℕ => (12 : ℝ) * (2 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ - 1))) := by
    have h1 : 1 < 2 * σ - 1 := by linarith
    have hp : Summable (fun k : ℕ => ((k : ℝ) ^ (2 * σ - 1))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr h1
    refine (hp.mul_left (12 * (2 : ℝ) ^ σ)).congr fun k => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg k)]
  refine summable_of_sum_le
    (c := ∑' k : ℕ, (12 : ℝ) * (2 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ - 1)))
    (fun n => by split <;> positivity) fun s => ?_
  let K := 3 * (s.sup id)
  have h1 : ∑ n ∈ s, (if n = 0 then (0 : ℝ) else (rQ₁ n : ℝ) * (n : ℝ) ^ (-σ)) ≤
      ∑ k ∈ Finset.Icc 1 K, (12 : ℝ) * (2 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ - 1)) := by
    have hlhs : ∑ n ∈ s, (if n = 0 then (0 : ℝ) else (rQ₁ n : ℝ) * (n : ℝ) ^ (-σ)) =
        ∑ n ∈ s.filter (· ≠ 0), ∑ p ∈ repSetQ₁ n, ((Q₁ p.1 p.2 : ℤ) : ℝ) ^ (-σ) := by
      rw [← Finset.sum_filter_add_sum_filter_not s (· ≠ 0)]
      have hzero : ∑ n ∈ s.filter (fun x => ¬ x ≠ 0),
          (if n = 0 then (0 : ℝ) else (rQ₁ n : ℝ) * (n : ℝ) ^ (-σ)) = 0 :=
        Finset.sum_eq_zero fun n hn => by simp [(Finset.mem_filter.mp hn).2]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
      simp only [hn0, ite_false]
      have : ∑ p ∈ repSetQ₁ n, ((Q₁ p.1 p.2 : ℤ) : ℝ) ^ (-σ) =
          ∑ _p ∈ repSetQ₁ n, (n : ℝ) ^ (-σ) :=
        Finset.sum_congr rfl fun p hp => by rw [mem_repSetQ₁.mp hp]; simp
      rw [this, Finset.sum_const, nsmul_eq_mul, rQ₁]
    rw [hlhs, ← Finset.sum_biUnion]
    · have hsub : (s.filter (· ≠ 0)).biUnion repSetQ₁ ⊆ (Finset.Icc 1 K).biUnion latticeShell := by
        intro p hp
        obtain ⟨n, hn, hpn⟩ := Finset.mem_biUnion.mp hp
        have hn0 : n ≠ 0 := (Finset.mem_filter.mp hn).2
        have hQ : Q₁ p.1 p.2 = n := mem_repSetQ₁.mp hpn
        have hne : p ≠ (0, 0) := by
          intro h0; subst h0; simp [Q₁] at hQ; exact hn0 (by omega)
        let k := max p.1.natAbs p.2.natAbs
        have hkpos : 1 ≤ k := by
          by_contra h0; push Not at h0
          have : k = 0 := by omega
          have h1 : p.1.natAbs = 0 := by omega
          have h2 : p.2.natAbs = 0 := by omega
          exact hne (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
        have hbd := Q₁_bounds hQ
        have hnK : n ≤ s.sup id := Finset.le_sup (f := id) (Finset.mem_filter.mp hn).1
        have hkK : k ≤ K := by
          have hx := Finset.mem_Icc.mp hbd.1
          have hy := Finset.mem_Icc.mp hbd.2
          have : p.1.natAbs ≤ 3 * n := by omega
          have : p.2.natAbs ≤ 3 * n := by omega
          omega
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hkpos, hkK⟩, mem_latticeShell.mpr rfl⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
        Real.rpow_nonneg (by exact_mod_cast Q₁_nonneg p.1 p.2) _).trans ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk0 : k ≠ 0 := by omega
        have hkpos : (0 : ℝ) < k := by positivity
        have hterm : ∀ p ∈ latticeShell k,
            ((Q₁ p.1 p.2 : ℤ) : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ)) := by
          intro p hp
          have hmk : max p.1.natAbs p.2.natAbs = k := mem_latticeShell.mp hp
          have hsq : (k : ℤ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
            rcases le_total p.1.natAbs p.2.natAbs with hle | hle
            · rw [max_eq_right hle] at hmk
              have : (k : ℤ) ^ 2 = p.2 ^ 2 := by rw [← hmk, Int.natAbs_sq]
              nlinarith [sq_nonneg p.1]
            · rw [max_eq_left hle] at hmk
              have : (k : ℤ) ^ 2 = p.1 ^ 2 := by rw [← hmk, Int.natAbs_sq]
              nlinarith [sq_nonneg p.2]
          have hQ2 : (k : ℝ) ^ 2 ≤ 2 * ((Q₁ p.1 p.2 : ℤ) : ℝ) := by
            have := Q₁_ge_normSq p.1 p.2
            exact_mod_cast hsq.trans this
          have hle : ((k : ℝ) ^ 2 / 2) ≤ ((Q₁ p.1 p.2 : ℤ) : ℝ) := by linarith
          calc ((Q₁ p.1 p.2 : ℤ) : ℝ) ^ (-σ)
              ≤ ((k : ℝ) ^ 2 / 2) ^ (-σ) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
            _ = (2 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ)) := by
                rw [Real.div_rpow (by positivity) (by positivity),
                  Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
                  ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hkpos.le, mul_comm]
                congr 2; push_cast; ring
        calc ∑ p ∈ latticeShell k, ((Q₁ p.1 p.2 : ℤ) : ℝ) ^ (-σ)
            ≤ ∑ _p ∈ latticeShell k, ((2 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ))) :=
              Finset.sum_le_sum hterm
          _ = ((latticeShell k).card : ℝ) * ((2 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (12 * (k : ℝ)) * ((2 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ))) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast card_latticeShell_le hk0
          _ = 12 * (2 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ - 1)) := by
              have hkpow : (k : ℝ) * (k : ℝ) ^ (-(2 * σ)) = (k : ℝ) ^ (-(2 * σ - 1)) := by
                calc (k : ℝ) * (k : ℝ) ^ (-(2 * σ))
                    = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(2 * σ)) := by rw [Real.rpow_one]
                  _ = (k : ℝ) ^ (1 + -(2 * σ)) := (Real.rpow_add hkpos _ _).symm
                  _ = (k : ℝ) ^ (-(2 * σ - 1)) := by ring_nf
              calc (12 * (k : ℝ)) * ((2 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ)))
                  = 12 * (2 : ℝ) ^ σ * ((k : ℝ) * (k : ℝ) ^ (-(2 * σ))) := by ring
                _ = 12 * (2 : ℝ) ^ σ * (k : ℝ) ^ (-(2 * σ - 1)) := by rw [hkpow]
      · intro k₁ _ k₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 =>
          hne ((mem_latticeShell.mp h1).symm.trans (mem_latticeShell.mp h2))
    · intro n₁ _ n₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 =>
        hne (by have e1 := mem_repSetQ₁.mp h1; have e2 := mem_repSetQ₁.mp h2; omega)
  exact h1.trans (hshell.sum_le_tsum _ fun _ _ => by positivity)

lemma LSeriesSummable_aCoeff {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (aCoeff n : ℂ)) s := by
  have h0 := summable_rQ₀_rpow hs
  have h1 := summable_rQ₁_rpow hs
  refine Summable.of_norm_bounded (g := fun n : ℕ =>
      (if n = 0 then (0 : ℝ) else (rQ₀ n : ℝ) * (n : ℝ) ^ (-s.re)) +
      (if n = 0 then (0 : ℝ) else (rQ₁ n : ℝ) * (n : ℝ) ^ (-s.re))) (h0.add h1) fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term, hn, ite_false, norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
    calc |aCoeff n| * (n : ℝ) ^ (-s.re)
        ≤ ((rQ₀ n : ℝ) + (rQ₁ n : ℝ)) * (n : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (abs_aCoeff_le n) (by positivity)
      _ = (rQ₀ n : ℝ) * (n : ℝ) ^ (-s.re) + (rQ₁ n : ℝ) * (n : ℝ) ^ (-s.re) := by ring

/-! ## Section 3: Unified N-fold 1D Gaussian Poisson summation and 2D theta modular laws -/

/-- Shifted 1D Gaussian theta sum `∑_{u ∈ ℤ} exp(-π A (u + r)²)`. -/
def gShift (A r : ℝ) : ℂ :=
  ∑' u : ℤ, Complex.exp (-(Real.pi : ℂ) * (A : ℂ) * ((u : ℂ) + (r : ℂ)) ^ 2)

private lemma nat_le_sq_real (n : ℕ) : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
  rcases n with _ | n
  · simp
  · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma summable_exp_neg_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun u : ℤ => Real.exp (-c * (u : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ))) := by
    have : (fun n : ℕ => Real.exp (-c * (n : ℝ))) = fun n : ℕ => (Real.exp (-c)) ^ n := by
      ext n; rw [← Real.exp_nat_mul]; ring_nf
    rw [this]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  have hnat2 : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n =>
      Real.exp_le_exp.mpr (by nlinarith [nat_le_sq_real n])) hnat
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hnat2, by simpa using hnat2⟩

lemma summable_gShift_term {A : ℝ} (hA : 0 < A) (r : ℝ) :
    Summable (fun u : ℤ => Complex.exp (-(Real.pi : ℂ) * (A : ℂ) * ((u : ℂ) + (r : ℂ)) ^ 2)) := by
  have h1 : ∀ u : ℤ, ‖Complex.exp (-(Real.pi : ℂ) * (A : ℂ) * ((u : ℂ) + (r : ℂ)) ^ 2)‖ =
      Real.exp (-Real.pi * A * ((u : ℝ) + r) ^ 2) := fun u => by
    have : -(Real.pi : ℂ) * (A : ℂ) * ((u : ℂ) + (r : ℂ)) ^ 2 =
        ((-Real.pi * A * ((u : ℝ) + r) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal]
  refine Summable.of_norm_bounded (g := fun u : ℤ => Real.exp (-Real.pi * A * ((u : ℝ) + r) ^ 2)) ?_
    (fun u => le_of_eq (h1 u))
  have hsq := (summable_exp_neg_int_sq (show 0 < Real.pi * A / 2 by positivity)).mul_left
    (Real.exp (Real.pi * A * r ^ 2))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun u => ?_) hsq
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hpiA : 0 < Real.pi * A := mul_pos Real.pi_pos hA
  have : ((u : ℝ) + r) ^ 2 ≥ (u : ℝ) ^ 2 / 2 - r ^ 2 := by
    nlinarith [sq_nonneg ((u : ℝ) + 2 * r)]
  nlinarith

lemma summable_gShift_dual {A : ℝ} (hA : 0 < A) (r : ℝ) :
    Summable (fun k : ℤ =>
      Complex.exp (-(Real.pi : ℂ) / (A : ℂ) * (k : ℂ) ^ 2 - 2 * Real.pi * I * (r : ℂ) * (k : ℂ))) := by
  refine Summable.of_norm_bounded (summable_exp_neg_int_sq (show 0 < Real.pi / A by positivity)) fun k => ?_
  rw [Complex.norm_exp]
  apply le_of_eq; congr 1
  have h1 : -(Real.pi : ℂ) / (A : ℂ) * (k : ℂ) ^ 2 = ((-(Real.pi / A * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * I * (r : ℂ) * (k : ℂ) = ((2 * Real.pi * r * (k : ℝ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h1, h2, sub_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, sub_zero]
  ring

/-- 1D shifted Gaussian Poisson summation from Mathlib's `Complex.tsum_exp_neg_quadratic`. -/
lemma gShift_poisson {A : ℝ} (hA : 0 < A) (r : ℝ) :
    gShift A r = ((Real.sqrt A)⁻¹ : ℂ) *
      ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / (A : ℂ) * (k : ℂ) ^ 2 -
        2 * Real.pi * I * (r : ℂ) * (k : ℂ)) := by
  have ha : 0 < ((1 / A : ℝ) : ℂ).re := by simp [one_div, inv_pos.mpr hA]
  have hq := Complex.tsum_exp_neg_quadratic ha (-I * (r : ℂ))
  have hsqrt : ((1 / A : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt A)⁻¹ : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), one_div, Real.inv_rpow hA.le, Real.sqrt_eq_rpow]
    simp
  have hA0 : ((Real.sqrt A) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hA).ne'
  have hLHS : (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * ((1 / A : ℝ) : ℂ) * (k : ℂ) ^ 2 +
      2 * Real.pi * (-I * (r : ℂ)) * (k : ℂ))) =
      ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / (A : ℂ) * (k : ℂ) ^ 2 -
        2 * Real.pi * I * (r : ℂ) * (k : ℂ)) := by
    refine tsum_congr fun k => congrArg Complex.exp ?_
    push_cast; ring
  have hRHS : (∑' u : ℤ, Complex.exp (-(Real.pi : ℂ) / ((1 / A : ℝ) : ℂ) *
      ((u : ℂ) + I * (-I * (r : ℂ))) ^ 2)) = gShift A r := by
    unfold gShift
    refine tsum_congr fun u => congrArg Complex.exp ?_
    have hII : I * (-I * (r : ℂ)) = (r : ℂ) := by
      rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    rw [hII]
    push_cast
    have : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    field_simp
  rw [hLHS, hRHS, hsqrt, one_div, inv_inv] at hq
  calc gShift A r = ((Real.sqrt A)⁻¹ : ℂ) * ((Real.sqrt A : ℂ) * gShift A r) := by
        field_simp [hA0]
    _ = ((Real.sqrt A)⁻¹ : ℂ) * _ := by rw [← hq]

lemma gShift_neg (A r : ℝ) : gShift A (-r) = gShift A r := by
  unfold gShift
  rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
  refine tsum_congr fun u => congrArg Complex.exp ?_
  simp only [Equiv.neg_apply, Int.cast_neg, Complex.ofReal_neg]; ring

/-- Finite orthogonality of `N`-th roots of unity: `∑_{r ∈ Fin N} e^{-2π i m r / N}`. -/
lemma sum_roots_orthog {N : ℕ} (hN : 0 < N) (m : ℤ) :
    (∑ r : Fin N, Complex.exp (-2 * Real.pi * I * (r.val : ℂ) * (m : ℂ) / (N : ℂ))) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (-2 * Real.pi * I * (m : ℂ) / (N : ℂ))
  have hterm : ∀ r : Fin N,
      Complex.exp (-2 * Real.pi * I * (r.val : ℂ) * (m : ℂ) / (N : ℂ)) = ζ ^ r.val := fun r => by
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) N]
  by_cases hdvd : (N : ℤ) ∣ m
  · obtain ⟨q, rfl⟩ := hdvd
    have hζ : ζ = 1 := by
      dsimp [ζ]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have : -2 * (Real.pi : ℂ) * I * ((N : ℂ) * (q : ℂ)) / (N : ℂ) =
          ((-q : ℤ) : ℂ) * (2 * Real.pi * I) := by
        field_simp [hN0]; push_cast; ring
      push_cast; rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [ite_eq_left (dvd_mul_right (N : ℤ) q)]
    simp [hζ]
  · rw [ite_eq_right hdvd]
    have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have heq : (-(m : ℂ)) = (k : ℂ) * (N : ℂ) := by
        have h' : (-(m : ℂ) / (N : ℂ)) * (2 * Real.pi * I) = (k : ℂ) * (2 * Real.pi * I) := by
          convert hk using 1; ring
        have h'' := mul_right_cancel₀ h2piI h'
        exact (div_eq_iff hN0).mp h''
      have hint : -m = k * (N : ℤ) := by exact_mod_cast heq
      exact hdvd ⟨-k, by linarith⟩
    have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have : (N : ℂ) * (-2 * Real.pi * I * (m : ℂ) / (N : ℂ)) =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * I) := by
        field_simp [hN0]; push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ζ N
    rw [hζN, sub_self] at hgeom
    exact mul_right_cancel₀ (sub_ne_zero.mpr hζ1) (by simpa using hgeom)

private lemma summable_fin_prod {α β : Type*} [Fintype α] [DecidableEq α] {f : α → β → ℂ}
    (hf : ∀ a, Summable (f a)) : Summable (fun x : α × β => f x.1 x.2) := by
  have heq : (fun x : α × β => f x.1 x.2) =
      fun x => ∑ a : α, if x.1 = a then f a x.2 else 0 := by
    ext ⟨a, b⟩; simp
  rw [heq]
  refine summable_sum fun a _ => ?_
  let g : β → α × β := fun b => (a, b)
  have hginj : Function.Injective g := fun _ _ h => (Prod.mk.inj h).2
  have hsupp : ∀ x ∉ Set.range g, (if x.1 = a then f a x.2 else 0) = 0 := by
    rintro ⟨a', b'⟩ hx
    have hne : a' ≠ a := fun h => hx ⟨b', by simp [g, h]⟩
    exact ite_eq_right hne
  exact (hginj.summable_iff hsupp).mp (by convert hf a using 1; ext b; simp [g])

private lemma gShift_mul_dual {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (r : ℝ) :
    gShift A r * gShift B r = ((Real.sqrt (A * B))⁻¹ : ℂ) *
      ∑' p : ℤ × ℤ, Complex.exp (-(Real.pi : ℂ) / (A : ℂ) * (p.1 : ℂ) ^ 2 -
        (Real.pi : ℂ) / (B : ℂ) * (p.2 : ℂ) ^ 2 -
        2 * Real.pi * I * (r : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ))) := by
  rw [gShift_poisson hA r, gShift_poisson hB r]
  have hmul := tsum_mul_tsum_of_summable_norm
    (summable_gShift_dual hA r).norm (summable_gShift_dual hB r).norm
  have hsq : ((Real.sqrt A)⁻¹ : ℂ) * ((Real.sqrt B)⁻¹ : ℂ) = ((Real.sqrt (A * B))⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.sqrt_mul hA.le]
  let SA := ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / (A : ℂ) * (k : ℂ) ^ 2 -
      2 * Real.pi * I * (r : ℂ) * (k : ℂ))
  let SB := ∑' l : ℤ, Complex.exp (-(Real.pi : ℂ) / (B : ℂ) * (l : ℂ) ^ 2 -
      2 * Real.pi * I * (r : ℂ) * (l : ℂ))
  calc ((Real.sqrt A)⁻¹ : ℂ) * SA * (((Real.sqrt B)⁻¹ : ℂ) * SB)
      = (((Real.sqrt A)⁻¹ : ℂ) * ((Real.sqrt B)⁻¹ : ℂ)) * (SA * SB) := by ring
    _ = ((Real.sqrt (A * B))⁻¹ : ℂ) * _ := by
        rw [hsq]; dsimp [SA, SB]; rw [hmul]
        congr 1; refine tsum_congr fun p => ?_
        rw [← Complex.exp_add]; congr 1; ring

private lemma summable_dual_prod {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (r : ℝ) :
    Summable (fun p : ℤ × ℤ => Complex.exp (-(Real.pi : ℂ) / (A : ℂ) * (p.1 : ℂ) ^ 2 -
      (Real.pi : ℂ) / (B : ℂ) * (p.2 : ℂ) ^ 2 -
      2 * Real.pi * I * (r : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ)))) := by
  have h1 := (summable_gShift_dual hA r).norm
  have h2 := (summable_gShift_dual hB r).norm
  refine Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    fun p => le_of_eq ?_
  rw [← norm_mul, ← Complex.exp_add]; congr 2; ring

private def modEmbed (N : ℕ) : Fin N × (ℤ × ℤ) → ℤ × ℤ :=
  fun ⟨s, u, v⟩ => ((N : ℤ) * u + s.val, (N : ℤ) * v - s.val)

private lemma modEmbed_inj {N : ℕ} (hN : 0 < N) : Function.Injective (modEmbed N) := by
  rintro ⟨s₁, u₁, v₁⟩ ⟨s₂, u₂, v₂⟩ heq
  have h1' : (N : ℤ) * u₁ + s₁.val = (N : ℤ) * u₂ + s₂.val := congrArg Prod.fst heq
  have h2' : (N : ℤ) * v₁ - s₁.val = (N : ℤ) * v₂ - s₂.val := congrArg Prod.snd heq
  have hs1 : (s₁.val : ℤ) < N := Nat.cast_lt.mpr s₁.isLt
  have hs2 : (s₂.val : ℤ) < N := Nat.cast_lt.mpr s₂.isLt
  have hs : s₁.val = s₂.val := by
    have hm1 : ((N : ℤ) * u₁ + s₁.val) % (N : ℤ) = s₁.val := by
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _) hs1]
    have hm2 : ((N : ℤ) * u₂ + s₂.val) % (N : ℤ) = s₂.val := by
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _) hs2]
    have : (s₁.val : ℤ) = s₂.val := by rw [← hm1, h1', hm2]
    exact_mod_cast this
  have hs' : s₁ = s₂ := Fin.ext hs
  subst hs'
  have hu : u₁ = u₂ := mul_left_cancel₀ (Int.natCast_ne_zero.mpr hN.ne') (by omega)
  have hv : v₁ = v₂ := mul_left_cancel₀ (Int.natCast_ne_zero.mpr hN.ne') (by omega)
  simp [hu, hv]

private lemma mem_range_modEmbed {N : ℕ} (hN : 0 < N) (p : ℤ × ℤ) :
    (N : ℤ) ∣ (p.1 + p.2) ↔ p ∈ Set.range (modEmbed N) := by
  rcases p with ⟨x, y⟩
  constructor
  · rintro ⟨w, hw⟩
    have hN0 : (0 : ℤ) < N := Nat.cast_pos.mpr hN
    let s0 : ℤ := x % (N : ℤ)
    have hs0_nn : 0 ≤ s0 := Int.emod_nonneg x hN0.ne'
    have hs0_lt : s0 < N := Int.emod_lt_of_pos x hN0
    let s : Fin N := ⟨s0.toNat, by omega⟩
    have hs_val : (s.val : ℤ) = s0 := Int.toNat_of_nonneg hs0_nn
    let u : ℤ := x / (N : ℤ)
    have hx : (N : ℤ) * u + s.val = x := by
      rw [hs_val]; linarith [Int.emod_add_mul_ediv x (N : ℤ)]
    let v : ℤ := w - u
    have hy : (N : ℤ) * v - s.val = y := by dsimp [v]; linarith [hw, hx]
    exact ⟨⟨s, u, v⟩, Prod.ext hx hy⟩
  · rintro ⟨⟨s, u, v⟩, heq⟩
    have h1' : (N : ℤ) * u + s.val = x := congrArg Prod.fst heq
    have h2' : (N : ℤ) * v - s.val = y := congrArg Prod.snd heq
    exact ⟨u + v, by linarith⟩

/-- Unified N-fold shifted theta transformation:
`∑_{r : Fin N} gShift A (r/N) * gShift B (r/N) = (N / √(A B)) * ∑_{s : Fin N} gShift (N²/A) (s/N) * gShift (N²/B) (s/N)`. -/
theorem sum_shift_theta_dual {N : ℕ} (hN : 0 < N) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    (∑ r : Fin N, gShift A ((r.val : ℝ) / N) * gShift B ((r.val : ℝ) / N)) =
      ((N : ℝ) / Real.sqrt (A * B) : ℂ) *
        (∑ s : Fin N, gShift ((N : ℝ) ^ 2 / A) ((s.val : ℝ) / N) *
          gShift ((N : ℝ) ^ 2 / B) ((s.val : ℝ) / N)) := by
  have hA' : 0 < (N : ℝ) ^ 2 / A := by positivity
  have hB' : 0 < (N : ℝ) ^ 2 / B := by positivity
  simp_rw [gShift_mul_dual hA hB, ← Finset.mul_sum,
    ← Summable.tsum_finsetSum (fun (r : Fin N) _ => summable_dual_prod hA hB ((r.val : ℝ) / N))]
  have hinner (p : ℤ × ℤ) :
      (∑ r : Fin N, Complex.exp (-(Real.pi : ℂ) / (A : ℂ) * (p.1 : ℂ) ^ 2 -
        (Real.pi : ℂ) / (B : ℂ) * (p.2 : ℂ) ^ 2 -
        2 * Real.pi * I * (((r.val : ℝ) / N : ℝ) : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ)))) =
      if (N : ℤ) ∣ (p.1 + p.2) then
        (N : ℂ) * Complex.exp (-(Real.pi : ℂ) / (A : ℂ) * (p.1 : ℂ) ^ 2 -
          (Real.pi : ℂ) / (B : ℂ) * (p.2 : ℂ) ^ 2)
      else 0 := by
    have hfac : ∀ r : Fin N,
        Complex.exp (-(Real.pi : ℂ) / (A : ℂ) * (p.1 : ℂ) ^ 2 -
          (Real.pi : ℂ) / (B : ℂ) * (p.2 : ℂ) ^ 2 -
          2 * Real.pi * I * (((r.val : ℝ) / N : ℝ) : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ))) =
        Complex.exp (-(Real.pi : ℂ) / (A : ℂ) * (p.1 : ℂ) ^ 2 -
          (Real.pi : ℂ) / (B : ℂ) * (p.2 : ℂ) ^ 2) *
        Complex.exp (-2 * Real.pi * I * (r.val : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) / (N : ℂ)) := fun r => by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hfac, ← Finset.mul_sum, sum_roots_orthog hN]
    split_ifs <;> ring
  simp_rw [hinner]
  let G (s : Fin N) (q : ℤ × ℤ) : ℂ :=
    Complex.exp (-(Real.pi : ℂ) * (((N : ℝ) ^ 2 / A : ℝ) : ℂ) *
      ((q.1 : ℂ) + (((s.val : ℝ) / N : ℝ) : ℂ)) ^ 2) *
    Complex.exp (-(Real.pi : ℂ) * (((N : ℝ) ^ 2 / B : ℝ) : ℂ) *
      ((q.2 : ℂ) + ((-(s.val : ℝ) / N : ℝ) : ℂ)) ^ 2)
  have hG_sum (s : Fin N) : Summable (G s) := by
    have h1 := (summable_gShift_term hA' ((s.val : ℝ) / N)).norm
    have h2 := (summable_gShift_term hB' (-(s.val : ℝ) / N)).norm
    exact Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
      fun q => le_of_eq (norm_mul _ _)
  have hRHS_eq :
      (∑ s : Fin N, gShift ((N : ℝ) ^ 2 / A) ((s.val : ℝ) / N) *
        gShift ((N : ℝ) ^ 2 / B) ((s.val : ℝ) / N)) =
      ∑ s : Fin N, ∑' q : ℤ × ℤ, G s q := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← gShift_neg ((N : ℝ) ^ 2 / B) ((s.val : ℝ) / N)]
    have hmul := tsum_mul_tsum_of_summable_norm
      (summable_gShift_term hA' ((s.val : ℝ) / N)).norm
      (summable_gShift_term hB' (-((s.val : ℝ) / N))).norm
    rw [gShift, gShift, hmul]
    refine tsum_congr fun q => ?_
    dsimp [G]; congr 2; push_cast; ring
  have hterm_eq : ∀ x : Fin N × (ℤ × ℤ),
      (if (N : ℤ) ∣ ((modEmbed N x).1 + (modEmbed N x).2) then
        (N : ℂ) * Complex.exp (-(Real.pi : ℂ) / (A : ℂ) * ((modEmbed N x).1 : ℂ) ^ 2 -
          (Real.pi : ℂ) / (B : ℂ) * ((modEmbed N x).2 : ℂ) ^ 2)
      else 0) = (N : ℂ) * G x.1 x.2 := by
    rintro ⟨s, u, v⟩
    rw [ite_eq_left ((mem_range_modEmbed hN _).mpr ⟨⟨s, u, v⟩, rfl⟩)]
    congr 1; dsimp [G, modEmbed]
    rw [← Complex.exp_add]; congr 1
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hA0 : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    have hB0 : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
    push_cast; field_simp [hN0, hA0, hB0]; ring
  have htsum_eq :
      (∑' p : ℤ × ℤ, if (N : ℤ) ∣ (p.1 + p.2) then
        (N : ℂ) * Complex.exp (-(Real.pi : ℂ) / (A : ℂ) * (p.1 : ℂ) ^ 2 -
          (Real.pi : ℂ) / (B : ℂ) * (p.2 : ℂ) ^ 2) else 0) =
      (N : ℂ) * ∑ s : Fin N, ∑' q : ℤ × ℤ, G s q := by
    let F : ℤ × ℤ → ℂ := fun p => if (N : ℤ) ∣ (p.1 + p.2) then
      (N : ℂ) * Complex.exp (-(Real.pi : ℂ) / (A : ℂ) * (p.1 : ℂ) ^ 2 -
        (Real.pi : ℂ) / (B : ℂ) * (p.2 : ℂ) ^ 2) else 0
    have hsupp : Function.support F ⊆ Set.range (modEmbed N) := by
      intro p hp
      by_contra hnot
      exact hp (ite_eq_right (fun hd => hnot ((mem_range_modEmbed hN p).mp hd)))
    change (∑' p : ℤ × ℤ, F p) = _
    rw [← tsum_subtype_eq_of_support_subset hsupp, tsum_range F (modEmbed_inj hN)]
    have hterm_eq' : ∀ x : Fin N × (ℤ × ℤ), F (modEmbed N x) = (N : ℂ) * G x.1 x.2 := hterm_eq
    simp_rw [hterm_eq', tsum_mul_left]
    congr 1
    have hsum_all : Summable (fun x : Fin N × (ℤ × ℤ) => G x.1 x.2) :=
      summable_fin_prod hG_sum
    rw [Summable.tsum_prod' hsum_all hG_sum, tsum_fintype]
  rw [htsum_eq, ← hRHS_eq]
  have : ((Real.sqrt (A * B))⁻¹ : ℂ) * (N : ℂ) = ((N : ℝ) / Real.sqrt (A * B) : ℂ) := by
    push_cast; ring
  rw [← mul_assoc, this]

/-! ## Section 4: The 2D theta series thetaQ₀, thetaQ₁, and their difference fTheta -/

/-- Real-valued theta series for `Q₀`: `∑_{x,y ∈ ℤ} exp(-2π Q₀(x,y) t / √23)`. -/
def thetaQ₀ (t : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, Real.exp (-2 * Real.pi * (Q₀ p.1 p.2 : ℝ) * t / Real.sqrt 23)

/-- Real-valued theta series for `Q₁`: `∑_{x,y ∈ ℤ} exp(-2π Q₁(x,y) t / √23)`. -/
def thetaQ₁ (t : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, Real.exp (-2 * Real.pi * (Q₁ p.1 p.2 : ℝ) * t / Real.sqrt 23)

/-- Difference `fTheta t = (thetaQ₀ t - thetaQ₁ t) / 2`. -/
def fTheta (t : ℝ) : ℝ := (thetaQ₀ t - thetaQ₁ t) / 2

lemma summable_exp_neg_lattice {c : ℝ} (hc : 0 < c) :
    Summable (fun p : ℤ × ℤ => Real.exp (-c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := by
  have h1 := summable_exp_neg_int_sq hc
  have hprod := h1.mul_of_nonneg h1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  exact hprod.congr fun p => by rw [← Real.exp_add]; congr 1; ring

lemma summable_thetaQ₀_term {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℤ × ℤ => Real.exp (-2 * Real.pi * (Q₀ p.1 p.2 : ℝ) * t / Real.sqrt 23)) := by
  have hc : 0 < 2 * Real.pi * t / (8 * Real.sqrt 23) := by positivity
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_)
    (summable_exp_neg_lattice hc)
  apply Real.exp_le_exp.mpr
  have h8 : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ 8 * (Q₀ p.1 p.2 : ℝ) := by
    exact_mod_cast Q₀_ge_normSq p.1 p.2
  have : ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 8 ≤ (Q₀ p.1 p.2 : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * Real.pi * t / Real.sqrt 23 by positivity)
  linarith [show -(2 * Real.pi * t / (8 * Real.sqrt 23)) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) =
      -(2 * Real.pi * t / Real.sqrt 23 * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 8)) by ring,
    show -2 * Real.pi * (Q₀ p.1 p.2 : ℝ) * t / Real.sqrt 23 =
      -(2 * Real.pi * t / Real.sqrt 23 * (Q₀ p.1 p.2 : ℝ)) by ring]

lemma summable_thetaQ₁_term {t : ℝ} (ht : 0 < t) :
    Summable (fun p : ℤ × ℤ => Real.exp (-2 * Real.pi * (Q₁ p.1 p.2 : ℝ) * t / Real.sqrt 23)) := by
  have hc : 0 < 2 * Real.pi * t / (2 * Real.sqrt 23) := by positivity
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_)
    (summable_exp_neg_lattice hc)
  apply Real.exp_le_exp.mpr
  have h2 : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ 2 * (Q₁ p.1 p.2 : ℝ) := by
    exact_mod_cast Q₁_ge_normSq p.1 p.2
  have : ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 2 ≤ (Q₁ p.1 p.2 : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * Real.pi * t / Real.sqrt 23 by positivity)
  linarith [show -(2 * Real.pi * t / (2 * Real.sqrt 23)) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) =
      -(2 * Real.pi * t / Real.sqrt 23 * (((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) / 2)) by ring,
    show -2 * Real.pi * (Q₁ p.1 p.2 : ℝ) * t / Real.sqrt 23 =
      -(2 * Real.pi * t / Real.sqrt 23 * (Q₁ p.1 p.2 : ℝ)) by ring]

/-- Express `(thetaQ₀ t : ℂ)` as the `N = 2` shifted theta sum. -/
lemma thetaQ₀_eq_gShift {t : ℝ} (ht : 0 < t) :
    (thetaQ₀ t : ℂ) = ∑ r : Fin 2,
      gShift (2 * t / Real.sqrt 23) ((r.val : ℝ) / 2) *
      gShift (2 * Real.sqrt 23 * t) ((r.val : ℝ) / 2) := by
  have hA : 0 < 2 * t / Real.sqrt 23 := by positivity
  have hB : 0 < 2 * Real.sqrt 23 * t := by positivity
  let term (r : Fin 2) (q : ℤ × ℤ) : ℂ :=
    Complex.exp (-(Real.pi : ℂ) * ((2 * t / Real.sqrt 23 : ℝ) : ℂ) *
      ((q.1 : ℂ) + (((r.val : ℝ) / 2 : ℝ) : ℂ)) ^ 2 -
      (Real.pi : ℂ) * ((2 * Real.sqrt 23 * t : ℝ) : ℂ) *
      ((q.2 : ℂ) + (((r.val : ℝ) / 2 : ℝ) : ℂ)) ^ 2)
  have hterm : ∀ r : Fin 2,
      gShift (2 * t / Real.sqrt 23) ((r.val : ℝ) / 2) *
      gShift (2 * Real.sqrt 23 * t) ((r.val : ℝ) / 2) = ∑' q : ℤ × ℤ, term r q := fun r => by
    have hmul := tsum_mul_tsum_of_summable_norm
      (summable_gShift_term hA ((r.val : ℝ) / 2)).norm
      (summable_gShift_term hB ((r.val : ℝ) / 2)).norm
    rw [gShift, gShift, hmul]
    refine tsum_congr fun q => ?_
    rw [← Complex.exp_add]; congr 1; ring
  have hsum : ∀ r : Fin 2, Summable (term r) := fun r => by
    have h1 := (summable_gShift_term hA ((r.val : ℝ) / 2)).norm
    have h2 := (summable_gShift_term hB ((r.val : ℝ) / 2)).norm
    refine Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
      fun q => le_of_eq ?_
    dsimp [term]; rw [← norm_mul, ← Complex.exp_add]; congr 2; ring
  let e : Fin 2 × (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := fun ⟨r, u, k⟩ => (u - k, 2 * k + r.val)
      invFun := fun ⟨x, y⟩ =>
        let r0 := y % 2
        let r : Fin 2 := ⟨r0.toNat, by omega⟩
        let k := y / 2
        ⟨r, x + k, k⟩
      left_inv := by
        rintro ⟨r, u, k⟩
        have hr : (r.val : ℤ) < 2 := Nat.cast_lt.mpr r.isLt
        have hm : (2 * k + (r.val : ℤ)) % 2 = r.val := by
          rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _) hr]
        have hd : (2 * k + (r.val : ℤ)) / 2 = k := by
          rw [Int.mul_add_ediv_left _ _ (by norm_num), Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hr, add_zero]
        ext <;> simp [hm, hd]
      right_inv := by
        rintro ⟨x, y⟩
        have hm0 : 0 ≤ y % 2 := Int.emod_nonneg y (by norm_num)
        have hval : ((y % 2).toNat : ℤ) = y % 2 := Int.toNat_of_nonneg hm0
        ext
        · simp
        · dsimp; rw [hval]; omega }
  simp_rw [hterm]
  rw [← tsum_fintype (L := SummationFilter.unconditional _) (f := fun r : Fin 2 => ∑' q : ℤ × ℤ, term r q),
    ← Summable.tsum_prod' (summable_fin_prod hsum) hsum,
    thetaQ₀, Complex.ofReal_tsum, ← Equiv.tsum_eq e]
  refine tsum_congr fun ⟨r, u, k⟩ => ?_
  rw [Complex.ofReal_exp]; congr 1; dsimp [e, Q₀, term]
  have hs23 : (Real.sqrt 23 : ℂ) ^ 2 = 23 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs23_ne : (Real.sqrt 23 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  push_cast; field_simp [hs23_ne]
  ring_nf; rw [hs23]; ring

/-- Express `(thetaQ₁ t : ℂ)` as the `N = 4` shifted theta sum. -/
lemma thetaQ₁_eq_gShift {t : ℝ} (ht : 0 < t) :
    (thetaQ₁ t : ℂ) = ∑ r : Fin 4,
      gShift (4 * t / Real.sqrt 23) ((r.val : ℝ) / 4) *
      gShift (4 * Real.sqrt 23 * t) ((r.val : ℝ) / 4) := by
  have hA : 0 < 4 * t / Real.sqrt 23 := by positivity
  have hB : 0 < 4 * Real.sqrt 23 * t := by positivity
  let term (r : Fin 4) (q : ℤ × ℤ) : ℂ :=
    Complex.exp (-(Real.pi : ℂ) * ((4 * t / Real.sqrt 23 : ℝ) : ℂ) *
      ((q.1 : ℂ) + (((r.val : ℝ) / 4 : ℝ) : ℂ)) ^ 2 -
      (Real.pi : ℂ) * ((4 * Real.sqrt 23 * t : ℝ) : ℂ) *
      ((q.2 : ℂ) + (((r.val : ℝ) / 4 : ℝ) : ℂ)) ^ 2)
  have hterm : ∀ r : Fin 4,
      gShift (4 * t / Real.sqrt 23) ((r.val : ℝ) / 4) *
      gShift (4 * Real.sqrt 23 * t) ((r.val : ℝ) / 4) = ∑' q : ℤ × ℤ, term r q := fun r => by
    have hmul := tsum_mul_tsum_of_summable_norm
      (summable_gShift_term hA ((r.val : ℝ) / 4)).norm
      (summable_gShift_term hB ((r.val : ℝ) / 4)).norm
    rw [gShift, gShift, hmul]
    refine tsum_congr fun q => ?_
    rw [← Complex.exp_add]; congr 1; ring
  have hsum : ∀ r : Fin 4, Summable (term r) := fun r => by
    have h1 := (summable_gShift_term hA ((r.val : ℝ) / 4)).norm
    have h2 := (summable_gShift_term hB ((r.val : ℝ) / 4)).norm
    refine Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
      fun q => le_of_eq ?_
    dsimp [term]; rw [← norm_mul, ← Complex.exp_add]; congr 2; ring
  let e : Fin 4 × (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := fun ⟨r, u, k⟩ => (u - k, 4 * k + r.val)
      invFun := fun ⟨x, y⟩ =>
        let r0 := y % 4
        let r : Fin 4 := ⟨r0.toNat, by omega⟩
        let k := y / 4
        ⟨r, x + k, k⟩
      left_inv := by
        rintro ⟨r, u, k⟩
        have hr : (r.val : ℤ) < 4 := Nat.cast_lt.mpr r.isLt
        have hm : (4 * k + (r.val : ℤ)) % 4 = r.val := by
          rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (Nat.cast_nonneg _) hr]
        have hd : (4 * k + (r.val : ℤ)) / 4 = k := by
          rw [Int.mul_add_ediv_left _ _ (by norm_num), Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) hr, add_zero]
        ext <;> simp [hm, hd]
      right_inv := by
        rintro ⟨x, y⟩
        have hm0 : 0 ≤ y % 4 := Int.emod_nonneg y (by norm_num)
        have hval : ((y % 4).toNat : ℤ) = y % 4 := Int.toNat_of_nonneg hm0
        ext
        · simp
        · dsimp; rw [hval]; omega }
  simp_rw [hterm]
  rw [← tsum_fintype (L := SummationFilter.unconditional _) (f := fun r : Fin 4 => ∑' q : ℤ × ℤ, term r q),
    ← Summable.tsum_prod' (summable_fin_prod hsum) hsum,
    thetaQ₁, Complex.ofReal_tsum, ← Equiv.tsum_eq e]
  refine tsum_congr fun ⟨r, u, k⟩ => ?_
  rw [Complex.ofReal_exp]; congr 1; dsimp [e, Q₁, term]
  have hs23 : (Real.sqrt 23 : ℂ) ^ 2 = 23 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs23_ne : (Real.sqrt 23 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  push_cast; field_simp [hs23_ne]
  ring_nf; rw [hs23]; ring

/-- Modular transformation `thetaQ₀ (1 / t) = t * thetaQ₀ t`. -/
theorem thetaQ₀_inv {t : ℝ} (ht : 0 < t) : thetaQ₀ (1 / t) = t * thetaQ₀ t := by
  have h1 : (thetaQ₀ t : ℂ) = ((1 / t : ℝ) : ℂ) * (thetaQ₀ (1 / t) : ℂ) := by
    rw [thetaQ₀_eq_gShift ht, thetaQ₀_eq_gShift (by positivity : 0 < 1 / t)]
    have hdual := sum_shift_theta_dual (N := 2) (by decide)
      (A := 2 * t / Real.sqrt 23) (B := 2 * Real.sqrt 23 * t) (by positivity) (by positivity)
    push_cast at hdual
    rw [hdual]
    have hs : (Real.sqrt 23 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq : Real.sqrt (2 * t / Real.sqrt 23 * (2 * Real.sqrt 23 * t)) = 2 * t := by
      have : 2 * t / Real.sqrt 23 * (2 * Real.sqrt 23 * t) = (2 * t) ^ 2 := by
        field_simp [hs]
      rw [this, Real.sqrt_sq (by linarith)]
    have hcoeff : ((2 : ℂ) / (Real.sqrt (2 * t / Real.sqrt 23 * (2 * Real.sqrt 23 * t)) : ℂ)) =
        ((1 / t : ℝ) : ℂ) := by
      rw [hsq]; push_cast; field_simp [ht.ne']
    rw [hcoeff]
    refine congrArg (((1 / t : ℝ) : ℂ) * ·) ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    have hA : (2 : ℝ) ^ 2 / (2 * t / Real.sqrt 23) = 2 * Real.sqrt 23 * (1 / t) := by
      field_simp [hs, ht.ne']
    have hB : (2 : ℝ) ^ 2 / (2 * Real.sqrt 23 * t) = 2 * (1 / t) / Real.sqrt 23 := by
      field_simp [hs, ht.ne']
    rw [hA, hB, mul_comm]
  have h2 : thetaQ₀ t = (1 / t) * thetaQ₀ (1 / t) :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using h1)
  rw [h2, one_div, mul_inv_cancel_left₀ ht.ne']

/-- Modular transformation `thetaQ₁ (1 / t) = t * thetaQ₁ t`. -/
theorem thetaQ₁_inv {t : ℝ} (ht : 0 < t) : thetaQ₁ (1 / t) = t * thetaQ₁ t := by
  have h1 : (thetaQ₁ t : ℂ) = ((1 / t : ℝ) : ℂ) * (thetaQ₁ (1 / t) : ℂ) := by
    rw [thetaQ₁_eq_gShift ht, thetaQ₁_eq_gShift (by positivity : 0 < 1 / t)]
    have hdual := sum_shift_theta_dual (N := 4) (by decide)
      (A := 4 * t / Real.sqrt 23) (B := 4 * Real.sqrt 23 * t) (by positivity) (by positivity)
    push_cast at hdual
    rw [hdual]
    have hs : (Real.sqrt 23 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq : Real.sqrt (4 * t / Real.sqrt 23 * (4 * Real.sqrt 23 * t)) = 4 * t := by
      have : 4 * t / Real.sqrt 23 * (4 * Real.sqrt 23 * t) = (4 * t) ^ 2 := by
        field_simp [hs]
      rw [this, Real.sqrt_sq (by linarith)]
    have hcoeff : ((4 : ℂ) / (Real.sqrt (4 * t / Real.sqrt 23 * (4 * Real.sqrt 23 * t)) : ℂ)) =
        ((1 / t : ℝ) : ℂ) := by
      rw [hsq]; push_cast; field_simp [ht.ne']
    rw [hcoeff]
    refine congrArg (((1 / t : ℝ) : ℂ) * ·) ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    have hA : (4 : ℝ) ^ 2 / (4 * t / Real.sqrt 23) = 4 * Real.sqrt 23 * (1 / t) := by
      field_simp [hs, ht.ne']
    have hB : (4 : ℝ) ^ 2 / (4 * Real.sqrt 23 * t) = 4 * (1 / t) / Real.sqrt 23 := by
      field_simp [hs, ht.ne']
    rw [hA, hB, mul_comm]
  have h2 : thetaQ₁ t = (1 / t) * thetaQ₁ (1 / t) :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using h1)
  rw [h2, one_div, mul_inv_cancel_left₀ ht.ne']

/-- Modular transformation `fTheta (1 / t) = t * fTheta t`. -/
theorem fTheta_inv {t : ℝ} (ht : 0 < t) : fTheta (1 / t) = t * fTheta t := by
  unfold fTheta
  rw [thetaQ₀_inv ht, thetaQ₁_inv ht]
  ring

/-! ## Section 5: Grouping by `n : ℕ` and exponential decay of `fTheta` -/

/-- The constant `c23 = 2π / √23 > 1`. -/
def c23 : ℝ := 2 * Real.pi / Real.sqrt 23

lemma c23_gt_one : 1 < c23 := by
  unfold c23
  have hs : Real.sqrt 23 < 5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpos : 0 < Real.sqrt 23 := Real.sqrt_pos.mpr (by norm_num)
  rw [one_lt_div hpos]
  linarith

lemma c23_pos : 0 < c23 := zero_lt_one.trans c23_gt_one

lemma summable_rQ₀_exp {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => (rQ₀ n : ℝ) * Real.exp (-c23 * (n : ℝ) * t)) := by
  have hsum := summable_thetaQ₀_term ht
  refine summable_of_sum_le
    (c := ∑' p : ℤ × ℤ, Real.exp (-2 * Real.pi * (Q₀ p.1 p.2 : ℝ) * t / Real.sqrt 23))
    (fun n => by positivity) fun s => ?_
  have hlhs : ∑ n ∈ s, (rQ₀ n : ℝ) * Real.exp (-c23 * (n : ℝ) * t) =
      ∑ p ∈ s.biUnion repSetQ₀, Real.exp (-2 * Real.pi * (Q₀ p.1 p.2 : ℝ) * t / Real.sqrt 23) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun n _ => ?_
      have : ∑ p ∈ repSetQ₀ n, Real.exp (-2 * Real.pi * (Q₀ p.1 p.2 : ℝ) * t / Real.sqrt 23) =
          ∑ _p ∈ repSetQ₀ n, Real.exp (-c23 * (n : ℝ) * t) :=
        Finset.sum_congr rfl fun p hp => by
          rw [mem_repSetQ₀.mp hp]; unfold c23; congr 1; push_cast; ring
      rw [this, Finset.sum_const, nsmul_eq_mul, rQ₀]
    · intro n₁ _ n₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 =>
        hne (by have e1 := mem_repSetQ₀.mp h1; have e2 := mem_repSetQ₀.mp h2; omega)
  rw [hlhs]
  exact hsum.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

lemma summable_rQ₁_exp {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => (rQ₁ n : ℝ) * Real.exp (-c23 * (n : ℝ) * t)) := by
  have hsum := summable_thetaQ₁_term ht
  refine summable_of_sum_le
    (c := ∑' p : ℤ × ℤ, Real.exp (-2 * Real.pi * (Q₁ p.1 p.2 : ℝ) * t / Real.sqrt 23))
    (fun n => by positivity) fun s => ?_
  have hlhs : ∑ n ∈ s, (rQ₁ n : ℝ) * Real.exp (-c23 * (n : ℝ) * t) =
      ∑ p ∈ s.biUnion repSetQ₁, Real.exp (-2 * Real.pi * (Q₁ p.1 p.2 : ℝ) * t / Real.sqrt 23) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun n _ => ?_
      have : ∑ p ∈ repSetQ₁ n, Real.exp (-2 * Real.pi * (Q₁ p.1 p.2 : ℝ) * t / Real.sqrt 23) =
          ∑ _p ∈ repSetQ₁ n, Real.exp (-c23 * (n : ℝ) * t) :=
        Finset.sum_congr rfl fun p hp => by
          rw [mem_repSetQ₁.mp hp]; unfold c23; congr 1; push_cast; ring
      rw [this, Finset.sum_const, nsmul_eq_mul, rQ₁]
    · intro n₁ _ n₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 =>
        hne (by have e1 := mem_repSetQ₁.mp h1; have e2 := mem_repSetQ₁.mp h2; omega)
  rw [hlhs]
  exact hsum.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

lemma thetaQ₀_eq_tsum_rQ₀ {t : ℝ} (ht : 0 < t) :
    thetaQ₀ t = ∑' n : ℕ, (rQ₀ n : ℝ) * Real.exp (-c23 * (n : ℝ) * t) := by
  let e : (Σ n : ℕ, {p : ℤ × ℤ // p ∈ repSetQ₀ n}) ≃ ℤ × ℤ :=
    { toFun := fun x => x.2.1
      invFun := fun p => ⟨(Q₀ p.1 p.2).toNat, ⟨p, mem_repSetQ₀.mpr (by
        have := Q₀_nonneg p.1 p.2; omega)⟩⟩
      left_inv := by
        rintro ⟨n, ⟨p, hp⟩⟩
        have hQ := mem_repSetQ₀.mp hp
        have hn : (Q₀ p.1 p.2).toNat = n := by omega
        cases hn; rfl
      right_inv := fun _ => rfl }
  have hsum_sig : Summable (fun x : Σ n : ℕ, {p : ℤ × ℤ // p ∈ repSetQ₀ n} =>
      Real.exp (-2 * Real.pi * (Q₀ x.2.1.1 x.2.1.2 : ℝ) * t / Real.sqrt 23)) :=
    (Equiv.summable_iff e).mpr (summable_thetaQ₀_term ht)
  rw [thetaQ₀, ← Equiv.tsum_eq e]
  simp only [e, Equiv.coe_fn_mk]
  rw [hsum_sig.tsum_sigma]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  have : ∑ p : {p : ℤ × ℤ // p ∈ repSetQ₀ n},
      Real.exp (-2 * Real.pi * (Q₀ p.1.1 p.1.2 : ℝ) * t / Real.sqrt 23) =
      ∑ _p : {p : ℤ × ℤ // p ∈ repSetQ₀ n}, Real.exp (-c23 * (n : ℝ) * t) :=
    Finset.sum_congr rfl fun p _ => by
      rw [mem_repSetQ₀.mp p.2]; unfold c23; congr 1; push_cast; ring
  rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, rQ₀]

lemma thetaQ₁_eq_tsum_rQ₁ {t : ℝ} (ht : 0 < t) :
    thetaQ₁ t = ∑' n : ℕ, (rQ₁ n : ℝ) * Real.exp (-c23 * (n : ℝ) * t) := by
  let e : (Σ n : ℕ, {p : ℤ × ℤ // p ∈ repSetQ₁ n}) ≃ ℤ × ℤ :=
    { toFun := fun x => x.2.1
      invFun := fun p => ⟨(Q₁ p.1 p.2).toNat, ⟨p, mem_repSetQ₁.mpr (by
        have := Q₁_nonneg p.1 p.2; omega)⟩⟩
      left_inv := by
        rintro ⟨n, ⟨p, hp⟩⟩
        have hQ := mem_repSetQ₁.mp hp
        have hn : (Q₁ p.1 p.2).toNat = n := by omega
        cases hn; rfl
      right_inv := fun _ => rfl }
  have hsum_sig : Summable (fun x : Σ n : ℕ, {p : ℤ × ℤ // p ∈ repSetQ₁ n} =>
      Real.exp (-2 * Real.pi * (Q₁ x.2.1.1 x.2.1.2 : ℝ) * t / Real.sqrt 23)) :=
    (Equiv.summable_iff e).mpr (summable_thetaQ₁_term ht)
  rw [thetaQ₁, ← Equiv.tsum_eq e]
  simp only [e, Equiv.coe_fn_mk]
  rw [hsum_sig.tsum_sigma]
  refine tsum_congr fun n => ?_
  rw [tsum_fintype]
  have : ∑ p : {p : ℤ × ℤ // p ∈ repSetQ₁ n},
      Real.exp (-2 * Real.pi * (Q₁ p.1.1 p.1.2 : ℝ) * t / Real.sqrt 23) =
      ∑ _p : {p : ℤ × ℤ // p ∈ repSetQ₁ n}, Real.exp (-c23 * (n : ℝ) * t) :=
    Finset.sum_congr rfl fun p _ => by
      rw [mem_repSetQ₁.mp p.2]; unfold c23; congr 1; push_cast; ring
  rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, rQ₁]

lemma summable_aCoeff_exp {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => aCoeff n * Real.exp (-c23 * (n : ℝ) * t)) := by
  have h0 := (summable_rQ₀_exp ht).div_const 2
  have h1 := (summable_rQ₁_exp ht).div_const 2
  exact (h0.sub h1).congr fun n => by rw [aCoeff_eq_sub_div_two]; ring

lemma fTheta_eq_tsum_aCoeff {t : ℝ} (ht : 0 < t) :
    fTheta t = ∑' n : ℕ, aCoeff n * Real.exp (-c23 * (n : ℝ) * t) := by
  unfold fTheta
  rw [thetaQ₀_eq_tsum_rQ₀ ht, thetaQ₁_eq_tsum_rQ₁ ht,
    ← Summable.tsum_sub (summable_rQ₀_exp ht) (summable_rQ₁_exp ht), ← tsum_div_const]
  refine tsum_congr fun n => ?_
  rw [aCoeff_eq_sub_div_two]; ring

/-- Exponential decay of `fTheta` on `[1/2, ∞)`. -/
lemma fTheta_decay :
    ∃ C > 0, ∀ t : ℝ, 1 / 2 ≤ t → |fTheta t| ≤ C * Real.exp (-c23 * t) := by
  have hS_sum : Summable (fun n : ℕ =>
      ((rQ₀ n : ℝ) + (rQ₁ n : ℝ)) * Real.exp (-c23 * (n : ℝ) * (1 / 2))) :=
    ((summable_rQ₀_exp (by norm_num : (0 : ℝ) < 1 / 2)).add
      (summable_rQ₁_exp (by norm_num : (0 : ℝ) < 1 / 2))).congr fun _ => by ring
  let fS : ℕ → ℝ := fun n => ((rQ₀ n : ℝ) + (rQ₁ n : ℝ)) * Real.exp (-c23 * (n : ℝ) * (1 / 2))
  have hS_pos : 0 < ∑' n : ℕ, fS n := by
    have h0 : 0 < fS 0 := by
      dsimp only [fS]
      rw [rQ₀_zero, rQ₁_zero]
      simp only [Nat.cast_one, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, mul_one]
      norm_num
    exact h0.trans_le (hS_sum.le_tsum 0 fun k _ =>
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
  refine ⟨(∑' n : ℕ, fS n) * Real.exp (c23 / 2), mul_pos hS_pos (Real.exp_pos _), fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  rw [fTheta_eq_tsum_aCoeff ht0]
  have hnorm_sum : Summable (fun n : ℕ => |aCoeff n * Real.exp (-c23 * (n : ℝ) * t)|) := by
    simpa only [Real.norm_eq_abs] using (summable_aCoeff_exp ht0).norm
  have hnorm : |∑' n : ℕ, aCoeff n * Real.exp (-c23 * (n : ℝ) * t)| ≤
      ∑' n : ℕ, |aCoeff n * Real.exp (-c23 * (n : ℝ) * t)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (summable_aCoeff_exp ht0).norm
  have hterm : ∀ n : ℕ,
      |aCoeff n * Real.exp (-c23 * (n : ℝ) * t)| ≤
        fS n * (Real.exp (c23 / 2) * Real.exp (-c23 * t)) := fun n => by
    dsimp only [fS]
    by_cases hn : n = 0
    · subst hn
      rw [aCoeff_zero, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-c23 * (n : ℝ) * t) ≤
          Real.exp (-c23 * (n : ℝ) * (1 / 2)) * (Real.exp (c23 / 2) * Real.exp (-c23 * t)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : (0 : ℝ) ≤ c23 * ((n : ℝ) - 1) * (t - 1 / 2) :=
          mul_nonneg (mul_nonneg c23_pos.le (by linarith)) (by linarith)
        linarith
      calc |aCoeff n| * Real.exp (-c23 * (n : ℝ) * t)
          ≤ ((rQ₀ n : ℝ) + (rQ₁ n : ℝ)) *
              (Real.exp (-c23 * (n : ℝ) * (1 / 2)) * (Real.exp (c23 / 2) * Real.exp (-c23 * t))) :=
            mul_le_mul (abs_aCoeff_le n) hexp (Real.exp_pos _).le
              (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        _ = _ := by ring
  have hle := hnorm.trans (Summable.tsum_le_tsum hterm hnorm_sum
    (hS_sum.mul_right (Real.exp (c23 / 2) * Real.exp (-c23 * t))))
  rw [tsum_mul_right, ← mul_assoc] at hle
  exact hle

lemma continuousOn_fTheta : ContinuousOn fTheta (Set.Ioi 0) := by
  intro t ht
  have ht' : (0 : ℝ) < t := ht
  have hmem : Set.Ici (t / 2) ∈ 𝓝 t := Ici_mem_nhds (by linarith)
  refine (ContinuousOn.continuousAt (s := Set.Ici (t / 2)) ?_ hmem).continuousWithinAt
  have hM : Summable (fun n : ℕ => |aCoeff n| * Real.exp (-c23 * (n : ℝ) * (t / 2))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((summable_rQ₀_exp (by linarith : 0 < t / 2)).add (summable_rQ₁_exp (by linarith : 0 < t / 2)))
    calc |aCoeff n| * Real.exp (-c23 * (n : ℝ) * (t / 2))
        ≤ ((rQ₀ n : ℝ) + (rQ₁ n : ℝ)) * Real.exp (-c23 * (n : ℝ) * (t / 2)) :=
          mul_le_mul_of_nonneg_right (abs_aCoeff_le n) (Real.exp_pos _).le
      _ = _ := by ring
  have hweier := tendstoUniformlyOn_tsum_nat hM
    (f := fun n (x : ℝ) => aCoeff n * Real.exp (-c23 * (n : ℝ) * x))
    (s := Set.Ici (t / 2)) fun n x hx => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Real.exp_le_exp.mpr
      have hx' : t / 2 ≤ x := hx
      have hnn : 0 ≤ c23 * (n : ℝ) := mul_nonneg c23_pos.le (Nat.cast_nonneg n)
      nlinarith
  have hu : TendstoUniformlyOn
      (fun N (x : ℝ) => ∑ n ∈ Finset.range N, aCoeff n * Real.exp (-c23 * (n : ℝ) * x))
      fTheta atTop (Set.Ici (t / 2)) :=
    hweier.congr_right fun x hx => (fTheta_eq_tsum_aCoeff (by have : t / 2 ≤ x := hx; linarith)).symm
  exact hu.continuousOn ((Eventually.of_forall fun N =>
    (show Continuous (fun x : ℝ => ∑ n ∈ Finset.range N, aCoeff n * Real.exp (-c23 * (n : ℝ) * x))
      by fun_prop).continuousOn).frequently)

/-! ## Section 6: Completed L-function `Lambda`, functional equation, growth, and `LFun` -/

/-- The completed L-function `Λ(s) = ∫₁^∞ fTheta(t) (t^(s-1) + t^(-s)) dt`. -/
def Lambda (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (1 : ℝ), (fTheta t : ℂ) * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (-s))

lemma Lambda_one_sub (s : ℂ) : Lambda (1 - s) = Lambda s := by
  unfold Lambda
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have h1 : (1 - s) - 1 = -s := by ring
  have h2 : -(1 - s) = s - 1 := by ring
  rw [h1, h2, add_comm]

private lemma ofReal_cpow_conj {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (t : ℂ) ^ conj z = conj ((t : ℂ) ^ z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    ← Complex.exp_conj, map_mul, ← Complex.ofReal_log ht.le, Complex.conj_ofReal]

lemma Lambda_conj (s : ℂ) : Lambda (conj s) = conj (Lambda s) := by
  unfold Lambda
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
  rw [map_mul, map_add, Complex.conj_ofReal, ← ofReal_cpow_conj ht0, ← ofReal_cpow_conj ht0]
  simp only [map_sub, map_one, map_neg]

/-- Helper: `t^R * exp(-c23 * t)` is integrable on `Ioi 1` for every `R : ℝ`. -/
lemma integrableOn_rpow_exp_Ioi (R : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ R * Real.exp (-c23 * t)) (Set.Ioi (1 : ℝ)) := by
  let M : ℕ := max 0 (⌈R⌉₊ + 1)
  have hM : R ≤ (M : ℝ) := by
    have : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have : (⌈R⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 0 _)
    linarith
  have hgamma := Real.GammaIntegral_convergent (show (0 : ℝ) < (M : ℝ) + 1 by positivity)
  have hscale : IntegrableOn (fun t : ℝ => Real.exp (-c23 * t) * t ^ (M : ℝ)) (Set.Ioi (0 : ℝ)) := by
    have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u) * u ^ ((M : ℝ) + 1 - 1)) (0 : ℝ) c23_pos).mpr (by
        simpa [mul_zero] using hgamma)
    refine IntegrableOn.congr_fun (hcomp.const_mul (c23 ^ (M : ℝ))⁻¹) (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    simp only [add_sub_cancel_right, Real.mul_rpow c23_pos.le ht0.le]
    have hne : c23 ^ (M : ℝ) ≠ 0 := (Real.rpow_pos_of_pos c23_pos _).ne'
    field_simp [hne]
  have hsub := hscale.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  refine hsub.mono' (ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi) ?_
  · have ht0 : 0 < t := zero_lt_one.trans ht
    exact ((continuousAt_id.rpow_const (Or.inl ht0.ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1 hM) (Real.exp_pos _).le

/-- `Lambda` is entire (`Differentiable ℂ Lambda`). -/
theorem Lambda_differentiable : Differentiable ℂ Lambda := by
  obtain ⟨Cf, hCf, hdec⟩ := fTheta_decay
  intro s₀
  let R : ℝ := |s₀.re| + 2
  let bound : ℝ → ℝ := fun t => Cf * (2 * t ^ (R + 1)) * Real.exp (-c23 * t)
  have hbound_int : IntegrableOn bound (Set.Ioi (1 : ℝ)) := by
    have : bound = fun t => (2 * Cf) * (t ^ (R + 1) * Real.exp (-c23 * t)) := by ext t; dsimp [bound]; ring
    rw [this]; exact (integrableOn_rpow_exp_Ioi (R + 1)).const_mul (2 * Cf)
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable
      (fun t : ℝ => (fTheta t : ℂ) * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (-s)))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    Eventually.of_forall fun s => ContinuousOn.aestronglyMeasurable (fun t ht => by
      have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
      have h1 : ContinuousAt (fun x : ℝ => (fTheta x : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp (continuousOn_fTheta.continuousAt (Ioi_mem_nhds ht0))
      have h2 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (s - 1)) t :=
        ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const (Or.inl (by simpa using ht0))
      have h3 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-s)) t :=
        ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const (Or.inl (by simpa using ht0))
      exact (h1.mul (h2.add h3)).continuousWithinAt) measurableSet_Ioi
  have hF_int : IntegrableOn
      (fun t : ℝ => (fTheta t : ℂ) * ((t : ℂ) ^ (s₀ - 1) + (t : ℂ) ^ (-s₀))) (Set.Ioi (1 : ℝ)) := by
    refine hbound_int.mono' (hF_meas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hdec t (by linarith)
    have h2 : ‖(t : ℂ) ^ (s₀ - 1) + (t : ℂ) ^ (-s₀)‖ ≤ 2 * t ^ (R + 1) := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have ha : (s₀ - 1).re ≤ R + 1 := by simp [R]; linarith [le_abs_self s₀.re]
      have hb : (-s₀).re ≤ R + 1 := by simp [R]; linarith [neg_le_abs s₀.re]
      linarith [Real.rpow_le_rpow_of_exponent_le ht1 ha, Real.rpow_le_rpow_of_exponent_le ht1 hb]
    calc |fTheta t| * ‖(t : ℂ) ^ (s₀ - 1) + (t : ℂ) ^ (-s₀)‖
        ≤ (Cf * Real.exp (-c23 * t)) * (2 * t ^ (R + 1)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = bound t := by dsimp [bound]; ring
  have hderiv : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ∀ s ∈ Metric.ball s₀ 1,
        HasDerivAt (fun z : ℂ => (fTheta t : ℂ) * ((t : ℂ) ^ (z - 1) + (t : ℂ) ^ (-z)))
          ((fTheta t : ℂ) * ((t : ℂ) ^ (s - 1) * (Real.log t : ℂ) -
            (t : ℂ) ^ (-s) * (Real.log t : ℂ))) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hlog : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log ht0.le).symm
    have hd1 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (z - 1)) ((t : ℂ) ^ (s - 1) * (Real.log t : ℂ)) s := by
      have := ((hasDerivAt_id s).sub_const 1).const_cpow (Or.inl hne)
      simpa [hlog] using this
    have hd2 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-z)) (-((t : ℂ) ^ (-s) * (Real.log t : ℂ))) s := by
      have := (hasDerivAt_neg s).const_cpow (Or.inl hne)
      simpa [hlog] using this
    simpa [sub_eq_add_neg] using (hd1.add hd2).const_mul (fTheta t : ℂ)
  have hderiv_meas : AEStronglyMeasurable
      (fun t : ℝ => (fTheta t : ℂ) * ((t : ℂ) ^ (s₀ - 1) * (Real.log t : ℂ) -
        (t : ℂ) ^ (-s₀) * (Real.log t : ℂ))) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    ContinuousOn.aestronglyMeasurable (fun t ht => by
      have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
      have h1 : ContinuousAt (fun x : ℝ => (fTheta x : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp (continuousOn_fTheta.continuousAt (Ioi_mem_nhds ht0))
      have h2 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (s₀ - 1)) t :=
        ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const (Or.inl (by simpa using ht0))
      have h3 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ (-s₀)) t :=
        ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const (Or.inl (by simpa using ht0))
      have h4 : ContinuousAt (fun x : ℝ => (Real.log x : ℂ)) t :=
        Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht0.ne')
      exact (h1.mul ((h2.mul h4).sub (h3.mul h4))).continuousWithinAt) measurableSet_Ioi
  have hderiv_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ∀ s ∈ Metric.ball s₀ 1,
        ‖(fTheta t : ℂ) * ((t : ℂ) ^ (s - 1) * (Real.log t : ℂ) -
          (t : ℂ) ^ (-s) * (Real.log t : ℂ))‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    have hre : |s.re| ≤ R := by
      have hdist : ‖s - s₀‖ < 1 := mem_ball_iff_norm.mp hs
      have h1 : |s.re - s₀.re| < 1 := (Complex.abs_re_le_norm (s - s₀)).trans_lt hdist
      have := abs_sub_abs_le_abs_sub s.re s₀.re
      dsimp [R]; linarith
    have hlog : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hdec t (by linarith)
    have htR1 : t ^ R * t = t ^ (R + 1) := by
      rw [Real.rpow_add ht0 R 1, Real.rpow_one]
    have h2 : ‖(t : ℂ) ^ (s - 1) * (Real.log t : ℂ) - (t : ℂ) ^ (-s) * (Real.log t : ℂ)‖ ≤
        2 * t ^ (R + 1) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog_nn,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have ha : (s - 1).re ≤ R := by simp; linarith [le_abs_self s.re]
      have hb : (-s).re ≤ R := by simp; linarith [neg_le_abs s.re]
      have htr1 : t ^ (s - 1).re * Real.log t ≤ t ^ (R + 1) :=
        (mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht1 ha) hlog hlog_nn (by positivity)).trans_eq htR1
      have htr2 : t ^ (-s).re * Real.log t ≤ t ^ (R + 1) :=
        (mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht1 hb) hlog hlog_nn (by positivity)).trans_eq htR1
      linarith
    calc |fTheta t| * ‖(t : ℂ) ^ (s - 1) * (Real.log t : ℂ) - (t : ℂ) ^ (-s) * (Real.log t : ℂ)‖
        ≤ (Cf * Real.exp (-c23 * t)) * (2 * t ^ (R + 1)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = bound t := by dsimp [bound]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ one_pos)
    hF_meas hF_int hderiv_meas hderiv_bound hbound_int hderiv).2.differentiableAt

/-- Order-1 growth bound for `Lambda`: `‖Lambda s‖ ≤ C * exp(2 * ‖s‖ * log(‖s‖ + 2))`. -/
theorem Lambda_growth :
    ∃ C > 0, ∀ s : ℂ, ‖Lambda s‖ ≤ C * Real.exp (2 * ‖s‖ * Real.log (‖s‖ + 2)) := by
  obtain ⟨Cf, hCf, hdec⟩ := fTheta_decay
  refine ⟨2 * Cf, by positivity, fun s => ?_⟩
  let m : ℕ := ⌈‖s‖⌉₊
  have hm : ‖s‖ ≤ (m : ℝ) := Nat.le_ceil ‖s‖
  have hm_lt : (m : ℝ) < ‖s‖ + 1 := Nat.ceil_lt_add_one (norm_nonneg s)
  have h1 : ‖Lambda s‖ ≤ ∫ t in Set.Ioi (1 : ℝ), (2 * Cf) * (t ^ (m : ℝ) * Real.exp (-t)) := by
    unfold Lambda
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun t ht => ?_
    · exact ((integrableOn_rpow_exp_Ioi (m : ℝ)).const_mul (2 * Cf)).mono' (ContinuousOn.aestronglyMeasurable
        (fun x hx => by
          have hx0 : 0 < x := zero_lt_one.trans hx
          have hc1 : ContinuousAt (fun y : ℝ => (fTheta y : ℂ)) x :=
            Complex.continuous_ofReal.continuousAt.comp (continuousOn_fTheta.continuousAt (Ioi_mem_nhds hx0))
          have hc2 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (s - 1)) x :=
            ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const (Or.inl (by simpa using hx0))
          have hc3 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (-s)) x :=
            ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const (Or.inl (by simpa using hx0))
          exact (hc1.mul (hc2.add hc3)).norm.continuousWithinAt) measurableSet_Ioi) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
          have hx0 : 0 < x := zero_lt_one.trans hx
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hfx := hdec x (by linarith)
          have hpow : ‖(x : ℂ) ^ (s - 1) + (x : ℂ) ^ (-s)‖ ≤ 2 * x ^ (m : ℝ) := by
            refine (norm_add_le _ _).trans ?_
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
            have ha : (s - 1).re ≤ (m : ℝ) := by
              simp; linarith [(Complex.abs_re_le_norm s).trans hm, le_abs_self s.re]
            have hb : (-s).re ≤ (m : ℝ) := by
              simp; linarith [(Complex.abs_re_le_norm s).trans hm, neg_le_abs s.re]
            linarith [Real.rpow_le_rpow_of_exponent_le hx1 ha, Real.rpow_le_rpow_of_exponent_le hx1 hb]
          calc |fTheta x| * ‖(x : ℂ) ^ (s - 1) + (x : ℂ) ^ (-s)‖
              ≤ (Cf * Real.exp (-c23 * x)) * (2 * x ^ (m : ℝ)) :=
                mul_le_mul hfx hpow (norm_nonneg _) (by positivity)
            _ = (2 * Cf) * (x ^ (m : ℝ) * Real.exp (-c23 * x)) := by ring)
    · have hg := Real.GammaIntegral_convergent (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
      have h2 : IntegrableOn (fun t : ℝ => t ^ (m : ℝ) * Real.exp (-t)) (Set.Ioi (1 : ℝ)) :=
        (hg.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun (fun t _ => by simp [mul_comm]) measurableSet_Ioi
      exact h2.const_mul (2 * Cf)
    · have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hft := hdec t (by linarith)
      have hexp : Real.exp (-c23 * t) ≤ Real.exp (-t) :=
        Real.exp_le_exp.mpr (by nlinarith [c23_gt_one])
      have hpow : ‖(t : ℂ) ^ (s - 1) + (t : ℂ) ^ (-s)‖ ≤ 2 * t ^ (m : ℝ) := by
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        have ha : (s - 1).re ≤ (m : ℝ) := by
          simp; linarith [(Complex.abs_re_le_norm s).trans hm, le_abs_self s.re]
        have hb : (-s).re ≤ (m : ℝ) := by
          simp; linarith [(Complex.abs_re_le_norm s).trans hm, neg_le_abs s.re]
        linarith [Real.rpow_le_rpow_of_exponent_le ht1 ha, Real.rpow_le_rpow_of_exponent_le ht1 hb]
      calc |fTheta t| * ‖(t : ℂ) ^ (s - 1) + (t : ℂ) ^ (-s)‖
          ≤ (Cf * Real.exp (-t)) * (2 * t ^ (m : ℝ)) :=
            mul_le_mul (hft.trans (mul_le_mul_of_nonneg_left hexp hCf.le)) hpow (norm_nonneg _) (by positivity)
        _ = (2 * Cf) * (t ^ (m : ℝ) * Real.exp (-t)) := by ring
  have h2 : ∫ t in Set.Ioi (1 : ℝ), (2 * Cf) * (t ^ (m : ℝ) * Real.exp (-t)) ≤
      (2 * Cf) * (m.factorial : ℝ) := by
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hg := Real.GammaIntegral_convergent (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
    have hgi : IntegrableOn (fun t : ℝ => t ^ (m : ℝ) * Real.exp (-t)) (Set.Ioi (0 : ℝ)) :=
      hg.congr_fun (fun t _ => by simp [mul_comm]) measurableSet_Ioi
    have heq : (m.factorial : ℝ) = ∫ t in Set.Ioi (0 : ℝ), t ^ (m : ℝ) * Real.exp (-t) := by
      rw [← Real.Gamma_nat_eq_factorial m, Real.Gamma_eq_integral (by positivity)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp [mul_comm]
    rw [heq]
    refine setIntegral_mono_set hgi ?_ (Filter.Eventually.of_forall fun _ h => Set.Ioi_subset_Ioi zero_le_one h)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    exact mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le
  have h3 : (m.factorial : ℝ) ≤ Real.exp (2 * ‖s‖ * Real.log (‖s‖ + 2)) := by
    by_cases hm0 : m = 0
    · rw [hm0, Nat.factorial_zero, Nat.cast_one]
      exact Real.one_le_exp (mul_nonneg (by positivity) (Real.log_nonneg (by linarith [norm_nonneg s])))
    · by_cases hm1' : m = 1
      · rw [hm1', Nat.factorial_one, Nat.cast_one]
        exact Real.one_le_exp (mul_nonneg (by positivity) (Real.log_nonneg (by linarith [norm_nonneg s])))
      · have hfac : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
        have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm0)
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
        have hs1 : (1 : ℝ) ≤ ‖s‖ := by linarith
        have hm_le : (m : ℝ) ≤ 2 * ‖s‖ := by linarith
        have hlog_le : Real.log (m : ℝ) ≤ Real.log (‖s‖ + 2) :=
          Real.log_le_log (by linarith) (by linarith)
        calc (m.factorial : ℝ)
            ≤ (m : ℝ) ^ m := hfac
          _ = Real.exp ((m : ℝ) * Real.log (m : ℝ)) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
          _ ≤ Real.exp (2 * ‖s‖ * Real.log (‖s‖ + 2)) :=
              Real.exp_le_exp.mpr (mul_le_mul hm_le hlog_le (Real.log_nonneg hm1) (by positivity))
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))

private lemma inv_image_Ioi_one : (fun t : ℝ => t⁻¹) '' Set.Ioi (1 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext x; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨inv_pos.mpr (zero_lt_one.trans ht), inv_lt_one_of_one_lt₀ ht⟩
  · rintro ⟨hx0, hx1⟩
    exact ⟨x⁻¹, one_lt_inv₀ hx0 |>.mpr hx1, inv_inv x⟩

private lemma integral_Ioo_zero_one_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    (∫ t in Set.Ioo (0 : ℝ) 1, g t) = ∫ t in Set.Ioi (1 : ℝ), (t⁻¹ ^ 2) • g t⁻¹ := by
  have hd : ∀ x ∈ Set.Ioi (1 : ℝ), HasDerivWithinAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) (Set.Ioi 1) x :=
    fun x hx => (hasDerivAt_inv (zero_lt_one.trans hx).ne').hasDerivWithinAt
  have hinj : Set.InjOn (fun t : ℝ => t⁻¹) (Set.Ioi (1 : ℝ)) :=
    fun _ _ _ _ h => inv_injective h
  rw [← inv_image_Ioi_one, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
  rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (t ^ 2)⁻¹), inv_pow]

private lemma integrableOn_Ioo_zero_one_inv_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    IntegrableOn g (Set.Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun t : ℝ => (t⁻¹ ^ 2) • g t⁻¹) (Set.Ioi (1 : ℝ)) := by
  have hd : ∀ x ∈ Set.Ioi (1 : ℝ), HasDerivWithinAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) (Set.Ioi 1) x :=
    fun x hx => (hasDerivAt_inv (zero_lt_one.trans hx).ne').hasDerivWithinAt
  have hinj : Set.InjOn (fun t : ℝ => t⁻¹) (Set.Ioi (1 : ℝ)) :=
    fun _ _ _ _ h => inv_injective h
  rw [← inv_image_Ioi_one, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj]
  refine integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
  rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (t ^ 2)⁻¹), inv_pow]

/-- Mellin representation of `Lambda s` for `1 < s.re`:
`Lambda s = (√23 / (2π))^s * Γ(s) * LSeries aCoeff s`. -/
theorem Lambda_eq_mellin {s : ℂ} (hs : 1 < s.re) :
    Lambda s = ((c23⁻¹ : ℝ) : ℂ) ^ s * Complex.Gamma s * LSeries (fun n => (aCoeff n : ℂ)) s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have h1 : (∫ t in Set.Ioi (0 : ℝ), (fTheta t : ℂ) * (t : ℂ) ^ (s - 1)) = Lambda s := by
    have hIoi1_int : IntegrableOn (fun t : ℝ => (fTheta t : ℂ) * (t : ℂ) ^ (s - 1)) (Set.Ioi (1 : ℝ)) := by
      obtain ⟨Cf, _, hdec⟩ := fTheta_decay
      refine ((integrableOn_rpow_exp_Ioi (s.re - 1)).const_mul Cf).mono' (ContinuousOn.aestronglyMeasurable
        (fun t ht => by
          have ht0 : 0 < t := zero_lt_one.trans ht
          exact ((Complex.continuous_ofReal.continuousAt.comp
            (continuousOn_fTheta.continuousAt (Ioi_mem_nhds ht0))).mul
            (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
              (Or.inl (by simpa using ht0)))).continuousWithinAt) measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1 : ℝ) < t := ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [sub_re, one_re]
      have := mul_le_mul_of_nonneg_right (hdec t (by linarith)) (Real.rpow_nonneg ht0.le (s.re - 1))
      linarith [show Cf * Real.exp (-c23 * t) * t ^ (s.re - 1) = Cf * (t ^ (s.re - 1) * Real.exp (-c23 * t)) by ring]
    have hIoi1_neg_int : IntegrableOn (fun t : ℝ => (fTheta t : ℂ) * (t : ℂ) ^ (-s)) (Set.Ioi (1 : ℝ)) := by
      obtain ⟨Cf, _, hdec⟩ := fTheta_decay
      refine ((integrableOn_rpow_exp_Ioi (-s.re)).const_mul Cf).mono' (ContinuousOn.aestronglyMeasurable
        (fun t ht => by
          have ht0 : 0 < t := zero_lt_one.trans ht
          exact ((Complex.continuous_ofReal.continuousAt.comp
            (continuousOn_fTheta.continuousAt (Ioi_mem_nhds ht0))).mul
            (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
              (Or.inl (by simpa using ht0)))).continuousWithinAt) measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1 : ℝ) < t := ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [neg_re]
      have := mul_le_mul_of_nonneg_right (hdec t (by linarith)) (Real.rpow_nonneg ht0.le (-s.re))
      linarith [show Cf * Real.exp (-c23 * t) * t ^ (-s.re) = Cf * (t ^ (-s.re) * Real.exp (-c23 * t)) by ring]
    have hinv_fun : ∀ t ∈ Set.Ioi (1 : ℝ),
        (t⁻¹ ^ 2) • ((fTheta t⁻¹ : ℂ) * ((t⁻¹ : ℝ) : ℂ) ^ (s - 1)) =
        (fTheta t : ℂ) * (t : ℂ) ^ (-s) := fun t ht => by
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hf : fTheta t⁻¹ = t * fTheta t := by simpa [one_div] using fTheta_inv ht0
      rw [hf, Complex.ofReal_mul, real_smul]
      have hpow : ((t⁻¹ : ℝ) : ℂ) ^ (s - 1) = (t : ℂ) ^ (1 - s) := by
        rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
        simp only [Complex.arg_ofReal_of_nonneg ht0.le, Real.pi_ne_zero.symm, ite_false]
        rw [← Complex.cpow_neg]
        congr 1; ring
      rw [hpow]
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have hcomb : ((t⁻¹ ^ 2 : ℝ) : ℂ) * ((t : ℂ) * (fTheta t : ℂ) * (t : ℂ) ^ (1 - s)) =
          (fTheta t : ℂ) * ((t : ℂ) ^ (-1 : ℂ) * (t : ℂ) ^ (1 - s)) := by
        rw [Complex.cpow_neg_one]; push_cast; field_simp [htC]
      rw [hcomb, ← Complex.cpow_add _ _ htC]; congr 2; ring
    have hinv_eq : (∫ t in Set.Ioo (0 : ℝ) 1, (fTheta t : ℂ) * (t : ℂ) ^ (s - 1)) =
        ∫ t in Set.Ioi (1 : ℝ), (fTheta t : ℂ) * (t : ℂ) ^ (-s) := by
      rw [integral_Ioo_zero_one_inv]
      exact setIntegral_congr_fun measurableSet_Ioi hinv_fun
    have hIoo_int : IntegrableOn (fun t : ℝ => (fTheta t : ℂ) * (t : ℂ) ^ (s - 1)) (Set.Ioo (0 : ℝ) 1) :=
      (integrableOn_Ioo_zero_one_inv_iff _).mpr
        (hIoi1_neg_int.congr_fun (fun t ht => (hinv_fun t ht).symm) measurableSet_Ioi)
    have hsplit : (Set.Ioi (0 : ℝ)) =ᵐ[volume] (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ)) := by
      have hdiff : Set.Ioi (0 : ℝ) \ (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ)) = {1} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hx, hnot⟩; push Not at hnot; linarith [hnot.1 hx, hnot.2]
        · rintro rfl; simp
      have hsub : Set.Ioo (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) :=
        Set.union_subset (fun _ h => h.1) (Set.Ioi_subset_Ioi zero_le_one)
      rw [MeasureTheory.ae_eq_set]
      constructor
      · rw [hdiff]; simp
      · rw [Set.sdiff_eq_empty.mpr hsub]; simp
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 => (Set.mem_Ioo.mp hx1).2.not_gt (Set.mem_Ioi.mp hx2)
    rw [setIntegral_congr_set hsplit, setIntegral_union hdisj measurableSet_Ioi hIoo_int hIoi1_int,
      hinv_eq, ← integral_add hIoi1_neg_int hIoi1_int]
    unfold Lambda
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  -- Step 2: Expand `fTheta t = ∑' n, aCoeff n * exp(-c23 * n * t)` and swap `∫` and `∑'`.
  have h2 : (∫ t in Set.Ioi (0 : ℝ), (fTheta t : ℂ) * (t : ℂ) ^ (s - 1)) =
      ∑' n : ℕ, ∫ t in Set.Ioi (0 : ℝ),
        ((aCoeff n * Real.exp (-c23 * (n : ℝ) * t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := by
    have hterm_int : ∀ n : ℕ, IntegrableOn
        (fun t : ℝ => ((aCoeff n * Real.exp (-c23 * (n : ℝ) * t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1))
        (Set.Ioi (0 : ℝ)) := fun n => by
      by_cases hn : n = 0
      · subst hn; simp [aCoeff_zero]
      · have hcn : 0 < c23 * (n : ℝ) := mul_pos c23_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        have hg := Complex.GammaIntegral_convergent hs0
        have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
          (fun u : ℝ => Complex.exp (-u) * (u : ℂ) ^ (s - 1)) (0 : ℝ) hcn).mpr (by
            simpa [mul_zero] using hg)
        have hint := hcomp.const_mul ((aCoeff n : ℂ) * (((c23 * (n : ℝ) : ℝ) : ℂ) ^ (s - 1))⁻¹)
        refine IntegrableOn.congr_fun hint (fun t ht => ?_) measurableSet_Ioi
        have ht0 : 0 < t := ht
        rw [Complex.ofReal_mul (c23 * (n : ℝ)) t, Complex.mul_cpow_ofReal_nonneg hcn.le ht0.le]
        have hne : ((c23 : ℂ) * ((n : ℝ) : ℂ)) ^ (s - 1) ≠ 0 := by
          rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h0
          exact absurd (Complex.ofReal_eq_zero.mp (by simpa [Complex.ofReal_mul] using h0)) hcn.ne'
        simp only [Complex.ofReal_mul, Complex.ofReal_exp]
        have hexp : Complex.exp (-((c23 : ℂ) * ((n : ℝ) : ℂ) * (t : ℂ))) =
            Complex.exp (((-c23 : ℝ) : ℂ) * ((n : ℝ) : ℂ) * (t : ℂ)) := by
          congr 1; push_cast; ring
        rw [hexp]; field_simp [hne]
    have hnorm_sum : Summable (fun n : ℕ =>
        ∫ t in Set.Ioi (0 : ℝ),
          ‖((aCoeff n * Real.exp (-c23 * (n : ℝ) * t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)‖) := by
      have hterm_norm : ∀ n : ℕ,
          (∫ t in Set.Ioi (0 : ℝ),
            ‖((aCoeff n * Real.exp (-c23 * (n : ℝ) * t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)‖) =
          if n = 0 then 0 else
            |aCoeff n| * (c23 ^ (-s.re) * Real.Gamma s.re) * (n : ℝ) ^ (-s.re) := fun n => by
        by_cases hn : n = 0
        · subst hn; simp [aCoeff_zero]
        · rw [ite_eq_right hn]
          have hcn : 0 < c23 * (n : ℝ) := mul_pos c23_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
          have hcong : ∫ t in Set.Ioi (0 : ℝ),
              ‖((aCoeff n * Real.exp (-c23 * (n : ℝ) * t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)‖ =
              |aCoeff n| * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c23 * (n : ℝ)) * t) * t ^ (s.re - 1) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
            have ht0 : 0 < t := ht
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos ht0]
            simp only [sub_re, one_re]; ring_nf
          rw [hcong]
          have hscale : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c23 * (n : ℝ)) * t) * t ^ (s.re - 1)) =
              (c23 * (n : ℝ)) ^ (-s.re) * Real.Gamma s.re := by
            rw [Real.Gamma_eq_integral hs0]
            have hchg := MeasureTheory.integral_comp_mul_left_Ioi
              (fun u : ℝ => Real.exp (-u) * u ^ (s.re - 1)) (0 : ℝ) hcn
            rw [mul_zero] at hchg
            have h1' : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c23 * (n : ℝ) * t)) * (c23 * (n : ℝ) * t) ^ (s.re - 1)) =
                (c23 * (n : ℝ)) ^ (s.re - 1) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c23 * (n : ℝ)) * t) * t ^ (s.re - 1) := by
              rw [← integral_const_mul]
              refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
              have ht0 : 0 < t := ht
              rw [Real.mul_rpow hcn.le ht0.le]; ring_nf
            rw [h1'] at hchg
            have hinv : (c23 * (n : ℝ)) ^ (-s.re) = ((c23 * (n : ℝ)) ^ (s.re - 1))⁻¹ * (c23 * (n : ℝ))⁻¹ := by
              rw [← Real.rpow_neg hcn.le, ← Real.rpow_neg_one (c23 * (n : ℝ)), ← Real.rpow_add hcn]
              congr 1; ring
            rw [smul_eq_mul] at hchg
            have hne : (c23 * (n : ℝ)) ^ (s.re - 1) ≠ 0 := (Real.rpow_pos_of_pos hcn _).ne'
            have := congrArg (fun x => ((c23 * (n : ℝ)) ^ (s.re - 1))⁻¹ * x) hchg
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at this
            rw [this, hinv]; ring
          rw [hscale, Real.mul_rpow c23_pos.le (Nat.cast_nonneg n)]; ring
      simp_rw [hterm_norm]
      have hGpos : 0 ≤ c23 ^ (-s.re) * Real.Gamma s.re :=
        mul_nonneg (Real.rpow_nonneg c23_pos.le _) (Real.Gamma_pos_of_pos hs0).le
      have h0 := (summable_rQ₀_rpow hs).add (summable_rQ₁_rpow hs)
      refine Summable.of_nonneg_of_le (fun n => by
        by_cases hn : n = 0
        · simp [hn]
        · rw [ite_eq_right hn]
          exact mul_nonneg (mul_nonneg (abs_nonneg _) hGpos) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
        (fun n => ?_) (h0.mul_left (c23 ^ (-s.re) * Real.Gamma s.re))
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ite_false]
        calc |aCoeff n| * (c23 ^ (-s.re) * Real.Gamma s.re) * (n : ℝ) ^ (-s.re)
            ≤ ((rQ₀ n : ℝ) + (rQ₁ n : ℝ)) * (c23 ^ (-s.re) * Real.Gamma s.re) * (n : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_aCoeff_le n) hGpos) (by positivity)
          _ = c23 ^ (-s.re) * Real.Gamma s.re *
                ((rQ₀ n : ℝ) * (n : ℝ) ^ (-s.re) + (rQ₁ n : ℝ) * (n : ℝ) ^ (-s.re)) := by ring
    have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hnorm_sum
    rw [hswap]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [fTheta_eq_tsum_aCoeff ht, Complex.ofReal_tsum, ← tsum_mul_right]
  -- Step 3: Evaluate each `n`-th Mellin integral.
  have h3 : ∀ n : ℕ,
      (∫ t in Set.Ioi (0 : ℝ),
        ((aCoeff n * Real.exp (-c23 * (n : ℝ) * t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) =
      ((c23⁻¹ : ℝ) : ℂ) ^ s * Complex.Gamma s * LSeries.term (fun k => (aCoeff k : ℂ)) s n := fun n => by
    by_cases hn : n = 0
    · subst hn; simp [aCoeff_zero, LSeries.term]
    · have hcn : 0 < c23 * (n : ℝ) := mul_pos c23_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      have hscale : (∫ t in Set.Ioi (0 : ℝ),
          Complex.exp (-((c23 * (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1)) =
          (((c23 * (n : ℝ) : ℝ) : ℂ) ^ s)⁻¹ * Complex.Gamma s := by
        rw [Complex.Gamma_eq_integral hs0, Complex.GammaIntegral]
        have hchg := MeasureTheory.integral_comp_mul_left_Ioi
          (fun u : ℝ => Complex.exp (-u) * (u : ℂ) ^ (s - 1)) (0 : ℝ) hcn
        rw [mul_zero] at hchg
        have h1' : (∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((c23 * (n : ℝ) * t : ℝ) : ℂ)) * ((c23 * (n : ℝ) * t : ℝ) : ℂ) ^ (s - 1)) =
            ((c23 * (n : ℝ) : ℝ) : ℂ) ^ (s - 1) *
              ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((c23 * (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 < t := ht
          rw [Complex.ofReal_mul (c23 * (n : ℝ)) t, Complex.mul_cpow_ofReal_nonneg hcn.le ht0.le]
          push_cast; ring
        rw [h1'] at hchg
        have hne1 : ((c23 * (n : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcn.ne'
        have hne2 : ((c23 * (n : ℝ) : ℝ) : ℂ) ^ (s - 1) ≠ 0 := by
          rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h hne1
        have hcp : ((c23 * (n : ℝ) : ℝ) : ℂ) ^ s =
            ((c23 * (n : ℝ) : ℝ) : ℂ) * ((c23 * (n : ℝ) : ℝ) : ℂ) ^ (s - 1) := by
          conv_lhs => rw [show s = 1 + (s - 1) by ring]
          rw [Complex.cpow_add _ _ hne1, Complex.cpow_one]
        have hGint : (∫ x in Set.Ioi (0 : ℝ), Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (s - 1)) =
            ∫ x in Set.Ioi (0 : ℝ), ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) :=
          setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [Complex.ofReal_exp, Complex.ofReal_neg]
        have := congrArg (fun z => (((c23 * (n : ℝ) : ℝ) : ℂ) ^ (s - 1))⁻¹ * z) hchg
        dsimp [real_smul] at this
        rw [← mul_assoc, inv_mul_cancel₀ hne2, one_mul, hGint] at this
        rw [this, hcp, mul_inv]; push_cast; ring
      have hrew : (∫ t in Set.Ioi (0 : ℝ),
          ((aCoeff n * Real.exp (-c23 * (n : ℝ) * t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) =
          (aCoeff n : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
            Complex.exp (-((c23 * (n : ℝ) : ℝ) : ℂ) * (t : ℂ)) * (t : ℂ) ^ (s - 1) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc]
        congr 2; push_cast; ring
      rw [hrew, hscale, LSeries.term, ite_eq_right hn,
        Complex.ofReal_mul c23 (n : ℝ), Complex.mul_cpow_ofReal_nonneg c23_pos.le (Nat.cast_nonneg n),
        mul_inv]
      have hcinv : ((c23⁻¹ : ℝ) : ℂ) ^ s = ((c23 : ℂ) ^ s)⁻¹ := by
        rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
        simp only [Complex.arg_ofReal_of_nonneg c23_pos.le, Real.pi_ne_zero.symm, ite_false]
      rw [hcinv]; push_cast; ring
  rw [← h1, h2]
  simp_rw [h3, tsum_mul_left]
  rfl

/-- The entire L-function `L(s, χ) = Λ(s) * c23^s * Γ(s)⁻¹`, defined globally via `Gammaℝ⁻¹`. -/
def LFun (s : ℂ) : ℂ :=
  Lambda s * (c23 : ℂ) ^ s * (2 * (2 * (Real.pi : ℂ)) ^ (-s) * (s.Gammaℝ⁻¹ * (s + 1).Gammaℝ⁻¹))

/-- `LFun` is entire on all of `ℂ`. -/
theorem LFun_differentiable : Differentiable ℂ LFun := by
  have hc1 : Differentiable ℂ (fun z : ℂ => (c23 : ℂ) ^ z) := by
    have : (fun z : ℂ => (c23 : ℂ) ^ z) = fun z => Complex.exp (z * Complex.log (c23 : ℂ)) := by
      ext z; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr c23_pos.ne'), mul_comm]
    rw [this]; exact (differentiable_id.mul (differentiable_const _)).cexp
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hc2 : Differentiable ℂ (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) := by
    have : (fun z : ℂ => (2 * (Real.pi : ℂ)) ^ (-z)) =
        fun z => Complex.exp (-z * Complex.log (2 * (Real.pi : ℂ))) := by
      ext z; rw [Complex.cpow_def_of_ne_zero h2pi_ne, mul_comm]
    rw [this]; exact (differentiable_id.neg.mul (differentiable_const _)).cexp
  have hg1 : Differentiable ℂ (fun z : ℂ => z.Gammaℝ⁻¹) := Complex.differentiable_Gammaℝ_inv
  have hg2 : Differentiable ℂ (fun z : ℂ => (z + 1).Gammaℝ⁻¹) :=
    Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add (differentiable_const 1))
  exact (Lambda_differentiable.mul hc1).mul (((differentiable_const 2).mul hc2).mul (hg1.mul hg2))

lemma LFun_analyticOn_gt_neg_one : AnalyticOnNhd ℂ LFun {s : ℂ | -1 < s.re} :=
  fun s _ => LFun_differentiable.analyticAt s

lemma LFun_eq_Gamma_inv {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    LFun s = Lambda s * (c23 : ℂ) ^ s * (Complex.Gamma s)⁻¹ := by
  unfold LFun
  congr 1
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow_ne : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h h2pi_ne
  rw [← mul_inv, Complex.Gammaℝ_mul_Gammaℝ_add_one, Complex.Gammaℂ_def,
    mul_inv, mul_inv]
  have hGne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs
  field_simp [hpow_ne, hGne]

lemma LFun_zero_eq : LFun 0 = 0 := by
  unfold LFun
  have h0 : (0 : ℂ).Gammaℝ = 0 := Complex.Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
  simp [h0]

lemma LFun_eq_div_Gamma_add_one {s : ℂ} (hre : -1 < s.re) :
    LFun s = Lambda s * (c23 : ℂ) ^ s * (s / Complex.Gamma (s + 1)) := by
  by_cases hs0 : s = 0
  · subst hs0; simp [LFun_zero_eq]
  · have hno : ∀ m : ℕ, s ≠ -(m : ℂ) := by
      intro m heq
      rcases m with _ | m
      · exact hs0 (by simpa using heq)
      · have : s.re = -((m + 1 : ℕ) : ℝ) := by rw [heq]; simp
        push_cast at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [LFun_eq_Gamma_inv hno, Complex.Gamma_add_one s hs0]
    congr 1; field_simp [hs0]

lemma LFun_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    LFun s = LSeries (fun n => (aCoeff n : ℂ)) s := by
  rw [LFun_eq_div_Gamma_add_one (by linarith), Lambda_eq_mellin hs]
  have hs0 : s ≠ 0 := by intro h; subst h; simp at hs; linarith
  have hG : Complex.Gamma (s + 1) = s * Complex.Gamma s := Complex.Gamma_add_one s hs0
  have hGne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (zero_lt_one.trans hs)
  have hcinv : ((c23⁻¹ : ℝ) : ℂ) ^ s * (c23 : ℂ) ^ s = 1 := by
    rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
    simp only [Complex.arg_ofReal_of_nonneg c23_pos.le, Real.pi_ne_zero.symm, ite_false]
    have hcne : (c23 : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not
      intro h; exact absurd (Complex.ofReal_eq_zero.mp h) c23_pos.ne'
    exact inv_mul_cancel₀ hcne
  rw [hG]
  calc ((c23⁻¹ : ℝ) : ℂ) ^ s * Complex.Gamma s * LSeries (fun n => (aCoeff n : ℂ)) s *
        (c23 : ℂ) ^ s * (s / (s * Complex.Gamma s))
      = (((c23⁻¹ : ℝ) : ℂ) ^ s * (c23 : ℂ) ^ s) *
        (Complex.Gamma s * (s / (s * Complex.Gamma s))) *
        LSeries (fun n => (aCoeff n : ℂ)) s := by ring
    _ = 1 * 1 * LSeries (fun n => (aCoeff n : ℂ)) s := by
        rw [hcinv]; congr 1; field_simp [hs0, hGne]
    _ = LSeries (fun n => (aCoeff n : ℂ)) s := by ring

lemma LFun_zero_iff {s : ℂ} (hre : -1 < s.re) (hs0 : s ≠ 0) :
    LFun s = 0 ↔ Lambda s = 0 := by
  rw [LFun_eq_div_Gamma_add_one hre]
  have hcne : (c23 : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not
    intro h; exact absurd (Complex.ofReal_eq_zero.mp h) c23_pos.ne'
  have hGne : Complex.Gamma (s + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  simp [hs0, hcne, hGne]

end TraceLogTail

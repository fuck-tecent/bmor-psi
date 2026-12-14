import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI2d

/-!
# Type I Dispersion Fixed-z Separated Jacobi Cancellation: Assembled Regimes A & C (`RoughFIDispersionTypeI2e`)

Assembles the complete explicit finite-`X, M` bounds for:
1. Shared decomposition helpers:
   - `ite_factorization_two_eq_sub`, `sum_inv_Icc_le_log_add_one`,
   - `sum_moebius_divisors_eq_ite_real`, `sum_primaryPrimitiveSet_eq_sum_gridSquares`,
   - `sum_tau_norm_eq_le` (peeling the boundary circle `w₂.norm = M`),
   - `goodSquare_properties` (constancy of `boxDensityF`, `M < w₂.norm ≤ 2M`, `detIm ≠ 0`, and quadrants).
2. **Regime A (`regimeA_assembled_bound`)**: complete explicit bound for `2 ≤ d`, `d * R_cut ≤ q_odd`,
   `2^e ≤ E_2`, `gcd(d, |w₁.re|) ≤ B_re`.
3. **Regime C (`regimeC_assembled_bound`)**: complete explicit bound for swapped `1 ≤ r_sf < R_small`,
   `1 ≤ s ≤ B_sq`, `1 ≤ k ≤ B_sq`, `2^e ≤ E_2`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical

/-! ## Section 1: Shared Decomposition & Circle-Boundary Helpers -/

/-- Exact 2-adic valuation indicator identity for any `q ≥ 1` and `e : ℕ`:
`[v_2(q) = e] = [2^e ∣ q] - [2^(e + 1) ∣ q]`. -/
lemma ite_factorization_two_eq_sub {α : Type*} [AddCommGroup α] {q e : ℕ} (hq : 1 ≤ q) (v : α) :
    (if q.factorization 2 = e then v else 0) =
      (if 2 ^ e ∣ q then v else 0) - (if 2 ^ (e + 1) ∣ q then v else 0) := by
  have hiff : ∀ k : ℕ, 2 ^ k ∣ q ↔ k ≤ q.factorization 2 := fun k =>
    Nat.prime_two.pow_dvd_iff_le_factorization (by omega)
  simp only [hiff]
  by_cases h1 : q.factorization 2 = e
  · have hle1 : e ≤ q.factorization 2 := by omega
    have hnot : ¬ (e + 1 ≤ q.factorization 2) := by omega
    rw [ite_eq_left h1, ite_eq_left hle1, ite_eq_right hnot, sub_zero]
  · rw [ite_eq_right h1]
    by_cases h2 : e ≤ q.factorization 2
    · have h3 : e + 1 ≤ q.factorization 2 := by omega
      rw [ite_eq_left h2, ite_eq_left h3, sub_self]
    · have h3 : ¬ (e + 1 ≤ q.factorization 2) := by omega
      rw [ite_eq_right h2, ite_eq_right h3, sub_self]

/-- Helper: for any `1 ≤ n`, `∑_{k ∈ n.divisors} μ(k) = if n = 1 then 1 else 0` as a real sum. -/
lemma sum_moebius_divisors_eq_ite_real {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ n.divisors, (ArithmeticFunction.moebius k : ℝ)) = if n = 1 then 1 else 0 := by
  have h1 : (∑ k ∈ n.divisors, (ArithmeticFunction.moebius k : ℤ)) = if n = 1 then 1 else 0 := by
    have h := ArithmeticFunction.moebius_mul_coe_zeta
    have happ := congrFun (congrArg DFunLike.coe h) n
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero] at happ
    have hrew : (∑ x ∈ n.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * if x.2 = 0 then (0 : ℤ) else 1) =
        ∑ k ∈ n.divisors, ArithmeticFunction.moebius k := by
      rw [Nat.sum_divisorsAntidiagonal
        (f := fun a b => ArithmeticFunction.moebius a * if b = 0 then (0 : ℤ) else 1)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hdiv_ne : n / k ≠ 0 := by
        have hk_dvd : k ∣ n := Nat.dvd_of_mem_divisors hk
        have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
        exact (Nat.div_pos (Nat.le_of_dvd (by omega) hk_dvd) hk_pos).ne'
      simp [hdiv_ne]
    rw [hrew] at happ
    exact happ
  have hR : ((∑ k ∈ n.divisors, (ArithmeticFunction.moebius k : ℤ) : ℤ) : ℝ) =
      ((if n = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at hR
  simpa using hR

/-- Partition `primaryPrimitiveSet M` into disjoint grid squares in `Finset.range N ×ˢ Finset.range N`. -/
lemma sum_primaryPrimitiveSet_eq_sum_gridSquares {M L_sq : ℕ} (hLsq : 1 ≤ L_sq)
    (f : GaussianInt → ℝ) :
    let L := Nat.sqrt (2 * M)
    let N := gridCount L L_sq
    (∑ w₂ ∈ primaryPrimitiveSet M, f w₂) =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N,
        ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M), f w₂ := by
  dsimp only
  set L := Nat.sqrt (2 * M)
  set N := gridCount L L_sq
  have hmaps : ∀ w₂ ∈ primaryPrimitiveSet M,
      ∃! p, p ∈ Finset.range N ×ˢ Finset.range N ∧ w₂ ∈ gridSquare L L_sq p.1 p.2 := by
    intro w₂ hw₂
    obtain ⟨h1, h2, h3, h4⟩ := primaryPrimitiveSet_coords_le hw₂
    obtain ⟨hix, hiy, hmem, huniq⟩ := mem_gridSquare_unique (L := L) hLsq ⟨h1, h2⟩ ⟨h3, h4⟩
    set ix := (w₂.re + (L : ℤ)).toNat / L_sq
    set iy := (w₂.im + (L : ℤ)).toNat / L_sq
    refine ⟨(ix, iy), ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hix, Finset.mem_range.mpr hiy⟩, hmem⟩, ?_⟩
    rintro ⟨jx, jy⟩ ⟨_, hjmem⟩
    rcases huniq jx jy hjmem with ⟨rfl, rfl⟩
    rfl
  let sqOf : GaussianInt → ℕ × ℕ := fun w₂ =>
    if h : w₂ ∈ primaryPrimitiveSet M then Classical.choose (hmaps w₂ h) else (0, 0)
  have hsqOf_spec : ∀ w₂ (hw₂ : w₂ ∈ primaryPrimitiveSet M),
      sqOf w₂ ∈ Finset.range N ×ˢ Finset.range N ∧
      w₂ ∈ gridSquare L L_sq (sqOf w₂).1 (sqOf w₂).2 := fun w₂ hw₂ => by
    dsimp only [sqOf]; rw [dite_eq_left hw₂]; exact (Classical.choose_spec (hmaps w₂ hw₂)).1
  have hsqOf_eq : ∀ w₂ (hw₂ : w₂ ∈ primaryPrimitiveSet M), ∀ p ∈ Finset.range N ×ˢ Finset.range N,
      w₂ ∈ gridSquare L L_sq p.1 p.2 ↔ sqOf w₂ = p := fun w₂ hw₂ p hp => by
    constructor
    · intro hmem
      have hu := (Classical.choose_spec (hmaps w₂ hw₂)).2 p ⟨hp, hmem⟩
      dsimp only [sqOf]; rw [dite_eq_left hw₂]; exact hu.symm
    · intro heq; rw [← heq]; exact (hsqOf_spec w₂ hw₂).2
  rw [← Finset.sum_fiberwise_of_maps_to (fun w₂ hw₂ => (hsqOf_spec w₂ hw₂).1)]
  refine Finset.sum_congr rfl fun p hp => ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext w₂
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hw₂, hsq⟩; exact ⟨(hsqOf_eq w₂ hw₂ p hp).mpr hsq, hw₂⟩
  · rintro ⟨hmem, hw₂⟩; exact ⟨hw₂, (hsqOf_eq w₂ hw₂ p hp).mp hmem⟩

/-- At most `6 * Nat.sqrt (2 * M)` elements of `primaryPrimitiveSet M` lie on the boundary circle
`w₂.norm = M` (at most `2` values of `w₂.im` per `w₂.re ∈ [-L, L]`). -/
lemma typeI_card_primaryPrimitiveSet_norm_eq_le {M : ℕ} (hM : 1 ≤ M) :
    ((primaryPrimitiveSet M).filter (fun w₂ => w₂.norm = (M : ℤ))).card ≤
      6 * Nat.sqrt (2 * M) := by
  set L := Nat.sqrt (2 * M)
  have hL1 : 1 ≤ L := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ 2 * M)
  set S := (primaryPrimitiveSet M).filter (fun w₂ => w₂.norm = (M : ℤ))
  have hmaps : ∀ w₂ ∈ S, w₂.re ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := fun w₂ hw₂ => by
    obtain ⟨h1, h2, _, _⟩ := primaryPrimitiveSet_coords_le (Finset.mem_filter.mp hw₂).1
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ x ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      (S.filter (fun w₂ => w₂.re = x)).card ≤ 2 := by
    intro x _
    by_cases hne : (S.filter (fun w₂ => w₂.re = x)).Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne
      have hw₀S := (Finset.mem_filter.mp hw₀).1
      have hw₀x : w₀.re = x := (Finset.mem_filter.mp hw₀).2
      have hw₀n : w₀.norm = (M : ℤ) := (Finset.mem_filter.mp hw₀S).2
      have hsub : S.filter (fun w₂ => w₂.re = x) ⊆ ({w₀, ⟨x, -w₀.im⟩} : Finset GaussianInt) := by
        intro w₂ hw₂
        have hw₂S := (Finset.mem_filter.mp hw₂).1
        have hw₂x : w₂.re = x := (Finset.mem_filter.mp hw₂).2
        have hw₂n : w₂.norm = (M : ℤ) := (Finset.mem_filter.mp hw₂S).2
        have hsq : w₂.im ^ 2 = w₀.im ^ 2 := by
          unfold Zsqrtd.norm at hw₀n hw₂n; rw [hw₀x] at hw₀n; rw [hw₂x] at hw₂n; linarith
        have hcases : w₂.im = w₀.im ∨ w₂.im = -w₀.im := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases hcases with h1 | h2
        · left; cases w₂; cases w₀; simp only [Zsqrtd.mk.injEq] at *; exact ⟨by rw [hw₂x, hw₀x], h1⟩
        · right; cases w₂; simp only [Zsqrtd.mk.injEq]; exact ⟨hw₂x, h2⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [Finset.sum_const, Int.card_Icc, smul_eq_mul]
  have hsp : ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 := by omega
  rw [hsp]; omega

/-- Cauchy-Schwarz bound on the boundary circle `w₂.norm = M` for fixed `w₁`:
`∑_{w₂ ∈ W, detIm ≠ 0, w₂.norm = M} τ(q_odd) ≤ 18 * √(L * M) * (log(2M) + 1)²`. -/
lemma sum_tau_norm_eq_le {M : ℕ} (hM : 1 ≤ M)
    {w₁ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M) :
    (∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ w₂.norm = (M : ℤ)),
      (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)) ≤
      18 * Real.sqrt ((Nat.sqrt (2 * M) : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 := by
  set L := Nat.sqrt (2 * M)
  set S := (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ w₂.norm = (M : ℤ))
  have hcardS : (S.card : ℝ) ≤ 6 * (L : ℝ) := by
    have hsub : S ⊆ (primaryPrimitiveSet M).filter (fun w₂ => w₂.norm = (M : ℤ)) := by
      intro w₂ hw₂; rcases Finset.mem_filter.mp hw₂ with ⟨h1, _, h3⟩
      exact Finset.mem_filter.mpr ⟨h1, h3⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (typeI_card_primaryPrimitiveSet_norm_eq_le hM)
  have hsum_sq : (∑ w₂ ∈ S,
      (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) ^ 2) ≤
      36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 4 := by
    have hpt : ∀ w₂ ∈ S,
        (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) ^ 2 ≤
        ((detIm w₁ w₂).natAbs.divisors.card : ℝ) ^ 2 := fun w₂ hw₂ => by
      have hdet := (Finset.mem_filter.mp hw₂).2.1
      have hq1 : 1 ≤ (detIm w₁ w₂).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_divisors_oddPart_le _ hq1) 2
    have hsubW : S ⊆ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0) := by
      intro w₂ hw₂; rcases Finset.mem_filter.mp hw₂ with ⟨h1, h2, _⟩
      exact Finset.mem_filter.mpr ⟨h1, h2⟩
    refine (Finset.sum_le_sum hpt).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsubW
      (fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) 2)).trans ?_
    have hmaps : ∀ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        (detIm w₁ w₂).natAbs ∈ Finset.Icc 1 (2 * M) := fun w₂ hw₂ => by
      rcases Finset.mem_filter.mp hw₂ with ⟨hw₂M, hdet⟩
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet),
        detIm_natAbs_le_two_mul hw₁ hw₂M⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ m ∈ Finset.Icc 1 (2 * M),
        (∑ w₂ ∈ ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0)).filter
          (fun w₂ => (detIm w₁ w₂).natAbs = m), ((detIm w₁ w₂).natAbs.divisors.card : ℝ) ^ 2) ≤
        18 * ((Nat.divisors m).card : ℝ) ^ 2 := by
      intro m _
      rw [Finset.sum_congr rfl (fun w₂ hw₂ => by rw [(Finset.mem_filter.mp hw₂).2]),
        Finset.sum_const, nsmul_eq_mul]
      have hcard : (((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0)).filter
          (fun w₂ => (detIm w₁ w₂).natAbs = m)).card ≤ 18 := by
        refine (Finset.card_le_card ?_).trans (card_w2_of_detIm_eq_le hM hw₁ (m := m))
        intro w₂ hw₂; rw [Finset.mem_filter] at hw₂ ⊢
        exact ⟨(Finset.mem_filter.mp hw₂.1).1, hw₂.2⟩
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg (Nat.cast_nonneg _) 2)
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum]
    have h := sum_divisors_pow_le 2 (2 * M) (by omega)
    have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h22] at h
    have h2M : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
    rw [h2M] at h
    calc (18 : ℝ) * ∑ m ∈ Finset.Icc 1 (2 * M), ((Nat.divisors m).card : ℝ) ^ 2
        ≤ 18 * (2 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 4) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 4 := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
    (fun w₂ => (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ)) + 1 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (M : ℝ))
    linarith
  have hsq_nn : 0 ≤ ∑ w₂ ∈ S,
      (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq : (∑ w₂ ∈ S,
      (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)) ^ 2 ≤
      (18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) ^ 2 := by
    refine hcs.trans ?_
    calc (S.card : ℝ) * ∑ w₂ ∈ S,
            (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) ^ 2
        ≤ (6 * (L : ℝ)) * (36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 4) :=
          mul_le_mul hcardS hsum_sq hsq_nn (by positivity)
      _ ≤ 324 * ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 4 := by
          have : (0 : ℝ) ≤ (L : ℝ) * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 4 := by positivity
          have h1 : 6 * (L : ℝ) * (36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 4) =
              216 * ((L : ℝ) * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 4) := by ring
          have h2 : 324 * ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 4 =
              324 * ((L : ℝ) * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 4) := by ring
          linarith
      _ = (18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  nlinarith [Finset.sum_nonneg (s := S) (f := fun w₂ =>
    (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ))
    (fun _ _ => Nat.cast_nonneg _),
    show (0 : ℝ) ≤ 18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 by positivity]

/-- On a good interior square `p` containing a point `w₀` with `M < w₀.norm ≤ 2 * M`,
EVERY `w₂ ∈ gridSquare L L_sq p.1 p.2` has constant `boxDensityF`, `detIm w₁ w₂ ≠ 0`,
`M < w₂.norm ≤ 2 * M`, and constant quadrant signs `(0 < w₂.re, 0 < w₂.im)`. -/
lemma goodSquare_properties {X z₀ H M L_sq : ℕ} {z : ℝ × ℝ} {w₁ : GaussianInt}
    {p : ℕ × ℕ}
    (hint : isInteriorGridSquare X z₀ H M (Nat.sqrt (2 * M)) L_sq z p.1 p.2)
    (hnc : ¬ ((∃ w₂ ∈ gridSquare (Nat.sqrt (2 * M)) L_sq p.1 p.2,
                (w₁.im : ℝ) * (w₂.re : ℝ) + (-w₁.re : ℝ) * (w₂.im : ℝ) ≤ 0) ∧
              (∃ w₂ ∈ gridSquare (Nat.sqrt (2 * M)) L_sq p.1 p.2,
                0 ≤ (w₁.im : ℝ) * (w₂.re : ℝ) + (-w₁.re : ℝ) * (w₂.im : ℝ))))
    {w₀ : GaussianInt} (hw₀_sq : w₀ ∈ gridSquare (Nat.sqrt (2 * M)) L_sq p.1 p.2)
    (hw₀_gt : (M : ℤ) < w₀.norm) (hw₀_le : w₀.norm ≤ (2 * M : ℤ)) :
    ∀ w₂ ∈ gridSquare (Nat.sqrt (2 * M)) L_sq p.1 p.2,
      boxDensityF X z₀ H w₂ z = boxDensityF X z₀ H w₀ z ∧
      detIm w₁ w₂ ≠ 0 ∧
      ((M : ℤ) < w₂.norm ∧ w₂.norm ≤ (2 * M : ℤ)) ∧
      (0 < w₂.re ↔ 0 < w₀.re) ∧ (0 < w₂.im ↔ 0 < w₀.im) := by
  intro w₂ hw₂
  obtain ⟨hbox, hgtM, hle2M, hre, him⟩ := hint w₂ hw₂ w₀ hw₀_sq
  have hdet_ne : detIm w₁ w₂ ≠ 0 := by
    intro h0
    have hval : (w₁.im : ℝ) * (w₂.re : ℝ) + (-w₁.re : ℝ) * (w₂.im : ℝ) = 0 := by
      have hZ : w₁.im * w₂.re - w₁.re * w₂.im = 0 := h0
      have hR : (w₁.im : ℝ) * (w₂.re : ℝ) - (w₁.re : ℝ) * (w₂.im : ℝ) = 0 := by exact_mod_cast hZ
      linarith
    exact hnc ⟨⟨w₂, hw₂, hval.le⟩, ⟨w₂, hw₂, hval.ge⟩⟩
  exact ⟨hbox, hdet_ne, ⟨hgtM.mpr hw₀_gt, hle2M.mpr hw₀_le⟩, hre, him⟩

/-! ## Section 2: Assembled Regime A Bound (`2 ≤ d`, `d * R_cut ≤ q_odd`) -/

/-- Helper: on a single all-in good interior square `p` for fixed `(w₁, e, g, d_a, d_b)`,
rewrites the primitive `w₂`-sum via Möbius inversion `k ≤ K_prim` + `k > K_prim`, and bounds
the `k ≤ K_prim` part using `sum_gridSquare_da_ge2_le` (when `2 ≤ d_a`) or
`sum_gridSquare_da_eq1_le` (when `d_a = 1, 2 ≤ d_b`). -/
lemma regimeA_allInSquare_main_le {L L_sq ix iy e g d_a d_b K_prim : ℕ}
    (hg : 1 ≤ g) (hg_sqf : Squarefree g)
    (hda1 : 1 ≤ d_a) (hda_odd : Odd d_a) (hda_sqf : Squarefree d_a)
    (hdb1 : 1 ≤ d_b) (hdb_odd : Odd d_b) (hdb_sqf : Squarefree d_b)
    (hd2 : 2 ≤ d_a * d_b) (hcop_ab : Nat.Coprime d_a d_b)
    (hK : 1 ≤ K_prim)
    {w₁ : GaussianInt} (_hpri₁ : IsPrimary w₁)
    (hdb_re1 : d_b ∣ w₁.re.natAbs) (hcop_re : Nat.Coprime d_a w₁.re.natAbs)
    (hdet_ne : ∀ w₂ ∈ gridSquare L L_sq ix iy, detIm w₁ w₂ ≠ 0) :
    let Q_max := 2 ^ (e + 4) * g * d_b * K_prim
    |∑ k ∈ Finset.Icc 1 K_prim,
        (ArithmeticFunction.moebius k : ℝ) *
          ∑ w₂ ∈ gridSquare L L_sq ix iy,
            if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
               (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
               (detIm w₁ w₂).natAbs.factorization 2 = e ∧
               (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
              (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
            else 0| ≤
      2 * (K_prim : ℝ) *
        (if 2 ≤ d_a then
          (Q_max : ℝ) ^ 2 *
            (2 * ((L_sq : ℝ) + 1) * (Real.log (d_a : ℝ) + 2) / Real.sqrt (d_a : ℝ) +
              Real.sqrt (d_a : ℝ) * (Real.log (d_a : ℝ) + 2) ^ 2)
        else
          (L_sq : ℝ) * (Q_max : ℝ) *
            ((d_b.divisors.card : ℝ) * Real.sqrt (d_b : ℝ) * (Real.log (d_b : ℝ) + 1))) := by
  dsimp only
  set Q_max := 2 ^ (e + 4) * g * d_b * K_prim
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_k : ∀ k ∈ Finset.Icc 1 K_prim,
      |(ArithmeticFunction.moebius k : ℝ) *
        ∑ w₂ ∈ gridSquare L L_sq ix iy,
          if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
             (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
             (detIm w₁ w₂).natAbs.factorization 2 = e ∧
             (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
            (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
          else 0| ≤
      2 *
        (if 2 ≤ d_a then
          (Q_max : ℝ) ^ 2 *
            (2 * ((L_sq : ℝ) + 1) * (Real.log (d_a : ℝ) + 2) / Real.sqrt (d_a : ℝ) +
              Real.sqrt (d_a : ℝ) * (Real.log (d_a : ℝ) + 2) ^ 2)
        else
          (L_sq : ℝ) * (Q_max : ℝ) *
            ((d_b.divisors.card : ℝ) * Real.sqrt (d_b : ℝ) * (Real.log (d_b : ℝ) + 1))) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkK⟩
    rw [abs_mul]
    have hmu1 : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
      have hZ : |ArithmeticFunction.moebius k| ≤ 1 := by
        by_cases hsq : Squarefree k
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, abs_zero]; norm_num
      exact_mod_cast hZ
    refine (mul_le_mul_of_nonneg_right hmu1 (abs_nonneg _)).trans ?_
    rw [one_mul]
    -- Split `factorization 2 = e` into `[2^e ∣ detIm] - [2^(e + 1) ∣ detIm]`
    have hsplit_e :
        (∑ w₂ ∈ gridSquare L L_sq ix iy,
          if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
             (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
             (detIm w₁ w₂).natAbs.factorization 2 = e ∧
             (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
            (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
          else 0) =
        (∑ w₂ ∈ gridSquare L L_sq ix iy,
          if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
             (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
             ((2 ^ e : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
             (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
            (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
          else 0) -
        (∑ w₂ ∈ gridSquare L L_sq ix iy,
          if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
             (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
             ((2 ^ (e + 1) : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
             (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
            (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
          else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w₂ hw₂ => ?_
      have hq1 : 1 ≤ (detIm w₁ w₂).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hdet_ne w₂ hw₂))
      have hid := ite_factorization_two_eq_sub hq1 (e := e)
        (if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
             (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
             (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
            (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
          else 0)
      have h2e : 2 ^ e ∣ (detIm w₁ w₂).natAbs ↔ ((2 ^ e : ℕ) : ℤ) ∣ detIm w₁ w₂ := Int.natCast_dvd.symm
      have h2e1 : 2 ^ (e + 1) ∣ (detIm w₁ w₂).natAbs ↔ ((2 ^ (e + 1) : ℕ) : ℤ) ∣ detIm w₁ w₂ :=
        Int.natCast_dvd.symm
      simp only [h2e, h2e1] at hid
      by_cases hbase : (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
             (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
             (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂
      · simp only [hbase, and_true] at hid
        rcases hbase with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        simp only [h1, h2, h3, h4, h5, h6, h7, true_and, and_true]
        exact hid
      · have hnotL : ¬ ((w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
             (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
             (detIm w₁ w₂).natAbs.factorization 2 = e ∧
             (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂) := fun h =>
          hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
        have hnot1 : ¬ ((w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
             (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
             ((2 ^ e : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
             (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂) := fun h =>
          hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
        have hnot2 : ¬ ((w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
             (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
             ((2 ^ (e + 1) : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
             (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂) := fun h =>
          hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
        rw [ite_eq_right hnotL, ite_eq_right hnot1, ite_eq_right hnot2, sub_self]
    rw [hsplit_e]
    refine (abs_sub _ _).trans ?_
    -- Bound each `e' ∈ {e, e + 1}` term
    have hbound_e' : ∀ e' : ℕ, e' ≤ e + 1 →
        |∑ w₂ ∈ gridSquare L L_sq ix iy,
          if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
             (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
             ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
             (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
            (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
          else 0| ≤
        (if 2 ≤ d_a then
          (Q_max : ℝ) ^ 2 *
            (2 * ((L_sq : ℝ) + 1) * (Real.log (d_a : ℝ) + 2) / Real.sqrt (d_a : ℝ) +
              Real.sqrt (d_a : ℝ) * (Real.log (d_a : ℝ) + 2) ^ 2)
        else
          (L_sq : ℝ) * (Q_max : ℝ) *
            ((d_b.divisors.card : ℝ) * Real.sqrt (d_b : ℝ) * (Real.log (d_b : ℝ) + 1))) := by
      intro e' he'
      by_cases hda2 : 2 ≤ d_a
      · rw [ite_eq_left hda2]
        by_cases hcop_ka : Nat.Coprime k d_a
        · have hraw := sum_gridSquare_da_ge2_le (L := L) (L_sq := L_sq) (ix := ix) (iy := iy)
            (e' := e') hg hg_sqf hda2 hda_odd hda_sqf hdb1 hcop_ab hk1 hcop_ka hcop_re
          dsimp only at hraw
          refine hraw.trans ?_
          set q₀ := 2 ^ (e' + 3) * coprimePart g d_a * d_b * k
          have hq₀_le : q₀ ≤ Q_max := by
            have h1 : 2 ^ (e' + 3) ≤ 2 ^ (e + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 : coprimePart g d_a ≤ g :=
              Nat.le_of_dvd (by omega) ⟨sharedPart g d_a, (coprimePart_mul_sharedPart hg).symm⟩
            dsimp only [q₀, Q_max]; gcongr
          have hq₀R : (q₀ : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast hq₀_le
          have hLdiv : ((L_sq / q₀ + 1 : ℕ) : ℝ) ≤ (L_sq : ℝ) + 1 := by
            have : L_sq / q₀ ≤ L_sq := Nat.div_le_self L_sq q₀
            push_cast; exact_mod_cast Nat.add_le_add_right this 1
          have hlog_nn : 0 ≤ Real.log (d_a : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d_a))
          gcongr
        · -- If `¬ Nat.Coprime k d_a`, every term with `k ∣ w₂.re` has `jacobiSym w₂.re d_a = 0`!
          have hzero : (∑ w₂ ∈ gridSquare L L_sq ix iy,
              if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                 (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
                 ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
                 (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
                (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun w₂ _ => ?_
            split_ifs with hc
            · have hj0 : jacobiSym w₂.re d_a = 0 := by
                by_contra hne
                have hcop_w : Nat.Coprime d_a w₂.re.natAbs := coprime_of_jacobiSym_ne_zero (by omega) hne
                have hk_dvd : k ∣ w₂.re.natAbs := Int.natCast_dvd.mp hc.2.2.2.1
                exact hcop_ka (hcop_w.coprime_dvd_right hk_dvd).symm
              simp [hj0]
            · rfl
          rw [hzero, abs_zero]
          have hlog_nn : 0 ≤ Real.log (d_a : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d_a))
          positivity
      · rw [ite_eq_right hda2]
        have hda_eq1 : d_a = 1 := by omega
        have hdb2 : 2 ≤ d_b := by rw [hda_eq1, one_mul] at hd2; exact hd2
        have hrew1 : (∑ w₂ ∈ gridSquare L L_sq ix iy,
            if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
               (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
               ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
               (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
              (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
            else 0) =
          ∑ w₂ ∈ gridSquare L L_sq ix iy,
            if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
               (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
               ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (g : ℤ) ∣ detIm w₁ w₂ then
              (jacobiSym w₂.im d_b : ℝ)
            else 0 := by
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          rw [hda_eq1]
          simp [jacobiSym.one_right]
        rw [hrew1]
        by_cases hcop_kb : Nat.Coprime k d_b
        · have hraw := sum_gridSquare_da_eq1_le (L := L) (L_sq := L_sq) (ix := ix) (iy := iy)
            (e' := e') hg hg_sqf hdb2 hdb_odd hdb_sqf hk1 hcop_kb (Int.natCast_dvd.mpr hdb_re1)
          dsimp only at hraw
          refine hraw.trans ?_
          set q_im := 2 ^ (e' + 2) * coprimePart g d_b * k
          have hqim_le : q_im ≤ Q_max := by
            have h1 : 2 ^ (e' + 2) ≤ 2 ^ (e + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
            have h2 : coprimePart g d_b ≤ g :=
              Nat.le_of_dvd (by omega) ⟨sharedPart g d_b, (coprimePart_mul_sharedPart hg).symm⟩
            have h3 : 1 ≤ d_b := hdb1
            calc 2 ^ (e' + 2) * coprimePart g d_b * k
                = 2 ^ (e' + 2) * coprimePart g d_b * 1 * k := by ring
              _ ≤ 2 ^ (e + 4) * g * d_b * K_prim := by gcongr
          have hqimR : (q_im : ℝ) ≤ (Q_max : ℝ) := by exact_mod_cast hqim_le
          have hlog_nn : 0 ≤ Real.log (d_b : ℝ) + 1 := by
            have h1 : (1 : ℝ) ≤ (d_b : ℝ) := by exact_mod_cast (by omega : 1 ≤ d_b)
            have := Real.log_nonneg h1; linarith
          have hfac_nn : 0 ≤ (d_b.divisors.card : ℝ) * Real.sqrt (d_b : ℝ) * (Real.log (d_b : ℝ) + 1) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hlog_nn
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hqimR (Nat.cast_nonneg _)) hfac_nn
        · have hzero : (∑ w₂ ∈ gridSquare L L_sq ix iy,
              if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                 (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
                 ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (g : ℤ) ∣ detIm w₁ w₂ then
                (jacobiSym w₂.im d_b : ℝ)
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun w₂ _ => ?_
            split_ifs with hc
            · have hj0 : jacobiSym w₂.im d_b = 0 := by
                by_contra hne
                have hcop_w : Nat.Coprime d_b w₂.im.natAbs := coprime_of_jacobiSym_ne_zero (by omega) hne
                have hk_dvd : k ∣ w₂.im.natAbs := Int.natCast_dvd.mp hc.2.2.2.2.1
                exact hcop_kb (hcop_w.coprime_dvd_right hk_dvd).symm
              simp [hj0]
            · rfl
          rw [hzero, abs_zero]
          have hlog_nn : 0 ≤ Real.log (d_b : ℝ) + 1 := by
            have h1 : (1 : ℝ) ≤ (d_b : ℝ) := by exact_mod_cast (by omega : 1 ≤ d_b)
            have := Real.log_nonneg h1; linarith
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hlog_nn)
    have h1 := hbound_e' e (by omega)
    have h2 := hbound_e' (e + 1) le_rfl
    linarith
  refine (Finset.sum_le_sum hper_k).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hc : (K_prim + 1 - 1 : ℕ) = K_prim := by omega
  rw [hc]; ring_nf; exact le_rfl

/-- **Assembled Regime C Column-Sum Bound**:
for fixed `w₁ ∈ primaryPrimitiveSet M`, fixed `e' : ℕ`, odd `m_det ≥ 1`, odd `r_a, r_b ≥ 1`,
sums `sum_gridSquare_regimeC_le` over ALL grid squares `(ix, iy) ∈ [0, N)²` and bounds the
result by `8 * L * q_im * (√(2L) + 1) + 4 * N * q_im * (2L * r_b) * √(2L * r_b) * (log(2L * r_b) + 1)^3`
(saving `M^(1/4)` over `M`!). -/
theorem regimeC_allSquares_sum_le {M L_sq e' m_det r_a r_b : ℕ}
    (hM : 1 ≤ M) (hLsq : 1 ≤ L_sq) (hLsq_le : L_sq ≤ Nat.sqrt (2 * M))
    (hm : 1 ≤ m_det) (hrb : 1 ≤ r_b) (hrb_odd : Odd r_b)
    {w₁ : GaussianInt} (hw₁_odd : Odd w₁.re.natAbs)
    (goodSq : Finset (ℕ × ℕ)) (hgood_sub : goodSq ⊆ Finset.range (gridCount (Nat.sqrt (2 * M)) L_sq) ×ˢ
      Finset.range (gridCount (Nat.sqrt (2 * M)) L_sq)) :
    let L := Nat.sqrt (2 * M)
    let N := gridCount L L_sq
    let q_im := 2 ^ (e' + 2) * m_det * r_b
    (∑ p ∈ goodSq,
      |∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
          if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
             (r_b : ℤ) ∣ w₂.re ∧ ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
             (m_det : ℤ) ∣ detIm w₁ w₂ then
            (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ)
          else 0|) ≤
      8 * (L : ℝ) * (q_im : ℝ) * ((Nat.sqrt (2 * L) + 1 : ℕ) : ℝ) +
      8 * (N : ℝ) * (q_im : ℝ) * ((r_b : ℝ) ^ 2) * (L : ℝ) * Real.sqrt (2 * (L : ℝ) * (r_b : ℝ)) *
        (Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1) ^ 3 := by
  dsimp only
  set L := Nat.sqrt (2 * M)
  set N := gridCount L L_sq
  set q_im := 2 ^ (e' + 2) * m_det * r_b
  have hL1 : 1 ≤ L := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ 2 * M)
  have hqim_pos : 1 ≤ q_im := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) hm) hrb
  let colBound : ℤ → ℝ := fun a =>
    if Odd a.natAbs then
      if IsSquare (coprimePart a.natAbs q_im) then (L_sq : ℝ)
      else (q_im : ℝ) * (((a.natAbs * r_b).divisors.card : ℝ) *
        Real.sqrt ((a.natAbs * r_b : ℕ) : ℝ) *
        (Real.log ((a.natAbs * r_b : ℕ) : ℝ) + 1))
    else 0
  have hcol_nn : ∀ a : ℤ, 0 ≤ colBound a := fun a => by
    dsimp only [colBound]
    split_ifs with hodd hsq
    · exact Nat.cast_nonneg _
    · have ha1 : 1 ≤ a.natAbs := by
        by_contra h0; push Not at h0
        have : a.natAbs = 0 := by omega
        rw [this] at hodd; exact absurd hodd (by decide)
      have hm1 : (1 : ℝ) ≤ ((a.natAbs * r_b : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos ha1 hrb
      have hlog : 0 ≤ Real.log ((a.natAbs * r_b : ℕ) : ℝ) + 1 := by linarith [Real.log_nonneg hm1]
      exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hlog)
    · exact le_refl 0
  have hstep1 :
      (∑ p ∈ goodSq,
        |∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
            if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
               (r_b : ℤ) ∣ w₂.re ∧ ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
               (m_det : ℤ) ∣ detIm w₁ w₂ then
              (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ)
            else 0|) ≤
      (N : ℝ) * ∑ a ∈ Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ), colBound a := by
    have h1 : ∀ p ∈ goodSq,
        |∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
            if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
               (r_b : ℤ) ∣ w₂.re ∧ ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
               (m_det : ℤ) ∣ detIm w₁ w₂ then
              (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ)
            else 0| ≤
        ∑ px ∈ Finset.range L_sq, colBound (gridOrigin L L_sq p.1 + (px : ℤ)) := fun p _ =>
      sum_gridSquare_regimeC_le hm hrb hrb_odd hw₁_odd
    refine (Finset.sum_le_sum h1).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg hgood_sub
      (fun _ _ _ => Finset.sum_nonneg (fun _ _ => hcol_nn _))).trans ?_
    rw [Finset.sum_product, Finset.sum_comm]
    have hconst_y : (∑ _iy ∈ Finset.range N, ∑ ix ∈ Finset.range N,
        ∑ px ∈ Finset.range L_sq, colBound (gridOrigin L L_sq ix + (px : ℤ))) =
        (N : ℝ) * ∑ ix ∈ Finset.range N, ∑ px ∈ Finset.range L_sq, colBound (gridOrigin L L_sq ix + (px : ℤ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst_y]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← Finset.sum_product']
    have hinj : Set.InjOn (fun p : ℕ × ℕ => gridOrigin L L_sq p.1 + (p.2 : ℤ))
        (Finset.range N ×ˢ Finset.range L_sq : Finset (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.2 < L_sq := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).2
      have h2 : p₂.2 < L_sq := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).2
      unfold gridOrigin at heq
      have hsub : ((p₁.1 : ℤ) - (p₂.1 : ℤ)) * (L_sq : ℤ) = (p₂.2 : ℤ) - (p₁.2 : ℤ) := by linarith
      have hpeq : p₁.1 = p₂.1 := by
        by_contra hne
        have habs : (L_sq : ℤ) ≤ |((p₁.1 : ℤ) - (p₂.1 : ℤ)) * (L_sq : ℤ)| := by
          rw [abs_mul, show |(L_sq : ℤ)| = (L_sq : ℤ) from abs_of_nonneg (Nat.cast_nonneg L_sq)]
          have h1' : (1 : ℤ) ≤ |(p₁.1 : ℤ) - (p₂.1 : ℤ)| := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [abs_of_neg (by omega)]; omega
            · rw [abs_of_pos (by omega)]; omega
          nlinarith
        rw [hsub] at habs
        have hlt : |(p₂.2 : ℤ) - (p₁.2 : ℤ)| < (L_sq : ℤ) := by rw [abs_lt]; omega
        linarith
      ext
      · exact hpeq
      · dsimp only at heq; rw [hpeq] at heq; omega
    have him_sub : (Finset.range N ×ˢ Finset.range L_sq).image
        (fun p : ℕ × ℕ => gridOrigin L L_sq p.1 + (p.2 : ℤ)) ⊆
        Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ) := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨⟨ix, px⟩, hp, rfl⟩
      have hix : ix < N := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have hpx : px < L_sq := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      unfold gridOrigin
      have hNL : N * L_sq ≤ 2 * L + L_sq := by
        dsimp only [N]; unfold gridCount
        have h1 := Nat.div_mul_le_self (2 * L) L_sq
        nlinarith
      have hix_le : (ix + 1) * L_sq ≤ N * L_sq := Nat.mul_le_mul_right L_sq (by omega)
      have hup : ix * L_sq + px ≤ 3 * L := by
        have hstep : ix * L_sq + L_sq = (ix + 1) * L_sq := by ring
        omega
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · have hnn : (0 : ℤ) ≤ ((ix : ℤ) * (L_sq : ℤ)) + (px : ℤ) := by positivity
        dsimp only; linarith
      · have : ((ix * L_sq + px : ℕ) : ℤ) ≤ (3 * L : ℤ) := by exact_mod_cast hup
        dsimp only; push_cast at this; linarith
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg him_sub (fun _ _ _ => hcol_nn _)
  refine hstep1.trans ?_
  -- Split `colBound a` into square-`coprimePart` and non-square parts
  have hsplit_col : ∀ a ∈ Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ),
      colBound a ≤
      (if a ≠ 0 ∧ IsSquare (coprimePart a.natAbs q_im) then (L_sq : ℝ) else 0) +
      (if a ≠ 0 then
        (q_im : ℝ) * (((a.natAbs * r_b).divisors.card : ℝ) *
          Real.sqrt ((a.natAbs * r_b : ℕ) : ℝ) *
          (Real.log ((a.natAbs * r_b : ℕ) : ℝ) + 1))
      else 0) := by
    intro a _
    dsimp only [colBound]
    by_cases hodd : Odd a.natAbs
    · have ha_ne : a ≠ 0 := by
        intro h0; rw [h0, Int.natAbs_zero] at hodd; exact absurd hodd (by decide)
      have ha1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha_ne
      have hm1 : (1 : ℝ) ≤ ((a.natAbs * r_b : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos ha1 hrb
      have hlog : 0 ≤ Real.log ((a.natAbs * r_b : ℕ) : ℝ) + 1 := by linarith [Real.log_nonneg hm1]
      have hnsq_nn : 0 ≤ (q_im : ℝ) * (((a.natAbs * r_b).divisors.card : ℝ) *
          Real.sqrt ((a.natAbs * r_b : ℕ) : ℝ) *
          (Real.log ((a.natAbs * r_b : ℕ) : ℝ) + 1)) :=
        mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hlog)
      rw [ite_eq_left hodd, ite_eq_left ha_ne]
      by_cases hsq : IsSquare (coprimePart a.natAbs q_im)
      · rw [ite_eq_left hsq, ite_eq_left ⟨ha_ne, hsq⟩]; linarith
      · rw [ite_eq_right hsq, ite_eq_right (fun h => hsq h.2)]; linarith
    · rw [ite_eq_right hodd]
      by_cases ha_ne : a ≠ 0
      · have ha1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha_ne
        have hm1 : (1 : ℝ) ≤ ((a.natAbs * r_b : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos ha1 hrb
        have hlog : 0 ≤ Real.log ((a.natAbs * r_b : ℕ) : ℝ) + 1 := by linarith [Real.log_nonneg hm1]
        have hnsq_nn : 0 ≤ (q_im : ℝ) * (((a.natAbs * r_b).divisors.card : ℝ) *
            Real.sqrt ((a.natAbs * r_b : ℕ) : ℝ) *
            (Real.log ((a.natAbs * r_b : ℕ) : ℝ) + 1)) :=
          mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hlog)
        rw [ite_eq_left ha_ne]
        split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) L_sq]
      · rw [ite_eq_right ha_ne, ite_eq_right (fun h => ha_ne h.1), add_zero]
  have hsum_split : (∑ a ∈ Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ), colBound a) ≤
      (∑ a ∈ Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ),
        if a ≠ 0 ∧ IsSquare (coprimePart a.natAbs q_im) then (L_sq : ℝ) else 0) +
      (∑ a ∈ Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ),
        if a ≠ 0 then
          (q_im : ℝ) * (((a.natAbs * r_b).divisors.card : ℝ) *
            Real.sqrt ((a.natAbs * r_b : ℕ) : ℝ) *
            (Real.log ((a.natAbs * r_b : ℕ) : ℝ) + 1))
        else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hsplit_col
  refine (mul_le_mul_of_nonneg_left hsum_split (Nat.cast_nonneg _)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · -- Part 1: square-`coprimePart` columns via `card_square_coprimePart_le`
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard := card_square_coprimePart_le (L := 2 * L) hqim_pos
    have hcardR : (((Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ)).filter
        (fun a => a ≠ 0 ∧ IsSquare (coprimePart a.natAbs q_im))).card : ℝ) ≤
        2 * (q_im : ℝ) * ((Nat.sqrt (2 * L) + 1 : ℕ) : ℝ) := by
      have hdiv_le : q_im.divisors.card ≤ q_im := by
        have hsub : q_im.divisors ⊆ Finset.Icc 1 q_im := fun d hd =>
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      have hcast : ((2 * L : ℕ) : ℤ) = 2 * (L : ℤ) := by push_cast; ring
      have hcard' : ((Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ)).filter
          (fun a => a ≠ 0 ∧ IsSquare (coprimePart a.natAbs q_im))).card ≤
          2 * q_im * (Nat.sqrt (2 * L) + 1) := by
        rw [← hcast]
        exact hcard.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hdiv_le))
      exact_mod_cast hcard'
    have hNL : (N : ℝ) * (L_sq : ℝ) ≤ 4 * (L : ℝ) := by
      have h1 := gridCount_mul_le (L := L) hLsq
      have h2 : N * L_sq ≤ 4 * L := by dsimp only [N]; omega
      exact_mod_cast h2
    calc (N : ℝ) * ((((Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ)).filter
            (fun a => a ≠ 0 ∧ IsSquare (coprimePart a.natAbs q_im))).card : ℝ) * (L_sq : ℝ))
        = ((N : ℝ) * (L_sq : ℝ)) * (((Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ)).filter
            (fun a => a ≠ 0 ∧ IsSquare (coprimePart a.natAbs q_im))).card : ℝ) := by ring
      _ ≤ (4 * (L : ℝ)) * (2 * (q_im : ℝ) * ((Nat.sqrt (2 * L) + 1 : ℕ) : ℝ)) :=
          mul_le_mul hNL hcardR (Nat.cast_nonneg _) (by positivity)
      _ = 8 * (L : ℝ) * (q_im : ℝ) * ((Nat.sqrt (2 * L) + 1 : ℕ) : ℝ) := by ring
  · -- Part 2: non-square columns via `sum_divisors_pow_le 1 (2 * L)`
    rw [← Finset.sum_filter]
    have hlog2L_nn : 0 ≤ Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1 := by
      have h1 : (1 : ℝ) ≤ 2 * (L : ℝ) * (r_b : ℝ) := by
        have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        have hrb1R : (1 : ℝ) ≤ (r_b : ℝ) := by exact_mod_cast hrb
        nlinarith
      linarith [Real.log_nonneg h1]
    have hpt : ∀ a ∈ (Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ)).filter (fun a => a ≠ 0),
        (q_im : ℝ) * (((a.natAbs * r_b).divisors.card : ℝ) *
          Real.sqrt ((a.natAbs * r_b : ℕ) : ℝ) *
          (Real.log ((a.natAbs * r_b : ℕ) : ℝ) + 1)) ≤
        (q_im : ℝ) * (r_b : ℝ) * Real.sqrt (2 * (L : ℝ) * (r_b : ℝ)) *
          (Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1) * ((a.natAbs.divisors.card : ℝ)) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haIcc, hne⟩
      rcases Finset.mem_Icc.mp haIcc with ⟨hal, hau⟩
      have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr hne
      have ha_le : a.natAbs ≤ 2 * L := by
        have : (a.natAbs : ℤ) ≤ 2 * (L : ℤ) := by rw [Int.natCast_natAbs, abs_le]; exact ⟨hal, hau⟩
        exact_mod_cast this
      have hprod_le : ((a.natAbs * r_b : ℕ) : ℝ) ≤ 2 * (L : ℝ) * (r_b : ℝ) := by
        have : a.natAbs * r_b ≤ 2 * L * r_b := Nat.mul_le_mul_right r_b ha_le
        have hR : ((a.natAbs * r_b : ℕ) : ℝ) ≤ ((2 * L * r_b : ℕ) : ℝ) := by exact_mod_cast this
        simpa [Nat.cast_mul] using hR
      have hdiv_le : ((a.natAbs * r_b).divisors.card : ℝ) ≤ (a.natAbs.divisors.card : ℝ) * (r_b : ℝ) := by
        have h1 : (a.natAbs * r_b).divisors.card ≤ a.natAbs.divisors.card * r_b.divisors.card :=
          card_divisors_mul_le a.natAbs r_b
        have h2 : r_b.divisors.card ≤ r_b := by
          have hsub : r_b.divisors ⊆ Finset.Icc 1 r_b := fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
          exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
        exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
      have hsq_le : Real.sqrt ((a.natAbs * r_b : ℕ) : ℝ) ≤ Real.sqrt (2 * (L : ℝ) * (r_b : ℝ)) :=
        Real.sqrt_le_sqrt hprod_le
      have hlog_le : Real.log ((a.natAbs * r_b : ℕ) : ℝ) + 1 ≤ Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1 := by
        have hpos : (0 : ℝ) < ((a.natAbs * r_b : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos ha_pos hrb
        linarith [Real.log_le_log hpos hprod_le]
      have hlog_a_nn : 0 ≤ Real.log ((a.natAbs * r_b : ℕ) : ℝ) + 1 := by
        have h1 : (1 : ℝ) ≤ ((a.natAbs * r_b : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos ha_pos hrb
        linarith [Real.log_nonneg h1]
      have hmul3 : ((a.natAbs * r_b).divisors.card : ℝ) *
          Real.sqrt ((a.natAbs * r_b : ℕ) : ℝ) * (Real.log ((a.natAbs * r_b : ℕ) : ℝ) + 1) ≤
          ((a.natAbs.divisors.card : ℝ) * (r_b : ℝ)) *
          Real.sqrt (2 * (L : ℝ) * (r_b : ℝ)) * (Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1) :=
        mul_le_mul (mul_le_mul hdiv_le hsq_le (Real.sqrt_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          hlog_le hlog_a_nn
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
      calc (q_im : ℝ) * (((a.natAbs * r_b).divisors.card : ℝ) *
              Real.sqrt ((a.natAbs * r_b : ℕ) : ℝ) * (Real.log ((a.natAbs * r_b : ℕ) : ℝ) + 1))
          ≤ (q_im : ℝ) * (((a.natAbs.divisors.card : ℝ) * (r_b : ℝ)) *
              Real.sqrt (2 * (L : ℝ) * (r_b : ℝ)) * (Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1)) :=
            mul_le_mul_of_nonneg_left hmul3 (Nat.cast_nonneg _)
        _ = (q_im : ℝ) * (r_b : ℝ) * Real.sqrt (2 * (L : ℝ) * (r_b : ℝ)) *
              (Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1) * (a.natAbs.divisors.card : ℝ) := by ring
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (Nat.cast_nonneg N)).trans ?_
    rw [← Finset.mul_sum]
    have hsum_tau : (∑ a ∈ (Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ)).filter (fun a => a ≠ 0),
        (a.natAbs.divisors.card : ℝ)) ≤ 4 * (L : ℝ) * (Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1) ^ 2 := by
      have hmaps : ∀ a ∈ (Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ)).filter (fun a => a ≠ 0),
          a.natAbs ∈ Finset.Icc 1 (2 * L) := fun a ha => by
        rcases Finset.mem_filter.mp ha with ⟨haIcc, hne⟩
        rcases Finset.mem_Icc.mp haIcc with ⟨hal, hau⟩
        have ha_le : a.natAbs ≤ 2 * L := by
          have : (a.natAbs : ℤ) ≤ 2 * (L : ℤ) := by rw [Int.natCast_natAbs, abs_le]; exact ⟨hal, hau⟩
          exact_mod_cast this
        exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hne, ha_le⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib : ∀ n ∈ Finset.Icc 1 (2 * L),
          (∑ a ∈ ((Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ)).filter (fun a => a ≠ 0)).filter
            (fun a => a.natAbs = n), (a.natAbs.divisors.card : ℝ)) ≤
          2 * ((Nat.divisors n).card : ℝ) ^ 1 := by
        intro n _
        rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2]),
          Finset.sum_const, nsmul_eq_mul, pow_one]
        have hsub : ((Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ)).filter (fun a => a ≠ 0)).filter
            (fun a => a.natAbs = n) ⊆ ({(n : ℤ), -(n : ℤ)} : Finset ℤ) := by
          intro a ha
          have hna := (Finset.mem_filter.mp ha).2
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases Int.natAbs_eq a with h1 | h2
          · left; rw [h1, hna]
          · right; omega
        have hcard2 : (((Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ)).filter (fun a => a ≠ 0)).filter
            (fun a => a.natAbs = n)).card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2) (Nat.cast_nonneg _)
      refine (Finset.sum_le_sum hfib).trans ?_
      rw [← Finset.mul_sum]
      have h1 := sum_divisors_pow_le 1 (2 * L) (by omega)
      have h21 : (2 : ℕ) ^ 1 = 2 := by norm_num
      rw [h21] at h1
      have h2L : ((2 * L : ℕ) : ℝ) = 2 * (L : ℝ) := by push_cast; ring
      rw [h2L] at h1
      have hlog_le : Real.log (2 * (L : ℝ)) ≤ Real.log (2 * (L : ℝ) * (r_b : ℝ)) := by
        apply Real.log_le_log (by positivity)
        have hrb1R : (1 : ℝ) ≤ (r_b : ℝ) := by exact_mod_cast hrb
        nlinarith
      have hlog2_nn : 0 ≤ Real.log (2 * (L : ℝ)) + 1 := by
        have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
        linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (L : ℝ))]
      calc (2 : ℝ) * ∑ n ∈ Finset.Icc 1 (2 * L), ((Nat.divisors n).card : ℝ) ^ 1
          ≤ 2 * (2 * (L : ℝ) * (Real.log (2 * (L : ℝ)) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ 2 * (2 * (L : ℝ) * (Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1) ^ 2) := by gcongr
        _ = 4 * (L : ℝ) * (Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1) ^ 2 := by ring
    have hrb1 : (1 : ℝ) ≤ (r_b : ℝ) := by exact_mod_cast hrb
    calc (N : ℝ) * ((q_im : ℝ) * (r_b : ℝ) * Real.sqrt (2 * (L : ℝ) * (r_b : ℝ)) *
            (Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1) *
            ∑ a ∈ (Finset.Icc (-(2 * L : ℤ)) (2 * L : ℤ)).filter (fun a => a ≠ 0), (a.natAbs.divisors.card : ℝ))
        ≤ (N : ℝ) * ((q_im : ℝ) * (r_b : ℝ) * Real.sqrt (2 * (L : ℝ) * (r_b : ℝ)) *
            (Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1) *
            (4 * (L : ℝ) * (Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1) ^ 2)) := by
            gcongr
      _ ≤ (N : ℝ) * ((q_im : ℝ) * ((r_b : ℝ) * (r_b : ℝ)) * Real.sqrt (2 * (L : ℝ) * (r_b : ℝ)) *
            (Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1) *
            (8 * (L : ℝ) * (Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1) ^ 2)) := by
            have hrb_sq : (r_b : ℝ) ≤ (r_b : ℝ) * (r_b : ℝ) := by nlinarith
            gcongr; norm_num
      _ = 8 * (N : ℝ) * (q_im : ℝ) * ((r_b : ℝ) ^ 2) * (L : ℝ) * Real.sqrt (2 * (L : ℝ) * (r_b : ℝ)) *
            (Real.log (2 * (L : ℝ) * (r_b : ℝ)) + 1) ^ 3 := by ring

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

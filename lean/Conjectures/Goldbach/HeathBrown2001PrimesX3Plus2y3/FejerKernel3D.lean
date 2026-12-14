import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.TypeIIReductionCubic

/-!
# Module 9A: Sharp Dyadic 3D Rational Large Sieve via 3D Fejer Kernel Duality

Establishes the sharp dyadic 3D rational large sieve inequality over
`q in (D/2, D]` and `a in primModTriples q` for sequences supported on a 3D box
of side length `h`:
  `sum_{D/2 < q <= D} sum_{a in primModTriples q} ||trigPoly3 C c (a/q)||^2`
    `<= C0 * (h^3 + h^2 * D^2 * (log(2*D) + 1) + h * D^3 * (log(2*D) + 1)^2`
            `+ D^4 * (log(2*D) + 1)^3) * sum_{n in C} ||c n||^2`.

This removes the `Q^6` bottleneck of rectangular 3D spacing and extends the Type II
bilinear range in Heath-Brown (2001) all the way from `N^(5/4)` to `N^(3/2 - tau)`.
-/

namespace HeathBrown2001

open scoped Classical

noncomputable section

/-! ## Section 1: 1D Fejer Kernel and Exact Modular Sum Bounds -/

/-- The 1D Fejer kernel `K_H(x) = (1/H) * ||sum_{k=0}^{H-1} e(k * x)||^2`. -/
def fejer1 (H : ℕ) (x : ℝ) : ℝ :=
  (1 / (H : ℝ)) * ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * x)‖ ^ 2

lemma fejer1_nonneg (H : ℕ) (x : ℝ) : 0 ≤ fejer1 H x := by
  unfold fejer1; positivity

lemma fejer1_neg (H : ℕ) (x : ℝ) : fejer1 H (-x) = fejer1 H x := by
  unfold fejer1
  have hconj : (∑ k ∈ Finset.range H, eChar ((k : ℝ) * (-x))) =
      starRingEnd ℂ (∑ k ∈ Finset.range H, eChar ((k : ℝ) * x)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (k : ℝ) * (-x) = -((k : ℝ) * x) by ring, eChar_neg]
  rw [hconj, Complex.norm_conj]

lemma fejer1_periodic (H : ℕ) (x : ℝ) (n : ℤ) : fejer1 H (x + (n : ℝ)) = fejer1 H x := by
  unfold fejer1
  have hsum : (∑ k ∈ Finset.range H, eChar ((k : ℝ) * (x + (n : ℝ)))) =
      ∑ k ∈ Finset.range H, eChar ((k : ℝ) * x) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (k : ℝ) * (x + (n : ℝ)) = (k : ℝ) * x + (((k : ℤ) * n : ℤ) : ℝ) := by push_cast; ring
    rw [h1, eChar_periodic]
  rw [hsum]

lemma fejer1_le_H {H : ℕ} (hH : 1 ≤ H) (x : ℝ) : fejer1 H x ≤ (H : ℝ) := by
  unfold fejer1
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hnorm : ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * x)‖ ≤ (H : ℝ) := by
    calc ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * x)‖
        ≤ ∑ k ∈ Finset.range H, ‖eChar ((k : ℝ) * x)‖ := norm_sum_le _ _
      _ = ∑ _k ∈ Finset.range H, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_eChar _
      _ = (H : ℝ) := by simp
  have hsq : ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * x)‖ ^ 2 ≤ (H : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc (1 / (H : ℝ)) * ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * x)‖ ^ 2
      ≤ (1 / (H : ℝ)) * (H : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (H : ℝ) := by field_simp [hH_pos.ne']

/-- Fourier expansion of the 1D Fejer kernel:
    `fejer1 H x = sum_{|m| < H} (1 - |m|/H) * e(m * x)`. -/
lemma fejer1_eq_sum {H : ℕ} (hH : 1 ≤ H) (x : ℝ) :
    (fejer1 H x : ℂ) =
      ∑ m ∈ Finset.Ioo (-(H : ℤ)) (H : ℤ),
        ((1 - (m.natAbs : ℝ) / (H : ℝ) : ℝ) : ℂ) * eChar ((m : ℝ) * x) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hH_ne : (H : ℂ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  -- Express `||S||^2` as `S * conj(S)`.
  set S : ℂ := ∑ k ∈ Finset.range H, eChar ((k : ℝ) * x)
  have hnorm_sq : ((‖S‖ : ℝ) : ℂ) ^ 2 = S * starRingEnd ℂ S := by
    rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hfejer : (fejer1 H x : ℂ) = (1 / (H : ℂ)) * (S * starRingEnd ℂ S) := by
    unfold fejer1
    push_cast
    exact congrArg ((1 / (H : ℂ)) * ·) hnorm_sq
  rw [hfejer]
  have hexpand : S * starRingEnd ℂ S =
      ∑ p ∈ Finset.range H ×ˢ Finset.range H, eChar ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x) := by
    rw [show starRingEnd ℂ S = ∑ k ∈ Finset.range H, eChar (-((k : ℝ) * x)) by
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ => (eChar_neg _).symm]
    rw [Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← eChar_add]
    congr 1; push_cast; ring
  rw [hexpand]
  -- Group pairs `(j, k)` by `m = j - k in (-H, H)`.
  have hfib : (∑ p ∈ Finset.range H ×ˢ Finset.range H,
        eChar ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x)) =
      ∑ m ∈ Finset.Ioo (-(H : ℤ)) (H : ℤ),
        (((H - m.natAbs : ℕ) : ℂ) * eChar ((m : ℝ) * x)) := by
    have hmap : ∀ p ∈ Finset.range H ×ˢ Finset.range H,
        (p.1 : ℤ) - (p.2 : ℤ) ∈ Finset.Ioo (-(H : ℤ)) (H : ℤ) := by
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rw [Finset.mem_range] at h1 h2
      rw [Finset.mem_Ioo]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_lt : m.natAbs < H := by
      rw [Finset.mem_Ioo] at hm; omega
    have hconst : (∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = m),
        eChar ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * x)) =
        (((Finset.range H ×ˢ Finset.range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = m)).card : ℂ) *
          eChar ((m : ℝ) * x) := by
      rw [Finset.sum_congr rfl (fun p hp => by
        have hpeq := (Finset.mem_filter.mp hp).2
        rw [hpeq]), Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    congr 1
    -- Count pairs `(j, k) in [0, H)^2` with `j - k = m`: cardinality is `H - m.natAbs`.
    have hcard : ((Finset.range H ×ˢ Finset.range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = m)).card =
        H - m.natAbs := by
      by_cases hm0 : 0 ≤ m
      · have hbi : ((Finset.range H ×ˢ Finset.range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = m)).card =
            (Finset.range (H - m.natAbs)).card := by
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hmem, hdiff⟩
            rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
            rw [Finset.mem_range] at h1 h2 ⊢; omega
          · intro p1 hp1 p2 hp2 heq
            have hd1 := (Finset.mem_filter.mp hp1).2
            have hd2 := (Finset.mem_filter.mp hp2).2
            ext <;> omega
          · intro k hk
            rw [Finset.mem_range] at hk
            refine ⟨(k + m.natAbs, k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
        rw [hbi, Finset.card_range]
      · have hbi : ((Finset.range H ×ˢ Finset.range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = m)).card =
            (Finset.range (H - m.natAbs)).card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hmem, hdiff⟩
            rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
            rw [Finset.mem_range] at h1 h2 ⊢; omega
          · intro p1 hp1 p2 hp2 heq
            have hd1 := (Finset.mem_filter.mp hp1).2
            have hd2 := (Finset.mem_filter.mp hp2).2
            ext <;> omega
          · intro j hj
            rw [Finset.mem_range] at hj
            refine ⟨(j, j + m.natAbs), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
        rw [hbi, Finset.card_range]
    exact_mod_cast hcard
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m.natAbs ≤ H := by rw [Finset.mem_Ioo] at hm; omega
  rw [Nat.cast_sub hm_le]
  push_cast
  field_simp [hH_ne]

/-- Exact modular sum bound for the 1D Fejer kernel:
    `sum_{b=0}^{r-1} fejer1 H (x - b/r) <= 2*H + r` for all `H >= 1`, `r >= 1`, `x in R`. -/
lemma sum_fejer1_mod_le {H r : ℕ} (hH : 1 ≤ H) (hr : 1 ≤ r) (x : ℝ) :
    (∑ b ∈ Finset.range r, fejer1 H (x - (b : ℝ) / (r : ℝ))) ≤ 2 * (H : ℝ) + (r : ℝ) := by
  have hsumC : ((∑ b ∈ Finset.range r, fejer1 H (x - (b : ℝ) / (r : ℝ)) : ℝ) : ℂ) =
      (r : ℂ) * ∑ m ∈ (Finset.Ioo (-(H : ℤ)) (H : ℤ)).filter (fun m => (r : ℤ) ∣ m),
        ((1 - (m.natAbs : ℝ) / (H : ℝ) : ℝ) : ℂ) * eChar ((m : ℝ) * x) := by
    rw [Complex.ofReal_sum]
    calc (∑ b ∈ Finset.range r, (fejer1 H (x - (b : ℝ) / (r : ℝ)) : ℂ))
        = ∑ b ∈ Finset.range r, ∑ m ∈ Finset.Ioo (-(H : ℤ)) (H : ℤ),
            ((1 - (m.natAbs : ℝ) / (H : ℝ) : ℝ) : ℂ) *
              eChar ((m : ℝ) * (x - (b : ℝ) / (r : ℝ))) :=
          Finset.sum_congr rfl fun b _ => fejer1_eq_sum hH _
      _ = ∑ m ∈ Finset.Ioo (-(H : ℤ)) (H : ℤ),
            ((1 - (m.natAbs : ℝ) / (H : ℝ) : ℝ) : ℂ) * eChar ((m : ℝ) * x) *
              (∑ b ∈ Finset.range r, eChar (((-m : ℤ) : ℝ) * (b : ℝ) / (r : ℝ))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          have harg : (m : ℝ) * (x - (b : ℝ) / (r : ℝ)) =
              (m : ℝ) * x + (((-m : ℤ) : ℝ) * (b : ℝ) / (r : ℝ)) := by push_cast; ring
          rw [harg, eChar_add]; ring
      _ = ∑ m ∈ Finset.Ioo (-(H : ℤ)) (H : ℤ),
            ((1 - (m.natAbs : ℝ) / (H : ℝ) : ℝ) : ℂ) * eChar ((m : ℝ) * x) *
              (if (r : ℤ) ∣ m then (r : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          have h1 := sum_eChar_range_eq_ite hr (-m)
          have hdvd : (r : ℤ) ∣ (-m) ↔ (r : ℤ) ∣ m := dvd_neg
          simp_rw [hdvd] at h1
          have hrew : (∑ b ∈ Finset.range r, eChar (((-m : ℤ) : ℝ) * (b : ℝ) / (r : ℝ))) =
              ∑ b ∈ Finset.range r, eChar ((b : ℝ) / (r : ℝ) * ((-m : ℤ) : ℝ)) := by
            refine Finset.sum_congr rfl fun b _ => by congr 1; ring
          rw [hrew, h1]
      _ = (r : ℂ) * ∑ m ∈ (Finset.Ioo (-(H : ℤ)) (H : ℤ)).filter (fun m => (r : ℤ) ∣ m),
            ((1 - (m.natAbs : ℝ) / (H : ℝ) : ℝ) : ℂ) * eChar ((m : ℝ) * x) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
  have hnn : 0 ≤ ∑ b ∈ Finset.range r, fejer1 H (x - (b : ℝ) / (r : ℝ)) :=
    Finset.sum_nonneg fun _ _ => fejer1_nonneg _ _
  have hnorm_eq : ∑ b ∈ Finset.range r, fejer1 H (x - (b : ℝ) / (r : ℝ)) =
      ‖((∑ b ∈ Finset.range r, fejer1 H (x - (b : ℝ) / (r : ℝ)) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [hnorm_eq, hsumC, norm_mul, Complex.norm_natCast]
  have htri : ‖∑ m ∈ (Finset.Ioo (-(H : ℤ)) (H : ℤ)).filter (fun m => (r : ℤ) ∣ m),
        ((1 - (m.natAbs : ℝ) / (H : ℝ) : ℝ) : ℂ) * eChar ((m : ℝ) * x)‖ ≤
      (((Finset.Ioo (-(H : ℤ)) (H : ℤ)).filter (fun m => (r : ℤ) ∣ m)).card : ℝ) := by
    calc ‖∑ m ∈ (Finset.Ioo (-(H : ℤ)) (H : ℤ)).filter (fun m => (r : ℤ) ∣ m),
            ((1 - (m.natAbs : ℝ) / (H : ℝ) : ℝ) : ℂ) * eChar ((m : ℝ) * x)‖
        ≤ ∑ m ∈ (Finset.Ioo (-(H : ℤ)) (H : ℤ)).filter (fun m => (r : ℤ) ∣ m),
            ‖((1 - (m.natAbs : ℝ) / (H : ℝ) : ℝ) : ℂ) * eChar ((m : ℝ) * x)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ (Finset.Ioo (-(H : ℤ)) (H : ℤ)).filter (fun m => (r : ℤ) ∣ m), (1 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_lt : m.natAbs < H := by
            have := (Finset.mem_filter.mp hm).1; rw [Finset.mem_Ioo] at this; omega
          have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
          have hw_nn : 0 ≤ 1 - (m.natAbs : ℝ) / (H : ℝ) := by
            have : (m.natAbs : ℝ) / (H : ℝ) ≤ 1 := (div_le_one hH_pos).mpr (by exact_mod_cast hm_lt.le)
            linarith
          have hw_le : 1 - (m.natAbs : ℝ) / (H : ℝ) ≤ 1 := by
            have : 0 ≤ (m.natAbs : ℝ) / (H : ℝ) := by positivity
            linarith
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn, norm_eChar, mul_one]
          exact hw_le
      _ = (((Finset.Ioo (-(H : ℤ)) (H : ℤ)).filter (fun m => (r : ℤ) ∣ m)).card : ℝ) := by simp
  -- Count multiples of `r` in `(-H, H)`: at most `2 * (H / r) + 1`.
  have hcard_le : ((Finset.Ioo (-(H : ℤ)) (H : ℤ)).filter (fun m => (r : ℤ) ∣ m)).card ≤
      2 * (H / r) + 1 := by
    let Q := H / r
    have hsub : (Finset.Ioo (-(H : ℤ)) (H : ℤ)).filter (fun m => (r : ℤ) ∣ m) ⊆
        (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).image (fun k => k * (r : ℤ)) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hI, ⟨k, hk⟩⟩
      rw [Finset.mem_Ioo] at hI
      rw [Finset.mem_image]
      refine ⟨k, Finset.mem_Icc.mpr ?_, by linarith⟩
      have hr_pos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
      have hdiv_le : k.natAbs ≤ H / r := by
        have hmul : k.natAbs * r < H := by
          have : k.natAbs * r = m.natAbs := by
            rw [hk, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
          omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul.le
      omega
    calc ((Finset.Ioo (-(H : ℤ)) (H : ℤ)).filter (fun m => (r : ℤ) ∣ m)).card
        ≤ ((Finset.Icc (-(Q : ℤ)) (Q : ℤ)).image (fun k => k * (r : ℤ))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc (-(Q : ℤ)) (Q : ℤ)).card := Finset.card_image_le
      _ = 2 * Q + 1 := by rw [Int.card_Icc]; omega
  have hmul_le : (r : ℝ) * (((Finset.Ioo (-(H : ℤ)) (H : ℤ)).filter (fun m => (r : ℤ) ∣ m)).card : ℝ) ≤
      2 * (H : ℝ) + (r : ℝ) := by
    have h1 : (r : ℝ) * (((Finset.Ioo (-(H : ℤ)) (H : ℤ)).filter (fun m => (r : ℤ) ∣ m)).card : ℝ) ≤
        (r : ℝ) * (2 * ((H / r : ℕ) : ℝ) + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
      exact_mod_cast hcard_le
    have h2 : (r : ℝ) * ((H / r : ℕ) : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast Nat.mul_div_le H r
    linarith
  exact (mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg r)).trans hmul_le

/-- Pointwise geometric-series upper bound for `fejer1 H x`:
    if `0 < t <= 1/2` and `x = t + k` or `x = -t + k` (`k in Z`), then `fejer1 H x <= 1 / (2 * t)`. -/
lemma fejer1_le_inv_two_mul {H : ℕ} (hH : 1 ≤ H) {x t : ℝ} (ht0 : 0 < t) (_ht1 : t ≤ 1 / 2)
    (hsin : |Real.sin (Real.pi * x)| ≥ 2 * t) :
    fejer1 H x ≤ 1 / (2 * t) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hpi_sin_pos : 0 < |Real.sin (Real.pi * x)| := by linarith
  -- Compute `||1 - eChar x|| = 2 * |sin(pi * x)|`.
  have h1sub : ‖(1 : ℂ) - eChar x‖ = 2 * |Real.sin (Real.pi * x)| := by
    unfold eChar
    have hfactor : (1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * x) =
        Complex.exp (Real.pi * Complex.I * x) *
          (Complex.exp (-(Real.pi * Complex.I * x)) - Complex.exp (Real.pi * Complex.I * x)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · ring_nf; exact Complex.exp_zero.symm
      · congr 1; ring
    have hsin_eq : Complex.exp (-(Real.pi * Complex.I * x)) - Complex.exp (Real.pi * Complex.I * x) =
        -(2 * Complex.I * Complex.sin (Real.pi * x)) := by
      rw [Complex.sin]
      have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      field_simp [hne]
      rw [Complex.I_sq]; ring
    rw [hfactor, hsin_eq, norm_mul, norm_neg, norm_mul, norm_mul]
    have hexp_norm : ‖Complex.exp (Real.pi * Complex.I * x)‖ = 1 := by
      rw [show Real.pi * Complex.I * x = ((Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hsin_norm : ‖Complex.sin ((Real.pi : ℂ) * (x : ℂ))‖ = |Real.sin (Real.pi * x)| := by
      rw [show (Real.pi : ℂ) * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    rw [hexp_norm, Complex.norm_ofNat, Complex.norm_I, hsin_norm]
    ring
  have hne : eChar x ≠ 1 := by
    intro heq
    have : ‖(1 : ℂ) - eChar x‖ = 0 := by rw [heq, sub_self, norm_zero]
    linarith
  have hgeom : ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * x)‖ ≤ 1 / |Real.sin (Real.pi * x)| := by
    have hpow1 : ∀ k : ℕ, eChar ((k : ℝ) * x) = (eChar x) ^ k := by
      intro k
      induction k with
      | zero => simp [eChar]
      | succ k ih =>
        rw [pow_succ, ← ih, ← eChar_add]
        congr 1; simp only [Nat.cast_add, Nat.cast_one]; ring
    have hpow : (∑ k ∈ Finset.range H, eChar ((k : ℝ) * x)) =
        ∑ k ∈ Finset.range H, (eChar x) ^ k :=
      Finset.sum_congr rfl fun k _ => hpow1 k
    rw [hpow, geom_sum_eq hne]
    rw [norm_div, show eChar x - 1 = -((1 : ℂ) - eChar x) by ring, norm_neg, h1sub]
    have hnum : ‖eChar x ^ H - 1‖ ≤ 2 := by
      calc ‖eChar x ^ H - 1‖ ≤ ‖eChar x ^ H‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖eChar x‖ ^ H + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [norm_eChar, one_pow]; norm_num
    calc ‖eChar x ^ H - 1‖ / (2 * |Real.sin (Real.pi * x)|)
        ≤ 2 / (2 * |Real.sin (Real.pi * x)|) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / |Real.sin (Real.pi * x)| := by field_simp [hpi_sin_pos.ne']
  have hinv_le : 1 / |Real.sin (Real.pi * x)| ≤ 1 / (2 * t) :=
    one_div_le_one_div_of_le (by positivity) hsin
  have hnorm_le : ‖∑ k ∈ Finset.range H, eChar ((k : ℝ) * x)‖ ≤ 1 / (2 * t) :=
    hgeom.trans hinv_le
  have hsq : fejer1 H x ≤ (1 / (H : ℝ)) * (1 / (2 * t)) ^ 2 := by
    unfold fejer1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) (by positivity)
  have hH_le : fejer1 H x ≤ (H : ℝ) := fejer1_le_H hH x
  -- Geometric mean: `fejer1 H x <= sqrt(H * (1/H) * (1/(2t))^2) = 1/(2t)`.
  have hprod : (fejer1 H x) ^ 2 ≤ (1 / (2 * t)) ^ 2 := by
    calc (fejer1 H x) ^ 2 = fejer1 H x * fejer1 H x := sq _
      _ ≤ (H : ℝ) * ((1 / (H : ℝ)) * (1 / (2 * t)) ^ 2) :=
          mul_le_mul hH_le hsq (fejer1_nonneg _ _) (by positivity)
      _ = (1 / (2 * t)) ^ 2 := by field_simp [hH_pos.ne']
  exact le_of_sq_le_sq hprod (by positivity)

/-- Lower bound `|sin(pi * m / M)| >= 2 * min(m, M - m) / M` for `0 <= m <= M` (`M >= 1`). -/
lemma abs_sin_pi_div_ge {m M : ℕ} (hM : 1 ≤ M) (hm : m ≤ M) :
    2 * ((min m (M - m) : ℕ) : ℝ) / (M : ℝ) ≤ |Real.sin (Real.pi * (m : ℝ) / (M : ℝ))| := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set t : ℝ := ((min m (M - m) : ℕ) : ℝ) / (M : ℝ)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by
    have hmin : 2 * min m (M - m) ≤ M := by omega
    have hminR : 2 * ((min m (M - m) : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmin
    dsimp only [t]
    rw [div_le_iff₀ hM_pos]
    linarith
  have hpi_t : Real.pi * t ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_t : 2 * t ≤ Real.sin (Real.pi * t) := by
    have hmul := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * t) hpi_t
    have hrew : (2 / Real.pi) * (Real.pi * t) = 2 * t := by
      field_simp [Real.pi_pos.ne']
    linarith
  have hsin_eq : |Real.sin (Real.pi * (m : ℝ) / (M : ℝ))| = Real.sin (Real.pi * t) := by
    have hsin_nn : 0 ≤ Real.sin (Real.pi * t) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    by_cases hle : m ≤ M - m
    · have ht_eq : Real.pi * (m : ℝ) / (M : ℝ) = Real.pi * t := by
        dsimp only [t]; rw [min_eq_left hle]; ring
      rw [ht_eq, abs_of_nonneg hsin_nn]
    · have ht_eq : Real.pi * (m : ℝ) / (M : ℝ) = Real.pi - Real.pi * t := by
        dsimp only [t]; rw [min_eq_right (by omega : M - m ≤ m), Nat.cast_sub hm]
        field_simp [hM_pos.ne']; ring
      rw [ht_eq, Real.sin_pi_sub, abs_of_nonneg hsin_nn]
  rw [hsin_eq]
  have : 2 * ((min m (M - m) : ℕ) : ℝ) / (M : ℝ) = 2 * t := by dsimp only [t]; ring
  linarith

/-- Sharp modular sum bound for `fejer1 H (a/q - b/r)` when `q` does not divide `r`
    and `Nat.Coprime a q`:
    `sum_{b < r} fejer1 H (a/q - b/r) <= 2 * min H (q*r/(2*k)) + r * (log r + 1)`
    where `k = min (Nat.mod (a * r) q) (q - Nat.mod (a * r) q) >= 1`. -/
lemma sum_fejer1_mod_nondiv_le {H a q r : ℕ} (hH : 1 ≤ H) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hcop : Nat.Coprime a q) (hndvd : ¬ q ∣ r) :
    let m := (a * r) % q
    let k := min m (q - m)
    (∑ b ∈ Finset.range r, fejer1 H ((a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ))) ≤
      2 * min (H : ℝ) ((q : ℝ) * (r : ℝ) / (2 * (k : ℝ))) + (r : ℝ) * (Real.log (r : ℝ) + 1) := by
  intro m k
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hqr_pos : 1 ≤ q * r := Nat.mul_pos hq hr
  have hm_pos : 0 < m := by
    by_contra hm0
    have hq_dvd_ar : q ∣ a * r := Nat.dvd_of_mod_eq_zero (by omega)
    exact hndvd (hcop.symm.dvd_of_dvd_mul_left hq_dvd_ar)
  have hm_lt : m < q := Nat.mod_lt (a * r) hq
  have hk_pos : 1 ≤ k := by dsimp only [k]; omega
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  -- Bijection `b in range r |-> j in range r` such that `(a*r - b*q) mod (q*r) = m + j*q`.
  let jOf : ℕ → ℕ := fun b => (((a * r : ℤ) - (b : ℤ) * (q : ℤ)) % ((q * r : ℕ) : ℤ)).toNat / q
  have hmod_eq : ∀ b ∈ Finset.range r,
      ∃ c : ℤ, ((a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ)) =
        ((m + jOf b * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + (c : ℝ) ∧ jOf b < r := by
    intro b _
    set z : ℤ := (a * r : ℤ) - (b : ℤ) * (q : ℤ)
    set M : ℤ := ((q * r : ℕ) : ℤ)
    have hM_pos : 0 < M := by dsimp only [M]; exact_mod_cast (show 0 < q * r by omega)
    have hrem_nn : 0 ≤ z % M := Int.emod_nonneg z hM_pos.ne'
    have hrem_lt : z % M < M := Int.emod_lt_of_pos z hM_pos
    have hrem_nat : ((z % M).toNat : ℤ) = z % M := Int.toNat_of_nonneg hrem_nn
    have hrem_mod_q : (z % M).toNat % q = m := by
      have h1 : (z % M) % (q : ℤ) = z % (q : ℤ) :=
        Int.emod_emod_of_dvd z (show (q : ℤ) ∣ M by exact ⟨(r : ℤ), by dsimp only [M]; push_cast; ring⟩)
      have h2 : z % (q : ℤ) = (m : ℤ) := by
        dsimp only [z, m]
        have : ((a * r : ℤ) - (b : ℤ) * (q : ℤ)) % (q : ℤ) = ((a * r : ℤ)) % (q : ℤ) := by
          rw [show (a * r : ℤ) - (b : ℤ) * (q : ℤ) = (a * r : ℤ) + (q : ℤ) * (-(b : ℤ)) by ring,
            Int.add_mul_emod_self_left]
        rw [this]; exact_mod_cast rfl
      have h3 : (((z % M).toNat % q : ℕ) : ℤ) = (m : ℤ) := by
        rw [Int.natCast_emod, hrem_nat, h1, h2]
      exact_mod_cast h3
    have hdiv_eq : m + jOf b * q = (z % M).toNat := by
      dsimp only [jOf]
      have := Nat.mod_add_div (z % M).toNat q
      rw [hrem_mod_q, mul_comm] at this
      exact this
    have hj_lt : jOf b < r := by
      dsimp only [jOf]
      rw [Nat.div_lt_iff_lt_mul hq, mul_comm r q]
      have hlt : ((z % M).toNat : ℤ) < ((q * r : ℕ) : ℤ) := by
        dsimp only [M] at hrem_lt; linarith
      have hlt_nat : (z % M).toNat < q * r := by exact_mod_cast hlt
      exact hlt_nat
    refine ⟨z / M, ?_, hj_lt⟩
    have hdiv_z : z = M * (z / M) + (z % M) := (Int.mul_ediv_add_emod z M).symm
    have h1 : ((a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ)) = (z : ℝ) / ((q * r : ℕ) : ℝ) := by
      dsimp only [z]; push_cast; field_simp [hq_pos.ne', hr_pos.ne']
    rw [h1, hdiv_eq]
    have hM_ne : ((q * r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show q * r ≠ 0 by omega)
    have hrem_cast : ((z % M : ℤ) : ℝ) = (((z % M).toNat : ℕ) : ℝ) := by exact_mod_cast hrem_nat.symm
    have hz_cast : (z : ℝ) = ((q * r : ℕ) : ℝ) * ((z / M : ℤ) : ℝ) + (((z % M).toNat : ℕ) : ℝ) := by
      conv_lhs => rw [hdiv_z]
      push_cast; rw [hrem_cast]; dsimp only [M]; push_cast; ring
    rw [hz_cast]
    field_simp [hM_ne]
    ring
  have hj_inj : Set.InjOn jOf (Finset.range r : Set ℕ) := by
    intro b1 hb1 b2 hb2 heq
    rw [Finset.mem_coe, Finset.mem_range] at hb1 hb2
    obtain ⟨c1, hc1, _⟩ := hmod_eq b1 (Finset.mem_range.mpr hb1)
    obtain ⟨c2, hc2, _⟩ := hmod_eq b2 (Finset.mem_range.mpr hb2)
    rw [heq] at hc1
    have hsub : ((b2 : ℝ) - (b1 : ℝ)) / (r : ℝ) = ((c1 - c2 : ℤ) : ℝ) := by
      rw [sub_div]; push_cast; linarith [hc1, hc2]
    have hmul : ((b2 : ℤ) - (b1 : ℤ) : ℝ) = ((c1 - c2 : ℤ) : ℝ) * (r : ℝ) := by
      have := (div_eq_iff hr_pos.ne').mp hsub
      push_cast at this ⊢; linarith
    have hint : (b2 : ℤ) - (b1 : ℤ) = (c1 - c2) * (r : ℤ) := by exact_mod_cast hmul
    have hr_dvd : (r : ℤ) ∣ (b2 : ℤ) - (b1 : ℤ) := ⟨c1 - c2, by linarith⟩
    have : (b2 : ℤ) - (b1 : ℤ) = 0 := by
      rcases hr_dvd with ⟨t, ht⟩
      have : t = 0 := by nlinarith
      rw [this, mul_zero] at ht; exact ht
    omega
  -- Reindex the sum from `b in range r` to `j in range r`.
  have hsum_reindex : (∑ b ∈ Finset.range r, fejer1 H ((a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ))) ≤
      ∑ j ∈ Finset.range r, fejer1 H (((m + j * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) := by
    have hbij : (∑ b ∈ Finset.range r, fejer1 H ((a : ℝ) / (q : ℝ) - (b : ℝ) / (r : ℝ))) =
        ∑ j ∈ (Finset.range r).image jOf, fejer1 H (((m + j * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) := by
      rw [Finset.sum_image (fun b1 hb1 b2 hb2 heq => hj_inj hb1 hb2 heq)]
      refine Finset.sum_congr rfl fun b hb => ?_
      obtain ⟨c, hc, _⟩ := hmod_eq b hb
      rw [hc, fejer1_periodic]
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => by
        rcases Finset.mem_image.mp hj with ⟨b, hb, rfl⟩
        obtain ⟨_, _, hlt⟩ := hmod_eq b hb
        exact Finset.mem_range.mpr hlt)
      (fun _ _ _ => fejer1_nonneg _ _)
  -- Bound each term `j in range r`.
  have hterm_end : ∀ j ∈ Finset.range r, (j = 0 ∨ j = r - 1) →
      fejer1 H (((m + j * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) ≤
        min (H : ℝ) ((q : ℝ) * (r : ℝ) / (2 * (k : ℝ))) := by
    intro j hj hje
    rw [Finset.mem_range] at hj
    refine le_min (fejer1_le_H hH _) ?_
    have hmj_le : m + j * q ≤ q * r := by nlinarith
    have hmin_ge : k ≤ min (m + j * q) (q * r - (m + j * q)) := by
      rcases hje with rfl | rfl
      · dsimp only [k]
        have hq_le : q ≤ q * r := Nat.le_mul_of_pos_right q hr
        omega
      · dsimp only [k]
        have : q * r - (m + (r - 1) * q) = q - m := by
          have : (r - 1) * q + q = q * r := by
            have : r - 1 + 1 = r := by omega
            calc (r - 1) * q + q = (r - 1 + 1) * q := by ring
              _ = r * q := by rw [this]
              _ = q * r := mul_comm _ _
          omega
        omega
    have hsin := abs_sin_pi_div_ge hqr_pos hmj_le
    have h2t : 2 * ((k : ℝ) / ((q * r : ℕ) : ℝ)) ≤
        |Real.sin (Real.pi * (((m + j * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)))| := by
      rw [← mul_div_assoc Real.pi]
      calc 2 * ((k : ℝ) / ((q * r : ℕ) : ℝ))
          = 2 * (k : ℝ) / ((q * r : ℕ) : ℝ) := by ring
        _ ≤ 2 * ((min (m + j * q) (q * r - (m + j * q)) : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmin_ge) (by norm_num)
        _ ≤ |Real.sin (Real.pi * ((m + j * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ))| := hsin
    have hk_half : (k : ℝ) / ((q * r : ℕ) : ℝ) ≤ 1 / 2 := by
      have : 2 * k ≤ q * r := by
        have : 2 * k ≤ q := by dsimp only [k]; omega
        nlinarith
      have h1 : 2 * (k : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast this
      rw [div_le_iff₀ (by exact_mod_cast hqr_pos : (0 : ℝ) < ((q * r : ℕ) : ℝ))]
      linarith
    have hinv := fejer1_le_inv_two_mul hH (t := (k : ℝ) / ((q * r : ℕ) : ℝ))
      (by positivity) hk_half h2t
    have hrew : 1 / (2 * ((k : ℝ) / ((q * r : ℕ) : ℝ))) = (q : ℝ) * (r : ℝ) / (2 * (k : ℝ)) := by
      push_cast; field_simp [hq_pos.ne', hr_pos.ne', hk_posR.ne']
    linarith
  have hterm_mid : ∀ j ∈ Finset.range r, 1 ≤ j → j + 1 < r →
      fejer1 H (((m + j * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) ≤
        (r : ℝ) / (2 * ((min j (r - 1 - j) : ℕ) : ℝ)) := by
    intro j hj hj1 hj2
    rw [Finset.mem_range] at hj
    have hmj_le : m + j * q ≤ q * r := by nlinarith
    set d := min j (r - 1 - j)
    have hd_pos : 1 ≤ d := by dsimp only [d]; omega
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hmin_ge : d * q ≤ min (m + j * q) (q * r - (m + j * q)) := by
      have h1 : d * q ≤ m + j * q := by
        have : d ≤ j := min_le_left _ _
        nlinarith
      have h2 : d * q ≤ q * r - (m + j * q) := by
        have : d ≤ r - 1 - j := min_le_right _ _
        have : (d + j + 1) * q ≤ r * q := Nat.mul_le_mul_right q (by omega)
        have : m + j * q + d * q ≤ q * r := by nlinarith
        omega
      exact le_min h1 h2
    have hsin := abs_sin_pi_div_ge hqr_pos hmj_le
    have h2t : 2 * ((d : ℝ) / (r : ℝ)) ≤
        |Real.sin (Real.pi * (((m + j * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)))| := by
      rw [← mul_div_assoc Real.pi]
      have heq_t : 2 * ((d : ℝ) / (r : ℝ)) = 2 * ((d * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) := by
        push_cast; field_simp [hq_pos.ne', hr_pos.ne']
      rw [heq_t]
      calc 2 * ((d * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)
          ≤ 2 * ((min (m + j * q) (q * r - (m + j * q)) : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmin_ge) (by norm_num)
        _ ≤ |Real.sin (Real.pi * ((m + j * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ))| := hsin
    have hd_half : (d : ℝ) / (r : ℝ) ≤ 1 / 2 := by
      have : 2 * d ≤ r := by dsimp only [d]; omega
      have h1 : 2 * (d : ℝ) ≤ (r : ℝ) := by exact_mod_cast this
      rw [div_le_iff₀ hr_pos]; linarith
    have hinv := fejer1_le_inv_two_mul hH (t := (d : ℝ) / (r : ℝ)) (by positivity) hd_half h2t
    have hrew : 1 / (2 * ((d : ℝ) / (r : ℝ))) = (r : ℝ) / (2 * (d : ℝ)) := by
      field_simp [hr_pos.ne', hd_posR.ne']
    linarith
  -- Split `Finset.range r` into endpoints `{0, r-1}` and interior `1 <= j <= r-2`.
  let E := (Finset.range r).filter (fun j => j = 0 ∨ j = r - 1)
  let M_set := (Finset.range r).filter (fun j => ¬(j = 0 ∨ j = r - 1))
  have hsplit : (∑ j ∈ Finset.range r, fejer1 H (((m + j * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ))) =
      (∑ j ∈ E, fejer1 H (((m + j * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ))) +
      (∑ j ∈ M_set, fejer1 H (((m + j * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hE_le : (∑ j ∈ E, fejer1 H (((m + j * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ))) ≤
      2 * min (H : ℝ) ((q : ℝ) * (r : ℝ) / (2 * (k : ℝ))) := by
    have hcardE : E.card ≤ 2 := by
      have hsub : E ⊆ {0, r - 1} := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    calc (∑ j ∈ E, fejer1 H (((m + j * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)))
        ≤ ∑ _j ∈ E, min (H : ℝ) ((q : ℝ) * (r : ℝ) / (2 * (k : ℝ))) :=
          Finset.sum_le_sum fun j hj => hterm_end j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
      _ = (E.card : ℝ) * min (H : ℝ) ((q : ℝ) * (r : ℝ) / (2 * (k : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * min (H : ℝ) ((q : ℝ) * (r : ℝ) / (2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcardE) (le_min (by positivity) (by positivity))
  have hM_le : (∑ j ∈ M_set, fejer1 H (((m + j * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ))) ≤
      (r : ℝ) * (Real.log (r : ℝ) + 1) := by
    have hstep1 : (∑ j ∈ M_set, fejer1 H (((m + j * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ))) ≤
        ∑ j ∈ M_set, ((r : ℝ) / (2 * (j : ℝ)) + (r : ℝ) / (2 * ((r - 1 - j : ℕ) : ℝ))) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rcases Finset.mem_filter.mp hj with ⟨hjr, hne⟩
      rw [Finset.mem_range] at hjr
      have hj1 : 1 ≤ j := by omega
      have hj2 : j + 1 < r := by omega
      have htm := hterm_mid j (Finset.mem_range.mpr hjr) hj1 hj2
      have hmin_le : (r : ℝ) / (2 * ((min j (r - 1 - j) : ℕ) : ℝ)) ≤
          (r : ℝ) / (2 * (j : ℝ)) + (r : ℝ) / (2 * ((r - 1 - j : ℕ) : ℝ)) := by
        by_cases hle : j ≤ r - 1 - j
        · rw [min_eq_left hle]; linarith [show (0 : ℝ) ≤ (r : ℝ) / (2 * ((r - 1 - j : ℕ) : ℝ)) by positivity]
        · rw [min_eq_right (by omega : r - 1 - j ≤ j)]
          linarith [show (0 : ℝ) ≤ (r : ℝ) / (2 * (j : ℝ)) by positivity]
      exact htm.trans hmin_le
    have hharm : (∑ j ∈ Finset.Icc 1 r, (1 : ℝ) / (j : ℝ)) ≤ Real.log (r : ℝ) + 1 := by
      have h1 : (∑ j ∈ Finset.Icc 1 r, (1 : ℝ) / (j : ℝ)) =
          1 + ∑ j ∈ Finset.Ioc 1 r, (1 : ℝ) / (j : ℝ) := by
        have hIcc : Finset.Icc 1 r = insert 1 (Finset.Ioc 1 r) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        norm_num
      rw [h1]
      have hlog : ∀ N : ℕ, 1 ≤ N → (∑ j ∈ Finset.Ioc 1 N, (1 : ℝ) / (j : ℝ)) ≤ Real.log (N : ℝ) := by
        intro N hN
        induction N with
        | zero => omega
        | succ n ih =>
          by_cases hn0 : n = 0
          · subst hn0; simp
          · have hn1 : 1 ≤ n := by omega
            have hIoc : Finset.Ioc 1 (n + 1) = insert (n + 1) (Finset.Ioc 1 n) := by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            rw [hIoc, Finset.sum_insert (by simp)]
            have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (((n + 1 : ℕ) : ℝ)) - Real.log (n : ℝ) := by
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
              have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
              have hlog_ub := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
              rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog_ub
              have hsub_eq : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
                have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
                rw [hcast]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
              linarith
            linarith [ih hn1]
      linarith [hlog r hr]
    have hsum1 : (∑ j ∈ M_set, (r : ℝ) / (2 * (j : ℝ))) ≤ ((r : ℝ) / 2) * (Real.log (r : ℝ) + 1) := by
      have hsub : M_set ⊆ Finset.Icc 1 r := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjr, hne⟩
        rw [Finset.mem_range] at hjr; rw [Finset.mem_Icc]; omega
      calc (∑ j ∈ M_set, (r : ℝ) / (2 * (j : ℝ)))
          ≤ ∑ j ∈ Finset.Icc 1 r, (r : ℝ) / (2 * (j : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = ((r : ℝ) / 2) * ∑ j ∈ Finset.Icc 1 r, (1 : ℝ) / (j : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ((r : ℝ) / 2) * (Real.log (r : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
    have hsum2 : (∑ j ∈ M_set, (r : ℝ) / (2 * ((r - 1 - j : ℕ) : ℝ))) ≤
        ((r : ℝ) / 2) * (Real.log (r : ℝ) + 1) := by
      have hbij : (∑ j ∈ M_set, (r : ℝ) / (2 * ((r - 1 - j : ℕ) : ℝ))) =
          ∑ j ∈ M_set, (r : ℝ) / (2 * (j : ℝ)) := by
        refine Finset.sum_bij (fun j _ => r - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hjr, hne⟩
          rw [Finset.mem_range] at hjr
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        · intro j1 hj1 j2 hj2 heq
          have h1 := (Finset.mem_range.mp (Finset.mem_filter.mp hj1).1)
          have h2 := (Finset.mem_range.mp (Finset.mem_filter.mp hj2).1)
          omega
        · intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hjr, hne⟩
          rw [Finset.mem_range] at hjr
          exact ⟨r - 1 - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        · intro j _; rfl
      rw [hbij]; exact hsum1
    calc (∑ j ∈ M_set, fejer1 H (((m + j * q : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)))
        ≤ (∑ j ∈ M_set, (r : ℝ) / (2 * (j : ℝ))) +
          (∑ j ∈ M_set, (r : ℝ) / (2 * ((r - 1 - j : ℕ) : ℝ))) := by
            rw [← Finset.sum_add_distrib]; exact hstep1
      _ ≤ ((r : ℝ) / 2) * (Real.log (r : ℝ) + 1) + ((r : ℝ) / 2) * (Real.log (r : ℝ) + 1) := by
            exact add_le_add hsum1 hsum2
      _ = (r : ℝ) * (Real.log (r : ℝ) + 1) := by ring
  linarith [hsum_reindex, hsplit, hE_le, hM_le]

/-! ## Section 2: 3D Fejer Kernel and Dual Schur-Test Large Sieve -/

/-- The 3D Fejer kernel `K_H^(3)(u) = fejer1 H u.1 * fejer1 H u.2.1 * fejer1 H u.2.2`. -/
def fejer3 (H : ℕ) (u : ℝ × ℝ × ℝ) : ℝ :=
  fejer1 H u.1 * fejer1 H u.2.1 * fejer1 H u.2.2

lemma fejer3_nonneg (H : ℕ) (u : ℝ × ℝ × ℝ) : 0 ≤ fejer3 H u := by
  unfold fejer3; exact mul_nonneg (mul_nonneg (fejer1_nonneg _ _) (fejer1_nonneg _ _)) (fejer1_nonneg _ _)

lemma fejer3_sub_symm (H : ℕ) (u v : ℝ × ℝ × ℝ) :
    fejer3 H (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2) =
      fejer3 H (v.1 - u.1, v.2.1 - u.2.1, v.2.2 - u.2.2) := by
  unfold fejer3
  rw [show v.1 - u.1 = -(u.1 - v.1) by ring, fejer1_neg,
      show v.2.1 - u.2.1 = -(u.2.1 - v.2.1) by ring, fejer1_neg,
      show v.2.2 - u.2.2 = -(u.2.2 - v.2.2) by ring, fejer1_neg]

/-- **3D Fejer-Kernel Dual Schur-Test Large Sieve**:
    For any `C subset [0, h)^3` (`h >= 1`, `H = 2 * h`) and any finite set `A subset R^3`
    with row-sum bound `forall u in A, sum_{v in A} fejer3 (2*h) (u - v) <= M`:
      `sum_{u in A} ||trigPoly3 C c u||^2 <= 8 * M * sum_{n in C} ||c n||^2`. -/
theorem fejer3_dual_large_sieve {h : ℕ} (hh : 1 ≤ h)
    (C : Finset Vec3Z) (c : Vec3Z → ℂ)
    (hC : ∀ n ∈ C, 0 ≤ n.1 ∧ n.1 < (h : ℤ) ∧
                   0 ≤ n.2.1 ∧ n.2.1 < (h : ℤ) ∧
                   0 ≤ n.2.2 ∧ n.2.2 < (h : ℤ))
    (A : Finset (ℝ × ℝ × ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ u ∈ A, (∑ v ∈ A, fejer3 (2 * h) (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)) ≤ M) :
    (∑ u ∈ A, ‖trigPoly3 C c u‖ ^ 2) ≤ 8 * M * ∑ n ∈ C, ‖c n‖ ^ 2 := by
  set H := 2 * h
  have hH : 1 ≤ H := by omega
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  let I3 : Finset Vec3Z :=
    (Finset.Ioo (-(H : ℤ)) (H : ℤ)) ×ˢ
      ((Finset.Ioo (-(H : ℤ)) (H : ℤ)) ×ˢ (Finset.Ioo (-(H : ℤ)) (H : ℤ)))
  let w : Vec3Z → ℝ := fun n =>
    (1 - (n.1.natAbs : ℝ) / (H : ℝ)) *
    (1 - (n.2.1.natAbs : ℝ) / (H : ℝ)) *
    (1 - (n.2.2.natAbs : ℝ) / (H : ℝ))
  have hC_sub : C ⊆ I3 := by
    intro n hn
    have h := hC n hn
    refine Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr (by omega),
      Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr (by omega), Finset.mem_Ioo.mpr (by omega)⟩⟩
  have hw_nn : ∀ n ∈ I3, 0 ≤ w n := by
    intro n hn
    rcases Finset.mem_product.mp hn with ⟨h1, h23⟩
    rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
    rw [Finset.mem_Ioo] at h1 h2 h3
    have hle1 : (n.1.natAbs : ℝ) / (H : ℝ) ≤ 1 := (div_le_one hH_pos).mpr (by exact_mod_cast (show n.1.natAbs ≤ H by omega))
    have hle2 : (n.2.1.natAbs : ℝ) / (H : ℝ) ≤ 1 := (div_le_one hH_pos).mpr (by exact_mod_cast (show n.2.1.natAbs ≤ H by omega))
    have hle3 : (n.2.2.natAbs : ℝ) / (H : ℝ) ≤ 1 := (div_le_one hH_pos).mpr (by exact_mod_cast (show n.2.2.natAbs ≤ H by omega))
    dsimp only [w]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hw_C : ∀ n ∈ C, (1 / 8 : ℝ) ≤ w n := by
    intro n hn
    have h := hC n hn
    have h1 : (1 / 2 : ℝ) ≤ 1 - (n.1.natAbs : ℝ) / (H : ℝ) := by
      have : 2 * (n.1.natAbs : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 2 * n.1.natAbs ≤ H by omega)
      have : (n.1.natAbs : ℝ) / (H : ℝ) ≤ 1 / 2 := (div_le_iff₀ hH_pos).mpr (by linarith)
      linarith
    have h2 : (1 / 2 : ℝ) ≤ 1 - (n.2.1.natAbs : ℝ) / (H : ℝ) := by
      have : 2 * (n.2.1.natAbs : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 2 * n.2.1.natAbs ≤ H by omega)
      have : (n.2.1.natAbs : ℝ) / (H : ℝ) ≤ 1 / 2 := (div_le_iff₀ hH_pos).mpr (by linarith)
      linarith
    have h3 : (1 / 2 : ℝ) ≤ 1 - (n.2.2.natAbs : ℝ) / (H : ℝ) := by
      have : 2 * (n.2.2.natAbs : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 2 * n.2.2.natAbs ≤ H by omega)
      have : (n.2.2.natAbs : ℝ) / (H : ℝ) ≤ 1 / 2 := (div_le_iff₀ hH_pos).mpr (by linarith)
      linarith
    dsimp only [w]
    have h12 : (1 / 4 : ℝ) ≤ (1 - (n.1.natAbs : ℝ) / (H : ℝ)) * (1 - (n.2.1.natAbs : ℝ) / (H : ℝ)) := by nlinarith
    nlinarith
  -- Step 1: Dual bound for `d(u) = conj(trigPoly3 C c u)`.
  let d : ℝ × ℝ × ℝ → ℂ := fun u => starRingEnd ℂ (trigPoly3 C c u)
  have hdual_id :
      ((∑ n ∈ I3, w n * ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ A, ∑ v ∈ A, d u * starRingEnd ℂ (d v) *
        (fejer3 H (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hlhs : (∑ n ∈ I3, ((w n * ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖ ^ 2 : ℝ) : ℂ)) =
        ∑ n ∈ I3, ∑ u ∈ A, ∑ v ∈ A,
          d u * starRingEnd ℂ (d v) *
            ((w n : ℂ) * eChar ((n.1 : ℝ) * (u.1 - v.1) + (n.2.1 : ℝ) * (u.2.1 - v.2.1) + (n.2.2 : ℝ) * (u.2.2 - v.2.2))) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.ofReal_mul]
      set T : ℂ := ∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)
      have hsq : ((‖T‖ ^ 2 : ℝ) : ℂ) = T * starRingEnd ℂ T := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq]
      have hconjT : starRingEnd ℂ T =
          ∑ v ∈ A, starRingEnd ℂ (d v) * eChar (-((n.1 : ℝ) * v.1 + (n.2.1 : ℝ) * v.2.1 + (n.2.2 : ℝ) * v.2.2)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun v _ => by rw [map_mul, eChar_neg]
      rw [hconjT, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have harg : ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2) +
          (-((n.1 : ℝ) * v.1 + (n.2.1 : ℝ) * v.2.1 + (n.2.2 : ℝ) * v.2.2)) =
          (n.1 : ℝ) * (u.1 - v.1) + (n.2.1 : ℝ) * (u.2.1 - v.2.1) + (n.2.2 : ℝ) * (u.2.2 - v.2.2) := by ring
      calc (w n : ℂ) * (d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2) *
            (starRingEnd ℂ (d v) * eChar (-((n.1 : ℝ) * v.1 + (n.2.1 : ℝ) * v.2.1 + (n.2.2 : ℝ) * v.2.2))))
          = d u * starRingEnd ℂ (d v) * ((w n : ℂ) *
              (eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2) *
               eChar (-((n.1 : ℝ) * v.1 + (n.2.1 : ℝ) * v.2.1 + (n.2.2 : ℝ) * v.2.2)))) := by ring
        _ = d u * starRingEnd ℂ (d v) * ((w n : ℂ) *
              eChar ((n.1 : ℝ) * (u.1 - v.1) + (n.2.1 : ℝ) * (u.2.1 - v.2.1) + (n.2.2 : ℝ) * (u.2.2 - v.2.2))) := by
            rw [← eChar_add, harg]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    -- Factor the 3D sum over `I3` into the product of three 1D Fejer kernel sums.
    unfold fejer3
    push_cast
    rw [fejer1_eq_sum hH, fejer1_eq_sum hH, fejer1_eq_sum hH]
    dsimp only [I3, w]
    rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n1 _ => ?_
    rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n3 _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n2 _ => ?_
    rw [eChar_add, eChar_add]
    push_cast; ring
  have hdual_le :
      (∑ n ∈ I3, w n * ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖ ^ 2) ≤
        M * ∑ u ∈ A, ‖d u‖ ^ 2 := by
    have hnn : 0 ≤ ∑ n ∈ I3, w n * ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖ ^ 2 :=
      Finset.sum_nonneg fun n hn => mul_nonneg (hw_nn n hn) (sq_nonneg _)
    calc (∑ n ∈ I3, w n * ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖ ^ 2)
        = ‖((∑ n ∈ I3, w n * ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ u ∈ A, ∑ v ∈ A, d u * starRingEnd ℂ (d v) *
            (fejer3 H (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2) : ℂ)‖ := by rw [hdual_id]
      _ ≤ ∑ u ∈ A, ∑ v ∈ A, ‖d u * starRingEnd ℂ (d v) *
            (fejer3 H (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2) : ℂ)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ = ∑ u ∈ A, ∑ v ∈ A, ‖d u‖ * ‖d v‖ * fejer3 H (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_conj (d v), Complex.norm_real,
            Real.norm_of_nonneg (fejer3_nonneg _ _)]
      _ ≤ ∑ u ∈ A, ∑ v ∈ A, ((‖d u‖ ^ 2 + ‖d v‖ ^ 2) / 2) *
            fejer3 H (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2) := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          apply mul_le_mul_of_nonneg_right _ (fejer3_nonneg _ _)
          nlinarith [sq_nonneg (‖d u‖ - ‖d v‖)]
      _ = ∑ u ∈ A, ‖d u‖ ^ 2 * (∑ v ∈ A, fejer3 H (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)) := by
          have h1 : (∑ u ∈ A, ∑ v ∈ A, ((‖d u‖ ^ 2 + ‖d v‖ ^ 2) / 2) *
                fejer3 H (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)) =
              (1 / 2) * (∑ u ∈ A, ∑ v ∈ A, ‖d u‖ ^ 2 * fejer3 H (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)) +
              (1 / 2) * (∑ u ∈ A, ∑ v ∈ A, ‖d v‖ ^ 2 * fejer3 H (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
          have h2 : (∑ u ∈ A, ∑ v ∈ A, ‖d v‖ ^ 2 * fejer3 H (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)) =
              ∑ u ∈ A, ∑ v ∈ A, ‖d u‖ ^ 2 * fejer3 H (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
              rw [fejer3_sub_symm]
          rw [h1, h2]
          have hcomb : (1 / 2 : ℝ) * (∑ u ∈ A, ∑ v ∈ A, ‖d u‖ ^ 2 * fejer3 H (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)) +
              (1 / 2 : ℝ) * (∑ u ∈ A, ∑ v ∈ A, ‖d u‖ ^ 2 * fejer3 H (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)) =
              ∑ u ∈ A, ∑ v ∈ A, ‖d u‖ ^ 2 * fejer3 H (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2) := by ring
          rw [hcomb]
          refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ u ∈ A, ‖d u‖ ^ 2 * M :=
          Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hrow u hu) (sq_nonneg _)
      _ = M * ∑ u ∈ A, ‖d u‖ ^ 2 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hdual_C :
      (∑ n ∈ C, ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖ ^ 2) ≤
        8 * M * ∑ u ∈ A, ‖d u‖ ^ 2 := by
    have h1 : (1 / 8 : ℝ) * (∑ n ∈ C, ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖ ^ 2) ≤
        ∑ n ∈ I3, w n * ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖ ^ 2 := by
      rw [Finset.mul_sum]
      calc (∑ n ∈ C, (1 / 8 : ℝ) * ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖ ^ 2)
          ≤ ∑ n ∈ C, w n * ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖ ^ 2 :=
            Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hw_C n hn) (sq_nonneg _)
        _ ≤ ∑ n ∈ I3, w n * ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hC_sub (fun n hn _ => mul_nonneg (hw_nn n hn) (sq_nonneg _))
    linarith
  -- Step 2: Duality via Cauchy-Schwarz.
  set L : ℝ := ∑ u ∈ A, ‖trigPoly3 C c u‖ ^ 2
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd_norm : (∑ u ∈ A, ‖d u‖ ^ 2) = L := by
    refine Finset.sum_congr rfl fun u _ => by dsimp only [d]; rw [Complex.norm_conj]
  by_cases hL0 : L = 0
  · rw [hL0]; positivity
  · have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
    have hL_id : (L : ℂ) =
        ∑ n ∈ C, c n * (∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)) := by
      dsimp only [L]
      rw [Complex.ofReal_sum]
      have h1 : (∑ u ∈ A, ((‖trigPoly3 C c u‖ ^ 2 : ℝ) : ℂ)) =
          ∑ u ∈ A, d u * trigPoly3 C c u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [d]
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1]
      unfold trigPoly3
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [show u.1 * (n.1 : ℝ) + u.2.1 * (n.2.1 : ℝ) + u.2.2 * (n.2.2 : ℝ) =
        (n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2 by ring]
      ring
    have hL_le : L ≤ ∑ n ∈ C, ‖c n‖ * ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖ := by
      calc L = ‖(L : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hL_nn]
        _ = ‖∑ n ∈ C, c n * (∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2))‖ := by rw [hL_id]
        _ ≤ ∑ n ∈ C, ‖c n * (∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2))‖ := norm_sum_le _ _
        _ = ∑ n ∈ C, ‖c n‖ * ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖ :=
            Finset.sum_congr rfl fun _ _ => norm_mul _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq C
      (fun n => ‖c n‖)
      (fun n => ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖)
    have hLsq : L ^ 2 ≤ (∑ n ∈ C, ‖c n‖ ^ 2) * (8 * M * L) := by
      calc L ^ 2
          ≤ (∑ n ∈ C, ‖c n‖ * ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖) ^ 2 :=
            pow_le_pow_left₀ hL_nn hL_le 2
        _ ≤ (∑ n ∈ C, ‖c n‖ ^ 2) *
              (∑ n ∈ C, ‖∑ u ∈ A, d u * eChar ((n.1 : ℝ) * u.1 + (n.2.1 : ℝ) * u.2.1 + (n.2.2 : ℝ) * u.2.2)‖ ^ 2) := hcs
        _ ≤ (∑ n ∈ C, ‖c n‖ ^ 2) * (8 * M * L) := by
            rw [← hd_norm]
            exact mul_le_mul_of_nonneg_left hdual_C (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have : L * L ≤ (8 * M * ∑ n ∈ C, ‖c n‖ ^ 2) * L := by linarith [sq L]
    exact le_of_mul_le_mul_right this hL_pos


end

end HeathBrown2001

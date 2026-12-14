import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIBandDispersion

/-!
# Module 8S: Short-Box Mobius Band Closure & Sharp Lower-Cutoff Dispersion
(Heath-Brown 2001, Sections 11-13)

This module closes the intermediate-band Type II bilinear sum on short boxes by combining:
1. **Full Primitive Box & Exact Multiplicity 2 (`primBox3`, `card_primBox3_ortho_pair_eq_two`)**:
   Enlarging `U subset primBox3 B` preserves both the bilinear sum and `sum ||c a||^2`, while
   making the inner pair count `#{a in primBox3 B : a . b1 = 0, a . b2 = 0}` identically equal to `2`
   whenever `b1 x b2 != 0` and `vec3InfNorm (b1 x b2) <= B * gcd3 (b1 x b2)`.
2. **Exact Band Mobius Inversion (`bandMobiusWeight`, `sum_bandMobiusWeight_dvd_eq_ite`)**:
   For `D1 < m <= D2`, `sum_{q in (D1, D2], q | m} bandMobiusWeight D1 D2 q = 1`, expressing the
   band sum `D1 < gcd3 (b1 x b2) <= D2` on any non-collinear pair `(C1, C2)` as a weighted sum over
   `q in (D1, D2]` of `T_q(C1, C2; f)` minus a `gcd3 (b1 x b2) > D2` tail.
3. **Short-Box Translation Invariance (`congClassExcess3_translate`)**:
   Translating a short box `C` by `-v0` preserves `||trigPoly3 C f alpha||` and `congClassExcess3 q C f`,
   allowing the 3D Large Sieve to use the short-box width `h` in place of the global radius `G`.
4. **Sharp Lower-Cutoff `1/q^2` Dispersion Bound (`sum_weighted_excess_band_le`, `norm_sum_bandMobius_cross3_le`)**:
   Sums `phi(q) * sqrt(excess_q(C1) * excess_q(C2))` over `q in (D1, D2]` without losing `Q/q`
   on small moduli, yielding `O(D2^4 + h^3 / (Q0 * D1) + h^3 / D1^2)` times `L2(C)` plus small-modulus
   discrepancy `O(Q0^5 * Delta^2 / D1)`.
-/

namespace HeathBrown2001

open scoped Classical

noncomputable section

/-! ## Section 1: Full Primitive Box `primBox3 B` and Exact Multiplicity 2 -/

/-- The full box of all primitive integer vectors in `[-B, B]^3`. -/
def primBox3 (B : ℕ) : Finset Vec3Z :=
  let I := Finset.Icc (-(B : ℤ)) (B : ℤ)
  (((I ×ˢ I) ×ˢ I).image fun t => (t.1.1, t.1.2, t.2)).filter isPrimitive3

lemma mem_primBox3_iff {B : ℕ} {a : Vec3Z} :
    a ∈ primBox3 B ↔ vec3InfNorm a ≤ B ∧ isPrimitive3 a := by
  unfold primBox3 vec3InfNorm
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  have h1d : ∀ x : ℤ, x.natAbs ≤ B ↔ -(B : ℤ) ≤ x ∧ x ≤ (B : ℤ) := fun x => by omega
  constructor
  · rintro ⟨⟨⟨⟨x, y⟩, z⟩, ⟨⟨hx, hy⟩, hz⟩, rfl⟩, hprim⟩
    exact ⟨max_le ((h1d x).mpr hx) (max_le ((h1d y).mpr hy) ((h1d z).mpr hz)), hprim⟩
  · rintro ⟨hinf, hprim⟩
    have hx := (h1d a.1).mp (le_trans (le_max_left _ _) hinf)
    have hy := (h1d a.2.1).mp (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hinf)
    have hz := (h1d a.2.2).mp (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hinf)
    exact ⟨⟨((a.1, a.2.1), a.2.2), ⟨⟨hx, hy⟩, hz⟩, rfl⟩, hprim⟩

/-- For non-collinear `b1, b2` with `vec3InfNorm (b1 x b2) <= B * gcd3 (b1 x b2)`,
    the number of primitive `a in [-B, B]^3` orthogonal to both `b1` and `b2` is exactly `2`. -/
theorem card_primBox3_ortho_pair_eq_two {B : ℕ} {b1 b2 : Vec3Z}
    (hcross : cross3 b1 b2 ≠ (0, 0, 0))
    (hinf : vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2)) :
    ((primBox3 B).filter (fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0)).card = 2 := by
  set v : Vec3Z := cross3 b1 b2
  set d : ℕ := gcd3 v
  have hd_pos : 0 < d := gcd3_pos_of_ne_zero hcross
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
  have hd1 : (d : ℤ) ∣ v.1 := by
    have : d ∣ v.1.natAbs := Nat.gcd_dvd_left _ _
    exact Int.natCast_dvd.mpr this
  have hd2 : (d : ℤ) ∣ v.2.1 := by
    have : d ∣ v.2.1.natAbs := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    exact Int.natCast_dvd.mpr this
  have hd3 : (d : ℤ) ∣ v.2.2 := by
    have : d ∣ v.2.2.natAbs := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    exact Int.natCast_dvd.mpr this
  obtain ⟨w1, hw1⟩ := hd1
  obtain ⟨w2, hw2⟩ := hd2
  obtain ⟨w3, hw3⟩ := hd3
  let w : Vec3Z := (w1, w2, w3)
  let nw : Vec3Z := (-w1, -w2, -w3)
  have hw_prim : isPrimitive3 w := by
    unfold isPrimitive3
    dsimp only [w]
    have hmul : d * Nat.gcd w1.natAbs (Nat.gcd w2.natAbs w3.natAbs) = d := by
      have h1 : v.1.natAbs = d * w1.natAbs := by rw [hw1, Int.natAbs_mul, Int.natAbs_natCast]
      have h2 : v.2.1.natAbs = d * w2.natAbs := by rw [hw2, Int.natAbs_mul, Int.natAbs_natCast]
      have h3 : v.2.2.natAbs = d * w3.natAbs := by rw [hw3, Int.natAbs_mul, Int.natAbs_natCast]
      calc d * Nat.gcd w1.natAbs (Nat.gcd w2.natAbs w3.natAbs)
          = Nat.gcd (d * w1.natAbs) (d * Nat.gcd w2.natAbs w3.natAbs) := (Nat.gcd_mul_left _ _ _).symm
        _ = Nat.gcd (d * w1.natAbs) (Nat.gcd (d * w2.natAbs) (d * w3.natAbs)) := by
            rw [← Nat.gcd_mul_left]
        _ = Nat.gcd v.1.natAbs (Nat.gcd v.2.1.natAbs v.2.2.natAbs) := by rw [← h1, ← h2, ← h3]
        _ = d := rfl
    have hmul' : d * Nat.gcd w1.natAbs (Nat.gcd w2.natAbs w3.natAbs) = d * 1 := by
      rw [hmul, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul'
  have hnw_prim : isPrimitive3 nw := by
    unfold isPrimitive3 at hw_prim ⊢
    simpa [nw, Int.natAbs_neg] using hw_prim
  have hw_box : vec3InfNorm w ≤ B := by
    have h1 : d * w1.natAbs ≤ B * d := by
      have : v.1.natAbs ≤ B * d := le_trans (le_max_left _ _) hinf
      rwa [hw1, Int.natAbs_mul, Int.natAbs_natCast] at this
    have h2 : d * w2.natAbs ≤ B * d := by
      have : v.2.1.natAbs ≤ B * d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hinf
      rwa [hw2, Int.natAbs_mul, Int.natAbs_natCast] at this
    have h3 : d * w3.natAbs ≤ B * d := by
      have : v.2.2.natAbs ≤ B * d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hinf
      rwa [hw3, Int.natAbs_mul, Int.natAbs_natCast] at this
    have hw1_le : w1.natAbs ≤ B := Nat.le_of_mul_le_mul_right (by rwa [mul_comm] at h1) hd_pos
    have hw2_le : w2.natAbs ≤ B := Nat.le_of_mul_le_mul_right (by rwa [mul_comm] at h2) hd_pos
    have hw3_le : w3.natAbs ≤ B := Nat.le_of_mul_le_mul_right (by rwa [mul_comm] at h3) hd_pos
    exact max_le hw1_le (max_le hw2_le hw3_le)
  have hnw_box : vec3InfNorm nw ≤ B := by
    unfold vec3InfNorm at hw_box ⊢
    simpa [nw, Int.natAbs_neg] using hw_box
  have hw_dot1 : dot3 w b1 = 0 := by
    have hv_dot : dot3 v b1 = 0 := by unfold v dot3 cross3; ring
    have hmul : (d : ℤ) * dot3 w b1 = dot3 v b1 := by
      unfold dot3; dsimp only [w]; rw [hw1, hw2, hw3]; ring
    rw [hv_dot] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hdZ.ne'
  have hw_dot2 : dot3 w b2 = 0 := by
    have hv_dot : dot3 v b2 = 0 := by unfold v dot3 cross3; ring
    have hmul : (d : ℤ) * dot3 w b2 = dot3 v b2 := by
      unfold dot3; dsimp only [w]; rw [hw1, hw2, hw3]; ring
    rw [hv_dot] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hdZ.ne'
  have hnw_dot1 : dot3 nw b1 = 0 := by
    have : dot3 nw b1 = -dot3 w b1 := by unfold dot3; dsimp only [w, nw]; ring
    rw [this, hw_dot1, neg_zero]
  have hnw_dot2 : dot3 nw b2 = 0 := by
    have : dot3 nw b2 = -dot3 w b2 := by unfold dot3; dsimp only [w, nw]; ring
    rw [this, hw_dot2, neg_zero]
  have hw_ne_nw : w ≠ nw := by
    intro heq
    have h1 : w1 = -w1 := congrArg Prod.fst heq
    have h2 : w2 = -w2 := congrArg (fun p => p.2.1) heq
    have h3 : w3 = -w3 := congrArg (fun p => p.2.2) heq
    have hw10 : w1 = 0 := by omega
    have hw20 : w2 = 0 := by omega
    have hw30 : w3 = 0 := by omega
    unfold isPrimitive3 at hw_prim
    simp [w, hw10, hw20, hw30] at hw_prim
  have hset_eq : (primBox3 B).filter (fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0) = {w, nw} := by
    ext a
    simp only [Finset.mem_filter, mem_primBox3_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, ha_prim⟩, ha1, ha2⟩
      have hca : cross3 a v = (0, 0, 0) := by
        dsimp only [v]
        unfold cross3
        unfold dot3 at ha1 ha2
        refine Prod.ext (by linear_combination b1.1 * ha2 - b2.1 * ha1)
          (Prod.ext (by linear_combination b1.2.1 * ha2 - b2.2.1 * ha1)
            (by linear_combination b1.2.2 * ha2 - b2.2.2 * ha1))
      have hcw : cross3 a w = (0, 0, 0) := by
        have h1 : (d : ℤ) * (cross3 a w).1 = (cross3 a v).1 := by
          unfold cross3; dsimp only [w]; rw [hw2, hw3]; ring
        have h2 : (d : ℤ) * (cross3 a w).2.1 = (cross3 a v).2.1 := by
          unfold cross3; dsimp only [w]; rw [hw1, hw3]; ring
        have h3 : (d : ℤ) * (cross3 a w).2.2 = (cross3 a v).2.2 := by
          unfold cross3; dsimp only [w]; rw [hw1, hw2]; ring
        rw [hca] at h1 h2 h3
        exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hdZ.ne')
          (Prod.ext ((mul_eq_zero.mp h2).resolve_left hdZ.ne')
            ((mul_eq_zero.mp h3).resolve_left hdZ.ne'))
      rcases primitive_eq_or_neg_of_cross3_zero ha_prim hw_prim hcw with rfl | hneg
      · left; rfl
      · right
        rcases a with ⟨a1, a2, a3⟩
        simp only [w, nw, Prod.mk.injEq] at hneg ⊢
        omega
    · rintro (rfl | rfl)
      · exact ⟨⟨hw_box, hw_prim⟩, hw_dot1, hw_dot2⟩
      · exact ⟨⟨hnw_box, hnw_prim⟩, hnw_dot1, hnw_dot2⟩
  rw [hset_eq, Finset.card_pair hw_ne_nw]

/-- Enlarging `U subset primBox3 B` by zero-extending `c` preserves both the bilinear sum
    and `sum_{a} ||c a||^2`. -/
lemma typeII_enlarge_to_primBox3 {B : ℕ} (U V : Finset Vec3Z)
    (hU_sub : U ⊆ primBox3 B) (c f : Vec3Z → ℂ) :
    (∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0), f b) =
      (∑ a ∈ primBox3 B, (if a ∈ U then c a else 0) * ∑ b ∈ V.filter (fun b => dot3 a b = 0), f b) ∧
    (∑ a ∈ U, ‖c a‖ ^ 2) =
      (∑ a ∈ primBox3 B, ‖if a ∈ U then c a else 0‖ ^ 2) := by
  constructor
  · rw [← Finset.sum_subset hU_sub]
    · refine Finset.sum_congr rfl fun a ha => by simp [ha]
    · intro a _ haU; simp [haU]
  · rw [← Finset.sum_subset hU_sub]
    · refine Finset.sum_congr rfl fun a ha => by simp [ha]
    · intro a _ haU; simp [haU]

/-! ## Section 2: Exact Band Mobius Inversion (`D1 < gcd3(b1 x b2) <= D2`) -/

/-- The band Mobius weight `w_{D1, D2}(q) = sum_{D in (D1, D2], D | q} mu(q / D)`. -/
def bandMobiusWeight (D1 D2 q : ℕ) : ℤ :=
  ∑ D ∈ (Finset.Ioc D1 D2).filter (fun D => D ∣ q), (ArithmeticFunction.moebius (q / D) : ℤ)

lemma bandMobiusWeight_eq_zero_of_le {D1 D2 q : ℕ} (hq : q ≤ D1) :
    bandMobiusWeight D1 D2 q = 0 := by
  unfold bandMobiusWeight
  refine Finset.sum_eq_zero fun D hD => ?_
  have hD' := Finset.mem_filter.mp hD
  have hD_gt : D1 < D := (Finset.mem_Ioc.mp hD'.1).1
  by_cases hq0 : q = 0
  · subst hq0; simp
  · have hD_le : D ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hD'.2
    omega

lemma abs_bandMobiusWeight_le_card_divisors (D1 D2 q : ℕ) :
    |bandMobiusWeight D1 D2 q| ≤ (q.divisors.card : ℤ) := by
  by_cases hq0 : q = 0
  · subst hq0
    unfold bandMobiusWeight
    have h0 : ∑ D ∈ (Finset.Ioc D1 D2).filter (fun D => D ∣ 0), (ArithmeticFunction.moebius (0 / D) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun D _ => ?_
      simp
    rw [h0, abs_zero]; positivity
  · unfold bandMobiusWeight
    calc |∑ D ∈ (Finset.Ioc D1 D2).filter (fun D => D ∣ q), (ArithmeticFunction.moebius (q / D) : ℤ)|
        ≤ ∑ D ∈ (Finset.Ioc D1 D2).filter (fun D => D ∣ q), |(ArithmeticFunction.moebius (q / D) : ℤ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _D ∈ (Finset.Ioc D1 D2).filter (fun D => D ∣ q), (1 : ℤ) := by
          refine Finset.sum_le_sum fun D _ => ?_
          by_cases hs : Squarefree (q / D)
          · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]
            simp
          · simp [ArithmeticFunction.moebius, hs]
      _ = (((Finset.Ioc D1 D2).filter (fun D => D ∣ q)).card : ℤ) := by simp
      _ ≤ (q.divisors.card : ℤ) := by
          exact_mod_cast Finset.card_le_card (fun D hD =>
            Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hD).2, hq0⟩)

/-- Exact band indicator via `bandMobiusWeight`:
    for any `1 <= m <= D2`, `sum_{q in (D1, D2], q | m} bandMobiusWeight D1 D2 q = 1_{D1 < m}`. -/
theorem sum_bandMobiusWeight_dvd_eq_ite {D1 D2 m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ D2) :
    (∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => q ∣ m), bandMobiusWeight D1 D2 q) =
      if D1 < m then 1 else 0 := by
  have hm_ne : m ≠ 0 := by omega
  unfold bandMobiusWeight
  -- Swap sums over `q in (D1, D2], q | m` and `D in (D1, D2], D | q`.
  have hswap :
      (∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => q ∣ m),
        ∑ D ∈ (Finset.Ioc D1 D2).filter (fun D => D ∣ q), (ArithmeticFunction.moebius (q / D) : ℤ)) =
      ∑ D ∈ (Finset.Ioc D1 D2).filter (fun D => D ∣ m),
        ∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => q ∣ m ∧ D ∣ q), (ArithmeticFunction.moebius (q / D) : ℤ) := by
    have h1 : ∀ q ∈ (Finset.Ioc D1 D2).filter (fun q => q ∣ m),
        (∑ D ∈ (Finset.Ioc D1 D2).filter (fun D => D ∣ q), (ArithmeticFunction.moebius (q / D) : ℤ)) =
        ∑ D ∈ (Finset.Ioc D1 D2).filter (fun D => D ∣ m),
          if D ∣ q then (ArithmeticFunction.moebius (q / D) : ℤ) else 0 := by
      intro q hq
      have hqm : q ∣ m := (Finset.mem_filter.mp hq).2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext D
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, dvd_trans h2 hqm⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext q; simp only [Finset.mem_filter]; tauto
  rw [hswap]
  -- For each `D in (D1, D2]` with `D | m`, the inner sum over `q = D * k` with `k | (m / D)` is `1_{D = m}`.
  have hinner : ∀ D ∈ (Finset.Ioc D1 D2).filter (fun D => D ∣ m),
      (∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => q ∣ m ∧ D ∣ q), (ArithmeticFunction.moebius (q / D) : ℤ)) =
      if D = m then 1 else 0 := by
    intro D hD
    have hD_ioc := (Finset.mem_filter.mp hD).1
    have hD_gt : D1 < D := (Finset.mem_Ioc.mp hD_ioc).1
    have hDm : D ∣ m := (Finset.mem_filter.mp hD).2
    have hD_pos : 0 < D := by omega
    have hbij :
        (∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => q ∣ m ∧ D ∣ q), (ArithmeticFunction.moebius (q / D) : ℤ)) =
        ∑ k ∈ (m / D).divisors, (ArithmeticFunction.moebius k : ℤ) := by
      refine Finset.sum_bij (fun q _ => q / D) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro q hq
        have hq' := Finset.mem_filter.mp hq
        have hqm := hq'.2.1
        have hDq := hq'.2.2
        have hdiv : q / D ∣ m / D := by
          obtain ⟨r, hr⟩ := hqm
          obtain ⟨s, hs⟩ := hDq
          have hs_eq : q / D = s := by rw [hs, Nat.mul_div_cancel_left _ hD_pos]
          rw [hs_eq]
          refine ⟨r, ?_⟩
          have : m = D * (s * r) := by rw [hr, hs]; ring
          rw [this, Nat.mul_div_cancel_left _ hD_pos]
        exact Nat.mem_divisors.mpr ⟨hdiv, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hDm) hD_pos)⟩
      · intro q1 hq1 q2 hq2 heq
        have h1 := (Finset.mem_filter.mp hq1).2.2
        have h2 := (Finset.mem_filter.mp hq2).2.2
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
      · intro k hk
        have hkd := (Nat.mem_divisors.mp hk).1
        have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkd (Nat.div_pos (Nat.le_of_dvd (by omega) hDm) hD_pos)
        refine ⟨D * k, ?_, Nat.mul_div_cancel_left k hD_pos⟩
        rw [Finset.mem_filter, Finset.mem_Ioc]
        have hDkm : D * k ∣ m := by
          obtain ⟨r, hr⟩ := hkd
          refine ⟨r, ?_⟩
          have := Nat.mul_div_cancel' hDm
          rw [hr] at this
          linarith
        have hDk_le : D * k ≤ D2 := le_trans (Nat.le_of_dvd (by omega) hDkm) hm2
        have hDk_gt : D1 < D * k := lt_of_lt_of_le hD_gt (Nat.le_mul_of_pos_right D hk_pos)
        exact ⟨⟨hDk_gt, hDk_le⟩, hDkm, dvd_mul_right D k⟩
    rw [hbij]
    have hmob : (∑ k ∈ (m / D).divisors, (ArithmeticFunction.moebius k : ℤ)) =
        if m / D = 1 then 1 else 0 := by
      have hne : m / D ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hDm) hD_pos)
      by_cases h1 : m / D = 1
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        have hzeta := congrArg (fun f : ArithmeticFunction ℤ => f (m / D)) ArithmeticFunction.moebius_mul_coe_zeta
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, h1, ↓reduceIte,
          ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply] at hzeta
        have hterm : ∀ x ∈ (m / D).divisorsAntidiagonal,
            (ArithmeticFunction.moebius x.1 : ℤ) * ((if x.2 = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) =
              (ArithmeticFunction.moebius x.1 : ℤ) := by
          intro x hx
          have hx2 : x.2 ≠ 0 := by
            intro h0
            have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
            rw [h0, mul_zero] at hmul
            exact hne hmul.symm
          simp [hx2]
        rw [Finset.sum_congr rfl hterm] at hzeta
        rw [Nat.sum_divisorsAntidiagonal (f := fun x _ => (ArithmeticFunction.moebius x : ℤ))] at hzeta
        exact hzeta
    rw [hmob]
    have hiff : m / D = 1 ↔ D = m := by
      constructor
      · intro h1
        have := Nat.mul_div_cancel' hDm
        rw [h1, mul_one] at this; exact this
      · rintro rfl; exact Nat.div_self (by omega)
    simp only [hiff]
  rw [Finset.sum_congr rfl hinner]
  by_cases hlt : D1 < m
  · simp only [hlt, ↓reduceIte]
    have hm_mem : m ∈ (Finset.Ioc D1 D2).filter (fun D => D ∣ m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, hm2⟩, dvd_refl m⟩
    rw [Finset.sum_eq_single m]
    · simp
    · intro D _ hne; simp [hne]
    · intro hnot; exact absurd hm_mem hnot
  · simp only [hlt, ↓reduceIte]
    refine Finset.sum_eq_zero fun D hD => ?_
    have hne : D ≠ m := by
      rintro rfl
      exact hlt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hD).1).1
    simp [hne]

/-- Divisor-squared upper bound on the Mobius band sum for any `m >= 1` (used for the `m > D2` tail). -/
lemma abs_sum_bandMobiusWeight_dvd_le (D1 D2 : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    |∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => q ∣ m), bandMobiusWeight D1 D2 q| ≤
      ((m.divisors.card : ℤ) ^ 2) := by
  have hm_ne : m ≠ 0 := by omega
  calc |∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => q ∣ m), bandMobiusWeight D1 D2 q|
      ≤ ∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => q ∣ m), |bandMobiusWeight D1 D2 q| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => q ∣ m), (q.divisors.card : ℤ) :=
        Finset.sum_le_sum fun q _ => abs_bandMobiusWeight_le_card_divisors D1 D2 q
    _ ≤ ∑ _q ∈ (Finset.Ioc D1 D2).filter (fun q => q ∣ m), (m.divisors.card : ℤ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqm := (Finset.mem_filter.mp hq).2
        have hsub : q.divisors ⊆ m.divisors := fun d hd =>
          Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 hqm, hm_ne⟩
        exact_mod_cast Finset.card_le_card hsub
    _ = (((Finset.Ioc D1 D2).filter (fun q => q ∣ m)).card : ℤ) * (m.divisors.card : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m.divisors.card : ℤ) * (m.divisors.card : ℤ) := by
        have hsub : (Finset.Ioc D1 D2).filter (fun q => q ∣ m) ⊆ m.divisors := fun q hq =>
          Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2, hm_ne⟩
        have hle : (((Finset.Ioc D1 D2).filter (fun q => q ∣ m)).card : ℤ) ≤ (m.divisors.card : ℤ) := by
          exact_mod_cast Finset.card_le_card hsub
        exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
    _ = (m.divisors.card : ℤ) ^ 2 := (sq _).symm

/-- Exact band-sum decomposition on any non-collinear pair `(C1, C2)`:
    `sum_{b1 in C1, b2 in C2, D1 < gcd3(b1 x b2) <= D2} f b1 * conj(f b2)`
    equals `sum_{q in (D1, D2]} bandMobiusWeight D1 D2 q * T_q(C1, C2; f)`
    minus the `gcd3(b1 x b2) > D2` tail. -/
theorem sum_cross3_band_eq_mobius_sub_tail {D1 D2 : ℕ}
    (C1 C2 : Finset Vec3Z)
    (hnc : ∀ b1 ∈ C1, ∀ b2 ∈ C2, cross3 b1 b2 ≠ (0, 0, 0))
    (f : Vec3Z → ℂ) :
    (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
        f b1 * starRingEnd ℂ (f b2)) =
      (∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) *
        ∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
          f b1 * starRingEnd ℂ (f b2)) -
      (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => D2 < gcd3 (cross3 b1 b2)),
        f b1 * starRingEnd ℂ (f b2) *
          ((∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => q ∣ gcd3 (cross3 b1 b2)),
              bandMobiusWeight D1 D2 q : ℤ) : ℂ)) := by
  have hdvd_iff : ∀ (q : ℕ) (v : Vec3Z), vec3Dvd (q : ℤ) v ↔ q ∣ gcd3 v := fun q v => by
    unfold vec3Dvd gcd3
    rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff, Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd]
  -- Swap `q` inside `b1, b2` in the Mobius sum.
  have hmob_eq :
      (∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) *
        ∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
          f b1 * starRingEnd ℂ (f b2)) =
      ∑ b1 ∈ C1, ∑ b2 ∈ C2,
        f b1 * starRingEnd ℂ (f b2) *
          ((∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => q ∣ gcd3 (cross3 b1 b2)),
              bandMobiusWeight D1 D2 q : ℤ) : ℂ) := by
    have hstep : ∀ q ∈ Finset.Ioc D1 D2,
        (bandMobiusWeight D1 D2 q : ℂ) *
          (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
            f b1 * starRingEnd ℂ (f b2)) =
        ∑ b1 ∈ C1, ∑ b2 ∈ C2,
          if q ∣ gcd3 (cross3 b1 b2) then
            (f b1 * starRingEnd ℂ (f b2)) * (bandMobiusWeight D1 D2 q : ℂ)
          else 0 := by
      intro q _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b2 _ => ?_
      simp only [hdvd_iff]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum, Int.cast_sum]
  rw [hmob_eq]
  -- Split `b2 in C2` into `gcd3 <= D2` and `gcd3 > D2`.
  have hsplit :
      (∑ b1 ∈ C1, ∑ b2 ∈ C2,
        f b1 * starRingEnd ℂ (f b2) *
          ((∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => q ∣ gcd3 (cross3 b1 b2)),
              bandMobiusWeight D1 D2 q : ℤ) : ℂ)) =
      (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => D1 < gcd3 (cross3 b1 b2) ∧ gcd3 (cross3 b1 b2) ≤ D2),
        f b1 * starRingEnd ℂ (f b2)) +
      (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => D2 < gcd3 (cross3 b1 b2)),
        f b1 * starRingEnd ℂ (f b2) *
          ((∑ q ∈ (Finset.Ioc D1 D2).filter (fun q => q ∣ gcd3 (cross3 b1 b2)),
              bandMobiusWeight D1 D2 q : ℤ) : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b1 hb1 => ?_
    rw [← Finset.sum_filter_add_sum_filter_not C2 (fun b2 => gcd3 (cross3 b1 b2) ≤ D2)]
    congr 1
    · rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b2 hb2 => ?_
      by_cases hle : gcd3 (cross3 b1 b2) ≤ D2
      · have hm1 : 1 ≤ gcd3 (cross3 b1 b2) := gcd3_pos_of_ne_zero (hnc b1 hb1 b2 hb2)
        rw [sum_bandMobiusWeight_dvd_eq_ite hm1 hle]
        by_cases hgt : D1 < gcd3 (cross3 b1 b2)
        · simp [hle, hgt]
        · simp [hle, hgt]
      · simp [hle]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext b2; simp only [Finset.mem_filter, not_le]
  rw [hsplit]; ring

/-! ## Section 3: Short-Box Translation Invariance of `trigPoly3` and `congClassExcess3` -/

/-- Translating a set `C` by `-v0` preserves the modulus of `trigPoly3 C f alpha`. -/
lemma norm_trigPoly3_translate (C : Finset Vec3Z) (f : Vec3Z → ℂ) (v0 : Vec3Z)
    (α : ℝ × ℝ × ℝ) :
    ‖trigPoly3 C f α‖ =
      ‖trigPoly3 (C.image fun b => (b.1 - v0.1, b.2.1 - v0.2.1, b.2.2 - v0.2.2))
        (fun u => f (u.1 + v0.1, u.2.1 + v0.2.1, u.2.2 + v0.2.2)) α‖ := by
  let tr : Vec3Z → Vec3Z := fun b => (b.1 - v0.1, b.2.1 - v0.2.1, b.2.2 - v0.2.2)
  have htr_inj : Function.Injective tr := by
    intro a b hab
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    simp only [tr, Prod.mk.injEq] at hab ⊢
    exact ⟨by omega, by omega, by omega⟩
  have hshift :
      trigPoly3 C f α =
        eChar (α.1 * (v0.1 : ℝ) + α.2.1 * (v0.2.1 : ℝ) + α.2.2 * (v0.2.2 : ℝ)) *
          trigPoly3 (C.image tr) (fun u => f (u.1 + v0.1, u.2.1 + v0.2.1, u.2.2 + v0.2.2)) α := by
    unfold trigPoly3
    rw [Finset.sum_image (fun a _ b _ h => htr_inj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hback : (b.1 - v0.1 + v0.1, b.2.1 - v0.2.1 + v0.2.1, b.2.2 - v0.2.2 + v0.2.2) = b := by
      rcases b with ⟨x, y, z⟩; simp
    dsimp only [tr]
    rw [hback]
    have hexp : α.1 * (b.1 : ℝ) + α.2.1 * (b.2.1 : ℝ) + α.2.2 * (b.2.2 : ℝ) =
        (α.1 * (v0.1 : ℝ) + α.2.1 * (v0.2.1 : ℝ) + α.2.2 * (v0.2.2 : ℝ)) +
        (α.1 * ((b.1 - v0.1 : ℤ) : ℝ) + α.2.1 * ((b.2.1 - v0.2.1 : ℤ) : ℝ) +
         α.2.2 * ((b.2.2 - v0.2.2 : ℤ) : ℝ)) := by
      push_cast; ring
    rw [hexp, eChar_add]; ring
  rw [hshift, norm_mul, norm_eChar, one_mul]

/-- Translating `C` by `-v0` preserves `congClassExcess3 q C f` identically. -/
theorem congClassExcess3_translate {q : ℕ} (hq : 1 ≤ q) (C : Finset Vec3Z) (f : Vec3Z → ℂ)
    (v0 : Vec3Z) :
    congClassExcess3 q C f =
      congClassExcess3 q (C.image fun b => (b.1 - v0.1, b.2.1 - v0.2.1, b.2.2 - v0.2.2))
        (fun u => f (u.1 + v0.1, u.2.1 + v0.2.1, u.2.2 + v0.2.2)) := by
  have h1 := sum_nonzero_cube_trigPoly3_eq hq C f
  have h2 := sum_nonzero_cube_trigPoly3_eq hq
    (C.image fun b => (b.1 - v0.1, b.2.1 - v0.2.1, b.2.2 - v0.2.2))
    (fun u => f (u.1 + v0.1, u.2.1 + v0.2.1, u.2.2 + v0.2.2))
  have heq :
      (∑ a ∈ (Finset.range q ×ˢ (Finset.range q ×ˢ Finset.range q)).filter (fun a => a ≠ (0, 0, 0)),
        ‖trigPoly3 C f ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ))‖ ^ 2) =
      (∑ a ∈ (Finset.range q ×ˢ (Finset.range q ×ˢ Finset.range q)).filter (fun a => a ≠ (0, 0, 0)),
        ‖trigPoly3 (C.image fun b => (b.1 - v0.1, b.2.1 - v0.2.1, b.2.2 - v0.2.2))
          (fun u => f (u.1 + v0.1, u.2.1 + v0.2.1, u.2.2 + v0.2.2))
          ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ))‖ ^ 2) :=
    Finset.sum_congr rfl fun a _ => by rw [norm_trigPoly3_translate C f v0]
  rw [h1, h2] at heq
  have hq3_ne : ((q : ℝ) ^ 3) ≠ 0 := by positivity
  exact mul_left_cancel₀ hq3_ne heq

/-- Translating `C` by `-v0` preserves `sum_{b in C} ||f b||^2`. -/
lemma sum_norm_sq_translate (C : Finset Vec3Z) (f : Vec3Z → ℂ) (v0 : Vec3Z) :
    (∑ u ∈ C.image (fun b => (b.1 - v0.1, b.2.1 - v0.2.1, b.2.2 - v0.2.2)),
      ‖f (u.1 + v0.1, u.2.1 + v0.2.1, u.2.2 + v0.2.2)‖ ^ 2) =
    ∑ b ∈ C, ‖f b‖ ^ 2 := by
  let tr : Vec3Z → Vec3Z := fun b => (b.1 - v0.1, b.2.1 - v0.2.1, b.2.2 - v0.2.2)
  have htr_inj : Function.Injective tr := by
    intro a b hab
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    simp only [tr, Prod.mk.injEq] at hab ⊢
    exact ⟨by omega, by omega, by omega⟩
  rw [Finset.sum_image (fun a _ b _ h => htr_inj h)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hback : (b.1 - v0.1 + v0.1, b.2.1 - v0.2.1 + v0.2.1, b.2.2 - v0.2.2 + v0.2.2) = b := by
    rcases b with ⟨x, y, z⟩; simp
  dsimp only [tr]; rw [hback]

/-! ## Section 4: Sharp Lower-Cutoff `1/q^2` Dispersion Bound on `q in (D1, D2]` -/

/-- Elementary telescoping tail bound: for `1 <= M`, `sum_{m in [M, N]} 1 / m^2 <= 2 / M`. -/
lemma sum_inv_sq_Icc_le {M N : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Icc M N, (1 : ℝ) / ((m : ℝ) ^ 2)) ≤ 2 / (M : ℝ) := by
  by_cases hMN : N < M
  · have hemp : Finset.Icc M N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · push Not at hMN
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    -- Split off `m = M` (`1/M^2 <= 1/M`) and telescope `m >= M + 1` via `1/m^2 <= 1/(m-1) - 1/m`.
    have hsplit : Finset.Icc M N = insert M (Finset.Icc (M + 1) N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : M ∉ Finset.Icc (M + 1) N := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hfirst : (1 : ℝ) / ((M : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
      have h1 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        nlinarith
      exact one_div_le_one_div_of_le hM_pos h1
    have htail : (∑ m ∈ Finset.Icc (M + 1) N, (1 : ℝ) / ((m : ℝ) ^ 2)) ≤ 1 / (M : ℝ) := by
      have hterm : ∀ m ∈ Finset.Icc (M + 1) N,
          (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
        intro m hm
        have hm2 : 2 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
          have : 1 ≤ m - 1 := by omega
          exact_mod_cast this
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast] at hm1_pos ⊢
        rw [div_sub_div _ _ hm1_pos.ne' hm_pos.ne']
        have hnum : 1 * (m : ℝ) - ((m : ℝ) - 1) * 1 = 1 := by ring
        rw [hnum]
        apply one_div_le_one_div_of_le (mul_pos hm1_pos hm_pos)
        nlinarith
      have htele : ∀ k : ℕ,
          (∑ j ∈ Finset.range k, (1 / ((M + j : ℕ) : ℝ) - 1 / ((M + j + 1 : ℕ) : ℝ))) =
            1 / (M : ℝ) - 1 / ((M + k : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ih]
          have h1 : M + (k + 1) = M + k + 1 := by omega
          rw [h1]; ring
      have hidx : (∑ m ∈ Finset.Icc (M + 1) N, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) =
          ∑ j ∈ Finset.range (N - M), (1 / ((M + j : ℕ) : ℝ) - 1 / ((M + j + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun m _ => m - (M + 1)) ?_ ?_ ?_ ?_
        · intro m hm
          have := Finset.mem_Icc.mp hm
          exact Finset.mem_range.mpr (by omega)
        · intro m1 hm1 m2 hm2 heq
          have := Finset.mem_Icc.mp hm1
          have := Finset.mem_Icc.mp hm2
          omega
        · intro j hj
          have := Finset.mem_range.mp hj
          refine ⟨M + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          have := Finset.mem_Icc.mp hm
          have h1 : M + (m - (M + 1)) = m - 1 := by omega
          have h2 : m - 1 + 1 = m := by omega
          rw [h1, h2]
      calc (∑ m ∈ Finset.Icc (M + 1) N, (1 : ℝ) / ((m : ℝ) ^ 2))
          ≤ ∑ m ∈ Finset.Icc (M + 1) N, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 1 / (M : ℝ) - 1 / ((M + (N - M) : ℕ) : ℝ) := by rw [hidx, htele]
        _ ≤ 1 / (M : ℝ) := by
            have : (0 : ℝ) ≤ 1 / ((M + (N - M) : ℕ) : ℝ) := by positivity
            linarith
    have h2 : (1 : ℝ) / (M : ℝ) + 1 / (M : ℝ) = 2 / (M : ℝ) := by ring
    linarith

/-- Dyadic 3D large-sieve tail bound for `1 / d^k` (`k = 1` or `k = 2`) over `d in [Q0 + 1, Q]`. -/
lemma sum_inv_pow_prim_tail_le (I : Finset Vec3Z) (c : Vec3Z → ℂ)
    {H : ℝ} (hH : 0 ≤ H)
    (hI : ∀ n ∈ I, |(n.1 : ℝ)| ≤ H ∧ |(n.2.1 : ℝ)| ≤ H ∧ |(n.2.2 : ℝ)| ≤ H)
    {Q0 Q : ℕ} (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    (∑ d ∈ Finset.Icc (Q0 + 1) Q, (1 / ((d : ℝ) ^ k)) *
        ∑ a ∈ primModTriples d,
          ‖trigPoly3 I c ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2) ≤
      (512 * ((Q : ℝ) ^ (6 - k)) + 8 * (4 * Real.pi * H) ^ 3 / ((Q0 : ℝ) ^ k)) *
        ∑ n ∈ I, ‖c n‖ ^ 2 := by
  let L2 : ℝ := ∑ n ∈ I, ‖c n‖ ^ 2
  have hL2 : 0 ≤ L2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let g : ℕ → ℝ := fun d => (1 / ((d : ℝ) ^ k)) *
    ∑ a ∈ primModTriples d,
      ‖trigPoly3 I c ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2
  have hg_nn : ∀ d, 0 ≤ g d := fun d =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let J : Finset ℕ := (Finset.range (Q + 1)).filter (fun j => 2 ^ j * Q0 < Q)
  let block : ℕ → Finset ℕ := fun j => Finset.Icc (2 ^ j * Q0 + 1) (min (2 ^ (j + 1) * Q0) Q)
  have hcover : Finset.Icc (Q0 + 1) Q ⊆ J.biUnion block := by
    intro d hd
    have hd' := Finset.mem_Icc.mp hd
    have hd_gt : Q0 < d := by omega
    -- Choose `j = Nat.log 2 ((d - 1) / Q0)`.
    let qd : ℕ := (d - 1) / Q0
    have hqd_pos : 1 ≤ qd := Nat.div_pos (by omega) (by omega)
    let j : ℕ := Nat.log 2 qd
    have hj_lo : 2 ^ j ≤ qd := Nat.pow_log_le_self 2 (by omega)
    have hj_hi : qd < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) qd
    have hlo : 2 ^ j * Q0 < d := by
      have h1 : 2 ^ j * Q0 ≤ qd * Q0 := Nat.mul_le_mul_right Q0 hj_lo
      have h2 : qd * Q0 ≤ d - 1 := Nat.div_mul_le_self (d - 1) Q0
      omega
    have hhi : d ≤ 2 ^ (j + 1) * Q0 := by
      have h1 : qd + 1 ≤ 2 ^ (j + 1) := hj_hi
      have h2 : d - 1 < (qd + 1) * Q0 := by
        have hdiv : Q0 * qd + (d - 1) % Q0 = d - 1 := Nat.div_add_mod (d - 1) Q0
        have hmod := Nat.mod_lt (d - 1) (show 0 < Q0 by omega)
        nlinarith
      have h3 : (qd + 1) * Q0 ≤ 2 ^ (j + 1) * Q0 := Nat.mul_le_mul_right Q0 h1
      omega
    have hj_ltQ : 2 ^ j * Q0 < Q := lt_of_lt_of_le hlo hd'.2
    have hj_range : j < Q + 1 := by
      have h2j : j < 2 ^ j := Nat.lt_two_pow_self
      have h2jQ : 2 ^ j ≤ 2 ^ j * Q0 := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_range, hj_ltQ⟩,
      Finset.mem_Icc.mpr ⟨by omega, le_min hhi hd'.2⟩⟩
  have hbiU_le : ∑ d ∈ J.biUnion block, g d ≤ ∑ j ∈ J, ∑ d ∈ block j, g d := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion : ∑ d ∈ block a ∪ s.biUnion block, g d ≤
          (∑ d ∈ block a, g d) + ∑ d ∈ s.biUnion block, g d := by
        have h := Finset.sum_union_inter (s₁ := block a) (s₂ := s.biUnion block) (f := g)
        have hinter : 0 ≤ ∑ d ∈ block a ∩ s.biUnion block, g d :=
          Finset.sum_nonneg fun d _ => hg_nn d
        linarith
      linarith
  have hsub_le : ∑ d ∈ Finset.Icc (Q0 + 1) Q, g d ≤ ∑ j ∈ J, ∑ d ∈ block j, g d :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => hg_nn _)).trans hbiU_le
  -- Per-block 3D Large Sieve bound.
  have hblock : ∀ j ∈ J,
      ∑ d ∈ block j, g d ≤
        (256 * (((2 ^ j * Q0 : ℕ) : ℝ) ^ (6 - k)) +
          4 * (4 * Real.pi * H) ^ 3 / (((2 ^ j * Q0 : ℕ) : ℝ) ^ k)) * L2 := by
    intro j hj
    set D : ℕ := 2 ^ j * Q0
    have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)
    have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hupper_pos : 1 ≤ min (2 ^ (j + 1) * Q0) Q := by
      have : 2 ^ j * Q0 ≤ 2 ^ (j + 1) * Q0 :=
        Nat.mul_le_mul_right Q0 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
      have := (Finset.mem_filter.mp hj).2
      omega
    have hstep1 : ∑ d ∈ block j, g d ≤
        (1 / ((D : ℝ) ^ k)) * ∑ d ∈ block j, ∑ a ∈ primModTriples d,
          ‖trigPoly3 I c ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd' := Finset.mem_Icc.mp hd
      have hDd : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show D ≤ d by omega)
      have hpow : (D : ℝ) ^ k ≤ (d : ℝ) ^ k := pow_le_pow_left₀ hDR_pos.le hDd k
      have hinv : (1 : ℝ) / ((d : ℝ) ^ k) ≤ 1 / ((D : ℝ) ^ k) :=
        one_div_le_one_div_of_le (by positivity) hpow
      exact mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hls := large_sieve_3d_primitive_range I c hH hI D (min (2 ^ (j + 1) * Q0) Q) hupper_pos
    have hmin_le : ((min (2 ^ (j + 1) * Q0) Q : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by
      have hnat : min (2 ^ (j + 1) * Q0) Q ≤ 2 * D := by
        have : 2 ^ (j + 1) * Q0 = 2 * D := by dsimp only [D]; rw [pow_succ]; ring
        omega
      exact_mod_cast hnat
    have hls2 :
        (((min (2 ^ (j + 1) * Q0) Q : ℕ) : ℝ) ^ 2 + 4 * Real.pi * H) ^ 3 ≤
          ((2 * (D : ℝ)) ^ 2 + 4 * Real.pi * H) ^ 3 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      have hsq : ((min (2 ^ (j + 1) * Q0) Q : ℕ) : ℝ) ^ 2 ≤ (2 * (D : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hmin_le 2
      linarith
    have hcube : ((2 * (D : ℝ)) ^ 2 + 4 * Real.pi * H) ^ 3 ≤
        4 * (((2 * (D : ℝ)) ^ 2) ^ 3 + (4 * Real.pi * H) ^ 3) :=
      sum_cube_le_four_mul (by positivity) (by positivity)
    have hcomb : (1 / ((D : ℝ) ^ k)) * (4 * (((2 * (D : ℝ)) ^ 2) ^ 3 + (4 * Real.pi * H) ^ 3)) =
        256 * (D : ℝ) ^ (6 - k) + 4 * (4 * Real.pi * H) ^ 3 / ((D : ℝ) ^ k) := by
      have hDk : (D : ℝ) ^ k ≠ 0 := by positivity
      have h6 : k = 1 ∨ k = 2 := by omega
      rcases h6 with rfl | rfl <;> (field_simp [hDk]; ring)
    calc ∑ d ∈ block j, g d
        ≤ (1 / ((D : ℝ) ^ k)) * (((min (2 ^ (j + 1) * Q0) Q : ℕ) : ℝ) ^ 2 + 4 * Real.pi * H) ^ 3 * L2 := by
          rw [mul_assoc]
          exact hstep1.trans (mul_le_mul_of_nonneg_left hls (by positivity))
      _ ≤ (1 / ((D : ℝ) ^ k)) * ((2 * (D : ℝ)) ^ 2 + 4 * Real.pi * H) ^ 3 * L2 := by gcongr
      _ ≤ (1 / ((D : ℝ) ^ k)) * (4 * (((2 * (D : ℝ)) ^ 2) ^ 3 + (4 * Real.pi * H) ^ 3)) * L2 := by gcongr
      _ = (256 * (D : ℝ) ^ (6 - k) + 4 * (4 * Real.pi * H) ^ 3 / ((D : ℝ) ^ k)) * L2 := by rw [hcomb]
  have hsumJ : ∑ j ∈ J, ∑ d ∈ block j, g d ≤
      (256 * (∑ j ∈ J, ((2 ^ j * Q0 : ℕ) : ℝ) ^ (6 - k)) +
        4 * (4 * Real.pi * H) ^ 3 * (∑ j ∈ J, 1 / (((2 ^ j * Q0 : ℕ) : ℝ) ^ k))) * L2 := by
    have h1 := Finset.sum_le_sum hblock
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hdiv : ∑ j ∈ J, 4 * (4 * Real.pi * H) ^ 3 / (((2 ^ j * Q0 : ℕ) : ℝ) ^ k) =
        4 * (4 * Real.pi * H) ^ 3 * ∑ j ∈ J, 1 / (((2 ^ j * Q0 : ℕ) : ℝ) ^ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rwa [hdiv] at h1
  -- Geometric sum 1: `sum_{j in J} (2^j * Q0)^(6 - k) <= 2 * Q^(6 - k)`.
  have hgeom1 : ∑ j ∈ J, ((2 ^ j * Q0 : ℕ) : ℝ) ^ (6 - k) ≤ 2 * (Q : ℝ) ^ (6 - k) := by
    by_cases hJemp : J = ∅
    · rw [hJemp, Finset.sum_empty]; positivity
    · have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJemp
      set jmax : ℕ := J.max' hJne
      have hjmax_lt : 2 ^ jmax * Q0 < Q := (Finset.mem_filter.mp (Finset.max'_mem J hJne)).2
      have hJsub : J ⊆ Finset.range (jmax + 1) := fun j hj =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' J j hj))
      have hle1 : ∑ j ∈ J, ((2 ^ j * Q0 : ℕ) : ℝ) ^ (6 - k) ≤
          ∑ j ∈ Finset.range (jmax + 1), ((2 ^ j * Q0 : ℕ) : ℝ) ^ (6 - k) :=
        Finset.sum_le_sum_of_subset_of_nonneg hJsub (fun _ _ _ => by positivity)
      set r : ℝ := (2 : ℝ) ^ (6 - k)
      have hr2 : (2 : ℝ) ≤ r := by
        dsimp only [r]
        have hk6 : 1 ≤ 6 - k := by omega
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (6 - k) := pow_le_pow_right₀ (by norm_num) hk6
      have hgeom_r : ∀ n : ℕ, ∑ j ∈ Finset.range n, r ^ j ≤ 2 * r ^ (n - 1) := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          cases m with
          | zero => simp
          | succ m' =>
            have h1 : (m' + 1 + 1) - 1 = m' + 1 := by omega
            have h2 : (m' + 1) - 1 = m' := by omega
            rw [h2] at ih
            rw [h1]
            have hstep : 2 * r ^ m' ≤ r ^ (m' + 1) := by
              rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ r by linarith) m']
            linarith
      have hrew : ∑ j ∈ Finset.range (jmax + 1), ((2 ^ j * Q0 : ℕ) : ℝ) ^ (6 - k) =
          ((Q0 : ℝ) ^ (6 - k)) * ∑ j ∈ Finset.range (jmax + 1), r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        rw [mul_pow, ← pow_mul, mul_comm j (6 - k), pow_mul]
        dsimp only [r]; ring
      have hQ0_le : ((Q0 : ℝ) ^ (6 - k)) * r ^ jmax ≤ (Q : ℝ) ^ (6 - k) := by
        have hnat : ((2 ^ jmax * Q0 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hjmax_lt.le
        have hpow : ((2 ^ jmax * Q0 : ℕ) : ℝ) ^ (6 - k) ≤ (Q : ℝ) ^ (6 - k) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hnat (6 - k)
        have heq : ((2 ^ jmax * Q0 : ℕ) : ℝ) ^ (6 - k) = ((Q0 : ℝ) ^ (6 - k)) * r ^ jmax := by
          push_cast
          rw [mul_pow, ← pow_mul, mul_comm jmax (6 - k), pow_mul]
          dsimp only [r]; ring
        linarith
      have hgr := hgeom_r (jmax + 1)
      have hsub1 : (jmax + 1) - 1 = jmax := by omega
      rw [hsub1] at hgr
      calc ∑ j ∈ J, ((2 ^ j * Q0 : ℕ) : ℝ) ^ (6 - k)
          ≤ ((Q0 : ℝ) ^ (6 - k)) * ∑ j ∈ Finset.range (jmax + 1), r ^ j := by rw [← hrew]; exact hle1
        _ ≤ ((Q0 : ℝ) ^ (6 - k)) * (2 * r ^ jmax) := mul_le_mul_of_nonneg_left hgr (by positivity)
        _ = 2 * (((Q0 : ℝ) ^ (6 - k)) * r ^ jmax) := by ring
        _ ≤ 2 * (Q : ℝ) ^ (6 - k) := mul_le_mul_of_nonneg_left hQ0_le (by norm_num)
  -- Geometric sum 2: `sum_{j in J} 1 / (2^j * Q0)^k <= 2 / Q0^k`.
  have hgeom2 : ∑ j ∈ J, (1 : ℝ) / (((2 ^ j * Q0 : ℕ) : ℝ) ^ k) ≤ 2 / ((Q0 : ℝ) ^ k) := by
    have hJsub : J ⊆ Finset.range (Q + 1) := Finset.filter_subset _ _
    have hle1 : ∑ j ∈ J, (1 : ℝ) / (((2 ^ j * Q0 : ℕ) : ℝ) ^ k) ≤
        ∑ j ∈ Finset.range (Q + 1), (1 : ℝ) / (((2 ^ j * Q0 : ℕ) : ℝ) ^ k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hJsub (fun _ _ _ => by positivity)
    have hinv_two : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 : ℝ) / ((2 : ℝ) ^ j) ≤ 2 := by
      intro n
      have hrec : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 : ℝ) / ((2 : ℝ) ^ j) = 2 - 1 / ((2 : ℝ) ^ (m - 1)) ∨ m = 0 := by
        intro m
        induction m with
        | zero => right; rfl
        | succ m ih =>
          left
          cases m with
          | zero => norm_num
          | succ m' =>
            rcases ih with h | h
            · rw [Finset.sum_range_succ, h]
              have h1 : (m' + 1 + 1) - 1 = m' + 1 := by omega
              have h2 : (m' + 1) - 1 = m' := by omega
              rw [h1, h2, pow_succ]
              have hne : (2 : ℝ) ^ m' ≠ 0 := by positivity
              field_simp [hne]; ring
            · omega
      rcases hrec n with h | rfl
      · rw [h]
        have hpos : (0 : ℝ) ≤ (1 : ℝ) / ((2 : ℝ) ^ (n - 1)) := by positivity
        linarith
      · simp
    have hrew : ∑ j ∈ Finset.range (Q + 1), (1 : ℝ) / (((2 ^ j * Q0 : ℕ) : ℝ) ^ k) ≤
        (1 / ((Q0 : ℝ) ^ k)) * ∑ j ∈ Finset.range (Q + 1), (1 : ℝ) / ((2 : ℝ) ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      push_cast
      rw [mul_pow, one_div_mul_one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have h2le : (2 : ℝ) ^ j ≤ ((2 : ℝ) ^ j) ^ k := by
        have hbase : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        calc (2 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 1 := (pow_one _).symm
          _ ≤ ((2 : ℝ) ^ j) ^ k := pow_le_pow_right₀ hbase hk1
      have := mul_le_mul_of_nonneg_right h2le (show (0 : ℝ) ≤ (Q0 : ℝ) ^ k by positivity)
      linarith
    calc ∑ j ∈ J, (1 : ℝ) / (((2 ^ j * Q0 : ℕ) : ℝ) ^ k)
        ≤ (1 / ((Q0 : ℝ) ^ k)) * ∑ j ∈ Finset.range (Q + 1), (1 : ℝ) / ((2 : ℝ) ^ j) := le_trans hle1 hrew
      _ ≤ (1 / ((Q0 : ℝ) ^ k)) * 2 := mul_le_mul_of_nonneg_left (hinv_two (Q + 1)) (by positivity)
      _ = 2 / ((Q0 : ℝ) ^ k) := by ring
  have hcoeff :
      256 * (∑ j ∈ J, ((2 ^ j * Q0 : ℕ) : ℝ) ^ (6 - k)) +
        4 * (4 * Real.pi * H) ^ 3 * (∑ j ∈ J, 1 / (((2 ^ j * Q0 : ℕ) : ℝ) ^ k)) ≤
      512 * (Q : ℝ) ^ (6 - k) + 8 * (4 * Real.pi * H) ^ 3 / ((Q0 : ℝ) ^ k) := by
    have h1 : 256 * (∑ j ∈ J, ((2 ^ j * Q0 : ℕ) : ℝ) ^ (6 - k)) ≤ 512 * (Q : ℝ) ^ (6 - k) := by linarith
    have h2 : 4 * (4 * Real.pi * H) ^ 3 * (∑ j ∈ J, 1 / (((2 ^ j * Q0 : ℕ) : ℝ) ^ k)) ≤
        8 * (4 * Real.pi * H) ^ 3 / ((Q0 : ℝ) ^ k) := by
      have hm := mul_le_mul_of_nonneg_left hgeom2 (by positivity : (0 : ℝ) ≤ 4 * (4 * Real.pi * H) ^ 3)
      calc 4 * (4 * Real.pi * H) ^ 3 * ∑ j ∈ J, 1 / (((2 ^ j * Q0 : ℕ) : ℝ) ^ k)
          ≤ 4 * (4 * Real.pi * H) ^ 3 * (2 / ((Q0 : ℝ) ^ k)) := hm
        _ = 8 * (4 * Real.pi * H) ^ 3 / ((Q0 : ℝ) ^ k) := by ring
    linarith
  exact (hsub_le.trans hsumJ).trans (mul_le_mul_of_nonneg_right hcoeff hL2)

/-- Sharp `q`-weighted excess sum over the band `q in (D1, D2]`:
    `sum_{q in Ioc D1 D2} (q : ℝ) * congClassExcess3 q C f`
    bounded via `d`-divisor swap, `1/m^2` tail (`m > D1/d`), and the 3D Large Sieve on radius `H`. -/
theorem sum_weighted_excess_band_le (C : Finset Vec3Z) (f : Vec3Z → ℂ)
    {H : ℝ} (hH : 0 ≤ H) (v0 : Vec3Z)
    (hC_box : ∀ b ∈ C,
      |(b.1 : ℝ) - (v0.1 : ℝ)| ≤ H ∧
      |(b.2.1 : ℝ) - (v0.2.1 : ℝ)| ≤ H ∧
      |(b.2.2 : ℝ) - (v0.2.2 : ℝ)| ≤ H)
    {Q0 D1 D2 : ℕ} (hQ0 : 1 ≤ Q0) (hD1 : 1 ≤ D1) (hQ0D1 : Q0 ≤ D1) (hD12 : D1 ≤ D2)
    {Delta : ℝ} (hDelta : 0 ≤ Delta)
    (hdisc : ∀ d ∈ Finset.Icc 2 Q0,
      ∀ r1 ∈ Finset.range d, ∀ r2 ∈ Finset.range d, ∀ r3 ∈ Finset.range d,
        ‖∑ b ∈ C.filter (fun b =>
            (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))), f b‖ ≤ Delta) :
    (∑ q ∈ Finset.Ioc D1 D2, (q : ℝ) * congClassExcess3 q C f) ≤
      (2 * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * Delta ^ 2 +
      (2048 * ((D2 : ℝ) ^ 4) +
       16 * (4 * Real.pi * H) ^ 3 / ((Q0 : ℝ) * (D1 : ℝ)) +
       16 * (4 * Real.pi * H) ^ 3 / ((D1 : ℝ) ^ 2)) *
        ∑ b ∈ C, ‖f b‖ ^ 2 := by
  let C' : Finset Vec3Z := C.image fun b => (b.1 - v0.1, b.2.1 - v0.2.1, b.2.2 - v0.2.2)
  let f' : Vec3Z → ℂ := fun u => f (u.1 + v0.1, u.2.1 + v0.2.1, u.2.2 + v0.2.2)
  have hC'_box : ∀ u ∈ C', |(u.1 : ℝ)| ≤ H ∧ |(u.2.1 : ℝ)| ≤ H ∧ |(u.2.2 : ℝ)| ≤ H := by
    intro u hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
    have hb' := hC_box b hb
    simpa [Int.cast_sub] using hb'
  have hL2_eq : (∑ u ∈ C', ‖f' u‖ ^ 2) = ∑ b ∈ C, ‖f b‖ ^ 2 := sum_norm_sq_translate C f v0
  let S : ℕ → ℝ := fun d =>
    ∑ a ∈ primModTriples d,
      ‖trigPoly3 C' f' ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2
  have hS_nn : ∀ d, 0 ≤ S d := fun d => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq_exp : ∀ q ∈ Finset.Ioc D1 D2,
      (q : ℝ) * congClassExcess3 q C f =
        ∑ d ∈ q.divisors.filter (fun d => 2 ≤ d), (1 / ((q : ℝ) ^ 2)) * S d := by
    intro q hq
    have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have hq_ne : (q : ℝ) ≠ 0 := by positivity
    rw [congClassExcess3_translate hq1 C f v0, congClassExcess3_eq_sum_divisors hq1 C' f']
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only [S]
    congr 1
    field_simp [hq_ne]
  rw [Finset.sum_congr rfl hq_exp]
  have hswap :
      (∑ q ∈ Finset.Ioc D1 D2, ∑ d ∈ q.divisors.filter (fun d => 2 ≤ d), (1 / ((q : ℝ) ^ 2)) * S d) =
      ∑ d ∈ Finset.Icc 2 D2,
        (∑ m ∈ Finset.Icc (D1 / d + 1) (D2 / d), (1 / ((m : ℝ) ^ 2))) *
          ((1 / ((d : ℝ) ^ 2)) * S d) := by
    have h1 : ∀ q ∈ Finset.Ioc D1 D2,
        (∑ d ∈ q.divisors.filter (fun d => 2 ≤ d), (1 / ((q : ℝ) ^ 2)) * S d) =
        ∑ d ∈ Finset.Icc 2 D2, if d ∣ q then (1 / ((q : ℝ) ^ 2)) * S d else 0 := by
      intro q hq
      have hq_hi := (Finset.mem_Ioc.mp hq).2
      have hq_ne : q ≠ 0 := by have := (Finset.mem_Ioc.mp hq).1; omega
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdq, _⟩, hd2⟩
        exact ⟨⟨hd2, le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hq_ne) hdq) hq_hi⟩, hdq⟩
      · rintro ⟨⟨hd2, _⟩, hdq⟩
        exact ⟨⟨hdq, hq_ne⟩, hd2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
    rw [← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_bij (fun q _ => q / d) ?_ ?_ ?_ ?_
    · intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hq_lo := (Finset.mem_Ioc.mp hq'.1).1
      have hq_hi := (Finset.mem_Ioc.mp hq'.1).2
      have hdq := hq'.2
      rw [Finset.mem_Icc]
      refine ⟨?_, Nat.div_le_div_right hq_hi⟩
      have : D1 / d < q / d := by
        obtain ⟨m, hm⟩ := hdq
        rw [hm, Nat.mul_div_cancel_left _ hd_pos]
        by_contra hle; push Not at hle
        have : d * m ≤ d * (D1 / d) := Nat.mul_le_mul_left d hle
        have := Nat.mul_div_le D1 d
        omega
      omega
    · intro q1 hq1 q2 hq2 heq
      have h1 := (Finset.mem_filter.mp hq1).2
      have h2 := (Finset.mem_filter.mp hq2).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro m hm
      have hm' := Finset.mem_Icc.mp hm
      refine ⟨d * m, ?_, Nat.mul_div_cancel_left m hd_pos⟩
      rw [Finset.mem_filter, Finset.mem_Ioc]
      have hlo : D1 < d * m := by
        have h1 : d * (D1 / d + 1) ≤ d * m := Nat.mul_le_mul_left d hm'.1
        have h2 : D1 < d * (D1 / d + 1) := by
          have := Nat.div_add_mod D1 d
          have := Nat.mod_lt D1 hd_pos
          nlinarith
        omega
      have hhi : d * m ≤ D2 := le_trans (Nat.mul_le_mul_left d hm'.2) (Nat.mul_div_le D2 d)
      exact ⟨⟨hlo, hhi⟩, dvd_mul_right d m⟩
    · intro q hq
      have hdq := (Finset.mem_filter.mp hq).2
      have hq_eq : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdq).symm
      rw [hq_eq]
      ring
  rw [hswap]
  have htail_le : ∀ d ∈ Finset.Icc 2 D2,
      (∑ m ∈ Finset.Icc (D1 / d + 1) (D2 / d), (1 / ((m : ℝ) ^ 2))) ≤
        if d ≤ D1 then 2 * (d : ℝ) / (D1 : ℝ) else 2 := by
    intro d hd
    have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp hd).1; omega
    have hbase := sum_inv_sq_Icc_le (M := D1 / d + 1) (N := D2 / d) (Nat.succ_le_succ (Nat.zero_le _))
    split_ifs with hdle
    · refine hbase.trans ?_
      have hD1_pos : (0 : ℝ) < (D1 : ℝ) := by exact_mod_cast hD1
      have hden_pos : (0 : ℝ) < ((D1 / d + 1 : ℕ) : ℝ) := by positivity
      have hmul : (D1 : ℝ) ≤ (d : ℝ) * ((D1 / d + 1 : ℕ) : ℝ) := by
        have hnat : D1 ≤ d * (D1 / d + 1) := by
          have := Nat.div_add_mod D1 d
          have := Nat.mod_lt D1 hd_pos
          nlinarith
        exact_mod_cast hnat
      rw [div_le_div_iff₀ hden_pos hD1_pos]
      linarith
    · refine hbase.trans ?_
      have h1 : (1 : ℝ) ≤ ((D1 / d + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (D1 / d)))
      calc 2 / ((D1 / d + 1 : ℕ) : ℝ) ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
        _ = 2 := div_one 2
  have hpart1 : Finset.Icc 2 D2 = Finset.Icc 2 Q0 ∪ Finset.Icc (Q0 + 1) D2 := by
    ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj1 : Disjoint (Finset.Icc 2 Q0) (Finset.Icc (Q0 + 1) D2) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hpart2 : Finset.Icc (Q0 + 1) D2 = Finset.Icc (Q0 + 1) D1 ∪ Finset.Icc (D1 + 1) D2 := by
    ext d; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj2 : Disjoint (Finset.Icc (Q0 + 1) D1) (Finset.Icc (D1 + 1) D2) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hpart1, Finset.sum_union hdisj1, hpart2, Finset.sum_union hdisj2]
  have hD1_pos : (0 : ℝ) < (D1 : ℝ) := by exact_mod_cast hD1
  -- Range A: `2 <= d <= Q0`.
  have hA : (∑ d ∈ Finset.Icc 2 Q0,
        (∑ m ∈ Finset.Icc (D1 / d + 1) (D2 / d), (1 / ((m : ℝ) ^ 2))) *
          ((1 / ((d : ℝ) ^ 2)) * S d)) ≤
      (2 * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * Delta ^ 2 := by
    have hper : ∀ d ∈ Finset.Icc 2 Q0,
        (∑ m ∈ Finset.Icc (D1 / d + 1) (D2 / d), (1 / ((m : ℝ) ^ 2))) *
          ((1 / ((d : ℝ) ^ 2)) * S d) ≤
        (2 * ((Q0 : ℝ) ^ 5) / (D1 : ℝ)) * Delta ^ 2 := by
      intro d hd
      have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdQ0 : d ≤ Q0 := (Finset.mem_Icc.mp hd).2
      have hd1 : 1 ≤ d := by omega
      have hdD1 : d ≤ D1 := le_trans hdQ0 hQ0D1
      have hdD2 : d ≤ D2 := le_trans hdD1 hD12
      have ht := htail_le d (Finset.mem_Icc.mpr ⟨hd2, hdD2⟩)
      simp only [hdD1, ↓reduceIte] at ht
      have hS_le : (1 / ((d : ℝ) ^ 3)) * S d ≤ ((d : ℝ) ^ 3) * Delta ^ 2 := by
        have hex := congClassExcess3_eq_sum_divisors hd1 C' f'
        have hd_mem : d ∈ d.divisors.filter (fun k => 2 ≤ k) :=
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl d, by omega⟩, hd2⟩
        have hsingle := Finset.single_le_sum (f := S) (fun k _ => hS_nn k) hd_mem
        have hle1 : (1 / ((d : ℝ) ^ 3)) * S d ≤ congClassExcess3 d C' f' := by
          rw [hex]; exact mul_le_mul_of_nonneg_left hsingle (by positivity)
        rw [← congClassExcess3_translate hd1 C f v0] at hle1
        have hle2 : congClassExcess3 d C f ≤ congClassDiag3 d C f := by
          unfold congClassExcess3
          have : 0 ≤ (1 / ((d : ℝ) ^ 3)) * ‖∑ n ∈ C, f n‖ ^ 2 := by positivity
          linarith
        exact le_trans (le_trans hle1 hle2) (congClassDiag3_le_of_discrepancy hd1 C f hDelta (hdisc d hd))
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have hmul_eq : (2 * (d : ℝ) / (D1 : ℝ)) * ((1 / ((d : ℝ) ^ 2)) * S d) =
          (2 * ((d : ℝ) ^ 2) / (D1 : ℝ)) * ((1 / ((d : ℝ) ^ 3)) * S d) := by
        field_simp [hd_ne, hD1_pos.ne']
      have hstep1 : (∑ m ∈ Finset.Icc (D1 / d + 1) (D2 / d), (1 / ((m : ℝ) ^ 2))) *
            ((1 / ((d : ℝ) ^ 2)) * S d) ≤
          (2 * (d : ℝ) / (D1 : ℝ)) * ((1 / ((d : ℝ) ^ 2)) * S d) :=
        mul_le_mul_of_nonneg_right ht (mul_nonneg (by positivity) (hS_nn d))
      have hstep2 : (2 * ((d : ℝ) ^ 2) / (D1 : ℝ)) * ((1 / ((d : ℝ) ^ 3)) * S d) ≤
          (2 * ((d : ℝ) ^ 2) / (D1 : ℝ)) * (((d : ℝ) ^ 3) * Delta ^ 2) :=
        mul_le_mul_of_nonneg_left hS_le (by positivity)
      have hdQ0R : (d : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast hdQ0
      have hpow5 : (d : ℝ) ^ 5 ≤ (Q0 : ℝ) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg d) hdQ0R 5
      have hstep3 : (2 * ((d : ℝ) ^ 2) / (D1 : ℝ)) * (((d : ℝ) ^ 3) * Delta ^ 2) ≤
          (2 * ((Q0 : ℝ) ^ 5) / (D1 : ℝ)) * Delta ^ 2 := by
        have heq1 : (2 * ((d : ℝ) ^ 2) / (D1 : ℝ)) * (((d : ℝ) ^ 3) * Delta ^ 2) =
            (2 * Delta ^ 2 / (D1 : ℝ)) * ((d : ℝ) ^ 5) := by ring
        have heq2 : (2 * ((Q0 : ℝ) ^ 5) / (D1 : ℝ)) * Delta ^ 2 =
            (2 * Delta ^ 2 / (D1 : ℝ)) * ((Q0 : ℝ) ^ 5) := by ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_left hpow5 (by positivity)
      linarith
    calc (∑ d ∈ Finset.Icc 2 Q0,
          (∑ m ∈ Finset.Icc (D1 / d + 1) (D2 / d), (1 / ((m : ℝ) ^ 2))) *
            ((1 / ((d : ℝ) ^ 2)) * S d))
        ≤ ∑ _d ∈ Finset.Icc 2 Q0, (2 * ((Q0 : ℝ) ^ 5) / (D1 : ℝ)) * Delta ^ 2 := Finset.sum_le_sum hper
      _ = (((Finset.Icc 2 Q0).card : ℕ) : ℝ) * ((2 * ((Q0 : ℝ) ^ 5) / (D1 : ℝ)) * Delta ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q0 : ℝ) * ((2 * ((Q0 : ℝ) ^ 5) / (D1 : ℝ)) * Delta ^ 2) := by
            have hcard : ((Finset.Icc 2 Q0).card : ℝ) ≤ (Q0 : ℝ) := by
              have : (Finset.Icc 2 Q0).card ≤ Q0 := by rw [Nat.card_Icc]; omega
              exact_mod_cast this
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * Delta ^ 2 := by ring
  -- Range B: `Q0 + 1 <= d <= D1` (uses `k = 1` dyadic large sieve).
  have hB : (∑ d ∈ Finset.Icc (Q0 + 1) D1,
        (∑ m ∈ Finset.Icc (D1 / d + 1) (D2 / d), (1 / ((m : ℝ) ^ 2))) *
          ((1 / ((d : ℝ) ^ 2)) * S d)) ≤
      (1024 * ((D1 : ℝ) ^ 4) + 16 * (4 * Real.pi * H) ^ 3 / ((Q0 : ℝ) * (D1 : ℝ))) *
        ∑ b ∈ C, ‖f b‖ ^ 2 := by
    have hstep1 : (∑ d ∈ Finset.Icc (Q0 + 1) D1,
          (∑ m ∈ Finset.Icc (D1 / d + 1) (D2 / d), (1 / ((m : ℝ) ^ 2))) *
            ((1 / ((d : ℝ) ^ 2)) * S d)) ≤
        (2 / (D1 : ℝ)) * ∑ d ∈ Finset.Icc (Q0 + 1) D1, (1 / ((d : ℝ) ^ 1)) * S d := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd' := Finset.mem_Icc.mp hd
      have hd2 : 2 ≤ d := by omega
      have ht := htail_le d (Finset.mem_Icc.mpr ⟨hd2, le_trans hd'.2 hD12⟩)
      simp only [hd'.2, ↓reduceIte] at ht
      have hmul := mul_le_mul_of_nonneg_right ht (show (0 : ℝ) ≤ (1 / ((d : ℝ) ^ 2)) * S d from
        mul_nonneg (by positivity) (hS_nn d))
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have heq : (2 * (d : ℝ) / (D1 : ℝ)) * ((1 / ((d : ℝ) ^ 2)) * S d) =
          (2 / (D1 : ℝ)) * ((1 / ((d : ℝ) ^ 1)) * S d) := by
        field_simp [hd_ne, hD1_pos.ne']
      linarith
    have hls := sum_inv_pow_prim_tail_le C' f' hH hC'_box hQ0 hQ0D1 (k := 1) (by omega) (by omega)
    rw [hL2_eq] at hls
    have hmul := mul_le_mul_of_nonneg_left hls (show (0 : ℝ) ≤ 2 / (D1 : ℝ) by positivity)
    have hsimp : (2 / (D1 : ℝ)) *
          ((512 * ((D1 : ℝ) ^ (6 - 1)) + 8 * (4 * Real.pi * H) ^ 3 / ((Q0 : ℝ) ^ 1)) *
            ∑ b ∈ C, ‖f b‖ ^ 2) =
        (1024 * ((D1 : ℝ) ^ 4) + 16 * (4 * Real.pi * H) ^ 3 / ((Q0 : ℝ) * (D1 : ℝ))) *
          ∑ b ∈ C, ‖f b‖ ^ 2 := by
      have hD1_ne : (D1 : ℝ) ≠ 0 := hD1_pos.ne'
      have hQ0_ne : (Q0 : ℝ) ≠ 0 := by positivity
      norm_num
      field_simp [hD1_ne, hQ0_ne]
      ring
    linarith
  -- Range C: `D1 + 1 <= d <= D2` (uses `k = 2` dyadic large sieve).
  have hC : (∑ d ∈ Finset.Icc (D1 + 1) D2,
        (∑ m ∈ Finset.Icc (D1 / d + 1) (D2 / d), (1 / ((m : ℝ) ^ 2))) *
          ((1 / ((d : ℝ) ^ 2)) * S d)) ≤
      (1024 * ((D2 : ℝ) ^ 4) + 16 * (4 * Real.pi * H) ^ 3 / ((D1 : ℝ) ^ 2)) *
        ∑ b ∈ C, ‖f b‖ ^ 2 := by
    have hstep1 : (∑ d ∈ Finset.Icc (D1 + 1) D2,
          (∑ m ∈ Finset.Icc (D1 / d + 1) (D2 / d), (1 / ((m : ℝ) ^ 2))) *
            ((1 / ((d : ℝ) ^ 2)) * S d)) ≤
        2 * ∑ d ∈ Finset.Icc (D1 + 1) D2, (1 / ((d : ℝ) ^ 2)) * S d := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd' := Finset.mem_Icc.mp hd
      have hd2 : 2 ≤ d := by omega
      have hnot : ¬ d ≤ D1 := by omega
      have ht := htail_le d (Finset.mem_Icc.mpr ⟨hd2, hd'.2⟩)
      simp only [hnot, ↓reduceIte] at ht
      exact mul_le_mul_of_nonneg_right ht (mul_nonneg (by positivity) (hS_nn d))
    have hls := sum_inv_pow_prim_tail_le C' f' hH hC'_box hD1 hD12 (k := 2) (by omega) (by omega)
    rw [hL2_eq] at hls
    have hmul := mul_le_mul_of_nonneg_left hls (by norm_num : (0 : ℝ) ≤ 2)
    have hsimp : 2 *
          ((512 * ((D2 : ℝ) ^ (6 - 2)) + 8 * (4 * Real.pi * H) ^ 3 / ((D1 : ℝ) ^ 2)) *
            ∑ b ∈ C, ‖f b‖ ^ 2) =
        (1024 * ((D2 : ℝ) ^ 4) + 16 * (4 * Real.pi * H) ^ 3 / ((D1 : ℝ) ^ 2)) *
          ∑ b ∈ C, ‖f b‖ ^ 2 := by
      norm_num; ring
    linarith
  have hD14_le : (D1 : ℝ) ^ 4 ≤ (D2 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg D1) (by exact_mod_cast hD12) 4
  have hL2_nn : 0 ≤ ∑ b ∈ C, ‖f b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- **Master Short-Box Mobius Band Dispersion Bound**:
    For primitive short boxes `C1, C2` centered at `v1, v2` of width `H`, thresholds `1 <= Q0 <= D1 <= D2`,
    divisor bound `tau_max` on `(D1, D2]`, and small-modulus discrepancies `Delta1, Delta2`:
      `||sum_{q in (D1, D2]} bandMobiusWeight D1 D2 q * T_q(C1, C2; f)||`
        `<= (2 * tau_max / D1) * ||sum_{C1} f|| * ||sum_{C2} f||`
         `+ tau_max * sqrt(B1) * sqrt(B2)`. -/
theorem norm_sum_bandMobius_cross3_le
    (C1 C2 : Finset Vec3Z) (f : Vec3Z → ℂ)
    (hC1_prim : ∀ b ∈ C1, isPrimitive3 b) (hC2_prim : ∀ b ∈ C2, isPrimitive3 b)
    {H : ℝ} (hH : 0 ≤ H) (v1 v2 : Vec3Z)
    (hC1_box : ∀ b ∈ C1,
      |(b.1 : ℝ) - (v1.1 : ℝ)| ≤ H ∧ |(b.2.1 : ℝ) - (v1.2.1 : ℝ)| ≤ H ∧ |(b.2.2 : ℝ) - (v1.2.2 : ℝ)| ≤ H)
    (hC2_box : ∀ b ∈ C2,
      |(b.1 : ℝ) - (v2.1 : ℝ)| ≤ H ∧ |(b.2.1 : ℝ) - (v2.2.1 : ℝ)| ≤ H ∧ |(b.2.2 : ℝ) - (v2.2.2 : ℝ)| ≤ H)
    {Q0 D1 D2 : ℕ} (hQ0 : 1 ≤ Q0) (hD1 : 1 ≤ D1) (hQ0D1 : Q0 ≤ D1) (hD12 : D1 ≤ D2)
    {tauMax : ℝ} (htau : 0 ≤ tauMax)
    (htau_le : ∀ q ∈ Finset.Ioc D1 D2, (q.divisors.card : ℝ) ≤ tauMax)
    {Delta1 Delta2 : ℝ} (hDelta1 : 0 ≤ Delta1) (hDelta2 : 0 ≤ Delta2)
    (hdisc1 : ∀ d ∈ Finset.Icc 2 Q0,
      ∀ r1 ∈ Finset.range d, ∀ r2 ∈ Finset.range d, ∀ r3 ∈ Finset.range d,
        ‖∑ b ∈ C1.filter (fun b =>
            (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))), f b‖ ≤ Delta1)
    (hdisc2 : ∀ d ∈ Finset.Icc 2 Q0,
      ∀ r1 ∈ Finset.range d, ∀ r2 ∈ Finset.range d, ∀ r3 ∈ Finset.range d,
        ‖∑ b ∈ C2.filter (fun b =>
            (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))), f b‖ ≤ Delta2) :
    ‖∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) *
        ∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
          f b1 * starRingEnd ℂ (f b2)‖ ≤
      (2 * tauMax / (D1 : ℝ)) * ‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖ +
      tauMax *
        Real.sqrt ((2 * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * Delta1 ^ 2 +
          (2048 * ((D2 : ℝ) ^ 4) +
           16 * (4 * Real.pi * H) ^ 3 / ((Q0 : ℝ) * (D1 : ℝ)) +
           16 * (4 * Real.pi * H) ^ 3 / ((D1 : ℝ) ^ 2)) *
            ∑ b ∈ C1, ‖f b‖ ^ 2) *
        Real.sqrt ((2 * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * Delta2 ^ 2 +
          (2048 * ((D2 : ℝ) ^ 4) +
           16 * (4 * Real.pi * H) ^ 3 / ((Q0 : ℝ) * (D1 : ℝ)) +
           16 * (4 * Real.pi * H) ^ 3 / ((D1 : ℝ) ^ 2)) *
            ∑ b ∈ C2, ‖f b‖ ^ 2) := by
  let Tq : ℕ → ℂ := fun q =>
    ∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
      f b1 * starRingEnd ℂ (f b2)
  let Mq : ℕ → ℂ := fun q =>
    ((Nat.totient q : ℂ) / ((q : ℂ) ^ 3)) *
      (∑ b1 ∈ C1, f b1) * starRingEnd ℂ (∑ b2 ∈ C2, f b2)
  have hsplit : (∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) * Tq q) =
      (∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) * Mq q) +
      (∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) * (Tq q - Mq q)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  -- Bound main term sum.
  have hmain : ‖∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) * Mq q‖ ≤
      (2 * tauMax / (D1 : ℝ)) * ‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖ := by
    have hper : ∀ q ∈ Finset.Ioc D1 D2,
        ‖(bandMobiusWeight D1 D2 q : ℂ) * Mq q‖ ≤
          (tauMax * (1 / ((q : ℝ) ^ 2))) * (‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖) := by
      intro q hq
      have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have hw : ‖(bandMobiusWeight D1 D2 q : ℂ)‖ ≤ tauMax := by
        rw [Complex.norm_intCast]
        have h1 : (|bandMobiusWeight D1 D2 q| : ℝ) ≤ (q.divisors.card : ℝ) := by
          exact_mod_cast abs_bandMobiusWeight_le_card_divisors D1 D2 q
        exact h1.trans (htau_le q hq)
      have hnq3 : ‖((q : ℂ) ^ 3)‖ = (q : ℝ) ^ 3 := by
        rw [pow_three, norm_mul, norm_mul, Complex.norm_natCast]; ring
      have hM : ‖Mq q‖ ≤ (1 / ((q : ℝ) ^ 2)) * (‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖) := by
        dsimp only [Mq]
        rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, hnq3, Complex.norm_conj]
        have htot : (Nat.totient q : ℝ) / ((q : ℝ) ^ 3) ≤ 1 / ((q : ℝ) ^ 2) := by
          have htle : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hmul := mul_le_mul_of_nonneg_right htot
          (mul_nonneg (norm_nonneg (∑ b1 ∈ C1, f b1)) (norm_nonneg (∑ b2 ∈ C2, f b2)))
        linarith
      rw [norm_mul]
      calc ‖(bandMobiusWeight D1 D2 q : ℂ)‖ * ‖Mq q‖
          ≤ tauMax * ((1 / ((q : ℝ) ^ 2)) * (‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖)) :=
            mul_le_mul hw hM (norm_nonneg _) htau
        _ = (tauMax * (1 / ((q : ℝ) ^ 2))) * (‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖) := by ring
    have hIoc_eq : Finset.Ioc D1 D2 = Finset.Icc (D1 + 1) D2 := by
      ext q; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hinv_tail : (∑ q ∈ Finset.Ioc D1 D2, (1 : ℝ) / ((q : ℝ) ^ 2)) ≤ 2 / (D1 : ℝ) := by
      rw [hIoc_eq]
      exact sum_inv_sq_tail_Icc_le hD1
    calc ‖∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) * Mq q‖
        ≤ ∑ q ∈ Finset.Ioc D1 D2, ‖(bandMobiusWeight D1 D2 q : ℂ) * Mq q‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.Ioc D1 D2,
            (tauMax * (1 / ((q : ℝ) ^ 2))) * (‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖) :=
          Finset.sum_le_sum hper
      _ = tauMax * (∑ q ∈ Finset.Ioc D1 D2, (1 : ℝ) / ((q : ℝ) ^ 2)) *
            (‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ tauMax * (2 / (D1 : ℝ)) * (‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖) := by
          gcongr
      _ = (2 * tauMax / (D1 : ℝ)) * ‖∑ b1 ∈ C1, f b1‖ * ‖∑ b2 ∈ C2, f b2‖ := by ring
  -- Bound error term sum via `norm_sum_cross3_dvd_mod_sub_main_le` + Cauchy-Schwarz + `sum_weighted_excess_band_le`.
  have herr : ‖∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) * (Tq q - Mq q)‖ ≤
      tauMax *
        Real.sqrt ((2 * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * Delta1 ^ 2 +
          (2048 * ((D2 : ℝ) ^ 4) +
           16 * (4 * Real.pi * H) ^ 3 / ((Q0 : ℝ) * (D1 : ℝ)) +
           16 * (4 * Real.pi * H) ^ 3 / ((D1 : ℝ) ^ 2)) *
            ∑ b ∈ C1, ‖f b‖ ^ 2) *
        Real.sqrt ((2 * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * Delta2 ^ 2 +
          (2048 * ((D2 : ℝ) ^ 4) +
           16 * (4 * Real.pi * H) ^ 3 / ((Q0 : ℝ) * (D1 : ℝ)) +
           16 * (4 * Real.pi * H) ^ 3 / ((D1 : ℝ) ^ 2)) *
            ∑ b ∈ C2, ‖f b‖ ^ 2) := by
    have hper : ∀ q ∈ Finset.Ioc D1 D2,
        ‖(bandMobiusWeight D1 D2 q : ℂ) * (Tq q - Mq q)‖ ≤
          tauMax * (Real.sqrt ((q : ℝ) * congClassExcess3 q C1 f) *
                    Real.sqrt ((q : ℝ) * congClassExcess3 q C2 f)) := by
      intro q hq
      have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
      have hw : ‖(bandMobiusWeight D1 D2 q : ℂ)‖ ≤ tauMax := by
        rw [Complex.norm_intCast]
        have h1 : (|bandMobiusWeight D1 D2 q| : ℝ) ≤ (q.divisors.card : ℝ) := by
          exact_mod_cast abs_bandMobiusWeight_le_card_divisors D1 D2 q
        exact h1.trans (htau_le q hq)
      have hbase := norm_sum_cross3_dvd_mod_sub_main_le hq1 C1 C2 hC1_prim hC2_prim f
      have htot : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
      have hex1_nn := congClassExcess3_nonneg hq1 C1 f
      have hex2_nn := congClassExcess3_nonneg hq1 C2 f
      have hsq_eq : (q : ℝ) * Real.sqrt (congClassExcess3 q C1 f * congClassExcess3 q C2 f) =
          Real.sqrt ((q : ℝ) * congClassExcess3 q C1 f) *
          Real.sqrt ((q : ℝ) * congClassExcess3 q C2 f) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg q), Real.sqrt_mul (Nat.cast_nonneg q),
          Real.sqrt_mul hex1_nn]
        have hsqq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg q)
        calc (q : ℝ) * (Real.sqrt (congClassExcess3 q C1 f) * Real.sqrt (congClassExcess3 q C2 f))
            = (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) *
                (Real.sqrt (congClassExcess3 q C1 f) * Real.sqrt (congClassExcess3 q C2 f)) := by rw [hsqq]
          _ = _ := by ring
      have hE : ‖Tq q - Mq q‖ ≤
          Real.sqrt ((q : ℝ) * congClassExcess3 q C1 f) *
          Real.sqrt ((q : ℝ) * congClassExcess3 q C2 f) := by
        rw [← hsq_eq]
        exact hbase.trans (mul_le_mul_of_nonneg_right htot (Real.sqrt_nonneg _))
      rw [norm_mul]
      exact mul_le_mul hw hE (norm_nonneg _) htau
    have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc D1 D2)
      (fun q => Real.sqrt ((q : ℝ) * congClassExcess3 q C1 f))
      (fun q => Real.sqrt ((q : ℝ) * congClassExcess3 q C2 f))
    have hsq1 : (∑ q ∈ Finset.Ioc D1 D2, (Real.sqrt ((q : ℝ) * congClassExcess3 q C1 f)) ^ 2) =
        ∑ q ∈ Finset.Ioc D1 D2, (q : ℝ) * congClassExcess3 q C1 f :=
      Finset.sum_congr rfl fun q hq =>
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg q)
          (congClassExcess3_nonneg (by have := (Finset.mem_Ioc.mp hq).1; omega) C1 f))
    have hsq2 : (∑ q ∈ Finset.Ioc D1 D2, (Real.sqrt ((q : ℝ) * congClassExcess3 q C2 f)) ^ 2) =
        ∑ q ∈ Finset.Ioc D1 D2, (q : ℝ) * congClassExcess3 q C2 f :=
      Finset.sum_congr rfl fun q hq =>
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg q)
          (congClassExcess3_nonneg (by have := (Finset.mem_Ioc.mp hq).1; omega) C2 f))
    rw [hsq1, hsq2] at hcs_sq
    have hS1_nn : 0 ≤ ∑ q ∈ Finset.Ioc D1 D2, (q : ℝ) * congClassExcess3 q C1 f :=
      Finset.sum_nonneg fun q hq => mul_nonneg (Nat.cast_nonneg q)
        (congClassExcess3_nonneg (by have := (Finset.mem_Ioc.mp hq).1; omega) C1 f)
    have hS2_nn : 0 ≤ ∑ q ∈ Finset.Ioc D1 D2, (q : ℝ) * congClassExcess3 q C2 f :=
      Finset.sum_nonneg fun q hq => mul_nonneg (Nat.cast_nonneg q)
        (congClassExcess3_nonneg (by have := (Finset.mem_Ioc.mp hq).1; omega) C2 f)
    have hcs : (∑ q ∈ Finset.Ioc D1 D2,
          Real.sqrt ((q : ℝ) * congClassExcess3 q C1 f) *
          Real.sqrt ((q : ℝ) * congClassExcess3 q C2 f)) ≤
        Real.sqrt (∑ q ∈ Finset.Ioc D1 D2, (q : ℝ) * congClassExcess3 q C1 f) *
        Real.sqrt (∑ q ∈ Finset.Ioc D1 D2, (q : ℝ) * congClassExcess3 q C2 f) := by
      have hprod_sq : (∑ q ∈ Finset.Ioc D1 D2, (q : ℝ) * congClassExcess3 q C1 f) *
          (∑ q ∈ Finset.Ioc D1 D2, (q : ℝ) * congClassExcess3 q C2 f) =
          (Real.sqrt (∑ q ∈ Finset.Ioc D1 D2, (q : ℝ) * congClassExcess3 q C1 f) *
           Real.sqrt (∑ q ∈ Finset.Ioc D1 D2, (q : ℝ) * congClassExcess3 q C2 f)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hS1_nn, Real.sq_sqrt hS2_nn]
      rw [hprod_sq] at hcs_sq
      exact le_of_sq_le_sq hcs_sq (by positivity)
    have hB1 := sum_weighted_excess_band_le C1 f hH v1 hC1_box hQ0 hD1 hQ0D1 hD12 hDelta1 hdisc1
    have hB2 := sum_weighted_excess_band_le C2 f hH v2 hC2_box hQ0 hD1 hQ0D1 hD12 hDelta2 hdisc2
    calc ‖∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) * (Tq q - Mq q)‖
        ≤ ∑ q ∈ Finset.Ioc D1 D2, ‖(bandMobiusWeight D1 D2 q : ℂ) * (Tq q - Mq q)‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.Ioc D1 D2,
            tauMax * (Real.sqrt ((q : ℝ) * congClassExcess3 q C1 f) *
                      Real.sqrt ((q : ℝ) * congClassExcess3 q C2 f)) := Finset.sum_le_sum hper
      _ = tauMax * ∑ q ∈ Finset.Ioc D1 D2,
            Real.sqrt ((q : ℝ) * congClassExcess3 q C1 f) *
            Real.sqrt ((q : ℝ) * congClassExcess3 q C2 f) := (Finset.mul_sum _ _ _).symm
      _ ≤ tauMax *
            (Real.sqrt (∑ q ∈ Finset.Ioc D1 D2, (q : ℝ) * congClassExcess3 q C1 f) *
             Real.sqrt (∑ q ∈ Finset.Ioc D1 D2, (q : ℝ) * congClassExcess3 q C2 f)) :=
          mul_le_mul_of_nonneg_left hcs htau
      _ ≤ tauMax *
            (Real.sqrt ((2 * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * Delta1 ^ 2 +
              (2048 * ((D2 : ℝ) ^ 4) +
               16 * (4 * Real.pi * H) ^ 3 / ((Q0 : ℝ) * (D1 : ℝ)) +
               16 * (4 * Real.pi * H) ^ 3 / ((D1 : ℝ) ^ 2)) *
                ∑ b ∈ C1, ‖f b‖ ^ 2) *
             Real.sqrt ((2 * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * Delta2 ^ 2 +
              (2048 * ((D2 : ℝ) ^ 4) +
               16 * (4 * Real.pi * H) ^ 3 / ((Q0 : ℝ) * (D1 : ℝ)) +
               16 * (4 * Real.pi * H) ^ 3 / ((D1 : ℝ) ^ 2)) *
                ∑ b ∈ C2, ‖f b‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.sqrt_le_sqrt hB1) (Real.sqrt_le_sqrt hB2)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) htau
      _ = _ := by ring
  change ‖∑ q ∈ Finset.Ioc D1 D2, (bandMobiusWeight D1 D2 q : ℂ) * Tq q‖ ≤ _
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hmain herr)

end

end HeathBrown2001

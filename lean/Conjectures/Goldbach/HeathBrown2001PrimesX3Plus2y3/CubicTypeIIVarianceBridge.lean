import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIDispersion

/-!
# Module 8P: Real-Weight Prime Cross-Product Bounds and Off-Diagonal Bilinear Bridge

Bridges the complex Fourier prime cross-product dispersion estimates (Module 8O)
to non-negative real weights and the primitive Type II bilinear off-diagonal split
(Module 8L, typeII_prim_bilinear_split_le):

1. Elementary telescoping bound sum_{k in (Q0, Q]} 1 / k^2 <= 2 / Q0.
2. Non-negative real-weight prime cross-product upper bound sum_cross3_dvd_prime_real_le
   and its prime-range summation sum_prime_cross3_real_le via 3D Large Sieve.
3. Specialization card_cross3_dvd_prime_range_le bounding the number of pairs (u1, u2) in I^2
   whose cross product u1 x u2 is divisible by some prime p in (Q0, Q].
4. Threshold split typeII_prim_bilinear_offdiag_split_le separating the off-diagonal sum in
   typeII_prim_bilinear_split_le into small cross-product pairs (||b1 x b2||_inf <= B * Q0)
   and large-gcd pairs (Q0 < gcd3 (b1 x b2)).
-/

namespace HeathBrown2001

open Finset
open scoped Classical

noncomputable section

/-! ## Section 1: Telescoping Tail Bound for 1 / k^2 -/

/-- Elementary telescoping bound: for Q0 >= 1 and any Q,
    sum_{k in (Q0, Q]} 1 / k^2 <= 2 / Q0. -/
lemma sum_inv_sq_tail_Icc_le {Q0 Q : ℕ} (hQ0 : 1 ≤ Q0) :
    ∑ k ∈ Finset.Icc (Q0 + 1) Q, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / (Q0 : ℝ) := by
  have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0
  by_cases hle : Q ≤ Q0
  · have hemp : Finset.Icc (Q0 + 1) Q = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hQ_gt : Q0 < Q := by omega
    have hterm : ∀ k ∈ Finset.Icc (Q0 + 1) Q,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      intro k hk
      have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
      have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
        field_simp [hkm1.ne', hkpos.ne']
        ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (mul_pos hkm1 hkpos) (by nlinarith)
    have htele : ∀ K : ℕ,
        ∑ k ∈ Finset.Icc (Q0 + 1) (Q0 + K), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
          1 / (Q0 : ℝ) - 1 / ((Q0 + K : ℕ) : ℝ) := by
      intro K
      induction K with
      | zero =>
        have hemp : Finset.Icc (Q0 + 1) (Q0 + 0) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        simp
      | succ m ihm =>
        have hstep : Finset.Icc (Q0 + 1) (Q0 + (m + 1)) =
            insert (Q0 + m + 1) (Finset.Icc (Q0 + 1) (Q0 + m)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : Q0 + m + 1 ∉ Finset.Icc (Q0 + 1) (Q0 + m) := by
          simp only [Finset.mem_Icc]; omega
        rw [hstep, Finset.sum_insert hnot, ihm]
        push_cast
        have h1 : (Q0 : ℝ) + (m : ℝ) + 1 - 1 = (Q0 : ℝ) + (m : ℝ) := by ring
        rw [h1]
        ring
    let K : ℕ := Q - Q0
    have hQ_eq : Q = Q0 + K := by omega
    calc ∑ k ∈ Finset.Icc (Q0 + 1) Q, (1 : ℝ) / (k : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Icc (Q0 + 1) Q, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 1 / (Q0 : ℝ) - 1 / ((Q0 + K : ℕ) : ℝ) := by rw [hQ_eq]; exact htele K
      _ ≤ 1 / (Q0 : ℝ) := by
          have : (0 : ℝ) ≤ 1 / ((Q0 + K : ℕ) : ℝ) := by positivity
          linarith
      _ ≤ 2 / (Q0 : ℝ) := div_le_div_of_nonneg_right (by norm_num) hQ0_pos.le

/-! ## Section 2: Non-Negative Real-Weight Prime Cross-Product Bounds -/

/-- For non-negative real weights w : Vec3Z -> R and a prime p not dividing any element of I,
      sum_{u1, u2 in I, p | u1 x u2} w(u1) * w(u2)
        <= ((p - 1) / p^3) * (sum_{u in I} w(u))^2
         + ((p - 1) / p^3) * sum_{a in primModTriples p} ||trigPoly3 I (w : C) (a / p)||^2. -/
theorem sum_cross3_dvd_prime_real_le {p : ℕ} (hp : p.Prime)
    (I : Finset Vec3Z) (hI : ∀ u ∈ I, ¬ vec3Dvd (p : ℤ) u)
    (w : Vec3Z → ℝ) (hw : ∀ u ∈ I, 0 ≤ w u) :
    (∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)), w u1 * w u2) ≤
      (((p : ℝ) - 1) / (p : ℝ) ^ 3) * (∑ u ∈ I, w u) ^ 2 +
      (((p : ℝ) - 1) / (p : ℝ) ^ 3) *
        ∑ a ∈ primModTriples p,
          ‖trigPoly3 I (fun u => (w u : ℂ))
            ((a.1 : ℝ) / (p : ℝ), (a.2.1 : ℝ) / (p : ℝ), (a.2.2 : ℝ) / (p : ℝ))‖ ^ 2 := by
  let c : Vec3Z → ℂ := fun u => (w u : ℂ)
  have hdisp := norm_sum_cross3_dvd_prime_sub_main_le hp I hI c
  have hsum_cast : (∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
      c u1 * starRingEnd ℂ (c u2)) =
      ((∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)), w u1 * w u2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun u2 _ => ?_))
    dsimp only [c]
    rw [Complex.conj_ofReal]
  have hmean_norm : ‖∑ u ∈ I, c u‖ = ∑ u ∈ I, w u := by
    have h1 : ∑ u ∈ I, c u = ((∑ u ∈ I, w u : ℝ) : ℂ) := by dsimp only [c]; push_cast; rfl
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg hw)]
  rw [hsum_cast, hmean_norm] at hdisp
  have hsub_real :
      ‖(((∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)), w u1 * w u2 : ℝ) : ℂ) -
        ((((p : ℝ) - 1) / (p : ℝ) ^ 3 * (∑ u ∈ I, w u) ^ 2 : ℝ) : ℂ))‖ =
      |(∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)), w u1 * w u2) -
        (((p : ℝ) - 1) / (p : ℝ) ^ 3) * (∑ u ∈ I, w u) ^ 2| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hsub_real] at hdisp
  have hle_abs := le_abs_self
    ((∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)), w u1 * w u2) -
      (((p : ℝ) - 1) / (p : ℝ) ^ 3) * (∑ u ∈ I, w u) ^ 2)
  linarith

/-- **Summed Non-Negative Real-Weight Prime Cross-Product Bound (3D Large Sieve)**:
    For any 1 <= Q0 <= Q, G >= 0, I inside [-G, G]^3 with no element divisible by any prime
    p in (Q0, Q], and non-negative real weights w : Vec3Z -> R:
      sum_{p in (Q0, Q] prime} sum_{u1, u2 in I, p | u1 x u2} w(u1) * w(u2)
        <= (2 / Q0) * (sum_{u in I} w(u))^2
         + Q * (512 * Q^3 + 8 * (4 * pi * G)^3 / Q0^3) * sum_{u in I} w(u)^2. -/
theorem sum_prime_cross3_real_le (I : Finset Vec3Z) (w : Vec3Z → ℝ) (hw : ∀ u ∈ I, 0 ≤ w u)
    {G : ℝ} (hG : 0 ≤ G)
    (hI_box : ∀ n ∈ I, |(n.1 : ℝ)| ≤ G ∧ |(n.2.1 : ℝ)| ≤ G ∧ |(n.2.2 : ℝ)| ≤ G)
    {Q0 Q : ℕ} (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q)
    (hI_ndvd : ∀ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime, ∀ u ∈ I, ¬ vec3Dvd (p : ℤ) u) :
    (∑ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime,
      ∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)), w u1 * w u2) ≤
      (2 / (Q0 : ℝ)) * (∑ u ∈ I, w u) ^ 2 +
      (Q : ℝ) * (512 * (Q : ℝ) ^ 3 + 8 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
        ∑ u ∈ I, (w u) ^ 2 := by
  let c : Vec3Z → ℂ := fun u => (w u : ℂ)
  have hdisp := sum_prime_cross3_dispersion_le I c hG hI_box hQ0 hQ0Q hI_ndvd
  have hmean_norm : ‖∑ u ∈ I, c u‖ = ∑ u ∈ I, w u := by
    have h1 : ∑ u ∈ I, c u = ((∑ u ∈ I, w u : ℝ) : ℂ) := by dsimp only [c]; push_cast; rfl
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg hw)]
  have hL2_eq : ∑ n ∈ I, ‖c n‖ ^ 2 = ∑ u ∈ I, (w u) ^ 2 := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    dsimp only [c]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsplit :
      (∑ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime,
        ∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)), w u1 * w u2) ≤
      (∑ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime,
        (((p : ℝ) - 1) / (p : ℝ) ^ 3) * (∑ u ∈ I, w u) ^ 2) +
      ∑ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime,
        ‖(∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
            c u1 * starRingEnd ℂ (c u2)) -
          ((((p : ℝ) - 1) / (p : ℝ) ^ 3 * ‖∑ u ∈ I, c u‖ ^ 2 : ℝ) : ℂ)‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun p _ => ?_)
    have hsum_cast : (∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
        c u1 * starRingEnd ℂ (c u2)) =
        ((∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)), w u1 * w u2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun u2 _ => ?_))
      dsimp only [c]; rw [Complex.conj_ofReal]
    rw [hsum_cast, hmean_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hle := le_abs_self
      ((∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)), w u1 * w u2) -
        (((p : ℝ) - 1) / (p : ℝ) ^ 3) * (∑ u ∈ I, w u) ^ 2)
    linarith
  have hmain_bound :
      (∑ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime,
        (((p : ℝ) - 1) / (p : ℝ) ^ 3) * (∑ u ∈ I, w u) ^ 2) ≤
      (2 / (Q0 : ℝ)) * (∑ u ∈ I, w u) ^ 2 := by
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc ∑ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime, ((p : ℝ) - 1) / (p : ℝ) ^ 3
        ≤ ∑ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ^ 2 := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
          have h1 : (p : ℝ) - 1 ≤ (p : ℝ) := by linarith
          calc ((p : ℝ) - 1) / (p : ℝ) ^ 3
              ≤ (p : ℝ) / (p : ℝ) ^ 3 := div_le_div_of_nonneg_right h1 (by positivity)
            _ = 1 / (p : ℝ) ^ 2 := by field_simp [hp_pos.ne']
      _ ≤ ∑ k ∈ Finset.Icc (Q0 + 1) Q, (1 : ℝ) / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ 2 / (Q0 : ℝ) := sum_inv_sq_tail_Icc_le hQ0
  rw [hL2_eq] at hdisp
  linarith

/-- **Pair Counting Bound for Prime-Divisible Cross Products**:
    The number of pairs (u1, u2) in I^2 such that u1 x u2 is divisible by some prime p in (Q0, Q]
    is bounded by (2 / Q0) * (#I)^2 + Q * (512 * Q^3 + 8 * (4 * pi * G)^3 / Q0^3) * #I. -/
theorem card_cross3_dvd_prime_range_le (I : Finset Vec3Z)
    {G : ℝ} (hG : 0 ≤ G)
    (hI_box : ∀ n ∈ I, |(n.1 : ℝ)| ≤ G ∧ |(n.2.1 : ℝ)| ≤ G ∧ |(n.2.2 : ℝ)| ≤ G)
    {Q0 Q : ℕ} (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q)
    (hI_ndvd : ∀ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime, ∀ u ∈ I, ¬ vec3Dvd (p : ℤ) u) :
    (((I ×ˢ I).filter (fun pair : Vec3Z × Vec3Z =>
        ∃ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime,
          vec3Dvd (p : ℤ) (cross3 pair.1 pair.2))).card : ℝ) ≤
      (2 / (Q0 : ℝ)) * (I.card : ℝ) ^ 2 +
      (Q : ℝ) * (512 * (Q : ℝ) ^ 3 + 8 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
        (I.card : ℝ) := by
  let Pset := (Finset.Icc (Q0 + 1) Q).filter Nat.Prime
  have hunion : (I ×ˢ I).filter (fun pair : Vec3Z × Vec3Z =>
        ∃ p ∈ Pset, vec3Dvd (p : ℤ) (cross3 pair.1 pair.2)) ⊆
      Pset.biUnion (fun p => (I ×ˢ I).filter (fun pair : Vec3Z × Vec3Z => vec3Dvd (p : ℤ) (cross3 pair.1 pair.2))) := by
    intro pair hpair
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hpair ⊢
    obtain ⟨p, hp, hdvd⟩ := hpair.2
    exact ⟨p, hp, hpair.1, hdvd⟩
  have hcard_le : (((I ×ˢ I).filter (fun pair =>
        ∃ p ∈ Pset, vec3Dvd (p : ℤ) (cross3 pair.1 pair.2))).card : ℝ) ≤
      ∑ p ∈ Pset,
        (((I ×ˢ I).filter (fun pair => vec3Dvd (p : ℤ) (cross3 pair.1 pair.2))).card : ℝ) := by
    have hnat := le_trans (Finset.card_le_card hunion) (Finset.card_biUnion_le)
    exact_mod_cast hnat
  have hper_p : ∀ p ∈ Pset,
      (((I ×ˢ I).filter (fun pair => vec3Dvd (p : ℤ) (cross3 pair.1 pair.2))).card : ℝ) =
      ∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)), (1 : ℝ) * (1 : ℝ) := by
    intro p _
    have h1 : (((I ×ˢ I).filter (fun pair => vec3Dvd (p : ℤ) (cross3 pair.1 pair.2))).card : ℝ) =
        ∑ pair ∈ I ×ˢ I, if vec3Dvd (p : ℤ) (cross3 pair.1 pair.2) then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, Finset.sum_product]
    refine Finset.sum_congr rfl (fun u1 _ => ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun u2 _ => by simp)
  rw [Finset.sum_congr rfl hper_p] at hcard_le
  have hreal := sum_prime_cross3_real_le I (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    hG hI_box hQ0 hQ0Q hI_ndvd
  have hcard_le' : (((I ×ˢ I).filter (fun pair : Vec3Z × Vec3Z =>
        ∃ p ∈ Pset, vec3Dvd (p : ℤ) (cross3 pair.1 pair.2))).card : ℝ) ≤
      ∑ p ∈ Pset, ∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
        (1 : ℝ) * (1 : ℝ) := hcard_le
  have hmain_eq : (∑ u ∈ I, (1 : ℝ)) = (I.card : ℝ) := by simp
  have hsq_eq : (∑ u ∈ I, (1 : ℝ) ^ 2) = (I.card : ℝ) := by simp
  rw [hmain_eq, hsq_eq] at hreal
  have hreal' :
      (∑ p ∈ Pset, ∑ u1 ∈ I, ∑ u2 ∈ I.filter (fun u2 => vec3Dvd (p : ℤ) (cross3 u1 u2)),
        (1 : ℝ) * (1 : ℝ)) ≤
      (2 / (Q0 : ℝ)) * (I.card : ℝ) ^ 2 +
      (Q : ℝ) * (512 * (Q : ℝ) ^ 3 + 8 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
        (I.card : ℝ) := by
    convert hreal using 1
  have hle_res := le_trans hcard_le' hreal'
  have heq_lhs :
      (((I ×ˢ I).filter (fun pair : Vec3Z × Vec3Z =>
        ∃ p ∈ (Finset.Icc (Q0 + 1) Q).filter Nat.Prime,
          vec3Dvd (p : ℤ) (cross3 pair.1 pair.2))).card : ℝ) =
      (((I ×ˢ I).filter (fun pair : Vec3Z × Vec3Z =>
        ∃ p ∈ Pset, vec3Dvd (p : ℤ) (cross3 pair.1 pair.2))).card : ℝ) := by
    congr 2
    ext pair
    simp only [Finset.mem_filter, Pset]
  rwa [heq_lhs]

/-! ## Section 3: Off-Diagonal Threshold Split for Primitive Type II Bilinear Sums -/

/-- **Off-Diagonal Threshold Split for Primitive Type II Bilinear Sums**:
    Combines typeII_prim_bilinear_split_le with a gcd3 threshold Q0 >= 1:
    every off-diagonal pair (b1, b2) with cross3 b1 b2 != 0 and
    vec3InfNorm (cross3 b1 b2) <= B * gcd3 (cross3 b1 b2) satisfies either
      (a) vec3InfNorm (cross3 b1 b2) <= B * Q0 (near-collinear pairs), or
      (b) Q0 < gcd3 (cross3 b1 b2) (large-gcd cross-product pairs).
    Moreover N_U(b1, b2) <= 2 for every non-collinear pair. -/
theorem typeII_prim_bilinear_offdiag_split_le (U V : Finset Vec3Z) (B Q0 : ℕ)
    (hU_prim : ∀ a ∈ U, isPrimitive3 a) (hU_box : ∀ a ∈ U, vec3InfNorm a ≤ B)
    (hV_prim : ∀ b ∈ V, isPrimitive3 b) (c f : Vec3Z → ℂ) :
    ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖ ^ 2 ≤
      (∑ a ∈ U, ‖c a‖ ^ 2) *
        (2 * (((2 * B + 1 : ℕ) : ℝ) ^ 2) * (∑ b ∈ V, ‖f b‖ ^ 2) +
         2 * (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * Q0),
            ‖f b1‖ * ‖f b2‖) +
         2 * (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧ Q0 < gcd3 (cross3 b1 b2)),
            ‖f b1‖ * ‖f b2‖)) := by
  have hbase := typeII_prim_bilinear_split_le U V B hU_prim hU_box hV_prim c f
  have hL2c : 0 ≤ ∑ a ∈ U, ‖c a‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  set Osum : ℂ := ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
      cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2)),
    f b1 * starRingEnd ℂ (f b2) *
      ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)
  have hO_re : Osum.re ≤
      2 * (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
          cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * Q0),
        ‖f b1‖ * ‖f b2‖) +
      2 * (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
          cross3 b1 b2 ≠ (0, 0, 0) ∧ Q0 < gcd3 (cross3 b1 b2)),
        ‖f b1‖ * ‖f b2‖) := by
    have h1 : Osum.re ≤ ‖Osum‖ := Complex.re_le_norm Osum
    have h2 : ‖Osum‖ ≤
        ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2)),
          2 * (‖f b1‖ * ‖f b2‖) := by
      dsimp only [Osum]
      calc ‖∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2)),
            f b1 * starRingEnd ℂ (f b2) *
              ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)‖
          ≤ ∑ b1 ∈ V, ‖∑ b2 ∈ V.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2)),
            f b1 * starRingEnd ℂ (f b2) *
              ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2)),
            ‖f b1 * starRingEnd ℂ (f b2) *
              ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)‖ :=
            Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2)),
            2 * (‖f b1‖ * ‖f b2‖) := by
            refine Finset.sum_le_sum (fun b1 _ => Finset.sum_le_sum (fun b2 hb2 => ?_))
            have hcross : cross3 b1 b2 ≠ (0, 0, 0) := (Finset.mem_filter.mp hb2).2.1
            have hcard_le2 : ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℝ) ≤ 2 := by
              exact_mod_cast card_primitive_ortho_pair_le_two U hU_prim hcross
            rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast]
            nlinarith [mul_nonneg (norm_nonneg (f b1)) (norm_nonneg (f b2))]
    have h3 :
        (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2)),
          2 * (‖f b1‖ * ‖f b2‖)) ≤
        (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * Q0),
          2 * (‖f b1‖ * ‖f b2‖)) +
        (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ Q0 < gcd3 (cross3 b1 b2)),
          2 * (‖f b1‖ * ‖f b2‖)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun b1 _ => ?_)
      let S0 := V.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2))
      let S1 := V.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * Q0)
      let S2 := V.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0) ∧ Q0 < gcd3 (cross3 b1 b2))
      have hsub : S0 ⊆ S1 ∪ S2 := by
        intro b2 hb2
        simp only [S0, S1, S2, Finset.mem_filter, Finset.mem_union] at hb2 ⊢
        by_cases hq : Q0 < gcd3 (cross3 b1 b2)
        · exact Or.inr ⟨hb2.1, hb2.2.1, hq⟩
        · have hle : gcd3 (cross3 b1 b2) ≤ Q0 := by omega
          exact Or.inl ⟨hb2.1, hb2.2.1, le_trans hb2.2.2 (Nat.mul_le_mul_left B hle)⟩
      calc ∑ b2 ∈ S0, 2 * (‖f b1‖ * ‖f b2‖)
          ≤ ∑ b2 ∈ S1 ∪ S2, 2 * (‖f b1‖ * ‖f b2‖) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ (∑ b2 ∈ S1, 2 * (‖f b1‖ * ‖f b2‖)) + (∑ b2 ∈ S2, 2 * (‖f b1‖ * ‖f b2‖)) := by
            have hun := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun b2 => 2 * (‖f b1‖ * ‖f b2‖))
            have hinter : 0 ≤ ∑ b2 ∈ S1 ∩ S2, 2 * (‖f b1‖ * ‖f b2‖) :=
              Finset.sum_nonneg (fun _ _ => by positivity)
            linarith
    have h4 :
        (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * Q0),
          2 * (‖f b1‖ * ‖f b2‖)) =
        2 * (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * Q0),
          ‖f b1‖ * ‖f b2‖) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
    have h5 :
        (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ Q0 < gcd3 (cross3 b1 b2)),
          2 * (‖f b1‖ * ‖f b2‖)) =
        2 * (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ Q0 < gcd3 (cross3 b1 b2)),
          ‖f b1‖ * ‖f b2‖) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
    linarith
  have hmul := mul_le_mul_of_nonneg_left
    (show 2 * (((2 * B + 1 : ℕ) : ℝ) ^ 2) * (∑ b ∈ V, ‖f b‖ ^ 2) + Osum.re ≤
      2 * (((2 * B + 1 : ℕ) : ℝ) ^ 2) * (∑ b ∈ V, ‖f b‖ ^ 2) +
        2 * (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * Q0),
          ‖f b1‖ * ‖f b2‖) +
        2 * (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
            cross3 b1 b2 ≠ (0, 0, 0) ∧ Q0 < gcd3 (cross3 b1 b2)),
          ‖f b1‖ * ‖f b2‖) by linarith) hL2c
  exact le_trans hbase hmul

end

end HeathBrown2001

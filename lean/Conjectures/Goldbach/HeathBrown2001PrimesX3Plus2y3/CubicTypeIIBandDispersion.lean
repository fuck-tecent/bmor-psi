import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIOffDiagBounds

/-!
# Module 8R: General-Modulus 3D Cross-Product Dispersion and Congruence-Class Discrepancy
(Heath-Brown 2001, Sections 12-13)

This module proves the general-modulus (prime or composite `q >= 1`) 3D projective-line
dispersion theory for pairs of primitive vector sets `C1, C2 subset [-G, G]^3`:
1. Unique coprime scaling characterization `vec3Dvd_cross3_iff_existsUnique_coprime`:
   for primitive `b1, b2` and `q >= 1`, `q | (b1 x b2)` iff there is a unique `lam in [0, q)`
   with `Coprime lam q` and `b2 = lam * b1 (mod q)` coordinatewise.
2. Exact general-modulus Fourier identity `sum_cross3_dvd_mod_eq_fourier`:
   expresses `sum_{b1 in C1, b2 in C2, q | (b1 x b2)} f b1 * conj(f b2)` in terms of
   `trigPoly3 C1 f (lam*a/q) * conj(trigPoly3 C2 f (a/q))`.
3. Per-modulus Cauchy-Schwarz excess bound `norm_sum_cross3_dvd_mod_sub_main_le`:
   bounds the deviation from `(phi(q) / q^3) * (sum_{C1} f) * conj(sum_{C2} f)` by
   `phi(q) * sqrt(congClassExcess3 q C1 f * congClassExcess3 q C2 f)`.
4. Small-modulus congruence-class discrepancy bound `congClassDiag3_le_of_discrepancy`
   (Heath-Brown Section 13, eq. (13.5)) via Parseval on `[0, d)^3`.
5. Master general-modulus cross-product dispersion bounds `sum_inv_cross3_dvd_mod_range_le`
   and `sum_cross3_dvd_mod_range_le`, combining `sum_congClassExcess3_le` with small-modulus
   congruence-class discrepancy.
-/

namespace HeathBrown2001

noncomputable section

/-! ## Section 1: Unique Coprime Scaling Characterization Modulo Any `q >= 1` -/

/-- Bezout linear combination for any primitive 3-vector `b`. -/
lemma exists_bezout_of_isPrimitive3 {b : Vec3Z} (hb : isPrimitive3 b) :
    ∃ u1 u2 u3 : ℤ, u1 * b.1 + u2 * b.2.1 + u3 * b.2.2 = 1 := by
  rcases b with ⟨a1, a2, a3⟩
  have hg : Nat.gcd a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) = 1 := hb
  have h23 : (Nat.gcd a2.natAbs a3.natAbs : ℤ) =
      (a2.natAbs : ℤ) * Nat.gcdA a2.natAbs a3.natAbs +
      (a3.natAbs : ℤ) * Nat.gcdB a2.natAbs a3.natAbs :=
    Nat.gcd_eq_gcd_ab a2.natAbs a3.natAbs
  have h123 : (Nat.gcd a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) : ℤ) =
      (a1.natAbs : ℤ) * Nat.gcdA a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) +
      (Nat.gcd a2.natAbs a3.natAbs : ℤ) * Nat.gcdB a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) :=
    Nat.gcd_eq_gcd_ab a1.natAbs (Nat.gcd a2.natAbs a3.natAbs)
  rw [hg, Nat.cast_one, h23] at h123
  have hsign : ∀ z : ℤ, ∃ s : ℤ, s * z = (z.natAbs : ℤ) := fun z => by
    by_cases hz : 0 ≤ z
    · exact ⟨1, by rw [one_mul, Int.natAbs_of_nonneg hz]⟩
    · exact ⟨-1, by rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (not_le.mp hz).le]⟩
  obtain ⟨s1, hs1⟩ := hsign a1
  obtain ⟨s2, hs2⟩ := hsign a2
  obtain ⟨s3, hs3⟩ := hsign a3
  refine ⟨s1 * Nat.gcdA a1.natAbs (Nat.gcd a2.natAbs a3.natAbs),
    s2 * (Nat.gcdA a2.natAbs a3.natAbs * Nat.gcdB a1.natAbs (Nat.gcd a2.natAbs a3.natAbs)),
    s3 * (Nat.gcdB a2.natAbs a3.natAbs * Nat.gcdB a1.natAbs (Nat.gcd a2.natAbs a3.natAbs)), ?_⟩
  calc s1 * Nat.gcdA a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) * a1 +
        s2 * (Nat.gcdA a2.natAbs a3.natAbs * Nat.gcdB a1.natAbs (Nat.gcd a2.natAbs a3.natAbs)) * a2 +
        s3 * (Nat.gcdB a2.natAbs a3.natAbs * Nat.gcdB a1.natAbs (Nat.gcd a2.natAbs a3.natAbs)) * a3
      = (s1 * a1) * Nat.gcdA a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) +
        ((s2 * a2) * Nat.gcdA a2.natAbs a3.natAbs + (s3 * a3) * Nat.gcdB a2.natAbs a3.natAbs) *
          Nat.gcdB a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) := by ring
    _ = 1 := by rw [hs1, hs2, hs3, ← h123]

/-- If `b1, b2` are primitive and `b2 = lam * b1 (mod q)`, then `Nat.Coprime lam q`. -/
lemma coprime_of_isPrimitive3_mul_mod {b1 b2 : Vec3Z} {q lam : ℕ}
    (hb2 : isPrimitive3 b2)
    (h1 : (q : ℤ) ∣ (b2.1 - (lam : ℤ) * b1.1))
    (h2 : (q : ℤ) ∣ (b2.2.1 - (lam : ℤ) * b1.2.1))
    (h3 : (q : ℤ) ∣ (b2.2.2 - (lam : ℤ) * b1.2.2)) :
    Nat.Coprime lam q := by
  set d : ℕ := Nat.gcd lam q
  have hd_lam : (d : ℤ) ∣ (lam : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left lam q)
  have hd_q : (d : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right lam q)
  have hd1 : (d : ℤ) ∣ b2.1 := by
    have hsub := dvd_trans hd_q h1
    have hmul := dvd_mul_of_dvd_left hd_lam b1.1
    have heq : b2.1 = (b2.1 - (lam : ℤ) * b1.1) + (lam : ℤ) * b1.1 := by ring
    rw [heq]; exact dvd_add hsub hmul
  have hd2 : (d : ℤ) ∣ b2.2.1 := by
    have hsub := dvd_trans hd_q h2
    have hmul := dvd_mul_of_dvd_left hd_lam b1.2.1
    have heq : b2.2.1 = (b2.2.1 - (lam : ℤ) * b1.2.1) + (lam : ℤ) * b1.2.1 := by ring
    rw [heq]; exact dvd_add hsub hmul
  have hd3 : (d : ℤ) ∣ b2.2.2 := by
    have hsub := dvd_trans hd_q h3
    have hmul := dvd_mul_of_dvd_left hd_lam b1.2.2
    have heq : b2.2.2 = (b2.2.2 - (lam : ℤ) * b1.2.2) + (lam : ℤ) * b1.2.2 := by ring
    rw [heq]; exact dvd_add hsub hmul
  have hd_nat : d ∣ Nat.gcd b2.1.natAbs (Nat.gcd b2.2.1.natAbs b2.2.2.natAbs) :=
    Nat.dvd_gcd (Int.natCast_dvd.mp hd1)
      (Nat.dvd_gcd (Int.natCast_dvd.mp hd2) (Int.natCast_dvd.mp hd3))
  have hb2' : Nat.gcd b2.1.natAbs (Nat.gcd b2.2.1.natAbs b2.2.2.natAbs) = 1 := hb2
  rw [hb2'] at hd_nat
  exact Nat.eq_one_of_dvd_one hd_nat

/-- Uniqueness of `lam in [0, q)` satisfying `b2 = lam * b1 (mod q)` when `b1` is primitive. -/
lemma eq_of_vec3_mul_mod_eq {b1 b2 : Vec3Z} {q lam1 lam2 : ℕ}
    (hb1 : isPrimitive3 b1) (hlam1 : lam1 < q) (hlam2 : lam2 < q)
    (h1 : (q : ℤ) ∣ (b2.1 - (lam1 : ℤ) * b1.1) ∧
          (q : ℤ) ∣ (b2.2.1 - (lam1 : ℤ) * b1.2.1) ∧
          (q : ℤ) ∣ (b2.2.2 - (lam1 : ℤ) * b1.2.2))
    (h2 : (q : ℤ) ∣ (b2.1 - (lam2 : ℤ) * b1.1) ∧
          (q : ℤ) ∣ (b2.2.1 - (lam2 : ℤ) * b1.2.1) ∧
          (q : ℤ) ∣ (b2.2.2 - (lam2 : ℤ) * b1.2.2)) :
    lam1 = lam2 := by
  obtain ⟨u1, u2, u3, hu⟩ := exists_bezout_of_isPrimitive3 hb1
  have hd1 : (q : ℤ) ∣ (((lam2 : ℤ) - (lam1 : ℤ)) * b1.1) := by
    have heq : ((lam2 : ℤ) - (lam1 : ℤ)) * b1.1 = (b2.1 - (lam1 : ℤ) * b1.1) - (b2.1 - (lam2 : ℤ) * b1.1) := by ring
    rw [heq]; exact dvd_sub h1.1 h2.1
  have hd2 : (q : ℤ) ∣ (((lam2 : ℤ) - (lam1 : ℤ)) * b1.2.1) := by
    have heq : ((lam2 : ℤ) - (lam1 : ℤ)) * b1.2.1 =
        (b2.2.1 - (lam1 : ℤ) * b1.2.1) - (b2.2.1 - (lam2 : ℤ) * b1.2.1) := by ring
    rw [heq]; exact dvd_sub h1.2.1 h2.2.1
  have hd3 : (q : ℤ) ∣ (((lam2 : ℤ) - (lam1 : ℤ)) * b1.2.2) := by
    have heq : ((lam2 : ℤ) - (lam1 : ℤ)) * b1.2.2 =
        (b2.2.2 - (lam1 : ℤ) * b1.2.2) - (b2.2.2 - (lam2 : ℤ) * b1.2.2) := by ring
    rw [heq]; exact dvd_sub h1.2.2 h2.2.2
  have hd_diff : (q : ℤ) ∣ ((lam2 : ℤ) - (lam1 : ℤ)) := by
    have hid : (lam2 : ℤ) - (lam1 : ℤ) =
        u1 * (((lam2 : ℤ) - (lam1 : ℤ)) * b1.1) +
        u2 * (((lam2 : ℤ) - (lam1 : ℤ)) * b1.2.1) +
        u3 * (((lam2 : ℤ) - (lam1 : ℤ)) * b1.2.2) := by
      calc (lam2 : ℤ) - (lam1 : ℤ) = ((lam2 : ℤ) - (lam1 : ℤ)) * (u1 * b1.1 + u2 * b1.2.1 + u3 * b1.2.2) := by
            rw [hu, mul_one]
        _ = _ := by ring
    rw [hid]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd1 u1) (dvd_mul_of_dvd_right hd2 u2))
      (dvd_mul_of_dvd_right hd3 u3)
  obtain ⟨k, hk⟩ := hd_diff
  have hk0 : k = 0 := by nlinarith
  have hdiff0 : (lam2 : ℤ) - (lam1 : ℤ) = 0 := by rw [hk, hk0, mul_zero]
  omega

/-- Conversely, if `b2 = lam * b1 (mod q)` coordinatewise, then `vec3Dvd q (cross3 b1 b2)`. -/
lemma vec3Dvd_cross3_of_mul_mod {b1 b2 : Vec3Z} {q lam : ℕ}
    (h1 : (q : ℤ) ∣ (b2.1 - (lam : ℤ) * b1.1))
    (h2 : (q : ℤ) ∣ (b2.2.1 - (lam : ℤ) * b1.2.1))
    (h3 : (q : ℤ) ∣ (b2.2.2 - (lam : ℤ) * b1.2.2)) :
    vec3Dvd (q : ℤ) (cross3 b1 b2) := by
  unfold vec3Dvd cross3
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have heq : b1.2.1 * b2.2.2 - b1.2.2 * b2.2.1 =
        b1.2.1 * (b2.2.2 - (lam : ℤ) * b1.2.2) - b1.2.2 * (b2.2.1 - (lam : ℤ) * b1.2.1) := by ring
    rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right h3 _) (dvd_mul_of_dvd_right h2 _)
  · have heq : b1.2.2 * b2.1 - b1.1 * b2.2.2 =
        b1.2.2 * (b2.1 - (lam : ℤ) * b1.1) - b1.1 * (b2.2.2 - (lam : ℤ) * b1.2.2) := by ring
    rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h3 _)
  · have heq : b1.1 * b2.2.1 - b1.2.1 * b2.1 =
        b1.1 * (b2.2.1 - (lam : ℤ) * b1.2.1) - b1.2.1 * (b2.1 - (lam : ℤ) * b1.1) := by ring
    rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)

/-- Indicator decomposition for `q | (b1 x b2)` on primitive vectors `b1, b2`:
    `1_{q | (b1 x b2)} = sum_{lam in coprimeRange q} 1_{q | (lam*b1 - b2)}`. -/
lemma ite_vec3Dvd_cross3_eq_sum_coprime {b1 b2 : Vec3Z} {q : ℕ}
    (hb1 : isPrimitive3 b1) (hb2 : isPrimitive3 b2) (hq : 1 ≤ q) :
    (if vec3Dvd (q : ℤ) (cross3 b1 b2) then (1 : ℂ) else 0) =
      ∑ lam ∈ (Finset.range q).filter (fun l => Nat.Coprime l q),
        if (q : ℤ) ∣ ((lam : ℤ) * b1.1 - b2.1) ∧
           (q : ℤ) ∣ ((lam : ℤ) * b1.2.1 - b2.2.1) ∧
           (q : ℤ) ∣ ((lam : ℤ) * b1.2.2 - b2.2.2) then (1 : ℂ) else 0 := by
  have hneg : ∀ x y : ℤ, ((q : ℤ) ∣ (x - y)) ↔ ((q : ℤ) ∣ (y - x)) := fun x y => by
    constructor <;> intro h
    · have : y - x = -(x - y) := by ring
      rw [this]; exact dvd_neg.mpr h
    · have : x - y = -(y - x) := by ring
      rw [this]; exact dvd_neg.mpr h
  by_cases hdvd : vec3Dvd (q : ℤ) (cross3 b1 b2)
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨lam0, hlam0_r, h1, h2, h3⟩ := exists_mul_mod_of_vec3Dvd_cross3 hb1 hq hdvd
    have hcop0 : Nat.Coprime lam0 q := coprime_of_isPrimitive3_mul_mod hb2 h1 h2 h3
    have hlam0_mem : lam0 ∈ (Finset.range q).filter (fun l => Nat.Coprime l q) :=
      Finset.mem_filter.mpr ⟨hlam0_r, hcop0⟩
    rw [Finset.sum_eq_single lam0]
    · have hcond : (q : ℤ) ∣ ((lam0 : ℤ) * b1.1 - b2.1) ∧
          (q : ℤ) ∣ ((lam0 : ℤ) * b1.2.1 - b2.2.1) ∧
          (q : ℤ) ∣ ((lam0 : ℤ) * b1.2.2 - b2.2.2) :=
        ⟨(hneg _ _).mp h1, (hneg _ _).mp h2, (hneg _ _).mp h3⟩
      simp [hcond]
    · intro lam hlam hne
      have hnot : ¬((q : ℤ) ∣ ((lam : ℤ) * b1.1 - b2.1) ∧
          (q : ℤ) ∣ ((lam : ℤ) * b1.2.1 - b2.2.1) ∧
          (q : ℤ) ∣ ((lam : ℤ) * b1.2.2 - b2.2.2)) := by
        rintro ⟨k1, k2, k3⟩
        apply hne
        exact eq_of_vec3_mul_mod_eq hb1 (Finset.mem_range.mp (Finset.mem_filter.mp hlam).1)
          (Finset.mem_range.mp hlam0_r)
          ⟨(hneg _ _).mpr k1, (hneg _ _).mpr k2, (hneg _ _).mpr k3⟩ ⟨h1, h2, h3⟩
      simp only [hnot, ↓reduceIte]
    · intro hnot; exact absurd hlam0_mem hnot
  · simp only [hdvd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun lam _ => ?_
    have hnot : ¬((q : ℤ) ∣ ((lam : ℤ) * b1.1 - b2.1) ∧
        (q : ℤ) ∣ ((lam : ℤ) * b1.2.1 - b2.2.1) ∧
        (q : ℤ) ∣ ((lam : ℤ) * b1.2.2 - b2.2.2)) := by
      rintro ⟨k1, k2, k3⟩
      exact hdvd (vec3Dvd_cross3_of_mul_mod ((hneg _ _).mpr k1) ((hneg _ _).mpr k2) ((hneg _ _).mpr k3))
    simp only [hnot, ↓reduceIte]

/-! ## Section 2: Exact General-Modulus Fourier Identity & Per-Modulus Dispersion Bound -/

/-- Exact general-modulus 3D cross-product Fourier identity for primitive `C1, C2` and `q >= 1`. -/
theorem sum_cross3_dvd_mod_eq_fourier {q : ℕ} (hq : 1 ≤ q)
    (C1 C2 : Finset Vec3Z)
    (hC1_prim : ∀ b ∈ C1, isPrimitive3 b) (hC2_prim : ∀ b ∈ C2, isPrimitive3 b)
    (f : Vec3Z → ℂ) :
    (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
        f b1 * starRingEnd ℂ (f b2)) =
      (1 / ((q : ℂ) ^ 3)) *
        ∑ lam ∈ (Finset.range q).filter (fun l => Nat.Coprime l q),
          ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
            trigPoly3 C1 f
              (((lam * a1 : ℕ) : ℝ) / (q : ℝ),
               ((lam * a2 : ℕ) : ℝ) / (q : ℝ),
               ((lam * a3 : ℕ) : ℝ) / (q : ℝ)) *
            starRingEnd ℂ (trigPoly3 C2 f
              ((a1 : ℝ) / (q : ℝ), (a2 : ℝ) / (q : ℝ), (a3 : ℝ) / (q : ℝ))) := by
  have hq3_ne : ((q : ℂ) ^ 3) ≠ 0 := by
    have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    exact pow_ne_zero 3 hq_ne
  -- Rewrite LHS as sum over `b1 in C1`, `b2 in C2`, `lam in coprimeRange q`, `a in [0, q)^3`.
  have hlhs1 :
      (∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
          f b1 * starRingEnd ℂ (f b2)) =
      ∑ b1 ∈ C1, ∑ b2 ∈ C2,
        (f b1 * starRingEnd ℂ (f b2)) * (if vec3Dvd (q : ℤ) (cross3 b1 b2) then (1 : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b2 _ => by split_ifs <;> ring
  -- Inner orthogonality identity for fixed `b1, b2, lam`.
  have horth : ∀ (lam : ℕ) (b1 b2 : Vec3Z),
      (if (q : ℤ) ∣ ((lam : ℤ) * b1.1 - b2.1) ∧
          (q : ℤ) ∣ ((lam : ℤ) * b1.2.1 - b2.2.1) ∧
          (q : ℤ) ∣ ((lam : ℤ) * b1.2.2 - b2.2.2) then (1 : ℂ) else 0) =
      (1 / ((q : ℂ) ^ 3)) *
        ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
          eChar ((((lam * a1 : ℕ) : ℝ) / (q : ℝ)) * (b1.1 : ℝ) +
                 (((lam * a2 : ℕ) : ℝ) / (q : ℝ)) * (b1.2.1 : ℝ) +
                 (((lam * a3 : ℕ) : ℝ) / (q : ℝ)) * (b1.2.2 : ℝ)) *
          starRingEnd ℂ (eChar (((a1 : ℝ) / (q : ℝ)) * (b2.1 : ℝ) +
                                ((a2 : ℝ) / (q : ℝ)) * (b2.2.1 : ℝ) +
                                ((a3 : ℝ) / (q : ℝ)) * (b2.2.2 : ℝ))) := by
    intro lam b1 b2
    have hcube := sum_eChar_cube_eq_ite hq
      ((lam : ℤ) * b1.1 - b2.1, (lam : ℤ) * b1.2.1 - b2.2.1, (lam : ℤ) * b1.2.2 - b2.2.2)
    dsimp only at hcube
    have hterm : ∀ a1 a2 a3 : ℕ,
        eChar (((a1 : ℝ) / (q : ℝ)) * (((lam : ℤ) * b1.1 - b2.1 : ℤ) : ℝ) +
               ((a2 : ℝ) / (q : ℝ)) * (((lam : ℤ) * b1.2.1 - b2.2.1 : ℤ) : ℝ) +
               ((a3 : ℝ) / (q : ℝ)) * (((lam : ℤ) * b1.2.2 - b2.2.2 : ℤ) : ℝ)) =
        eChar ((((lam * a1 : ℕ) : ℝ) / (q : ℝ)) * (b1.1 : ℝ) +
               (((lam * a2 : ℕ) : ℝ) / (q : ℝ)) * (b1.2.1 : ℝ) +
               (((lam * a3 : ℕ) : ℝ) / (q : ℝ)) * (b1.2.2 : ℝ)) *
        starRingEnd ℂ (eChar (((a1 : ℝ) / (q : ℝ)) * (b2.1 : ℝ) +
                              ((a2 : ℝ) / (q : ℝ)) * (b2.2.1 : ℝ) +
                              ((a3 : ℝ) / (q : ℝ)) * (b2.2.2 : ℝ))) := by
      intro a1 a2 a3
      have hconj : ∀ t : ℝ, starRingEnd ℂ (eChar t) = eChar (-t) := fun t => by
        unfold eChar
        rw [← Complex.exp_conj]
        congr 1
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [hconj, ← eChar_add]
      congr 1
      push_cast
      ring
    have hsum_eq :
        (∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
          eChar ((((lam * a1 : ℕ) : ℝ) / (q : ℝ)) * (b1.1 : ℝ) +
                 (((lam * a2 : ℕ) : ℝ) / (q : ℝ)) * (b1.2.1 : ℝ) +
                 (((lam * a3 : ℕ) : ℝ) / (q : ℝ)) * (b1.2.2 : ℝ)) *
          starRingEnd ℂ (eChar (((a1 : ℝ) / (q : ℝ)) * (b2.1 : ℝ) +
                                ((a2 : ℝ) / (q : ℝ)) * (b2.2.1 : ℝ) +
                                ((a3 : ℝ) / (q : ℝ)) * (b2.2.2 : ℝ)))) =
        if (q : ℤ) ∣ ((lam : ℤ) * b1.1 - b2.1) ∧
           (q : ℤ) ∣ ((lam : ℤ) * b1.2.1 - b2.2.1) ∧
           (q : ℤ) ∣ ((lam : ℤ) * b1.2.2 - b2.2.2) then ((q : ℂ) ^ 3) else 0 := by
      rw [← hcube]
      exact Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ =>
        Finset.sum_congr rfl fun a3 _ => (hterm a1 a2 a3).symm
    rw [hsum_eq]
    split_ifs
    · rw [one_div_mul_cancel hq3_ne]
    · simp
  -- Expand RHS and match term-by-term with LHS.
  have hrhs_expand :
      (1 / ((q : ℂ) ^ 3)) *
        ∑ lam ∈ (Finset.range q).filter (fun l => Nat.Coprime l q),
          ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
            trigPoly3 C1 f
              (((lam * a1 : ℕ) : ℝ) / (q : ℝ),
               ((lam * a2 : ℕ) : ℝ) / (q : ℝ),
               ((lam * a3 : ℕ) : ℝ) / (q : ℝ)) *
            starRingEnd ℂ (trigPoly3 C2 f
              ((a1 : ℝ) / (q : ℝ), (a2 : ℝ) / (q : ℝ), (a3 : ℝ) / (q : ℝ))) =
      ∑ b1 ∈ C1, ∑ b2 ∈ C2,
        (f b1 * starRingEnd ℂ (f b2)) *
          ∑ lam ∈ (Finset.range q).filter (fun l => Nat.Coprime l q),
            (1 / ((q : ℂ) ^ 3)) *
              ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
                eChar ((((lam * a1 : ℕ) : ℝ) / (q : ℝ)) * (b1.1 : ℝ) +
                       (((lam * a2 : ℕ) : ℝ) / (q : ℝ)) * (b1.2.1 : ℝ) +
                       (((lam * a3 : ℕ) : ℝ) / (q : ℝ)) * (b1.2.2 : ℝ)) *
                starRingEnd ℂ (eChar (((a1 : ℝ) / (q : ℝ)) * (b2.1 : ℝ) +
                                      ((a2 : ℝ) / (q : ℝ)) * (b2.2.1 : ℝ) +
                                      ((a3 : ℝ) / (q : ℝ)) * (b2.2.2 : ℝ))) := by
    have hinner : ∀ lam a1 a2 a3 : ℕ,
        trigPoly3 C1 f
          (((lam * a1 : ℕ) : ℝ) / (q : ℝ),
           ((lam * a2 : ℕ) : ℝ) / (q : ℝ),
           ((lam * a3 : ℕ) : ℝ) / (q : ℝ)) *
        starRingEnd ℂ (trigPoly3 C2 f
          ((a1 : ℝ) / (q : ℝ), (a2 : ℝ) / (q : ℝ), (a3 : ℝ) / (q : ℝ))) =
        ∑ b1 ∈ C1, ∑ b2 ∈ C2,
          (f b1 * starRingEnd ℂ (f b2)) *
            (eChar ((((lam * a1 : ℕ) : ℝ) / (q : ℝ)) * (b1.1 : ℝ) +
                    (((lam * a2 : ℕ) : ℝ) / (q : ℝ)) * (b1.2.1 : ℝ) +
                    (((lam * a3 : ℕ) : ℝ) / (q : ℝ)) * (b1.2.2 : ℝ)) *
             starRingEnd ℂ (eChar (((a1 : ℝ) / (q : ℝ)) * (b2.1 : ℝ) +
                                   ((a2 : ℝ) / (q : ℝ)) * (b2.2.1 : ℝ) +
                                   ((a3 : ℝ) / (q : ℝ)) * (b2.2.2 : ℝ)))) := by
      intro lam a1 a2 a3
      unfold trigPoly3
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b2 _ => ?_
      rw [map_mul]; ring
    simp_rw [hinner]
    rw [Finset.mul_sum]
    -- Swap sums to put `b1, b2` on the outside and `lam, a1, a2, a3` inside.
    have hswap1 : ∀ lam ∈ (Finset.range q).filter (fun l => Nat.Coprime l q),
        (1 / ((q : ℂ) ^ 3)) *
          ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
            ∑ b1 ∈ C1, ∑ b2 ∈ C2,
              (f b1 * starRingEnd ℂ (f b2)) *
                (eChar ((((lam * a1 : ℕ) : ℝ) / (q : ℝ)) * (b1.1 : ℝ) +
                        (((lam * a2 : ℕ) : ℝ) / (q : ℝ)) * (b1.2.1 : ℝ) +
                        (((lam * a3 : ℕ) : ℝ) / (q : ℝ)) * (b1.2.2 : ℝ)) *
                 starRingEnd ℂ (eChar (((a1 : ℝ) / (q : ℝ)) * (b2.1 : ℝ) +
                                       ((a2 : ℝ) / (q : ℝ)) * (b2.2.1 : ℝ) +
                                       ((a3 : ℝ) / (q : ℝ)) * (b2.2.2 : ℝ)))) =
        ∑ b1 ∈ C1, ∑ b2 ∈ C2,
          (f b1 * starRingEnd ℂ (f b2)) *
            ((1 / ((q : ℂ) ^ 3)) *
              ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
                eChar ((((lam * a1 : ℕ) : ℝ) / (q : ℝ)) * (b1.1 : ℝ) +
                       (((lam * a2 : ℕ) : ℝ) / (q : ℝ)) * (b1.2.1 : ℝ) +
                       (((lam * a3 : ℕ) : ℝ) / (q : ℝ)) * (b1.2.2 : ℝ)) *
                starRingEnd ℂ (eChar (((a1 : ℝ) / (q : ℝ)) * (b2.1 : ℝ) +
                                      ((a2 : ℝ) / (q : ℝ)) * (b2.2.1 : ℝ) +
                                      ((a3 : ℝ) / (q : ℝ)) * (b2.2.2 : ℝ)))) := by
      intro lam _
      -- Pull `b1, b2` outside `a1, a2, a3` step by step.
      let g : ℕ → ℕ → ℕ → Vec3Z → Vec3Z → ℂ := fun a1 a2 a3 b1 b2 =>
        eChar ((((lam * a1 : ℕ) : ℝ) / (q : ℝ)) * (b1.1 : ℝ) +
               (((lam * a2 : ℕ) : ℝ) / (q : ℝ)) * (b1.2.1 : ℝ) +
               (((lam * a3 : ℕ) : ℝ) / (q : ℝ)) * (b1.2.2 : ℝ)) *
        starRingEnd ℂ (eChar (((a1 : ℝ) / (q : ℝ)) * (b2.1 : ℝ) +
                              ((a2 : ℝ) / (q : ℝ)) * (b2.2.1 : ℝ) +
                              ((a3 : ℝ) / (q : ℝ)) * (b2.2.2 : ℝ)))
      change (1 / ((q : ℂ) ^ 3)) *
          ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
            ∑ b1 ∈ C1, ∑ b2 ∈ C2, (f b1 * starRingEnd ℂ (f b2)) * g a1 a2 a3 b1 b2 =
        ∑ b1 ∈ C1, ∑ b2 ∈ C2, (f b1 * starRingEnd ℂ (f b2)) *
          ((1 / ((q : ℂ) ^ 3)) *
            ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q, g a1 a2 a3 b1 b2)
      have hs1 : ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
            ∑ b1 ∈ C1, ∑ b2 ∈ C2, (f b1 * starRingEnd ℂ (f b2)) * g a1 a2 a3 b1 b2 =
          ∑ b1 ∈ C1, ∑ b2 ∈ C2, ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
            (f b1 * starRingEnd ℂ (f b2)) * g a1 a2 a3 b1 b2 := by
        simp_rw [Finset.sum_comm (s := Finset.range q) (t := C1)]
        refine Finset.sum_congr rfl fun b1 _ => ?_
        simp_rw [Finset.sum_comm (s := Finset.range q) (t := C2)]
      rw [hs1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b2 _ => ?_
      simp_rw [← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl hswap1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    rw [Finset.mul_sum]
  rw [hlhs1, hrhs_expand]
  refine Finset.sum_congr rfl fun b1 hb1 => Finset.sum_congr rfl fun b2 hb2 => ?_
  rw [ite_vec3Dvd_cross3_eq_sum_coprime (hC1_prim b1 hb1) (hC2_prim b2 hb2) hq]
  congr 1
  exact Finset.sum_congr rfl fun lam _ => horth lam b1 b2

/-- Periodicity of `trigPoly3` modulo `q`: replacing `lam * a` by `(lam * a) % q` leaves `trigPoly3` unchanged. -/
lemma trigPoly3_mul_mod_eq {q : ℕ} (hq : 1 ≤ q) (C : Finset Vec3Z) (f : Vec3Z → ℂ)
    (lam a1 a2 a3 : ℕ) :
    trigPoly3 C f
      (((lam * a1 : ℕ) : ℝ) / (q : ℝ),
       ((lam * a2 : ℕ) : ℝ) / (q : ℝ),
       ((lam * a3 : ℕ) : ℝ) / (q : ℝ)) =
    trigPoly3 C f
      ((((lam * a1) % q : ℕ) : ℝ) / (q : ℝ),
       (((lam * a2) % q : ℕ) : ℝ) / (q : ℝ),
       (((lam * a3) % q : ℕ) : ℝ) / (q : ℝ)) := by
  unfold trigPoly3
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hdm : ∀ m : ℕ, ((m : ℝ) / (q : ℝ)) = (((m % q : ℕ) : ℝ) / (q : ℝ)) + ((m / q : ℕ) : ℝ) := by
    intro m
    have hnat : m = q * (m / q) + m % q := (Nat.div_add_mod m q).symm
    have hR : (m : ℝ) = (q : ℝ) * ((m / q : ℕ) : ℝ) + ((m % q : ℕ) : ℝ) := by
      exact_mod_cast hnat
    field_simp [hq_ne]
    linarith
  have h1 := hdm (lam * a1)
  have h2 := hdm (lam * a2)
  have h3 := hdm (lam * a3)
  let k : ℤ := (((lam * a1) / q : ℕ) : ℤ) * u.1 +
               (((lam * a2) / q : ℕ) : ℤ) * u.2.1 +
               (((lam * a3) / q : ℕ) : ℤ) * u.2.2
  have harg :
      (((lam * a1 : ℕ) : ℝ) / (q : ℝ)) * (u.1 : ℝ) +
      (((lam * a2 : ℕ) : ℝ) / (q : ℝ)) * (u.2.1 : ℝ) +
      (((lam * a3 : ℕ) : ℝ) / (q : ℝ)) * (u.2.2 : ℝ) =
      ((((lam * a1) % q : ℕ) : ℝ) / (q : ℝ)) * (u.1 : ℝ) +
      ((((lam * a2) % q : ℕ) : ℝ) / (q : ℝ)) * (u.2.1 : ℝ) +
      ((((lam * a3) % q : ℕ) : ℝ) / (q : ℝ)) * (u.2.2 : ℝ) + (k : ℝ) := by
    dsimp only [k]
    rw [h1, h2, h3]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring
  rw [harg, eChar_add]
  have hint : eChar (k : ℝ) = 1 := by
    unfold eChar
    have : 2 * ↑Real.pi * Complex.I * ↑(k : ℝ) = ↑k * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [hint, mul_one]

/-- For `Coprime lam q`, the map `a |-> (lam * a) % q` permutes `[0, q)^3 \ {(0, 0, 0)}`,
    preserving `sum_{a != 0} ||trigPoly3 C f (a/q)||^2`. -/
lemma sum_norm_sq_trigPoly3_mul_coprime {q lam : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime lam q)
    (C : Finset Vec3Z) (f : Vec3Z → ℂ) :
    (∑ a ∈ (Finset.range q ×ˢ (Finset.range q ×ˢ Finset.range q)).filter (fun a => a ≠ (0, 0, 0)),
      ‖trigPoly3 C f
        (((lam * a.1 : ℕ) : ℝ) / (q : ℝ),
         ((lam * a.2.1 : ℕ) : ℝ) / (q : ℝ),
         ((lam * a.2.2 : ℕ) : ℝ) / (q : ℝ))‖ ^ 2) =
    ∑ a ∈ (Finset.range q ×ˢ (Finset.range q ×ˢ Finset.range q)).filter (fun a => a ≠ (0, 0, 0)),
      ‖trigPoly3 C f ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ))‖ ^ 2 := by
  let S := (Finset.range q ×ˢ (Finset.range q ×ˢ Finset.range q)).filter (fun a => a ≠ (0, 0, 0))
  let sc : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun a => ((lam * a.1) % q, (lam * a.2.1) % q, (lam * a.2.2) % q)
  have h1d_inj : ∀ x y : ℕ, x < q → y < q → (lam * x) % q = (lam * y) % q → x = y := by
    intro x y hx hy hmod
    have hdvd : (q : ℤ) ∣ ((lam : ℤ) * ((x : ℤ) - (y : ℤ))) := by
      have hsub : (lam : ℤ) * ((x : ℤ) - (y : ℤ)) = ((lam * x : ℕ) : ℤ) - ((lam * y : ℕ) : ℤ) := by
        push_cast; ring
      rw [hsub]
      have hmodZ : ((lam * x : ℕ) : ℤ) % (q : ℤ) = ((lam * y : ℕ) : ℤ) % (q : ℤ) := by
        exact_mod_cast hmod
      refine ⟨((lam * x : ℕ) : ℤ) / (q : ℤ) - ((lam * y : ℕ) : ℤ) / (q : ℤ), ?_⟩
      linarith [Int.mul_ediv_add_emod ((lam * x : ℕ) : ℤ) (q : ℤ),
                Int.mul_ediv_add_emod ((lam * y : ℕ) : ℤ) (q : ℤ)]
    have hcopZ : IsCoprime (q : ℤ) (lam : ℤ) :=
      (Nat.isCoprime_iff_coprime.mpr hcop.symm)
    have hxy_dvd : (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)) := hcopZ.dvd_of_dvd_mul_left hdvd
    obtain ⟨k, hk⟩ := hxy_dvd
    have hk0 : k = 0 := by nlinarith
    have hdiff0 : (x : ℤ) - (y : ℤ) = 0 := by rw [hk, hk0, mul_zero]
    omega
  have h1d_zero : ∀ x : ℕ, x < q → (lam * x) % q = 0 → x = 0 := fun x hx h0 =>
    h1d_inj x 0 hx (by omega) (by rw [mul_zero, Nat.zero_mod]; exact h0)
  have hsc_mem : ∀ a ∈ S, sc a ∈ S := by
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    have h1 := Finset.mem_range.mp (Finset.mem_product.mp ha'.1).1
    have h2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp ha'.1).2).1
    have h3 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp ha'.1).2).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
        Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩⟩, ?_⟩
    intro h0
    apply ha'.2
    rcases a with ⟨x, y, z⟩
    simp only [sc, Prod.mk.injEq] at h0 ⊢
    exact ⟨h1d_zero x h1 h0.1, h1d_zero y h2 h0.2.1, h1d_zero z h3 h0.2.2⟩
  have hsc_inj : Set.InjOn sc (S : Set (ℕ × ℕ × ℕ)) := by
    intro a ha b hb hab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have ha1 := Finset.mem_range.mp (Finset.mem_product.mp ha'.1).1
    have ha2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp ha'.1).2).1
    have ha3 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp ha'.1).2).2
    have hb1 := Finset.mem_range.mp (Finset.mem_product.mp hb'.1).1
    have hb2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hb'.1).2).1
    have hb3 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hb'.1).2).2
    rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
    simp only [sc, Prod.mk.injEq] at hab ⊢
    exact ⟨h1d_inj a1 b1 ha1 hb1 hab.1, h1d_inj a2 b2 ha2 hb2 hab.2.1, h1d_inj a3 b3 ha3 hb3 hab.2.2⟩
  have himg_eq : S.image sc = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact hsc_mem a ha
    · rw [Finset.card_image_of_injOn hsc_inj]
  refine Finset.sum_bij (fun a _ => sc a) hsc_mem (fun a ha b hb h => hsc_inj ha hb h)
    (fun b hb => by
      have hb' : b ∈ S.image sc := by rw [himg_eq]; exact hb
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hb'
      exact ⟨a, ha, hab⟩) ?_
  intro a _
  dsimp only [sc]
  rw [trigPoly3_mul_mod_eq hq C f lam a.1 a.2.1 a.2.2]

/-- Relates the nonzero cube sum `sum_{a != 0} ||trigPoly3 C f (a/q)||^2` to `q^3 * congClassExcess3 q C f`. -/
lemma sum_nonzero_cube_trigPoly3_eq {q : ℕ} (hq : 1 ≤ q) (C : Finset Vec3Z) (f : Vec3Z → ℂ) :
    (∑ a ∈ (Finset.range q ×ˢ (Finset.range q ×ˢ Finset.range q)).filter (fun a => a ≠ (0, 0, 0)),
      ‖trigPoly3 C f ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ))‖ ^ 2) =
    ((q : ℝ) ^ 3) * congClassExcess3 q C f := by
  have hfull :
      (∑ a ∈ Finset.range q ×ˢ (Finset.range q ×ˢ Finset.range q),
        ‖trigPoly3 C f ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ))‖ ^ 2) =
      ((q : ℝ) ^ 3) * congClassDiag3 q C f := by
    rw [Finset.sum_product]
    have hprod2 : ∀ a1 ∈ Finset.range q,
        ∑ p ∈ Finset.range q ×ˢ Finset.range q,
          ‖trigPoly3 C f ((a1 : ℝ) / (q : ℝ), (p.1 : ℝ) / (q : ℝ), (p.2 : ℝ) / (q : ℝ))‖ ^ 2 =
        ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
          ‖trigPoly3 C f ((a1 : ℝ) / (q : ℝ), (a2 : ℝ) / (q : ℝ), (a3 : ℝ) / (q : ℝ))‖ ^ 2 :=
      fun _ _ => Finset.sum_product _ _ _
    rw [Finset.sum_congr rfl hprod2]
    exact sum_sq_congruence_classes_3d hq C f
  have h0_mem : (0, 0, 0) ∈ Finset.range q ×ˢ (Finset.range q ×ˢ Finset.range q) := by
    simp only [Finset.mem_product, Finset.mem_range]; omega
  have hsplit :
      (∑ a ∈ Finset.range q ×ˢ (Finset.range q ×ˢ Finset.range q),
        ‖trigPoly3 C f ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ))‖ ^ 2) =
      ‖∑ n ∈ C, f n‖ ^ 2 +
      ∑ a ∈ (Finset.range q ×ˢ (Finset.range q ×ˢ Finset.range q)).filter (fun a => a ≠ (0, 0, 0)),
        ‖trigPoly3 C f ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ))‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range q ×ˢ (Finset.range q ×ˢ Finset.range q))
      (fun a => a = (0, 0, 0))]
    congr 1
    have hsing : (Finset.range q ×ˢ (Finset.range q ×ˢ Finset.range q)).filter (fun a => a = (0, 0, 0)) =
        {(0, 0, 0)} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨h0_mem, rfl⟩
    rw [hsing, Finset.sum_singleton]
    simp only [Nat.cast_zero, zero_div]
    rw [trigPoly3_zero]
  have hq3_ne : ((q : ℝ) ^ 3) ≠ 0 := by positivity
  unfold congClassExcess3
  have hexp : ((q : ℝ) ^ 3) * (congClassDiag3 q C f - 1 / (q : ℝ) ^ 3 * ‖∑ n ∈ C, f n‖ ^ 2) =
      ((q : ℝ) ^ 3) * congClassDiag3 q C f - ‖∑ n ∈ C, f n‖ ^ 2 := by
    field_simp [hq3_ne]
  linarith

/-- **Per-Modulus General Cross-Product Dispersion Bound**:
    For any `q >= 1` and primitive `C1, C2 : Finset Vec3Z`:
      `||sum_{b1 in C1, b2 in C2, q | (b1 x b2)} f b1 * conj(f b2) - (phi(q) / q^3) * (sum_{C1} f) * conj(sum_{C2} f)||`
        `<= phi(q) * sqrt(congClassExcess3 q C1 f * congClassExcess3 q C2 f)`. -/
theorem norm_sum_cross3_dvd_mod_sub_main_le {q : ℕ} (hq : 1 ≤ q)
    (C1 C2 : Finset Vec3Z)
    (hC1_prim : ∀ b ∈ C1, isPrimitive3 b) (hC2_prim : ∀ b ∈ C2, isPrimitive3 b)
    (f : Vec3Z → ℂ) :
    ‖(∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
        f b1 * starRingEnd ℂ (f b2)) -
      ((Nat.totient q : ℂ) / ((q : ℂ) ^ 3)) *
        (∑ b1 ∈ C1, f b1) * starRingEnd ℂ (∑ b2 ∈ C2, f b2)‖ ≤
      (Nat.totient q : ℝ) *
        Real.sqrt (congClassExcess3 q C1 f * congClassExcess3 q C2 f) := by
  rw [sum_cross3_dvd_mod_eq_fourier hq C1 C2 hC1_prim hC2_prim f]
  let Q3 := Finset.range q ×ˢ (Finset.range q ×ˢ Finset.range q)
  let Q3ne := Q3.filter (fun a => a ≠ (0, 0, 0))
  have h0_mem : (0, 0, 0) ∈ Q3 := by
    simp only [Q3, Finset.mem_product, Finset.mem_range]; omega
  have htot_card : ((Finset.range q).filter (fun l => Nat.Coprime l q)).card = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext l; simp [Nat.coprime_comm]
  -- Separate the `a = (0, 0, 0)` term from each `lam` sum.
  have hlam_split : ∀ lam ∈ (Finset.range q).filter (fun l => Nat.Coprime l q),
      (∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
        trigPoly3 C1 f
          (((lam * a1 : ℕ) : ℝ) / (q : ℝ), ((lam * a2 : ℕ) : ℝ) / (q : ℝ),
           ((lam * a3 : ℕ) : ℝ) / (q : ℝ)) *
        starRingEnd ℂ (trigPoly3 C2 f
          ((a1 : ℝ) / (q : ℝ), (a2 : ℝ) / (q : ℝ), (a3 : ℝ) / (q : ℝ)))) =
      (∑ b1 ∈ C1, f b1) * starRingEnd ℂ (∑ b2 ∈ C2, f b2) +
      ∑ a ∈ Q3ne,
        trigPoly3 C1 f
          (((lam * a.1 : ℕ) : ℝ) / (q : ℝ), ((lam * a.2.1 : ℕ) : ℝ) / (q : ℝ),
           ((lam * a.2.2 : ℕ) : ℝ) / (q : ℝ)) *
        starRingEnd ℂ (trigPoly3 C2 f
          ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ))) := by
    intro lam _
    have hprod :
        (∑ a ∈ Q3,
          trigPoly3 C1 f
            (((lam * a.1 : ℕ) : ℝ) / (q : ℝ), ((lam * a.2.1 : ℕ) : ℝ) / (q : ℝ),
             ((lam * a.2.2 : ℕ) : ℝ) / (q : ℝ)) *
          starRingEnd ℂ (trigPoly3 C2 f
            ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ)))) =
        ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
          trigPoly3 C1 f
            (((lam * a1 : ℕ) : ℝ) / (q : ℝ), ((lam * a2 : ℕ) : ℝ) / (q : ℝ),
             ((lam * a3 : ℕ) : ℝ) / (q : ℝ)) *
          starRingEnd ℂ (trigPoly3 C2 f
            ((a1 : ℝ) / (q : ℝ), (a2 : ℝ) / (q : ℝ), (a3 : ℝ) / (q : ℝ))) := by
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_product _ _ _
    rw [← hprod, ← Finset.sum_filter_add_sum_filter_not Q3 (fun a => a = (0, 0, 0))]
    congr 1
    have hsing : Q3.filter (fun a => a = (0, 0, 0)) = {(0, 0, 0)} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨h0_mem, rfl⟩
    rw [hsing, Finset.sum_singleton]
    simp only [mul_zero, Nat.cast_zero, zero_div]
    rw [trigPoly3_zero, trigPoly3_zero]
  have hdiff_eq :
      (1 / ((q : ℂ) ^ 3)) *
        (∑ lam ∈ (Finset.range q).filter (fun l => Nat.Coprime l q),
          ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
            trigPoly3 C1 f
              (((lam * a1 : ℕ) : ℝ) / (q : ℝ), ((lam * a2 : ℕ) : ℝ) / (q : ℝ),
               ((lam * a3 : ℕ) : ℝ) / (q : ℝ)) *
            starRingEnd ℂ (trigPoly3 C2 f
              ((a1 : ℝ) / (q : ℝ), (a2 : ℝ) / (q : ℝ), (a3 : ℝ) / (q : ℝ)))) -
      ((Nat.totient q : ℂ) / ((q : ℂ) ^ 3)) *
        (∑ b1 ∈ C1, f b1) * starRingEnd ℂ (∑ b2 ∈ C2, f b2) =
      (1 / ((q : ℂ) ^ 3)) *
        ∑ lam ∈ (Finset.range q).filter (fun l => Nat.Coprime l q),
          ∑ a ∈ Q3ne,
            trigPoly3 C1 f
              (((lam * a.1 : ℕ) : ℝ) / (q : ℝ), ((lam * a.2.1 : ℕ) : ℝ) / (q : ℝ),
               ((lam * a.2.2 : ℕ) : ℝ) / (q : ℝ)) *
            starRingEnd ℂ (trigPoly3 C2 f
              ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ))) := by
    rw [Finset.sum_congr rfl hlam_split, Finset.sum_add_distrib, Finset.sum_const, htot_card,
      nsmul_eq_mul, mul_add]
    ring
  have hnq : ‖((q : ℂ) ^ 3)‖ = (q : ℝ) ^ 3 := by
    rw [pow_three, norm_mul, norm_mul, Complex.norm_natCast]
    ring
  rw [hdiff_eq, norm_mul, norm_div, norm_one, hnq]
  have hper_lam : ∀ lam ∈ (Finset.range q).filter (fun l => Nat.Coprime l q),
      ‖∑ a ∈ Q3ne,
        trigPoly3 C1 f
          (((lam * a.1 : ℕ) : ℝ) / (q : ℝ), ((lam * a.2.1 : ℕ) : ℝ) / (q : ℝ),
           ((lam * a.2.2 : ℕ) : ℝ) / (q : ℝ)) *
        starRingEnd ℂ (trigPoly3 C2 f
          ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ)))‖ ≤
      ((q : ℝ) ^ 3) * Real.sqrt (congClassExcess3 q C1 f * congClassExcess3 q C2 f) := by
    intro lam hlam
    have hcop : Nat.Coprime lam q := (Finset.mem_filter.mp hlam).2
    have htri :
        ‖∑ a ∈ Q3ne,
          trigPoly3 C1 f
            (((lam * a.1 : ℕ) : ℝ) / (q : ℝ), ((lam * a.2.1 : ℕ) : ℝ) / (q : ℝ),
             ((lam * a.2.2 : ℕ) : ℝ) / (q : ℝ)) *
          starRingEnd ℂ (trigPoly3 C2 f
            ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ)))‖ ≤
        ∑ a ∈ Q3ne,
          ‖trigPoly3 C1 f
            (((lam * a.1 : ℕ) : ℝ) / (q : ℝ), ((lam * a.2.1 : ℕ) : ℝ) / (q : ℝ),
             ((lam * a.2.2 : ℕ) : ℝ) / (q : ℝ))‖ *
          ‖trigPoly3 C2 f
            ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ))‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, Complex.norm_conj]
    have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq Q3ne
      (fun a => ‖trigPoly3 C1 f
        (((lam * a.1 : ℕ) : ℝ) / (q : ℝ), ((lam * a.2.1 : ℕ) : ℝ) / (q : ℝ),
         ((lam * a.2.2 : ℕ) : ℝ) / (q : ℝ))‖)
      (fun a => ‖trigPoly3 C2 f
        ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ))‖)
    have h1eq : (∑ a ∈ Q3ne, ‖trigPoly3 C1 f
          (((lam * a.1 : ℕ) : ℝ) / (q : ℝ), ((lam * a.2.1 : ℕ) : ℝ) / (q : ℝ),
           ((lam * a.2.2 : ℕ) : ℝ) / (q : ℝ))‖ ^ 2) =
        ((q : ℝ) ^ 3) * congClassExcess3 q C1 f := by
      rw [sum_norm_sq_trigPoly3_mul_coprime hq hcop C1 f]
      exact sum_nonzero_cube_trigPoly3_eq hq C1 f
    have h2eq : (∑ a ∈ Q3ne, ‖trigPoly3 C2 f
          ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ))‖ ^ 2) =
        ((q : ℝ) ^ 3) * congClassExcess3 q C2 f :=
      sum_nonzero_cube_trigPoly3_eq hq C2 f
    rw [h1eq, h2eq] at hcs_sq
    have hprod_eq : ((q : ℝ) ^ 3 * congClassExcess3 q C1 f) * ((q : ℝ) ^ 3 * congClassExcess3 q C2 f) =
        (((q : ℝ) ^ 3) * Real.sqrt (congClassExcess3 q C1 f * congClassExcess3 q C2 f)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (congClassExcess3_nonneg hq C1 f)
        (congClassExcess3_nonneg hq C2 f))]
      ring
    rw [hprod_eq] at hcs_sq
    have hcs := le_of_sq_le_sq hcs_sq (by positivity)
    exact htri.trans hcs
  have hsum_le :
      ‖∑ lam ∈ (Finset.range q).filter (fun l => Nat.Coprime l q),
        ∑ a ∈ Q3ne,
          trigPoly3 C1 f
            (((lam * a.1 : ℕ) : ℝ) / (q : ℝ), ((lam * a.2.1 : ℕ) : ℝ) / (q : ℝ),
             ((lam * a.2.2 : ℕ) : ℝ) / (q : ℝ)) *
          starRingEnd ℂ (trigPoly3 C2 f
            ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ)))‖ ≤
      (Nat.totient q : ℝ) * (((q : ℝ) ^ 3) * Real.sqrt (congClassExcess3 q C1 f * congClassExcess3 q C2 f)) := by
    calc ‖∑ lam ∈ (Finset.range q).filter (fun l => Nat.Coprime l q),
            ∑ a ∈ Q3ne,
              trigPoly3 C1 f
                (((lam * a.1 : ℕ) : ℝ) / (q : ℝ), ((lam * a.2.1 : ℕ) : ℝ) / (q : ℝ),
                 ((lam * a.2.2 : ℕ) : ℝ) / (q : ℝ)) *
              starRingEnd ℂ (trigPoly3 C2 f
                ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ)))‖
        ≤ ∑ lam ∈ (Finset.range q).filter (fun l => Nat.Coprime l q),
            ‖∑ a ∈ Q3ne,
              trigPoly3 C1 f
                (((lam * a.1 : ℕ) : ℝ) / (q : ℝ), ((lam * a.2.1 : ℕ) : ℝ) / (q : ℝ),
                 ((lam * a.2.2 : ℕ) : ℝ) / (q : ℝ)) *
              starRingEnd ℂ (trigPoly3 C2 f
                ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ)))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _lam ∈ (Finset.range q).filter (fun l => Nat.Coprime l q),
            (((q : ℝ) ^ 3) * Real.sqrt (congClassExcess3 q C1 f * congClassExcess3 q C2 f)) :=
            Finset.sum_le_sum hper_lam
      _ = (Nat.totient q : ℝ) *
            (((q : ℝ) ^ 3) * Real.sqrt (congClassExcess3 q C1 f * congClassExcess3 q C2 f)) := by
            rw [Finset.sum_const, htot_card, nsmul_eq_mul]
  have hq3_neR : ((q : ℝ) ^ 3) ≠ 0 := by positivity
  calc 1 / (q : ℝ) ^ 3 *
        ‖∑ lam ∈ (Finset.range q).filter (fun l => Nat.Coprime l q),
          ∑ a ∈ Q3ne,
            trigPoly3 C1 f
              (((lam * a.1 : ℕ) : ℝ) / (q : ℝ), ((lam * a.2.1 : ℕ) : ℝ) / (q : ℝ),
               ((lam * a.2.2 : ℕ) : ℝ) / (q : ℝ)) *
            starRingEnd ℂ (trigPoly3 C2 f
              ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ)))‖
      ≤ 1 / (q : ℝ) ^ 3 *
          ((Nat.totient q : ℝ) * (((q : ℝ) ^ 3) *
            Real.sqrt (congClassExcess3 q C1 f * congClassExcess3 q C2 f))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (Nat.totient q : ℝ) * Real.sqrt (congClassExcess3 q C1 f * congClassExcess3 q C2 f) := by
          field_simp [hq3_neR]

/-! ## Section 3: Small-Modulus Congruence-Class Discrepancy (Heath-Brown Section 13, eq. (13.5)) -/

/-- Exact residue-class expansion of `congClassDiag3 d C f`:
    `congClassDiag3 d C f = sum_{r in [0, d)^3} ||sum_{b in C, b = r (mod d)} f b||^2`. -/
theorem congClassDiag3_eq_sum_residue_classes {d : ℕ} (hd : 1 ≤ d)
    (C : Finset Vec3Z) (f : Vec3Z → ℂ) :
    congClassDiag3 d C f =
      ∑ r1 ∈ Finset.range d, ∑ r2 ∈ Finset.range d, ∑ r3 ∈ Finset.range d,
        ‖∑ b ∈ C.filter (fun b =>
            (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))), f b‖ ^ 2 := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  let R3 := Finset.range d ×ˢ (Finset.range d ×ˢ Finset.range d)
  let cls : ℕ × ℕ × ℕ → Finset Vec3Z := fun r =>
    C.filter (fun b =>
      (d : ℤ) ∣ (b.1 - (r.1 : ℤ)) ∧
      (d : ℤ) ∣ (b.2.1 - (r.2.1 : ℤ)) ∧
      (d : ℤ) ∣ (b.2.2 - (r.2.2 : ℤ)))
  have hr_mod : ∀ b : Vec3Z, ∃ r ∈ R3,
      (d : ℤ) ∣ (b.1 - (r.1 : ℤ)) ∧
      (d : ℤ) ∣ (b.2.1 - (r.2.1 : ℤ)) ∧
      (d : ℤ) ∣ (b.2.2 - (r.2.2 : ℤ)) := by
    intro b
    refine ⟨((b.1 % (d : ℤ)).toNat, (b.2.1 % (d : ℤ)).toNat, (b.2.2 % (d : ℤ)).toNat), ?_, ?_, ?_, ?_⟩
    · simp only [R3, Finset.mem_product, Finset.mem_range]
      have h1 := Int.emod_lt_of_pos b.1 hd_pos
      have h2 := Int.emod_lt_of_pos b.2.1 hd_pos
      have h3 := Int.emod_lt_of_pos b.2.2 hd_pos
      have h1n := Int.emod_nonneg b.1 hd_pos.ne'
      have h2n := Int.emod_nonneg b.2.1 hd_pos.ne'
      have h3n := Int.emod_nonneg b.2.2 hd_pos.ne'
      exact ⟨by omega, by omega, by omega⟩
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg b.1 hd_pos.ne')]
      refine ⟨b.1 / (d : ℤ), ?_⟩; linarith [Int.mul_ediv_add_emod b.1 (d : ℤ)]
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg b.2.1 hd_pos.ne')]
      refine ⟨b.2.1 / (d : ℤ), ?_⟩; linarith [Int.mul_ediv_add_emod b.2.1 (d : ℤ)]
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg b.2.2 hd_pos.ne')]
      refine ⟨b.2.2 / (d : ℤ), ?_⟩; linarith [Int.mul_ediv_add_emod b.2.2 (d : ℤ)]
  have huniq : ∀ (x : ℤ) (r1 r2 : ℕ), r1 < d → r2 < d →
      (d : ℤ) ∣ (x - (r1 : ℤ)) → (d : ℤ) ∣ (x - (r2 : ℤ)) → r1 = r2 := by
    intro x r1 r2 hr1 hr2 hd1 hd2
    have hsub : (d : ℤ) ∣ ((r2 : ℤ) - (r1 : ℤ)) := by
      have heq : (r2 : ℤ) - (r1 : ℤ) = (x - (r1 : ℤ)) - (x - (r2 : ℤ)) := by ring
      rw [heq]; exact dvd_sub hd1 hd2
    obtain ⟨k, hk⟩ := hsub
    have hk0 : k = 0 := by nlinarith
    have hdiff0 : (r2 : ℤ) - (r1 : ℤ) = 0 := by rw [hk, hk0, mul_zero]
    omega
  have hdisj : Set.PairwiseDisjoint (R3 : Set (ℕ × ℕ × ℕ)) cls := by
    intro r1 hr1 r2 hr2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    apply hne
    have hb1' := (Finset.mem_filter.mp hb1).2
    have hb2' := (Finset.mem_filter.mp hb2).2
    have hr1' := Finset.mem_product.mp hr1
    have hr2' := Finset.mem_product.mp hr2
    rcases r1 with ⟨a1, a2, a3⟩; rcases r2 with ⟨c1, c2, c3⟩
    have ha1 := Finset.mem_range.mp hr1'.1
    have ha2 := Finset.mem_range.mp (Finset.mem_product.mp hr1'.2).1
    have ha3 := Finset.mem_range.mp (Finset.mem_product.mp hr1'.2).2
    have hc1 := Finset.mem_range.mp hr2'.1
    have hc2 := Finset.mem_range.mp (Finset.mem_product.mp hr2'.2).1
    have hc3 := Finset.mem_range.mp (Finset.mem_product.mp hr2'.2).2
    exact Prod.ext (huniq b.1 a1 c1 ha1 hc1 hb1'.1 hb2'.1)
      (Prod.ext (huniq b.2.1 a2 c2 ha2 hc2 hb1'.2.1 hb2'.2.1)
        (huniq b.2.2 a3 c3 ha3 hc3 hb1'.2.2 hb2'.2.2))
  have hcover : C = R3.biUnion cls := by
    ext b
    simp only [Finset.mem_biUnion, cls, Finset.mem_filter]
    constructor
    · intro hb
      obtain ⟨r, hr, hd1, hd2, hd3⟩ := hr_mod b
      exact ⟨r, hr, hb, hd1, hd2, hd3⟩
    · rintro ⟨_, _, hb, _⟩; exact hb
  -- Expand each `||sum_{b in cls r} f b||^2` as `(sum_{b1, b2 in cls r} f b1 * conj(f b2)).re`.
  have hsq_re : ∀ r ∈ R3,
      ‖∑ b ∈ cls r, f b‖ ^ 2 =
      (∑ b1 ∈ cls r, ∑ b2 ∈ cls r, f b1 * starRingEnd ℂ (f b2)).re := by
    intro r _
    have hmul : (∑ b ∈ cls r, f b) * starRingEnd ℂ (∑ b ∈ cls r, f b) =
        ∑ b1 ∈ cls r, ∑ b2 ∈ cls r, f b1 * starRingEnd ℂ (f b2) := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    rw [← hmul, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hcls_filter : ∀ r ∈ R3, ∀ b1 ∈ cls r,
      C.filter (fun b2 =>
        (d : ℤ) ∣ (b1.1 - b2.1) ∧ (d : ℤ) ∣ (b1.2.1 - b2.2.1) ∧ (d : ℤ) ∣ (b1.2.2 - b2.2.2)) =
      cls r := by
    intro r _ b1 hb1
    have hb1' := (Finset.mem_filter.mp hb1).2
    ext b2
    simp only [cls, Finset.mem_filter]
    constructor
    · rintro ⟨hC, hd1, hd2, hd3⟩
      refine ⟨hC, ?_, ?_, ?_⟩
      · have : b2.1 - (r.1 : ℤ) = (b1.1 - (r.1 : ℤ)) - (b1.1 - b2.1) := by ring
        rw [this]; exact dvd_sub hb1'.1 hd1
      · have : b2.2.1 - (r.2.1 : ℤ) = (b1.2.1 - (r.2.1 : ℤ)) - (b1.2.1 - b2.2.1) := by ring
        rw [this]; exact dvd_sub hb1'.2.1 hd2
      · have : b2.2.2 - (r.2.2 : ℤ) = (b1.2.2 - (r.2.2 : ℤ)) - (b1.2.2 - b2.2.2) := by ring
        rw [this]; exact dvd_sub hb1'.2.2 hd3
    · rintro ⟨hC, hd1, hd2, hd3⟩
      refine ⟨hC, ?_, ?_, ?_⟩
      · have : b1.1 - b2.1 = (b1.1 - (r.1 : ℤ)) - (b2.1 - (r.1 : ℤ)) := by ring
        rw [this]; exact dvd_sub hb1'.1 hd1
      · have : b1.2.1 - b2.2.1 = (b1.2.1 - (r.2.1 : ℤ)) - (b2.2.1 - (r.2.1 : ℤ)) := by ring
        rw [this]; exact dvd_sub hb1'.2.1 hd2
      · have : b1.2.2 - b2.2.2 = (b1.2.2 - (r.2.2 : ℤ)) - (b2.2.2 - (r.2.2 : ℤ)) := by ring
        rw [this]; exact dvd_sub hb1'.2.2 hd3
  unfold congClassDiag3
  let inner : Vec3Z → ℂ := fun b1 =>
    ∑ b2 ∈ C.filter (fun b2 =>
      (d : ℤ) ∣ (b1.1 - b2.1) ∧ (d : ℤ) ∣ (b1.2.1 - b2.2.1) ∧ (d : ℤ) ∣ (b1.2.2 - b2.2.2)),
      f b1 * starRingEnd ℂ (f b2)
  have houter : (∑ b1 ∈ C, inner b1) = ∑ r ∈ R3, ∑ b1 ∈ cls r, inner b1 := by
    conv_lhs => rw [hcover]
    exact Finset.sum_biUnion hdisj
  change (∑ b1 ∈ C, inner b1).re = _
  rw [houter]
  dsimp only [inner]
  have hre_sum : (∑ r ∈ R3, ∑ b1 ∈ cls r,
      ∑ b2 ∈ C.filter (fun b2 =>
        (d : ℤ) ∣ (b1.1 - b2.1) ∧ (d : ℤ) ∣ (b1.2.1 - b2.2.1) ∧ (d : ℤ) ∣ (b1.2.2 - b2.2.2)),
        f b1 * starRingEnd ℂ (f b2)).re =
      ∑ r ∈ R3, ‖∑ b ∈ cls r, f b‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hsq_re r hr]
    congr 1
    exact Finset.sum_congr rfl fun b1 hb1 => by rw [hcls_filter r hr b1 hb1]
  rw [hre_sum]
  dsimp only [R3, cls]
  rw [Finset.sum_product]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_product _ _ _

/-- **Small-Modulus Congruence-Class Discrepancy Bound**:
    If `||sum_{b in C, b = r (mod d)} f b|| <= Delta` for every residue triple `r in [0, d)^3`,
    then `congClassDiag3 d C f <= d^3 * Delta^2`. -/
lemma congClassDiag3_le_of_discrepancy {d : ℕ} (hd : 1 ≤ d)
    (C : Finset Vec3Z) (f : Vec3Z → ℂ) {Delta : ℝ} (_hDelta : 0 ≤ Delta)
    (hdisc : ∀ r1 ∈ Finset.range d, ∀ r2 ∈ Finset.range d, ∀ r3 ∈ Finset.range d,
      ‖∑ b ∈ C.filter (fun b =>
          (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
          (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
          (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))), f b‖ ≤ Delta) :
    congClassDiag3 d C f ≤ ((d : ℝ) ^ 3) * Delta ^ 2 := by
  rw [congClassDiag3_eq_sum_residue_classes hd C f]
  calc ∑ r1 ∈ Finset.range d, ∑ r2 ∈ Finset.range d, ∑ r3 ∈ Finset.range d,
          ‖∑ b ∈ C.filter (fun b =>
              (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
              (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
              (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))), f b‖ ^ 2
      ≤ ∑ _r1 ∈ Finset.range d, ∑ _r2 ∈ Finset.range d, ∑ _r3 ∈ Finset.range d, Delta ^ 2 :=
        Finset.sum_le_sum fun r1 hr1 => Finset.sum_le_sum fun r2 hr2 =>
          Finset.sum_le_sum fun r3 hr3 =>
            pow_le_pow_left₀ (norm_nonneg _) (hdisc r1 hr1 r2 hr2 r3 hr3) 2
    _ = ((d : ℝ) ^ 3) * Delta ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Bounds the small-modulus frequency sum `2 <= d <= Q0` in `sum_congClassExcess3_le`
    by `Q0^4 * Delta^2` given uniform congruence-class discrepancy `Delta` for `d <= Q0`. -/
theorem sum_small_mod_freq_le_of_discrepancy (C : Finset Vec3Z) (f : Vec3Z → ℂ)
    {Q0 : ℕ} {Delta : ℝ} (hDelta : 0 ≤ Delta)
    (hdisc : ∀ d ∈ Finset.Icc 2 Q0,
      ∀ r1 ∈ Finset.range d, ∀ r2 ∈ Finset.range d, ∀ r3 ∈ Finset.range d,
        ‖∑ b ∈ C.filter (fun b =>
            (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))), f b‖ ≤ Delta) :
    (∑ d ∈ Finset.Icc 2 Q0, (1 / ((d : ℝ) ^ 3)) *
        ∑ a ∈ primModTriples d,
          ‖trigPoly3 C f ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2) ≤
      ((Q0 : ℝ) ^ 4) * Delta ^ 2 := by
  have hper_d : ∀ d ∈ Finset.Icc 2 Q0,
      (1 / ((d : ℝ) ^ 3)) *
        ∑ a ∈ primModTriples d,
          ‖trigPoly3 C f ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2 ≤
      ((Q0 : ℝ) ^ 3) * Delta ^ 2 := by
    intro d hd
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd1 : 1 ≤ d := by omega
    have hdQ0 : (d : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).2
    have hex := congClassExcess3_eq_sum_divisors hd1 C f
    have hd_mem : d ∈ d.divisors.filter (fun k => 2 ≤ k) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl d, by omega⟩, hd2⟩
    have hsingle := Finset.single_le_sum
      (f := fun k => ∑ a ∈ primModTriples k,
        ‖trigPoly3 C f ((a.1 : ℝ) / (k : ℝ), (a.2.1 : ℝ) / (k : ℝ), (a.2.2 : ℝ) / (k : ℝ))‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hd_mem
    have hle_ex : (1 / ((d : ℝ) ^ 3)) *
        ∑ a ∈ primModTriples d,
          ‖trigPoly3 C f ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2 ≤
        congClassExcess3 d C f := by
      rw [hex]; exact mul_le_mul_of_nonneg_left hsingle (by positivity)
    have hex_le_diag : congClassExcess3 d C f ≤ congClassDiag3 d C f := by
      unfold congClassExcess3
      have : 0 ≤ (1 / ((d : ℝ) ^ 3)) * ‖∑ n ∈ C, f n‖ ^ 2 := by positivity
      linarith
    have hdiag := congClassDiag3_le_of_discrepancy hd1 C f hDelta (hdisc d hd)
    have hpow : (d : ℝ) ^ 3 ≤ (Q0 : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg d) hdQ0 3
    have hstep := mul_le_mul_of_nonneg_right hpow (sq_nonneg Delta)
    linarith
  calc (∑ d ∈ Finset.Icc 2 Q0, (1 / ((d : ℝ) ^ 3)) *
          ∑ a ∈ primModTriples d,
            ‖trigPoly3 C f ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2)
      ≤ ∑ _d ∈ Finset.Icc 2 Q0, ((Q0 : ℝ) ^ 3) * Delta ^ 2 := Finset.sum_le_sum hper_d
    _ = (((Finset.Icc 2 Q0).card : ℕ) : ℝ) * (((Q0 : ℝ) ^ 3) * Delta ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Q0 : ℝ) * (((Q0 : ℝ) ^ 3) * Delta ^ 2) := by
          have hcard : ((Finset.Icc 2 Q0).card : ℝ) ≤ (Q0 : ℝ) := by
            have hnat : (Finset.Icc 2 Q0).card ≤ Q0 := by rw [Nat.card_Icc]; omega
            exact_mod_cast hnat
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((Q0 : ℝ) ^ 4) * Delta ^ 2 := by ring

/-! ## Section 4: Master General-Modulus Cross-Product Dispersion Bounds -/

/-- **Master `1/q`-Weighted General-Modulus Cross-Product Dispersion Bound**:
    For any `1 <= Q0 <= Q`, `G >= 0`, primitive `C1, C2 subset [-G, G]^3` with small-modulus
    congruence-class discrepancies `Delta1, Delta2` for `2 <= d <= Q0`:
      `sum_{q=1}^Q (1/q) * ||T_q(C1, C2; f) - (phi(q)/q^3) * (sum_{C1} f) * conj(sum_{C2} f)||`
        `<= sqrt(2*Q0^4*Delta1^2 + (1024*Q^3 + 16*(4*pi*G)^3/Q0^3) * L2(C1))`
         `* sqrt(2*Q0^4*Delta2^2 + (1024*Q^3 + 16*(4*pi*G)^3/Q0^3) * L2(C2))`. -/
theorem sum_inv_cross3_dvd_mod_range_le
    (C1 C2 : Finset Vec3Z) (f : Vec3Z → ℂ)
    (hC1_prim : ∀ b ∈ C1, isPrimitive3 b) (hC2_prim : ∀ b ∈ C2, isPrimitive3 b)
    {G : ℝ} (hG : 0 ≤ G)
    (hC1_box : ∀ b ∈ C1, |(b.1 : ℝ)| ≤ G ∧ |(b.2.1 : ℝ)| ≤ G ∧ |(b.2.2 : ℝ)| ≤ G)
    (hC2_box : ∀ b ∈ C2, |(b.1 : ℝ)| ≤ G ∧ |(b.2.1 : ℝ)| ≤ G ∧ |(b.2.2 : ℝ)| ≤ G)
    {Q0 Q : ℕ} (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q)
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
    (∑ q ∈ Finset.Icc 1 Q, (1 / (q : ℝ)) *
      ‖(∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
          f b1 * starRingEnd ℂ (f b2)) -
        ((Nat.totient q : ℂ) / ((q : ℂ) ^ 3)) *
          (∑ b1 ∈ C1, f b1) * starRingEnd ℂ (∑ b2 ∈ C2, f b2)‖) ≤
      Real.sqrt (2 * (Q0 : ℝ) ^ 4 * Delta1 ^ 2 +
        (1024 * (Q : ℝ) ^ 3 + 16 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
          ∑ b ∈ C1, ‖f b‖ ^ 2) *
      Real.sqrt (2 * (Q0 : ℝ) ^ 4 * Delta2 ^ 2 +
        (1024 * (Q : ℝ) ^ 3 + 16 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
          ∑ b ∈ C2, ‖f b‖ ^ 2) := by
  have hper_q : ∀ q ∈ Finset.Icc 1 Q,
      (1 / (q : ℝ)) *
        ‖(∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
            f b1 * starRingEnd ℂ (f b2)) -
          ((Nat.totient q : ℂ) / ((q : ℂ) ^ 3)) *
            (∑ b1 ∈ C1, f b1) * starRingEnd ℂ (∑ b2 ∈ C2, f b2)‖ ≤
      Real.sqrt (congClassExcess3 q C1 f) * Real.sqrt (congClassExcess3 q C2 f) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hbase := norm_sum_cross3_dvd_mod_sub_main_le hq1 C1 C2 hC1_prim hC2_prim f
    have htot_le : (Nat.totient q : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one hq_pos]
      exact_mod_cast Nat.totient_le q
    have hsqrt_mul : Real.sqrt (congClassExcess3 q C1 f * congClassExcess3 q C2 f) =
        Real.sqrt (congClassExcess3 q C1 f) * Real.sqrt (congClassExcess3 q C2 f) :=
      Real.sqrt_mul (congClassExcess3_nonneg hq1 C1 f) _
    calc (1 / (q : ℝ)) *
          ‖(∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
              f b1 * starRingEnd ℂ (f b2)) -
            ((Nat.totient q : ℂ) / ((q : ℂ) ^ 3)) *
              (∑ b1 ∈ C1, f b1) * starRingEnd ℂ (∑ b2 ∈ C2, f b2)‖
        ≤ (1 / (q : ℝ)) * ((Nat.totient q : ℝ) *
            Real.sqrt (congClassExcess3 q C1 f * congClassExcess3 q C2 f)) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = ((Nat.totient q : ℝ) / (q : ℝ)) *
            (Real.sqrt (congClassExcess3 q C1 f) * Real.sqrt (congClassExcess3 q C2 f)) := by
            rw [hsqrt_mul]; ring
      _ ≤ 1 * (Real.sqrt (congClassExcess3 q C1 f) * Real.sqrt (congClassExcess3 q C2 f)) :=
            mul_le_mul_of_nonneg_right htot_le (by positivity)
      _ = Real.sqrt (congClassExcess3 q C1 f) * Real.sqrt (congClassExcess3 q C2 f) := one_mul _
  -- Apply Cauchy-Schwarz over `q in [1, Q]`.
  have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 Q)
    (fun q => Real.sqrt (congClassExcess3 q C1 f))
    (fun q => Real.sqrt (congClassExcess3 q C2 f))
  have hsq1 : (∑ q ∈ Finset.Icc 1 Q, (Real.sqrt (congClassExcess3 q C1 f)) ^ 2) =
      ∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q C1 f :=
    Finset.sum_congr rfl fun q hq => Real.sq_sqrt (congClassExcess3_nonneg (Finset.mem_Icc.mp hq).1 C1 f)
  have hsq2 : (∑ q ∈ Finset.Icc 1 Q, (Real.sqrt (congClassExcess3 q C2 f)) ^ 2) =
      ∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q C2 f :=
    Finset.sum_congr rfl fun q hq => Real.sq_sqrt (congClassExcess3_nonneg (Finset.mem_Icc.mp hq).1 C2 f)
  rw [hsq1, hsq2] at hcs_sq
  have hS1_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q C1 f :=
    Finset.sum_nonneg fun q hq => congClassExcess3_nonneg (Finset.mem_Icc.mp hq).1 C1 f
  have hS2_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q C2 f :=
    Finset.sum_nonneg fun q hq => congClassExcess3_nonneg (Finset.mem_Icc.mp hq).1 C2 f
  have hcs : (∑ q ∈ Finset.Icc 1 Q,
        Real.sqrt (congClassExcess3 q C1 f) * Real.sqrt (congClassExcess3 q C2 f)) ≤
      Real.sqrt (∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q C1 f) *
      Real.sqrt (∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q C2 f) := by
    have hprod_sq : (∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q C1 f) *
        (∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q C2 f) =
        (Real.sqrt (∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q C1 f) *
         Real.sqrt (∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q C2 f)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS1_nn, Real.sq_sqrt hS2_nn]
    rw [hprod_sq] at hcs_sq
    exact le_of_sq_le_sq hcs_sq (by positivity)
  -- Plug in `sum_congClassExcess3_le` + `sum_small_mod_freq_le_of_discrepancy` for `C1` and `C2`.
  have hB1 : (∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q C1 f) ≤
      2 * (Q0 : ℝ) ^ 4 * Delta1 ^ 2 +
        (1024 * (Q : ℝ) ^ 3 + 16 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
          ∑ b ∈ C1, ‖f b‖ ^ 2 := by
    have hls := sum_congClassExcess3_le C1 f hG hC1_box hQ0 hQ0Q
    have hsm := sum_small_mod_freq_le_of_discrepancy C1 f hDelta1 hdisc1
    linarith
  have hB2 : (∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q C2 f) ≤
      2 * (Q0 : ℝ) ^ 4 * Delta2 ^ 2 +
        (1024 * (Q : ℝ) ^ 3 + 16 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
          ∑ b ∈ C2, ‖f b‖ ^ 2 := by
    have hls := sum_congClassExcess3_le C2 f hG hC2_box hQ0 hQ0Q
    have hsm := sum_small_mod_freq_le_of_discrepancy C2 f hDelta2 hdisc2
    linarith
  calc (∑ q ∈ Finset.Icc 1 Q, (1 / (q : ℝ)) *
        ‖(∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
            f b1 * starRingEnd ℂ (f b2)) -
          ((Nat.totient q : ℂ) / ((q : ℂ) ^ 3)) *
            (∑ b1 ∈ C1, f b1) * starRingEnd ℂ (∑ b2 ∈ C2, f b2)‖)
      ≤ ∑ q ∈ Finset.Icc 1 Q,
          Real.sqrt (congClassExcess3 q C1 f) * Real.sqrt (congClassExcess3 q C2 f) :=
          Finset.sum_le_sum hper_q
    _ ≤ Real.sqrt (∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q C1 f) *
        Real.sqrt (∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q C2 f) := hcs
    _ ≤ Real.sqrt (2 * (Q0 : ℝ) ^ 4 * Delta1 ^ 2 +
          (1024 * (Q : ℝ) ^ 3 + 16 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
            ∑ b ∈ C1, ‖f b‖ ^ 2) *
        Real.sqrt (2 * (Q0 : ℝ) ^ 4 * Delta2 ^ 2 +
          (1024 * (Q : ℝ) ^ 3 + 16 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
            ∑ b ∈ C2, ‖f b‖ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hB1) (Real.sqrt_le_sqrt hB2)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- **Unweighted General-Modulus Cross-Product Dispersion Bound**:
    Immediate corollary multiplying `sum_inv_cross3_dvd_mod_range_le` by `Q`. -/
theorem sum_cross3_dvd_mod_range_le
    (C1 C2 : Finset Vec3Z) (f : Vec3Z → ℂ)
    (hC1_prim : ∀ b ∈ C1, isPrimitive3 b) (hC2_prim : ∀ b ∈ C2, isPrimitive3 b)
    {G : ℝ} (hG : 0 ≤ G)
    (hC1_box : ∀ b ∈ C1, |(b.1 : ℝ)| ≤ G ∧ |(b.2.1 : ℝ)| ≤ G ∧ |(b.2.2 : ℝ)| ≤ G)
    (hC2_box : ∀ b ∈ C2, |(b.1 : ℝ)| ≤ G ∧ |(b.2.1 : ℝ)| ≤ G ∧ |(b.2.2 : ℝ)| ≤ G)
    {Q0 Q : ℕ} (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q)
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
    (∑ q ∈ Finset.Icc 1 Q,
      ‖(∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
          f b1 * starRingEnd ℂ (f b2)) -
        ((Nat.totient q : ℂ) / ((q : ℂ) ^ 3)) *
          (∑ b1 ∈ C1, f b1) * starRingEnd ℂ (∑ b2 ∈ C2, f b2)‖) ≤
      (Q : ℝ) *
        Real.sqrt (2 * (Q0 : ℝ) ^ 4 * Delta1 ^ 2 +
          (1024 * (Q : ℝ) ^ 3 + 16 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
            ∑ b ∈ C1, ‖f b‖ ^ 2) *
        Real.sqrt (2 * (Q0 : ℝ) ^ 4 * Delta2 ^ 2 +
          (1024 * (Q : ℝ) ^ 3 + 16 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
            ∑ b ∈ C2, ‖f b‖ ^ 2) := by
  have h1 :
      (∑ q ∈ Finset.Icc 1 Q,
        ‖(∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
            f b1 * starRingEnd ℂ (f b2)) -
          ((Nat.totient q : ℂ) / ((q : ℂ) ^ 3)) *
            (∑ b1 ∈ C1, f b1) * starRingEnd ℂ (∑ b2 ∈ C2, f b2)‖) ≤
      (Q : ℝ) * ∑ q ∈ Finset.Icc 1 Q, (1 / (q : ℝ)) *
        ‖(∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
            f b1 * starRingEnd ℂ (f b2)) -
          ((Nat.totient q : ℂ) / ((q : ℂ) ^ 3)) *
            (∑ b1 ∈ C1, f b1) * starRingEnd ℂ (∑ b2 ∈ C2, f b2)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqQ : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have h1le : (1 : ℝ) ≤ (Q : ℝ) * (1 / (q : ℝ)) := by
      rw [mul_one_div, one_le_div hq_pos]; exact hqQ
    have hmul := mul_le_mul_of_nonneg_right h1le
      (norm_nonneg ((∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
          f b1 * starRingEnd ℂ (f b2)) -
        ((Nat.totient q : ℂ) / ((q : ℂ) ^ 3)) *
          (∑ b1 ∈ C1, f b1) * starRingEnd ℂ (∑ b2 ∈ C2, f b2)))
    linarith [show (Q : ℝ) * (1 / (q : ℝ)) *
        ‖(∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
            f b1 * starRingEnd ℂ (f b2)) -
          ((Nat.totient q : ℂ) / ((q : ℂ) ^ 3)) *
            (∑ b1 ∈ C1, f b1) * starRingEnd ℂ (∑ b2 ∈ C2, f b2)‖ =
        (Q : ℝ) * ((1 / (q : ℝ)) *
        ‖(∑ b1 ∈ C1, ∑ b2 ∈ C2.filter (fun b2 => vec3Dvd (q : ℤ) (cross3 b1 b2)),
            f b1 * starRingEnd ℂ (f b2)) -
          ((Nat.totient q : ℂ) / ((q : ℂ) ^ 3)) *
            (∑ b1 ∈ C1, f b1) * starRingEnd ℂ (∑ b2 ∈ C2, f b2)‖) by ring]
  have hinv := sum_inv_cross3_dvd_mod_range_le C1 C2 f hC1_prim hC2_prim hG hC1_box hC2_box
    hQ0 hQ0Q hDelta1 hDelta2 hdisc1 hdisc2
  have hmul := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg Q)
  linarith [show (Q : ℝ) *
      (Real.sqrt (2 * (Q0 : ℝ) ^ 4 * Delta1 ^ 2 +
        (1024 * (Q : ℝ) ^ 3 + 16 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
          ∑ b ∈ C1, ‖f b‖ ^ 2) *
       Real.sqrt (2 * (Q0 : ℝ) ^ 4 * Delta2 ^ 2 +
        (1024 * (Q : ℝ) ^ 3 + 16 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
          ∑ b ∈ C2, ‖f b‖ ^ 2)) =
      (Q : ℝ) *
      Real.sqrt (2 * (Q0 : ℝ) ^ 4 * Delta1 ^ 2 +
        (1024 * (Q : ℝ) ^ 3 + 16 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
          ∑ b ∈ C1, ‖f b‖ ^ 2) *
      Real.sqrt (2 * (Q0 : ℝ) ^ 4 * Delta2 ^ 2 +
        (1024 * (Q : ℝ) ^ 3 + 16 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
          ∑ b ∈ C2, ‖f b‖ ^ 2) by ring]

end

end HeathBrown2001

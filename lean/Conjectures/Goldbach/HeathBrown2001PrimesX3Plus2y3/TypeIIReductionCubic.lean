import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicGeometryNumbers
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.LargeSieve3D

/-!
# Type II Bilinear Reduction in `Q(2^(1/3))` (Heath-Brown 2001, Sections 11-13)

This module proves the core structural reductions of Heath-Brown (2001), Sections 11-13:
1. **Cross-Product Primitivity (`cross3_ortho_eq_smul_gcd3`)**:
   If `a : Vec3Z` is primitive (`isPrimitive3 a`) and orthogonal to `b1, b2 : Vec3Z`,
   then `v = cross3 b1 b2` satisfies `v = (gcd3 v : Z) • a` or `v = -(gcd3 v : Z) • a`.
   Hence any non-collinear pair `(b1, b2)` has at most 2 primitive common orthogonal vectors.
2. **Type II Cauchy-Schwarz Reduction (`typeII_ortho_cauchy_schwarz`)**:
   Bounds `||∑_{a in U} ∑_{b in V, a·b = 0} c a * f b||^2` by
   `(∑_{a in U} ||c a||^2) * Re(∑_{b1, b2 in V} f b1 * conj(f b2) * #{a in U : a·b1 = 0, a·b2 = 0})`.
3. **3D Additive Character Orthogonality (`sum_eChar_cube_eq_ite`)** and
   **Primitive Rational Decomposition (`sum_cube_eq_sum_divisors_prim`)**.
4. **3D Congruence-Class Variance Identity (`sum_sq_congruence_classes_3d`)** and
   **3D Large Sieve Tail Bound (`large_sieve_3d_primitive_range`)** via `large_sieve_3d_rational`.
-/

namespace HeathBrown2001

noncomputable section

/-! ### 1. `gcd3` and Cross-Product Primitivity (Section 11) -/

/-- Greatest common divisor of the three coordinates of `v : Vec3Z`. -/
def gcd3 (v : Vec3Z) : ℕ :=
  Nat.gcd v.1.natAbs (Nat.gcd v.2.1.natAbs v.2.2.natAbs)

lemma gcd3_eq_one_iff_isPrimitive3 (v : Vec3Z) :
    gcd3 v = 1 ↔ isPrimitive3 v := Iff.rfl

lemma gcd3_smul (k : ℤ) (v : Vec3Z) :
    gcd3 (k * v.1, k * v.2.1, k * v.2.2) = k.natAbs * gcd3 v := by
  unfold gcd3
  simp only [Int.natAbs_mul, Nat.gcd_mul_left]

lemma gcd3_dvd_coords (v : Vec3Z) :
    ((gcd3 v : ℕ) : ℤ) ∣ v.1 ∧ ((gcd3 v : ℕ) : ℤ) ∣ v.2.1 ∧ ((gcd3 v : ℕ) : ℤ) ∣ v.2.2 := by
  unfold gcd3
  have h1 : Nat.gcd v.1.natAbs (Nat.gcd v.2.1.natAbs v.2.2.natAbs) ∣ v.1.natAbs :=
    Nat.gcd_dvd_left _ _
  have h23 : Nat.gcd v.1.natAbs (Nat.gcd v.2.1.natAbs v.2.2.natAbs) ∣
      Nat.gcd v.2.1.natAbs v.2.2.natAbs := Nat.gcd_dvd_right _ _
  have h2 : Nat.gcd v.1.natAbs (Nat.gcd v.2.1.natAbs v.2.2.natAbs) ∣ v.2.1.natAbs :=
    dvd_trans h23 (Nat.gcd_dvd_left _ _)
  have h3 : Nat.gcd v.1.natAbs (Nat.gcd v.2.1.natAbs v.2.2.natAbs) ∣ v.2.2.natAbs :=
    dvd_trans h23 (Nat.gcd_dvd_right _ _)
  exact ⟨Int.natCast_dvd.mpr h1, Int.natCast_dvd.mpr h2, Int.natCast_dvd.mpr h3⟩

/-- Vector triple product identity: `a × (b1 × b2) = (a · b2) b1 - (a · b1) b2`. -/
lemma cross3_cross3 (a b1 b2 : Vec3Z) :
    cross3 a (cross3 b1 b2) =
      (dot3 a b2 * b1.1 - dot3 a b1 * b2.1,
       dot3 a b2 * b1.2.1 - dot3 a b1 * b2.2.1,
       dot3 a b2 * b1.2.2 - dot3 a b1 * b2.2.2) := by
  rcases a with ⟨a1, a2, a3⟩
  rcases b1 with ⟨b11, b12, b13⟩
  rcases b2 with ⟨b21, b22, b23⟩
  unfold cross3 dot3
  simp only [Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- If `a` is primitive and `cross3 a v = (0, 0, 0)`, then `v` is an integer multiple of `a`. -/
theorem exists_smul_of_cross3_eq_zero {a v : Vec3Z} (ha : isPrimitive3 a)
    (hcross : cross3 a v = (0, 0, 0)) :
    ∃ k : ℤ, v = (k * a.1, k * a.2.1, k * a.2.2) := by
  rcases a with ⟨a1, a2, a3⟩
  rcases v with ⟨v1, v2, v3⟩
  unfold cross3 at hcross
  simp only [Prod.mk.injEq] at hcross
  have h12 : a1 * v2 = a2 * v1 := by linarith [hcross.2.2]
  have h13 : a1 * v3 = a3 * v1 := by linarith [hcross.2.1]
  have h23 : a2 * v3 = a3 * v2 := by linarith [hcross.1]
  -- By Bezout's identity from `gcd(|a1|, gcd(|a2|, |a3|)) = 1`, there exist x1, x2, x3 : Z
  -- such that `x1 * a1 + x2 * a2 + x3 * a3 = 1`.
  have hbez : ∃ x1 x2 x3 : ℤ, x1 * a1 + x2 * a2 + x3 * a3 = 1 := by
    have hg : Nat.gcd a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) = 1 := ha
    have h23_eq : (Nat.gcd a2.natAbs a3.natAbs : ℤ) =
        (a2.natAbs : ℤ) * Nat.gcdA a2.natAbs a3.natAbs +
        (a3.natAbs : ℤ) * Nat.gcdB a2.natAbs a3.natAbs :=
      Nat.gcd_eq_gcd_ab a2.natAbs a3.natAbs
    have h123_eq : (Nat.gcd a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) : ℤ) =
        (a1.natAbs : ℤ) * Nat.gcdA a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) +
        (Nat.gcd a2.natAbs a3.natAbs : ℤ) * Nat.gcdB a1.natAbs (Nat.gcd a2.natAbs a3.natAbs) :=
      Nat.gcd_eq_gcd_ab a1.natAbs (Nat.gcd a2.natAbs a3.natAbs)
    rw [hg, Nat.cast_one, h23_eq] at h123_eq
    set u1 : ℤ := Nat.gcdA a1.natAbs (Nat.gcd a2.natAbs a3.natAbs)
    set u2 : ℤ := Nat.gcdA a2.natAbs a3.natAbs * Nat.gcdB a1.natAbs (Nat.gcd a2.natAbs a3.natAbs)
    set u3 : ℤ := Nat.gcdB a2.natAbs a3.natAbs * Nat.gcdB a1.natAbs (Nat.gcd a2.natAbs a3.natAbs)
    have hsign : ∀ z : ℤ, ∃ s : ℤ, s * z = (z.natAbs : ℤ) := by
      intro z
      by_cases hz : 0 ≤ z
      · exact ⟨1, by rw [one_mul, Int.natAbs_of_nonneg hz]⟩
      · exact ⟨-1, by
          have hlt : z < 0 := not_le.mp hz
          rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos hlt.le]⟩
    obtain ⟨s1, hs1⟩ := hsign a1
    obtain ⟨s2, hs2⟩ := hsign a2
    obtain ⟨s3, hs3⟩ := hsign a3
    refine ⟨u1 * s1, u2 * s2, u3 * s3, ?_⟩
    have hcomb : u1 * s1 * a1 + u2 * s2 * a2 + u3 * s3 * a3 =
        (a1.natAbs : ℤ) * u1 + (a2.natAbs : ℤ) * u2 + (a3.natAbs : ℤ) * u3 := by
      rw [mul_assoc u1, hs1, mul_assoc u2, hs2, mul_assoc u3, hs3]; ring
    rw [hcomb]
    linear_combination -h123_eq
  obtain ⟨x1, x2, x3, hlin⟩ := hbez
  refine ⟨x1 * v1 + x2 * v2 + x3 * v3, ?_⟩
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · calc v1 = (x1 * a1 + x2 * a2 + x3 * a3) * v1 := by rw [hlin, one_mul]
      _ = x1 * a1 * v1 + x2 * (a2 * v1) + x3 * (a3 * v1) := by ring
      _ = x1 * a1 * v1 + x2 * (a1 * v2) + x3 * (a1 * v3) := by rw [← h12, ← h13]
      _ = (x1 * v1 + x2 * v2 + x3 * v3) * a1 := by ring
  · calc v2 = (x1 * a1 + x2 * a2 + x3 * a3) * v2 := by rw [hlin, one_mul]
      _ = x1 * (a1 * v2) + x2 * a2 * v2 + x3 * (a3 * v2) := by ring
      _ = x1 * (a2 * v1) + x2 * a2 * v2 + x3 * (a2 * v3) := by rw [h12, ← h23]
      _ = (x1 * v1 + x2 * v2 + x3 * v3) * a2 := by ring
  · calc v3 = (x1 * a1 + x2 * a2 + x3 * a3) * v3 := by rw [hlin, one_mul]
      _ = x1 * (a1 * v3) + x2 * (a2 * v3) + x3 * a3 * v3 := by ring
      _ = x1 * (a3 * v1) + x2 * (a3 * v2) + x3 * a3 * v3 := by rw [h13, h23]
      _ = (x1 * v1 + x2 * v2 + x3 * v3) * a3 := by ring

/-- **Heath-Brown (2001) Section 11 Cross-Product Identity**:
    If `a` is primitive and orthogonal to both `b1` and `b2`, then `v = cross3 b1 b2`
    satisfies `v = (gcd3 v : Z) • a` or `v = -(gcd3 v : Z) • a`. -/
theorem cross3_ortho_eq_smul_gcd3 {a b1 b2 : Vec3Z} (ha : isPrimitive3 a)
    (h1 : dot3 a b1 = 0) (h2 : dot3 a b2 = 0) :
    let v := cross3 b1 b2
    v = ((gcd3 v : ℤ) * a.1, (gcd3 v : ℤ) * a.2.1, (gcd3 v : ℤ) * a.2.2) ∨
    v = (-(gcd3 v : ℤ) * a.1, -(gcd3 v : ℤ) * a.2.1, -(gcd3 v : ℤ) * a.2.2) := by
  intro v
  have hcross : cross3 a v = (0, 0, 0) := by
    dsimp only [v]
    rw [cross3_cross3, h1, h2]
    simp
  obtain ⟨k, hk⟩ := exists_smul_of_cross3_eq_zero ha hcross
  have hgcd : gcd3 v = k.natAbs := by
    rw [hk, gcd3_smul, (gcd3_eq_one_iff_isPrimitive3 a).mpr ha, mul_one]
  rw [hgcd]
  rcases Int.natAbs_eq k with hpos | hneg
  · left; rw [← hpos]; exact hk
  · right
    have hk' : k = -(k.natAbs : ℤ) := by linarith
    rw [← hk']; exact hk

/-- For any non-collinear pair `(b1, b2)` (i.e. `cross3 b1 b2 ≠ (0, 0, 0)`),
    any two primitive vectors orthogonal to both `b1` and `b2` are equal up to sign. -/
theorem primitive_ortho_pair_eq_or_neg {a1 a2 b1 b2 : Vec3Z}
    (ha1 : isPrimitive3 a1) (ha2 : isPrimitive3 a2)
    (h11 : dot3 a1 b1 = 0) (h12 : dot3 a1 b2 = 0)
    (h21 : dot3 a2 b1 = 0) (h22 : dot3 a2 b2 = 0)
    (hne : cross3 b1 b2 ≠ (0, 0, 0)) :
    a1 = a2 ∨ a1 = (-a2.1, -a2.2.1, -a2.2.2) := by
  set v := cross3 b1 b2
  have hg_pos : 0 < gcd3 v := by
    by_contra h0
    have hge : gcd3 v = 0 := Nat.eq_zero_of_not_pos h0
    have hd := gcd3_dvd_coords v
    rw [hge, Nat.cast_zero] at hd
    have h1 : v.1 = 0 := zero_dvd_iff.mp hd.1
    have h2 : v.2.1 = 0 := zero_dvd_iff.mp hd.2.1
    have h3 : v.2.2 = 0 := zero_dvd_iff.mp hd.2.2
    apply hne
    rcases v with ⟨x, y, z⟩
    simp only at h1 h2 h3
    subst h1; subst h2; subst h3; rfl
  have hg_ne : (gcd3 v : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hg_pos.ne'
  have hv1 := cross3_ortho_eq_smul_gcd3 ha1 h11 h12
  have hv2 := cross3_ortho_eq_smul_gcd3 ha2 h21 h22
  rcases a1 with ⟨x1, y1, z1⟩
  rcases a2 with ⟨x2, y2, z2⟩
  rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2 <;>
    (have heq := h1.symm.trans h2
     simp only [Prod.mk.injEq] at heq ⊢)
  · left
    exact ⟨mul_left_cancel₀ hg_ne heq.1, mul_left_cancel₀ hg_ne heq.2.1, mul_left_cancel₀ hg_ne heq.2.2⟩
  · right
    have heq' : (gcd3 v : ℤ) * x1 = (gcd3 v : ℤ) * (-x2) ∧
        (gcd3 v : ℤ) * y1 = (gcd3 v : ℤ) * (-y2) ∧
        (gcd3 v : ℤ) * z1 = (gcd3 v : ℤ) * (-z2) := ⟨by linarith, by linarith, by linarith⟩
    exact ⟨mul_left_cancel₀ hg_ne heq'.1, mul_left_cancel₀ hg_ne heq'.2.1, mul_left_cancel₀ hg_ne heq'.2.2⟩
  · right
    have heq' : (gcd3 v : ℤ) * x1 = (gcd3 v : ℤ) * (-x2) ∧
        (gcd3 v : ℤ) * y1 = (gcd3 v : ℤ) * (-y2) ∧
        (gcd3 v : ℤ) * z1 = (gcd3 v : ℤ) * (-z2) := ⟨by linarith, by linarith, by linarith⟩
    exact ⟨mul_left_cancel₀ hg_ne heq'.1, mul_left_cancel₀ hg_ne heq'.2.1, mul_left_cancel₀ hg_ne heq'.2.2⟩
  · left
    have heq' : (gcd3 v : ℤ) * x1 = (gcd3 v : ℤ) * x2 ∧
        (gcd3 v : ℤ) * y1 = (gcd3 v : ℤ) * y2 ∧
        (gcd3 v : ℤ) * z1 = (gcd3 v : ℤ) * z2 := ⟨by linarith, by linarith, by linarith⟩
    exact ⟨mul_left_cancel₀ hg_ne heq'.1, mul_left_cancel₀ hg_ne heq'.2.1, mul_left_cancel₀ hg_ne heq'.2.2⟩

/-- Any finite set of primitive vectors contains at most 2 elements orthogonal to a non-collinear pair. -/
theorem card_primitive_ortho_pair_le_two (U : Finset Vec3Z)
    (hU : ∀ a ∈ U, isPrimitive3 a) {b1 b2 : Vec3Z} (hne : cross3 b1 b2 ≠ (0, 0, 0)) :
    (U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card ≤ 2 := by
  set S := U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0
  by_cases hemp : S = ∅
  · rw [hemp]; simp
  · obtain ⟨a0, ha0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have ha0' := Finset.mem_filter.mp ha0
    have hsub : S ⊆ {a0, (-a0.1, -a0.2.1, -a0.2.2)} := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      have h := primitive_ortho_pair_eq_or_neg (hU a ha'.1) (hU a0 ha0'.1)
        ha'.2.1 ha'.2.2 ha0'.2.1 ha0'.2.2 hne
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact h
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-! ### 2. Type II Cauchy-Schwarz Reduction (Section 11) -/

/-- **Type II Bilinear Cauchy-Schwarz Reduction**:
    For any finite sets `U, V : Finset Vec3Z` and weights `c, f : Vec3Z -> C`,
    `||∑_{a in U} ∑_{b in V, a·b = 0} c a * f b||^2
      <= (∑_{a in U} ||c a||^2) * Re(∑_{b1 in V} ∑_{b2 in V} f b1 * conj(f b2) *
            #{a in U : a·b1 = 0 ∧ a·b2 = 0})`. -/
theorem typeII_ortho_cauchy_schwarz (U V : Finset Vec3Z) (c f : Vec3Z → ℂ) :
    ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖ ^ 2 ≤
      (∑ a ∈ U, ‖c a‖ ^ 2) *
        (∑ b1 ∈ V, ∑ b2 ∈ V,
          f b1 * starRingEnd ℂ (f b2) *
            ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)).re := by
  have hcs : ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖ ^ 2 ≤
      (∑ a ∈ U, ‖c a‖ ^ 2) *
        ∑ a ∈ U, ‖∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖ ^ 2 := by
    have htri : ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖ ≤
        ∑ a ∈ U, ‖c a‖ * ‖∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖ := by
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro a _; rw [norm_mul]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq U (fun a => ‖c a‖)
      (fun a => ‖∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖))
  have hexpand :
      ((∑ a ∈ U, ‖∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖ ^ 2 : ℝ) : ℂ) =
      ∑ b1 ∈ V, ∑ b2 ∈ V,
        f b1 * starRingEnd ℂ (f b2) *
          ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ) := by
    push_cast
    have hinner : ∀ a ∈ U,
        ((‖∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖ : ℂ) ^ 2) =
        ∑ b1 ∈ V, ∑ b2 ∈ V,
          if dot3 a b1 = 0 ∧ dot3 a b2 = 0 then f b1 * starRingEnd ℂ (f b2) else 0 := by
      intro a _
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b1 _
      by_cases hb1 : dot3 a b1 = 0
      · simp only [hb1, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro b2 _
        by_cases hb2 : dot3 a b2 = 0 <;> simp [hb2]
      · simp [hb1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b2 _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hre : (∑ a ∈ U, ‖∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖ ^ 2) =
      (∑ b1 ∈ V, ∑ b2 ∈ V,
        f b1 * starRingEnd ℂ (f b2) *
          ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)).re := by
    rw [← hexpand, Complex.ofReal_re]
  rw [← hre]
  exact hcs


/-! ### 3. 3D Additive Character Orthogonality and Primitive Decomposition (Sections 12-13) -/

/-- 1D finite additive character orthogonality on `Z / q Z`. -/
theorem sum_eChar_range_eq_ite {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    ∑ a ∈ Finset.range q, eChar (((a : ℝ) / (q : ℝ)) * (m : ℝ)) =
      if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
  by_cases hd : (q : ℤ) ∣ m
  · simp only [hd, ↓reduceIte]
    rcases hd with ⟨k, rfl⟩
    have hterm : ∀ a ∈ Finset.range q, eChar (((a : ℝ) / (q : ℝ)) * (((q : ℤ) * k : ℤ) : ℝ)) = 1 := by
      intro a _
      have harg : ((a : ℝ) / (q : ℝ)) * (((q : ℤ) * k : ℤ) : ℝ) = (((a : ℤ) * k : ℤ) : ℝ) := by
        push_cast; field_simp [hqne]
      rw [harg, eChar_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hd, ↓reduceIte]
    set z : ℂ := eChar ((m : ℝ) / (q : ℝ))
    have hpow : ∀ a : ℕ, eChar (((a : ℝ) / (q : ℝ)) * (m : ℝ)) = z ^ a := by
      intro a
      dsimp only [z, eChar]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hsum : ∑ a ∈ Finset.range q, eChar (((a : ℝ) / (q : ℝ)) * (m : ℝ)) =
        ∑ a ∈ Finset.range q, z ^ a :=
      Finset.sum_congr rfl fun a _ => hpow a
    rw [hsum]
    have hz_ne : z ≠ 1 := by
      intro hz1
      dsimp only [z, eChar] at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨k, hk⟩
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero (by norm_num) hpiC) Complex.I_ne_zero
      have hk' : (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc 2 * (Real.pi : ℂ) * Complex.I * (((m : ℝ) / (q : ℝ) : ℝ) : ℂ)
            = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
          _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
      have hreal : (m : ℝ) / (q : ℝ) = (k : ℝ) := by
        have := congrArg Complex.re hk'
        simpa using this
      have hmulR : (m : ℝ) = (q : ℝ) * (k : ℝ) := by
        field_simp [hqne] at hreal; linarith
      have hmulZ : m = (q : ℤ) * k := by exact_mod_cast hmulR
      exact hd ⟨k, hmulZ⟩
    rw [geom_sum_eq hz_ne]
    have hzq : z ^ q = 1 := by
      rw [← hpow q]
      have harg : ((q : ℝ) / (q : ℝ)) * (m : ℝ) = (m : ℝ) := by field_simp [hqne]
      rw [harg, eChar_int]
    rw [hzq, sub_self, zero_div]

/-- 3D finite additive character orthogonality on `(Z / q Z)^3`. -/
theorem sum_eChar_cube_eq_ite {q : ℕ} (hq : 1 ≤ q) (v : Vec3Z) :
    ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
      eChar (((a1 : ℝ) / (q : ℝ)) * (v.1 : ℝ) +
             ((a2 : ℝ) / (q : ℝ)) * (v.2.1 : ℝ) +
             ((a3 : ℝ) / (q : ℝ)) * (v.2.2 : ℝ)) =
      if (q : ℤ) ∣ v.1 ∧ (q : ℤ) ∣ v.2.1 ∧ (q : ℤ) ∣ v.2.2 then ((q : ℂ) ^ 3) else 0 := by
  have hfac :
      ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
        eChar (((a1 : ℝ) / (q : ℝ)) * (v.1 : ℝ) +
               ((a2 : ℝ) / (q : ℝ)) * (v.2.1 : ℝ) +
               ((a3 : ℝ) / (q : ℝ)) * (v.2.2 : ℝ)) =
      (∑ a1 ∈ Finset.range q, eChar (((a1 : ℝ) / (q : ℝ)) * (v.1 : ℝ))) *
      (∑ a2 ∈ Finset.range q, eChar (((a2 : ℝ) / (q : ℝ)) * (v.2.1 : ℝ))) *
      (∑ a3 ∈ Finset.range q, eChar (((a3 : ℝ) / (q : ℝ)) * (v.2.2 : ℝ))) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a1 _
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a2 _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a3 _
    rw [eChar_add, eChar_add]
    ring
  rw [hfac, sum_eChar_range_eq_ite hq v.1, sum_eChar_range_eq_ite hq v.2.1,
      sum_eChar_range_eq_ite hq v.2.2]
  by_cases h1 : (q : ℤ) ∣ v.1 <;> by_cases h2 : (q : ℤ) ∣ v.2.1 <;> by_cases h3 : (q : ℤ) ∣ v.2.2 <;>
    simp [h1, h2, h3, pow_three, mul_assoc]

/-- Primitive residue triples `(a1, a2, a3)` modulo `q` with `gcd(a1, a2, a3, q) = 1`. -/
def primModTriples (q : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (((Finset.range q ×ˢ Finset.range q) ×ˢ Finset.range q).image
    fun t => (t.1.1, t.1.2, t.2)).filter
    fun a => Nat.gcd a.1 (Nat.gcd a.2.1 (Nat.gcd a.2.2 q)) = 1

lemma mem_primModTriples {q : ℕ} {a : ℕ × ℕ × ℕ} :
    a ∈ primModTriples q ↔
      a.1 < q ∧ a.2.1 < q ∧ a.2.2 < q ∧
      Nat.gcd a.1 (Nat.gcd a.2.1 (Nat.gcd a.2.2 q)) = 1 := by
  unfold primModTriples
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨b1, b2⟩, b3⟩, ⟨⟨hb1, hb2⟩, hb3⟩, heq⟩, hgcd⟩
    rcases a with ⟨a1, a2, a3⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    exact ⟨hb1, hb2, hb3, hgcd⟩
  · rintro ⟨h1, h2, h3, hgcd⟩
    exact ⟨⟨((a.1, a.2.1), a.2.2), ⟨⟨h1, h2⟩, h3⟩, by rcases a with ⟨x, y, z⟩; rfl⟩, hgcd⟩

/-- **Primitive Rational Decomposition**:
    Every sum over `(a1, a2, a3) in [0, q)^3` of a function of `(a1/q, a2/q, a3/q)`
    decomposes uniquely over divisors `d | q` and primitive triples `(b1, b2, b3) mod d`. -/
theorem sum_cube_eq_sum_divisors_prim {q : ℕ} (hq : 1 ≤ q) (F : ℝ × ℝ × ℝ → ℝ) :
    ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
      F ((a1 : ℝ) / (q : ℝ), (a2 : ℝ) / (q : ℝ), (a3 : ℝ) / (q : ℝ)) =
      ∑ d ∈ q.divisors, ∑ b ∈ primModTriples d,
        F ((b.1 : ℝ) / (d : ℝ), (b.2.1 : ℝ) / (d : ℝ), (b.2.2 : ℝ) / (d : ℝ)) := by
  have hq0 : q ≠ 0 := by omega
  let S : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.range q ×ˢ Finset.range q) ×ˢ Finset.range q).image fun t => (t.1.1, t.1.2, t.2)
  let T : Finset (ℕ × ℕ × ℕ × ℕ) :=
    q.divisors.biUnion fun d => (primModTriples d).image fun b => (d, b.1, b.2.1, b.2.2)
  have hLHS :
      ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
        F ((a1 : ℝ) / (q : ℝ), (a2 : ℝ) / (q : ℝ), (a3 : ℝ) / (q : ℝ)) =
      ∑ a ∈ S, F ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ)) := by
    have hinj : Function.Injective (fun t : (ℕ × ℕ) × ℕ => (t.1.1, t.1.2, t.2)) := by
      intro x y h
      rcases x with ⟨⟨x1, x2⟩, x3⟩
      rcases y with ⟨⟨y1, y2⟩, y3⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    dsimp only [S]
    rw [Finset.sum_image (fun x _ y _ h => hinj h), Finset.sum_product, Finset.sum_product]
  have hRHS :
      ∑ d ∈ q.divisors, ∑ b ∈ primModTriples d,
        F ((b.1 : ℝ) / (d : ℝ), (b.2.1 : ℝ) / (d : ℝ), (b.2.2 : ℝ) / (d : ℝ)) =
      ∑ r ∈ T, F ((r.2.1 : ℝ) / (r.1 : ℝ), (r.2.2.1 : ℝ) / (r.1 : ℝ), (r.2.2.2 : ℝ) / (r.1 : ℝ)) := by
    dsimp only [T]
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_image]
      intro b1 _ b2 _ h
      rcases b1 with ⟨x1, x2, x3⟩
      rcases b2 with ⟨y1, y2, y3⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl, rfl⟩; rfl
    · intro d1 _ d2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro r hr1 hr2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hr1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hr2
      simp only [Prod.mk.injEq] at heq
      exact hne heq.1.symm
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun a _ =>
    let g := Nat.gcd a.1 (Nat.gcd a.2.1 (Nat.gcd a.2.2 q))
    (q / g, a.1 / g, a.2.1 / g, a.2.2 / g)) ?_ ?_ ?_ ?_
  · intro a ha
    dsimp only [S] at ha
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
    simp only [Finset.mem_product, Finset.mem_range] at hmem
    set g := Nat.gcd a1 (Nat.gcd a2 (Nat.gcd a3 q))
    have hg_dvd_q : g ∣ q :=
      dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    have hg_dvd_1 : g ∣ a1 := Nat.gcd_dvd_left _ _
    have hg_dvd_2 : g ∣ a2 := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hg_dvd_3 : g ∣ a3 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_q hq
    have hd_mem : q / g ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hg_dvd_q, hq0⟩
    have hprim : (a1 / g, a2 / g, a3 / g) ∈ primModTriples (q / g) := by
      rw [mem_primModTriples]
      refine ⟨Nat.div_lt_div_of_lt_of_dvd hg_dvd_q hmem.1.1,
              Nat.div_lt_div_of_lt_of_dvd hg_dvd_q hmem.1.2,
              Nat.div_lt_div_of_lt_of_dvd hg_dvd_q hmem.2, ?_⟩
      have hmul_eq : Nat.gcd (a1 / g) (Nat.gcd (a2 / g) (Nat.gcd (a3 / g) (q / g))) * g = 1 * g := by
        rw [one_mul, ← Nat.gcd_mul_right, ← Nat.gcd_mul_right, ← Nat.gcd_mul_right,
            Nat.div_mul_cancel hg_dvd_1, Nat.div_mul_cancel hg_dvd_2,
            Nat.div_mul_cancel hg_dvd_3, Nat.div_mul_cancel hg_dvd_q]
      exact Nat.eq_of_mul_eq_mul_right hg_pos hmul_eq
    dsimp only [T]
    exact Finset.mem_biUnion.mpr ⟨q / g, hd_mem, Finset.mem_image.mpr ⟨(a1 / g, a2 / g, a3 / g), hprim, rfl⟩⟩
  · intro a1 ha1 a2 ha2 heq
    dsimp only at heq
    simp only [Prod.mk.injEq] at heq
    set g1 := Nat.gcd a1.1 (Nat.gcd a1.2.1 (Nat.gcd a1.2.2 q))
    set g2 := Nat.gcd a2.1 (Nat.gcd a2.2.1 (Nat.gcd a2.2.2 q))
    have hg1_dvd_q : g1 ∣ q :=
      dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    have hg2_dvd_q : g2 ∣ q :=
      dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    have hg1_pos : 0 < g1 := Nat.pos_of_dvd_of_pos hg1_dvd_q hq
    have hd1_pos : 0 < q / g1 := Nat.div_pos (Nat.le_of_dvd hq hg1_dvd_q) hg1_pos
    have hg_eq : g1 = g2 := by
      have h1 : (q / g1) * g1 = q := Nat.div_mul_cancel hg1_dvd_q
      have h2 : (q / g2) * g2 = q := Nat.div_mul_cancel hg2_dvd_q
      rw [heq.1] at h1
      have h3 : (q / g2) * g1 = (q / g2) * g2 := by linarith
      rw [← heq.1] at h3
      exact Nat.eq_of_mul_eq_mul_left hd1_pos (by rw [← heq.1] at h2; linarith)
    have h1_dvd1 : g1 ∣ a1.1 := Nat.gcd_dvd_left _ _
    have h2_dvd1 : g1 ∣ a1.2.1 := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have h3_dvd1 : g1 ∣ a1.2.2 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have h1_dvd2 : g2 ∣ a2.1 := Nat.gcd_dvd_left _ _
    have h2_dvd2 : g2 ∣ a2.2.1 := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have h3_dvd2 : g2 ∣ a2.2.2 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hc1 : a1.1 = a2.1 := by
      calc a1.1 = (a1.1 / g1) * g1 := (Nat.div_mul_cancel h1_dvd1).symm
        _ = (a2.1 / g2) * g2 := by rw [heq.2.1, hg_eq]
        _ = a2.1 := Nat.div_mul_cancel h1_dvd2
    have hc2 : a1.2.1 = a2.2.1 := by
      calc a1.2.1 = (a1.2.1 / g1) * g1 := (Nat.div_mul_cancel h2_dvd1).symm
        _ = (a2.2.1 / g2) * g2 := by rw [heq.2.2.1, hg_eq]
        _ = a2.2.1 := Nat.div_mul_cancel h2_dvd2
    have hc3 : a1.2.2 = a2.2.2 := by
      calc a1.2.2 = (a1.2.2 / g1) * g1 := (Nat.div_mul_cancel h3_dvd1).symm
        _ = (a2.2.2 / g2) * g2 := by rw [heq.2.2.2, hg_eq]
        _ = a2.2.2 := Nat.div_mul_cancel h3_dvd2
    rcases a1 with ⟨x1, x2, x3⟩
    rcases a2 with ⟨y1, y2, y3⟩
    simp only at hc1 hc2 hc3
    subst hc1; subst hc2; subst hc3; rfl
  · intro r hr
    dsimp only [T] at hr
    obtain ⟨d, hd, hr'⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hr'
    have hd_dvd : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hb' := mem_primModTriples.mp hb
    set g := q / d
    have hdg : d * g = q := Nat.mul_div_cancel' hd_dvd
    have hg_pos : 0 < g := by
      have : 0 < d * g := by rw [hdg]; exact hq
      exact Nat.pos_of_mul_pos_left this
    refine ⟨(b.1 * g, b.2.1 * g, b.2.2 * g), ?_, ?_⟩
    · dsimp only [S]
      refine Finset.mem_image.mpr ⟨((b.1 * g, b.2.1 * g), b.2.2 * g), ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · calc b.1 * g < d * g := Nat.mul_lt_mul_of_pos_right hb'.1 hg_pos
          _ = q := hdg
      · calc b.2.1 * g < d * g := Nat.mul_lt_mul_of_pos_right hb'.2.1 hg_pos
          _ = q := hdg
      · calc b.2.2 * g < d * g := Nat.mul_lt_mul_of_pos_right hb'.2.2.1 hg_pos
          _ = q := hdg
    · have hgcd_eq : Nat.gcd (b.1 * g) (Nat.gcd (b.2.1 * g) (Nat.gcd (b.2.2 * g) q)) = g := by
        rw [← hdg, Nat.gcd_mul_right, Nat.gcd_mul_right, Nat.gcd_mul_right, hb'.2.2.2, one_mul]
      dsimp only
      rw [hgcd_eq, ← hdg, Nat.mul_div_cancel _ hg_pos, Nat.mul_div_cancel _ hg_pos,
          Nat.mul_div_cancel _ hg_pos, Nat.mul_div_cancel _ hg_pos]
  · intro a ha
    set g := Nat.gcd a.1 (Nat.gcd a.2.1 (Nat.gcd a.2.2 q))
    have hg_dvd_q : g ∣ q :=
      dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    have hg_dvd_1 : g ∣ a.1 := Nat.gcd_dvd_left _ _
    have hg_dvd_2 : g ∣ a.2.1 := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hg_dvd_3 : g ∣ a.2.2 :=
      dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_q hq
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hdiv_eq : ∀ x : ℕ, g ∣ x → ((x / g : ℕ) : ℝ) / ((q / g : ℕ) : ℝ) = (x : ℝ) / (q : ℝ) := by
      intro x hx
      have h1 : ((x / g : ℕ) : ℝ) * (g : ℝ) = (x : ℝ) := by exact_mod_cast Nat.div_mul_cancel hx
      have h2 : ((q / g : ℕ) : ℝ) * (g : ℝ) = (q : ℝ) := by exact_mod_cast Nat.div_mul_cancel hg_dvd_q
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
      have hqg_ne : ((q / g : ℕ) : ℝ) ≠ 0 := by
        intro hz; rw [hz, zero_mul] at h2; exact hq_ne h2.symm
      rw [div_eq_div_iff hqg_ne hq_ne]
      calc ((x / g : ℕ) : ℝ) * (q : ℝ) = ((x / g : ℕ) : ℝ) * (((q / g : ℕ) : ℝ) * (g : ℝ)) := by rw [← h2]
        _ = (((x / g : ℕ) : ℝ) * (g : ℝ)) * ((q / g : ℕ) : ℝ) := by ring
        _ = (x : ℝ) * ((q / g : ℕ) : ℝ) := by rw [h1]
    dsimp only
    rw [hdiv_eq a.1 hg_dvd_1, hdiv_eq a.2.1 hg_dvd_2, hdiv_eq a.2.2 hg_dvd_3]

/-! ### 4. 3D Congruence-Class Variance Identity and Large Sieve Range Bound -/

/-- **3D Congruence-Class Variance Identity**:
    For any `q >= 1`, `I : Finset Vec3Z`, and `c : Vec3Z -> C`,
    the sum of `||trigPoly3 I c (a1/q, a2/q, a3/q)||^2` over `(a1, a2, a3) mod q` equals
    `q^3` times the congruence-class diagonal sum over pairs `(n1, n2)` in `I` congruent mod `q`. -/
theorem sum_sq_congruence_classes_3d {q : ℕ} (hq : 1 ≤ q) (I : Finset Vec3Z) (c : Vec3Z → ℂ) :
    ∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
      ‖trigPoly3 I c ((a1 : ℝ) / (q : ℝ), (a2 : ℝ) / (q : ℝ), (a3 : ℝ) / (q : ℝ))‖ ^ 2 =
      ((q : ℝ) ^ 3) *
        (∑ n1 ∈ I, ∑ n2 ∈ I.filter (fun n2 =>
          (q : ℤ) ∣ (n1.1 - n2.1) ∧ (q : ℤ) ∣ (n1.2.1 - n2.2.1) ∧ (q : ℤ) ∣ (n1.2.2 - n2.2.2)),
          c n1 * starRingEnd ℂ (c n2)).re := by
  have hexpand :
      ((∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
        ‖trigPoly3 I c ((a1 : ℝ) / (q : ℝ), (a2 : ℝ) / (q : ℝ), (a3 : ℝ) / (q : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ((q : ℂ) ^ 3) *
        ∑ n1 ∈ I, ∑ n2 ∈ I.filter (fun n2 =>
          (q : ℤ) ∣ (n1.1 - n2.1) ∧ (q : ℤ) ∣ (n1.2.1 - n2.2.1) ∧ (q : ℤ) ∣ (n1.2.2 - n2.2.2)),
          c n1 * starRingEnd ℂ (c n2) := by
    push_cast
    have hnorm : ∀ a1 a2 a3 : ℕ,
        ((‖trigPoly3 I c ((a1 : ℝ) / (q : ℝ), (a2 : ℝ) / (q : ℝ), (a3 : ℝ) / (q : ℝ))‖ : ℂ) ^ 2) =
        ∑ n1 ∈ I, ∑ n2 ∈ I,
          (c n1 * starRingEnd ℂ (c n2)) *
            eChar (((a1 : ℝ) / (q : ℝ)) * ((n1.1 - n2.1 : ℤ) : ℝ) +
                   ((a2 : ℝ) / (q : ℝ)) * ((n1.2.1 - n2.2.1 : ℤ) : ℝ) +
                   ((a3 : ℝ) / (q : ℝ)) * ((n1.2.2 - n2.2.2 : ℤ) : ℝ)) := by
      intro a1 a2 a3
      rw [← Complex.mul_conj']
      unfold trigPoly3
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro n1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n2 _
      rw [map_mul, ← eChar_neg]
      have harg :
          ((a1 : ℝ) / (q : ℝ) * (n1.1 : ℝ) + (a2 : ℝ) / (q : ℝ) * (n1.2.1 : ℝ) +
            (a3 : ℝ) / (q : ℝ) * (n1.2.2 : ℝ)) +
          -(((a1 : ℝ) / (q : ℝ) * (n2.1 : ℝ) + (a2 : ℝ) / (q : ℝ) * (n2.2.1 : ℝ) +
            (a3 : ℝ) / (q : ℝ) * (n2.2.2 : ℝ))) =
          ((a1 : ℝ) / (q : ℝ)) * ((n1.1 - n2.1 : ℤ) : ℝ) +
          ((a2 : ℝ) / (q : ℝ)) * ((n1.2.1 - n2.2.1 : ℤ) : ℝ) +
          ((a3 : ℝ) / (q : ℝ)) * ((n1.2.2 - n2.2.2 : ℤ) : ℝ) := by
        push_cast; ring
      calc c n1 * eChar ((a1 : ℝ) / (q : ℝ) * (n1.1 : ℝ) + (a2 : ℝ) / (q : ℝ) * (n1.2.1 : ℝ) +
              (a3 : ℝ) / (q : ℝ) * (n1.2.2 : ℝ)) *
            (starRingEnd ℂ (c n2) * eChar (-((a1 : ℝ) / (q : ℝ) * (n2.1 : ℝ) +
              (a2 : ℝ) / (q : ℝ) * (n2.2.1 : ℝ) + (a3 : ℝ) / (q : ℝ) * (n2.2.2 : ℝ))))
          = (c n1 * starRingEnd ℂ (c n2)) *
              (eChar ((a1 : ℝ) / (q : ℝ) * (n1.1 : ℝ) + (a2 : ℝ) / (q : ℝ) * (n1.2.1 : ℝ) +
                (a3 : ℝ) / (q : ℝ) * (n1.2.2 : ℝ)) *
               eChar (-((a1 : ℝ) / (q : ℝ) * (n2.1 : ℝ) + (a2 : ℝ) / (q : ℝ) * (n2.2.1 : ℝ) +
                (a3 : ℝ) / (q : ℝ) * (n2.2.2 : ℝ)))) := by ring
        _ = (c n1 * starRingEnd ℂ (c n2)) *
              eChar (((a1 : ℝ) / (q : ℝ)) * ((n1.1 - n2.1 : ℤ) : ℝ) +
                     ((a2 : ℝ) / (q : ℝ)) * ((n1.2.1 - n2.2.1 : ℤ) : ℝ) +
                     ((a3 : ℝ) / (q : ℝ)) * ((n1.2.2 - n2.2.2 : ℤ) : ℝ)) := by
            rw [← eChar_add, harg]
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    have hswap1 : ∀ a1 : ℕ,
        ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
          ∑ n1 ∈ I, ∑ n2 ∈ I,
            (c n1 * starRingEnd ℂ (c n2)) *
              eChar (((a1 : ℝ) / (q : ℝ)) * ((n1.1 - n2.1 : ℤ) : ℝ) +
                     ((a2 : ℝ) / (q : ℝ)) * ((n1.2.1 - n2.2.1 : ℤ) : ℝ) +
                     ((a3 : ℝ) / (q : ℝ)) * ((n1.2.2 - n2.2.2 : ℤ) : ℝ)) =
        ∑ n1 ∈ I, ∑ n2 ∈ I, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
          (c n1 * starRingEnd ℂ (c n2)) *
            eChar (((a1 : ℝ) / (q : ℝ)) * ((n1.1 - n2.1 : ℤ) : ℝ) +
                   ((a2 : ℝ) / (q : ℝ)) * ((n1.2.1 - n2.2.1 : ℤ) : ℝ) +
                   ((a3 : ℝ) / (q : ℝ)) * ((n1.2.2 - n2.2.2 : ℤ) : ℝ)) := by
      intro a1
      have hinner2 : ∀ a2 : ℕ,
          ∑ a3 ∈ Finset.range q, ∑ n1 ∈ I, ∑ n2 ∈ I,
            (c n1 * starRingEnd ℂ (c n2)) *
              eChar (((a1 : ℝ) / (q : ℝ)) * ((n1.1 - n2.1 : ℤ) : ℝ) +
                     ((a2 : ℝ) / (q : ℝ)) * ((n1.2.1 - n2.2.1 : ℤ) : ℝ) +
                     ((a3 : ℝ) / (q : ℝ)) * ((n1.2.2 - n2.2.2 : ℤ) : ℝ)) =
          ∑ n1 ∈ I, ∑ n2 ∈ I, ∑ a3 ∈ Finset.range q,
            (c n1 * starRingEnd ℂ (c n2)) *
              eChar (((a1 : ℝ) / (q : ℝ)) * ((n1.1 - n2.1 : ℤ) : ℝ) +
                     ((a2 : ℝ) / (q : ℝ)) * ((n1.2.1 - n2.2.1 : ℤ) : ℝ) +
                     ((a3 : ℝ) / (q : ℝ)) * ((n1.2.2 - n2.2.2 : ℤ) : ℝ)) := by
        intro a2
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro n1 _
        rw [Finset.sum_comm]
      simp_rw [hinner2]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n1 _
      rw [Finset.sum_comm]
    -- Simpler: swap outer a1 after applying hswap1
    have hstep1 :
        ∑ a2 ∈ Finset.range q, ∑ a1 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
          ∑ n1 ∈ I, ∑ n2 ∈ I,
            (c n1 * starRingEnd ℂ (c n2)) *
              eChar (((a1 : ℝ) / (q : ℝ)) * ((n1.1 - n2.1 : ℤ) : ℝ) +
                     ((a2 : ℝ) / (q : ℝ)) * ((n1.2.1 - n2.2.1 : ℤ) : ℝ) +
                     ((a3 : ℝ) / (q : ℝ)) * ((n1.2.2 - n2.2.2 : ℤ) : ℝ)) =
        ∑ n1 ∈ I, ∑ n2 ∈ I,
          (c n1 * starRingEnd ℂ (c n2)) *
            (∑ a1 ∈ Finset.range q, ∑ a2 ∈ Finset.range q, ∑ a3 ∈ Finset.range q,
              eChar (((a1 : ℝ) / (q : ℝ)) * ((n1.1 - n2.1 : ℤ) : ℝ) +
                     ((a2 : ℝ) / (q : ℝ)) * ((n1.2.1 - n2.2.1 : ℤ) : ℝ) +
                     ((a3 : ℝ) / (q : ℝ)) * ((n1.2.2 - n2.2.2 : ℤ) : ℝ))) := by
      rw [Finset.sum_comm]
      simp_rw [hswap1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n2 _
      simp_rw [Finset.mul_sum]
    rw [hstep1]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n1 _
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro n2 _
    have horth := sum_eChar_cube_eq_ite hq (n1.1 - n2.1, n1.2.1 - n2.2.1, n1.2.2 - n2.2.2)
    dsimp only at horth
    rw [horth]
    split_ifs <;> ring
  have hre := congrArg Complex.re hexpand
  simp only [Complex.ofReal_re] at hre
  have hcast : (((q : ℂ) ^ 3) : ℂ) = (((q : ℝ) ^ 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul] at hre
  exact hre

/-- **3D Large Sieve over a Tail Range `Q0 < q <= Q` (Heath-Brown Section 13)**:
    Immediate corollary of `large_sieve_3d_rational` (Lemma 13.1) restricted to moduli
    `q in [Q0 + 1, Q]`. -/
theorem large_sieve_3d_primitive_range (I : Finset Vec3Z) (c : Vec3Z → ℂ)
    {N : ℝ} (hN : 0 ≤ N)
    (hI : ∀ n ∈ I, |(n.1 : ℝ)| ≤ N ∧ |(n.2.1 : ℝ)| ≤ N ∧ |(n.2.2 : ℝ)| ≤ N)
    (Q0 Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc (Q0 + 1) Q, ∑ a ∈ primModTriples q,
      ‖trigPoly3 I c ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ))‖ ^ 2 ≤
      ((Q : ℝ) ^ 2 + 4 * Real.pi * N) ^ 3 * ∑ n ∈ I, ‖c n‖ ^ 2 := by
  let S : Finset (ℕ × ℕ × ℕ × ℕ) :=
    (Finset.Icc (Q0 + 1) Q).biUnion fun q =>
      (primModTriples q).image fun a => (q, a.1, a.2.1, a.2.2)
  have hS_sub : S ⊆ primRationalTriples Q := by
    intro r hr
    obtain ⟨q, hq, hr'⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr'
    have hq' := Finset.mem_Icc.mp hq
    have ha' := mem_primModTriples.mp ha
    unfold primRationalTriples
    rw [Finset.mem_filter]
    refine ⟨?_, ha'.2.2.2⟩
    refine Finset.mem_biUnion.mpr ⟨q, Finset.mem_Icc.mpr ⟨by omega, hq'.2⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨((a.1, a.2.1), a.2.2), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨⟨ha'.1, ha'.2.1⟩, ha'.2.2.1⟩
  have hsum_eq :
      ∑ q ∈ Finset.Icc (Q0 + 1) Q, ∑ a ∈ primModTriples q,
        ‖trigPoly3 I c ((a.1 : ℝ) / (q : ℝ), (a.2.1 : ℝ) / (q : ℝ), (a.2.2 : ℝ) / (q : ℝ))‖ ^ 2 =
      ∑ r ∈ S,
        ‖trigPoly3 I c ((r.2.1 : ℝ) / (r.1 : ℝ), (r.2.2.1 : ℝ) / (r.1 : ℝ), (r.2.2.2 : ℝ) / (r.1 : ℝ))‖ ^ 2 := by
    dsimp only [S]
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl; intro q _
      rw [Finset.sum_image]
      intro a1 _ a2 _ h
      rcases a1 with ⟨x1, x2, x3⟩
      rcases a2 with ⟨y1, y2, y3⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl, rfl⟩; rfl
    · intro q1 _ q2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro r hr1 hr2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hr1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hr2
      simp only [Prod.mk.injEq] at heq
      exact hne heq.1.symm
  rw [hsum_eq]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun r => ‖trigPoly3 I c ((r.2.1 : ℝ) / (r.1 : ℝ), (r.2.2.1 : ℝ) / (r.1 : ℝ), (r.2.2.2 : ℝ) / (r.1 : ℝ))‖ ^ 2)
    hS_sub (fun _ _ _ => sq_nonneg _)
  exact hle.trans (large_sieve_3d_rational I c hN hI Q hQ)

end

end HeathBrown2001

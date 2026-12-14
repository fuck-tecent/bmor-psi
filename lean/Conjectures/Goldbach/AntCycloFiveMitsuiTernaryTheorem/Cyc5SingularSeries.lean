import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Torus
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5SingularSeries1

/-!
# Obstruction-Free Singular Series for `Cyc5` (Part 2)

Proves exact prime-modulus evaluation `1 + sing_term p z` via PID factorization and finite
local ring counting, reality `(sing_series Q z).im = 0`, and uniform strict positivity
`(1 / 10 : ℝ) ≤ (sing_series Q z).re` for all `Q ≥ 10 ^ 10` and all `z : Cyc5`.
-/

namespace Cyc5Mitsui

open Complex Real Finset

/-! ### Section 4: Exact Prime-Modulus Evaluation via PID Factorization and Finite Local Rings -/

lemma sing_prime_two : Prime (2 : Cyc5) := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have h := (isUnit_iff_cyc5Norm_eq_one 2).mp hu
    have h2 : cyc5Norm (2 : Cyc5) = 16 := by simpa using cyc5Norm_natCast 2
    omega
  · intro a b hab
    have hnorm : cyc5Norm a * cyc5Norm b = 16 := by
      rw [← cyc5Norm_mul, ← hab]; simpa using cyc5Norm_natCast 2
    by_cases ha : IsUnit a
    · exact Or.inl ha
    · right
      have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_mul] at hab; exact (by decide : (2 : Cyc5) ≠ 0) hab
      have h5 := five_le_cyc5Norm_of_not_isUnit ha0 ha
      have ha_dvd : cyc5Norm a ∣ 16 := ⟨cyc5Norm b, hnorm.symm⟩
      have h2_dvd : 2 ∣ cyc5Norm a := by
        rcases (Nat.dvd_prime_pow Nat.prime_two).mp
          (show cyc5Norm a ∣ 2 ^ 4 by simpa using ha_dvd) with ⟨i, hi, heq⟩
        have hi0 : i ≠ 0 := by intro h0; rw [h0, pow_zero] at heq; omega
        rw [heq]; exact dvd_pow_self 2 hi0
      have h16 := sixteen_dvd_norm_of_two_dvd_norm a h2_dvd
      have ha16 : cyc5Norm a = 16 := Nat.dvd_antisymm ha_dvd h16
      rw [ha16] at hnorm
      have hb1 : cyc5Norm b = 1 := by omega
      exact (isUnit_iff_cyc5Norm_eq_one b).mpr hb1

lemma sing_three_dvd_coords_of_three_dvd_norm (x : Cyc5) (h3 : (3 : ℤ) ∣ cyc5NormInt x) :
    (3 : ℤ) ∣ x.c0 ∧ (3 : ℤ) ∣ x.c1 ∧ (3 : ℤ) ∣ x.c2 ∧ (3 : ℤ) ∣ x.c3 := by
  have hmod : ∀ a0 a1 a2 a3 : ZMod 3,
      let A := a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 - (a0 * a1 + a1 * a2 + a2 * a3)
      let B := (a0 * a1 + a1 * a2 + a2 * a3) - (a0 * a2 + a1 * a3 + a0 * a3)
      A ^ 2 + A * B - B ^ 2 = 0 → a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
    decide
  have hz : ((cyc5NormInt x : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h3
  simp only [cyc5NormInt, cyc5A, cyc5B, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow] at hz
  have ⟨h0, h1, h2, h3'⟩ := hmod (x.c0 : ZMod 3) (x.c1 : ZMod 3) (x.c2 : ZMod 3) (x.c3 : ZMod 3) hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0,
         (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h1,
         (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h2,
         (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h3'⟩

lemma sing_prime_three : Prime (3 : Cyc5) := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have h := (isUnit_iff_cyc5Norm_eq_one 3).mp hu
    have h3 : cyc5Norm (3 : Cyc5) = 81 := by simpa using cyc5Norm_natCast 3
    omega
  · intro a b hab
    have hnorm : cyc5Norm a * cyc5Norm b = 81 := by
      rw [← cyc5Norm_mul, ← hab]; simpa using cyc5Norm_natCast 3
    by_cases ha : IsUnit a
    · exact Or.inl ha
    · right
      have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_mul] at hab; exact (by decide : (3 : Cyc5) ≠ 0) hab
      have h5 := five_le_cyc5Norm_of_not_isUnit ha0 ha
      have ha_dvd : cyc5Norm a ∣ 81 := ⟨cyc5Norm b, hnorm.symm⟩
      have h3_dvd : (3 : ℤ) ∣ cyc5NormInt a := by
        rw [← cyc5Norm_eq_normInt]
        have h3n : 3 ∣ cyc5Norm a := by
          rcases (Nat.dvd_prime_pow Nat.prime_three).mp
            (show cyc5Norm a ∣ 3 ^ 4 by simpa using ha_dvd) with ⟨i, hi, heq⟩
          have hi0 : i ≠ 0 := by intro h0; rw [h0, pow_zero] at heq; omega
          rw [heq]; exact dvd_pow_self 3 hi0
        exact_mod_cast h3n
      obtain ⟨⟨d0, h0⟩, ⟨d1, h1⟩, ⟨d2, h2⟩, ⟨d3, h3'⟩⟩ :=
        sing_three_dvd_coords_of_three_dvd_norm a h3_dvd
      have ha_mul : a = ((3 : ℕ) : Cyc5) * ⟨d0, d1, d2, d3⟩ := by
        apply Cyc5.ext <;> simp only [Cyc5.mul_c0, Cyc5.mul_c1, Cyc5.mul_c2, Cyc5.mul_c3,
          Cyc5.natCast_c0, Cyc5.natCast_c1, Cyc5.natCast_c2, Cyc5.natCast_c3] <;> omega
      have h81_dvd : 81 ∣ cyc5Norm a := by
        rw [ha_mul, cyc5Norm_mul, cyc5Norm_natCast]; exact dvd_mul_right 81 _
      have ha81 : cyc5Norm a = 81 := Nat.dvd_antisymm ha_dvd h81_dvd
      rw [ha81] at hnorm
      have hb1 : cyc5Norm b = 1 := by omega
      exact (isUnit_iff_cyc5Norm_eq_one b).mpr hb1

/-- 1D finite Fourier orthogonality on `Finset.range q`. -/
lemma sing_sum_e1_range {q : ℕ} (hq : 0 < q) (m : ℤ) :
    ∑ a ∈ Finset.range q, e1 (((a : ℝ) / (q : ℝ)) * (m : ℝ)) =
      if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  by_cases hd : (q : ℤ) ∣ m
  · rw [ite_eq_left hd]
    rcases hd with ⟨k, rfl⟩
    have hterm : ∀ a ∈ Finset.range q,
        e1 (((a : ℝ) / (q : ℝ)) * (((q : ℤ) * k : ℤ) : ℝ)) = 1 := by
      intro a _
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have heq : ((a : ℝ) / (q : ℝ)) * (((q : ℤ) * k : ℤ) : ℝ) = (((a : ℤ) * k : ℤ) : ℝ) := by
        push_cast; field_simp [hq0]
      rw [heq, e1_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hd]
    let w : ℂ := e1 ((m : ℝ) / (q : ℝ))
    have hw_ne : w ≠ 1 := by
      intro h1
      unfold w e1 at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have him := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, zero_mul, Complex.intCast_re,
        Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
      have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hmq : (m : ℝ) / (q : ℝ) = (n : ℝ) := by
        have : (2 * Real.pi) * ((m : ℝ) / (q : ℝ)) = (2 * Real.pi) * (n : ℝ) := by linarith
        exact mul_left_cancel₀ hpi this
      have hm_eq : m = (q : ℤ) * n := by
        have : (m : ℝ) = (q : ℝ) * (n : ℝ) := by rw [div_eq_iff hq0] at hmq; linarith
        exact_mod_cast this
      exact hd ⟨n, hm_eq⟩
    have hpow : ∀ a : ℕ, e1 (((a : ℝ) / (q : ℝ)) * (m : ℝ)) = w ^ a := by
      intro a
      unfold w e1
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hpow]
    have hgeom : (w - 1) * ∑ a ∈ Finset.range q, w ^ a = w ^ q - 1 := by
      rw [mul_comm, geom_sum_mul]
    have hwq : w ^ q = 1 := by
      rw [← hpow q]
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have : ((q : ℝ) / (q : ℝ)) * (m : ℝ) = (m : ℝ) := by field_simp [hq0]
      rw [this, e1_int]
    rw [hwq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw_ne)

/-- 4D finite Fourier orthogonality on `[0, q)^4`. -/
lemma sing_sum_e4_box {q : ℕ} (hq : 0 < q) (y : Cyc5) :
    letI := Classical.propDecidable
    ∑ a ∈ (((Finset.range q ×ˢ Finset.range q) ×ˢ Finset.range q) ×ˢ Finset.range q),
      e4 ((a.1.1.1 : ℝ) / q) ((a.1.1.2 : ℝ) / q) ((a.1.2 : ℝ) / q) ((a.2 : ℝ) / q) y =
      if (q : Cyc5) ∣ y then (q : ℂ) ^ 4 else 0 := by
  classical
  simp_rw [e4_factor, mul_assoc]
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sing_sum_e1_range hq]
  rw [natCast_dvd_iff]
  by_cases h0 : (q : ℤ) ∣ y.c0 <;> by_cases h1 : (q : ℤ) ∣ y.c1 <;>
    by_cases h2 : (q : ℤ) ∣ y.c2 <;> by_cases h3 : (q : ℤ) ∣ y.c3 <;>
    simp [h0, h1, h2, h3, pow_succ] <;> ring

/-- Number of solutions `r1 + r2 + r3 ≡ z (mod q)` with `r1, r2, r3 ∈ sing_unitsQ q`. -/
noncomputable def sing_solCount (q : ℕ) (z : Cyc5) : ℕ := by
  classical
  exact (((sing_unitsQ q ×ˢ sing_unitsQ q) ×ˢ sing_unitsQ q).filter
    (fun t => (q : Cyc5) ∣ (t.1.1 + t.1.2 + t.2 - z))).card

/-- Exact prime-modulus formula: `1 + sing_term p z = p^4 * sing_solCount p z / (cTotientNat p)^3`. -/
lemma sing_one_add_term_prime {p : ℕ} (hp : p.Prime) (z : Cyc5) :
    1 + sing_term p z =
      ((p : ℂ) ^ 4 * (sing_solCount p z : ℂ)) / (cTotientNat p : ℂ) ^ 3 := by
  classical
  have htot_ne : (cTotientNat p : ℂ) ≠ 0 := by
    exact_mod_cast (cTotientNat_pos hp.one_le).ne'
  let allP : Finset (ℕ × ℕ × ℕ × ℕ) :=
    (((Finset.range p ×ˢ Finset.range p) ×ˢ Finset.range p) ×ˢ Finset.range p).image
      (fun t => (t.1.1.1, t.1.1.2, t.1.2, t.2))
  have hinj_tup : Function.Injective (fun t : ((ℕ × ℕ) × ℕ) × ℕ => (t.1.1.1, t.1.1.2, t.1.2, t.2)) := by
    rintro ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩ ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
  have hmc_eq : majorCenters p = allP.erase (0, 0, 0, 0) := by
    ext a
    simp only [sing_mem_majorCenters, allP, Finset.mem_erase, Finset.mem_image,
      Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨h0, h1, h2, h3, hg⟩
      refine ⟨?_, (((a.1, a.2.1), a.2.2.1), a.2.2.2), ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, rfl⟩
      intro ha0; rw [ha0] at hg; simp [hp.ne_one] at hg
    · rintro ⟨hne, ⟨⟨⟨x0, x1⟩, x2⟩, x3⟩, ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, rfl⟩
      refine ⟨h0, h1, h2, h3, ?_⟩
      set g := Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd x0 x1) x2) x3) p
      have hgp : g ∣ p := Nat.gcd_dvd_right _ _
      rcases hp.eq_one_or_self_of_dvd g hgp with h1' | hp'
      · exact h1'
      · exfalso
        have hd0 : p ∣ x0 := hp' ▸ (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
          ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)))
        have hd1 : p ∣ x1 := hp' ▸ (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
          ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)))
        have hd2 : p ∣ x2 := hp' ▸ (((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)).trans
          (Nat.gcd_dvd_right _ _))
        have hd3 : p ∣ x3 := hp' ▸ ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
        have hx0 : x0 = 0 := Nat.eq_zero_of_dvd_of_lt hd0 h0
        have hx1 : x1 = 0 := Nat.eq_zero_of_dvd_of_lt hd1 h1
        have hx2 : x2 = 0 := Nat.eq_zero_of_dvd_of_lt hd2 h2
        have hx3 : x3 = 0 := Nat.eq_zero_of_dvd_of_lt hd3 h3
        exact hne (by simp [hx0, hx1, hx2, hx3])
  have h0_mem : (0, 0, 0, 0) ∈ allP := by
    simp only [allP, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    exact ⟨(((0, 0), 0), 0), ⟨⟨⟨hp.pos, hp.pos⟩, hp.pos⟩, hp.pos⟩, rfl⟩
  let termA : ℕ × ℕ × ℕ × ℕ → ℂ := fun a =>
    (sing_localGaussSum p a.1 a.2.1 a.2.2.1 a.2.2.2) ^ 3 *
      e4 (-((a.1 : ℝ) / p)) (-((a.2.1 : ℝ) / p)) (-((a.2.2.1 : ℝ) / p)) (-((a.2.2.2 : ℝ) / p)) z
  have h0_val : termA (0, 0, 0, 0) = (cTotientNat p : ℂ) ^ 3 := by
    have hg0 : sing_localGaussSum p 0 0 0 0 = (cTotientNat p : ℂ) := by
      unfold sing_localGaussSum
      simp [e4, e1_zero, card_sing_unitsQ]
    simp only [termA, hg0, Nat.cast_zero, zero_div, neg_zero]
    simp [e4, e1_zero]
  have hfull : ∑ a ∈ allP, termA a = (p : ℂ) ^ 4 * (sing_solCount p z : ℂ) := by
    simp only [allP, Finset.sum_image (fun x _ y _ h => hinj_tup h)]
    have hexp : ∀ a : ((ℕ × ℕ) × ℕ) × ℕ,
        termA (a.1.1.1, a.1.1.2, a.1.2, a.2) =
        ∑ t ∈ (sing_unitsQ p ×ˢ sing_unitsQ p) ×ˢ sing_unitsQ p,
          e4 ((a.1.1.1 : ℝ) / p) ((a.1.1.2 : ℝ) / p) ((a.1.2 : ℝ) / p) ((a.2 : ℝ) / p)
            (t.1.1 + t.1.2 + t.2 - z) := by
      intro a
      simp only [termA, sing_localGaussSum]
      rw [pow_three, Finset.sum_product, Finset.sum_product]
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ =>
        Finset.sum_congr rfl fun r3 _ => ?_
      rw [sub_eq_add_neg, e4_add, e4_add, e4_add, ← e4_neg_freq]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    simp_rw [sing_sum_e4_box hp.pos]
    rw [← Finset.sum_filter]
    simp only [sing_solCount, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hadd : (cTotientNat p : ℂ) ^ 3 + ∑ a ∈ majorCenters p, termA a =
      (p : ℂ) ^ 4 * (sing_solCount p z : ℂ) := by
    rw [hmc_eq, ← h0_val, Finset.add_sum_erase allP termA h0_mem, hfull]
  unfold sing_term
  change 1 + 1 / (cTotientNat p : ℂ) ^ 3 * ∑ a ∈ majorCenters p, termA a = _
  field_simp [htot_ne]
  exact hadd

/-- Counting triples of units in a commutative ring summing to `z`. -/
noncomputable def sing_ringSolCount (R : Type*) [CommRing R] [Fintype R] (z : R) : ℕ := by
  classical
  exact (((Finset.univ.filter IsUnit ×ˢ Finset.univ.filter IsUnit) ×ˢ
    Finset.univ.filter IsUnit).filter (fun t : (R × R) × R => t.1.1 + t.1.2 + t.2 = z)).card

/-- Number of units in a finite commutative ring. -/
noncomputable def sing_ringUnitCount (R : Type*) [CommRing R] [Fintype R] : ℕ := by
  classical
  exact (Finset.univ.filter (IsUnit : R → Prop)).card

lemma sing_ringUnitCount_congr {R S : Type*} [CommRing R] [CommRing S] [Fintype R] [Fintype S]
    (e : R ≃+* S) : sing_ringUnitCount R = sing_ringUnitCount S := by
  classical
  unfold sing_ringUnitCount
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.map e.toMonoidHom
  · intro x1 _ x2 _ h; exact e.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hy.map e.symm.toMonoidHom

lemma sing_ringSolCount_congr {R S : Type*} [CommRing R] [CommRing S] [Fintype R] [Fintype S]
    (e : R ≃+* S) (z : R) : sing_ringSolCount R z = sing_ringSolCount S (e z) := by
  classical
  unfold sing_ringSolCount
  refine Finset.card_bij (fun t _ => ((e t.1.1, e t.1.2), e t.2)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨⟨⟨ht.1.1.1.map e.toMonoidHom, ht.1.1.2.map e.toMonoidHom⟩, ht.1.2.map e.toMonoidHom⟩,
      by rw [← map_add, ← map_add, ht.2]⟩
  · intro t1 _ t2 _ h
    simp only [Prod.mk.injEq] at h
    rcases t1 with ⟨⟨a1, b1⟩, c1⟩; rcases t2 with ⟨⟨a2, b2⟩, c2⟩
    simp only at h
    rw [e.injective h.1.1, e.injective h.1.2, e.injective h.2]
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hs
    refine ⟨((e.symm s.1.1, e.symm s.1.2), e.symm s.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    refine ⟨⟨⟨hs.1.1.1.map e.symm.toMonoidHom, hs.1.1.2.map e.symm.toMonoidHom⟩,
      hs.1.2.map e.symm.toMonoidHom⟩, ?_⟩
    rw [← map_add, ← map_add, hs.2, e.symm_apply_apply]

lemma sing_ringUnitCount_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, CommRing (R i)] [∀ i, Fintype (R i)] :
    sing_ringUnitCount (∀ i, R i) = ∏ i : ι, sing_ringUnitCount (R i) := by
  classical
  unfold sing_ringUnitCount
  rw [← Finset.card_pi]
  refine Finset.card_bij (fun f _ => fun i _ => f i) ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [Finset.mem_pi, Finset.mem_univ, forall_true_left, Finset.mem_filter, true_and]
    exact fun i => Pi.isUnit_iff.mp hf i
  · intro f1 _ f2 _ h
    ext i
    exact congrFun (congrFun h i) (Finset.mem_univ i)
  · intro g hg
    simp only [Finset.mem_pi, Finset.mem_univ, forall_true_left, Finset.mem_filter, true_and] at hg
    refine ⟨fun i => g i (Finset.mem_univ i), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Pi.isUnit_iff.mpr hg

lemma sing_ringSolCount_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, CommRing (R i)] [∀ i, Fintype (R i)] (z : ∀ i, R i) :
    sing_ringSolCount (∀ i, R i) z = ∏ i : ι, sing_ringSolCount (R i) (z i) := by
  classical
  unfold sing_ringSolCount
  rw [← Finset.card_pi]
  refine Finset.card_bij
    (fun t _ => fun i _ => ((t.1.1 i, t.1.2 i), t.2 i)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
    simp only [Finset.mem_pi, Finset.mem_univ, forall_true_left, Finset.mem_filter,
      Finset.mem_product, true_and]
    intro i
    exact ⟨⟨⟨Pi.isUnit_iff.mp ht.1.1.1 i, Pi.isUnit_iff.mp ht.1.1.2 i⟩,
      Pi.isUnit_iff.mp ht.1.2 i⟩, congrFun ht.2 i⟩
  · intro t1 _ t2 _ h
    rcases t1 with ⟨⟨a1, b1⟩, c1⟩; rcases t2 with ⟨⟨a2, b2⟩, c2⟩
    have ha : a1 = a2 := funext fun i => by
      have hi := congrFun (congrFun h i) (Finset.mem_univ i); simpa using congrArg (fun p => p.1.1) hi
    have hb : b1 = b2 := funext fun i => by
      have hi := congrFun (congrFun h i) (Finset.mem_univ i); simpa using congrArg (fun p => p.1.2) hi
    have hc : c1 = c2 := funext fun i => by
      have hi := congrFun (congrFun h i) (Finset.mem_univ i); simpa using congrArg Prod.snd hi
    rw [ha, hb, hc]
  · intro g hg
    simp only [Finset.mem_pi, Finset.mem_univ, forall_true_left, Finset.mem_filter,
      Finset.mem_product, true_and] at hg
    refine ⟨((fun i => (g i (Finset.mem_univ i)).1.1,
              fun i => (g i (Finset.mem_univ i)).1.2),
             fun i => (g i (Finset.mem_univ i)).2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨⟨⟨Pi.isUnit_iff.mpr fun i => (hg i).1.1.1,
                Pi.isUnit_iff.mpr fun i => (hg i).1.1.2⟩,
               Pi.isUnit_iff.mpr fun i => (hg i).1.2⟩,
              funext fun i => (hg i).2⟩
    · ext i hi : 2; rfl

/-- Exact unit and ternary-solution counts for `Cyc5 ⧸ (pr ^ e)` where `pr` is prime and `e ≥ 1`. -/
lemma sing_local_prime_pow_ratio {pr : Cyc5} (hpr : Prime pr) {e : ℕ} (he : 1 ≤ e)
    [Fintype (Cyc5 ⧸ Ideal.span {pr ^ e})] [Fintype (Cyc5 ⧸ Ideal.span {pr})]
    (z : Cyc5 ⧸ Ideal.span {pr ^ e}) :
    letI := Classical.propDecidable
    let q := Fintype.card (Cyc5 ⧸ Ideal.span {pr})
    Fintype.card (Cyc5 ⧸ Ideal.span {pr ^ e}) = q ^ e ∧
    sing_ringUnitCount (Cyc5 ⧸ Ideal.span {pr ^ e}) = q ^ (e - 1) * (q - 1) ∧
    ((Fintype.card (Cyc5 ⧸ Ideal.span {pr ^ e}) : ℝ) *
      (sing_ringSolCount (Cyc5 ⧸ Ideal.span {pr ^ e}) z : ℝ)) /
      (sing_ringUnitCount (Cyc5 ⧸ Ideal.span {pr ^ e}) : ℝ) ^ 3 =
      if (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
            (dvd_pow_self pr (Nat.ne_of_gt he)))) z = 0
      then 1 - 1 / ((q : ℝ) - 1) ^ 2
      else 1 + 1 / ((q : ℝ) - 1) ^ 3 := by
  classical
  let A := Cyc5 ⧸ Ideal.span {pr ^ e}
  let F := Cyc5 ⧸ Ideal.span {pr}
  let q := Fintype.card F
  have hmk_out : ∀ y : F, Ideal.Quotient.mk (Ideal.span {pr}) (Quotient.out y) = y :=
    Quotient.out_eq
  have hq_ge2 : 2 ≤ q := by
    have : Nontrivial F := Ideal.Quotient.nontrivial_iff.mpr
      (mt Ideal.span_singleton_eq_top.mp hpr.not_isUnit)
    exact Fintype.one_lt_card
  have hdvd_pe : Ideal.span {pr ^ e} ≤ Ideal.span {pr} :=
    Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self pr (by omega : e ≠ 0))
  let proj : A →+* F := Ideal.Quotient.factor hdvd_pe
  have hproj_surj : Function.Surjective proj := Ideal.Quotient.factor_surjective hdvd_pe
  -- Fiber cardinality of Ideal.Quotient.factor from (pr^(k+1)) to (pr^k) equals q
  have hcard_pow : ∀ k : ℕ, Nat.card (Cyc5 ⧸ Ideal.span {pr ^ k}) = q ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Ideal.span_singleton_one]
      have : Subsingleton (Cyc5 ⧸ (⊤ : Ideal Cyc5)) := Ideal.Quotient.subsingleton_iff.mpr rfl
      have : Unique (Cyc5 ⧸ (⊤ : Ideal Cyc5)) := ⟨⟨0⟩, fun a => Subsingleton.elim a 0⟩
      simp
    | succ m ih =>
      have hle : Ideal.span {pr ^ (m + 1)} ≤ Ideal.span {pr ^ m} :=
        Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow pr (Nat.le_succ m))
      let f := Ideal.Quotient.factor hle
      have hf_surj : Function.Surjective f := Ideal.Quotient.factor_surjective hle
      let kerMap : F →+ RingHom.ker f := {
        toFun := fun y =>
          ⟨Ideal.Quotient.mk (Ideal.span {pr ^ (m + 1)}) (pr ^ m * Quotient.out y), by
            rw [RingHom.mem_ker]
            change Ideal.Quotient.mk (Ideal.span {pr ^ m}) (pr ^ m * Quotient.out y) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
            exact dvd_mul_right _ _⟩
        map_zero' := by
          apply Subtype.ext
          change Ideal.Quotient.mk (Ideal.span {pr ^ (m + 1)}) (pr ^ m * Quotient.out (0 : F)) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          have h0 : Quotient.out (0 : F) ∈ Ideal.span {pr} := by
            rw [← Ideal.Quotient.eq_zero_iff_mem]
            exact hmk_out 0
          rw [Ideal.mem_span_singleton] at h0
          rcases h0 with ⟨c, hc⟩
          exact ⟨c, by rw [hc, pow_succ]; ring⟩
        map_add' := fun y1 y2 => by
          apply Subtype.ext
          change Ideal.Quotient.mk (Ideal.span {pr ^ (m + 1)}) (pr ^ m * Quotient.out (y1 + y2)) =
            Ideal.Quotient.mk (Ideal.span {pr ^ (m + 1)}) (pr ^ m * Quotient.out y1) +
            Ideal.Quotient.mk (Ideal.span {pr ^ (m + 1)}) (pr ^ m * Quotient.out y2)
          rw [← map_add, ← mul_add, Ideal.Quotient.eq, Ideal.mem_span_singleton]
          have hsub : Quotient.out (y1 + y2) - (Quotient.out y1 + Quotient.out y2) ∈ Ideal.span {pr} := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add,
                hmk_out, hmk_out, hmk_out, sub_self]
          rw [Ideal.mem_span_singleton] at hsub
          rcases hsub with ⟨c, hc⟩
          exact ⟨c, by rw [← mul_sub, hc, pow_succ]; ring⟩
      }
      have hker_bij : Function.Bijective kerMap := by
        constructor
        · intro y1 y2 heq
          have hval := congrArg Subtype.val heq
          change Ideal.Quotient.mk (Ideal.span {pr ^ (m + 1)}) (pr ^ m * Quotient.out y1) =
            Ideal.Quotient.mk (Ideal.span {pr ^ (m + 1)}) (pr ^ m * Quotient.out y2) at hval
          rw [Ideal.Quotient.eq, ← mul_sub, Ideal.mem_span_singleton] at hval
          rcases hval with ⟨c, hc⟩
          have hc' : Quotient.out y1 - Quotient.out y2 = pr * c := by
            apply mul_left_cancel₀ (pow_ne_zero m hpr.ne_zero)
            rw [hc, pow_succ]; ring
          have hqeq : Ideal.Quotient.mk (Ideal.span {pr}) (Quotient.out y1) =
              Ideal.Quotient.mk (Ideal.span {pr}) (Quotient.out y2) := by
            rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
            exact ⟨c, hc'⟩
          rw [hmk_out, hmk_out] at hqeq
          exact hqeq
        · rintro ⟨a, ha⟩
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
          rw [RingHom.mem_ker] at ha
          change Ideal.Quotient.mk (Ideal.span {pr ^ m}) r = 0 at ha
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ha
          rcases ha with ⟨c, rfl⟩
          refine ⟨Ideal.Quotient.mk (Ideal.span {pr}) c, ?_⟩
          apply Subtype.ext
          change Ideal.Quotient.mk (Ideal.span {pr ^ (m + 1)})
              (pr ^ m * Quotient.out (Ideal.Quotient.mk (Ideal.span {pr}) c)) =
            Ideal.Quotient.mk (Ideal.span {pr ^ (m + 1)}) (pr ^ m * c)
          rw [Ideal.Quotient.eq, ← mul_sub, Ideal.mem_span_singleton]
          have hsub : Quotient.out (Ideal.Quotient.mk (Ideal.span {pr}) c) - c ∈ Ideal.span {pr} := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmk_out, sub_self]
          rw [Ideal.mem_span_singleton] at hsub
          rcases hsub with ⟨d, hd⟩
          exact ⟨d, by rw [hd, pow_succ]; ring⟩
      have hcard_ker : Nat.card (RingHom.ker f) = q := by
        rw [← Nat.card_congr (Equiv.ofBijective kerMap hker_bij), Nat.card_eq_fintype_card]
      let eProd : (Cyc5 ⧸ Ideal.span {pr ^ (m + 1)}) ≃
          (Cyc5 ⧸ Ideal.span {pr ^ m}) × RingHom.ker f := {
        toFun := fun x =>
          (f x, ⟨x - Function.surjInv hf_surj (f x), by
            rw [RingHom.mem_ker, map_sub, Function.surjInv_eq hf_surj, sub_self]⟩)
        invFun := fun p => Function.surjInv hf_surj p.1 + p.2.1
        left_inv := fun x => by simp
        right_inv := fun p => by
          rcases p with ⟨b, ⟨k, hk⟩⟩
          have hf_eq : f (Function.surjInv hf_surj b + k) = b := by
            rw [map_add, Function.surjInv_eq hf_surj, RingHom.mem_ker.mp hk, add_zero]
          ext
          · exact hf_eq
          · simp [hf_eq]
      }
      rw [Nat.card_congr eProd, Nat.card_prod, ih, hcard_ker, pow_succ]
  have hcardA : Fintype.card A = q ^ e := by
    rw [← Nat.card_eq_fintype_card]; exact hcard_pow e
  have hker_proj_card : Fintype.card (RingHom.ker proj) = q ^ (e - 1) := by
    let eP : A ≃ F × RingHom.ker proj := {
      toFun := fun x =>
        (proj x, ⟨x - Function.surjInv hproj_surj (proj x), by
          rw [RingHom.mem_ker, map_sub, Function.surjInv_eq hproj_surj, sub_self]⟩)
      invFun := fun p => Function.surjInv hproj_surj p.1 + p.2.1
      left_inv := fun x => by simp
      right_inv := fun p => by
        rcases p with ⟨b, ⟨k, hk⟩⟩
        have hf_eq : proj (Function.surjInv hproj_surj b + k) = b := by
          rw [map_add, Function.surjInv_eq hproj_surj, RingHom.mem_ker.mp hk, add_zero]
        ext
        · exact hf_eq
        · simp [hf_eq]
    }
    have hmul : Fintype.card A = q * Fintype.card (RingHom.ker proj) := by
      simpa [q] using Fintype.card_congr eP
    rw [hcardA] at hmul
    have hpow : q ^ e = q * q ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow] at hmul
    exact (Nat.mul_left_cancel (by omega : 0 < q) hmul).symm
  have hisUnit_iff : ∀ x : A, IsUnit x ↔ proj x ≠ 0 := by
    intro x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    constructor
    · rintro ⟨⟨u, v, huv, _⟩, hux⟩
      intro h0
      simp only [Units.val_mk] at hux
      have h2 := congrArg proj huv
      rw [map_mul, map_one, hux, h0, zero_mul] at h2
      have hnt : Nontrivial F := Ideal.Quotient.nontrivial_iff.mpr
        (mt Ideal.span_singleton_eq_top.mp hpr.not_isUnit)
      exact zero_ne_one h2
    · intro hne
      have hndvd : ¬ pr ∣ r := by
        intro hd
        apply hne
        change Ideal.Quotient.mk (Ideal.span {pr}) r = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact hd
      have hcop : IsCoprime r pr := by
        have hmax : (Ideal.span {pr}).IsMaximal :=
          PrincipalIdealRing.isMaximal_of_irreducible hpr.irreducible
        have hnotmem : r ∉ Ideal.span {pr} := by
          rw [Ideal.mem_span_singleton]; exact hndvd
        have htop : Ideal.span {pr} ⊔ Ideal.span {r} = ⊤ := by
          by_contra hne_top
          have heq := hmax.eq_of_le hne_top le_sup_left
          exact hnotmem (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
        have h1mem : (1 : Cyc5) ∈ Ideal.span {pr} ⊔ Ideal.span {r} := by rw [htop]; trivial
        rw [Submodule.mem_sup] at h1mem
        rcases h1mem with ⟨a, ha, b, hb, hab⟩
        rw [Ideal.mem_span_singleton] at ha hb
        rcases ha with ⟨u, rfl⟩; rcases hb with ⟨v, rfl⟩
        exact ⟨v, u, by linear_combination hab⟩
      have hcope : IsCoprime r (pr ^ e) := hcop.pow_right
      rcases hcope with ⟨u, v, huv⟩
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {pr ^ e}) u, ?_⟩
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {pr ^ e})), Ideal.Quotient.eq,
          Ideal.mem_span_singleton]
      exact ⟨-v, by linear_combination huv⟩
  let eP : A ≃ F × RingHom.ker proj := {
    toFun := fun x =>
      (proj x, ⟨x - Function.surjInv hproj_surj (proj x), by
        rw [RingHom.mem_ker, map_sub, Function.surjInv_eq hproj_surj, sub_self]⟩)
    invFun := fun p => Function.surjInv hproj_surj p.1 + p.2.1
    left_inv := fun x => by simp
    right_inv := fun p => by
      rcases p with ⟨b, ⟨k, hk⟩⟩
      have hf_eq : proj (Function.surjInv hproj_surj b + k) = b := by
        rw [map_add, Function.surjInv_eq hproj_surj, RingHom.mem_ker.mp hk, add_zero]
      ext
      · exact hf_eq
      · simp [hf_eq]
  }
  have hunit_card : sing_ringUnitCount A = q ^ (e - 1) * (q - 1) := by
    unfold sing_ringUnitCount
    have hbij : (Finset.univ.filter (IsUnit : A → Prop)).card =
        ((Finset.univ.filter (fun y : F => y ≠ 0)) ×ˢ
          (Finset.univ : Finset (RingHom.ker proj))).card := by
      refine Finset.card_bij (fun x _ => eP x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hisUnit_iff] at hx
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true, eP]
        exact hx
      · intro x1 _ x2 _ h; exact eP.injective h
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
        refine ⟨eP.symm p, ?_, eP.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hisUnit_iff]
        have h1 : proj (eP.symm p) = p.1 := by
          have := congrArg Prod.fst (eP.apply_symm_apply p); exact this
        rw [h1]; exact hp
    rw [hbij, Finset.card_product, Finset.card_univ, hker_proj_card]
    have hnz : (Finset.univ.filter (fun y : F => y ≠ 0)).card = q - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    rw [hnz, mul_comm]
  have hsol_card : sing_ringSolCount A z =
      (q ^ (e - 1)) ^ 2 *
        (if proj z = 0 then (q - 1) * (q - 2) else (q - 1) ^ 2 - (q - 2)) := by
    unfold sing_ringSolCount
    let S2 := (Finset.univ.filter (fun y : F => y ≠ 0) ×ˢ
        Finset.univ.filter (fun y : F => y ≠ 0)).filter (fun p => p.1 + p.2 ≠ proj z)
    have hbij : (((Finset.univ.filter IsUnit ×ˢ Finset.univ.filter IsUnit) ×ˢ
          Finset.univ.filter IsUnit).filter (fun t : (A × A) × A => t.1.1 + t.1.2 + t.2 = z)).card =
        (S2 ×ˢ ((Finset.univ : Finset (RingHom.ker proj)) ×ˢ
          (Finset.univ : Finset (RingHom.ker proj)))).card := by
      refine Finset.card_bij (fun t _ => (((eP t.1.1).1, (eP t.1.2).1), ((eP t.1.1).2, (eP t.1.2).2)))
        ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          hisUnit_iff] at ht
        simp only [Finset.mem_product, S2, Finset.mem_filter, Finset.mem_univ, true_and, and_true, eP]
        refine ⟨⟨ht.1.1.1, ht.1.1.2⟩, ?_⟩
        intro hsum
        have hsum' : proj t.1.1 + proj t.1.2 = proj z := hsum
        have hpz := congrArg proj ht.2
        rw [map_add, map_add, hsum'] at hpz
        have : proj t.2 = 0 := by linear_combination hpz
        exact ht.1.2 this
      · intro t1 ht1 t2 ht2 h
        simp only [Finset.mem_filter] at ht1 ht2
        simp only [Prod.mk.injEq] at h
        have h1 : t1.1.1 = t2.1.1 := eP.injective (Prod.ext h.1.1 h.2.1)
        have h2 : t1.1.2 = t2.1.2 := eP.injective (Prod.ext h.1.2 h.2.2)
        have h3 : t1.2 = t2.2 := by
          have := ht1.2.trans ht2.2.symm
          rw [h1, h2] at this
          exact add_left_cancel this
        rcases t1 with ⟨⟨a1, b1⟩, c1⟩; rcases t2 with ⟨⟨a2, b2⟩, c2⟩
        simp only at h1 h2 h3; rw [h1, h2, h3]
      · rintro ⟨⟨v1, v2⟩, ⟨k1, k2⟩⟩ hp
        simp only [Finset.mem_product, S2, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
        let u1 := eP.symm (v1, k1)
        let u2 := eP.symm (v2, k2)
        let u3 := z - u1 - u2
        have hp1 : proj u1 = v1 := congrArg Prod.fst (eP.apply_symm_apply (v1, k1))
        have hp2 : proj u2 = v2 := congrArg Prod.fst (eP.apply_symm_apply (v2, k2))
        have hp3 : proj u3 ≠ 0 := by
          simp only [u3, map_sub, hp1, hp2]
          intro h0
          exact hp.2 (by linear_combination -h0)
        refine ⟨((u1, u2), u3), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            hisUnit_iff, hp1, hp2]
          exact ⟨⟨⟨hp.1.1, hp.1.2⟩, hp3⟩, by simp [u3]⟩
        · simp only [u1, u2, Equiv.apply_symm_apply]
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_univ, hker_proj_card, ← sq, mul_comm]
    congr 1
    let U := Finset.univ.filter (fun y : F => y ≠ 0)
    have hU : U.card = q - 1 := by
      unfold U
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    have hbad : ((U ×ˢ U).filter (fun p => p.1 + p.2 = proj z)).card =
        if proj z = 0 then q - 1 else q - 2 := by
      by_cases hz0 : proj z = 0
      · rw [ite_eq_left hz0, ← hU]
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
        · intro p1 hp1 p2 hp2 h
          simp only [Finset.mem_filter] at hp1 hp2
          have h2 : p1.2 = p2.2 := by
            have := hp1.2.trans hp2.2.symm; rw [h] at this; exact add_left_cancel this
          exact Prod.ext h h2
        · intro v hv
          refine ⟨(v, -v), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, U, Finset.mem_univ, true_and] at hv ⊢
          exact ⟨⟨hv, neg_ne_zero.mpr hv⟩, by rw [hz0, add_neg_cancel]⟩
      · rw [ite_eq_right hz0]
        have hcard_er : (U.erase (proj z)).card = q - 2 := by
          have hzU : proj z ∈ U := by simp [U, hz0]
          rw [Finset.card_erase_of_mem hzU, hU]; omega
        rw [← hcard_er]
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, U, Finset.mem_univ, true_and] at hp
          rw [Finset.mem_erase]
          refine ⟨?_, by simp [U, hp.1.1]⟩
          intro h1
          have : p.2 = 0 := by linear_combination hp.2 - h1
          exact hp.1.2 this
        · intro p1 hp1 p2 hp2 h
          simp only [Finset.mem_filter] at hp1 hp2
          have h2 : p1.2 = p2.2 := by
            have := hp1.2.trans hp2.2.symm; rw [h] at this; exact add_left_cancel this
          exact Prod.ext h h2
        · intro v hv
          rw [Finset.mem_erase] at hv
          simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨(v, proj z - v), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, U, Finset.mem_univ, true_and]
          exact ⟨⟨hv.2, sub_ne_zero.mpr (Ne.symm hv.1)⟩, add_sub_cancel v (proj z)⟩
    have htot := Finset.card_filter_add_card_filter_not (s := U ×ˢ U)
      (p := fun p => p.1 + p.2 = proj z)
    rw [Finset.card_product, hU, ← sq] at htot
    have hS2 : S2.card = (q - 1) ^ 2 - ((U ×ˢ U).filter (fun p => p.1 + p.2 = proj z)).card := by
      have : S2 = (U ×ˢ U).filter (fun p => ¬ p.1 + p.2 = proj z) := rfl
      rw [this]; omega
    rw [hS2, hbad]
    split_ifs with hz0
    · cases q with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp
        | succ k =>
          have hk : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
          simp only [Nat.add_sub_cancel, sq, hk, Nat.add_sub_cancel]
          congr 1
    · rfl
  refine ⟨hcardA, hunit_card, ?_⟩
  change ((Fintype.card A : ℝ) * (sing_ringSolCount A z : ℝ)) / (sing_ringUnitCount A : ℝ) ^ 3 =
    if proj z = 0 then 1 - 1 / ((q : ℝ) - 1) ^ 2 else 1 + 1 / ((q : ℝ) - 1) ^ 3
  rw [hcardA, hunit_card, hsol_card]
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqm1_ne : ((q : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge2
    linarith
  have hpow_ne : ((q : ℝ) ^ (e - 1)) ≠ 0 := pow_ne_zero _ hqR_pos.ne'
  have hpow_e : (q : ℝ) ^ e = (q : ℝ) * (q : ℝ) ^ (e - 1) := by
    rw [← pow_succ', show e - 1 + 1 = e by omega]
  have hcast1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := Nat.cast_sub (by omega)
  have hcast2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := Nat.cast_sub hq_ge2
  split_ifs with hz0
  · push_cast
    rw [hcast1, hcast2, hpow_e]
    field_simp [hqm1_ne, hpow_ne]
    ring
  · have hle : q - 2 ≤ (q - 1) ^ 2 := by
      cases q with
      | zero => simp
      | succ m => simp [sq]; nlinarith
    push_cast
    rw [Nat.cast_sub hle]
    push_cast
    rw [hcast1, hcast2, hpow_e]
    field_simp [hqm1_ne, hpow_ne]
    ring

/-- Every nonzero element of `Cyc5` is associated to a finite product of powers of
pairwise non-associated primes. -/
lemma sing_prime_power_factorization (x : Cyc5) (hx0 : x ≠ 0) :
    ∃ (S : Finset Cyc5) (e : Cyc5 → ℕ),
      (∀ pr ∈ S, Prime pr ∧ 1 ≤ e pr) ∧
      (∀ pr1 ∈ S, ∀ pr2 ∈ S, pr1 ≠ pr2 → ¬ Associated pr1 pr2) ∧
      Associated x (∏ pr ∈ S, pr ^ (e pr)) := by
  classical
  have hrec : ∀ N : ℕ, ∀ y : Cyc5, y ≠ 0 → cyc5Norm y ≤ N →
      ∃ (S : Finset Cyc5) (e : Cyc5 → ℕ),
        (∀ pr ∈ S, Prime pr ∧ 1 ≤ e pr) ∧
        (∀ pr1 ∈ S, ∀ pr2 ∈ S, pr1 ≠ pr2 → ¬ Associated pr1 pr2) ∧
        Associated y (∏ pr ∈ S, pr ^ (e pr)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro y hy0 hyN
      by_cases hyu : IsUnit y
      · refine ⟨∅, fun _ => 1, by simp, by simp, ?_⟩
        rw [Finset.prod_empty]
        exact ⟨hyu.unit⁻¹, by simp⟩
      · have hex_prime : ∃ pr : Cyc5, Prime pr ∧ pr ∣ y := by
          let P : ℕ → Prop := fun n => ∃ d : Cyc5, d ∣ y ∧ ¬ IsUnit d ∧ cyc5Norm d = n
          have hP : ∃ n, P n := ⟨cyc5Norm y, y, dvd_refl y, hyu, rfl⟩
          let n0 := Nat.find hP
          obtain ⟨pr, hpry, hprnu, hprn⟩ := Nat.find_spec hP
          have hpr0 : pr ≠ 0 := by intro h0; subst h0; exact hy0 (zero_dvd_iff.mp hpry)
          have hprirr : Irreducible pr := by
            refine ⟨hprnu, fun a b hab => ?_⟩
            by_contra hnor
            push Not at hnor
            have ha_dvd : a ∣ y := dvd_trans ⟨b, hab⟩ hpry
            have hb0 : b ≠ 0 := by intro h0; rw [h0, mul_zero] at hab; exact hpr0 hab
            have h5b := five_le_cyc5Norm_of_not_isUnit hb0 hnor.2
            have ha_lt : cyc5Norm a < n0 := by
              change cyc5Norm a < Nat.find hP
              rw [← hprn, hab, cyc5Norm_mul]
              have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_mul] at hab; exact hpr0 hab
              have hapos := cyc5Norm_pos ha0
              nlinarith
            exact Nat.find_min hP ha_lt ⟨a, ha_dvd, hnor.1, rfl⟩
          exact ⟨pr, (irreducible_iff_prime.mp hprirr), hpry⟩
        rcases hex_prime with ⟨pr, hpr, hpry⟩
        have hpr5 := five_le_cyc5Norm_of_prime hpr
        have hbound : ∃ k : ℕ, ¬ (pr ^ (k + 1) ∣ y) := by
          refine ⟨cyc5Norm y, fun hd => ?_⟩
          rcases hd with ⟨c, hc⟩
          have hc0 : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hc; exact hy0 hc
          have hle : cyc5Norm pr ^ (cyc5Norm y + 1) ≤ cyc5Norm y := by
            rw [← cyc5Norm_pow]
            have := cyc5Norm_mul (pr ^ (cyc5Norm y + 1)) c
            rw [← hc] at this
            have hcpos := cyc5Norm_pos hc0
            nlinarith
          have h2 : 2 ^ (cyc5Norm y + 1) ≤ cyc5Norm y :=
            le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ cyc5Norm pr) _) hle
          have hlt := Nat.lt_two_pow_self (n := cyc5Norm y)
          have : 2 ^ cyc5Norm y < 2 ^ (cyc5Norm y + 1) :=
            Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
          omega
        let k := Nat.find hbound
        have hk_not : ¬ (pr ^ (k + 1) ∣ y) := Nat.find_spec hbound
        have hk_dvd : pr ^ k ∣ y := by
          cases hk : k with
          | zero => exact one_dvd y
          | succ m =>
            by_contra hnd
            exact Nat.find_min hbound (by omega : m < Nat.find hbound) hnd
        have hk1 : 1 ≤ k := by
          by_contra hlt
          have hk0 : k = 0 := by omega
          rw [hk0, zero_add, pow_one] at hk_not
          exact hk_not hpry
        rcases hk_dvd with ⟨w, hw⟩
        have hw0 : w ≠ 0 := by intro h0; rw [h0, mul_zero] at hw; exact hy0 hw
        have hpr_ndvd_w : ¬ pr ∣ w := by
          rintro ⟨c, rfl⟩
          exact hk_not ⟨c, by rw [hw, pow_succ]; ring⟩
        have hw_lt : cyc5Norm w < N := by
          have hy_eq : cyc5Norm y = cyc5Norm pr ^ k * cyc5Norm w := by
            rw [hw, cyc5Norm_mul, cyc5Norm_pow]
          have hpk : 2 ≤ cyc5Norm pr ^ k :=
            le_trans (by omega : 2 ≤ cyc5Norm pr) (Nat.le_self_pow (by omega) _)
          have hwpos := cyc5Norm_pos hw0
          nlinarith
        obtain ⟨S', e', hS'p, hS'na, hS'ass⟩ := ih (cyc5Norm w) hw_lt w hw0 (le_refl _)
        have hpr_nmem : pr ∉ S' := by
          intro hmem
          have h1 : pr ^ (e' pr) ∣ ∏ q ∈ S', q ^ (e' q) :=
            Finset.dvd_prod_of_mem (fun q => q ^ (e' q)) hmem
          have h2 : pr ∣ pr ^ (e' pr) := dvd_pow_self pr (by have := (hS'p pr hmem).2; omega)
          exact hpr_ndvd_w ((h2.trans h1).trans hS'ass.symm.dvd)
        refine ⟨insert pr S', fun q => if q = pr then k else e' q, ?_, ?_, ?_⟩
        · intro q hq
          rw [Finset.mem_insert] at hq
          rcases hq with rfl | hq'
          · simp [hpr, hk1]
          · have hne : q ≠ pr := fun h => hpr_nmem (h ▸ hq')
            simp [hne, hS'p q hq']
        · intro q1 hq1 q2 hq2 hne
          rw [Finset.mem_insert] at hq1 hq2
          rcases hq1 with rfl | hq1' <;> rcases hq2 with rfl | hq2'
          · exact absurd rfl hne
          · intro hass
            have h1 : q2 ^ (e' q2) ∣ ∏ q ∈ S', q ^ (e' q) :=
              Finset.dvd_prod_of_mem (fun q => q ^ (e' q)) hq2'
            have h2 : q2 ∣ q2 ^ (e' q2) := dvd_pow_self q2 (by have := (hS'p q2 hq2').2; omega)
            have h3 : q1 ∣ w := (hass.dvd.trans (h2.trans h1)).trans hS'ass.symm.dvd
            exact hpr_ndvd_w h3
          · intro hass
            have h1 : q1 ^ (e' q1) ∣ ∏ q ∈ S', q ^ (e' q) :=
              Finset.dvd_prod_of_mem (fun q => q ^ (e' q)) hq1'
            have h2 : q1 ∣ q1 ^ (e' q1) := dvd_pow_self q1 (by have := (hS'p q1 hq1').2; omega)
            have h3 : q2 ∣ w := (hass.symm.dvd.trans (h2.trans h1)).trans hS'ass.symm.dvd
            exact hpr_ndvd_w h3
          · exact hS'na q1 hq1' q2 hq2' hne
        · rw [Finset.prod_insert hpr_nmem]
          dsimp only
          rw [ite_eq_left rfl]
          have hprod : ∏ q ∈ S', q ^ (if q = pr then k else e' q) = ∏ q ∈ S', q ^ (e' q) := by
            refine Finset.prod_congr rfl fun q hq => ?_
            have : q ≠ pr := fun h => hpr_nmem (h ▸ hq)
            simp [this]
          rw [hprod, hw]
          exact Associated.mul_left (pr ^ k) hS'ass
  exact hrec (cyc5Norm x) x hx0 (le_refl _)

/-- Main prime-modulus evaluation: for every rational prime `p` and every `z : Cyc5`,
`1 + sing_term p z` is a real number, with explicit lower and upper bounds. -/
lemma sing_term_prime_bounds {p : ℕ} (hp : p.Prime) (z : Cyc5) :
    (sing_term p z).im = 0 ∧
    (if p = 2 then 224 / 225 ≤ 1 + (sing_term p z).re ∧ |(sing_term p z).re| ≤ 1 / 225
     else if p = 3 then 6399 / 6400 ≤ 1 + (sing_term p z).re ∧ |(sing_term p z).re| ≤ 1 / 6400
     else (1 - 1 / ((p : ℝ) - 1) ^ 2) ^ 4 ≤ 1 + (sing_term p z).re ∧
          |(sing_term p z).re| ≤ 5 / ((p : ℝ) - 1) ^ 2) := by
  classical
  have h1add := sing_one_add_term_prime hp z
  let valR : ℝ := ((p : ℝ) ^ 4 * (sing_solCount p z : ℝ)) / (cTotientNat p : ℝ) ^ 3
  have hcast_eq : 1 + sing_term p z = (valR : ℂ) := by
    rw [h1add]; simp only [valR]; push_cast; rfl
  have him : (sing_term p z).im = 0 := by
    have h := congrArg Complex.im hcast_eq
    simpa using h
  have hre_eq : 1 + (sing_term p z).re = valR := by
    have h := congrArg Complex.re hcast_eq
    simpa using h
  let I : Ideal Cyc5 := Ideal.span {(p : Cyc5)}
  let Rp := Cyc5 ⧸ I
  let toBox : Rp ≃ sing_boxQ p := {
    toFun := fun x => ⟨sing_modQ p (Quotient.out x), sing_modQ_mem_boxQ hp.pos _⟩
    invFun := fun y => Ideal.Quotient.mk I y.1
    left_inv := fun x => by
      have h1 : Ideal.Quotient.mk I (sing_modQ p (Quotient.out x)) =
          Ideal.Quotient.mk I (Quotient.out x) := by
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
        have hd := sing_dvd_sub_modQ p (Quotient.out x)
        simpa [neg_sub] using hd.neg_right
      exact h1.trans (Quotient.out_eq x)
    right_inv := fun y => by
      apply Subtype.ext
      have hsub : (p : Cyc5) ∣ (Quotient.out (Ideal.Quotient.mk I y.1) - y.1) := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
        exact Quotient.out_eq _
      have heq := (sing_modQ_eq_iff hp.pos _ y.1).mpr hsub
      exact heq.trans (sing_modQ_eq_self y.2)
  }
  letI : Fintype Rp := Fintype.ofEquiv (sing_boxQ p) toBox.symm
  have hcard_Rp : Fintype.card Rp = p ^ 4 := by
    rw [Fintype.card_congr toBox, Fintype.card_coe, card_sing_boxQ]
  have hisUnit_Rp : ∀ r : Cyc5, IsUnit (Ideal.Quotient.mk I r) ↔ IsCoprime r (p : Cyc5) := by
    intro r
    constructor
    · rintro ⟨⟨u, v, huv, _⟩, hur⟩
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective v
      have h1 : Ideal.Quotient.mk I (r * a) = 1 := by
        rw [map_mul, ha, ← hur, huv]
      rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
      rcases h1 with ⟨b, hb⟩
      exact ⟨a, -b, by linear_combination hb⟩
    · rintro ⟨a, b, hab⟩
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk I a, ?_⟩
      rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ⟨-b, by linear_combination hab⟩
  have htot_Rp : cTotientNat p = sing_ringUnitCount Rp := by
    rw [← card_sing_unitsQ]
    unfold sing_ringUnitCount
    refine Finset.card_bij (fun r _ => Ideal.Quotient.mk I r) ?_ ?_ ?_
    · intro r hr
      simp only [sing_unitsQ, Finset.mem_filter] at hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hisUnit_Rp]
      exact hr.2
    · intro r1 hr1 r2 hr2 heq
      simp only [sing_unitsQ, Finset.mem_filter] at hr1 hr2
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at heq
      exact sing_eq_of_dvd_sub_mem_boxQ hr1.1 hr2.1 heq
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      let r := sing_modQ p (Quotient.out x)
      have hmk : Ideal.Quotient.mk I r = x := toBox.left_inv x
      refine ⟨r, ?_, hmk⟩
      simp only [sing_unitsQ, Finset.mem_filter]
      refine ⟨sing_modQ_mem_boxQ hp.pos _, ?_⟩
      rw [← hisUnit_Rp, hmk]; exact hx
  have hsol_Rp : sing_solCount p z = sing_ringSolCount Rp (Ideal.Quotient.mk I z) := by
    unfold sing_solCount sing_ringSolCount
    refine Finset.card_bij
      (fun t _ => ((Ideal.Quotient.mk I t.1.1, Ideal.Quotient.mk I t.1.2), Ideal.Quotient.mk I t.2))
      ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_product, sing_unitsQ] at ht
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, hisUnit_Rp]
      refine ⟨⟨⟨ht.1.1.1.2, ht.1.1.2.2⟩, ht.1.2.2⟩, ?_⟩
      rw [← map_add, ← map_add, Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ht.2
    · intro t1 ht1 t2 ht2 heq
      simp only [Finset.mem_filter, Finset.mem_product, sing_unitsQ] at ht1 ht2
      simp only [Prod.mk.injEq] at heq
      have hd1 : (p : Cyc5) ∣ (t1.1.1 - t2.1.1) := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]; exact heq.1.1
      have hd2 : (p : Cyc5) ∣ (t1.1.2 - t2.1.2) := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]; exact heq.1.2
      have hd3 : (p : Cyc5) ∣ (t1.2 - t2.2) := by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]; exact heq.2
      have h1 := sing_eq_of_dvd_sub_mem_boxQ ht1.1.1.1.1 ht2.1.1.1.1 hd1
      have h2 := sing_eq_of_dvd_sub_mem_boxQ ht1.1.1.2.1 ht2.1.1.2.1 hd2
      have h3 := sing_eq_of_dvd_sub_mem_boxQ ht1.1.2.1 ht2.1.2.1 hd3
      rcases t1 with ⟨⟨a1, b1⟩, c1⟩; rcases t2 with ⟨⟨a2, b2⟩, c2⟩
      simp only at h1 h2 h3; rw [h1, h2, h3]
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hs
      let r1 := sing_modQ p (Quotient.out s.1.1)
      let r2 := sing_modQ p (Quotient.out s.1.2)
      let r3 := sing_modQ p (Quotient.out s.2)
      have h1 : Ideal.Quotient.mk I r1 = s.1.1 := toBox.left_inv s.1.1
      have h2 : Ideal.Quotient.mk I r2 = s.1.2 := toBox.left_inv s.1.2
      have h3 : Ideal.Quotient.mk I r3 = s.2 := toBox.left_inv s.2
      refine ⟨((r1, r2), r3), ?_, by simp [h1, h2, h3]⟩
      simp only [Finset.mem_filter, Finset.mem_product, sing_unitsQ]
      refine ⟨⟨⟨⟨sing_modQ_mem_boxQ hp.pos _, (hisUnit_Rp r1).mp (h1.symm ▸ hs.1.1.1)⟩,
                ⟨sing_modQ_mem_boxQ hp.pos _, (hisUnit_Rp r2).mp (h2.symm ▸ hs.1.1.2)⟩⟩,
               ⟨sing_modQ_mem_boxQ hp.pos _, (hisUnit_Rp r3).mp (h3.symm ▸ hs.1.2)⟩⟩, ?_⟩
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_add, map_add, h1, h2, h3]
      exact hs.2
  have hre_Rp : 1 + (sing_term p z).re =
      ((Fintype.card Rp : ℝ) * (sing_ringSolCount Rp (Ideal.Quotient.mk I z) : ℝ)) /
        (sing_ringUnitCount Rp : ℝ) ^ 3 := by
    rw [hre_eq]
    simp only [valR, hcard_Rp, htot_Rp, hsol_Rp]
    push_cast; rfl
  refine ⟨him, ?_⟩
  split_ifs with hp2 hp3
  · subst hp2
    have hprime : Prime ((2 : ℕ) : Cyc5) := by simpa using sing_prime_two
    have hIeq : Ideal.span {((2 : ℕ) : Cyc5) ^ 1} = I := by simp [I]
    let eEq : (Cyc5 ⧸ Ideal.span {((2 : ℕ) : Cyc5) ^ 1}) ≃+* Rp := Ideal.quotEquivOfEq hIeq
    letI : Fintype (Cyc5 ⧸ Ideal.span {((2 : ℕ) : Cyc5) ^ 1}) := Fintype.ofEquiv Rp eEq.symm.toEquiv
    have hspec := (sing_local_prime_pow_ratio (pr := ((2 : ℕ) : Cyc5)) hprime (e := 1) (le_refl 1)
      (eEq.symm (Ideal.Quotient.mk I z))).2.2
    have hq16 : Fintype.card (Cyc5 ⧸ Ideal.span {((2 : ℕ) : Cyc5)}) = 16 := by
      have hcard' : Fintype.card Rp = 16 := by rw [hcard_Rp]; norm_num
      exact hcard'
    have hrew : ((Fintype.card Rp : ℝ) * (sing_ringSolCount Rp (Ideal.Quotient.mk I z) : ℝ)) /
        (sing_ringUnitCount Rp : ℝ) ^ 3 =
        ((Fintype.card (Cyc5 ⧸ Ideal.span {((2 : ℕ) : Cyc5) ^ 1}) : ℝ) *
          (sing_ringSolCount (Cyc5 ⧸ Ideal.span {((2 : ℕ) : Cyc5) ^ 1})
            (eEq.symm (Ideal.Quotient.mk I z)) : ℝ)) /
          (sing_ringUnitCount (Cyc5 ⧸ Ideal.span {((2 : ℕ) : Cyc5) ^ 1}) : ℝ) ^ 3 := by
      rw [Fintype.card_congr eEq.toEquiv, sing_ringSolCount_congr eEq,
          sing_ringUnitCount_congr eEq, eEq.apply_symm_apply]
    rw [hrew, hspec, hq16] at hre_Rp
    split_ifs at hre_Rp <;> (constructor <;> [linarith; (rw [abs_le]; constructor <;> linarith)])
  · subst hp3
    have hprime : Prime ((3 : ℕ) : Cyc5) := by simpa using sing_prime_three
    have hIeq : Ideal.span {((3 : ℕ) : Cyc5) ^ 1} = I := by simp [I]
    let eEq : (Cyc5 ⧸ Ideal.span {((3 : ℕ) : Cyc5) ^ 1}) ≃+* Rp := Ideal.quotEquivOfEq hIeq
    letI : Fintype (Cyc5 ⧸ Ideal.span {((3 : ℕ) : Cyc5) ^ 1}) := Fintype.ofEquiv Rp eEq.symm.toEquiv
    have hspec := (sing_local_prime_pow_ratio (pr := ((3 : ℕ) : Cyc5)) hprime (e := 1) (le_refl 1)
      (eEq.symm (Ideal.Quotient.mk I z))).2.2
    have hq81 : Fintype.card (Cyc5 ⧸ Ideal.span {((3 : ℕ) : Cyc5)}) = 81 := by
      have hcard' : Fintype.card Rp = 81 := by rw [hcard_Rp]; norm_num
      exact hcard'
    have hrew : ((Fintype.card Rp : ℝ) * (sing_ringSolCount Rp (Ideal.Quotient.mk I z) : ℝ)) /
        (sing_ringUnitCount Rp : ℝ) ^ 3 =
        ((Fintype.card (Cyc5 ⧸ Ideal.span {((3 : ℕ) : Cyc5) ^ 1}) : ℝ) *
          (sing_ringSolCount (Cyc5 ⧸ Ideal.span {((3 : ℕ) : Cyc5) ^ 1})
            (eEq.symm (Ideal.Quotient.mk I z)) : ℝ)) /
          (sing_ringUnitCount (Cyc5 ⧸ Ideal.span {((3 : ℕ) : Cyc5) ^ 1}) : ℝ) ^ 3 := by
      rw [Fintype.card_congr eEq.toEquiv, sing_ringSolCount_congr eEq,
          sing_ringUnitCount_congr eEq, eEq.apply_symm_apply]
    rw [hrew, hspec, hq81] at hre_Rp
    split_ifs at hre_Rp <;> (constructor <;> [linarith; (rw [abs_le]; constructor <;> linarith)])
  · have hne4 : p ≠ 4 := fun h => by rw [h] at hp; exact (by decide : ¬ Nat.Prime 4) hp
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    have hp_ne0 : (p : Cyc5) ≠ 0 := by
      intro h0
      have := congrArg Cyc5.c0 h0
      simp at this; exact hp.ne_zero this
    obtain ⟨S, e, hSp, hSna, hSass⟩ := sing_prime_power_factorization (p : Cyc5) hp_ne0
    let J : S → Ideal Cyc5 := fun pr => Ideal.span {pr.1 ^ (e pr.1)}
    have hcop_pow_el : ∀ pr1 ∈ S, ∀ pr2 ∈ S, pr1 ≠ pr2 → IsCoprime (pr1 ^ (e pr1)) (pr2 ^ (e pr2)) := by
      intro pr1 h1 pr2 h2 hne
      have hna : ¬ Associated pr1 pr2 := hSna pr1 h1 pr2 h2 hne
      have hcop_el : IsCoprime pr1 pr2 := by
        have hmax : (Ideal.span {pr1}).IsMaximal :=
          PrincipalIdealRing.isMaximal_of_irreducible (hSp pr1 h1).1.irreducible
        have hndvd : ¬ pr1 ∣ pr2 := by
          rintro ⟨c, hc⟩
          rcases (hSp pr2 h2).1.irreducible.isUnit_or_isUnit hc with hu | hu
          · exact (hSp pr1 h1).1.not_isUnit hu
          · exact hna ⟨hu.unit, by rw [hu.unit_spec]; exact hc.symm⟩
        have htop : Ideal.span {pr1} ⊔ Ideal.span {pr2} = ⊤ := by
          by_contra hne_top
          have heq := hmax.eq_of_le hne_top le_sup_left
          exact hndvd (Ideal.mem_span_singleton.mp (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)))
        have h1mem : (1 : Cyc5) ∈ Ideal.span {pr1} ⊔ Ideal.span {pr2} := by rw [htop]; trivial
        rw [Submodule.mem_sup] at h1mem
        rcases h1mem with ⟨a, ha, b, hb, hab⟩
        rw [Ideal.mem_span_singleton] at ha hb
        rcases ha with ⟨u, rfl⟩; rcases hb with ⟨v, rfl⟩
        exact ⟨u, v, by linear_combination hab⟩
      exact hcop_el.pow_left.pow_right
    have hcopJ : Pairwise fun pr1 pr2 : S => IsCoprime (J pr1) (J pr2) := by
      intro pr1 pr2 hne
      have hcop_pow := hcop_pow_el pr1.1 pr1.2 pr2.1 pr2.2 (fun h => hne (Subtype.ext h))
      rcases hcop_pow with ⟨u, v, huv⟩
      rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup]
      exact ⟨u * pr1.1 ^ (e pr1.1), Ideal.mul_mem_left _ u (Ideal.subset_span rfl),
             v * pr2.1 ^ (e pr2.1), Ideal.mul_mem_left _ v (Ideal.subset_span rfl), huv⟩
    have hinf_eq : (⨅ pr : S, J pr) = I := by
      ext x
      simp only [Submodule.mem_iInf, J, I, Ideal.mem_span_singleton]
      constructor
      · intro hx
        have hprod_dvd : ∀ T : Finset Cyc5, T ⊆ S →
            (∀ pr ∈ T, pr ^ (e pr) ∣ x) → (∏ pr ∈ T, pr ^ (e pr)) ∣ x := by
          intro T
          induction T using Finset.induction_on with
          | empty => intros; simp
          | insert a t hat ih =>
            intro hsub hdiv
            rw [Finset.prod_insert hat]
            have haS : a ∈ S := hsub (Finset.mem_insert_self a t)
            have htS : t ⊆ S := (Finset.subset_insert a t).trans hsub
            have ha_dvd : a ^ (e a) ∣ x := hdiv a (Finset.mem_insert_self a t)
            have ht_dvd : (∏ pr ∈ t, pr ^ (e pr)) ∣ x :=
              ih htS fun pr hpr => hdiv pr (Finset.mem_insert_of_mem hpr)
            have hcop_at : IsCoprime (a ^ (e a)) (∏ pr ∈ t, pr ^ (e pr)) := by
              refine IsCoprime.prod_right fun pr hpr => ?_
              exact hcop_pow_el a haS pr (htS hpr) (fun h => hat (h ▸ hpr))
            exact hcop_at.mul_dvd ha_dvd ht_dvd
        have hd := hprod_dvd S (Finset.Subset.refl S) (fun pr hpr => hx ⟨pr, hpr⟩)
        exact hSass.dvd.trans hd
      · intro hpx pr
        have h1 : pr.1 ^ (e pr.1) ∣ ∏ q ∈ S, q ^ (e q) :=
          Finset.dvd_prod_of_mem (fun q => q ^ (e q)) pr.2
        exact (h1.trans hSass.symm.dvd).trans hpx
    let crtEquiv : Rp ≃+* ∀ pr : S, Cyc5 ⧸ J pr :=
      (Ideal.quotEquivOfEq hinf_eq.symm).trans (Ideal.quotientInfRingEquivPiQuotient J hcopJ)
    have hfin_pi : ∀ pr : S, Finite (Cyc5 ⧸ J pr) := fun pr => by
      have : Finite (∀ j : S, Cyc5 ⧸ J j) := Finite.of_equiv Rp crtEquiv.toEquiv
      exact Finite.of_surjective (fun f : ∀ j : S, Cyc5 ⧸ J j => f pr)
        (fun y => ⟨Function.update (fun j => (0 : Cyc5 ⧸ J j)) pr y, by simp⟩)
    let : ∀ pr : S, Fintype (Cyc5 ⧸ J pr) := fun pr => Fintype.ofFinite _
    have hfin_res : ∀ pr : S, Finite (Cyc5 ⧸ Ideal.span {pr.1}) := fun pr => by
      have hle : J pr ≤ Ideal.span {pr.1} :=
        Ideal.span_singleton_le_span_singleton.mpr
          (dvd_pow_self pr.1 (by have := (hSp pr.1 pr.2).2; omega))
      exact Finite.of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
    let : ∀ pr : S, Fintype (Cyc5 ⧸ Ideal.span {pr.1}) := fun pr => Fintype.ofFinite _
    have hq_ge_p : ∀ pr : S, p ≤ Fintype.card (Cyc5 ⧸ Ideal.span {pr.1}) := by
      intro pr
      have hpr_dvd_p : pr.1 ∣ (p : Cyc5) := by
        have h1 : pr.1 ^ (e pr.1) ∣ ∏ q ∈ S, q ^ (e q) :=
          Finset.dvd_prod_of_mem (fun q => q ^ (e q)) pr.2
        have h2 : pr.1 ∣ pr.1 ^ (e pr.1) := dvd_pow_self pr.1 (by have := (hSp pr.1 pr.2).2; omega)
        exact (h2.trans h1).trans hSass.symm.dvd
      have h0 : ((p : ℕ) : Cyc5 ⧸ Ideal.span {pr.1}) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {pr.1})),
            Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact hpr_dvd_p
      have hnt : Nontrivial (Cyc5 ⧸ Ideal.span {pr.1}) :=
        Ideal.Quotient.nontrivial_iff.mpr
          (mt Ideal.span_singleton_eq_top.mp (hSp pr.1 pr.2).1.not_isUnit)
      have hord : addOrderOf (1 : Cyc5 ⧸ Ideal.span {pr.1}) = p := by
        have hd : addOrderOf (1 : Cyc5 ⧸ Ideal.span {pr.1}) ∣ p := by
          rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, mul_one]; exact h0
        rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
        · exfalso
          have h10 := addOrderOf_nsmul_eq_zero (1 : Cyc5 ⧸ Ideal.span {pr.1})
          rw [h1, one_nsmul] at h10
          exact one_ne_zero h10
        · exact hp'
      have hd_card : p ∣ Fintype.card (Cyc5 ⧸ Ideal.span {pr.1}) := by
        rw [← hord]; exact addOrderOf_dvd_card
      exact Nat.le_of_dvd Fintype.card_pos hd_card
    have hcard_prod : ∏ pr : S, Fintype.card (Cyc5 ⧸ J pr) = p ^ 4 := by
      rw [← Fintype.card_pi, ← Fintype.card_congr crtEquiv.toEquiv, hcard_Rp]
    have hS_card : S.card ≤ 4 := by
      have hpS : p ^ S.card ≤ p ^ 4 := by
        rw [← hcard_prod]
        calc p ^ S.card = ∏ _pr : S, p := by simp
          _ ≤ ∏ pr : S, Fintype.card (Cyc5 ⧸ J pr) := by
            refine Finset.prod_le_prod fun pr _ => ?_
            have hspec := (sing_local_prime_pow_ratio (hSp pr.1 pr.2).1 (hSp pr.1 pr.2).2
              (crtEquiv (Ideal.Quotient.mk I z) pr)).1
            rw [hspec]
            exact le_trans (hq_ge_p pr) (Nat.le_self_pow (by have := (hSp pr.1 pr.2).2; omega) _)
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpS
    let locRatio : S → ℝ := fun pr =>
      ((Fintype.card (Cyc5 ⧸ J pr) : ℝ) *
        (sing_ringSolCount (Cyc5 ⧸ J pr) (crtEquiv (Ideal.Quotient.mk I z) pr) : ℝ)) /
        (sing_ringUnitCount (Cyc5 ⧸ J pr) : ℝ) ^ 3
    have hprod_ratio : 1 + (sing_term p z).re = ∏ pr : S, locRatio pr := by
      rw [hre_Rp, Fintype.card_congr crtEquiv.toEquiv, Fintype.card_pi,
          sing_ringSolCount_congr crtEquiv, sing_ringSolCount_pi,
          sing_ringUnitCount_congr crtEquiv, sing_ringUnitCount_pi]
      push_cast
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    have hloc_bounds : ∀ pr : S,
        1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ locRatio pr ∧
        locRatio pr ≤ 1 + 1 / ((p : ℝ) - 1) ^ 2 := by
      intro pr
      have hspec := (sing_local_prime_pow_ratio (hSp pr.1 pr.2).1 (hSp pr.1 pr.2).2
        (crtEquiv (Ideal.Quotient.mk I z) pr)).2.2
      set q := Fintype.card (Cyc5 ⧸ Ideal.span {pr.1})
      have hqp : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge_p pr
      have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      have hqm1_ge : (p : ℝ) - 1 ≤ (q : ℝ) - 1 := by linarith
      have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hinv2 : 1 / ((q : ℝ) - 1) ^ 2 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
        apply one_div_le_one_div_of_le (sq_pos_of_pos hpm1_pos)
        exact pow_le_pow_left₀ hpm1_pos.le hqm1_ge 2
      have hinv3 : 1 / ((q : ℝ) - 1) ^ 3 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) - 1 := by linarith
        have hle3 : ((q : ℝ) - 1) ^ 2 ≤ ((q : ℝ) - 1) ^ 3 := by nlinarith
        exact (one_div_le_one_div_of_le (by positivity) hle3).trans hinv2
      have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have hnn_p2 : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      have hnn_q2 : (0 : ℝ) ≤ 1 / ((q : ℝ) - 1) ^ 2 := by positivity
      have hnn_q3 : (0 : ℝ) ≤ 1 / ((q : ℝ) - 1) ^ 3 := by positivity
      change _ ≤ _ ∧ _ ≤ _
      rw [show locRatio pr = _ from hspec]
      split_ifs
      · constructor <;> linarith
      · constructor <;> linarith
    set u : ℝ := 1 / ((p : ℝ) - 1) ^ 2
    have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hu_pos : 0 ≤ u := by positivity
    have hu_le : u ≤ 1 / 16 := by
      unfold u
      have : (16 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by norm_num) this
    have h1mu_pos : 0 ≤ 1 - u := by linarith
    have hlo : (1 - u) ^ 4 ≤ 1 + (sing_term p z).re := by
      rw [hprod_ratio]
      calc (1 - u) ^ 4 ≤ (1 - u) ^ S.card :=
            pow_le_pow_of_le_one h1mu_pos (by linarith) hS_card
        _ = ∏ _pr : S, (1 - u) := by simp
        _ ≤ ∏ pr : S, locRatio pr :=
            sing_prod_le_prod Finset.univ (fun _ _ => h1mu_pos) (fun pr _ => (hloc_bounds pr).1)
    have hhi : 1 + (sing_term p z).re ≤ (1 + u) ^ 4 := by
      rw [hprod_ratio]
      calc ∏ pr : S, locRatio pr
          ≤ ∏ _pr : S, (1 + u) :=
            sing_prod_le_prod Finset.univ
              (fun pr _ => le_trans h1mu_pos (hloc_bounds pr).1)
              (fun pr _ => (hloc_bounds pr).2)
        _ = (1 + u) ^ S.card := by simp
        _ ≤ (1 + u) ^ 4 := pow_le_pow_right₀ (by linarith) hS_card
    refine ⟨hlo, ?_⟩
    rw [abs_le]
    have hpoly_lo : 1 - 5 * u ≤ (1 - u) ^ 4 := by
      have : (1 - u) ^ 4 - (1 - 5 * u) = u * (1 + 6 * u - 4 * u ^ 2 + u ^ 3) := by ring
      nlinarith [sq_nonneg u]
    have hpoly_hi : (1 + u) ^ 4 ≤ 1 + 5 * u := by
      have : (1 + 5 * u) - (1 + u) ^ 4 = u * (1 - 6 * u - 4 * u ^ 2 - u ^ 3) := by ring
      nlinarith [sq_nonneg u]
    have h5u : 5 * u = 5 / ((p : ℝ) - 1) ^ 2 := by unfold u; ring
    constructor <;> linarith

/-! ### Section 5: Reality, Euler Product Positivity, and Tail Bound for `sing_series` -/

lemma sing_term_im_eq_zero {q : ℕ} (hq : 1 ≤ q) (z : Cyc5) :
    (sing_term q z).im = 0 := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases h1 : q = 1
    · subst h1; simp [sing_term_one]
    · by_cases hsf : Squarefree q
      · let p := q.minFac
        have hp : p.Prime := Nat.minFac_prime h1
        have hp_dvd : p ∣ q := Nat.minFac_dvd q
        let m := q / p
        have hq_eq : q = p * m := (Nat.mul_div_cancel' hp_dvd).symm
        have hm1 : 1 ≤ m := by
          have : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp.pos
          omega
        have hp_ndvd_m : ¬ p ∣ m := by
          intro hpm
          have hpp : p * p ∣ q := by rw [hq_eq]; exact mul_dvd_mul_left p hpm
          exact hp.not_isUnit (hsf p hpp)
        have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hp_ndvd_m
        have hm_lt : m < q := by
          have := hp.two_le; nlinarith
        rw [hq_eq, sing_term_mul_of_coprime hp.one_le hm1 hcop]
        rw [Complex.mul_im, (sing_term_prime_bounds hp z).1, ih m hm_lt hm1]
        ring
      · rw [sing_term_eq_zero_of_not_squarefree hq hsf z]; simp

lemma sing_series_im_eq_zero (Q : ℕ) (z : Cyc5) :
    (sing_series Q z).im = 0 := by
  unfold sing_series
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.mem_Icc] at hq
  exact sing_term_im_eq_zero hq.1 z

lemma sing_term_re_mul_of_coprime {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hcop : Nat.Coprime m n) (z : Cyc5) :
    (sing_term (m * n) z).re = (sing_term m z).re * (sing_term n z).re := by
  rw [sing_term_mul_of_coprime hm hn hcop, Complex.mul_re,
      sing_term_im_eq_zero hm z, sing_term_im_eq_zero hn z]
  ring

/-- Universal prime upper bound `|(sing_term p z).re| ≤ 8 / p^2`. -/
lemma sing_abs_term_prime_le {p : ℕ} (hp : p.Prime) (z : Cyc5) :
    |(sing_term p z).re| ≤ 8 / (p : ℝ) ^ 2 := by
  have hb := (sing_term_prime_bounds hp z).2
  split_ifs at hb with hp2 hp3
  · subst hp2; linarith [hb.2]
  · subst hp3; linarith [hb.2]
  · have hne4 : p ≠ 4 := fun h => by rw [h] at hp; exact (by decide : ¬ Nat.Prime 4) hp
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
      have hp5n : 5 ≤ p := by have := hp.two_le; omega
      exact_mod_cast hp5n
    have hpm1 : (4 / 5 : ℝ) * (p : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hsq : (16 / 25 : ℝ) * (p : ℝ) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h1 : 5 / ((p : ℝ) - 1) ^ 2 ≤ 5 / ((16 / 25 : ℝ) * (p : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
    have h2 : 5 / ((16 / 25 : ℝ) * (p : ℝ) ^ 2) ≤ 8 / (p : ℝ) ^ 2 := by
      have : 5 / ((16 / 25 : ℝ) * (p : ℝ) ^ 2) = (125 / 16 : ℝ) / (p : ℝ) ^ 2 := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    exact hb.2.trans (h1.trans h2)

/-- Telescoping bound `∑_{n=a}^b 1 / (n * √n) ≤ 2 / √(a - 1)`. -/
lemma sing_sum_inv_n_sqrt_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ n ∈ Finset.Icc a b, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
      2 / Real.sqrt ((a - 1 : ℕ) : ℝ) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · have hstep : ∀ n ∈ Finset.Icc a b,
        (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
          2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hn1 : 1 ≤ n - 1 := by omega
      have hpos1 : (0 : ℝ) < Real.sqrt ((n - 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast hn1)
      have hpos2 : (0 : ℝ) < Real.sqrt (n : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
      have hdiff_sq : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
        have h1 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        have h2 : Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = ((n - 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        have h3 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        nlinarith
      have hle_sqrt : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
      have hden_le : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤
          2 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg n)
        nlinarith
      have hrhs : 2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) =
          2 / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
        have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) := by positivity
        field_simp [hpos1.ne', hpos2.ne', hsum_pos.ne']
        nlinarith [hdiff_sq]
      rw [hrhs]
      have h1 : (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) = 2 / (2 * ((n : ℝ) * Real.sqrt (n : ℝ))) := by
        ring
      rw [h1]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
    calc ∑ n ∈ Finset.Icc a b, (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))
        ≤ ∑ n ∈ Finset.Icc a b, (2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 2 / Real.sqrt ((a - 1 : ℕ) : ℝ) - 2 / Real.sqrt (b : ℝ) := by
          clear hstep
          induction b with
          | zero => omega
          | succ k ih =>
            by_cases hk : a ≤ k
            · have hsplit : Finset.Icc a (k + 1) = insert (k + 1) (Finset.Icc a k) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]
              simp only [Nat.add_sub_cancel]; ring
            · have ha_eq : a = k + 1 := by omega
              subst ha_eq; simp
      _ ≤ 2 / Real.sqrt ((a - 1 : ℕ) : ℝ) := by
          have : 0 ≤ 2 / Real.sqrt (b : ℝ) := by positivity
          linarith

/-- Telescoping lower bound on `∏_{n=4}^N (1 - 1/n^2) ≥ 3/4`. -/
lemma sing_prod_one_sub_inv_sq_ge (N : ℕ) :
    (3 / 4 : ℝ) ≤ ∏ n ∈ Finset.Icc 4 N, (1 - 1 / (n : ℝ) ^ 2) := by
  by_cases hN : N < 4
  · rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]; norm_num
  · have htel : ∀ k : ℕ, 4 ≤ k →
        ∏ n ∈ Finset.Icc 4 k, (1 - 1 / (n : ℝ) ^ 2) =
          (3 / 4 : ℝ) * (((k : ℝ) + 1) / (k : ℝ)) := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm : 4 ≤ m
        · have hsplit : Finset.Icc 4 (m + 1) = insert (m + 1) (Finset.Icc 4 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.prod_insert (by simp), ih hm]
          have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
          have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
          push_cast
          field_simp [hm0, hm1]
          ring
        · have hm3 : m = 3 := by omega
          subst hm3; norm_num
    rw [htel N (by omega)]
    have hge1 : (1 : ℝ) ≤ ((N : ℝ) + 1) / (N : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < N))]; linarith
    linarith

/-- Euler product expansion over primes `≤ Q` into squarefree `Q`-smooth integers. -/
lemma sing_euler_product_eq_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (f : ℕ → ℝ) (hf1 : f 1 = 1)
    (hfmul : ∀ m n, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → f (m * n) = f m * f n) :
    ∏ p ∈ P, (1 + f p) = ∑ S ∈ P.powerset, f (∏ p ∈ S, p) := by
  classical
  have hcomm : ∏ p ∈ P, (1 + f p) = ∏ p ∈ P, (f p + 1) := by
    refine Finset.prod_congr rfl fun p _ => add_comm _ _
  rw [hcomm, Finset.prod_add]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_powerset] at hS
  have h1 : ∏ p ∈ P \ S, (1 : ℝ) = 1 := Finset.prod_const_one
  rw [h1, mul_one]
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => hP p (hS hp)
  clear hS h1 hcomm
  induction S using Finset.induction_on with
  | empty => simp [hf1]
  | insert p T hpT ih =>
    have hp : p.Prime := hS_prime p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq => hS_prime q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpT, Finset.prod_insert hpT, ih hT]
    have hprod_pos : 1 ≤ ∏ q ∈ T, q :=
      Finset.one_le_prod fun q hq => (hT q hq).one_le
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : q.Prime := hT q hq
      have hne : p ≠ q := fun h => hpT (h ▸ hq)
      exact (Nat.coprime_primes hp hqp).mpr hne
    exact (hfmul p (∏ q ∈ T, q) hp.one_le hprod_pos hcop).symm

/-- Injectivity of `S ↦ ∏ p ∈ S, p` on sets of primes. -/
lemma sing_prod_primes_injective {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {S1 S2 : Finset ℕ} (h1 : S1 ∈ P.powerset) (h2 : S2 ∈ P.powerset)
    (heq : ∏ p ∈ S1, p = ∏ p ∈ S2, p) : S1 = S2 := by
  rw [Finset.mem_powerset] at h1 h2
  ext p
  constructor
  · intro hp1
    have hp : p.Prime := hP p (h1 hp1)
    have hd : p ∣ ∏ q ∈ S2, q := heq ▸ Finset.dvd_prod_of_mem id hp1
    obtain ⟨q, hq2, hpq⟩ := sing_prime_dvd_finset_prod hp S2 hd
    have hq : q.Prime := hP q (h2 hq2)
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    exact this ▸ hq2
  · intro hp2
    have hp : p.Prime := hP p (h2 hp2)
    have hd : p ∣ ∏ q ∈ S1, q := heq.symm ▸ Finset.dvd_prod_of_mem id hp2
    obtain ⟨q, hq1, hpq⟩ := sing_prime_dvd_finset_prod hp S1 hd
    have hq : q.Prime := hP q (h1 hq1)
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    exact this ▸ hq1

lemma sing_euler_lower_bound {Q : ℕ} (hQ : 10 ^ 10 ≤ Q) (z : Cyc5) :
    (3 / 10 : ℝ) ≤ ∏ p ∈ (Finset.Icc 1 Q).filter Nat.Prime, (1 + (sing_term p z).re) := by
  classical
  let P : Finset ℕ := (Finset.Icc 1 Q).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  let P5 : Finset ℕ := P.filter (fun p => 5 ≤ p)
  have hP_split : P = insert 2 (insert 3 P5) := by
    ext p
    simp only [P, P5, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hp2 : p = 2
      · left; exact hp2
      · by_cases hp3 : p = 3
        · right; left; exact hp3
        · right; right
          have hne4 : p ≠ 4 := fun h => by rw [h] at hp; exact (by decide : ¬ Nat.Prime 4) hp
          exact ⟨⟨⟨h1, h2⟩, hp⟩, by have := hp.two_le; omega⟩
    · rintro (rfl | rfl | ⟨⟨⟨h1, h2⟩, hp⟩, _⟩)
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_three⟩
      · exact ⟨⟨h1, h2⟩, hp⟩
  change (3 / 10 : ℝ) ≤ ∏ p ∈ P, (1 + (sing_term p z).re)
  rw [hP_split, Finset.prod_insert (by simp [P5]), Finset.prod_insert (by simp [P5])]
  have h2lo : (224 / 225 : ℝ) ≤ 1 + (sing_term 2 z).re := by
    have h := (sing_term_prime_bounds Nat.prime_two z).2
    simpa using h.1
  have h3lo : (6399 / 6400 : ℝ) ≤ 1 + (sing_term 3 z).re := by
    have h := (sing_term_prime_bounds Nat.prime_three z).2
    simpa using h.1
  have hP5_lo : (81 / 256 : ℝ) ≤ ∏ p ∈ P5, (1 + (sing_term p z).re) := by
    let Q5 : Finset ℕ := P5.image (fun p : ℕ => p - 1)
    have hsub : Q5 ⊆ Finset.Icc 4 Q := by
      intro n hn
      rw [Finset.mem_image] at hn
      rcases hn with ⟨p, hp, rfl⟩
      simp only [P5, P, Finset.mem_filter, Finset.mem_Icc] at hp
      rw [Finset.mem_Icc]; omega
    have hprod_ge : (3 / 4 : ℝ) ≤ ∏ p ∈ P5, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      have h1 : ∏ p ∈ P5, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
          ∏ n ∈ Q5, (1 - 1 / (n : ℝ) ^ 2) := by
        symm
        unfold Q5
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun p hp => ?_
          have hp5 : 5 ≤ p := (Finset.mem_filter.mp hp).2
          have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          rw [hcast]
        · intro p1 hp1 p2 hp2 heq
          have hp1_5 : 5 ≤ p1 := (Finset.mem_filter.mp hp1).2
          have hp2_5 : 5 ≤ p2 := (Finset.mem_filter.mp hp2).2
          dsimp only at heq
          omega
      rw [h1]
      have hmono : ∏ n ∈ Finset.Icc 4 Q, (1 - 1 / (n : ℝ) ^ 2) ≤
          ∏ n ∈ Q5, (1 - 1 / (n : ℝ) ^ 2) := by
        rw [← Finset.prod_sdiff hsub]
        have hle1 : ∏ n ∈ Finset.Icc 4 Q \ Q5, (1 - 1 / (n : ℝ) ^ 2) ≤ 1 := by
          have h1 : ∏ n ∈ Finset.Icc 4 Q \ Q5, (1 - 1 / (n : ℝ) ^ 2) ≤
              ∏ _n ∈ Finset.Icc 4 Q \ Q5, (1 : ℝ) := by
            refine sing_prod_le_prod (Finset.Icc 4 Q \ Q5) (fun n hn => ?_) (fun n _ => ?_)
            · have hn4 : 4 ≤ n := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).1
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
              have hsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
              have hdiv1 : 1 / (n : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq1 (by positivity)
              linarith
            · have hnn1 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
              linarith
          simpa using h1
        have hnn : 0 ≤ ∏ n ∈ Q5, (1 - 1 / (n : ℝ) ^ 2) := by
          refine Finset.prod_nonneg fun n hn => ?_
          have hn4 : 4 ≤ n := (Finset.mem_Icc.mp (hsub hn)).1
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          have hsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
          have hdiv1 : 1 / (n : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq1 (by positivity)
          linarith
        exact mul_le_of_le_one_left hnn hle1
      exact (sing_prod_one_sub_inv_sq_ge Q).trans hmono
    calc (81 / 256 : ℝ) = (3 / 4 : ℝ) ^ 4 := by norm_num
      _ ≤ (∏ p ∈ P5, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) hprod_ge 4
      _ = ∏ p ∈ P5, (1 - 1 / ((p : ℝ) - 1) ^ 2) ^ 4 := (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ p ∈ P5, (1 + (sing_term p z).re) := by
          refine sing_prod_le_prod P5 (fun p hp => ?_) (fun p hp => ?_)
          · have hp5 : 5 ≤ p := (Finset.mem_filter.mp hp).2
            have hpm1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
              have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
              linarith
            have hsq1 : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := one_le_pow₀ hpm1
            have hdiv1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq1 (by positivity)
            exact pow_nonneg (by linarith) 4
          · have hpp : p.Prime := hP p (Finset.mem_filter.mp hp).1
            have hp5 : 5 ≤ p := (Finset.mem_filter.mp hp).2
            have hb := (sing_term_prime_bounds hpp z).2
            have hne2 : p ≠ 2 := by omega
            have hne3 : p ≠ 3 := by omega
            simp only [hne2, hne3, ↓reduceIte] at hb
            exact hb.1
  have h23 : (224 / 225 : ℝ) * (6399 / 6400) ≤ (1 + (sing_term 2 z).re) * (1 + (sing_term 3 z).re) :=
    mul_le_mul h2lo h3lo (by norm_num) (by linarith)
  have hmul3 : ((224 / 225 : ℝ) * (6399 / 6400)) * (81 / 256) ≤
      ((1 + (sing_term 2 z).re) * (1 + (sing_term 3 z).re)) * ∏ p ∈ P5, (1 + (sing_term p z).re) :=
    mul_le_mul h23 hP5_lo (by norm_num) (by linarith)
  calc (3 / 10 : ℝ) ≤ ((224 / 225 : ℝ) * (6399 / 6400)) * (81 / 256) := by norm_num
    _ ≤ ((1 + (sing_term 2 z).re) * (1 + (sing_term 3 z).re)) * ∏ p ∈ P5, (1 + (sing_term p z).re) := hmul3
    _ = (1 + (sing_term 2 z).re) * ((1 + (sing_term 3 z).re) * ∏ p ∈ P5, (1 + (sing_term p z).re)) := by ring

lemma sing_rankin_prod_le (Q : ℕ) (z : Cyc5) :
    ∏ p ∈ (Finset.Icc 1 Q).filter Nat.Prime,
      (1 + Real.sqrt (p : ℝ) * |(sing_term p z).re|) ≤ Real.exp 9 := by
  classical
  let P : Finset ℕ := (Finset.Icc 1 Q).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  let g : ℕ → ℝ := fun q => Real.sqrt (q : ℝ) * |(sing_term q z).re|
  change ∏ p ∈ P, (1 + g p) ≤ Real.exp 9
  have hexp_le : ∏ p ∈ P, (1 + g p) ≤ Real.exp (∑ p ∈ P, g p) := by
    rw [Real.exp_sum]
    refine sing_prod_le_prod P (fun p _ => by simp only [g]; positivity) (fun p _ => ?_)
    linarith [Real.add_one_le_exp (g p)]
  refine hexp_le.trans (Real.exp_le_exp.mpr ?_)
  let P5 := P.filter (fun p => 5 ≤ p)
  have hP_sub : ∑ p ∈ P, g p ≤ g 2 + g 3 + ∑ p ∈ P5, g p := by
    have hsub : P ⊆ insert 2 (insert 3 P5) := by
      intro p hp
      simp only [Finset.mem_insert, P5, Finset.mem_filter]
      by_cases h2 : p = 2
      · left; exact h2
      · by_cases h3 : p = 3
        · right; left; exact h3
        · right; right
          have hpp := hP p hp
          have hne4 : p ≠ 4 := fun h => by rw [h] at hpp; exact (by decide : ¬ Nat.Prime 4) hpp
          exact ⟨hp, by have := hpp.two_le; omega⟩
    have h1 : ∑ p ∈ P, g p ≤ ∑ p ∈ insert 2 (insert 3 P5), g p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => mul_nonneg (Real.sqrt_nonneg (p : ℝ)) (abs_nonneg _))
    have h2n : 2 ∉ insert 3 P5 := by
      intro h; simp only [Finset.mem_insert, P5, Finset.mem_filter] at h; omega
    have h3n : 3 ∉ P5 := by
      intro h; simp only [P5, Finset.mem_filter] at h; omega
    rw [Finset.sum_insert h2n, Finset.sum_insert h3n] at h1
    linarith
  have hg2 : g 2 ≤ 1 / 100 := by
    have h := (sing_term_prime_bounds Nat.prime_two z).2
    have habs : |(sing_term 2 z).re| ≤ 1 / 225 := by simpa using h.2
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hmul : Real.sqrt 2 * |(sing_term 2 z).re| ≤ 2 * (1 / 225) :=
      mul_le_mul hsq2 habs (abs_nonneg _) (by norm_num)
    change Real.sqrt ((2 : ℕ) : ℝ) * |(sing_term 2 z).re| ≤ 1 / 100
    push_cast; linarith
  have hg3 : g 3 ≤ 1 / 100 := by
    have h := (sing_term_prime_bounds Nat.prime_three z).2
    have habs : |(sing_term 3 z).re| ≤ 1 / 6400 := by simpa using h.2
    have hsq3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hmul : Real.sqrt 3 * |(sing_term 3 z).re| ≤ 2 * (1 / 6400) :=
      mul_le_mul hsq3 habs (abs_nonneg _) (by norm_num)
    change Real.sqrt ((3 : ℕ) : ℝ) * |(sing_term 3 z).re| ≤ 1 / 100
    push_cast; linarith
  have hP5_sum : ∑ p ∈ P5, g p ≤ 8 := by
    have hstep : ∀ p ∈ P5, g p ≤ 8 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
      intro p hp
      have hpp : p.Prime := hP p (Finset.mem_filter.mp hp).1
      have habs := sing_abs_term_prime_le hpp z
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      have hsq_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
      have heq : Real.sqrt (p : ℝ) * (8 / (p : ℝ) ^ 2) =
          8 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
        have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
        field_simp [hp_pos.ne', hsq_pos.ne']
        nlinarith
      calc g p = Real.sqrt (p : ℝ) * |(sing_term p z).re| := rfl
        _ ≤ Real.sqrt (p : ℝ) * (8 / (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_left habs hsq_pos.le
        _ = 8 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := heq
    have hsub5 : P5 ⊆ Finset.Icc 5 Q := by
      intro p hp
      simp only [P5, P, Finset.mem_filter, Finset.mem_Icc] at hp
      exact Finset.mem_Icc.mpr ⟨hp.2, hp.1.1.2⟩
    calc ∑ p ∈ P5, g p
        ≤ ∑ p ∈ P5, 8 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := Finset.sum_le_sum hstep
      _ = 8 * ∑ p ∈ P5, (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := (Finset.mul_sum _ _ _).symm
      _ ≤ 8 * ∑ n ∈ Finset.Icc 5 Q, (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub5 (fun _ _ _ => by positivity)
      _ ≤ 8 * (2 / Real.sqrt ((5 - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sing_sum_inv_n_sqrt_le 5 Q (by decide)) (by norm_num)
      _ = 8 := by
          have h4 : Real.sqrt ((5 - 1 : ℕ) : ℝ) = 2 := by norm_num
          rw [h4]; ring
  linarith

/-- Uniform strict positivity of the truncated singular series `sing_series Q z` for `Q ≥ 10^10`. -/
theorem sing_series_lower_bound {Q : ℕ} (hQ : 10 ^ 10 ≤ Q) (z : Cyc5) :
    (1 / 10 : ℝ) ≤ (sing_series Q z).re ∧ (sing_series Q z).im = 0 := by
  classical
  refine ⟨?_, sing_series_im_eq_zero Q z⟩
  let P : Finset ℕ := (Finset.Icc 1 Q).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  let f : ℕ → ℝ := fun q => (sing_term q z).re
  have hf1 : f 1 = 1 := by simp [f, sing_term_one]
  have hfmul : ∀ m n, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → f (m * n) = f m * f n :=
    fun m n hm hn hc => sing_term_re_mul_of_coprime hm hn hc z
  have heuler_lo : (3 / 10 : ℝ) ≤ ∏ p ∈ P, (1 + f p) := sing_euler_lower_bound hQ z
  have hre_series : (sing_series Q z).re = ∑ q ∈ Finset.Icc 1 Q, f q := by
    unfold sing_series; rw [Complex.re_sum]
  rw [hre_series]
  have heuler_sum := sing_euler_product_eq_sum hP f hf1 hfmul
  let S_le := P.powerset.filter (fun S => ∏ p ∈ S, p ≤ Q)
  let S_gt := P.powerset.filter (fun S => Q < ∏ p ∈ S, p)
  have hsum_le : ∑ q ∈ Finset.Icc 1 Q, f q = ∑ S ∈ S_le, f (∏ p ∈ S, p) := by
    have hsf_only : ∑ q ∈ Finset.Icc 1 Q, f q =
        ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, f q := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnsf => ?_
      rw [Finset.mem_filter] at hnsf
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hns : ¬ Squarefree q := fun hs => hnsf ⟨hq, hs⟩
      simp [f, sing_term_eq_zero_of_not_squarefree hq1 hns z]
    rw [hsf_only]
    symm
    refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro S hS
      simp only [S_le, Finset.mem_filter, Finset.mem_powerset] at hS
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hpos : 1 ≤ ∏ p ∈ S, p := Finset.one_le_prod fun p hp => (hP p (hS.1 hp)).one_le
      refine ⟨⟨hpos, hS.2⟩, ?_⟩
      rw [Nat.squarefree_iff_prime_squarefree]
      intro r hr hrd
      have hr2 : r ∣ ∏ p ∈ S, p := (dvd_mul_right r r).trans hrd
      obtain ⟨p, hpS, hrp⟩ := sing_prime_dvd_finset_prod hr S hr2
      have hpeq : r = p := (Nat.prime_dvd_prime_iff_eq hr (hP p (hS.1 hpS))).mp hrp
      subst hpeq
      have hsplit : ∏ q ∈ S, q = r * ∏ q ∈ S.erase r, q := (Finset.mul_prod_erase S id hpS).symm
      rw [hsplit] at hrd
      have hrd' : r ∣ ∏ q ∈ S.erase r, q := (mul_dvd_mul_iff_left hr.ne_zero).mp hrd
      obtain ⟨q, hqS, hrq⟩ := sing_prime_dvd_finset_prod hr (S.erase r) hrd'
      have hne : q ≠ r := (Finset.mem_erase.mp hqS).1
      have hqp : q.Prime := hP q (hS.1 (Finset.mem_erase.mp hqS).2)
      exact hne ((Nat.prime_dvd_prime_iff_eq hr hqp).mp hrq).symm
    · intro S1 hS1 S2 hS2 heq
      exact sing_prod_primes_injective hP (Finset.mem_filter.mp hS1).1 (Finset.mem_filter.mp hS2).1 heq
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq
      let S := q.primeFactors
      have hSsub : S ⊆ P := by
        intro p hp
        have ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        simp only [P, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hpp.one_le, (Nat.le_of_dvd (by omega) hpd).trans hq.1.2⟩, hpp⟩
      have hprod_eq : ∏ p ∈ S, p = q := Nat.prod_primeFactors_of_squarefree hq.2
      refine ⟨S, ?_, hprod_eq⟩
      simp only [S_le, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hSsub, hprod_eq.le.trans hq.1.2⟩
  have hdiff : (∏ p ∈ P, (1 + f p)) - (∑ q ∈ Finset.Icc 1 Q, f q) =
      ∑ S ∈ S_gt, f (∏ p ∈ S, p) := by
    rw [heuler_sum, hsum_le]
    have hpart := Finset.sum_filter_add_sum_filter_not P.powerset
      (fun S => ∏ p ∈ S, p ≤ Q) (fun S => f (∏ p ∈ S, p))
    have hgt_eq : P.powerset.filter (fun S => ¬ ∏ p ∈ S, p ≤ Q) = S_gt := by
      ext S; simp [S_gt]
    rw [hgt_eq] at hpart
    linarith
  let g : ℕ → ℝ := fun q => Real.sqrt (q : ℝ) * |f q|
  have hg1 : g 1 = 1 := by simp [g, hf1]
  have hgmul : ∀ m n, 1 ≤ m → 1 ≤ n → Nat.Coprime m n → g (m * n) = g m * g n := by
    intro m n hm hn hcop
    simp only [g, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), hfmul m n hm hn hcop, abs_mul]
    ring
  have htail_rankin : |∑ S ∈ S_gt, f (∏ p ∈ S, p)| ≤
      (1 / Real.sqrt (Q : ℝ)) * ∏ p ∈ P, (1 + g p) := by
    rw [sing_euler_product_eq_sum hP g hg1 hgmul]
    have hQpos : (0 : ℝ) < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Q))
    calc |∑ S ∈ S_gt, f (∏ p ∈ S, p)|
        ≤ ∑ S ∈ S_gt, |f (∏ p ∈ S, p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ S_gt, (1 / Real.sqrt (Q : ℝ)) * g (∏ p ∈ S, p) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hgt : Q < ∏ p ∈ S, p := (Finset.mem_filter.mp hS).2
          have hsq : Real.sqrt (Q : ℝ) ≤ Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hgt.le)
          have h1 : (1 : ℝ) ≤ (1 / Real.sqrt (Q : ℝ)) * Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ) := by
            rw [one_div_mul_eq_div, one_le_div hQpos]; exact hsq
          simp only [g]
          calc |f (∏ p ∈ S, p)| = 1 * |f (∏ p ∈ S, p)| := (one_mul _).symm
            _ ≤ ((1 / Real.sqrt (Q : ℝ)) * Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ)) * |f (∏ p ∈ S, p)| :=
                mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ = (1 / Real.sqrt (Q : ℝ)) * (Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ) * |f (∏ p ∈ S, p)|) := by
                ring
      _ = (1 / Real.sqrt (Q : ℝ)) * ∑ S ∈ S_gt, g (∏ p ∈ S, p) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / Real.sqrt (Q : ℝ)) * ∑ S ∈ P.powerset, g (∏ p ∈ S, p) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun S _ _ => by simp only [g]; positivity)
  have hprod_g : ∏ p ∈ P, (1 + g p) ≤ Real.exp 9 := sing_rankin_prod_le Q z
  have hexp9 : Real.exp 9 < 20000 := by
    have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h9 : Real.exp 9 = (Real.exp 1) ^ 9 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h9]
    have hpow : (Real.exp 1) ^ 9 < (3 : ℝ) ^ 9 :=
      pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by decide : 9 ≠ 0)
    norm_num at hpow
    linarith
  have hsqrtQ : (100000 : ℝ) ≤ Real.sqrt (Q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg Q)]
    exact_mod_cast hQ
  have htail_small : |∑ S ∈ S_gt, f (∏ p ∈ S, p)| ≤ 1 / 5 := by
    calc |∑ S ∈ S_gt, f (∏ p ∈ S, p)|
        ≤ (1 / Real.sqrt (Q : ℝ)) * ∏ p ∈ P, (1 + g p) := htail_rankin
      _ ≤ (1 / 100000) * 20000 := by
          refine mul_le_mul ?_ (hprod_g.trans hexp9.le) ?_ (by positivity)
          · exact one_div_le_one_div_of_le (by norm_num) hsqrtQ
          · exact Finset.prod_nonneg fun p _ => by simp only [g]; positivity
      _ = 1 / 5 := by norm_num
  have hdiff_abs : |(∏ p ∈ P, (1 + f p)) - (∑ q ∈ Finset.Icc 1 Q, f q)| ≤ 1 / 5 := by
    rw [hdiff]; exact htail_small
  linarith [(abs_le.mp hdiff_abs).2]

end Cyc5Mitsui

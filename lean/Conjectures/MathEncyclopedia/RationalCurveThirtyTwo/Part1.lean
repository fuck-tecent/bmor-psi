import Mathlib

open Module (finrank)
open WeierstrassCurve

namespace EllipticCurveRank

structure RatEllipticCurve : Type where
  A : ℤ
  B : ℤ
  reduced (p : ℕ) : p.Prime → ¬ ((p ^ 4 : ℤ) ∣ A ∧ (p ^ 6 : ℤ) ∣ B)
  Δ_ne_zero : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0

namespace RatEllipticCurve

def toWeierstrass (E : RatEllipticCurve) : Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := E.A, a₆ := E.B }

noncomputable abbrev rank (E : RatEllipticCurve) : ℕ := finrank ℤ E.toWeierstrass.Point

open WeierstrassCurve in
instance (E : RatEllipticCurve) : E.toWeierstrass.IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr <| by
    convert mul_ne_zero (show (-16 : ℚ) ≠ 0 by norm_num) (Int.cast_ne_zero.mpr E.Δ_ne_zero)
    simp_rw [toWeierstrass, Δ, b₂, b₄, b₆, Int.cast_add, Int.cast_mul, Int.cast_pow]
    ring

end RatEllipticCurve

end EllipticCurveRank

/-!
# Existence of an elliptic curve over Q of Mordell-Weil rank at least 32

We prove that there exists a reduced short Weierstrass elliptic curve over the rationals whose
Mordell-Weil group has Z-rank at least 32. We use the record curve of rank at least 32 discovered
by Noam D. Elkies, Zev Klagsbrun, and Samuel Li (October 2026), prove the Mordell-Weil theorem for
rational short Weierstrass curves with irreducible cubic right-hand side via explicit 2-descent
and naive height descent, and certify Z-linear independence of 32 explicit rational points via
32 mod-p 2-descent homomorphisms.
-/

open scoped nonZeroDivisors NumberField
open EllipticCurveRank WeierstrassCurve Polynomial

namespace EC32Proof

/- Section 1: Irreducible cubics and absence of rational 2-torsion -/

noncomputable def cubicRat (A B : ℤ) : ℚ[X] :=
  X ^ 3 + C (A : ℚ) * X + C (B : ℚ)

lemma cubicRat_monic (A B : ℤ) : (cubicRat A B).Monic := by
  unfold cubicRat
  have h1 : (C (A : ℚ) * X + C (B : ℚ)).degree < (X ^ 3 : ℚ[X]).degree := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
    rw [Polynomial.degree_X_pow]
    refine max_lt ?_ ?_
    · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      refine lt_of_le_of_lt (add_le_add Polynomial.degree_C_le (le_of_eq Polynomial.degree_X)) ?_
      decide
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  rw [add_assoc]
  exact (Polynomial.monic_X_pow 3).add_of_left h1

lemma cubicRat_natDegree (A B : ℤ) : (cubicRat A B).natDegree = 3 := by
  have hdeg : (cubicRat A B).degree = 3 := by
    unfold cubicRat
    rw [add_assoc]
    have h1 : (C (A : ℚ) * X + C (B : ℚ)).degree < (X ^ 3 : ℚ[X]).degree := by
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
      rw [Polynomial.degree_X_pow]
      refine max_lt ?_ ?_
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        refine lt_of_le_of_lt (add_le_add Polynomial.degree_C_le (le_of_eq Polynomial.degree_X)) ?_
        decide
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    rw [Polynomial.degree_add_eq_left_of_degree_lt h1, Polynomial.degree_X_pow]
    rfl
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

lemma cubicRat_eval (A B : ℤ) (x : ℚ) :
    (cubicRat A B).eval x = x ^ 3 + (A : ℚ) * x + (B : ℚ) := by
  simp [cubicRat]

lemma cubicRat_no_rat_root_of_mod {A B : ℤ} {p : ℕ}
    (hmod : ∀ x : ZMod p, x ^ 3 + (A : ZMod p) * x + (B : ZMod p) ≠ 0) :
    ∀ x : ℚ, (cubicRat A B).eval x ≠ 0 := by
  intro x hx
  rw [cubicRat_eval] at hx
  have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hnum_eq : x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3 = 0 := by
    have hq : ((x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
      have hxd : (x.num : ℚ) = x * (x.den : ℚ) := by
        rw [← Rat.mul_den_eq_num]
      push_cast
      rw [hxd]
      linear_combination (x.den : ℚ) ^ 3 * hx
    exact_mod_cast hq
  have hdvd : (x.den : ℤ) ∣ x.num ^ 3 := by
    refine ⟨-(A * x.num * (x.den : ℤ) + B * (x.den : ℤ) ^ 2), ?_⟩
    linarith
  have hcop : IsCoprime (x.den : ℤ) x.num := (Rat.isCoprime_num_den x).symm
  have hdvd1 : (x.den : ℤ) ∣ 1 := by
    have hcop3 : IsCoprime (x.den : ℤ) (x.num ^ 3) := hcop.pow_right
    obtain ⟨u, v, huv⟩ := hcop3
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨u + v * k, ?_⟩
    linear_combination -huv + v * hk
  have hden1 : x.den = 1 := by
    have hle : x.den ∣ 1 := Int.natCast_dvd_natCast.mp hdvd1
    exact Nat.eq_one_of_dvd_one hle
  have hz : x.num ^ 3 + A * x.num + B = 0 := by
    simpa [hden1] using hnum_eq
  have hzp := congr_arg (Int.cast : ℤ → ZMod p) hz
  push_cast at hzp
  exact hmod (x.num : ZMod p) hzp

lemma irreducible_cubicRat_of_mod {A B : ℤ} {p : ℕ}
    (hmod : ∀ x : ZMod p, x ^ 3 + (A : ZMod p) * x + (B : ZMod p) ≠ 0) :
    Irreducible (cubicRat A B) := by
  have hno := cubicRat_no_rat_root_of_mod hmod
  have hdeg3 := cubicRat_natDegree A B
  have hne0 : cubicRat A B ≠ 0 := (cubicRat_monic A B).ne_zero
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro g h hgh
    have hg0 : g ≠ 0 := fun hg => hne0 (by simp [hgh, hg])
    have hh0 : h ≠ 0 := fun hh => hne0 (by simp [hgh, hh])
    have hdeg_add : g.natDegree + h.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hdeg3]
    by_cases hg : g.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hg]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc
        apply hg0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hg, hc, map_zero]))
    · by_cases hh : h.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hh]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro hc
          apply hh0
          rw [Polynomial.eq_C_of_natDegree_eq_zero hh, hc, map_zero]))
      · exfalso
        have hlin : g.natDegree = 1 ∨ h.natDegree = 1 := by omega
        have eval_of_deg1 : ∀ q : ℚ[X], q.natDegree = 1 → ∃ r : ℚ, q.eval r = 0 := by
          intro q hq
          let c0 := q.coeff 0
          let c1 := q.coeff 1
          refine ⟨-c0 / c1, ?_⟩
          have hq1 : c1 ≠ 0 := by
            show q.coeff 1 ≠ 0
            rw [← hq]
            exact Polynomial.leadingCoeff_ne_zero.mpr (by
              intro h0
              rw [h0, Polynomial.natDegree_zero] at hq
              omega)
          have hqeq : q = C c1 * X + C c0 := Polynomial.eq_X_add_C_of_degree_le_one
            (Polynomial.degree_le_of_natDegree_le (le_of_eq hq))
          rw [hqeq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          field_simp [hq1]
          ring
        rcases hlin with hg1 | hh1
        · obtain ⟨r, hr⟩ := eval_of_deg1 g hg1
          exact hno r (by rw [hgh, Polynomial.eval_mul, hr, zero_mul])
        · obtain ⟨r, hr⟩ := eval_of_deg1 h hh1
          exact hno r (by rw [hgh, Polynomial.eval_mul, hr, mul_zero])

lemma short_equation_iff (E : RatEllipticCurve) (x y : ℚ) :
    E.toWeierstrass.Equation x y ↔ y ^ 2 = x ^ 3 + (E.A : ℚ) * x + (E.B : ℚ) := by
  simp only [WeierstrassCurve.Affine.equation_iff, RatEllipticCurve.toWeierstrass]
  constructor <;> intro h <;> linarith

lemma short_negY (E : RatEllipticCurve) (x y : ℚ) :
    E.toWeierstrass.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, RatEllipticCurve.toWeierstrass]

lemma short_y_ne_zero_of_no_root (E : RatEllipticCurve)
    (hno : ∀ x : ℚ, (cubicRat E.A E.B).eval x ≠ 0)
    {x y : ℚ} (h : E.toWeierstrass.Equation x y) : y ≠ 0 := by
  intro hy
  rw [short_equation_iff, hy] at h
  apply hno x
  rw [cubicRat_eval]
  linarith

lemma short_no_two_torsion (E : RatEllipticCurve)
    (hno : ∀ x : ℚ, (cubicRat E.A E.B).eval x ≠ 0)
    (P : E.toWeierstrass.Point) (h2 : (2 : ℤ) • P = 0) : P = 0 := by
  rcases P with _ | ⟨x, y, hns⟩
  · rfl
  · exfalso
    have hy0 : y ≠ 0 := short_y_ne_zero_of_no_root E hno hns.1
    have hadd : WeierstrassCurve.Affine.Point.some x y hns +
        WeierstrassCurve.Affine.Point.some x y hns = 0 := by
      simpa [two_zsmul] using h2
    have hyn : y ≠ E.toWeierstrass.negY x y := by
      rw [short_negY]
      intro heq
      exact hy0 (by linarith)
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyn] at hadd
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ hadd

/- Section 2: Weak Mordell-Weil via explicit 2-descent in Q[X]/(X^3 + A X + B) -/

section WeakMordellWeil

variable (E : RatEllipticCurve) [hirr : Fact (Irreducible (cubicRat E.A E.B))]

abbrev KField : Type := AdjoinRoot (cubicRat E.A E.B)

noncomputable abbrev theta : KField E := AdjoinRoot.root (cubicRat E.A E.B)

omit hirr in
lemma cubicRat_ne_zero : cubicRat E.A E.B ≠ 0 := (cubicRat_monic E.A E.B).ne_zero

lemma theta_cube :
    theta E ^ 3 + ((E.A : ℚ) : KField E) * theta E + ((E.B : ℚ) : KField E) = 0 := by
  have h := AdjoinRoot.eval₂_root (cubicRat E.A E.B)
  change Polynomial.eval₂ (AdjoinRoot.of (cubicRat E.A E.B)) (theta E)
    (X ^ 3 + C (E.A : ℚ) * X + C (E.B : ℚ)) = 0 at h
  rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  simpa only [← AdjoinRoot.algebraMap_eq, eq_ratCast] using h

lemma no_rat_root_of_irreducible : ∀ x : ℚ, (cubicRat E.A E.B).eval x ≠ 0 := by
  intro x hx
  have hdvd : (X - C x) ∣ cubicRat E.A E.B := Polynomial.dvd_iff_isRoot.mpr hx
  obtain ⟨q, hq⟩ := hdvd
  have h1 := hirr.out.isUnit_or_isUnit hq
  rcases h1 with hu | hu
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    omega
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hq0 : q ≠ 0 := fun h0 => cubicRat_ne_zero E (by simp [hq, h0])
    have h3 := cubicRat_natDegree E.A E.B
    rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hq0,
      Polynomial.natDegree_X_sub_C, hdeg] at h3
    omega

lemma x_sub_theta_ne_zero (x : ℚ) : (x : KField E) - theta E ≠ 0 := by
  intro h
  have hth : theta E = (x : KField E) := (sub_eq_zero.mp h).symm
  have h0 := theta_cube E
  rw [hth] at h0
  have hq : ((x ^ 3 + (E.A : ℚ) * x + (E.B : ℚ) : ℚ) : KField E) = 0 := by
    push_cast
    exact h0
  have hq0 : x ^ 3 + (E.A : ℚ) * x + (E.B : ℚ) = 0 := by
    exact_mod_cast hq
  exact no_rat_root_of_irreducible E x (by rw [cubicRat_eval]; exact hq0)

noncomputable def pbK : PowerBasis ℚ (KField E) :=
  AdjoinRoot.powerBasis (cubicRat_ne_zero E)

lemma pbK_dim : (pbK E).dim = 3 := by
  simp [pbK, AdjoinRoot.powerBasis_dim, cubicRat_natDegree]

lemma pbK_gen : (pbK E).gen = theta E := by
  simp [pbK, AdjoinRoot.powerBasis_gen]

lemma KField_basis_repr (z : KField E) :
    ∃ u v w : ℚ, z = (u : KField E) + (v : KField E) * theta E + (w : KField E) * theta E ^ 2 := by
  let b := (pbK E).basis
  let c := b.repr z
  have hdim : (pbK E).dim = 3 := pbK_dim E
  refine ⟨c ⟨0, by omega⟩, c ⟨1, by omega⟩, c ⟨2, by omega⟩, ?_⟩
  have hsum := (b.sum_repr z).symm
  have h3 : (∑ i : Fin (pbK E).dim, c i • b i) =
      c ⟨0, by omega⟩ • b ⟨0, by omega⟩ +
      c ⟨1, by omega⟩ • b ⟨1, by omega⟩ +
      c ⟨2, by omega⟩ • b ⟨2, by omega⟩ := by
    have heq : (Finset.univ : Finset (Fin (pbK E).dim)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq,
        true_iff]
      omega
    rw [heq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ring
    · simp
    · simp
  rw [h3] at hsum
  simp only [b, PowerBasis.coe_basis, pbK_gen, pow_zero, pow_one, Algebra.smul_def,
    eq_ratCast, mul_one] at hsum
  exact hsum

lemma KField_basis_inj {u₁ v₁ w₁ u₂ v₂ w₂ : ℚ}
    (h : (u₁ : KField E) + (v₁ : KField E) * theta E + (w₁ : KField E) * theta E ^ 2 =
         (u₂ : KField E) + (v₂ : KField E) * theta E + (w₂ : KField E) * theta E ^ 2) :
    u₁ = u₂ ∧ v₁ = v₂ ∧ w₁ = w₂ := by
  let b := (pbK E).basis
  have hdim : (pbK E).dim = 3 := pbK_dim E
  let f : Fin (pbK E).dim → ℚ := fun i =>
    if i.1 = 0 then u₁ - u₂ else if i.1 = 1 then v₁ - v₂ else w₁ - w₂
  have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent f
  have hsum0 : ∑ i : Fin (pbK E).dim, f i • b i = 0 := by
    have heq : (Finset.univ : Finset (Fin (pbK E).dim)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
      ext ⟨i, hi⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq,
        true_iff]
      omega
    rw [heq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [f, b, PowerBasis.coe_basis, pbK_gen, pow_zero, pow_one, ↓reduceIte,
        one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Algebra.smul_def,
        eq_ratCast, mul_one, Rat.cast_sub]
      linear_combination h
    · simp
    · simp
  have h0 := hlin hsum0 ⟨0, by omega⟩
  have h1 := hlin hsum0 ⟨1, by omega⟩
  have h2 := hlin hsum0 ⟨2, by omega⟩
  simp only [f, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    at h0 h1 h2
  exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

def sqSubgroup (F : Type*) [Field F] : Subgroup Fˣ :=
  MonoidHom.range (powMonoidHom 2 : Fˣ →* Fˣ)

lemma mem_sqSubgroup_iff {F : Type*} [Field F] (u : Fˣ) :
    u ∈ sqSubgroup F ↔ ∃ v : Fˣ, v ^ 2 = u :=
  Iff.rfl

lemma mk_sq_eq_one {F : Type*} [Field F] (v : Fˣ) :
    (QuotientGroup.mk (v ^ 2) : Fˣ ⧸ sqSubgroup F) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨v, rfl⟩

lemma mul_three_x_sub_theta_eq_sq {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : E.toWeierstrass.Equation x₁ y₁) (h₂ : E.toWeierstrass.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toWeierstrass.negY x₂ y₂)) :
    let ℓ := E.toWeierstrass.slope x₁ x₂ y₁ y₂
    let x₃ := E.toWeierstrass.addX x₁ x₂ ℓ
    let ν := y₁ - ℓ * x₁
    ((x₁ : KField E) - theta E) * ((x₂ : KField E) - theta E) * ((x₃ : KField E) - theta E) =
      ((ℓ : KField E) * theta E + (ν : KField E)) ^ 2 := by
  intro ℓ x₃ ν
  have heq1 : y₁ ^ 2 = x₁ ^ 3 + (E.A : ℚ) * x₁ + (E.B : ℚ) := (short_equation_iff E x₁ y₁).mp h₁
  have heq2 : y₂ ^ 2 = x₂ ^ 3 + (E.A : ℚ) * x₂ + (E.B : ℚ) := (short_equation_iff E x₂ y₂).mp h₂
  have hx₃ : x₃ = ℓ ^ 2 - x₁ - x₂ := by
    simp only [x₃, WeierstrassCurve.Affine.addX, RatEllipticCurve.toWeierstrass]
    ring
  have hth : theta E ^ 3 + ((E.A : ℚ) : KField E) * theta E + ((E.B : ℚ) : KField E) = 0 :=
    theta_cube E
  have hcoef1 : (E.A : ℚ) - (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) = 2 * ℓ * ν := by
    by_cases hx : x₁ = x₂
    · have hy_eq : y₁ = y₂ := by
        have hsq : y₁ ^ 2 = y₂ ^ 2 := by rw [heq1, heq2, hx]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · exact h
        · exfalso; exact hxy ⟨hx, by rw [short_negY]; exact h⟩
      have hy1_ne : y₁ ≠ 0 := short_y_ne_zero_of_no_root E (no_rat_root_of_irreducible E) h₁
      have hℓ : ℓ = (3 * x₁ ^ 2 + (E.A : ℚ)) / (2 * y₁) := by
        have hyn' : y₁ ≠ -y₁ := fun h => hy1_ne (by linarith)
        simp only [ℓ, WeierstrassCurve.Affine.slope, hx, ← hy_eq, ↓reduceIte]
        rw [short_negY, if_neg hyn']
        simp only [RatEllipticCurve.toWeierstrass]
        ring
      have h2yℓ : 2 * y₁ * ℓ = 3 * x₁ ^ 2 + (E.A : ℚ) := by
        rw [hℓ]; field_simp [hy1_ne]
      rw [hx₃, ← hx]
      simp only [ν]
      linear_combination -h2yℓ
    · have hℓ : ℓ = (y₁ - y₂) / (x₁ - x₂) := by
        simp only [ℓ, WeierstrassCurve.Affine.slope, hx, ↓reduceIte]
      have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      have hℓdx : ℓ * (x₁ - x₂) = y₁ - y₂ := by
        rw [hℓ]; field_simp [hdx]
      have hdiff : (y₁ - y₂) * (y₁ + y₂) = (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + (E.A : ℚ)) := by
        linear_combination heq1 - heq2
      have h2 : (x₁ - x₂) * ((E.A : ℚ) - (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) - 2 * ℓ * ν) = 0 := by
        rw [hx₃]
        simp only [ν]
        linear_combination -hdiff + (ℓ * (x₁ - x₂) + (y₁ - y₂) - 2 * y₁) * hℓdx
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hdx)
  have hcoef0 : x₁ * x₂ * x₃ + (E.B : ℚ) = ν ^ 2 := by
    have hq : x₁ * x₂ * x₃ + (E.B : ℚ) - ν ^ 2 =
        (x₁ ^ 3 + (E.A : ℚ) * x₁ + (E.B : ℚ) - y₁ ^ 2) -
        x₁ * ((E.A : ℚ) - (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) - 2 * ℓ * ν) -
        x₁ ^ 2 * (x₁ + x₂ + x₃ - ℓ ^ 2) := by
      simp only [ν]
      ring
    have hsum : x₁ + x₂ + x₃ - ℓ ^ 2 = 0 := by linarith [hx₃]
    have hc1 : (E.A : ℚ) - (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) - 2 * ℓ * ν = 0 := by linarith [hcoef1]
    have he1 : x₁ ^ 3 + (E.A : ℚ) * x₁ + (E.B : ℚ) - y₁ ^ 2 = 0 := by linarith [heq1]
    rw [hsum, hc1, he1] at hq
    linarith
  have hsumK : ((x₁ : KField E) + (x₂ : KField E) + (x₃ : KField E)) = (ℓ : KField E) ^ 2 := by
    exact_mod_cast (by linarith [hx₃] : x₁ + x₂ + x₃ = ℓ ^ 2)
  have hc1K : ((E.A : ℚ) : KField E) -
      ((x₁ : KField E) * (x₂ : KField E) + (x₁ : KField E) * (x₃ : KField E) +
        (x₂ : KField E) * (x₃ : KField E)) = 2 * (ℓ : KField E) * (ν : KField E) := by
    exact_mod_cast hcoef1
  have hc0K : (x₁ : KField E) * (x₂ : KField E) * (x₃ : KField E) + ((E.B : ℚ) : KField E) =
      (ν : KField E) ^ 2 := by
    exact_mod_cast hcoef0
  linear_combination -hth + theta E ^ 2 * hsumK + theta E * hc1K + hc0K

noncomputable def phiFun (P : E.toWeierstrass.Point) :
    Additive ((KField E)ˣ ⧸ sqSubgroup (KField E)) :=
  match P with
  | .zero => 0
  | .some x _ _ =>
      Additive.ofMul (QuotientGroup.mk (Units.mk0 ((x : KField E) - theta E)
        (x_sub_theta_ne_zero E x)))

/-- The 2-descent group homomorphism from `E(Q)` to `Kˣ / (Kˣ)^2`. -/
noncomputable def phi : E.toWeierstrass.Point →+ Additive ((KField E)ˣ ⧸ sqSubgroup (KField E)) where
  toFun := phiFun E
  map_zero' := rfl
  map_add' P Q := by
    rcases P with _ | ⟨x₁, y₁, h₁⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add]
      exact (zero_add (phiFun E Q)).symm
    rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero]
      exact (add_zero (phiFun E (.some x₁ y₁ h₁))).symm
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toWeierstrass.negY x₂ y₂
    · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      change Additive.ofMul (1 : (KField E)ˣ ⧸ sqSubgroup (KField E)) =
        Additive.ofMul (QuotientGroup.mk (Units.mk0 _ _)) +
        Additive.ofMul (QuotientGroup.mk (Units.mk0 _ _))
      rw [← ofMul_mul, ← QuotientGroup.mk_mul, Equiv.apply_eq_iff_eq, eq_comm]
      have hsq : Units.mk0 ((x₁ : KField E) - theta E) (x_sub_theta_ne_zero E x₁) *
          Units.mk0 ((x₂ : KField E) - theta E) (x_sub_theta_ne_zero E x₂) =
          (Units.mk0 ((x₁ : KField E) - theta E) (x_sub_theta_ne_zero E x₁)) ^ 2 := by
        ext; simp [hxy.1, sq]
      rw [hsq]
      exact mk_sq_eq_one _
    · rw [WeierstrassCurve.Affine.Point.add_some hxy]
      change Additive.ofMul (QuotientGroup.mk (Units.mk0 _ _)) =
        Additive.ofMul (QuotientGroup.mk (Units.mk0 _ _)) +
        Additive.ofMul (QuotientGroup.mk (Units.mk0 _ _))
      rw [← ofMul_mul, ← QuotientGroup.mk_mul, Equiv.apply_eq_iff_eq,
        QuotientGroup.eq]
      let ℓ := E.toWeierstrass.slope x₁ x₂ y₁ y₂
      let x₃ := E.toWeierstrass.addX x₁ x₂ ℓ
      let ν := y₁ - ℓ * x₁
      have hmul : ((x₁ : KField E) - theta E) * ((x₂ : KField E) - theta E) *
          ((x₃ : KField E) - theta E) = ((ℓ : KField E) * theta E + (ν : KField E)) ^ 2 :=
        mul_three_x_sub_theta_eq_sq E h₁.1 h₂.1 hxy
      have hline_ne : (ℓ : KField E) * theta E + (ν : KField E) ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num)] at hmul
        have hne : ((x₁ : KField E) - theta E) * ((x₂ : KField E) - theta E) *
            ((x₃ : KField E) - theta E) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (x_sub_theta_ne_zero E x₁) (x_sub_theta_ne_zero E x₂))
            (x_sub_theta_ne_zero E x₃)
        exact hne hmul
      refine ⟨Units.mk0 (((ℓ : KField E) * theta E + (ν : KField E)) /
          ((x₃ : KField E) - theta E)) (div_ne_zero hline_ne (x_sub_theta_ne_zero E x₃)), ?_⟩
      ext
      simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul,
        Units.val_inv_eq_inv_val, Units.val_mk0]
      have hx3_ne : (x₃ : KField E) - theta E ≠ 0 := x_sub_theta_ne_zero E x₃
      change (((ℓ : KField E) * theta E + (ν : KField E)) / ((x₃ : KField E) - theta E)) ^ 2 =
        ((x₃ : KField E) - theta E)⁻¹ *
          (((x₁ : KField E) - theta E) * ((x₂ : KField E) - theta E))
      rw [div_pow, ← div_eq_inv_mul, div_eq_div_iff (pow_ne_zero 2 hx3_ne) hx3_ne]
      linear_combination -((x₃ : KField E) - theta E) * hmul

lemma phi_some {x y : ℚ} (h : E.toWeierstrass.Nonsingular x y) :
    phi E (.some x y h) =
      Additive.ofMul (QuotientGroup.mk (Units.mk0 ((x : KField E) - theta E)
        (x_sub_theta_ne_zero E x))) := rfl

/-- Exactness of the 2-descent map: `ker(phi) = 2 • E(Q)`. -/
lemma phi_eq_zero_iff (P : E.toWeierstrass.Point) :
    phi E P = 0 ↔ ∃ Q : E.toWeierstrass.Point, (2 : ℤ) • Q = P := by
  constructor
  · intro hP
    rcases P with _ | ⟨x₀, y₀, h₀⟩
    · exact ⟨0, by change (2 : ℤ) • (0 : E.toWeierstrass.Point) = 0; rw [zsmul_zero]⟩
    · rw [phi_some] at hP
      have hq1 : (QuotientGroup.mk (Units.mk0 ((x₀ : KField E) - theta E)
          (x_sub_theta_ne_zero E x₀)) : (KField E)ˣ ⧸ sqSubgroup (KField E)) = 1 :=
        Additive.ofMul.injective hP
      obtain ⟨α, hα⟩ := (QuotientGroup.eq_one_iff _).mp hq1
      have hα_eq : ((α : KField E)) ^ 2 = (x₀ : KField E) - theta E := by
        simpa [Units.ext_iff] using congr_arg Units.val hα
      obtain ⟨u, v, w, hα_repr⟩ := KField_basis_repr E (α : KField E)
      have hw : w ≠ 0 := by
        intro hw0
        have hsq : ((u : KField E) + (v : KField E) * theta E) ^ 2 =
            (x₀ : KField E) - theta E := by
          rw [← hα_eq, hα_repr, hw0]
          push_cast
          ring
        have hlin : ((u ^ 2 : ℚ) : KField E) + ((2 * u * v : ℚ) : KField E) * theta E +
            ((v ^ 2 : ℚ) : KField E) * theta E ^ 2 =
            (x₀ : KField E) + ((-1 : ℚ) : KField E) * theta E +
            ((0 : ℚ) : KField E) * theta E ^ 2 := by
          push_cast
          linear_combination hsq
        obtain ⟨_, hv1, hv2⟩ := KField_basis_inj E hlin
        have hv0 : v = 0 := sq_eq_zero_iff.mp hv2
        rw [hv0] at hv1
        norm_num at hv1
      let x₁ : ℚ := v / w
      let ℓ : ℚ := x₁ * v - u + (E.A : ℚ) * w
      let ν : ℚ := x₁ * u + (E.B : ℚ) * w
      have hth := theta_cube E
      have hprod : ((x₁ : KField E) - theta E) * (α : KField E) =
          (ℓ : KField E) * theta E + (ν : KField E) := by
        rw [hα_repr]
        have hx1w : (x₁ : KField E) * (w : KField E) = (v : KField E) := by
          exact_mod_cast (div_mul_cancel₀ v hw)
        have hℓK : (ℓ : KField E) = (x₁ : KField E) * (v : KField E) - (u : KField E) +
            ((E.A : ℚ) : KField E) * (w : KField E) := by push_cast [ℓ]; rfl
        have hνK : (ν : KField E) = (x₁ : KField E) * (u : KField E) +
            ((E.B : ℚ) : KField E) * (w : KField E) := by push_cast [ν]; rfl
        rw [hℓK, hνK]
        linear_combination -(w : KField E) * hth + theta E ^ 2 * hx1w
      have hprod_sq : ((x₁ : KField E) - theta E) ^ 2 * ((x₀ : KField E) - theta E) =
          ((ℓ : KField E) * theta E + (ν : KField E)) ^ 2 := by
        rw [← hα_eq, ← mul_pow, hprod]
      have hpoly : ((x₁ ^ 2 * x₀ + (E.B : ℚ) : ℚ) : KField E) +
          (((E.A : ℚ) - x₁ ^ 2 - 2 * x₁ * x₀ : ℚ) : KField E) * theta E +
          ((2 * x₁ + x₀ : ℚ) : KField E) * theta E ^ 2 =
          ((ν ^ 2 : ℚ) : KField E) + ((2 * ℓ * ν : ℚ) : KField E) * theta E +
          ((ℓ ^ 2 : ℚ) : KField E) * theta E ^ 2 := by
        rw [Rat.cast_intCast, Rat.cast_intCast] at hth
        push_cast
        linear_combination hprod_sq + hth
      obtain ⟨hc0, hc1, hc2⟩ := KField_basis_inj E hpoly
      let y₁ : ℚ := ℓ * x₁ + ν
      have hy1_eq : E.toWeierstrass.Equation x₁ y₁ := by
        rw [short_equation_iff]
        simp only [y₁]
        linear_combination x₁ ^ 2 * hc2.symm + x₁ * hc1.symm + hc0.symm
      have hy1_ne : y₁ ≠ 0 := short_y_ne_zero_of_no_root E (no_rat_root_of_irreducible E) hy1_eq
      have hQ_ns : E.toWeierstrass.Nonsingular x₁ y₁ := by
        rw [WeierstrassCurve.Affine.nonsingular_iff]
        refine ⟨hy1_eq, Or.inr ?_⟩
        simp only [RatEllipticCurve.toWeierstrass]
        intro h; exact hy1_ne (by linarith)
      have hslope : E.toWeierstrass.slope x₁ x₁ y₁ y₁ = ℓ := by
        have hyn' : y₁ ≠ -y₁ := fun h => hy1_ne (by linarith)
        simp only [WeierstrassCurve.Affine.slope, ↓reduceIte]
        rw [short_negY, if_neg hyn']
        simp only [RatEllipticCurve.toWeierstrass]
        have h2yℓ : 2 * y₁ * ℓ = 3 * x₁ ^ 2 + (E.A : ℚ) := by
          simp only [y₁]
          linear_combination 2 * x₁ * hc2.symm + hc1.symm
        field_simp [hy1_ne]
        linarith
      have haddX : E.toWeierstrass.addX x₁ x₁ (E.toWeierstrass.slope x₁ x₁ y₁ y₁) = x₀ := by
        rw [hslope]
        simp only [WeierstrassCurve.Affine.addX, RatEllipticCurve.toWeierstrass]
        linarith [hc2]
      let Q : E.toWeierstrass.Point := .some x₁ y₁ hQ_ns
      have hyn : y₁ ≠ E.toWeierstrass.negY x₁ y₁ := by
        rw [short_negY]; intro h; exact hy1_ne (by linarith)
      have h2Q : (2 : ℤ) • Q = .some _ _ (WeierstrassCurve.Affine.nonsingular_add hQ_ns hQ_ns
          (fun h => hyn h.2)) := by
        rw [two_zsmul]
        exact WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyn
      have hXeq : (2 : ℤ) • Q = .some x₀ y₀ h₀ ∨ (2 : ℤ) • Q = -(.some x₀ y₀ h₀) := by
        rw [h2Q]
        exact WeierstrassCurve.Affine.Point.X_eq_iff.mp haddX
      rcases hXeq with h | h
      · exact ⟨Q, h⟩
      · refine ⟨-Q, ?_⟩
        rw [zsmul_neg, h, neg_neg]
  · rintro ⟨Q, rfl⟩
    rw [map_zsmul]
    rcases h : phi E Q with x
    change (2 : ℤ) • x = 0
    rw [two_zsmul]
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
    have hx : x = Additive.ofMul (QuotientGroup.mk u) := by
      rw [hu]; rfl
    rw [hx, ← ofMul_mul, ← QuotientGroup.mk_mul, ← sq]
    change Additive.ofMul (QuotientGroup.mk (u ^ 2)) = Additive.ofMul 1
    rw [mk_sq_eq_one]

/-- Integrality of `theta` over `Z`. -/
lemma theta_isIntegral : IsIntegral ℤ (theta E) := by
  refine ⟨X ^ 3 + C E.A * X + C E.B, ?_, ?_⟩
  · have h1 : (C E.A * X + C E.B : ℤ[X]).degree < (X ^ 3 : ℤ[X]).degree := by
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
      rw [Polynomial.degree_X_pow]
      refine max_lt ?_ ?_
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        refine lt_of_le_of_lt (add_le_add Polynomial.degree_C_le (le_of_eq Polynomial.degree_X)) ?_
        decide
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    rw [add_assoc]
    exact (Polynomial.monic_X_pow 3).add_of_left h1
  · rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hcube := theta_cube E
    rw [Rat.cast_intCast, Rat.cast_intCast] at hcube
    simpa only [eq_intCast] using hcube

noncomputable def thetaInt : 𝓞 (KField E) := ⟨theta E, theta_isIntegral E⟩

lemma thetaInt_coe : ((thetaInt E : 𝓞 (KField E)) : KField E) = theta E := rfl

lemma thetaInt_cube :
    thetaInt E ^ 3 + (E.A : 𝓞 (KField E)) * thetaInt E + (E.B : 𝓞 (KField E)) = 0 := by
  apply Subtype.ext
  change algebraMap (𝓞 (KField E)) (KField E)
    (thetaInt E ^ 3 + (E.A : 𝓞 (KField E)) * thetaInt E + (E.B : 𝓞 (KField E))) = 0
  rw [map_add, map_add, map_mul, map_pow, map_intCast, map_intCast]
  change theta E ^ 3 + (E.A : KField E) * theta E + (E.B : KField E) = 0
  have hcube := theta_cube E
  rw [Rat.cast_intCast, Rat.cast_intCast] at hcube
  exact hcube

noncomputable def fDerivInt : 𝓞 (KField E) := 3 * thetaInt E ^ 2 + (E.A : 𝓞 (KField E))

lemma fDerivInt_ne_zero : fDerivInt E ≠ 0 := by
  intro h
  have hK : algebraMap (𝓞 (KField E)) (KField E) (fDerivInt E) = 0 := by
    rw [h, map_zero]
  simp only [fDerivInt, map_add, map_mul, map_pow, map_ofNat, map_intCast] at hK
  change 3 * theta E ^ 2 + (E.A : KField E) = 0 at hK
  have hlin : ((E.A : ℚ) : KField E) + ((0 : ℚ) : KField E) * theta E +
      ((3 : ℚ) : KField E) * theta E ^ 2 =
      ((0 : ℚ) : KField E) + ((0 : ℚ) : KField E) * theta E +
      ((0 : ℚ) : KField E) * theta E ^ 2 := by
    push_cast
    linear_combination hK
  obtain ⟨_, _, h3⟩ := KField_basis_inj E hlin
  norm_num at h3

/-- If `b^3 = e^2` in `N` with `b > 0`, then `b = d^2` and `e = d^3` for some `d : N`. -/
lemma exists_sq_cube_of_cube_eq_sq {b e : ℕ} (hb : 0 < b) (hbe : b ^ 3 = e ^ 2) :
    ∃ d : ℕ, 0 < d ∧ b = d ^ 2 ∧ e = d ^ 3 := by
  let q : ℚ := (e : ℚ) / (b : ℚ)
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hq2 : q ^ 2 = (b : ℚ) := by
    simp only [q]
    field_simp [hbQ]
    exact_mod_cast hbe.symm
  have hden2 : (q.num : ℤ) ^ 2 = (b : ℤ) * (q.den : ℤ) ^ 2 := by
    have hqnum : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
    have hq' : ((q.num ^ 2 : ℤ) : ℚ) = ((b * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [hqnum]
      linear_combination (q.den : ℚ) ^ 2 * hq2
    exact_mod_cast hq'
  have hcop : IsCoprime (q.den : ℤ) q.num := (Rat.isCoprime_num_den q).symm
  have hdvd : (q.den : ℤ) ∣ q.num ^ 2 := ⟨(b : ℤ) * q.den, by linarith⟩
  have hdvd1 : (q.den : ℤ) ∣ 1 := by
    obtain ⟨u, v, huv⟩ := hcop.pow_right (n := 2)
    obtain ⟨k, hk⟩ := hdvd
    exact ⟨u + v * k, by linear_combination -huv + v * hk⟩
  have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hdvd1)
  have hb_eq : b = q.num.natAbs ^ 2 := by
    simp only [hden1, Nat.cast_one, one_pow, mul_one] at hden2
    zify
    rw [sq_abs]
    linarith
  have hd_pos : 0 < q.num.natAbs := by
    by_contra h0
    have h0' : q.num.natAbs = 0 := by omega
    rw [h0'] at hb_eq
    omega
  have he_eq : e = q.num.natAbs ^ 3 := by
    have hsq : e ^ 2 = (q.num.natAbs ^ 3) ^ 2 := by
      rw [← hbe, hb_eq]
      ring
    exact (Nat.pow_left_injective (by norm_num : 2 ≠ 0)) hsq
  exact ⟨q.num.natAbs, hd_pos, hb_eq, he_eq⟩

omit hirr in
/-- Every rational point `(x, y)` on `y^2 = x^3 + A x + B` has `x = u / d^2`, `y = v / d^3` with
`IsCoprime u d` and `d > 0`. -/
lemma rat_point_coords {x y : ℚ} (h : E.toWeierstrass.Equation x y) :
    ∃ (u v : ℤ) (d : ℕ), 0 < d ∧ IsCoprime u (d : ℤ) ∧
      x = (u : ℚ) / (d : ℚ) ^ 2 ∧ y = (v : ℚ) / (d : ℚ) ^ 3 := by
  rw [short_equation_iff] at h
  have hb_pos : 0 < x.den := x.pos
  have he_pos : 0 < y.den := y.pos
  have hclear : y.num ^ 2 * (x.den : ℤ) ^ 3 =
      (y.den : ℤ) ^ 2 * (x.num ^ 3 + E.A * x.num * (x.den : ℤ) ^ 2 + E.B * (x.den : ℤ) ^ 3) := by
    have hxq : (x.num : ℚ) = x * (x.den : ℚ) := (Rat.mul_den_eq_num x).symm
    have hyq : (y.num : ℚ) = y * (y.den : ℚ) := (Rat.mul_den_eq_num y).symm
    have hq : ((y.num ^ 2 * (x.den : ℤ) ^ 3 : ℤ) : ℚ) =
        (((y.den : ℤ) ^ 2 * (x.num ^ 3 + E.A * x.num * (x.den : ℤ) ^ 2 +
          E.B * (x.den : ℤ) ^ 3) : ℤ) : ℚ) := by
      push_cast
      rw [hxq, hyq]
      linear_combination (y.den : ℚ) ^ 2 * (x.den : ℚ) ^ 3 * h
    exact_mod_cast hq
  have hcop_y : IsCoprime ((y.den : ℤ) ^ 2) (y.num ^ 2) :=
    (Rat.isCoprime_num_den y).symm.pow
  have hcop_x : IsCoprime ((x.den : ℤ) ^ 3)
      (x.num ^ 3 + E.A * x.num * (x.den : ℤ) ^ 2 + E.B * (x.den : ℤ) ^ 3) := by
    have h1 : IsCoprime (x.den : ℤ)
        (x.num ^ 3 + E.A * x.num * (x.den : ℤ) ^ 2 + E.B * (x.den : ℤ) ^ 3) := by
      obtain ⟨r, s, hrs⟩ := (Rat.isCoprime_num_den x).symm.pow_right (n := 3)
      refine ⟨r - s * (E.A * x.num * (x.den : ℤ) + E.B * (x.den : ℤ) ^ 2), s, ?_⟩
      linear_combination hrs
    exact h1.pow_left
  have hdvd1 : (y.den : ℤ) ^ 2 ∣ (x.den : ℤ) ^ 3 :=
    hcop_y.dvd_of_dvd_mul_left ⟨x.num ^ 3 + E.A * x.num * (x.den : ℤ) ^ 2 + E.B * (x.den : ℤ) ^ 3,
      by linarith⟩
  have hdvd2 : (x.den : ℤ) ^ 3 ∣ (y.den : ℤ) ^ 2 :=
    hcop_x.dvd_of_dvd_mul_right ⟨y.num ^ 2, by linarith⟩
  have hbe : x.den ^ 3 = y.den ^ 2 := by
    have h1 : y.den ^ 2 ∣ x.den ^ 3 := by exact_mod_cast hdvd1
    have h2 : x.den ^ 3 ∣ y.den ^ 2 := by exact_mod_cast hdvd2
    exact Nat.dvd_antisymm h2 h1
  obtain ⟨d, hd_pos, hxd, hyd⟩ := exists_sq_cube_of_cube_eq_sq hb_pos hbe
  refine ⟨x.num, y.num, d, hd_pos, ?_, ?_, ?_⟩
  · have hcop := Rat.isCoprime_num_den x
    rw [hxd] at hcop
    push_cast at hcop
    obtain ⟨r, s, hrs⟩ := hcop
    exact ⟨r, s * (d : ℤ), by linear_combination hrs⟩
  · conv_lhs => rw [← Rat.num_div_den x]
    rw [hxd]; push_cast; rfl
  · conv_lhs => rw [← Rat.num_div_den y]
    rw [hyd]; push_cast; rfl

/-- Additive valuation exponent of `u : (KField E)ˣ` at a height-1 prime `v` of `𝓞 (KField E)`. -/
noncomputable def ordVal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E)))
    (u : (KField E)ˣ) : ℤ :=
  -(WithZero.log (v.valuation (KField E) (u : KField E)))

lemma valuation_eq_exp_neg_ordVal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E)))
    (u : (KField E)ˣ) :
    v.valuation (KField E) (u : KField E) = WithZero.exp (-(ordVal E v u)) := by
  have hne : v.valuation (KField E) (u : KField E) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr u.ne_zero
  simp only [ordVal, neg_neg, WithZero.exp_log hne]

lemma ordVal_mul (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E)))
    (u₁ u₂ : (KField E)ˣ) :
    ordVal E v (u₁ * u₂) = ordVal E v u₁ + ordVal E v u₂ := by
  have h1 : v.valuation (KField E) (u₁ : KField E) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr u₁.ne_zero
  have h2 : v.valuation (KField E) (u₂ : KField E) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr u₂.ne_zero
  simp only [ordVal, Units.val_mul, map_mul, WithZero.log_mul h1 h2]
  ring

lemma ordVal_one (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E))) :
    ordVal E v 1 = 0 := by
  simp [ordVal]

lemma ordVal_inv (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E))) (u : (KField E)ˣ) :
    ordVal E v u⁻¹ = -(ordVal E v u) := by
  have h := ordVal_mul E v u u⁻¹
  rw [mul_inv_cancel, ordVal_one] at h
  linarith

lemma ordVal_pow (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E)))
    (u : (KField E)ˣ) (n : ℕ) :
    ordVal E v (u ^ n) = n * ordVal E v u := by
  induction n with
  | zero => simp [ordVal_one]
  | succ n ih =>
    rw [pow_succ, ordVal_mul, ih]
    push_cast
    ring

lemma ordVal_int (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E)))
    {a : 𝓞 (KField E)} (ha : a ≠ 0) :
    ordVal E v (Units.mk0 (a : KField E) (by exact_mod_cast ha)) =
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors : ℤ) := by
  simp only [ordVal, Units.val_mk0]
  rw [show (a : KField E) = algebraMap (𝓞 (KField E)) (KField E) a from rfl,
    v.valuation_of_algebraMap, v.intValuation_if_neg ha, WithZero.log_exp, neg_neg]

lemma ordVal_eq_zero_of_notMem (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E)))
    {a : 𝓞 (KField E)} (ha : a ∉ v.asIdeal) :
    ordVal E v (Units.mk0 (a : KField E) (by
      intro h0
      have ha0 : a = 0 := by exact_mod_cast h0
      exact ha (ha0 ▸ v.asIdeal.zero_mem))) = 0 := by
  simp only [ordVal, Units.val_mk0]
  rw [show (a : KField E) = algebraMap (𝓞 (KField E)) (KField E) a from rfl,
    v.valuation_eq_one_iff_notMem.mpr ha, WithZero.log_one, neg_zero]

/-- Parity of `v`-adic valuation is well-defined on `Kˣ / (Kˣ)^2`. -/
noncomputable def ordValMod2 (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E))) :
    ((KField E)ˣ ⧸ sqSubgroup (KField E)) →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift (sqSubgroup (KField E))
    { toFun := fun u => Multiplicative.ofAdd (ordVal E v u : ZMod 2)
      map_one' := by simp [ordVal_one]
      map_mul' := fun u₁ u₂ => by
        rw [ordVal_mul, Int.cast_add]
        rfl }
    (by
      rintro _ ⟨w, rfl⟩
      simp only [MonoidHom.mem_ker, MonoidHom.coe_mk, OneHom.coe_mk, powMonoidHom_apply,
        ordVal_pow, Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat]
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul]
      rfl)

lemma ordValMod2_mk (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E))) (u : (KField E)ˣ) :
    ordValMod2 E v (QuotientGroup.mk u) = Multiplicative.ofAdd (ordVal E v u : ZMod 2) := rfl

lemma ordValMod2_eq_one_iff (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E)))
    (u : (KField E)ˣ) :
    ordValMod2 E v (QuotientGroup.mk u) = 1 ↔ Even (ordVal E v u) := by
  rw [ordValMod2_mk]
  change Multiplicative.ofAdd (ordVal E v u : ZMod 2) = Multiplicative.ofAdd 0 ↔ _
  rw [Equiv.apply_eq_iff_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_exists_two_mul]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨k, hk⟩⟩

/-- The finite set `S` of height-1 primes dividing `3 * theta^2 + A`. -/
noncomputable def badPrimes : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E))) :=
  { v | fDerivInt E ∈ v.asIdeal }

lemma badPrimes_finite : (badPrimes E).Finite := by
  have hI : (Ideal.span {fDerivInt E} : Ideal (𝓞 (KField E))) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact fDerivInt_ne_zero E
  let finI : Set (Ideal (𝓞 (KField E))) :=
    ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {fDerivInt E})).toFinset :
      Set (Ideal (𝓞 (KField E))))
  have hfin : finI.Finite := Finset.finite_toSet _
  refine Set.Finite.of_finite_image (f := fun v => v.asIdeal) ?_ ?_
  · refine hfin.subset ?_
    rintro P ⟨v, hv, rfl⟩
    have hdvd : v.asIdeal ∣ Ideal.span {fDerivInt E} :=
      Ideal.dvd_span_singleton.mpr hv
    obtain ⟨Q, hQmem, hQassoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI v.irreducible hdvd
    have hQeq : v.asIdeal = Q := associated_iff_eq.mp hQassoc
    change v.asIdeal ∈ finI
    rw [hQeq]
    exact Multiset.mem_toFinset.mpr hQmem
  · intro v₁ _ v₂ _ h
    exact IsDedekindDomain.HeightOneSpectrum.ext h

/-- The Selmer-type subgroup `K(S, 2)` of classes in `Kˣ / (Kˣ)^2` with even valuation outside `S`. -/
def selmerSubgroup : Subgroup ((KField E)ˣ ⧸ sqSubgroup (KField E)) where
  carrier := { c | ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E)),
    v ∉ badPrimes E → ordValMod2 E v c = 1 }
  mul_mem' ha hb v hv := by rw [map_mul, ha v hv, hb v hv, mul_one]
  one_mem' v _ := map_one _
  inv_mem' ha v hv := by rw [map_inv, ha v hv, inv_one]

/-- The image of `phi` is contained in `selmerSubgroup E`. -/
lemma phi_mem_selmerSubgroup (P : E.toWeierstrass.Point) :
    Additive.toMul (phi E P) ∈ selmerSubgroup E := by
  rcases P with _ | ⟨x, y, hns⟩
  · exact (selmerSubgroup E).one_mem
  · rw [phi_some]
    intro v hv
    change ordValMod2 E v (QuotientGroup.mk _) = 1
    rw [ordValMod2_eq_one_iff]
    obtain ⟨u, w, d, hd_pos, hcop, hx, hy⟩ := rat_point_coords E hns.1
    have hdK : ((d : ℤ) : KField E) ≠ 0 := by exact_mod_cast hd_pos.ne'
    let α : 𝓞 (KField E) := (u : 𝓞 (KField E)) - (d : 𝓞 (KField E)) ^ 2 * thetaInt E
    let β : 𝓞 (KField E) :=
      (u : 𝓞 (KField E)) ^ 2 + (u : 𝓞 (KField E)) * (d : 𝓞 (KField E)) ^ 2 * thetaInt E +
      (d : 𝓞 (KField E)) ^ 4 * thetaInt E ^ 2 + (E.A : 𝓞 (KField E)) * (d : 𝓞 (KField E)) ^ 4
    have hα_coe : (α : KField E) = ((d : ℤ) : KField E) ^ 2 * ((x : KField E) - theta E) := by
      have hdK' : (d : KField E) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      change algebraMap (𝓞 (KField E)) (KField E)
        ((u : 𝓞 (KField E)) - (d : 𝓞 (KField E)) ^ 2 * thetaInt E) = _
      rw [map_sub, map_mul, map_pow, map_intCast, map_natCast, hx]
      change (u : KField E) - (d : KField E) ^ 2 * theta E =
        ((d : ℤ) : KField E) ^ 2 * (((u : ℚ) / (d : ℚ) ^ 2 : ℚ) - theta E)
      push_cast
      field_simp [hdK']
    have hα_ne : α ≠ 0 := by
      intro h0
      have hK0 : (α : KField E) = 0 := by rw [h0]; rfl
      rw [hα_coe] at hK0
      exact mul_ne_zero (pow_ne_zero 2 hdK) (x_sub_theta_ne_zero E x) hK0
    have hw_eq : w ^ 2 = u ^ 3 + E.A * u * (d : ℤ) ^ 4 + E.B * (d : ℤ) ^ 6 := by
      have heq := (short_equation_iff E x y).mp hns.1
      rw [hx, hy] at heq
      have hq : ((w ^ 2 : ℤ) : ℚ) =
          ((u ^ 3 + E.A * u * (d : ℤ) ^ 4 + E.B * (d : ℤ) ^ 6 : ℤ) : ℚ) := by
        have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        push_cast
        field_simp [hdQ] at heq
        linarith
      exact_mod_cast hq
    have hαβ : α * β = (w : 𝓞 (KField E)) ^ 2 := by
      have hcub := thetaInt_cube E
      have hwO : (w : 𝓞 (KField E)) ^ 2 =
          (u : 𝓞 (KField E)) ^ 3 + (E.A : 𝓞 (KField E)) * (u : 𝓞 (KField E)) *
            (d : 𝓞 (KField E)) ^ 4 +
          (E.B : 𝓞 (KField E)) * (d : 𝓞 (KField E)) ^ 6 := by
        exact_mod_cast hw_eq
      simp only [α, β]
      linear_combination -hwO - (d : 𝓞 (KField E)) ^ 6 * hcub
    have hdiff : β - ((u : 𝓞 (KField E)) + 2 * (d : 𝓞 (KField E)) ^ 2 * thetaInt E) * α =
        (d : 𝓞 (KField E)) ^ 4 * fDerivInt E := by
      simp only [α, β, fDerivInt]
      ring
    have hnotboth : ¬(α ∈ v.asIdeal ∧ β ∈ v.asIdeal) := by
      rintro ⟨hαm, hβm⟩
      have hprod_m : (d : 𝓞 (KField E)) ^ 4 * fDerivInt E ∈ v.asIdeal := by
        rw [← hdiff]
        exact v.asIdeal.sub_mem hβm (v.asIdeal.mul_mem_left _ hαm)
      have hd4_m : (d : 𝓞 (KField E)) ^ 4 ∈ v.asIdeal :=
        (v.isPrime.mem_or_mem hprod_m).resolve_right hv
      have hd_m : (d : 𝓞 (KField E)) ∈ v.asIdeal := v.isPrime.mem_of_pow_mem 4 hd4_m
      have hu_m : (u : 𝓞 (KField E)) ∈ v.asIdeal := by
        have h1 : (u : 𝓞 (KField E)) = α + (d : 𝓞 (KField E)) ^ 2 * thetaInt E := by
          simp only [α]; ring
        rw [h1, sq]
        exact v.asIdeal.add_mem hαm
          (v.asIdeal.mul_mem_right _ (v.asIdeal.mul_mem_left _ hd_m))
      obtain ⟨r, s, hrs⟩ := hcop
      have h1_eq : (1 : 𝓞 (KField E)) =
          (r : 𝓞 (KField E)) * (u : 𝓞 (KField E)) + (s : 𝓞 (KField E)) * (d : 𝓞 (KField E)) := by
        exact_mod_cast hrs.symm
      have h1_m : (1 : 𝓞 (KField E)) ∈ v.asIdeal := by
        rw [h1_eq]
        exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hu_m) (v.asIdeal.mul_mem_left _ hd_m)
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
    have hα_even : Even (ordVal E v (Units.mk0 (α : KField E) (by exact_mod_cast hα_ne))) := by
      by_cases hαm : α ∈ v.asIdeal
      · have hβ_not : β ∉ v.asIdeal := fun hβm => hnotboth ⟨hαm, hβm⟩
        have hβ_ne : β ≠ 0 := fun h0 => hβ_not (h0 ▸ v.asIdeal.zero_mem)
        have hw_ne : w ≠ 0 := by
          intro hw0
          rw [hw0, Int.cast_zero, zero_pow (by norm_num)] at hαβ
          rcases mul_eq_zero.mp hαβ with h | h
          · exact hα_ne h
          · exact hβ_ne h
        have hmul_u : Units.mk0 (α : KField E) (by exact_mod_cast hα_ne) *
            Units.mk0 (β : KField E) (by exact_mod_cast hβ_ne) =
            (Units.mk0 ((w : 𝓞 (KField E)) : KField E) (by exact_mod_cast hw_ne)) ^ 2 := by
          ext
          simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
          exact_mod_cast hαβ
        have hord := congr_arg (ordVal E v) hmul_u
        rw [ordVal_mul, ordVal_pow, ordVal_eq_zero_of_notMem E v hβ_not, add_zero] at hord
        norm_cast at hord
        exact ⟨ordVal E v (Units.mk0 ((w : 𝓞 (KField E)) : KField E) (by exact_mod_cast hw_ne)),
          by linarith⟩
      · rw [ordVal_eq_zero_of_notMem E v hαm]
        exact Even.zero
    have hu_eq : Units.mk0 (α : KField E) (by exact_mod_cast hα_ne) =
        (Units.mk0 ((d : ℤ) : KField E) hdK) ^ 2 *
        Units.mk0 ((x : KField E) - theta E) (x_sub_theta_ne_zero E x) := by
      ext
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
      exact hα_coe
    rw [hu_eq, ordVal_mul, ordVal_pow] at hα_even
    obtain ⟨k, hk⟩ := hα_even
    have hk' : (2 : ℤ) * ordVal E v (Units.mk0 ((d : ℤ) : KField E) hdK) +
        ordVal E v (Units.mk0 ((x : KField E) - theta E) (x_sub_theta_ne_zero E x)) = k + k := by
      simpa only [Nat.cast_ofNat] using hk
    exact ⟨k - ordVal E v (Units.mk0 ((d : ℤ) : KField E) hdK), by linarith⟩

/-- The subgroup `H₁` of classes in `Kˣ / (Kˣ)^2` with even valuation at EVERY height-1 prime. -/
def unramifiedSubgroup : Subgroup ((KField E)ˣ ⧸ sqSubgroup (KField E)) where
  carrier := { c | ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E)),
    ordValMod2 E v c = 1 }
  mul_mem' ha hb v := by rw [map_mul, ha v, hb v, mul_one]
  one_mem' v := map_one _
  inv_mem' ha v := by rw [map_inv, ha v, inv_one]

/-- Every nonzero `a ∈ 𝓞 K` whose prime factors all have even multiplicity generates a square
ideal `span {a} = J^2`. -/
lemma exists_ideal_sq_of_even_ordVal {a : 𝓞 (KField E)} (ha : a ≠ 0)
    (heven : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E)),
      Even (ordVal E v (Units.mk0 (a : KField E) (by exact_mod_cast ha)))) :
    ∃ J : (Ideal (𝓞 (KField E)))⁰, Ideal.span {a} = (J : Ideal (𝓞 (KField E))) ^ 2 := by
  classical
  have hI0 : (Ideal.span {a} : Ideal (𝓞 (KField E))) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact ha
  let fs := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a} : Ideal (𝓞 (KField E)))
  let J0 : Ideal (𝓞 (KField E)) :=
    ∏ P ∈ fs.toFinset, P ^ (fs.count P / 2)
  have hJ0_sq : Ideal.span {a} = J0 ^ 2 := by
    have hprod := Ideal.prod_normalizedFactors_eq_self hI0
    rw [← hprod]
    dsimp only [J0]
    rw [← Finset.prod_pow]
    have hms : fs.prod = ∏ P ∈ fs.toFinset, P ^ fs.count P :=
      Finset.prod_multiset_count fs
    rw [hms]
    refine Finset.prod_congr rfl fun P hP => ?_
    rw [← pow_mul]
    congr 1
    have hPmem : P ∈ fs := Multiset.mem_toFinset.mp hP
    have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPmem
    have hPne : P ≠ ⊥ := hPprime.ne_zero
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E)) :=
      ⟨P, Ideal.isPrime_of_prime hPprime, hPne⟩
    have hcnt : (fs.count P : ℤ) =
        ordVal E v (Units.mk0 (a : KField E) (by exact_mod_cast ha)) := by
      rw [ordVal_int E v ha, Ideal.count_associates_factors_eq hI0 v.isPrime v.ne_bot]
    obtain ⟨k, hk⟩ := heven v
    have hev : Even (fs.count P) := by
      refine ⟨k.toNat, ?_⟩
      omega
    obtain ⟨m, hm⟩ := hev
    omega
  have hJ0_ne : J0 ≠ ⊥ := by
    intro h0
    apply hI0
    simpa [h0] using hJ0_sq
  exact ⟨⟨J0, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0_ne⟩, hJ0_sq⟩

/-- The image of `(𝓞 K)ˣ` in `Kˣ / (Kˣ)^2` is finite by Dirichlet's Unit Theorem. -/
lemma finite_range_units_mod_sq :
    (Set.range (fun u : (𝓞 (KField E))ˣ =>
      (QuotientGroup.mk (Units.map (algebraMap (𝓞 (KField E)) (KField E)).toMonoidHom u) :
        (KField E)ˣ ⧸ sqSubgroup (KField E)))).Finite := by
  let ι := NumberField.Units.torsion (KField E) × (Fin (NumberField.Units.rank (KField E)) → Fin 2)
  have hfin_ι : Finite ι := by infer_instance
  let emb : (𝓞 (KField E))ˣ →* (KField E)ˣ ⧸ sqSubgroup (KField E) :=
    (QuotientGroup.mk' (sqSubgroup (KField E))).comp
      (Units.map (algebraMap (𝓞 (KField E)) (KField E)).toMonoidHom)
  let g : ι → (KField E)ˣ ⧸ sqSubgroup (KField E) := fun p =>
    emb p.1.1 * ∏ i, (emb (NumberField.Units.fundSystem (KField E) i)) ^ (p.2 i).1
  refine (Set.finite_range g).subset ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨⟨ζ, e⟩, hu, _⟩ := NumberField.Units.exist_unique_eq_mul_prod (KField E) u
  refine ⟨⟨ζ, fun i => ⟨(e i % 2).toNat, by
    have h1 := Int.emod_nonneg (e i) (by norm_num : (2 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (e i) (by norm_num : (0 : ℤ) < 2)
    omega⟩⟩, ?_⟩
  change emb ζ.1 * ∏ i, emb (NumberField.Units.fundSystem (KField E) i) ^ (e i % 2).toNat = emb u
  rw [hu, map_mul, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only
  have hnn : 0 ≤ e i % 2 := Int.emod_nonneg (e i) (by norm_num)
  have hnat : ((e i % 2).toNat : ℤ) = e i % 2 := Int.toNat_of_nonneg hnn
  have hdiv : e i = 2 * (e i / 2) + ((e i % 2).toNat : ℤ) := by omega
  conv_rhs => rw [hdiv, zpow_add, zpow_natCast, map_mul]
  have hsq1 : emb (NumberField.Units.fundSystem (KField E) i ^ (2 * (e i / 2))) = 1 := by
    rw [zpow_mul, map_zpow, zpow_two, ← sq, map_pow]
    have hsq0 : emb (NumberField.Units.fundSystem (KField E) i) ^ 2 = 1 := mk_sq_eq_one _
    rw [hsq0, one_zpow]
  rw [hsq1, ← map_one emb, ← map_mul, one_mul, map_pow]

/-- `unramifiedSubgroup E` is finite (using finiteness of the class group and Dirichlet's unit
theorem). -/
lemma finite_unramifiedSubgroup : Finite (unramifiedSubgroup E) := by
  let emb : (𝓞 (KField E))ˣ → (KField E)ˣ ⧸ sqSubgroup (KField E) := fun u =>
    QuotientGroup.mk (Units.map (algebraMap (𝓞 (KField E)) (KField E)).toMonoidHom u)
  have hrep : ∀ c : unramifiedSubgroup E,
      ∃ (a : 𝓞 (KField E)) (ha : a ≠ 0) (J : (Ideal (𝓞 (KField E)))⁰),
        c.1 = QuotientGroup.mk (Units.mk0 (a : KField E) (by exact_mod_cast ha)) ∧
        Ideal.span {a} = (J : Ideal (𝓞 (KField E))) ^ 2 := by
    intro c
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective c.1
    obtain ⟨⟨num, den, hden⟩, hfrac⟩ :=
      IsLocalization.surj (nonZeroDivisors (𝓞 (KField E))) (u : KField E)
    have hden0 : den ≠ 0 := nonZeroDivisors.ne_zero hden
    have hnum0 : num ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hfrac
      have hdenK : (algebraMap (𝓞 (KField E)) (KField E)) den ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 (KField E)) (KField E))).mpr hden0
      exact mul_ne_zero u.ne_zero hdenK hfrac
    let a : 𝓞 (KField E) := num * den
    have ha : a ≠ 0 := mul_ne_zero hnum0 hden0
    have hc_eq : c.1 = QuotientGroup.mk (Units.mk0 (a : KField E) (by exact_mod_cast ha)) := by
      rw [← hu, QuotientGroup.eq]
      refine ⟨Units.mk0 (den : KField E) (by exact_mod_cast hden0), ?_⟩
      ext
      simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul,
        Units.val_inv_eq_inv_val, Units.val_mk0, a]
      push_cast
      have hdenK : (den : KField E) ≠ 0 := by exact_mod_cast hden0
      have hfrac' : (u : KField E) * (den : KField E) = (num : KField E) := hfrac
      field_simp [u.ne_zero, hdenK]
      linear_combination hfrac'
    have hev : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E)),
        Even (ordVal E v (Units.mk0 (a : KField E) (by exact_mod_cast ha))) := by
      intro v
      have h1 := c.2 v
      rw [hc_eq, ordValMod2_eq_one_iff] at h1
      exact h1
    obtain ⟨J, hJ⟩ := exists_ideal_sq_of_even_ordVal E ha hev
    exact ⟨a, ha, J, hc_eq, hJ⟩
  choose a ha J hca hJa using hrep
  have hfib : ∀ cl : ClassGroup (𝓞 (KField E)),
      ({ c : unramifiedSubgroup E | ClassGroup.mk0 (J c) = cl }).Finite := by
    intro cl
    by_cases hne : ({ c : unramifiedSubgroup E | ClassGroup.mk0 (J c) = cl }).Nonempty
    · obtain ⟨c₀, hc₀⟩ := hne
      let φ_fib : unramifiedSubgroup E → (KField E)ˣ ⧸ sqSubgroup (KField E) :=
        fun c => c.1 * c₀.1⁻¹
      have hinj : Function.Injective φ_fib := by
        intro c₁ c₂ h
        dsimp only [φ_fib] at h
        have h'' := congr_arg (· * c₀.1) h
        have h' : c₁.1 = c₂.1 := by
          calc
            c₁.1 = (c₁.1 * c₀.1⁻¹) * c₀.1 := by group
            _ = (c₂.1 * c₀.1⁻¹) * c₀.1 := h''
            _ = c₂.1 := by group
        exact Subtype.ext h'
      refine Set.Finite.of_finite_image ?_ hinj.injOn
      refine (finite_range_units_mod_sq E).subset ?_
      rintro _ ⟨c, hc, rfl⟩
      have hcl : ClassGroup.mk0 (J c) = ClassGroup.mk0 (J c₀) := hc.trans hc₀.symm
      obtain ⟨s, t, hs, ht, hst⟩ := ClassGroup.mk0_eq_mk0_iff.mp hcl
      have hsq : Ideal.span {s ^ 2 * a c} = Ideal.span {t ^ 2 * a c₀} := by
        calc Ideal.span {s ^ 2 * a c}
            = Ideal.span {s} ^ 2 * Ideal.span {a c} := by
                rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
          _ = (Ideal.span {s} * (J c : Ideal (𝓞 (KField E)))) ^ 2 := by
                rw [hJa c, mul_pow]
          _ = (Ideal.span {t} * (J c₀ : Ideal (𝓞 (KField E)))) ^ 2 := by
                rw [hst]
          _ = Ideal.span {t} ^ 2 * Ideal.span {a c₀} := by
                rw [mul_pow, hJa c₀]
          _ = Ideal.span {t ^ 2 * a c₀} := by
                rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
      obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hsq
      refine ⟨u⁻¹, ?_⟩
      change emb u⁻¹ = c.1 * c₀.1⁻¹
      rw [hca c, hca c₀, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      have hsK : (s : KField E) ≠ 0 := by exact_mod_cast hs
      have htK : (t : KField E) ≠ 0 := by exact_mod_cast ht
      refine ⟨Units.mk0 ((t : KField E) / (s : KField E)) (div_ne_zero htK hsK), ?_⟩
      ext
      simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul,
        Units.val_inv_eq_inv_val, Units.val_mk0, Units.coe_map, RingHom.toMonoidHom_eq_coe]
      have huK : (s : KField E) ^ 2 * (a c : KField E) *
          (algebraMap (𝓞 (KField E)) (KField E)) (u : 𝓞 (KField E)) =
          (t : KField E) ^ 2 * (a c₀ : KField E) := by
        have := congr_arg (algebraMap (𝓞 (KField E)) (KField E)) hu
        simpa only [map_mul, map_pow] using this
      have ha₀K : (a c₀ : KField E) ≠ 0 := by exact_mod_cast ha c₀
      have hu0 : (algebraMap (𝓞 (KField E)) (KField E)) (u : 𝓞 (KField E)) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 (KField E)) (KField E))).mpr u.ne_zero
      have hu_inv : (algebraMap (𝓞 (KField E)) (KField E)) ((u⁻¹ : (𝓞 (KField E))ˣ) : 𝓞 (KField E)) =
          ((algebraMap (𝓞 (KField E)) (KField E)) (u : 𝓞 (KField E)))⁻¹ := by
        have h1 : (algebraMap (𝓞 (KField E)) (KField E)) (u : 𝓞 (KField E)) *
            (algebraMap (𝓞 (KField E)) (KField E)) ((u⁻¹ : (𝓞 (KField E))ˣ) : 𝓞 (KField E)) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        exact eq_inv_of_mul_eq_one_right h1
      change ((t : KField E) / (s : KField E)) ^ 2 =
        ((algebraMap (𝓞 (KField E)) (KField E)) ((u⁻¹ : (𝓞 (KField E))ˣ) : 𝓞 (KField E)))⁻¹ *
          ((a c : KField E) * (a c₀ : KField E)⁻¹)
      rw [hu_inv, inv_inv]
      field_simp [hsK, htK, ha₀K, hu0]
      linear_combination -huK
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Set.finite_empty
  have huniv : (Set.univ : Set (unramifiedSubgroup E)) =
      ⋃ cl : ClassGroup (𝓞 (KField E)), { c | ClassGroup.mk0 (J c) = cl } := by
    ext c; simp
  rw [← Set.finite_univ_iff, huniv]
  exact Set.finite_iUnion hfib

/-- `selmerSubgroup E` is finite. -/
lemma finite_selmerSubgroup : Finite (selmerSubgroup E) := by
  have hfinS : Finite (badPrimes E) := Set.finite_coe_iff.mpr (badPrimes_finite E)
  let ψ : selmerSubgroup E →* (badPrimes E → Multiplicative (ZMod 2)) :=
    { toFun := fun c v => ordValMod2 E v.1 c.1
      map_one' := by funext v; exact (ordValMod2 E v.1).map_one
      map_mul' := fun c₁ c₂ => by funext v; exact (ordValMod2 E v.1).map_mul c₁.1 c₂.1 }
  have hker_fin : Finite ψ.ker := by
    let incl : ψ.ker → unramifiedSubgroup E := fun x =>
      ⟨x.1.1, fun v => by
        by_cases hv : v ∈ badPrimes E
        · exact congr_fun x.2 ⟨v, hv⟩
        · exact x.1.2 v hv⟩
    have hinj : Function.Injective incl := fun x y h =>
      Subtype.ext (Subtype.ext (by simpa [incl] using congr_arg Subtype.val h))
    have := finite_unramifiedSubgroup E
    exact Finite.of_injective incl hinj
  have hcod_fin : Finite (badPrimes E → Multiplicative (ZMod 2)) := inferInstance
  have hquot_fin : Finite (selmerSubgroup E ⧸ ψ.ker) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective ψ)
  have heq : selmerSubgroup E ≃ (selmerSubgroup E ⧸ ψ.ker) × ψ.ker :=
    Subgroup.groupEquivQuotientProdSubgroup
  exact Finite.of_equiv _ heq.symm

/-- The Weak Mordell-Weil theorem for `E`: `E(Q) / 2 E(Q)` is finite. -/
theorem weak_mordell_weil :
    Finite (E.toWeierstrass.Point ⧸
      (AddMonoidHom.range (nsmulAddMonoidHom 2 : E.toWeierstrass.Point →+ E.toWeierstrass.Point))) := by
  let f2 : E.toWeierstrass.Point →+ Additive (selmerSubgroup E) :=
    { toFun := fun P => Additive.ofMul ⟨Additive.toMul (phi E P), phi_mem_selmerSubgroup E P⟩
      map_zero' := rfl
      map_add' := fun P Q => by
        apply Additive.toMul.injective
        ext
        exact congr_arg Additive.toMul ((phi E).map_add P Q) }
  have hker : f2.ker = AddMonoidHom.range (nsmulAddMonoidHom 2) := by
    ext P
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    have h0 : f2 P = 0 ↔ phi E P = 0 := by
      constructor
      · intro h
        apply Additive.toMul.injective
        exact congr_arg Subtype.val (Additive.ofMul.injective h)
      · intro h
        apply Additive.toMul.injective
        ext
        exact congr_arg Additive.toMul h
    rw [h0, phi_eq_zero_iff E P]
    constructor
    · rintro ⟨Q, rfl⟩
      exact ⟨Q, by simp [two_nsmul, two_zsmul]⟩
    · rintro ⟨Q, rfl⟩
      exact ⟨Q, by simp [two_nsmul, two_zsmul]⟩
  have hfin_add : Finite (Additive (selmerSubgroup E)) := by
    have := finite_selmerSubgroup E
    exact Finite.of_equiv (selmerSubgroup E) Additive.ofMul
  let liftF : (E.toWeierstrass.Point ⧸ AddMonoidHom.range (nsmulAddMonoidHom 2)) →+
      Additive (selmerSubgroup E) :=
    QuotientAddGroup.lift _ f2 (by rw [← hker])
  have hinj : Function.Injective liftF := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hP : P ∈ f2.ker := hx
    rw [hker] at hP
    exact (QuotientAddGroup.eq_zero_iff P).mpr hP
  exact Finite.of_injective liftF hinj

end WeakMordellWeil

/- Section 3: Naive height, approximate parallelogram law, and infinite descent -/

section HeightDescent

variable (E : RatEllipticCurve)

noncomputable def naiveHeight (P : E.toWeierstrass.Point) : ℝ :=
  Height.logHeight P.xRep

lemma naiveHeight_zero : naiveHeight E 0 = 0 := by
  simp only [naiveHeight, WeierstrassCurve.Affine.Point.xRep_zero]
  rw [Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight, Height.logHeight₁_zero]

lemma naiveHeight_some {x y : ℚ} (h : E.toWeierstrass.Nonsingular x y) :
    naiveHeight E (.some x y h) = Height.logHeight₁ x := by
  simp only [naiveHeight, WeierstrassCurve.Affine.Point.xRep_some]
  exact (Height.logHeight₁_eq_logHeight x).symm

lemma naiveHeight_nonneg (P : E.toWeierstrass.Point) : 0 ≤ naiveHeight E P := by
  rcases P with _ | ⟨x, y, h⟩
  · change 0 ≤ naiveHeight E 0
    rw [naiveHeight_zero]
  · rw [naiveHeight_some]
    exact Height.zero_le_logHeight₁ x

lemma naiveHeight_neg (P : E.toWeierstrass.Point) : naiveHeight E (-P) = naiveHeight E P := by
  simp only [naiveHeight, WeierstrassCurve.Affine.Point.xRep_neg]

lemma naiveHeight_finite_le (B : ℝ) :
    { P : E.toWeierstrass.Point | naiveHeight E P ≤ B }.Finite := by
  let Sx : Set ℚ := { x : ℚ | Height.logHeight₁ x ≤ B }
  have hSx : Sx.Finite := NumberField.finite_setOfPred_logHeight₁_le ℚ B
  have hfib : ∀ x : ℚ, ({ P : E.toWeierstrass.Point | P.xRep = ![x, 1] }).Finite := by
    intro x
    by_cases hne : ({ P : E.toWeierstrass.Point | P.xRep = ![x, 1] }).Nonempty
    · obtain ⟨P₀, hP₀⟩ := hne
      refine (Set.Finite.insert P₀ (Set.finite_singleton (-P₀))).subset ?_
      intro P hP
      have hrep : P.xRep = P₀.xRep := hP.trans hP₀.symm
      rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hrep with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Set.finite_empty
  have hsub : { P : E.toWeierstrass.Point | naiveHeight E P ≤ B } ⊆
      ({(0 : E.toWeierstrass.Point)} ∪ ⋃ x ∈ Sx, { P : E.toWeierstrass.Point | P.xRep = ![x, 1] }) := by
    intro P hP
    rcases P with _ | ⟨x, y, h⟩
    · left; rfl
    · right
      refine Set.mem_biUnion ?_ rfl
      simpa [Sx, naiveHeight_some] using hP
  exact ((Set.finite_singleton _).union (hSx.biUnion fun x _ => hfib x)).subset hsub

private lemma max_three_sym2_bounds (a b c d : ℝ) :
    max |a| |b| * max |c| |d| ≤ 2 * max (max |a * c| |a * d + b * c|) |b * d| ∧
    max (max |a * c| |a * d + b * c|) |b * d| ≤ 2 * (max |a| |b| * max |c| |d|) := by
  set M := max (max |a * c| |a * d + b * c|) |b * d|
  set P := max |a| |b| * max |c| |d|
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_right _ _)
  have hac : |a * c| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hadbc : |a * d + b * c| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hbd : |b * d| ≤ M := le_max_right _ _
  have had : |a * d| ≤ 2 * M := by
    by_cases h : |b * c| ≤ |a * d| / 2
    · have htri : |a * d| - |b * c| ≤ |a * d + b * c| := by
        have h1 := abs_sub_abs_le_abs_sub (a * d) (-(b * c))
        simp only [sub_neg_eq_add, abs_neg] at h1
        exact h1
      linarith
    · push Not at h
      have hsq : |a * d| ^ 2 ≤ (2 * M) ^ 2 := by
        have hmul : |a * d| * |b * c| = |a * c| * |b * d| := by
          simp only [abs_mul]; ring
        have hle : |a * c| * |b * d| ≤ M * M :=
          mul_le_mul hac hbd (abs_nonneg _) hM0
        nlinarith [abs_nonneg (a * d)]
      nlinarith [abs_nonneg (a * d)]
  have hbc : |b * c| ≤ 2 * M := by
    by_cases h : |a * d| ≤ |b * c| / 2
    · have htri : |b * c| - |a * d| ≤ |a * d + b * c| := by
        have h1 := abs_sub_abs_le_abs_sub (b * c) (-(a * d))
        simp only [sub_neg_eq_add, abs_neg, add_comm (b * c)] at h1
        exact h1
      linarith
    · push Not at h
      have hsq : |b * c| ^ 2 ≤ (2 * M) ^ 2 := by
        have hmul : |b * c| * |a * d| = |a * c| * |b * d| := by
          simp only [abs_mul]; ring
        have hle : |a * c| * |b * d| ≤ M * M :=
          mul_le_mul hac hbd (abs_nonneg _) hM0
        nlinarith [abs_nonneg (b * c)]
      nlinarith [abs_nonneg (b * c)]
  constructor
  · have hP_eq : P = max (max |a * c| |a * d|) (max |b * c| |b * d|) := by
      simp only [P, abs_mul]
      rcases le_total |a| |b| with hab | hba <;> rcases le_total |c| |d| with hcd | hdc
      · rw [max_eq_right hab, max_eq_right hcd]
        have h1 : |a| * |c| ≤ |b| * |d| := mul_le_mul hab hcd (abs_nonneg _) (abs_nonneg _)
        have h2 : |a| * |d| ≤ |b| * |d| := mul_le_mul_of_nonneg_right hab (abs_nonneg _)
        have h3 : |b| * |c| ≤ |b| * |d| := mul_le_mul_of_nonneg_left hcd (abs_nonneg _)
        rw [max_eq_right h3, max_eq_right (max_le h1 h2)]
      · rw [max_eq_right hab, max_eq_left hdc]
        have h1 : |a| * |c| ≤ |b| * |c| := mul_le_mul_of_nonneg_right hab (abs_nonneg _)
        have h2 : |a| * |d| ≤ |b| * |c| := mul_le_mul hab hdc (abs_nonneg _) (abs_nonneg _)
        have h3 : |b| * |d| ≤ |b| * |c| := mul_le_mul_of_nonneg_left hdc (abs_nonneg _)
        rw [max_eq_left h3, max_eq_right (max_le h1 h2)]
      · rw [max_eq_left hba, max_eq_right hcd]
        have h1 : |a| * |c| ≤ |a| * |d| := mul_le_mul_of_nonneg_left hcd (abs_nonneg _)
        have h2 : |b| * |c| ≤ |a| * |d| := mul_le_mul hba hcd (abs_nonneg _) (abs_nonneg _)
        have h3 : |b| * |d| ≤ |a| * |d| := mul_le_mul_of_nonneg_right hba (abs_nonneg _)
        rw [max_eq_right h1, max_eq_left (max_le h2 h3)]
      · rw [max_eq_left hba, max_eq_left hdc]
        have h1 : |a| * |d| ≤ |a| * |c| := mul_le_mul_of_nonneg_left hdc (abs_nonneg _)
        have h2 : |b| * |c| ≤ |a| * |c| := mul_le_mul_of_nonneg_right hba (abs_nonneg _)
        have h3 : |b| * |d| ≤ |a| * |c| := mul_le_mul hba hdc (abs_nonneg _) (abs_nonneg _)
        rw [max_eq_left h1, max_eq_left (max_le h2 h3)]
    rw [hP_eq]
    exact max_le (max_le (by linarith) had) (max_le hbc (by linarith))
  · have haP : |a| * |c| ≤ P := mul_le_mul (le_max_left _ _) (le_max_left _ _)
      (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
    have hadP : |a| * |d| ≤ P := mul_le_mul (le_max_left _ _) (le_max_right _ _)
      (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
    have hbcP : |b| * |c| ≤ P := mul_le_mul (le_max_right _ _) (le_max_left _ _)
      (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
    have hbdP : |b| * |d| ≤ P := mul_le_mul (le_max_right _ _) (le_max_right _ _)
      (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
    have hP0 : 0 ≤ P := le_trans (mul_nonneg (abs_nonneg _) (abs_nonneg _)) haP
    refine max_le (max_le ?_ ?_) ?_
    · rw [abs_mul]; linarith
    · calc |a * d + b * c| ≤ |a * d| + |b * c| := abs_add_le _ _
        _ = |a| * |d| + |b| * |c| := by simp only [abs_mul]
        _ ≤ P + P := add_le_add hadP hbcP
        _ = 2 * P := by ring
    · rw [abs_mul]; linarith

private lemma gcd_eq_one_of_dvd_one {ι : Type*} {s : Finset ι} {f : ι → ℤ}
    (h1 : s.gcd f ∣ 1) : s.gcd f = 1 := by
  have hnorm : normalize (s.gcd f) = s.gcd f := Finset.normalize_gcd
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h1) with h | h
  · exact h
  · rw [h] at hnorm
    have hneg : normalize (-1 : ℤ) = 1 := by decide
    omega

private lemma gcd_fin2_eq_one {a b : ℤ} (h : IsCoprime a b) :
    (Finset.univ : Finset (Fin 2)).gcd ![a, b] = 1 := by
  obtain ⟨r, s, hrs⟩ := h
  apply gcd_eq_one_of_dvd_one
  have hd0 : (Finset.univ : Finset (Fin 2)).gcd ![a, b] ∣ a :=
    Finset.gcd_dvd (b := (0 : Fin 2)) (Finset.mem_univ _)
  have hd1 : (Finset.univ : Finset (Fin 2)).gcd ![a, b] ∣ b :=
    Finset.gcd_dvd (b := (1 : Fin 2)) (Finset.mem_univ _)
  rw [← hrs]
  exact dvd_add (dvd_mul_of_dvd_right hd0 _) (dvd_mul_of_dvd_right hd1 _)

private lemma gcd_sym2_eq_one {a b c d : ℤ} (h1 : IsCoprime a b) (h2 : IsCoprime c d) :
    (Finset.univ : Finset (Fin 3)).gcd ![a * c, a * d + b * c, b * d] = 1 := by
  obtain ⟨r, s, hrs⟩ := h1
  obtain ⟨t, u, htu⟩ := h2
  set g := (Finset.univ : Finset (Fin 3)).gcd ![a * c, a * d + b * c, b * d]
  have hd0 : g ∣ a * c := Finset.gcd_dvd (b := (0 : Fin 3)) (Finset.mem_univ _)
  have hd1 : g ∣ a * d + b * c := Finset.gcd_dvd (b := (1 : Fin 3)) (Finset.mem_univ _)
  have hd2 : g ∣ b * d := Finset.gcd_dvd (b := (2 : Fin 3)) (Finset.mem_univ _)
  have hcomb : (r * t * (a * c) + s * u * (b * d)) ^ 2 +
      2 * (r * t * (a * c) + s * u * (b * d)) * (r * u * (a * d) + s * t * (b * c)) +
      (r ^ 2 * u ^ 2 * (a * d) + s ^ 2 * t ^ 2 * (b * c)) * (a * d + b * c) +
      (2 * r * s * t * u - r ^ 2 * u ^ 2 - s ^ 2 * t ^ 2) * (a * c) * (b * d) = 1 := by
    have hprod : (r * a + s * b) * (t * c + u * d) = 1 := by rw [hrs, htu, mul_one]
    have hsq : ((r * a + s * b) * (t * c + u * d)) ^ 2 = 1 := by rw [hprod, one_pow]
    linear_combination hsq
  have hd_X : g ∣ r * t * (a * c) + s * u * (b * d) :=
    dvd_add (dvd_mul_of_dvd_right hd0 _) (dvd_mul_of_dvd_right hd2 _)
  have hd_one : g ∣ 1 := by
    rw [← hcomb]
    refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_
    · rw [sq]; exact dvd_mul_of_dvd_right hd_X _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd_X _) _
    · exact dvd_mul_of_dvd_right hd1 _
    · exact dvd_mul_of_dvd_right hd2 _
  exact gcd_eq_one_of_dvd_one hd_one

private lemma xRep_coprime_int (P : E.toWeierstrass.Point) :
    ∃ (a b : ℤ) (c : ℚ), c ≠ 0 ∧ IsCoprime a b ∧ P.xRep = c • ![(a : ℚ), (b : ℚ)] := by
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨1, 0, 1, one_ne_zero, isCoprime_one_left, ?_⟩
    ext i; fin_cases i <;> simp [WeierstrassCurve.Affine.Point.xRep]
  · refine ⟨x.num, (x.den : ℤ), ((x.den : ℚ))⁻¹, inv_ne_zero (Nat.cast_ne_zero.mpr x.den_nz),
      Rat.isCoprime_num_den x, ?_⟩
    have hd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    ext i
    fin_cases i
    · change x = (x.den : ℚ)⁻¹ * (x.num : ℚ)
      rw [inv_mul_eq_div, Rat.num_div_den]
    · change (1 : ℚ) = (x.den : ℚ)⁻¹ * ((x.den : ℤ) : ℚ)
      rw [Int.cast_natCast, inv_mul_cancel₀ hd]

lemma abs_logHeight_sym2x_sub_le (P Q : E.toWeierstrass.Point) :
    |Height.logHeight (P.sym2x Q) - (naiveHeight E P + naiveHeight E Q)| ≤ Real.log 2 := by
  obtain ⟨a, b, c₁, hc₁, hcop₁, hP⟩ := xRep_coprime_int E P
  obtain ⟨c, d, c₂, hc₂, hcop₂, hQ⟩ := xRep_coprime_int E Q
  have hgcd₁ : (Finset.univ : Finset (Fin 2)).gcd ![a, b] = 1 := gcd_fin2_eq_one hcop₁
  have hgcd₂ : (Finset.univ : Finset (Fin 2)).gcd ![c, d] = 1 := gcd_fin2_eq_one hcop₂
  have hgcd₃ : (Finset.univ : Finset (Fin 3)).gcd ![a * c, a * d + b * c, b * d] = 1 :=
    gcd_sym2_eq_one hcop₁ hcop₂
  have hsym : P.sym2x Q = (c₁ * c₂) •
      (((↑) : ℤ → ℚ) ∘ ![a * c, a * d + b * c, b * d]) := by
    ext i
    simp only [WeierstrassCurve.Affine.Point.sym2x, hP, hQ, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply]
    fin_cases i <;> simp <;> ring
  have hsup2 : ∀ u v : ℤ, (⨆ i : Fin 2, |![u, v] i|) = max |u| |v| := fun u v =>
    le_antisymm (ciSup_le fun i => by fin_cases i <;> simp)
      (max_le (Finite.le_ciSup_of_le (f := fun i : Fin 2 => |![u, v] i|) 0 le_rfl)
        (Finite.le_ciSup_of_le (f := fun i : Fin 2 => |![u, v] i|) 1 le_rfl))
  have hsup3 : ∀ u v w : ℤ, (⨆ i : Fin 3, |![u, v, w] i|) = max (max |u| |v|) |w| := fun u v w =>
    le_antisymm
      (ciSup_le fun i => by
        fin_cases i
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
        · exact le_trans (le_max_right _ _) (le_max_left _ _)
        · exact le_max_right _ _)
      (max_le (max_le (Finite.le_ciSup_of_le (f := fun i : Fin 3 => |![u, v, w] i|) 0 le_rfl)
        (Finite.le_ciSup_of_le (f := fun i : Fin 3 => |![u, v, w] i|) 1 le_rfl))
        (Finite.le_ciSup_of_le (f := fun i : Fin 3 => |![u, v, w] i|) 2 le_rfl))
  have hmhP : Height.mulHeight P.xRep = max |(a : ℝ)| |(b : ℝ)| := by
    rw [hP, Height.mulHeight_smul_eq_mulHeight _ hc₁]
    have hcomp : ![(a : ℚ), (b : ℚ)] = ((↑) : ℤ → ℚ) ∘ ![a, b] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd₁, hsup2]
    push_cast; rfl
  have hmhQ : Height.mulHeight Q.xRep = max |(c : ℝ)| |(d : ℝ)| := by
    rw [hQ, Height.mulHeight_smul_eq_mulHeight _ hc₂]
    have hcomp : ![(c : ℚ), (d : ℚ)] = ((↑) : ℤ → ℚ) ∘ ![c, d] := by
      ext i; fin_cases i <;> rfl
    rw [hcomp, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd₂, hsup2]
    push_cast; rfl
  have hmhS : Height.mulHeight (P.sym2x Q) =
      max (max |(a : ℝ) * (c : ℝ)| |(a : ℝ) * (d : ℝ) + (b : ℝ) * (c : ℝ)|)
        |(b : ℝ) * (d : ℝ)| := by
    rw [hsym, Height.mulHeight_smul_eq_mulHeight _ (mul_ne_zero hc₁ hc₂),
      Rat.mulHeight_eq_max_abs_of_gcd_eq_one hgcd₃, hsup3]
    push_cast; rfl
  obtain ⟨hlb, hub⟩ := max_three_sym2_bounds (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ)
  rw [← hmhP, ← hmhQ, ← hmhS] at hlb hub
  have hPpos : 0 < Height.mulHeight P.xRep := Height.mulHeight_pos _
  have hQpos : 0 < Height.mulHeight Q.xRep := Height.mulHeight_pos _
  have hSpos : 0 < Height.mulHeight (P.sym2x Q) := Height.mulHeight_pos _
  have hlog_ub : Height.logHeight (P.sym2x Q) ≤ naiveHeight E P + naiveHeight E Q + Real.log 2 := by
    simp only [naiveHeight, Height.logHeight_eq_log_mulHeight]
    have h1 := Real.log_le_log hSpos hub
    rw [Real.log_mul (by norm_num) (mul_pos hPpos hQpos).ne',
      Real.log_mul hPpos.ne' hQpos.ne'] at h1
    linarith
  have hlog_lb : naiveHeight E P + naiveHeight E Q ≤ Height.logHeight (P.sym2x Q) + Real.log 2 := by
    simp only [naiveHeight, Height.logHeight_eq_log_mulHeight]
    have h1 := Real.log_le_log (mul_pos hPpos hQpos) hlb
    rw [Real.log_mul hPpos.ne' hQpos.ne', Real.log_mul (by norm_num) hSpos.ne'] at h1
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

lemma eval_addSubMap_short (x : Fin 3 → ℚ) :
    (fun i => (WeierstrassCurve.addSubMap E.toWeierstrass i).eval x) =
      ![x 0 ^ 2 - 2 * (E.A : ℚ) * x 0 * x 2 - 4 * (E.B : ℚ) * x 1 * x 2 + (E.A : ℚ) ^ 2 * x 2 ^ 2,
        2 * x 1 * x 0 + 2 * (E.A : ℚ) * x 1 * x 2 + 4 * (E.B : ℚ) * x 2 ^ 2,
        x 1 ^ 2 - 4 * x 0 * x 2] := by
  ext i
  fin_cases i
  · simp [WeierstrassCurve.addSubMap, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, RatEllipticCurve.toWeierstrass]
  · simp [WeierstrassCurve.addSubMap, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, RatEllipticCurve.toWeierstrass]
  · simp [WeierstrassCurve.addSubMap]

lemma logHeight_addSubMap_sym2x
    (hno : ∀ x : ℚ, (cubicRat E.A E.B).eval x ≠ 0)
    (P Q : E.toWeierstrass.Point) :
    Height.logHeight (fun i => (WeierstrassCurve.addSubMap E.toWeierstrass i).eval (P.sym2x Q)) =
      Height.logHeight ((P + Q).sym2x (P - Q)) := by
  rw [eval_addSubMap_short]
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · rw [← WeierstrassCurve.Affine.Point.zero_def, zero_add, zero_sub,
      WeierstrassCurve.Affine.Point.sym2x_neg_right]
    rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def]
      congr 1; ext i; fin_cases i <;> simp
    · congr 1; ext i; fin_cases i <;> simp <;> ring
  · rcases Q with _ | ⟨x₂, y₂, h₂⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def, add_zero, sub_zero]
      congr 1; ext i; fin_cases i <;> simp <;> ring
    · have heq1 : y₁ ^ 2 = x₁ ^ 3 + (E.A : ℚ) * x₁ + (E.B : ℚ) :=
        (short_equation_iff E x₁ y₁).mp h₁.1
      have heq2 : y₂ ^ 2 = x₂ ^ 3 + (E.A : ℚ) * x₂ + (E.B : ℚ) :=
        (short_equation_iff E x₂ y₂).mp h₂.1
      by_cases hx : x₁ = x₂
      · have hy1_ne : y₁ ≠ 0 := short_y_ne_zero_of_no_root E hno h₁.1
        have hyn : y₁ ≠ E.toWeierstrass.negY x₁ y₁ := by
          rw [short_negY]; intro h; exact hy1_ne (by linarith)
        have hslope_eq : E.toWeierstrass.slope x₁ x₁ y₁ y₁ = (3 * x₁ ^ 2 + (E.A : ℚ)) / (2 * y₁) := by
          have hyn' : y₁ ≠ -y₁ := fun h => hy1_ne (by linarith)
          simp only [WeierstrassCurve.Affine.slope, ↓reduceIte]
          rw [short_negY, if_neg hyn']
          simp only [RatEllipticCurve.toWeierstrass]
          ring
        have haddX_eq : E.toWeierstrass.addX x₁ x₁ (E.toWeierstrass.slope x₁ x₁ y₁ y₁) =
            ((3 * x₁ ^ 2 + (E.A : ℚ)) / (2 * y₁)) ^ 2 - 2 * x₁ := by
          rw [hslope_eq]
          simp only [WeierstrassCurve.Affine.addX, RatEllipticCurve.toWeierstrass]
          ring
        have h4y_ne : 4 * y₁ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy1_ne)
        have hvec : ![(x₁ * x₁) ^ 2 - 2 * (E.A : ℚ) * (x₁ * x₁) * 1 -
              4 * (E.B : ℚ) * (x₁ + x₁) * 1 + (E.A : ℚ) ^ 2 * 1 ^ 2,
              2 * (x₁ + x₁) * (x₁ * x₁) + 2 * (E.A : ℚ) * (x₁ + x₁) * 1 + 4 * (E.B : ℚ) * 1 ^ 2,
              (x₁ + x₁) ^ 2 - 4 * (x₁ * x₁) * 1] =
            (4 * y₁ ^ 2) • ![E.toWeierstrass.addX x₁ x₁ (E.toWeierstrass.slope x₁ x₁ y₁ y₁), 1, 0] := by
          rw [haddX_eq]
          ext i
          fin_cases i
          · change (x₁ * x₁) ^ 2 - 2 * (E.A : ℚ) * (x₁ * x₁) * 1 -
                4 * (E.B : ℚ) * (x₁ + x₁) * 1 + (E.A : ℚ) ^ 2 * 1 ^ 2 =
              (4 * y₁ ^ 2) * (((3 * x₁ ^ 2 + (E.A : ℚ)) / (2 * y₁)) ^ 2 - 2 * x₁)
            field_simp [hy1_ne]
            linear_combination 32 * x₁ * heq1
          · change 2 * (x₁ + x₁) * (x₁ * x₁) + 2 * (E.A : ℚ) * (x₁ + x₁) * 1 +
                4 * (E.B : ℚ) * 1 ^ 2 = (4 * y₁ ^ 2) * 1
            linear_combination -4 * heq1
          · change (x₁ + x₁) ^ 2 - 4 * (x₁ * x₁) * 1 = (4 * y₁ ^ 2) * 0
            ring
        have hy_cases : y₁ = y₂ ∨ y₁ = -y₂ := by
          have hsq : y₁ ^ 2 = y₂ ^ 2 := by rw [heq1, heq2, hx]
          exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
        rcases hy_cases with hy | hy
        · subst hx; subst hy
          have hsub0 : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ -
              WeierstrassCurve.Affine.Point.some x₁ y₁ h₂ = 0 := by
            have h12 : h₁ = h₂ := Subsingleton.elim _ _
            rw [h12, sub_self]
          have hadd2 : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              WeierstrassCurve.Affine.Point.some x₁ y₁ h₂ =
              WeierstrassCurve.Affine.Point.some _ _
                (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun h => hyn h.2)) :=
            WeierstrassCurve.Affine.Point.add_of_Y_ne hyn
          rw [hsub0, hadd2, WeierstrassCurve.Affine.Point.sym2x_some_zero,
            WeierstrassCurve.Affine.Point.sym2x_some_some]
          change Height.logHeight ![(x₁ * x₁) ^ 2 - 2 * (E.A : ℚ) * (x₁ * x₁) * 1 -
              4 * (E.B : ℚ) * (x₁ + x₁) * 1 + (E.A : ℚ) ^ 2 * 1 ^ 2,
              2 * (x₁ + x₁) * (x₁ * x₁) + 2 * (E.A : ℚ) * (x₁ + x₁) * 1 + 4 * (E.B : ℚ) * 1 ^ 2,
              (x₁ + x₁) ^ 2 - 4 * (x₁ * x₁) * 1] =
            Height.logHeight ![E.toWeierstrass.addX x₁ x₁ (E.toWeierstrass.slope x₁ x₁ y₁ y₁), 1, 0]
          rw [hvec, Height.logHeight_smul_eq_logHeight _ h4y_ne]
        · subst hx
          have hneg : WeierstrassCurve.Affine.Point.some x₁ y₂ h₂ =
              -WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := by
            rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨rfl, by rw [short_negY]; linarith⟩
          rw [hneg, add_neg_cancel, sub_neg_eq_add]
          have hadd2 : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
              WeierstrassCurve.Affine.Point.some _ _
                (WeierstrassCurve.Affine.nonsingular_add h₁ h₁ (fun h => hyn h.2)) :=
            WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyn
          rw [hadd2, WeierstrassCurve.Affine.Point.sym2x_zero_some,
            WeierstrassCurve.Affine.Point.sym2x_neg_right,
            WeierstrassCurve.Affine.Point.sym2x_some_some]
          change Height.logHeight ![(x₁ * x₁) ^ 2 - 2 * (E.A : ℚ) * (x₁ * x₁) * 1 -
              4 * (E.B : ℚ) * (x₁ + x₁) * 1 + (E.A : ℚ) ^ 2 * 1 ^ 2,
              2 * (x₁ + x₁) * (x₁ * x₁) + 2 * (E.A : ℚ) * (x₁ + x₁) * 1 + 4 * (E.B : ℚ) * 1 ^ 2,
              (x₁ + x₁) ^ 2 - 4 * (x₁ * x₁) * 1] =
            Height.logHeight ![E.toWeierstrass.addX x₁ x₁ (E.toWeierstrass.slope x₁ x₁ y₁ y₁), 1, 0]
          rw [hvec, Height.logHeight_smul_eq_logHeight _ h4y_ne]
      · have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
        have hdx2 : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 hdx
        have hadd : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
            WeierstrassCurve.Affine.Point.some _ _
              (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun h => hx h.1)) :=
          WeierstrassCurve.Affine.Point.add_of_X_ne hx
        have hsub : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ -
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
            WeierstrassCurve.Affine.Point.some _ _
              (WeierstrassCurve.Affine.nonsingular_add h₁
                ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr h₂) (fun h => hx h.1)) := by
          rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some]
          exact WeierstrassCurve.Affine.Point.add_of_X_ne hx
        rw [hadd, hsub, WeierstrassCurve.Affine.Point.sym2x_some_some,
          WeierstrassCurve.Affine.Point.sym2x_some_some]
        have hxp : E.toWeierstrass.addX x₁ x₂ (E.toWeierstrass.slope x₁ x₂ y₁ y₂) =
            ((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ := by
          simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope, hx, ↓reduceIte,
            RatEllipticCurve.toWeierstrass]
          ring
        have hxm : E.toWeierstrass.addX x₁ x₂
            (E.toWeierstrass.slope x₁ x₂ y₁ (E.toWeierstrass.negY x₂ y₂)) =
            ((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂ := by
          rw [short_negY]
          simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope, hx, ↓reduceIte,
            RatEllipticCurve.toWeierstrass]
          ring
        have hvec : ![(x₁ * x₂) ^ 2 - 2 * (E.A : ℚ) * (x₁ * x₂) * 1 -
              4 * (E.B : ℚ) * (x₁ + x₂) * 1 + (E.A : ℚ) ^ 2 * 1 ^ 2,
              2 * (x₁ + x₂) * (x₁ * x₂) + 2 * (E.A : ℚ) * (x₁ + x₂) * 1 + 4 * (E.B : ℚ) * 1 ^ 2,
              (x₁ + x₂) ^ 2 - 4 * (x₁ * x₂) * 1] =
            (x₁ - x₂) ^ 2 • ![E.toWeierstrass.addX x₁ x₂ (E.toWeierstrass.slope x₁ x₂ y₁ y₂) *
                E.toWeierstrass.addX x₁ x₂
                  (E.toWeierstrass.slope x₁ x₂ y₁ (E.toWeierstrass.negY x₂ y₂)),
              E.toWeierstrass.addX x₁ x₂ (E.toWeierstrass.slope x₁ x₂ y₁ y₂) +
                E.toWeierstrass.addX x₁ x₂
                  (E.toWeierstrass.slope x₁ x₂ y₁ (E.toWeierstrass.negY x₂ y₂)),
              1] := by
          rw [hxp, hxm]
          ext i
          fin_cases i
          · change (x₁ * x₂) ^ 2 - 2 * (E.A : ℚ) * (x₁ * x₂) * 1 -
                4 * (E.B : ℚ) * (x₁ + x₂) * 1 + (E.A : ℚ) ^ 2 * 1 ^ 2 =
              (x₁ - x₂) ^ 2 * ((((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) *
                (((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂))
            field_simp [hdx]
            have hcross : (y₁ ^ 2 - y₂ ^ 2) ^ 2 =
                ((x₁ ^ 3 + (E.A : ℚ) * x₁ + (E.B : ℚ)) -
                  (x₂ ^ 3 + (E.A : ℚ) * x₂ + (E.B : ℚ))) ^ 2 := by
              rw [heq1, heq2]
            linear_combination -hcross +
              2 * (x₁ + x₂) * (x₁ - x₂) ^ 2 * (heq1 + heq2)
          · change 2 * (x₁ + x₂) * (x₁ * x₂) + 2 * (E.A : ℚ) * (x₁ + x₂) * 1 +
                4 * (E.B : ℚ) * 1 ^ 2 =
              (x₁ - x₂) ^ 2 * ((((y₁ - y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂) +
                (((y₁ + y₂) / (x₁ - x₂)) ^ 2 - x₁ - x₂))
            field_simp [hdx]
            linear_combination -2 * heq1 - 2 * heq2
          · change (x₁ + x₂) ^ 2 - 4 * (x₁ * x₂) * 1 = (x₁ - x₂) ^ 2 * 1
            ring
        change Height.logHeight ![(x₁ * x₂) ^ 2 - 2 * (E.A : ℚ) * (x₁ * x₂) * 1 -
            4 * (E.B : ℚ) * (x₁ + x₂) * 1 + (E.A : ℚ) ^ 2 * 1 ^ 2,
            2 * (x₁ + x₂) * (x₁ * x₂) + 2 * (E.A : ℚ) * (x₁ + x₂) * 1 + 4 * (E.B : ℚ) * 1 ^ 2,
            (x₁ + x₂) ^ 2 - 4 * (x₁ * x₂) * 1] =
          Height.logHeight ![E.toWeierstrass.addX x₁ x₂ (E.toWeierstrass.slope x₁ x₂ y₁ y₂) *
              E.toWeierstrass.addX x₁ x₂
                (E.toWeierstrass.slope x₁ x₂ y₁ (E.toWeierstrass.negY x₂ y₂)),
            E.toWeierstrass.addX x₁ x₂ (E.toWeierstrass.slope x₁ x₂ y₁ y₂) +
              E.toWeierstrass.addX x₁ x₂
                (E.toWeierstrass.slope x₁ x₂ y₁ (E.toWeierstrass.negY x₂ y₂)),
            1]
        rw [hvec, Height.logHeight_smul_eq_logHeight _ hdx2]

/-- Approximate parallelogram law for the naive logarithmic height on `E(Q)`. -/
lemma approx_parallelogram (hno : ∀ x : ℚ, (cubicRat E.A E.B).eval x ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P Q : E.toWeierstrass.Point,
      |naiveHeight E (P + Q) + naiveHeight E (P - Q) -
        2 * naiveHeight E P - 2 * naiveHeight E Q| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le
    E.toWeierstrass
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨max C₀ 0 + 3 * Real.log 2, by linarith [le_max_right C₀ 0], fun P Q => ?_⟩
  have h1 := hC₀ (P.sym2x Q)
  rw [logHeight_addSubMap_sym2x E hno P Q] at h1
  have h2 := abs_logHeight_sym2x_sub_le E (P + Q) (P - Q)
  have h3 := abs_logHeight_sym2x_sub_le E P Q
  have h1' := abs_sub_le_iff.mp h1
  have h2' := abs_sub_le_iff.mp h2
  have h3' := abs_sub_le_iff.mp h3
  have hC0_le : C₀ ≤ max C₀ 0 := le_max_left _ _
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- The Mordell-Weil theorem for a rational short Weierstrass elliptic curve whose cubic RHS is
irreducible over `Q`. -/
theorem mordell_weil_of_irreducible [hirr : Fact (Irreducible (cubicRat E.A E.B))] :
    Module.Finite ℤ E.toWeierstrass.Point := by
  classical
  have hno := no_rat_root_of_irreducible E
  obtain ⟨C, hC0, hpara⟩ := approx_parallelogram E hno
  have hfinQ := weak_mordell_weil E
  let Qtyp := E.toWeierstrass.Point ⧸
    (AddMonoidHom.range (nsmulAddMonoidHom 2 : E.toWeierstrass.Point →+ E.toWeierstrass.Point))
  let _ : Fintype Qtyp := Fintype.ofFinite Qtyp
  let R : Finset E.toWeierstrass.Point := Finset.univ.image (fun c : Qtyp => Quotient.out c)
  have hR_rep : ∀ P : E.toWeierstrass.Point,
      ∃ r ∈ R, ∃ Q : E.toWeierstrass.Point, P = (2 : ℤ) • Q + r := by
    intro P
    let c : Qtyp := QuotientAddGroup.mk P
    let r : E.toWeierstrass.Point := Quotient.out c
    have hr : r ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ c)
    have hmk : QuotientAddGroup.mk r = c := Quotient.out_eq c
    have hdiff : -r + P ∈ AddMonoidHom.range (nsmulAddMonoidHom 2) :=
      (QuotientAddGroup.eq).mp hmk
    obtain ⟨Q, hQ⟩ := hdiff
    refine ⟨r, hr, Q, ?_⟩
    have h2Q : (2 : ℤ) • Q = -r + P := by
      simpa [two_nsmul, two_zsmul] using hQ
    rw [h2Q, add_comm, ← add_assoc, add_neg_cancel, zero_add]
  let MR : ℝ := ∑ r ∈ R, naiveHeight E r
  have hMR_ge : ∀ r ∈ R, naiveHeight E r ≤ MR := fun r hr =>
    Finset.single_le_sum (fun x _ => naiveHeight_nonneg E x) hr
  have hMR0 : 0 ≤ MR := Finset.sum_nonneg fun x _ => naiveHeight_nonneg E x
  let B : ℝ := MR + C + 1
  let S : Set E.toWeierstrass.Point := { Q | naiveHeight E Q ≤ B }
  have hSfin : S.Finite := naiveHeight_finite_le E B
  let G : AddSubsemigroup E.toWeierstrass.Point := AddSubsemigroup.closure (S ∪ (R : Set _))
  have hgen : ∀ P : E.toWeierstrass.Point, P ∈ G := by
    intro P
    suffices ∀ n : ℕ, ∀ P : E.toWeierstrass.Point, ⌊2 * naiveHeight E P⌋₊ ≤ n → P ∈ G from
      this ⌊2 * naiveHeight E P⌋₊ P le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro P hn
      by_cases hle : naiveHeight E P ≤ B
      · exact AddSubsemigroup.subset_closure (Or.inl hle)
      · push Not at hle
        obtain ⟨r, hr, Q, hPQ⟩ := hR_rep P
        have h2Q : (2 : ℤ) • Q = P - r := by
          rw [hPQ]; abel
        have hpara1 := (abs_sub_le_iff.mp (hpara Q Q)).2
        rw [sub_self, naiveHeight_zero, add_zero] at hpara1
        have hQ2 : 4 * naiveHeight E Q - C ≤ naiveHeight E ((2 : ℤ) • Q) := by
          rw [two_zsmul]; linarith
        have hpara2 := (abs_sub_le_iff.mp (hpara P r)).1
        have hPr_nn : 0 ≤ naiveHeight E (P + r) := naiveHeight_nonneg E (P + r)
        have hPmr : naiveHeight E (P - r) ≤ 2 * naiveHeight E P + 2 * MR + C := by
          linarith [hMR_ge r hr]
        have hQ_drop : 2 * naiveHeight E Q + 1 < 2 * naiveHeight E P := by
          rw [h2Q] at hQ2
          linarith
        have hQ_nn : 0 ≤ 2 * naiveHeight E Q := by linarith [naiveHeight_nonneg E Q]
        have hfloor_lt : ⌊2 * naiveHeight E Q⌋₊ < ⌊2 * naiveHeight E P⌋₊ := by
          have h1 : (⌊2 * naiveHeight E Q⌋₊ : ℝ) ≤ 2 * naiveHeight E Q := Nat.floor_le hQ_nn
          have h2 : (⌊2 * naiveHeight E Q⌋₊ + 1 : ℕ) ≤ ⌊2 * naiveHeight E P⌋₊ := by
            refine Nat.le_floor ?_
            push_cast
            linarith
          omega
        have hQ_mem : Q ∈ G := ih ⌊2 * naiveHeight E Q⌋₊ (lt_of_lt_of_le hfloor_lt hn) Q le_rfl
        have hr_mem : r ∈ G := AddSubsemigroup.subset_closure (Or.inr hr)
        rw [hPQ, two_zsmul]
        exact G.add_mem (G.add_mem hQ_mem hQ_mem) hr_mem
  have htop : G = ⊤ := eq_top_iff.mpr fun P _ => hgen P
  have hfin_set : (S ∪ (R : Set E.toWeierstrass.Point)).Finite := hSfin.union R.finite_toSet
  rw [Module.Finite.iff_addGroup_fg]
  exact ⟨hfin_set.toFinset, by simpa only [Set.Finite.coe_toFinset] using htop⟩

end HeightDescent

end EC32Proof

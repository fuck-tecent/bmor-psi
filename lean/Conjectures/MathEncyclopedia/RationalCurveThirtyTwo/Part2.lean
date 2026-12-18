import Conjectures.MathEncyclopedia.RationalCurveThirtyTwo.Part1

open scoped nonZeroDivisors NumberField
open EllipticCurveRank WeierstrassCurve Polynomial

namespace EC32Proof

/- Section 4: Explicit mod-p 2-descent homomorphisms via O_K -> ZMod p -/

section ModPDescent

variable (E : RatEllipticCurve) [hirr : Fact (Irreducible (cubicRat E.A E.B))]

def discInt (E : RatEllipticCurve) : ℤ :=
  -(4 * E.A ^ 3 + 27 * E.B ^ 2)

lemma pbK_repr_of_coords (c₀ c₁ c₂ : ℚ) :
    let z : KField E := (c₀ : KField E) + (c₁ : KField E) * theta E + (c₂ : KField E) * theta E ^ 2
    (pbK E).basis.repr z ⟨0, by rw [pbK_dim]; omega⟩ = c₀ ∧
    (pbK E).basis.repr z ⟨1, by rw [pbK_dim]; omega⟩ = c₁ ∧
    (pbK E).basis.repr z ⟨2, by rw [pbK_dim]; omega⟩ = c₂ := by
  intro z
  have hdim : (pbK E).dim = 3 := pbK_dim E
  let b := (pbK E).basis
  let c := b.repr z
  have hsum := b.sum_repr z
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
  exact KField_basis_inj E hsum

lemma trace_KField_eq (c₀ c₁ c₂ : ℚ) :
    Algebra.trace ℚ (KField E)
      ((c₀ : KField E) + (c₁ : KField E) * theta E + (c₂ : KField E) * theta E ^ 2) =
      3 * c₀ - 2 * (E.A : ℚ) * c₂ := by
  set z : KField E := (c₀ : KField E) + (c₁ : KField E) * theta E + (c₂ : KField E) * theta E ^ 2
  have hdim : (pbK E).dim = 3 := pbK_dim E
  rw [Algebra.trace_eq_matrix_trace (pbK E).basis, Matrix.trace]
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  have heq : (Finset.univ : Finset (Fin (pbK E).dim)) =
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, true_iff]
    omega
  rw [heq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · have hth := theta_cube E
    rw [Rat.cast_intCast, Rat.cast_intCast] at hth
    have h0 : z * (pbK E).basis ⟨0, by omega⟩ =
        (c₀ : KField E) + (c₁ : KField E) * theta E + (c₂ : KField E) * theta E ^ 2 := by
      simp only [PowerBasis.coe_basis, pbK_gen, pow_zero, mul_one, z]
    have h1 : z * (pbK E).basis ⟨1, by omega⟩ =
        ((-(E.B : ℚ) * c₂ : ℚ) : KField E) + ((c₀ - (E.A : ℚ) * c₂ : ℚ) : KField E) * theta E +
          (c₁ : KField E) * theta E ^ 2 := by
      simp only [PowerBasis.coe_basis, pbK_gen, pow_one, z]
      push_cast
      linear_combination (c₂ : KField E) * hth
    have h2 : z * (pbK E).basis ⟨2, by omega⟩ =
        ((-(E.B : ℚ) * c₁ : ℚ) : KField E) +
          ((-(E.A : ℚ) * c₁ - (E.B : ℚ) * c₂ : ℚ) : KField E) * theta E +
          ((c₀ - (E.A : ℚ) * c₂ : ℚ) : KField E) * theta E ^ 2 := by
      simp only [PowerBasis.coe_basis, pbK_gen, z]
      push_cast
      linear_combination ((c₁ : KField E) + (c₂ : KField E) * theta E) * hth
    have hr0 := (pbK_repr_of_coords E c₀ c₁ c₂).1
    have hr1 := (pbK_repr_of_coords E (-(E.B : ℚ) * c₂) (c₀ - (E.A : ℚ) * c₂) c₁).2.1
    have hr2 := (pbK_repr_of_coords E (-(E.B : ℚ) * c₁) (-(E.A : ℚ) * c₁ - (E.B : ℚ) * c₂)
      (c₀ - (E.A : ℚ) * c₂)).2.2
    rw [h0, h1, h2, hr0, hr1, hr2]
    ring
  · simp
  · simp

noncomputable def intT0 (α : 𝓞 (KField E)) : ℤ :=
  Algebra.trace ℤ (𝓞 (KField E)) α

noncomputable def intT1 (α : 𝓞 (KField E)) : ℤ :=
  Algebra.trace ℤ (𝓞 (KField E)) (α * thetaInt E)

noncomputable def intT2 (α : 𝓞 (KField E)) : ℤ :=
  Algebra.trace ℤ (𝓞 (KField E)) (α * thetaInt E ^ 2)

noncomputable def coordN0 (α : 𝓞 (KField E)) : ℤ :=
  -(4 * E.A ^ 3 + 9 * E.B ^ 2) * intT0 E α + 6 * E.A * E.B * intT1 E α -
    4 * E.A ^ 2 * intT2 E α

noncomputable def coordN1 (α : 𝓞 (KField E)) : ℤ :=
  6 * E.A * E.B * intT0 E α + 2 * E.A ^ 2 * intT1 E α + 9 * E.B * intT2 E α

noncomputable def coordN2 (α : 𝓞 (KField E)) : ℤ :=
  -4 * E.A ^ 2 * intT0 E α + 9 * E.B * intT1 E α - 6 * E.A * intT2 E α

lemma disc_mul_eq_coords (α : 𝓞 (KField E)) :
    ((discInt E : ℤ) : KField E) * (α : KField E) =
      (coordN0 E α : KField E) + (coordN1 E α : KField E) * theta E +
        (coordN2 E α : KField E) * theta E ^ 2 := by
  obtain ⟨c₀, c₁, c₂, hα⟩ := KField_basis_repr E (α : KField E)
  have hth := theta_cube E
  rw [Rat.cast_intCast, Rat.cast_intCast] at hth
  have ht0 : (intT0 E α : ℚ) = 3 * c₀ - 2 * (E.A : ℚ) * c₂ := by
    rw [intT0, Algebra.coe_trace_int, hα, trace_KField_eq]
  have ht1 : (intT1 E α : ℚ) = -2 * (E.A : ℚ) * c₁ - 3 * (E.B : ℚ) * c₂ := by
    have hmul : ((α * thetaInt E : 𝓞 (KField E)) : KField E) =
        ((-(E.B : ℚ) * c₂ : ℚ) : KField E) + ((c₀ - (E.A : ℚ) * c₂ : ℚ) : KField E) * theta E +
          (c₁ : KField E) * theta E ^ 2 := by
      change algebraMap (𝓞 (KField E)) (KField E) (α * thetaInt E) = _
      rw [map_mul]
      change (α : KField E) * theta E = _
      rw [hα]
      push_cast
      linear_combination (c₂ : KField E) * hth
    rw [intT1, Algebra.coe_trace_int, hmul, trace_KField_eq]
    ring
  have ht2 : (intT2 E α : ℚ) = -2 * (E.A : ℚ) * c₀ - 3 * (E.B : ℚ) * c₁ +
      2 * (E.A : ℚ) ^ 2 * c₂ := by
    have hmul : ((α * thetaInt E ^ 2 : 𝓞 (KField E)) : KField E) =
        ((-(E.B : ℚ) * c₁ : ℚ) : KField E) +
          ((-(E.A : ℚ) * c₁ - (E.B : ℚ) * c₂ : ℚ) : KField E) * theta E +
          ((c₀ - (E.A : ℚ) * c₂ : ℚ) : KField E) * theta E ^ 2 := by
      change algebraMap (𝓞 (KField E)) (KField E) (α * thetaInt E ^ 2) = _
      rw [map_mul, map_pow]
      change (α : KField E) * theta E ^ 2 = _
      rw [hα]
      push_cast
      linear_combination ((c₁ : KField E) + (c₂ : KField E) * theta E) * hth
    rw [intT2, Algebra.coe_trace_int, hmul, trace_KField_eq]
    ring
  have hq0 : (coordN0 E α : ℚ) = (discInt E : ℚ) * c₀ := by
    simp only [coordN0, discInt]; push_cast; rw [ht0, ht1, ht2]; ring
  have hq1 : (coordN1 E α : ℚ) = (discInt E : ℚ) * c₁ := by
    simp only [coordN1, discInt]; push_cast; rw [ht0, ht1, ht2]; ring
  have hq2 : (coordN2 E α : ℚ) = (discInt E : ℚ) * c₂ := by
    simp only [coordN2, discInt]; push_cast; rw [ht0, ht1, ht2]; ring
  have hK0 : (coordN0 E α : KField E) = ((discInt E : ℤ) : KField E) * (c₀ : KField E) := by
    exact_mod_cast hq0
  have hK1 : (coordN1 E α : KField E) = ((discInt E : ℤ) : KField E) * (c₁ : KField E) := by
    exact_mod_cast hq1
  have hK2 : (coordN2 E α : KField E) = ((discInt E : ℤ) : KField E) * (c₂ : KField E) := by
    exact_mod_cast hq2
  rw [hK0, hK1, hK2, hα]
  ring

lemma coordN_add (α β : 𝓞 (KField E)) :
    coordN0 E (α + β) = coordN0 E α + coordN0 E β ∧
    coordN1 E (α + β) = coordN1 E α + coordN1 E β ∧
    coordN2 E (α + β) = coordN2 E α + coordN2 E β := by
  have h0 : intT0 E (α + β) = intT0 E α + intT0 E β := map_add _ _ _
  have h1 : intT1 E (α + β) = intT1 E α + intT1 E β := by
    simp only [intT1, add_mul, map_add]
  have h2 : intT2 E (α + β) = intT2 E α + intT2 E β := by
    simp only [intT2, add_mul, map_add]
  refine ⟨?_, ?_, ?_⟩
  · simp only [coordN0, h0, h1, h2]; ring
  · simp only [coordN1, h0, h1, h2]; ring
  · simp only [coordN2, h0, h1, h2]; ring

/-- Explicit ring homomorphism `O_K ->+* ZMod p` sending `theta` to a root `r` of `X^3 + A X + B`
mod `p`, when `p` does not divide `-(4 A^3 + 27 B^2)`. -/
noncomputable def evMod {p : ℕ} [Fact p.Prime] (r : ZMod p)
    (hr : r ^ 3 + (E.A : ZMod p) * r + (E.B : ZMod p) = 0)
    (hD : (discInt E : ZMod p) ≠ 0) :
    𝓞 (KField E) →+* ZMod p where
  toFun α :=
    (discInt E : ZMod p)⁻¹ *
      ((coordN0 E α : ZMod p) + (coordN1 E α : ZMod p) * r + (coordN2 E α : ZMod p) * r ^ 2)
  map_one' := by
    have h1 := disc_mul_eq_coords E 1
    have hone : ((1 : 𝓞 (KField E)) : KField E) = 1 :=
      map_one (algebraMap (𝓞 (KField E)) (KField E))
    rw [hone, mul_one] at h1
    have hlin : ((discInt E : ℚ) : KField E) + ((0 : ℚ) : KField E) * theta E +
        ((0 : ℚ) : KField E) * theta E ^ 2 =
        ((coordN0 E 1 : ℚ) : KField E) + ((coordN1 E 1 : ℚ) : KField E) * theta E +
          ((coordN2 E 1 : ℚ) : KField E) * theta E ^ 2 := by
      push_cast
      linear_combination h1
    obtain ⟨hc0, hc1, hc2⟩ := KField_basis_inj E hlin
    have h0z : coordN0 E 1 = discInt E := by exact_mod_cast hc0.symm
    have h1z : coordN1 E 1 = 0 := by exact_mod_cast hc1.symm
    have h2z : coordN2 E 1 = 0 := by exact_mod_cast hc2.symm
    rw [h0z, h1z, h2z]
    simp only [Int.cast_zero, zero_mul, add_zero, inv_mul_cancel₀ hD]
  map_mul' α β := by
    let a0 := coordN0 E α; let a1 := coordN1 E α; let a2 := coordN2 E α
    let b0 := coordN0 E β; let b1 := coordN1 E β; let b2 := coordN2 E β
    let q0 : ℤ := a0 * b0 - E.B * (a1 * b2 + a2 * b1)
    let q1 : ℤ := a0 * b1 + a1 * b0 - E.A * (a1 * b2 + a2 * b1) - E.B * (a2 * b2)
    let q2 : ℤ := a0 * b2 + a1 * b1 + a2 * b0 - E.A * (a2 * b2)
    have hα := disc_mul_eq_coords E α
    have hβ := disc_mul_eq_coords E β
    have hαβ := disc_mul_eq_coords E (α * β)
    have hth := theta_cube E
    rw [Rat.cast_intCast, Rat.cast_intCast] at hth
    have hprod_K : (q0 : KField E) + (q1 : KField E) * theta E + (q2 : KField E) * theta E ^ 2 =
        ((discInt E * coordN0 E (α * β) : ℤ) : KField E) +
          ((discInt E * coordN1 E (α * β) : ℤ) : KField E) * theta E +
          ((discInt E * coordN2 E (α * β) : ℤ) : KField E) * theta E ^ 2 := by
      have hmul_ab : ((α * β : 𝓞 (KField E)) : KField E) = (α : KField E) * (β : KField E) := by
        change algebraMap (𝓞 (KField E)) (KField E) (α * β) = _
        rw [map_mul]
      rw [hmul_ab] at hαβ
      simp only [q0, q1, q2]
      push_cast
      linear_combination -((a1 : KField E) * (b2 : KField E) + (a2 : KField E) * (b1 : KField E) +
          (a2 : KField E) * (b2 : KField E) * theta E) * hth -
        ((a0 : KField E) + (a1 : KField E) * theta E + (a2 : KField E) * theta E ^ 2) * hβ -
        ((discInt E : KField E) * (β : KField E)) * hα +
        (discInt E : KField E) * hαβ
    have hlin : ((q0 : ℚ) : KField E) + ((q1 : ℚ) : KField E) * theta E +
        ((q2 : ℚ) : KField E) * theta E ^ 2 =
        (((discInt E * coordN0 E (α * β) : ℤ) : ℚ) : KField E) +
          (((discInt E * coordN1 E (α * β) : ℤ) : ℚ) : KField E) * theta E +
          (((discInt E * coordN2 E (α * β) : ℤ) : ℚ) : KField E) * theta E ^ 2 := by
      simpa only [Rat.cast_intCast] using hprod_K
    obtain ⟨hq0, hq1, hq2⟩ := KField_basis_inj E hlin
    have hq0z : q0 = discInt E * coordN0 E (α * β) := by exact_mod_cast hq0
    have hq1z : q1 = discInt E * coordN1 E (α * β) := by exact_mod_cast hq1
    have hq2z : q2 = discInt E * coordN2 E (α * β) := by exact_mod_cast hq2
    have hmod_poly : ((a0 : ZMod p) + (a1 : ZMod p) * r + (a2 : ZMod p) * r ^ 2) *
        ((b0 : ZMod p) + (b1 : ZMod p) * r + (b2 : ZMod p) * r ^ 2) =
        (q0 : ZMod p) + (q1 : ZMod p) * r + (q2 : ZMod p) * r ^ 2 := by
      simp only [q0, q1, q2]
      push_cast
      linear_combination ((a1 : ZMod p) * (b2 : ZMod p) + (a2 : ZMod p) * (b1 : ZMod p) +
          (a2 : ZMod p) * (b2 : ZMod p) * r) * hr
    have hq_mod : (q0 : ZMod p) + (q1 : ZMod p) * r + (q2 : ZMod p) * r ^ 2 =
        (discInt E : ZMod p) *
          ((coordN0 E (α * β) : ZMod p) + (coordN1 E (α * β) : ZMod p) * r +
            (coordN2 E (α * β) : ZMod p) * r ^ 2) := by
      rw [hq0z, hq1z, hq2z]
      push_cast
      ring
    have hmul_mod : ((a0 : ZMod p) + (a1 : ZMod p) * r + (a2 : ZMod p) * r ^ 2) *
        ((b0 : ZMod p) + (b1 : ZMod p) * r + (b2 : ZMod p) * r ^ 2) =
        (discInt E : ZMod p) *
          ((coordN0 E (α * β) : ZMod p) + (coordN1 E (α * β) : ZMod p) * r +
            (coordN2 E (α * β) : ZMod p) * r ^ 2) :=
      hmod_poly.trans hq_mod
    change (discInt E : ZMod p)⁻¹ *
        ((coordN0 E (α * β) : ZMod p) + (coordN1 E (α * β) : ZMod p) * r +
          (coordN2 E (α * β) : ZMod p) * r ^ 2) =
      ((discInt E : ZMod p)⁻¹ *
        ((a0 : ZMod p) + (a1 : ZMod p) * r + (a2 : ZMod p) * r ^ 2)) *
      ((discInt E : ZMod p)⁻¹ *
        ((b0 : ZMod p) + (b1 : ZMod p) * r + (b2 : ZMod p) * r ^ 2))
    rw [mul_mul_mul_comm, hmul_mod]
    field_simp [hD]
  map_zero' := by
    have h0 := disc_mul_eq_coords E 0
    have hzero : ((0 : 𝓞 (KField E)) : KField E) = 0 :=
      map_zero (algebraMap (𝓞 (KField E)) (KField E))
    rw [hzero, mul_zero] at h0
    have hlin : ((0 : ℚ) : KField E) + ((0 : ℚ) : KField E) * theta E +
        ((0 : ℚ) : KField E) * theta E ^ 2 =
        ((coordN0 E 0 : ℚ) : KField E) + ((coordN1 E 0 : ℚ) : KField E) * theta E +
          ((coordN2 E 0 : ℚ) : KField E) * theta E ^ 2 := by
      push_cast
      linear_combination h0
    obtain ⟨hc0, hc1, hc2⟩ := KField_basis_inj E hlin
    have h0z : coordN0 E 0 = 0 := by exact_mod_cast hc0.symm
    have h1z : coordN1 E 0 = 0 := by exact_mod_cast hc1.symm
    have h2z : coordN2 E 0 = 0 := by exact_mod_cast hc2.symm
    rw [h0z, h1z, h2z]
    simp
  map_add' α β := by
    obtain ⟨h0, h1, h2⟩ := coordN_add E α β
    rw [h0, h1, h2]
    push_cast
    ring

lemma evMod_thetaInt {p : ℕ} [Fact p.Prime] (r : ZMod p)
    (hr : r ^ 3 + (E.A : ZMod p) * r + (E.B : ZMod p) = 0)
    (hD : (discInt E : ZMod p) ≠ 0) :
    evMod E r hr hD (thetaInt E) = r := by
  have h1 := disc_mul_eq_coords E (thetaInt E)
  have hlin : ((0 : ℚ) : KField E) + ((discInt E : ℚ) : KField E) * theta E +
      ((0 : ℚ) : KField E) * theta E ^ 2 =
      ((coordN0 E (thetaInt E) : ℚ) : KField E) +
        ((coordN1 E (thetaInt E) : ℚ) : KField E) * theta E +
        ((coordN2 E (thetaInt E) : ℚ) : KField E) * theta E ^ 2 := by
    push_cast
    simpa only [thetaInt_coe, zero_add, zero_mul, add_zero] using h1
  obtain ⟨hc0, hc1, hc2⟩ := KField_basis_inj E hlin
  have h0z : coordN0 E (thetaInt E) = 0 := by exact_mod_cast hc0.symm
  have h1z : coordN1 E (thetaInt E) = discInt E := by exact_mod_cast hc1.symm
  have h2z : coordN2 E (thetaInt E) = 0 := by exact_mod_cast hc2.symm
  change (discInt E : ZMod p)⁻¹ *
      ((coordN0 E (thetaInt E) : ZMod p) + (coordN1 E (thetaInt E) : ZMod p) * r +
        (coordN2 E (thetaInt E) : ZMod p) * r ^ 2) = r
  rw [h0z, h1z, h2z]
  simp only [Int.cast_zero, zero_add, zero_mul, add_zero, inv_mul_cancel_left₀ hD]

/-- The height-1 prime ideal `ker(evMod)` of `O_K`. -/
noncomputable def primeOfRoot {p : ℕ} [Fact p.Prime] (r : ZMod p)
    (hr : r ^ 3 + (E.A : ZMod p) * r + (E.B : ZMod p) = 0)
    (hD : (discInt E : ZMod p) ≠ 0) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E)) where
  asIdeal := RingHom.ker (evMod E r hr hD)
  isPrime := RingHom.ker_isPrime (evMod E r hr hD)
  ne_bot := by
    intro hbot
    have hp_mem : (p : 𝓞 (KField E)) ∈ RingHom.ker (evMod E r hr hD) := by
      rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    rw [hbot, Ideal.mem_bot] at hp_mem
    have hp0 : (p : ℕ) = 0 := by exact_mod_cast hp_mem
    exact (Fact.out : p.Prime).ne_zero hp0

/-- Quadratic character `(ZMod p)ˣ ->* Multiplicative (ZMod 2)` via Euler's criterion. -/
def quadChar (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (ZMod p)ˣ →* Multiplicative (ZMod 2) where
  toFun u := if (u : ZMod p) ^ ((p - 1) / 2) = 1 then Multiplicative.ofAdd 0
    else Multiplicative.ofAdd 1
  map_one' := by simp
  map_mul' u v := by
    have hodd : 2 * ((p - 1) / 2) = p - 1 := by
      have hp_odd := hp.out.odd_of_ne_two hp2
      obtain ⟨k, hk⟩ := hp_odd
      omega
    have hpm : ∀ w : (ZMod p)ˣ,
        (w : ZMod p) ^ ((p - 1) / 2) = 1 ∨ (w : ZMod p) ^ ((p - 1) / 2) = -1 := by
      intro w
      have hsq : ((w : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, hodd]
        exact ZMod.pow_card_sub_one_eq_one w.ne_zero
      exact sq_eq_one_iff.mp hsq
    have hne : (1 : ZMod p) ≠ -1 := by
      intro h
      have h2 : (2 : ZMod p) = 0 := by linear_combination h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hge : 2 ≤ p := hp.out.two_le
      omega
    rw [Units.val_mul, mul_pow]
    rcases hpm u with hu | hu <;> rcases hpm v with hv | hv
    · simp only [hu, hv, mul_one, ↓reduceIte]; rfl
    · simp only [hu, hv, one_mul, ↓reduceIte, hne.symm]; rfl
    · simp only [hu, hv, mul_one, ↓reduceIte, hne.symm]; rfl
    · simp only [hu, hv, neg_mul_neg, mul_one, ↓reduceIte, hne.symm]
      change Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd (1 + 1 : ZMod 2)
      congr 1

lemma quadChar_sq (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (u : (ZMod p)ˣ) :
    quadChar p hp2 (u ^ 2) = 1 := by
  have hodd : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two hp2
    omega
  change (if ((u ^ 2 : (ZMod p)ˣ) : ZMod p) ^ ((p - 1) / 2) = 1 then _ else _) = _
  rw [Units.val_pow_eq_pow_val, ← pow_mul, hodd, ZMod.pow_card_sub_one_eq_one u.ne_zero]
  simp only [↓reduceIte]
  rfl

/-- Helper: any `w ∈ KField E` with `v.valuation w = 1` equals `a / b` with `a, b ∈ O_K \ v`. -/
lemma exists_coprime_rep_of_val_eq_one
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 (KField E))) {w : KField E}
    (hw : v.valuation (KField E) w = 1) :
    ∃ a b : 𝓞 (KField E), a ∉ v.asIdeal ∧ b ∉ v.asIdeal ∧
      w * (b : KField E) = (a : KField E) := by
  have hmem : w ∈ v.valuationSubringAtPrime (KField E) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    change v.valuation (KField E) w ≤ 1
    exact le_of_eq hw
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj v.asIdeal.primeCompl
    (⟨w, hmem⟩ : v.valuationSubringAtPrime (KField E))
  have habK : w * (b : KField E) = (a : KField E) := by
    have := congr_arg Subtype.val hab
    exact this
  have hb_not : b ∉ v.asIdeal := hb
  have ha_not : a ∉ v.asIdeal := by
    rw [← v.valuation_eq_one_iff_notMem (K := KField E)]
    change v.valuation (KField E) (a : KField E) = 1
    rw [← habK, map_mul, hw, one_mul]
    exact v.valuation_eq_one_iff_notMem.mpr hb_not
  exact ⟨a, b, ha_not, hb_not, habK⟩

/-- The local residue homomorphism `(KField E)ˣ ->* (ZMod p)ˣ` obtained by removing the power of a
fixed uniformizer `π` at `v = ker(evMod)` and reducing modulo `v`. -/
noncomputable def localResHom {p : ℕ} [Fact p.Prime] (r : ZMod p)
    (hr : r ^ 3 + (E.A : ZMod p) * r + (E.B : ZMod p) = 0)
    (hD : (discInt E : ZMod p) ≠ 0) :
    (KField E)ˣ →* (ZMod p)ˣ := by
  let v := primeOfRoot E r hr hD
  let ev := evMod E r hr hD
  let π : KField E := Classical.choose (v.valuation_exists_uniformizer (KField E))
  have hπ_val : v.valuation (KField E) π = WithZero.exp (-1 : ℤ) :=
    Classical.choose_spec (v.valuation_exists_uniformizer (KField E))
  have hπ_ne : π ≠ 0 := (Valuation.ne_zero_iff _).mp (by rw [hπ_val]; exact WithZero.coe_ne_zero)
  have hw_val : ∀ u : (KField E)ˣ,
      v.valuation (KField E) ((u : KField E) * π ^ (-(ordVal E v u))) = 1 := by
    intro u
    rw [map_mul, map_zpow₀, valuation_eq_exp_neg_ordVal, hπ_val, ← WithZero.exp_zsmul]
    rw [← WithZero.exp_add]
    have hexp : -(ordVal E v u) + (-(ordVal E v u)) • (-1 : ℤ) = 0 := by
      simp only [smul_eq_mul]; ring
    rw [hexp, WithZero.exp_zero]
  have hrep : ∀ u : (KField E)ˣ,
      ∃ a b : 𝓞 (KField E), a ∉ v.asIdeal ∧ b ∉ v.asIdeal ∧
        ((u : KField E) * π ^ (-(ordVal E v u))) * (b : KField E) = (a : KField E) :=
    fun u => exists_coprime_rep_of_val_eq_one E v (hw_val u)
  have hev_eq : ∀ {w : KField E} {a₁ b₁ a₂ b₂ : 𝓞 (KField E)},
      b₁ ∉ v.asIdeal → b₂ ∉ v.asIdeal →
      w * (b₁ : KField E) = (a₁ : KField E) → w * (b₂ : KField E) = (a₂ : KField E) →
      ev a₁ / ev b₁ = ev a₂ / ev b₂ := by
    intro w a₁ b₁ a₂ b₂ hb₁ hb₂ h₁ h₂
    have heqK : ((a₁ * b₂ : 𝓞 (KField E)) : KField E) = ((a₂ * b₁ : 𝓞 (KField E)) : KField E) := by
      change algebraMap (𝓞 (KField E)) (KField E) (a₁ * b₂) =
        algebraMap (𝓞 (KField E)) (KField E) (a₂ * b₁)
      rw [map_mul, map_mul]
      change (a₁ : KField E) * (b₂ : KField E) = (a₂ : KField E) * (b₁ : KField E)
      rw [← h₁, ← h₂]
      ring
    have heqO : a₁ * b₂ = a₂ * b₁ := IsFractionRing.injective (𝓞 (KField E)) (KField E) heqK
    have heqZ : ev a₁ * ev b₂ = ev a₂ * ev b₁ := by
      rw [← map_mul, ← map_mul, heqO]
    have hb₁' : ev b₁ ≠ 0 := hb₁
    have hb₂' : ev b₂ ≠ 0 := hb₂
    rw [div_eq_div_iff hb₁' hb₂']
    exact heqZ
  refine
    { toFun := fun u =>
        let a := (hrep u).choose
        let b := (hrep u).choose_spec.choose
        have ha : ev a ≠ 0 := (hrep u).choose_spec.choose_spec.1
        have hb : ev b ≠ 0 := (hrep u).choose_spec.choose_spec.2.1
        Units.mk0 (ev a / ev b) (div_ne_zero ha hb)
      map_one' := by
        ext
        simp only [Units.val_mk0, Units.val_one]
        have h1 := (hrep 1).choose_spec.choose_spec
        have h1_rep : ((1 : (KField E)ˣ) * π ^ (-(ordVal E v 1))) * (1 : 𝓞 (KField E)) =
            ((1 : 𝓞 (KField E)) : KField E) := by
          simp [ordVal_one]
        have hnot1 : (1 : 𝓞 (KField E)) ∉ v.asIdeal := by
          intro hm
          have h0 : ev 1 = 0 := hm
          rw [map_one] at h0
          exact one_ne_zero h0
        have heq := hev_eq h1.2.1 hnot1 h1.2.2 h1_rep
        simpa [map_one] using heq
      map_mul' := fun u₁ u₂ => by
        ext
        simp only [Units.val_mk0, Units.val_mul]
        set a₁ := (hrep u₁).choose
        set b₁ := (hrep u₁).choose_spec.choose
        set a₂ := (hrep u₂).choose
        set b₂ := (hrep u₂).choose_spec.choose
        set a₁₂ := (hrep (u₁ * u₂)).choose
        set b₁₂ := (hrep (u₁ * u₂)).choose_spec.choose
        have h1 := (hrep u₁).choose_spec.choose_spec
        have h2 := (hrep u₂).choose_spec.choose_spec
        have h12 := (hrep (u₁ * u₂)).choose_spec.choose_spec
        have hb_prod : b₁ * b₂ ∉ v.asIdeal := fun hm =>
          (v.isPrime.mem_or_mem hm).elim h1.2.1 h2.2.1
        have hprod_rep : (((u₁ * u₂ : (KField E)ˣ) : KField E) * π ^ (-(ordVal E v (u₁ * u₂)))) *
            ((b₁ * b₂ : 𝓞 (KField E)) : KField E) = ((a₁ * a₂ : 𝓞 (KField E)) : KField E) := by
          rw [Units.val_mul, ordVal_mul, neg_add, zpow_add₀ hπ_ne]
          have hcb : ((b₁ * b₂ : 𝓞 (KField E)) : KField E) = (b₁ : KField E) * (b₂ : KField E) :=
            map_mul (algebraMap (𝓞 (KField E)) (KField E)) b₁ b₂
          have hca : ((a₁ * a₂ : 𝓞 (KField E)) : KField E) = (a₁ : KField E) * (a₂ : KField E) :=
            map_mul (algebraMap (𝓞 (KField E)) (KField E)) a₁ a₂
          rw [hcb, hca]
          calc ((u₁ : KField E) * (u₂ : KField E)) *
                (π ^ (-ordVal E v u₁) * π ^ (-ordVal E v u₂)) *
                ((b₁ : KField E) * (b₂ : KField E))
              = ((u₁ : KField E) * π ^ (-ordVal E v u₁) * (b₁ : KField E)) *
                ((u₂ : KField E) * π ^ (-ordVal E v u₂) * (b₂ : KField E)) := by ring
            _ = (a₁ : KField E) * (a₂ : KField E) := by rw [h1.2.2, h2.2.2]
        have heq := hev_eq h12.2.1 hb_prod h12.2.2 hprod_rep
        rw [heq, map_mul, map_mul, mul_div_mul_comm] }

lemma localResHom_of_int {p : ℕ} [Fact p.Prime] (r : ZMod p)
    (hr : r ^ 3 + (E.A : ZMod p) * r + (E.B : ZMod p) = 0)
    (hD : (discInt E : ZMod p) ≠ 0)
    {a : 𝓞 (KField E)} (ha : evMod E r hr hD a ≠ 0) :
    ((localResHom E r hr hD (Units.mk0 (a : KField E) (by
      intro h0
      have ha0 : a = 0 := IsFractionRing.injective (𝓞 (KField E)) (KField E) (by simpa using h0)
      exact ha (by rw [ha0, map_zero]))) : (ZMod p)ˣ) : ZMod p) = evMod E r hr hD a := by
  let v := primeOfRoot E r hr hD
  let ev := evMod E r hr hD
  have ha_not : a ∉ v.asIdeal := ha
  have ha0 : a ≠ 0 := fun h0 => ha (by rw [h0, map_zero])
  have hord0 : ordVal E v (Units.mk0 (a : KField E) (by exact_mod_cast ha0)) = 0 :=
    ordVal_eq_zero_of_notMem E v ha_not
  dsimp only [localResHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
  generalize_proofs _ _ pf_pi pf_a0 pf_ex pf_b _
  set a' := pf_ex.choose
  set b' := pf_b.choose
  have hspec := pf_b.choose_spec
  have heqK : ((a' : 𝓞 (KField E)) : KField E) = ((a * b' : 𝓞 (KField E)) : KField E) := by
    have h1 : (a : KField E) * Classical.choose pf_pi ^
        (-ordVal E v (Units.mk0 (a : KField E) pf_a0)) * (b' : KField E) = (a' : KField E) :=
      hspec.2.2
    have hpow1 : Classical.choose pf_pi ^ (-ordVal E v (Units.mk0 (a : KField E) pf_a0)) = 1 := by
      have hord0' : ordVal E v (Units.mk0 (a : KField E) pf_a0) = 0 := hord0
      rw [hord0', neg_zero, zpow_zero]
    rw [hpow1, mul_one] at h1
    change (a' : KField E) = algebraMap (𝓞 (KField E)) (KField E) (a * b')
    rw [map_mul]
    exact h1.symm
  have heqO : a' = a * b' := IsFractionRing.injective (𝓞 (KField E)) (KField E) heqK
  have heqZ : ev a' = ev a * ev b' := by rw [heqO, map_mul]
  have hb' : ev b' ≠ 0 := hspec.2.1
  rw [Units.val_mk0]
  change ev a' / ev b' = ev a
  rw [heqZ, mul_div_cancel_right₀ _ hb']

/-- The mod-p 2-descent group homomorphism `E(Q) ->+ ZMod 2` attached to a root `r` of
`X^3 + A X + B mod p` (with `p` odd prime, `p ∤ discInt E`). -/
noncomputable def mod2Descent {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (r : ZMod p)
    (hr : r ^ 3 + (E.A : ZMod p) * r + (E.B : ZMod p) = 0)
    (hD : (discInt E : ZMod p) ≠ 0) :
    E.toWeierstrass.Point →+ ZMod 2 := by
  let χraw : (KField E)ˣ →* Multiplicative (ZMod 2) :=
    (quadChar p hp2).comp (localResHom E r hr hD)
  let χquot : ((KField E)ˣ ⧸ sqSubgroup (KField E)) →* Multiplicative (ZMod 2) :=
    QuotientGroup.lift (sqSubgroup (KField E)) χraw (by
      rintro _ ⟨w, rfl⟩
      rw [MonoidHom.mem_ker, powMonoidHom_apply]
      change quadChar p hp2 (localResHom E r hr hD (w ^ 2)) = 1
      rw [map_pow]
      exact quadChar_sq p hp2 _)
  exact
    { toFun := fun P => Multiplicative.toAdd (χquot (Additive.toMul (phi E P)))
      map_zero' := by
        change Multiplicative.toAdd (χquot 1) = 0
        rw [map_one]; rfl
      map_add' := fun P Q => by
        rw [map_add]
        change Multiplicative.toAdd (χquot (Additive.toMul (phi E P) * Additive.toMul (phi E Q))) =
          Multiplicative.toAdd (χquot (Additive.toMul (phi E P))) +
          Multiplicative.toAdd (χquot (Additive.toMul (phi E Q)))
        rw [map_mul]; rfl }

lemma mod2Descent_int_point {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (r : ZMod p)
    (hr : r ^ 3 + (E.A : ZMod p) * r + (E.B : ZMod p) = 0)
    (hD : (discInt E : ZMod p) ≠ 0)
    {X Y : ℤ} (hns : E.toWeierstrass.Nonsingular (X : ℚ) (Y : ℚ))
    (hXr : (X : ZMod p) - r ≠ 0) :
    mod2Descent E hp2 r hr hD (.some (X : ℚ) (Y : ℚ) hns) =
      if ((X : ZMod p) - r) ^ ((p - 1) / 2) = 1 then 0 else 1 := by
  let a : 𝓞 (KField E) := (X : 𝓞 (KField E)) - thetaInt E
  have hev_a : evMod E r hr hD a = (X : ZMod p) - r := by
    simp only [a, map_sub, map_intCast, evMod_thetaInt]
  have ha_ne : evMod E r hr hD a ≠ 0 := by rwa [hev_a]
  have ha_coe : (a : KField E) = ((X : ℚ) : KField E) - theta E := by
    change algebraMap (𝓞 (KField E)) (KField E) ((X : 𝓞 (KField E)) - thetaInt E) = _
    rw [map_sub, map_intCast, Rat.cast_intCast]
    rfl
  have hres : ((localResHom E r hr hD
      (Units.mk0 (((X : ℚ) : KField E) - theta E) (x_sub_theta_ne_zero E (X : ℚ))) : (ZMod p)ˣ) :
      ZMod p) = (X : ZMod p) - r := by
    have hu_eq : Units.mk0 (((X : ℚ) : KField E) - theta E) (x_sub_theta_ne_zero E (X : ℚ)) =
        Units.mk0 (a : KField E) (by rw [ha_coe]; exact x_sub_theta_ne_zero E (X : ℚ)) := by
      ext; exact ha_coe.symm
    rw [hu_eq, localResHom_of_int E r hr hD ha_ne, hev_a]
  change Multiplicative.toAdd (quadChar p hp2
    (localResHom E r hr hD
      (Units.mk0 (((X : ℚ) : KField E) - theta E) (x_sub_theta_ne_zero E (X : ℚ))))) = _
  change Multiplicative.toAdd (if ((localResHom E r hr hD _ : (ZMod p)ˣ) : ZMod p) ^
      ((p - 1) / 2) = 1 then Multiplicative.ofAdd (0 : ZMod 2)
    else Multiplicative.ofAdd (1 : ZMod 2)) = _
  rw [hres]
  split_ifs <;> rfl

end ModPDescent


/- Section 5: Explicit rank >= 32 elliptic curve (Elkies-Klagsbrun-Li, Oct 2026) -/

section ConcreteCurve32

def A32 : ℤ := -37096611972852999238488605234523963178103092609105165894413531630061639275
def B32 : ℤ := 76358987054659736642898417989682546776692102018928001307426168848663338020996943087257548997707433748641083750
def uBez32 : ℤ := -252161362653740663265506951048546278112042926204586689602863930255462074964292287657020956456897911695827
def vBez32 : ℤ := -122504666257759682362247776511716443273648272802122778792382427643937

lemma bezout32 : uBez32 * A32 + vBez32 * B32 = 81675 := by decide

lemma delta32_ne_zero : 4 * A32 ^ 3 + 27 * B32 ^ 2 ≠ 0 := by
  intro h
  have hmod : (4 * (A32 % 7) ^ 3 + 27 * (B32 % 7) ^ 2) % 7 ≠ 0 := by decide
  apply hmod
  have hz : ((4 * A32 ^ 3 + 27 * B32 ^ 2 : ℤ) : ZMod 7) = 0 := by rw [h]; simp
  have hz' : ((4 * (A32 % 7) ^ 3 + 27 * (B32 % 7) ^ 2 : ℤ) : ZMod 7) = 0 := by
    have hA : ((A32 % 7 : ℤ) : ZMod 7) = (A32 : ZMod 7) := by
      rw [ZMod.intCast_eq_intCast_iff]; exact Int.mod_modEq A32 7
    have hB : ((B32 % 7 : ℤ) : ZMod 7) = (B32 : ZMod 7) := by
      rw [ZMod.intCast_eq_intCast_iff]; exact Int.mod_modEq B32 7
    push_cast at hz ⊢
    rw [hA, hB]
    exact hz
  have hdvd : (7 : ℤ) ∣ 4 * (A32 % 7) ^ 3 + 27 * (B32 % 7) ^ 2 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hz'
  exact Int.emod_eq_zero_of_dvd hdvd

def E32 : RatEllipticCurve where
  A := A32
  B := B32
  reduced p hp := by
    rintro ⟨hA, hB⟩
    have hB4 : (p ^ 4 : ℤ) ∣ B32 := dvd_trans ⟨(p ^ 2 : ℤ), by ring⟩ hB
    have h81675 : (p ^ 4 : ℤ) ∣ 81675 := by
      rw [← bezout32]
      exact dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hB4 _)
    have hnat : p ^ 4 ∣ 81675 := by exact_mod_cast h81675
    have hle : p ^ 4 ≤ 81675 := Nat.le_of_dvd (by norm_num) hnat
    have hp17 : p < 17 := by
      by_contra hge
      push Not at hge
      have hpow : 17 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hge 4
      omega
    have hnone : ∀ q : Fin 17, q.1.Prime → ¬(q.1 ^ 4 ∣ 81675) := by decide
    exact hnone ⟨p, hp17⟩ hp hnat
  Δ_ne_zero := delta32_ne_zero

instance E32_irreducible : Fact (Irreducible (cubicRat E32.A E32.B)) := by
  refine ⟨irreducible_cubicRat_of_mod (p := 7) ?_⟩
  have hA7 : (E32.A : ZMod 7) = ((A32 % 7 : ℤ) : ZMod 7) := by
    change (A32 : ZMod 7) = _
    rw [ZMod.intCast_eq_intCast_iff]; exact (Int.mod_modEq A32 7).symm
  have hB7 : (E32.B : ZMod 7) = ((B32 % 7 : ℤ) : ZMod 7) := by
    change (B32 : ZMod 7) = _
    rw [ZMod.intCast_eq_intCast_iff]; exact (Int.mod_modEq B32 7).symm
  have hA7v : A32 % 7 = 0 := by decide
  have hB7v : B32 % 7 = 3 := by decide
  rw [hA7, hB7, hA7v, hB7v]
  decide

def ptsXArr : Array ℤ := #[
  -622263097714291135209933379892833605,
  2455746536128168486328837018894343075,
  -5549377822717393480225754196740331125,
  -546232022600667017181436613439276405,
  2301400730129659888083144580948021131,
  -6333129234603861379811561221367543925,
  -3360592825273734906303596783859437301,
  20655148475247921258694139057891915595,
  6480250300000731204567851252444376555,
  5771570270876880554349983733212416395,
  6767959237990840641331252882052020875,
  2398212457227366368751520548198494475,
  184264473050407273617365108886060330,
  -5192729874693662299782463793465570445,
  4576606625462341892481126606726852555,
  4618697628016892888072903056926383931,
  2111571390729290589237456110905670955,
  9528065596868348121741543819650414475,
  1759533783681386294053250870681305419,
  -1683053601185156140174299846818973045,
  2275644806531114474411111899424243595,
  5398746489590382949417710465521548875,
  -6582766833477261960481808085392916405,
  982067153040806002421293186313159595,
  5495272624295561455301641970816484555,
  -5594832279849870607932815722472605389,
  -4914409510067381052735873532315360821,
  -805709001373712663214213204712067301,
  2194878514321320716433406030513214475,
  274765918366395770571037637441430411,
  837285163810136215935333133055359755,
  -5452922540273510923043344000962160245
]

def ptsYArr : Array ℤ := #[
  9960014678378768625880405456993269778666431947647086000,
  262601134819836647108208695337740555745233312910449400,
  10551100190831044652683709726616383362822070762708268800,
  9821372893393321747985142388956630499720896070883097600,
  1781589263274490725307959718239164434275076580470543104,
  7568629129283524293485682501338088761320630322402630400,
  12769982665188721613236439793356314708367668868582141568,
  90124000705242266912246294350876133915456796795326865600,
  10396777385226343299018544354647762697719303335722255200,
  7383102094765584186494418182802477533310710822187936000,
  11631803162378187577381744557859225486101545999829580800,
  1089295351058162688670629378481159445438119921621488000,
  8338444447386695929576413263026581370361527353579096600,
  11356610441124584963683677467725792054220429358371926200,
  1562342711903548780864753304696058918525109048841092800,
  1883801950645964625608278722720649201340633129511234096,
  2727962081874882542034508261340794078605157724522498400,
  24246572253201716587100246900648369070836375676397344000,
  4066164005650406106028036100796270936844224189893604672,
  11577004748704647613262213883416424733974408702007065600,
  1929983477152142141706323069165248275851903361919622400,
  5782573108296282691553250799001565973375670323667851200,
  5942010523291067562121253343147443718479770476580862400,
  6393338986802800636153229920390106457187722644444378400,
  6200753995978025970111708444111027801551815118686411200,
  10429671125860234954186527040644565969321932754817768184,
  11831185802942957081567593023423538002579377278475136192,
  10282267335100460071439235763325380769436831179392151568,
  2347389931477784842959504174071788425661904627809296000,
  8135529866614633936662316317646411145274125869595894016,
  6773885148875647322208504791861126081600996720751696000,
  10793736781927057595733445813547979144906079971731040000
]

def ptsX (i : Fin 32) : ℤ := ptsXArr[i.1]'(i.2)
def ptsY (i : Fin 32) : ℤ := ptsYArr[i.1]'(i.2)

lemma pts32_eq_int : ∀ i : Fin 32, ptsY i ^ 2 = ptsX i ^ 3 + A32 * ptsX i + B32 := by
  decide

lemma pts32_ns (i : Fin 32) : E32.toWeierstrass.Nonsingular (ptsX i : ℚ) (ptsY i : ℚ) := by
  have heq : E32.toWeierstrass.Equation (ptsX i : ℚ) (ptsY i : ℚ) := by
    rw [short_equation_iff]
    change ((ptsY i : ℚ)) ^ 2 = ((ptsX i : ℚ)) ^ 3 + (A32 : ℚ) * (ptsX i : ℚ) + (B32 : ℚ)
    exact_mod_cast pts32_eq_int i
  have hy_ne : (ptsY i : ℚ) ≠ 0 := short_y_ne_zero_of_no_root E32
    (no_rat_root_of_irreducible E32) heq
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨heq, Or.inr ?_⟩
  simp only [RatEllipticCurve.toWeierstrass]
  intro h; exact hy_ne (by linarith)

def P32 (i : Fin 32) : E32.toWeierstrass.Point :=
  .some (ptsX i : ℚ) (ptsY i : ℚ) (pts32_ns i)

def pArr : Array ℕ := #[29, 61, 61, 67, 67, 71, 97, 101, 113, 127, 137, 137, 151, 151, 167, 173, 181, 181, 191, 191, 193, 197, 199, 211, 223, 239, 239, 241, 251, 263, 269, 269]
def rArr : Array ℕ := #[25, 15, 21, 5, 54, 27, 49, 49, 37, 113, 13, 42, 47, 114, 45, 107, 17, 36, 0, 2, 10, 31, 98, 32, 184, 52, 198, 204, 246, 260, 0, 131]
def pTable (j : Fin 32) : ℕ := pArr[j.1]'(j.2)
def rTable (j : Fin 32) : ℕ := rArr[j.1]'(j.2)

def M32RowMask : Array ℕ := #[
  3763298417, 808816088, 2104706649, 4272251078, 3404316291, 1548208116, 2811225754, 742866402,
  1900223607, 467219687, 3083202782, 711861601, 3826240659, 411009034, 2614440451, 3275320667,
  921591485, 1144127248, 1471764296, 503287970, 2015867168, 1781184878, 3884564734, 110785798,
  794611804, 1141750024, 1800304581, 2155596389, 2051302925, 1421096891, 1418427656, 4160374681
]

def Minv32RowMask : Array ℕ := #[
  313299455, 3982184030, 2530375487, 3680194945, 3556476081, 3025058093, 390672613, 1004359947,
  524982300, 1149186447, 1448914507, 3701402409, 310853573, 725815768, 3968197508, 1217143622,
  1180789854, 94261050, 1021125501, 3552385583, 2368673115, 2521531769, 1811715951, 3052806959,
  79815490, 4275357633, 4151338511, 2657820675, 1021321697, 2752033796, 901127404, 4081797994
]

def M32Bit (j i : Fin 32) : Bool := ((M32RowMask[j.1]'(j.2)) >>> i.1) % 2 == 1
def Minv32Bit (a j : Fin 32) : Bool := ((Minv32RowMask[a.1]'(a.2)) >>> j.1) % 2 == 1
def M32 (j i : Fin 32) : ZMod 2 := if M32Bit j i then 1 else 0
def Minv32 (a j : Fin 32) : ZMod 2 := if Minv32Bit a j then 1 else 0

def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | k + 1, b, e, m =>
      if e = 0 then 1 % m
      else
        let half := modPowAux k ((b * b) % m) (e / 2) m
        if e % 2 = 1 then ((b % m) * half) % m else half

lemma modPowAux_cast (k b e m : ℕ) (he : e < 2 ^ k) :
    ((modPowAux k b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  induction k generalizing b e with
  | zero =>
    have he0 : e = 0 := by omega
    simp [modPowAux, he0]
  | succ k ih =>
    simp only [modPowAux]
    by_cases he0 : e = 0
    · simp [he0]
    · simp only [he0, ↓reduceIte]
      have hhalf_lt : e / 2 < 2 ^ k := by
        rw [pow_succ'] at he; omega
      have hih := ih ((b * b) % m) (e / 2) hhalf_lt
      have hbb : (((b * b) % m : ℕ) : ZMod m) = (b : ZMod m) ^ 2 := by
        rw [ZMod.natCast_mod, Nat.cast_mul, sq]
      rw [hbb, ← pow_mul] at hih
      split_ifs with hodd
      · rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, hih, ← pow_succ']
        congr 1; omega
      · rw [hih]
        congr 1; omega

def isPrimeUpTo20 (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 400) && (List.range 20).all (fun d => d < 2 || d * d > n || n % d != 0)

lemma prime_of_isPrimeUpTo20 {n : ℕ} (h : isPrimeUpTo20 n = true) : n.Prime := by
  simp only [isPrimeUpTo20, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨h2, h400⟩, hall⟩
  by_contra hnot
  have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  have hmin_le : n.minFac * n.minFac ≤ n := by simpa [sq] using hmin_sq
  have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmin_lt : n.minFac < 20 := by nlinarith
  have htest := hall n.minFac hmin_lt
  have hdvd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  rcases htest with (h1 | h1) | h1 <;> omega

lemma pTable_prime_bool : ∀ j : Fin 32, isPrimeUpTo20 (pTable j) = true := by decide

lemma pTable_prime (j : Fin 32) : (pTable j).Prime :=
  prime_of_isPrimeUpTo20 (pTable_prime_bool j)
lemma pTable_ne_two : ∀ j : Fin 32, pTable j ≠ 2 := by decide
lemma pTable_lt : ∀ j : Fin 32, (pTable j - 1) / 2 < 2 ^ 10 := by decide

lemma rTable_root_mod : ∀ j : Fin 32,
    ((rTable j : ℤ) ^ 3 + (A32 % (pTable j : ℤ)) * (rTable j : ℤ) +
      (B32 % (pTable j : ℤ))) % (pTable j : ℤ) = 0 := by decide

lemma disc_mod_ne_zero : ∀ j : Fin 32,
    (-(4 * (A32 % (pTable j : ℤ)) ^ 3 + 27 * (B32 % (pTable j : ℤ)) ^ 2)) %
      (pTable j : ℤ) ≠ 0 := by decide

lemma diff_mod_ne_zero : ∀ j i : Fin 32,
    ((ptsX i % (pTable j : ℤ) - (rTable j : ℤ)) % (pTable j : ℤ)) ≠ 0 := by decide

lemma legendre_cert : ∀ j i : Fin 32,
    modPowAux 10 (((ptsX i % (pTable j : ℤ) - (rTable j : ℤ)) % (pTable j : ℤ)).toNat)
      ((pTable j - 1) / 2) (pTable j) = if M32Bit j i then pTable j - 1 else 1 := by
  decide

lemma matrix_inv_cert : ∀ a b : Fin 32,
    ((Finset.univ.filter fun j : Fin 32 => Minv32Bit a j && M32Bit j b).card % 2 =
      if a = b then 1 else 0) := by decide

lemma matrix_inv_zmod2 (a b : Fin 32) :
    (∑ j : Fin 32, Minv32 a j * M32 j b) = if a = b then 1 else 0 := by
  have hsum : (∑ j : Fin 32, Minv32 a j * M32 j b) =
      (((Finset.univ.filter fun j : Fin 32 => Minv32Bit a j && M32Bit j b).card : ℕ) : ZMod 2) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Minv32, M32]
    cases Minv32Bit a j <;> cases M32Bit j b <;> simp
  rw [hsum, ← ZMod.natCast_mod, matrix_inv_cert a b]
  split_ifs <;> simp

lemma mod2Descent_P32 (j : Fin 32) :
    ∃ f : E32.toWeierstrass.Point →+ ZMod 2, ∀ i : Fin 32, f (P32 i) = M32 j i := by
  have : Fact (pTable j).Prime := ⟨pTable_prime j⟩
  have hp2 : pTable j ≠ 2 := pTable_ne_two j
  have hp_pos : (0 : ℤ) < (pTable j : ℤ) := by exact_mod_cast (pTable_prime j).pos
  have hr : (rTable j : ZMod (pTable j)) ^ 3 + (E32.A : ZMod (pTable j)) *
      (rTable j : ZMod (pTable j)) + (E32.B : ZMod (pTable j)) = 0 := by
    have h0 := rTable_root_mod j
    have hdvd : (pTable j : ℤ) ∣
        (rTable j : ℤ) ^ 3 + (A32 % (pTable j : ℤ)) * (rTable j : ℤ) + (B32 % (pTable j : ℤ)) :=
      Int.dvd_of_emod_eq_zero h0
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (pTable j)).mpr hdvd
    push_cast at hz
    exact hz
  have hD : (discInt E32 : ZMod (pTable j)) ≠ 0 := by
    intro h0
    apply disc_mod_ne_zero j
    have hz' : ((-(4 * (A32 % (pTable j : ℤ)) ^ 3 + 27 * (B32 % (pTable j : ℤ)) ^ 2) : ℤ) :
        ZMod (pTable j)) = 0 := by
      push_cast
      simpa [discInt, E32] using h0
    exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ (pTable j)).mp hz')
  refine ⟨mod2Descent E32 hp2 (rTable j : ZMod (pTable j)) hr hD, fun i => ?_⟩
  set dZ : ℤ := (ptsX i % (pTable j : ℤ) - (rTable j : ℤ)) % (pTable j : ℤ)
  have hdZ_nn : 0 ≤ dZ := Int.emod_nonneg _ hp_pos.ne'
  have hdZ_cast : ((dZ.toNat : ℕ) : ZMod (pTable j)) = (ptsX i : ZMod (pTable j)) - (rTable j : ZMod (pTable j)) := by
    have h1 : (dZ.toNat : ℤ) = dZ := Int.toNat_of_nonneg hdZ_nn
    have h2 : ((dZ.toNat : ℕ) : ZMod (pTable j)) = (dZ : ZMod (pTable j)) := by
      rw [← Int.cast_natCast, h1]
    rw [h2]
    have h3 : (dZ : ZMod (pTable j)) =
        ((ptsX i % (pTable j : ℤ) - (rTable j : ℤ) : ℤ) : ZMod (pTable j)) := by
      rw [ZMod.intCast_eq_intCast_iff]; exact Int.mod_modEq _ (pTable j)
    rw [h3]; push_cast; rfl
  have hXr : (ptsX i : ZMod (pTable j)) - (rTable j : ZMod (pTable j)) ≠ 0 := by
    intro h0
    apply diff_mod_ne_zero j i
    have h1 : (dZ : ZMod (pTable j)) = 0 := by
      have h2 : (dZ.toNat : ℤ) = dZ := Int.toNat_of_nonneg hdZ_nn
      rw [← h2, Int.cast_natCast, hdZ_cast]; exact h0
    have hdvd : (pTable j : ℤ) ∣ dZ := (ZMod.intCast_zmod_eq_zero_iff_dvd dZ (pTable j)).mp h1
    have hlt : dZ < (pTable j : ℤ) := Int.emod_lt_of_pos _ hp_pos
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k = 0 := by nlinarith
    change dZ = 0
    rw [hk, hk0, mul_zero]
  rw [P32, mod2Descent_int_point E32 hp2 (rTable j : ZMod (pTable j)) hr hD (pts32_ns i) hXr]
  have hpow : ((ptsX i : ZMod (pTable j)) - (rTable j : ZMod (pTable j))) ^ ((pTable j - 1) / 2) =
      ((if M32Bit j i then pTable j - 1 else 1 : ℕ) : ZMod (pTable j)) := by
    rw [← hdZ_cast, ← modPowAux_cast 10 dZ.toNat ((pTable j - 1) / 2) (pTable j) (pTable_lt j)]
    congr 1
    exact legendre_cert j i
  rw [hpow]
  simp only [M32]
  cases hbit : M32Bit j i
  · simp
  · simp only [↓reduceIte]
    have hne1 : ((pTable j - 1 : ℕ) : ZMod (pTable j)) ≠ 1 := by
      intro h1
      have hge : 1 ≤ pTable j := (pTable_prime j).one_le
      have hpm : ((pTable j - 1 : ℕ) : ZMod (pTable j)) = -1 := by
        rw [Nat.cast_sub hge, ZMod.natCast_self, Nat.cast_one, zero_sub]
      rw [hpm] at h1
      have h2 : (2 : ZMod (pTable j)) = 0 := by linear_combination -h1
      have hdvd : pTable j ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (pTable j)).mp (by simpa using h2)
      have hle2 : pTable j ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      have hge2 : 2 ≤ pTable j := (pTable_prime j).two_le
      omega
    rw [if_neg hne1]

lemma P32_linearIndependent : LinearIndependent ℤ P32 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  suffices ∀ N : ℕ, ∀ c : Fin 32 → ℤ, (∑ i : Fin 32, (c i).natAbs) ≤ N →
      (∑ i : Fin 32, c i • P32 i) = 0 → ∀ i : Fin 32, c i = 0 from
    this (∑ i : Fin 32, (c i).natAbs) c le_rfl hc
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro c hN hsum
    by_cases hall0 : ∀ i : Fin 32, c i = 0
    · exact hall0
    · push Not at hall0
      obtain ⟨i₀, hi₀⟩ := hall0
      have hrow : ∀ j : Fin 32, (∑ i : Fin 32, (c i : ZMod 2) * M32 j i) = 0 := by
        intro j
        obtain ⟨f, hf⟩ := mod2Descent_P32 j
        have hf0 := congr_arg f hsum
        rw [map_zero, map_sum] at hf0
        have hterm : ∀ i : Fin 32, f (c i • P32 i) = (c i : ZMod 2) * M32 j i := by
          intro i
          rw [map_zsmul, hf i, zsmul_eq_mul]
        simpa only [hterm] using hf0
      have heven : ∀ a : Fin 32, 2 ∣ c a := by
        intro a
        have hca : (c a : ZMod 2) = 0 := by
          have hcomb : (∑ j : Fin 32, Minv32 a j * (∑ i : Fin 32, (c i : ZMod 2) * M32 j i)) = 0 := by
            simp only [hrow, mul_zero, Finset.sum_const_zero]
          have hswap : (∑ j : Fin 32, Minv32 a j * (∑ i : Fin 32, (c i : ZMod 2) * M32 j i)) =
              ∑ i : Fin 32, (c i : ZMod 2) * (∑ j : Fin 32, Minv32 a j * M32 j i) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [hswap] at hcomb
          simp_rw [matrix_inv_zmod2] at hcomb
          simpa using hcomb
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c a) 2).mp hca
      let c' : Fin 32 → ℤ := fun i => c i / 2
      have hc_eq : ∀ i : Fin 32, c i = 2 * c' i := fun i => by
        obtain ⟨k, hk⟩ := heven i
        simp only [c', hk, Int.mul_ediv_cancel_left k (by norm_num : (2 : ℤ) ≠ 0)]
      have hsum2 : (2 : ℤ) • (∑ i : Fin 32, c' i • P32 i) = 0 := by
        rw [Finset.smul_sum]
        convert hsum using 2 with i _
        rw [← mul_smul, ← hc_eq i]
      have hsum' : (∑ i : Fin 32, c' i • P32 i) = 0 :=
        short_no_two_torsion E32 (no_rat_root_of_irreducible E32) _ hsum2
      have hlt : (∑ i : Fin 32, (c' i).natAbs) < ∑ i : Fin 32, (c i).natAbs := by
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
        · have h1 := hc_eq i; omega
        · have h1 := hc_eq i₀; omega
      have hc'0 := ih (∑ i : Fin 32, (c' i).natAbs) (lt_of_lt_of_le hlt hN) c' le_rfl hsum'
      intro i
      rw [hc_eq i, hc'0 i, mul_zero]

theorem rank_E32_ge_32 : 32 ≤ E32.rank := by
  have : Module.Finite ℤ E32.toWeierstrass.Point := mordell_weil_of_irreducible E32
  simpa only [RatEllipticCurve.rank, Fintype.card_fin] using
    P32_linearIndependent.fintype_card_le_finrank

end ConcreteCurve32

end EC32Proof

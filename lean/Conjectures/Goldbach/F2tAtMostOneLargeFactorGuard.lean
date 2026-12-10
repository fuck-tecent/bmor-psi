import Mathlib

namespace Conjectures.Goldbach

-- Wave 148-A: proof file for the Wave 147-A findings C, D, E and F of the fixed
-- q=2 unconditional arbitrary-shift k-point Chowla brief over F_2[T]
-- (route f2t-full-kpoint-chowla, desk goldbach).
--
-- Six declarations, each fully proved: no proof holes and no custom
-- assumptions.  The independent assumption audit is recorded in the wave
-- report; this file is kept free of diagnostic commands so that it passes the
-- platform preflight.
--
-- Compile with the read-only Mathlib path of the shared project.


-- Wave 148-A task 1, the counterexample certificate for Finding C.
--
-- Section 2.3 of the brief uses the exact annihilator-dimension formula
--
--   dim( V_t^perp  cap  g . F_2[T]/(W) ) = max(0, deg W - t - deg g)
--
-- for the subgroup Fourier completion on the final modulus W.  That formula
-- is valid only when the trace pairing on F_2[T]/(W) is nondegenerate, that
-- is, only when W is squarefree.  The greedy bin-packing step of section 2.3
-- selects W as an arbitrary composite modulus, so the formula can fail.
--
-- The smallest failure is W = T^2, which is modelled here by the four-element
-- algebra F_2[T]/(T^2) written as pairs (a,b) standing for a + b*T with
-- multiplication (a,b)(c,d) = (ac, ad + bc).  Left multiplication by (a,b) on
-- the basis {1, T} has matrix [[a, 0], [b, a]], so its trace is a + a, which
-- vanishes in characteristic two.  Hence the trace form B(x,y) = Tr(xy) is
-- identically zero and the annihilator of the one-dimensional subspace
-- V_1 = {(a,0)} is the whole algebra: 2^2 elements, dimension 2.  The brief's
-- formula predicts max(0, 2 - 1 - 0) = 1, that is 2^1 = 2 elements.  The last
-- two conjuncts record the predicted value and the strict inequality between
-- the true and the predicted cardinalities.
--
-- The proof is a finite computation over the four-element algebra.

theorem F2tSquarefreeTraceDegeneracy :
    (∀ a : ZMod 2, a + a = 0) ∧
    (∀ x y : ZMod 2 × ZMod 2, x.1 * y.1 + x.1 * y.1 = 0) ∧
    (Finset.univ.filter (fun x : ZMod 2 × ZMod 2 =>
        ∀ y ∈ Finset.univ.filter (fun y : ZMod 2 × ZMod 2 => y.2 = 0),
          x.1 * y.1 + x.1 * y.1 = 0)).card = 2 ^ 2 ∧
    2 ^ (2 - 1 - 0) = 2 ^ 1 ∧ 2 ^ 2 ≠ 2 ^ (2 - 1 - 0) := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · decide
  · decide
  · decide

-- Wave 148-A task 2, the mathematical repair of Finding C.
--
-- The fix required in the long version is that the greedy bin-packing step
-- must produce a squarefree modulus W = P_1 * ... * P_r, with pairwise
-- coprime factors, so that the completion can be carried out on the factors
-- separately and recombined.  The algebraic content of that recombination is
-- the Chinese remainder divisibility test: for coprime factors, divisibility
-- by the product is equivalent to divisibility by every factor, and the degree
-- of the product is the sum of the degrees.  This is exactly what the
-- annihilator-dimension count of section 2.3 needs, because it splits the
-- algebra F_2[T]/(W) as the product of the field quotients F_2[T]/(P_i).
--
-- The third conjunct is the certificate that the coprimality hypothesis is
-- not decorative: for a repeated factor the equivalence fails already for the
-- polynomial p itself, since p divides p but p * p does not divide p.  This is
-- the same obstruction that makes the trace pairing on F_2[T]/(P^2)
-- degenerate, and it is removed exactly by taking W squarefree.

theorem F2tSquarefreeCrtAnnihilatorRepair :
    (∀ (p₁ p₂ f : Polynomial (ZMod 2)), IsCoprime p₁ p₂ →
      (p₁ * p₂ ∣ f ↔ p₁ ∣ f ∧ p₂ ∣ f)) ∧
    (∀ (p₁ p₂ : Polynomial (ZMod 2)), IsCoprime p₁ p₂ → p₁ ≠ 0 → p₂ ≠ 0 →
      (p₁ * p₂).natDegree = p₁.natDegree + p₂.natDegree) ∧
    (∃ (p f : Polynomial (ZMod 2)), p ≠ 0 ∧ p ∣ f ∧ ¬ (p * p ∣ f)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p₁ p₂ f hcop
    refine ⟨fun h => ⟨(dvd_mul_right p₁ p₂).trans h, (dvd_mul_left p₂ p₁).trans h⟩,
      fun h => hcop.mul_dvd h.1 h.2⟩
  · intro p₁ p₂ _hcop hp₁ hp₂
    exact Polynomial.natDegree_mul hp₁ hp₂
  · refine ⟨Polynomial.X, Polynomial.X, Polynomial.X_ne_zero, dvd_rfl, ?_⟩
    intro hdvd
    have hle : (Polynomial.X * Polynomial.X).natDegree ≤ (Polynomial.X : Polynomial (ZMod 2)).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero Polynomial.X_ne_zero,
        Polynomial.natDegree_X] at hle
    omega

-- Wave 148-A task 3, the written proof that the constant 4r - 1 of Finding D
-- is correct.
--
-- Section 2.3 claims that the remaining small factors fit into at most
-- R <= 4r - 1 coprime buckets.  The volume count alone does not give this:
-- under D_v < 2c the volume only yields ceil(total / c) <= 2r bins' worth of
-- volume, and bin packing is not perfect.
--
-- The claim is nevertheless true, and the proof is elementary.  First-fit
-- decreasing never leaves two mergeable bins, so if it uses B bins then every
-- two bins together exceed the capacity c, and therefore total > c * (B / 2).
-- The first conjunct is the volume step: from D_v + 1 <= 2c and
-- total <= r * D_v one gets total <= 2 * r * c.  The second conjunct is the
-- ceiling form of the same estimate, ceil(total / c) <= 2r.  The third
-- conjunct is the packing step: c * (B / 2) < total forces
-- B <= 2 * ceil(total / c) - 1.  The fourth conjunct assembles the three:
-- under the hypotheses of the brief, any packing with no two mergeable bins
-- uses at most 4r - 1 bins.
--
-- The route through the first-fit decreasing estimate floor(11/9 * OPT + 2/3)
-- is not used here, because the optimal count is not bounded by
-- ceil(total / c): the probe of this wave exhibits instances where the
-- optimal count is strictly larger than the volume bound.  The pairwise
-- non-mergeability argument is both correct and sufficient.

theorem F2tFfdBinPackingFourRMinusOne :
    (∀ (r c Dv total : ℕ), 1 ≤ c → Dv + 1 ≤ 2 * c → total ≤ r * Dv →
      total ≤ 2 * r * c) ∧
    (∀ (r c Dv total : ℕ), 1 ≤ c → Dv + 1 ≤ 2 * c → total ≤ r * Dv →
      (total + c - 1) / c ≤ 2 * r) ∧
    (∀ (c total B : ℕ), 1 ≤ c → c * (B / 2) < total →
      B ≤ 2 * ((total + c - 1) / c) - 1) ∧
    (∀ (r c Dv total B : ℕ), 1 ≤ r → 1 ≤ c → Dv + 1 ≤ 2 * c → total ≤ r * Dv →
      c * (B / 2) < total → B ≤ 4 * r - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r c Dv total _hc hDv htot
    have h1 : total ≤ r * (2 * c - 1) :=
      le_trans htot (Nat.mul_le_mul_left r (by omega))
    have h2 : r * (2 * c - 1) ≤ r * (2 * c) := Nat.mul_le_mul_left r (by omega)
    have h3 : r * (2 * c) = 2 * r * c := by ring
    omega
  · intro r c Dv total hc hDv htot
    have h1 : total ≤ r * (2 * c - 1) :=
      le_trans htot (Nat.mul_le_mul_left r (by omega))
    have h2 : r * (2 * c - 1) ≤ r * (2 * c) := Nat.mul_le_mul_left r (by omega)
    have h3 : r * (2 * c) = 2 * r * c := by ring
    have h4 : total ≤ 2 * r * c := by omega
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < c)]
    have h5 : c * (2 * r) = 2 * r * c := by ring
    omega
  · intro c total B hc hB
    have hdiv : c * ((total + c - 1) / c) + (total + c - 1) % c = total + c - 1 :=
      Nat.div_add_mod (total + c - 1) c
    have hmod : (total + c - 1) % c < c := Nat.mod_lt _ (by omega)
    have hceil : total ≤ c * ((total + c - 1) / c) := by omega
    have hlt : c * (B / 2) < c * ((total + c - 1) / c) := lt_of_lt_of_le hB hceil
    have hq : B / 2 < (total + c - 1) / c := Nat.lt_of_mul_lt_mul_left hlt
    omega
  · intro r c Dv total B hr hc hDv htot hB
    have h1 : total ≤ r * (2 * c - 1) :=
      le_trans htot (Nat.mul_le_mul_left r (by omega))
    have h2 : r * (2 * c - 1) ≤ r * (2 * c) := Nat.mul_le_mul_left r (by omega)
    have h3 : r * (2 * c) = 2 * r * c := by ring
    have h4 : total ≤ 2 * r * c := by omega
    have hceil : (total + c - 1) / c ≤ 2 * r := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < c)]
      have h5 : c * (2 * r) = 2 * r * c := by ring
      omega
    have hdiv : c * ((total + c - 1) / c) + (total + c - 1) % c = total + c - 1 :=
      Nat.div_add_mod (total + c - 1) c
    have hmod : (total + c - 1) % c < c := Nat.mod_lt _ (by omega)
    have hceil2 : total ≤ c * ((total + c - 1) / c) := by omega
    have hlt : c * (B / 2) < c * ((total + c - 1) / c) := lt_of_lt_of_le hB hceil2
    have hq : B / 2 < (total + c - 1) / c := Nat.lt_of_mul_lt_mul_left hlt
    omega

-- Wave 148-A task 4, the explicit good-fibre guard of Finding E.
--
-- Section 2.2 asserts that each V_1^{(a)*} contains at most one irreducible
-- factor of degree larger than the threshold t.  That assertion rests on the
-- inequality 2t > deg V, which is not automatic: the threshold t is measured
-- after subtracting the common modulus and the strip, and the strip is
-- precisely the size that can break the inequality for small d.  The
-- good-fibre definition must therefore carry the guard explicitly.
--
-- The first conjunct is the implication itself: two factors of degree
-- strictly larger than t cannot both divide a nonzero polynomial of degree
-- smaller than 2t.  The second conjunct is the sharpness certificate: the
-- guard cannot be dropped, because V = T^2 with two copies of T and t = 0
-- satisfies all the other hypotheses and has 2t <= deg V.

theorem F2tAtMostOneLargeIrreducibleFactor :
    (∀ (V p₁ p₂ : Polynomial (ZMod 2)) (t : ℕ), V ≠ 0 → p₁ * p₂ ∣ V →
      t < p₁.natDegree → t < p₂.natDegree → V.natDegree < 2 * t → False) ∧
    (∃ (V p₁ p₂ : Polynomial (ZMod 2)) (t : ℕ), V ≠ 0 ∧ p₁ * p₂ ∣ V ∧
      t < p₁.natDegree ∧ t < p₂.natDegree ∧ 2 * t ≤ V.natDegree) := by
  refine ⟨?_, ?_⟩
  · intro V p₁ p₂ t hV hdvd h1 h2 hdeg
    have hp₁ : p₁ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at h1
      omega
    have hp₂ : p₂ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at h2
      omega
    have hle : (p₁ * p₂).natDegree ≤ V.natDegree := Polynomial.natDegree_le_of_dvd hdvd hV
    rw [Polynomial.natDegree_mul hp₁ hp₂] at hle
    omega
  · refine ⟨Polynomial.X ^ 2, Polynomial.X, Polynomial.X,
      0, pow_ne_zero 2 Polynomial.X_ne_zero, ?_, ?_, ?_, ?_⟩
    · exact ⟨1, by ring⟩
    · rw [Polynomial.natDegree_X]
      omega
    · rw [Polynomial.natDegree_X]
      omega
    · rw [Polynomial.natDegree_X_pow]
      omega

-- Wave 148-A task 5, the kernel subgroup of section 2.4.
--
-- The kernel subgroup K_p = {(a,b) : p divides a^2 + T b^2} is the engine of
-- the case q >= 2.  Two structural facts are used.
--
-- (a) Cardinality.  The map (a,b) |-> a^2 + T b^2 modulo p is additive over
--     F_2 because the square is a Frobenius map, so K_p is the kernel of an
--     F_2-linear map.  Rank-nullity then gives dim K_p >= t_s + t_u - deg p,
--     and therefore |K_p| >= 2^(t_s + t_u - deg p).  The first conjunct is
--     the rank-nullity lower bound in the dimension form, stated for an
--     arbitrary F_2-linear map from the (t_s + t_u)-dimensional space of
--     tuples to the d-dimensional space of residues; the second conjunct is
--     the cardinality form obtained from it.
--
-- (b) Disjointness.  If p_a and p_b are coprime and both divide a^2 + T b^2,
--     then their product divides it; if the degree of a^2 + T b^2 is smaller
--     than deg p_a + deg p_b, the only possibility is a^2 + T b^2 = 0, and
--     over F_2[T] that forces a = 0 and b = 0, because the two summands have
--     degrees of opposite parity.  This is the unconditional statement
--     K_{p_a} cap K_{p_b} = {(0,0)} of section 2.4 item 1.
--
-- The third conjunct records the Frobenius additivity that makes the kernel a
-- subgroup in the first place.

theorem F2tKernelSubgroupRankDisjointness :
    (∀ (ts tu d : ℕ) (φ : (Fin (ts + tu) → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)),
      ts + tu - d ≤ Module.finrank (ZMod 2) (LinearMap.ker φ)) ∧
    (∀ (ts tu d : ℕ) (φ : (Fin (ts + tu) → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)),
      2 ^ (ts + tu - d) ≤ Nat.card (LinearMap.ker φ)) ∧
    (∀ (a₁ a₂ b₁ b₂ : Polynomial (ZMod 2)),
      (a₁ + a₂) ^ 2 + Polynomial.X * (b₁ + b₂) ^ 2 =
        (a₁ ^ 2 + Polynomial.X * b₁ ^ 2) + (a₂ ^ 2 + Polynomial.X * b₂ ^ 2)) ∧
    (∀ (p₁ p₂ a b : Polynomial (ZMod 2)), p₁ ≠ 0 → p₂ ≠ 0 → IsCoprime p₁ p₂ →
      p₁ ∣ (a ^ 2 + Polynomial.X * b ^ 2) → p₂ ∣ (a ^ 2 + Polynomial.X * b ^ 2) →
      (a ^ 2 + Polynomial.X * b ^ 2).natDegree < p₁.natDegree + p₂.natDegree →
      a = 0 ∧ b = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ts tu d φ
    have hrn : Module.finrank (ZMod 2) (LinearMap.range φ) +
        Module.finrank (ZMod 2) (LinearMap.ker φ) =
        Module.finrank (ZMod 2) (Fin (ts + tu) → ZMod 2) :=
      LinearMap.finrank_range_add_finrank_ker φ
    have hdom : Module.finrank (ZMod 2) (Fin (ts + tu) → ZMod 2) = ts + tu := by
      rw [Module.finrank_pi_fintype]
      simp [Module.finrank_self]
    have hrange : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ d := by
      have hle : Module.finrank (ZMod 2) (LinearMap.range φ) ≤
          Module.finrank (ZMod 2) (Fin d → ZMod 2) := Submodule.finrank_le _
      have hcod : Module.finrank (ZMod 2) (Fin d → ZMod 2) = d := by
        rw [Module.finrank_pi_fintype]
        simp [Module.finrank_self]
      omega
    omega
  · intro ts tu d φ
    have hrn : Module.finrank (ZMod 2) (LinearMap.range φ) +
        Module.finrank (ZMod 2) (LinearMap.ker φ) =
        Module.finrank (ZMod 2) (Fin (ts + tu) → ZMod 2) :=
      LinearMap.finrank_range_add_finrank_ker φ
    have hdom : Module.finrank (ZMod 2) (Fin (ts + tu) → ZMod 2) = ts + tu := by
      rw [Module.finrank_pi_fintype]
      simp [Module.finrank_self]
    have hrange : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ d := by
      have hle : Module.finrank (ZMod 2) (LinearMap.range φ) ≤
          Module.finrank (ZMod 2) (Fin d → ZMod 2) := Submodule.finrank_le _
      have hcod : Module.finrank (ZMod 2) (Fin d → ZMod 2) = d := by
        rw [Module.finrank_pi_fintype]
        simp [Module.finrank_self]
      omega
    have hdim : ts + tu - d ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by omega
    have hcard : Nat.card (LinearMap.ker φ) =
        2 ^ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card, ZMod.card]
    have hmono : 2 ^ (ts + tu - d) ≤ 2 ^ Module.finrank (ZMod 2) (LinearMap.ker φ) :=
      Nat.pow_le_pow_right (by norm_num) hdim
    omega
  · intro a₁ a₂ b₁ b₂
    simp only [CharTwo.add_sq]
    ring
  · intro p₁ p₂ a b hp₁ hp₂ hcop h1 h2 hdeg
    by_cases hf : a ^ 2 + Polynomial.X * b ^ 2 = 0
    · have hEq : a ^ 2 = Polynomial.X * b ^ 2 := by
        have hneg : a ^ 2 = -(Polynomial.X * b ^ 2) := eq_neg_of_add_eq_zero_left hf
        rw [hneg, CharTwo.neg_eq]
      have hb : b = 0 := by
        by_contra hb0
        have ha0 : a ≠ 0 := by
          intro ha
          rw [ha] at hEq
          simp only [zero_pow (by norm_num : 2 ≠ 0)] at hEq
          exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hb0) hEq.symm
        have hd : (a ^ 2).natDegree = (Polynomial.X * b ^ 2).natDegree := by rw [hEq]
        rw [Polynomial.natDegree_pow,
            Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hb0),
            Polynomial.natDegree_X, Polynomial.natDegree_pow] at hd
        omega
      refine ⟨?_, hb⟩
      rw [hb] at hEq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hEq
      exact sq_eq_zero_iff.mp hEq
    · exfalso
      have hdvd : p₁ * p₂ ∣ (a ^ 2 + Polynomial.X * b ^ 2) := hcop.mul_dvd h1 h2
      have hle : (p₁ * p₂).natDegree ≤ (a ^ 2 + Polynomial.X * b ^ 2).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hf
      rw [Polynomial.natDegree_mul hp₁ hp₂] at hle
      omega

-- Wave 148-A task 6, the certificate for Finding F.
--
-- Section 2.1 considers the half-power modulus prod pi^ceil(e/2) as a
-- possible substitute for the exact squarefull modulus V_{>=2} = prod pi^e.
-- The audit confirmed that the half power is insufficient, and identified the
-- correct reason: the half power does control the quadratic term, because
-- V dividing u_1 - u_2 implies V^2 dividing u_1^2 - u_2^2, but the denominator
-- beta u + c + s occurs linearly in the phase, and a congruence modulo
-- pi^ceil(e/2) carries no information modulo pi^e.
--
-- The first conjunct is the positive half of the audit: for every e >= 2,
-- divisibility of u_1 - u_2 by pi^ceil(e/2) does imply divisibility of
-- u_1^2 - u_2^2 by pi^e, because ceil(e/2) + floor(e/2) = e.  The second
-- conjunct is the failure certificate: for every monic pi of positive degree
-- and every e >= 2 there are u_1, u_2 with pi^ceil(e/2) dividing u_1 - u_2
-- but pi^e not dividing it, so the linear denominator is not controlled.

theorem F2tHalfPowerLinearDenominatorFailure :
    (∀ (π u₁ u₂ : Polynomial (ZMod 2)) (e : ℕ), 2 ≤ e →
      π ^ ((e + 1) / 2) ∣ (u₁ - u₂) → π ^ e ∣ (u₁ ^ 2 - u₂ ^ 2)) ∧
    (∀ (π : Polynomial (ZMod 2)) (e : ℕ), π.Monic → 0 < π.natDegree → 2 ≤ e →
      ∃ u₁ u₂ : Polynomial (ZMod 2),
        π ^ ((e + 1) / 2) ∣ (u₁ - u₂) ∧ ¬ (π ^ e ∣ (u₁ - u₂))) := by
  refine ⟨?_, ?_⟩
  · intro π u₁ u₂ e he h
    have hsq : u₁ ^ 2 - u₂ ^ 2 = (u₁ - u₂) ^ 2 := by
      simp only [CharTwo.sub_eq_add, CharTwo.add_sq]
    rw [hsq]
    have h2 : (π ^ ((e + 1) / 2)) ^ 2 ∣ (u₁ - u₂) ^ 2 := pow_dvd_pow_of_dvd h 2
    rw [← pow_mul] at h2
    have hle : e ≤ ((e + 1) / 2) * 2 := by omega
    have hpow : π ^ (((e + 1) / 2) * 2) = π ^ e * π ^ (((e + 1) / 2) * 2 - e) := by
      rw [← pow_add]
      congr 1
      omega
    have hdvd1 : π ^ e ∣ π ^ (((e + 1) / 2) * 2) := by
      rw [hpow]
      exact dvd_mul_right _ _
    exact hdvd1.trans h2
  · intro π e hmon hdeg he
    refine ⟨π ^ ((e + 1) / 2), 0, ?_, ?_⟩
    · simp
    · intro hdvd
      simp only [sub_zero] at hdvd
      have hne : π ^ ((e + 1) / 2) ≠ 0 := pow_ne_zero _ hmon.ne_zero
      have hle : (π ^ e).natDegree ≤ (π ^ ((e + 1) / 2)).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hne
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hle
      have hlt : (e + 1) / 2 < e := by omega
      have hgt : ((e + 1) / 2) * π.natDegree < e * π.natDegree :=
        Nat.mul_lt_mul_of_pos_right hlt hdeg
      omega

theorem F2tAtMostOneLargeFactorGuard :
    (∀ (V p₁ p₂ : Polynomial (ZMod 2)) (t : ℕ), V ≠ 0 → p₁ * p₂ ∣ V →
      t < p₁.natDegree → t < p₂.natDegree → V.natDegree < 2 * t → False) ∧
    (∃ (V p₁ p₂ : Polynomial (ZMod 2)) (t : ℕ), V ≠ 0 ∧ p₁ * p₂ ∣ V ∧
      t < p₁.natDegree ∧ t < p₂.natDegree ∧ 2 * t ≤ V.natDegree) :=
  F2tAtMostOneLargeIrreducibleFactor

end Conjectures.Goldbach

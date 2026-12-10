import Mathlib

namespace Conjectures.Goldbach

/-!
# Wave 148-B: analytic core of the fixed q = 2 k-point Chowla route over F_2[T]

Six machine-checked statements, each with a complete proof and no placeholder.

1. `F2tTraceNondegeneracyVsDegeneracy`: the bilinear trace pairing is nondegenerate on the
   finite field F_2[T]/(P) but vanishes on the radical (P) of F_2[T]/(P^2).
2. `F2tKernelMapRankNullity`: the Frobenius-linear quotient map
   (a, b) |-> (a^2 + T b^2) mod p on V_{t_s} x V_{t_u} is additive and obeys the
   finite rank-nullity law |image| * |kernel| = 2^{t_s} * 2^{t_u}.
3. `F2tCubeVertexIdentities`: the exact 4-vertex quadratic annihilation and the 8-vertex
   cubic derivative collapse in characteristic two.
4. `F2tQuarticDecompositionUnique`: existence and uniqueness of F = s^4 + T v^2 + T^2 u^4
   with F' = v^2.
5. `F2tTruncationInjectivity`: small-degree truncation s |-> beta u + c + s mod p is
   injective on V_t as soon as t < deg p, so at most one bad s exists for each u.
6. `F2tSquarefreeCrtOrthogonality`: orthogonality of the CRT idempotents across the
   squarefree composite modulus P_1 * ... * P_r.
-/

/-! ### Task 1: trace form nondegeneracy on F_2[T]/(P) versus degeneracy on F_2[T]/(P^2) -/

theorem F2tTraceNondegeneracyVsDegeneracy :
    (∀ (P : Polynomial (ZMod 2)) [Fact (Irreducible P)], P.Monic →
      ∀ (a : AdjoinRoot P), a ≠ 0 →
        ∃ b : AdjoinRoot P, Algebra.trace (ZMod 2) (AdjoinRoot P) (a * b) ≠ 0) ∧
    (∀ (P : Polynomial (ZMod 2)), P.Monic → 1 ≤ P.natDegree →
      Ideal.Quotient.mk (Ideal.span {P ^ 2}) P ≠ 0 ∧
      (∀ y : Polynomial (ZMod 2) ⧸ Ideal.span {P ^ 2},
        Algebra.trace (ZMod 2) (Polynomial (ZMod 2) ⧸ Ideal.span {P ^ 2})
          (Ideal.Quotient.mk (Ideal.span {P ^ 2}) P * y) = 0)) := by
  constructor
  · intro P _ hPm a ha
    haveI : Module.Finite (ZMod 2) (AdjoinRoot P) := hPm.finite_adjoinRoot
    haveI : Algebra.IsAlgebraic (ZMod 2) (AdjoinRoot P) :=
      Algebra.IsAlgebraic.of_finite (ZMod 2) (AdjoinRoot P)
    have htr := (traceForm_nondegenerate (ZMod 2) (AdjoinRoot P)).1 a
    simp_rw [Algebra.traceForm_apply] at htr
    by_contra! hf
    exact ha (htr hf)
  · intro P hPm hd
    constructor
    · intro h
      have hmem : P ∈ Ideal.span {P ^ 2} := Ideal.Quotient.eq_zero_iff_mem.mp h
      rw [Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      have hP0 : P ≠ 0 := hPm.ne_zero
      have h1 : 1 = P * q := by
        apply mul_left_cancel₀ hP0
        calc P * 1 = P := mul_one P
          _ = P ^ 2 * q := hq
          _ = P * (P * q) := by ring
      have hdvd : P ∣ 1 := ⟨q, h1⟩
      have hle : P.natDegree ≤ (1 : Polynomial (ZMod 2)).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
      rw [Polynomial.natDegree_one] at hle
      omega
    · intro y
      rw [Algebra.trace_apply]
      have hn2 : Ideal.Quotient.mk (Ideal.span {P ^ 2}) P *
          Ideal.Quotient.mk (Ideal.span {P ^ 2}) P = 0 := by
        rw [← map_mul, show P * P = P ^ 2 by ring, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton]
      have hsq : (Ideal.Quotient.mk (Ideal.span {P ^ 2}) P * y) ^ 2 = 0 := by
        calc (Ideal.Quotient.mk (Ideal.span {P ^ 2}) P * y) ^ 2
            = (Ideal.Quotient.mk (Ideal.span {P ^ 2}) P *
                Ideal.Quotient.mk (Ideal.span {P ^ 2}) P) * (y * y) := by ring
          _ = 0 := by rw [hn2, zero_mul]
      have hnil : IsNilpotent (Algebra.lmul (ZMod 2) (Polynomial (ZMod 2) ⧸ Ideal.span {P ^ 2})
          (Ideal.Quotient.mk (Ideal.span {P ^ 2}) P * y)) := by
        refine ⟨2, ?_⟩
        rw [← map_pow, hsq, map_zero]
      exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero

/-! ### Task 2: Frobenius-linear kernel map and finite rank-nullity -/

/-- Decidability of equality on the residue ring F_2[T]/(p). -/
private noncomputable instance instDecidableEqQuotientSpan (p : Polynomial (ZMod 2)) :
    DecidableEq (Polynomial (ZMod 2) ⧸ Ideal.span {p}) := Classical.decEq _

/-- Squaring is additive over the field with two elements. -/
private lemma char2_add_sq (x y : Polynomial (ZMod 2)) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  rw [sq, sq, sq, CharTwo.add_mul_self]

/-- Doubling a coefficient vector over the field with two elements gives zero. -/
private lemma self_add_eq_zero_fun {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  funext i
  simp [Pi.add_apply, CharTwo.add_self_eq_zero]

/-- Doubling a pair of coefficient vectors over the field with two elements gives zero. -/
private lemma self_add_eq_zero_prod {ts tu : ℕ}
    (x : (Fin ts → ZMod 2) × (Fin tu → ZMod 2)) : x + x = 0 :=
  Prod.ext (by simpa using self_add_eq_zero_fun x.1) (by simpa using self_add_eq_zero_fun x.2)

/-- Doubling an element of the residue ring F_2[T]/(p) gives zero. -/
private lemma quot_add_self_eq_zero (p : Polynomial (ZMod 2))
    (x : Polynomial (ZMod 2) ⧸ Ideal.span {p}) : x + x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_add]
  have hy : y + y = 0 := CharTwo.add_self_eq_zero y
  rw [hy, map_zero]

theorem F2tKernelMapRankNullity :
    ∀ (ts tu : ℕ) (p : Polynomial (ZMod 2)), p.Monic → 1 ≤ p.natDegree →
      let Φ : (Fin ts → ZMod 2) × (Fin tu → ZMod 2) →
          Polynomial (ZMod 2) ⧸ Ideal.span {p} := fun ab =>
        Ideal.Quotient.mk (Ideal.span {p})
          ((∑ i : Fin ts, Polynomial.C (ab.1 i) * Polynomial.X ^ (i : ℕ)) ^ 2 +
            Polynomial.X * (∑ i : Fin tu, Polynomial.C (ab.2 i) * Polynomial.X ^ (i : ℕ)) ^ 2)
      let K := @Finset.filter ((Fin ts → ZMod 2) × (Fin tu → ZMod 2))
        (fun ab : (Fin ts → ZMod 2) × (Fin tu → ZMod 2) =>
          p ∣ ((∑ i : Fin ts, Polynomial.C (ab.1 i) * Polynomial.X ^ (i : ℕ)) ^ 2 +
            Polynomial.X * (∑ i : Fin tu, Polynomial.C (ab.2 i) * Polynomial.X ^ (i : ℕ)) ^ 2))
        (Classical.decPred _) Finset.univ
      (Φ (0, 0) = 0 ∧ ∀ ab ab', Φ (ab + ab') = Φ ab + Φ ab') ∧
      (∀ c ∈ @Finset.image _ _ (Classical.decEq _) Φ Finset.univ,
        (@Finset.filter ((Fin ts → ZMod 2) × (Fin tu → ZMod 2))
          (fun ab : (Fin ts → ZMod 2) × (Fin tu → ZMod 2) => Φ ab = c)
          (Classical.decPred _) Finset.univ).card =
          K.card) ∧
      (@Finset.image _ _ (Classical.decEq _) Φ Finset.univ).card * K.card = 2 ^ ts * 2 ^ tu := by
  intro ts tu p hp hd Φ K
  set Pq : (Fin ts → ZMod 2) × (Fin tu → ZMod 2) → Polynomial (ZMod 2) := fun ab =>
    (∑ i : Fin ts, Polynomial.C (ab.1 i) * Polynomial.X ^ (i : ℕ)) ^ 2 +
      Polynomial.X * (∑ i : Fin tu, Polynomial.C (ab.2 i) * Polynomial.X ^ (i : ℕ)) ^ 2
  have hΦdef : ∀ ab, Φ ab = Ideal.Quotient.mk (Ideal.span {p}) (Pq ab) := fun _ => rfl
  have hKmem : ∀ ab, ab ∈ K ↔ p ∣ Pq ab := fun ab =>
    (@Finset.mem_filter _ (fun ab : (Fin ts → ZMod 2) × (Fin tu → ZMod 2) => p ∣ Pq ab)
      (Classical.decPred _) Finset.univ ab).trans
      ⟨fun h => h.2, fun h => ⟨Finset.mem_univ ab, h⟩⟩
  have hker : ∀ ab, p ∣ Pq ab → Φ ab = 0 := by
    intro ab hab
    rw [hΦdef ab, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hab
  have hker' : ∀ ab, Φ ab = 0 → p ∣ Pq ab := by
    intro ab hab
    rw [hΦdef ab, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hab
    exact hab
  have hΦ0 : Φ (0, 0) = 0 := by
    rw [hΦdef (0, 0)]
    have h0 : Pq (0, 0) = 0 := by simp [Pq]
    rw [h0, map_zero]
  have hΦadd : ∀ ab ab', Φ (ab + ab') = Φ ab + Φ ab' := by
    intro ab ab'
    rw [hΦdef (ab + ab'), hΦdef ab, hΦdef ab', ← map_add]
    congr 1
    have hA : (∑ i : Fin ts, Polynomial.C ((ab + ab').1 i) * Polynomial.X ^ (i : ℕ)) =
        (∑ i : Fin ts, Polynomial.C (ab.1 i) * Polynomial.X ^ (i : ℕ)) +
        (∑ i : Fin ts, Polynomial.C (ab'.1 i) * Polynomial.X ^ (i : ℕ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Prod.fst_add, Pi.add_apply, map_add, add_mul]
    have hB : (∑ i : Fin tu, Polynomial.C ((ab + ab').2 i) * Polynomial.X ^ (i : ℕ)) =
        (∑ i : Fin tu, Polynomial.C (ab.2 i) * Polynomial.X ^ (i : ℕ)) +
        (∑ i : Fin tu, Polynomial.C (ab'.2 i) * Polynomial.X ^ (i : ℕ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Prod.snd_add, Pi.add_apply, map_add, add_mul]
    simp only [Pq, hA, hB, char2_add_sq]
    ring
  have hfiber : ∀ c ∈ Finset.univ.image Φ,
      (Finset.univ.filter (fun ab : (Fin ts → ZMod 2) × (Fin tu → ZMod 2) => Φ ab = c)).card =
        K.card := by
    intro c hc
    obtain ⟨ab₀, _, rfl⟩ := Finset.mem_image.mp hc
    have hfib : ∀ ab, ab ∈ Finset.univ.filter
        (fun ab : (Fin ts → ZMod 2) × (Fin tu → ZMod 2) => Φ ab = Φ ab₀) ↔ Φ ab = Φ ab₀ :=
      fun ab => (Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ ab, h⟩⟩)
    symm
    refine Finset.card_bij (s := K)
      (t := Finset.univ.filter
        (fun ab : (Fin ts → ZMod 2) × (Fin tu → ZMod 2) => Φ ab = Φ ab₀))
      (fun ab _ => ab + ab₀) ?_ ?_ ?_
    · intro ab hab
      rw [hfib, hΦadd ab ab₀, hker ab ((hKmem ab).mp hab), zero_add]
    · intro ab₁ _ ab₂ _ h
      exact add_right_cancel h
    · intro ab hab
      rw [hfib] at hab
      refine ⟨ab + ab₀, (hKmem (ab + ab₀)).mpr ?_, ?_⟩
      · apply hker'
        rw [hΦadd, hab, quot_add_self_eq_zero]
      · calc ab + ab₀ + ab₀ = ab + (ab₀ + ab₀) := add_assoc ab ab₀ ab₀
          _ = ab + 0 := by rw [self_add_eq_zero_prod ab₀]
          _ = ab := add_zero ab
  have hcard : (Finset.univ.image Φ).card * K.card = 2 ^ ts * 2 ^ tu := by
    have hsum : (Finset.univ : Finset ((Fin ts → ZMod 2) × (Fin tu → ZMod 2))).card =
        ∑ c ∈ Finset.univ.image Φ,
          (Finset.univ.filter (fun ab : (Fin ts → ZMod 2) × (Fin tu → ZMod 2) => Φ ab = c)).card :=
      Finset.card_eq_sum_card_image Φ Finset.univ
    have hsum2 : ∑ c ∈ Finset.univ.image Φ,
        (Finset.univ.filter (fun ab : (Fin ts → ZMod 2) × (Fin tu → ZMod 2) => Φ ab = c)).card =
        (Finset.univ.image Φ).card * K.card := by
      rw [Finset.sum_congr rfl fun c hc => hfiber c hc, Finset.sum_const, smul_eq_mul, mul_comm]
    have hdom : (Finset.univ : Finset ((Fin ts → ZMod 2) × (Fin tu → ZMod 2))).card =
        2 ^ ts * 2 ^ tu := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, ZMod.card]
    rw [← hsum2, ← hsum, hdom]
  have horig :
      (Φ (0, 0) = 0 ∧ ∀ ab ab', Φ (ab + ab') = Φ ab + Φ ab') ∧
      (∀ c ∈ Finset.univ.image Φ,
        (Finset.univ.filter (fun ab : (Fin ts → ZMod 2) × (Fin tu → ZMod 2) => Φ ab = c)).card =
          K.card) ∧
      (Finset.univ.image Φ).card * K.card = 2 ^ ts * 2 ^ tu :=
    ⟨⟨hΦ0, hΦadd⟩, hfiber, hcard⟩
  convert horig

/-! ### Task 3: 4-vertex quadratic annihilation and 8-vertex cubic collapse -/

/-- The exact third finite difference of the cube: the alternating sum over the eight
vertices of a 3-dimensional cube equals `-6 * b_1 * b_2 * b_3`. -/
private lemma cube_signed_cubic_identity {R : Type} [CommRing R] (u b₁ b₂ b₃ : R) :
    u ^ 3 - (u + b₁) ^ 3 - (u + b₂) ^ 3 - (u + b₃) ^ 3 +
    (u + b₁ + b₂) ^ 3 + (u + b₁ + b₃) ^ 3 + (u + b₂ + b₃) ^ 3 -
    (u + b₁ + b₂ + b₃) ^ 3 = -6 * b₁ * b₂ * b₃ := by
  ring

/-- Two is zero in the polynomial ring over the field with two elements. -/
private lemma poly_two_eq_zero : (2 : Polynomial (ZMod 2)) = 0 := CharTwo.two_eq_zero

/-- Six is zero in the polynomial ring over the field with two elements. -/
private lemma poly_six_eq_zero : (6 : Polynomial (ZMod 2)) = 0 := by
  have h6 : (6 : Polynomial (ZMod 2)) = 2 * 3 := by norm_num
  rw [h6, poly_two_eq_zero, zero_mul]

theorem F2tCubeVertexIdentities :
    (∀ (a b c : Polynomial (ZMod 2)),
      a ^ 2 + (a + b) ^ 2 + (a + c) ^ 2 + (a + b + c) ^ 2 = 0) ∧
    (∀ (R : Type) [CommRing R] (u b₁ b₂ b₃ : R),
      u ^ 3 - (u + b₁) ^ 3 - (u + b₂) ^ 3 - (u + b₃) ^ 3 +
      (u + b₁ + b₂) ^ 3 + (u + b₁ + b₃) ^ 3 + (u + b₂ + b₃) ^ 3 -
      (u + b₁ + b₂ + b₃) ^ 3 = -6 * b₁ * b₂ * b₃) ∧
    (∀ (u b₁ b₂ b₃ z : Polynomial (ZMod 2)),
      (u + z) ^ 3 + (u + b₁ + z) ^ 3 + (u + b₂ + z) ^ 3 + (u + b₁ + b₂ + z) ^ 3 +
      (u + b₃ + z) ^ 3 + (u + b₁ + b₃ + z) ^ 3 + (u + b₂ + b₃ + z) ^ 3 +
      (u + b₁ + b₂ + b₃ + z) ^ 3 = 0) := by
  refine ⟨fun a b c => ?_, fun R _ u b₁ b₂ b₃ => cube_signed_cubic_identity u b₁ b₂ b₃,
    fun u b₁ b₂ b₃ z => ?_⟩
  · have h : a ^ 2 + (a + b) ^ 2 + (a + c) ^ 2 + (a + b + c) ^ 2 =
        2 * (2 * a ^ 2 + b ^ 2 + c ^ 2 + 2 * a * b + 2 * a * c + b * c) := by ring
    rw [h, poly_two_eq_zero, zero_mul]
  · have h := cube_signed_cubic_identity (u + z) b₁ b₂ b₃
    calc (u + z) ^ 3 + (u + b₁ + z) ^ 3 + (u + b₂ + z) ^ 3 + (u + b₁ + b₂ + z) ^ 3 +
          (u + b₃ + z) ^ 3 + (u + b₁ + b₃ + z) ^ 3 + (u + b₂ + b₃ + z) ^ 3 +
          (u + b₁ + b₂ + b₃ + z) ^ 3
        = (u + z) ^ 3 - ((u + z) + b₁) ^ 3 - ((u + z) + b₂) ^ 3 - ((u + z) + b₃) ^ 3 +
          ((u + z) + b₁ + b₂) ^ 3 + ((u + z) + b₁ + b₃) ^ 3 + ((u + z) + b₂ + b₃) ^ 3 -
          ((u + z) + b₁ + b₂ + b₃) ^ 3 := by
            simp only [CharTwo.sub_eq_add]
            ring
      _ = -6 * b₁ * b₂ * b₃ := h
      _ = 0 := by rw [CharTwo.neg_eq, poly_six_eq_zero, zero_mul, zero_mul, zero_mul]

/-! ### Task 4: quartic decomposition, existence and uniqueness -/

/-- The square of a truncated sum is the truncated sum of squares in characteristic two. -/
private lemma sum_sq_gen {R : Type} [CommRing R] [CharP R 2] (n : ℕ) (a : ℕ → R)
    (Y : Polynomial R) :
    (∑ j ∈ Finset.range n, Polynomial.C (a j) * Y ^ j) ^ 2 =
      ∑ j ∈ Finset.range n, Polynomial.C (a j ^ 2) * Y ^ (2 * j) := by
  rw [sq, CharTwo.sum_mul_self]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sq, mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm j 2]

/-- Every element of the field with two elements is its own square. -/
private lemma zmod2_sq (x : ZMod 2) : x ^ 2 = x := ZMod.pow_card x

private lemma sum_sq (n : ℕ) (a : ℕ → ZMod 2) (Y : Polynomial (ZMod 2)) :
    (∑ j ∈ Finset.range n, Polynomial.C (a j) * Y ^ j) ^ 2 =
      ∑ j ∈ Finset.range n, Polynomial.C (a j) * Y ^ (2 * j) := by
  rw [sum_sq_gen]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zmod2_sq]

private lemma sum_pow_four (n : ℕ) (a : ℕ → ZMod 2) (Y : Polynomial (ZMod 2)) :
    (∑ j ∈ Finset.range n, Polynomial.C (a j) * Y ^ j) ^ 4 =
      ∑ j ∈ Finset.range n, Polynomial.C (a j) * Y ^ (4 * j) := by
  calc (∑ j ∈ Finset.range n, Polynomial.C (a j) * Y ^ j) ^ 4
      = ((∑ j ∈ Finset.range n, Polynomial.C (a j) * Y ^ j) ^ 2) ^ 2 := by ring
    _ = (∑ j ∈ Finset.range n, Polynomial.C (a j) * Y ^ (2 * j)) ^ 2 := by rw [sum_sq]
    _ = (∑ j ∈ Finset.range n, Polynomial.C (a j) * (Y ^ 2) ^ j) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← pow_mul]
    _ = ∑ j ∈ Finset.range n, Polynomial.C (a j) * (Y ^ 2) ^ (2 * j) := sum_sq n a (Y ^ 2)
    _ = ∑ j ∈ Finset.range n, Polynomial.C (a j) * Y ^ (4 * j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← pow_mul]
        exact congr_arg (fun k => Polynomial.C (a j) * Y ^ k) (by ring)

/-- Coefficient of a truncated arithmetic-progression power sum. -/
private lemma coeff_sum_C_mul_X_pow_mul_add {m r : ℕ} (hm : 0 < m) (n i : ℕ) (a : ℕ → ZMod 2) :
    (∑ j ∈ Finset.range n, Polynomial.C (a j) * Polynomial.X ^ (m * j + r)).coeff i
      = if r ≤ i ∧ m ∣ (i - r) then (if (i - r) / m < n then a ((i - r) / m) else 0) else 0 := by
  rw [Polynomial.finsetSum_coeff]
  have h : ∀ j, (Polynomial.C (a j) * Polynomial.X ^ (m * j + r)).coeff i =
      if i = m * j + r then a j else 0 := by
    intro j
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  simp_rw [h]
  by_cases hcond : r ≤ i ∧ m ∣ (i - r)
  · have hri : r ≤ i := hcond.1
    have hdiv : m ∣ (i - r) := hcond.2
    by_cases hn : (i - r) / m < n
    · rw [if_pos hcond, if_pos hn]
      rw [Finset.sum_eq_single ((i - r) / m)]
      · have hk : i = m * ((i - r) / m) + r := by
          have hmul : m * ((i - r) / m) = i - r := Nat.mul_div_cancel' hdiv
          omega
        rw [if_pos hk]
      · intro j _ hj
        rw [if_neg]
        intro heq
        apply hj
        have hsub : i - r = m * j := by omega
        rw [hsub, Nat.mul_div_cancel_left j hm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hn) hnot
    · rw [if_pos hcond, if_neg hn]
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg]
      intro heq
      have hsub : i - r = m * j := by omega
      have hdiv' : (i - r) / m = j := by rw [hsub, Nat.mul_div_cancel_left j hm]
      have hlt : (i - r) / m < n := by rw [hdiv']; exact Finset.mem_range.mp hj
      exact hn hlt
  · rw [if_neg hcond]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro heq
    apply hcond
    refine ⟨by omega, ?_⟩
    have hsub : i - r = m * j := by omega
    exact ⟨j, hsub⟩

private lemma coeff_sum_C_mul_X_pow_mul {m : ℕ} (hm : 0 < m) (n i : ℕ) (a : ℕ → ZMod 2) :
    (∑ j ∈ Finset.range n, Polynomial.C (a j) * Polynomial.X ^ (m * j)).coeff i
      = if m ∣ i then (if i / m < n then a (i / m) else 0) else 0 := by
  have h := coeff_sum_C_mul_X_pow_mul_add hm n i a (r := 0)
  simpa using h

/-- Coefficient of the truncated expansion of a polynomial. -/
private lemma trunc_coeff (n : ℕ) (F : Polynomial (ZMod 2)) (i : ℕ) :
    (∑ j ∈ Finset.range n, Polynomial.C (F.coeff j) * Polynomial.X ^ j).coeff i
      = if i < n then F.coeff i else 0 := by
  have h := coeff_sum_C_mul_X_pow_mul_add (m := 1) (r := 0) (by norm_num) n i (fun j => F.coeff j)
  simpa using h

/-- Coefficient of the quartic right-hand side built from the coefficients of `F`. -/
private lemma quartic_rhs_coeff (n : ℕ) (F : Polynomial (ZMod 2)) (i : ℕ)
    (hn : F.natDegree < n) :
    ((∑ j ∈ Finset.range n, Polynomial.C (F.coeff (4 * j)) * Polynomial.X ^ (4 * j)) +
     (∑ j ∈ Finset.range n, Polynomial.C (F.coeff (2 * j + 1)) * Polynomial.X ^ (2 * j + 1)) +
     (∑ j ∈ Finset.range n, Polynomial.C (F.coeff (4 * j + 2)) * Polynomial.X ^ (4 * j + 2))).coeff i
      = if i < n then F.coeff i else 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  have h1 := coeff_sum_C_mul_X_pow_mul (m := 4) (by norm_num) n i (fun j => F.coeff (4 * j))
  have h2 := coeff_sum_C_mul_X_pow_mul_add (m := 2) (r := 1) (by norm_num) n i
    (fun j => F.coeff (2 * j + 1))
  have h3 := coeff_sum_C_mul_X_pow_mul_add (m := 4) (r := 2) (by norm_num) n i
    (fun j => F.coeff (4 * j + 2))
  rw [h1, h2, h3]
  have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases hmod with h0 | h1' | h2' | h3'
  · have hd4 : 4 ∣ i := by omega
    have hnd2 : ¬(1 ≤ i ∧ 2 ∣ (i - 1)) := by omega
    have hnd3 : ¬(2 ≤ i ∧ 4 ∣ (i - 2)) := by omega
    rw [if_pos hd4, if_neg hnd2, if_neg hnd3, add_zero, add_zero]
    have hk : 4 * (i / 4) = i := by omega
    rw [hk]
    by_cases hi : i < n
    · rw [if_pos hi, if_pos (by omega : i / 4 < n)]
    · rw [if_neg hi]
      have hc : F.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hc]
  · have hd4 : ¬(4 ∣ i) := by omega
    have hd2 : 1 ≤ i ∧ 2 ∣ (i - 1) := by omega
    have hnd3 : ¬(2 ≤ i ∧ 4 ∣ (i - 2)) := by omega
    rw [if_neg hd4, if_pos hd2, if_neg hnd3, zero_add, add_zero]
    have hk : 2 * ((i - 1) / 2) + 1 = i := by omega
    rw [hk]
    by_cases hi : i < n
    · rw [if_pos hi, if_pos (by omega : (i - 1) / 2 < n)]
    · rw [if_neg hi]
      have hc : F.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hc]
  · have hd4 : ¬(4 ∣ i) := by omega
    have hnd2 : ¬(1 ≤ i ∧ 2 ∣ (i - 1)) := by omega
    have hd3 : 2 ≤ i ∧ 4 ∣ (i - 2) := by omega
    rw [if_neg hd4, if_neg hnd2, if_pos hd3, zero_add, zero_add]
    have hk : 4 * ((i - 2) / 4) + 2 = i := by omega
    rw [hk]
    by_cases hi : i < n
    · rw [if_pos hi, if_pos (by omega : (i - 2) / 4 < n)]
    · rw [if_neg hi]
      have hc : F.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hc]
  · have hd4 : ¬(4 ∣ i) := by omega
    have hd2 : 1 ≤ i ∧ 2 ∣ (i - 1) := by omega
    have hnd3 : ¬(2 ≤ i ∧ 4 ∣ (i - 2)) := by omega
    rw [if_neg hd4, if_pos hd2, if_neg hnd3, zero_add, add_zero]
    have hk : 2 * ((i - 1) / 2) + 1 = i := by omega
    rw [hk]
    by_cases hi : i < n
    · rw [if_pos hi, if_pos (by omega : (i - 1) / 2 < n)]
    · rw [if_neg hi]
      have hc : F.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hc]

/-- Derivatives of even powers vanish in characteristic two. -/
private lemma derivative_pow_two (p : Polynomial (ZMod 2)) : (p ^ 2).derivative = 0 := by
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [Polynomial.derivative_pow, h2, map_zero, zero_mul, zero_mul]

private lemma derivative_pow_four (p : Polynomial (ZMod 2)) : (p ^ 4).derivative = 0 := by
  have h4 : ((4 : ℕ) : ZMod 2) = 0 := by decide
  rw [Polynomial.derivative_pow, h4, map_zero, zero_mul, zero_mul]

/-- Evaluating a multiple of a positive power of `X` at zero gives zero. -/
private lemma eval_zero_X_pow_mul {n : ℕ} (hn : 0 < n) (p : Polynomial (ZMod 2)) :
    (Polynomial.X ^ n * p).eval 0 = 0 := by
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega), zero_mul]

/-- Evaluating a multiple of `X` at zero gives zero. -/
private lemma eval_zero_X_mul (p : Polynomial (ZMod 2)) : (Polynomial.X * p).eval 0 = 0 := by
  rw [Polynomial.eval_mul, Polynomial.eval_X, zero_mul]

/-- The derivative of a quartic decomposition is exactly the square of the middle part. -/
private lemma derivative_quartic (s v u : Polynomial (ZMod 2)) :
    (s ^ 4 + Polynomial.X * v ^ 2 + Polynomial.X ^ 2 * u ^ 4).derivative = v ^ 2 := by
  have h1 : (s ^ 4).derivative = 0 := derivative_pow_four s
  have h2 : (v ^ 2).derivative = 0 := derivative_pow_two v
  have h3 : (u ^ 4).derivative = 0 := derivative_pow_four u
  have h4 : (Polynomial.X : Polynomial (ZMod 2)).derivative = 1 := Polynomial.derivative_X
  have h5 : (Polynomial.X ^ 2 : Polynomial (ZMod 2)).derivative = 0 := by
    have h2' : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [Polynomial.derivative_X_pow, h2', map_zero, zero_mul]
  simp only [Polynomial.derivative_add, Polynomial.derivative_mul, h1, h2, h3, h4, h5,
    zero_mul, mul_zero, add_zero, zero_add, one_mul]

/-- Descent: any solution of `S^4 = X V^2 + X^2 U^4` is divisible by any power of `X`, with the
middle part divisible by the double power. -/
private lemma quartic_x_pow_dvd (k : ℕ) :
    ∀ (S V U : Polynomial (ZMod 2)),
      S ^ 4 = Polynomial.X * V ^ 2 + Polynomial.X ^ 2 * U ^ 4 →
        Polynomial.X ^ k ∣ S ∧ Polynomial.X ^ (2 * k) ∣ V ∧ Polynomial.X ^ k ∣ U := by
  induction k with
  | zero =>
    intro S V U _
    simp
  | succ k ih =>
    intro S V U heq
    have hS : Polynomial.X ∣ S := by
      rw [Polynomial.X_dvd_iff]
      have h0 : S.eval 0 ^ 4 = 0 := by
        have h := congr_arg (Polynomial.eval 0) heq
        rw [Polynomial.eval_pow, Polynomial.eval_add, eval_zero_X_mul (V ^ 2),
          eval_zero_X_pow_mul (by norm_num) (U ^ 4), add_zero] at h
        exact h
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact eq_zero_of_pow_eq_zero h0
    obtain ⟨S₁, rfl⟩ := hS
    have h1 : Polynomial.X ^ 3 * S₁ ^ 4 = V ^ 2 + Polynomial.X * U ^ 4 := by
      apply mul_left_cancel₀ Polynomial.X_ne_zero
      calc Polynomial.X * (Polynomial.X ^ 3 * S₁ ^ 4)
          = (Polynomial.X * S₁) ^ 4 := by ring
        _ = Polynomial.X * V ^ 2 + Polynomial.X ^ 2 * U ^ 4 := heq
        _ = Polynomial.X * (V ^ 2 + Polynomial.X * U ^ 4) := by ring
    have hV : Polynomial.X ∣ V := by
      rw [Polynomial.X_dvd_iff]
      have h0 : V.eval 0 ^ 2 = 0 := by
        have h := congr_arg (Polynomial.eval 0) h1
        rw [eval_zero_X_pow_mul (by norm_num) (S₁ ^ 4), Polynomial.eval_add, Polynomial.eval_pow,
          eval_zero_X_mul (U ^ 4), add_zero] at h
        exact h.symm
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact eq_zero_of_pow_eq_zero h0
    obtain ⟨V₁, rfl⟩ := hV
    have h2 : Polynomial.X ^ 2 * S₁ ^ 4 = Polynomial.X * V₁ ^ 2 + U ^ 4 := by
      apply mul_left_cancel₀ Polynomial.X_ne_zero
      calc Polynomial.X * (Polynomial.X ^ 2 * S₁ ^ 4)
          = Polynomial.X ^ 3 * S₁ ^ 4 := by ring
        _ = (Polynomial.X * V₁) ^ 2 + Polynomial.X * U ^ 4 := h1
        _ = Polynomial.X * (Polynomial.X * V₁ ^ 2 + U ^ 4) := by ring
    have hU : Polynomial.X ∣ U := by
      rw [Polynomial.X_dvd_iff]
      have h0 : U.eval 0 ^ 4 = 0 := by
        have h := congr_arg (Polynomial.eval 0) h2
        rw [eval_zero_X_pow_mul (by norm_num) (S₁ ^ 4), Polynomial.eval_add,
          eval_zero_X_mul (V₁ ^ 2), Polynomial.eval_pow, zero_add] at h
        exact h.symm
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact eq_zero_of_pow_eq_zero h0
    obtain ⟨U₁, rfl⟩ := hU
    have h3 : Polynomial.X * S₁ ^ 4 = V₁ ^ 2 + Polynomial.X ^ 3 * U₁ ^ 4 := by
      apply mul_left_cancel₀ Polynomial.X_ne_zero
      calc Polynomial.X * (Polynomial.X * S₁ ^ 4)
          = Polynomial.X ^ 2 * S₁ ^ 4 := by ring
        _ = Polynomial.X * V₁ ^ 2 + (Polynomial.X * U₁) ^ 4 := h2
        _ = Polynomial.X * (V₁ ^ 2 + Polynomial.X ^ 3 * U₁ ^ 4) := by ring
    have hV₁ : Polynomial.X ∣ V₁ := by
      rw [Polynomial.X_dvd_iff]
      have h0 : V₁.eval 0 ^ 2 = 0 := by
        have h := congr_arg (Polynomial.eval 0) h3
        rw [eval_zero_X_mul (S₁ ^ 4), Polynomial.eval_add, Polynomial.eval_pow,
          eval_zero_X_pow_mul (by norm_num) (U₁ ^ 4), add_zero] at h
        exact h.symm
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact eq_zero_of_pow_eq_zero h0
    obtain ⟨V₂, rfl⟩ := hV₁
    have h4 : S₁ ^ 4 = Polynomial.X * V₂ ^ 2 + Polynomial.X ^ 2 * U₁ ^ 4 := by
      apply mul_left_cancel₀ Polynomial.X_ne_zero
      calc Polynomial.X * S₁ ^ 4
          = (Polynomial.X * V₂) ^ 2 + Polynomial.X ^ 3 * U₁ ^ 4 := h3
        _ = Polynomial.X * (Polynomial.X * V₂ ^ 2 + Polynomial.X ^ 2 * U₁ ^ 4) := by ring
    obtain ⟨hS₁, hV₂, hU₁⟩ := ih S₁ V₂ U₁ h4
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ]
      have h' := mul_dvd_mul hS₁ (dvd_rfl : Polynomial.X ∣ Polynomial.X)
      rwa [mul_comm S₁ Polynomial.X] at h'
    · rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      have h' := mul_dvd_mul hV₂ (dvd_rfl : Polynomial.X ^ 2 ∣ Polynomial.X ^ 2)
      rw [mul_comm V₂ (Polynomial.X ^ 2)] at h'
      have h'' : Polynomial.X * (Polynomial.X * V₂) = Polynomial.X ^ 2 * V₂ := by ring
      rw [h'']
      exact h'
    · rw [pow_succ]
      have h' := mul_dvd_mul hU₁ (dvd_rfl : Polynomial.X ∣ Polynomial.X)
      rwa [mul_comm U₁ Polynomial.X] at h'

/-- The only solution of `S^4 = X V^2 + X^2 U^4` is the trivial one. -/
private lemma quartic_zero_of_eq (S V U : Polynomial (ZMod 2))
    (heq : S ^ 4 = Polynomial.X * V ^ 2 + Polynomial.X ^ 2 * U ^ 4) :
    S = 0 ∧ V = 0 ∧ U = 0 := by
  have hzero : ∀ (P : Polynomial (ZMod 2)) (k : ℕ), P.natDegree < k → Polynomial.X ^ k ∣ P → P = 0 := by
    intro P k hk hdvd
    by_contra hP
    have hle := Polynomial.natDegree_le_of_dvd hdvd hP
    rw [Polynomial.natDegree_X_pow] at hle
    omega
  set N := max (S.natDegree + 1) (max (V.natDegree + 1) (U.natDegree + 1))
  obtain ⟨hS, hV, hU⟩ := quartic_x_pow_dvd N S V U heq
  exact ⟨hzero S N (by omega) hS, hzero V (2 * N) (by omega) hV, hzero U N (by omega) hU⟩

theorem F2tQuarticDecompositionUnique :
    (∀ (F : Polynomial (ZMod 2)),
      ∃ (s v u : Polynomial (ZMod 2)),
        F = s ^ 4 + Polynomial.X * v ^ 2 + Polynomial.X ^ 2 * u ^ 4 ∧
        F.derivative = v ^ 2 ∧
        s.natDegree ≤ F.natDegree / 4 ∧
        v.natDegree ≤ (F.natDegree - 1) / 2 ∧
        u.natDegree ≤ (F.natDegree - 2) / 4) ∧
    (∀ (s v u s' v' u' : Polynomial (ZMod 2)),
      s ^ 4 + Polynomial.X * v ^ 2 + Polynomial.X ^ 2 * u ^ 4 =
        s' ^ 4 + Polynomial.X * v' ^ 2 + Polynomial.X ^ 2 * u' ^ 4 →
      s = s' ∧ v = v' ∧ u = u') := by
  constructor
  · intro F
    set n := F.natDegree + 1
    set s₀ : Polynomial (ZMod 2) :=
      ∑ j ∈ Finset.range n, Polynomial.C (F.coeff (4 * j)) * Polynomial.X ^ j
    set v₀ : Polynomial (ZMod 2) :=
      ∑ j ∈ Finset.range n, Polynomial.C (F.coeff (2 * j + 1)) * Polynomial.X ^ j
    set u₀ : Polynomial (ZMod 2) :=
      ∑ j ∈ Finset.range n, Polynomial.C (F.coeff (4 * j + 2)) * Polynomial.X ^ j
    have hs4 : s₀ ^ 4 =
        ∑ j ∈ Finset.range n, Polynomial.C (F.coeff (4 * j)) * Polynomial.X ^ (4 * j) :=
      sum_pow_four n (fun j => F.coeff (4 * j)) Polynomial.X
    have hv2 : v₀ ^ 2 =
        ∑ j ∈ Finset.range n, Polynomial.C (F.coeff (2 * j + 1)) * Polynomial.X ^ (2 * j) :=
      sum_sq n (fun j => F.coeff (2 * j + 1)) Polynomial.X
    have hu4 : u₀ ^ 4 =
        ∑ j ∈ Finset.range n, Polynomial.C (F.coeff (4 * j + 2)) * Polynomial.X ^ (4 * j) :=
      sum_pow_four n (fun j => F.coeff (4 * j + 2)) Polynomial.X
    have hXv2 : Polynomial.X * v₀ ^ 2 =
        ∑ j ∈ Finset.range n, Polynomial.C (F.coeff (2 * j + 1)) * Polynomial.X ^ (2 * j + 1) := by
      rw [hv2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc Polynomial.X * (Polynomial.C (F.coeff (2 * j + 1)) * Polynomial.X ^ (2 * j))
          = Polynomial.C (F.coeff (2 * j + 1)) * (Polynomial.X * Polynomial.X ^ (2 * j)) := by ring
        _ = Polynomial.C (F.coeff (2 * j + 1)) * Polynomial.X ^ (2 * j + 1) := by rw [← pow_succ']
    have hX2u4 : Polynomial.X ^ 2 * u₀ ^ 4 =
        ∑ j ∈ Finset.range n, Polynomial.C (F.coeff (4 * j + 2)) * Polynomial.X ^ (4 * j + 2) := by
      rw [hu4, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc Polynomial.X ^ 2 * (Polynomial.C (F.coeff (4 * j + 2)) * Polynomial.X ^ (4 * j))
          = Polynomial.C (F.coeff (4 * j + 2)) * (Polynomial.X ^ 2 * Polynomial.X ^ (4 * j)) := by
            ring
        _ = Polynomial.C (F.coeff (4 * j + 2)) * Polynomial.X ^ (4 * j + 2) := by
            rw [← pow_add, add_comm 2 (4 * j)]
    have hFeq : F = s₀ ^ 4 + Polynomial.X * v₀ ^ 2 + Polynomial.X ^ 2 * u₀ ^ 4 := by
      rw [Polynomial.as_sum_range_C_mul_X_pow' F (Nat.lt_succ_self F.natDegree)]
      rw [hs4, hXv2, hX2u4]
      ext i
      rw [quartic_rhs_coeff n F i (Nat.lt_succ_self F.natDegree), trunc_coeff n F i]
    have hder : F.derivative = v₀ ^ 2 := by
      rw [hFeq, derivative_quartic]
    have hsdeg : s₀.natDegree ≤ F.natDegree / 4 := by
      have hsub : s₀ = ∑ j ∈ Finset.range (F.natDegree / 4 + 1),
          Polynomial.C (F.coeff (4 * j)) * Polynomial.X ^ j := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnj => ?_
        have hnj' : F.natDegree / 4 + 1 ≤ j := by
          rw [Finset.mem_range, not_lt] at hnj
          exact hnj
        have hgt : F.natDegree < 4 * j := by omega
        have h0 : F.coeff (4 * j) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
        simp [h0]
      rw [hsub]
      refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range (F.natDegree / 4 + 1)) _
        fun j hj => ?_
      refine le_trans (Polynomial.natDegree_C_mul_X_pow_le (a := F.coeff (4 * j)) (n := j)) ?_
      have hlt := Finset.mem_range.mp hj
      omega
    have hvdeg : v₀.natDegree ≤ (F.natDegree - 1) / 2 := by
      have hsub : v₀ = ∑ j ∈ Finset.range ((F.natDegree - 1) / 2 + 1),
          Polynomial.C (F.coeff (2 * j + 1)) * Polynomial.X ^ j := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnj => ?_
        have hnj' : (F.natDegree - 1) / 2 + 1 ≤ j := by
          rw [Finset.mem_range, not_lt] at hnj
          exact hnj
        have hgt : F.natDegree < 2 * j + 1 := by omega
        have h0 : F.coeff (2 * j + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
        simp [h0]
      rw [hsub]
      refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range ((F.natDegree - 1) / 2 + 1)) _
        fun j hj => ?_
      refine le_trans (Polynomial.natDegree_C_mul_X_pow_le (a := F.coeff (2 * j + 1)) (n := j)) ?_
      have hlt := Finset.mem_range.mp hj
      omega
    have hudeg : u₀.natDegree ≤ (F.natDegree - 2) / 4 := by
      have hsub : u₀ = ∑ j ∈ Finset.range ((F.natDegree - 2) / 4 + 1),
          Polynomial.C (F.coeff (4 * j + 2)) * Polynomial.X ^ j := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnj => ?_
        have hnj' : (F.natDegree - 2) / 4 + 1 ≤ j := by
          rw [Finset.mem_range, not_lt] at hnj
          exact hnj
        have hgt : F.natDegree < 4 * j + 2 := by omega
        have h0 : F.coeff (4 * j + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
        simp [h0]
      rw [hsub]
      refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range ((F.natDegree - 2) / 4 + 1)) _
        fun j hj => ?_
      refine le_trans (Polynomial.natDegree_C_mul_X_pow_le (a := F.coeff (4 * j + 2)) (n := j)) ?_
      have hlt := Finset.mem_range.mp hj
      omega
    exact ⟨s₀, v₀, u₀, hFeq, hder, hsdeg, hvdeg, hudeg⟩
  · intro s v u s' v' u' heq
    have hS4 : (s + s') ^ 4 = s ^ 4 + s' ^ 4 := by
      calc (s + s') ^ 4 = ((s + s') ^ 2) ^ 2 := by ring
        _ = (s ^ 2 + s' ^ 2) ^ 2 := by rw [char2_add_sq]
        _ = (s ^ 2) ^ 2 + (s' ^ 2) ^ 2 := by rw [char2_add_sq]
        _ = s ^ 4 + s' ^ 4 := by ring
    have hV2 : (v + v') ^ 2 = v ^ 2 + v' ^ 2 := char2_add_sq v v'
    have hU4 : (u + u') ^ 4 = u ^ 4 + u' ^ 4 := by
      calc (u + u') ^ 4 = ((u + u') ^ 2) ^ 2 := by ring
        _ = (u ^ 2 + u' ^ 2) ^ 2 := by rw [char2_add_sq]
        _ = (u ^ 2) ^ 2 + (u' ^ 2) ^ 2 := by rw [char2_add_sq]
        _ = u ^ 4 + u' ^ 4 := by ring
    have hq : (s + s') ^ 4 = Polynomial.X * (v + v') ^ 2 + Polynomial.X ^ 2 * (u + u') ^ 4 := by
      rw [hS4, hV2, hU4, mul_add, mul_add]
      have h2 : s ^ 4 + s' ^ 4 = (Polynomial.X * v ^ 2 + Polynomial.X ^ 2 * u ^ 4) +
          (Polynomial.X * v' ^ 2 + Polynomial.X ^ 2 * u' ^ 4) := by
        apply CharTwo.add_eq_zero.mp
        calc (s ^ 4 + s' ^ 4) + ((Polynomial.X * v ^ 2 + Polynomial.X ^ 2 * u ^ 4) +
              (Polynomial.X * v' ^ 2 + Polynomial.X ^ 2 * u' ^ 4))
            = (s ^ 4 + Polynomial.X * v ^ 2 + Polynomial.X ^ 2 * u ^ 4) +
              (s' ^ 4 + Polynomial.X * v' ^ 2 + Polynomial.X ^ 2 * u' ^ 4) := by ring
          _ = (s' ^ 4 + Polynomial.X * v' ^ 2 + Polynomial.X ^ 2 * u' ^ 4) +
              (s' ^ 4 + Polynomial.X * v' ^ 2 + Polynomial.X ^ 2 * u' ^ 4) := by rw [heq]
          _ = 0 := CharTwo.add_self_eq_zero _
      linear_combination h2
    obtain ⟨hS0, hV0, hU0⟩ := quartic_zero_of_eq (s + s') (v + v') (u + u') hq
    exact ⟨CharTwo.add_eq_zero.mp hS0, CharTwo.add_eq_zero.mp hV0, CharTwo.add_eq_zero.mp hU0⟩

/-! ### Task 5: small-degree truncation injectivity -/

/-- The truncation of a coefficient vector recovers that coefficient. -/
private lemma coeff_truncation {ts : ℕ} (d : Fin ts → ZMod 2) (i : Fin ts) :
    (∑ j : Fin ts, Polynomial.C (d j) * Polynomial.X ^ (j : ℕ)).coeff (i : ℕ) = d i := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hij : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
    simp [hij]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The truncation of a coefficient vector has degree at most `ts - 1`. -/
private lemma natDegree_truncation_le {ts : ℕ} (d : Fin ts → ZMod 2) :
    (∑ j : Fin ts, Polynomial.C (d j) * Polynomial.X ^ (j : ℕ)).natDegree ≤ ts - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ => ?_
  refine le_trans (Polynomial.natDegree_C_mul_X_pow_le (a := d j) (n := (j : ℕ))) ?_
  omega

/-- A filtered set with at most one element satisfying the predicate has cardinality at most one. -/
private lemma card_filter_le_one {α : Type} (s : Finset α) (q : α → Prop) [DecidablePred q]
    (h : ∀ a b, q a → q b → a = b) : (s.filter q).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  exact h a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

theorem F2tTruncationInjectivity :
    ∀ (ts : ℕ) (p β c u : Polynomial (ZMod 2)), ts < p.natDegree →
      (∀ (e e' : Fin ts → ZMod 2),
        p ∣ (β * u + c + ∑ i : Fin ts, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)) →
        p ∣ (β * u + c + ∑ i : Fin ts, Polynomial.C (e' i) * Polynomial.X ^ (i : ℕ)) →
        e = e') ∧
      (@Finset.filter (Fin ts → ZMod 2)
        (fun e : Fin ts → ZMod 2 =>
          p ∣ (β * u + c + ∑ i : Fin ts, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)))
        (Classical.decPred _) Finset.univ).card ≤ 1 := by
  intro ts p β c u hts
  have hmain : ∀ (e e' : Fin ts → ZMod 2),
      p ∣ (β * u + c + ∑ i : Fin ts, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)) →
      p ∣ (β * u + c + ∑ i : Fin ts, Polynomial.C (e' i) * Polynomial.X ^ (i : ℕ)) →
      e = e' := by
    intro e e' he he'
    have hq : p ∣ (∑ i : Fin ts, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)) -
        (∑ i : Fin ts, Polynomial.C (e' i) * Polynomial.X ^ (i : ℕ)) := by
      have h := dvd_sub he he'
      rwa [show (β * u + c + ∑ i : Fin ts, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)) -
          (β * u + c + ∑ i : Fin ts, Polynomial.C (e' i) * Polynomial.X ^ (i : ℕ)) =
          (∑ i : Fin ts, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)) -
          (∑ i : Fin ts, Polynomial.C (e' i) * Polynomial.X ^ (i : ℕ)) by ring] at h
    have hdeg : ((∑ i : Fin ts, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)) -
        (∑ i : Fin ts, Polynomial.C (e' i) * Polynomial.X ^ (i : ℕ))).natDegree ≤ ts - 1 :=
      le_trans (Polynomial.natDegree_sub_le _ _)
        (max_le (natDegree_truncation_le e) (natDegree_truncation_le e'))
    have hzero : (∑ i : Fin ts, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)) -
        (∑ i : Fin ts, Polynomial.C (e' i) * Polynomial.X ^ (i : ℕ)) = 0 := by
      rcases Nat.eq_zero_or_pos ts with rfl | hpos
      · simp
      · by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hq hne
        omega
    funext i
    have hi := congr_arg (fun q : Polynomial (ZMod 2) => q.coeff (i : ℕ)) hzero
    simp only [Polynomial.coeff_sub, coeff_truncation, Polynomial.coeff_zero, sub_eq_zero] at hi
    exact hi
  refine ⟨hmain, ?_⟩
  exact @card_filter_le_one (Fin ts → ZMod 2) Finset.univ
    (fun e : Fin ts → ZMod 2 =>
      p ∣ (β * u + c + ∑ i : Fin ts, Polynomial.C (e i) * Polynomial.X ^ (i : ℕ)))
    (Classical.decPred _) hmain

/-! ### Task 6: squarefree composite CRT orthogonality -/

/-- For a pairwise coprime family, the CRT idempotent attached to index `i` exists. -/
private lemma crt_idempotent_exists {r : ℕ} (P : Fin r → Polynomial (ZMod 2))
    (hcop : ∀ i j : Fin r, i ≠ j → IsCoprime (P i) (P j)) (i : Fin r) :
    ∃ e : Polynomial (ZMod 2), P i ∣ (e - 1) ∧ ∀ j : Fin r, j ≠ i → P j ∣ e := by
  have hM : IsCoprime (P i) (∏ j ∈ Finset.univ.erase i, P j) := by
    refine IsCoprime.prod_right fun j hj => ?_
    exact hcop i j (Finset.ne_of_mem_erase hj).symm
  obtain ⟨a, b, hab⟩ := hM
  refine ⟨b * ∏ j ∈ Finset.univ.erase i, P j, ?_, ?_⟩
  · have h1 : b * (∏ j ∈ Finset.univ.erase i, P j) - 1 = -(a * P i) := by linear_combination hab
    rw [h1]
    exact dvd_neg.mpr (dvd_mul_left (P i) a)
  · intro j hji
    have hjM : P j ∣ ∏ k ∈ Finset.univ.erase i, P k :=
      Finset.dvd_prod_of_mem P (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    exact dvd_mul_of_dvd_right hjM b

theorem F2tSquarefreeCrtOrthogonality :
    ∀ (r : ℕ) (P : Fin r → Polynomial (ZMod 2)),
      (∀ i j : Fin r, i ≠ j → IsCoprime (P i) (P j)) →
      ∃ e : Fin r → Polynomial (ZMod 2),
        (∀ i : Fin r, P i ∣ (e i - 1)) ∧
        (∀ i j : Fin r, i ≠ j → P i ∣ e j) ∧
        (∀ i j : Fin r, i ≠ j → (∏ k : Fin r, P k) ∣ e i * e j) ∧
        ((∏ k : Fin r, P k) ∣ (∑ i : Fin r, e i) - 1) := by
  intro r P hcop
  have hex : ∀ i : Fin r, ∃ e : Polynomial (ZMod 2),
      P i ∣ (e - 1) ∧ ∀ j : Fin r, j ≠ i → P j ∣ e := fun i => crt_idempotent_exists P hcop i
  choose e he1 he2 using hex
  have hpair : ∀ i j : Fin r, i ≠ j → (∏ k : Fin r, P k) ∣ e i * e j := by
    intro i j hij
    refine Finset.prod_dvd_of_coprime (t := Finset.univ) (s := P) ?_ ?_
    · intro k _ l _ hkl
      exact hcop k l hkl
    · intro k _
      by_cases hki : k = i
      · rw [hki]
        exact dvd_mul_of_dvd_right (he2 j i hij) (e i)
      · exact dvd_mul_of_dvd_left (he2 i k hki) (e j)
  refine ⟨e, he1, fun i j hij => he2 j i hij, hpair, ?_⟩
  refine Finset.prod_dvd_of_coprime (t := Finset.univ) (s := P) ?_ ?_
  · intro k _ l _ hkl
    exact hcop k l hkl
  · intro k _
    have hsplit : (∑ i : Fin r, e i) - 1 = (e k - 1) + ∑ i ∈ Finset.univ.erase k, e i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      ring
    rw [hsplit]
    refine dvd_add (he1 k) ?_
    exact Finset.dvd_sum fun i hi => he2 i k (Finset.ne_of_mem_erase hi).symm

end Conjectures.Goldbach

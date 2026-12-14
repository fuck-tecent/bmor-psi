import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.TypeIIReductionCubic

/-!
# Type II Bilinear Dispersion and 3D Large Sieve Variance (Heath-Brown 2001, Sections 11-13)

This module builds on `TypeIIReductionCubic` (Module 8F) and `LargeSieve3D` (Module 8E) to prove:
1. **3D Congruence-Class Excess Variance (`congClassExcess3`)**:
   Exact decomposition of the congruence-class diagonal minus the main term `(1 / q^3) ||∑ c_n||^2`
   into primitive rational frequencies `d | q, d >= 2`.
2. **Dyadic 3D Large Sieve Tail Bound (`sum_inv_cube_prim_tail_le`)**:
   For `1 <= Q0 <= Q` and `I` supported in `[-G, G]^3`,
   `∑_{d = Q0 + 1}^Q (1 / d^3) ∑_{a ∈ primModTriples d} ||trigPoly3 I c (a/d)||^2
     <= (512 * Q^3 + 8 * (4 * pi * G)^3 / Q0^3) * ∑_{n ∈ I} ||c n||^2`.
3. **Master 3D Large Sieve Variance Theorem (`sum_congClassExcess3_le`)**:
   Bounds `∑_{q = 1}^Q congClassExcess3 q I c` cleanly by the fixed-modulus small frequencies
   `2 <= d <= Q0` plus the closed-form 3D Large Sieve tail.
4. **Primitive Type II Bilinear Diagonal/Off-Diagonal Split (`typeII_prim_bilinear_split_le`)**:
   For primitive sets `U ⊆ [-B, B]^3` and `V` of primitive vectors, bounds the squared bilinear sum
   by `(∑ ||c a||^2) * (2 * (2*B + 1)^2 * ∑ ||f b||^2 + Re ∑_{b1 × b2 ≠ 0} f b1 * conj(f b2) * N_U(b1, b2))`
   where `N_U(b1, b2) <= 2` and vanishes whenever `max(|v1|, |v2|, |v3|) > B * gcd3(v)` for `v = b1 × b2`.
-/

namespace HeathBrown2001

noncomputable section

/-! ### 1. Elementary Algebraic & Series Bounds -/

/-- For `x, y >= 0`, `(x + y)^3 <= 4 * (x^3 + y^3)`. -/
lemma sum_cube_le_four_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
  have hsq : 0 ≤ (x + y) * (x - y) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

/-- Elementary telescoping bound: `∑_{k = 1}^M 1 / k^3 <= 2`. -/
lemma sum_inv_cube_le_two (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / ((k : ℝ) ^ 3) ≤ 2 := by
  induction M with
  | zero =>
    simp
  | succ m _ =>
    have htele : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 3) ≤ 2 - 1 / (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ r ih =>
        by_cases hr : r = 0
        · subst hr
          norm_num
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
          have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnot : r + 1 ∉ Finset.Icc 1 r := by
            simp only [Finset.mem_Icc]
            omega
          rw [hIcc, Finset.sum_insert hnot]
          have hih := ih hr1
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
          have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
          have hstep : (1 : ℝ) / (((r + 1 : ℕ) : ℝ) ^ 3) ≤
              1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
            have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            have hden : 0 < (r : ℝ) * ((r : ℝ) + 1) ^ 3 := by positivity
            rw [div_sub_div _ _ hr_pos.ne' (by linarith)]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
            nlinarith
          linarith
    have h1 := htele (m + 1) (by omega)
    have hpos : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    linarith

/-- Geometric sum of `8^j` for `j < K`: `∑_{j < K} 8^j = (8^K - 1) / 7`. -/
lemma sum_pow_eight (K : ℕ) :
    7 * ∑ j ∈ Finset.range K, (8 : ℝ) ^ j = (8 : ℝ) ^ K - 1 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Geometric sum of `(1/8)^j` for `j < K` is bounded by `8 / 7 <= 2`. -/
lemma sum_inv_pow_eight_le_two (K : ℕ) :
    ∑ j ∈ Finset.range K, (1 : ℝ) / ((8 : ℝ) ^ j) ≤ 2 := by
  have hgeom : (7 / 8 : ℝ) * ∑ j ∈ Finset.range K, (1 : ℝ) / ((8 : ℝ) ^ j) =
      1 - (1 : ℝ) / ((8 : ℝ) ^ K) := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      have h8k : (8 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      field_simp [h8k]
      ring
  have hnn : (0 : ℝ) ≤ 1 / ((8 : ℝ) ^ K) := by positivity
  linarith

/-! ### 2. 3D Congruence-Class Excess Variance Identity -/

/-- Exact characterization of `primModTriples 1`: it is the singleton `{(0, 0, 0)}`. -/
lemma primModTriples_one : primModTriples 1 = {(0, 0, 0)} := by
  ext a
  rw [mem_primModTriples, Finset.mem_singleton]
  rcases a with ⟨x, y, z⟩
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨hx, hy, hz, _⟩
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, by simp⟩

/-- `trigPoly3` evaluated at `(0, 0, 0)` is simply `∑ n ∈ I, c n`. -/
lemma trigPoly3_zero (I : Finset Vec3Z) (c : Vec3Z → ℂ) :
    trigPoly3 I c (0, 0, 0) = ∑ n ∈ I, c n := by
  unfold trigPoly3
  refine Finset.sum_congr rfl fun n _ => ?_
  have h0 : (0 : ℝ) * (n.1 : ℝ) + (0 : ℝ) * (n.2.1 : ℝ) + (0 : ℝ) * (n.2.2 : ℝ) = 0 := by ring
  rw [h0]
  have he0 : eChar 0 = 1 := by
    unfold eChar
    simp
  rw [he0, mul_one]

/-- 3D congruence-class diagonal sum for modulus `q`:
    `Re(∑_{n1, n2 ∈ I, n1 ≡ n2 (mod q)} c n1 * conj(c n2))`. -/
def congClassDiag3 (q : ℕ) (I : Finset Vec3Z) (c : Vec3Z → ℂ) : ℝ :=
  (∑ n1 ∈ I, ∑ n2 ∈ I.filter (fun n2 =>
      (q : ℤ) ∣ (n1.1 - n2.1) ∧ (q : ℤ) ∣ (n1.2.1 - n2.2.1) ∧ (q : ℤ) ∣ (n1.2.2 - n2.2.2)),
    c n1 * starRingEnd ℂ (c n2)).re

/-- Excess 3D congruence-class variance for modulus `q`:
    `congClassDiag3 q I c - (1 / q^3) * ||∑_{n ∈ I} c n||^2`. -/
def congClassExcess3 (q : ℕ) (I : Finset Vec3Z) (c : Vec3Z → ℂ) : ℝ :=
  congClassDiag3 q I c - (1 / ((q : ℝ) ^ 3)) * ‖∑ n ∈ I, c n‖ ^ 2

/-- **Exact Divisor Decomposition of 3D Congruence-Class Excess Variance**:
    For every `q >= 1`,
    `congClassExcess3 q I c = (1 / q^3) * ∑_{d | q, 2 <= d} ∑_{a ∈ primModTriples d} ||trigPoly3 I c (a/d)||^2`. -/
theorem congClassExcess3_eq_sum_divisors {q : ℕ} (hq : 1 ≤ q) (I : Finset Vec3Z) (c : Vec3Z → ℂ) :
    congClassExcess3 q I c =
      (1 / ((q : ℝ) ^ 3)) *
        ∑ d ∈ q.divisors.filter (fun d => 2 ≤ d), ∑ a ∈ primModTriples d,
          ‖trigPoly3 I c ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2 := by
  have hsq := sum_sq_congruence_classes_3d hq I c
  have hdec := sum_cube_eq_sum_divisors_prim hq
    (fun x => ‖trigPoly3 I c x‖ ^ 2)
  have h1mem : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd q, by omega⟩
  have hsplit : q.divisors = insert 1 (q.divisors.filter (fun d => 2 ≤ d)) := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · intro hd
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · right
        have hd0 : d ≠ 0 := fun h0 => by rw [h0] at hd; exact hd.2 (zero_dvd_iff.mp hd.1)
        exact ⟨hd, by omega⟩
    · rintro (rfl | ⟨hd, _⟩)
      · exact ⟨one_dvd q, by omega⟩
      · exact hd
  have h1not : 1 ∉ q.divisors.filter (fun d => 2 ≤ d) := by
    simp only [Finset.mem_filter]
    omega
  have hterm1 :
      ∑ a ∈ primModTriples 1,
        ‖trigPoly3 I c ((a.1 : ℝ) / (1 : ℝ), (a.2.1 : ℝ) / (1 : ℝ), (a.2.2 : ℝ) / (1 : ℝ))‖ ^ 2 =
      ‖∑ n ∈ I, c n‖ ^ 2 := by
    rw [primModTriples_one, Finset.sum_singleton]
    simp only [Nat.cast_zero, zero_div]
    rw [trigPoly3_zero]
  have hq3_ne : ((q : ℝ) ^ 3) ≠ 0 := by positivity
  have htot : ((q : ℝ) ^ 3) * congClassDiag3 q I c =
      ‖∑ n ∈ I, c n‖ ^ 2 +
        ∑ d ∈ q.divisors.filter (fun d => 2 ≤ d), ∑ a ∈ primModTriples d,
          ‖trigPoly3 I c ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2 := by
    unfold congClassDiag3
    rw [← hsq, hdec]
    conv_lhs => rw [hsplit]
    rw [Finset.sum_insert h1not]
    simp only [Nat.cast_one]
    rw [hterm1]
  unfold congClassExcess3
  have hdiag : congClassDiag3 q I c =
      (1 / ((q : ℝ) ^ 3)) * ‖∑ n ∈ I, c n‖ ^ 2 +
        (1 / ((q : ℝ) ^ 3)) *
          ∑ d ∈ q.divisors.filter (fun d => 2 ≤ d), ∑ a ∈ primModTriples d,
            ‖trigPoly3 I c ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2 := by
    field_simp [hq3_ne]
    linarith [htot]
  linarith

/-- Nonnegativity of `congClassExcess3 q I c` for all `q >= 1`. -/
lemma congClassExcess3_nonneg {q : ℕ} (hq : 1 ≤ q) (I : Finset Vec3Z) (c : Vec3Z → ℂ) :
    0 ≤ congClassExcess3 q I c := by
  rw [congClassExcess3_eq_sum_divisors hq I c]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ### 3. Dyadic 3D Large Sieve Tail Bound and Master Variance Inequality (Section 13) -/

/-- **Dyadic 3D Large Sieve Tail Bound (Heath-Brown Section 13)**:
    For any `1 <= Q0 <= Q`, `G >= 0`, and `I` inside `[-G, G]^3`,
    `∑_{d = Q0 + 1}^Q (1 / d^3) ∑_{a ∈ primModTriples d} ||trigPoly3 I c (a/d)||^2
      <= (512 * Q^3 + 8 * (4 * pi * G)^3 / Q0^3) * ∑_{n ∈ I} ||c n||^2`. -/
theorem sum_inv_cube_prim_tail_le (I : Finset Vec3Z) (c : Vec3Z → ℂ)
    {G : ℝ} (hG : 0 ≤ G)
    (hI : ∀ n ∈ I, |(n.1 : ℝ)| ≤ G ∧ |(n.2.1 : ℝ)| ≤ G ∧ |(n.2.2 : ℝ)| ≤ G)
    {Q0 Q : ℕ} (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q) :
    ∑ d ∈ Finset.Icc (Q0 + 1) Q, (1 / ((d : ℝ) ^ 3)) *
        ∑ a ∈ primModTriples d,
          ‖trigPoly3 I c ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2 ≤
      (512 * (Q : ℝ) ^ 3 + 8 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
        ∑ n ∈ I, ‖c n‖ ^ 2 := by
  set L2 : ℝ := ∑ n ∈ I, ‖c n‖ ^ 2
  have hL2 : 0 ≤ L2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Choose `K` minimal (or simply `K = Q`) with `Q < 2^K * Q0`.
  -- More precisely, collect dyadic indices `j` such that `2^j * Q0 < Q`.
  let J : Finset ℕ := (Finset.range (Q + 1)).filter (fun j => 2 ^ j * Q0 < Q)
  let block : ℕ → Finset ℕ := fun j => Finset.Icc (2 ^ j * Q0 + 1) (min (2 ^ (j + 1) * Q0) Q)
  -- Every `d ∈ [Q0 + 1, Q]` lies in some dyadic block `block j` with `j ∈ J`.
  have hcover : Finset.Icc (Q0 + 1) Q ⊆ J.biUnion block := by
    intro d hd
    have hd' := Finset.mem_Icc.mp hd
    -- Let `j = Nat.log 2 ((d - 1) / Q0)`.
    set m : ℕ := (d - 1) / Q0
    have hm_pos : 1 ≤ m := Nat.div_pos (by omega) hQ0
    set j : ℕ := Nat.log 2 m
    have hj_le : 2 ^ j ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hj_lt : m < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hlo : 2 ^ j * Q0 ≤ d - 1 := by
      calc 2 ^ j * Q0 ≤ m * Q0 := Nat.mul_le_mul_right Q0 hj_le
        _ ≤ d - 1 := Nat.div_mul_le_self (d - 1) Q0
    have hhi : d - 1 < 2 ^ (j + 1) * Q0 := by
      have hm1 : (d - 1) < (m + 1) * Q0 := by
        have hrem := Nat.div_add_mod (d - 1) Q0
        have hmod := Nat.mod_lt (d - 1) hQ0
        have : m * Q0 + (d - 1) % Q0 = d - 1 := by
          dsimp only [m]; rw [mul_comm]; exact hrem
        nlinarith
      have : m + 1 ≤ 2 ^ (j + 1) := hj_lt
      calc d - 1 < (m + 1) * Q0 := hm1
        _ ≤ 2 ^ (j + 1) * Q0 := Nat.mul_le_mul_right Q0 this
    have hj_ltQ : j < Q + 1 := by
      have hpow : j < 2 ^ j := Nat.lt_two_pow_self
      have h2j : 2 ^ j ≤ 2 ^ j * Q0 := Nat.le_mul_of_pos_right _ hQ0
      omega
    refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_ltQ, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, le_min (by omega) hd'.2⟩
  -- Bound the tail sum by the sum over dyadic blocks.
  set f : ℕ → ℝ := fun d => (1 / ((d : ℝ) ^ 3)) *
    ∑ a ∈ primModTriples d,
      ‖trigPoly3 I c ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2
  have hf_nn : ∀ d, 0 ≤ f d := fun d =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hblock_disj : Set.PairwiseDisjoint (J : Set ℕ) block := by
    intro j1 _ j2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro d hd1 hd2
    have h1 := Finset.mem_Icc.mp hd1
    have h2 := Finset.mem_Icc.mp hd2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (j1 + 1) ≤ 2 ^ j2 := Nat.pow_le_pow_right (by norm_num) hlt
      have hmul : 2 ^ (j1 + 1) * Q0 ≤ 2 ^ j2 * Q0 := Nat.mul_le_mul_right Q0 hpow
      have hmin : min (2 ^ (j1 + 1) * Q0) Q ≤ 2 ^ (j1 + 1) * Q0 := min_le_left _ _
      omega
    · have hpow : 2 ^ (j2 + 1) ≤ 2 ^ j1 := Nat.pow_le_pow_right (by norm_num) hgt
      have hmul : 2 ^ (j2 + 1) * Q0 ≤ 2 ^ j1 * Q0 := Nat.mul_le_mul_right Q0 hpow
      have hmin : min (2 ^ (j2 + 1) * Q0) Q ≤ 2 ^ (j2 + 1) * Q0 := min_le_left _ _
      omega
  have hsub_le : ∑ d ∈ Finset.Icc (Q0 + 1) Q, f d ≤ ∑ j ∈ J, ∑ d ∈ block j, f d := by
    calc ∑ d ∈ Finset.Icc (Q0 + 1) Q, f d
        ≤ ∑ d ∈ J.biUnion block, f d :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun d _ _ => hf_nn d)
      _ = ∑ j ∈ J, ∑ d ∈ block j, f d :=
          Finset.sum_biUnion hblock_disj
  -- Bound each dyadic block via `large_sieve_3d_primitive_range`.
  have hblock : ∀ j ∈ J, ∑ d ∈ block j, f d ≤
      (256 * ((2 ^ j * Q0 : ℕ) : ℝ) ^ 3 +
        4 * (4 * Real.pi * G) ^ 3 / (((2 ^ j * Q0 : ℕ) : ℝ) ^ 3)) * L2 := by
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    set D : ℕ := 2 ^ j * Q0
    have hD_pos : 1 ≤ D := Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hQ0
    have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hupper_pos : 1 ≤ min (2 ^ (j + 1) * Q0) Q := by
      have : 2 ^ j * Q0 ≤ 2 ^ (j + 1) * Q0 :=
        Nat.mul_le_mul_right Q0 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
      omega
    have hstep1 : ∑ d ∈ block j, f d ≤
        (1 / ((D : ℝ) ^ 3)) * ∑ d ∈ block j, ∑ a ∈ primModTriples d,
          ‖trigPoly3 I c ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd' := Finset.mem_Icc.mp hd
      have hDd : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show D ≤ d by omega)
      have hpow : (D : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ hDR_pos.le hDd 3
      have hinv : (1 : ℝ) / ((d : ℝ) ^ 3) ≤ 1 / ((D : ℝ) ^ 3) :=
        one_div_le_one_div_of_le (by positivity) hpow
      exact mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hls := large_sieve_3d_primitive_range I c hG hI D (min (2 ^ (j + 1) * Q0) Q) hupper_pos
    have hmin_le : ((min (2 ^ (j + 1) * Q0) Q : ℕ) : ℝ) ≤ 2 * (D : ℝ) := by
      have hnat : min (2 ^ (j + 1) * Q0) Q ≤ 2 * D := by
        have : 2 ^ (j + 1) * Q0 = 2 * D := by
          dsimp only [D]; rw [pow_succ]; ring
        omega
      exact_mod_cast hnat
    have hls2 :
        (((min (2 ^ (j + 1) * Q0) Q : ℕ) : ℝ) ^ 2 + 4 * Real.pi * G) ^ 3 ≤
          ((2 * (D : ℝ)) ^ 2 + 4 * Real.pi * G) ^ 3 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      have hsq : ((min (2 ^ (j + 1) * Q0) Q : ℕ) : ℝ) ^ 2 ≤ (2 * (D : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hmin_le 2
      linarith
    have hcube : ((2 * (D : ℝ)) ^ 2 + 4 * Real.pi * G) ^ 3 ≤
        4 * (((2 * (D : ℝ)) ^ 2) ^ 3 + (4 * Real.pi * G) ^ 3) :=
      sum_cube_le_four_mul (by positivity) (by positivity)
    have hcomb : (1 / ((D : ℝ) ^ 3)) * (4 * (((2 * (D : ℝ)) ^ 2) ^ 3 + (4 * Real.pi * G) ^ 3)) =
        256 * (D : ℝ) ^ 3 + 4 * (4 * Real.pi * G) ^ 3 / ((D : ℝ) ^ 3) := by
      have hD3 : (D : ℝ) ^ 3 ≠ 0 := by positivity
      field_simp [hD3]
      ring
    calc ∑ d ∈ block j, f d
        ≤ (1 / ((D : ℝ) ^ 3)) * (((min (2 ^ (j + 1) * Q0) Q : ℕ) : ℝ) ^ 2 + 4 * Real.pi * G) ^ 3 * L2 := by
          rw [mul_assoc]
          exact hstep1.trans (mul_le_mul_of_nonneg_left hls (by positivity))
      _ ≤ (1 / ((D : ℝ) ^ 3)) * ((2 * (D : ℝ)) ^ 2 + 4 * Real.pi * G) ^ 3 * L2 := by
          gcongr
      _ ≤ (1 / ((D : ℝ) ^ 3)) * (4 * (((2 * (D : ℝ)) ^ 2) ^ 3 + (4 * Real.pi * G) ^ 3)) * L2 := by
          gcongr
      _ = (256 * (D : ℝ) ^ 3 + 4 * (4 * Real.pi * G) ^ 3 / ((D : ℝ) ^ 3)) * L2 := by
          rw [hcomb]
  -- Sum the dyadic bounds over `J`.
  have hsumJ : ∑ j ∈ J, ∑ d ∈ block j, f d ≤
      (256 * (∑ j ∈ J, ((2 ^ j * Q0 : ℕ) : ℝ) ^ 3) +
        4 * (4 * Real.pi * G) ^ 3 * (∑ j ∈ J, 1 / (((2 ^ j * Q0 : ℕ) : ℝ) ^ 3))) * L2 := by
    have h1 : ∑ j ∈ J, ∑ d ∈ block j, f d ≤
        ∑ j ∈ J, (256 * ((2 ^ j * Q0 : ℕ) : ℝ) ^ 3 +
          4 * (4 * Real.pi * G) ^ 3 / (((2 ^ j * Q0 : ℕ) : ℝ) ^ 3)) * L2 :=
      Finset.sum_le_sum hblock
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hdiv : ∑ j ∈ J, 4 * (4 * Real.pi * G) ^ 3 / (((2 ^ j * Q0 : ℕ) : ℝ) ^ 3) =
        4 * (4 * Real.pi * G) ^ 3 * ∑ j ∈ J, 1 / (((2 ^ j * Q0 : ℕ) : ℝ) ^ 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rwa [hdiv] at h1
  -- Bound the two geometric sums over `J`.
  have hgeom1 : ∑ j ∈ J, ((2 ^ j * Q0 : ℕ) : ℝ) ^ 3 ≤ 2 * (Q : ℝ) ^ 3 := by
    by_cases hJemp : J = ∅
    · rw [hJemp, Finset.sum_empty]; positivity
    · have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJemp
      set jmax : ℕ := J.max' hJne
      have hjmax_mem : jmax ∈ J := Finset.max'_mem J hJne
      have hjmax_lt : 2 ^ jmax * Q0 < Q := (Finset.mem_filter.mp hjmax_mem).2
      have hJsub : J ⊆ Finset.range (jmax + 1) := by
        intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' J j hj))
      have hle1 : ∑ j ∈ J, ((2 ^ j * Q0 : ℕ) : ℝ) ^ 3 ≤
          ∑ j ∈ Finset.range (jmax + 1), ((2 ^ j * Q0 : ℕ) : ℝ) ^ 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg hJsub (fun _ _ _ => by positivity)
      have hrew : ∑ j ∈ Finset.range (jmax + 1), ((2 ^ j * Q0 : ℕ) : ℝ) ^ 3 =
          ((Q0 : ℝ) ^ 3) * ∑ j ∈ Finset.range (jmax + 1), (8 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        rw [mul_pow, ← pow_mul, mul_comm j 3, pow_mul]
        norm_num
        ring
      have h8 := sum_pow_eight (jmax + 1)
      have hsum8 : ∑ j ∈ Finset.range (jmax + 1), (8 : ℝ) ^ j ≤ (8 / 7 : ℝ) * (8 : ℝ) ^ jmax := by
        rw [pow_succ] at h8
        linarith
      have hQ0_le : ((Q0 : ℝ) ^ 3) * (8 : ℝ) ^ jmax ≤ (Q : ℝ) ^ 3 := by
        have hnat : ((2 ^ jmax * Q0 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hjmax_lt.le
        have hpow : ((2 ^ jmax * Q0 : ℕ) : ℝ) ^ 3 ≤ (Q : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hnat 3
        have heq : ((2 ^ jmax * Q0 : ℕ) : ℝ) ^ 3 = ((Q0 : ℝ) ^ 3) * (8 : ℝ) ^ jmax := by
          push_cast
          rw [mul_pow, ← pow_mul, mul_comm jmax 3, pow_mul]
          norm_num
          ring
        linarith
      calc ∑ j ∈ J, ((2 ^ j * Q0 : ℕ) : ℝ) ^ 3
          ≤ ((Q0 : ℝ) ^ 3) * ∑ j ∈ Finset.range (jmax + 1), (8 : ℝ) ^ j := by
            rw [← hrew]; exact hle1
        _ ≤ ((Q0 : ℝ) ^ 3) * ((8 / 7 : ℝ) * (8 : ℝ) ^ jmax) :=
            mul_le_mul_of_nonneg_left hsum8 (by positivity)
        _ = (8 / 7 : ℝ) * (((Q0 : ℝ) ^ 3) * (8 : ℝ) ^ jmax) := by ring
        _ ≤ (8 / 7 : ℝ) * (Q : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hQ0_le (by norm_num)
        _ ≤ 2 * (Q : ℝ) ^ 3 := by nlinarith [pow_nonneg (Nat.cast_nonneg Q : (0 : ℝ) ≤ (Q : ℝ)) 3]
  have hgeom2 : ∑ j ∈ J, (1 : ℝ) / (((2 ^ j * Q0 : ℕ) : ℝ) ^ 3) ≤ 2 / ((Q0 : ℝ) ^ 3) := by
    have hJsub : J ⊆ Finset.range (Q + 1) := Finset.filter_subset _ _
    have hle1 : ∑ j ∈ J, (1 : ℝ) / (((2 ^ j * Q0 : ℕ) : ℝ) ^ 3) ≤
        ∑ j ∈ Finset.range (Q + 1), (1 : ℝ) / (((2 ^ j * Q0 : ℕ) : ℝ) ^ 3) :=
      Finset.sum_le_sum_of_subset_of_nonneg hJsub (fun _ _ _ => by positivity)
    have hrew : ∑ j ∈ Finset.range (Q + 1), (1 : ℝ) / (((2 ^ j * Q0 : ℕ) : ℝ) ^ 3) =
        (1 / ((Q0 : ℝ) ^ 3)) * ∑ j ∈ Finset.range (Q + 1), (1 : ℝ) / ((8 : ℝ) ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      rw [mul_pow, ← pow_mul, mul_comm j 3, pow_mul]
      norm_num
    calc ∑ j ∈ J, (1 : ℝ) / (((2 ^ j * Q0 : ℕ) : ℝ) ^ 3)
        ≤ (1 / ((Q0 : ℝ) ^ 3)) * ∑ j ∈ Finset.range (Q + 1), (1 : ℝ) / ((8 : ℝ) ^ j) := by
          rw [← hrew]; exact hle1
      _ ≤ (1 / ((Q0 : ℝ) ^ 3)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_pow_eight_le_two (Q + 1)) (by positivity)
      _ = 2 / ((Q0 : ℝ) ^ 3) := by ring
  have hcoeff :
      256 * (∑ j ∈ J, ((2 ^ j * Q0 : ℕ) : ℝ) ^ 3) +
        4 * (4 * Real.pi * G) ^ 3 * (∑ j ∈ J, 1 / (((2 ^ j * Q0 : ℕ) : ℝ) ^ 3)) ≤
      512 * (Q : ℝ) ^ 3 + 8 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3) := by
    have h1 : 256 * (∑ j ∈ J, ((2 ^ j * Q0 : ℕ) : ℝ) ^ 3) ≤ 512 * (Q : ℝ) ^ 3 := by linarith
    have h2 : 4 * (4 * Real.pi * G) ^ 3 * (∑ j ∈ J, 1 / (((2 ^ j * Q0 : ℕ) : ℝ) ^ 3)) ≤
        8 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3) := by
      have hm := mul_le_mul_of_nonneg_left hgeom2 (by positivity : (0 : ℝ) ≤ 4 * (4 * Real.pi * G) ^ 3)
      calc 4 * (4 * Real.pi * G) ^ 3 * ∑ j ∈ J, 1 / (((2 ^ j * Q0 : ℕ) : ℝ) ^ 3)
          ≤ 4 * (4 * Real.pi * G) ^ 3 * (2 / ((Q0 : ℝ) ^ 3)) := hm
        _ = 8 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3) := by ring
    linarith
  exact (hsub_le.trans hsumJ).trans (mul_le_mul_of_nonneg_right hcoeff hL2)

/-- **Master 3D Large Sieve Variance Bound (Heath-Brown 2001, Section 13)**:
    For any `1 <= Q0 <= Q`, `G >= 0`, and `I` inside `[-G, G]^3`,
    `∑_{q = 1}^Q congClassExcess3 q I c` is bounded by twice the small-modulus frequencies
    `2 <= d <= Q0` plus `(1024 * Q^3 + 16 * (4 * pi * G)^3 / Q0^3) * ∑_{n ∈ I} ||c n||^2`. -/
theorem sum_congClassExcess3_le (I : Finset Vec3Z) (c : Vec3Z → ℂ)
    {G : ℝ} (hG : 0 ≤ G)
    (hI : ∀ n ∈ I, |(n.1 : ℝ)| ≤ G ∧ |(n.2.1 : ℝ)| ≤ G ∧ |(n.2.2 : ℝ)| ≤ G)
    {Q0 Q : ℕ} (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q I c ≤
      2 * (∑ d ∈ Finset.Icc 2 Q0, (1 / ((d : ℝ) ^ 3)) *
          ∑ a ∈ primModTriples d,
            ‖trigPoly3 I c ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2) +
      (1024 * (Q : ℝ) ^ 3 + 16 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
        ∑ n ∈ I, ‖c n‖ ^ 2 := by
  set S : ℕ → ℝ := fun d => ∑ a ∈ primModTriples d,
    ‖trigPoly3 I c ((a.1 : ℝ) / (d : ℝ), (a.2.1 : ℝ) / (d : ℝ), (a.2.2 : ℝ) / (d : ℝ))‖ ^ 2
  have hS_nn : ∀ d, 0 ≤ S d := fun d => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Rewrite LHS by `congClassExcess3_eq_sum_divisors` and interchange `q` and `d`.
  have hlhs : ∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q I c =
      ∑ d ∈ Finset.Icc 2 Q,
        (∑ k ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / ((k : ℝ) ^ 3)) * ((1 / ((d : ℝ) ^ 3)) * S d) := by
    have h1 : ∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q I c =
        ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ Finset.Icc 2 Q,
          if d ∣ q then (1 / ((q : ℝ) ^ 3)) * S d else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
      rw [congClassExcess3_eq_sum_divisors hq1 I c, Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdq, _⟩, hd2⟩
        exact ⟨⟨hd2, (Nat.le_of_dvd (by omega) hdq).trans hqQ⟩, hdq⟩
      · rintro ⟨⟨hd2, _⟩, hdq⟩
        exact ⟨⟨hdq, by omega⟩, hd2⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_bij (fun q _ => q / d) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
      exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hq.2) (by omega), Nat.div_le_div_right hq.1.2⟩
    · intro q1 hq1 q2 hq2 heq
      have h1' := (Finset.mem_filter.mp hq1).2
      have h2' := (Finset.mem_filter.mp hq2).2
      calc q1 = d * (q1 / d) := (Nat.mul_div_cancel' h1').symm
        _ = d * (q2 / d) := by rw [heq]
        _ = q2 := Nat.mul_div_cancel' h2'
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      refine ⟨d * k, ?_, Nat.mul_div_cancel_left k (by omega)⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d k⟩
      have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hk'.2
      linarith
    · intro q hq
      have hdq := (Finset.mem_filter.mp hq).2
      have hmul : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
      have hcast : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by exact_mod_cast hmul
      rw [hcast, mul_pow]
      ring
  -- Bound the inner `k`-sum by `2` via `sum_inv_cube_le_two`.
  have hle2 : ∑ q ∈ Finset.Icc 1 Q, congClassExcess3 q I c ≤
      2 * ∑ d ∈ Finset.Icc 2 Q, (1 / ((d : ℝ) ^ 3)) * S d := by
    rw [hlhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    exact mul_le_mul_of_nonneg_right (sum_inv_cube_le_two (Q / d))
      (mul_nonneg (by positivity) (hS_nn d))
  -- Split `d ∈ [2, Q]` into `[2, Q0]` and `[Q0 + 1, Q]`.
  have hsplit : Finset.Icc 2 Q = Finset.Icc 2 Q0 ∪ Finset.Icc (Q0 + 1) Q := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 2 Q0) (Finset.Icc (Q0 + 1) Q) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    have h1' := Finset.mem_Icc.mp h1
    have h2' := Finset.mem_Icc.mp h2
    omega
  rw [hsplit, Finset.sum_union hdisj, mul_add] at hle2
  have htail := sum_inv_cube_prim_tail_le I c hG hI hQ0 hQ0Q
  have htail2 : 2 * ∑ d ∈ Finset.Icc (Q0 + 1) Q, (1 / ((d : ℝ) ^ 3)) * S d ≤
      (1024 * (Q : ℝ) ^ 3 + 16 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
        ∑ n ∈ I, ‖c n‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 2)
    calc 2 * ∑ d ∈ Finset.Icc (Q0 + 1) Q, (1 / ((d : ℝ) ^ 3)) * S d
        ≤ 2 * ((512 * (Q : ℝ) ^ 3 + 8 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
            ∑ n ∈ I, ‖c n‖ ^ 2) := h
      _ = (1024 * (Q : ℝ) ^ 3 + 16 * (4 * Real.pi * G) ^ 3 / ((Q0 : ℝ) ^ 3)) *
            ∑ n ∈ I, ‖c n‖ ^ 2 := by ring
  linarith

/-! ### 4. Primitive Type II Bilinear Diagonal/Off-Diagonal Split (Section 11) -/

/-- `L^∞` norm of `v : Vec3Z` as a natural number. -/
def vec3InfNorm (v : Vec3Z) : ℕ :=
  max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs)

/-- Number of vectors in `[-B, B]^3` orthogonal to a nonzero vector `b` is at most `(2*B + 1)^2`. -/
lemma card_orthog_single_box_le (U : Finset Vec3Z) (B : ℕ)
    (hU : ∀ a ∈ U, vec3InfNorm a ≤ B) {b : Vec3Z} (hb : b ≠ (0, 0, 0)) :
    (U.filter fun a => dot3 a b = 0).card ≤ (2 * B + 1) ^ 2 := by
  set S := U.filter fun a => dot3 a b = 0
  set I := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hIcard : I.card = 2 * B + 1 := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  have hmem : ∀ a ∈ S, a.1 ∈ I ∧ a.2.1 ∈ I ∧ a.2.2 ∈ I := by
    intro a ha
    have hinf := hU a (Finset.mem_filter.mp ha).1
    unfold vec3InfNorm at hinf
    have h1 : a.1.natAbs ≤ B := le_trans (le_max_left _ _) hinf
    have h2 : a.2.1.natAbs ≤ B := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hinf)
    have h3 : a.2.2.natAbs ≤ B := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hinf)
    dsimp only [I]
    simp only [Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  by_cases hb1 : b.1 ≠ 0
  · have hinj : Set.InjOn (fun a : Vec3Z => (a.2.1, a.2.2)) (S : Set Vec3Z) := by
      intro a1 ha1 a2 ha2 heq
      simp only [Prod.mk.injEq] at heq
      have hdot1 : dot3 a1 b = 0 := (Finset.mem_filter.mp ha1).2
      have hdot2 : dot3 a2 b = 0 := (Finset.mem_filter.mp ha2).2
      unfold dot3 at hdot1 hdot2
      have h1eq : a1.1 * b.1 = a2.1 * b.1 := by
        rw [heq.1, heq.2] at hdot1
        linarith
      have hx1 : a1.1 = a2.1 := mul_right_cancel₀ hb1 h1eq
      rcases a1 with ⟨x1, y1, z1⟩
      rcases a2 with ⟨x2, y2, z2⟩
      simp only [Prod.mk.injEq] at hx1 heq ⊢
      exact ⟨hx1, heq.1, heq.2⟩
    have hsub : S.image (fun a : Vec3Z => (a.2.1, a.2.2)) ⊆ I ×ˢ I := by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨(hmem a ha).2.1, (hmem a ha).2.2⟩
    calc S.card = (S.image (fun a : Vec3Z => (a.2.1, a.2.2))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (I ×ˢ I).card := Finset.card_le_card hsub
      _ = (2 * B + 1) ^ 2 := by rw [Finset.card_product, hIcard, sq]
  · push Not at hb1
    by_cases hb2 : b.2.1 ≠ 0
    · have hinj : Set.InjOn (fun a : Vec3Z => (a.1, a.2.2)) (S : Set Vec3Z) := by
        intro a1 ha1 a2 ha2 heq
        simp only [Prod.mk.injEq] at heq
        have hdot1 : dot3 a1 b = 0 := (Finset.mem_filter.mp ha1).2
        have hdot2 : dot3 a2 b = 0 := (Finset.mem_filter.mp ha2).2
        unfold dot3 at hdot1 hdot2
        have h2eq : a1.2.1 * b.2.1 = a2.2.1 * b.2.1 := by
          rw [hb1] at hdot1 hdot2
          rw [heq.2] at hdot1
          linarith
        have hy1 : a1.2.1 = a2.2.1 := mul_right_cancel₀ hb2 h2eq
        rcases a1 with ⟨x1, y1, z1⟩
        rcases a2 with ⟨x2, y2, z2⟩
        simp only [Prod.mk.injEq] at hy1 heq ⊢
        exact ⟨heq.1, hy1, heq.2⟩
      have hsub : S.image (fun a : Vec3Z => (a.1, a.2.2)) ⊆ I ×ˢ I := by
        intro p hp
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr ⟨(hmem a ha).1, (hmem a ha).2.2⟩
      calc S.card = (S.image (fun a : Vec3Z => (a.1, a.2.2))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (I ×ˢ I).card := Finset.card_le_card hsub
        _ = (2 * B + 1) ^ 2 := by rw [Finset.card_product, hIcard, sq]
    · push Not at hb2
      have hb3 : b.2.2 ≠ 0 := by
        intro hb3
        apply hb
        rcases b with ⟨x, y, z⟩
        simp only at hb1 hb2 hb3
        subst hb1; subst hb2; subst hb3; rfl
      have hinj : Set.InjOn (fun a : Vec3Z => (a.1, a.2.1)) (S : Set Vec3Z) := by
        intro a1 ha1 a2 ha2 heq
        simp only [Prod.mk.injEq] at heq
        have hdot1 : dot3 a1 b = 0 := (Finset.mem_filter.mp ha1).2
        have hdot2 : dot3 a2 b = 0 := (Finset.mem_filter.mp ha2).2
        unfold dot3 at hdot1 hdot2
        have h3eq : a1.2.2 * b.2.2 = a2.2.2 * b.2.2 := by
          rw [hb1, hb2] at hdot1 hdot2
          linarith
        have hz1 : a1.2.2 = a2.2.2 := mul_right_cancel₀ hb3 h3eq
        rcases a1 with ⟨x1, y1, z1⟩
        rcases a2 with ⟨x2, y2, z2⟩
        simp only [Prod.mk.injEq] at hz1 heq ⊢
        exact ⟨heq.1, heq.2, hz1⟩
      have hsub : S.image (fun a : Vec3Z => (a.1, a.2.1)) ⊆ I ×ˢ I := by
        intro p hp
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr ⟨(hmem a ha).1, (hmem a ha).2.1⟩
      calc S.card = (S.image (fun a : Vec3Z => (a.1, a.2.1))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (I ×ˢ I).card := Finset.card_le_card hsub
        _ = (2 * B + 1) ^ 2 := by rw [Finset.card_product, hIcard, sq]

/-- If `a` is primitive in `[-B, B]^3` and orthogonal to non-collinear `b1, b2`,
    then `vec3InfNorm (cross3 b1 b2) <= B * gcd3 (cross3 b1 b2)`. -/
lemma vec3InfNorm_cross3_le_of_ortho_mem {a b1 b2 : Vec3Z} {B : ℕ}
    (ha_prim : isPrimitive3 a) (ha_box : vec3InfNorm a ≤ B)
    (h1 : dot3 a b1 = 0) (h2 : dot3 a b2 = 0) :
    vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2) := by
  set v := cross3 b1 b2
  set g := gcd3 v
  have hv := cross3_ortho_eq_smul_gcd3 ha_prim h1 h2
  have hinf_eq : vec3InfNorm v = g * vec3InfNorm a := by
    unfold vec3InfNorm
    dsimp only [v, g]
    rcases hv with hv | hv <;>
    · conv_lhs => rw [hv]
      simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
      rw [← Nat.mul_max_mul_left, ← Nat.mul_max_mul_left]
  rw [hinf_eq, mul_comm]
  exact Nat.mul_le_mul_right g ha_box

/-- Hence if `vec3InfNorm (cross3 b1 b2) > B * gcd3 (cross3 b1 b2)`, no primitive `a ∈ U ⊆ [-B, B]^3`
    can be orthogonal to both `b1` and `b2`. -/
lemma card_primitive_ortho_pair_eq_zero_of_gt (U : Finset Vec3Z) (B : ℕ)
    (hU_prim : ∀ a ∈ U, isPrimitive3 a) (hU_box : ∀ a ∈ U, vec3InfNorm a ≤ B)
    {b1 b2 : Vec3Z} (hgt : B * gcd3 (cross3 b1 b2) < vec3InfNorm (cross3 b1 b2)) :
    (U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a ha ⟨h1, h2⟩
  have hle := vec3InfNorm_cross3_le_of_ortho_mem (hU_prim a ha) (hU_box a ha) h1 h2
  omega

/-- Two primitive vectors with `cross3 b1 b2 = (0, 0, 0)` satisfy `b2 = b1` or `b2 = -b1`. -/
lemma primitive_eq_or_neg_of_cross3_zero {b1 b2 : Vec3Z}
    (hb1 : isPrimitive3 b1) (hb2 : isPrimitive3 b2) (hcross : cross3 b1 b2 = (0, 0, 0)) :
    b2 = b1 ∨ b2 = (-b1.1, -b1.2.1, -b1.2.2) := by
  obtain ⟨k, hk⟩ := exists_smul_of_cross3_eq_zero hb1 hcross
  have hgcd : gcd3 b2 = k.natAbs * gcd3 b1 := by
    rw [hk]; exact gcd3_smul k b1
  have h1 : gcd3 b1 = 1 := hb1
  have h2 : gcd3 b2 = 1 := hb2
  rw [h1, h2, mul_one] at hgcd
  have hk_cases : k = 1 ∨ k = -1 := by omega
  rcases hk_cases with rfl | rfl
  · left; rw [hk]; rcases b1 with ⟨x, y, z⟩; simp
  · right; rw [hk]; rcases b1 with ⟨x, y, z⟩; simp

/-- **Primitive Type II Bilinear Diagonal/Off-Diagonal Split (Heath-Brown Section 11)**:
    For primitive `U ⊆ [-B, B]^3` and primitive `V`, the squared bilinear orthogonality sum
    splits cleanly into a diagonal term `<= 2 * (2*B + 1)^2 * ∑_{b ∈ V} ||f b||^2` and an
    off-diagonal sum over non-collinear pairs `(b1, b2)` with `vec3InfNorm (b1 × b2) <= B * gcd3 (b1 × b2)`
    and multiplicity `N_U(b1, b2) <= 2`. -/
theorem typeII_prim_bilinear_split_le (U V : Finset Vec3Z) (B : ℕ)
    (hU_prim : ∀ a ∈ U, isPrimitive3 a) (hU_box : ∀ a ∈ U, vec3InfNorm a ≤ B)
    (hV_prim : ∀ b ∈ V, isPrimitive3 b) (c f : Vec3Z → ℂ) :
    ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0), f b‖ ^ 2 ≤
      (∑ a ∈ U, ‖c a‖ ^ 2) *
        (2 * (((2 * B + 1 : ℕ) : ℝ) ^ 2) * (∑ b ∈ V, ‖f b‖ ^ 2) +
          (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
              cross3 b1 b2 ≠ (0, 0, 0) ∧
              vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2)),
            f b1 * starRingEnd ℂ (f b2) *
              ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)).re) := by
  have hcs := typeII_ortho_cauchy_schwarz U V c f
  have hL2c : 0 ≤ ∑ a ∈ U, ‖c a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Split the `(b1, b2)` sum into collinear (`cross3 b1 b2 = 0`) and non-collinear (`cross3 b1 b2 ≠ 0`).
  set Dsum : ℂ := ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)),
    f b1 * starRingEnd ℂ (f b2) *
      ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)
  set Osum : ℂ := ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 =>
      cross3 b1 b2 ≠ (0, 0, 0) ∧ vec3InfNorm (cross3 b1 b2) ≤ B * gcd3 (cross3 b1 b2)),
    f b1 * starRingEnd ℂ (f b2) *
      ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)
  have hsplit :
      (∑ b1 ∈ V, ∑ b2 ∈ V,
        f b1 * starRingEnd ℂ (f b2) *
          ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)) =
      Dsum + Osum := by
    dsimp only [Dsum, Osum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    have hsplit2 :
        ∑ b2 ∈ V, f b1 * starRingEnd ℂ (f b2) *
          ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ) =
        (∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)),
          f b1 * starRingEnd ℂ (f b2) *
            ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)) +
        (∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 ≠ (0, 0, 0)),
          f b1 * starRingEnd ℂ (f b2) *
            ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℂ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not V (fun b2 => cross3 b1 b2 = (0, 0, 0))]
    rw [hsplit2]
    congr 1
    symm
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
    · intro b2 hb2
      have hb2' := Finset.mem_filter.mp hb2
      exact Finset.mem_filter.mpr ⟨hb2'.1, hb2'.2.1⟩
    · intro b2 hb2
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hb2
      have hgt : B * gcd3 (cross3 b1 b2) < vec3InfNorm (cross3 b1 b2) := by
        by_contra hle
        push Not at hle
        exact hb2.2 ⟨hb2.1.1, hb2.1.2, hle⟩
      rw [card_primitive_ortho_pair_eq_zero_of_gt U B hU_prim hU_box hgt]
      simp
  -- Bound `Dsum.re <= 2 * (2*B + 1)^2 * ∑_{b ∈ V} ||f b||^2`.
  have hD_le : Dsum.re ≤ 2 * (((2 * B + 1 : ℕ) : ℝ) ^ 2) * (∑ b ∈ V, ‖f b‖ ^ 2) := by
    have hre_le : Dsum.re ≤ ‖Dsum‖ := Complex.re_le_norm Dsum
    have hnorm_le : ‖Dsum‖ ≤
        ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)),
          ‖f b1‖ * ‖f b2‖ * (((2 * B + 1 : ℕ) : ℝ) ^ 2) := by
      dsimp only [Dsum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b1 hb1 => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b2 _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast]
      have hb1_ne : b1 ≠ (0, 0, 0) := by
        intro h0
        have hp := hV_prim b1 hb1
        rw [h0] at hp
        unfold isPrimitive3 at hp
        norm_num at hp
      have hcard_le : ((U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0).card : ℝ) ≤
          ((2 * B + 1 : ℕ) : ℝ) ^ 2 := by
        have hsub : (U.filter fun a => dot3 a b1 = 0 ∧ dot3 a b2 = 0) ⊆
            (U.filter fun a => dot3 a b1 = 0) := by
          intro a ha
          simp only [Finset.mem_filter] at ha ⊢
          exact ⟨ha.1, ha.2.1⟩
        have hnat := (Finset.card_le_card hsub).trans (card_orthog_single_box_le U B hU_box hb1_ne)
        exact_mod_cast hnat
      exact mul_le_mul_of_nonneg_left hcard_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    -- For each `b1 ∈ V`, any collinear `b2 ∈ V` is `b1` or `-b1`, and `||f b1|| * ||f b2|| <= (||f b1||^2 + ||f b2||^2)/2`.
    have hcol : ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)),
          ‖f b1‖ * ‖f b2‖ * (((2 * B + 1 : ℕ) : ℝ) ^ 2) ≤
        2 * (((2 * B + 1 : ℕ) : ℝ) ^ 2) * (∑ b ∈ V, ‖f b‖ ^ 2) := by
      have h2ab : ∀ b1 b2 : Vec3Z,
          ‖f b1‖ * ‖f b2‖ ≤ (‖f b1‖ ^ 2 + ‖f b2‖ ^ 2) / 2 := fun b1 b2 => by
        nlinarith [sq_nonneg (‖f b1‖ - ‖f b2‖)]
      have hstep :
          ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)),
            ‖f b1‖ * ‖f b2‖ * (((2 * B + 1 : ℕ) : ℝ) ^ 2) ≤
          (((2 * B + 1 : ℕ) : ℝ) ^ 2) *
            ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)),
              (‖f b1‖ ^ 2 + ‖f b2‖ ^ 2) / 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b2 _ => ?_
        rw [mul_comm (((2 * B + 1 : ℕ) : ℝ) ^ 2)]
        exact mul_le_mul_of_nonneg_right (h2ab b1 b2) (by positivity)
      -- Split `(||f b1||^2 + ||f b2||^2) / 2` into two symmetric sums.
      have hsymm :
          ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)),
            (‖f b1‖ ^ 2 + ‖f b2‖ ^ 2) / 2 =
          ∑ b1 ∈ V, ((V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0))).card : ℝ) * ‖f b1‖ ^ 2 := by
        have h1 : ∀ b1 ∈ V,
            ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)),
              (‖f b1‖ ^ 2 + ‖f b2‖ ^ 2) / 2 =
            (1 / 2 : ℝ) * ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)), ‖f b1‖ ^ 2 +
            (1 / 2 : ℝ) * ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)), ‖f b2‖ ^ 2 := by
          intro b1 _
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b2 _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        -- Swap `b1` and `b2` in the second sum using `cross3 b1 b2 = 0 ↔ cross3 b2 b1 = 0`.
        have hswap :
            (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)), ‖f b2‖ ^ 2) =
            (∑ b2 ∈ V, ∑ b1 ∈ V.filter (fun b1 => cross3 b2 b1 = (0, 0, 0)), ‖f b2‖ ^ 2) := by
          have hA : (∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)), ‖f b2‖ ^ 2) =
              ∑ b1 ∈ V, ∑ b2 ∈ V, if cross3 b1 b2 = (0, 0, 0) then ‖f b2‖ ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun b1 _ => Finset.sum_filter _ _
          rw [hA, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b2 _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun b1 _ => ?_
          have hiff : cross3 b1 b2 = (0, 0, 0) ↔ cross3 b2 b1 = (0, 0, 0) := by
            rcases b1 with ⟨x1, y1, z1⟩
            rcases b2 with ⟨x2, y2, z2⟩
            unfold cross3
            simp only [Prod.mk.injEq]
            constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
          by_cases h : cross3 b1 b2 = (0, 0, 0)
          · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
          · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
        rw [hswap]
        have hsum_const : ∀ b1 ∈ V,
            ∑ _b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)), ‖f b1‖ ^ 2 =
            ((V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0))).card : ℝ) * ‖f b1‖ ^ 2 := by
          intro b1 _
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hsum_const]
        ring
      have hcard2 : ∀ b1 ∈ V,
          ((V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0))).card : ℝ) ≤ 2 := by
        intro b1 hb1
        have hsub : V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)) ⊆
            {b1, (-b1.1, -b1.2.1, -b1.2.2)} := by
          intro b2 hb2
          have hb2' := Finset.mem_filter.mp hb2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact primitive_eq_or_neg_of_cross3_zero (hV_prim b1 hb1) (hV_prim b2 hb2'.1) hb2'.2
        have hnat := (Finset.card_le_card hsub).trans Finset.card_le_two
        exact_mod_cast hnat
      have hfin : ∑ b1 ∈ V, ((V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0))).card : ℝ) * ‖f b1‖ ^ 2 ≤
          2 * ∑ b1 ∈ V, ‖f b1‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b1 hb1 =>
          mul_le_mul_of_nonneg_right (hcard2 b1 hb1) (sq_nonneg _)
      calc ∑ b1 ∈ V, ∑ b2 ∈ V.filter (fun b2 => cross3 b1 b2 = (0, 0, 0)),
              ‖f b1‖ * ‖f b2‖ * (((2 * B + 1 : ℕ) : ℝ) ^ 2)
          ≤ (((2 * B + 1 : ℕ) : ℝ) ^ 2) *
              (2 * ∑ b1 ∈ V, ‖f b1‖ ^ 2) := by
            rw [← hsymm] at hfin
            exact hstep.trans (mul_le_mul_of_nonneg_left hfin (by positivity))
        _ = 2 * (((2 * B + 1 : ℕ) : ℝ) ^ 2) * ∑ b1 ∈ V, ‖f b1‖ ^ 2 := by ring
    exact hre_le.trans (hnorm_le.trans hcol)
  rw [hsplit, Complex.add_re] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left (by linarith [hD_le]) hL2c)

end

end HeathBrown2001

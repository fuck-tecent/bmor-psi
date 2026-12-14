import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section

namespace Conjectures.Erdos.Stoll86HalfExistenceAux

open Polynomial IsUltrametricDist Filter Topology
open scoped NNReal Classical

/-! ### Part 1: 2-adic norms and `nearSquare` -/

private lemma norm_two_padic : ‖(2 : Padic 2)‖ = (1 : ℝ) / 2 := by
  have h := Padic.norm_p (p := 2)
  norm_num at h ⊢
  exact h

private lemma norm_four_padic : ‖(4 : Padic 2)‖ = (1 : ℝ) / 4 := by
  have h4 : (4 : Padic 2) = 2 * 2 := by norm_num
  rw [h4, norm_mul, norm_two_padic]
  norm_num

private lemma norm_five_padic : ‖(5 : Padic 2)‖ = 1 := by
  have h5 : (5 : Padic 2) = 1 + 4 := by norm_num
  rw [h5, norm_add_eq_max_of_norm_ne_norm]
  · rw [norm_one, norm_four_padic]
    norm_num
  · rw [norm_one, norm_four_padic]
    norm_num

private lemma norm_nat_le_one (n : ℕ) : ‖(n : Padic 2)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (norm_add_le_max _ _).trans (max_le ih (by simp))

private lemma norm_int_le_one (n : ℤ) : ‖(n : Padic 2)‖ ≤ 1 := by
  cases n with
  | ofNat k => simpa using norm_nat_le_one k
  | negSucc k =>
    rw [Int.cast_negSucc, norm_neg]
    exact norm_nat_le_one (k + 1)

private lemma norm_two_pow_int_padic (k : ℕ) : ‖(((2 : ℤ) ^ k : ℤ) : Padic 2)‖ = ((1 : ℝ) / 2) ^ k := by
  rw [Int.cast_pow, Int.cast_ofNat, norm_pow, norm_two_padic]

private lemma nearSquare_padic (a : Padic 2) (ha : ‖a - 1‖ < (1 : ℝ) / 4) :
    ∃ y : Padic 2, y ^ 2 = a ∧ ‖y - 1‖ ≤ 2 * ‖a - 1‖ := by
  have h2 : ‖(2 : Padic 2)‖ = 1 / 2 := norm_two_padic
  have hn : (2 : Padic 2) ≠ 0 := norm_pos_iff.mp (by rw [h2]; norm_num)
  let r : ℝ := 2 * ‖a - 1‖
  have hr : 0 ≤ r := by unfold r; positivity
  have hl : r < 1 / 2 := by unfold r; linarith
  let s := Metric.closedBall (0 : Padic 2) r
  let gfun : Padic 2 → Padic 2 := fun z => (a - 1 - z * z) / 2
  have mem (z : Padic 2) : z ∈ s ↔ ‖z‖ ≤ r := by simp [s]
  have maps : Set.MapsTo gfun s s := by
    intro z hz
    have bz := (mem z).mp hz
    apply (mem _).mpr
    unfold gfun
    rw [norm_div, h2]
    have u : ‖a - 1 - z * z‖ ≤ r / 2 := by
      rw [sub_eq_add_neg (a - 1)]
      apply (norm_add_le_max _ _).trans
      rw [norm_neg, norm_mul]
      exact max_le (by unfold r; linarith) (by nlinarith [norm_nonneg z])
    linarith
  let c : ℝ≥0 := ⟨2 * r, by positivity⟩
  have contr : ContractingWith c (maps.restrict gfun s s) := by
    constructor
    · change 2 * r < (1 : ℝ)
      linarith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (gfun x.val) (gfun y.val) ≤ 2 * r * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm,
      show gfun x.val - gfun y.val = -((x.val - y.val) * (x.val + y.val)) / 2 by unfold gfun; ring,
      norm_div, norm_neg, norm_mul, h2]
    have b := (norm_add_le_max x.val y.val).trans
      (max_le ((mem _).mp x.property) ((mem _).mp y.property))
    linarith [mul_le_mul_of_nonneg_left b (norm_nonneg (x.val - y.val))]
  obtain ⟨z, hz_mem, hz_eq, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete maps contr ((mem 0).mpr (by simpa using hr))
    (edist_ne_top _ _)
  change (a - 1 - z * z) / 2 = z at hz_eq
  have eq := (div_eq_iff hn).mp hz_eq
  refine ⟨1 + z, by linear_combination -eq, ?_⟩
  simpa [r] using (mem z).mp hz_mem

private lemma exists_good_y (l : ℕ) (x : Padic 2) (hx : x = 1 + 4 ∨ x = 1 - 4) :
    ∃ y : Padic 2, 5 * y ^ 2 = 4 * x ^ l + 1 ∧ ‖y - 1‖ ≤ (1 : ℝ) / 4 := by
  have hx_sub : ‖x - 1‖ = (1 : ℝ) / 4 := by
    rcases hx with rfl | rfl
    · simpa using norm_four_padic
    · rw [show (1 : Padic 2) - 4 - 1 = -4 by ring, norm_neg]
      exact norm_four_padic
  have hx_le : ‖x‖ ≤ 1 := by
    have h := norm_add_le_max (x - 1) 1
    rw [sub_add_cancel, hx_sub, norm_one] at h
    exact h.trans (by norm_num)
  have hxl_sub : ‖x ^ l - 1‖ ≤ (1 : ℝ) / 4 := by
    induction l with
    | zero => simp
    | succ n ih =>
      rw [show x ^ (n + 1) - 1 = x * (x ^ n - 1) + (x - 1) by ring]
      apply (norm_add_le_max _ _).trans
      rw [norm_mul, hx_sub]
      refine max_le ?_ le_rfl
      have : ‖x‖ * ‖x ^ n - 1‖ ≤ 1 * ((1 : ℝ) / 4) :=
        mul_le_mul hx_le ih (norm_nonneg _) (by norm_num)
      linarith
  have h5_ne : (5 : Padic 2) ≠ 0 := norm_pos_iff.mp (by rw [norm_five_padic]; norm_num)
  let a : Padic 2 := (4 * x ^ l + 1) / 5
  have ha_sub : ‖a - 1‖ ≤ (1 : ℝ) / 16 := by
    have heq : a - 1 = 4 * (x ^ l - 1) / 5 := by
      dsimp only [a]
      rw [div_sub_one h5_ne]
      congr 1
      ring
    rw [heq, norm_div, norm_mul, norm_four_padic, norm_five_padic, div_one]
    linarith
  obtain ⟨y, hy_sq, hy_norm⟩ := nearSquare_padic a (lt_of_le_of_lt ha_sub (by norm_num))
  refine ⟨y, ?_, by linarith⟩
  dsimp only [a] at hy_sq
  have := (eq_div_iff h5_ne).mp hy_sq
  linear_combination this

/-! ### Part 2: Mod-2 Fibonacci polynomials & Bézout identity over `ZMod 2` -/

private lemma sum_coeff {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

private def fibPoly : ℕ → Polynomial (ZMod 2)
  | 0 => 0
  | 1 => 1
  | n + 2 => X * fibPoly (n + 1) + fibPoly n

private lemma zmod2_add_self (p : Polynomial (ZMod 2)) : p + p = 0 := by
  ext k
  simp only [coeff_add, coeff_zero]
  have h : ∀ c : ZMod 2, c + c = 0 := by decide
  exact h (p.coeff k)

private lemma zmod2_sq_add (p q : Polynomial (ZMod 2)) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  have h : (p + q) ^ 2 = p ^ 2 + q ^ 2 + (p * q + p * q) := by ring
  rw [h, zmod2_add_self, add_zero]

private lemma fibPoly_cassini (n : ℕ) :
    (fibPoly (n + 1)) ^ 2 + X * fibPoly n * fibPoly (n + 1) + (fibPoly n) ^ 2 = 1 := by
  induction n with
  | zero => simp [fibPoly]
  | succ k ih =>
    change (X * fibPoly (k + 1) + fibPoly k) ^ 2 +
      X * fibPoly (k + 1) * (X * fibPoly (k + 1) + fibPoly k) + (fibPoly (k + 1)) ^ 2 = 1
    rw [zmod2_sq_add]
    have hrew :
        (X * fibPoly (k + 1)) ^ 2 + (fibPoly k) ^ 2 +
          X * fibPoly (k + 1) * (X * fibPoly (k + 1) + fibPoly k) + (fibPoly (k + 1)) ^ 2 =
        ((X * fibPoly (k + 1)) ^ 2 + (X * fibPoly (k + 1)) ^ 2) +
          ((fibPoly (k + 1)) ^ 2 + X * fibPoly k * fibPoly (k + 1) + (fibPoly k) ^ 2) := by
      ring
    rw [hrew, zmod2_add_self, zero_add, ih]

private lemma fibPoly_monic_deg (n : ℕ) (hn : 1 ≤ n) :
    (fibPoly n).Monic ∧ (fibPoly n).natDegree = n - 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => omega
    | 1 => refine ⟨monic_one, by simp [fibPoly]⟩
    | 2 =>
      change (X * (1 : Polynomial (ZMod 2)) + 0).Monic ∧
        (X * (1 : Polynomial (ZMod 2)) + 0).natDegree = 1
      simp [monic_X]
    | k + 3 =>
      have h1 := ih (k + 2) (by omega) (by omega)
      have h0 := ih (k + 1) (by omega) (by omega)
      have hmX : (X * fibPoly (k + 2)).Monic := monic_X.mul h1.1
      have hdX : (X * fibPoly (k + 2)).natDegree = k + 2 := by
        rw [monic_X.natDegree_mul h1.1, natDegree_X, h1.2]; omega
      have hlt : (fibPoly (k + 1)).natDegree < (X * fibPoly (k + 2)).natDegree := by
        rw [h0.2, hdX]; omega
      change (X * fibPoly (k + 2) + fibPoly (k + 1)).Monic ∧
        (X * fibPoly (k + 2) + fibPoly (k + 1)).natDegree = k + 2
      refine ⟨hmX.add_of_left (degree_lt_degree hlt), ?_⟩
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, hdX]

private lemma fibPoly_eval_zero (n : ℕ) :
    (fibPoly (n + 1)).eval 0 + (fibPoly n).eval 0 = 1 := by
  induction n with
  | zero => simp [fibPoly]
  | succ k ih =>
    change (X * fibPoly (k + 1) + fibPoly k).eval 0 + (fibPoly (k + 1)).eval 0 = 1
    simp only [eval_add, eval_mul, eval_X, zero_mul, zero_add]
    rw [add_comm]
    exact ih

private def A0 (g : ℕ) : Polynomial (ZMod 2) :=
  fibPoly (g / 2 + 1) + fibPoly (g / 2)

private def B0 (g : ℕ) : Polynomial (ZMod 2) :=
  if Even g then fibPoly (g / 2) else fibPoly (g / 2 + 1)

private def Q0 (g : ℕ) : Polynomial (ZMod 2) := (A0 g) ^ 2
private def Rt0 (g : ℕ) : Polynomial (ZMod 2) := A0 g * B0 g
private def R0 (g : ℕ) : Polynomial (ZMod 2) := 1 + X * Rt0 g

private lemma A0_monic_deg (g : ℕ) : (A0 g).Monic ∧ (A0 g).natDegree = g / 2 := by
  dsimp only [A0]
  by_cases hm : g / 2 = 0
  · rw [hm]; simp [fibPoly, monic_one]
  · have h1 := fibPoly_monic_deg (g / 2 + 1) (by omega)
    have h0 := fibPoly_monic_deg (g / 2) (by omega)
    have hlt : (fibPoly (g / 2)).natDegree < (fibPoly (g / 2 + 1)).natDegree := by
      rw [h1.2, h0.2]; omega
    refine ⟨h1.1.add_of_left (degree_lt_degree hlt), ?_⟩
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, h1.2]; omega

private lemma B0_monic_deg (g : ℕ) (hg : 1 ≤ g) :
    (B0 g).Monic ∧ (B0 g).natDegree = if Even g then g / 2 - 1 else g / 2 := by
  dsimp only [B0]
  split_ifs with he
  · rcases he with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by omega
    have hdiv : g / 2 = m := by omega
    rw [hdiv]
    exact fibPoly_monic_deg m hm1
  · have h1 := fibPoly_monic_deg (g / 2 + 1) (by omega)
    exact ⟨h1.1, by omega⟩

private lemma Q0_deg_le (g : ℕ) : (Q0 g).natDegree ≤ g := by
  have hA := A0_monic_deg g
  have hsq : (Q0 g).natDegree = 2 * (g / 2) := by
    dsimp only [Q0]; rw [hA.1.natDegree_pow, hA.2]
  omega

private lemma Rt0_monic_deg (g : ℕ) (hg : 1 ≤ g) :
    (Rt0 g).Monic ∧ (Rt0 g).natDegree = g - 1 := by
  have hA := A0_monic_deg g
  have hB := B0_monic_deg g hg
  refine ⟨hA.1.mul hB.1, ?_⟩
  dsimp only [Rt0]
  rw [hA.1.natDegree_mul hB.1, hA.2, hB.2]
  by_cases he : Even g
  · simp only [he, ite_true]
    rcases he with ⟨m, hm⟩; omega
  · simp only [he, ite_false]
    have hodd : g % 2 = 1 := by
      rw [Nat.even_iff] at he; omega
    omega

private lemma R0_monic_deg (g : ℕ) (hg : 1 ≤ g) :
    (R0 g).Monic ∧ (R0 g).natDegree = g := by
  have hRt := Rt0_monic_deg g hg
  have hmX : (X * Rt0 g).Monic := monic_X.mul hRt.1
  have hdX : (X * Rt0 g).natDegree = g := by
    rw [monic_X.natDegree_mul hRt.1, natDegree_X, hRt.2]; omega
  have hlt : (1 : Polynomial (ZMod 2)).natDegree < (X * Rt0 g).natDegree := by
    rw [natDegree_one, hdX]; omega
  dsimp only [R0]
  rw [add_comm]
  refine ⟨hmX.add_of_left (degree_lt_degree hlt), ?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, hdX]

private lemma A0_B0_id (g : ℕ) :
    (A0 g) ^ 2 + X * A0 g * B0 g + X * (B0 g) ^ 2 = 1 := by
  dsimp only [A0, B0]
  split_ifs
  · rw [zmod2_sq_add]
    have hrew :
        (fibPoly (g / 2 + 1)) ^ 2 + (fibPoly (g / 2)) ^ 2 +
          X * (fibPoly (g / 2 + 1) + fibPoly (g / 2)) * fibPoly (g / 2) +
          X * (fibPoly (g / 2)) ^ 2 =
        (X * (fibPoly (g / 2)) ^ 2 + X * (fibPoly (g / 2)) ^ 2) +
          ((fibPoly (g / 2 + 1)) ^ 2 + X * fibPoly (g / 2) * fibPoly (g / 2 + 1) +
            (fibPoly (g / 2)) ^ 2) := by ring
    rw [hrew, zmod2_add_self, zero_add, fibPoly_cassini]
  · rw [zmod2_sq_add]
    have hrew :
        (fibPoly (g / 2 + 1)) ^ 2 + (fibPoly (g / 2)) ^ 2 +
          X * (fibPoly (g / 2 + 1) + fibPoly (g / 2)) * fibPoly (g / 2 + 1) +
          X * (fibPoly (g / 2 + 1)) ^ 2 =
        (X * (fibPoly (g / 2 + 1)) ^ 2 + X * (fibPoly (g / 2 + 1)) ^ 2) +
          ((fibPoly (g / 2 + 1)) ^ 2 + X * fibPoly (g / 2) * fibPoly (g / 2 + 1) +
            (fibPoly (g / 2)) ^ 2) := by ring
    rw [hrew, zmod2_add_self, zero_add, fibPoly_cassini]

private lemma mod2_init_eq (g : ℕ) :
    Q0 g * R0 g + X * (Rt0 g) ^ 2 + (Q0 g) ^ 2 = 0 := by
  dsimp only [Q0, R0, Rt0]
  have h1 : (A0 g) ^ 2 * (1 + X * (A0 g * B0 g)) + X * (A0 g * B0 g) ^ 2 + ((A0 g) ^ 2) ^ 2 =
      (A0 g) ^ 2 * (1 + ((A0 g) ^ 2 + X * A0 g * B0 g + X * (B0 g) ^ 2)) := by ring
  rw [h1, A0_B0_id g, zmod2_add_self, mul_zero]

private lemma mod2_bezout (g : ℕ) :
    R0 g * R0 g + (X * (B0 g) ^ 2) * (X * Q0 g) = 1 := by
  dsimp only [R0, Rt0, Q0]
  have h1 : (1 + X * (A0 g * B0 g)) * (1 + X * (A0 g * B0 g)) =
      (1 + X * (A0 g * B0 g)) ^ 2 := by ring
  rw [h1, zmod2_sq_add, one_pow]
  have h2 : 1 + (X * (A0 g * B0 g)) ^ 2 + X * (B0 g) ^ 2 * (X * (A0 g) ^ 2) =
      1 + ((X * (A0 g * B0 g)) ^ 2 + (X * (A0 g * B0 g)) ^ 2) := by ring
  rw [h2, zmod2_add_self, add_zero]

private lemma Q0_eval_zero (g : ℕ) : (Q0 g).eval 0 = 1 := by
  dsimp only [Q0, A0]
  rw [eval_pow, eval_add, fibPoly_eval_zero, one_pow]

/-! ### Part 3: Integer Hensel sequence and 2-adic limit -/

private lemma coeff_sum_monomial {R : Type*} [Semiring R] (n : ℕ) (f : ℕ → R) (k : ℕ) :
    (∑ i ∈ Finset.range n, Polynomial.monomial i (f i)).coeff k = if k < n then f k else 0 := by
  rw [sum_coeff]
  have hterm : ∀ i ∈ Finset.range n, (Polynomial.monomial i (f i)).coeff k = if i = k then f i else 0 := by
    intro i _
    have h := congrArg (fun g : ℕ →₀ R => g k) (Polynomial.coeff_monomial i (f i))
    exact h.trans Finsupp.single_apply
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range]

private def liftZ2 (p : Polynomial (ZMod 2)) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k ((p.coeff k).val : ℤ)

private lemma liftZ2_coeff (p : Polynomial (ZMod 2)) (k : ℕ) :
    (liftZ2 p).coeff k = if k < p.natDegree + 1 then ((p.coeff k).val : ℤ) else 0 :=
  coeff_sum_monomial (p.natDegree + 1) (fun j => ((p.coeff j).val : ℤ)) k

private lemma liftZ2_deg_le (p : Polynomial (ZMod 2)) : (liftZ2 p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [liftZ2_coeff]
  have hnot : ¬ (k < p.natDegree + 1) := by omega
  simp [hnot]

private lemma map_liftZ2 (p : Polynomial (ZMod 2)) :
    (liftZ2 p).map (Int.castRingHom (ZMod 2)) = p := by
  ext k
  rw [coeff_map, liftZ2_coeff]
  by_cases hk : k < p.natDegree + 1
  · simp only [hk, ite_true, eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  · simp only [hk, ite_false, map_zero]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private def divTwoPowMod2 (k : ℕ) (p : Polynomial ℤ) : Polynomial (ZMod 2) :=
  ∑ j ∈ Finset.range (p.natDegree + 1), Polynomial.monomial j ((p.coeff j / (2 : ℤ) ^ (k + 1)) : ZMod 2)

private lemma divTwoPowMod2_coeff (k : ℕ) (p : Polynomial ℤ) (j : ℕ) :
    (divTwoPowMod2 k p).coeff j =
      if j < p.natDegree + 1 then ((p.coeff j / (2 : ℤ) ^ (k + 1)) : ZMod 2) else 0 :=
  coeff_sum_monomial (p.natDegree + 1) (fun i => ((p.coeff i / (2 : ℤ) ^ (k + 1)) : ZMod 2)) j

private lemma divTwoPowMod2_deg_le (k : ℕ) (p : Polynomial ℤ) :
    (divTwoPowMod2 k p).natDegree ≤ p.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [divTwoPowMod2_coeff]
  have hnot : ¬ (j < p.natDegree + 1) := by omega
  simp [hnot]

private def rhsPoly (g : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (2 * g + 1), Polynomial.monomial k ((Nat.choose (2 * g + 1) (k + 1) : ℕ) : ℤ)

private lemma rhsPoly_coeff (g k : ℕ) :
    (rhsPoly g).coeff k =
      if k < 2 * g + 1 then ((Nat.choose (2 * g + 1) (k + 1) : ℕ) : ℤ) else 0 :=
  coeff_sum_monomial (2 * g + 1) (fun i => ((Nat.choose (2 * g + 1) (i + 1) : ℕ) : ℤ)) k

private lemma rhsPoly_deg_le (g : ℕ) : (rhsPoly g).natDegree ≤ 2 * g := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [rhsPoly_coeff]
  have hnot : ¬ (k < 2 * g + 1) := by omega
  simp [hnot]

private lemma X_mul_rhsPoly (g : ℕ) :
    X * rhsPoly g = (1 + X) ^ (2 * g + 1) - 1 := by
  rw [add_pow]
  have h1 : ∑ m ∈ Finset.range (2 * g + 1 + 1),
      (1 : Polynomial ℤ) ^ m * X ^ (2 * g + 1 - m) * ((2 * g + 1).choose m : Polynomial ℤ) =
      ∑ k ∈ Finset.range (2 * g + 1 + 1),
        Polynomial.monomial k ((Nat.choose (2 * g + 1) k : ℕ) : ℤ) := by
    rw [← Finset.sum_range_reflect (fun m =>
      (1 : Polynomial ℤ) ^ m * X ^ (2 * g + 1 - m) * ((2 * g + 1).choose m : Polynomial ℤ))
      (2 * g + 1 + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ 2 * g + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : 2 * g + 1 + 1 - 1 - k = 2 * g + 1 - k := by omega
    rw [hsub, one_pow, one_mul, Nat.sub_sub_self hk', Nat.choose_symm hk']
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm, map_natCast]
  rw [h1, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, monomial_zero_left, map_one, add_sub_cancel_right]
  dsimp only [rhsPoly]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, pow_succ]
  ring

private def Etilde (g : ℕ) (ε : ℤ) (Q Rt : Polynomial ℤ) : Polynomial ℤ :=
  Q * (C (-5) + X * Rt) - C 10 * Rt + X * Rt ^ 2 + C ε * Q ^ 2 - C 20 * rhsPoly g

private lemma Etilde_deg_le (g : ℕ) (hg : 1 ≤ g) (ε : ℤ) (Q Rt : Polynomial ℤ)
    (hQ : Q.natDegree ≤ g) (hRt : Rt.natDegree ≤ g - 1) :
    (Etilde g ε Q Rt).natDegree ≤ 2 * g := by
  dsimp only [Etilde]
  have h1 : (Q * (C (-5) + X * Rt)).natDegree ≤ 2 * g := by
    have hXRt : (X * Rt).natDegree ≤ g :=
      (natDegree_mul_le).trans (by rw [natDegree_X]; omega)
    have hR : (C (-5) + X * Rt).natDegree ≤ g :=
      (natDegree_add_le _ _).trans (max_le (by simp) hXRt)
    exact (natDegree_mul_le).trans (by omega)
  have h2 : (C (10 : ℤ) * Rt).natDegree ≤ 2 * g :=
    (natDegree_mul_le).trans (by simp; omega)
  have h3 : (X * Rt ^ 2).natDegree ≤ 2 * g := by
    have hsq : (Rt ^ 2).natDegree ≤ 2 * (g - 1) := (natDegree_pow_le).trans (by omega)
    exact (natDegree_mul_le).trans (by rw [natDegree_X]; omega)
  have h4 : (C ε * Q ^ 2).natDegree ≤ 2 * g := by
    have hsq : (Q ^ 2).natDegree ≤ 2 * g := (natDegree_pow_le).trans (by omega)
    exact (natDegree_mul_le).trans (by simp; omega)
  have h5 : (C (20 : ℤ) * rhsPoly g).natDegree ≤ 2 * g :=
    (natDegree_mul_le).trans (by simp [rhsPoly_deg_le])
  refine (natDegree_sub_le _ _).trans (max_le ?_ h5)
  refine (natDegree_add_le _ _).trans (max_le ?_ h4)
  refine (natDegree_add_le _ _).trans (max_le ?_ h3)
  exact (natDegree_sub_le _ _).trans (max_le h1 h2)

private lemma hensel_step_mod2 (g : ℕ) (hg : 1 ≤ g) (H : Polynomial (ZMod 2))
    (hH : H.natDegree ≤ 2 * g) :
    let dRt := (H * (X * (B0 g) ^ 2)) %ₘ R0 g
    let dQ := (H + X * Q0 g * dRt) /ₘ R0 g
    dRt.natDegree ≤ g - 1 ∧ dQ.natDegree ≤ g ∧ R0 g * dQ + X * Q0 g * dRt = H := by
  intro dRt dQ
  have hR := R0_monic_deg g hg
  have hR_ne1 : R0 g ≠ 1 := by
    intro h1
    have hd := congrArg Polynomial.natDegree h1
    rw [hR.2, natDegree_one] at hd
    omega
  have hdRt_lt : dRt.natDegree < g := by
    rw [← hR.2]
    exact natDegree_modByMonic_lt _ hR.1 hR_ne1
  have hdRt_le : dRt.natDegree ≤ g - 1 := by omega
  have hdvd_num : R0 g ∣ (H + X * Q0 g * dRt) := by
    have hdm1 : dRt + R0 g * ((H * (X * (B0 g) ^ 2)) /ₘ R0 g) = H * (X * (B0 g) ^ 2) :=
      modByMonic_add_div (H * (X * (B0 g) ^ 2)) (R0 g)
    have hdRt_eq : dRt = H * (X * (B0 g) ^ 2) + R0 g * ((H * (X * (B0 g) ^ 2)) /ₘ R0 g) := by
      have hadd := congrArg (fun p => p + R0 g * ((H * (X * (B0 g) ^ 2)) /ₘ R0 g)) hdm1
      rw [add_assoc, zmod2_add_self, add_zero] at hadd
      exact hadd
    have hbez : (1 : Polynomial (ZMod 2)) + (X * (B0 g) ^ 2) * (X * Q0 g) = R0 g * R0 g := by
      have hb := mod2_bezout g
      have hadd := congrArg (fun p => p + (X * (B0 g) ^ 2) * (X * Q0 g)) hb
      rw [add_assoc, zmod2_add_self, add_zero] at hadd
      exact hadd.symm
    rw [hdRt_eq]
    have hrew : H + X * Q0 g * (H * (X * (B0 g) ^ 2) + R0 g * ((H * (X * (B0 g) ^ 2)) /ₘ R0 g)) =
        H * (1 + (X * (B0 g) ^ 2) * (X * Q0 g)) +
          R0 g * (X * Q0 g * ((H * (X * (B0 g) ^ 2)) /ₘ R0 g)) := by ring
    rw [hrew, hbez]
    exact ⟨H * R0 g + X * Q0 g * ((H * (X * (B0 g) ^ 2)) /ₘ R0 g), by ring⟩
  have hrem_zero : (H + X * Q0 g * dRt) %ₘ R0 g = 0 :=
    (modByMonic_eq_zero_iff_dvd hR.1).2 hdvd_num
  have hdiv : R0 g * dQ = H + X * Q0 g * dRt := by
    have hdm := modByMonic_add_div (H + X * Q0 g * dRt) (R0 g)
    rw [hrem_zero, zero_add] at hdm
    exact hdm
  have heq : R0 g * dQ + X * Q0 g * dRt = H := by
    rw [hdiv, add_assoc, zmod2_add_self, add_zero]
  have hdQ_le : dQ.natDegree ≤ g := by
    by_cases hdQ0 : dQ = 0
    · simp [hdQ0]
    · have hprod_deg : (R0 g * dQ).natDegree = g + dQ.natDegree := by
        rw [hR.1.natDegree_mul' hdQ0, hR.2]
      have hrhs_deg : (H + X * Q0 g * dRt).natDegree ≤ 2 * g := by
        refine (natDegree_add_le _ _).trans (max_le hH ?_)
        have hQ := Q0_deg_le g
        have hXQ : (X * Q0 g).natDegree ≤ g + 1 :=
          (natDegree_mul_le).trans (by rw [natDegree_X]; omega)
        exact (natDegree_mul_le).trans (by omega)
      rw [← hdiv, hprod_deg] at hrhs_deg
      omega
  exact ⟨hdRt_le, hdQ_le, heq⟩

private def henselSeq (g : ℕ) (ε : ℤ) : ℕ → Polynomial ℤ × Polynomial ℤ
  | 0 => (liftZ2 (Q0 g), liftZ2 (Rt0 g))
  | k + 1 =>
    let (Qk, Rtk) := henselSeq g ε k
    let E := Etilde g ε Qk Rtk
    let H := divTwoPowMod2 k E
    let dRt := (H * (X * (B0 g) ^ 2)) %ₘ R0 g
    let dQ := (H + X * Q0 g * dRt) /ₘ R0 g
    (Qk + C ((2 : ℤ) ^ (k + 1)) * liftZ2 dQ, Rtk + C ((2 : ℤ) ^ (k + 1)) * liftZ2 dRt)

private lemma poly_div_two_pow_map {p : Polynomial ℤ} {k : ℕ}
    (hdvd : ∀ j, (2 : ℤ) ^ (k + 1) ∣ p.coeff j) :
    ∃ q : Polynomial ℤ, p = C ((2 : ℤ) ^ (k + 1)) * q ∧
      q.map (Int.castRingHom (ZMod 2)) = divTwoPowMod2 k p := by
  let q : Polynomial ℤ := ∑ j ∈ Finset.range (p.natDegree + 1),
    Polynomial.monomial j (p.coeff j / (2 : ℤ) ^ (k + 1))
  refine ⟨q, ?_, ?_⟩
  · ext j
    rw [coeff_C_mul]
    have hqc : q.coeff j = if j < p.natDegree + 1 then p.coeff j / (2 : ℤ) ^ (k + 1) else 0 :=
      coeff_sum_monomial (p.natDegree + 1) (fun i => p.coeff i / (2 : ℤ) ^ (k + 1)) j
    rw [hqc]
    split_ifs with hj
    · exact (Int.mul_ediv_cancel' (hdvd j)).symm
    · rw [mul_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · ext j
    rw [coeff_map, divTwoPowMod2_coeff]
    have hqc : q.coeff j = if j < p.natDegree + 1 then p.coeff j / (2 : ℤ) ^ (k + 1) else 0 :=
      coeff_sum_monomial (p.natDegree + 1) (fun i => p.coeff i / (2 : ℤ) ^ (k + 1)) j
    rw [hqc]
    split_ifs with hj
    · rfl
    · simp

private lemma henselSeq_invariants (g : ℕ) (hg : 1 ≤ g) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (k : ℕ) :
    let (Qk, Rtk) := henselSeq g ε k
    Qk.natDegree ≤ g ∧ Rtk.natDegree ≤ g - 1 ∧
    Qk.map (Int.castRingHom (ZMod 2)) = Q0 g ∧
    Rtk.map (Int.castRingHom (ZMod 2)) = Rt0 g ∧
    ∀ j, (2 : ℤ) ^ (k + 1) ∣ (Etilde g ε Qk Rtk).coeff j := by
  induction k with
  | zero =>
    dsimp only [henselSeq]
    have hQdeg : (liftZ2 (Q0 g)).natDegree ≤ g := (liftZ2_deg_le _).trans (Q0_deg_le g)
    have hRtdeg : (liftZ2 (Rt0 g)).natDegree ≤ g - 1 :=
      (liftZ2_deg_le _).trans (Rt0_monic_deg g hg).2.le
    refine ⟨hQdeg, hRtdeg, map_liftZ2 _, map_liftZ2 _, ?_⟩
    intro j
    rw [pow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmap : (Etilde g ε (liftZ2 (Q0 g)) (liftZ2 (Rt0 g))).map (Int.castRingHom (ZMod 2)) = 0 := by
      dsimp only [Etilde]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, map_liftZ2]
      have hm5 : Int.castRingHom (ZMod 2) (-5) = 1 := by decide
      have hm10 : Int.castRingHom (ZMod 2) 10 = 0 := by decide
      have hm20 : Int.castRingHom (ZMod 2) 20 = 0 := by decide
      have hmε : Int.castRingHom (ZMod 2) ε = 1 := by
        rcases hε with rfl | rfl <;> decide
      rw [hm5, hm10, hm20, hmε, map_one, map_zero, zero_mul, sub_zero, one_mul, zero_mul, sub_zero]
      exact mod2_init_eq g
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff j) hmap
    simpa [coeff_map] using hc
  | succ k ih =>
    rcases ih with ⟨hQk_deg, hRtk_deg, hQk_mod, hRtk_mod, hEk_dvd⟩
    dsimp only [henselSeq]
    set Qk := (henselSeq g ε k).1
    set Rtk := (henselSeq g ε k).2
    set E := Etilde g ε Qk Rtk
    set H := divTwoPowMod2 k E
    set dRt := (H * (X * (B0 g) ^ 2)) %ₘ R0 g
    set dQ := (H + X * Q0 g * dRt) /ₘ R0 g
    have hH_deg : H.natDegree ≤ 2 * g :=
      (divTwoPowMod2_deg_le k E).trans (Etilde_deg_le g hg ε Qk Rtk hQk_deg hRtk_deg)
    obtain ⟨hdRt_deg, hdQ_deg, hlin_eq⟩ := hensel_step_mod2 g hg H hH_deg
    have hpow_mod : Int.castRingHom (ZMod 2) ((2 : ℤ) ^ (k + 1)) = 0 := by
      rw [map_pow, show Int.castRingHom (ZMod 2) 2 = 0 by decide, zero_pow (by omega)]
    have hQ_next_deg : (Qk + C ((2 : ℤ) ^ (k + 1)) * liftZ2 dQ).natDegree ≤ g := by
      refine (natDegree_add_le _ _).trans (max_le hQk_deg ?_)
      exact (natDegree_mul_le).trans (by simp; exact (liftZ2_deg_le dQ).trans hdQ_deg)
    have hRt_next_deg : (Rtk + C ((2 : ℤ) ^ (k + 1)) * liftZ2 dRt).natDegree ≤ g - 1 := by
      refine (natDegree_add_le _ _).trans (max_le hRtk_deg ?_)
      exact (natDegree_mul_le).trans (by simp; exact (liftZ2_deg_le dRt).trans hdRt_deg)
    have hQ_next_mod :
        (Qk + C ((2 : ℤ) ^ (k + 1)) * liftZ2 dQ).map (Int.castRingHom (ZMod 2)) = Q0 g := by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hpow_mod, map_zero, zero_mul, add_zero, hQk_mod]
    have hRt_next_mod :
        (Rtk + C ((2 : ℤ) ^ (k + 1)) * liftZ2 dRt).map (Int.castRingHom (ZMod 2)) = Rt0 g := by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hpow_mod, map_zero, zero_mul, add_zero, hRtk_mod]
    refine ⟨hQ_next_deg, hRt_next_deg, hQ_next_mod, hRt_next_mod, ?_⟩
    obtain ⟨qE, hqE_eq, hqE_mod⟩ := poly_div_two_pow_map hEk_dvd
    set dqZ := liftZ2 dQ
    set drZ := liftZ2 dRt
    set p2 : Polynomial ℤ := C ((2 : ℤ) ^ (k + 1))
    set W : Polynomial ℤ :=
      qE + (C (-5) + X * Rtk) * dqZ + (X * Qk) * drZ +
        C 2 * (C ε * Qk * dqZ - C 5 * drZ + X * Rtk * drZ) +
        p2 * (X * dqZ * drZ + X * drZ ^ 2 + C ε * dqZ ^ 2)
    have hexpand : Etilde g ε (Qk + p2 * dqZ) (Rtk + p2 * drZ) = p2 * W := by
      have hC10 : (C (10 : ℤ) : Polynomial ℤ) = C 2 * C 5 := by rw [← map_mul]; norm_num
      have hC2 : (C (2 : ℤ) : Polynomial ℤ) = 2 := map_ofNat C 2
      have hE_def : Qk * (C (-5) + X * Rtk) - C 10 * Rtk + X * Rtk ^ 2 + C ε * Qk ^ 2 -
          C 20 * rhsPoly g = p2 * qE := hqE_eq
      dsimp only [Etilde, W]
      rw [hC10, hC2] at hE_def ⊢
      linear_combination hE_def
    have hW_mod : W.map (Int.castRingHom (ZMod 2)) = 0 := by
      have hm5 : Int.castRingHom (ZMod 2) (-5) = 1 := by decide
      have hm2 : Int.castRingHom (ZMod 2) 2 = 0 := by decide
      have hmap_p2 : p2.map (Int.castRingHom (ZMod 2)) = 0 := by
        dsimp only [p2]; rw [Polynomial.map_C, hpow_mod, map_zero]
      have hmap_C2 : (C (2 : ℤ)).map (Int.castRingHom (ZMod 2)) = 0 := by
        rw [Polynomial.map_C, hm2, map_zero]
      have hmap_Rtk : (C (-5) + X * Rtk).map (Int.castRingHom (ZMod 2)) = R0 g := by
        rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, hm5,
          map_one, hRtk_mod]; rfl
      have hmap_XQk : (X * Qk).map (Int.castRingHom (ZMod 2)) = X * Q0 g := by
        rw [Polynomial.map_mul, Polynomial.map_X, hQk_mod]
      dsimp only [W]
      rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_add, Polynomial.map_add,
        Polynomial.map_mul (p := p2), Polynomial.map_mul (p := C (2 : ℤ)),
        Polynomial.map_mul (p := C (-5) + X * Rtk), Polynomial.map_mul (p := X * Qk),
        hmap_p2, hmap_C2, zero_mul, zero_mul, add_zero, add_zero,
        hqE_mod, hmap_Rtk, hmap_XQk, map_liftZ2, map_liftZ2]
      rw [add_assoc, hlin_eq, zmod2_add_self]
    intro j
    rw [hexpand]
    have h2dvd : (2 : ℤ) ∣ W.coeff j := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff j) hW_mod
      simpa [coeff_map] using hc
    rcases h2dvd with ⟨c, hc⟩
    dsimp only [p2]
    rw [coeff_C_mul, hc]
    refine ⟨c, ?_⟩
    ring

private lemma henselSeq_step_diff_norm (g : ℕ) (ε : ℤ) (k j : ℕ) :
    ‖(((henselSeq g ε (k + 1)).1.coeff j : Padic 2) - ((henselSeq g ε k).1.coeff j : Padic 2))‖ ≤
      ((1 : ℝ) / 2) ^ (k + 1) ∧
    ‖(((henselSeq g ε (k + 1)).2.coeff j : Padic 2) - ((henselSeq g ε k).2.coeff j : Padic 2))‖ ≤
      ((1 : ℝ) / 2) ^ (k + 1) := by
  dsimp only [henselSeq]
  constructor
  · rw [coeff_add, coeff_C_mul, Int.cast_add, add_sub_cancel_left, Int.cast_mul, norm_mul,
      norm_two_pow_int_padic]
    calc ((1 : ℝ) / 2) ^ (k + 1) * ‖((liftZ2 _).coeff j : Padic 2)‖
        ≤ ((1 : ℝ) / 2) ^ (k + 1) * 1 :=
          mul_le_mul_of_nonneg_left (norm_int_le_one _) (by positivity)
      _ = ((1 : ℝ) / 2) ^ (k + 1) := mul_one _
  · rw [coeff_add, coeff_C_mul, Int.cast_add, add_sub_cancel_left, Int.cast_mul, norm_mul,
      norm_two_pow_int_padic]
    calc ((1 : ℝ) / 2) ^ (k + 1) * ‖((liftZ2 _).coeff j : Padic 2)‖
        ≤ ((1 : ℝ) / 2) ^ (k + 1) * 1 :=
          mul_le_mul_of_nonneg_left (norm_int_le_one _) (by positivity)
      _ = ((1 : ℝ) / 2) ^ (k + 1) := mul_one _

private lemma cauchy_limit_of_step_half (s : ℕ → Padic 2)
    (hs : ∀ k, ‖s (k + 1) - s k‖ ≤ ((1 : ℝ) / 2) ^ (k + 1)) :
    ∃ a : Padic 2, Tendsto s atTop (nhds a) ∧ ‖a - s 0‖ ≤ (1 : ℝ) / 2 ∧
      ((∀ k, ‖s k‖ ≤ 1) → ‖a‖ ≤ 1) := by
  have hcauchy : CauchySeq s := by
    refine cauchySeq_of_le_geometric ((1 : ℝ) / 2) ((1 : ℝ) / 2) (by norm_num) ?_
    intro n
    rw [dist_comm, dist_eq_norm]
    calc ‖s (n + 1) - s n‖ ≤ ((1 : ℝ) / 2) ^ (n + 1) := hs n
      _ = ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ n := by ring
  obtain ⟨a, ha⟩ := CompleteSpace.complete hcauchy
  have hdiff_le : ∀ n, ‖s n - s 0‖ ≤ (1 : ℝ) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [show s (k + 1) - s 0 = (s (k + 1) - s k) + (s k - s 0) by ring]
      apply (norm_add_le_max _ _).trans
      refine max_le ?_ ih
      exact (hs k).trans (by
        have hpow : ((1 : ℝ) / 2) ^ (k + 1) ≤ ((1 : ℝ) / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        simpa using hpow)
  have ha_sub : ‖a - s 0‖ ≤ (1 : ℝ) / 2 := by
    have ht : Tendsto (fun n => ‖s n - s 0‖) atTop (nhds ‖a - s 0‖) :=
      (Filter.Tendsto.sub ha tendsto_const_nhds).norm
    exact le_of_tendsto ht (Eventually.of_forall hdiff_le)
  refine ⟨a, ha, ha_sub, ?_⟩
  intro hle
  exact le_of_tendsto (Filter.Tendsto.norm ha) (Eventually.of_forall hle)

private lemma tendsto_sum_padic {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → Padic 2) (l : ι → Padic 2)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, l i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma exists_padic_QR (g : ℕ) (hg : 1 ≤ g) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    ∃ (Qt Rtt : Polynomial (Padic 2)),
      Qt.natDegree = g ∧
      (∀ j, ‖Qt.coeff j‖ ≤ 1) ∧
      (∀ j, ‖Rtt.coeff j‖ ≤ 1) ∧
      ‖Qt.coeff 0 - 1‖ ≤ (1 : ℝ) / 2 ∧
      Qt * (C (-5) + X * Rtt) - C 10 * Rtt + X * Rtt ^ 2 + C (ε : Padic 2) * Qt ^ 2 -
        C 20 * (rhsPoly g).map (Int.castRingHom (Padic 2)) = 0 := by
  have hQ_lim : ∀ j : ℕ, ∃ a : Padic 2,
      Tendsto (fun k => ((henselSeq g ε k).1.coeff j : Padic 2)) atTop (nhds a) ∧
      ‖a - ((henselSeq g ε 0).1.coeff j : Padic 2)‖ ≤ (1 : ℝ) / 2 ∧
      ‖a‖ ≤ 1 := by
    intro j
    obtain ⟨a, ha, hsub, hle⟩ := cauchy_limit_of_step_half
      (fun k => ((henselSeq g ε k).1.coeff j : Padic 2))
      (fun k => (henselSeq_step_diff_norm g ε k j).1)
    exact ⟨a, ha, hsub, hle (fun k => norm_int_le_one _)⟩
  have hRt_lim : ∀ j : ℕ, ∃ a : Padic 2,
      Tendsto (fun k => ((henselSeq g ε k).2.coeff j : Padic 2)) atTop (nhds a) ∧
      ‖a‖ ≤ 1 := by
    intro j
    obtain ⟨a, ha, _, hle⟩ := cauchy_limit_of_step_half
      (fun k => ((henselSeq g ε k).2.coeff j : Padic 2))
      (fun k => (henselSeq_step_diff_norm g ε k j).2)
    exact ⟨a, ha, hle (fun k => norm_int_le_one _)⟩
  choose q_lim hq_tend hq_sub hq_le using hQ_lim
  choose rt_lim hrt_tend hrt_le using hRt_lim
  let Qt : Polynomial (Padic 2) := ∑ j ∈ Finset.range (g + 1), Polynomial.monomial j (q_lim j)
  let Rtt : Polynomial (Padic 2) := ∑ j ∈ Finset.range g, Polynomial.monomial j (rt_lim j)
  have hQt_coeff : ∀ j, Qt.coeff j = if j < g + 1 then q_lim j else 0 :=
    fun j => coeff_sum_monomial (g + 1) q_lim j
  have hRtt_coeff : ∀ j, Rtt.coeff j = if j < g then rt_lim j else 0 :=
    fun j => coeff_sum_monomial g rt_lim j
  have hQt_tend : ∀ j,
      Tendsto (fun k => ((henselSeq g ε k).1.coeff j : Padic 2)) atTop (nhds (Qt.coeff j)) := by
    intro j
    rw [hQt_coeff]
    split_ifs with hj
    · exact hq_tend j
    · have h0 : ∀ k, ((henselSeq g ε k).1.coeff j : Padic 2) = 0 := by
        intro k
        have hd := (henselSeq_invariants g hg ε hε k).1
        rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero]
      simp [h0]
  have hRtt_tend : ∀ j,
      Tendsto (fun k => ((henselSeq g ε k).2.coeff j : Padic 2)) atTop (nhds (Rtt.coeff j)) := by
    intro j
    rw [hRtt_coeff]
    split_ifs with hj
    · exact hrt_tend j
    · have h0 : ∀ k, ((henselSeq g ε k).2.coeff j : Padic 2) = 0 := by
        intro k
        have hd := (henselSeq_invariants g hg ε hε k).2.1
        rw [coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero]
      simp [h0]
  have hmul_tend : ∀ (P_seq Q_seq : ℕ → Polynomial ℤ) (P Q : Polynomial (Padic 2)),
      (∀ j, Tendsto (fun k => ((P_seq k).coeff j : Padic 2)) atTop (nhds (P.coeff j))) →
      (∀ j, Tendsto (fun k => ((Q_seq k).coeff j : Padic 2)) atTop (nhds (Q.coeff j))) →
      ∀ n, Tendsto (fun k => (((P_seq k) * (Q_seq k)).coeff n : Padic 2))
        atTop (nhds ((P * Q).coeff n)) := by
    intro P_seq Q_seq P Q hP hQ n
    have heq_seq : ∀ k, (((P_seq k) * (Q_seq k)).coeff n : Padic 2) =
        ∑ ij ∈ Finset.antidiagonal n,
          ((P_seq k).coeff ij.1 : Padic 2) * ((Q_seq k).coeff ij.2 : Padic 2) := by
      intro k
      rw [coeff_mul, Int.cast_sum]
      refine Finset.sum_congr rfl fun ij _ => by rw [Int.cast_mul]
    simp_rw [heq_seq, coeff_mul]
    exact tendsto_sum_padic _ _ _ fun ij _ => (hP ij.1).mul (hQ ij.2)
  have hE_eq_zero :
      Qt * (C (-5) + X * Rtt) - C 10 * Rtt + X * Rtt ^ 2 + C (ε : Padic 2) * Qt ^ 2 -
        C 20 * (rhsPoly g).map (Int.castRingHom (Padic 2)) = 0 := by
    ext n
    rw [coeff_zero]
    have hE_tend_zero : Tendsto
        (fun k => ((Etilde g ε (henselSeq g ε k).1 (henselSeq g ε k).2).coeff n : Padic 2))
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun k => norm_nonneg _) ?_
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 : ℝ) / 2 < 1)).comp (tendsto_add_atTop_nat 1))
      intro k
      rcases (henselSeq_invariants g hg ε hε k).2.2.2.2 n with ⟨c, hc⟩
      rw [hc, Int.cast_mul, norm_mul, norm_two_pow_int_padic]
      change ((1 : ℝ) / 2) ^ (k + 1) * ‖(c : Padic 2)‖ ≤ ((1 : ℝ) / 2) ^ (k + 1)
      calc ((1 : ℝ) / 2) ^ (k + 1) * ‖(c : Padic 2)‖
          ≤ ((1 : ℝ) / 2) ^ (k + 1) * 1 :=
            mul_le_mul_of_nonneg_left (norm_int_le_one c) (by positivity)
        _ = ((1 : ℝ) / 2) ^ (k + 1) := mul_one _
    have hX_tend : ∀ j, Tendsto (fun _ : ℕ => ((X : Polynomial ℤ).coeff j : Padic 2))
        atTop (nhds ((X : Polynomial (Padic 2)).coeff j)) := by
      intro j
      have : ((X : Polynomial ℤ).coeff j : Padic 2) = (X : Polynomial (Padic 2)).coeff j := by
        simp [coeff_X]
      rw [this]
      exact tendsto_const_nhds
    have hC_tend : ∀ (c : ℤ) j, Tendsto (fun _ : ℕ => ((C c : Polynomial ℤ).coeff j : Padic 2))
        atTop (nhds ((C (c : Padic 2) : Polynomial (Padic 2)).coeff j)) := by
      intro c j
      have : ((C c : Polynomial ℤ).coeff j : Padic 2) =
          (C (c : Padic 2) : Polynomial (Padic 2)).coeff j := by
        rw [coeff_C, coeff_C]
        split_ifs <;> simp
      rw [this]
      exact tendsto_const_nhds
    have hR_tend : ∀ j, Tendsto
        (fun k => (((C (-5) + X * (henselSeq g ε k).2) : Polynomial ℤ).coeff j : Padic 2))
        atTop (nhds ((C (-5) + X * Rtt).coeff j)) := by
      intro j
      have heq : ∀ k, (((C (-5) + X * (henselSeq g ε k).2) : Polynomial ℤ).coeff j : Padic 2) =
          ((C (-5 : ℤ)).coeff j : Padic 2) + ((X * (henselSeq g ε k).2).coeff j : Padic 2) := by
        intro k; rw [coeff_add, Int.cast_add]
      have hC5 : (C (-5 : Padic 2) : Polynomial (Padic 2)) = C ((-5 : ℤ) : Padic 2) := by
        simp
      simp_rw [heq, coeff_add, hC5]
      exact (hC_tend (-5) j).add (hmul_tend _ _ _ _ hX_tend hRtt_tend j)
    have ht1 := hmul_tend _ _ _ _ hQt_tend hR_tend n
    have ht2 : Tendsto (fun k => ((C (10 : ℤ) * (henselSeq g ε k).2).coeff n : Padic 2))
        atTop (nhds ((C (10 : Padic 2) * Rtt).coeff n)) := by
      simpa using hmul_tend _ _ _ _ (hC_tend 10) hRtt_tend n
    have hRt2_tend : ∀ j, Tendsto
        (fun k => (((henselSeq g ε k).2 ^ 2 : Polynomial ℤ).coeff j : Padic 2))
        atTop (nhds ((Rtt ^ 2).coeff j)) := by
      intro j; simp_rw [sq]; exact hmul_tend _ _ _ _ hRtt_tend hRtt_tend j
    have ht3 := hmul_tend _ _ _ _ hX_tend hRt2_tend n
    have hQ2_tend : ∀ j, Tendsto
        (fun k => (((henselSeq g ε k).1 ^ 2 : Polynomial ℤ).coeff j : Padic 2))
        atTop (nhds ((Qt ^ 2).coeff j)) := by
      intro j; simp_rw [sq]; exact hmul_tend _ _ _ _ hQt_tend hQt_tend j
    have ht4 := hmul_tend _ _ _ _ (hC_tend ε) hQ2_tend n
    have ht5 : Tendsto
        (fun _ : ℕ => ((C (20 : ℤ) * rhsPoly g).coeff n : Padic 2))
        atTop (nhds ((C (20 : Padic 2) * (rhsPoly g).map (Int.castRingHom (Padic 2))).coeff n)) := by
      have : ((C (20 : ℤ) * rhsPoly g).coeff n : Padic 2) =
          (C (20 : Padic 2) * (rhsPoly g).map (Int.castRingHom (Padic 2))).coeff n := by
        simp [coeff_C_mul, coeff_map]
      rw [this]
      exact tendsto_const_nhds
    have hE_tend_lim : Tendsto
        (fun k => ((Etilde g ε (henselSeq g ε k).1 (henselSeq g ε k).2).coeff n : Padic 2))
        atTop (nhds ((Qt * (C (-5) + X * Rtt) - C 10 * Rtt + X * Rtt ^ 2 +
          C (ε : Padic 2) * Qt ^ 2 -
          C 20 * (rhsPoly g).map (Int.castRingHom (Padic 2))).coeff n)) := by
      have heq : ∀ k, ((Etilde g ε (henselSeq g ε k).1 (henselSeq g ε k).2).coeff n : Padic 2) =
          (((henselSeq g ε k).1 * (C (-5) + X * (henselSeq g ε k).2)).coeff n : Padic 2) -
          ((C 10 * (henselSeq g ε k).2).coeff n : Padic 2) +
          ((X * (henselSeq g ε k).2 ^ 2).coeff n : Padic 2) +
          ((C ε * (henselSeq g ε k).1 ^ 2).coeff n : Padic 2) -
          ((C 20 * rhsPoly g).coeff n : Padic 2) := by
        intro k; dsimp only [Etilde]; simp
      simp_rw [heq, coeff_sub, coeff_add]
      exact ((((ht1.sub ht2).add ht3).add ht4).sub ht5)
    exact tendsto_nhds_unique hE_tend_lim hE_tend_zero
  have hQt_deg_le : Qt.natDegree ≤ g := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hQt_coeff]
    have : ¬ (j < g + 1) := by omega
    simp [this]
  have hRtt_deg_le : Rtt.natDegree ≤ g - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hRtt_coeff]
    have : ¬ (j < g) := by omega
    simp [this]
  have hqg_ne : Qt.coeff g ≠ 0 := by
    intro hqg0
    have hQt_lt : Qt.natDegree < g := by
      have hle : Qt.natDegree ≤ g - 1 := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro j hj
        by_cases hjg : j = g
        · rw [hjg]; exact hqg0
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      omega
    have hc2g := congrArg (fun p : Polynomial (Padic 2) => p.coeff (2 * g)) hE_eq_zero
    simp only [coeff_sub, coeff_add, coeff_zero] at hc2g
    have h1 : (Qt * (C (-5) + X * Rtt)).coeff (2 * g) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      have hR : (C (-5) + X * Rtt).natDegree ≤ g :=
        (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by rw [natDegree_X]; omega)))
      exact (natDegree_mul_le).trans_lt (by omega)
    have h2 : (C (10 : Padic 2) * Rtt).coeff (2 * g) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le).trans_lt (by simp; omega))
    have h3 : (X * Rtt ^ 2).coeff (2 * g) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      have hsq : (Rtt ^ 2).natDegree ≤ 2 * (g - 1) := (natDegree_pow_le).trans (by omega)
      exact (natDegree_mul_le).trans_lt (by rw [natDegree_X]; omega)
    have h4 : (C (ε : Padic 2) * Qt ^ 2).coeff (2 * g) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      have hsq : (Qt ^ 2).natDegree ≤ 2 * Qt.natDegree := natDegree_pow_le
      exact (natDegree_mul_le).trans_lt (by simp; omega)
    have h5 : (C (20 : Padic 2) * (rhsPoly g).map (Int.castRingHom (Padic 2))).coeff (2 * g) = 20 := by
      rw [coeff_C_mul, coeff_map, rhsPoly_coeff]
      have hlt : 2 * g < 2 * g + 1 := by omega
      simp [hlt]
    rw [h1, h2, h3, h4, h5] at hc2g
    have h20 : (20 : Padic 2) = 0 := by linear_combination -hc2g
    have h20_ne : (20 : Padic 2) ≠ 0 := by
      rw [show (20 : Padic 2) = 4 * 5 by norm_num]
      exact mul_ne_zero (norm_pos_iff.mp (by rw [norm_four_padic]; norm_num))
        (norm_pos_iff.mp (by rw [norm_five_padic]; norm_num))
    exact h20_ne h20
  have hQt_deg : Qt.natDegree = g := le_antisymm hQt_deg_le (le_natDegree_of_ne_zero hqg_ne)
  have hq0_init : ((henselSeq g ε 0).1.coeff 0 : Padic 2) = 1 := by
    dsimp only [henselSeq]
    rw [liftZ2_coeff]
    have h0 : 0 < (Q0 g).natDegree + 1 := by omega
    simp only [h0, ite_true]
    have hval : (Q0 g).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero]
      exact Q0_eval_zero g
    rw [hval]
    have h1val : ((1 : ZMod 2).val : ℕ) = 1 := by decide
    rw [h1val]
    simp
  refine ⟨Qt, Rtt, hQt_deg, ?_, ?_, ?_, hE_eq_zero⟩
  · intro j
    rw [hQt_coeff]
    split_ifs
    · exact hq_le j
    · simp
  · intro j
    rw [hRtt_coeff]
    split_ifs
    · exact hrt_le j
    · simp
  · rw [hQt_coeff]
    have h0 : 0 < g + 1 := by omega
    simp only [h0, ite_true]
    simpa [hq0_init] using hq_sub 0

/-! ### Part 4: Polynomial witnesses and elementary `AdjoinRoot F` ideal equality -/

private lemma norm_eval_le_one (p : Polynomial (Padic 2)) (z : Padic 2)
    (hp : ∀ j, ‖p.coeff j‖ ≤ 1) (hz : ‖z‖ ≤ 1) : ‖p.eval z‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  induction (p.natDegree + 1) with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    apply (norm_add_le_max _ _).trans
    refine max_le ih ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_mul (hp n) (pow_le_one₀ (norm_nonneg z) hz) (by positivity) zero_le_one).trans
      (by norm_num)

private lemma isCoprime_f_deriv (g : ℕ) :
    let l := 2 * g + 1
    let f : Polynomial (Padic 2) := 5 * (4 * X ^ l + 1)
    IsCoprime f (Polynomial.derivative f) := by
  intro l f
  have hl_ne : (l : Padic 2) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h5_ne : (5 : Padic 2) ≠ 0 := norm_pos_iff.mp (by rw [norm_five_padic]; norm_num)
  have hderiv : Polynomial.derivative f = C (20 * (l : Padic 2)) * X ^ (2 * g) := by
    dsimp only [f, l]
    have hf' : (5 : Polynomial (Padic 2)) * (4 * X ^ (2 * g + 1) + 1) =
        C 20 * X ^ (2 * g + 1) + C 5 := by
      simp only [map_ofNat]; ring
    rw [hf', derivative_add, derivative_C, add_zero, derivative_C_mul, derivative_X_pow]
    rw [show 2 * g + 1 - 1 = 2 * g by omega]
    simp only [map_mul, map_ofNat, map_natCast]
    ring
  refine ⟨C (5 : Padic 2)⁻¹, C (-(5 * (l : Padic 2))⁻¹) * X, ?_⟩
  rw [hderiv]
  have h1 : C (5 : Padic 2)⁻¹ * f = C 4 * X ^ (2 * g + 1) + 1 := by
    dsimp only [f, l]
    have hf' : (5 : Polynomial (Padic 2)) * (4 * X ^ (2 * g + 1) + 1) =
        C 5 * (C 4 * X ^ (2 * g + 1) + 1) := by simp only [map_ofNat]
    rw [hf', ← mul_assoc, ← map_mul, inv_mul_cancel₀ h5_ne, map_one, one_mul]
  have h2 : C (-(5 * (l : Padic 2))⁻¹) * X * (C (20 * (l : Padic 2)) * X ^ (2 * g)) =
      -(C 4 * X ^ (2 * g + 1)) := by
    have hc : (-(5 * (l : Padic 2))⁻¹) * (20 * (l : Padic 2)) = -4 := by
      calc (-(5 * (l : Padic 2))⁻¹) * (20 * (l : Padic 2))
          = -4 * ((5 * (l : Padic 2))⁻¹ * (5 * (l : Padic 2))) := by ring
        _ = -4 := by rw [inv_mul_cancel₀ (mul_ne_zero h5_ne hl_ne), mul_one]
    calc C (-(5 * (l : Padic 2))⁻¹) * X * (C (20 * (l : Padic 2)) * X ^ (2 * g))
        = (C (-(5 * (l : Padic 2))⁻¹) * C (20 * (l : Padic 2))) * (X ^ (2 * g) * X) := by ring
      _ = C ((-(5 * (l : Padic 2))⁻¹) * (20 * (l : Padic 2))) * X ^ (2 * g + 1) := by
            rw [← map_mul, ← pow_succ]
      _ = C (-4) * X ^ (2 * g + 1) := by rw [hc]
      _ = -(C 4 * X ^ (2 * g + 1)) := by simp
  rw [h1, h2]
  ring

private lemma isCoprime_u_v_of_sq_eq {f u v A q : Polynomial (Padic 2)} {b x : Padic 2}
    (hb : b ≠ 0) (hf_sep : IsCoprime f (Polynomial.derivative f))
    (hAv : A + C b * v = u * q)
    (hsq : A ^ 2 - C (b ^ 2) * f = (X - 1) * (X - C x) * u ^ 2) :
    IsCoprime u (C 2 * v) := by
  have huv : IsCoprime u v := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    set d := EuclideanDomain.gcd u v
    have hdu : d ∣ u := EuclideanDomain.gcd_dvd_left u v
    have hdv : d ∣ v := EuclideanDomain.gcd_dvd_right u v
    have hdA : d ∣ A := by
      have h1 : A = u * q - C b * v := by linear_combination hAv
      rw [h1]
      exact dvd_sub (dvd_mul_of_dvd_left hdu q) (dvd_mul_of_dvd_right hdv _)
    have hd2f : d ^ 2 ∣ f := by
      have h1 : C (b ^ 2) * f = A ^ 2 - (X - 1) * (X - C x) * u ^ 2 := by
        linear_combination -hsq
      have hd2_bf : d ^ 2 ∣ C (b ^ 2) * f := by
        rw [h1]
        exact dvd_sub (pow_dvd_pow_of_dvd hdA 2)
          (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdu 2) _)
      rcases hd2_bf with ⟨r, hr⟩
      refine ⟨C ((b ^ 2)⁻¹) * r, ?_⟩
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      calc f = C ((b ^ 2)⁻¹) * (C (b ^ 2) * f) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb2, map_one, one_mul]
        _ = C ((b ^ 2)⁻¹) * (d ^ 2 * r) := by rw [hr]
        _ = d ^ 2 * (C ((b ^ 2)⁻¹) * r) := by ring
    rcases hd2f with ⟨r, hr⟩
    have hdf : d ∣ f := ⟨d * r, by rw [hr]; ring⟩
    have hdf' : d ∣ Polynomial.derivative f := by
      rw [hr, derivative_mul, derivative_pow]
      refine ⟨2 * Polynomial.derivative d * r + d * Polynomial.derivative r, ?_⟩
      simp only [Nat.cast_ofNat, map_ofNat]
      ring
    rcases hf_sep with ⟨s, t, hst⟩
    have hd1 : d ∣ 1 := by
      rw [← hst]
      exact dvd_add (dvd_mul_of_dvd_right hdf s) (dvd_mul_of_dvd_right hdf' t)
    exact isUnit_of_dvd_one hd1
  have h2u : IsUnit (C (2 : Padic 2)) := by
    have h2 : (2 : Padic 2) ≠ 0 := norm_pos_iff.mp (by rw [norm_two_padic]; norm_num)
    exact isUnit_C.2 (isUnit_iff_ne_zero.2 h2)
  rw [mul_comm]
  exact (isCoprime_mul_unit_right_right h2u u v).2 huv

private lemma isCoprime_linear_of_eval_ne {p : Polynomial (Padic 2)} {a : Padic 2}
    (ha : p.eval a ≠ 0) : IsCoprime p (X - C a) := by
  have hdvd : (X - C a) ∣ (p - C (p.eval a)) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  rcases hdvd with ⟨q, hq⟩
  refine ⟨C (p.eval a)⁻¹, -C (p.eval a)⁻¹ * q, ?_⟩
  have h1 : p - (X - C a) * q = C (p.eval a) := by linear_combination hq
  calc C (p.eval a)⁻¹ * p + -C (p.eval a)⁻¹ * q * (X - C a)
      = C (p.eval a)⁻¹ * (p - (X - C a) * q) := by ring
    _ = C (p.eval a)⁻¹ * C (p.eval a) := by rw [h1]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]

private lemma adjoinRoot_of_mul_cancel {f D : Polynomial (Padic 2)} (hD : D ≠ 0)
    (δ : AdjoinRoot ((Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f))
    (h : AdjoinRoot.of _ D * δ = 0) : δ = 0 := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective δ
  set F : Polynomial (Polynomial (Padic 2)) :=
    (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
  have hFm : F.Monic := monic_X_pow_sub_C f (by omega)
  have hFd : F.natDegree = 2 := by dsimp only [F]; exact natDegree_X_pow_sub_C f
  have hmk : AdjoinRoot.mk F (C D * g) = 0 := by
    rw [map_mul]
    exact h
  have hdvd : F ∣ C D * g := AdjoinRoot.mk_eq_zero.1 hmk
  set r := g %ₘ F
  have hgr : r + F * (g /ₘ F) = g := modByMonic_add_div g F
  have hFr : F ∣ C D * r := by
    have h1 : C D * r = C D * g - F * (C D * (g /ₘ F)) := by
      have := congrArg (fun p => C D * p) hgr
      linear_combination this
    rw [h1]
    exact dvd_sub hdvd (dvd_mul_right F _)
  have hr0 : r = 0 := by
    by_contra hr_ne
    have hCDr_ne : C D * r ≠ 0 := mul_ne_zero (C_ne_zero.2 hD) hr_ne
    have hle := Polynomial.natDegree_le_of_dvd hFr hCDr_ne
    have hF_ne1 : F ≠ 1 := by
      intro h1; have := congrArg Polynomial.natDegree h1; rw [hFd, natDegree_one] at this; omega
    have hr_lt : r.natDegree < F.natDegree := natDegree_modByMonic_lt g hFm hF_ne1
    have hdeg_eq : (C D * r).natDegree = r.natDegree := natDegree_C_mul hD
    omega
  rw [hr0, zero_add] at hgr
  exact AdjoinRoot.mk_eq_zero.2 ⟨g /ₘ F, hgr.symm⟩

private lemma span_of_inter_coprime {R : Type*} [CommRing R] {S : Type*} [CommRing S]
    (φ : R →+* S) {a b : R} (hc : IsCoprime a b) {z : S}
    (ha : z ∈ Ideal.span ({φ a} : Set S)) (hb : z ∈ Ideal.span ({φ b} : Set S)) :
    z ∈ Ideal.span ({φ (a * b)} : Set S) := by
  rcases Ideal.mem_span_singleton.1 ha with ⟨w₁, hw₁⟩
  rcases Ideal.mem_span_singleton.1 hb with ⟨w₂, hw₂⟩
  rcases hc with ⟨r, s, hrs⟩
  rw [Ideal.mem_span_singleton]
  refine ⟨φ r * w₂ + φ s * w₁, ?_⟩
  have h1 : φ r * φ a + φ s * φ b = 1 := by
    have := congrArg φ hrs
    simpa [map_add, map_mul, map_one] using this
  calc z = (φ r * φ a + φ s * φ b) * z := by rw [h1, one_mul]
    _ = φ r * φ a * z + φ s * φ b * z := by ring
    _ = φ r * φ a * (φ b * w₂) + φ s * φ b * (φ a * w₁) := by rw [← hw₂, ← hw₁]
    _ = φ (a * b) * (φ r * w₂ + φ s * w₁) := by rw [map_mul]; ring

private lemma mem_mul_of_coprime_three {S : Type*} [CommRing S] {I₁ I₂ I₃ : Ideal S}
    (h12 : I₁ ⊔ I₂ = ⊤) (h13 : I₁ ⊔ I₃ = ⊤) (h23 : I₂ ⊔ I₃ = ⊤)
    {z : S} (hz1 : z ∈ I₁) (hz2 : z ∈ I₂) (hz3 : z ∈ I₃) :
    z ∈ I₁ * I₂ * I₃ := by
  have hm12 : z ∈ I₁ * I₂ := by
    have h1 : (1 : S) ∈ I₁ ⊔ I₂ := by rw [h12]; trivial
    rcases Submodule.mem_sup.1 h1 with ⟨a, ha, b, hb, hab⟩
    have heq : z = a * z + z * b := by
      calc z = (a + b) * z := by rw [hab, one_mul]
        _ = a * z + z * b := by ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul ha hz2) (Ideal.mul_mem_mul hz1 hb)
  have h12_3 : (I₁ * I₂) ⊔ I₃ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h1 : (1 : S) ∈ I₁ ⊔ I₃ := by rw [h13]; trivial
    have h2 : (1 : S) ∈ I₂ ⊔ I₃ := by rw [h23]; trivial
    rcases Submodule.mem_sup.1 h1 with ⟨a₁, ha₁, c₁, hc₁, h1eq⟩
    rcases Submodule.mem_sup.1 h2 with ⟨a₂, ha₂, c₂, hc₂, h2eq⟩
    have hx : x = (a₁ * a₂) * x + (a₁ * c₂ + c₁ * a₂ + c₁ * c₂) * x := by
      have : (a₁ + c₁) * (a₂ + c₂) = 1 := by rw [h1eq, h2eq, one_mul]
      linear_combination -x * this
    rw [hx]
    refine Submodule.mem_sup.2 ⟨(a₁ * a₂) * x,
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul ha₁ ha₂),
      (a₁ * c₂ + c₁ * a₂ + c₁ * c₂) * x, ?_, rfl⟩
    have hmem : a₁ * c₂ + c₁ * a₂ + c₁ * c₂ ∈ I₃ :=
      Ideal.add_mem _
        (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hc₂) (Ideal.mul_mem_right _ _ hc₁))
        (Ideal.mul_mem_right _ _ hc₁)
    exact Ideal.mul_mem_right _ _ hmem
  have h1 : (1 : S) ∈ (I₁ * I₂) ⊔ I₃ := by rw [h12_3]; trivial
  rcases Submodule.mem_sup.1 h1 with ⟨a, ha, b, hb, hab⟩
  have heq : z = a * z + z * b := by
    calc z = (a + b) * z := by rw [hab, one_mul]
      _ = a * z + z * b := by ring
  rw [heq]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul ha hz3) (Ideal.mul_mem_mul hm12 hb)

private lemma main_half_poly (g : ℕ) (hg : 1 ≤ g) (x : Padic 2) (hx : x = 1 + 4 ∨ x = 1 - 4)
    (y : Padic 2) (hy_eq : 5 * y ^ 2 = 4 * x ^ (2 * g + 1) + 1) (hy_norm : ‖y - 1‖ ≤ (1 : ℝ) / 4) :
    let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
    ∃ (u v A q : Polynomial (Padic 2)) (b : Padic 2),
      b ≠ 0 ∧ u.Monic ∧ u.natDegree = g ∧ v.natDegree < u.natDegree ∧
      A + C b * v = u * q ∧
      A ^ 2 - C (b ^ 2) * f = (X - 1) * (X - C x) * u ^ 2 ∧
      u ∣ f - v ^ 2 ∧
      A.eval 1 = -5 * b ∧ A.eval x = 5 * b * y ∧
      u.eval 1 ≠ 0 ∧ u.eval x ≠ 0 := by
  intro f
  let ε : ℤ := if x = 1 + 4 then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by
    dsimp only [ε]; split_ifs <;> simp
  have hx_eq : x = 1 + 4 * (ε : Padic 2) := by
    rcases hx with hx1 | hx2
    · dsimp only [ε]; simp only [hx1, ite_true]; norm_num
    · by_cases heq : x = 1 + 4
      · dsimp only [ε]; simp only [heq, ite_true]; norm_num
      · dsimp only [ε]; simp only [heq, ite_false]; rw [hx2]; norm_num
  obtain ⟨Qt, Rtt, hQt_deg, hQt_norm, hRtt_norm, hQt0_norm, hE_padic⟩ :=
    exists_padic_QR g hg ε hε
  let T : Polynomial (Padic 2) := X - 1
  let Q : Polynomial (Padic 2) := Qt.comp T
  let Rt : Polynomial (Padic 2) := Rtt.comp T
  let R : Polynomial (Padic 2) := C (-5) + T * Rt
  let P : Polynomial (Padic 2) := T * Q + C 2 * R
  have hE_comp : T * Q * R + R ^ 2 + C (ε : Padic 2) * T * Q ^ 2 = f := by
    have hmulT := congrArg (fun p : Polynomial (Padic 2) => (X * p).comp T) hE_padic
    simp only [mul_zero, zero_comp] at hmulT
    have hrhs_comp :
        T * ((rhsPoly g).map (Int.castRingHom (Padic 2))).comp T = X ^ (2 * g + 1) - 1 := by
      have hmap_rhs : X * (rhsPoly g).map (Int.castRingHom (Padic 2)) = (1 + X) ^ (2 * g + 1) - 1 := by
        have h := congrArg (Polynomial.map (Int.castRingHom (Padic 2))) (X_mul_rhsPoly g)
        simpa [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_one, Polynomial.map_X] using h
      have hcomp := congrArg (fun p => p.comp T) hmap_rhs
      rw [mul_comp, X_comp, sub_comp, pow_comp, add_comp, one_comp, X_comp] at hcomp
      have h1T : (1 : Polynomial (Padic 2)) + T = X := by dsimp only [T]; ring
      rwa [h1T] at hcomp
    have hlhs :
        X * (Qt * (C (-5) + X * Rtt) - C 10 * Rtt + X * Rtt ^ 2 +
          C (ε : Padic 2) * Qt ^ 2 -
          C 20 * (rhsPoly g).map (Int.castRingHom (Padic 2))) =
        X * Qt * (C (-5) + X * Rtt) + (C (-5) + X * Rtt) ^ 2 +
          C (ε : Padic 2) * X * Qt ^ 2 - C 25 -
          C 20 * (X * (rhsPoly g).map (Int.castRingHom (Padic 2))) := by
      simp only [map_neg, map_ofNat]
      ring
    rw [hlhs] at hmulT
    simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp] at hmulT
    rw [hrhs_comp] at hmulT
    have hf_eq : f = C 25 + C 20 * (X ^ (2 * g + 1) - 1) := by
      dsimp only [f]; simp only [map_ofNat]; ring
    rw [hf_eq]
    change T * Q * R + R ^ 2 + C (ε : Padic 2) * T * Q ^ 2 - C 25 -
      C 20 * (X ^ (2 * g + 1) - 1) = 0 at hmulT
    linear_combination hmulT
  have hP_sq : P ^ 2 - C 4 * f = (X - 1) * (X - C x) * Q ^ 2 := by
    have hTx : X - C x = T - C (4 * (ε : Padic 2)) := by
      dsimp only [T]
      rw [hx_eq, map_add, map_one, map_mul, map_ofNat]
      ring
    rw [hTx, ← hE_comp]
    dsimp only [P]
    simp only [map_mul, map_ofNat]
    ring
  have hT_deg : T.natDegree = 1 := natDegree_X_sub_C 1
  have hQ_deg : Q.natDegree = g := by
    dsimp only [Q]
    rw [natDegree_comp, hQt_deg, hT_deg, mul_one]
  let c : Padic 2 := Q.leadingCoeff
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hQ_deg; omega
  have hc_ne : c ≠ 0 := leadingCoeff_ne_zero.2 hQ_ne
  let b : Padic 2 := 2 / c
  have h2_ne : (2 : Padic 2) ≠ 0 := norm_pos_iff.mp (by rw [norm_two_padic]; norm_num)
  have hb_ne : b ≠ 0 := div_ne_zero h2_ne hc_ne
  let u : Polynomial (Padic 2) := C c⁻¹ * Q
  let A : Polynomial (Padic 2) := C c⁻¹ * P
  have hu_monic : u.Monic := by
    dsimp only [u, Monic]
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc_ne]
  have hu_deg : u.natDegree = g := by
    dsimp only [u]
    rw [natDegree_C_mul (inv_ne_zero hc_ne), hQ_deg]
  have hu_ne1 : u ≠ 1 := by
    intro h1; have := congrArg Polynomial.natDegree h1; rw [hu_deg, natDegree_one] at this; omega
  have hA_sq : A ^ 2 - C (b ^ 2) * f = (X - 1) * (X - C x) * u ^ 2 := by
    have hcb : C ((c⁻¹) ^ 2) * C (4 : Padic 2) = C (b ^ 2) := by
      rw [← map_mul]; congr 1; dsimp only [b]; rw [div_eq_mul_inv]; ring
    have hA2 : A ^ 2 = C ((c⁻¹) ^ 2) * P ^ 2 := by
      dsimp only [A]; rw [mul_pow, ← map_pow]
    have hu2 : u ^ 2 = C ((c⁻¹) ^ 2) * Q ^ 2 := by
      dsimp only [u]; rw [mul_pow, ← map_pow]
    rw [hA2, hu2, ← hcb, mul_assoc, ← mul_sub, hP_sq]
    ring
  let v : Polynomial (Padic 2) := (-(C b⁻¹ * A)) %ₘ u
  have hv_deg : v.natDegree < u.natDegree := natDegree_modByMonic_lt _ hu_monic hu_ne1
  let q : Polynomial (Padic 2) := -(C b * ((-(C b⁻¹ * A)) /ₘ u))
  have hAv : A + C b * v = u * q := by
    have hdm : v + u * ((-(C b⁻¹ * A)) /ₘ u) = -(C b⁻¹ * A) :=
      modByMonic_add_div (-(C b⁻¹ * A)) u
    have hmul := congrArg (fun p => C b * p) hdm
    have hbb : C b * C b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb_ne, map_one]
    dsimp only [q]
    linear_combination hmul - A * hbb
  have hu_dvd : u ∣ f - v ^ 2 := by
    have hbf : C (b ^ 2) * (f - v ^ 2) =
        u * (q * (A - C b * v) - (X - 1) * (X - C x) * u) := by
      have h1 : A ^ 2 - C (b ^ 2) * v ^ 2 = (A + C b * v) * (A - C b * v) := by
        rw [map_pow]; ring
      have h2 : C (b ^ 2) * f = A ^ 2 - (X - 1) * (X - C x) * u ^ 2 := by
        linear_combination -hA_sq
      linear_combination h2 + h1 + (A - C b * v) * hAv
    refine ⟨C ((b ^ 2)⁻¹) * (q * (A - C b * v) - (X - 1) * (X - C x) * u), ?_⟩
    have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb_ne
    calc f - v ^ 2 = C ((b ^ 2)⁻¹) * (C (b ^ 2) * (f - v ^ 2)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb2, map_one, one_mul]
      _ = C ((b ^ 2)⁻¹) * (u * (q * (A - C b * v) - (X - 1) * (X - C x) * u)) := by rw [hbf]
      _ = u * (C ((b ^ 2)⁻¹) * (q * (A - C b * v) - (X - 1) * (X - C x) * u)) := by ring
  have hQ_eval1_norm : ‖Q.eval 1‖ = 1 := by
    have hQ1 : Q.eval 1 = Qt.coeff 0 := by
      dsimp only [Q, T]
      rw [eval_comp, eval_sub, eval_X, eval_one, sub_self, coeff_zero_eq_eval_zero]
    rw [hQ1, show Qt.coeff 0 = (Qt.coeff 0 - 1) + 1 by ring,
      norm_add_eq_max_of_norm_ne_norm]
    · rw [norm_one]; exact max_eq_right (hQt0_norm.trans (by norm_num))
    · rw [norm_one]; exact ne_of_lt (lt_of_le_of_lt hQt0_norm (by norm_num))
  have hQ_evalx_norm : ‖Q.eval x‖ = 1 := by
    have h4ε : ‖(4 * (ε : Padic 2))‖ = (1 : ℝ) / 4 := by
      rw [norm_mul, norm_four_padic]
      rcases hε with h1 | h1 <;> simp [h1]
    have hQx_sub : ‖Q.eval x - Qt.coeff 0‖ ≤ (1 : ℝ) / 4 := by
      have hQx : Q.eval x = Qt.eval (4 * (ε : Padic 2)) := by
        dsimp only [Q, T]
        rw [eval_comp, eval_sub, eval_X, eval_one, hx_eq, add_sub_cancel_left]
      rw [hQx]
      have hdvd : (X : Polynomial (Padic 2)) ∣ (Qt - C (Qt.coeff 0)) := by
        rw [show (X : Polynomial (Padic 2)) = X - C 0 by simp, dvd_iff_isRoot, IsRoot.def,
          eval_sub, eval_C, coeff_zero_eq_eval_zero, sub_self]
      rcases hdvd with ⟨S, hS⟩
      have hS_norm : ∀ j, ‖S.coeff j‖ ≤ 1 := by
        intro j
        have hc := congrArg (fun p : Polynomial (Padic 2) => p.coeff (j + 1)) hS
        simp only [coeff_sub, coeff_C_succ, sub_zero, coeff_X_mul] at hc
        rw [← hc]
        exact hQt_norm (j + 1)
      have hev := congrArg (Polynomial.eval (4 * (ε : Padic 2))) hS
      simp only [eval_sub, eval_C, eval_mul, eval_X] at hev
      rw [hev, norm_mul, h4ε]
      have hSev : ‖S.eval (4 * (ε : Padic 2))‖ ≤ 1 :=
        norm_eval_le_one S _ hS_norm (by rw [h4ε]; norm_num)
      linarith
    have hQ0 : ‖Qt.coeff 0‖ = 1 := by
      rw [show Qt.coeff 0 = (Qt.coeff 0 - 1) + 1 by ring, norm_add_eq_max_of_norm_ne_norm]
      · rw [norm_one]; exact max_eq_right (hQt0_norm.trans (by norm_num))
      · rw [norm_one]; exact ne_of_lt (lt_of_le_of_lt hQt0_norm (by norm_num))
    rw [show Q.eval x = (Q.eval x - Qt.coeff 0) + Qt.coeff 0 by ring,
      norm_add_eq_max_of_norm_ne_norm]
    · rw [hQ0]; exact max_eq_right (hQx_sub.trans (by norm_num))
    · rw [hQ0]; exact ne_of_lt (lt_of_le_of_lt hQx_sub (by norm_num))
  have hA_eval1 : A.eval 1 = -5 * b := by
    dsimp only [A, P, R, T, b]
    simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, eval_one, sub_self, zero_mul, zero_add]
    rw [div_eq_mul_inv]
    ring
  have hA_evalx : A.eval x = 5 * b * y := by
    have hsqx := congrArg (Polynomial.eval x) hA_sq
    simp only [eval_sub, eval_pow, eval_mul, eval_C, eval_X, sub_self, mul_zero, zero_mul,
      sub_eq_zero] at hsqx
    have hfx : f.eval x = 25 * y ^ 2 := by
      have hf' : f = C 5 * (C 4 * X ^ (2 * g + 1) + 1) := by
        dsimp only [f]; simp only [map_ofNat]
      rw [hf']
      simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one]
      linear_combination -5 * hy_eq
    rw [hfx] at hsqx
    have hpm : A.eval x = 5 * b * y ∨ A.eval x = -(5 * b * y) := by
      have h0 : (A.eval x - 5 * b * y) * (A.eval x + 5 * b * y) = 0 := by linear_combination hsqx
      rcases mul_eq_zero.1 h0 with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    rcases hpm with hpos | hneg
    · exact hpos
    · exfalso
      have hAx_expr : A.eval x = b * (R.eval x + 2 * (ε : Padic 2) * Q.eval x) := by
        dsimp only [A, P, T, b]
        simp only [eval_mul, eval_C, eval_add, eval_sub, eval_X, eval_one]
        rw [hx_eq, div_eq_mul_inv]
        ring
      have hrel : 2 * (ε : Padic 2) * Q.eval x = (-5 * (y - 1)) - (R.eval x + 5) := by
        have hb_eq : b * (R.eval x + 2 * (ε : Padic 2) * Q.eval x) = b * (-5 * y) := by
          rw [← hAx_expr, hneg]; ring
        have := mul_left_cancel₀ hb_ne hb_eq
        linear_combination this
      have hR_sub : ‖R.eval x + 5‖ ≤ (1 : ℝ) / 4 := by
        have hRx : R.eval x + 5 = 4 * (ε : Padic 2) * Rtt.eval (4 * (ε : Padic 2)) := by
          dsimp only [R, Rt, T]
          simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X, eval_one, eval_comp]
          rw [hx_eq, add_sub_cancel_left]
          ring
        rw [hRx, norm_mul]
        have h4ε : ‖(4 * (ε : Padic 2))‖ = (1 : ℝ) / 4 := by
          rw [norm_mul, norm_four_padic]
          rcases hε with h1 | h1 <;> simp [h1]
        rw [h4ε]
        have hRtt_ev : ‖Rtt.eval (4 * (ε : Padic 2))‖ ≤ 1 :=
          norm_eval_le_one Rtt _ hRtt_norm (by rw [h4ε]; norm_num)
        linarith
      have h5y : ‖-5 * (y - 1)‖ ≤ (1 : ℝ) / 4 := by
        rw [norm_mul, norm_neg, norm_five_padic, one_mul]
        exact hy_norm
      have hrhs_le : ‖(-5 * (y - 1)) - (R.eval x + 5)‖ ≤ (1 : ℝ) / 4 := by
        rw [sub_eq_add_neg]
        exact (norm_add_le_max _ _).trans (max_le h5y (by rw [norm_neg]; exact hR_sub))
      have hlhs_eq : ‖2 * (ε : Padic 2) * Q.eval x‖ = (1 : ℝ) / 2 := by
        rw [norm_mul, norm_mul, norm_two_padic, hQ_evalx_norm, mul_one]
        rcases hε with h1 | h1 <;> simp [h1]
      rw [hrel] at hlhs_eq
      linarith
  have hu_eval1 : u.eval 1 ≠ 0 := by
    dsimp only [u]; rw [eval_mul, eval_C]
    exact mul_ne_zero (inv_ne_zero hc_ne) (norm_pos_iff.mp (by rw [hQ_eval1_norm]; norm_num))
  have hu_evalx : u.eval x ≠ 0 := by
    dsimp only [u]; rw [eval_mul, eval_C]
    exact mul_ne_zero (inv_ne_zero hc_ne) (norm_pos_iff.mp (by rw [hQ_evalx_norm]; norm_num))
  exact ⟨u, v, A, q, b, hb_ne, hu_monic, hu_deg, hv_deg, hAv, hA_sq, hu_dvd,
    hA_eval1, hA_evalx, hu_eval1, hu_evalx⟩

private lemma main_half_ideal (g : ℕ) (x y b : Padic 2)
    (u v A q : Polynomial (Padic 2))
    (hx_ne1 : x ≠ 1) (hy_eq : 5 * y ^ 2 = 4 * x ^ (2 * g + 1) + 1)
    (hb_ne : b ≠ 0) (hu_monic : u.Monic)
    (hAv : A + C b * v = u * q)
    (hA_sq : A ^ 2 - C (b ^ 2) * (5 * (4 * X ^ (2 * g + 1) + 1)) = (X - 1) * (X - C x) * u ^ 2)
    (hu_dvd : u ∣ 5 * (4 * X ^ (2 * g + 1) + 1) - v ^ 2)
    (hA_eval1 : A.eval 1 = -5 * b) (hA_evalx : A.eval x = 5 * b * y)
    (hu_eval1 : u.eval 1 ≠ 0) (hu_evalx : u.eval x ≠ 0) :
    let f : Polynomial (Padic 2) := 5 * (4 * X ^ (2 * g + 1) + 1)
    let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
    let I := fun (u₀ v₀ : Polynomial (Padic 2)) =>
      Ideal.span ({AdjoinRoot.of F u₀, AdjoinRoot.root F - AdjoinRoot.of F v₀} : Set (AdjoinRoot F))
    Submodule.IsPrincipal ((I u v) ^ 2 * I (X - C x) (C (-5 * y)) * I (X - 1) (C 5)) := by
  intro f F I
  have hcop_uv : IsCoprime u (C 2 * v) :=
    isCoprime_u_v_of_sq_eq hb_ne (isCoprime_f_deriv g) hAv hA_sq
  have hcop_u2_2v : IsCoprime (u ^ 2) (C 2 * v) := hcop_uv.pow_left
  have hcop_u_1 : IsCoprime u (X - 1) := by
    simpa [map_one] using isCoprime_linear_of_eval_ne hu_eval1
  have hcop_u_x : IsCoprime u (X - C x) := isCoprime_linear_of_eval_ne hu_evalx
  have hcop_x_1 : IsCoprime (X - C x) (X - 1) := by
    have hev : (X - C x).eval 1 ≠ 0 := by
      simp only [eval_sub, eval_X, eval_C]
      intro h0; exact hx_ne1 (by linear_combination -h0)
    simpa [map_one] using isCoprime_linear_of_eval_ne hev
  let ofF := AdjoinRoot.of F
  let Y := AdjoinRoot.root F
  have hY2 : Y ^ 2 = ofF f := by
    have hroot := AdjoinRoot.eval₂_root F
    dsimp only [F, Y, ofF] at hroot ⊢
    rw [eval₂_sub, eval₂_X_pow, eval₂_C] at hroot
    exact sub_eq_zero.1 hroot
  let α : AdjoinRoot F := ofF A + ofF (C b) * Y
  let αbar : AdjoinRoot F := ofF A - ofF (C b) * Y
  let D : Polynomial (Padic 2) := (X - 1) * (X - C x) * u ^ 2
  have hD_ne : D ≠ 0 := by
    have h1 : X - (1 : Polynomial (Padic 2)) ≠ 0 := by
      simpa [map_one] using X_sub_C_ne_zero (1 : Padic 2)
    exact mul_ne_zero (mul_ne_zero h1 (X_sub_C_ne_zero x)) (pow_ne_zero 2 hu_monic.ne_zero)
  have hα_prod : α * αbar = ofF D := by
    calc α * αbar = (ofF A) ^ 2 - (ofF (C b)) ^ 2 * Y ^ 2 := by dsimp only [α, αbar]; ring
      _ = ofF (A ^ 2 - C (b ^ 2) * f) := by
          rw [hY2, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_sub]
      _ = ofF D := by rw [hA_sq]
  let J₁ : Ideal (AdjoinRoot F) := (I u v) ^ 2
  let J₂ : Ideal (AdjoinRoot F) := I (X - C x) (C (-5 * y))
  let J₃ : Ideal (AdjoinRoot F) := I (X - 1) (C 5)
  have hsup_cop : ∀ {p₁ p₂ : Polynomial (Padic 2)} {K₁ K₂ : Ideal (AdjoinRoot F)},
      IsCoprime p₁ p₂ → ofF p₁ ∈ K₁ → ofF p₂ ∈ K₂ → K₁ ⊔ K₂ = ⊤ := by
    intro p₁ p₂ K₁ K₂ hcop hp₁ hp₂
    rcases hcop with ⟨r, s, hrs⟩
    rw [eq_top_iff]
    intro z _
    have h1 : ofF r * ofF p₁ + ofF s * ofF p₂ = 1 := by
      have := congrArg ofF hrs
      simpa [map_add, map_mul, map_one] using this
    rw [show z = (ofF r * ofF p₁) * z + (ofF s * ofF p₂) * z by
      rw [← add_mul, h1, one_mul]]
    exact Submodule.mem_sup.2 ⟨(ofF r * ofF p₁) * z,
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hp₁),
      (ofF s * ofF p₂) * z,
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hp₂), rfl⟩
  have hu_mem : ofF u ∈ I u v := Ideal.subset_span (Set.mem_insert _ _)
  have hYv_mem : Y - ofF v ∈ I u v := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hu2_mem : ofF (u ^ 2) ∈ J₁ := by
    change ofF (u ^ 2) ∈ (I u v) ^ 2
    rw [map_pow, pow_two, pow_two]
    exact Ideal.mul_mem_mul hu_mem hu_mem
  have hXx_mem : ofF (X - C x) ∈ J₂ := Ideal.subset_span (Set.mem_insert _ _)
  have hYx_mem : Y - ofF (C (-5 * y)) ∈ J₂ :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hX1_mem : ofF (X - 1) ∈ J₃ := Ideal.subset_span (Set.mem_insert _ _)
  have hY1_mem : Y - ofF (C 5) ∈ J₃ :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hA1_dvd : (X - 1) ∣ (A + C (5 * b)) := by
    have hroot : (A + C (5 * b)).IsRoot 1 := by
      rw [IsRoot.def, eval_add, eval_C, hA_eval1]; ring
    simpa [map_one] using dvd_iff_isRoot.2 hroot
  have hAx_dvd : (X - C x) ∣ (A - C (5 * b * y)) := by
    have hroot : (A - C (5 * b * y)).IsRoot x := by
      rw [IsRoot.def, eval_sub, eval_C, hA_evalx]; ring
    exact dvd_iff_isRoot.2 hroot
  have hα_J₃ : α ∈ J₃ := by
    rcases hA1_dvd with ⟨w₃, hw₃⟩
    have heq : α = ofF (X - 1) * ofF w₃ + ofF (C b) * (Y - ofF (C 5)) := by
      have hA : A = (X - 1) * w₃ - C (5 * b) := by linear_combination hw₃
      dsimp only [α]
      rw [hA, map_sub, map_mul]
      have h5b : ofF (C (5 * b)) = ofF (C b) * ofF (C 5) := by
        rw [← map_mul, ← map_mul, mul_comm]
      rw [h5b]; ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hX1_mem) (Ideal.mul_mem_left _ _ hY1_mem)
  have hα_J₂ : α ∈ J₂ := by
    rcases hAx_dvd with ⟨w₂, hw₂⟩
    have heq : α = ofF (X - C x) * ofF w₂ + ofF (C b) * (Y - ofF (C (-5 * y))) := by
      have hA : A = (X - C x) * w₂ + C (5 * b * y) := by linear_combination hw₂
      dsimp only [α]
      rw [hA, map_add, map_mul]
      have h5by : ofF (C (5 * b * y)) = -(ofF (C b) * ofF (C (-5 * y))) := by
        rw [← map_mul, ← map_mul, ← map_neg, ← map_neg]; congr 2; ring
      rw [h5by]; ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hXx_mem) (Ideal.mul_mem_left _ _ hYx_mem)
  let Cpoly : Polynomial (Padic 2) := q ^ 2 - (X - 1) * (X - C x)
  have hbf_Cpoly : C (b ^ 2) * f = u ^ 2 * Cpoly - C (2 * b) * v * u * q + C (b ^ 2) * v ^ 2 := by
    have h1 : A = u * q - C b * v := by linear_combination hAv
    have h2 : C (b ^ 2) * f = A ^ 2 - (X - 1) * (X - C x) * u ^ 2 := by
      linear_combination -hA_sq
    rw [h2, h1]
    dsimp only [Cpoly]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have hα_J₁ : α ∈ J₁ := by
    rcases hcop_u2_2v with ⟨s, t, hst⟩
    have h1 : ofF s * ofF (u ^ 2) + ofF t * ofF (C 2 * v) = 1 := by
      have := congrArg ofF hst
      simpa [map_add, map_mul, map_one] using this
    have h2vα : ofF (C 2 * v) * α =
        ofF (C b⁻¹ * Cpoly) * ofF (u ^ 2) - ofF (C b) * (Y - ofF v) ^ 2 := by
      have hpoly : C 2 * v * A = C b⁻¹ * Cpoly * u ^ 2 - C b * f - C b * v ^ 2 := by
        have hCb_ne : C b ≠ 0 := C_ne_zero.2 hb_ne
        apply mul_left_cancel₀ hCb_ne
        have hbb : C b * C b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb_ne, map_one]
        have hsqb : C b * C b = C (b ^ 2) := by rw [← map_mul, sq]
        have h1' : C b * (C b⁻¹ * Cpoly * u ^ 2 - C b * f - C b * v ^ 2) =
            u ^ 2 * Cpoly - C (b ^ 2) * f - C (b ^ 2) * v ^ 2 := by
          linear_combination Cpoly * u ^ 2 * hbb - f * hsqb - v ^ 2 * hsqb
        rw [h1', hbf_Cpoly]
        have hA_eq : A = u * q - C b * v := by linear_combination hAv
        rw [hA_eq]
        simp only [map_mul, map_pow, map_ofNat]
        ring
      have hLHS : ofF (C 2 * v) * α = ofF (C 2 * v * A) + ofF (C 2 * v * C b) * Y := by
        calc ofF (C 2 * v) * (ofF A + ofF (C b) * Y)
            = ofF (C 2 * v) * ofF A + (ofF (C 2 * v) * ofF (C b)) * Y := by ring
          _ = ofF (C 2 * v * A) + ofF (C 2 * v * C b) * Y := by rw [← map_mul, ← map_mul]
      have hYsq : (Y - ofF v) ^ 2 = ofF f - ofF (C 2 * v) * Y + ofF (v ^ 2) := by
        have h2 : ofF (C 2 * v) = 2 * ofF v := by rw [map_mul]; simp only [map_ofNat]
        rw [h2, map_pow]
        linear_combination hY2
      have hRHS : ofF (C b⁻¹ * Cpoly) * ofF (u ^ 2) - ofF (C b) * (Y - ofF v) ^ 2 =
          ofF (C b⁻¹ * Cpoly * u ^ 2 - C b * f - C b * v ^ 2) + ofF (C 2 * v * C b) * Y := by
        rw [hYsq, ← map_mul]
        simp only [map_sub, map_mul]
        ring
      rw [hLHS, hRHS, hpoly]
    have hmem2v : ofF (C 2 * v) * α ∈ J₁ := by
      rw [h2vα]
      have hsqY : (Y - ofF v) ^ 2 ∈ J₁ := by
        change (Y - ofF v) ^ 2 ∈ (I u v) ^ 2
        rw [pow_two, pow_two]
        exact Ideal.mul_mem_mul hYv_mem hYv_mem
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hu2_mem) (Ideal.mul_mem_left _ _ hsqY)
    rw [show α = ofF s * (ofF (u ^ 2) * α) + ofF t * (ofF (C 2 * v) * α) by
      calc α = (ofF s * ofF (u ^ 2) + ofF t * ofF (C 2 * v)) * α := by rw [h1, one_mul]
        _ = ofF s * (ofF (u ^ 2) * α) + ofF t * (ofF (C 2 * v) * α) := by ring]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hu2_mem))
      (Ideal.mul_mem_left _ _ hmem2v)
  have hα_in_J : α ∈ J₁ * J₂ * J₃ :=
    mem_mul_of_coprime_three
      (hsup_cop hcop_u_x.pow_left hu2_mem hXx_mem)
      (hsup_cop hcop_u_1.pow_left hu2_mem hX1_mem)
      (hsup_cop hcop_x_1 hXx_mem hX1_mem)
      hα_J₁ hα_J₂ hα_J₃
  have hbar_J₃ : ∀ w ∈ J₃, αbar * w ∈ Ideal.span ({ofF (X - 1)} : Set (AdjoinRoot F)) := by
    intro w hw
    have hle : J₃ ≤ Submodule.comap (LinearMap.mulLeft (AdjoinRoot F) αbar)
        (Ideal.span ({ofF (X - 1)} : Set (AdjoinRoot F))) := by
      rw [Ideal.span_le]
      intro z hz
      rcases Set.mem_insert_iff.1 hz with rfl | hz'
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · rcases Set.mem_singleton_iff.1 hz' with rfl
        show αbar * (Y - ofF (C 5)) ∈ Ideal.span ({ofF (X - 1)} : Set (AdjoinRoot F))
        have hmul : αbar * (Y - ofF (C 5)) =
            ofF (A + C (5 * b)) * Y - ofF (C 5 * A + C b * f) := by
          dsimp only [αbar]
          rw [map_add (f := ofF), map_add (f := ofF), map_mul (f := ofF), map_mul (f := ofF),
            map_mul (f := C), map_mul (f := ofF)]
          linear_combination -ofF (C b) * hY2
        have hdvd2 : (X - 1) ∣ (C 5 * A + C b * f) := by
          have hf1 : f.eval 1 = 25 := by dsimp only [f]; norm_num
          have hroot : (C 5 * A + C b * f).IsRoot 1 := by
            rw [IsRoot.def, eval_add, eval_mul, eval_C, eval_mul, eval_C, hA_eval1, hf1]; ring
          simpa [map_one] using dvd_iff_isRoot.2 hroot
        rcases hA1_dvd with ⟨w₁, hw₁⟩
        rcases hdvd2 with ⟨w₂, hw₂⟩
        rw [hmul, hw₁, hw₂, map_mul, map_mul]
        exact Ideal.sub_mem _
          (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
    exact hle hw
  have hbar_J₂ : ∀ w ∈ J₂, αbar * w ∈ Ideal.span ({ofF (X - C x)} : Set (AdjoinRoot F)) := by
    intro w hw
    have hle : J₂ ≤ Submodule.comap (LinearMap.mulLeft (AdjoinRoot F) αbar)
        (Ideal.span ({ofF (X - C x)} : Set (AdjoinRoot F))) := by
      rw [Ideal.span_le]
      intro z hz
      rcases Set.mem_insert_iff.1 hz with rfl | hz'
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · rcases Set.mem_singleton_iff.1 hz' with rfl
        show αbar * (Y - ofF (C (-5 * y))) ∈ Ideal.span ({ofF (X - C x)} : Set (AdjoinRoot F))
        have hmul : αbar * (Y - ofF (C (-5 * y))) =
            ofF (A - C (5 * b * y)) * Y + ofF (C (5 * y) * A - C b * f) := by
          dsimp only [αbar]
          have h1 : ofF (C (5 * b * y)) = -(ofF (C b) * ofF (C (-5 * y))) := by
            rw [← map_mul, ← map_mul, ← map_neg, ← map_neg]; congr 2; ring
          have h2 : ofF (C (5 * y)) = -ofF (C (-5 * y)) := by
            rw [← map_neg, ← map_neg]; congr 2; ring
          rw [map_sub (f := ofF), map_sub (f := ofF), map_mul (f := ofF), map_mul (f := ofF), h1, h2]
          linear_combination -ofF (C b) * hY2
        have hdvd2 : (X - C x) ∣ (C (5 * y) * A - C b * f) := by
          have hfx : f.eval x = 25 * y ^ 2 := by
            have hf' : f = C 5 * (C 4 * X ^ (2 * g + 1) + 1) := by
              dsimp only [f]; simp only [map_ofNat]
            rw [hf']
            simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one]
            linear_combination -5 * hy_eq
          have hroot : (C (5 * y) * A - C b * f).IsRoot x := by
            rw [IsRoot.def, eval_sub, eval_mul, eval_C, eval_mul, eval_C, hA_evalx, hfx]; ring
          exact dvd_iff_isRoot.2 hroot
        rcases hAx_dvd with ⟨w₁, hw₁⟩
        rcases hdvd2 with ⟨w₂, hw₂⟩
        rw [hmul, hw₁, hw₂, map_mul, map_mul]
        exact Ideal.add_mem _
          (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
    exact hle hw
  have hbar_J₁ : ∀ w ∈ J₁, αbar * w ∈ Ideal.span ({ofF (u ^ 2)} : Set (AdjoinRoot F)) := by
    have hbar_uYv : αbar * (ofF u * (Y - ofF v)) ∈ Ideal.span ({ofF (u ^ 2)} : Set (AdjoinRoot F)) := by
      have hmul : αbar * (Y - ofF v) = ofF (A + C b * v) * Y - ofF (v * A + C b * f) := by
        dsimp only [αbar]
        simp only [map_add, map_mul]
        linear_combination -ofF (C b) * hY2
      rcases hu_dvd with ⟨r, hr⟩
      have hdvd2 : u ∣ (v * A + C b * f) := by
        refine ⟨v * q + C b * r, ?_⟩
        have h1 : A = u * q - C b * v := by linear_combination hAv
        have h2 : f = v ^ 2 + u * r := by linear_combination hr
        rw [h1, h2]; ring
      rcases hdvd2 with ⟨w₂, hw₂⟩
      have heq : αbar * (ofF u * (Y - ofF v)) = ofF (u ^ 2) * (ofF q * Y - ofF w₂) := by
        calc αbar * (ofF u * (Y - ofF v)) = ofF u * (αbar * (Y - ofF v)) := by ring
          _ = ofF u * (ofF (u * q) * Y - ofF (u * w₂)) := by rw [hmul, hAv, hw₂]
          _ = ofF (u ^ 2) * (ofF q * Y - ofF w₂) := by
              rw [map_pow, map_mul, map_mul]; ring
      rw [heq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    have hbar_Yv2 : αbar * ((Y - ofF v) * (Y - ofF v)) ∈ Ideal.span ({ofF (u ^ 2)} : Set (AdjoinRoot F)) := by
      have hmul : αbar * ((Y - ofF v) * (Y - ofF v)) =
          ofF (A * (f + v ^ 2) + C (2 * b) * v * f) -
          ofF (C 2 * v * A + C b * (f + v ^ 2)) * Y := by
        have hstep : αbar * ((Y - ofF v) * (Y - ofF v)) =
            (ofF A * (ofF f + ofF v ^ 2) + 2 * ofF (C b) * ofF v * ofF f) -
            (2 * ofF v * ofF A + ofF (C b) * (ofF f + ofF v ^ 2)) * Y := by
          dsimp only [αbar]
          linear_combination (ofF A + 2 * ofF (C b) * ofF v - ofF (C b) * Y) * hY2
        have h2b : 2 * ofF (C b) = ofF (C (2 * b)) := by
          rw [map_mul, map_ofNat, map_mul, map_ofNat]
        have h2 : (2 : AdjoinRoot F) = ofF (C 2) := by
          rw [map_ofNat, map_ofNat]
        rw [hstep, h2b]
        have hL : ofF A * (ofF f + ofF v ^ 2) + ofF (C (2 * b)) * ofF v * ofF f =
            ofF (A * (f + v ^ 2) + C (2 * b) * v * f) := by
          rw [← map_pow, ← map_add, ← map_mul, ← map_mul, ← map_mul, ← map_add]
        have hR : 2 * ofF v * ofF A + ofF (C b) * (ofF f + ofF v ^ 2) =
            ofF (C 2 * v * A + C b * (f + v ^ 2)) := by
          rw [h2, ← map_pow, ← map_add, ← map_mul, ← map_mul, ← map_mul, ← map_add]
        rw [hL, hR]
      have hdvd1 : u ^ 2 ∣ (C 2 * v * A + C b * (f + v ^ 2)) := by
        refine ⟨C b⁻¹ * Cpoly, ?_⟩
        have hCb_ne : C b ≠ 0 := C_ne_zero.2 hb_ne
        apply mul_left_cancel₀ hCb_ne
        have hbb : C b * C b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb_ne, map_one]
        have hA_eq : A = u * q - C b * v := by linear_combination hAv
        calc C b * (C 2 * v * A + C b * (f + v ^ 2))
            = C (2 * b) * v * (u * q - C b * v) + C (b ^ 2) * f + C (b ^ 2) * v ^ 2 := by
              rw [hA_eq]; simp only [map_mul, map_pow, map_ofNat]; ring
          _ = u ^ 2 * Cpoly := by rw [hbf_Cpoly]; simp only [map_mul, map_pow, map_ofNat]; ring
          _ = C b * (u ^ 2 * (C b⁻¹ * Cpoly)) := by linear_combination -(u ^ 2 * Cpoly) * hbb
      have hdvd2 : u ^ 2 ∣ (A * (f + v ^ 2) + C (2 * b) * v * f) := by
        refine ⟨C ((b ^ 2)⁻¹) * (u * q * Cpoly - C (2 * b) * v * q ^ 2 + C b * v * Cpoly), ?_⟩
        have hCb2_ne : C (b ^ 2) ≠ 0 := C_ne_zero.2 (pow_ne_zero 2 hb_ne)
        apply mul_left_cancel₀ hCb2_ne
        have hbb2 : C (b ^ 2) * C ((b ^ 2)⁻¹) = 1 := by
          rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 2 hb_ne), map_one]
        have hA_eq : A = u * q - C b * v := by linear_combination hAv
        calc C (b ^ 2) * (A * (f + v ^ 2) + C (2 * b) * v * f)
            = (u * q - C b * v) * (C (b ^ 2) * f + C (b ^ 2) * v ^ 2) +
                C (2 * b) * v * (C (b ^ 2) * f) := by rw [hA_eq]; ring
          _ = u ^ 2 * (u * q * Cpoly - C (2 * b) * v * q ^ 2 + C b * v * Cpoly) := by
              rw [hbf_Cpoly]; simp only [map_mul, map_pow, map_ofNat]; ring
          _ = C (b ^ 2) * (u ^ 2 * (C ((b ^ 2)⁻¹) *
                (u * q * Cpoly - C (2 * b) * v * q ^ 2 + C b * v * Cpoly))) := by
              linear_combination -(u ^ 2 * (u * q * Cpoly - C (2 * b) * v * q ^ 2 + C b * v * Cpoly)) * hbb2
      rcases hdvd1 with ⟨w₁, hw₁⟩
      rcases hdvd2 with ⟨w₂, hw₂⟩
      rw [hmul, hw₁, hw₂, map_mul, map_mul]
      exact Ideal.sub_mem _
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))))
    have hmul_span : J₁ = Ideal.span ({ofF u * ofF u, ofF u * (Y - ofF v),
        (Y - ofF v) * ofF u, (Y - ofF v) * (Y - ofF v)} : Set (AdjoinRoot F)) := by
      dsimp only [J₁, I]
      rw [sq, Ideal.span_mul_span]
      congr 1
      ext z
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, ha, b', hb', rfl⟩
        rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨ofF u, Or.inl rfl, ofF u, Or.inl rfl, rfl⟩
        · exact ⟨ofF u, Or.inl rfl, Y - ofF v, Or.inr rfl, rfl⟩
        · exact ⟨Y - ofF v, Or.inr rfl, ofF u, Or.inl rfl, rfl⟩
        · exact ⟨Y - ofF v, Or.inr rfl, Y - ofF v, Or.inr rfl, rfl⟩
    intro w hw
    have hle : J₁ ≤ Submodule.comap (LinearMap.mulLeft (AdjoinRoot F) αbar)
        (Ideal.span ({ofF (u ^ 2)} : Set (AdjoinRoot F))) := by
      rw [hmul_span, Ideal.span_le]
      intro z hz
      rcases hz with rfl | rfl | rfl | rfl
      · show αbar * (ofF u * ofF u) ∈ Ideal.span ({ofF (u ^ 2)} : Set (AdjoinRoot F))
        rw [← map_mul, ← sq]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · exact hbar_uYv
      · show αbar * ((Y - ofF v) * ofF u) ∈ Ideal.span ({ofF (u ^ 2)} : Set (AdjoinRoot F))
        rw [mul_comm (Y - ofF v) (ofF u)]
        exact hbar_uYv
      · exact hbar_Yv2
    exact hle hw
  have hJ_le : J₁ * J₂ * J₃ ≤ Ideal.span ({α} : Set (AdjoinRoot F)) := by
    intro z hz
    have hz12 : z ∈ J₁ * J₂ := Ideal.mul_le_left hz
    have hz1 : z ∈ J₁ := Ideal.mul_le_left hz12
    have hz2 : z ∈ J₂ := Ideal.mul_le_right hz12
    have hz3 : z ∈ J₃ := Ideal.mul_le_right hz
    have h1 := hbar_J₁ z hz1
    have h2 := hbar_J₂ z hz2
    have h3 := hbar_J₃ z hz3
    have h32 : αbar * z ∈ Ideal.span ({ofF ((X - 1) * (X - C x))} : Set (AdjoinRoot F)) :=
      span_of_inter_coprime ofF hcop_x_1.symm h3 h2
    have hcop_1x_u2 : IsCoprime ((X - 1) * (X - C x)) (u ^ 2) :=
      (hcop_u_1.symm.mul_left hcop_u_x.symm).pow_right
    have hD_mem : αbar * z ∈ Ideal.span ({ofF D} : Set (AdjoinRoot F)) :=
      span_of_inter_coprime ofF hcop_1x_u2 h32 h1
    rcases Ideal.mem_span_singleton.1 hD_mem with ⟨w, hw⟩
    have hcancel : ofF D * (z - α * w) = 0 := by
      calc ofF D * (z - α * w) = α * αbar * (z - α * w) := by rw [hα_prod]
        _ = α * (αbar * z - α * αbar * w) := by ring
        _ = α * (αbar * z - ofF D * w) := by rw [hα_prod]
        _ = 0 := by rw [hw, sub_self, mul_zero]
    have hsub0 : z - α * w = 0 := adjoinRoot_of_mul_cancel hD_ne (z - α * w) hcancel
    rw [Ideal.mem_span_singleton]
    exact ⟨w, sub_eq_zero.1 hsub0⟩
  exact ⟨α, le_antisymm hJ_le ((Ideal.span_singleton_le_iff_mem _).2 hα_in_J)⟩

private lemma main_half_exists (g : ℕ) (hg : 1 ≤ g) (x : Padic 2) (hx : x = 1 + 4 ∨ x = 1 - 4)
    (y : Padic 2) (hy_eq : 5 * y ^ 2 = 4 * x ^ (2 * g + 1) + 1) (hy_norm : ‖y - 1‖ ≤ (1 : ℝ) / 4) :
    let l := 2 * g + 1
    let X := (Polynomial.X : Polynomial (Padic 2))
    let C := Polynomial.C (R := Padic 2)
    let f := 5 * (4 * X ^ l + 1)
    let F := (Polynomial.X : Polynomial (Polynomial (Padic 2))) ^ 2 - Polynomial.C f
    let I := fun (u v : Polynomial (Padic 2)) =>
      Ideal.span ({AdjoinRoot.of F u, AdjoinRoot.root F - AdjoinRoot.of F v} : Set (AdjoinRoot F))
    ∃ u v : Polynomial (Padic 2),
      u.Monic ∧ u.natDegree ≤ g ∧ v.natDegree < u.natDegree ∧ u ∣ f - v ^ 2 ∧
      Submodule.IsPrincipal ((I u v) ^ 2 * I (X - C x) (C (-5 * y)) * I (X - 1) (C 5)) := by
  intro l Xp Cp f F I
  have hx_ne1 : x ≠ 1 := by
    intro h1
    rcases hx with h4 | h4
    · have : (4 : Padic 2) = 0 := by linear_combination h1 - h4
      exact norm_pos_iff.mp (by rw [norm_four_padic]; norm_num) this
    · have : (4 : Padic 2) = 0 := by linear_combination h4 - h1
      exact norm_pos_iff.mp (by rw [norm_four_padic]; norm_num) this
  obtain ⟨u, v, A, q, b, hb_ne, hu_monic, hu_deg, hv_deg, hAv, hA_sq, hu_dvd,
    hA_eval1, hA_evalx, hu_eval1, hu_evalx⟩ := main_half_poly g hg x hx y hy_eq hy_norm
  exact ⟨u, v, hu_monic, hu_deg.le, hv_deg, hu_dvd,
    main_half_ideal g x y b u v A q hx_ne1 hy_eq hb_ne hu_monic hAv hA_sq hu_dvd
      hA_eval1 hA_evalx hu_eval1 hu_evalx⟩

end Conjectures.Erdos.Stoll86HalfExistenceAux

end

open Conjectures.Erdos.Stoll86HalfExistenceAux in
theorem Conjectures.Erdos.Stoll86HalfExistence : (by
  classical
  exact
    ∀ g : ℕ, 1 ≤ g →
    let l := 2*g+1
    let X := (Polynomial.X : Polynomial (Padic 2))
    let C := Polynomial.C (R := Padic 2)
    let f := 5*(4*X^l+1)
    let F := (Polynomial.X : Polynomial (Polynomial (Padic 2)))^2 - Polynomial.C f
    let I := fun (u v : Polynomial (Padic 2)) =>
      Ideal.span ({AdjoinRoot.of F u, AdjoinRoot.root F - AdjoinRoot.of F v} : Set (AdjoinRoot F))
    ∀ x : Padic 2, (x = 1+4 ∨ x = 1-4) →
    let good := fun y : Padic 2 => 5*y^2 = 4*x^l+1 ∧ ‖y-1‖ ≤ (1:ℝ)/4
    let half := fun (y : Padic 2) (u v : Polynomial (Padic 2)) =>
      u.Monic ∧ u.natDegree ≤ g ∧ v.natDegree < u.natDegree ∧ u ∣ f - v^2 ∧
      Submodule.IsPrincipal ((I u v)^2 * I (X-C x) (C (-5*y)) * I (X-1) (C 5))
    (∃ y, good y) ∧ ∀ y, good y → ∃ u v, half y u v) := by
  classical
  intro g hg
  dsimp only
  intro x hx
  exact ⟨exists_good_y (2 * g + 1) x hx, fun y hy => main_half_exists g hg x hx y hy.1 hy.2⟩

import Conjectures.Goldbach.GmxRoughFifthMass.SquarefreeRows
import Conjectures.Goldbach.GmxRoughFifthMass.LogEnclosure
import Conjectures.Goldbach.GmxRoughFifthMass.ExpEnclosure

/-!
A sparse test vector for a single row. An entry is a pair of integer
products (c,d) on the same support. Store the numerator t of the raw
weight t/c. Round down only the normalizing sum and the exponential in
the denominator. All charges are rounded up before adding them.
-/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Small
open Finset hiding val
open Real Rows Sieve
open Conjectures.Goldbach.GmxRoughFifthMass.Directed

abbrev Pair := ℕ × ℕ

def HasVector (L : ℝ) (q : ℕ) (C : ℝ) : Prop :=
  ∃ (S : Finset (Finset ℕ)) (u : Finset ℕ → ℝ),
    S ⊆ supports q ∧ (∀ s ∈ S, 0 ≤ u s) ∧ (∑ s ∈ S, u s) = 1 ∧
      vectorCost L q S u ≤ C

def weight (y : ℕ) (x : Pair) : ℕ := y - 10^8 * x.1

def denom (y : ℕ) (xs : List Pair) : ℕ :=
  (xs.map fun x => weight y x * Q / x.1).sum

def squares (y : ℕ) (xs : List Pair) : ℕ :=
  (xs.map fun x => up (weight y x ^ 2 * Q) x.1).sum

def linear (y : ℕ) (xs : List Pair) : ℕ := (xs.map (weight y)).sum

def logSum (q y : ℕ) (xs : List Pair) : ℕ :=
  (xs.map fun x => weight y x * ((ln q).hi + 2 * (ln x.2).hi)).sum

def diag (q D J : ℕ) : ℕ := up (J*Q^2) ((q-1)*D^2)
def off (X D H A : ℕ) : ℕ := up (31*H*A*Q^3) (10*X*D^2)

/-- Compute the four integer sums together. Forcing t and the row
logarithm once avoids replaying the same arithmetic at every projection. -/
structure Totals where
  D : ℕ
  J : ℕ
  H : ℕ
  A : ℕ

def calcSums (y b : ℕ) : List Pair → Totals
  | [] => ⟨0,0,0,0⟩
  | x :: xs =>
    forceNat (weight y x) fun t =>
    let s := calcSums y b xs
    ⟨t * Q / x.1 + s.D, up (t*t*Q) x.1 + s.J, t + s.H,
     t * (b + 2*(ln x.2).hi) + s.A⟩

lemma calcSums_eq (q y : ℕ) (xs : List Pair) :
    calcSums y (ln q).hi xs = ⟨denom y xs, squares y xs, linear y xs, logSum q y xs⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [calcSums, forceNat_eq, ih]
    simp only [denom, squares, linear, logSum, List.map_cons, List.sum_cons, pow_two]

/-- A zero lower bound on the denominator rejects the whole certificate
by charging strictly more than the available unit budget. -/
def testVector (X q y : ℕ) (xs : List Pair) : ℕ :=
  forceNat (ln q).hi fun b =>
    let z := calcSums y b xs
    forceNat z.D fun D =>
      if D = 0 then Q+1 else diag q D z.J + off X D z.H z.A

lemma testVector_eq (X q y : ℕ) (xs : List Pair) :
    testVector X q y xs = if denom y xs = 0 then Q+1 else
      diag q (denom y xs) (squares y xs) + off X (denom y xs) (linear y xs) (logSum q y xs) := by
  rw [testVector, forceNat_eq]
  exact congrArg (fun z : Totals =>
    if z.D = 0 then Q+1 else diag q z.D z.J + off X z.D z.H z.A) (calcSums_eq q y xs)

/-- Lower endpoint for exp(L/2) when L = val a. -/
def halfExp (a : ℕ) := (expPos (a/2)).lo

def debit (a : ℕ) := up (31*(expNeg (a/2)).hi) 10

lemma halfExp_pos (a : ℕ) : 0 < halfExp a := Q_pos.trans_le (expPos_lo _)

lemma halfExp_le (a : ℕ) : val (halfExp a) ≤ exp (val a / 2) := by
  refine (expPos_enclosed _).1.trans (Real.exp_le_exp.mpr ?_)
  simpa only [Nat.cast_ofNat] using (scaled_arithmetic a (by decide : 0 < 2)).1

lemma principal_le (a : ℕ) : Tail.principal (val a) ≤ val (debit a) := by
  have ha : val (a/2) ≤ val a / 2 := by
    simpa only [Nat.cast_ofNat] using (scaled_arithmetic a (by decide : 0 < 2)).1
  have he := (Real.exp_le_exp.mpr (neg_le_neg ha)).trans (expNeg_enclosed _).2
  calc
    _ ≤ 31/10 * val (expNeg (a/2)).hi := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = val (31*(expNeg (a/2)).hi) / ((10 : ℕ) : ℝ) := by
      rw [val_mul_left]
      push_cast
      ring
    _ ≤ _ := (scaled_arithmetic _ (by decide : 0 < 10)).2

variable {q X y D : ℕ} {xs : List Pair}

private lemma sum_val (f : Pair → ℕ) (hn : xs.Nodup) :
    val (xs.map f).sum = ∑ x ∈ xs.toFinset, val (f x) := by
  rw [← List.sum_toFinset f hn, val, Nat.cast_sum, sum_div]
  rfl

lemma denom_lower (hn : xs.Nodup) (hc : ∀ x ∈ xs, 0 < x.1) (y : ℕ) :
    val (denom y xs) ≤ ∑ x ∈ xs.toFinset, (weight y x : ℝ) / x.1 := by
  rw [denom, sum_val _ hn]
  exact sum_le_sum fun x hx => Directed.ratio_lower _ (hc x (List.mem_toFinset.mp hx))

lemma squares_upper (hn : xs.Nodup) (hc : ∀ x ∈ xs, 0 < x.1) (y : ℕ) :
    (∑ x ∈ xs.toFinset, (weight y x : ℝ)^2 / x.1) ≤ val (squares y xs) := by
  rw [squares, sum_val _ hn]
  apply sum_le_sum
  intro x hx
  rw [← Nat.cast_pow]
  exact Directed.ratio_upper _ (hc x (List.mem_toFinset.mp hx))

lemma logSum_upper (hq : 0 < q) (hn : xs.Nodup) (hd : ∀ x ∈ xs, 0 < x.2) (y : ℕ) :
    (∑ x ∈ xs.toFinset, (weight y x : ℝ) * (log q + 2 * log x.2)) ≤
      val (logSum q y xs) := by
  rw [logSum, sum_val _ hn]
  apply sum_le_sum
  intro x hx
  rw [val_mul_left, val_add, val_mul_left, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (add_le_add (log_enclosed hq).2
    (mul_le_mul_of_nonneg_left (log_enclosed (hd x (List.mem_toFinset.mp hx))).2
      (by norm_num))) (Nat.cast_nonneg _)

lemma diag_upper (hq : 3 ≤ q) (hD : 0 < D) (J : ℕ) :
    val J / (((q : ℝ)-1) * val D ^ 2) ≤ val (diag q D J) := by
  have hq1 : 1 ≤ q := by omega
  have hp : 0 < (q-1)*D^2 := Nat.mul_pos (by omega) (by positivity)
  rw [diag, show J*Q^2 = J*Q*Q by ring]
  refine le_trans (le_of_eq ?_) (Directed.ratio_upper _ hp)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq1, Nat.cast_one, val, val]
  have hQ := Q_pos_real
  field_simp

lemma off_upper (hX : 0 < X) (hD : 0 < D) (H A : ℕ) :
    (31/10 * H * val A) / (val X * val D ^ 2) ≤ val (off X D H A) := by
  have hp : 0 < 10*X*D^2 := by positivity
  rw [off, pow_succ Q 2, ← mul_assoc]
  refine le_trans (le_of_eq ?_) (Directed.ratio_upper _ hp)
  unfold val
  push_cast
  have hQ := Q_pos_real
  field_simp

/-- Test an arbitrary list of distinct, admissible product pairs. No
assumption is made about optimality or completeness of the chosen list. -/
theorem test_vector_sound {L : ℝ} (hq : 3 ≤ q) (hX : 0 < X) (hex : val X ≤ exp (L/2))
    (hn : xs.Nodup) (hs : ∀ x ∈ xs, ∃ s ∈ supports q, products s = x)
    (htest : testVector X q y xs ≤ Q) :
    HasVector L q (val (testVector X q y xs)) := by
  rw [testVector_eq] at htest ⊢
  have hd : 0 < denom y xs := by
    by_contra! h
    rw [ite_eq_left (Nat.eq_zero_of_le_zero h)] at htest
    omega
  rw [ite_eq_right hd.ne', val_add]
  have hq0 : 0 < q := by omega
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq1 : 0 < (q : ℝ)-1 := by linarith
  have hc : ∀ x ∈ xs, 0 < x.1 := by
    intro x hx
    obtain ⟨s, h, rfl⟩ := hs x hx
    exact cNat_pos h
  have he : ∀ x ∈ xs, 0 < x.2 := by
    intro x hx
    obtain ⟨s, h, rfl⟩ := hs x hx
    exact d_pos h
  have hD := denom_lower hn hc y
  have hD' := val_pos hd
  obtain ⟨S,u,hS,hu,hnorm,heq⟩ := vector_of_products L hq0
    (T := xs.toFinset) (fun x hx => hs x (List.mem_toFinset.mp hx))
    (fun x => (weight y x : ℝ)) (fun _ _ => Nat.cast_nonneg _) (hD'.trans_le hD) rfl
  refine ⟨S,u,hS,hu,hnorm,heq.trans_le (add_le_add ?_ ?_)⟩
  · refine le_trans ?_ (diag_upper hq hd _)
    exact div_le_div₀ (val_nonneg _) (squares_upper hn hc y) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD'.le hD 2) hq1.le)
  · have hlin : (∑ x ∈ xs.toFinset, (weight y x : ℝ)) = (linear y xs : ℝ) := by
      rw [linear, ← List.sum_toFinset (weight y) hn, Nat.cast_sum]
    rw [hlin, Tail.principal, Real.exp_neg, ← div_eq_mul_inv, div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_div]
    refine le_trans ?_ (off_upper hX hd _ _)
    have hX' := val_pos hX
    exact div_le_div₀ (mul_nonneg (by positivity) (val_nonneg _))
      (mul_le_mul_of_nonneg_left (logSum_upper hq0 hn he y) (by positivity))
      (by positivity) (mul_le_mul hex (pow_le_pow_left₀ hD'.le hD 2) (sq_nonneg _)
        (exp_pos _).le)

end Conjectures.Goldbach.GmxRoughFifthMass.Small

import Conjectures.Goldbach.Anon16Fermat5p41.Part7DLow

/- Integer coefficient checks for the two identities in scaled_row.
   Coefficients are in ascending order. Folding a list at degree 41
   uses the equation for lambda and preserves its evaluation. -/
noncomputable section
namespace Fermat541.D41.UnitCheck
open NumberField

def val : List ℤ → 𝓞 K
  | [] => 0
  | x :: xs => (x : 𝓞 K) + lambda * val xs

def plus : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x+y) :: plus xs ys

def times (c : ℤ) (a : List ℤ) := a.map (c * ·)

def prod : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, b => plus (times x b) (0 :: prod xs b)

def shift (n : ℕ) (a : List ℤ) := List.replicate n 0 ++ a

def fold (a : List ℤ) :=
  plus (a.take 41) (times (2*5^23) (a.drop 41))

def check (a : List ℤ) := (fold (fold a)).all (· == 0)

theorem val_plus (a b : List ℤ) : val (plus a b) = val a + val b := by
  induction a generalizing b with
  | nil => simp [plus, val]
  | cons x xs ih =>
    cases b with
    | nil => simp [plus, val]
    | cons y ys => rw [plus, val, val, val, ih, Int.cast_add]; ring

theorem val_times (c : ℤ) (a : List ℤ) : val (times c a) = c * val a := by
  unfold times
  induction a with
  | nil => simp [val]
  | cons x xs ih => rw [List.map_cons, val, val, ih, Int.cast_mul]; ring

theorem val_prod (a b : List ℤ) : val (prod a b) = val a * val b := by
  induction a with
  | nil => simp [prod, val]
  | cons x xs ih =>
    rw [prod, val_plus, val_times, val, Int.cast_zero, zero_add, ih, val]
    ring

theorem val_append (a b : List ℤ) :
    val (a ++ b) = val a + lambda ^ a.length * val b := by
  induction a with
  | nil => simp [val]
  | cons x xs ih =>
    rw [List.cons_append, val, ih, val, List.length_cons, pow_succ]
    ring

theorem val_shift (n : ℕ) (a : List ℤ) : val (shift n a) = lambda^n * val a := by
  unfold shift
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.cons_append, val, Int.cast_zero,
      zero_add, ih, pow_succ', mul_assoc]

theorem val_fold (a : List ℤ) : val (fold a) = val a := by
  rw [fold, val_plus, val_times, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_ofNat, ← lambda_pow]
  by_cases h : 41 ≤ a.length
  · have e := val_append (a.take 41) (a.drop 41)
    rwa [List.take_append_drop, List.length_take, min_eq_left h, eq_comm] at e
  · simp [List.drop_eq_nil_of_le (le_of_not_ge h), List.take_of_length_le (le_of_not_ge h), val]

theorem val_zero (a : List ℤ) (h : check a = true) : val a = 0 := by
  rw [← val_fold a, ← val_fold (fold a)]
  unfold check at h
  generalize fold (fold a) = b at *
  induction b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [val, h.1, Int.cast_zero, ih h.2, mul_zero, add_zero]

/-- Clear denominators of the scaled integral basis. -/
def scaled (s : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, x :: xs => (x * 5^(s - 23*i/41)) :: scaled s (i+1) xs

theorem divisible (a : List ℤ) (i : ℕ) :
    (5 : 𝓞 K)^23 ∣ lambda^i * val (scaled 23 i a) := by
  induction a generalizing i with
  | nil => simp [scaled, val]
  | cons x xs ih =>
    rw [scaled, val, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_add,
      ← mul_assoc (lambda^i) lambda, ← pow_succ, mul_comm (lambda^i), mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_right (scale_term _ _ (by omega)) _) (ih _)

def invCheck (a c : List ℤ) :=
  check (plus (prod (scaled 23 0 a) (scaled 23 0 c)) [-(5^46)])

def gapCheck (r : ℕ) (d a x t : List ℤ) (k : ℤ) :=
  let y := scaled 46 0 x
  check (plus (times (5^69) (prod d (scaled 23 0 a)))
    (times (-1) (plus (prod y y) (shift (2*r+1) ((1+2*k) :: t)))))

theorem certify {r : ℕ} (d a c x t : List ℤ) (k : ℤ)
    (hi : invCheck a c = true) (hg : gapCheck r d a x t k = true) :
    ∃ u : (𝓞 K)ˣ, ∀ {D : Type} [CommRing D] (φ : 𝓞 K →+* D),
      Prime (φ lambda) → IsUnit (5:D) → Gap (φ lambda) r (φ (val d) * φ u.val) := by
  refine scaled_row (val d) (val (scaled 23 0 a)) (val (scaled 23 0 c))
    (val (scaled 46 0 x)) (val t) k ?_ ?_ ?_ ?_
  · simpa only [pow_zero, one_mul] using divisible a 0
  · simpa only [pow_zero, one_mul] using divisible c 0
  · unfold invCheck at hi
    have h := val_zero _ hi
    rw [val_plus, val_prod, val, val, mul_zero, add_zero, Int.cast_neg,
      Int.cast_pow, Int.cast_ofNat, ← sub_eq_add_neg, sub_eq_zero] at h
    exact h
  · unfold gapCheck at hg
    have h := val_zero _ hg
    rw [val_plus, val_times, val_prod, val_times, val_plus, val_prod, val_shift, val,
      Int.cast_pow, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_add,
      Int.cast_mul, Int.cast_one, Int.cast_ofNat, neg_one_mul, ← sub_eq_add_neg,
      sub_eq_zero, ← sq, ← mul_assoc] at h
    exact h

theorem basis {r : ℕ} (a c x t : List ℤ) (k : ℤ)
    (hi : invCheck a c = true) (hg : gapCheck r [1] a x t k = true) : BasisGap r := by
  obtain ⟨u, hu⟩ := certify [1] a c x t k hi hg
  refine ⟨u, fun φ hp h5 => ?_⟩
  simpa only [val, mul_zero, add_zero, Int.cast_one, map_one, one_mul] using hu φ hp h5

end Fermat541.D41.UnitCheck
end

import Conjectures.Goldbach.AlpogeWangPrimeBoxDecomposedUnitClassRemainder.Tuples

open Finset
open scoped Classical
noncomputable section
namespace BoxClasses
variable {k : ℕ}

-- Orient each wall in the direction in which its affine expression increases.
-- The three values register the two open sides and the equality case separately.
def digit (x : ℝ) : ℕ := if x < 0 then 0 else if x = 0 then 1 else 2

lemma digit_mono : Monotone digit := by
  intro a b hab
  unfold digit
  split_ifs <;> grind

lemma digit_same {a b : ℝ} (h : digit a = digit b) :
    (a < 0 ↔ b < 0) ∧ (a = 0 ↔ b = 0) ∧ (0 < a ↔ 0 < b) := by
  unfold digit at h
  split_ifs at h <;> simp_all <;> grind

abbrev Walls (k : ℕ) := Finset (Finset (Fin (k+1)) × ℚ)

def slope (w : Finset (Fin (k+1)) × ℚ) : ℝ :=
  (if Fin.last k ∈ w.1 then 1 else 0) - (w.2 : ℝ)

def diff (p : Fin k → ℕ) (w : Finset (Fin (k+1)) × ℚ) (a : ℕ) : ℝ :=
  slope w * Real.log (a:ℝ) +
    ((∑ i ∈ w.1, Real.log (append p 1 i:ℝ)) - (w.2:ℝ)*Real.log (mult p:ℝ))

def side (p : Fin k → ℕ) (w : Finset (Fin (k+1)) × ℚ) (a : ℕ) :=
  digit (if slope w < 0 then -diff p w a else diff p w a)

def rank (p : Fin k → ℕ) (W : Walls k) (a : ℕ) := ∑ w ∈ W, side p w a

lemma rank_le (p : Fin k → ℕ) (W : Walls k) (a : ℕ) : rank p W a ≤ 2*W.card := by
  have h (w : Finset (Fin (k+1)) × ℚ) (_ : w ∈ W) : side p w a ≤ 2 := by
    unfold side digit
    split_ifs <;> omega
  simpa [rank, mul_comm] using sum_le_sum h

lemma side_mono {a b : ℕ} (p : Fin k → ℕ) (w : Finset (Fin (k+1)) × ℚ)
    (ha : 0 < a) (hab : a ≤ b) : side p w a ≤ side p w b := by
  have h := Real.log_le_log (show (0:ℝ) < a by exact_mod_cast ha)
    (show (a:ℝ) ≤ b by exact_mod_cast hab)
  unfold side diff
  apply digit_mono
  split
  · rename_i hneg
    exact neg_le_neg (add_le_add_left (mul_le_mul_of_nonpos_left h hneg.le) _)
  · rename_i hpos
    exact add_le_add_left (mul_le_mul_of_nonneg_left h (le_of_not_gt hpos)) _

lemma rank_mono {a b : ℕ} (p : Fin k → ℕ) (W : Walls k)
    (ha : 0 < a) (hab : a ≤ b) : rank p W a ≤ rank p W b :=
  sum_le_sum (fun w _ => side_mono p w ha hab)

lemma diff_identity {p : Fin k → ℕ} {a : ℕ} (h : 0 < mult p) (ha : 0 < a)
    (w : Finset (Fin (k+1)) × ℚ) :
    diff p w a = (∑ i ∈ w.1, Real.log (append p a i:ℝ)) -
      (w.2:ℝ)*Real.log ((mult p*a:ℕ):ℝ) := by
  have he (i : Fin (k+1)) :
      Real.log (append p a i:ℝ) = Real.log (append p 1 i:ℝ) +
        (if i = Fin.last k then Real.log (a:ℝ) else 0) := by
    induction i using Fin.lastCases with
    | last => simp [append]
    | cast i => simp [append]
  simp_rw [he]
  rw [sum_add_distrib, Finset.sum_ite_eq', Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  unfold diff slope
  split <;> ring

lemma classify {p : Fin k → ℕ} {a : ℕ} (hp : 0 < mult p) (ha : 2 ≤ a)
    (w : Finset (Fin (k+1)) × ℚ) :
    ((∑ i ∈ w.1, coord p a i) < (w.2:ℝ) ↔ diff p w a < 0) ∧
    ((∑ i ∈ w.1, coord p a i) = (w.2:ℝ) ↔ diff p w a = 0) := by
  have hl : 0 < Real.log ((mult p * a:ℕ):ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < mult p*a by nlinarith))
  unfold coord
  rw [← sum_div, div_lt_iff₀ hl, div_eq_iff hl.ne', diff_identity hp (by omega),
    sub_neg, sub_eq_zero]
  exact ⟨Iff.rfl, Iff.rfl⟩

lemma rank_same {p : Fin k → ℕ} {a b : ℕ} {W : Walls k}
    (hp : 0 < mult p) (ha : 2 ≤ a) (hab : a ≤ b) (h : rank p W a = rank p W b) :
    same (k+1) W (coord p a) (coord p b) := by
  have hn : ∀ w ∈ W, side p w a ≤ side p w b := fun w _ => side_mono p w (by omega) hab
  intro w hw
  have hd := (sum_eq_sum_iff_of_le hn).mp h w hw
  rw [(classify hp ha w).1, (classify hp (ha.trans hab) w).1,
    (classify hp ha w).2, (classify hp (ha.trans hab) w).2]
  unfold side at hd
  split at hd
  · have h' := digit_same hd
    simpa only [neg_eq_zero, neg_pos] using And.intro h'.2.2 h'.2.1
  · exact ⟨(digit_same hd).1, (digit_same hd).2.1⟩

end BoxClasses
end

import Mathlib

noncomputable section
open Real Finset
namespace Conjectures.Erdos.P1045

def discProd (n : ℕ) (z : Fin n → ℂ) : ℝ :=
  ∏ ii, ∏ jj, if ii = jj then 1 else ‖z ii - z jj‖

def Phi (x : ℝ) : ℝ := x - 1 - log x

def M_c (c : ℝ) : ℝ := 10 * sin c ^ 2 / (9 * cos c)

def Q_c (c v : ℝ) : ℝ :=
  if v < c then M_c c * log (1 - (cos v - cos c) / M_c c) - sin c * (v - c)
  else 0

def D_c (c x v : ℝ) : ℝ := x * (cos v - cos c) + sin c * (v - c)

def corrected (c d x v : ℝ) : ℝ :=
  D_c c x v - sin c / sin d * Q_c d (π / 2 - v)

def F_cd (c d x : ℝ) : ℝ := sSup (corrected c d x '' Set.Icc c (π / 2))

def perimeter (n : ℕ) (z : Fin n → ℂ) : ℝ :=
  ∑ ii : Fin n, ‖z ⟨Nat.mod (ii.val + 1) n, Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt ii.isLt)⟩ - z ii‖

def orient (u v w : ℂ) : ℝ := ((star (v - u)) * (w - u)).im

def StrictlyConvexPosPolygon (n : ℕ) (z : Fin n → ℂ) : Prop :=
  3 ≤ n ∧ 0 < perimeter n z ∧
    ∀ ii jj kk : Fin n, ii < jj → jj < kk → 0 < orient (z ii) (z jj) (z kk)

def angle (n k : ℕ) : ℝ := k * π / n

def SymmetricSplittingLaw (n m : ℕ) (p : ℕ → ℕ → ℝ) : Prop :=
  n = 2 * m + 1 ∧
  (∀ b l, 0 ≤ p b l) ∧
  (∀ b l, p b l = p l b) ∧
  (∀ b l, p b l ≠ 0 → 1 ≤ b ∧ 1 ≤ l ∧ b + l ≤ m) ∧
  ∀ k ∈ Icc 2 m, ∑ b ∈ Ico 1 k, p b (k - b) = 1

def RowMasses (n m : ℕ) (p H : ℕ → ℕ → ℝ) : Prop :=
  ∃ r : ℕ → ℝ, (∀ k ∈ Icc 1 m, 0 < r k) ∧
    (∀ k ∈ Icc 1 m, r k = 1 + ∑ l ∈ Icc 1 m, H k l * cos (angle n l)) ∧
    ∀ b l, H b l = 2 * sin (angle n b) * (r (b + l) / sin (angle n (b + l))) * p b l

def RowCriterion (n : ℕ) (H : ℕ → ℕ → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ lam ≤ 1 ∧ ∀ b ∈ Ico 1 ((n - 1) / 2),
    (∑ l ∈ Icc 1 ((n - 1) / 2), H b l * M_c (angle n l)) ≤ lam ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (∑ l ∈ Icc 1 ((n - 1) / 2), H b l * F_cd (angle n l) (angle n b) x) ≤ lam * Phi x

theorem corrected_free (c x v : ℝ) : corrected c 0 x v = D_c c x v := by
  simp [corrected]

theorem Phi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ Phi x :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos hx)

theorem row_support {n m : ℕ} {p H : ℕ → ℕ → ℝ} (hp : SymmetricSplittingLaw n m p)
    (hH : RowMasses n m p H) {b l : ℕ} (hb : H b l ≠ 0) :
    1 ≤ b ∧ 1 ≤ l ∧ b + l ≤ m := by
  obtain ⟨r, _, _, h⟩ := hH
  apply hp.2.2.2.1 b l
  intro hz
  exact hb (by rw [h, hz, mul_zero])

end Conjectures.Erdos.P1045

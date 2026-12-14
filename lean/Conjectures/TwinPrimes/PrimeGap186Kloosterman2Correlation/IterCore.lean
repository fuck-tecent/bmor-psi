import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Matrix
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Radii

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.IterCore.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Iteration of the coefficient matrix in the integration variable.
The two finite decompositions below keep the order of matrix multiplication fixed. -/

noncomputable section
namespace Dwork.Birch.Iter
open Finset

variable {p : ℕ} [Fact p.Prime]

theorem norm_pow_le (s : ℂ_[p]) (hs : ‖s‖ ≤ 1) (n : ℕ) : ‖s^n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hs

def atS (m : ℕ → Matrix I9 I9 (TateDisk p (rc p))) (s : ℂ_[p]) (hs : ‖s‖ ≤ 1)
    (n : ℕ) : Matrix I9 I9 ℂ_[p] :=
  (m n).map (TateDisk.eval s (hs.trans (rc_gt p).le))

def atD (a b s : ℂ_[p]) : Matrix I9 I9 ℂ_[p] :=
  dworkGamma p • R9 (dworkGamma p ^ 2 * a * s ^ 3) (dworkGamma p ^ 2 * b * s)

/-- The single-step logarithmic differential equation, after evaluating the parameter. -/
def Step (m : ℕ → Matrix I9 I9 (TateDisk p (rc p))) (a b : ℂ_[p]) : Prop :=
  ∀ s : ℂ_[p], ∀ hs : ‖s‖ ≤ 1, ∀ n : ℕ,
    atS m s hs n * N9 + (if 0 < n then atS m s hs (n - 1) * atD a b s else 0) =
      (p : ℂ_[p]) • (N9 * atS m s hs n +
       (if p ≤ n then atD a b (s ^ p) * atS m s hs (n - p) else 0)) +
        (n : ℂ_[p]) • atS m s hs n

variable (m : ℕ → Matrix I9 I9 (TateDisk p (rc p))) (s : ℂ_[p]) (hs : ‖s‖ ≤ 1)

/-- Coefficients of the ordered product, starting with the identity matrix. -/
def H : ℕ → ℕ → Matrix I9 I9 ℂ_[p]
  | 0, n => if n = 0 then 1 else 0
  | r + 1, n => ∑ de ∈ antidiagonal n,
      if p ^ r ∣ de.1 then
        atS m (s ^ (p ^ r)) (norm_pow_le s hs _) (de.1 / p ^ r) * H r de.2
      else 0

/-- The block of the compression operator in row i and column j. -/
def T (r i j : ℕ) : Matrix I9 I9 ℂ_[p] :=
  if j ≤ p ^ r * i then H m s hs r (p ^ r * i - j) else 0

lemma H_zero (n : ℕ) : H m s hs 0 n = if n = 0 then 1 else 0 := by rw [H]

lemma H_succ (r n : ℕ) : H m s hs (r + 1) n = ∑ de ∈ antidiagonal n,
    if p ^ r ∣ de.1 then
      atS m (s ^ (p ^ r)) (norm_pow_le s hs _) (de.1 / p ^ r) * H m s hs r de.2
    else 0 := by rw [H]

lemma H_one (n : ℕ) : H m s hs 1 n = atS m s hs n := by
  rw [H_succ, sum_eq_single (n, 0)]
  · simp [H_zero]
    congr 1
    exact pow_one s
  · rintro ⟨x, y⟩ h hne
    have hxy : x + y = n := mem_antidiagonal.mp h
    have hy : y ≠ 0 := by
      rintro rfl
      exact hne (by simp [← hxy])
    simp [H_zero, hy]
  · simp

lemma T_zero (i j : ℕ) : T m s hs 0 i j = if i = j then 1 else 0 := by
  rw [T, pow_zero, one_mul, H_zero]
  split_ifs <;> first | rfl | omega

lemma T_one (i j : ℕ) : T m s hs 1 i j =
    if j ≤ p * i then atS m s hs (p * i - j) else 0 := by
  rw [T, pow_one, H_one]

private lemma convolution {R : Type*} [Semiring R] {q : ℕ} (hq : 0 < q) (l j : ℕ)
    (f g : ℕ → R) :
    (if j ≤ q * l then ∑ de ∈ antidiagonal (q * l - j),
      if q ∣ de.1 then f (de.1 / q) * g de.2 else 0
    else 0) =
    ∑ k ∈ range (l + 1), f (l - k) * (if j ≤ q * k then g (q * k - j) else 0) := by
  by_cases hj : j ≤ q * l
  · rw [ite_eq_left hj]
    simp only [mul_ite, mul_zero, ← sum_filter]
    symm
    refine sum_bij (fun k _ => (q * (l - k), q * k - j)) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk, h⟩ := mem_filter.mp hk
      have hk' := Nat.mul_le_mul_left q (Nat.le_of_lt_succ (mem_range.mp hk))
      refine mem_filter.mpr ⟨mem_antidiagonal.mpr ?_, dvd_mul_right q _⟩
      dsimp
      rw [Nat.mul_sub]
      omega
    · intro k hk k' hk' he
      have h := (mem_filter.mp hk).2
      have h' := (mem_filter.mp hk').2
      have h₁ : q * k - j = q * k' - j := congrArg Prod.snd he
      exact Nat.eq_of_mul_eq_mul_left hq (by omega)
    · rintro ⟨x, y⟩ h
      obtain ⟨hxy, hx⟩ := mem_filter.mp h
      have hy : x + y = q * l - j := mem_antidiagonal.mp hxy
      change q ∣ x at hx
      obtain ⟨d, rfl⟩ := hx
      have hd := Nat.le_of_mul_le_mul_left (show q * d ≤ q * l by omega) hq
      refine ⟨l - d, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, ?_⟩
      · rw [Nat.mul_sub]
        omega
      · rw [Nat.sub_sub_self hd, Nat.mul_sub]
        exact Prod.ext rfl (by dsimp; omega)
    · intro k _
      dsimp
      rw [Nat.mul_div_cancel_left _ hq]
  · rw [ite_eq_right hj]
    symm
    refine sum_eq_zero fun k hk => ?_
    have hk' := Nat.mul_le_mul_left q (Nat.le_of_lt_succ (mem_range.mp hk))
    rw [ite_eq_right (by omega : ¬ j ≤ q * k), mul_zero]

theorem T_succ (r i j : ℕ) :
    T m s hs (r + 1) i j =
      ∑ k ∈ range (p * i + 1),
        atS m (s ^ (p ^ r)) (norm_pow_le s hs _) (p * i - k) * T m s hs r k j := by
  simp only [T, H_succ, pow_succ, Nat.mul_assoc]
  exact convolution (Nat.pow_pos (Fact.out : p.Prime).pos) (p * i) j
    (atS m (s ^ (p ^ r)) (norm_pow_le s hs _)) (H m s hs r)

theorem H_succ_mul (r i : ℕ) :
    H m s hs (r + 1) (p ^ (r + 1) * i) =
      ∑ k ∈ range (p * i + 1),
        atS m (s ^ (p ^ r)) (norm_pow_le s hs _) (p * i - k) * H m s hs r (p ^ r * k) := by
  simpa only [T, Nat.zero_le, ite_true, Nat.sub_zero] using T_succ m s hs r i 0

end Dwork.Birch.Iter

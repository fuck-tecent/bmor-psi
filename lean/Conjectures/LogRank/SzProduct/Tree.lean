import Conjectures.LogRank.SzProduct.TreeOrder

/-!
The branching estimate of Song and Zhang, Lemma 3.12.

The list stores the remaining vertices in depth-first order. Its suffix condition
keeps every waiting vertex within the depth budget, even after a pop. We charge
a factor of three for each step, so splitting a term into three children needs
no enumeration of the possible trees.
-/

namespace SZC.Tree
open Matrix
open scoped MatrixOrder
noncomputable section

variable {ι : Type*} {N : ℕ → Matrix ι ι ℝ} {l h r b : ℕ} {P : ℝ}

/-- The tail after a vertex of remaining height i has at most two siblings
per ancestor of that vertex. -/
private def Fits (l : ℕ) : List ℕ → Prop
  | [] => True
  | i :: L => L.length + 2*i ≤ 2*l ∧ Fits l L

private lemma fits_length {L : List ℕ} (hl : Fits l L) : L.length ≤ 2*l + 1 := by
  cases L with
  | nil => simp
  | cons i L => rw [Fits] at hl; simp only [List.length_cons]; omega

/-- Completed leaves contribute powers of N 0. -/
private def term (N : ℕ → Matrix ι ι ℝ) (r : ℕ) : List ℕ → Matrix ι ι ℝ
  | [] => epow (N 0) r
  | i :: L => N i ⊙ term N r L

private lemma term_nonneg (hn : ∀ i ≤ l, 0 ≤ N i) (r : ℕ) {L : List ℕ}
    (hl : Fits l L) : 0 ≤ term N r L := by
  induction L with
  | nil => exact epow_nonneg (hn 0 (Nat.zero_le _)) r
  | cons i L ih =>
    rw [Fits] at hl
    exact schur_nonneg (hn i (by omega)) (ih hl.2)

private lemma term_shift (N : ℕ → Matrix ι ι ℝ) (r : ℕ) (L : List ℕ) :
    term N (r+1) L = N 0 ⊙ term N r L := by
  induction L with
  | nil => exact epow_succ (N 0) r
  | cons i L ih =>
    rw [term, ih, term]
    ext j k
    simp only [Matrix.hadamard_apply, mul_left_comm]

private lemma term_le (hP : 1 ≤ P) (hn : ∀ i ≤ l, 0 ≤ N i) (hb : ∀ i ≤ l, N i ≤ P • N 0)
    (r : ℕ) {L : List ℕ} (hl : Fits l L) :
    term N r L ≤ (P ^ L.length) • epow (N 0) (r+L.length) := by
  induction L with
  | nil => simp [term]
  | cons i L ih =>
    rw [Fits] at hl
    have h₀ := hn 0 (Nat.zero_le _)
    have hp₀ := ((Matrix.nonneg_iff_posSemidef.mp h₀).smul (show 0 ≤ P by linarith)).nonneg
    refine (schur_le (hb i (by omega)) (term_nonneg hn r hl.2)).trans ?_
    refine (schur_le' hp₀ (ih hl.2)).trans_eq ?_
    rw [Matrix.smul_hadamard, Matrix.hadamard_smul, smul_smul, List.length_cons,
      pow_succ', ← Nat.add_assoc, epow_succ]

private lemma third {A B C T : Matrix ι ι ℝ} {d : ℕ}
    (ha : (3:ℝ)^(d+1) • A ≤ T)
    (hb : (3:ℝ)^(d+1) • B ≤ T)
    (hc : (3:ℝ)^(d+1) • C ≤ T) :
    (3:ℝ)^d • (A+B+C) ≤ T := by
  have ht := scale_le (by norm_num : (0:ℝ) ≤ 1/3) (add_le_add (add_le_add ha hb) hc)
  rw [show ((1:ℝ)/3) • (T+T+T) = T by ext i j; simp; ring,
    show ((1:ℝ)/3) • ((3:ℝ)^(d+1) • A + (3:ℝ)^(d+1) • B + (3:ℝ)^(d+1) • C) =
      (3:ℝ)^d • (A+B+C) by
        rw [← smul_add, ← smul_add, smul_smul, pow_succ]
        congr 1
        ring] at ht
  exact ht

private lemma stopped (hP : 1 ≤ P) (hn : ∀ i ≤ l, 0 ≤ N i)
    (hb : ∀ i ≤ l, N i ≤ P • N 0) (hs : P^(2*l+1) ≤ (8:ℝ)^h)
    {L : List ℕ} (hl : Fits l L) (hlow : b+1 ≤ r+L.length)
    (hhigh : r+L.length ≤ 2*b+1) (hbh : b ≤ h) (hstop : L = [] ∨ b = h) :
    (3:ℝ)^(b+r) • term N r L ≤ expent ((128 * ((2*h+1 : ℕ) : ℝ)) • N 0) := by
  let m := r + L.length
  have hpow : (3:ℝ)^(b+r) ≤ 16^m := by
    calc
      _ ≤ (3:ℝ)^(2*m) := by apply pow_le_pow_right₀ (by norm_num); unfold m; omega
      _ = ((3:ℝ)^2)^m := by rw [pow_mul]
      _ ≤ (16:ℝ)^m := by exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have htail : P^L.length ≤ (8:ℝ)^m := by
    rcases hstop with he | he
    · rw [he, List.length_nil, pow_zero]
      exact one_le_pow₀ (by norm_num)
    · refine (pow_le_pow_right₀ hP (fits_length hl)).trans (hs.trans ?_)
      exact pow_le_pow_right₀ (by norm_num) (by unfold m; omega)
  have hc : (3:ℝ)^(b+r) * P^L.length ≤ (128:ℝ)^m := by
    refine (mul_le_mul hpow htail (pow_nonneg (by linarith : 0 ≤ P) _) (by positivity)).trans_eq ?_
    rw [← mul_pow]
    norm_num
  have hz := hn 0 (Nat.zero_le _)
  refine (scale_le (by positivity : 0 ≤ (3:ℝ)^(b+r)) (term_le hP hn hb r hl)).trans ?_
  rw [smul_smul]
  exact (weight_le hc (epow_nonneg hz m)).trans (epow_le_expent hz (by unfold m; omega))

/-- Each step either finishes one leaf or uses up one branching.
The number of leaves, completed or pending, stays between b+1 and 2b+1. -/
private lemma explore (hP : 1 ≤ P) (hn : ∀ i ≤ l, 0 ≤ N i)
    (hb : ∀ i ≤ l, N i ≤ P • N 0)
    (hr : ∀ i < l, N (i+1) ≤ N 0 + (N i ⊙ N i) + (N i ⊙ N i ⊙ N i))
    (hs : P^(2*l+1) ≤ (8:ℝ)^h) (fuel : ℕ)
    {L : List ℕ} (hl : Fits l L) (hlow : b+1 ≤ r+L.length)
    (hhigh : r+L.length ≤ 2*b+1) (hbh : b ≤ h) (hf : 3*h+1 ≤ b+r+fuel) :
    (3:ℝ)^(b+r) • term N r L ≤ expent ((128 * ((2*h+1 : ℕ) : ℝ)) • N 0) := by
  induction fuel generalizing b r L with
  | zero =>
    apply stopped hP hn hb hs hl hlow hhigh hbh
    right
    omega
  | succ fuel ih =>
    by_cases hdone : L = [] ∨ b = h
    · exact stopped hP hn hb hs hl hlow hhigh hbh hdone
    cases L with
    | nil => exact (hdone (.inl rfl)).elim
    | cons i L =>
      rw [Fits] at hl
      simp only [List.length_cons] at hlow hhigh
      have ha := ih (b := b) (r := r+1) hl.2 (by omega) (by omega) hbh (by omega)
      rw [term_shift, ← Nat.add_assoc] at ha
      rw [term]
      cases i with
      | zero =>
        exact (weight_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
          (Nat.le_succ (b+r))) (schur_nonneg (hn 0 (Nat.zero_le _))
            (term_nonneg hn r hl.2))).trans ha
      | succ i =>
        have hl₁ : Fits l (i :: L) := by rw [Fits]; exact ⟨by omega, hl.2⟩
        have hl₂ : Fits l (i :: i :: L) := by
          rw [Fits, List.length_cons]; exact ⟨by omega, hl₁⟩
        have hl₃ : Fits l (i :: i :: i :: L) := by
          rw [Fits, List.length_cons, List.length_cons]; exact ⟨by omega, hl₂⟩
        have ha₂ := ih (b := b+1) (r := r) hl₂
          (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
          (by omega) (by omega)
        have ha₃ := ih (b := b+1) (r := r) hl₃
          (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
          (by omega) (by omega)
        simp only [term, show b+1+r = b+r+1 by omega] at ha₂ ha₃
        have step := schur_le (hr i (by omega)) (term_nonneg hn r hl.2)
        rw [Matrix.add_hadamard, Matrix.add_hadamard] at step
        simp only [Matrix.hadamard_assoc] at step
        exact (scale_le (by positivity) step).trans (third ha ha₂ ha₃)

/-- Gram expansion by number of branchings, Song and Zhang, Lemma 3.12. -/
theorem expansion (N : ℕ → Matrix ι ι ℝ) (l h : ℕ) (P k : ℝ)
    (hP : 1 ≤ P) (hk : 1 ≤ k) (hn : ∀ i ≤ l, 0 ≤ N i)
    (hb : ∀ i ≤ l, N i ≤ P • N 0)
    (hr : ∀ i < l, N (i+1) ≤ N 0 + k • (N i ⊙ N i) + k^2 • (N i ⊙ N i ⊙ N i))
    (_hh : 1 ≤ h) (hs : P^(2*l+1) ≤ (8:ℝ)^h) :
    N l ≤ Matrix.of (fun i j => Real.exp (2 * (64*k*(2*(h:ℝ)+1)) * N 0 i j)) := by
  let X (i : ℕ) := k • N i
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have hX (i : ℕ) (hi : i ≤ l) : 0 ≤ X i :=
    ((Matrix.nonneg_iff_posSemidef.mp (hn i hi)).smul hk₀).nonneg
  have hBX (i : ℕ) (hi : i ≤ l) : X i ≤ P • X 0 := by
    unfold X
    rw [smul_comm P k]
    exact scale_le hk₀ (hb i hi)
  have hRX (i : ℕ) (hi : i < l) :
      X (i+1) ≤ X 0 + (X i ⊙ X i) + (X i ⊙ X i ⊙ X i) := by
    refine (scale_le hk₀ (hr i hi)).trans_eq ?_
    ext a b
    simp only [X, Matrix.smul_apply, Matrix.hadamard_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have ht := explore hP hX hBX hRX hs (3*h+1) (b := 0) (r := 0) (L := [l])
    (by simp [Fits]) (by simp) (by simp) (Nat.zero_le _) (by simp)
  simp only [term, epow_zero, Matrix.hadamard_of_one, Nat.add_zero, pow_zero, one_smul] at ht
  have hNX : N l ≤ X l := by
    simpa only [one_smul] using weight_le hk (hn l le_rfl)
  refine (hNX.trans ht).trans_eq ?_
  ext i j
  simp only [expent, X, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  congr 1
  ring

end
end SZC.Tree

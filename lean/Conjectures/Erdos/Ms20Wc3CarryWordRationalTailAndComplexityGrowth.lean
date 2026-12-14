import Mathlib

theorem Conjectures.Erdos.Ms20Wc3CarryWordRationalTailAndComplexityGrowth : (
(∀ (p q : ℕ) (xi : ℝ),
  1 < q → q < p → Nat.Coprime p q →
  let m_seq : ℕ → ℤ := fun n => ⌊xi * (((p : ℝ) / (q : ℝ)) ^ n)⌋
  let d_seq : ℕ → ℤ := fun n => (q : ℤ) * m_seq (n + 1) - (p : ℤ) * m_seq n
  (∀ n : ℕ, - (q : ℤ) < d_seq n ∧ d_seq n < (p : ℤ)) ∧
  (∀ n : ℕ,
    (m_seq 0 : ℝ) +
      (Finset.range n).sum (fun j =>
        ((d_seq j : ℝ) * ((q : ℝ) ^ j)) / ((p : ℝ) ^ (j + 1))) =
      (((q : ℝ) / (p : ℝ)) ^ n) * (m_seq n : ℝ) ∧
    |xi - ((m_seq 0 : ℝ) +
      (Finset.range n).sum (fun j =>
        ((d_seq j : ℝ) * ((q : ℝ) ^ j)) / ((p : ℝ) ^ (j + 1))))| <
      (((q : ℝ) / (p : ℝ)) ^ n))) ∧
(∀ (p q r s L : ℕ) (m0 : ℤ) (d : ℕ → ℤ),
  1 < q → q < p → Nat.Coprime p q → 1 ≤ s → 1 ≤ L →
  (∀ j : ℕ, r ≤ j → j < r + L → d (j + s) = d j) →
  let S_trunc : ℕ → ℚ := fun N =>
    (m0 : ℚ) + (Finset.range N).sum (fun j =>
      ((d j : ℚ) * ((q : ℚ) ^ j)) / ((p : ℚ) ^ (j + 1)))
  let R_per : ℚ :=
    S_trunc r +
      (((p : ℚ) ^ s) / (((p : ℚ) ^ s) - ((q : ℚ) ^ s))) *
        (Finset.range s).sum (fun u =>
          ((d (r + u) : ℚ) * ((q : ℚ) ^ (r + u))) / ((p : ℚ) ^ (r + u + 1)))
  (∃ A : ℤ, R_per = (A : ℚ) / (((p ^ r * (p ^ s - q ^ s) : ℕ) : ℚ))) ∧
  ((q ^ (r + s + L) : ℕ) : ℤ) ∣ (R_per - S_trunc (r + s + L)).num) ∧
(let subword : (ℕ → ℤ) → ℕ → ℕ → (ℕ → ℤ) := fun w k i t =>
    if t < k then w (i + t) else 0
 letI := Classical.decEq (ℕ → ℤ)
 ∀ (w : ℕ → ℤ) (C k : ℕ),
  1 ≤ C → 2 ≤ k →
  ((Finset.range (C * k + 1)).image (subword w k)).card ≤ C * k →
  ∃ r s L : ℕ,
    k / 2 ≤ s ∧ r + s ≤ (C + 1) * k ∧ k / 2 ≤ L ∧
    ∀ j : ℕ, r ≤ j → j < r + L → w (j + s) = w j)
) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p q x hq hp _ m d
    have qp : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have pp : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    let v (n : ℕ) := x * ((p : ℝ)/q)^n
    have lower (i : ℕ) : (m i : ℝ) ≤ v i := Int.floor_le _
    have upper (i : ℕ) : v i < (m i : ℝ) + 1 := Int.lt_floor_add_one _
    constructor
    · intro n
      have h : (q : ℝ) * v (n+1) = p * v n := by
        dsimp only [v]
        rw [pow_succ]
        field_simp
      dsimp only [d]
      have h₁ := mul_lt_mul_of_pos_left (upper (n+1)) qp
      have h₂ := mul_lt_mul_of_pos_left (upper n) pp
      have h₃ := mul_le_mul_of_nonneg_left (lower n) pp.le
      have h₄ := mul_le_mul_of_nonneg_left (lower (n+1)) qp.le
      constructor
      · exact_mod_cast (show -(q : ℝ) < q * (m (n+1) : ℝ) - p * (m n : ℝ) by linarith)
      · exact_mod_cast (show (q : ℝ) * (m (n+1) : ℝ) - p * (m n : ℝ) < p by linarith)
    · have tel (n : ℕ) :
          (m 0 : ℝ) + (Finset.range n).sum (fun j =>
            ((d j : ℝ) * ((q : ℝ) ^ j)) / ((p : ℝ) ^ (j + 1))) =
            ((q : ℝ)/p)^n * (m n : ℝ) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ← add_assoc, ih]
          dsimp only [d]
          push_cast
          rw [div_pow, div_pow, pow_succ, pow_succ]
          field_simp
          <;> ring
      intro n
      refine ⟨tel n, ?_⟩
      rw [tel n]
      have a : 0 < ((q : ℝ)/p)^n := by positivity
      have h : ((q : ℝ)/p)^n * v n = x := by
        dsimp only [v]
        rw [div_pow, div_pow]
        field_simp
      have h₁ := mul_lt_mul_of_pos_left (upper n) a
      have h₂ := mul_le_mul_of_nonneg_left (lower n) a.le
      rw [abs_lt]
      constructor <;> linarith
  · intro p q r s L m d hq hp hcop hs _ hrep S R
    have pp : 0 < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
    have lt : q^s < p^s := Nat.pow_lt_pow_left hp (by omega)
    have pos : (0:ℚ) < (p:ℚ)^s - (q:ℚ)^s := sub_pos.mpr (by exact_mod_cast lt)
    have step (n : ℕ) : S (n+1) = S n + (d n : ℚ)*q^n/(p:ℚ)^(n+1) := by
      simp only [S, Finset.sum_range_succ, add_assoc]
    -- Clearing a block of digits leaves a factor q^n in its numerator.
    have block (n k : ℕ) : ∃ a : ℤ,
        (S (n+k) - S n) * (p:ℚ)^(n+k) = (q:ℚ)^n * a := by
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨a,ha⟩ := ih
        refine ⟨a*p + d (n+k)*q^k, ?_⟩
        rw [← Nat.add_assoc, step, add_sub_right_comm, add_mul,
          div_mul_cancel₀ _ (by positivity), pow_succ, ← mul_assoc, ha, pow_add]
        push_cast
        ring
    have id0 : R * ((p:ℚ)^s - (q:ℚ)^s) =
        (p:ℚ)^s * S (r+s) - (q:ℚ)^s * S r := by
      dsimp only [R, S]
      rw [Finset.sum_range_add]
      field_simp
      <;> ring
    constructor
    · obtain ⟨a,ha⟩ := block 0 (r+s)
      obtain ⟨b,hb⟩ := block 0 r
      have z : S 0 = m := by simp [S]
      rw [zero_add, pow_zero, one_mul, z, pow_add] at ha
      rw [zero_add, pow_zero, one_mul, z] at hb
      refine ⟨a + m * p^(r+s) - (q:ℤ)^s * (b + m * p^r), ?_⟩
      rw [Nat.cast_mul, Nat.cast_sub lt.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
        eq_div_iff (by positivity), ← mul_assoc, mul_right_comm, id0]
      push_cast
      rw [pow_add]
      linear_combination ha - (q:ℚ)^s * hb
    · -- The periodic tail is unchanged when shifted by one matching digit.
      have inv (k : ℕ) (hk : k ≤ L) :
          R * ((p:ℚ)^s - (q:ℚ)^s) =
            (p:ℚ)^s * S (r+k+s) - (q:ℚ)^s * S (r+k) := by
        induction k with
        | zero => exact id0
        | succ k ih =>
          rw [ih (by omega), ← Nat.add_assoc, Nat.add_right_comm (r+k) 1 s,
            step, step, hrep (r+k) (by omega) (by omega),
            show r+k+s+1 = r+k+1+s by omega, pow_add (p:ℚ) (r+k+1) s,
            pow_add (q:ℚ) (r+k) s]
          field_simp
          <;> ring
      let n := r + L + s
      let D := p^n * (p^s - q^s)
      let y := R - S n
      obtain ⟨a,ha⟩ := block (r+L) s
      have h : y * (D:ℚ) = (q:ℚ)^n * a := by
        dsimp only [y,D,n]
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub lt.le, Nat.cast_pow, Nat.cast_pow,
          ← mul_assoc, mul_right_comm, sub_mul, inv L le_rfl, pow_add (q:ℚ) (r+L) s]
        linear_combination (q:ℚ)^s * ha
      have cop : Nat.Coprime (q^n) D := by
        have h' := (Nat.coprime_sub_self_right lt.le).mpr ((hcop.symm.pow_left s).pow_right s)
        have h'' : Nat.Coprime q (p^s - q^s) :=
          h'.of_dvd_left (dvd_pow_self q (by omega : s ≠ 0))
        exact ((hcop.symm.pow_right n).mul_right h'').pow_left n
      rw [show r+s+L = n by dsimp [n]; omega]
      change (↑(q^n) : ℤ) ∣ y.num
      apply cop.isCoprime.dvd_of_dvd_mul_right
      refine ⟨a * y.den, ?_⟩
      suffices (y.num : ℚ) * D = (q:ℚ)^n * (a * (y.den:ℚ)) by exact_mod_cast this
      rw [← Rat.mul_den_eq_num, mul_right_comm, h, mul_assoc]
  · intro word w C k _ hk count
    have lt : ((Finset.range (C*k+1)).image (word w k)).card <
        (Finset.range (C*k+1)).card := by rw [Finset.card_range]; omega
    obtain ⟨a,ha,b,hb,hne,eq⟩ := Finset.exists_ne_map_eq_of_card_image_lt lt
    rw [Finset.mem_range] at ha hb
    have pair : ∃ i j, i < j ∧ j ≤ C*k ∧ word w k i = word w k j := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨a,b,h,by omega,eq⟩
      · exact ⟨b,a,h,by omega,eq.symm⟩
    obtain ⟨i,j,hij,hj,e⟩ := pair
    let u := j-i
    have hu : 0 < u := by dsimp [u]; omega
    have per (x : ℕ) (lo : i ≤ x) (hi : x < i+k) : w (x+u) = w x := by
      have t := congrFun e (x-i)
      have hx : x-i < k := by omega
      simp only [word, ite_eq_left hx] at t
      rw [show i+(x-i) = x by omega, show j+(x-i) = x+u by dsimp [u]; omega] at t
      exact t.symm
    have mult (a x : ℕ) (lo : i ≤ x) (hi : x + a*u ≤ i+k) : w (x+a*u) = w x := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [Nat.succ_mul] at hi ⊢
        rw [← Nat.add_assoc, per _ (by omega) (by omega), ih (by omega)]
    -- Amplify a short period by its first multiple above half the word length.
    by_cases big : k/2 ≤ u
    · refine ⟨i,u,k/2,big,?_,le_rfl,?_⟩
      · rw [Nat.add_mul, one_mul]; dsimp [u]; omega
      · exact fun x a b => per x a (by omega)
    · let a := k/2/u
      have low : k/2 < a*u+u := Nat.lt_div_mul_add hu
      have high : a*u ≤ k/2 := Nat.div_mul_le_self _ _
      refine ⟨i,(a+1)*u,k/2,by rw [Nat.succ_mul]; omega,?_,le_rfl,?_⟩
      · rw [Nat.add_mul, one_mul, Nat.succ_mul]; dsimp [u] at *; omega
      · intro x lo hi
        rw [Nat.succ_mul, ← Nat.add_assoc, per _ (by omega) (by omega)]
        exact mult a x lo (by omega)

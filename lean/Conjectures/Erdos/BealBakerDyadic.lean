import Mathlib

private def fastPow2 (e : ℕ) : ℕ :=
  65536 ^ (e / 16) * 2 ^ (e - 16 * (e / 16))

private theorem fastPow2_eq (e : ℕ) : fastPow2 e = 2 ^ e := by
  unfold fastPow2
  have h16 : (65536 : ℕ) = 2 ^ 16 := by decide
  rw [h16, ← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  omega

private def bealN (k j : ℕ) : ℕ := 6 * (25 * (j + 1)) ^ k
private def bealD (k : ℕ) : ℕ := 5 * Nat.factorial k * 288 ^ k

private def bealCheck (k lo hi : ℕ) (isRight : Bool) : Bool :=
  if isRight then
    decide ((bealN k hi) ^ 12 ≤ (bealD k) ^ 12 * fastPow2 lo)
  else
    decide (hi ≤ 959) && decide ((bealN k hi) ^ 8 ≤ fastPow2 (959 - hi) * (bealD k) ^ 8)

private theorem bealN_mono {k j1 j2 : ℕ} (h : j1 ≤ j2) : bealN k j1 ≤ bealN k j2 := by
  unfold bealN
  exact Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 25 (Nat.add_le_add_right h 1)) k)

private theorem beal_of_check {k j lo hi : ℕ} {isRight : Bool}
    (hlo : lo ≤ j) (hhi : j ≤ hi) (hc : bealCheck k lo hi isRight = true) :
    2 ^ (j + 1) * (bealN k j) ^ 8 ≤ 2 ^ 960 * (bealD k) ^ 8 ∨
      (bealN k j) ^ 12 ≤ (bealD k) ^ 12 * 2 ^ j := by
  cases isRight with
  | false =>
    left
    simp only [bealCheck, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨hhi959, hmain⟩
    rw [fastPow2_eq] at hmain
    have h1 : 2 ^ (j + 1) ≤ 2 ^ (hi + 1) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hhi 1)
    have h2 : (bealN k j) ^ 8 ≤ (bealN k hi) ^ 8 := Nat.pow_le_pow_left (bealN_mono hhi) 8
    have h3 : 2 ^ (j + 1) * (bealN k j) ^ 8 ≤ 2 ^ (hi + 1) * (bealN k hi) ^ 8 := Nat.mul_le_mul h1 h2
    have h4 : 2 ^ (hi + 1) * (bealN k hi) ^ 8 ≤ 2 ^ (hi + 1) * (2 ^ (959 - hi) * (bealD k) ^ 8) :=
      Nat.mul_le_mul_left _ hmain
    have h5 : 2 ^ (hi + 1) * 2 ^ (959 - hi) = 2 ^ 960 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [← Nat.mul_assoc, h5] at h4
    exact Nat.le_trans h3 h4
  | true =>
    right
    simp only [bealCheck, ↓reduceIte, decide_eq_true_eq] at hc
    rw [fastPow2_eq] at hc
    have h1 : (bealN k j) ^ 12 ≤ (bealN k hi) ^ 12 := Nat.pow_le_pow_left (bealN_mono hhi) 12
    have h2 : (bealD k) ^ 12 * 2 ^ lo ≤ (bealD k) ^ 12 * 2 ^ j :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hlo)
    exact Nat.le_trans h1 (Nat.le_trans hc h2)

private def coverCheck (k : ℕ) : ℕ → List (ℕ × Bool) → Bool
  | cur, [] => decide (960 ≤ cur)
  | cur, (hi, isRight) :: rest =>
    decide (cur ≤ hi) && bealCheck k cur hi isRight && coverCheck k (hi + 1) rest

private theorem beal_of_cover {k j cur : ℕ} {L : List (ℕ × Bool)}
    (hlo : cur ≤ j) (hhi : j ≤ 959) (hc : coverCheck k cur L = true) :
    2 ^ (j + 1) * (bealN k j) ^ 8 ≤ 2 ^ 960 * (bealD k) ^ 8 ∨
      (bealN k j) ^ 12 ≤ (bealD k) ^ 12 * 2 ^ j := by
  induction L generalizing cur with
  | nil =>
    simp only [coverCheck, decide_eq_true_eq] at hc
    omega
  | cons hd tl ih =>
    rcases hd with ⟨hi, isRight⟩
    simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨_, hchk⟩, hrest⟩
    by_cases hj : j ≤ hi
    · exact beal_of_check hlo hj hchk
    · exact ih (by omega) hrest

private def bealTable : List (List (ℕ × Bool)) := [
  [(956, false), (959, true)],
  [(906, false), (959, true)],
  [(865, false), (959, true)],
  [(829, false), (959, true)],
  [(797, false), (959, true)],
  [(769, false), (959, true)],
  [(744, false), (959, true)],
  [(720, false), (959, true)],
  [(699, false), (959, true)],
  [(680, false), (959, true)],
  [(663, false), (959, true)],
  [(647, false), (959, true)],
  [(632, false), (959, true)],
  [(619, false), (959, true)],
  [(606, false), (840, true), (959, true)],
  [(595, false), (724, true), (959, true)],
  [(585, false), (641, true), (785, true), (959, true)],
  [(575, false), (578, true), (583, true), (593, true), (614, true), (660, true), (771, true), (959, true)],
  [(614, true), (618, true), (626, true), (643, true), (679, true), (762, true), (959, true)],
  [(673, true), (701, true), (763, true), (922, true), (959, true)],
  [(733, true), (788, true), (924, true), (959, true)],
  [(794, true), (881, true), (959, true)],
  [(855, true), (959, true)],
  [(916, true), (959, true)],
  [(959, true)],
  [(959, true)]
]

private def allCheckAux : ℕ → List (List (ℕ × Bool)) → Bool
  | _, [] => true
  | k, L :: rest => coverCheck k (48 * k - 251) L && allCheckAux (k + 1) rest

private theorem allCheckAux_get {k0 : ℕ} {T : List (List (ℕ × Bool))}
    (h : allCheckAux k0 T = true) {i : ℕ} (hi : i < T.length) :
    coverCheck (k0 + i) (48 * (k0 + i) - 251) (T[i]) = true := by
  induction T generalizing k0 i with
  | nil => cases hi
  | cons hd tl ih =>
    simp only [allCheckAux, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have hlt : i < tl.length := Nat.lt_of_succ_lt_succ hi
      have := ih h.2 hlt
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private theorem bealTable_ok : allCheckAux 0 bealTable = true := by decide

theorem Conjectures.Erdos.BealBakerDyadic : ((∀ k j : ℕ, k ≤ 25 → 48*k ≤ j+251 → j ≤ 959 → let N := 6*(25*(j+1))^k; let D := 5*Nat.factorial k*288^k; 2^(j+1)*N^8 ≤ 2^960*D^8 ∨ N^12 ≤ D^12*2^j)) := by
  intro k j hk hkj hj
  have hlen : k < bealTable.length := by
    have : bealTable.length = 26 := rfl
    omega
  have hcov := allCheckAux_get bealTable_ok hlen
  simp only [Nat.zero_add] at hcov
  exact beal_of_cover (by omega) hj hcov

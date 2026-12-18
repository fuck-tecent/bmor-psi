import Mathlib

namespace LebesgueNagellOddPrime

namespace SmallPrimes

/-- Fast modular exponentiation b^e mod m. -/
def powMod (b e m : ℕ) : ℕ :=
  match e with
  | 0 => 1 % m
  | e + 1 => (b * powMod b e m) % m

lemma powMod_eq (b e m : ℕ) : powMod b e m = (b ^ e) % m := by
  induction e with
  | zero => simp [powMod]
  | succ e ih =>
    simp only [powMod, ih, pow_succ']
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- Check if n mod q is NOT a quadratic residue mod q. -/
def notSquareMod (q n : ℕ) : Bool :=
  (List.range q).all fun r => decide ((r * r) % q ≠ n % q)

lemma notSquareMod_sound {q n : ℕ} (hq : 0 < q) (h : notSquareMod q n = true) :
    ∀ x : ℤ, x ^ 2 ≠ (n : ℤ) := by
  intro x hx
  have hnat : x.natAbs ^ 2 = n := by
    have h1 : (x.natAbs : ℤ) ^ 2 = (n : ℤ) := by rw [Int.natAbs_sq]; exact hx
    exact_mod_cast h1
  let r := x.natAbs % q
  have hr_mem : r ∈ List.range q := List.mem_range.mpr (Nat.mod_lt _ hq)
  have hspec := List.all_eq_true.mp h r hr_mem
  have hne : (r * r) % q ≠ n % q := of_decide_eq_true hspec
  apply hne
  rw [← hnat, sq]
  exact (Nat.mul_mod x.natAbs x.natAbs q).symm

def testPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

def ruledOut (p y : ℕ) : Bool :=
  testPrimes.any fun q => notSquareMod q (powMod y p q + 2)

lemma ruledOut_sound {p y : ℕ} (h : ruledOut p y = true) :
    ∀ x : ℤ, x ^ 2 - 2 ≠ (y : ℤ) ^ p := by
  intro x hx
  obtain ⟨q, hq_mem, hq_ok⟩ := List.any_eq_true.mp h
  have hq_pos : 0 < q := by
    simp only [testPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq_mem
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hx2 : x ^ 2 = ((y ^ p + 2 : ℕ) : ℤ) := by push_cast; linarith
  have hmod_eq : (powMod y p q + 2) % q = (y ^ p + 2) % q := by
    rw [powMod_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hns : notSquareMod q (y ^ p + 2) = true := by
    unfold notSquareMod at hq_ok ⊢
    simpa only [hmod_eq] using hq_ok
  exact notSquareMod_sound hq_pos hns x hx2

/-- Check y = 8*(start + k) + 7 for k < len. -/
def checkChunk (p start len : ℕ) : Bool :=
  (List.range len).all fun k => ruledOut p (8 * (start + k) + 7)

lemma checkChunk_sound {p start len : ℕ} (h : checkChunk p start len = true)
    {x : ℤ} {k : ℕ} (hk1 : start ≤ k) (hk2 : k < start + len)
    (heq : x ^ 2 - 2 = ((8 * k + 7 : ℕ) : ℤ) ^ p) : False := by
  have hmem : k - start ∈ List.range len := List.mem_range.mpr (by omega)
  have hok : ruledOut p (8 * (start + (k - start)) + 7) = true := List.all_eq_true.mp h (k - start) hmem
  rw [Nat.add_sub_cancel' hk1] at hok
  exact ruledOut_sound hok x heq

private lemma to_chunk_idx {y : ℤ} {count : ℕ} (hy7 : 7 ≤ y) (hy8 : y % 8 = 7)
    (hymax : y < 8 * (count : ℤ) + 7) :
    ∃ k : ℕ, k < count ∧ y = ((8 * k + 7 : ℕ) : ℤ) := by
  refine ⟨((y - 7) / 8).toNat, ?_, ?_⟩
  · omega
  · push_cast; omega

private lemma check_11_0 : checkChunk 11 0 100 = true := by decide
private lemma check_11_1 : checkChunk 11 100 100 = true := by decide
private lemma check_11_2 : checkChunk 11 200 100 = true := by decide
private lemma check_11_3 : checkChunk 11 300 75 = true := by decide
private lemma check_13_0 : checkChunk 13 0 60 = true := by decide
private lemma check_13_1 : checkChunk 13 60 53 = true := by decide
private lemma check_17 : checkChunk 17 0 25 = true := by decide
private lemma check_19 : checkChunk 19 0 15 = true := by decide
private lemma check_23 : checkChunk 23 0 7 = true := by decide
private lemma check_29 : checkChunk 29 0 3 = true := by decide
private lemma check_31 : checkChunk 31 0 3 = true := by decide
private lemma check_37 : checkChunk 37 0 2 = true := by decide
private lemma check_41 : checkChunk 41 0 2 = true := by decide
private lemma check_43 : checkChunk 43 0 2 = true := by decide

theorem no_sol_11 {x y : ℤ} (h : x ^ 2 - 2 = y ^ 11) (h7 : 7 ≤ y) (h8 : y % 8 = 7) (hm : y ≤ 3000) : False := by
  obtain ⟨k, hk, rfl⟩ := to_chunk_idx (count := 375) h7 h8 (by omega)
  by_cases h1 : k < 100
  · exact checkChunk_sound check_11_0 (by omega) h1 h
  by_cases h2 : k < 200
  · exact checkChunk_sound check_11_1 (by omega) h2 h
  by_cases h3 : k < 300
  · exact checkChunk_sound check_11_2 (by omega) h3 h
  exact checkChunk_sound check_11_3 (by omega) (by omega) h

theorem no_sol_13 {x y : ℤ} (h : x ^ 2 - 2 = y ^ 13) (h7 : 7 ≤ y) (h8 : y % 8 = 7) (hm : y ≤ 900) : False := by
  obtain ⟨k, hk, rfl⟩ := to_chunk_idx (count := 113) h7 h8 (by omega)
  by_cases h1 : k < 60
  · exact checkChunk_sound check_13_0 (by omega) h1 h
  exact checkChunk_sound check_13_1 (by omega) (by omega) h

theorem no_sol_17 {x y : ℤ} (h : x ^ 2 - 2 = y ^ 17) (h7 : 7 ≤ y) (h8 : y % 8 = 7) (hm : y ≤ 200) : False := by
  obtain ⟨k, hk, rfl⟩ := to_chunk_idx (count := 25) h7 h8 (by omega)
  exact checkChunk_sound check_17 (by omega) hk h

theorem no_sol_19 {x y : ℤ} (h : x ^ 2 - 2 = y ^ 19) (h7 : 7 ≤ y) (h8 : y % 8 = 7) (hm : y ≤ 120) : False := by
  obtain ⟨k, hk, rfl⟩ := to_chunk_idx (count := 15) h7 h8 (by omega)
  exact checkChunk_sound check_19 (by omega) hk h

theorem no_sol_23 {x y : ℤ} (h : x ^ 2 - 2 = y ^ 23) (h7 : 7 ≤ y) (h8 : y % 8 = 7) (hm : y ≤ 50) : False := by
  obtain ⟨k, hk, rfl⟩ := to_chunk_idx (count := 7) h7 h8 (by omega)
  exact checkChunk_sound check_23 (by omega) hk h

theorem no_sol_29 {x y : ℤ} (h : x ^ 2 - 2 = y ^ 29) (h7 : 7 ≤ y) (h8 : y % 8 = 7) (hm : y ≤ 25) : False := by
  obtain ⟨k, hk, rfl⟩ := to_chunk_idx (count := 3) h7 h8 (by omega)
  exact checkChunk_sound check_29 (by omega) hk h

theorem no_sol_31 {x y : ℤ} (h : x ^ 2 - 2 = y ^ 31) (h7 : 7 ≤ y) (h8 : y % 8 = 7) (hm : y ≤ 20) : False := by
  obtain ⟨k, hk, rfl⟩ := to_chunk_idx (count := 3) h7 h8 (by omega)
  exact checkChunk_sound check_31 (by omega) hk h

theorem no_sol_37 {x y : ℤ} (h : x ^ 2 - 2 = y ^ 37) (h7 : 7 ≤ y) (h8 : y % 8 = 7) (hm : y ≤ 15) : False := by
  obtain ⟨k, hk, rfl⟩ := to_chunk_idx (count := 2) h7 h8 (by omega)
  exact checkChunk_sound check_37 (by omega) hk h

theorem no_sol_41 {x y : ℤ} (h : x ^ 2 - 2 = y ^ 41) (h7 : 7 ≤ y) (h8 : y % 8 = 7) (hm : y ≤ 10) : False := by
  obtain ⟨k, hk, rfl⟩ := to_chunk_idx (count := 2) h7 h8 (by omega)
  exact checkChunk_sound check_41 (by omega) hk h

theorem no_sol_43 {x y : ℤ} (h : x ^ 2 - 2 = y ^ 43) (h7 : 7 ≤ y) (h8 : y % 8 = 7) (hm : y ≤ 10) : False := by
  obtain ⟨k, hk, rfl⟩ := to_chunk_idx (count := 2) h7 h8 (by omega)
  exact checkChunk_sound check_43 (by omega) hk h

end SmallPrimes

end LebesgueNagellOddPrime

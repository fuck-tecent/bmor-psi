import Mathlib
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.ExactRows
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Reduction
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Tables

namespace ExactBinary

set_option maxRecDepth 65536 in
set_option maxHeartbeats 96000000 in
theorem sieve_eq : sieveBits = FourPrime.slimSource 16785408 6000 := by
  decide +kernel

theorem sieve_sound (i : Nat) (hi : sieveBits.testBit i = true) : (2*i+3).Prime := by
  rw [sieve_eq] at hi
  exact FourPrime.slimSource_sound (by decide) (by decide) hi

set_option maxRecDepth 65536 in
set_option maxHeartbeats 96000000 in
theorem product_sound : ValidProduct primeProduct 790571 :=
  valid_from_mod primeProduct 790571 790571 (by decide +kernel)

theorem checked {lo hi : Nat} (xs : List Nat)
    (hr : run sieveBits primeProduct 790571 16777216 lo xs = true)
    (hl : lo % 2 = 0) (hh : lo + 2*16777216*xs.length = hi) : Covered lo hi := by
  subst hi
  exact run_sound sieve_sound product_sound hr hl

end ExactBinary

namespace CompleteTernaryReduction

def Pair (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

def Triple (n : ℕ) : Prop := ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

theorem small_of_adjacent {B n : ℕ}
    (adj : ∀ e : ℕ, Even e → 4 ≤ e → e ≤ B → Pair e ∨ Pair (e - 2))
    (hl : 7 ≤ n) (hu : n ≤ B + 3) (ho : n % 2 = 1) : Triple n := by
  have he : Even (n - 3) := Nat.even_iff.mpr (by omega)
  rcases adj (n - 3) he (by omega) (by omega) with ⟨p, q, hp, hq, h⟩ | ⟨p, q, hp, hq, h⟩
  · exact ⟨p, q, 3, hp, hq, Nat.prime_three, by omega⟩
  · exact ⟨p, q, 5, hp, hq, by decide, by omega⟩

theorem triple_of_remainder {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n)
    (h : Pair (n - p)) : Triple n := by
  obtain ⟨q, r, hq, hr, he⟩ := h
  exact ⟨p, q, r, hp, hq, hr, by omega⟩

theorem assemble_ranges {B T : ℕ}
    (adj : ∀ e : ℕ, Even e → 4 ≤ e → e ≤ B → Pair e ∨ Pair (e - 2))
    (middle : ∀ n : ℕ, 7 ≤ n → B + 3 < n → n < T → n % 2 = 1 →
      ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ Pair (n - p))
    (tail : ∀ n : ℕ, T ≤ n → n % 2 = 1 → Triple n)
    (n : ℕ) (hn : 7 ≤ n) (ho : n % 2 = 1) : Triple n := by
  by_cases h : n ≤ B + 3
  · exact small_of_adjacent adj hn h ho
  by_cases ht : T ≤ n
  · exact tail n ht ho
  obtain ⟨p, hp, hpn, he⟩ := middle n hn (by omega) (by omega) ho
  exact triple_of_remainder hp hpn he

theorem finish (oddThree : ∀ n : ℕ, 7 ≤ n → n % 2 = 1 → Triple n) :
    (letI := Classical.propDecidable;
    (∀ N : ℕ, 7 ≤ N → N % 2 = 1 →
      ∃ p₁ ∈ Finset.Icc 2 N, ∃ p₂ ∈ Finset.Icc 2 N, ∃ p₃ ∈ Finset.Icc 2 N,
        p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ + p₂ + p₃ = N) ∧
    (∀ N : ℕ, 8 ≤ N → N % 2 = 0 →
      ∃ p₁ ∈ Finset.Icc 2 N, ∃ p₂ ∈ Finset.Icc 2 N,
        ∃ p₃ ∈ Finset.Icc 2 N, ∃ p₄ ∈ Finset.Icc 2 N,
          p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧ p₁ + p₂ + p₃ + p₄ = N) ∧
    (∀ N : ℕ, 4 ≤ N →
      (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + p₂ = N) ∨
      (∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ + p₂ + p₃ = N) ∨
      (∃ p₁ p₂ p₃ p₄ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧
        p₁ + p₂ + p₃ + p₄ = N))) := by
  classical
  have four (n : ℕ) (hn : 8 ≤ n) (he : n % 2 = 0) :
      ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p + q + r + s = n := by
    by_cases h8 : n = 8
    · subst n
      exact ⟨2, 2, 2, 2, Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, rfl⟩
    obtain ⟨p, q, r, hp, hq, hr, h⟩ := oddThree (n - 3) (by omega) (by omega)
    exact ⟨p, q, r, 3, hp, hq, hr, Nat.prime_three, by omega⟩
  constructor
  · intro n hn ho
    obtain ⟨p, q, r, hp, hq, hr, h⟩ := oddThree n hn ho
    exact ⟨p, Finset.mem_Icc.mpr ⟨hp.two_le, by omega⟩,
      q, Finset.mem_Icc.mpr ⟨hq.two_le, by omega⟩,
      r, Finset.mem_Icc.mpr ⟨hr.two_le, by omega⟩, hp, hq, hr, h⟩
  constructor
  · intro n hn he
    obtain ⟨p, q, r, s, hp, hq, hr, hs, h⟩ := four n hn he
    exact ⟨p, Finset.mem_Icc.mpr ⟨hp.two_le, by omega⟩,
      q, Finset.mem_Icc.mpr ⟨hq.two_le, by omega⟩,
      r, Finset.mem_Icc.mpr ⟨hr.two_le, by omega⟩,
      s, Finset.mem_Icc.mpr ⟨hs.two_le, by omega⟩, hp, hq, hr, hs, h⟩
  · intro n hn
    by_cases hl : n < 7
    · left
      have h : n = 4 ∨ n = 5 ∨ n = 6 := by omega
      rcases h with rfl | rfl | rfl
      · exact ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩
      · exact ⟨2, 3, Nat.prime_two, Nat.prime_three, rfl⟩
      · exact ⟨3, 3, Nat.prime_three, Nat.prime_three, rfl⟩
    by_cases ho : n % 2 = 1
    · exact Or.inr (Or.inl (oddThree n (by omega) ho))
    · exact Or.inr (Or.inr (four n (by omega) (by omega)))

end CompleteTernaryReduction


namespace ExactBinary





private theorem dup_hit {b d t : Nat} (h : (dup b d).testBit t = true) :
    b.testBit t = true ∨ (d ≤ t ∧ b.testBit (t-d) = true) := by
  simpa only [dup, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq] using h

private theorem group_hit {b t : Nat} (h : (groupBits b).testBit t = true) :
    ∃ s : Nat, (s=0 ∨ s=105 ∨ s=210 ∨ s=315) ∧ s ≤ t ∧ b.testBit (t-s) = true := by
  rcases dup_hit h with x | ⟨ht,x⟩
  · rcases dup_hit x with h0 | ⟨h1,h2⟩
    · exact ⟨0, Or.inl rfl, Nat.zero_le _, by simpa using h0⟩
    · exact ⟨105, Or.inr (Or.inl rfl), h1,h2⟩
  · rcases dup_hit x with h0 | ⟨h1,h2⟩
    · exact ⟨210, Or.inr (Or.inr (Or.inl rfl)), ht,h0⟩
    · exact ⟨315, Or.inr (Or.inr (Or.inr rfl)), by omega, by
        rwa [show t-210-105=t-315 by omega] at h2⟩



private theorem group_mem {lo a s : Nat} {xs : List Nat} (ha : a ∈ xs)
    (hs : s=0 ∨ s=105 ∨ s=210 ∨ s=315) :
    lo-(2*a+3)+2*s ∈ groupPs lo xs := by
  unfold groupPs
  refine List.mem_flatMap.mpr ⟨a,ha,?_⟩
  rcases hs with rfl | rfl | rfl | rfl <;> simp



theorem group_sound {lo : Nat} {xs : List Nat} (hl : lo % 2 = 0) (hr : groupRow lo xs = true) :
    Covered lo (lo+31457280) := by
  simp only [groupRow, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hbds : ∀ p ∈ groupPs lo xs, 2 ≤ p ∧ p < (790571+1)^2 := fun p h =>
    of_decide_eq_true (List.all_eq_true.mp hr.1.1 p h)
  have hg := Nat.coprime_iff_gcd_eq_one.mpr hr.1.2
  have hp := FourPrime.primes_of_coprime (product_sound _ hg) hbds
  intro n hn hlow hhigh
  have he := Nat.even_iff.mp hn
  let j := (n-lo)/2
  have hj : j < 15728640 := by dsimp [j]; omega
  have eq : n = lo+2*j := by dsimp [j]; omega
  have hb := congrArg (fun z : Nat => z.testBit j) hr.2
  simp only [Nat.testBit_and, FourPrime.low_bit, hj, decide_true, Bool.and_true] at hb
  rcases cover_hit hb with h0 | ⟨a,ha,hit⟩
  · simp at h0
  · obtain ⟨s,hs,hst,hq⟩ := group_hit hit
    have h0 : lo-(2*a+3) ∈ groupPs lo xs := by
      simpa using (group_mem (lo := lo) (s := 0) ha (Or.inl rfl))
    have hh := (hbds _ h0).1
    exact ⟨_,_,hp _ (group_mem (lo := lo) ha hs),sieve_sound _ hq,by omega⟩









theorem groupRun_sound {table lo : Nat} {cs : List Nat} (hl : lo % 2 = 0)
    (h : groupRun table lo cs = true) : Covered lo (lo+31457280*cs.length) := by
  induction cs generalizing lo with
  | nil => intro n _ h₁ h₂; simp at h₂; omega
  | cons x xs ih =>
    rw [groupRun, Bool.and_eq_true] at h
    have got := join (group_sound hl h.1) (ih (by omega) h.2)
    rw [List.length_cons, Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm]
    exact got

end ExactBinary

namespace ExactBinary



abbrev G (i j : Nat) := Covered (8388614+31457280*i) (8388614+31457280*j)

theorem g (i : Nat) (cs : List Nat)
    (h : groupRun rankBits (8388614+31457280*i) cs = true) :
    G i (i+cs.length) := by
  have hh := groupRun_sound (hl := (show (8388614+31457280*i) % 2 = 0 by omega)) h
  change Covered _ _
  rwa [show 8388614+31457280*(i+cs.length) =
      (8388614+31457280*i)+31457280*cs.length by omega]

end ExactBinary

namespace ExactBinary

theorem scan_sound {i j : Nat} (witness : Data.G i j) : G i j := by
  induction witness with
  | g i cs h => exact ExactBinary.g i cs h
  | join _ _ ha hb => exact join ha hb

end ExactBinary

import Mathlib

namespace Chord271574

-- Every composite in the interval has a prime factor at most 522.
def test (q : ℕ) : Bool := Nat.gcd q (Nat.factorial 522) == 1

theorem test_spec {q : ℕ} (lo : 522 < q) (hi : q ≤ 272000) :
    test q = true ↔ Nat.Prime q := by
  unfold test
  rw [beq_iff_eq]
  change q.Coprime (Nat.factorial 522) ↔ _
  refine ⟨fun h => ?_, fun h => h.coprime_factorial_of_lt lo⟩
  have hf := (Nat.coprime_factorial_iff (show q ≠ 1 by omega)).mp h
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hn
  have hb := Nat.pow_le_pow_left (show 523 ≤ q.minFac by omega) 2
  omega

def hits (p : ℕ) : List ℕ :=
  (List.range 18).filter fun i => test (271574 + 6*i - p)

def good (p : ℕ) : Bool :=
  !(decide (p < 34992) && (decide (p ≤ 187) || Nat.gcd p (Nat.factorial 187) == 1)
    && test (271574 - p)) ||
  (hits p).length != 2 || (hits p).all (fun i => i == 0 || i == 6 || i == 11)

def scan : ℕ → ℕ → Bool
  | 0, a => good a
  | d+1, a => scan d a && scan d (a + 2^d)

theorem sound (d a p : ℕ) (h : scan d a = true) (l : a ≤ p) (u : p < a + 2^d) :
    good p = true := by
  induction d generalizing a with
  | zero =>
    simp only [pow_zero] at u
    obtain rfl : p = a := by omega
    exact h
  | succ d ih =>
    rw [scan, Bool.and_eq_true] at h
    rw [pow_succ] at u
    by_cases ht : p < a + 2^d
    · exact ih a h.1 l ht
    · exact ih (a + 2^d) h.2 (by omega) (by omega)

set_option maxHeartbeats 4000000 in
theorem block0 : scan 11 0 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block1 : scan 11 2048 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block2 : scan 11 4096 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block3 : scan 11 6144 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block4 : scan 11 8192 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block5 : scan 11 10240 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block6 : scan 11 12288 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block7 : scan 11 14336 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block8 : scan 11 16384 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block9 : scan 11 18432 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block10 : scan 11 20480 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block11 : scan 11 22528 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block12 : scan 11 24576 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block13 : scan 11 26624 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block14 : scan 11 28672 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block15 : scan 11 30720 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block16 : scan 11 32768 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem block17 : scan 11 34816 = true := by decide +kernel


theorem checked (p : ℕ) (hp : p < 34992) : good p = true := by
  by_cases h0 : p < 2048
  · exact sound 11 0 p block0 (by omega) h0
  by_cases h1 : p < 4096
  · exact sound 11 2048 p block1 (by omega) h1
  by_cases h2 : p < 6144
  · exact sound 11 4096 p block2 (by omega) h2
  by_cases h3 : p < 8192
  · exact sound 11 6144 p block3 (by omega) h3
  by_cases h4 : p < 10240
  · exact sound 11 8192 p block4 (by omega) h4
  by_cases h5 : p < 12288
  · exact sound 11 10240 p block5 (by omega) h5
  by_cases h6 : p < 14336
  · exact sound 11 12288 p block6 (by omega) h6
  by_cases h7 : p < 16384
  · exact sound 11 14336 p block7 (by omega) h7
  by_cases h8 : p < 18432
  · exact sound 11 16384 p block8 (by omega) h8
  by_cases h9 : p < 20480
  · exact sound 11 18432 p block9 (by omega) h9
  by_cases h10 : p < 22528
  · exact sound 11 20480 p block10 (by omega) h10
  by_cases h11 : p < 24576
  · exact sound 11 22528 p block11 (by omega) h11
  by_cases h12 : p < 26624
  · exact sound 11 24576 p block12 (by omega) h12
  by_cases h13 : p < 28672
  · exact sound 11 26624 p block13 (by omega) h13
  by_cases h14 : p < 30720
  · exact sound 11 28672 p block14 (by omega) h14
  by_cases h15 : p < 32768
  · exact sound 11 30720 p block15 (by omega) h15
  by_cases h16 : p < 34816
  · exact sound 11 32768 p block16 (by omega) h16
  by_cases h17 : p < 36864
  · exact sound 11 34816 p block17 (by omega) h17

  omega

def marks (p : ℕ) := (Finset.range 18).filter (fun i => Nat.Prime (271574 + 6*i - p))

theorem neighbor (p i : ℕ) (hp : p.Prime) (hb : p < 34992)
    (hc : (marks p).card = 2) (hz : 0 ∈ marks p) (hi : i ∈ marks p) :
    i = 0 ∨ i = 6 ∨ i = 11 := by
  have hm : (hits p).toFinset = marks p := by
    ext j
    simp only [List.mem_toFinset, hits, List.mem_filter, List.mem_range, marks,
      Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun hj => test_spec (by omega) (by omega)
  rw [← hm] at hc hi
  have hn : (hits p).Nodup := List.nodup_range.filter _
  rw [List.toFinset_card_of_nodup hn] at hc
  have h0 : test (271574 - p) = true := by
    apply (test_spec (by omega) (by omega)).mpr
    simpa using (Finset.mem_filter.mp hz).2
  have hg : (decide (p ≤ 187) || Nat.gcd p (Nat.factorial 187) == 1) = true := by
    rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact or_iff_not_imp_left.mpr fun h => hp.coprime_factorial_of_lt (by omega)
  have hw := checked p hb
  simp only [good, decide_eq_true hb, hg, h0, Bool.true_and, Bool.not_true,
    hc, bne_self_eq_false, Bool.false_or] at hw
  have ht := List.all_eq_true.mp hw i (List.mem_toFinset.mp hi)
  simpa only [Bool.or_eq_true, beq_iff_eq, or_assoc] using ht

-- Reflect the origin across the chord y = 17x - 66.
noncomputable def coords (i t : ℕ) : ℝ :=
  if i = 0 then (if t = 0 then 1122/145 else -66/145)
  else if t = 0 then i else (i : ℝ)^2

end Chord271574

open Chord271574

theorem Conjectures.Cuts.Refute83f34e02cbec642b36b9ba3c : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let S := fun p : ℕ => (Finset.range k).filter (fun i => Nat.Prime (n+6*i-p))
      let E := fun i j : ℕ => ∃ p ∈ P, p < 6*k^3 ∧ (S p).card = 2 ∧ i ∈ S p ∧ j ∈ S p
      let D := fun i j : ℕ => ((i:ℝ)-j)^2 + ((i:ℝ)^2-(j:ℝ)^2)^2
      ∀ m : ℕ, ∀ x : ℕ → ℕ → ℝ,
        let L := fun i j : ℕ => ∑ t ∈ Finset.range m, (x i t - x j t)^2
        (∀ i j : ℕ, E i j → L i j = D i j) →
        ∀ i j : ℕ, i < k → j < k → L i j = D i j) := by

  intro h
  have hh := h 271574 (by decide) ⟨135787, rfl⟩
  have hk : Nat.log 2 271574 = 18 := by decide +kernel
  dsimp only at hh
  rw [hk] at hh
  specialize hh 2 coords
  have hh' := hh (by
    intro i j he
    obtain ⟨p, hp, hb, hc, hi, hj⟩ := he
    have hpr := (Finset.mem_filter.mp hp).2.2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    by_cases hz : i = 0
    · subst i
      rcases neighbor p j hpr hb hc hi hj with rfl | rfl | rfl <;> norm_num [coords]
    by_cases hw : j = 0
    · subst j
      rcases neighbor p i hpr hb hc hj hi with rfl | rfl | rfl <;> norm_num [coords]
    · simp [coords, hz, hw])
  have bad := hh' 0 1 (by decide) (by decide)
  norm_num [Finset.sum_range_succ, coords] at bad

import Mathlib


namespace EdgeGap

def test (x : ℕ) : Bool :=
  if x ≤ 256 then decide x.Prime else Nat.gcd x (Nat.factorial 256) == 1

def hit (p i : ℕ) : Bool :=
  let x := 65552 + 6*i - p
  decide (3 ≤ x) && decide (x < 65552) && test x

def count (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => count p n + if hit p n then 1 else 0

def good (p : ℕ) : Bool :=
  !(test p && hit p 0 && hit p 9 && count p 16 == 3)

def scan : ℕ → ℕ → Bool
  | 0, a => good a
  | d+1, a => scan d a && scan d (a + 2^d)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem cert : scan 16 16 = true := by decide +kernel
theorem small : scan 4 0 = true := by decide +kernel

theorem test_spec {x : ℕ} (hx : x < 65552) : test x = true ↔ x.Prime := by
  unfold test
  split
  · exact decide_eq_true_iff
  · rename_i h
    rw [beq_iff_eq]
    change x.Coprime (Nat.factorial 256) ↔ _
    constructor
    · intro hc
      have hl := (Nat.coprime_factorial_iff (m := x) (n := 256) (by omega)).mp hc
      by_contra hn
      have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hn
      have := Nat.pow_le_pow_left (show 257 ≤ x.minFac by omega) 2
      omega
    · exact fun hp => hp.coprime_factorial_of_lt (by omega)

theorem scan_spec (d a p : ℕ) (h : scan d a = true)
    (hl : a ≤ p) (hu : p < a + 2^d) : good p = true := by
  induction d generalizing a with
  | zero =>
    simp only [pow_zero] at hu
    obtain rfl : a = p := by omega
    exact h
  | succ d ih =>
    rw [scan, Bool.and_eq_true] at h
    rw [pow_succ] at hu
    by_cases e : p < a + 2^d
    · exact ih a h.1 hl e
    · exact ih _ h.2 (by omega) (by omega)

def rows := (Finset.Ico 3 65552).filter Nat.Prime
def supp (p : ℕ) := (Finset.univ : Finset (Fin 16)).filter
  (fun i => 65552+6*i.val-p ∈ rows)

theorem hit_spec (p i : ℕ) : hit p i = true ↔ 65552+6*i-p ∈ rows := by
  simp only [hit, Bool.and_eq_true, decide_eq_true_eq, rows, Finset.mem_filter,
    Finset.mem_Ico]
  exact and_congr_right fun h => test_spec h.2

theorem count_spec (p n : ℕ) :
    count p n = ∑ i ∈ Finset.range n, if hit p i then 1 else 0 := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count, Finset.sum_range_succ, ih]

theorem missing (p : ℕ) (hp : p ∈ rows) (hc : (supp p).card = 3) :
    ¬ ((0 : Fin 16) ∈ supp p ∧ (9 : Fin 16) ∈ supp p) := by
  intro h
  obtain ⟨hu, hprime⟩ := Finset.mem_filter.mp hp
  have hb := (Finset.mem_Ico.mp hu).2
  have hg : good p = true := by
    by_cases e : p < 16
    · exact scan_spec 4 0 p small (Nat.zero_le _) e
    · exact scan_spec 16 16 p cert (by omega) hb
  have h₀ : hit p 0 = true := (hit_spec p 0).mpr (Finset.mem_filter.mp h.1).2
  have h₉ : hit p 9 = true := (hit_spec p 9).mpr (Finset.mem_filter.mp h.2).2
  have he : count p 16 = 3 := by
    rw [count_spec, ← Fin.sum_univ_eq_sum_range, ← hc, supp, Finset.card_filter]
    simp only [hit_spec]
  simp [good, (test_spec hb).mpr hprime, h₀, h₉, he] at hg

def weights (i j : Fin 16) : ℤ := if i = j then 0 else 6

end EdgeGap

open EdgeGap

theorem Conjectures.Cuts.Refuteda17cc5caf7ee17cff24531d : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let k : ℕ := 2 ^ (Nat.log 2 (Nat.log 2 n))
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let S := fun p : ℕ => (Finset.univ : Finset (Fin k)).filter
        (fun i => n+6*i.val-p ∈ P)
      let H := P.filter (fun p => (S p).card = 3)
      ∀ b : Fin k → Fin k → ℤ, (∀ i, b i i = 0) → (∀ i j, b i j = b j i) →
        (∀ i, (2:ℤ) ∣ (∑ j, b i j)) → (6:ℤ) ∣ (∑ i, ∑ j, b i j) →
        ∃ c : ℕ → ℤ, ∀ i j, i ≠ j →
          b i j = ∑ p ∈ H, if i ∈ S p ∧ j ∈ S p then c p else 0) := by
  intro h
  have h' := h 65552 (by decide) (by exact ⟨32776, rfl⟩)
  have hk : 2 ^ (Nat.log 2 (Nat.log 2 65552)) = (16 : ℕ) := by decide +kernel
  rw [hk] at h'
  have hd : ∀ i, weights i i = 0 := by simp [weights]
  have hs : ∀ i j, weights i j = weights j i := by
    intro i j
    simp [weights, eq_comm]
  have h6 : ∀ i, (6 : ℤ) ∣ ∑ j, weights i j := by
    intro i
    apply Finset.dvd_sum
    intro j _
    unfold weights
    split <;> simp
  obtain ⟨c, hc⟩ := h' weights hd hs
    (fun i => dvd_trans (by decide : (2 : ℤ) ∣ 6) (h6 i))
    (Finset.dvd_sum fun i _ => h6 i)
  have he := hc 0 9 (by decide)
  have hz : weights 0 9 = 0 := by
    rw [he]
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hp
    exact ite_eq_right (missing p ha hb)
  exact (by decide : weights 0 9 ≠ 0) hz

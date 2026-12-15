import Mathlib

namespace Shift17

def passes (p : ℕ) : Bool :=
  Nat.gcd p (Nat.factorial (min (p-1) 1262)) == 1

def good (d : ℕ) : Bool :=
  passes (d+1) && passes (1591077-d)

def scan (f : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => f (a+j) && scan f a j

def sweep (f : ℕ → Bool) (a len : ℕ) : Bool :=
  scan (fun i => scan f (a+128*i) (min 128 (len-128*i))) 0 (len/128+1)

def next (cap : ℕ) (f : ℕ → Bool) (d : ℕ) : Bool :=
  !good d || sweep (fun m => f (m*d)) 2 (cap/d-1)

def check := next 131071 (next 262143 (next 524287 (fun d => !good d)))

theorem passes_of_prime {p : ℕ} (hp : Nat.Prime p) : passes p = true := by
  apply beq_iff_eq.mpr
  apply Nat.Coprime.gcd_eq_one
  rw [hp.coprime_iff_not_dvd, hp.dvd_factorial]
  have := hp.two_le
  omega

theorem scan_at {f : ℕ → Bool} {a len i : ℕ}
    (h : scan f a len = true) (ha : a ≤ i) (hi : i < a+len) : f i = true := by
  induction len with
  | zero => omega
  | succ j ih =>
    rw [scan, Bool.and_eq_true] at h
    by_cases he : i = a+j
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

theorem sweep_at {f : ℕ → Bool} {a len i : ℕ}
    (h : sweep f a len = true) (ha : a ≤ i) (hi : i < a+len) : f i = true := by
  unfold sweep at h
  have hs := scan_at (i := (i-a)/128) h (by omega) (by omega)
  apply scan_at hs <;> omega

theorem factor {d e : ℕ} (_hd : 0 < d) (hlt : d < e) (hdv : d ∣ e) :
    ∃ m : ℕ, 2 ≤ m ∧ e = m*d := by
  obtain ⟨m, rfl⟩ := hdv
  refine ⟨m, ?_, Nat.mul_comm _ _⟩
  by_contra! h
  have : m = 0 ∨ m = 1 := by omega
  rcases this with rfl | rfl <;> simp at hlt

theorem twice {d e : ℕ} (hd : 0 < d) (hlt : d < e) (hdv : d ∣ e) : 2*d ≤ e := by
  obtain ⟨m, hm, rfl⟩ := factor hd hlt hdv
  exact Nat.mul_le_mul_right _ hm

theorem step {f : ℕ → Bool} {d e cap : ℕ} (h : next cap f d = true)
    (hg : good d = true) (hd : 0 < d) (hlt : d < e) (hdv : d ∣ e)
    (he : e ≤ cap) : f e = true := by
  obtain ⟨m, hm, rfl⟩ := factor hd hlt hdv
  simp only [next, hg, Bool.not_true, Bool.false_or] at h
  have := (Nat.le_div_iff_mul_le hd).mpr he
  exact sweep_at (i := m) h hm (by omega)

def initial (i : ℕ) := check (2*i)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem part0 : sweep initial 2 4096 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem part1 : sweep initial 4098 4096 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem part2 : sweep initial 8194 4096 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem part3 : sweep initial 12290 4096 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem part4 : sweep initial 16386 4096 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem part5 : sweep initial 20482 4096 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem part6 : sweep initial 24578 4096 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem part7 : sweep initial 28674 4094 = true := by decide +kernel

theorem certified (i : ℕ) (a : 2 ≤ i) (b : i < 32768) : check (2*i) = true := by
  by_cases h0 : i < 4098
  · exact sweep_at (i := i) part0 (by omega) h0
  by_cases h1 : i < 8194
  · exact sweep_at (i := i) part1 (by omega) h1
  by_cases h2 : i < 12290
  · exact sweep_at (i := i) part2 (by omega) h2
  by_cases h3 : i < 16386
  · exact sweep_at (i := i) part3 (by omega) h3
  by_cases h4 : i < 20482
  · exact sweep_at (i := i) part4 (by omega) h4
  by_cases h5 : i < 24578
  · exact sweep_at (i := i) part5 (by omega) h5
  by_cases h6 : i < 28674
  · exact sweep_at (i := i) part6 (by omega) h6
  exact sweep_at (i := i) part7 (by omega) b
end Shift17

open Shift17

theorem Conjectures.Cuts.Refute8a4fa74ad9976deb555dcd49 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let P := (Finset.Icc 5 (N/2)).filter (fun p => Nat.Prime p ∧ Nat.Prime (n-p))
        let h := Nat.log 2 k
        ∃ x : ℕ → ℕ, (∀ i : ℕ, i < h → x i ∈ P) ∧
          ∀ i : ℕ, i+1 < h → x i < x (i+1) ∧ (x i - 1) ∣ (x (i+1) - 1)) := by
  intro H
  have hh : Nat.log 2 20 = 4 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  obtain ⟨x, hx, hc⟩ := H 20 (by decide) 1591078 (by decide) (by decide) ⟨795539, by decide⟩
  rw [hh] at hx hc
  have valid (i : ℕ) (hi : i < 4) :
      5 ≤ x i ∧ x i ≤ 524288 ∧ good (x i - 1) = true ∧ x i % 2 = 1 := by
    obtain ⟨hI, hp, hq⟩ := Finset.mem_filter.mp (hx i hi)
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hI
    change x i ≤ 524288 at hr
    refine ⟨hl, hr, ?_, hp.eq_two_or_odd.resolve_left (by omega)⟩
    unfold good
    rw [Nat.sub_add_cancel (by omega : 1 ≤ x i),
        show 1591077 - (x i - 1) = 1591078 - x i by omega]
    rw [passes_of_prime hp, passes_of_prime hq]
    <;> rfl
  obtain ⟨ha, _, ga, pa⟩ := valid 0 (by decide)
  obtain ⟨hb, _, gb, _⟩ := valid 1 (by decide)
  obtain ⟨hc', _, gc, _⟩ := valid 2 (by decide)
  obtain ⟨hd, top, gd, _⟩ := valid 3 (by decide)
  obtain ⟨lab, dab⟩ := hc 0 (by decide)
  obtain ⟨lbc, dbc⟩ := hc 1 (by decide)
  obtain ⟨lcd, dcd⟩ := hc 2 (by decide)
  change x 0 < x 1 at lab
  change x 1 < x 2 at lbc
  change x 2 < x 3 at lcd
  have ab : x 0 - 1 < x 1 - 1 := by omega
  have bc : x 1 - 1 < x 2 - 1 := by omega
  have cd : x 2 - 1 < x 3 - 1 := by omega
  have ba := twice (by omega) ab dab
  have bb := twice (by omega) bc dbc
  have bcc := twice (by omega) cd dcd
  have t : check (x 0 - 1) = true := by
    rw [show x 0 - 1 = 2 * (x 0 / 2) by omega]
    exact certified (x 0 / 2) (by omega) (by omega)
  unfold check at t
  have t1 := step t ga (by omega) ab dab (by omega)
  have t2 := step t1 gb (by omega) bc dbc (by omega)
  have t3 := step t2 gc (by omega) cd dcd (by omega)
  simp [gd] at t3

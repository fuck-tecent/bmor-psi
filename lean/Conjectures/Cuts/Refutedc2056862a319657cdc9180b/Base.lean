import Mathlib

/-
Counterexample and certificate entries by Dev Singh
https://github.com/DevSingh05/oeis-a234360
The modular checking lemmas are adapted from that work under the MIT License.
The original statement is adapted from Formal Conjectures under Apache-2.0.
MIT License

Copyright (c) 2026 Dev Pratap Singh

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace CertificateA234360ConjectureThree
def force (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | t + 1 => f (t + 1)

@[simp] theorem force_eq (f : ℕ → ℕ) (x : ℕ) : force f x = f x := by cases x <;> rfl


def stepK (b m e i acc : ℕ) : ℕ :=
  bif e / 2 ^ i % 2 == 1 then acc * acc % m * b % m else acc * acc % m


def loopK (b m e : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => force (loopK b m e i) (stepK b m e i acc)


def bitsK (e : ℕ) : ℕ → ℕ → ℕ
  | 0, F => F
  | j + 1, F => force (bitsK e j) (bif e / 2 ^ (F + 2 ^ j) == 0 then F else F + 2 ^ j)


def powMod (b e m : ℕ) : ℕ :=
  force (fun F => loopK b m e F (b ^ (e / 2 ^ F) % m)) (bitsK e 24 0 + 1)

theorem stepK_eq (b m e i : ℕ) :
    stepK b m e i (b ^ (e / 2 ^ (i + 1)) % m) = b ^ (e / 2 ^ i) % m := by
  have hE : e / 2 ^ (i + 1) = (e / 2 ^ i) / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  set E := e / 2 ^ (i + 1)
  have hsq : b ^ E % m * (b ^ E % m) ≡ b ^ E * b ^ E [MOD m] :=
    (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
  unfold stepK
  rcases Nat.mod_two_eq_zero_or_one (e / 2 ^ i) with h | h
  · have key : b ^ (e / 2 ^ i) = b ^ E * b ^ E := by
      conv_lhs => rw [show e / 2 ^ i = E + E by omega]
      ring
    simp only [h, show ((0 : ℕ) == 1) = false from rfl, Bool.cond_false]
    rw [key]; exact hsq
  · have key : b ^ (e / 2 ^ i) = b ^ E * b ^ E * b := by
      conv_lhs => rw [show e / 2 ^ i = E + E + 1 by omega]
      ring
    simp only [h, show ((1 : ℕ) == 1) = true from rfl, Bool.cond_true]
    rw [key]; exact ((Nat.mod_modEq _ _).trans hsq).mul_right b

theorem loopK_eq (b m e : ℕ) : ∀ i, loopK b m e i (b ^ (e / 2 ^ i) % m) = b ^ e % m := by
  intro i
  induction i with
  | zero => simp [loopK]
  | succ i ih => rw [loopK, force_eq, stepK_eq, ih]

theorem powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  rw [powMod, force_eq]; exact loopK_eq b m e _




theorem two_pow_pred_mod_of_prime {p : ℕ} (hp : p.Prime) (h2 : 2 < p) : 2 ^ (p - 1) % p = 1 := by
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  have h := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp] at h
  have : 2 ^ (p - 1) % p = 1 % p := h
  rw [this, Nat.mod_eq_of_lt (by omega)]


def certOK (N q : ℕ) : Bool :=
  if q = 0 then decide (2 < N) && (powMod 2 (N - 1) N != 1)
  else decide (1 < q) && decide (q < N) && (N % q == 0)

theorem not_prime_of_certOK {N q : ℕ} (h : certOK N q = true) : ¬ N.Prime := by
  intro hp
  unfold certOK at h
  split_ifs at h with hq
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    exact h.2 (by rw [powMod_eq]; exact two_pow_pred_mod_of_prime hp h.1)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hdvd : q ∣ N := Nat.dvd_of_mod_eq_zero h3
    rcases (Nat.dvd_prime hp).1 hdvd with h | h <;> omega


def checkRange (g : ℕ → ℕ → Bool) (lo m : ℕ) (cert : List ℕ) : Bool :=
  (List.range m).all fun i => g (lo + i) (cert.getD i 0)

theorem checkRange_spec {g : ℕ → ℕ → Bool} {lo m : ℕ} {cert : List ℕ}
    (h : checkRange g lo m cert = true) {k : ℕ} (h1 : lo ≤ k) (h2 : k < lo + m) :
    ∃ q, g k q = true := by
  unfold checkRange at h
  rw [List.all_eq_true] at h
  have := h (k - lo) (List.mem_range.2 (by omega))
  rw [show lo + (k - lo) = k by omega] at this
  exact ⟨_, this⟩



def phiFast : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m =>
    if m ≤ 1 then m else
      let p := m.minFac
      let q := m / p
      (if p ∣ q then p else p - 1) * phiFast fuel q

theorem phiFast_eq (fuel m : ℕ) (h : m < 2 ^ fuel) :
    phiFast fuel m = m.totient := by
  induction fuel generalizing m with
  | zero =>
    have hm : m = 0 := by simpa using h
    simp [hm, phiFast]
  | succ fuel ih =>
    rw [phiFast]
    split_ifs with hs
    · interval_cases m <;> simp
    · let p := m.minFac
      let q := m / p
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hm : p * q = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
      have hq : q < 2 ^ fuel := by
        have hpq : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp.two_le
        rw [pow_succ] at h
        omega
      change (if p ∣ q then p else p - 1) * phiFast fuel q = m.totient
      rw [ih q hq, ← hm]
      split_ifs with hdiv
      · exact (Nat.totient_mul_of_dvd hdiv).symm
      · exact (Nat.totient_mul_of_prime_of_not_dvd hp hdiv).symm


def counterexampleValue (k : ℕ) : ℕ := k * (k+1) ^ phiFast 14 (7588-k) + 1

def Valid (lo hi : ℕ) : Prop :=
  ∀ k : ℕ, lo ≤ k → k < hi → ∃ q, certOK (counterexampleValue k) q = true

theorem valid_of_check (lo len : ℕ) (cert : List ℕ)
    (h : checkRange (fun k q => certOK (counterexampleValue k) q) lo len cert = true) :
    Valid lo (lo+len) := fun _ hl hh => checkRange_spec h hl hh

theorem join {lo mid hi : ℕ} (left : Valid lo mid) (right : Valid mid hi) :
    Valid lo hi := by
  intro k hl hh
  by_cases hm : k < mid
  · exact left k hl hm
  · exact right k (Nat.le_of_not_gt hm) hh
end CertificateA234360ConjectureThree

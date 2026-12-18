import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.OrderOfElement

/-
Statement adapted from Formal Conjectures, OEIS/234360.lean.
Copyright (c) The Formal Conjectures Authors. Apache-2.0.
https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/OEIS/234360.lean

Counterexample 3998, certificates, modular powering and soundness adapted from
Dev Pratap Singh, https://github.com/DevSingh05/oeis-a234360
commit 305f2847340fdd81776485df922438f890485889, Checker.lean and data/certs_c4.txt.
This port computes totients by verified trial division and multiplicativity,
uses the group of units for the Fermat test and joins blocks by interval bisection.
The computation checks the counterexample only, without a minimality claim.

MIT License

Copyright (c) 2026 Dev Pratap Singh

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the 'Software'), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
namespace A234Port

def firstFactor (n fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => n)
    (fun _ recCall k =>
      if n < k * k then n
      else if Nat.mod n k = 0 then k else recCall (k + 1)) fuel

theorem firstFactor_eq (n fuel k : ℕ) (hn : 2 ≤ n)
    (hk : 2 ≤ k) (hkm : k ≤ n.minFac) (hbound : n ≤ k + fuel) :
    firstFactor n fuel k = n.minFac := by
  induction fuel generalizing k with
  | zero =>
    change n = n.minFac
    have := Nat.minFac_le (by omega : 0 < n)
    omega
  | succ fuel ih =>
    change (if n < k * k then n else if Nat.mod n k = 0 then k
      else firstFactor n fuel (k + 1)) = n.minFac
    by_cases h : n < k * k
    · rw [ite_eq_left h]
      by_cases hp : n.Prime
      · exact hp.minFac_eq.symm
      · have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
        rw [sq] at hs
        exact (h.not_ge ((Nat.mul_le_mul hkm hkm).trans hs)).elim
    rw [ite_eq_right h]
    by_cases hd : Nat.mod n k = 0
    · rw [ite_eq_left hd]
      exact le_antisymm hkm (Nat.minFac_le_of_dvd hk (Nat.dvd_iff_mod_eq_zero.mpr hd))
    rw [ite_eq_right hd]
    have hne : k ≠ n.minFac := by
      intro heq
      apply hd
      rw [heq]
      exact Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n)
    exact ih (k + 1) (by omega) (by omega) (by omega)

def phiSteps (fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun n => n)
    (fun _ recCall n =>
      if n < 2 then n else
        let p := firstFactor n n 2
        let m := n / p
        (if Nat.mod m p = 0 then p else p - 1) * recCall m) fuel

theorem phiSteps_eq (fuel n : ℕ) (hf : n ≤ fuel) :
    phiSteps fuel n = n.totient := by
  induction fuel generalizing n with
  | zero =>
    have h : n = 0 := by omega
    rw [h]
    rfl
  | succ fuel ih =>
    change (if n < 2 then n else
        let p := firstFactor n n 2
        let m := n / p
        (if Nat.mod m p = 0 then p else p - 1) * phiSteps fuel m) = n.totient
    by_cases hn : n < 2
    · rw [ite_eq_left hn]
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> rfl
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    rw [ite_eq_right hn, firstFactor_eq n n 2 (by omega) le_rfl hp.two_le (by omega)]
    let p := n.minFac
    let m := n / p
    have hlt : m < n := Nat.div_lt_self (by omega) hp.one_lt
    have hmul : p * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    change (if Nat.mod m p = 0 then p else p - 1) * phiSteps fuel m = n.totient
    rw [ih m (by omega)]
    by_cases hd : Nat.mod m p = 0
    · rw [ite_eq_left hd, ← Nat.totient_mul_of_dvd (Nat.dvd_iff_mod_eq_zero.mpr hd), hmul]
    · rw [ite_eq_right hd, ← Nat.totient_mul_of_prime_of_not_dvd hp
        (mt Nat.dvd_iff_mod_eq_zero.mp hd)]
      exact congrArg Nat.totient hmul

def fastPhi (n : ℕ) : ℕ := phiSteps n n

theorem fastPhi_eq (n : ℕ) : fastPhi n = n.totient := phiSteps_eq n n le_rfl

theorem two_pow_pred_mod_of_prime {p : ℕ} (hp : p.Prime) (h2 : 2 < p) :
    2 ^ (p - 1) % p = 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 h2.ne
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime 2 hc
  have hu : u ^ (p - 1) = 1 := by
    have h : u ^ Fintype.card (ZMod p)ˣ = 1 := pow_card_eq_one
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at h
    exact h
  have hz : (2 ^ (p - 1) : ℕ) ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa only [u, Nat.cast_pow, Nat.cast_one, Units.val_pow_eq_pow_val,
      ZMod.coe_unitOfCoprime, Units.val_one] using congrArg Units.val hu
  exact Eq.trans hz (Nat.mod_eq_of_lt hp.one_lt)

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
  force (fun F => loopK b m e F (b ^ (e / 2 ^ F) % m)) (bitsK e 15 0 + 1)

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

def ok4 (n k q : ℕ) : Bool :=
  let t := fastPhi (n - k)
  if t % 2 = 0 then certOK (k * (k + 1) ^ (t / 2) - 1) q
  else
    let X := k ^ 2 * (k + 1) ^ t
    decide (q ^ 2 < X) && decide (X < (q + 1) ^ 2)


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

theorem ok4_spec {n k q : ℕ} (hφ : fastPhi (n - k) = (n - k).totient) (h : ok4 n k q = true) :
    ¬ ∃ p : ℕ, p.Prime ∧ (p + 1) ^ 2 = k ^ 2 * (k + 1) ^ (n - k).totient := by
  rintro ⟨p, hp, he⟩
  unfold ok4 at h
  simp only at h
  rw [hφ] at h
  generalize (n - k).totient = t at *
  split_ifs at h with ht
  · obtain ⟨m, rfl⟩ : ∃ m, t = 2 * m := ⟨t / 2, by omega⟩
    rw [show 2 * m / 2 = m by omega] at h
    have he' : (p + 1) ^ 2 = (k * (k + 1) ^ m) ^ 2 := by rw [he]; ring
    have hsq : p + 1 = k * (k + 1) ^ m :=
      Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) he'
    have : k * (k + 1) ^ m - 1 = p := by omega
    exact not_prime_of_certOK h (this ▸ hp)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [← he] at h
    have h1 : q < p + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h.1
    have h2 : p + 1 < q + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h.2
    omega

def Covers (lo hi : ℕ) : Prop :=
  ∀ k, lo ≤ k → k < hi → ∃ q, ok4 3998 k q = true

theorem segment (lo len : ℕ) (qs : List ℕ)
    (h : checkRange (ok4 3998) lo len qs = true) : Covers lo (lo + len) :=
  fun _ h₁ h₂ => checkRange_spec h h₁ h₂

theorem combine {a b c : ℕ} (h : Covers a b) (t : Covers b c) : Covers a c := by
  intro k hk hk'
  rcases Nat.lt_or_ge k b with hkb | hkb
  · exact h k hk hkb
  · exact t k hkb hk'

end A234Port

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Fast kernel-optimized certification primitives for A237720 Conjecture 3:
- Call-by-value Nat forcing (forceN) + direct Nat.* ops (zero typeclass overhead)
- Base-4 modular exponentiation (powMod4)
- Wheel trial division primality checker (isPrimeW)
- Single-factor Pocklington primality checker with Bezout witness u (zero gcd loop)
- Zero-loop Fejer-tent step checker with log-hint m (using qNext and X3)
- Small-n greedy interval cover checker for Conjecture 3
-/

namespace A237720C3

/-- Call-by-value forcing combinator for Nat in kernel reduction. -/
def forceN {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)

private lemma forceN_eq {α : Type} (x : ℕ) (k : ℕ → α) : forceN x k = k x := by
  cases x <;> rfl

private lemma nbeq_self (a : ℕ) : Nat.beq a a = true := Nat.beq_eq.mpr rfl

private lemma nbeq_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.beq_eq.mp hc) h

private lemma nblt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b with
  | false => rfl
  | true => exact absurd (Nat.blt_eq.mp hc) h

private lemma nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nadd (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma npow (a b : ℕ) : Nat.pow a b = a ^ b := rfl

/-- Base-4 modular exponentiation using direct Nat.* operations and call-by-value forcing. -/
def powMod4 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, acc, _, mod => Nat.mod acc mod
  | fuel + 1, base, acc, exp, mod =>
    if Nat.beq exp 0 then Nat.mod acc mod
    else
      forceN (Nat.mod (Nat.mul base base) mod) fun b2 =>
      let rem := Nat.mod exp 4
      let acc1 :=
        if Nat.beq rem 0 then acc
        else if Nat.beq rem 1 then Nat.mod (Nat.mul acc base) mod
        else if Nat.beq rem 2 then Nat.mod (Nat.mul acc b2) mod
        else Nat.mod (Nat.mul (Nat.mod (Nat.mul acc base) mod) b2) mod
      forceN acc1 fun acc' =>
      forceN (Nat.mod (Nat.mul b2 b2) mod) fun b4 =>
      forceN (Nat.div exp 4) fun exp' =>
      powMod4 fuel b4 acc' exp' mod

lemma powMod4_eq : ∀ (fuel base acc exp mod : ℕ),
    exp < 4 ^ fuel → powMod4 fuel base acc exp mod = (acc * base ^ exp) % mod
  | 0, base, acc, exp, mod, hexp => by
    have h0 : exp = 0 := by omega
    subst h0
    simp [powMod4, nmod]
  | fuel + 1, base, acc, exp, mod, hexp => by
    unfold powMod4
    by_cases h0 : exp = 0
    · subst h0; simp [nbeq_self, nmod]
    · rw [nbeq_ne h0]
      simp only [Bool.false_eq_true, ↓reduceIte, forceN_eq, nmul, nmod, ndiv]
      have hdiv : exp / 4 < 4 ^ fuel := by
        have : 4 ^ (fuel + 1) = 4 * 4 ^ fuel := by ring
        omega
      set b2 := (base * base) % mod
      set b4 := (b2 * b2) % mod
      have hb4_mod : b4 % mod = base ^ 4 % mod := by
        dsimp [b4, b2]
        rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        congr 1; ring
      have hb4_pow : b4 ^ (exp / 4) % mod = base ^ (4 * (exp / 4)) % mod := by
        rw [Nat.pow_mod, hb4_mod, ← Nat.pow_mod, ← pow_mul]
      have hrem_cases : exp % 4 = 0 ∨ exp % 4 = 1 ∨ exp % 4 = 2 ∨ exp % 4 = 3 := by omega
      rcases hrem_cases with hr | hr | hr | hr
      · rw [hr, nbeq_self]
        simp only [↓reduceIte]
        rw [powMod4_eq fuel b4 acc (exp / 4) mod hdiv]
        have hdecomp : 4 * (exp / 4) = exp := by omega
        rw [Nat.mul_mod, hb4_pow, ← Nat.mul_mod, hdecomp]
      · rw [hr, nbeq_ne (by decide : (1 : ℕ) ≠ 0), nbeq_self]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [powMod4_eq fuel b4 ((acc * base) % mod) (exp / 4) mod hdiv]
        have hdecomp : 4 * (exp / 4) + 1 = exp := by omega
        rw [Nat.mul_mod, Nat.mod_mod, hb4_pow, ← Nat.mul_mod]
        congr 1
        conv_rhs => rw [← hdecomp, pow_succ]
        ring
      · rw [hr, nbeq_ne (by decide : (2 : ℕ) ≠ 0), nbeq_ne (by decide : (2 : ℕ) ≠ 1), nbeq_self]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [powMod4_eq fuel b4 ((acc * b2) % mod) (exp / 4) mod hdiv]
        have hdecomp : 4 * (exp / 4) + 2 = exp := by omega
        have haccb2 : (acc * b2) % mod = (acc * (base * base)) % mod := by
          dsimp [b2]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [Nat.mul_mod, Nat.mod_mod, haccb2, hb4_pow, ← Nat.mul_mod]
        congr 1
        conv_rhs => rw [← hdecomp, pow_add, sq]
        ring
      · rw [hr, nbeq_ne (by decide : (3 : ℕ) ≠ 0), nbeq_ne (by decide : (3 : ℕ) ≠ 1),
            nbeq_ne (by decide : (3 : ℕ) ≠ 2)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [powMod4_eq fuel b4 (((acc * base) % mod * b2) % mod) (exp / 4) mod hdiv]
        have hdecomp : 4 * (exp / 4) + 3 = exp := by omega
        have haccb3 : ((acc * base) % mod * b2) % mod = (acc * base ^ 3) % mod := by
          dsimp [b2]
          rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
          congr 1; ring
        rw [Nat.mul_mod, Nat.mod_mod, haccb3, hb4_pow, ← Nat.mul_mod]
        congr 1
        conv_rhs => rw [← hdecomp, pow_add]
        ring

/-- Direct Nat.* wheel trial division checking 6k-1 and 6k+1 starting at d = 6j+5. -/
def noDivW : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, d =>
    if Nat.blt n (Nat.mul d d) then true
    else if Nat.beq (Nat.mod n d) 0 then false
    else if Nat.beq (Nat.mod n (Nat.add d 2)) 0 then false
    else forceN (Nat.add d 6) fun d' => noDivW fuel n d'

lemma noDivW_sound : ∀ (fuel n d : ℕ),
    d % 6 = 5 → noDivW fuel n d = true →
    ∀ p : ℕ, d ≤ p → p * p ≤ n → (p % 6 = 1 ∨ p % 6 = 5) → ¬ p ∣ n
  | 0, _, _, _, h, _, _, _, _ => by simp [noDivW] at h
  | fuel + 1, n, d, hd6, h, p, hdp, hpsq, hp6 => by
    unfold noDivW at h
    simp only [nmul, nadd, nmod] at h
    by_cases hgt : n < d * d
    · have : d * d ≤ p * p := Nat.mul_le_mul hdp hdp
      omega
    · rw [nblt_false hgt] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hd1 : n % d = 0
      · rw [hd1, nbeq_self] at h
        simp at h
      · rw [nbeq_ne hd1] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hd2 : n % (d + 2) = 0
        · rw [hd2, nbeq_self] at h
          simp at h
        · rw [nbeq_ne hd2] at h
          simp only [Bool.false_eq_true, ↓reduceIte, forceN_eq] at h
          by_cases hpeq : p = d
          · subst hpeq
            intro hdvd
            exact hd1 (Nat.mod_eq_zero_of_dvd hdvd)
          · by_cases hpeq2 : p = d + 2
            · subst hpeq2
              intro hdvd
              exact hd2 (Nat.mod_eq_zero_of_dvd hdvd)
            · exact noDivW_sound fuel n (d + 6) (by omega) h p (by omega) hpsq hp6

def isPrimeW (n : ℕ) : Bool :=
  if Nat.blt n 2 then false
  else if Nat.beq n 2 || Nat.beq n 3 then true
  else if Nat.beq (Nat.mod n 2) 0 || Nat.beq (Nat.mod n 3) 0 then false
  else noDivW 120 n 5

lemma isPrimeW_sound {n : ℕ} (h : isPrimeW n = true) : n.Prime := by
  unfold isPrimeW at h
  simp only [nmod] at h
  by_cases hlt : n < 2
  · rw [Nat.blt_eq.mpr hlt] at h; simp at h
  rw [nblt_false hlt] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h23 : n = 2 ∨ n = 3
  · rcases h23 with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  have h2 : n ≠ 2 := fun e => h23 (Or.inl e)
  have h3 : n ≠ 3 := fun e => h23 (Or.inr e)
  rw [nbeq_ne h2, nbeq_ne h3] at h
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hdiv2 : n % 2 = 0
  · simp only [hdiv2, nbeq_self, Bool.true_or, ↓reduceIte, Bool.false_eq_true] at h
  by_cases hdiv3 : n % 3 = 0
  · simp only [hdiv3, nbeq_self, Bool.or_true, ↓reduceIte, Bool.false_eq_true] at h
  simp only [nbeq_ne hdiv2, nbeq_ne hdiv3, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
  by_contra hnp
  have hn1 : n ≠ 1 := by omega
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  have hpsq : p * p ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa only [sq] using this
  have hp2 : p ≠ 2 := by
    intro e; rw [e] at hpdvd; exact hdiv2 (Nat.mod_eq_zero_of_dvd hpdvd)
  have hp3 : p ≠ 3 := by
    intro e; rw [e] at hpdvd; exact hdiv3 (Nat.mod_eq_zero_of_dvd hpdvd)
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    have hp4 : p ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
    omega
  have hp_mod2 : p % 2 ≠ 0 := by
    intro hm
    exact hp2 (((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero hm)).symm)
  have hp_mod3 : p % 3 ≠ 0 := by
    intro hm
    exact hp3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero hm)).symm)
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  exact noDivW_sound 120 n 5 (by decide) h p hp5 hpsq hp6 hpdvd

/-- Single-factor Pocklington primality criterion with modular-inverse witness u. -/
lemma pocklington_prime {k r a u : ℕ} (hk : 1 ≤ k) (hr : r.Prime)
    (hsq : k * r + 1 < r * r)
    (hpow1 : a ^ (k * r) % (k * r + 1) = 1)
    (hxgt : 1 < a ^ k % (k * r + 1))
    (hinv : (u * (a ^ k % (k * r + 1) - 1)) % (k * r + 1) = 1) :
    (k * r + 1).Prime := by
  set q := k * r + 1 with hq_def
  have hq3 : 3 ≤ q := by have := hr.two_le; nlinarith
  by_contra hnp
  set p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpdvd : p ∣ q := Nat.minFac_dvd q
  have hpsq : p * p ≤ q := by
    have := Nat.minFac_sq_le_self (by omega : 0 < q) hnp
    simpa only [sq] using this
  have hpow_p : a ^ (k * r) % p = 1 := by
    have h1 : a ^ (k * r) % q % p = 1 % p := congrArg (· % p) hpow1
    rw [Nat.mod_mod_of_dvd _ hpdvd, Nat.mod_eq_of_lt hp.one_lt] at h1
    exact h1
  set uz : ZMod p := (a : ZMod p)
  have hukr : uz ^ (k * r) = 1 := by
    have hcast : ((a ^ (k * r) : ℕ) : ZMod p) = ((a ^ (k * r) % p : ℕ) : ZMod p) :=
      (ZMod.natCast_mod (a ^ (k * r)) p).symm
    rw [hpow_p, Nat.cast_one, Nat.cast_pow] at hcast
    exact hcast
  have hu0 : uz ≠ 0 := by
    intro h0
    have hkr_pos : 0 < k * r := Nat.mul_pos (by omega) hr.pos
    rw [h0, zero_pow hkr_pos.ne'] at hukr
    exact zero_ne_one hukr
  have hfermat : uz ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu0
  have huk : uz ^ k ≠ 1 := by
    intro hk1
    set x := a ^ k % q
    have hxp : (x : ZMod p) = (1 : ZMod p) := by
      have hmod : a ^ k % p = x % p := (Nat.mod_mod_of_dvd (a ^ k) hpdvd).symm
      have h1 : ((a ^ k : ℕ) : ZMod p) = ((a ^ k % p : ℕ) : ZMod p) :=
        (ZMod.natCast_mod (a ^ k) p).symm
      have h2 : (x : ZMod p) = ((x % p : ℕ) : ZMod p) := (ZMod.natCast_mod x p).symm
      rw [h2, ← hmod, ← h1, Nat.cast_pow]
      exact hk1
    have hsub : ((x - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one, hxp, sub_self]
    have hpdvd_x1 : p ∣ x - 1 := (ZMod.natCast_eq_zero_iff (x - 1) p).mp hsub
    have h1 : (u * (x - 1)) % q % p = 1 % p := congrArg (· % p) hinv
    rw [Nat.mod_mod_of_dvd _ hpdvd, Nat.mod_eq_of_lt hp.one_lt] at h1
    rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hpdvd_x1 u)] at h1
    exact Nat.zero_ne_one h1
  set d := orderOf uz
  have hd_kr : d ∣ k * r := orderOf_dvd_of_pow_eq_one hukr
  have hd_nk : ¬ d ∣ k := fun hdk => huk (orderOf_dvd_iff_pow_eq_one.mp hdk)
  have hr_dvd_d : r ∣ d := by
    by_contra hnr
    have hcop : Nat.Coprime r d := (hr.coprime_iff_not_dvd).mpr hnr
    exact hd_nk (hcop.symm.dvd_of_dvd_mul_right hd_kr)
  have hd_pm1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hr_le : r ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) (hr_dvd_d.trans hd_pm1)
  have hr_lt_p : r < p := by have := hp.two_le; omega
  have : r * r < p * p := Nat.mul_lt_mul'' hr_lt_p hr_lt_p
  omega

/-- Pure-integer Fejer-tent step predicate for consecutive ladder primes q < qNext (Conjecture 3). -/
def LadderStep (q qNext : ℕ) : Prop :=
  3301 ≤ q ∧ q < qNext ∧
  (qNext + 1) * (qNext + 1) + 4 ≤ 2 * q * q ∧
  let X := qNext * qNext - q * q + 1
  ∃ m : ℕ,
    ((X + 2 * qNext) * 100) ^ 4 ≤ (314 * qNext) ^ 4 * 2 ^ m ∧
    (X + 4 * qNext) * (1041 * m + 5200) ^ 2 < (3000 * (qNext - 81)) ^ 2

/-- Zero-loop direct Nat.* step checker using hint m (Conjecture 3). -/
def stepFast (q qNext m : ℕ) : Bool :=
  if Nat.ble 3301 q && Nat.blt q qNext then
    let qn1 := Nat.add qNext 1
    forceN (Nat.mul q q) fun qsq =>
    forceN (Nat.mul qNext qNext) fun qnsq =>
    forceN (Nat.mul qn1 qn1) fun qn1sq =>
    if Nat.ble (Nat.add qn1sq 4) (Nat.mul (Nat.mul 2 q) q) then
      forceN (Nat.add (Nat.sub qnsq qsq) 1) fun X =>
      forceN (Nat.mul (Nat.add X (Nat.mul 2 qNext)) 100) fun lhs =>
      forceN (Nat.mul 314 qNext) fun rhs =>
      forceN (Nat.mul lhs lhs) fun lhs2 =>
      forceN (Nat.mul rhs rhs) fun rhs2 =>
      if Nat.ble (Nat.mul lhs2 lhs2) (Nat.mul (Nat.mul rhs2 rhs2) (Nat.pow 2 m)) then
        forceN (Nat.add (Nat.mul 1041 m) 5200) fun c1 =>
        forceN (Nat.mul 3000 (Nat.sub qNext 81)) fun c2 =>
        Nat.blt (Nat.mul (Nat.add X (Nat.mul 4 qNext)) (Nat.mul c1 c1)) (Nat.mul c2 c2)
      else false
    else false
  else false

lemma stepFast_sound {q qNext m : ℕ} (h : stepFast q qNext m = true) : LadderStep q qNext := by
  unfold stepFast at h
  simp only [forceN_eq, nmul, nadd, nsub, npow] at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h1
    split at h
    · rename_i h2
      rw [Nat.ble_eq] at h2
      split at h
      · rename_i h3
        rw [Nat.ble_eq] at h3
        rw [Nat.blt_eq] at h
        refine ⟨h1.1, h1.2, h2, m, ?_, ?_⟩
        · have hl : ((qNext * qNext - q * q + 1 + 2 * qNext) * 100) *
              ((qNext * qNext - q * q + 1 + 2 * qNext) * 100) *
              (((qNext * qNext - q * q + 1 + 2 * qNext) * 100) *
              ((qNext * qNext - q * q + 1 + 2 * qNext) * 100)) =
              ((qNext * qNext - q * q + 1 + 2 * qNext) * 100) ^ 4 := by ring
          have hr : 314 * qNext * (314 * qNext) * (314 * qNext * (314 * qNext)) * 2 ^ m =
              (314 * qNext) ^ 4 * 2 ^ m := by ring
          rw [hl, hr] at h3
          exact h3
        · have hc1 : (1041 * m + 5200) * (1041 * m + 5200) = (1041 * m + 5200) ^ 2 := by ring
          have hc2 : 3000 * (qNext - 81) * (3000 * (qNext - 81)) = (3000 * (qNext - 81)) ^ 2 := by ring
          rw [hc1, hc2] at h
          exact h
      · simp at h
    · simp at h
  · simp at h

/-- Check primality of one entry (k, r, a, u, m). -/
def checkPrimeCert (k r a u : ℕ) : Bool :=
  if Nat.beq k 0 then isPrimeW r
  else
    forceN (Nat.add (Nat.mul k r) 1) fun q =>
    if Nat.blt k 1048576 && Nat.blt r 1048576 && Nat.blt q (Nat.mul r r) && isPrimeW r then
      forceN (powMod4 10 (Nat.mod a q) 1 k q) fun x =>
      Nat.blt 1 x && Nat.beq (Nat.mod (Nat.mul u (Nat.sub x 1)) q) 1 &&
      Nat.beq (powMod4 10 x 1 r q) 1
    else false

lemma checkPrimeCert_sound {k r a u : ℕ} (h : checkPrimeCert k r a u = true) :
    (if Nat.beq k 0 then r else k * r + 1).Prime := by
  unfold checkPrimeCert at h
  by_cases hk0 : k = 0
  · subst hk0
    simp only [nbeq_self, ↓reduceIte] at h ⊢
    exact isPrimeW_sound h
  · rw [nbeq_ne hk0] at h ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, forceN_eq, nmul, nadd, nsub, nmod] at h ⊢
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true, Nat.blt_eq] at h1
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
      have hk_lt : k < 1048576 := h1.1.1.1
      have hr_lt : r < 1048576 := h1.1.1.2
      have hsq : k * r + 1 < r * r := h1.1.2
      have hr : r.Prime := isPrimeW_sound h1.2
      set q := k * r + 1
      have hx_eq : powMod4 10 (a % q) 1 k q = a ^ k % q := by
        rw [powMod4_eq 10 (a % q) 1 k q (by omega), one_mul, ← Nat.pow_mod]
      have hx_gt : 1 < a ^ k % q := by rw [← hx_eq]; exact h.1.1
      have hinv : (u * (a ^ k % q - 1)) % q = 1 := by rw [← hx_eq]; exact h.1.2
      have hpowr : a ^ (k * r) % q = 1 := by
        have h2 := h.2
        rw [hx_eq, powMod4_eq 10 (a ^ k % q) 1 r q (by omega), one_mul, ← Nat.pow_mod, ← pow_mul] at h2
        exact h2
      exact pocklington_prime (by omega) hr hsq hpowr hx_gt hinv
    · simp at h

/-- Check a chunk of ladder entries starting at prime qPrev. -/
def checkLadderChunk : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Option ℕ
  | qPrev, [] => some qPrev
  | qPrev, (k, r, a, u, m) :: cs =>
    forceN (if Nat.beq k 0 then r else Nat.add (Nat.mul k r) 1) fun q =>
    if checkPrimeCert k r a u && stepFast qPrev q m then
      checkLadderChunk q cs
    else none

/-- Composable ladder coverage predicate for range (a, b]. -/
def LadderCover (a b : ℕ) : Prop :=
  a ≤ b ∧ a.Prime ∧ b.Prime ∧
  ∀ r : ℕ, a < r → r ≤ b →
    ∃ q qNext : ℕ, q.Prime ∧ qNext.Prime ∧ q < r ∧ r ≤ qNext ∧ LadderStep q qNext

lemma LadderCover.trans {a b c : ℕ} (h1 : LadderCover a b) (h2 : LadderCover b c) :
    LadderCover a c := by
  refine ⟨le_trans h1.1 h2.1, h1.2.1, h2.2.2.1, fun r hr1 hr2 => ?_⟩
  by_cases hrb : r ≤ b
  · exact h1.2.2.2 r hr1 hrb
  · exact h2.2.2.2 r (by omega) hr2

lemma checkLadderChunk_sound : ∀ (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (qPrev qEnd : ℕ),
    qPrev.Prime →
    checkLadderChunk qPrev cs = some qEnd →
    LadderCover qPrev qEnd
  | [], qPrev, qEnd, hpPrev, h => by
    simp [checkLadderChunk] at h
    subst h
    exact ⟨le_refl _, hpPrev, hpPrev, fun r h1 h2 => by omega⟩
  | (k, r, a, u, m) :: cs, qPrev, qEnd, hpPrev, h => by
    unfold checkLadderChunk at h
    simp only [forceN_eq, nmul, nadd] at h
    set q := if Nat.beq k 0 then r else k * r + 1
    cases hc : (checkPrimeCert k r a u && stepFast qPrev q m) with
    | false => rw [hc] at h; simp at h
    | true =>
      rw [hc] at h
      simp only [↓reduceIte] at h
      simp only [Bool.and_eq_true] at hc
      have hq : q.Prime := checkPrimeCert_sound hc.1
      have hstep : LadderStep qPrev q := stepFast_sound hc.2
      have hrest := checkLadderChunk_sound cs q qEnd hq h
      have h1 : LadderCover qPrev q :=
        ⟨le_of_lt hstep.2.1, hpPrev, hq, fun x hx1 hx2 => ⟨qPrev, q, hpPrev, hq, hx1, hx2, hstep⟩⟩
      exact h1.trans hrest

/-- Small-n greedy interval cover checker for Conjecture 3 (direct Nat.*). -/
def checkCoverC3Chunk : ℕ → List (ℕ × ℕ) → Option ℕ
  | cur, [] => some cur
  | cur, (p, q) :: rest =>
    if isPrimeW p && isPrimeW q &&
       Nat.blt p cur &&
       Nat.ble (Nat.mul q q) (Nat.add cur p) &&
       Nat.blt (Nat.add cur p) (Nat.mul (Nat.add q 1) (Nat.add q 1)) then
      forceN (Nat.sub (Nat.mul (Nat.add q 1) (Nat.add q 1)) p) fun nxt =>
      checkCoverC3Chunk nxt rest
    else none

/-- Composable small-n coverage predicate for Conjecture 3 on [a, b). -/
def CoverC3 (a b : ℕ) : Prop :=
  a ≤ b ∧
  ∀ n : ℕ, a ≤ n → n < b →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ q * q ≤ n + p ∧ n + p < (q + 1) * (q + 1)

lemma CoverC3.trans {a b c : ℕ} (h1 : CoverC3 a b) (h2 : CoverC3 b c) : CoverC3 a c := by
  refine ⟨le_trans h1.1 h2.1, fun n hn1 hn2 => ?_⟩
  by_cases hnb : n < b
  · exact h1.2 n hn1 hnb
  · exact h2.2 n (by omega) hn2

lemma CoverC3.weaken {a b b' : ℕ} (h : CoverC3 a b) (hle : b' ≤ b) (hab' : a ≤ b') : CoverC3 a b' :=
  ⟨hab', fun n hn1 hn2 => h.2 n hn1 (lt_of_lt_of_le hn2 hle)⟩

lemma checkCoverC3Chunk_sound : ∀ (ps : List (ℕ × ℕ)) (cur target : ℕ),
    checkCoverC3Chunk cur ps = some target → CoverC3 cur target
  | [], cur, target, h => by
    simp [checkCoverC3Chunk] at h
    subst h
    exact ⟨le_refl _, fun n h1 h2 => by omega⟩
  | (p, q) :: rest, cur, target, h => by
    unfold checkCoverC3Chunk at h
    simp only [nmul, nadd, nsub] at h
    split at h
    · rename_i hc
      simp only [forceN_eq] at h
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
      rcases hc with ⟨⟨⟨⟨hpw, hqw⟩, hplt⟩, hlo⟩, hhi⟩
      have hrest := checkCoverC3Chunk_sound rest ((q + 1) * (q + 1) - p) target h
      have h1 : CoverC3 cur ((q + 1) * (q + 1) - p) :=
        ⟨by omega, fun n hn1 hn2 =>
          ⟨p, q, isPrimeW_sound hpw, isPrimeW_sound hqw, by omega, by omega, by omega⟩⟩
      exact h1.trans hrest
    · simp at h

end A237720C3

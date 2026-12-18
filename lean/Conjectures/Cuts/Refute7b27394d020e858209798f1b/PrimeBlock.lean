import Mathlib

namespace GoldbachBoard

def trialWidth (k : ℕ) : ℕ := 18 * 2 ^ k

def trialBlock (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun s => (((s + 5) * (s + 7)) * ((s + 11) * (s + 13))) * ((s + 17) * (s + 19)))
    (fun i f s => f s * f (s + trialWidth i))
    k

theorem trialBlock_dvd (k s q : ℕ) (hs : 6 ∣ s) (hlo : s + 5 ≤ q)
    (hhi : q ≤ s + trialWidth k + 1) (he : ¬ 2 ∣ q) (ht : ¬ 3 ∣ q) :
    q ∣ trialBlock k s := by
  induction k generalizing s with
  | zero =>
    change q ≤ s + 18 + 1 at hhi
    change q ∣ (((s + 5) * (s + 7)) * ((s + 11) * (s + 13))) * ((s + 17) * (s + 19))
    have h : q = s + 5 ∨ q = s + 7 ∨ q = s + 11 ∨ q = s + 13 ∨ q = s + 17 ∨ q = s + 19 := by
      omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  | succ k ih =>
    change q ∣ trialBlock k s * trialBlock k (s + trialWidth k)
    have hw : 6 ∣ trialWidth k := dvd_mul_of_dvd_left (by decide) _
    have hw' : trialWidth (k + 1) = trialWidth k * 2 := by
      rw [trialWidth, trialWidth, pow_succ, mul_assoc]
    rw [hw'] at hhi
    by_cases h : q ≤ s + trialWidth k + 1
    · exact dvd_mul_of_dvd_left (ih s hs hlo h) _
    · exact dvd_mul_of_dvd_right
        (ih (s + trialWidth k) (dvd_add hs hw) (by omega) (by omega)) _

def trialHeight (B p : ℕ) : ℕ :=
  if p ≤ 331776 then 5 else if B ≤ 131072 then 13 else 14

def primeTest (B p : ℕ) : Bool :=
  let k := trialHeight B p
  decide (2 ≤ p) && decide (p ≤ B * B) &&
    decide (p ≤ trialWidth k * trialWidth k) &&
    (Nat.gcd ((6 * trialBlock k 0) % p) p == 1)

theorem primeTest_sound {B p : ℕ} : primeTest B p = true → p.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rintro ⟨⟨⟨hp, _⟩, hs⟩, hg⟩
  rw [← Nat.gcd_rec] at hg
  have hnone (d : ℕ) (hd : 2 ≤ d) (hdp : d ∣ p) (hdb : d ∣ 6 * trialBlock (trialHeight B p) 0) :
      False := by
    have h := Nat.dvd_gcd hdp hdb
    rw [hg, Nat.dvd_one] at h
    omega
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro q hq hqs hqp
  have hne : ¬ 2 ∣ q := fun h =>
    hnone 2 (by decide) (h.trans hqp) (dvd_mul_of_dvd_left (by decide) _)
  have hnt : ¬ 3 ∣ q := fun h =>
    hnone 3 (by decide) (h.trans hqp) (dvd_mul_of_dvd_left (by decide) _)
  have hh := Nat.sqrt_le_sqrt hs
  rw [Nat.sqrt_eq] at hh
  apply hnone q hq hqp
  exact dvd_mul_of_dvd_right
    (trialBlock_dvd _ 0 q (dvd_zero _) (by omega) (by omega) hne hnt) _

end GoldbachBoard

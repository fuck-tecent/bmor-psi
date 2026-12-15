import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat



namespace Norm503216

-- The wheel, sieve and their correctness proofs are adapted from the team's
-- chat02 Affine66128 proof, Refute2fd7e22374bd7d6ae2c1c2b6.

def wheel (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 =>
    let c := wheel d j
    let shift := d * 2^j
    if shift < 503223 then c ||| (c <<< shift) else c

def sieve : ℕ → ℕ
  | 0 => 0
  | k+1 => sieve k ||| (wheel (k+2) 18 <<< (2*(k+2)))

def flags := sieve 709

theorem wheel_spec (d j x : ℕ) (hd : 2 ≤ d) (hx : x < 503223) :
    (wheel d j).testBit x = true ↔ x < d * 2^j ∧ d ∣ x := by
  induction j generalizing x with
  | zero =>
    rw [wheel, show (1 : ℕ) = 2^0 from rfl, Nat.testBit_two_pow, decide_eq_true_iff,
      Nat.pow_zero, Nat.mul_one]
    constructor
    · rintro rfl
      exact ⟨by omega, dvd_zero _⟩
    · rintro ⟨hl, hv⟩
      by_contra h
      have := Nat.le_of_dvd (by omega : 0 < x) hv
      omega
  | succ j ih =>
    rw [wheel, pow_succ, ← Nat.mul_assoc]

    split
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_iff, ih x hx, ih _ (by omega)]
      by_cases h : d * 2^j ≤ x
      · rw [Nat.dvd_sub_iff_left h (dvd_mul_right d _)]
        constructor
        · rintro (⟨hl, _⟩ | ⟨_, hl, hv⟩)
          · omega
          · exact ⟨by omega, hv⟩
        · exact fun h' => Or.inr ⟨h, by omega, h'.2⟩
      · constructor
        · rintro (⟨hl, hv⟩ | ⟨hl, _⟩)
          · exact ⟨by omega, hv⟩
          · omega
        · exact fun h' => Or.inl ⟨by omega, h'.2⟩
    · rw [ih x hx]
      exact and_congr_left fun _ => by omega

theorem sieve_spec (k x : ℕ) (hx : x < 503223) :
    (sieve k).testBit x = true ↔ ∃ d, 2 ≤ d ∧ d ≤ k + 1 ∧ 2*d ≤ x ∧ d ∣ x := by
  induction k with
  | zero =>
    rw [sieve, Nat.zero_testBit]
    constructor
    · simp
    · rintro ⟨d,h1,h2,_⟩
      omega
  | succ k ih =>
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_iff, wheel_spec _ _ _ (by omega) (by omega)]
    have hbound : x - 2 * (k + 2) < (k + 2) * 2^18 := by omega
    have hmul : k+2 ∣ 2*(k+2) := dvd_mul_left _ _
    constructor
    · rintro (⟨d,h1,h2,h3,h4⟩ | ⟨hl,_,hv⟩)
      · exact ⟨d,h1,by omega,h3,h4⟩
      · exact ⟨k+2, by omega, by omega, hl, (Nat.dvd_sub_iff_left hl hmul).mp hv⟩
    · rintro ⟨d,h1,h2,h3,h4⟩
      by_cases h : d = k+2
      · subst d
        exact Or.inr ⟨h3,hbound,(Nat.dvd_sub_iff_left h3 hmul).mpr h4⟩
      · exact Or.inl ⟨d,h1,by omega,h3,h4⟩

theorem flags_spec (x : ℕ) (h : 2 ≤ x) (hx : x < 503223) :
    flags.testBit x = false ↔ Nat.Prime x := by
  rw [Bool.eq_false_iff, ne_eq, flags, sieve_spec _ x hx]
  constructor
  · intro hn
    by_contra hnp
    have hp : 0 < x := by omega
    have hd := (Nat.minFac_prime (by omega : x ≠ 1)).two_le
    have hs := Nat.minFac_sq_le_self hp hnp
    have hub : x.minFac ≤ 710 := by
      by_contra hh
      have hh' := Nat.pow_le_pow_left (by omega : 711 ≤ x.minFac) 2
      omega
    have h2 := Nat.mul_le_mul_right x.minFac hd
    rw [pow_two] at hs
    exact hn ⟨x.minFac, hd, hub, by omega, Nat.minFac_dvd x⟩
  · rintro hp ⟨d,h1,_,h2,hv⟩
    have := hp.eq_one_or_self_of_dvd d hv
    omega

-- At bit q the reflected sieve tests divisors of 503222-q.
def mirror (d : ℕ) : ℕ :=
  ((wheel d 18) <<< (503222 % d)) % 2^(503223-2*d)

def mirrorFlags : ℕ → ℕ
  | 0 => 0
  | j+1 => mirrorFlags j ||| mirror (j+2)


lemma mirror_prime (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hpn : p < 503222) (k : ℕ) :
    (mirrorFlags k).testBit (503222-p) = false := by
  induction k with
  | zero => simp [mirrorFlags]
  | succ k ih =>
    rw [mirrorFlags,Nat.testBit_or,ih,Bool.false_or]
    apply Bool.eq_false_iff.mpr
    intro h
    rw [mirror, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1,h3,h2⟩ := h
    have hq := ((wheel_spec (k+2) 18 (503222-p-503222 % (k+2))
      (by omega) (by omega)).mp h2).2
    have hd : k+2 ∣ 503222 - 503222 % (k+2) := by
      have hx := Nat.mod_add_div 503222 (k+2)
      exact ⟨503222 / (k+2), by omega⟩
    have hd' := Nat.dvd_sub hd hq
    rw [show 503222-503222 % (k+2)-(503222-p-503222 % (k+2))=p by omega] at hd'
    have hx := (Nat.prime_def_lt.mp hp).2 (k+2) (by omega) hd'
    omega



set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem checked : (flags ||| mirrorFlags 709 ||| 15) % 2^502 = 2^502-1 := by
  decide +kernel

lemma no_pair (v : ℕ) (hl : 3 < v) (hu : v < 502)
    (hv : Nat.Prime v) (hw : Nat.Prime (503222-v)) : False := by
  have hf := (flags_spec v (by omega) (by omega)).mpr hv
  have hg := mirror_prime (503222-v) hw (by omega) (by omega) 709
  rw [show 503222-(503222-v)=v by omega] at hg
  have hx : (15 : ℕ).testBit v = false :=
    Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (show 15 < 2^4 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega : 4 ≤ v)))
  have ht := congrArg (fun z : ℕ => z.testBit v) checked
  rw [Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_or,hf,hg,hx,
      Nat.testBit_two_pow_sub_one,decide_eq_true hu] at ht
  contradiction

end Norm503216

theorem Conjectures.Cuts.Refutead2788e42fd950dc75550c91 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let S := fun (i p : ℕ) => 3 < p ∧ p+3 < n ∧ Nat.Prime p ∧ Nat.Prime (n+6*i-p)
      ∃ u v d : ℕ, 0 < u ∧ 2 ≤ d ∧ d ≤ 23 ∧
        S 0 (u^2+d*v^2) ∧ S 1 v) := by
  intro h
  obtain ⟨u,v,d,_,hd,_,hp,hv⟩ := h 503216 (by decide) ⟨251608,rfl⟩
  have hs : u^2+d*v^2+3 < 503216 := hp.2.1
  have hu : v < 502 := by
    by_contra! hh
    have hsq := Nat.mul_le_mul hd (Nat.pow_le_pow_left hh 2)
    omega
  exact Norm503216.no_pair v hv.1 hu hv.2.2.1 hv.2.2.2

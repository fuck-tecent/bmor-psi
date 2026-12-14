import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCostPeriod

/- TwoCostGain -/
section

/-! Kernel prime credit constants for primes below 360 outside the wheel support. -/
namespace Lin2.Wheel
open Finset

def creditSet : Finset ℕ := (range 360).filter (fun p => p.Prime ∧ 7 < p ∧ p ∉ suppPrimes)

def certPer (p : ℕ) : ℕ :=
  match p with
  | 7 => 3 | 17 => 8 | 23 => 11 | 31 => 5 | 41 => 20 | 43 => 14
  | 47 => 23 | 71 => 35 | 73 => 9 | 79 => 39 | 89 => 11 | 97 => 48
  | 103 => 51 | 109 => 36 | 113 => 28 | 127 => 7 | 137 => 68 | 151 => 15
  | 157 => 52 | 167 => 83 | 191 => 95 | 193 => 96 | 199 => 99 | 223 => 37
  | 229 => 76 | 233 => 29 | 239 => 119 | 241 => 24 | 251 => 50 | 257 => 16
  | 263 => 131 | 271 => 135 | 277 => 92 | 281 => 70 | 283 => 94 | 307 => 102
  | 311 => 155 | 313 => 156 | 331 => 30 | 337 => 21 | 353 => 88 | 359 => 179
  | _ => p - 1

theorem certPer_spec : ∀ p ∈ creditSet, 0 < certPer p ∧ 2^(certPer p) % p = 1 := by
  decide +kernel

private def etaTerm (p : ℕ) : ℕ := 999999999 / (p - 1) ^ 2 + 1

private theorem eta_nat_bound :
    991270000 + (∑ p ∈ creditSet, etaTerm p) + 1396649 ≤ 1000000000 := by
  decide +kernel

private theorem inv_sq_le_etaTerm {p : ℕ} (hp : p ∈ creditSet) :
    (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ (etaTerm p : ℝ) / 1000000000 := by
  have h7 : 7 < p := ((mem_filter.mp hp).2).2.1
  have hd_nat : 0 < (p - 1) ^ 2 := pow_pos (by omega : 0 < p - 1) 2
  have hnat : 1000000000 ≤ (p - 1) ^ 2 * etaTerm p :=
    Nat.succ_le_of_lt (Nat.lt_mul_div_succ 999999999 hd_nat)
  have hreal : ((1000000000 : ℕ) : ℝ) ≤ (((p - 1) ^ 2 * etaTerm p : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  rw [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_one, mul_comm] at hreal
  have hp_real : (7 : ℝ) < (p : ℝ) := by exact_mod_cast h7
  have hd_real : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  rw [div_le_div_iff₀ hd_real (by norm_num : (0 : ℝ) < 1000000000)]
  linarith

theorem eta_le :
    (0.99127:ℝ) ≤ 1 - (∑ p ∈ creditSet, (1:ℝ) / ((p:ℝ)-1)^2) - 1/(2*358) := by
  have hsum : ∑ p ∈ creditSet, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤
      ((∑ p ∈ creditSet, etaTerm p : ℕ) : ℝ) / 1000000000 := by
    calc ∑ p ∈ creditSet, (1 : ℝ) / ((p : ℝ) - 1) ^ 2
        ≤ ∑ p ∈ creditSet, (etaTerm p : ℝ) / 1000000000 :=
          sum_le_sum (fun _ hp => inv_sq_le_etaTerm hp)
      _ = ((∑ p ∈ creditSet, etaTerm p : ℕ) : ℝ) / 1000000000 := by
          rw [← sum_div, Nat.cast_sum]
  have htail : (1 : ℝ) / (2 * 358) ≤ (1396649 : ℝ) / 1000000000 := by
    norm_num
  have htot : ((991270000 + (∑ p ∈ creditSet, etaTerm p) + 1396649 : ℕ) : ℝ) ≤
      ((1000000000 : ℕ) : ℝ) :=
    Nat.cast_le.mpr eta_nat_bound
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at htot
  linarith

private def lagSum (h : ℕ) : ℕ :=
  ∑ j ∈ range 360, lagPrice ((j * h).gcd 360)

private def creditTerm (p : ℕ) : ℕ :=
  lagSum (certPer p) / (certPer p * 360 * (p - 2))

private theorem credit_nat_bound :
    705870000 ≤ lagSum 1 / 360 + ∑ p ∈ creditSet, creditTerm p := by
  decide +kernel

private theorem sum_lag_eq (h : ℕ) :
    (∑ j ∈ range 360, lag ((j * h).gcd 360)) = (lagSum h : ℝ) / 1000000000 := by
  unfold lag lagSum
  rw [← sum_div, Nat.cast_sum]

private theorem base_credit_le :
    ((lagSum 1 / 360 : ℕ) : ℝ) / 1000000000 ≤ (∑ j ∈ range 360, lag (j.gcd 360)) / 360 := by
  have heq : (∑ j ∈ range 360, lag (j.gcd 360)) = (lagSum 1 : ℝ) / 1000000000 := by
    simpa only [mul_one] using sum_lag_eq 1
  rw [heq]
  have hmul : (((lagSum 1 / 360) * 360 : ℕ) : ℝ) ≤ (lagSum 1 : ℝ) :=
    Nat.cast_le.mpr (Nat.div_mul_le_self (lagSum 1) 360)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hmul
  linarith

private theorem creditTerm_le {p : ℕ} (hp : p ∈ creditSet) :
    (creditTerm p : ℝ) / 1000000000 ≤
      (∑ j ∈ range 360, lag ((j * certPer p).gcd 360)) /
        ((certPer p : ℝ) * 360 * ((p : ℝ) - 2)) := by
  have h7 : 7 < p := ((mem_filter.mp hp).2).2.1
  have hper : 0 < certPer p := (certPer_spec p hp).1
  rw [sum_lag_eq (certPer p)]
  let D : ℕ := certPer p * 360 * (p - 2)
  have hD_nat : 0 < D := Nat.mul_pos (Nat.mul_pos hper (by decide)) (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_nat
  have hD_eq : (D : ℝ) = (certPer p : ℝ) * 360 * ((p : ℝ) - 2) := by
    dsimp only [D]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat,
      Nat.cast_ofNat]
  rw [← hD_eq]
  have hmul : ((creditTerm p * D : ℕ) : ℝ) ≤ (lagSum (certPer p) : ℝ) :=
    Nat.cast_le.mpr (Nat.div_mul_le_self (lagSum (certPer p)) D)
  rw [Nat.cast_mul] at hmul
  have hdiv : (creditTerm p : ℝ) ≤ (lagSum (certPer p) : ℝ) / (D : ℝ) :=
    (le_div_iff₀ hD_pos).mpr hmul
  rw [div_right_comm]
  linarith

theorem credit_le :
    (0.70587:ℝ) ≤ (∑ j ∈ range 360, lag (j.gcd 360)) / 360 +
        ∑ p ∈ creditSet, (∑ j ∈ range 360, lag ((j*certPer p).gcd 360)) /
            ((certPer p:ℝ)*360*((p:ℝ)-2)) := by
  have hbase := base_credit_le
  have hsum : ((∑ p ∈ creditSet, creditTerm p : ℕ) : ℝ) / 1000000000 ≤
      ∑ p ∈ creditSet, (∑ j ∈ range 360, lag ((j * certPer p).gcd 360)) /
        ((certPer p : ℝ) * 360 * ((p : ℝ) - 2)) := by
    calc ((∑ p ∈ creditSet, creditTerm p : ℕ) : ℝ) / 1000000000
        = ∑ p ∈ creditSet, (creditTerm p : ℝ) / 1000000000 := by
          rw [Nat.cast_sum, sum_div]
      _ ≤ ∑ p ∈ creditSet, (∑ j ∈ range 360, lag ((j * certPer p).gcd 360)) /
            ((certPer p : ℝ) * 360 * ((p : ℝ) - 2)) :=
          sum_le_sum (fun _ hp => creditTerm_le hp)
  have htot : ((705870000 : ℕ) : ℝ) ≤
      ((lagSum 1 / 360 + ∑ p ∈ creditSet, creditTerm p : ℕ) : ℝ) :=
    Nat.cast_le.mpr credit_nat_bound
  rw [Nat.cast_ofNat, Nat.cast_add] at htot
  linarith

end Lin2.Wheel

end

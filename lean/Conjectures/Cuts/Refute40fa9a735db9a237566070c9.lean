import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

namespace VortexExclusion

private theorem exclude3 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime q) (he : 9 * r + 16 * p = 5 * q) : False := by
  have hd : 7 ∣ q := ⟨5549310 + 3 * p - 2 * q, by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem exclude4 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime q) (he : 32 * r + 45 * p = 7 * q) : False := by
  have hd : 13 ∣ q := ⟨7082880 + 2 * p - 1 * q, by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem exclude5 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime q) (he : 75 * r + 96 * p = 9 * q) : False := by
  have hd : 7 ∣ q := ⟨25691250 + 5 * p - 2 * q, by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem exclude6 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime q) (he : 144 * r + 175 * p = 11 * q) : False := by
  have hd : 31 ∣ q := ⟨113611680 + 17 * p - 6 * q, by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem exclude7 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime r) (he : 245 * r + 288 * p = 13 * q) : False := by
  have hd : 13 ∣ r := ⟨318729600 - (10 * q + 33 * r), by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem exclude8 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime r) (he : 384 * r + 441 * p = 15 * q) : False := by
  have hd : 5 ∣ r := ⟨169192296 - (4 * q + 15 * r), by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem exclude9 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime r) (he : 567 * r + 640 * p = 17 * q) : False := by
  have hd : 17 ∣ r := ⟨379142400 - (7 * q + 30 * r), by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem exclude10 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime q) (he : 800 * r + 891 * p = 19 * q) : False := by
  have hd : 7 ∣ q := ⟨493272000 + 39 * p - 8 * q, by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem exclude11 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime r) (he : 1089 * r + 1200 * p = 21 * q) : False := by
  have hd : 7 ∣ r := ⟨328848000 - (4 * q + 21 * r), by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem exclude12 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime q) (he : 1440 * r + 1573 * p = 23 * q) : False := by
  have hd : 7 ∣ q := ⟨1183852800 + 76 * p - 13 * q, by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem exclude13 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime r) (he : 1859 * r + 2016 * p = 25 * q) : False := by
  have hd : 5 ∣ r := ⟨1740263616 - (15 * q + 94 * r), by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem exclude14 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime r) (he : 2352 * r + 2535 * p = 27 * q) : False := by
  have hd : 3 ∣ r := ⟨405236650 - (3 * q + 20 * r), by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem exclude16 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime r) (he : 3584 * r + 3825 * p = 31 * q) : False := by
  have hd : 31 ∣ r := ⟨3905401500 - (22 * q + 171 * r), by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem exclude17 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime q) (he : 4335 * r + 4608 * p = 33 * q) : False := by
  have hd : 7 ∣ q := ⟨593981700 + 26 * p - 3 * q, by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem exclude18 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime r) (he : 5184 * r + 5491 * p = 35 * q) : False := by
  have hd : 5 ∣ r := ⟨4739973966 - (21 * q + 184 * r), by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem exclude19 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime q) (he : 6137 * r + 6480 * p = 37 * q) : False := by
  have hd : 7 ∣ q := ⟨5045350440 + 196 * p - 21 * q, by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem exclude20 {p r q : ℕ} (hs : p + r = 1438710) (hl : p < r)
    (hp : Nat.Prime r) (he : 7200 * r + 7581 * p = 39 * q) : False := by
  have hd : 13 ∣ r := ⟨1118652360 - (4 * q + 39 * r), by omega⟩
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

private theorem uniquePosition {p r q t : ℕ} (ht : 3 ≤ t) (hu : t < 21)
    (hs : p + r = 1438710) (hl : p < r) (hr : Nat.Prime r) (hq : Nat.Prime q)
    (he : t^2*(t-2)*r + (t^2-1)*(t-1)*p = (2*t-1)*q) : t = 15 := by
  have ht' : t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 := by omega
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (exclude3 hs hl hq he).elim
  · exact (exclude4 hs hl hq he).elim
  · exact (exclude5 hs hl hq he).elim
  · exact (exclude6 hs hl hq he).elim
  · exact (exclude7 hs hl hr he).elim
  · exact (exclude8 hs hl hr he).elim
  · exact (exclude9 hs hl hr he).elim
  · exact (exclude10 hs hl hq he).elim
  · exact (exclude11 hs hl hr he).elim
  · exact (exclude12 hs hl hq he).elim
  · exact (exclude13 hs hl hr he).elim
  · exact (exclude14 hs hl hr he).elim
  · rfl
  · exact (exclude16 hs hl hr he).elim
  · exact (exclude17 hs hl hq he).elim
  · exact (exclude18 hs hl hr he).elim
  · exact (exclude19 hs hl hq he).elim
  · exact (exclude20 hs hl hr he).elim

end VortexExclusion

theorem Conjectures.Cuts.Refute40fa9a735db9a237566070c9 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      2 ≤ ((Finset.Icc 3 k).filter (fun t =>
        ∃ p ∈ P, 2*p<n ∧ n-p ∈ P ∧ ∃ q : ℕ, Nat.Prime q ∧
          t^2*(t-2)*(n-p) + (t^2-1)*(t-1)*p = (2*t-1)*q)).card) := by
  classical
  intro h
  have hcard := h 1438710 (by omega) ⟨719355, by omega⟩
  apply Nat.not_succ_le_self 1
  refine le_trans hcard ?_
  rw [← Finset.card_singleton (15 : ℕ)]
  apply Finset.card_le_card
  intro t ht
  obtain ⟨ht, p, _, hp, hr, q, hq, he⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht, hu⟩ := Finset.mem_Icc.mp ht
  have hk : Nat.log 2 1438710 < 21 := Nat.log_lt_of_lt_pow (by omega) (by
    change 1438710 < 2097152
    omega)
  apply Finset.mem_singleton.mpr
  exact VortexExclusion.uniquePosition ht (lt_of_le_of_lt hu hk)
    (by omega) (by omega) (Finset.mem_filter.mp hr).2.2 hq he

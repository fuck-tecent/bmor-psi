import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052SieveArithPart001
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-
MIT License

Copyright (c) 2026 Sohaib Ali

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

来源 https://github.com/SohaibAli9/math-research
改动：证明分片、导入重定位、冻结声明桥接。
-/
section
namespace Kourovka2052
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem excluded_above_344064 (M : SieveModel) {n : ℕ}
    (hn1 : 344064 < n) (hn2 : n ≤ 442368) (hn6 : n % 6 = 3)
    (hcop : Nat.Coprime n (n - 262144)) (hv : M.Valid n (n - 262144)) : False := by
  set k := n - 262144
  have hodd : Odd n := by rw [Nat.odd_iff]; omega
  have h21 : 5 * n < 21 * k := by omega
  have hnoarr : ∀ p q, ¬ HasArrowArith n k p q := by
    intro p q ⟨hp, hq, hpn, hqn, hne, i, hi, hqi, hdvd, hineq⟩
    have hp_odd : Odd p := odd_of_dvd hpn hodd
    have hq_odd : Odd q := odd_of_dvd hqn hodd
    have hp3 : 3 ≤ p := by have := hp.two_le; rw [Nat.odd_iff] at hp_odd; omega
    have hqi_odd : Odd (q ^ i) := hq_odd.pow
    have hqi3 : 3 ≤ q ^ i := le_trans (by have := hq.two_le; rw [Nat.odd_iff] at hq_odd; omega)
      (Nat.le_self_pow (by omega) q)
    have hqi_ge : 2 * p + 1 ≤ q ^ i := by
      rcases hdvd with ⟨m, hm⟩
      have hm_ne0 : m ≠ 0 := by intro h; subst h; omega
      have hm_even : 2 ∣ m := by
        rw [Nat.odd_iff] at hp_odd hqi_odd
        have hpm : (p * m) % 2 = 0 := by omega
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · exact Nat.dvd_of_mod_eq_zero hm0
        · have : (p * m) % 2 = 1 := by rw [Nat.mul_mod, hp_odd, hm1]
          omega
      have hm2 : 2 ≤ m := by rcases hm_even with ⟨u, rfl⟩; omega
      have hm' : q ^ i = p * m + 1 := by omega
      have hmul2 : 2 * p ≤ p * m := by rw [Nat.mul_comm 2 p]; exact Nat.mul_le_mul_left p hm2
      omega
    have h5 : 5 * p ^ 2 * q ^ i < 21 * (q ^ i + p ^ 2 - 1) := by
      have hmul : 5 * n * (p ^ 2 * q ^ i) < 21 * n * (q ^ i + p ^ 2 - 1) := by
        calc 5 * n * (p ^ 2 * q ^ i) < 21 * k * (p ^ 2 * q ^ i) :=
              Nat.mul_lt_mul_of_pos_right h21 (Nat.mul_pos (Nat.pow_pos hp.pos) (by omega))
          _ = 21 * (k * p ^ 2 * q ^ i) := by ring
          _ ≤ 21 * (n * (q ^ i + p ^ 2 - 1)) := Nat.mul_le_mul_left 21 hineq
          _ = 21 * n * (q ^ i + p ^ 2 - 1) := by ring
      nlinarith only [hmul, hn1]
    by_cases hp_eq3 : p = 3
    · subst hp_eq3; omega
    · have hp5 : 5 ≤ p := by rw [Nat.odd_iff] at hp_odd; omega
      have h5' : 5 * p ^ 2 * q ^ i < 21 * (q ^ i + p ^ 2) := by omega
      have hp2 : 25 ≤ p ^ 2 := by nlinarith only [hp5]
      have hqi11 : 11 ≤ q ^ i := by omega
      nlinarith only [h5', hp2, hqi11]
  set m := n / 3 ^ (n.factorization 3)
  have hm_ne1 : m ≠ 1 := by
    intro hm1
    have hn_pow : n = 3 ^ (n.factorization 3) := by
      have hmul : 3 ^ (n.factorization 3) * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n 3)
      rw [hm1, mul_one] at hmul; exact hmul.symm
    set a := n.factorization 3
    by_cases ha : a ≤ 11
    · have : 3 ^ a ≤ 3 ^ 11 := Nat.pow_le_pow_right (by omega) ha
      omega
    · have : 3 ^ 12 ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hr_prime : m.minFac.Prime := Nat.minFac_prime hm_ne1
  have hr_dvd_m : m.minFac ∣ m := Nat.minFac_dvd m
  have hr_dvd_n : m.minFac ∣ n := dvd_trans hr_dvd_m (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 3))
  have hr_ne3 : m.minFac ≠ 3 := by
    intro h3
    have hcop3 : Nat.Coprime 3 m := Nat.coprime_ordCompl (by decide) (by omega)
    have h3m : 3 ∣ m := h3 ▸ hr_dvd_m
    have : 3 ∣ Nat.gcd 3 m := Nat.dvd_gcd (dvd_refl 3) h3m
    rw [hcop3.gcd_eq_one] at this; omega
  have hr_odd : Odd m.minFac := odd_of_dvd hr_dvd_n hodd
  have hr5 : 5 ≤ m.minFac := by
    have := hr_prime.two_le; rw [Nat.odd_iff] at hr_odd; omega
  have hiso := (M.valid_isolated n k m.minFac hodd hv hcop hr_prime hr_dvd_n
    (hnoarr m.minFac) (fun q => hnoarr q m.minFac)).2
  unfold nonabelianBoundArith at hiso
  have hr3_pos : 0 < m.minFac ^ 3 := Nat.pow_pos hr_prime.pos
  have hmul_le : k * m.minFac ^ 3 ≤ n * (m.minFac * m.minFac + m.minFac - 1) := by
    have := Nat.mul_le_mul_right (m.minFac ^ 3) hiso
    exact le_trans this (Nat.div_mul_le_self _ _)
  have h5r : 5 * m.minFac ^ 3 < 21 * (m.minFac * m.minFac + m.minFac - 1) := by
    have hmul : 5 * n * m.minFac ^ 3 < 21 * n * (m.minFac * m.minFac + m.minFac - 1) := by
      calc 5 * n * m.minFac ^ 3 < 21 * k * m.minFac ^ 3 := Nat.mul_lt_mul_of_pos_right h21 hr3_pos
        _ = 21 * (k * m.minFac ^ 3) := by ring
        _ ≤ 21 * (n * (m.minFac * m.minFac + m.minFac - 1)) := Nat.mul_le_mul_left 21 hmul_le
        _ = 21 * n * (m.minFac * m.minFac + m.minFac - 1) := by ring
    nlinarith only [hmul, hn1]
  have hr3_eq : m.minFac ^ 3 = m.minFac * m.minFac * m.minFac := by ring
  rw [hr3_eq] at h5r
  have hsub : m.minFac * m.minFac + m.minFac - 1 + 1 = m.minFac * m.minFac + m.minFac := by omega
  nlinarith only [h5r, hr5, hsub]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem prime_mod3_1_le_58 :
    ∀ r ≤ 58, r.Prime → 17 ≤ r → (r - 1) % 3 = 0 →
      r = 19 ∨ r = 31 ∨ r = 37 ∨ r = 43 := by
  have h : ∀ r : Fin 59, isPrimeSmall r.val = true → 17 ≤ r.val → (r.val - 1) % 3 = 0 →
      r.val = 19 ∨ r.val = 31 ∨ r.val = 37 ∨ r.val = 43 := by decide +kernel
  intro r hr hpr
  exact h ⟨r, by omega⟩ ((isPrimeSmall_iff (by omega)).mpr hpr)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem prime_odd_ge17_of_not_mem {r : ℕ} (hr : r.Prime) (hodd : Odd r)
    (hnot : r ∉ ([3, 5, 7, 11, 13, 19, 31, 37, 43] : List ℕ)) : 17 ≤ r := by
  have hle16 : ∀ x : Fin 17, isPrimeSmall x.val = true → x.val % 2 = 1 →
      x.val ∈ ([3, 5, 7, 11, 13, 19, 31, 37, 43] : List ℕ) := by decide +kernel
  by_contra hlt
  rw [Nat.odd_iff] at hodd
  exact hnot (hle16 ⟨r, by omega⟩ ((isPrimeSmall_iff (by omega)).mpr hr) hodd)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem smooth_above_300000 (M : SieveModel) {n : ℕ}
    (hn1 : 300000 ≤ n) (hn2 : n ≤ 344064) (hn6 : n % 6 = 3)
    (hcop : Nat.Coprime n (n - 262144)) (hv : M.Valid n (n - 262144)) :
    ∀ r, r.Prime → r ∣ n → r ∈ ([43, 37, 31, 19, 13, 11, 7, 5, 3] : List ℕ) := by
  set k := n - 262144
  have hodd : Odd n := by rw [Nat.odd_iff]; omega
  have hrat : 1183 * n ≤ 9375 * k := by omega
  intro r hr hrn
  by_contra hnot
  have hnot' : r ∉ ([3, 5, 7, 11, 13, 19, 31, 37, 43] : List ℕ) := by
    intro hmem
    apply hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hr_odd : Odd r := odd_of_dvd hrn hodd
  have hr17 : 17 ≤ r := prime_odd_ge17_of_not_mem hr hr_odd hnot'
  have hno_out : ∀ q, ¬ HasArrowArith n k r q := by
    intro q ⟨_, hq, _, hqn, _, i, hi, _, hdvd, hineq⟩
    have hq_odd : Odd q := odd_of_dvd hqn hodd
    have hqi_odd : Odd (q ^ i) := hq_odd.pow
    have hqi3 : 3 ≤ q ^ i := le_trans (by have := hq.two_le; rw [Nat.odd_iff] at hq_odd; omega)
      (Nat.le_self_pow (by omega) q)
    have hqi_ge : 2 * r + 1 ≤ q ^ i := by
      rcases hdvd with ⟨m, hm⟩
      have hm_ne0 : m ≠ 0 := by intro h; subst h; omega
      have hm_even : 2 ∣ m := by
        rw [Nat.odd_iff] at hr_odd hqi_odd
        have hrm : (r * m) % 2 = 0 := by omega
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · exact Nat.dvd_of_mod_eq_zero hm0
        · have : (r * m) % 2 = 1 := by rw [Nat.mul_mod, hr_odd, hm1]
          omega
      have hm2 : 2 ≤ m := by rcases hm_even with ⟨u, rfl⟩; omega
      have hm' : q ^ i = r * m + 1 := by omega
      have hmul2 : 2 * r ≤ r * m := by rw [Nat.mul_comm 2 r]; exact Nat.mul_le_mul_left r hm2
      omega
    have h1183 : 1183 * r ^ 2 * q ^ i ≤ 9375 * (q ^ i + r ^ 2 - 1) := by
      have hmul : 1183 * n * (r ^ 2 * q ^ i) ≤ 9375 * n * (q ^ i + r ^ 2 - 1) := by
        calc 1183 * n * (r ^ 2 * q ^ i) ≤ 9375 * k * (r ^ 2 * q ^ i) :=
              Nat.mul_le_mul_right _ hrat
          _ = 9375 * (k * r ^ 2 * q ^ i) := by ring
          _ ≤ 9375 * (n * (q ^ i + r ^ 2 - 1)) := Nat.mul_le_mul_left 9375 hineq
          _ = 9375 * n * (q ^ i + r ^ 2 - 1) := by ring
      nlinarith only [hmul, hn1]
    have h1183' : 1183 * r ^ 2 * q ^ i ≤ 9375 * (q ^ i + r ^ 2) := by omega
    have hr2 : 289 ≤ r ^ 2 := by nlinarith only [hr17]
    have hqi35 : 35 ≤ q ^ i := by omega
    nlinarith only [h1183', hr2, hqi35]
  have hno_in : ∀ p, ¬ HasArrowArith n k p r := by
    intro p ⟨hp, _, hpn, _, _, i, hi, _, hdvd, hineq⟩
    have hp_odd : Odd p := odd_of_dvd hpn hodd
    have hp3 : 3 ≤ p := by have := hp.two_le; rw [Nat.odd_iff] at hp_odd; omega
    have hri_ge : r ≤ r ^ i := Nat.le_self_pow (by omega) r
    have h1183 : 1183 * p ^ 2 * r ^ i ≤ 9375 * (r ^ i + p ^ 2 - 1) := by
      have hmul : 1183 * n * (p ^ 2 * r ^ i) ≤ 9375 * n * (r ^ i + p ^ 2 - 1) := by
        calc 1183 * n * (p ^ 2 * r ^ i) ≤ 9375 * k * (p ^ 2 * r ^ i) :=
              Nat.mul_le_mul_right _ hrat
          _ = 9375 * (k * p ^ 2 * r ^ i) := by ring
          _ ≤ 9375 * (n * (r ^ i + p ^ 2 - 1)) := Nat.mul_le_mul_left 9375 hineq
          _ = 9375 * n * (r ^ i + p ^ 2 - 1) := by ring
      nlinarith only [hmul, hn1]
    by_cases hp3_eq : p = 3
    · subst hp3_eq
      have hri_le58 : r ^ i ≤ 58 := by omega
      have hi1 : i = 1 := by
        by_contra hne1
        have hr2_le : r ^ 2 ≤ r ^ i := Nat.pow_le_pow_right hr.pos (by omega)
        nlinarith only [hr2_le, hr17, hri_le58]
      subst hi1; simp only [pow_one] at hdvd hri_le58
      have hmod : (r - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hcases := prime_mod3_1_le_58 r hri_le58 hr hr17 hmod
      apply hnot'
      rcases hcases with rfl | rfl | rfl | rfl <;> simp
    · by_cases hp5_eq : p = 5
      · subst hp5_eq; omega
      · have hp7 : 7 ≤ p := by rw [Nat.odd_iff] at hp_odd; omega
        have h1183' : 1183 * p ^ 2 * r ^ i ≤ 9375 * (r ^ i + p ^ 2) := by omega
        have hp2 : 49 ≤ p ^ 2 := by nlinarith only [hp7]
        have hri17 : 17 ≤ r ^ i := by omega
        nlinarith only [h1183', hp2, hri17]
  have hiso := (M.valid_isolated n k r hodd hv hcop hr hrn hno_out hno_in).2
  unfold nonabelianBoundArith at hiso
  have hmul_le : k * r ^ 3 ≤ n * (r * r + r - 1) := by
    have := Nat.mul_le_mul_right (r ^ 3) hiso
    exact le_trans this (Nat.div_mul_le_self _ _)
  have h1183r : 1183 * r ^ 3 ≤ 9375 * (r * r + r - 1) := by
    have hmul : 1183 * n * r ^ 3 ≤ 9375 * n * (r * r + r - 1) := by
      calc 1183 * n * r ^ 3 ≤ 9375 * k * r ^ 3 := Nat.mul_le_mul_right _ hrat
        _ = 9375 * (k * r ^ 3) := by ring
        _ ≤ 9375 * (n * (r * r + r - 1)) := Nat.mul_le_mul_left 9375 hmul_le
        _ = 9375 * n * (r * r + r - 1) := by ring
    nlinarith only [hmul, hn1]
  have hr3_eq : r ^ 3 = r * r * r := by ring
  rw [hr3_eq] at h1183r
  have h1183r' : 1183 * (r * r * r) ≤ 9375 * (r * r + r) := by omega
  nlinarith only [h1183r', hr17]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkSmoothPow (vt : VTree) (goRest : Nat → List (Nat × Nat) → Bool) (p : Nat) :
    Nat → Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, _, _ => false
  | fuel + 1, v, e, fs =>
    if Nat.ble 344065 v then true
    else
      let fs' := if Nat.beq e 0 then fs else (p, e) :: fs
      if goRest v fs' then checkSmoothPow vt goRest p fuel (Nat.mul v p) (Nat.add e 1) fs else false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkAllSmooth (vt : VTree) : List Nat → Nat → List (Nat × Nat) → Bool
  | [], cur, fs =>
    if Nat.ble 300000 cur && Nat.beq (Nat.mod cur 6) 3 then
      checkOrderWithFs vt cur fs
    else true
  | p :: ps, cur, fs =>
    checkSmoothPow vt (checkAllSmooth vt ps) p 14 cur 0 fs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem checkSmoothPow_sound (vt : VTree) (goRest : Nat → List (Nat × Nat) → Bool) (p : Nat)
    (hp : 1 ≤ p) :
    ∀ fuel v e fs j,
      checkSmoothPow vt goRest p fuel v e fs = true →
      j < fuel →
      v * p ^ j ≤ 344064 →
      goRest (v * p ^ j) (if e + j = 0 then fs else (p, e + j) :: fs) = true
  | 0, _, _, _, _, _, hj, _ => by omega
  | fuel + 1, v, e, fs, j, hchk, hj, hle => by
    simp only [checkSmoothPow] at hchk
    have hv_le : v ≤ 344064 := le_trans (Nat.le_mul_of_pos_right v (Nat.pow_pos (by omega))) hle
    have hble_f : Nat.ble 344065 v = false := by
      cases hb : Nat.ble 344065 v
      · rfl
      · have := Nat.le_of_ble_eq_true hb; omega
    rw [hble_f] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hgo : goRest v (if Nat.beq e 0 then fs else (p, e) :: fs) = true := by
      cases hg : goRest v (if Nat.beq e 0 then fs else (p, e) :: fs)
      · rw [hg] at hchk; simp at hchk
      · rfl
    rw [hgo] at hchk; simp only [↓reduceIte] at hchk
    cases j with
    | zero =>
      simpa [Nat.beq_eq] using hgo
    | succ j' =>
      have hmul : v * p ^ (j' + 1) = (v * p) * p ^ j' := by rw [Nat.pow_succ']; ring
      have ih := checkSmoothPow_sound vt goRest p hp fuel (v * p) (e + 1) fs j' hchk (by omega)
        (by rw [← hmul]; exact hle)
      rw [hmul]
      have hadd : e + (j' + 1) = e + 1 + j' := by omega
      rw [hadd]
      exact ih

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem checkAllSmooth_sound (vt : VTree) :
    ∀ (ps : List ℕ) (cur : ℕ) (fs : List (ℕ × ℕ)) (m : ℕ),
      checkAllSmooth vt ps cur fs = true →
      ps.Pairwise (· > ·) →
      (∀ p ∈ ps, p.Prime ∧ 3 ≤ p) →
      (∀ pe ∈ fs, ∀ p ∈ ps, p < pe.1) →
      IsFactorization cur fs →
      1 ≤ cur →
      1 ≤ m →
      cur * m ≤ 344064 →
      300000 ≤ cur * m →
      (cur * m) % 6 = 3 →
      (∀ r, r.Prime → r ∣ m → r ∈ ps) →
      ∃ fs', IsFactorization (cur * m) fs' ∧ checkOrderWithFs vt (cur * m) fs' = true
  | [], cur, fs, m, hchk, _, _, _, hfs, _, hm1, _, hge, h6, hsmooth => by
    have hm_eq : m = 1 := by
      by_contra hne1
      have hmp : m.minFac.Prime := Nat.minFac_prime hne1
      have := hsmooth m.minFac hmp (Nat.minFac_dvd m)
      simp at this
    subst hm_eq
    rw [mul_one] at hge h6 ⊢
    simp only [checkAllSmooth, nat_mod_eq] at hchk
    have h1 : Nat.ble 300000 cur = true := Nat.ble_eq.mpr hge
    have h2 : Nat.beq (cur % 6) 3 = true := by rw [Nat.beq_eq]; exact h6
    simp only [h1, h2, Bool.and_self, ↓reduceIte] at hchk
    exact ⟨fs, hfs, hchk⟩
  | p :: ps, cur, fs, m, hchk, hpairs, hpr, hlt_fs, hfs, hcur1, hm1, hle, hge, h6, hsmooth => by
    simp only [checkAllSmooth] at hchk
    have ⟨hp, hp3⟩ := hpr p (by simp)
    set j := m.factorization p
    set m' := m / p ^ j
    have hm_eq : m = p ^ j * m' := (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
    have hm'_pos : 1 ≤ m' := by
      by_contra h0
      have hm0 : m' = 0 := Nat.eq_zero_of_not_pos (by omega)
      rw [hm0, mul_zero] at hm_eq; omega
    have hle_pj : cur * p ^ j ≤ 344064 := by
      have : cur * p ^ j ≤ cur * m := by
        rw [hm_eq, ← Nat.mul_assoc]
        exact Nat.le_mul_of_pos_right _ hm'_pos
      omega
    have hj_lt : j < 14 := by
      by_contra hjge
      have : 3 ^ 14 ≤ p ^ j := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_left hp3 j)
      have : 3 ^ 14 ≤ cur * p ^ j := le_trans this (Nat.le_mul_of_pos_left _ hcur1)
      omega
    have hgo := checkSmoothPow_sound vt (checkAllSmooth vt ps) p (by omega) 14 cur 0 fs j hchk hj_lt hle_pj
    simp only [Nat.zero_add] at hgo
    have hfs_next : IsFactorization (cur * p ^ j) (if j = 0 then fs else (p, j) :: fs) := by
      by_cases hj0 : j = 0
      · rw [hj0]; simpa using hfs
      · simp only [hj0, ↓reduceIte]
        have hfac_mul : (cur * p ^ j).factorization = cur.factorization + (p ^ j).factorization :=
          Nat.factorization_mul (by omega) (Nat.ne_of_gt (Nat.pow_pos hp.pos))
        have hpc_ndvd : ¬ p ∣ cur := fun hpc => by
          have := hlt_fs (p, cur.factorization p) (hfs.2.1 p hp hpc) p (by simp); omega
        have hfac_p : (cur * p ^ j).factorization p = j := by
          rw [hfac_mul, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpc_ndvd,
            Nat.Prime.factorization_pow hp, Finsupp.single_eq_same, zero_add]
        have hfac_other : ∀ q, q ≠ p → (cur * p ^ j).factorization q = cur.factorization q := by
          intro q hqp
          rw [hfac_mul, Finsupp.add_apply, Nat.Prime.factorization_pow hp,
            Finsupp.single_eq_of_ne hqp, add_zero]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro pe hpe
          simp only [List.mem_cons] at hpe
          rcases hpe with rfl | hpe
          · exact ⟨hp, by omega, hfac_p⟩
          · obtain ⟨hq, hqe, hqf⟩ := hfs.1 pe hpe
            have hlt := hlt_fs pe hpe p (by simp)
            exact ⟨hq, hqe, by rw [hfac_other pe.1 (by omega)]; exact hqf⟩
        · intro q hq hqmul
          by_cases hqp : q = p
          · subst hqp; simp [hfac_p]
          · have hqcur : q ∣ cur := (Nat.Coprime.dvd_of_dvd_mul_right
              ((hq.coprime_iff_not_dvd.mpr fun h => hqp ((hp.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one)).pow_right _) hqmul)
            rw [hfac_other q hqp]
            exact List.mem_cons_of_mem _ (hfs.2.1 q hq hqcur)
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨?_, hfs.2.2.1⟩
          intro q hq
          rw [List.mem_map] at hq
          rcases hq with ⟨pe, hpe, rfl⟩
          exact hlt_fs pe hpe p (by simp)
        · simp only [List.map_cons, List.prod_cons]
          rw [hfs.2.2.2, Nat.mul_comm]
    have hlt_next : ∀ pe ∈ (if j = 0 then fs else (p, j) :: fs), ∀ q ∈ ps, q < pe.1 := by
      intro pe hpe q hq
      have hqp : q < p := (List.pairwise_cons.mp hpairs).1 q hq
      by_cases hj0 : j = 0
      · simp only [hj0, ↓reduceIte] at hpe
        exact lt_trans hqp (hlt_fs pe hpe p (by simp))
      · simp only [hj0, ↓reduceIte, List.mem_cons] at hpe
        rcases hpe with rfl | hpe
        · exact hqp
        · exact lt_trans hqp (hlt_fs pe hpe p (by simp))
    have hsmooth' : ∀ r, r.Prime → r ∣ m' → r ∈ ps := by
      intro r hr hrm'
      have hrm : r ∣ m := dvd_trans hrm' (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m p))
      have hmem := hsmooth r hr hrm
      simp only [List.mem_cons] at hmem
      rcases hmem with hrp | hmem
      · have hpm' : p ∣ m' := hrp ▸ hrm'
        have hcop_pm : Nat.Coprime p m' := Nat.coprime_ordCompl hp (by omega)
        have : p ∣ Nat.gcd p m' := Nat.dvd_gcd (dvd_refl p) hpm'
        rw [hcop_pm.gcd_eq_one] at this; exact absurd (Nat.dvd_one.mp this) hp.ne_one
      · exact hmem
    have hprod_eq : cur * p ^ j * m' = cur * m := by rw [hm_eq, Nat.mul_assoc]
    have ih := checkAllSmooth_sound vt ps (cur * p ^ j) (if j = 0 then fs else (p, j) :: fs) m'
      hgo (List.pairwise_cons.mp hpairs).2 (fun q hq => hpr q (List.mem_cons_of_mem _ hq))
      hlt_next hfs_next (Nat.mul_pos hcur1 (Nat.pow_pos hp.pos)) hm'_pos
      (by rw [hprod_eq]; exact hle) (by rw [hprod_eq]; exact hge) (by rw [hprod_eq]; exact h6) hsmooth'
    rw [hprod_eq] at ih
    exact ih

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem smooth_300k_ok : checkAllSmooth vTable [43, 37, 31, 19, 13, 11, 7, 5, 3] 1 [] = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem excluded_300000_to_344064 (M : SieveModel) {n : ℕ}
    (hn1 : 300000 ≤ n) (hn2 : n ≤ 344064) (hn6 : n % 6 = 3)
    (hcop : Nat.Coprime n (n - 262144)) (hv : M.Valid n (n - 262144)) : False := by
  have hsmooth := smooth_above_300000 M hn1 hn2 hn6 hcop hv
  have hfs1 : IsFactorization 1 [] := ⟨by simp, fun p hp h => absurd (Nat.dvd_one.mp h) hp.ne_one, by simp, by simp⟩
  have hps_pw : ([43, 37, 31, 19, 13, 11, 7, 5, 3] : List ℕ).Pairwise (· > ·) := by decide +kernel
  have hps_pr : ∀ p ∈ ([43, 37, 31, 19, 13, 11, 7, 5, 3] : List ℕ), p.Prime ∧ 3 ≤ p := by decide +kernel
  obtain ⟨fs', hfs', hchk⟩ := checkAllSmooth_sound vTable [43, 37, 31, 19, 13, 11, 7, 5, 3] 1 [] n
    smooth_300k_ok hps_pw hps_pr (by simp) hfs1 (le_refl 1) (by omega)
    (by omega) (by omega) (by simpa using hn6) hsmooth
  rw [one_mul] at hfs' hchk
  have hodd : Odd n := by rw [Nat.odd_iff]; omega
  exact checkOrderWithFs_sound M hodd (by omega) (by omega) hcop hfs' hv hchk

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem sieve_262144 (M : SieveModel) (n : ℕ)
    (hn1 : 262144 < n) (hn2 : n ≤ 442368) (hn6 : n % 6 = 3)
    (hcop : Nat.Coprime n (n - 262144)) (hv : M.Valid n (n - 262144)) :
    n ∈ ([263169, 263655, 264627, 266625, 268119, 269325, 273375, 299475] : List ℕ) := by
  by_cases h1 : n < 300000
  · exact excluded_below_300000 M hn1 h1 hn6 hcop hv
  · by_cases h2 : n ≤ 344064
    · exact False.elim (excluded_300000_to_344064 M (by omega) h2 hn6 hcop hv)
    · exact False.elim (excluded_above_344064 M (by omega) hn2 hn6 hcop hv)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkSingleRows (vt : VTree) (h x k : Nat) (allowed : List (Nat × Nat × Nat)) : Bool :=
  listAll (fun d =>
    let hd := Nat.div h d
    let step := Nat.div (Nat.sub x 1) d
    if Nat.ble (Nat.add (Nat.add h (Nat.mul step hd)) 1) k then true
    else
      match vt.lookup hd with
      | none => false
      | some sc =>
        sc.all fun c =>
          let prod := Nat.mul step c
          if Nat.ble k prod then true
          else
            let w := Nat.sub k prod
            if Nat.ble (Nat.add h 1) w then true
            else if !(inLiftBool vt 10 h d c w) then true
            else listAny (fun t => Nat.beq t.1 d && Nat.beq t.2.1 w && Nat.beq t.2.2 c) allowed)
    (divisorsOdd (Nat.gcd h (Nat.sub x 1)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem checkSingleRows_sound (M : SieveModel) {h x k d w c : ℕ}
    {allowed : List (ℕ × ℕ × ℕ)}
    (hh_odd : Odd h) (hh_le : h ≤ 120408)
    (hd_gcd : d ∣ Nat.gcd h (x - 1))
    (hvc : M.Valid (h / d) c) (hlift : M.ValidLift h d c w)
    (hk_eq : k = w + (x - 1) / d * c)
    (hchk : checkSingleRows vTable h x k allowed = true) :
    (d, w, c) ∈ allowed := by
  have hd_h : d ∣ h := dvd_trans hd_gcd (Nat.gcd_dvd_left h _)
  have hh_pos : 1 ≤ h := pos_of_odd hh_odd
  have hgcd_odd : Odd (Nat.gcd h (x - 1)) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
  have hgcd_pos : 1 ≤ Nat.gcd h (x - 1) := pos_of_odd hgcd_odd
  have hgcd_le : Nat.gcd h (x - 1) ≤ 120408 := le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le
  have hw_pl := M.valid_pos_le h w hh_odd (M.valid_lift_valid h d c w hh_odd hlift)
  have hc_pl := M.valid_pos_le (h / d) c (odd_div_of_dvd hd_h hh_odd) hvc
  simp only [checkSingleRows, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hchk
  have hd_step := listAll_iff.mp hchk d (mem_divisorsOdd hgcd_odd hgcd_pos hgcd_le hd_gcd)
  have hmax : k ≤ h + (x - 1) / d * (h / d) := by
    rw [hk_eq]; exact Nat.add_le_add hw_pl.2.1 (Nat.mul_le_mul_left _ hc_pl.2.1)
  have hmax_f : Nat.ble (h + (x - 1) / d * (h / d) + 1) k = false := by
    cases hb : Nat.ble (h + (x - 1) / d * (h / d) + 1) k
    · rfl
    · have := Nat.le_of_ble_eq_true hb; omega
  rw [hmax_f] at hd_step; simp only [Bool.false_eq_true, ↓reduceIte] at hd_step
  cases hlu : vTable.lookup (h / d) with
  | none => rw [hlu] at hd_step; contradiction
  | some sc =>
    rw [hlu] at hd_step
    have hc_step := NSet.all_true_of_mem hd_step (vTable_sound M (h / d) sc hlu c hvc)
    have hble_p : Nat.ble k ((x - 1) / d * c) = false := by
      cases hb : Nat.ble k ((x - 1) / d * c)
      · rfl
      · have := Nat.le_of_ble_eq_true hb; have := hw_pl.1; omega
    have hw_sub : k - (x - 1) / d * c = w := by omega
    have hble_w : Nat.ble (h + 1) w = false := by
      cases hb : Nat.ble (h + 1) w
      · rfl
      · have := Nat.le_of_ble_eq_true hb; have := hw_pl.2.1; omega
    have hinl : inLiftBool vTable 10 h d c w = true :=
      inLiftBool_sound M vTable 10 hh_odd hh_le hd_h (fun t' _ => vTable_sound M t') hlift
    rw [hble_p] at hc_step; simp only [Bool.false_eq_true, ↓reduceIte] at hc_step
    rw [hw_sub, hble_w, hinl] at hc_step
    simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hc_step
    obtain ⟨t, ht_mem, ht_eq⟩ := listAny_iff.mp hc_step
    rcases t with ⟨d', w', c'⟩
    simp only [Bool.and_eq_true, Nat.beq_eq] at ht_eq
    rcases ht_eq with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ht_mem

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkDoubleRows (vt : VTree) (h x y k : Nat) (symm : Bool)
    (allowed : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  let ds := divisorsOdd (Nat.gcd h (Nat.sub x 1))
  let es := divisorsOdd (Nat.gcd h (Nat.sub y 1))
  listAll (fun d =>
    listAll (fun e =>
      if symm && Nat.ble (Nat.add e 1) d then true
      else
        listAll (fun z =>
          if !(Nat.beq (Nat.mod z d) 0) || !(Nat.beq (Nat.mod z e) 0) then true
          else
            let s1 := Nat.div (Nat.sub x 1) d
            let s2 := Nat.div (Nat.sub y 1) e
            let s3 := Nat.div (Nat.mul (Nat.sub x 1) (Nat.sub y 1)) z
            let hz := Nat.div h z
            let hd := Nat.div h d
            let he := Nat.div h e
            let maxB := Nat.add h (Nat.mul s2 he)
            let maxAB := Nat.add maxB (Nat.mul s1 hd)
            let maxAll := Nat.add maxAB (Nat.mul s3 hz)
            if Nat.ble (Nat.add maxAll 1) k then true
            else
              match vt.lookup hz, vt.lookup hd, vt.lookup he with
              | some sc, some sa, some sb =>
                sc.all fun c =>
                  let t3 := Nat.mul s3 c
                  if Nat.ble k t3 then true
                  else
                    let rem1 := Nat.sub k t3
                    if Nat.ble (Nat.add maxAB 1) rem1 then true
                    else sa.all fun a =>
                      let t1 := Nat.mul s1 a
                      if Nat.ble rem1 t1 then true
                      else
                        let rem2 := Nat.sub rem1 t1
                        if Nat.ble (Nat.add maxB 1) rem2 then true
                        else if !(inLiftBool vt 10 hd (Nat.div z d) c a) then true
                        else sb.all fun b =>
                          let t2 := Nat.mul s2 b
                          if Nat.ble rem2 t2 then true
                          else
                            let w := Nat.sub rem2 t2
                            if Nat.ble (Nat.add h 1) w then true
                            else if !(inLiftBool vt 10 he (Nat.div z e) c b) then true
                            else if !(inLiftBool vt 10 h d a w) then true
                            else if !(inLiftBool vt 10 h e b w) then true
                            else listAny (fun r =>
                              Nat.beq r.1 d && Nat.beq r.2.1 e && Nat.beq r.2.2.1 z &&
                              Nat.beq r.2.2.2.1 w && Nat.beq r.2.2.2.2.1 a &&
                              Nat.beq r.2.2.2.2.2.1 b && Nat.beq r.2.2.2.2.2.2 c) allowed
              | _, _, _ => false) (divisorsOdd (Nat.gcd h (Nat.mul d e)))) es) ds

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem checkDoubleRows_sound (M : SieveModel) {h x y k d e z w a b c : ℕ}
    {symm : Bool} {allowed : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hh_odd : Odd h) (hh_le : h ≤ 120408)
    (hsymm : symm = true → d ≤ e)
    (hd_gcd : d ∣ Nat.gcd h (x - 1)) (he_gcd : e ∣ Nat.gcd h (y - 1))
    (hdz : d ∣ z) (hez : e ∣ z) (hz_gcd : z ∣ Nat.gcd h (d * e))
    (hvc : M.Valid (h / z) c)
    (ha : M.ValidLift (h / d) (z / d) c a) (hb : M.ValidLift (h / e) (z / e) c b)
    (hwa : M.ValidLift h d a w) (hwb : M.ValidLift h e b w)
    (hk_eq : k = w + (x - 1) / d * a + (y - 1) / e * b + (x - 1) * (y - 1) / z * c)
    (hchk : checkDoubleRows vTable h x y k symm allowed = true) :
    (d, e, z, w, a, b, c) ∈ allowed := by
  have hd_h : d ∣ h := dvd_trans hd_gcd (Nat.gcd_dvd_left h _)
  have he_h : e ∣ h := dvd_trans he_gcd (Nat.gcd_dvd_left h _)
  have hz_h : z ∣ h := dvd_trans hz_gcd (Nat.gcd_dvd_left h _)
  have hh_pos : 1 ≤ h := pos_of_odd hh_odd
  have hgx_odd : Odd (Nat.gcd h (x - 1)) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
  have hgy_odd : Odd (Nat.gcd h (y - 1)) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
  have hgz_odd : Odd (Nat.gcd h (d * e)) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
  have hhd_odd : Odd (h / d) := odd_div_of_dvd hd_h hh_odd
  have hhe_odd : Odd (h / e) := odd_div_of_dvd he_h hh_odd
  have hhz_odd : Odd (h / z) := odd_div_of_dvd hz_h hh_odd
  have hw_pl := M.valid_pos_le h w hh_odd (M.valid_lift_valid h d a w hh_odd hwa)
  have ha_pl := M.valid_pos_le (h / d) a hhd_odd (M.valid_lift_valid _ _ _ _ hhd_odd ha)
  have hb_pl := M.valid_pos_le (h / e) b hhe_odd (M.valid_lift_valid _ _ _ _ hhe_odd hb)
  have hc_pl := M.valid_pos_le (h / z) c hhz_odd hvc
  have hd_mem := mem_divisorsOdd hgx_odd (pos_of_odd hgx_odd)
    (le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le) hd_gcd
  have he_mem := mem_divisorsOdd hgy_odd (pos_of_odd hgy_odd)
    (le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le) he_gcd
  have hz_mem := mem_divisorsOdd hgz_odd (pos_of_odd hgz_odd)
    (le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le) hz_gcd
  have hstep1 := listAll_iff.mp (listAll_iff.mp hchk d hd_mem) e he_mem
  have hsymm_f : (symm && Nat.ble (e + 1) d) = false := by
    cases symm
    · rfl
    · simp only [Bool.true_and]
      have hde := hsymm rfl
      cases h : Nat.ble (e + 1) d
      · rfl
      · have := Nat.le_of_ble_eq_true h; omega
  rw [hsymm_f] at hstep1; simp only [Bool.false_eq_true, ↓reduceIte] at hstep1
  have hstep2 := listAll_iff.mp hstep1 z hz_mem
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq] at hstep2
  have hzd0 : Nat.beq (z % d) 0 = true := by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdz
  have hze0 : Nat.beq (z % e) 0 = true := by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hez
  rw [hzd0, hze0] at hstep2; simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hstep2
  set s1 := (x - 1) / d
  set s2 := (y - 1) / e
  set s3 := (x - 1) * (y - 1) / z
  set maxB := h + s2 * (h / e)
  set maxAB := maxB + s1 * (h / d)
  set maxAll := maxAB + s3 * (h / z)
  have hle_B : w + s2 * b ≤ maxB := Nat.add_le_add hw_pl.2.1 (Nat.mul_le_mul_left _ hb_pl.2.1)
  have hle_AB : w + s1 * a + s2 * b ≤ maxAB := by
    have := Nat.mul_le_mul_left s1 ha_pl.2.1; omega
  have hle_All : k ≤ maxAll := by
    have := Nat.mul_le_mul_left s3 hc_pl.2.1; omega
  have hmaxAll_f : Nat.ble (maxAll + 1) k = false := by
    cases h : Nat.ble (maxAll + 1) k
    · rfl
    · have := Nat.le_of_ble_eq_true h; omega
  rw [hmaxAll_f] at hstep2; simp only [Bool.false_eq_true, ↓reduceIte] at hstep2
  cases hlu_z : vTable.lookup (h / z) with
  | none => rw [hlu_z] at hstep2; contradiction
  | some sc =>
    cases hlu_d : vTable.lookup (h / d) with
    | none => rw [hlu_z, hlu_d] at hstep2; contradiction
    | some sa =>
      cases hlu_e : vTable.lookup (h / e) with
      | none => rw [hlu_z, hlu_d, hlu_e] at hstep2; contradiction
      | some sb =>
        rw [hlu_z, hlu_d, hlu_e] at hstep2
        have hstep_c := NSet.all_true_of_mem hstep2 (vTable_sound M (h / z) sc hlu_z c hvc)
        have hrem1 : k - s3 * c = w + s1 * a + s2 * b := by omega
        have hrem2 : w + s1 * a + s2 * b - s1 * a = w + s2 * b := by omega
        have hremw : w + s2 * b - s2 * b = w := by omega
        have h1 : Nat.ble k (s3 * c) = false := by
          cases h' : Nat.ble k (s3 * c)
          · rfl
          · have := Nat.le_of_ble_eq_true h'; have := hw_pl.1; omega
        have h2 : Nat.ble (maxAB + 1) (w + s1 * a + s2 * b) = false := by
          cases h' : Nat.ble (maxAB + 1) (w + s1 * a + s2 * b)
          · rfl
          · have := Nat.le_of_ble_eq_true h'; omega
        rw [h1] at hstep_c; simp only [Bool.false_eq_true, ↓reduceIte] at hstep_c
        rw [hrem1, h2] at hstep_c; simp only [Bool.false_eq_true, ↓reduceIte] at hstep_c
        have hstep_a := NSet.all_true_of_mem hstep_c
          (vTable_sound M (h / d) sa hlu_d a (M.valid_lift_valid _ _ _ _ hhd_odd ha))
        have h3 : Nat.ble (w + s1 * a + s2 * b) (s1 * a) = false := by
          cases h' : Nat.ble (w + s1 * a + s2 * b) (s1 * a)
          · rfl
          · have := Nat.le_of_ble_eq_true h'; have := hw_pl.1; omega
        have h4 : Nat.ble (maxB + 1) (w + s2 * b) = false := by
          cases h' : Nat.ble (maxB + 1) (w + s2 * b)
          · rfl
          · have := Nat.le_of_ble_eq_true h'; omega
        have hin_a : inLiftBool vTable 10 (h / d) (z / d) c a = true :=
          inLiftBool_sound M vTable 10 hhd_odd (le_trans (Nat.div_le_self h d) hh_le)
            (Nat.div_dvd_div hdz hz_h) (fun t' _ => vTable_sound M t') ha
        rw [h3] at hstep_a; simp only [Bool.false_eq_true, ↓reduceIte] at hstep_a
        rw [hrem2, h4, hin_a] at hstep_a
        simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hstep_a
        have hstep_b := NSet.all_true_of_mem hstep_a
          (vTable_sound M (h / e) sb hlu_e b (M.valid_lift_valid _ _ _ _ hhe_odd hb))
        have h5 : Nat.ble (w + s2 * b) (s2 * b) = false := by
          cases h' : Nat.ble (w + s2 * b) (s2 * b)
          · rfl
          · have := Nat.le_of_ble_eq_true h'; have := hw_pl.1; omega
        have h6 : Nat.ble (h + 1) w = false := by
          cases h' : Nat.ble (h + 1) w
          · rfl
          · have := Nat.le_of_ble_eq_true h'; have := hw_pl.2.1; omega
        have hin_b : inLiftBool vTable 10 (h / e) (z / e) c b = true :=
          inLiftBool_sound M vTable 10 hhe_odd (le_trans (Nat.div_le_self h e) hh_le)
            (Nat.div_dvd_div hez hz_h) (fun t' _ => vTable_sound M t') hb
        have hin_wa : inLiftBool vTable 10 h d a w = true :=
          inLiftBool_sound M vTable 10 hh_odd hh_le hd_h (fun t' _ => vTable_sound M t') hwa
        have hin_wb : inLiftBool vTable 10 h e b w = true :=
          inLiftBool_sound M vTable 10 hh_odd hh_le he_h (fun t' _ => vTable_sound M t') hwb
        rw [h5] at hstep_b; simp only [Bool.false_eq_true, ↓reduceIte] at hstep_b
        rw [hremw, h6, hin_b, hin_wa, hin_wb] at hstep_b
        simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hstep_b
        obtain ⟨r, hr_mem, hr_eq⟩ := listAny_iff.mp hstep_b
        rcases r with ⟨d', e', z', w', a', b', c'⟩
        simp only [Bool.and_eq_true, Nat.beq_eq] at hr_eq
        rcases hr_eq with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        exact hr_mem

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem single_263169_false (M : SieveModel) (d w c : ℕ)
    (hd : d ∣ Nat.gcd 729 (361 - 1)) (hc : M.Valid (729 / d) c)
    (hw : M.ValidLift 729 d c w) (hk : 1025 = w + (361 - 1) / d * c) : False := by
  have hchk : checkSingleRows vTable 729 361 1025 [] = true := by decide +kernel
  have hmem := checkSingleRows_sound M (by decide) (by omega) hd hc hw hk hchk
  simp at hmem

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem rows_263169 (M : SieveModel) (d e z w a b c : ℕ)
    (hde : d ≤ e) (hd : d ∣ Nat.gcd 729 (19 - 1)) (he : e ∣ Nat.gcd 729 (19 - 1))
    (hdz : d ∣ z) (hez : e ∣ z) (hz : z ∣ Nat.gcd 729 (d * e))
    (hc : M.Valid (729 / z) c)
    (ha : M.ValidLift (729 / d) (z / d) c a) (hb : M.ValidLift (729 / e) (z / e) c b)
    (hwa : M.ValidLift 729 d a w) (hwb : M.ValidLift 729 e b w)
    (hk : 1025 = w + (19 - 1) / d * a + (19 - 1) / e * b + (19 - 1) * (19 - 1) / z * c) :
    (d, e, z, w, a, b, c) ∈
      ([(3, 9, 9, 73, 51, 17, 17),
        (3, 9, 27, 73, 99, 17, 27),
        (3, 9, 27, 233, 99, 33, 11),
        (3, 9, 27, 41, 83, 81, 27),
        (3, 9, 27, 41, 99, 33, 27),
        (3, 9, 27, 137, 67, 81, 27),
        (3, 9, 27, 137, 83, 33, 27)] : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) := by
  have hchk : checkDoubleRows vTable 729 19 19 1025 true
      [(3, 9, 9, 73, 51, 17, 17),
       (3, 9, 27, 73, 99, 17, 27),
       (3, 9, 27, 233, 99, 33, 11),
       (3, 9, 27, 41, 83, 81, 27),
       (3, 9, 27, 41, 99, 33, 27),
       (3, 9, 27, 137, 67, 81, 27),
       (3, 9, 27, 137, 83, 33, 27)] = true := by decide +kernel
  exact checkDoubleRows_sound M (by decide) (by omega) (fun _ => hde)
    hd he hdz hez hz hc ha hb hwa hwb hk hchk

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem rows_263655 (M : SieveModel) (d e z w a b c : ℕ)
    (hd : d ∣ Nat.gcd 1215 (7 - 1)) (he : e ∣ Nat.gcd 1215 (31 - 1))
    (hdz : d ∣ z) (hez : e ∣ z) (hz : z ∣ Nat.gcd 1215 (d * e))
    (hc : M.Valid (1215 / z) c)
    (ha : M.ValidLift (1215 / d) (z / d) c a) (hb : M.ValidLift (1215 / e) (z / e) c b)
    (hwa : M.ValidLift 1215 d a w) (hwb : M.ValidLift 1215 e b w)
    (hk : 1511 = w + (7 - 1) / d * a + (31 - 1) / e * b + (7 - 1) * (31 - 1) / z * c) :
    (d, e, z, w, a, b, c) = (3, 3, 9, 31, 85, 21, 55) := by
  have hchk : checkDoubleRows vTable 1215 7 31 1511 false
      [(3, 3, 9, 31, 85, 21, 55)] = true := by decide +kernel
  have hmem := checkDoubleRows_sound M (by decide) (by omega) (fun h => Bool.noConfusion h)
    hd he hdz hez hz hc ha hb hwa hwb hk hchk
  simpa using hmem

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem rows_269325 (M : SieveModel) (d e z w a b c : ℕ)
    (hd : d ∣ Nat.gcd 2025 (7 - 1)) (he : e ∣ Nat.gcd 2025 (19 - 1))
    (hdz : d ∣ z) (hez : e ∣ z) (hz : z ∣ Nat.gcd 2025 (d * e))
    (hc : M.Valid (2025 / z) c)
    (ha : M.ValidLift (2025 / d) (z / d) c a) (hb : M.ValidLift (2025 / e) (z / e) c b)
    (hwa : M.ValidLift 2025 d a w) (hwb : M.ValidLift 2025 e b w)
    (hk : 7181 = w + (7 - 1) / d * a + (19 - 1) / e * b + (7 - 1) * (19 - 1) / z * c) :
    (d, e, z, w, a, b, c) = (3, 3, 9, 233, 99, 675, 225) := by
  have hchk : checkDoubleRows vTable 2025 7 19 7181 false
      [(3, 3, 9, 233, 99, 675, 225)] = true := by decide +kernel
  have hmem := checkDoubleRows_sound M (by decide) (by omega) (fun h => Bool.noConfusion h)
    hd he hdz hez hz hc ha hb hwa hwb hk hchk
  simpa using hmem

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem rows_266625 (M : SieveModel) (d w c : ℕ)
    (hd : d ∣ Nat.gcd 3375 (79 - 1)) (hc : M.Valid (3375 / d) c)
    (hw : M.ValidLift 3375 d c w) (hk : 4481 = w + (79 - 1) / d * c) :
    (d, w, c) = (3, 191, 165) := by
  have hchk : checkSingleRows vTable 3375 79 4481 [(3, 191, 165)] = true := by decide +kernel
  have hmem := checkSingleRows_sound M (by decide) (by omega) hd hc hw hk hchk
  simpa using hmem


end Kourovka2052
end

import Mathlib

namespace Quench18286

def primeB (n : ℕ) : Bool :=
  if n ≤ 135 then decide (Nat.Prime n)
  else Nat.gcd n (Nat.factorial 135) == 1

def step (p : ℕ) (s : ℤ × ℤ) : ℤ × ℤ :=
  if primeB p then
    if p == 4127 || p == 9143 then (-s.2, s.1)
    else if primeB (18286 - p) then (s.1 - s.2, s.1)
    else (-s.2, s.1)
  else s

def run (p : ℕ) (s : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => s
  | k+1 => step (p+k) (run p s k)

theorem primeB_iff (n : ℕ) (hn : n ≤ 18286) : primeB n = true ↔ Nat.Prime n := by
  unfold primeB
  split
  · simp
  · rename_i h
    rw [beq_iff_eq]
    change Nat.Coprime n (Nat.factorial 135) ↔ Nat.Prime n
    constructor
    · intro hc
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (n := n) (by omega) hnp
      have hf : n.minFac ≤ 135 := by
        by_contra! hgt
        have ht := Nat.pow_le_pow_left (show 136 ≤ n.minFac by omega) 2
        omega
      have hp := Nat.minFac_prime (n := n) (by omega)
      exact hp.ne_one (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸
        Nat.dvd_gcd (Nat.minFac_dvd n) (hp.dvd_factorial.mpr hf)))
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr (fun hd => h (hp.dvd_factorial.mp hd))

def Q : ℕ := ∏ q ∈ (Finset.Ioo 9143 18286).filter Nat.Prime, q

theorem gcd_iff (p : ℕ) (hp : 3 ≤ p) (hp' : p ≤ 9143) :
    Nat.gcd Q (18286 - p) = 1 ↔ ¬ (p < 9143 ∧ Nat.Prime (18286 - p)) := by
  change Nat.Coprime (∏ q ∈ (Finset.Ioo 9143 18286).filter Nat.Prime, q) (18286 - p) ↔ _
  rw [Nat.coprime_prod_left_iff]
  constructor
  · rintro h ⟨h₁, h₂⟩
    have hm : 18286 - p ∈ (Finset.Ioo 9143 18286).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr (by omega), h₂⟩
    exact h₂.coprime_iff_not_dvd.mp (h _ hm) (dvd_refl _)
  · intro h q hq
    obtain ⟨hm, hprime⟩ := Finset.mem_filter.mp hq
    have hb := Finset.mem_Ioo.mp hm
    apply hprime.coprime_iff_not_dvd.mpr
    intro hd
    have he := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega)
    exact h ⟨by omega, he.symm ▸ hprime⟩

def update (s : ℤ × ℤ) (p : ℕ) : ℤ × ℤ :=
  ((if p = 4127 then (0:ℤ) else if Nat.gcd Q (18286-p) = 1 then 0 else 1)*s.1 - s.2, s.1)

theorem step_eq (p : ℕ) (s : ℤ × ℤ) (hp : 3 ≤ p) (hp' : p ≤ 9143) :
    step p s = if Nat.Prime p then update s p else s := by
  simp only [step, primeB_iff p (by omega), Bool.or_eq_true, beq_iff_eq,
    primeB_iff (18286-p) (by omega), update, gcd_iff p hp hp']
  by_cases h : p = 4127
  · simp [h]
  by_cases h' : p = 9143
  · simp [h']
  simp [h, h', show p < 9143 by omega]
  split_ifs <;> simp_all

theorem run_join (p : ℕ) (s : ℤ × ℤ) (a b : ℕ) :
    run p s (a+b) = run (p+a) (run p s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, run, ih, run.eq_2 (p+a) _ b, Nat.add_assoc]

def sites (p : ℕ) := (Finset.Icc p 9143).filter Nat.Prime

theorem fold_run (l p : ℕ) (s : ℤ × ℤ) (hp : 3 ≤ p) (hl : p+l = 9144) :
    ((sites p).sort (· ≤ ·)).foldl update s = run p s l := by
  induction l generalizing p s with
  | zero =>
    have he : sites p = ∅ := by
      ext q
      simp only [sites, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [he, Finset.sort_empty]
    rfl
  | succ l ih =>
    have hp' : p ≤ 9143 := by omega
    have hrun : run p s (l+1) = run (p+1) (step p s) l := by
      rw [Nat.add_comm l 1, run_join]
      rfl
    rw [hrun, step_eq p s hp hp']
    by_cases h : Nat.Prime p
    · have he : sites p = insert p (sites (p+1)) := by
        ext q
        simp only [sites, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        by_cases hq : q = p
        · subst q
          simp [h, hp']
        · simp only [hq, false_or]
          exact and_congr (and_congr (by omega) Iff.rfl) Iff.rfl
      have hb : ∀ q ∈ sites (p+1), p ≤ q := by
        intro q hq
        exact le_trans (Nat.le_succ p) (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hn : p ∉ sites (p+1) := by
        intro hq
        exact Nat.not_succ_le_self p (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      rw [he, Finset.sort_insert (· ≤ ·) hb hn, List.foldl_cons, ite_eq_left h]
      exact ih _ _ (by omega) (by omega)
    · have he : sites p = sites (p+1) := by
        ext q
        simp only [sites, Finset.mem_filter, Finset.mem_Icc]
        by_cases hq : q = p
        · simp [hq, h]
        exact and_congr (and_congr (by omega) Iff.rfl) Iff.rfl
      rw [he, ite_eq_right h]
      exact ih _ _ (by omega) (by omega)


theorem combine {p a b q : ℕ} {s t u : ℤ × ℤ} (h : run p s a = t)
    (g : run q t b = u) (he : p+a = q) : run p s (a+b) = u := by
  rw [run_join, h, he, g]

def result (s : ℤ × ℤ) := ((sites 3).sort (· ≤ ·)).foldl update s

theorem c1_3 : run 3 (1, 0) 512 = (5, -3) := by decide +kernel
theorem c1_515 : run 515 (5, -3) 512 = (21, 13) := by decide +kernel
theorem c1_1027 : run 1027 (21, 13) 512 = (34, -55) := by decide +kernel
theorem c1_1539 : run 1539 (34, -55) 512 = (-13, 47) := by decide +kernel
theorem c1_2051 : run 2051 (-13, 47) 512 = (55, 34) := by decide +kernel
theorem c1_2563 : run 2563 (55, 34) 512 = (-89, 233) := by decide +kernel
theorem c1_3075 : run 3075 (-89, 233) 512 = (55, 89) := by decide +kernel
theorem c1_3587 : run 3587 (55, 89) 512 = (131, 55) := by decide +kernel
theorem c1_4099 : run 4099 (131, 55) 512 = (469, 1069) := by decide +kernel
theorem c1_4611 : run 4611 (469, 1069) 512 = (600, -469) := by decide +kernel
theorem c1_5123 : run 5123 (600, -469) 512 = (-207, -131) := by decide +kernel
theorem c1_5635 : run 5635 (-207, -131) 512 = (21, 76) := by decide +kernel
theorem c1_6147 : run 6147 (21, 76) 512 = (-131, -55) := by decide +kernel
theorem c1_6659 : run 6659 (-131, -55) 512 = (-97, 118) := by decide +kernel
theorem c1_7171 : run 7171 (-97, 118) 512 = (21, 55) := by decide +kernel
theorem c1_7683 : run 7683 (21, 55) 512 = (13, -21) := by decide +kernel
theorem c1_8195 : run 8195 (13, -21) 512 = (27, 8) := by decide +kernel
theorem c1_8707 : run 8707 (27, 8) 437 = (8, -51) := by decide +kernel
theorem c0_3 : run 3 (0, 1) 512 = (2, -1) := by decide +kernel
theorem c0_515 : run 515 (2, -1) 512 = (8, 5) := by decide +kernel
theorem c0_1027 : run 1027 (8, 5) 512 = (13, -21) := by decide +kernel
theorem c0_1539 : run 1539 (13, -21) 512 = (-5, 18) := by decide +kernel
theorem c0_2051 : run 2051 (-5, 18) 512 = (21, 13) := by decide +kernel
theorem c0_2563 : run 2563 (21, 13) 512 = (-34, 89) := by decide +kernel
theorem c0_3075 : run 3075 (-34, 89) 512 = (21, 34) := by decide +kernel
theorem c0_3587 : run 3587 (21, 34) 512 = (50, 21) := by decide +kernel
theorem c0_4099 : run 4099 (50, 21) 512 = (179, 408) := by decide +kernel
theorem c0_4611 : run 4611 (179, 408) 512 = (229, -179) := by decide +kernel
theorem c0_5123 : run 5123 (229, -179) 512 = (-79, -50) := by decide +kernel
theorem c0_5635 : run 5635 (-79, -50) 512 = (8, 29) := by decide +kernel
theorem c0_6147 : run 6147 (8, 29) 512 = (-50, -21) := by decide +kernel
theorem c0_6659 : run 6659 (-50, -21) 512 = (-37, 45) := by decide +kernel
theorem c0_7171 : run 7171 (-37, 45) 512 = (8, 21) := by decide +kernel
theorem c0_7683 : run 7683 (8, 21) 512 = (5, -8) := by decide +kernel
theorem c0_8195 : run 8195 (5, -8) 512 = (10, 3) := by decide +kernel
theorem c0_8707 : run 8707 (10, 3) 437 = (3, -19) := by decide +kernel

theorem result1 : result (1, 0) = (8, -51) := by
  unfold result
  rw [fold_run 9141 3 _ (by decide) (by decide)]
  have ht := (combine (combine (combine (combine c1_3 c1_515 (by decide)) (combine c1_1027 c1_1539 (by decide)) (by decide)) (combine (combine c1_2051 c1_2563 (by decide)) (combine c1_3075 (combine c1_3587 c1_4099 (by decide)) (by decide)) (by decide)) (by decide)) (combine (combine (combine c1_4611 c1_5123 (by decide)) (combine c1_5635 c1_6147 (by decide)) (by decide)) (combine (combine c1_6659 c1_7171 (by decide)) (combine c1_7683 (combine c1_8195 c1_8707 (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
  exact ht

theorem result0 : result (0, 1) = (3, -19) := by
  unfold result
  rw [fold_run 9141 3 _ (by decide) (by decide)]
  have ht := (combine (combine (combine (combine c0_3 c0_515 (by decide)) (combine c0_1027 c0_1539 (by decide)) (by decide)) (combine (combine c0_2051 c0_2563 (by decide)) (combine c0_3075 (combine c0_3587 c0_4099 (by decide)) (by decide)) (by decide)) (by decide)) (combine (combine (combine c0_4611 c0_5123 (by decide)) (combine c0_5635 c0_6147 (by decide)) (by decide)) (combine (combine c0_6659 c0_7171 (by decide)) (combine c0_7683 (combine c0_8195 c0_8707 (by decide)) (by decide)) (by decide)) (by decide)) (by decide))
  exact ht



def bound (k : ℕ) (s t : ℤ × ℤ) : Prop :=
  (2:ℤ)^k < s.1^2+s.2^2+t.1^2+t.2^2

def inputs (n m : ℕ) (r : ℕ) (s : ℤ × ℤ) :=
  let L := ((Finset.Icc 3 m).filter Nat.Prime).sort (· ≤ ·)
  let q := ∏ p ∈ (Finset.Ioo m n).filter Nat.Prime, p
  let V := fun p : ℕ => if Nat.gcd q (n-p) = 1 then (0:ℤ) else 1
  L.foldl (fun (u : ℤ × ℤ) p => ((if p = r then (0:ℤ) else V p)*u.1 - u.2, u.1)) s

theorem bad : ¬ bound (Nat.log 2 18286) (result (1,0)) (result (0,1)) := by
  have hk : Nat.log 2 18286 = 14 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  rw [hk, result1, result0]
  unfold bound
  decide


end Quench18286

open Quench18286

theorem Conjectures.Cuts.Refute1053d4592c830912da473d1e : ¬ (by
  classical
  exact
    ∀ n : ℕ, 16384 ≤ n → Even n →
      let k := Nat.log 2 n
      let L := ((Finset.Icc 3 (n/2)).filter Nat.Prime).sort (· ≤ ·)
      let Q := ∏ q ∈ (Finset.Ioo (n/2) n).filter Nat.Prime, q
      let V := fun p : ℕ => if Nat.gcd Q (n-p) = 1 then (0:ℤ) else 1
      ∀ r : ℕ,
        let R := fun (x y : ℤ) =>
          L.foldl (fun (u : ℤ × ℤ) p => ((if p = r then (0:ℤ) else V p)*u.1 - u.2, u.1)) (x,y)
        let s := R 1 0
        let t := R 0 1
        (2:ℤ)^k < s.1^2+s.2^2+t.1^2+t.2^2) := by
  intro h
  have hn : Even (18286 : ℕ) := ⟨9143, rfl⟩
  have hc : ∀ n : ℕ, 16384 ≤ n → Even n → ∀ r : ℕ,
      bound (Nat.log 2 n) (inputs n (n/2) r (1,0)) (inputs n (n/2) r (0,1)) := h
  have he := hc 18286 (by decide) hn 4127
  rw [show (18286:ℕ)/2 = 9143 by decide] at he
  exact bad he

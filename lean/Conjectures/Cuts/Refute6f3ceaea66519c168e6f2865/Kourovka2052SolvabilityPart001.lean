import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052SolvabilityPart000
import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052Spec
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.IsSubnormal
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Push
import Mathlib.Tactic.Group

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
def oddPrimesLe217 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def extractPow (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, t => (0, t)
  | fuel + 1, t =>
    if Nat.beq (Nat.mod t p) 0 then
      let res := extractPow p fuel (Nat.div t p)
      (Nat.add res.1 1, res.2)
    else (0, t)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def factorOver : List ℕ → ℕ → List (ℕ × ℕ) × ℕ
  | [], t => ([], t)
  | p :: ps, t =>
    if Nat.beq (Nat.mod t p) 0 then
      let res := extractPow p 12 t
      let rest := factorOver ps res.2
      ((p, res.1) :: rest.1, rest.2)
    else
      factorOver ps t

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def fastGcd : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | fuel + 1, a, b =>
    if Nat.beq b 0 then a else fastGcd fuel b (Nat.mod a b)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def anyPow (p : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | rem + 1, d => f d || anyPow p f rem (Nat.mul d p)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def anyDivSkip (skipP q p h aut : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], d =>
    Nat.ble q d && Nat.beq (Nat.mod d p) 1 && Nat.blt 1 (fastGcd 30 (Nat.div h d) aut)
  | (p2, e2) :: rest, d =>
    if Nat.beq p2 skipP then anyDivSkip skipP q p h aut rest d
    else anyPow p2 (anyDivSkip skipP q p h aut rest) (Nat.add e2 1) d

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkSylowOne (r q p a : ℕ) (fr : List (ℕ × ℕ)) : Bool :=
  if Nat.blt 2 a then true
  else
    let pa := if Nat.beq a 1 then p else Nat.mul p p
    let h := Nat.div r pa
    if Nat.blt h q then false
    else
      let aut := if Nat.beq a 1 then Nat.sub p 1 else Nat.mul (Nat.sub p 1) (Nat.sub (Nat.mul p p) 1)
      anyDivSkip p q p h aut fr 1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def allSylow (r q : ℕ) (fr : List (ℕ × ℕ)) : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, a) :: rest => checkSylowOne r q p a fr && allSylow r q fr rest

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def isTargetPair (r m : ℕ) : Bool :=
  (Nat.beq r 4725 && Nat.beq m 57) ||
  (Nat.beq r 4725 && Nat.beq m 59) ||
  (Nat.beq r 7371 && Nat.beq m 37) ||
  (Nat.beq r 7425 && Nat.beq m 37) ||
  (Nat.beq r 14175 && Nat.beq m 19)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def allPow (p : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, idx, rcur => f idx rcur && allPow p f rem (Nat.add idx 1) (Nat.mul rcur p)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkDivsBelow (n q qidx c : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | [], r, cnt, fr =>
    if Nat.blt cnt 3 then true
    else if Nat.blt (Nat.mul n (Nat.sub (Nat.add r c) 1)) (Nat.mul (Nat.mul (Nat.sub n 262144) r) c) then true
    else if checkSylowOne r q q qidx fr && allSylow r q fr fr then isTargetPair r (Nat.div n r)
    else true
  | (p, e) :: rest, r, cnt, fr =>
    checkDivsBelow n q qidx c rest r cnt fr &&
      allPow p (fun idx rcur => checkDivsBelow n q qidx c rest rcur (Nat.add cnt 1) ((p, idx) :: fr))
        e 1 (Nat.mul r p)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkNQ (q : ℕ) (psBelow : List ℕ) (n : ℕ) : Bool :=
  let resQ := extractPow q 12 n
  let resBelow := factorOver psBelow resQ.2
  match resBelow.1 with
  | [] => true
  | [_] => true
  | fsBelow =>
    let c := if Nat.ble 15 q then q else 15
    allPow q (fun idx qpw => checkDivsBelow n q idx c fsBelow qpw 1 [(q, idx)]) resQ.1 1 q

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkStep (q : ℕ) (psBelow : List ℕ) (step : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | _, n, 1 => checkNQ q psBelow n
  | 0, _, _ => false
  | fuel + 1, n, k =>
    let half := Nat.div k 2
    checkStep q psBelow step fuel n half &&
      checkStep q psBelow step fuel (Nat.add n (Nat.mul step half)) (Nat.sub k half)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def nMaxForQ (q : ℕ) : ℕ :=
  if Nat.ble q 13 then 283764 else Nat.div (Nat.mul (Nat.mul 15 q) 262144) (Nat.sub (Nat.mul 15 q) 16)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def startForQ (q : ℕ) : ℕ :=
  let step := Nat.mul 6 q
  let base := Nat.mul 3 q
  Nat.add base (Nat.mul (Nat.add (Nat.div (Nat.sub 262144 base) step) 1) step)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def countForQ (q : ℕ) : ℕ :=
  let s := startForQ q
  let m := nMaxForQ q
  if Nat.ble s m then Nat.add (Nat.div (Nat.sub m s) (Nat.mul 6 q)) 1 else 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkAllQ : List ℕ → List ℕ → Bool
  | [], _ => true
  | q :: rest, psBelow =>
    let ok := if Nat.blt q 7 then true
              else checkStep q psBelow (Nat.mul 6 q) 10 (startForQ q) (countForQ q)
    ok && checkAllQ rest (q :: psBelow)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem checkAllQ_ok : checkAllQ oddPrimesLe217 [] = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def prodFac : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodFac rest

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma prodFac_pos : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, x.1.Prime) → 0 < prodFac l
  | [], _ => by simp [prodFac]
  | y :: ys, h => by
    simp only [prodFac]
    exact Nat.mul_pos (pow_pos (h y (by simp)).pos _) (prodFac_pos ys fun z hz => h z (by simp [hz]))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma coprime_prodFac (p : ℕ) (hp : p.Prime) :
    ∀ l : List (ℕ × ℕ), (∀ x ∈ l, x.1.Prime) → p ∉ l.map Prod.fst → Nat.Coprime p (prodFac l)
  | [], _, _ => by simp [prodFac]
  | y :: ys, hpr, hnmem => by
    simp only [prodFac]
    have hy_ne : p ≠ y.1 := fun h => hnmem (by simp [h])
    have hnmem' : p ∉ ys.map Prod.fst := fun h => hnmem (by simp [h])
    exact ((Nat.coprime_primes hp (hpr y (by simp))).mpr hy_ne).pow_right y.2
      |>.mul_right (coprime_prodFac p hp ys (fun z hz => hpr z (by simp [hz])) hnmem')

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma solv_nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma solv_nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma solv_nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma solv_nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma solv_nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma nat_beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  simpa using Nat.beq_eq.mpr h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.beq_eq.mp hb) h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma nat_ble_true {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true :=
  Nat.ble_eq.mpr h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma nat_ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.ble_eq.mp hb) (Nat.not_le.mpr h)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma nat_blt_true {a b : ℕ} (h : a < b) : Nat.blt a b = true :=
  Nat.blt_eq.mpr h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma nat_blt_false {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (Nat.blt_eq.mp hb) (Nat.not_lt.mpr h)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma oddPrimesLe217_mem_prime : ∀ p ∈ oddPrimesLe217, p.Prime := by
  intro p hp
  simp only [oddPrimesLe217, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma mem_oddPrimesLe217_of_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hle : p ≤ 217) :
    p ∈ oddPrimesLe217 := by
  have hcheck : (List.range 218).all (fun k =>
      if Nat.blt k 3 then true
      else if Nat.beq (Nat.mod k 2) 0 then true
      else if oddPrimesLe217.contains k then true
      else (List.range 15).any (fun d => Nat.ble 2 d && Nat.blt d k && Nat.beq (Nat.mod k d) 0)) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hcheck p (List.mem_range.mpr (by omega))
  have hp_odd : p % 2 ≠ 0 := by
    intro h2
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  simp only [solv_nat_mod_eq] at hmem
  rw [nat_blt_false (by have := hp.two_le; omega : 3 ≤ p), nat_beq_false hp_odd] at hmem
  simp only [Bool.false_eq_true, ↓reduceIte] at hmem
  cases hc : oddPrimesLe217.contains p
  · rw [hc] at hmem
    simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true] at hmem
    obtain ⟨d, _, ⟨hd2, hdk⟩, hmod⟩ := hmem
    have hd2' : 2 ≤ d := Nat.ble_eq.mp hd2
    have hdk' : d < p := Nat.blt_eq.mp hdk
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hmod)
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hs <;> omega
  · exact List.contains_iff_mem.mp hc

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma oddPrimesLe217_pairwise_lt : oddPrimesLe217.Pairwise (· < ·) := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma gcd_dvd_fastGcd : ∀ fuel a b, Nat.gcd a b ∣ fastGcd fuel a b
  | 0, a, b => Nat.gcd_dvd_left a b
  | fuel + 1, a, b => by
    simp only [fastGcd]
    by_cases hb : b = 0
    · simp [hb]
    · rw [nat_beq_false hb]; simp only [Bool.false_eq_true, ↓reduceIte, solv_nat_mod_eq]
      rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
      exact gcd_dvd_fastGcd fuel b (a % b)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma fastGcd_pos : ∀ fuel a b, 0 < a → 0 < fastGcd fuel a b
  | 0, a, _, ha => ha
  | fuel + 1, a, b, ha => by
    simp only [fastGcd]
    by_cases hb : b = 0
    · simp [hb, ha]
    · rw [nat_beq_false hb]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact fastGcd_pos fuel b (a % b) (Nat.pos_of_ne_zero hb)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma lt_fastGcd_of_lt_gcd {fuel a b : ℕ} (ha : 0 < a) (hg : 1 < Nat.gcd a b) :
    1 < fastGcd fuel a b :=
  lt_of_lt_of_le hg (Nat.le_of_dvd (fastGcd_pos fuel a b ha) (gcd_dvd_fastGcd fuel a b))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma extractPow_spec (p : ℕ) (hp : 1 < p) :
    ∀ fuel t, 0 < t → t < p ^ fuel →
      let res := extractPow p fuel t
      t = p ^ res.1 * res.2 ∧ ¬ (p ∣ res.2) ∧ 0 < res.2 ∧ res.2 ≤ t
  | 0, t, ht0, ht => by simp only [pow_zero] at ht; omega
  | fuel + 1, t, ht0, ht => by
    simp only [extractPow, solv_nat_mod_eq, solv_nat_div_eq, solv_nat_add_eq]
    by_cases hdiv : t % p = 0
    · rw [nat_beq_true hdiv]; simp only [↓reduceIte]
      have htp_pos : 0 < t / p := Nat.div_pos (Nat.le_of_dvd ht0 (Nat.dvd_of_mod_eq_zero hdiv)) (by omega)
      have htp : t / p < p ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        simpa [pow_succ] using ht
      obtain ⟨h1, h2, h3, h4⟩ := extractPow_spec p hp fuel (t / p) htp_pos htp
      refine ⟨?_, h2, h3, le_trans h4 (Nat.div_le_self t p)⟩
      have hmul : t = p * (t / p) := by have := Nat.div_add_mod t p; omega
      change t = p ^ ((extractPow p fuel (t / p)).1 + 1) * (extractPow p fuel (t / p)).2
      rw [pow_succ', mul_assoc, ← h1, ← hmul]
    · rw [nat_beq_false hdiv]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp, fun hd => hdiv (Nat.mod_eq_zero_of_dvd hd), ht0, le_rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma factorOver_spec :
    ∀ (ps : List ℕ) (t : ℕ),
      (∀ p ∈ ps, p.Prime ∧ 3 ≤ p) →
      ps.Nodup →
      0 < t →
      t < 3 ^ 12 →
      let res := factorOver ps t
      t = prodFac res.1 * res.2 ∧
      (∀ p ∈ ps, ¬ (p ∣ res.2)) ∧
      (∀ x ∈ res.1, x.1 ∈ ps ∧ 0 < x.2) ∧
      (res.1.map Prod.fst).Nodup ∧
      (∀ p ∈ ps, p ∣ t → ∃ e, (p, e) ∈ res.1 ∧ t.factorization p = e)
  | [], t, _, _, _, _ => by simp [factorOver, prodFac]
  | p :: ps, t, hps, hnd, ht0, ht => by
    have ⟨hp_prime, hp3⟩ := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime ∧ 3 ≤ q := fun q hq => hps q (by simp [hq])
    have ⟨hp_not_mem, hnd'⟩ := List.nodup_cons.mp hnd
    have htp12 : t < p ^ 12 := lt_of_lt_of_le ht (Nat.pow_le_pow_left hp3 12)
    simp only [factorOver, solv_nat_mod_eq]
    by_cases hdiv : t % p = 0
    · rw [nat_beq_true hdiv]; simp only [↓reduceIte]
      obtain ⟨h1, h2, h3pos, h3le⟩ := extractPow_spec p hp_prime.one_lt 12 t ht0 htp12
      set res := extractPow p 12 t
      have ht' : res.2 < 3 ^ 12 := lt_of_le_of_lt h3le ht
      obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := factorOver_spec ps res.2 hps' hnd' h3pos ht'
      set rest := factorOver ps res.2
      have hres1_pos : 0 < res.1 := by
        by_contra h0
        have h0' : res.1 = 0 := by omega
        rw [h0', pow_zero, one_mul] at h1
        exact h2 (h1 ▸ Nat.dvd_of_mod_eq_zero hdiv)
      have hnd_out : (p :: rest.1.map Prod.fst).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, hr4⟩
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨x, hx, rfl⟩ := hmem
        exact hp_not_mem (hr3 x hx).1
      have hrest2_not_p : ¬ (p ∣ rest.2) := fun hd => h2 (hr1 ▸ dvd_mul_of_dvd_right hd _)
      have hfac_p : t.factorization p = res.1 := by
        rw [h1, Nat.factorization_mul (pow_ne_zero _ hp_prime.ne_zero) h3pos.ne']
        simp only [Finsupp.add_apply, hp_prime.factorization_pow, Finsupp.single_eq_same]
        have : res.2.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd h2
        omega
      refine ⟨?_, ?_, ?_, hnd_out, ?_⟩
      · simp only [prodFac]; rw [h1, hr1, mul_assoc]
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hrest2_not_p
        · exact hr2 q hq'
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨by simp, hres1_pos⟩
        · exact ⟨by simp [(hr3 x hx').1], (hr3 x hx').2⟩
      · intro q hq hqdvd
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨res.1, by simp, hfac_p⟩
        · have hq_prime := (hps' q hq').1
          have hqp : q ≠ p := fun h => hp_not_mem (h ▸ hq')
          have hcop : Nat.Coprime q (p ^ res.1) :=
            (Nat.coprime_primes hq_prime hp_prime |>.mpr hqp).pow_right _
          have hq_res2 : q ∣ res.2 := hcop.dvd_of_dvd_mul_left (h1 ▸ hqdvd)
          obtain ⟨e, he_mem, he_fac⟩ := hr5 q hq' hq_res2
          refine ⟨e, by simp [he_mem], ?_⟩
          rw [h1, Nat.factorization_mul (pow_ne_zero _ hp_prime.ne_zero) h3pos.ne',
            Finsupp.add_apply, hp_prime.factorization_pow,
            Finsupp.single_eq_of_ne hqp, zero_add, he_fac]
    · rw [nat_beq_false hdiv]; simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := factorOver_spec ps t hps' hnd' ht0 ht
      refine ⟨hr1, ?_, ?_, hr4, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · intro hd; exact hdiv (Nat.mod_eq_zero_of_dvd (hr1 ▸ dvd_mul_of_dvd_right hd _))
        · exact hr2 q hq'
      · intro x hx; exact ⟨by simp [(hr3 x hx).1], (hr3 x hx).2⟩
      · intro q hq hqdvd
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact absurd (Nat.mod_eq_zero_of_dvd hqdvd) hdiv
        · exact hr5 q hq' hqdvd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma anyPow_of_exists (p : ℕ) (f : ℕ → Bool) :
    ∀ rem d j, j < rem → f (d * p ^ j) = true → anyPow p f rem d = true
  | 0, _, _, hj, _ => by omega
  | rem + 1, d, 0, _, hf => by simp only [anyPow, Bool.or_eq_true]; left; simpa using hf
  | rem + 1, d, j + 1, hj, hf => by
    simp only [anyPow, Bool.or_eq_true]; right
    apply anyPow_of_exists p f rem (d * p) j (by omega)
    simpa [pow_succ', mul_assoc] using hf

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma allPow_spec (p : ℕ) (f : ℕ → ℕ → Bool) :
    ∀ rem idx rcur, allPow p f rem idx rcur = true →
      ∀ j, j < rem → f (idx + j) (rcur * p ^ j) = true
  | 0, _, _, _, _, hj => by omega
  | rem + 1, idx, rcur, hall, 0, _ => by
    simp only [allPow, Bool.and_eq_true] at hall; simpa using hall.1
  | rem + 1, idx, rcur, hall, j + 1, hj => by
    simp only [allPow, Bool.and_eq_true] at hall
    have h := allPow_spec p f rem (idx + 1) (rcur * p) hall.2 j (by omega)
    have h1 : idx + 1 + j = idx + (j + 1) := by omega
    have h2 : rcur * p * p ^ j = rcur * p ^ (j + 1) := by rw [pow_succ', mul_assoc]
    simpa [h1, h2] using h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma anyDivSkip_of_dvd (skipP q p h aut : ℕ) :
    ∀ (fr : List (ℕ × ℕ)) (d0 d1 : ℕ),
      (∀ x ∈ fr, x.1.Prime) →
      (fr.map Prod.fst).Nodup →
      d1 ∣ prodFac (fr.filter (fun x => !Nat.beq x.1 skipP)) →
      q ≤ d0 * d1 →
      (d0 * d1) % p = 1 →
      0 < h / (d0 * d1) →
      1 < Nat.gcd (h / (d0 * d1)) aut →
      anyDivSkip skipP q p h aut fr d0 = true
  | [], d0, d1, _, _, hd1, hq, hmod, hpos, hgcd => by
    simp only [List.filter_nil, prodFac, Nat.dvd_one] at hd1
    subst hd1
    simp only [mul_one] at hq hmod hpos hgcd
    simp only [anyDivSkip, Bool.and_eq_true, solv_nat_mod_eq, solv_nat_div_eq]
    exact ⟨⟨nat_ble_true hq, nat_beq_true hmod⟩, nat_blt_true (lt_fastGcd_of_lt_gcd hpos hgcd)⟩
  | (p2, e2) :: rest, d0, d1, hpr, hnd, hd1, hq, hmod, hpos, hgcd => by
    have hp2_prime : p2.Prime := hpr (p2, e2) (by simp)
    have hpr' : ∀ x ∈ rest, x.1.Prime := fun x hx => hpr x (by simp [hx])
    have ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [anyDivSkip]
    by_cases hskip : p2 = skipP
    · have hbeq : Nat.beq p2 skipP = true := nat_beq_true hskip
      rw [hbeq]; simp only [↓reduceIte]
      have hd1' : d1 ∣ prodFac (rest.filter (fun x => !Nat.beq x.1 skipP)) := by
        simpa [List.filter_cons, hbeq] using hd1
      exact anyDivSkip_of_dvd skipP q p h aut rest d0 d1 hpr' hnd' hd1' hq hmod hpos hgcd
    · have hbeq : Nat.beq p2 skipP = false := nat_beq_false hskip
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hd1' : d1 ∣ p2 ^ e2 * prodFac (rest.filter (fun x => !Nat.beq x.1 skipP)) := by
        simpa [List.filter_cons, hbeq, prodFac] using hd1
      obtain ⟨a, b, ha, hb, hd1_eq⟩ := Nat.dvd_mul.mp hd1'
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp2_prime).mp ha
      apply anyPow_of_exists p2 (anyDivSkip skipP q p h aut rest) (e2 + 1) d0 j (by omega)
      have hmul_eq : d0 * p2 ^ j * b = d0 * d1 := by rw [← hd1_eq, mul_assoc]
      rw [← hmul_eq] at hq hmod hpos hgcd
      exact anyDivSkip_of_dvd skipP q p h aut rest (d0 * p2 ^ j) b hpr' hnd' hb hq hmod hpos hgcd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma pow_dvd_prodFac_of_mem (p a : ℕ) :
    ∀ (l : List (ℕ × ℕ)), (p, a) ∈ l → p ^ a ∣ prodFac l
  | [], h => by simp at h
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | hys
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (pow_dvd_prodFac_of_mem p a ys hys) _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma prodFac_filter_eq_div (p a : ℕ) :
    ∀ (fr : List (ℕ × ℕ)),
      (fr.map Prod.fst).Nodup →
      (∀ x ∈ fr, 0 < x.1) →
      (p, a) ∈ fr →
      prodFac (fr.filter (fun x => !Nat.beq x.1 p)) = prodFac fr / p ^ a
  | [], _, _, hmem => by simp at hmem
  | (p2, e2) :: rest, hnd, hpos, hmem => by
    have ⟨hp2_nmem, hnd'⟩ := List.nodup_cons.mp hnd
    have hpos' : ∀ x ∈ rest, 0 < x.1 := fun x hx => hpos x (by simp [hx])
    have hp2_pos : 0 < p2 := hpos (p2, e2) (by simp)
    rcases List.mem_cons.mp hmem with hhead | htail
    · injection hhead with hp_eq he_eq
      subst hp_eq; subst he_eq
      have hfilt : rest.filter (fun x => !Nat.beq x.1 p) = rest := by
        apply List.filter_eq_self.mpr
        intro x hx
        have hne : x.1 ≠ p := fun h => hp2_nmem (List.mem_map.mpr ⟨x, hx, h⟩)
        simp [nat_beq_false hne]
      simp only [List.filter_cons, Nat.beq_refl, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hfilt, prodFac]
      rw [Nat.mul_div_right _ (pow_pos hp2_pos _)]
    · have hne : p2 ≠ p := fun heq => hp2_nmem (List.mem_map.mpr ⟨(p, a), htail, heq.symm⟩)
      have hbeq : Nat.beq p2 p = false := nat_beq_false hne
      simp only [List.filter_cons, hbeq, Bool.not_false, ↓reduceIte, prodFac]
      rw [prodFac_filter_eq_div p a rest hnd' hpos' htail]
      rw [Nat.mul_div_assoc _ (pow_dvd_prodFac_of_mem p a rest htail)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma checkStep_spec (q : ℕ) (psBelow : List ℕ) (step : ℕ) :
    ∀ fuel n k, checkStep q psBelow step fuel n k = true →
      ∀ i < k, checkNQ q psBelow (n + step * i) = true
  | _, _, 0, _, _, hi => by omega
  | _, n, 1, hok, i, hi => by
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [checkStep] using hok
  | 0, _, k + 2, hok, _, _ => by simp [checkStep] at hok
  | fuel + 1, n, k + 2, hok, i, hi => by
    simp only [checkStep, Bool.and_eq_true] at hok
    set half := (k + 2) / 2
    by_cases hlt : i < half
    · exact checkStep_spec q psBelow step fuel n half hok.1 i hlt
    · have h := checkStep_spec q psBelow step fuel (n + step * half) (k + 2 - half)
        hok.2 (i - half) (by omega)
      have heq : n + step * half + step * (i - half) = n + step * i := by
        rw [add_assoc, ← mul_add, Nat.add_sub_of_le (by omega)]
      simpa [heq] using h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma checkAllQ_spec :
    ∀ (ps psBelow : List ℕ),
      checkAllQ ps psBelow = true →
      ∀ q ∈ ps, 7 ≤ q →
        ∃ pre suf, ps = pre ++ q :: suf ∧
          checkStep q (pre.reverse ++ psBelow) (6 * q) 10 (startForQ q) (countForQ q) = true
  | [], _, _, _, hq, _ => by simp at hq
  | p :: rest, psBelow, hok, q, hq, hq7 => by
    simp only [checkAllQ, Bool.and_eq_true] at hok
    rcases List.mem_cons.mp hq with rfl | hq'
    · refine ⟨[], rest, rfl, ?_⟩
      have hblt : Nat.blt q 7 = false := nat_blt_false hq7
      simp only [hblt, Bool.false_eq_true, ↓reduceIte, solv_nat_mul_eq] at hok
      exact hok.1
    · obtain ⟨pre, suf, hpre_eq, hstep⟩ := checkAllQ_spec rest (p :: psBelow) hok.2 q hq' hq7
      refine ⟨p :: pre, suf, by rw [hpre_eq]; rfl, ?_⟩
      rw [List.reverse_cons, List.append_assoc]
      exact hstep

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma checkDivsBelow_spec (n q qidx c : ℕ) :
    ∀ (fsBelow : List (ℕ × ℕ)) (r0 cnt0 : ℕ) (fr0 : List (ℕ × ℕ)),
      checkDivsBelow n q qidx c fsBelow r0 cnt0 fr0 = true →
      ∀ (r1 : ℕ),
        (∀ x ∈ fsBelow, x.1.Prime) →
        (fsBelow.map Prod.fst).Nodup →
        r1 ∣ prodFac fsBelow →
        ∃ (fr1 : List (ℕ × ℕ)),
          (∀ x ∈ fr1, x.1 ∈ fsBelow.map Prod.fst ∧ 0 < x.2) ∧
          (fr1.map Prod.fst).Nodup ∧
          prodFac fr1 = r1 ∧
          fr1.length = r1.primeFactors.card ∧
          (∀ x ∈ fr1, r1.factorization x.1 = x.2) ∧
          (cnt0 + fr1.length < 3 ∨
            n * (r0 * r1 + c - 1) < (n - 262144) * (r0 * r1) * c ∨
            (checkSylowOne (r0 * r1) q q qidx (fr1 ++ fr0) = true →
              allSylow (r0 * r1) q (fr1 ++ fr0) (fr1 ++ fr0) = true →
              isTargetPair (r0 * r1) (n / (r0 * r1)) = true))
  | [], r0, cnt0, fr0, hok, r1, _, _, hr1 => by
    simp only [prodFac, Nat.dvd_one] at hr1
    subst hr1
    refine ⟨[], by simp, by simp, by simp [prodFac], by simp, by simp, ?_⟩
    unfold checkDivsBelow at hok
    simp only [List.nil_append, List.length_nil, add_zero, mul_one]
    change (if Nat.blt cnt0 3 then true
      else if Nat.blt (n * (r0 + c - 1)) ((n - 262144) * r0 * c) then true
      else if checkSylowOne r0 q q qidx fr0 && allSylow r0 q fr0 fr0 then isTargetPair r0 (n / r0)
      else true) = true at hok
    by_cases h1 : cnt0 < 3
    · exact Or.inl h1
    · rw [nat_blt_false (by omega : 3 ≤ cnt0)] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      by_cases h2 : n * (r0 + c - 1) < (n - 262144) * r0 * c
      · exact Or.inr (Or.inl h2)
      · rw [nat_blt_false (Nat.not_lt.mp h2)] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        right; right
        intro hs1 hs2
        simp [hs1, hs2] at hok
        exact hok
  | (p, e) :: rest, r0, cnt0, fr0, hok, r1, hpr, hnd, hr1 => by
    simp only [checkDivsBelow, Bool.and_eq_true] at hok
    have hp_prime : p.Prime := hpr (p, e) (by simp)
    have hpr' : ∀ x ∈ rest, x.1.Prime := fun x hx => hpr x (by simp [hx])
    have ⟨hp_nmem, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [prodFac] at hr1
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hr1
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp_prime).mp ha
    have hcop_b : Nat.Coprime p b :=
      (coprime_prodFac p hp_prime rest hpr' hp_nmem).coprime_dvd_right hb
    have hb_ne : b ≠ 0 := by
      intro hb0
      rw [hb0, zero_dvd_iff] at hb
      have := prodFac_pos rest hpr'
      omega
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [pow_zero, one_mul]
      obtain ⟨fr1, hmem1, hnd1, hprod1, hlen1, hfac1, hres1⟩ :=
        checkDivsBelow_spec n q qidx c rest r0 cnt0 fr0 hok.1 b hpr' hnd' hb
      refine ⟨fr1, fun x hx => ⟨by simp [(hmem1 x hx).1], (hmem1 x hx).2⟩, hnd1, hprod1, hlen1, hfac1, hres1⟩
    · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
      have hall := allPow_spec p
        (fun idx rcur => checkDivsBelow n q qidx c rest rcur (cnt0 + 1) ((p, idx) :: fr0))
        e 1 (r0 * p) hok.2 (j - 1) (by omega)
      have hidx_eq : 1 + (j - 1) = j := by omega
      have hrcur_eq : r0 * p * p ^ (j - 1) = r0 * p ^ j := by
        rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hj_pos]
      rw [hidx_eq, hrcur_eq] at hall
      obtain ⟨fr1, hmem1, hnd1, hprod1, hlen1, hfac1, hres1⟩ :=
        checkDivsBelow_spec n q qidx c rest (r0 * p ^ j) (cnt0 + 1) ((p, j) :: fr0) hall b hpr' hnd' hb
      have hp_not_fr1 : p ∉ fr1.map Prod.fst := by
        intro h
        rw [List.mem_map] at h
        obtain ⟨x, hx, rfl⟩ := h
        exact hp_nmem (hmem1 x hx).1
      refine ⟨fr1 ++ [(p, j)], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact ⟨by simp [(hmem1 x hx1).1], (hmem1 x hx1).2⟩
        · simp only [List.mem_singleton] at hx2; subst hx2; exact ⟨by simp, hj_pos⟩
      · rw [List.map_append, List.map_singleton, List.nodup_append]
        exact ⟨hnd1, List.nodup_singleton p, fun u hu v hv => by
          simp only [List.mem_singleton] at hv; subst hv
          exact fun h => hp_not_fr1 (h ▸ hu)⟩
      · have hprod_app : ∀ l1 l2, prodFac (l1 ++ l2) = prodFac l1 * prodFac l2 := by
          intro l1 l2
          induction l1 with
          | nil => simp [prodFac]
          | cons y ys ih => simp [prodFac, ih, mul_assoc]
        rw [hprod_app, hprod1, prodFac, prodFac, mul_one, mul_comm]
      · rw [List.length_append, List.length_singleton, hlen1]
        have hpf : (p ^ j * b).primeFactors = insert p b.primeFactors := by
          rw [Nat.primeFactors_mul (pow_ne_zero _ hp_prime.ne_zero) hb_ne,
            Nat.primeFactors_pow _ hj0, hp_prime.primeFactors]
          simp
        rw [hpf, Finset.card_insert_of_notMem]
        intro hmem
        have hpdvd : p ∣ b := Nat.dvd_of_mem_primeFactors hmem
        have := Nat.dvd_gcd (dvd_refl p) hpdvd
        rw [hcop_b.gcd_eq_one] at this
        exact hp_prime.ne_one (Nat.dvd_one.mp this)
      · intro x hx
        rw [Nat.factorization_mul (pow_ne_zero _ hp_prime.ne_zero) hb_ne, Finsupp.add_apply,
          hp_prime.factorization_pow]
        rcases List.mem_append.mp hx with hx1 | hx2
        · have hxne : x.1 ≠ p := fun h => hp_not_fr1 (List.mem_map.mpr ⟨x, hx1, h⟩)
          rw [Finsupp.single_eq_of_ne hxne, zero_add, hfac1 x hx1]
        · simp only [List.mem_singleton] at hx2; subst hx2
          simp only [Finsupp.single_eq_same]
          have : b.factorization p = 0 := by
            apply Nat.factorization_eq_zero_of_not_dvd
            intro hpdvd
            have := Nat.dvd_gcd (dvd_refl p) hpdvd
            rw [hcop_b.gcd_eq_one] at this
            exact hp_prime.ne_one (Nat.dvd_one.mp this)
          omega
      · have hlen_eq : cnt0 + (fr1 ++ [(p, j)]).length = cnt0 + 1 + fr1.length := by simp; omega
        have hmul_eq : r0 * (p ^ j * b) = r0 * p ^ j * b := by ring
        have happ_eq : (fr1 ++ [(p, j)]) ++ fr0 = fr1 ++ ((p, j) :: fr0) := by simp
        rw [hlen_eq, hmul_eq, happ_eq]
        exact hres1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma startForQ_step_spec {n q : ℕ} (hq7 : 7 ≤ q) (hq217 : q ≤ 217)
    (hn_lo : 262144 < n) (hn_max : n ≤ nMaxForQ q)
    (hn_odd : Odd n) (h3q : 3 * q ∣ n) :
    ∃ i < countForQ q, startForQ q + 6 * q * i = n := by
  have h6q_pos : 0 < 6 * q := by omega
  have hn_mod : n % (6 * q) = 3 * q := by
    obtain ⟨m, hm⟩ := h3q
    have hm_odd : Odd m := hn_odd.of_dvd_nat ⟨3 * q, by rw [hm, mul_comm]⟩
    obtain ⟨k, hk⟩ := hm_odd
    have hn_eq : n = 3 * q + 6 * q * k := by rw [hm, hk]; ring
    rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hstart_eq : startForQ q = 3 * q + ((262144 - 3 * q) / (6 * q) + 1) * (6 * q) := rfl
  have hstart_mod : startForQ q % (6 * q) = 3 * q := by
    rw [hstart_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hdiv_n : 6 * q * (n / (6 * q)) + 3 * q = n := by
    have := Nat.div_add_mod n (6 * q); rwa [hn_mod] at this
  have hlt_k : (262144 - 3 * q) / (6 * q) < n / (6 * q) := by
    rw [Nat.div_lt_iff_lt_mul h6q_pos]
    have : 262144 - 3 * q < n - 3 * q := by omega
    have : n - 3 * q = 6 * q * (n / (6 * q)) := by omega
    linarith
  have hstart_le : startForQ q ≤ n := by
    rw [hstart_eq]
    have h1 : (262144 - 3 * q) / (6 * q) + 1 ≤ n / (6 * q) := hlt_k
    have h2 : ((262144 - 3 * q) / (6 * q) + 1) * (6 * q) ≤ (n / (6 * q)) * (6 * q) :=
      Nat.mul_le_mul_right (6 * q) h1
    linarith
  have hdiv_s : 6 * q * (startForQ q / (6 * q)) + 3 * q = startForQ q := by
    have := Nat.div_add_mod (startForQ q) (6 * q); rwa [hstart_mod] at this
  have h6q_dvd : 6 * q ∣ n - startForQ q := by
    refine ⟨n / (6 * q) - startForQ q / (6 * q), ?_⟩
    have hle_q : startForQ q / (6 * q) ≤ n / (6 * q) := Nat.div_le_div_right hstart_le
    rw [Nat.mul_sub_left_distrib]
    omega
  refine ⟨(n - startForQ q) / (6 * q), ?_, ?_⟩
  · unfold countForQ
    dsimp only
    rw [nat_ble_true (le_trans hstart_le hn_max)]
    simp only [↓reduceIte, solv_nat_add_eq, solv_nat_div_eq, solv_nat_sub_eq, solv_nat_mul_eq]
    have : (n - startForQ q) / (6 * q) ≤ (nMaxForQ q - startForQ q) / (6 * q) :=
      Nat.div_le_div_right (Nat.sub_le_sub_right hn_max _)
    omega
  · have := Nat.mul_div_cancel' h6q_dvd
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem finite_sieve_five_pairs
    {n r q : ℕ}
    (hn_lo : 262144 < n)
    (hn_hi : n ≤ 442368)
    (hn_odd : Odd n)
    (hn_3 : 3 ∣ n)
    (hr_dvd : r ∣ n)
    (hr_3pf : 3 ≤ r.primeFactors.card)
    (hq_prime : q.Prime)
    (hq_dvd : q ∣ r)
    (hq_max : ∀ p, p.Prime → p ∣ r → p ≤ q)
    (hclass : (n - 262144) * r * max 15 q ≤ n * (r + max 15 q - 1))
    (hsylow : ∀ p, p.Prime → p ∣ r → (r.factorization p = 1 ∨ r.factorization p = 2) →
      ∃ d, d ∣ r / p ^ (r.factorization p) ∧ d % p = 1 ∧ q ≤ d ∧
        1 < Nat.gcd (r / (p ^ (r.factorization p) * d))
          (if r.factorization p = 1 then p - 1 else (p - 1) * (p ^ 2 - 1))) :
    (r = 4725 ∧ n / r = 57) ∨
    (r = 4725 ∧ n / r = 59) ∨
    (r = 7371 ∧ n / r = 37) ∨
    (r = 7425 ∧ n / r = 37) ∨
    (r = 14175 ∧ n / r = 19) := by
  have hn_pos : 0 < n := by omega
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd hn_pos
  have hr_odd : Odd r := hn_odd.of_dvd_nat hr_dvd
  have hq_odd : Odd q := hr_odd.of_dvd_nat hq_dvd
  have hr_le_n : r ≤ n := Nat.le_of_dvd hn_pos hr_dvd
  have hpf_nodup : ∀ p ∈ r.primeFactors, p.Prime ∧ 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp_odd := hr_odd.of_dvd_nat hpd
    refine ⟨hpp, ?_⟩
    have h2 := hpp.two_le
    obtain ⟨k, hk⟩ := hp_odd
    omega
  have hq_mem_pf : q ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, hr_pos.ne'⟩
  have h2_other : 2 ≤ (r.primeFactors.erase q).card := by
    rw [Finset.card_erase_of_mem hq_mem_pf]; omega
  obtain ⟨p1, hp1_mem, p2, hp2_mem, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < (r.primeFactors.erase q).card)
  have hp1_pf : p1 ∈ r.primeFactors := Finset.mem_of_mem_erase hp1_mem
  have hp2_pf : p2 ∈ r.primeFactors := Finset.mem_of_mem_erase hp2_mem
  have hp1_ne_q : p1 ≠ q := Finset.ne_of_mem_erase hp1_mem
  have hp2_ne_q : p2 ≠ q := Finset.ne_of_mem_erase hp2_mem
  have hp1_pr := (hpf_nodup p1 hp1_pf).1
  have hp2_pr := (hpf_nodup p2 hp2_pf).1
  have hp1_3 := (hpf_nodup p1 hp1_pf).2
  have hp2_3 := (hpf_nodup p2 hp2_pf).2
  have hp1_le_q : p1 < q := lt_of_le_of_ne (hq_max p1 hp1_pr (Nat.dvd_of_mem_primeFactors hp1_pf)) hp1_ne_q
  have hp2_le_q : p2 < q := lt_of_le_of_ne (hq_max p2 hp2_pr (Nat.dvd_of_mem_primeFactors hp2_pf)) hp2_ne_q
  have h15_le_p1p2 : 15 ≤ p1 * p2 := by
    have h1o : Odd p1 := hr_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp1_pf)
    have h2o : Odd p2 := hr_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp2_pf)
    obtain ⟨a, ha⟩ := h1o; obtain ⟨b, hb⟩ := h2o
    rcases lt_or_gt_of_ne hp12 with hlt | hgt
    · have : 5 ≤ p2 := by omega
      nlinarith
    · have : 5 ≤ p1 := by omega
      nlinarith
  have hq_ge_7 : 7 ≤ q := by
    have h1o : Odd p1 := hr_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp1_pf)
    have h2o : Odd p2 := hr_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp2_pf)
    obtain ⟨a, ha⟩ := h1o; obtain ⟨b, hb⟩ := h2o; obtain ⟨c, hc⟩ := hq_odd
    omega
  have hp1p2q_dvd : p1 * p2 * q ∣ r := by
    have h12 : Nat.Coprime p1 p2 := (Nat.coprime_primes hp1_pr hp2_pr).mpr hp12
    have h1q : Nat.Coprime p1 q := (Nat.coprime_primes hp1_pr hq_prime).mpr hp1_ne_q
    have h2q : Nat.Coprime p2 q := (Nat.coprime_primes hp2_pr hq_prime).mpr hp2_ne_q
    have hd12 : p1 * p2 ∣ r := h12.mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors hp1_pf) (Nat.dvd_of_mem_primeFactors hp2_pf)
    exact (h1q.mul_left h2q).mul_dvd_of_dvd_of_dvd hd12 hq_dvd
  have h15q_le_r : 15 * q ≤ r :=
    le_trans (Nat.mul_le_mul_right q h15_le_p1p2) (Nat.le_of_dvd hr_pos hp1p2q_dvd)
  have h105_le_r : 105 ≤ r := by omega
  set c := max 15 q
  have hc_ge_15 : 15 ≤ c := le_max_left 15 q
  have h105_bound : 105 * (r + c - 1) ≤ 8 * (r * c) := by
    have : 105 * (r + c) ≤ 8 * (r * c) := by nlinarith
    omega
  have hn_le_283764 : n ≤ 283764 := by
    have h1 : 105 * ((n - 262144) * r * c) ≤ 105 * (n * (r + c - 1)) :=
      Nat.mul_le_mul_left 105 hclass
    have h2 : 105 * (n * (r + c - 1)) ≤ n * (8 * (r * c)) := by
      calc 105 * (n * (r + c - 1)) = n * (105 * (r + c - 1)) := by ring
        _ ≤ n * (8 * (r * c)) := Nat.mul_le_mul_left n h105_bound
    have h3 : 105 * (n - 262144) * (r * c) ≤ 8 * n * (r * c) := by
      calc 105 * (n - 262144) * (r * c) = 105 * ((n - 262144) * r * c) := by ring
        _ ≤ n * (8 * (r * c)) := le_trans h1 h2
        _ = 8 * n * (r * c) := by ring
    have hrc_pos : 0 < r * c := Nat.mul_pos hr_pos (by omega)
    have h4 : 105 * (n - 262144) ≤ 8 * n := Nat.le_of_mul_le_mul_right h3 hrc_pos
    omega
  have hn_le_nmax : n ≤ nMaxForQ q := by
    unfold nMaxForQ
    by_cases hq13 : q ≤ 13
    · rw [nat_ble_true hq13]; simp only [↓reduceIte]; exact hn_le_283764
    · rw [nat_ble_false (by omega : 13 < q)]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hq15 : 15 ≤ q := by obtain ⟨k, hk⟩ := hq_odd; omega
      have hc_eq : c = q := max_eq_right hq15
      have hclass_q : (n - 262144) * r * q ≤ n * (r + q - 1) := hc_eq ▸ hclass
      have h1 : 15 * ((n - 262144) * r * q) ≤ 15 * (n * (r + q - 1)) :=
        Nat.mul_le_mul_left 15 hclass_q
      have h2 : 15 * (r + q - 1) ≤ 16 * r := by omega
      have h3 : 15 * (n - 262144) * q * r ≤ 16 * n * r := by
        calc 15 * (n - 262144) * q * r = 15 * ((n - 262144) * r * q) := by ring
          _ ≤ 15 * (n * (r + q - 1)) := h1
          _ = n * (15 * (r + q - 1)) := by ring
          _ ≤ n * (16 * r) := Nat.mul_le_mul_left n h2
          _ = 16 * n * r := by ring
      have h4 : 15 * (n - 262144) * q ≤ 16 * n := Nat.le_of_mul_le_mul_right h3 hr_pos
      have h5 : (15 * q - 16) * n ≤ 15 * q * 262144 := by
        have hsub : (n - 262144) * (15 * q) + 262144 * (15 * q) = n * (15 * q) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h4' : (n - 262144) * (15 * q) ≤ 16 * n := by linarith
        have h6 : n * (15 * q) ≤ 16 * n + 262144 * (15 * q) := by omega
        have h7 : (15 * q - 16) * n + 16 * n = 15 * q * n := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h8 : 15 * q * n = n * (15 * q) := mul_comm _ _
        omega
      change n ≤ (15 * q * 262144) / (15 * q - 16)
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h5)
  have hq_le_217 : q ≤ 217 := by
    have hfq_pos : 0 < r.factorization q :=
      Nat.Prime.factorization_pos_of_dvd hq_prime hr_pos.ne' hq_dvd
    by_cases hfq1 : r.factorization q = 1
    · obtain ⟨d, hd_dvd, hd_mod, hq_le_d, hgcd⟩ := hsylow q hq_prime hq_dvd (Or.inl hfq1)
      rw [hfq1, pow_one] at hd_dvd hgcd
      simp only [↓reduceIte] at hgcd
      have hd_dvd_r : d ∣ r := dvd_trans hd_dvd (Nat.div_dvd_of_dvd hq_dvd)
      have hd_odd : Odd d := hr_odd.of_dvd_nat hd_dvd_r
      have hd_ge_2q1 : 2 * q + 1 ≤ d := by
        have hdiv := Nat.div_add_mod d q
        rw [hd_mod] at hdiv
        have hk_ge_1 : 1 ≤ d / q := Nat.div_pos hq_le_d hq_prime.pos
        have hk_even : Even (d / q) := by
          obtain ⟨a, ha⟩ := hq_odd; obtain ⟨b, hb⟩ := hd_odd
          by_contra hno
          rw [Nat.not_even_iff_odd] at hno
          obtain ⟨m, hm⟩ := hno
          rw [hm, ha] at hdiv
          have : (2 * a + 1) * (2 * m + 1) + 1 = 2 * (2 * a * m + a + m + 1) := by ring
          omega
        obtain ⟨m, hm⟩ := hk_even
        have : 2 ≤ d / q := by omega
        have : q * 2 ≤ q * (d / q) := Nat.mul_le_mul_left q this
        omega
      have hqd_dvd_r : q * d ∣ r := by
        have := Nat.mul_dvd_mul_left q hd_dvd
        rwa [Nat.mul_div_cancel' hq_dvd] at this
      have hquot_odd : Odd (r / (q * d)) := hr_odd.of_dvd_nat (Nat.div_dvd_of_dvd hqd_dvd_r)
      have hquot_pos : 0 < r / (q * d) :=
        Nat.div_pos (Nat.le_of_dvd hr_pos hqd_dvd_r) (Nat.mul_pos hq_prime.pos (by omega))
      have hquot_ne1 : r / (q * d) ≠ 1 := by
        intro h1; rw [h1, Nat.gcd_one_left] at hgcd; omega
      have hquot_ge_3 : 3 ≤ r / (q * d) := by
        obtain ⟨k, hk⟩ := hquot_odd; omega
      have hr_ge : q * (2 * q + 1) * 3 ≤ r := by
        have hr_eq : r = q * d * (r / (q * d)) := (Nat.mul_div_cancel' hqd_dvd_r).symm
        have h1 : q * (2 * q + 1) ≤ q * d := Nat.mul_le_mul_left q hd_ge_2q1
        have h2 : q * (2 * q + 1) * 3 ≤ q * d * (r / (q * d)) := Nat.mul_le_mul h1 hquot_ge_3
        omega
      have : 6 * q * q + 3 * q ≤ 283764 := by linarith
      nlinarith
    · have hfq_ge_2 : 2 ≤ r.factorization q := by omega
      have hq2_dvd : q ^ 2 ∣ r :=
        dvd_trans (Nat.pow_dvd_pow q hfq_ge_2) (Nat.ordProj_dvd r q)
      have h12 : Nat.Coprime p1 p2 := (Nat.coprime_primes hp1_pr hp2_pr).mpr hp12
      have h1q2 : Nat.Coprime p1 (q ^ 2) := ((Nat.coprime_primes hp1_pr hq_prime).mpr hp1_ne_q).pow_right 2
      have h2q2 : Nat.Coprime p2 (q ^ 2) := ((Nat.coprime_primes hp2_pr hq_prime).mpr hp2_ne_q).pow_right 2
      have hd12 : p1 * p2 ∣ r := h12.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hp1_pf) (Nat.dvd_of_mem_primeFactors hp2_pf)
      have hd_all : p1 * p2 * q ^ 2 ∣ r := (h1q2.mul_left h2q2).mul_dvd_of_dvd_of_dvd hd12 hq2_dvd
      have h15q2 : 15 * q ^ 2 ≤ r :=
        le_trans (Nat.mul_le_mul_right (q ^ 2) h15_le_p1p2) (Nat.le_of_dvd hr_pos hd_all)
      have : 15 * (q * q) ≤ 283764 := by rw [← sq]; omega
      nlinarith
  have hq_mem_list : q ∈ oddPrimesLe217 :=
    mem_oddPrimesLe217_of_prime hq_prime (by omega) hq_le_217
  obtain ⟨pre, suf, hpre_eq, hstep⟩ := checkAllQ_spec oddPrimesLe217 [] checkAllQ_ok q hq_mem_list hq_ge_7
  simp only [List.append_nil] at hstep
  have h3q_dvd_n : 3 * q ∣ n := by
    have hcop3q : Nat.Coprime 3 q := (Nat.coprime_primes Nat.prime_three hq_prime).mpr (by omega)
    exact hcop3q.mul_dvd_of_dvd_of_dvd hn_3 (dvd_trans hq_dvd hr_dvd)
  obtain ⟨i, hi_lt, hn_eq_step⟩ :=
    startForQ_step_spec hq_ge_7 hq_le_217 hn_lo hn_le_nmax hn_odd h3q_dvd_n
  have hcheckNQ : checkNQ q pre.reverse n = true := by
    have := checkStep_spec q pre.reverse (6 * q) 10 (startForQ q) (countForQ q) hstep i hi_lt
    rwa [hn_eq_step] at this
  have hpre_sub : ∀ p ∈ pre.reverse, p ∈ oddPrimesLe217 ∧ p < q := by
    intro p hp
    rw [List.mem_reverse] at hp
    have hpair := oddPrimesLe217_pairwise_lt
    rw [hpre_eq, List.pairwise_append] at hpair
    refine ⟨?_, hpair.2.2 p hp q (by simp)⟩
    rw [hpre_eq]; exact List.mem_append_left _ hp
  have hpre_pr3 : ∀ p ∈ pre.reverse, p.Prime ∧ 3 ≤ p := by
    intro p hp
    have hp_mem := (hpre_sub p hp).1
    have hpp := oddPrimesLe217_mem_prime p hp_mem
    refine ⟨hpp, ?_⟩
    by_contra hlt
    have : p = 2 := by have := hpp.two_le; omega
    subst this
    have : 2 ∈ oddPrimesLe217 := hp_mem
    revert this; decide
  have hpre_nd : pre.reverse.Nodup := by
    rw [List.nodup_reverse]
    have hnd_all : oddPrimesLe217.Nodup := oddPrimesLe217_pairwise_lt.imp ne_of_lt
    rw [hpre_eq, List.nodup_append] at hnd_all
    exact hnd_all.1
  have hpre_complete : ∀ p, p.Prime → p ≠ 2 → p < q → p ∈ pre.reverse := by
    intro p hp hp2 hlt
    have hmem_all := mem_oddPrimesLe217_of_prime hp hp2 (by omega)
    rw [hpre_eq, List.mem_append] at hmem_all
    rcases hmem_all with h1 | h2
    · exact List.mem_reverse.mpr h1
    · exfalso
      have hpair := oddPrimesLe217_pairwise_lt
      rw [hpre_eq, List.pairwise_append] at hpair
      rcases List.mem_cons.mp h2 with rfl | h2'
      · omega
      · have := (List.pairwise_cons.mp hpair.2.1).1 p h2'
        omega
  have hn_lt_3_12 : n < 3 ^ 12 := by omega
  have hn_lt_q_12 : n < q ^ 12 := lt_of_lt_of_le hn_lt_3_12 (Nat.pow_le_pow_left (by omega) 12)
  obtain ⟨hQ1, hQ2, hQ3pos, hQ3le⟩ := extractPow_spec q hq_prime.one_lt 12 n hn_pos hn_lt_q_12
  set resQ := extractPow q 12 n
  have ht1_lt : resQ.2 < 3 ^ 12 := lt_of_le_of_lt hQ3le hn_lt_3_12
  obtain ⟨hB1, hB2, hB3, hB4, hB5⟩ := factorOver_spec pre.reverse resQ.2 hpre_pr3 hpre_nd hQ3pos ht1_lt
  set resB := factorOver pre.reverse resQ.2
  set j := r.factorization q
  have hj_pos : 0 < j := Nat.Prime.factorization_pos_of_dvd hq_prime hr_pos.ne' hq_dvd
  have hj_le : j ≤ resQ.1 := by
    have hfac_n : n.factorization q = resQ.1 := by
      rw [hQ1, Nat.factorization_mul (pow_ne_zero _ hq_prime.ne_zero) hQ3pos.ne',
        Finsupp.add_apply, hq_prime.factorization_pow,
        Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hQ2, add_zero]
    rw [← hfac_n]
    exact (Nat.factorization_le_iff_dvd hr_pos.ne' hn_pos.ne').mpr hr_dvd q
  set rBelow := r / q ^ j
  have hqj_dvd_r : q ^ j ∣ r := Nat.ordProj_dvd r q
  have hr_eq_split : r = q ^ j * rBelow := (Nat.mul_div_cancel' hqj_dvd_r).symm
  have hq_not_dvd_rB : ¬ (q ∣ rBelow) := Nat.not_dvd_ordCompl hq_prime hr_pos.ne'
  have hrB_dvd_t1 : rBelow ∣ resQ.2 := by
    have h1 : q ^ j * rBelow ∣ q ^ resQ.1 * resQ.2 := hr_eq_split ▸ hQ1 ▸ hr_dvd
    have h2 : rBelow ∣ q ^ (resQ.1 - j) * resQ.2 := by
      have hpow : q ^ resQ.1 = q ^ j * q ^ (resQ.1 - j) := by
        rw [← pow_add, Nat.add_sub_of_le hj_le]
      rw [hpow, mul_assoc] at h1
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hq_prime.ne_zero)).mp h1
    have hcop : Nat.Coprime rBelow (q ^ (resQ.1 - j)) :=
      ((Nat.Prime.coprime_iff_not_dvd hq_prime).mpr hq_not_dvd_rB).symm.pow_right _
    exact hcop.dvd_of_dvd_mul_left h2
  have hrB_dvd_prodB : rBelow ∣ prodFac resB.1 := by
    have h1 : rBelow ∣ prodFac resB.1 * resB.2 := hB1 ▸ hrB_dvd_t1
    have hcop : Nat.Coprime rBelow resB.2 := by
      apply Nat.coprime_of_dvd'
      intro p hp hp_rB hp_rest
      have hp_r : p ∣ r := dvd_trans hp_rB (Nat.div_dvd_of_dvd hqj_dvd_r)
      have hp_le_q : p ≤ q := hq_max p hp hp_r
      have hp_ne_q : p ≠ q := fun h => hq_not_dvd_rB (h ▸ hp_rB)
      have hp_ne_2 : p ≠ 2 := by
        have := hr_odd.of_dvd_nat hp_r
        obtain ⟨k, hk⟩ := this; omega
      have hp_mem := hpre_complete p hp hp_ne_2 (lt_of_le_of_ne hp_le_q hp_ne_q)
      exact absurd hp_rest (hB2 p hp_mem)
    exact hcop.dvd_of_dvd_mul_right h1
  have hp1_dvd_rB : p1 ∣ rBelow := by
    have hcop : Nat.Coprime p1 (q ^ j) :=
      ((Nat.coprime_primes hp1_pr hq_prime).mpr hp1_ne_q).pow_right j
    exact hcop.dvd_of_dvd_mul_left (hr_eq_split ▸ Nat.dvd_of_mem_primeFactors hp1_pf)
  have hp2_dvd_rB : p2 ∣ rBelow := by
    have hcop : Nat.Coprime p2 (q ^ j) :=
      ((Nat.coprime_primes hp2_pr hq_prime).mpr hp2_ne_q).pow_right j
    exact hcop.dvd_of_dvd_mul_left (hr_eq_split ▸ Nat.dvd_of_mem_primeFactors hp2_pf)
  have hresB_ge2 : 2 ≤ resB.1.length := by
    obtain ⟨e1, he1, _⟩ := hB5 p1 (hpre_complete p1 hp1_pr (by omega) hp1_le_q) (dvd_trans hp1_dvd_rB hrB_dvd_t1)
    obtain ⟨e2, he2, _⟩ := hB5 p2 (hpre_complete p2 hp2_pr (by omega) hp2_le_q) (dvd_trans hp2_dvd_rB hrB_dvd_t1)
    cases h : resB.1 with
    | nil => simp [h] at he1
    | cons a l =>
      cases l with
      | nil =>
        simp [h] at he1 he2
        exact absurd ((congrArg Prod.fst he1).trans (congrArg Prod.fst he2).symm) hp12
      | cons b l' => simp
  have hallQ : allPow q (fun idx qpw => checkDivsBelow n q idx (if Nat.ble 15 q then q else 15) resB.1 qpw 1 [(q, idx)])
      resQ.1 1 q = true := by
    unfold checkNQ at hcheckNQ
    change (match resB.1 with
      | [] => true
      | [_] => true
      | fsBelow =>
        let c := if Nat.ble 15 q then q else 15
        allPow q (fun idx qpw => checkDivsBelow n q idx c fsBelow qpw 1 [(q, idx)]) resQ.1 1 q) = true at hcheckNQ
    cases h : resB.1 with
    | nil => simp [h] at hresB_ge2
    | cons a l =>
      cases l with
      | nil => simp [h] at hresB_ge2
      | cons b l' => simpa [h] using hcheckNQ
  have hcheckDivs := allPow_spec q
    (fun idx qpw => checkDivsBelow n q idx (if Nat.ble 15 q then q else 15) resB.1 qpw 1 [(q, idx)])
    resQ.1 1 q hallQ (j - 1) (by omega)
  have hj_eq : 1 + (j - 1) = j := by omega
  have hqpow_eq : q * q ^ (j - 1) = q ^ j := by rw [← pow_succ', Nat.sub_add_cancel hj_pos]
  rw [hj_eq, hqpow_eq] at hcheckDivs
  have hc_ite : (if Nat.ble 15 q then q else 15) = c := by
    by_cases h15 : 15 ≤ q
    · simp [nat_ble_true h15, c, max_eq_right h15]
    · simp [nat_ble_false (by omega : q < 15), c, max_eq_left (by omega : q ≤ 15)]
  rw [hc_ite] at hcheckDivs
  have hresB_pr : ∀ x ∈ resB.1, x.1.Prime := fun x hx => (hpre_pr3 x.1 (hB3 x hx).1).1
  obtain ⟨fr1, hmem1, hnd1, hprod1, hlen1, hfac1, hres1⟩ :=
    checkDivsBelow_spec n q j c resB.1 (q ^ j) 1 [(q, j)] hcheckDivs rBelow hresB_pr hB4 hrB_dvd_prodB
  rw [← hr_eq_split] at hres1
  have hrB_ne : rBelow ≠ 0 := by intro h0; rw [h0, mul_zero] at hr_eq_split; omega
  have hpf_r : r.primeFactors = insert q rBelow.primeFactors := by
    rw [hr_eq_split, Nat.primeFactors_mul (pow_ne_zero _ hq_prime.ne_zero) hrB_ne,
      Nat.primeFactors_pow _ hj_pos.ne', hq_prime.primeFactors]
    simp
  have hq_not_pf_rB : q ∉ rBelow.primeFactors := fun h => hq_not_dvd_rB (Nat.dvd_of_mem_primeFactors h)
  have hcard_r : r.primeFactors.card = 1 + rBelow.primeFactors.card := by
    rw [hpf_r, Finset.card_insert_of_notMem hq_not_pf_rB]; omega
  have hcnt_ge_3 : ¬ (1 + fr1.length < 3) := by omega
  have hclass_not_lt : ¬ (n * (r + c - 1) < (n - 262144) * r * c) := Nat.not_lt.mpr hclass
  rcases hres1 with hbad1 | hbad2 | htarget
  · exact absurd hbad1 hcnt_ge_3
  · exact absurd hbad2 hclass_not_lt
  · set fr := fr1 ++ [(q, j)]
    have hfr_pr : ∀ x ∈ fr, x.1.Prime := by
      intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · have hx_mem := (hmem1 x hx1).1
        rw [List.mem_map] at hx_mem
        obtain ⟨y, hy, hy_eq⟩ := hx_mem
        exact hy_eq ▸ hresB_pr y hy
      · simp only [List.mem_singleton] at hx2; subst hx2; exact hq_prime
    have hq_nmem_fr1 : q ∉ fr1.map Prod.fst := by
      intro hq_in
      rw [List.mem_map] at hq_in
      obtain ⟨x, hx, rfl⟩ := hq_in
      have hx_mem := (hmem1 x hx).1
      rw [List.mem_map] at hx_mem
      obtain ⟨y, hy, hy_eq⟩ := hx_mem
      have := (hpre_sub y.1 (hB3 y hy).1).2
      omega
    have hfr_nd : (fr.map Prod.fst).Nodup := by
      rw [List.map_append, List.map_singleton, List.nodup_append]
      exact ⟨hnd1, List.nodup_singleton q, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb
        exact fun h => hq_nmem_fr1 (h ▸ ha)⟩
    have hfr_prod : prodFac fr = r := by
      have hprod_app : ∀ l1 l2, prodFac (l1 ++ l2) = prodFac l1 * prodFac l2 := by
        intro l1 l2
        induction l1 with
        | nil => simp [prodFac]
        | cons y ys ih => simp [prodFac, ih, mul_assoc]
      rw [hprod_app, hprod1, prodFac, prodFac, mul_one, mul_comm, ← hr_eq_split]
    have hfr_fac : ∀ x ∈ fr, x.1 ∣ r ∧ r.factorization x.1 = x.2 := by
      intro x hx
      rw [hr_eq_split, Nat.factorization_mul (pow_ne_zero _ hq_prime.ne_zero) hrB_ne,
        Finsupp.add_apply, hq_prime.factorization_pow]
      rcases List.mem_append.mp hx with hx1 | hx2
      · have hxne : x.1 ≠ q := fun h => hq_nmem_fr1 (List.mem_map.mpr ⟨x, hx1, h⟩)
        have hfac_x := hfac1 x hx1
        have hxpos := (hmem1 x hx1).2
        have hxdvd_rB : x.1 ∣ rBelow :=
          dvd_trans (dvd_pow_self x.1 hxpos.ne') (hfac_x ▸ Nat.ordProj_dvd rBelow x.1)
        refine ⟨dvd_mul_of_dvd_right hxdvd_rB _, ?_⟩
        rw [Finsupp.single_eq_of_ne hxne, zero_add, hfac_x]
      · simp only [List.mem_singleton] at hx2; subst hx2
        refine ⟨dvd_mul_of_dvd_left (dvd_pow_self q hj_pos.ne') _, ?_⟩
        rw [Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hq_not_dvd_rB, add_zero]
    have hcheckOne : ∀ x ∈ fr, checkSylowOne r q x.1 x.2 fr = true := by
      intro x hx
      have ⟨hxdvd, hxfac⟩ := hfr_fac x hx
      have hxpr := hfr_pr x hx
      simp only [checkSylowOne]
      by_cases hgt2 : 2 < x.2
      · simp [nat_blt_true hgt2]
      · rw [nat_blt_false (by omega : x.2 ≤ 2)]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hxpos : 0 < x.2 := by
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact (hmem1 x hx1).2
          · simp only [List.mem_singleton] at hx2; subst hx2; exact hj_pos
        have hx12 : r.factorization x.1 = 1 ∨ r.factorization x.1 = 2 := by omega
        obtain ⟨d, hd_dvd, hd_mod, hq_le_d, hgcd⟩ := hsylow x.1 hxpr hxdvd hx12
        rw [hxfac] at hd_dvd hgcd
        have hpa_eq : (if Nat.beq x.2 1 then x.1 else Nat.mul x.1 x.1) = x.1 ^ x.2 := by
          rcases hx12 with h1 | h2
          · rw [hxfac] at h1; rw [h1]; simp
          · rw [hxfac] at h2; rw [h2]; simp [sq]
        have haut_eq : (if Nat.beq x.2 1 then Nat.sub x.1 1
            else Nat.mul (Nat.sub x.1 1) (Nat.sub (Nat.mul x.1 x.1) 1)) =
            (if x.2 = 1 then x.1 - 1 else (x.1 - 1) * (x.1 ^ 2 - 1)) := by
          rcases hx12 with h1 | h2
          · rw [hxfac] at h1; rw [h1]; simp
          · rw [hxfac] at h2; rw [h2]; simp [sq]
        rw [hpa_eq, haut_eq]
        simp only [solv_nat_div_eq]
        have hh_pos : 0 < r / x.1 ^ x.2 := by
          apply Nat.div_pos
          · exact Nat.le_of_dvd hr_pos (hxfac ▸ Nat.ordProj_dvd r x.1)
          · exact pow_pos hxpr.pos _
        have hq_le_h : q ≤ r / x.1 ^ x.2 := le_trans hq_le_d (Nat.le_of_dvd hh_pos hd_dvd)
        rw [nat_blt_false hq_le_h]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hfilt_eq : prodFac (fr.filter (fun y => !Nat.beq y.1 x.1)) = r / x.1 ^ x.2 := by
          rw [prodFac_filter_eq_div x.1 x.2 fr hfr_nd (fun y hy => (hfr_pr y hy).pos) hx, hfr_prod]
        have hd_pos : 0 < d := by omega
        have hdiv_eq : r / x.1 ^ x.2 / d = r / (x.1 ^ x.2 * d) := Nat.div_div_eq_div_mul _ _ _
        have hquot_pos : 0 < r / x.1 ^ x.2 / d := Nat.div_pos (Nat.le_of_dvd hh_pos hd_dvd) hd_pos
        apply anyDivSkip_of_dvd x.1 q x.1 (r / x.1 ^ x.2) _ fr 1 d hfr_pr hfr_nd
          (hfilt_eq.symm ▸ hd_dvd) (by simpa using hq_le_d) (by simpa using hd_mod)
          (by simpa using hquot_pos) (by simpa [hdiv_eq] using hgcd)
    have hs1 : checkSylowOne r q q j fr = true := hcheckOne (q, j) (by simp [fr])
    have hs2 : allSylow r q fr fr = true := by
      suffices ∀ l, (∀ x ∈ l, x ∈ fr) → allSylow r q fr l = true from this fr (fun _ h => h)
      intro l hl
      induction l with
      | nil => rfl
      | cons y ys ih =>
        simp only [allSylow, Bool.and_eq_true]
        exact ⟨hcheckOne y (hl y (by simp)), ih (fun z hz => hl z (by simp [hz]))⟩
    have htp := htarget hs1 hs2
    unfold isTargetPair at htp
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at htp
    rcases htp with (((h1 | h2) | h3) | h4) | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkFixedBound (r p : ℕ) : Bool :=
  (List.range r).all fun u =>
    if u == 0 then true
    else if r % u == 0 && u % p == r % p then
      r + (p * p - 1) * u < p * (p * r - 262144)
    else true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma checkFixedBound_4725_59 : checkFixedBound 4725 59 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma checkFixedBound_7371_37 : checkFixedBound 7371 37 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma checkFixedBound_7425_37 : checkFixedBound 7425 37 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma checkFixedBound_14175_19 : checkFixedBound 14175 19 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma fixedBound_of_check {r p : ℕ} (h : checkFixedBound r p = true) :
    ∀ u, u ∣ r → u < r → u % p = r % p → r + (p ^ 2 - 1) * u < p * (p * r - 262144) := by
  intro u hu hlt hmod
  have hmem := List.all_eq_true.mp h u (List.mem_range.mpr hlt)
  have hu0 : u ≠ 0 := by intro h0; subst h0; rw [zero_dvd_iff] at hu; omega
  have hmod_u : r % u = 0 := Nat.mod_eq_zero_of_dvd hu
  simp only [beq_iff_eq, hu0, ↓reduceIte, hmod_u, hmod] at hmem
  simpa [sq] using hmem

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma elim_prime_index_pair
    (G : Type) [Group G] [Finite G]
    {r p : ℕ}
    (hp : p.Prime)
    (hcop_pr : Nat.Coprime p r)
    (hGcard : Nat.card G = p * r)
    (hdiff : Nat.card G = classNum G + 262144)
    (hCop : Nat.Coprime (Nat.card G) (classNum G))
    (hH : Subgroup G) (S : Type) [Group S] [Finite S] (f : hH →* S)
    (hHsn : hH.IsSubnormal) (hfsurj : Function.Surjective f)
    (hSsimp : IsSimpleGroup S) (hSnonab : ∃ a b : S, a * b ≠ b * a)
    (hScard : Nat.card S = r)
    (hfixed : ∀ u, u ∣ r → u < r → u % p = r % p → r + (p ^ 2 - 1) * u < p * (p * r - 262144))
    (hCentralFactor : ∀ (X : Type) [Group X] [Finite X] (Z₀ : Subgroup X),
      Z₀ ≤ Subgroup.center X → Z₀ ⊓ commutator X = ⊥ → Nat.card Z₀ ∣ classNum X)
    (hPrimeIndexCoprime : ∀ (X : Type) [Group X] [Finite X] (Y C : Subgroup X) [Y.Normal] (q : ℕ),
      q.Prime → Y.index = q → Nat.Coprime q (Nat.card Y) → Y.IsComplement' C →
      q * classNum X = classNum Y + (q ^ 2 - 1) * classNum ((Subgroup.centralizer (C : Set X)).subgroupOf Y)) :
    False := by
  have hr_pos : 0 < r := hScard ▸ Nat.card_pos
  have hS_dvd_H : r ∣ Nat.card hH := by
    have hker : Nat.card f.ker * f.ker.index = Nat.card hH := f.ker.card_mul_index
    have hidx : f.ker.index = r := by
      rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hfsurj).toEquiv, hScard]
    rw [hidx] at hker
    exact ⟨Nat.card f.ker, by rw [mul_comm, hker]⟩
  have hH_dvd_G : Nat.card hH ∣ p * r := hGcard ▸ Subgroup.card_subgroup_dvd_card hH
  obtain ⟨t, ht⟩ := hS_dvd_H
  have ht_dvd_p : t ∣ p := by
    obtain ⟨u, hu⟩ := hH_dvd_G
    refine ⟨u, ?_⟩
    have h1 : r * (t * u) = r * p := by
      calc r * (t * u) = r * t * u := by ring
        _ = Nat.card hH * u := by rw [← ht]
        _ = p * r := hu.symm
        _ = r * p := mul_comm p r
    exact (mul_left_cancel₀ hr_pos.ne' h1).symm
  rcases hp.eq_one_or_self_of_dvd t ht_dvd_p with ht1 | htp
  · 
    rw [ht1, mul_one] at ht
    have hHidx : hH.index = p := by
      have hmul := hH.card_mul_index
      rw [ht, hGcard, mul_comm p r] at hmul
      exact mul_left_cancel₀ hr_pos.ne' hmul
    have hHnorm : hH.Normal := isSubnormal_normal_of_index_prime hHsn (hHidx ▸ hp)
    have : hH.Normal := hHnorm
    have hcop_H : Nat.Coprime (Nat.card hH) hH.index := by rw [ht, hHidx]; exact hcop_pr.symm
    obtain ⟨C, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop_H
    have hCcard : Nat.card C = p := by
      have := hcomp.symm.index_eq_card
      rw [hHidx] at this
      exact this.symm
    have : Fact p.Prime := ⟨hp⟩
    have : IsCyclic C := isCyclic_of_prime_card hCcard
    have hCcomm : IsMulCommutative C := inferInstance
    by_cases hcent : C ≤ Subgroup.centralizer (hH : Set G)
    · have hC_le_center : C ≤ Subgroup.center G := by
        intro c hc
        rw [Subgroup.mem_center_iff]
        intro g
        obtain ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy⟩ := hcomp.2 g
        rw [← hxy]
        have hcx : x * c = c * x := Subgroup.mem_centralizer_iff.mp (hcent hc) x hx
        have hcy : y * c = c * y := congrArg Subtype.val (hCcomm.is_comm.comm ⟨y, hy⟩ ⟨c, hc⟩)
        calc x * y * c = x * (y * c) := by rw [mul_assoc]
          _ = x * (c * y) := by rw [hcy]
          _ = (x * c) * y := by rw [mul_assoc]
          _ = (c * x) * y := by rw [hcx]
          _ = c * (x * y) := by rw [mul_assoc]
      exact not_central_complement G hCop hCentralFactor C hH hC_le_center hcomp.symm
        (hCcard.symm ▸ hp.one_lt)
    · set U : Subgroup hH := (Subgroup.centralizer (C : Set G)).subgroupOf hH
      set u := Nat.card U
      have hu_dvd : u ∣ r := ht ▸ Subgroup.card_subgroup_dvd_card U
      have hu_lt : u < r := by
        have hle : u ≤ r := Nat.le_of_dvd hr_pos hu_dvd
        refine lt_of_le_of_ne hle fun heq => hcent ?_
        have hUtop : U = ⊤ := subgroup_eq_top_of_card_eq (by rw [ht]; exact heq)
        intro c hc
        rw [Subgroup.mem_centralizer_iff]
        intro x hx
        have hxU : (⟨x, hx⟩ : hH) ∈ U := hUtop ▸ Subgroup.mem_top _
        exact (Subgroup.mem_centralizer_iff.mp hxU c hc).symm
      have hu_mod : u % p = r % p := by
        let : MulAction C hH :=
          { smul := fun c x => ⟨c.1 * x.1 * c.1⁻¹, hHnorm.conj_mem x.1 x.2 c.1⟩
            one_smul := fun x => by ext; change (1 : G) * x.1 * (1 : G)⁻¹ = x.1; group
            mul_smul := fun c1 c2 x => by ext; change (c1.1 * c2.1) * x.1 * (c1.1 * c2.1)⁻¹ = c1.1 * (c2.1 * x.1 * c2.1⁻¹) * c1.1⁻¹; group }
        have hCpgrp : IsPGroup p C := IsPGroup.of_card (hCcard.trans (pow_one p).symm)
        have hmod := hCpgrp.card_modEq_card_fixedPoints hH
        have hfix_card : Nat.card (MulAction.fixedPoints C hH) = u := by
          refine Nat.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨x, by
                rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
                intro c hc
                have h1 : (⟨c, hc⟩ : C) • x = x := hx ⟨c, hc⟩
                have h2 : c * x.1 * c⁻¹ = x.1 := congrArg Subtype.val h1
                calc c * x.1 = c * x.1 * c⁻¹ * c := by group
                  _ = x.1 * c := by rw [h2]⟩
              invFun := fun ⟨x, hx⟩ => ⟨x, fun c => by
                ext
                change c.1 * x.1 * c.1⁻¹ = x.1
                have h1 : c.1 * x.1 = x.1 * c.1 := Subgroup.mem_centralizer_iff.mp hx c.1 c.2
                rw [h1]; group⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
        rw [ht, hfix_card] at hmod
        exact hmod.symm
      have hform := hPrimeIndexCoprime G hH C p hp hHidx (ht.symm ▸ hcop_pr) hcomp
      have hkH : classNum hH ≤ r := ht ▸ solv_classNum_le_card hH
      have hkU : classNum U ≤ u := solv_classNum_le_card U
      have hbound : p * classNum G ≤ r + (p ^ 2 - 1) * u := by
        rw [hform]
        exact Nat.add_le_add hkH (Nat.mul_le_mul_left _ hkU)
      have hkG_eq : classNum G = p * r - 262144 := by omega
      rw [hkG_eq] at hbound
      have hlt := hfixed u hu_dvd hu_lt hu_mod
      omega
  · 
    have hHtop : hH = ⊤ := subgroup_eq_top_of_card_eq (by rw [ht, htp, hGcard, mul_comm])
    let g : G →* S := f.comp
      { toFun := fun x => ⟨x, hHtop ▸ Subgroup.mem_top x⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hgsurj : Function.Surjective g := by
      intro s
      obtain ⟨⟨x, _⟩, rfl⟩ := hfsurj s
      exact ⟨x, rfl⟩
    set N : Subgroup G := g.ker
    have : N.Normal := g.normal_ker
    have hNidx : N.index = r := by
      rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective g hgsurj).toEquiv, hScard]
    have hNcard : Nat.card N = p := by
      have hmul := N.card_mul_index
      rw [hNidx, hGcard] at hmul
      exact mul_right_cancel₀ hr_pos.ne' hmul
    have : Fact p.Prime := ⟨hp⟩
    have hNcyc : IsCyclic N := isCyclic_of_prime_card hNcard
    have hAutComm : ∀ φ ψ : MulAut N, φ * ψ = ψ * φ := by
      intro φ ψ
      let e := IsCyclic.mulAutMulEquiv N
      exact e.injective (by rw [map_mul, map_mul, mul_comm])
    let act : G →* MulAut N :=
      { toFun := fun x =>
          { toFun := fun y => ⟨x * y.1 * x⁻¹, g.normal_ker.conj_mem y.1 y.2 x⟩
            invFun := fun y => ⟨x⁻¹ * y.1 * x, by
              show g (x⁻¹ * y.1 * x) = 1
              simp [MonoidHom.mem_ker.mp y.2]⟩
            left_inv := fun y => by ext; change x⁻¹ * (x * y.1 * x⁻¹) * x = y.1; group
            right_inv := fun y => by ext; change x * (x⁻¹ * y.1 * x) * x⁻¹ = y.1; group
            map_mul' := fun y1 y2 => by
              ext; change x * (y1.1 * y2.1) * x⁻¹ = (x * y1.1 * x⁻¹) * (x * y2.1 * x⁻¹); group }
        map_one' := by ext y; simp
        map_mul' := fun x1 x2 => by
          ext y; change (x1 * x2) * y.1 * (x1 * x2)⁻¹ = x1 * (x2 * y.1 * x2⁻¹) * x1⁻¹; group }
    have hN_le_actker : N ≤ act.ker := by
      intro x hx
      rw [MonoidHom.mem_ker]
      ext y
      change x * y.1 * x⁻¹ = y.1
      have : IsMulCommutative N := inferInstance
      have hcomm : x * y.1 = y.1 * x :=
        congrArg Subtype.val ((inferInstance : IsMulCommutative N).is_comm.comm ⟨x, hx⟩ y)
      rw [hcomm]; group
    let actQ : G ⧸ N →* MulAut N := QuotientGroup.lift N act hN_le_actker
    let actS : S →* MulAut N :=
      actQ.comp (QuotientGroup.quotientKerEquivOfSurjective g hgsurj).symm.toMonoidHom
    have hactS_top : actS.ker = ⊤ := by
      rcases actS.normal_ker.eq_bot_or_eq_top with hbot | htop
      · exfalso
        have hinj : Function.Injective actS := (MonoidHom.ker_eq_bot_iff actS).mp hbot
        obtain ⟨a, b, hab⟩ := hSnonab
        exact hab (hinj (by rw [map_mul, map_mul, hAutComm]))
      · exact htop
    have hN_le_center : N ≤ Subgroup.center G := by
      intro y hy
      rw [Subgroup.mem_center_iff]
      intro x
      have hxS : g x ∈ actS.ker := hactS_top ▸ Subgroup.mem_top _
      have h1 : actS (g x) = 1 := MonoidHom.mem_ker.mp hxS
      have h2 : act x = 1 := by
        have heq : (QuotientGroup.quotientKerEquivOfSurjective g hgsurj).symm (g x) =
            QuotientGroup.mk' N x := by
          apply (QuotientGroup.quotientKerEquivOfSurjective g hgsurj).injective
          rw [MulEquiv.apply_symm_apply]
          rfl
        simpa [actS, actQ, heq] using h1
      have h3 : (act x ⟨y, hy⟩).1 = y := by rw [h2]; rfl
      change x * y * x⁻¹ = y at h3
      calc x * y = x * y * x⁻¹ * x := by group
        _ = y * x := by rw [h3]
    have hcop_N : Nat.Coprime (Nat.card N) N.index := by rw [hNcard, hNidx]; exact hcop_pr
    obtain ⟨K, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop_N
    exact not_central_complement G hCop hCentralFactor N K hN_le_center hcomp
      (hNcard.symm ▸ hp.one_lt)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma sylow19_divisors_14175 :
    ∀ d, d ∣ 14175 → d % 19 = 1 → d = 1 ∨ d = 14175 := by
  have hcheck : (List.range 14176).all (fun d =>
      if d == 0 then true
      else if 14175 % d == 0 && d % 19 == 1 then d == 1 || d == 14175
      else true) = true := by decide +kernel
  intro d hd hmod
  have hd_le : d ≤ 14175 := Nat.le_of_dvd (by norm_num) hd
  have hd0 : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd; omega
  have hmem := List.all_eq_true.mp hcheck d (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq, hd0, ↓reduceIte, Nat.mod_eq_zero_of_dvd hd, hmod] at hmem
  simpa using hmem

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma elim_pair_4725_57
    (G : Type) [Group G] [Finite G]
    (hGcard : Nat.card G = 269325)
    (hkG : classNum G = 7181)
    (hns : ¬ Group.IsSolvable G)
    (hCop : Nat.Coprime (Nat.card G) (classNum G))
    (hSimpleOrders : ∀ (H : Subgroup G) (S : Type) [Group S] [Finite S] (f : H →* S),
      Function.Surjective f → IsSimpleGroup S → (∃ a b : S, a * b ≠ b * a) →
      Nat.card S = 4725 ∨ Nat.card S = 14175)
    (hBurnsideClass : ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S →
      (∃ a b : S, a * b ≠ b * a) →
      ∀ (x : S), x ≠ 1 → ∀ p i, p.Prime → Nat.card (ConjClasses.mk x).carrier ≠ p ^ i)
    (hSectionMono : ∀ (X : Type) [Group X] [Finite X] (H : Subgroup X)
      (Q : Type) [Group Q] [Finite Q] (f : H →* Q),
      Function.Surjective f → classNum X * Nat.card Q ≤ classNum Q * Nat.card X)
    (hCentralFactor : ∀ (X : Type) [Group X] [Finite X] (Z₀ : Subgroup X),
      Z₀ ≤ Subgroup.center X → Z₀ ⊓ commutator X = ⊥ → Nat.card Z₀ ∣ classNum X)
    (hSingleFree : ∀ (X : Type) [Group X] [Finite X] (P H : Subgroup X) [P.Normal],
      P.IsComplement' H → Nat.Coprime (Nat.card P) (Nat.card H) → IsMulCommutative P →
      let A : Subgroup H := (Subgroup.centralizer (P : Set X)).subgroupOf H
      (∀ h : H, h ∉ A → ∀ x ∈ P, (h : X) * x * (h : X)⁻¹ = x → x = 1) →
      IsCyclic (H ⧸ A) →
      A.index * classNum X = A.index * classNum H + (Nat.card P - 1) * classNum A) :
    False := by
  have hp19 : Nat.Prime 19 := by norm_num
  have : Fact (Nat.Prime 19) := ⟨hp19⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 19 G))
  have hfac19 : (Nat.card G).factorization 19 = 1 := by
    rw [hGcard]
    have h269 : (269325 : ℕ) = 19 ^ 1 * 14175 := by norm_num
    rw [h269, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      hp19.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ (19 ∣ 14175)), add_zero]
  have hPcard : ∀ Q : Sylow 19 G, Nat.card Q = 19 := fun Q => by
    rw [Q.card_eq_multiplicity, hfac19, pow_one]
  have hPidx : P.index = 14175 := by
    have hmul := (P : Subgroup G).card_mul_index
    rw [hPcard P, hGcard] at hmul; omega
  have hs_dvd : Nat.card (Sylow 19 G) ∣ 14175 := hPidx ▸ P.card_dvd_index
  have hs_mod : Nat.card (Sylow 19 G) % 19 = 1 := by
    have h := card_sylow_modEq_one 19 G
    rw [Nat.ModEq] at h; simpa using h
  rcases sylow19_divisors_14175 _ hs_dvd hs_mod with hs1 | hs14175
  · 
    have : Subsingleton (Sylow 19 G) := (Nat.card_eq_one_iff_unique.mp hs1).1
    have hPnorm : (P : Subgroup G).Normal := P.normal_of_subsingleton
    have : (P : Subgroup G).Normal := hPnorm
    have hcop_P : Nat.Coprime (Nat.card (P : Subgroup G)) (P : Subgroup G).index := by
      rw [hPcard P, hPidx]; norm_num
    obtain ⟨H, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop_P
    have hHcard : Nat.card H = 14175 := by
      have := hcomp.symm.index_eq_card
      rw [hPidx] at this; exact this.symm
    have hPcyc : IsCyclic (P : Subgroup G) := isCyclic_of_prime_card (hPcard P)
    have hPcomm : IsMulCommutative (P : Subgroup G) := inferInstance
    have hHns : ¬ Group.IsSolvable H := by
      intro hHsolv
      have : Group.IsSolvable (P : Subgroup G) := Group.isSolvable_of_comm fun a b => hPcomm.is_comm.comm a b
      have : Group.IsSolvable (G ⧸ (P : Subgroup G)) :=
        Group.isSolvable_of_surjective (f := hcomp.symm.QuotientMulEquiv.symm.toMonoidHom)
          hcomp.symm.QuotientMulEquiv.symm.surjective
      exact hns (Group.isSolvable_of_subgroup_quotient (P : Subgroup G))
    set A : Subgroup H := (Subgroup.centralizer ((P : Subgroup G) : Set G)).subgroupOf H
    let φ : H →* MulAut (P : Subgroup G) :=
      { toFun := fun h =>
          { toFun := fun x => ⟨h.1 * x.1 * h.1⁻¹, hPnorm.conj_mem x.1 x.2 h.1⟩
            invFun := fun x => ⟨h.1⁻¹ * x.1 * h.1, by
              have hc := hPnorm.conj_mem x.1 x.2 h.1⁻¹
              simpa [inv_inv] using hc⟩
            left_inv := fun x => by ext; change h.1⁻¹ * (h.1 * x.1 * h.1⁻¹) * h.1 = x.1; group
            right_inv := fun x => by ext; change h.1 * (h.1⁻¹ * x.1 * h.1) * h.1⁻¹ = x.1; group
            map_mul' := fun x1 x2 => by
              ext; change h.1 * (x1.1 * x2.1) * h.1⁻¹ = (h.1 * x1.1 * h.1⁻¹) * (h.1 * x2.1 * h.1⁻¹); group }
        map_one' := by ext x; simp
        map_mul' := fun h1 h2 => by
          ext x; change (h1.1 * h2.1) * x.1 * (h1.1 * h2.1)⁻¹ = h1.1 * (h2.1 * x.1 * h2.1⁻¹) * h1.1⁻¹; group }
    have hφker : φ.ker = A := by
      ext h
      simp only [MonoidHom.mem_ker, A, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
      constructor
      · intro h1 x hx
        have h2 : h.1 * x * h.1⁻¹ = x := congrArg Subtype.val (by rw [h1]; rfl : φ h ⟨x, hx⟩ = ⟨x, hx⟩)
        calc x * h.1 = h.1 * x * h.1⁻¹ * h.1 := by rw [h2]
          _ = h.1 * x := by group
      · intro h1
        ext x
        change h.1 * x.1 * h.1⁻¹ = x.1
        rw [← h1 x.1 x.2]; group
    have hAne_top : A ≠ ⊤ := by
      intro htop
      have hP_le_center : (P : Subgroup G) ≤ Subgroup.center G := by
        intro x hx
        rw [Subgroup.mem_center_iff]
        intro g
        obtain ⟨⟨⟨p1, hp1⟩, ⟨h1, hh1⟩⟩, hph⟩ := hcomp.2 g
        rw [← hph]
        have h1A : (⟨h1, hh1⟩ : H) ∈ A := htop ▸ Subgroup.mem_top _
        have hx_h1 : x * h1 = h1 * x := Subgroup.mem_centralizer_iff.mp h1A x hx
        have hx_p1 : p1 * x = x * p1 := congrArg Subtype.val (hPcomm.is_comm.comm ⟨p1, hp1⟩ ⟨x, hx⟩)
        calc p1 * h1 * x = p1 * (h1 * x) := by rw [mul_assoc]
          _ = p1 * (x * h1) := by rw [← hx_h1]
          _ = (p1 * x) * h1 := by rw [mul_assoc]
          _ = (x * p1) * h1 := by rw [hx_p1]
          _ = x * (p1 * h1) := by rw [mul_assoc]
      exact not_central_complement G hCop hCentralFactor (P : Subgroup G) H hP_le_center hcomp
        (by rw [hPcard P]; norm_num)
    have hAutCard : Nat.card (MulAut (P : Subgroup G)) = 18 := by
      rw [hPcyc.card_mulAut, hPcard P, Nat.totient_prime hp19]
    have hAutCyc : IsCyclic (MulAut (P : Subgroup G)) := by
      have hp_card : (Nat.card (P : Subgroup G)).Prime := (hPcard P).symm ▸ hp19
      have hzc : IsCyclic (ZMod (Nat.card (P : Subgroup G)))ˣ := ZMod.isCyclic_units_prime hp_card
      let e := IsCyclic.mulAutMulEquiv (P : Subgroup G)
      exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
    have hHA_inj : Function.Injective (QuotientGroup.kerLift φ) := QuotientGroup.kerLift_injective φ
    have hHA_equiv : (H ⧸ A) ≃* (H ⧸ φ.ker) := QuotientGroup.quotientMulEquivOfEq hφker.symm
    have hHA_emb : Function.Injective ((QuotientGroup.kerLift φ).comp hHA_equiv.toMonoidHom) :=
      hHA_inj.comp hHA_equiv.injective
    have hHA_cyc : IsCyclic (H ⧸ A) := by
      let ψ := (QuotientGroup.kerLift φ).comp hHA_equiv.toMonoidHom
      have : IsCyclic ψ.range := inferInstance
      let eR : (H ⧸ A) ≃* ψ.range := MulEquiv.ofBijective ψ.rangeRestrict
        ⟨fun a b h => hHA_emb (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
      exact isCyclic_of_surjective eR.symm.toMonoidHom eR.symm.surjective
    have hHA_comm : ∀ a b : H ⧸ A, a * b = b * a := fun a b =>
      (inferInstance : IsMulCommutative (H ⧸ A)).is_comm.comm a b
    have hHA_dvd18 : Nat.card (H ⧸ A) ∣ 18 := by
      rw [← hAutCard]
      exact Subgroup.card_dvd_of_injective _ hHA_emb
    have hH_not_simp : ¬ IsSimpleGroup H := by
      intro hHsimp
      have hAnorm : A.Normal := inferInstance
      rcases hAnorm.eq_bot_or_eq_top with hbot | htop
      · have hcard_HA : Nat.card (H ⧸ A) = 14175 := by
          rw [hbot, ← Subgroup.index_eq_card, Subgroup.index_bot, hHcard]
        rw [hcard_HA] at hHA_dvd18
        have := Nat.le_of_dvd (by norm_num) hHA_dvd18
        omega
      · exact hAne_top htop
    obtain ⟨L, S', hS'G, hS'fin, f, hLsn, hfsurj, hS'simp, hS'nonab⟩ :=
      exists_subnormal_nonabelian_simple_section H hHns
    have hS'ord : Nat.card S' = 4725 ∨ Nat.card S' = 14175 := by
      let LG : Subgroup G := L.map H.subtype
      let eL := (Subgroup.equivMapOfInjective L H.subtype H.subtype_injective).symm
      exact hSimpleOrders LG S' (f.comp eL.toMonoidHom) (hfsurj.comp eL.surjective) hS'simp hS'nonab
    have hS'card : Nat.card S' = 4725 := by
      rcases hS'ord with h4725 | h14175
      · exact h4725
      · exfalso
        have hS'_dvd_L : 14175 ∣ Nat.card L := by
          have h1 := f.ker.card_mul_index
          have h2 : f.ker.index = 14175 := by
            rw [Subgroup.index_eq_card,
              Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hfsurj).toEquiv, h14175]
          rw [h2] at h1
          exact ⟨Nat.card f.ker, by rw [mul_comm, h1]⟩
        have hL_le : Nat.card L ≤ 14175 := hHcard ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card L)
        have hL_eq : Nat.card L = 14175 := le_antisymm hL_le (Nat.le_of_dvd Nat.card_pos hS'_dvd_L)
        have hLtop : L = ⊤ := subgroup_eq_top_of_card_eq (hL_eq.trans hHcard.symm)
        let g : H →* S' := f.comp
          { toFun := fun x => ⟨x, hLtop ▸ Subgroup.mem_top x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
        have hgsurj : Function.Surjective g := fun s => by
          obtain ⟨⟨x, _⟩, rfl⟩ := hfsurj s; exact ⟨x, rfl⟩
        have := Fintype.ofFinite H
        have := Fintype.ofFinite S'
        have hgbij : Function.Bijective g :=
          (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hgsurj, by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hHcard, h14175]⟩
        exact hH_not_simp (isSimpleGroup_of_mulEquiv (MulEquiv.ofBijective g hgbij).symm hS'simp)
    have hA_props : A.index = 3 ∧ Nonempty (A ≃* S') := by
      have hS'_dvd_L : 4725 ∣ Nat.card L := by
        have h1 := f.ker.card_mul_index
        have h2 : f.ker.index = 4725 := by
          rw [Subgroup.index_eq_card,
            Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hfsurj).toEquiv, hS'card]
        rw [h2] at h1
        exact ⟨Nat.card f.ker, by rw [mul_comm, h1]⟩
      have hL_dvd_H : Nat.card L ∣ 3 * 4725 := by
        have : 3 * 4725 = Nat.card H := by omega
        rw [this]; exact Subgroup.card_subgroup_dvd_card L
      obtain ⟨t, ht⟩ := hS'_dvd_L
      have ht_dvd3 : t ∣ 3 := by
        obtain ⟨u, hu⟩ := hL_dvd_H
        refine ⟨u, ?_⟩
        have h1 : 4725 * (t * u) = 4725 * 3 := by
          calc 4725 * (t * u) = 4725 * t * u := by ring
            _ = Nat.card L * u := by rw [← ht]
            _ = 3 * 4725 := hu.symm
            _ = 4725 * 3 := by ring
        exact (mul_left_cancel₀ (by norm_num : (4725 : ℕ) ≠ 0) h1).symm
      rcases Nat.prime_three.eq_one_or_self_of_dvd t ht_dvd3 with rfl | rfl
      · simp only [mul_one] at ht
        have hLidx : L.index = 3 := by
          have h1 := L.card_mul_index; rw [ht, hHcard] at h1; omega
        have hfbij : Function.Bijective f := by
          have := Fintype.ofFinite L; have := Fintype.ofFinite S'
          exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hfsurj, by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ht, hS'card]⟩
        let eLS : L ≃* S' := MulEquiv.ofBijective f hfbij
        have : IsSimpleGroup L := isSimpleGroup_of_mulEquiv eLS.symm hS'simp
        let ψL : L →* H ⧸ A := (QuotientGroup.mk' A).comp L.subtype
        have hψL_top : ψL.ker = ⊤ := by
          rcases ψL.normal_ker.eq_bot_or_eq_top with hbot | htop
          · exfalso
            have hinj := (MonoidHom.ker_eq_bot_iff ψL).mp hbot
            obtain ⟨a, b, hab⟩ := hS'nonab
            exact hab (eLS.symm.injective (by
              have : eLS.symm a * eLS.symm b = eLS.symm b * eLS.symm a :=
                hinj (by rw [map_mul, map_mul, hHA_comm])
              simpa [map_mul] using this))
          · exact htop
        have hL_le_A : L ≤ A := by
          intro x hx
          have h1 : (⟨x, hx⟩ : L) ∈ ψL.ker := hψL_top ▸ Subgroup.mem_top _
          exact (QuotientGroup.eq_one_iff x).mp (MonoidHom.mem_ker.mp h1)
        have hAdvd3 : A.index ∣ 3 := hLidx ▸ Subgroup.index_dvd_of_le hL_le_A
        have hAne1 : A.index ≠ 1 := fun h1 => hAne_top (Subgroup.index_eq_one.mp h1)
        have hAidx : A.index = 3 := (Nat.prime_three.eq_one_or_self_of_dvd _ hAdvd3).resolve_left hAne1
        have hAeqL : A = L := by
          have hAcard : Nat.card A = 4725 := by have := A.card_mul_index; rw [hAidx, hHcard] at this; omega
          exact (subgroup_eq_of_le_of_card_eq hL_le_A (by rw [ht, hAcard])).symm
        exact ⟨hAidx, ⟨(MulEquiv.subgroupCongr hAeqL).trans eLS⟩⟩
      · have hLtop : L = ⊤ := subgroup_eq_top_of_card_eq (by rw [ht, hHcard])
        let g : H →* S' := f.comp
          { toFun := fun x => ⟨x, hLtop ▸ Subgroup.mem_top x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
        have hgsurj : Function.Surjective g := fun s => by
          obtain ⟨⟨x, _⟩, rfl⟩ := hfsurj s; exact ⟨x, rfl⟩
        have hAmap_norm : (A.map g).Normal := subgroup_normal_map_of_surjective A g hgsurj
        rcases hAmap_norm.eq_bot_or_eq_top with hbot | htop
        · exfalso
          have hA_le_ker : A ≤ g.ker := by
            intro x hx
            have : g x ∈ (⊥ : Subgroup S') := hbot ▸ Subgroup.mem_map_of_mem g hx
            exact Subgroup.mem_bot.mp this
          have hker_card : Nat.card g.ker = 3 := by
            have h1 := g.ker.card_mul_index
            have h2 : g.ker.index = 4725 := by
              rw [Subgroup.index_eq_card,
                Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective g hgsurj).toEquiv, hS'card]
            rw [h2, hHcard] at h1; omega
          have hA_le3 : Nat.card A ≤ 3 :=
            hker_card ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hA_le_ker)
          have hHA_le18 : Nat.card (H ⧸ A) ≤ 18 := Nat.le_of_dvd (by norm_num) hHA_dvd18
          have hmul : Nat.card A * Nat.card (H ⧸ A) = 14175 := by
            rw [← Subgroup.index_eq_card, A.card_mul_index, hHcard]
          nlinarith
        · let gA : A →* S' := g.comp A.subtype
          have hgAsurj : Function.Surjective gA := by
            intro s
            have hs : s ∈ A.map g := htop ▸ Subgroup.mem_top s
            obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hs
            exact ⟨⟨x, hx⟩, rfl⟩
          have h4725_dvd_A : 4725 ∣ Nat.card A := by
            have h1 := gA.ker.card_mul_index
            have h2 : gA.ker.index = 4725 := by
              rw [Subgroup.index_eq_card,
                Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective gA hgAsurj).toEquiv, hS'card]
            rw [h2] at h1
            exact ⟨Nat.card gA.ker, by rw [mul_comm, h1]⟩
          have hA_lt : Nat.card A < 14175 := by
            have hmul := A.card_mul_index
            rw [hHcard] at hmul
            have hidx_gt1 : 1 < A.index := by
              have hpos : 0 < A.index := Subgroup.index_pos
              have hne1 : A.index ≠ 1 := fun h => hAne_top (Subgroup.index_eq_one.mp h)
              omega
            have hApos : 0 < Nat.card A := Nat.card_pos
            nlinarith
          have hA_dvd : Nat.card A ∣ 14175 := hHcard ▸ Subgroup.card_subgroup_dvd_card A
          obtain ⟨t, htA⟩ := h4725_dvd_A
          have htA_eq1 : t = 1 := by
            have : t < 3 := by omega
            have ht_dvd3 : t ∣ 3 := by
              obtain ⟨u, hu⟩ := hA_dvd
              refine ⟨u, ?_⟩
              have h1 : 4725 * (t * u) = 4725 * 3 := by
                calc 4725 * (t * u) = 4725 * t * u := by ring
                  _ = Nat.card A * u := by rw [← htA]
                  _ = 14175 := hu.symm
                  _ = 4725 * 3 := by ring
              exact (mul_left_cancel₀ (by norm_num : (4725 : ℕ) ≠ 0) h1).symm
            have : t ≠ 0 := by intro h0; rw [h0, mul_zero] at htA; have := Nat.card_pos (α := A); omega
            rcases Nat.prime_three.eq_one_or_self_of_dvd t ht_dvd3 with h1 | h3 <;> omega
          have hAcard : Nat.card A = 4725 := by omega
          have hAidx : A.index = 3 := by have := A.card_mul_index; rw [hAcard, hHcard] at this; omega
          have hgAbij : Function.Bijective gA := by
            have := Fintype.ofFinite A; have := Fintype.ofFinite S'
            exact (Fintype.bijective_iff_surjective_and_card gA).mpr ⟨hgAsurj, by
              rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hAcard, hS'card]⟩
          exact ⟨hAidx, ⟨MulEquiv.ofBijective gA hgAbij⟩⟩
    obtain ⟨hAidx, ⟨eAS⟩⟩ := hA_props
    have hAcard : Nat.card A = 4725 := by rw [Nat.card_congr eAS.toEquiv, hS'card]
    have : IsSimpleGroup A := isSimpleGroup_of_mulEquiv eAS.symm hS'simp
    have hAnonab : ∃ a b : A, a * b ≠ b * a := by
      obtain ⟨a, b, hab⟩ := hS'nonab
      exact ⟨eAS.symm a, eAS.symm b, fun h => hab (eAS.symm.injective (by simpa [map_mul] using h))⟩
    have hkA_le : classNum A ≤ 315 := by
      have h15 : 15 * classNum A ≤ 4725 + 15 - 1 := by
        rw [← hAcard]
        exact simple_nonabelian_classNum_bound fun x hx =>
          simple_nonabelian_card_conjClass_ge_15 (by rw [hAcard]; exact ⟨2362, by norm_num⟩)
            (hBurnsideClass A inferInstance hAnonab) hx
      omega
    have hkH_le : classNum H ≤ 3 * classNum A := by
      have hmono := hSectionMono H A A (MonoidHom.id A) Function.surjective_id
      rw [hAcard, hHcard] at hmono
      omega
    have hfreeP : ∀ h : H, h ∉ A → ∀ x ∈ (P : Subgroup G), (h : G) * x * (h : G)⁻¹ = x → x = 1 := by
      intro h hhA x hx hfix
      by_contra hx1
      have hPcard' : Nat.card (P : Subgroup G) = 19 := hPcard P
      have hzp_top : Subgroup.zpowers (⟨x, hx⟩ : (P : Subgroup G)) = ⊤ := by
        have hdvd := Subgroup.card_subgroup_dvd_card (Subgroup.zpowers (⟨x, hx⟩ : (P : Subgroup G)))
        rw [hPcard'] at hdvd
        have hne1 : Nat.card (Subgroup.zpowers (⟨x, hx⟩ : (P : Subgroup G))) ≠ 1 := by
          intro h1
          have hbot := Subgroup.card_eq_one.mp h1
          have hmem : (⟨x, hx⟩ : (P : Subgroup G)) ∈ (⊥ : Subgroup (P : Subgroup G)) :=
            hbot ▸ Subgroup.mem_zpowers _
          exact hx1 (congrArg Subtype.val (Subgroup.mem_bot.mp hmem))
        have hcard_zp : Nat.card (Subgroup.zpowers (⟨x, hx⟩ : (P : Subgroup G))) = 19 :=
          (hp19.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
        exact subgroup_eq_top_of_card_eq (hcard_zp.trans hPcard'.symm)
      apply hhA
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
      intro y hy
      have hy_zp : (⟨y, hy⟩ : (P : Subgroup G)) ∈ Subgroup.zpowers (⟨x, hx⟩ : (P : Subgroup G)) :=
        hzp_top ▸ Subgroup.mem_top _
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy_zp
      have hy_eq : y = x ^ k := by
        have := congrArg Subtype.val hk
        simpa using this.symm
      have hcomm_x : Commute x h.1 := by
        change x * h.1 = h.1 * x
        calc x * h.1 = h.1 * x * h.1⁻¹ * h.1 := by rw [hfix]
          _ = h.1 * x := by group
      rw [hy_eq]
      exact (hcomm_x.zpow_left k).eq
    have hEq7 := hSingleFree G (P : Subgroup G) H hcomp
      (by rw [hPcard P, hHcard]; norm_num) hPcomm hfreeP hHA_cyc
    change A.index * classNum G = A.index * classNum H + (Nat.card (P : Subgroup G) - 1) * classNum A at hEq7
    rw [hAidx, hkG, hPcard P] at hEq7
    omega
  · 
    have hselfnorm : ∀ Q : Sylow 19 G, Subgroup.normalizer ((Q : Subgroup G) : Set G) = (Q : Subgroup G) := by
      intro Q
      have hidx_N : (Subgroup.normalizer ((Q : Subgroup G) : Set G)).index = 14175 :=
        Q.card_eq_index_normalizer.symm.trans hs14175
      have hcard_N : Nat.card (Subgroup.normalizer ((Q : Subgroup G) : Set G)) = 19 := by
        have hmul := (Subgroup.normalizer ((Q : Subgroup G) : Set G)).card_mul_index
        rw [hidx_N, hGcard] at hmul; omega
      exact (subgroup_eq_of_le_of_card_eq Subgroup.le_normalizer (by rw [hPcard Q, hcard_N])).symm
    have hdisj : ∀ Q1 Q2 : Sylow 19 G, Q1 ≠ Q2 → (Q1 : Subgroup G) ⊓ (Q2 : Subgroup G) = ⊥ := by
      intro Q1 Q2 hne
      have hQ1card : Nat.card (Q1 : Subgroup G) = 19 := hPcard Q1
      have hdvd : Nat.card ((Q1 : Subgroup G) ⊓ (Q2 : Subgroup G) : Subgroup G) ∣ 19 := by
        have h1 := Subgroup.card_dvd_of_le (inf_le_left : (Q1 : Subgroup G) ⊓ (Q2 : Subgroup G) ≤ (Q1 : Subgroup G))
        rwa [hQ1card] at h1
      rcases hp19.eq_one_or_self_of_dvd _ hdvd with h1 | h19
      · exact Subgroup.card_eq_one.mp h1
      · exfalso
        have hle1 : (Q1 : Subgroup G) ⊓ (Q2 : Subgroup G) = (Q1 : Subgroup G) :=
          subgroup_eq_of_le_of_card_eq inf_le_left (by rw [h19, hQ1card])
        have hle2 : (Q1 : Subgroup G) ⊓ (Q2 : Subgroup G) = (Q2 : Subgroup G) :=
          subgroup_eq_of_le_of_card_eq inf_le_right (by rw [h19, hPcard Q2])
        exact hne (Sylow.ext (hle1.symm.trans hle2))
    have hcent_ord19 : ∀ (Q : Sylow 19 G) (x : G), x ∈ Q → x ≠ 1 →
        Subgroup.centralizer ({x} : Set G) = (Q : Subgroup G) := by
      intro Q x hx hx1
      have hQcard : Nat.card (Q : Subgroup G) = 19 := hPcard Q
      have : IsCyclic (Q : Subgroup G) := isCyclic_of_prime_card hQcard
      have hQcomm : IsMulCommutative (Q : Subgroup G) := inferInstance
      have hzp_eq : Subgroup.zpowers x = (Q : Subgroup G) := by
        have hle : Subgroup.zpowers x ≤ (Q : Subgroup G) := Subgroup.zpowers_le.mpr hx
        have hdvd : Nat.card (Subgroup.zpowers x) ∣ 19 := by
          have h1 := Subgroup.card_dvd_of_le hle
          rwa [hQcard] at h1
        have hne1 : Nat.card (Subgroup.zpowers x) ≠ 1 := fun h1 =>
          hx1 (Subgroup.mem_bot.mp (Subgroup.card_eq_one.mp h1 ▸ Subgroup.mem_zpowers x))
        have hcard19 : Nat.card (Subgroup.zpowers x) = 19 :=
          (hp19.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
        exact subgroup_eq_of_le_of_card_eq hle (by rw [hcard19, hQcard])
      apply le_antisymm
      · intro g hg
        rw [← hselfnorm Q]
        rw [Subgroup.mem_normalizer_iff]
        intro y
        rw [← hzp_eq]
        have hgx : g * x = x * g := (Subgroup.mem_centralizer_iff.mp hg x rfl).symm
        constructor <;> intro hy
        · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
          rw [Subgroup.mem_zpowers_iff]
          refine ⟨k, ?_⟩
          have hc : Commute g (x ^ k) := Commute.zpow_right hgx k
          exact (calc g * x ^ k * g⁻¹ = x ^ k * g * g⁻¹ := by rw [hc.eq]
            _ = x ^ k := by group).symm
        · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
          rw [Subgroup.mem_zpowers_iff]
          refine ⟨k, ?_⟩
          have hc : Commute g (x ^ k) := Commute.zpow_right hgx k
          calc x ^ k = g⁻¹ * (g * x ^ k) := by group
            _ = g⁻¹ * (x ^ k * g) := by rw [hc.eq]
            _ = g⁻¹ * (g * y * g⁻¹ * g) := by rw [hk]
            _ = y := by group
      · intro g hg
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact congrArg Subtype.val (hQcomm.is_comm.comm ⟨x, hx⟩ ⟨g, hg⟩)
    have hcenter_bot : Subgroup.center G = ⊥ := by
      have : Nontrivial (Sylow 19 G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨Q1, Q2, hQ12⟩ := exists_pair_ne (Sylow 19 G)
      have : Nontrivial Q1 := Finite.one_lt_card_iff_nontrivial.mp (by rw [hPcard Q1]; norm_num)
      have : Nontrivial Q2 := Finite.one_lt_card_iff_nontrivial.mp (by rw [hPcard Q2]; norm_num)
      obtain ⟨⟨x1, hx1⟩, hx1_ne⟩ := exists_ne (1 : Q1)
      obtain ⟨⟨x2, hx2⟩, hx2_ne⟩ := exists_ne (1 : Q2)
      have hx1' : x1 ≠ 1 := fun h => hx1_ne (Subtype.ext h)
      have hx2' : x2 ≠ 1 := fun h => hx2_ne (Subtype.ext h)
      rw [eq_bot_iff]
      intro z hz
      have hz1 : z ∈ (Q1 : Subgroup G) := by
        rw [← hcent_ord19 Q1 x1 hx1 hx1', Subgroup.mem_centralizer_iff]
        intro y hy; rw [Set.mem_singleton_iff.mp hy]
        exact Subgroup.mem_center_iff.mp hz x1
      have hz2 : z ∈ (Q2 : Subgroup G) := by
        rw [← hcent_ord19 Q2 x2 hx2 hx2', Subgroup.mem_centralizer_iff]
        intro y hy; rw [Set.mem_singleton_iff.mp hy]
        exact Subgroup.mem_center_iff.mp hz x2
      have : z ∈ (Q1 : Subgroup G) ⊓ (Q2 : Subgroup G) := ⟨hz1, hz2⟩
      rwa [hdisj Q1 Q2 hQ12] at this
    classical
    have := Fintype.ofFinite G
    have := Fintype.ofFinite (Sylow 19 G)
    let E : Finset G := Finset.univ.filter (fun g : G => orderOf g = 19)
    have hmemE_iff : ∀ g : G, g ∈ E ↔ ∃ Q : Sylow 19 G, g ∈ Q ∧ g ≠ 1 := by
      intro g
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hord
        have hpgrp : IsPGroup 19 (Subgroup.zpowers g) :=
          IsPGroup.of_card (by rw [Nat.card_zpowers, hord, pow_one])
        obtain ⟨Q, hQ⟩ := hpgrp.exists_le_sylow
        refine ⟨Q, hQ (Subgroup.mem_zpowers g), fun h1 => by rw [h1, orderOf_one] at hord; omega⟩
      · rintro ⟨Q, hgQ, hg1⟩
        have hdvd : orderOf g ∣ 19 := by
          have h1 := orderOf_dvd_natCard (⟨g, hgQ⟩ : (Q : Subgroup G))
          rw [← Subgroup.orderOf_coe (⟨g, hgQ⟩ : (Q : Subgroup G)), hPcard Q] at h1
          exact h1
        exact (hp19.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h1 => hg1 (orderOf_eq_one_iff.mp h1))
    have hE_card : E.card = 18 * 14175 := by
      let f_emb : (Σ Q : Sylow 19 G, { x : Q // x ≠ 1 }) → G := fun p => p.2.1.1
      have hf_inj : Function.Injective f_emb := by
        rintro ⟨Q1, ⟨x1, hx1⟩⟩ ⟨Q2, ⟨x2, hx2⟩⟩ heq
        have hval : x1.1 = x2.1 := heq
        have hQeq : Q1 = Q2 := by
          by_contra hne
          have hmem : x1.1 ∈ (Q1 : Subgroup G) ⊓ (Q2 : Subgroup G) := ⟨x1.2, hval ▸ x2.2⟩
          rw [hdisj Q1 Q2 hne, Subgroup.mem_bot] at hmem
          exact hx1 (Subtype.ext hmem)
        subst hQeq
        congr 1
        exact Subtype.ext (Subtype.ext hval)
      have hrange : (Finset.univ.image f_emb) = E := by
        ext g
        simp only [Finset.mem_image, Finset.mem_univ, true_and, hmemE_iff]
        constructor
        · rintro ⟨⟨Q, ⟨⟨x, hxQ⟩, hx1⟩⟩, rfl⟩
          exact ⟨Q, hxQ, fun h => hx1 (Subtype.ext h)⟩
        · rintro ⟨Q, hgQ, hg1⟩
          exact ⟨⟨Q, ⟨⟨g, hgQ⟩, fun h => hg1 (congrArg Subtype.val h)⟩⟩, rfl⟩
      rw [← hrange, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_sigma]
      have hfib : ∀ Q : Sylow 19 G, Fintype.card { x : Q // x ≠ 1 } = 18 := by
        intro Q
        have h1 : Fintype.card { x : Q // x = 1 } = 1 := Fintype.card_unique
        rw [Fintype.card_subtype_compl, h1, ← Nat.card_eq_fintype_card]
        change Nat.card (Q : Subgroup G) - 1 = 18
        rw [hPcard Q]
      simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, hs14175]
    let C_E : Finset (ConjClasses G) := Finset.univ.filter (fun C => ∃ g ∈ E, ConjClasses.mk g = C)
    let C_rest : Finset (ConjClasses G) := (Finset.univ.erase (ConjClasses.mk (1 : G))) \ C_E
    have h1_not_CE : ConjClasses.mk (1 : G) ∉ C_E := by
      simp only [C_E, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
      intro g hg hmk
      have hg1 : g = 1 := by
        rw [ConjClasses.mk_eq_mk_iff_isConj] at hmk
        exact isConj_one_right.mp hmk.symm
      rw [hmemE_iff] at hg
      obtain ⟨_, _, hne⟩ := hg
      exact hne hg1
    have hclass_split : Fintype.card (ConjClasses G) = 1 + C_E.card + C_rest.card := by
      have hsub : C_E ⊆ Finset.univ.erase (ConjClasses.mk (1 : G)) := fun C hC =>
        Finset.mem_erase.mpr ⟨fun h => h1_not_CE (h ▸ hC), Finset.mem_univ C⟩
      have h1 : C_rest.card = (Finset.univ.erase (ConjClasses.mk (1 : G))).card - C_E.card :=
        Finset.card_sdiff_of_subset hsub
      have h2 : (Finset.univ.erase (ConjClasses.mk (1 : G))).card = Fintype.card (ConjClasses G) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have h3 : 1 ≤ Fintype.card (ConjClasses G) := Fintype.card_pos
      have h4 : C_E.card ≤ (Finset.univ.erase (ConjClasses.mk (1 : G))).card := Finset.card_le_card hsub
      omega
    have hCE_each : ∀ C ∈ C_E, C.carrier.toFinset.card = 14175 := by
      intro C hC
      simp only [C_E, Finset.mem_filter, Finset.mem_univ, true_and] at hC
      obtain ⟨g, hgE, rfl⟩ := hC
      obtain ⟨Q, hgQ, hg1⟩ := (hmemE_iff g).mp hgE
      have hmul := card_conjClass_mul_card_centralizer g
      rw [hcent_ord19 Q g hgQ hg1, hPcard Q, hGcard] at hmul
      have hcard : Nat.card (ConjClasses.mk g).carrier = 14175 := by omega
      simpa [Nat.card_eq_fintype_card] using hcard
    have hCE_sum_le : ∑ C ∈ C_E, C.carrier.toFinset.card ≤ E.card := by
      have hdisj_c : Set.PairwiseDisjoint (C_E : Set (ConjClasses G)) (fun C => C.carrier.toFinset) := by
        intro C1 _ C2 _ hne
        show Disjoint C1.carrier.toFinset C2.carrier.toFinset
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Set.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq] at hx1 hx2
        exact hne (hx1.symm.trans hx2)
      rw [← Finset.card_biUnion hdisj_c]
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨C, hC, hxC⟩ := hx
      simp only [C_E, Finset.mem_filter, Finset.mem_univ, true_and] at hC
      obtain ⟨g, hgE, rfl⟩ := hC
      rw [Set.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hxC
      obtain ⟨u, hu⟩ := isConj_iff.mp hxC.symm
      have hord_eq : orderOf x = orderOf g := by
        rw [← hu]
        exact (MulAut.conj u).orderOf_eq g
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hgE ⊢
      rw [hord_eq, hgE]
    have hCE_card_le : C_E.card ≤ 18 := by
      have hsum_eq : ∑ C ∈ C_E, C.carrier.toFinset.card = C_E.card * 14175 := by
        rw [Finset.sum_congr rfl hCE_each, Finset.sum_const, smul_eq_mul]
      rw [hsum_eq, hE_card] at hCE_sum_le
      omega
    have hCrest_each : ∀ C ∈ C_rest, 3 ≤ C.carrier.toFinset.card := by
      intro C hC
      obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective C
      have hx1 : x ≠ 1 := by
        intro h; subst h
        exact (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hC).1) rfl
      have hs_dvd : Nat.card (ConjClasses.mk x).carrier ∣ 269325 :=
        hGcard ▸ card_conjClass_dvd_card x
      have hodd_269 : Odd (269325 : ℕ) := ⟨134662, by norm_num⟩
      have hs_odd : Odd (Nat.card (ConjClasses.mk x).carrier) := hodd_269.of_dvd_nat hs_dvd
      have hs_ne1 : Nat.card (ConjClasses.mk x).carrier ≠ 1 := by
        intro h1
        have hmul := card_conjClass_mul_card_centralizer x
        rw [h1, one_mul] at hmul
        have hcent_top : Subgroup.centralizer ({x} : Set G) = ⊤ :=
          subgroup_eq_top_of_card_eq hmul
        have hx_cent : x ∈ Subgroup.center G := by
          rw [Subgroup.mem_center_iff]
          intro g
          have hg : g ∈ Subgroup.centralizer ({x} : Set G) := hcent_top ▸ Subgroup.mem_top g
          exact (Subgroup.mem_centralizer_iff.mp hg x rfl).symm
        rw [hcenter_bot, Subgroup.mem_bot] at hx_cent
        exact hx1 hx_cent
      have hs_ge3 : 3 ≤ Nat.card (ConjClasses.mk x).carrier := by
        obtain ⟨k, hk⟩ := hs_odd; omega
      simpa [Nat.card_eq_fintype_card] using hs_ge3
    have hCE_sum_eq : ∑ C ∈ C_E, C.carrier.toFinset.card = E.card := by
      apply le_antisymm hCE_sum_le
      have hdisj_c : Set.PairwiseDisjoint (C_E : Set (ConjClasses G)) (fun C => C.carrier.toFinset) := by
        intro C1 _ C2 _ hne
        show Disjoint C1.carrier.toFinset C2.carrier.toFinset
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Set.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq] at hx1 hx2
        exact hne (hx1.symm.trans hx2)
      rw [← Finset.card_biUnion hdisj_c]
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_biUnion]
      refine ⟨ConjClasses.mk x, ?_, ?_⟩
      · simp only [C_E, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x, hx, rfl⟩
      · simp [ConjClasses.mem_carrier_mk]
    have htotal := sum_conjClasses_card_eq_card G
    have h1_card : (ConjClasses.mk (1 : G)).carrier.toFinset.card = 1 := by
      rw [Finset.card_eq_one]
      exact ⟨1, by ext y; simp [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]⟩
    have hsub : C_E ⊆ Finset.univ.erase (ConjClasses.mk (1 : G)) := fun C hC =>
      Finset.mem_erase.mpr ⟨fun h => h1_not_CE (h ▸ hC), Finset.mem_univ C⟩
    have hsum_split : 1 + E.card + ∑ C ∈ C_rest, C.carrier.toFinset.card = 269325 := by
      have h1 : (ConjClasses.mk (1 : G)).carrier.toFinset.card +
          ∑ C ∈ Finset.univ.erase (ConjClasses.mk (1 : G)), C.carrier.toFinset.card = Fintype.card G := by
        rw [Finset.add_sum_erase Finset.univ (fun C : ConjClasses G => C.carrier.toFinset.card)
          (Finset.mem_univ (ConjClasses.mk (1 : G)))]
        exact htotal
      rw [h1_card, ← Finset.sum_sdiff hsub, hCE_sum_eq, ← Nat.card_eq_fintype_card, hGcard] at h1
      change 1 + E.card + ∑ C ∈ Finset.univ.erase (ConjClasses.mk (1 : G)) \ C_E, C.carrier.toFinset.card = 269325
      linarith
    have hCrest_bound : 3 * C_rest.card ≤ ∑ C ∈ C_rest, C.carrier.toFinset.card := by
      calc 3 * C_rest.card = ∑ _C ∈ C_rest, 3 := by simp [mul_comm]
        _ ≤ ∑ C ∈ C_rest, C.carrier.toFinset.card := Finset.sum_le_sum hCrest_each
    have hk_eq : Fintype.card (ConjClasses G) = 7181 := by
      rw [← Nat.card_eq_fintype_card]; exact hkG
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem isSolvable_of_diff_262144
    (G : Type) [Group G] [Finite G]
    (hodd : Odd (Nat.card G))
    (hdiff : Nat.card G = classNum G + 262144)
    (hBounds : 262144 < Nat.card G ∧ Nat.card G ≤ 442368 ∧ 3 ∣ Nat.card G ∧
      Nat.Coprime (Nat.card G) (classNum G))
    (hBurnsideClass : ∀ (S : Type) [Group S] [Finite S], IsSimpleGroup S →
      (∃ a b : S, a * b ≠ b * a) →
      ∀ (x : S), x ≠ 1 → ∀ p i, p.Prime → Nat.card (ConjClasses.mk x).carrier ≠ p ^ i)
    (hSectionMono : ∀ (X : Type) [Group X] [Finite X] (H : Subgroup X)
      (Q : Type) [Group Q] [Finite Q] (f : H →* Q),
      Function.Surjective f → classNum X * Nat.card Q ≤ classNum Q * Nat.card X)
    (hCentralFactor : ∀ (X : Type) [Group X] [Finite X] (Z₀ : Subgroup X),
      Z₀ ≤ Subgroup.center X → Z₀ ⊓ commutator X = ⊥ → Nat.card Z₀ ∣ classNum X)
    (hPrimeIndexCoprime : ∀ (X : Type) [Group X] [Finite X] (Y C : Subgroup X) [Y.Normal] (p : ℕ),
      p.Prime → Y.index = p → Nat.Coprime p (Nat.card Y) → Y.IsComplement' C →
      p * classNum X = classNum Y + (p ^ 2 - 1) * classNum ((Subgroup.centralizer (C : Set X)).subgroupOf Y))
    (hSingleFree : ∀ (X : Type) [Group X] [Finite X] (P H : Subgroup X) [P.Normal],
      P.IsComplement' H → Nat.Coprime (Nat.card P) (Nat.card H) → IsMulCommutative P →
      let A : Subgroup H := (Subgroup.centralizer (P : Set X)).subgroupOf H
      (∀ h : H, h ∉ A → ∀ x ∈ P, (h : X) * x * (h : X)⁻¹ = x → x = 1) →
      IsCyclic (H ⧸ A) →
      A.index * classNum X = A.index * classNum H + (Nat.card P - 1) * classNum A) :
    Group.IsSolvable G := by
  by_contra hns
  obtain ⟨hn_lo, hn_hi, hn_3, hCop⟩ := hBounds
  have hSectionPairs : ∀ (H : Subgroup G) (S : Type) [Group S] [Finite S] (f : H →* S),
      Function.Surjective f → IsSimpleGroup S → (∃ a b : S, a * b ≠ b * a) →
      (Nat.card S = 4725 ∧ Nat.card G / Nat.card S = 57) ∨
      (Nat.card S = 4725 ∧ Nat.card G / Nat.card S = 59) ∨
      (Nat.card S = 7371 ∧ Nat.card G / Nat.card S = 37) ∨
      (Nat.card S = 7425 ∧ Nat.card G / Nat.card S = 37) ∨
      (Nat.card S = 14175 ∧ Nat.card G / Nat.card S = 19) := by
    intro H S _ _ f hfsurj hSsimp hSnonab
    have hr_dvd : Nat.card S ∣ Nat.card G := by
      have h1 : Nat.card S ∣ Nat.card H := by
        have hker := f.ker.card_mul_index
        have hidx : f.ker.index = Nat.card S := by
          rw [Subgroup.index_eq_card,
            Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hfsurj).toEquiv]
        rw [hidx] at hker
        exact ⟨Nat.card f.ker, by rw [mul_comm, hker]⟩
      exact dvd_trans h1 (Subgroup.card_subgroup_dvd_card H)
    have hr_odd : Odd (Nat.card S) := hodd.of_dvd_nat hr_dvd
    have hBurnS := hBurnsideClass S hSsimp hSnonab
    have hr_3pf : 3 ≤ (Nat.card S).primeFactors.card :=
      simple_nonabelian_three_primeFactors hSnonab hBurnS
    have hpf_ne : (Nat.card S).primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    set q := (Nat.card S).primeFactors.max' hpf_ne
    have hq_mem : q ∈ (Nat.card S).primeFactors := Finset.max'_mem _ hpf_ne
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ Nat.card S := Nat.dvd_of_mem_primeFactors hq_mem
    have hq_max : ∀ p, p.Prime → p ∣ Nat.card S → p ≤ q := fun p hp hpd =>
      Finset.le_max' _ p (Nat.mem_primeFactors.mpr ⟨hp, hpd, (Nat.card_pos (α := S)).ne'⟩)
    have hclass : (Nat.card G - 262144) * Nat.card S * max 15 q ≤
        Nat.card G * (Nat.card S + max 15 q - 1) := by
      have hS_bound : max 15 q * classNum S ≤ Nat.card S + max 15 q - 1 :=
        simple_nonabelian_classNum_bound fun x hx =>
          max_le (simple_nonabelian_card_conjClass_ge_15 hr_odd hBurnS hx)
            (simple_nonabelian_card_conjClass_ge_prime hSnonab hx hq_prime hq_dvd)
      have hmono := hSectionMono G H S f hfsurj
      have hk_eq : Nat.card G - 262144 = classNum G := by omega
      rw [hk_eq]
      calc classNum G * Nat.card S * max 15 q
          ≤ classNum S * Nat.card G * max 15 q := Nat.mul_le_mul_right _ hmono
        _ = Nat.card G * (max 15 q * classNum S) := by ring
        _ ≤ Nat.card G * (Nat.card S + max 15 q - 1) := Nat.mul_le_mul_left _ hS_bound
    have hsylow : ∀ p, p.Prime → p ∣ Nat.card S →
        ((Nat.card S).factorization p = 1 ∨ (Nat.card S).factorization p = 2) →
        ∃ d, d ∣ Nat.card S / p ^ ((Nat.card S).factorization p) ∧ d % p = 1 ∧ q ≤ d ∧
          1 < Nat.gcd (Nat.card S / (p ^ ((Nat.card S).factorization p) * d))
            (if (Nat.card S).factorization p = 1 then p - 1 else (p - 1) * (p ^ 2 - 1)) :=
      fun p hp hpd ha12 => simple_nonabelian_sylow_cond hSnonab hp hpd ha12 hq_prime hq_dvd
    exact finite_sieve_five_pairs hn_lo hn_hi hodd hn_3 hr_dvd hr_3pf
      hq_prime hq_dvd hq_max hclass hsylow
  obtain ⟨H, S, hSG, hSfin, f, hHsn, hfsurj, hSsimp, hSnonab⟩ :=
    exists_subnormal_nonabelian_simple_section G hns
  have hr_dvd : Nat.card S ∣ Nat.card G := by
    have hker := f.ker.card_mul_index
    have hidx : f.ker.index = Nat.card S := by
      rw [Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hfsurj).toEquiv]
    rw [hidx] at hker
    exact dvd_trans ⟨Nat.card f.ker, by rw [mul_comm, hker]⟩ (Subgroup.card_subgroup_dvd_card H)
  rcases hSectionPairs H S f hfsurj hSsimp hSnonab with
    ⟨hr, hm⟩ | ⟨hr, hm⟩ | ⟨hr, hm⟩ | ⟨hr, hm⟩ | ⟨hr, hm⟩
  · have hGcard : Nat.card G = 269325 := by
      have := Nat.mul_div_cancel' hr_dvd; rw [hm, hr] at this; omega
    have hkG : classNum G = 7181 := by omega
    have hSimpleOrders : ∀ (H' : Subgroup G) (S' : Type) [Group S'] [Finite S'] (f' : H' →* S'),
        Function.Surjective f' → IsSimpleGroup S' → (∃ a b : S', a * b ≠ b * a) →
        Nat.card S' = 4725 ∨ Nat.card S' = 14175 := by
      intro H' S' _ _ f' hf' hS's hS'na
      have hS'dvd : Nat.card S' ∣ Nat.card G := by
        have hker := f'.ker.card_mul_index
        have hidx : f'.ker.index = Nat.card S' := by
          rw [Subgroup.index_eq_card,
            Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f' hf').toEquiv]
        rw [hidx] at hker
        exact dvd_trans ⟨Nat.card f'.ker, by rw [mul_comm, hker]⟩ (Subgroup.card_subgroup_dvd_card H')
      rcases hSectionPairs H' S' f' hf' hS's hS'na with
        ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Or.inl h1
      · exfalso; have := Nat.mul_div_cancel' hS'dvd; rw [h2, h1, hGcard] at this; omega
      · exfalso; have := Nat.mul_div_cancel' hS'dvd; rw [h2, h1, hGcard] at this; omega
      · exfalso; have := Nat.mul_div_cancel' hS'dvd; rw [h2, h1, hGcard] at this; omega
      · exact Or.inr h1
    exact elim_pair_4725_57 G hGcard hkG hns hCop hSimpleOrders
      hBurnsideClass hSectionMono hCentralFactor hSingleFree
  · have hGcard : Nat.card G = 59 * 4725 := by
      have := Nat.mul_div_cancel' hr_dvd; rw [hm, hr] at this; omega
    exact elim_prime_index_pair G (by norm_num) (by norm_num) hGcard hdiff hCop H S f hHsn hfsurj
      hSsimp hSnonab hr (fixedBound_of_check checkFixedBound_4725_59) hCentralFactor hPrimeIndexCoprime
  · have hGcard : Nat.card G = 37 * 7371 := by
      have := Nat.mul_div_cancel' hr_dvd; rw [hm, hr] at this; omega
    exact elim_prime_index_pair G (by norm_num) (by norm_num) hGcard hdiff hCop H S f hHsn hfsurj
      hSsimp hSnonab hr (fixedBound_of_check checkFixedBound_7371_37) hCentralFactor hPrimeIndexCoprime
  · have hGcard : Nat.card G = 37 * 7425 := by
      have := Nat.mul_div_cancel' hr_dvd; rw [hm, hr] at this; omega
    exact elim_prime_index_pair G (by norm_num) (by norm_num) hGcard hdiff hCop H S f hHsn hfsurj
      hSsimp hSnonab hr (fixedBound_of_check checkFixedBound_7425_37) hCentralFactor hPrimeIndexCoprime
  · have hGcard : Nat.card G = 19 * 14175 := by
      have := Nat.mul_div_cancel' hr_dvd; rw [hm, hr] at this; omega
    exact elim_prime_index_pair G (by norm_num) (by norm_num) hGcard hdiff hCop H S f hHsn hfsurj
      hSsimp hSnonab hr (fixedBound_of_check checkFixedBound_14175_19) hCentralFactor hPrimeIndexCoprime


end Kourovka2052
end

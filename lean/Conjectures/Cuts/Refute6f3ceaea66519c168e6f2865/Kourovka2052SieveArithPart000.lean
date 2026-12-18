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
def nonabelianBoundArith (t p : ℕ) : ℕ :=
  t * (p * p + p - 1) / (p ^ 3)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def HasArrowArith (t a p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ∣ t ∧ q ∣ t ∧ p ≠ q ∧
  ∃ i ≥ 1, q ^ i ∣ t ∧ p ∣ q ^ i - 1 ∧ a * p ^ 2 * q ^ i ≤ t * (q ^ i + p ^ 2 - 1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem HasArrowArith.mono_left {t a₁ a₂ p q : ℕ} (hle : a₁ ≤ a₂)
    (h : HasArrowArith t a₂ p q) : HasArrowArith t a₁ p q := by
  rcases h with ⟨hp, hq, hpt, hqt, hne, i, hi, hqi, hdvd, hineq⟩
  refine ⟨hp, hq, hpt, hqt, hne, i, hi, hqi, hdvd, ?_⟩
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)) hineq

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem HasArrowArith.of_mul_right {a b k₁ k₂ p q : ℕ} (hk1 : k₁ ≤ a)
    (h : HasArrowArith b k₂ p q) : HasArrowArith (a * b) (k₁ * k₂) p q := by
  rcases h with ⟨hp, hq, hpb, hqb, hne, i, hi, hqi, hdvd, hineq⟩
  refine ⟨hp, hq, dvd_mul_of_dvd_right hpb a, dvd_mul_of_dvd_right hqb a, hne,
    i, hi, dvd_mul_of_dvd_right hqi a, hdvd, ?_⟩
  calc (k₁ * k₂) * p ^ 2 * q ^ i
      = k₁ * (k₂ * p ^ 2 * q ^ i) := by ring
    _ ≤ k₁ * (b * (q ^ i + p ^ 2 - 1)) := Nat.mul_le_mul_left k₁ hineq
    _ ≤ a * (b * (q ^ i + p ^ 2 - 1)) := Nat.mul_le_mul_right _ hk1
    _ = a * b * (q ^ i + p ^ 2 - 1) := by ring

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
structure SieveModel where
  Valid : ℕ → ℕ → Prop
  ValidLift : ℕ → ℕ → ℕ → ℕ → Prop
  valid_one : ∀ k, Valid 1 k → k = 1
  valid_pos_le : ∀ t k, Odd t → Valid t k → 1 ≤ k ∧ k ≤ t ∧ Odd k ∧ k % 16 = t % 16
  valid_nonabelian : ∀ t k, Odd t → Valid t k → k ≠ t → k ≤ nonabelianBoundArith t t.minFac
  valid_nilpotent_mul : ∀ a b k, Odd (a * b) → Nat.Coprime a b → Valid (a * b) k →
    (∀ p q, ¬ HasArrowArith (a * b) k p q) →
    ∃ k₁ k₂, Valid a k₁ ∧ Valid b k₂ ∧ k = k₁ * k₂
  valid_lift_one : ∀ h c w, ValidLift h 1 c w → w = c
  valid_lift_valid : ∀ h d c w, Odd h → ValidLift h d c w → Valid h w
  valid_lift_step : ∀ h d c w r, Odd h → r.Prime → r ∣ d → d ∣ h → ValidLift h d c w →
    ∃ b f, ValidLift (h / r) (d / r) c b ∧
      r * w = b + (r ^ 2 - 1) * f ∧
      1 ≤ f ∧ f ≤ b ∧ Odd f ∧ f % r = b % r ∧
      (¬ r ∣ (h / r) → ∃ u, u ∣ (h / r) ∧ u % r = (h / r) % r ∧ Valid u f)
  valid_sylow : ∀ t k p, Odd t → Valid t k → p.Prime → p ∣ t → t.factorization p ≤ 2 →
    (∀ q, ¬ HasArrowArith t k p q) →
    let x := p ^ t.factorization p
    let h := t / x
    (∃ d w c, d ∣ Nat.gcd h (x - 1) ∧ Valid (h / d) c ∧ ValidLift h d c w ∧
      k = w + (x - 1) / d * c) ∨
    (t.factorization p = 2 ∧
      ∃ d e z w a b c, d ≤ e ∧
        d ∣ Nat.gcd h (p - 1) ∧ e ∣ Nat.gcd h (p - 1) ∧
        d ∣ z ∧ e ∣ z ∧ z ∣ Nat.gcd h (d * e) ∧
        Valid (h / z) c ∧
        ValidLift (h / d) (z / d) c a ∧ ValidLift (h / e) (z / e) c b ∧
        ValidLift h d a w ∧ ValidLift h e b w ∧
        k = w + (p - 1) / d * a + (p - 1) / e * b + (p - 1) * (p - 1) / z * c)
  valid_isolated : ∀ n k p, Odd n → Valid n k → Nat.Coprime n k → p.Prime → p ∣ n →
    (∀ q, ¬ HasArrowArith n k p q) → (∀ q, ¬ HasArrowArith n k q p) →
    3 ≤ n.factorization p ∧ k ≤ nonabelianBoundArith n p

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem SieveModel.valid_prime_pow (M : SieveModel) {p a k : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hv : M.Valid (p ^ a) k) :
    k = p ^ a ∨ k ≤ nonabelianBoundArith (p ^ a) p := by
  by_cases ha : a = 0
  · subst ha; left; exact M.valid_one k hv
  · by_cases hk : k = p ^ a
    · exact Or.inl hk
    · right
      have hmin : (p ^ a).minFac = p := by
        have hne1 : p ^ a ≠ 1 := by
          have : 2 ≤ p := hp.two_le
          have : 2 ≤ p ^ a := le_trans this (Nat.le_self_pow ha p)
          omega
        have hmp : (p ^ a).minFac.Prime := Nat.minFac_prime hne1
        have hdvd : (p ^ a).minFac ∣ p ^ a := Nat.minFac_dvd (p ^ a)
        have hdp : (p ^ a).minFac ∣ p := hmp.dvd_of_dvd_pow hdvd
        exact (hp.eq_one_or_self_of_dvd _ hdp).resolve_left hmp.ne_one
      have h := M.valid_nonabelian (p ^ a) k (hodd.pow) hv hk
      rwa [hmin] at h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem SieveModel.valid_sylow_of_bound (M : SieveModel) {t k a p : ℕ}
    (hodd : Odd t) (hv : M.Valid t k) (hak : a ≤ k)
    (hp : p.Prime) (hpt : p ∣ t) (he : t.factorization p ≤ 2)
    (hno : ∀ q, ¬ HasArrowArith t a p q) :
    let x := p ^ t.factorization p
    let h := t / x
    (∃ d w c, d ∣ Nat.gcd h (x - 1) ∧ M.Valid (h / d) c ∧ M.ValidLift h d c w ∧
      k = w + (x - 1) / d * c) ∨
    (t.factorization p = 2 ∧
      ∃ d e z w a₁ b₁ c, d ≤ e ∧
        d ∣ Nat.gcd h (p - 1) ∧ e ∣ Nat.gcd h (p - 1) ∧
        d ∣ z ∧ e ∣ z ∧ z ∣ Nat.gcd h (d * e) ∧
        M.Valid (h / z) c ∧
        M.ValidLift (h / d) (z / d) c a₁ ∧ M.ValidLift (h / e) (z / e) c b₁ ∧
        M.ValidLift h d a₁ w ∧ M.ValidLift h e b₁ w ∧
        k = w + (p - 1) / d * a₁ + (p - 1) / e * b₁ + (p - 1) * (p - 1) / z * c) :=
  M.valid_sylow t k p hodd hv hp hpt he (fun q hq => hno q (hq.mono_left hak))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
inductive NSet where
  | leaf
  | node (v : Nat) (l r : NSet)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def NSet.mem (x : Nat) : NSet → Bool
  | .leaf => false
  | .node v l r =>
    match Nat.beq x v with
    | true => true
    | false =>
      match Nat.ble (Nat.add x 1) v with
      | true => l.mem x
      | false => r.mem x

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def NSet.all (p : Nat → Bool) : NSet → Bool
  | .leaf => true
  | .node v l r =>
    match p v with
    | false => false
    | true =>
      match l.all p with
      | false => false
      | true => r.all p

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def NSet.any (p : Nat → Bool) : NSet → Bool
  | .leaf => false
  | .node v l r =>
    match p v with
    | true => true
    | false =>
      match l.any p with
      | true => true
      | false => r.any p

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem NSet.all_true_of_mem : ∀ {s : NSet} {p : Nat → Bool},
    s.all p = true → ∀ {x : Nat}, s.mem x = true → p x = true
  | .leaf, _, _, _, hx => by simp [NSet.mem] at hx
  | .node v l r, p, hall, x, hx => by
    simp only [NSet.all] at hall
    split at hall
    · contradiction
    · rename_i hpv
      split at hall
      · contradiction
      · rename_i hl
        simp only [NSet.mem] at hx
        split at hx
        · rename_i heq
          have : x = v := Nat.eq_of_beq_eq_true heq
          subst this; exact hpv
        · split at hx
          · exact NSet.all_true_of_mem hl hx
          · exact NSet.all_true_of_mem hall hx

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem NSet.any_false_of_mem : ∀ {s : NSet} {p : Nat → Bool},
    s.any p = false → ∀ {x : Nat}, s.mem x = true → p x = false
  | .leaf, _, _, _, hx => by simp [NSet.mem] at hx
  | .node v l r, p, hany, x, hx => by
    simp only [NSet.any] at hany
    split at hany
    · contradiction
    · rename_i hpv
      split at hany
      · contradiction
      · rename_i hl
        simp only [NSet.mem] at hx
        split at hx
        · rename_i heq
          have : x = v := Nat.eq_of_beq_eq_true heq
          subst this; exact hpv
        · split at hx
          · exact NSet.any_false_of_mem hl hx
          · exact NSet.any_false_of_mem hany hx

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
inductive VTree where
  | leaf
  | node (k : Nat) (v : NSet) (l r : VTree)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def VTree.lookup (t : Nat) : VTree → Option NSet
  | .leaf => none
  | .node k v l r =>
    match Nat.beq t k with
    | true => some v
    | false =>
      match Nat.ble (Nat.add t 1) k with
      | true => l.lookup t
      | false => r.lookup t

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def VTree.all (p : Nat → NSet → Bool) : VTree → Bool
  | .leaf => true
  | .node k v l r =>
    match p k v with
    | false => false
    | true =>
      match l.all p with
      | false => false
      | true => r.all p

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem VTree.lookup_all : ∀ {vt : VTree} {p : Nat → NSet → Bool},
    vt.all p = true → ∀ {t : Nat} {s : NSet}, vt.lookup t = some s → p t s = true
  | .leaf, _, _, _, _, hl => by simp [VTree.lookup] at hl
  | .node k v l r, p, hall, t, s, hl => by
    simp only [VTree.all] at hall
    split at hall
    · contradiction
    · rename_i hpk
      split at hall
      · contradiction
      · rename_i hll
        simp only [VTree.lookup] at hl
        split at hl
        · rename_i heq
          have ht : t = k := Nat.eq_of_beq_eq_true heq
          have hs : v = s := Option.some.inj hl
          subst ht; subst hs; exact hpk
        · split at hl
          · exact VTree.lookup_all hll hl
          · exact VTree.lookup_all hall hl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def listAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => match p x with | true => listAll p xs | false => false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def listAny {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => match p x with | true => true | false => listAny p xs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem listAll_iff {α : Type} {p : α → Bool} :
    ∀ {l : List α}, listAll p l = true ↔ ∀ x ∈ l, p x = true
  | [] => by simp [listAll]
  | x :: xs => by
    simp only [listAll, List.mem_cons, forall_eq_or_imp]
    cases hpx : p x <;> simp [listAll_iff]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem listAny_iff {α : Type} {p : α → Bool} :
    ∀ {l : List α}, listAny p l = true ↔ ∃ x ∈ l, p x = true
  | [] => by simp [listAny]
  | x :: xs => by
    simp only [listAny, List.mem_cons, exists_eq_or_imp]
    cases hpx : p x <;> simp [listAny_iff]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem listAny_eq_false_iff {α : Type} {p : α → Bool} {l : List α} :
    listAny p l = false ↔ ∀ x ∈ l, p x = false := by
  constructor
  · intro h x hx
    cases hpx : p x
    · rfl
    · have : listAny p l = true := listAny_iff.mpr ⟨x, hx, hpx⟩
      rw [h] at this; contradiction
  · intro h
    cases hl : listAny p l
    · rfl
    · obtain ⟨x, hx, hpx⟩ := listAny_iff.mp hl
      rw [h x hx] at hpx; contradiction

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
inductive PList where
  | nil
  | cons (p p2 : Nat) (rest : PList)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def PList.toList : PList → List Nat
  | .nil => []
  | .cons p _ rest => p :: rest.toList

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def oddPrimes337 : PList :=
  .cons 3 9 (.cons 5 25 (.cons 7 49 (.cons 11 121 (.cons 13 169 (.cons 17 289 (.cons 19 361 (.cons 23 529 (.cons 29 841 (.cons 31 961 (.cons 37 1369 (.cons 41 1681 (.cons 43 1849 (.cons 47 2209 (.cons 53 2809 (.cons 59 3481 (.cons 61 3721 (.cons 67 4489 (.cons 71 5041 (.cons 73 5329 (.cons 79 6241 (.cons 83 6889 (.cons 89 7921 (.cons 97 9409 (.cons 101 10201 (.cons 103 10609 (.cons 107 11449 (.cons 109 11881 (.cons 113 12769 (.cons 127 16129 (.cons 131 17161 (.cons 137 18769 (.cons 139 19321 (.cons 149 22201 (.cons 151 22801 (.cons 157 24649 (.cons 163 26569 (.cons 167 27889 (.cons 173 29929 (.cons 179 32041 (.cons 181 32761 (.cons 191 36481 (.cons 193 37249 (.cons 197 38809 (.cons 199 39601 (.cons 211 44521 (.cons 223 49729 (.cons 227 51529 (.cons 229 52441 (.cons 233 54289 (.cons 239 57121 (.cons 241 58081 (.cons 251 63001 (.cons 257 66049 (.cons 263 69169 (.cons 269 72361 (.cons 271 73441 (.cons 277 76729 (.cons 281 78961 (.cons 283 80089 (.cons 293 85849 (.cons 307 94249 (.cons 311 96721 (.cons 313 97969 (.cons 317 100489 (.cons 331 109561 (.cons 337 113569 (.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def stripPow (m p : Nat) : Nat → Nat × Nat
  | 0 => (0, m)
  | fuel + 1 =>
    match Nat.beq (Nat.mod m p) 0 with
    | true =>
      let (e, r) := stripPow (Nat.div m p) p fuel
      (e + 1, r)
    | false => (0, m)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def factorLoop (m : Nat) : PList → List (Nat × Nat)
  | .nil => match Nat.ble 2 m with | true => [(m, 1)] | false => []
  | .cons p p2 ps =>
    match Nat.ble p2 m with
    | false => match Nat.ble 2 m with | true => [(m, 1)] | false => []
    | true =>
      match Nat.beq (Nat.mod m p) 0 with
      | true =>
        let (e, r) := stripPow (Nat.div m p) p 16
        (p, e + 1) :: factorLoop r ps
      | false => factorLoop m ps

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def factorOdd (n : Nat) : List (Nat × Nat) :=
  factorLoop n oddPrimes337

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def mulPowDivs (p : Nat) : Nat → Nat → List Nat → List Nat → List Nat
  | 0, acc, ds, out => ds.foldr (fun d l => Nat.mul acc d :: l) out
  | e + 1, acc, ds, out =>
    let out' := ds.foldr (fun d l => Nat.mul acc d :: l) out
    mulPowDivs p e (Nat.mul acc p) ds out'

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def divsOfFactors : List (Nat × Nat) → List Nat
  | [] => [1]
  | (p, e) :: rest => mulPowDivs p e 1 (divsOfFactors rest) []

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def divisorsOdd (n : Nat) : List Nat :=
  divsOfFactors (factorOdd n)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def IsFactorization (n : ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  (∀ pe ∈ fs, pe.1.Prime ∧ 1 ≤ pe.2 ∧ n.factorization pe.1 = pe.2) ∧
  (∀ p, p.Prime → p ∣ n → (p, n.factorization p) ∈ fs) ∧
  (fs.map Prod.fst).Pairwise (· < ·) ∧
  n = (fs.map (fun pe => pe.1 ^ pe.2)).prod

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem odd_of_dvd {a b : ℕ} (hdvd : a ∣ b) (hodd : Odd b) : Odd a := by
  rcases hdvd with ⟨c, rfl⟩
  rw [Nat.odd_iff] at hodd ⊢
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
  · rw [Nat.mul_mod, h0] at hodd; simp at hodd
  · exact h1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem odd_div_of_dvd {a b : ℕ} (hdvd : a ∣ b) (hodd : Odd b) : Odd (b / a) :=
  odd_of_dvd (Nat.div_dvd_of_dvd hdvd) hodd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem pos_of_odd {a : ℕ} (h : Odd a) : 1 ≤ a := by
  rcases h with ⟨m, hm⟩; omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem nat_beq_self (a : ℕ) : Nat.beq a a = true := Nat.beq_eq.mpr rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem coprime_list_prod_right {a : ℕ} : ∀ {l : List ℕ},
    (∀ x ∈ l, Nat.Coprime a x) → Nat.Coprime a l.prod
  | [], _ => Nat.coprime_one_right a
  | x :: xs, h => (h x (by simp)).mul_right
      (coprime_list_prod_right (fun y hy => h y (List.mem_cons_of_mem _ hy)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem stripPow_spec : ∀ fuel m p, 2 ≤ p → 1 ≤ m → m < p ^ fuel →
    let res := stripPow m p fuel
    m = p ^ res.1 * res.2 ∧ ¬ p ∣ res.2
  | 0, m, p, _, hm1, hlt => by
    simp only [pow_zero] at hlt; omega
  | fuel + 1, m, p, hp, hm1, hlt => by
    simp only [stripPow]
    split
    · rename_i hmod
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod)
      have hpm : p ≤ m := Nat.le_of_dvd (by omega) hdvd
      have hmp1 : 1 ≤ m / p := Nat.div_pos hpm (by omega)
      have hlt' : m / p < p ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
        calc m < p ^ (fuel + 1) := hlt
          _ = p ^ fuel * p := by rw [Nat.pow_succ]
      have ih := stripPow_spec fuel (m / p) p hp hmp1 hlt'
      dsimp only at ih ⊢
      rcases heq : stripPow (m / p) p fuel with ⟨e, r⟩
      rw [heq] at ih
      refine ⟨?_, ih.2⟩
      have hmp : m = p * (m / p) := (Nat.mul_div_cancel' hdvd).symm
      calc m = p * (m / p) := hmp
        _ = p * (p ^ e * r) := by rw [ih.1]
        _ = p ^ (e + 1) * r := by rw [Nat.pow_succ]; ring
    · rename_i hmod
      refine ⟨by simp, ?_⟩
      intro hdvd
      have h0 : m % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hbeq : Nat.beq (Nat.mod m p) 0 = true := Nat.beq_eq.mpr h0
      rw [hbeq] at hmod; contradiction

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def isPrimeSmall (n : Nat) : Bool :=
  Nat.ble 2 n &&
  listAll (fun d => Nat.ble n d || !(Nat.beq (Nat.mod n d) 0)) [2, 3, 5, 7, 11, 13, 17]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem isPrimeSmall_iff {n : ℕ} (hn : n < 361) : isPrimeSmall n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeSmall, Bool.and_eq_true, listAll_iff, Bool.or_eq_true, Bool.not_eq_true',
      Nat.ble_eq] at h
    rcases h with ⟨hn2, hdivs⟩
    by_contra hnp
    have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmsq : n.minFac * n.minFac ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hmlt : n.minFac < 19 := by by_contra h; have := Nat.mul_le_mul (by omega : 19 ≤ n.minFac) (by omega : 19 ≤ n.minFac); omega
    have hmem : n.minFac ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ) := by
      have hsmall : ∀ q < 19, q.Prime → q ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ) := by decide
      exact hsmall n.minFac hmlt hmp
    have hcase := hdivs n.minFac hmem
    rcases hcase with hle | hndvd
    · have h2 : 2 ≤ n.minFac := hmp.two_le
      have hmul : 2 * n.minFac ≤ n.minFac * n.minFac := Nat.mul_le_mul_right _ h2
      omega
    · have : Nat.beq (Nat.mod n n.minFac) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hmd)
      rw [this] at hndvd; contradiction
  · intro hp
    simp only [isPrimeSmall, Bool.and_eq_true, listAll_iff, Bool.or_eq_true, Bool.not_eq_true',
      Nat.ble_eq]
    refine ⟨hp.two_le, ?_⟩
    intro d hd
    by_cases hnd : n ≤ d
    · exact Or.inl hnd
    · right
      cases hb : Nat.beq (Nat.mod n d) 0
      · rfl
      · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)
        have hd2 : 2 ≤ d := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
        rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def PList.checkOk : PList → Nat → Bool
  | .nil, _ => true
  | .cons p p2 rest, prev =>
    Nat.ble (prev + 1) p && Nat.ble p 360 && Nat.beq p2 (p * p) && isPrimeSmall p && rest.checkOk p

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkOddPrimesComplete : Nat → Bool
  | 0 => true
  | n + 1 =>
    (if Nat.beq (Nat.mod n 2) 1 && isPrimeSmall n then oddPrimes337.toList.contains n else true) &&
    checkOddPrimesComplete n

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem oddPrimes337_ok_bool : oddPrimes337.checkOk 2 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem oddPrimes337_complete_bool : checkOddPrimesComplete 347 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem PList.checkOk_spec : ∀ (ps : PList) (prev : Nat), ps.checkOk prev = true →
    (∀ p ∈ ps.toList, prev < p ∧ p.Prime) ∧
    ps.toList.Pairwise (· < ·) ∧
    (∀ p p2 rest, ps = .cons p p2 rest → p2 = p * p ∧ rest.checkOk p = true)
  | .nil, _, _ => by simp [PList.toList]
  | .cons p p2 rest, prev, hok => by
    simp only [PList.checkOk, Bool.and_eq_true] at hok
    rcases hok with ⟨⟨⟨⟨hlt, hle360⟩, hp2⟩, hp⟩, hrest⟩
    have hlt' : prev < p := by
      have := Nat.le_of_ble_eq_true hlt; omega
    have hlt361 : p < 361 := by
      have := Nat.le_of_ble_eq_true hle360; omega
    have hp2' : p2 = p * p := Nat.eq_of_beq_eq_true hp2
    have hp' : p.Prime := (isPrimeSmall_iff hlt361).mp hp
    have ih := PList.checkOk_spec rest p hrest
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      simp only [PList.toList, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨hlt', hp'⟩
      · have := ih.1 q hq
        exact ⟨lt_trans hlt' this.1, this.2⟩
    · simp only [PList.toList, List.pairwise_cons]
      exact ⟨fun q hq => (ih.1 q hq).1, ih.2.1⟩
    · intro p' p2' rest' heq
      cases heq
      exact ⟨hp2', hrest⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem mem_oddPrimes337_of_prime : ∀ {n : ℕ}, n < 347 → Odd n → n.Prime → n ∈ oddPrimes337.toList := by
  have aux : ∀ B, B ≤ 347 → checkOddPrimesComplete B = true → ∀ n < B, Odd n → n.Prime → n ∈ oddPrimes337.toList := by
    intro B
    induction B with
    | zero => intro _ _ n hn; omega
    | succ B ih =>
      intro hB h n hn hodd hp
      simp only [checkOddPrimesComplete, Bool.and_eq_true] at h
      by_cases hlt : n < B
      · exact ih (by omega) h.2 n hlt hodd hp
      · have hEq : n = B := by omega
        subst hEq
        have h1 := h.1
        rw [Nat.odd_iff] at hodd
        have hps : isPrimeSmall n = true := (isPrimeSmall_iff (by omega)).mpr hp
        have hmod : Nat.beq (Nat.mod n 2) 1 = true := Nat.beq_eq.mpr hodd
        rw [hmod, hps] at h1
        exact List.mem_of_elem_eq_true (by simpa using h1)
  exact aux 347 (le_refl 347) oddPrimes337_complete_bool

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem factorLoop_spec : ∀ (ps : PList) (prev m : ℕ),
    ps.checkOk prev = true →
    2 ≤ prev →
    1 ≤ m →
    m < 3 ^ 16 →
    (∀ q, q.Prime → q ∣ m → prev < q) →
    (∀ q, q.Prime → q ∣ m → q * q ≤ m → q ∈ ps.toList) →
    IsFactorization m (factorLoop m ps) := by
  intro ps
  induction ps with
  | nil =>
    intro prev m _ _ hm1 _ _ hcov
    simp only [factorLoop]
    by_cases hm2 : 2 ≤ m
    · have hble : Nat.ble 2 m = true := Nat.ble_eq.mpr hm2
      rw [hble]
      have hmp : m.Prime := by
        by_contra hnp
        have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
        have hmin_d : m.minFac ∣ m := Nat.minFac_dvd m
        have hmin_sq : m.minFac * m.minFac ≤ m := by
          simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
        have hmem := hcov m.minFac hmin_p hmin_d hmin_sq
        simp [PList.toList] at hmem
      refine ⟨?_, ?_, by simp, by simp⟩
      · intro pe hpe; simp at hpe; rcases hpe with ⟨rfl, rfl⟩
        exact ⟨hmp, le_refl 1, hmp.factorization_self⟩
      · intro q hq hqm
        have : q = m := (hmp.eq_one_or_self_of_dvd q hqm).resolve_left hq.ne_one
        subst this; simp [hmp.factorization_self]
    · have hm_eq : m = 1 := by omega
      subst hm_eq
      have hble : Nat.ble 2 1 = false := by decide
      rw [hble]
      refine ⟨by simp, ?_, by simp, by simp⟩
      intro q hq hq1
      exact absurd (Nat.dvd_one.mp hq1) hq.ne_one
  | cons p p2 rest ih =>
    intro prev m hok hprev hm1 hmlt hgt hcov
    have hspec := PList.checkOk_spec (.cons p p2 rest) prev hok
    have hp_info := hspec.1 p (by simp [PList.toList])
    have hp_gt : prev < p := hp_info.1
    have hp_prime : p.Prime := hp_info.2
    have ⟨hp2, hrest_ok⟩ := hspec.2.2 p p2 rest rfl
    have hp3 : 3 ≤ p := by omega
    simp only [factorLoop]
    by_cases hp2m : p2 ≤ m
    · have hble : Nat.ble p2 m = true := Nat.ble_eq.mpr hp2m
      simp only [hble]
      by_cases hpdvd : p ∣ m
      · have hmod : Nat.beq (Nat.mod m p) 0 = true := by
          rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hpdvd
        simp only [hmod]
        have hmlt_p : m / p < p ^ 16 := by
          calc m / p ≤ m := Nat.div_le_self m p
            _ < 3 ^ 16 := hmlt
            _ ≤ p ^ 16 := Nat.pow_le_pow_left hp3 16
        have hmp1 : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp_prime.pos
        have hstrip := stripPow_spec 16 (m / p) p hp_prime.two_le hmp1 hmlt_p
        dsimp only at hstrip
        rcases hsr : stripPow (m / p) p 16 with ⟨e, r⟩
        rw [hsr] at hstrip
        dsimp only at hstrip ⊢
        have hm_eq : m = p ^ (e + 1) * r := by
          calc m = p * (m / p) := (Nat.mul_div_cancel' hpdvd).symm
            _ = p * (p ^ e * r) := by rw [hstrip.1]
            _ = p ^ (e + 1) * r := by rw [Nat.pow_succ]; ring
        have hr_pos : 1 ≤ r := by
          by_contra hr0
          have : r = 0 := by omega
          subst this; simp at hm_eq; omega
        have hr_lt : r < 3 ^ 16 := by
          have : r ≤ m := by rw [hm_eq]; exact Nat.le_mul_of_pos_left r (Nat.pow_pos hp_prime.pos)
          omega
        have hr_gt : ∀ q, q.Prime → q ∣ r → p < q := by
          intro q hq hqr
          have hqm : q ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hqr _
          have hq_ne_p : q ≠ p := by intro h; subst h; exact hstrip.2 hqr
          by_cases hqsq : q * q ≤ m
          · have hmem := hcov q hq hqm hqsq
            simp only [PList.toList, List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact absurd rfl hq_ne_p
            · exact ((PList.checkOk_spec rest p hrest_ok).1 q hmem).1
          · by_contra hle; have h1 : q * q ≤ p * p := Nat.mul_le_mul (by omega) (by omega); omega
        have hr_cov : ∀ q, q.Prime → q ∣ r → q * q ≤ r → q ∈ rest.toList := by
          intro q hq hqr hqsq
          have hqm : q ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hqr _
          have hrm : r ≤ m := by rw [hm_eq]; exact Nat.le_mul_of_pos_left r (Nat.pow_pos hp_prime.pos)
          have hmem := hcov q hq hqm (le_trans hqsq hrm)
          simp only [PList.toList, List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact absurd hqr hstrip.2
          · exact hmem
        have ih_r := ih p r hrest_ok (by omega) hr_pos hr_lt hr_gt hr_cov
        have hfac_m : m.factorization = (p ^ (e + 1)).factorization + r.factorization := by
          rw [hm_eq]
          exact Nat.factorization_mul (Nat.ne_of_gt (Nat.pow_pos hp_prime.pos)) (by omega)
        have hfac_p : m.factorization p = e + 1 := by
          rw [hfac_m, Finsupp.add_apply, Nat.Prime.factorization_pow hp_prime,
            Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hstrip.2, add_zero]
        have hfac_other : ∀ q, q ≠ p → m.factorization q = r.factorization q := by
          intro q hqp
          rw [hfac_m, Finsupp.add_apply, Nat.Prime.factorization_pow hp_prime,
            Finsupp.single_eq_of_ne hqp, zero_add]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro pe hpe
          simp only [List.mem_cons] at hpe
          rcases hpe with rfl | hpe
          · exact ⟨hp_prime, by omega, hfac_p⟩
          · obtain ⟨hqp, hqe, hqf⟩ := ih_r.1 pe hpe
            have hq_gt_p : p < pe.1 := hr_gt pe.1 hqp (Nat.dvd_of_factorization_pos (by omega))
            exact ⟨hqp, hqe, by rw [hfac_other pe.1 (by omega)]; exact hqf⟩
        · intro q hq hqm
          by_cases hqp : q = p
          · subst hqp; simp [hfac_p]
          · have hqr : q ∣ r := by
              rw [hm_eq] at hqm
              exact (Nat.Coprime.dvd_of_dvd_mul_left
                ((hq.coprime_iff_not_dvd.mpr fun h => hqp ((hp_prime.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one)).pow_right _) hqm)
            have hmem := ih_r.2.1 q hq hqr
            rw [hfac_other q hqp]
            exact List.mem_cons_of_mem _ hmem
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨?_, ih_r.2.2.1⟩
          intro q hq
          rw [List.mem_map] at hq
          rcases hq with ⟨pe, hpe, rfl⟩
          obtain ⟨hqp, hqe, hqf⟩ := ih_r.1 pe hpe
          exact hr_gt pe.1 hqp (Nat.dvd_of_factorization_pos (by omega))
        · simp only [List.map_cons, List.prod_cons]
          rw [← ih_r.2.2.2]
          exact hm_eq
      · have hmod : Nat.beq (Nat.mod m p) 0 = false := by
          cases h : Nat.beq (Nat.mod m p) 0
          · rfl
          · exact absurd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h)) hpdvd
        rw [hmod]
        have hm_gt : ∀ q, q.Prime → q ∣ m → p < q := by
          intro q hq hqm
          have hq_ne_p : q ≠ p := by intro h; subst h; exact hpdvd hqm
          by_cases hqsq : q * q ≤ m
          · have hmem := hcov q hq hqm hqsq
            simp only [PList.toList, List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact absurd rfl hq_ne_p
            · exact ((PList.checkOk_spec rest p hrest_ok).1 q hmem).1
          · by_contra hle; have h1 : q * q ≤ p * p := Nat.mul_le_mul (by omega) (by omega); omega
        have hm_cov : ∀ q, q.Prime → q ∣ m → q * q ≤ m → q ∈ rest.toList := by
          intro q hq hqm hqsq
          have hmem := hcov q hq hqm hqsq
          simp only [PList.toList, List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact absurd hqm hpdvd
          · exact hmem
        exact ih p m hrest_ok (by omega) hm1 hmlt hm_gt hm_cov
    · have hble : Nat.ble p2 m = false := by
        cases h : Nat.ble p2 m
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true h) hp2m
      rw [hble]
      by_cases hm2 : 2 ≤ m
      · have hble2 : Nat.ble 2 m = true := Nat.ble_eq.mpr hm2
        rw [hble2]
        have hmp : m.Prime := by
          by_contra hnp
          have hmin_p : m.minFac.Prime := Nat.minFac_prime (by omega)
          have hmin_d : m.minFac ∣ m := Nat.minFac_dvd m
          have hmin_sq : m.minFac * m.minFac ≤ m := by
            simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
          have hmem := hcov m.minFac hmin_p hmin_d hmin_sq
          have hge_p : p ≤ m.minFac := by
            simp only [PList.toList, List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact le_refl _
            · exact le_of_lt ((PList.checkOk_spec rest p hrest_ok).1 _ hmem).1
          have : p2 ≤ m.minFac * m.minFac := by rw [hp2]; exact Nat.mul_le_mul hge_p hge_p
          omega
        refine ⟨?_, ?_, by simp, by simp⟩
        · intro pe hpe; simp at hpe; rcases hpe with ⟨rfl, rfl⟩
          exact ⟨hmp, le_refl 1, hmp.factorization_self⟩
        · intro q hq hqm
          have : q = m := (hmp.eq_one_or_self_of_dvd q hqm).resolve_left hq.ne_one
          subst this; simp [hmp.factorization_self]
      · have hm_eq : m = 1 := by omega
        subst hm_eq
        have hble2 : Nat.ble 2 1 = false := by decide
        rw [hble2]
        refine ⟨by simp, ?_, by simp, by simp⟩
        intro q hq hq1
        exact absurd (Nat.dvd_one.mp hq1) hq.ne_one

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def oddPrimes337Tail : PList :=
  match oddPrimes337 with
  | .cons _ _ rest => rest
  | .nil => .nil

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem oddPrimes337_eq_cons : oddPrimes337 = .cons 3 9 oddPrimes337Tail := rfl
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem oddPrimes337Tail_ok : oddPrimes337Tail.checkOk 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem factorLoop_cons_dvd {m p p2 : ℕ} {rest : PList}
    (hp2 : p2 ≤ m) (hpdvd : p ∣ m) :
    factorLoop m (.cons p p2 rest) =
      let (e, r) := stripPow (m / p) p 16
      (p, e + 1) :: factorLoop r rest := by
  simp only [factorLoop, nat_mod_eq, nat_div_eq, Nat.ble_eq.mpr hp2, Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hpdvd)]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem factorOdd_spec {n : ℕ} (hodd : Odd n) (hn1 : 1 ≤ n)
    (hbound : n ≤ 120408 ∨ (3 ∣ n ∧ n ≤ 361224)) :
    IsFactorization n (factorOdd n) := by
  have hgt : ∀ q, q.Prime → q ∣ n → 2 < q := by
    intro q hq hqn
    have hqodd : Odd q := odd_of_dvd hqn hodd
    have hq2 := hq.two_le
    rw [Nat.odd_iff] at hqodd; omega
  rcases hbound with hle | ⟨h3, hle⟩
  · refine factorLoop_spec oddPrimes337 2 n oddPrimes337_ok_bool (le_refl 2) hn1 (by omega) hgt ?_
    intro q hq hqn hqsq
    have hq_lt : q < 347 := by by_contra h; have := Nat.mul_le_mul (by omega : 347 ≤ q) (by omega : 347 ≤ q); omega
    exact mem_oddPrimes337_of_prime hq_lt (odd_of_dvd hqn hodd) hq
  · by_cases h9 : 9 ≤ n
    · unfold factorOdd
      rw [oddPrimes337_eq_cons, factorLoop_cons_dvd h9 h3]
      have hn3_1 : 1 ≤ n / 3 := Nat.div_pos (by omega) (by omega)
      have hstrip := stripPow_spec 16 (n / 3) 3 (by decide) hn3_1 (by omega)
      dsimp only at hstrip
      rcases hsr : stripPow (n / 3) 3 16 with ⟨e, r⟩
      rw [hsr] at hstrip
      dsimp only at hstrip ⊢
      have hn_eq : n = 3 ^ (e + 1) * r := by
        calc n = 3 * (n / 3) := (Nat.mul_div_cancel' h3).symm
          _ = 3 * (3 ^ e * r) := by rw [hstrip.1]
          _ = 3 ^ (e + 1) * r := by rw [Nat.pow_succ]; ring
      have hr_le : r ≤ 120408 := by
        have : 3 * r ≤ n := by
          rw [hn_eq]
          have : 3 ≤ 3 ^ (e + 1) := by
            calc 3 = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.mul_le_mul_right r this
        omega
      have hr_pos : 1 ≤ r := by
        by_contra hr0
        have : r = 0 := by omega
        subst this; simp at hn_eq; omega
      have hr_odd : Odd r := odd_of_dvd (by rw [hn_eq]; exact dvd_mul_left r _) hodd
      have hr_gt : ∀ q, q.Prime → q ∣ r → 3 < q := by
        intro q hq hqr
        have hqodd : Odd q := odd_of_dvd hqr hr_odd
        have hq3 : q ≠ 3 := by intro h; subst h; exact hstrip.2 hqr
        have hq2 := hq.two_le
        rw [Nat.odd_iff] at hqodd; omega
      have hr_cov : ∀ q, q.Prime → q ∣ r → q * q ≤ r → q ∈ oddPrimes337Tail.toList := by
        intro q hq hqr hqsq
        have hq_lt : q < 347 := by by_contra h; have := Nat.mul_le_mul (by omega : 347 ≤ q) (by omega : 347 ≤ q); omega
        have hmem := mem_oddPrimes337_of_prime hq_lt (odd_of_dvd hqr hr_odd) hq
        have hq3 : q ≠ 3 := by intro h; subst h; exact hstrip.2 hqr
        rw [oddPrimes337_eq_cons] at hmem
        simp only [PList.toList, List.mem_cons] at hmem
        exact hmem.resolve_left hq3
      have ih_r := factorLoop_spec oddPrimes337Tail 3 r oddPrimes337Tail_ok (by omega) hr_pos (by omega) hr_gt hr_cov
      have hp3 : Nat.Prime 3 := by decide
      have hfac_n : n.factorization = (3 ^ (e + 1)).factorization + r.factorization := by
        rw [hn_eq]
        exact Nat.factorization_mul (Nat.ne_of_gt (Nat.pow_pos hp3.pos)) (by omega)
      have hfac_3 : n.factorization 3 = e + 1 := by
        rw [hfac_n, Finsupp.add_apply, Nat.Prime.factorization_pow hp3,
          Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hstrip.2, add_zero]
      have hfac_other : ∀ q, q ≠ 3 → n.factorization q = r.factorization q := by
        intro q hq3
        rw [hfac_n, Finsupp.add_apply, Nat.Prime.factorization_pow hp3,
          Finsupp.single_eq_of_ne hq3, zero_add]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro pe hpe
        simp only [List.mem_cons] at hpe
        rcases hpe with rfl | hpe
        · exact ⟨hp3, by omega, hfac_3⟩
        · obtain ⟨hqp, hqe, hqf⟩ := ih_r.1 pe hpe
          have hq_gt : 3 < pe.1 := hr_gt pe.1 hqp (Nat.dvd_of_factorization_pos (by omega))
          exact ⟨hqp, hqe, by rw [hfac_other pe.1 (by omega)]; exact hqf⟩
      · intro q hq hqn
        by_cases hq3 : q = 3
        · subst hq3; simp [hfac_3]
        · have hqr : q ∣ r := by
            rw [hn_eq] at hqn
            exact (Nat.Coprime.dvd_of_dvd_mul_left
              ((hq.coprime_iff_not_dvd.mpr fun h => hq3 ((hp3.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one)).pow_right _) hqn)
          have hmem := ih_r.2.1 q hq hqr
          rw [hfac_other q hq3]
          exact List.mem_cons_of_mem _ hmem
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨?_, ih_r.2.2.1⟩
        intro q hq
        rw [List.mem_map] at hq
        rcases hq with ⟨pe, hpe, rfl⟩
        obtain ⟨hqp, hqe, hqf⟩ := ih_r.1 pe hpe
        exact hr_gt pe.1 hqp (Nat.dvd_of_factorization_pos (by omega))
      · simp only [List.map_cons, List.prod_cons]
        rw [← ih_r.2.2.2]
        exact hn_eq
    · refine factorLoop_spec oddPrimes337 2 n oddPrimes337_ok_bool (le_refl 2) hn1 (by omega) hgt ?_
      intro q hq hqn hqsq
      have hq_lt : q < 347 := by by_contra h; have := Nat.mul_le_mul (by omega : 347 ≤ q) (by omega : 347 ≤ q); omega
      exact mem_oddPrimes337_of_prime hq_lt (odd_of_dvd hqn hodd) hq

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem IsFactorization.minFac_eq {n p e : ℕ} {rest : List (ℕ × ℕ)}
    (hfs : IsFactorization n ((p, e) :: rest)) : n.minFac = p := by
  have hp_info := hfs.1 (p, e) (by simp)
  dsimp only at hp_info
  have hp : p.Prime := hp_info.1
  have hpdvd : p ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hn1 : n ≠ 1 := by
    intro h; subst h; exact hp.ne_one (Nat.dvd_one.mp hpdvd)
  have hmp : n.minFac.Prime := Nat.minFac_prime hn1
  have hmd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmem := hfs.2.1 n.minFac hmp hmd
  simp only [List.mem_cons] at hmem
  rcases hmem with heq | hmem
  · exact (Prod.mk.inj heq).1
  · have hlt : p < n.minFac := by
      have hpairs := hfs.2.2.1
      simp only [List.map_cons, List.pairwise_cons] at hpairs
      exact hpairs.1 n.minFac (List.mem_map.mpr ⟨(n.minFac, n.factorization n.minFac), hmem, rfl⟩)
    have hle : n.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpdvd
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem mem_foldr_mul {acc : ℕ} {ds out : List ℕ} {x : ℕ} :
    x ∈ ds.foldr (fun d l => Nat.mul acc d :: l) out ↔ (∃ d ∈ ds, x = acc * d) ∨ x ∈ out := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldr_cons, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨d', hd', rfl⟩ | hout)
      · exact Or.inl ⟨d, Or.inl rfl, rfl⟩
      · exact Or.inl ⟨d', Or.inr hd', rfl⟩
      · exact Or.inr hout
    · rintro (⟨d', rfl | hd', rfl⟩ | hout)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨d', hd', rfl⟩)
      · exact Or.inr (Or.inr hout)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem mem_mulPowDivs {p : ℕ} : ∀ e acc ds out x,
    (∃ j ≤ e, ∃ d ∈ ds, x = acc * p ^ j * d) ∨ x ∈ out →
    x ∈ mulPowDivs p e acc ds out
  | 0, acc, ds, out, x, h => by
    simp only [mulPowDivs, mem_foldr_mul]
    rcases h with ⟨j, hj, d, hd, rfl⟩ | hout
    · have : j = 0 := by omega
      subst this; exact Or.inl ⟨d, hd, by simp⟩
    · exact Or.inr hout
  | e + 1, acc, ds, out, x, h => by
    simp only [mulPowDivs]
    apply mem_mulPowDivs e (Nat.mul acc p) ds _ x
    rcases h with ⟨j, hj, d, hd, rfl⟩ | hout
    · cases j with
      | zero =>
        right
        rw [mem_foldr_mul]
        exact Or.inl ⟨d, hd, by simp⟩
      | succ j' =>
        left
        refine ⟨j', by omega, d, hd, ?_⟩
        simp only [nat_mul_eq]; rw [Nat.pow_succ']; ring
    · right
      rw [mem_foldr_mul]
      exact Or.inr hout

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem mem_divsOfFactors : ∀ {fs : List (ℕ × ℕ)} {m d : ℕ},
    (∀ pe ∈ fs, pe.1.Prime) →
    m = (fs.map (fun pe => pe.1 ^ pe.2)).prod →
    d ∣ m → d ∈ divsOfFactors fs
  | [], m, d, _, hm, hd => by
    simp only [List.map_nil, List.prod_nil] at hm
    subst hm
    have : d = 1 := Nat.dvd_one.mp hd
    subst this; simp [divsOfFactors]
  | (p, e) :: rest, m, d, hpr, hm, hd => by
    simp only [List.map_cons, List.prod_cons] at hm
    rw [hm] at hd
    obtain ⟨d₁, d₂, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd
    have hp : p.Prime := hpr (p, e) (by simp)
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd1
    have hd2_mem := mem_divsOfFactors (fun pe hpe => hpr pe (List.mem_cons_of_mem _ hpe)) rfl hd2
    simp only [divsOfFactors]
    exact mem_mulPowDivs e 1 (divsOfFactors rest) [] (p ^ j * d₂)
      (Or.inl ⟨j, hj, d₂, hd2_mem, by simp⟩)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem mem_divisorsOdd {m d : ℕ} (hodd : Odd m) (hm1 : 1 ≤ m) (hle : m ≤ 120408)
    (hd : d ∣ m) : d ∈ divisorsOdd m := by
  have hfs := factorOdd_spec hodd hm1 (Or.inl hle)
  exact mem_divsOfFactors (fun pe hpe => (hfs.1 pe hpe).1) hfs.2.2.2 hd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def nbBound (t p : Nat) : Nat :=
  Nat.div (Nat.mul t (Nat.sub (Nat.add (Nat.mul p p) p) 1)) (Nat.mul p (Nat.mul p p))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem nbBound_eq (t p : ℕ) : nbBound t p = nonabelianBoundArith t p := by
  unfold nbBound nonabelianBoundArith
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]
  have : p * (p * p) = p ^ 3 := by ring
  rw [this]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def hasArrowExpLoop (t a p q : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, qi =>
    match Nat.beq (Nat.mod (Nat.sub qi 1) p) 0 with
    | true =>
      match Nat.ble (Nat.mul (Nat.mul a (Nat.mul p p)) qi) (Nat.mul t (Nat.sub (Nat.add qi (Nat.mul p p)) 1)) with
      | true => true
      | false => hasArrowExpLoop t a p q rem (Nat.mul qi q)
    | false => hasArrowExpLoop t a p q rem (Nat.mul qi q)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def hasArrowPair (t a p q eq : Nat) : Bool :=
  match Nat.beq p q with
  | true => false
  | false => hasArrowExpLoop t a p q eq q

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def hasOutArrow (fs : List (Nat × Nat)) (t a p : Nat) : Bool :=
  listAny (fun (q, eq) => hasArrowPair t a p q eq) fs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def hasInArrow (fs : List (Nat × Nat)) (t a p ep : Nat) : Bool :=
  listAny (fun (q, _) => hasArrowPair t a q p ep) fs

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def maxArrowExpLoop (t p q : Nat) : Nat → Nat → Nat → Nat
  | 0, _, best => best
  | rem + 1, qi, best =>
    let best' :=
      match Nat.beq (Nat.mod (Nat.sub qi 1) p) 0 with
      | true =>
        let b := Nat.div (Nat.mul t (Nat.sub (Nat.add qi (Nat.mul p p)) 1)) (Nat.mul (Nat.mul p p) qi)
        match Nat.ble (Nat.add best 1) b with | true => b | false => best
      | false => best
    maxArrowExpLoop t p q rem (Nat.mul qi q) best'

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def maxArrowBound (fs : List (Nat × Nat)) (t : Nat) : Nat :=
  fs.foldl (fun acc (p, _) =>
    fs.foldl (fun acc2 (q, eq) =>
      match Nat.beq p q with | true => acc2 | false => maxArrowExpLoop t p q eq q acc2) acc) 0

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem hasArrowExpLoop_false_spec (t a p q : ℕ) :
    ∀ rem k, hasArrowExpLoop t a p q rem (q ^ k) = false →
    ∀ i, k ≤ i → i < k + rem →
      ¬ (p ∣ q ^ i - 1 ∧ a * p ^ 2 * q ^ i ≤ t * (q ^ i + p ^ 2 - 1))
  | 0, k, _, i, h1, h2 => by omega
  | rem + 1, k, h, i, h1, h2 => by
    simp only [hasArrowExpLoop] at h
    have hstep : q ^ k * q = q ^ (k + 1) := by rw [Nat.pow_succ]
    by_cases hik : i = k
    · subst hik
      rintro ⟨hdvd, hineq⟩
      have hmod : Nat.beq (Nat.mod (Nat.sub (q ^ i) 1) p) 0 = true := by
        rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdvd
      rw [hmod] at h
      have hble : Nat.ble (Nat.mul (Nat.mul a (Nat.mul p p)) (q ^ i))
          (Nat.mul t (Nat.sub (Nat.add (q ^ i) (Nat.mul p p)) 1)) = true := by
        rw [Nat.ble_eq]
        have hp2 : p * p = p ^ 2 := by ring
        simpa [hp2] using hineq
      rw [hble] at h; contradiction
    · have hrec : hasArrowExpLoop t a p q rem (q ^ (k + 1)) = false := by
        rw [← hstep]
        split at h
        · split at h
          · contradiction
          · exact h
        · exact h
      exact hasArrowExpLoop_false_spec t a p q rem (k + 1) hrec i (by omega) (by omega)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem hasArrowPair_false_of {t a p q eq : ℕ} (ht0 : t ≠ 0)
    (heq : t.factorization q = eq) (h : hasArrowPair t a p q eq = false) :
    ¬ HasArrowArith t a p q := by
  rintro ⟨hp, hq, hpt, hqt, hne, i, hi, hqi, hdvd, hineq⟩
  simp only [hasArrowPair] at h
  have hneq : Nat.beq p q = false := by
    cases hb : Nat.beq p q
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hne
  simp only [hneq] at h
  have hi_le : i ≤ eq := by
    rw [← heq]
    exact (hq.pow_dvd_iff_le_factorization ht0).mp hqi
  have h' : hasArrowExpLoop t a p q eq (q ^ 1) = false := by simpa using h
  exact hasArrowExpLoop_false_spec t a p q eq 1 h' i hi (by omega) ⟨hdvd, hineq⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem hasOutArrow_false_spec {t a p : ℕ} {fs : List (ℕ × ℕ)}
    (ht0 : t ≠ 0) (hfs : IsFactorization t fs) (h : hasOutArrow fs t a p = false) :
    ∀ q, ¬ HasArrowArith t a p q := by
  intro q hq
  have hmem : (q, t.factorization q) ∈ fs := hfs.2.1 q hq.2.1 hq.2.2.2.1
  have hpair := (listAny_eq_false_iff.mp h) (q, t.factorization q) hmem
  exact hasArrowPair_false_of ht0 rfl hpair hq

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem hasInArrow_false_spec {t a p ep : ℕ} {fs : List (ℕ × ℕ)}
    (ht0 : t ≠ 0) (hfs : IsFactorization t fs) (hpe : (p, ep) ∈ fs)
    (h : hasInArrow fs t a p ep = false) :
    ∀ q, ¬ HasArrowArith t a q p := by
  intro q hq
  have hmem : (q, t.factorization q) ∈ fs := hfs.2.1 q hq.1 hq.2.2.1
  have hpair := (listAny_eq_false_iff.mp h) (q, t.factorization q) hmem
  have hep : t.factorization p = ep := (hfs.1 (p, ep) hpe).2.2
  exact hasArrowPair_false_of ht0 hep hpair hq

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem maxArrowExpLoop_ge_best (t p q : ℕ) :
    ∀ rem qi best, best ≤ maxArrowExpLoop t p q rem qi best
  | 0, _, best => le_refl best
  | rem + 1, qi, best => by
    simp only [maxArrowExpLoop]
    have hle : best ≤ (match Nat.beq (Nat.mod (Nat.sub qi 1) p) 0 with
      | true =>
        let b := Nat.div (Nat.mul t (Nat.sub (Nat.add qi (Nat.mul p p)) 1)) (Nat.mul (Nat.mul p p) qi)
        match Nat.ble (Nat.add best 1) b with | true => b | false => best
      | false => best) := by
      split
      · dsimp only
        split
        · rename_i hble; have hle' : best + 1 ≤ _ := Nat.le_of_ble_eq_true hble; omega
        · exact le_refl best
      · exact le_refl best
    exact le_trans hle (maxArrowExpLoop_ge_best t p q rem (Nat.mul qi q) _)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem maxArrowExpLoop_spec (t p q : ℕ) :
    ∀ rem k best i, k ≤ i → i < k + rem → p ∣ q ^ i - 1 →
      t * (q ^ i + p ^ 2 - 1) / (p ^ 2 * q ^ i) ≤ maxArrowExpLoop t p q rem (q ^ k) best
  | 0, k, _, i, h1, h2, _ => by omega
  | rem + 1, k, best, i, h1, h2, hdvd => by
    simp only [maxArrowExpLoop]
    have hstep : q ^ k * q = q ^ (k + 1) := by rw [Nat.pow_succ]
    by_cases hik : i = k
    · subst hik
      have hmod : Nat.beq (Nat.mod (Nat.sub (q ^ i) 1) p) 0 = true := by
        rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdvd
      rw [hmod]
      dsimp only
      have hp2 : p * p = p ^ 2 := by ring
      have hle_b : t * (q ^ i + p ^ 2 - 1) / (p ^ 2 * q ^ i) ≤
          (match Nat.ble (Nat.add best 1)
            (Nat.div (Nat.mul t (Nat.sub (Nat.add (q ^ i) (Nat.mul p p)) 1))
              (Nat.mul (Nat.mul p p) (q ^ i))) with
          | true => Nat.div (Nat.mul t (Nat.sub (Nat.add (q ^ i) (Nat.mul p p)) 1))
              (Nat.mul (Nat.mul p p) (q ^ i))
          | false => best) := by
        simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]
        split
        · simp [hp2]
        · rename_i hble
          have hnot : ¬ (best + 1 ≤ t * (q ^ i + p ^ 2 - 1) / (p ^ 2 * q ^ i)) := by
            intro h
            have : Nat.ble (best + 1) (t * (q ^ i + p * p - 1) / (p * p * q ^ i)) = true := by
              rw [Nat.ble_eq]; simpa [hp2] using h
            rw [this] at hble; contradiction
          omega
      exact le_trans hle_b (maxArrowExpLoop_ge_best t p q rem _ _)
    · rw [show Nat.mul (q ^ k) q = q ^ (k + 1) from hstep]
      exact maxArrowExpLoop_spec t p q rem (k + 1) _ i (by omega) (by omega) hdvd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem foldl_max_mono {α : Type} (f : ℕ → α → ℕ)
    (hmono : ∀ acc x, acc ≤ f acc x) :
    ∀ (l : List α) (init : ℕ), init ≤ l.foldl f init
  | [], init => le_refl init
  | x :: xs, init => le_trans (hmono init x) (foldl_max_mono f hmono xs (f init x))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem foldl_ge_elem {α : Type} (f : ℕ → α → ℕ)
    (hmono : ∀ acc x, acc ≤ f acc x) :
    ∀ (l : List α) (init : ℕ) (x : α), x ∈ l → ∀ b, (∀ a, b ≤ f a x) → b ≤ l.foldl f init
  | [], _, _, hx, _, _ => by simp at hx
  | y :: ys, init, x, hx, b, hb => by
    simp only [List.foldl_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | hmem
    · exact le_trans (hb init) (foldl_max_mono f hmono ys (f init x))
    · exact foldl_ge_elem f hmono ys (f init y) x hmem b hb

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem maxArrowBound_spec {t k p q : ℕ} {fs : List (ℕ × ℕ)}
    (ht0 : t ≠ 0) (hfs : IsFactorization t fs) (harr : HasArrowArith t k p q) :
    k ≤ maxArrowBound fs t := by
  rcases harr with ⟨hp, hq, hpt, hqt, hne, i, hi, hqi, hdvd, hineq⟩
  have hmem_p : (p, t.factorization p) ∈ fs := hfs.2.1 p hp hpt
  have hmem_q : (q, t.factorization q) ∈ fs := hfs.2.1 q hq hqt
  have hi_le : i ≤ t.factorization q := (hq.pow_dvd_iff_le_factorization ht0).mp hqi
  have hpos : 0 < p ^ 2 * q ^ i := Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos)
  have hk_le : k ≤ t * (q ^ i + p ^ 2 - 1) / (p ^ 2 * q ^ i) := by
    rw [Nat.le_div_iff_mul_le hpos]
    simpa [Nat.mul_assoc] using hineq
  have hinner_mono : ∀ p' acc (qe : ℕ × ℕ),
      acc ≤ (match Nat.beq p' qe.1 with | true => acc | false => maxArrowExpLoop t p' qe.1 qe.2 qe.1 acc) := by
    intro p' acc qe
    split
    · exact le_refl acc
    · exact maxArrowExpLoop_ge_best t p' qe.1 qe.2 qe.1 acc
  have houter_mono : ∀ acc (pe : ℕ × ℕ),
      acc ≤ fs.foldl (fun acc2 (q', eq') =>
        match Nat.beq pe.1 q' with | true => acc2 | false => maxArrowExpLoop t pe.1 q' eq' q' acc2) acc := by
    intro acc pe
    exact foldl_max_mono _ (hinner_mono pe.1) fs acc
  refine le_trans hk_le ?_
  unfold maxArrowBound
  refine foldl_ge_elem _ houter_mono fs 0 (p, t.factorization p) hmem_p _ ?_
  intro a
  refine foldl_ge_elem _ (hinner_mono p) fs a (q, t.factorization q) hmem_q _ ?_
  intro a2
  dsimp only
  have hneq : Nat.beq p q = false := by
    cases hb : Nat.beq p q
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) hne
  simp only [hneq]
  simpa using maxArrowExpLoop_spec t p q (t.factorization q) 1 a2 i hi (by omega) hdvd

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def inLiftBool (vt : VTree) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, h, d, c, w =>
    match Nat.beq d 1 with
    | true => Nat.beq w c
    | false =>
      match vt.lookup h with
      | none => true
      | some sh =>
        match sh.mem w with
        | false => false
        | true =>
          listAll (fun (r, _) =>
            let t := Nat.div h r
            let d' := Nat.div d r
            let den := Nat.sub (Nat.mul r r) 1
            match Nat.beq d' 1 with
            | true =>
              let rw := Nat.mul r w
              match Nat.ble c rw with
              | false => false
              | true =>
                let num := Nat.sub rw c
                match Nat.beq (Nat.mod num den) 0 with
                | false => false
                | true =>
                  let f := Nat.div num den
                  if Nat.ble 1 f && Nat.ble f c && Nat.beq (Nat.mod f 2) 1 && Nat.beq (Nat.mod f r) (Nat.mod c r) then
                    match Nat.beq (Nat.mod t r) 0 with
                    | true => true
                    | false =>
                      listAny (fun u =>
                        match Nat.beq (Nat.mod u r) (Nat.mod t r) with
                        | false => false
                        | true =>
                          match vt.lookup u with
                          | none => true
                          | some su => su.mem f) (divisorsOdd t)
                  else false
            | false =>
              match vt.lookup t with
              | none => true
              | some st =>
                let uds := if Nat.beq (Nat.mod t r) 0 then [] else divisorsOdd t
                st.any fun b =>
                  let rw := Nat.mul r w
                  match Nat.ble b rw with
                  | false => false
                  | true =>
                    let num := Nat.sub rw b
                    match Nat.beq (Nat.mod num den) 0 with
                    | false => false
                    | true =>
                      let f := Nat.div num den
                      if Nat.ble 1 f && Nat.ble f b && Nat.beq (Nat.mod f 2) 1 && Nat.beq (Nat.mod f r) (Nat.mod b r) then
                        let fixedOk :=
                          match Nat.beq (Nat.mod t r) 0 with
                          | true => true
                          | false =>
                            listAny (fun u =>
                              match Nat.beq (Nat.mod u r) (Nat.mod t r) with
                              | false => false
                              | true =>
                                match vt.lookup u with
                                | none => true
                                | some su => su.mem f) uds
                        if fixedOk then inLiftBool vt fuel t d' c b else false
                      else false) (factorOdd d)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem inLiftBool_sound (M : SieveModel) (vt : VTree) :
    ∀ fuel {h d c w : ℕ}, Odd h → h ≤ 120408 → d ∣ h →
    (∀ t' ≤ h, ∀ s', vt.lookup t' = some s' → ∀ k', M.Valid t' k' → s'.mem k' = true) →
    M.ValidLift h d c w →
    inLiftBool vt fuel h d c w = true
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, h, d, c, w, hodd, hbound, hd, hv, hlift => by
    simp only [inLiftBool]
    by_cases hd1 : d = 1
    · subst hd1
      have hw : w = c := M.valid_lift_one h c w hlift
      simp [hw]
    · have hd1_f : Nat.beq d 1 = false := by
        cases hb : Nat.beq d 1
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) hd1
      simp only [hd1_f]
      cases hlu : vt.lookup h with
      | none => rfl
      | some sh =>
        have hwm : sh.mem w = true := hv h (le_refl h) sh hlu w (M.valid_lift_valid h d c w hodd hlift)
        simp only [hwm]
        rw [listAll_iff]
        intro ⟨r, er⟩ hmem
        have hd_odd : Odd d := odd_of_dvd hd hodd
        have hd_pos : 1 ≤ d := by
          rcases hd_odd with ⟨m, rfl⟩; omega
        have hd_le : d ≤ 120408 := le_trans (Nat.le_of_dvd (pos_of_odd hodd) hd) hbound
        have hfs_d := factorOdd_spec hd_odd hd_pos (Or.inl hd_le)
        have hr_info := hfs_d.1 (r, er) hmem
        dsimp only at hr_info
        have hr_prime : r.Prime := hr_info.1
        have hrd : r ∣ d := Nat.dvd_of_factorization_pos (by omega)
        have hr3 : 3 ≤ r := by
          have hro : Odd r := odd_of_dvd hrd hd_odd
          have := hr_prime.two_le
          rw [Nat.odd_iff] at hro; omega
        obtain ⟨b, f, hlift', heq, hf1, hfb, hfodd, hfr, hfixed⟩ :=
          M.valid_lift_step h d c w r hodd hr_prime hrd hd hlift
        have hr2 : r ^ 2 = r * r := by ring
        rw [hr2] at heq
        have hden_pos : 0 < r * r - 1 := by have := Nat.mul_le_mul hr3 hr3; omega
        have hbrw : b ≤ r * w := by omega
        have hnum_eq : r * w - b = (r * r - 1) * f := by omega
        have hmod0 : (r * w - b) % (r * r - 1) = 0 := by
          rw [hnum_eq, Nat.mul_mod_right]
        have hf_eq : (r * w - b) / (r * r - 1) = f := by
          rw [hnum_eq, Nat.mul_div_cancel_left f hden_pos]
        have hhr_dvd : h / r ∣ h := Nat.div_dvd_of_dvd (dvd_trans hrd hd)
        have ht_odd : Odd (h / r) := odd_of_dvd hhr_dvd hodd
        have ht_pos : 1 ≤ h / r := pos_of_odd ht_odd
        have ht_le_h : h / r ≤ h := Nat.div_le_self h r
        have ht_le : h / r ≤ 120408 := le_trans ht_le_h hbound
        have hfixed_bool : (match Nat.beq (Nat.mod (h / r) r) 0 with
            | true => true
            | false =>
              listAny (fun u =>
                match Nat.beq (Nat.mod u r) (Nat.mod (h / r) r) with
                | false => false
                | true =>
                  match vt.lookup u with
                  | none => true
                  | some su => su.mem f) (divisorsOdd (h / r))) = true := by
          cases htr : Nat.beq (Nat.mod (h / r) r) 0
          · have hnotdvd : ¬ r ∣ h / r := by
              intro hdiv
              have : Nat.beq (Nat.mod (h / r) r) 0 = true := by
                rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdiv
              rw [this] at htr; contradiction
            obtain ⟨u, huh, hur, huv⟩ := hfixed hnotdvd
            rw [listAny_iff]
            refine ⟨u, mem_divisorsOdd ht_odd ht_pos ht_le huh, ?_⟩
            have hbeq : Nat.beq (Nat.mod u r) (Nat.mod (h / r) r) = true := by
              rw [Nat.beq_eq]; exact hur
            rw [hbeq]
            cases hlu_u : vt.lookup u with
            | none => rfl
            | some su =>
              have hu_le : u ≤ h := le_trans (Nat.le_of_dvd (by omega) huh) ht_le_h
              exact hv u hu_le su hlu_u f huv
          · rfl
        have hconds : (Nat.ble 1 f && Nat.ble f b && Nat.beq (Nat.mod f 2) 1 &&
            Nat.beq (Nat.mod f r) (Nat.mod b r)) = true := by
          rw [Nat.odd_iff] at hfodd
          simp [Nat.ble_eq, nat_mod_eq, hf1, hfb, hfodd, hfr]
        dsimp only
        cases hd'1 : Nat.beq (Nat.div d r) 1
        · 
          simp only [nat_div_eq]
          cases hlu_t : vt.lookup (h / r) with
          | none => rfl
          | some st =>
            have hbm : st.mem b = true :=
              hv (h / r) ht_le_h st hlu_t b (M.valid_lift_valid (h / r) (d / r) c b ht_odd hlift')
            by_contra hfalse
            have hfalse' := Bool.eq_false_iff.mpr hfalse
            have hstep_b := NSet.any_false_of_mem hfalse' hbm
            have hble_b : Nat.ble b (r * w) = true := Nat.ble_eq.mpr hbrw
            have hmod_b : Nat.beq ((r * w - b) % (r * r - 1)) 0 = true := by
              rw [Nat.beq_eq]; exact hmod0
            simp only [nat_mul_eq, nat_sub_eq, nat_mod_eq, hble_b, hmod_b, hf_eq] at hstep_b
            have hconds' : (Nat.ble 1 f && Nat.ble f b && Nat.beq (f % 2) 1 &&
                Nat.beq (f % r) (b % r)) = true := by
              simpa [nat_mod_eq] using hconds
            simp only [hconds', ↓reduceIte] at hstep_b
            have huds_fixed : (match Nat.beq ((h / r) % r) 0 with
                | true => true
                | false =>
                  listAny (fun u =>
                    match Nat.beq (u % r) ((h / r) % r) with
                    | false => false
                    | true =>
                      match vt.lookup u with
                      | none => true
                      | some su => su.mem f)
                    (if Nat.beq ((h / r) % r) 0 then [] else divisorsOdd (h / r))) = true := by
              cases htr : Nat.beq ((h / r) % r) 0
              · simp only [Bool.false_eq_true, ↓reduceIte]
                simpa [nat_mod_eq, htr] using hfixed_bool
              · rfl
            simp only [huds_fixed, ↓reduceIte] at hstep_b
            have hd'_dvd : d / r ∣ h / r := Nat.div_dvd_div hrd hd
            have hrec := inLiftBool_sound M vt fuel ht_odd ht_le hd'_dvd
              (fun t' ht' => hv t' (le_trans ht' ht_le_h)) hlift'
            rw [hrec] at hstep_b; contradiction
        · 
          have hd'_eq : d / r = 1 := Nat.eq_of_beq_eq_true hd'1
          rw [hd'_eq] at hlift'
          have hbc : b = c := M.valid_lift_one (h / r) c b hlift'
          subst hbc
          have hble_b : Nat.ble b (r * w) = true := Nat.ble_eq.mpr hbrw
          have hmod_b : Nat.beq ((r * w - b) % (r * r - 1)) 0 = true := by
            rw [Nat.beq_eq]; exact hmod0
          have hconds' : (Nat.ble 1 f && Nat.ble f b && Nat.beq (f % 2) 1 &&
              Nat.beq (f % r) (b % r)) = true := by
            simpa [nat_mod_eq] using hconds
          simp only [nat_mul_eq, nat_sub_eq, nat_div_eq, nat_mod_eq, hble_b, hmod_b, hf_eq, hconds', ↓reduceIte]
          simpa [nat_mod_eq] using hfixed_bool

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkAPGo (s : NSet) (step bound : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, k =>
    match Nat.ble k bound with
    | false => true
    | true => match s.mem k with | true => checkAPGo s step bound fuel (Nat.add k step) | false => false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkAP (s : NSet) (rem step bound : Nat) : Bool :=
  checkAPGo s step bound (Nat.add (Nat.div bound step) 2) rem

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem checkAPGo_sound (s : NSet) (step bound : ℕ) :
    ∀ fuel start j, checkAPGo s step bound fuel start = true →
    j < fuel → start + j * step ≤ bound → s.mem (start + j * step) = true
  | 0, _, _, _, hj, _ => by omega
  | fuel + 1, start, j, h, hj, hle => by
    simp only [checkAPGo, nat_add_eq] at h
    have hble : Nat.ble start bound = true := Nat.ble_eq.mpr (by omega)
    simp only [hble] at h
    cases hsm : s.mem start
    · simp only [hsm] at h; contradiction
    · simp only [hsm] at h
      cases j with
      | zero => simpa using hsm
      | succ j' =>
        have hshift : start + (j' + 1) * step = (start + step) + j' * step := by ring
        rw [hshift] at hle ⊢
        exact checkAPGo_sound s step bound fuel (start + step) j' h (by omega) hle

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem checkAP_sound (s : NSet) (rem step bound : ℕ)
    (h : checkAP s rem step bound = true) {k : ℕ} (hk_le : k ≤ bound) (hk_mod : k % step = rem) :
    s.mem k = true := by
  have hk_eq : rem + (k / step) * step = k := by
    have := Nat.div_add_mod k step
    rw [hk_mod] at this; linarith
  have hj_lt : k / step < bound / step + 2 := by
    have := Nat.div_le_div_right hk_le (c := step); omega
  have hres := checkAPGo_sound s step bound (bound / step + 2) rem (k / step)
    (by simpa [checkAP, nat_add_eq, nat_div_eq] using h) hj_lt (by omega)
  rwa [hk_eq] at hres

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkNilpotent (vt : VTree) (s : NSet) (t : Nat) : List (Nat × Nat) → Nat → Bool
  | [], acc => s.mem acc
  | (p, e) :: rest, acc =>
    let pe := Nat.pow p e
    match Nat.ble t pe with
    | true => false
    | false =>
      match vt.lookup pe with
      | none => false
      | some spe => spe.all fun kp => checkNilpotent vt s t rest (Nat.mul acc kp)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem checkNilpotent_sound (M : SieveModel) (vt : VTree) (s : NSet) (t : ℕ)
    (hv : ∀ t' < t, ∀ s', vt.lookup t' = some s' → ∀ k', M.Valid t' k' → s'.mem k' = true) :
    ∀ (fs : List (ℕ × ℕ)) (m acc k : ℕ),
      Odd m → IsFactorization m fs →
      M.Valid m k → (∀ p q, ¬ HasArrowArith m k p q) →
      checkNilpotent vt s t fs acc = true →
      s.mem (acc * k) = true
  | [], m, acc, k, _, hfs, hvk, _, hchk => by
    have hm : m = 1 := by simpa using hfs.2.2.2
    subst hm
    have hk : k = 1 := M.valid_one k hvk
    subst hk
    simpa [checkNilpotent] using hchk
  | (p, e) :: rest, m, acc, k, hodd, hfs, hvk, hnoarr, hchk => by
    simp only [checkNilpotent, nat_pow_eq] at hchk
    cases hle : Nat.ble t (p ^ e)
    · simp only [hle] at hchk
      have hpe_lt : p ^ e < t := by
        by_contra hge
        have : Nat.ble t (p ^ e) = true := Nat.ble_eq.mpr (by omega)
        rw [this] at hle; contradiction
      cases hlu : vt.lookup (p ^ e) with
      | none => rw [hlu] at hchk; contradiction
      | some spe =>
        rw [hlu] at hchk
        set m' := (rest.map (fun pe => pe.1 ^ pe.2)).prod
        have hm_eq : m = p ^ e * m' := by
          have := hfs.2.2.2
          simp only [List.map_cons, List.prod_cons] at this
          exact this
        have hp_info := hfs.1 (p, e) (by simp)
        have hp : p.Prime := hp_info.1
        have hcop : Nat.Coprime (p ^ e) m' := by
          apply Nat.Coprime.pow_left
          apply coprime_list_prod_right
          intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨⟨q, eq⟩, hqmem, rfl⟩
          have hq : q.Prime := (hfs.1 (q, eq) (List.mem_cons_of_mem _ hqmem)).1
          have hlt : p < q := by
            have hpairs := hfs.2.2.1
            simp only [List.map_cons, List.pairwise_cons] at hpairs
            exact hpairs.1 q (List.mem_map.mpr ⟨(q, eq), hqmem, rfl⟩)
          apply Nat.Coprime.pow_right
          exact hp.coprime_iff_not_dvd.mpr fun h =>
            by have := (hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one; omega
        rw [hm_eq] at hodd hvk hnoarr
        obtain ⟨kp, km, hv_p, hv_m', hk_eq⟩ :=
          M.valid_nilpotent_mul (p ^ e) m' k hodd hcop hvk hnoarr
        have hodd_p : Odd (p ^ e) := odd_of_dvd (dvd_mul_right _ _) hodd
        have hodd_m' : Odd m' := odd_of_dvd (dvd_mul_left _ _) hodd
        have hkp_le : kp ≤ p ^ e := (M.valid_pos_le (p ^ e) kp hodd_p hv_p).2.1
        have hkp_mem : spe.mem kp = true := hv (p ^ e) hpe_lt spe hlu kp hv_p
        have hchk_rest := NSet.all_true_of_mem hchk hkp_mem
        have hnoarr' : ∀ p' q', ¬ HasArrowArith m' km p' q' := by
          intro p' q' h
          rw [hk_eq] at hnoarr
          exact hnoarr p' q' (h.of_mul_right hkp_le)
        have hfs_m' : IsFactorization m' rest := by
          have hm'_pos : m' ≠ 0 := by rcases hodd_m' with ⟨u, hu⟩; omega
          have hfac_m : (p ^ e * m').factorization = (p ^ e).factorization + m'.factorization :=
            Nat.factorization_mul (Nat.ne_of_gt (Nat.pow_pos hp.pos)) hm'_pos
          refine ⟨?_, ?_, (List.pairwise_cons.mp hfs.2.2.1).2, rfl⟩
          · intro pe hpe
            obtain ⟨hq, hqe, hqf⟩ := hfs.1 pe (List.mem_cons_of_mem _ hpe)
            have hlt : p < pe.1 := by
              have hpairs := hfs.2.2.1
              simp only [List.map_cons, List.pairwise_cons] at hpairs
              exact hpairs.1 pe.1 (List.mem_map.mpr ⟨pe, hpe, rfl⟩)
            rw [hm_eq, hfac_m, Finsupp.add_apply, Nat.Prime.factorization_pow hp,
              Finsupp.single_eq_of_ne (by omega : pe.1 ≠ p), zero_add] at hqf
            exact ⟨hq, hqe, hqf⟩
          · intro q hq hqm'
            have hqm : q ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hqm' _
            have hmem := hfs.2.1 q hq hqm
            have hqp : q ≠ p := by
              intro h
              have hpm' : p ∣ m' := h ▸ hqm'
              have hd1 : p ∣ Nat.gcd (p ^ e) m' := Nat.dvd_gcd (dvd_pow_self p (by omega)) hpm'
              rw [hcop.gcd_eq_one] at hd1; exact hp.ne_one (Nat.dvd_one.mp hd1)
            have hfq : m.factorization q = m'.factorization q := by
              rw [hm_eq, hfac_m, Finsupp.add_apply, Nat.Prime.factorization_pow hp,
                Finsupp.single_eq_of_ne hqp, zero_add]
            simp only [List.mem_cons] at hmem
            rcases hmem with heq | hmem
            · exact absurd (Prod.mk.inj heq).1 hqp
            · rwa [hfq] at hmem
        have ih := checkNilpotent_sound M vt s t hv rest m' (acc * kp) km hodd_m' hfs_m' hv_m' hnoarr' hchk_rest
        rw [hk_eq, ← Nat.mul_assoc]
        exact ih
    · rw [hle] at hchk; contradiction

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkSylowContains (vt : VTree) (s : NSet) (t p e : Nat) : Bool :=
  let x := Nat.pow p e
  let h := Nat.div t x
  if Nat.ble t h then false
  else
    let singleOk :=
      listAll (fun d =>
        let hd := Nat.div h d
        if Nat.ble t hd then false
        else
          match vt.lookup hd with
          | none => false
          | some sc =>
            let step := Nat.div (Nat.sub x 1) d
            if Nat.beq d 1 then
              sc.all fun c => s.mem (Nat.add c (Nat.mul step c))
            else
              match vt.lookup h with
              | none => false
              | some sh =>
                sc.all fun c =>
                  sh.all fun w =>
                    if s.mem (Nat.add w (Nat.mul step c)) then true
                    else !(inLiftBool vt 10 h d c w)) (divisorsOdd (Nat.gcd h (Nat.sub x 1)))
    if !singleOk then false
    else if !(Nat.beq e 2) then true
    else
      let ds := divisorsOdd (Nat.gcd h (Nat.sub p 1))
      listAll (fun d =>
        listAll (fun e' =>
          if Nat.ble (Nat.add e' 1) d then true
          else
            listAll (fun z =>
              if !(Nat.beq (Nat.mod z d) 0) || !(Nat.beq (Nat.mod z e') 0) then true
              else
                let hz := Nat.div h z
                let hd := Nat.div h d
                let he := Nat.div h e'
                if Nat.ble t hz || Nat.ble t hd || Nat.ble t he then false
                else
                  match vt.lookup hz, vt.lookup hd, vt.lookup he, vt.lookup h with
                  | some sc, some sa, some sb, some sh =>
                    let s1 := Nat.div (Nat.sub p 1) d
                    let s2 := Nat.div (Nat.sub p 1) e'
                    let s3 := Nat.div (Nat.mul (Nat.sub p 1) (Nat.sub p 1)) z
                    let zd := Nat.div z d
                    let ze := Nat.div z e'
                    let checkAB (c a b : Nat) : Bool :=
                      if Nat.beq d 1 then
                        let w := a
                        if s.mem (Nat.add (Nat.add (Nat.add w (Nat.mul s1 a)) (Nat.mul s2 b)) (Nat.mul s3 c)) then true
                        else !(inLiftBool vt 10 h e' b w)
                      else
                        sh.all fun w =>
                          if s.mem (Nat.add (Nat.add (Nat.add w (Nat.mul s1 a)) (Nat.mul s2 b)) (Nat.mul s3 c)) then true
                          else if !(inLiftBool vt 10 h d a w) then true
                          else !(inLiftBool vt 10 h e' b w)
                    let checkA (c a : Nat) : Bool :=
                      if Nat.beq ze 1 then checkAB c a c
                      else sb.all fun b =>
                        if !(inLiftBool vt 10 he ze c b) then true
                        else checkAB c a b
                    sc.all fun c =>
                      if Nat.beq zd 1 then checkA c c
                      else sa.all fun a =>
                        if !(inLiftBool vt 10 hd zd c a) then true
                        else checkA c a
                  | _, _, _, _ => false) (divisorsOdd (Nat.gcd h (Nat.mul d e')))) ds) ds

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def findLargestForced (fs : List (Nat × Nat)) (t a : Nat) : Option (Nat × Nat) :=
  fs.foldl (fun acc (p, e) =>
    if Nat.ble e 2 then if hasOutArrow fs t a p then acc else some (p, e) else acc) none

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem findLargestForced_sound : ∀ (fs l : List (ℕ × ℕ)) (t a : ℕ) (init : Option (ℕ × ℕ)) (p e : ℕ),
    (∀ p' e', init = some (p', e') → (p', e') ∈ fs ∧ e' ≤ 2 ∧ hasOutArrow fs t a p' = false) →
    (∀ x ∈ l, x ∈ fs) →
    l.foldl (fun acc (p, e) =>
      if Nat.ble e 2 then if hasOutArrow fs t a p then acc else some (p, e) else acc) init = some (p, e) →
    (p, e) ∈ fs ∧ e ≤ 2 ∧ hasOutArrow fs t a p = false
  | _, [], _, _, init, p, e, hinit, _, hres => hinit p e hres
  | fs, (p0, e0) :: rest, t, a, init, p, e, hinit, hsub, hres => by
    simp only [List.foldl_cons] at hres
    refine findLargestForced_sound fs rest t a _ p e ?_ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hres
    intro p' e' h'
    by_cases he0 : Nat.ble e0 2 = true
    · rw [he0] at h'; simp only [↓reduceIte] at h'
      by_cases hout : hasOutArrow fs t a p0 = true
      · rw [hout] at h'; simp only [↓reduceIte] at h'; exact hinit p' e' h'
      · have houtf : hasOutArrow fs t a p0 = false := by cases h : hasOutArrow fs t a p0 <;> simp_all
        rw [houtf] at h'; simp only [Bool.false_eq_true, ↓reduceIte] at h'
        have heq := Option.some.inj h'
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨hsub (p0, e0) (by simp), Nat.le_of_ble_eq_true he0, houtf⟩
    · have he0f : Nat.ble e0 2 = false := by cases h : Nat.ble e0 2 <;> simp_all
      rw [he0f] at h'; simp only [Bool.false_eq_true, ↓reduceIte] at h'
      exact hinit p' e' h'

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def checkVEntry (vt : VTree) (t : Nat) (s : NSet) : Bool :=
  if Nat.beq t 1 then s.mem 1
  else if Nat.beq (Nat.mod t 2) 0 || Nat.ble 100000 t then false
  else
    let fs := factorOdd t
    match findLargestForced fs t 0 with
    | some (p, e) => checkSylowContains vt s t p e
    | none =>
      match fs with
      | [] => false
      | [(p, _)] =>
        if s.mem t then checkAP s (Nat.mod t 16) 16 (nbBound t p) else false
      | (pmin, _) :: _ =>
        let b1 := nbBound t pmin
        let b2 := maxArrowBound fs t
        let b := if Nat.ble b1 b2 then b1 else b2
        if checkNilpotent vt s t fs 1 then checkAP s (Nat.mod t 16) 16 b else false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem checkSylowContains_sound (M : SieveModel) (vt : VTree) (s : NSet) {t p e k : ℕ}
    (hodd : Odd t) (hle : t ≤ 100000) (hp : p.Prime) (hpt : p ∣ t)
    (heq : t.factorization p = e) (he2 : e ≤ 2)
    (hno : ∀ q, ¬ HasArrowArith t 0 p q)
    (hv : ∀ t' < t, ∀ s', vt.lookup t' = some s' → ∀ k', M.Valid t' k' → s'.mem k' = true)
    (hvk : M.Valid t k)
    (hchk : checkSylowContains vt s t p e = true) :
    s.mem k = true := by
  have hsylow := M.valid_sylow_of_bound hodd hvk (Nat.zero_le k) hp hpt (by omega) hno
  rw [heq] at hsylow
  set x := p ^ e
  set h := t / x
  have hx_dvd : x ∣ t := by change p ^ e ∣ t; rw [← heq]; exact Nat.ordProj_dvd t p
  have hh_odd : Odd h := odd_div_of_dvd hx_dvd hodd
  have hh_pos : 1 ≤ h := pos_of_odd hh_odd
  have hh_le : h ≤ 120408 := le_trans (Nat.div_le_self t x) (by omega)
  simp only [checkSylowContains, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, nat_pow_eq] at hchk
  have hth_f : Nat.ble t h = false := by
    cases hb : Nat.ble t h
    · rfl
    · rw [hb] at hchk; simp at hchk
  have hh_lt_t : h < t := by
    by_contra hge
    have : Nat.ble t h = true := Nat.ble_eq.mpr (by omega)
    rw [this] at hth_f; contradiction
  rw [hth_f] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hsingle_ok : listAll (fun d =>
      let hd := h / d
      if Nat.ble t hd then false
      else
        match vt.lookup hd with
        | none => false
        | some sc =>
          let step := (x - 1) / d
          if Nat.beq d 1 then
            sc.all fun c => s.mem (c + step * c)
          else
            match vt.lookup h with
            | none => false
            | some sh =>
              sc.all fun c =>
                sh.all fun w =>
                  if s.mem (w + step * c) then true
                  else !(inLiftBool vt 10 h d c w)) (divisorsOdd (Nat.gcd h (x - 1))) = true := by
    cases hs : listAll _ (divisorsOdd (Nat.gcd h (x - 1)))
    · rw [hs] at hchk; simp at hchk
    · rfl
  rcases hsylow with ⟨d, w, c, hd_gcd, hvc, hlift, hk_eq⟩ | ⟨he2_eq, d, e', z, w, a, b, c, hde, hd_gcd, he_gcd, hdz, hez, hz_gcd, hvc, ha, hb, hwa, hwb, hk_eq⟩
  · have hgcd_odd : Odd (Nat.gcd h (x - 1)) := odd_of_dvd (Nat.gcd_dvd_left h (x - 1)) hh_odd
    have hgcd_pos : 1 ≤ Nat.gcd h (x - 1) := pos_of_odd hgcd_odd
    have hgcd_le : Nat.gcd h (x - 1) ≤ 120408 :=
      le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h (x - 1))) hh_le
    have hd_mem := mem_divisorsOdd hgcd_odd hgcd_pos hgcd_le hd_gcd
    have hd_step := listAll_iff.mp hsingle_ok d hd_mem
    dsimp only at hd_step
    have hhd_f : Nat.ble t (h / d) = false := by
      cases hb : Nat.ble t (h / d)
      · rfl
      · rw [hb] at hd_step; simp at hd_step
    have hhd_lt : h / d < t := by
      by_contra hge
      have : Nat.ble t (h / d) = true := Nat.ble_eq.mpr (by omega)
      rw [this] at hhd_f; contradiction
    rw [hhd_f] at hd_step; simp only [Bool.false_eq_true, ↓reduceIte] at hd_step
    cases hlu_c : vt.lookup (h / d) with
    | none => rw [hlu_c] at hd_step; contradiction
    | some sc =>
      rw [hlu_c] at hd_step
      have hcm : sc.mem c = true := hv (h / d) hhd_lt sc hlu_c c hvc
      by_cases hd1 : d = 1
      · subst hd1
        simp only [nat_beq_self, ↓reduceIte] at hd_step
        have hw_eq : w = c := M.valid_lift_one h c w hlift
        have hres := NSet.all_true_of_mem hd_step hcm
        rw [hk_eq, hw_eq]; exact hres
      · have hd1f : Nat.beq d 1 = false := by
          cases hb : Nat.beq d 1
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true hb) hd1
        rw [hd1f] at hd_step; simp only [Bool.false_eq_true, ↓reduceIte] at hd_step
        cases hlu_h : vt.lookup h with
        | none => rw [hlu_h] at hd_step; contradiction
        | some sh =>
          rw [hlu_h] at hd_step
          have hwm : sh.mem w = true := hv h hh_lt_t sh hlu_h w (M.valid_lift_valid h d c w hh_odd hlift)
          have hres := NSet.all_true_of_mem (NSet.all_true_of_mem hd_step hcm) hwm
          have hinl : inLiftBool vt 10 h d c w = true :=
            inLiftBool_sound M vt 10 hh_odd hh_le (dvd_trans hd_gcd (Nat.gcd_dvd_left h _))
              (fun t' ht' => hv t' (lt_of_le_of_lt ht' hh_lt_t)) hlift
          rw [hinl] at hres
          rw [hk_eq]
          cases hsm : s.mem (w + (x - 1) / d * c)
          · change (if s.mem (w + (x - 1) / d * c) then true else !true) = true at hres
            rw [hsm] at hres; simp at hres
          · rfl
  · rw [hsingle_ok] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have he2b : Nat.beq e 2 = true := by rw [Nat.beq_eq]; exact he2_eq
    rw [he2b] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hg1_odd : Odd (Nat.gcd h (p - 1)) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
    have hg1_pos : 1 ≤ Nat.gcd h (p - 1) := pos_of_odd hg1_odd
    have hg1_le : Nat.gcd h (p - 1) ≤ 120408 :=
      le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le
    have hd_mem := mem_divisorsOdd hg1_odd hg1_pos hg1_le hd_gcd
    have he_mem := mem_divisorsOdd hg1_odd hg1_pos hg1_le he_gcd
    have hstep1 := listAll_iff.mp (listAll_iff.mp hchk d hd_mem) e' he_mem
    have hde_f : Nat.ble (e' + 1) d = false := by
      cases hb : Nat.ble (e' + 1) d
      · rfl
      · have := Nat.le_of_ble_eq_true hb; omega
    rw [hde_f] at hstep1; simp only [Bool.false_eq_true, ↓reduceIte] at hstep1
    have hgz_odd : Odd (Nat.gcd h (d * e')) := odd_of_dvd (Nat.gcd_dvd_left h _) hh_odd
    have hgz_pos : 1 ≤ Nat.gcd h (d * e') := pos_of_odd hgz_odd
    have hgz_le : Nat.gcd h (d * e') ≤ 120408 :=
      le_trans (Nat.le_of_dvd hh_pos (Nat.gcd_dvd_left h _)) hh_le
    have hz_mem := mem_divisorsOdd hgz_odd hgz_pos hgz_le hz_gcd
    have hstep2 := listAll_iff.mp hstep1 z hz_mem
    have hzd0 : Nat.beq (z % d) 0 = true := by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdz
    have hze0 : Nat.beq (z % e') 0 = true := by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hez
    rw [hzd0, hze0] at hstep2
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hstep2
    have hlt_all : Nat.ble t (h / z) = false ∧ Nat.ble t (h / d) = false ∧ Nat.ble t (h / e') = false := by
      cases h1 : Nat.ble t (h / z) <;> cases h2 : Nat.ble t (h / d) <;> cases h3 : Nat.ble t (h / e')
      · exact ⟨rfl, rfl, rfl⟩
      all_goals (rw [h1, h2, h3] at hstep2; simp at hstep2)
    rw [hlt_all.1, hlt_all.2.1, hlt_all.2.2] at hstep2
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hstep2
    have hhz_lt : h / z < t := by
      by_contra hge; have : Nat.ble t (h / z) = true := Nat.ble_eq.mpr (by omega)
      rw [this] at hlt_all; exact Bool.noConfusion hlt_all.1
    have hhd_lt : h / d < t := by
      by_contra hge; have : Nat.ble t (h / d) = true := Nat.ble_eq.mpr (by omega)
      rw [this] at hlt_all; exact Bool.noConfusion hlt_all.2.1
    have hhe_lt : h / e' < t := by
      by_contra hge; have : Nat.ble t (h / e') = true := Nat.ble_eq.mpr (by omega)
      rw [this] at hlt_all; exact Bool.noConfusion hlt_all.2.2
    cases hlu_z : vt.lookup (h / z) with
    | none => rw [hlu_z] at hstep2; contradiction
    | some sc =>
      cases hlu_d : vt.lookup (h / d) with
      | none => rw [hlu_z, hlu_d] at hstep2; contradiction
      | some sa =>
        cases hlu_e : vt.lookup (h / e') with
        | none => rw [hlu_z, hlu_d, hlu_e] at hstep2; contradiction
        | some sb =>
          cases hlu_h : vt.lookup h with
          | none => rw [hlu_z, hlu_d, hlu_e, hlu_h] at hstep2; contradiction
          | some sh =>
            rw [hlu_z, hlu_d, hlu_e, hlu_h] at hstep2
            have hd_h : d ∣ h := dvd_trans hd_gcd (Nat.gcd_dvd_left h _)
            have he_h : e' ∣ h := dvd_trans he_gcd (Nat.gcd_dvd_left h _)
            have hz_h : z ∣ h := dvd_trans hz_gcd (Nat.gcd_dvd_left h _)
            have hhd_odd : Odd (h / d) := odd_div_of_dvd hd_h hh_odd
            have hhe_odd : Odd (h / e') := odd_div_of_dvd he_h hh_odd
            have hcm : sc.mem c = true := hv (h / z) hhz_lt sc hlu_z c hvc
            have ham : sa.mem a = true := hv (h / d) hhd_lt sa hlu_d a (M.valid_lift_valid _ _ _ _ hhd_odd ha)
            have hbm : sb.mem b = true := hv (h / e') hhe_lt sb hlu_e b (M.valid_lift_valid _ _ _ _ hhe_odd hb)
            have hwm : sh.mem w = true := hv h hh_lt_t sh hlu_h w (M.valid_lift_valid _ _ _ _ hh_odd hwa)
            have hin_a : inLiftBool vt 10 (h / d) (z / d) c a = true :=
              inLiftBool_sound M vt 10 hhd_odd (le_trans (Nat.div_le_self h d) hh_le)
                (Nat.div_dvd_div hdz hz_h)
                (fun t' ht' => hv t' (lt_of_le_of_lt ht' hhd_lt)) ha
            have hin_b : inLiftBool vt 10 (h / e') (z / e') c b = true :=
              inLiftBool_sound M vt 10 hhe_odd (le_trans (Nat.div_le_self h e') hh_le)
                (Nat.div_dvd_div hez hz_h)
                (fun t' ht' => hv t' (lt_of_le_of_lt ht' hhe_lt)) hb
            have hin_wa : inLiftBool vt 10 h d a w = true :=
              inLiftBool_sound M vt 10 hh_odd hh_le hd_h
                (fun t' ht' => hv t' (lt_of_le_of_lt ht' hh_lt_t)) hwa
            have hin_wb : inLiftBool vt 10 h e' b w = true :=
              inLiftBool_sound M vt 10 hh_odd hh_le he_h
                (fun t' ht' => hv t' (lt_of_le_of_lt ht' hh_lt_t)) hwb
            have hstep_c := NSet.all_true_of_mem hstep2 hcm
            have hstep_a : (if Nat.beq (z / e') 1 then
                (if Nat.beq d 1 then
                  if s.mem (a + (p - 1) / d * a + (p - 1) / e' * c + (p - 1) * (p - 1) / z * c) then true
                  else !(inLiftBool vt 10 h e' c a)
                else sh.all fun w' =>
                  if s.mem (w' + (p - 1) / d * a + (p - 1) / e' * c + (p - 1) * (p - 1) / z * c) then true
                  else if !(inLiftBool vt 10 h d a w') then true
                  else !(inLiftBool vt 10 h e' c w'))
              else sb.all fun b' =>
                if !(inLiftBool vt 10 (h / e') (z / e') c b') then true
                else if Nat.beq d 1 then
                  if s.mem (a + (p - 1) / d * a + (p - 1) / e' * b' + (p - 1) * (p - 1) / z * c) then true
                  else !(inLiftBool vt 10 h e' b' a)
                else sh.all fun w' =>
                  if s.mem (w' + (p - 1) / d * a + (p - 1) / e' * b' + (p - 1) * (p - 1) / z * c) then true
                  else if !(inLiftBool vt 10 h d a w') then true
                  else !(inLiftBool vt 10 h e' b' w')) = true := by
              by_cases hzd1 : z / d = 1
              · have hzd1b : Nat.beq (z / d) 1 = true := by rw [Nat.beq_eq]; exact hzd1
                rw [hzd1b] at hstep_c; simp only [↓reduceIte] at hstep_c
                rw [hzd1] at ha
                have hac : a = c := M.valid_lift_one (h / d) c a ha
                subst hac; exact hstep_c
              · have hzd1f : Nat.beq (z / d) 1 = false := by
                  cases hb' : Nat.beq (z / d) 1
                  · rfl
                  · exact absurd (Nat.eq_of_beq_eq_true hb') hzd1
                rw [hzd1f] at hstep_c; simp only [Bool.false_eq_true, ↓reduceIte] at hstep_c
                have hres := NSet.all_true_of_mem hstep_c ham
                rw [hin_a] at hres; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
                exact hres
            have hstep_ab : (if Nat.beq d 1 then
                if s.mem (a + (p - 1) / d * a + (p - 1) / e' * b + (p - 1) * (p - 1) / z * c) then true
                else !(inLiftBool vt 10 h e' b a)
              else sh.all fun w' =>
                if s.mem (w' + (p - 1) / d * a + (p - 1) / e' * b + (p - 1) * (p - 1) / z * c) then true
                else if !(inLiftBool vt 10 h d a w') then true
                else !(inLiftBool vt 10 h e' b w')) = true := by
              by_cases hze1 : z / e' = 1
              · have hze1b : Nat.beq (z / e') 1 = true := by rw [Nat.beq_eq]; exact hze1
                rw [hze1b] at hstep_a; simp only [↓reduceIte] at hstep_a
                rw [hze1] at hb
                have hbc : b = c := M.valid_lift_one (h / e') c b hb
                subst hbc; exact hstep_a
              · have hze1f : Nat.beq (z / e') 1 = false := by
                  cases hb' : Nat.beq (z / e') 1
                  · rfl
                  · exact absurd (Nat.eq_of_beq_eq_true hb') hze1
                rw [hze1f] at hstep_a; simp only [Bool.false_eq_true, ↓reduceIte] at hstep_a
                have hres := NSet.all_true_of_mem hstep_a hbm
                rw [hin_b] at hres; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
                exact hres
            by_cases hd1 : d = 1
            · subst hd1
              simp only [nat_beq_self, ↓reduceIte] at hstep_ab
              have hwa_eq : w = a := M.valid_lift_one h a w hwa
              subst hwa_eq
              rw [hin_wb] at hstep_ab
              rw [hk_eq]
              cases hsm : s.mem (w + (p - 1) / 1 * w + (p - 1) / e' * b + (p - 1) * (p - 1) / z * c)
              · rw [hsm] at hstep_ab; simp at hstep_ab
              · rfl
            · have hd1f : Nat.beq d 1 = false := by
                cases hb' : Nat.beq d 1
                · rfl
                · exact absurd (Nat.eq_of_beq_eq_true hb') hd1
              rw [hd1f] at hstep_ab; simp only [Bool.false_eq_true, ↓reduceIte] at hstep_ab
              have hres := NSet.all_true_of_mem hstep_ab hwm
              rw [hin_wa, hin_wb] at hres
              rw [hk_eq]
              cases hsm : s.mem (w + (p - 1) / d * a + (p - 1) / e' * b + (p - 1) * (p - 1) / z * c)
              · rw [hsm] at hres; simp at hres
              · rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem checkVEntry_sound (M : SieveModel) (vt : VTree) {t : ℕ} {s : NSet}
    (hv : ∀ t' < t, ∀ s', vt.lookup t' = some s' → ∀ k', M.Valid t' k' → s'.mem k' = true)
    (hchk : checkVEntry vt t s = true) {k : ℕ} (hvk : M.Valid t k) :
    s.mem k = true := by
  simp only [checkVEntry, nat_mod_eq] at hchk
  by_cases ht1 : t = 1
  · subst ht1
    simp only [nat_beq_self, ↓reduceIte] at hchk
    rw [M.valid_one k hvk]; exact hchk
  · have ht1f : Nat.beq t 1 = false := by
      cases hb : Nat.beq t 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) ht1
    rw [ht1f] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hodd_le : Nat.beq (t % 2) 0 = false ∧ Nat.ble 100000 t = false := by
      cases h1 : Nat.beq (t % 2) 0 <;> cases h2 : Nat.ble 100000 t
      · exact ⟨rfl, rfl⟩
      all_goals (rw [h1, h2] at hchk; simp at hchk)
    rw [hodd_le.1, hodd_le.2] at hchk; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hchk
    have hodd : Odd t := by
      rw [Nat.odd_iff]
      by_contra hne
      have : t % 2 = 0 := by omega
      have : Nat.beq (t % 2) 0 = true := by rw [Nat.beq_eq]; exact this
      rw [this] at hodd_le; exact Bool.noConfusion hodd_le.1
    have hle : t ≤ 100000 := by
      by_contra hgt
      have : Nat.ble 100000 t = true := Nat.ble_eq.mpr (by omega)
      rw [this] at hodd_le; exact Bool.noConfusion hodd_le.2
    have ht_pos : 1 ≤ t := pos_of_odd hodd
    have ht0 : t ≠ 0 := by omega
    have hfs := factorOdd_spec hodd ht_pos (Or.inl (by omega))
    cases hfl : findLargestForced (factorOdd t) t 0 with
    | some pe =>
      rw [hfl] at hchk
      rcases pe with ⟨p, e⟩
      obtain ⟨hmem, he2, hout⟩ := findLargestForced_sound (factorOdd t) (factorOdd t) t 0 none p e
        (fun _ _ h => by simp at h) (fun _ h => h) hfl
      obtain ⟨hp, he1, hfac⟩ := hfs.1 (p, e) hmem
      dsimp only at he1 hfac
      have hpt : p ∣ t := Nat.dvd_of_factorization_pos (by omega)
      have hno := hasOutArrow_false_spec ht0 hfs hout
      exact checkSylowContains_sound M vt s hodd hle hp hpt hfac he2 hno hv hvk hchk
    | none =>
      rw [hfl] at hchk
      have hpos_le := M.valid_pos_le t k hodd hvk
      cases hfs_eq : factorOdd t with
      | nil => rw [hfs_eq] at hchk; contradiction
      | cons pe1 rest =>
        rw [hfs_eq] at hchk hfs
        cases rest with
        | nil =>
          rcases pe1 with ⟨p, e⟩
          have hp_info := hfs.1 (p, e) (by simp)
          have ht_eq : t = p ^ e := by simpa using hfs.2.2.2
          have hmem_t : s.mem t = true := by
            cases hm : s.mem t
            · rw [hm] at hchk; simp at hchk
            · rfl
          rw [hmem_t] at hchk; simp only [↓reduceIte] at hchk
          have hpp := M.valid_prime_pow hp_info.1
            (odd_of_dvd (Nat.dvd_of_factorization_pos (by omega)) hodd) (ht_eq ▸ hvk)
          rw [← ht_eq] at hpp
          rcases hpp with rfl | hkle
          · exact hmem_t
          · rw [← nbBound_eq] at hkle
            exact checkAP_sound s (t % 16) 16 (nbBound t p)
              hchk hkle hpos_le.2.2.2
        | cons pe2 rest' =>
          rcases pe1 with ⟨pmin, emin⟩
          have hnil : checkNilpotent vt s t ((pmin, emin) :: pe2 :: rest') 1 = true := by
            cases hn : checkNilpotent vt s t ((pmin, emin) :: pe2 :: rest') 1
            · rw [hn] at hchk; simp at hchk
            · rfl
          rw [hnil] at hchk; simp only [↓reduceIte] at hchk
          by_cases harr : ∃ p q, HasArrowArith t k p q
          · rcases harr with ⟨p, q, hpq⟩
            have hne_t : k ≠ t := by
              intro hkt; subst hkt
              rcases hpq with ⟨hp, hq, _, _, hneq, i, hi, _, hdvd, hineq⟩
              have hp2 : 2 ≤ p := hp.two_le
              have hqi2 : 2 ≤ q ^ i := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
              have hk1 : 1 ≤ k := ht_pos
              have hineq' : k * p ^ 2 * q ^ i ≤ k * (q ^ i + p ^ 2) :=
                le_trans hineq (Nat.mul_le_mul_left k (Nat.sub_le _ _))
              have hp2sq : 4 ≤ p ^ 2 := by nlinarith only [hp2]
              have hmul_lt : q ^ i + p ^ 2 < p ^ 2 * q ^ i := by nlinarith only [hp2sq, hqi2]
              nlinarith only [hineq', hk1, hmul_lt]
            have hle1 : k ≤ nbBound t pmin := by
              rw [nbBound_eq, ← hfs.minFac_eq]
              exact M.valid_nonabelian t k hodd hvk hne_t
            have hle2 : k ≤ maxArrowBound ((pmin, emin) :: pe2 :: rest') t :=
              maxArrowBound_spec ht0 hfs hpq
            have hle_b : k ≤ (if Nat.ble (nbBound t pmin) (maxArrowBound ((pmin, emin) :: pe2 :: rest') t)
                then nbBound t pmin else maxArrowBound ((pmin, emin) :: pe2 :: rest') t) := by
              split <;> assumption
            exact checkAP_sound s (t % 16) 16 _
              hchk hle_b hpos_le.2.2.2
          · push Not at harr
            have hres := checkNilpotent_sound M vt s t hv ((pmin, emin) :: pe2 :: rest') t 1 k
              hodd hfs hvk harr hnil
            simpa using hres

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vtLLLL : VTree := (.node 29 (.node 29 .leaf .leaf) (.node 13 (.node 13 .leaf .leaf) (.node 7 (.node 7 .leaf .leaf) (.node 3 (.node 3 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf .leaf) (.node 5 (.node 5 .leaf .leaf) .leaf .leaf)) (.node 11 (.node 11 .leaf .leaf) (.node 9 (.node 9 .leaf .leaf) .leaf .leaf) .leaf)) (.node 21 (.node 21 (.node 5 .leaf .leaf) .leaf) (.node 17 (.node 17 .leaf .leaf) (.node 15 (.node 15 .leaf .leaf) .leaf .leaf) (.node 19 (.node 19 .leaf .leaf) .leaf .leaf)) (.node 27 (.node 27 (.node 11 .leaf .leaf) .leaf) (.node 25 (.node 25 .leaf .leaf) .leaf .leaf) .leaf))) (.node 43 (.node 43 .leaf .leaf) (.node 37 (.node 37 .leaf .leaf) (.node 33 (.node 33 .leaf .leaf) (.node 31 (.node 31 .leaf .leaf) .leaf .leaf) (.node 35 (.node 35 .leaf .leaf) .leaf .leaf)) (.node 41 (.node 41 .leaf .leaf) (.node 39 (.node 39 (.node 7 .leaf .leaf) .leaf) .leaf .leaf) .leaf)) (.node 51 (.node 51 .leaf .leaf) (.node 49 (.node 49 .leaf .leaf) (.node 45 (.node 45 .leaf .leaf) .leaf .leaf) .leaf) (.node 55 (.node 55 (.node 7 .leaf .leaf) .leaf) (.node 53 (.node 53 .leaf .leaf) .leaf .leaf) .leaf))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vtLLLR : VTree := (.node 97 (.node 97 .leaf .leaf) (.node 75 (.node 75 (.node 11 .leaf .leaf) .leaf) (.node 67 (.node 67 .leaf .leaf) (.node 63 (.node 63 (.node 15 .leaf .leaf) .leaf) (.node 61 (.node 61 .leaf .leaf) .leaf .leaf) (.node 65 (.node 65 .leaf .leaf) .leaf .leaf)) (.node 73 (.node 73 .leaf .leaf) (.node 71 (.node 71 .leaf .leaf) .leaf .leaf) .leaf)) (.node 91 (.node 91 .leaf .leaf) (.node 79 (.node 79 .leaf .leaf) (.node 77 (.node 77 .leaf .leaf) .leaf .leaf) (.node 81 (.node 33 (.node 17 (.node 1 .leaf .leaf) .leaf) (.node 81 .leaf .leaf)) .leaf .leaf)) (.node 95 (.node 95 .leaf .leaf) (.node 93 (.node 93 (.node 13 .leaf .leaf) .leaf) .leaf .leaf) .leaf))) (.node 117 (.node 117 (.node 21 .leaf .leaf) .leaf) (.node 105 (.node 105 (.node 25 .leaf .leaf) .leaf) (.node 101 (.node 101 .leaf .leaf) (.node 99 (.node 99 .leaf .leaf) .leaf .leaf) (.node 103 (.node 103 .leaf .leaf) .leaf .leaf)) (.node 111 (.node 111 (.node 15 .leaf .leaf) .leaf) (.node 109 (.node 109 .leaf .leaf) .leaf .leaf) .leaf)) (.node 125 (.node 29 (.node 13 .leaf .leaf) (.node 125 .leaf .leaf)) (.node 123 (.node 123 .leaf .leaf) (.node 121 (.node 121 .leaf .leaf) .leaf .leaf) .leaf) (.node 129 (.node 129 (.node 17 .leaf .leaf) .leaf) (.node 127 (.node 127 .leaf .leaf) .leaf .leaf) .leaf))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vtLLRL : VTree := (.node 183 (.node 183 (.node 23 .leaf .leaf) .leaf) (.node 157 (.node 157 .leaf .leaf) (.node 151 (.node 151 .leaf .leaf) (.node 139 (.node 139 .leaf .leaf) (.node 135 (.node 135 (.node 55 .leaf .leaf) .leaf) .leaf .leaf) (.node 147 (.node 35 (.node 19 .leaf .leaf) (.node 147 .leaf .leaf)) .leaf .leaf)) (.node 155 (.node 155 (.node 11 .leaf .leaf) .leaf) (.node 153 (.node 153 .leaf .leaf) .leaf .leaf) .leaf)) (.node 171 (.node 27 (.node 11 .leaf .leaf) (.node 171 .leaf .leaf)) (.node 165 (.node 165 (.node 21 .leaf .leaf) .leaf) (.node 163 (.node 163 .leaf .leaf) .leaf .leaf) (.node 169 (.node 169 .leaf .leaf) .leaf .leaf)) (.node 181 (.node 181 .leaf .leaf) (.node 175 (.node 175 .leaf .leaf) .leaf .leaf) .leaf))) (.node 205 (.node 205 (.node 13 .leaf .leaf) .leaf) (.node 199 (.node 199 .leaf .leaf) (.node 193 (.node 193 .leaf .leaf) (.node 189 (.node 77 (.node 45 (.node 29 .leaf .leaf) .leaf) (.node 189 .leaf .leaf)) .leaf .leaf) (.node 195 (.node 195 (.node 35 .leaf .leaf) .leaf) .leaf .leaf)) (.node 203 (.node 203 (.node 11 .leaf .leaf) .leaf) (.node 201 (.node 201 (.node 25 .leaf .leaf) .leaf) .leaf .leaf) .leaf)) (.node 217 (.node 217 .leaf .leaf) (.node 215 (.node 215 .leaf .leaf) (.node 211 (.node 211 .leaf .leaf) .leaf .leaf) .leaf) (.node 223 (.node 223 .leaf .leaf) (.node 219 (.node 219 (.node 27 .leaf .leaf) .leaf) .leaf .leaf) .leaf))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vtLLRR : VTree := (.node 277 (.node 277 .leaf .leaf) (.node 247 (.node 247 .leaf .leaf) (.node 241 (.node 241 .leaf .leaf) (.node 231 (.node 231 (.node 55 .leaf .leaf) .leaf) (.node 229 (.node 229 .leaf .leaf) .leaf .leaf) (.node 237 (.node 237 (.node 29 .leaf .leaf) .leaf) .leaf .leaf)) (.node 245 (.node 245 .leaf .leaf) (.node 243 (.node 67 (.node 35 (.node 19 (.node 3 .leaf .leaf) .leaf) (.node 51 .leaf .leaf)) (.node 99 (.node 83 .leaf .leaf) (.node 243 .leaf .leaf))) .leaf .leaf) .leaf)) (.node 271 (.node 271 .leaf .leaf) (.node 259 (.node 259 .leaf .leaf) (.node 253 (.node 253 (.node 13 .leaf .leaf) .leaf) .leaf .leaf) .leaf) (.node 275 (.node 275 (.node 35 .leaf .leaf) .leaf) (.node 273 (.node 65 (.node 49 (.node 33 .leaf .leaf) .leaf) (.node 273 .leaf .leaf)) .leaf .leaf) .leaf))) (.node 297 (.node 297 (.node 121 .leaf .leaf) .leaf) (.node 287 (.node 287 .leaf .leaf) (.node 283 (.node 283 .leaf .leaf) (.node 279 (.node 279 (.node 39 .leaf .leaf) .leaf) .leaf .leaf) (.node 285 (.node 285 (.node 45 .leaf .leaf) .leaf) .leaf .leaf)) (.node 291 (.node 291 (.node 35 .leaf .leaf) .leaf) (.node 289 (.node 289 .leaf .leaf) .leaf .leaf) .leaf)) (.node 307 (.node 307 .leaf .leaf) (.node 303 (.node 303 .leaf .leaf) (.node 301 (.node 301 (.node 13 .leaf .leaf) .leaf) .leaf .leaf) .leaf) (.node 315 (.node 315 (.node 75 .leaf .leaf) .leaf) (.node 309 (.node 309 (.node 37 .leaf .leaf) .leaf) .leaf .leaf) .leaf))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vtLRLL : VTree := (.node 399 (.node 95 (.node 63 (.node 47 .leaf .leaf) .leaf) (.node 399 .leaf .leaf)) (.node 363 (.node 363 (.node 43 .leaf .leaf) .leaf) (.node 343 (.node 39 (.node 23 (.node 7 .leaf .leaf) .leaf) (.node 343 (.node 55 .leaf .leaf) .leaf)) (.node 333 (.node 45 (.node 13 .leaf .leaf) (.node 333 .leaf .leaf)) (.node 327 (.node 327 (.node 39 .leaf .leaf) .leaf) .leaf .leaf) (.node 335 (.node 335 .leaf .leaf) .leaf .leaf)) (.node 361 (.node 361 .leaf .leaf) (.node 351 (.node 63 (.node 31 (.node 15 .leaf .leaf) (.node 47 .leaf .leaf)) (.node 351 (.node 143 .leaf .leaf) .leaf)) .leaf .leaf) .leaf)) (.node 381 (.node 381 (.node 45 .leaf .leaf) .leaf) (.node 369 (.node 369 .leaf .leaf) (.node 365 (.node 365 .leaf .leaf) .leaf .leaf) (.node 375 (.node 55 (.node 23 (.node 7 .leaf .leaf) (.node 39 .leaf .leaf)) (.node 375 (.node 87 .leaf .leaf) .leaf)) .leaf .leaf)) (.node 387 (.node 387 (.node 51 .leaf .leaf) .leaf) (.node 385 (.node 385 (.node 49 .leaf .leaf) .leaf) .leaf .leaf) .leaf))) (.node 453 (.node 453 (.node 53 .leaf .leaf) .leaf) (.node 427 (.node 427 .leaf .leaf) (.node 405 (.node 85 (.node 21 (.node 5 .leaf .leaf) .leaf) (.node 405 (.node 165 .leaf .leaf) .leaf)) (.node 403 (.node 403 .leaf .leaf) .leaf .leaf) (.node 417 (.node 417 (.node 49 .leaf .leaf) .leaf) .leaf .leaf)) (.node 441 (.node 105 (.node 57 (.node 25 .leaf .leaf) .leaf) (.node 441 .leaf .leaf)) (.node 429 (.node 429 (.node 77 .leaf .leaf) .leaf) .leaf .leaf) .leaf)) (.node 471 (.node 471 (.node 55 .leaf .leaf) .leaf) (.node 469 (.node 469 .leaf .leaf) (.node 465 (.node 65 (.node 33 (.node 17 .leaf .leaf) .leaf) (.node 465 .leaf .leaf)) .leaf .leaf) .leaf) (.node 481 (.node 481 .leaf .leaf) (.node 475 (.node 475 .leaf .leaf) .leaf .leaf) .leaf))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vtLRLR : VTree := (.node 559 (.node 559 .leaf .leaf) (.node 513 (.node 81 (.node 33 (.node 17 .leaf .leaf) (.node 65 .leaf .leaf)) (.node 513 (.node 209 .leaf .leaf) .leaf)) (.node 505 (.node 505 (.node 25 .leaf .leaf) .leaf) (.node 495 (.node 495 (.node 63 .leaf .leaf) .leaf) (.node 489 (.node 489 (.node 57 .leaf .leaf) .leaf) .leaf .leaf) (.node 497 (.node 497 (.node 17 .leaf .leaf) .leaf) .leaf .leaf)) (.node 511 (.node 511 .leaf .leaf) (.node 507 (.node 91 (.node 59 .leaf .leaf) (.node 507 .leaf .leaf)) .leaf .leaf) .leaf)) (.node 549 (.node 549 (.node 69 .leaf .leaf) .leaf) (.node 529 (.node 529 .leaf .leaf) (.node 525 (.node 125 (.node 77 (.node 61 .leaf .leaf) .leaf) (.node 525 .leaf .leaf)) .leaf .leaf) (.node 543 (.node 543 (.node 63 .leaf .leaf) .leaf) .leaf .leaf)) (.node 555 (.node 555 (.node 75 .leaf .leaf) .leaf) (.node 553 (.node 553 .leaf .leaf) .leaf .leaf) .leaf))) (.node 605 (.node 77 (.node 29 .leaf .leaf) (.node 605 .leaf .leaf)) (.node 589 (.node 589 .leaf .leaf) (.node 579 (.node 579 (.node 67 .leaf .leaf) .leaf) (.node 567 (.node 87 (.node 55 (.node 39 (.node 7 .leaf .leaf) .leaf) (.node 71 .leaf .leaf)) (.node 231 (.node 135 (.node 119 .leaf .leaf) .leaf) (.node 567 .leaf .leaf))) .leaf .leaf) (.node 585 (.node 585 (.node 105 .leaf .leaf) .leaf) .leaf .leaf)) (.node 603 (.node 603 (.node 75 .leaf .leaf) .leaf) (.node 597 (.node 597 (.node 69 .leaf .leaf) .leaf) .leaf .leaf) .leaf)) (.node 625 (.node 81 (.node 33 (.node 17 (.node 1 .leaf .leaf) .leaf) (.node 65 (.node 49 .leaf .leaf) .leaf)) (.node 129 (.node 113 (.node 97 .leaf .leaf) .leaf) (.node 625 (.node 145 .leaf .leaf) .leaf))) (.node 615 (.node 615 (.node 39 .leaf .leaf) .leaf) (.node 609 (.node 145 (.node 33 .leaf .leaf) (.node 609 .leaf .leaf)) .leaf .leaf) .leaf) (.node 633 (.node 633 (.node 73 .leaf .leaf) .leaf) (.node 627 (.node 627 (.node 99 .leaf .leaf) .leaf) .leaf .leaf) .leaf))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vtLRRL : VTree := (.node 723 (.node 723 (.node 83 .leaf .leaf) .leaf) (.node 679 (.node 679 .leaf .leaf) (.node 657 (.node 81 (.node 17 .leaf .leaf) (.node 657 .leaf .leaf)) (.node 651 (.node 155 (.node 91 (.node 75 .leaf .leaf) .leaf) (.node 651 .leaf .leaf)) (.node 645 (.node 645 (.node 85 .leaf .leaf) .leaf) .leaf .leaf) (.node 655 (.node 655 (.node 31 .leaf .leaf) .leaf) .leaf .leaf)) (.node 675 (.node 275 (.node 99 (.node 83 .leaf .leaf) .leaf) (.node 675 .leaf .leaf)) (.node 669 (.node 669 (.node 77 .leaf .leaf) .leaf) .leaf .leaf) .leaf)) (.node 711 (.node 711 (.node 87 .leaf .leaf) .leaf) (.node 689 (.node 689 (.node 17 .leaf .leaf) .leaf) (.node 687 (.node 687 (.node 79 .leaf .leaf) .leaf) .leaf .leaf) (.node 703 (.node 703 .leaf .leaf) .leaf .leaf)) (.node 721 (.node 721 .leaf .leaf) (.node 715 (.node 715 (.node 91 .leaf .leaf) .leaf) .leaf .leaf) .leaf))) (.node 777 (.node 185 (.node 105 (.node 89 .leaf .leaf) .leaf) (.node 777 .leaf .leaf)) (.node 759 (.node 759 (.node 39 .leaf .leaf) .leaf) (.node 735 (.node 175 (.node 95 .leaf .leaf) (.node 735 .leaf .leaf)) (.node 729 (.node 169 (.node 89 (.node 41 (.node 25 (.node 9 .leaf .leaf) .leaf) (.node 73 (.node 57 .leaf .leaf) .leaf)) (.node 137 (.node 121 (.node 105 .leaf .leaf) .leaf) (.node 153 .leaf .leaf))) (.node 249 (.node 217 (.node 201 (.node 185 .leaf .leaf) .leaf) (.node 233 .leaf .leaf)) (.node 297 (.node 281 (.node 265 .leaf .leaf) .leaf) (.node 729 .leaf .leaf)))) .leaf .leaf) (.node 741 (.node 133 (.node 117 (.node 85 .leaf .leaf) .leaf) (.node 741 .leaf .leaf)) .leaf .leaf)) (.node 775 (.node 775 (.node 55 .leaf .leaf) .leaf) (.node 763 (.node 763 .leaf .leaf) .leaf .leaf) .leaf)) (.node 819 (.node 147 (.node 99 (.node 35 .leaf .leaf) .leaf) (.node 819 (.node 195 .leaf .leaf) .leaf)) (.node 817 (.node 817 .leaf .leaf) (.node 813 (.node 813 (.node 93 .leaf .leaf) .leaf) .leaf .leaf) .leaf) (.node 831 (.node 831 (.node 95 .leaf .leaf) .leaf) (.node 825 (.node 121 (.node 105 .leaf .leaf) (.node 825 .leaf .leaf)) .leaf .leaf) .leaf))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vtLRRR : VTree := (.node 921 (.node 921 (.node 105 .leaf .leaf) .leaf) (.node 871 (.node 871 .leaf .leaf) (.node 855 (.node 135 (.node 55 .leaf .leaf) (.node 855 .leaf .leaf)) (.node 847 (.node 847 .leaf .leaf) (.node 841 (.node 841 .leaf .leaf) .leaf .leaf) (.node 849 (.node 849 (.node 97 .leaf .leaf) .leaf) .leaf .leaf)) (.node 867 (.node 867 (.node 99 .leaf .leaf) .leaf) (.node 861 (.node 861 (.node 205 .leaf .leaf) .leaf) .leaf .leaf) .leaf)) (.node 891 (.node 363 (.node 187 (.node 11 .leaf .leaf) .leaf) (.node 891 .leaf .leaf)) (.node 875 (.node 203 (.node 91 .leaf .leaf) (.node 875 .leaf .leaf)) (.node 873 (.node 873 (.node 105 .leaf .leaf) .leaf) .leaf .leaf) .leaf) (.node 915 (.node 115 (.node 51 (.node 19 .leaf .leaf) .leaf) (.node 915 .leaf .leaf)) (.node 903 (.node 119 (.node 39 (.node 23 .leaf .leaf) (.node 103 .leaf .leaf)) (.node 903 (.node 215 .leaf .leaf) .leaf)) .leaf .leaf) .leaf))) (.node 975 (.node 175 (.node 143 (.node 111 .leaf .leaf) .leaf) (.node 975 .leaf .leaf)) (.node 945 (.node 385 (.node 225 (.node 145 .leaf .leaf) .leaf) (.node 945 .leaf .leaf)) (.node 927 (.node 927 (.node 111 .leaf .leaf) .leaf) (.node 925 (.node 925 .leaf .leaf) .leaf .leaf) (.node 931 (.node 931 .leaf .leaf) .leaf .leaf)) (.node 961 (.node 961 .leaf .leaf) (.node 949 (.node 949 .leaf .leaf) .leaf .leaf) .leaf)) (.node 1005 (.node 1005 (.node 125 .leaf .leaf) .leaf) (.node 999 (.node 135 (.node 39 (.node 23 .leaf .leaf) (.node 119 .leaf .leaf)) (.node 999 (.node 407 .leaf .leaf) .leaf)) (.node 981 (.node 117 (.node 21 .leaf .leaf) (.node 981 .leaf .leaf)) .leaf .leaf) .leaf) (.node 1053 (.node 125 (.node 61 (.node 29 (.node 13 .leaf .leaf) (.node 45 .leaf .leaf)) (.node 93 (.node 77 .leaf .leaf) (.node 109 .leaf .leaf))) (.node 189 (.node 157 (.node 141 .leaf .leaf) (.node 173 .leaf .leaf)) (.node 429 (.node 221 .leaf .leaf) (.node 1053 .leaf .leaf)))) (.node 1029 (.node 133 (.node 69 (.node 37 (.node 21 (.node 5 .leaf .leaf) .leaf) (.node 53 .leaf .leaf)) (.node 101 (.node 85 .leaf .leaf) (.node 117 .leaf .leaf))) (.node 213 (.node 181 (.node 165 (.node 149 .leaf .leaf) .leaf) (.node 197 .leaf .leaf)) (.node 245 (.node 229 .leaf .leaf) (.node 1029 .leaf .leaf)))) .leaf .leaf) .leaf))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vtRLLL : VTree := (.node 1225 (.node 1225 .leaf .leaf) (.node 1155 (.node 275 (.node 147 (.node 35 .leaf .leaf) .leaf) (.node 1155 .leaf .leaf)) (.node 1131 (.node 1131 (.node 203 .leaf .leaf) .leaf) (.node 1095 (.node 1095 (.node 135 .leaf .leaf) .leaf) (.node 1089 (.node 1089 (.node 129 .leaf .leaf) .leaf) .leaf .leaf) (.node 1125 (.node 101 (.node 53 (.node 21 (.node 5 .leaf .leaf) (.node 37 .leaf .leaf)) (.node 85 (.node 69 .leaf .leaf) .leaf)) (.node 165 (.node 133 (.node 117 .leaf .leaf) (.node 149 .leaf .leaf)) (.node 1125 (.node 261 .leaf .leaf) .leaf))) .leaf .leaf)) (.node 1147 (.node 1147 .leaf .leaf) (.node 1143 (.node 135 (.node 23 .leaf .leaf) (.node 1143 .leaf .leaf)) .leaf .leaf) .leaf)) (.node 1197 (.node 141 (.node 45 (.node 29 .leaf .leaf) (.node 77 .leaf .leaf)) (.node 285 (.node 189 .leaf .leaf) (.node 1197 .leaf .leaf))) (.node 1161 (.node 473 (.node 153 (.node 137 .leaf .leaf) .leaf) (.node 1161 .leaf .leaf)) (.node 1159 (.node 1159 .leaf .leaf) .leaf .leaf) (.node 1183 (.node 1183 (.node 31 .leaf .leaf) .leaf) .leaf .leaf)) (.node 1215 (.node 175 (.node 47 (.node 31 (.node 15 .leaf .leaf) .leaf) (.node 95 (.node 63 .leaf .leaf) .leaf)) (.node 415 (.node 335 (.node 255 .leaf .leaf) .leaf) (.node 1215 (.node 495 .leaf .leaf) .leaf))) (.node 1209 (.node 217 (.node 169 (.node 137 .leaf .leaf) .leaf) (.node 1209 .leaf .leaf)) .leaf .leaf) .leaf))) (.node 1333 (.node 1333 .leaf .leaf) (.node 1287 (.node 1287 (.node 231 .leaf .leaf) .leaf) (.node 1273 (.node 1273 .leaf .leaf) (.node 1251 (.node 1251 (.node 147 .leaf .leaf) .leaf) .leaf .leaf) (.node 1281 (.node 305 (.node 161 (.node 145 .leaf .leaf) .leaf) (.node 1281 .leaf .leaf)) .leaf .leaf)) (.node 1331 (.node 83 (.node 35 (.node 19 (.node 3 .leaf .leaf) .leaf) (.node 67 (.node 51 .leaf .leaf) .leaf)) (.node 131 (.node 115 (.node 99 .leaf .leaf) .leaf) (.node 1331 .leaf .leaf))) (.node 1323 (.node 203 (.node 155 (.node 75 (.node 59 .leaf .leaf) .leaf) (.node 171 .leaf .leaf)) (.node 539 (.node 315 .leaf .leaf) (.node 1323 .leaf .leaf))) .leaf .leaf) .leaf)) (.node 1369 (.node 1369 .leaf .leaf) (.node 1365 (.node 325 (.node 245 (.node 165 .leaf .leaf) .leaf) (.node 1365 .leaf .leaf)) (.node 1359 (.node 1359 (.node 159 .leaf .leaf) .leaf) .leaf .leaf) .leaf) (.node 1395 (.node 195 (.node 99 (.node 51 .leaf .leaf) .leaf) (.node 1395 .leaf .leaf)) (.node 1375 (.node 175 (.node 143 (.node 79 .leaf .leaf) .leaf) (.node 1375 (.node 319 .leaf .leaf) .leaf)) .leaf .leaf) .leaf))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vtRLLR : VTree := (.node 1533 (.node 365 (.node 189 (.node 173 .leaf .leaf) .leaf) (.node 1533 .leaf .leaf)) (.node 1467 (.node 171 (.node 27 .leaf .leaf) (.node 1467 .leaf .leaf)) (.node 1443 (.node 259 (.node 195 (.node 163 .leaf .leaf) .leaf) (.node 1443 .leaf .leaf)) (.node 1425 (.node 225 (.node 209 (.node 161 .leaf .leaf) .leaf) (.node 1425 .leaf .leaf)) (.node 1413 (.node 1413 (.node 165 .leaf .leaf) .leaf) .leaf .leaf) (.node 1435 (.node 1435 (.node 91 .leaf .leaf) .leaf) .leaf .leaf)) (.node 1455 (.node 1455 (.node 175 .leaf .leaf) .leaf) (.node 1445 (.node 1445 .leaf .leaf) .leaf .leaf) .leaf)) (.node 1515 (.node 1515 (.node 75 .leaf .leaf) .leaf) (.node 1491 (.node 355 (.node 51 .leaf .leaf) (.node 1491 .leaf .leaf)) (.node 1485 (.node 605 (.node 189 (.node 77 .leaf .leaf) .leaf) (.node 1485 .leaf .leaf)) .leaf .leaf) (.node 1505 (.node 1505 (.node 65 .leaf .leaf) .leaf) .leaf .leaf)) (.node 1521 (.node 273 (.node 177 (.node 49 .leaf .leaf) .leaf) (.node 1521 .leaf .leaf)) (.node 1519 (.node 1519 .leaf .leaf) .leaf .leaf) .leaf))) (.node 1647 (.node 671 (.node 207 (.node 191 .leaf .leaf) .leaf) (.node 1647 .leaf .leaf)) (.node 1587 (.node 1587 (.node 179 .leaf .leaf) .leaf) (.node 1573 (.node 1573 .leaf .leaf) (.node 1539 (.node 179 (.node 51 (.node 35 (.node 19 .leaf .leaf) .leaf) (.node 99 (.node 83 .leaf .leaf) .leaf)) (.node 323 (.node 243 (.node 195 .leaf .leaf) .leaf) (.node 1539 (.node 627 .leaf .leaf) .leaf))) .leaf .leaf) (.node 1575 (.node 231 (.node 183 (.node 55 .leaf .leaf) .leaf) (.node 1575 (.node 375 .leaf .leaf) .leaf)) .leaf .leaf)) (.node 1625 (.node 377 (.node 169 .leaf .leaf) (.node 1625 .leaf .leaf)) (.node 1591 (.node 1591 .leaf .leaf) .leaf .leaf) .leaf)) (.node 1701 (.node 197 (.node 101 (.node 53 (.node 21 (.node 5 .leaf .leaf) .leaf) (.node 85 (.node 69 .leaf .leaf) .leaf)) (.node 149 (.node 133 (.node 117 .leaf .leaf) .leaf) (.node 165 .leaf .leaf))) (.node 405 (.node 245 (.node 229 (.node 213 .leaf .leaf) .leaf) (.node 357 (.node 261 .leaf .leaf) .leaf)) (.node 693 (.node 581 (.node 469 .leaf .leaf) .leaf) (.node 1701 .leaf .leaf)))) (.node 1677 (.node 301 (.node 221 (.node 189 .leaf .leaf) .leaf) (.node 1677 .leaf .leaf)) (.node 1659 (.node 395 (.node 203 (.node 187 .leaf .leaf) .leaf) (.node 1659 .leaf .leaf)) .leaf .leaf) .leaf) (.node 1767 (.node 279 (.node 247 (.node 199 .leaf .leaf) .leaf) (.node 1767 .leaf .leaf)) (.node 1755 (.node 315 (.node 155 (.node 75 .leaf .leaf) (.node 235 .leaf .leaf)) (.node 1755 (.node 715 .leaf .leaf) .leaf)) .leaf .leaf) .leaf))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vtRLRL : VTree := (.node 2109 (.node 333 (.node 285 (.node 237 .leaf .leaf) .leaf) (.node 2109 .leaf .leaf)) (.node 1953 (.node 273 (.node 225 (.node 65 .leaf .leaf) .leaf) (.node 1953 (.node 465 .leaf .leaf) .leaf)) (.node 1875 (.node 179 (.node 83 (.node 35 (.node 19 (.node 3 .leaf .leaf) .leaf) (.node 67 (.node 51 .leaf .leaf) .leaf)) (.node 131 (.node 115 (.node 99 .leaf .leaf) .leaf) (.node 163 (.node 147 .leaf .leaf) .leaf))) (.node 275 (.node 227 (.node 211 (.node 195 .leaf .leaf) .leaf) (.node 259 (.node 243 .leaf .leaf) .leaf)) (.node 387 (.node 339 (.node 291 .leaf .leaf) .leaf) (.node 1875 (.node 435 .leaf .leaf) .leaf)))) (.node 1827 (.node 435 (.node 99 .leaf .leaf) (.node 1827 .leaf .leaf)) (.node 1815 (.node 215 (.node 87 (.node 23 .leaf .leaf) .leaf) (.node 1815 (.node 231 .leaf .leaf) .leaf)) .leaf .leaf) (.node 1845 (.node 1845 (.node 117 .leaf .leaf) .leaf) .leaf .leaf)) (.node 1911 (.node 343 (.node 231 (.node 215 .leaf .leaf) (.node 247 .leaf .leaf)) (.node 1911 (.node 455 .leaf .leaf) .leaf)) (.node 1881 (.node 297 (.node 121 .leaf .leaf) (.node 1881 .leaf .leaf)) .leaf .leaf) .leaf)) (.node 2035 (.node 2035 (.node 259 .leaf .leaf) .leaf) (.node 1971 (.node 243 (.node 51 (.node 35 .leaf .leaf) (.node 227 .leaf .leaf)) (.node 1971 (.node 803 .leaf .leaf) .leaf)) (.node 1965 (.node 1965 (.node 93 .leaf .leaf) .leaf) .leaf .leaf) (.node 2025 (.node 185 (.node 89 (.node 41 (.node 25 (.node 9 .leaf .leaf) .leaf) (.node 73 (.node 57 .leaf .leaf) .leaf)) (.node 137 (.node 121 (.node 105 .leaf .leaf) .leaf) (.node 169 (.node 153 .leaf .leaf) .leaf))) (.node 281 (.node 233 (.node 217 (.node 201 .leaf .leaf) .leaf) (.node 265 (.node 249 .leaf .leaf) .leaf)) (.node 825 (.node 425 (.node 297 .leaf .leaf) .leaf) (.node 2025 .leaf .leaf)))) .leaf .leaf)) (.node 2067 (.node 371 (.node 51 .leaf .leaf) (.node 2067 .leaf .leaf)) (.node 2037 (.node 485 (.node 245 (.node 229 .leaf .leaf) .leaf) (.node 2037 .leaf .leaf)) .leaf .leaf) .leaf))) (.node 2223 (.node 255 (.node 63 (.node 47 .leaf .leaf) (.node 143 .leaf .leaf)) (.node 399 (.node 351 .leaf .leaf) (.node 2223 .leaf .leaf))) (.node 2187 (.node 459 (.node 235 (.node 123 (.node 59 (.node 27 (.node 11 .leaf .leaf) (.node 43 .leaf .leaf)) (.node 91 (.node 75 .leaf .leaf) (.node 107 .leaf .leaf))) (.node 187 (.node 155 (.node 139 .leaf .leaf) (.node 171 .leaf .leaf)) (.node 219 (.node 203 .leaf .leaf) .leaf))) (.node 347 (.node 299 (.node 267 (.node 251 .leaf .leaf) (.node 283 .leaf .leaf)) (.node 331 (.node 315 .leaf .leaf) .leaf)) (.node 411 (.node 379 (.node 363 .leaf .leaf) (.node 395 .leaf .leaf)) (.node 443 (.node 427 .leaf .leaf) .leaf)))) (.node 699 (.node 587 (.node 523 (.node 491 (.node 475 .leaf .leaf) (.node 507 .leaf .leaf)) (.node 555 (.node 539 .leaf .leaf) (.node 571 .leaf .leaf))) (.node 651 (.node 619 (.node 603 .leaf .leaf) (.node 635 .leaf .leaf)) (.node 683 (.node 667 .leaf .leaf) .leaf))) (.node 811 (.node 763 (.node 731 (.node 715 .leaf .leaf) (.node 747 .leaf .leaf)) (.node 795 (.node 779 .leaf .leaf) .leaf)) (.node 875 (.node 843 (.node 827 .leaf .leaf) (.node 859 .leaf .leaf)) (.node 2187 (.node 891 .leaf .leaf) .leaf))))) (.node 2145 (.node 273 (.node 241 (.node 49 .leaf .leaf) .leaf) (.node 2145 (.node 385 .leaf .leaf) .leaf)) (.node 2133 (.node 869 (.node 261 (.node 245 .leaf .leaf) .leaf) (.node 2133 .leaf .leaf)) .leaf .leaf) (.node 2163 (.node 515 (.node 259 (.node 243 .leaf .leaf) .leaf) (.node 2163 .leaf .leaf)) .leaf .leaf)) (.node 2205 (.node 525 (.node 285 (.node 125 .leaf .leaf) .leaf) (.node 2205 .leaf .leaf)) (.node 2197 (.node 101 (.node 53 (.node 21 (.node 5 .leaf .leaf) (.node 37 .leaf .leaf)) (.node 85 (.node 69 .leaf .leaf) .leaf)) (.node 165 (.node 133 (.node 117 .leaf .leaf) (.node 149 .leaf .leaf)) (.node 2197 (.node 181 .leaf .leaf) .leaf))) .leaf .leaf) .leaf)) (.node 2299 (.node 2299 .leaf .leaf) (.node 2289 (.node 545 (.node 273 (.node 257 .leaf .leaf) .leaf) (.node 2289 .leaf .leaf)) (.node 2275 (.node 2275 .leaf .leaf) .leaf .leaf) .leaf) (.node 2331 (.node 267 (.node 75 (.node 43 .leaf .leaf) (.node 91 .leaf .leaf)) (.node 555 (.node 315 .leaf .leaf) (.node 2331 .leaf .leaf))) (.node 2325 (.node 325 (.node 165 (.node 85 .leaf .leaf) (.node 261 .leaf .leaf)) (.node 2325 (.node 341 .leaf .leaf) .leaf)) .leaf .leaf) .leaf))))
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def vtRLRR : VTree := (.node 2695 (.node 2695 (.node 343 .leaf .leaf) .leaf) (.node 2527 (.node 2527 .leaf .leaf) (.node 2475 (.node 363 (.node 315 (.node 123 .leaf .leaf) .leaf) (.node 2475 .leaf .leaf)) (.node 2451 (.node 387 (.node 323 (.node 275 .leaf .leaf) .leaf) (.node 2451 .leaf .leaf)) (.node 2401 (.node 209 (.node 97 (.node 49 (.node 17 (.node 1 .leaf .leaf) (.node 33 .leaf .leaf)) (.node 81 (.node 65 .leaf .leaf) .leaf)) (.node 161 (.node 129 (.node 113 .leaf .leaf) (.node 145 .leaf .leaf)) (.node 193 (.node 177 .leaf .leaf) .leaf))) (.node 321 (.node 273 (.node 241 (.node 225 .leaf .leaf) (.node 257 .leaf .leaf)) (.node 305 (.node 289 .leaf .leaf) .leaf)) (.node 369 (.node 353 (.node 337 .leaf .leaf) .leaf) (.node 2401 (.node 385 .leaf .leaf) .leaf)))) .leaf .leaf) (.node 2457 (.node 297 (.node 105 (.node 73 (.node 57 .leaf .leaf) (.node 89 .leaf .leaf)) (.node 281 (.node 217 .leaf .leaf) .leaf)) (.node 585 (.node 377 (.node 329 .leaf .leaf) (.node 441 .leaf .leaf)) (.node 2457 (.node 1001 .leaf .leaf) .leaf))) .leaf .leaf)) (.node 2523 (.node 2523 (.node 283 .leaf .leaf) .leaf) (.node 2511 (.node 303 (.node 143 (.node 127 (.node 31 .leaf .leaf) .leaf) (.node 287 .leaf .leaf)) (.node 1023 (.node 527 (.node 351 .leaf .leaf) .leaf) (.node 2511 .leaf .leaf))) .leaf .leaf) .leaf)) (.node 2613 (.node 469 (.node 325 (.node 293 .leaf .leaf) .leaf) (.node 2613 .leaf .leaf)) (.node 2601 (.node 297 (.node 41 .leaf .leaf) (.node 2601 .leaf .leaf)) (.node 2541 (.node 605 (.node 301 (.node 285 .leaf .leaf) .leaf) (.node 2541 .leaf .leaf)) .leaf .leaf) .leaf) (.node 2625 (.node 273 (.node 81 (.node 65 (.node 49 .leaf .leaf) .leaf) (.node 161 (.node 145 .leaf .leaf) .leaf)) (.node 609 (.node 385 (.node 305 .leaf .leaf) .leaf) (.node 2625 (.node 625 .leaf .leaf) .leaf))) (.node 2619 (.node 1067 (.node 315 (.node 299 .leaf .leaf) .leaf) (.node 2619 .leaf .leaf)) .leaf .leaf) .leaf))) (.node 2883 (.node 403 (.node 323 .leaf .leaf) (.node 2883 .leaf .leaf)) (.node 2793 (.node 441 (.node 329 (.node 313 .leaf .leaf) (.node 361 .leaf .leaf)) (.node 2793 (.node 665 .leaf .leaf) .leaf)) (.node 2745 (.node 345 (.node 153 (.node 57 .leaf .leaf) .leaf) (.node 2745 .leaf .leaf)) (.node 2709 (.node 309 (.node 85 (.node 69 .leaf .leaf) (.node 117 .leaf .leaf)) (.node 645 (.node 357 .leaf .leaf) (.node 2709 .leaf .leaf))) .leaf .leaf) (.node 2775 (.node 407 (.node 375 (.node 311 .leaf .leaf) .leaf) (.node 2775 .leaf .leaf)) .leaf .leaf)) (.node 2847 (.node 511 (.node 351 (.node 319 .leaf .leaf) .leaf) (.node 2847 .leaf .leaf)) (.node 2835 (.node 355 (.node 147 (.node 131 (.node 35 .leaf .leaf) .leaf) (.node 275 (.node 195 .leaf .leaf) .leaf)) (.node 675 (.node 595 (.node 435 .leaf .leaf) .leaf) (.node 2835 (.node 1155 .leaf .leaf) .leaf))) .leaf .leaf) .leaf)) (.node 3003 (.node 715 (.node 539 (.node 363 .leaf .leaf) .leaf) (.node 3003 .leaf .leaf)) (.node 2997 (.node 341 (.node 117 (.node 53 (.node 37 .leaf .leaf) (.node 69 .leaf .leaf)) (.node 165 (.node 149 .leaf .leaf) .leaf)) (.node 629 (.node 405 (.node 357 .leaf .leaf) .leaf) (.node 2997 (.node 1221 .leaf .leaf) .leaf))) (.node 2925 (.node 429 (.node 333 (.node 77 .leaf .leaf) .leaf) (.node 2925 (.node 525 .leaf .leaf) .leaf)) .leaf .leaf) .leaf) (.node 3087 (.node 383 (.node 191 (.node 95 (.node 47 (.node 31 (.node 15 .leaf .leaf) .leaf) (.node 79 (.node 63 .leaf .leaf) .leaf)) (.node 143 (.node 127 (.node 111 .leaf .leaf) .leaf) (.node 175 (.node 159 .leaf .leaf) .leaf))) (.node 287 (.node 239 (.node 223 (.node 207 .leaf .leaf) .leaf) (.node 271 (.node 255 .leaf .leaf) .leaf)) (.node 335 (.node 319 (.node 303 .leaf .leaf) .leaf) (.node 367 (.node 351 .leaf .leaf) .leaf)))) (.node 575 (.node 479 (.node 431 (.node 415 (.node 399 .leaf .leaf) .leaf) (.node 463 (.node 447 .leaf .leaf) .leaf)) (.node 527 (.node 511 (.node 495 .leaf .leaf) .leaf) (.node 559 (.node 543 .leaf .leaf) .leaf))) (.node 671 (.node 623 (.node 607 (.node 591 .leaf .leaf) .leaf) (.node 655 (.node 639 .leaf .leaf) .leaf)) (.node 719 (.node 703 (.node 687 .leaf .leaf) .leaf) (.node 3087 (.node 735 .leaf .leaf) .leaf))))) (.node 3025 (.node 385 (.node 145 (.node 49 .leaf .leaf) .leaf) (.node 3025 .leaf .leaf)) .leaf .leaf) .leaf))))

end Kourovka2052
end

import Mathlib

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- Pratt.lean -/
section
namespace BealWork.Triples

def powm (p a k : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => if k = 0 then 1 else
    (powm p (a * a % p) (k / 2) t * (if k % 2 = 0 then 1 else a)) % p

lemma powm_eq (p a k t : ℕ) (hk : k < 2 ^ t) :
    (powm p a k t : ZMod p) = (a : ZMod p) ^ k := by
  induction t generalizing a k with
  | zero =>
    have h : k = 0 := by simpa using hk
    simp [h, powm]
  | succ t ih =>
    rw [pow_succ] at hk
    by_cases h : k = 0
    · simp [h, powm]
    rw [powm, ite_eq_right h, ZMod.natCast_mod, Nat.cast_mul, ih _ _ (by omega),
      ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul]
    split
    · rw [Nat.cast_one, mul_one, show 2 * (k / 2) = k by omega]
    · rw [← pow_succ, show 2 * (k / 2) + 1 = k by omega]

lemma powm_lt {p : ℕ} (hp : 1 < p) (a k t : ℕ) : powm p a k t < p := by
  cases t with
  | zero => exact hp
  | succ t =>
    rw [powm]; split
    · exact hp
    · exact Nat.mod_lt _ (by omega)

def Test (p a : ℕ) (qs : List ℕ) : Bool :=
  decide (1 < p ∧ p < 2 ^ 72 ∧ qs.prod = p - 1) &&
  (powm p a (p - 1) 72 == 1) &&
  qs.all (fun q => !(powm p a ((p - 1) / q) 72 == 1))

inductive Primes : List ℕ → Prop
  | nil : Primes []
  | cons {p : ℕ} {l : List ℕ} : p.Prime → Primes l → Primes (p :: l)

lemma Primes.mem_of_dvd {q : ℕ} (hq : q.Prime) {l : List ℕ}
    (hl : Primes l) (hd : q ∣ l.prod) : q ∈ l := by
  induction hl with
  | nil =>
    rw [List.prod_nil] at hd
    exact (hq.not_dvd_one hd).elim
  | @cons p l hp ht ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with d | d
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp d))
    · exact List.mem_cons.mpr (.inr (ih d))

theorem verify_prime (p a : ℕ) (qs : List ℕ) (hp : Primes qs) (ok : Test p a qs = true) :
    Nat.Prime p := by
  simp only [Test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne] at ok
  obtain ⟨⟨⟨hlt,hsmall,hprod⟩,he⟩,hs⟩ := ok
  have : Fact (1 < p) := ⟨hlt⟩
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← powm_eq p a _ 72 (by omega), he, Nat.cast_one]
  intro q hq hd
  have hqmem := hp.mem_of_dvd hq (hprod.symm ▸ hd)
  have hltq : (p - 1) / q < 2 ^ 72 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  rw [← powm_eq p a _ 72 hltq]
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (powm_lt hlt _ _ _), ZMod.val_one] at hval
  exact hs q hqmem hval

def Powerful (m : ℕ) : Prop := ∀ p ∈ m.primeFactors, p^2 ∣ m

lemma simple (n p : ℕ) (hp : Nat.Prime p)
    (hc : 1 < n ∧ p ∣ n - 1 ∧ ¬ p^2 ∣ n - 1) : ¬ Powerful (n - 1) := by
  intro h
  exact hc.2.2 (h p (Nat.mem_primeFactors.mpr ⟨hp,hc.2.1,by omega⟩))

end BealWork.Triples
end

/- Candidates.lean -/
section
namespace BealWork.Triples

private theorem p2 : Nat.Prime 2 := Nat.prime_two

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p3 : Nat.Prime 3 :=
  verify_prime 3 2 [2] (.cons p2 .nil) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p5 : Nat.Prime 5 :=
  verify_prime 5 2 [2, 2] (.cons p2 (.cons p2 .nil)) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p7 : Nat.Prime 7 :=
  verify_prime 7 3 [2, 3] (.cons p2 (.cons p3 .nil)) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p11 : Nat.Prime 11 :=
  verify_prime 11 2 [2, 5] (.cons p2 (.cons p5 .nil)) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p13 : Nat.Prime 13 :=
  verify_prime 13 2 [2, 2, 3] (.cons p2 (.cons p2 (.cons p3 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p17 : Nat.Prime 17 :=
  verify_prime 17 3 [2, 2, 2, 2] (.cons p2 (.cons p2 (.cons p2 (.cons p2 .nil)))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p19 : Nat.Prime 19 :=
  verify_prime 19 2 [2, 3, 3] (.cons p2 (.cons p3 (.cons p3 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p23 : Nat.Prime 23 :=
  verify_prime 23 5 [2, 11] (.cons p2 (.cons p11 .nil)) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p31 : Nat.Prime 31 :=
  verify_prime 31 3 [2, 3, 5] (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p37 : Nat.Prime 37 :=
  verify_prime 37 2 [2, 2, 3, 3] (.cons p2 (.cons p2 (.cons p3 (.cons p3 .nil)))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p41 : Nat.Prime 41 :=
  verify_prime 41 6 [2, 2, 2, 5] (.cons p2 (.cons p2 (.cons p2 (.cons p5 .nil)))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p43 : Nat.Prime 43 :=
  verify_prime 43 3 [2, 3, 7] (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p47 : Nat.Prime 47 :=
  verify_prime 47 5 [2, 23] (.cons p2 (.cons p23 .nil)) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p53 : Nat.Prime 53 :=
  verify_prime 53 2 [2, 2, 13] (.cons p2 (.cons p2 (.cons p13 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p61 : Nat.Prime 61 :=
  verify_prime 61 2 [2, 2, 3, 5] (.cons p2 (.cons p2 (.cons p3 (.cons p5 .nil)))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p67 : Nat.Prime 67 :=
  verify_prime 67 2 [2, 3, 11] (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p71 : Nat.Prime 71 :=
  verify_prime 71 7 [2, 5, 7] (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p83 : Nat.Prime 83 :=
  verify_prime 83 2 [2, 41] (.cons p2 (.cons p41 .nil)) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p89 : Nat.Prime 89 :=
  verify_prime 89 3 [2, 2, 2, 11] (.cons p2 (.cons p2 (.cons p2 (.cons p11 .nil)))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p103 : Nat.Prime 103 :=
  verify_prime 103 5 [2, 3, 17] (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p107 : Nat.Prime 107 :=
  verify_prime 107 2 [2, 53] (.cons p2 (.cons p53 .nil)) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p113 : Nat.Prime 113 :=
  verify_prime 113 3 [2, 2, 2, 2, 7] (.cons p2 (.cons p2 (.cons p2 (.cons p2 (.cons p7 .nil))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p131 : Nat.Prime 131 :=
  verify_prime 131 2 [2, 5, 13] (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p151 : Nat.Prime 151 :=
  verify_prime 151 6 [2, 3, 5, 5] (.cons p2 (.cons p3 (.cons p5 (.cons p5 .nil)))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p173 : Nat.Prime 173 :=
  verify_prime 173 2 [2, 2, 43] (.cons p2 (.cons p2 (.cons p43 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p179 : Nat.Prime 179 :=
  verify_prime 179 2 [2, 89] (.cons p2 (.cons p89 .nil)) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p181 : Nat.Prime 181 :=
  verify_prime 181 2 [2, 2, 3, 3, 5] (.cons p2 (.cons p2 (.cons p3 (.cons p3 (.cons p5 .nil))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p191 : Nat.Prime 191 :=
  verify_prime 191 19 [2, 5, 19] (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p239 : Nat.Prime 239 :=
  verify_prime 239 7 [2, 7, 17] (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p241 : Nat.Prime 241 :=
  verify_prime 241 7 [2, 2, 2, 2, 3, 5] (.cons p2 (.cons p2 (.cons p2 (.cons p2 (.cons p3 (.cons p5 .nil)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p263 : Nat.Prime 263 :=
  verify_prime 263 5 [2, 131] (.cons p2 (.cons p131 .nil)) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p283 : Nat.Prime 283 :=
  verify_prime 283 3 [2, 3, 47] (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p311 : Nat.Prime 311 :=
  verify_prime 311 17 [2, 5, 31] (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p347 : Nat.Prime 347 :=
  verify_prime 347 2 [2, 173] (.cons p2 (.cons p173 .nil)) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p367 : Nat.Prime 367 :=
  verify_prime 367 6 [2, 3, 61] (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p373 : Nat.Prime 373 :=
  verify_prime 373 2 [2, 2, 3, 31] (.cons p2 (.cons p2 (.cons p3 (.cons p31 .nil)))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p443 : Nat.Prime 443 :=
  verify_prime 443 2 [2, 13, 17] (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p647 : Nat.Prime 647 :=
  verify_prime 647 5 [2, 17, 19] (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p659 : Nat.Prime 659 :=
  verify_prime 659 2 [2, 7, 47] (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p701 : Nat.Prime 701 :=
  verify_prime 701 2 [2, 2, 5, 5, 7] (.cons p2 (.cons p2 (.cons p5 (.cons p5 (.cons p7 .nil))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p757 : Nat.Prime 757 :=
  verify_prime 757 2 [2, 2, 3, 3, 3, 7] (.cons p2 (.cons p2 (.cons p3 (.cons p3 (.cons p3 (.cons p7 .nil)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p853 : Nat.Prime 853 :=
  verify_prime 853 2 [2, 2, 3, 71] (.cons p2 (.cons p2 (.cons p3 (.cons p71 .nil)))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p953 : Nat.Prime 953 :=
  verify_prime 953 3 [2, 2, 2, 7, 17] (.cons p2 (.cons p2 (.cons p2 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p1151 : Nat.Prime 1151 :=
  verify_prime 1151 17 [2, 5, 5, 23] (.cons p2 (.cons p5 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p1153 : Nat.Prime 1153 :=
  verify_prime 1153 5 [2, 2, 2, 2, 2, 2, 2, 3, 3] (.cons p2 (.cons p2 (.cons p2 (.cons p2 (.cons p2 (.cons p2 (.cons p2 (.cons p3 (.cons p3 .nil))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p1163 : Nat.Prime 1163 :=
  verify_prime 1163 5 [2, 7, 83] (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p1319 : Nat.Prime 1319 :=
  verify_prime 1319 13 [2, 659] (.cons p2 (.cons p659 .nil)) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p1447 : Nat.Prime 1447 :=
  verify_prime 1447 3 [2, 3, 241] (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p2083 : Nat.Prime 2083 :=
  verify_prime 2083 2 [2, 3, 347] (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p2293 : Nat.Prime 2293 :=
  verify_prime 2293 2 [2, 2, 3, 191] (.cons p2 (.cons p2 (.cons p3 (.cons p191 .nil)))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p2297 : Nat.Prime 2297 :=
  verify_prime 2297 5 [2, 2, 2, 7, 41] (.cons p2 (.cons p2 (.cons p2 (.cons p7 (.cons p41 .nil))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p2713 : Nat.Prime 2713 :=
  verify_prime 2713 5 [2, 2, 2, 3, 113] (.cons p2 (.cons p2 (.cons p2 (.cons p3 (.cons p113 .nil))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p4019 : Nat.Prime 4019 :=
  verify_prime 4019 2 [2, 7, 7, 41] (.cons p2 (.cons p7 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p6449 : Nat.Prime 6449 :=
  verify_prime 6449 3 [2, 2, 2, 2, 13, 31] (.cons p2 (.cons p2 (.cons p2 (.cons p2 (.cons p13 (.cons p31 .nil)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p8039 : Nat.Prime 8039 :=
  verify_prime 8039 11 [2, 4019] (.cons p2 (.cons p4019 .nil)) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p9173 : Nat.Prime 9173 :=
  verify_prime 9173 2 [2, 2, 2293] (.cons p2 (.cons p2 (.cons p2293 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p12479 : Nat.Prime 12479 :=
  verify_prime 12479 23 [2, 17, 367] (.cons p2 (.cons p17 (.cons p367 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p28591 : Nat.Prime 28591 :=
  verify_prime 28591 3 [2, 3, 5, 953] (.cons p2 (.cons p3 (.cons p5 (.cons p953 .nil)))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p37591 : Nat.Prime 37591 :=
  verify_prime 37591 6 [2, 3, 5, 7, 179] (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p179 .nil))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p42409 : Nat.Prime 42409 :=
  verify_prime 42409 14 [2, 2, 2, 3, 3, 19, 31] (.cons p2 (.cons p2 (.cons p2 (.cons p3 (.cons p3 (.cons p19 (.cons p31 .nil))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p75659 : Nat.Prime 75659 :=
  verify_prime 75659 2 [2, 11, 19, 181] (.cons p2 (.cons p11 (.cons p19 (.cons p181 .nil)))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p274957 : Nat.Prime 274957 :=
  verify_prime 274957 2 [2, 2, 3, 11, 2083] (.cons p2 (.cons p2 (.cons p3 (.cons p11 (.cons p2083 .nil))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p424577 : Nat.Prime 424577 :=
  verify_prime 424577 3 [2, 2, 2, 2, 2, 2, 2, 31, 107] (.cons p2 (.cons p2 (.cons p2 (.cons p2 (.cons p2 (.cons p2 (.cons p2 (.cons p31 (.cons p107 .nil))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p530641 : Nat.Prime 530641 :=
  verify_prime 530641 21 [2, 2, 2, 2, 3, 3, 5, 11, 67] (.cons p2 (.cons p2 (.cons p2 (.cons p2 (.cons p3 (.cons p3 (.cons p5 (.cons p11 (.cons p67 .nil))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p796337 : Nat.Prime 796337 :=
  verify_prime 796337 3 [2, 2, 2, 2, 71, 701] (.cons p2 (.cons p2 (.cons p2 (.cons p2 (.cons p71 (.cons p701 .nil)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p1984079 : Nat.Prime 1984079 :=
  verify_prime 1984079 11 [2, 853, 1163] (.cons p2 (.cons p853 (.cons p1163 .nil))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p2192273 : Nat.Prime 2192273 :=
  verify_prime 2192273 3 [2, 2, 2, 2, 181, 757] (.cons p2 (.cons p2 (.cons p2 (.cons p2 (.cons p181 (.cons p757 .nil)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p6291487 : Nat.Prime 6291487 :=
  verify_prime 6291487 5 [2, 3, 3, 3, 263, 443] (.cons p2 (.cons p3 (.cons p3 (.cons p3 (.cons p263 (.cons p443 .nil)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p88526929 : Nat.Prime 88526929 :=
  verify_prime 88526929 23 [2, 2, 2, 2, 3, 7, 7, 7, 19, 283] (.cons p2 (.cons p2 (.cons p2 (.cons p2 (.cons p3 (.cons p7 (.cons p7 (.cons p7 (.cons p19 (.cons p283 .nil)))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p223611847 : Nat.Prime 223611847 :=
  verify_prime 223611847 3 [2, 3, 17, 2192273] (.cons p2 (.cons p3 (.cons p17 (.cons p2192273 .nil)))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p6662713730399 : Nat.Prime 6662713730399 :=
  verify_prime 6662713730399 11 [2, 11, 11, 311, 88526929] (.cons p2 (.cons p11 (.cons p11 (.cons p311 (.cons p88526929 .nil))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p13325427460799 : Nat.Prime 13325427460799 :=
  verify_prime 13325427460799 11 [2, 6662713730399] (.cons p2 (.cons p6662713730399 .nil)) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p53719847633183 : Nat.Prime 53719847633183 :=
  verify_prime 53719847633183 5 [2, 17, 796337, 1984079] (.cons p2 (.cons p17 (.cons p796337 (.cons p1984079 .nil)))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p208241673295152023 : Nat.Prime 208241673295152023 :=
  verify_prime 208241673295152023 5 [2, 37, 373, 647, 42409, 274957] (.cons p2 (.cons p37 (.cons p373 (.cons p647 (.cons p42409 (.cons p274957 .nil)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem p370385962041286630031 : Nat.Prime 370385962041286630031 :=
  verify_prime 370385962041286630031 13 [2, 5, 1447, 12479, 9173, 223611847] (.cons p2 (.cons p5 (.cons p1447 (.cons p12479 (.cons p9173 (.cons p223611847 .nil)))))) (by decide +kernel)

private theorem addCenter {n : ℕ} {l : List ℕ} (e : ¬ Powerful (n-1))
    (h : ∀ x ∈ l, ¬ Powerful (x-1)) : ∀ x ∈ n :: l, ¬ Powerful (x-1) := by
  intro x hmem
  rcases List.mem_cons.mp hmem with he|ht
  · exact he.symm ▸ e
  · exact h x ht

def centers : List ℕ := [
  8,
  288,
  9800,
  235224,
  332928,
  465124,
  1825200,
  11309768,
  384199200,
  592192224,
  13051463048,
  221322261600,
  443365544448,
  865363202000,
  8192480787000,
  13325427460800,
  15061377048200,
  511643454094368,
  1558709801289000,
  17380816062160328,
  208241673295152024,
  590436102659356800,
  1402766523033033600,
  1610006506595061124,
  20057446674355970888,
  97286307456665386800,
  117725514040791821024,
  161461422688535037152,
  681362750825443653408,
  23146276081390728245000,
  195934173919840627286400,
  786292024016459316676608,
  2995413885506232668808000,
  26710782540478226038759688,
  710268068052224243856403200,
  907380314352243226001152800,
  3322829710916250618861165024,
  9482766332091483269809558224,
  30824219905435791458000435528,
  184354072372621964859224505624,
  1047116096470464666346013655168,
  2130548494946799848717665989136,
  5572961543154964861345352253124,
  9718304978537581699085289156000,
  35571123060090362864306463840200,
  1208371067946601872720073756911648]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem exclude_table : ∀ n ∈ centers, ¬ Powerful (n-1) := by
  unfold centers
  refine addCenter (simple 8 7 p7 (by decide +kernel)) ?_
  refine addCenter (simple 288 7 p7 (by decide +kernel)) ?_
  refine addCenter (simple 9800 41 p41 (by decide +kernel)) ?_
  refine addCenter (simple 235224 71 p71 (by decide +kernel)) ?_
  refine addCenter (simple 332928 7 p7 (by decide +kernel)) ?_
  refine addCenter (simple 465124 3 p3 (by decide +kernel)) ?_
  refine addCenter (simple 1825200 1153 p1153 (by decide +kernel)) ?_
  refine addCenter (simple 11309768 7 p7 (by decide +kernel)) ?_
  refine addCenter (simple 384199200 23 p23 (by decide +kernel)) ?_
  refine addCenter (simple 592192224 7 p7 (by decide +kernel)) ?_
  refine addCenter (simple 13051463048 7 p7 (by decide +kernel)) ?_
  refine addCenter (simple 221322261600 2713 p2713 (by decide +kernel)) ?_
  refine addCenter (simple 443365544448 7 p7 (by decide +kernel)) ?_
  refine addCenter (simple 865363202000 37591 p37591 (by decide +kernel)) ?_
  refine addCenter (simple 8192480787000 151 p151 (by decide +kernel)) ?_
  refine addCenter (simple 13325427460800 13325427460799 p13325427460799 (by decide +kernel)) ?_
  refine addCenter (simple 15061377048200 103 p103 (by decide +kernel)) ?_
  refine addCenter (simple 511643454094368 239 p239 (by decide +kernel)) ?_
  refine addCenter (simple 1558709801289000 1151 p1151 (by decide +kernel)) ?_
  refine addCenter (simple 17380816062160328 47 p47 (by decide +kernel)) ?_
  refine addCenter (simple 208241673295152024 208241673295152023 p208241673295152023 (by decide +kernel)) ?_
  refine addCenter (simple 590436102659356800 41 p41 (by decide +kernel)) ?_
  refine addCenter (simple 1402766523033033600 41 p41 (by decide +kernel)) ?_
  refine addCenter (simple 1610006506595061124 3 p3 (by decide +kernel)) ?_
  refine addCenter (simple 20057446674355970888 7 p7 (by decide +kernel)) ?_
  refine addCenter (simple 97286307456665386800 23 p23 (by decide +kernel)) ?_
  refine addCenter (simple 117725514040791821024 6291487 p6291487 (by decide +kernel)) ?_
  refine addCenter (simple 161461422688535037152 75659 p75659 (by decide +kernel)) ?_
  refine addCenter (simple 681362750825443653408 7 p7 (by decide +kernel)) ?_
  refine addCenter (simple 23146276081390728245000 424577 p424577 (by decide +kernel)) ?_
  refine addCenter (simple 195934173919840627286400 370385962041286630031 p370385962041286630031 (by decide +kernel)) ?_
  refine addCenter (simple 786292024016459316676608 7 p7 (by decide +kernel)) ?_
  refine addCenter (simple 2995413885506232668808000 28591 p28591 (by decide +kernel)) ?_
  refine addCenter (simple 26710782540478226038759688 7 p7 (by decide +kernel)) ?_
  refine addCenter (simple 710268068052224243856403200 530641 p530641 (by decide +kernel)) ?_
  refine addCenter (simple 907380314352243226001152800 41 p41 (by decide +kernel)) ?_
  refine addCenter (simple 3322829710916250618861165024 53719847633183 p53719847633183 (by decide +kernel)) ?_
  refine addCenter (simple 9482766332091483269809558224 1319 p1319 (by decide +kernel)) ?_
  refine addCenter (simple 30824219905435791458000435528 7 p7 (by decide +kernel)) ?_
  refine addCenter (simple 184354072372621964859224505624 8039 p8039 (by decide +kernel)) ?_
  refine addCenter (simple 1047116096470464666346013655168 7 p7 (by decide +kernel)) ?_
  refine addCenter (simple 2130548494946799848717665989136 5 p5 (by decide +kernel)) ?_
  refine addCenter (simple 5572961543154964861345352253124 3 p3 (by decide +kernel)) ?_
  refine addCenter (simple 9718304978537581699085289156000 6449 p6449 (by decide +kernel)) ?_
  refine addCenter (simple 35571123060090362864306463840200 2297 p2297 (by decide +kernel)) ?_
  refine addCenter (simple 1208371067946601872720073756911648 7 p7 (by decide +kernel)) ?_
  simp

end BealWork.Triples
end

/- Reduction.lean -/
section
namespace BealWork.Triples

def oddPart (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p % 2 = 1), p

lemma four_dvd_of_even {n : ℕ} (hn : 0 < n) (hc : Powerful n) (h : 2 ∣ n) :
    4 ∣ n :=
  hc 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hn.ne'⟩)

theorem parity {n : ℕ} (ha : Powerful n) (hb : Powerful (n+1))
    (hc : Powerful (n+2)) : 0 < n ∧ 4 ∣ n+1 := by
  have l : 0 < n → 2 ∣ n → 4 ∣ n := fun hn => four_dvd_of_even hn ha
  have m : 2 ∣ n+1 → 4 ∣ n+1 := four_dvd_of_even (by omega) hb
  have r : 2 ∣ n+2 → 4 ∣ n+2 := four_dvd_of_even (by omega) hc
  omega

lemma pow_decomp {n : ℕ} (h : 2 ≤ n) : 2 * (n / 2 - n % 2) + 3 * (n % 2) = n := by
  omega

lemma oddPart_eq (n : ℕ) :
    oddPart n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2) := by
  unfold oddPart
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun p hp => ?_
  rcases (show n.factorization p % 2 = 0 ∨ n.factorization p % 2 = 1 by omega) with h|h <;> simp [h]

theorem squarefree_oddPart (n : ℕ) : Squarefree (oddPart n) := by
  unfold oddPart
  exact (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd
    (Finset.prod_dvd_prod_of_subset _ _ (fun x => x) (Finset.filter_subset _ _))

theorem square_cube {n : ℕ} (hn : 0 < n) (h : Powerful n) :
    ∃ a : ℕ, 0 < a ∧ n = a^2 * (oddPart n)^3 := by
  let f (p : ℕ) := n.factorization p / 2 - n.factorization p % 2
  let a := ∏ p ∈ n.primeFactors, p^(f p)
  have hprod : n = a^2 * (oddPart n)^3 := by
    rw [oddPart_eq]
    dsimp [a]
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine (Nat.prod_primeFactors_pow_factorization hn.ne').trans ?_
    refine Finset.prod_congr rfl fun p hp => ?_
    have hprime := (Nat.mem_primeFactors.mp hp).1
    have htwo : 2 ≤ n.factorization p := by
      exact (hprime.pow_dvd_iff_le_factorization hn.ne').mp (h p hp)
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    dsimp [f]
    omega
  refine ⟨a,?_,hprod⟩
  by_contra! hq
  simp [show a = 0 by omega] at hprod
  omega

def Triple (n : ℕ) : Prop := Powerful (n-1) ∧ Powerful n ∧ Powerful (n+1)

def HeightOne : Prop := ∀ n : ℕ, 1 < n → 4 ∣ n → Triple n →
  n * (oddPart n)^3 ≤ 2^114

def CoverOne : Prop := ∀ n : ℕ, 1 < n → 4 ∣ n → Powerful n → Powerful (n+1) →
  n * (oddPart n)^3 ≤ 2^114 → n ∈ centers

def EquationCover : Prop := ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
  Squarefree b → Squarefree d → 4 ∣ a^2 * b^3 → a^2 * b^3 + 1 = c^2 * d^3 →
  a * b^3 ≤ 2^57 → a^2 * b^3 ∈ centers

theorem cover_of_equation (search : EquationCover) : CoverOne := by
  intro n hn he h0 h1 hsize
  obtain ⟨a,ha,e⟩ := square_cube (by omega : 0 < n) h0
  obtain ⟨c,hc,g⟩ := square_cube (by omega : 0 < n+1) h1
  have heq : a^2 * (oddPart n)^3 * (oddPart n)^3 ≤ 2^114 := by rwa [← e]
  have hb : a * (oddPart n)^3 ≤ 2^57 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _) ?_
    rw [mul_pow, sq ((oddPart n)^3), ← mul_assoc, ← pow_mul]
    exact heq
  rw [e]
  refine search a _ c (oddPart (n+1)) ha (Nat.pos_of_ne_zero (squarefree_oddPart n).ne_zero)
    hc (Nat.pos_of_ne_zero (squarefree_oddPart _).ne_zero) (squarefree_oddPart _)
    (squarefree_oddPart _) ?_ ?_ hb
  · rwa [← e]
  · rwa [← e]

theorem viaRange (height : HeightOne) (cover : CoverOne) :
    ¬ ∃ (n : ℕ), Powerful n ∧ Powerful (n+1) ∧ Powerful (n+2) := by
  rintro ⟨n,ha,hb,hc⟩
  obtain ⟨hn,h4⟩ := parity ha hb hc
  have ht : Triple (n+1) := ⟨by simpa using ha, hb, hc⟩
  have hm := cover (n+1) (by omega) h4 hb hc (height _ (by omega) h4 ht)
  exact exclude_table (n+1) hm ht.1

end BealWork.Triples
end

/- Height.lean -/
section
namespace BealWork.Triples

open Real

def simplePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p

def thirdPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 3 ≤ n.factorization p), p

def extraPart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 3)

noncomputable def logWeight (n : ℕ) : ℝ :=
  log n + 3.09 * log (thirdPart n) + 1.801 * log (extraPart n)

noncomputable def Y : ℝ := 2 - 2 / √3
noncomputable def R : ℝ := 8 * √3 / 3 - 1 / √3
noncomputable def A₀ : ℝ := Y - R / 6

 
def StepOneEstimate : Prop := ∀ n : ℕ, 1 < n → 4 ∣ n →
    A₀ * logWeight n <
      (if n.factorization 2 = 2 then (13.1952 : ℝ) else 13.3491) +
      Y * log (simplePart n) + R / 2 * log (simplePart (n^2-1))

theorem val_ge_two {n p : ℕ} (h : Powerful n) (hp : p ∈ n.primeFactors) :
    2 ≤ n.factorization p :=
  ((Nat.mem_primeFactors.mp hp).1.pow_dvd_iff_le_factorization
    (Nat.mem_primeFactors.mp hp).2.2).mp (h p hp)

theorem simple_eq_one {n : ℕ} (h : Powerful n) : simplePart n = 1 := by
  have he : n.primeFactors.filter (fun p => n.factorization p = 1) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp, hv⟩ := Finset.mem_filter.mp hp
    have := val_ge_two h hp
    omega
  simp [simplePart, he]

theorem powerful_mul {n m : ℕ} (ha : Powerful n) (hb : Powerful m) :
    Powerful (n*m) := by
  intro p hp
  obtain ⟨h,hd,hne⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hn,hm⟩ := mul_ne_zero_iff.mp hne
  rcases h.dvd_mul.mp hd with l | r
  · exact dvd_mul_of_dvd_left (ha p (Nat.mem_primeFactors.mpr ⟨h,l,hn⟩)) _
  · exact dvd_mul_of_dvd_right (hb p (Nat.mem_primeFactors.mpr ⟨h,r,hm⟩)) _

theorem powerful_neighbors {n : ℕ} (hn : 1 < n) (h : Triple n) :
    Powerful (n^2-1) := by
  have he : n^2 - 1 = (n-1)*(n+1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
    have : (m+1)^2 = m * (m+1+1) + 1 := by ring
    omega
  rw [he]
  exact powerful_mul h.1 h.2.2

theorem oddPart_dvd_third {n : ℕ} (h : Powerful n) : oddPart n ∣ thirdPart n := by
  unfold oddPart thirdPart
  refine Finset.prod_dvd_prod_of_subset _ _ (fun p => p) ?_
  intro p hp
  obtain ⟨hp,hv⟩ := Finset.mem_filter.mp hp
  have := val_ge_two h hp
  exact Finset.mem_filter.mpr ⟨hp, by omega⟩

theorem oddPart_pos (n : ℕ) : 0 < oddPart n :=
  Nat.pos_of_ne_zero (squarefree_oddPart n).ne_zero

theorem third_pos (n : ℕ) : 0 < thirdPart n :=
  Finset.prod_pos fun _ hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos

theorem extra_pos (n : ℕ) : 0 < extraPart n :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.mem_primeFactors.mp hp).1.pos _

theorem le_logWeight {n : ℕ} (hn : 0 < n) (h : Powerful n) :
    log ((n * (oddPart n)^3 : ℕ) : ℝ) ≤ logWeight n := by
  have ht : (1 : ℝ) ≤ thirdPart n := by exact_mod_cast third_pos n
  have he : (1 : ℝ) ≤ extraPart n := by exact_mod_cast extra_pos n
  have hs : (0 : ℝ) < oddPart n := by exact_mod_cast oddPart_pos n
  have hle : (oddPart n : ℝ) ≤ thirdPart n := by
    exact_mod_cast Nat.le_of_dvd (third_pos n) (oddPart_dvd_third h)
  have hm := log_le_log hs hle
  push_cast
  rw [log_mul (by positivity) (by positivity), log_pow]
  unfold logWeight
  norm_num
  linarith [log_nonneg ht, log_nonneg he]

theorem A₀_gt : (0.171724 : ℝ) < A₀ := by
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hpos : (0 : ℝ) < √3 := by positivity
  have hu : √3 < (1.7320509 : ℝ) := by nlinarith
  have he : (1 : ℝ) / √3 = √3/3 := by
    rw [div_eq_div_iff (ne_of_gt hpos) (by norm_num)]
    nlinarith
  unfold A₀ Y R
  rw [show (2 : ℝ) / √3 = 2 * (1 / √3) by ring, he]
  linarith

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
theorem logWeight_bound (hi : StepOneEstimate) {n : ℕ} (hn : 1 < n)
    (he : 4 ∣ n) (ht : Triple n) : logWeight n < 112.15 * log 2 := by
  have hw := hi n hn he
  rw [simple_eq_one ht.2.1, simple_eq_one (powerful_neighbors hn ht),
    Nat.cast_one, log_one, mul_zero, mul_zero, add_zero, add_zero] at hw
  have hlim : A₀ * logWeight n < 13.3491 := by
    split_ifs at hw <;> linarith
  have h2 := Real.log_two_gt_d9
  have hA : 0 < A₀ := by linarith [A₀_gt]
  apply lt_of_mul_lt_mul_left _ hA.le
  calc
    _ < 13.3491 := hlim
    _ < 0.171724 * (112.15 * 0.6931471803) := by norm_num
    _ ≤ A₀ * (112.15 * log 2) := by
      have := A₀_gt.le
      gcongr

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1000000 in
theorem sharpened_height (hi : StepOneEstimate) {n : ℕ} (hn : 1 < n)
    (he : 4 ∣ n) (ht : Triple n) : n * (oddPart n)^3 < 2^113 := by
  have h := (le_logWeight (by omega : 0 < n) ht.2.1).trans_lt (logWeight_bound hi hn he ht)
  have hs := oddPart_pos n
  have hn0 : 0 < n := by omega
  have hx : ((n * (oddPart n)^3 : ℕ) : ℝ) < (2 : ℝ)^113 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    norm_num at h ⊢
    linarith only [h,Real.log_two_gt_d9]
  exact_mod_cast hx

theorem height_of_estimate (hi : StepOneEstimate) : HeightOne := by
  intro n hn he h
  exact le_trans (sharpened_height hi hn he h).le (by norm_num)

end BealWork.Triples
end

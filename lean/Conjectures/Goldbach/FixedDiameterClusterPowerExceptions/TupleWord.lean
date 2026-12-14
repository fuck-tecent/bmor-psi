import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Word
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.TupleBasic

/-!
A squarefree product has at most one slot containing any given prime.
A word therefore recovers the tuple by taking the product of the primes
of each colour. We extend the tuple coefficients by zero on words whose
products are outside the allowed range.
-/

noncomputable section
namespace FixedCluster

open Finset

namespace TupleWord

variable {K D R : ℕ} {s : Finset ℕ} {u v : SlotWord K} {d : Fin K → ℕ}

def decode (s : Finset ℕ) (u : SlotWord K) (i : Fin K) : ℕ :=
  ∏ p ∈ s with u p = some i, p

def encode (d : Fin K → ℕ) (p : ℕ) : Option (Fin K) :=
  if h : ∃ i, p ∈ (d i).primeFactors then some h.choose else none

theorem decode_factors (hs : ∀ p ∈ s, Nat.Prime p) (u : SlotWord K) (i : Fin K) :
    (decode s u i).primeFactors = s.filter (fun p => u p = some i) :=
  Nat.primeFactors_prod fun p hp => hs p (mem_filter.mp hp).1

theorem decode_dvd (s : Finset ℕ) (huv : subword u v) (i : Fin K) :
    decode s u i ∣ decode s v i := by
  apply prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp, (huv p).elim (by simp [h]) (fun e => e.symm.trans h)⟩

theorem tprod_decode (s : Finset ℕ) (u : SlotWord K) :
    tprod (decode s u) = wordProd s u := by
  simp only [tprod, decode, prod_filter, wordProd]
  rw [Finset.prod_comm]
  apply prod_congr rfl
  intro p _
  cases h : u p <;> simp

theorem tmon_decode (hs : ∀ p ∈ s, Nat.Prime p) (u : SlotWord K) (h : Fin K → ℤ)
    (t : ℤ) : tmon h (decode s u) t = wordMon s h u t := by
  simp only [tmon, mon, decode_factors hs, prod_filter, wordMon]
  rw [Finset.prod_comm]
  apply prod_congr rfl
  intro p _
  cases e : u p <;> simp

private theorem unique_slot (hsq : Squarefree (tprod d)) {p : ℕ} {i j : Fin K}
    (hi : p ∈ (d i).primeFactors) (hj : p ∈ (d j).primeFactors) : i = j := by
  by_contra hij
  have hdiv : d i * d j ∣ tprod d := by
    simpa [tprod, hij] using
      prod_dvd_prod_of_subset {i, j} univ d (subset_univ _)
  have hpp := mul_dvd_mul (Nat.dvd_of_mem_primeFactors hi) (Nat.dvd_of_mem_primeFactors hj)
  exact (Nat.prime_of_mem_primeFactors hi).ne_one (Nat.isUnit_iff.mp (hsq p (hpp.trans hdiv)))

theorem encode_some (hsq : Squarefree (tprod d)) {p : ℕ} {i : Fin K} :
    encode d p = some i ↔ p ∈ (d i).primeFactors := by
  unfold encode
  split
  · rename_i h
    refine ⟨fun he => ?_, fun hi => congrArg some (unique_slot hsq h.choose_spec hi)⟩
    rw [← Option.some.inj he]
    exact h.choose_spec
  · rename_i h
    exact iff_of_false (by simp) (fun hi => h ⟨i,hi⟩)

def alphabet (D R : ℕ) : Finset ℕ := (Nat.primesLE R).filter (D < ·)

theorem alphabet_prime (D R : ℕ) : ∀ p ∈ alphabet D R, Nat.Prime p :=
  fun _ hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1

private theorem factors_subset {a : ℕ} (ha : a ∈ gDomain (primorial D) R) :
    a.primeFactors ⊆ alphabet D R := by
  obtain ⟨ha,_,hc⟩ := mem_filter.mp ha
  intro p hp
  obtain ⟨hpr,hd,hz⟩ := Nat.mem_primeFactors.mp hp
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd).trans
    (mem_Icc.mp ha).2, hpr⟩, lt_of_not_ge (fun h =>
      hpr.coprime_iff_not_dvd.mp (hc.of_dvd_left hd) (hpr.dvd_primorial_iff.mpr h))⟩

theorem encode_mem (hd : ∀ i, d i ∈ gDomain (primorial D) R) :
    encode d ∈ words K (alphabet D R) := by
  refine mem_words.mpr (fun p hp => ?_)
  exact dite_eq_right (fun h : ∃ i, p ∈ (d i).primeFactors =>
    hp (factors_subset (hd h.choose) h.choose_spec))

theorem decode_encode (hd : ∀ i, d i ∈ gDomain (primorial D) R)
    (hsq : Squarefree (tprod d)) : decode (alphabet D R) (encode d) = d := by
  funext i
  have hs : (alphabet D R).filter (fun p => encode d p = some i) = (d i).primeFactors := by
    ext p
    rw [mem_filter, encode_some hsq]
    exact and_iff_right_of_imp (fun hp => factors_subset (hd i) hp)
  unfold decode
  rw [hs, Nat.prod_primeFactors_of_squarefree (mem_filter.mp (hd i)).2.1]

theorem encode_decode (hs : ∀ p ∈ s, Nat.Prime p) (hu : u ∈ words K s)
    (hsq : Squarefree (tprod (decode s u))) : encode (decode s u) = u := by
  funext p
  have he (i : Fin K) : encode (decode s u) p = some i ↔ u p = some i := by
    rw [encode_some hsq, decode_factors hs, mem_filter]
    refine and_iff_right_of_imp (fun hp => ?_)
    by_contra h
    simp [mem_words.mp hu p h] at hp
  cases h : u p with
  | none =>
    cases he' : encode (decode s u) p with
    | none => rfl
    | some i => exact ((he i).mp he').symm.trans h
  | some i => exact (he i).mpr h

theorem sum_decode (D R : ℕ) (g : (Fin K → ℕ) → ℝ) :
    (∑ u ∈ words K (alphabet D R),
      if decode (alphabet D R) u ∈ tdom (primorial D) R K then g (decode (alphabet D R) u)
      else 0) = ∑ d ∈ tdom (primorial D) R K, g d := by
  rw [← sum_filter]
  refine sum_bij' (fun u _ => decode (alphabet D R) u) (fun d _ => encode d)
    (fun _ hu => (mem_filter.mp hu).2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    obtain ⟨hi,hs,_⟩ := mem_tdom.mp hd
    refine mem_filter.mpr ⟨encode_mem hi, ?_⟩
    rwa [decode_encode hi hs]
  · intro u hu
    obtain ⟨hw,hd⟩ := mem_filter.mp hu
    exact encode_decode (alphabet_prime D R) hw (mem_tdom.mp hd).2.1
  · intro d hd
    exact decode_encode (mem_tdom.mp hd).1 (mem_tdom.mp hd).2.1

end TupleWord

open TupleWord

theorem exists_word_coeff {D R K : ℕ} {A : Finset ℤ}
    {h : Fin K → ℤ} {f : (Fin K → ℕ) → ℝ}
    (hf : ∀ d, 0 ≤ f d)
    (ha : ∀ {d e : Fin K → ℕ}, d ∈ tdom (primorial D) R K → (∀ i, e i ∣ d i) → f d ≤ f e)
    (hh : ∀ d ∈ tdom (primorial D) R K, f d ≠ 0 → ∀ i, d i ≠ 1 → h i ∈ A) :
    let s := (Nat.primesLE R).filter (D < ·)
    ∃ F : SlotWord K → ℝ,
      (∀ u ∈ words K s, 0 ≤ F u) ∧
      (∀ u ∈ words K s, ∀ v ∈ words K s, subword u v → F v ≤ F u) ∧
      (∀ u ∈ words K s, F u ≠ 0 → wordProd s u ≤ R) ∧
      (∀ u ∈ words K s, F u ≠ 0 → ∀ p ∈ s, ∀ i, u p = some i → h i ∈ A) ∧
      (∀ t, ∑ u ∈ words K s, F u * wordMon s h u t = sieveP (primorial D) R f h t) ∧
      (∑ u ∈ words K s, (F u)^2 / ((wordProd s u).totient : ℝ) = sieveA (primorial D) R f) := by
  let s := alphabet D R
  let dec (u : SlotWord K) := decode s u
  let F (u : SlotWord K) := if dec u ∈ tdom (primorial D) R K then f (dec u) else 0
  have hs : ∀ p ∈ s, Nat.Prime p := alphabet_prime D R
  have hF (u : SlotWord K) : 0 ≤ F u := by
    unfold F
    split
    · exact hf _
    · exact le_rfl
  have hmem (u : SlotWord K) (hu : F u ≠ 0) : dec u ∈ tdom (primorial D) R K := by
    by_contra he
    exact hu (ite_eq_right he)
  refine ⟨F, fun u _ => hF u, ?_, ?_, ?_, ?_, ?_⟩
  · intro u _ v _ huv
    by_cases hv : dec v ∈ tdom (primorial D) R K
    · have hdiv : ∀ i, dec u i ∣ dec v i := decode_dvd s huv
      have hu := tdom_of_dvd hv hdiv
      simp only [F, ite_eq_left hv, ite_eq_left hu]
      exact ha hv hdiv
    · rw [show F v = 0 from ite_eq_right hv]
      exact hF u
  · intro u _ hu
    rw [← tprod_decode]
    exact (mem_tdom.mp (hmem u hu)).2.2
  · intro u _ hu p hp i hpi
    have hd := hmem u hu
    apply hh (dec u) hd
    · rwa [show f (dec u) = F u from (ite_eq_left hd).symm]
    · intro hi
      have hpf : p ∈ (dec u i).primeFactors := by
        rw [show dec u = decode s u from rfl, decode_factors hs]
        exact mem_filter.mpr ⟨hp, hpi⟩
      simp [hi] at hpf
  · intro t
    refine Eq.trans ?_ (sum_decode D R (fun d => f d * tmon h d t))
    apply sum_congr rfl
    intro u _
    change F u * wordMon s h u t = _
    rw [← tmon_decode hs]
    change F u * tmon h (dec u) t = if dec u ∈ tdom (primorial D) R K then
      f (dec u) * tmon h (dec u) t else 0
    simp [F, ite_mul]
  · refine Eq.trans ?_ (sum_decode D R (fun d => (f d)^2 / ((tprod d).totient : ℝ)))
    apply sum_congr rfl
    intro u _
    rw [← tprod_decode]
    change (F u)^2 / ((tprod (dec u)).totient : ℝ) = if dec u ∈ tdom (primorial D) R K
      then (f (dec u))^2 / ((tprod (dec u)).totient : ℝ) else 0
    unfold F
    split <;> simp

end FixedCluster

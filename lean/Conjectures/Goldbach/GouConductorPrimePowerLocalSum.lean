import Mathlib

/-!
The local conductor sum telescopes. When p divides h, its j-th summand
(j >= 2) is the difference of the adjacent totient-weighted divisibility
indicators. When p does not divide h, only j = 1 contributes, and it is -1.
The parity hypothesis excludes the singular p = 2, odd h case.
-/

namespace GouLocal
noncomputable section
open Finset

def sigma (p h : ℕ) : ℝ := if p ∣ h then (p:ℝ)/((p:ℝ)-1)
  else (p:ℝ)*((p:ℝ)-2)/((p:ℝ)-1)^2

def coeff (p h j : ℕ) : ℝ := if p^j ∣ h then (Nat.totient (p^j):ℝ)
  else if p^(j-1) ∣ h then -((p:ℝ)^(j-1)) else 0

def primCount (p j : ℕ) : ℝ := if j=1 then (p:ℝ)-2
  else (p:ℝ)^(j-2)*((p:ℝ)-1)^2

def term (p h j : ℕ) : ℝ :=
  primCount p j * (p:ℝ)^j * coeff p h j / ((Nat.totient (p^j):ℝ)^2*sigma p h)

lemma totient_cast {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (Nat.totient (p^(k+1)):ℝ) = (p:ℝ)^k*((p:ℝ)-1) := by
  rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hp.one_le, Nat.cast_one]

lemma no_power {p h j : ℕ} (hph : ¬ p ∣ h) (hj : 0<j) : ¬ p^j ∣ h := by
  intro hd
  apply hph
  exact dvd_trans (by simpa using pow_dvd_pow p (show 1 ≤ j by omega)) hd

lemma step {p h : ℕ} (hp : p.Prime) (hph : p ∣ h) (k : ℕ) :
    term p h (k+2) =
      (if p^(k+2) ∣ h then (Nat.totient (p^(k+2)):ℝ) else 0) -
      (if p^(k+1) ∣ h then (Nat.totient (p^(k+1)):ℝ) else 0) := by
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p:ℝ)-1 ≠ 0 := by
    have hh : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    linarith
  have ht : p^(k+2) ∣ h → p^(k+1) ∣ h := fun hd =>
    dvd_trans (pow_dvd_pow p (by omega)) hd
  by_cases hd : p^(k+2) ∣ h
  · have hd' : p^(k+1) ∣ h := ht hd
    simp only [term, primCount, coeff, sigma, hd, hd', ite_true,
      show k+2≠1 by omega, ite_false, Nat.add_sub_cancel,
      show k+2-1=k+1 by omega, hph]
    simp only [totient_cast hp (k+1), totient_cast hp k]
    simp only [pow_succ]
    field_simp [hp0, hp1]
  · by_cases hd' : p^(k+1) ∣ h
    · simp only [term, primCount, coeff, sigma, hd, ite_false,
        show k+2≠1 by omega, Nat.add_sub_cancel,
        show k+2-1=k+1 by omega, hd', ite_true, hph]
      simp only [totient_cast hp (k+1), totient_cast hp k]
      simp only [pow_succ]
      field_simp [hp0, hp1]
      ring
    · simp [term, primCount, coeff, hd, hd', show k+2-1=k+1 by omega]

lemma positive_sum {p h : ℕ} (hp : p.Prime) (hph : p ∣ h) :
    ∀ a : ℕ, 1≤a → 1+∑ j ∈ Icc 1 a, term p h j =
      if p^a ∣ h then (Nat.totient (p^a):ℝ) else 0 := by
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p:ℝ)-1 ≠ 0 := by
    have hh : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    linarith
  intro a ha
  induction a, ha using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, term, primCount, coeff, sigma,
      pow_one, hph, ite_true, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    field_simp
    ring
  | succ a ha ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1≤a+1)]
    have hs := step hp hph (a-1)
    have he1 : a-1+1=a := by omega
    have he2 : a-1+2=a+1 := by omega
    rw [he1, he2] at hs
    rw [hs]
    linarith

lemma negative_sum {p h a : ℕ} (hp : p.Prime) (ha : 1≤a)
    (hph : ¬ p ∣ h) (hp2 : p≠2) :
    1+∑ j ∈ Icc 1 a, term p h j = 0 := by
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p:ℝ)-1 ≠ 0 := by
    have hh : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    linarith
  have hp2' : (p:ℝ)-2 ≠ 0 := by
    have hh : (2:ℝ)<p := by exact_mod_cast (show 2<p by have := hp.two_le; omega)
    linarith
  have hz : ∀ j ∈ Icc 1 a, j≠1 → term p h j=0 := by
    intro j hj hne
    have hj' := Finset.mem_Icc.mp hj
    simp [term, coeff, no_power hph (by omega : 0<j), no_power hph (by omega : 0<j-1)]
  rw [Finset.sum_eq_single_of_mem 1 (by simp [ha]) (fun j hj hj1 => hz j hj hj1)]
  simp only [term, primCount, coeff, sigma, pow_one, hph, ite_false, ite_true,
    Nat.sub_self, pow_zero, one_dvd, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  field_simp [hp0, hp1, hp2']
  ring
end
end GouLocal


theorem Conjectures.Goldbach.GouConductorPrimePowerLocalSum : (∀ p a h : ℕ, Nat.Prime p → 0<a → 0<h → (p≠2 ∨ Even h) →
      let σ := if p ∣ h then (p:ℝ)/((p:ℝ)-1) else (p:ℝ)*((p:ℝ)-2)/((p:ℝ)-1)^2
      let c := fun j : ℕ => if p^j ∣ h then (Nat.totient (p^j):ℝ)
        else if p^(j-1) ∣ h then -((p:ℝ)^(j-1)) else 0
      let prim := fun j : ℕ => if j=1 then (p:ℝ)-2 else (p:ℝ)^(j-2)*((p:ℝ)-1)^2
      1+(∑ j ∈ Finset.Icc 1 a, prim j * (p:ℝ)^j * c j / ((Nat.totient (p^j):ℝ)^2*σ)) =
        if p^a ∣ h then (Nat.totient (p^a):ℝ) else 0) := by
  classical
  intro p a h hp ha _ htwo
  change 1 + ∑ j ∈ Finset.Icc 1 a, GouLocal.term p h j = _
  by_cases hph : p ∣ h
  · exact GouLocal.positive_sum hp hph a ha
  · have hp2 : p≠2 := by
      rcases htwo with hn | he
      · exact hn
      · intro heq
        subst p
        exact hph (even_iff_two_dvd.mp he)
    rw [ite_eq_right (GouLocal.no_power hph ha)]
    exact GouLocal.negative_sum hp ha hph hp2


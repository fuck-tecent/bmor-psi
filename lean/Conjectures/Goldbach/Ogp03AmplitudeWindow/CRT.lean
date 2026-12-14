import Mathlib
import Conjectures.Goldbach.Anon03Double.Brun

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Double.Brun.
Count the two CRT classes with independent real coefficients.
-/
open Finset
open scoped Classical
open private ADouble.count_class from Conjectures.Goldbach.Anon03Double.Brun
noncomputable section
namespace Ogp.Amp

def ap (a T q b : ℕ) := (Ico a (a+T)).filter (fun n => n % q = b % q)

def loc (d e : ℕ → ℝ) (h n p : ℕ) : ℝ :=
  (if p ∣ n then d p else 0) + (if p ∣ n+h then e p else 0)

def density (d e : ℕ → ℝ) (p : ℕ) := (d p + e p) / (p:ℝ)

def count (a T q b h : ℕ) (d e : ℕ → ℝ) (D : Finset ℕ) : ℝ :=
  ∑ n ∈ ap a T q b, ∏ p ∈ D, loc d e h n p

lemma divide {q p h : ℕ} (hp : 0 < p) (hqp : q.Coprime p)
    (a T b : ℕ) (D : Finset ℕ) (hpD : p ∉ D) (d e : ℕ → ℝ) :
    ∃ r s : ℕ, count a T q b h d e (insert p D) =
      d p * count a T (q*p) r h d e D + e p * count a T (q*p) s h d e D := by
  obtain ⟨r,hrq,hrp⟩ := Nat.chineseRemainder hqp b 0
  obtain ⟨s,hsq,hsp⟩ := Nat.chineseRemainder hqp b (p*h-h)
  have he : p ∣ s+h := by
    rw [← Nat.modEq_zero_iff_dvd]
    refine (hsp.add_right h).trans ?_
    rw [Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp), Nat.modEq_zero_iff_dvd]
    exact dvd_mul_right _ _
  have hr (n : ℕ) : n % (q*p) = r % (q*p) ↔ n % q = b % q ∧ p ∣ n := by
    change n ≡ r [MOD q*p] ↔ n ≡ b [MOD q] ∧ p ∣ n
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hqp, ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁.trans hrq,h₂.trans hrp⟩,
      fun ⟨h₁,h₂⟩ => ⟨h₁.trans hrq.symm,h₂.trans hrp.symm⟩⟩
  have hs (n : ℕ) : n % (q*p) = s % (q*p) ↔ n % q = b % q ∧ p ∣ n+h := by
    change n ≡ s [MOD q*p] ↔ n ≡ b [MOD q] ∧ p ∣ n+h
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hqp, ← Nat.modEq_zero_iff_dvd]
    have hh' := Nat.modEq_zero_iff_dvd.mpr he
    exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁.trans hsq,(h₂.add_right h).trans hh'⟩,
      fun ⟨h₁,h₂⟩ => ⟨h₁.trans hsq.symm,Nat.ModEq.add_right_cancel
        (Nat.ModEq.refl h) (h₂.trans hh'.symm)⟩⟩
  refine ⟨r,s,?_⟩
  have h1 : (ap a T q b).filter (fun n => p ∣ n) = ap a T (q*p) r := by
    ext n
    simp only [ap,mem_filter,hr,and_assoc]
  have h2 : (ap a T q b).filter (fun n => p ∣ n+h) = ap a T (q*p) s := by
    ext n
    simp only [ap,mem_filter,hs,and_assoc]
  unfold count
  rw [← h1,← h2,sum_filter,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [prod_insert hpD]
  simp only [loc,add_mul,ite_mul,mul_ite,zero_mul,mul_zero]

lemma count_hits {q : ℕ} (hq : 0 < q) (a T b h : ℕ) (D : Finset ℕ) (d e : ℕ → ℝ)
    (hD : ∀ p ∈ D, p.Prime ∧ q.Coprime p ∧ 0 ≤ d p ∧ d p ≤ 1 ∧ 0 ≤ e p ∧ e p ≤ 1) :
    |count a T q b h d e D - (T:ℝ)/q * ∏ p ∈ D, density d e p| ≤ 2^D.card := by
  induction D using Finset.induction_on generalizing q b with
  | empty =>
    simp only [count,prod_empty,sum_const,nsmul_eq_mul,mul_one,card_empty,pow_zero]
    exact ADouble.count_class hq a T b
  | @insert p D hp ih =>
    obtain ⟨hpr,hc,hd0,hd1,he0,he1⟩ := hD p (mem_insert_self ..)
    obtain ⟨r,s,he⟩ := divide (h:=h) hpr.pos hc a T b D hp d e
    have hD' : ∀ l ∈ D, l.Prime ∧ (q*p).Coprime l ∧
        0 ≤ d l ∧ d l ≤ 1 ∧ 0 ≤ e l ∧ e l ≤ 1 := by
      intro l hl
      obtain ⟨hl',hql,hh'⟩ := hD l (mem_insert_of_mem hl)
      have hpl : p ≠ l := by rintro rfl; exact hp hl
      exact ⟨hl',hql.mul_left ((Nat.coprime_primes hpr hl').mpr hpl),hh'⟩
    have hr := ih (Nat.mul_pos hq hpr.pos) r hD'
    have hs := ih (Nat.mul_pos hq hpr.pos) s hD'
    rw [he,prod_insert hp,card_insert_of_notMem hp,pow_succ]
    let z := (T:ℝ)/((q*p:ℕ):ℝ)*∏ l ∈ D, density d e l
    have hm : (T:ℝ)/q*(density d e p * ∏ l ∈ D, density d e l) = d p*z + e p*z := by
      unfold z density
      rw [Nat.cast_mul, ← div_div]
      ring
    rw [hm,add_sub_add_comm,← mul_sub,← mul_sub,mul_two]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg hd0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hd1).trans hr
    · rw [abs_mul,abs_of_nonneg he0]
      exact (mul_le_of_le_one_left (abs_nonneg _) he1).trans hs

end Ogp.Amp
end

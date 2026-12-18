import Mathlib

namespace Trunc66

open Finset ArithmeticFunction

noncomputable def sol (K n : ℕ) : ℝ :=
  if _h : 0 < n then
    (if n ≤ K then Real.log n else 0) -
    ∑ d ∈ n.divisors, if _hd : 1 < d then
      (if d ≤ K then sol K (n/d) else 0) else 0
  else 0
termination_by n
decreasing_by exact Nat.div_lt_self _h _hd

variable {K : ℕ} (hk : 1 ≤ K)

def Rec (K : ℕ) (c : ℕ → ℝ) : Prop :=
  c 0 = 0 ∧ ∀ n : ℕ, 1 ≤ n →
    (∑ d ∈ n.divisors.filter (fun d => d ≤ K), c (n/d)) =
      if n ≤ K then Real.log n else 0

lemma one {n : ℕ} (hn : 1 ≤ n) : 1 ∈ n.divisors :=
  Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩

lemma gt {n d : ℕ} (hd : d ∈ n.divisors.erase 1) :
    1 < d ∧ d ∣ n ∧ d ≤ n := by
  obtain ⟨h1,h2⟩ := mem_erase.mp hd
  obtain ⟨dv,h0⟩ := Nat.mem_divisors.mp h2
  have hd0 : d ≠ 0 := by intro h;simp [h,h0] at dv
  exact ⟨by omega,dv,Nat.le_of_dvd (by omega) dv⟩

include hk

lemma recurrence : Rec K (sol K) := by
  constructor
  · rw [sol];simp
  intro n hn
  rw [sum_filter,← sum_erase_add _ _ (one hn),ite_eq_left hk,Nat.div_one]
  conv_lhs => rhs;rw [sol,dite_eq_left (show 0 < n by omega)]
  rw [← sum_erase_add n.divisors _ (one hn),dite_eq_right (lt_irrefl 1),add_zero]
  have he : (∑ d ∈ n.divisors.erase 1, if _hd : 1 < d then
      (if d ≤ K then sol K (n/d) else 0) else 0) =
      (∑ d ∈ n.divisors.erase 1, if d ≤ K then sol K (n/d) else 0) := by
    exact sum_congr rfl (fun _ hd => dite_eq_left (gt hd).1)
  rw [he]
  ring

lemma uniq {c : ℕ → ℝ} (hc : Rec K c) : c = sol K := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hs := recurrence hk
    by_cases hz : n = 0
    · rw [hz,hc.1,hs.1]
    have hn : 1 ≤ n := by omega
    have e := (hc.2 n hn).trans (hs.2 n hn).symm
    simp only [sum_filter,← sum_erase_add n.divisors _ (one hn),hk,ite_true,Nat.div_one] at e
    have hh : (∑ d ∈ n.divisors.erase 1, if d ≤ K then c (n/d) else 0) =
        (∑ d ∈ n.divisors.erase 1, if d ≤ K then sol K (n/d) else 0) := by
      apply sum_congr rfl
      intro d hd
      rw [ih _ (Nat.div_lt_self hn (gt hd).1)]
    rw [hh] at e
    exact add_left_cancel e

lemma initial {c : ℕ → ℝ} (hc : Rec K c) (n : ℕ) (hn : 1 ≤ n) (hb : n ≤ 2*K) :
    c n = vonMangoldt n - (if n ≤ K then 0 else Real.log n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he : (∑ d ∈ n.divisors.erase 1, if d ≤ K then c (n/d) else 0) =
        (∑ d ∈ n.divisors.erase 1, vonMangoldt (n/d)) := by
      apply sum_congr rfl
      intro d hd
      obtain ⟨hd',dv,le⟩ := gt hd
      have hn' : 0 < n/d := Nat.div_pos le (by omega)
      have hl : n/d ≤ K := by
        have hl : n/d ≤ n/2 := Nat.div_le_div_left (show 2 ≤ d by omega) (show 0 < 2 by decide)
        omega
      split
      · rw [ih _ (Nat.div_lt_self hn hd') hn' (by omega),ite_eq_left hl,sub_zero]
      · have hh : n/d < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        rw [show n/d = 1 by omega, vonMangoldt_apply_one]
    have h₁ := hc.2 n hn
    have h₂ := (Nat.sum_div_divisors n vonMangoldt).trans vonMangoldt_sum
    rw [sum_filter,← sum_erase_add _ _ (one hn), ite_eq_left hk, Nat.div_one,he] at h₁
    rw [← sum_erase_add _ _ (one hn),Nat.div_one] at h₂
    split_ifs at h₁ ⊢ <;> linarith

end Trunc66

open Trunc66 in
theorem Conjectures.TriangleLogSaving.Am66 : (open MeasureTheory in
open scoped Classical in
∀ K : ℕ, 1 ≤ K →
 let recEq := fun (c : ℕ → ℝ) => c 0 = 0 ∧ ∀ n : ℕ, 1 ≤ n →
   (∑ d ∈ n.divisors.filter (fun d => d ≤ K), c (n/d)) =
    if n ≤ K then Real.log n else 0
 (∃! c, recEq c) ∧ ∀ c, recEq c → ∀ n : ℕ, 1 ≤ n → n ≤ 2*K →
 c n = ArithmeticFunction.vonMangoldt n - (if n ≤ K then 0 else Real.log n)) := by
  intro K hk recEq
  exact ⟨⟨sol K, recurrence hk,fun _ h => uniq hk h⟩,fun _ h => initial hk h⟩

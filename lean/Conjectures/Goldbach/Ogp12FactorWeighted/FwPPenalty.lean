import Conjectures.Goldbach.Ogp12FactorWeighted.FwPLine

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

def penalty (s t : ℕ) (c : ℤ) : ℝ :=
  if s.Coprime t ∧ c.natAbs.Coprime s ∧ c.natAbs.Coprime t then 0
  else (c.natAbs.gcd (s.gcd t) : ℝ)

def excess (s : ℕ) (k l : ℤ) : ℝ :=
  ∑ d ∈ s.divisors, if l ≠ k ∧ d ∣ (l-k).natAbs then (d:ℝ) else 0

lemma excess_nonneg (s : ℕ) (k l : ℤ) : 0 ≤ excess s k l :=
  sum_nonneg fun _ _ => by split <;> positivity

lemma excess_ge {k l : ℤ} (hl : l ≠ k) {s d : ℕ} (hs : 1 ≤ s)
    (hd : d ∣ s) (hc : d ∣ (l-k).natAbs) : (d:ℝ) ≤ excess s k l := by
  unfold excess
  have hm := Nat.mem_divisors.mpr ⟨hd, Nat.ne_of_gt hs⟩
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun d : ℕ =>
    if l ≠ k ∧ d ∣ (l-k).natAbs then (d:ℝ) else 0) (fun _ _ => by split <;> positivity) hm)
  simp [hl,hc]

lemma Rough.lower {P : ℝ} {s d : ℕ} (hr : Rough P s) (hd : d ∣ s) (hn : d ≠ 1)
    (hs : 1 ≤ s) : P ≤ (d:ℝ) := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
  exact (hr p hp (hpd.trans hd)).2.trans (Nat.cast_le.mpr
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd hs) hpd))

lemma excess_big {P : ℝ} {k l : ℤ} (hl : l ≠ k) {s : ℕ} (hs : 1 ≤ s)
    (hr : Rough P s) (hb : ¬ (l-k).natAbs.Coprime s) : P ≤ excess s k l := by
  exact (hr.lower (Nat.gcd_dvd_right _ _) hb hs).trans
    (excess_ge hl hs (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))

lemma penalty_bound {P : ℝ} (hP : 0 < P) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hrs : Rough P s) (hrt : Rough P t) (k l : ℤ) :
    penalty s t (l-k) ≤ (if l=k then (s.gcd t:ℝ) else 0) +
        ((s.gcd t:ℝ)/P) * (excess s k l + excess t k l) := by
  have hn := excess_nonneg s k l
  have hm := excess_nonneg t k l
  by_cases hl : l=k
  · subst l
    rw [if_pos rfl, penalty, sub_self, Int.natAbs_zero, Nat.gcd_zero_left]
    split
    · positivity
    · exact le_add_of_nonneg_right (by positivity)
  rw [if_neg hl,zero_add,penalty]
  split
  · positivity
  next hbad =>
    by_cases hd : s.Coprime t
    · rw [hd.gcd_eq_one,Nat.gcd_one_right,Nat.cast_one,one_div,inv_mul_eq_div]
      apply (one_le_div hP).mpr
      by_cases hs' : (l-k).natAbs.Coprime s
      · exact le_add_of_nonneg_of_le hn (excess_big hl ht hrt (fun he => hbad ⟨hd,hs',he⟩))
      · exact le_add_of_le_of_nonneg (excess_big hl hs hrs hs') hm
    · have h₁ : 1 ≤ (s.gcd t:ℝ)/P :=
        (one_le_div hP).mpr (hrs.lower (Nat.gcd_dvd_left _ _) hd hs)
      have h₂ := excess_ge hl hs ((Nat.gcd_dvd_right (l-k).natAbs (s.gcd t)).trans
        (Nat.gcd_dvd_left s t)) (Nat.gcd_dvd_left _ _)
      exact (le_add_of_le_of_nonneg h₂ hm).trans
        (le_mul_of_one_le_left (add_nonneg hn hm) h₁)

lemma excess_weight {I : Finset ℤ} {H K G : ℝ} (hH : 0 ≤ H) (hK : 0 < K)
    (p : ℤ → ℂ) (hp : ∀ k ∈ I, ‖p k‖ ≤ 1/K)
    (hh : ∀ k ∈ I, |(k:ℝ)| ≤ H) {k : ℤ} (hk : k ∈ I)
    {s : ℕ} (hg : T s ≤ G) :
    (∑ l ∈ I, ‖p l‖ * excess s k l) ≤ 4 * (H/K) * G := by
  simp only [excess,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ s.divisors, 4 * (H/K) := by
      refine sum_le_sum fun d hd => ?_
      have hd' := Nat.pos_of_mem_divisors hd
      have hd'' : (0:ℝ) < d := Nat.cast_pos.mpr hd'
      rw [← sum_filter,← sum_mul]
      exact (mul_le_mul_of_nonneg_right (weight_multiples hH hK p hp hh hk hd')
        hd''.le).trans_eq (div_mul_cancel₀ _ hd''.ne')
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left hg (by positivity)

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

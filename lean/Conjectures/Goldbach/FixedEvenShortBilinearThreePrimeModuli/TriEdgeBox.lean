import Mathlib
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriTileDefs

/- TriCountMod -/
section

/-! Count solutions of a linear congruence on a set of bounded diameter. -/
namespace Tri
open Finset

theorem count_dist {q a n : ℕ} {S : Finset ℕ} {R : ℝ} (hq : 0 < q)
    (h : q.Coprime a) (hR : 0 ≤ R)
    (hs : ∀ i ∈ S, ∀ j ∈ S, (i:ℝ) - j ≤ R) :
    ((S.filter (fun m => Nat.ModEq q (m*n) a)).card : ℝ) ≤ R / q + 1 := by
  let A := S.filter fun m => Nat.ModEq q (m*n) a
  change (A.card:ℝ) ≤ _
  obtain hA | hA := A.eq_empty_or_nonempty
  · rw [hA,card_empty,Nat.cast_zero]
    positivity
  let b := A.min' hA
  have hb : b ∈ A := A.min'_mem hA
  obtain ⟨hbS,hbq⟩ := mem_filter.mp hb
  have hbn : (b*n).Coprime q := hbq.gcd_eq.trans h.symm
  have hn := (Nat.coprime_mul_iff_left.mp hbn).2.symm
  let f : ℕ → ℕ := fun i => (i-b)/q
  have heq : ∀ i ∈ A, f i * q = i-b := by
    intro i hi
    have he : Nat.ModEq q b i :=
      Nat.ModEq.cancel_right_of_coprime hn (hbq.trans (mem_filter.mp hi).2.symm)
    exact Nat.div_mul_cancel he.dvd'
  have hc : A.card ≤ (range (⌊R/q⌋₊ + 1)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      apply (le_div_iff₀ (by exact_mod_cast hq : (0:ℝ) < q)).mpr
      have hbi : b ≤ i := A.min'_le i hi
      rw [← Nat.cast_mul, heq i hi,Nat.cast_sub hbi]
      exact hs i (mem_filter.mp hi).1 b hbS
    · intro i hi j hj hij
      have hbi : b ≤ i := A.min'_le i hi
      have hbj : b ≤ j := A.min'_le j hj
      have he : i-b = j-b := by rw [← heq i hi, ← heq j hj, hij]
      omega
  rw [card_range] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (by positivity)) _

theorem count_mod {q a n u v : ℕ} (hq : 0 < q) (h : q.Coprime a) (huv : u ≤ v) :
    (((Icc u v).filter (fun m => Nat.ModEq q (m*n) a)).card : ℝ) ≤ ((v:ℝ) - u) / q + 1 := by
  refine count_dist hq h (sub_nonneg.mpr (Nat.cast_le.mpr huv)) ?_
  exact fun i hi j hj => sub_le_sub (Nat.cast_le.mpr (mem_Icc.mp hi).2)
    (Nat.cast_le.mpr (mem_Icc.mp hj).1)

end Tri

end

/- TriEdgeBox -/
section

/-! Estimate the progression discrepancy on a set of bounded horizontal
diameter whose vertical sections also have bounded diameter. -/

open Finset
namespace Tri.EdgeBox
noncomputable section
open scoped Classical

private theorem card_le {S : Finset ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ i ∈ S, ∀ j ∈ S, (i:ℝ) - j ≤ R) : (S.card:ℝ) ≤ R + 1 := by
  have h := count_dist (q := 1) (a := 0) (n := 0) (by decide) (by decide) hR hs
  simpa [Nat.ModEq.refl] using h

private theorem delta_le (x q n m : ℕ) :
    ‖delta x q n m‖ ≤ (if Nat.ModEq q (m*n) (2*x) then (1:ℝ) else 0) +
      1 / (q.totient:ℝ) := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · unfold hit
    split <;> simp
  · split
    · rw [norm_div, norm_one, Complex.norm_natCast]
    · rw [norm_zero]
      positivity

private theorem row_le {x Q q n : ℕ} {S : Finset ℕ} {T : ℝ} (hQ : 0 < Q)
    (hq : Q ≤ q) (hc : q.Coprime (2*x)) (hL : 1 ≤ L x)
    (ht : (q:ℝ) ≤ (q.totient:ℝ) * L x) (hT : (Q:ℝ) ≤ T)
    (hs : ∀ i ∈ S, ∀ j ∈ S, (i:ℝ) - j ≤ T) :
    ∑ m ∈ S, ‖delta x q n m‖ ≤ 4*L x*T/Q := by
  have hq' := hQ.trans_le hq
  have hQ' : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have hp : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have hp' : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq')
  have hT' := hp.trans_le hT
  have h1 : T / q + 1 ≤ T/Q + T/Q := add_le_add
      (div_le_div_of_nonneg_left hT'.le hp (Nat.cast_le.mpr hq))
      ((one_le_div hp).mpr hT)
  have h2 : 1 / (q.totient:ℝ) ≤ L x / Q := by
    rw [div_le_div_iff₀ hp' hp, one_mul, mul_comm (L x)]
    exact (Nat.cast_le.mpr hq).trans ht
  have h3 : (S.card:ℝ) ≤ 2*T :=
    (card_le hT'.le hs).trans (by linarith only [hQ',hT])
  refine (sum_le_sum (fun m _ => delta_le x q n m)).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one]
  refine (add_le_add ((count_dist hq' hc hT'.le hs).trans h1)
    (mul_le_mul h3 h2 (by positivity) (by positivity))).trans ?_
  have hh : T/Q ≤ L x * (T/Q) := le_mul_of_one_le_left (by positivity) hL
  exact (add_le_add (add_le_add hh hh) le_rfl).trans_eq (by ring)

def cost (x q : ℕ) (P : ℕ → ℕ → Prop) : ℝ :=
  ∑ n ∈ Icc 1 (2*x), ∑ m ∈ Icc 1 (2*x),
    if P n m then ‖delta x q n m‖ else 0

theorem mono {x q : ℕ} {P P' : ℕ → ℕ → Prop} (h : ∀ n m, P n m → P' n m) :
    cost x q P ≤ cost x q P' := by
  refine sum_le_sum fun n _ => sum_le_sum fun m _ => ?_
  by_cases hP : P n m
  · simp only [ite_eq_left hP, ite_eq_left (h n m hP), le_refl]
  · rw [ite_eq_right hP]
    split <;> simp

theorem union_le (x q : ℕ) (P P' : ℕ → ℕ → Prop) :
    cost x q (fun n m => P n m ∨ P' n m) ≤ cost x q P + cost x q P' := by
  unfold cost
  rw [← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  by_cases hp : P n m <;> by_cases hp' : P' n m <;> simp [hp, hp']

theorem cost_le {x Q q : ℕ} {R T : ℝ} (hQ : 0 < Q)
    (hq : Q ≤ q) (hc : q.Coprime (2*x)) (hL : 1 ≤ L x)
    (ht : (q:ℝ) ≤ (q.totient:ℝ) * L x) (hR : 1 ≤ R) (hT : (Q:ℝ) ≤ T)
    (P : ℕ → ℕ → Prop)
    (h₁ : ∀ n m n' m' : ℕ, P n m → P n' m' → (n:ℝ) - n' ≤ R)
    (h₂ : ∀ n m m' : ℕ, P n m → P n m' → (m:ℝ) - m' ≤ T) :
    cost x q P ≤ 8*L x*R*T/Q := by
  let S := (Icc 1 (2*x)).filter fun n => ∃ m, P n m
  have hS : (S.card:ℝ) ≤ 2*R := by
    refine (card_le (zero_le_one.trans hR) ?_).trans (by linarith only [hR])
    intro n hn n' hn'
    obtain ⟨m,hm⟩ := (mem_filter.mp hn).2
    obtain ⟨m',hm'⟩ := (mem_filter.mp hn').2
    exact h₁ n m n' m' hm hm'
  have hT' := (Nat.cast_pos.mpr hQ : (0:ℝ) < Q).trans_le hT
  have hL' := zero_lt_one.trans_le hL
  calc
    _ ≤ ∑ _n ∈ S, 4*L x*T/Q := by
      unfold cost S
      rw [sum_filter]
      refine sum_le_sum fun n _ => ?_
      by_cases hn : ∃ m, P n m
      · rw [ite_eq_left hn, ← sum_filter]
        exact row_le hQ hq hc hL ht hT fun m hm m' hm' =>
          h₂ n m m' (mem_filter.mp hm).2 (mem_filter.mp hm').2
      · rw [ite_eq_right hn]
        exact (sum_eq_zero fun m _ => ite_eq_right (fun h => hn ⟨m,h⟩)).le
    _ = (S.card:ℝ) * (4*L x*T/Q) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2*R * (4*L x*T/Q) := mul_le_mul_of_nonneg_right hS (by positivity)
    _ = _ := by ring

end
end Tri.EdgeBox

end

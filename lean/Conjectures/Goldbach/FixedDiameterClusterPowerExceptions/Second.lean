import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Extract
import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Basic

/-!
# Lower bound for the second sieve

On the support of the weights, each selected shift is already prime. Therefore
each nonzero term of the score gives a different hit in the original set
of slots. Compare the sum of these scores with the mass on the successful pairs.
-/

namespace FixedCluster

open Finset

private theorem log_upper {X a : ℕ} (hX : 2 ≤ X) (ha : a.Prime) (hb : a ≤ 2*X) :
    Real.log a ≤ 2 * Real.log X := by
  have hc : a ≤ X ^ 2 := hb.trans (by rw [sq]; exact Nat.mul_le_mul_right X hX)
  have he := Real.log_le_log (show 0 < (a : ℝ) by exact_mod_cast ha.pos)
    (show (a : ℝ) ≤ (X:ℝ)^2 by exact_mod_cast hc)
  rw [Real.log_pow, Nat.cast_ofNat] at he
  exact he

private theorem score_le {X m k K U N n : ℕ} {v : ℝ} {ι : Fin k ↪ Fin K}
    (hX : 2 ≤ X) (hN : N ≤ 2*X) (hv : 0 ≤ v)
    (hp : v ≠ 0 → ∀ i : Fin k, (n + U*(ι i).val).Prime) :
    (∑ i : Fin k, v * PrimeMid.w (N-n-U*(ι i).val)) ≤
      (2 * Real.log X * m) * v +
      (2 * Real.log X * k) * (if m ≤ (pairHits K U N n).card then v else 0) := by
  by_cases hv' : v = 0
  · simp [hv']
  let s := univ.filter fun i : Fin k => (N-n-U*(ι i).val).Prime
  have hcard : s.card ≤ (pairHits K U N n).card := by
    apply card_le_card_of_injOn (fun i => (ι i).val)
    · intro i hi
      refine mem_pairHits.mpr ⟨(ι i).isLt,?_,hp hv' i⟩
      rw [← Nat.sub_sub]
      exact (mem_filter.mp hi).2
    · intro i _ j _ he
      exact ι.injective (Fin.ext he)
  have hcard' : s.card ≤ k := by simpa using card_le_univ s
  have hL := Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast (show 1 ≤ X by omega))
  calc
    _ = ∑ i ∈ s, v * Real.log (N-n-U*(ι i).val : ℕ) := by
      simp only [s, sum_filter, PrimeMid.w, mul_ite, mul_zero]
    _ ≤ ∑ _i ∈ s, v * (2 * Real.log X) := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (log_upper hX (mem_filter.mp hi).2 (by omega)) hv
    _ = 2 * Real.log X * s.card * v := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
      by_cases h : m ≤ (pairHits K U N n).card
      · rw [ite_eq_left h]
        exact le_add_of_nonneg_of_le (by positivity) (by gcongr)
      · rw [ite_eq_right h, mul_zero, add_zero]
        have : s.card ≤ m := hcard.trans (le_of_not_ge h)
        gcongr

private theorem avg_lower {E S : Finset ℕ} {k : ℕ} {T : ℝ} {f : ℕ → ℕ → Fin k → ℝ}
    (hk : 1 ≤ k) (hf : ∀ i : Fin k, T ≤ (k:ℝ) * ∑ N ∈ E, ∑ n ∈ S, f N n i) :
    T ≤ ∑ N ∈ E, ∑ n ∈ S, ∑ i : Fin k, f N n i := by
  have h := sum_le_sum (s := univ) (fun i _ => hf i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at h
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine (le_of_mul_le_mul_left h hk').trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem mass_lower {a m k t b g : ℝ} (ha : 0 < a) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hb : b ≤ 2*t) (hl : 10*m*a*t ≤ 2*a*m*b + 2*a*k*g) :
    t ≤ k*g := by
  have h₁ : m * t ≥ t := le_mul_of_one_le_left ht hm
  have h₂ := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*a*m by
    have : 0 ≤ m := zero_le_one.trans hm
    positivity)
  apply le_of_mul_le_mul_left _ ha
  linarith [mul_le_mul_of_nonneg_left h₁ ha.le, mul_nonneg ha.le ht]
theorem second_select {E S : Finset ℕ} {X m k K U : ℕ} {T : ℝ}
    {ι : Fin k ↪ Fin K} {ν : ℕ → ℕ → ℝ}
    (hX : 2 ≤ X) (hm : 1 ≤ m) (hk : 1 ≤ k) (hE : E ⊆ Icc X (2*X))
    (hν : ∀ N ∈ E, ∀ n ∈ S, 0 ≤ ν N n)
    (hp : ∀ N ∈ E, ∀ n ∈ S, ν N n ≠ 0 → ∀ i : Fin k, (n + U*(ι i).val).Prime)
    (hT : 0 ≤ T) (ht : ∑ N ∈ E, ∑ n ∈ S, ν N n ≤ 2*T)
    (hw : ∀ i : Fin k, 10*(m:ℝ)*Real.log X*T ≤
      (k:ℝ) * ∑ N ∈ E, ∑ n ∈ S, ν N n * PrimeMid.w (N-n-U*(ι i).val)) :
    T ≤ (k:ℝ) * ∑ N ∈ E, ∑ n ∈ S.filter (fun n => m ≤ (pairHits K U N n).card), ν N n := by
  have hL := Real.log_pos (show 1 < (X:ℝ) by exact_mod_cast hX)
  refine mass_lower (m := (m:ℝ)) hL (by exact_mod_cast hm) hT ht ?_
  refine le_trans (avg_lower (f := fun N n i => ν N n * PrimeMid.w (N-n-U*(ι i).val))
    hk hw) ?_
  simp only [sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro N hN
  apply sum_le_sum
  intro n hn
  exact score_le hX (mem_Icc.mp (hE hN)).2 (hν N hN n hn) (hp N hN n hn)

end FixedCluster

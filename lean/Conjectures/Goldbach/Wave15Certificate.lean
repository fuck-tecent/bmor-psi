import Mathlib

open Finset

namespace Conjectures.Goldbach.Wave15Certificate_aux

-- Orthogonality argument adapted from Conjectures.Goldbach.DiscreteParseval.
theorem energy {m : ℕ} {w : ℂ} (hm : m ≠ 0) (hw : IsPrimitiveRoot w m)
    (s : Finset ℕ) (hs : s ⊆ range m) :
    (∑ k ∈ range m, ‖∑ i ∈ s, w^(i*k)‖^2) = (m : ℝ) * s.card := by
  have hu := hw.norm'_eq_one hm
  have hn : w ≠ 0 := by intro h; simp [h] at hu
  have orth (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) :
      (∑ k ∈ range m, w^(i*k) * (starRingEnd ℂ) (w^(j*k))) =
        if i = j then (m : ℂ) else 0 := by
    have term (k : ℕ) : w^(i*k) * (starRingEnd ℂ) (w^(j*k)) = (w^i / w^j)^k := by
      rw [← Complex.inv_eq_conj (show ‖w^(j*k)‖ = 1 by simp [norm_pow, hu]),
          div_pow, div_eq_mul_inv, pow_mul, pow_mul]
    simp_rw [term]
    by_cases hij : i = j
    · subst j
      simp [div_self (pow_ne_zero i hn)]
    · have ne : w^i / w^j ≠ 1 := fun h => hij (hw.pow_inj (mem_range.mp (hs hi))
        (mem_range.mp (hs hj)) ((div_eq_one_iff_eq (pow_ne_zero _ hn)).mp h))
      have hp (a : ℕ) : (w^a)^m = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow]
      rw [ite_eq_right hij, geom_sum_eq ne, div_pow, hp, hp]
      simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
  rw [sum_comm, mul_comm (m : ℂ), ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm, sum_congr rfl (orth i · hi ·)]
  simp [hi]

theorem vanish {m : ℕ} {w : ℂ} (hw : IsPrimitiveRoot w m)
    (s : Finset ℕ) (hs : s ⊆ range m)
    (hn : ∀ i ∈ s, ∀ j ∈ s, 1+i+j ≠ m) :
    (∑ k ∈ range m, w^k * (∑ i ∈ s, w^(i*k))^2) = 0 := by
  simp_rw [pow_two, sum_mul_sum, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  have hlt : 1+i+j < 2*m := by
    have := mem_range.mp (hs hi)
    have := mem_range.mp (hs hj)
    omega
  have ne : w^(1+i+j) ≠ 1 := by
    intro h
    exact hn i hi j hj (Nat.eq_of_dvd_of_lt_two_mul (by omega)
      ((hw.pow_eq_one_iff_dvd _).mp h) hlt)
  have term (k : ℕ) : w^k * (w^(i*k) * w^(j*k)) = (w^(1+i+j))^k := by
    rw [← pow_add, ← pow_add, ← pow_mul]
    congr 1
    ring
  simp_rw [term]
  rw [geom_sum_eq ne, ← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow,
    sub_self, zero_div]

theorem stability {m : ℕ} {w : ℂ} (hm : 0 < m) (hu : ‖w‖ = 1)
    (F G : ℕ → ℂ) (c e : ℝ) (he : 0 ≤ e)
    (hf : (∑ k ∈ range m, ‖F k‖^2) = (m : ℝ)*c)
    (hd : (∑ k ∈ range m, ‖G k-F k‖^2) ≤ (m : ℝ)*e^2)
    (hz : (∑ k ∈ range m, w^k * (F k)^2) = 0) :
    ((∑ k ∈ range m, w^k * (G k)^2)/(m : ℂ)).re ≤ 2*Real.sqrt c*e+e^2 := by
  let D := fun k => G k - F k
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have cross : (∑ k ∈ range m, ‖F k‖ * ‖D k‖) ≤ (m : ℝ) * Real.sqrt c * e := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ (fun k => ‖F k‖) (fun k => ‖D k‖)).trans ?_
    rw [hf]
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul hm'.le, Real.sqrt_mul hm'.le, Real.sqrt_sq he]
    calc
      _ = Real.sqrt (m : ℝ) ^ 2 * Real.sqrt c * e := by ring
      _ = _ := by rw [Real.sq_sqrt hm'.le]
  have point (k : ℕ) : ‖w^k * G k^2 - w^k * F k^2‖ ≤
      2 * (‖F k‖ * ‖D k‖) + ‖D k‖^2 := by
    rw [← mul_sub, norm_mul, norm_pow, hu, one_pow, one_mul,
      show G k ^ 2 - F k ^ 2 = 2 * (F k * D k) + D k ^ 2 by dsimp [D]; ring]
    exact (norm_add_le _ _).trans (by simp [norm_pow])
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hm']
  rw [← sub_zero (∑ k ∈ range m, w^k * (G k)^2), ← hz, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun k _ => point k)).trans ?_)
  rw [sum_add_distrib, ← mul_sum]
  change (∑ k ∈ range m, ‖D k‖^2) ≤ _ at hd
  linarith only [cross, hd]

end Conjectures.Goldbach.Wave15Certificate_aux

open Conjectures.Goldbach.Wave15Certificate_aux

theorem Conjectures.Goldbach.Wave15Certificate : (by
  classical
  exact
    ∀ (m : ℕ) (w : ℂ), 3 ≤ m → IsPrimitiveRoot w m →
    let I := Finset.range m
    let P := fun j : ℕ => Nat.Prime (2*j+1)
    let F := fun k : ℕ => ∑ j ∈ I, if P j then w^(j*k) else 0
    let R := (I.filter (fun j => P j ∧ P (m-1-j))).card
    let A := fun G : ℕ → ℂ => (∑ k ∈ I, w^k * (G k)^2)/(m : ℂ)
    ∀ (G : ℕ → ℂ) (e : ℝ), 0 ≤ e →
     (∑ k ∈ I, ‖G k-F k‖^2) ≤ (m : ℝ)*e^2 →
     2*Real.sqrt ((I.filter P).card : ℝ)*e+e^2 < (A G).re →
     ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*m) := by
  classical
  intro m w hm hw I P F R A G e he hd hgt
  let s := I.filter P
  have hs : s ⊆ range m := filter_subset _ _
  have hf (k : ℕ) : F k = ∑ i ∈ s, w^(i*k) := by
    dsimp only [F, s]
    rw [sum_filter]
  have hm' : 0 < m := by omega
  by_contra hno
  have hn : ∀ i ∈ s, ∀ j ∈ s, 1+i+j ≠ m := by
    intro i hi j hj hij
    exact hno ⟨2*i+1, 2*j+1, (mem_filter.mp hi).2, (mem_filter.mp hj).2, by omega⟩
  apply (not_le_of_gt hgt)
  refine stability hm' (hw.norm'_eq_one hm'.ne') F G (s.card : ℝ) e he ?_ hd ?_
  · simp_rw [hf]
    exact energy hm'.ne' hw s hs
  · simp_rw [hf]
    exact vanish hw s hs hn

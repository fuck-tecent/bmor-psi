import Mathlib.Tactic
import Mathlib.Algebra.QuadraticAlgebra.Basic

namespace F511Golden

abbrev R := QuadraticAlgebra ℤ 1 1

theorem norm_zero {x : R} (h : x.norm = 0) : x = 0 := by
  rw [QuadraticAlgebra.norm_def] at h
  by_cases hi : x.im = 0
  · rw [hi] at h
    have hr : x.re = 0 := by nlinarith
    exact QuadraticAlgebra.ext hr hi
  have hir : (x.im : ℚ) ≠ 0 := by exact_mod_cast hi
  have hr : (x.re : ℚ)*x.re + 1*x.re*x.im - 1*x.im*x.im = 0 := by exact_mod_cast h
  exfalso
  apply (show ¬ IsSquare (5:ℚ) by norm_num)
  refine ⟨(2*(x.re:ℚ)+x.im)/x.im, ?_⟩
  field_simp
  linear_combination -4 * hr

instance domain : IsDomain R := by
  have : NoZeroDivisors R := by
    constructor
    intro a b h
    have hab : a.norm*b.norm = 0 := by rw [← map_mul, h, QuadraticAlgebra.norm_zero]
    exact (mul_eq_zero.mp hab).imp norm_zero norm_zero
  exact NoZeroDivisors.to_isDomain R

private theorem rounded (a n : ℤ) (hn : n ≠ 0) :
    ∃ q : ℤ, -(n.natAbs : ℤ) ≤ 2*(a-n*q) ∧ 2*(a-n*q) ≤ n.natAbs := by
  have hp := Int.natAbs_pos.mpr hn
  have hl := Int.le_bmod (x:=a) hp
  have hu := Int.bmod_le (x:=a) hp
  have hr := Int.bmod_add_bdiv a n.natAbs
  have hh : -(n.natAbs : ℤ) ≤ 2*(a-(n.natAbs:ℤ)*a.bdiv n.natAbs) ∧
      2*(a-(n.natAbs:ℤ)*a.bdiv n.natAbs) ≤ n.natAbs := by omega
  rcases (Int.natAbs_eq_iff.mp (rfl : n.natAbs = n.natAbs)) with e|e
  · refine ⟨a.bdiv n.natAbs, ?_⟩
    rwa [← show n*(a.bdiv n.natAbs) = n.natAbs*(a.bdiv n.natAbs) by nth_rw 1 [e]] at hh
  · refine ⟨-a.bdiv n.natAbs, ?_⟩
    rw [show n*(-a.bdiv n.natAbs) = n.natAbs*(a.bdiv n.natAbs) by
      rw [mul_neg, ← neg_mul, neg_eq_iff_eq_neg.mpr e]]
    exact hh

private theorem bound {x y m : ℤ} (hm : 0 < m)
    (hx : -m ≤ 2*x ∧ 2*x ≤ m) (hy : -m ≤ 2*y ∧ 2*y ≤ m) :
    |x*x+1*x*y-1*y*y| < m*m := by
  have h1 : 4*x^2 ≤ m^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]
  have h2 : 4*y^2 ≤ m^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)]
  have h3 := mul_pos hm hm
  rw [abs_lt]
  constructor
  · nlinarith only [h2,h3,sq_nonneg (x+y),sq_nonneg x]
  · nlinarith only [h1,h3,sq_nonneg (x-y),sq_nonneg y]

theorem euclidean (x d : R) (hd : d ≠ 0) :
    ∃ q : R, (x-d*q).norm.natAbs < d.norm.natAbs := by
  have hn : d.norm ≠ 0 := fun h => hd (norm_zero h)
  have hp : 0 < (d.norm.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hn
  obtain ⟨a,ha⟩ := rounded (x*star d).re d.norm hn
  obtain ⟨b,hb⟩ := rounded (x*star d).im d.norm hn
  let q : R := ⟨a,b⟩
  have eq : (x-d*q)*star d = x*star d - algebraMap ℤ R d.norm*q := by
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    ring
  have h : |((x-d*q)*star d).norm| < (d.norm.natAbs:ℤ) * d.norm.natAbs := by
    rw [eq, QuadraticAlgebra.norm_def]
    apply bound hp
    · simpa [q] using ha
    · simpa [q] using hb
  rw [map_mul, QuadraticAlgebra.norm_star, Int.abs_eq_natAbs, Int.natAbs_mul] at h
  refine ⟨q, Nat.lt_of_mul_lt_mul_right (a:=d.norm.natAbs) ?_⟩
  exact_mod_cast h

theorem bezout (x y : R) :
    ∃ d : R, d ∣ x ∧ d ∣ y ∧ ∃ m n : R, d = m*x+n*y := by
  classical
  by_cases hxy : x = 0 ∧ y = 0
  · exact ⟨0, by rw [hxy.1], by rw [hxy.2], 0, 0, by simp⟩
  let P : ℕ → Prop := fun k => ∃ d : R, d ≠ 0 ∧ d.norm.natAbs = k ∧
    ∃ m n : R, d = m*x+n*y
  have hp : ∃ k, P k := by
    by_cases hx : x = 0
    · exact ⟨_,y,fun h => hxy ⟨hx,h⟩,rfl,0,1,by simp⟩
    · exact ⟨_,x,hx,rfl,1,0,by simp⟩
  obtain ⟨d,hd,hdn,m,n,he⟩ := Nat.find_spec hp
  have all (a b : R) : d ∣ a*x+b*y := by
    obtain ⟨q,hq⟩ := euclidean (a*x+b*y) d hd
    have hz : a*x+b*y-d*q = 0 := by
      by_contra hn
      apply not_le_of_gt hq
      rw [hdn]
      apply Nat.find_min' hp
      exact ⟨_,hn,rfl,a-m*q,b-n*q,by rw [he]; ring⟩
    exact ⟨q,sub_eq_zero.mp hz⟩
  exact ⟨d, by simpa using all 1 0, by simpa using all 0 1, m,n,he⟩

end F511Golden

import Conjectures.Goldbach.FctCube15.GoldenBase
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.RingTheory.PrincipalIdealDomain

namespace FctCube15.Golden
open QuadraticAlgebra

theorem domain : IsDomain R := by
  apply QuadraticAlgebra.Int.isDomain_iff.mpr
  change ¬ IsSquare (5:ℤ)
  rintro ⟨a,h⟩
  have h1 : a < 3 := by nlinarith
  have h2 : -3 < a := by nlinarith
  interval_cases a <;> contradiction

theorem norm_ne {x : R} (h : x ≠ 0) : x.norm ≠ 0 := by
  let _ := domain
  rwa [← mem_nonZeroDivisors_iff_ne_zero, norm_mem_nonZeroDivisors_iff,
    mem_nonZeroDivisors_iff_ne_zero]

private theorem nearest (x n : ℤ) (hn : n ≠ 0) :
    ∃ q : ℤ, 4*(x-n*q)^2 ≤ n^2 := by
  let m := n.natAbs
  have hm : 0 < m := by unfold m; omega
  have h : 4*(x-(m:ℤ)*x.bdiv m)^2 ≤ (m:ℤ)^2 := by
    rw [← Int.bmod_eq_self_sub_mul_bdiv]
    have h1 := Int.le_bmod (x:=x) hm
    have h2 := Int.bmod_le (x:=x) hm
    nlinarith [mul_nonneg (by omega : 0 ≤ (m:ℤ)-2*x.bmod m) (by omega : 0 ≤ (m:ℤ)+2*x.bmod m)]
  rcases le_total 0 n with h'|h'
  · rw [show (m:ℤ)=n by unfold m; omega] at h
    exact ⟨_,h⟩
  · rw [show (m:ℤ)= -n by unfold m; omega] at h
    exact ⟨-(x.bdiv m),by simpa only [mul_neg,neg_mul,neg_sq] using h⟩

private theorem near_norm {x : R} {n : ℤ} (h : n ≠ 0)
    (hr : 4*x.re^2 ≤ n^2) (hi : 4*x.im^2 ≤ n^2) : |x.norm| < |n| * |n| := by
  rw [←abs_mul, abs_of_nonneg (mul_self_nonneg n),norm_def,abs_lt]
  constructor <;> nlinarith [sq_nonneg (x.re+x.im),sq_nonneg (x.re-x.im),sq_pos_of_ne_zero h]

theorem division (x y : R) (hy : y ≠ 0) :
    ∃ q : R, (x-y*q).norm.natAbs < y.norm.natAbs := by
  have hn := norm_ne hy
  obtain ⟨a,ha⟩ := nearest (x*star y).re y.norm hn
  obtain ⟨b,hb⟩ := nearest (x*star y).im y.norm hn
  let q : R := ⟨a,b⟩
  have h : (x-y*q)*star y = x*star y - y.norm • q := by
    rw [Algebra.smul_def,algebraMap_norm_eq_mul_star]
    ring
  have hlt : |((x-y*q)*star y).norm| < |y.norm| * |y.norm| := by
    rw [h]
    apply near_norm hn
    · simpa [q] using ha
    · simpa [q] using hb
  rw [map_mul,QuadraticAlgebra.norm_star,abs_mul] at hlt
  refine ⟨q,?_⟩
  rw [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs]
  exact lt_of_mul_lt_mul_right hlt (abs_nonneg _)

noncomputable abbrev euclidean : EuclideanDomain R := by
  classical
  let f : R → R → R := fun x y => if h : y=0 then 0 else (division x y h).choose
  refine { quotient := f
           quotient_zero := fun x => by simp [f]
           remainder := fun x y => x-y*f x y
           quotient_mul_add_remainder_eq := fun x y => by ring
           r := fun x y => x.norm.natAbs < y.norm.natAbs
           r_wellFounded := (measure (fun x : R => x.norm.natAbs)).wf
           remainder_lt := ?_
           mul_left_not_lt := ?_ }
  · intro x y hy
    simp only [f,dite_eq_right hy]
    exact (division x y hy).choose_spec
  · intro x y hy
    rw [map_mul, Int.natAbs_mul]
    exact not_lt.mpr (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (norm_ne hy)))

theorem principal : IsPrincipalIdealRing R := by
  let _ := euclidean
  infer_instance

end FctCube15.Golden

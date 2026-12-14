import Mathlib.Tactic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

namespace FctCube9.Quad
open Zsqrtd

abbrev R := Zsqrtd (3:ℤ)

theorem norm_nonzero {x : R} (h : x ≠ 0) : x.norm ≠ 0 := by
  apply mt (Zsqrtd.norm_eq_zero _ x).mp h
  intro n e
  by_cases h₁ : 2 ≤ n
  · nlinarith
  by_cases h₂ : n ≤ -2
  · nlinarith
  interval_cases n <;> norm_num at e

private theorem rounding (a d : ℤ) (hd : d ≠ 0) :
    ∃ Q : ℤ, 4 * (a-d*Q)^2 ≤ d^2 := by
  let n := d.natAbs
  have hn : 0 < n := by dsimp [n]; omega
  have h₁ := Int.le_bmod (x:=a) hn
  have h₂ := Int.bmod_le (x:=a) hn
  have e : 4 * (a - (n:ℤ) * a.bdiv n)^2 ≤ (n:ℤ)^2 := by
    rw [← Int.bmod_eq_self_sub_mul_bdiv]
    have h₃ : 0 ≤ (n:ℤ) - 2*a.bmod n := by omega
    have h₄ : 0 ≤ (n:ℤ) + 2*a.bmod n := by omega
    nlinarith [mul_nonneg h₃ h₄]
  by_cases hp : 0 ≤ d
  · exact ⟨a.bdiv n, by simpa only [show (n:ℤ)=d by dsimp [n]; omega] using e⟩
  · refine ⟨-(a.bdiv n), ?_⟩
    rw [show (n:ℤ)= -d by dsimp [n]; omega] at e
    simpa only [neg_mul,mul_neg,neg_sq] using e

theorem norm_euclidean (x y : R) (hy : y ≠ 0) :
    ∃ q : R, (x-y*q).norm.natAbs < y.norm.natAbs := by
  have hn := norm_nonzero hy
  obtain ⟨a,ha⟩ := rounding (x*star y).re y.norm hn
  obtain ⟨b,hb⟩ := rounding (x*star y).im y.norm hn
  let q : R := ⟨a,b⟩
  have he : (x-y*q)*star y = x*star y - (y.norm : R)*q := by
    rw [norm_eq_mul_conj]; ring
  have hprod : (x-y*q).norm * y.norm =
      ((x*star y).re-y.norm*a)^2 - 3*((x*star y).im-y.norm*b)^2 := by
    have hm := congrArg Zsqrtd.norm he
    rw [norm_mul,norm_conj] at hm
    rw [hm,norm_def,re_sub,im_sub,re_smul,im_smul]
    dsimp [q]; ring
  have hpos : 0 < y.norm^2 := sq_pos_of_ne_zero hn
  have hbnd : |(x-y*q).norm * y.norm| < |y.norm * y.norm| := by
    rw [abs_of_nonneg (mul_self_nonneg y.norm),hprod,abs_lt]
    constructor <;> nlinarith [sq_nonneg ((x*star y).re-y.norm*a),
      sq_nonneg ((x*star y).im-y.norm*b)]
  rw [abs_mul, abs_mul] at hbnd
  have lt := lt_of_mul_lt_mul_right hbnd (abs_nonneg _)
  refine ⟨q,?_⟩
  rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs]
  exact lt

noncomputable abbrev euclidean : EuclideanDomain R := by
  classical
  let f : R → R → R := fun x y => if h : y=0 then 0 else (norm_euclidean x y h).choose
  refine { quotient := f
           quotient_zero := fun x => by simp [f]
           remainder := fun x y => x-y*f x y
           quotient_mul_add_remainder_eq := fun x y => by ring
           r := fun x y => x.norm.natAbs < y.norm.natAbs
           r_wellFounded := (measure (fun x : R => x.norm.natAbs)).wf
           remainder_lt := ?_
           mul_left_not_lt := ?_ }
  · intro x y hy
    dsimp only [f]
    rw [dite_eq_right hy]
    exact (norm_euclidean x y hy).choose_spec
  · intro x y hy
    have hn := norm_nonzero hy
    rw [norm_mul, Int.natAbs_mul]
    exact not_lt.mpr (Nat.le_mul_of_pos_right _ (by omega))

theorem domain : IsDomain R := by
  letI : EuclideanDomain R := euclidean
  infer_instance
theorem principal : IsPrincipalIdealRing R := by
  letI : EuclideanDomain R := euclidean
  infer_instance



end FctCube9.Quad

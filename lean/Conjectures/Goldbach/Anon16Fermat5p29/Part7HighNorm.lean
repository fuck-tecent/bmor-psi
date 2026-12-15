import Conjectures.Goldbach.Anon16Fermat5p29.Part1Parity
import Conjectures.Goldbach.Anon16Fermat5p11.Part031

/- Degree 29 specialization of the local degree 23 norm computation,
   based on bangbangcow’s Anon16Fermat5p11 Parts 011, 031, 043. -/
namespace Fermat529.Cert.High
open Fermat511.NormCert NumberField Finset

variable (m : ℤ)

def fold (v : List ℤ) := plus (v.take 29) ((v.drop 29).map (m * ·))

variable {m}

theorem valAt_reduce {R : Type*} [CommRing R] {x : R} (hx : x^29 = m) (v : List ℤ) :
    valAt x (fold m v) = valAt x v := by
  rw [fold,valAt_plus,valAt_scale]
  have h := valAt_append x (v.take 29) (v.drop 29)
  rw [List.take_append_drop] at h
  by_cases hc : 29 ≤ v.length
  · rw [List.length_take_of_le hc,hx] at h
    simpa using h.symm
  · rw [List.drop_eq_nil_of_le (by omega),valAt,mul_zero,add_zero] at h ⊢
    exact h.symm

variable {K : Type*} [Field K] [NumberField K]

theorem power_trace_zero (pb : PowerBasis ℚ K) (hd : pb.dim = 29) (hx : pb.gen^29 = m)
    (k : ℕ) (hk : 0 < k) (hu : k < 29) :
    Algebra.trace ℚ K (pb.gen^k) = 0 := by
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.diag_apply,Algebra.leftMulMatrix_eq_repr_mul,pb.basis_eq_pow,←pow_add]
  by_cases hb : k + i.val < 29
  · let j : Fin pb.dim := ⟨k+i.val,by omega⟩
    have hn : j ≠ i := by
      intro h
      have hh : k+i.val = i.val := congrArg Fin.val h
      omega
    have he : pb.gen^(k+i.val) = pb.basis j := (pb.basis_eq_pow j).symm
    rw [he, Module.Basis.repr_self_apply, ite_eq_right hn]
  · let j : Fin pb.dim := ⟨k+i.val-29,by omega⟩
    have hn : j ≠ i := by
      intro h
      have hh : k+i.val-29 = i.val := congrArg Fin.val h
      omega
    have he : pb.gen^(k+i.val) = (m:ℚ) • pb.basis j := by
      rw [show k + i.val = 29 + j.val by dsimp [j]; omega, pow_add, hx,
          Algebra.smul_def, map_intCast, pb.basis_eq_pow]
    rw [he, map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply, ite_eq_right hn,smul_zero]

theorem tail_trace_zero (pb : PowerBasis ℚ K) (hd : pb.dim = 29) (hx : pb.gen^29 = m)
    (u : List ℤ) (k : ℕ) (hk : 0 < k) (hu : k + u.length ≤ 29) :
    Algebra.trace ℚ K (pb.gen^k * valAt pb.gen u) = 0 := by
  induction u generalizing k with
  | nil => simp [valAt]
  | cons c u ih =>
    rw [List.length_cons] at hu
    have hm : pb.gen^k * (c : K) = (c:ℚ) • pb.gen^k := by
      rw [Algebra.smul_def,map_intCast,mul_comm]
    rw [valAt,mul_add,hm, ← mul_assoc, ← pow_succ, map_add, map_smul,
        power_trace_zero pb hd hx k hk (by omega),smul_zero,zero_add]
    exact ih (k+1) (by omega) (by omega)

theorem val_trace (pb : PowerBasis ℚ K) (hd : pb.dim = 29) (hx : pb.gen^29 = m)
    (u : List ℤ) (hu : u.length ≤ 29) :
    Algebra.trace ℚ K (valAt pb.gen u) = ((29 * u.headD 0 : ℤ) : ℚ) := by
  cases u with
  | nil => simp [valAt]
  | cons c u =>
    rw [List.length_cons] at hu
    have ht := tail_trace_zero pb hd hx u 1 (by decide) (by omega)
    rw [pow_one] at ht
    rw [valAt,map_add,ht,add_zero]
    have hc : (c:K) = algebraMap ℚ K (c:ℚ) := by rw [map_intCast]
    rw [hc,Algebra.trace_algebraMap,pb.finrank,hd]
    simp [nsmul_eq_mul]

def mulRow (a c : List ℤ) := fold 2 (times a c)

def rows : List (List ℤ) → List ℤ
  | [] => [1]
  | a :: L => mulRow a (rows L)

/-- The product of the other factors has trace prime to p, so the omitted
    factor cannot be a unit. Its evaluation at the rational root is nonzero. -/
def traceTest (p : ℕ) (r : ℤ) : List ℤ → List (List ℤ) → Bool
  | c, [] => c == (p : ℤ) :: List.replicate 28 0
  | c, a :: L =>
    let z := mulRow c (rows L)
    decide (z.length ≤ 29) && (29 * z.headD 0 % (p : ℤ) != 0) &&
      (atInt a r % (p : ℤ) != 0) && traceTest p r (mulRow c a) L

def test (p f : ℕ) (r : ℤ) (c : List ℤ) (L : List (List ℤ)) : Bool :=
  decide (L.length * f = 28) && (r^29 - 2) % (p : ℤ) == 0 &&
    (List.range f).all (fun i => i == 0 || (p^i - 1) % 29 != 0) &&
      traceTest p r c L

def Certified (p f : ℕ) : Prop := ∃ r c L, test p f r c L = true

end Fermat529.Cert.High

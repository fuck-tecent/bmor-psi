import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftRelations

/-!
There are three geometric factors. We expand each remaining factor as a
finite sum of monomials. This records all six exponents, including the
dummy variable and the two possible locations of the y-coordinate.
-/

noncomputable section
namespace Dwork.FKM.Shift
open DworkSpace Finset

abbrev Triple := ℕ × ℕ × ℕ

def axis (p : ℕ) (j : Bool) : Finset ℕ := if j then {0} else range p
def gap (p : ℕ) (j : Bool) (n : ℕ) : ℕ := if j then 0 else p-1-n

def cube (p : ℕ) (j1 j2 j3 : Bool) : Finset Triple :=
  axis p j1 ×ˢ (axis p j2 ×ˢ axis p j3)

def exponents (large : Bool) (v : Triple) (m : ℕ) : Idx :=
  ![v.1, if large then v.2.1 else v.2.2, v.2.2,
    v.1 + m, if large then v.2.1 + m else v.2.1, v.2.2]

theorem gap_add {p : ℕ} (hp : 0 < p) {j : Bool} {n : ℕ} (hn : n ∈ axis p j) :
    gap p j n + n = if j then 0 else p - 1 := by
  cases j <;> simp [axis] at hn <;> simp [gap] <;> omega

variable (p : ℕ) [Fact p.Prime] {ρ : ℝ}

private theorem axis_pow (j : Bool) (U V : DworkSpace p 6 ρ) :
    (if j then 1 else h p U V) = ∑ n ∈ axis p j, U ^ n * V ^ gap p j n := by
  cases j <;> simp [h,axis,gap]

theorem left_monomial (i t : ℕ) (a : ℂ_[p]) :
    (L1 : DworkSpace p 6 ρ)^i * M1 a ^ t =
      monomial (Pi.single 0 i + Pi.single 3 i) (a ^ t) := by
  have hM : (M1 a : DworkSpace p 6 ρ)^t = monomial 0 (a^t) := by
    rw [M1,← map_pow]
    rfl
  rw [L1,mul_pow,var_pow,var_pow,hM,monomial_mul_monomial,
    monomial_mul_monomial,add_zero,one_mul,one_mul]

theorem middle_monomial (large : Bool) (j t : ℕ) (b : ℂ_[p]) :
    (L2 large : DworkSpace p 6 ρ)^j * M2 b ^ t =
      monomial (if large then Pi.single 1 j + Pi.single 4 j else Pi.single 4 j) (b ^ t) := by
  have hM : (M2 b : DworkSpace p 6 ρ)^t = monomial 0 (b^t) := by
    rw [M2,← map_pow]
    rfl
  cases large <;> simp [L2,mul_pow,var_pow,hM,monomial_mul_monomial]

theorem right_monomial (large : Bool) (k t : ℕ) (l : ℂ_[p]) :
    (L3 large : DworkSpace p 6 ρ)^k * M3 large l ^ t =
      monomial (if large then (Pi.single 2 k + Pi.single 5 k) + (Pi.single 3 t + Pi.single 4 t)
        else (Pi.single 1 k + Pi.single 2 k + Pi.single 5 k) + Pi.single 3 t) (l ^ t) := by
  cases large <;>
    simp only [L3,M3,Bool.false_eq_true,↓reduceIte,mul_pow,smul_pow,var_pow,
      monomial_mul_monomial,one_mul,← monomial_smul,mul_one]

variable (large j1 j2 j3 : Bool) (a b l : ℂ_[p])

private theorem product_monomial (i j k t u m : ℕ) :
    ((L1 : DworkSpace p 6 ρ)^i * M1 a ^ t) * (L2 large ^ j * M2 b ^ u) *
      (L3 large ^ k * M3 large l ^ m) =
      monomial (exponents large (i,j,k) m) (a ^ t * b ^ u * l ^ m) := by
  rw [left_monomial,middle_monomial,right_monomial,
    monomial_mul_monomial,monomial_mul_monomial]
  apply congrArg (fun d => monomial d _)
  funext z
  cases large <;> fin_cases z <;> simp [exponents]

def scalar (v : Triple) : ℂ_[p] :=
  a ^ gap p j1 v.1 * b ^ gap p j2 v.2.1 * l ^ gap p j3 v.2.2

def exponent (v : Triple) : Idx := exponents large v (gap p j3 v.2.2)

theorem Hprod_sum :
    (Hprod p large j1 j2 j3 a b l : DworkSpace p 6 ρ) =
      ∑ v ∈ cube p j1 j2 j3,
        monomial (exponent p large j3 v) (scalar p j1 j2 j3 a b l v) := by
  rw [Hprod,axis_pow,axis_pow,axis_pow,cube,sum_product]
  rw [sum_mul,sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => lhs; rw [mul_sum]
  rw [sum_mul, sum_product]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact product_monomial p large a b l i j k _ _ _

section Transfer

variable (hp : 101 < p)

def basisOp (large : Bool) (v : Idx) : EndW p :=
  transfer p hp large (monomial v 1)

def atom (large j3 : Bool) (v : Triple) : EndW p :=
  basisOp p hp large (exponent p large j3 v)

end Transfer

theorem T_sum (hp : 101 < p) (large j1 j2 j3 : Bool) (a b l : ℂ_[p]) (f : W p) :
    T p hp large j1 j2 j3 a b l f =
      ∑ v ∈ cube p j1 j2 j3, scalar p j1 j2 j3 a b l v • atom p hp large j3 v f := by
  rw [T,transfer_apply,Hprod_sum,mul_sum,sum_mul,map_sum]
  refine sum_congr rfl fun v _ => ?_
  have hmon : ∀ (w : Idx) (c : ℂ_[p]), (monomial w c : DworkSpace p 6 (rho p)) =
      c • monomial w 1 := fun w c => by rw [← monomial_smul,mul_one]
  rw [hmon,mul_smul_comm,smul_mul_assoc,map_smul]
  rfl

end Dwork.FKM.Shift

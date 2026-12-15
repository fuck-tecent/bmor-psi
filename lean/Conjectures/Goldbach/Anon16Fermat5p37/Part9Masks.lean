import Conjectures.Goldbach.Anon16Fermat5p37.Part9Local
import Conjectures.Goldbach.Anon16Fermat5p37.Part9Layers

noncomputable section
namespace F537Curve.Local
open Polynomial F537Half F537Half.COverlap F537Half.GoodTwo
open F537Half.LocalTwo (B down)
local instance : Fact (Irreducible f) := ⟨irr⟩
local instance : CharZero B := baseZero

def term (j : ℕ) : B[X] := C ((-5)^(j+1)) * X^(17-j)
def liftMask (s : Finset ℕ) := ∑ j ∈ s, term j
def code (s : Finset ℕ) : D := ∑ j ∈ s, b^(2*(j+1))

theorem maskSmall {s : Finset ℕ} : ‖code s‖ ≤ 1 := by
  apply sumBound zero_le_one
  intro j _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) bsmall.le

theorem liftDegree (s : Finset ℕ) : (liftMask s).natDegree < 18 := by
  apply Nat.lt_succ_of_le
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow];omega)

theorem liftEval {s : Finset ℕ} (h : s ⊆ Finset.range 18) :
    W 18 (liftMask s) = (-5)^18*code s := by
  rw [W,liftMask,code,map_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hlt := Finset.mem_range.mp (h hj)
  rw [term,map_mul,show ev (C _) = ι ((-5)^(j+1)) from eval₂_C _ _,
    map_pow,map_neg,map_ofNat,map_pow,show ev X = r from eval₂_X _ _,←br,mul_pow,mul_pow,
    ←pow_mul,←pow_mul]
  have he : r^(j+1)*r^(17-j)=r^18 := by rw [←pow_add,show j+1+(17-j)=18 by omega]
  linear_combination b^(2*18)*b^(2*(j+1))*he

theorem liftRed (s : Finset ℕ) :
    (liftMask s).map down = ∑ j ∈ s, (X:K[X])^(17-j) := by
  change mapRingHom down (∑ j ∈ s, term j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (term j).map down=_
  rw [term,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,map_pow,map_neg,map_ofNat,
    show (-5:K)=1 by decide,one_pow,map_one,one_mul]

def selected := (Finset.range 18).filter (fun j => Even (padicValNat 2 (j+1)))

theorem allRed : (liftMask (Finset.range 18)).map down = allBits := by
  rw [liftRed]
  norm_num [Finset.sum_range_succ,allBits]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem selectedRed : (liftMask selected).map down = mask := by
  rw [liftRed,selected,Finset.sum_filter]
  have e0 : Even (padicValNat 2 (0+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (0+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e1 : ¬ Even (padicValNat 2 (1+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (1+1) = 1 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
    decide
  have e2 : Even (padicValNat 2 (2+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (2+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e3 : Even (padicValNat 2 (3+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (3+1) = 2 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e4 : Even (padicValNat 2 (4+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (4+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e5 : ¬ Even (padicValNat 2 (5+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (5+1) = 1 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
    decide
  have e6 : Even (padicValNat 2 (6+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (6+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e7 : ¬ Even (padicValNat 2 (7+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (7+1) = 3 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
    decide
  have e8 : Even (padicValNat 2 (8+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (8+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e9 : ¬ Even (padicValNat 2 (9+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (9+1) = 1 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
    decide
  have e10 : Even (padicValNat 2 (10+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (10+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e11 : Even (padicValNat 2 (11+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (11+1) = 2 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e12 : Even (padicValNat 2 (12+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (12+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e13 : ¬ Even (padicValNat 2 (13+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (13+1) = 1 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
    decide
  have e14 : Even (padicValNat 2 (14+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (14+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e15 : Even (padicValNat 2 (15+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (15+1) = 4 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e16 : Even (padicValNat 2 (16+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (16+1) = 0 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
  have e17 : ¬ Even (padicValNat 2 (17+1)) := by
    rw [Nat.padicValNat_def,show multiplicity 2 (17+1) = 1 from
      multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),Nat.even_iff]
    decide
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,ite_true,ite_false]
  norm_num [mask]

theorem codeOne : loc zOne = 1+2*code (Finset.range 18) := by
  unfold zOne code b
  rw [map_add,map_one,map_mul,map_ofNat,map_sum]
  simp only [map_pow]

theorem codeTwo : loc zTwo = 1+2*code selected := by
  unfold zTwo code selected b
  rw [map_add,map_one,map_mul,map_ofNat,map_sum,Finset.sum_filter]
  simp only [apply_ite loc,map_pow,map_zero]

theorem codePole : loc zInf = 1+2*code {17} := by
  unfold zInf code b
  rw [map_add,map_one,map_pow,Finset.sum_singleton,←bpow]
  unfold b
  rw [←pow_add]

end F537Curve.Local

import Mathlib
import Conjectures.Cuts.Refutebad33df25a1d5dd0e282cee3.PrimeGap186Filter.FilterMassCore

section
open Finset Polynomial
namespace Physical186.Coarse
noncomputable section

def kernelList : List ℤ := [0,-4418157975,0,181622115675,0,-3648009923415,0,47718917685075,0,-457178017821525,0,3420952754043825,0,-20821354416587725,0,106010438772455217,0,-460914951184587900,0,1738795556585244300,0,-5765480003414231100,0,16988125571557440300,0,-44924154289229675460,0,107658476255254547700,0,-236289382949844396900,0,481330224527460808500,0,-928279718731531559250,0,1758270996656195071050,0,-3581663141336693663250,0,11876040942326931620250,18889465931478580854784,11876040942326931620250,0,-3581663141336693663250,0,1758270996656195071050,0,-928279718731531559250,0,481330224527460808500,0,-236289382949844396900,0,107658476255254547700,0,-44924154289229675460,0,16988125571557440300,0,-5765480003414231100,0,1738795556585244300,0,-460914951184587900,0,106010438772455217,0,-20821354416587725,0,3420952754043825,0,-457178017821525,0,47718917685075,0,-3648009923415,0,181622115675,0,-4418157975,0]
def kernelNumer (i : ℕ) : ℤ := kernelList[i]?.getD 0

def kernelNumerPoly : ℤ[X] := ∑ i ∈ range 81, C (kernelNumer i)*X^i

def kernelNumerPoly4 : ℤ[X] :=
  kernelNumerPoly * expand ℤ 2 kernelNumerPoly *
    expand ℤ 4 kernelNumerPoly * expand ℤ 8 kernelNumerPoly

def massKernel4 : ℂ[X] :=
  massKernel * expand ℂ 2 massKernel * expand ℂ 4 massKernel * expand ℂ 8 massKernel

namespace FilterCheck

def put : List ℤ → List ℤ → List ℤ
  | [],ys => ys
  | x::xs,[] => x::xs
  | x::xs,y::ys => (x+y)::put xs ys

def times (s : ℤ) (a : List ℤ) := put (a.map (s*·)) (0::a)

def chooseRow (m : ℕ) (s : ℤ) (a : List ℤ) : List ℤ :=
  Nat.rec a (fun _ r => times s (times s r)) m

def oneRow (i : ℕ) :=
  chooseRow (39-i) 1 (chooseRow i (-1) [(-1)^i * (Nat.choose 39 i:ℤ)])

def maskRows : ℕ → List ℤ
  | 0 => []
  | n+1 => put (oneRow n) (maskRows n)

def polynomial (x : ℂ) : List ℤ → ℂ
  | [] => 0
  | t::ts => t+x*polynomial x ts

theorem polynomial_put (x : ℂ) (as bs : List ℤ) :
    polynomial x (put as bs) = polynomial x as + polynomial x bs := by
  induction as generalizing bs with
  | nil => simp [put,polynomial]
  | cons a as ih =>
    cases bs with
    | nil => simp [put,polynomial]
    | cons b bs => rw [put,polynomial,polynomial,polynomial,ih,Int.cast_add];ring

theorem polynomial_scale (x : ℂ) (s : ℤ) (as : List ℤ) :
    polynomial x (as.map (s*·)) = s*polynomial x as := by
  induction as with
  | nil => simp [polynomial]
  | cons t ts ih => rw [List.map_cons,polynomial,polynomial,ih,Int.cast_mul];ring

theorem polynomial_times (x : ℂ) (s : ℤ) (a : List ℤ) :
    polynomial x (times s a) = (s+x)*polynomial x a := by
  rw [times,polynomial_put,polynomial_scale,polynomial,Int.cast_zero]
  ring

theorem polynomial_chooseRow (x : ℂ) (s : ℤ) (a : List ℤ) (m : ℕ) :
    polynomial x (chooseRow m s a) = ((s+x)^2)^m * polynomial x a := by
  induction m with
  | zero => simp [chooseRow]
  | succ n ih =>
    change polynomial x (times s (times s (chooseRow n s a))) = _
    rw [polynomial_times,polynomial_times,ih,pow_succ]
    ring

theorem polynomial_oneRow (x : ℂ) (i : ℕ) :
    polynomial x (oneRow i) = ((1+x)^2)^(39-i)*(-(1-x)^2)^i*(Nat.choose 39 i:ℂ) := by
  rw [oneRow,polynomial_chooseRow,polynomial_chooseRow,polynomial,polynomial]
  push_cast
  rw [show (-1+x)^2=(1-x)^2 by ring,show (-(1-x)^2)^i=(-1:ℂ)^i*((1-x)^2)^i by rw [← mul_pow,neg_one_mul]]
  ring

theorem polynomial_maskRows (x : ℂ) (n : ℕ) :
    polynomial x (maskRows n) =
      ∑ i ∈ range n, ((1+x)^2)^(39-i)*(-(1-x)^2)^i*(Nat.choose 39 i:ℂ) := by
  induction n with
  | zero => simp [polynomial,maskRows]
  | succ n ih => rw [maskRows,polynomial_put,polynomial_oneRow,ih,sum_range_succ,add_comm]

theorem polynomial_sum (x : ℂ) (a : List ℤ) :
    polynomial x a = ∑ i ∈ range a.length, ((a[i]?.getD 0:ℤ):ℂ)*x^i := by
  induction a with
  | nil => simp [polynomial]
  | cons t ts ih =>
    rw [List.length_cons,sum_range_succ',polynomial,ih,mul_sum]
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,pow_zero,mul_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [pow_succ]
    ring

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
theorem checked : (0::maskRows 20)++[0] = kernelList.map ((8:ℤ)*·) := by
  decide +kernel

theorem polynomial_append_zero (x : ℂ) (a : List ℤ) :
    polynomial x (a++[0]) = polynomial x a := by
  induction a with
  | nil => simp [polynomial]
  | cons t ts ih => rw [List.cons_append,polynomial,ih,polynomial]

theorem sum_natAbs (a : List ℤ) :
    (∑ i ∈ range a.length,(a[i]?.getD 0).natAbs)=(a.map Int.natAbs).sum := by
  induction a with
  | nil => simp
  | cons t ts ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,ih,List.map_cons,List.sum_cons,add_comm]

end FilterCheck

theorem kernelNumer_mass : (∑ i ∈ range 81, (kernelNumer i).natAbs) ≤ 2^76 := by
  rw [show 81 = kernelList.length by rfl]
  unfold kernelNumer
  rw [FilterCheck.sum_natAbs]
  decide +kernel

end
end Physical186.Coarse
end


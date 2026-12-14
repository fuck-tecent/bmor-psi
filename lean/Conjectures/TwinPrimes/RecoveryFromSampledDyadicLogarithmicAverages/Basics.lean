import Mathlib

namespace DyadicRec
open Finset Filter
noncomputable section
open scoped Classical Topology

def samp (ν : ℝ) (j : ℕ) := ⌊(j:ℝ)^(1/ν)⌋₊
def A (a : ℕ → ℕ) (n : ℕ) := ((∑ i ∈ Finset.Icc 1 n, a i):ℝ)
def F (a : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.Icc 1 n, A a i/i
def hyp (α ν : ℝ) (a : ℕ → ℕ) := ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 0 < j →
     let n := samp ν j
     |F a (4*n)-2*F a (2*n)+F a n-n| ≤ C*(n:ℝ)^(1-α)
def err (a : ℕ → ℕ) (n : ℕ) := A a n - n
def D (a : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.Icc 1 n, err a i / i
def step (a : ℕ → ℕ) (n : ℕ) := D a n - 2*D a (n/2) + D a (n/4)
def area (z : ℕ → ℤ) (n : ℕ) := ∑ i ∈ Finset.Icc 1 n, (z i:ℝ) / i

def location (ν : ℝ) (_N H X : ℕ) :=
  ∀ j : ℕ, 0 < j → ∀ n ∈ ({samp ν j, 2*samp ν j, 4*samp ν j} : Finset ℕ),
    n ≤ X ∨ X+4*H ≤ n

structure Tent (N H X : ℕ) (z : ℕ → ℤ) : Prop where
  supp : ∀ i, i ≤ X ∨ X+4*H ≤ i → z i = 0
  lip : ∀ i, |z (i+1) - z i| ≤ 1
  peak : z (X+3*H) = (H:ℤ)
  small : ∀ n, |area z n| ≤ 4*(H:ℝ)^2/N
  net : |area z (X+4*H)| ≤ 1/(N:ℝ)

theorem pos_samp (ν : ℝ) (hv : 0 < ν) {j : ℕ} (hj : 0 < j) : 0 < samp ν j := by
  apply Nat.floor_pos.mpr
  exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ j from hj)) (by positivity)

theorem der (a : ℕ → ℕ) (n : ℕ) : D a n = F a n - n := by
  have hh : ∑ i ∈ Icc 1 n, (i:ℝ)/i = (n:ℝ) := by
    calc
      _ = ∑ _i ∈ Icc 1 n, (1:ℝ) := by
        apply sum_congr rfl
        intro i hi
        have hp : 0 < i := (mem_Icc.mp hi).1
        exact div_self (by positivity)
      _ = _ := by simp [Nat.card_Icc]
  unfold D err F
  simp only [sub_div,sum_sub_distrib,hh]

theorem step4 (a : ℕ → ℕ) (n : ℕ) :
    step a (4*n) = F a (4*n) - 2*F a (2*n) + F a n - n := by
  unfold step
  rw [show 4*n/2 = 2*n by omega,show 4*n/4=n by omega,der,der,der]
  push_cast
  ring

theorem interval_sum (f : ℕ → ℝ) {u v : ℕ} (h : u ≤ v) :
    (∑ i ∈ Icc 1 v, f i) - (∑ i ∈ Icc 1 u, f i) = ∑ i ∈ Ioc u v, f i := by
  have hu : Icc 1 v = Icc 1 u ∪ Ioc u v := by
    ext; simp only [mem_Icc,mem_union,mem_Ioc]; omega
  have hd : Disjoint (Icc 1 u) (Ioc u v) := by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_Ioc.mp hj).1.not_ge (mem_Icc.mp hi).2
  rw [hu,sum_union hd,add_sub_cancel_left]

theorem Dinterval (a : ℕ → ℕ) {u v : ℕ} (h : u ≤ v) :
    D a v - D a u = ∑ i ∈ Ioc u v, err a i / i := interval_sum _ h

theorem pow_shift {u : ℝ} (hu : 0 < u) (p : ℝ) :
    u^(1-p) = u^((2:ℝ)-p)/u := by
  rw [← Real.rpow_sub_one hu.ne',show (2:ℝ)-p-1=1-p by ring]

end
end DyadicRec

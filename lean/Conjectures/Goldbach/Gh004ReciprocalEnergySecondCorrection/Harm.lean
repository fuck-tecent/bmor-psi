import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset Filter Topology
namespace GHE
noncomputable section

def u (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
def H (n : ℕ) := ∑ i ∈ range n, u i
def B (n : ℕ) := ∑ i ∈ range n, u i ^ 2
def T (n : ℕ) := ∑ i ∈ range n, u i ^ 3
def X (n i : ℕ) := H n - H i
def rev (n i : ℕ) := n-1-i
def Y (n i : ℕ) := X n (rev n i)
def b (n i : ℕ) := X n i + Y n i - 2
def c (n : ℕ) := 2 * H n - 3
def z := Real.pi ^ 2 / 6
def t := ∑' i, u i ^ 3
def P (f : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, f j * u (rev n j)
def F (i m : ℕ) := ∑ j ∈ range m, H (i+(j+1)) * u j

@[simp] lemma H0 : H 0 = 0 := by simp [H]
@[simp] lemma B0 : B 0 = 0 := by simp [B]
@[simp] lemma T0 : T 0 = 0 := by simp [T]
lemma Hs (i : ℕ) : H (i+1) = H i + u i := sum_range_succ _ _
lemma Bs (i : ℕ) : B (i+1) = B i + u i ^ 2 := sum_range_succ _ _
lemma Ts (i : ℕ) : T (i+1) = T i + u i ^ 3 := sum_range_succ _ _
lemma up (i : ℕ) : 0 < u i := by unfold u; positivity
lemma u1 (i : ℕ) : u i ≤ 1 := by
  unfold u
  exact div_le_self (by norm_num) (by simp)
lemma um (i : ℕ) : ((i:ℝ)+1)*u i = 1 := by unfold u; field_simp
lemma hm : Monotone H := monotone_nat_of_le_succ fun i => by rw [Hs]; exact le_add_of_nonneg_right (up i).le
lemma hp (i : ℕ) : 0 ≤ H i := H0 ▸ hm (Nat.zero_le i)
lemma xp {n i : ℕ} (hi : i < n) : 0 ≤ X n i := sub_nonneg.mpr (hm hi.le)
lemma xr (n i : ℕ) : X n i ≤ H n := sub_le_self _ (hp i)
lemma rv {n i : ℕ} (hi : i < n) : rev n i < n := by unfold rev; omega
lemma rr {n i : ℕ} (hi : i < n) : rev n (rev n i) = i := by unfold rev; omega
lemma reflsum (n : ℕ) (f : ℕ → ℝ) : ∑ i ∈ range n, f (rev n i) = ∑ i ∈ range n, f i :=
  sum_range_reflect f n

lemma Pdiff (f : ℕ → ℝ) (n : ℕ) :
    P f (n+1) = P f n + f 0 * u n + ∑ i ∈ range n, (f (i+1)-f i)*u (rev n i) := by
  unfold P
  rw [sum_range_succ', add_right_comm]
  simp only [show ∀ i, rev (n+1) (i+1) = rev n i by intro i; unfold rev; omega, show rev (n+1) 0 = n by simp [rev], sub_mul, sum_sub_distrib]
  ring

lemma pf {i n : ℕ} (hi : i < n) :
    u i * u (rev n i) = u n * (u i + u (rev n i)) := by
  have h : (i:ℝ) + rev n i + 1 = (n:ℝ) := by exact_mod_cast (show i + rev n i + 1 = n by unfold rev; omega)
  unfold u
  field_simp
  linarith

lemma Pstep (f g : ℕ → ℝ) (hf : f 0 = 0) (hd : ∀ i, f (i+1) - f i = g i * u i) (n : ℕ) :
    P f (n+1) = P f n + u n * ((∑ i ∈ range n, g i * u i) + P g n) := by
  rw [Pdiff, hf, zero_mul, add_zero]
  congr 1
  rw [P, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [hd, mul_assoc, pf (mem_range.mp hi)]
  ring

lemma PH (n : ℕ) : P H n = H n ^ 2 - B n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [Pstep H (fun _ => 1) H0 (fun i => by rw [Hs]; ring), ih, Hs, Bs, P]
    simp only [one_mul, reflsum]
    unfold H
    ring

lemma PHH (n : ℕ) : P (fun i => H i ^ 2 - B i) n = H n ^ 3 - 3 * H n * B n + 2 * T n := by
  have hd (i : ℕ) : H (i+1)^2-B (i+1)-(H i^2-B i) = 2 * H i * u i := by rw [Hs,Bs]; ring
  have hs := sum_range_sub (fun i => H i ^ 2 - B i) n
  simp only [hd, H0, B0] at hs
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have h := sum_range_sub (fun i => H i ^ 2 - B i) n
    simp only [hd, H0, B0] at h
    have h' : P (fun i => 2 * H i) n = 2 * (H n ^ 2 - B n) := by
      rw [← PH, P, P, mul_sum]
      simp_rw [mul_assoc]
    rw [Pstep (fun i => H i ^ 2 - B i) (fun i => 2 * H i) (by simp) hd, h, h', Hs,Bs,Ts]
    have hh := ih h
    rw [hh]
    ring

lemma Fzero (n : ℕ) : F 0 n = (H n ^ 2 + B n)/2 := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    unfold F at *
    rw [sum_range_succ, Nat.zero_add, Hs, Bs, ih]
    ring

lemma Fstep (i m : ℕ) :
    F (i+1) m - F i m = u i * (H m + H (i+1) - H (i+1+m)) := by
  have h : H (i+1+m) = H (i+1) + ∑ j ∈ range m, u (i+1+j) := sum_range_add _ _ _
  rw [h, show H m + H (i+1) - (H (i+1) + ∑ j ∈ range m, u (i+1+j)) =
    H m - ∑ j ∈ range m, u (i+1+j) by ring]
  unfold F
  rw [← sum_sub_distrib, show H m = ∑ j ∈ range m, u j from rfl, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [show i+1+(j+1) = i+(j+1)+1 by omega, Hs, show i+(j+1) = i+1+j by omega]
  unfold u
  push_cast
  field_simp
  ring

lemma Fsym (i m : ℕ) :
    F i m + F m i = ((H i + H m)^2 + B i + B m)/2 := by
  induction i generalizing m with
  | zero => simp [Fzero, show F m 0 = 0 by simp [F]]
  | succ i ih =>
    have a (k l : ℕ) : F k (l+1) = F k l + H (k+(l+1))*u l := sum_range_succ _ _
    have p := Fstep i m
    have q := Fstep m i
    have r := ih (m+1)
    rw [a, Hs, Bs] at r
    rw [a, Hs, Bs]
    rw [Hs] at p q
    rw [show m+1+i = i+1+m by omega] at q
    rw [show i+(m+1) = i+1+m by omega] at r
    rw [show m+(i+1) = i+1+m by omega]
    linarith

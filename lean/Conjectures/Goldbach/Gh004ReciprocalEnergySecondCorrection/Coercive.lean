import Mathlib.Data.Nat.Dist
import Conjectures.Goldbach.Gh004ReciprocalEnergySecondCorrection.Mean
open Finset Filter Topology
namespace GHE
noncomputable section

def K (i j : ℕ) := u (Nat.dist i j)
def A (n : ℕ) (f : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range n, K i j * f j
def Q (n : ℕ) (f : ℕ → ℝ) := av n fun i => f i * A n f i
lemma ksym (i j : ℕ) : K i j = K j i := by unfold K; rw [Nat.dist_comm]
lemma kp (i j : ℕ) : 0 ≤ K i j := (up _).le

def v (d : ℕ) := u d - if d = 0 then 1/4 else 0
lemma v0 : v 0 = 3/4 := by norm_num [v,u]
lemma vs (d : ℕ) : v (d+1) = u (d+1) := by simp [v]
lemma vd (d : ℕ) : v (d+1) ≤ v d := by
  cases d with
  | zero => norm_num [vs,v0,u]
  | succ d =>
    rw [vs, vs]
    unfold u
    push_cast
    gcongr
    linarith
lemma vc (d : ℕ) : 2*v (d+1) ≤ v d + v (d+2) := by
  cases d with
  | zero => norm_num [v,u]
  | succ d =>
    rw [vs, vs, vs]
    unfold u
    push_cast
    field_simp
    linarith

def D (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | i+1 => f (i+1) - f i
def G (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  (∑ j ∈ range n, f j) - ∑ j ∈ range i, f j
def J (i j : ℕ) := v (Nat.dist i j)
def M (i j : ℕ) := D (fun k => D (J k) j) i

lemma ds (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range (n+1), D f i = f n := by
  rw [sum_range_succ']
  simp only [D,sum_range_sub]
  ring

lemma sbp (n : ℕ) (f g : ℕ → ℝ) :
    ∑ i ∈ range n, f i * g i = ∑ i ∈ range n, G n f i * D g i := by
  have a : ∑ i ∈ range n, G n f (i+1) * g i =
      ∑ i ∈ range n, G n f i * (g i - D g i) := by
    have h := sum_range_sub (fun i => G n f i * (g i - D g i)) n
    have h0 : G n f n = 0 := sub_self _
    simp only [h0,zero_mul,D,sub_self,mul_zero,sub_sub_cancel, sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  calc
    _ = ∑ i ∈ range n, (G n f i * g i - G n f (i+1) * g i) := by
      apply sum_congr rfl
      intro i _
      unfold G
      rw [sum_range_succ]
      ring
    _ = _ := by rw [sum_sub_distrib, a, ← sum_sub_distrib]; apply sum_congr rfl; intros; ring

lemma jsym (i j : ℕ) : J i j = J j i := by unfold J; rw [Nat.dist_comm]
lemma msym (i j : ℕ) : M i j = M j i := by
  cases i <;> cases j <;> simp only [M,D,jsym 0]
  all_goals simp only [J,Nat.dist_comm] <;> ring

lemma moff {i j : ℕ} (h : i < j) : M i j ≤ 0 := by
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero =>
      simp only [M,D,J,Nat.dist_zero_left]
      exact sub_nonpos.mpr (vd j)
    | succ i =>
      let d := j-i-1
      have p : Nat.dist i j = d+1 := by unfold Nat.dist d; omega
      have q : Nat.dist (i+1) j = d := by unfold Nat.dist d; omega
      have a : Nat.dist i (j+1) = d+2 := by unfold Nat.dist d; omega
      simp only [M,D,J,Nat.dist_add_add_right,p,q,a]
      linarith [vc d]

lemma mrow {i n : ℕ} (hi : i < n) : 0 ≤ ∑ j ∈ range n, M i j := by
  cases n with
  | zero => omega
  | succ n =>
    cases i with
    | zero =>
      change 0 ≤ ∑ j ∈ range (n+1), D (J 0) j
      rw [ds, J, Nat.dist_zero_left]
      cases n with
      | zero => rw [v0]; norm_num
      | succ n => rw [vs]; exact (up _).le
    | succ i =>
      change 0 ≤ ∑ j ∈ range (n+1), (D (J (i+1)) j - D (J i) j)
      rw [sum_sub_distrib, ds, ds, J,J, Nat.dist_eq_sub_of_le (by omega),
        Nat.dist_eq_sub_of_le (by omega), show n-i = n-(i+1)+1 by omega]
      exact sub_nonneg.mpr (vd _)

lemma mpos (n : ℕ) (g : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, g i * (g j * M i j) := by
  have h : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, g i ^ 2 * M i j := by
    apply sum_nonneg
    intro i hi
    rw [← mul_sum]
    exact mul_nonneg (sq_nonneg _) (mrow (mem_range.mp hi))
  have h' : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, g j ^ 2 * M i j := by
    rw [sum_comm]
    simpa only [msym] using h
  apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 2)
  refine (add_nonneg h h').trans ?_
  rw [← sum_add_distrib,sum_mul]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib,sum_mul]
  apply sum_le_sum
  intro j _
  by_cases hij : i = j
  · subst j; exact le_of_eq (by ring)
  have hm : M i j ≤ 0 := by
    rcases lt_or_gt_of_ne hij with h1|h1
    · exact moff h1
    · rw [msym]; exact moff h1
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (g i-g j)) hm]

lemma jpos (n : ℕ) (f : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range n, f i * ∑ j ∈ range n, f j * J i j := by
  have h (j : ℕ) : (∑ i ∈ range n, f i * D (J i) j) =
      ∑ i ∈ range n, G n f i * M i j := sbp n f (fun k => D (J k) j)
  simp_rw [sbp n f (J _), mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [mul_right_comm (f _) (G n f _) _]
  have hs (j : ℕ) : (∑ i ∈ range n, f i * D (J i) j * G n f j) =
      ∑ i ∈ range n, G n f i * (G n f j * M i j) := by
    rw [← sum_mul,h,sum_mul]
    apply sum_congr rfl
    intros; ring
  simp_rw [hs]
  rw [sum_comm]
  exact mpos _ _

lemma coercive (n : ℕ) (f : ℕ → ℝ) : (1/4) * av n (fun i => f i ^ 2) ≤ Q n f := by
  have hh (i : ℕ) (hi : i < n) : ∑ j ∈ range n, f j * J i j = A n f i - (1/4)*f i := by
    have a (j : ℕ) : f j * J i j = K i j * f j - if i = j then (1/4)*f j else 0 := by
      unfold J K v
      by_cases h : i = j
      · subst j; simp; ring
      · simp [h, ne_of_gt (Nat.dist_pos_of_ne h), mul_comm]
    simp_rw [a, sum_sub_distrib]
    simp [A,hi]
  rw [← sub_nonneg, Q, ← ak, ← asub]
  have h : 0 ≤ av n (fun i => f i * ∑ j ∈ range n, f j * J i j) :=
    div_nonneg (jpos _ _) (by positivity)
  exact h.trans_eq (ac fun i hi => by rw [hh i hi]; ring)

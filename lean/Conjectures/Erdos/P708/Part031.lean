import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Conjectures.Erdos.P708.Part016

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- BuchstabDiscrete.lean
section
namespace Erdos708.Buchstab
open Finset
noncomputable section
def Law (m : ℕ) (a : ℕ → ℝ) : Prop :=
  a 0 = 1 ∧ ∀ n : ℕ, (n:ℝ) * a n = ∑ j ∈ range (n-m), a j
theorem Law.abs_le_one {m : ℕ} {a : ℕ → ℝ} (ha : Law m a) (n : ℕ) : |a n| ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn, ha.1]
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, ha.2, mul_one]
    apply (abs_sum_le_sum_abs _ _).trans
    have h : ∀ j ∈ range (n-m), |a j| ≤ 1 :=
      fun j hj => ih j (lt_of_lt_of_le (mem_range.mp hj) (Nat.sub_le n m))
    apply (sum_le_sum h).trans
    simp
def shift (a : ℕ → ℝ) (d n : ℕ) : ℝ := if d ≤ n then a (n-d) else 0
theorem sum_shift (a : ℕ → ℝ) (d n : ℕ) :
    ∑ i ∈ range n, shift a d i = ∑ i ∈ range (n-d), a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : d ≤ n
    · rw [show n+1-d = n-d+1 by omega, sum_range_succ, shift, ite_eq_left h]
    · rw [show n+1-d = 0 by omega, show n-d = 0 by omega, shift, ite_eq_right h, add_zero]
theorem shift_law {m : ℕ} {a : ℕ → ℝ} (ha : Law m a) (d n : ℕ) :
    (n:ℝ) * shift a d n = (∑ i ∈ range (n-(m+1)), shift a d i) +
      shift a (d+(m+1)) n + (d:ℝ)*shift a d n := by
  rw [sum_shift, show n-(m+1)-d = n-d-(m+1) by omega]
  by_cases h : d ≤ n
  · rw [shift, ite_eq_left h, ← sub_eq_iff_eq_add, ← sub_mul, ← Nat.cast_sub h, ha.2]
    by_cases h1 : d+(m+1) ≤ n
    · rw [shift, ite_eq_left h1, show n-d-m = n-(d+(m+1))+1 by omega,
          show n-d-(m+1)= n-(d+(m+1)) by omega, sum_range_succ]
    · rw [shift, ite_eq_right h1, show n-d-m = 0 by omega, show n-d-(m+1)=0 by omega, add_zero]
  · simp [shift, h, show ¬d+(m+1) ≤ n by omega, show n-d = 0 by omega]
def coeff (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => - coeff m k / ((m:ℝ) * ((k:ℝ)+1))
theorem coeff_succ {m : ℕ} (hm : 0 < m) (k : ℕ) :
    coeff m (k+1) * ((m*(k+1):ℕ):ℝ) = -coeff m k := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  rw [coeff]
  push_cast
  exact div_mul_cancel₀ _ (by positivity)
def conv (m : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), coeff m k * shift a (m*k) n
theorem conv_fixed {m : ℕ} (hm : 0 < m) (a : ℕ → ℝ) {i n : ℕ} (hi : i ≤ n) :
    conv m a i = ∑ k ∈ range (n+1), coeff m k * shift a (m*k) i := by
  unfold conv
  apply sum_subset (range_mono (Nat.succ_le_succ hi))
  intro k _ hk
  have hk' : i < m*k :=
    lt_of_lt_of_le (by simp only [mem_range,not_lt] at hk; omega : i < k) (Nat.le_mul_of_pos_left _ hm)
  simp [shift, not_le.mpr hk']
theorem conv_cancel {m : ℕ} (hm : 0 < m) (a : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), coeff m k *
      (shift a (m*k+m) n + ((m*k:ℕ):ℝ) * shift a (m*k) n) = 0 := by
  let R := fun k : ℕ => coeff m k * ((m*k:ℕ):ℝ) * shift a (m*k) n
  have hr : ∀ k : ℕ, coeff m k *
      (shift a (m*k+m) n + ((m*k:ℕ):ℝ) * shift a (m*k) n) = -(R (k+1) - R k) := by
    intro k
    unfold R
    rw [coeff_succ hm, Nat.mul_succ]
    ring
  simp_rw [hr]
  rw [sum_neg_distrib, sum_range_sub]
  have hl : n < m*(n+1) := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ hm)
  simp [R, shift, not_le.mpr hl]
theorem conv_law {m : ℕ} {a : ℕ → ℝ} (ha : Law m a) : Law (m+1) (conv (m+1) a) := by
  constructor
  · simp [conv, coeff, shift, ha.1]
  intro n
  have hs : (∑ i ∈ range (n-(m+1)), conv (m+1) a i) =
      ∑ i ∈ range (n-(m+1)), ∑ k ∈ range (n+1), coeff (m+1) k * shift a ((m+1)*k) i := by
    apply sum_congr rfl
    intro i hi
    exact conv_fixed (Nat.succ_pos _) a ((mem_range.mp hi).le.trans (Nat.sub_le _ _))
  rw [hs, sum_comm, conv, mul_sum]
  conv_rhs => rw [← add_zero (∑ k ∈ range (n+1), _), ← conv_cancel (Nat.succ_pos m) a n,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [← mul_sum, mul_left_comm, shift_law ha]
  ring
def family : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | m+1 => conv (m+1) (family m)
theorem family_law (m : ℕ) : Law m (family m) := by
  induction m with
  | zero => constructor <;> simp [family]
  | succ m ih => exact conv_law ih
end
end Erdos708.Buchstab
end

-- BuchstabMesh.lean
section
namespace Erdos708.Buchstab
open Finset
noncomputable section
def prim (w : ℝ → ℝ) (x : ℝ) : ℝ := (x+1)*w (x+1) - 1
structure Control (w V : ℝ → ℝ) : Prop where
  initial : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → t*w t = 1
  bounded : ∀ t : ℝ, 1 ≤ t → |w t| ≤ 1
  nonneg : ∀ t : ℝ, 1 ≤ t → 0 ≤ V t
  budget : ∀ t : ℝ, 1 ≤ t → V t ≤ 1
  varies : ∀ u v : ℝ, 1 ≤ u → u ≤ v → |w u - w v| ≤ V v - V u
  secant : ∀ u v : ℝ, 1 ≤ u → u ≤ v →
    ∃ z : ℝ, u ≤ z ∧ z ≤ v ∧ prim w v - prim w u = (v-u)*w z
def grid (m n : ℕ) : ℝ := 1 + (n:ℝ) / (m:ℝ)
theorem grid_ge {m n : ℕ} : 1 ≤ grid m n := by
  unfold grid
  apply le_add_of_nonneg_right
  positivity
theorem grid_step {m n : ℕ} (hm : 0 < m) :
    (m:ℝ)*(grid m (n+1) - grid m n) = 1 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  unfold grid
  push_cast
  field_simp
  ring
theorem grid_mono {m n : ℕ} : grid m n ≤ grid m (n+1) := by
  unfold grid
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.le_succ n
theorem quadrature {w V : ℝ → ℝ} (cw : Control w V)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    |(m:ℝ) * prim w (grid m n) - ∑ j ∈ range n, w (grid m (j+1))| ≤
      V (grid m n) := by
  induction n with
  | zero =>
    have hp : prim w (grid m 0) = 0 := by
      have h := cw.initial 2 (by norm_num) le_rfl
      norm_num [grid, prim]
      linarith
    simpa [hp] using cw.nonneg (grid m 0) grid_ge
  | succ n ih =>
    obtain ⟨z,hz,hz',he⟩ := cw.secant (grid m n) (grid m (n+1)) grid_ge grid_mono
    have hv := cw.varies z (grid m (n+1)) (grid_ge.trans hz) hz'
    have hv' := cw.varies (grid m n) z grid_ge hz
    have hv0 := abs_nonneg (w (grid m n) - w z)
    have hc : (m:ℝ) * prim w (grid m (n+1)) = (m:ℝ) * prim w (grid m n) + w z := by
      rw [← sub_eq_iff_eq_add', ← mul_sub, he, ← mul_assoc, grid_step hm, one_mul]
    rw [sum_range_succ, hc, add_sub_add_comm]
    apply (abs_add_le _ _).trans
    linarith
theorem quadrature_skip {w V : ℝ → ℝ} (cw : Control w V)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    |(m:ℝ) * prim w (grid m (n+1)) - ∑ j ∈ range n, w (grid m (j+1))| ≤ 2 := by
  have h := (quadrature cw hm (n+1)).trans (cw.budget _ grid_ge)
  rw [sum_range_succ, ← sub_sub] at h
  have hh := abs_add_le ((m:ℝ) * prim w (grid m (n+1)) -
    ∑ j ∈ range n, w (grid m (j+1)) - w (grid m (n+1))) (w (grid m (n+1)))
  rw [sub_add_cancel] at hh
  exact hh.trans (add_le_add h (cw.bounded _ grid_ge) |>.trans (by norm_num))
def Recurrence (m : ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ n, (m:ℝ) * grid m (n+1) * b n = (m:ℝ) + ∑ j ∈ range (n-m), b j
theorem consistency {w V : ℝ → ℝ} (cw : Control w V)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    |(m:ℝ) * grid m (n+1) * w (grid m (n+1)) -
        ((m:ℝ) + ∑ j ∈ range (n-m), w (grid m (j+1)))| ≤
      if n < m then 0 else 2 := by
  have hr : (0:ℝ) < m := by exact_mod_cast hm
  split
  next hn =>
    have ht : grid m (n+1) ≤ 2 := by
      have hs : ((n+1:ℕ):ℝ) / m ≤ 1 :=
        (div_le_one hr).mpr (by exact_mod_cast hn)
      unfold grid
      linarith
    rw [mul_assoc, cw.initial _ grid_ge ht, Nat.sub_eq_zero_of_le hn.le]
    simp
  next hn =>
    have hs : grid m (n-m+1) + 1 = grid m (n+1) := by
      unfold grid
      rw [Nat.cast_add, Nat.cast_sub (le_of_not_gt hn)]
      push_cast
      field_simp
      ring
    have h := quadrature_skip cw hm (n-m)
    unfold prim at h
    rw [hs, mul_sub, mul_one, ← mul_assoc, sub_sub] at h
    exact h
theorem uniform_mesh {w V : ℝ → ℝ} (cw : Control w V)
    {m : ℕ} (hm : 0 < m) {b : ℕ → ℝ} (hb : Recurrence m b) (n : ℕ) :
    |b n - w (grid m (n+1))| ≤ 1 / (m:ℝ) := by
  have hr : (0:ℝ) < m := by exact_mod_cast hm
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hdiff : |(∑ j ∈ range (n-m), b j) - ∑ j ∈ range (n-m), w (grid m (j+1))| ≤
        ((n-m:ℕ):ℝ) * (1/(m:ℝ)) := by
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      have ha : ∀ j ∈ range (n-m), |b j - w (grid m (j+1))| ≤ 1 / (m:ℝ) :=
        fun j hj => ih j (lt_of_lt_of_le (mem_range.mp hj) (Nat.sub_le n m))
      simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum ha
    have hc := consistency cw hm n
    have hg : 0 < (m:ℝ) * grid m (n+1) := mul_pos hr (lt_of_lt_of_le zero_lt_one grid_ge)
    apply le_of_mul_le_mul_left _ hg
    rw [← abs_of_pos hg, ← abs_mul, abs_of_pos hg, mul_sub, hb n]
    apply (abs_sub_le _ ((m:ℝ) + ∑ j ∈ range (n-m), w (grid m (j+1))) _).trans
    rw [add_sub_add_left_eq_sub, abs_sub_comm ((m:ℝ) + _)]
    apply (add_le_add hdiff hc).trans
    split
    next hn =>
      rw [Nat.sub_eq_zero_of_le hn.le]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact mul_nonneg hg.le (by positivity)
    next hn =>
      rw [Nat.cast_sub (le_of_not_gt hn)]
      unfold grid
      push_cast
      field_simp
      linarith
end
end Erdos708.Buchstab
end

-- BuchstabLimit.lean
section
namespace Erdos708.Buchstab
open Finset
noncomputable section
theorem Law.scaled {m : ℕ} (hm : 0 < m) {a : ℕ → ℝ} (ha : Law m a) :
    Recurrence m (fun n => (m:ℝ)*a (m+n+1)) := by
  have hr : (0:ℝ) < m := by exact_mod_cast hm
  intro n
  have ht : (m:ℝ) * grid m (n+1) = ((m+n+1:ℕ):ℝ) := by
    unfold grid
    rw [mul_add, mul_one, mul_div_cancel₀ _ hr.ne']
    push_cast
    ring
  have hz : ∀ j : ℕ, a (j+1) = shift (fun i => a (m+i+1)) m j := by
    intro j
    by_cases hj : m ≤ j
    · rw [shift, ite_eq_left hj, Nat.add_sub_of_le hj]
    · have hx := ha.2 (j+1)
      rw [Nat.sub_eq_zero_of_le (by omega), sum_range_zero] at hx
      rw [shift, ite_eq_right hj]
      exact (mul_eq_zero.mp hx).resolve_left (by positivity)
  dsimp
  rw [ht, mul_left_comm, ha.2, show m+n+1-m=n+1 by omega,
    sum_range_succ', ha.1]
  have he : (∑ j ∈ range n, a (j+1)) = ∑ j ∈ range n, shift (fun i => a (m+i+1)) m j := sum_congr rfl (fun j _ => hz j)
  rw [he]
  rw [sum_shift, mul_add, mul_one, ← mul_sum, add_comm]
theorem coeff_decay {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : 0 < k) :
    2 * |coeff m (k+1)| ≤ |coeff m k| := by
  have h := congrArg abs (coeff_succ hm k)
  rw [abs_mul, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ ((m*(k+1):ℕ):ℝ) by positivity)] at h
  rw [← h, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast
    (show 2 ≤ m*(k+1) from (show 2 ≤ k+1 by omega).trans (Nat.le_mul_of_pos_left _ hm)))
    (abs_nonneg _)
theorem coeff_small {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : 0 < k) :
    (k:ℝ) * |coeff m k| ≤ 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h := congrArg abs (coeff_succ hm k)
    rw [abs_mul, abs_neg, abs_of_nonneg (show (0:ℝ) ≤ ((m*(k+1):ℕ):ℝ) by positivity)] at h
    rw [mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_left
      (show ((k+1:ℕ):ℝ) ≤ ((m*(k+1):ℕ):ℝ) by exact_mod_cast Nat.le_mul_of_pos_left _ hm)
      (abs_nonneg _))
    rw [h]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0, coeff]
    · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast h0
      exact (le_mul_of_one_le_left (abs_nonneg _) hk1).trans (ih h0)
theorem coeff_tail {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (∑ j ∈ range n, |coeff m (k+j)|) + 2 * |coeff m (k+n)| ≤
      2 * |coeff m k| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← Nat.add_assoc]
    linarith [coeff_decay hm (show 0 < k+n by omega)]
theorem coeff_total {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∑ k ∈ range n, |coeff m k| ≤ 3 := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [sum_range_succ']
    have h := coeff_tail hm (show 0 < 1 by omega) n
    have hl := coeff_small hm (show 0 < 1 by omega)
    rw [Nat.cast_one, one_mul] at hl
    have hp := abs_nonneg (coeff m (1+n))
    rw [show |coeff m 0| = 1 by simp [coeff]]
    simp_rw [Nat.add_comm 1] at h hp
    linarith
def Converges (a : ℕ → ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |a n - x| ≤ ε
theorem Converges.abs_le_one {a : ℕ → ℝ} {L : ℝ}
    (h : Converges a L) (hb : ∀ n, |a n| ≤ 1) : |L| ≤ 1 := by
  by_contra! h0
  obtain ⟨n,hn⟩ := h ((|L|-1)/2) (by linarith)
  have hc := hn n le_rfl
  rw [abs_sub_comm] at hc
  have hh := abs_add_le (L - a n) (a n)
  rw [sub_add_cancel] at hh
  linarith [hb n]
theorem conv_approx {m : ℕ} (hm : 0 < m) {a : ℕ → ℝ} {L δ : ℝ}
    (ha : ∀ n, |a n| ≤ 1) (hl : |L| ≤ 1) (hd : 0 ≤ δ)
    {N : ℕ} (hn : ∀ n, N ≤ n → |a n - L| ≤ δ)
    {K : ℕ} (hk : 0 < K) (n : ℕ) (h : N + m*K ≤ n) :
    |conv m a n - (∑ j ∈ range (n+1), coeff m j) * L| ≤ 3*δ + 4/(K:ℝ) := by
  have hkn : K ≤ n := (Nat.le_mul_of_pos_left _ hm).trans (by omega)
  let f := fun k => coeff m k * (shift a (m*k) n - L)
  have hp : |∑ k ∈ range K, f k| ≤ 3*δ := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (coeff_total hm K) hd)
    rw [sum_mul]
    apply sum_le_sum
    intro k hk'
    have hkm : m*k ≤ m*K := Nat.mul_le_mul_left _ (mem_range.mp hk').le
    unfold f
    rw [abs_mul, shift, ite_eq_left (by omega)]
    exact mul_le_mul_of_nonneg_left (hn _ (by omega)) (abs_nonneg _)
  have ht : |∑ k ∈ range (n+1-K), f (K+k)| ≤ 4/(K:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := (∑ k ∈ range (n+1-K), |coeff m (K+k)|)*2)
    · rw [sum_mul]
      apply sum_le_sum
      intro k _
      unfold f
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hb : |shift a (m*(K+k)) n| ≤ 1 := by
        unfold shift
        split
        · exact ha _
        · norm_num
      rw [sub_eq_add_neg]
      apply (abs_add_le _ _).trans
      rw [abs_neg]
      linarith
    · have hk' : (0:ℝ) < K := by exact_mod_cast hk
      have hs : |coeff m K| ≤ 1/(K:ℝ) := by
        rw [le_div_iff₀ hk', mul_comm]
        exact coeff_small hm hk
      have ht := coeff_tail hm hk (n+1-K)
      have hb := abs_nonneg (coeff m (K+(n+1-K)))
      rw [div_eq_mul_inv] at hs ⊢
      linarith
  have he : conv m a n - (∑ j ∈ range (n+1), coeff m j)*L =
      ∑ j ∈ range (n+1), f j := by
    rw [conv, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    exact (mul_sub _ _ _).symm
  rw [he, show n+1=K+(n+1-K) by omega, sum_range_add]
  exact (abs_add_le _ _).trans (add_le_add hp ht)
theorem Converges.conv_step {m : ℕ} (hm : 0 < m)
    {a : ℕ → ℝ} {L E : ℝ} (ha : ∀ n, |a n| ≤ 1)
    (hl : Converges a L) (he : Converges (fun n => ∑ j ∈ range n, coeff m j) E) :
    Converges (conv m a) (E*L) := by
  intro ε hε
  obtain ⟨N,hN⟩ := hl (ε/8) (by positivity)
  obtain ⟨M,hM⟩ := he (ε/8) (by positivity)
  obtain ⟨K,hK⟩ := exists_nat_gt (8/ε)
  have hk : (0:ℝ) < K := (by positivity : (0:ℝ) < 8/ε).trans hK
  have hk' : 4/(K:ℝ) < ε/2 := by
    rw [div_lt_iff₀ hk]
    linarith [(div_lt_iff₀ hε).mp hK]
  refine ⟨M+N+m*K,fun n hn => ?_⟩
  have hb := hl.abs_le_one ha
  have hc := conv_approx hm ha hb (by positivity) hN (by exact_mod_cast hk : 0 < K)
    n (by omega)
  apply (abs_sub_le _ ((∑ j ∈ range (n+1), coeff m j)*L) _).trans
  rw [← sub_mul, abs_mul]
  have hx := mul_le_mul (hM (n+1) (by omega)) hb (abs_nonneg _) (by positivity)
  dsimp at hx
  linarith
def value (E : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | m+1 => E (m+1) * value E m
def Calibrated (E : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → Converges (fun n => ∑ j ∈ range n, coeff m j) (E m)
theorem family_limit {E : ℕ → ℝ} (he : Calibrated E) (m : ℕ) :
    Converges (family m) (value E m) := by
  induction m with
  | zero =>
    intro ε hε
    exact ⟨0,fun n _ => by simpa [family,value] using hε.le⟩
  | succ m ih =>
    exact Converges.conv_step (Nat.succ_pos m) (family_law m).abs_le_one ih (he _ (Nat.succ_pos m))
def EulerValue (κ : ℝ) : Prop :=
  ∃ E : ℕ → ℝ, Calibrated E ∧ Converges (fun m => (m:ℝ)*value E m) κ
theorem approaches {w V : ℝ → ℝ} (cw : Control w V) {κ : ℝ} (hc : EulerValue κ)
    (x ε : ℝ) (hε : 0 < ε) : ∃ t, x ≤ t ∧ |w t - κ| ≤ ε := by
  obtain ⟨E,he,hk⟩ := hc
  obtain ⟨M,hM⟩ := hk (ε/3) (by positivity)
  obtain ⟨k,hk'⟩ := exists_nat_gt (3/ε)
  let m := k+M
  have hmk : (3:ℝ)/ε < m := hk'.trans_le (by exact_mod_cast Nat.le_add_right k M)
  have hr : (0:ℝ) < m := (by positivity : (0:ℝ) < 3/ε).trans hmk
  have hm : 0 < m := by exact_mod_cast hr
  have hs : 1/(m:ℝ) < ε/3 := by
    rw [div_lt_iff₀ hr]
    linarith [(div_lt_iff₀ hε).mp hmk]
  obtain ⟨N,hN⟩ := family_limit he m (ε/3/m) (by positivity)
  obtain ⟨r,hr'⟩ := exists_nat_gt (x*m)
  let n := N+r
  have hx : x ≤ grid m (n+1) := by
    have ha : x*(m:ℝ) < ((n+1:ℕ):ℝ) := hr'.trans_le (by exact_mod_cast (show r ≤ n+1 by unfold n; omega))
    have hh := (lt_div_iff₀ hr).mpr ha
    unfold grid
    linarith
  refine ⟨grid m (n+1),hx,?_⟩
  have hd := uniform_mesh cw hm ((family_law m).scaled hm) n
  rw [abs_sub_comm] at hd
  have hf := hN (m+n+1) (by unfold n; omega)
  have hg : |(m:ℝ)*family m (m+n+1) - (m:ℝ)*value E m| ≤ ε/3 := by
    rw [← mul_sub, abs_mul, abs_of_pos hr, mul_comm]
    exact (le_div_iff₀ hr).mp hf
  have hp := hM m (by unfold m; omega)
  dsimp at hp hd
  apply (abs_sub_le _ ((m:ℝ)*family m (m+n+1)) _).trans
  have ht := abs_sub_le ((m:ℝ)*family m (m+n+1)) ((m:ℝ)*value E m) κ
  linarith
theorem buchstab_bound {w V : ℝ → ℝ} (cw : Control w V)
    {κ : ℝ} (hc : EulerValue κ) {x : ℝ} (hx : 1 ≤ x) :
    |w x - κ| ≤ 1 - V x := by
  by_contra! h
  obtain ⟨t,ht,hh⟩ := approaches cw hc x ((|w x - κ| - (1-V x))/2) (by linarith)
  have hp := cw.varies x t hx ht
  have hb := cw.budget t (hx.trans ht)
  linarith [abs_sub_le (w x) (w t) κ]
end
end Erdos708.Buchstab
end

-- BuchstabVariation.lean
section
namespace Erdos708.Buchstab
noncomputable section
structure Equation (w : ℝ → ℝ) : Prop where
  initial : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → t*w t = 1
  secant : ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    ∃ z : ℝ, u-1 ≤ z ∧ z ≤ v-1 ∧ v*w v - u*w u = (v-u)*w z
namespace Equation
variable {w : ℝ → ℝ} (hw : Equation w)
include hw
theorem propagate {a c r : ℝ} (ha : 1 ≤ a)
    (band : ∀ x, a ≤ x → x ≤ a+1 → |w x-c| ≤ r)
    {x : ℝ} (hx : a ≤ x) : |w x-c| ≤ r := by
  have go : ∀ n : ℕ, ∀ t : ℝ, a ≤ t → t ≤ a+1+n → |w t-c| ≤ r := by
    intro n
    induction n with
    | zero => simpa using band
    | succ n ih =>
      intro t ht ht'
      let u := a+1+n
      by_cases htu : t ≤ u
      · exact ih t ht htu
      have hu : 2 ≤ u := by unfold u; linarith [(Nat.cast_nonneg (α:=ℝ) n)]
      obtain ⟨z,hz,hz',he⟩ := hw.secant u t hu (le_of_not_ge htu)
      have hb := ih u (by unfold u; linarith [(Nat.cast_nonneg (α:=ℝ) n)]) le_rfl
      have hb' := ih z (by unfold u at hz; linarith [(Nat.cast_nonneg (α:=ℝ) n)])
        (by push_cast at ht'; linarith)
      apply le_of_mul_le_mul_left _ (by linarith : 0 < t)
      have hc : t*(w t-c) = u*(w u-c) + (t-u)*(w z-c) := by linarith
      rw [← abs_of_pos (by linarith : 0 < t), ← abs_mul, abs_of_pos (by linarith : 0 < t), hc]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < u), abs_of_pos (by linarith : 0 < t-u)]
      apply (add_le_add (mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ u))
        (mul_le_mul_of_nonneg_left hb' (by linarith : 0 ≤ t-u))).trans
      exact le_of_eq (by ring)
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact go n x hx (by linarith)
theorem shrink {a c r : ℝ} (ha : 1 ≤ a)
    (band : ∀ x, a ≤ x → |w x-c| ≤ r) (x : ℝ) (hx : a+1 ≤ x) :
    |w x - (w (a+1)+c)/2| ≤ r/2 := by
  apply hw.propagate (by linarith : 1 ≤ a+1) _ hx
  intro t ht ht'
  obtain ⟨z,hz,_,he⟩ := hw.secant (a+1) t (by linarith) ht
  have hc : t*(w t - (w (a+1)+c)/2) =
      (a+1-t/2)*(w (a+1)-c) + (t-(a+1))*(w z-c) := by linarith
  have hu := band (a+1) (by linarith)
  have hv := band z (by linarith)
  have hp : 0 < t := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, hc]
  apply (abs_add_le _ _).trans
  have h1 : 0 ≤ a+1-t/2 := by linarith
  have h2 : 0 ≤ t-(a+1) := by linarith
  rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
  apply (add_le_add (mul_le_mul_of_nonneg_left hu h1)
    (mul_le_mul_of_nonneg_left hv h2)).trans
  exact le_of_eq (by ring)
theorem initial_band (x : ℝ) (hx : 1 ≤ x) : |w x-3/4| ≤ 1/4 := by
  apply hw.propagate (a:=1) le_rfl _ hx
  intro t ht ht'
  have he := hw.initial t ht (by linarith)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (by linarith : 0 < t) <;> linarith
theorem dyadic {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : ℝ, ∀ x, (n:ℝ) ≤ x → |w x-c| ≤ (1/2:ℝ)^n / 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨3/4,fun x hx => ?_⟩
    norm_num at hx ⊢
    exact hw.initial_band x hx
  | succ n hn ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨(w (n+1)+c)/2,fun x hx => ?_⟩
    push_cast at hx
    rw [pow_succ]
    linarith [hw.shrink (by exact_mod_cast hn : (1:ℝ) ≤ n) hc x hx]
theorem diameter {n : ℕ} (hn : 1 ≤ n)
    {x y : ℝ} (hx : (n:ℝ) ≤ x) (hy : (n:ℝ) ≤ y) :
    |w x-w y| ≤ (1/2:ℝ)^n := by
  obtain ⟨c,hc⟩ := hw.dyadic hn
  have hy' := hc y hy
  rw [abs_sub_comm] at hy'
  linarith [abs_sub_le (w x) c (w y), hc x hx]
theorem increment {k : ℕ} (hk : 1 ≤ k) {u v : ℝ}
    (hu : (k:ℝ)+1 ≤ u) (hv : u ≤ v) :
    |w u-w v| ≤ (v-u)*(1/2:ℝ)^(k+1) := by
  have h2 : 2 ≤ u := by linarith [(by exact_mod_cast hk : (1:ℝ) ≤ k)]
  obtain ⟨z,hz,_,he⟩ := hw.secant u v h2 hv
  have hp : 0 < v := by linarith
  have hd := hw.diameter hk (x:=u) (y:=z) (by linarith) (by linarith)
  have hc : v*(w u-w v) = (v-u)*(w u-w z) := by linarith
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, hc, abs_mul, abs_of_nonneg (sub_nonneg.mpr hv)]
  apply (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hv)).trans
  rw [pow_succ]
  have h := mul_le_mul_of_nonneg_right (show 2 ≤ v by linarith)
    (mul_nonneg (sub_nonneg.mpr hv) (by positivity : (0:ℝ) ≤ (1/2:ℝ)^k))
  linarith
omit hw in
def cost (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 2 then 1 - w x else
    1 - (2 - (x-(⌊x⌋₊:ℝ))) * (1/2:ℝ)^⌊x⌋₊
theorem cost_cell {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : (n:ℝ) ≤ x) (hx' : x ≤ (n:ℝ)+1) :
    cost w x = 1 - (2 - (x-n))*(1/2:ℝ)^n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold cost
  split
  next h =>
    have h2 : n = 2 := by exact_mod_cast (show (n:ℝ) = 2 by linarith)
    rw [h2, show x = 2 by linarith]
    norm_num
    linarith [hw.initial 2 (by norm_num) le_rfl]
  next h =>
    rcases hx'.eq_or_lt with he|hl
    · have hfloor : ⌊x⌋₊ = n+1 := by
        rw [Nat.floor_eq_iff (by linarith)]
        push_cast
        constructor <;> linarith
      rw [hfloor, pow_succ]
      push_cast
      rw [he]
      ring
    · rw [(Nat.floor_eq_iff (by linarith)).mpr ⟨hx,hl⟩]
theorem cost_local {n : ℕ} (hn : 1 ≤ n) {u v : ℝ}
    (hu : (n:ℝ) ≤ u) (huv : u ≤ v) (hv : v ≤ (n:ℝ)+1) :
    |w u - w v| ≤ cost w v - cost w u := by
  rcases hn.eq_or_lt with he|hl
  · subst n
    norm_num at hu hv
    have hb := hw.initial_band v (hu.trans huv)
    have h1 := hw.initial u hu (by linarith)
    have h2 := hw.initial v (by linarith) hv
    have hm : w v ≤ w u := by
      apply le_of_mul_le_mul_left _ (by linarith : 0 < u)
      have hp : 0 ≤ w v := by linarith [(abs_le.mp hb).1]
      linarith [mul_le_mul_of_nonneg_right huv hp]
    rw [abs_of_nonneg (sub_nonneg.mpr hm), cost, cost, ite_eq_left hv, ite_eq_left (huv.trans hv)]
    linarith
  · rw [hw.cost_cell hl (hu.trans huv) hv, hw.cost_cell hl hu (huv.trans hv)]
    cases n with
    | zero => omega
    | succ k =>
      have hk : 1 ≤ k := by omega
      push_cast at hu
      apply (hw.increment hk hu huv).trans
      exact le_of_eq (by ring)
theorem cost_interval {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    |w u - w v| ≤ cost w v - cost w u := by
  have go : ∀ n : ℕ, ∀ y : ℝ, u ≤ y → y ≤ (n:ℝ)+1 →
      |w u - w y| ≤ cost w y - cost w u := by
    intro n
    induction n with
    | zero =>
      intro y hy hy'
      apply hw.cost_local (n:=1) le_rfl (by simpa) hy
      norm_num at hy' ⊢
      linarith
    | succ n ih =>
      intro y hy hy'
      by_cases h : ((n+1:ℕ):ℝ) ≤ u
      · exact hw.cost_local (Nat.succ_pos _) h hy hy'
      by_cases h1 : y ≤ ((n+1:ℕ):ℝ)
      · exact ih y hy (by push_cast at h1; exact h1)
      have h2 := ih ((n+1:ℕ):ℝ) (by linarith) (by push_cast; exact le_rfl)
      have h3 := hw.cost_local (Nat.succ_pos n) le_rfl (le_of_not_ge h1) hy'
      apply (abs_sub_le _ (w ((n+1:ℕ):ℝ)) _).trans
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt v
  exact go n v huv (by linarith)
theorem control : Control w (cost w) where
  initial := hw.initial
  bounded x hx := by
    obtain ⟨h,h'⟩ := abs_le.mp (hw.initial_band x hx)
    rw [abs_le]
    constructor <;> linarith
  nonneg x hx := by
    have h := hw.cost_interval (u:=1) le_rfl hx
    have h0 : cost w 1 = 0 := by
      unfold cost
      rw [ite_eq_left (by norm_num : (1:ℝ) ≤ 2)]
      linarith [hw.initial 1 le_rfl (by norm_num)]
    linarith [abs_nonneg (w 1 - w x)]
  budget x hx := by
    unfold cost
    split
    · linarith [(abs_le.mp (hw.initial_band x hx)).1]
    · have hp : 0 ≤ 2 - (x-(⌊x⌋₊:ℝ)) := by linarith [Nat.lt_floor_add_one x]
      exact sub_le_self _ (mul_nonneg hp (by positivity))
  varies _ _ := hw.cost_interval
  secant u v hu hv := by
    obtain ⟨z,hz,hz',he⟩ := hw.secant (u+1) (v+1) (by linarith) (by linarith)
    refine ⟨z, by linarith, by linarith, ?_⟩
    unfold prim
    linarith
theorem euler_ray {κ : ℝ} (hc : EulerValue κ) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : (n:ℝ) ≤ x) : |w x - κ| ≤ (1/2:ℝ)^n := by
  by_contra! h
  obtain ⟨t,ht,hh⟩ := approaches hw.control hc x ((|w x-κ|-(1/2:ℝ)^n)/2) (by linarith)
  linarith [hw.diameter hn hx (hx.trans ht), abs_sub_le (w x) (w t) κ]
end Equation
end
end Erdos708.Buchstab
end

-- BuchstabSystem.lean
section
namespace Erdos708.ProductClock
open Erdos708.Buchstab
noncomputable section
def mass (g f : ℝ → ℝ) (t : ℝ) : ℝ := t*(g t+f t)
def centered (g f : ℝ → ℝ) (κ t : ℝ) : ℝ := κ - (g t-f t)/2
structure Equations (g f : ℝ → ℝ) (κ : ℝ) : Prop where
  lower : ∀ t : ℝ, t ≤ 2 → g t = κ
  upper : ∀ t : ℝ, 19/20 ≤ t → t ≤ 3 → f t + κ = 2/t
  step : ∀ i u v, leftEnd i ≤ u → u ≤ v →
    ∃ z, u-1 ≤ z ∧ z ≤ v-1 ∧
      u*level g f i u - v*level g f i v = (v-u)*level g f (!i) z
  total : ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    ∃ z, u-1 ≤ z ∧ z ≤ v-1 ∧
      mass g f u - mass g f v = (v-u)*(g z+f z)
  average : ∀ t : ℝ, 2 ≤ t →
    ∃ z, t-1 < z ∧ z < t ∧ (t-1)*mass g f t = mass g f z
  difference : ∀ u v : ℝ, 2 ≤ u → u ≤ v →
    ∃ z, u-1 ≤ z ∧ z ≤ v-1 ∧
      v*centered g f κ v - u*centered g f κ u = (v-u)*centered g f κ z
namespace Equations
variable {g f : ℝ → ℝ} {κ : ℝ} (P : Equations g f κ)
include P
theorem initial_sum {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 2) :
    g t+f t = 2/t := by
  rw [P.lower t ht', add_comm]
  exact P.upper t (by linarith) (by linarith)
theorem buchstab : Equation (centered g f κ) where
  secant := P.difference
  initial t ht ht' := by
    have h : t*(g t+f t) = 2 := by
      rw [P.initial_sum ht ht', mul_div_cancel₀ _ (by linarith : t ≠ 0)]
    unfold centered
    rw [P.lower _ ht'] at h ⊢
    linarith
theorem constant_bounds (hc : EulerValue κ) : 1/2 ≤ κ ∧ κ ≤ 3/4 := by
  have h2 : centered g f κ (1+1) = 1/2 := by
    have h := P.buchstab.initial (1+1) (by norm_num) (by norm_num)
    norm_num at h ⊢
    linarith
  have h : ∀ ε : ℝ, 0 < ε → 1/2-ε ≤ κ ∧ κ ≤ 3/4+ε := by
    intro ε hε
    obtain ⟨t,ht,hk⟩ := approaches P.buchstab.control hc (1+1) ε hε
    have hs := P.buchstab.shrink (a:=1) le_rfl P.buchstab.initial_band t ht
    rw [h2, abs_le] at hs
    rw [abs_le] at hk
    constructor <;> linarith
  constructor
  · by_contra! h0
    linarith [(h ((1/2-κ)/2) (by linarith)).1]
  · by_contra! h0
    linarith [(h ((κ-3/4)/2) (by linarith)).2]
theorem mass_first {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ 2) : mass g f t = 2 := by
  rw [mass, P.initial_sum ht ht', mul_div_cancel₀ _ (by linarith : t ≠ 0)]
theorem sum_pos {t : ℝ} (ht : 1 ≤ t) : 0 < g t+f t := by
  have go : ∀ n : ℕ, ∀ x : ℝ, 1 ≤ x → x ≤ 2+n → 0 < g x+f x := by
    intro n
    induction n with
    | zero =>
      intro x hx hx'
      rw [P.initial_sum hx (by simpa using hx')]
      exact div_pos (by norm_num) (by linarith)
    | succ n ih =>
      intro x hx hx'
      by_cases h0 : x ≤ 2+n
      · exact ih x hx h0
      push_cast at hx'
      have h2 : 2 ≤ x := by linarith [(Nat.cast_nonneg (α:=ℝ) n)]
      obtain ⟨z,hz,hz',he⟩ := P.average x h2
      by_contra! he0
      have hneg : mass g f x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) he0
      have hle : mass g f z ≤ mass g f x := by
        rw [← he]
        linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ x-2) hneg]
      by_cases h1 : z ≤ 2+n
      · have hpos : 0 < mass g f z := mul_pos (by linarith) (ih z (by linarith) h1)
        linarith
      · obtain ⟨r,hr,hr',hf⟩ := P.total z x (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]) hz'.le
        have hpos := ih r (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]) (by linarith)
        linarith [mul_pos (sub_pos.mpr hz') hpos]
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact go n t ht (by linarith)
theorem mass_mono {u v : ℝ} (hu : 1 ≤ u) (hv : u ≤ v) :
    mass g f v ≤ mass g f u := by
  have h : ∀ t, 2 ≤ t → t ≤ v → mass g f v ≤ mass g f t := by
    intro t ht ht'
    obtain ⟨z,hz,_,he⟩ := P.total t v ht ht'
    exact sub_nonneg.mp (he.symm ▸ mul_nonneg (sub_nonneg.mpr ht') (P.sum_pos (by linarith : 1 ≤ z)).le)
  rcases le_total 2 u with he|he
  · exact h u he hv
  rw [P.mass_first hu he]
  rcases le_total 2 v with he'|he'
  · simpa [P.mass_first (by norm_num : (1:ℝ) ≤ 2) le_rfl] using h 2 le_rfl he'
  · exact le_of_eq (P.mass_first (hu.trans hv) he')
theorem tail {t : ℝ} (ht : 2 ≤ t) : t*(g t+f t) ≤ g (t-1)+f (t-1) := by
  obtain ⟨z,hz,_,he⟩ := P.average t ht
  change mass g f t ≤ _
  apply le_of_mul_le_mul_left _ (by linarith : 0 < t-1)
  rw [he]
  exact P.mass_mono (by linarith) hz.le
omit P in
theorem half_power {n : ℕ} (hn : 3 ≤ n) : (n:ℝ)^2 * (1/2:ℝ)^n ≤ 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    have h : ((n:ℝ)+1)^2 ≤ 2*(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-3)]
    push_cast
    rw [pow_succ (1/2:ℝ)]
    linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (1/2:ℝ)^n)]
theorem near_nonnegative (hc : EulerValue κ) (i : Bool) {x ε : ℝ} (hx : 2 ≤ x) (hε : 0 < ε) :
    ∃ v : ℝ, x ≤ v ∧ -ε < v*level g f i v := by
  obtain ⟨n,hn⟩ := exists_nat_gt (x+3+2/ε)
  have h0 : 0 < 2/ε := by positivity
  have h3 : 3 ≤ n := by exact_mod_cast (show (3:ℝ) ≤ n by linarith)
  have hp : (0:ℝ) < n := by linarith
  have he : (n:ℝ)*(1/2:ℝ)^n < ε := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith [half_power h3, (div_lt_iff₀ hε).mp (show 2/ε < n by linarith)]
  have ha := abs_le.mp (P.buchstab.euler_ray hc (by omega : 1 ≤ n) le_rfl)
  unfold centered at ha
  have hs := P.sum_pos (by linarith : (1:ℝ) ≤ n)
  have hb : -(1/2:ℝ)^n ≤ level g f i n := by
    cases i <;> simp only [level, Bool.false_eq_true, ite_false, ite_true] <;> linarith
  refine ⟨n,by linarith,?_⟩
  linarith [mul_le_mul_of_nonneg_left hb hp.le]
theorem opp_positive {i : Bool} {t : ℝ} (ht : 1 ≤ t) (h : level g f i t ≤ 0) :
    0 < level g f (!i) t := by
  have hs := P.sum_pos ht
  cases i <;> simp [level] at h ⊢ <;> linarith
theorem no_zero (hc : EulerValue κ) (i : Bool) (t : ℝ) (ht : 2 ≤ t)
    (hprev : ∀ y, t-1 ≤ y → y ≤ t → 0 < level g f (!i) y) :
    0 < level g f i t := by
  by_contra! h0
  have hs : leftEnd i ≤ t := by cases i <;> norm_num [leftEnd] <;> linarith
  have hneg : t*level g f i t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h0
  have go : ∀ n : ℕ, ∀ y : ℝ, t-1 ≤ y → y ≤ t+n → 0 < level g f (!i) y := by
    intro n
    induction n with
    | zero => simpa using hprev
    | succ n ih =>
      intro y hy hy'
      push_cast at hy'
      rcases le_total y t with h|h
      · exact hprev y hy h
      obtain ⟨z,hz,hz',he⟩ := P.step i t y hs h
      have hz0 := ih z hz (by linarith)
      apply P.opp_positive (by linarith)
      apply le_of_mul_le_mul_left _ (by linarith : 0 < y)
      linarith [mul_nonneg (sub_nonneg.mpr h) hz0.le]
  have hall : ∀ z : ℝ, t-1 ≤ z → 0 < level g f (!i) z := by
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt z
    exact go n z hz (by linarith)
  obtain ⟨z,hz,_,he⟩ := P.step i t (t+1) hs (by linarith)
  have he' : (t+1)*level g f i (t+1) < 0 := by linarith [hall z hz]
  obtain ⟨v,hv,hv'⟩ := P.near_nonnegative hc i (x:=t+1)
    (by linarith) (neg_pos.mpr he')
  obtain ⟨u,hu,_,hu'⟩ := P.step i (t+1) v (by linarith) hv
  linarith [mul_nonneg (sub_nonneg.mpr hv) (hall u (by linarith)).le]
theorem positive (hc : EulerValue κ) (i : Bool) (t : ℝ)
    (ht : 19/20 ≤ t) : 0 < level g f i t := by
  have go : ∀ n : ℕ, ∀ j : Bool, ∀ x : ℝ, 19/20 ≤ x → x ≤ 2+n →
      0 < level g f j x := by
    intro n
    induction n with
    | zero =>
      intro j x hx hx'
      have hx2 : x ≤ 2 := by simpa using hx'
      obtain ⟨h1,h2⟩ := P.constant_bounds hc
      cases j
      · change 0 < g x
        rw [P.lower x hx2]
        linarith
      · change 0 < f x
        have h := P.upper x hx (by linarith)
        have hu : 1 ≤ 2/x := (one_le_div (by linarith : 0 < x)).mpr hx2
        linarith
    | succ n ih =>
      intro j x hx hx'
      push_cast at hx'
      by_cases h : x ≤ 2+n
      · exact ih j x hx h
      have h2 : 2 ≤ x := by linarith [(Nat.cast_nonneg (α:=ℝ) n)]
      by_contra! hfail
      apply (not_lt_of_ge hfail)
      apply P.no_zero hc j x h2
      intro y hy hy'
      by_cases hl : y ≤ 2+n
      · exact ih (!j) y (by linarith) hl
      by_contra! hf
      have hyp : 0 < y := by linarith
      have hu : leftEnd (!j) ≤ y := by
        cases j <;> norm_num [leftEnd] <;> linarith [(Nat.cast_nonneg (α:=ℝ) n)]
      obtain ⟨r,hr,hr',he'⟩ := P.step (!j) y x hu hy'
      have hr0 := ih (!(!j)) r (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]) (by linarith)
      have hs : level g f (!j) x ≤ 0 := by
        apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
        linarith [mul_nonpos_of_nonneg_of_nonpos hyp.le hf, mul_nonneg (sub_nonneg.mpr hy') hr0.le]
      have hx0 := P.opp_positive (by linarith : 1 ≤ x) hs
      rw [Bool.not_not] at hx0
      exact (not_lt_of_ge hfail) hx0
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact go n i t ht (by linarith)
end Equations
end
end Erdos708.ProductClock
end

-- BuchstabDelay.lean
section
namespace Erdos708.ProductClock
open Erdos708.Buchstab
noncomputable section
namespace Equations
variable {g f : ℝ → ℝ} {κ : ℝ} (P : Equations g f κ) (hc : EulerValue κ)
include P hc
theorem low_pos (t : ℝ) : 0 < g t := by
  by_cases h : t ≤ 2
  · rw [P.lower _ h]
    linarith [(P.constant_bounds hc).1]
  · exact P.positive hc false _ (by linarith)
theorem active_pos {i : Bool} {t : ℝ} (ht : leftEnd i ≤ t) :
    0 < level g f i t := by
  apply P.positive hc
  cases i
  · change 2 ≤ t at ht
    linarith
  · exact ht
theorem opposite_pos {i : Bool} {t z : ℝ} (ht : leftEnd i ≤ t) (hz : t-1 ≤ z) :
    0 < level g f (!i) z := by
  cases i
  · change 2 ≤ t at ht
    exact P.positive hc true _ (by linarith)
  · exact P.low_pos hc _
theorem active_mono {i : Bool} {u v : ℝ} (hu : leftEnd i ≤ u) (hv : u ≤ v) :
    level g f i v ≤ level g f i u := by
  obtain ⟨z,hz,_,he⟩ := P.step i u v hu hv
  apply le_of_mul_le_mul_left _ ((left_pos i).trans_le hu)
  have hp := P.opposite_pos hc hu hz
  have hq := P.active_pos hc (hu.trans hv)
  linarith [mul_nonneg (sub_nonneg.mpr hv) hp.le, mul_le_mul_of_nonneg_right hv hq.le]
theorem low_mono (u v : ℝ) (hv : u ≤ v) : g v ≤ g u := by
  rcases le_total 2 u with hu|hu
  · exact P.active_mono hc (i:=false) hu hv
  rcases le_total 2 v with hh|hh
  · rw [P.lower u hu, ← P.lower 2 le_rfl]
    exact P.active_mono hc (i:=false) le_rfl hh
  · exact le_of_eq ((P.lower v hh).trans (P.lower u hu).symm)
theorem slope_positive {i : Bool} {t : ℝ} (ht : leftEnd i ≤ t) :
    0 < slope g f i t := by
  rw [slope_eq ht]
  exact div_pos (add_pos (P.active_pos hc ht) (P.opposite_pos hc ht le_rfl))
    ((left_pos i).trans_le ht)
theorem support_line (i : Bool) (u v : ℝ) (hu : leftEnd i ≤ u) (hv : u ≤ v) :
    level g f i u ≤ level g f i v + (v-u)*slope g f i u := by
  obtain ⟨z,hz,_,he⟩ := P.step i u v hu hv
  have hop : level g f (!i) z ≤ level g f (!i) (u-1) := by
    cases i
    · change 2 ≤ u at hu
      exact P.active_mono hc (i:=true) (by change 19/20 ≤ u-1; linarith) hz
    · exact P.low_mono hc _ _ hz
  have hp := (left_pos i).trans_le hu
  have hs : u*slope g f i u = level g f i u + level g f (!i) (u-1) := by
    rw [slope_eq hu, mul_div_cancel₀ _ hp.ne']
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, mul_left_comm u (v-u), hs]
  linarith [mul_le_mul_of_nonneg_left hop (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_left (P.active_mono hc hu hv) (sub_nonneg.mpr hv)]
theorem opposite_support (i : Bool) (t : ℝ) (ht : leftEnd i ≤ t) :
    ∃ L : ℝ, 0 < L ∧ ∀ z : ℝ, t-1 ≤ z →
      level g f (!i) (t-1) ≤ level g f (!i) z + (z-(t-1))*L := by
  rcases le_total (leftEnd (!i)) (t-1) with h|h
  · exact ⟨_, P.slope_positive hc h, fun z hz => P.support_line hc _ _ z h hz⟩
  cases i
  · change 2 ≤ t at ht
    change t-1 ≤ 19/20 at h
    linarith
  · change t-1 ≤ 2 at h
    have hp := P.slope_positive hc (i:=false) (t:=2) le_rfl
    refine ⟨_,hp,fun z hz => ?_⟩
    change g (t-1) ≤ g z + (z-(t-1))*slope g f false 2
    rw [P.lower _ h]
    rcases le_total 2 z with he|he
    · have hs : g 2 ≤ g z+(z-2)*slope g f false 2 :=
        P.support_line hc false 2 z le_rfl he
      rw [P.lower _ le_rfl] at hs
      linarith [mul_le_mul_of_nonneg_right h hp.le]
    · rw [P.lower _ he]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hz) hp.le)
theorem right_falls (i : Bool) (t : ℝ) (ht : leftEnd i ≤ t) :
    falls (level g f i) t (slope g f i t) := by
  obtain ⟨L,hL,hs⟩ := P.opposite_support hc i t ht
  have hp := (left_pos i).trans_le ht
  have hm := P.slope_positive hc ht
  have he : t*slope g f i t = level g f i t + level g f (!i) (t-1) := by
    rw [slope_eq ht, mul_div_cancel₀ _ hp.ne']
  intro ε hε
  refine ⟨t*ε/(slope g f i t + L),by positivity,?_⟩
  intro u hue
  obtain ⟨hu,heps⟩ := hue
  have hd := (lt_div_iff₀ (add_pos hm hL)).mp (sub_lt_iff_lt_add'.mpr heps)
  obtain ⟨z,hz,hz',hsec⟩ := P.step i t u ht hu.le
  have ha : u*(slope g f i t - ε) ≤ level g f i t + level g f (!i) z := by
    linarith [hs z hz, mul_le_mul_of_nonneg_right hz' hL.le,
      mul_le_mul_of_nonneg_right hu.le hε.le]
  apply le_of_mul_le_mul_left _ (hp.trans hu)
  linarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hu.le)]
theorem delay : Delay g f where
  lower_pos := P.low_pos hc
  upper_pos t ht := P.positive hc true t ht
  lower_mono := P.low_mono hc
  upper_mono _ _ ht hu := P.active_mono hc (i:=true) ht hu
  cap t ht := (P.lower t ht).trans (P.lower 2 le_rfl).symm
  first t ht hu := by rw [P.lower _ (by linarith), P.upper t ht hu]
  slope_two := by
    have h := P.upper 1 (by norm_num) (by norm_num)
    rw [P.lower 2 le_rfl]
    linarith
  right := P.right_falls hc
  support := P.support_line hc
  tail _ ht := P.tail ht
end Equations
end
end Erdos708.ProductClock
end

-- BuchstabChord.lean
section
namespace Erdos708.ProductClock
open Erdos708.Buchstab
noncomputable section
namespace Equations
variable {g f : ℝ → ℝ} {κ : ℝ} (P : Equations g f κ) (hc : EulerValue κ)
include P hc
theorem slope_after_two (i : Bool) {x : ℝ} (hx : 2 ≤ x) :
    slope g f i x ≤ 1 := by
  have hd := P.delay hc
  cases i
  · exact (hd.slope_mono (i:=false) (t:=2) le_rfl hx).trans hd.slope_top.le
  · have hs : slope g f true 2 ≤ 1 := by
      rw [slope_eq (by change 19/20 ≤ (2:ℝ); norm_num : leftEnd true ≤ 2)]
      change (f 2+g (2-1))/2 ≤ 1
      rw [hd.first 2 (by norm_num) (by norm_num)]
      norm_num
    exact (hd.slope_mono (by change 19/20 ≤ (2:ℝ); norm_num : leftEnd true ≤ 2) hx).trans hs
theorem before_slope (i : Bool) {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    level g f i x - level g f i y ≤ 2*(y-x) := by
  have hd := P.delay hc
  cases i
  · change g x - g y ≤ _
    rcases le_total 2 x with h|h
    · have hs : g x ≤ g y + (y-x)*slope g f false x := hd.support false x y h hy
      linarith [mul_le_mul_of_nonneg_left (P.slope_after_two hc false h) (sub_nonneg.mpr hy)]
    rw [hd.cap x h]
    rcases le_total 2 y with h'|h'
    · have hs : g 2 ≤ g y + (y-2)*slope g f false 2 := hd.support false 2 y le_rfl h'
      rw [hd.slope_top] at hs
      linarith
    rw [hd.cap y h']
    linarith
  · have h1 : leftEnd true ≤ 1 := by norm_num [leftEnd]
    have hs1 : slope g f true 1 = 2 := by
      rw [slope_eq h1]
      change (f 1+g (1-1))/1 = 2
      rw [hd.first 1 (by norm_num) (by norm_num)]
      norm_num
    have hs := hd.support true x y (h1.trans hx) hy
    linarith [mul_le_mul_of_nonneg_left ((hd.slope_mono h1 hx).trans hs1.le) (sub_nonneg.mpr hy)]
omit P hc in
theorem left_two (i : Bool) : leftEnd i ≤ 2 := by cases i <;> norm_num [leftEnd]
theorem slopes_lip (i : Bool) {x y : ℝ} (hx : 2 ≤ x) (hy : x ≤ y) :
    slope g f i x - slope g f i y ≤ 2*(y-x) := by
  have hs (t : ℝ) (ht : 2 ≤ t) : t*slope g f i t = level g f i t + level g f (!i) (t-1) := by
    rw [slope_eq ((left_two i).trans ht), mul_div_cancel₀ _ (by linarith : t ≠ 0)]
  have hu := P.support_line hc i x y ((left_two i).trans hx) hy
  have hv := P.before_slope hc (!i) (x:=x-1) (y:=y-1) (by linarith) (by linarith)
  have hm := mul_le_mul_of_nonneg_left (P.slope_after_two hc i hx) (sub_nonneg.mpr hy)
  have hn := mul_le_mul_of_nonneg_left (P.slope_after_two hc i (hx.trans hy)) (sub_nonneg.mpr hy)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < x)
  linarith [hs x hx,hs y (hx.trans hy),mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hy)]
theorem reverse_line (i : Bool) {x y : ℝ} (hx : 2 ≤ x) (hy : x ≤ y) :
    (y-x)*slope g f i y ≤ level g f i x - level g f i y := by
  have h := (left_two i).trans hx
  obtain ⟨z,hz,hz',he⟩ := P.step i x y h hy
  have h1 := P.active_mono hc h hy
  have h2 : level g f (!i) (y-1) ≤ level g f (!i) z := by
    cases i
    · exact P.active_mono hc (i:=true) (by change 19/20 ≤ z; linarith) hz'
    · exact P.low_mono hc z _ hz'
  have hp : 0 < y := by linarith
  have hs : y*slope g f i y = level g f i y + level g f (!i) (y-1) := by
    rw [slope_eq (h.trans hy), mul_div_cancel₀ _ hp.ne']
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm y (y-x), hs]
  linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sub_nonneg.mpr hy)]
theorem chord_after (i : Bool) {a b t : ℝ} (ha : 2 ≤ a) (hat : a ≤ t) (htb : t ≤ b) :
    (b-a)*level g f i t ≤ (b-t)*level g f i a + (t-a)*level g f i b ∧
    (b-t)*level g f i a + (t-a)*level g f i b ≤
      (b-a)*level g f i t + 2*(b-a)*(b-t)*(t-a) := by
  have hs := P.support_line hc i a t ((left_two i).trans ha) hat
  have ht := P.support_line hc i t b ((left_two i).trans (ha.trans hat)) htb
  have hu := P.reverse_line hc i ha hat
  have hv := P.reverse_line hc i (ha.trans hat) htb
  have hm := P.slopes_lip hc i ha (hat.trans htb)
  have h1 := sub_nonneg.mpr hat
  have h2 := sub_nonneg.mpr htb
  constructor
  · linarith [mul_le_mul_of_nonneg_left hu h2, mul_le_mul_of_nonneg_left ht h1]
  · linarith [mul_le_mul_of_nonneg_left hs h2, mul_le_mul_of_nonneg_left hv h1,
      mul_le_mul_of_nonneg_left hm (mul_nonneg h2 h1)]
omit hc in
theorem chord_before (i : Bool) {a b t : ℝ} (ha : 1 ≤ a) (hb : b ≤ 2)
    (hat : a ≤ t) (htb : t ≤ b) :
    (b-a)*level g f i t ≤ (b-t)*level g f i a + (t-a)*level g f i b ∧
    (b-t)*level g f i a + (t-a)*level g f i b ≤
      (b-a)*level g f i t + 2*(b-a)*(b-t)*(t-a) := by
  have h0 := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hat.trans htb)) (sub_nonneg.mpr htb))
    (sub_nonneg.mpr hat)
  cases i
  · simp only [level, Bool.false_eq_true, ite_false, P.lower a ((hat.trans htb).trans hb),
      P.lower t (htb.trans hb), P.lower b hb]
    constructor <;> linarith
  · have hf (u : ℝ) (hu : a ≤ u) (hu' : u ≤ b) : f u = 2/u - κ := by
      linarith [P.upper u (by linarith) (by linarith)]
    have ah : 0 < a := by linarith
    have th : 0 < t := by linarith
    have bh : 0 < b := by linarith
    have h1 : 1 ≤ a*t*b :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha (ha.trans hat))
        ((ha.trans hat).trans htb)
    have he : (b-t)*f a+(t-a)*f b-(b-a)*f t = 2*(b-a)*(b-t)*(t-a)/(a*t*b) := by
      rw [hf a le_rfl (hat.trans htb), hf b (hat.trans htb) le_rfl, hf t hat htb]
      field_simp
      ring
    have hp : 0 ≤ 2*(b-a)*(b-t)*(t-a) := by linarith
    simp only [level, ite_true]
    constructor
    · linarith [div_nonneg hp (by linarith : 0 ≤ a*t*b)]
    · linarith [div_le_self hp h1]
theorem midpoint (i : Bool) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hcell : b ≤ 2 ∨ 2 ≤ a) :
    0 ≤ level g f i a + level g f i b - 2 * level g f i ((a+b)/2) ∧
    level g f i a + level g f i b - 2 * level g f i ((a+b)/2) ≤ (b-a)^2 := by
  rcases hab.eq_or_lt with he|hl
  · rw [he,show (b+b)/2 = b by ring]
    constructor <;> linarith
  have hat : a ≤ (a+b)/2 := by linarith
  have htb : (a+b)/2 ≤ b := by linarith
  have hs := hcell.elim (fun h => P.chord_before i ha h hat htb)
    (fun h => P.chord_after hc i h hat htb)
  constructor <;> apply le_of_mul_le_mul_left _ (sub_pos.mpr hl) <;> linarith
end Equations
end
end Erdos708.ProductClock
end

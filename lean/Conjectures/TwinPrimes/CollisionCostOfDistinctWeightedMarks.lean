import Mathlib

/-!
# 非负实权的碰撞界

入口为 SmoothTriples.Collision.collision_bounds，参数依次为有限集 s、权函数 w、
在 s 上的非负性证明 hw 和自然数 j。结论对所有 j 成立，指数中的减法为自然数减法。
gap_zero 和 gap_one 给出低阶等式，无需非负性。recurrence 给出精确的子集递推。
E 使用 powersetCard，B 与 J 分别为权和与平方和。展开这三个定义即可对接有限和。
-/

namespace SmoothTriples.Collision

open Finset

variable {α : Type*} (s : Finset α) (w : α → ℝ)

def B : ℝ := ∑ a ∈ s, w a

def J : ℝ := ∑ a ∈ s, w a ^ 2

def E (j : ℕ) : ℝ := ∑ t ∈ powersetCard j s, ∏ a ∈ t, w a

theorem E_zero : E s w 0 = 1 := by
  simp [E, powersetCard_zero]

section Counting

variable [DecidableEq α]

/-- 添入指定元素，得到恰好包含该元素的全部指定大小的子集。 -/
theorem marked_sum {a : α} (ha : a ∈ s) (k : ℕ) :
    w a * E (s.erase a) w k =
      ∑ t ∈ (powersetCard (k + 1) s).filter (fun t => a ∈ t), ∏ x ∈ t, w x := by
  unfold E
  rw [mul_sum]
  have avoid : ∀ t ∈ powersetCard k (s.erase a), a ∉ t := by
    intro t ht hat
    exact (mem_erase.mp ((mem_powersetCard.mp ht).1 hat)).1 rfl
  refine sum_bij (fun t _ => insert a t) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, mem_insert_self _ _⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxt
      · exact ha
      · exact (mem_erase.mp (hsub hxt)).2
    · rw [card_insert_of_notMem (avoid t ht), hcard]
  · intro t ht u hu heq
    have h := congrArg (fun v : Finset α => v.erase a) heq
    simpa only [erase_insert (avoid t ht), erase_insert (avoid u hu)] using h
  · intro t ht
    obtain ⟨hts, hat⟩ := mem_filter.mp ht
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hts
    refine ⟨t.erase a, mem_powersetCard.mpr ⟨?_, ?_⟩, insert_erase hat⟩
    · intro x hx
      obtain ⟨hne, hxt⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨hne, hsub hxt⟩
    · rw [card_erase_of_mem hat, hcard, Nat.add_sub_cancel]
  · intro t ht
    exact (prod_insert (avoid t ht)).symm

/-- 每个大小为 k+1 的子集有 k+1 种标记方式。 -/
theorem count_marked (k : ℕ) :
    ∑ a ∈ s, w a * E (s.erase a) w k =
      ((k + 1 : ℕ) : ℝ) * E s w (k + 1) := by
  calc
    _ = ∑ a ∈ s, ∑ t ∈ powersetCard (k + 1) s,
        if a ∈ t then ∏ x ∈ t, w x else 0 := by
      refine sum_congr rfl ?_
      intro a ha
      rw [marked_sum s w ha k, sum_filter]
    _ = _ := by
      unfold E
      rw [sum_comm, mul_sum]
      refine sum_congr rfl ?_
      intro t ht
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
      have hf : s.filter (fun a => a ∈ t) = t := by
        ext a
        rw [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
      rw [← sum_filter, hf, sum_const, nsmul_eq_mul, hcard]

theorem E_split {a : α} (ha : a ∈ s) (k : ℕ) :
    E s w (k + 1) = E (s.erase a) w (k + 1) + w a * E (s.erase a) w k := by
  have hf : (powersetCard (k + 1) s).filter (fun t => a ∉ t) =
      powersetCard (k + 1) (s.erase a) := by
    ext t
    rw [mem_filter, mem_powersetCard, mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hnot⟩
      refine ⟨?_, hcard⟩
      intro x hx
      exact mem_erase.mpr ⟨fun heq => hnot (heq ▸ hx), hsub hx⟩
    · rintro ⟨hsub, hcard⟩
      refine ⟨⟨?_, hcard⟩, ?_⟩
      · intro x hx
        exact (mem_erase.mp (hsub hx)).2
      · intro hat
        exact (mem_erase.mp (hsub hat)).1 rfl
  rw [add_comm (E (s.erase a) w (k + 1)), marked_sum s w ha k]
  unfold E
  rw [← hf, sum_filter_add_sum_filter_not]

/-- 公式 (14)，将重复选中 a 的项恰好分离出来。 -/
theorem recurrence (k : ℕ) :
    B s w * E s w (k + 1) - ((k + 2 : ℕ) : ℝ) * E s w (k + 2) =
      ∑ a ∈ s, w a ^ 2 * E (s.erase a) w k := by
  have hc : ∑ a ∈ s, w a * E (s.erase a) w (k + 1) =
      ((k + 2 : ℕ) : ℝ) * E s w (k + 2) := count_marked s w (k + 1)
  rw [← hc, B, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro a ha
  rw [E_split s w ha k]
  ring

end Counting

theorem E_one : E s w 1 = B s w := by
  classical
  simpa [E_zero, B] using (count_marked s w 0).symm

theorem gap_zero :
    B s w ^ 0 - ((0 : ℕ).factorial : ℝ) * E s w 0 = 0 := by
  simp [E_zero]

theorem gap_one :
    B s w ^ 1 - ((1 : ℕ).factorial : ℝ) * E s w 1 = 0 := by
  simp [E_one]

theorem gap_step [DecidableEq α] (k : ℕ) :
    B s w ^ (k + 2) - ((k + 2).factorial : ℝ) * E s w (k + 2) =
      B s w * (B s w ^ (k + 1) - ((k + 1).factorial : ℝ) * E s w (k + 1)) +
      ((k + 1).factorial : ℝ) * (∑ a ∈ s, w a ^ 2 * E (s.erase a) w k) := by
  have hp : B s w ^ (k + 2) = B s w ^ (k + 1) * B s w :=
    pow_succ (B s w) (k + 1)
  have hf : (k + 2).factorial = (k + 2) * (k + 1).factorial :=
    Nat.factorial_succ (k + 1)
  rw [← recurrence s w k, hp, hf, Nat.cast_mul]
  ring

theorem B_nonneg (hw : ∀ a ∈ s, 0 ≤ w a) : 0 ≤ B s w :=
  sum_nonneg hw

theorem E_nonneg (hw : ∀ a ∈ s, 0 ≤ w a) (j : ℕ) : 0 ≤ E s w j := by
  unfold E
  refine sum_nonneg ?_
  intro t ht
  exact prod_nonneg fun x hx => hw x ((mem_powersetCard.mp ht).1 hx)

theorem gap_nonneg (hw : ∀ a ∈ s, 0 ≤ w a) (j : ℕ) :
    0 ≤ B s w ^ j - (j.factorial : ℝ) * E s w j := by
  classical
  induction j with
  | zero => exact le_of_eq (gap_zero s w).symm
  | succ j ih =>
    cases j with
    | zero => exact le_of_eq (gap_one s w).symm
    | succ k =>
      change 0 ≤ B s w ^ (k + 2) - ((k + 2).factorial : ℝ) * E s w (k + 2)
      rw [gap_step s w k]
      refine add_nonneg (mul_nonneg (B_nonneg s w hw) ih)
        (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg ?_))
      intro a _
      exact mul_nonneg (sq_nonneg _) (E_nonneg (s.erase a) w
        (fun x hx => hw x (mem_erase.mp hx).2) k)

theorem factorial_mul_E_le (hw : ∀ a ∈ s, 0 ≤ w a) (j : ℕ) :
    (j.factorial : ℝ) * E s w j ≤ B s w ^ j :=
  sub_nonneg.mp (gap_nonneg s w hw j)

/-- 新增一次抽样带来的重复项，按先前的 k+1 个位置求上界。 -/
theorem repeat_le [DecidableEq α] (hw : ∀ a ∈ s, 0 ≤ w a) (k : ℕ) :
    ((k + 1).factorial : ℝ) * (∑ a ∈ s, w a ^ 2 * E (s.erase a) w k) ≤
      ((k + 1 : ℕ) : ℝ) * J s w * B s w ^ k := by
  calc
    _ = ∑ a ∈ s, (((k + 1 : ℕ) : ℝ) * w a ^ 2) *
        ((k.factorial : ℝ) * E (s.erase a) w k) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_sum]
      refine sum_congr rfl ?_
      intro a _
      ring
    _ ≤ ∑ a ∈ s, (((k + 1 : ℕ) : ℝ) * w a ^ 2) * B s w ^ k := by
      refine sum_le_sum ?_
      intro a _
      have he : ∀ x ∈ s.erase a, 0 ≤ w x := fun x hx => hw x (mem_erase.mp hx).2
      have hb : B (s.erase a) w ≤ B s w := by
        unfold B
        exact sum_le_sum_of_subset_of_nonneg (erase_subset a s) (fun x hx _ => hw x hx)
      exact mul_le_mul_of_nonneg_left
        ((factorial_mul_E_le (s.erase a) w he k).trans
          (pow_le_pow_left₀ (B_nonneg (s.erase a) w he) hb k))
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ = _ := by rw [J, mul_sum, sum_mul]

theorem gap_le_add_two (hw : ∀ a ∈ s, 0 ≤ w a) (k : ℕ) :
    B s w ^ (k + 2) - ((k + 2).factorial : ℝ) * E s w (k + 2) ≤
      ((k + 2).choose 2 : ℝ) * J s w * B s w ^ k := by
  classical
  induction k with
  | zero =>
    rw [gap_step s w 0]
    simp [E_zero, E_one, J]
  | succ k ih =>
    rw [gap_step s w k.succ]
    calc
      _ ≤ B s w * (((k + 2).choose 2 : ℝ) * J s w * B s w ^ k) +
          ((k + 2 : ℕ) : ℝ) * J s w * B s w ^ (k + 1) := by
        exact add_le_add (mul_le_mul_of_nonneg_left ih (B_nonneg s w hw))
          (repeat_le s w hw (k + 1))
      _ = _ := by
        have hc : (k.succ + 2).choose 2 = (k + 2) + (k + 2).choose 2 := by
          simpa only [Nat.choose_one_right] using Nat.choose_succ_succ (k + 2) 1
        rw [hc, Nat.cast_add (k + 2) ((k + 2).choose 2), pow_succ (B s w) k]
        ring

/-- 公式 (13)。低阶时二项系数为零，故上界也无需阶数假设。 -/
theorem collision_bounds (hw : ∀ a ∈ s, 0 ≤ w a) (j : ℕ) :
    0 ≤ B s w ^ j - (j.factorial : ℝ) * E s w j ∧
    B s w ^ j - (j.factorial : ℝ) * E s w j ≤
      (j.choose 2 : ℝ) * J s w * B s w ^ (j - 2) := by
  refine ⟨gap_nonneg s w hw j, ?_⟩
  match j with
  | 0 =>
    rw [gap_zero, Nat.choose_eq_zero_of_lt (by decide : 0 < 2)]
    simp
  | 1 =>
    rw [gap_one, Nat.choose_eq_zero_of_lt (by decide : 1 < 2)]
    simp
  | k + 2 =>
    rw [Nat.add_sub_cancel]
    exact gap_le_add_two s w hw k

end SmoothTriples.Collision

theorem Conjectures.TwinPrimes.CollisionCostOfDistinctWeightedMarks : (by
  classical
  exact
    ∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
      let S := ∑ i, w i
      let sets := fun k : ℕ => (Finset.univ : Finset (Fin n)).powersetCard k
      let mass := fun k : ℕ => ∑ A ∈ sets k, ∏ i ∈ A, w i

      ∀ k : ℕ,
        0 ≤ S^k - (k.factorial:ℝ) * mass k ∧
        S^k - (k.factorial:ℝ) * mass k ≤ (Nat.choose k 2:ℝ) * (∑ i, (w i)^2) * S^(k-2)) := by
  exact fun n w hw k =>
    SmoothTriples.Collision.collision_bounds (Finset.univ : Finset (Fin n)) w
      (fun i _ => hw i) k

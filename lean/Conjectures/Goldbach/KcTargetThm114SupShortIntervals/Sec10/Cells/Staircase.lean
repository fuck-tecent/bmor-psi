import Mathlib

/-! Lemma A.12 (truncation to a staircase), in bilinear form.  Block (e), owner KTe.

`OpBd A K` says that the matrix `A` has operator norm at most `K` (tested against all
pairs of vectors).  The number of rows is `m = Fintype.card ι`; the factor `1 + log₂ m`
of the paper appears as `Nat.log 2 m + 1` (and `Nat.log 2 m ≤ Real.logb 2 m`). -/

namespace KcSec10.Cells

open Finset

/-- Operator-norm bound for a finite complex matrix, in bilinear form. -/
def OpBd {ι κ : Type*} [Fintype ι] [Fintype κ] (A : ι → κ → ℂ) (K : ℝ) : Prop :=
  ∀ (x : ι → ℂ) (y : κ → ℂ),
    ‖∑ i, ∑ j, x i * A i j * y j‖ ≤
      K * Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ j, ‖y j‖ ^ 2)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma OpBd.congr {A B : ι → κ → ℂ} {K : ℝ} (hA : OpBd A K) (h : ∀ i j, A i j = B i j) :
    OpBd B K := by
  have : A = B := by funext i j; exact h i j
  rw [← this]; exact hA

lemma OpBd.mono {A : ι → κ → ℂ} {K K' : ℝ} (hA : OpBd A K) (h : K ≤ K') : OpBd A K' := by
  intro x y
  refine (hA x y).trans ?_
  have h1 := Real.sqrt_nonneg (∑ i, ‖x i‖ ^ 2)
  have h2 := Real.sqrt_nonneg (∑ j, ‖y j‖ ^ 2)
  have := mul_nonneg h1 h2
  nlinarith

lemma opBd_zero : OpBd (fun (_ : ι) (_ : κ) => (0 : ℂ)) 0 := by
  intro x y; simp

lemma OpBd.add {A B : ι → κ → ℂ} {K₁ K₂ : ℝ} (hA : OpBd A K₁) (hB : OpBd B K₂) :
    OpBd (fun i j => A i j + B i j) (K₁ + K₂) := by
  intro x y
  have : ∑ i, ∑ j, x i * (A i j + B i j) * y j =
      (∑ i, ∑ j, x i * A i j * y j) + ∑ i, ∑ j, x i * B i j * y j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [this]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add (hA x y) (hB x y)
    _ = _ := by ring

lemma OpBd.neg {A : ι → κ → ℂ} {K : ℝ} (hA : OpBd A K) : OpBd (fun i j => -A i j) K := by
  intro x y
  have : ∑ i, ∑ j, x i * (-A i j) * y j = -(∑ i, ∑ j, x i * A i j * y j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [this, norm_neg]; exact hA x y

lemma OpBd.sub {A B : ι → κ → ℂ} {K₁ K₂ : ℝ} (hA : OpBd A K₁) (hB : OpBd B K₂) :
    OpBd (fun i j => A i j - B i j) (K₁ + K₂) :=
  (hA.add hB.neg).congr fun i j => by ring

lemma OpBd.finsum {α : Type*} [DecidableEq α] (s : Finset α) (A : α → ι → κ → ℂ) (K : α → ℝ)
    (h : ∀ a ∈ s, OpBd (A a) (K a)) :
    OpBd (fun i j => ∑ a ∈ s, A a i j) (∑ a ∈ s, K a) := by
  induction s using Finset.induction_on with
  | empty => simpa using (opBd_zero (ι := ι) (κ := κ))
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha]
    exact (h1.add h2).congr fun i j => by rw [Finset.sum_insert ha]

/-- Restricting to a set of rows and a set of columns does not increase the norm. -/
lemma OpBd.mask {A : ι → κ → ℂ} {K : ℝ} (hK : 0 ≤ K) (hA : OpBd A K) (P : ι → Prop)
    (Q : κ → Prop) [DecidablePred P] [DecidablePred Q] :
    OpBd (fun i j => if P i ∧ Q j then A i j else 0) K := by
  intro x y
  set x' : ι → ℂ := fun i => if P i then x i else 0
  set y' : κ → ℂ := fun j => if Q j then y j else 0
  have hsum : ∑ i, ∑ j, x i * (if P i ∧ Q j then A i j else 0) * y j =
      ∑ i, ∑ j, x' i * A i j * y' j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [x', y']
    by_cases hp : P i <;> by_cases hq : Q j <;> simp [hp, hq]
  rw [hsum]
  refine (hA x' y').trans ?_
  have hx : Real.sqrt (∑ i, ‖x' i‖ ^ 2) ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [x']
    split_ifs <;> simp
  have hy : Real.sqrt (∑ j, ‖y' j‖ ^ 2) ≤ Real.sqrt (∑ j, ‖y j‖ ^ 2) := by
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [y']
    split_ifs <;> simp
  have h1 := Real.sqrt_nonneg (∑ i, ‖x' i‖ ^ 2)
  have h2 := Real.sqrt_nonneg (∑ j, ‖y' j‖ ^ 2)
  calc K * Real.sqrt (∑ i, ‖x' i‖ ^ 2) * Real.sqrt (∑ j, ‖y' j‖ ^ 2)
      ≤ K * Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ j, ‖y' j‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hK) h2
    _ ≤ _ := mul_le_mul_of_nonneg_left hy (mul_nonneg hK (Real.sqrt_nonneg _))

/-- A block-diagonal truncation (rows and columns labelled by keys; keep the entries whose
keys agree) does not increase the norm. -/
lemma OpBd.block {A : ι → κ → ℂ} {K : ℝ} (hK : 0 ≤ K) (hA : OpBd A K) {α : Type*}
    [DecidableEq α] (p : ι → α) (q : κ → α) :
    OpBd (fun i j => if p i = q j then A i j else 0) K := by
  intro x y
  set E : Finset α := Finset.univ.image p
  set xe : α → ι → ℂ := fun e i => if p i = e then x i else 0
  set ye : α → κ → ℂ := fun e j => if q j = e then y j else 0
  have hsplit : ∑ i, ∑ j, x i * (if p i = q j then A i j else 0) * y j =
      ∑ e ∈ E, ∑ i, ∑ j, xe e i * A i j * ye e j := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpE : p i ∈ E := Finset.mem_image_of_mem p (Finset.mem_univ i)
    rw [Finset.sum_eq_single (p i)]
    · simp only [xe, ye]
      by_cases h : p i = q j
      · simp [h]
      · simp [h, Ne.symm h]
    · intro e _ he
      simp only [xe]
      simp [Ne.symm he]
    · intro h; exact absurd hpE h
  rw [hsplit]
  have hnx : ∀ e, Real.sqrt (∑ i, ‖xe e i‖ ^ 2) ^ 2 = ∑ i, ‖xe e i‖ ^ 2 := fun e =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
  have hny : ∀ e, Real.sqrt (∑ j, ‖ye e j‖ ^ 2) ^ 2 = ∑ j, ‖ye e j‖ ^ 2 := fun e =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
  have hX : ∑ e ∈ E, ∑ i, ‖xe e i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpE : p i ∈ E := Finset.mem_image_of_mem p (Finset.mem_univ i)
    rw [Finset.sum_eq_single (p i)]
    · simp [xe]
    · intro e _ he; simp [xe, Ne.symm he]
    · intro h; exact absurd hpE h
  have hY : ∑ e ∈ E, ∑ j, ‖ye e j‖ ^ 2 ≤ ∑ j, ‖y j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hq : q j ∈ E
    · rw [Finset.sum_eq_single (q j)]
      · simp [ye]
      · intro e _ he; simp [ye, Ne.symm he]
      · intro h; exact absurd hq h
    · rw [Finset.sum_eq_zero]
      · positivity
      · intro e he
        have : q j ≠ e := fun h => hq (h ▸ he)
        simp [ye, this]
  calc ‖∑ e ∈ E, ∑ i, ∑ j, xe e i * A i j * ye e j‖
      ≤ ∑ e ∈ E, ‖∑ i, ∑ j, xe e i * A i j * ye e j‖ := norm_sum_le _ _
    _ ≤ ∑ e ∈ E, K * (Real.sqrt (∑ i, ‖xe e i‖ ^ 2) * Real.sqrt (∑ j, ‖ye e j‖ ^ 2)) :=
        Finset.sum_le_sum fun e _ => by rw [← mul_assoc]; exact hA _ _
    _ = K * ∑ e ∈ E, Real.sqrt (∑ i, ‖xe e i‖ ^ 2) * Real.sqrt (∑ j, ‖ye e j‖ ^ 2) := by
        rw [Finset.mul_sum]
    _ ≤ K * (Real.sqrt (∑ e ∈ E, Real.sqrt (∑ i, ‖xe e i‖ ^ 2) ^ 2) *
          Real.sqrt (∑ e ∈ E, Real.sqrt (∑ j, ‖ye e j‖ ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hK
    _ ≤ K * Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ j, ‖y j‖ ^ 2) := by
        simp only [hnx, hny]
        rw [hX, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hY) (Real.sqrt_nonneg _)) hK

/-- The term of index `ν` in the binary splitting of `h < c`: the highest binary digit in
which `h` and `c` differ is the digit at `2 ^ ν`. -/
def bitTerm (ν h c : ℕ) : Prop :=
  (c / 2 ^ ν) % 2 = 1 ∧ (h / 2 ^ ν) % 2 = 0 ∧ h / 2 ^ (ν + 1) = c / 2 ^ (ν + 1)

instance (ν h c : ℕ) : Decidable (bitTerm ν h c) := by unfold bitTerm; infer_instance

lemma bitTerm_succ (ν h c : ℕ) : bitTerm (ν + 1) h c ↔ bitTerm ν (h / 2) (c / 2) := by
  unfold bitTerm
  have e1 : ∀ x : ℕ, x / 2 ^ (ν + 1) = x / 2 / 2 ^ ν := fun x => by
    rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
  have e2 : ∀ x : ℕ, x / 2 ^ (ν + 1 + 1) = x / 2 / 2 ^ (ν + 1) := fun x => by
    rw [Nat.div_div_eq_div_mul, pow_succ (2 : ℕ) (ν + 1), mul_comm]
  rw [e1 c, e1 h, e2 h, e2 c]

lemma bitTerm_zero (h c : ℕ) : bitTerm 0 h c ↔ c % 2 = 1 ∧ h % 2 = 0 ∧ h / 2 = c / 2 := by
  unfold bitTerm; simp

/-- `1_{h < c}` is the number of `ν < n` with `bitTerm ν h c`, for `h, c < 2 ^ n`. -/
lemma lt_indicator_eq_card (n : ℕ) : ∀ h c : ℕ, h < 2 ^ n → c < 2 ^ n →
    (if h < c then 1 else 0 : ℕ) = ∑ ν ∈ Finset.range n, if bitTerm ν h c then 1 else 0 := by
  induction n with
  | zero =>
    intro h c hh hc
    simp only [pow_zero] at hh hc
    simp; omega
  | succ n ih =>
    intro h c hh hc
    rw [Finset.sum_range_succ']
    simp only [bitTerm_succ, bitTerm_zero]
    have hh' : h / 2 < 2 ^ n := by rw [pow_succ] at hh; omega
    have hc' : c / 2 < 2 ^ n := by rw [pow_succ] at hc; omega
    rw [← ih (h / 2) (c / 2) hh' hc']
    split_ifs <;> omega

/-- The core of Lemma A.12: thresholds given by integers below `2 ^ n`. -/
theorem OpBd.lt_rank {A : ι → κ → ℂ} {K : ℝ} (hK : 0 ≤ K) (hA : OpBd A K) (n : ℕ)
    (ρ : ι → ℕ) (c : κ → ℕ) (hρ : ∀ i, ρ i < 2 ^ n) (hc : ∀ j, c j < 2 ^ n) :
    OpBd (fun i j => if ρ i < c j then A i j else 0) (n * K) := by
  have hterm : ∀ ν ∈ Finset.range n,
      OpBd (fun i j => if bitTerm ν (ρ i) (c j) then A i j else 0) K := by
    intro ν _
    have h1 := (hA.block hK (fun i => ρ i / 2 ^ (ν + 1)) (fun j => c j / 2 ^ (ν + 1))).mask hK
      (fun i => (ρ i / 2 ^ ν) % 2 = 0) (fun j => (c j / 2 ^ ν) % 2 = 1)
    refine h1.congr fun i j => ?_
    unfold bitTerm
    by_cases ha : (ρ i / 2 ^ ν) % 2 = 0 <;> by_cases hb : (c j / 2 ^ ν) % 2 = 1 <;>
      by_cases hc' : ρ i / 2 ^ (ν + 1) = c j / 2 ^ (ν + 1) <;> simp [ha, hb, hc']
  have hs := OpBd.finsum (Finset.range n) _ _ hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  refine hs.congr fun i j => ?_
  have key := lt_indicator_eq_card n (ρ i) (c j) (hρ i) (hc j)
  have key' : (if ρ i < c j then (1 : ℂ) else 0) =
      ∑ ν ∈ Finset.range n, if bitTerm ν (ρ i) (c j) then (1 : ℂ) else 0 := by
    have := congrArg (fun t : ℕ => (t : ℂ)) key
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at this
    exact this.symm.symm
  have e1 : (if ρ i < c j then A i j else 0) = (if ρ i < c j then (1 : ℂ) else 0) * A i j := by
    split_ifs <;> simp
  rw [e1, key', Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs <;> simp

/-- Lemma A.12, first kind `f i ≤ g j`. -/
theorem staircase_le {A : ι → κ → ℂ} {K : ℝ} (hK : 0 ≤ K) (hA : OpBd A K)
    (f : ι → ℝ) (g : κ → ℝ) :
    OpBd (fun i j => if f i ≤ g j then A i j else 0)
      ((Nat.log 2 (Fintype.card ι) + 1 : ℕ) * K) := by
  classical
  set m := Fintype.card ι
  set ρ : ι → ℕ := fun i => (Finset.univ.filter (fun i' => f i' < f i)).card
  set c : κ → ℕ := fun j => (Finset.univ.filter (fun i' => f i' ≤ g j)).card
  have hm : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hρ : ∀ i, ρ i < 2 ^ (Nat.log 2 m + 1) := fun i =>
    lt_of_le_of_lt ((Finset.card_le_univ _).trans le_rfl) hm
  have hc : ∀ j, c j < 2 ^ (Nat.log 2 m + 1) := fun j =>
    lt_of_le_of_lt ((Finset.card_le_univ _).trans le_rfl) hm
  refine (hA.lt_rank hK _ ρ c hρ hc).congr fun i j => ?_
  have hiff : ρ i < c j ↔ f i ≤ g j := by
    constructor
    · intro hlt
      by_contra hfg
      rw [not_le] at hfg
      have hsub : Finset.univ.filter (fun i' => f i' ≤ g j) ⊆
          Finset.univ.filter (fun i' => f i' < f i) := by
        intro i' hi'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        linarith
      exact absurd (Finset.card_le_card hsub) (not_le.mpr hlt)
    · intro hfg
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i, ?_, ?_⟩
        · simp [hfg]
        · simp
      · intro i' hi'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        linarith
  simp only [hiff]

/-- Lemma A.12, first kind with strict inequality `f i < g j`. -/
theorem staircase_lt {A : ι → κ → ℂ} {K : ℝ} (hK : 0 ≤ K) (hA : OpBd A K)
    (f : ι → ℝ) (g : κ → ℝ) :
    OpBd (fun i j => if f i < g j then A i j else 0)
      ((Nat.log 2 (Fintype.card ι) + 1 : ℕ) * K) := by
  classical
  set m := Fintype.card ι
  set ρ : ι → ℕ := fun i => (Finset.univ.filter (fun i' => f i' < f i)).card
  set c : κ → ℕ := fun j => (Finset.univ.filter (fun i' => f i' < g j)).card
  have hm : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hρ : ∀ i, ρ i < 2 ^ (Nat.log 2 m + 1) := fun i =>
    lt_of_le_of_lt ((Finset.card_le_univ _).trans le_rfl) hm
  have hc : ∀ j, c j < 2 ^ (Nat.log 2 m + 1) := fun j =>
    lt_of_le_of_lt ((Finset.card_le_univ _).trans le_rfl) hm
  refine (hA.lt_rank hK _ ρ c hρ hc).congr fun i j => ?_
  have hiff : ρ i < c j ↔ f i < g j := by
    constructor
    · intro hlt
      by_contra hfg
      rw [not_lt] at hfg
      have hsub : Finset.univ.filter (fun i' => f i' < g j) ⊆
          Finset.univ.filter (fun i' => f i' < f i) := by
        intro i' hi'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        linarith
      exact absurd (Finset.card_le_card hsub) (not_le.mpr hlt)
    · intro hfg
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i, ?_, ?_⟩
        · simp [hfg]
        · simp
      · intro i' hi'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        linarith
  simp only [hiff]

/-- Lemma A.12, second kind `g j ≤ f i`. -/
theorem staircase_ge {A : ι → κ → ℂ} {K : ℝ} (hK : 0 ≤ K) (hA : OpBd A K)
    (f : ι → ℝ) (g : κ → ℝ) :
    OpBd (fun i j => if g j ≤ f i then A i j else 0)
      ((Nat.log 2 (Fintype.card ι) + 2 : ℕ) * K) := by
  have h := hA.sub (staircase_lt hK hA f g)
  refine (h.congr fun i j => ?_).mono (le_of_eq ?_)
  · by_cases hfg : f i < g j
    · simp [hfg, not_le.mpr hfg]
    · simp [hfg, not_lt.mp hfg]
  · push_cast; ring

/-- Lemma A.12, second kind with strict inequality `g j < f i`. -/
theorem staircase_gt {A : ι → κ → ℂ} {K : ℝ} (hK : 0 ≤ K) (hA : OpBd A K)
    (f : ι → ℝ) (g : κ → ℝ) :
    OpBd (fun i j => if g j < f i then A i j else 0)
      ((Nat.log 2 (Fintype.card ι) + 2 : ℕ) * K) := by
  have h := hA.sub (staircase_le hK hA f g)
  refine (h.congr fun i j => ?_).mono (le_of_eq ?_)
  · by_cases hfg : f i ≤ g j
    · simp [hfg, not_lt.mpr hfg]
    · simp [hfg, not_le.mp hfg]
  · push_cast; ring

/-- Lemma A.12, last assertion, intervals attached to the columns: the entry is kept when
`f i * g j ∈ [p j, p' j]`. -/
theorem staircase_col_interval {A : ι → κ → ℂ} {K : ℝ} (hK : 0 ≤ K) (hA : OpBd A K)
    (f : ι → ℝ) (g : κ → ℝ) (hg : ∀ j, 0 < g j) (p p' : κ → ℝ) (hpp : ∀ j, p j ≤ p' j) :
    OpBd (fun i j => if p j ≤ f i * g j ∧ f i * g j ≤ p' j then A i j else 0)
      (2 * (Nat.log 2 (Fintype.card ι) + 2 : ℕ) * K) := by
  have h := (staircase_le hK hA f (fun j => p' j / g j)).sub
    (staircase_lt hK hA f (fun j => p j / g j))
  refine (h.congr fun i j => ?_).mono ?_
  · have hgj := hg j
    have e1 : f i ≤ p' j / g j ↔ f i * g j ≤ p' j := le_div_iff₀ hgj
    have e2 : f i < p j / g j ↔ f i * g j < p j := lt_div_iff₀ hgj
    simp only [e1, e2]
    have := hpp j
    by_cases h1 : f i * g j ≤ p' j <;> by_cases h2 : f i * g j < p j
    · simp [h1, h2, not_le.mpr h2]
    · simp [h1, h2, not_lt.mp h2]
    · exfalso; exact h1 (by linarith)
    · simp [h1, h2]
  · have : (0 : ℝ) ≤ K := hK
    push_cast; nlinarith

/-- Lemma A.12, last assertion, intervals attached to the rows: the entry is kept when
`f i * g j ∈ [p i, p' i]`. -/
theorem staircase_row_interval {A : ι → κ → ℂ} {K : ℝ} (hK : 0 ≤ K) (hA : OpBd A K)
    (f : ι → ℝ) (g : κ → ℝ) (hf : ∀ i, 0 < f i) (p p' : ι → ℝ) (hpp : ∀ i, p i ≤ p' i) :
    OpBd (fun i j => if p i ≤ f i * g j ∧ f i * g j ≤ p' i then A i j else 0)
      (2 * (Nat.log 2 (Fintype.card ι) + 2 : ℕ) * K) := by
  have h := (staircase_ge hK hA (fun i => p' i / f i) g).sub
    (staircase_gt hK hA (fun i => p i / f i) g)
  refine (h.congr fun i j => ?_).mono ?_
  · have hfi := hf i
    have e1 : g j ≤ p' i / f i ↔ f i * g j ≤ p' i := by
      rw [le_div_iff₀ hfi, mul_comm]
    have e2 : g j < p i / f i ↔ f i * g j < p i := by
      rw [lt_div_iff₀ hfi, mul_comm]
    simp only [e1, e2]
    have := hpp i
    by_cases h1 : f i * g j ≤ p' i <;> by_cases h2 : f i * g j < p i
    · simp [h1, h2, not_le.mpr h2]
    · simp [h1, h2, not_lt.mp h2]
    · exfalso; exact h1 (by linarith)
    · simp [h1, h2]
  · push_cast; ring_nf; nlinarith

/-- The factor `Nat.log 2 m + 1` is at most `1 + log₂ m`, as in the paper. -/
lemma natLog_add_one_le (m : ℕ) :
    ((Nat.log 2 m + 1 : ℕ) : ℝ) ≤ 1 + Real.logb 2 m := by
  have := Real.natLog_le_logb m 2
  push_cast at this ⊢
  linarith

end KcSec10.Cells

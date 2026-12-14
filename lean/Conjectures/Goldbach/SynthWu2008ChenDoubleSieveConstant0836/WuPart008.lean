import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart001
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart002
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart003

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryHarcosPowerSum

noncomputable section

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open Filter Finset

open scoped Topology

theorem harcos_cesaro_powers_tendsto_zero {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ range n, z ^ k)
      atTop (𝓝 0) := by
  have hbound (n : ℕ) :
      ‖((n : ℝ)⁻¹) • ∑ k ∈ range n, z ^ k‖ ≤
        (n : ℝ)⁻¹ * (2 / ‖z - 1‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), geom_sum_eq hz1, norm_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    calc
      ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_pow, norm_one]
        have := pow_le_one₀ (n := n) (norm_nonneg z) hz
        linarith
  apply squeeze_zero_norm hbound
  simpa using
    ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (2 / ‖z - 1‖))

theorem harcos_cesaro_powers_tendsto {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ range n, z ^ k)
      atTop (𝓝 (if z = 1 then 1 else 0)) := by
  classical
  by_cases hz1 : z = 1
  · subst z
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 1)).cesaro_smul
  · simpa only [ite_eq_right hz1] using harcos_cesaro_powers_tendsto_zero hz hz1

theorem harcos_norm_le_of_finset_power_sum_bound {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) {R C : ℝ} (hR : 0 < R)
    (hbound : ∀ᶠ n : ℕ in atTop, ‖∑ i ∈ s, z i ^ n‖ ≤ C * R ^ n) :
    ∀ i ∈ s, ‖z i‖ ≤ R := by
  classical
  intro i hi
  by_contra hbad
  have hiR : R < ‖z i‖ := lt_of_not_ge hbad
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun k ↦ ‖z k‖) ⟨i, hi⟩
  have hjR : R < ‖z j‖ := hiR.trans_le (hmax i hi)
  have hjpos : 0 < ‖z j‖ := hR.trans hjR
  have hj0 : z j ≠ 0 := norm_pos_iff.mp hjpos
  have hratio : 0 ≤ R / ‖z j‖ := div_nonneg hR.le (norm_nonneg _)
  have hratio1 : R / ‖z j‖ < 1 := (div_lt_one hjpos).mpr hjR
  have hdecay : Tendsto (fun n : ℕ ↦ C * (R / ‖z j‖) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio hratio1).const_mul C
  have hzero : Tendsto (fun n : ℕ ↦ ∑ k ∈ s, (z k / z j) ^ n)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hdecay
    filter_upwards [hbound] with n hn
    calc
      ‖∑ k ∈ s, (z k / z j) ^ n‖ = ‖∑ k ∈ s, z k ^ n‖ / ‖z j‖ ^ n := by
        simp_rw [div_pow, div_eq_mul_inv]
        rw [← Finset.sum_mul, norm_mul, norm_inv, norm_pow]
      _ ≤ C * R ^ n / ‖z j‖ ^ n :=
        div_le_div_of_nonneg_right hn (by positivity)
      _ = C * (R / ‖z j‖) ^ n := by rw [div_pow]; ring
  have hterm (k : ι) (hk : k ∈ s) :
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ m ∈ range n, (z k / z j) ^ m)
        atTop (𝓝 (if z k / z j = 1 then 1 else 0)) := by
    apply harcos_cesaro_powers_tendsto
    rw [norm_div]
    exact (div_le_one hjpos).mpr (hmax k hk)
  have hlimit := tendsto_finsetSum s hterm
  have hmeans :
      (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ m ∈ range n, ∑ k ∈ s, (z k / z j) ^ m) =
      (fun n : ℕ ↦ ∑ k ∈ s, ((n : ℝ)⁻¹) • ∑ m ∈ range n, (z k / z j) ^ m) := by
    funext n
    rw [Finset.sum_comm, Finset.smul_sum]
  have heq := tendsto_nhds_unique (hmeans ▸ hzero.cesaro_smul) hlimit
  rw [Finset.sum_boole] at heq
  have hcard : 0 < (s.filter (fun k ↦ z k / z j = 1)).card :=
    Finset.card_pos.mpr ⟨j, by simp [hj, hj0]⟩
  exact (Nat.ne_of_gt hcard) (by exact_mod_cast heq.symm)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation

namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation

variable {α : Type*}

inductive BoxPartition : List α → List α → List α → Prop
  | nil : BoxPartition [] [] []
  | left {left right input : List α} (a : α) :
      BoxPartition left right input →
      BoxPartition (left ++ [a]) right (input ++ [a])
  | right {left right input : List α} (a : α) :
      BoxPartition left right input →
      BoxPartition left (right ++ [a]) (input ++ [a])

theorem BoxPartition.sublists {left right input : List α}
    (h : BoxPartition left right input) : left.Sublist input ∧ right.Sublist input := by
  induction h with
  | nil => exact ⟨List.Sublist.refl [], List.Sublist.refl []⟩
  | @left left right input a h ih =>
      exact ⟨ih.1.append_right [a],
        ih.2.trans (List.sublist_append_left input [a])⟩
  | @right left right input a h ih =>
      exact ⟨ih.1.trans (List.sublist_append_left input [a]),
        ih.2.append_right [a]⟩

theorem BoxPartition.perm {left right input : List α}
    (h : BoxPartition left right input) : (left ++ right).Perm input := by
  induction h with
  | nil => exact List.Perm.refl []
  | @left left right input a h ih =>
      have hswap := (List.perm_append_comm (l₁ := [a]) (l₂ := right)).append_left left
      have htail := ih.append_right [a]
      have hswap' : ((left ++ [a]) ++ right).Perm ((left ++ right) ++ [a]) := by
        simpa only [List.append_assoc] using hswap
      exact hswap'.trans htail
  | @right left right input a h ih =>
      simpa only [List.append_assoc] using ih.append_right [a]

theorem BoxPartition.prod_eq {left right input : List α}
    (h : BoxPartition left right input) (weight : α → ℝ) :
    (left.map weight).prod * (right.map weight).prod = (input.map weight).prod := by
  induction h with
  | nil => simp
  | left a h ih =>
      simpa only [List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, mul_assoc, mul_comm, mul_left_comm] using
        congrArg (fun p : ℝ => p * weight a) ih
  | right a h ih =>
      simpa only [List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, mul_assoc] using
        congrArg (fun p : ℝ => p * weight a) ih

theorem append_fits_one_box {A B x M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hbudget : (A * B) * x ^ 2 ≤ M * N) : A * x ≤ M ∨ B * x ≤ N := by
  by_contra h
  push Not at h
  have hstrict : M * N < (A * x) * (B * x) := calc
    M * N ≤ M * (B * x) := mul_le_mul_of_nonneg_left h.2.le hM
    _ < (A * x) * (B * x) :=
      mul_lt_mul_of_pos_right h.1 (lt_of_le_of_lt hN h.2)
  have heq : (A * x) * (B * x) = (A * B) * x ^ 2 := by ring
  rw [heq] at hstrict
  exact (not_lt_of_ge hbudget) hstrict

def PrefixSquareBound (weight : α → ℝ) (D : ℝ) (input : List α) : Prop :=
  ∀ (i : ℕ) (hi : i < input.length),
    ((input.take i).map weight).prod * weight input[i] ^ 2 ≤ D

theorem prefixSquareBound_append_singleton_iff (weight : α → ℝ) (D : ℝ)
    (input : List α) (a : α) :
    PrefixSquareBound weight D (input ++ [a]) ↔
      PrefixSquareBound weight D input ∧
        (input.map weight).prod * weight a ^ 2 ≤ D := by
  constructor
  · intro h
    constructor
    · intro i hi
      have h' := h i (by simpa using Nat.lt_succ_of_lt hi)
      simpa only [List.take_append_of_le_length hi.le, List.getElem_append_left hi] using h'
    · have h' := h input.length (by simp)
      simpa [List.getElem_append_right] using h'
  · rintro ⟨hprefix, hlast⟩ i hi
    by_cases hlt : i < input.length
    · simpa only [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt] using
        hprefix i hlt
    · have heq : i = input.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      subst i
      simpa [List.getElem_append_right] using hlast

theorem exists_boxPartition_of_prefixSquareBound (weight : α → ℝ) {M N : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (input : List α)
    (hprefix : PrefixSquareBound weight (M * N) input) :
    ∃ left right : List α, BoxPartition left right input ∧
      (left.map weight).prod ≤ M ∧ (right.map weight).prod ≤ N := by
  induction input using List.reverseRecOn with
  | nil => exact ⟨[], [], BoxPartition.nil, by simpa using hM, by simpa using hN⟩
  | append_singleton input a ih =>
      obtain ⟨hprefix, hlast⟩ :=
        (prefixSquareBound_append_singleton_iff weight (M * N) input a).mp hprefix
      obtain ⟨left, right, hpart, hleft, hright⟩ := ih hprefix
      rw [← hpart.prod_eq weight] at hlast
      rcases append_fits_one_box (by linarith : 0 ≤ M) (by linarith : 0 ≤ N) hlast with
        hfits | hfits
      · exact ⟨left ++ [a], right, hpart.left a,
          by simpa using hfits, hright⟩
      · exact ⟨left, right ++ [a], hpart.right a,
          hleft, by simpa using hfits⟩

end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility

namespace MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility

open LiLiuPrereqWFBoxAllocation

variable {ι : Type*}

def CubicPrefixBound (upper : Bool) (b : ι → ℝ) (D : ℝ) (input : List ι) : Prop :=
  ∀ (i : ℕ) (hi : i < input.length),
    i % 2 = (if upper then 0 else 1) →
      ((input.take i).map b).prod * b input[i] ^ 3 < D

structure Admissible (upper : Bool) (b : ι → ℝ) (D : ℝ) (input : List ι) : Prop where
  one_le : ∀ a ∈ input, 1 ≤ b a
  decreasing : ∀ (i j : ℕ) (hi : i < input.length) (hj : j < input.length),
    i ≤ j → b input[j] ≤ b input[i]
  head_lt_sqrt : ∀ (h : 0 < input.length), b input[0] < Real.sqrt D
  cubic : CubicPrefixBound upper b D input

variable {upper : Bool} {b : ι → ℝ} {D : ℝ} {input : List ι}

theorem head_lt_sqrt_iff_sq_lt (hone : ∀ a ∈ input, 1 ≤ b a)
    (h : 0 < input.length) :
    b input[0] < Real.sqrt D ↔ b input[0] ^ 2 < D :=
  Real.lt_sqrt (le_trans (by norm_num) (hone _ (List.getElem_mem h)))

theorem Admissible.head_sq_lt (h : Admissible upper b D input)
    (hinput : 0 < input.length) : b input[0] ^ 2 < D :=
  (head_lt_sqrt_iff_sq_lt h.one_le hinput).mp (h.head_lt_sqrt hinput)

theorem Admissible.prefix_prod_nonneg (h : Admissible upper b D input) (i : ℕ) :
    0 ≤ ((input.take i).map b).prod := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact le_trans (by norm_num) (h.one_le a (List.mem_of_mem_take ha))

theorem Admissible.prefix_square_lt (h : Admissible upper b D input)
    (i : ℕ) (hi : i < input.length) :
    ((input.take i).map b).prod * b input[i] ^ 2 < D := by
  by_cases hpar : i % 2 = (if upper then 0 else 1)
  · have hone := h.one_le _ (List.getElem_mem hi)
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hone (by omega))
        (h.prefix_prod_nonneg i))
      (h.cubic i hi hpar)
  · cases i with
    | zero => simpa using h.head_sq_lt hi
    | succ j =>
        have hj : j < input.length := by omega
        have hprev : j % 2 = (if upper then 0 else 1) := by
          cases upper <;> simp_all <;> omega
        have hcur0 : 0 ≤ b input[j + 1] :=
          le_trans (by norm_num) (h.one_le _ (List.getElem_mem hi))
        have hprev0 : 0 ≤ b input[j] :=
          le_trans (by norm_num) (h.one_le _ (List.getElem_mem hj))
        have hsq : b input[j + 1] ^ 2 ≤ b input[j] ^ 2 :=
          (sq_le_sq₀ hcur0 hprev0).mpr (h.decreasing j (j + 1) hj hi (by omega))
        calc
          ((input.take (j + 1)).map b).prod * b input[j + 1] ^ 2 =
              (((input.take j).map b).prod * b input[j]) * b input[j + 1] ^ 2 := by
            rw [List.take_succ_eq_append_getElem hj]
            simp only [List.map_append, List.map_singleton, List.prod_append,
              List.prod_singleton]
          _ ≤ (((input.take j).map b).prod * b input[j]) * b input[j] ^ 2 :=
            mul_le_mul_of_nonneg_left hsq
              (mul_nonneg (h.prefix_prod_nonneg j) hprev0)
          _ = ((input.take j).map b).prod * b input[j] ^ 3 := by ring
          _ < D := h.cubic j hj hprev

theorem Admissible.prefixSquareBound (h : Admissible upper b D input) :
    PrefixSquareBound b D input :=
  fun i hi => (h.prefix_square_lt i hi).le

end MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFDividedPowers

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open ArithmeticFunction Finset

def primeBox (B : Finset ℕ) : ArithmeticFunction ℕ :=
  ⟨fun n => if n ∈ B ∧ n.Prime then 1 else 0, by simp [Nat.not_prime_zero]⟩

@[simp]
theorem primeBox_apply (B : Finset ℕ) (n : ℕ) :
    primeBox B n = if n ∈ B ∧ n.Prime then 1 else 0 := rfl

theorem primeBox_mul_apply (B : Finset ℕ) (g : ArithmeticFunction ℕ) (n : ℕ) :
    (primeBox B * g) n =
      ∑ p ∈ n.primeFactors, if p ∈ B then g (n / p) else 0 := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun p q => primeBox B p * g q)]
  calc
    ∑ p ∈ n.divisors, primeBox B p * g (n / p) =
        ∑ p ∈ n.primeFactors, primeBox B p * g (n / p) := by
      symm
      apply Finset.sum_subset
      · intro p hp
        obtain ⟨_, hd, hn⟩ := Nat.mem_primeFactors.mp hp
        exact Nat.mem_divisors.mpr ⟨hd, hn⟩
      · intro p hp hnot
        have hnp : ¬ p.Prime := by
          intro hprime
          exact hnot (Nat.mem_primeFactors.mpr
            ⟨hprime, (Nat.mem_divisors.mp hp).1, (Nat.mem_divisors.mp hp).2⟩)
        simp [hnp]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [Nat.prime_of_mem_primeFactors hp, ite_mul]

theorem cardFactors_div_prime_add_one {n p : ℕ} (hp : p ∈ n.primeFactors) :
    cardFactors n = 1 + cardFactors (n / p) := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hquot : n / p ≠ 0 :=
    (Nat.div_pos (Nat.le_of_mem_primeFactors hp) hprime.pos).ne'
  calc
    cardFactors n = cardFactors (p * (n / p)) :=
      congrArg cardFactors (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)).symm
    _ = _ := by rw [cardFactors_mul hprime.ne_zero hquot, cardFactors_apply_prime hprime]

theorem primeBox_pow_eq_zero_of_cardFactors_ne (B : Finset ℕ) (k n : ℕ)
    (h : cardFactors n ≠ k) : (primeBox B ^ k) n = 0 := by
  induction k generalizing n with
  | zero =>
      have hn : n ≠ 1 := by
        rintro rfl
        exact h cardFactors_one
      simp [hn]
  | succ k ih =>
      rw [pow_succ', primeBox_mul_apply]
      apply Finset.sum_eq_zero
      intro p hp
      have hne : cardFactors (n / p) ≠ k := by
        intro heq
        apply h
        rw [cardFactors_div_prime_add_one hp, heq]
        omega
      simp [ih (n / p) hne]

theorem primeBox_pow_le_factorial (B : Finset ℕ) (k n : ℕ) :
    (primeBox B ^ k) n ≤ k.factorial := by
  induction k generalizing n with
  | zero =>
      by_cases hn : n = 1 <;> simp [hn]
  | succ k ih =>
      by_cases h : cardFactors n = k + 1
      · rw [pow_succ', primeBox_mul_apply]
        calc
          ∑ p ∈ n.primeFactors, (if p ∈ B then (primeBox B ^ k) (n / p) else 0) ≤
              ∑ _p ∈ n.primeFactors, k.factorial := by
            apply Finset.sum_le_sum
            intro p _
            split_ifs
            · exact ih (n / p)
            · exact Nat.zero_le _
          _ = n.primeFactors.card * k.factorial := by simp
          _ ≤ (k + 1) * k.factorial := by
            apply Nat.mul_le_mul_right
            calc
              n.primeFactors.card ≤ cardFactors n := List.toFinset_card_le _
              _ = k + 1 := h
          _ = (k + 1).factorial := (Nat.factorial_succ k).symm
      · rw [primeBox_pow_eq_zero_of_cardFactors_ne B (k + 1) n h]
        exact Nat.zero_le _

noncomputable def dividedPower (f : ArithmeticFunction ℝ) (k : ℕ) :
    ArithmeticFunction ℝ :=
  (k.factorial : ℝ)⁻¹ • f ^ k

@[simp]
theorem dividedPower_apply (f : ArithmeticFunction ℝ) (k n : ℕ) :
    dividedPower f k n = (f ^ k) n / k.factorial := by
  simp [dividedPower, div_eq_mul_inv, mul_comm]

theorem smul_convolution (r s : ℝ) (f g : ArithmeticFunction ℝ) :
    (r • f) * (s • g) = (r * s) • (f * g) := by
  ext n
  simp only [ArithmeticFunction.mul_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem dividedPower_split (f : ArithmeticFunction ℝ) (a b : ℕ) :
    dividedPower f (a + b) =
      (((a.factorial : ℝ) * b.factorial / (a + b).factorial) • dividedPower f a) *
        dividedPower f b := by
  unfold dividedPower
  rw [smul_smul, smul_convolution, ← pow_add]
  congr 1
  have ha : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hb : (b.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  field_simp

theorem factorial_ratio_pos (a b : ℕ) :
    0 < (a.factorial : ℝ) * b.factorial / (a + b).factorial := by
  positivity

theorem factorial_ratio_le_one (a b : ℕ) :
    (a.factorial : ℝ) * b.factorial / (a + b).factorial ≤ 1 := by
  have h : a.factorial * b.factorial ≤ (a + b).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)
  apply (div_le_one (by positivity : (0 : ℝ) < (a + b).factorial)).mpr
  exact_mod_cast h

theorem real_natCast_pow (f : ArithmeticFunction ℕ) (k : ℕ) :
    (f : ArithmeticFunction ℝ) ^ k = (f ^ k : ArithmeticFunction ℕ) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ, ih, natCoe_mul]

noncomputable def boxWeight (B : Finset ℕ) (k : ℕ) : ArithmeticFunction ℝ :=
  dividedPower (primeBox B : ArithmeticFunction ℝ) k

theorem boxWeight_apply (B : Finset ℕ) (k n : ℕ) :
    boxWeight B k n = ((primeBox B ^ k) n : ℝ) / k.factorial := by
  simp [boxWeight, dividedPower_apply, real_natCast_pow]

theorem boxWeight_nonneg (B : Finset ℕ) (k n : ℕ) : 0 ≤ boxWeight B k n := by
  rw [boxWeight_apply]
  positivity

theorem boxWeight_le_one (B : Finset ℕ) (k n : ℕ) : boxWeight B k n ≤ 1 := by
  rw [boxWeight_apply]
  apply (div_le_one (by positivity : (0 : ℝ) < k.factorial)).mpr
  exact_mod_cast primeBox_pow_le_factorial B k n

theorem boxWeight_abs_le_one (B : Finset ℕ) (k n : ℕ) : |boxWeight B k n| ≤ 1 := by
  rw [abs_of_nonneg (boxWeight_nonneg B k n)]
  exact boxWeight_le_one B k n

theorem boxWeight_bounded_split (B : Finset ℕ) (a b : ℕ) :
    let left := ((a.factorial : ℝ) * b.factorial / (a + b).factorial) • boxWeight B a
    let right := boxWeight B b
    boxWeight B (a + b) = left * right ∧
      (∀ n, |left n| ≤ 1) ∧ (∀ n, |right n| ≤ 1) := by
  dsimp
  refine ⟨dividedPower_split _ a b, ?_, boxWeight_abs_le_one B b⟩
  intro n
  rw [smul_apply, smul_eq_mul, abs_mul, abs_of_pos (factorial_ratio_pos a b)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (factorial_ratio_le_one a b)).trans
    (boxWeight_abs_le_one B a n)

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFCommon

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open ArithmeticFunction Finset

open LiLiuPrereqWFBoxAllocation

def SupportedAt (f : ArithmeticFunction ℝ) (Q : ℝ) : Prop :=
  ∀ n : ℕ, f n ≠ 0 → (n : ℝ) ≤ Q

def BoundedOne (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n : ℕ, |f n| ≤ 1

def WellFactorable (f : ArithmeticFunction ℝ) (Q : ℝ) : Prop :=
  1 ≤ Q ∧ BoundedOne f ∧ SupportedAt f Q ∧
    ∀ Q₁ Q₂ : ℝ, 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ = Q →
      ∃ a b : ArithmeticFunction ℝ,
        BoundedOne a ∧ SupportedAt a Q₁ ∧
        BoundedOne b ∧ SupportedAt b Q₂ ∧ f = a * b

theorem supportedAt_mono {f : ArithmeticFunction ℝ} {Q R : ℝ}
    (hf : SupportedAt f Q) (hQR : Q ≤ R) : SupportedAt f R :=
  fun n hn => (hf n hn).trans hQR

theorem supportedAt_smul (r : ℝ) {f : ArithmeticFunction ℝ} {Q : ℝ}
    (hf : SupportedAt f Q) : SupportedAt (r • f) Q := by
  intro n hn
  apply hf n
  intro hz
  exact hn (by simp [hz])

theorem supportedAt_mul {f g : ArithmeticFunction ℝ} {Q R : ℝ}
    (hf : SupportedAt f Q) (hg : SupportedAt g R) (hQ : 0 ≤ Q) :
    SupportedAt (f * g) (Q * R) := by
  intro n hn
  by_contra h
  apply hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro d hd
  by_cases hfz : f d.1 = 0
  · simp [hfz]
  by_cases hgz : g d.2 = 0
  · simp [hgz]
  have heq : d.1 * d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
  have hle : (n : ℝ) ≤ Q * R := by
    rw [← heq, Nat.cast_mul]
    exact mul_le_mul (hf d.1 hfz) (hg d.2 hgz) (Nat.cast_nonneg _) hQ
  exact (h hle).elim

theorem supportedAt_one : SupportedAt (1 : ArithmeticFunction ℝ) 1 := by
  intro n hn
  by_cases h : n = 1
  · simp [h]
  · simp [h] at hn

theorem supportedAt_pow {f : ArithmeticFunction ℝ} {U : ℝ}
    (hf : SupportedAt f U) (hU : 0 ≤ U) (k : ℕ) :
    SupportedAt (f ^ k) (U ^ k) := by
  induction k with
  | zero => simpa using supportedAt_one
  | succ k ih =>
      simpa only [pow_succ] using supportedAt_mul ih hf (pow_nonneg hU k)

theorem primeBox_supportedAt (B : Finset ℕ) {U : ℝ}
    (hB : ∀ p ∈ B, p.Prime → (p : ℝ) ≤ U) :
    SupportedAt (primeBox B : ArithmeticFunction ℝ) U := by
  intro n hn
  by_cases h : n ∈ B ∧ n.Prime
  · exact hB n h.1 h.2
  · simp [primeBox_apply, h] at hn

theorem boxWeight_supportedAt (B : Finset ℕ) {U : ℝ} (hU : 0 ≤ U)
    (hB : ∀ p ∈ B, p.Prime → (p : ℝ) ≤ U) (k : ℕ) :
    SupportedAt (boxWeight B k) (U ^ k) :=
  supportedAt_smul _ (supportedAt_pow (primeBox_supportedAt B hB) hU k)

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFSeparated

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open ArithmeticFunction Finset

def PrimeSupported (B : Finset ℕ) (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n, f n ≠ 0 → n.primeFactors ⊆ B

theorem primeSupported_mono {B C : Finset ℕ} {f : ArithmeticFunction ℝ}
    (hf : PrimeSupported B f) (hBC : B ⊆ C) : PrimeSupported C f :=
  fun n hn => (hf n hn).trans hBC

theorem primeSupported_smul {B : Finset ℕ} {f : ArithmeticFunction ℝ}
    (hf : PrimeSupported B f) (r : ℝ) : PrimeSupported B (r • f) := by
  intro n hn
  apply hf n
  intro hz
  exact hn (by simp [hz])

theorem primeSupported_one (B : Finset ℕ) :
    PrimeSupported B (1 : ArithmeticFunction ℝ) := by
  intro n hn
  by_cases h : n = 1
  · simp [h]
  · simp [h] at hn

private theorem wu1719_argument_ne_zero {f : ArithmeticFunction ℝ} {n : ℕ} (hn : f n ≠ 0) :
    n ≠ 0 := by
  rintro rfl
  exact hn (by simp)

theorem primeSupported_mul {B C : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hf : PrimeSupported B f) (hg : PrimeSupported C g) :
    PrimeSupported (B ∪ C) (f * g) := by
  intro n hn
  rw [ArithmeticFunction.mul_apply] at hn
  obtain ⟨d, hd, hfg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hfd, hgd⟩ := mul_ne_zero_iff.mp hfg
  have heq := (Nat.mem_divisorsAntidiagonal.mp hd).1
  rw [← heq, Nat.primeFactors_mul (wu1719_argument_ne_zero hfd) (wu1719_argument_ne_zero hgd)]
  exact Finset.union_subset_union (hf _ hfd) (hg _ hgd)

theorem coprime_of_separated_primes {B C : Finset ℕ} (hBC : Disjoint B C)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmB : m.primeFactors ⊆ B) (hnC : n.primeFactors ⊆ C) : m.Coprime n := by
  apply (Nat.disjoint_primeFactors hm hn).mp
  exact hBC.mono hmB hnC

theorem separated_factorization_unique {B C : Finset ℕ} (hBC : Disjoint B C)
    {f g : ArithmeticFunction ℝ} (hf : PrimeSupported B f) (hg : PrimeSupported C g)
    {d e : ℕ × ℕ} (hd : f d.1 * g d.2 ≠ 0) (he : f e.1 * g e.2 ≠ 0)
    (hprod : d.1 * d.2 = e.1 * e.2) : d = e := by
  obtain ⟨hfd, hgd⟩ := mul_ne_zero_iff.mp hd
  obtain ⟨hfe, hge⟩ := mul_ne_zero_iff.mp he
  have hde := coprime_of_separated_primes hBC
    (wu1719_argument_ne_zero hfd) (wu1719_argument_ne_zero hge) (hf _ hfd) (hg _ hge)
  have hed := coprime_of_separated_primes hBC
    (wu1719_argument_ne_zero hfe) (wu1719_argument_ne_zero hgd) (hf _ hfe) (hg _ hgd)
  have hfirst : d.1 = e.1 := by
    apply Nat.dvd_antisymm
    · apply hde.dvd_of_dvd_mul_right
      rw [← hprod]
      exact dvd_mul_right _ _
    · apply hed.dvd_of_dvd_mul_right
      rw [hprod]
      exact dvd_mul_right _ _
  apply Prod.ext hfirst
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (wu1719_argument_ne_zero hfd))
  simpa only [hfirst] using hprod

theorem boundedOne_mul_of_disjoint {B C : Finset ℕ} (hBC : Disjoint B C)
    {f g : ArithmeticFunction ℝ} (hf : PrimeSupported B f) (hg : PrimeSupported C g)
    (hfb : BoundedOne f) (hgb : BoundedOne g) : BoundedOne (f * g) := by
  intro n
  by_cases hz : (f * g) n = 0
  · simp [hz]
  have hsum : (∑ d ∈ n.divisorsAntidiagonal, f d.1 * g d.2) ≠ 0 := hz
  obtain ⟨d, hd, hfd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  rw [ArithmeticFunction.mul_apply, Finset.sum_eq_single_of_mem d hd, abs_mul]
  · exact (mul_le_mul_of_nonneg_right (hfb _) (abs_nonneg _)).trans (by simpa only [one_mul] using hgb d.2)
  · intro e he hed
    by_contra hfe
    apply hed
    apply separated_factorization_unique hBC hf hg hfe hfd
    exact (Nat.mem_divisorsAntidiagonal.mp he).1.trans
      (Nat.mem_divisorsAntidiagonal.mp hd).1.symm

theorem primeBox_primeSupported (B : Finset ℕ) :
    PrimeSupported B (primeBox B : ArithmeticFunction ℝ) := by
  intro n hn
  by_cases h : n ∈ B ∧ n.Prime
  · rw [h.2.primeFactors]
    exact Finset.singleton_subset_iff.mpr h.1
  · simp [primeBox_apply, h] at hn

theorem primeSupported_pow {B : Finset ℕ} {f : ArithmeticFunction ℝ}
    (hf : PrimeSupported B f) (k : ℕ) : PrimeSupported B (f ^ k) := by
  induction k with
  | zero => simpa using primeSupported_one B
  | succ k ih =>
      simpa only [pow_succ, Finset.union_self] using primeSupported_mul ih hf

theorem boxWeight_primeSupported (B : Finset ℕ) (k : ℕ) :
    PrimeSupported B (boxWeight B k) :=
  primeSupported_smul (primeSupported_pow (primeBox_primeSupported B) k) _

theorem primeSupported_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (f : ι → ArithmeticFunction ℝ)
    (hf : ∀ i ∈ s, PrimeSupported (B i) (f i)) :
    PrimeSupported (s.biUnion B) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using primeSupported_one ∅
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.biUnion_insert]
      apply primeSupported_mul (hf i (Finset.mem_insert_self i s))
      exact ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem boundedOne_prod_of_pairwise_disjoint {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (f : ι → ArithmeticFunction ℝ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (hf : ∀ i ∈ s, PrimeSupported (B i) (f i))
    (hb : ∀ i ∈ s, BoundedOne (f i)) : BoundedOne (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
      intro n
      by_cases hn : n = 1 <;> simp [hn]
  | @insert i s hi ih =>
      have hpair : ∀ ⦃j⦄, j ∈ s → ∀ ⦃l⦄, l ∈ s → j ≠ l → Disjoint (B j) (B l) :=
        fun _ hj _ hl hjl =>
          hdisj (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hl) hjl
      have his : Disjoint (B i) (s.biUnion B) := by
        simp only [Finset.disjoint_biUnion_right]
        intro j hj
        exact hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
          (by intro heq; exact hi (heq ▸ hj))
      rw [Finset.prod_insert hi]
      apply boundedOne_mul_of_disjoint his
        (hf i (Finset.mem_insert_self i s))
        (primeSupported_prod s B f (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
        (hb i (Finset.mem_insert_self i s))
      exact ih hpair (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => hb j (Finset.mem_insert_of_mem hj))

noncomputable def boxProduct {ι : Type*} (s : Finset ι)
    (B : ι → Finset ℕ) (k : ι → ℕ) : ArithmeticFunction ℝ :=
  ∏ i ∈ s, boxWeight (B i) (k i)

noncomputable def boxLeftProduct {ι : Type*} (s : Finset ι)
    (B : ι → Finset ℕ) (a b : ι → ℕ) : ArithmeticFunction ℝ :=
  ∏ i ∈ s, (((a i).factorial : ℝ) * (b i).factorial / (a i + b i).factorial) •
    boxWeight (B i) (a i)

theorem boxProduct_primeSupported {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (k : ι → ℕ) :
    PrimeSupported (s.biUnion B) (boxProduct s B k) :=
  primeSupported_prod s B _ (fun i _ => boxWeight_primeSupported (B i) (k i))

theorem boxProduct_boundedOne {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (k : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j)) :
    BoundedOne (boxProduct s B k) :=
  boundedOne_prod_of_pairwise_disjoint s B _ hdisj
    (fun i _ => boxWeight_primeSupported (B i) (k i))
    (fun i _ => boxWeight_abs_le_one (B i) (k i))

theorem boxLeftProduct_primeSupported {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (a b : ι → ℕ) :
    PrimeSupported (s.biUnion B) (boxLeftProduct s B a b) :=
  primeSupported_prod s B _
    (fun i _ => primeSupported_smul (boxWeight_primeSupported (B i) (a i)) _)

theorem boxLeftProduct_boundedOne {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (a b : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j)) :
    BoundedOne (boxLeftProduct s B a b) :=
  boundedOne_prod_of_pairwise_disjoint s B _ hdisj
    (fun i _ => primeSupported_smul (boxWeight_primeSupported (B i) (a i)) _)
    (fun i _ => (boxWeight_bounded_split (B i) (a i) (b i)).2.1)

theorem boxProduct_split {ι : Type*} (s : Finset ι) (B : ι → Finset ℕ)
    (k a b : ι → ℕ) (hab : ∀ i ∈ s, a i + b i = k i) :
    boxProduct s B k = boxLeftProduct s B a b * boxProduct s B b := by
  unfold boxProduct boxLeftProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← hab i hi]
  exact (boxWeight_bounded_split (B i) (a i) (b i)).1

theorem smallWeight_boxProduct_bounded_split {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (k a b : ι → ℕ)
    (hab : ∀ i ∈ s, a i + b i = k i)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ)
    (hsep : Disjoint B₀ (s.biUnion B)) (hψ : PrimeSupported B₀ ψ)
    (hψb : BoundedOne ψ) :
    ψ * boxProduct s B k = (ψ * boxLeftProduct s B a b) * boxProduct s B b ∧
      BoundedOne (ψ * boxLeftProduct s B a b) ∧ BoundedOne (boxProduct s B b) := by
  refine ⟨?_, ?_, boxProduct_boundedOne s B b hdisj⟩
  · rw [boxProduct_split s B k a b hab, mul_assoc]
  · exact boundedOne_mul_of_disjoint hsep hψ
      (boxLeftProduct_primeSupported s B a b) hψb
      (boxLeftProduct_boundedOne s B a b hdisj)

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFBoxFamily

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open ArithmeticFunction Finset LiLiuPrereqWFBoxAllocation

theorem supportedAt_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ArithmeticFunction ℝ) (U : ι → ℝ)
    (hf : ∀ i ∈ s, SupportedAt (f i) (U i)) (hU : ∀ i ∈ s, 0 ≤ U i) :
    SupportedAt (∏ i ∈ s, f i) (∏ i ∈ s, U i) := by
  induction s using Finset.induction_on with
  | empty => simpa using supportedAt_one
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact supportedAt_mul (hf i (Finset.mem_insert_self i s))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hU j (Finset.mem_insert_of_mem hj)))
        (hU i (Finset.mem_insert_self i s))

theorem boxProduct_supportedAt {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (k : ι → ℕ) (U : ι → ℝ)
    (hU : ∀ i ∈ s, 0 ≤ U i)
    (hB : ∀ i ∈ s, ∀ p ∈ B i, p.Prime → (p : ℝ) ≤ U i) :
    SupportedAt (boxProduct s B k) (∏ i ∈ s, U i ^ k i) :=
  supportedAt_prod s _ _ (fun i hi => boxWeight_supportedAt (B i) (hU i hi) (hB i hi) _)
    (fun i hi => pow_nonneg (hU i hi) _)

theorem boxLeftProduct_supportedAt {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (a b : ι → ℕ) (U : ι → ℝ)
    (hU : ∀ i ∈ s, 0 ≤ U i)
    (hB : ∀ i ∈ s, ∀ p ∈ B i, p.Prime → (p : ℝ) ≤ U i) :
    SupportedAt (boxLeftProduct s B a b) (∏ i ∈ s, U i ^ a i) :=
  supportedAt_prod s _ _
    (fun i hi => supportedAt_smul _
      (boxWeight_supportedAt (B i) (hU i hi) (hB i hi) _))
    (fun i hi => pow_nonneg (hU i hi) _)

theorem prod_pow_list_count_of_subset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (l : List ι) (U : ι → ℝ) (hl : l.toFinset ⊆ s) :
    (∏ i ∈ s, U i ^ l.count i) = (l.map U).prod := by
  rw [Finset.prod_list_map_count]
  symm
  apply Finset.prod_subset hl
  intro i _ hi
  have hni : i ∉ l := fun h => hi (List.mem_toFinset.mpr h)
  simp [List.count_eq_zero.mpr hni]

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFGeometry

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open ArithmeticFunction Finset LiLiuPrereqWFBoxAllocation

open LiLiuPrereqWFAdmissibility

theorem prefixSquareBound_rpow {ι : Type*} (input : List ι) (b : ι → ℝ)
    {D t : ℝ} (hb : ∀ i ∈ input, 0 ≤ b i) (ht : 0 ≤ t)
    (hprefix : PrefixSquareBound b D input) :
    PrefixSquareBound (fun i => b i ^ t) (D ^ t) input := by
  intro i hi
  have hbi := hb _ (List.getElem_mem hi)
  have hp : 0 ≤ ((input.take i).map b).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact hb j (List.mem_of_mem_take hj)
  have hpow : (b input[i] ^ t) ^ 2 = (b input[i] ^ 2) ^ t := by
    rw [← Real.rpow_natCast (b input[i] ^ t) 2, ← Real.rpow_mul hbi,
      mul_comm t, Real.rpow_natCast_mul hbi]
  change ((input.take i).map (fun j => b j ^ t)).prod *
    (b input[i] ^ t) ^ 2 ≤ D ^ t
  rw [Real.list_prod_map_rpow' _ b (fun j hj => hb j (List.mem_of_mem_take hj)), hpow,
    ← Real.mul_rpow hp (sq_nonneg _)]
  exact Real.rpow_le_rpow (mul_nonneg hp (sq_nonneg _)) (hprefix i hi) ht

theorem admissible_dilated_prefix {ι : Type*} {upper : Bool} {input : List ι}
    {b : ι → ℝ} {D θ : ℝ} (h : Admissible upper b D input) (hθ : 0 ≤ θ) :
    PrefixSquareBound (fun i => b i ^ (1 + θ)) (D ^ (1 + θ)) input :=
  prefixSquareBound_rpow input b (fun i hi => (h.one_le i hi).trans' zero_le_one)
    (by linarith) h.prefixSquareBound

theorem list_smallWeight_boxProduct_factors {ι : Type*} [DecidableEq ι]
    (input : List ι) (B : ι → Finset ℕ) (U : ι → ℝ)
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ) {S M N : ℝ}
    (hS : 0 ≤ S) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hU : ∀ i ∈ input.toFinset, 0 ≤ U i)
    (hB : ∀ i ∈ input.toFinset, ∀ p ∈ B i, p.Prime → (p : ℝ) ≤ U i)
    (hdisj : ∀ ⦃i⦄, i ∈ input.toFinset → ∀ ⦃j⦄, j ∈ input.toFinset →
      i ≠ j → Disjoint (B i) (B j))
    (hsep : Disjoint B₀ (input.toFinset.biUnion B))
    (hψ : PrimeSupported B₀ ψ) (hψb : BoundedOne ψ) (hψs : SupportedAt ψ S)
    (hprefix : PrefixSquareBound U (M * N) input) :
    ∃ f g : ArithmeticFunction ℝ,
      BoundedOne f ∧ SupportedAt f (S * M) ∧ BoundedOne g ∧ SupportedAt g N ∧
      ψ * boxProduct input.toFinset B input.count = f * g := by
  obtain ⟨left, right, hpart, hleft, hright⟩ :=
    exists_boxPartition_of_prefixSquareBound U hM hN input hprefix
  have hleftsub : left.toFinset ⊆ input.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (hpart.sublists.1.subset (List.mem_toFinset.mp hi))
  have hrightsub : right.toFinset ⊆ input.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (hpart.sublists.2.subset (List.mem_toFinset.mp hi))
  have hcounts : ∀ i ∈ input.toFinset, left.count i + right.count i = input.count i := by
    intro i _
    simpa only [List.count_append] using hpart.perm.count_eq i
  obtain ⟨heq, hfb, hgb⟩ := smallWeight_boxProduct_bounded_split
    input.toFinset B input.count left.count right.count hcounts hdisj B₀ ψ hsep hψ hψb
  refine ⟨_, _, hfb, ?_, hgb, ?_, heq⟩
  · apply supportedAt_mul hψs _ hS
    apply supportedAt_mono (boxLeftProduct_supportedAt _ _ _ _ U hU hB)
    rw [prod_pow_list_count_of_subset _ left U hleftsub]
    exact hleft
  · apply supportedAt_mono (boxProduct_supportedAt _ _ _ U hU hB)
    rw [prod_pow_list_count_of_subset _ right U hrightsub]
    exact hright

theorem small_level_le_large_factor {S T A B : ℝ}
    (hS : 1 ≤ S) (hST : S ≤ T) (hA : 1 ≤ A) (hBA : B ≤ A)
    (hsplit : A * B = S * T) : S ≤ A := by
  by_contra h
  have hAS : A < S := lt_of_not_ge h
  have hAA : A * B ≤ A * A :=
    mul_le_mul_of_nonneg_left hBA (le_trans zero_le_one hA)
  have hSS : S * S ≤ S * T :=
    mul_le_mul_of_nonneg_left hST (le_trans zero_le_one hS)
  nlinarith

theorem list_smallWeight_boxProduct_wellFactorable {ι : Type*} [DecidableEq ι]
    (input : List ι) (B : ι → Finset ℕ) (U : ι → ℝ)
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ) {S T : ℝ}
    (hS : 1 ≤ S) (hST : S ≤ T)
    (hU : ∀ i ∈ input.toFinset, 0 ≤ U i)
    (hB : ∀ i ∈ input.toFinset, ∀ p ∈ B i, p.Prime → (p : ℝ) ≤ U i)
    (hdisj : ∀ ⦃i⦄, i ∈ input.toFinset → ∀ ⦃j⦄, j ∈ input.toFinset →
      i ≠ j → Disjoint (B i) (B j))
    (hsep : Disjoint B₀ (input.toFinset.biUnion B))
    (hψ : PrimeSupported B₀ ψ) (hψb : BoundedOne ψ) (hψs : SupportedAt ψ S)
    (hprefix : PrefixSquareBound U T input) :
    WellFactorable (ψ * boxProduct input.toFinset B input.count) (S * T) := by
  have hS₀ : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hQ : 1 ≤ S * T := by
    simpa using mul_le_mul hS (hS.trans hST) zero_le_one hS₀.le
  have hordered : ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → C ≤ A → A * C = S * T →
      ∃ f g : ArithmeticFunction ℝ,
        BoundedOne f ∧ SupportedAt f A ∧ BoundedOne g ∧ SupportedAt g C ∧
        ψ * boxProduct input.toFinset B input.count = f * g := by
    intro A C hA hC hCA hsplit
    have hSA := small_level_le_large_factor hS hST hA hCA hsplit
    have hM : 1 ≤ A / S := (le_div_iff₀ hS₀).mpr (by simpa using hSA)
    have hMN : A / S * C = T := by
      rw [div_mul_eq_mul_div]
      apply (div_eq_iff hS₀.ne').mpr
      simpa only [mul_comm S T] using hsplit
    have hp : PrefixSquareBound U (A / S * C) input := by
      simpa only [hMN] using hprefix
    obtain ⟨f, g, hf, hfs, hg, hgs, heq⟩ := list_smallWeight_boxProduct_factors
      input B U B₀ ψ hS₀.le hM hC hU hB hdisj hsep hψ hψb hψs hp
    have hcancel : S * (A / S) = A := by field_simp
    exact ⟨f, g, hf, by simpa only [hcancel] using hfs, hg, hgs, heq⟩
  have hall : ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → A * C = S * T →
      ∃ f g : ArithmeticFunction ℝ,
        BoundedOne f ∧ SupportedAt f A ∧ BoundedOne g ∧ SupportedAt g C ∧
        ψ * boxProduct input.toFinset B input.count = f * g := by
    intro A C hA hC hsplit
    rcases le_total C A with hCA | hAC
    · exact hordered A C hA hC hCA hsplit
    · obtain ⟨f, g, hf, hfs, hg, hgs, heq⟩ :=
        hordered C A hC hA hAC (by simpa only [mul_comm] using hsplit)
      exact ⟨g, f, hg, hgs, hf, hfs, heq.trans (mul_comm f g)⟩
  refine ⟨hQ, boundedOne_mul_of_disjoint hsep hψ
    (boxProduct_primeSupported _ _ _) hψb (boxProduct_boundedOne _ _ _ hdisj), ?_, hall⟩
  obtain ⟨f, g, _, hf, _, hg, heq⟩ := hall (S * T) 1 hQ le_rfl (mul_one _)
  rw [heq]
  simpa only [mul_one] using supportedAt_mul hf hg (le_trans zero_le_one hQ)

theorem admissible_smallWeight_wellFactorable {ι : Type*} [DecidableEq ι]
    {upper : Bool} (input : List ι) (B : ι → Finset ℕ) (b : ι → ℝ)
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ) {D ε θ : ℝ}
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hεθ : ε ≤ 1 + θ)
    (hadm : Admissible upper b D input)
    (hB : ∀ i ∈ input.toFinset, ∀ p ∈ B i, p.Prime → (p : ℝ) ≤ b i ^ (1 + θ))
    (hdisj : ∀ ⦃i⦄, i ∈ input.toFinset → ∀ ⦃j⦄, j ∈ input.toFinset →
      i ≠ j → Disjoint (B i) (B j))
    (hsep : Disjoint B₀ (input.toFinset.biUnion B))
    (hψ : PrimeSupported B₀ ψ) (hψb : BoundedOne ψ)
    (hψs : SupportedAt ψ (D ^ ε)) :
    WellFactorable (ψ * boxProduct input.toFinset B input.count) (D ^ (1 + ε + θ)) := by
  have hD₀ : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have heq : D ^ (1 + ε + θ) = D ^ ε * D ^ (1 + θ) := by
    rw [← Real.rpow_add hD₀]
    congr 1
    ring
  rw [heq]
  exact list_smallWeight_boxProduct_wellFactorable input B (fun i => b i ^ (1 + θ)) B₀ ψ
    (Real.one_le_rpow hD hε) (Real.rpow_le_rpow_of_exponent_le hD hεθ)
    (fun i hi => Real.rpow_nonneg (le_trans zero_le_one
      (hadm.one_le i (List.mem_toFinset.mp hi))) _) hB hdisj hsep hψ hψb hψs
    (admissible_dilated_prefix hadm hθ)

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFGeometricBoxes

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility

noncomputable def geometricLower (D ε θ : ℝ) (j : ℕ) : ℝ :=
  D ^ (ε ^ 2 * (1 + θ) ^ j)

theorem geometricLower_one_le {D ε θ : ℝ} (hD : 1 ≤ D) (hθ : 0 ≤ θ) (j : ℕ) :
    1 ≤ geometricLower D ε θ j :=
  Real.one_le_rpow hD (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _))

theorem geometricLower_monotone {D ε θ : ℝ} (hD : 1 ≤ D) (hθ : 0 ≤ θ) :
    Monotone (geometricLower D ε θ) := by
  intro i j hij
  exact Real.rpow_le_rpow_of_exponent_le hD
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hij) (sq_nonneg ε))

theorem geometricLower_succ {D ε θ : ℝ} (hD : 0 ≤ D) (j : ℕ) :
    geometricLower D ε θ (j + 1) = geometricLower D ε θ j ^ (1 + θ) := by
  unfold geometricLower
  rw [← Real.rpow_mul hD, pow_succ (1 + θ) j, mul_assoc]

noncomputable def geometricPrimeBox (P : Finset ℕ) (D ε θ : ℝ) (j : ℕ) : Finset ℕ :=
  P.filter (fun p => p.Prime ∧ geometricLower D ε θ j ≤ (p : ℝ) ∧
    (p : ℝ) < geometricLower D ε θ (j + 1))

@[simp]
theorem mem_geometricPrimeBox (P : Finset ℕ) (D ε θ : ℝ) (j p : ℕ) :
    p ∈ geometricPrimeBox P D ε θ j ↔ p ∈ P ∧ p.Prime ∧
      geometricLower D ε θ j ≤ (p : ℝ) ∧
      (p : ℝ) < geometricLower D ε θ (j + 1) := by
  classical
  simp only [geometricPrimeBox, Finset.mem_filter]

theorem geometricPrimeBox_upper (P : Finset ℕ) {D ε θ : ℝ} (hD : 0 ≤ D)
    (j p : ℕ) (hp : p ∈ geometricPrimeBox P D ε θ j) :
    (p : ℝ) < geometricLower D ε θ j ^ (1 + θ) := by
  rw [← geometricLower_succ hD]
  exact (mem_geometricPrimeBox _ _ _ _ _ _).mp hp |>.2.2.2

theorem geometricPrimeBox_disjoint (P : Finset ℕ) {D ε θ : ℝ}
    (hD : 1 ≤ D) (hθ : 0 ≤ θ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (geometricPrimeBox P D ε θ i) (geometricPrimeBox P D ε θ j) := by
  apply Finset.disjoint_left.mpr
  intro p hpi hpj
  obtain ⟨_, _, hil, hiu⟩ := (mem_geometricPrimeBox _ _ _ _ _ _).mp hpi
  obtain ⟨_, _, hjl, hju⟩ := (mem_geometricPrimeBox _ _ _ _ _ _).mp hpj
  rcases lt_or_gt_of_ne hij with h | h
  · have hm := geometricLower_monotone (ε := ε) hD hθ (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hm.trans hjl)) hiu
  · have hm := geometricLower_monotone (ε := ε) hD hθ (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hm.trans hil)) hju

noncomputable def geometricSmallPrimes (P : Finset ℕ) (D ε : ℝ) : Finset ℕ :=
  P.filter (fun p => p.Prime ∧ (p : ℝ) < D ^ (ε ^ 2))

theorem geometricSmallPrimes_disjoint (P : Finset ℕ) {D ε θ : ℝ}
    (hD : 1 ≤ D) (hθ : 0 ≤ θ) (s : Finset ℕ) :
    Disjoint (geometricSmallPrimes P D ε) (s.biUnion (geometricPrimeBox P D ε θ)) := by
  classical
  simp only [Finset.disjoint_biUnion_right]
  intro j _
  apply Finset.disjoint_left.mpr
  intro p hp hpb
  have hsmall : (p : ℝ) < D ^ (ε ^ 2) := (Finset.mem_filter.mp hp).2.2
  have hlarge := ((mem_geometricPrimeBox _ _ _ _ _ _).mp hpb).2.2.1
  have hzero := geometricLower_monotone (ε := ε) hD hθ (Nat.zero_le j)
  have hbase : D ^ (ε ^ 2) ≤ geometricLower D ε θ j := by
    simpa only [geometricLower, pow_zero, mul_one] using hzero
  exact (not_lt_of_ge (hbase.trans hlarge)) hsmall

noncomputable def geometricBoxTerm (P : Finset ℕ) (D ε θ : ℝ)
    (input : List ℕ) (ψ : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ψ * boxProduct input.toFinset (geometricPrimeBox P D ε θ) input.count

theorem geometricBoxTerm_wellFactorable (P : Finset ℕ)
    {upper : Bool} {D ε θ : ℝ} (input : List ℕ) (ψ : ArithmeticFunction ℝ)
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hεθ : ε ≤ 1 + θ)
    (hadm : Admissible upper (geometricLower D ε θ) D input)
    (hψp : PrimeSupported (geometricSmallPrimes P D ε) ψ)
    (hψb : BoundedOne ψ) (hψs : SupportedAt ψ (D ^ ε)) :
    WellFactorable (geometricBoxTerm P D ε θ input ψ) (D ^ (1 + ε + θ)) := by
  apply admissible_smallWeight_wellFactorable input (geometricPrimeBox P D ε θ)
    (geometricLower D ε θ) (geometricSmallPrimes P D ε) ψ hD hε hθ hεθ hadm
  · intro j _ p hp _
    exact (geometricPrimeBox_upper P (le_trans zero_le_one hD) j p hp).le
  · intro i _ j _ hij
    exact geometricPrimeBox_disjoint P hD hθ hij
  · exact geometricSmallPrimes_disjoint P hD hθ _
  · exact hψp
  · exact hψb
  · exact hψs

theorem iwaniec_boxTerm_wellFactorable (P : Finset ℕ)
    {upper : Bool} {D ε : ℝ} (input : List ℕ) (ψ : ArithmeticFunction ℝ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hadm : Admissible upper (geometricLower D ε (ε ^ 9)) D input)
    (hψp : PrimeSupported (geometricSmallPrimes P D ε) ψ)
    (hψb : BoundedOne ψ) (hψs : SupportedAt ψ (D ^ ε)) :
    WellFactorable (geometricBoxTerm P D ε (ε ^ 9) input ψ) (D ^ (1 + ε + ε ^ 9)) :=
  geometricBoxTerm_wellFactorable P input ψ (by linarith) hε.le
    (pow_nonneg hε.le _) (by nlinarith [pow_nonneg hε.le 9]) hadm hψp hψb hψs

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFBoxSquarefree

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open ArithmeticFunction Finset

theorem primeBox_pow_squarefree (B : Finset ℕ) (k : ℕ) {n : ℕ}
    (hn : Squarefree n) (hB : n.primeFactors ⊆ B)
    (hk : cardFactors n = k) :
    (primeBox B ^ k) n = k.factorial := by
  induction k generalizing n with
  | zero =>
      have hn1 : n = 1 :=
        (cardFactors_eq_zero_iff_eq_zero_or_one.mp hk).resolve_left hn.ne_zero
      simp [hn1]
  | succ k ih =>
      have hcard : n.primeFactors.card = k + 1 := by
        calc
          n.primeFactors.card = n.primeFactorsList.length :=
            List.toFinset_card_of_nodup
              ((Nat.squarefree_iff_nodup_primeFactorsList hn.ne_zero).mp hn)
          _ = k + 1 := hk
      rw [pow_succ', primeBox_mul_apply]
      calc
        (∑ p ∈ n.primeFactors,
            if p ∈ B then (primeBox B ^ k) (n / p) else 0) =
          ∑ _p ∈ n.primeFactors, k.factorial := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [ite_eq_left (hB hp)]
            have hd : n / p ∣ n :=
              ⟨p, (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)).symm⟩
            apply ih (fun x hx => hn x (dvd_trans hx hd))
              ((Nat.primeFactors_mono hd hn.ne_zero).trans hB)
            have hcount := cardFactors_div_prime_add_one hp
            omega
        _ = (k + 1) * k.factorial := by simp [hcard]
        _ = (k + 1).factorial := (Nat.factorial_succ k).symm

theorem boxWeight_squarefree_eq_one (B : Finset ℕ) (k : ℕ) {n : ℕ}
    (hn : Squarefree n) (hB : n.primeFactors ⊆ B)
    (hk : cardFactors n = k) :
    boxWeight B k n = 1 := by
  rw [boxWeight_apply, primeBox_pow_squarefree B k hn hB hk]
  exact div_self (by exact_mod_cast Nat.factorial_ne_zero k)

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFBoxCoefficients

namespace MathlibNt.SieveTheory.LiLiuPrereqWF

open ArithmeticFunction Finset

theorem mul_apply_of_primeSupported {B C : Finset ℕ} (hBC : Disjoint B C)
    {f g : ArithmeticFunction ℝ} (hf : PrimeSupported B f) (hg : PrimeSupported C g)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmB : m.primeFactors ⊆ B) (hnC : n.primeFactors ⊆ C) :
    (f * g) (m * n) = f m * g n := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_single_of_mem (m, n)
    (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, mul_ne_zero hm hn⟩)
  intro d hd hne
  by_contra hterm
  obtain ⟨hfd, hgd⟩ := mul_ne_zero_iff.mp hterm
  have hd0 : d.1 ≠ 0 := by
    rintro h
    exact hfd (by simp [h])
  have hd1 : d.2 ≠ 0 := by
    rintro h
    exact hgd (by simp [h])
  have heq := (Nat.mem_divisorsAntidiagonal.mp hd).1
  have hdn := coprime_of_separated_primes hBC hd0 hn (hf _ hfd) hnC
  have hmd := coprime_of_separated_primes hBC hm hd1 hmB (hg _ hgd)
  have hfirst : d.1 = m := by
    apply Nat.dvd_antisymm
    · apply hdn.dvd_of_dvd_mul_right
      rw [← heq]
      exact dvd_mul_right _ _
    · apply hmd.dvd_of_dvd_mul_right
      rw [heq]
      exact dvd_mul_right _ _
  apply hne
  apply Prod.ext hfirst
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm)
  simpa only [hfirst] using heq

theorem boxWeight_squarefree_eq_indicator (B : Finset ℕ) (k : ℕ) {n : ℕ}
    (hn : Squarefree n) :
    boxWeight B k n = if n.primeFactors ⊆ B ∧ n.primeFactors.card = k then 1 else 0 := by
  have hcard : cardFactors n = n.primeFactors.card := by
    exact (List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hn.ne_zero).mp hn)).symm
  by_cases hB : n.primeFactors ⊆ B
  · by_cases hk : n.primeFactors.card = k
    · rw [ite_eq_left ⟨hB, hk⟩]
      exact boxWeight_squarefree_eq_one B k hn hB (hcard.trans hk)
    · rw [ite_eq_right (fun h => hk h.2), boxWeight_apply,
        primeBox_pow_eq_zero_of_cardFactors_ne B k n (by simpa [hcard] using hk)]
      simp
  · rw [ite_eq_right (fun h => hB h.1)]
    by_contra hne
    exact hB (boxWeight_primeSupported B k n hne)

private theorem wu1720_squarefree_prime_product (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (P.prod id) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => ?_) (fun p hp => (hP p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)

private theorem wu1720_split_prime_product (P B : Finset ℕ) :
    (P ∩ B).prod id * (P \ B).prod id = P.prod id := by
  rw [← Finset.prod_union]
  · congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · exact Finset.disjoint_left.mpr
      (fun p hp hq => (Finset.mem_sdiff.mp hq).2 (Finset.mem_inter.mp hp).2)

private theorem wu1720_boxProduct_primeProduct_of_subset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (k : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hsub : P ⊆ s.biUnion B) :
    boxProduct s B k (P.prod id) =
      if ∀ i ∈ s, (P ∩ B i).card = k i then 1 else 0 := by
  induction s using Finset.induction_on generalizing P with
  | empty =>
      have hP0 : P = ∅ := Finset.subset_empty.mp (by simpa using hsub)
      simp [boxProduct, hP0]
  | @insert i s hi ih =>
      have hpair : ∀ ⦃j⦄, j ∈ s → ∀ ⦃l⦄, l ∈ s → j ≠ l → Disjoint (B j) (B l) :=
        fun _ hj _ hl hjl =>
          hdisj (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hl) hjl
      have his : Disjoint (B i) (s.biUnion B) := by
        simp only [Finset.disjoint_biUnion_right]
        intro j hj
        exact hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
          (by intro heq; exact hi (heq ▸ hj))
      have hPL : ∀ p ∈ P ∩ B i, p.Prime :=
        fun p hp => hP p (Finset.mem_inter.mp hp).1
      have hPR : ∀ p ∈ P \ B i, p.Prime :=
        fun p hp => hP p (Finset.mem_sdiff.mp hp).1
      have hRsub : P \ B i ⊆ s.biUnion B := by
        intro p hp
        have hm := hsub (Finset.mem_sdiff.mp hp).1
        rw [Finset.biUnion_insert, Finset.mem_union] at hm
        exact hm.resolve_left (Finset.mem_sdiff.mp hp).2
      have hpfL : ((P ∩ B i).prod id).primeFactors = P ∩ B i :=
        Nat.primeFactors_prod hPL
      have hpfR : ((P \ B i).prod id).primeFactors = P \ B i :=
        Nat.primeFactors_prod hPR
      have hcounts : (∀ j ∈ s, ((P \ B i) ∩ B j).card = k j) ↔
          ∀ j ∈ s, (P ∩ B j).card = k j := by
        have hsets : ∀ j ∈ s, (P \ B i) ∩ B j = P ∩ B j := by
          intro j hj
          have hd := Finset.disjoint_left.mp
            (hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
              (by intro heq; exact hi (heq ▸ hj)))
          ext p
          simp only [Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · exact fun h => ⟨h.1.1, h.2⟩
          · exact fun h => ⟨⟨h.1, fun hp => hd hp h.2⟩, h.2⟩
        exact ⟨fun h j hj => (hsets j hj) ▸ h j hj,
          fun h j hj => (hsets j hj).symm ▸ h j hj⟩
      have hprod : boxProduct (insert i s) B k = boxWeight (B i) (k i) * boxProduct s B k := by
        simp only [boxProduct, Finset.prod_insert hi]
      rw [hprod, ← wu1720_split_prime_product P (B i),
        mul_apply_of_primeSupported his (boxWeight_primeSupported (B i) (k i))
          (boxProduct_primeSupported s B k)
          (wu1720_squarefree_prime_product _ hPL).ne_zero (wu1720_squarefree_prime_product _ hPR).ne_zero
          (by simpa only [hpfL] using (Finset.inter_subset_right : P ∩ B i ⊆ B i))
          (by simpa only [hpfR] using hRsub),
        boxWeight_squarefree_eq_indicator (B i) (k i) (wu1720_squarefree_prime_product _ hPL),
        ih hpair (P \ B i) hPR hRsub]
      simp only [hpfL, Finset.inter_subset_right, true_and, hcounts,
        Finset.forall_mem_insert]
      split_ifs <;> simp_all

theorem boxProduct_primeProduct_eq_indicator {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (k : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    boxProduct s B k (P.prod id) =
      if P ⊆ s.biUnion B ∧ (∀ i ∈ s, (P ∩ B i).card = k i) then 1 else 0 := by
  by_cases hsub : P ⊆ s.biUnion B
  · simpa only [hsub, true_and] using
      wu1720_boxProduct_primeProduct_of_subset s B k hdisj P hP hsub
  · rw [ite_eq_right (fun h => hsub h.1)]
    by_contra hne
    have hs := boxProduct_primeSupported s B k (P.prod id) hne
    exact hsub (by simpa only [id_eq, Nat.primeFactors_prod hP] using hs)

theorem smallWeight_boxProduct_primeProduct_eq_indicator {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (k : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ)
    (hsep : Disjoint B₀ (s.biUnion B)) (hψ : PrimeSupported B₀ ψ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (ψ * boxProduct s B k) (P.prod id) =
      if P ⊆ B₀ ∪ s.biUnion B ∧ (∀ i ∈ s, (P ∩ B i).card = k i)
      then ψ ((P ∩ B₀).prod id) else 0 := by
  by_cases hsub : P ⊆ B₀ ∪ s.biUnion B
  · have hPL : ∀ p ∈ P ∩ B₀, p.Prime :=
      fun p hp => hP p (Finset.mem_inter.mp hp).1
    have hPR : ∀ p ∈ P \ B₀, p.Prime :=
      fun p hp => hP p (Finset.mem_sdiff.mp hp).1
    have hRsub : P \ B₀ ⊆ s.biUnion B := by
      intro p hp
      exact (Finset.mem_union.mp (hsub (Finset.mem_sdiff.mp hp).1)).resolve_left
        (Finset.mem_sdiff.mp hp).2
    have hpfL : ((P ∩ B₀).prod id).primeFactors = P ∩ B₀ :=
      Nat.primeFactors_prod hPL
    have hpfR : ((P \ B₀).prod id).primeFactors = P \ B₀ :=
      Nat.primeFactors_prod hPR
    have hcounts : (∀ i ∈ s, ((P \ B₀) ∩ B i).card = k i) ↔
        ∀ i ∈ s, (P ∩ B i).card = k i := by
      have hsets : ∀ i ∈ s, (P \ B₀) ∩ B i = P ∩ B i := by
        intro i hi
        ext p
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · exact fun h => ⟨⟨h.1, fun hp => Finset.disjoint_left.mp hsep hp
            (Finset.mem_biUnion.mpr ⟨i, hi, h.2⟩)⟩, h.2⟩
      exact ⟨fun h i hi => (hsets i hi) ▸ h i hi,
        fun h i hi => (hsets i hi).symm ▸ h i hi⟩
    rw [← wu1720_split_prime_product P B₀,
      mul_apply_of_primeSupported hsep hψ (boxProduct_primeSupported s B k)
        (wu1720_squarefree_prime_product _ hPL).ne_zero (wu1720_squarefree_prime_product _ hPR).ne_zero
        (by simpa only [hpfL] using (Finset.inter_subset_right : P ∩ B₀ ⊆ B₀))
        (by simpa only [hpfR] using hRsub),
      boxProduct_primeProduct_eq_indicator s B k hdisj (P \ B₀) hPR]
    simp only [hsub, hRsub, true_and, hcounts]
    split_ifs <;> simp
  · rw [ite_eq_right (fun h => hsub h.1)]
    by_contra hne
    have hs := primeSupported_mul hψ (boxProduct_primeSupported s B k) (P.prod id) hne
    exact hsub (by simpa only [id_eq, Nat.primeFactors_prod hP] using hs)

theorem smallWeight_boxProduct_squarefree_eq_indicator {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (k : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ)
    (hsep : Disjoint B₀ (s.biUnion B)) (hψ : PrimeSupported B₀ ψ)
    {n : ℕ} (hn : Squarefree n) :
    (ψ * boxProduct s B k) n =
      if n.primeFactors ⊆ B₀ ∪ s.biUnion B ∧
        (∀ i ∈ s, (n.primeFactors ∩ B i).card = k i)
      then ψ ((n.primeFactors ∩ B₀).prod id) else 0 := by
  simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hn] using
    smallWeight_boxProduct_primeProduct_eq_indicator s B k hdisj B₀ ψ hsep hψ
      n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

end MathlibNt.SieveTheory.LiLiuPrereqWF

end

section

-- Source: MathlibNt.SieveTheory.LiLiuPrereqWFPrimeSquareMass

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass

open Finset

open scoped BigOperators

noncomputable def harmonicSum (T : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 T, (n : ℝ)⁻¹

def badModuli (T : ℕ) (R : Finset ℕ) : Finset ℕ :=
  (Icc 1 T).filter fun n => ∃ p ∈ R, p ^ 2 ∣ n

theorem sum_multiples_le (T d : ℕ) (hd : 0 < d)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ (Icc 1 T).filter (d ∣ ·), f n ≤
      ∑ m ∈ Icc 1 T, f (d * m) := by
  have hsub : (Icc 1 T).filter (d ∣ ·) ⊆ (Icc 1 T).image (d * ·) := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hn, m, rfl⟩
    rcases mem_Icc.mp hn with ⟨hn1, hnT⟩
    apply mem_image.mpr
    refine ⟨m, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hm
      have : m = 0 := by omega
      simp [this] at hn1
    · exact (Nat.le_mul_of_pos_left m hd).trans hnT
  calc
    _ ≤ ∑ n ∈ (Icc 1 T).image (d * ·), f n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)
    _ = _ := sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h)

theorem inv_totient_le_divisor_sum (n : ℕ) (hn : 0 < n) :
    (n.totient : ℝ)⁻¹ ≤ ∑ _d ∈ n.divisors, (n : ℝ)⁻¹ := by
  have hφ : 0 < n.totient := Nat.totient_pos.mpr hn
  have h : n ≤ n.divisors.card * n.totient := by
    calc
      n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
      _ ≤ ∑ _d ∈ n.divisors, n.totient :=
        sum_le_sum fun d hd =>
          Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by simp
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hφR : 0 < (n.totient : ℝ) := by exact_mod_cast hφ
  have hR : (n : ℝ) ≤ (n.divisors.card : ℝ) * n.totient := by exact_mod_cast h
  simp only [sum_const, nsmul_eq_mul]
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hφR hnR]
  simpa using hR

theorem sum_inv_totient_le_harmonic_sq (T : ℕ) :
    ∑ n ∈ Icc 1 T, (n.totient : ℝ)⁻¹ ≤ harmonicSum T ^ 2 := by
  have hdiv (n : ℕ) (hn : n ∈ Icc 1 T) :
      n.divisors = (Icc 1 T).filter (· ∣ n) := by
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    rcases mem_Icc.mp hn with ⟨hn1, hnT⟩
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega),
        (Nat.le_of_dvd (by omega) hd).trans hnT⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  calc
    _ ≤ ∑ n ∈ Icc 1 T, ∑ _d ∈ n.divisors, (n : ℝ)⁻¹ :=
      sum_le_sum fun n hn => inv_totient_le_divisor_sum n (mem_Icc.mp hn).1
    _ = ∑ d ∈ Icc 1 T, ∑ n ∈ (Icc 1 T).filter (d ∣ ·), (n : ℝ)⁻¹ := by
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      rw [hdiv n hn, sum_filter]
    _ ≤ ∑ d ∈ Icc 1 T, ∑ m ∈ Icc 1 T, ((d * m : ℕ) : ℝ)⁻¹ :=
      sum_le_sum fun d hd => sum_multiples_le T d (mem_Icc.mp hd).1
        (fun n => (n : ℝ)⁻¹) (fun n => by positivity)
    _ = harmonicSum T ^ 2 := by
      simp_rw [Nat.cast_mul, mul_inv, ← mul_sum]
      rw [← sum_mul, ← pow_two]
      rfl

theorem sum_inv_totient_multiples_le (T d : ℕ) (hd : 0 < d) :
    ∑ n ∈ (Icc 1 T).filter (d ∣ ·), (n.totient : ℝ)⁻¹ ≤
      (d.totient : ℝ)⁻¹ * harmonicSum T ^ 2 := by
  calc
    _ ≤ ∑ m ∈ Icc 1 T, ((d * m).totient : ℝ)⁻¹ :=
      sum_multiples_le T d hd (fun n => (n.totient : ℝ)⁻¹)
        (fun n => by positivity)
    _ ≤ ∑ m ∈ Icc 1 T, (d.totient : ℝ)⁻¹ * (m.totient : ℝ)⁻¹ := by
      apply sum_le_sum
      intro m hm
      have hdφ : (0 : ℝ) < d.totient := by
        exact_mod_cast Nat.totient_pos.mpr hd
      have hmφ : (0 : ℝ) < m.totient := by
        exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hm).1
      have hmul : (d.totient : ℝ) * m.totient ≤ (d * m).totient := by
        exact_mod_cast Nat.totient_super_multiplicative d m
      simpa only [one_div, mul_inv] using
        one_div_le_one_div_of_le (mul_pos hdφ hmφ) hmul
    _ = (d.totient : ℝ)⁻¹ * ∑ m ∈ Icc 1 T, (m.totient : ℝ)⁻¹ :=
      (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_totient_le_harmonic_sq T)
      (by positivity)

theorem badModuli_mass_le_totient_tail (T : ℕ) (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime) :
    ∑ n ∈ badModuli T R, (n.totient : ℝ)⁻¹ ≤
      (∑ p ∈ R, ((p ^ 2).totient : ℝ)⁻¹) * harmonicSum T ^ 2 := by
  calc
    _ = ∑ n ∈ Icc 1 T, if ∃ p ∈ R, p ^ 2 ∣ n then (n.totient : ℝ)⁻¹ else 0 :=
      sum_filter ..
    _ ≤ ∑ n ∈ Icc 1 T, ∑ p ∈ R, if p ^ 2 ∣ n then (n.totient : ℝ)⁻¹ else 0 := by
      apply sum_le_sum
      intro n _
      split_ifs with hn
      · obtain ⟨p, hp, hpn⟩ := hn
        have hsingle := single_le_sum (s := R) (a := p)
            (f := fun p => if p ^ 2 ∣ n then (n.totient : ℝ)⁻¹ else 0)
            (fun q _ => by split_ifs <;> positivity) hp
        rw [ite_eq_left hpn] at hsingle
        exact hsingle
      · exact sum_nonneg fun p _ => by split_ifs <;> positivity
    _ = ∑ p ∈ R, ∑ n ∈ (Icc 1 T).filter (p ^ 2 ∣ ·), (n.totient : ℝ)⁻¹ := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ p ∈ R, ((p ^ 2).totient : ℝ)⁻¹ * harmonicSum T ^ 2 :=
      sum_le_sum fun p hp => sum_inv_totient_multiples_le T (p ^ 2)
        (pow_pos (hR p hp).pos _)
    _ = _ := (sum_mul ..).symm

theorem inv_totient_prime_sq_le {p : ℕ} (hp : p.Prime) :
    ((p ^ 2).totient : ℝ)⁻¹ ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hφ : ((p ^ 2).totient : ℝ) = (p : ℝ) * (p - 1) := by
    rw [show p ^ 2 = p ^ (1 + 1) from rfl, Nat.totient_prime_pow_succ hp]
    simp only [pow_one, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
  have hφpos : (0 : ℝ) < (p ^ 2).totient := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos 2)
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hφpos (by positivity)]
  rw [hφ]
  nlinarith

theorem badModuli_mass_le_prime_sq_tail (T : ℕ) (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime) :
    ∑ n ∈ badModuli T R, (n.totient : ℝ)⁻¹ ≤
      2 * (∑ p ∈ R, ((p : ℝ) ^ 2)⁻¹) * harmonicSum T ^ 2 := by
  refine (badModuli_mass_le_totient_tail T R hR).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [mul_sum]
  exact sum_le_sum fun p hp => inv_totient_prime_sq_le (hR p hp)

theorem sum_inv_sq_le_of_lower_bound (R : Finset ℕ) (u : ℝ) (hu : 0 < u)
    (hR : ∀ p ∈ R, u ≤ p) :
    ∑ p ∈ R, ((p : ℝ) ^ 2)⁻¹ ≤ 2 / u := by
  have hc : 1 ≤ ⌈u⌉₊ := Nat.one_le_ceil_iff.mpr hu
  have hsub : R ⊆ Ioo (⌈u⌉₊ - 1) (R.sup id + 1) := by
    intro p hp
    have hlo : ⌈u⌉₊ ≤ p := Nat.ceil_le.mpr (hR p hp)
    have hhi : p ≤ R.sup id := le_sup (f := id) hp
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  have hcut : ((⌈u⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈u⌉₊ : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hc
  calc
    _ ≤ ∑ p ∈ Ioo (⌈u⌉₊ - 1) (R.sup id + 1), ((p : ℝ) ^ 2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ ≤ 2 / (((⌈u⌉₊ - 1 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
    _ = 2 / (⌈u⌉₊ : ℝ) := by rw [hcut]
    _ ≤ 2 / u := div_le_div_of_nonneg_left (by norm_num) hu (Nat.le_ceil u)

theorem badModuli_mass_le_harmonic (T : ℕ) (R : Finset ℕ) (u : ℝ)
    (hu : 0 < u) (hprime : ∀ p ∈ R, p.Prime) (hlower : ∀ p ∈ R, u ≤ p) :
    ∑ n ∈ badModuli T R, (n.totient : ℝ)⁻¹ ≤
      (4 / u) * harmonicSum T ^ 2 := by
  calc
    _ ≤ 2 * (∑ p ∈ R, ((p : ℝ) ^ 2)⁻¹) * harmonicSum T ^ 2 :=
      badModuli_mass_le_prime_sq_tail T R hprime
    _ ≤ 2 * (2 / u) * harmonicSum T ^ 2 := by
      gcongr
      exact sum_inv_sq_le_of_lower_bound R u hu hlower
    _ = _ := by ring

theorem harmonicSum_nonneg (T : ℕ) : 0 ≤ harmonicSum T :=
  sum_nonneg fun n _ => by positivity

theorem harmonicSum_le_one_add_log (T : ℕ) :
    harmonicSum T ≤ 1 + Real.log T := by
  simpa only [harmonicSum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast] using harmonic_le_one_add_log T

theorem badModuli_mass_le_log (T : ℕ) (R : Finset ℕ) (u : ℝ)
    (hu : 0 < u) (hprime : ∀ p ∈ R, p.Prime) (hlower : ∀ p ∈ R, u ≤ p) :
    ∑ n ∈ badModuli T R, (n.totient : ℝ)⁻¹ ≤
      (4 / u) * (1 + Real.log T) ^ 2 := by
  refine (badModuli_mass_le_harmonic T R u hu hprime hlower).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_left₀ (harmonicSum_nonneg T) (harmonicSum_le_one_add_log T) 2

end MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryG9Scale

noncomputable section

open Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem g9Scale_eventually_const_mul_rpow_le (C p q : ℝ) (hpq : p < q) :
    ∀ᶠ N : ℝ in atTop, C * N ^ p ≤ N ^ q := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hpq)).eventually
    (eventually_ge_atTop C), eventually_gt_atTop (0 : ℝ)] with N hC hN
  calc
    C * N ^ p ≤ N ^ (q - p) * N ^ p :=
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hN.le p)
    _ = N ^ q := by rw [← Real.rpow_add hN]; congr 1; ring

theorem g9Scale_eventually_power_endpoints (K ε α : ℝ) (hK : 1 ≤ K)
    (hε : 0 < ε) (hεα : ε < α) :
    ∀ᶠ N : ℝ in atTop,
      (4 * N) ^ ε ≤ N ^ α / 2 ∧
      N ^ (1 / 10 : ℝ) ≤ (N / K) ^ (1 / 10 + ε / 10 : ℝ) := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  filter_upwards [g9Scale_eventually_const_mul_rpow_le (2 * (4 : ℝ) ^ ε) ε α hεα,
    g9Scale_eventually_const_mul_rpow_le (K ^ (1 / 10 + ε / 10 : ℝ))
      (1 / 10) (1 / 10 + ε / 10) (by linarith),
    eventually_gt_atTop (0 : ℝ)] with N hlo hhi hN
  constructor
  · rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hN.le]
    linarith
  · rw [Real.div_rpow hN.le hK0.le]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hK0 _)).mpr
    simpa [mul_comm] using hhi

theorem g9Scale_eventually_local_global (K ε α : ℝ) (hK : 1 ≤ K)
    (hε : 0 < ε) (hεα : ε < α) (_hα : α ≤ (1 / 10 : ℝ)) :
    ∀ᶠ N : ℝ in atTop, ∀ x T : ℝ,
      N / K ≤ x → x ≤ 4 * N → N ^ α / 2 ≤ T → T ≤ N ^ (1 / 10 : ℝ) →
      let ν := Real.log T / Real.log x
      1 < x ∧ 1 ≤ T ∧ T = x ^ ν ∧ ε ≤ ν ∧
        ν ≤ 1 / 10 + ε / 10 ∧ N ≤ K * x := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  filter_upwards [g9Scale_eventually_power_endpoints K ε α hK hε hεα,
    eventually_gt_atTop K] with N hpow hNK
  intro x T hNx hxN hNT hTN
  have hN : 0 < N := hK0.trans hNK
  have hx : 1 < x := by
    have : 1 < N / K := (lt_div_iff₀ hK0).mpr (by simpa using hNK)
    exact this.trans_le hNx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlo : x ^ ε ≤ T :=
    (Real.rpow_le_rpow hx0.le hxN hε.le).trans (hpow.1.trans hNT)
  have hT : 1 ≤ T := (Real.one_le_rpow hx.le hε.le).trans hlo
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hid : T = x ^ (Real.log T / Real.log x) := by
    rw [Real.rpow_def_of_pos hx0]
    have hlog : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
    rw [mul_div_cancel₀ _ hlog, Real.exp_log hT0]
  have hhi : T ≤ x ^ (1 / 10 + ε / 10 : ℝ) :=
    hTN.trans (hpow.2.trans (Real.rpow_le_rpow (div_pos hN hK0).le hNx
      (by linarith)))
  refine ⟨hx, hT, hid, ?_, ?_, ?_⟩
  · exact (Real.rpow_le_rpow_left_iff hx).mp (by simpa only [← hid] using hlo)
  · exact (Real.rpow_le_rpow_left_iff hx).mp (by simpa only [← hid] using hhi)
  · have := (div_le_iff₀ hK0).mp hNx
    simpa [mul_comm] using this

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryG9ScaleLevel

noncomputable section

open Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem g9Scale_level_identity (x T ν ε : ℝ) (hx : 0 < x) (hT : T = x ^ ν) :
    x ^ ((5 - 5 * ν) / 9 - ε) = x ^ (5 / 9 - ε) / T ^ (5 / 9 : ℝ) := by
  rw [show (5 - 5 * ν) / 9 - ε = (5 / 9 - ε) - ν * (5 / 9) by ring,
    Real.rpow_sub hx, Real.rpow_mul hx.le, ← hT]

theorem g9Scale_eventually_level_numerator (K ε δ : ℝ) (hK : 1 ≤ K)
    (hε : ε ≤ (5 / 9 : ℝ)) (hδε : ε < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ x : ℝ, N / K ≤ x →
      N ^ (5 / 9 - δ) ≤ x ^ (5 / 9 - ε) := by
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  filter_upwards [g9Scale_eventually_const_mul_rpow_le (K ^ (5 / 9 - ε))
    (5 / 9 - δ) (5 / 9 - ε) (by linarith),
    eventually_gt_atTop (0 : ℝ)] with N hpay hN
  intro x hNx
  have hx0 : 0 < x := (div_pos hN hK0).trans_le hNx
  have hNKx : N ≤ K * x := by
    simpa [mul_comm] using (div_le_iff₀ hK0).mp hNx
  have hcomp := Real.rpow_le_rpow hN.le hNKx (sub_nonneg.mpr hε)
  rw [Real.mul_rpow hK0.le hx0.le] at hcomp
  exact le_of_mul_le_mul_left (hpay.trans hcomp) (Real.rpow_pos_of_pos hK0 _)

theorem g9Scale_eventually_local_global_and_level (K ε α δ : ℝ) (hK : 1 ≤ K)
    (hε : 0 < ε) (hεα : ε < α) (hα : α ≤ (1 / 10 : ℝ)) (hδε : ε < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ x T : ℝ,
      N / K ≤ x → x ≤ 4 * N → N ^ α / 2 ≤ T → T ≤ N ^ (1 / 10 : ℝ) →
      let ν := Real.log T / Real.log x
      1 < x ∧ 1 ≤ T ∧ T = x ^ ν ∧ ε ≤ ν ∧
        ν ≤ 1 / 10 + ε / 10 ∧ N ≤ K * x ∧
        N ^ (5 / 9 - δ) / T ^ (5 / 9 : ℝ) ≤ x ^ ((5 - 5 * ν) / 9 - ε) := by
  filter_upwards [g9Scale_eventually_local_global K ε α hK hε hεα hα,
    g9Scale_eventually_level_numerator K ε δ hK (by linarith) hδε] with N hscale hlevel
  intro x T hNx hxN hNT hTN
  obtain ⟨hx, hT, hid, hlo, hhi, hNKx⟩ := hscale x T hNx hxN hNT hTN
  refine ⟨hx, hT, hid, hlo, hhi, hNKx, ?_⟩
  rw [g9Scale_level_identity x T _ ε (zero_lt_one.trans hx) hid]
  exact div_le_div_of_nonneg_right (hlevel x hNx)
    (Real.rpow_nonneg (zero_le_one.trans hT) _)

theorem g9Scale_exists_threshold_local_global_and_level (K ε α δ : ℝ) (hK : 1 ≤ K)
    (hε : 0 < ε) (hεα : ε < α) (hα : α ≤ (1 / 10 : ℝ)) (hδε : ε < δ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → ∀ x T : ℝ,
      N / K ≤ x → x ≤ 4 * N → N ^ α / 2 ≤ T → T ≤ N ^ (1 / 10 : ℝ) →
      let ν := Real.log T / Real.log x
      1 < x ∧ 1 ≤ T ∧ T = x ^ ν ∧ ε ≤ ν ∧
        ν ≤ 1 / 10 + ε / 10 ∧ N ≤ K * x ∧
        N ^ (5 / 9 - δ) / T ^ (5 / 9 : ℝ) ≤ x ^ ((5 - 5 * ν) / 9 - ε) :=
  eventually_atTop.mp (g9Scale_eventually_local_global_and_level K ε α δ hK hε hεα hα hδε)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: U8Core

noncomputable section

open Finset

open scoped BigOperators

namespace U8Literal

abbrev Label := Σ _ : ℕ × ℕ, ℕ

abbrev Key := ℕ × ℕ × ℕ

def originalAlpha : ℝ := 100 / 1327

def gridIndex (ρ t : ℝ) : ℕ := ⌊Real.log t / Real.log ρ⌋₊

def gridKey (ρ : ℝ) (x : Label) : Key :=
  (gridIndex ρ x.1.1, gridIndex ρ x.1.2, gridIndex ρ x.2)

theorem gridIndex_bounds {ρ t : ℝ} (hρ : 1 < ρ) (ht : 1 ≤ t) :
    ρ ^ gridIndex ρ t ≤ t ∧ t < ρ ^ (gridIndex ρ t + 1) := by
  have hr : 0 < ρ := lt_trans zero_lt_one hρ
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hl : 0 < Real.log ρ := Real.log_pos hρ
  have hq : 0 ≤ Real.log t / Real.log ρ := div_nonneg (Real.log_nonneg ht) hl.le
  constructor
  · apply (Real.log_le_log_iff (pow_pos hr _) ht0).mp
    rw [Real.log_pow]
    exact (le_div_iff₀ hl).mp (Nat.floor_le hq)
  · apply (Real.log_lt_log_iff ht0 (pow_pos hr _)).mp
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one (Real.log t / Real.log ρ))

def shortPrimeSupport (N : ℕ) (ρ : ℝ) (k : Key) : Finset ℕ :=
  Ioc ⌊(⌈max (ρ^k.1) ((N : ℝ)^originalAlpha)⌉ : ℝ)-1⌋₊
    ⌊(⌈min (ρ^(k.1+1)) ((N : ℝ)^(1/10 : ℝ))⌉ : ℝ)-1⌋₊

def rectangleBeta (N n : ℕ) : ℝ := if n.Coprime N then (if n.Prime then 1 else 0) else 0

def longLabels (N : ℕ) (ρ : ℝ) (k : Key) : Finset (ℕ × ℕ) := by
  classical
  exact ((range (N+1)) ×ˢ (range (N+1))).filter fun t =>
    t.1.Prime ∧ t.2.Prime ∧ t.1.Coprime N ∧ t.1 ≤ t.2 ∧
    (N : ℝ)^(1/3 : ℝ) ≤ t.1 ∧
    ρ^k.2.1 ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) < ρ^(k.2.1+1) ∧
    ρ^k.2.2 ≤ (t.2 : ℝ) ∧ (t.2 : ℝ) < ρ^(k.2.2+1)

def longProducts (N : ℕ) (ρ : ℝ) (k : Key) : Finset ℕ := by
  classical
  exact (longLabels N ρ k).image fun t => t.1*t.2

def longAlpha (N : ℕ) (ρ : ℝ) (k : Key) (m : ℕ) : ℝ := by
  classical
  exact (((longLabels N ρ k).filter fun t => t.1*t.2=m).card : ℝ)

def weightedSequenceSifted {ι : Type*} (I : Finset ι) (a : ι → ℕ)
    (w : ι → ℝ) (P : Finset ℕ) : ℝ :=
  ∑ i ∈ I, w i * (if (a i).Coprime (P.prod id) then 1 else 0)

def output (N n m : ℕ) : ℕ := ((N : ℤ)-(m : ℤ)*n).natAbs

def rectangleSifted (N : ℕ) (ρ : ℝ) (k : Key) (P : Finset ℕ) : ℝ :=
  weightedSequenceSifted (longProducts N ρ k ×ˢ shortPrimeSupport N ρ k)
    (fun t => output N t.2 t.1)
    (fun t => longAlpha N ρ k t.1 * rectangleBeta N t.2) P

theorem long_sum (N : ℕ) (ρ : ℝ) (k : Key) (F : ℕ → ℝ) :
    (∑ t ∈ longLabels N ρ k, F (t.1*t.2)) =
      ∑ m ∈ longProducts N ρ k, longAlpha N ρ k m * F m := by
  classical
  have h := sum_fiberwise_of_maps_to
    (s := longLabels N ρ k) (t := longProducts N ρ k)
    (g := fun t : ℕ × ℕ => t.1*t.2)
    (fun t ht => mem_image_of_mem (fun t : ℕ × ℕ => t.1*t.2) ht)
    (fun t => F (t.1*t.2))
  rw [← h]
  apply sum_congr rfl
  intro m _
  calc
    _ = ∑ _t ∈ (longLabels N ρ k).filter (fun t => t.1*t.2=m), F m := by
      apply sum_congr rfl
      intro t ht
      rw [(mem_filter.mp ht).2]
    _ = _ := by simp only [sum_const, nsmul_eq_mul, longAlpha]

theorem rectangleSifted_labels (N : ℕ) (ρ : ℝ) (k : Key) (P : Finset ℕ) :
    rectangleSifted N ρ k P =
      ∑ n ∈ shortPrimeSupport N ρ k, ∑ t ∈ longLabels N ρ k,
        rectangleBeta N n * (if (output N n (t.1*t.2)).Coprime (P.prod id)
          then 1 else 0) := by
  classical
  unfold rectangleSifted weightedSequenceSifted
  rw [sum_product, sum_comm]
  apply sum_congr rfl
  intro n _
  rw [long_sum N ρ k (fun m => rectangleBeta N n *
    (if (output N n m).Coprime (P.prod id) then 1 else 0))]
  apply sum_congr rfl
  intro m _
  exact mul_assoc _ _ _

theorem labels_le_rectangle {N : ℕ} {ρ : ℝ} {k : Key} {P : Finset ℕ}
    (S : Finset Label)
    (hS : ∀ x ∈ S, x.1.1 ∈ shortPrimeSupport N ρ k ∧
      (x.1.2,x.2) ∈ longLabels N ρ k ∧ x.1.1.Prime ∧ x.1.1.Coprime N ∧
      (output N x.1.1 (x.1.2*x.2)).Coprime (P.prod id)) :
    (S.card : ℝ) ≤ rectangleSifted N ρ k P := by
  classical
  rw [rectangleSifted_labels]
  let f : Label → ℕ × (ℕ × ℕ) := fun x => (x.1.1,x.1.2,x.2)
  let W : ℕ × (ℕ × ℕ) → ℝ := fun t => rectangleBeta N t.1 *
    (if (output N t.1 (t.2.1*t.2.2)).Coprime (P.prod id) then 1 else 0)
  have hf : Function.Injective f := by
    intro x y h
    obtain ⟨⟨a,b⟩,c⟩ := x
    obtain ⟨⟨d,e⟩,g⟩ := y
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    rfl
  have hsub : S.image f ⊆ shortPrimeSupport N ρ k ×ˢ longLabels N ρ k := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_product.mpr ⟨(hS x hx).1,(hS x hx).2.1⟩
  have hw : ∀ t, 0 ≤ W t := by
    intro t
    dsimp [W, rectangleBeta]
    split_ifs <;> norm_num
  calc
    (S.card : ℝ) = ∑ x ∈ S, W (f x) := by
      calc
        _ = ∑ _x ∈ S, (1 : ℝ) := by simp
        _ = _ := ?_
      apply sum_congr rfl
      intro x hx
      obtain ⟨_,_,hp,hc,hs⟩ := hS x hx
      dsimp only [W,f]
      rw [ite_eq_left hs]
      unfold rectangleBeta
      rw [ite_eq_left hc, ite_eq_left hp]
      norm_num
    _ = ∑ t ∈ S.image f, W t := (sum_image (fun _ _ _ _ h => hf h)).symm
    _ ≤ ∑ t ∈ shortPrimeSupport N ρ k ×ˢ longLabels N ρ k, W t :=
      sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hw t)
    _ = _ := by rw [sum_product]

end U8Literal

end

end

section

-- Source: U8Geometry

noncomputable section

open Finset

namespace U8Literal

theorem mem_halfOpenInterval {L U : ℝ} (hL : 1 ≤ L) (hU : 1 ≤ U) (n : ℕ) :
    n ∈ Ioc ⌊(⌈L⌉ : ℝ)-1⌋₊ ⌊(⌈U⌉ : ℝ)-1⌋₊ ↔ L ≤ (n : ℝ) ∧ (n : ℝ) < U := by
  have hlo : (0 : ℝ) ≤ (⌈L⌉ : ℝ)-1 := by have := Int.le_ceil L; linarith
  have hhi : (0 : ℝ) ≤ (⌈U⌉ : ℝ)-1 := by have := Int.le_ceil U; linarith
  rw [mem_Ioc, Nat.floor_lt hlo, Nat.le_floor_iff hhi]
  constructor
  · rintro ⟨hnL,hnU⟩
    have hzL : (⌈L⌉ : ℤ)-1 < (n : ℤ) := by exact_mod_cast hnL
    have hzU : (n : ℤ) ≤ (⌈U⌉ : ℤ)-1 := by exact_mod_cast hnU
    constructor
    · exact_mod_cast (Int.ceil_le.mp (show (⌈L⌉ : ℤ) ≤ (n : ℤ) by omega))
    · exact_mod_cast (Int.lt_ceil.mp (show (n : ℤ) < (⌈U⌉ : ℤ) by omega))
  · rintro ⟨hnL,hnU⟩
    have hzL : (⌈L⌉ : ℤ) ≤ (n : ℤ) := Int.ceil_le.mpr (by exact_mod_cast hnL)
    have hzU : (n : ℤ) < (⌈U⌉ : ℤ) := Int.lt_ceil.mpr (by exact_mod_cast hnU)
    constructor
    · exact_mod_cast (show (⌈L⌉ : ℤ)-1 < (n : ℤ) by omega)
    · exact_mod_cast (show (n : ℤ) ≤ (⌈U⌉ : ℤ)-1 by omega)

theorem mem_shortPrimeSupport {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 1 < ρ)
    (k : Key) (n : ℕ) : n ∈ shortPrimeSupport N ρ k ↔
      ρ^k.1 ≤ (n : ℝ) ∧ (N : ℝ)^originalAlpha ≤ n ∧
      (n : ℝ) < ρ^(k.1+1) ∧ (n : ℝ) < (N : ℝ)^(1/10 : ℝ) := by
  have hr : 1 ≤ ρ := hρ.le
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hU : (1 : ℝ) ≤ min (ρ^(k.1+1)) ((N : ℝ)^(1/10 : ℝ)) :=
    le_min (one_le_pow₀ hr) (Real.one_le_rpow hn (by norm_num))
  rw [shortPrimeSupport, mem_halfOpenInterval (le_max_of_le_left (one_le_pow₀ hr)) hU,
    max_le_iff, lt_min_iff]
  tauto

end U8Literal

end

end

section

-- Source: Hf4QuadModel

noncomputable section

namespace Hf4Quad

structure Cubic where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Cubic.eval (p : Cubic) (x : ℝ) : ℝ := p.a+p.b*x+p.c*x^2+p.d*x^3

def Cubic.norm (p : Cubic) : ℝ := |p.a|+|p.b|+|p.c|+|p.d|

def Model (f : ℝ → ℝ) (p : Cubic) (e : ℝ) : Prop :=
  ∀ x : ℝ, |x| ≤ 1 → |f x-p.eval x| ≤ e

theorem abs_monomial (a x : ℝ) (n : ℕ) (hx : |x| ≤ 1) : |a*x^n| ≤ |a| := by
  rw [abs_mul, abs_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg x) hx) (abs_nonneg a)).trans_eq (mul_one _)

theorem abs_poly6 (a b c d e f g x : ℝ) (hx : |x| ≤ 1) :
    |a+b*x+c*x^2+d*x^3+e*x^4+f*x^5+g*x^6| ≤
      |a|+|b|+|c|+|d|+|e|+|f|+|g| := by
  have hb : |b*x| ≤ |b| := by simpa using abs_monomial b x 1 hx
  have hc := abs_monomial c x 2 hx
  have hd := abs_monomial d x 3 hx
  have he := abs_monomial e x 4 hx
  have hf := abs_monomial f x 5 hx
  have hg := abs_monomial g x 6 hx
  calc
    _ ≤ |a+b*x+c*x^2+d*x^3+e*x^4+f*x^5|+|g*x^6| := abs_add_le _ _
    _ ≤ (|a+b*x+c*x^2+d*x^3+e*x^4|+|f*x^5|)+|g*x^6| := by gcongr; exact abs_add_le _ _
    _ ≤ ((|a+b*x+c*x^2+d*x^3|+|e*x^4|)+|f*x^5|)+|g*x^6| := by gcongr; exact abs_add_le _ _
    _ ≤ (((|a+b*x+c*x^2|+|d*x^3|)+|e*x^4|)+|f*x^5|)+|g*x^6| := by gcongr; exact abs_add_le _ _
    _ ≤ ((((|a+b*x|+|c*x^2|)+|d*x^3|)+|e*x^4|)+|f*x^5|)+|g*x^6| := by gcongr; exact abs_add_le _ _
    _ ≤ (((((|a|+|b*x|)+|c*x^2|)+|d*x^3|)+|e*x^4|)+|f*x^5|)+|g*x^6| := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith only [hb,hc,hd,he,hf,hg]

theorem Cubic.abs_eval (p : Cubic) (x : ℝ) (hx : |x| ≤ 1) : |p.eval x| ≤ p.norm := by
  simpa [Cubic.eval,Cubic.norm] using abs_poly6 p.a p.b p.c p.d 0 0 0 x hx

theorem Model.exact (p : Cubic) : Model p.eval p 0 := by
  intro x _
  simp

theorem Model.widen {f : ℝ → ℝ} {p q : Cubic} {e E : ℝ}
    (h : Model f p e) (hE : e+|p.a-q.a|+|p.b-q.b|+|p.c-q.c|+|p.d-q.d| ≤ E) :
    Model f q E := by
  intro x hx
  have hpq : |p.eval x-q.eval x| ≤ |p.a-q.a|+|p.b-q.b|+|p.c-q.c|+|p.d-q.d| := by
    have hh := (Cubic.abs_eval (⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d⟩ : Cubic) x hx)
    convert hh using 1
    · congr 1
      simp only [Cubic.eval]
      ring
    · rfl
  have hh := abs_add_le (f x-p.eval x) (p.eval x-q.eval x)
  rw [sub_add_sub_cancel] at hh
  linarith only [hh,h x hx,hpq,hE]

theorem Model.add {f g : ℝ → ℝ} {p q r : Cubic} {e d E : ℝ}
    (hf : Model f p e) (hg : Model g q d)
    (hE : e+d+|p.a+q.a-r.a|+|p.b+q.b-r.b|+|p.c+q.c-r.c|+|p.d+q.d-r.d| ≤ E) :
    Model (fun x => f x+g x) r E := by
  apply Model.widen (p := ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩) (e := e+d) _ hE
  intro x hx
  have he : f x+g x-(Cubic.eval ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩ x) =
      (f x-p.eval x)+(g x-q.eval x) := by simp only [Cubic.eval]; ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (hf x hx) (hg x hx))

end Hf4Quad

end

end

section

-- Source: Hf4QuadModelBasic

noncomputable section

namespace Hf4Quad

theorem Model.constant (a : ℝ) : Model (fun _ => a) ⟨a,0,0,0⟩ 0 := by
  intro x _
  simp [Cubic.eval]

end Hf4Quad

end

end

section

-- Source: AnalyticNumberTheory.Mertens.FinitePart

namespace AnalyticNumberTheory.Mertens

open Filter Topology Real Set MeasureTheory

noncomputable def primeAbelRemainder (u : ℝ) : ℂ :=
  (primeReciprocalSum ⌊Real.exp u⌋₊ : ℂ) -
    ((Real.log u + mertensSecondConstant : ℝ) : ℂ)

theorem stronglyMeasurable_primeAbelRemainder :
    StronglyMeasurable primeAbelRemainder := by
  have hfloor : Measurable (fun u : ℝ => ⌊Real.exp u⌋₊) :=
    Real.continuous_exp.measurable.nat_floor
  have hP : Measurable (fun u : ℝ => primeReciprocalSum ⌊Real.exp u⌋₊) :=
    (measurable_of_countable primeReciprocalSum).comp hfloor
  unfold primeAbelRemainder
  fun_prop

theorem primeAbelRemainder_eventually_inv_bound :
    ∃ C > 0, ∀ᶠ u : ℝ in atTop, ‖primeAbelRemainder u‖ ≤ C / u := by
  obtain ⟨C, hC, hbound⟩ := mertensSecond_eventually
  refine ⟨C, hC, ?_⟩
  have hexp : Tendsto Real.exp atTop atTop := Real.tendsto_exp_atTop
  filter_upwards [hexp.eventually hbound, eventually_gt_atTop (0 : ℝ)] with u hu hu0
  rw [primeAbelRemainder, ← Complex.ofReal_sub, Complex.norm_real]
  simpa [Real.log_exp, abs_of_pos hu0] using hu

theorem integrableOn_primeAbelRemainder_norm_div_Ioc {A : ℝ} (hA : 1 ≤ A) :
    IntegrableOn (fun u : ℝ => ‖primeAbelRemainder u‖ / u) (Ioc 1 A) := by
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => ‖primeAbelRemainder u‖ / u) volume := by
    exact (stronglyMeasurable_primeAbelRemainder.norm.measurable.div
      measurable_id).aestronglyMeasurable
  apply Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hmeas
    (M := primeReciprocalSum ⌊Real.exp A⌋₊ + Real.log A +
      |mertensSecondConstant|)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu1 : 1 < u := hu.1
  have hu0 : 0 < u := zero_lt_one.trans hu1
  have huA : u ≤ A := hu.2
  have hPA : primeReciprocalSum ⌊Real.exp u⌋₊ ≤
      primeReciprocalSum ⌊Real.exp A⌋₊ :=
    primeReciprocalSum_mono (Nat.floor_mono (Real.exp_le_exp.mpr huA))
  have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg hu1.le
  have hloguA : Real.log u ≤ Real.log A :=
    Real.strictMonoOn_log.monotoneOn hu0
      (lt_of_lt_of_le zero_lt_one hA) huA
  have hlogA0 : 0 ≤ Real.log A := Real.log_nonneg hA
  have hM0 : 0 ≤ primeReciprocalSum ⌊Real.exp A⌋₊ + Real.log A +
      |mertensSecondConstant| := by
    exact add_nonneg (add_nonneg (primeReciprocalSum_nonneg _) hlogA0) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hu0.le)]
  calc
    ‖primeAbelRemainder u‖ / u ≤
        (primeReciprocalSum ⌊Real.exp u⌋₊ +
          |Real.log u + mertensSecondConstant|) / u := by
      apply div_le_div_of_nonneg_right _ hu0.le
      rw [primeAbelRemainder, ← Complex.ofReal_sub, Complex.norm_real]
      calc
        |primeReciprocalSum ⌊Real.exp u⌋₊ -
            (Real.log u + mertensSecondConstant)| ≤
            |primeReciprocalSum ⌊Real.exp u⌋₊| +
              |Real.log u + mertensSecondConstant| := abs_sub _ _
        _ = _ := by rw [abs_of_nonneg (primeReciprocalSum_nonneg _)]
    _ ≤ (primeReciprocalSum ⌊Real.exp A⌋₊ + Real.log A +
          |mertensSecondConstant|) / u := by
      apply div_le_div_of_nonneg_right _ hu0.le
      calc
        primeReciprocalSum ⌊Real.exp u⌋₊ +
            |Real.log u + mertensSecondConstant| ≤
            primeReciprocalSum ⌊Real.exp u⌋₊ +
              (Real.log u + |mertensSecondConstant|) := by
          gcongr
          exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hlogu0])
        _ ≤ _ := by linarith
    _ ≤ primeReciprocalSum ⌊Real.exp A⌋₊ + Real.log A +
          |mertensSecondConstant| := div_le_self hM0 hu1.le

theorem tendsto_primeAbelRemainder_tail :
    Tendsto
      (fun ε : ℝ =>
        (ε : ℂ) * ∫ u : ℝ in Ioi 1,
          primeAbelRemainder u * (Real.exp (-(ε * u)) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _hC, hbound⟩ := primeAbelRemainder_eventually_inv_bound
  obtain ⟨A, hA⟩ := (eventually_atTop.1 hbound)
  let A' := max 1 A
  apply tendsto_mul_integral_exp_remainder_of_inv_tail
    (E := primeAbelRemainder) (a := 1) (A := A') (C := C)
  · norm_num
  · exact le_max_left _ _
  · exact stronglyMeasurable_primeAbelRemainder.aestronglyMeasurable.restrict
  · exact integrableOn_primeAbelRemainder_norm_div_Ioc (le_max_left _ _)
  · exact (stronglyMeasurable_primeAbelRemainder.norm.measurable.div
      measurable_id).aestronglyMeasurable.restrict
  · intro u hu
    exact hA u ((le_max_right 1 A).trans hu.le)

theorem integrableOn_primeAbelRemainder_norm_div_Ioi_one :
    IntegrableOn (fun u : ℝ => ‖primeAbelRemainder u‖ / u) (Ioi 1) := by
  obtain ⟨C, _hC, hbound⟩ := primeAbelRemainder_eventually_inv_bound
  obtain ⟨A, hA⟩ := (eventually_atTop.1 hbound)
  let A' := max 1 A
  apply integrableOn_norm_div_of_compact_of_inv_tail
    (E := primeAbelRemainder) (a := 1) (A := A') (C := C)
  · norm_num
  · exact le_max_left _ _
  · exact integrableOn_primeAbelRemainder_norm_div_Ioc (le_max_left _ _)
  · exact (stronglyMeasurable_primeAbelRemainder.norm.measurable.div
      measurable_id).aestronglyMeasurable.restrict
  · intro u hu
    exact hA u ((le_max_right 1 A).trans hu.le)

theorem integrableOn_primeAbelRemainder_mul_exp_tail
    (ε : ℝ) (hε : 0 < ε) :
    IntegrableOn
      (fun u : ℝ => primeAbelRemainder u *
        (Real.exp (-(ε * u)) : ℂ)) (Ioi 1) := by
  have hmajor : IntegrableOn
      (fun u : ℝ => (ε⁻¹ : ℝ) * (‖primeAbelRemainder u‖ / u)) (Ioi 1) :=
    integrableOn_primeAbelRemainder_norm_div_Ioi_one.const_mul ε⁻¹
  apply Integrable.mono' hmajor
  · exact (stronglyMeasurable_primeAbelRemainder.mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg)).stronglyMeasurable)
      |>.aestronglyMeasurable.restrict
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hk := mul_exp_neg_mul_le_inv hε hu0
    calc
      ‖primeAbelRemainder u‖ * Real.exp (-(ε * u)) =
          ε⁻¹ * (‖primeAbelRemainder u‖ *
            (ε * Real.exp (-(ε * u)))) := by field_simp
      _ ≤ ε⁻¹ * (‖primeAbelRemainder u‖ * u⁻¹) := by gcongr
      _ = ε⁻¹ * (‖primeAbelRemainder u‖ / u) := by rw [div_eq_mul_inv]

theorem integrableOn_primeAbelRemainder_Ioc_zero_one :
    IntegrableOn primeAbelRemainder (Ioc 0 1) := by
  have hPmeas : AEStronglyMeasurable
      (fun u : ℝ => (primeReciprocalSum ⌊Real.exp u⌋₊ : ℂ)) volume := by
    have hfloor : Measurable (fun u : ℝ => ⌊Real.exp u⌋₊) :=
      Real.continuous_exp.measurable.nat_floor
    exact (Complex.continuous_ofReal.measurable.comp
      ((measurable_of_countable primeReciprocalSum).comp hfloor)).aestronglyMeasurable
  have hP : IntegrableOn
      (fun u : ℝ => (primeReciprocalSum ⌊Real.exp u⌋₊ : ℂ)) (Ioc 0 1) := by
    apply Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne hPmeas
      (M := primeReciprocalSum ⌊Real.exp 1⌋₊)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (primeReciprocalSum_nonneg _)]
    exact primeReciprocalSum_mono
      (Nat.floor_mono (Real.exp_le_exp.mpr hu.2))
  have hlogWeighted : IntegrableOn
      (fun u : ℝ => (Real.log u : ℂ) * (Real.exp (-u) : ℂ)) (Ioc 0 1) :=
    integrableOn_complex_log_mul_exp_neg.mono_set Ioc_subset_Ioi_self
  have hlog : IntegrableOn (fun u : ℝ => (Real.log u : ℂ)) (Ioc 0 1) := by
    have hmul := hlogWeighted.mul_continuousOn_of_subset
      (Complex.continuous_ofReal.comp Real.continuous_exp).continuousOn
      measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
    refine hmul.congr_fun ?_ measurableSet_Ioc
    intro u hu
    change (Real.log u : ℂ) * (Real.exp (-u) : ℂ) *
      (Real.exp u : ℂ) = (Real.log u : ℂ)
    rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hconst : IntegrableOn
      (fun _ : ℝ => (mertensSecondConstant : ℂ)) (Ioc 0 1) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have ht := hP.sub (hlog.add hconst)
  refine ht.congr_fun ?_ measurableSet_Ioc
  intro u hu
  unfold primeAbelRemainder
  simp only [Pi.sub_apply, Pi.add_apply]
  push_cast
  ring

theorem tendsto_primeAbelRemainder_initial :
    Tendsto
      (fun ε : ℝ =>
        (ε : ℂ) * ∫ u : ℝ in Ioc 0 1,
          primeAbelRemainder u * (Real.exp (-(ε * u)) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let F : ℝ → ℝ → ℂ := fun ε u =>
    primeAbelRemainder u * (Real.exp (-(ε * u)) : ℂ)
  have hlim : ∀ᵐ u ∂μ, Tendsto (fun ε => F ε u)
      (𝓝[>] 0) (𝓝 (primeAbelRemainder u)) := by
    refine ae_of_all _ fun u => ?_
    have hcont : ContinuousAt (fun ε : ℝ => F ε u) 0 := by
      dsimp only [F]
      fun_prop
    simpa [F] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F ε) μ := by
    filter_upwards with ε
    exact (stronglyMeasurable_primeAbelRemainder.mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg)).stronglyMeasurable)
      |>.aestronglyMeasurable
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᵐ u ∂μ, ‖F ε u‖ ≤ ‖primeAbelRemainder u‖ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hε0 : 0 < ε := hε
    have hu0 : 0 < u := hu.1
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hε0.le hu0.le)))
  have hint : Integrable (fun u => ‖primeAbelRemainder u‖) μ :=
    integrableOn_primeAbelRemainder_Ioc_zero_one.norm
  have ht : Tendsto (fun ε => ∫ u, F ε u ∂μ) (𝓝[>] 0)
      (𝓝 (∫ u, primeAbelRemainder u ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence
      (F := F) (f := primeAbelRemainder) _ hmeas hbound hint hlim
  have hε : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  simpa [μ, F] using hε.mul ht

theorem integrableOn_primeAbelRemainder_mul_exp_initial
    (ε : ℝ) :
    IntegrableOn
      (fun u : ℝ => primeAbelRemainder u *
        (Real.exp (-(ε * u)) : ℂ)) (Ioc 0 1) := by
  exact integrableOn_primeAbelRemainder_Ioc_zero_one.mul_continuousOn_of_subset
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg)).continuousOn
    measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self

theorem tendsto_primeAbelRemainder_full :
    Tendsto
      (fun ε : ℝ =>
        (ε : ℂ) * ∫ u : ℝ in Ioi 0,
          primeAbelRemainder u * (Real.exp (-(ε * u)) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  have hsum := tendsto_primeAbelRemainder_initial.add
    tendsto_primeAbelRemainder_tail
  have hsum' : Tendsto
      (fun ε : ℝ =>
        ((ε : ℂ) * ∫ u : ℝ in Ioc 0 1,
          primeAbelRemainder u * (Real.exp (-(ε * u)) : ℂ)) +
        ((ε : ℂ) * ∫ u : ℝ in Ioi 1,
          primeAbelRemainder u * (Real.exp (-(ε * u)) : ℂ)))
      (𝓝[>] 0) (𝓝 0) := by simpa using hsum
  apply (tendsto_congr' ?_).mpr hsum'
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  have hε0 : 0 < ε := hε
  rw [← mul_add]
  congr 1
  rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (integrableOn_primeAbelRemainder_mul_exp_initial ε)
    (integrableOn_primeAbelRemainder_mul_exp_tail ε hε0)]
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one]

theorem integrableOn_primeAbelRemainder_mul_exp_full
    (ε : ℝ) (hε : 0 < ε) :
    IntegrableOn
      (fun u : ℝ => primeAbelRemainder u *
        (Real.exp (-(ε * u)) : ℂ)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact (integrableOn_primeAbelRemainder_mul_exp_initial ε).union
    (integrableOn_primeAbelRemainder_mul_exp_tail ε hε)

theorem primeAbel_integral_finitePart_identity
    (ε : ℝ) (hε : 0 < ε) :
    (ε : ℂ) *
          (∫ u : ℝ in Ioi 0,
            (primeReciprocalSum ⌊Real.exp u⌋₊ : ℂ) *
              (Real.exp (-(ε * u)) : ℂ)) +
        (Real.log ε : ℂ) =
      (-Real.eulerMascheroniConstant : ℂ) +
        (mertensSecondConstant : ℂ) +
          (ε : ℂ) * ∫ u : ℝ in Ioi 0,
            primeAbelRemainder u * (Real.exp (-(ε * u)) : ℂ) := by
  let K : ℝ → ℂ := fun u => (Real.exp (-(ε * u)) : ℂ)
  have hlog : IntegrableOn
      (fun u : ℝ => (Real.log u : ℂ) * K u) (Ioi 0) := by
    simpa [K] using integrableOn_complex_log_mul_exp_neg_mul ε hε
  have hexp : IntegrableOn K (Ioi 0) := by
    simpa [K] using integrableOn_complex_exp_neg_mul ε hε
  have hconst : IntegrableOn
      (fun u : ℝ => (mertensSecondConstant : ℂ) * K u) (Ioi 0) :=
    hexp.const_mul (mertensSecondConstant : ℂ)
  have hrem : IntegrableOn
      (fun u : ℝ => primeAbelRemainder u * K u) (Ioi 0) := by
    simpa [K] using integrableOn_primeAbelRemainder_mul_exp_full ε hε
  have hdecomp :
      (∫ u : ℝ in Ioi 0,
        (primeReciprocalSum ⌊Real.exp u⌋₊ : ℂ) * K u) =
        (∫ u : ℝ in Ioi 0, (Real.log u : ℂ) * K u) +
          (∫ u : ℝ in Ioi 0, (mertensSecondConstant : ℂ) * K u) +
            ∫ u : ℝ in Ioi 0, primeAbelRemainder u * K u := by
    have hfun : (fun u : ℝ =>
        (primeReciprocalSum ⌊Real.exp u⌋₊ : ℂ) * K u) =
        (fun u : ℝ =>
          ((Real.log u : ℂ) * K u +
            (mertensSecondConstant : ℂ) * K u) +
              primeAbelRemainder u * K u) := by
      funext u
      unfold primeAbelRemainder
      push_cast
      ring
    rw [hfun]
    have hadd := integral_add (hlog.add hconst) hrem
    have hadd' := integral_add hlog hconst
    simp only [Pi.add_apply] at hadd hadd'
    rw [hadd, hadd']
  rw [hdecomp, mul_add, mul_add]
  rw [show (∫ u : ℝ in Ioi 0, (mertensSecondConstant : ℂ) * K u) =
      (mertensSecondConstant : ℂ) * ∫ u : ℝ in Ioi 0, K u by
        rw [← integral_const_mul]]
  have hmass : (ε : ℂ) * (∫ u : ℝ in Ioi 0, K u) = 1 := by
    simpa [K] using complex_scaled_integral_exp_eq_one ε hε
  have hgamma : (ε : ℂ) *
        (∫ u : ℝ in Ioi 0, (Real.log u : ℂ) * K u) +
      (Real.log ε : ℂ) = (-Real.eulerMascheroniConstant : ℂ) := by
    simpa [K] using
      complex_scaled_integral_log_exp_eq_neg_eulerMascheroni ε hε
  have hB : (ε : ℂ) * (mertensSecondConstant : ℂ) *
      (∫ u : ℝ in Ioi 0, K u) = (mertensSecondConstant : ℂ) := by
    calc
      _ = (mertensSecondConstant : ℂ) *
          ((ε : ℂ) * ∫ u : ℝ in Ioi 0, K u) := by ring
      _ = _ := by rw [hmass, mul_one]
  have hB' : (ε : ℂ) * ((mertensSecondConstant : ℂ) *
      (∫ u : ℝ in Ioi 0, K u)) = (mertensSecondConstant : ℂ) := by
    rw [← mul_assoc, hB]
  rw [hB']
  calc
    ((ε : ℂ) * (∫ u : ℝ in Ioi 0, (Real.log u : ℂ) * K u) +
          (mertensSecondConstant : ℂ) +
            (ε : ℂ) * ∫ u : ℝ in Ioi 0,
              primeAbelRemainder u * K u) + (Real.log ε : ℂ) =
        ((ε : ℂ) * (∫ u : ℝ in Ioi 0, (Real.log u : ℂ) * K u) +
          (Real.log ε : ℂ)) + (mertensSecondConstant : ℂ) +
            (ε : ℂ) * ∫ u : ℝ in Ioi 0,
              primeAbelRemainder u * K u := by ring
    _ = _ := by rw [hgamma]

theorem tendsto_primeDirichlet_finitePart :
    Tendsto
      (fun ε : ℝ =>
        (∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + ε))) + Real.log ε)
      (𝓝[>] 0)
      (𝓝 (mertensSecondConstant - Real.eulerMascheroniConstant)) := by
  have hrem := tendsto_primeAbelRemainder_full
  have hrhs : Tendsto
      (fun ε : ℝ =>
        (-Real.eulerMascheroniConstant : ℂ) +
          (mertensSecondConstant : ℂ) +
            (ε : ℂ) * ∫ u : ℝ in Ioi 0,
              primeAbelRemainder u * (Real.exp (-(ε * u)) : ℂ))
      (𝓝[>] 0)
      (𝓝 ((mertensSecondConstant - Real.eulerMascheroniConstant : ℝ) : ℂ)) := by
    convert (tendsto_const_nhds.add hrem) using 1; push_cast; ring_nf
  have heq : (fun ε : ℝ =>
      (↑((∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + ε))) + Real.log ε) : ℂ))
      =ᶠ[𝓝[>] 0]
      (fun ε : ℝ =>
        (-Real.eulerMascheroniConstant : ℂ) +
          (mertensSecondConstant : ℂ) +
            (ε : ℂ) * ∫ u : ℝ in Ioi 0,
              primeAbelRemainder u * (Real.exp (-(ε * u)) : ℂ)) := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    rw [Complex.ofReal_add,
      realPrimeDirichletSum_eq_mul_integral_of_pos ε hε0,
      primeAbel_integral_log_change ε hε0]
    exact primeAbel_integral_finitePart_identity ε hε0
  have hcomplex : Tendsto
      (fun ε : ℝ =>
        (↑((∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + ε))) + Real.log ε) : ℂ))
      (𝓝[>] 0)
      (𝓝 ((mertensSecondConstant - Real.eulerMascheroniConstant : ℝ) : ℂ)) :=
    (tendsto_congr' heq).mpr hrhs
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hcomplex
  apply (tendsto_congr' ?_).mpr hre
  filter_upwards with ε
  exact (Complex.ofReal_re
    ((∑' p : Nat.Primes, (p : ℝ) ^ (-(1 + ε))) + Real.log ε)).symm

theorem mertensConstant_eq_eulerMascheroni :
    mertensSecondConstant + logarithmicCorrectionLimit =
      Real.eulerMascheroniConstant :=
  mertensConstant_eq_eulerMascheroni_of_primeFinitePart
    tendsto_primeDirichlet_finitePart

end AnalyticNumberTheory.Mertens

end

section

-- Source: AnalyticNumberTheory.Mertens.Theorems

namespace AnalyticNumberTheory.Mertens

open Filter Real

theorem primeProduct_mertens_isBigO :
    (fun n : ℕ => primeProduct n -
      exp (-Real.eulerMascheroniConstant) / log (n : ℝ)) =O[atTop]
      fun n => 1 / (log (n : ℝ)) ^ 2 :=
  primeProduct_mertens_isBigO_of_constant_eq
    mertensConstant_eq_eulerMascheroni

theorem primeProduct_mertens_nat :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      |primeProduct n - exp (-Real.eulerMascheroniConstant) / log (n : ℝ)| ≤
        C / (log (n : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ :=
    Asymptotics.bound_of_isBigO_nat_atTop primeProduct_mertens_isBigO
  refine ⟨C, hC, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) < n := by
    exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < log (n : ℝ) := log_pos hn1
  have hne : 1 / (log (n : ℝ)) ^ 2 ≠ 0 := by positivity
  simpa [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hlog)),
    div_eq_mul_inv] using hbound hne

end AnalyticNumberTheory.Mertens

end

section

-- Source: MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiEquation1053MinusFirstCrossing

open Set Filter Topology MeasureTheory intervalIntegral

open scoped Interval

namespace Section10Equation1053MinusFirstCrossing

open Section10Lemma1028

open Section10Lemma1028FirstCrossing

open Section10Equation1053

open Section10Equation1053NonCircular

set_option maxHeartbeats 1200000 in

structure MinusFirstCrossing
    (R ξ : ℝ → ℝ) (c β s₀ : ℝ) where
  s : ℝ
  slope : ℝ → ℝ
  beta_lt_s₀ : β < s₀
  s₀_lt_s : s₀ < s
  beta_add_one_le_s : β + 1 ≤ s
  slope_continuousAt : ContinuousAt slope s
  log_continuousOn : ContinuousOn (logEnvelopeMinus R ξ c) (Icc β s)
  hasDeriv : ∀ u ∈ Ioc β s,
    HasDerivAt (logEnvelopeMinus R ξ c) (slope u) u
  initial_neg : ∀ u ∈ Icc β s₀, slope u < 0
  before_crossing_neg : ∀ u, s₀ < u → u < s → slope u < 0
  crossing_nonneg : 0 ≤ slope s

set_option maxHeartbeats 1200000 in

lemma MinusFirstCrossing.slope_neg_before
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : MinusFirstCrossing R ξ c β s₀)
    {u : ℝ} (hβu : β ≤ u) (hus : u < w.s) :
    w.slope u < 0 := by
  by_cases hu : u ≤ s₀
  · exact w.initial_neg u ⟨hβu, hu⟩
  · exact w.before_crossing_neg u (lt_of_not_ge hu) hus

set_option maxHeartbeats 1200000 in

lemma MinusFirstCrossing.slope_at_crossing_eq_zero
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : MinusFirstCrossing R ξ c β s₀) :
    w.slope w.s = 0 := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  have hlim : Tendsto w.slope (𝓝[<] w.s) (𝓝 (w.slope w.s)) :=
    w.slope_continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hevent : ∀ᶠ u in 𝓝[<] w.s, w.slope u ≤ 0 := by
    filter_upwards [eventually_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hβs)] with u hus hβu
    exact (w.slope_neg_before hβu.le hus).le
  exact le_antisymm (le_of_tendsto hlim hevent) w.crossing_nonneg

set_option maxHeartbeats 1200000 in

lemma MinusFirstCrossing.stationary
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : MinusFirstCrossing R ξ c β s₀) :
    HasDerivAt (logEnvelopeMinus R ξ c) 0 w.s := by
  have hsI : w.s ∈ Ioc β w.s :=
    ⟨w.beta_lt_s₀.trans w.s₀_lt_s, le_rfl⟩
  simpa [w.slope_at_crossing_eq_zero] using w.hasDeriv w.s hsI

set_option maxHeartbeats 1200000 in

lemma MinusFirstCrossing.normalizedMinusBase_eq
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hξ : Proposition1020Xi ξ)
    (w : MinusFirstCrossing R ξ c β s₀) :
    normalizedMinusBase R ξ w.s = c := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  have hs0 : 0 < w.s := lt_of_lt_of_le
    (by linarith [h.beta_ge_one]) hβs.le
  have hRs : 0 < R w.s := h.positive w.s (by linarith)
  have hd := lemma1028_logEnvelopeMinus_hasDerivAt hξ (c := c) hs0 hRs
    (h.original_dde w.s hβs)
  have hz := w.stationary
  have heq := hz.unique hd
  dsimp [normalizedMinusBase] at *
  linarith

set_option maxHeartbeats 1200000 in

lemma MinusFirstCrossing.log_antitoneOn
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : MinusFirstCrossing R ξ c β s₀) :
    AntitoneOn (logEnvelopeMinus R ξ c) (Icc β w.s) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc β w.s) w.log_continuousOn
  · intro u hu
    have huIoo : u ∈ Ioo β w.s := by
      simpa only [interior_Icc] using hu
    exact (w.hasDeriv u ⟨huIoo.1, huIoo.2.le⟩).hasDerivWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    exact (w.slope_neg_before hu.1.le hu.2).le

set_option maxHeartbeats 1200000 in

lemma envelopeMinus_eq_exp_logEnvelopeMinus_of_pos
    {R ξ : ℝ → ℝ} {c t : ℝ} (hRt : 0 < R t) :
    envelopeMinus R ξ c t = Real.exp (logEnvelopeMinus R ξ c t) := by
  rw [logEnvelopeMinus, envelopeMinus, phiMinus]
  calc
    R t * Real.exp (xiPhase ξ t - c * t) =
        Real.exp (Real.log (R t)) * Real.exp (xiPhase ξ t - c * t) := by
          rw [Real.exp_log hRt]
    _ = Real.exp (Real.log (R t) + (xiPhase ξ t - c * t)) := by
          rw [Real.exp_add]
    _ = Real.exp (Real.log (R t) + xiPhase ξ t - c * t) := by
          congr 1
          ring

set_option maxHeartbeats 1200000 in

lemma MinusFirstCrossing.envelope_antitoneOn
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (w : MinusFirstCrossing R ξ c β s₀) :
    AntitoneOn (envelopeMinus R ξ c) (Icc β w.s) := by
  intro x hx y hy hxy
  have hRx : 0 < R x := h.positive x (by linarith [hx.1])
  have hRy : 0 < R y := h.positive y (by linarith [hy.1])
  rw [envelopeMinus_eq_exp_logEnvelopeMinus_of_pos hRx,
    envelopeMinus_eq_exp_logEnvelopeMinus_of_pos hRy]
  exact Real.exp_le_exp.mpr (w.log_antitoneOn hx hy hxy)

set_option maxHeartbeats 1200000 in

theorem MinusFirstCrossing.window_order
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (w : MinusFirstCrossing R ξ c β s₀)
    {t : ℝ} (ht : t ∈ Icc (w.s - 1) w.s) :
    envelopeMinus R ξ c t ≤ envelopeMinus R ξ c (w.s - 1) ∧
      envelopeMinus R ξ c w.s ≤ envelopeMinus R ξ c t := by
  have hleftI : w.s - 1 ∈ Icc β w.s := by
    constructor <;> linarith [w.beta_add_one_le_s]
  have htI : t ∈ Icc β w.s := by
    exact ⟨by linarith [w.beta_add_one_le_s, ht.1], ht.2⟩
  have hsI : w.s ∈ Icc β w.s :=
    ⟨by linarith [w.beta_add_one_le_s], le_rfl⟩
  exact ⟨w.envelope_antitoneOn h hleftI htI ht.1,
    w.envelope_antitoneOn h htI hsI ht.2⟩

set_option maxHeartbeats 1200000 in

theorem pairing_le_leftEndpoint_kernel
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (w : MinusFirstCrossing R ξ c β s₀)
    (hs2 : 2 ≤ w.s)
    (hprodInt : IntervalIntegrable
      (fun t => envelopeMinus R ξ c t *
        Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t))
      volume (w.s - 1) w.s)
    (hkernelInt : IntervalIntegrable
      (fun t => Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t))
      volume (w.s - 1) w.s) :
    w.s * explicitKappaOneAdjointPlus w.s * R w.s ≤
      envelopeMinus R ξ c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t)) := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  rw [explicit_pairing_weighted_identity h hadj hβs hs2 (ξ := ξ) (c := c)]
  calc
    (∫ t in w.s - 1..w.s,
        envelopeMinus R ξ c t *
          Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t)) ≤
      ∫ t in w.s - 1..w.s,
        envelopeMinus R ξ c (w.s - 1) *
          Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t) := by
            apply intervalIntegral.integral_mono_on (by linarith)
            · exact hprodInt
            · exact hkernelInt.const_mul _
            · intro t ht
              exact mul_le_mul_of_nonneg_right
                ((w.window_order h ht).1) (Real.exp_pos _).le
    _ = envelopeMinus R ξ c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t)) := by
            rw [intervalIntegral.integral_const_mul]

end Section10Equation1053MinusFirstCrossing

end

section

-- Source: Hf4QuadRationalModelCore

namespace Hf4Quad.RationalModel

def Certificate.cubic (p : Certificate) : Cubic :=
  ⟨p.a, p.b, p.c, p.d⟩

def Certificate.Valid (p : Certificate) (f : ℝ → ℝ) : Prop :=
  Model f p.cubic (p.error : ℝ)

theorem Certificate.Valid.add {p q r : Certificate} {f g : ℝ → ℝ}
    (hf : p.Valid f) (hg : q.Valid g) (h : addCondition p q r) :
    r.Valid (fun x => f x+g x) := by
  apply Model.add hf hg
  have hh := (Rat.cast_le (K := ℝ)).mpr h
  simpa [Certificate.cubic] using hh

theorem constant (a : ℚ) : (⟨a,0,0,0,0⟩ : Certificate).Valid (fun _ => (a : ℝ)) := by
  simpa [Certificate.Valid, Certificate.cubic] using Model.constant (a : ℝ)

end Hf4Quad.RationalModel

end

section

-- Source: Hf4RadicalBounds

noncomputable section

namespace Hf4Target

theorem radical_bounds : (3872983346207/1000000000000 : ℝ) < TerminalE.radical ∧
    TerminalE.radical < 3872983346208/1000000000000 := by
  have hp := TerminalE.radical_pos
  have hs := TerminalE.radical_sq
  constructor <;> nlinarith only [hp, hs]

end Hf4Target

end

end

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.Order.Interval.Set.Monotone
import Conjectures.QuantumProblems.SicAllDimensions.P005
import Conjectures.QuantumProblems.SicAllDimensions.P015
import Conjectures.QuantumProblems.SicAllDimensions.P047

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
open scoped NNReal
namespace SIC
variable {L : Type*} [Field L] (v : Valuation L ℝ≥0)
def qBinomial (q : L) : ℕ → ℕ → L
  | _, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, j + 1 => qBinomial q i j + q ^ (j + 1) * qBinomial q i (j + 1)
private lemma qBinomial_numerator_succ {q : L} (hq : q ≠ 0) (i j : ℕ) :
    (∏ r ∈ Finset.range (j + 1), (1 - q ^ (i + 1) * q⁻¹ ^ r)) =
      (1 - q ^ (i + 1)) * ∏ r ∈ Finset.range j, (1 - q ^ i * q⁻¹ ^ r) := by
  rw [Finset.prod_range_succ']
  simp only [pow_zero, mul_one]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  congr 1
  rw [pow_succ, pow_succ]
  field_simp
theorem finiteQPochhammer_mul_qBinomial {q : L} (hq : q ≠ 0) (i j : ℕ) :
    finiteQPochhammer q j * qBinomial q i j =
      ∏ r ∈ Finset.range j, (1 - q ^ i * q⁻¹ ^ r) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simp [finiteQPochhammer, qBinomial]
    | succ j =>
      simp [qBinomial, Finset.prod_range_succ']
  | succ i ih =>
    cases j with
    | zero => simp [finiteQPochhammer, qBinomial]
    | succ j =>
      have hP : finiteQPochhammer q (j + 1) =
          finiteQPochhammer q j * (1 - q ^ (j + 1)) := by
        simp [finiteQPochhammer, Finset.prod_range_succ]
      have hN : (∏ r ∈ Finset.range (j + 1), (1 - q ^ i * q⁻¹ ^ r)) =
          (∏ r ∈ Finset.range j, (1 - q ^ i * q⁻¹ ^ r)) *
            (1 - q ^ i * q⁻¹ ^ j) := Finset.prod_range_succ _ _
      rw [qBinomial, hP, qBinomial_numerator_succ hq]
      have hpow : q ^ (j + 1) * (q ^ i * q⁻¹ ^ j) = q ^ (i + 1) := by
        calc
          q ^ (j + 1) * (q ^ i * q⁻¹ ^ j) = q ^ i * (q ^ j * q⁻¹ ^ j) * q := by
            rw [pow_succ]
            ring
          _ = q ^ (i + 1) := by simp [hq, pow_succ, mul_comm]
      calc
        (finiteQPochhammer q j * (1 - q ^ (j + 1))) *
            (qBinomial q i j + q ^ (j + 1) * qBinomial q i (j + 1)) =
          (1 - q ^ (j + 1)) * (finiteQPochhammer q j * qBinomial q i j) +
            q ^ (j + 1) * (finiteQPochhammer q (j + 1) * qBinomial q i (j + 1)) := by
              rw [hP]
              ring
        _ = (1 - q ^ (j + 1)) *
              (∏ r ∈ Finset.range j, (1 - q ^ i * q⁻¹ ^ r)) +
            q ^ (j + 1) * (∏ r ∈ Finset.range (j + 1), (1 - q ^ i * q⁻¹ ^ r)) := by
              rw [ih j, ih (j + 1)]
        _ = (1 - q ^ (i + 1)) *
            (∏ r ∈ Finset.range j, (1 - q ^ i * q⁻¹ ^ r)) := by
              rw [hN, ← hpow]
              ring
theorem valuation_qBinomial_le_one {q : L} (hq : v q ≤ 1) (i j : ℕ) :
    v (qBinomial q i j) ≤ 1 := by
  induction i generalizing j with
  | zero =>
    cases j <;> simp [qBinomial]
  | succ i ih =>
    cases j with
    | zero => simp [qBinomial]
    | succ j =>
      rw [qBinomial]
      apply v.map_add_le (ih j)
      rw [v.map_mul, v.map_pow]
      calc
        v q ^ (j + 1) * v (qBinomial q i (j + 1)) ≤
            1 * v (qBinomial q i (j + 1)) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hq) zero_le
        _ ≤ 1 := by simpa using ih (j + 1)
theorem valuation_qBinomial_sub_choose_lt_one {q : L} (hq : v q ≤ 1)
    (h1 : v (q - 1) < 1) (i j : ℕ) :
    v (qBinomial q i j - (i.choose j : L)) < 1 := by
  induction i generalizing j with
  | zero =>
    cases j <;> simp [qBinomial]
  | succ i ih =>
    cases j with
    | zero => simp [qBinomial]
    | succ j =>
      have h : qBinomial q (i + 1) (j + 1) - ((i + 1).choose (j + 1) : L) =
          (qBinomial q i j - (i.choose j : L)) +
          ((q ^ (j + 1) - 1) * qBinomial q i (j + 1) +
            (qBinomial q i (j + 1) - (i.choose (j + 1) : L))) := by
        simp only [qBinomial, Nat.choose_succ_succ, Nat.cast_add]
        ring
      rw [h]
      apply v.map_add_lt (ih j)
      apply v.map_add_lt
      · rw [v.map_mul]
        calc
          v (q ^ (j + 1) - 1) * v (qBinomial q i (j + 1)) ≤
              v (q ^ (j + 1) - 1) * 1 :=
            mul_le_mul_of_nonneg_left (valuation_qBinomial_le_one v hq _ _) zero_le
          _ < 1 := by simpa using valuation_pow_sub_pow_lt_one v hq (by simp) h1 (j + 1)
      · exact ih (j + 1)
private def qProductCoeff (q : L) (t : Finset ℕ) : L :=
  (-1) ^ t.card * ∏ r ∈ t, q⁻¹ ^ r
private lemma qProduct_expand (q X : L) (j : ℕ) :
    (∏ r ∈ Finset.range j, (1 - q⁻¹ ^ r * X)) =
      ∑ t ∈ (Finset.range j).powerset, qProductCoeff q t * X ^ t.card := by
  rw [Finset.prod_sub]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib,
    Finset.prod_const, qProductCoeff]
  ring
private lemma valuation_qProductCoeff_eq_one {q : L} (hq : v q = 1) (t : Finset ℕ) :
    v (qProductCoeff q t) = 1 := by
  simp [qProductCoeff, v.map_mul, v.map_pow, v.map_inv, hq, map_prod]
theorem valuation_qBinomial_root_le_one {p s : ℕ} [Fact p.Prime] {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ s)) (i j : ℕ) : v (qBinomial ζ i j) ≤ 1 := by
  have hn : p ^ s ≠ 0 := pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)
  have hu : v ζ = 1 := valuation_eq_one_of_pow_eq_one v hn hζ.pow_eq_one
  exact valuation_qBinomial_le_one v hu.le i j
theorem valuation_qBinomial_root_sub_choose_lt_one {p s : ℕ} [Fact p.Prime]
    (hvp : v (p : L) < 1) {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ s)) (i j : ℕ) :
    v (qBinomial ζ i j - (i.choose j : L)) < 1 := by
  have hn : p ^ s ≠ 0 := pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)
  have hu : v ζ = 1 := valuation_eq_one_of_pow_eq_one v hn hζ.pow_eq_one
  have h1 : v (ζ - 1) < 1 := by
    have h : ζ - 1 = -(1 - ζ) := by ring
    rw [h, v.map_neg]
    exact valuation_one_sub_lt_one v hvp hζ.pow_eq_one
  exact valuation_qBinomial_sub_choose_lt_one v hu.le h1 i j
private lemma qProduct_expand_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : L) (j x : ι → ℕ) :
    (∏ i, ∏ r ∈ Finset.range (j i), (1 - q⁻¹ ^ r * q ^ (x i))) =
      ∑ a ∈ Fintype.piFinset (fun i => (Finset.range (j i)).powerset),
        (∏ i, qProductCoeff q (a i)) * q ^ (∑ i, (a i).card * x i) := by
  calc
    (∏ i, ∏ r ∈ Finset.range (j i), (1 - q⁻¹ ^ r * q ^ (x i))) =
        ∏ i, ∑ t ∈ (Finset.range (j i)).powerset,
          qProductCoeff q t * (q ^ (x i)) ^ t.card := by
            apply Finset.prod_congr rfl
            intro i _
            exact qProduct_expand q (q ^ (x i)) (j i)
    _ = ∑ a ∈ Fintype.piFinset (fun i => (Finset.range (j i)).powerset),
          ∏ i, qProductCoeff q (a i) * (q ^ (x i)) ^ (a i).card :=
        Finset.prod_univ_sum _ _
    _ = ∑ a ∈ Fintype.piFinset (fun i => (Finset.range (j i)).powerset),
          (∏ i, qProductCoeff q (a i)) * q ^ (∑ i, (a i).card * x i) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.prod_mul_distrib]
            simp_rw [← pow_mul, Nat.mul_comm (x _) (a _).card]
            rw [Finset.prod_pow_eq_pow_sum]
private lemma valuation_sum_sq_le {α : Type*} (t : Finset α) (g : α → L)
    (b : ℝ≥0) (hg : ∀ a ∈ t, v (g a) ^ 2 ≤ b) : v (∑ a ∈ t, g a) ^ 2 ≤ b := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hle := ValuationClass.map_add_le_max v (g a) (∑ x ∈ t, g x)
    calc
      v (g a + ∑ x ∈ t, g x) ^ 2 ≤
          max (v (g a)) (v (∑ x ∈ t, g x)) ^ 2 :=
        pow_le_pow_left₀ zero_le hle 2
      _ ≤ b := by
        rcases le_total (v (g a)) (v (∑ x ∈ t, g x)) with h | h
        · rw [max_eq_right h]
          exact ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))
        · rw [max_eq_left h]
          exact hg a (Finset.mem_insert_self a t)
private lemma qBinomial_prod_expand {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : L} (hq : q ≠ 0) (j x : ι → ℕ) :
    (∏ i, finiteQPochhammer q (j i)) * (∏ i, qBinomial q (x i) (j i)) =
      ∑ a ∈ Fintype.piFinset (fun i => (Finset.range (j i)).powerset),
        (∏ i, qProductCoeff q (a i)) * q ^ (∑ i, (a i).card * x i) := by
  calc
    (∏ i, finiteQPochhammer q (j i)) * (∏ i, qBinomial q (x i) (j i)) =
        ∏ i, finiteQPochhammer q (j i) * qBinomial q (x i) (j i) :=
      (Finset.prod_mul_distrib).symm
    _ = ∏ i, ∏ r ∈ Finset.range (j i),
          (1 - q ^ (x i) * q⁻¹ ^ r) := by
            apply Finset.prod_congr rfl
            intro i _
            exact finiteQPochhammer_mul_qBinomial hq (x i) (j i)
    _ = ∏ i, ∏ r ∈ Finset.range (j i),
          (1 - q⁻¹ ^ r * q ^ (x i)) := by
            apply Finset.prod_congr rfl
            intro i _
            apply Finset.prod_congr rfl
            intro r _
            rw [mul_comm]
    _ = ∑ a ∈ Fintype.piFinset (fun i => (Finset.range (j i)).powerset),
          (∏ i, qProductCoeff q (a i)) * q ^ (∑ i, (a i).card * x i) :=
      qProduct_expand_pi q j x
private lemma qBinomial_fourier_expansion {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {q : L} (hq : q ≠ 0) (f : (ι → ZMod n) → L) (j : ι → ℕ) :
    (∏ i, finiteQPochhammer q (j i)) *
      (∑ x : ι → ZMod n, f x * ∏ i, qBinomial q (x i).val (j i)) =
    ∑ a ∈ Fintype.piFinset (fun i => (Finset.range (j i)).powerset),
      (∏ i, qProductCoeff q (a i)) *
        ∑ x : ι → ZMod n, f x * q ^ (∑ i, (a i).card * (x i).val) := by
  let A : Finset (ι → Finset ℕ) :=
    Fintype.piFinset (fun i => (Finset.range (j i)).powerset)
  calc
    (∏ i, finiteQPochhammer q (j i)) *
        (∑ x : ι → ZMod n, f x * ∏ i, qBinomial q (x i).val (j i)) =
      ∑ x : ι → ZMod n,
        f x * ((∏ i, finiteQPochhammer q (j i)) *
          (∏ i, qBinomial q (x i).val (j i))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            ring
    _ = ∑ x : ι → ZMod n,
          f x * ∑ a ∈ A, (∏ i, qProductCoeff q (a i)) *
            q ^ (∑ i, (a i).card * (x i).val) := by
              apply Finset.sum_congr rfl
              intro x _
              rw [qBinomial_prod_expand hq j (fun i => (x i).val)]
    _ = ∑ x : ι → ZMod n, ∑ a ∈ A,
          f x * ((∏ i, qProductCoeff q (a i)) *
            q ^ (∑ i, (a i).card * (x i).val)) := by
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.mul_sum]
    _ = ∑ a ∈ A, ∑ x : ι → ZMod n,
          f x * ((∏ i, qProductCoeff q (a i)) *
            q ^ (∑ i, (a i).card * (x i).val)) := Finset.sum_comm
    _ = ∑ a ∈ A, (∏ i, qProductCoeff q (a i)) *
          ∑ x : ι → ZMod n,
            f x * q ^ (∑ i, (a i).card * (x i).val) := by
              apply Finset.sum_congr rfl
              intro a _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x _
              ring
theorem valuation_qBinomial_moment_sq_le {p s : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ s)) (f : (ι → ZMod (p ^ s)) → L)
    (hS : ∀ a : ι → ZMod (p ^ s),
      v (∑ x, f x * ζ ^ (∑ i, (a i).val * (x i).val)) ^ 2 ≤
        v (p : L) ^ (s * Fintype.card ι))
    (j : ι → ℕ) (hj : ∀ i, j i < p ^ s) :
    v ((∏ i, finiteQPochhammer ζ (j i)) *
      ∑ x : ι → ZMod (p ^ s), f x * ∏ i, qBinomial ζ (x i).val (j i)) ^ 2 ≤
        v (p : L) ^ (s * Fintype.card ι) := by
  let A : Finset (ι → Finset ℕ) :=
    Fintype.piFinset (fun i => (Finset.range (j i)).powerset)
  have hn : p ^ s ≠ 0 := pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn
  have hu : v ζ = 1 := valuation_eq_one_of_pow_eq_one v hn hζ.pow_eq_one
  have hcard (a : ι → Finset ℕ) (ha : a ∈ A) (i : ι) : (a i).card < p ^ s := by
    have ht : a i ⊆ Finset.range (j i) :=
      Finset.mem_powerset.mp ((Fintype.mem_piFinset.mp ha) i)
    exact lt_of_le_of_lt (by simpa using Finset.card_le_card ht) (hj i)
  rw [qBinomial_fourier_expansion hζ0 f j]
  apply valuation_sum_sq_le v A _ _
  intro a ha
  have hc : v (∏ i, qProductCoeff ζ (a i)) = 1 := by
    simp [map_prod, valuation_qProductCoeff_eq_one v hu]
  have hfreq (x : ι → ZMod (p ^ s)) :
      ζ ^ (∑ i, (a i).card * (x i).val) =
        ζ ^ (∑ i, ((a i).card : ZMod (p ^ s)).val * (x i).val) := by
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [ZMod.val_natCast_of_lt (hcard a ha i)]
  have hsum :
      (∑ x : ι → ZMod (p ^ s), f x * ζ ^ (∑ i, (a i).card * (x i).val)) =
      ∑ x : ι → ZMod (p ^ s),
        f x * ζ ^ (∑ i, ((a i).card : ZMod (p ^ s)).val * (x i).val) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [hfreq x]
  rw [v.map_mul, hc, one_mul, hsum]
  exact hS (fun i => ((a i).card : ZMod (p ^ s)))
private lemma valuation_finiteQPochhammer_lt_of_lt {p s : ℕ} [Fact p.Prime]
    (hvp : v (p : L) < 1) {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ s))
    {j k : ℕ} (hjk : j < k) (hk : k < p ^ s) :
    v (finiteQPochhammer ζ k) < v (finiteQPochhammer ζ j) := by
  have hn : 0 < p ^ s := pow_pos (Fact.out : p.Prime).pos _
  have hanti : StrictAntiOn (fun m => v (finiteQPochhammer ζ m))
      (Set.Iic (p ^ s - 1)) := by
    apply strictAntiOn_Iic_of_succ_lt
    intro m hm
    exact valuation_finiteQPochhammer_succ_lt v hvp hζ (by omega)
  exact hanti (by simp only [Set.mem_Iic]; omega)
    (by simp only [Set.mem_Iic]; omega) hjk
private lemma valuation_finiteQPochhammer_prod_sq_gt {p s : ℕ} [Fact p.Prime]
    (hvp : v (p : L) < 1) {ι : Type*} [Fintype ι]
    (hd : Fintype.card ι ≤ 2) {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ s))
    (j : ι → ℕ) (hj : 2 * ∑ i, j i < Fintype.card ι * (p ^ s - 1)) :
    v (p : L) ^ (s * Fintype.card ι) <
      v (∏ i, finiteQPochhammer ζ (j i)) ^ 2 := by
  classical
  have hn : 0 < p ^ s := pow_pos (Fact.out : p.Prime).pos _
  have hnp : v ((p ^ s : ℕ) : L) = v (p : L) ^ s := by
    rw [Nat.cast_pow, v.map_pow]
  rcases (show Fintype.card ι = 0 ∨ Fintype.card ι = 1 ∨ Fintype.card ι = 2 by omega)
    with hzero | hone | htwo
  · simp [hzero] at hj
  · obtain ⟨i, hu⟩ := Finset.card_eq_one.mp (show (Finset.univ : Finset ι).card = 1 by
      simpa using hone)
    have hj' : 2 * j i < p ^ s - 1 := by simpa [hone, hu] using hj
    have hji : j i < p ^ s := by omega
    have hlt : j i < p ^ s - 1 - j i := by omega
    have hpair := valuation_finiteQPochhammer_mul v hζ hji
    have hanti := valuation_finiteQPochhammer_lt_of_lt v hvp hζ hlt (by omega)
    have hpos : 0 < v (finiteQPochhammer ζ (j i)) :=
      (Valuation.pos_iff v).2 (finiteQPochhammer_ne_zero hζ hji)
    have hgt : v ((p ^ s : ℕ) : L) < v (finiteQPochhammer ζ (j i)) ^ 2 := by
      rw [← hpair, pow_two]
      exact mul_lt_mul_of_pos_left hanti hpos
    simpa [hone, hu, hnp] using hgt
  · obtain ⟨i₁, i₂, hne, hu⟩ :=
      Finset.card_eq_two.mp (show (Finset.univ : Finset ι).card = 2 by simpa using htwo)
    have hj' : j i₁ + j i₂ < p ^ s - 1 := by
      simpa [htwo, hu, Finset.sum_pair hne] using (show
        2 * (∑ i, j i) < 2 * (p ^ s - 1) by simpa [htwo] using hj)
    have hji : j i₁ < p ^ s := by omega
    have hlt : j i₂ < p ^ s - 1 - j i₁ := by omega
    have hpair := valuation_finiteQPochhammer_mul v hζ hji
    have hanti := valuation_finiteQPochhammer_lt_of_lt v hvp hζ hlt (by omega)
    have hpos : 0 < v (finiteQPochhammer ζ (j i₁)) :=
      (Valuation.pos_iff v).2 (finiteQPochhammer_ne_zero hζ hji)
    have hgt : v (p : L) ^ s <
        v (finiteQPochhammer ζ (j i₁)) * v (finiteQPochhammer ζ (j i₂)) := by
      rw [← hnp, ← hpair]
      exact mul_lt_mul_of_pos_left hanti hpos
    have hsq := pow_lt_pow_left₀ hgt zero_le (by decide : (2 : ℕ) ≠ 0)
    simpa [htwo, hu, Finset.prod_pair hne, v.map_mul, pow_mul] using hsq
private lemma valuation_qBinomial_sum_sub_choose_lt_one {p s : ℕ} [Fact p.Prime]
    (hvp : v (p : L) < 1) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ s)) (f : (ι → ZMod (p ^ s)) → L)
    (hf : ∀ x, v (f x) ≤ 1) (j : ι → ℕ) :
    v ((∑ x : ι → ZMod (p ^ s), f x * ∏ i, qBinomial ζ (x i).val (j i)) -
      ∑ x : ι → ZMod (p ^ s),
        f x * ∏ i, (((x i).val.choose (j i) : ℕ) : L)) < 1 := by
  have hprod (x : ι → ZMod (p ^ s)) :
      v ((∏ i, qBinomial ζ (x i).val (j i)) -
        ∏ i, (((x i).val.choose (j i) : ℕ) : L)) < 1 := by
    apply valuation_prod_sub_prod_lt_one v Finset.univ
      (fun i => qBinomial ζ (x i).val (j i))
      (fun i => (((x i).val.choose (j i) : ℕ) : L))
    · intro i _
      exact valuation_qBinomial_root_le_one v hζ _ _
    · intro i _
      exact valuation_natCast_le_one v _
    · intro i _
      exact valuation_qBinomial_root_sub_choose_lt_one v hvp hζ _ _
  exact valuation_sum_mul_sub_lt_one v f
    (fun x => ∏ i, qBinomial ζ (x i).val (j i))
    (fun x => ∏ i, (((x i).val.choose (j i) : ℕ) : L)) hf hprod
theorem valuation_sum_mul_prod_choose_lt_one {p s : ℕ} [Fact p.Prime] (hvp : v (p : L) < 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hd : Fintype.card ι ≤ 2) {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ s)) (f : (ι → ZMod (p ^ s)) → L) (hf : ∀ x, v (f x) ≤ 1)
    (hS : ∀ a : ι → ZMod (p ^ s),
      v (∑ x, f x * ζ ^ (∑ i, (a i).val * (x i).val)) ^ 2 ≤
        v (p : L) ^ (s * Fintype.card ι))
    (j : ι → ℕ) (hj : 2 * ∑ i, j i < Fintype.card ι * (p ^ s - 1)) :
    v (∑ x, f x * ∏ i, (((x i).val.choose (j i) : ℕ) : L)) < 1 := by
  have hn : 0 < p ^ s := pow_pos (Fact.out : p.Prime).pos _
  have hbound : Fintype.card ι * (p ^ s - 1) ≤ 2 * (p ^ s - 1) :=
    Nat.mul_le_mul_right _ hd
  have hsum : (∑ i, j i) < p ^ s := by omega
  have hji (i : ι) : j i < p ^ s :=
    lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hsum
  let P := ∏ i, finiteQPochhammer ζ (j i)
  let G := ∑ x : ι → ZMod (p ^ s), f x * ∏ i, qBinomial ζ (x i).val (j i)
  let C := ∑ x : ι → ZMod (p ^ s),
    f x * ∏ i, (((x i).val.choose (j i) : ℕ) : L)
  have hfourier : v (P * G) ^ 2 ≤ v (p : L) ^ (s * Fintype.card ι) :=
    valuation_qBinomial_moment_sq_le v hζ f hS j hji
  have hden : v (p : L) ^ (s * Fintype.card ι) < v P ^ 2 :=
    valuation_finiteQPochhammer_prod_sq_gt v hvp hd hζ j hj
  have hgauss : v G < 1 := by
    have hlt : (v P * v G) ^ 2 < v P ^ 2 := by
      simpa only [v.map_mul] using hfourier.trans_lt hden
    rw [mul_pow] at hlt
    have hsq : v G ^ 2 < 1 :=
      lt_of_mul_lt_mul_left (by simpa only [mul_one] using hlt) zero_le
    exact (sq_lt_sq₀ zero_le zero_le).mp (by simpa using hsq)
  have hdiff : v (G - C) < 1 :=
    valuation_qBinomial_sum_sub_choose_lt_one v hvp hζ f hf j
  have heq : C = G - (G - C) := by ring
  change v C < 1
  rw [heq]
  exact v.map_sub_lt hgauss hdiff
end SIC
end

section
open scoped NNReal
namespace SIC
variable {G : Type*} [AddCommGroup G] [Fintype G] {L : Type*} [Field L]
private theorem exists_torsion_basis_change {G : Type*} [AddCommGroup G]
    {p : ℕ} [Fact p.Prime]
    (τ : (Fin 2 → ZMod p) ≃+ (nsmulAddMonoidHom (α := G) p).ker)
    (a b : G) (ha : p • a = 0) (hb : p • b = 0)
    (hab : ∀ i j : ZMod p, i.val • a + j.val • b = 0 → i = 0 ∧ j = 0) :
    ∃ B : (Fin 2 → ZMod p) ≃+ (Fin 2 → ZMod p),
      ∀ u, ((τ (B u) : (nsmulAddMonoidHom (α := G) p).ker) : G) =
        (u 0).val • a + (u 1).val • b := by
  classical
  let T := (nsmulAddMonoidHom (α := G) p).ker
  let aa : T := ⟨a, by change p • a = 0; exact ha⟩
  let bb : T := ⟨b, by change p • b = 0; exact hb⟩
  let ua := τ.symm aa
  let ub := τ.symm bb
  let B : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := {
    toFun u := (u 0) • ua + (u 1) • ub
    map_zero' := by simp
    map_add' := by
      intro u w
      simp only [Pi.add_apply, add_smul]
      abel }
  have hsmul (z : ZMod p) (x : Fin 2 → ZMod p) :
      ((τ (z • x) : T) : G) = z.val • ((τ x : T) : G) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [Nat.cast_smul_eq_nsmul, map_nsmul]
    rfl
  have hτ (u : Fin 2 → ZMod p) :
      ((τ (B u) : T) : G) = (u 0).val • a + (u 1).val • b := by
    change ((τ ((u 0) • ua + (u 1) • ub) : T) : G) = _
    rw [map_add, AddSubgroup.coe_add, hsmul, hsmul]
    simp [ua, ub, aa, bb]
  have hker (u : Fin 2 → ZMod p) (hu : B u = 0) : u = 0 := by
    have hc : (u 0).val • a + (u 1).val • b = 0 := by
      rw [← hτ u, hu]
      simp
    obtain ⟨h0, h1⟩ := hab (u 0) (u 1) hc
    ext i
    fin_cases i <;> simp [h0, h1]
  have hBi : Function.Injective B := by
    intro u w h
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, h, sub_self]
  let BE := AddEquiv.ofBijective B
    ((Fintype.bijective_iff_injective_and_card B).mpr ⟨hBi, rfl⟩)
  exact ⟨BE, hτ⟩
private theorem two_linear_pow_mul_expansion {k : Type*} [CommRing k]
    (α β γ δ a x y : k) (r₁ r₂ : ℕ) :
    a * (α * x + β * y) ^ r₁ * (γ * x + δ * y) ^ r₂ =
      ∑ i ∈ Finset.range (r₁ + 1), ∑ j ∈ Finset.range (r₂ + 1),
        (α ^ i * β ^ (r₁ - i) * γ ^ j * δ ^ (r₂ - j) *
          (r₁.choose i : k) * (r₂.choose j : k)) *
          (a * x ^ (i + j) * y ^ ((r₁ - i) + (r₂ - j))) := by
  rw [add_pow (α * x) (β * y) r₁, add_pow (γ * x) (δ * y) r₂]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_pow, mul_pow, mul_pow, mul_pow, pow_add, pow_add]
  ring
open scoped Classical in
private theorem sum_linear_pow_mul_eq_zero {p : ℕ} [Fact p.Prime]
    {k : Type*} [Field k] [CharP k p] (F : (Fin 2 → ZMod p) → k)
    (hmom : ∀ m n : ℕ, m + n < p - 1 →
      ∑ w, F w * ((w 0).val : k) ^ m * ((w 1).val : k) ^ n = 0)
    (α β γ δ : k) (r₁ r₂ : ℕ) (hr : r₁ + r₂ < p - 1) :
    ∑ w, F w * (α * ((w 0).val : k) + β * ((w 1).val : k)) ^ r₁ *
      (γ * ((w 0).val : k) + δ * ((w 1).val : k)) ^ r₂ = 0 := by
  classical
  let X (w : Fin 2 → ZMod p) : k := ((w 0).val : k)
  let Y (w : Fin 2 → ZMod p) : k := ((w 1).val : k)
  let C (i j : ℕ) : k := α ^ i * β ^ (r₁ - i) * γ ^ j * δ ^ (r₂ - j) *
    (r₁.choose i : k) * (r₂.choose j : k)
  have hpoint (w : Fin 2 → ZMod p) :
      F w * (α * X w + β * Y w) ^ r₁ * (γ * X w + δ * Y w) ^ r₂ =
        ∑ i ∈ Finset.range (r₁ + 1), ∑ j ∈ Finset.range (r₂ + 1),
          C i j * (F w * X w ^ (i + j) * Y w ^ ((r₁ - i) + (r₂ - j))) := by
    exact two_linear_pow_mul_expansion α β γ δ (F w) (X w) (Y w) r₁ r₂
  calc
    _ = ∑ w, ∑ i ∈ Finset.range (r₁ + 1), ∑ j ∈ Finset.range (r₂ + 1),
          C i j * (F w * X w ^ (i + j) * Y w ^ ((r₁ - i) + (r₂ - j))) := by
            apply Finset.sum_congr rfl
            intro w _
            exact hpoint w
    _ = ∑ i ∈ Finset.range (r₁ + 1), ∑ j ∈ Finset.range (r₂ + 1),
          C i j * ∑ w, F w * X w ^ (i + j) * Y w ^ ((r₁ - i) + (r₂ - j)) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.mul_sum]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      apply Finset.sum_eq_zero
      intro j hj
      have hir : i ≤ r₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hjr : j ≤ r₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have heq : (i + j) + ((r₁ - i) + (r₂ - j)) = r₁ + r₂ := by omega
      rw [hmom _ _ (by omega)]
      ring
private theorem addEquiv_two_coord_cast {p : ℕ} [Fact p.Prime]
    {k : Type*} [Field k] [CharP k p]
    (T : (Fin 2 → ZMod p) ≃+ (Fin 2 → ZMod p))
    (w : Fin 2 → ZMod p) (i : Fin 2) :
    ((T w i).val : k) =
      ((T (Pi.single 0 1) i).val : k) * ((w 0).val : k) +
      ((T (Pi.single 1 1) i).val : k) * ((w 1).val : k) := by
  classical
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hdec : w = (w 0).val • (Pi.single 0 (1 : ZMod p) : Fin 2 → ZMod p) +
      (w 1).val • (Pi.single 1 (1 : ZMod p) : Fin 2 → ZMod p) := by
    simpa only [Fin.sum_univ_two] using pi_nat_decompose w
  have hcoord : (T w) i = (w 0) * (T (Pi.single 0 1) i) +
      (w 1) * (T (Pi.single 1 1) i) := by
    conv_lhs => rw [hdec]
    rw [map_add, map_nsmul, map_nsmul]
    simp only [Pi.add_apply]
    simp [nsmul_eq_mul]
  have hh := congrArg (fun z : ZMod p => (ZMod.cast z : k)) hcoord
  rw [ZMod.cast_add (dvd_refl p), ZMod.cast_mul (dvd_refl p),
    ZMod.cast_mul (dvd_refl p)] at hh
  have hh' : ((T w i).val : k) = ((w 0).val : k) * ((T (Pi.single 0 1) i).val : k) +
      ((w 1).val : k) * ((T (Pi.single 1 1) i).val : k) := by
    simpa only [ZMod.cast_eq_val] using hh
  calc
    _ = _ := hh'
    _ = _ := by ring
open scoped Classical in
private theorem moments_of_addEquiv {p : ℕ} [Fact p.Prime]
    {k : Type*} [Field k] [CharP k p] (F : (Fin 2 → ZMod p) → k)
    (hmom : ∀ m n : ℕ, m + n < p - 1 →
      ∑ w, F w * ((w 0).val : k) ^ m * ((w 1).val : k) ^ n = 0)
    (B : (Fin 2 → ZMod p) ≃+ (Fin 2 → ZMod p))
    (r₁ r₂ : ℕ) (hr : r₁ + r₂ < p - 1) :
    ∑ u : Fin 2 → ZMod p, F (B u) * ((u 0).val : k) ^ r₁ *
      ((u 1).val : k) ^ r₂ = 0 := by
  classical
  let α : k := ((B.symm (Pi.single 0 1) 0).val : k)
  let β : k := ((B.symm (Pi.single 1 1) 0).val : k)
  let γ : k := ((B.symm (Pi.single 0 1) 1).val : k)
  let δ : k := ((B.symm (Pi.single 1 1) 1).val : k)
  have hh := sum_linear_pow_mul_eq_zero F hmom α β γ δ r₁ r₂ hr
  have hsum : (∑ u : Fin 2 → ZMod p, F (B u) * ((u 0).val : k) ^ r₁ *
      ((u 1).val : k) ^ r₂) =
      ∑ w : Fin 2 → ZMod p, F w * ((B.symm w 0).val : k) ^ r₁ *
        ((B.symm w 1).val : k) ^ r₂ := by
    apply Fintype.sum_equiv B.toEquiv
    intro u
    simp
  rw [hsum]
  simpa only [α, β, γ, δ, ← addEquiv_two_coord_cast B.symm] using hh
open scoped Classical in
private theorem sum_two_separable {p : ℕ} [Fact p.Prime]
    {k : Type*} [CommSemiring k] (A B : ZMod p → k) (r₁ r₂ : ℕ) :
    (∑ u : Fin 2 → ZMod p,
      (A (u 0) * B (u 1)) * ((u 0).val : k) ^ r₁ * ((u 1).val : k) ^ r₂) =
      (∑ i : ZMod p, A i * (i.val : k) ^ r₁) *
        (∑ j : ZMod p, B j * (j.val : k) ^ r₂) := by
  classical
  calc
    _ = ∑ z : ZMod p × ZMod p,
        (A z.1 * B z.2) * (z.1.val : k) ^ r₁ * (z.2.val : k) ^ r₂ := by
          apply Fintype.sum_equiv (finTwoArrowEquiv (ZMod p))
          intro u
          rfl
    _ = ∑ i : ZMod p, ∑ j : ZMod p,
        (A i * B j) * (i.val : k) ^ r₁ * (j.val : k) ^ r₂ :=
          Fintype.sum_prod_type _
    _ = _ := by
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
open scoped Classical in
private theorem model_coset_moments {L : Type*} [Field L] {p s : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Valuation L ℝ≥0)
    (hvp : v (p : L) < 1) (hs : 1 ≤ s) (hd : Fintype.card ι ≤ 2)
    {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ s))
    (F : (ι → ZMod (p ^ s)) → L) (hF : ∀ x, v (F x) ≤ 1)
    (hS : ∀ a : ι → ZMod (p ^ s),
      v (∑ x, F x * ζ ^ (∑ i, (a i).val * (x i).val)) ^ 2 ≤
        v (p : L) ^ (s * Fintype.card ι))
    (b : ι → ZMod (p ^ s)) (r : ι → ℕ)
    (hr : 2 * ∑ i, r i < Fintype.card ι * (p - 1)) :
    v (∑ u : ι → ZMod p, F (b + fun i =>
       ((p ^ (s - 1) * (u i).val : ℕ) : ZMod (p ^ s))) *
      ∏ i, (((u i).val : ℕ) : L) ^ (r i)) < 1 := by
  have hchoose (j : ι → ℕ) (hj : 2 * ∑ i, j i < Fintype.card ι * (p ^ s - 1)) :
      v (∑ x, F x * ∏ i, (((x i).val.choose (j i) : ℕ) : L)) < 1 :=
    valuation_sum_mul_prod_choose_lt_one v hvp hd hζ F hF hS j hj
  exact valuation_sum_coset_mul_prod_pow_lt_one v hvp hs hd F hF hchoose b r hr
open scoped Classical in
private theorem residue_prod_moment_eq_zero {L : Type*} [Field L]
    {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Valuation L ℝ≥0) (F : (ι → ZMod p) → L)
    (hF : ∀ u, v (F u) ≤ 1) (r : ι → ℕ)
    (hmom : v (∑ u, F u * ∏ i, ((u i).val : L) ^ (r i)) < 1) :
    ∑ u : ι → ZMod p,
      (IsLocalRing.residue v.valuationSubring)
        (⟨F u, hF u⟩ : v.valuationSubring) *
        ∏ i, ((u i).val : IsLocalRing.ResidueField v.valuationSubring) ^ (r i) = 0 := by
  classical
  let R := v.valuationSubring
  let S : R := ∑ u : ι → ZMod p, (⟨F u, hF u⟩ : R) *
    ∏ i, ((u i).val : R) ^ (r i)
  have hcoe : (S : L) = ∑ u : ι → ZMod p, F u *
      ∏ i, ((u i).val : L) ^ (r i) := by
    change R.subtype S = _
    simp only [S, map_sum, map_mul, map_prod, map_pow, map_natCast,
      ValuationSubring.coe_subtype]
  have hS : (IsLocalRing.residue R) S = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff S).mpr
    apply (Valuation.mem_maximalIdeal_iff L v).mpr
    rw [hcoe]
    exact hmom
  simpa only [S, map_sum, map_mul, map_prod, map_pow, map_natCast] using hS
open scoped Classical in
private theorem two_model_residue_moments {L : Type*} [Field L]
    {p s : ℕ} [Fact p.Prime] (v : Valuation L ℝ≥0)
    (hvp : v (p : L) < 1) (hs : 1 ≤ s) {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ s))
    (F : (Fin 2 → ZMod (p ^ s)) → L) (hF : ∀ x, v (F x) ≤ 1)
    (hS : ∀ a : Fin 2 → ZMod (p ^ s),
      v (∑ x, F x * ζ ^ (∑ i, (a i).val * (x i).val)) ^ 2 ≤
        v (p : L) ^ (s * Fintype.card (Fin 2)))
    (r₁ r₂ : ℕ) (hr : r₁ + r₂ < p - 1) :
    ∑ u : Fin 2 → ZMod p,
      (IsLocalRing.residue v.valuationSubring)
        (⟨F (fun i => torsionHom hs (u i)), hF _⟩ : v.valuationSubring) *
        ((u 0).val : IsLocalRing.ResidueField v.valuationSubring) ^ r₁ *
        ((u 1).val : IsLocalRing.ResidueField v.valuationSubring) ^ r₂ = 0 := by
  classical
  let r : Fin 2 → ℕ := ![r₁, r₂]
  have hr' : 2 * ∑ i, r i < Fintype.card (Fin 2) * (p - 1) := by
    simpa only [Fintype.card_fin, Fin.sum_univ_two, r, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.reduceMul] using (show 2 * (r₁ + r₂) < 2 * (p - 1) by omega)
  have hm := model_coset_moments v hvp hs (by simp) hζ F hF hS 0 r hr'
  have hm' : v (∑ u : Fin 2 → ZMod p, F (fun i => torsionHom hs (u i)) *
      ∏ i, (((u i).val : ℕ) : L) ^ r i) < 1 := by
    simpa only [zero_add, torsionHom_apply] using hm
  have hres := residue_prod_moment_eq_zero v
    (fun u : Fin 2 → ZMod p => F (fun i => torsionHom hs (u i)))
    (fun u => hF _) r hm'
  simpa only [Fin.prod_univ_two, r, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_assoc] using hres
namespace MetricGroup
variable (M : MetricGroup G L) (v : Valuation L ℝ≥0)
theorem valuation_bichar (x y : G) : v (M.bichar x y) = 1 := by
  exact valuation_eq_one_of_pow_eq_one v (Fintype.card_ne_zero) (M.bichar_pow_card x y)
theorem valuation_gaussian (x : G) : v (M.gaussian x) = 1 := by
  exact valuation_eq_one_of_pow_eq_one v (Nat.mul_ne_zero (by decide) Fintype.card_ne_zero)
    (M.gaussian_pow_two_mul_card x)
theorem valuation_sqrtCard_le_one : v M.sqrtCard ≤ 1 := by
  apply (sq_le_one_iff₀ (show 0 ≤ v M.sqrtCard from bot_le)).mp
  calc
    v M.sqrtCard ^ 2 = v (M.sqrtCard ^ 2) := by rw [map_pow]
    _ = v (Fintype.card G : L) := by rw [M.sqrtCard_sq]
    _ ≤ 1 := valuation_natCast_le_one v _
structure IsFourierIntegral (f : G → L) : Prop where
  le_one (x : G) : v (f x) ≤ 1
  fourier_le_one (y : G) : v (M.fourier f y) ≤ 1
open scoped Classical in
private theorem valuation_coset_fourier_sq_le {p s : ℕ} [Fact p.Prime]
    (hvp : v (p : L) < 1) (H : AddSubgroup G)
    (hcard : Nat.card H = p ^ s) (hcop : p.Coprime H.index)
    {f : G → L} (hf : M.IsFourierIntegral v f) (c a : G) :
    v (∑ h : H, f (c + h) * M.bichar h (-a)) ^ 2 ≤ v (p : L) ^ s := by
  classical
  let T := ∑ u with u ∈ M.orthogonal H,
    M.bichar c u * M.fourier f (a + u)
  let S := ∑ h : H, f (c + h) * M.bichar h (-a)
  have hm : v (H.index : L) = 1 :=
    valuation_natCast_eq_one v hvp ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hcop)
  have hT : v T ≤ 1 := by
    apply v.map_sum_le
    intro u hu
    rw [map_mul, M.valuation_bichar]
    simpa only [one_mul] using hf.fourier_le_one (a + u)
  have hcast : (Fintype.card G : L) = (Nat.card H : L) * (H.index : L) := by
    have hh := congrArg (fun n : ℕ => (n : L)) H.card_mul_index
    simpa only [Nat.cast_mul, Nat.card_eq_fintype_card] using hh.symm
  have hHne : (Nat.card H : L) ≠ 0 := by
    have hGne : (Fintype.card G : L) ≠ 0 := by
      rw [← M.sqrtCard_sq]
      exact pow_ne_zero 2 M.sqrtCard_ne_zero
    intro hzero
    apply hGne
    rw [hcast, hzero, zero_mul]
  have heq : M.sqrtCard * T = (H.index : L) * M.bichar c (-a) * S := by
    have hh := M.coset_fourier_identity H f c a
    rw [hcast] at hh
    exact mul_left_cancel₀ hHne (by simpa only [T, S, mul_assoc] using hh)
  have hS : v S ≤ v M.sqrtCard := by
    have hh := congrArg v heq
    simp only [map_mul, hm, M.valuation_bichar, one_mul] at hh
    calc
      v S = v M.sqrtCard * v T := hh.symm
      _ ≤ v M.sqrtCard * 1 := mul_le_mul' le_rfl hT
      _ = v M.sqrtCard := mul_one _
  calc
    v S ^ 2 ≤ v M.sqrtCard ^ 2 := pow_le_pow_left₀ bot_le hS 2
    _ = v (Fintype.card G : L) := by rw [← map_pow, M.sqrtCard_sq]
    _ = v (p : L) ^ s := by
      rw [hcast, map_mul, hcard, Nat.cast_pow, map_pow, hm, mul_one]
open scoped Classical in
open scoped Classical in
private theorem valuation_model_fourier_sq_le {p s : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hvp : v (p : L) < 1)
    (E : (ι → ZMod (p ^ s)) ≃+ AddCommGroup.primaryComponent G p)
    (ζ : L) (hfreq : ∀ a : ι → ZMod (p ^ s),
      ∃ y : AddCommGroup.primaryComponent G p,
        ∀ x, M.bichar (E x : G) y = ζ ^ (∑ i, (a i).val * (x i).val))
    {f : G → L} (hf : M.IsFourierIntegral v f) (c : G)
    (a : ι → ZMod (p ^ s)) :
    v (∑ x : ι → ZMod (p ^ s), f (c + (E x : G)) *
      ζ ^ (∑ i, (a i).val * (x i).val)) ^ 2 ≤
      v (p : L) ^ (s * Fintype.card ι) := by
  classical
  let H := AddCommGroup.primaryComponent G p
  have hcard : Nat.card H = p ^ (s * Fintype.card ι) := primaryModelEquiv_card E
  have hcoset (c' a' : G) :
      v (∑ h : H, f (c' + h) * M.bichar h (-a')) ^ 2 ≤
        v (p : L) ^ (s * Fintype.card ι) :=
    M.valuation_coset_fourier_sq_le v hvp H hcard
      (primaryComponent_index_coprime (A := G) (p := p)) hf c' a'
  exact model_fourier_sq_le M v E ζ hfreq f hcoset c a
end MetricGroup
namespace MetricGroup.IsFourierIntegral
variable {M : MetricGroup G L} {v : Valuation L ℝ≥0} {p : ℕ} [Fact p.Prime]
open scoped Classical in
private theorem valuation_primary_coset_moments (hvp : v (p : L) < 1) {s : ℕ} (hs : 1 ≤ s)
    (hcard : Nat.card (AddCommGroup.primaryComponent G p) = p ^ s)
    (e : ZMod (p ^ s) ≃+ AddCommGroup.primaryComponent G p)
    {f : G → L} (hf : M.IsFourierIntegral v f) (c : G) (b : ZMod (p ^ s))
    (r : ℕ) (hr : 2 * r < p - 1) :
    v (∑ u : ZMod p,
      f (c + (e (b + ((p ^ (s - 1) * u.val : ℕ) : ZMod (p ^ s))) : G)) *
        (u.val : L) ^ r) < 1 := by
  classical
  let ζ := M.bichar (e 1 : G) (e 1 : G)
  let E := unitModelEquiv e
  let F : (Unit → ZMod (p ^ s)) → L := fun x => f (c + (e (x ()) : G))
  have hζ : IsPrimitiveRoot ζ (p ^ s) := M.primary_bichar_primitive hcard e
  have hF (x : Unit → ZMod (p ^ s)) : v (F x) ≤ 1 := hf.le_one _
  have hfreq (a : Unit → ZMod (p ^ s)) :
      ∃ y : AddCommGroup.primaryComponent G p,
        ∀ x, M.bichar (E x : G) y = ζ ^ (∑ i, (a i).val * (x i).val) := by
    refine ⟨e (a ()), ?_⟩
    intro x
    simpa [E, unitModelEquiv] using M.primary_bichar_coordinates e (a ()) (x ())
  have hS (a : Unit → ZMod (p ^ s)) :
      v (∑ x, F x * ζ ^ (∑ i, (a i).val * (x i).val)) ^ 2 ≤
        v (p : L) ^ (s * Fintype.card Unit) := by
    change v (∑ x : Unit → ZMod (p ^ s), f (c + (E x : G)) *
      ζ ^ (∑ i, (a i).val * (x i).val)) ^ 2 ≤ _
    exact M.valuation_model_fourier_sq_le v hvp E ζ hfreq hf c a
  have hcoset := model_coset_moments v hvp hs (by simp) hζ F hF hS
    (fun _ : Unit => b) (fun _ : Unit => r) (by simpa using hr)
  have hsum : (∑ u : Unit → ZMod p,
      F ((fun _ : Unit => b) + fun i =>
        ((p ^ (s - 1) * (u i).val : ℕ) : ZMod (p ^ s))) *
        ∏ i, (((u i).val : ℕ) : L) ^ ((fun _ : Unit => r) i)) =
      ∑ u : ZMod p,
        f (c + (e (b + ((p ^ (s - 1) * u.val : ℕ) : ZMod (p ^ s))) : G)) *
          (u.val : L) ^ r := by
    apply Fintype.sum_equiv (Equiv.funUnique Unit (ZMod p))
    intro u
    simp [F]
  rw [← hsum]
  exact hcoset
variable [DecidableEq G]
private noncomputable def torsionCoordEquiv {s : ℕ} (hs : 1 ≤ s)
    (hG : (Finset.univ.filter fun u : G => p • u = 0).card = p)
    (e : ZMod (p ^ s) ≃+ AddCommGroup.primaryComponent G p) :
    ZMod p ≃ (nsmulAddMonoidHom (α := G) p).ker := by
  classical
  let T := (nsmulAddMonoidHom (α := G) p).ker
  let φ : ZMod p → T := fun u =>
    ⟨(e (zmodTorsionCoord (s := s) u) : G), by
      have hh : p • e (zmodTorsionCoord (s := s) u) = 0 := by
        rw [← map_nsmul e, zmodTorsionCoord_nsmul hs u, map_zero]
      exact congrArg Subtype.val hh⟩
  have hinj : Function.Injective φ := by
    intro u w huw
    apply zmodTorsionCoord_injective hs
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun z : T => (z : G)) huw
  have hcard : Fintype.card (ZMod p) = Fintype.card T := by
    rw [ZMod.card, Fintype.card_subtype]
    simpa only [T, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] using hG.symm
  exact Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩)
private theorem torsionCoordEquiv_apply {s : ℕ} (hs : 1 ≤ s)
    (hG : (Finset.univ.filter fun u : G => p • u = 0).card = p)
    (e : ZMod (p ^ s) ≃+ AddCommGroup.primaryComponent G p) (u : ZMod p) :
    ((torsionCoordEquiv (p := p) hs hG e u :
        (nsmulAddMonoidHom (α := G) p).ker) : G) =
      (e (zmodTorsionCoord (s := s) u) : G) := rfl
private theorem torsionCoordEquiv_zero {s : ℕ} (hs : 1 ≤ s)
    (hG : (Finset.univ.filter fun u : G => p • u = 0).card = p)
    (e : ZMod (p ^ s) ≃+ AddCommGroup.primaryComponent G p) :
    torsionCoordEquiv (p := p) hs hG e 0 = 0 := by
  apply Subtype.ext
  change (e (zmodTorsionCoord (s := s) (0 : ZMod p)) : G) = 0
  simp [zmodTorsionCoord]
open scoped Classical in
private theorem residue_moment_eq_zero (F : ZMod p → L) (hF : ∀ u, v (F u) ≤ 1)
    (r : ℕ) (hmom : v (∑ u, F u * (u.val : L) ^ r) < 1) :
    ∑ u : ZMod p,
      (IsLocalRing.residue v.valuationSubring)
          (⟨F u, hF u⟩ : v.valuationSubring) *
        (u.val : IsLocalRing.ResidueField v.valuationSubring) ^ r = 0 := by
  classical
  have hsum : (∑ u : Unit → ZMod p, F (u ()) *
      ∏ i, ((u i).val : L) ^ ((fun _ : Unit => r) i)) =
        ∑ u : ZMod p, F u * (u.val : L) ^ r := by
    apply Fintype.sum_equiv (Equiv.funUnique Unit (ZMod p))
    intro u
    simp
  have hm : v (∑ u : Unit → ZMod p, F (u ()) *
      ∏ i, ((u i).val : L) ^ ((fun _ : Unit => r) i)) < 1 := by
    rw [hsum]
    exact hmom
  have hres := residue_prod_moment_eq_zero v (fun u : Unit → ZMod p => F (u ()))
    (fun u => hF _) (fun _ : Unit => r) hm
  have hsumres : (∑ u : Unit → ZMod p,
      (IsLocalRing.residue v.valuationSubring)
        (⟨F (u ()), hF _⟩ : v.valuationSubring) *
        ∏ i, ((u i).val : IsLocalRing.ResidueField v.valuationSubring) ^
          ((fun _ : Unit => r) i)) =
      ∑ u : ZMod p,
        (IsLocalRing.residue v.valuationSubring)
          (⟨F u, hF u⟩ : v.valuationSubring) *
          (u.val : IsLocalRing.ResidueField v.valuationSubring) ^ r := by
    apply Fintype.sum_equiv (Equiv.funUnique Unit (ZMod p))
    intro u
    simp
  rw [← hsumres]
  exact hres
open scoped Classical in
private theorem torsion_residue_moments (hvp : v (p : L) < 1)
    (hG : (Finset.univ.filter fun u : G => p • u = 0).card = p) {s : ℕ} (hs : 1 ≤ s)
    (hcard : Nat.card (AddCommGroup.primaryComponent G p) = p ^ s)
    (e : ZMod (p ^ s) ≃+ AddCommGroup.primaryComponent G p)
    {f : G → L} (hf : M.IsFourierIntegral v f) (c : G)
    (r : ℕ) (hr : 2 * r < p - 1) :
    ∑ u : ZMod p,
      (IsLocalRing.residue v.valuationSubring)
          (⟨f (c + (torsionCoordEquiv (p := p) hs hG e u : G)), hf.le_one _⟩ :
            v.valuationSubring) *
        (u.val : IsLocalRing.ResidueField v.valuationSubring) ^ r = 0 := by
  classical
  let φ := torsionCoordEquiv (p := p) hs hG e
  apply residue_moment_eq_zero (v := v) (fun u : ZMod p => f (c + (φ u : G)))
    (fun u => hf.le_one _) r
  have hm := valuation_primary_coset_moments hvp hs hcard e hf c 0 r hr
  simpa only [φ, torsionCoordEquiv_apply, zero_add, zmodTorsionCoord] using hm
open scoped Classical in
theorem exists_torsion_residue_moments (hvp : v (p : L) < 1)
    (hG : (Finset.univ.filter fun u : G => p • u = 0).card = p) :
    ∃ φ : ZMod p ≃ (nsmulAddMonoidHom (α := G) p).ker,
      φ 0 = 0 ∧
        ∀ {f : G → L} (hf : M.IsFourierIntegral v f) (c : G) (r : ℕ),
          2 * r < p - 1 →
          ∑ u : ZMod p,
            (IsLocalRing.residue v.valuationSubring)
                (⟨f (c + (φ u : G)), hf.le_one _⟩ : v.valuationSubring) *
              (u.val : IsLocalRing.ResidueField v.valuationSubring) ^ r = 0 := by
  classical
  obtain ⟨s, hcard, hcyc⟩ := primaryComponent_cyclic_of_card_torsion hG
  have hs : 1 ≤ s := primaryComponent_exponent_pos hG hcard
  let e : ZMod (p ^ s) ≃+ AddCommGroup.primaryComponent G p := by
    exact hcard ▸ zmodAddCyclicAddEquiv hcyc
  refine ⟨torsionCoordEquiv (p := p) hs hG e,
    torsionCoordEquiv_zero hs hG e, ?_⟩
  intro f hf c r hr
  exact torsion_residue_moments hvp hG hs hcard e hf c r hr
open scoped Classical in
private theorem card_torsion_filter
    (φ : ZMod p ≃ (nsmulAddMonoidHom (α := G) p).ker) (P : G → Prop) :
    (Finset.univ.filter fun t : ZMod p => P (φ t : G)).card =
      (Finset.univ.filter fun u : G => p • u = 0 ∧ P u).card := by
  classical
  apply Finset.card_bij (fun t _ => (φ t : G))
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨(φ t).property, ht⟩
  · intro t₁ _ t₂ _ ht
    exact φ.injective (Subtype.ext ht)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨φ.symm ⟨u, hu.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa only [Equiv.apply_symm_apply] using hu.2
    · exact congrArg Subtype.val (φ.apply_symm_apply ⟨u, hu.1⟩)
theorem forall_lt_one_or_lt_two_mul_card (hvp : v (p : L) < 1)
    (hG : (Finset.univ.filter fun u : G => p • u = 0).card = p) {f : G → L}
    (hf : M.IsFourierIntegral v f) (c : G) :
    (∀ u : G, p • u = 0 → v (f (c + u)) < 1) ∨
      p < 2 * (Finset.univ.filter fun u : G => p • u = 0 ∧ v (f (c + u)) = 1).card := by
  classical
  let R := v.valuationSubring
  let k := IsLocalRing.ResidueField R
  let _ : CharP k p := valuation_residue_charP (v := v) hvp
  obtain ⟨φ, hφ0, hmom⟩ := exists_torsion_residue_moments hvp hG
  let g : ZMod p → k := fun t => (IsLocalRing.residue R)
    (⟨f (c + (φ t : G)), hf.le_one _⟩ : R)
  have hgm (r : ℕ) (hr : 2 * r < p - 1) :
      ∑ t, g t * (t.val : k) ^ r = 0 := hmom hf c r hr
  have hunit_iff (t : ZMod p) : g t ≠ 0 ↔ v (f (c + (φ t : G))) = 1 := by
    rw [ne_eq, valuation_residue_eq_zero_iff (v := v) (hf.le_one _)]
    constructor
    · intro ht
      exact le_antisymm (hf.le_one _) (le_of_not_gt ht)
    · intro ht hn
      rw [ht] at hn
      exact (lt_irrefl (1 : ℝ≥0)) hn
  rcases eq_zero_or_lt_two_mul_card_of_moments g hgm with hg | hg
  · left
    intro u hu
    let t : (nsmulAddMonoidHom (α := G) p).ker := ⟨u, hu⟩
    have hz : g (φ.symm t) = 0 := by rw [hg]; rfl
    have hz' : (IsLocalRing.residue R)
        (⟨f (c + u), hf.le_one _⟩ : R) = 0 := by
      simpa only [g, t, Equiv.apply_symm_apply] using hz
    exact (valuation_residue_eq_zero_iff (v := v) (hf.le_one _)).mp hz'
  · right
    have hcount : (Finset.univ.filter fun t : ZMod p => g t ≠ 0).card =
        (Finset.univ.filter fun u : G => p • u = 0 ∧ v (f (c + u)) = 1).card := by
      have hfilter : (Finset.univ.filter fun t : ZMod p => g t ≠ 0) =
          (Finset.univ.filter fun t : ZMod p => v (f (c + (φ t : G))) = 1) := by
        ext t
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hunit_iff t
      rw [hfilter]
      convert card_torsion_filter φ (fun u => v (f (c + u)) = 1) using 1 <;>
        (apply congrArg Finset.card; ext; simp)
    rw [← hcount]
    exact hg
theorem valuation_sub_lt_one (hvp : v (p : L) < 1)
    (hG : (Finset.univ.filter fun u : G => p • u = 0).card = p) {f : G → L}
    (hf : M.IsFourierIntegral v f) (hunit : ∀ x, v (f x) = 1)
    (hinv : M.IsFourierIntegral v fun x => (f x)⁻¹) (c : G) {u : G} (hu : p • u = 0) :
    v (f (c + u) - f c) < 1 := by
  classical
  let R := v.valuationSubring
  let k := IsLocalRing.ResidueField R
  let _ : CharP k p := valuation_residue_charP (v := v) hvp
  obtain ⟨φ, hφ0, hmom⟩ := exists_torsion_residue_moments hvp hG
  let g : ZMod p → k := fun t => (IsLocalRing.residue R)
    (⟨f (c + (φ t : G)), hf.le_one _⟩ : R)
  have hnonzero (t : ZMod p) : f (c + (φ t : G)) ≠ 0 := by
    intro hzero
    have h := hunit (c + (φ t : G))
    simp [hzero] at h
  have hg0 (t : ZMod p) : g t ≠ 0 := by
    intro hzero
    have hlt := (valuation_residue_eq_zero_iff (v := v) (hf.le_one _)).mp hzero
    rw [hunit] at hlt
    exact (lt_irrefl (1 : ℝ≥0)) hlt
  have hgm (r : ℕ) (hr : 2 * r < p - 1) :
      ∑ t, g t * (t.val : k) ^ r = 0 :=
    hmom hf c r hr
  have hginvm (r : ℕ) (hr : 2 * r < p - 1) :
      ∑ t, (g t)⁻¹ * (t.val : k) ^ r = 0 := by
    calc
      _ = ∑ t : ZMod p,
          (IsLocalRing.residue R)
              (⟨(f (c + (φ t : G)))⁻¹, hinv.le_one _⟩ : R) * (t.val : k) ^ r := by
            apply Finset.sum_congr rfl
            intro t _
            rw [valuation_residue_inv_eq (v := v) (hf.le_one _) (hinv.le_one _) (hnonzero t)]
      _ = 0 := hmom hinv c r hr
  have hconst (t : ZMod p) : g t = g 0 :=
    eq_const_of_moments g hg0 hgm hginvm t
  let t : ZMod p := φ.symm (⟨u, hu⟩ : (nsmulAddMonoidHom (α := G) p).ker)
  have hres : (IsLocalRing.residue R) (⟨f (c + u), hf.le_one _⟩ : R) =
      (IsLocalRing.residue R) (⟨f c, hf.le_one _⟩ : R) := by
    simpa only [g, t, Equiv.apply_symm_apply, hφ0, AddSubgroup.coe_zero, add_zero] using hconst t
  exact (valuation_residue_eq_iff (v := v) (hf.le_one _) (hf.le_one _)).mp hres
private def HasTwoFourierBound {L : Type*} [Field L] {p s : ℕ} [Fact p.Prime]
    (v : Valuation L ℝ≥0) (ζ : L) (F : (Fin 2 → ZMod (p ^ s)) → L) : Prop :=
  ∀ q : Fin 2 → ZMod (p ^ s),
    v (∑ x : Fin 2 → ZMod (p ^ s), F x *
      ζ ^ (∑ i, (q i).val * (x i).val)) ^ 2 ≤ v (p : L) ^ (s * 2)
private theorem model_torsion_residue_moments {G L : Type*} [AddCommGroup G] [Fintype G]
    [Field L] {p s : ℕ} [Fact p.Prime] (v : Valuation L ℝ≥0)
    (hvp : v (p : L) < 1) (hs : 1 ≤ s)
    (E : (Fin 2 → ZMod (p ^ s)) ≃+ AddCommGroup.primaryComponent G p)
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ s)) (F : G → L)
    (hF : ∀ x, v (F x) ≤ 1) (c : G)
    (hS : HasTwoFourierBound v ζ (fun x => F (c + (E x : G))))
    (r₁ r₂ : ℕ) (hr : r₁ + r₂ < p - 1) :
    ∑ w : Fin 2 → ZMod p,
      (IsLocalRing.residue v.valuationSubring)
        (⟨F (c + (torsionModelEquiv hs E w : G)), hF _⟩ : v.valuationSubring) *
        ((w 0).val : IsLocalRing.ResidueField v.valuationSubring) ^ r₁ *
        ((w 1).val : IsLocalRing.ResidueField v.valuationSubring) ^ r₂ = 0 := by
  classical
  have h := two_model_residue_moments v hvp hs hζ
    (fun x => F (c + (E x : G))) (fun x => hF _)
    (by simpa only [HasTwoFourierBound, Fintype.card_fin] using hS) r₁ r₂ hr
  have hcoord (w : Fin 2 → ZMod p) :
      (E (fun i => torsionHom hs (w i)) : G) = (torsionModelEquiv hs E w : G) :=
    (torsionModelEquiv_apply hs E w).symm
  simpa only [hcoord] using h
private noncomputable def integralValueResidue {G L : Type*} [Field L]
    (v : Valuation L ℝ≥0)
    (f : G → L) (hf : ∀ x, v (f x) ≤ 1) (x : G) :
    IsLocalRing.ResidueField v.valuationSubring :=
  (IsLocalRing.residue v.valuationSubring) (⟨f x, hf x⟩ : v.valuationSubring)
private theorem integralValueResidue_ne_zero {G L : Type*} [Field L]
    (v : Valuation L ℝ≥0) (f : G → L) (hf : ∀ x, v (f x) ≤ 1)
    (hunit : ∀ x, v (f x) = 1) (x : G) :
    integralValueResidue v f hf x ≠ 0 := by
  intro hz
  have hlt := (valuation_residue_eq_zero_iff (v := v) (hf x)).mp hz
  rw [hunit] at hlt
  exact (lt_irrefl (1 : ℝ≥0)) hlt
private theorem separated_residue_eq {G L : Type*} [AddCommGroup G] [Field L]
    {p : ℕ} [Fact p.Prime]
    (v : Valuation L ℝ≥0) (f : G → L) (hf : ∀ x, v (f x) ≤ 1)
    (hunit : ∀ x, v (f x) = 1) (c a b : G)
    (hsep : ∀ i j : ℕ, v (f (c + i • a + j • b) * f c -
      f (c + i • a) * f (c + j • b)) < 1)
    (ht0 : integralValueResidue v f hf c ≠ 0) (i j : ZMod p) :
    integralValueResidue v f hf (c + i.val • a + j.val • b) =
      integralValueResidue v f hf (c + i.val • a) *
        (integralValueResidue v f hf (c + j.val • b) *
          (integralValueResidue v f hf c)⁻¹) := by
  let R := v.valuationSubring
  change (IsLocalRing.residue R)
      (⟨f (c + i.val • a + j.val • b), hf _⟩ : R) =
    (IsLocalRing.residue R) (⟨f (c + i.val • a), hf _⟩ : R) *
      ((IsLocalRing.residue R) (⟨f (c + j.val • b), hf _⟩ : R) *
        ((IsLocalRing.residue R) (⟨f c, hf c⟩ : R))⁻¹)
  simp only [integralValueResidue] at ht0
  have hxle : v (f (c + i.val • a + j.val • b) * f c) ≤ 1 := by
    rw [map_mul, hunit, hunit, one_mul]
  have hyle : v (f (c + i.val • a) * f (c + j.val • b)) ≤ 1 := by
    rw [map_mul, hunit, hunit, one_mul]
  have heq := (valuation_residue_eq_iff (v := v) hxle hyle).mpr (hsep i.val j.val)
  have hp : (IsLocalRing.residue R)
        (⟨f (c + i.val • a + j.val • b), hf _⟩ : R) *
        (IsLocalRing.residue R) (⟨f c, hf c⟩ : R) =
      (IsLocalRing.residue R) (⟨f (c + i.val • a), hf _⟩ : R) *
        (IsLocalRing.residue R) (⟨f (c + j.val • b), hf _⟩ : R) := by
    have heq' : (IsLocalRing.residue R)
        ((⟨f (c + i.val • a + j.val • b), hf _⟩ : R) * (⟨f c, hf c⟩ : R)) =
      (IsLocalRing.residue R)
        ((⟨f (c + i.val • a), hf _⟩ : R) *
          (⟨f (c + j.val • b), hf _⟩ : R)) := by
      convert heq using 1
    simpa only [map_mul] using heq'
  calc
    _ = ((IsLocalRing.residue R)
        (⟨f (c + i.val • a + j.val • b), hf _⟩ : R) *
          (IsLocalRing.residue R) (⟨f c, hf c⟩ : R)) *
          ((IsLocalRing.residue R) (⟨f c, hf c⟩ : R))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ ht0, mul_one]
    _ = _ := by rw [hp]; ring
private theorem separated_moment_product {p : ℕ} [Fact p.Prime]
    {k : Type*} [Field k] (A D : ZMod p → k)
    (g : (Fin 2 → ZMod p) → k)
    (hg : ∀ u, g u = A (u 0) * D (u 1))
    (hmom : ∀ r₁ r₂ : ℕ, r₁ + r₂ < p - 1 →
      ∑ u : Fin 2 → ZMod p,
        g u * ((u 0).val : k) ^ r₁ * ((u 1).val : k) ^ r₂ = 0)
    (r₁ r₂ : ℕ) (hr : r₁ + r₂ < p - 1) :
    (∑ i, A i * (i.val : k) ^ r₁) *
      (∑ j, D j * (j.val : k) ^ r₂) = 0 := by
  rw [← sum_two_separable A D r₁ r₂]
  convert hmom r₁ r₂ hr using 1
  apply Finset.sum_congr rfl
  intro u _
  rw [hg u]
private def HasTwoMoments {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    (g : (Fin 2 → ZMod p) → k) : Prop :=
  ∀ r₁ r₂ : ℕ, r₁ + r₂ < p - 1 →
    ∑ u : Fin 2 → ZMod p,
      g u * ((u 0).val : k) ^ r₁ * ((u 1).val : k) ^ r₂ = 0
private theorem separated_moments_const {p : ℕ} [Fact p.Prime]
    {k : Type*} [Field k] [CharP k p]
    (A D : ZMod p → k) (hA0 : ∀ i, A i ≠ 0) (hD0 : ∀ j, D j ≠ 0)
    (q : (Fin 2 → ZMod p) → k) (hq : ∀ u, q u = A (u 0) * D (u 1))
    (hmom : HasTwoMoments q) (hinvmom : HasTwoMoments (fun u => (q u)⁻¹)) :
    (∀ i, A i = A 0) ∨ (∀ j, D j = D 0) := by
  have hprod (r₁ r₂ : ℕ) (hr : r₁ + r₂ < p - 1) :
      (∑ i, A i * (i.val : k) ^ r₁) *
        (∑ j, D j * (j.val : k) ^ r₂) = 0 :=
    separated_moment_product A D q hq hmom r₁ r₂ hr
  have hprod_inv (r₁ r₂ : ℕ) (hr : r₁ + r₂ < p - 1) :
      (∑ i, (A i)⁻¹ * (i.val : k) ^ r₁) *
        (∑ j, (D j)⁻¹ * (j.val : k) ^ r₂) = 0 := by
    apply separated_moment_product (fun i => (A i)⁻¹) (fun j => (D j)⁻¹)
      (fun u => (q u)⁻¹) _ hinvmom r₁ r₂ hr
    intro u
    rw [hq u]
    ring
  exact forall_eq_or_forall_eq_of_moments A D hA0 hD0 hprod hprod_inv
private theorem valuation_const_along_torsion {G L : Type*} [AddCommGroup G] [Field L]
    {p : ℕ} [Fact p.Prime] (v : Valuation L ℝ≥0) (f : G → L)
    (hf : ∀ x, v (f x) ≤ 1) (c a : G) (ha : p • a = 0)
    (hres : ∀ u : ZMod p, integralValueResidue v f hf (c + u.val • a) =
      integralValueResidue v f hf c) :
    ∀ i : ℕ, v (f (c + i • a) - f c) < 1 := by
  intro i
  have hi : i • a = ((i : ZMod p).val) • a := by
    simpa only [ZMod.val_natCast] using nsmul_eq_mod_nsmul i ha
  have heq : integralValueResidue v f hf (c + i • a) =
      integralValueResidue v f hf c := by simpa only [hi] using hres (i : ZMod p)
  exact (valuation_residue_eq_iff (v := v) (hf _) (hf _)).mp heq
open scoped Classical in
private structure SeparatedMomentData {G L : Type*} [AddCommGroup G] [Field L]
    {p : ℕ} [Fact p.Prime] (v : Valuation L ℝ≥0) (f : G → L)
    (hf : ∀ x, v (f x) ≤ 1)
    (τ : (Fin 2 → ZMod p) ≃+ (nsmulAddMonoidHom (α := G) p).ker)
    (B : (Fin 2 → ZMod p) ≃+ (Fin 2 → ZMod p)) (c a b : G) : Prop where
  hsep : ∀ i j : ℕ, v (f (c + i • a + j • b) * f c -
      f (c + i • a) * f (c + j • b)) < 1
  hmom : ∀ r₁ r₂ : ℕ, r₁ + r₂ < p - 1 →
      ∑ u : Fin 2 → ZMod p,
        (IsLocalRing.residue v.valuationSubring)
          (⟨f (c + (τ (B u) : G)), hf _⟩ : v.valuationSubring) *
          ((u 0).val : IsLocalRing.ResidueField v.valuationSubring) ^ r₁ *
          ((u 1).val : IsLocalRing.ResidueField v.valuationSubring) ^ r₂ = 0
  hinvmom : ∀ r₁ r₂ : ℕ, r₁ + r₂ < p - 1 →
      ∑ u : Fin 2 → ZMod p,
        ((IsLocalRing.residue v.valuationSubring)
          (⟨f (c + (τ (B u) : G)), hf _⟩ : v.valuationSubring))⁻¹ *
          ((u 0).val : IsLocalRing.ResidueField v.valuationSubring) ^ r₁ *
          ((u 1).val : IsLocalRing.ResidueField v.valuationSubring) ^ r₂ = 0
private theorem separated_from_moments {G L : Type*} [AddCommGroup G] [Fintype G] [Field L]
    {p : ℕ} [Fact p.Prime] (M : MetricGroup G L) (v : Valuation L ℝ≥0)
    (hvp : v (p : L) < 1) {f : G → L} (hf : M.IsFourierIntegral v f)
    (hunit : ∀ x, v (f x) = 1)
    (τ : (Fin 2 → ZMod p) ≃+ (nsmulAddMonoidHom (α := G) p).ker)
    {a b : G} (ha : p • a = 0) (hb : p • b = 0)
    (B : (Fin 2 → ZMod p) ≃+ (Fin 2 → ZMod p))
    (hB : ∀ u, ((τ (B u) : (nsmulAddMonoidHom (α := G) p).ker) : G) =
      (u 0).val • a + (u 1).val • b)
    (c : G)
    (hdata : SeparatedMomentData v f hf.le_one τ B c a b) :
    (∀ i : ℕ, v (f (c + i • a) - f c) < 1) ∨
      ∀ j : ℕ, v (f (c + j • b) - f c) < 1 := by
  classical
  rcases hdata with ⟨hsep, hmom, hinvmom⟩
  let R := v.valuationSubring
  let k := IsLocalRing.ResidueField R
  let _ : CharP k p := valuation_residue_charP (v := v) hvp
  let t0 : k := (IsLocalRing.residue R) (⟨f c, hf.le_one c⟩ : R)
  let A : ZMod p → k := fun i =>
    (IsLocalRing.residue R) (⟨f (c + i.val • a), hf.le_one _⟩ : R)
  let C : ZMod p → k := fun j =>
    (IsLocalRing.residue R) (⟨f (c + j.val • b), hf.le_one _⟩ : R)
  let D : ZMod p → k := fun j => C j * t0⁻¹
  have hres_ne (x : G) :
      (IsLocalRing.residue R) (⟨f x, hf.le_one x⟩ : R) ≠ 0 :=
    integralValueResidue_ne_zero v f hf.le_one hunit x
  have ht0 : t0 ≠ 0 := hres_ne c
  have hA0 (i : ZMod p) : A i ≠ 0 := hres_ne _
  have hC0 (j : ZMod p) : C j ≠ 0 := hres_ne _
  have hD0 (j : ZMod p) : D j ≠ 0 := mul_ne_zero (hC0 j) (inv_ne_zero ht0)
  have hsep_B (u : Fin 2 → ZMod p) :
      (IsLocalRing.residue R)
        (⟨f (c + (τ (B u) : G)), hf.le_one _⟩ : R) = A (u 0) * D (u 1) := by
    rw [hB u]
    simpa only [integralValueResidue, A, D, C, t0, add_assoc] using
      separated_residue_eq v f hf.le_one hunit c a b hsep ht0 (u 0) (u 1)
  let q : (Fin 2 → ZMod p) → k := fun u =>
    (IsLocalRing.residue R) (⟨f (c + (τ (B u) : G)), hf.le_one _⟩ : R)
  have hqmom : HasTwoMoments q := by
    simpa only [HasTwoMoments, q] using hmom
  have hqinv : HasTwoMoments (fun u => (q u)⁻¹) := by
    simpa only [HasTwoMoments, q] using hinvmom
  rcases separated_moments_const A D hA0 hD0 q hsep_B hqmom hqinv with hA | hD
  · left
    apply valuation_const_along_torsion v f hf.le_one c a ha
    intro u
    simpa [integralValueResidue, A] using hA u
  · right
    apply valuation_const_along_torsion v f hf.le_one c b hb
    intro u
    have hC : C u = C 0 := by
      apply mul_right_cancel₀ (inv_ne_zero ht0)
      exact hD u
    simpa [integralValueResidue, C] using hC
private theorem separated_of_model {G L : Type*} [AddCommGroup G] [Fintype G] [Field L]
    {p s : ℕ} [Fact p.Prime] (M : MetricGroup G L) (v : Valuation L ℝ≥0)
    (hvp : v (p : L) < 1) (hs : 1 ≤ s)
    (E : (Fin 2 → ZMod (p ^ s)) ≃+ AddCommGroup.primaryComponent G p)
    (ζ : L) (hζ : IsPrimitiveRoot ζ (p ^ s)) {f : G → L}
    (hf : M.IsFourierIntegral v f) (hunit : ∀ x, v (f x) = 1)
    (hinv : M.IsFourierIntegral v fun x => (f x)⁻¹)
    {a b : G} (ha : p • a = 0) (hb : p • b = 0)
    (hab : ∀ i j : ZMod p, i.val • a + j.val • b = 0 → i = 0 ∧ j = 0) (c : G)
    (hsep : ∀ i j : ℕ, v (f (c + i • a + j • b) * f c -
      f (c + i • a) * f (c + j • b)) < 1)
    (hSf : HasTwoFourierBound v ζ (fun x => f (c + (E x : G))))
    (hSi : HasTwoFourierBound v ζ (fun x => (f (c + (E x : G)))⁻¹)) :
    (∀ i : ℕ, v (f (c + i • a) - f c) < 1) ∨
      ∀ j : ℕ, v (f (c + j • b) - f c) < 1 := by
  classical
  let τ := torsionModelEquiv hs E
  obtain ⟨B, hB⟩ := exists_torsion_basis_change τ a b ha hb hab
  let R := v.valuationSubring
  let k := IsLocalRing.ResidueField R
  let _ : CharP k p := valuation_residue_charP (v := v) hvp
  let g : (Fin 2 → ZMod p) → k := fun w =>
    (IsLocalRing.residue R) (⟨f (c + (τ w : G)), hf.le_one _⟩ : R)
  have hstd (r₁ r₂ : ℕ) (hr : r₁ + r₂ < p - 1) :
      ∑ w : Fin 2 → ZMod p, g w * (w 0).val ^ r₁ * (w 1).val ^ r₂ = 0 :=
    model_torsion_residue_moments v hvp hs E ζ hζ f hf.le_one c hSf r₁ r₂ hr
  have hmom (r₁ r₂ : ℕ) (hr : r₁ + r₂ < p - 1) :
      ∑ u : Fin 2 → ZMod p, g (B u) * (u 0).val ^ r₁ * (u 1).val ^ r₂ = 0 :=
    moments_of_addEquiv g hstd B r₁ r₂ hr
  have hne (x : G) : f x ≠ 0 := by
    intro h0
    have hh := hunit x
    simp [h0] at hh
  have hginv (w : Fin 2 → ZMod p) :
      (IsLocalRing.residue R)
        (⟨(f (c + (τ w : G)))⁻¹, hinv.le_one _⟩ : R) = (g w)⁻¹ := by
    exact valuation_residue_inv_eq v (hf.le_one _) (hinv.le_one _) (hne _)
  have hstdInv (r₁ r₂ : ℕ) (hr : r₁ + r₂ < p - 1) :
      ∑ w : Fin 2 → ZMod p, (g w)⁻¹ * (w 0).val ^ r₁ * (w 1).val ^ r₂ = 0 := by
    have h := model_torsion_residue_moments v hvp hs E ζ hζ
      (fun x => (f x)⁻¹) hinv.le_one c hSi r₁ r₂ hr
    calc
      _ = ∑ w : Fin 2 → ZMod p,
          (IsLocalRing.residue R)
            (⟨(f (c + (τ w : G)))⁻¹, hinv.le_one _⟩ : R) *
              (w 0).val ^ r₁ * (w 1).val ^ r₂ := by
            apply Finset.sum_congr rfl
            intro w _
            rw [hginv w]
      _ = 0 := h
  have hinvmom (r₁ r₂ : ℕ) (hr : r₁ + r₂ < p - 1) :
      ∑ u : Fin 2 → ZMod p, (g (B u))⁻¹ * (u 0).val ^ r₁ * (u 1).val ^ r₂ = 0 :=
    moments_of_addEquiv (fun w => (g w)⁻¹) hstdInv B r₁ r₂ hr
  exact separated_from_moments M v hvp hf hunit τ ha hb B hB c ⟨hsep, hmom, hinvmom⟩
omit [DecidableEq G] in
theorem forall_or_forall_of_separated (hvp : v (p : L) < 1) {s : ℕ} (hs : 1 ≤ s)
    (e : (Fin 2 → ZMod (p ^ s)) →+ G) (he : Function.Injective e)
    (hH : ∀ (x : G) (n : ℕ), p ^ n • x = 0 → x ∈ Set.range e) {f : G → L}
    (hf : M.IsFourierIntegral v f) (hunit : ∀ x, v (f x) = 1)
    (hinv : M.IsFourierIntegral v fun x => (f x)⁻¹) {a b : G} (ha : p • a = 0)
    (hb : p • b = 0) (hab : ∀ i j : ZMod p, i.val • a + j.val • b = 0 → i = 0 ∧ j = 0) (c : G)
    (hsep : ∀ i j : ℕ, v (f (c + i • a + j • b) * f c - f (c + i • a) * f (c + j • b)) < 1) :
    (∀ i : ℕ, v (f (c + i • a) - f c) < 1) ∨ ∀ j : ℕ, v (f (c + j • b) - f c) < 1 := by
  classical
  let H := AddCommGroup.primaryComponent G p
  let E := primaryModelEquiv e he hH
  have hcard : Nat.card H = p ^ (s * 2) := by
    simpa only [Fintype.card_fin] using primaryModelEquiv_card E
  have hnondeg : ∀ x : G, x ∈ H → (∀ h ∈ H, M.bichar x h = 1) → x = 0 :=
    fun x hx horth => M.primary_bichar_nondegenerate hcard hx horth
  obtain ⟨ζ, hζ⟩ := exists_primary_root hs M E hnondeg
  have hfreq := exists_pairing_frequency M E ζ hζ hnondeg
  have hSf (q : Fin 2 → ZMod (p ^ s)) :
      v (∑ x : Fin 2 → ZMod (p ^ s), f (c + (E x : G)) *
        ζ ^ (∑ i, (q i).val * (x i).val)) ^ 2 ≤ v (p : L) ^ (s * 2) := by
    simpa only [Fintype.card_fin] using
      M.valuation_model_fourier_sq_le v hvp E ζ hfreq hf c q
  have hSi (q : Fin 2 → ZMod (p ^ s)) :
      v (∑ x : Fin 2 → ZMod (p ^ s), (f (c + (E x : G)))⁻¹ *
        ζ ^ (∑ i, (q i).val * (x i).val)) ^ 2 ≤ v (p : L) ^ (s * 2) := by
    simpa only [Fintype.card_fin] using
      M.valuation_model_fourier_sq_le v hvp E ζ hfreq hinv c q
  exact separated_of_model M v hvp hs E ζ hζ hf hunit hinv ha hb hab c hsep hSf hSi
end MetricGroup.IsFourierIntegral
end SIC
end

section
open scoped NNReal
namespace SIC
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {L : Type*} [Field L]
namespace MetricGroup
variable (M : MetricGroup G L) (v : Valuation L ℝ≥0)
omit [DecidableEq G] in
private theorem gaussian_nsmul_pow_sq (n : ℕ) (x : G) :
    M.gaussian (n • x) = M.gaussian x ^ (n * n) := by
  have hb : M.bichar x x = M.gaussian x ^ 2 := by
    have h := M.gaussian_add x (-x)
    rw [add_neg_cancel, M.gaussian_zero, M.gaussian_neg, M.bichar_neg_right] at h
    field_simp [M.bichar_ne_zero x x] at h
    simpa only [pow_two] using h
  induction n with
  | zero => simp
  | succ n ih =>
      rw [succ_nsmul, M.gaussian_add, ih, M.bichar_nsmul_left, hb]
      have he : (n + 1) * (n + 1) = n * n + 1 + 2 * n := by ring
      rw [he, pow_add, pow_add, pow_mul]
      ring
omit [DecidableEq G] in
private theorem bichar_primary_orthogonal {p s : ℕ} {P Q : AddSubgroup G}
    (hPcard : Nat.card P = p ^ s)
    (hPkill : ∀ x : P, p ^ s • (x : G) = 0)
    (hcop : (Nat.card P).Coprime (Nat.card Q))
    (u : P) (w : Q) : M.bichar (u : G) (w : G) = 1 := by
  classical
  have hu : M.bichar (u : G) (w : G) ^ (p ^ s) = 1 := by
    rw [← M.bichar_nsmul_left, hPkill u, M.bichar_zero_left]
  have hw : M.bichar (u : G) (w : G) ^ Nat.card Q = 1 := by
    rw [← M.bichar_nsmul_right]
    have hk := (card_nsmul_eq_zero : Fintype.card Q • w = 0)
    have hh := congrArg Subtype.val hk
    change Fintype.card Q • (w : G) = 0 at hh
    rw [Nat.card_eq_fintype_card, hh, M.bichar_zero_right]
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (hPcard ▸ hcop) (orderOf_dvd_of_pow_eq_one hu) (orderOf_dvd_of_pow_eq_one hw))
omit [DecidableEq G] in
private theorem sum_gaussian_inv_factor {P Q : AddSubgroup G} [Fintype P] [Fintype Q]
    (e : P × Q ≃ G)
    (he : ∀ z : P × Q, e z = (z.1 : G) + (z.2 : G))
    (horth : ∀ u : P, ∀ w : Q, M.bichar (u : G) (w : G) = 1) :
    (∑ x : G, (M.gaussian x)⁻¹) =
      (∑ u : P, (M.gaussian u)⁻¹) * ∑ w : Q, (M.gaussian w)⁻¹ := by
  calc
    _ = ∑ z : P × Q, (M.gaussian ((z.1 : G) + (z.2 : G)))⁻¹ :=
      (Fintype.sum_equiv e
        (fun z => (M.gaussian ((z.1 : G) + (z.2 : G)))⁻¹)
        (fun x => (M.gaussian x)⁻¹) (fun z => by rw [he])).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have hgaussInv (u : P) (w : Q) :
          (M.gaussian ((u : G) + (w : G)))⁻¹ =
            (M.gaussian u)⁻¹ * (M.gaussian w)⁻¹ := by
        rw [M.gaussian_add, horth]
        simp only [one_mul, mul_inv_rev, mul_comm]
      simp_rw [hgaussInv]
      exact (Finset.sum_mul_sum Finset.univ Finset.univ _ _).symm
omit [DecidableEq G] in
private theorem complement_nondegenerate {P Q : AddSubgroup G}
    (e : P × Q ≃ G)
    (he : ∀ z : P × Q, e z = (z.1 : G) + (z.2 : G))
    (horth : ∀ u : P, ∀ w : Q, M.bichar (u : G) (w : G) = 1) :
    ∀ y ∈ Q, (∀ x ∈ Q, M.bichar x y = 1) → y = 0 := by
  intro y hy h
  apply M.nondegenerate y
  intro z
  obtain ⟨⟨u, w⟩, rfl⟩ := e.surjective z
  rw [he]
  change M.bichar y ((u : G) + (w : G)) = 1
  rw [M.bichar_add_right, M.bichar_comm y u, horth u ⟨y, hy⟩,
    M.bichar_comm y w, h w w.property, one_mul]
omit [DecidableEq G] in
private theorem valuation_complement_sum {Q : AddSubgroup G} [Fintype Q]
    (hQnondeg : ∀ y ∈ Q, (∀ x ∈ Q, M.bichar x y = 1) → y = 0)
    (hQnatunit : v (Nat.card Q : L) = 1) :
    v (∑ w : Q, (M.gaussian w)⁻¹) = 1 := by
  have hQprod := M.sum_gaussian_inv_mul_sum_gaussian Q hQnondeg
  have hQprod' : (∑ w : Q, (M.gaussian w)⁻¹) *
      ∑ w : Q, M.gaussian w = (Nat.card Q : L) := by
    convert hQprod using 1
    congr 1 <;> apply Finset.sum_congr (Finset.ext (by simp)) <;> simp
  have hA : v (∑ w : Q, (M.gaussian w)⁻¹) ≤ 1 := by
    apply v.map_sum_le
    intro w _
    rw [map_inv₀, M.valuation_gaussian v, inv_one]
  have hB : v (∑ w : Q, M.gaussian w) ≤ 1 := by
    apply v.map_sum_le
    intro w _
    rw [M.valuation_gaussian v]
  have hAB : v (∑ w : Q, (M.gaussian w)⁻¹) *
      v (∑ w : Q, M.gaussian w) = 1 := by
    calc
      _ = v ((∑ w : Q, (M.gaussian w)⁻¹) * ∑ w : Q, M.gaussian w) :=
        (map_mul v _ _).symm
      _ = v (Nat.card Q : L) := congrArg v hQprod'
      _ = 1 := hQnatunit
  apply le_antisymm hA
  calc
    1 = v (∑ w : Q, (M.gaussian w)⁻¹) *
        v (∑ w : Q, M.gaussian w) := hAB.symm
    _ ≤ v (∑ w : Q, (M.gaussian w)⁻¹) * 1 :=
      mul_le_mul_of_nonneg_left hB bot_le
    _ = _ := mul_one _
omit [DecidableEq G] in
private theorem valuation_primary_sum_sq {p s : ℕ} [Fact p.Prime]
    {P : AddSubgroup G} [Fintype P] (hvp : v (p : L) < 1)
    (hPkill : ∀ x : P, p ^ s • (x : G) = 0)
    (hPnondeg : ∀ y ∈ P, (∀ x ∈ P, M.bichar x y = 1) → y = 0) :
    v (∑ u : P, (M.gaussian u)⁻¹) ^ 2 = v (Nat.card P : L) := by
  have hPprod := M.sum_gaussian_inv_mul_sum_gaussian P hPnondeg
  have hPprod' : (∑ u : P, (M.gaussian u)⁻¹) *
      ∑ u : P, M.gaussian u = (Nat.card P : L) := by
    convert hPprod using 1
    congr 1 <;> apply Finset.sum_congr (Finset.ext (by simp)) <;> simp
  have hPconj : v (∑ u : P, (M.gaussian u)⁻¹) =
      v (∑ u : P, M.gaussian u) := by
    have hpower (u : P) : M.gaussian (u : G) ^ p ^ (s + s) = 1 := by
      have hu := M.gaussian_nsmul_pow_sq (p ^ s) (u : G)
      rw [hPkill u, M.gaussian_zero] at hu
      simpa only [pow_add] using hu.symm
    simpa using
      valuation_sum_inv_eq v hvp Finset.univ (fun u : P => M.gaussian u)
        (fun u _ => hpower u)
  have h := congrArg v hPprod'
  rw [map_mul] at h
  simpa only [hPconj, pow_two] using h
omit [DecidableEq G] in
private theorem valuation_gaussSum_of_split {p s : ℕ} [Fact p.Prime]
    (hvp : v (p : L) < 1) (Q : AddSubgroup G)
    (hPcard : Nat.card (AddCommGroup.primaryComponent G p) = p ^ s)
    (hPkill : ∀ x : AddCommGroup.primaryComponent G p, p ^ s • (x : G) = 0)
    (hQcard : Nat.card Q = (AddCommGroup.primaryComponent G p).index)
    (hprod : Nat.card (AddCommGroup.primaryComponent G p) * Nat.card Q = Nat.card G)
    (e : AddCommGroup.primaryComponent G p × Q ≃ G)
    (he : ∀ z, e z = (z.1 : G) + (z.2 : G))
    (horth : ∀ u : AddCommGroup.primaryComponent G p, ∀ w : Q,
      M.bichar (u : G) (w : G) = 1) : v M.gaussSum = 1 := by
  classical
  let P := AddCommGroup.primaryComponent G p
  have hfactorInv := M.sum_gaussian_inv_factor e he horth
  have hPnondeg : ∀ y ∈ P, (∀ x ∈ P, M.bichar x y = 1) → y = 0 := by
    intro y hy h
    apply M.primary_bichar_nondegenerate hPcard hy
    intro x hx
    rw [M.bichar_comm]
    exact h x hx
  have hQnondeg := M.complement_nondegenerate e he horth
  have hQnatunit : v (Nat.card Q : L) = 1 := by
    apply valuation_natCast_eq_one v hvp
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp
      (by simpa only [hQcard] using primaryComponent_index_coprime (A := G) (p := p))
  have hQunit := M.valuation_complement_sum v hQnondeg hQnatunit
  have hPval := M.valuation_primary_sum_sq v hvp hPkill hPnondeg
  have hsval : (v M.sqrtCard) ^ 2 =
      v (∑ u : P, (M.gaussian u)⁻¹) ^ 2 := by
    calc
      _ = v (M.sqrtCard ^ 2) := (map_pow v _ _).symm
      _ = v (Fintype.card G : L) := by rw [M.sqrtCard_sq]
      _ = v (Nat.card P : L) * v (Nat.card Q : L) := by
        rw [← Nat.card_eq_fintype_card, ← hprod, Nat.cast_mul, map_mul]
      _ = _ := by
        rw [hQnatunit, mul_one, ← hPval]
  have hsumval : v (∑ x : G, (M.gaussian x)⁻¹) = v M.sqrtCard := by
    rw [hfactorInv, map_mul, hQunit, mul_one]
    exact (sq_eq_sq₀ bot_le bot_le).mp hsval.symm
  unfold gaussSum
  rw [map_mul, map_inv₀, hsumval]
  exact inv_mul_cancel₀ ((map_ne_zero v).mpr M.sqrtCard_ne_zero)
omit [Fintype G] [DecidableEq G] in
private theorem primary_card_pow [Finite G] {p : ℕ} [Fact p.Prime] :
    ∃ s : ℕ, Nat.card (AddCommGroup.primaryComponent G p) = p ^ s := by
  classical
  let P := AddCommGroup.primaryComponent G p
  have hpGroup : IsPGroup p (Multiplicative P) := by
    rw [isPGroup_iff_pow_pow_eq_one]
    intro x
    obtain ⟨k, hk⟩ := AddCommGroup.mem_primaryComponent.mp x.toAdd.property
    refine ⟨k, ?_⟩
    change (p ^ k • (x.toAdd : P)) = 0
    exact Subtype.ext hk
  obtain ⟨s, hs⟩ := IsPGroup.iff_card.mp hpGroup
  exact ⟨s, (Nat.card_congr (Equiv.refl P : Multiplicative P ≃ P)).symm.trans hs⟩
omit [DecidableEq G] in
private theorem primary_orthogonal_split {p s : ℕ} [Fact p.Prime]
    (P : AddSubgroup G) (hP : P = AddCommGroup.primaryComponent G p)
    (hPcard : Nat.card P = p ^ s) :
    ∃ Q : AddSubgroup G, ∃ e : P × Q ≃ G,
      (∀ x : P, p ^ s • (x : G) = 0) ∧
      Nat.card Q = P.index ∧ Nat.card P * Nat.card Q = Nat.card G ∧
      (∀ z : P × Q, e z = (z.1 : G) + (z.2 : G)) ∧
      ∀ u : P, ∀ w : Q, M.bichar (u : G) (w : G) = 1 := by
  classical
  subst P
  let P := AddCommGroup.primaryComponent G p
  let f : G →+ G := nsmulAddMonoidHom (p ^ s)
  let Q : AddSubgroup G := f.range
  have hPkill (x : P) : p ^ s • (x : G) = 0 := by
    have h := (card_nsmul_eq_zero : Fintype.card P • x = 0)
    have hh := congrArg Subtype.val h
    change Fintype.card P • (x : G) = 0 at hh
    rwa [← Nat.card_eq_fintype_card, hPcard] at hh
  have hker : f.ker = P := by
    ext x
    constructor
    · intro hx
      apply AddCommGroup.mem_primaryComponent.mpr
      exact ⟨s, hx⟩
    · intro hx
      exact hPkill ⟨x, hx⟩
  have hQcard : Nat.card Q = P.index := by
    rw [← AddSubgroup.index_ker f, hker]
  have hcop : (Nat.card P).Coprime (Nat.card Q) := by
    rw [hPcard, hQcard]
    exact (primaryComponent_index_coprime (A := G) (p := p)).pow_left s
  have hprod : Nat.card P * Nat.card Q = Nat.card G := by
    rw [hQcard]
    exact P.card_mul_index
  have hdisj : Disjoint P Q := AddSubgroup.disjoint_of_coprime_natCard hcop
  let e : P × Q ≃ G := Equiv.ofBijective
    (fun z : P × Q => (z.1 : G) + (z.2 : G))
    ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨AddSubgroup.add_injective_of_disjoint hdisj,
        (Nat.card_prod P Q).trans hprod⟩)
  have he (z : P × Q) : e z = (z.1 : G) + (z.2 : G) := rfl
  have horth (u : P) (w : Q) : M.bichar (u : G) (w : G) = 1 :=
    M.bichar_primary_orthogonal hPcard hPkill hcop u w
  exact ⟨Q, e, hPkill, hQcard, hprod, he, horth⟩
omit [DecidableEq G] in
theorem valuation_gaussSum {p : ℕ} [Fact p.Prime] (hvp : v (p : L) < 1) :
    v M.gaussSum = 1 := by
  classical
  let P := AddCommGroup.primaryComponent G p
  obtain ⟨s, hPcard⟩ := primary_card_pow (G := G) (p := p)
  obtain ⟨Q, e, hPkill, hQcard, hprod, he, horth⟩ :=
    M.primary_orthogonal_split P rfl hPcard
  exact M.valuation_gaussSum_of_split v hvp Q hPcard hPkill hQcard hprod e he horth
end MetricGroup
namespace FiniteQuantumDilog
variable {M : MetricGroup G L} (E : FiniteQuantumDilog M) (v : Valuation L ℝ≥0)
theorem valuation_multiplier {p : ℕ} [Fact p.Prime] (hvp : v (p : L) < 1) :
    v E.multiplier = 1 := by
  apply (pow_eq_one_iff_of_nonneg (show 0 ≤ v E.multiplier from bot_le)
    (by decide : 3 ≠ 0)).mp
  calc
    (v E.multiplier) ^ 3 = v (E.multiplier ^ 3) := (map_pow v _ _).symm
    _ = v M.gaussSum := by rw [E.multiplier_pow_three]
    _ = 1 := M.valuation_gaussSum v hvp
private theorem multiplier_ne_zero : E.multiplier ≠ 0 := by
  intro h
  have hf (x : G) : M.fourier E x = 0 := by
    rw [E.fourier_eq x, h]
    ring
  have hff := M.fourier_fourier E (0 : G)
  simp only [neg_zero] at hff
  have hz : M.fourier (M.fourier E) 0 = 0 := by
    change M.sqrtCard⁻¹ * ∑ x, M.fourier E x * M.bichar x (-0) = 0
    simp [hf]
  exact E.ne_zero 0 (hff.symm.trans hz)
theorem fourier_inv (y : G) :
    M.fourier (fun x => (E x)⁻¹) y = E.multiplier⁻¹ * E y - 1 := by
  have hlam := E.multiplier_ne_zero
  have hpair (x : G) : M.gaussian x * E (-x) =
      E.multiplier⁻¹ * M.fourier E (-x) := by
    rw [E.fourier_eq, M.gaussian_neg]
    field_simp [hlam]
  have hfirst : M.fourier (fun x => M.gaussian x * E (-x)) y =
      E.multiplier⁻¹ * E y := by
    calc
      _ = M.fourier (fun x => E.multiplier⁻¹ * M.fourier E (-x)) y := by
        congr 1
        funext x
        exact hpair x
      _ = E.multiplier⁻¹ * M.fourier (fun x => M.fourier E (-x)) y :=
        M.fourier_const_mul _ _ _
      _ = E.multiplier⁻¹ * M.fourier (M.fourier E) (-y) := by
        rw [M.fourier_comp_neg]
      _ = E.multiplier⁻¹ * E y := by rw [M.fourier_fourier, neg_neg]
  have hdelta : M.fourier (fun x => M.sqrtCard * (if x = 0 then (1 : L) else 0)) y =
      1 := by
    rw [M.fourier_const_mul]
    convert congrArg (M.sqrtCard * ·) (M.fourier_delta (0 : G) y) using 1 <;>
      simp [M.sqrtCard_ne_zero]
  calc
    _ = M.fourier (fun x => M.gaussian x * E (-x) -
        M.sqrtCard * (if x = 0 then (1 : L) else 0)) y := by
          congr 1
          funext x
          exact E.inv_eq x
    _ = _ := by rw [M.fourier_sub, hfirst, hdelta]
theorem isFourierIntegral {p : ℕ} [Fact p.Prime] (hvp : v (p : L) < 1)
    (hint : ∀ x, v (E x) ≤ 1) : M.IsFourierIntegral v E := by
  refine ⟨hint, ?_⟩
  intro y
  rw [E.fourier_eq y, map_mul, map_mul, E.valuation_multiplier v hvp,
    M.valuation_gaussian v y, one_mul, one_mul]
  exact hint y
theorem isFourierIntegral_inv {p : ℕ} [Fact p.Prime] (hvp : v (p : L) < 1)
    (hunit : ∀ x, v (E x) = 1) : M.IsFourierIntegral v fun x => (E x)⁻¹ := by
  constructor
  · intro x
    rw [map_inv₀, hunit x, inv_one]
  · intro y
    rw [E.fourier_inv y]
    apply v.map_sub_le
    · rw [map_mul, map_inv₀, E.valuation_multiplier v hvp, inv_one,
        one_mul, hunit y]
    · simp
end FiniteQuantumDilog
end SIC
end

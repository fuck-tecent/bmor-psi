import Mathlib

open Finset
open scoped Classical

namespace TwinSwitch.Disp

def dyadIndices (D : ℕ) : Finset ℕ :=
  range (Nat.log 2 D + 1)

def dyadWindow (j : ℕ) : Finset ℕ :=
  Icc (2^j) (2*2^j)

def dyadCut (D j n : ℕ) : Prop :=
  n ≤ D ∧ n < 2*2^j ∧ Odd n

noncomputable def dyadWeight {A : Type*} [Zero A] (D j : ℕ) (w : ℕ → A) (n : ℕ) : A :=
  if dyadCut D j n then w n else 0

noncomputable def dyadPairWeight {A : Type*} [Zero A] (D₂ D₃ j k : ℕ)
    (w : ℕ → ℕ → A) (r s : ℕ) : A :=
  if dyadCut D₂ j r ∧ dyadCut D₃ k s then w r s else 0

lemma norm_dyadWeight_le {A : Type*} [SeminormedAddCommGroup A] (D j : ℕ)
    (w : ℕ → A) (n : ℕ) : ‖dyadWeight D j w n‖ ≤ ‖w n‖ := by
  by_cases h : dyadCut D j n <;> simp [dyadWeight, h]

lemma norm_dyadPairWeight_le {A : Type*} [SeminormedAddCommGroup A] (D₂ D₃ j k : ℕ)
    (w : ℕ → ℕ → A) (r s : ℕ) : ‖dyadPairWeight D₂ D₃ j k w r s‖ ≤ ‖w r s‖ := by
  by_cases h : dyadCut D₂ j r ∧ dyadCut D₃ k s <;> simp [dyadPairWeight, h]

lemma dyad_scale_le {D j : ℕ} (hj : j ∈ dyadIndices D) : 2^j ≤ max 1 D := by
  have hj' : j ≤ Nat.log 2 D := by
    simpa only [dyadIndices, mem_range, Nat.lt_succ_iff] using hj
  by_cases hD : D = 0
  · subst D
    simp only [Nat.log_zero_right, Nat.le_zero] at hj'
    simp [hj']
  · exact (Nat.pow_le_of_le_log hD hj').trans (le_max_right 1 D)

lemma dyad_scale_pos (j : ℕ) : 1 ≤ 2^j := Nat.pow_pos (by decide : 0 < 2)

private lemma dyad_index {D n : ℕ} (hn : n ≤ D) : Nat.log 2 n ∈ dyadIndices D := by
  have h := Nat.log_mono_right (b := 2) hn
  exact mem_range.mpr (Nat.lt_succ_of_le h)

private lemma log_mem_dyad {D n : ℕ} (hn : n ∈ (Icc 1 D).filter Odd) :
    n ∈ (dyadWindow (Nat.log 2 n)).filter (dyadCut D (Nat.log 2 n)) := by
  obtain ⟨⟨hn0, hnD⟩, hnodd⟩ := mem_filter.mp hn |>.imp_left mem_Icc.mp
  have hlo := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn0)
  have hhi : n < 2*2^(Nat.log 2 n) := by
    simpa only [Nat.pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hhi.le⟩, hnD, hhi, hnodd⟩

private lemma mem_dyad_log {D j n : ℕ}
    (hn : n ∈ (dyadWindow j).filter (dyadCut D j)) :
    n ∈ (Icc 1 D).filter Odd ∧ Nat.log 2 n = j := by
  obtain ⟨hn, hnD, hnhi, hnodd⟩ := mem_filter.mp hn
  have hnlo := (mem_Icc.mp hn).1
  have hn0 : 0 < n := (dyad_scale_pos j).trans hnlo
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hn0, hnD⟩, hnodd⟩, ?_⟩
  exact Nat.log_eq_of_pow_le_of_lt_pow hnlo
    (by simpa only [Nat.pow_succ, Nat.mul_comm] using hnhi)

theorem sum_dyad {A : Type*} [AddCommMonoid A] (D : ℕ) (f : ℕ → A) :
    ∑ n ∈ (Icc 1 D).filter Odd, f n =
      ∑ j ∈ dyadIndices D, ∑ n ∈ dyadWindow j, dyadWeight D j f n := by
  simp only [dyadWeight, ← sum_filter]
  rw [sum_sigma' (dyadIndices D) (fun j => (dyadWindow j).filter (dyadCut D j))
    (fun _ n => f n)]
  refine sum_bij (fun n _ => (⟨Nat.log 2 n, n⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro n hn
    exact mem_sigma.mpr ⟨dyad_index (mem_Icc.mp (mem_filter.mp hn).1).2, log_mem_dyad hn⟩
  · intro n _ m _ h
    exact congrArg (fun a : Σ _ : ℕ, ℕ => a.2) h
  · rintro ⟨j, n⟩ hn
    obtain ⟨hn', hlog⟩ := mem_dyad_log (mem_sigma.mp hn).2
    exact ⟨n, hn', by rw [hlog]⟩
  · intros
    rfl

private theorem sum_dyad_weighted {A : Type*} [Semiring A] (D : ℕ) (w f : ℕ → A) :
    ∑ n ∈ (Icc 1 D).filter Odd, w n * f n =
      ∑ j ∈ dyadIndices D, ∑ n ∈ dyadWindow j, dyadWeight D j w n * f n := by
  rw [sum_dyad]
  simp only [dyadWeight, ite_mul, zero_mul]

/-- Independent weights absorb the three endpoint and parity cutoffs. -/
theorem sum_dyad_three {A : Type*} [Semiring A]
    (D₁ D₂ D₃ : ℕ) (a b c : ℕ → A) (f : ℕ → ℕ → ℕ → A) :
    (∑ q ∈ (Icc 1 D₁).filter Odd, ∑ r ∈ (Icc 1 D₂).filter Odd,
        ∑ s ∈ (Icc 1 D₃).filter Odd, a q * b r * c s * f q r s) =
      ∑ i ∈ dyadIndices D₁, ∑ j ∈ dyadIndices D₂, ∑ k ∈ dyadIndices D₃,
        ∑ q ∈ dyadWindow i, ∑ r ∈ dyadWindow j, ∑ s ∈ dyadWindow k,
          dyadWeight D₁ i a q * dyadWeight D₂ j b r * dyadWeight D₃ k c s * f q r s := by
  calc
    _ = ∑ q ∈ (Icc 1 D₁).filter Odd, a q * (∑ r ∈ (Icc 1 D₂).filter Odd,
        b r * (∑ s ∈ (Icc 1 D₃).filter Odd, c s * f q r s)) := by simp only [mul_sum, mul_assoc]
    _ = ∑ q ∈ (Icc 1 D₁).filter Odd, a q * (∑ r ∈ (Icc 1 D₂).filter Odd,
        b r * (∑ k ∈ dyadIndices D₃, ∑ s ∈ dyadWindow k, dyadWeight D₃ k c s * f q r s)) := by
      simp_rw [sum_dyad_weighted D₃ c]
    _ = ∑ q ∈ (Icc 1 D₁).filter Odd, a q * (∑ j ∈ dyadIndices D₂, ∑ r ∈ dyadWindow j,
        dyadWeight D₂ j b r * (∑ k ∈ dyadIndices D₃, ∑ s ∈ dyadWindow k,
          dyadWeight D₃ k c s * f q r s)) := by
      simp_rw [sum_dyad_weighted D₂ b]
    _ = ∑ i ∈ dyadIndices D₁, ∑ q ∈ dyadWindow i, dyadWeight D₁ i a q *
        (∑ j ∈ dyadIndices D₂, ∑ r ∈ dyadWindow j, dyadWeight D₂ j b r *
          (∑ k ∈ dyadIndices D₃, ∑ s ∈ dyadWindow k, dyadWeight D₃ k c s * f q r s)) :=
      sum_dyad_weighted D₁ a _
    _ = _ := by
      simp only [mul_sum, mul_assoc]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      calc
        _ = ∑ q ∈ dyadWindow i, ∑ k ∈ dyadIndices D₃, ∑ r ∈ dyadWindow j,
            ∑ s ∈ dyadWindow k, dyadWeight D₁ i a q *
              (dyadWeight D₂ j b r * (dyadWeight D₃ k c s * f q r s)) :=
          sum_congr rfl fun q _ => sum_comm
        _ = _ := sum_comm

theorem norm_sum_dyad_three_le (D₁ D₂ D₃ : ℕ) (a b c : ℕ → ℂ)
    (f : ℕ → ℕ → ℕ → ℂ) (B : ℝ)
    (hB : ∀ i ∈ dyadIndices D₁, ∀ j ∈ dyadIndices D₂, ∀ k ∈ dyadIndices D₃,
      ‖∑ q ∈ dyadWindow i, ∑ r ∈ dyadWindow j, ∑ s ∈ dyadWindow k,
        dyadWeight D₁ i a q * dyadWeight D₂ j b r * dyadWeight D₃ k c s * f q r s‖ ≤ B) :
    ‖∑ q ∈ (Icc 1 D₁).filter Odd, ∑ r ∈ (Icc 1 D₂).filter Odd,
        ∑ s ∈ (Icc 1 D₃).filter Odd, a q * b r * c s * f q r s‖ ≤
      (dyadIndices D₁).card * (dyadIndices D₂).card * (dyadIndices D₃).card * B := by
  rw [sum_dyad_three]
  calc
    _ ≤ ∑ i ∈ dyadIndices D₁, ∑ j ∈ dyadIndices D₂, ∑ k ∈ dyadIndices D₃, B :=
      (norm_sum_le _ _).trans (sum_le_sum fun i hi =>
        (norm_sum_le _ _).trans (sum_le_sum fun j hj =>
          (norm_sum_le _ _).trans (sum_le_sum fun k hk => hB i hi j hj k hk)))
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- The last two columns can carry a single joint coefficient. -/
theorem sum_dyad_linked {A : Type*} [Semiring A]
    (D₁ D₂ D₃ : ℕ) (a : ℕ → A) (b : ℕ → ℕ → A) (f : ℕ → ℕ → ℕ → A) :
    (∑ q ∈ (Icc 1 D₁).filter Odd, ∑ r ∈ (Icc 1 D₂).filter Odd,
        ∑ s ∈ (Icc 1 D₃).filter Odd, a q * b r s * f q r s) =
      ∑ i ∈ dyadIndices D₁, ∑ j ∈ dyadIndices D₂, ∑ k ∈ dyadIndices D₃,
        ∑ q ∈ dyadWindow i, ∑ r ∈ dyadWindow j, ∑ s ∈ dyadWindow k,
          dyadWeight D₁ i a q * dyadPairWeight D₂ D₃ j k b r s * f q r s := by
  have hpt (i j k q r s : ℕ) :
      dyadWeight D₁ i a q * (dyadWeight D₂ j (fun _ => (1 : A)) r *
        (dyadWeight D₃ k (fun _ => (1 : A)) s * (b r s * f q r s))) =
      dyadWeight D₁ i a q * (dyadPairWeight D₂ D₃ j k b r s * f q r s) := by
    by_cases hr : dyadCut D₂ j r <;> by_cases hs : dyadCut D₃ k s <;>
      simp [dyadWeight, dyadPairWeight, hr, hs]
  simpa only [mul_one, hpt, mul_assoc] using
    sum_dyad_three D₁ D₂ D₃ a (fun _ => (1 : A)) (fun _ => (1 : A))
      (fun q r s => b r s * f q r s)

theorem norm_sum_dyad_linked_le (D₁ D₂ D₃ : ℕ) (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ)
    (f : ℕ → ℕ → ℕ → ℂ) (B : ℝ)
    (hB : ∀ i ∈ dyadIndices D₁, ∀ j ∈ dyadIndices D₂, ∀ k ∈ dyadIndices D₃,
      ‖∑ q ∈ dyadWindow i, ∑ r ∈ dyadWindow j, ∑ s ∈ dyadWindow k,
        dyadWeight D₁ i a q * dyadPairWeight D₂ D₃ j k b r s * f q r s‖ ≤ B) :
    ‖∑ q ∈ (Icc 1 D₁).filter Odd, ∑ r ∈ (Icc 1 D₂).filter Odd,
        ∑ s ∈ (Icc 1 D₃).filter Odd, a q * b r s * f q r s‖ ≤
      (dyadIndices D₁).card * (dyadIndices D₂).card * (dyadIndices D₃).card * B := by
  rw [sum_dyad_linked]
  calc
    _ ≤ ∑ i ∈ dyadIndices D₁, ∑ j ∈ dyadIndices D₂, ∑ k ∈ dyadIndices D₃, B :=
      (norm_sum_le _ _).trans (sum_le_sum fun i hi =>
        (norm_sum_le _ _).trans (sum_le_sum fun j hj =>
          (norm_sum_le _ _).trans (sum_le_sum fun k hk => hB i hi j hj k hk)))
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

theorem dyadIndices_card_le {D : ℕ} {x : ℝ} (hx : 1 ≤ x) (hD : (D : ℝ) ≤ x) :
    ((dyadIndices D).card : ℝ) ≤ 1 + Real.log x / Real.log 2 := by
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simp only [dyadIndices, card_range, Nat.cast_add, Nat.cast_one]
  by_cases hD0 : D = 0
  · subst D
    simp only [Nat.log_zero_right, Nat.cast_zero, zero_add]
    exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg hx) hlog2.le)
  · have hDpos : 0 < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD0
    have hb : (Nat.log 2 D : ℝ) ≤ Real.log x / Real.log 2 :=
      (Real.natLog_le_logb D 2).trans
        (div_le_div_of_nonneg_right (Real.log_le_log hDpos hD) hlog2.le)
    linarith only [hb]

theorem dyadIndices_card_le_log {D : ℕ} {x : ℝ} (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x)
    (hD : (D : ℝ) ≤ 2*x) :
    ((dyadIndices D).card : ℝ) ≤ (2 + (Real.log 2)⁻¹) * Real.log x := by
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hx0 := zero_lt_one.trans_le hx
  have h := dyadIndices_card_le (by linarith only [hx]) hD
  rw [Real.log_mul (by norm_num) hx0.ne', add_div, div_self hlog2.ne'] at h
  calc
    _ ≤ 1 + (1 + Real.log x / Real.log 2) := h
    _ = 2 + (Real.log 2)⁻¹ * Real.log x := by ring
    _ ≤ _ := by linarith only [hlog]

end TwinSwitch.Disp

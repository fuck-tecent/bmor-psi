import Conjectures.Erdos.P838.SelectDeviation

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838.Random

theorem expect_nonneg {p : ℝ} {I : Finset ℕ} {F : Finset ℕ → ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hF : ∀ B ∈ I.powerset, 0 ≤ F B) :
    0 ≤ expect p I F :=
  sum_nonneg (fun B hB => mul_nonneg (bernoulli_nonneg hp hp' I B) (hF B hB))

theorem expect_mono {p : ℝ} {I : Finset ℕ} {F G : Finset ℕ → ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hFG : ∀ B ∈ I.powerset, F B ≤ G B) :
    expect p I F ≤ expect p I G :=
  sum_le_sum (fun B hB => mul_le_mul_of_nonneg_left (hFG B hB) (bernoulli_nonneg hp hp' I B))

theorem expect_indicator (p : ℝ) (I : Finset ℕ) (E : Finset ℕ → Prop) (c : ℝ) :
    expect p I (fun B => if E B then c else 0) = mass p I E * c := by
  unfold expect mass
  rw [sum_mul]
  rw [sum_filter]
  exact sum_congr rfl (fun B _ => by by_cases h : E B <;> simp [h])

theorem bernoulli_event_compl {p : ℝ} {I : Finset ℕ} (E : Finset ℕ → Prop) :
    mass p I (fun B => ¬ E B) = 1 - mass p I E := by
  apply eq_sub_of_add_eq'
  unfold mass
  rw [sum_filter_add_sum_filter_not]
  exact bernoulli_sum p I

theorem exists_selected_ge_mean {p : ℝ} {I : Finset ℕ} {F : Finset ℕ → ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ B ⊆ I, expect p I F ≤ F B := by
  obtain ⟨B, hB, hmax⟩ := I.powerset.exists_max_image F
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  exact ⟨B, mem_powerset.mp hB, (expect_mono hp hp' hmax).trans_eq (expect_const _ _ _)⟩

theorem expect_two_selected {α : Type*} {p : ℝ} {I : Finset ℕ}
    (J : Finset α) (r s : α → ℕ) (w : α → ℝ)
    (hr : ∀ i ∈ J, r i ∈ I) (hs : ∀ i ∈ J, s i ∈ I) (hne : ∀ i ∈ J, r i ≠ s i) :
    expect p I (fun B => ∑ i ∈ J, if r i ∈ B ∧ s i ∈ B then w i else 0) =
      p ^ 2 * ∑ i ∈ J, w i := by
  rw [expect_finset_sum, mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  calc
    _ = mass p I (fun B => r i ∈ B ∧ s i ∈ B) * w i := by
      refine Eq.trans ?_ (expect_indicator p I (fun B => r i ∈ B ∧ s i ∈ B) (w i))
      apply expect_congr
      intro B _
      by_cases h : r i ∈ B ∧ s i ∈ B <;> simp [h]
    _ = _ := by rw [mass_pair (hr i hi) (hs i hi) (hne i hi)]

theorem expect_one_selected {α : Type*} {p : ℝ} {I : Finset ℕ}
    (J : Finset α) (r : α → ℕ) (w : α → ℝ) (hr : ∀ i ∈ J, r i ∈ I) :
    expect p I (fun B => ∑ i ∈ J, if r i ∈ B then w i else 0) =
      p * ∑ i ∈ J, w i := by
  rw [expect_finset_sum, mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  calc
    _ = mass p I (fun B => r i ∈ B) * w i := by
      refine Eq.trans ?_ (expect_indicator p I (fun B => r i ∈ B) (w i))
      apply expect_congr
      intro B _
      by_cases h : r i ∈ B <;> simp [h]
    _ = _ := by rw [mass_mem (hr i hi)]

theorem exists_good_budget_of_mean {p : ℝ} {I : Finset ℕ} {F : Finset ℕ → ℝ}
    {good : Finset ℕ → Prop} {t : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 < t)
    (hme : t ≤ expect p I (fun B => if good B then F B else 0)) :
    ∃ B ⊆ I, good B ∧ t ≤ F B := by
  obtain ⟨B, hB, h⟩ := exists_selected_ge_mean (F := fun B => if good B then F B else 0) hp hp'
  have hh := hme.trans h
  have hg : good B := by
    by_contra hg
    rw [ite_eq_right hg] at hh
    exact ht.not_ge hh
  exact ⟨B, hB, hg, by simpa only [ite_eq_left hg] using hh⟩

theorem avg_trajectory_deviation_le {α : Type*} {p η L : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hη : 0 < η) (I : Finset ℕ) (T : ℕ) (H : Finset α)
    (μ : α → ℝ) (Z : α → ℕ → ℕ → ℝ)
    (hμ : ∀ a ∈ H, 0 ≤ μ a)
    (hmono : ∀ a ∈ H, ∀ r ∈ I, ∀ k l, k ≤ l → l ≤ T → Z a l r ≤ Z a k r)
    (hnonneg : ∀ a ∈ H, ∀ r ∈ I, ∀ k ≤ T, 0 ≤ Z a k r)
    (hL : ∀ a ∈ H, (∑ r ∈ I, Z a 0 r) ≤ L) :
    (∑ a ∈ H, μ a * mass p I (fun B =>
      ∃ k ≤ T, 2 * (p * η) < |selectedError p I (Z a k) B|)) ≤
      2 * (⌊L / η⌋₊ + 1 : ℝ) * (p * ∑ r ∈ I, ∑ a ∈ H, μ a * (Z a 0 r) ^ 2) / (p * η) ^ 2 := by
  calc
    _ ≤ ∑ a ∈ H, μ a * (2 * (⌊L / η⌋₊ + 1 : ℝ) *
        (p * ∑ r ∈ I, (Z a 0 r) ^ 2) / (p * η) ^ 2) :=
      sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left
        (trajectory_suffix_deviation_le hp hp' hη I T (Z a)
          (hmono a ha) (hnonneg a ha) (hL a ha)) (hμ a ha))
    _ = _ := by
      have hsum : ∑ a ∈ H, μ a * (2 * (⌊L / η⌋₊ + 1 : ℝ) *
          (p * ∑ r ∈ I, (Z a 0 r) ^ 2) / (p * η) ^ 2) =
          ∑ a ∈ H, 2 * (⌊L / η⌋₊ + 1 : ℝ) * p *
            (μ a * ∑ r ∈ I, (Z a 0 r) ^ 2) / (p * η) ^ 2 :=
        sum_congr rfl (fun _ _ => by ring)
      rw [hsum, ← sum_div, ← mul_sum]
      have hswap : (∑ a ∈ H, μ a * ∑ r ∈ I, (Z a 0 r) ^ 2) =
          ∑ r ∈ I, ∑ a ∈ H, μ a * (Z a 0 r) ^ 2 := by
        simp_rw [mul_sum]
        exact sum_comm
      rw [hswap]
      ring

theorem second_moment_of_exp {α : Type*} (H : Finset α) (μ z : α → ℝ)
    (hμ : ∀ a ∈ H, 0 ≤ μ a) (hz : ∀ a ∈ H, 0 ≤ z a) :
    (∑ a ∈ H, μ a * (z a) ^ 2) ≤ 2 * ∑ a ∈ H, μ a * Real.exp (z a) := by
  rw [mul_sum]
  exact sum_le_sum (fun a ha => by
    have h := Real.quadratic_le_exp_of_nonneg (hz a ha)
    have he : (z a) ^ 2 ≤ 2 * Real.exp (z a) := by linarith [hz a ha]
    calc
      _ ≤ μ a * (2 * Real.exp (z a)) := mul_le_mul_of_nonneg_left he (hμ a ha)
      _ = _ := by ring)

end Erdos838.Random

import Mathlib

noncomputable section
open Finset
namespace KcNpcShift

variable {ι : Type*} {S : Finset ι} {f g : ι → ℝ} {A B a b : ℝ}

/-- Every nonempty subset contains a point below its cardinality threshold. -/
def GridWeak (S : Finset ι) (f : ι → ℝ) (A a : ℝ) : Prop :=
  ∀ E : Finset ι, E ⊆ S → E.Nonempty → ∃ i ∈ E, f i * (E.card : ℝ) ^ a ≤ A

theorem gridWeak_of_level (hf : ∀ i ∈ S, 0 ≤ f i) (hA : 0 ≤ A)
    (level : ∀ E : Finset ι, E ⊆ S → E.Nonempty → ∀ t : ℝ, 0 < t →
      (∀ i ∈ E, t ≤ f i) → t * (E.card : ℝ) ^ a ≤ A) : GridWeak S f A a := by
  intro E hES hE
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image E f hE
  refine ⟨i, hi, ?_⟩
  rcases (hf i (hES hi)).eq_or_lt with he | hp
  · simpa only [← he, zero_mul] using hA
  · exact level E hES hE (f i) hp hmin

private theorem grid_lift_card {x : ℝ} {m n : ℕ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hm : m ≤ 2 * n) (h : x * (n : ℝ) ^ a ≤ A) :
    x * (m : ℝ) ^ a ≤ A * (2 : ℝ) ^ a := by
  have hmn : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm
  calc
    _ ≤ x * (2 * (n : ℝ)) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmn ha) hx
    _ = x * (n : ℝ) ^ a * (2 : ℝ) ^ a := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg n)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

theorem GridWeak.mul (hf : GridWeak S f A a) (hg : GridWeak S g B b)
    (fnn : ∀ i ∈ S, 0 ≤ f i) (gnn : ∀ i ∈ S, 0 ≤ g i)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    GridWeak S (fun i => f i * g i) ((A * (2 : ℝ) ^ a) * (B * (2 : ℝ) ^ b)) (a+b) := by
  classical
  intro E hES hE
  let U := E.filter (fun i => f i * (E.card : ℝ) ^ a ≤ A * (2 : ℝ) ^ a)
  have hUE : U ⊆ E := Finset.filter_subset _ _
  have hpos := Finset.card_pos.mpr hE
  have hhalf : E.card ≤ 2 * U.card := by
    by_contra hsmall
    have hc : (E \ U).card = E.card - U.card := Finset.card_sdiff_of_subset hUE
    have hne : (E \ U).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hi, hi'⟩ := hf (E \ U) (fun _ h => hES (Finset.mem_sdiff.mp h).1) hne
    obtain ⟨hiE, hiU⟩ := Finset.mem_sdiff.mp hi
    exact hiU (Finset.mem_filter.mpr ⟨hiE,
      grid_lift_card (fnn i (hES hiE)) ha (by omega) hi'⟩)
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi, hi'⟩ := hg U (fun _ h => hES (hUE h)) hUne
  have hiE := hUE hi
  have hg' := grid_lift_card (gnn i (hES hiE)) hb hhalf hi'
  have hf' := (Finset.mem_filter.mp hi).2
  have hp : 0 < (E.card : ℝ) := by exact_mod_cast hpos
  refine ⟨i, hiE, ?_⟩
  change f i * g i * (E.card : ℝ) ^ (a+b) ≤ _
  rw [Real.rpow_add hp]
  calc
    _ = (f i * (E.card : ℝ) ^ a) * (g i * (E.card : ℝ) ^ b) := by ring
    _ ≤ _ := mul_le_mul hf' hg' (mul_nonneg (gnn i (hES hiE)) (by positivity))
      (mul_nonneg hA (by positivity))

theorem GridWeak.cap (hf : GridWeak S f A a) (fnn : ∀ i ∈ S, 0 ≤ f i)
    (cap : ∀ i ∈ S, f i ≤ B) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    GridWeak S f (B ^ w * A ^ (1-w)) (a * (1-w)) := by
  intro E hES hE
  obtain ⟨i, hi, hi'⟩ := hf E hES hE
  have hfi := fnn i (hES hi)
  have hB := hfi.trans (cap i (hES hi))
  have hA := (mul_nonneg hfi (show 0 ≤ (E.card : ℝ) ^ a by positivity)).trans hi'
  refine ⟨i, hi, ?_⟩
  rcases hfi.eq_or_lt with he | hp
  · rw [← he, zero_mul]
    positivity
  have hsplit : (f i) ^ w * (f i) ^ (1-w) = f i := by
    rw [← Real.rpow_add hp, show w + (1-w) = 1 by ring, Real.rpow_one]
  calc
    _ = (f i) ^ w * (f i * (E.card : ℝ) ^ a) ^ (1-w) := by
      rw [Real.mul_rpow hp.le (by positivity), ← mul_assoc, hsplit,
        Real.rpow_mul (Nat.cast_nonneg E.card)]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hp.le (cap i (hES hi)) hw)
      (Real.rpow_le_rpow (by positivity) hi' (sub_nonneg.mpr hw')) (by positivity)
      (by positivity)

/-- Peel off one witness at each size. The term at zero in the range is harmless. -/
theorem GridWeak.sum_le (hf : GridWeak S f A a) (hA : 0 ≤ A) (ha : 1 < a) :
    ∑ i ∈ S, f i ≤ A * ∑' n : ℕ, 1 / (n : ℝ) ^ a := by
  classical
  have bound (E : Finset ι) (hES : E ⊆ S) :
      ∑ i ∈ E, f i ≤ A * ∑ n ∈ Finset.range (E.card + 1), 1 / (n : ℝ) ^ a := by
    induction E using Finset.strongInductionOn with
    | _ E ih =>
      by_cases he : E = ∅
      · subst E
        rw [Finset.sum_empty]
        exact mul_nonneg hA (Finset.sum_nonneg fun _ _ => by positivity)
      have hne := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨i, hi, hi'⟩ := hf E hES hne
      have hp : 0 < (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
      have hi'' : f i ≤ A * (1 / (E.card : ℝ) ^ a) := by
        rw [← mul_div_assoc, mul_one]
        exact (le_div_iff₀ (by positivity)).mpr hi'
      have hrec := ih (E.erase i) (Finset.erase_ssubset hi)
        (fun _ h => hES (Finset.mem_of_mem_erase h))
      rw [Finset.card_erase_add_one hi] at hrec
      rw [← Finset.sum_erase_add E f hi, Finset.sum_range_succ, mul_add]
      exact add_le_add hrec hi''
  exact (bound S (fun _ h => h)).trans (mul_le_mul_of_nonneg_left
    ((Real.summable_one_div_nat_rpow.mpr ha).sum_le_tsum _ (fun _ _ => by positivity)) hA)

end KcNpcShift
end

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Finset
namespace OrderProbe
noncomputable section

def χ (S T : Finset ℕ) : ℝ := (-1:ℝ)^(S ∩ T).card

lemma signs (S T : Finset ℕ) : |χ S T| = 1 := by simp [χ,abs_pow]

lemma flip {i : ℕ} {S T : Finset ℕ} (hi : i ∉ S) (h : i ∈ T) :
    χ (insert i S) T = -χ S T := by
  unfold χ
  rw [inter_comm,inter_insert_of_mem h,card_insert_of_notMem (by simp [hi]),
    inter_comm T S,pow_succ,mul_neg_one]

lemma cancel (M D A : Finset ℕ) (hD : D ⊆ M) (hn : ¬ D ⊆ A) :
    (∑ S ∈ M.powerset, if A ⊆ S then χ S D else 0) = 0 := by
  obtain ⟨i,hi,ha⟩ := not_subset.mp hn
  have hu : insert i (M.erase i) = M := insert_erase (hD hi)
  rw [← hu,sum_powerset_insert (notMem_erase _ _),← sum_add_distrib]
  apply sum_eq_zero
  intro S hS
  have hiS : i ∉ S := fun h => notMem_erase i M (mem_powerset.mp hS h)
  have e : A ⊆ insert i S ↔ A ⊆ S := by grind
  by_cases h : A ⊆ S <;> simp [e,flip hiS hi,h]

lemma orth (M D : Finset ℕ) (hD : D ⊆ M) (hn : D ≠ ∅) :
    ∑ S ∈ M.powerset, χ S D = 0 := by
  simpa using cancel M D ∅ hD (by simpa)

lemma diagonal (M : Finset ℕ) (p : Finset ℕ → ℝ) :
    (∑ T ∈ M.powerset, ∑ S ∈ M.powerset, p S * χ S T) = (2:ℝ)^M.card * p ∅ := by
  rw [sum_comm, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [χ,card_powerset,mul_comm]
  · intro S hS hn
    have he : ∑ T ∈ M.powerset, χ S T = 0 := by
      simpa only [χ,inter_comm S] using orth M S (mem_powerset.mp hS) hn
    rw [← mul_sum,he,mul_zero]

def delta (A B : Finset ℕ) := (A \ B) ∪ (B \ A)

lemma size (A B : Finset ℕ) : (delta A B).card = (A \ B).card + (B \ A).card :=
  card_union_of_disjoint (by rw [disjoint_left]; grind)

lemma delta_sub {A B M : Finset ℕ} (a : A ⊆ M) (b : B ⊆ M) : delta A B ⊆ M := by
  unfold delta
  grind

lemma times (S A B : Finset ℕ) : χ S A * χ S B = χ S (delta A B) := by
  have h : S ∩ delta A B = delta (S ∩ A) (S ∩ B) := by unfold delta; grind
  have h' : (S ∩ A).card + (S ∩ B).card =
      (S ∩ delta A B).card + 2*((S ∩ A) ∩ (S ∩ B)).card := by
    rw [h,size,card_sdiff,card_sdiff,inter_comm (S ∩ B) (S ∩ A)]
    have := card_le_card (show (S ∩ A) ∩ (S ∩ B) ⊆ S ∩ A from inter_subset_left)
    have := card_le_card (show (S ∩ A) ∩ (S ∩ B) ⊆ S ∩ B from inter_subset_right)
    omega
  unfold χ
  rw [← pow_add,h',pow_add,pow_mul]
  norm_num

def val (M : Finset ℕ) (p : Finset ℕ → ℝ) (A B : Finset ℕ) :=
  ∑ S ∈ M.powerset, if A ⊆ S then p S * χ S B else 0

lemma extract (M B T : Finset ℕ) (p : Finset ℕ → ℝ) :
    (∑ S ∈ M.powerset, p S * χ S T) =
      ∑ A ∈ (delta T B).powerset, (-2:ℝ)^A.card * val M p A B := by
  simp only [val,mul_sum]
  rw [sum_comm (s := (delta T B).powerset)]
  refine sum_congr rfl fun S _ => ?_
  have e : ((delta T B).powerset.filter fun A => A ⊆ S) = (S ∩ delta T B).powerset := by
    ext
    simp only [mem_filter,mem_powerset,subset_inter_iff,and_comm]
  have a : (∑ A ∈ (S ∩ delta T B).powerset, (-2:ℝ)^A.card) = χ S (delta T B) := by
    simpa [χ,show (1:ℝ) + -2 = -1 by norm_num] using
      (prod_one_add (f := fun _ => (-2:ℝ)) (S ∩ delta T B)).symm
  simp only [mul_ite,mul_zero,← sum_filter,e,← sum_mul,a,← times]
  have h : χ S B * χ S B = 1 := by rw [times]; simp [χ,delta]
  linear_combination -p S * χ S T * h

def law (M : Finset ℕ) (p : Finset ℕ → ℝ) :=
  (∀ S ∈ M.powerset, 0 ≤ p S) ∧ ∑ S ∈ M.powerset, p S = 1

lemma recover {M : Finset ℕ} {p q : Finset ℕ → ℝ}
    (h : ∀ T ∈ M.powerset, ∃ B, B ⊆ M ∧
      ∀ A ∈ (delta T B).powerset, val M p A B = val M q A B) : p ∅ = q ∅ := by
  apply mul_left_cancel₀ (show (2:ℝ)^M.card ≠ 0 by positivity)
  rw [← diagonal,← diagonal]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨B,_,he⟩ := h T hT
  rw [extract M B,extract M B T q]
  exact sum_congr rfl fun A hA => congrArg (_ * ·) (he A hA)

lemma witness {M T : Finset ℕ} (ht : T ⊆ M) (hne : T ≠ ∅) :
    ∃ p q, law M p ∧ law M q ∧ p ∅ ≠ q ∅ ∧
      ∀ A B, B ⊆ M → ¬delta T B ⊆ A → val M p A B = val M q A B := by
  let z := (2:ℝ)^M.card
  have hz : 0 < z := by unfold z; positivity
  let q := fun _ : Finset ℕ => 1/z
  let p := fun S => q S + χ S T / z
  have hq : law M q := by
    refine ⟨fun S _ => by unfold q; positivity,?_⟩
    simp [q,card_powerset,z]
  refine ⟨p,q,⟨?_,?_⟩,hq,?_,?_⟩
  · intro S _
    unfold p q
    rw [← add_div]
    exact div_nonneg (by linarith [(abs_le.mp (signs S T).le).1]) hz.le
  · unfold p
    simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul,orth M T ht hne,hq.2,zero_mul,add_zero]
  · simp [p,χ,hz.ne']
  · intro A B hb hn
    have hh := cancel M (delta T B) A (delta_sub ht hb) hn
    unfold val
    calc
      _ = (∑ S ∈ M.powerset, if A ⊆ S then q S * χ S B else 0) +
          (∑ S ∈ M.powerset, if A ⊆ S then χ S (delta T B) else 0) / z := by
        rw [div_eq_mul_inv,sum_mul,← sum_add_distrib]
        refine sum_congr rfl fun S _ => ?_
        by_cases ha : A ⊆ S <;> simp only [ha,ite_true,ite_false,p,← times] <;> ring
      _ = _ := by rw [hh,zero_div,add_zero]


lemma plain (M A : Finset ℕ) (p : Finset ℕ → ℝ) :
    val M p A ∅ = ∑ S ∈ M.powerset, if A ⊆ S then p S*1 else 0 := by
  simp [val,χ]

lemma twisted (M A : Finset ℕ) (p : Finset ℕ → ℝ) :
    val M p A M = ∑ S ∈ M.powerset, if A ⊆ S then p S*(-1:ℝ)^S.card else 0 := by
  refine sum_congr rfl fun S hS => ?_
  simp only [χ,inter_eq_left.mpr (mem_powerset.mp hS)]

lemma full_size {M T : Finset ℕ} (ht : T ⊆ M) :
    (delta T M).card = M.card - T.card := by
  rw [size,sdiff_eq_empty_iff_subset.mpr ht,card_empty,zero_add,card_sdiff_of_subset ht]

end
end OrderProbe
open OrderProbe

theorem Conjectures.TriangleLogSaving.Mbp02 : (
open scoped Classical in
∀ m s t : ℕ,
let U := (Finset.range m).powerset
let prob := fun p : Finset ℕ → ℝ => (∀ S ∈ U, 0 ≤ p S) ∧ ∑ S ∈ U, p S = 1
let readout := fun (p : Finset ℕ → ℝ) (A : Finset ℕ) (f : ℕ → ℝ) =>
 ∑ S ∈ U, if A ⊆ S then p S*f S.card else 0
(∀ p q, prob p → prob q →
 (∀ A ∈ U, A.card ≤ s → readout p A (fun _ => 1) = readout q A (fun _ => 1)) →
 (∀ A ∈ U, A.card ≤ t → readout p A (fun x => (-1:ℝ)^x) = readout q A (fun x => (-1:ℝ)^x)) →
 p ∅ = q ∅) ↔ m ≤ s+t+1) := by
  intro m s t U prob readout
  constructor
  · intro h
    by_contra! hgt
    have ht : range (s+1) ⊆ range m := range_mono (by omega)
    obtain ⟨p,q,hp,hq,hn,he⟩ := witness ht (by simp)
    apply hn
    apply h p q hp hq
    · intro A _ ha
      have heq := he A ∅ (empty_subset _) (by
        intro hu
        have hs := card_le_card hu
        simp [delta] at hs
        omega)
      rw [plain,plain] at heq
      exact heq
    · intro A _ ha
      have heq := he A (range m) (Subset.rfl) (by
        intro hu
        have hs := card_le_card hu
        rw [full_size ht,card_range,card_range] at hs
        omega)
      rw [twisted,twisted] at heq
      exact heq
  · intro h p q _ _ ho hp
    apply recover (M := range m)
    intro T hT
    have ht := mem_powerset.mp hT
    by_cases hs : T.card ≤ s
    · refine ⟨∅,empty_subset _,?_⟩
      intro A ha
      have hu : A ⊆ T := by simpa [delta] using mem_powerset.mp ha
      rw [plain,plain]
      exact ho A (mem_powerset.mpr (hu.trans ht)) ((card_le_card hu).trans hs)
    · refine ⟨range m,Subset.rfl,?_⟩
      intro A ha
      have hu := mem_powerset.mp ha
      have hc := card_le_card hu
      rw [full_size ht,card_range] at hc
      rw [twisted,twisted]
      exact hp A (mem_powerset.mpr (hu.trans (delta_sub ht Subset.rfl))) (by omega)

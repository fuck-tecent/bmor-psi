import Mathlib

open Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace StepWindowExactEndpoints

def primeIco (a b : ℝ) : Finset ℕ :=
  (Finset.range (⌊b⌋₊+1)).filter (fun n => n.Prime ∧ a ≤ (n : ℝ) ∧ (n : ℝ) < b)

def primeIoc (a b : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime

theorem left_mem {a b : ℝ} (hb : 0 ≤ b) {n : ℕ} :
    n ∈ primeIco a b ↔ n.Prime ∧ a ≤ (n : ℝ) ∧ (n : ℝ) < b := by
  simp only [primeIco, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨And.right, fun h => ⟨(Nat.le_floor_iff hb).mpr h.2.2.le,h⟩⟩

theorem right_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} :
    n ∈ primeIoc a b ↔ n.Prime ∧ a < (n : ℝ) ∧ (n : ℝ) ≤ b := by
  simp [primeIoc, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff hb,
    and_comm, and_assoc, and_left_comm]

private theorem norm_sdiff_le_one (P Q : Finset ℕ) (f : ℕ → ℂ) (a : ℝ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (ha : ∀ n ∈ P \ Q, (n : ℝ) = a) :
    ‖∑ n ∈ P \ Q, f n‖ ≤ 1 := by
  have hc : (P \ Q).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    exact_mod_cast (ha x hx).trans (ha y hy).symm
  calc
    _ ≤ ∑ n ∈ P \ Q, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ P \ Q, (1 : ℝ) := Finset.sum_le_sum fun n _ => hf n
    _ = ((P \ Q).card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hc

theorem norm_prime_endpoints (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖(∑ n ∈ primeIco a b, f n)-(∑ n ∈ primeIoc a b, f n)‖ ≤ 2 := by
  let P := primeIco a b
  let Q := primeIoc a b
  have hb := ha.trans hab
  have hA (n : ℕ) (hn : n ∈ P \ Q) : (n : ℝ) = a := by
    obtain ⟨hp,hq⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hn',hla,hlb⟩ := (left_mem hb).mp hp
    exact le_antisymm (le_of_not_gt fun h => hq ((right_mem ha hb).mpr ⟨hn',h,hlb.le⟩)) hla
  have hB (n : ℕ) (hn : n ∈ Q \ P) : (n : ℝ) = b := by
    obtain ⟨hq,hp⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hn',hla,hlb⟩ := (right_mem ha hb).mp hq
    exact le_antisymm hlb (le_of_not_gt fun h => hp ((left_mem hb).mpr ⟨hn',hla.le,h⟩))
  have hPcomm : P \ (P ∩ Q) = P \ Q := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hQcomm : Q \ (P ∩ Q) = Q \ P := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hP := Finset.sum_sdiff (Finset.inter_subset_left : P ∩ Q ⊆ P) (f := f)
  have hQ := Finset.sum_sdiff (Finset.inter_subset_right : P ∩ Q ⊆ Q) (f := f)
  rw [hPcomm] at hP
  rw [hQcomm] at hQ
  change ‖(∑ n ∈ P, f n)-(∑ n ∈ Q, f n)‖ ≤ _
  rw [← hP, ← hQ]
  rw [show ((∑ n ∈ P \ Q, f n)+(∑ n ∈ P ∩ Q, f n)) -
        ((∑ n ∈ Q \ P, f n)+(∑ n ∈ P ∩ Q, f n)) =
      (∑ n ∈ P \ Q, f n)-(∑ n ∈ Q \ P, f n) by abel]
  have hpa := norm_sdiff_le_one P Q f a hf hA
  have hqb := norm_sdiff_le_one Q P f b hf hB
  exact (norm_sub_le _ _).trans (by linarith only [hpa,hqb])

theorem count_prime_factorizations (k n : ℕ) (T : Finset (Fin k → ℕ))
    (h : ∀ p ∈ T, (∀ i, (p i).Prime) ∧ (∏ i, p i) = n) : T.card ≤ k.factorial := by
  classical
  rcases T.eq_empty_or_nonempty with ht | ⟨p,hp⟩
  · simp [ht]
  have perm (u : Fin k → ℕ) (hu : u ∈ T) : (List.ofFn u).Perm n.primeFactorsList :=
    Nat.primeFactorsList_unique (by simpa only [List.prod_ofFn] using (h u hu).2)
      (List.forall_mem_ofFn_iff.mpr (h u hu).1)
  have len : n.primeFactorsList.length = k := by simpa using (perm p hp).length_eq.symm
  calc
    _ ≤ n.primeFactorsList.permutations.toFinset.card := by
      apply Finset.card_le_card_of_injOn List.ofFn
      · exact fun u hu => List.mem_toFinset.mpr (List.mem_permutations.mpr (perm u hu))
      · exact List.ofFn_injective.injOn
    _ ≤ n.primeFactorsList.permutations.length := List.toFinset_card_le _
    _ = _ := by rw [List.length_permutations,len]

end StepWindowExactEndpoints
end

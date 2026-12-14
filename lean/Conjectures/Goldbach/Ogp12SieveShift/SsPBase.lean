import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
A finite comparison for the Selberg denominator.
Removing a prime can only increase the normalized truncated Euler product.
Increasing its local probability by a relative amount c costs at most c log p.
The comparison law is 1/p, whose sum dominates the harmonic sum by
peeling off the prime powers supported on a finite set.
-/

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
namespace SComp
open Finset
noncomputable section

def basic (p : ℕ) : ℝ := 1 / (p : ℝ)

def smooth (S : Finset ℕ) (T : ℕ) : Finset ℕ :=
  (Icc 1 T).filter fun n => n.primeFactors ⊆ S

def harm (S : Finset ℕ) (T : ℕ) : ℝ :=
  ∑ n ∈ smooth S T, (n : ℝ)⁻¹

def odds (H : ℕ → ℝ) (S : Finset ℕ) (T : ℕ) : ℝ :=
  ∑ J ∈ S.powerset, if (∏ p ∈ J, p) ≤ T then ∏ p ∈ J, H p / (1 - H p) else 0

def mass (H : ℕ → ℝ) (S : Finset ℕ) (T : ℕ) : ℝ :=
  odds H S T * ∏ p ∈ S, (1 - H p)

variable {p : ℕ} {S : Finset ℕ}

lemma basic_mem (hp : p.Prime) : basic p ∈ Set.Ico (0:ℝ) 1 := by
  have ht : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact ⟨by unfold basic; positivity, by unfold basic; exact (div_lt_one (by positivity)).2 ht⟩

lemma smooth_mem {n T : ℕ} :
    n ∈ smooth S T ↔ (1 ≤ n ∧ n ≤ T) ∧ n.primeFactors ⊆ S := by
  simp only [smooth, mem_filter, mem_Icc]

lemma harm_mono (S : Finset ℕ) {T U : ℕ} (htu : T ≤ U) : harm S T ≤ harm S U := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨⟨hn1, hn2⟩, h⟩ := smooth_mem.mp hn
    exact smooth_mem.mpr ⟨⟨hn1, hn2.trans htu⟩, h⟩
  · intros; positivity

lemma harm_insert (hp : p.Prime) (hps : p ∉ S) (T : ℕ) :
    harm (insert p S) T = harm S T + basic p * harm (insert p S) (T / p) := by
  have he : smooth (insert p S) T =
      smooth S T ∪ (smooth (insert p S) (T/p)).image (p * ·) := by
    ext n
    simp only [mem_union, mem_image, smooth_mem]
    constructor
    · rintro ⟨⟨hn1,hnt⟩,hf⟩
      by_cases h : p ∣ n
      · right
        obtain ⟨k,rfl⟩ := h
        have hk : k ≠ 0 := by intro e; simp [e] at hn1
        refine ⟨k,⟨⟨Nat.pos_of_ne_zero hk,(Nat.le_div_iff_mul_le hp.pos).2
          (by rw [mul_comm]; exact hnt)⟩,?_⟩,rfl⟩
        rw [Nat.primeFactors_mul hp.ne_zero hk] at hf
        exact Finset.Subset.trans subset_union_right hf
      · left
        refine ⟨⟨hn1,hnt⟩,fun l hl => ?_⟩
        rcases mem_insert.mp (hf hl) with rfl | hl'
        · exact (h (Nat.mem_primeFactors.mp hl).2.1).elim
        · exact hl'
    · rintro (⟨ht,hf⟩ | ⟨k,⟨⟨hk,ht⟩,hf⟩,rfl⟩)
      · exact ⟨ht, Finset.Subset.trans hf (subset_insert _ _)⟩
      · refine ⟨⟨Nat.mul_pos hp.pos hk, ?_⟩,?_⟩
        · rw [mul_comm]
          exact (Nat.le_div_iff_mul_le hp.pos).1 ht
        · rw [Nat.primeFactors_mul hp.ne_zero (Nat.ne_of_gt hk), hp.primeFactors]
          exact union_subset (singleton_subset_iff.mpr (mem_insert_self _ _)) hf
  have hd : Disjoint (smooth S T) ((smooth (insert p S) (T/p)).image (p * ·)) := by
    apply disjoint_left.mpr
    intro n hn ht
    obtain ⟨k,_,rfl⟩ := mem_image.mp ht
    obtain ⟨⟨hn1,_⟩,hf⟩ := smooth_mem.mp hn
    exact hps (hf (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_right _ _,Nat.ne_of_gt hn1⟩))
  unfold harm
  rw [he, sum_union hd, sum_image (fun a _ b _ h => Nat.mul_left_cancel hp.pos h), mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  simp [basic, mul_comm]

lemma odds_insert (H : ℕ → ℝ) (hp : p.Prime) (hps : p ∉ S) (T : ℕ) :
    odds H (insert p S) T = odds H S T + H p / (1-H p) * odds H S (T / p) := by
  unfold odds
  rw [sum_powerset_insert hps,mul_sum]
  congr 1
  apply sum_congr rfl
  intro J hJ
  have h : p ∉ J := fun a => hps (mem_powerset.mp hJ a)
  rw [prod_insert h, prod_insert h, mul_comm p]
  simp only [Nat.le_div_iff_mul_le hp.pos, mul_ite, mul_zero]

lemma harm_empty (T : ℕ) : harm ∅ T ≤ odds basic ∅ T := by
  have he : smooth ∅ T = if 1 ≤ T then {1} else ∅ := by
    ext n
    rw [smooth_mem]
    constructor
    · rintro ⟨⟨hn,hnt⟩,hf⟩
      rw [ite_eq_left (hn.trans hnt), mem_singleton]
      by_contra h
      obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd h
      exact notMem_empty _ (hf (Nat.mem_primeFactors.mpr ⟨hp,hpn,Nat.ne_of_gt hn⟩))
    · split
      · intro h
        rw [mem_singleton] at h
        subst n
        simp [*]
      · simp
  unfold harm odds
  rw [he]
  split <;> simp [*]

lemma harm_le_odds (hs : ∀ p ∈ S, Nat.Prime p) (T : ℕ) :
    harm S T ≤ odds basic S T := by
  induction S using Finset.induction_on generalizing T with
  | empty => exact harm_empty T
  | @insert p S hps ih =>
    have hp := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    obtain ⟨hb,hb1⟩ := basic_mem hp
    have h : harm (insert p S) (T/p) ≤ harm S (T/p) / (1 - basic p) := by
      apply (le_div_iff₀ (sub_pos.mpr hb1)).mpr
      have hx := mul_le_mul_of_nonneg_left
        (harm_mono (insert p S) (Nat.div_le_self (T/p) p)) hb
      linarith only [hx, harm_insert hp hps (T/p)]
    rw [harm_insert hp hps T, odds_insert basic hp hps T]
    apply add_le_add (ih hs' T)
    rw [div_mul_eq_mul_div]
    apply le_trans (mul_le_mul_of_nonneg_left h hb)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ih hs' _) hb)
      (sub_nonneg.mpr hb1.le)

lemma std_lower {U : ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hu : ∀ p : ℕ, p.Prime → p ≤ U → p ∈ S) :
    Real.log ((U : ℝ)+1) ≤ odds basic S U := by
  have he : smooth S U = Icc 1 U := by
    ext n
    rw [smooth_mem,mem_Icc]
    refine ⟨And.left,fun h => ⟨h,fun p hp => ?_⟩⟩
    obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp hp
    exact hu p hp ((Nat.le_of_dvd h.1 hpn).trans h.2)
  have h := log_add_one_le_harmonic U
  rw [Nat.cast_add,Nat.cast_one,harmonic_eq_sum_Icc,Rat.cast_sum] at h
  apply le_trans _ (harm_le_odds hs U)
  unfold harm
  rw [he]
  simpa only [Rat.cast_inv,Rat.cast_natCast] using h

end
end SComp
end Conjectures.Goldbach.Ogp12SieveShift_aux

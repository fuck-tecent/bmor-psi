import Mathlib
open Finset
open scoped Classical
noncomputable section
namespace Boundary

variable {S T : Finset ℕ} {k : ℕ}

def dep (g : ℕ → ℝ) (S : Finset ℕ) := ∏ p ∈ S, g p

def survive (g : ℕ → ℝ) (S : Finset ℕ) := ∏ p ∈ S, (1-g p)

def tilt (g : ℕ → ℝ) (S : Finset ℕ) := ∏ p ∈ S, (1+2*g p)

def taxed (E : Finset ℕ → ℝ) (T S : Finset ℕ) (k : ℕ) :=
  ∑ U ∈ S.powerset, if U.card ≤ k then E (T ∪ U) else 0

lemma taxed_add (E : Finset ℕ → ℝ) {p : ℕ} (hp : p ∉ S) :
    taxed E T (insert p S) (k+1) = taxed E T S (k+1) + taxed E (insert p T) S k := by
  unfold taxed
  rw [sum_powerset_insert hp]
  congr 1
  apply sum_congr rfl
  intro u hu
  have h : p ∉ u := fun ht => hp (mem_powerset.mp hu ht)
  simp only [card_insert_of_notMem h, Nat.add_le_add_iff_right,union_insert,insert_union]

variable {Ω : Finset ℕ} {P : ℕ → ℕ → Prop} {g : ℕ → ℝ} {E : Finset ℕ → ℝ} {M : ℝ}

def layer (Ω : Finset ℕ) (P : ℕ → ℕ → Prop) (T S : Finset ℕ) :=
  Ω.filter fun n => (∀ p ∈ T, P n p) ∧ (∀ p ∈ S, ¬ P n p)

lemma next_count (Ω : Finset ℕ) (P : ℕ → ℕ → Prop) (p : ℕ) (T S : Finset ℕ) :
    ((layer Ω P T (insert p S)).card:ℝ) = (layer Ω P T S).card - (layer Ω P (insert p T) S).card := by
  have h := card_filter_add_card_filter_not (s := layer Ω P T S) (fun n => P n p)
  have h₁ : (layer Ω P T S).filter (fun n => P n p) = layer Ω P (insert p T) S := by
    ext n
    simp only [layer,mem_filter,forall_mem_insert]
    tauto
  have h₂ : (layer Ω P T S).filter (fun n => ¬ P n p) = layer Ω P T (insert p S) := by
    ext n
    simp only [layer,mem_filter,forall_mem_insert]
    tauto
  rw [h₁,h₂] at h
  rw [eq_sub_iff_add_eq,add_comm]
  exact_mod_cast h

theorem brun (k : ℕ) (hM : 0 ≤ M)
    (hg : ∀ p ∈ S, 0 ≤ g p ∧ g p ≤ 1)
    (hT : 0 ≤ dep g T) (hd : Disjoint T S)
    (hE : ∀ U ⊆ S, U.card ≤ k →
      |((layer Ω P (T ∪ U) ∅).card:ℝ) - M*dep g (T ∪ U)| ≤ E (T ∪ U)) :
    |((layer Ω P T S).card:ℝ) - M * dep g T * survive g S| ≤
      taxed E T S k + M * dep g T / (2:ℝ)^k * tilt g S := by
  induction k generalizing S T with
  | zero =>
    have h : |((layer Ω P T ∅).card:ℝ) - M*dep g T| ≤ E T := by
      simpa using hE ∅ (empty_subset _) le_rfl
    have hl : ((layer Ω P T S).card:ℝ) ≤ (layer Ω P T ∅).card := by
      apply Nat.cast_le.mpr (card_le_card ?_)
      intro n hn
      obtain ⟨hn,hp,_⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hn,hp,fun _ h => by simp at h⟩
    have hs : 0 ≤ survive g S :=
      prod_nonneg fun p hp => sub_nonneg.mpr (hg p hp).2
    have hs' : survive g S ≤ 1 :=
      prod_le_one₀ (fun p hp => sub_nonneg.mpr (hg p hp).2)
        (fun p hp => sub_le_self _ (hg p hp).1)
    have ht : 1 ≤ tilt g S :=
      one_le_prod₀ fun p hp => le_add_of_nonneg_right (mul_nonneg (by norm_num) (hg p hp).1)
    have ht' : taxed E T S 0 = E T := by
      simp [taxed]
    rw [ht',pow_zero,div_one,abs_le]
    have hm := mul_nonneg hM hT
    have hhi := le_mul_of_one_le_right hm ht
    have hlo := mul_le_of_le_one_right hm hs'
    constructor
    · linarith [Nat.cast_nonneg (α:=ℝ) (layer Ω P T S).card,(abs_nonneg _).trans h]
    · linarith [(abs_le.mp h).2,mul_nonneg hm hs]
  | succ k ih =>
    induction S using Finset.induction_on with
    | empty =>
      have h : |((layer Ω P T ∅).card:ℝ) - M*dep g T| ≤ E T := by
        simpa using hE ∅ (empty_subset _) (by simp)
      simp only [taxed,powerset_empty,sum_singleton,card_empty,zero_le,ite_true,union_empty,
        survive,prod_empty,mul_one,tilt]
      exact h.trans (le_add_of_nonneg_right (by positivity))
    | @insert p S hp step =>
      have hgp := hg p (mem_insert_self ..)
      have hgs : ∀ q ∈ S, 0 ≤ g q ∧ g q ≤ 1 := fun q hq => hg q (mem_insert_of_mem hq)
      have hpt : p ∉ T := fun ht => disjoint_left.mp hd ht (mem_insert_self ..)
      have hds := Disjoint.mono_right (subset_insert p S) hd
      have h₁ := step hgs hds (fun U hu hU => hE U (hu.trans (subset_insert p S)) hU)
      have ht : dep g (insert p T) = g p * dep g T := prod_insert hpt
      have h₂ := ih hgs (show 0 ≤ dep g (insert p T) by rw [ht];exact mul_nonneg hgp.1 hT)
        (disjoint_insert_left.mpr ⟨hp,hds⟩) (by
          intro U hu hU
          rw [insert_union,← union_insert]
          exact hE _ (insert_subset_insert p hu) ((card_insert_le ..).trans (Nat.succ_le_succ hU)))
      rw [next_count,taxed_add E hp,show survive g (insert p S) = (1-g p)*survive g S
        from prod_insert hp,show tilt g (insert p S) = (1+2*g p)*tilt g S from prod_insert hp]
      rw [ht] at h₂
      have he : M*dep g T/2^(k+1)*((1+2*g p)*tilt g S) =
          M*dep g T/2^(k+1)*tilt g S + M*(g p*dep g T)/2^k*tilt g S := by rw [pow_succ];ring
      rw [he,abs_le]
      obtain ⟨ha,hb⟩ := abs_le.mp h₁
      obtain ⟨hc,hd⟩ := abs_le.mp h₂
      constructor <;> linarith

end Boundary
end

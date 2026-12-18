import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
namespace ParityStability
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


def spec (M : Finset ℕ) (p : Finset ℕ → ℝ) (T : Finset ℕ) :=
  ∑ S ∈ M.powerset, p S * χ S T

lemma pair (M : Finset ℕ) (p q : Finset ℕ → ℝ) :
    (∑ T ∈ M.powerset, ((spec M p T - spec M q T) +
        (spec M p (delta T M) - spec M q (delta T M)))) =
      (2:ℝ)^M.card * (2*(p ∅-q ∅)) := by
  have e (p : Finset ℕ → ℝ) : (∑ T ∈ M.powerset, spec M p (delta T M)) =
      (2:ℝ)^M.card * p ∅ := by
    have h := diagonal M (fun S => p S * χ S M)
    simp only [show χ ∅ M = 1 by simp [χ],mul_one] at h
    rw [← h]
    refine sum_congr rfl fun T _ => sum_congr rfl fun S _ => ?_
    rw [← times]
    ring
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,e,e]
  unfold spec
  rw [diagonal,diagonal]
  ring

lemma twist (M T : Finset ℕ) (p : Finset ℕ → ℝ) :
    (∑ S ∈ M.powerset, p S * (-1:ℝ)^((S ∩ T).card + 1*S.card)) = spec M p (delta T M) := by
  refine sum_congr rfl fun S hS => ?_
  rw [← times]
  simp only [χ,inter_eq_left.mpr (mem_powerset.mp hS),one_mul,pow_add]

lemma plain (M T : Finset ℕ) (p : Finset ℕ → ℝ) :
    (∑ S ∈ M.powerset, p S * (-1:ℝ)^((S ∩ T).card + 0*S.card)) = spec M p T := by
  simp [spec,χ]

lemma cover {M T : Finset ℕ} {r : ℕ} (h : M.card = 2*r+1) (ht : T ⊆ M) :
    (T.card ≤ r ∧ r < (delta T M).card) ∨ (r < T.card ∧ (delta T M).card ≤ r) := by
  rw [size,sdiff_eq_empty_iff_subset.mpr ht,card_empty,zero_add,card_sdiff_of_subset ht]
  omega

lemma switched {T M : Finset ℕ} (ht : T ⊆ M) : delta (delta T M) M = T := by
  unfold delta
  grind

def law (M : Finset ℕ) (p : Finset ℕ → ℝ) :=
  (∀ S ∈ M.powerset, 0 ≤ p S) ∧ ∑ S ∈ M.powerset, p S = 1

lemma stability (M : Finset ℕ) (r : ℕ) (h : M.card = 2*r+1)
    (ε : ℝ) (p q : Finset ℕ → ℝ)
    (hr : ∀ T ∈ M.powerset, T.card ≤ r → spec M p T = spec M q T ∧
      |spec M p (delta T M) - spec M q (delta T M)| ≤ ε) : |p ∅-q ∅| ≤ ε/2 := by
  have hb : |(2:ℝ)^M.card * (2*(p ∅-q ∅))| ≤ (2:ℝ)^M.card * ε := by
    rw [← pair]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have ee : (2:ℝ)^M.card * ε = ∑ _ ∈ M.powerset, ε := by simp [card_powerset]
    rw [ee]
    refine sum_le_sum fun T hT => ?_
    have ht := mem_powerset.mp hT
    rcases cover h ht with h1|h1
    · obtain ⟨ea,eb⟩ := hr T hT h1.1
      rwa [ea,sub_self,zero_add]
    · obtain ⟨ea,eb⟩ := hr (delta T M) (mem_powerset.mpr (delta_sub ht Subset.rfl)) h1.2
      rw [switched ht] at eb
      rwa [ea,sub_self,add_zero]
  rw [abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^M.card),
    mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^M.card),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  linarith

lemma extreme (M : Finset ℕ) (r : ℕ) (h : M.card = 2*r+1)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ∃ p q, law M p ∧ law M q ∧
    (∀ T ∈ M.powerset, T.card ≤ r → spec M p T = spec M q T ∧
      |spec M p (delta T M) - spec M q (delta T M)| ≤ ε) ∧ |p ∅-q ∅| = ε/2 := by
  let z := (2:ℝ)^M.card
  have hz : 0 < z := by unfold z; positivity
  let ε := min η (1/z)
  have he : 0 < ε := by unfold ε; positivity
  have hb : ε*z ≤ 1 := (le_div_iff₀ hz).mp (min_le_right _ _)
  let H := M.powerset.filter fun T => r < T.card
  let g := fun S => ∑ T ∈ H, χ S T
  have hg (S : Finset ℕ) : |g S| ≤ z := by
    have hc := card_le_card (filter_subset (fun T : Finset ℕ => r < T.card) M.powerset)
    rw [card_powerset] at hc
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [signs,sum_const,nsmul_eq_mul,mul_one]
    unfold z H
    exact_mod_cast hc
  let q := fun _ : Finset ℕ => 1/z
  let p := fun S => q S + ε/z*g S
  have hq : law M q := by
    refine ⟨fun S _ => by unfold q; positivity,?_⟩
    simp [q,card_powerset,z]
  have diff (T : Finset ℕ) (ht : T ⊆ M) :
      spec M p T - spec M q T = if r < T.card then ε else 0 := by
    have ha : (∑ S ∈ M.powerset, g S * χ S T) = if r < T.card then z else 0 := by
      simp only [g,sum_mul,times]
      rw [sum_comm]
      have hz0 (B : Finset ℕ) (ha : B ∈ H) (hne : B ≠ T) :
          ∑ S ∈ M.powerset, χ S (delta B T) = 0 := by
        apply orth M _ (delta_sub (mem_powerset.mp (mem_filter.mp ha).1) ht)
        intro heq
        apply hne
        ext i
        have hn : i ∉ delta B T := by simp [heq]
        simp only [delta,mem_union,mem_sdiff] at hn
        tauto
      by_cases htr : r < T.card
      · rw [sum_eq_single_of_mem T (mem_filter.mpr ⟨mem_powerset.mpr ht,htr⟩) hz0]
        simp [χ,delta,htr,z,card_powerset]
      · rw [ite_eq_right htr]
        exact sum_eq_zero fun B hB => hz0 B hB (by
          intro hbt
          exact htr (hbt ▸ (mem_filter.mp hB).2))
    unfold spec p
    simp only [add_mul,sum_add_distrib,add_sub_cancel_left,mul_assoc,← mul_sum]
    rw [ha]
    split <;> simp [hz.ne']
  have hp : law M p := by
    constructor
    · intro S _
      unfold p q
      rw [div_mul_eq_mul_div,← add_div]
      apply div_nonneg _ hz.le
      linarith only [hb,mul_le_mul_of_nonneg_left (abs_le.mp (hg S)).1 he.le]
    · have h0 := diff ∅ (empty_subset _)
      simp [spec,χ,hq.2] at h0
      linarith
  refine ⟨ε,he,min_le_left _ _,p,q,hp,hq,?_,?_⟩
  · intro T hT hs
    have ht := mem_powerset.mp hT
    have hu := (cover h ht).resolve_right (fun a => hs.not_gt a.1)
    rw [← sub_eq_zero,diff T ht,diff _ (delta_sub ht Subset.rfl)]
    simp [hu.2,hs.not_gt,abs_of_pos he]
  · have heq := pair M p q
    have hh : z * ε = z * (2*(p ∅-q ∅)) := by
      rw [show z * (2*(p ∅-q ∅)) = _ from heq.symm]
      rw [show z*ε = ∑ _ ∈ M.powerset, ε by simp [z,card_powerset]]
      refine sum_congr rfl fun T hT => ?_
      have ht := mem_powerset.mp hT
      rw [diff T ht,diff _ (delta_sub ht Subset.rfl)]
      rcases cover h ht with h1 | h1 <;> simp [h1.1,h1.2]
    have hu := mul_left_cancel₀ hz.ne' hh
    rw [abs_of_nonneg (by linarith only [hu,he] : 0 ≤ p ∅-q ∅)]
    linarith

end
end ParityStability
open ParityStability

theorem Conjectures.TriangleLogSaving.Mbp07 : (
open scoped Classical in
∀ r : ℕ, let m := 2*r+1
let U := (Finset.range m).powerset
let prob := fun p : Finset ℕ → ℝ => (∀ S ∈ U, 0 ≤ p S) ∧ ∑ S ∈ U, p S = 1
let W := fun (p : Finset ℕ → ℝ) (A : Finset ℕ) (a : ℕ) =>
 ∑ S ∈ U, p S*(-1:ℝ)^((S ∩ A).card+a*S.card)
let ok := fun (p q : Finset ℕ → ℝ) (ε : ℝ) =>
 prob p ∧ prob q ∧ ∀ A ∈ U, A.card ≤ r →
 W p A 0 = W q A 0 ∧ |W p A 1-W q A 1| ≤ ε
(∀ ε : ℝ, 0 < ε → ∀ p q, ok p q ε → |p ∅-q ∅| ≤ ε/2) ∧
∀ η : ℝ, 0 < η → ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ∃ p q, ok p q ε ∧ |p ∅-q ∅| = ε/2) := by
  intro r m U prob W ok
  constructor
  · intro ε _ p q h
    apply stability (range m) r (by simp [m]) ε p q
    intro T ht hr
    have he := h.2.2 T ht hr
    unfold W at he
    simp only [U,plain,twist] at he
    exact he
  · intro η hη
    obtain ⟨ε,he,he',p,q,hp,hq,hh,hf⟩ := extreme (range m) r (by simp [m]) η hη
    refine ⟨ε,he,he',p,q,⟨hp,hq,?_⟩,hf⟩
    intro A ha hr
    simp only [W,U,plain,twist]
    exact hh A ha hr

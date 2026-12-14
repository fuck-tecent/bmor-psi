import Conjectures.Erdos.P838.TreeLaw

noncomputable section
open Finset
open scoped Classical
namespace Erdos838.Tree
open Poset

variable {R : Rules} {X : State} {S A B U D : Finset Pt} {μ : Pt → ℝ} {ρ K : ℝ}

def Thin (R : Rules) (S : Finset Pt) : Prop :=
  ∀ j ∈ S, (∑ i ∈ S.filter (fun i => x i < x j), Real.exp (-R.cost i j)) ≤ 2

lemma Thin.mono (h : Thin R S) (ha : A ⊆ S) : Thin R A := by
  intro j hj
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ha)
    (fun _ _ _ => Real.exp_nonneg _)).trans (h j (ha hj))

def clean (R : Rules) (μ : Pt → ℝ) (U B : Finset Pt) :=
  U.filter (fun i => ∀ j ∈ B, ¬clash R μ i j)

@[simp] lemma mem_clean {i : Pt} :
    i ∈ clean R μ U B ↔ i ∈ U ∧ ∀ j ∈ B, ¬clash R μ i j := mem_filter

lemma cost_one (h : Thin R X.s) (hA : A ⊆ X.s) {j : Pt} (hj : j ∈ X.s) :
    mass X.μ (A.filter (fun i => clash R X.μ i j)) ≤ 2 * Real.exp (-6*R.η) := by
  let F := A.filter (fun i => clash R X.μ i j)
  have hh : F ⊆ X.s.filter (fun i => x i < x j) :=
    fun _ hi => mem_filter.mpr ⟨hA (mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
  calc
    _ ≤ ∑ i ∈ F, Real.exp (-R.cost i j) * Real.exp (-6 * R.η) := by
      apply sum_le_sum
      intro i hi
      rw [← Real.exp_add,neg_mul,←sub_eq_add_neg]
      exact (mem_filter.mp hi).2.2.le
    _ ≤ _ := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hh
        (fun _ _ _ => Real.exp_nonneg _)).trans (h j hj)) (Real.exp_nonneg _)

lemma cost_many (h : Thin R X.s) (hA : A ⊆ X.s) (hB : B ⊆ X.s)
    (hρ : 0 < ρ) (hb : ρ * B.card ≤ 1) (hk : 2 * Real.exp (-6*R.η) ≤ ρ * K) :
    mass X.μ (A \ clean R X.μ U B) ≤ mass X.μ (A \ U) + K := by
  have hk0 : 0 ≤ K := nonneg_of_mul_nonneg_right
    ((mul_nonneg (by norm_num) (Real.exp_nonneg _)).trans hk) hρ
  let f := fun j => fun i => if clash R X.μ i j then X.μ i else 0
  have cost (j : Pt) (hj : j ∈ B) : (∑ i ∈ A, f j i) ≤ ρ*K := by
    simpa only [f,mass,←sum_filter] using (cost_one h hA (hB hj)).trans hk
  calc
    _ ≤ ∑ i ∈ A, ((if i ∈ U then 0 else X.μ i) + ∑ j ∈ B, f j i) := by
      unfold mass
      rw [sdiff_eq_filter, sum_filter]
      apply sum_le_sum
      intro i hi
      have hp := (X.law.pos i (hA hi)).le
      have hh (j : Pt) (_ : j ∈ B) : 0 ≤ f j i := by dsimp [f]; split <;> simp [hp]
      have hz := sum_nonneg hh
      by_cases hU : i ∈ U
      · rw [ite_eq_left hU,zero_add]
        split_ifs with hc
        · exact hz
        · have he : ∃ j ∈ B, clash R X.μ i j := by
            simp only [mem_clean,hU,true_and] at hc
            push Not at hc
            exact hc
          obtain ⟨j,hj,hc⟩ := he
          exact (show X.μ i = f j i by simp [f,hc]).trans_le (single_le_sum hh hj)
      · simpa [hU] using le_add_of_nonneg_right (a := X.μ i) hz
    _ = mass X.μ (A \ U) + ∑ j ∈ B, ∑ i ∈ A, f j i := by
      rw [sum_add_distrib,sum_comm (s := A) (t := B)]
      congr 1
      rw [mass,sdiff_eq_filter,sum_filter]
      simp
    _ ≤ _ := by
      apply add_le_add_right
      refine (sum_le_sum cost).trans ?_
      rw [sum_const,nsmul_eq_mul,←mul_assoc,mul_comm _ ρ]
      exact mul_le_of_le_one_left hk0 hb

structure Plan (X : State) where
  f : Pt → Cell
  a : Cell → ℝ
  q : Finset Cell → ℝ
  opt : OptimalLaw (X.s.image f) cellOrder (pushLaw X.s X.μ f) a q

namespace Plan
variable (P : Plan X)

def cells := X.s.image P.f
def paths := Poset.chains P.cells cellOrder
def π := pushLaw X.s X.μ P.f

def Lifts (R : Rules) : Prop :=
  ∀ i ∈ X.s, ∀ j ∈ X.s, cellOrder (P.f i) (P.f j) → x i < x j ∧ R.edge i j

lemma mem {i : Pt} (hi : i ∈ X.s) : P.f i ∈ P.cells := mem_image_of_mem _ hi
lemma positive {c : Cell} (hc : c ∈ P.cells) : 0 < P.a c := P.opt.feasible.pos _ hc
lemma π_eq (c : Cell) : P.π c = mass X.μ (fiber X.s P.f c) := rfl

lemma posπ {c : Cell} (hc : c ∈ P.cells) : 0 < P.π c := by
  obtain ⟨i,hi,he⟩ := mem_image.mp hc
  rw [P.π_eq]
  exact sum_pos (fun j hj => X.law.pos j (mem_fiber.mp hj).1) ⟨i,mem_fiber.mpr ⟨hi,he⟩⟩

def toCell (D : Finset Pt) (c : Cell) := D ∩ fiber X.s P.f c

lemma chain_assemble (hl : P.Lifts R) (t : Cell → ℝ)
    (hmake : ∀ c ∈ P.cells, ∀ B ⊆ X.s, ρ * B.card ≤ 1 →
      ∃ A ⊆ P.toCell (D ∩ U) c, Admissible R A ∧
      (∀ i ∈ A, test R X.μ ρ i) ∧ (∀ i ∈ A, ∀ j ∈ B, ¬clash R X.μ i j) ∧
      P.a c * t c ≤ ρ * A.card ∧ ρ * A.card ≤ P.a c)
    {g : Finset Cell} (hg : g ∈ P.paths) :
    ∃ Y ⊆ D ∩ U, Y ⊆ X.s ∧ (∀ i ∈ Y, P.f i ∈ g) ∧ Admissible R Y ∧
      (∑ c ∈ g, P.a c * t c) ≤ ρ * Y.card ∧ ρ * Y.card ≤ ∑ c ∈ g, P.a c := by
  induction g using Finset.strongInductionOn with
  | _ g ih =>
    rcases g.eq_empty_or_nonempty with he|hn
    · subst g
      exact ⟨∅,empty_subset _,empty_subset _,by simp,empty_admissible _,by simp⟩
    obtain ⟨c,hc,hle⟩ := g.exists_min_image Prod.fst hn
    have hg' := mem_chains_of_subset hg (erase_subset c g)
    obtain ⟨B,hBD,hBX,hBg,hB,hBt,hBa⟩ := ih _ (erase_ssubset hc) hg'
    have hc' : c ∈ P.cells := (mem_chains.mp hg).1 hc
    obtain ⟨A,hAD,hA,ht,hnc,hAt,hAa⟩ := hmake c hc' B hBX
      (hBa.trans (P.opt.feasible.bound _ hg'))
    have hAX (i : Pt) (hi : i ∈ A) : i ∈ X.s ∧ P.f i = c :=
      mem_fiber.mp (mem_inter.mp (hAD hi)).2
    have hcross (i : Pt) (hi : i ∈ A) (j : Pt) (hj : j ∈ B) :
        x i < x j ∧ R.edge i j := by
      obtain ⟨hjc,hjg⟩ := mem_erase.mp (hBg j hj)
      apply hl i (hAX i hi).1 j (hBX hj)
      rw [(hAX i hi).2]
      exact ((mem_chains.mp hg).2 hc hjg hjc.symm).resolve_right
        (fun hr => hr.1.not_ge (hle _ hjg))
    have hd : Disjoint A B := disjoint_left.mpr fun {i} hi hj =>
      (hcross i hi i hj).1.false
    have hadd : ρ * (A ∪ B).card = ρ*A.card + ρ*B.card := by
      rw [card_union_of_disjoint hd,Nat.cast_add,mul_add]
    have hle' : ρ * (A ∪ B).card ≤ ∑ c ∈ g, P.a c := by
      rw [hadd,←add_sum_erase _ P.a hc]
      exact add_le_add hAa hBa
    refine ⟨A ∪ B, union_subset (fun _ hi => (mem_inter.mp (hAD hi)).1) hBD,
      union_subset (fun _ hi => (hAX _ hi).1) hBX, ?_, ?_, ?_, hle'⟩
    · intro i hi
      exact (mem_union.mp hi).elim (fun ha => (hAX i ha).2.symm ▸ hc)
        (fun hb => (mem_erase.mp (hBg i hb)).2)
    · exact merge hA hB (fun i hi j hj => (hcross i hi j hj).1)
        (fun i hi j hj => (hcross i hi j hj).2) ht hnc
        (hle'.trans (P.opt.feasible.bound _ hg))
    · rw [hadd,←add_sum_erase _ (fun c => P.a c * t c) hc]
      exact add_le_add hAt hBt

end Plan
end Erdos838.Tree

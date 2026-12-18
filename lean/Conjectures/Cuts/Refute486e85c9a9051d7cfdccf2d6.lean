import Mathlib
import Conjectures.Cuts.Refutec0a5d056376f3e942d42b089.Main

-- Uses the accepted restricted rulers theorem for Erdos problem 170.
-- The passage to optimal gap lists uses two finite extremal choices.

namespace RulerBreak

open Finset

private def marks (g : List ℕ) :=
  (range (g.length+1)).image fun i => (g.take i).sum
private def full (g : List ℕ) :=
  ∀ x ∈ range (g.sum+1), ∃ a ∈ marks g, ∃ b ∈ marks g, a-b=x
private def pattern (r s : ℕ) :=
  List.replicate r 1 ++ [r+1] ++ List.replicate r (2*r+1) ++
    List.replicate s (4*r+3) ++ List.replicate (r+1) (2*r+2) ++ List.replicate r 1

private lemma bound (r s : ℕ) :
    3*(pattern r s).sum ≤ ((pattern r s).length+2)^2 := by
  simp only [pattern,List.sum_append,List.length_append,List.sum_replicate,
    List.length_replicate,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    smul_eq_mul]
  zify
  nlinarith [sq_nonneg (4*(r:ℤ)-2*s+1)]

private lemma realize (A : Finset ℕ) :
    ∃ g : List ℕ, g.length=A.card ∧ g.sum=A.sup id ∧ A ⊆ marks g := by
  induction A using Finset.induction_on_max with
  | empty => exact ⟨[], by simp⟩
  | insert a A h ih =>
    obtain ⟨g,hl,hs,hm⟩ := ih
    have ha : a ∉ A := fun ha => (h a ha).false
    have hle : A.sup id ≤ a := Finset.sup_le fun i hi => (h i hi).le
    let k := a-g.sum
    have ht : (g++[k]).sum = a := by simp [k,hs,Nat.add_sub_of_le hle]
    refine ⟨g++[k], by simp [hl,ha], by rw [ht, Finset.sup_insert]; exact
      (sup_eq_left.mpr hle).symm, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · refine mem_image.mpr ⟨(g++[k]).length, mem_range.mpr (by omega), ?_⟩
      simpa using ht
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp (hm hi)
      have hle' := Nat.le_of_lt_succ (mem_range.mp hj)
      exact mem_image.mpr ⟨j,mem_range.mpr (by simp; omega), by
        rw [List.take_append_of_le_length hle']⟩

private lemma cap (g : List ℕ) (h : full g) : g.sum+1 ≤ (g.length+1)^2 := by
  have hsub : range (g.sum+1) ⊆ ((marks g) ×ˢ (marks g)).image (fun p => p.1-p.2) := by
    intro x hx
    obtain ⟨a,ha,b,hb,he⟩ := h x hx
    exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,he⟩
  have hm : (marks g).card ≤ g.length+1 := by
    unfold marks
    exact card_image_le.trans (le_of_eq (card_range _))
  have hh := (card_le_card hsub).trans card_image_le
  rw [card_range, card_product] at hh
  rw [sq]
  exact hh.trans (Nat.mul_le_mul hm hm)
private lemma counter (L : ℕ) :
    ∃ g : List ℕ, full g ∧ (∀ f : List ℕ, full f → f.sum=g.sum → g.length ≤ f.length) ∧
      (∀ f : List ℕ, full f → f.length=g.length → f.sum ≤ g.sum) ∧
      L < g.sum ∧ (g.length+2)^2 < 3*g.sum := by
  classical
  obtain ⟨N,hN,A,hA,hb⟩ := SparseRulers.restricted_rulers_73_25 (max L 100000)
  have hn : 100000 < N := by omega
  obtain ⟨v,hl,hv,ha⟩ := realize A
  have hsup : A.sup id = N := by
    refine le_antisymm (Finset.sup_le fun i hi => hA.1 i hi) ?_
    obtain ⟨a,_,hh⟩ := hA.2 N (by omega) le_rfl
    exact le_trans (Nat.le_add_left _ _) (Finset.le_sup (f:=id) hh)
  rw [hsup] at hv
  have hc : full v := by
    intro x hx
    have hxn := mem_range.mp hx
    by_cases h0 : x = 0
    · obtain ⟨a,h,_⟩ := hA.2 N (by omega) le_rfl
      exact ⟨a,ha h,a,ha h,by omega⟩
    obtain ⟨a,h,hs⟩ := hA.2 x (by omega) (by omega)
    exact ⟨a+x,ha hs,a,ha h,by omega⟩
  let S := {m : ℕ | ∃ f : List ℕ, full f ∧ f.length ≤ A.card ∧ f.sum=m}
  have hmem : N ∈ S := ⟨v,hc,hl.le,hv⟩
  have hs : BddAbove S := by
    refine ⟨(A.card+1)^2,?_⟩
    rintro _ ⟨f,hf,he,rfl⟩
    exact (Nat.le_succ f.sum).trans ((cap f hf).trans (Nat.pow_le_pow_left (by omega) 2))
  have hnm := le_csSup hs hmem
  obtain ⟨u,hu,hu',hu''⟩ := Nat.sSup_mem (show S.Nonempty from ⟨N,hmem⟩) hs
  let T := {k : ℕ | ∃ f : List ℕ, full f ∧ f.sum=sSup S ∧ f.length=k}
  have hut : u.length ∈ T := ⟨u,hu,hu'',rfl⟩
  obtain ⟨g,hg,hg',hg''⟩ := Nat.sInf_mem (show T.Nonempty from ⟨_,hut⟩)
  have hlen : g.length ≤ A.card := hg''.le.trans ((Nat.sInf_le hut).trans hu')
  refine ⟨g,hg,?_,?_,by omega,?_⟩
  · intro f hf he
    exact hg''.le.trans (Nat.sInf_le (show f.length ∈ T from ⟨f,hf,he.trans hg',rfl⟩))
  · intro f hf he
    exact (le_csSup hs (show f.sum ∈ S from ⟨f,hf,he.le.trans hlen,rfl⟩)).trans hg'.ge
  · have h1 : (g.length+2)^2 ≤ (A.card+2)^2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (A.card+2)^2 < 3*N := by
      zify at hb hn ⊢
      nlinarith [sq_nonneg ((A.card:ℤ)-100)]
    exact h1.trans_lt (h2.trans_le (by omega))
end RulerBreak

theorem Conjectures.Cuts.Refute486e85c9a9051d7cfdccf2d6 : ¬ (by
  classical
  exact
    let M := fun g : List ℕ => (Finset.range (g.length+1)).image fun i => (g.take i).sum
    let C := fun g : List ℕ => ∀ x ∈ Finset.range (g.sum+1), ∃ a ∈ M g, ∃ b ∈ M g, a-b=x
    let W := fun r s : ℕ => List.replicate r 1 ++ [r+1] ++ List.replicate r (2*r+1) ++ List.replicate s (4*r+3) ++ List.replicate (r+1) (2*r+2) ++ List.replicate r 1
    ∃ N : ℕ, ∀ g : List ℕ, C g → (∀ f : List ℕ, C f → f.sum=g.sum → g.length ≤ f.length) →
     (∀ f : List ℕ, C f → f.length=g.length → f.sum ≤ g.sum) →
     N < g.sum → ∃ r s : ℕ, g=W r s ∨ g=(W r s).reverse) := by
  rintro ⟨N,hN⟩
  obtain ⟨g,hg,hmin,hmax,hbig,hstrict⟩ := RulerBreak.counter N
  obtain ⟨r,s,eq|eq⟩ := hN g hg hmin hmax hbig
  · rw [eq] at hstrict
    exact (not_lt_of_ge (RulerBreak.bound r s)) hstrict
  · have he := RulerBreak.bound r s
    rw [eq,List.sum_reverse,List.length_reverse] at hstrict
    exact (not_lt_of_ge he) hstrict

import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.ColorLimits
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutGuard

/-!
Transfer a test on a multiset of labels to the indexed factors.
Multiplicity is retained, including the extra copy of the smallest label.
The initial sets use WangS1.Split from PortWangSieveS1BaseCountLowerPremise/
Termination.lean at goldbach-proofs 535756d182695a46dcc52db63def774131db933d,
Apache-2.0.
-/

open Finset
open WangS1.Split (initial initial_succ mem_initial acc acc_fin acc_succ term_fin mass)
noncomputable section
namespace Wang2.Sort

variable {α : Type*} {v : α → ℝ}

private lemma split_labels {s : Multiset α} {l r : Multiset ℝ}
    (he : s.map v = l + r) :
    ∃ a b : Multiset α, s = a + b ∧ a.map v = l ∧ b.map v = r := by
  induction l using Multiset.induction_on generalizing s with
  | empty => exact ⟨0,s,by simp,by simp,by simpa using he⟩
  | @cons t l ih =>
    rw [Multiset.cons_add] at he
    have ht : t ∈ s.map v := by rw [he]; simp
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp ht
    obtain ⟨s',rfl⟩ := Multiset.exists_cons_of_mem hx
    rw [Multiset.map_cons,Multiset.cons_inj_right] at he
    obtain ⟨a,b,e,h₁,h₂⟩ := ih he
    exact ⟨x ::ₘ a,b,by rw [e,Multiset.cons_add],by rw [Multiset.map_cons,h₁],h₂⟩

private lemma mass_labels (s : Multiset α) : mass v s.toList = (s.map v).sum := by
  rw [mass,← Multiset.sum_coe,← Multiset.map_coe,Multiset.coe_toList]

theorem color_of_fits {xs : List α} {A B h K : ℝ}
    (p : fits ((xs : Multiset α).map v) A B h K) : Color v xs A B h K := by
  obtain ⟨l,a,b,c,he,hl,hr,hk,hg⟩ := p
  obtain ⟨lab,c',hs,h₁,rfl⟩ := split_labels he
  obtain ⟨la,b',ht,h₂,rfl⟩ := split_labels h₁
  obtain ⟨l',a',hu,rfl,rfl⟩ := split_labels h₂
  refine ⟨l'.toList,a'.toList,b'.toList,c'.toList,?_,?_⟩
  · apply Multiset.coe_eq_coe.mp
    simp only [← Multiset.coe_add,Multiset.coe_toList]
    rw [hs,ht,hu]
  · simp only [mass_labels]
    exact ⟨hl,hr,hk,hg⟩

private lemma initial_val {r n : ℕ} (h : n ≤ r) :
    (initial r n).val = ((List.finRange r).take n : Multiset (Fin r)) := by
  induction n with
  | zero => simp [initial]
  | succ n ih =>
    rw [initial_succ h,insert_val_of_notMem (by simp [mem_initial]),
      ih (by omega),List.take_succ_eq_append_getElem (by simpa using h),
      List.getElem_finRange, Multiset.cons_coe]
    exact Multiset.coe_eq_coe.mpr (List.perm_append_comm (l₁ := [(⟨n,h⟩ : Fin r)]))

private lemma virtual_label {r : ℕ} (v : Fin r → ℝ) (i : Fin r) :
    ((((List.finRange r).take i.val ++ [i,i]) : List (Fin r)) : Multiset (Fin r)).map v =
      v i ::ₘ ((Iic i).val.map v) := by
  have h : Iic i = initial r (i.val+1) := by
    ext t
    rw [mem_Iic,mem_initial]
    exact (Nat.lt_succ_iff (m:=t.val) (n:=i.val)).symm
  rw [h,initial_succ i.isLt,insert_val_of_notMem (by simp [mem_initial]),
    initial_val i.isLt.le]
  simp only [← Multiset.map_cons,Multiset.cons_coe]
  exact congrArg (Multiset.map v) (Multiset.coe_eq_coe.mpr List.perm_append_comm)

theorem limits_of_guard (P : Layer) {r : ℕ} {v : Fin r → ℝ} {ν : ℝ}
    (hl : 24/1000 ≤ ν) (hu : ν ≤ 4175/10000)
    (p : Profile v (P.Θ + 2/100000) false)
    (hg : ∀ i : Fin r, Even (i.val + 1) → guard P.Θ ((Iic i).val.map v)) :
    ∃ l a b c : List (Fin r), (List.finRange r).Perm (l ++ a ++ b ++ c) ∧ Pack.Limits ν
      (1/100000 + mass v l) (mass v a) (mass v b) (mass v c) := by
  have hlo := P.θlo
  have hhi := P.θhi
  refine limits_of_color (K := 249745/100000-4*P.Θ) hhi (by linarith) le_rfl ?_
  refine color_fin p (by linarith) (by ring) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) ?_
  intro i hm hx
  apply color_of_fits
  rw [virtual_label]
  refine hg i hm (v i) (Multiset.mem_map_of_mem v (show i ∈ (Iic i).val by simp))
    ?_ ?_ ν hl hu
  · intro x h
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp h
    exact p.mono (mem_Iic.mp hj)
  · have he : Iic i = initial r (i.val+1) := by
      ext t
      rw [mem_Iic,mem_initial]
      exact (Nat.lt_succ_iff (m:=t.val) (n:=i.val)).symm
    have hsum : ((Iic i).val.map v).sum = acc v (List.finRange r) i.val + v i := by
      rw [he,← term_fin (v:=v) i.isLt,← acc_succ,acc_fin i.isLt]
      rfl
    rw [hsum]
    linarith

end Wang2.Sort
end

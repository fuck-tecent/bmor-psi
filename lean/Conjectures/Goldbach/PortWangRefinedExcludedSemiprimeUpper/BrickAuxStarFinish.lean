import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStar

/- BrickAuxStarFinish -/
section

/-! Complete a given three-part allocation once the last part is large.
The greedy split refines WangS1.Split.Room.pack from the Goldbach-Proofs
contributors, PortWangSieveS1BaseCountLowerPremise.Allocation (Apache-2.0).
When any entry goes to the right, we also keep a bound for the unused
left capacity. -/

open WangS1.Split (Room)
noncomputable section
namespace EXBrick.Star

private theorem split_room {A B C : ℝ} {xs : List ℝ}
    (h : Room id (A+B) xs) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hn : ∀ x ∈ xs, 0 ≤ x) (hc : ∀ x ∈ xs, x ≤ C) :
    ∃ l r : List ℝ, xs.Perm (l ++ r) ∧ 0 ≤ l.sum ∧ 0 ≤ r.sum ∧
      l.sum ≤ A ∧ r.sum ≤ B ∧
      (r = [] ∨ (A - l.sum ≤ C ∧ A - l.sum ≤ r.sum)) := by
  induction xs generalizing A B with
  | nil => exact ⟨[],[],List.Perm.nil,by simp,by simp,by simpa,by simpa,.inl rfl⟩
  | cons x xs ih =>
    have hx := hn x List.mem_cons_self
    have hm := hc x List.mem_cons_self
    have hn' : ∀ y ∈ xs, 0 ≤ y := fun y hy => hn y (List.mem_cons_of_mem _ hy)
    have hc' : ∀ y ∈ xs, y ≤ C := fun y hy => hc y (List.mem_cons_of_mem _ hy)
    rw [Room] at h
    simp only [id_eq] at h
    by_cases hfit : x ≤ A
    · obtain ⟨l,r,hp,hl,hr,hl',hr',hs⟩ := ih (A := A-x) (B := B)
        (h.2.mono (by linarith)) (by linarith) hb hn' hc'
      refine ⟨x::l,r,hp.cons x,?_,hr,?_,hr',?_⟩
      · rw [List.sum_cons]; exact add_nonneg hx hl
      · rw [List.sum_cons]; linarith
      · rwa [List.sum_cons, ← sub_sub]
    obtain ⟨l,r,hp,hl,hr,hl',hr',_⟩ := ih (A := A) (B := B-x)
      (h.2.mono (by linarith)) ha (by linarith [h.1]) hn' hc'
    refine ⟨l,x::r,(hp.cons x).trans List.perm_middle.symm,hl,?_,hl',?_,.inr ⟨?_,?_⟩⟩
    · rw [List.sum_cons]; exact add_nonneg hx hr
    · rw [List.sum_cons]; linarith
    · linarith
    · rw [List.sum_cons]; linarith

variable {ν q w d : ℝ}

theorem State.terminal (hs : State ν q w d) (ht : 0.495 ≤ q+w+d) :
    BB.Pack.Limits ν q w d := by
  refine ⟨hs.small, by linarith [hs.span], by linarith [hs.width,hs.span], ?_⟩
  rcases hs.pay with h | h | ⟨h,_⟩
  · linarith [hs.span]
  · exact h
  · linarith

theorem State.finish (p : State ν q w d) (hd : 0.19 ≤ d) {xs : List ℝ}
    (hr : Room id (0.5949-q-w-d) xs) (hn : ∀ x ∈ xs, 0 ≤ x)
    (hb : ∀ x ∈ xs, x ≤ (0.5949-q-w-d)/3) (hm : 0.495 ≤ q+w+d+xs.sum) :
    ∃ l r : List ℝ, xs.Perm (l ++ r) ∧ BB.Pack.Limits ν (q+l.sum) (w+r.sum) d := by
  obtain ⟨l,r,hp,hl,_,hl',hr',hs⟩ := split_room (A := ν-0.00002-q)
    (B := 0.59492-ν-w-d) (hr.mono (by linarith)) (by linarith [p.small])
    (by linarith [p.span]) hn hb
  rw [hp.sum_eq, List.sum_append] at hm
  refine ⟨l,r,hp,by linarith,by linarith,by linarith,?_⟩
  rcases p.pay with h | h | ⟨ht,h⟩
  · linarith
  · linarith
  rcases hs with he | ⟨hc,hgap⟩
  · rw [he,List.sum_nil] at hm
    linarith
  rcases h with h | h <;> linarith

end EXBrick.Star
end

end

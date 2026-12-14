import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.ACExtraProfile

/-! A greedy allocation whose unfilled left capacity forces every small
ordinary label to remain on the left.
Adapted from the Goldbach-Proofs contributors, Apache-2.0,
PortWangSieveSbbSameBandPairLowerPremise/AllocGreedy.lean. -/

namespace PM.Extra
open WangS1.Split hiding reserve
open PM.Alloc (reserve)

variable {α : Type*} {v : α → ℝ} {s t x : α} {xs : List α} {H A B δ : ℝ}

private lemma term_next (i : ℕ) : term v (x::xs) (i+1) = term v xs i := by
  simp [term]

private lemma term_head : term v (x::xs) 0 = v x := by simp [term]

private theorem greedy (n : ℕ) (hr : Room v (A+B) xs) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hp : ∀ i, 0 ≤ term v xs i) (hd : ∀ i, n ≤ i → term v xs i ≤ δ) :
    ∃ l r : List α, xs.Perm (l ++ r) ∧ 0 ≤ mass v l ∧ mass v l ≤ A ∧ mass v r ≤ B ∧
      (A - mass v l ≤ δ ∨ mass v r ≤ acc v xs n) := by
  induction xs generalizing A B n with
  | nil => exact ⟨[],[],List.Perm.nil,by simp,by simpa,by simpa,Or.inr (by simp [acc])⟩
  | cons x xs ih =>
    rw [Room] at hr
    have hx := hp 0
    rw [term_head] at hx
    have hpt : ∀ i, 0 ≤ term v xs i := fun i => by
      simpa only [term_next] using hp (i+1)
    have hdt : ∀ i, n-1 ≤ i → term v xs i ≤ δ := fun i hi => by
      simpa only [term_next] using hd (i+1) (by omega)
    by_cases hf : v x ≤ A
    · obtain ⟨l,r,he,h₀,hl,hr',he'⟩ := ih (n-1) (A := A-v x) (B := B)
        (hr.2.mono (by linarith)) (by linarith) hb hpt hdt
      refine ⟨x::l,r,he.cons x,?_,?_,hr',?_⟩
      · rw [mass_cons]; linarith
      · rw [mass_cons]; linarith
      rw [mass_cons, ← sub_sub]
      refine he'.imp_right fun hr'' => hr''.trans ?_
      cases n with
      | zero => simp
      | succ n =>
        rw [Nat.succ_sub_one,acc,acc,List.take_succ_cons,mass_cons]
        linarith
    obtain ⟨l,r,he,h₀,hl,hr',he'⟩ := ih (n-1) (A := A) (B := B-v x)
      (hr.2.mono (by linarith)) ha (by linarith [hr.1]) hpt hdt
    refine ⟨l,x::r,(he.cons x).trans List.perm_middle.symm,h₀,hl,?_,?_⟩
    · rw [mass_cons]; linarith
    rcases he' with h|h
    · exact Or.inl h
    cases n with
    | zero =>
      have h' := hd 0 le_rfl
      rw [term_head] at h'
      exact Or.inl (by linarith)
    | succ n =>
      rw [Nat.succ_sub_one] at h
      rw [mass_cons,acc,List.take_succ_cons,mass_cons]
      exact Or.inr (by unfold acc at h; linarith)

/-- In the gap where neither mark can be moved freely, either the unused
left capacity is small, or the ordinary right mass is at most half of the
ordinary capacity. This permits the retained group to be chosen last. -/
theorem Profile.narrow (p : Profile H v s t xs) (he : A + B = H)
    (hgap : 0.9998 - H - v t < A) (ht : A < v t)
    (h₃ : H + 3*v t ≤ 1.2406) (h₇ : H + 7*v t ≤ 1.9996 + v s) :
    ∃ l r : List α, xs.Perm (l ++ r) ∧ 0 ≤ mass v l ∧ mass v l ≤ A - v s ∧
      mass v r ≤ B - v t ∧
      (A - v s - mass v l ≤ 0.4938 - 2*v t ∨ mass v r ≤ (H - v s - v t) / 2) := by
  have ha : 0 ≤ A - v s := by linarith [p.high,p.shi,p.thi]
  have hb : 0 ≤ B - v t := by linarith [p.low,p.thi]
  cases xs with
  | nil =>
    exact ⟨[],[],List.Perm.nil,by simp,by rw [mass_nil]; exact ha,by rw [mass_nil]; exact hb,Or.inr (by
      rw [mass_nil]
      linarith [p.gap])⟩
  | cons x xs =>
    have hx := p.pos 0
    have hc := p.second
    have hr := p.room
    rw [Room] at hr
    rw [term_head] at hx hc
    have hp : ∀ i, 0 ≤ term v xs i := fun i => by
      simpa only [term_next] using p.pos (i+1)
    by_cases hf : v x ≤ A - v s
    · have hsmall : ∀ i, 2 ≤ i → term v xs i ≤ 0.4938 - 2*v t := by
        intro i hi
        have h := p.mono (show 3 ≤ i+1 by omega)
        rw [term_next] at h
        linarith only [h,p.fourth,h₇,p.thi]
      obtain ⟨l,r,hpm,hl₀,hl,hr',hf'⟩ := greedy 2 (A:=A-v s-v x) (B:=B-v t)
        (hr.2.mono (by linarith)) (by linarith) hb hp hsmall
      refine ⟨x::l,r,hpm.cons x,?_,?_,hr',?_⟩
      · rw [mass_cons]; linarith
      · rw [mass_cons]; linarith
      rw [mass_cons,← sub_sub]
      refine hf'.imp_right fun h => h.trans ?_
      rw [acc_succ 1,acc_succ 0,acc_zero]
      have hm := p.mono (show 0 ≤ 1 by decide)
      have hm' := p.mono (show 1 ≤ 2 by decide)
      rw [term_head] at hm
      rw [term_next 0] at hc hm hm'
      rw [term_next 1] at hm'
      linarith
    have hsmall : ∀ i, 0 ≤ i → term v xs i ≤ 0.4938 - 2*v t := by
      intro i _
      have h := p.mono (show 1 ≤ i+1 by omega)
      rw [term_next i] at h
      linarith only [h,hc,hgap,hf,h₃]
    obtain ⟨l,r,hpm,hl₀,hl,hr',hf'⟩ := greedy 0 (A:=A-v s) (B:=B-v t-v x)
      (hr.2.mono (by linarith)) ha (by linarith [hr.1]) hp hsmall
    refine ⟨l,x::r,(hpm.cons x).trans List.perm_middle.symm,hl₀,hl,?_,?_⟩
    · rw [mass_cons]; linarith
    refine hf'.imp_right fun h => ?_
    rw [acc_zero] at h
    rw [mass_cons]
    linarith [hr.1]

end PM.Extra

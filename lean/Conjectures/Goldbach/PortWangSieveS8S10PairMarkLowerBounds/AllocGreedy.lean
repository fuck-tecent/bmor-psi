import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Allocation

/-! Adapted from PortWangSieveSbbSameBandPairLowerPremise, by the Goldbach-Proofs contributors.
Split a sequence by placing each label on the left when possible.
Retain the first affordable right label, together with a short initial
segment of subsequent right labels if necessary.

Uses the allocation lemmas of PortWangSieveS1BaseCountLowerPremise/
Allocation.lean, goldbach-proofs at 5612b251809fbc85ad69ce026046599dcc768c52
(Apache-2.0). -/

noncomputable section
namespace PM.Alloc
open WangS1.Split

variable {α : Type*} {v : α → ℝ} {x : α} {xs : List α} {A B b L : ℝ}

theorem perm_mass {ys : List α} (h : xs.Perm ys) (v : α → ℝ) :
    mass v xs = mass v ys := (h.map v).sum_eq

private theorem hit (hB : L ≤ B)
    (hs : b + 5 * L / 2 ≤ 0.2469) (hx : 0 ≤ v x)
    (hsmall : b + 1.5 * v x ≤ 0.2469)
    (hm : ∀ y ∈ xs, 0 ≤ v y ∧ v y ≤ v x)
    (hxs : v x + mass v xs ≤ B) :
    ∃ w d : List α, (x::xs).Perm (w ++ d) ∧
      2 * mass v w + mass v d ≤ 2*B - L ∧
      b + mass v d + v x / 2 ≤ 0.2469 := by
  by_cases hh : L ≤ v x
  · refine ⟨xs, [x], List.perm_append_comm (l₁ := [x]), ?_, ?_⟩
    · rw [mass_cons,mass_nil]; linarith
    · rw [mass_cons,mass_nil]; linarith
  obtain ⟨d,w,hperm,hd,hfull⟩ := small_prefix_aux (B := L - v x) hm hx (by linarith)
  rw [hperm, mass_append] at hxs
  refine ⟨w,x::d,?_,?_,?_⟩
  · rw [hperm,← List.cons_append]
    exact List.perm_append_comm
  · rw [mass_cons]
    rcases hfull with hfull|rfl
    · linarith
    · rw [mass_nil] at hxs ⊢
      linarith
  · rw [mass_cons]; linarith

structure Free (v : α → ℝ) (b L R : ℝ) (xs : List α) : Prop where
  room : Room v R xs
  pos : ∀ i : ℕ, 0 ≤ term v xs i
  mono : Antitone (term v xs)
  wide : ∀ i : ℕ, i < xs.length → 0.2469 < b + 1.5 * term v xs i →
    acc v xs i + 2 * term v xs i + L ≤ R

variable {R : ℝ}

private lemma term_next (i : ℕ) : term v (x::xs) (i+1) = term v xs i := by
  simp [term]

private lemma term_head : term v (x::xs) 0 = v x := by simp [term]

lemma Free.tail (p : Free v b L R (x::xs)) {R' : ℝ} (he : R' = R - v x) :
    Free v b L R' xs := by
  subst R'
  have hr := p.room
  rw [Room] at hr
  refine ⟨hr.2, fun i => by simpa only [term_next] using p.pos (i+1), ?_, ?_⟩
  · intro i j hij
    simpa only [term_next] using p.mono (Nat.succ_le_succ hij)
  · intro i hi hg
    have h := p.wide (i+1) (by simpa) (by rwa [term_next])
    rw [term_next,acc,List.take_succ_cons,mass_cons] at h
    unfold acc
    linarith

theorem Free.pack (p : Free v b L (A+B) xs)
    (ha : 0 ≤ A) (hb : L ≤ B) (hL : 0 ≤ L) (hs : b + 5*L/2 ≤ 0.2469) :
    ∃ l w d : List α, xs.Perm (l ++ w ++ d) ∧
      mass v l ≤ A ∧ mass v w + mass v d ≤ B ∧
      2*mass v w + mass v d ≤ 2*B - L ∧
      (d = [] ∨ b + mass v d + (A - mass v l)/2 ≤ 0.2469) := by
  induction xs generalizing A B with
  | nil =>
    refine ⟨[],[],[],List.Perm.nil,by simpa,?_,?_,Or.inl rfl⟩ <;>
      rw [mass_nil] <;> linarith
  | cons x xs ih =>
    have hx := p.pos 0
    rw [term_head] at hx
    by_cases hleft : v x ≤ A
    · obtain ⟨l,w,d,he,hl,hr,hd,hg⟩ := ih (A := A - v x) (B := B)
        (p.tail (by ring)) (by linarith) hb
      refine ⟨x::l,w,d,he.cons x,by rw [mass_cons]; linarith,hr,hd,?_⟩
      rw [mass_cons, ← sub_sub]
      exact hg
    by_cases hwide : 0.2469 < b + 1.5 * v x
    · have h := p.wide 0 (by simp) (by rwa [term_head])
      rw [acc_zero, term_head] at h
      obtain ⟨l,w,d,he,hl,hr,hd,hg⟩ := ih (A := A) (B := B - v x)
        (p.tail (by ring)) ha (by linarith)
      refine ⟨l,x::w,d,?_,hl,by rw [mass_cons]; linarith,by rw [mass_cons]; linarith,hg⟩
      rw [List.append_assoc] at he
      rw [List.append_assoc,List.cons_append]
      exact (he.cons x).trans List.perm_middle.symm
    have hr := p.room
    rw [Room] at hr
    obtain ⟨l,r,he,hl,hr'⟩ := Room.pack
      (hr.2.mono (show _ ≤ A + (B - v x) by linarith)) ha (by linarith [hr.1])
    have hmr : ∀ y ∈ r, 0 ≤ v y ∧ v y ≤ v x := by
      intro y hy
      have hmem : y ∈ xs := he.mem_iff.mpr (List.mem_append_right l hy)
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hmem
      have hm := p.mono (show 0 ≤ i+1 by omega)
      have hn := p.pos (i+1)
      rw [term_head, term_next, term_eq hi, e] at hm
      rw [term_next, term_eq hi, e] at hn
      exact ⟨hn,hm⟩
    obtain ⟨w,d,hep,hd,hg⟩ := hit hb hs hx (le_of_not_gt hwide) hmr (by linarith)
    have hn : 0 ≤ mass v l := by
      unfold mass
      apply List.sum_nonneg
      intro u hu
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
      have hmem : y ∈ xs := he.mem_iff.mpr (List.mem_append_left r hy)
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hmem
      simpa only [term_next,term_eq hi,e] using p.pos (i+1)
    have heq := perm_mass hep v
    rw [mass_cons,mass_append] at heq
    refine ⟨l,w,d,?_,hl,by linarith,hd,Or.inr (by linarith)⟩
    rw [List.append_assoc]
    exact (he.cons x).trans (List.perm_middle.symm.trans (hep.append_left l))

end PM.Alloc
end

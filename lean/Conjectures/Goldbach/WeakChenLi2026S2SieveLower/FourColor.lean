import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.RosserAllocation

/-!
The four-color packing argument uses the initial sums of
PortWangSieveS1BaseCountLowerPremise/Allocation.lean and label data from
RoughSemiprimeJointTenth/RosserAllocation.lean, goldbach-proofs
535756d182695a46dcc52db63def774131db933d, Apache-2.0.
A marked letter can be followed by any smaller letter. It therefore suffices
to check the pair of equal letters when the greedy bound loses its slack.
-/

open WangS1.Split (acc acc_succ term_fin mass mass_nil mass_cons mass_append)
noncomputable section
namespace Wang2.Sort

variable {α : Type*} {v : α → ℝ} {xs : List α} {x y : α} {A B h K : ℝ}

private lemma perm_mass {ys : List α} (e : xs.Perm ys) :
    mass v xs = mass v ys := (e.map v).sum_eq

private lemma extract (hx : x ∈ xs) :
    ∃ ys, xs.Perm (x :: ys) ∧ mass v xs = v x + mass v ys := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hx
  exact ⟨l ++ r,List.perm_middle,by rw [mass_append,mass_append,mass_cons];ring⟩

/-- A virtual copy of the latest mark may be decreased without losing the color bounds. -/
theorem Color.decrease (p : Color v (xs ++ [x]) A B h K) (hy : v y ≤ v x) :
    Color v (xs ++ [y]) A B h K := by
  obtain ⟨l,a,b,c,hp,hl,hr,hd,hg⟩ := p
  have h₁ : (x :: xs).Perm (l ++ a ++ b ++ c) :=
    (List.perm_append_comm (l₁ := [x])).trans hp
  have h₂ : x ∈ l ++ a ++ b ++ c := h₁.mem_iff.mp List.mem_cons_self
  simp only [List.mem_append] at h₂
  have h₀ : (xs ++ [y]).Perm (y :: xs) := List.perm_append_comm
  rcases h₂ with ((hx|hx)|hx)|hx
  · obtain ⟨s,hs,he⟩ := extract (v:=v) hx
    have e : xs.Perm (s ++ a ++ b ++ c) :=
      (h₁.trans (((hs.append_right a).append_right b).append_right c)).cons_inv
    exact ⟨y::s,a,b,c,h₀.trans (e.cons _),by rw [mass_cons];linarith,hr,hd,hg⟩
  · obtain ⟨s,hs,he⟩ := extract (v:=v) hx
    have e₁ : (l ++ a).Perm (x :: (l ++ s)) :=
      (hs.append_left l).trans List.perm_middle
    have e : xs.Perm (l ++ s ++ b ++ c) :=
      (h₁.trans ((e₁.append_right b).append_right c)).cons_inv
    refine ⟨l,y::s,b,c,?_,hl,by rw [mass_cons];linarith,hd,by rw [mass_cons];linarith⟩
    exact (h₀.trans (e.cons y)).trans
      ((List.perm_middle.symm.append_right b).append_right c)
  · obtain ⟨s,hs,he⟩ := extract (v:=v) hx
    have e₁ : (l ++ a ++ b).Perm (x :: (l ++ a ++ s)) :=
      (hs.append_left _).trans List.perm_middle
    have e : xs.Perm (l ++ a ++ s ++ c) :=
      (h₁.trans (e₁.append_right c)).cons_inv
    refine ⟨l,a,y::s,c,?_,hl,by rw [mass_cons];linarith,by rw [mass_cons];linarith,
      by rw [mass_cons];linarith⟩
    exact (h₀.trans (e.cons y)).trans (List.perm_middle.symm.append_right c)
  · obtain ⟨s,hs,he⟩ := extract (v:=v) hx
    have e : xs.Perm (l ++ a ++ b ++ s) :=
      (h₁.trans ((hs.append_left _).trans List.perm_middle)).cons_inv
    refine ⟨l,a,b,y::s,?_,hl,by rw [mass_cons];linarith,by rw [mass_cons];linarith,
      by rw [mass_cons];linarith⟩
    exact (h₀.trans (e.cons y)).trans List.perm_middle.symm

/-- First try the left color. Otherwise assign as many spectral copies as fit. -/
theorem Color.step (p : Color v xs A B h K)
    (hs : mass v xs + 2 * v x ≤ A+B)
    (he : v x - (K-h) ≤ 2 * (A+B - mass v xs - 2 * v x)) :
    Color v (xs ++ [x]) A B h K := by
  obtain ⟨l,a,b,c,hp,hl,hr,hd,hg⟩ := p
  have e : (xs ++ [x]).Perm (x :: (l ++ a ++ b ++ c)) :=
    (List.perm_append_comm (l₂ := [x])).trans (hp.cons x)
  have ht := perm_mass (v:=v) hp
  simp only [mass_append] at ht
  by_cases hf : v x + mass v l ≤ A
  · exact ⟨x::l,a,b,c,e,by rw [mass_cons];exact hf,hr,hd,hg⟩
  by_cases h₂ : mass v b + 2 * (v x + mass v c) ≤ K
  · exact ⟨l,a,b,x::c,e.trans List.perm_middle.symm,hl,by rw [mass_cons];linarith,
      by rw [mass_cons];exact h₂,by rw [mass_cons];linarith⟩
  by_cases h₁ : v x + mass v b + 2 * mass v c ≤ K
  · exact ⟨l,a,x::b,c,e.trans (List.perm_middle.symm.append_right c),hl,
      by rw [mass_cons];linarith,by rw [mass_cons];exact h₁,by rw [mass_cons];linarith⟩
  exact ⟨l,x::a,b,c,e.trans ((List.perm_middle.symm.append_right b).append_right c),
    hl,by rw [mass_cons];linarith,hd,by rw [mass_cons];linarith⟩

private lemma take_next {r : ℕ} (i : Fin r) :
    (List.finRange r).take (i.val+1) = (List.finRange r).take i.val ++ [i] := by
  rw [List.take_succ_eq_append_getElem (by simp),List.getElem_finRange]
  rfl

/-- The only additional checks are at the narrow ends of the marked segments.
They use the existing index twice, even when the list contains it only once. -/
theorem color_fin {r : ℕ} {u : Bool} {v : Fin r → ℝ} {θ A B h K : ℝ}
    (p : Profile v θ u) (hθ : 51/100 ≤ θ) (hs : A+B = θ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : h ≤ 2*B) (hk : 0 ≤ K) (hg : h ≤ K)
    (hvirt : ∀ i : Fin r, marked u i.val →
      2 * (θ - acc v (List.finRange r) i.val - 3 * v i) < v i - (K-h) →
      Color v ((List.finRange r).take i.val ++ [i,i]) A B h K) :
    Color v (List.finRange r) A B h K := by
  suffices hp : ∀ m : ℕ, m ≤ r → Color v ((List.finRange r).take m) A B h K by
    have hh := hp r le_rfl
    rwa [List.take_of_length_le (by simp : (List.finRange r).length ≤ r)] at hh
  intro m hm
  induction m with
  | zero =>
    exact ⟨[],[],[],[],by simp,by simpa,by simpa,by simpa,by simpa⟩
  | succ i ih =>
    let j : Fin r := ⟨i,hm⟩
    change Color v ((List.finRange r).take (j.val+1)) _ _ _ _
    rw [take_next j]
    have hp := ih (by omega)
    have hsq := (p.square j).trans_eq hs.symm
    by_cases hx : v j - (K-h) ≤ 2*(A+B - acc v (List.finRange r) i - 2 * v j)
    · exact hp.step hsq hx
    by_cases hmark : marked u i
    · exact (hx (by
        have hu : acc v (List.finRange r) i + 3 * v j ≤ θ := p.cube j hmark
        linarith [p.pos j])).elim
    cases i with
    | zero =>
      rw [WangS1.Split.acc_zero] at hx
      exact (hx (by linarith [p.cap j])).elim
    | succ i =>
      let t : Fin r := ⟨i,by omega⟩
      have hle : v j ≤ v t := p.mono (show t ≤ j from Nat.le_succ i)
      rw [acc_succ,term_fin t.isLt] at hx
      have he := hvirt t (JointTenth.Sort.prior_marked hmark) (by
        change 2 * (θ - acc v (List.finRange r) i - 3 * v t) < _
        change ¬ v j - _ ≤ 2 * (A+B - (acc _ _ i + v t) - 2 * v j) at hx
        linarith)
      have hi : Color v ((List.finRange r).take (t.val+1) ++ [t]) A B h K := by
        rw [take_next, List.append_assoc]
        exact he
      exact hi.decrease hle

end Wang2.Sort
end

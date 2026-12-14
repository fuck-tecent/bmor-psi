import Conjectures.Erdos.Ms19PortraitGap.Places

/-!
Replace a positive tail by a marked negative predecessor of the cycle.
For a pure cycle keep the initial point. This convention counts no extra
branch when the tail has length one.
-/

namespace Portrait

def Long (D m n : ℕ) : Prop :=
  1 ≤ n ∧ (2*D+2 ≤ n ∨ 2*D+3+(if n=2 then 1 else 0) ≤ m+n)

structure Length (D t n : ℕ) : Prop where
  pos : 1 ≤ D
  per : 1 ≤ n
  short : n ≤ 2 → 2*D+1 ≤ t
  long : 3 ≤ n → 2*D+2 ≤ n+t

theorem length_of_long {D m n : ℕ} (hD : 1 ≤ D) (h : Long D m n) :
    Length D (m-1) n := by
  unfold Long at h
  exact ⟨hD,h.1,by split_ifs at h <;> omega,by split_ifs at h <;> omega⟩

variable {K : Type} [Field K] {c z p : K} {D m t n : ℕ}

structure Marked (c z p : K) (t n : ℕ) : Prop where
  pos : 0 < n
  ret : it c p n = p
  distinct : Set.InjOn (it c p) (Set.Iio n)
  tail : (t = 0 ∧ z = p) ∨ it c z t = -p
  bounded : Bounded c z

theorem Marked.cycleBound (h : Marked c z p t n) : Bounded c p :=
  ⟨0,n,h.pos,by simpa using h.ret⟩

lemma cycle_of_exact (hn : 0 < n) (he : it c z (m+n) = it c z m)
    (hi : Set.InjOn (it c z) (Set.Iio (m+n))) :
    ∃ p : K, Marked c z p (m-1) n := by
  have hb : Bounded c z := ⟨m,n,hn,he⟩
  cases m with
  | zero =>
    exact ⟨z,hn,by simpa using he,by simpa using hi,Or.inl ⟨rfl,rfl⟩,hb⟩
  | succ m =>
    let p := it c z (m+n)
    have hsq : p^2 = (it c z m)^2 := by
      rw [show m+1+n=m+n+1 by omega,it_succ,it_succ] at he
      exact add_right_cancel he
    have hne : p ≠ it c z m := fun h => (show m+n ≠ m by omega)
      (hi (Set.mem_Iio.mpr (by omega : m+n < m+1+n)) (Set.mem_Iio.mpr (by omega : m < m+1+n)) h)
    have hp := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left hne
    have step (i : ℕ) : it c p (i+1) = it c z (i+(m+1)) := by
      rw [it_add, it_add c z i (m+1)]
      have e : it c p 1 = it c z (m+1) := by rw [it_succ,it_zero,it_succ,hsq]
      rw [e]
    have cyc : it c p n = p := by
      convert step (n-1) using 1
      · rw [Nat.sub_add_cancel hn]
      · exact congrArg (it c z) (by omega : m+n = n-1+(m+1))
    have h1 : Set.InjOn (fun i => it c p (i+1)) (Set.Iio n) := by
      intro i hi' j hj' e
      dsimp only at e
      rw [step,step] at e
      simp only [Set.mem_Iio] at hi' hj'
      exact Nat.add_right_cancel (hi (Set.mem_Iio.mpr (by omega))
        (Set.mem_Iio.mpr (by omega)) e)
    have h2 : Set.InjOn (it c p) (Set.Iio n) := by
      intro i hi' j hj' e
      apply h1 hi' hj'
      dsimp only
      rw [it_succ,it_succ,e]
    exact ⟨p,hn,cyc,h2,Or.inr (by rw [Nat.succ_sub_one,hp,neg_neg]),hb⟩

lemma Marked.lift {L : Type} [Field L] (f : L →+* K) {c z p : L}
    (h : Marked (f c) (f z) (f p) t n) :
    Marked c z p t n := by
  have tr {v : L} {i j : ℕ} (e : it (f c) (f v) i = it (f c) (f v) j) :
      it c v i = it c v j := f.injective (by rw [it_map,it_map,e])
  refine ⟨h.pos,f.injective (by rw [it_map,h.ret]),?_,?_,?_⟩
  · intro i a j b he
    exact h.distinct a b (by rw [← it_map,← it_map,he])
  · rcases h.tail with ⟨a,b⟩|e
    · exact Or.inl ⟨a,f.injective b⟩
    · exact Or.inr (f.injective (by rw [it_map,map_neg,e]))
  · obtain ⟨i,j,hj,e⟩ := h.bounded
    exact ⟨i,j,hj,tr e⟩

end Portrait

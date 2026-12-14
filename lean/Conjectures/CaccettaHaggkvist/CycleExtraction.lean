import Mathlib

theorem Conjectures.CaccettaHaggkvist.CycleExtraction : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let CycleFree : Rel → Prop := fun A => ∀ m, 2 ≤ m → m ≤ k → ¬ Cycle A m
    let Marked : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f 1 = v ∧ f m = u ∧ (∀ i < m, A (f i) (f (i+1))) ∧ Set.InjOn f (Set.Iio m)
    (∀ A, (∀ i, ¬ A i i) → (Avoid A ↔ CycleFree A) ∧ ∀ u v m, A u v → Walk A m v u → ∃ l, 2 ≤ l ∧ l ≤ m+1 ∧ Marked A l u v ∧ Cycle A l)) := by
  classical
  intro k V _ _ Rel Walk Cycle Avoid CycleFree Marked A loop
  have extract (u v : V) (m : ℕ) (edge : A u v) (ret : Walk A m v u) :
      ∃ l, 2 ≤ l ∧ l ≤ m+1 ∧ Marked A l u v ∧ Cycle A l := by
    have existsWalk : ∃ n, Walk A n v u := ⟨m,ret⟩
    let n := Nat.find existsWalk
    have le : n ≤ m := Nat.find_min' existsWalk ret
    obtain ⟨g,g0,gn,step⟩ := (show Walk A n v u from Nat.find_spec existsWalk)
    have pos : 0 < n := by
      by_contra! h
      have same : v = u := g0.symm.trans ((congrArg g (Nat.eq_zero_of_le_zero h).symm).trans gn)
      exact loop u (same ▸ edge)
    -- A repeated vertex lets us splice out a positive-length segment.
    have sep (a b : ℕ) (lt : a < b) (hb : b ≤ n) (eq : g a = g b) : False := by
      let d := b - a
      have hd : 0 < d := by dsimp [d]; omega
      have cut : a + d = b := by dsimp [d]; omega
      apply Nat.find_min existsWalk (show n - d < n by omega)
      let h := fun t => if t < a then g t else g (t+d)
      have left (t) (ht : t ≤ a) : h t = g t := by
        rcases ht.eq_or_lt with rfl|ht
        · simp [h,cut,eq]
        · simp [h,ht]
      have right (t) (ht : a ≤ t) : h t = g (t+d) := by simp [h,not_lt.mpr ht]
      refine ⟨h,(left 0 (Nat.zero_le _)).trans g0,?_,?_⟩
      · rw [right _ (by omega),Nat.sub_add_cancel (by omega),gn]
      · intro t ht
        by_cases before : t < a
        · rw [left t before.le,left (t+1) before]
          exact step t (by omega)
        · rw [right t (by omega),right (t+1) (by omega),show t+1+d = t+d+1 by omega]
          exact step (t+d) (by omega)
    have inj (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) (e : g a = g b) : a = b := by
      rcases lt_trichotomy a b with h|h|h
      · exact (sep _ _ h hb e).elim
      · exact h
      · exact (sep _ _ h ha e.symm).elim
    let f : ℕ → V := fun t => Nat.casesOn t u g
    have last : f (n+1) = f 0 := gn
    have steps (i) (hi : i < n+1) : A (f i) (f (i+1)) := by
      cases i with
      | zero => exact (show A u (g 0) by rw [g0]; exact edge)
      | succ t => exact step t (by omega)
    have simple : Set.InjOn f (Set.Iio (n+1)) := by
      intro i hi j hj e
      change i < n+1 at hi
      change j < n+1 at hj
      cases i <;> cases j
      · rfl
      · rename_i b
        have eq := inj n b le_rfl (by omega) (gn.trans e)
        omega
      · rename_i a
        have eq := inj a n (by omega) le_rfl (e.trans gn.symm)
        omega
      · rename_i a b
        exact congrArg Nat.succ (inj a b (by omega) (by omega) e)
    refine ⟨n+1,by omega,by omega,⟨f,rfl,g0,gn,steps,simple⟩,fun i => f i.val,?_,?_⟩
    · intro i j e
      exact Fin.ext (simple i.isLt j.isLt e)
    · intro i
      change A (f i.val) (f ((i.val+1) % (n+1)))
      have h := steps i.val i.isLt
      by_cases b : i.val+1 < n+1
      · rw [Nat.mod_eq_of_lt b]
        exact h
      · have p : i.val+1 = n+1 := by omega
        rw [p,last] at h
        rw [p,Nat.mod_self]
        exact h
  refine ⟨⟨?_,?_⟩,extract⟩
  · rintro avoid m lo hi ⟨f,_,step⟩
    have pos : 0 < m := by omega
    let idx := fun t => (⟨t % m,Nat.mod_lt _ pos⟩ : Fin m)
    refine avoid (f (idx 0)) m pos hi ⟨fun t => f (idx t),rfl,?_,?_⟩
    · exact congrArg f (show idx m = idx 0 by apply Fin.ext; simp [idx])
    · intro i _
      have e := step (idx i)
      have same : (⟨((idx i).val+1) % m,Nat.mod_lt _ pos⟩ : Fin m) = idx (i+1) :=
        Fin.ext (Nat.mod_add_mod i m 1)
      rw [same] at e
      exact e
  · rintro free x m pos hi ⟨g,g0,gm,step⟩
    have ret : Walk A (m-1) (g 1) (g 0) := by
      refine ⟨fun t => g (t+1),rfl,?_,fun i h => step (i+1) (by omega)⟩
      exact (congrArg g (show m-1+1 = m by omega)).trans (gm.trans g0.symm)
    obtain ⟨l,lo,le,_,cycle⟩ := extract _ _ _ (step 0 pos) ret
    exact free l lo (by omega) cycle

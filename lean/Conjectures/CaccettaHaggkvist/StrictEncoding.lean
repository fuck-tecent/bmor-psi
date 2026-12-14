import Mathlib
private theorem CHCeil.cycle : (by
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

private theorem CHAmp.project : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Clone : Type := V × Fin (k+1)
    let Lex : Rel → Clone → Clone → Prop := fun A p q => A p.1 q.1 ∨ (p.1 = q.1 ∧ q.2.val = (p.2.val + 1) % (k+1))
    let CloneWalk : Rel → ℕ → Clone → Clone → Prop := fun A m u v => ∃ f : ℕ → Clone, f 0 = u ∧ f m = v ∧ ∀ i < m, Lex A (f i) (f (i+1))
    (∀ A m u v, CloneWalk A m u v → ((u.1 = v.1 ∧ v.2.val = (u.2.val + m) % (k+1)) ∨ ∃ l, 0 < l ∧ l ≤ m ∧ Walk A l u.1 v.1))) := by
  classical
  intro k V _ _ Rel Walk Clone Lex CloneWalk A m u v
  rintro ⟨f,rfl,rfl,step⟩
  induction m with
  | zero =>
    exact Or.inl ⟨rfl,(Nat.mod_eq_of_lt (f 0).2.isLt).symm⟩
  | succ m ih =>
    have prev := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    rcases step m (Nat.lt_succ_self _) with arc|⟨same,next⟩
    · right
      rcases prev with ⟨eq,_⟩ | ⟨l,pos,le,g,hg,last,steps⟩
      · let g := fun t : ℕ => if t = 0 then (f 0).1 else (f (m+1)).1
        refine ⟨1,by decide,by omega,g,rfl,rfl,?_⟩
        intro i hi
        have e : A (f 0).1 (f (m+1)).1 := by rw [eq]; exact arc
        have : i = 0 := by omega
        subst i
        exact e
      · let h := fun t => if t ≤ l then g t else (f (m+1)).1
        refine ⟨l+1,by omega,by omega,h,by simp [h,hg],by simp [h],?_⟩
        intro t ht
        rcases (Nat.le_of_lt_succ ht).eq_or_lt with rfl|lt
        · simpa [h,last] using arc
        · simpa [h,lt.le,show t+1 ≤ l from lt] using steps t lt
    · rcases prev with ⟨eq,idx⟩ | ⟨l,pos,le,walk⟩
      · left
        refine ⟨eq.trans same,?_⟩
        rw [next,idx,Nat.mod_add_mod,Nat.add_assoc]
      · right
        exact ⟨l,pos,by omega,by rw [← same]; exact walk⟩

private theorem CHEnc.amplify : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Clone : Type := V × Fin (k+1)
    let Lex : Rel → Clone → Clone → Prop := fun A p q => A p.1 q.1 ∨ (p.1 = q.1 ∧ q.2.val = (p.2.val + 1) % (k+1))
    let CloneWalk : Rel → ℕ → Clone → Clone → Prop := fun A m u v => ∃ f : ℕ → Clone, f 0 = u ∧ f m = v ∧ ∀ i < m, Lex A (f i) (f (i+1))
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    (2 ≤ k → ∀ A r, Prem A r → Fintype.card V ≤ k*r → Avoid A → (∀ p m, 0 < m → m ≤ k → ¬ CloneWalk A m p p) ∧ ∀ p, Fintype.card Clone < k * (Finset.univ.filter (Lex A p)).card)) := by
  classical
  intro k V _ _ Rel Out Walk Avoid Clone Lex CloneWalk Prem hk A r prem nr avoid
  constructor
  · intro p m hm bound walk
    rcases CHAmp.project k V A m p p walk with ⟨_,e⟩ | ⟨l,hl,hb,h⟩
    · have lim := p.2.isLt
      by_cases lt : p.2.val + m < k+1
      · rw [Nat.mod_eq_of_lt lt] at e
        omega
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
        omega
    · exact avoid _ _ hl (hb.trans bound) h
  · intro p
    let X := (Out A p.1) ×ˢ (Finset.univ : Finset (Fin (k+1)))
    let q : Clone := (p.1,⟨(p.2.val+1)%(k+1),Nat.mod_lt _ (by omega)⟩)
    have fresh : q ∉ X :=
      fun h => prem.2.1 _ (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
    have inc : insert q X ⊆ Finset.univ.filter (Lex A p) := by
      intro t ht
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases Finset.mem_insert.mp ht with rfl | h
      · exact Or.inr ⟨rfl,rfl⟩
      · exact Or.inl (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
    have deg := Finset.card_le_card inc
    rw [Finset.card_insert_of_notMem fresh] at deg
    have count : X.card = (Out A p.1).card * (k+1) := by
      unfold X
      rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
    have total : Fintype.card Clone = Fintype.card V * (k+1) := by
      rw [Fintype.card_prod,Fintype.card_fin]
    rw [total]
    calc
      _ ≤ k * r * (k+1) := Nat.mul_le_mul_right _ nr
      _ ≤ k * X.card := by
        rw [count,Nat.mul_assoc]
        exact Nat.mul_le_mul_left k (Nat.mul_le_mul_right _ (prem.2.2 _))
      _ < _ := Nat.mul_lt_mul_of_pos_left deg (by omega)

theorem Conjectures.CaccettaHaggkvist.StrictEncoding : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let Target : Rel → ℕ → Prop := fun A r => ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
    (∀ A r, Prem A r → k = (Fintype.card V + r - 1) / r → ¬ Target A r → 2 ≤ k ∧ (∃ (V : Type) (inst : Fintype V) (_ : Nonempty V),
    letI := inst
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Strict : Rel → Vec → Prop := fun A z => (∀ i, 0 < z i) ∧ ∀ i, 0 < Act A z i
    let Bad : Rel → Prop := fun A => Avoid A ∧ ∃ z, Strict A z
    (∃ B, Bad B)))) := by
  classical
  intro k V _ _ Rel Out Cycle Prem Target A r prem eq fail
  obtain ⟨i⟩ := (inferInstance : Nonempty V)
  have out : i ∉ Out A i := fun h => prem.2.1 i (Finset.mem_filter.mp h).2
  have small := lt_of_le_of_lt (prem.2.2 i) (Finset.card_lt_univ_of_notMem out)
  have hk : 2 ≤ k := by
    rw [eq,Nat.le_div_iff_mul_le prem.1]
    omega
  have nr : Fintype.card V ≤ k * r := by
    have h := Nat.lt_div_mul_add (a := Fintype.card V + r - 1) prem.1
    rw [← eq] at h
    omega
  have avoid := (CHCeil.cycle k V A prem.2.1).1.mpr (fun m hm le c =>
    fail ⟨m,hm,le.trans_eq eq,c⟩)
  obtain ⟨stop,gap⟩ := CHEnc.amplify k V hk A r prem nr avoid
  let W := V × Fin (k+1)
  let B := fun p q : W =>
    A p.1 q.1 ∨ (p.1 = q.1 ∧ q.2.val = (p.2.val+1)%(k+1))
  refine ⟨hk,W,inferInstance,inferInstance,B,stop,fun _ => 1,fun _ => zero_lt_one,?_⟩
  intro p
  apply sub_pos.mpr
  have h := gap p
  dsimp only at h ⊢
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  norm_cast
  refine h.trans_le (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro q hq
  simpa only [Finset.mem_filter,B] using hq

import Mathlib
private theorem EdgeReturn.visibleCriterion : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Within : Rel → V → V → ℕ → Prop := fun A u v m => ∃ i ≤ m, Walk A i u v
    let AddArc : Rel → V → V → Rel := fun A i j v w => A v w ∨ (v=i ∧ w=j)
    let Sat : Rel → Prop := fun A => ∀ i j, ¬ A i j → ¬ Avoid (AddArc A i j)
    let Visible : Rel → Prop := fun A => ∀ u v, ¬ A v u → Within A u v (k-1)
    (2 ≤ k → ∀ A, Avoid A → (Sat A ↔ Visible A))) := by
  classical
  intro k V _ _ Rel Walk Avoid Within AddArc Sat Visible hk A avoid
  constructor
  · intro sat u v missing
    have fail := sat v u missing
    unfold Avoid at fail
    push Not at fail
    obtain ⟨x,n,pos,hi,f,start,last,step⟩ := fail
    let S := (Finset.range n).filter (fun t => ¬ A (f t) (f (t+1)))
    have mem (t) : t ∈ S ↔ t < n ∧ ¬ A (f t) (f (t+1)) := by simp [S]
    have ex : S.Nonempty := by
      by_contra empty
      apply avoid x n pos hi
      refine ⟨f,start,last,?_⟩
      intro t ht
      by_contra bad
      exact empty ⟨t,(mem _).mpr ⟨ht,bad⟩⟩
    let a := S.min' ex
    let b := S.max' ex
    have ab : a ≤ b := Finset.min'_le_max' S ex
    have ha := (mem a).mp (S.min'_mem ex)
    have hb := (mem b).mp (S.max'_mem ex)
    have av : f a = v := ((step a ha.1).resolve_left ha.2).1
    have bu : f (b+1) = u := ((step b hb.1).resolve_left hb.2).2
    -- Join the path after the last new arc to the path before the first.
    let d := n - (b+1)
    have len : b+1+d = n := by dsimp [d]; omega
    let g := fun t => if t < d then f (b+1+t) else f (t-d)
    have left (t) (h : t ≤ d) : g t = f (b+1+t) := by
      rcases h.eq_or_lt with rfl|h
      · simp [g,len,start,last]
      · simp [g,h]
    have right (t) (h : d ≤ t) : g t = f (t-d) := by simp [g,not_lt.mpr h]
    refine ⟨d+a,by omega,g,(left 0 (Nat.zero_le _)).trans bu,?_,?_⟩
    · rw [right _ (by omega),Nat.add_sub_cancel_left,av]
    · intro t ht
      by_cases h : t < d
      · rw [left t h.le,left (t+1) h,← Nat.add_assoc]
        by_contra bad
        have hm : b+1+t ∈ S := (mem _).mpr ⟨by omega,bad⟩
        have : b+1+t ≤ b := S.le_max' _ hm
        omega
      · rw [right _ (by omega),right _ (by omega),show t+1-d = t-d+1 by omega]
        by_contra bad
        have hm : t-d ∈ S := (mem _).mpr ⟨by omega,bad⟩
        have : a ≤ t-d := S.min'_le _ hm
        omega
  · intro visible i j missing safe
    obtain ⟨n,le,f,start,last,step⟩ := visible j i missing
    let g : ℕ → V := fun t => Nat.casesOn t i f
    apply safe i (n+1) (by omega) (by omega)
    refine ⟨g,rfl,last,?_⟩
    intro t ht
    cases t with
    | zero => exact Or.inr ⟨rfl,start⟩
    | succ t => exact Or.inl (step t (by omega))

private theorem CHProf.split : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let AddArc : Rel → V → V → Rel := fun A i j v w => A v w ∨ (v=i ∧ w=j)
    let Sat : Rel → Prop := fun A => ∀ i j, ¬ A i j → ¬ Avoid (AddArc A i j)
    let Anti : Rel → Prop := fun A => ∀ i j, i ≠ j → ∃ v, A i v ∧ ¬ A j v
    let Split : Rel → Prop := fun A => ∀ u v, A u v → Lapse A v u k
    (2 ≤ k → ∀ A, Avoid A → Sat A → Anti A → Split A)) := by
  classical
  intro k V _ _ Rel Walk Avoid Lapse AddArc Sat Anti Split hk A avoid sat anti u v uv
  have prepend (a b c : V) (n : ℕ) (e : A a b) (walk : Walk A n b c) :
      Walk A (n+1) a c := by
    obtain ⟨f,start,last,step⟩ := walk
    let g : ℕ → V := fun t => Nat.casesOn t a f
    refine ⟨g,rfl,last,?_⟩
    intro t ht
    cases t with
    | zero => exact (show A a (f 0) by rw [start]; exact e)
    | succ t => exact step t (by omega)
  have shortest (n) (lt : n < k) (walk : Walk A n v u) : False :=
    avoid u (n+1) (by omega) lt (prepend _ _ _ n uv walk)
  have ne : v ≠ u := by
    intro same
    apply avoid u 1 (by decide) (by omega)
    exact ⟨fun _ => u,rfl,rfl,fun _ _ => (show A u u by rwa [same] at uv)⟩
  obtain ⟨w,vw,miss⟩ := anti v u ne
  have visible := (EdgeReturn.visibleCriterion k V hk A avoid).mp sat
  obtain ⟨n,bound,path⟩ := visible w u miss
  have walk := prepend _ _ _ n vw path
  have eq : n+1 = k := by
    have ge := le_of_not_gt fun h => shortest (n+1) h walk
    omega
  exact ⟨eq ▸ walk, shortest⟩

private theorem CHProf.anti : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Table : Type := V → V → ℚ
    let Right : Rel → Table → Prop := fun A C => ∀ i j, Act A (fun t => C t j) i = if i = j then 1 else 0
    let Left : Rel → Table → Prop := fun A C => ∀ i j, Act (Rev A) (C i) j = if i = j then 1 else 0
    let Inverse : Rel → Table → Prop := fun A C => Right A C ∧ Left A C ∧ ∀ i j, 0 ≤ C i j
    let Anti : Rel → Prop := fun A => ∀ i j, i ≠ j → ∃ v, A i v ∧ ¬ A j v
    (∀ A C, Inverse A C → Anti A ∧ Anti (Rev A))) := by
  classical
  intro k V _ _
  dsimp only
  rintro A C ⟨hr,hl,nn⟩
  have separate (P Q : V → Prop) (z : V → ℚ) (hz : ∀ v, 0 ≤ z v)
      (one : (k : ℚ) * (∑ v with P v, z v) - ∑ v, z v = 1)
      (zero : (k : ℚ) * (∑ v with Q v, z v) - ∑ v, z v = 0) :
      ∃ v, P v ∧ ¬ Q v := by
    by_contra! h
    have sub : Finset.univ.filter P ⊆ Finset.univ.filter Q := by
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h v (Finset.mem_filter.mp hv).2⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := z) sub (fun v _ _ => hz v)
    have impossible : (1 : ℚ) ≤ 0 := by
      rw [← one,← zero]
      exact sub_le_sub (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg k)) le_rfl
    exact (not_le.mpr zero_lt_one) impossible
  constructor
  · intro i j ne
    exact separate (A i) (A j) (fun v => C v i) (fun v => nn v i)
      (by simpa using hr i i) (by simpa [ne.symm] using hr j i)
  · intro i j ne
    exact separate (fun v => A v i) (fun v => A v j) (C i) (nn i)
      (by simpa using hl i i) (by simpa [ne] using hl i j)

private theorem CHProf.gaps : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let AddArc : Rel → V → V → Rel := fun A i j v w => A v w ∨ (v=i ∧ w=j)
    let Sat : Rel → Prop := fun A => ∀ i j, ¬ A i j → ¬ Avoid (AddArc A i j)
    (2 ≤ k → ∀ A, Avoid A → Sat A → ∀ u v, u ≠ v → ¬ A u v → ¬ A v u → ∃ i j, Lapse A u v i ∧ Lapse A v u j ∧ 2 ≤ i ∧ 2 ≤ j ∧ i < k ∧ j < k ∧ k < i+j)) := by
  classical
  intro k V _ _ Rel Walk Avoid Lapse AddArc Sat hk A avoid sat u v ne ab ba
  have vis := (EdgeReturn.visibleCriterion k V hk A avoid).mp sat
  have shortest (x y) (diff : x ≠ y) (xy : ¬ A x y) (yx : ¬ A y x) :
      ∃ l, Lapse A x y l ∧ 2 ≤ l ∧ l < k := by
    obtain ⟨n,hn,p⟩ := vis x y yx
    have ex : ∃ t, Walk A t x y := ⟨n,p⟩
    let l := Nat.find ex
    have path : Walk A l x y := Nat.find_spec ex
    have le : l ≤ n := Nat.find_min' ex p
    refine ⟨l,⟨path,fun _ h => Nat.find_min ex h⟩,?_,by omega⟩
    obtain ⟨f,start,last,step⟩ := path
    by_contra! bad
    rcases show l = 0 ∨ l = 1 by omega with h|h
    · rw [h] at last
      exact diff (start.symm.trans last)
    · rw [h] at last
      exact xy (by rw [← start,← last]; exact step 0 (by omega))
  obtain ⟨d,pd',dl,dh⟩ := shortest u v ne ab ba
  obtain ⟨m,gm',ml,mh⟩ := shortest v u ne.symm ba ab
  refine ⟨d,m,pd',gm',dl,ml,dh,mh,?_⟩
  obtain ⟨p,p0,pd,ps⟩ := pd'.1
  obtain ⟨g,g0,gm,gs⟩ := gm'.1
  have hd : 0 < d := by omega
  by_contra! small
  apply avoid u (d+m) (by omega) small
  refine ⟨fun t => if t < d then p t else g (t-d),by simpa [hd] using p0,
    by simp [gm],?_⟩
  intro t ht
  dsimp only
  by_cases lt : t < d
  · rw [ite_eq_left lt]
    by_cases e : t+1 < d
    · rw [ite_eq_left e]
      exact ps t lt
    · rw [ite_eq_right e,show t+1=d by omega,Nat.sub_self,g0,← pd]
      simpa only [show t+1=d by omega] using ps t lt
  · rw [ite_eq_right lt,ite_eq_right (show ¬ t+1 < d by omega),show t+1-d = t-d+1 by omega]
    exact gs (t-d) (by omega)

private theorem RingStep.segment : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Word : Rel → (ℕ → V) → Prop := fun A f => f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1))
    (2 ≤ k → ∀ A f, Avoid A → Word A f → Set.InjOn f (Set.Iio (k+1)) ∧ ∀ i < k+1, ∀ j < k+1, i ≠ j → Walk A (k+1-((j+k+1-i)%(k+1))) (f j) (f i))) := by
  classical
  intro k V _ _ Rel Walk Avoid Word hk A f avoid word
  obtain ⟨close,step⟩ := word
  have distinct (i j : ℕ) (lt : i < j) (hj : j < k+1) : f i ≠ f j := by
    intro e
    apply avoid (f i) (j-i) (by omega) (by omega)
    refine ⟨fun t => f (i+t),rfl,?_,fun t ht => step (i+t) (by omega)⟩
    exact (congrArg f (show i+(j-i) = j by omega)).trans e.symm
  constructor
  · intro i hi j hj e
    exact le_antisymm (le_of_not_gt (fun h => distinct j i h hi e.symm))
      (le_of_not_gt (fun h => distinct i j h hj e))
  · intro i hi j hj ne
    let n := k+1
    have hi' : i < n := hi
    have hj' : j < n := hj
    have endpos : (j + (n - ((j+n-i) % n))) % n = i := by
      rcases lt_or_gt_of_ne ne with h|h
      · rw [show j+n-i = j-i+n by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (show j-i < n by omega),show j+(n-(j-i)) = i+n by omega,
          Nat.add_mod_right,Nat.mod_eq_of_lt hi']
      · rw [Nat.mod_eq_of_lt (show j+n-i < n by omega),show j+(n-(j+n-i)) = i by omega,
          Nat.mod_eq_of_lt hi']
    have wrap (a) (ha : a < n) : A (f a) (f ((a+1) % n)) := by
      have next := step a (by omega)
      by_cases h : a+1 < n
      · rw [Nat.mod_eq_of_lt h]
        exact next
      · have last : a+1 = n := by omega
        rw [last,Nat.mod_self,← close]
        rwa [last] at next
    change Walk A (n - ((j+n-i) % n)) (f j) (f i)
    refine ⟨fun t => f ((j+t) % n),congrArg f (Nat.mod_eq_of_lt hj'),congrArg f endpos,?_⟩
    intro t _
    have h := wrap _ (Nat.mod_lt (j+t) (show 0 < n by omega))
    rw [Nat.mod_add_mod,Nat.add_assoc] at h
    exact h

private theorem CHBill.chord : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Chordless : Rel → Finset V → Prop := fun A S => S.card = k + 1 ∧ (∀ v ∈ S, (S ∩ Out A v).card = 1) ∧ (∀ v ∈ S, (S ∩ Out (Rev A) v).card = 1)
    let Word : Rel → (ℕ → V) → Prop := fun A f => f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1))
    let SetOf : (ℕ → V) → Finset V := fun f => (Finset.range (k+1)).image f
    (2 ≤ k → ∀ A f, Avoid A → Word A f → Chordless A (SetOf f))) := by
  classical
  intro k V _ _ Rel Out Rev Walk Avoid Chordless Word SetOf hk A f avoid word
  obtain ⟨inj,back⟩ := RingStep.segment k V hk A f avoid word
  have bound (i j : ℕ) (hi : i < k+1) (hj : j < k+1) (ne : i ≠ j)
      (d : ℕ) (hd : 0 < d) (path : Walk A d (f i) (f j)) :
      (i < j → j - i ≤ d) ∧ (j < i → j + k + 1 - i ≤ d) := by
    let m := k+1-((j+k+1-i)%(k+1))
    have h : Walk A m (f j) (f i) := back i hi j hj ne
    obtain ⟨g,g0,gm,gs⟩ := h
    obtain ⟨p,p0,pd,ps⟩ := path
    have big : k < d+m := by
      by_contra! small
      apply avoid (f i) (d+m) (by omega) small
      refine ⟨fun t => if t < d then p t else g (t-d),by simpa [hd] using p0,
        by simp [gm],?_⟩
      intro t ht
      dsimp only
      by_cases lt : t < d
      · rw [ite_eq_left lt]
        by_cases e : t+1 < d
        · rw [ite_eq_left e]
          exact ps t lt
        · rw [ite_eq_right e,show t+1=d by omega,Nat.sub_self,g0,← pd]
          simpa only [show t+1=d by omega] using ps t lt
      · rw [ite_eq_right lt,ite_eq_right (show ¬ t+1 < d by omega),show t+1-d = t-d+1 by omega]
        exact gs (t-d) (by omega)
    dsimp only [m] at big
    constructor
    · intro lt
      rw [show j+k+1-i = j-i+(k+1) by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (show j-i < k+1 by omega)] at big
      omega
    · intro lt
      rw [Nat.mod_eq_of_lt (show j+k+1-i < k+1 by omega)] at big
      omega
  have arc (i j : ℕ) (hi : i < k+1) (hj : j < k+1) (e : A (f i) (f j)) :
      j = i+1 ∨ (i = k ∧ j = 0) := by
    have ne : i ≠ j := by
      rintro rfl
      exact avoid (f i) 1 (by omega) (by omega) ⟨fun _ => f i,rfl,rfl,fun _ _ => e⟩
    have B := bound i j hi hj ne 1 (by omega)
      ⟨fun t => if t = 0 then f i else f j,by simp,by simp,by
        intro t ht
        simpa [show t = 0 by omega] using e⟩
    omega
  have mem (i : ℕ) (hi : i < k+1) : f i ∈ SetOf f :=
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  refine ⟨?_,?_,?_⟩
  · dsimp only [SetOf]
    rw [Finset.card_image_of_injOn,Finset.card_range]
    simpa only [Finset.coe_range] using inj
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    have lt := Finset.mem_range.mp hi
    refine Finset.card_eq_one.mpr ⟨f (i+1),Finset.eq_singleton_iff_unique_mem.mpr ⟨?_,?_⟩⟩
    · refine Finset.mem_inter.mpr ⟨?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,word.2 i (by omega)⟩⟩
      by_cases h : i < k
      · exact mem _ (by omega)
      · rw [show i=k by omega,word.1]
        exact mem _ (by omega)
    · intro x hx
      obtain ⟨hx,he⟩ := Finset.mem_inter.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      rcases arc i j lt (Finset.mem_range.mp hj) (Finset.mem_filter.mp he).2 with rfl | ⟨rfl,rfl⟩
      · rfl
      · exact word.1.symm
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    have lt := Finset.mem_range.mp hj
    let i := if j = 0 then k else j-1
    have il : i < k+1 := by dsimp [i]; split <;> omega
    have e : A (f i) (f j) := by
      by_cases h : j = 0
      · simpa [i,h,word.1] using word.2 k le_rfl
      · have he := word.2 i (by omega)
        rw [show i+1 = j by simp only [i,ite_eq_right h]; omega] at he
        exact he
    refine Finset.card_eq_one.mpr ⟨f i,Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_inter.mpr ⟨mem i il,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩,?_⟩⟩
    intro x hx
    obtain ⟨hx,he⟩ := Finset.mem_inter.mp hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    have p := arc a j (Finset.mem_range.mp ha) lt (Finset.mem_filter.mp he).2
    exact congrArg f (show a=i by dsimp [i]; split <;> omega)

private theorem CHRepeat.outward : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Chordless : Rel → Finset V → Prop := fun A S => S.card = k + 1 ∧ (∀ v ∈ S, (S ∩ Out A v).card = 1) ∧ (∀ v ∈ S, (S ∩ Out (Rev A) v).card = 1)
    let Mouth : Rel → Finset V → V → ℕ := fun A S w => (S ∩ Out (Rev A) w).card
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Exterior : Finset V → Finset V := fun S => Finset.univ \ S
    (2 ≤ k → ∀ A x S, Flat A x → Chordless A S → (∑ w ∈ Exterior S, x w * (Mouth A S w : ℚ)) = ((k : ℚ)+1) * Level x - Mass x S)) := by
  classical
  intro k V _ _ Rel Out Rev Vec Mass Tot Hit Act Flat Chordless Mouth Level Exterior
    hk A x S flat ring
  have level (i) : Hit A x i = Level x := by
    have h : (k : ℚ) * Hit A x i - Tot x = 1 := flat.2 i
    apply (eq_div_iff (show (k : ℚ) ≠ 0 by positivity)).mpr
    linarith
  have count (w) : x w * (Mouth A S w : ℚ) = ∑ v ∈ S, if A v w then x w else 0 := by
    have eq : S ∩ Out (Rev A) w = S.filter (fun v => A v w) := by
      ext v
      simp [Out,Rev]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    dsimp only [Mouth]
    rw [eq]
  have all : (∑ w, x w * (Mouth A S w : ℚ)) = ((k : ℚ)+1) * Level x := by
    calc
      _ = ∑ v ∈ S, Hit A x v := by
        simp only [count,Hit,Mass,Out,Finset.sum_filter]
        exact Finset.sum_comm
      _ = _ := by simp [level,ring.1]
  have inside : (∑ w ∈ S, x w * (Mouth A S w : ℚ)) = Mass x S := by
    apply Finset.sum_congr rfl
    intro w hw
    have one : Mouth A S w = 1 := ring.2.2 w hw
    simp [one]
  dsimp only [Exterior]
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _),all,inside]

private theorem CHBill.lower : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Chordless : Rel → Finset V → Prop := fun A S => S.card = k + 1 ∧ (∀ v ∈ S, (S ∩ Out A v).card = 1) ∧ (∀ v ∈ S, (S ∩ Out (Rev A) v).card = 1)
    let Mouth : Rel → Finset V → V → ℕ := fun A S w => (S ∩ Out (Rev A) w).card
    let Extra : Rel → Finset V → V → ℕ := fun A S w => Mouth A S w - 1
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Exterior : Finset V → Finset V := fun S => Finset.univ \ S
    let RepeatMass : Rel → Vec → Finset V → ℚ := fun A x S => ∑ w ∈ Exterior S, x w * (Extra A S w : ℚ)
    (2 ≤ k → ∀ A x S, Flat A x → Chordless A S → Level x + 1 ≤ RepeatMass A x S)) := by
  classical
  intro k V _ _ Rel Out Rev Vec Mass Tot Hit Act Flat Chordless Mouth Extra Level Exterior
    RepeatMass hk A x S flat chord
  have e : (∑ w ∈ Exterior S, x w * (Mouth A S w : ℚ)) =
      ((k : ℚ)+1) * Level x - Mass x S :=
    CHRepeat.outward k V hk A x S flat chord
  have total : Mass x (Exterior S) + Mass x S = Tot x :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have level : (k : ℚ) * Level x = Tot x + 1 := by
    unfold Level
    rw [mul_div_cancel₀ _ (by positivity)]
  have upper : (∑ w ∈ Exterior S, x w * (Mouth A S w : ℚ)) ≤
      Mass x (Exterior S) + RepeatMass A x S := by
    dsimp only [Mass,RepeatMass]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have le : (Mouth A S w : ℚ) ≤ 1 + (Extra A S w : ℚ) := by
      exact_mod_cast (show Mouth A S w ≤ 1 + Extra A S w by unfold Extra; omega)
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left le (flat.1 w).le
  rw [e] at upper
  linarith only [upper,total,level]

private theorem CHCap.window : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Word : Rel → (ℕ → V) → Prop := fun A f => f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1))
    (2 ≤ k → ∀ A f, Avoid A → Word A f → ∀ i < k+1, ∀ j < k+1, ∀ w, A (f i) w → A w (f j) → (j+k+1-i)%(k+1) = 1 ∨ (j+k+1-i)%(k+1) = 2)) := by
  classical
  intro k V _ _ Rel Walk Avoid Word hk A f avoid word
  obtain ⟨_,back⟩ := RingStep.segment k V hk A f avoid word
  have bound (i j : ℕ) (hi : i < k+1) (hj : j < k+1) (ne : i ≠ j)
      (d : ℕ) (hd : 0 < d) (path : Walk A d (f i) (f j)) :
      (i < j → j - i ≤ d) ∧ (j < i → j + k + 1 - i ≤ d) := by
    let m := k+1-((j+k+1-i)%(k+1))
    have h : Walk A m (f j) (f i) := back i hi j hj ne
    obtain ⟨g,g0,gm,gs⟩ := h
    obtain ⟨p,p0,pd,ps⟩ := path
    have big : k < d+m := by
      by_contra! small
      apply avoid (f i) (d+m) (by omega) small
      refine ⟨fun t => if t < d then p t else g (t-d),by simpa [hd] using p0,
        by simp [gm],?_⟩
      intro t ht
      dsimp only
      by_cases lt : t < d
      · rw [ite_eq_left lt]
        by_cases e : t+1 < d
        · rw [ite_eq_left e]
          exact ps t lt
        · rw [ite_eq_right e,show t+1=d by omega,Nat.sub_self,g0,← pd]
          simpa only [show t+1=d by omega] using ps t lt
      · rw [ite_eq_right lt,ite_eq_right (show ¬ t+1 < d by omega),show t+1-d = t-d+1 by omega]
        exact gs (t-d) (by omega)
    dsimp only [m] at big
    constructor
    · intro lt
      rw [show j+k+1-i = j-i+(k+1) by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (show j-i < k+1 by omega)] at big
      omega
    · intro lt
      rw [Nat.mod_eq_of_lt (show j+k+1-i < k+1 by omega)] at big
      omega
  intro i hi j hj w e g
  have path : Walk A 2 (f i) (f j) := by
    refine ⟨fun t => if t = 0 then f i else if t = 1 then w else f j,by simp,by simp,?_⟩
    intro t ht
    rcases show t=0 ∨ t=1 by omega with rfl|rfl
    · exact e
    · exact g
  have ne : i ≠ j := by
    rintro rfl
    exact avoid _ 2 (by omega) hk path
  have B := bound i j hi hj ne 2 (by omega) path
  rcases lt_or_gt_of_ne ne with h|h
  · rw [show j+k+1-i = j-i+(k+1) by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show j-i < k+1 by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show j+k+1-i < k+1 by omega)]
    omega

private theorem CHCharge.degree : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Word : Rel → (ℕ → V) → Prop := fun A f => f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1))
    let SetOf : (ℕ → V) → Finset V := fun f => (Finset.range (k+1)).image f
    let Mouth : Rel → Finset V → V → ℕ := fun A S w => (S ∩ Out (Rev A) w).card
    (2 ≤ k → ∀ A f, Avoid A → Word A f → ∀ w, 0 < Mouth A (SetOf f) w → 0 < Mouth (Rev A) (SetOf f) w → Mouth A (SetOf f) w + Mouth (Rev A) (SetOf f) w ≤ 3)) := by
  classical
  intro k V _ _ Rel Out Rev Walk Avoid Word SetOf Mouth hk A f avoid word w u v
  let X := SetOf f ∩ Out (Rev A) w
  let Y := SetOf f ∩ Out A w
  change 0 < X.card at u
  change 0 < Y.card at v
  change X.card + Y.card ≤ 3
  have indices (z) (hz : z ∈ SetOf f) : ∃ i, i < k+1 ∧ f i = z := by
    simpa only [SetOf,Finset.mem_image,Finset.mem_range] using hz
  let ι := fun z => if h : z ∈ SetOf f then (indices z h).choose else 0
  have idx (z) (h : z ∈ SetOf f) : ι z < k+1 ∧ f (ι z) = z := by
    simp only [ι,dite_eq_left h]
    exact (indices z h).choose_spec
  let d := fun x y => (ι y+k+1-ι x)%(k+1)
  have window (x) (hx : x ∈ X) (y) (hy : y ∈ Y) :
      (d x y = 1 ∨ d x y = 2) ∧ (ι y = ι x + d x y ∨ ι y + k + 1 = ι x + d x y) := by
    obtain ⟨xi,xe⟩ := Finset.mem_inter.mp hx
    obtain ⟨yi,ye⟩ := Finset.mem_inter.mp hy
    obtain ⟨il,ix⟩ := idx x xi
    obtain ⟨jl,jy⟩ := idx y yi
    refine ⟨CHCap.window k V hk A f avoid word _ il _ jl w ?_ ?_,?_⟩
    · rw [ix]
      exact (Finset.mem_filter.mp xe).2
    · rw [jy]
      exact (Finset.mem_filter.mp ye).2
    · dsimp only [d]
      by_cases lt : ι y < ι x
      · rw [Nat.mod_eq_of_lt (show ι y + k + 1 - ι x < k+1 by omega)]
        omega
      · rw [show ι y+k+1-ι x = ι y-ι x+(k+1) by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (show ι y-ι x < k+1 by omega)]
        omega
  have row (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (z) (hz : z ∈ Y) (ne : y ≠ z) :
      d x y ≠ d x z := by
    have a := (window x hx y hy).2
    have b := (window x hx z hz).2
    obtain ⟨yl,ey⟩ := idx y (Finset.mem_inter.mp hy).1
    obtain ⟨zl,ez⟩ := idx z (Finset.mem_inter.mp hz).1
    intro eq
    exact ne (ey.symm.trans ((congrArg f (show ι y = ι z by omega)).trans ez))
  have col (y) (hy : y ∈ Y) (x) (hx : x ∈ X) (z) (hz : z ∈ X) (ne : x ≠ z) :
      d x y ≠ d z y := by
    have a := (window x hx y hy).2
    have b := (window z hz y hy).2
    obtain ⟨xl,ex⟩ := idx x (Finset.mem_inter.mp hx).1
    obtain ⟨zl,ez⟩ := idx z (Finset.mem_inter.mp hz).1
    intro eq
    exact ne (ex.symm.trans ((congrArg f (show ι x = ι z by omega)).trans ez))
  have x2 : X.card ≤ 2 := by
    by_contra! large
    obtain ⟨y,hy⟩ := Finset.card_pos.mp v
    obtain ⟨x,hx,z,hz,t,ht,p,q,r⟩ := Finset.two_lt_card.mp large
    have a := (window x hx y hy).1
    have b := (window z hz y hy).1
    have c := (window t ht y hy).1
    have ab := col y hy x hx z hz p
    have ac := col y hy x hx t ht q
    have bc := col y hy z hz t ht r
    omega
  have y2 : Y.card ≤ 2 := by
    by_contra! large
    obtain ⟨x,hx⟩ := Finset.card_pos.mp u
    obtain ⟨y,hy,z,hz,t,ht,p,q,r⟩ := Finset.two_lt_card.mp large
    have a := (window x hx y hy).1
    have b := (window x hx z hz).1
    have c := (window x hx t ht).1
    have ab := row x hx y hy z hz p
    have ac := row x hx y hy t ht q
    have bc := row x hx z hz t ht r
    omega
  by_contra! large
  obtain ⟨x,hx,z,hz,p⟩ := Finset.one_lt_card.mp (show 1 < X.card by omega)
  obtain ⟨y,hy,t,ht,q⟩ := Finset.one_lt_card.mp (show 1 < Y.card by omega)
  have ab := row x hx y hy t ht q
  have ac := col y hy x hx z hz p
  have cd := row z hz y hy t ht q
  obtain ⟨a,aa⟩ := window x hx y hy
  obtain ⟨b,bb⟩ := window x hx t ht
  obtain ⟨c,cc⟩ := window z hz y hy
  obtain ⟨e,ee⟩ := window z hz t ht
  have alt : d x y + d z t + 2 = d x t + d z y ∨
      d x t + d z y + 2 = d x y + d z t := by omega
  clear a b c e ab ac cd
  omega

private theorem CHBill.upper : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Pair : Rel → Vec → Vec → Prop := fun A x y => Flat A x ∧ Flat (Rev A) y ∧ Tot x = Tot y
    let Word : Rel → (ℕ → V) → Prop := fun A f => f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1))
    let SetOf : (ℕ → V) → Finset V := fun f => (Finset.range (k+1)).image f
    let Mouth : Rel → Finset V → V → ℕ := fun A S w => (S ∩ Out (Rev A) w).card
    let Extra : Rel → Finset V → V → ℕ := fun A S w => Mouth A S w - 1
    let Fan : Rel → Finset V → V → ℕ := fun A S w => Mouth A S w - 2
    let Exterior : Finset V → Finset V := fun S => Finset.univ \ S
    let RepeatMass : Rel → Vec → Finset V → ℚ := fun A x S => ∑ w ∈ Exterior S, x w * (Extra A S w : ℚ)
    let FanMass : Rel → Vec → Finset V → ℚ := fun A x S => ∑ w ∈ Exterior S, x w * (Fan A S w : ℚ)
    let MaxMass : Vec → Vec → Finset V → ℚ := fun x y S => ∑ w ∈ S, max (x w) (y w)
    (2 ≤ k → ∀ A f x y, Avoid A → Word A f → Pair A x y → RepeatMass A x (SetOf f) + RepeatMass (Rev A) y (SetOf f) ≤ MaxMass x y (Exterior (SetOf f)) + FanMass A x (SetOf f) + FanMass (Rev A) y (SetOf f))) := by
  classical
  intro k V _ _ Rel Out Rev Walk Avoid Vec Mass Tot Hit Act Flat Pair Word SetOf Mouth Extra
    Fan Exterior RepeatMass FanMass MaxMass hk A f x y avoid word pair
  let S := SetOf f
  have one (r : ℚ) (hr : 0 ≤ r) (n : ℕ) :
      r * ((n - 1 : ℕ) : ℚ) ≤ r + r * ((n - 2 : ℕ) : ℚ) := by
    have h : ((n-1 : ℕ) : ℚ) ≤ 1 + ((n-2 : ℕ) : ℚ) := by
      exact_mod_cast (show n-1 ≤ 1+(n-2) by omega)
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left h hr
  dsimp only [RepeatMass,MaxMass,FanMass]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun w _ => ?_)
  let m := Mouth A S w
  let n := Mouth (Rev A) S w
  have cap : 0 < m → 0 < n → m+n ≤ 3 := CHCharge.degree k V hk A f avoid word w
  have small : m ≤ 1 ∨ n ≤ 1 := by
    by_contra! h
    have b := cap (by omega) (by omega)
    omega
  change x w * ((m-1 : ℕ) : ℚ) + y w * ((n-1 : ℕ) : ℚ) ≤
      max (x w) (y w) + x w * ((m-2 : ℕ) : ℚ) + y w * ((n-2 : ℕ) : ℚ)
  rcases small with h|h
  · simp only [show m-1=0 by omega,show m-2=0 by omega,Nat.cast_zero,mul_zero,
      zero_add,add_zero]
    exact (one _ (pair.2.1.1 w).le n).trans (add_le_add_left (le_max_right _ _) _)
  · simp only [show n-1=0 by omega,show n-2=0 by omega,Nat.cast_zero,mul_zero,add_zero]
    exact (one _ (pair.1.1 w).le m).trans (add_le_add_left (le_max_left _ _) _)

private theorem CHFilter.bill : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Pair : Rel → Vec → Vec → Prop := fun A x y => Flat A x ∧ Flat (Rev A) y ∧ Tot x = Tot y
    let Word : Rel → (ℕ → V) → Prop := fun A f => f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1))
    let SetOf : (ℕ → V) → Finset V := fun f => (Finset.range (k+1)).image f
    let Mouth : Rel → Finset V → V → ℕ := fun A S w => (S ∩ Out (Rev A) w).card
    let Fan : Rel → Finset V → V → ℕ := fun A S w => Mouth A S w - 2
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Exterior : Finset V → Finset V := fun S => Finset.univ \ S
    let FanMass : Rel → Vec → Finset V → ℚ := fun A x S => ∑ w ∈ Exterior S, x w * (Fan A S w : ℚ)
    let MaxMass : Vec → Vec → Finset V → ℚ := fun x y S => ∑ w ∈ S, max (x w) (y w)
    let Bill : Rel → Vec → Vec → Finset V → Prop := fun A x y S => 2 * (Level x + 1) ≤ MaxMass x y (Exterior S) + FanMass A x S + FanMass (Rev A) y S
    (2 ≤ k → ∀ A f x y, Avoid A → Word A f → Pair A x y → Bill A x y (SetOf f))) := by
  classical
  intro k V _ _ Rel Out Rev Walk Avoid Vec Mass Tot Hit Act Flat Pair Word SetOf Mouth
    Fan Level Exterior FanMass MaxMass Bill hk A f x y avoid word pair
  obtain ⟨size,outward,inward⟩ := CHBill.chord k V hk A f avoid word
  have left := CHBill.lower k V hk A x (SetOf f) pair.1 ⟨size,outward,inward⟩
  have right := CHBill.lower k V hk (Rev A) y (SetOf f) pair.2.1 ⟨size,inward,outward⟩
  have both := CHBill.upper k V hk A f x y avoid word pair
  have eq : Level x = Level y := by unfold Level; rw [pair.2.2]
  unfold Bill
  rw [two_mul]
  refine le_trans (add_le_add left ?_) both
  rw [eq]
  exact right

private theorem CHProf.rings : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Pair : Rel → Vec → Vec → Prop := fun A x y => Flat A x ∧ Flat (Rev A) y ∧ Tot x = Tot y
    let Split : Rel → Prop := fun A => ∀ u v, A u v → Lapse A v u k
    let Chordless : Rel → Finset V → Prop := fun A S => S.card = k + 1 ∧ (∀ v ∈ S, (S ∩ Out A v).card = 1) ∧ (∀ v ∈ S, (S ∩ Out (Rev A) v).card = 1)
    let Ring : Rel → V → V → Finset V → Prop := fun A u v S => ∃ f : ℕ → V, f 0 = u ∧ f 1 = v ∧ f (k+1) = u ∧ (∀ i ≤ k, A (f i) (f (i+1))) ∧ S = (Finset.range (k+1)).image f
    let Mouth : Rel → Finset V → V → ℕ := fun A S w => (S ∩ Out (Rev A) w).card
    let Fan : Rel → Finset V → V → ℕ := fun A S w => Mouth A S w - 2
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Exterior : Finset V → Finset V := fun S => Finset.univ \ S
    let FanMass : Rel → Vec → Finset V → ℚ := fun A x S => ∑ w ∈ Exterior S, x w * (Fan A S w : ℚ)
    let MaxMass : Vec → Vec → Finset V → ℚ := fun x y S => ∑ w ∈ S, max (x w) (y w)
    let Bill : Rel → Vec → Vec → Finset V → Prop := fun A x y S => 2 * (Level x + 1) ≤ MaxMass x y (Exterior S) + FanMass A x S + FanMass (Rev A) y S
    let Rings : Rel → Vec → Vec → Prop := fun A x y => ∀ u v, A u v → ∃ S, Ring A u v S ∧ Chordless A S ∧ Bill A x y S
    (2 ≤ k → ∀ A x y, Avoid A → Split A → Pair A x y → Rings A x y)) := by
  classical
  intro k V _ _ Rel Out Rev Walk Avoid Lapse Vec Mass Tot Hit Act Flat Pair Split
    Chordless Ring Mouth Fan Level Exterior FanMass MaxMass Bill Rings hk A x y
    avoid split pair u v e
  obtain ⟨g,g0,gk,step⟩ := (split u v e).1
  let f : ℕ → V := fun i => Nat.casesOn i u g
  have arc (i) (hi : i ≤ k) : A (f i) (f (i+1)) := by
    cases i with
    | zero => exact (show A u (g 0) by rw [g0]; exact e)
    | succ i => exact step i (by omega)
  let S := (Finset.range (k+1)).image f
  have ring : Ring A u v S := ⟨f,rfl,g0,gk,arc,rfl⟩
  exact ⟨S,ring,CHBill.chord k V hk A f avoid ⟨gk,arc⟩,
    CHFilter.bill k V hk A f x y avoid ⟨gk,arc⟩ pair⟩

private theorem CHProf.pair : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Table : Type := V → V → ℚ
    let Right : Rel → Table → Prop := fun A C => ∀ i j, Act A (fun t => C t j) i = if i = j then 1 else 0
    let Left : Rel → Table → Prop := fun A C => ∀ i j, Act (Rev A) (C i) j = if i = j then 1 else 0
    let Inverse : Rel → Table → Prop := fun A C => Right A C ∧ Left A C ∧ ∀ i j, 0 ≤ C i j
    let Rows : Table → Vec := fun C i => Tot (C i)
    let Cols : Table → Vec := fun C j => ∑ i, C i j
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Pair : Rel → Vec → Vec → Prop := fun A x y => Flat A x ∧ Flat (Rev A) y ∧ Tot x = Tot y
    (∀ A C, Inverse A C → Pair A (Rows C) (Cols C))) := by
  classical
  intro k V _ _
  dsimp only
  rintro A C ⟨hr,hl,nn⟩
  have positive (z : V → ℚ) (S : Finset V) (hz : ∀ i, 0 ≤ z i)
      (one : (k : ℚ) * (∑ t ∈ S, z t) - ∑ t, z t = 1) : 0 < ∑ t, z t := by
    have nonneg : ∀ t ∈ Finset.univ, 0 ≤ z t := fun t _ => hz t
    by_contra! h
    have zero := le_antisymm h (Finset.sum_nonneg nonneg)
    have vanish (t) := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp zero t (Finset.mem_univ _)
    simp [vanish] at one
  have add (D : V → V → ℚ) (S : Finset V) (i : V)
      (h : ∀ j, (k : ℚ) * (∑ t ∈ S, D t j) - ∑ t, D t j = if i = j then 1 else 0) :
      (k : ℚ) * (∑ t ∈ S, ∑ j, D t j) - (∑ t, ∑ j, D t j) = 1 := by
    calc
      _ = ∑ j, ((k : ℚ) * (∑ t ∈ S, D t j) - ∑ t, D t j) := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum]
        exact congrArg₂ (· - ·) (congrArg ((k : ℚ) * ·) Finset.sum_comm) Finset.sum_comm
      _ = ∑ j : V, (if i = j then (1 : ℚ) else 0) := Finset.sum_congr rfl (fun j _ => h j)
      _ = 1 := by simp
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,Finset.sum_comm⟩
  · intro i
    exact positive (C i) (Finset.univ.filter (fun t => A t i)) (nn i) (by simpa using hl i i)
  · intro i
    exact add C _ i (hr i)
  · intro j
    exact positive (fun i => C i j) (Finset.univ.filter (A j)) (fun i => nn i j)
      (by simpa using hr j j)
  · intro j
    apply add (fun t i => C i t) _ j
    intro i
    simpa only [eq_comm] using hl i j

theorem Conjectures.CaccettaHaggkvist.GeometricProfile : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let Within : Rel → V → V → ℕ → Prop := fun A u v m => ∃ i ≤ m, Walk A i u v
    let AddArc : Rel → V → V → Rel := fun A i j v w => A v w ∨ (v=i ∧ w=j)
    let Sat : Rel → Prop := fun A => ∀ i j, ¬ A i j → ¬ Avoid (AddArc A i j)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Strict : Rel → Vec → Prop := fun A z => (∀ i, 0 < z i) ∧ ∀ i, 0 < Act A z i
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Core : Rel → Prop := fun A => 2 ≤ k ∧ Avoid A ∧ Sat A ∧ Atomic A ∧ Atomic (Rev A) ∧ ∃ z, Strict A z
    let Table : Type := V → V → ℚ
    let Right : Rel → Table → Prop := fun A C => ∀ i j, Act A (fun t => C t j) i = if i = j then 1 else 0
    let Left : Rel → Table → Prop := fun A C => ∀ i j, Act (Rev A) (C i) j = if i = j then 1 else 0
    let Inverse : Rel → Table → Prop := fun A C => Right A C ∧ Left A C ∧ ∀ i j, 0 ≤ C i j
    let Rows : Table → Vec := fun C i => Tot (C i)
    let Cols : Table → Vec := fun C j => ∑ i, C i j
    let Split : Rel → Prop := fun A => ∀ u v, A u v → Lapse A v u k
    let Span : Rel → Prop := fun A => ∀ u v, Within A u v k
    let Chordless : Rel → Finset V → Prop := fun A S => S.card = k + 1 ∧ (∀ v ∈ S, (S ∩ Out A v).card = 1) ∧ (∀ v ∈ S, (S ∩ Out (Rev A) v).card = 1)
    let Ring : Rel → V → V → Finset V → Prop := fun A u v S => ∃ f : ℕ → V, f 0 = u ∧ f 1 = v ∧ f (k+1) = u ∧ (∀ i ≤ k, A (f i) (f (i+1))) ∧ S = (Finset.range (k+1)).image f
    let Mouth : Rel → Finset V → V → ℕ := fun A S w => (S ∩ Out (Rev A) w).card
    let Fan : Rel → Finset V → V → ℕ := fun A S w => Mouth A S w - 2
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Exterior : Finset V → Finset V := fun S => Finset.univ \ S
    let FanMass : Rel → Vec → Finset V → ℚ := fun A x S => ∑ w ∈ Exterior S, x w * (Fan A S w : ℚ)
    let MaxMass : Vec → Vec → Finset V → ℚ := fun x y S => ∑ w ∈ S, max (x w) (y w)
    let Bill : Rel → Vec → Vec → Finset V → Prop := fun A x y S => 2 * (Level x + 1) ≤ MaxMass x y (Exterior S) + FanMass A x S + FanMass (Rev A) y S
    let Rings : Rel → Vec → Vec → Prop := fun A x y => ∀ u v, A u v → ∃ S, Ring A u v S ∧ Chordless A S ∧ Bill A x y S
    let Gaps : Rel → Prop := fun A => ∀ u v, u ≠ v → ¬ A u v → ¬ A v u → ∃ i j, Lapse A u v i ∧ Lapse A v u j ∧ 2 ≤ i ∧ 2 ≤ j ∧ i < k ∧ j < k ∧ k < i+j
    let Geometry : Rel → Vec → Vec → Prop := fun A x y => Split A ∧ Span A ∧ Gaps A ∧ Rings A x y
    (∀ A C, Core A → Inverse A C → Geometry A (Rows C) (Cols C))) := by
  classical
  intro k V _ _ Rel Out Rev Walk Avoid Lapse Within AddArc Sat Vec Mass Tot Hit Act
    Strict Atomic Core Table Right Left Inverse Rows Cols Split Span Chordless Ring
    Mouth Fan Level Exterior FanMass MaxMass Bill Rings Gaps Geometry A C core inv
  obtain ⟨hk,avoid,sat,_⟩ := core
  have split := CHProf.split k V hk A avoid sat (CHProf.anti k V A C inv).1
  have pair := CHProf.pair k V A C inv
  refine ⟨split,?_,CHProf.gaps k V hk A avoid sat,
    CHProf.rings k V hk A (Rows C) (Cols C) avoid split pair⟩
  intro u v
  by_cases e : A v u
  · exact ⟨k,le_rfl,(split v u e).1⟩
  · obtain ⟨l,hl,p⟩ := (EdgeReturn.visibleCriterion k V hk A avoid).mp sat u v e
    exact ⟨l,by omega,p⟩

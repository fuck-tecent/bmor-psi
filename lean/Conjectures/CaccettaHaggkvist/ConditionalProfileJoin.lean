import Mathlib
import Conjectures.CaccettaHaggkvist.LeastOrderCore
private theorem CHJoin.restrict : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    (∀ A, Avoid A → ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → (∃ i, z i = 0) → let n := Fintype.card V
      (∃ (V : Type) (inst : Fintype V) (_ : Nonempty V),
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
    (Fintype.card V < n ∧ ∃ B, Bad B)))) := by
  classical
  intro k V _ _
  dsimp only
  rintro A avoid z nn total act ⟨a,za⟩
  let S := Finset.univ.filter (fun i => 0 < z i)
  have mem (i) : i ∈ S ↔ 0 < z i := by simp [S]
  have outside (i) (h : i ∉ S) : z i = 0 :=
    le_antisymm (le_of_not_gt (mt (mem i).mpr h)) (nn i)
  obtain ⟨b,_,pos⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => nn i)).mp total
  have keep (f : V → ℚ) (h : ∀ i, z i = 0 → f i = 0) :
      (∑ i : S, f i.val) = ∑ i, f i := by
    rw [Finset.sum_coe_sort]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => h i (outside i hi))
  let B := fun i j : S => A i.val j.val
  let y := fun i : S => z i.val
  have positive (i : S) : 0 < y i := (mem i.val).mp i.property
  have weight : (∑ i, y i) = ∑ i, z i := keep z (fun _ h => h)
  have neighbours (i : S) : (∑ j ∈ Finset.univ.filter (B i), y j) =
      ∑ j ∈ Finset.univ.filter (A i.val), z j := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact keep (fun j => if A i.val j then z j else 0) (fun j h => by simp [h])
  refine ⟨↥S,inferInstance,⟨⟨b,(mem b).mpr pos⟩⟩,?_,B,?_,y,positive,?_⟩
  · rw [Fintype.card_coe]
    apply Finset.card_lt_univ_of_notMem (x := a)
    simp [mem,za]
  · rintro i n hn le ⟨f,hf,he,step⟩
    exact avoid i.val n hn le ⟨fun t => (f t).val,congrArg Subtype.val hf,
      congrArg Subtype.val he,step⟩
  · intro i
    rw [neighbours,weight]
    exact act i.val (positive i)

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

private theorem CHFront.proper : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Filter : Rel → Prop := fun A => ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∀ x : Vec, (∀ i, 0 < x i) → ∃ i ∈ S, (k : ℚ) * Mass x (S ∩ Out A i) ≤ Mass x S
    (∀ A, (Atomic A ↔ Filter A))) := by
  classical
  intro k V _ _
  dsimp only
  intro A
  have restrict (S : Finset V) (x z : V → ℚ) (h : ∀ i, z i = if i ∈ S then x i else 0)
      (T : Finset V) : ∑ i ∈ T, z i = ∑ i ∈ S ∩ T, x i := by
    simp only [h, Finset.sum_ite_mem, Finset.inter_comm T S]
  constructor
  · intro atom S nonempty proper x hx
    by_contra! fail
    let z := fun i => if i ∈ S then x i else 0
    have sums := restrict S x z (fun _ => rfl)
    have tot : ∑ i, z i = ∑ i ∈ S, x i := by rw [sums,Finset.inter_univ]
    have inside (i) (h : 0 < z i) : i ∈ S := by
      by_contra hno
      simp [z,hno] at h
    apply proper
    apply Finset.eq_univ_of_forall
    intro i
    apply inside i
    apply atom z _ _ _ i
    · intro j
      dsimp [z]
      split
      · exact (hx j).le
      · exact le_rfl
    · rw [tot]
      exact Finset.sum_pos (fun j _ => hx j) nonempty
    · intro j hj
      apply sub_pos.mpr
      rw [tot,sums]
      exact fail j (inside j hj)
  · intro test z hz total good i
    let S := Finset.univ.filter (fun j => 0 < z j)
    have mem (j) : j ∈ S ↔ 0 < z j := by simp [S]
    let x := fun j => if j ∈ S then z j else 1
    have xpos (j) : 0 < x j := by
      dsimp [x]
      split
      · exact (mem j).mp ‹_›
      · exact zero_lt_one
    have cut (j) : z j = if j ∈ S then x j else 0 := by
      by_cases h : j ∈ S
      · simp [x,h]
      · rw [ite_eq_right h]
        exact le_antisymm (le_of_not_gt (mt (mem j).mpr h)) (hz j)
    have sums := restrict S x z cut
    have tot : ∑ j, z j = ∑ j ∈ S, x j := by rw [sums,Finset.inter_univ]
    have pos : 0 < ∑ j ∈ S, x j := tot ▸ total
    have nonempty : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at pos
      exact (lt_irrefl _ pos)
    by_contra bad
    have proper : S ≠ Finset.univ := fun e =>
      bad ((mem i).mp (e.symm ▸ Finset.mem_univ _))
    obtain ⟨j,hj,le⟩ := test S nonempty proper x xpos
    have strict := sub_pos.mp (good j ((mem j).mp hj))
    rw [tot,sums] at strict
    exact (not_lt.mpr le) strict

private theorem CHRev.cuts : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Cuts : Rel → Vec → Prop := fun A x => ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ v ∉ S, 1 + Mass x S ≤ (k : ℚ) * Mass x (S ∩ Out A v)
    (2 ≤ k → ∀ A x, Atomic A → Flat A x → Cuts A x)) := by
  classical
  intro k V _ _ Rel Out Vec Mass Tot Hit Act Atomic Flat Cuts hk A x atom flat S ne small
  have pos : Sᶜ.Nonempty := by
    by_contra h
    apply small
    apply Finset.eq_univ_of_forall
    intro i
    by_contra ni
    exact h ⟨i,Finset.mem_compl.mpr ni⟩
  have proper : Sᶜ ≠ Finset.univ := by
    obtain ⟨i,hi⟩ := ne
    intro h
    exact Finset.mem_compl.mp (show i ∈ Sᶜ by rw [h]; exact Finset.mem_univ i) hi
  obtain ⟨v,hv,low⟩ := (CHFront.proper k V A).mp atom Sᶜ pos proper x flat.1
  refine ⟨v,Finset.mem_compl.mp hv,?_⟩
  have total : Mass x S + Mass x Sᶜ = Tot x := Finset.sum_add_sum_compl S x
  have part : Mass x (S ∩ Out A v) + Mass x (Sᶜ ∩ Out A v) = Hit A x v := by
    simpa only [Mass,Hit,Finset.sdiff_eq_inter_compl,Finset.inter_comm (Out A v)]
      using Finset.sum_inter_add_sum_sdiff (Out A v) S x
  have eq := flat.2 v
  change (k : ℚ) * Hit A x v - Tot x = 1 at eq
  change (k : ℚ) * Mass x (Sᶜ ∩ Out A v) ≤ Mass x Sᶜ at low
  rw [← total,← part,mul_add] at eq
  linarith only [eq,low]

private theorem CHFront.next : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Within : Rel → V → V → ℕ → Prop := fun A u v m => ∃ i ≤ m, Walk A i u v
    let Ball : Rel → V → ℕ → Finset V := fun A v m => Finset.univ.filter (fun w => w ≠ v ∧ Within A v w m)
    (2 ≤ k → ∀ A u m, Avoid A → m < k → ∀ v ∈ Ball A u m, Out A v ⊆ Ball A u (m+1) ∧ (v ∈ Ball A u (m-1) → Out A v ⊆ Ball A u m))) := by
  classical
  intro k V _ _ Rel Out Walk Avoid Within Ball hk A u m avoid bound v hv
  have extend (r : ℕ) (hr : r ≤ m) (h : v ∈ Ball A u r) (w) (hw : w ∈ Out A v) :
      w ≠ u ∧ ∃ n ≤ r+1, Walk A n u w := by
    obtain ⟨_,_,n,hn,f,start,stop,step⟩ := Finset.mem_filter.mp h
    have arc := (Finset.mem_filter.mp hw).2
    let g := fun i => if i ≤ n then f i else w
    have more : Walk A (n+1) u w := by
      refine ⟨g,by simp [g,start],by simp [g],?_⟩
      intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
      · simpa [g,stop] using arc
      · simpa [g,lt.le,show i+1 ≤ n from lt] using step i lt
    exact ⟨fun e => avoid u (n+1) (by omega) (by omega) (e ▸ more),n+1,by omega,more⟩
  constructor
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,extend m le_rfl hv w hw⟩
  · intro prev w hw
    obtain ⟨ne,n,hn,path⟩ := extend (m-1) (by omega) prev w hw
    have pos : 0 < m := by
      obtain ⟨_,diff,l,hl,f,hf,hg,_⟩ := Finset.mem_filter.mp hv
      by_contra! h
      rw [show l = 0 by omega] at hg
      exact diff (hg.symm.trans hf)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne,n,by omega,path⟩

private theorem CHGeo.expansion : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let Within : Rel → V → V → ℕ → Prop := fun A u v m => ∃ i ≤ m, Walk A i u v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Shell : Rel → V → ℕ → Finset V := fun A v m => Finset.univ.filter (fun w => Lapse A v w m)
    let Ball : Rel → V → ℕ → Finset V := fun A v m => Finset.univ.filter (fun w => w ≠ v ∧ Within A v w m)
    (2 ≤ k → ∀ A x, Avoid A → Atomic A → Flat A x → ∀ u m, 0 < m → m < k → ∃ v ∈ Shell A u m, Tot x + 1 - Mass x (Ball A u m) ≤ (k : ℚ) * Mass x (Ball A u (m+1) \ Ball A u m) ∧ Mass x (Ball A u m ∩ Out A v) * k ≤ Mass x (Ball A u m))) := by
  classical
  intro k V _ _ Rel Out Walk Avoid Lapse Within Vec Mass Tot Hit Act Atomic Flat Shell Ball
    hk A x avoid atom flat u m hm bound
  let S := Ball A u m
  have mono (B D : Finset V) (inc : B ⊆ D) : Mass x B ≤ Mass x D :=
    Finset.sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => (flat.1 i).le)
  have tot (B : Finset V) : Mass x B ≤ Tot x := mono _ _ (Finset.subset_univ B)
  have eq (v) : (k : ℚ) * Mass x (Out A v) - Tot x = 1 := flat.2 v
  have neg (v) : ¬ Out A v ⊆ S ∨ Mass x S < (k : ℚ) * Mass x (S ∩ Out A v) := by
    by_cases sub : Out A v ⊆ S
    · right
      rw [Finset.inter_eq_right.mpr sub]
      linarith only [tot S,eq v]
    · exact Or.inl sub
  have ne : S.Nonempty := by
    have out : (Out A u).Nonempty := by
      by_contra h
      have zero : Mass x (Out A u) = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.mp h]
        exact Finset.sum_empty
      have pos : 0 < Tot x := Finset.sum_pos (fun i _ => flat.1 i) Finset.univ_nonempty
      have e := eq u
      rw [zero,mul_zero] at e
      linarith
    obtain ⟨w,hw⟩ := out
    have edge := (Finset.mem_filter.mp hw).2
    have path : Walk A 1 u w := by
      refine ⟨fun i => if i=0 then u else w,rfl,rfl,?_⟩
      intro i hi
      rw [show i=0 by omega]
      exact edge
    exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h =>
      avoid u 1 (by omega) (by omega) (h ▸ path),1,hm,path⟩⟩
  have proper : S ≠ Finset.univ := by
    intro h
    have hu : u ∈ S := h.symm ▸ Finset.mem_univ _
    exact (Finset.mem_filter.mp hu).2.1 rfl
  obtain ⟨v,hv,low⟩ := (CHFront.proper k V A).mp atom S ne proper x flat.1
  change (k : ℚ) * Mass x (S ∩ Out A v) ≤ Mass x S at low
  obtain ⟨inc,prev⟩ := CHFront.next k V hk A u m avoid bound v hv
  have outside : ¬ Out A v ⊆ S := (neg v).resolve_right (not_lt.mpr low)
  have shell : v ∈ Shell A u m := by
    obtain ⟨_,diff,l,hl,path⟩ := Finset.mem_filter.mp hv
    have short (i) (hi : i < m) (p : Walk A i u v) : False :=
      outside (prev (Finset.mem_filter.mpr ⟨Finset.mem_univ _,diff,i,by omega,p⟩))
    have e : l = m := hl.eq_or_lt.resolve_right (fun h => short l h path)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e ▸ path,short⟩
  refine ⟨v,shell,?_,by rw [mul_comm]; exact low⟩
  have step : Out A v \ S ⊆ Ball A u (m+1) \ S := by
    intro w hw
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hw
    exact Finset.mem_sdiff.mpr ⟨inc a,b⟩
  have part : Mass x (S ∩ Out A v) + Mass x (Out A v \ S) = Mass x (Out A v) := by
    rw [Finset.inter_comm]
    exact Finset.sum_inter_add_sum_sdiff _ _ _
  apply le_trans _ (mul_le_mul_of_nonneg_left (mono _ _ step) (Nat.cast_nonneg k))
  have e := eq v
  rw [← part,mul_add] at e
  change Tot x + 1 - Mass x S ≤ _
  linarith only [e,low]

private theorem CHIn.geo : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Within : Rel → V → V → ℕ → Prop := fun A u v m => ∃ i ≤ m, Walk A i u v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Ball : Rel → V → ℕ → Finset V := fun A v m => Finset.univ.filter (fun w => w ≠ v ∧ Within A v w m)
    let Rate : ℚ := 1 - 1 / (k : ℚ)
    (2 ≤ k → ∀ A x, Avoid A → Atomic A → Flat A x → ∀ u m, m ≤ k → Tot x + 1 - Mass x (Ball A u m) ≤ (Tot x + 1) * Rate ^ m)) := by
  classical
  intro k V _ _ Rel Out Walk Avoid Within Vec Mass Tot Hit Act Atomic Flat Ball Rate
    hk A x avoid atom flat u m hm
  have kq : (1 : ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have pos : 0 < (k : ℚ) := zero_lt_one.trans_le kq
  have rate : 0 ≤ Rate := sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by simpa using kq))
  have start : Ball A u 0 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨_,ne,l,hl,f,first,last,_⟩ := Finset.mem_filter.mp hv
    rw [show l=0 by omega] at last
    exact ne (last.symm.trans first)
  have diff (n) (hn : n < k) : Tot x + 1 - Mass x (Ball A u n) ≤
      (k : ℚ) * (Mass x (Ball A u (n+1)) - Mass x (Ball A u n)) := by
    by_cases zero : n = 0
    · subst n
      have inc : Out A u ⊆ Ball A u (0+1) := by
        intro w hw
        have path : Walk A 1 u w := by
          refine ⟨fun i => if i=0 then u else w,rfl,rfl,?_⟩
          intro i hi
          rw [show i=0 by omega]
          exact (Finset.mem_filter.mp hw).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h =>
          avoid u 1 (by omega) (by omega) (h ▸ path),1,le_rfl,path⟩
      have le : Mass x (Out A u) ≤ Mass x (Ball A u (0+1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => (flat.1 i).le)
      have e : (k : ℚ) * Mass x (Out A u) - Tot x = 1 := flat.2 u
      rw [start,show Mass x ∅ = 0 from Finset.sum_empty,sub_zero,sub_zero]
      linarith only [e,mul_le_mul_of_nonneg_left le pos.le]
    · have sub : Ball A u n ⊆ Ball A u (n+1) := by
        intro v hv
        obtain ⟨_,ne,l,hl,p⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne,l,by omega,p⟩
      obtain ⟨_,_,gain,_⟩ := CHGeo.expansion k V hk A x avoid atom flat u n (by omega) hn
      dsimp only [Mass]
      rw [← Finset.sum_sdiff_eq_sub sub]
      exact gain
  induction m with
  | zero => rw [start,show Mass x ∅ = 0 from Finset.sum_empty,sub_zero,pow_zero,mul_one]
  | succ n ih =>
    have d := (div_le_iff₀ pos).mpr (by rw [mul_comm]; exact diff n hm :
      Tot x + 1 - Mass x (Ball A u n) ≤ (Mass x (Ball A u (n+1)) - Mass x (Ball A u n)) * k)
    rw [pow_succ,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right (ih (by omega)) rate)
    dsimp only [Rate]
    rw [mul_sub,mul_one,← mul_div_assoc,mul_one]
    linarith only [d]

private theorem CHIn.terminal : (by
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
    let Shell : Rel → V → ℕ → Finset V := fun A v m => Finset.univ.filter (fun w => Lapse A v w m)
    let Ball : Rel → V → ℕ → Finset V := fun A v m => Finset.univ.filter (fun w => w ≠ v ∧ Within A v w m)
    let Split : Rel → Prop := fun A => ∀ u v, A u v → Lapse A v u k
    let Span : Rel → Prop := fun A => ∀ u v, Within A u v k
    (2 ≤ k → ∀ A, Avoid A → Sat A → Split A → Span A ∧ ∀ u, Shell A u k = Out (Rev A) u ∧ Ball A u (k-1) = (Finset.univ.erase u) \ Out (Rev A) u)) := by
  classical
  intro k V _ _ Rel Out Rev Walk Avoid Lapse Within AddArc Sat Shell Ball Split Span
    hk A avoid sat split
  have vis := (EdgeReturn.visibleCriterion k V hk A avoid).mp sat
  have near (u v) : Within A u v (k-1) ↔ ¬ A v u := by
    refine ⟨?_,vis u v⟩
    rintro ⟨l,hl,p⟩ e
    exact (split v u e).2 l (by omega) p
  constructor
  · intro u v
    by_cases e : A v u
    · exact ⟨k,le_rfl,(split v u e).1⟩
    · obtain ⟨l,hl,p⟩ := (near u v).mpr e
      exact ⟨l,by omega,p⟩
  · intro u
    constructor
    · ext v
      simp only [Shell,Out,Rev,Finset.mem_filter,Finset.mem_univ,true_and]
      refine ⟨?_,split v u⟩
      intro h
      by_contra ne
      obtain ⟨l,hl,p⟩ := (near u v).mpr ne
      exact h.2 l (by omega) p
    · ext v
      simp only [Ball,Out,Rev,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,
        Finset.mem_erase,and_true,near]

private theorem CHRev.radial : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let AddArc : Rel → V → V → Rel := fun A i j v w => A v w ∨ (v=i ∧ w=j)
    let Sat : Rel → Prop := fun A => ∀ i j, ¬ A i j → ¬ Avoid (AddArc A i j)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Split : Rel → Prop := fun A => ∀ u v, A u v → Lapse A v u k
    let Rate : ℚ := 1 - 1 / (k : ℚ)
    let Cap : Vec → ℚ := fun x => (Tot x + 1) * Rate ^ (k-1) - 1
    let Radial : Rel → Vec → Prop := fun A x => ∀ u, x u + Hit (Rev A) x u ≤ Cap x
    (2 ≤ k → ∀ A x, Avoid A → Sat A → Split A → Atomic A → Flat A x → Radial A x)) := by
  classical
  intro k V _ _ Rel Out Rev Walk Avoid Lapse AddArc Sat Vec Mass Tot Hit Act Atomic Flat
    Split Rate Cap Radial hk A x avoid sat split atom flat u
  have loop : u ∉ Out (Rev A) u := by
    intro h
    have e : A u u := (Finset.mem_filter.mp h).2
    exact avoid u 1 (by omega) (by omega) ⟨fun _ => u,rfl,rfl,fun _ _ => e⟩
  have inc : Out (Rev A) u ⊆ Finset.univ.erase u :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ _,loop⟩
  have a : Mass x (Finset.univ.erase u \ Out (Rev A) u) + Hit (Rev A) x u =
      Mass x (Finset.univ.erase u) := Finset.sum_sdiff inc
  have b : Mass x (Finset.univ.erase u) + x u = Tot x :=
    Finset.sum_erase_add Finset.univ x (Finset.mem_univ u)
  have bound := CHIn.geo k V hk A x avoid atom flat u (k-1) (by omega)
  have shell := ((CHIn.terminal k V hk A avoid sat split).2 u).2
  dsimp only at shell bound
  rw [shell] at bound
  change Tot x + 1 - Mass x (Finset.univ.erase u \ Out (Rev A) u) ≤
    (Tot x + 1) * Rate ^ (k-1) at bound
  unfold Cap
  linarith only [a,b,bound]

private theorem CHRev.global : (by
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
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Sq : Vec → ℚ := fun x => ∑ v, x v ^ 2
    let Rate : ℚ := 1 - 1 / (k : ℚ)
    let Cap : Vec → ℚ := fun x => (Tot x + 1) * Rate ^ (k-1) - 1
    let GlobalBound : Vec → Prop := fun x => Sq x + Level x * Tot x ≤ Cap x * Tot x
    let Radial : Rel → Vec → Prop := fun A x => ∀ u, x u + Hit (Rev A) x u ≤ Cap x
    (2 ≤ k → ∀ A x, Flat A x → Radial A x → GlobalBound x)) := by
  classical
  intro k V _ _ Rel Out Rev Vec Mass Tot Hit Act Flat Level Sq Rate Cap GlobalBound Radial
    hk A x flat radial
  have level (i) : Hit A x i = Level x := by
    have h : (k : ℚ) * Hit A x i - Tot x = 1 := flat.2 i
    apply (eq_div_iff (show (k : ℚ) ≠ 0 by positivity)).mpr
    linarith
  have exchange : (∑ u, Hit (Rev A) x u * x u) = Level x * Tot x := by
    calc
      _ = ∑ v, Hit A x v * x v := by
        dsimp only [Hit,Mass,Out,Rev]
        simp only [Finset.sum_filter,Finset.sum_mul,ite_mul,zero_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ =>
          by rw [mul_comm (x v) (x u)]))
      _ = Level x * Tot x := by
        simp only [level,Tot,Finset.mul_sum]
  have sum : (∑ u, (x u + Hit (Rev A) x u) * x u) ≤ ∑ u, Cap x * x u :=
    Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (radial u) (flat.1 u).le
  simp only [add_mul, Finset.sum_add_distrib, exchange,← Finset.mul_sum] at sum
  change (∑ u, x u ^ 2) + Level x * Tot x ≤ Cap x * Tot x
  simp only [pow_two]
  exact sum

private theorem CHMass.gap : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Sq : Vec → ℚ := fun x => ∑ v, x v ^ 2
    (2 ≤ k → ∀ A x, Avoid A → Flat A x → 2 * Level x * Tot x + Sq x ≤ (Tot x)^2 ∧ 3 ≤ k)) := by
  classical
  intro k V _ _ Rel Out Walk Avoid Vec Mass Tot Hit Act Flat Level Sq hk A x avoid flat
  have orient (i j) (a : A i j) (b : A j i) : False := by
    apply avoid i 2 (by decide) hk
    refine ⟨fun t => if t = 1 then j else i,rfl,rfl,?_⟩
    intro t ht
    interval_cases t
    · exact a
    · exact b
  have level (i) : Hit A x i = Level x := by
    have h : (k : ℚ) * Hit A x i - Tot x = 1 := flat.2 i
    apply (eq_div_iff (show (k : ℚ) ≠ 0 by positivity)).mpr
    linarith
  let w := fun i j => if A i j then x i * x j else (0 : ℚ)
  have arc : (∑ i, ∑ j, w i j) = Level x * Tot x := by
    change _ = Level x * ∑ i, x i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← level i,mul_comm]
    simp only [Hit,Mass,Out,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero,w]
  have back : (∑ i, ∑ j, w j i) = Level x * Tot x := Finset.sum_comm.trans arc
  have cell (i j) : w i j + w j i + (if i = j then x i ^ 2 else 0) ≤ x i * x j := by
    by_cases e : i = j
    · subst j
      have no : ¬ A i i := fun a => orient i i a a
      simp [w,no,pow_two]
    rw [ite_eq_right e,add_zero]
    by_cases h : A i j
    · simp [w,h,show ¬ A j i from orient i j h]
    · by_cases h' : A j i
      · simp [w,h,h',mul_comm]
      · simpa [w,h,h'] using (mul_pos (flat.1 i) (flat.1 j)).le
  have bound : (∑ i, ∑ j, (w i j + w j i + (if i = j then x i ^ 2 else 0))) ≤
      ∑ i, ∑ j, x i * x j := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => cell i j
  simp only [Finset.sum_add_distrib,arc,back,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,← Finset.mul_sum,← Finset.sum_mul] at bound
  have goal : 2 * Level x * Tot x + Sq x ≤ (Tot x)^2 := by
    rw [mul_assoc,two_mul,pow_two]
    exact bound
  refine ⟨goal,?_⟩
  by_contra! h
  have k2 : k = 2 := by omega
  have pos : 0 < Tot x := Finset.sum_pos (fun i _ => flat.1 i) Finset.univ_nonempty
  have sq : 0 ≤ Sq x := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have eq : 2 * Level x = Tot x + 1 := by
    dsimp only [Level]
    rw [k2]
    norm_num
    ring
  rw [eq] at goal
  nlinarith

private theorem CHRev.mass : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Sq : Vec → ℚ := fun x => ∑ v, x v ^ 2
    let Rate : ℚ := 1 - 1 / (k : ℚ)
    let Cap : Vec → ℚ := fun x => (Tot x + 1) * Rate ^ (k-1) - 1
    let GlobalBound : Vec → Prop := fun x => Sq x + Level x * Tot x ≤ Cap x * Tot x
    let Cuts : Rel → Vec → Prop := fun A x => ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ v ∉ S, 1 + Mass x S ≤ (k : ℚ) * Mass x (S ∩ Out A v)
    (2 ≤ k → ∀ A x, Avoid A → Flat A x → Cuts A x → GlobalBound x → (Fintype.card V : ℚ) ≤ ((k : ℚ)-1) * Tot x ∧ 1 ≤ ((k : ℚ)-1) * (Cap x - Level x) ∧ 3 ≤ k)) := by
  classical
  intro k V _ _ Rel Out Walk Avoid Vec Mass Tot Hit Act Flat Level Sq Rate Cap GlobalBound
    Cuts hk A x avoid flat cuts bound
  have pos : 0 < Tot x := Finset.sum_pos (fun i _ => flat.1 i) Finset.univ_nonempty
  have floor (i) : 1 ≤ ((k : ℚ)-1)*x i := by
    have proper : ({i} : Finset V) ≠ Finset.univ := by
      intro eq
      have empty : Out A i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        have same : j = i := Finset.mem_singleton.mp (show j ∈ ({i} : Finset V) by
          rw [eq]; exact Finset.mem_univ _)
        subst j
        have e := (Finset.mem_filter.mp hj).2
        exact avoid i 1 (by omega) (by omega) ⟨fun _ => i,rfl,rfl,fun _ _ => e⟩
      have h : (k : ℚ) * Mass x (Out A i) - Tot x = 1 := flat.2 i
      rw [empty,show Mass x ∅ = 0 from Finset.sum_empty,mul_zero] at h
      linarith
    obtain ⟨v,_,h⟩ := cuts {i} (Finset.singleton_nonempty _) proper
    have le : Mass x ({i} ∩ Out A v) ≤ Mass x {i} :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun j _ _ => (flat.1 j).le)
    have b := h.trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg k))
    rw [show Mass x {i} = x i from Finset.sum_singleton _ _] at b
    linarith
  have kn : 0 ≤ (k : ℚ) - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega))
  refine ⟨?_,?_,(CHMass.gap k V hk A x avoid flat).2⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => floor i)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Tot,
      ← Finset.mul_sum] using h
  · have w : Tot x ≤ ((k : ℚ) - 1) * Sq x := by
      dsimp only [Tot,Sq]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [one_mul,mul_assoc,sq] using mul_le_mul_of_nonneg_right (floor i) (flat.1 i).le
    apply (mul_le_mul_iff_left₀ pos).mp
    change Sq x + Level x * Tot x ≤ Cap x * Tot x at bound
    have e := mul_le_mul_of_nonneg_left bound kn
    linarith only [w,e]

private theorem CHFinal.bounds : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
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
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Sq : Vec → ℚ := fun x => ∑ v, x v ^ 2
    let Rate : ℚ := 1 - 1 / (k : ℚ)
    let Cap : Vec → ℚ := fun x => (Tot x + 1) * Rate ^ (k-1) - 1
    let GlobalBound : Vec → Prop := fun x => Sq x + Level x * Tot x ≤ Cap x * Tot x
    let Radial : Rel → Vec → Prop := fun A x => ∀ u, x u + Hit (Rev A) x u ≤ Cap x
    let Cuts : Rel → Vec → Prop := fun A x => ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ v ∉ S, 1 + Mass x S ≤ (k : ℚ) * Mass x (S ∩ Out A v)
    let Window : Vec → Prop := fun x => (Fintype.card V : ℚ) ≤ ((k : ℚ)-1) * Tot x ∧ 1 ≤ ((k : ℚ)-1) * (Cap x - Level x)
    let Bounds : Rel → Vec → Prop := fun A x => Cuts A x ∧ Radial A x ∧ GlobalBound x ∧ Window x
    (∀ A C, Core A → Inverse A C → 3 ≤ k ∧ Bounds A (Rows C) ∧ Bounds (Rev A) (Cols C))) := by
  classical
  intro k V _ _ Rel Out Rev Walk Avoid AddArc Sat Vec Mass Tot Hit Act Strict Atomic Core
    Table Right Left Inverse Rows Cols Level Sq Rate Cap GlobalBound Radial Cuts Window
    Bounds A C core inv
  obtain ⟨hk,avoid,sat,atom,ratom,_⟩ := core
  have reverse (D : Rel) (a b : V) (m) (h : Walk D m a b) : Walk (Rev D) m b a := by
    obtain ⟨f,start,last,step⟩ := h
    refine ⟨fun t => f (m-t),last,?_,?_⟩
    · simpa using start
    · intro t ht
      have e := step (m-(t+1)) (by omega)
      rw [show m-(t+1)+1=m-t by omega] at e
      exact e
  have rav : Avoid (Rev A) :=
    fun v m h l p => avoid v m h l (reverse (Rev A) v v m p)
  have rsat : Sat (Rev A) := by
    apply (EdgeReturn.visibleCriterion k V hk (Rev A) rav).mpr
    intro u v ne
    obtain ⟨l,hl,p⟩ := (EdgeReturn.visibleCriterion k V hk A avoid).mp sat v u ne
    exact ⟨l,hl,reverse A v u l p⟩
  have bound (D : Rel) (x : Vec) (av : Avoid D) (sa : Sat D) (atD : Atomic D)
      (anti : ∀ i j, i ≠ j → ∃ v, D i v ∧ ¬ D j v)
      (flat : (∀ i, 0 < x i) ∧ ∀ i, Act D x i = 1) : 3 ≤ k ∧ Bounds D x := by
    have cuts := CHRev.cuts k V hk D x atD flat
    have split := CHProf.split k V hk D av sa anti
    have rad := CHRev.radial k V hk D x av sa split atD flat
    have glob := CHRev.global k V hk D x flat rad
    obtain ⟨count,upper,three⟩ := CHRev.mass k V hk D x av flat cuts glob
    exact ⟨three,cuts,rad,glob,count,upper⟩
  obtain ⟨anti,ranti⟩ := CHProf.anti k V A C inv
  obtain ⟨x,y,_⟩ := CHProf.pair k V A C inv
  obtain ⟨three,left⟩ := bound A (Rows C) avoid sat atom anti x
  exact ⟨three,left,(bound (Rev A) (Cols C) rav rsat ratom ranti y).2⟩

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

private theorem CHFinal.geometry : (by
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

private theorem CHJoin.cone : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Strict : Rel → Vec → Prop := fun A z => (∀ i, 0 < z i) ∧ ∀ i, 0 < Act A z i
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Cone : Rel → Prop := fun A => ∀ z, (∀ i, 0 ≤ Act A z i) → ∀ i, 0 ≤ z i
    (∀ A, Atomic A → (∃ x, Strict A x) → Cone A)) := by
  classical
  intro k V _ _
  dsimp only
  rintro A atom ⟨x,positive,strict⟩ z good i
  by_contra! neg
  let S := Finset.univ.filter (fun j => z j < 0)
  have mem (j) : j ∈ S ↔ z j < 0 := by simp [S]
  obtain ⟨a,ha,least⟩ := Finset.exists_min_image S (fun j => x j / (-z j))
    ⟨i,(mem i).mpr neg⟩
  let q := x a / (-z a)
  have za := neg_pos.mpr ((mem a).mp ha)
  have qp : 0 < q := div_pos (positive a) za
  let y := fun j => x j + q * z j
  have zero : y a = 0 := by
    have h : q * (-z a) = x a := div_mul_cancel₀ _ za.ne'
    dsimp [y]
    linarith
  have nn (j) : 0 ≤ y j := by
    by_cases h : z j < 0
    · have b : q * (-z j) ≤ x j := (le_div_iff₀ (neg_pos.mpr h)).mp
        (least j ((mem j).mpr h))
      dsimp [y]
      linarith
    · exact add_nonneg (positive j).le (mul_nonneg qp.le (le_of_not_gt h))
  let act := fun (v : V → ℚ) (j : V) =>
    (k : ℚ) * (∑ t ∈ Finset.univ.filter (A j), v t) - ∑ t, v t
  have inc (j) : 0 < act y j := by
    have lin : act y j = act x j + q * act z j := by
      simp only [act,y,Finset.sum_add_distrib,← Finset.mul_sum]
      ring
    rw [lin]
    exact add_pos_of_pos_of_nonneg (strict j) (mul_nonneg qp.le (good j))
  have mass : 0 < ∑ j, y j := by
    by_contra! h
    have pos : ∀ j ∈ Finset.univ, 0 ≤ y j := fun j _ => nn j
    have eq := le_antisymm h (Finset.sum_nonneg pos)
    have vanish (j) := (Finset.sum_eq_zero_iff_of_nonneg pos).mp eq j (Finset.mem_univ _)
    have p := inc a
    simp [act,vanish] at p
  exact (atom y nn mass (fun j _ => inc j) a).ne zero.symm

private theorem CHFinal.swing : (by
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
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Pair : Rel → Vec → Vec → Prop := fun A x y => Flat A x ∧ Flat (Rev A) y ∧ Tot x = Tot y
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Swing : Rel → Vec → Vec → Prop := fun A x y => x = y ∨ ∃ i j, Hit A y i < Level x ∧ Level x < Hit A y j
    (2 ≤ k → ∀ A x y, Atomic A → Pair A x y → Swing A x y)) := by
  classical
  intro k V _ _ Rel Out Rev Vec Mass Tot Hit Act Atomic Flat Pair Level Swing
    hk A x y atom pair
  have flat := pair.1
  have equal := pair.2.2
  have cone := CHJoin.cone k V A atom ⟨x,flat.1,fun i => (flat.2 i).trans_gt zero_lt_one⟩
  have reflect (a b : Vec) (e : Tot a = Tot b) (le : ∀ i, Hit A a i ≤ Hit A b i) : a = b := by
    have nn (i) : 0 ≤ Act A (fun t => b t - a t) i := by
      have act : Act A (fun t => b t - a t) i =
          (k : ℚ) * (Hit A b i - Hit A a i) - (Tot b - Tot a) := by
        simp only [Act,Hit,Mass,Tot,Finset.sum_sub_distrib]
      rw [act,e,sub_self,sub_zero]
      exact mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr (le i))
    have ge (i) : a i ≤ b i := sub_nonneg.mp (cone (fun t => b t - a t) nn i)
    funext i
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ => ge j)).mp e i (Finset.mem_univ i)
  have level (i) : Hit A x i = Level x := by
    have h : (k : ℚ) * Hit A x i - Tot x = 1 := flat.2 i
    apply (eq_div_iff (show (k : ℚ) ≠ 0 by positivity)).mpr
    linarith
  by_cases eq : x = y
  · exact Or.inl eq
  right
  have low : ∃ i, Hit A y i < Level x := by
    by_contra! no
    exact eq (reflect x y equal (fun i => (level i).trans_le (no i)))
  have high : ∃ j, Level x < Hit A y j := by
    by_contra! no
    exact eq (reflect y x equal.symm (fun j => (no j).trans_eq (level j).symm)).symm
  obtain ⟨i,lo⟩ := low
  obtain ⟨j,hi⟩ := high
  exact ⟨i,j,lo,hi⟩

private theorem CHFinal.sparse : (by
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
    let Pos : Vec → Finset V := fun z => Finset.univ.filter (fun v => 0 < z v)
    let Pred : Table → Finset V → Finset V := fun C U => Finset.univ.filter (fun i => ∃ j ∈ U, 0 < C i j)
    let Spread : Table → Prop := fun C => ∀ U : Finset V, U.Nonempty → Fintype.card V ≤ (Pred C U).card + k * (Pred C U \ U).card
    let Sparse : Table → Prop := fun C => ∃ i j, C i j = 0
    (2 ≤ k → ∀ A C, Inverse A C → Spread C → Sparse C → (∀ i, ¬ A i i) → ∃ i h j, C i j = 0 ∧ 0 < C i h ∧ 0 < C h j ∧ (Pos (fun v => C v j)) ≠ Finset.univ ∧ Fintype.card V ≤ (Pred C {j}).card + k * (Pred C {j} \ {j}).card)) := by
  classical
  intro k V _ _ Rel Out Rev Vec Mass Tot Hit Act Table Right Left Inverse Pos Pred
    Spread Sparse hk A C inv spread sparse loop
  obtain ⟨a,j,zero⟩ := sparse
  let S := Pos (fun v => C v j)
  have mem (i) : i ∈ S ↔ 0 < C i j := by simp [S,Pos]
  have small : S.card < Fintype.card V := Finset.card_lt_univ_of_notMem
    (show a ∉ S by simp [mem,zero])
  have single := spread {j} (Finset.singleton_nonempty _)
  have ne : S.Nonempty := by
    by_contra h
    have empty : Pred C {j} = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨_,t,ht,hit⟩ := Finset.mem_filter.mp hi
      obtain rfl := Finset.mem_singleton.mp ht
      exact h ⟨i,(mem i).mpr hit⟩
    simp [empty] at single
  have extra : ¬ Pred C S ⊆ S := by
    intro sub
    have b := spread S ne
    rw [Finset.sdiff_eq_empty_iff_subset.mpr sub,Finset.card_empty,mul_zero,add_zero] at b
    exact small.not_ge (b.trans (Finset.card_le_card sub))
  obtain ⟨i,hi,out⟩ := Finset.not_subset.mp extra
  obtain ⟨_,h,hh,e⟩ := Finset.mem_filter.mp hi
  refine ⟨i,h,j,le_antisymm (le_of_not_gt (out ∘ (mem i).mpr)) (inv.2.2 i j),
    e,(mem h).mp hh,?_,single⟩
  intro eq
  apply out
  rw [show S = Finset.univ from eq]
  exact Finset.mem_univ _

private theorem CHFinal.rigid : (by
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
    let Cover : Table → Prop := fun C => ∀ i j, 0 < C i j
    (∀ A C, Inverse A C → Cover C → ∀ z : Vec, (∀ i, 0 ≤ Act A z i) → (∃ i, z i ≠ 0) → ∀ i, 0 < z i)) := by
  classical
  intro k V _ _
  dsimp only
  rintro A C ⟨_,hl,_⟩ dense z nonneg ⟨a,ha⟩
  let r := fun j => (k : ℚ) * (∑ t ∈ Finset.univ.filter (A j), z t) - ∑ t, z t
  have recover (i) : (∑ j, C i j * r j) = z i := by
    calc
      _ = ∑ t, ((k : ℚ) * (∑ j with A j t, C i j) - ∑ j, C i j) * z t := by
        simp only [r, Finset.sum_filter, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro j _
        split <;> ring
      _ = ∑ t, (if i = t then (1 : ℚ) else 0) * z t :=
        Finset.sum_congr rfl (fun t _ => congrArg (· * z t) (hl i t))
      _ = z i := by simp [ite_mul]
  have ex : ∃ j, 0 < r j := by
    by_contra! h
    have zero (j) : r j = 0 := le_antisymm (h j) (nonneg j)
    exact ha (by rw [← recover a]; simp [zero])
  obtain ⟨j,hj⟩ := ex
  intro i
  rw [← recover i]
  exact Finset.sum_pos' (fun t _ => mul_nonneg (dense i t).le (nonneg t))
    ⟨j,Finset.mem_univ _,mul_pos (dense i j) hj⟩

private theorem CHJoin.dichotomy : (by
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
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Pair : Rel → Vec → Vec → Prop := fun A x y => Flat A x ∧ Flat (Rev A) y ∧ Tot x = Tot y
    let Split : Rel → Prop := fun A => ∀ u v, A u v → Lapse A v u k
    let Span : Rel → Prop := fun A => ∀ u v, Within A u v k
    let Chordless : Rel → Finset V → Prop := fun A S => S.card = k + 1 ∧ (∀ v ∈ S, (S ∩ Out A v).card = 1) ∧ (∀ v ∈ S, (S ∩ Out (Rev A) v).card = 1)
    let Ring : Rel → V → V → Finset V → Prop := fun A u v S => ∃ f : ℕ → V, f 0 = u ∧ f 1 = v ∧ f (k+1) = u ∧ (∀ i ≤ k, A (f i) (f (i+1))) ∧ S = (Finset.range (k+1)).image f
    let Pos : Vec → Finset V := fun z => Finset.univ.filter (fun v => 0 < z v)
    let Pred : Table → Finset V → Finset V := fun C U => Finset.univ.filter (fun i => ∃ j ∈ U, 0 < C i j)
    let Spread : Table → Prop := fun C => ∀ U : Finset V, U.Nonempty → Fintype.card V ≤ (Pred C U).card + k * (Pred C U \ U).card
    let Tpose : Table → Table := fun C i j => C j i
    let Cover : Table → Prop := fun C => ∀ i j, 0 < C i j
    let Limit : Rel → Table → Prop := fun A C => ∀ i j, i ≠ j → ∃ q : ℚ, 0 < q ∧ (∀ v, q * C v j ≤ C v i) ∧ (∃ v, q * C v j = C v i) ∧ (∃ v, q * C v j < C v i) ∧ (q * C j j = C j i → Fintype.card V ≤ (Pos (fun v => C v i - q * C v j)).card + k * (Pos (fun v => C v i - q * C v j) \ {i}).card)
    let Mouth : Rel → Finset V → V → ℕ := fun A S w => (S ∩ Out (Rev A) w).card
    let Fan : Rel → Finset V → V → ℕ := fun A S w => Mouth A S w - 2
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Exterior : Finset V → Finset V := fun S => Finset.univ \ S
    let FanMass : Rel → Vec → Finset V → ℚ := fun A x S => ∑ w ∈ Exterior S, x w * (Fan A S w : ℚ)
    let MaxMass : Vec → Vec → Finset V → ℚ := fun x y S => ∑ w ∈ S, max (x w) (y w)
    let Bill : Rel → Vec → Vec → Finset V → Prop := fun A x y S => 2 * (Level x + 1) ≤ MaxMass x y (Exterior S) + FanMass A x S + FanMass (Rev A) y S
    let Rings : Rel → Vec → Vec → Prop := fun A x y => ∀ u v, A u v → ∃ S, Ring A u v S ∧ Chordless A S ∧ Bill A x y S
    let Sq : Vec → ℚ := fun x => ∑ v, x v ^ 2
    let Rate : ℚ := 1 - 1 / (k : ℚ)
    let Cap : Vec → ℚ := fun x => (Tot x + 1) * Rate ^ (k-1) - 1
    let GlobalBound : Vec → Prop := fun x => Sq x + Level x * Tot x ≤ Cap x * Tot x
    let Radial : Rel → Vec → Prop := fun A x => ∀ u, x u + Hit (Rev A) x u ≤ Cap x
    let Cuts : Rel → Vec → Prop := fun A x => ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ v ∉ S, 1 + Mass x S ≤ (k : ℚ) * Mass x (S ∩ Out A v)
    let Swing : Rel → Vec → Vec → Prop := fun A x y => x = y ∨ ∃ i j, Hit A y i < Level x ∧ Level x < Hit A y j
    let Gaps : Rel → Prop := fun A => ∀ u v, u ≠ v → ¬ A u v → ¬ A v u → ∃ i j, Lapse A u v i ∧ Lapse A v u j ∧ 2 ≤ i ∧ 2 ≤ j ∧ i < k ∧ j < k ∧ k < i+j
    let Window : Vec → Prop := fun x => (Fintype.card V : ℚ) ≤ ((k : ℚ)-1) * Tot x ∧ 1 ≤ ((k : ℚ)-1) * (Cap x - Level x)
    let Bounds : Rel → Vec → Prop := fun A x => Cuts A x ∧ Radial A x ∧ GlobalBound x ∧ Window x
    let Geometry : Rel → Vec → Vec → Prop := fun A x y => Split A ∧ Span A ∧ Gaps A ∧ Rings A x y
    let Profile : Rel → Table → Prop := fun A C => 3 ≤ k ∧ Avoid A ∧ Inverse A C ∧ Spread C ∧ Spread (Tpose C) ∧ Pair A (Rows C) (Cols C) ∧ Swing A (Rows C) (Cols C) ∧ Bounds A (Rows C) ∧ Bounds (Rev A) (Cols C) ∧ Geometry A (Rows C) (Cols C)
    let Puncture : Table → Prop := fun C => ∃ i h j, C i j = 0 ∧ 0 < C i h ∧ 0 < C h j ∧ (Pos (fun v => C v j)) ≠ Finset.univ ∧ Fintype.card V ≤ (Pred C {j}).card + k * (Pred C {j} \ {j}).card
    let Rigid : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ Act A z i) → (∃ i, z i ≠ 0) → ∀ i, 0 < z i
    let Eligible : Rel → Table → Prop := fun A C => Core A ∧ Inverse A C ∧ Spread C ∧ Spread (Tpose C) ∧ (Cover C → Limit A C)
    (∀ A C, Eligible A C → Profile A C ∧ (Puncture C ∨ (Cover C ∧ Limit A C ∧ Rigid A)))) := by
  classical
  intro k V _ _ Rel Out Rev Walk Avoid Lapse Within AddArc Sat Vec Mass Tot Hit Act
    Strict Atomic Core Table Right Left Inverse Rows Cols Flat Pair Split Span Chordless
    Ring Pos Pred Spread Tpose Cover Limit Mouth Fan Level Exterior FanMass MaxMass
    Bill Rings Sq Rate Cap GlobalBound Radial Cuts Swing Gaps Window Bounds Geometry
    Profile Puncture Rigid Eligible A C h
  obtain ⟨core,inv,spread,tspread,bound⟩ := h
  have pair := CHProf.pair k V A C inv
  have hk := core.1
  have avoid := core.2.1
  have loop : ∀ i, ¬ A i i :=
    fun i e => avoid i 1 (by omega) (by omega) ⟨fun _ => i,rfl,rfl,fun _ _ => e⟩
  obtain ⟨three,left,right⟩ := CHFinal.bounds k V A C core inv
  have swing := CHFinal.swing k V hk A (Rows C) (Cols C) core.2.2.2.1 pair
  refine ⟨⟨three,avoid,inv,spread,tspread,pair,swing,left,right,
    CHFinal.geometry k V A C core inv⟩,?_⟩
  · by_cases sparse : ∃ i j, C i j = 0
    · exact Or.inl (CHFinal.sparse k V hk A C inv spread sparse loop)
    · have cover : Cover C := fun i j =>
        lt_of_le_of_ne (inv.2.2 i j) (fun eq => sparse ⟨i,j,eq.symm⟩)
      exact Or.inr ⟨cover,bound cover,CHFinal.rigid k V A C inv cover⟩

theorem Conjectures.CaccettaHaggkvist.ConditionalProfileJoin : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    (2 ≤ k → (∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let Within : Rel → V → V → ℕ → Prop := fun A u v m => ∃ i ≤ m, Walk A i u v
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
    let Split : Rel → Prop := fun A => ∀ u v, A u v → Lapse A v u k
    let Span : Rel → Prop := fun A => ∀ u v, Within A u v k
    let Chordless : Rel → Finset V → Prop := fun A S => S.card = k + 1 ∧ (∀ v ∈ S, (S ∩ Out A v).card = 1) ∧ (∀ v ∈ S, (S ∩ Out (Rev A) v).card = 1)
    let Ring : Rel → V → V → Finset V → Prop := fun A u v S => ∃ f : ℕ → V, f 0 = u ∧ f 1 = v ∧ f (k+1) = u ∧ (∀ i ≤ k, A (f i) (f (i+1))) ∧ S = (Finset.range (k+1)).image f
    let Pos : Vec → Finset V := fun z => Finset.univ.filter (fun v => 0 < z v)
    let Pred : Table → Finset V → Finset V := fun C U => Finset.univ.filter (fun i => ∃ j ∈ U, 0 < C i j)
    let Spread : Table → Prop := fun C => ∀ U : Finset V, U.Nonempty → Fintype.card V ≤ (Pred C U).card + k * (Pred C U \ U).card
    let Tpose : Table → Table := fun C i j => C j i
    let Cover : Table → Prop := fun C => ∀ i j, 0 < C i j
    let Limit : Rel → Table → Prop := fun A C => ∀ i j, i ≠ j → ∃ q : ℚ, 0 < q ∧ (∀ v, q * C v j ≤ C v i) ∧ (∃ v, q * C v j = C v i) ∧ (∃ v, q * C v j < C v i) ∧ (q * C j j = C j i → Fintype.card V ≤ (Pos (fun v => C v i - q * C v j)).card + k * (Pos (fun v => C v i - q * C v j) \ {i}).card)
    let Mouth : Rel → Finset V → V → ℕ := fun A S w => (S ∩ Out (Rev A) w).card
    let Fan : Rel → Finset V → V → ℕ := fun A S w => Mouth A S w - 2
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Exterior : Finset V → Finset V := fun S => Finset.univ \ S
    let FanMass : Rel → Vec → Finset V → ℚ := fun A x S => ∑ w ∈ Exterior S, x w * (Fan A S w : ℚ)
    let MaxMass : Vec → Vec → Finset V → ℚ := fun x y S => ∑ w ∈ S, max (x w) (y w)
    let Bill : Rel → Vec → Vec → Finset V → Prop := fun A x y S => 2 * (Level x + 1) ≤ MaxMass x y (Exterior S) + FanMass A x S + FanMass (Rev A) y S
    let Rings : Rel → Vec → Vec → Prop := fun A x y => ∀ u v, A u v → ∃ S, Ring A u v S ∧ Chordless A S ∧ Bill A x y S
    let Sq : Vec → ℚ := fun x => ∑ v, x v ^ 2
    let Rate : ℚ := 1 - 1 / (k : ℚ)
    let Cap : Vec → ℚ := fun x => (Tot x + 1) * Rate ^ (k-1) - 1
    let GlobalBound : Vec → Prop := fun x => Sq x + Level x * Tot x ≤ Cap x * Tot x
    let Radial : Rel → Vec → Prop := fun A x => ∀ u, x u + Hit (Rev A) x u ≤ Cap x
    let Cuts : Rel → Vec → Prop := fun A x => ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ v ∉ S, 1 + Mass x S ≤ (k : ℚ) * Mass x (S ∩ Out A v)
    let Swing : Rel → Vec → Vec → Prop := fun A x y => x = y ∨ ∃ i j, Hit A y i < Level x ∧ Level x < Hit A y j
    let Gaps : Rel → Prop := fun A => ∀ u v, u ≠ v → ¬ A u v → ¬ A v u → ∃ i j, Lapse A u v i ∧ Lapse A v u j ∧ 2 ≤ i ∧ 2 ≤ j ∧ i < k ∧ j < k ∧ k < i+j
    let Window : Vec → Prop := fun x => (Fintype.card V : ℚ) ≤ ((k : ℚ)-1) * Tot x ∧ 1 ≤ ((k : ℚ)-1) * (Cap x - Level x)
    let Bounds : Rel → Vec → Prop := fun A x => Cuts A x ∧ Radial A x ∧ GlobalBound x ∧ Window x
    let Geometry : Rel → Vec → Vec → Prop := fun A x y => Split A ∧ Span A ∧ Gaps A ∧ Rings A x y
    let Profile : Rel → Table → Prop := fun A C => 3 ≤ k ∧ Avoid A ∧ Inverse A C ∧ Spread C ∧ Spread (Tpose C) ∧ Pair A (Rows C) (Cols C) ∧ Swing A (Rows C) (Cols C) ∧ Bounds A (Rows C) ∧ Bounds (Rev A) (Cols C) ∧ Geometry A (Rows C) (Cols C)
    let Puncture : Table → Prop := fun C => ∃ i h j, C i j = 0 ∧ 0 < C i h ∧ 0 < C h j ∧ (Pos (fun v => C v j)) ≠ Finset.univ ∧ Fintype.card V ≤ (Pred C {j}).card + k * (Pred C {j} \ {j}).card
    let Rigid : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ Act A z i) → (∃ i, z i ≠ 0) → ∀ i, 0 < z i
    (∀ A C, Profile A C → (Puncture C → False) ∧ (Cover C → Limit A C → Rigid A → False))) → ∀ A, Avoid A → ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → ∃ i, 0 < z i ∧ Act A z i ≤ 0)) := by
  classical
  intro k V _ _ Rel Out Walk Avoid Vec Mass Tot Hit Act hk exclude A avoid z nn pos
  by_contra! fail
  have impossible (W : Type) [Fintype W] [Nonempty W] (B : W → W → Prop)
      (safe : ∀ v m, 0 < m → m ≤ k → ¬ ∃ f : ℕ → W, f 0 = v ∧ f m = v ∧
        ∀ t < m, B (f t) (f (t+1)))
      (strict : ∃ y : W → ℚ, (∀ i, 0 < y i) ∧
        ∀ i, 0 < (k : ℚ) * (∑ j with B i j, y j) - ∑ j, y j) : False := by
    obtain ⟨T,it,nt,D,C,eligible⟩ :=
      Conjectures.CaccettaHaggkvist.LeastOrderCore k W hk B ⟨safe,strict⟩
    let _ := it
    let _ := nt
    obtain ⟨profile,sparse | ⟨dense,limit,rigid⟩⟩ :=
      CHJoin.dichotomy k T D C eligible
    · exact (exclude T D C profile).1 sparse
    · exact (exclude T D C profile).2 dense limit rigid
  by_cases positive : ∀ i, 0 < z i
  · exact impossible V A avoid ⟨z,positive,fun i => fail i (positive i)⟩
  · push Not at positive
    obtain ⟨i,hi⟩ := positive
    obtain ⟨W,inst,inh,_,B,safe,strict⟩ :=
      CHJoin.restrict k V A avoid z nn pos fail ⟨i,le_antisymm hi (nn i)⟩
    exact @impossible W inst inh B safe strict

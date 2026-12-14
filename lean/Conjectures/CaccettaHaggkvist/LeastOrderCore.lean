import Mathlib
private theorem CHMin.restrict : (by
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

private theorem CHMin.saturate : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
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
    let Bad : Rel → Prop := fun A => Avoid A ∧ ∃ z, Strict A z
    (∀ A, Bad A → ∃ B, Bad B ∧ Sat B ∧ ∀ i j, A i j → B i j)) := by
  classical
  intro k V _ _ Rel Out Walk Avoid AddArc Sat Vec Mass Tot Hit Act Strict Bad A h
  obtain ⟨safe,z,positive,strict⟩ := h
  let arcs := fun B : Rel => Finset.univ.filter (fun p : V × V => B p.1 p.2)
  have arc (B : Rel) (p : V × V) : p ∈ arcs B ↔ B p.1 p.2 := by simp [arcs]
  let S := (Finset.univ : Finset (V → V → Prop)).filter
    (fun B => Avoid B ∧ ∀ i j, A i j → B i j)
  have first : A ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,safe,fun _ _ e => e⟩
  obtain ⟨B,hb,largest⟩ := Finset.exists_max_image S (fun B => (arcs B).card) ⟨A,first⟩
  obtain ⟨ok,sub⟩ := (Finset.mem_filter.mp hb).2
  refine ⟨B,⟨ok,z,positive,?_⟩,?_,sub⟩
  · intro i
    have inc : Out A i ⊆ Out B i := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub i j (Finset.mem_filter.mp hj).2⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := z) inc (fun j _ _ => (positive j).le)
    exact lt_of_lt_of_le (strict i)
      (sub_le_sub (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg k)) le_rfl)
  · intro i j missing extended
    let D := AddArc B i j
    have hd : D ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,extended,
      fun a b e => Or.inl (sub a b e)⟩
    have inc : arcs B ⊆ arcs D := by
      intro p hp
      exact (arc D p).mpr (Or.inl ((arc B p).mp hp))
    have lt : arcs B ⊂ arcs D := by
      apply (Finset.ssubset_iff_of_subset inc).mpr
      exact ⟨(i,j),(arc D _).mpr (Or.inr ⟨rfl,rfl⟩),
        fun e => missing ((arc B _).mp e)⟩
    exact (Finset.card_lt_card lt).not_ge (largest D hd)

private theorem CHOb.response : (by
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
    let Push : Table → Finset V → Vec := fun C U i => ∑ j ∈ U, C i j
    let Pred : Table → Finset V → Finset V := fun C U => Finset.univ.filter (fun i => ∃ j ∈ U, 0 < C i j)
    (∀ A C, Inverse A C → ∀ U : Finset V, U.Nonempty → (∀ i, 0 ≤ Push C U i) ∧ Pos (Push C U) = Pred C U ∧ (Pred C U).Nonempty ∧ ∀ i, Act A (Push C U) i = if i ∈ U then 1 else 0)) := by
  classical
  intro k V _ _
  dsimp only
  rintro A C ⟨hr,_,nn⟩ U hU
  let z := fun i => ∑ j ∈ U, C i j
  have pos (i) : 0 < z i ↔ ∃ j ∈ U, 0 < C i j :=
    Finset.sum_pos_iff_of_nonneg (fun j _ => nn i j)
  have act (i) : (k : ℚ) * (∑ t ∈ Finset.univ.filter (A i), z t) - ∑ t, z t =
      if i ∈ U then 1 else 0 := by
    calc
      _ = ∑ j ∈ U, ((k : ℚ) * (∑ t ∈ Finset.univ.filter (A i), C t j) - ∑ t, C t j) := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum]
        unfold z
        exact congrArg₂ (· - ·) (congrArg ((k : ℚ) * ·) Finset.sum_comm) Finset.sum_comm
      _ = ∑ j ∈ U, (if i = j then (1 : ℚ) else 0) := Finset.sum_congr rfl (fun j _ => hr i j)
      _ = _ := Finset.sum_ite_eq U i (fun _ => (1 : ℚ))
  refine ⟨fun i => Finset.sum_nonneg (fun j _ => nn i j),?_,?_,act⟩
  · ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact pos i
  · obtain ⟨a,ha⟩ := hU
    by_contra empty
    have vanish (i) : z i = 0 := by
      have h : ¬ 0 < z i := fun p => empty
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,(pos i).mp p⟩⟩
      exact le_antisymm (le_of_not_gt h) (Finset.sum_nonneg fun j _ => nn i j)
    have h := act a
    simp [vanish, ha] at h

private theorem CHOb.project : (by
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

private theorem CHRow.accounting : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Clone : Type := V × Fin (k+1)
    let Fib : Vec → Finset V → Finset Clone := fun z U => Finset.univ.filter (fun p => 0 < z p.1 ∧ (p.1 ∈ U → p.2.val = 0))
    let Share : Vec → Finset V → Clone → ℚ := fun z U p => if p.1 ∈ U then z p.1 else z p.1 / ((k : ℚ) + 1)
    let Pos : Vec → Finset V := fun z => Finset.univ.filter (fun v => 0 < z v)
    (∀ z : Vec, (∀ i, 0 ≤ z i) → ∀ U, (Fib z U).card = (Pos z).card + k * (Pos z \ U).card ∧ ∀ S : Finset V, (∑ p ∈ (Fib z U).filter (fun p => p.1 ∈ S), Share z U p) = Mass z S)) := by
  classical
  intro k V _ _
  dsimp only
  intro z nn U
  constructor
  · rw [Finset.sdiff_eq_filter]
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_prod_type,
      Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 < z i
    · by_cases hu : i ∈ U
      · simp [h,hu,Fin.val_eq_zero_iff]
      · simp [h,hu,Nat.add_comm]
    · simp [h]
  · intro S
    conv_rhs => rw [← Finset.univ_inter S,← Finset.sum_ite_mem]
    simp only [Finset.sum_filter,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 < z i
    · by_cases hu : i ∈ U
      · simp [h,hu,Fin.val_eq_zero_iff]
      · by_cases hs : i ∈ S
        · simp [h,hu,hs,mul_div_cancel₀ _ (show (k : ℚ)+1 ≠ 0 by positivity)]
        · simp [h,hu,hs]
    · have zero := le_antisymm (le_of_not_gt h) (nn i)
      simp [zero]

private theorem CHOb.gain : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Clone : Type := V × Fin (k+1)
    let Lex : Rel → Clone → Clone → Prop := fun A p q => A p.1 q.1 ∨ (p.1 = q.1 ∧ q.2.val = (p.2.val + 1) % (k+1))
    let Fib : Vec → Finset V → Finset Clone := fun z U => Finset.univ.filter (fun p => 0 < z p.1 ∧ (p.1 ∈ U → p.2.val = 0))
    let Share : Vec → Finset V → Clone → ℚ := fun z U p => if p.1 ∈ U then z p.1 else z p.1 / ((k : ℚ) + 1)
    (2 ≤ k → ∀ A, (∀ i, ¬ A i i) → ∀ z : Vec, (∀ i, 0 ≤ z i) → ∀ U, (∀ i, 0 < z i → Act A z i = if i ∈ U then 1 else 0) → ∀ p ∈ Fib z U, (∑ q ∈ Fib z U, Share z U q) < (k : ℚ) * ∑ q ∈ (Fib z U).filter (Lex A p), Share z U q)) := by
  classical
  intro k V _ _ Rel Out Vec Mass Tot Hit Act Clone Lex Fib Share hk A loop z nn U response p hp
  let W := Fib z U
  let w := Share z U
  let X := W.filter (fun q => A p.1 q.1)
  let Y := W.filter (Lex A p)
  have pos (q) (hq : q ∈ W) : 0 < w q := by
    have h := (Finset.mem_filter.mp hq).2.1
    dsimp only [w,Share]
    split
    · exact h
    · exact div_pos h (by positivity)
  have inc : X ⊆ Y := by
    intro q h
    obtain ⟨hq,e⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hq,Or.inl e⟩
  have nonneg : ∀ q ∈ Y, q ∉ X → 0 ≤ w q :=
    fun q h _ => (pos q (Finset.mem_filter.mp h).1).le
  have sums := (CHRow.accounting k V z nn U).2
  have total : ∑ q ∈ W, w q = Tot z := by
    simpa only [W,w,Fib,Share,Tot,Finset.mem_univ,Finset.filter_true] using sums Finset.univ
  have original : ∑ q ∈ X, w q = Hit A z p.1 := by
    simpa only [X,W,w,Fib,Share,Hit,Mass,Out,Finset.mem_filter,Finset.mem_univ,true_and]
      using sums (Out A p.1)
  have act : (k : ℚ) * (∑ q ∈ X, w q) - (∑ q ∈ W, w q) =
      if p.1 ∈ U then 1 else 0 := by
    rw [total,original]
    exact response p.1 (Finset.mem_filter.mp hp).2.1
  change (∑ q ∈ W, w q) < (k : ℚ) * ∑ q ∈ Y, w q
  by_cases inside : p.1 ∈ U
  · rw [ite_eq_left inside] at act
    exact lt_of_lt_of_le (sub_pos.mp (act.trans_gt zero_lt_one))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg inc nonneg)
        (Nat.cast_nonneg k))
  · rw [ite_eq_right inside] at act
    let q : Clone := (p.1,⟨(p.2.val + 1) % (k+1),Nat.mod_lt _ (by omega)⟩)
    have keep : q ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hp).2.1,fun h => (inside h).elim⟩
    have extra : q ∈ Y := Finset.mem_filter.mpr ⟨keep,Or.inr ⟨rfl,rfl⟩⟩
    have fresh : q ∉ X := fun h => loop _ (Finset.mem_filter.mp h).2
    rw [← sub_eq_zero.mp act]
    exact mul_lt_mul_of_pos_left
      (Finset.sum_lt_sum_of_subset inc extra fresh (pos _ keep) nonneg) (by positivity)

private theorem CHSpread.obstruction : (by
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
    let Pos : Vec → Finset V := fun z => Finset.univ.filter (fun i => 0 < z i)
    (2 ≤ k → ∀ A, Avoid A → ∀ z : Vec, (∀ i, 0 ≤ z i) → (Pos z).Nonempty →
      ∀ U : Finset V, (∀ i, 0 < z i → Act A z i = if i ∈ U then 1 else 0) →
      let m := (Pos z).card + k * (Pos z \ U).card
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
    (Fintype.card V = m ∧ ∃ B, Bad B)))) := by
  classical
  intro k V _ _ Rel Out Walk Avoid Vec Mass Tot Hit Act Pos
    hk A avoid z nn ne U act
  let W := Finset.univ.filter (fun p : V × Fin (k+1) => 0 < z p.1 ∧ (p.1 ∈ U → p.2.val = 0))
  let w : V × Fin (k+1) → ℚ := fun p => if p.1 ∈ U then z p.1 else z p.1 / ((k : ℚ)+1)
  let D := fun p q : V × Fin (k+1) =>
    A p.1 q.1 ∨ (p.1 = q.1 ∧ q.2.val = (p.2.val + 1) % (k+1))
  have inh : Nonempty ↥W := by
    obtain ⟨i,hi⟩ := ne
    exact ⟨⟨(i,0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2,
      fun _ => rfl⟩⟩⟩
  have loop : ∀ i, ¬ A i i :=
    fun i h => avoid i 1 (by omega) (by omega) ⟨fun _ => i,rfl,rfl,fun _ _ => h⟩
  refine ⟨↥W,inferInstance,inh,?_,fun p q => D p.val q.val,?_,fun p => w p.val,?_,?_⟩
  · rw [Fintype.card_coe]
    exact (CHRow.accounting k V z nn U).1
  · rintro p m hm bound ⟨f,start,last,step⟩
    rcases CHOb.project k V A m p.val p.val ⟨fun t => (f t).val,
        congrArg Subtype.val start, congrArg Subtype.val last,step⟩ with ⟨_,e⟩ | ⟨l,hl,hb,h⟩
    · have lim := p.val.2.isLt
      by_cases lt : p.val.2.val + m < k+1
      · rw [Nat.mod_eq_of_lt lt] at e
        omega
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
        omega
    · exact avoid _ _ hl (hb.trans bound) h
  · intro p
    have pos : 0 < z p.val.1 := (Finset.mem_filter.mp p.property).2.1
    dsimp only [w]
    split
    · exact pos
    · exact div_pos pos (by positivity)
  · intro p
    apply sub_pos.mpr
    have h := CHOb.gain k V hk A loop z nn U act p.val p.property
    dsimp only
    rw [Finset.sum_filter,Finset.sum_coe_sort]
    have convertSum : (∑ q ∈ W.filter (D p.val), w q) =
        ∑ q : ↥W, if D p.val q.val then w q.val else 0 := by
      rw [Finset.sum_filter]
      exact (Finset.sum_coe_sort W (fun q => if D p.val q then w q else 0)).symm
    refine h.trans_eq (congrArg (fun a : ℚ => (k : ℚ) * a) ?_)
    refine convertSum.trans ?_
    refine Finset.sum_congr rfl (fun q _ => ?_)
    by_cases hq : D p.val q.val <;> simp only [hq, ite_true, ite_false]

private theorem CHInv.cone : (by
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

private theorem CHInv.solve : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Cone : Rel → Prop := fun A => ∀ z, (∀ i, 0 ≤ Act A z i) → ∀ i, 0 ≤ z i
    (∀ A, Cone A → (∀ w : Vec, ∃! z : Vec, ∀ i, Act A z i = w i) ∧ (∀ u v, (∀ i, Act A u i ≤ Act A v i) → ∀ i, u i ≤ v i))) := by
  classical
  intro k V _ _ Rel Out Vec Mass Tot Hit Act Cone A cone
  let L : (V → ℚ) →ₗ[ℚ] (V → ℚ) := {
    toFun := Act A
    map_add' := by
      intro u v
      funext i
      simp only [Act,Hit,Mass,Tot,Pi.add_apply,Finset.sum_add_distrib]
      ring
    map_smul' := by
      intro c u
      funext i
      simp only [Act,Hit,Mass,Tot,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
        ← Finset.mul_sum]
      ring }
  have reflect (u v : V → ℚ) (h : ∀ i, L u i ≤ L v i) (i) : u i ≤ v i := by
    have pos (j) : 0 ≤ L (v-u) j := by
      rw [map_sub,Pi.sub_apply]
      exact sub_nonneg.mpr (h j)
    exact sub_nonneg.mp (cone (v-u) pos i)
  have inj : Function.Injective L := by
    intro u v h
    funext i
    exact le_antisymm (reflect u v (fun j => (congrFun h j).le) i)
      (reflect v u (fun j => (congrFun h.symm j).le) i)
  refine ⟨?_,reflect⟩
  intro w
  obtain ⟨z,e⟩ := LinearMap.surjective_of_injective inj w
  exact ⟨z,congrFun e,fun y hy => inj ((funext hy : L y = w).trans e.symm)⟩

private theorem CHLeast.inverse : (by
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
    let Strict : Rel → Vec → Prop := fun A z => (∀ i, 0 < z i) ∧ ∀ i, 0 < Act A z i
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Table : Type := V → V → ℚ
    let Right : Rel → Table → Prop := fun A C => ∀ i j, Act A (fun t => C t j) i = if i = j then 1 else 0
    let Left : Rel → Table → Prop := fun A C => ∀ i j, Act (Rev A) (C i) j = if i = j then 1 else 0
    let Inverse : Rel → Table → Prop := fun A C => Right A C ∧ Left A C ∧ ∀ i j, 0 ≤ C i j
    (∀ A, Atomic A → (∃ x, Strict A x) → ∃ C, Inverse A C)) := by
  classical
  intro k V _ _ Rel Out Rev Vec Mass Tot Hit Act Strict Atomic Table Right Left Inverse
    A atom strict
  have cone := CHInv.cone k V A atom strict
  have solve := (CHInv.solve k V A cone).1
  have cols (j : V) : ∃ z : Vec, ∀ i, Act A z i = if i = j then 1 else 0 :=
    (solve (fun i => if i=j then 1 else 0)).exists
  choose z hz using cols
  let C : Matrix V V ℚ := fun i j => z j i
  let D : Matrix V V ℚ := fun i j => (if A i j then (k : ℚ) else 0) - 1
  have right : D * C = 1 := by
    ext i j
    rw [Matrix.one_apply,← hz j i,Matrix.mul_apply]
    simp only [D,C,Act,Hit,Mass,Out,Tot,Finset.sum_filter,sub_mul,one_mul,ite_mul,
      mul_ite,zero_mul,mul_zero,Finset.sum_sub_distrib,Finset.mul_sum]
  refine ⟨(fun i j => z j i),fun i j => hz j i,?_,?_⟩
  · intro i j
    have left : C * D = 1 := mul_eq_one_comm.mp right
    have eq := congrArg (fun M : Matrix V V ℚ => M i j) left
    change (C * D) i j = (1 : Matrix V V ℚ) i j at eq
    rw [Matrix.mul_apply,Matrix.one_apply] at eq
    simpa only [C,D,Act,Hit,Mass,Out,Rev,Tot,Finset.sum_filter,mul_sub,mul_one,
      mul_ite,mul_zero,Finset.sum_sub_distrib,Finset.sum_mul,ite_mul,zero_mul,mul_comm (k : ℚ)] using eq
  · intro i j
    apply cone (z j) _ i
    intro t
    change 0 ≤ Act A (z j) t
    rw [hz j t]
    split <;> norm_num

private theorem CHLeast.sep : (by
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
    (∀ A C, Inverse A C → Cover C → ∀ i j, i ≠ j → ∃ q : ℚ, 0 < q ∧ (∀ v, q * C v j ≤ C v i) ∧ (∃ v, q * C v j = C v i) ∧ (∃ v, q * C v j < C v i) ∧ ∀ v, Act A (fun u => C u i - q * C u j) v = (if v = i then 1 else 0) - (if v = j then q else 0))) := by
  classical
  intro k V _ _
  dsimp only
  rintro A C ⟨hr,_,_⟩ dense i j ne
  obtain ⟨a,_,least⟩ := Finset.exists_min_image Finset.univ (fun v => C v i / C v j)
    Finset.univ_nonempty
  let q := C a i / C a j
  have low (v) : q * C v j ≤ C v i :=
    (le_div_iff₀ (dense v j)).mp (least v (Finset.mem_univ v))
  let z := fun t => C t i - q * C t j
  have act (v) : (k : ℚ) * (∑ t ∈ Finset.univ.filter (A v), z t) - ∑ t, z t =
      (if v = i then 1 else 0) - (if v = j then q else 0) := by
    have e : (if v = j then q else 0) = q * (if v = j then 1 else 0) := by
      simp [mul_ite]
    rw [e,← hr v i,← hr v j]
    simp only [z,Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  refine ⟨q,div_pos (dense a i) (dense a j),low,⟨a,div_mul_cancel₀ _ (dense a j).ne'⟩,?_,act⟩
  by_contra! h
  have zero (t) : z t = 0 := sub_eq_zero.mpr (le_antisymm (h t) (low t))
  have one := act i
  simp [zero,ne] at one

theorem Conjectures.CaccettaHaggkvist.LeastOrderCore : (by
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
    let Strict : Rel → Vec → Prop := fun A z => (∀ i, 0 < z i) ∧ ∀ i, 0 < Act A z i
    let Bad : Rel → Prop := fun A => Avoid A ∧ ∃ z, Strict A z
    (2 ≤ k → ∀ A, Bad A → (∃ (V : Type) (inst : Fintype V) (_ : Nonempty V),
    letI := inst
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
    let Pos : Vec → Finset V := fun z => Finset.univ.filter (fun v => 0 < z v)
    let Pred : Table → Finset V → Finset V := fun C U => Finset.univ.filter (fun i => ∃ j ∈ U, 0 < C i j)
    let Spread : Table → Prop := fun C => ∀ U : Finset V, U.Nonempty → Fintype.card V ≤ (Pred C U).card + k * (Pred C U \ U).card
    let Tpose : Table → Table := fun C i j => C j i
    let Cover : Table → Prop := fun C => ∀ i j, 0 < C i j
    let Limit : Rel → Table → Prop := fun A C => ∀ i j, i ≠ j → ∃ q : ℚ, 0 < q ∧ (∀ v, q * C v j ≤ C v i) ∧ (∃ v, q * C v j = C v i) ∧ (∃ v, q * C v j < C v i) ∧ (q * C j j = C j i → Fintype.card V ≤ (Pos (fun v => C v i - q * C v j)).card + k * (Pos (fun v => C v i - q * C v j) \ {i}).card)
    (∃ B C, Core B ∧ Inverse B C ∧ Spread C ∧ Spread (Tpose C) ∧ (Cover C → Limit B C))))) := by
  classical
  intro k V _ _ Rel Out Walk Avoid Vec Mass Tot Hit Act Strict Bad hk A bad
  let safe := fun (W : Type) (B : W → W → Prop) =>
    ∀ v m, 0 < m → m ≤ k → ¬ ∃ f : ℕ → W, f 0 = v ∧ f m = v ∧
      ∀ t < m, B (f t) (f (t+1))
  let row := fun (W : Type) (inst : Fintype W) (B : W → W → Prop) (z : W → ℚ) (i : W) =>
    let _ := inst
    (k : ℚ) * (∑ j with B i j, z j) - ∑ j, z j
  let P := fun n : ℕ => ∃ (W : Type) (inst : Fintype W) (_ : Nonempty W),
    @Fintype.card W inst = n ∧ ∃ (B : W → W → Prop), safe W B ∧
      ∃ z : W → ℚ, (∀ i, 0 < z i) ∧ ∀ i, 0 < row W inst B z i
  have seed : P (Fintype.card V) := ⟨V,inferInstance,inferInstance,rfl,A,bad⟩
  have ex : ∃ n, P n := ⟨_,seed⟩
  obtain ⟨W,inst,inh,card,D,b⟩ := Nat.find_spec ex
  let _ := inst
  let _ := inh
  obtain ⟨B,⟨ok,strict⟩,sat,_⟩ := CHMin.saturate k W D b
  have atom (E : W → W → Prop) (he : safe W E) (z : W → ℚ) (nn : ∀ i, 0 ≤ z i)
      (pos : 0 < ∑ i, z i) (act : ∀ i, 0 < z i → 0 < row W inst E z i) (i) : 0 < z i := by
    by_contra! le
    obtain ⟨T,it,nt,lt,G,hg⟩ :=
      CHMin.restrict k W E he z nn pos act ⟨i,le_antisymm le (nn i)⟩
    have p : P (@Fintype.card T it) := ⟨T,it,nt,rfl,G,hg⟩
    exact (Nat.find_min' ex p).not_gt (lt.trans_eq card)
  let R := fun i j => B j i
  have rev : safe W R := by
    rintro v n hn bound ⟨f,start,last,step⟩
    apply ok v n hn bound
    refine ⟨fun i => f (n-i),last,?_,?_⟩
    · simpa using start
    · intro i h
      have e := step (n-(i+1)) (by omega)
      rw [show n-(i+1)+1 = n-i by omega] at e
      exact e
  obtain ⟨C,inv⟩ := CHLeast.inverse k W B (atom B ok) strict
  let pos := fun z : W → ℚ => Finset.univ.filter (fun i => 0 < z i)
  have cost (E : W → W → Prop) (he : safe W E) (z : W → ℚ) (nn : ∀ i, 0 ≤ z i)
      (ne : (pos z).Nonempty) (U : Finset W)
      (act : ∀ i, 0 < z i → row W inst E z i = if i ∈ U then 1 else 0) :
      Fintype.card W ≤ (pos z).card + k * (pos z \ U).card := by
    obtain ⟨T,it,nt,sz,G,hg⟩ := CHSpread.obstruction k W hk E he z nn ne U act
    have p : P (@Fintype.card T it) := ⟨T,it,nt,rfl,G,hg⟩
    exact (card.trans_le (Nat.find_min' ex p)).trans_eq sz
  refine ⟨W,inst,inh,B,C,⟨hk,ok,sat,atom B ok,atom R rev,strict⟩,inv,?_,?_,?_⟩
  · intro U hu
    obtain ⟨nn,supp,ne,act⟩ := CHOb.response k W B C inv U hu
    rw [← supp] at ne ⊢
    exact cost B ok _ nn ne U (fun i _ => act i)
  · intro U hu
    let M := fun i j => C j i
    have trans := CHOb.response k W R M
      ⟨fun i j => by simpa only [eq_comm] using inv.2.1 j i,
       fun i j => by simpa only [eq_comm] using inv.1 j i,
       fun i j => inv.2.2 j i⟩ U hu
    obtain ⟨nn,supp,ne,act⟩ := trans
    rw [← supp] at ne ⊢
    exact cost R rev _ nn ne U (fun i _ => act i)
  · intro cover i j neq
    obtain ⟨q,hq,le,tight,lt,act⟩ := CHLeast.sep k W B C inv cover i j neq
    refine ⟨q,hq,le,tight,lt,?_⟩
    intro zero
    obtain ⟨a,ha⟩ := lt
    refine cost B ok (fun t => C t i - q * C t j) (fun t => sub_nonneg.mpr (le t))
      ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub_pos.mpr ha⟩⟩ {i} ?_
    intro t ht
    have ne : t ≠ j := by
      rintro rfl
      exact (sub_pos.mp ht).ne zero
    exact (act t).trans (by simp [ne])

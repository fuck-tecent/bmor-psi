import Mathlib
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
    (2 ≤ k → ∀ A, (∀ i, ¬ A i i) → ∀ z : Vec, (∀ i, 0 ≤ z i) → ∀ U, (∀ i, Act A z i = if i ∈ U then 1 else 0) → ∀ p ∈ Fib z U, (∑ q ∈ Fib z U, Share z U q) < (k : ℚ) * ∑ q ∈ (Fib z U).filter (Lex A p), Share z U q)) := by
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
    exact response p.1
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
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Table : Type := V → V → ℚ
    let Right : Rel → Table → Prop := fun A C => ∀ i j, Act A (fun t => C t j) i = if i = j then 1 else 0
    let Left : Rel → Table → Prop := fun A C => ∀ i j, Act (Rev A) (C i) j = if i = j then 1 else 0
    let Inverse : Rel → Table → Prop := fun A C => Right A C ∧ Left A C ∧ ∀ i j, 0 ≤ C i j
    let Pred : Table → Finset V → Finset V := fun C U => Finset.univ.filter (fun i => ∃ j ∈ U, 0 < C i j)
    (2 ≤ k → ∀ A C, Avoid A → Inverse A C → ∀ U : Finset V, U.Nonempty → let m := (Pred C U).card + k * (Pred C U \ U).card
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
  intro k V _ _ Rel Out Rev Walk Avoid Vec Mass Tot Hit Act Table Right Left Inverse Pred
    hk A C avoid inv U hu
  let z : Vec := fun i => ∑ j ∈ U, C i j
  obtain ⟨nn,supp,ne,act⟩ := CHOb.response k V A C inv U hu
  let W := Finset.univ.filter (fun p : V × Fin (k+1) => 0 < z p.1 ∧ (p.1 ∈ U → p.2.val = 0))
  let w : V × Fin (k+1) → ℚ := fun p => if p.1 ∈ U then z p.1 else z p.1 / ((k : ℚ)+1)
  let D := fun p q : V × Fin (k+1) =>
    A p.1 q.1 ∨ (p.1 = q.1 ∧ q.2.val = (p.2.val + 1) % (k+1))
  have inh : Nonempty ↥W := by
    obtain ⟨i,hi⟩ := ne
    rw [← supp] at hi
    exact ⟨⟨(i,0),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2,
      fun _ => rfl⟩⟩⟩
  have loop : ∀ i, ¬ A i i :=
    fun i h => avoid i 1 (by omega) (by omega) ⟨fun _ => i,rfl,rfl,fun _ _ => h⟩
  refine ⟨↥W,inferInstance,inh,?_,fun p q => D p.val q.val,?_,fun p => w p.val,?_,?_⟩
  · rw [Fintype.card_coe]
    have card := (CHRow.accounting k V z nn U).1
    change Finset.univ.filter (fun i => 0 < z i) = Pred C U at supp
    rw [← supp]
    exact card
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

theorem Conjectures.CaccettaHaggkvist.BidirectionalSpread : (by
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
    let Table : Type := V → V → ℚ
    let Right : Rel → Table → Prop := fun A C => ∀ i j, Act A (fun t => C t j) i = if i = j then 1 else 0
    let Left : Rel → Table → Prop := fun A C => ∀ i j, Act (Rev A) (C i) j = if i = j then 1 else 0
    let Inverse : Rel → Table → Prop := fun A C => Right A C ∧ Left A C ∧ ∀ i j, 0 ≤ C i j
    let Pred : Table → Finset V → Finset V := fun C U => Finset.univ.filter (fun i => ∃ j ∈ U, 0 < C i j)
    let Spread : Table → Prop := fun C => ∀ U : Finset V, U.Nonempty → Fintype.card V ≤ (Pred C U).card + k * (Pred C U \ U).card
    let Tpose : Table → Table := fun C i j => C j i
    (2 ≤ k → ∀ A C, Avoid A → Inverse A C → (let n := Fintype.card V
      (∀ (V : Type) [Fintype V] [Nonempty V],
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
    (∀ D, Bad D → n ≤ Fintype.card V))) → Spread C ∧ Spread (Tpose C))) := by
  classical
  intro k V _ _ Rel Out Rev Walk Avoid Vec Mass Tot Hit Act Table Right Left Inverse
    Pred Spread Tpose hk A C avoid inv least
  have spread (D : Rel) (M : Table) (ok : Avoid D) (hi : Inverse D M) : Spread M := by
    intro U hu
    obtain ⟨W,inst,inh,card,B,bad⟩ := CHSpread.obstruction k V hk D M ok hi U hu
    exact (@least W inst inh B bad).trans_eq card
  refine ⟨spread A C avoid inv,spread (Rev A) (Tpose C) ?_ ?_⟩
  · rintro v n hn bound ⟨f,start,last,step⟩
    apply avoid v n hn bound
    refine ⟨fun i => f (n-i),last,?_,?_⟩
    · simpa using start
    · intro i h
      have e := step (n-(i+1)) (by omega)
      rw [show n-(i+1)+1 = n-i by omega] at e
      exact e
  · refine ⟨?_,?_,fun i j => inv.2.2 j i⟩
    · intro i j
      simpa only [eq_comm] using inv.2.1 j i
    · intro i j
      simpa only [eq_comm] using inv.1 j i

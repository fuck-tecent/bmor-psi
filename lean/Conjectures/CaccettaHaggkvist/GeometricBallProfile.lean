import Mathlib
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

theorem Conjectures.CaccettaHaggkvist.GeometricBallProfile : (by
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

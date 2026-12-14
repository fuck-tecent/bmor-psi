import Mathlib

theorem Conjectures.CaccettaHaggkvist.TwoSidedMinimization : (by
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
    (2 ≤ k → ∀ A, Bad A → let n := Fintype.card V
      (∃ (V : Type) (inst : Fintype V) (_ : Nonempty V),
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
    (Fintype.card V ≤ n ∧ ∃ B, Core B)))) := by
  classical
  intro k V _ _ Rel Out Walk Avoid Vec Mass Tot Hit Act Strict Bad hk A ha n
  let safe : ∀ W : Type, (W → W → Prop) → Prop := fun W D =>
    ∀ v m, 0 < m → m ≤ k → ¬ ∃ f : ℕ → W, f 0 = v ∧ f m = v ∧
      ∀ i < m, D (f i) (f (i+1))
  let gain : ∀ (W : Type) [Fintype W], (W → W → Prop) → (W → ℚ) → W → ℚ :=
    fun W _ D z i => (k : ℚ) * (∑ j ∈ Finset.univ.filter (D i), z j) - ∑ j, z j
  let P : ℕ → Prop := fun m => ∃ (W : Type) (inst : Fintype W) (_ : Nonempty W),
    letI := inst
    Fintype.card W = m ∧ ∃ (D : W → W → Prop) (z : W → ℚ),
      safe W D ∧ (∀ i, 0 < z i) ∧ ∀ i, 0 < gain W D z i
  obtain ⟨ha0, x0, hx0, hact⟩ := ha
  have initial : P n := ⟨V, inferInstance, inferInstance, rfl, A, x0, ha0, hx0, hact⟩
  have ex : ∃ m, P m := ⟨n, initial⟩
  obtain ⟨W, inst, hn, hc, D, x, hs, hx, hg⟩ := Nat.find_spec ex
  have hmin : Fintype.card W ≤ n := hc.le.trans (Nat.find_min' ex initial)
  let miss : (W → W → Prop) → Finset (W × W) := fun B =>
    Finset.univ.filter (fun p => ¬ B p.1 p.2)
  have memMiss : ∀ (G : W → W → Prop) (p : W × W), p ∈ miss G ↔ ¬ G p.1 p.2 := by
    intro G p
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))
  let Q : ℕ → Prop := fun r => ∃ B : W → W → Prop,
    (∀ i j, D i j → B i j) ∧ safe W B ∧ (miss B).card = r
  have ex' : ∃ r, Q r := ⟨_, D, fun _ _ h => h, hs, rfl⟩
  obtain ⟨B, hsub, hB, hsize⟩ := Nat.find_spec ex'
  have sat : ∀ i j, ¬ B i j →
      ¬ safe W (fun v w => B v w ∨ (v=i ∧ w=j)) := by
    intro i j hij hnew
    let C : W → W → Prop := fun v w => B v w ∨ (v=i ∧ w=j)
    have hcard : Nat.find ex' ≤ (miss C).card :=
      Nat.find_min' ex' ⟨C, fun v w h => .inl (hsub v w h), hnew, rfl⟩
    have hs' : miss C ⊆ (miss B).erase (i,j) := by
      intro p hp
      have no := (memMiss C p).mp hp
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h => no (.inl h)⟩⟩
      rintro rfl
      exact no (.inr ⟨rfl,rfl⟩)
    have hm : (i,j) ∈ miss B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hlt := (Finset.card_le_card hs').trans_lt (Finset.card_erase_lt_of_mem hm)
    omega
  have gainB : ∀ i, 0 < gain W B x i := by
    intro i
    have sub : Finset.univ.filter (D i) ⊆ Finset.univ.filter (B i) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub i j (Finset.mem_filter.mp hj).2⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := x) sub (fun j _ _ => (hx j).le)
    have hle := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℚ) k)
    have hgi := hg i
    dsimp only [gain] at hgi ⊢
    linarith
  have reverse : safe W (fun i j => B j i) := by
    intro v m hm hmk hwalk
    obtain ⟨f, h0, hend, he⟩ := hwalk
    apply hB v m hm hmk
    refine ⟨fun i => f (m-i), by simpa using hend, by simpa using h0, ?_⟩
    intro i hi
    have h := he (m-(i+1)) (by omega)
    rw [show m-(i+1)+1 = m-i by omega] at h
    exact h
  have atomic : ∀ C : W → W → Prop, safe W C → ∀ z : W → ℚ, (∀ i, 0 ≤ z i) →
      0 < ∑ i, z i → (∀ i, 0 < z i → 0 < gain W C z i) → ∀ i, 0 < z i := by
    intro C hC z hz hT hpos u
    by_contra hu'
    have hu : z u = 0 := le_antisymm (le_of_not_gt hu') (hz u)
    let U := {i : W // 0 < z i}
    let G : U → U → Prop := fun i j => C i.val j.val
    let y : U → ℚ := fun i => z i.val
    have hsum (f : W → ℚ) (hf : ∀ i, z i = 0 → f i = 0) :
        (∑ i : U, f i.val) = ∑ i : W, f i := by
      let T := Finset.univ.filter (fun i => 0 < z i)
      have hh (i : W) : i ∈ T ↔ 0 < z i := by simp [T]
      rw [← Finset.sum_subtype T hh f]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact hf i (le_antisymm (le_of_not_gt (fun h => hi ((hh i).mpr h))) (hz i))
    have htotal : (∑ i : U, y i) = ∑ i, z i := hsum z (by intros; assumption)
    have hne : Nonempty U := by
      by_contra h
      have hall : ∀ i, z i = 0 := fun i =>
        le_antisymm (le_of_not_gt (fun hi => h ⟨⟨i,hi⟩⟩)) (hz i)
      simp [hall] at hT
    have hlt : Fintype.card U < Fintype.card W :=
      Fintype.card_subtype_lt (p := fun i => 0 < z i) (x := u) (by simp [hu])
    have smaller : P (Fintype.card U) := by
      refine ⟨U, inferInstance, hne, rfl, G, y, ?_, fun i => i.property, ?_⟩
      · intro v m hm hmk hw
        obtain ⟨f,hf,hg',he⟩ := hw
        apply hC v.val m hm hmk
        exact ⟨fun i => (f i).val, congrArg Subtype.val hf, congrArg Subtype.val hg', he⟩
      · intro i
        have hr : (∑ j ∈ Finset.univ.filter (G i), y j) =
            ∑ j ∈ Finset.univ.filter (C i.val), z j := by
          rw [Finset.sum_filter, Finset.sum_filter]
          exact hsum (fun j => if C i.val j then z j else 0) (by intro j hj; simp [hj])
        dsimp only [gain]
        rw [hr, htotal]
        exact hpos i.val i.property
    have hle := Nat.find_min' ex smaller
    omega
  exact ⟨W, inst, hn, hmin, B, hk, hB, sat, atomic B hB,
    atomic _ reverse, x, hx, gainB⟩
